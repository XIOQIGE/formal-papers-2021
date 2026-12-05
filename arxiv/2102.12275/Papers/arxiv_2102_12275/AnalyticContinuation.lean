module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Agranovsky, "Domains with
   radical-polynomial X-ray transform", arXiv:2102.12275 (v1), https://arxiv.org/abs/2102.12275.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12275.Defs
public import Mathlib.Analysis.Analytic.Basic

import TauCeti.Analysis.Polynomial.SimpleRoots.Covering
import TauCeti.Topology.Covering.Convex
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Analytic Continuation of the Chord Length Function for `arXiv:2102.12275v1`

This module formalizes Section 4 of Mark Agranovsky's paper *"Domains with radical-polynomial
X-ray transform"* (`arXiv:2102.12275v1`), proved under standard Lean axioms.

## Main declarations

- `toComplexVec`, `complexCurve`, `complexLine`, `complexDot`, `polyGrad`: complexification of
  $\mathbb{R}^2$, the complexified boundary curve $\Gamma^{\mathbb{C}}$, complex affine lines
  $X(\xi, t)$, and polynomial gradients.
- `rotToE1`: proper orthogonal rotation aligning a unit vector $\xi_0$ with $e_1 = (0, 1)$.
- `transversal_of_mem_frontier_Ioo`: automatic transversality along non-extreme slices of a
  smooth semi-algebraic convex body.
- `lemma_path`: construction of a ray $T$ from $t_0$ to $\infty$, a convex open neighborhood
  $U \supset T$, and analytic boundary branches $F^a, F^b : U \to \mathbb{C}^2$ (`\label{L:path}`).
- `lemma_ext`: analytic continuation identity $P(\xi_0, t) = \langle \xi_0^\perp, F^a(t) -
  F^b(t) \rangle^m$ on $U$ (`\label{L:ext}`, `\label{L:P=F}`).
-/

public section

namespace Papers.arxiv_2102_12275

open InnerProductSpace MeasureTheory Set
open scoped InnerProductSpace Polynomial RealInnerProductSpace

/-! ### 1. Complexification definitions and analyticity helpers -/

section Complexification

/-- Canonical embedding $\mathbb{R}^2 \hookrightarrow \mathbb{C}^2$. -/
def toComplexVec (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℂ :=
  fun i ↦ (x.ofLp i : ℂ)

/-- Function-level definitional equality for `toComplexVec`. -/
theorem toComplexVec_def :
    toComplexVec = fun (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦ (x.ofLp i : ℂ) := by rfl

/-- Coordinate evaluation of `toComplexVec`. -/
@[simp]
theorem toComplexVec_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    toComplexVec x i = (x.ofLp i : ℂ) := by rfl

/-- `toComplexVec` is injective. -/
theorem toComplexVec_injective : Function.Injective toComplexVec := by
  intro x y hxy
  ext i
  exact Complex.ofReal_injective (congrFun hxy i)

@[simp]
theorem toComplexVec_add (x y : EuclideanSpace ℝ (Fin 2)) :
    toComplexVec (x + y) = toComplexVec x + toComplexVec y := by
  ext i; simp

@[simp]
theorem toComplexVec_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    toComplexVec (x - y) = toComplexVec x - toComplexVec y := by
  ext i; simp

@[simp]
theorem toComplexVec_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    toComplexVec (c • x) = (c : ℂ) • toComplexVec x := by
  ext i; simp

/-- Complex algebraic curve $\Gamma^{\mathbb{C}} = \{z \in \mathbb{C}^2 : Q(z) = 0\}$. -/
def complexCurve (Q : MvPolynomial (Fin 2) ℝ) : Set (Fin 2 → ℂ) :=
  {z | MvPolynomial.eval z (MvPolynomial.map Complex.ofRealHom Q) = 0}

/-- Definitional unfolding of `complexCurve`. -/
theorem complexCurve_def (Q : MvPolynomial (Fin 2) ℝ) :
    complexCurve Q = {z | MvPolynomial.eval z (MvPolynomial.map Complex.ofRealHom Q) = 0} := by
  rfl

/-- Membership characterization for `complexCurve`. -/
@[simp]
theorem mem_complexCurve_iff {Q : MvPolynomial (Fin 2) ℝ} {z : Fin 2 → ℂ} :
    z ∈ complexCurve Q ↔ MvPolynomial.eval z (MvPolynomial.map Complex.ofRealHom Q) = 0 := by
  rfl

/-- Real vectors in `complexCurve Q` correspond to real zeros of `Q`. -/
theorem toComplexVec_mem_complexCurve_iff {Q : MvPolynomial (Fin 2) ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    toComplexVec x ∈ complexCurve Q ↔ MvPolynomial.eval (WithLp.ofLp x) Q = 0 := by
  rw [mem_complexCurve_iff]
  have hev : MvPolynomial.eval (toComplexVec x) (MvPolynomial.map Complex.ofRealHom Q) =
      Complex.ofRealHom (MvPolynomial.eval (WithLp.ofLp x) Q) := by
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add P₁ P₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | mul_X P i ih => simp [ih]
  rw [hev]
  exact Complex.ofReal_eq_zero

/-- $\mathbb{C}$-bilinear pairing $\langle v, z \rangle = v_0 z_0 + v_1 z_1$ for
$v \in \mathbb{R}^2$, $z \in \mathbb{C}^2$. -/
def complexDot (v : EuclideanSpace ℝ (Fin 2)) (z : Fin 2 → ℂ) : ℂ :=
  (v.ofLp 0 : ℂ) * z 0 + (v.ofLp 1 : ℂ) * z 1

/-- Function-level definitional equality for `complexDot`. -/
theorem complexDot_def (v : EuclideanSpace ℝ (Fin 2)) :
    complexDot v = fun z ↦ (v.ofLp 0 : ℂ) * z 0 + (v.ofLp 1 : ℂ) * z 1 := by rfl

/-- Pointwise evaluation of `complexDot`. -/
@[simp]
theorem complexDot_apply (v : EuclideanSpace ℝ (Fin 2)) (z : Fin 2 → ℂ) :
    complexDot v z = (v.ofLp 0 : ℂ) * z 0 + (v.ofLp 1 : ℂ) * z 1 := by rfl

/-- On real vectors, `complexDot` reduces to the real Euclidean inner product. -/
theorem complexDot_toComplexVec (v x : EuclideanSpace ℝ (Fin 2)) :
    complexDot v (toComplexVec x) = (⟪x, v⟫_ℝ : ℂ) := by
  rw [complexDot_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [toComplexVec_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_add,
    Complex.ofReal_mul]

/-- Additivity of `complexDot` in its second argument. -/
theorem complexDot_add (v : EuclideanSpace ℝ (Fin 2)) (z w : Fin 2 → ℂ) :
    complexDot v (z + w) = complexDot v z + complexDot v w := by
  simp only [complexDot_apply, Pi.add_apply]; ring

/-- Linearity under subtraction of `complexDot` in its second argument. -/
theorem complexDot_sub (v : EuclideanSpace ℝ (Fin 2)) (z w : Fin 2 → ℂ) :
    complexDot v (z - w) = complexDot v z - complexDot v w := by
  simp only [complexDot_apply, Pi.sub_apply]; ring

/-- Homogeneous $\mathbb{C}$-scaling of `complexDot` in its second argument. -/
theorem complexDot_smul (v : EuclideanSpace ℝ (Fin 2)) (c : ℂ) (z : Fin 2 → ℂ) :
    complexDot v (c • z) = c * complexDot v z := by
  simp only [complexDot_apply, Pi.smul_apply, smul_eq_mul]; ring

private noncomputable def complexDotCLM (v : EuclideanSpace ℝ (Fin 2)) : (Fin 2 → ℂ) →L[ℂ] ℂ :=
  (v.ofLp 0 : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0 +
    (v.ofLp 1 : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1

private lemma complexDotCLM_apply (v : EuclideanSpace ℝ (Fin 2)) (z : Fin 2 → ℂ) :
    complexDotCLM v z = complexDot v z := by
  simp [complexDotCLM, complexDot_apply]

/-- Analyticity composition helper for `complexDot v`. -/
theorem analyticAt_complexDot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : EuclideanSpace ℝ (Fin 2)) {F : E → Fin 2 → ℂ} {x₀ : E}
    (hF : AnalyticAt ℂ F x₀) :
    AnalyticAt ℂ (fun x ↦ complexDot v (F x)) x₀ := by
  have hL : AnalyticAt ℂ (fun x ↦ complexDotCLM v (F x)) x₀ :=
    (complexDotCLM v).analyticAt (F x₀) |>.comp hF
  simpa only [complexDotCLM_apply] using hL

/-- Analyticity on a neighborhood composition helper for `complexDot v`. -/
theorem analyticOnNhd_complexDot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : EuclideanSpace ℝ (Fin 2)) {F : E → Fin 2 → ℂ} {U : Set E}
    (hF : AnalyticOnNhd ℂ F U) :
    AnalyticOnNhd ℂ (fun x ↦ complexDot v (F x)) U :=
  fun x hx ↦ analyticAt_complexDot v (hF x hx)

/-- Complex affine line $X(\xi, t) = \{z \in \mathbb{C}^2 : \xi_0 z_0 + \xi_1 z_1 = t\}$. -/
def complexLine (ξ : EuclideanSpace ℝ (Fin 2)) (t : ℂ) : Set (Fin 2 → ℂ) :=
  {z | (ξ.ofLp 0 : ℂ) * z 0 + (ξ.ofLp 1 : ℂ) * z 1 = t}

/-- Definitional unfolding of `complexLine`. -/
theorem complexLine_def (ξ : EuclideanSpace ℝ (Fin 2)) (t : ℂ) :
    complexLine ξ t = {z | (ξ.ofLp 0 : ℂ) * z 0 + (ξ.ofLp 1 : ℂ) * z 1 = t} := by rfl

/-- Membership characterization for `complexLine`. -/
@[simp]
theorem mem_complexLine_iff {ξ : EuclideanSpace ℝ (Fin 2)} {t : ℂ} {z : Fin 2 → ℂ} :
    z ∈ complexLine ξ t ↔ (ξ.ofLp 0 : ℂ) * z 0 + (ξ.ofLp 1 : ℂ) * z 1 = t := by rfl

/-- Membership characterization for `complexLine` in terms of `complexDot`. -/
theorem mem_complexLine_iff_complexDot {ξ : EuclideanSpace ℝ (Fin 2)} {t : ℂ} {z : Fin 2 → ℂ} :
    z ∈ complexLine ξ t ↔ complexDot ξ z = t := by
  rw [mem_complexLine_iff, complexDot_apply]

/-- Real polynomial gradient $\nabla Q(x) = (\partial_0 Q(x), \partial_1 Q(x))$
in $\mathbb{R}^2$. -/
noncomputable def polyGrad (Q : MvPolynomial (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i Q)

/-- Function-level definitional equality for `polyGrad`. -/
theorem polyGrad_def (Q : MvPolynomial (Fin 2) ℝ) :
    polyGrad Q = fun x ↦
      WithLp.toLp 2 fun i ↦ MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i Q) := by rfl

/-- Coordinate evaluation of `polyGrad`. -/
@[simp]
theorem polyGrad_apply_ofLp (Q : MvPolynomial (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (polyGrad Q x).ofLp i = MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i Q) := by rfl

end Complexification

/-! ### 2. Rotation to $e_1$, transversality, and discriminant nonvanishing -/

section RotationAndDiscriminant

private lemma norm_sq_eq_one_two {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    ξ.ofLp 0 ^ 2 + ξ.ofLp 1 ^ 2 = 1 := by
  have hsq : ‖ξ‖ ^ 2 = 1 := by rw [hξ, one_pow]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hsq
  simpa [Real.norm_eq_abs, sq_abs] using hsq

private lemma inner_two_real (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma rotToE1_norm_sq (ξ₀ : EuclideanSpace ℝ (Fin 2)) (hξ₀ : ‖ξ₀‖ = 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖WithLp.toLp 2 ![⟪x, -perpUnit2 ξ₀⟫_ℝ, ⟪x, ξ₀⟫_ℝ]‖ ^ 2 = ‖x‖ ^ 2 := by
  have h1 := norm_sq_eq_one_two hξ₀
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Fin.isValue, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    inner_two_real, PiLp.neg_apply, perpUnit2_ofLp_zero, perpUnit2_ofLp_one]
  linear_combination (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * h1

/-- Proper orthogonal rotation in $\mathbb{R}^2$ sending $-\xi_0^\perp \mapsto (1, 0)$ and
$\xi_0 \mapsto (0, 1)$. -/
noncomputable def rotToE1 (ξ₀ : EuclideanSpace ℝ (Fin 2)) (hξ₀ : ‖ξ₀‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![⟪x, -perpUnit2 ξ₀⟫_ℝ, ⟪x, ξ₀⟫_ℝ]
  map_add' x y := by
    ext i; fin_cases i <;> simp [inner_add_left, add_comm]
  map_smul' c x := by
    ext i; fin_cases i <;> simp [inner_smul_left]
  invFun y := y.ofLp 0 • (-perpUnit2 ξ₀) + y.ofLp 1 • ξ₀
  left_inv x := by
    have h1 := norm_sq_eq_one_two hξ₀
    ext i; fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, perpUnit2_ofLp_zero,
        perpUnit2_ofLp_one, inner_two_real]
      linear_combination x.ofLp 0 * h1
    · simp only [Fin.isValue, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, perpUnit2_ofLp_zero,
        perpUnit2_ofLp_one, inner_two_real]
      linear_combination x.ofLp 1 * h1
  right_inv y := by
    have h1 := norm_sq_eq_one_two hξ₀
    ext i; fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, PiLp.add_apply, PiLp.smul_apply,
        PiLp.neg_apply, smul_eq_mul, perpUnit2_ofLp_zero, perpUnit2_ofLp_one, inner_two_real]
      linear_combination y.ofLp 0 * h1
    · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, perpUnit2_ofLp_zero,
        perpUnit2_ofLp_one, inner_two_real]
      linear_combination y.ofLp 1 * h1
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (rotToE1_norm_sq ξ₀ hξ₀ x)

/-- Function-level definitional equality for `rotToE1`. -/
theorem rotToE1_def (ξ₀ : EuclideanSpace ℝ (Fin 2)) (hξ₀ : ‖ξ₀‖ = 1) :
    (rotToE1 ξ₀ hξ₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      fun x ↦ WithLp.toLp 2 ![⟪x, -perpUnit2 ξ₀⟫_ℝ, ⟪x, ξ₀⟫_ℝ] := by rfl

@[simp]
theorem rotToE1_apply_zero (ξ₀ : EuclideanSpace ℝ (Fin 2)) (hξ₀ : ‖ξ₀‖ = 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (rotToE1 ξ₀ hξ₀ x).ofLp 0 = ⟪x, -perpUnit2 ξ₀⟫_ℝ := by rfl

@[simp]
theorem rotToE1_apply_one (ξ₀ : EuclideanSpace ℝ (Fin 2)) (hξ₀ : ‖ξ₀‖ = 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (rotToE1 ξ₀ hξ₀ x).ofLp 1 = ⟪x, ξ₀⟫_ℝ := by rfl

@[simp]
theorem rotToE1_symm_apply (ξ₀ : EuclideanSpace ℝ (Fin 2)) (hξ₀ : ‖ξ₀‖ = 1)
    (y : EuclideanSpace ℝ (Fin 2)) :
    (rotToE1 ξ₀ hξ₀).symm y = y.ofLp 0 • (-perpUnit2 ξ₀) + y.ofLp 1 • ξ₀ := by rfl

@[simp]
theorem rotToE1_self (ξ₀ : EuclideanSpace ℝ (Fin 2)) (hξ₀ : ‖ξ₀‖ = 1) :
    rotToE1 ξ₀ hξ₀ ξ₀ = EuclideanSpace.single 1 1 := by
  ext i; fin_cases i
  · simp [inner_neg_right, inner_perpUnit2_right]
  · simp [hξ₀]

@[simp]
theorem rotToE1_neg_perp (ξ₀ : EuclideanSpace ℝ (Fin 2)) (hξ₀ : ‖ξ₀‖ = 1) :
    rotToE1 ξ₀ hξ₀ (-perpUnit2 ξ₀) = EuclideanSpace.single 0 1 := by
  ext i; fin_cases i
  · simp [hξ₀]
  · simp [inner_perpUnit2_left]

theorem rotToE1_perp (ξ₀ : EuclideanSpace ℝ (Fin 2)) (hξ₀ : ‖ξ₀‖ = 1) :
    rotToE1 ξ₀ hξ₀ (perpUnit2 ξ₀) = -EuclideanSpace.single 0 1 := by
  rw [← neg_neg (perpUnit2 ξ₀), map_neg, rotToE1_neg_perp]

private lemma hasFDerivAt_mvEval (Q : MvPolynomial (Fin 2) ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval (WithLp.ofLp x) Q)
      (innerSL ℝ (polyGrad Q a)) a := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have hgrad : polyGrad (MvPolynomial.C c) a = 0 := by ext i; simp
    simpa [hgrad] using hasFDerivAt_const c a
  | add P₁ P₂ ih₁ ih₂ =>
    have hgrad : polyGrad (P₁ + P₂) a = polyGrad P₁ a + polyGrad P₂ a := by
      ext i; simp
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        MvPolynomial.eval (WithLp.ofLp x) (P₁ + P₂)) =
        (fun x ↦ MvPolynomial.eval (WithLp.ofLp x) P₁ +
          MvPolynomial.eval (WithLp.ofLp x) P₂) := by
      ext x; simp
    rw [hfun, hgrad, map_add]
    exact ih₁.add ih₂
  | mul_X P j ih =>
    have hj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp j)
        (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) a := by
      have hlin : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp j) =
          innerSL ℝ (EuclideanSpace.single j (1 : ℝ)) := by
        ext x
        change x.ofLp j = ⟪EuclideanSpace.single j (1 : ℝ), x⟫_ℝ
        rw [real_inner_comm, PiLp.inner_apply, Finset.sum_eq_single j
          (fun k _ hk ↦ by simp [EuclideanSpace.single, hk])
          (fun hk ↦ absurd (Finset.mem_univ j) hk)]
        simp [EuclideanSpace.single]
      rw [hlin]
      exact ContinuousLinearMap.hasFDerivAt _
    have hmul := ih.mul hj
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        MvPolynomial.eval (WithLp.ofLp x) (P * MvPolynomial.X j)) =
        (fun x ↦ MvPolynomial.eval (WithLp.ofLp x) P * x.ofLp j) := by
      ext x; simp
    have hgrad : polyGrad (P * MvPolynomial.X j) a =
        a.ofLp j • polyGrad P a +
          MvPolynomial.eval (WithLp.ofLp a) P • EuclideanSpace.single j (1 : ℝ) := by
      ext i
      simp only [polyGrad_apply_ofLp, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
        map_add, map_mul, MvPolynomial.eval_X, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.single, Pi.single_apply]
      by_cases hij : j = i
      · subst hij; simp [mul_comm]
      · simp [hij, Ne.symm hij, mul_comm]
    rw [hfun, hgrad, map_add, map_smul, map_smul, add_comm]
    exact hmul

private lemma convexOn_right_lipschitz {a b t₀ ε : ℝ} {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ (Ioo a b) φ) (ht₀ : t₀ ∈ Ioo a b) (hε : 0 < ε)
    (hm : t₀ - ε ∈ Ioo a b) (hp : t₀ + ε ∈ Ioo a b)
    {h : ℝ} (hh0 : 0 ≤ h) (hhε : h ≤ ε) :
    |φ (t₀ + h) - φ t₀| ≤ ((|φ (t₀ + ε) - φ t₀| + |φ (t₀ - ε) - φ t₀|) / ε) * h := by
  rcases eq_or_lt_of_le hh0 with rfl | hh_pos
  · simp
  let M : ℝ := (|φ (t₀ + ε) - φ t₀| + |φ (t₀ - ε) - φ t₀|) / ε
  have h_up : φ (t₀ + h) - φ t₀ ≤ (h / ε) * (φ (t₀ + ε) - φ t₀) := by
    have hc := hφ.2 ht₀ hp (sub_nonneg.mpr ((div_le_one hε).mpr hhε)) (by positivity)
      (by ring : (1 - h / ε) + h / ε = 1)
    have heq : (1 - h / ε) • t₀ + (h / ε) • (t₀ + ε) = t₀ + h := by
      simp only [smul_eq_mul]; field_simp [hε.ne']; ring
    rw [heq] at hc; simp only [smul_eq_mul] at hc; linarith
  have h_lo : (h / ε) * (φ t₀ - φ (t₀ - ε)) ≤ φ (t₀ + h) - φ t₀ := by
    have hden : 0 < ε + h := by linarith
    have ht_h : t₀ + h ∈ Ioo a b := ⟨by linarith [ht₀.1], by linarith [hp.2]⟩
    have hc := hφ.2 hm ht_h (by positivity) (by positivity)
      (by field_simp [hden.ne']; ring : h / (ε + h) + ε / (ε + h) = 1)
    have heq : (h / (ε + h)) • (t₀ - ε) + (ε / (ε + h)) • (t₀ + h) = t₀ := by
      simp only [smul_eq_mul]; field_simp [hden.ne']; ring
    rw [heq] at hc; simp only [smul_eq_mul] at hc
    have hmul : (ε + h) * φ t₀ ≤ h * φ (t₀ - ε) + ε * φ (t₀ + h) := by
      have h1 := mul_le_mul_of_nonneg_left hc hden.le
      have h2 : (ε + h) * (h / (ε + h) * φ (t₀ - ε) + ε / (ε + h) * φ (t₀ + h)) =
          h * φ (t₀ - ε) + ε * φ (t₀ + h) := by field_simp [hden.ne']
      linarith
    have h3 : h * (φ t₀ - φ (t₀ - ε)) ≤ ε * (φ (t₀ + h) - φ t₀) := by linarith
    calc (h / ε) * (φ t₀ - φ (t₀ - ε)) = (h * (φ t₀ - φ (t₀ - ε))) / ε := by ring
      _ ≤ (ε * (φ (t₀ + h) - φ t₀)) / ε := div_le_div_of_nonneg_right h3 hε.le
      _ = φ (t₀ + h) - φ t₀ := by field_simp [hε.ne']
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 := le_abs_self (φ (t₀ - ε) - φ t₀)
    have h2 : -(h / ε * (|φ (t₀ + ε) - φ t₀| + |φ (t₀ - ε) - φ t₀|)) ≤
        h / ε * (φ t₀ - φ (t₀ - ε)) := by
      nlinarith [div_nonneg hh_pos.le hε.le, abs_nonneg (φ (t₀ + ε) - φ t₀)]
    calc -(M * h) = -(h / ε * (|φ (t₀ + ε) - φ t₀| + |φ (t₀ - ε) - φ t₀|)) := by dsimp [M]; ring
      _ ≤ h / ε * (φ t₀ - φ (t₀ - ε)) := h2
      _ ≤ φ (t₀ + h) - φ t₀ := h_lo
  · have h1 := le_abs_self (φ (t₀ + ε) - φ t₀)
    have h2 : h / ε * (φ (t₀ + ε) - φ t₀) ≤
        h / ε * (|φ (t₀ + ε) - φ t₀| + |φ (t₀ - ε) - φ t₀|) := by
      nlinarith [div_nonneg hh_pos.le hε.le, abs_nonneg (φ (t₀ - ε) - φ t₀)]
    calc φ (t₀ + h) - φ t₀ ≤ h / ε * (φ (t₀ + ε) - φ t₀) := h_up
      _ ≤ h / ε * (|φ (t₀ + ε) - φ t₀| + |φ (t₀ - ε) - φ t₀|) := h2
      _ = M * h := by dsimp [M]; ring

private lemma convexOn_lipschitz_local {a b t₀ : ℝ} {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ (Ioo a b) φ) (ht₀ : t₀ ∈ Ioo a b) :
    ∃ ε > 0, ∃ M ≥ 0, Icc (t₀ - ε) (t₀ + ε) ⊆ Ioo a b ∧
      ∀ h : ℝ, |h| ≤ ε → |φ (t₀ + h) - φ t₀| ≤ M * |h| := by
  let ε : ℝ := min (t₀ - a) (b - t₀) / 2
  have hmin : 0 < min (t₀ - a) (b - t₀) := lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2)
  have hε : 0 < ε := half_pos hmin
  have hsub : Icc (t₀ - ε) (t₀ + ε) ⊆ Ioo a b := fun t ht ↦ by
    have h1 : ε ≤ (t₀ - a) / 2 := by dsimp [ε]; linarith [min_le_left (t₀ - a) (b - t₀)]
    have h2 : ε ≤ (b - t₀) / 2 := by dsimp [ε]; linarith [min_le_right (t₀ - a) (b - t₀)]
    exact ⟨by linarith [ht.1, ht₀.1], by linarith [ht.2, ht₀.2]⟩
  have hm : t₀ - ε ∈ Ioo a b := hsub (left_mem_Icc.mpr (by linarith))
  have hp : t₀ + ε ∈ Ioo a b := hsub (right_mem_Icc.mpr (by linarith))
  let M : ℝ := (|φ (t₀ + ε) - φ t₀| + |φ (t₀ - ε) - φ t₀|) / ε
  refine ⟨ε, hε, M, by positivity, hsub, fun h hh ↦ ?_⟩
  rcases le_or_gt 0 h with hh0 | hh_neg
  · rw [abs_of_nonneg hh0] at hh ⊢
    exact convexOn_right_lipschitz hφ ht₀ hε hm hp hh0 hh
  · let ψ : ℝ → ℝ := fun t ↦ φ (2 * t₀ - t)
    have hψ : ConvexOn ℝ (Ioo (2 * t₀ - b) (2 * t₀ - a)) ψ := by
      refine ⟨convex_Ioo _ _, fun x hx y hy u v hu hv huv ↦ ?_⟩
      dsimp [ψ]
      rw [show 2 * t₀ - (u * x + v * y) = u * (2 * t₀ - x) + v * (2 * t₀ - y) by
        linear_combination -(2 * t₀) * huv]
      exact hφ.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩ ⟨by linarith [hy.2], by linarith [hy.1]⟩
        hu hv huv
    have hr := convexOn_right_lipschitz (a := 2 * t₀ - b) (b := 2 * t₀ - a) (t₀ := t₀)
      hψ ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩ hε
      ⟨by linarith [hp.2], by linarith [hp.1]⟩ ⟨by linarith [hm.2], by linarith [hm.1]⟩
      (neg_nonneg.mpr hh_neg.le) (by rwa [abs_of_neg hh_neg] at hh)
    have hM_eq : (|ψ (t₀ + ε) - ψ t₀| + |ψ (t₀ - ε) - ψ t₀|) / ε = M := by
      simp only [ψ, show 2 * t₀ - (t₀ + ε) = t₀ - ε by ring,
        show 2 * t₀ - t₀ = t₀ by ring, show 2 * t₀ - (t₀ - ε) = t₀ + ε by ring, M, add_comm]
    have hsub_eq : ψ (t₀ + -h) - ψ t₀ = φ (t₀ + h) - φ t₀ := by
      simp only [ψ, show 2 * t₀ - (t₀ + -h) = t₀ + h by ring,
        show 2 * t₀ - t₀ = t₀ by ring]
    rwa [hM_eq, hsub_eq, ← abs_of_neg hh_neg] at hr

private lemma eq_inner_smul_perpUnit2_of_inner_eq_zero {ξ₀ : EuclideanSpace ℝ (Fin 2)}
    (hξ₀ : ‖ξ₀‖ = 1) {v : EuclideanSpace ℝ (Fin 2)} (hv : ⟪v, ξ₀⟫_ℝ = 0) :
    v = ⟪v, perpUnit2 ξ₀⟫_ℝ • perpUnit2 ξ₀ := by
  have h1 := norm_sq_eq_one_two hξ₀
  have hv0 : v.ofLp 0 * ξ₀.ofLp 0 + v.ofLp 1 * ξ₀.ofLp 1 = 0 := by
    simpa [inner_two_real] using hv
  ext i; fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, perpUnit2_ofLp_zero,
      perpUnit2_ofLp_one, inner_two_real]
    linear_combination -v.ofLp 0 * h1 + ξ₀.ofLp 0 * hv0
  · simp only [Fin.isValue, Fin.mk_one, PiLp.smul_apply, smul_eq_mul, perpUnit2_ofLp_zero,
      perpUnit2_ofLp_one, inner_two_real]
    linear_combination -v.ofLp 1 * h1 + ξ₀.ofLp 1 * hv0

private lemma frontier_slice_eq_chordLeft_or_chordRight {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ‖ξ₀‖ = 1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (rhoNeg K ξ₀) (rhoPos K ξ₀))
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ frontier K) (ha_line : ⟪a, ξ₀⟫_ℝ = t₀) :
    ⟪a, perpUnit2 ξ₀⟫_ℝ = chordLeft K ξ₀ t₀ ∨ ⟪a, perpUnit2 ξ₀⟫_ℝ = chordRight K ξ₀ t₀ := by
  let s : ℝ := ⟪a, perpUnit2 ξ₀⟫_ℝ
  have ha_eq : t₀ • ξ₀ + s • perpUnit2 ξ₀ = a := by
    have hsub : a - t₀ • ξ₀ = s • perpUnit2 ξ₀ := by
      have h1 := eq_inner_smul_perpUnit2_of_inner_eq_zero hξ₀ (v := a - t₀ • ξ₀) (by
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, hξ₀, one_pow, mul_one, ha_line, sub_self])
      simpa [s, inner_sub_left, inner_smul_left, inner_perpUnit2_right] using h1
    rw [← hsub]; abel
  have hs_K : s ∈ {u : ℝ | t₀ • ξ₀ + u • perpUnit2 ξ₀ ∈ K} := by
    change t₀ • ξ₀ + s • perpUnit2 ξ₀ ∈ K
    rw [ha_eq]
    exact (hK.isClosed.closure_eq ▸ frontier_subset_closure ha)
  have hs_nint : s ∉ {u : ℝ | t₀ • ξ₀ + u • perpUnit2 ξ₀ ∈ interior K} := by
    change t₀ • ξ₀ + s • perpUnit2 ξ₀ ∉ interior K
    rw [ha_eq]
    exact ha.2
  rw [slice_eq_Icc_chordLeft_chordRight hK hξ₀ ht₀] at hs_K
  rw [slice_interior_eq_Ioo_chordLeft_chordRight hK hξ₀ ht₀] at hs_nint
  rcases eq_or_lt_of_le hs_K.1 with h1 | h1
  · exact Or.inl h1.symm
  · rcases eq_or_lt_of_le hs_K.2 with h2 | h2
    · exact Or.inr h2
    · exact False.elim (hs_nint ⟨h1, h2⟩)

/-- At every interior slice level $t_0 \in (\rho_-(\xi_0), \rho_+(\xi_0))$ of a smooth
semi-algebraic convex body, both boundary intersection points are transversal to
$\{\langle x, \xi_0 \rangle = t_0\}$. -/
theorem transversal_of_mem_frontier_Ioo {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {Q : MvPolynomial (Fin 2) ℝ}
    (hQ_zero : ∀ x ∈ frontier K, MvPolynomial.eval (WithLp.ofLp x) Q = 0)
    (hQ_grad : ∀ x ∈ frontier K, ∃ i : Fin 2,
      MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i Q) ≠ 0)
    {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ‖ξ₀‖ = 1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (rhoNeg K ξ₀) (rhoPos K ξ₀))
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ frontier K) (ha_line : ⟪a, ξ₀⟫_ℝ = t₀) :
    ⟪perpUnit2 ξ₀, polyGrad Q a⟫_ℝ ≠ 0 := by
  intro hzero
  have hf := hasFDerivAt_mvEval Q a
  have hl := hf.isLittleO
  have heq_a : ∀ s : ℝ, t₀ • ξ₀ + s • perpUnit2 ξ₀ = a →
      ∀ (φ : ℝ → ℝ) (hφ_val : φ t₀ = s)
        (hφ_fr : ∀ t ∈ Ioo (rhoNeg K ξ₀) (rhoPos K ξ₀), t • ξ₀ + φ t • perpUnit2 ξ₀ ∈ frontier K)
        (ε : ℝ) (hε : 0 < ε) (M : ℝ) (hM : 0 ≤ M)
        (hsub : Icc (t₀ - ε) (t₀ + ε) ⊆ Ioo (rhoNeg K ξ₀) (rhoPos K ξ₀))
        (hlip : ∀ h : ℝ, |h| ≤ ε → |φ (t₀ + h) - φ t₀| ≤ M * |h|),
      False := by
    intro s hs_eq φ hφ_val hφ_fr ε hε M hM hsub hlip
    have hgrad_perp : ⟪polyGrad Q a, perpUnit2 ξ₀⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact hzero
    have hgrad_ne : ⟪polyGrad Q a, ξ₀⟫_ℝ ≠ 0 := by
      intro hxi
      obtain ⟨i, hi⟩ := hQ_grad a ha
      apply hi
      have hpg : polyGrad Q a = 0 := by
        have h1 := eq_inner_smul_perpUnit2_of_inner_eq_zero hξ₀ hxi
        rw [hgrad_perp, zero_smul] at h1
        exact h1
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp i) hpg
      simpa [polyGrad_apply_ofLp] using h0
    let c : ℝ := |⟪polyGrad Q a, ξ₀⟫_ℝ|
    have hc : 0 < c := abs_pos.mpr hgrad_ne
    have hnorm_bound : ∀ h : ℝ, |h| ≤ ε →
        ‖((t₀ + h) • ξ₀ + φ (t₀ + h) • perpUnit2 ξ₀) - a‖ ≤ (1 + M) * |h| := fun h hh ↦ by
      have hdiff : ((t₀ + h) • ξ₀ + φ (t₀ + h) • perpUnit2 ξ₀) - a =
          h • ξ₀ + (φ (t₀ + h) - φ t₀) • perpUnit2 ξ₀ := by
        rw [← hs_eq, hφ_val]; module
      rw [hdiff]
      calc ‖h • ξ₀ + (φ (t₀ + h) - φ t₀) • perpUnit2 ξ₀‖
          ≤ ‖h • ξ₀‖ + ‖(φ (t₀ + h) - φ t₀) • perpUnit2 ξ₀‖ := norm_add_le _ _
        _ = |h| * 1 + |φ (t₀ + h) - φ t₀| * 1 := by
            rw [norm_smul, norm_smul, norm_perpUnit2, hξ₀, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |h| + M * |h| := by linarith [hlip h hh]
        _ = (1 + M) * |h| := by ring
    have hδ_pos : 0 < c / (2 * (1 + M)) := by positivity
    rw [Asymptotics.isLittleO_iff] at hl
    obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.mp (hl hδ_pos)
    let h : ℝ := min (ε / 2) (r / (2 * (1 + M)))
    have hh_pos : 0 < h := lt_min (half_pos hε) (by positivity)
    have hh_le : |h| ≤ ε := by
      rw [abs_of_pos hh_pos]; linarith [min_le_left (ε / 2) (r / (2 * (1 + M)))]
    let x : EuclideanSpace ℝ (Fin 2) := (t₀ + h) • ξ₀ + φ (t₀ + h) • perpUnit2 ξ₀
    have hx_fr : x ∈ frontier K := hφ_fr (t₀ + h) (hsub ⟨by linarith [abs_le.mp hh_le],
      by linarith [abs_le.mp hh_le]⟩)
    have hx_dist : dist x a < r := by
      rw [dist_eq_norm]
      calc ‖x - a‖ ≤ (1 + M) * |h| := hnorm_bound h hh_le
        _ = (1 + M) * h := by rw [abs_of_pos hh_pos]
        _ ≤ (1 + M) * (r / (2 * (1 + M))) := by
            gcongr; exact min_le_right _ _
        _ = r / 2 := by field_simp [show (1 + M) ≠ 0 by positivity]
        _ < r := half_lt_self hr
    have hbound := hr_ball hx_dist
    have hQx : MvPolynomial.eval (WithLp.ofLp x) Q = 0 := hQ_zero x hx_fr
    have hQa : MvPolynomial.eval (WithLp.ofLp a) Q = 0 := hQ_zero a ha
    have hinner : innerSL ℝ (polyGrad Q a) (x - a) = h * ⟪polyGrad Q a, ξ₀⟫_ℝ := by
      have hdiff : x - a = h • ξ₀ + (φ (t₀ + h) - φ t₀) • perpUnit2 ξ₀ := by
        dsimp [x]; rw [← hs_eq, hφ_val]; module
      change ⟪polyGrad Q a, x - a⟫_ℝ = h * ⟪polyGrad Q a, ξ₀⟫_ℝ
      rw [hdiff, inner_add_right, inner_smul_right, inner_smul_right, hgrad_perp, mul_zero,
        add_zero]
    rw [hQx, hQa, sub_zero, zero_sub, hinner, norm_neg, Real.norm_eq_abs, abs_mul,
      abs_of_pos hh_pos] at hbound
    have hfin : h * c ≤ (c / 2) * h := by
      calc h * c ≤ (c / (2 * (1 + M))) * ‖x - a‖ := hbound
        _ ≤ (c / (2 * (1 + M))) * ((1 + M) * h) := by
            gcongr; simpa [abs_of_pos hh_pos] using hnorm_bound h hh_le
        _ = (c / 2) * h := by field_simp [show (1 + M) ≠ 0 by positivity]
    nlinarith
  have ha_dec : t₀ • ξ₀ + ⟪a, perpUnit2 ξ₀⟫_ℝ • perpUnit2 ξ₀ = a := by
    have hsub : a - t₀ • ξ₀ = ⟪a, perpUnit2 ξ₀⟫_ℝ • perpUnit2 ξ₀ := by
      have h1 := eq_inner_smul_perpUnit2_of_inner_eq_zero hξ₀ (v := a - t₀ • ξ₀) (by
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, hξ₀, one_pow, mul_one, ha_line, sub_self])
      simpa [inner_sub_left, inner_smul_left, inner_perpUnit2_right] using h1
    rw [← hsub]; abel
  rcases frontier_slice_eq_chordLeft_or_chordRight hK hξ₀ ht₀ ha ha_line with hs | hs
  · obtain ⟨ε, hε, M, hM, hsub, hlip⟩ :=
      convexOn_lipschitz_local (convexOn_chordLeft hK hξ₀) ht₀
    exact heq_a ⟪a, perpUnit2 ξ₀⟫_ℝ ha_dec (chordLeft K ξ₀) hs.symm
      (fun _ ht ↦ add_chordLeft_smul_mem_frontier hK hξ₀ ht) ε hε M hM hsub hlip
  · obtain ⟨ε, hε, M, hM, hsub, hlip⟩ :=
      convexOn_lipschitz_local (concaveOn_chordRight hK hξ₀).neg ht₀
    exact heq_a ⟪a, perpUnit2 ξ₀⟫_ℝ ha_dec (chordRight K ξ₀) hs.symm
      (fun _ ht ↦ add_chordRight_smul_mem_frontier hK hξ₀ ht) ε hε M hM hsub
      fun h hh ↦ by
        have h1 := hlip h hh
        simp only [Pi.neg_apply] at h1
        rwa [show -chordRight K ξ₀ (t₀ + h) - -chordRight K ξ₀ t₀ =
          -(chordRight K ξ₀ (t₀ + h) - chordRight K ξ₀ t₀) by ring, abs_neg] at h1

private noncomputable def unrotCoordsℝ (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![MvPolynomial.C (ξ₀.ofLp 1) * MvPolynomial.X 0 +
      MvPolynomial.C (ξ₀.ofLp 0) * MvPolynomial.X 1,
    -(MvPolynomial.C (ξ₀.ofLp 0) * MvPolynomial.X 0) +
      MvPolynomial.C (ξ₀.ofLp 1) * MvPolynomial.X 1]

private noncomputable def rotCoordsℝ (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![MvPolynomial.C (ξ₀.ofLp 1) * MvPolynomial.X 0 -
      MvPolynomial.C (ξ₀.ofLp 0) * MvPolynomial.X 1,
    MvPolynomial.C (ξ₀.ofLp 0) * MvPolynomial.X 0 +
      MvPolynomial.C (ξ₀.ofLp 1) * MvPolynomial.X 1]

private noncomputable def complexUnrot (ξ₀ : EuclideanSpace ℝ (Fin 2)) (z : Fin 2 → ℂ) :
    Fin 2 → ℂ :=
  ![z 0 * (ξ₀.ofLp 1 : ℂ) + z 1 * (ξ₀.ofLp 0 : ℂ),
    -(z 0 * (ξ₀.ofLp 0 : ℂ)) + z 1 * (ξ₀.ofLp 1 : ℂ)]

private lemma complexUnrot_toComplexVec (ξ₀ : EuclideanSpace ℝ (Fin 2)) (hξ₀ : ‖ξ₀‖ = 1)
    (y : EuclideanSpace ℝ (Fin 2)) :
    complexUnrot ξ₀ (toComplexVec y) = toComplexVec ((rotToE1 ξ₀ hξ₀).symm y) := by
  ext i; fin_cases i <;> simp [complexUnrot]

private lemma complexDot_complexUnrot (ξ₀ : EuclideanSpace ℝ (Fin 2)) (hξ₀ : ‖ξ₀‖ = 1)
    (w t : ℂ) : complexDot ξ₀ (complexUnrot ξ₀ ![w, t]) = t := by
  have h1 : (ξ₀.ofLp 0 : ℂ) ^ 2 + (ξ₀.ofLp 1 : ℂ) ^ 2 = 1 := by
    exact_mod_cast norm_sq_eq_one_two hξ₀
  simp only [complexDot_apply, complexUnrot, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination t * h1

private lemma eval_map_aeval_unrotCoords (ξ₀ : EuclideanSpace ℝ (Fin 2))
    (Q : MvPolynomial (Fin 2) ℝ) (z : Fin 2 → ℂ) :
    MvPolynomial.eval z
        (MvPolynomial.map Complex.ofRealHom (MvPolynomial.aeval (unrotCoordsℝ ξ₀) Q)) =
      MvPolynomial.eval (complexUnrot ξ₀ z) (MvPolynomial.map Complex.ofRealHom Q) := by
  let L : MvPolynomial (Fin 2) ℝ →+* ℂ :=
    (MvPolynomial.eval z).comp
      ((MvPolynomial.map Complex.ofRealHom).comp (MvPolynomial.aeval (unrotCoordsℝ ξ₀)).toRingHom)
  let R : MvPolynomial (Fin 2) ℝ →+* ℂ :=
    (MvPolynomial.eval (complexUnrot ξ₀ z)).comp (MvPolynomial.map Complex.ofRealHom)
  change L Q = R Q
  have hLR : L = R := MvPolynomial.ringHom_ext (fun r ↦ by simp [L, R]) fun i ↦ by
    fin_cases i <;>
      · simp [L, R, unrotCoordsℝ, complexUnrot, Complex.ofRealHom_eq_coe]; ring
  exact RingHom.congr_fun hLR Q

private lemma irreducible_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {x : R} (hx : Irreducible x) : Irreducible (e x) := by
  refine ⟨fun hu ↦ hx.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · rw [← e.symm_apply_apply x]; exact hu.map e.symm.toRingHom.toMonoidHom
  · have hmul : x = e.symm a * e.symm b := by rw [← map_mul, ← hab, e.symm_apply_apply]
    rcases hx.isUnit_or_isUnit hmul with ha | hb
    · left; rw [← e.apply_symm_apply a]; exact ha.map e.toRingHom.toMonoidHom
    · right; rw [← e.apply_symm_apply b]; exact hb.map e.toRingHom.toMonoidHom

private lemma irreducible_map_aeval_unrotCoords {ξ₀ : EuclideanSpace ℝ (Fin 2)}
    (hξ₀ : ‖ξ₀‖ = 1) {Q : MvPolynomial (Fin 2) ℝ}
    (hQ : Irreducible (MvPolynomial.map Complex.ofRealHom Q)) :
    Irreducible
      (MvPolynomial.map Complex.ofRealHom (MvPolynomial.aeval (unrotCoordsℝ ξ₀) Q)) := by
  let fC : Fin 2 → MvPolynomial (Fin 2) ℂ :=
    fun i ↦ MvPolynomial.map Complex.ofRealHom (unrotCoordsℝ ξ₀ i)
  let gC : Fin 2 → MvPolynomial (Fin 2) ℂ :=
    fun i ↦ MvPolynomial.map Complex.ofRealHom (rotCoordsℝ ξ₀ i)
  let ΦC : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval fC
  let ΨC : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval gC
  have h1ℂ : (MvPolynomial.C (ξ₀.ofLp 0 : ℂ) : MvPolynomial (Fin 2) ℂ) ^ 2 +
      MvPolynomial.C (ξ₀.ofLp 1 : ℂ) ^ 2 = 1 := by
    have h1 : (ξ₀.ofLp 0 : ℂ) ^ 2 + (ξ₀.ofLp 1 : ℂ) ^ 2 = 1 := by
      exact_mod_cast norm_sq_eq_one_two hξ₀
    rw [← map_pow, ← map_pow, ← map_add, h1, map_one]
  have hΨΦ : ∀ P, ΨC (ΦC P) = P := fun P ↦ AlgHom.congr_fun
    (MvPolynomial.algHom_ext (f := ΨC.comp ΦC) (g := AlgHom.id ℂ _) fun i ↦ by
      fin_cases i <;>
        · simp only [MvPolynomial.aeval_eq_bind₁, rotCoordsℝ, Fin.isValue, unrotCoordsℝ,
            Fin.zero_eta, Fin.mk_one, AlgHom.coe_comp, Function.comp_apply,
            MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, map_add, map_mul, MvPolynomial.map_C,
            Complex.ofRealHom_eq_coe, MvPolynomial.map_X, MvPolynomial.algHom_C,
            MvPolynomial.algebraMap_eq, map_sub, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            map_neg, AlgHom.coe_id, id_eq, ΨC, gC, ΦC, fC]
          first | linear_combination MvPolynomial.X 0 * h1ℂ
                | linear_combination MvPolynomial.X 1 * h1ℂ) P
  have hΦΨ : ∀ P, ΦC (ΨC P) = P := fun P ↦ AlgHom.congr_fun
    (MvPolynomial.algHom_ext (f := ΦC.comp ΨC) (g := AlgHom.id ℂ _) fun i ↦ by
      fin_cases i <;>
        · simp only [MvPolynomial.aeval_eq_bind₁, unrotCoordsℝ, Fin.isValue, rotCoordsℝ,
            Fin.zero_eta, Fin.mk_one, AlgHom.coe_comp, Function.comp_apply,
            MvPolynomial.bind₁_X_right, Matrix.cons_val_zero, map_sub, map_mul, MvPolynomial.map_C,
            Complex.ofRealHom_eq_coe, MvPolynomial.map_X, MvPolynomial.algHom_C,
            MvPolynomial.algebraMap_eq, map_add, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            map_neg, AlgHom.coe_id, id_eq, ΦC, fC, ΨC, gC]
          first | linear_combination MvPolynomial.X 0 * h1ℂ
                | linear_combination MvPolynomial.X 1 * h1ℂ) P
  let eC : MvPolynomial (Fin 2) ℂ ≃+* MvPolynomial (Fin 2) ℂ :=
    { toFun := ΦC, invFun := ΨC, left_inv := hΨΦ, right_inv := hΦΨ,
      map_mul' := ΦC.map_mul, map_add' := ΦC.map_add }
  have heq : MvPolynomial.map Complex.ofRealHom (MvPolynomial.aeval (unrotCoordsℝ ξ₀) Q) =
      eC (MvPolynomial.map Complex.ofRealHom Q) := by
    change ((MvPolynomial.map Complex.ofRealHom).comp
      (MvPolynomial.aeval (unrotCoordsℝ ξ₀)).toRingHom) Q =
      (eC.toRingHom.comp (MvPolynomial.map Complex.ofRealHom)) Q
    exact RingHom.congr_fun
      (MvPolynomial.ringHom_ext (fun r ↦ by simp [eC, ΦC]) fun i ↦ by simp [eC, ΦC, fC]) Q
  rw [heq]
  exact irreducible_of_ringEquiv eC hQ

private noncomputable def bivPolyOfRot (Q : MvPolynomial (Fin 2) ℝ)
    (ξ₀ : EuclideanSpace ℝ (Fin 2)) : (ℂ[X])[X] :=
  Polynomial.Bivariate.swap
    ((Polynomial.Bivariate.equivMvPolynomial ℂ).symm
      (MvPolynomial.map Complex.ofRealHom (MvPolynomial.aeval (unrotCoordsℝ ξ₀) Q)))

private lemma irreducible_bivPolyOfRot {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ‖ξ₀‖ = 1)
    {Q : MvPolynomial (Fin 2) ℝ} (hQ : Irreducible (MvPolynomial.map Complex.ofRealHom Q)) :
    Irreducible (bivPolyOfRot Q ξ₀) := by
  have hirr := irreducible_map_aeval_unrotCoords hξ₀ hQ
  have hirr1 := irreducible_of_ringEquiv
    (Polynomial.Bivariate.equivMvPolynomial ℂ).symm.toRingEquiv hirr
  exact irreducible_of_ringEquiv Polynomial.Bivariate.swap.toRingEquiv hirr1

private lemma eval_map_bivPolyOfRot (Q : MvPolynomial (Fin 2) ℝ)
    (ξ₀ : EuclideanSpace ℝ (Fin 2)) (t w : ℂ) :
    ((bivPolyOfRot Q ξ₀).map (Polynomial.evalRingHom t)).eval w =
      MvPolynomial.eval (complexUnrot ξ₀ ![w, t]) (MvPolynomial.map Complex.ofRealHom Q) := by
  rw [Polynomial.map_evalRingHom_eval, ← Polynomial.coe_aevalAeval_eq_evalEval]
  unfold bivPolyOfRot
  rw [Polynomial.Bivariate.aevalAeval_swap]
  have hcomp : ((Polynomial.aevalAeval (R := ℂ) (A := ℂ) w t).comp
      (Polynomial.Bivariate.equivMvPolynomial ℂ).symm.toAlgHom :
        MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ) = MvPolynomial.aeval ![w, t] := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp
  have h1 := AlgHom.congr_fun hcomp
    (MvPolynomial.map Complex.ofRealHom (MvPolynomial.aeval (unrotCoordsℝ ξ₀) Q))
  change (Polynomial.aevalAeval w t)
      ((Polynomial.Bivariate.equivMvPolynomial ℂ).symm
        (MvPolynomial.map Complex.ofRealHom (MvPolynomial.aeval (unrotCoordsℝ ξ₀) Q))) =
    MvPolynomial.aeval ![w, t]
      (MvPolynomial.map Complex.ofRealHom (MvPolynomial.aeval (unrotCoordsℝ ξ₀) Q)) at h1
  rw [h1]
  exact eval_map_aeval_unrotCoords ξ₀ Q ![w, t]

private lemma bivPolyOfRot_natDegree_ne_zero {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {Q : MvPolynomial (Fin 2) ℝ}
    (hQ_irr : Irreducible (MvPolynomial.map Complex.ofRealHom Q))
    (hQ_zero : ∀ x ∈ frontier K, MvPolynomial.eval (WithLp.ofLp x) Q = 0)
    {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ‖ξ₀‖ = 1) :
    (bivPolyOfRot Q ξ₀).natDegree ≠ 0 := by
  intro hd
  have hP_irr := irreducible_bivPolyOfRot hξ₀ hQ_irr
  have hC : bivPolyOfRot Q ξ₀ = Polynomial.C ((bivPolyOfRot Q ξ₀).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hd
  let e := rotToE1 ξ₀ hξ₀
  let K_rot : Set (EuclideanSpace ℝ (Fin 2)) := e '' K
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hK_rot : Convex.IsConvexBody K_rot :=
    hK.image_affineEquiv e.toAffineIsometryEquiv.toAffineEquiv
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₁_norm; norm_num at he₁_norm
  have hlt : rhoNeg K_rot e₁ < rhoPos K_rot e₁ := rhoNeg_lt_rhoPos hK_rot he₁_ne
  have himg_fr : frontier K_rot = e '' frontier K :=
    (e.toHomeomorph.image_frontier K).symm
  have hroots : ∀ t ∈ Ioo (rhoNeg K_rot e₁) (rhoPos K_rot e₁),
      ((bivPolyOfRot Q ξ₀).coeff 0).eval (t : ℂ) = 0 := fun t ht ↦ by
    let x := t • e₁ + chordLeft K_rot e₁ t • perpUnit2 e₁
    have hx_fr : x ∈ frontier K_rot := add_chordLeft_smul_mem_frontier hK_rot he₁_norm ht
    rw [himg_fr] at hx_fr
    rcases hx_fr with ⟨x₀, hx₀, hx₀_eq⟩
    have hx1 : (e x₀).ofLp 1 = t := by
      rw [hx₀_eq]; simp [x, e₁, perpUnit2_ofLp_one]
    have hvec : toComplexVec (e x₀) = ![((e x₀).ofLp 0 : ℂ), (t : ℂ)] := by
      ext i; fin_cases i <;> simp [hx1]
    have hcurve : toComplexVec x₀ ∈ complexCurve Q :=
      toComplexVec_mem_complexCurve_iff.mpr (hQ_zero x₀ hx₀)
    have hev := eval_map_bivPolyOfRot Q ξ₀ (t : ℂ) ((e x₀).ofLp 0 : ℂ)
    rw [hC, Polynomial.map_C, Polynomial.eval_C] at hev
    change ((bivPolyOfRot Q ξ₀).coeff 0).eval (t : ℂ) =
      MvPolynomial.eval (complexUnrot ξ₀ ![((e x₀).ofLp 0 : ℂ), (t : ℂ)])
        (MvPolynomial.map Complex.ofRealHom Q) at hev
    rw [hev, ← hvec, complexUnrot_toComplexVec ξ₀ hξ₀ (e x₀), e.symm_apply_apply]
    exact hcurve
  have hcoeff_zero : (bivPolyOfRot Q ξ₀).coeff 0 = 0 := by
    by_contra hne
    have hfin : {z : ℂ | ((bivPolyOfRot Q ξ₀).coeff 0).eval z = 0}.Finite :=
      (((bivPolyOfRot Q ξ₀).coeff 0).roots).toFinset.finite_toSet.subset fun z hz ↦ by
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
        exact hz
    have hfinR : {t : ℝ | ((bivPolyOfRot Q ξ₀).coeff 0).eval (t : ℂ) = 0}.Finite :=
      hfin.preimage Complex.ofReal_injective.injOn
    exact (Set.Ioo_infinite hlt).not_finite (hfinR.subset hroots)
  rw [hcoeff_zero, Polynomial.C_0] at hC
  exact hP_irr.ne_zero hC

private lemma bivPolyOfRot_discr_ne_zero {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {Q : MvPolynomial (Fin 2) ℝ}
    (hQ_irr : Irreducible (MvPolynomial.map Complex.ofRealHom Q))
    (hQ_zero : ∀ x ∈ frontier K, MvPolynomial.eval (WithLp.ofLp x) Q = 0)
    {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ‖ξ₀‖ = 1) :
    (bivPolyOfRot Q ξ₀).discr ≠ 0 := by
  let P := bivPolyOfRot Q ξ₀
  have hP_irr : Irreducible P := irreducible_bivPolyOfRot hξ₀ hQ_irr
  have hdeg_ne : P.natDegree ≠ 0 := bivPolyOfRot_natDegree_ne_zero hK hQ_irr hQ_zero hξ₀
  have hprim : P.IsPrimitive := hP_irr.isPrimitive hdeg_ne
  have hK_irr : Irreducible (P.map (algebraMap ℂ[X] (RatFunc ℂ))) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℂ)
      hprim).mp hP_irr
  have : CharZero (RatFunc ℂ) := ⟨fun a b hab ↦ by
    have hinj : Function.Injective (algebraMap ℂ (RatFunc ℂ)) := by
      rw [RatFunc.algebraMap_eq_C]; exact RatFunc.C_injective
    have hab' : algebraMap ℂ (RatFunc ℂ) (a : ℂ) = algebraMap ℂ (RatFunc ℂ) (b : ℂ) := by
      simpa only [map_natCast] using hab
    exact Nat.cast_injective (hinj hab')⟩
  have hK_sep : (P.map (algebraMap ℂ[X] (RatFunc ℂ))).Separable := hK_irr.separable
  have hK_discr : (P.map (algebraMap ℂ[X] (RatFunc ℂ))).discr ≠ 0 :=
    (Polynomial.discr_ne_zero_iff hK_irr.ne_zero).mpr hK_sep
  have hdeg_eq : (P.map (algebraMap ℂ[X] (RatFunc ℂ))).natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective ℂ[X] (RatFunc ℂ)) P
  rw [Polynomial.discr_map_of_natDegree_eq _ hdeg_eq] at hK_discr
  exact fun h0 ↦ hK_discr (by rw [show P.discr = 0 from h0, map_zero])

end RotationAndDiscriminant

/-! ### 3. Analytic continuation path and branches (`\label{L:path}`) -/

section AnalyticBranches

private lemma exists_ray_avoiding_finset (t₀ : ℝ) (Z : Finset ℂ) (ht₀ : (t₀ : ℂ) ∉ Z) :
    ∃ w : ℂ, w.im = 1 ∧ ∃ δ > 0, ∀ z ∈ Z, ∀ r : ℝ, 0 ≤ r →
      δ ≤ ‖(t₀ : ℂ) + (r : ℂ) * w - z‖ := by
  let S_bad : Finset ℝ := Z.image fun z : ℂ ↦ (z.re - t₀) / z.im
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset S_bad
  let w : ℂ := (s : ℂ) + Complex.I
  have hw_im : w.im = 1 := by simp [w]
  have havoid : ∀ z ∈ Z, ∀ r : ℝ, 0 ≤ r → (t₀ : ℂ) + (r : ℂ) * w ≠ z := by
    intro z hz r hr heq
    have him : r = z.im := by
      have h1 := congrArg Complex.im heq
      simpa [w] using h1
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simp only [Complex.ofReal_zero, zero_mul, add_zero] at heq
      exact ht₀ (heq ▸ hz)
    · have hre : t₀ + r * s = z.re := by
        have h1 := congrArg Complex.re heq
        simpa [w] using h1
      apply hs
      rw [Finset.mem_image]
      refine ⟨z, hz, ?_⟩
      have hzim : z.im ≠ 0 := him ▸ hr_pos.ne'
      rw [← him]
      field_simp [hr_pos.ne']
      linarith
  have hsingle : ∀ z : ℂ, (∀ r : ℝ, 0 ≤ r → (t₀ : ℂ) + (r : ℂ) * w ≠ z) →
      ∃ δ > 0, ∀ r : ℝ, 0 ≤ r → δ ≤ ‖(t₀ : ℂ) + (r : ℂ) * w - z‖ := fun z hza ↦ by
    let g : ℝ → ℝ := fun r ↦ ‖(t₀ : ℂ) + (r : ℂ) * w - z‖
    have hg_cont : Continuous g := by fun_prop
    have hne : (Icc (0 : ℝ) (|z.im| + 1)).Nonempty :=
      ⟨0, left_mem_Icc.mpr (by positivity)⟩
    obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := isCompact_Icc.exists_isMinOn hne hg_cont.continuousOn
    have hg_pos : 0 < g r₀ := norm_pos_iff.mpr (sub_ne_zero.mpr (hza r₀ hr₀_mem.1))
    refine ⟨min 1 (g r₀), lt_min zero_lt_one hg_pos, fun r hr ↦ ?_⟩
    by_cases hr_le : r ≤ |z.im| + 1
    · exact (min_le_right 1 (g r₀)).trans (hr₀_min ⟨hr, hr_le⟩)
    · refine (min_le_left 1 (g r₀)).trans ?_
      have him_eq : ((t₀ : ℂ) + (r : ℂ) * w - z).im = r - z.im := by simp [w]
      have hge1 : 1 ≤ |r - z.im| := by
        have h1 := le_abs_self z.im
        rw [abs_of_nonneg (by linarith)]
        linarith
      exact hge1.trans (him_eq ▸ Complex.abs_im_le_norm _)
  have hfin : ∀ F : Finset ℂ, (∀ z ∈ F, ∀ r : ℝ, 0 ≤ r → (t₀ : ℂ) + (r : ℂ) * w ≠ z) →
      ∃ δ > 0, ∀ z ∈ F, ∀ r : ℝ, 0 ≤ r → δ ≤ ‖(t₀ : ℂ) + (r : ℂ) * w - z‖ := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨1, zero_lt_one, fun z hz ↦ absurd hz (Finset.notMem_empty z)⟩
    | @insert a F ha ih =>
      intro hF
      obtain ⟨δ₁, hδ₁, hF₁⟩ := ih fun z hz ↦ hF z (Finset.mem_insert_of_mem hz)
      obtain ⟨δ₂, hδ₂, hF₂⟩ := hsingle a (hF a (Finset.mem_insert_self a F))
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz r hr ↦ ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hzF
      · exact (min_le_right _ _).trans (hF₂ r hr)
      · exact (min_le_left _ _).trans (hF₁ z hzF r hr)
  obtain ⟨δ, hδ, hδ_bound⟩ := hfin Z havoid
  exact ⟨w, hw_im, δ, hδ, hδ_bound⟩

private lemma lemma_path_Ioo_of_transversal {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {Q : MvPolynomial (Fin 2) ℝ}
    (hQ_zero : ∀ x ∈ frontier K, MvPolynomial.eval (WithLp.ofLp x) Q = 0)
    {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ‖ξ₀‖ = 1)
    {t₀ : ℝ} {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ frontier K) (hb : b ∈ frontier K) (hab : a ≠ b)
    (ha_line : ⟪a, ξ₀⟫_ℝ = t₀) (hb_line : ⟪b, ξ₀⟫_ℝ = t₀)
    (ha_trans : ⟪perpUnit2 ξ₀, polyGrad Q a⟫_ℝ ≠ 0)
    (hb_trans : ⟪perpUnit2 ξ₀, polyGrad Q b⟫_ℝ ≠ 0) :
    t₀ ∈ Ioo (rhoNeg K ξ₀) (rhoPos K ξ₀) := by
  have ha_K : a ∈ K := hK.isClosed.closure_eq ▸ frontier_subset_closure ha
  have hb_K : b ∈ K := hK.isClosed.closure_eq ▸ frontier_subset_closure hb
  have hIcc := inner_mem_Icc_of_mem hK ha_K ξ₀
  rw [ha_line] at hIcc
  have hξ₀_ne : ξ₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ₀; norm_num at hξ₀
  have hnot_ext : ∀ (p q : EuclideanSpace ℝ (Fin 2)), p ∈ K → q ∈ K → p ≠ q →
      ⟪p, ξ₀⟫_ℝ = t₀ → ⟪q, ξ₀⟫_ℝ = t₀ → ⟪perpUnit2 ξ₀, polyGrad Q p⟫_ℝ ≠ 0 →
      (t₀ = rhoNeg K ξ₀ ∨ t₀ = rhoPos K ξ₀) → False := by
    intro p q hp hq hpq hp_l hq_l hp_tr hext
    have hmem_fr : ∀ s ∈ Icc (0 : ℝ) 1, p + s • (q - p) ∈ frontier K := fun s hs ↦ by
      have hK_mem : p + s • (q - p) ∈ K := by
        rw [show p + s • (q - p) = (1 - s) • p + s • q by module]
        exact hK.convex hp hq (sub_nonneg.mpr hs.2) hs.1 (by ring)
      refine ⟨subset_closure hK_mem, fun hint ↦ ?_⟩
      have hioo := mem_interior_inner_mem_Ioo hK hint hξ₀_ne
      have hin : ⟪p + s • (q - p), ξ₀⟫_ℝ = t₀ := by
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_sub_left, hp_l, hq_l]
        ring
      rcases hext with rfl | rfl <;> linarith [hioo.1, hioo.2]
    have hf : HasDerivAt (fun s : ℝ ↦ MvPolynomial.eval (WithLp.ofLp (p + s • (q - p))) Q)
        ⟪polyGrad Q p, q - p⟫_ℝ 0 := by
      have hline : HasDerivAt (fun s : ℝ ↦ p + s • (q - p)) (q - p) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (q - p)).const_add p
      have hf0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval x.ofLp Q)
          (innerSL ℝ (polyGrad Q p)) (p + (0 : ℝ) • (q - p)) := by
        simpa only [zero_smul, add_zero] using hasFDerivAt_mvEval Q p
      exact hf0.comp_hasDerivAt (0 : ℝ) hline
    have hzero_on : ∀ s ∈ Icc (0 : ℝ) 1,
        MvPolynomial.eval (WithLp.ofLp (p + s • (q - p))) Q = 0 := fun s hs ↦
      hQ_zero _ (hmem_fr s hs)
    have hf_zero : HasDerivWithinAt
        (fun s : ℝ ↦ MvPolynomial.eval (WithLp.ofLp (p + s • (q - p))) Q) 0 (Icc 0 1) 0 :=
      (hasDerivWithinAt_const 0 (Icc (0 : ℝ) 1) (0 : ℝ)).congr hzero_on
        (hzero_on 0 (left_mem_Icc.mpr zero_le_one))
    have hd : ⟪polyGrad Q p, q - p⟫_ℝ = 0 :=
      ((uniqueDiffOn_Icc zero_lt_one).uniqueDiffWithinAt
        (left_mem_Icc.mpr zero_le_one)).eq_deriv _ hf.hasDerivWithinAt hf_zero
    have hdir : q - p = ⟪q - p, perpUnit2 ξ₀⟫_ℝ • perpUnit2 ξ₀ :=
      eq_inner_smul_perpUnit2_of_inner_eq_zero hξ₀ (by
        rw [inner_sub_left, hq_l, hp_l, sub_self])
    have hc_ne : ⟪q - p, perpUnit2 ξ₀⟫_ℝ ≠ 0 := fun hc ↦ by
      rw [hc, zero_smul, sub_eq_zero] at hdir; exact hpq hdir.symm
    rw [hdir, inner_smul_right, mul_eq_zero] at hd
    rcases hd with h0 | h0
    · exact hc_ne h0
    · rw [real_inner_comm] at h0; exact hp_tr h0
  exact ⟨lt_of_le_of_ne hIcc.1 fun h ↦ hnot_ext b a hb_K ha_K hab.symm hb_line ha_line hb_trans
      (Or.inl h.symm),
    lt_of_le_of_ne hIcc.2 fun h ↦ hnot_ext a b ha_K hb_K hab ha_line hb_line ha_trans (Or.inr h)⟩

/-- **Lemma (`\label{L:path}`, Section 4 of `arXiv:2102.12275v1`)**:
Outside a finite exceptional set $Z_0 \subset \mathbb{R}$, every real level $t_0 \notin Z_0$
at which $\{\langle x, \xi_0 \rangle = t_0\}$ meets $\partial K$ transversally at two distinct
points $a, b$ admits an unbounded path $T \subset \mathbb{C}$ from $t_0$ to $\infty$, a convex
open connected neighborhood $U \supset T$, and holomorphic branches $F^a, F^b : U \to \mathbb{C}^2$
satisfying (i), (ii), and (iii). -/
theorem lemma_path {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {Q : MvPolynomial (Fin 2) ℝ}
    (hQ_irr : Irreducible (MvPolynomial.map Complex.ofRealHom Q))
    (hQ_zero : ∀ x ∈ frontier K, MvPolynomial.eval (WithLp.ofLp x) Q = 0)
    {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ‖ξ₀‖ = 1) :
    ∃ Z₀ : Set ℝ, Z₀.Finite ∧
      ∀ {t₀ : ℝ} {a b : EuclideanSpace ℝ (Fin 2)},
        t₀ ∉ Z₀ → a ∈ frontier K → b ∈ frontier K → a ≠ b →
        ⟪a, ξ₀⟫_ℝ = t₀ → ⟪b, ξ₀⟫_ℝ = t₀ →
        ⟪perpUnit2 ξ₀, polyGrad Q a⟫_ℝ ≠ 0 →
        ⟪perpUnit2 ξ₀, polyGrad Q b⟫_ℝ ≠ 0 →
        ∃ (T U : Set ℂ) (F_a F_b : ℂ → Fin 2 → ℂ),
          T ⊆ U ∧ (t₀ : ℂ) ∈ T ∧ IsPathConnected T ∧
          (∀ R : ℝ, ∃ t ∈ T, R ≤ ‖t‖) ∧
          IsOpen U ∧ IsConnected U ∧ Convex ℝ U ∧
          AnalyticOnNhd ℂ F_a U ∧ AnalyticOnNhd ℂ F_b U ∧
          (∀ t ∈ U, F_a t ∈ complexLine ξ₀ t ∩ complexCurve Q ∧
            F_b t ∈ complexLine ξ₀ t ∩ complexCurve Q) ∧
          (∀ t : ℝ, (t : ℂ) ∈ U →
            F_a t ∈ toComplexVec '' frontier K ∧
            F_b t ∈ toComplexVec '' frontier K) ∧
          (F_a (t₀ : ℂ) = toComplexVec a ∧ F_b (t₀ : ℂ) = toComplexVec b) := by
  classical
  let P := bivPolyOfRot Q ξ₀
  let d : ℕ := P.natDegree
  have hP_irr : Irreducible P := irreducible_bivPolyOfRot hξ₀ hQ_irr
  have hP_ne : P ≠ 0 := hP_irr.ne_zero
  have hqM_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hD_ne : P.discr ≠ 0 := bivPolyOfRot_discr_ne_zero hK hQ_irr hQ_zero hξ₀
  let Z : Set ℂ :=
    {t : ℂ | P.leadingCoeff.eval t = 0 ∨ P.discr.eval t = 0} ∪
      {(rhoNeg K ξ₀ : ℂ), (rhoPos K ξ₀ : ℂ)}
  have hZ_fin : Z.Finite := by
    have hfin_roots : ∀ r : ℂ[X], r ≠ 0 → {t : ℂ | r.eval t = 0}.Finite := fun r hr ↦
      r.roots.toFinset.finite_toSet.subset fun z hz ↦ by
        simp only [Finset.mem_coe, Multiset.mem_toFinset]
        exact (Polynomial.mem_roots hr).mpr hz
    exact ((hfin_roots _ hqM_ne).union (hfin_roots _ hD_ne)).union (Set.toFinite _)
  let Z₀ : Set ℝ := {t : ℝ | (t : ℂ) ∈ Z}
  have hZ₀_fin : Z₀.Finite := hZ_fin.preimage Complex.ofReal_injective.injOn
  refine ⟨Z₀, hZ₀_fin, fun {t₀ a b} ht₀ ha hb hab ha_line hb_line ha_trans hb_trans ↦ ?_⟩
  have ht₀_Ioo : t₀ ∈ Ioo (rhoNeg K ξ₀) (rhoPos K ξ₀) :=
    lemma_path_Ioo_of_transversal hK hQ_zero hξ₀ ha hb hab ha_line hb_line ha_trans hb_trans
  have ht₀_Z : (t₀ : ℂ) ∉ hZ_fin.toFinset := by
    simpa [Z₀, Set.Finite.mem_toFinset] using ht₀
  obtain ⟨w, hw_im, δ, hδ, hδ_bound⟩ := exists_ray_avoiding_finset t₀ hZ_fin.toFinset ht₀_Z
  let T : Set ℂ := (fun r : ℝ ↦ (t₀ : ℂ) + (r : ℂ) * w) '' Ici 0
  let U : Set ℂ := {t : ℂ | ∃ y ∈ T, ‖t - y‖ < δ}
  have hTU : T ⊆ U := fun y hy ↦ ⟨y, hy, by simpa using hδ⟩
  have ht₀_T : (t₀ : ℂ) ∈ T := ⟨0, Set.self_mem_Ici, by simp⟩
  have ht₀_U : (t₀ : ℂ) ∈ U := hTU ht₀_T
  have hT_path : IsPathConnected T :=
    ((convex_Ici (0 : ℝ)).isPathConnected ⟨0, Set.self_mem_Ici⟩).image (by fun_prop)
  have hT_unbdd : ∀ R : ℝ, ∃ t ∈ T, R ≤ ‖t‖ := fun R ↦ by
    refine ⟨(t₀ : ℂ) + ((max 0 R : ℝ) : ℂ) * w, ⟨max 0 R, le_max_left 0 R, rfl⟩, ?_⟩
    have him : ((t₀ : ℂ) + ((max 0 R : ℝ) : ℂ) * w).im = max 0 R := by simp [hw_im]
    calc R ≤ max 0 R := le_max_right 0 R
      _ = |max 0 R| := (abs_of_nonneg (le_max_left 0 R)).symm
      _ = |((t₀ : ℂ) + ((max 0 R : ℝ) : ℂ) * w).im| := by rw [him]
      _ ≤ ‖(t₀ : ℂ) + ((max 0 R : ℝ) : ℂ) * w‖ := Complex.abs_im_le_norm _
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋃ y ∈ T, Metric.ball y δ := by
      ext t; simp [U, Metric.mem_ball, dist_eq_norm]
    rw [hU_eq]; exact isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hT_conv : Convex ℝ T := by
    rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩ u v hu hv huv
    refine ⟨u * r₁ + v * r₂, add_nonneg (mul_nonneg hu hr₁) (mul_nonneg hv hr₂), ?_⟩
    have huvC : (u : ℂ) + (v : ℂ) = 1 := by exact_mod_cast huv
    simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
    exact (calc (u : ℂ) * ((t₀ : ℂ) + (r₁ : ℂ) * w) + (v : ℂ) * ((t₀ : ℂ) + (r₂ : ℂ) * w)
        = ((u : ℂ) + (v : ℂ)) * (t₀ : ℂ) + ((u : ℂ) * r₁ + (v : ℂ) * r₂) * w := by ring
      _ = (t₀ : ℂ) + ((u : ℂ) * r₁ + (v : ℂ) * r₂) * w := by rw [huvC, one_mul]).symm
  have hU_conv : Convex ℝ U := by
    rintro t₁ ⟨y₁, hy₁, h1⟩ t₂ ⟨y₂, hy₂, h2⟩ u v hu hv huv
    refine ⟨u • y₁ + v • y₂, hT_conv hy₁ hy₂ hu hv huv, ?_⟩
    rw [show (u • t₁ + v • t₂) - (u • y₁ + v • y₂) = u • (t₁ - y₁) + v • (t₂ - y₂) by module]
    have hle : ‖u • (t₁ - y₁) + v • (t₂ - y₂)‖ ≤ u * ‖t₁ - y₁‖ + v * ‖t₂ - y₂‖ :=
      (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv])
    have hlt : u * ‖t₁ - y₁‖ + v * ‖t₂ - y₂‖ < δ := by
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · have hv1 : v = 1 := by linarith
        subst hv1; simpa using h2
      · have h1' : u * ‖t₁ - y₁‖ < u * δ := mul_lt_mul_of_pos_left h1 hu_pos
        have h2' : v * ‖t₂ - y₂‖ ≤ v * δ := mul_le_mul_of_nonneg_left h2.le hv
        have hδ_eq : u * δ + v * δ = δ := by rw [← add_mul, huv, one_mul]
        linarith
    exact hle.trans_lt hlt
  have hU_conn : IsConnected U := ⟨⟨(t₀ : ℂ), ht₀_U⟩, hU_conv.isPreconnected⟩
  have hU_avoid : ∀ t ∈ U, t ∉ Z := fun t ⟨_, ⟨r, hr, rfl⟩, hnorm⟩ htZ ↦ by
    have hz := hδ_bound t ((hZ_fin.mem_toFinset).mpr htZ) r hr
    rw [norm_sub_rev] at hnorm; linarith
  let F_amb : ℂ → ℂ[X] := fun t ↦ P.map (Polynomial.evalRingHom t)
  let F_U : U → ℂ[X] := fun u ↦ F_amb u.1
  have hF_amb_cd : ∀ t ∈ U, (F_amb t).coeff d ≠ 0 := fun t ht ↦ by
    rw [Polynomial.coeff_map, show P.coeff d = P.leadingCoeff by rfl]
    change P.leadingCoeff.eval t ≠ 0
    intro h0; exact hU_avoid t ht (Or.inl (Or.inl h0))
  have hF_amb_deg : ∀ t ∈ U, (F_amb t).natDegree = d := fun t ht ↦
    le_antisymm Polynomial.natDegree_map_le (Polynomial.le_natDegree_of_ne_zero (hF_amb_cd t ht))
  have hF_amb_sep : ∀ t ∈ U, (F_amb t).Separable := fun t ht ↦ by
    have hne0 : F_amb t ≠ 0 := fun h0 ↦
      hF_amb_cd t ht (by rw [h0, Polynomial.coeff_zero])
    have hdiscr_ne : (F_amb t).discr ≠ 0 := by
      rw [Polynomial.discr_map_of_natDegree_eq (Polynomial.evalRingHom t) (hF_amb_deg t ht)]
      change P.discr.eval t ≠ 0
      intro h0; exact hU_avoid t ht (Or.inl (Or.inr h0))
    exact (Polynomial.discr_ne_zero_iff hne0).mp hdiscr_ne
  have hF_coeff_cont : ∀ i ≤ d, Continuous fun u : U ↦ (F_U u).coeff i := fun i _ ↦ by
    have hfun : (fun u : U ↦ (F_U u).coeff i) = fun u : U ↦ (P.coeff i).eval u.1 := by
      ext u; simp [F_U, F_amb]
    rw [hfun]; exact (P.coeff i).continuous.comp continuous_subtype_val
  have hcov : IsCoveringMap (fun q : {q : U × ℂ // (F_U q.1).IsRoot q.2} ↦ q.1.1) :=
    TauCeti.Polynomial.isCoveringMap_fst_isRoot hF_coeff_cont
      (fun u ↦ hF_amb_deg u.1 u.2) (fun u ↦ hF_amb_sep u.1 u.2)
  let e := rotToE1 ξ₀ hξ₀
  let K_rot : Set (EuclideanSpace ℝ (Fin 2)) := e '' K
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hK_rot : Convex.IsConvexBody K_rot :=
    hK.image_affineEquiv e.toAffineIsometryEquiv.toAffineEquiv
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hrhoNeg_eq : rhoNeg K_rot e₁ = rhoNeg K ξ₀ := by
    simpa [K_rot, e₁, e] using rhoNeg_linearIsometryEquiv_image K e e₁
  have hrhoPos_eq : rhoPos K_rot e₁ = rhoPos K ξ₀ := by
    simpa [K_rot, e₁, e] using rhoPos_linearIsometryEquiv_image K e e₁
  have himg_fr : frontier K_rot = e '' frontier K := by
    simpa [K_rot] using (e.toHomeomorph.image_frontier K).symm
  let a_rot := e a
  let b_rot := e b
  have ha_rot_fr : a_rot ∈ frontier K_rot := himg_fr ▸ ⟨a, ha, rfl⟩
  have hb_rot_fr : b_rot ∈ frontier K_rot := himg_fr ▸ ⟨b, hb, rfl⟩
  have ha_rot_one : a_rot.ofLp 1 = t₀ := by simp [a_rot, e, ha_line]
  have hb_rot_one : b_rot.ofLp 1 = t₀ := by simp [b_rot, e, hb_line]
  have hroot_of : ∀ x ∈ frontier K, ⟪x, ξ₀⟫_ℝ = t₀ →
      (F_U ⟨(t₀ : ℂ), ht₀_U⟩).IsRoot ((e x).ofLp 0 : ℂ) := fun x hx hxl ↦ by
    rw [Polynomial.IsRoot.def]
    change ((bivPolyOfRot Q ξ₀).map (Polynomial.evalRingHom (t₀ : ℂ))).eval
      ((e x).ofLp 0 : ℂ) = 0
    rw [eval_map_bivPolyOfRot]
    have hvec : ![((e x).ofLp 0 : ℂ), (t₀ : ℂ)] = toComplexVec (e x) := by
      ext i; fin_cases i <;> simp [e, hxl]
    rw [hvec, complexUnrot_toComplexVec ξ₀ hξ₀ (e x)]
    change MvPolynomial.eval (toComplexVec ((rotToE1 ξ₀ hξ₀).symm (e x)))
      (MvPolynomial.map Complex.ofRealHom Q) = 0
    rw [show (rotToE1 ξ₀ hξ₀).symm (e x) = x from e.symm_apply_apply x]
    exact toComplexVec_mem_complexCurve_iff.mpr (hQ_zero x hx)
  let u₀ : U := ⟨(t₀ : ℂ), ht₀_U⟩
  let e_a : {q : U × ℂ // (F_U q.1).IsRoot q.2} :=
    ⟨(u₀, (a_rot.ofLp 0 : ℂ)), hroot_of a ha ha_line⟩
  let e_b : {q : U × ℂ // (F_U q.1).IsRoot q.2} :=
    ⟨(u₀, (b_rot.ofLp 0 : ℂ)), hroot_of b hb hb_line⟩
  obtain ⟨L_a, ⟨hLa_init, hLa_proj⟩, _⟩ :=
    hcov.existsUnique_continuousMap_lifts_of_convex hU_conv (ContinuousMap.id U) u₀ e_a rfl
  obtain ⟨L_b, ⟨hLb_init, hLb_proj⟩, _⟩ :=
    hcov.existsUnique_continuousMap_lifts_of_convex hU_conv (ContinuousMap.id U) u₀ e_b rfl
  let f_a : ℂ → ℂ := fun t ↦ if ht : t ∈ U then (L_a ⟨t, ht⟩).1.2 else 0
  let f_b : ℂ → ℂ := fun t ↦ if ht : t ∈ U then (L_b ⟨t, ht⟩).1.2 else 0
  have hF_amb_an : ∀ i ≤ d, AnalyticOnNhd ℂ (fun t ↦ (F_amb t).coeff i) U := fun i _ ↦ by
    have hfun : (fun t : ℂ ↦ (F_amb t).coeff i) =
        fun t ↦ ∑ k ∈ Finset.range ((P.coeff i).natDegree + 1),
          (P.coeff i).coeff k * t ^ k := by
      ext t; simp [F_amb, Polynomial.eval_eq_sum_range]
    rw [hfun]
    exact Finset.analyticOnNhd_fun_sum _ fun k _ ↦
      analyticOnNhd_const.mul (analyticOnNhd_id.pow k)
  have hroot_L : ∀ (L : C(U, {q : U × ℂ // (F_U q.1).IsRoot q.2})),
      (fun q ↦ q.1.1) ∘ L = ContinuousMap.id U →
      ∀ t ∈ U, (F_amb t).IsRoot (if ht : t ∈ U then (L ⟨t, ht⟩).1.2 else 0) :=
    fun L hproj t ht ↦ by
      have hr := (L ⟨t, ht⟩).2
      have hfst : (L ⟨t, ht⟩).1.1 = ⟨t, ht⟩ := congrFun hproj ⟨t, ht⟩
      rw [hfst] at hr
      simpa [ht, F_U] using hr
  have han_L : ∀ (L : C(U, {q : U × ℂ // (F_U q.1).IsRoot q.2})),
      (fun q ↦ q.1.1) ∘ L = ContinuousMap.id U →
      AnalyticOnNhd ℂ
        (fun t ↦ complexUnrot ξ₀ ![if ht : t ∈ U then (L ⟨t, ht⟩).1.2 else 0, t]) U := by
    intro L hproj
    let f : ℂ → ℂ := fun t ↦ if ht : t ∈ U then (L ⟨t, ht⟩).1.2 else 0
    have hf_cont : ContinuousOn f U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun : U.domRestrict f = fun u : U ↦ (L u).1.2 := by ext u; simp [f]
      rw [hfun]; exact continuous_snd.comp (continuous_subtype_val.comp L.continuous)
    have hf_an : AnalyticOnNhd ℂ f U :=
      TauCeti.Polynomial.analyticOnNhd_of_continuousOn_isRoot hU_open hF_amb_an
        (fun t ht ↦ (hF_amb_deg t ht).le) hf_cont (hroot_L L hproj) fun t ht ↦ by
          have hsep := hF_amb_sep t ht
          have hder := hsep.eval₂_derivative_ne_zero (RingHom.id ℂ)
            (by rw [Polynomial.eval₂_id]; exact (hroot_L L hproj t ht).eq_zero)
          simpa using hder
    rw [analyticOnNhd_pi_iff]
    intro i; fin_cases i
    · simp only [complexUnrot, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      change AnalyticOnNhd ℂ (fun t ↦ f t * (ξ₀.ofLp 1 : ℂ) + t * (ξ₀.ofLp 0 : ℂ)) U
      exact (hf_an.mul analyticOnNhd_const).fun_add (analyticOnNhd_id.mul analyticOnNhd_const)
    · simp only [complexUnrot, Fin.isValue, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      change AnalyticOnNhd ℂ (fun t ↦ -(f t * (ξ₀.ofLp 0 : ℂ)) + t * (ξ₀.ofLp 1 : ℂ)) U
      exact (hf_an.mul analyticOnNhd_const).fun_neg.fun_add
        (analyticOnNhd_id.mul analyticOnNhd_const)
  have hfa_root := hroot_L L_a hLa_proj
  have hfb_root := hroot_L L_b hLb_proj
  let F_a : ℂ → Fin 2 → ℂ := fun t ↦ complexUnrot ξ₀ ![f_a t, t]
  let F_b : ℂ → Fin 2 → ℂ := fun t ↦ complexUnrot ξ₀ ![f_b t, t]
  have hFa_an : AnalyticOnNhd ℂ F_a U := han_L L_a hLa_proj
  have hFb_an : AnalyticOnNhd ℂ F_b U := han_L L_b hLb_proj
  have hLineCurve : ∀ t ∈ U, F_a t ∈ complexLine ξ₀ t ∩ complexCurve Q ∧
      F_b t ∈ complexLine ξ₀ t ∩ complexCurve Q := fun t ht ↦ by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [mem_complexLine_iff_complexDot]; exact complexDot_complexUnrot ξ₀ hξ₀ (f_a t) t
    · rw [mem_complexCurve_iff, ← eval_map_bivPolyOfRot Q ξ₀ t (f_a t)]
      exact (hfa_root t ht).eq_zero
    · rw [mem_complexLine_iff_complexDot]; exact complexDot_complexUnrot ξ₀ hξ₀ (f_b t) t
    · rw [mem_complexCurve_iff, ← eval_map_bivPolyOfRot Q ξ₀ t (f_b t)]
      exact (hfb_root t ht).eq_zero
  let I_U : Set ℝ := {t : ℝ | (t : ℂ) ∈ U}
  have hI_U_conv : Convex ℝ I_U := fun t₁ ht₁ t₂ ht₂ u v hu hv huv ↦ by
    change ((u * t₁ + v * t₂ : ℝ) : ℂ) ∈ U
    simpa [Complex.real_smul] using hU_conv ht₁ ht₂ hu hv huv
  have ht₀_IU : t₀ ∈ I_U := ht₀_U
  have hI_U_sub : I_U ⊆ Ioo (rhoNeg K_rot e₁) (rhoPos K_rot e₁) := by
    rw [hrhoNeg_eq, hrhoPos_eq]
    intro t ht
    have hn_neg : rhoNeg K ξ₀ ∉ I_U := fun h ↦ hU_avoid _ h (Or.inr (Or.inl rfl))
    have hn_pos : rhoPos K ξ₀ ∉ I_U := fun h ↦ hU_avoid _ h (Or.inr (Or.inr rfl))
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      exact hn_neg (hI_U_conv.ordConnected.out ht ht₀_IU ⟨hle, ht₀_Ioo.1.le⟩)
    · by_contra hle; push Not at hle
      exact hn_pos (hI_U_conv.ordConnected.out ht₀_IU ht ⟨ht₀_Ioo.2.le, hle⟩)
  let φ_L : ℝ → ℝ := fun t ↦ -chordLeft K_rot e₁ t
  let φ_R : ℝ → ℝ := fun t ↦ -chordRight K_rot e₁ t
  have hφ_mem : ∀ (φ : ℝ → ℝ)
      (hfr : ∀ t ∈ Ioo (rhoNeg K_rot e₁) (rhoPos K_rot e₁),
        WithLp.toLp 2 ![φ t, t] ∈ frontier K_rot)
      {t : ℝ} (ht : t ∈ I_U),
      (F_U ⟨(t : ℂ), ht⟩).IsRoot (φ t : ℂ) := fun φ hfr t ht ↦ by
    have hx_fr : WithLp.toLp 2 ![φ t, t] ∈ frontier K_rot := hfr t (hI_U_sub ht)
    rw [himg_fr] at hx_fr
    rcases hx_fr with ⟨x₀, hx₀, hx₀_eq⟩
    rw [Polynomial.IsRoot.def]
    change ((bivPolyOfRot Q ξ₀).map (Polynomial.evalRingHom (t : ℂ))).eval (φ t : ℂ) = 0
    rw [eval_map_bivPolyOfRot]
    have hvec : ![(φ t : ℂ), (t : ℂ)] = toComplexVec (e x₀) := by
      rw [hx₀_eq]; ext i; fin_cases i <;> simp
    rw [hvec, complexUnrot_toComplexVec ξ₀ hξ₀ (e x₀)]
    change MvPolynomial.eval (toComplexVec ((rotToE1 ξ₀ hξ₀).symm (e x₀)))
      (MvPolynomial.map Complex.ofRealHom Q) = 0
    rw [show (rotToE1 ξ₀ hξ₀).symm (e x₀) = x₀ from e.symm_apply_apply x₀]
    exact toComplexVec_mem_complexCurve_iff.mpr (hQ_zero x₀ hx₀)
  have hφL_fr : ∀ t ∈ Ioo (rhoNeg K_rot e₁) (rhoPos K_rot e₁),
      WithLp.toLp 2 ![φ_L t, t] ∈ frontier K_rot := fun t ht ↦ by
    have h1 := add_chordLeft_smul_mem_frontier hK_rot he₁_norm ht
    rwa [show t • e₁ + chordLeft K_rot e₁ t • perpUnit2 e₁ = WithLp.toLp 2 ![φ_L t, t] by
      ext i; fin_cases i <;> simp [φ_L, e₁, perpUnit2_ofLp_zero, perpUnit2_ofLp_one]] at h1
  have hφR_fr : ∀ t ∈ Ioo (rhoNeg K_rot e₁) (rhoPos K_rot e₁),
      WithLp.toLp 2 ![φ_R t, t] ∈ frontier K_rot := fun t ht ↦ by
    have h1 := add_chordRight_smul_mem_frontier hK_rot he₁_norm ht
    rwa [show t • e₁ + chordRight K_rot e₁ t • perpUnit2 e₁ = WithLp.toLp 2 ![φ_R t, t] by
      ext i; fin_cases i <;> simp [φ_R, e₁, perpUnit2_ofLp_zero, perpUnit2_ofLp_one]] at h1
  have hφ_lift : ∀ (φ : ℝ → ℝ) (hcont : ContinuousOn φ I_U)
      (hfr : ∀ t ∈ Ioo (rhoNeg K_rot e₁) (rhoPos K_rot e₁),
        WithLp.toLp 2 ![φ t, t] ∈ frontier K_rot)
      (L : C(U, {q : U × ℂ // (F_U q.1).IsRoot q.2}))
      (hL_proj : (fun q ↦ q.1.1) ∘ L = ContinuousMap.id U)
      (hL_init : (L u₀).1.2 = (φ t₀ : ℂ)),
      ∀ t : ℝ, (ht : (t : ℂ) ∈ U) →
        (L ⟨(t : ℂ), ht⟩).1.2 = (φ t : ℂ) := fun φ hcont hfr L hL_proj hL_init t ht ↦ by
    let inc : C(I_U, U) := ⟨fun x ↦ ⟨(x.1 : ℂ), x.2⟩,
      Continuous.subtype_mk (Complex.continuous_ofReal.comp continuous_subtype_val) _⟩
    let L_real : C(I_U, {q : U × ℂ // (F_U q.1).IsRoot q.2}) := L.comp inc
    let M_real : C(I_U, {q : U × ℂ // (F_U q.1).IsRoot q.2}) :=
      ⟨fun x ↦ ⟨(inc x, (φ x.1 : ℂ)), hφ_mem φ hfr x.2⟩,
        Continuous.subtype_mk (inc.continuous.prodMk (Complex.continuous_ofReal.comp
          (continuousOn_iff_continuous_domRestrict.mp hcont))) _⟩
    have hM_init : M_real ⟨t₀, ht₀_IU⟩ = L_real ⟨t₀, ht₀_IU⟩ := by
      apply Subtype.ext; apply Prod.ext
      · exact (congrFun hL_proj u₀).symm
      · exact hL_init.symm
    have hM_proj : (fun q : {q : U × ℂ // (F_U q.1).IsRoot q.2} ↦ q.1.1) ∘ M_real = inc := rfl
    have hL_real_proj :
        (fun q : {q : U × ℂ // (F_U q.1).IsRoot q.2} ↦ q.1.1) ∘ L_real = inc := by
      ext x; exact congrArg Subtype.val (congrFun hL_proj (inc x))
    have huniq := hcov.existsUnique_continuousMap_lifts_of_convex hI_U_conv inc ⟨t₀, ht₀_IU⟩
      (L_real ⟨t₀, ht₀_IU⟩) (congrFun hL_real_proj ⟨t₀, ht₀_IU⟩)
    exact (congrArg (fun (f : C(I_U, {q : U × ℂ // (F_U q.1).IsRoot q.2})) ↦
      (f ⟨t, ht⟩).1.2) (huniq.unique ⟨hM_init, hM_proj⟩ ⟨rfl, hL_real_proj⟩)).symm
  have hφL_cont : ContinuousOn φ_L I_U :=
    ((continuousOn_chordLeft hK_rot he₁_norm).mono hI_U_sub).neg
  have hφR_cont : ContinuousOn φ_R I_U :=
    ((continuousOn_chordRight hK_rot he₁_norm).mono hI_U_sub).neg
  have hch_of : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ frontier K_rot → x.ofLp 1 = t₀ →
      x.ofLp 0 = φ_L t₀ ∨ x.ofLp 0 = φ_R t₀ := fun x hx hxt ↦ by
    have h1 := frontier_slice_eq_chordLeft_or_chordRight hK_rot he₁_norm
      (hrhoNeg_eq ▸ hrhoPos_eq ▸ ht₀_Ioo) hx (by simp [inner_two_real, e₁, hxt])
    have hin : ⟪x, perpUnit2 e₁⟫_ℝ = -x.ofLp 0 := by
      simp [inner_two_real, e₁, perpUnit2_ofLp_zero, perpUnit2_ofLp_one]
    rw [hin] at h1
    rcases h1 with h | h <;> [left; right] <;> dsimp [φ_L, φ_R] <;> linarith
  have hReal_of : ∀ (L : C(U, {q : U × ℂ // (F_U q.1).IsRoot q.2}))
      (hL_proj : (fun q ↦ q.1.1) ∘ L = ContinuousMap.id U)
      (x_rot : EuclideanSpace ℝ (Fin 2)) (hinit : (L u₀).1.2 = (x_rot.ofLp 0 : ℂ))
      (hx_ch : x_rot.ofLp 0 = φ_L t₀ ∨ x_rot.ofLp 0 = φ_R t₀) (t : ℝ) (ht : (t : ℂ) ∈ U),
      complexUnrot ξ₀ ![if ht' : (t : ℂ) ∈ U then (L ⟨(t : ℂ), ht'⟩).1.2 else 0, (t : ℂ)] ∈
        toComplexVec '' frontier K := by
    intro L hL_proj x_rot hinit hx_ch t ht
    have hcase : ∀ (φ : ℝ → ℝ) (hcont : ContinuousOn φ I_U)
        (hfr : ∀ t ∈ Ioo (rhoNeg K_rot e₁) (rhoPos K_rot e₁),
          WithLp.toLp 2 ![φ t, t] ∈ frontier K_rot)
        (h0 : x_rot.ofLp 0 = φ t₀),
        complexUnrot ξ₀ ![if ht' : (t : ℂ) ∈ U then (L ⟨(t : ℂ), ht'⟩).1.2 else 0, (t : ℂ)] ∈
          toComplexVec '' frontier K := fun φ hcont hfr h0 ↦ by
      have hf_eq : (if ht' : (t : ℂ) ∈ U then (L ⟨(t : ℂ), ht'⟩).1.2 else 0) = (φ t : ℂ) := by
        simpa [ht] using hφ_lift φ hcont hfr L hL_proj (by rw [hinit, h0]) t ht
      have hx_fr : WithLp.toLp 2 ![φ t, t] ∈ frontier K_rot := hfr t (hI_U_sub ht)
      rw [himg_fr] at hx_fr
      rcases hx_fr with ⟨x₀, hx₀, hx₀_eq⟩
      refine ⟨x₀, hx₀, ?_⟩
      have hvec : ![(if ht' : (t : ℂ) ∈ U then (L ⟨(t : ℂ), ht'⟩).1.2 else 0), (t : ℂ)] =
          toComplexVec (WithLp.toLp 2 ![φ t, t]) := by
        ext i; fin_cases i <;> simp [hf_eq]
      rw [hvec, complexUnrot_toComplexVec ξ₀ hξ₀, ← hx₀_eq, e.symm_apply_apply]
    rcases hx_ch with hL | hR
    · exact hcase φ_L hφL_cont hφL_fr hL
    · exact hcase φ_R hφR_cont hφR_fr hR
  have hReal : ∀ t : ℝ, (t : ℂ) ∈ U →
      F_a t ∈ toComplexVec '' frontier K ∧ F_b t ∈ toComplexVec '' frontier K := fun t ht ↦
    ⟨hReal_of L_a hLa_proj a_rot (by simpa [e_a] using congrArg (fun q ↦ q.1.2) hLa_init)
        (hch_of a_rot ha_rot_fr ha_rot_one) t ht,
      hReal_of L_b hLb_proj b_rot (by simpa [e_b] using congrArg (fun q ↦ q.1.2) hLb_init)
        (hch_of b_rot hb_rot_fr hb_rot_one) t ht⟩
  have hInit_of : ∀ (L : C(U, {q : U × ℂ // (F_U q.1).IsRoot q.2}))
      (x : EuclideanSpace ℝ (Fin 2)) (hx1 : (e x).ofLp 1 = t₀)
      (hinit : (L u₀).1.2 = ((e x).ofLp 0 : ℂ)),
      complexUnrot ξ₀ ![if ht' : (t₀ : ℂ) ∈ U then (L ⟨(t₀ : ℂ), ht'⟩).1.2 else 0, (t₀ : ℂ)] =
        toComplexVec x := fun L x hx1 hinit ↦ by
    have hvec : ![(if ht' : (t₀ : ℂ) ∈ U then (L ⟨(t₀ : ℂ), ht'⟩).1.2 else 0), (t₀ : ℂ)] =
        toComplexVec (e x) := by
      ext i; fin_cases i
      · simpa [ht₀_U] using (show (L ⟨(t₀ : ℂ), ht₀_U⟩).1.2 = ((e x).ofLp 0 : ℂ) from hinit)
      · simp [hx1]
    rw [hvec, complexUnrot_toComplexVec ξ₀ hξ₀ (e x)]
    change toComplexVec ((rotToE1 ξ₀ hξ₀).symm (e x)) = toComplexVec x
    rw [show (rotToE1 ξ₀ hξ₀).symm (e x) = x from e.symm_apply_apply x]
  have hInit : F_a (t₀ : ℂ) = toComplexVec a ∧ F_b (t₀ : ℂ) = toComplexVec b :=
    ⟨hInit_of L_a a ha_rot_one (by simpa [u₀, e_a] using congrArg (fun q ↦ q.1.2) hLa_init),
      hInit_of L_b b hb_rot_one (by simpa [u₀, e_b] using congrArg (fun q ↦ q.1.2) hLb_init)⟩
  exact ⟨T, U, F_a, F_b, hTU, ht₀_T, hT_path, hT_unbdd, hU_open, hU_conn, hU_conv,
    hFa_an, hFb_an, hLineCurve, hReal, hInit⟩

end AnalyticBranches

/-! ### 4. Analytic continuation identity (`\label{L:ext}`, `\label{L:P=F}`) -/

section AnalyticExtensionIdentity

/-- **Lemma (`\label{L:ext}`, `\label{L:P=F}`, Section 4 of `arXiv:2102.12275v1`)**:
If $P(\xi_0, t)$ agrees with $A_K(\xi_0, t)^m$ on $(\rho_-(\xi_0), \rho_+(\xi_0))$ and $F^a, F^b$
are holomorphic boundary branches on an open connected neighborhood $U \ni t_0$ satisfying
(i)--(iii), then $P(\xi_0, t) = \langle \xi_0^\perp, F^a(t) - F^b(t) \rangle^m$ for all
$t \in U$, where $\xi_0^\perp = \|a - b\|^{-1}(a - b)$. -/
theorem lemma_ext {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ‖ξ₀‖ = 1)
    {m : ℕ} {P : ℝ[X]}
    (hP : ∀ t ∈ Ioo (rhoNeg K ξ₀) (rhoPos K ξ₀), planarChordLength K ξ₀ t ^ m = P.eval t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (rhoNeg K ξ₀) (rhoPos K ξ₀))
    {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsConnected U) (ht₀_U : (t₀ : ℂ) ∈ U)
    {F_a F_b : ℂ → Fin 2 → ℂ}
    (hFa_an : AnalyticOnNhd ℂ F_a U) (hFb_an : AnalyticOnNhd ℂ F_b U)
    (hLine : ∀ t ∈ U, F_a t ∈ complexLine ξ₀ t ∧ F_b t ∈ complexLine ξ₀ t)
    (hReal : ∀ t : ℝ, (t : ℂ) ∈ U →
      F_a t ∈ toComplexVec '' frontier K ∧ F_b t ∈ toComplexVec '' frontier K)
    (hInit : F_a (t₀ : ℂ) = toComplexVec a ∧ F_b (t₀ : ℂ) = toComplexVec b) :
    ∀ t ∈ U, (P.map Complex.ofRealHom).eval t =
      (complexDot (‖a - b‖⁻¹ • (a - b)) (F_a t - F_b t)) ^ m := by
  let ξ₀_perp : EuclideanSpace ℝ (Fin 2) := ‖a - b‖⁻¹ • (a - b)
  let lhs : ℂ → ℂ := fun t ↦ (P.map Complex.ofRealHom).eval t
  let rhs : ℂ → ℂ := fun t ↦ (complexDot ξ₀_perp (F_a t - F_b t)) ^ m
  have hlhs_an : AnalyticOnNhd ℂ lhs U := by
    let PC := P.map Complex.ofRealHom
    have hsum : lhs = fun t : ℂ ↦
        ∑ k ∈ Finset.range (PC.natDegree + 1), PC.coeff k * t ^ k := by
      ext t; exact Polynomial.eval_eq_sum_range t
    rw [hsum]
    exact Finset.analyticOnNhd_fun_sum _ fun k _ ↦
      analyticOnNhd_const.mul (analyticOnNhd_id.pow k)
  have hrhs_an : AnalyticOnNhd ℂ rhs U :=
    (analyticOnNhd_complexDot ξ₀_perp (hFa_an.sub hFb_an)).pow m
  have hnorm_pos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hperp_norm : ‖ξ₀_perp‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hperp_orth : ⟪ξ₀_perp, ξ₀⟫_ℝ = 0 := by
    have ha_l : ⟪a, ξ₀⟫_ℝ = t₀ := by
      have hl := (hLine (t₀ : ℂ) ht₀_U).1
      rw [mem_complexLine_iff_complexDot, hInit.1, complexDot_toComplexVec] at hl
      exact Complex.ofReal_injective hl
    have hb_l : ⟪b, ξ₀⟫_ℝ = t₀ := by
      have hl := (hLine (t₀ : ℂ) ht₀_U).2
      rw [mem_complexLine_iff_complexDot, hInit.2, complexDot_toComplexVec] at hl
      exact Complex.ofReal_injective hl
    rw [inner_smul_left, RCLike.conj_to_real, inner_sub_left, ha_l, hb_l, sub_self, mul_zero]
  let g : ℂ → ℝ := fun z ↦ (complexDot ξ₀_perp (F_a z - F_b z)).re
  have hg_cont : ContinuousAt g (t₀ : ℂ) :=
    Complex.continuous_re.continuousAt.comp
      ((analyticAt_complexDot ξ₀_perp
        ((hFa_an _ ht₀_U).sub (hFb_an _ ht₀_U))).continuousAt)
  have hg_val : g (t₀ : ℂ) = ‖a - b‖ := by
    dsimp [g, ξ₀_perp]
    rw [hInit.1, hInit.2, ← toComplexVec_sub, complexDot_toComplexVec, Complex.ofReal_re,
      inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hnorm_pos.ne']
  obtain ⟨r₁, hr₁, hr₁_U⟩ := Metric.isOpen_iff.mp hU_open (t₀ : ℂ) ht₀_U
  obtain ⟨r₂, hr₂, hr₂_Ioo⟩ := Metric.isOpen_iff.mp isOpen_Ioo t₀ ht₀
  obtain ⟨r₃, hr₃, hr₃_pos⟩ := Metric.continuousAt_iff.mp hg_cont ‖a - b‖ hnorm_pos
  let r : ℝ := min r₁ (min r₂ r₃)
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  have hagree : ∀ t : ℝ, |t - t₀| < r → lhs (t : ℂ) = rhs (t : ℂ) := fun t ht ↦ by
    have hdist : dist (t : ℂ) (t₀ : ℂ) = |t - t₀| := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have ht_U : (t : ℂ) ∈ U := hr₁_U (Metric.mem_ball.mpr (hdist ▸ ht.trans_le (min_le_left _ _)))
    have ht_Ioo : t ∈ Ioo (rhoNeg K ξ₀) (rhoPos K ξ₀) :=
      hr₂_Ioo (Metric.mem_ball.mpr (by
        rw [Real.dist_eq]
        exact ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    have hg_pos : 0 < g (t : ℂ) := by
      have hd := hr₃_pos (Metric.mem_ball.mpr (hdist ▸
        ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
      rw [Real.dist_eq, hg_val, abs_sub_lt_iff] at hd
      linarith [hd.2]
    rcases (hReal t ht_U).1 with ⟨xa, hxa_fr, hxa_eq⟩
    rcases (hReal t ht_U).2 with ⟨xb, hxb_fr, hxb_eq⟩
    have hxa_line : ⟪xa, ξ₀⟫_ℝ = t := by
      have hl := (hLine (t : ℂ) ht_U).1
      rw [mem_complexLine_iff_complexDot, ← hxa_eq, complexDot_toComplexVec] at hl
      exact Complex.ofReal_injective hl
    have hxb_line : ⟪xb, ξ₀⟫_ℝ = t := by
      have hl := (hLine (t : ℂ) ht_U).2
      rw [mem_complexLine_iff_complexDot, ← hxb_eq, complexDot_toComplexVec] at hl
      exact Complex.ofReal_injective hl
    have hdot_eq : complexDot ξ₀_perp (F_a (t : ℂ) - F_b (t : ℂ)) =
        (⟪xa - xb, ξ₀_perp⟫_ℝ : ℂ) := by
      rw [← hxa_eq, ← hxb_eq, ← toComplexVec_sub, complexDot_toComplexVec]
    have hinner_pos : 0 < ⟪xa - xb, ξ₀_perp⟫_ℝ := by
      have hre : g (t : ℂ) = ⟪xa - xb, ξ₀_perp⟫_ℝ := by
        dsimp [g]; rw [hdot_eq, Complex.ofReal_re]
      rwa [← hre]
    have hxab_ne : xa ≠ xb := fun heq ↦ by
      rw [heq, sub_self, inner_zero_left] at hinner_pos
      exact lt_irrefl 0 hinner_pos
    have hperp_c : ξ₀_perp = ⟪ξ₀_perp, perpUnit2 ξ₀⟫_ℝ • perpUnit2 ξ₀ :=
      eq_inner_smul_perpUnit2_of_inner_eq_zero hξ₀ hperp_orth
    have hc_abs : |⟪ξ₀_perp, perpUnit2 ξ₀⟫_ℝ| = 1 := by
      have h1 : ‖ξ₀_perp‖ = |⟪ξ₀_perp, perpUnit2 ξ₀⟫_ℝ| * ‖perpUnit2 ξ₀‖ := by
        conv_lhs => rw [hperp_c]
        rw [norm_smul, Real.norm_eq_abs]
      rw [hperp_norm, norm_perpUnit2, hξ₀, mul_one] at h1
      exact h1.symm
    have hdiff_c : xa - xb = ⟪xa - xb, perpUnit2 ξ₀⟫_ℝ • perpUnit2 ξ₀ :=
      eq_inner_smul_perpUnit2_of_inner_eq_zero hξ₀ (by
        rw [inner_sub_left, hxa_line, hxb_line, sub_self])
    have hsa := frontier_slice_eq_chordLeft_or_chordRight hK hξ₀ ht_Ioo hxa_fr hxa_line
    have hsb := frontier_slice_eq_chordLeft_or_chordRight hK hξ₀ ht_Ioo hxb_fr hxb_line
    have hs_ne : ⟪xa, perpUnit2 ξ₀⟫_ℝ ≠ ⟪xb, perpUnit2 ξ₀⟫_ℝ := fun hs ↦ by
      have h0 : ⟪xa - xb, perpUnit2 ξ₀⟫_ℝ = 0 := by rw [inner_sub_left, hs, sub_self]
      rw [h0, zero_smul, sub_eq_zero] at hdiff_c
      exact hxab_ne hdiff_c
    have hlen_abs : |⟪xa - xb, perpUnit2 ξ₀⟫_ℝ| = planarChordLength K ξ₀ t := by
      rw [planarChordLength_eq_chordRight_sub_chordLeft hK hξ₀ ht_Ioo, inner_sub_left]
      have hlt := chordLeft_lt_chordRight hK hξ₀ ht_Ioo
      rcases hsa with haL | haR <;> rcases hsb with hbL | hbR
      · exact False.elim (hs_ne (haL.trans hbL.symm))
      · rw [haL, hbR, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
      · rw [haR, hbL, abs_of_pos (sub_pos.mpr hlt)]
      · exact False.elim (hs_ne (haR.trans hbR.symm))
    have hinner_eq_len : ⟪xa - xb, ξ₀_perp⟫_ℝ = planarChordLength K ξ₀ t := by
      rw [← abs_of_pos hinner_pos]
      conv_lhs => rw [show ⟪xa - xb, ξ₀_perp⟫_ℝ =
        ⟪xa - xb, perpUnit2 ξ₀⟫_ℝ * ⟪ξ₀_perp, perpUnit2 ξ₀⟫_ℝ by
        conv_lhs => rw [hperp_c, inner_smul_right, mul_comm]]
      rw [abs_mul, hc_abs, mul_one, hlen_abs]
    dsimp [lhs, rhs]
    rw [hdot_eq, hinner_eq_len, ← Complex.ofReal_pow, hP t ht_Ioo,
      ← Complex.ofRealHom_eq_coe, Polynomial.eval_map_apply, Complex.ofRealHom_eq_coe]
  have hfreq : ∃ᶠ z in nhdsWithin (t₀ : ℂ) {(t₀ : ℂ)}ᶜ, lhs z = rhs z := by
    rw [Filter.frequently_iff]
    intro s hs
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hs
    obtain ⟨V, hV, hVs⟩ := hs
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp (isOpen_interior) _
      (mem_interior_iff_mem_nhds.mpr hV)
    let δ' : ℝ := min ε r / 2
    have hδ' : 0 < δ' := half_pos (lt_min hε hr)
    let z : ℂ := ((t₀ + δ' : ℝ) : ℂ)
    have hz_ne : z ≠ (t₀ : ℂ) := fun heq ↦ by
      have := Complex.ofReal_injective heq
      linarith
    have hz_ball : z ∈ Metric.ball (t₀ : ℂ) ε := by
      rw [Metric.mem_ball, Complex.dist_eq]
      have : z - (t₀ : ℂ) = (δ' : ℂ) := by simp [z]
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ']
      dsimp [δ']; linarith [min_le_left ε r]
    have hz_s : z ∈ s := hVs ⟨interior_subset (hεV hz_ball), hz_ne⟩
    refine ⟨z, hz_s, hagree (t₀ + δ') ?_⟩
    rw [add_sub_cancel_left, abs_of_pos hδ']
    dsimp [δ']; linarith [min_le_right ε r]
  exact fun t ht ↦ hlhs_an.eqOn_of_preconnected_of_frequently_eq hrhs_an
    hU_conn.isPreconnected ht₀_U hfreq ht

end AnalyticExtensionIdentity

end Papers.arxiv_2102_12275
