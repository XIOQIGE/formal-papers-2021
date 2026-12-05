module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -F. Pommaret, "How Many Structure
   Constants Do Exist in Riemannian Geometry", arXiv:2105.15126 (v1),
   https://arxiv.org/abs/2105.15126. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.GeometricStructures.Pseudogroups
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Two-Dimensional Riemannian Structure: Metric Pullbacks and Christoffel Symbols

This module formalizes the metric pullback pseudogroup and Christoffel symbol foundations of
Section 3 of J.-F. Pommaret, *How Many Structure Constants Do Exist in Riemannian Geometry*
(`arXiv:2105.15126v1`):

0. **Coordinate partial derivatives and Jacobians**: `riemPartial`, `jacobianMat`, linearity,
   Leibniz rule, Schwartz symmetry (`riemPartial_comm`, `riemPartial_comm3`), and the 2D
   determinant derivative `riemPartial_det_dim2`.
1. **2D Euclidean isometry pseudogroup and metric pullbacks**: `pullbackMetric`,
   `det_pullbackMetric`, `euclidMetric2`, `euclidIsometryPseudogroup2D`, and `rigidMotion2D`.
2. **Christoffel symbols, TauCeti bridges, trace identity, and erratum witness**:
   `coordChristoffel`, `coordChristoffel_comm`, `coordChristoffel_eq_tauCeti`,
   `coordChristoffel_eq_christoffelOfJet`, the trace identity
   $\gamma^r_{ri} = \frac{1}{2}\omega^{rs}\partial_i\omega_{rs} =
   \partial_i\log\sqrt{\det\omega}$, and `erratumMetric186_trace_ne_partial_sqrt_det` witnessing
   the missing $\log$ in the literal displayed trace formula of Section 3.

## Source correspondence

Formalizes the first part of `main.tex` Section 3 under standard
Lean axioms.
-/

public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2105_15126

/-! ### 0. Coordinate partial derivatives and Jacobian matrices -/

/-- Directional partial derivative $\partial_i f(x)$ of a scalar function on $\mathbb{R}^n$. -/
noncomputable def riemPartial {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Definitional unfolding of `riemPartial`. -/
theorem riemPartial_def {n : ℕ} (i : Fin n) :
    riemPartial i = fun f x ↦ fderiv ℝ f x (Pi.single i 1) := by rfl

/-- Pointwise evaluation of `riemPartial`. -/
@[simp] theorem riemPartial_apply {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    riemPartial i f x = fderiv ℝ f x (Pi.single i 1) := by rfl

/-- Coordinate partial derivative of a constant function vanishes. -/
theorem riemPartial_const {n : ℕ} (i : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    riemPartial i (fun _ ↦ c) x = 0 := by
  simp [riemPartial_apply]

/-- Coordinate partial derivative of the $j$-th coordinate projection is $\delta_{ji}$. -/
theorem riemPartial_proj {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    riemPartial i (fun y ↦ y j) x = if j = i then 1 else 0 := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt (x := x)
  change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x
      (Pi.single i 1) = _
  rw [h.fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply]

/-- Additivity of `riemPartial` for functions differentiable at `x`. -/
theorem riemPartial_add {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    riemPartial i (fun y ↦ f y + g y) x = riemPartial i f x + riemPartial i g x := by
  rw [riemPartial_apply, (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv, add_apply]; rfl

/-- Subtractivity of `riemPartial` for functions differentiable at `x`. -/
theorem riemPartial_sub {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    riemPartial i (fun y ↦ f y - g y) x = riemPartial i f x - riemPartial i g x := by
  rw [riemPartial_apply, (hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv, sub_apply]; rfl

/-- Constant-multiple linearity of `riemPartial`. -/
theorem riemPartial_const_mul {n : ℕ} (i : Fin n) (c : ℝ) {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) :
    riemPartial i (fun y ↦ c * f y) x = c * riemPartial i f x := by
  rw [riemPartial_apply, (hf.hasFDerivAt.const_mul c).fderiv, smul_apply, smul_eq_mul]; rfl

/-- Product rule for `riemPartial`. -/
theorem riemPartial_mul {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    riemPartial i (fun y ↦ f y * g y) x =
      riemPartial i f x * g x + f x * riemPartial i g x := by
  rw [riemPartial_apply, (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, riemPartial_apply]; ring

/-- Finite-sum linearity of `riemPartial`. -/
theorem riemPartial_sum {n : ℕ} {ι : Type*} (s : Finset ι) (i : Fin n)
    {f : ι → (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    riemPartial i (fun y ↦ ∑ a ∈ s, f a y) x = ∑ a ∈ s, riemPartial i (f a) x := by
  have h : HasFDerivAt (fun y ↦ ∑ a ∈ s, f a y) (∑ a ∈ s, fderiv ℝ (f a) x) x :=
    HasFDerivAt.fun_sum fun a ha ↦ (hf a ha).hasFDerivAt
  rw [riemPartial_apply, h.fderiv, sum_apply]; rfl

/-- Locality of `riemPartial` under eventual equality in a neighborhood of `x`. -/
theorem riemPartial_congr_nhds {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (h : f =ᶠ[𝓝 x] g) : riemPartial i f x = riemPartial i g x := by
  simp only [riemPartial_apply, h.fderiv_eq]

/-- Smoothness regularity of `riemPartial i f` at `x`. -/
theorem contDiffAt_riemPartial {n : ℕ} {m k : WithTop ℕ∞} (i : Fin n)
    {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hf : ContDiffAt ℝ k f x) (hk : m + 1 ≤ k) :
    ContDiffAt ℝ m (riemPartial i f) x :=
  (hf.fderiv_right hk).clm_apply contDiffAt_const

/-- Schwarz symmetry of mixed second partial derivatives for $C^2$ functions. -/
theorem riemPartial_comm {n : ℕ} (i j : Fin n) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    riemPartial i (riemPartial j f) x = riemPartial j (riemPartial i f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hstep : ∀ a b : Fin n, riemPartial a (riemPartial b f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single b 1) := fun a b ↦ by
    have hclm := (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single b (1 : ℝ)) x)).fderiv
    change fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single b 1)) x (Pi.single a 1) = _
    rw [hclm]; simp
  rw [hstep i j, hstep j i]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq (Pi.single i 1) (Pi.single j 1)

/-- Outer symmetry of third-order mixed partial derivatives for $C^3$ functions. -/
theorem riemPartial_comm3 {n : ℕ} (i l j : Fin n) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 3 f x) :
    riemPartial i (riemPartial l (riemPartial j f)) x =
      riemPartial j (riemPartial l (riemPartial i f)) x := by
  have hlj : riemPartial l (riemPartial j f) =ᶠ[𝓝 x] riemPartial j (riemPartial l f) :=
    (hf.eventually (by simp)).mono fun y hy ↦ riemPartial_comm l j (hy.of_le (by norm_num))
  have hli : riemPartial l (riemPartial i f) =ᶠ[𝓝 x] riemPartial i (riemPartial l f) :=
    (hf.eventually (by simp)).mono fun y hy ↦ riemPartial_comm l i (hy.of_le (by norm_num))
  rw [riemPartial_congr_nhds i hlj, riemPartial_congr_nhds j hli]
  exact riemPartial_comm i j (contDiffAt_riemPartial l hf (by norm_num))

/-- The Jacobian matrix $J(f)(x)_{ki} = \partial_i f^k(x)$ of a map
$f : \mathbb{R}^n \to \mathbb{R}^n$. -/
noncomputable def jacobianMat {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k i ↦ riemPartial i (fun y ↦ f y k) x

/-- Definitional unfolding of `jacobianMat`. -/
theorem jacobianMat_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    jacobianMat f x = Matrix.of fun k i ↦ riemPartial i (fun y ↦ f y k) x := by rfl

/-- Entry evaluation of `jacobianMat`. -/
@[simp] theorem jacobianMat_apply {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (k i : Fin n) :
    jacobianMat f x k i = riemPartial i (fun y ↦ f y k) x := by rfl

/-- Relation between Jacobian matrix entries and the Fréchet derivative on standard basis
vectors. -/
theorem jacobianMat_apply_eq_fderiv {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) (k i : Fin n) :
    jacobianMat f x k i = fderiv ℝ f x (Pi.single i 1) k := by
  have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).hasFDerivAt.comp x
    hf.hasFDerivAt
  change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k ∘ f) x
      (Pi.single i 1) = _
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

private lemma jacobianMat_comp {n : ℕ} {g f : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    jacobianMat (g ∘ f) x = jacobianMat g (f x) * jacobianMat f x := by
  ext k i
  rw [jacobianMat_apply_eq_fderiv (hg.comp x hf), fderiv_comp x hg hf,
    ContinuousLinearMap.comp_apply, Matrix.mul_apply]
  have hvec : fderiv ℝ f x (Pi.single i 1) =
      ∑ r : Fin n, (fderiv ℝ f x (Pi.single i 1) r) • Pi.single r (1 : ℝ) := by
    ext s; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hvec]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, jacobianMat_apply_eq_fderiv hg,
    jacobianMat_apply_eq_fderiv hf, mul_comm]

private lemma jacobianMat_affine {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B x : Fin n → ℝ) :
    jacobianMat (fun y ↦ A.mulVec y + B) x = A := by
  ext k i
  have hproj : ∀ r : Fin n, DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y r) x := fun r ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r).differentiableAt
  have hfun : (fun y : Fin n → ℝ ↦ (A.mulVec y + B) k) =
      fun y ↦ (∑ r, A k r * y r) + B k := funext fun y ↦ by simp [Matrix.mulVec, dotProduct]
  have hd_sum : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ ∑ r, A k r * y r) x :=
    DifferentiableAt.fun_sum fun r _ ↦ (differentiableAt_const (A k r)).fun_mul (hproj r)
  rw [jacobianMat_apply, hfun, riemPartial_add i hd_sum (differentiableAt_const _),
    riemPartial_const, add_zero,
    riemPartial_sum Finset.univ i (f := fun r y ↦ A k r * y r)
      fun r _ ↦ (differentiableAt_const (A k r)).fun_mul (hproj r)]
  have hterm : ∀ r : Fin n,
      riemPartial i (fun y ↦ A k r * y r) x = if r = i then A k r else 0 := fun r ↦ by
    rw [riemPartial_const_mul i (A k r) (hproj r), riemPartial_proj]
    split_ifs <;> ring
  simp_rw [hterm]
  simp

/-! ### 1. 2D Euclidean isometry pseudogroup and metric differential invariants -/

/-- Pullback of a coordinate metric field $\omega$ along a map $f : \mathbb{R}^n \to \mathbb{R}^n$:
$(f^*\omega)(x) = J(f)(x)^{\mathsf{T}}\,\omega(f(x))\,J(f)(x)$. -/
noncomputable def pullbackMetric {n : ℕ} (ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (jacobianMat f x)ᵀ * ω (f x) * jacobianMat f x

/-- Definitional unfolding of `pullbackMetric`. -/
theorem pullbackMetric_def {n : ℕ} (ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    pullbackMetric ω f x = (jacobianMat f x)ᵀ * ω (f x) * jacobianMat f x := by rfl

/-- Entry formula
$\Phi_{ij}(x) = \sum_{k,l} \omega_{kl}(f(x))\,\partial_i f^k(x)\,\partial_j f^l(x)$. -/
@[simp] theorem pullbackMetric_apply {n : ℕ} (ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (i j : Fin n) :
    pullbackMetric ω f x i j =
      ∑ k, ∑ l, ω (f x) k l * riemPartial i (fun y ↦ f y k) x *
        riemPartial j (fun y ↦ f y l) x := by
  rw [pullbackMetric_def, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [jacobianMat_apply]; ring

/-- Determinant transformation law $\det(f^*\omega)(x) = \det(\omega(f(x)))\,(\det J(f)(x))^2$. -/
theorem det_pullbackMetric {n : ℕ} (ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    (pullbackMetric ω f x).det = (ω (f x)).det * (jacobianMat f x).det ^ 2 := by
  rw [pullbackMetric_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring

/-- The flat Euclidean metric $\omega = (dx^1)^2 + (dx^2)^2$ on $\mathbb{R}^2$. -/
def euclidMetric2 : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Definitional unfolding of `euclidMetric2`. -/
theorem euclidMetric2_def : euclidMetric2 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Entry evaluation of `euclidMetric2`. -/
@[simp] theorem euclidMetric2_apply (i j : Fin 2) :
    euclidMetric2 i j = if i = j then 1 else 0 := by
  simp [euclidMetric2_def, Matrix.one_apply]

/-- Explicit 2D Euclidean metric differential invariants $\Phi_{11}, \Phi_{22}, \Phi_{12}$. -/
theorem pullbackMetric_euclidMetric2_entries (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    pullbackMetric (fun _ ↦ euclidMetric2) y x 0 0 =
        riemPartial 0 (fun z ↦ y z 0) x ^ 2 + riemPartial 0 (fun z ↦ y z 1) x ^ 2 ∧
      pullbackMetric (fun _ ↦ euclidMetric2) y x 1 1 =
        riemPartial 1 (fun z ↦ y z 0) x ^ 2 + riemPartial 1 (fun z ↦ y z 1) x ^ 2 ∧
      pullbackMetric (fun _ ↦ euclidMetric2) y x 0 1 =
        riemPartial 0 (fun z ↦ y z 0) x * riemPartial 1 (fun z ↦ y z 0) x +
          riemPartial 0 (fun z ↦ y z 1) x * riemPartial 1 (fun z ↦ y z 1) x := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [pullbackMetric_apply, Fin.sum_univ_two, pow_two]

/-- Determinant of the Euclidean metric pullback equals the squared Jacobian $\Delta^2$. -/
theorem det_pullbackMetric_euclidMetric2 (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    (pullbackMetric (fun _ ↦ euclidMetric2) y x).det = (jacobianMat y x).det ^ 2 := by
  rw [det_pullbackMetric, euclidMetric2_def, Matrix.det_one, one_mul]

/-- The Lie pseudogroup of smooth local isometries of the flat 2D Euclidean metric. -/
noncomputable def euclidIsometryPseudogroup2D : Manifold.Pseudogroup (Fin 2 → ℝ) where
  elems := {g | ContDiffOn ℝ (⊤ : ℕ∞) g g.source ∧ ContDiffOn ℝ (⊤ : ℕ∞) g.symm g.target ∧
    (∀ x ∈ g.source, pullbackMetric (fun _ ↦ euclidMetric2) g x = euclidMetric2) ∧
    (∀ y ∈ g.target, pullbackMetric (fun _ ↦ euclidMetric2) g.symm y = euclidMetric2)}
  refl_mem := by
    refine ⟨contDiffOn_id, contDiffOn_id, ?_, ?_⟩ <;>
    · intro x _
      have hid : jacobianMat (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) x = 1 := by
        ext k i; change riemPartial i (fun y ↦ y k) x = (1 : Matrix (Fin 2) (Fin 2) ℝ) k i
        rw [riemPartial_proj, Matrix.one_apply]
      change (jacobianMat id x)ᵀ * euclidMetric2 * jacobianMat id x = euclidMetric2
      rw [hid, Matrix.transpose_one, one_mul, mul_one]
  symm_mem := fun h ↦ ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
  trans_mem := fun {g₁ g₂} h₁ h₂ ↦ by
    have hcomp : ∀ (f₁ f₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ),
        DifferentiableAt ℝ f₁ x → DifferentiableAt ℝ f₂ (f₁ x) →
        pullbackMetric (fun _ ↦ euclidMetric2) f₁ x = euclidMetric2 →
        pullbackMetric (fun _ ↦ euclidMetric2) f₂ (f₁ x) = euclidMetric2 →
        pullbackMetric (fun _ ↦ euclidMetric2) (f₂ ∘ f₁) x = euclidMetric2 := by
      intro f₁ f₂ x hd1 hd2 hf1 hf2
      have h2 : (jacobianMat f₂ (f₁ x))ᵀ * euclidMetric2 * jacobianMat f₂ (f₁ x) =
          euclidMetric2 := hf2
      have hassoc :
          ((jacobianMat f₂ (f₁ x) * jacobianMat f₁ x)ᵀ * euclidMetric2) *
            (jacobianMat f₂ (f₁ x) * jacobianMat f₁ x) =
          (jacobianMat f₁ x)ᵀ *
            ((jacobianMat f₂ (f₁ x))ᵀ * euclidMetric2 * jacobianMat f₂ (f₁ x)) *
            jacobianMat f₁ x := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      rw [pullbackMetric_def, jacobianMat_comp hd2 hd1, hassoc, h2]
      exact hf1
    refine ⟨h₂.1.comp (h₁.1.mono inter_subset_left) (fun _ hx ↦ hx.2),
      h₁.2.1.comp (h₂.2.1.mono inter_subset_left) (fun _ hy ↦ hy.2), ?_, ?_⟩
    · intro x hx
      exact hcomp g₁ g₂ x
        ((h₁.1.contDiffAt (g₁.open_source.mem_nhds hx.1)).differentiableAt (by simp))
        ((h₂.1.contDiffAt (g₂.open_source.mem_nhds hx.2)).differentiableAt (by simp))
        (h₁.2.2.1 x hx.1) (h₂.2.2.1 (g₁ x) hx.2)
    · intro y hy
      exact hcomp g₂.symm g₁.symm y
        ((h₂.2.1.contDiffAt (g₂.open_target.mem_nhds hy.1)).differentiableAt (by simp))
        ((h₁.2.1.contDiffAt (g₁.open_target.mem_nhds hy.2)).differentiableAt (by simp))
        (h₂.2.2.2 y hy.1) (h₁.2.2.2 (g₂.symm y) hy.2)
  restr_mem := fun {g} hg _ _ ↦
    ⟨hg.1.mono inter_subset_left, hg.2.1.mono (fun _ hy ↦ hy.1),
      fun x hx ↦ hg.2.2.1 x hx.1, fun y hy ↦ hg.2.2.2 y hy.1⟩
  gluing_mem := fun g hglue ↦ by
    have hinv_loc : ∀ {y}, y ∈ g.target →
        ∃ h ∈ {k : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ) |
          ContDiffOn ℝ (⊤ : ℕ∞) k k.source ∧ ContDiffOn ℝ (⊤ : ℕ∞) k.symm k.target ∧
          (∀ x ∈ k.source, pullbackMetric (fun _ ↦ euclidMetric2) k x = euclidMetric2) ∧
          (∀ z ∈ k.target, pullbackMetric (fun _ ↦ euclidMetric2) k.symm z = euclidMetric2)},
        y ∈ h.target ∧ g.symm =ᶠ[𝓝 y] h.symm := fun {y} hy ↦ by
      obtain ⟨h, hh, U, hU, hxU, hUg, hUh, hgh, hsymm⟩ := hglue (g.symm y) (g.map_target hy)
      have hyimg : y ∈ g '' U := ⟨g.symm y, hxU, g.right_inv hy⟩
      have hopen : IsOpen (g '' U) := g.isOpen_image_of_subset_source hU hUg
      have hyht : y ∈ h.target := by
        rw [← g.right_inv hy, hgh hxU]; exact h.map_source (hUh hxU)
      exact ⟨h, hh, hyht, Filter.eventuallyEq_of_mem (hopen.mem_nhds hyimg) hsymm⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨h, hh, U, hU, hxU, _, hUh, hgh, _⟩ := hglue x hx
      exact ((hh.1.contDiffAt (h.open_source.mem_nhds (hUh hxU))).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU.mem_nhds hxU) hgh)).contDiffWithinAt
    · intro y hy
      obtain ⟨h, hh, hyht, heq⟩ := hinv_loc hy
      exact ((hh.2.1.contDiffAt (h.open_target.mem_nhds hyht)).congr_of_eventuallyEq
        heq).contDiffWithinAt
    · intro x hx
      obtain ⟨h, hh, U, hU, hxU, _, hUh, hgh, _⟩ := hglue x hx
      have heq : jacobianMat g x = jacobianMat h x := by
        ext k i; exact riemPartial_congr_nhds i
          ((Filter.eventuallyEq_of_mem (hU.mem_nhds hxU) hgh).mono fun z hz ↦ congrFun hz k)
      rw [pullbackMetric_def, heq]; exact hh.2.2.1 x (hUh hxU)
    · intro y hy
      obtain ⟨h, hh, hyht, heq⟩ := hinv_loc hy
      have hjeq : jacobianMat g.symm y = jacobianMat h.symm y := by
        ext k i; exact riemPartial_congr_nhds i (heq.mono fun z hz ↦ congrFun hz k)
      rw [pullbackMetric_def, hjeq]; exact hh.2.2.2 y hyht

/-- Global planar rigid motion $x \mapsto A x + B$ for $A \in O(2)$ as a partial homeomorphism. -/
def rigidMotion2D (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (B : Fin 2 → ℝ) :
    OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ) where
  toFun x := A.mulVec x + B
  invFun y := Aᵀ.mulVec (y - B)
  source := Set.univ
  target := Set.univ
  map_source' _ _ := trivial
  map_target' _ _ := trivial
  left_inv' x _ := by
    rw [add_sub_cancel_right, Matrix.mulVec_mulVec,
      (Matrix.mem_orthogonalGroup_iff' _ _).mp hA, Matrix.one_mulVec]
  right_inv' y _ := by
    rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff _ _).mp hA,
      Matrix.one_mulVec, sub_add_cancel]
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun :=
    (A.mulVecLin.toContinuousLinearMap.continuous.add continuous_const).continuousOn
  continuousOn_invFun :=
    (Aᵀ.mulVecLin.toContinuousLinearMap.continuous.comp
      (continuous_id.sub continuous_const)).continuousOn

/-- Every planar rigid motion $x \mapsto Ax + B$ with $A \in O(2)$ lies in
`euclidIsometryPseudogroup2D`. -/
theorem rigidMotion2D_mem_euclidIsometryPseudogroup2D (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (B : Fin 2 → ℝ) :
    rigidMotion2D A hA B ∈ euclidIsometryPseudogroup2D.elems := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 2 → ℝ ↦ A.mulVec x + B) :=
    A.mulVecLin.toContinuousLinearMap.contDiff.add contDiff_const
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 2 → ℝ ↦ Aᵀ.mulVec (y - B)) :=
    Aᵀ.mulVecLin.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  refine ⟨h1.contDiffOn, h2.contDiffOn, ?_, ?_⟩
  · intro x _
    change (jacobianMat (fun z ↦ A.mulVec z + B) x)ᵀ * euclidMetric2 *
      jacobianMat (fun z ↦ A.mulVec z + B) x = euclidMetric2
    rw [jacobianMat_affine, euclidMetric2_def, mul_one,
      (Matrix.mem_orthogonalGroup_iff' _ _).mp hA]
  · intro y _
    have hinv : (fun z : Fin 2 → ℝ ↦ Aᵀ.mulVec (z - B)) =
        fun z ↦ Aᵀ.mulVec z + -(Aᵀ.mulVec B) := by
      ext z i; rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
    change (jacobianMat (fun z ↦ Aᵀ.mulVec (z - B)) y)ᵀ * euclidMetric2 *
      jacobianMat (fun z ↦ Aᵀ.mulVec (z - B)) y = euclidMetric2
    rw [hinv, jacobianMat_affine, Matrix.transpose_transpose, euclidMetric2_def, mul_one,
      (Matrix.mem_orthogonalGroup_iff _ _).mp hA]

/-! ### 2. Christoffel symbols, TauCeti bridge, trace identity, and erratum witness -/

/-- Coordinate Christoffel symbols of the second kind for a metric matrix field $\omega$:
$\gamma^k_{ij} = \frac{1}{2}\sum_r \omega^{kr}(\partial_i\omega_{rj} + \partial_j\omega_{ir} -
\partial_r\omega_{ij})$. -/
noncomputable def coordChristoffel {n : ℕ} (ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (k i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ r, (ω x)⁻¹ k r *
    (riemPartial i (fun y ↦ ω y r j) x + riemPartial j (fun y ↦ ω y i r) x -
      riemPartial r (fun y ↦ ω y i j) x)

/-- Definitional unfolding of `coordChristoffel`. -/
theorem coordChristoffel_def {n : ℕ} (ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :
    coordChristoffel ω = fun x k i j ↦ (1 / 2 : ℝ) * ∑ r, (ω x)⁻¹ k r *
      (riemPartial i (fun y ↦ ω y r j) x + riemPartial j (fun y ↦ ω y i r) x -
        riemPartial r (fun y ↦ ω y i j) x) := by rfl

/-- Pointwise evaluation of `coordChristoffel`. -/
@[simp] theorem coordChristoffel_apply {n : ℕ} (ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (k i j : Fin n) :
    coordChristoffel ω x k i j =
      (1 / 2 : ℝ) * ∑ r, (ω x)⁻¹ k r *
        (riemPartial i (fun y ↦ ω y r j) x + riemPartial j (fun y ↦ ω y i r) x -
          riemPartial r (fun y ↦ ω y i j) x) := by rfl

/-- Symmetry $\gamma^k_{ij} = \gamma^k_{ji}$ for a metric symmetric on a neighborhood of `x`. -/
theorem coordChristoffel_comm {n : ℕ} {ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hsymm : ∀ᶠ y in 𝓝 x, (ω y).IsSymm) (k i j : Fin n) :
    coordChristoffel ω x k i j = coordChristoffel ω x k j i := by
  simp only [coordChristoffel_apply]; congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [riemPartial_congr_nhds i (hsymm.mono fun y hy ↦ (hy.apply j r).symm),
    riemPartial_congr_nhds j (hsymm.mono fun y hy ↦ (hy.apply r i).symm),
    riemPartial_congr_nhds r (hsymm.mono fun y hy ↦ (hy.apply j i).symm)]; ring

/-- Continuous bilinear form field associated to a coordinate matrix field $\omega$. -/
noncomputable def metricToCLM {n : ℕ} (ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ ∑ i, ∑ j, ω x i j * u i * v j
          map_add' := fun v₁ v₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v; simp only [add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, Pi.add_apply]
        simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext v; simp only [smul_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }

/-- Pointwise evaluation of `metricToCLM`. -/
@[simp] theorem metricToCLM_apply {n : ℕ} (ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x u v : Fin n → ℝ) :
    metricToCLM ω x u v = ∑ i, ∑ j, ω x i j * u i * v j := by rfl

private lemma metricToCLM_apply_basis {n : ℕ} (ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i j : Fin n) :
    metricToCLM ω x (Pi.basisFun ℝ (Fin n) i) (Pi.basisFun ℝ (Fin n) j) = ω x i j := by
  simp [metricToCLM_apply, Pi.basisFun_apply, Pi.single_apply]

/-- Bridge to `TauCeti.Manifold.christoffelSecondKind`: in `Pi.basisFun ℝ (Fin n)`, the
coordinates of `TauCeti.Manifold.christoffelSecondKind` for `metricToCLM ω` agree identically
with `coordChristoffel ω`. -/
theorem coordChristoffel_eq_tauCeti {n : ℕ} {ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hsymm : ∀ᶠ y in 𝓝 x, (ω y).IsSymm) (hdet : (ω x).det ≠ 0)
    (hdiff : ∀ a b, DifferentiableAt ℝ (fun y ↦ ω y a b) x) (k i j : Fin n) :
    (Pi.basisFun ℝ (Fin n)).repr
      (TauCeti.Manifold.christoffelSecondKind (metricToCLM ω) x
        (Pi.basisFun ℝ (Fin n) i) (Pi.basisFun ℝ (Fin n) j)) k =
      coordChristoffel ω x k i j := by
  let b := Pi.basisFun ℝ (Fin n)
  have hsymm_x : (ω x).IsSymm := hsymm.self_of_nhds
  have hmat' : LinearMap.BilinForm.toMatrix b (metricToCLM ω x).toBilinForm = ω x := by
    ext r s; rw [LinearMap.BilinForm.toMatrix_apply]; exact metricToCLM_apply_basis ω x r s
  have hBsymm : (metricToCLM ω x).toBilinForm.IsSymm :=
    (LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm (b := b)).mp (hmat'.symm ▸ hsymm_x)
  have hmat : LinearMap.toMatrix₂ b b (metricToCLM ω x).toBilinForm = ω x := by
    ext r s; rw [LinearMap.toMatrix₂_apply]; exact metricToCLM_apply_basis ω x r s
  have hnd : (metricToCLM ω x).toBilinForm.Nondegenerate :=
    (metricToCLM ω x).toBilinForm.nondegenerate_of_det_ne_zero b (by rw [hmat']; exact hdet)
  have hclm_diff : DifferentiableAt ℝ (metricToCLM ω) x := by
    let Eab : Fin n → Fin n → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) := fun a c ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) a).smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) c)
    have hsum : metricToCLM ω = fun y ↦ ∑ a, ∑ c, ω y a c • Eab a c := by
      ext y u v
      simp only [metricToCLM_apply, Eab, sum_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hsum]
    exact DifferentiableAt.fun_sum fun a _ ↦ DifferentiableAt.fun_sum fun c _ ↦
      (hdiff a c).smul_const (Eab a c)
  rw [TauCeti.Manifold.repr_christoffelSecondKind hBsymm hnd b i j k, hmat, coordChristoffel_apply,
    one_div]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hd : ∀ a c d : Fin n,
      fderiv ℝ (metricToCLM ω) x (b a) (b c) (b d) = riemPartial a (fun y ↦ ω y c d) x := by
    intro a c d
    rw [← TauCeti.fderiv_clm_apply_const_apply₂ hclm_diff (b c) (b d) (b a)]
    have hfun : (fun y ↦ metricToCLM ω y (b c) (b d)) = fun y ↦ ω y c d :=
      funext fun y ↦ metricToCLM_apply_basis ω y c d
    rw [hfun, riemPartial_apply, Pi.basisFun_apply]
  rw [hd i j r, hd j i r, hd r i j,
    riemPartial_congr_nhds i (hsymm.mono fun y hy ↦ hy.apply r j)]

/-- Bridge to `TauCeti.Manifold.christoffelOfJet`: when `ω` is symmetric near `x`,
`coordChristoffel ω x k i j` equals `TauCeti.Manifold.christoffelOfJet (ω x)` evaluated at the
first-order coordinate partial jet `fun a b c ↦ riemPartial a (fun y ↦ ω y b c) x`. -/
theorem coordChristoffel_eq_christoffelOfJet {n : ℕ}
    {ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hsymm : ∀ᶠ y in 𝓝 x, (ω y).IsSymm) (k i j : Fin n) :
    coordChristoffel ω x k i j =
      TauCeti.Manifold.christoffelOfJet (ω x)
        (fun a b c ↦ riemPartial a (fun y ↦ ω y b c) x) i j k := by
  rw [coordChristoffel_apply, TauCeti.Manifold.christoffelOfJet_def, one_div]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [riemPartial_congr_nhds i (hsymm.mono fun y hy ↦ (hy.apply r j).symm)]

/-- General-$n$ Christoffel trace identity
$\gamma^r_{ri} = \frac{1}{2}\sum_{r,s} \omega^{rs}\partial_i \omega_{rs}$. -/
theorem sum_coordChristoffel_trace {n : ℕ} {ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hsymm : ∀ᶠ y in 𝓝 x, (ω y).IsSymm) (i : Fin n) :
    ∑ r, coordChristoffel ω x r r i =
      (1 / 2 : ℝ) * ∑ r, ∑ s, (ω x)⁻¹ r s * riemPartial i (fun y ↦ ω y r s) x := by
  have hinv_symm : ((ω x)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsymm.self_of_nhds.eq]
  simp only [coordChristoffel_apply, ← Finset.mul_sum]; congr 1
  have hsplit : ∀ r s : Fin n,
      (ω x)⁻¹ r s * (riemPartial r (fun y ↦ ω y s i) x + riemPartial i (fun y ↦ ω y r s) x -
        riemPartial s (fun y ↦ ω y r i) x) =
      (ω x)⁻¹ r s * riemPartial i (fun y ↦ ω y r s) x +
      ((ω x)⁻¹ r s * riemPartial r (fun y ↦ ω y s i) x -
        (ω x)⁻¹ r s * riemPartial s (fun y ↦ ω y r i) x) := fun r s ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hcancel :
      ∑ r, ∑ s, (ω x)⁻¹ r s * riemPartial r (fun y ↦ ω y s i) x =
        ∑ r, ∑ s, (ω x)⁻¹ r s * riemPartial s (fun y ↦ ω y r i) x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
      rw [hinv_symm.apply r s]
  linarith

/-- Product-rule expansion of $\partial_i \det(\omega)$ for a $2 \times 2$ matrix field. -/
theorem riemPartial_det_dim2 {ω : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {x : Fin 2 → ℝ}
    (hdiff : ∀ a b, DifferentiableAt ℝ (fun y ↦ ω y a b) x) (i : Fin 2) :
    riemPartial i (fun y ↦ (ω y).det) x =
      riemPartial i (fun y ↦ ω y 0 0) x * ω x 1 1 +
      ω x 0 0 * riemPartial i (fun y ↦ ω y 1 1) x -
      riemPartial i (fun y ↦ ω y 0 1) x * ω x 1 0 -
      ω x 0 1 * riemPartial i (fun y ↦ ω y 1 0) x := by
  have hdet : (fun y ↦ (ω y).det) = fun y ↦ ω y 0 0 * ω y 1 1 - ω y 0 1 * ω y 1 0 :=
    funext fun y ↦ Matrix.det_fin_two (ω y)
  rw [hdet,
    riemPartial_sub i ((hdiff 0 0).fun_mul (hdiff 1 1)) ((hdiff 0 1).fun_mul (hdiff 1 0)),
    riemPartial_mul i (hdiff 0 0) (hdiff 1 1), riemPartial_mul i (hdiff 0 1) (hdiff 1 0)]; ring

/-- Exact 2D Christoffel trace-determinant identity:
$\gamma^r_{ri} = \frac{1}{2}\frac{\partial_i\det\omega}{\det\omega} =
\partial_i\log\sqrt{\det\omega}$. -/
theorem sum_coordChristoffel_eq_riemPartial_log_sqrt_det
    {ω : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {x : Fin 2 → ℝ}
    (hsymm : ∀ᶠ y in 𝓝 x, (ω y).IsSymm) (hdet : 0 < (ω x).det)
    (hdiff : ∀ a b, DifferentiableAt ℝ (fun y ↦ ω y a b) x) (i : Fin 2) :
    ∑ r : Fin 2, coordChristoffel ω x r r i =
      riemPartial i (fun y ↦ Real.log (Real.sqrt (ω y).det)) x ∧
    ∑ r : Fin 2, coordChristoffel ω x r r i =
      (1 / 2 : ℝ) * riemPartial i (fun y ↦ (ω y).det) x / (ω x).det := by
  have h01 : ω x 1 0 = ω x 0 1 := hsymm.self_of_nhds.apply 0 1
  have h01d : riemPartial i (fun y ↦ ω y 1 0) x = riemPartial i (fun y ↦ ω y 0 1) x :=
    riemPartial_congr_nhds i (hsymm.mono fun y hy ↦ hy.apply 0 1)
  have hinv : (ω x)⁻¹ = (ω x).det⁻¹ • Matrix.of fun r s : Fin 2 ↦
      match r, s with
      | 0, 0 => ω x 1 1
      | 0, 1 => -ω x 0 1
      | 1, 0 => -ω x 1 0
      | 1, 1 => ω x 0 0 := by
    ext a b
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
    fin_cases a <;> fin_cases b <;> simp
  have hdet_ne : (ω x).det ≠ 0 := hdet.ne'
  have htrace_det : ∑ r : Fin 2, coordChristoffel ω x r r i =
      (1 / 2 : ℝ) * riemPartial i (fun y ↦ (ω y).det) x / (ω x).det := by
    rw [sum_coordChristoffel_trace hsymm, riemPartial_det_dim2 hdiff, hinv]
    simp only [Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, h01, h01d]
    field_simp; ring
  refine ⟨?_, htrace_det⟩
  have hdet_diff : DifferentiableAt ℝ (fun y ↦ (ω y).det) x := by
    have hdet_fun : (fun y ↦ (ω y).det) = fun y ↦ ω y 0 0 * ω y 1 1 - ω y 0 1 * ω y 1 0 :=
      funext fun y ↦ Matrix.det_fin_two (ω y)
    rw [hdet_fun]
    exact ((hdiff 0 0).fun_mul (hdiff 1 1)).fun_sub ((hdiff 0 1).fun_mul (hdiff 1 0))
  have hsqrt_pos : 0 < Real.sqrt (ω x).det := Real.sqrt_pos.mpr hdet
  have hfd := ((Real.hasDerivAt_log hsqrt_pos.ne').comp (ω x).det
    (Real.hasDerivAt_sqrt hdet_ne)).comp_hasFDerivAt x hdet_diff.hasFDerivAt
  have hcomp_eq : (fun y ↦ Real.log (Real.sqrt (ω y).det)) =
      (Real.log ∘ Real.sqrt) ∘ (fun y ↦ (ω y).det) := rfl
  rw [htrace_det, hcomp_eq, riemPartial_apply, riemPartial_apply, hfd.fderiv, smul_apply,
    smul_eq_mul]
  have hne : Real.sqrt (ω x).det ≠ 0 := hsqrt_pos.ne'
  field_simp; rw [Real.sq_sqrt hdet.le]

/-- Concrete smooth positive-definite 2D metric $\omega(x) = \mathrm{diag}(e^{2x_0}, 1)$
witnessing the missing $\log$ in the literal displayed trace formula of Section 3. -/
noncomputable def erratumMetric186 (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.exp (2 * x 0)
    | 1, 1 => 1
    | _, _ => 0

/-- Definitional unfolding of `erratumMetric186`. -/
theorem erratumMetric186_def :
    erratumMetric186 = fun x ↦ Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Real.exp (2 * x 0)
      | 1, 1 => 1
      | _, _ => 0 := by rfl

/-- Entry evaluation of `erratumMetric186`. -/
@[simp] theorem erratumMetric186_apply (x : Fin 2 → ℝ) (i j : Fin 2) :
    erratumMetric186 x i j = match i, j with
      | 0, 0 => Real.exp (2 * x 0)
      | 1, 1 => 1
      | _, _ => 0 := by rfl

/-- Counterexample witness: for `erratumMetric186` at $x_0 = (1, 0)$, the Christoffel trace
$\gamma^r_{r0} = 1$ differs from $\partial_0 \sqrt{\det\omega} = e \neq 1$. -/
theorem erratumMetric186_trace_ne_partial_sqrt_det :
    (∀ y, (erratumMetric186 y).IsSymm) ∧
    (∀ y, 0 < (erratumMetric186 y).det) ∧
    ∑ r : Fin 2, coordChristoffel erratumMetric186 ![1, 0] r r 0 = 1 ∧
    riemPartial 0 (fun y ↦ Real.sqrt (erratumMetric186 y).det) ![1, 0] = Real.exp 1 ∧
    ∑ r : Fin 2, coordChristoffel erratumMetric186 ![1, 0] r r 0 ≠
      riemPartial 0 (fun y ↦ Real.sqrt (erratumMetric186 y).det) ![1, 0] := by
  have hsymm : ∀ y, (erratumMetric186 y).IsSymm := fun y ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [erratumMetric186_apply]
  have hdet_eq : ∀ y, (erratumMetric186 y).det = Real.exp (2 * y 0) := fun y ↦ by
    simp [Matrix.det_fin_two, erratumMetric186_apply]
  have hdet_pos : ∀ y, 0 < (erratumMetric186 y).det := fun y ↦ by
    rw [hdet_eq]; exact Real.exp_pos _
  have hsqrt_eq : ∀ y, Real.sqrt (erratumMetric186 y).det = Real.exp (y 0) := fun y ↦ by
    rw [hdet_eq, show 2 * y 0 = y 0 + y 0 by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]
  have hlog_eq : (fun y ↦ Real.log (Real.sqrt (erratumMetric186 y).det)) = fun y ↦ y 0 :=
    funext fun y ↦ by rw [hsqrt_eq y, Real.log_exp]
  have hdiff : ∀ a b : Fin 2, DifferentiableAt ℝ (fun y ↦ erratumMetric186 y a b) ![1, 0] := by
    intro a b; fin_cases a <;> fin_cases b
    · change DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ Real.exp (2 * y 0)) ![1, 0]
      exact ((differentiableAt_const (2 : ℝ)).fun_mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).differentiableAt
        ).exp
    · exact differentiableAt_const 0
    · exact differentiableAt_const 0
    · exact differentiableAt_const 1
  have htrace : ∑ r : Fin 2, coordChristoffel erratumMetric186 ![1, 0] r r 0 = 1 := by
    rw [(sum_coordChristoffel_eq_riemPartial_log_sqrt_det
      (Filter.Eventually.of_forall hsymm) (hdet_pos _) hdiff 0).1, hlog_eq, riemPartial_proj]
    simp
  have hsqrt_deriv :
      riemPartial 0 (fun y ↦ Real.sqrt (erratumMetric186 y).det) ![1, 0] = Real.exp 1 := by
    have hfun : (fun y ↦ Real.sqrt (erratumMetric186 y).det) =
        Real.exp ∘ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)) :=
      funext fun y ↦ hsqrt_eq y
    have hfd := (Real.hasDerivAt_exp ((![1, 0] : Fin 2 → ℝ) 0)).comp_hasFDerivAt ![1, 0]
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).hasFDerivAt
    rw [hfun, riemPartial_apply, hfd.fderiv]; simp
  refine ⟨hsymm, hdet_pos, htrace, hsqrt_deriv, ?_⟩
  rw [htrace, hsqrt_deriv]; exact ne_of_lt (Real.one_lt_exp_iff.mpr zero_lt_one)

end Papers.arxiv_2105_15126
