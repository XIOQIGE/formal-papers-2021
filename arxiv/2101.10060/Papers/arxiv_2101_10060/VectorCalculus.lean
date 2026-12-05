module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Nikitin, Carlos Canudas-de-Wit, Paolo
   Frasca, "A Continuation Method for Large-Scale Modeling and Control: from ODEs to PDE, a
   Round Trip", arXiv:2101.10060 (v1), https://arxiv.org/abs/2101.10060. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Euclidean Vector and Matrix Calculus, Isotropy, and Transport Identities

This module formalizes the multidimensional Euclidean vector and matrix calculus framework from
Section V and the Appendix of Denis Nikitin, Carlos Canudas-de-Wit, and Paolo Frasca,
*"A Continuation Method for Large-Scale Modeling and Control: from ODEs to PDE, a Round Trip"*
(`arXiv:2101.10060v1`), under standard Lean axioms.

## Main Definitions and Results

* `euclidBasis`, `intVecToEuclid`: canonical standard basis vectors and integer-lattice embeddings
  into `EuclideanSpace ℝ (Fin n)`.
* `partialDerivX`, `gradX`, `divX`, `laplacianX`, `jacobianX`, `matVecApply`, `outerProd`,
  `matDivX`: spatial differential and tensor-algebraic operators on `EuclideanSpace ℝ (Fin n)` with
  coordinatewise API, product rules, chain rules, and `partialDerivX_comm`.
* `prop1_divergence_identity`: rewriting the quadratic directional derivative of a scaled
  matrix-vector field as a matrix divergence minus a lower-order divergence contraction.
* `IsIsotropicMatrix`: isotropy of the compression Jacobian as a positive scalar multiple of a
  rotation matrix in `Matrix.specialOrthogonalGroup (Fin n) ℝ`, together with its determinant
  (`isotropic_det`, `isotropic_det_pos`), unit (`isotropic_isUnit`), inverse
  (`isotropic_inv_eq_smul_transpose`, `isotropic_inv_eq_sq_inv_smul_transpose`), specific-distance
  (`isotropic_det_eq_specificDist_zpow`, `isotropic_det_eq_specificDist_pow_inv`), metric-tensor
  (`isotropic_inv_mul_inv_transpose`), and norm-scaling (`norm_matVecApply_isotropic_inv`)
  identities.
* `lemma1_det_jacobian_transport`: when the Jacobian of a $C^2$ mapping satisfies the matrix
  transport equation, its determinant satisfies the scalar continuity equation.
* `lemma2_isotropic_divergence_zero`: for any $C^2$ mapping with an isotropic Jacobian, the
  divergence of the density-weighted inverse Jacobian vanishes identically.

## Source Correspondence

* Section V-A (`ODE_to_PDE_paper.tex`, lines 976–1085): Euclidean Jacobian kinematics and
  Proposition 1 (`\label{Prop_1}`, `\label{Prop_1_Q}`, `\label{Prop_1_Q_T}`,
  `\label{Prop_1_scalar}`).
* Section V-B (`ODE_to_PDE_paper.tex`, lines 1088–1148): Assumption 1 (Isotropy) and isotropic
  metric identity (`\label{Isotropy_tensor}`).
* Appendix (`ODE_to_PDE_paper.tex`, lines 1371–1468): Lemma 1 (`\label{App_3_J}`,
  `\label{App_3_detJ}`) and Lemma 2 (`\label{App_4}`, `\label{App_4_isotropy}`,
  `\label{App_4_tech_1}`–`\label{App_4_Mx_div_2}`).

## Formalization notes

None in the scope of this module.
-/

public section

namespace Papers.arxiv_2101_10060

open scoped Matrix

variable {n : ℕ}

/-! ### Standard Basis, Integer Multi-Indices, and Spatial Partial Derivatives -/

/-- The `k`-th standard orthonormal basis vector of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclidBasis (k : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1

theorem euclidBasis_def (k : Fin n) : euclidBasis k = EuclideanSpace.single k (1 : ℝ) := by rfl
@[simp] theorem euclidBasis_apply (k j : Fin n) :
    (euclidBasis k).ofLp j = if j = k then 1 else 0 := PiLp.single_apply 2 ℝ k 1 j
@[simp] theorem norm_euclidBasis (k : Fin n) : ‖euclidBasis k‖ = 1 := by
  rw [euclidBasis_def, PiLp.norm_single, norm_one]

private theorem euclid_eq_sum_euclidBasis (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ k : Fin n, v.ofLp k • euclidBasis k := by ext j; simp [Finset.sum_apply]

/-- Embedding of an integer multi-index `q : Fin n → ℤ` into `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def intVecToEuclid (q : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k ↦ (q k : ℝ))

theorem intVecToEuclid_def (q : Fin n → ℤ) :
    intVecToEuclid q = WithLp.toLp 2 (fun k ↦ (q k : ℝ)) := by rfl
@[simp] theorem intVecToEuclid_apply (q : Fin n → ℤ) (k : Fin n) :
    (intVecToEuclid q).ofLp k = (q k : ℝ) := by rfl
@[simp] theorem intVecToEuclid_zero : intVecToEuclid (0 : Fin n → ℤ) = 0 := by ext k; simp
@[simp] theorem intVecToEuclid_neg (q : Fin n → ℤ) :
    intVecToEuclid (-q) = -intVecToEuclid q := by ext k; simp
@[simp] theorem intVecToEuclid_add (p q : Fin n → ℤ) :
    intVecToEuclid (p + q) = intVecToEuclid p + intVecToEuclid q := by ext k; simp
@[simp] theorem norm_sq_intVecToEuclid (q : Fin n → ℤ) :
    ‖intVecToEuclid q‖ ^ 2 = ∑ k : Fin n, (q k : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [intVecToEuclid_apply, Real.norm_eq_abs, sq_abs]

section PartialDeriv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Partial derivative with respect to the `k`-th Euclidean coordinate on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def partialDerivX (k : Fin n) (f : EuclideanSpace ℝ (Fin n) → E)
    (x : EuclideanSpace ℝ (Fin n)) : E :=
  fderiv ℝ f x (euclidBasis k)

theorem partialDerivX_def (k : Fin n) (f : EuclideanSpace ℝ (Fin n) → E)
    (x : EuclideanSpace ℝ (Fin n)) : partialDerivX k f x = fderiv ℝ f x (euclidBasis k) := by rfl
@[simp] theorem partialDerivX_const (k : Fin n) (c : E) (x : EuclideanSpace ℝ (Fin n)) :
    partialDerivX k (fun _ ↦ c) x = 0 := by simp [partialDerivX_def]
@[simp] theorem partialDerivX_neg (k : Fin n) (f : EuclideanSpace ℝ (Fin n) → E)
    (x : EuclideanSpace ℝ (Fin n)) : partialDerivX k (fun y ↦ -f y) x = -partialDerivX k f x := by
  change fderiv ℝ (-f) x (euclidBasis k) = -fderiv ℝ f x (euclidBasis k); simp [fderiv_neg]

theorem partialDerivX_add (k : Fin n) {f g : EuclideanSpace ℝ (Fin n) → E}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDerivX k (fun y ↦ f y + g y) x = partialDerivX k f x + partialDerivX k g x := by
  simp [partialDerivX_def, fderiv_fun_add hf hg]

theorem partialDerivX_sub (k : Fin n) {f g : EuclideanSpace ℝ (Fin n) → E}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDerivX k (fun y ↦ f y - g y) x = partialDerivX k f x - partialDerivX k g x := by
  simp [partialDerivX_def, fderiv_fun_sub hf hg]

theorem partialDerivX_const_smul (k : Fin n) (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → E}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    partialDerivX k (fun y ↦ c • f y) x = c • partialDerivX k f x := by
  simp [partialDerivX_def, fderiv_fun_const_smul hf c]

theorem partialDerivX_sum {ι : Type*} (k : Fin n) (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → E} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    partialDerivX k (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, partialDerivX k (f i) x := by
  have hfn : (fun y ↦ ∑ i ∈ s, f i y) = ∑ i ∈ s, f i := by ext y; simp
  rw [partialDerivX_def, hfn, fderiv_sum hf, FunLike.coe_sum, Finset.sum_apply]; rfl

theorem partialDerivX_smul (k : Fin n) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → E} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ x) (hf : DifferentiableAt ℝ f x) :
    partialDerivX k (fun y ↦ φ y • f y) x =
      partialDerivX k φ x • f x + φ x • partialDerivX k f x := by
  simp [partialDerivX_def, fderiv_fun_smul hφ hf, add_comm]

theorem partialDerivX_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : Fin n)
    {g : E → F} {f : EuclideanSpace ℝ (Fin n) → E} {x : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    partialDerivX k (fun y ↦ g (f y)) x = fderiv ℝ g (f x) (partialDerivX k f x) := by
  change fderiv ℝ (g ∘ f) x (euclidBasis k) = fderiv ℝ g (f x) (fderiv ℝ f x (euclidBasis k))
  rw [fderiv_comp x hg hf, ContinuousLinearMap.comp_apply]

theorem partialDerivX_comp_real (k : Fin n) {g : ℝ → E} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g (φ x))
    (hφ : DifferentiableAt ℝ φ x) :
    partialDerivX k (fun y ↦ g (φ y)) x = partialDerivX k φ x • deriv g (φ x) := by
  rw [partialDerivX_comp k hg hφ, hg.hasDerivAt.hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply]

private theorem fderiv_apply_eq_sum_partialDerivX (f : EuclideanSpace ℝ (Fin n) → E)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ f x v = ∑ k : Fin n, v.ofLp k • partialDerivX k f x := by
  conv_lhs => rw [euclid_eq_sum_euclidBasis v]
  rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, partialDerivX_def]

theorem contDiff_partialDerivX (k : Fin n) {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (partialDerivX k f) :=
  (hf.contDiff_fderiv_apply (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).comp
    (contDiff_id.prodMk contDiff_const)

theorem differentiable_partialDerivX (k : Fin n) {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : ContDiff ℝ 2 f) : Differentiable ℝ (partialDerivX k f) :=
  (contDiff_partialDerivX k hf).differentiable one_ne_zero

/-- Symmetry of second spatial partial derivatives (Schwarz's theorem) for $C^2$ fields on
`EuclideanSpace ℝ (Fin n)`. -/
theorem partialDerivX_comm (j k : Fin n) {f : EuclideanSpace ℝ (Fin n) → E} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDerivX j (partialDerivX k f) x = partialDerivX k (partialDerivX j f) x := by
  have hfd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero
  have heval : ∀ a b : Fin n, partialDerivX a (partialDerivX b f) x =
      (fderiv ℝ (fderiv ℝ f) x (euclidBasis a)) (euclidBasis b) := fun a b ↦ by
    let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] E) →L[ℝ] E :=
      ContinuousLinearMap.apply ℝ E (euclidBasis b)
    change fderiv ℝ (ev ∘ fderiv ℝ f) x (euclidBasis a) = _
    rw [fderiv_comp x ev.differentiableAt (hfd x), ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply]
    rfl
  rw [heval j k, heval k j]
  exact (hf.contDiffAt.isSymmSndFDerivAt
    (by simp [minSmoothness_of_isRCLikeNormedField])).eq (euclidBasis j) (euclidBasis k)

end PartialDeriv

@[simp] theorem partialDerivX_coord (k j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    partialDerivX k (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp j) x = if j = k then 1 else 0 := by
  change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) j) x (euclidBasis k) = if j = k then 1 else 0
  rw [ContinuousLinearMap.fderiv]; exact euclidBasis_apply k j

theorem partialDerivX_const_mul (k : Fin n) (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    partialDerivX k (fun y ↦ c * f y) x = c * partialDerivX k f x := by
  simpa [smul_eq_mul] using partialDerivX_const_smul k c hf

theorem partialDerivX_mul_const (k : Fin n) {f : EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    partialDerivX k (fun y ↦ f y * c) x = partialDerivX k f x * c := by
  have hfn : (fun y ↦ f y * c) = fun y ↦ c * f y := by ext y; ring
  rw [hfn, partialDerivX_const_mul k c hf, mul_comm]

theorem partialDerivX_mul (k : Fin n) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDerivX k (fun y ↦ f y * g y) x =
      partialDerivX k f x * g x + f x * partialDerivX k g x := by
  simp only [partialDerivX_def, fderiv_fun_mul hf hg, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem partialDerivX_finsetProd {ι : Type*} [DecidableEq ι] (k : Fin n) (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    partialDerivX k (fun y ↦ ∏ i ∈ s, f i y) x =
      ∑ i ∈ s, (∏ j ∈ s.erase i, f j x) * partialDerivX k (f i) x := by
  rw [partialDerivX_def, fderiv_finsetProd hf, FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [partialDerivX_def]

theorem partialDerivX_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : Fin n)
    {u v : EuclideanSpace ℝ (Fin n) → E} {x : EuclideanSpace ℝ (Fin n)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    partialDerivX k (fun y ↦ inner ℝ (u y) (v y)) x =
      inner ℝ (partialDerivX k u x) (v x) + inner ℝ (u x) (partialDerivX k v x) := by
  rw [partialDerivX_def, fderiv_inner_apply ℝ hu hv, add_comm, ← partialDerivX_def,
    ← partialDerivX_def]

theorem partialDerivX_zpow (k : Fin n) (m : ℤ) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ x) (hφ0 : φ x ≠ 0) :
    partialDerivX k (fun y ↦ φ y ^ m) x = (m : ℝ) * φ x ^ (m - 1) * partialDerivX k φ x := by
  have hg : DifferentiableAt ℝ (fun r : ℝ ↦ r ^ m) (φ x) := differentiableAt_zpow.mpr (Or.inl hφ0)
  rw [partialDerivX_comp_real k hg hφ, deriv_zpow, smul_eq_mul]; ring

theorem partialDerivX_euclid_apply {m : ℕ} (k : Fin n)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (i : Fin m) :
    (partialDerivX k f x).ofLp i = partialDerivX k (fun y ↦ (f y).ofLp i) x := by
  have hcomp := partialDerivX_comp k (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt hf
  rw [ContinuousLinearMap.fderiv] at hcomp; exact hcomp.symm

/-! ### Gradient, Divergence, Laplacian, Jacobian, Outer Product, and Matrix Divergence -/

/-- Euclidean gradient of a scalar field `φ : EuclideanSpace ℝ (Fin n) → ℝ`. -/
noncomputable def gradX (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k ↦ partialDerivX k φ x)

theorem gradX_def (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradX φ x = WithLp.toLp 2 (fun k ↦ partialDerivX k φ x) := by rfl
@[simp] theorem gradX_apply (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (k : Fin n) : (gradX φ x).ofLp k = partialDerivX k φ x := by rfl
@[simp] theorem gradX_const (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) : gradX (fun _ ↦ c) x = 0 := by
  ext k; simp

theorem inner_gradX_eq (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (gradX φ x) v = ∑ k : Fin n, partialDerivX k φ x * v.ofLp k := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]

theorem inner_gradX_eq_fderiv {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (v : EuclideanSpace ℝ (Fin n)) : inner ℝ (gradX φ x) v = fderiv ℝ φ x v := by
  rw [inner_gradX_eq, fderiv_apply_eq_sum_partialDerivX]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, mul_comm]

/-- Euclidean divergence of a vector field on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def divX (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin n, partialDerivX k (fun y ↦ (u y).ofLp k) x

theorem divX_def (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    divX u x = ∑ k : Fin n, partialDerivX k (fun y ↦ (u y).ofLp k) x := by rfl
@[simp] theorem divX_const (c x : EuclideanSpace ℝ (Fin n)) : divX (fun _ ↦ c) x = 0 := by
  simp [divX_def]
@[simp] theorem divX_neg (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : divX (fun y ↦ -u y) x = -divX u x := by
  simp [divX_def, Finset.sum_neg_distrib]

theorem divX_add {u v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    divX (fun y ↦ u y + v y) x = divX u x + divX v x := by
  rw [divX_def, divX_def, divX_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦
    partialDerivX_add k ((differentiableAt_piLp 2).mp hu k) ((differentiableAt_piLp 2).mp hv k)

theorem divX_sub {u v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    divX (fun y ↦ u y - v y) x = divX u x - divX v x := by
  rw [divX_def, divX_def, divX_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦
    partialDerivX_sub k ((differentiableAt_piLp 2).mp hu k) ((differentiableAt_piLp 2).mp hv k)

theorem divX_const_smul (c : ℝ) {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) :
    divX (fun y ↦ c • u y) x = c * divX u x := by
  rw [divX_def, divX_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦
    partialDerivX_const_mul k c ((differentiableAt_piLp 2).mp hu k)

/-- Euclidean Laplacian `Δφ = div(grad φ)` of a scalar field on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def laplacianX (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  divX (gradX φ) x

theorem laplacianX_def (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    laplacianX φ x = divX (gradX φ) x := by rfl
theorem laplacianX_eq_sum (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    laplacianX φ x = ∑ k : Fin n, partialDerivX k (partialDerivX k φ) x := by rfl
@[simp] theorem laplacianX_const (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    laplacianX (fun _ ↦ c) x = 0 := by
  rw [laplacianX_eq_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hc : partialDerivX k (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = fun _ ↦ 0 := by ext y; simp
  rw [hc, partialDerivX_const]
@[simp] theorem laplacianX_neg (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    laplacianX (fun y ↦ -φ y) x = -laplacianX φ x := by
  rw [laplacianX_eq_sum, laplacianX_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hn : partialDerivX k (fun y ↦ -φ y) = fun y ↦ -partialDerivX k φ y := by ext y; simp
  rw [hn, partialDerivX_neg]

theorem laplacianX_add {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hψ : ContDiff ℝ 2 ψ) (x : EuclideanSpace ℝ (Fin n)) :
    laplacianX (fun y ↦ φ y + ψ y) x = laplacianX φ x + laplacianX ψ x := by
  rw [laplacianX_eq_sum, laplacianX_eq_sum, laplacianX_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfn : partialDerivX k (fun y ↦ φ y + ψ y) =
      fun y ↦ partialDerivX k φ y + partialDerivX k ψ y := funext fun y ↦
    partialDerivX_add k (hφ.differentiable (by norm_num) y) (hψ.differentiable (by norm_num) y)
  rw [hfn, partialDerivX_add k (differentiable_partialDerivX k hφ x)
    (differentiable_partialDerivX k hψ x)]

theorem laplacianX_const_mul (c : ℝ) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (x : EuclideanSpace ℝ (Fin n)) : laplacianX (fun y ↦ c * φ y) x = c * laplacianX φ x := by
  rw [laplacianX_eq_sum, laplacianX_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfn : partialDerivX k (fun y ↦ c * φ y) = fun y ↦ c * partialDerivX k φ y :=
    funext fun y ↦ partialDerivX_const_mul k c (hφ.differentiable (by norm_num) y)
  rw [hfn, partialDerivX_const_mul k c (differentiable_partialDerivX k hφ x)]

/-- Euclidean Jacobian matrix `(∂M_i / ∂x_k)` of a vector map on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def jacobianX (M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦ partialDerivX k (fun y ↦ (M y).ofLp i) x

theorem jacobianX_def (M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianX M x = Matrix.of fun i k ↦ partialDerivX k (fun y ↦ (M y).ofLp i) x := by rfl
@[simp] theorem jacobianX_apply (M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i k : Fin n) :
    jacobianX M x i k = partialDerivX k (fun y ↦ (M y).ofLp i) x := by rfl
@[simp] theorem jacobianX_id (x : EuclideanSpace ℝ (Fin n)) :
    jacobianX (fun y : EuclideanSpace ℝ (Fin n) ↦ y) x = 1 := by ext i k; simp [Matrix.one_apply]
@[simp] theorem jacobianX_const (c x : EuclideanSpace ℝ (Fin n)) :
    jacobianX (fun _ ↦ c) x = 0 := by ext i k; simp
@[simp] theorem trace_jacobianX (M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : (jacobianX M x).trace = divX M x := by rfl

/-- Action of a real `n × n` matrix on `EuclideanSpace ℝ (Fin n)`. -/
def matVecApply (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A.mulVec (fun k ↦ v.ofLp k))

theorem matVecApply_def (A : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    matVecApply A v = WithLp.toLp 2 (A.mulVec (fun k ↦ v.ofLp k)) := by rfl
theorem matVecApply_ofLp (A : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (matVecApply A v).ofLp = A.mulVec v.ofLp := by rfl
@[simp] theorem matVecApply_apply (A : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : (matVecApply A v).ofLp i = ∑ j : Fin n, A i j * v.ofLp j := by rfl
@[simp] theorem matVecApply_one (v : EuclideanSpace ℝ (Fin n)) : matVecApply 1 v = v := by
  ext i; exact congrFun (Matrix.one_mulVec v.ofLp) i
@[simp] theorem matVecApply_zero (v : EuclideanSpace ℝ (Fin n)) : matVecApply 0 v = 0 := by
  ext i; simp
@[simp] theorem matVecApply_zero_right (A : Matrix (Fin n) (Fin n) ℝ) : matVecApply A 0 = 0 := by
  ext i; simp
@[simp] theorem matVecApply_mul (A B : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    matVecApply (A * B) v = matVecApply A (matVecApply B v) := by
  ext i; exact congrFun (Matrix.mulVec_mulVec v.ofLp A B).symm i
@[simp] theorem matVecApply_add (A : Matrix (Fin n) (Fin n) ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    matVecApply A (v + w) = matVecApply A v + matVecApply A w := by
  ext i; exact congrFun (Matrix.mulVec_add A v.ofLp w.ofLp) i
@[simp] theorem matVecApply_add_left (A B : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : matVecApply (A + B) v = matVecApply A v + matVecApply B v := by
  ext i; exact congrFun (Matrix.add_mulVec A B v.ofLp) i
@[simp] theorem matVecApply_sub (A : Matrix (Fin n) (Fin n) ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    matVecApply A (v - w) = matVecApply A v - matVecApply A w := by
  rw [sub_eq_add_neg, matVecApply_add]; ext i; simp [Finset.sum_neg_distrib, sub_eq_add_neg]
@[simp] theorem matVecApply_neg (A : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    matVecApply A (-v) = -matVecApply A v := by ext i; simp [Finset.sum_neg_distrib]
@[simp] theorem matVecApply_smul (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : matVecApply A (c • v) = c • matVecApply A v := by
  ext i; exact congrFun (Matrix.mulVec_smul A c v.ofLp) i
@[simp] theorem matVecApply_smul_left (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : matVecApply (c • A) v = c • matVecApply A v := by
  ext i; exact congrFun (Matrix.smul_mulVec c A v.ofLp) i

theorem inner_matVecApply (A : Matrix (Fin n) (Fin n) ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (matVecApply A v) w = inner ℝ v (matVecApply Aᵀ w) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, matVecApply_ofLp, dotProduct, Matrix.mulVec, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

theorem mulVec_jacobianX {M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hM : DifferentiableAt ℝ M x) (v : EuclideanSpace ℝ (Fin n)) :
    (jacobianX M x).mulVec v.ofLp = (fderiv ℝ M x v).ofLp := by
  ext i
  have hcoord : (fderiv ℝ M x v).ofLp i = fderiv ℝ (fun y ↦ (M y).ofLp i) x v := by
    have hcomp := fderiv_comp x (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt hM
    rw [ContinuousLinearMap.fderiv] at hcomp; exact (congrArg (fun L ↦ L v) hcomp).symm
  rw [hcoord, fderiv_apply_eq_sum_partialDerivX]; simp [Matrix.mulVec, dotProduct, mul_comm]

theorem matVecApply_jacobianX {M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hM : DifferentiableAt ℝ M x) (v : EuclideanSpace ℝ (Fin n)) :
    matVecApply (jacobianX M x) v = fderiv ℝ M x v := by
  ext i; exact congrFun (mulVec_jacobianX hM v) i

/-- Chain rule for Euclidean Jacobian matrices. -/
theorem jacobianX_comp {G F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hG : DifferentiableAt ℝ G (F x))
    (hF : DifferentiableAt ℝ F x) :
    jacobianX (fun y ↦ G (F y)) x = jacobianX G (F x) * jacobianX F x := by
  ext i k
  rw [jacobianX_apply, partialDerivX_comp k ((differentiableAt_piLp 2).mp hG i) hF,
    fderiv_apply_eq_sum_partialDerivX, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partialDerivX_euclid_apply k hF j, smul_eq_mul, mul_comm, jacobianX_apply, jacobianX_apply]

/-- Differentiability of a matrix-vector field `y ↦ matVecApply (A y) (u y)` at `x`. -/
theorem differentiableAt_matVecApply {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x) (hu : DifferentiableAt ℝ u x) :
    DifferentiableAt ℝ (fun y ↦ matVecApply (A y) (u y)) x := by
  rw [differentiableAt_piLp 2]; intro i
  simpa [matVecApply_apply] using (DifferentiableAt.fun_sum (u := Finset.univ) fun j _ ↦
    (hA i j).mul ((differentiableAt_piLp 2).mp hu j))

/-- Rank-one outer product `v wᵀ` of two vectors in `EuclideanSpace ℝ (Fin n)`. -/
def outerProd (v w : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ v.ofLp i * w.ofLp j

theorem outerProd_def (v w : EuclideanSpace ℝ (Fin n)) :
    outerProd v w = Matrix.of fun i j ↦ v.ofLp i * w.ofLp j := by rfl
@[simp] theorem outerProd_apply (v w : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    outerProd v w i j = v.ofLp i * w.ofLp j := by rfl
@[simp] theorem outerProd_transpose (v w : EuclideanSpace ℝ (Fin n)) :
    (outerProd v w)ᵀ = outerProd w v := by ext i j; simp [mul_comm]
@[simp] theorem trace_outerProd (v : EuclideanSpace ℝ (Fin n)) :
    (outerProd v v).trace = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq]
@[simp] theorem matVecApply_outerProd (v w z : EuclideanSpace ℝ (Fin n)) :
    matVecApply (outerProd v w) z = (∑ k : Fin n, w.ofLp k * z.ofLp k) • v := by
  ext i; simp only [matVecApply_apply, outerProd_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

theorem mul_outerProd_mul_transpose (A : Matrix (Fin n) (Fin n) ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) :
    A * outerProd v w * Aᵀ = outerProd (matVecApply A v) (matVecApply A w) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, outerProd_apply, matVecApply_apply,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Column-vector form of the row-vector matrix divergence:
`(matDivX A x)_j = ∑_i ∂_{x_i} A_{i, j}(x)`. -/
noncomputable def matDivX (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ ∑ i : Fin n, partialDerivX i (fun y ↦ A y i j) x)

theorem matDivX_def (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matDivX A x = WithLp.toLp 2 (fun j ↦ ∑ i : Fin n, partialDerivX i (fun y ↦ A y i j) x) := by
  rfl
@[simp] theorem matDivX_apply (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (matDivX A x).ofLp j = ∑ i : Fin n, partialDerivX i (fun y ↦ A y i j) x := by rfl
@[simp] theorem matDivX_const (C : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matDivX (fun _ ↦ C) x = 0 := by ext j; simp
@[simp] theorem matDivX_neg (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : matDivX (fun y ↦ -A y) x = -matDivX A x := by
  ext j; simp [Finset.sum_neg_distrib]

theorem matDivX_add {A B : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x)
    (hB : ∀ i j, DifferentiableAt ℝ (fun y ↦ B y i j) x) :
    matDivX (fun y ↦ A y + B y) x = matDivX A x + matDivX B x := by
  ext j; simp only [matDivX_apply, PiLp.add_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ partialDerivX_add i (hA i j) (hB i j)

theorem matDivX_sub {A B : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x)
    (hB : ∀ i j, DifferentiableAt ℝ (fun y ↦ B y i j) x) :
    matDivX (fun y ↦ A y - B y) x = matDivX A x - matDivX B x := by
  ext j; simp only [matDivX_apply, PiLp.sub_apply, Matrix.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ partialDerivX_sub i (hA i j) (hB i j)

/-! ### Divergence Product Rules and Quadratic Divergence Identity -/

/-- Product rule for the divergence of a scalar field multiplying a vector field. -/
theorem divX_smul {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hρ : DifferentiableAt ℝ ρ x) (hu : DifferentiableAt ℝ u x) :
    divX (fun y ↦ ρ y • u y) x =
      (∑ k : Fin n, partialDerivX k ρ x * (u x).ofLp k) + ρ x * divX u x := by
  rw [divX_def, divX_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ partialDerivX_mul k hρ ((differentiableAt_piLp 2).mp hu k)

/-- Product rule for the matrix divergence of a scalar field multiplying a matrix field. -/
theorem matDivX_smul {α : EuclideanSpace ℝ (Fin n) → ℝ}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hα : DifferentiableAt ℝ α x) (hJ : ∀ i j, DifferentiableAt ℝ (fun y ↦ J y i j) x) :
    matDivX (fun y ↦ α y • J y) x = matVecApply (J x)ᵀ (gradX α x) + α x • matDivX J x := by
  ext j
  simp only [matDivX_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply,
    matVecApply_apply, Matrix.transpose_apply, gradX_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [partialDerivX_mul i hα (hJ i j)]; ring

/-- Matrix divergence of a scalar multiple of the identity matrix equals the gradient. -/
@[simp] theorem matDivX_scalar_one (α : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matDivX (fun y ↦ α y • (1 : Matrix (Fin n) (Fin n) ℝ)) x = gradX α x := by
  ext j; rw [matDivX_apply, gradX_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hzero : (fun y ↦ (α y • (1 : Matrix (Fin n) (Fin n) ℝ)) i j) = fun _ ↦ 0 := by
      ext y; simp [Matrix.one_apply_ne hij]
    rw [hzero, partialDerivX_const]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- Divergence of the self-outer-product `h(y) h(y)ᵀ` of a differentiable vector field `h`. -/
theorem matDivX_outerProd_self {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hh : DifferentiableAt ℝ h x) :
    matDivX (fun y ↦ outerProd (h y) (h y)) x =
      matVecApply (jacobianX h x) (h x) + divX h x • h x := by
  ext j
  simp only [matDivX_apply, outerProd_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    matVecApply_apply, jacobianX_apply, divX_def, Finset.sum_mul]
  rw [add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDerivX_mul i ((differentiableAt_piLp 2).mp hh i) ((differentiableAt_piLp 2).mp hh j)]
  ring

/-- Divergence of a matrix field applied to a constant vector contracts the matrix divergence
with the constant vector. -/
theorem divX_matVecApply_const {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (v : EuclideanSpace ℝ (Fin n))
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x) :
    divX (fun y ↦ matVecApply (A y) v) x = ∑ m : Fin n, (matDivX A x).ofLp m * v.ofLp m := by
  rw [divX_def]
  have hstep : ∀ i : Fin n, partialDerivX i (fun y ↦ ∑ m : Fin n, A y i m * v.ofLp m) x =
      ∑ m : Fin n, partialDerivX i (fun y ↦ A y i m) x * v.ofLp m := fun i ↦ by
    rw [partialDerivX_sum i Finset.univ (fun m _ ↦ (hA i m).mul_const (v.ofLp m))]
    exact Finset.sum_congr rfl fun m _ ↦ partialDerivX_mul_const i (v.ofLp m) (hA i m)
  simp_rw [matVecApply_apply, hstep]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [matDivX_apply, Finset.sum_mul]

/-- Intermediate expansion of `(∂_x (φ h)) h` for a scalar field `φ` and vector field `h`. -/
theorem prop1_Q_expansion {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ x) (hh : DifferentiableAt ℝ h x) :
    matVecApply (jacobianX (fun y ↦ φ y • h y) x) (h x) =
      matVecApply (outerProd (h x) (h x)) (gradX φ x) +
        φ x • matVecApply (jacobianX h x) (h x) := by
  ext i
  simp only [matVecApply_apply, jacobianX_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    outerProd_apply, gradX_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [partialDerivX_mul k hφ ((differentiableAt_piLp 2).mp hh i)]; ring

/-- Divergence identity for the directional derivative of a scaled matrix-vector field:
for any integer multi-index `q`, differentiable scalar field `φ`, and matrix field `A` with
differentiable entries at `x`, `(∂_x (φ A q)) (A q)` equals
`∇ · (φ A q qᵀ Aᵀ) - φ A q qᵀ (∇ · A)ᵀ` in column-vector form. -/
theorem prop1_divergence_identity (q : Fin n → ℤ) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ x) (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x) :
    let qv := intVecToEuclid q
    matVecApply (jacobianX (fun y ↦ φ y • matVecApply (A y) qv) x) (matVecApply (A x) qv) =
      matDivX (fun y ↦ φ y • (A y * outerProd qv qv * (A y)ᵀ)) x -
        φ x • matVecApply (A x * outerProd qv qv) (matDivX A x) := by
  intro qv
  let h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ matVecApply (A y) qv
  have hh : DifferentiableAt ℝ h x := differentiableAt_matVecApply hA (differentiableAt_const qv)
  have houter_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ outerProd (h y) (h y) i j) x :=
    fun i j ↦ ((differentiableAt_piLp 2).mp hh i).mul ((differentiableAt_piLp 2).mp hh j)
  have houter_eq : (fun y ↦ φ y • (A y * outerProd qv qv * (A y)ᵀ)) =
      fun y ↦ φ y • outerProd (h y) (h y) := by ext y i j; rw [mul_outerProd_mul_transpose]
  have hdiv_term : divX h x • h x = matVecApply (A x * outerProd qv qv) (matDivX A x) := by
    rw [divX_matVecApply_const qv hA, matVecApply_mul, matVecApply_outerProd, matVecApply_smul]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  calc
    matVecApply (jacobianX (fun y ↦ φ y • h y) x) (h x)
        = matVecApply (outerProd (h x) (h x)) (gradX φ x) +
            φ x • matVecApply (jacobianX h x) (h x) := prop1_Q_expansion hφ hh
    _ = matVecApply (outerProd (h x) (h x))ᵀ (gradX φ x) +
          φ x • (matDivX (fun y ↦ outerProd (h y) (h y)) x - divX h x • h x) := by
      rw [outerProd_transpose, matDivX_outerProd_self hh, add_sub_cancel_right]
    _ = (matVecApply (outerProd (h x) (h x))ᵀ (gradX φ x) +
          φ x • matDivX (fun y ↦ outerProd (h y) (h y)) x) - φ x • (divX h x • h x) := by
      rw [smul_sub, add_sub_assoc]
    _ = matDivX (fun y ↦ φ y • outerProd (h y) (h y)) x - φ x • (divX h x • h x) := by
      rw [← matDivX_smul hφ houter_diff]
    _ = matDivX (fun y ↦ φ y • (A y * outerProd qv qv * (A y)ᵀ)) x -
          φ x • matVecApply (A x * outerProd qv qv) (matDivX A x) := by rw [houter_eq, hdiv_term]

/-! ### Isotropic Compression Matrices and Specific Distance -/

/-- Isotropy predicate on an `n × n` real matrix: `J` is a positive scalar multiple of a
rotation matrix in `SO(n)`. -/
def IsIsotropicMatrix (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (lam : ℝ) (R : Matrix.specialOrthogonalGroup (Fin n) ℝ),
    0 < lam ∧ J = lam • (R : Matrix (Fin n) (Fin n) ℝ)

theorem isIsotropicMatrix_def (J : Matrix (Fin n) (Fin n) ℝ) :
    IsIsotropicMatrix J = ∃ (lam : ℝ) (R : Matrix.specialOrthogonalGroup (Fin n) ℝ),
      0 < lam ∧ J = lam • (R : Matrix (Fin n) (Fin n) ℝ) := by rfl
@[simp] theorem isIsotropicMatrix_iff {J : Matrix (Fin n) (Fin n) ℝ} :
    IsIsotropicMatrix J ↔ ∃ (lam : ℝ) (R : Matrix.specialOrthogonalGroup (Fin n) ℝ),
      0 < lam ∧ J = lam • (R : Matrix (Fin n) (Fin n) ℝ) := Iff.rfl

theorem isotropic_det (lam : ℝ) (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    (lam • (R : Matrix (Fin n) (Fin n) ℝ)).det = lam ^ n := by
  rw [Matrix.det_smul, Fintype.card_fin, (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).2, mul_one]

theorem isotropic_det_pos {lam : ℝ} (hlam : 0 < lam)
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    0 < (lam • (R : Matrix (Fin n) (Fin n) ℝ)).det := by rw [isotropic_det]; exact pow_pos hlam n

theorem IsIsotropicMatrix.det_pos {J : Matrix (Fin n) (Fin n) ℝ} (hJ : IsIsotropicMatrix J) :
    0 < J.det := by rcases hJ with ⟨lam, R, hlam, rfl⟩; exact isotropic_det_pos hlam R

theorem isotropic_isUnit {lam : ℝ} (hlam : 0 < lam) (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    IsUnit (lam • (R : Matrix (Fin n) (Fin n) ℝ)) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ (isotropic_det_pos hlam R).ne')

theorem IsIsotropicMatrix.isUnit {J : Matrix (Fin n) (Fin n) ℝ} (hJ : IsIsotropicMatrix J) :
    IsUnit J := by rcases hJ with ⟨lam, R, hlam, rfl⟩; exact isotropic_isUnit hlam R

theorem isotropic_transpose_mul_self (lam : ℝ) (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    (lam • (R : Matrix (Fin n) (Fin n) ℝ))ᵀ * (lam • (R : Matrix (Fin n) (Fin n) ℝ)) =
      (lam ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hR := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq, hR]

theorem isotropic_inv_eq_smul_transpose {lam : ℝ} (hlam : 0 < lam)
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    (lam • (R : Matrix (Fin n) (Fin n) ℝ))⁻¹ = lam⁻¹ • (R : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  have hR := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, hR]

theorem isotropic_inv_eq_sq_inv_smul_transpose {J : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    {R : Matrix.specialOrthogonalGroup (Fin n) ℝ} (hlam : 0 < lam)
    (hJ : J = lam • (R : Matrix (Fin n) (Fin n) ℝ)) : J⁻¹ = (lam ^ 2)⁻¹ • Jᵀ := by
  subst hJ; rw [isotropic_inv_eq_smul_transpose hlam R, Matrix.transpose_smul, smul_smul]
  congr 1; field_simp [hlam.ne']

theorem isotropic_det_eq_specificDist_zpow {J : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    {R : Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hJ : J = lam • (R : Matrix (Fin n) (Fin n) ℝ)) : J.det = (lam⁻¹) ^ (-(n : ℤ)) := by
  subst hJ; rw [isotropic_det, zpow_neg, zpow_natCast, inv_pow, inv_inv]

theorem isotropic_det_eq_specificDist_pow_inv {J : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    {R : Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hJ : J = lam • (R : Matrix (Fin n) (Fin n) ℝ)) : J.det = ((lam⁻¹) ^ n)⁻¹ := by
  subst hJ; rw [isotropic_det, inv_pow, inv_inv]

theorem isotropic_inv_mul_inv_transpose {J : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    {R : Matrix.specialOrthogonalGroup (Fin n) ℝ} (hlam : 0 < lam)
    (hJ : J = lam • (R : Matrix (Fin n) (Fin n) ℝ)) :
    J⁻¹ * (J⁻¹)ᵀ = ((lam⁻¹) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  subst hJ
  have hR := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1
  rw [isotropic_inv_eq_smul_transpose hlam R, Matrix.transpose_smul, Matrix.transpose_transpose,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq, hR]

theorem norm_matVecApply_isotropic_inv {J : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    {R : Matrix.specialOrthogonalGroup (Fin n) ℝ} (hlam : 0 < lam)
    (hJ : J = lam • (R : Matrix (Fin n) (Fin n) ℝ)) (v : EuclideanSpace ℝ (Fin n)) :
    ‖matVecApply J⁻¹ v‖ = lam⁻¹ * ‖v‖ := by
  have hgram : (J⁻¹)ᵀ * J⁻¹ = ((lam⁻¹) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    subst hJ
    have hR := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1
    rw [isotropic_inv_eq_smul_transpose hlam R, Matrix.transpose_smul, Matrix.transpose_transpose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq, hR]
  have hsq : ‖matVecApply J⁻¹ v‖ ^ 2 = (lam⁻¹ * ‖v‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_matVecApply, ← matVecApply_mul, hgram,
      matVecApply_smul_left, matVecApply_one, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hlam.le) (norm_nonneg v))).mp hsq

/-! ### Transport Equation for the Jacobian Determinant -/

private theorem det_sum_perm_replace_col (C : Matrix (Fin n) (Fin n) ℝ) (j k : Fin n) :
    ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (C (σ k) j * ∏ i ∈ Finset.univ.erase k, C (σ i) i) =
      if k = j then C.det else 0 := by
  have hD : ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (C (σ k) j * ∏ i ∈ Finset.univ.erase k, C (σ i) i) =
      (C.updateCol k (fun r ↦ C r j)).det := by
    rw [Matrix.det_apply']; refine Finset.sum_congr rfl fun σ _ ↦ ?_; congr 1
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i ↦ C.updateCol k (fun r ↦ C r j) (σ i) i) (Finset.mem_univ k)]
    congr 1
    · exact (Matrix.updateCol_self (M := C) (i := σ k) (j := k) (c := fun r ↦ C r j)).symm
    · exact Finset.prod_congr rfl fun i hi ↦ (Matrix.updateCol_ne (M := C) (i := σ i) (j := k)
        (c := fun r ↦ C r j) (Finset.ne_of_mem_erase hi)).symm
  rw [hD]; split_ifs with hkj
  · subst hkj; congr 1; ext r c
    by_cases hck : c = k
    · subst hck; exact Matrix.updateCol_self
    · exact Matrix.updateCol_ne hck
  · exact Matrix.det_zero_of_column_eq hkj fun r ↦ by
      rw [Matrix.updateCol_self, Matrix.updateCol_ne (Ne.symm hkj)]

private theorem differentiableAt_det_space {B : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hB : ∀ i k, DifferentiableAt ℝ (fun y ↦ B y i k) x) :
    DifferentiableAt ℝ (fun y ↦ (B y).det) x := by
  have hprod : ∀ σ : Equiv.Perm (Fin n), DifferentiableAt ℝ (fun y ↦ ∏ i : Fin n, B y (σ i) i) x :=
    fun σ ↦ (HasFDerivAt.finsetProd (u := Finset.univ)
      fun i _ ↦ (hB (σ i) i).hasFDerivAt).differentiableAt
  rw [show (fun y ↦ (B y).det) = fun y ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, B y (σ i) i from
      funext fun y ↦ Matrix.det_apply' _]
  exact DifferentiableAt.fun_sum fun σ _ ↦ (hprod σ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)

private theorem partialDerivX_det (j : Fin n)
    {B : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hB : ∀ i k, DifferentiableAt ℝ (fun y ↦ B y i k) x) :
    partialDerivX j (fun y ↦ (B y).det) x =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ k : Fin n, (∏ i ∈ Finset.univ.erase k, B x (σ i) i) *
          partialDerivX j (fun y ↦ B y (σ k) k) x := by
  have hprod : ∀ σ : Equiv.Perm (Fin n), DifferentiableAt ℝ (fun y ↦ ∏ i : Fin n, B y (σ i) i) x :=
    fun σ ↦ (HasFDerivAt.finsetProd (u := Finset.univ)
      fun i _ ↦ (hB (σ i) i).hasFDerivAt).differentiableAt
  rw [show (fun y ↦ (B y).det) = fun y ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, B y (σ i) i from
      funext fun y ↦ Matrix.det_apply' _,
    partialDerivX_sum j Finset.univ (fun σ _ ↦ (hprod σ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [partialDerivX_const_mul j _ (hprod σ),
    partialDerivX_finsetProd j Finset.univ (fun i _ ↦ hB (σ i) i)]

private theorem deriv_det_time {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hA : ∀ i k, DifferentiableAt ℝ (fun s ↦ A s i k) t) :
    deriv (fun s ↦ (A s).det) t =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ k : Fin n, (∏ i ∈ Finset.univ.erase k, A t (σ i) i) * deriv (fun s ↦ A s (σ k) k) t := by
  have hprod : ∀ σ : Equiv.Perm (Fin n), DifferentiableAt ℝ (fun s ↦ ∏ i : Fin n, A s (σ i) i) t :=
    fun σ ↦ DifferentiableAt.fun_finsetProd (u := Finset.univ) fun i _ ↦ hA (σ i) i
  rw [show (fun s ↦ (A s).det) = ∑ σ : Equiv.Perm (Fin n),
      fun s ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A s (σ i) i from
      funext fun s ↦ by rw [Finset.sum_apply, Matrix.det_apply'],
    deriv_sum (fun σ _ ↦ (hprod σ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [deriv_const_mul _ (hprod σ), deriv_fun_finsetProd (fun i _ ↦ hA (σ i) i)]
  simp only [smul_eq_mul]

/-- Transport identity for the determinant of a Jacobian matrix: if `M(·, t)` is $C^2$ in space,
`u(·, t)` is differentiable at `x`, and `J(x, t) = ∂_x M(x, t)` satisfies the matrix transport
equation `∂_t J = -∂_x (J u)`, then `det J` satisfies the scalar continuity equation
`∂_t (det J) = -div_x ((det J) u)`. -/
theorem lemma1_det_jacobian_transport
    {M u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (hM_x : ContDiff ℝ 2 (fun y ↦ M y t))
    (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hJ_t : ∀ i k, DifferentiableAt ℝ (fun s ↦ jacobianX (fun z ↦ M z s) x i k) t)
    (hdyn : ∀ i k, deriv (fun s ↦ jacobianX (fun z ↦ M z s) x i k) t =
      -partialDerivX k (fun y ↦ (matVecApply (jacobianX (fun z ↦ M z t) y) (u y t)).ofLp i) x) :
    deriv (fun s ↦ (jacobianX (fun z ↦ M z s) x).det) t =
      -divX (fun y ↦ (jacobianX (fun z ↦ M z t) y).det • u y t) x := by
  have hMi_c2 : ∀ i : Fin n, ContDiff ℝ 2 (fun y ↦ (M y t).ofLp i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hM_x
  have hJ_x : ∀ i k : Fin n, DifferentiableAt ℝ (fun y ↦ jacobianX (fun z ↦ M z t) y i k) x :=
    fun i k ↦ differentiable_partialDerivX k (hMi_c2 i) x
  have hJ_symm : ∀ i j k : Fin n, partialDerivX k (fun y ↦ jacobianX (fun z ↦ M z t) y i j) x =
      partialDerivX j (fun y ↦ jacobianX (fun z ↦ M z t) y i k) x :=
    fun i j k ↦ partialDerivX_comm k j (hMi_c2 i) x
  have hdyn_exp : ∀ i k : Fin n, deriv (fun s ↦ jacobianX (fun z ↦ M z s) x i k) t =
      -∑ j : Fin n, (partialDerivX j (fun y ↦ jacobianX (fun z ↦ M z t) y i k) x * (u x t).ofLp j +
        jacobianX (fun z ↦ M z t) x i j * partialDerivX k (fun y ↦ (u y t).ofLp j) x) := by
    intro i k; rw [hdyn i k]; congr 1
    have hsum_fn : (fun y ↦ (matVecApply (jacobianX (fun z ↦ M z t) y) (u y t)).ofLp i) =
        fun y ↦ ∑ j : Fin n, jacobianX (fun z ↦ M z t) y i j * (u y t).ofLp j := rfl
    have hterm_diff : ∀ j ∈ (Finset.univ : Finset (Fin n)), DifferentiableAt ℝ
        (fun y ↦ jacobianX (fun z ↦ M z t) y i j * (u y t).ofLp j) x :=
      fun j _ ↦ (hJ_x i j).mul ((differentiableAt_piLp 2).mp hu_x j)
    rw [hsum_fn, partialDerivX_sum k Finset.univ hterm_diff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [partialDerivX_mul k (hJ_x i j) ((differentiableAt_piLp 2).mp hu_x j), hJ_symm i j k]
  rw [deriv_det_time hJ_t]; simp_rw [hdyn_exp]
  have hpart_split :
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ k : Fin n, (∏ i ∈ Finset.univ.erase k, jacobianX (fun z ↦ M z t) x (σ i) i) *
          (-∑ j : Fin n, (partialDerivX j (fun y ↦ jacobianX (fun z ↦ M z t) y (σ k) k) x *
              (u x t).ofLp j +
            jacobianX (fun z ↦ M z t) x (σ k) j * partialDerivX k (fun y ↦ (u y t).ofLp j) x))) =
      -(∑ j : Fin n,
          partialDerivX j (fun y ↦ (jacobianX (fun z ↦ M z t) y).det) x * (u x t).ofLp j) -
        ∑ j : Fin n, ∑ k : Fin n, partialDerivX k (fun y ↦ (u y t).ofLp j) x *
          ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (jacobianX (fun z ↦ M z t) x (σ k) j *
              ∏ i ∈ Finset.univ.erase k, jacobianX (fun z ↦ M z t) x (σ i) i) := by
    simp_rw [partialDerivX_det _ hJ_x]
    simp only [mul_neg, Finset.mul_sum, Finset.sum_mul, mul_add, Finset.sum_neg_distrib,
      Finset.sum_add_distrib, sub_eq_add_neg, neg_add]
    congr 1
    · congr 1
      refine Eq.trans (Finset.sum_congr rfl fun σ _ ↦ ?_) Finset.sum_comm
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    · congr 1
      refine Eq.trans (Finset.sum_congr rfl fun σ _ ↦ ?_)
        (Eq.trans Finset.sum_comm (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm))
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hpart_split]
  simp_rw [det_sum_perm_replace_col (jacobianX (fun z ↦ M z t) x)]
  have hpart2 : (∑ j : Fin n, ∑ k : Fin n, partialDerivX k (fun y ↦ (u y t).ofLp j) x *
      if k = j then (jacobianX (fun z ↦ M z t) x).det else 0) =
      (jacobianX (fun z ↦ M z t) x).det * divX (fun y ↦ u y t) x := by
    rw [divX_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro k _ hkj; simp [hkj]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  rw [hpart2, divX_smul (differentiableAt_det_space hJ_x) hu_x]; ring

/-! ### Vanishing Divergence of the Density-Weighted Inverse Jacobian under Isotropy -/

section IsotropicDivergence
variable {M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {lam : EuclideanSpace ℝ (Fin n) → ℝ}
  {R : EuclideanSpace ℝ (Fin n) → Matrix.specialOrthogonalGroup (Fin n) ℝ}

/-- Orthogonality and equal-length relations for the spatial partial derivatives of an isotropic
mapping: `⟨∂_{x_j} M, ∂_{x_k} M⟩ = δ_{jk} λ^2`. -/
theorem isotropic_partialDerivX_inner {y : EuclideanSpace ℝ (Fin n)} (hM : DifferentiableAt ℝ M y)
    (hiso : jacobianX M y = lam y • (R y : Matrix (Fin n) (Fin n) ℝ)) (j k : Fin n) :
    inner ℝ (partialDerivX j M y) (partialDerivX k M y) = if j = k then lam y ^ 2 else 0 := by
  have hgram : ((jacobianX M y)ᵀ * jacobianX M y) j k = if j = k then lam y ^ 2 else 0 := by
    rw [hiso, isotropic_transpose_mul_self, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp
  rw [← hgram, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDerivX_euclid_apply j hM i, partialDerivX_euclid_apply k hM i, mul_comm,
    jacobianX_apply, jacobianX_apply]

/-- Differentiability of the positive isotropic scale factor `λ` of a $C^2$ mapping when `0 < n`. -/
theorem differentiable_lam_of_isotropic_jacobian (hn : 0 < n) (hM : ContDiff ℝ 2 M)
    (hlam_pos : ∀ y, 0 < lam y)
    (hiso : ∀ y, jacobianX M y = lam y • (R y : Matrix (Fin n) (Fin n) ℝ)) :
    Differentiable ℝ lam := by
  let j₀ : Fin n := ⟨0, hn⟩
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ inner ℝ (partialDerivX j₀ M y) (partialDerivX j₀ M y)
  have hM_diff : Differentiable ℝ M := hM.differentiable (by norm_num)
  have hg_eq : ∀ y, g y = lam y ^ 2 := fun y ↦ by
    simpa [g] using isotropic_partialDerivX_inner (hM_diff y) (hiso y) j₀ j₀
  have hlam_eq : lam = fun y ↦ √(g y) := funext fun y ↦ by
    rw [hg_eq y, Real.sqrt_sq (hlam_pos y).le]
  have hg_diff : Differentiable ℝ g :=
    (differentiable_partialDerivX j₀ hM).inner ℝ (differentiable_partialDerivX j₀ hM)
  rw [hlam_eq]
  exact fun y ↦ (hg_diff y).sqrt (by rw [hg_eq y]; exact pow_ne_zero 2 (hlam_pos y).ne')

/-- Diagonal second-derivative contraction `⟨∂_{x_j} ∂_{x_k} M, ∂_{x_k} M⟩ = λ ∂_{x_j} λ` for an
isotropic $C^2$ mapping. -/
theorem isotropic_snd_partialDerivX_inner_self (hM : ContDiff ℝ 2 M) (hlam_pos : ∀ y, 0 < lam y)
    (hiso : ∀ y, jacobianX M y = lam y • (R y : Matrix (Fin n) (Fin n) ℝ))
    (x : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    inner ℝ (partialDerivX j (partialDerivX k M) x) (partialDerivX k M x) =
      lam x * partialDerivX j lam x := by
  have hlam_diff := differentiable_lam_of_isotropic_jacobian k.pos hM hlam_pos hiso
  have hM_diff : Differentiable ℝ M := hM.differentiable (by norm_num)
  have hfn : (fun y ↦ inner ℝ (partialDerivX k M y) (partialDerivX k M y)) =
      fun y ↦ lam y * lam y := funext fun y ↦ by
    simpa [sq] using isotropic_partialDerivX_inner (hM_diff y) (hiso y) k k
  have hk_diff := differentiable_partialDerivX k hM x
  have hlhs := partialDerivX_inner j hk_diff hk_diff
  rw [real_inner_comm (partialDerivX j (partialDerivX k M) x) (partialDerivX k M x), hfn,
    partialDerivX_mul j (hlam_diff x) (hlam_diff x)] at hlhs
  linarith

/-- Off-diagonal second-derivative contraction `⟨∂_{x_k}^2 M, ∂_{x_j} M⟩ = -λ ∂_{x_j} λ`
(`j ≠ k`) for an isotropic $C^2$ mapping. -/
theorem isotropic_snd_partialDerivX_inner_ne (hM : ContDiff ℝ 2 M) (hlam_pos : ∀ y, 0 < lam y)
    (hiso : ∀ y, jacobianX M y = lam y • (R y : Matrix (Fin n) (Fin n) ℝ))
    (x : EuclideanSpace ℝ (Fin n)) {j k : Fin n} (hjk : j ≠ k) :
    inner ℝ (partialDerivX k (partialDerivX k M) x) (partialDerivX j M x) =
      -(lam x * partialDerivX j lam x) := by
  have hM_diff : Differentiable ℝ M := hM.differentiable (by norm_num)
  have hfn : (fun y ↦ inner ℝ (partialDerivX j M y) (partialDerivX k M y)) = fun _ ↦ 0 :=
    funext fun y ↦ by simpa [hjk] using isotropic_partialDerivX_inner (hM_diff y) (hiso y) j k
  have hlhs := partialDerivX_inner k (differentiable_partialDerivX j hM x)
    (differentiable_partialDerivX k hM x)
  rw [hfn, partialDerivX_const, partialDerivX_comm k j hM x,
    isotropic_snd_partialDerivX_inner_self hM hlam_pos hiso x j k,
    real_inner_comm (partialDerivX k (partialDerivX k M) x) (partialDerivX j M x)] at hlhs
  linarith

/-- Contraction identity `[(∇ · ((∂_x M)ᵀ)) (∂_x M)]_j = (2 - n) λ ∂_{x_j} λ` for an isotropic
$C^2$ mapping. -/
theorem isotropic_div_transpose_jacobianX (hM : ContDiff ℝ 2 M) (hlam_pos : ∀ y, 0 < lam y)
    (hiso : ∀ y, jacobianX M y = lam y • (R y : Matrix (Fin n) (Fin n) ℝ))
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (matVecApply (jacobianX M x)ᵀ (matDivX (fun y ↦ (jacobianX M y)ᵀ) x)).ofLp j =
      (2 - (n : ℝ)) * lam x * partialDerivX j lam x := by
  have hM_diff : Differentiable ℝ M := hM.differentiable (by norm_num)
  have hdiv_eq :
      (matVecApply (jacobianX M x)ᵀ (matDivX (fun y ↦ (jacobianX M y)ᵀ) x)).ofLp j =
        ∑ k : Fin n, inner ℝ (partialDerivX k (partialDerivX k M) x) (partialDerivX j M x) := by
    simp only [matVecApply_apply, Matrix.transpose_apply, matDivX_apply, jacobianX_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 : (partialDerivX k (partialDerivX k M) x).ofLp i =
        partialDerivX k (partialDerivX k fun y ↦ (M y).ofLp i) x := by
      rw [partialDerivX_euclid_apply k (differentiable_partialDerivX k hM x) i]
      congr 1; exact funext fun y ↦ partialDerivX_euclid_apply k (hM_diff y) i
    rw [partialDerivX_euclid_apply j (hM_diff x) i, h2]
  rw [hdiv_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    isotropic_snd_partialDerivX_inner_self hM hlam_pos hiso x j j]
  have herase : (∑ k ∈ Finset.univ.erase j,
      inner ℝ (partialDerivX k (partialDerivX k M) x) (partialDerivX j M x)) =
      ∑ _k ∈ Finset.univ.erase j, -(lam x * partialDerivX j lam x) :=
    Finset.sum_congr rfl fun k hk ↦
      isotropic_snd_partialDerivX_inner_ne hM hlam_pos hiso x (Finset.ne_of_mem_erase hk).symm
  rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin,
    nsmul_eq_mul, Nat.cast_sub (Nat.succ_le_of_lt j.pos), Nat.cast_one]
  ring

/-- Vanishing divergence of the density-weighted inverse Jacobian under isotropy: for any $C^2$
map `M` whose Jacobian is isotropic (`∂_x M = λ R` with `0 < λ` and `R ∈ SO(n)`), setting
`ρ = det(∂_x M)` and `A = (∂_x M)⁻¹`, both `∇ · (ρ A) = 0` and `(∇ · (ρ A)) Aᵀ = 0` hold. -/
theorem lemma2_isotropic_divergence_zero (hM : ContDiff ℝ 2 M) (hlam_pos : ∀ y, 0 < lam y)
    (hiso : ∀ y, jacobianX M y = lam y • (R y : Matrix (Fin n) (Fin n) ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (jacobianX M y).det
    let A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun y ↦ (jacobianX M y)⁻¹
    matDivX (fun y ↦ ρ y • A y) x = 0 ∧
      matVecApply (A x) (matDivX (fun y ↦ ρ y • A y) x) = 0 := by
  intro ρ A
  suffices hdiv : matDivX (fun y ↦ ρ y • A y) x = 0 from
    ⟨hdiv, by rw [hdiv, matVecApply_zero_right]⟩
  cases n with
  | zero => ext j; exact Fin.elim0 j
  | succ m =>
    have hlam_diff := differentiable_lam_of_isotropic_jacobian (Nat.succ_pos m) hM hlam_pos hiso
    let α : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ lam y ^ ((m + 1 : ℤ) - 2)
    have hρA : (fun y ↦ ρ y • A y) = fun y ↦ α y • (jacobianX M y)ᵀ := funext fun y ↦ by
      dsimp only [ρ, A, α]
      rw [isotropic_inv_eq_sq_inv_smul_transpose (hlam_pos y) (hiso y), hiso y, isotropic_det,
        ← hiso y, smul_smul]
      congr 1
      have h1 : lam y ^ ((m : ℤ) + 1) = lam y ^ (m + 1) := zpow_natCast (lam y) (m + 1)
      rw [zpow_sub₀ (hlam_pos y).ne' (m + 1 : ℤ) 2, h1, zpow_ofNat (lam y) 2, div_eq_mul_inv]
    have hJT_diff : ∀ i k, DifferentiableAt ℝ (fun y ↦ (jacobianX M y)ᵀ i k) x := fun i k ↦
      differentiable_partialDerivX i ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hM) x
    have hMx : matVecApply (jacobianX M x)ᵀ (matDivX (fun y ↦ ρ y • A y) x) = 0 := by
      rw [hρA, matDivX_smul ((hlam_diff x).zpow (Or.inl (hlam_pos x).ne')) hJT_diff,
        Matrix.transpose_transpose, matVecApply_add, ← matVecApply_mul, matVecApply_smul]
      have hgram : (jacobianX M x)ᵀ * jacobianX M x =
          (lam x ^ 2) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
        rw [hiso x, isotropic_transpose_mul_self]
      rw [hgram, matVecApply_smul_left, matVecApply_one]; ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, gradX_apply]
      rw [isotropic_div_transpose_jacobianX hM hlam_pos hiso x j,
        partialDerivX_zpow j ((m + 1 : ℤ) - 2) (hlam_diff x) (hlam_pos x).ne']
      have hpow : lam x ^ 2 * lam x ^ (((m + 1 : ℤ) - 2) - 1) =
          lam x ^ ((m + 1 : ℤ) - 2) * lam x := by
        have hne : lam x ≠ 0 := (hlam_pos x).ne'
        rw [← zpow_ofNat (lam x) 2, ← zpow_add₀ hne,
          show (2 : ℤ) + (((m + 1 : ℤ) - 2) - 1) = ((m + 1 : ℤ) - 2) + 1 by omega,
          zpow_add₀ hne, zpow_one]
      dsimp only [α]; push_cast
      calc
        lam x ^ 2 * ((((m : ℝ) + 1 - 2) * lam x ^ (m + 1 - 2 - 1 : ℤ)) * partialDerivX j lam x) +
            lam x ^ (m + 1 - 2 : ℤ) * ((2 - ((m : ℝ) + 1)) * lam x * partialDerivX j lam x)
            = ((m : ℝ) - 1) * (lam x ^ 2 * lam x ^ (((m + 1 : ℤ) - 2) - 1)) *
                partialDerivX j lam x +
              (1 - (m : ℝ)) * (lam x ^ ((m + 1 : ℤ) - 2) * lam x) * partialDerivX j lam x := by
          ring
        _ = 0 := by rw [hpow]; ring
    have hinv_T : ((jacobianX M x)ᵀ)⁻¹ * (jacobianX M x)ᵀ = 1 :=
      Matrix.nonsing_inv_mul _ <| by
        rw [Matrix.det_transpose, hiso x]
        exact IsUnit.mk0 _ (isotropic_det_pos (hlam_pos x) (R x)).ne'
    calc
      matDivX (fun y ↦ ρ y • A y) x
          = matVecApply (((jacobianX M x)ᵀ)⁻¹ * (jacobianX M x)ᵀ)
              (matDivX (fun y ↦ ρ y • A y) x) := by rw [hinv_T, matVecApply_one]
      _ = matVecApply ((jacobianX M x)ᵀ)⁻¹
            (matVecApply (jacobianX M x)ᵀ (matDivX (fun y ↦ ρ y • A y) x)) := matVecApply_mul _ _ _
      _ = 0 := by rw [hMx, matVecApply_zero_right]

end IsotropicDivergence

end Papers.arxiv_2101_10060
