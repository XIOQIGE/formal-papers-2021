module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Nazari, Gonzalo Seco-Granados,
   Pontus Johannisson, Henk Wymeersch, "3D Orientation Estimation with Multiple 5G mmWave Base
   Stations", arXiv:2101.01639 (v1), https://arxiv.org/abs/2101.01639. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Geometry.Riemannian.PositiveDefiniteMetric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Papers.arxiv_2101_01639.SystemModel

import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Manifold Optimization on $\mathrm{SO}(3)$, LS/ML Objectives, and AoA Gradients

Formalization under standard Lean axioms of Section IV-A (`\label{sec:Methodology}`), Section IV-B
(`\label{LS_problem}`), Section IV-C (`\label{derivative_vm}`), and Appendix B
(`\label{app:gradients}`) from `arXiv:2101.01639v1`.

## Main declarations

* `frobInner`, `frobInnerCLM`: Frobenius inner product $\langle \mathbf{A}, \mathbf{B} \rangle_F =
  \mathrm{tr}(\mathbf{A}^\top \mathbf{B})$ and its bundled continuous linear functional.
* `skewPart`, `IsSO3Tangent`, `so3Proj`: skew-symmetric matrix operator, tangent space predicate
  $\mathbf{X}^\top \mathbf{U} + \mathbf{U}^\top \mathbf{X} = \mathbf{0}$, and orthogonal
  projection $\mathrm{Proj}_{\mathbf{X}}(\mathbf{U}) = \mathbf{X}\,\mathrm{skew}(\mathbf{X}^\top
  \mathbf{U})$ onto $T_{\mathbf{X}}\mathrm{SO}(3)$, with idempotence and orthogonality.
* `so3Retract`, `so3Retract_mem_specialOrthogonalGroup`, `riemannianGradStep`: polar retraction
  $\mathrm{Ret}_{\mathbf{X}}(\mathbf{U}) = (\mathbf{X} + \mathbf{U})(\mathbf{I}_3 +
  \mathbf{U}^\top \mathbf{U})^{-1/2}$ on $\mathrm{SO}(3)$ and Riemannian gradient descent step.
* `lsObjective`, `lsObjective_noiseless_eq_zero`, `lsObjective_so3_trace_identity`,
  `hasFDerivAt_lsObjective`: least-squares objective $\Vert \mathbf{U} - \mathbf{R}\mathbf{Q}
  \Vert_F^2$, noiseless zero-residual property, trace expansion on $\mathrm{SO}(3)$, and exact
  Euclidean matrix gradient $-2(\mathbf{U} - \mathbf{R}\mathbf{Q})\mathbf{Q}^\top$.
* `hasFDerivAt_dotProduct_transpose_mulVec`, `hasFDerivAt_arccos_comp`, `hasFDerivAt_arctan2`,
  `aoaElGrad`, `hasFDerivAt_aoaElUnitDir`, `aoaAzGrad`, `hasFDerivAt_aoaAzUnitDir`: matrix
  calculus chain rules and unconstrained elevation/azimuth AoA gradients.
* `mlObjective`, `mlObjectiveUnitDir`, `mlObjectiveGrad`, `hasFDerivAt_mlObjective`:
  maximum-likelihood von Mises cost function and its Euclidean matrix gradient.

## Source correspondence

* Section IV-A (eqs. (23)–(26)): `skewPart`, `IsSO3Tangent`, `so3Proj`, `isSO3Tangent_so3Proj`,
  `so3Proj_idem`, `so3Proj_eq_self_iff`, `frobInner_sub_so3Proj_eq_zero`, `so3Retract`,
  `so3Retract_zero`, `so3Retract_mem_specialOrthogonalGroup`, `riemannianGradStep`,
  `riemannianGradStep_mem_specialOrthogonalGroup`.
* Section IV-B (`LS_problem`, eqs. (30)–(31)): `lsObjective`, `lsObjective_nonneg`,
  `lsObjective_eq_zero_iff`, `lsObjective_noiseless_eq_zero`, `lsObjective_so3_trace_identity`,
  `lsObjectiveGrad`, `hasFDerivAt_lsObjective`.
* Section IV-C (`derivative_vm`, eqs. (32)–(33)): `mlObjective`, `mlObjectiveUnitDir`,
  `mlObjectiveGrad`, `hasFDerivAt_mlObjective`.
* Appendix B (`app:gradients`, eqs. (45)–(51)): `hasFDerivAt_dotProduct_transpose_mulVec`,
  `hasFDerivAt_arccos_comp`, `hasFDerivAt_arctan2`, `aoaElGrad`, `hasFDerivAt_aoaElUnitDir`,
  `aoaAzGrad`, `hasFDerivAt_aoaAzUnitDir`.

## Formalization notes

* Section IV-B, eq. (31) of `arXiv:2101.01639v1` prints
  $\partial \Vert \mathbf{U} - \mathbf{R}\mathbf{Q} \Vert_F^2 / \partial \mathbf{R} =
  -2 \Vert \mathbf{U} - \mathbf{R}\mathbf{Q} \Vert_F \mathbf{Q}^\top$, writing the scalar
  Frobenius norm $\Vert \mathbf{U} - \mathbf{R}\mathbf{Q} \Vert_F$ in place of the residual
  matrix $\mathbf{U} - \mathbf{R}\mathbf{Q}$. Theorem `hasFDerivAt_lsObjective` formalizes the
  exact matrix gradient $-2(\mathbf{U} - \mathbf{R}\mathbf{Q})\mathbf{Q}^\top$.
-/

@[expose] public section

namespace Papers.arxiv_2101_01639

open Matrix EuclideanSpace
open scoped Real InnerProductSpace

private noncomputable instance instNormedAddCommGroupMatrix {m n : Type*} [Fintype m] [Fintype n] :
    NormedAddCommGroup (Matrix m n ℝ) :=
  inferInstanceAs (NormedAddCommGroup (m → n → ℝ))

private noncomputable instance instNormedSpaceMatrix {m n : Type*} [Fintype m] [Fintype n] :
    NormedSpace ℝ (Matrix m n ℝ) :=
  inferInstanceAs (NormedSpace ℝ (m → n → ℝ))

/-! ### 1. Frobenius Inner Product and $\mathrm{SO}(3)$ Manifold Optimization -/

/-- Frobenius inner product $\langle \mathbf{A}, \mathbf{B} \rangle_F =
\mathrm{tr}(\mathbf{A}^\top \mathbf{B})$ on real $m \times n$ matrices. -/
def frobInner {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) : ℝ :=
  (Aᵀ * B).trace

/-- Definitional expansion of `frobInner`. -/
theorem frobInner_def {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A B = (Aᵀ * B).trace := rfl

/-- Entrywise double-sum formula $\langle \mathbf{A}, \mathbf{B} \rangle_F =
\sum_{i,j} A_{ij} B_{ij}$. -/
theorem frobInner_eq_sum {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A B = ∑ i : m, ∑ j : n, A i j * B i j := by
  simp only [frobInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Symmetry of the Frobenius inner product. -/
theorem frobInner_comm {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A B = frobInner B A := by
  simp only [frobInner_eq_sum, mul_comm]

/-- Nonnegativity of $\langle \mathbf{A}, \mathbf{A} \rangle_F$. -/
theorem frobInner_self_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobInner A A := by
  rw [frobInner_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Definiteness of the Frobenius inner product: $\langle \mathbf{A}, \mathbf{A} \rangle_F = 0
\iff \mathbf{A} = \mathbf{0}$. -/
theorem frobInner_self_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobInner A A = 0 ↔ A = 0 := by
  rw [frobInner_eq_sum]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ by simp [h]⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)).mp h i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ mul_self_nonneg _)).mp hi j (Finset.mem_univ j))

/-- Left additivity of `frobInner`. -/
theorem frobInner_add_left {m n : Type*} [Fintype m] [Fintype n]
    (A B C : Matrix m n ℝ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  simp only [frobInner_eq_sum, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `frobInner`. -/
theorem frobInner_add_right {m n : Type*} [Fintype m] [Fintype n]
    (A B C : Matrix m n ℝ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp only [frobInner_eq_sum, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left negation in `frobInner`. -/
theorem frobInner_neg_left {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    frobInner (-A) B = -frobInner A B := by
  simp only [frobInner_eq_sum, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Right negation in `frobInner`. -/
theorem frobInner_neg_right {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    frobInner A (-B) = -frobInner A B := by
  simp only [frobInner_eq_sum, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Left subtraction in `frobInner`. -/
theorem frobInner_sub_left {m n : Type*} [Fintype m] [Fintype n]
    (A B C : Matrix m n ℝ) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  simp only [frobInner_eq_sum, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Right subtraction in `frobInner`. -/
theorem frobInner_sub_right {m n : Type*} [Fintype m] [Fintype n]
    (A B C : Matrix m n ℝ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  simp only [frobInner_eq_sum, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Left scalar homogeneity of `frobInner`. -/
theorem frobInner_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp only [frobInner_eq_sum, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Right scalar homogeneity of `frobInner`. -/
theorem frobInner_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm]

/-- Left finite-sum linearity of `frobInner`. -/
theorem frobInner_sum_left {ι m n : Type*} [Fintype m] [Fintype n]
    (s : Finset ι) (A : ι → Matrix m n ℝ) (B : Matrix m n ℝ) :
    frobInner (∑ k ∈ s, A k) B = ∑ k ∈ s, frobInner (A k) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobInner_eq_sum]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, frobInner_add_left, ih, Finset.sum_insert ha]

/-- Left multiplication adjoint property $\langle \mathbf{X}\mathbf{A}, \mathbf{B} \rangle_F =
\langle \mathbf{A}, \mathbf{X}^\top \mathbf{B} \rangle_F$. -/
theorem frobInner_mul_left {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (X : Matrix l m ℝ) (A : Matrix m n ℝ) (B : Matrix l n ℝ) :
    frobInner (X * A) B = frobInner A (Xᵀ * B) := by
  simp only [frobInner_def, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Right multiplication adjoint property $\langle \mathbf{A}\mathbf{Y}, \mathbf{B} \rangle_F =
\langle \mathbf{A}, \mathbf{B}\mathbf{Y}^\top \rangle_F$. -/
theorem frobInner_mul_right {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (Y : Matrix n p ℝ) (B : Matrix m p ℝ) :
    frobInner (A * Y) B = frobInner A (B * Yᵀ) := by
  simp only [frobInner_def, Matrix.transpose_mul]
  rw [Matrix.trace_mul_comm (Yᵀ * Aᵀ) B, ← Matrix.mul_assoc, Matrix.trace_mul_comm (B * Yᵀ) Aᵀ]

/-- The continuous linear functional $\mathbf{H} \mapsto \langle \mathbf{A}, \mathbf{H}
\rangle_F$ induced by a matrix $\mathbf{A}$. -/
noncomputable def frobInnerCLM {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : Matrix m n ℝ →L[ℝ] ℝ where
  toFun H := frobInner A H
  map_add' H₁ H₂ := frobInner_add_right A H₁ H₂
  map_smul' c H := by simp [frobInner_smul_right]
  cont := by
    simp only [frobInner_eq_sum]
    fun_prop

@[simp]
theorem frobInnerCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (A H : Matrix m n ℝ) :
    frobInnerCLM A H = frobInner A H := rfl

private lemma hasFDerivAt_frobInner {E m n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype m] [Fintype n]
    {f g : E → Matrix m n ℝ} {f' g' : E →L[ℝ] Matrix m n ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ frobInner (f y) (g y))
      (frobInnerCLM (g x) ∘L f' + frobInnerCLM (f x) ∘L g') x := by
  let entryCLM (i : m) (j : n) : Matrix m n ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_apply_apply i j }
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun (i : m) (_ : i ∈ Finset.univ) ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun (j : n) (_ : j ∈ Finset.univ) ↦ by
      have hfi := (entryCLM i j).hasFDerivAt.comp x hf
      have hgi := (entryCLM i j).hasFDerivAt.comp x hg
      exact hfi.mul hgi
  have hfun : (fun y ↦ frobInner (f y) (g y)) =
      (fun y ↦ ∑ i : m, ∑ j : n, f y i j * g y i j) :=
    funext fun y ↦ frobInner_eq_sum (f y) (g y)
  have hL : frobInnerCLM (g x) ∘L f' + frobInnerCLM (f x) ∘L g' =
      ∑ i : m, ∑ j : n,
        (f x i j • ((entryCLM i j).comp g') + g x i j • ((entryCLM i j).comp f')) := by
    ext h
    simp only [add_apply, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
      frobInnerCLM_apply, frobInner_eq_sum, smul_eq_mul, Finset.sum_add_distrib]
    change ∑ i : m, ∑ j : n, g x i j * f' h i j + ∑ i : m, ∑ j : n, f x i j * g' h i j =
      ∑ i : m, ∑ j : n, f x i j * g' h i j + ∑ i : m, ∑ j : n, g x i j * f' h i j
    exact add_comm _ _
  rw [hfun, hL]
  exact hsum

/-- Skew-symmetric part $\mathrm{skew}(\mathbf{Z}) = \frac{1}{2}(\mathbf{Z} - \mathbf{Z}^\top)$
from Section IV-A. -/
noncomputable def skewPart {n : Type*} (Z : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (Z - Zᵀ)

/-- Definitional expansion of `skewPart`. -/
theorem skewPart_def {n : Type*} (Z : Matrix n n ℝ) :
    skewPart Z = (1 / 2 : ℝ) • (Z - Zᵀ) := rfl

/-- The transpose of `skewPart Z` is `-skewPart Z`. -/
@[simp]
theorem transpose_skewPart {n : Type*} (Z : Matrix n n ℝ) :
    (skewPart Z)ᵀ = -skewPart Z := by
  ext i j
  simp only [skewPart_def, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.neg_apply, smul_eq_mul]
  ring

/-- Idempotence of `skewPart`. -/
@[simp]
theorem skewPart_idem {n : Type*} (Z : Matrix n n ℝ) :
    skewPart (skewPart Z) = skewPart Z := by
  ext i j
  simp only [skewPart_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    smul_eq_mul]
  ring

private lemma frobInner_symm_skew_eq_zero {n : Type*} [Fintype n]
    {S Ω : Matrix n n ℝ} (hS : Sᵀ = S) (hΩ : Ωᵀ = -Ω) :
    frobInner S Ω = 0 := by
  have h1 : frobInner S Ω = (S * Ω).trace := by
    rw [frobInner_def, hS]
  have h2 : (S * Ω).trace = -(S * Ω).trace := by
    calc (S * Ω).trace = ((S * Ω)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Ωᵀ * Sᵀ).trace := by rw [Matrix.transpose_mul]
      _ = ((-Ω) * S).trace := by rw [hΩ, hS]
      _ = -(Ω * S).trace := by rw [Matrix.neg_mul, Matrix.trace_neg]
      _ = -(S * Ω).trace := by rw [Matrix.trace_mul_comm]
  linarith

/-- Tangent space membership $\mathbf{U} \in T_{\mathbf{X}}\mathrm{SO}(3)$, defined by
$\mathbf{X}^\top \mathbf{U} + \mathbf{U}^\top \mathbf{X} = \mathbf{0}$. -/
def IsSO3Tangent (X U : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Xᵀ * U + Uᵀ * X = 0

/-- Orthogonal projection $\mathrm{Proj}_{\mathbf{X}}(\mathbf{U}) =
\mathbf{X}\,\mathrm{skew}(\mathbf{X}^\top \mathbf{U})$ onto $T_{\mathbf{X}}\mathrm{SO}(3)$
from Section IV-A, eq. (25). -/
noncomputable def so3Proj (X U : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  X * skewPart (Xᵀ * U)

/-- Definitional expansion of `so3Proj`. -/
theorem so3Proj_def (X U : Matrix (Fin 3) (Fin 3) ℝ) :
    so3Proj X U = X * skewPart (Xᵀ * U) := rfl

/-- The image of `so3Proj X` lies in $T_{\mathbf{X}}\mathrm{SO}(3)$ whenever $\mathbf{X} \in
\mathrm{SO}(3)$. -/
theorem isSO3Tangent_so3Proj {X : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : X ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (U : Matrix (Fin 3) (Fin 3) ℝ) :
    IsSO3Tangent X (so3Proj X U) := by
  have horth : Xᵀ * X = 1 := transpose_mul_self_of_mem_so3 hX
  unfold IsSO3Tangent
  rw [so3Proj_def, Matrix.transpose_mul, transpose_skewPart,
    ← Matrix.mul_assoc Xᵀ X, horth, Matrix.one_mul,
    Matrix.mul_assoc (-skewPart (Xᵀ * U)), horth, Matrix.mul_one, add_neg_cancel]

/-- Projection onto $T_{\mathbf{X}}\mathrm{SO}(3)$ is idempotent for $\mathbf{X} \in
\mathrm{SO}(3)$. -/
theorem so3Proj_idem {X : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : X ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (U : Matrix (Fin 3) (Fin 3) ℝ) :
    so3Proj X (so3Proj X U) = so3Proj X U := by
  have horth : Xᵀ * X = 1 := transpose_mul_self_of_mem_so3 hX
  simp only [so3Proj_def, ← Matrix.mul_assoc Xᵀ X, horth, Matrix.one_mul, skewPart_idem]

/-- A matrix $\mathbf{U}$ satisfies $\mathrm{Proj}_{\mathbf{X}}(\mathbf{U}) = \mathbf{U}$ if
and only if $\mathbf{U} \in T_{\mathbf{X}}\mathrm{SO}(3)$ (for $\mathbf{X} \in \mathrm{SO}(3)$). -/
theorem so3Proj_eq_self_iff {X : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : X ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {U : Matrix (Fin 3) (Fin 3) ℝ} :
    so3Proj X U = U ↔ IsSO3Tangent X U := by
  refine ⟨fun h ↦ h ▸ isSO3Tangent_so3Proj hX U, fun hU ↦ ?_⟩
  have hskew : skewPart (Xᵀ * U) = Xᵀ * U := by
    have hT : (Xᵀ * U)ᵀ = -(Xᵀ * U) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      exact eq_neg_of_add_eq_zero_right hU
    rw [skewPart_def, hT, sub_neg_eq_add, ← two_smul ℝ (Xᵀ * U), smul_smul]
    norm_num
  rw [so3Proj_def, hskew, ← Matrix.mul_assoc, mul_transpose_self_of_mem_so3 hX, Matrix.one_mul]

/-- The residual $\mathbf{U} - \mathrm{Proj}_{\mathbf{X}}(\mathbf{U})$ is Frobenius-orthogonal
to every tangent vector $\mathbf{V} \in T_{\mathbf{X}}\mathrm{SO}(3)$. -/
theorem frobInner_sub_so3Proj_eq_zero {X : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : X ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (U : Matrix (Fin 3) (Fin 3) ℝ) {V : Matrix (Fin 3) (Fin 3) ℝ}
    (hV : IsSO3Tangent X V) :
    frobInner (U - so3Proj X U) V = 0 := by
  have hXXt : X * Xᵀ = 1 := mul_transpose_self_of_mem_so3 hX
  set W := Xᵀ * U
  set Ω := Xᵀ * V
  have hU_eq : U - so3Proj X U = X * (W - skewPart W) := by
    rw [so3Proj_def, Matrix.mul_sub, ← Matrix.mul_assoc, hXXt, Matrix.one_mul]
  rw [hU_eq, frobInner_mul_left]
  have hS : (W - skewPart W)ᵀ = W - skewPart W := by
    ext i j
    simp only [skewPart_def, Matrix.sub_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hΩ : Ωᵀ = -Ω := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact eq_neg_of_add_eq_zero_right hV
  exact frobInner_symm_skew_eq_zero hS hΩ

/-- Symmetric positive definite matrix $\mathbf{I}_3 + \mathbf{U}^\top \mathbf{U}$ appearing
in the polar retraction on $\mathrm{SO}(3)$. -/
def polarMetric (U : Matrix (Fin 3) (Fin 3) ℝ) : Matrix.PosDefMatrix (Fin 3) :=
  ⟨1 + Uᵀ * U, Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_transpose_mul_self U)⟩

/-- Polar retraction $\mathrm{Ret}_{\mathbf{X}}(\mathbf{U}) =
(\mathbf{X} + \mathbf{U})(\mathbf{I}_3 + \mathbf{U}^\top \mathbf{U})^{-1/2}$ onto $\mathrm{SO}(3)$
from Section IV-A, eq. (26). -/
noncomputable def so3Retract (X U : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (X + U) * ((polarMetric U).invSqrt : Matrix (Fin 3) (Fin 3) ℝ)

/-- Definitional expansion of `so3Retract`. -/
theorem so3Retract_def (X U : Matrix (Fin 3) (Fin 3) ℝ) :
    so3Retract X U = (X + U) * ((polarMetric U).invSqrt : Matrix (Fin 3) (Fin 3) ℝ) := rfl

/-- Retracting the zero tangent vector fixes $\mathbf{X}$:
$\mathrm{Ret}_{\mathbf{X}}(\mathbf{0}) = \mathbf{X}$. -/
theorem so3Retract_zero (X : Matrix (Fin 3) (Fin 3) ℝ) :
    so3Retract X 0 = X := by
  set Q := polarMetric 0
  set S := (Q.invSqrt : Matrix (Fin 3) (Fin 3) ℝ)
  have hQ : (Q : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    simp [Q, polarMetric]
  have hSQS : S * (Q : Matrix (Fin 3) (Fin 3) ℝ) * S = 1 := by
    calc S * (Q : Matrix (Fin 3) (Fin 3) ℝ) * S
        = S * ((Q.sqrt : Matrix (Fin 3) (Fin 3) ℝ) * (Q.sqrt : Matrix (Fin 3) (Fin 3) ℝ)) * S := by
          rw [Q.sqrt_mul_sqrt]
      _ = (S * (Q.sqrt : Matrix (Fin 3) (Fin 3) ℝ)) *
            ((Q.sqrt : Matrix (Fin 3) (Fin 3) ℝ) * S) := by
          simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [Q.invSqrt_mul_sqrt, Q.sqrt_mul_invSqrt]
      _ = 1 := Matrix.one_mul 1
  have hSS : S * S = 1 := by
    simpa [hQ] using hSQS
  have hprod : (1 + S) * (1 - S) = 0 := by
    calc (1 + S) * (1 - S) = 1 - S + S - S * S := by noncomm_ring
      _ = 0 := by rw [hSS]; abel
  have hunit : IsUnit (1 + S) :=
    (Matrix.PosDef.one.add_posSemidef Q.invSqrt.prop.posSemidef).isUnit
  have hS1 : S = 1 := by
    have hsub : 1 - S = 0 := hunit.mul_right_inj.mp (by rw [hprod, Matrix.mul_zero])
    exact (sub_eq_zero.mp hsub).symm
  rw [so3Retract_def, add_zero]
  change (X * S) = X
  rw [hS1, Matrix.mul_one]

private lemma det_one_add_skew_three_pos {Ω : Matrix (Fin 3) (Fin 3) ℝ}
    (hΩ : Ωᵀ = -Ω) : 0 < (1 + Ω).det := by
  have h00 : Ω 0 0 = 0 := by
    have h := congr_fun (congr_fun hΩ 0) 0
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Fin.isValue] at h
    linarith
  have h11 : Ω 1 1 = 0 := by
    have h := congr_fun (congr_fun hΩ 1) 1
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Fin.isValue] at h
    linarith
  have h22 : Ω 2 2 = 0 := by
    have h := congr_fun (congr_fun hΩ 2) 2
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Fin.isValue] at h
    linarith
  have h10 : Ω 1 0 = -Ω 0 1 := by
    have h := congr_fun (congr_fun hΩ 0) 1
    simpa only [Matrix.transpose_apply, Matrix.neg_apply, Fin.isValue] using h
  have h20 : Ω 2 0 = -Ω 0 2 := by
    have h := congr_fun (congr_fun hΩ 0) 2
    simpa only [Matrix.transpose_apply, Matrix.neg_apply, Fin.isValue] using h
  have h21 : Ω 2 1 = -Ω 1 2 := by
    have h := congr_fun (congr_fun hΩ 1) 2
    simpa only [Matrix.transpose_apply, Matrix.neg_apply, Fin.isValue] using h
  rw [Matrix.det_fin_three]
  simp only [Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1),
    Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2),
    Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 0),
    Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2),
    Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0),
    Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1),
    Fin.isValue, h00, h11, h22, h10, h20, h21]
  have hdet :
      (1 + 0) * (1 + 0) * (1 + 0) - (1 + 0) * (0 + Ω 1 2) * (0 + -Ω 1 2) -
        (0 + Ω 0 1) * (0 + -Ω 0 1) * (1 + 0) +
        (0 + Ω 0 1) * (0 + Ω 1 2) * (0 + -Ω 0 2) +
        (0 + Ω 0 2) * (0 + -Ω 0 1) * (0 + -Ω 1 2) -
        (0 + Ω 0 2) * (1 + 0) * (0 + -Ω 0 2) =
      1 + Ω 0 1 ^ 2 + Ω 0 2 ^ 2 + Ω 1 2 ^ 2 := by ring
  rw [hdet]
  nlinarith [sq_nonneg (Ω 0 1), sq_nonneg (Ω 0 2), sq_nonneg (Ω 1 2)]

/-- The polar retraction $\mathrm{Ret}_{\mathbf{X}}(\mathbf{U})$ maps every tangent vector
$\mathbf{U} \in T_{\mathbf{X}}\mathrm{SO}(3)$ at $\mathbf{X} \in \mathrm{SO}(3)$ back into
$\mathrm{SO}(3)$. -/
theorem so3Retract_mem_specialOrthogonalGroup {X U : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : X ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hU : IsSO3Tangent X U) :
    so3Retract X U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  set Q := polarMetric U
  set S := (Q.invSqrt : Matrix (Fin 3) (Fin 3) ℝ)
  have hS_symm : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Q.invSqrt.prop.1.eq
  have hSQS : S * (Q : Matrix (Fin 3) (Fin 3) ℝ) * S = 1 := by
    calc S * (Q : Matrix (Fin 3) (Fin 3) ℝ) * S
        = S * ((Q.sqrt : Matrix (Fin 3) (Fin 3) ℝ) * (Q.sqrt : Matrix (Fin 3) (Fin 3) ℝ)) * S := by
          rw [Q.sqrt_mul_sqrt]
      _ = (S * (Q.sqrt : Matrix (Fin 3) (Fin 3) ℝ)) *
            ((Q.sqrt : Matrix (Fin 3) (Fin 3) ℝ) * S) := by
          simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [Q.invSqrt_mul_sqrt, Q.sqrt_mul_invSqrt]
      _ = 1 := Matrix.one_mul 1
  have hXU_gram : (X + U)ᵀ * (X + U) = (Q : Matrix (Fin 3) (Fin 3) ℝ) := by
    calc (X + U)ᵀ * (X + U)
        = Xᵀ * X + (Xᵀ * U + Uᵀ * X) + Uᵀ * U := by
          rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
          abel
      _ = 1 + 0 + Uᵀ * U := by rw [transpose_mul_self_of_mem_so3 hX, hU]
      _ = (Q : Matrix (Fin 3) (Fin 3) ℝ) := by simp [Q, polarMetric]
  have horth : (so3Retract X U)ᵀ * so3Retract X U = 1 := by
    rw [so3Retract_def]
    change ((X + U) * S)ᵀ * ((X + U) * S) = 1
    calc ((X + U) * S)ᵀ * ((X + U) * S)
        = Sᵀ * ((X + U)ᵀ * (X + U)) * S := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = S * (Q : Matrix (Fin 3) (Fin 3) ℝ) * S := by rw [hS_symm, hXU_gram]
      _ = 1 := hSQS
  have horth_mem : so3Retract X U ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr horth
  have hdet_sq : (so3Retract X U).det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det horth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    nlinarith
  have hΩ : (Xᵀ * U)ᵀ = -(Xᵀ * U) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact eq_neg_of_add_eq_zero_right hU
  have hXU_eq : X + U = X * (1 + Xᵀ * U) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
      mul_transpose_self_of_mem_so3 hX, Matrix.one_mul]
  have hdet_XU : 0 < (X + U).det := by
    rw [hXU_eq, Matrix.det_mul, det_eq_one_of_mem_so3 hX, one_mul]
    exact det_one_add_skew_three_pos hΩ
  have hdet_pos : 0 < (so3Retract X U).det := by
    rw [so3Retract_def]
    change 0 < ((X + U) * S).det
    rw [Matrix.det_mul]
    exact mul_pos hdet_XU Q.invSqrt.prop.det_pos
  have hdet_one : (so3Retract X U).det = 1 := by
    rcases sq_eq_one_iff.mp hdet_sq with h1 | hm1
    · exact h1
    · linarith
  exact (Matrix.mem_specialOrthogonalGroup_iff).mpr ⟨horth_mem, hdet_one⟩

/-- One step of Riemannian gradient descent on $\mathrm{SO}(3)$ from Section IV-A, eq. (24):
$\hat{\mathbf{R}}^{(k+1)} = \mathrm{Ret}_{\hat{\mathbf{R}}^{(k)}}\!\left(
-\varepsilon_k\,\mathrm{Proj}_{\hat{\mathbf{R}}^{(k)}}(\nabla f(\hat{\mathbf{R}}^{(k)}))\right)$. -/
noncomputable def riemannianGradStep
    (gradF : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (ε : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  so3Retract X ((-ε) • so3Proj X (gradF X))

/-- Every Riemannian gradient descent step starting at $\mathbf{X} \in \mathrm{SO}(3)$ stays
on the manifold $\mathrm{SO}(3)$. -/
theorem riemannianGradStep_mem_specialOrthogonalGroup
    (gradF : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (ε : ℝ) {X : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : X ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    riemannianGradStep gradF ε X ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine so3Retract_mem_specialOrthogonalGroup hX ?_
  have hproj := isSO3Tangent_so3Proj hX (gradF X)
  unfold IsSO3Tangent at hproj ⊢
  rw [Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, ← smul_add, hproj, smul_zero]

/-! ### 2. Least Squares (LS) Orientation Objective and Gradient -/

/-- Least-squares objective $f_{\mathrm{LS}}(\mathbf{R}) =
\Vert \mathbf{U} - \mathbf{R}\mathbf{Q} \Vert_F^2$ from Section IV-B, eq. (30). -/
noncomputable def lsObjective {k : ℕ} (U Q : Matrix (Fin 3) (Fin k) ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  frobInner (U - R * Q) (U - R * Q)

/-- Definitional expansion of `lsObjective`. -/
theorem lsObjective_def {k : ℕ} (U Q : Matrix (Fin 3) (Fin k) ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) :
    lsObjective U Q R = frobInner (U - R * Q) (U - R * Q) := rfl

/-- Nonnegativity of the least-squares objective. -/
theorem lsObjective_nonneg {k : ℕ} (U Q : Matrix (Fin 3) (Fin k) ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ lsObjective U Q R :=
  frobInner_self_nonneg _

/-- Zero characterization of the least-squares objective:
$\Vert \mathbf{U} - \mathbf{R}\mathbf{Q} \Vert_F^2 = 0 \iff \mathbf{U} = \mathbf{R}\mathbf{Q}$. -/
theorem lsObjective_eq_zero_iff {k : ℕ} (U Q : Matrix (Fin 3) (Fin k) ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) :
    lsObjective U Q R = 0 ↔ U = R * Q :=
  (frobInner_self_eq_zero_iff _).trans sub_eq_zero

/-- In the noiseless case where $\mathbf{Q}$ has columns
$\hat{\mathbf{q}}_m(\theta^{(\mathrm{el})}_m(\mathbf{R}_0),
\theta^{(\mathrm{az})}_m(\mathbf{R}_0))$ and $\mathbf{U}$ has columns $\mathbf{p}_m -
\mathbf{p}$ for $\mathbf{R}_0 \in \mathrm{SO}(3)$ and $\mathbf{p}_m \neq \mathbf{p}$, the
true orientation achieves zero least-squares cost. -/
theorem lsObjective_noiseless_eq_zero {k : ℕ}
    (p : EuclideanSpace ℝ (Fin 3)) (pBS : Fin k → EuclideanSpace ℝ (Fin 3))
    (hp : ∀ j : Fin k, pBS j ≠ p)
    {R₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hR₀ : R₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    lsObjective
      (Matrix.of fun i j ↦ (pBS j - p) i)
      (Matrix.of fun i j ↦
        reconstructLocalVec p (pBS j) (aoaEl R₀ p (pBS j)) (aoaAz R₀ p (pBS j)) i)
      R₀ = 0 := by
  rw [lsObjective_eq_zero_iff]
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  have hrec : ∀ l : Fin 3,
      reconstructLocalVec p (pBS j) (aoaEl R₀ p (pBS j)) (aoaAz R₀ p (pBS j)) l =
        localRelPos R₀ p (pBS j) l := fun l ↦
    congr_fun (congrArg WithLp.ofLp (reconstructLocalVec_aoa hR₀ (hp j))) l
  simp_rw [hrec]
  have hmul := congr_fun (congrArg WithLp.ofLp
    (mulVec_localRelPos_of_mem_so3 hR₀ p (pBS j))) i
  simpa [Matrix.mulVec, dotProduct] using hmul.symm

/-- Trace identity on $\mathrm{SO}(3)$: for $\mathbf{R} \in \mathrm{SO}(3)$,
$\Vert \mathbf{U} - \mathbf{R}\mathbf{Q} \Vert_F^2 = \Vert \mathbf{U} \Vert_F^2 +
\Vert \mathbf{Q} \Vert_F^2 - 2\,\mathrm{tr}(\mathbf{R}^\top \mathbf{U}\mathbf{Q}^\top)$. -/
theorem lsObjective_so3_trace_identity {k : ℕ}
    (U Q : Matrix (Fin 3) (Fin k) ℝ)
    {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    lsObjective U Q R =
      frobInner U U + frobInner Q Q - 2 * (Rᵀ * U * Qᵀ).trace := by
  have hRQ_sq : frobInner (R * Q) (R * Q) = frobInner Q Q := by
    rw [frobInner_mul_left, ← Matrix.mul_assoc, transpose_mul_self_of_mem_so3 hR, Matrix.one_mul]
  have hcross : frobInner U (R * Q) = (Rᵀ * U * Qᵀ).trace := by
    calc frobInner U (R * Q)
        = frobInner (R * Q) U := frobInner_comm U (R * Q)
      _ = frobInner Q (Rᵀ * U) := frobInner_mul_left R Q U
      _ = (Qᵀ * (Rᵀ * U)).trace := frobInner_def Q (Rᵀ * U)
      _ = ((Rᵀ * U) * Qᵀ).trace := Matrix.trace_mul_comm Qᵀ (Rᵀ * U)
      _ = (Rᵀ * U * Qᵀ).trace := by rw [Matrix.mul_assoc]
  unfold lsObjective
  rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
    frobInner_comm (R * Q) U, hRQ_sq, hcross]
  ring

/-- Exact unconstrained Euclidean matrix gradient of the least-squares objective:
$\nabla_{\mathbf{R}} \Vert \mathbf{U} - \mathbf{R}\mathbf{Q} \Vert_F^2 =
-2(\mathbf{U} - \mathbf{R}\mathbf{Q})\mathbf{Q}^\top$ (correcting the printed typo in
Section IV-B, eq. (31)). -/
noncomputable def lsObjectiveGrad {k : ℕ} (U Q : Matrix (Fin 3) (Fin k) ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (-2 : ℝ) • ((U - R * Q) * Qᵀ)

/-- Definitional expansion of `lsObjectiveGrad`. -/
theorem lsObjectiveGrad_def {k : ℕ} (U Q : Matrix (Fin 3) (Fin k) ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) :
    lsObjectiveGrad U Q R = (-2 : ℝ) • ((U - R * Q) * Qᵀ) := rfl

/-- Fréchet derivative of $\mathbf{R} \mapsto \Vert \mathbf{U} - \mathbf{R}\mathbf{Q} \Vert_F^2$
at any $\mathbf{R} \in \mathbb{R}^{3 \times 3}$, proving that `lsObjectiveGrad U Q R` is the
exact Euclidean matrix gradient. -/
theorem hasFDerivAt_lsObjective {k : ℕ} (U Q : Matrix (Fin 3) (Fin k) ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt (lsObjective U Q) (frobInnerCLM (lsObjectiveGrad U Q R)) R := by
  let mulQCLM : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin k) ℝ :=
    { toFun := fun H ↦ H * Q
      map_add' := fun H₁ H₂ ↦ Matrix.add_mul H₁ H₂ Q
      map_smul' := fun c H ↦ Matrix.smul_mul c H Q
      cont := by
        refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
        simp only [Matrix.mul_apply]
        fun_prop }
  have hnegQ : HasFDerivAt (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ (-1 : ℝ) • (X * Q))
      ((-1 : ℝ) • mulQCLM) R :=
    mulQCLM.hasFDerivAt.const_smul (-1 : ℝ)
  have hres : HasFDerivAt (fun X ↦ U - X * Q) (-mulQCLM) R := by
    have hfun : (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ U - X * Q) =
        (fun X ↦ U + (-1 : ℝ) • (X * Q)) := by
      ext X i j; simp [sub_eq_add_neg]
    have hL : (-mulQCLM : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin k) ℝ) =
        (-1 : ℝ) • mulQCLM := by
      ext H i j; simp
    rw [hfun, hL]
    exact hnegQ.const_add U
  have hls := hasFDerivAt_frobInner hres hres
  have hL : frobInnerCLM (lsObjectiveGrad U Q R) =
      frobInnerCLM (U - R * Q) ∘L (-mulQCLM) + frobInnerCLM (U - R * Q) ∘L (-mulQCLM) := by
    ext H
    simp only [frobInnerCLM_apply, lsObjectiveGrad, add_apply, ContinuousLinearMap.comp_apply,
      neg_apply, frobInner_neg_right]
    have hmul : mulQCLM H = H * Q := rfl
    rw [hmul, frobInner_smul_left, frobInner_mul_right, Matrix.transpose_transpose]
    ring
  rw [hL]
  exact hls

/-! ### 3. Matrix Calculus Chain Rules, AoA Gradients, and ML Cost Gradient -/

private lemma dotProduct_transpose_mulVec_eq_frobInner {m n : Type*} [Fintype m] [Fintype n]
    (a : n → ℝ) (b : m → ℝ) (X : Matrix m n ℝ) :
    dotProduct a (Xᵀ *ᵥ b) = frobInner (Matrix.vecMulVec b a) X := by
  rw [frobInner_eq_sum]
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.vecMulVec_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Matrix calculus identity from Appendix B, eq. (47):
$\frac{\partial(\mathbf{a}^\top \mathbf{X}^\top \mathbf{b})}{\partial \mathbf{X}} =
\mathbf{b}\mathbf{a}^\top$. -/
theorem hasFDerivAt_dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (a : n → ℝ) (b : m → ℝ) (X : Matrix m n ℝ) :
    HasFDerivAt (fun Y : Matrix m n ℝ ↦ dotProduct a (Yᵀ *ᵥ b))
      (frobInnerCLM (Matrix.vecMulVec b a)) X := by
  have hfun : (fun Y : Matrix m n ℝ ↦ dotProduct a (Yᵀ *ᵥ b)) =
      (fun Y : Matrix m n ℝ ↦ frobInnerCLM (Matrix.vecMulVec b a) Y) :=
    funext fun Y ↦ dotProduct_transpose_mulVec_eq_frobInner a b Y
  rw [hfun]
  exact (frobInnerCLM (Matrix.vecMulVec b a)).hasFDerivAt

/-- Chain rule for $\arccos \circ u$ when $|u(x)| < 1$, from Appendix B, eq. (48). -/
theorem hasFDerivAt_arccos_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {u' : E →L[ℝ] ℝ} {x : E}
    (hu : HasFDerivAt u u' x) (hx : |u x| < 1) :
    HasFDerivAt (fun y ↦ Real.arccos (u y))
      ((-(1 / Real.sqrt (1 - (u x) ^ 2))) • u') x := by
  have h1 : u x ≠ -1 := by linarith [(abs_lt.mp hx).1]
  have h2 : u x ≠ 1 := by linarith [(abs_lt.mp hx).2]
  exact (Real.hasDerivAt_arccos h1 h2).comp_hasFDerivAt x hu

/-- Fréchet derivative of `(y, x) ↦ Real.arctan2 y x` off the negative real axis
$\{(y, x) \mid 0 < x \vee y \neq 0\}$, from Appendix B, eq. (49). -/
theorem hasFDerivAt_arctan2 {p : ℝ × ℝ} (hp : 0 < p.2 ∨ p.1 ≠ 0) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ Real.arctan2 q.1 q.2)
      (((p.2 / (p.1 ^ 2 + p.2 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ) -
        ((p.1 / (p.1 ^ 2 + p.2 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  let φ : ℝ × ℝ →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ) +
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight Complex.I
  have hφ_apply : ∀ q : ℝ × ℝ, φ q = (q.2 : ℂ) + (q.1 : ℂ) * Complex.I := fun _ ↦ rfl
  have hslit : φ p ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    simpa [hφ_apply] using hp
  have harg := ((hasDerivAt_id (φ p)).hasFDerivAt_arg hslit).comp p φ.hasFDerivAt
  have hfun : (fun q : ℝ × ℝ ↦ Real.arctan2 q.1 q.2) =
      (fun q : ℝ × ℝ ↦ Complex.arg (φ q)) :=
    funext fun q ↦ Real.arctan2_def q.1 q.2
  have hL :
      ((p.2 / (p.1 ^ 2 + p.2 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ) -
        ((p.1 / (p.1 ^ 2 + p.2 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      (Complex.imCLM ∘L
        ((ContinuousLinearMap.toSpanSingleton ℂ (1 / id (φ p))).restrictScalars ℝ)) ∘L φ := by
    ext
    all_goals
      simp [φ, Complex.normSq_apply]
      ring
  rw [hfun, hL]
  exact harg

/-- Chain rule for $\arctan 2(u(z), v(z))$ when $v(z) > 0$ or $u(z) \neq 0$, from Appendix B,
eq. (49). -/
theorem hasFDerivAt_arctan2_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℝ} {u' v' : E →L[ℝ] ℝ} {z : E}
    (hu : HasFDerivAt u u' z) (hv : HasFDerivAt v v' z)
    (huv : 0 < v z ∨ u z ≠ 0) :
    HasFDerivAt (fun w ↦ Real.arctan2 (u w) (v w))
      (((u z ^ 2 + v z ^ 2)⁻¹) • (v z • u' - u z • v')) z := by
  have h := (hasFDerivAt_arctan2 (p := (u z, v z)) huv).comp z (hu.prodMk hv)
  have hL : (((u z ^ 2 + v z ^ 2)⁻¹) • (v z • u' - u z • v')) =
      (((u z, v z).2 / ((u z, v z).1 ^ 2 + (u z, v z).2 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        ((u z, v z).1 / ((u z, v z).1 ^ 2 + (u z, v z).2 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L
        (u'.prod v') := by
    ext hvec
    simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hL]
  exact h

/-- Smooth unit-direction extension of the elevation AoA
$\tilde{\theta}^{(\mathrm{el})}_m(\mathbf{X}) =
\arccos(-\mathbf{u}_3^\top \mathbf{X}^\top \mathbf{u}^{(m)})$ to all $3 \times 3$ matrices,
from Appendix B, eq. (45). -/
noncomputable def aoaElUnitDir (p p_m : EuclideanSpace ℝ (Fin 3))
    (X : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.arccos (-dotProduct (Pi.single 2 1) (Xᵀ *ᵥ (unitDirFromBS p p_m).ofLp))

/-- On $\mathrm{SO}(3)$, `aoaElUnitDir` agrees identically with `aoaEl`. -/
theorem aoaElUnitDir_eq_aoaEl (p p_m : EuclideanSpace ℝ (Fin 3))
    {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    aoaElUnitDir p p_m R = aoaEl R p p_m := by
  rw [aoaElUnitDir, aoaEl_eq_arccos_unitDir hR]
  simp only [single_dotProduct, one_mul]

/-- Unconstrained Euclidean matrix gradient of the elevation AoA from Appendix B, eq. (50):
$\frac{\partial \theta^{(\mathrm{el})}_m}{\partial \mathbf{R}} =
\frac{\mathbf{u}^{(m)} \mathbf{u}_3^\top}{\sqrt{1 - (\mathbf{u}_3^\top \mathbf{R}^\top
\mathbf{u}^{(m)})^2}}$. -/
noncomputable def aoaElGrad (R : Matrix (Fin 3) (Fin 3) ℝ)
    (p p_m : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let u := (unitDirFromBS p p_m).ofLp
  let e₃ : Fin 3 → ℝ := Pi.single 2 1
  (Real.sqrt (1 - (dotProduct e₃ (Rᵀ *ᵥ u)) ^ 2))⁻¹ • Matrix.vecMulVec u e₃

/-- Fréchet derivative of the elevation AoA function `aoaElUnitDir p p_m` at $\mathbf{R}$, proving
eq. (50). -/
theorem hasFDerivAt_aoaElUnitDir (p p_m : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hel : |(Rᵀ *ᵥ (unitDirFromBS p p_m).ofLp) 2| < 1) :
    HasFDerivAt (aoaElUnitDir p p_m) (frobInnerCLM (aoaElGrad R p p_m)) R := by
  let u := (unitDirFromBS p p_m).ofLp
  let e₃ : Fin 3 → ℝ := Pi.single 2 1
  have hlin : HasFDerivAt (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ -dotProduct e₃ (Xᵀ *ᵥ u))
      (-frobInnerCLM (Matrix.vecMulVec u e₃)) R := by
    simpa using (hasFDerivAt_dotProduct_transpose_mulVec e₃ u R).const_mul (-1 : ℝ)
  have harg_abs : |-dotProduct e₃ (Rᵀ *ᵥ u)| < 1 := by
    simpa [e₃, single_dotProduct, abs_neg] using hel
  have hcomp := hasFDerivAt_arccos_comp hlin harg_abs
  have hL : frobInnerCLM (aoaElGrad R p p_m) =
      (-(1 / Real.sqrt (1 - (-dotProduct e₃ (Rᵀ *ᵥ u)) ^ 2))) •
        (-frobInnerCLM (Matrix.vecMulVec u e₃)) := by
    ext H
    simp only [aoaElGrad, u, e₃, frobInnerCLM_apply, smul_apply, neg_apply, frobInner_smul_left,
      smul_eq_mul, neg_sq]
    ring
  unfold aoaElUnitDir
  rw [hL]
  exact hcomp

/-- Smooth unit-direction extension of the azimuth AoA $\tilde{\theta}^{(\mathrm{az})}_m(\mathbf{X})
= \arctan 2(-\mathbf{u}_2^\top \mathbf{X}^\top \mathbf{u}^{(m)}, -\mathbf{u}_1^\top
\mathbf{X}^\top \mathbf{u}^{(m)})$ to all $3 \times 3$ matrices, from Appendix B, eq. (46). -/
noncomputable def aoaAzUnitDir (p p_m : EuclideanSpace ℝ (Fin 3))
    (X : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.arctan2
    (-dotProduct (Pi.single 1 1) (Xᵀ *ᵥ (unitDirFromBS p p_m).ofLp))
    (-dotProduct (Pi.single 0 1) (Xᵀ *ᵥ (unitDirFromBS p p_m).ofLp))

/-- On $\mathrm{SO}(3)$ (for $\mathbf{p}_m \neq \mathbf{p}$), `aoaAzUnitDir` agrees identically
with `aoaAz`. -/
theorem aoaAzUnitDir_eq_aoaAz (p p_m : EuclideanSpace ℝ (Fin 3))
    {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hp : p_m ≠ p) :
    aoaAzUnitDir p p_m R = aoaAz R p p_m := by
  rw [aoaAzUnitDir, aoaAz_eq_arctan2_unitDir hR hp]
  simp only [single_dotProduct, one_mul]

/-- Unconstrained Euclidean matrix gradient of the azimuth AoA from Appendix B, eq. (51):
$\frac{\partial \theta^{(\mathrm{az})}_m}{\partial \mathbf{R}} =
\frac{(\mathbf{u}_1^\top \mathbf{R}^\top \mathbf{u}^{(m)})\mathbf{u}^{(m)}\mathbf{u}_2^\top -
(\mathbf{u}_2^\top \mathbf{R}^\top \mathbf{u}^{(m)})\mathbf{u}^{(m)}\mathbf{u}_1^\top}{
(\mathbf{u}_1^\top \mathbf{R}^\top \mathbf{u}^{(m)})^2 +
(\mathbf{u}_2^\top \mathbf{R}^\top \mathbf{u}^{(m)})^2}$. -/
noncomputable def aoaAzGrad (R : Matrix (Fin 3) (Fin 3) ℝ)
    (p p_m : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let u := (unitDirFromBS p p_m).ofLp
  let e₁ : Fin 3 → ℝ := Pi.single 0 1
  let e₂ : Fin 3 → ℝ := Pi.single 1 1
  let v := Rᵀ *ᵥ u
  ((v 0) ^ 2 + (v 1) ^ 2)⁻¹ •
    ((v 0) • Matrix.vecMulVec u e₂ - (v 1) • Matrix.vecMulVec u e₁)

/-- Fréchet derivative of the azimuth AoA function `aoaAzUnitDir p p_m` at $\mathbf{R}$, proving
eq. (51). -/
theorem hasFDerivAt_aoaAzUnitDir (p p_m : EuclideanSpace ℝ (Fin 3))
    (R : Matrix (Fin 3) (Fin 3) ℝ)
    (haz : 0 < -(Rᵀ *ᵥ (unitDirFromBS p p_m).ofLp) 0 ∨
      -(Rᵀ *ᵥ (unitDirFromBS p p_m).ofLp) 1 ≠ 0) :
    HasFDerivAt (aoaAzUnitDir p p_m) (frobInnerCLM (aoaAzGrad R p p_m)) R := by
  let u := (unitDirFromBS p p_m).ofLp
  let e₁ : Fin 3 → ℝ := Pi.single 0 1
  let e₂ : Fin 3 → ℝ := Pi.single 1 1
  have hu : HasFDerivAt (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ -dotProduct e₂ (Xᵀ *ᵥ u))
      (-frobInnerCLM (Matrix.vecMulVec u e₂)) R := by
    simpa using (hasFDerivAt_dotProduct_transpose_mulVec e₂ u R).const_mul (-1 : ℝ)
  have hv : HasFDerivAt (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ -dotProduct e₁ (Xᵀ *ᵥ u))
      (-frobInnerCLM (Matrix.vecMulVec u e₁)) R := by
    simpa using (hasFDerivAt_dotProduct_transpose_mulVec e₁ u R).const_mul (-1 : ℝ)
  have hcond : 0 < -dotProduct e₁ (Rᵀ *ᵥ u) ∨ -dotProduct e₂ (Rᵀ *ᵥ u) ≠ 0 := by
    simpa [e₁, e₂, single_dotProduct] using haz
  have hcomp := hasFDerivAt_arctan2_comp hu hv hcond
  have hL : frobInnerCLM (aoaAzGrad R p p_m) =
      (((-dotProduct e₂ (Rᵀ *ᵥ u)) ^ 2 + (-dotProduct e₁ (Rᵀ *ᵥ u)) ^ 2)⁻¹) •
        ((-dotProduct e₁ (Rᵀ *ᵥ u)) • (-frobInnerCLM (Matrix.vecMulVec u e₂)) -
          (-dotProduct e₂ (Rᵀ *ᵥ u)) • (-frobInnerCLM (Matrix.vecMulVec u e₁))) := by
    ext H
    simp only [aoaAzGrad, u, frobInnerCLM_apply, smul_apply, sub_apply, neg_apply,
      frobInner_smul_left, frobInner_sub_left, smul_eq_mul, e₁, e₂, single_dotProduct, one_mul]
    ring
  unfold aoaAzUnitDir
  rw [hL]
  exact hcomp

/-- Maximum-likelihood von Mises cost function
$f(\mathbf{R}) = -\bm{\kappa}^\top \cos(\hat{\bm{\theta}} - \bm{\theta}(\mathbf{R}))$
from Section IV-C, eq. (32). -/
noncomputable def mlObjective {M : ℕ} (p : EuclideanSpace ℝ (Fin 3))
    (pBS : Fin M → EuclideanSpace ℝ (Fin 3))
    (κEl κAz elHat azHat : Fin M → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  -∑ m : Fin M, κEl m * Real.cos (elHat m - aoaEl R p (pBS m)) -
    ∑ m : Fin M, κAz m * Real.cos (azHat m - aoaAz R p (pBS m))

/-- Smooth unit-direction extension of the ML cost function to all $3 \times 3$ matrices. -/
noncomputable def mlObjectiveUnitDir {M : ℕ} (p : EuclideanSpace ℝ (Fin 3))
    (pBS : Fin M → EuclideanSpace ℝ (Fin 3))
    (κEl κAz elHat azHat : Fin M → ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  -∑ m : Fin M, κEl m * Real.cos (elHat m - aoaElUnitDir p (pBS m) X) -
    ∑ m : Fin M, κAz m * Real.cos (azHat m - aoaAzUnitDir p (pBS m) X)

/-- On $\mathrm{SO}(3)$ (with $\mathbf{p}_m \neq \mathbf{p}$ for all $m$), `mlObjectiveUnitDir`
agrees identically with `mlObjective`. -/
theorem mlObjectiveUnitDir_eq_mlObjective {M : ℕ} (p : EuclideanSpace ℝ (Fin 3))
    (pBS : Fin M → EuclideanSpace ℝ (Fin 3))
    (hp : ∀ m : Fin M, pBS m ≠ p)
    (κEl κAz elHat azHat : Fin M → ℝ)
    {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    mlObjectiveUnitDir p pBS κEl κAz elHat azHat R =
      mlObjective p pBS κEl κAz elHat azHat R := by
  unfold mlObjectiveUnitDir mlObjective
  simp_rw [aoaElUnitDir_eq_aoaEl _ _ hR, fun m ↦ aoaAzUnitDir_eq_aoaAz p (pBS m) hR (hp m)]

/-- Unconstrained Euclidean matrix gradient of the ML cost function from Section IV-C,
eq. (33):
$\frac{\partial f(\mathbf{R})}{\partial \mathbf{R}} =
-\sum_{m=1}^M \kappa^{(\mathrm{el})}_m \sin(\hat{\theta}^{(\mathrm{el})}_m -
\theta^{(\mathrm{el})}_m(\mathbf{R})) \frac{\partial \theta^{(\mathrm{el})}_m(\mathbf{R})}{
\partial \mathbf{R}} - \sum_{m=1}^M \kappa^{(\mathrm{az})}_m \sin(\hat{\theta}^{(\mathrm{az})}_m -
\theta^{(\mathrm{az})}_m(\mathbf{R})) \frac{\partial \theta^{(\mathrm{az})}_m(\mathbf{R})}{
\partial \mathbf{R}}$. -/
noncomputable def mlObjectiveGrad {M : ℕ} (p : EuclideanSpace ℝ (Fin 3))
    (pBS : Fin M → EuclideanSpace ℝ (Fin 3))
    (κEl κAz elHat azHat : Fin M → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  -∑ m : Fin M, (κEl m * Real.sin (elHat m - aoaEl R p (pBS m))) • aoaElGrad R p (pBS m) -
    ∑ m : Fin M, (κAz m * Real.sin (azHat m - aoaAz R p (pBS m))) • aoaAzGrad R p (pBS m)

/-- Fréchet derivative of the ML cost function at $\mathbf{R} \in \mathrm{SO}(3)$, proving that
`mlObjectiveGrad p pBS κEl κAz elHat azHat R` is the exact unconstrained Euclidean matrix
gradient in eq. (33). -/
theorem hasFDerivAt_mlObjective {M : ℕ} (p : EuclideanSpace ℝ (Fin 3))
    (pBS : Fin M → EuclideanSpace ℝ (Fin 3))
    (hp : ∀ m : Fin M, pBS m ≠ p)
    (κEl κAz elHat azHat : Fin M → ℝ)
    {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hel : ∀ m : Fin M, |(Rᵀ *ᵥ (unitDirFromBS p (pBS m)).ofLp) 2| < 1)
    (haz : ∀ m : Fin M,
      0 < -(Rᵀ *ᵥ (unitDirFromBS p (pBS m)).ofLp) 0 ∨
        -(Rᵀ *ᵥ (unitDirFromBS p (pBS m)).ofLp) 1 ≠ 0) :
    HasFDerivAt (mlObjectiveUnitDir p pBS κEl κAz elHat azHat)
      (frobInnerCLM (mlObjectiveGrad p pBS κEl κAz elHat azHat R)) R := by
  have hel_term : HasFDerivAt
      (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦
        -∑ m : Fin M, κEl m * Real.cos (elHat m - aoaElUnitDir p (pBS m) X))
      (-∑ m : Fin M,
        (κEl m * Real.sin (elHat m - aoaEl R p (pBS m))) •
          frobInnerCLM (aoaElGrad R p (pBS m))) R := by
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun (m : Fin M) (_ : m ∈ Finset.univ) ↦ by
      have hsub : HasFDerivAt (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦
          elHat m - aoaElUnitDir p (pBS m) X)
          (-frobInnerCLM (aoaElGrad R p (pBS m))) R := by
        simpa [sub_eq_add_neg] using
          ((hasFDerivAt_aoaElUnitDir p (pBS m) R (hel m)).const_mul (-1 : ℝ)).const_add (elHat m)
      have hcos := (Real.hasDerivAt_cos (elHat m - aoaElUnitDir p (pBS m) R)).comp_hasFDerivAt
        R hsub
      exact hcos.const_mul (κEl m)
    have hneg := hsum.const_mul (-1 : ℝ)
    have hfun : (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦
        -∑ m : Fin M, κEl m * Real.cos (elHat m - aoaElUnitDir p (pBS m) X)) =
        (fun X ↦ (-1 : ℝ) *
          ∑ m : Fin M, κEl m * Real.cos (elHat m - aoaElUnitDir p (pBS m) X)) := by
      ext X
      simp
    have hL : (-∑ m : Fin M,
        (κEl m * Real.sin (elHat m - aoaEl R p (pBS m))) •
          frobInnerCLM (aoaElGrad R p (pBS m))) =
        (-1 : ℝ) • ∑ m : Fin M,
          κEl m • ((-Real.sin (elHat m - aoaElUnitDir p (pBS m) R)) •
            (-frobInnerCLM (aoaElGrad R p (pBS m)))) := by
      ext H
      simp only [aoaElUnitDir_eq_aoaEl _ _ hR, neg_apply, sum_apply,
        smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hfun, hL]
    exact hneg
  have haz_term : HasFDerivAt
      (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦
        -∑ m : Fin M, κAz m * Real.cos (azHat m - aoaAzUnitDir p (pBS m) X))
      (-∑ m : Fin M,
        (κAz m * Real.sin (azHat m - aoaAz R p (pBS m))) •
          frobInnerCLM (aoaAzGrad R p (pBS m))) R := by
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun (m : Fin M) (_ : m ∈ Finset.univ) ↦ by
      have hsub : HasFDerivAt (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦
          azHat m - aoaAzUnitDir p (pBS m) X)
          (-frobInnerCLM (aoaAzGrad R p (pBS m))) R := by
        simpa [sub_eq_add_neg] using
          ((hasFDerivAt_aoaAzUnitDir p (pBS m) R (haz m)).const_mul (-1 : ℝ)).const_add (azHat m)
      have hcos := (Real.hasDerivAt_cos (azHat m - aoaAzUnitDir p (pBS m) R)).comp_hasFDerivAt
        R hsub
      exact hcos.const_mul (κAz m)
    have hneg := hsum.const_mul (-1 : ℝ)
    have hfun : (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦
        -∑ m : Fin M, κAz m * Real.cos (azHat m - aoaAzUnitDir p (pBS m) X)) =
        (fun X ↦ (-1 : ℝ) *
          ∑ m : Fin M, κAz m * Real.cos (azHat m - aoaAzUnitDir p (pBS m) X)) := by
      ext X
      simp
    have hL : (-∑ m : Fin M,
        (κAz m * Real.sin (azHat m - aoaAz R p (pBS m))) •
          frobInnerCLM (aoaAzGrad R p (pBS m))) =
        (-1 : ℝ) • ∑ m : Fin M,
          κAz m • ((-Real.sin (azHat m - aoaAzUnitDir p (pBS m) R)) •
            (-frobInnerCLM (aoaAzGrad R p (pBS m)))) := by
      ext H
      simp only [neg_apply, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [aoaAzUnitDir_eq_aoaAz p (pBS m) hR (hp m)]
      ring
    rw [hfun, hL]
    exact hneg
  have hadd := hel_term.fun_add haz_term
  have hfun : mlObjectiveUnitDir p pBS κEl κAz elHat azHat =
      fun X : Matrix (Fin 3) (Fin 3) ℝ ↦
        (-∑ m : Fin M, κEl m * Real.cos (elHat m - aoaElUnitDir p (pBS m) X)) +
          (-∑ m : Fin M, κAz m * Real.cos (azHat m - aoaAzUnitDir p (pBS m) X)) := by
    ext X
    simp only [mlObjectiveUnitDir, sub_eq_add_neg]
  have hL : frobInnerCLM (mlObjectiveGrad p pBS κEl κAz elHat azHat R) =
      (-∑ m : Fin M,
          (κEl m * Real.sin (elHat m - aoaEl R p (pBS m))) •
            frobInnerCLM (aoaElGrad R p (pBS m))) +
        (-∑ m : Fin M,
          (κAz m * Real.sin (azHat m - aoaAz R p (pBS m))) •
            frobInnerCLM (aoaAzGrad R p (pBS m))) := by
    ext H
    simp only [mlObjectiveGrad, frobInnerCLM_apply, sub_eq_add_neg, frobInner_add_left,
      frobInner_neg_left, frobInner_sum_left, frobInner_smul_left, add_apply, neg_apply,
      sum_apply, smul_apply, smul_eq_mul]
  rw [hfun, hL]
  exact hadd

end Papers.arxiv_2101_01639
