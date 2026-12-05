module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Feng, Biqian Feng, Yongpeng Wu, Li
   Shen, Wenjun Zhang, "MIMO Transmission Under Discrete Input Signal Constraints",
   arXiv:2106.15836 (v1), https://arxiv.org/abs/2106.15836. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15836.PowerProjection
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Unitary Manifold Optimization for the Rotation Precoder $\mathbf{\Phi}$

This module formalizes Section III-B (`ICCC210629.tex`, lines 229–285) of `arXiv:2106.15836v1`:
1. The unitary constraint manifold $\mathcal{S} = \{\mathbf{\Phi} \in \mathbb{C}^{N_t \times N_t} :
   \mathbf{\Phi}\mathbf{\Phi}^H = \mathbf{I}_{N_t}\}$ (Eq. (12)), identified with Mathlib's
   `Matrix.unitaryGroup (Fin N_t) ℂ`, and its tangent space
   $\mathcal{T}_{\mathbf{\Phi}}\mathcal{S} = \{\mathbf{X} : \mathbf{X}^H \mathbf{\Phi} +
   \mathbf{\Phi}^H \mathbf{X} = \mathbf{0}\}$.
2. The canonical Riemannian metric
   $\langle \mathbf{Z}_1, \mathbf{Z}_2 \rangle_{\mathbf{\Phi}} =
   \frac{1}{2}\,\mathrm{Re}\,\mathrm{trace}(\mathbf{Z}_1^H \mathbf{Z}_2)$ (correcting the
   subtraction typo $\mathbf{Z}_1 - \mathbf{Z}_2$ printed in Section III-B) and the Riemannian
   gradient $\nabla_{\mathbf{\Phi}^*}\mathcal{I} = \mathbf{\Gamma}_{\mathbf{\Phi}} -
   \mathbf{\Phi}\mathbf{\Gamma}_{\mathbf{\Phi}}^H \mathbf{\Phi}$ (Eq. (14)), proving both
   tangency $\nabla_{\mathbf{\Phi}^*}\mathcal{I} \in \mathcal{T}_{\mathbf{\Phi}}\mathcal{S}$ and
   the metric-compatibility identity
   $\langle \nabla_{\mathbf{\Phi}^*}\mathcal{I}, \mathbf{X} \rangle_{\mathbf{\Phi}} =
   \mathrm{Re}\,\mathrm{trace}(\mathbf{\Gamma}_{\mathbf{\Phi}}^H \mathbf{X})$.
3. Skew-Hermitian rotation generators $\mathbf{R}_k = \mathbf{\Gamma}_k \mathbf{\Phi}_k^H -
   \mathbf{\Phi}_k \mathbf{\Gamma}_k^H$ and feasibility-preserving geodesic exponential updates
   $\mathbf{\Phi}_{k+1} = \exp(\mu \mathbf{R}_k)\mathbf{\Phi}_k \in \mathrm{U}(N_t)$
   (Eq. (15) & Algorithm 2).
4. The Euclidean conjugate-gradient matrix
   $\frac{\partial \mathcal{I}(\mathbf{x}; \bar{\mathbf{y}})}{\partial \mathbf{\Phi}^*}$ and
   coefficients $d_{i,p}$ (Eq. (19)), including both the general rectangular-$\mathbf{\Sigma}_H$
   form and the square commuting Hermitian specialization printed in Eq. (19b), together with the
   first-variation identity
   $\left.\frac{d}{dt}\right|_{t=0} b_{i,p}(\mathbf{\Phi} + t\,\delta\mathbf{\Phi}) =
   2\,\mathrm{Re}\,\mathrm{trace}(d_{i,p}^H \,\delta\mathbf{\Phi})$.

## Main declarations

* `unitarySet`, `mem_unitarySet_iff_mem_unitaryGroup`: unitary precoder constraint set (Eq. (12)).
* `stiefelTangentComplex`, `riemannianInner`, `riemannianGrad`: tangent space, canonical
  Riemannian metric, and Riemannian gradient (Eq. (14)).
* `riemannianGrad_mem_stiefelTangentComplex`, `riemannianInner_riemannianGrad_eq`: tangency and
  exact gradient-metric duality on $\mathcal{T}_{\mathbf{\Phi}}\mathcal{S}$.
* `skewHermitianGenerator`, `exp_smul_skewHermitian_mem_unitaryGroup`,
  `unitaryExpStep_mem_unitaryGroup`: geodesic exponential retraction preserving unitarity
  (Eq. (15) & Algorithm 2).
* `gradPhiCoeffD`, `gradPhiCoeffDSquare`, `gradPhiCoeffD_eq_square`, `gradPhiConj`,
  `hasDerivAt_gradPhiCoeffB`: Euclidean conjugate gradient with respect to $\mathbf{\Phi}^*$
  (Eq. (19)) and its first-variation justification.

## Source correspondence

* Section III-B, Eq. (11)–(12): `unitarySet`, `mem_unitarySet_iff_mem_unitaryGroup`.
* Section III-B, Eq. (14): `stiefelTangentComplex`, `riemannianInner`, `riemannianGrad`,
  `riemannianGrad_mem_stiefelTangentComplex`, `riemannianInner_riemannianGrad_eq`.
* Section III-B, Eq. (15) & Algorithm 2: `skewHermitianGenerator`,
  `exp_smul_skewHermitian_mem_unitaryGroup`, `unitaryExpStep`,
  `unitaryExpStep_mem_unitaryGroup`.
* Eq. (19): `gradPhiCoeffD`, `gradPhiCoeffDSquare`, `gradPhiCoeffD_eq_square`,
  `gradPhiConj`, `hasDerivAt_gradPhiCoeffB`.
-/

@[expose] public section

open scoped ComplexOrder Matrix Matrix.Norms.Frobenius
open NormedSpace

namespace Papers.arxiv_2106_15836

/-! ### 1. Unitary Manifold, Tangent Space, and Riemannian Gradient -/

section UnitaryGeometry

/-- The unitary constraint set
$\mathcal{S} = \{\mathbf{\Phi} \in \mathbb{C}^{N_t \times N_t} :
\mathbf{\Phi}\mathbf{\Phi}^H = \mathbf{I}_{N_t}\}$ (Eq. (12)). -/
def unitarySet (N_t : ℕ) : Set (Matrix (Fin N_t) (Fin N_t) ℂ) :=
  {Φ | Φ * Φᴴ = 1}

/-- Membership in `unitarySet N_t` coincides with Mathlib's `Matrix.unitaryGroup (Fin N_t) ℂ`. -/
theorem mem_unitarySet_iff_mem_unitaryGroup {N_t : ℕ}
    {Φ : Matrix (Fin N_t) (Fin N_t) ℂ} :
    Φ ∈ unitarySet N_t ↔ Φ ∈ Matrix.unitaryGroup (Fin N_t) ℂ := by
  rw [unitarySet, Set.mem_ofPred_eq, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]

private lemma conjTranspose_mul_self_of_mem_unitaryGroup {N_t : ℕ}
    {Φ : Matrix (Fin N_t) (Fin N_t) ℂ} (hΦ : Φ ∈ Matrix.unitaryGroup (Fin N_t) ℂ) :
    Φᴴ * Φ = 1 :=
  Matrix.UnitaryGroup.star_mul_self ⟨Φ, hΦ⟩

private lemma mul_conjTranspose_self_of_mem_unitaryGroup {N_t : ℕ}
    {Φ : Matrix (Fin N_t) (Fin N_t) ℂ} (hΦ : Φ ∈ Matrix.unitaryGroup (Fin N_t) ℂ) :
    Φ * Φᴴ = 1 :=
  mem_unitarySet_iff_mem_unitaryGroup.mpr hΦ

/-- The tangent space $\mathcal{T}_{\mathbf{\Phi}}\mathcal{S} =
\{\mathbf{X} \in \mathbb{C}^{N_t \times N_t} :
\mathbf{X}^H \mathbf{\Phi} + \mathbf{\Phi}^H \mathbf{X} = \mathbf{0}\}$ of the unitary
manifold at $\mathbf{\Phi}$ (Section III-B), viewed as an $\mathbb{R}$-subspace. -/
def stiefelTangentComplex {N_t : ℕ} (Φ : Matrix (Fin N_t) (Fin N_t) ℂ) :
    Submodule ℝ (Matrix (Fin N_t) (Fin N_t) ℂ) where
  carrier := {X | Xᴴ * Φ + Φᴴ * X = 0}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq, Matrix.conjTranspose_add, Matrix.add_mul,
      Matrix.mul_add] at hX hY ⊢
    calc (Xᴴ * Φ + Yᴴ * Φ) + (Φᴴ * X + Φᴴ * Y)
        = (Xᴴ * Φ + Φᴴ * X) + (Yᴴ * Φ + Φᴴ * Y) := by abel
      _ = 0 + 0 := by rw [hX, hY]
      _ = 0 := add_zero 0
  smul_mem' c {X} hX := by
    simp only [Set.mem_ofPred_eq, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, ← smul_add] at hX ⊢
    rw [hX, smul_zero]

/-- Characterization of membership in `stiefelTangentComplex Φ`. -/
theorem mem_stiefelTangentComplex_iff {N_t : ℕ}
    {Φ X : Matrix (Fin N_t) (Fin N_t) ℂ} :
    X ∈ stiefelTangentComplex Φ ↔ Xᴴ * Φ + Φᴴ * X = 0 :=
  Iff.rfl

/-- At the identity $\mathbf{\Phi} = \mathbf{I}_{N_t}$, the tangent space consists precisely of
skew-Hermitian matrices $\mathbf{X}^H = -\mathbf{X}$. -/
theorem mem_stiefelTangentComplex_one_iff {N_t : ℕ}
    {X : Matrix (Fin N_t) (Fin N_t) ℂ} :
    X ∈ stiefelTangentComplex (1 : Matrix (Fin N_t) (Fin N_t) ℂ) ↔ Xᴴ = -X := by
  rw [mem_stiefelTangentComplex_iff, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul,
    add_eq_zero_iff_eq_neg]

/-- Canonical Riemannian metric on $\mathcal{T}_{\mathbf{\Phi}}\mathcal{S}$:
$\langle \mathbf{Z}_1, \mathbf{Z}_2 \rangle_{\mathbf{\Phi}} =
\frac{1}{2}\,\mathrm{Re}\,\mathrm{trace}(\mathbf{Z}_1^H \mathbf{Z}_2)$. -/
noncomputable def riemannianInner {N_t : ℕ}
    (Z₁ Z₂ : Matrix (Fin N_t) (Fin N_t) ℂ) : ℝ :=
  (1 / 2 : ℝ) * (Z₁ᴴ * Z₂).trace.re

/-- Definitional expansion of `riemannianInner`. -/
theorem riemannianInner_def {N_t : ℕ}
    (Z₁ Z₂ : Matrix (Fin N_t) (Fin N_t) ℂ) :
    riemannianInner Z₁ Z₂ = (1 / 2 : ℝ) * (Z₁ᴴ * Z₂).trace.re := rfl

/-- Symmetry of the canonical Riemannian inner product:
$\langle \mathbf{Z}_1, \mathbf{Z}_2 \rangle_{\mathbf{\Phi}} =
\langle \mathbf{Z}_2, \mathbf{Z}_1 \rangle_{\mathbf{\Phi}}$. -/
theorem riemannianInner_symm {N_t : ℕ}
    (Z₁ Z₂ : Matrix (Fin N_t) (Fin N_t) ℂ) :
    riemannianInner Z₁ Z₂ = riemannianInner Z₂ Z₁ := by
  simp only [riemannianInner_def]
  congr 1
  have hconj : (Z₂ᴴ * Z₁).trace = star (Z₁ᴴ * Z₂).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [hconj, Complex.star_def, Complex.conj_re]

/-- Nonnegativity of $\langle \mathbf{Z}, \mathbf{Z} \rangle_{\mathbf{\Phi}} \ge 0$. -/
theorem riemannianInner_self_nonneg {N_t : ℕ}
    (Z : Matrix (Fin N_t) (Fin N_t) ℂ) :
    0 ≤ riemannianInner Z Z := by
  rw [riemannianInner_def, Matrix.trace_mul_comm,
    re_trace_mul_conjTranspose_eq_frobenius_norm_sq]
  positivity

/-- Positive definiteness: $\langle \mathbf{Z}, \mathbf{Z} \rangle_{\mathbf{\Phi}} = 0$
if and only if $\mathbf{Z} = \mathbf{0}$. -/
theorem riemannianInner_self_eq_zero_iff {N_t : ℕ}
    (Z : Matrix (Fin N_t) (Fin N_t) ℂ) :
    riemannianInner Z Z = 0 ↔ Z = 0 := by
  rw [riemannianInner_def, Matrix.trace_mul_comm,
    re_trace_mul_conjTranspose_eq_frobenius_norm_sq]
  simp only [one_div, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or,
    sq_eq_zero_iff, norm_eq_zero]

/-- The Riemannian gradient on the unitary manifold at $\mathbf{\Phi}$ induced by the Euclidean
conjugate gradient $\mathbf{\Gamma}_{\mathbf{\Phi}} =
\frac{\partial \mathcal{I}}{\partial \mathbf{\Phi}^*}$ (Eq. (14)):
$$\nabla_{\mathbf{\Phi}^*}\mathcal{I} = \mathbf{\Gamma}_{\mathbf{\Phi}} -
\mathbf{\Phi}\mathbf{\Gamma}_{\mathbf{\Phi}}^H \mathbf{\Phi}.$$ -/
def riemannianGrad {N_t : ℕ}
    (Φ Γ : Matrix (Fin N_t) (Fin N_t) ℂ) : Matrix (Fin N_t) (Fin N_t) ℂ :=
  Γ - Φ * Γᴴ * Φ

/-- Definitional expansion of `riemannianGrad`. -/
theorem riemannianGrad_def {N_t : ℕ}
    (Φ Γ : Matrix (Fin N_t) (Fin N_t) ℂ) :
    riemannianGrad Φ Γ = Γ - Φ * Γᴴ * Φ := rfl

/-- **Tangency of the Riemannian gradient (Eq. (14))**: for every unitary
$\mathbf{\Phi} \in \mathrm{U}(N_t)$ and arbitrary Euclidean conjugate gradient $\mathbf{\Gamma}$,
$\nabla_{\mathbf{\Phi}^*}\mathcal{I} =
\mathbf{\Gamma} - \mathbf{\Phi}\mathbf{\Gamma}^H\mathbf{\Phi}$
lies in the tangent space $\mathcal{T}_{\mathbf{\Phi}}\mathcal{S}$. -/
theorem riemannianGrad_mem_stiefelTangentComplex {N_t : ℕ}
    {Φ : Matrix (Fin N_t) (Fin N_t) ℂ} (hΦ : Φ ∈ Matrix.unitaryGroup (Fin N_t) ℂ)
    (Γ : Matrix (Fin N_t) (Fin N_t) ℂ) :
    riemannianGrad Φ Γ ∈ stiefelTangentComplex Φ := by
  rw [mem_stiefelTangentComplex_iff, riemannianGrad_def]
  have hunit : Φᴴ * Φ = 1 := conjTranspose_mul_self_of_mem_unitaryGroup hΦ
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  rw [hunit, Matrix.mul_one, ← Matrix.mul_assoc Φᴴ Φ, hunit, Matrix.one_mul]
  abel

/-- **Riemannian gradient compatibility**: for every unitary $\mathbf{\Phi} \in \mathrm{U}(N_t)$,
every $\mathbf{\Gamma}$, and every tangent vector
$\mathbf{X} \in \mathcal{T}_{\mathbf{\Phi}}\mathcal{S}$,
$$\langle \mathbf{\Gamma} - \mathbf{\Phi}\mathbf{\Gamma}^H\mathbf{\Phi},\, \mathbf{X}
\rangle_{\mathbf{\Phi}} = \mathrm{Re}\,\mathrm{trace}(\mathbf{\Gamma}^H \mathbf{X}).$$ -/
theorem riemannianInner_riemannianGrad_eq {N_t : ℕ}
    {Φ : Matrix (Fin N_t) (Fin N_t) ℂ} (hΦ : Φ ∈ Matrix.unitaryGroup (Fin N_t) ℂ)
    (Γ : Matrix (Fin N_t) (Fin N_t) ℂ)
    {X : Matrix (Fin N_t) (Fin N_t) ℂ} (hX : X ∈ stiefelTangentComplex Φ) :
    riemannianInner (riemannianGrad Φ Γ) X = (Γᴴ * X).trace.re := by
  have hunit : Φ * Φᴴ = 1 := mul_conjTranspose_self_of_mem_unitaryGroup hΦ
  have htan : Φᴴ * X = -(Xᴴ * Φ) :=
    eq_neg_of_add_eq_zero_right (mem_stiefelTangentComplex_iff.mp hX)
  have hexpand :
      ((riemannianGrad Φ Γ)ᴴ * X).trace = (Γᴴ * X).trace + (Γ * Xᴴ).trace := by
    rw [riemannianGrad_def]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
    rw [htan, Matrix.mul_neg, Matrix.mul_neg, Matrix.trace_neg, sub_neg_eq_add]
    congr 1
    calc (Φᴴ * (Γ * (Xᴴ * Φ))).trace
        = ((Φᴴ * (Γ * Xᴴ)) * Φ).trace := by simp only [Matrix.mul_assoc]
      _ = (Φ * (Φᴴ * (Γ * Xᴴ))).trace := Matrix.trace_mul_comm _ _
      _ = ((Φ * Φᴴ) * (Γ * Xᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = (Γ * Xᴴ).trace := by rw [hunit, Matrix.one_mul]
  have hconj_tr : (Γ * Xᴴ).trace.re = (Γᴴ * X).trace.re := by
    have hstar : (Γ * Xᴴ).trace = star (Γᴴ * X).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
    rw [hstar, Complex.star_def, Complex.conj_re]
  rw [riemannianInner_def, hexpand, Complex.add_re, hconj_tr]
  ring

end UnitaryGeometry

/-! ### 2. Skew-Hermitian Generators and Geodesic Exponential Retraction -/

section GeodesicRetraction

/-- Skew-Hermitian rotation generator $\mathbf{R}_k =
\mathbf{\Gamma}_k \mathbf{\Phi}_k^H - \mathbf{\Phi}_k \mathbf{\Gamma}_k^H$
(Eq. (15) & Algorithm 2, Step 3). -/
def skewHermitianGenerator {N_t : ℕ}
    (Φ Γ : Matrix (Fin N_t) (Fin N_t) ℂ) : Matrix (Fin N_t) (Fin N_t) ℂ :=
  Γ * Φᴴ - Φ * Γᴴ

/-- Definitional expansion of `skewHermitianGenerator`. -/
theorem skewHermitianGenerator_def {N_t : ℕ}
    (Φ Γ : Matrix (Fin N_t) (Fin N_t) ℂ) :
    skewHermitianGenerator Φ Γ = Γ * Φᴴ - Φ * Γᴴ := rfl

/-- Right-multiplying the Riemannian gradient by $\mathbf{\Phi}^H$ yields the skew-Hermitian
generator $\mathbf{R}_k = \mathbf{\Gamma}\mathbf{\Phi}^H - \mathbf{\Phi}\mathbf{\Gamma}^H$
when $\mathbf{\Phi} \in \mathrm{U}(N_t)$ (Eq. (15)). -/
theorem riemannianGrad_mul_conjTranspose_eq {N_t : ℕ}
    {Φ : Matrix (Fin N_t) (Fin N_t) ℂ} (hΦ : Φ ∈ Matrix.unitaryGroup (Fin N_t) ℂ)
    (Γ : Matrix (Fin N_t) (Fin N_t) ℂ) :
    riemannianGrad Φ Γ * Φᴴ = skewHermitianGenerator Φ Γ := by
  rw [riemannianGrad_def, skewHermitianGenerator_def, Matrix.sub_mul, Matrix.mul_assoc,
    mul_conjTranspose_self_of_mem_unitaryGroup hΦ, Matrix.mul_one]

/-- Every `skewHermitianGenerator Φ Γ` is skew-Hermitian: $\mathbf{R}^H = -\mathbf{R}$. -/
theorem conjTranspose_skewHermitianGenerator {N_t : ℕ}
    (Φ Γ : Matrix (Fin N_t) (Fin N_t) ℂ) :
    (skewHermitianGenerator Φ Γ)ᴴ = -skewHermitianGenerator Φ Γ := by
  simp only [skewHermitianGenerator_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  abel

/-- **Matrix exponential of a skew-Hermitian generator is unitary**: for any skew-Hermitian
matrix $\mathbf{R}^H = -\mathbf{R}$ and any real step size $\mu \in \mathbb{R}$,
$\exp(\mu \mathbf{R}) \in \mathrm{U}(N_t)$. -/
theorem exp_smul_skewHermitian_mem_unitaryGroup {N_t : ℕ}
    {R : Matrix (Fin N_t) (Fin N_t) ℂ} (hR : Rᴴ = -R) (μ : ℝ) :
    exp ((μ : ℂ) • R) ∈ Matrix.unitaryGroup (Fin N_t) ℂ := by
  rw [← mem_unitarySet_iff_mem_unitaryGroup, unitarySet, Set.mem_ofPred_eq]
  have hconj : ((μ : ℂ) • R)ᴴ = -((μ : ℂ) • R) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hR, smul_neg]
  have hcomm : Commute ((μ : ℂ) • R) (-((μ : ℂ) • R)) := by
    simp [Commute, SemiconjBy]
  rw [← Matrix.exp_conjTranspose, hconj, ← Matrix.exp_add_of_commute _ _ hcomm,
    add_neg_cancel, exp_zero]

/-- Geodesic exponential update on the unitary manifold (Eq. (15) & Algorithm 2, Steps 4–5):
$\mathbf{\Phi}_{k+1} = \exp(\mu \mathbf{R}_k)\mathbf{\Phi}_k$. -/
noncomputable def unitaryExpStep {N_t : ℕ}
    (Φ Γ : Matrix (Fin N_t) (Fin N_t) ℂ) (μ : ℝ) : Matrix (Fin N_t) (Fin N_t) ℂ :=
  exp ((μ : ℂ) • skewHermitianGenerator Φ Γ) * Φ

/-- **Feasibility preservation of Algorithm 2**: if $\mathbf{\Phi}_k \in \mathrm{U}(N_t)$, then
$\mathbf{\Phi}_{k+1} = \exp(\mu \mathbf{R}_k)\mathbf{\Phi}_k \in \mathrm{U}(N_t)$ for every
step size $\mu \in \mathbb{R}$. -/
theorem unitaryExpStep_mem_unitaryGroup {N_t : ℕ}
    {Φ : Matrix (Fin N_t) (Fin N_t) ℂ} (hΦ : Φ ∈ Matrix.unitaryGroup (Fin N_t) ℂ)
    (Γ : Matrix (Fin N_t) (Fin N_t) ℂ) (μ : ℝ) :
    unitaryExpStep Φ Γ μ ∈ Matrix.unitaryGroup (Fin N_t) ℂ := by
  have hP : exp ((μ : ℂ) • skewHermitianGenerator Φ Γ) ∈ Matrix.unitaryGroup (Fin N_t) ℂ :=
    exp_smul_skewHermitian_mem_unitaryGroup (conjTranspose_skewHermitianGenerator Φ Γ) μ
  exact Submonoid.mul_mem _ hP hΦ

end GeodesicRetraction

/-! ### 3. Unitary Precoder Gradient $\partial \mathcal{I} / \partial \mathbf{\Phi}^*$ -/

section UnitaryGradient

/-- Matrix coefficient $d_{i,p}$ in the conjugate-gradient of mutual information with respect to
$\mathbf{\Phi}^*$ for general rectangular $\mathbf{\Sigma}_H \in \mathbb{C}^{N_r \times N_t}$
(generalizing Eq. (19b)):
$$d_{i,p} = \sigma^{-2}\left(\mathbf{\Sigma}_G^H \mathbf{\Sigma}_H^H \mathbf{\Sigma}_H
\mathbf{\Sigma}_G \mathbf{\Phi}\mathbf{\Delta}(\mathbf{x}_i - \mathbf{x}_p)
(\mathbf{x}_i - \mathbf{x}_p)^H \mathbf{\Delta}^H +
\mathbf{\Sigma}_G^H \mathbf{\Sigma}_H^H \mathbf{v}
(\mathbf{x}_i - \mathbf{x}_p)^H \mathbf{\Delta}^H\right).$$ -/
noncomputable def gradPhiCoeffD {N_r N_t : ℕ}
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) (x_i x_p : Fin N_t → ℂ) (v : Fin N_r → ℂ) :
    Matrix (Fin N_t) (Fin N_t) ℂ :=
  let z := Δ *ᵥ (x_i - x_p)
  let A := Sigma_H * Sigma_G
  let w := A *ᵥ (Φ *ᵥ z) + v
  (σ⁻¹ ^ 2 : ℂ) • Matrix.vecMulVec (Aᴴ *ᵥ w) (star z)

/-- Square commuting Hermitian specialization of $d_{i,p}$ written verbatim as in Eq. (19b):
$$\sigma^{-2}\left(\mathbf{\Sigma}_H^2 \mathbf{\Sigma}_G^2 \mathbf{\Phi}\mathbf{\Delta}
(\mathbf{x}_i - \mathbf{x}_p)(\mathbf{x}_i - \mathbf{x}_p)^H \mathbf{\Delta} +
\mathbf{\Sigma}_H \mathbf{\Sigma}_G \mathbf{v}
(\mathbf{x}_i - \mathbf{x}_p)^H \mathbf{\Delta}\right).$$ -/
noncomputable def gradPhiCoeffDSquare {N_t : ℕ}
    (Sigma_H Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) (x_i x_p : Fin N_t → ℂ) (v : Fin N_t → ℂ) :
    Matrix (Fin N_t) (Fin N_t) ℂ :=
  let dx := x_i - x_p
  (σ⁻¹ ^ 2 : ℂ) •
    (Matrix.vecMulVec ((Sigma_H ^ 2 * Sigma_G ^ 2) *ᵥ (Φ *ᵥ (Δ *ᵥ dx)))
        (star (Δ *ᵥ dx)) +
      Matrix.vecMulVec ((Sigma_H * Sigma_G) *ᵥ v) (star (Δ *ᵥ dx)))

/-- When $N_r = N_t$ and $\mathbf{\Sigma}_H, \mathbf{\Sigma}_G$ are commuting Hermitian
matrices (in particular, real diagonal singular-value matrices), `gradPhiCoeffD` agrees with
`gradPhiCoeffDSquare` (Eq. (19b)). -/
theorem gradPhiCoeffD_eq_square {N_t : ℕ}
    {Sigma_H Sigma_G : Matrix (Fin N_t) (Fin N_t) ℂ}
    (hH : Sigma_H.IsHermitian) (hG : Sigma_G.IsHermitian)
    (hcomm : Commute Sigma_H Sigma_G)
    (Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) (x_i x_p : Fin N_t → ℂ) (v : Fin N_t → ℂ) :
    gradPhiCoeffD Sigma_H Sigma_G Φ Δ σ x_i x_p v =
      gradPhiCoeffDSquare Sigma_H Sigma_G Φ Δ σ x_i x_p v := by
  have hAH : (Sigma_H * Sigma_G)ᴴ = Sigma_H * Sigma_G := by
    rw [Matrix.conjTranspose_mul, hG.eq, hH.eq, hcomm.eq]
  have hAA : (Sigma_H * Sigma_G) * (Sigma_H * Sigma_G) = Sigma_H ^ 2 * Sigma_G ^ 2 := by
    calc (Sigma_H * Sigma_G) * (Sigma_H * Sigma_G)
        = Sigma_H * (Sigma_G * Sigma_H) * Sigma_G := by simp only [Matrix.mul_assoc]
      _ = Sigma_H * (Sigma_H * Sigma_G) * Sigma_G := by rw [hcomm.eq]
      _ = Sigma_H ^ 2 * Sigma_G ^ 2 := by simp only [sq, Matrix.mul_assoc]
  simp only [gradPhiCoeffD, gradPhiCoeffDSquare, hAH, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  rw [← Matrix.mul_assoc (Sigma_H * Sigma_G), hAA, Matrix.add_vecMulVec, smul_add]

/-- Euclidean conjugate-gradient matrix
$\frac{\partial \mathcal{I}(\mathbf{x}; \bar{\mathbf{y}})}{\partial \mathbf{\Phi}^*}$
in nats (Eq. (19a)):
$$\sum_i p(\mathbf{x}_i)\,\mathbb{E}_{\mathbf{v}}\left[
\frac{\sum_q p(\mathbf{x}_q) e^{-b_{i,q}} d_{i,q}}{\sum_q p(\mathbf{x}_q) e^{-b_{i,q}}}
\right].$$ -/
noncomputable def gradPhiConj {L N_r N_t : ℕ}
    (p : PMF (Fin N_t → Fin L × Fin L))
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) : Matrix (Fin N_t) (Fin N_t) ℂ :=
  ∑ idx : Fin N_t → Fin L × Fin L,
    ((p idx).toReal : ℂ) •
      Matrix.of fun r s ↦
        ∫ v : Fin N_r → ℂ,
          complexGaussianPDF N_r σ v *
            (((∑ q : Fin N_t → Fin L × Fin L,
                ((p q).toReal *
                  Real.exp (-gradSigmaCoeffB Sigma_H Sigma_G Φ Δ σ
                    (mimoSymbol L N_t idx) (mimoSymbol L N_t q) v) : ℂ) *
                  gradPhiCoeffD Sigma_H Sigma_G Φ Δ σ
                    (mimoSymbol L N_t idx) (mimoSymbol L N_t q) v r s) /
              (∑ q : Fin N_t → Fin L × Fin L,
                ((p q).toReal *
                  Real.exp (-gradSigmaCoeffB Sigma_H Sigma_G Φ Δ σ
                    (mimoSymbol L N_t idx) (mimoSymbol L N_t q) v) : ℂ))))

private lemma trace_conjTranspose_vecMulVec_mul_phi {N_r N_t : ℕ}
    (A : Matrix (Fin N_r) (Fin N_t) ℂ)
    (δΦ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (z : Fin N_t → ℂ) (w : Fin N_r → ℂ) :
    ((Matrix.vecMulVec (Aᴴ *ᵥ w) (star z))ᴴ * δΦ).trace =
      ∑ j : Fin N_r, star (w j) * (A *ᵥ (δΦ *ᵥ z)) j := by
  let H : Fin N_r → Fin N_t → ℂ := A
  let D : Fin N_t → Fin N_t → ℂ := δΦ
  change ((Matrix.vecMulVec ((Matrix.of H)ᴴ *ᵥ w) (star z))ᴴ * Matrix.of D).trace =
    ∑ j : Fin N_r, star (w j) * (Matrix.of H *ᵥ (Matrix.of D *ᵥ z)) j
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.star_apply,
    star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  calc ∑ i, ∑ x, ∑ i_1, H i_1 x * star (w i_1) * z i * D x i
      = ∑ i, ∑ i_1, ∑ x, H i_1 x * star (w i_1) * z i * D x i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Finset.sum_comm
    _ = ∑ i_1, ∑ i, ∑ x, H i_1 x * star (w i_1) * z i * D x i :=
        Finset.sum_comm
    _ = ∑ i_1, ∑ x, ∑ i, H i_1 x * star (w i_1) * z i * D x i := by
        refine Finset.sum_congr rfl fun i_1 _ ↦ ?_
        exact Finset.sum_comm
    _ = ∑ x, ∑ x_1, ∑ i, star (w x) * (H x x_1 * (D x_1 i * z i)) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦
          Finset.sum_congr rfl fun b _ ↦ ?_
        ring

/-- **First-variation identity for $b_{i,p}$ with respect to $\mathbf{\Phi}$ (justifying
Eq. (19b))**: along any real perturbation $\mathbf{\Phi} + t\,\delta\mathbf{\Phi}$,
$$\left.\frac{d}{dt}\right|_{t=0} b_{i,p}(\mathbf{\Phi} + t\,\delta\mathbf{\Phi}) =
2\,\mathrm{Re}\,\mathrm{trace}(d_{i,p}^H \,\delta\mathbf{\Phi}).$$ -/
theorem hasDerivAt_gradPhiCoeffB {N_r N_t : ℕ}
    (Sigma_H : Matrix (Fin N_r) (Fin N_t) ℂ)
    (Sigma_G Φ δΦ Δ : Matrix (Fin N_t) (Fin N_t) ℂ)
    (σ : ℝ) (x_i x_p : Fin N_t → ℂ) (v : Fin N_r → ℂ) :
    HasDerivAt
      (fun t : ℝ ↦ gradSigmaCoeffB Sigma_H Sigma_G (Φ + (t : ℂ) • δΦ) Δ σ x_i x_p v)
      (2 * ((gradPhiCoeffD Sigma_H Sigma_G Φ Δ σ x_i x_p v)ᴴ * δΦ).trace.re) 0 := by
  set z := Δ *ᵥ (x_i - x_p)
  set A := Sigma_H * Sigma_G
  set w := A *ᵥ (Φ *ᵥ z) + v
  set dw := A *ᵥ (δΦ *ᵥ z)
  have hexpand : ∀ t : ℝ,
      gradSigmaCoeffB Sigma_H Sigma_G (Φ + (t : ℂ) • δΦ) Δ σ x_i x_p v =
      σ⁻¹ ^ 2 * (vecNormSq w + 2 * t * (∑ j : Fin N_r, (star (w j) * dw j).re) +
        t ^ 2 * vecNormSq dw) := fun t ↦ by
    have hvec :
        Sigma_H *ᵥ (Sigma_G *ᵥ ((Φ + (t : ℂ) • δΦ) *ᵥ z)) + v = w + (t : ℂ) • dw := by
      simp only [w, dw, A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      abel
    rw [gradSigmaCoeffB_def, hvec, vecNormSq_def]
    congr 1
    have hterm : ∀ j : Fin N_r,
        Complex.normSq (w j + (t : ℂ) * dw j) =
        Complex.normSq (w j) + 2 * t * (star (w j) * dw j).re + t ^ 2 * Complex.normSq (dw j) :=
      fun j ↦ by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, RCLike.star_def, Complex.conj_re,
          Complex.conj_im]
        ring
    simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hterm, Finset.sum_add_distrib,
      ← Finset.mul_sum, vecNormSq_def]
  have hpoly :
      HasDerivAt
        (fun t : ℝ ↦ σ⁻¹ ^ 2 * (vecNormSq w + 2 * t * (∑ j : Fin N_r, (star (w j) * dw j).re) +
          t ^ 2 * vecNormSq dw))
        (σ⁻¹ ^ 2 * (2 * (∑ j : Fin N_r, (star (w j) * dw j).re))) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id 0
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (0 : ℝ) ^ 1) 0 := hasDerivAt_pow 2 0
    convert ((hasDerivAt_const (0 : ℝ) (vecNormSq w)).add
      ((h1.const_mul 2).mul_const (∑ j : Fin N_r, (star (w j) * dw j).re))).add
      (h2.mul_const (vecNormSq dw)) |>.const_mul (σ⁻¹ ^ 2) using 1
    ring
  have htrace :
      2 * ((gradPhiCoeffD Sigma_H Sigma_G Φ Δ σ x_i x_p v)ᴴ * δΦ).trace.re =
      σ⁻¹ ^ 2 * (2 * (∑ j : Fin N_r, (star (w j) * dw j).re)) := by
    have hmat :
        ((gradPhiCoeffD Sigma_H Sigma_G Φ Δ σ x_i x_p v)ᴴ * δΦ).trace =
        ((σ⁻¹ ^ 2 : ℝ) : ℂ) * ∑ j : Fin N_r, star (w j) * dw j := by
      have hd : gradPhiCoeffD Sigma_H Sigma_G Φ Δ σ x_i x_p v =
          ((σ⁻¹ ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec (Aᴴ *ᵥ w) (star z) := by
        simp [gradPhiCoeffD, w, A, z]
      rw [hd, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul, trace_conjTranspose_vecMulVec_mul_phi]
      rfl
    rw [hmat, Complex.re_ofReal_mul, Complex.re_sum]
    ring
  rw [htrace]
  exact hpoly.congr_of_eventuallyEq (Filter.Eventually.of_forall hexpand)

end UnitaryGradient

end Papers.arxiv_2106_15836
