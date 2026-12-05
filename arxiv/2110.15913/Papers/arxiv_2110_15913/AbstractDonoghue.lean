module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Mateusz Piorkowski,
   Jonathan Stanfill, "The Jacobi operator and its Donoghue $m$-functions", arXiv:2110.15913,
   https://arxiv.org/abs/2110.15913, DOI: https://doi.org/10.1007/978-3-031-38020-4_7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.Deficiency
public import PaperLib.Analysis.UnboundedOperator.Sectorial
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic

import Mathlib.Analysis.Analytic.Constructions
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SpectralGap
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Abstract Donoghue $m$-Operators and Nevanlinna–Herglotz Spectral Representation

This module formalizes Section 1 of Gesztesy, Piorkowski, and Stanfill (`arXiv:2110.15913v1`),
developing the abstract operator-valued Donoghue $m$-function $M_{A,\mathcal{N}}^{Do}(z)$ under
standard Lean axioms for a self-adjoint operator $A$ in a complex Hilbert space $\mathcal{H}$ and a
closed subspace $\mathcal{N} \subseteq \mathcal{H}$ (in particular, a closed subspace of the
deficiency subspace $\mathcal{N}_i = \ker(\dot{A}^* - i I_{\mathcal{H}})$ of a densely defined
symmetric restriction $\dot{A} \subseteq A$), together with two operator-theoretic lemmas on
discrete eigenbasis spectra and the domain decomposition of the Krein–von Neumann extension used
in the singular Sturm–Liouville and Jacobi sections.

## Sign and inner-product conventions

* In `TauCeti`, `A.resolvent z` solves $z u - A u = y$, i.e., `A.resolvent z = (z I - A)⁻¹`. The
  paper's resolvent $(A - z I_{\mathcal{H}})^{-1}$ is therefore `- A.resolvent z`.
* Mathlib's complex inner product `⟪x, y⟫_ℂ` is conjugate-linear in `x` and linear in `y`, matching
  the paper's inner product $(\cdot, \cdot)_{\mathcal{H}}$.

## Main declarations

* `Papers.«arxiv-2110.15913».donoghueM`, `donoghueM_def`, `donoghueM_apply`,
  `donoghueMDeficiency`, `donoghueMDeficiency_def`, `donoghueMDeficiency_apply`:
  abstract Donoghue $m$-operator $M_{A,\mathcal{N}}^{Do}(z) \in \mathcal{B}(\mathcal{N})$ and its
  specialization to $\mathcal{N}_i = \ker(\dot{A}^* - i I_{\mathcal{H}})$.
* `Papers.«arxiv-2110.15913».donoghueM_apply_eq_proj_z_smul_add`, `donoghueM_I`,
  `donoghueM_neg_I`, `adjoint_donoghueM`, `analyticOnNhd_donoghueM`:
  first-line domain formula $P_{\mathcal{N}}(z A + I_{\mathcal{H}})(A - z I_{\mathcal{H}})^{-1}$,
  values $\pm i I_{\mathcal{N}}$ at $z = \pm i$, adjoint symmetry
  $M_{A,\mathcal{N}}^{Do}(z)^* = M_{A,\mathcal{N}}^{Do}(\overline{z})$, and operator-norm
  analyticity on $\mathbb{C} \setminus \mathbb{R}$.
* `Papers.«arxiv-2110.15913».opIm`, `opIm_def`, `opIm_apply`, `re_inner_opIm_self`,
  `im_inner_opIm_self`, `im_donoghueM_div_im_ge`:
  operator imaginary part $\mathrm{Im}(T) = (2i)^{-1}(T - T^*)$ and the strict
  Nevanlinna–Herglotz lower bound for
  $[\mathrm{Im}(z)]^{-1} \mathrm{Im}(M_{A,\mathcal{N}}^{Do}(z))$.
* `Papers.«arxiv-2110.15913».donoghueDiagMeasure`, `donoghueSpectralProj`,
  `donoghueSpectralSetOp`, `integrable_donoghueKernel_donoghueDiagMeasure`,
  `inner_donoghueM_eq_integral`, `polarized_donoghueM_eq_integral`,
  `integral_inv_one_add_sq_donoghueDiagMeasure`, `polarized_inv_one_add_sq_donoghueDiagMeasure`,
  `donoghueDiagMeasure_univ_eq_top`, `not_integrable_one_donoghueDiagMeasure`:
  spectral representation, normalization, and infinite total mass on nonzero deficiency vectors.
* `Papers.«arxiv-2110.15913».spectrum_eq_range_of_hilbertBasis`,
  `Papers.«arxiv-2110.15913».isKreinVonNeumannExtension_of_domain_eq_sup_ker`:
  spectrum and lower-bound characterization from a discrete Hilbert eigenbasis, and Krein–von
  Neumann identification from $\mathrm{dom}(A_K) = \mathrm{dom}(A) + \ker(A^*)$.

## Source correspondence

* Section 1 (`\lb{s1}`, lines 400–454 of `main.tex`):
  * Equation `(1.1)` (`\lb{1.1}`): `LinearPMap.deficiencyPlus`, `LinearPMap.isClosed_deficiencyPlus`
    (re-exposed via `completeSpace_deficiencyPlus` and `donoghueMDeficiency`).
  * Equations `(1.2)`–`(1.3)` (`\lb{1.2}`, `\lb{1.3}`): `donoghueM`, `donoghueMDeficiency`,
    `donoghueM_apply_eq_proj_z_smul_add`, `donoghueM_I`, `donoghueM_neg_I`, `adjoint_donoghueM`,
    `analyticOnNhd_donoghueM`.
  * Equation `(1.4)` (`\lb{1.4}`): `opIm`, `im_donoghueM_div_im_ge`.
  * Equations `(1.5)`–`(1.6)` (`\lb{1.5}`, `\lb{1.6}`): `donoghueDiagMeasure`,
    `donoghueSpectralProj`, `donoghueSpectralSetOp`, `inner_donoghueM_eq_integral`,
    `polarized_donoghueM_eq_integral`.
  * Equation `(1.7)` (`\lb{1.7}`): `integral_inv_one_add_sq_donoghueDiagMeasure`,
    `polarized_inv_one_add_sq_donoghueDiagMeasure`.
  * Equation `(1.8)` (`\lb{1.8}`): `donoghueDiagMeasure_univ_eq_top`,
    `not_integrable_one_donoghueDiagMeasure`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal

namespace Papers.arxiv_2110_15913

/-! ### 1. Abstract Donoghue $m$-Operator -/

section DonoghueOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The abstract Donoghue $m$-operator $M_{A, N}^{Do}(z) \in \mathcal{B}(N)$ associated with a
partial linear operator `A` in a complex Hilbert space `H` and a complete subspace `N` of `H`,
defined by $z I_N + (z^2 + 1) P_N (A - z I_H)^{-1} P_N|_N$. Because `A.resolvent z` in `TauCeti`
represents $(z I_H - A)^{-1}$, the operator $(A - z I_H)^{-1}$ is `- A.resolvent z`. -/
def donoghueM (A : H →ₗ.[ℂ] H) (N : Submodule ℂ H) [CompleteSpace N] (z : ℂ) : N →L[ℂ] N :=
  z • ContinuousLinearMap.id ℂ N +
    (z ^ 2 + 1) • (N.orthogonalProjectionOnto.comp ((-A.resolvent z).comp N.subtypeL))

/-- Definitional unfolding of `donoghueM`. -/
theorem donoghueM_def (A : H →ₗ.[ℂ] H) (N : Submodule ℂ H) [CompleteSpace N] (z : ℂ) :
    donoghueM A N z =
      z • ContinuousLinearMap.id ℂ N +
        (z ^ 2 + 1) • (N.orthogonalProjectionOnto.comp ((-A.resolvent z).comp N.subtypeL)) := by
  rfl

/-- Pointwise action of `donoghueM` on `ξ : N`. -/
@[simp, grind =]
theorem donoghueM_apply (A : H →ₗ.[ℂ] H) (N : Submodule ℂ H) [CompleteSpace N] (z : ℂ) (ξ : N) :
    donoghueM A N z ξ =
      z • ξ - (z ^ 2 + 1) • N.orthogonalProjectionOnto (A.resolvent z (ξ : H)) := by
  rw [donoghueM_def]
  simp [sub_eq_add_neg]

/-- Inner product of `ξ : N` with `donoghueM A N z η` in ambient Hilbert-space coordinates. -/
theorem inner_donoghueM_apply (A : H →ₗ.[ℂ] H) (N : Submodule ℂ H) [CompleteSpace N]
    (z : ℂ) (ξ η : N) :
    ⟪ξ, donoghueM A N z η⟫_ℂ =
      z * ⟪(ξ : H), (η : H)⟫_ℂ - (z ^ 2 + 1) * ⟪(ξ : H), A.resolvent z (η : H)⟫_ℂ := by
  rw [donoghueM_apply, inner_sub_right, inner_smul_right, inner_smul_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rfl

/-- Evaluation of the Donoghue $m$-operator at $z = i$: $M_{A,N}^{Do}(i) = i I_N$. -/
@[simp, grind =]
theorem donoghueM_I (A : H →ₗ.[ℂ] H) (N : Submodule ℂ H) [CompleteSpace N] :
    donoghueM A N I = I • ContinuousLinearMap.id ℂ N := by
  ext ξ
  simp [donoghueM_apply, Complex.I_sq]

/-- Evaluation of the Donoghue $m$-operator at $z = -i$: $M_{A,N}^{Do}(-i) = -i I_N$. -/
@[simp, grind =]
theorem donoghueM_neg_I (A : H →ₗ.[ℂ] H) (N : Submodule ℂ H) [CompleteSpace N] :
    donoghueM A N (-I) = (-I) • ContinuousLinearMap.id ℂ N := by
  ext ξ
  simp [donoghueM_apply, Complex.I_sq]

variable [CompleteSpace H]

/-- Completeness of the positive deficiency subspace $\mathcal{N}_i = \ker(\dot{A}^* - i I_H)$ of a
densely defined partial linear operator `dotA`. -/
theorem completeSpace_deficiencyPlus {dotA : H →ₗ.[ℂ] H} (hd : Dense (dotA.domain : Set H)) :
    CompleteSpace dotA.deficiencyPlus :=
  (LinearPMap.isClosed_deficiencyPlus hd).completeSpace_coe

/-- Specialization of the Donoghue $m$-operator to the positive deficiency subspace
$\mathcal{N}_i = \ker(\dot{A}^* - i I_H)$ of a densely defined operator `dotA`. -/
def donoghueMDeficiency (A dotA : H →ₗ.[ℂ] H) (hd : Dense (dotA.domain : Set H)) (z : ℂ) :
    dotA.deficiencyPlus →L[ℂ] dotA.deficiencyPlus :=
  let _ : CompleteSpace dotA.deficiencyPlus := completeSpace_deficiencyPlus hd
  donoghueM A dotA.deficiencyPlus z

/-- Definitional unfolding of `donoghueMDeficiency`. -/
theorem donoghueMDeficiency_def (A dotA : H →ₗ.[ℂ] H) (hd : Dense (dotA.domain : Set H))
    (z : ℂ) :
    donoghueMDeficiency A dotA hd z =
      (let _ : CompleteSpace dotA.deficiencyPlus := completeSpace_deficiencyPlus hd
       donoghueM A dotA.deficiencyPlus z) := by
  rfl

/-- Pointwise evaluation of `donoghueMDeficiency`. -/
@[simp, grind =]
theorem donoghueMDeficiency_apply (A dotA : H →ₗ.[ℂ] H) (hd : Dense (dotA.domain : Set H))
    (z : ℂ) (ξ : dotA.deficiencyPlus) :
    donoghueMDeficiency A dotA hd z ξ =
      (let _ : CompleteSpace dotA.deficiencyPlus := completeSpace_deficiencyPlus hd
       z • ξ - (z ^ 2 + 1) •
         dotA.deficiencyPlus.orthogonalProjectionOnto (A.resolvent z (ξ : H))) := by
  let _ : CompleteSpace dotA.deficiencyPlus := completeSpace_deficiencyPlus hd
  exact donoghueM_apply A dotA.deficiencyPlus z ξ

/-- Unbounded domain formula for the Donoghue $m$-operator: for nonreal $z$ and $\xi \in N$,
setting $u = (A - z I_H)^{-1} \xi = - (z I_H - A)^{-1} \xi \in \mathrm{dom}(A)$, one has
$A u - z u = \xi$ and $M_{A,N}^{Do}(z) \xi = P_N (z A u + u)$. -/
theorem donoghueM_apply_eq_proj_z_smul_add {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (N : Submodule ℂ H) [CompleteSpace N] {z : ℂ} (hz : z.im ≠ 0) (ξ : N) :
    let hres : z ∈ A.resolventSet := hA.mem_resolventSet_of_im_ne_zero hz
    let u : A.domain := -⟨A.resolvent z (ξ : H), A.resolvent_mem_domain hres (ξ : H)⟩
    A u - z • (u : H) = (ξ : H) ∧
      donoghueM A N z ξ = N.orthogonalProjectionOnto (z • A u + (u : H)) := by
  intro hres u
  let r : A.domain := ⟨A.resolvent z (ξ : H), A.resolvent_mem_domain hres (ξ : H)⟩
  have hr : z • (r : H) - A r = (ξ : H) := A.smul_sub_apply_resolvent hres (ξ : H)
  have hAu : A u = -A r := LinearPMap.map_neg A r
  have hu_coe : (u : H) = -(r : H) := rfl
  have h1 : A u - z • (u : H) = (ξ : H) := by
    rw [hAu, hu_coe, smul_neg, ← hr]
    abel
  refine ⟨h1, ?_⟩
  have hAu_eq : A u = z • (u : H) + (ξ : H) := eq_add_of_sub_eq' h1
  have hcomb : z • A u + (u : H) = z • (ξ : H) - (z ^ 2 + 1) • (r : H) := by
    rw [hAu_eq, hu_coe]
    module
  rw [hcomb, map_sub, map_smul, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact donoghueM_apply A N z ξ

/-- **Adjoint symmetry of the Donoghue $m$-operator.** For a self-adjoint operator $A$ and
$z \in \mathbb{C} \setminus \mathbb{R}$, $(M_{A,N}^{Do}(z))^* = M_{A,N}^{Do}(\overline{z})$. -/
theorem adjoint_donoghueM {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (N : Submodule ℂ H) [CompleteSpace N] {z : ℂ} (hz : z.im ≠ 0) :
    (donoghueM A N z).adjoint = donoghueM A N (conj z) := by
  have hres : z ∈ A.resolventSet := hA.mem_resolventSet_of_im_ne_zero hz
  refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (donoghueM A N z ξ) η,
    inner_donoghueM_apply, inner_donoghueM_apply]
  simp only [map_sub, map_mul, _root_.map_add, map_pow, map_one, inner_conj_symm]
  congr 2
  rw [← hA.adjoint_resolvent hres, ContinuousLinearMap.adjoint_inner_right]

/-- **Analyticity of the Donoghue $m$-operator.** For a self-adjoint operator $A$ and a complete
subspace $N \subseteq H$, $z \mapsto M_{A,N}^{Do}(z)$ is analytic in operator norm on the nonreal
complex plane $\mathbb{C} \setminus \mathbb{R}$. -/
theorem analyticOnNhd_donoghueM {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (N : Submodule ℂ H) [CompleteSpace N] :
    AnalyticOnNhd ℂ (donoghueM A N) {z : ℂ | z.im ≠ 0} := by
  intro z₀ hz₀
  have hres₀ : z₀ ∈ A.resolventSet := hA.mem_resolventSet_of_im_ne_zero hz₀
  have hAnalyticRes : AnalyticAt ℂ A.resolvent z₀ := TauCeti.LinearPMap.analyticAt_resolvent hres₀
  let L : (H →L[ℂ] H) →L[ℂ] (N →L[ℂ] N) :=
    (N.orthogonalProjectionOnto.compL ℂ N H N).comp
      ((ContinuousLinearMap.compL ℂ N H H).flip N.subtypeL)
  have hComp : AnalyticAt ℂ (fun z : ℂ ↦ N.orthogonalProjectionOnto.comp
      ((-A.resolvent z).comp N.subtypeL)) z₀ := by
    have hEq : (fun z : ℂ ↦ N.orthogonalProjectionOnto.comp ((-A.resolvent z).comp N.subtypeL)) =
        fun z : ℂ ↦ -L (A.resolvent z) := by
      ext z ξ
      simp [L]
    rw [hEq]
    exact (L.analyticAt _).comp hAnalyticRes |>.neg
  have hId : AnalyticAt ℂ (fun z : ℂ ↦ z • ContinuousLinearMap.id ℂ N) z₀ :=
    analyticAt_id.smul analyticAt_const
  have hPoly : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2 + (1 : ℂ)) z₀ :=
    (analyticAt_id.pow 2).add analyticAt_const
  exact hId.add (hPoly.smul hComp)

end DonoghueOperator

/-! ### 2. Operator Imaginary Part -/

section OpIm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The imaginary part $\mathrm{Im}(T) = (2i)^{-1}(T - T^*)$ of a bounded linear operator `T` on a
complex Hilbert space. -/
def opIm (T : E →L[ℂ] E) : E →L[ℂ] E :=
  (2 * I)⁻¹ • (T - T.adjoint)

/-- Definitional unfolding of `opIm`. -/
theorem opIm_def (T : E →L[ℂ] E) : opIm T = (2 * I)⁻¹ • (T - T.adjoint) := by
  rfl

/-- Pointwise evaluation of `opIm`. -/
@[simp, grind =]
theorem opIm_apply (T : E →L[ℂ] E) (x : E) : opIm T x = (2 * I)⁻¹ • (T x - T.adjoint x) := by
  rfl

/-- The operator imaginary part `opIm T` is self-adjoint. -/
theorem isSelfAdjoint_opIm (T : E →L[ℂ] E) : IsSelfAdjoint (opIm T) := by
  rw [_root_.isSelfAdjoint_iff, opIm_def, star_smul, star_sub]
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint,
    RCLike.star_def]
  have hconj : conj ((2 * I)⁻¹) = -(2 * I)⁻¹ := by
    rw [map_inv₀, map_mul, Complex.conj_ofNat, Complex.conj_I, mul_neg, inv_neg]
  rw [hconj, neg_smul, ← smul_neg, neg_sub]

/-- Quadratic-form identity for `opIm`: `⟪x, opIm T x⟫_ℂ = ((⟪x, T x⟫_ℂ).im : ℂ)`. -/
theorem inner_opIm_self (T : E →L[ℂ] E) (x : E) :
    ⟪x, opIm T x⟫_ℂ = ((⟪x, T x⟫_ℂ).im : ℂ) := by
  have hadj : ⟪x, T.adjoint x⟫_ℂ = conj ⟪x, T x⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
  rw [opIm_apply, inner_smul_right, inner_sub_right, hadj]
  set w : ℂ := ⟪x, T x⟫_ℂ
  have hsub : w - conj w = 2 * I * (w.im : ℂ) := by
    apply Complex.ext
    · simp
    · simp; ring
  rw [hsub]
  field_simp [Complex.I_ne_zero]

/-- Real part of the quadratic form of `opIm T`: `(⟪x, opIm T x⟫_ℂ).re = (⟪x, T x⟫_ℂ).im`. -/
@[grind =]
theorem re_inner_opIm_self (T : E →L[ℂ] E) (x : E) :
    (⟪x, opIm T x⟫_ℂ).re = (⟪x, T x⟫_ℂ).im := by
  rw [inner_opIm_self, Complex.ofReal_re]

/-- Imaginary part of the quadratic form of `opIm T` vanishes. -/
@[grind =]
theorem im_inner_opIm_self (T : E →L[ℂ] E) (x : E) :
    (⟪x, opIm T x⟫_ℂ).im = 0 := by
  rw [inner_opIm_self, Complex.ofReal_im]

end OpIm

/-! ### 3. Spectral Representation and Nevanlinna–Herglotz Properties -/

section SpectralRepresentation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Diagonal scalar Donoghue spectral measure $d(\xi, \Omega_{A,N}^{Do}(\lambda) \xi)_N =
(\lambda^2 + 1)\, d(E_A(\lambda) \xi, \xi)_H$ associated with a self-adjoint operator `A`, a
subspace `N`, and a vector `ξ : N`. -/
def donoghueDiagMeasure (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (N : Submodule ℂ H) (ξ : N) :
    Measure ℝ :=
  ((A.realSpectralPVM hA).diag (ξ : H)).withDensity fun lam : ℝ ↦ ENNReal.ofReal (lam ^ 2 + 1)

/-- Definitional unfolding of `donoghueDiagMeasure`. -/
theorem donoghueDiagMeasure_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (N : Submodule ℂ H)
    (ξ : N) :
    donoghueDiagMeasure A hA N ξ =
      ((A.realSpectralPVM hA).diag (ξ : H)).withDensity
        fun lam : ℝ ↦ ENNReal.ofReal (lam ^ 2 + 1) := by
  rfl

/-- Compressed right-continuous spectral projection $P_N E_A((-\infty, \lambda]) P_N|_N$ on `N`. -/
def donoghueSpectralProj (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (N : Submodule ℂ H) [CompleteSpace N] (lam : ℝ) : N →L[ℂ] N :=
  N.orthogonalProjectionOnto.comp
    (((A.realSpectralPVM hA).proj (Iic lam) measurableSet_Iic).comp N.subtypeL)

/-- Definitional unfolding of `donoghueSpectralProj`. -/
theorem donoghueSpectralProj_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (N : Submodule ℂ H) [CompleteSpace N] (lam : ℝ) :
    donoghueSpectralProj A hA N lam =
      N.orthogonalProjectionOnto.comp
        (((A.realSpectralPVM hA).proj (Iic lam) measurableSet_Iic).comp N.subtypeL) := by
  rfl

/-- Diagonal matrix element of `donoghueSpectralProj` equals the spectral distribution function of
`(A.realSpectralPVM hA).diag ξ` on $(-\infty, \lambda]$. -/
theorem inner_donoghueSpectralProj_self (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (N : Submodule ℂ H) [CompleteSpace N] (lam : ℝ) (ξ : N) :
    ⟪ξ, donoghueSpectralProj A hA N lam ξ⟫_ℂ =
      ((((A.realSpectralPVM hA).diag (ξ : H)) (Iic lam)).toReal : ℂ) := by
  rw [donoghueSpectralProj_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact (A.realSpectralPVM hA).inner_proj (Iic lam) measurableSet_Iic (ξ : H)

/-- Bounded-set operator Donoghue spectral measure $\Omega_{A,N}^{Do}(B) =
P_N \big(\int_B (\lambda^2 + 1)\, dE_A(\lambda)\big) P_N|_N \in \mathcal{B}(N)$ defined for any
bounded measurable subset $B \subseteq \mathbb{R}$. -/
def donoghueSpectralSetOp (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (N : Submodule ℂ H) [CompleteSpace N] (B : Set ℝ) (hB : MeasurableSet B)
    (hbdd : Bornology.IsBounded B) : N →L[ℂ] N :=
  let R : ℝ := (hbdd.subset_closedBall (0 : ℝ)).choose
  let hR : B ⊆ Metric.closedBall (0 : ℝ) R := (hbdd.subset_closedBall (0 : ℝ)).choose_spec
  let M : ℝ := max R 0
  let sym : TauCeti.BoundedBorelFunction ℝ :=
    TauCeti.BoundedBorelFunction.ofFunction
      (B.indicator fun lam : ℝ ↦ ((lam ^ 2 + 1 : ℝ) : ℂ))
      ((by fun_prop : Measurable fun lam : ℝ ↦ ((lam ^ 2 + 1 : ℝ) : ℂ)).indicator hB)
      ⟨M ^ 2 + 1, by positivity, fun lam ↦ by
        by_cases hmem : lam ∈ B
        · rw [Set.indicator_of_mem hmem, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have h1 : |lam| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hmem
          have h2 : |lam| ≤ M := h1.trans (le_max_left R 0)
          have hsq : lam ^ 2 ≤ M ^ 2 := by
            rw [← sq_abs lam]
            exact pow_le_pow_left₀ (abs_nonneg lam) h2 2
          linarith
        · rw [Set.indicator_of_notMem hmem, norm_zero]
          positivity⟩
  N.orthogonalProjectionOnto.comp (((A.realSpectralPVM hA).integral sym).comp N.subtypeL)

/-- Compatibility between the operator-valued Donoghue spectral measure `donoghueSpectralSetOp` on
bounded measurable sets $B \subseteq \mathbb{R}$ and the scalar measure `donoghueDiagMeasure`:
`⟪ξ, donoghueSpectralSetOp A hA N B hB hbdd ξ⟫_ℂ = ((donoghueDiagMeasure A hA N ξ B).toReal : ℂ)`.
-/
theorem inner_donoghueSpectralSetOp_self (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (N : Submodule ℂ H) [CompleteSpace N] {B : Set ℝ} (hB : MeasurableSet B)
    (hbdd : Bornology.IsBounded B) (ξ : N) :
    ⟪ξ, donoghueSpectralSetOp A hA N B hB hbdd ξ⟫_ℂ =
      (((donoghueDiagMeasure A hA N ξ) B).toReal : ℂ) := by
  dsimp only [donoghueSpectralSetOp]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, Submodule.subtypeL_apply,
    ← (A.realSpectralPVM hA).integral_polarizedComplexMeasure_eq_inner_integral,
    TauCeti.ProjValMeasure.integral_polarizedComplexMeasure_self]
  set μ := (A.realSpectralPVM hA).diag (ξ : H)
  have hcongr : (∫ lam : ℝ, B.indicator (fun t : ℝ ↦ ((t ^ 2 + 1 : ℝ) : ℂ)) lam ∂μ) =
      ((∫ lam : ℝ, B.indicator (fun t : ℝ ↦ t ^ 2 + 1) lam ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1 with lam
    by_cases hmem : lam ∈ B <;> simp [hmem]
  have hf_meas : Measurable (B.indicator fun t : ℝ ↦ t ^ 2 + 1) :=
    (by fun_prop : Measurable fun t : ℝ ↦ t ^ 2 + 1).indicator hB
  have hreal : ∫ lam : ℝ, B.indicator (fun t : ℝ ↦ t ^ 2 + 1) lam ∂μ =
      ((donoghueDiagMeasure A hA N ξ) B).toReal := by
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun lam ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) lam)
      hf_meas.aestronglyMeasurable, donoghueDiagMeasure_def, withDensity_apply _ hB,
      ← lintegral_indicator hB]
    congr 1
    exact lintegral_congr fun lam ↦ by
      by_cases hmem : lam ∈ B <;> simp [hmem]
  simpa only [TauCeti.BoundedBorelFunction.ofFunction_apply, hreal] using hcongr

private def donoghueKernel (z : ℂ) (lam : ℝ) : ℂ :=
  ((lam : ℂ) - z)⁻¹ - (lam : ℂ) / ((lam : ℂ) ^ 2 + 1)

private lemma ofReal_sq_add_one_ne_zero (lam : ℝ) : (lam : ℂ) ^ 2 + 1 ≠ 0 := by
  exact_mod_cast (show lam ^ 2 + 1 ≠ 0 by positivity)

private lemma ofReal_sub_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) (lam : ℝ) :
    (lam : ℂ) - z ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_eq_zero, Complex.zero_im] at him
  exact hz him

private lemma donoghueKernel_mul_sq_add_one {z : ℂ} (hz : z.im ≠ 0) (lam : ℝ) :
    (((lam ^ 2 + 1 : ℝ) : ℂ)) * donoghueKernel z lam =
      z - (z ^ 2 + 1) * (z - (lam : ℂ))⁻¹ := by
  dsimp only [donoghueKernel]
  have h1 : (lam : ℂ) ^ 2 + 1 ≠ 0 := ofReal_sq_add_one_ne_zero lam
  have h2 : (lam : ℂ) - z ≠ 0 := ofReal_sub_ne_zero_of_im_ne_zero hz lam
  have h3 : z - (lam : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h2))
  push_cast
  field_simp [h1, h2, h3]
  ring

private lemma norm_mul_donoghueKernel_le {z : ℂ} (hz : z.im ≠ 0) (lam : ℝ) :
    ‖(((lam ^ 2 + 1 : ℝ) : ℂ)) * donoghueKernel z lam‖ ≤
      ‖z‖ + ‖z ^ 2 + 1‖ * |z.im|⁻¹ := by
  rw [donoghueKernel_mul_sq_add_one hz lam]
  calc ‖z - (z ^ 2 + 1) * (z - (lam : ℂ))⁻¹‖
      ≤ ‖z‖ + ‖(z ^ 2 + 1) * (z - (lam : ℂ))⁻¹‖ := norm_sub_le _ _
    _ = ‖z‖ + ‖z ^ 2 + 1‖ * ‖(z - (lam : ℂ))⁻¹‖ := by rw [norm_mul]
    _ ≤ ‖z‖ + ‖z ^ 2 + 1‖ * |z.im|⁻¹ := by
        gcongr
        rw [norm_inv]
        refine inv_anti₀ (abs_pos.mpr hz) ?_
        simpa using Complex.abs_im_le_norm (z - (lam : ℂ))

private lemma continuous_donoghueKernel {z : ℂ} (hz : z.im ≠ 0) :
    Continuous (donoghueKernel z) := by
  unfold donoghueKernel
  refine Continuous.sub ?_ ?_
  · exact (Complex.continuous_ofReal.sub continuous_const).inv₀
      (ofReal_sub_ne_zero_of_im_ne_zero hz)
  · exact Complex.continuous_ofReal.div
      ((Complex.continuous_ofReal.pow 2).add continuous_const) ofReal_sq_add_one_ne_zero

/-- **Integrability of the Nevanlinna–Herglotz kernel against the Donoghue measure.** For a
self-adjoint operator $A$, $z \in \mathbb{C} \setminus \mathbb{R}$, and $\xi \in N$, the kernel
$\lambda \mapsto (\lambda - z)^{-1} - \lambda / (\lambda^2 + 1)$ is Bochner integrable with respect
to `donoghueDiagMeasure A hA N ξ`. -/
theorem integrable_donoghueKernel_donoghueDiagMeasure {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (N : Submodule ℂ H) {z : ℂ} (hz : z.im ≠ 0) (ξ : N) :
    Integrable (fun lam : ℝ ↦ ((lam : ℂ) - z)⁻¹ - (lam : ℂ) / ((lam : ℂ) ^ 2 + 1))
      (donoghueDiagMeasure A hA N ξ) := by
  set μ := (A.realSpectralPVM hA).diag (ξ : H)
  have hf_meas : Measurable fun lam : ℝ ↦ ENNReal.ofReal (lam ^ 2 + 1) := by fun_prop
  have hf_lt : ∀ᵐ lam : ℝ ∂μ, ENNReal.ofReal (lam ^ 2 + 1) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  change Integrable (donoghueKernel z) (μ.withDensity fun lam : ℝ ↦ ENNReal.ofReal (lam ^ 2 + 1))
  rw [integrable_withDensity_iff_integrable_smul' hf_meas hf_lt]
  refine Integrable.of_bound
    (((by fun_prop : Continuous fun lam : ℝ ↦ lam ^ 2 + 1).smul
      (continuous_donoghueKernel hz)).aestronglyMeasurable.congr
      (Eventually.of_forall fun lam ↦ by
        simp [ENNReal.toReal_ofReal (show 0 ≤ lam ^ 2 + 1 by positivity)]))
    (‖z‖ + ‖z ^ 2 + 1‖ * |z.im|⁻¹) (Eventually.of_forall fun lam ↦ ?_)
  rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  exact norm_mul_donoghueKernel_le hz lam

/-- **Nevanlinna–Herglotz integral representation of the Donoghue $m$-operator (diagonal form).**
For a self-adjoint operator $A$, a complete subspace $N \subseteq H$, $z \in \mathbb{C} \setminus
\mathbb{R}$, and $\xi \in N$,
$$\langle \xi, M_{A,N}^{Do}(z) \xi \rangle_N
  = \int_{\mathbb{R}} \left(\frac{1}{\lambda - z} - \frac{\lambda}{\lambda^2 + 1}\right)
    d\Omega_{A,N,\xi}^{Do}(\lambda).$$ -/
theorem inner_donoghueM_eq_integral {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (N : Submodule ℂ H) [CompleteSpace N] {z : ℂ} (hz : z.im ≠ 0) (ξ : N) :
    ⟪ξ, donoghueM A N z ξ⟫_ℂ =
      ∫ lam : ℝ, (((lam : ℂ) - z)⁻¹ - (lam : ℂ) / ((lam : ℂ) ^ 2 + 1))
        ∂(donoghueDiagMeasure A hA N ξ) := by
  set P := A.realSpectralPVM hA
  set μ := P.diag (ξ : H)
  have hf_meas : Measurable fun lam : ℝ ↦ ENNReal.ofReal (lam ^ 2 + 1) := by fun_prop
  have hf_lt : ∀ᵐ lam : ℝ ∂μ, ENNReal.ofReal (lam ^ 2 + 1) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  change ⟪ξ, donoghueM A N z ξ⟫_ℂ =
    ∫ lam : ℝ, donoghueKernel z lam ∂(μ.withDensity fun lam : ℝ ↦ ENNReal.ofReal (lam ^ 2 + 1))
  rw [integral_withDensity_eq_integral_toReal_smul hf_meas hf_lt]
  have hcongr : (fun lam : ℝ ↦ (ENNReal.ofReal (lam ^ 2 + 1)).toReal • donoghueKernel z lam) =
      fun lam : ℝ ↦ z - (z ^ 2 + 1) * (z - (lam : ℂ))⁻¹ := by
    ext lam
    rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul,
      donoghueKernel_mul_sq_add_one hz lam]
  rw [hcongr]
  have hr_int : Integrable (fun lam : ℝ ↦ (z - (lam : ℂ))⁻¹) μ := by
    refine Integrable.of_bound
      ((continuous_const.sub Complex.continuous_ofReal).inv₀ fun lam h0 ↦
        hz (by simpa using congrArg Complex.im h0)).aestronglyMeasurable
      |z.im|⁻¹ (Eventually.of_forall fun lam ↦ ?_)
    rw [norm_inv]
    refine inv_anti₀ (abs_pos.mpr hz) ?_
    simpa using Complex.abs_im_le_norm (z - (lam : ℂ))
  rw [integral_sub (integrable_const z) (hr_int.const_mul (z ^ 2 + 1)),
    integral_const, integral_const_mul, Complex.real_smul, P.diag_real_univ, Complex.ofReal_pow]
  have hres : ⟪(ξ : H), A.resolvent z (ξ : H)⟫_ℂ = ∫ lam : ℝ, (z - (lam : ℂ))⁻¹ ∂μ := by
    rw [A.resolvent_eq_integral_realSpectralPVM hA hz,
      ← P.integral_polarizedComplexMeasure_eq_inner_integral,
      P.integral_polarizedComplexMeasure_self]
    exact integral_congr_ae (Eventually.of_forall fun lam ↦
      TauCeti.ProjValMeasure.resolventSymbol_apply z hz lam)
  rw [inner_donoghueM_apply, inner_self_eq_norm_sq_to_K, hres]
  change z * ((‖(ξ : H)‖ : ℂ) ^ 2) - (z ^ 2 + 1) * ∫ a : ℝ, (z - (a : ℂ))⁻¹ ∂μ =
    ((‖(ξ : H)‖ : ℂ) ^ 2) * z - (z ^ 2 + 1) * ∫ a : ℝ, (z - (a : ℂ))⁻¹ ∂μ
  ring

/-- **Polarized spectral representation uniquely characterizing $M_{A,N}^{Do}(z)$.** For a
self-adjoint operator $A$, a complete subspace $N \subseteq H$, $z \in \mathbb{C} \setminus
\mathbb{R}$, and $\xi, \eta \in N$, $\langle \xi, M_{A,N}^{Do}(z) \eta \rangle_N$ is given by
integrating $(\lambda^2 + 1)\big((\lambda - z)^{-1} - \lambda / (\lambda^2 + 1)\big)$ against the
polarized spectral measure $\mu_{\xi, \eta}$ of $A$, and this uniquely determines $M_{A,N}^{Do}(z)$
in $\mathcal{B}(N)$. -/
theorem polarized_donoghueM_eq_integral {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (N : Submodule ℂ H) [CompleteSpace N] {z : ℂ} (hz : z.im ≠ 0) (ξ η : N) :
    ⟪ξ, donoghueM A N z η⟫_ℂ =
      ∫ᵛ lam : ℝ, (((lam ^ 2 + 1 : ℝ) : ℂ)) *
          (((lam : ℂ) - z)⁻¹ - (lam : ℂ) / ((lam : ℂ) ^ 2 + 1))
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          (A.realSpectralPVM hA).polarizedComplexMeasure (ξ : H) (η : H)] := by
  set P := A.realSpectralPVM hA
  let sym : TauCeti.BoundedBorelFunction ℝ :=
    algebraMap ℂ _ z - (z ^ 2 + 1) • TauCeti.ProjValMeasure.resolventSymbol z hz
  have hsym_eq : (fun lam : ℝ ↦ (((lam ^ 2 + 1 : ℝ) : ℂ)) *
      (((lam : ℂ) - z)⁻¹ - (lam : ℂ) / ((lam : ℂ) ^ 2 + 1))) = ⇑sym := by
    ext lam
    have h1 := donoghueKernel_mul_sq_add_one hz lam
    dsimp only [donoghueKernel] at h1
    simpa [sym, TauCeti.BoundedBorelFunction.algebraMap_apply,
      TauCeti.ProjValMeasure.resolventSymbol_apply] using h1
  rw [hsym_eq, P.integral_polarizedComplexMeasure_eq_inner_integral]
  simp only [sym, _root_.map_sub, Algebra.algebraMap_eq_smul_one, _root_.map_smul, map_one,
    _root_.sub_apply, _root_.smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
    inner_donoghueM_apply]
  rw [← A.resolvent_eq_integral_realSpectralPVM hA hz]

/-- **Normalization identity for the Donoghue spectral measure.** For a self-adjoint operator $A$,
a subspace $N \subseteq H$, and $\xi \in N$,
$$\int_{\mathbb{R}} (1 + \lambda^2)^{-1}\, d\Omega_{A,N,\xi}^{Do}(\lambda) = \|\xi\|^2.$$ -/
theorem integral_inv_one_add_sq_donoghueDiagMeasure {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (N : Submodule ℂ H) (ξ : N) :
    ∫ lam : ℝ, (1 + lam ^ 2)⁻¹ ∂(donoghueDiagMeasure A hA N ξ) = ‖ξ‖ ^ 2 := by
  set P := A.realSpectralPVM hA
  set μ := P.diag (ξ : H)
  have hf_meas : Measurable fun lam : ℝ ↦ ENNReal.ofReal (lam ^ 2 + 1) := by fun_prop
  have hf_lt : ∀ᵐ lam : ℝ ∂μ, ENNReal.ofReal (lam ^ 2 + 1) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [donoghueDiagMeasure_def, integral_withDensity_eq_integral_toReal_smul hf_meas hf_lt]
  have hcongr : (fun lam : ℝ ↦ (ENNReal.ofReal (lam ^ 2 + 1)).toReal • (1 + lam ^ 2)⁻¹) =
      fun _ : ℝ ↦ (1 : ℝ) := by
    ext lam
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, add_comm (1 : ℝ) (lam ^ 2),
      mul_inv_cancel₀ (by positivity)]
  rw [hcongr, integral_const, smul_eq_mul, mul_one, P.diag_real_univ]
  rfl

/-- Polarized normalization identity for the Donoghue spectral measure, corresponding to
$\int_{\mathbb{R}} (1 + \lambda^2)^{-1}\, d\Omega_{A,N}^{Do}(\lambda) = I_N$. -/
theorem polarized_inv_one_add_sq_donoghueDiagMeasure {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (N : Submodule ℂ H) (ξ η : N) :
    (∫ᵛ lam : ℝ, (((lam ^ 2 + 1 : ℝ) : ℂ)) * (((1 + lam ^ 2)⁻¹ : ℝ) : ℂ)
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          (A.realSpectralPVM hA).polarizedComplexMeasure (ξ : H) (η : H)]) = ⟪ξ, η⟫_ℂ := by
  have hcongr : (fun lam : ℝ ↦ (((lam ^ 2 + 1 : ℝ) : ℂ)) * (((1 + lam ^ 2)⁻¹ : ℝ) : ℂ)) =
      ⇑(1 : TauCeti.BoundedBorelFunction ℝ) := by
    ext lam
    rw [TauCeti.BoundedBorelFunction.one_apply, ← Complex.ofReal_mul, add_comm (1 : ℝ) (lam ^ 2),
      mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
  rw [hcongr, (A.realSpectralPVM hA).integral_polarizedComplexMeasure_eq_inner_integral, map_one,
    one_apply_eq_self]
  rfl

private lemma sq_sub_add_im_sq_le_donoghueConst_mul {z : ℂ} (hz : z.im ≠ 0) (lam : ℝ) :
    let D : ℝ := Real.sqrt ((‖z‖ ^ 2 - 1) ^ 2 + 4 * z.re ^ 2)
    let C : ℝ := ((‖z‖ ^ 2 + 1) + D) / 2
    0 < C ∧ (lam - z.re) ^ 2 + z.im ^ 2 ≤ C * (lam ^ 2 + 1) := by
  intro D C
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hD_nonneg : 0 ≤ D := Real.sqrt_nonneg _
  have hD_sq : D ^ 2 = (‖z‖ ^ 2 - 1) ^ 2 + 4 * z.re ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hC_pos : 0 < C := by
    dsimp only [C]
    have hz_pos : 0 < ‖z‖ ^ 2 := by nlinarith [sq_pos_of_ne_zero hz]
    linarith
  have hC_ge_one : 1 ≤ C := by
    have hD_ge : |1 - ‖z‖ ^ 2| ≤ D := by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      linarith [sq_nonneg z.re]
    have h1 : 1 - ‖z‖ ^ 2 ≤ D := (le_abs_self _).trans hD_ge
    dsimp only [C]
    linarith
  have hquad_id : (C - 1) * (C - ‖z‖ ^ 2) = z.re ^ 2 := by
    have h1 : 2 * C - (‖z‖ ^ 2 + 1) = D := by dsimp only [C]; ring
    have h2 : (2 * C - (‖z‖ ^ 2 + 1)) ^ 2 = (‖z‖ ^ 2 - 1) ^ 2 + 4 * z.re ^ 2 := by
      rw [h1, hD_sq]
    linear_combination h2 / 4
  refine ⟨hC_pos, ?_⟩
  by_cases hC1 : C = 1
  · have hre0 : z.re = 0 := by
      have h0 : z.re ^ 2 = 0 := by
        rw [← hquad_id, hC1, sub_self, zero_mul]
      exact sq_eq_zero_iff.mp h0
    have hCD : D = 1 - ‖z‖ ^ 2 := by
      dsimp only [C] at hC1
      linarith
    have hnorm1 : ‖z‖ ^ 2 ≤ 1 := by linarith [hD_nonneg, hCD]
    have him1 : z.im ^ 2 ≤ 1 := by
      have h0 : z.re ^ 2 = 0 := by rw [hre0]; ring
      linarith
    rw [hC1, hre0, sub_zero, one_mul]
    linarith
  · have hC1_pos : 0 < C - 1 :=
      lt_of_le_of_ne (sub_nonneg.mpr hC_ge_one) (sub_ne_zero.mpr hC1).symm
    have hmul_nonneg : 0 ≤ (C - 1) * (C * (lam ^ 2 + 1) - ((lam - z.re) ^ 2 + z.im ^ 2)) := by
      have hns : (lam - z.re) ^ 2 + z.im ^ 2 = lam ^ 2 - 2 * z.re * lam + ‖z‖ ^ 2 := by
        rw [hnorm_sq]
        ring
      have hid : (C - 1) * (C * (lam ^ 2 + 1) - (lam ^ 2 - 2 * z.re * lam + ‖z‖ ^ 2)) =
          ((C - 1) * lam + z.re) ^ 2 := by
        calc (C - 1) * (C * (lam ^ 2 + 1) - (lam ^ 2 - 2 * z.re * lam + ‖z‖ ^ 2))
            = (C - 1) ^ 2 * lam ^ 2 + 2 * (C - 1) * z.re * lam + (C - 1) * (C - ‖z‖ ^ 2) := by ring
          _ = (C - 1) ^ 2 * lam ^ 2 + 2 * (C - 1) * z.re * lam + z.re ^ 2 := by rw [hquad_id]
          _ = ((C - 1) * lam + z.re) ^ 2 := by ring
      rw [hns, hid]
      exact sq_nonneg _
    have hsub_nonneg : 0 ≤ C * (lam ^ 2 + 1) - ((lam - z.re) ^ 2 + z.im ^ 2) :=
      nonneg_of_mul_nonneg_right hmul_nonneg hC1_pos
    linarith

private lemma im_donoghueKernel_eq {z : ℂ} (lam : ℝ) :
    (donoghueKernel z lam).im = z.im / ((lam - z.re) ^ 2 + z.im ^ 2) := by
  dsimp only [donoghueKernel]
  have h2 : ((lam : ℂ) / ((lam : ℂ) ^ 2 + 1)) = ((lam / (lam ^ 2 + 1) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h2, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.inv_im, Complex.sub_im,
    Complex.ofReal_im, zero_sub, neg_neg, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
  ring_nf

/-- **Strict Nevanlinna–Herglotz lower bound for the Donoghue $m$-operator.** For a self-adjoint
operator $A$, a complete subspace $N \subseteq H$, $z \in \mathbb{C} \setminus \mathbb{R}$, and
$\xi \in N$,
$$[\mathrm{Im}(z)]^{-1} \langle \xi, \mathrm{Im}(M_{A,N}^{Do}(z)) \xi \rangle_N
  \ge 2 \Big((|z|^2 + 1) + \sqrt{(|z|^2 - 1)^2 + 4 (\mathrm{Re}(z))^2}\Big)^{-1} \|\xi\|^2.$$ -/
theorem im_donoghueM_div_im_ge {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (N : Submodule ℂ H) [CompleteSpace N] {z : ℂ} (hz : z.im ≠ 0) (ξ : N) :
    2 * ((‖z‖ ^ 2 + 1) + Real.sqrt ((‖z‖ ^ 2 - 1) ^ 2 + 4 * z.re ^ 2))⁻¹ * ‖ξ‖ ^ 2 ≤
      z.im⁻¹ * (⟪ξ, opIm (donoghueM A N z) ξ⟫_ℂ).re := by
  rw [re_inner_opIm_self, inner_donoghueM_eq_integral hA N hz ξ]
  have hint := integrable_donoghueKernel_donoghueDiagMeasure hA N hz ξ
  have him_int :
      (∫ lam : ℝ, (((lam : ℂ) - z)⁻¹ - (lam : ℂ) / ((lam : ℂ) ^ 2 + 1))
        ∂(donoghueDiagMeasure A hA N ξ)).im =
        ∫ lam : ℝ, (((lam : ℂ) - z)⁻¹ - (lam : ℂ) / ((lam : ℂ) ^ 2 + 1)).im
          ∂(donoghueDiagMeasure A hA N ξ) :=
    (integral_im hint).symm
  rw [him_int]
  set ν := donoghueDiagMeasure A hA N ξ
  have hcongr_im :
      (fun lam : ℝ ↦ (((lam : ℂ) - z)⁻¹ - (lam : ℂ) / ((lam : ℂ) ^ 2 + 1)).im) =
        fun lam : ℝ ↦ z.im / ((lam - z.re) ^ 2 + z.im ^ 2) :=
    funext im_donoghueKernel_eq
  rw [hcongr_im]
  have hpull : z.im⁻¹ * ∫ lam : ℝ, z.im / ((lam - z.re) ^ 2 + z.im ^ 2) ∂ν =
      ∫ lam : ℝ, ((lam - z.re) ^ 2 + z.im ^ 2)⁻¹ ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
    dsimp only
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
  rw [hpull]
  set D : ℝ := Real.sqrt ((‖z‖ ^ 2 - 1) ^ 2 + 4 * z.re ^ 2)
  set C : ℝ := ((‖z‖ ^ 2 + 1) + D) / 2
  have hC_pos : 0 < C := (sq_sub_add_im_sq_le_donoghueConst_mul hz 0).1
  have hC_inv_eq : 2 * ((‖z‖ ^ 2 + 1) + D)⁻¹ = C⁻¹ := by
    have h2C : (‖z‖ ^ 2 + 1) + D = 2 * C := by dsimp only [C]; ring
    rw [h2C, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  rw [hC_inv_eq, ← integral_inv_one_add_sq_donoghueDiagMeasure hA N ξ, ← integral_const_mul]
  have hint_lhs : Integrable (fun lam : ℝ ↦ C⁻¹ * (1 + lam ^ 2)⁻¹) ν := by
    have h1 : Integrable (fun lam : ℝ ↦ (1 + lam ^ 2)⁻¹) ν := by
      have hf_meas : Measurable fun lam : ℝ ↦ ENNReal.ofReal (lam ^ 2 + 1) := by fun_prop
      have hf_lt : ∀ᵐ lam : ℝ ∂((A.realSpectralPVM hA).diag (ξ : H)),
          ENNReal.ofReal (lam ^ 2 + 1) < ∞ :=
        Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
      change Integrable (fun lam : ℝ ↦ (1 + lam ^ 2)⁻¹)
        (((A.realSpectralPVM hA).diag (ξ : H)).withDensity
          fun lam : ℝ ↦ ENNReal.ofReal (lam ^ 2 + 1))
      rw [integrable_withDensity_iff_integrable_smul' hf_meas hf_lt]
      refine (integrable_const (1 : ℝ)).congr (Eventually.of_forall fun lam ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, add_comm (1 : ℝ) (lam ^ 2),
        mul_inv_cancel₀ (by positivity)]
    exact h1.const_mul C⁻¹
  have hint_rhs : Integrable (fun lam : ℝ ↦ ((lam - z.re) ^ 2 + z.im ^ 2)⁻¹) ν := by
    have him' : Integrable (fun lam : ℝ ↦ z.im / ((lam - z.re) ^ 2 + z.im ^ 2)) ν := by
      simpa only [RCLike.im_eq_complex_im, hcongr_im] using hint.im
    refine (him'.const_mul z.im⁻¹).congr (Eventually.of_forall fun lam ↦ ?_)
    dsimp only
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
  refine integral_mono hint_lhs hint_rhs fun lam ↦ ?_
  have hpt : (lam - z.re) ^ 2 + z.im ^ 2 ≤ C * (lam ^ 2 + 1) :=
    (sq_sub_add_im_sq_le_donoghueConst_mul hz lam).2
  have hden_pos : 0 < (lam - z.re) ^ 2 + z.im ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hz)
  have hinv := (inv_le_inv₀ (mul_pos hC_pos (by positivity)) hden_pos).mpr hpt
  rw [mul_inv, add_comm (lam ^ 2) (1 : ℝ)] at hinv
  exact hinv

/-- **Infinite total mass of the Donoghue spectral measure on nonzero deficiency vectors.** Let
$\dot{A} \subseteq A$ with $A$ self-adjoint, and let $N$ be a complete subspace contained in
$\mathcal{N}_i(\dot{A}) = \ker(\dot{A}^* - i I_H)$. Then for every nonzero $\xi \in N$,
$$\int_{\mathbb{R}} d(\xi, \Omega_{A,N}^{Do}(\lambda) \xi)_N
  = \Omega_{A,N,\xi}^{Do}(\mathbb{R}) = \infty.$$ -/
theorem donoghueDiagMeasure_univ_eq_top {dotA A : H →ₗ.[ℂ] H}
    (h_le : dotA ≤ A) (hA : IsSelfAdjoint A) {N : Submodule ℂ H}
    (hN : N ≤ dotA.deficiencyPlus) {ξ : N} (hξ : ξ ≠ 0) :
    donoghueDiagMeasure A hA N ξ Set.univ = ⊤ := by
  have hξ_coe : (ξ : H) ≠ 0 := fun h0 ↦ hξ (Subtype.ext h0)
  obtain ⟨hξ_adj, hdotA_adj⟩ := (LinearPMap.mem_deficiencyPlus_iff dotA (ξ : H)).mp (hN ξ.2)
  have hd_dotA : Dense (dotA.domain : Set H) := by
    by_contra hnot
    have hzero : dotA† ⟨(ξ : H), hξ_adj⟩ = 0 := LinearPMap.adjoint_apply_of_not_dense hnot _
    rw [hdotA_adj] at hzero
    exact hξ_coe ((smul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero)
  by_contra hne_top
  set P := A.realSpectralPVM hA
  set μ := P.diag (ξ : H)
  have hlt_top : donoghueDiagMeasure A hA N ξ Set.univ < ⊤ := lt_top_iff_ne_top.mpr hne_top
  rw [donoghueDiagMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hlt_top
  have hsq_lt : ∫⁻ lam : ℝ, ENNReal.ofReal (lam ^ 2) ∂μ < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun lam ↦ ?_) hlt_top
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hx_dom : (ξ : H) ∈ A.domain :=
    (A.mem_domain_iff_lintegral_sq_lt_top_realSpectralPVM hA (ξ : H)).mpr hsq_lt
  have hA_le_adj : A ≤ dotA† := by
    have h1 := LinearPMap.adjoint_antitone hd_dotA h_le
    rwa [LinearPMap.isSelfAdjoint_def.mp hA] at h1
  have hA_act : A ⟨(ξ : H), hx_dom⟩ = I • (ξ : H) := by
    rw [hA_le_adj.2 (x := ⟨(ξ : H), hx_dom⟩) (y := ⟨(ξ : H), hξ_adj⟩) rfl, hdotA_adj]
  exact hξ_coe (hA.isFormalAdjoint.eq_zero_of_apply_eq_smul (by simp : Complex.I.im ≠ 0) hA_act)

/-- Non-integrability of the constant function `1` against `donoghueDiagMeasure A hA N ξ` for every
nonzero $\xi \in N \subseteq \mathcal{N}_i(\dot{A})$. -/
theorem not_integrable_one_donoghueDiagMeasure {dotA A : H →ₗ.[ℂ] H}
    (h_le : dotA ≤ A) (hA : IsSelfAdjoint A) {N : Submodule ℂ H}
    (hN : N ≤ dotA.deficiencyPlus) {ξ : N} (hξ : ξ ≠ 0) :
    ¬ Integrable (fun _ : ℝ ↦ (1 : ℝ)) (donoghueDiagMeasure A hA N ξ) := by
  intro hint
  have _ : IsFiniteMeasure (donoghueDiagMeasure A hA N ξ) :=
    (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp hint
  exact (measure_ne_top (donoghueDiagMeasure A hA N ξ) Set.univ)
    (donoghueDiagMeasure_univ_eq_top h_le hA hN hξ)

end SpectralRepresentation

/-! ### 4. Discrete Hilbert Eigenbasis Spectrum and Krein–von Neumann Domain Decomposition -/

section OperatorHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Spectrum and lower-bound characterization from a discrete Hilbert eigenbasis.** Let $A$ be a
self-adjoint operator in a complex Hilbert space $H$, let $b : \mathbb{N} \to H$ be a Hilbert basis
consisting of eigenvectors $A b_n = \lambda_n b_n$ with real eigenvalues $\lambda_n \in \mathbb{R}$,
and assume $|\lambda_n| \to \infty$ as $n \to \infty$. Then:
1. the spectrum of $A$ is purely discrete and equals the range $\{\lambda_n : n \in \mathbb{N}\}$;
2. for every $\gamma \in \mathbb{R}$, $A \ge \gamma I_H$ if and only if $\gamma \le \lambda_n$ for
   all $n \in \mathbb{N}$. -/
theorem spectrum_eq_range_of_hilbertBasis {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (b : HilbertBasis ℕ ℂ H) (lam : ℕ → ℝ) (hb_dom : ∀ n, b n ∈ A.domain)
    (hb_eig : ∀ n, A ⟨b n, hb_dom n⟩ = (lam n : ℂ) • b n)
    (hlim : Tendsto (fun n ↦ |lam n|) atTop atTop) :
    A.spectrum = Set.range (fun n : ℕ ↦ (lam n : ℂ)) ∧
      (∀ γ : ℝ, A.HasLowerBound γ ↔ ∀ n : ℕ, γ ≤ lam n) := by
  have he : ∀ n : ℕ, ∃ h : b n ∈ A.domain, A ⟨b n, h⟩ = (lam n : ℂ) • b n :=
    fun n ↦ ⟨hb_dom n, hb_eig n⟩
  have hbn_ne : ∀ n : ℕ, b n ≠ 0 := fun n ↦ b.orthonormal.ne_zero n
  constructor
  · refine Subset.antisymm (fun z hz ↦ ?_) ?_
    · have hz_im : z.im = 0 := hA.spectrum_subset_im_eq_zero hz
      have hz_eq : z = (z.re : ℂ) := (Complex.re_add_im z).symm.trans (by simp [hz_im])
      by_contra hnot
      have hne_all : ∀ n : ℕ, lam n ≠ z.re := fun n hn ↦
        hnot ⟨n, by dsimp only; rw [hz_eq, hn]⟩
      have hlim_dist : Tendsto (fun n : ℕ ↦ |lam n - z.re|) atTop atTop := by
        rw [Filter.tendsto_atTop_atTop] at hlim ⊢
        intro M
        obtain ⟨N, hN⟩ := hlim (max M 0 + |z.re|)
        refine ⟨N, fun n hn ↦ ?_⟩
        have h1 := hN n hn
        have htri : |lam n| ≤ |lam n - z.re| + |z.re| := by
          simpa using abs_add_le (lam n - z.re) z.re
        linarith [le_max_left M 0]
      obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp hlim_dist) 1
      let S : Finset ℕ := Finset.range N
      have hpos_fin : ∀ n ∈ S, 0 < |lam n - z.re| := fun n _ ↦
        abs_pos.mpr (sub_ne_zero.mpr (hne_all n))
      have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ε ≤ |lam n - z.re| := by
        by_cases hS : S.Nonempty
        · obtain ⟨m, hmS, hmin⟩ := S.exists_min_image (fun n ↦ |lam n - z.re|) hS
          refine ⟨min (|lam m - z.re|) 1, lt_min (hpos_fin m hmS) zero_lt_one, fun n ↦ ?_⟩
          by_cases hn : n < N
          · exact (min_le_left _ _).trans (hmin n (Finset.mem_range.mpr hn))
          · exact (min_le_right _ _).trans (hN n (not_lt.mp hn))
        · refine ⟨1, zero_lt_one, fun n ↦ hN n ?_⟩
          have hN0 : N = 0 :=
            Finset.range_eq_empty_iff.mp (Finset.not_nonempty_iff_eq_empty.mp hS)
          omega
      obtain ⟨ε, hε_pos, hε_le⟩ := hex_eps
      have hgap : ∀ t : ℝ, |t - z.re| < ε → (t : ℂ) ∉ A.spectrum := by
        intro t ht htspec
        have hdisj : Disjoint (Metric.ball z.re ε) (Set.range lam) := by
          rw [Set.disjoint_left]
          rintro s hs ⟨n, rfl⟩
          rw [Metric.mem_ball, Real.dist_eq] at hs
          linarith [hε_le n]
        have hproj_ne : (A.realSpectralPVM hA).proj (Metric.ball z.re ε)
            Metric.isOpen_ball.measurableSet ≠ 0 := by
          refine A.realSpectralPVM_proj_ne_zero_of_isOpen hA Metric.isOpen_ball ⟨t, ?_, htspec⟩
          rwa [Metric.mem_ball, Real.dist_eq]
        have hproj_zero : (A.realSpectralPVM hA).proj (Metric.ball z.re ε)
            Metric.isOpen_ball.measurableSet = 0 := by
          ext x
          rw [A.realSpectralPVM_proj_eq_tsum_of_hilbertBasis hA b he _
            Metric.isOpen_ball.measurableSet x, _root_.zero_apply]
          have hterm : (fun n : ℕ ↦
              (by classical exact if lam n ∈ Metric.ball z.re ε then ⟪b n, x⟫_ℂ • b n else 0)) =
                fun _ : ℕ ↦ (0 : H) := by
            ext n
            have hn_not : lam n ∉ Metric.ball z.re ε :=
              fun hmem ↦ Set.disjoint_left.mp hdisj hmem ⟨n, rfl⟩
            classical
            rw [ite_eq_right_iff.mpr fun hmem ↦ False.elim (hn_not hmem)]
          rw [hterm, tsum_zero]
        exact hproj_ne hproj_zero
      have hnorm := IsSelfAdjoint.mul_norm_le_norm_smul_sub_of_spectrum_gap hA (half_pos hε_pos)
        (fun t ht ↦ hgap t (ht.trans (half_lt_self hε_pos)))
      have hmem_res : (z.re : ℂ) ∈ A.resolventSet :=
        hA.mem_resolventSet_of_norm_le (half_pos hε_pos) hnorm
      rw [← hz_eq] at hmem_res
      exact (A.mem_spectrum_iff z).mp hz hmem_res
    · rintro _ ⟨n, rfl⟩
      rw [A.mem_spectrum_iff]
      intro hres
      have hzero := A.eq_zero_of_apply_eq_smul hres ⟨b n, hb_dom n⟩ (hb_eig n)
      exact hbn_ne n (congrArg Subtype.val hzero)
  · intro γ
    constructor
    · intro hlb n
      have h := hlb ⟨b n, hb_dom n⟩
      change γ * ‖b n‖ ^ 2 ≤ (⟪b n, A ⟨b n, hb_dom n⟩⟫_ℂ).re at h
      rw [hb_eig n, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 n] at h
      simpa using h
    · intro hge x
      have hx_re : RCLike.re ⟪(x : H), A x⟫_ℂ =
          ∫ t : ℝ, t ∂((A.realSpectralPVM hA).diag (x : H)) := by
        have h1 := congrArg Complex.re (A.inner_self_apply_eq_integral_realSpectralPVM hA x)
        rwa [integral_complex_ofReal, Complex.ofReal_re] at h1
      rw [hx_re, A.realSpectralPVM_eq_eigenbasisPVM hA b he]
      have hParseval : ‖(x : H)‖ ^ 2 = ∑' n : ℕ, ‖⟪b n, (x : H)⟫_ℂ‖ ^ 2 :=
        (b.hasSum_norm_sq_inner (x : H)).tsum_eq.symm
      have hsumm_norm : Summable fun n : ℕ ↦ ‖⟪b n, (x : H)⟫_ℂ‖ ^ 2 :=
        (b.hasSum_norm_sq_inner (x : H)).summable
      have hsumm_sq : Summable fun n : ℕ ↦ (lam n) ^ 2 * ‖⟪b n, (x : H)⟫_ℂ‖ ^ 2 :=
        (A.mem_domain_iff_summable_sq_mul_norm_sq_of_hilbertBasis hA b he (x : H)).mp x.2
      have hsumm_abs : Summable fun n : ℕ ↦ |lam n| * ‖⟪b n, (x : H)⟫_ℂ‖ ^ 2 := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
          (hsumm_sq.add hsumm_norm)
        have hle_t : |lam n| ≤ (lam n) ^ 2 + 1 := by
          nlinarith [sq_abs (lam n), sq_nonneg (|lam n| - 1)]
        nlinarith [sq_nonneg ‖⟪b n, (x : H)⟫_ℂ‖]
      have hsumm_lam : Summable fun n : ℕ ↦ lam n * ‖⟪b n, (x : H)⟫_ℂ‖ ^ 2 :=
        Summable.of_norm_bounded hsumm_abs fun n ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖⟪b n, (x : H)⟫_ℂ‖)]
      have hint_sum : Integrable (fun t : ℝ ↦ t)
          (Measure.sum fun n : ℕ ↦ (‖⟪b n, (x : H)⟫_ℂ‖ₑ ^ 2) • Measure.dirac (lam n)) := by
        refine integrable_sum_dirac (fun _ ↦ (ENNReal.pow_lt_top eNorm_lt_top).ne) ?_
        refine hsumm_abs.congr fun n ↦ ?_
        rw [ENNReal.toReal_pow, toReal_eNorm, Real.norm_eq_abs, mul_comm]
      rw [TauCeti.ProjValMeasure.eigenbasisPVM_diag, integral_sum_measure hint_sum]
      have hterm_eq : (fun n : ℕ ↦ ∫ t : ℝ, t ∂((‖⟪b n, (x : H)⟫_ℂ‖ₑ ^ 2) •
          Measure.dirac (lam n))) = fun n : ℕ ↦ lam n * ‖⟪b n, (x : H)⟫_ℂ‖ ^ 2 := by
        ext n
        rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_pow, toReal_eNorm,
          mul_comm]
      rw [hterm_eq, hParseval, ← tsum_mul_left]
      exact Summable.tsum_le_tsum
        (fun n ↦ mul_le_mul_of_nonneg_right (hge n) (sq_nonneg _))
        (hsumm_norm.mul_left γ) hsumm_lam

/-- **Krein–von Neumann extension from $\mathrm{dom}(A_K) = \mathrm{dom}(A) + \ker(A^*)$.** Let $A$
be a densely defined nonnegative symmetric operator in a complex Hilbert space $H$, and let $A_K$
be a self-adjoint extension of $A$ whose domain satisfies
$\mathrm{dom}(A_K) = \mathrm{dom}(A) \sqcup \ker(A^*)$. Then:
1. $A_K$ is the Krein–von Neumann extension of $A$ (`A.IsKreinVonNeumannExtension AK`);
2. if $\ker(A^*)$ contains a nonzero vector, then $0 \in \sigma(A_K)$. -/
theorem isKreinVonNeumannExtension_of_domain_eq_sup_ker {A AK : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A) (hpos : A.IsNonnegative)
    (h_le : A ≤ AK) (hAK_sa : IsSelfAdjoint AK)
    (hdom : AK.domain = A.domain ⊔ A.deficiencySubspace 0) :
    A.IsKreinVonNeumannExtension AK ∧
      ((∃ k ∈ A.deficiencySubspace 0, k ≠ 0) → (0 : ℂ) ∈ AK.spectrum) := by
  have hAK_le_adj : AK ≤ A† := by
    have h1 := LinearPMap.adjoint_antitone hd h_le
    rwa [LinearPMap.isSelfAdjoint_def.mp hAK_sa] at h1
  have hdecomp : ∀ u : AK.domain, ∃ (u₀ : A.domain) (k : H),
      k ∈ A.deficiencySubspace 0 ∧ (u : H) = (u₀ : H) + k ∧ AK u = A u₀ := by
    intro u
    have hu_mem : (u : H) ∈ A.domain ⊔ A.deficiencySubspace 0 := hdom ▸ u.2
    obtain ⟨v₀, hv₀, k, hk, hvk⟩ := Submodule.mem_sup.mp hu_mem
    obtain ⟨hk_adj, hA_adj_k⟩ := (LinearPMap.mem_deficiencySubspace_iff A 0 k).mp hk
    rw [zero_smul] at hA_adj_k
    have hv₀_adj : v₀ ∈ A†.domain := (hsym.le_adjoint hd).1 hv₀
    have hA_adj_v₀ : A† ⟨v₀, hv₀_adj⟩ = A ⟨v₀, hv₀⟩ :=
      ((hsym.le_adjoint hd).2 (x := ⟨v₀, hv₀⟩) (y := ⟨v₀, hv₀_adj⟩) rfl).symm
    have hu_adj_eq : (⟨(u : H), hAK_le_adj.1 u.2⟩ : A†.domain) =
        ⟨v₀, hv₀_adj⟩ + ⟨k, hk_adj⟩ := Subtype.ext hvk.symm
    have hAK_u : AK u = A ⟨v₀, hv₀⟩ := by
      rw [hAK_le_adj.2 (x := u) (y := ⟨(u : H), hAK_le_adj.1 u.2⟩) rfl, hu_adj_eq,
        LinearPMap.map_add, hA_adj_v₀, hA_adj_k, add_zero]
    exact ⟨⟨v₀, hv₀⟩, k, hk, hvk.symm, hAK_u⟩
  have hortho : ∀ (u₀ : A.domain) (k : H), k ∈ A.deficiencySubspace 0 → ⟪A u₀, k⟫_ℂ = 0 := by
    intro u₀ k hk
    obtain ⟨hk_adj, hA_adj_k⟩ := (LinearPMap.mem_deficiencySubspace_iff A 0 k).mp hk
    rw [(LinearPMap.adjoint_isFormalAdjoint hd).symm u₀ ⟨k, hk_adj⟩, hA_adj_k, zero_smul,
      inner_zero_right]
  have hAK_pos : AK.IsNonnegative := by
    rw [LinearPMap.isNonnegative_iff]
    intro u
    obtain ⟨u₀, k, hk, hu_eq, hAK_u⟩ := hdecomp u
    have hk_orth : ⟪k, A u₀⟫_ℂ = 0 := by
      rw [← inner_conj_symm k (A u₀), hortho u₀ k hk, map_zero]
    rw [hAK_u, hu_eq, inner_add_left, hk_orth, add_zero]
    exact hpos.re_inner_nonneg u₀
  constructor
  · rw [LinearPMap.isKreinVonNeumannExtension_iff]
    refine ⟨h_le, hAK_sa, hAK_pos, fun B hAB hB_sa hB_pos c hc x ↦ ?_⟩
    have hmemK : -(c : ℂ) ∈ AK.resolventSet :=
      hAK_sa.neg_ofReal_mem_resolventSet_of_isNonnegative hAK_pos hc
    have hmemB : -(c : ℂ) ∈ B.resolventSet :=
      hB_sa.neg_ofReal_mem_resolventSet_of_isNonnegative hB_pos hc
    let uK : AK.domain := -⟨AK.resolvent (-(c : ℂ)) x, AK.resolvent_mem_domain hmemK x⟩
    let uB : B.domain := -⟨B.resolvent (-(c : ℂ)) x, B.resolvent_mem_domain hmemB x⟩
    have hxK : AK uK + (c : ℂ) • (uK : H) = x := by
      let rK : AK.domain := ⟨AK.resolvent (-(c : ℂ)) x, AK.resolvent_mem_domain hmemK x⟩
      have h0 : -(c : ℂ) • (rK : H) - AK rK = x := AK.smul_sub_apply_resolvent hmemK x
      have h1 : AK uK = -AK rK := LinearPMap.map_neg AK rK
      have h2 : (uK : H) = -(rK : H) := rfl
      rw [h1, h2, smul_neg, ← neg_smul, ← h0]
      abel
    have hxB : B uB + (c : ℂ) • (uB : H) = x := by
      let rB : B.domain := ⟨B.resolvent (-(c : ℂ)) x, B.resolvent_mem_domain hmemB x⟩
      have h0 : -(c : ℂ) • (rB : H) - B rB = x := B.smul_sub_apply_resolvent hmemB x
      have h1 : B uB = -B rB := LinearPMap.map_neg B rB
      have h2 : (uB : H) = -(rB : H) := rfl
      rw [h1, h2, smul_neg, ← neg_smul, ← h0]
      abel
    obtain ⟨u₀, k, hk, huK_eq, hAK_uK⟩ := hdecomp uK
    let u₀B : B.domain := ⟨(u₀ : H), hAB.1 u₀.2⟩
    have hB_u₀B : B u₀B = A u₀ := (hAB.2 (x := u₀) (y := u₀B) rfl).symm
    have hre_uK : RCLike.re ⟪x, (uK : H)⟫_ℂ =
        RCLike.re ⟪(u₀ : H), A u₀⟫_ℂ + c * ‖(uK : H)‖ ^ 2 := by
      rw [← hxK, inner_add_left, inner_smul_left, Complex.conj_ofReal, _root_.map_add,
        RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, ← RCLike.re_eq_complex_re, ← InnerProductSpace.norm_sq_eq_re_inner,
        hAK_uK, huK_eq, inner_add_right, hortho u₀ k hk, add_zero, hsym u₀ u₀]
    have hre_uB : RCLike.re ⟪x, (uB : H)⟫_ℂ =
        RCLike.re ⟪(uB : H), B uB⟫_ℂ + c * ‖(uB : H)‖ ^ 2 := by
      rw [← hxB, inner_add_left, inner_smul_left, Complex.conj_ofReal, _root_.map_add,
        RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, ← RCLike.re_eq_complex_re, ← InnerProductSpace.norm_sq_eq_re_inner,
        hB_sa.isFormalAdjoint uB uB]
    have hw_nonneg : 0 ≤ RCLike.re ⟪((u₀B - uB : B.domain) : H), B (u₀B - uB)⟫_ℂ :=
      hB_pos.re_inner_nonneg (u₀B - uB)
    have hnorm_diff : ‖(uK : H) - (uB : H)‖ ^ 2 =
        ‖(uK : H)‖ ^ 2 - 2 * RCLike.re ⟪(uK : H), (uB : H)⟫_ℂ + ‖(uB : H)‖ ^ 2 := by
      simpa using @norm_sub_sq ℂ H _ _ _ (uK : H) (uB : H)
    have hcross_B : RCLike.re ⟪(u₀ : H), B uB⟫_ℂ = RCLike.re ⟪(uB : H), A u₀⟫_ℂ := by
      have h1 : ⟪(u₀B : H), B uB⟫_ℂ = ⟪B u₀B, (uB : H)⟫_ℂ :=
        (hB_sa.isFormalAdjoint u₀B uB).symm
      rw [hB_u₀B] at h1
      change RCLike.re ⟪(u₀B : H), B uB⟫_ℂ = _
      rw [h1, ← inner_conj_symm (uB : H) (A u₀), RCLike.conj_re]
    have hcross_Au₀ : RCLike.re ⟪(uB : H), A u₀⟫_ℂ =
        RCLike.re ⟪x, (uB : H)⟫_ℂ - c * RCLike.re ⟪(uK : H), (uB : H)⟫_ℂ := by
      have hAu₀_eq : A u₀ = x - (c : ℂ) • (uK : H) := by
        rw [← hAK_uK]
        exact eq_sub_of_add_eq hxK
      rw [hAu₀_eq, inner_sub_right, inner_smul_right, _root_.map_sub, RCLike.re_eq_complex_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← RCLike.re_eq_complex_re]
      have h1 : RCLike.re ⟪(uB : H), x⟫_ℂ = RCLike.re ⟪x, (uB : H)⟫_ℂ := by
        rw [← inner_conj_symm x (uB : H), RCLike.conj_re]
      have h2 : RCLike.re ⟪(uB : H), (uK : H)⟫_ℂ = RCLike.re ⟪(uK : H), (uB : H)⟫_ℂ := by
        rw [← inner_conj_symm (uK : H) (uB : H), RCLike.conj_re]
      rw [h1, h2]
    have hw_expand : RCLike.re ⟪((u₀B - uB : B.domain) : H), B (u₀B - uB)⟫_ℂ =
        RCLike.re ⟪(u₀ : H), A u₀⟫_ℂ - 2 * RCLike.re ⟪(uB : H), A u₀⟫_ℂ +
          RCLike.re ⟪(uB : H), B uB⟫_ℂ := by
      have hcoe : ((u₀B - uB : B.domain) : H) = (u₀ : H) - (uB : H) := rfl
      rw [hcoe, LinearPMap.map_sub, hB_u₀B, inner_sub_left, inner_sub_right, inner_sub_right,
        _root_.map_sub, _root_.map_sub, _root_.map_sub, hcross_B]
      ring
    have hexact : RCLike.re ⟪x, (uK : H)⟫_ℂ - RCLike.re ⟪x, (uB : H)⟫_ℂ =
        RCLike.re ⟪((u₀B - uB : B.domain) : H), B (u₀B - uB)⟫_ℂ +
          c * ‖(uK : H) - (uB : H)‖ ^ 2 := by
      rw [hre_uK, hre_uB, hw_expand, hcross_Au₀, hnorm_diff, hre_uB]
      ring
    have hnonneg_sum : 0 ≤ RCLike.re ⟪((u₀B - uB : B.domain) : H), B (u₀B - uB)⟫_ℂ +
        c * ‖(uK : H) - (uB : H)‖ ^ 2 :=
      add_nonneg hw_nonneg (mul_nonneg hc.le (sq_nonneg _))
    change RCLike.re ⟪x, (uB : H)⟫_ℂ ≤ RCLike.re ⟪x, (uK : H)⟫_ℂ
    linarith
  · rintro ⟨k, hk, hk_ne⟩
    rw [AK.mem_spectrum_iff]
    intro h0_res
    have hk_AK : k ∈ AK.domain := by
      rw [hdom]
      exact Submodule.mem_sup_right hk
    obtain ⟨hk_adj, hA_adj_k⟩ := (LinearPMap.mem_deficiencySubspace_iff A 0 k).mp hk
    have hAK_k : AK ⟨k, hk_AK⟩ = (0 : ℂ) • k := by
      rw [hAK_le_adj.2 (x := ⟨k, hk_AK⟩) (y := ⟨k, hk_adj⟩) rfl, hA_adj_k]
    have hk_zero := AK.eq_zero_of_apply_eq_smul h0_res ⟨k, hk_AK⟩ hAK_k
    exact hk_ne (congrArg Subtype.val hk_zero)

end OperatorHelpers

end Papers.arxiv_2110_15913
