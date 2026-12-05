module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, Michael Penrod, Scott
   Rodney, "Poincaré Inequalities and Neumann Problems for the Variable Exponent Setting",
   arXiv:2108.09514v1, https://arxiv.org/abs/2108.09514. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MeasurableEigenframe
public import Papers.arxiv_2108_09514.WeightedVarLp

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Matrix-Weighted Variable Lebesgue Spaces `\mathcal{L}_Q^{p(\cdot)}(E)` (`arXiv:2108.09514v1`)

Formalization in Lean with standard Lean axioms of the matrix-weighted vector-valued variable
Lebesgue space $\mathcal{L}_Q^{p(\cdot)}(E)$, its measurable eigenframe decomposition, the
two-sided norm equivalence `\eqref{ineq:1}`, and completeness, separability, and reflexivity
(`Theorem \ref{LQsepcomplete}`).

## Main declarations

- `Papers.arxiv_2108_09514.MatrixWeightedVarLp`,
  `Papers.arxiv_2108_09514.MatrixWeightedVarLp.ofFun`: elements of
  $\mathcal{L}_Q^{p(\cdot)}(E)$ represented via $\sqrt{Q} \mathbf{f} \in (L^{p(\cdot)}(E))^n$
  orthogonal to $\ker Q$ a.e. on $E$.
- `Papers.arxiv_2108_09514.MatrixWeightedVarLp.cfc_sqrt_coeFn_ae`,
  `Papers.arxiv_2108_09514.MatrixWeightedVarLp.norm_eq_domLpNorm_cfc_sqrt`: recovery of the
  square-root action $\sqrt{Q(x)} \mathbf{f}(x)$ and Luxemburg norm formula.
- `Papers.arxiv_2108_09514.eigSqrtWeight`,
  `Papers.arxiv_2108_09514.MatrixWeightedVarLp.toCoord`,
  `Papers.arxiv_2108_09514.MatrixWeightedVarLp.norm_equiv_sum_toCoord`,
  `Papers.arxiv_2108_09514.MatrixWeightedVarLp.toProdContinuousEquiv`: measurable eigenbasis
  coordinate decomposition and equivalence `\eqref{ineq:1}` with
  $\prod_{j=1}^n L^{p(\cdot)}(\lambda_j^{1/2}; E)$.
- `Papers.arxiv_2108_09514.completeSpace_matrixWeightedVarLp`,
  `Papers.arxiv_2108_09514.separableSpace_matrixWeightedVarLp`,
  `Papers.arxiv_2108_09514.surjective_inclusionInDoubleDual_matrixWeightedVarLp`,
  `Papers.arxiv_2108_09514.matrixWeightedVarLp_bsr`: Banach, separability, and reflexivity
  theorem (`Theorem \ref{LQsepcomplete}`).

## Source correspondence

- `main.tex` (`arXiv:2108.09514v1`):
  - Definition of $\mathcal{L}_Q^{p(\cdot)}(E)$ (`main.tex:738`), Theorem `\label{LQsepcomplete}`
    (`main.tex:752`), eigenbasis expansion `\eqref{vf:decomp}` (`main.tex:836`), and norm
    equivalence `\eqref{ineq:1}` (`main.tex:846`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_09514

open Filter MeasureTheory MeasureTheory.VariableLebesgue Set
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Topology

section SpectralHelpers

private lemma toEuclideanLin_selfAdjoint_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (ξ η : EuclideanSpace ℝ (Fin n)) :
    ⟪A.toEuclideanLin ξ, η⟫_ℝ = ⟪ξ, A.toEuclideanLin η⟫_ℝ := by
  have hAT : Aᵀ = A := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hentry : A i j = A j i := by
    have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M j i) hAT
    simpa [Matrix.transpose_apply] using this
  rw [hentry]
  ring

private lemma toEuclideanLin_cfc_sqrt_symm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    ⟪(CFC.sqrt Q).toEuclideanLin ξ, η⟫_ℝ = ⟪ξ, (CFC.sqrt Q).toEuclideanLin η⟫_ℝ :=
  toEuclideanLin_selfAdjoint_symm
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian ξ η

private lemma toEuclideanLin_cfc_sqrt_measurableEigenvector {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (j : Fin n) :
    (CFC.sqrt Q).toEuclideanLin (Matrix.measurableEigenvector Q j) =
      Real.sqrt (Matrix.measurableEigenvalues Q j) • Matrix.measurableEigenvector Q j := by
  rw [hQ.cfc_sqrt_eq]
  set U := Matrix.measurableEigenvectorMatrix Q
  set d : Fin n → ℝ := Real.sqrt ∘ Matrix.measurableEigenvalues Q
  have horth : Orthonormal ℝ (Matrix.measurableEigenvector Q) :=
    Matrix.orthonormal_measurableEigenvector hQ.isHermitian
  ext i
  change ((U * Matrix.diagonal d * Uᵀ) *ᵥ
      (Matrix.measurableEigenvector Q j : Fin n → ℝ)) i =
    Real.sqrt (Matrix.measurableEigenvalues Q j) * Matrix.measurableEigenvector Q j i
  have h1 : ∀ k : Fin n,
      (Uᵀ *ᵥ (Matrix.measurableEigenvector Q j : Fin n → ℝ)) k =
        if k = j then (1 : ℝ) else 0 := by
    intro k
    have hinner : ⟪Matrix.measurableEigenvector Q k, Matrix.measurableEigenvector Q j⟫_ℝ =
        if k = j then (1 : ℝ) else 0 := by
      simp only [orthonormal_iff_ite.mp horth k j, eq_comm]
    calc (Uᵀ *ᵥ (Matrix.measurableEigenvector Q j : Fin n → ℝ)) k
        = ∑ m : Fin n, U m k * Matrix.measurableEigenvector Q j m := by
            simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      _ = ∑ m : Fin n, Matrix.measurableEigenvector Q k m *
            Matrix.measurableEigenvector Q j m := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            simp [U, Matrix.measurableEigenvectorMatrix_apply]
      _ = ⟪Matrix.measurableEigenvector Q j, Matrix.measurableEigenvector Q k⟫_ℝ := by
            simp [PiLp.inner_apply, mul_comm]
      _ = ⟪Matrix.measurableEigenvector Q k, Matrix.measurableEigenvector Q j⟫_ℝ :=
            real_inner_comm _ _
      _ = if k = j then (1 : ℝ) else 0 := hinner
  have h2 : ∀ k : Fin n,
      (Matrix.diagonal d *ᵥ (Uᵀ *ᵥ (Matrix.measurableEigenvector Q j : Fin n → ℝ))) k =
        if k = j then d j else 0 := fun k ↦ by
    rw [Matrix.mulVec_diagonal, h1 k]
    split_ifs with hkj
    · subst hkj; ring
    · ring
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  calc (U *ᵥ (Matrix.diagonal d *ᵥ (Uᵀ *ᵥ (Matrix.measurableEigenvector Q j : Fin n → ℝ)))) i
      = ∑ k : Fin n, U i k *
          (Matrix.diagonal d *ᵥ (Uᵀ *ᵥ (Matrix.measurableEigenvector Q j : Fin n → ℝ))) k := by
          simp [Matrix.mulVec, dotProduct]
    _ = ∑ k : Fin n, U i k * (if k = j then d j else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [h2 k]
    _ = U i j * d j := by simp
    _ = d j * Matrix.measurableEigenvector Q j i := by
          simp [U, Matrix.measurableEigenvectorMatrix_apply, mul_comm]

private lemma aemeasurable_toEuclideanLin_apply {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hA : AEMeasurable A μ) (hξ : AEStronglyMeasurable ξ μ) :
    AEStronglyMeasurable (fun x ↦ (A x).toEuclideanLin (ξ x)) μ := by
  have heq : (fun x ↦ (A x).toEuclideanLin (ξ x)) =
      WithLp.toLp 2 ∘ fun x i ↦ ∑ k : Fin n, A x i k * ξ x k := by
    ext x i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  refine ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp_aemeasurable
    ?_).aestronglyMeasurable
  rw [aemeasurable_pi_iff]
  intro i
  refine Finset.aemeasurable_fun_sum _ fun k _ ↦ ?_
  have hAik : AEMeasurable (fun x ↦ A x i k) μ :=
    (Matrix.measurable_iff.mp measurable_id i k).comp_aemeasurable hA
  have hξk : AEMeasurable (fun x ↦ ξ x k) μ :=
    ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _)).measurable.comp_aemeasurable
      hξ.aemeasurable
  exact hAik.mul hξk

private lemma aemeasurable_measurableEigenvector_apply {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {Q : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hQ : AEMeasurable Q μ) (j : Fin n) :
    AEMeasurable (fun x ↦ Matrix.measurableEigenvector (Q x) j) μ :=
  (Matrix.measurable_measurableEigenvector j).comp_aemeasurable hQ

private lemma domLpNorm_finset_sum_le {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hp : IsDomExponent E p) {ι : Type*}
    (s : Finset ι) (g : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hg : ∀ i ∈ s, AEStronglyMeasurable (g i) (volume.restrict E)) :
    domLpNorm p E (fun x ↦ ∑ i ∈ s, g i x) ≤ ∑ i ∈ s, domLpNorm p E (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change domLpNorm p E 0 ≤ 0
    rw [domLpNorm_zero hp]
  | @insert a s ha ih =>
    have ha_meas : AEStronglyMeasurable (g a) (volume.restrict E) :=
      hg a (Finset.mem_insert_self a s)
    have hs_meas : ∀ i ∈ s, AEStronglyMeasurable (g i) (volume.restrict E) :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum_meas : AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, g i x) (volume.restrict E) :=
      (Finset.aestronglyMeasurable_sum s hs_meas).congr (ae_of_all _ fun x ↦ by simp)
    have heq : (fun x ↦ ∑ i ∈ insert a s, g i x) = g a + fun x ↦ ∑ i ∈ s, g i x := by
      ext x
      simp [Finset.sum_insert ha]
    rw [heq, Finset.sum_insert ha]
    exact (domLpNorm_add_le hp ha_meas hsum_meas).trans
      (add_le_add (le_refl _) (ih hs_meas))

end SpectralHelpers

section MatrixWeightedSpace

variable {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
  {Q : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {E : Set (EuclideanSpace ℝ (Fin n))}

/-- The matrix-weighted variable Lebesgue space $\mathcal{L}_Q^{p(\cdot)}(E)$ of measurable
vector fields $\mathbf{f} : \mathbb{R}^n \to \mathbb{R}^n$ with
$|\sqrt{Q} \mathbf{f}| \in L^{p(\cdot)}(E)$, identified modulo $\sqrt{Q} \mathbf{f} = 0$ a.e.
on $E$. -/
@[ext]
structure MatrixWeightedVarLp (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Q : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (E : Set (EuclideanSpace ℝ (Fin n))) where
  /-- Underlying `volume.restrict E`-a.e. equivalence class representing $\sqrt{Q}\mathbf{f}$. -/
  toSqrtAEEqFun : EuclideanSpace ℝ (Fin n) →ₘ[volume.restrict E] EuclideanSpace ℝ (Fin n)
  /-- Vanishing almost everywhere along eigenvectors of eigenvalue zero. -/
  ae_range_mem : ∀ᵐ x ∂(volume.restrict E), ∀ j : Fin n,
    Matrix.measurableEigenvalues (Q x) j = 0 →
      ⟪toSqrtAEEqFun x, Matrix.measurableEigenvector (Q x) j⟫_ℝ = 0
  /-- Finiteness of the Luxemburg norm $\| |\sqrt{Q} \mathbf{f}| \|_{L^{p(\cdot)}(E)}$. -/
  domLpNorm_lt_top : domLpNorm p E (fun x ↦ ‖toSqrtAEEqFun x‖) < ⊤

/-- Canonical vector-valued representative of `f : MatrixWeightedVarLp p Q E` reconstructed in the
measurable eigenbasis `{Matrix.measurableEigenvector (Q x) j}` via pseudoinversion of $\sqrt{Q}$.
-/
noncomputable def MatrixWeightedVarLp.toFun (f : MatrixWeightedVarLp p Q E) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  fun x ↦ ∑ j : Fin n,
    (if Matrix.measurableEigenvalues (Q x) j = 0 then (0 : ℝ) else
      ⟪f.toSqrtAEEqFun x, Matrix.measurableEigenvector (Q x) j⟫_ℝ /
        Real.sqrt (Matrix.measurableEigenvalues (Q x) j)) •
      Matrix.measurableEigenvector (Q x) j

noncomputable instance :
    CoeFun (MatrixWeightedVarLp p Q E)
      (fun _ ↦ EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
  ⟨MatrixWeightedVarLp.toFun⟩

namespace MatrixWeightedVarLp

/-- Evaluation of the coercion of `MatrixWeightedVarLp p Q E` to a vector-valued function. -/
@[simp]
lemma coeFn_apply (f : MatrixWeightedVarLp p Q E) (x : EuclideanSpace ℝ (Fin n)) :
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x =
      ∑ j : Fin n,
        (if Matrix.measurableEigenvalues (Q x) j = 0 then (0 : ℝ) else
          ⟪f.toSqrtAEEqFun x, Matrix.measurableEigenvector (Q x) j⟫_ℝ /
            Real.sqrt (Matrix.measurableEigenvalues (Q x) j)) •
          Matrix.measurableEigenvector (Q x) j := rfl

/-- Almost-everywhere equality `(CFC.sqrt (Q x)).toEuclideanLin (f x) = f.toSqrtAEEqFun x` on `E`
when `Q` is positive semi-definite a.e. on `E`. -/
lemma cfc_sqrt_coeFn_ae (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (f : MatrixWeightedVarLp p Q E) :
    (fun x ↦ (CFC.sqrt (Q x)).toEuclideanLin (f x)) =ᵐ[volume.restrict E] f.toSqrtAEEqFun := by
  filter_upwards [hQ_psd, f.ae_range_mem] with x hQx hrange
  rw [toFun, map_sum]
  have hterm : ∀ j : Fin n,
      (CFC.sqrt (Q x)).toEuclideanLin
        ((if Matrix.measurableEigenvalues (Q x) j = 0 then (0 : ℝ) else
          ⟪f.toSqrtAEEqFun x, Matrix.measurableEigenvector (Q x) j⟫_ℝ /
            Real.sqrt (Matrix.measurableEigenvalues (Q x) j)) •
          Matrix.measurableEigenvector (Q x) j) =
        ⟪Matrix.measurableEigenvector (Q x) j, f.toSqrtAEEqFun x⟫_ℝ •
          Matrix.measurableEigenvector (Q x) j := by
    intro j
    rw [LinearMap.map_smul, toEuclideanLin_cfc_sqrt_measurableEigenvector hQx j, smul_smul]
    congr 1
    by_cases h0 : Matrix.measurableEigenvalues (Q x) j = 0
    · simp only [h0, ↓reduceIte, zero_mul]
      rw [real_inner_comm, hrange j h0]
    · have hpos : 0 < Matrix.measurableEigenvalues (Q x) j :=
        lt_of_le_of_ne (hQx.measurableEigenvalues_nonneg j) (Ne.symm h0)
      have hsq_ne : Real.sqrt (Matrix.measurableEigenvalues (Q x) j) ≠ 0 :=
        (Real.sqrt_pos.mpr hpos).ne'
      simp only [h0, ↓reduceIte, div_mul_cancel₀ _ hsq_ne, real_inner_comm]
  simp_rw [hterm]
  exact Matrix.sum_inner_smul_measurableEigenvector hQx.isHermitian (f.toSqrtAEEqFun x)

/-- Extensionality for `MatrixWeightedVarLp p Q E` via a.e. equality of `toSqrtAEEqFun`. -/
theorem ext_ae {f g : MatrixWeightedVarLp p Q E}
    (h : (f.toSqrtAEEqFun : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume.restrict E] g.toSqrtAEEqFun) : f = g :=
  MatrixWeightedVarLp.ext (AEEqFun.ext h)

/-- Extensionality via a.e. equality of $\sqrt{Q(x)} \mathbf{f}(x)$ on `E`. -/
theorem ext_cfc_sqrt_ae (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    {f g : MatrixWeightedVarLp p Q E}
    (h : (fun x ↦ (CFC.sqrt (Q x)).toEuclideanLin (f x)) =ᵐ[volume.restrict E]
      fun x ↦ (CFC.sqrt (Q x)).toEuclideanLin (g x)) : f = g :=
  ext_ae ((f.cfc_sqrt_coeFn_ae hQ_psd).symm.trans (h.trans (g.cfc_sqrt_coeFn_ae hQ_psd)))

noncomputable instance instNorm : Norm (MatrixWeightedVarLp p Q E) :=
  ⟨fun f ↦ (domLpNorm p E (fun x ↦ ‖f.toSqrtAEEqFun x‖)).toReal⟩

noncomputable instance instNNNorm : NNNorm (MatrixWeightedVarLp p Q E) :=
  ⟨fun f ↦ ⟨‖f‖, ENNReal.toReal_nonneg⟩⟩

/-- Definitional unfolding of the norm on `MatrixWeightedVarLp p Q E`. -/
lemma norm_def (f : MatrixWeightedVarLp p Q E) :
    ‖f‖ = (domLpNorm p E (fun x ↦ ‖f.toSqrtAEEqFun x‖)).toReal := rfl

/-- Extended norm formula `domLpNorm p E (fun x ↦ ‖f.toSqrtAEEqFun x‖) = ENNReal.ofReal ‖f‖`. -/
lemma domLpNorm_eq_ofReal_norm (f : MatrixWeightedVarLp p Q E) :
    domLpNorm p E (fun x ↦ ‖f.toSqrtAEEqFun x‖) = ENNReal.ofReal ‖f‖ := by
  rw [norm_def, ENNReal.ofReal_toReal f.domLpNorm_lt_top.ne]

/-- Norm characterization in terms of $\sqrt{Q(x)} \mathbf{f}(x)$. -/
lemma norm_eq_domLpNorm_cfc_sqrt (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (f : MatrixWeightedVarLp p Q E) :
    ‖f‖ = (domLpNorm p E (fun x ↦ ‖(CFC.sqrt (Q x)).toEuclideanLin (f x)‖)).toReal := by
  rw [norm_def]
  congr 1
  exact domLpNorm_congr_ae
    ((f.cfc_sqrt_coeFn_ae hQ_psd).symm.mono fun _ hx ↦ congrArg norm hx)

/-- Construct an element of `MatrixWeightedVarLp p Q E` from a vector field `f` such that
`x ↦ (CFC.sqrt (Q x)).toEuclideanLin (f x)` belongs to `(L^{p(\cdot)}(E))^n`. -/
noncomputable def ofFun (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : AEStronglyMeasurable (fun x ↦ (CFC.sqrt (Q x)).toEuclideanLin (f x))
        (volume.restrict E) ∧
      domLpNorm p E (fun x ↦ ‖(CFC.sqrt (Q x)).toEuclideanLin (f x)‖) < ⊤) :
    MatrixWeightedVarLp p Q E where
  toSqrtAEEqFun := AEEqFun.mk (fun x ↦ (CFC.sqrt (Q x)).toEuclideanLin (f x)) hf.1
  ae_range_mem := by
    have hae := AEEqFun.coeFn_mk (fun x ↦ (CFC.sqrt (Q x)).toEuclideanLin (f x)) hf.1
    filter_upwards [hae, hQ_psd] with x hx hQx j hj0
    rw [hx, toEuclideanLin_cfc_sqrt_symm (Q x),
      toEuclideanLin_cfc_sqrt_measurableEigenvector hQx j,
      hj0, Real.sqrt_zero, zero_smul, inner_zero_right]
  domLpNorm_lt_top := by
    have hae := AEEqFun.coeFn_mk (fun x ↦ (CFC.sqrt (Q x)).toEuclideanLin (f x)) hf.1
    have hnorm_ae :
        (fun x ↦ ‖(AEEqFun.mk (fun x ↦ (CFC.sqrt (Q x)).toEuclideanLin (f x)) hf.1) x‖) =ᵐ[
          volume.restrict E]
          fun x ↦ ‖(CFC.sqrt (Q x)).toEuclideanLin (f x)‖ :=
      hae.mono fun _ hx ↦ by dsimp only; rw [hx]
    rw [domLpNorm_congr_ae hnorm_ae]
    exact hf.2

/-- Almost-everywhere equality for `toSqrtAEEqFun` of `MatrixWeightedVarLp.ofFun`. -/
lemma toSqrtAEEqFun_ofFun (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : AEStronglyMeasurable (fun x ↦ (CFC.sqrt (Q x)).toEuclideanLin (f x))
        (volume.restrict E) ∧
      domLpNorm p E (fun x ↦ ‖(CFC.sqrt (Q x)).toEuclideanLin (f x)‖) < ⊤) :
    ((ofFun hQ_psd f hf : MatrixWeightedVarLp p Q E).toSqrtAEEqFun :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict E]
      fun x ↦ (CFC.sqrt (Q x)).toEuclideanLin (f x) :=
  AEEqFun.coeFn_mk _ hf.1

/-- Almost-everywhere equality of $\sqrt{Q} (\mathrm{ofFun}\, f)$ and $\sqrt{Q} f$ on `E`. -/
lemma cfc_sqrt_ofFun_ae (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : AEStronglyMeasurable (fun x ↦ (CFC.sqrt (Q x)).toEuclideanLin (f x))
        (volume.restrict E) ∧
      domLpNorm p E (fun x ↦ ‖(CFC.sqrt (Q x)).toEuclideanLin (f x)‖) < ⊤) :
    (fun x ↦
        (CFC.sqrt (Q x)).toEuclideanLin ((ofFun hQ_psd f hf : MatrixWeightedVarLp p Q E) x)) =ᵐ[
        volume.restrict E]
      fun x ↦ (CFC.sqrt (Q x)).toEuclideanLin (f x) :=
  ((ofFun hQ_psd f hf).cfc_sqrt_coeFn_ae hQ_psd).trans (toSqrtAEEqFun_ofFun hQ_psd f hf)

/-- Norm formula for `MatrixWeightedVarLp.ofFun`. -/
lemma norm_ofFun (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : AEStronglyMeasurable (fun x ↦ (CFC.sqrt (Q x)).toEuclideanLin (f x))
        (volume.restrict E) ∧
      domLpNorm p E (fun x ↦ ‖(CFC.sqrt (Q x)).toEuclideanLin (f x)‖) < ⊤) :
    ‖ofFun hQ_psd f hf‖ =
      (domLpNorm p E (fun x ↦ ‖(CFC.sqrt (Q x)).toEuclideanLin (f x)‖)).toReal := by
  rw [norm_def]
  congr 1
  exact domLpNorm_congr_ae
    ((toSqrtAEEqFun_ofFun hQ_psd f hf).mono fun _ hx ↦ by dsimp only; rw [hx])

/-- If $\gamma^{1/2} = \|Q\|_{\mathrm{op}}^{1/2} \in L^{p(\cdot)}(E)$, $Q$ is a.e. measurable
and PSD on `E`, and `ξ` is bounded a.e. on `E`, then `x ↦ (CFC.sqrt (Q x)).toEuclideanLin (ξ x)`
has finite $L^{p(\cdot)}(E)$ norm. -/
lemma mem_matrixWeightedVarLp_of_ae_bound (hp : IsDomExponent E p)
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖))
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hξ_meas : AEStronglyMeasurable ξ (volume.restrict E))
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ᵐ x ∂(volume.restrict E), ‖ξ x‖ ≤ M) :
    AEStronglyMeasurable (fun x ↦ (CFC.sqrt (Q x)).toEuclideanLin (ξ x)) (volume.restrict E) ∧
      domLpNorm p E (fun x ↦ ‖(CFC.sqrt (Q x)).toEuclideanLin (ξ x)‖) < ⊤ := by
  have hsqrt_meas : AEMeasurable (fun x ↦ CFC.sqrt (Q x)) (volume.restrict E) :=
    Matrix.measurable_cfc_sqrt.comp_aemeasurable hQ_meas
  refine ⟨aemeasurable_toEuclideanLin_apply hsqrt_meas hξ_meas, ?_⟩
  have hle : (fun x ↦ ENNReal.ofReal |‖(CFC.sqrt (Q x)).toEuclideanLin (ξ x)‖|) ≤ᵐ[
      volume.restrict E]
      fun x ↦ ENNReal.ofReal |(M • fun y ↦ Real.sqrt ‖Q y‖) x| := by
    filter_upwards [hQ_psd, hbd] with x hQx hξx
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg (norm_nonneg _), Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hM,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq := hQx.norm_toEuclideanLin_cfc_sqrt_sq_le (ξ x)
    have hmul_sq : ‖(CFC.sqrt (Q x)).toEuclideanLin (ξ x)‖ ^ 2 ≤ (Real.sqrt ‖Q x‖ * M) ^ 2 := by
      calc ‖(CFC.sqrt (Q x)).toEuclideanLin (ξ x)‖ ^ 2
          ≤ ‖Q x‖ * ‖ξ x‖ ^ 2 := hsq
        _ ≤ ‖Q x‖ * M ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hξx 2) (norm_nonneg _)
        _ = (Real.sqrt ‖Q x‖ * M) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    have hlin : ‖(CFC.sqrt (Q x)).toEuclideanLin (ξ x)‖ ≤ Real.sqrt ‖Q x‖ * M :=
      le_of_sq_le_sq hmul_sq (mul_nonneg (Real.sqrt_nonneg _) hM)
    exact hlin.trans (le_of_eq (mul_comm _ _))
  have hnorm_le : domLpNorm p E (fun x ↦ ‖(CFC.sqrt (Q x)).toEuclideanLin (ξ x)‖) ≤
      domLpNorm p E (M • fun x ↦ Real.sqrt ‖Q x‖) :=
    domLpNormENNReal_mono_ae hle
  rw [domLpNorm_smul hp M] at hnorm_le
  exact hnorm_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hγ.2)

section AlgebraicInstances

variable [hp : Fact (IsDomExponent E p)]

noncomputable instance instZero : Zero (MatrixWeightedVarLp p Q E) where
  zero :=
    { toSqrtAEEqFun := 0
      ae_range_mem := by
        filter_upwards [AEEqFun.coeFn_zero (α := EuclideanSpace ℝ (Fin n))
          (β := EuclideanSpace ℝ (Fin n)) (μ := volume.restrict E)] with x hx j _
        rw [hx, Pi.zero_apply, inner_zero_left]
      domLpNorm_lt_top := by
        have hae : (fun x ↦ ‖((0 : EuclideanSpace ℝ (Fin n) →ₘ[volume.restrict E]
            EuclideanSpace ℝ (Fin n)) x)‖) =ᵐ[volume.restrict E] 0 :=
          AEEqFun.coeFn_zero.mono fun _ hx ↦ by dsimp only; rw [hx]; simp
        rw [domLpNorm_congr_ae hae, domLpNorm_zero hp.out]
        exact ENNReal.zero_lt_top }

noncomputable instance instAdd : Add (MatrixWeightedVarLp p Q E) where
  add f g :=
    { toSqrtAEEqFun := f.toSqrtAEEqFun + g.toSqrtAEEqFun
      ae_range_mem := by
        filter_upwards [AEEqFun.coeFn_add f.toSqrtAEEqFun g.toSqrtAEEqFun, f.ae_range_mem,
          g.ae_range_mem] with x hadd hf hg j hj0
        rw [hadd, Pi.add_apply, inner_add_left, hf j hj0, hg j hj0, add_zero]
      domLpNorm_lt_top := by
        have hle : (fun x ↦ ENNReal.ofReal |‖(f.toSqrtAEEqFun + g.toSqrtAEEqFun) x‖|) ≤ᵐ[
            volume.restrict E]
            fun x ↦ ENNReal.ofReal |(‖f.toSqrtAEEqFun x‖ + ‖g.toSqrtAEEqFun x‖)| := by
          filter_upwards [AEEqFun.coeFn_add f.toSqrtAEEqFun g.toSqrtAEEqFun] with x hx
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_of_nonneg (norm_nonneg _),
            abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), hx, Pi.add_apply]
          exact norm_add_le _ _
        have h1 : AEStronglyMeasurable (fun x ↦ ‖f.toSqrtAEEqFun x‖) (volume.restrict E) :=
          f.toSqrtAEEqFun.aestronglyMeasurable.norm
        have h2 : AEStronglyMeasurable (fun x ↦ ‖g.toSqrtAEEqFun x‖) (volume.restrict E) :=
          g.toSqrtAEEqFun.aestronglyMeasurable.norm
        have hmono : domLpNorm p E (fun x ↦ ‖(f.toSqrtAEEqFun + g.toSqrtAEEqFun) x‖) ≤
            domLpNorm p E (fun x ↦ ‖f.toSqrtAEEqFun x‖ + ‖g.toSqrtAEEqFun x‖) :=
          domLpNormENNReal_mono_ae hle
        exact hmono.trans_lt ((domLpNorm_add_le hp.out h1 h2).trans_lt
          (ENNReal.add_lt_top.mpr ⟨f.domLpNorm_lt_top, g.domLpNorm_lt_top⟩)) }

noncomputable instance instNeg : Neg (MatrixWeightedVarLp p Q E) where
  neg f :=
    { toSqrtAEEqFun := -f.toSqrtAEEqFun
      ae_range_mem := by
        filter_upwards [AEEqFun.coeFn_neg f.toSqrtAEEqFun, f.ae_range_mem] with x hneg hf j hj0
        rw [hneg, Pi.neg_apply, inner_neg_left, hf j hj0, neg_zero]
      domLpNorm_lt_top := by
        have hae : (fun x ↦ ‖(-f.toSqrtAEEqFun) x‖) =ᵐ[volume.restrict E]
            fun x ↦ ‖f.toSqrtAEEqFun x‖ :=
          AEEqFun.coeFn_neg f.toSqrtAEEqFun |>.mono fun _ hx ↦ by dsimp only; rw [hx]; simp
        rw [domLpNorm_congr_ae hae]
        exact f.domLpNorm_lt_top }

noncomputable instance instSub : Sub (MatrixWeightedVarLp p Q E) where
  sub f g :=
    { toSqrtAEEqFun := f.toSqrtAEEqFun - g.toSqrtAEEqFun
      ae_range_mem := by
        filter_upwards [AEEqFun.coeFn_sub f.toSqrtAEEqFun g.toSqrtAEEqFun, f.ae_range_mem,
          g.ae_range_mem] with x hsub hf hg j hj0
        rw [hsub, Pi.sub_apply, inner_sub_left, hf j hj0, hg j hj0, sub_zero]
      domLpNorm_lt_top := by
        have hle : (fun x ↦ ENNReal.ofReal |‖(f.toSqrtAEEqFun - g.toSqrtAEEqFun) x‖|) ≤ᵐ[
            volume.restrict E]
            fun x ↦ ENNReal.ofReal |(‖f.toSqrtAEEqFun x‖ + ‖g.toSqrtAEEqFun x‖)| := by
          filter_upwards [AEEqFun.coeFn_sub f.toSqrtAEEqFun g.toSqrtAEEqFun] with x hx
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_of_nonneg (norm_nonneg _),
            abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), hx, Pi.sub_apply]
          exact norm_sub_le _ _
        have h1 : AEStronglyMeasurable (fun x ↦ ‖f.toSqrtAEEqFun x‖) (volume.restrict E) :=
          f.toSqrtAEEqFun.aestronglyMeasurable.norm
        have h2 : AEStronglyMeasurable (fun x ↦ ‖g.toSqrtAEEqFun x‖) (volume.restrict E) :=
          g.toSqrtAEEqFun.aestronglyMeasurable.norm
        exact (domLpNormENNReal_mono_ae hle).trans_lt
          ((domLpNorm_add_le hp.out h1 h2).trans_lt
            (ENNReal.add_lt_top.mpr ⟨f.domLpNorm_lt_top, g.domLpNorm_lt_top⟩)) }

noncomputable instance instSMul : SMul ℝ (MatrixWeightedVarLp p Q E) where
  smul c f :=
    { toSqrtAEEqFun := c • f.toSqrtAEEqFun
      ae_range_mem := by
        filter_upwards [AEEqFun.coeFn_smul c f.toSqrtAEEqFun, f.ae_range_mem] with x hsm hf j hj0
        rw [hsm, Pi.smul_apply, real_inner_smul_left, hf j hj0, mul_zero]
      domLpNorm_lt_top := by
        have hae : (fun x ↦ ENNReal.ofReal |‖(c • f.toSqrtAEEqFun) x‖|) =ᵐ[volume.restrict E]
            fun x ↦ ENNReal.ofReal |(c • fun y ↦ ‖f.toSqrtAEEqFun y‖) x| :=
          (AEEqFun.coeFn_smul c f.toSqrtAEEqFun).mono fun x hx ↦ by
            dsimp only
            congr 1
            simp [hx, norm_smul, abs_mul]
        rw [domLpNorm_def, domLpNormENNReal_congr_ae hae, ← domLpNorm_def, domLpNorm_smul hp.out c]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.domLpNorm_lt_top }

@[simp]
lemma toSqrtAEEqFun_zero : (0 : MatrixWeightedVarLp p Q E).toSqrtAEEqFun = 0 := rfl

@[simp]
lemma toSqrtAEEqFun_add (f g : MatrixWeightedVarLp p Q E) :
    (f + g).toSqrtAEEqFun = f.toSqrtAEEqFun + g.toSqrtAEEqFun := rfl

omit hp in
@[simp]
lemma toSqrtAEEqFun_neg (f : MatrixWeightedVarLp p Q E) :
    (-f).toSqrtAEEqFun = -f.toSqrtAEEqFun := rfl

@[simp]
lemma toSqrtAEEqFun_sub (f g : MatrixWeightedVarLp p Q E) :
    (f - g).toSqrtAEEqFun = f.toSqrtAEEqFun - g.toSqrtAEEqFun := rfl

@[simp]
lemma toSqrtAEEqFun_smul (c : ℝ) (f : MatrixWeightedVarLp p Q E) :
    (c • f).toSqrtAEEqFun = c • f.toSqrtAEEqFun := rfl

noncomputable instance instAddCommGroup : AddCommGroup (MatrixWeightedVarLp p Q E) where
  add_assoc f g h := by ext1; exact add_assoc _ _ _
  zero_add f := by ext1; rw [toSqrtAEEqFun_add, toSqrtAEEqFun_zero, zero_add]
  add_zero f := by ext1; rw [toSqrtAEEqFun_add, toSqrtAEEqFun_zero, add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by
    ext1; rw [toSqrtAEEqFun_add, toSqrtAEEqFun_neg, toSqrtAEEqFun_zero, neg_add_cancel]
  add_comm f g := by ext1; exact add_comm _ _
  sub_eq_add_neg f g := by ext1; exact sub_eq_add_neg _ _

noncomputable instance instModule : Module ℝ (MatrixWeightedVarLp p Q E) where
  one_smul f := by ext1; exact one_smul ℝ _
  mul_smul c d f := by ext1; exact mul_smul c d _
  smul_zero c := by ext1; rw [toSqrtAEEqFun_smul, toSqrtAEEqFun_zero, smul_zero]
  smul_add c f g := by ext1; exact smul_add c _ _
  add_smul c d f := by ext1; exact add_smul c d _
  zero_smul f := by ext1; rw [toSqrtAEEqFun_smul, toSqrtAEEqFun_zero, zero_smul]

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (MatrixWeightedVarLp p Q E) :=
  fast_instance%
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by
        rw [norm_def, toSqrtAEEqFun_zero]
        have hae : (fun x ↦ ‖((0 : EuclideanSpace ℝ (Fin n) →ₘ[volume.restrict E]
            EuclideanSpace ℝ (Fin n)) x)‖) =ᵐ[volume.restrict E] 0 :=
          AEEqFun.coeFn_zero.mono fun _ hx ↦ by dsimp only; rw [hx]; simp
        rw [domLpNorm_congr_ae hae, domLpNorm_zero hp.out, ENNReal.toReal_zero]
      neg' := fun f ↦ by
        rw [norm_def, norm_def, toSqrtAEEqFun_neg]
        have hae : (fun x ↦ ‖(-f.toSqrtAEEqFun) x‖) =ᵐ[volume.restrict E]
            fun x ↦ ‖f.toSqrtAEEqFun x‖ :=
          AEEqFun.coeFn_neg f.toSqrtAEEqFun |>.mono fun _ hx ↦ by dsimp only; rw [hx]; simp
        rw [domLpNorm_congr_ae hae]
      add_le' := fun f g ↦ by
        rw [norm_def, norm_def, norm_def, toSqrtAEEqFun_add,
          ← ENNReal.toReal_add f.domLpNorm_lt_top.ne g.domLpNorm_lt_top.ne]
        refine ENNReal.toReal_mono
          (ENNReal.add_lt_top.mpr ⟨f.domLpNorm_lt_top, g.domLpNorm_lt_top⟩).ne ?_
        have hle : (fun x ↦ ENNReal.ofReal |‖(f.toSqrtAEEqFun + g.toSqrtAEEqFun) x‖|) ≤ᵐ[
            volume.restrict E]
            fun x ↦ ENNReal.ofReal |(‖f.toSqrtAEEqFun x‖ + ‖g.toSqrtAEEqFun x‖)| := by
          filter_upwards [AEEqFun.coeFn_add f.toSqrtAEEqFun g.toSqrtAEEqFun] with x hx
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_of_nonneg (norm_nonneg _),
            abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), hx, Pi.add_apply]
          exact norm_add_le _ _
        have h1 : AEStronglyMeasurable (fun x ↦ ‖f.toSqrtAEEqFun x‖) (volume.restrict E) :=
          f.toSqrtAEEqFun.aestronglyMeasurable.norm
        have h2 : AEStronglyMeasurable (fun x ↦ ‖g.toSqrtAEEqFun x‖) (volume.restrict E) :=
          g.toSqrtAEEqFun.aestronglyMeasurable.norm
        exact (domLpNormENNReal_mono_ae hle).trans (domLpNorm_add_le hp.out h1 h2)
      eq_zero_of_map_eq_zero' := fun f hf ↦ by
        rw [norm_def, ENNReal.toReal_eq_zero_iff] at hf
        rcases hf with h0 | htop
        · have hae : (fun x ↦ ‖f.toSqrtAEEqFun x‖) =ᵐ[volume.restrict E] 0 :=
            (domLpNorm_eq_zero_iff hp.out f.toSqrtAEEqFun.aestronglyMeasurable.norm).mp h0
          have h0ae : ((0 : EuclideanSpace ℝ (Fin n) →ₘ[volume.restrict E]
              EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →
              EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict E] 0 :=
            AEEqFun.coeFn_zero
          refine ext_ae (hae.and h0ae |>.mono fun x ⟨hx, h0x⟩ ↦ ?_)
          change f.toSqrtAEEqFun x = (0 : EuclideanSpace ℝ (Fin n) →ₘ[volume.restrict E]
            EuclideanSpace ℝ (Fin n)) x
          rw [h0x]
          exact norm_eq_zero.mp hx
        · exact absurd htop f.domLpNorm_lt_top.ne }

noncomputable instance instNormedSpace : NormedSpace ℝ (MatrixWeightedVarLp p Q E) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, toSqrtAEEqFun_smul]
    have hae : (fun x ↦ ENNReal.ofReal |‖(c • f.toSqrtAEEqFun) x‖|) =ᵐ[volume.restrict E]
        fun x ↦ ENNReal.ofReal |(c • fun y ↦ ‖f.toSqrtAEEqFun y‖) x| :=
      (AEEqFun.coeFn_smul c f.toSqrtAEEqFun).mono fun x hx ↦ by
        dsimp only
        congr 1
        simp [hx, norm_smul, abs_mul]
    rw [domLpNorm_def, domLpNormENNReal_congr_ae hae, ← domLpNorm_def, domLpNorm_smul hp.out c,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c)]
    exact le_rfl

/-- Distance characterization for `MatrixWeightedVarLp p Q E`. -/
lemma dist_def (f g : MatrixWeightedVarLp p Q E) :
    dist f g = (domLpNorm p E (fun x ↦ ‖(f - g).toSqrtAEEqFun x‖)).toReal := by
  rw [dist_eq_norm, norm_def]

/-- Congruence for `MatrixWeightedVarLp.ofFun` under addition. -/
lemma ofFun_add (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : AEStronglyMeasurable (fun x ↦ (CFC.sqrt (Q x)).toEuclideanLin (f x))
        (volume.restrict E) ∧
      domLpNorm p E (fun x ↦ ‖(CFC.sqrt (Q x)).toEuclideanLin (f x)‖) < ⊤)
    (hg : AEStronglyMeasurable (fun x ↦ (CFC.sqrt (Q x)).toEuclideanLin (g x))
        (volume.restrict E) ∧
      domLpNorm p E (fun x ↦ ‖(CFC.sqrt (Q x)).toEuclideanLin (g x)‖) < ⊤)
    (hfg : AEStronglyMeasurable (fun x ↦ (CFC.sqrt (Q x)).toEuclideanLin (f x + g x))
        (volume.restrict E) ∧
      domLpNorm p E (fun x ↦ ‖(CFC.sqrt (Q x)).toEuclideanLin (f x + g x)‖) < ⊤) :
    ofFun hQ_psd (fun x ↦ f x + g x) hfg = ofFun hQ_psd f hf + ofFun hQ_psd g hg := by
  refine ext_ae ?_
  rw [toSqrtAEEqFun_add]
  filter_upwards [toSqrtAEEqFun_ofFun hQ_psd _ hfg,
    AEEqFun.coeFn_add (ofFun hQ_psd f hf).toSqrtAEEqFun (ofFun hQ_psd g hg).toSqrtAEEqFun,
    toSqrtAEEqFun_ofFun hQ_psd f hf, toSqrtAEEqFun_ofFun hQ_psd g hg] with x hx1 hx2 hxf hxg
  rw [hx1, hx2, Pi.add_apply, hxf, hxg, map_add]

/-- Congruence for `MatrixWeightedVarLp.ofFun` under scalar multiplication. -/
lemma ofFun_smul (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef) (c : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : AEStronglyMeasurable (fun x ↦ (CFC.sqrt (Q x)).toEuclideanLin (f x))
        (volume.restrict E) ∧
      domLpNorm p E (fun x ↦ ‖(CFC.sqrt (Q x)).toEuclideanLin (f x)‖) < ⊤)
    (hcf : AEStronglyMeasurable (fun x ↦ (CFC.sqrt (Q x)).toEuclideanLin (c • f x))
        (volume.restrict E) ∧
      domLpNorm p E (fun x ↦ ‖(CFC.sqrt (Q x)).toEuclideanLin (c • f x)‖) < ⊤) :
    ofFun hQ_psd (fun x ↦ c • f x) hcf = c • ofFun hQ_psd f hf := by
  refine ext_ae ?_
  rw [toSqrtAEEqFun_smul]
  filter_upwards [toSqrtAEEqFun_ofFun hQ_psd _ hcf,
    AEEqFun.coeFn_smul c (ofFun hQ_psd f hf).toSqrtAEEqFun,
    toSqrtAEEqFun_ofFun hQ_psd f hf] with x hx1 hx2 hxf
  rw [hx1, hx2, Pi.smul_apply, hxf, LinearMap.map_smul]

end AlgebraicInstances

end MatrixWeightedVarLp

end MatrixWeightedSpace

section EigenbasisDecomposition

variable {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
  {Q : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {E : Set (EuclideanSpace ℝ (Fin n))}

/-- The $j$-th eigenbasis scalar weight $\lambda_j(x)^{1/2} = \sqrt{\lambda_j(Q(x))}$. -/
noncomputable def eigSqrtWeight (Q : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ Real.sqrt (Matrix.measurableEigenvalues (Q x) j)

/-- Definitional unfolding of `eigSqrtWeight`. -/
lemma eigSqrtWeight_apply (Q : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    eigSqrtWeight Q j x = Real.sqrt (Matrix.measurableEigenvalues (Q x) j) := rfl

/-- Strong a.e. measurability of `eigSqrtWeight Q j` whenever `Q` is a.e. measurable. -/
lemma aestronglyMeasurable_eigSqrtWeight (hQ_meas : AEMeasurable Q (volume.restrict E))
    (j : Fin n) : AEStronglyMeasurable (eigSqrtWeight Q j) (volume.restrict E) :=
  ((Real.continuous_sqrt.measurable.comp
    (Matrix.measurable_measurableEigenvalues j)).comp_aemeasurable hQ_meas).aestronglyMeasurable

/-- When $\gamma^{1/2} \in L^{p(\cdot)}(E)$ and $Q$ is a.e. measurable and PSD on `E`, each
eigenvalue square root $\lambda_j^{1/2}$ lies in $L^{p(\cdot)}(E)$. -/
lemma memDomVarLp_eigSqrtWeight (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖)) (j : Fin n) :
    MemDomVarLp p E (eigSqrtWeight Q j) := by
  refine ⟨aestronglyMeasurable_eigSqrtWeight hQ_meas j, ?_⟩
  have hle : (fun x ↦ ENNReal.ofReal |eigSqrtWeight Q j x|) ≤ᵐ[volume.restrict E]
      fun x ↦ ENNReal.ofReal |Real.sqrt ‖Q x‖| := by
    filter_upwards [hQ_psd] with x hQx
    refine ENNReal.ofReal_le_ofReal ?_
    rw [eigSqrtWeight_apply, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hQx.measurableEigenvalues_le_l2OpNorm j)
  exact (domLpNormENNReal_mono_ae hle).trans_lt hγ.2

/-- The $j$-th eigenframe component $\tilde{f}_j \in L^{p(\cdot)}(\lambda_j^{1/2}; E)$
(`Main equation \eqref{vf:decomp}`): represented by `x ↦ ⟪f.toSqrtAEEqFun x, e_j x⟫_ℝ`. -/
noncomputable def MatrixWeightedVarLp.toCoord (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (f : MatrixWeightedVarLp p Q E) (j : Fin n) :
    WeightedVarLp p (eigSqrtWeight Q j) E :=
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ ⟪f.toSqrtAEEqFun x, Matrix.measurableEigenvector (Q x) j⟫_ℝ
  have hmeas : AEStronglyMeasurable g (volume.restrict E) :=
    (continuous_inner.measurable.comp_aemeasurable
      (f.toSqrtAEEqFun.aestronglyMeasurable.aemeasurable.prodMk
        ((Matrix.measurable_measurableEigenvector j).comp_aemeasurable
          hQ_meas))).aestronglyMeasurable
  have hg_mem : MemDomVarLp p E g := by
    refine ⟨hmeas, ?_⟩
    have hle : (fun x ↦ ENNReal.ofReal |g x|) ≤ᵐ[volume.restrict E]
        fun x ↦ ENNReal.ofReal |‖f.toSqrtAEEqFun x‖| := by
      filter_upwards [hQ_psd] with x hQx
      refine ENNReal.ofReal_le_ofReal ?_
      have hnorm1 : ‖Matrix.measurableEigenvector (Q x) j‖ = 1 :=
        (Matrix.orthonormal_measurableEigenvector hQx.isHermitian).1 j
      simpa [g, hnorm1, abs_of_nonneg (norm_nonneg _)] using
        abs_real_inner_le_norm (f.toSqrtAEEqFun x) (Matrix.measurableEigenvector (Q x) j)
    exact (domLpNormENNReal_mono_ae hle).trans_lt f.domLpNorm_lt_top
  { toVarLp := VarLp.ofFun g hg_mem
    ae_zero_of_weight_zero := by
      filter_upwards [VarLp.coeFn_ofFun g hg_mem, hQ_psd, f.ae_range_mem] with x hx hQx hrange hv0
      have hnonneg : 0 ≤ Matrix.measurableEigenvalues (Q x) j :=
        hQx.measurableEigenvalues_nonneg j
      have hj0 : Matrix.measurableEigenvalues (Q x) j = 0 := by
        simpa [eigSqrtWeight_apply, Real.sqrt_eq_zero hnonneg] using hv0
      rw [hx]
      exact hrange j hj0 }

/-- Almost-everywhere equality for `(toCoord ... f j).toVarLp`. -/
lemma MatrixWeightedVarLp.toVarLp_toCoord_ae (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (f : MatrixWeightedVarLp p Q E) (j : Fin n) :
    ((f.toCoord hQ_meas hQ_psd j).toVarLp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict E]
      fun x ↦ ⟪f.toSqrtAEEqFun x, Matrix.measurableEigenvector (Q x) j⟫_ℝ := by
  dsimp only [MatrixWeightedVarLp.toCoord]
  exact VarLp.coeFn_ofFun _ _

/-- Component norm bound `‖toCoord f j‖ ≤ ‖f‖`. -/
theorem MatrixWeightedVarLp.norm_toCoord_le (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (f : MatrixWeightedVarLp p Q E) (j : Fin n) :
    ‖f.toCoord hQ_meas hQ_psd j‖ ≤ ‖f‖ := by
  rw [WeightedVarLp.norm_def, VarLp.norm_def, MatrixWeightedVarLp.norm_def]
  refine ENNReal.toReal_mono f.domLpNorm_lt_top.ne ?_
  have hle : (fun x ↦ ENNReal.ofReal |(f.toCoord hQ_meas hQ_psd j).toVarLp x|) ≤ᵐ[
      volume.restrict E]
      fun x ↦ ENNReal.ofReal |‖f.toSqrtAEEqFun x‖| := by
    filter_upwards [f.toVarLp_toCoord_ae hQ_meas hQ_psd j, hQ_psd] with x hx hQx
    refine ENNReal.ofReal_le_ofReal ?_
    have hnorm1 : ‖Matrix.measurableEigenvector (Q x) j‖ = 1 :=
      (Matrix.orthonormal_measurableEigenvector hQx.isHermitian).1 j
    rw [hx, abs_of_nonneg (norm_nonneg _)]
    simpa [hnorm1] using
      abs_real_inner_le_norm (f.toSqrtAEEqFun x) (Matrix.measurableEigenvector (Q x) j)
  exact domLpNormENNReal_mono_ae hle

private lemma aestronglyMeasurable_ofCoord_sum (hQ_meas : AEMeasurable Q (volume.restrict E))
    (h : ∀ j : Fin n, WeightedVarLp p (eigSqrtWeight Q j) E) :
    AEStronglyMeasurable
      (fun x ↦ ∑ j : Fin n, (h j).toVarLp x • Matrix.measurableEigenvector (Q x) j)
      (volume.restrict E) :=
  (Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦
    ((h j).toVarLp.aestronglyMeasurable.aemeasurable.smul
      ((Matrix.measurable_measurableEigenvector j).comp_aemeasurable
        hQ_meas)).aestronglyMeasurable).congr
    (ae_of_all _ fun x ↦ by simp)

variable [hp : Fact (IsDomExponent E p)]

/-- Additivity of `MatrixWeightedVarLp.toCoord`. -/
lemma MatrixWeightedVarLp.toCoord_add (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (f g : MatrixWeightedVarLp p Q E) (j : Fin n) :
    (f + g).toCoord hQ_meas hQ_psd j =
      f.toCoord hQ_meas hQ_psd j + g.toCoord hQ_meas hQ_psd j := by
  refine WeightedVarLp.ext_ae ?_
  filter_upwards [(f + g).toVarLp_toCoord_ae hQ_meas hQ_psd j,
    VarLp.coeFn_add (f.toCoord hQ_meas hQ_psd j).toVarLp (g.toCoord hQ_meas hQ_psd j).toVarLp,
    f.toVarLp_toCoord_ae hQ_meas hQ_psd j, g.toVarLp_toCoord_ae hQ_meas hQ_psd j,
    AEEqFun.coeFn_add f.toSqrtAEEqFun g.toSqrtAEEqFun] with x hfg hvar hf hg hadd
  rw [hfg, WeightedVarLp.toVarLp_add, hvar, Pi.add_apply, hf, hg, toSqrtAEEqFun_add, hadd,
    Pi.add_apply, inner_add_left]

/-- Homogeneity of `MatrixWeightedVarLp.toCoord`. -/
lemma MatrixWeightedVarLp.toCoord_smul (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (c : ℝ) (f : MatrixWeightedVarLp p Q E) (j : Fin n) :
    (c • f).toCoord hQ_meas hQ_psd j = c • f.toCoord hQ_meas hQ_psd j := by
  refine WeightedVarLp.ext_ae ?_
  filter_upwards [(c • f).toVarLp_toCoord_ae hQ_meas hQ_psd j,
    VarLp.coeFn_smul c (f.toCoord hQ_meas hQ_psd j).toVarLp,
    f.toVarLp_toCoord_ae hQ_meas hQ_psd j,
    AEEqFun.coeFn_smul c f.toSqrtAEEqFun] with x hcf hvar hf hsm
  rw [hcf, WeightedVarLp.toVarLp_smul, hvar, Pi.smul_apply, smul_eq_mul, hf, toSqrtAEEqFun_smul,
    hsm, Pi.smul_apply, real_inner_smul_left]

/-- Reconstruct an element of `MatrixWeightedVarLp p Q E` from its eigenframe coordinate family
`h : ∀ j : Fin n, WeightedVarLp p (eigSqrtWeight Q j) E`. -/
noncomputable def MatrixWeightedVarLp.ofCoord (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (h : ∀ j : Fin n, WeightedVarLp p (eigSqrtWeight Q j) E) :
    MatrixWeightedVarLp p Q E :=
  let S : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ ∑ j : Fin n, (h j).toVarLp x • Matrix.measurableEigenvector (Q x) j
  have hS_meas : AEStronglyMeasurable S (volume.restrict E) :=
    (Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦
      ((h j).toVarLp.aestronglyMeasurable.aemeasurable.smul
        ((Matrix.measurable_measurableEigenvector j).comp_aemeasurable
          hQ_meas)).aestronglyMeasurable).congr
      (ae_of_all _ fun x ↦ by dsimp only [S]; simp)
  { toSqrtAEEqFun := AEEqFun.mk S hS_meas
    ae_range_mem := by
      have hae := AEEqFun.coeFn_mk S hS_meas
      have hzero_all : ∀ᵐ x ∂(volume.restrict E), ∀ j : Fin n,
          eigSqrtWeight Q j x = 0 → (h j).toVarLp x = 0 :=
        ae_all_iff.mpr fun j ↦ (h j).ae_zero_of_weight_zero
      filter_upwards [hae, hQ_psd, hzero_all] with x hx hQx hzero j hj0
      have horth :=
        orthonormal_iff_ite.mp (Matrix.orthonormal_measurableEigenvector hQx.isHermitian)
      rw [hx]
      dsimp only [S]
      rw [sum_inner]
      have hterm : ∀ k : Fin n,
          ⟪(h k).toVarLp x • Matrix.measurableEigenvector (Q x) k,
            Matrix.measurableEigenvector (Q x) j⟫_ℝ =
            if k = j then (h j).toVarLp x else 0 := fun k ↦ by
        rw [real_inner_smul_left, horth k j]
        split_ifs with hkj
        · subst hkj; ring
        · ring
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hzero j (by simp [eigSqrtWeight_apply, hj0])
    domLpNorm_lt_top := by
      have hae := AEEqFun.coeFn_mk S hS_meas
      have hle : (fun x ↦ ENNReal.ofReal |‖(AEEqFun.mk S hS_meas) x‖|) ≤ᵐ[volume.restrict E]
          fun x ↦ ENNReal.ofReal (abs (∑ j : Fin n, |(h j).toVarLp x|)) := by
        filter_upwards [hae, hQ_psd] with x hx hQx
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ abs_nonneg _), hx]
        dsimp only [S]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        have hnorm1 : ‖Matrix.measurableEigenvector (Q x) j‖ = 1 :=
          (Matrix.orthonormal_measurableEigenvector hQx.isHermitian).1 j
        rw [norm_smul, Real.norm_eq_abs, hnorm1, mul_one]
      have hsum_bd : domLpNorm p E (fun x ↦ ∑ j : Fin n, |(h j).toVarLp x|) ≤
          ∑ j : Fin n, domLpNorm p E (fun x ↦ |(h j).toVarLp x|) :=
        domLpNorm_finset_sum_le hp.out Finset.univ (fun j x ↦ |(h j).toVarLp x|)
          fun j _ ↦ (h j).toVarLp.aestronglyMeasurable.norm
      have hterm_lt : ∑ j : Fin n, domLpNorm p E (fun x ↦ |(h j).toVarLp x|) < ⊤ := by
        rw [ENNReal.sum_lt_top]
        intro j _
        have hcon : domLpNorm p E (fun x ↦ |(h j).toVarLp x|) = domLpNorm p E (h j).toVarLp := by
          simp [domLpNorm_def]
        rw [hcon]
        exact (h j).toVarLp.domLpNorm_lt_top
      exact (domLpNormENNReal_mono_ae hle).trans_lt (hsum_bd.trans_lt hterm_lt) }

lemma MatrixWeightedVarLp.ofCoord_toCoord (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (f : MatrixWeightedVarLp p Q E) :
    MatrixWeightedVarLp.ofCoord hQ_meas hQ_psd (f.toCoord hQ_meas hQ_psd) = f := by
  refine MatrixWeightedVarLp.ext_ae ?_
  have hS_meas := aestronglyMeasurable_ofCoord_sum hQ_meas (f.toCoord hQ_meas hQ_psd)
  have hmk := AEEqFun.coeFn_mk
    (fun x ↦ ∑ j : Fin n,
      (f.toCoord hQ_meas hQ_psd j).toVarLp x • Matrix.measurableEigenvector (Q x) j) hS_meas
  have hcoord : ∀ᵐ x ∂(volume.restrict E), ∀ j : Fin n,
      (f.toCoord hQ_meas hQ_psd j).toVarLp x =
        ⟪Matrix.measurableEigenvector (Q x) j, f.toSqrtAEEqFun x⟫_ℝ :=
    ae_all_iff.mpr fun j ↦ (f.toVarLp_toCoord_ae hQ_meas hQ_psd j).mono fun x hx ↦ by
      rw [hx, real_inner_comm]
  filter_upwards [hmk, hQ_psd, hcoord] with x hx hQx hj
  change (AEEqFun.mk _ hS_meas) x = f.toSqrtAEEqFun x
  rw [hx]
  have hsum : (∑ j : Fin n,
      (f.toCoord hQ_meas hQ_psd j).toVarLp x • Matrix.measurableEigenvector (Q x) j) =
      ∑ j : Fin n,
        ⟪Matrix.measurableEigenvector (Q x) j, f.toSqrtAEEqFun x⟫_ℝ •
          Matrix.measurableEigenvector (Q x) j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hj j]
  rw [hsum]
  exact Matrix.sum_inner_smul_measurableEigenvector hQx.isHermitian (f.toSqrtAEEqFun x)

lemma MatrixWeightedVarLp.toCoord_ofCoord (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (h : ∀ j : Fin n, WeightedVarLp p (eigSqrtWeight Q j) E) (j : Fin n) :
    (MatrixWeightedVarLp.ofCoord hQ_meas hQ_psd h).toCoord hQ_meas hQ_psd j = h j := by
  refine WeightedVarLp.ext_ae ?_
  have hS_meas := aestronglyMeasurable_ofCoord_sum hQ_meas h
  have hmk := AEEqFun.coeFn_mk
    (fun x ↦ ∑ k : Fin n, (h k).toVarLp x • Matrix.measurableEigenvector (Q x) k) hS_meas
  filter_upwards [(MatrixWeightedVarLp.ofCoord hQ_meas hQ_psd h).toVarLp_toCoord_ae hQ_meas
    hQ_psd j, hmk, hQ_psd] with x hx1 hx2 hQx
  rw [hx1]
  have h2 : (MatrixWeightedVarLp.ofCoord hQ_meas hQ_psd h).toSqrtAEEqFun x =
      ∑ k : Fin n, (h k).toVarLp x • Matrix.measurableEigenvector (Q x) k := hx2
  rw [h2, sum_inner]
  have horth := orthonormal_iff_ite.mp (Matrix.orthonormal_measurableEigenvector hQx.isHermitian)
  have hterm : ∀ k : Fin n,
      ⟪(h k).toVarLp x • Matrix.measurableEigenvector (Q x) k,
        Matrix.measurableEigenvector (Q x) j⟫_ℝ =
        if k = j then (h j).toVarLp x else 0 := fun k ↦ by
    rw [real_inner_smul_left, horth k j]
    split_ifs with hkj
    · subst hkj; ring
    · ring
  simp_rw [hterm]
  simp

/-- Upper bound `‖f‖ ≤ ∑ j, ‖toCoord f j‖` (`\eqref{ineq:1}` upper half). -/
theorem MatrixWeightedVarLp.norm_le_sum_norm_toCoord
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (f : MatrixWeightedVarLp p Q E) :
    ‖f‖ ≤ ∑ j : Fin n, ‖f.toCoord hQ_meas hQ_psd j‖ := by
  have hcoord : ∀ᵐ x ∂(volume.restrict E), ∀ j : Fin n,
      ⟪Matrix.measurableEigenvector (Q x) j, f.toSqrtAEEqFun x⟫_ℝ =
        (f.toCoord hQ_meas hQ_psd j).toVarLp x :=
    ae_all_iff.mpr fun j ↦ (f.toVarLp_toCoord_ae hQ_meas hQ_psd j).mono fun x hx ↦ by
      rw [real_inner_comm, hx]
  have hle : (fun x ↦ ENNReal.ofReal |‖f.toSqrtAEEqFun x‖|) ≤ᵐ[volume.restrict E]
      fun x ↦ ENNReal.ofReal (abs (∑ j : Fin n, |(f.toCoord hQ_meas hQ_psd j).toVarLp x|)) := by
    filter_upwards [hQ_psd, hcoord] with x hQx hj
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)]
    calc ‖f.toSqrtAEEqFun x‖
        = ‖∑ j : Fin n, ⟪Matrix.measurableEigenvector (Q x) j, f.toSqrtAEEqFun x⟫_ℝ •
            Matrix.measurableEigenvector (Q x) j‖ := by
            rw [Matrix.sum_inner_smul_measurableEigenvector hQx.isHermitian]
      _ ≤ ∑ j : Fin n, ‖⟪Matrix.measurableEigenvector (Q x) j, f.toSqrtAEEqFun x⟫_ℝ •
            Matrix.measurableEigenvector (Q x) j‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, |(f.toCoord hQ_meas hQ_psd j).toVarLp x| := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hnorm1 : ‖Matrix.measurableEigenvector (Q x) j‖ = 1 :=
              (Matrix.orthonormal_measurableEigenvector hQx.isHermitian).1 j
            rw [norm_smul, Real.norm_eq_abs, hnorm1, mul_one, hj j]
  have hsum_bd : domLpNorm p E (fun x ↦ ∑ j : Fin n, |(f.toCoord hQ_meas hQ_psd j).toVarLp x|) ≤
      ∑ j : Fin n, domLpNorm p E (fun x ↦ |(f.toCoord hQ_meas hQ_psd j).toVarLp x|) :=
    domLpNorm_finset_sum_le hp.out Finset.univ
      (fun j x ↦ |(f.toCoord hQ_meas hQ_psd j).toVarLp x|)
      fun j _ ↦ (f.toCoord hQ_meas hQ_psd j).toVarLp.aestronglyMeasurable.norm
  have hsum_eq : ∑ j : Fin n, domLpNorm p E (fun x ↦ |(f.toCoord hQ_meas hQ_psd j).toVarLp x|) =
      ∑ j : Fin n, ENNReal.ofReal ‖f.toCoord hQ_meas hQ_psd j‖ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcon : domLpNorm p E (fun x ↦ |(f.toCoord hQ_meas hQ_psd j).toVarLp x|) =
        domLpNorm p E (f.toCoord hQ_meas hQ_psd j).toVarLp := by
      simp [domLpNorm_def]
    rw [hcon, VarLp.domLpNorm_eq_ofReal_norm, WeightedVarLp.norm_def]
  have hnorm_enn : domLpNorm p E (fun x ↦ ‖f.toSqrtAEEqFun x‖) ≤
      ENNReal.ofReal (∑ j : Fin n, ‖f.toCoord hQ_meas hQ_psd j‖) := by
    calc domLpNorm p E (fun x ↦ ‖f.toSqrtAEEqFun x‖)
        ≤ ∑ j : Fin n, ENNReal.ofReal ‖f.toCoord hQ_meas hQ_psd j‖ :=
          (domLpNormENNReal_mono_ae hle).trans (hsum_bd.trans_eq hsum_eq)
      _ = ENNReal.ofReal (∑ j : Fin n, ‖f.toCoord hQ_meas hQ_psd j‖) :=
          (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ norm_nonneg _).symm
  rw [MatrixWeightedVarLp.norm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm_enn).trans_eq
    (ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ norm_nonneg _))

/-- Lower bound `(1/n) * ∑ j, ‖toCoord f j‖ ≤ ‖f‖` and upper bound `‖f‖ ≤ ∑ j, ‖toCoord f j‖`
(`\eqref{ineq:1}`). -/
theorem MatrixWeightedVarLp.norm_equiv_sum_toCoord
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (f : MatrixWeightedVarLp p Q E) :
    ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖f.toCoord hQ_meas hQ_psd j‖ ≤ ‖f‖) ∧
      (‖f‖ ≤ ∑ j : Fin n, ‖f.toCoord hQ_meas hQ_psd j‖) := by
  refine ⟨?_, f.norm_le_sum_norm_toCoord hQ_meas hQ_psd⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr hn)]
    calc ∑ j : Fin n, ‖f.toCoord hQ_meas hQ_psd j‖
        ≤ ∑ _j : Fin n, ‖f‖ := Finset.sum_le_sum fun j _ ↦ f.norm_toCoord_le hQ_meas hQ_psd j
      _ = (n : ℝ) * ‖f‖ := by simp

/-- Continuous linear equivalence between `MatrixWeightedVarLp p Q E` and the finite product
`∀ j : Fin n, WeightedVarLp p (eigSqrtWeight Q j) E` (`Theorem \ref{LQsepcomplete}`). -/
noncomputable def MatrixWeightedVarLp.toProdContinuousEquiv
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef) :
    MatrixWeightedVarLp p Q E ≃L[ℝ] (∀ j : Fin n, WeightedVarLp p (eigSqrtWeight Q j) E) :=
  let toCLM : MatrixWeightedVarLp p Q E →L[ℝ]
      (∀ j : Fin n, WeightedVarLp p (eigSqrtWeight Q j) E) :=
    LinearMap.mkContinuous
      { toFun := fun f j ↦ f.toCoord hQ_meas hQ_psd j
        map_add' := fun f g ↦ funext fun j ↦ f.toCoord_add hQ_meas hQ_psd g j
        map_smul' := fun c f ↦ funext fun j ↦ f.toCoord_smul hQ_meas hQ_psd c j }
      1 fun f ↦ by
        rw [one_mul]
        exact (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun j ↦
          f.norm_toCoord_le hQ_meas hQ_psd j
  let invLM : (∀ j : Fin n, WeightedVarLp p (eigSqrtWeight Q j) E) →ₗ[ℝ]
      MatrixWeightedVarLp p Q E :=
    { toFun := MatrixWeightedVarLp.ofCoord hQ_meas hQ_psd
      map_add' := fun h₁ h₂ ↦ by
        apply MatrixWeightedVarLp.ext_ae
        have hS12 := aestronglyMeasurable_ofCoord_sum hQ_meas (h₁ + h₂)
        have hS1 := aestronglyMeasurable_ofCoord_sum hQ_meas h₁
        have hS2 := aestronglyMeasurable_ofCoord_sum hQ_meas h₂
        have hmk12 := AEEqFun.coeFn_mk (fun x ↦ ∑ j : Fin n,
          ((h₁ + h₂) j).toVarLp x • Matrix.measurableEigenvector (Q x) j) hS12
        have hmk1 := AEEqFun.coeFn_mk (fun x ↦ ∑ j : Fin n,
          (h₁ j).toVarLp x • Matrix.measurableEigenvector (Q x) j) hS1
        have hmk2 := AEEqFun.coeFn_mk (fun x ↦ ∑ j : Fin n,
          (h₂ j).toVarLp x • Matrix.measurableEigenvector (Q x) j) hS2
        have hvar : ∀ᵐ x ∂(volume.restrict E), ∀ j : Fin n,
            (h₁ j + h₂ j).toVarLp x = (h₁ j).toVarLp x + (h₂ j).toVarLp x :=
          ae_all_iff.mpr fun j ↦ (VarLp.coeFn_add (h₁ j).toVarLp (h₂ j).toVarLp).mono
            fun x hx ↦ by simpa [Pi.add_apply] using hx
        filter_upwards [hmk12, hmk1, hmk2, hvar,
          AEEqFun.coeFn_add (MatrixWeightedVarLp.ofCoord hQ_meas hQ_psd h₁).toSqrtAEEqFun
            (MatrixWeightedVarLp.ofCoord hQ_meas hQ_psd h₂).toSqrtAEEqFun] with
            x hx12 hx1 hx2 hv hadd
        change (AEEqFun.mk _ hS12) x =
          ((MatrixWeightedVarLp.ofCoord hQ_meas hQ_psd h₁).toSqrtAEEqFun +
            (MatrixWeightedVarLp.ofCoord hQ_meas hQ_psd h₂).toSqrtAEEqFun) x
        rw [hx12, hadd, Pi.add_apply]
        change _ = (AEEqFun.mk _ hS1) x + (AEEqFun.mk _ hS2) x
        rw [hx1, hx2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Pi.add_apply, hv j, add_smul]
      map_smul' := fun c h ↦ by
        apply MatrixWeightedVarLp.ext_ae
        have hSch := aestronglyMeasurable_ofCoord_sum hQ_meas (c • h)
        have hSh := aestronglyMeasurable_ofCoord_sum hQ_meas h
        have hmkch := AEEqFun.coeFn_mk (fun x ↦ ∑ j : Fin n,
          ((c • h) j).toVarLp x • Matrix.measurableEigenvector (Q x) j) hSch
        have hmkh := AEEqFun.coeFn_mk (fun x ↦ ∑ j : Fin n,
          (h j).toVarLp x • Matrix.measurableEigenvector (Q x) j) hSh
        have hvar : ∀ᵐ x ∂(volume.restrict E), ∀ j : Fin n,
            (c • h j).toVarLp x = c * (h j).toVarLp x :=
          ae_all_iff.mpr fun j ↦ (VarLp.coeFn_smul c (h j).toVarLp).mono
            fun x hx ↦ by simpa [Pi.smul_apply, smul_eq_mul] using hx
        filter_upwards [hmkch, hmkh, hvar,
          AEEqFun.coeFn_smul c (MatrixWeightedVarLp.ofCoord hQ_meas hQ_psd h).toSqrtAEEqFun]
          with x hxch hxh hv hsm
        change (AEEqFun.mk _ hSch) x =
          (c • (MatrixWeightedVarLp.ofCoord hQ_meas hQ_psd h).toSqrtAEEqFun) x
        rw [hxch, hsm, Pi.smul_apply]
        change _ = c • (AEEqFun.mk _ hSh) x
        rw [hxh, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Pi.smul_apply, hv j, smul_smul] }
  let invCLM : (∀ j : Fin n, WeightedVarLp p (eigSqrtWeight Q j) E) →L[ℝ]
      MatrixWeightedVarLp p Q E :=
    LinearMap.mkContinuous invLM n fun h ↦ by
      have hcoord_eq : ∀ j, (invLM h).toCoord hQ_meas hQ_psd j = h j :=
        MatrixWeightedVarLp.toCoord_ofCoord hQ_meas hQ_psd h
      calc ‖invLM h‖
          ≤ ∑ j : Fin n, ‖(invLM h).toCoord hQ_meas hQ_psd j‖ :=
            (invLM h).norm_le_sum_norm_toCoord hQ_meas hQ_psd
        _ = ∑ j : Fin n, ‖h j‖ := Finset.sum_congr rfl fun j _ ↦ by rw [hcoord_eq j]
        _ ≤ ∑ _j : Fin n, ‖h‖ := Finset.sum_le_sum fun j _ ↦ norm_le_pi_norm h j
        _ = (n : ℝ) * ‖h‖ := by simp
  { toLinearEquiv :=
      { toFun := toCLM
        map_add' := toCLM.map_add
        map_smul' := toCLM.map_smul
        invFun := invCLM
        left_inv := MatrixWeightedVarLp.ofCoord_toCoord hQ_meas hQ_psd
        right_inv := fun h ↦ funext (MatrixWeightedVarLp.toCoord_ofCoord hQ_meas hQ_psd h) }
    continuous_toFun := toCLM.continuous
    continuous_invFun := invCLM.continuous }

end EigenbasisDecomposition

section MatrixWeightedBSR

variable {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
  {Q : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {E : Set (EuclideanSpace ℝ (Fin n))} [hp : Fact (IsDomExponent E p)]

/-- Completeness of $\mathcal{L}_Q^{p(\cdot)}(E)$ (`Theorem \ref{LQsepcomplete}`(1)). -/
theorem completeSpace_matrixWeightedVarLp
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef) :
    CompleteSpace (MatrixWeightedVarLp p Q E) := by
  let e := MatrixWeightedVarLp.toProdContinuousEquiv (p := p) hQ_meas hQ_psd
  let : ∀ j : Fin n, CompleteSpace (WeightedVarLp p (eigSqrtWeight Q j) E) :=
    fun _ ↦ completeSpace_weightedVarLp
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq (fun k ↦ e (u k)) :=
    e.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hu'
  refine ⟨e.symm y, ?_⟩
  have hlim : Tendsto (fun k ↦ e.symm (e (u k))) atTop (𝓝 (e.symm y)) :=
    e.symm.continuous.continuousAt.tendsto.comp hy
  simpa only [e.symm_apply_apply] using hlim

/-- Separability of $\mathcal{L}_Q^{p(\cdot)}(E)$ when $p_+ < \infty$
(`Theorem \ref{LQsepcomplete}`(2)). -/
theorem separableSpace_matrixWeightedVarLp
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hsup : domEssSup p E < ⊤) :
    TopologicalSpace.SeparableSpace (MatrixWeightedVarLp p Q E) := by
  have : ∀ j : Fin n, TopologicalSpace.SeparableSpace (WeightedVarLp p (eigSqrtWeight Q j) E) :=
    fun _ ↦ separableSpace_weightedVarLp hsup
  let e := MatrixWeightedVarLp.toProdContinuousEquiv (p := p) hQ_meas hQ_psd
  exact e.symm.surjective.denseRange.separableSpace e.symm.continuous

/-- Reflexivity of $\mathcal{L}_Q^{p(\cdot)}(E)$ when $1 < p_- \le p_+ < \infty$
(`Theorem \ref{LQsepcomplete}`(3)). -/
theorem surjective_inclusionInDoubleDual_matrixWeightedVarLp
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (MatrixWeightedVarLp p Q E)) := by
  let e := MatrixWeightedVarLp.toProdContinuousEquiv (p := p) hQ_meas hQ_psd
  exact (ContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff e).mpr
    (surjective_inclusionInDoubleDual_pi fun _ ↦
      surjective_inclusionInDoubleDual_weightedVarLp hinf hsup)

/-- **Banach, separability, and reflexivity properties of $\mathcal{L}_Q^{p(\cdot)}(E)$**
(`Theorem \ref{LQsepcomplete}`): for $p(\cdot) \in \mathcal{P}(E)$, $Q$ positive semi-definite
and measurable with $\gamma^{1/2} \in L^{p(\cdot)}(E)$, $\mathcal{L}_Q^{p(\cdot)}(E)$ is a Banach
space, is separable if $p_+ < \infty$, and is reflexive if $1 < p_- \le p_+ < \infty$. -/
theorem matrixWeightedVarLp_bsr
    (hQ_meas : AEMeasurable Q (volume.restrict E))
    (hQ_psd : ∀ᵐ x ∂(volume.restrict E), (Q x).PosSemidef)
    (hγ : MemDomVarLp p E (fun x ↦ Real.sqrt ‖Q x‖)) :
    (∀ j : Fin n, MemDomVarLp p E (eigSqrtWeight Q j)) ∧
    CompleteSpace (MatrixWeightedVarLp p Q E) ∧
    (domEssSup p E < ⊤ → TopologicalSpace.SeparableSpace (MatrixWeightedVarLp p Q E)) ∧
    (1 < domEssInf p E → domEssSup p E < ⊤ →
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (MatrixWeightedVarLp p Q E))) :=
  ⟨memDomVarLp_eigSqrtWeight hQ_meas hQ_psd hγ,
    completeSpace_matrixWeightedVarLp hQ_meas hQ_psd,
    separableSpace_matrixWeightedVarLp hQ_meas hQ_psd,
    surjective_inclusionInDoubleDual_matrixWeightedVarLp hQ_meas hQ_psd⟩

end MatrixWeightedBSR

end Papers.arxiv_2108_09514
