module

/- Source paper attribution (adapted work):
   Adapted from: Wayne M. Lawton, "An Explanation of Mellin's 1921 Paper",
   arXiv:2110.00281 (v1), https://arxiv.org/abs/2110.00281. Copyright (c) 2021 Wayne M. Lawton,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: formalized in Lean 4; no endorsement by the original author is
   implied.
-/

public import Papers.arxiv_2110_00281.PrincipalBase

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Principal Solution of Mellin's Reduced Equation: Jacobian and Quadratic Case

Lean 4 formalization of Equation (3), Lemma 3, and Remark 1 of Wayne M. Lawton,
*An Explanation of Mellin's 1921 Paper*, `arXiv:2110.00281v1`, building on
`Papers.arxiv_2110_00281.PrincipalBase`.

## Main declarations

* `det_jacobian_complexMellinPsi`, `det_fderiv_complexMellinPsi`,
  `det_fderiv_realMellinPsi`, `analyticOn_realMellinPsiInv_Ici`,
  `mellinPrincipalSolution`, `isMellinPrincipalSolution_mellinPrincipalSolution`,
  `image_mellinPrincipalSolution_Ici_eq_Ioc`:
  Jacobian determinant (Equation (3)), real analyticity of `Ψ⁻¹`, construction of the principal
  solution, and its exact range `(0, 1]` (Lemma 3).
* `mellinPrincipalSolution_not_mem_Ici_one_of_ne_zero`,
  `mellinPrincipalSolution_quad_three_halves`: formalization notes and exact
  counterexamples for the codomain `[1, ∞)` in Lemma 3.
* `quadMellinPsi`, `quadMellinPsiInv`, `bijOn_quadMellinPsi`,
  `quadMellinPsi_neg_one_add_exp`, `quadMellinPsi_hyperbola`:
  quadratic case `n = 2, p = 1` (Remark 1).

## Source correspondence

* Lemma 3 & Equation (3) (``, ``), lines 226–274
* Remark 1, lines 277–308

## Formalization Notes

* In Lemma 3 (``, line 240 of `arXiv:2110.00281v1`), the principal solution is written
  with codomain `[1, ∞)`: `Z := W^{-1/n} ∘ Ψ^{-1} : [0, ∞)^p → [1, ∞)`. Because
  `W(ξ) = 1 + ∑ ξ_i ≥ 1` on `[0, ∞)^p`, `W(ξ)^{-1/n} ∈ (0, 1]`, with equality `Z(x) = 1` if
  and only if `x = 0`. Thus the exact image on `[0, ∞)^p` is `(0, 1]`, and for every nonzero
  `x ∈ [0, ∞)^p` (for instance `n = 2, p = 1, x = 3/2`, where `Z(3/2) = 1/2`), `Z(x) ∉ [1, ∞)`.
-/

@[expose] public section

namespace Papers.arxiv_2110_00281

open scoped BigOperators Real

section Lemma3

private lemma hasFDerivAt_complexMellinPsi_coord {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ)
    {ξ : Fin p → ℂ} (hξ : ξ ∈ (mellinCutLocus p)ᶜ) (i : Fin p) :
    HasFDerivAt (fun ζ : Fin p → ℂ ↦ complexMellinPsi n nSeq ζ i)
      ((mellinW ξ) ^ ((nSeq i : ℂ) / (n : ℂ) - 1) •
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p ↦ ℂ) i +
          (ξ i * (((nSeq i : ℂ) / (n : ℂ) - 1) * (mellinW ξ)⁻¹)) •
            ∑ j : Fin p, ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p ↦ ℂ) j))
      ξ := by
  have hw_slit : mellinW ξ ∈ Complex.slitPlane := (mem_compl_mellinCutLocus_iff ξ).mp hξ
  have hw_ne : mellinW ξ ≠ 0 := mellinW_ne_zero hξ
  have hw_deriv : HasFDerivAt (mellinW : (Fin p → ℂ) → ℂ)
      (∑ j : Fin p, ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p ↦ ℂ) j) ξ :=
    ((hasFDerivAt_const (1 : ℂ) ξ).add <| HasFDerivAt.fun_sum fun j _ ↦
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p ↦ ℂ) j).hasFDerivAt).congr_fderiv
      (by simp)
  have hpow : HasFDerivAt
      (fun ζ : Fin p → ℂ ↦ (mellinW ζ) ^ ((nSeq i : ℂ) / (n : ℂ) - 1))
      ((((nSeq i : ℂ) / (n : ℂ) - 1) *
          (mellinW ξ) ^ (((nSeq i : ℂ) / (n : ℂ) - 1) - 1)) •
        ∑ j : Fin p, ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p ↦ ℂ) j) ξ :=
    (hw_deriv.cpow (hasFDerivAt_const ((nSeq i : ℂ) / (n : ℂ) - 1) ξ) hw_slit).congr_fderiv
      (by ext v; simp)
  refine ((ContinuousLinearMap.proj
      (R := ℂ) (φ := fun _ : Fin p ↦ ℂ) i).hasFDerivAt.mul hpow).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, sum_apply, smul_eq_mul]
  have hpow_sub : (mellinW ξ) ^ (((nSeq i : ℂ) / (n : ℂ) - 1) - 1) =
      (mellinW ξ) ^ ((nSeq i : ℂ) / (n : ℂ) - 1) * (mellinW ξ)⁻¹ := by
    rw [Complex.cpow_sub _ _ hw_ne, Complex.cpow_one, div_eq_mul_inv]
  rw [hpow_sub]; ring

private lemma fderiv_complexMellinPsi_coord_single {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ)
    {ξ : Fin p → ℂ} (hξ : ξ ∈ (mellinCutLocus p)ᶜ) (i j : Fin p) :
    fderiv ℂ (fun ζ ↦ complexMellinPsi n nSeq ζ i) ξ (Pi.single j 1) =
      (mellinW ξ) ^ ((nSeq i : ℂ) / (n : ℂ) - 1) *
        ((if i = j then (1 : ℂ) else 0) +
          ξ i * (((nSeq i : ℂ) / (n : ℂ) - 1) * (mellinW ξ)⁻¹)) := by
  rw [(hasFDerivAt_complexMellinPsi_coord n nSeq hξ i).fderiv]
  simp only [smul_apply, add_apply, ContinuousLinearMap.proj_apply, sum_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j (fun b _ hb ↦ Pi.single_eq_of_ne hb _)
    (fun h ↦ absurd (Finset.mem_univ j) h), Pi.single_eq_same, Pi.single_apply, eq_comm]
  ring

/-- Coordinate Jacobian determinant of `complexMellinPsi n nSeq` outside `mellinCutLocus p`:
`det (∂Ψ_i / ∂ξ_j) = (1 + ∑ ξ_k)^((∑ n_k)/n - p - 1) * (1 + (1/n) ∑ n_k ξ_k)`. -/
theorem det_jacobian_complexMellinPsi {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ)
    {ξ : Fin p → ℂ} (hξ : ξ ∈ (mellinCutLocus p)ᶜ) :
    Matrix.det (Matrix.of fun i j : Fin p ↦
        fderiv ℂ (fun ζ ↦ complexMellinPsi n nSeq ζ i) ξ (Pi.single j 1)) =
      (1 + ∑ k : Fin p, ξ k) ^ (((∑ k : Fin p, nSeq k : ℕ) : ℂ) / (n : ℂ) - (p : ℂ) - 1) *
        (1 + (1 / (n : ℂ)) * ∑ k : Fin p, (nSeq k : ℂ) * ξ k) := by
  have hw_ne : mellinW ξ ≠ 0 := mellinW_ne_zero hξ
  let v : Fin p → ℂ := fun i ↦ (mellinW ξ) ^ ((nSeq i : ℂ) / (n : ℂ) - 1)
  let y : Fin p → ℂ := fun i ↦ ξ i * (((nSeq i : ℂ) / (n : ℂ) - 1) * (mellinW ξ)⁻¹)
  have hmat : Matrix.of (fun i j : Fin p ↦
        fderiv ℂ (fun ζ ↦ complexMellinPsi n nSeq ζ i) ξ (Pi.single j 1)) =
      Matrix.of (fun i j : Fin p ↦ v i * mellinRankOneMatrix y i j) := by
    ext i j
    rw [Matrix.of_apply, fderiv_complexMellinPsi_coord_single n nSeq hξ,
      Matrix.of_apply, mellinRankOneMatrix_apply]
  rw [hmat, Matrix.det_mul_column, det_mellinRankOneMatrix]
  have hprod : ∏ i : Fin p, v i =
      (mellinW ξ) ^ (((∑ k : Fin p, nSeq k : ℕ) : ℂ) / (n : ℂ) - (p : ℂ)) := by
    have hfin : ∀ s : Finset (Fin p),
        ∏ i ∈ s, (mellinW ξ) ^ ((nSeq i : ℂ) / (n : ℂ) - 1) =
          (mellinW ξ) ^ (∑ i ∈ s, ((nSeq i : ℂ) / (n : ℂ) - 1)) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        rw [Finset.prod_insert has, ih, ← Complex.cpow_add _ _ hw_ne, Finset.sum_insert has]
    simpa [v, Finset.sum_sub_distrib, ← Finset.sum_div, Nat.cast_sum] using hfin Finset.univ
  have hfac : 1 + ∑ i : Fin p, y i =
      (mellinW ξ)⁻¹ * (1 + (1 / (n : ℂ)) * ∑ k : Fin p, (nSeq k : ℂ) * ξ k) := by
    have hsum : ∑ i : Fin p, y i =
        (mellinW ξ)⁻¹ * (∑ i : Fin p, ξ i * ((nSeq i : ℂ) / (n : ℂ)) - ∑ i : Fin p, ξ i) := by
      simp only [y, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h1 : (1 : ℂ) = (mellinW ξ)⁻¹ * (1 + ∑ i : Fin p, ξ i) :=
      (inv_mul_cancel₀ hw_ne).symm
    calc 1 + ∑ i : Fin p, y i
        = (mellinW ξ)⁻¹ * (1 + ∑ i : Fin p, ξ i) +
            (mellinW ξ)⁻¹ * (∑ i : Fin p, ξ i * ((nSeq i : ℂ) / (n : ℂ)) - ∑ i : Fin p, ξ i) := by
          rw [hsum, ← h1]
      _ = (mellinW ξ)⁻¹ * (1 + ∑ i : Fin p, ξ i * ((nSeq i : ℂ) / (n : ℂ))) := by ring
      _ = (mellinW ξ)⁻¹ * (1 + (1 / (n : ℂ)) * ∑ k : Fin p, (nSeq k : ℂ) * ξ k) := by
          congr 2; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hprod, hfac, ← mul_assoc, ← Complex.cpow_neg_one (mellinW ξ),
    ← Complex.cpow_add _ _ hw_ne, mellinW_apply]
  have hexp : ↑(∑ k : Fin p, nSeq k) / (n : ℂ) - (p : ℂ) + -1 =
      ↑(∑ k : Fin p, nSeq k) / (n : ℂ) - (p : ℂ) - 1 := by ring
  rw [hexp]

/-- Fréchet derivative determinant of `complexMellinPsi n nSeq` outside `mellinCutLocus p`. -/
theorem det_fderiv_complexMellinPsi {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ)
    {ξ : Fin p → ℂ} (hξ : ξ ∈ (mellinCutLocus p)ᶜ) :
    ContinuousLinearMap.det (fderiv ℂ (complexMellinPsi n nSeq) ξ) =
      (1 + ∑ k : Fin p, ξ k) ^ (((∑ k : Fin p, nSeq k : ℕ) : ℂ) / (n : ℂ) - (p : ℂ) - 1) *
        (1 + (1 / (n : ℂ)) * ∑ k : Fin p, (nSeq k : ℂ) * ξ k) := by
  have hdiff := (analyticAt_complexMellinPsi n nSeq hξ).differentiableAt
  have heq : LinearMap.toMatrix'
        (fderiv ℂ (complexMellinPsi n nSeq) ξ : (Fin p → ℂ) →ₗ[ℂ] Fin p → ℂ) =
      Matrix.of (fun i j : Fin p ↦
        fderiv ℂ (fun ζ ↦ complexMellinPsi n nSeq ζ i) ξ (Pi.single j 1)) := by
    ext i j; rw [LinearMap.toMatrix'_apply, Matrix.of_apply]
    simpa [ContinuousLinearMap.proj_apply] using
      (congrArg (fun L : (Fin p → ℂ) →L[ℂ] ℂ ↦ L (Pi.single j 1)) (fderiv_apply hdiff i)).symm
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', heq]
  exact det_jacobian_complexMellinPsi n nSeq hξ

/-- Real analyticity of `realMellinW` on all of `ℝ^p`. -/
theorem analyticAt_realMellinW {p : ℕ} (ξ : Fin p → ℝ) :
    AnalyticAt ℝ (realMellinW : (Fin p → ℝ) → ℝ) ξ :=
  analyticAt_const.add <| Finset.analyticAt_fun_sum Finset.univ fun i _ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).analyticAt ξ

private lemma analyticAt_rpow_const_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {ξ : E} (hf : AnalyticAt ℝ f ξ) (hpos : 0 < f ξ) (c : ℝ) :
    AnalyticAt ℝ (fun ζ ↦ (f ζ) ^ c) ξ := by
  have hlog : AnalyticAt ℝ (fun ζ ↦ Real.log (f ζ)) ξ := (analyticAt_log hpos).comp hf
  have hexp : AnalyticAt ℝ (fun ζ ↦ Real.exp (Real.log (f ζ) * c)) ξ :=
    (hlog.mul analyticAt_const).rexp'
  refine hexp.congr ?_
  filter_upwards [hf.continuousAt.tendsto.eventually (lt_mem_nhds hpos)] with ζ hζ
  exact (Real.rpow_def_of_pos hζ c).symm

/-- Real analyticity of `realMellinPsi` on `{ξ | 0 < realMellinW ξ}`. -/
theorem analyticOnNhd_realMellinPsi {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) :
    AnalyticOnNhd ℝ (realMellinPsi n nSeq) {ξ : Fin p → ℝ | 0 < realMellinW ξ} := fun ξ hξ ↦
  analyticAt_pi_iff.mpr fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).analyticAt ξ).mul
      (analyticAt_rpow_const_of_pos (analyticAt_realMellinW ξ) hξ _)

/-- Real analyticity of `realMellinPsi` on `[0, ∞)^p`. -/
theorem analyticOn_realMellinPsi_Ici {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) :
    AnalyticOn ℝ (realMellinPsi n nSeq) (Set.Ici 0) :=
  ((analyticOnNhd_realMellinPsi n nSeq).mono
    fun _ hξ ↦ realMellinW_pos_of_mem_Ici hξ).analyticOn

private lemma hasFDerivAt_realMellinPsi_coord {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ)
    {ξ : Fin p → ℝ} (hξ : 0 < realMellinW ξ) (i : Fin p) :
    HasFDerivAt (fun ζ : Fin p → ℝ ↦ realMellinPsi n nSeq ζ i)
      ((realMellinW ξ) ^ ((nSeq i : ℝ) / (n : ℝ) - 1) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i +
          (ξ i * (((nSeq i : ℝ) / (n : ℝ) - 1) * (realMellinW ξ)⁻¹)) •
            ∑ j : Fin p, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j))
      ξ := by
  have hw_deriv : HasFDerivAt (realMellinW : (Fin p → ℝ) → ℝ)
      (∑ j : Fin p, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j) ξ :=
    ((hasFDerivAt_const (1 : ℝ) ξ).add <| HasFDerivAt.fun_sum fun j _ ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j).hasFDerivAt).congr_fderiv
      (by simp)
  have hpow := hw_deriv.rpow_const (p := (nSeq i : ℝ) / (n : ℝ) - 1) (Or.inl hξ.ne')
  refine ((ContinuousLinearMap.proj
      (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).hasFDerivAt.mul hpow).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, sum_apply, smul_eq_mul]
  have hpow_sub : (realMellinW ξ) ^ (((nSeq i : ℝ) / (n : ℝ) - 1) - 1) =
      (realMellinW ξ) ^ ((nSeq i : ℝ) / (n : ℝ) - 1) * (realMellinW ξ)⁻¹ := by
    rw [Real.rpow_sub hξ, Real.rpow_one, div_eq_mul_inv]
  rw [hpow_sub]; ring

/-- Real Jacobian determinant formula for `realMellinPsi` on `{ξ | 0 < realMellinW ξ}`. -/
theorem det_fderiv_realMellinPsi {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ)
    {ξ : Fin p → ℝ} (hξ : 0 < realMellinW ξ) :
    LinearMap.det (fderiv ℝ (realMellinPsi n nSeq) ξ).toLinearMap =
      (1 + ∑ k : Fin p, ξ k) ^ (((∑ k : Fin p, nSeq k : ℕ) : ℝ) / (n : ℝ) - (p : ℝ) - 1) *
        (1 + (1 / (n : ℝ)) * ∑ k : Fin p, (nSeq k : ℝ) * ξ k) := by
  have hdiff := ((analyticOnNhd_realMellinPsi n nSeq) ξ hξ).differentiableAt
  let v : Fin p → ℝ := fun i ↦ (realMellinW ξ) ^ ((nSeq i : ℝ) / (n : ℝ) - 1)
  let y : Fin p → ℝ := fun i ↦ ξ i * (((nSeq i : ℝ) / (n : ℝ) - 1) * (realMellinW ξ)⁻¹)
  have hmat : LinearMap.toMatrix'
        (fderiv ℝ (realMellinPsi n nSeq) ξ : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ) =
      Matrix.of (fun i j : Fin p ↦ v i * mellinRankOneMatrix y i j) := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.of_apply]
    have hcomp := congrArg (fun L : (Fin p → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1)) (fderiv_apply hdiff i)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at hcomp
    have hcoord_eval := congrArg (fun L : (Fin p → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1))
      (hasFDerivAt_realMellinPsi_coord n nSeq hξ i).fderiv
    have hlhs : ((fderiv ℝ (realMellinPsi n nSeq) ξ : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ)
        (Pi.single j 1)) i =
        (fderiv ℝ (fun x ↦ realMellinPsi n nSeq x i) ξ) (Pi.single j 1) := hcomp.symm
    rw [hlhs, hcoord_eval]
    simp only [smul_apply, add_apply, ContinuousLinearMap.proj_apply, sum_apply, smul_eq_mul,
      mellinRankOneMatrix_apply, v, y]
    rw [Finset.sum_eq_single j (fun b _ hb ↦ Pi.single_eq_of_ne hb _)
      (fun h ↦ absurd (Finset.mem_univ j) h), Pi.single_eq_same, Pi.single_apply, eq_comm]
    ring
  rw [← LinearMap.det_toMatrix', hmat, Matrix.det_mul_column, det_mellinRankOneMatrix]
  have hprod : ∏ i : Fin p, v i =
      (realMellinW ξ) ^ (((∑ k : Fin p, nSeq k : ℕ) : ℝ) / (n : ℝ) - (p : ℝ)) := by
    have hfin : ∀ s : Finset (Fin p),
        ∏ i ∈ s, (realMellinW ξ) ^ ((nSeq i : ℝ) / (n : ℝ) - 1) =
          (realMellinW ξ) ^ (∑ i ∈ s, ((nSeq i : ℝ) / (n : ℝ) - 1)) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        rw [Finset.prod_insert has, ih, ← Real.rpow_add hξ, Finset.sum_insert has]
    simpa [v, Finset.sum_sub_distrib, ← Finset.sum_div, Nat.cast_sum] using hfin Finset.univ
  have hfac : 1 + ∑ i : Fin p, y i =
      (realMellinW ξ)⁻¹ * (1 + (1 / (n : ℝ)) * ∑ k : Fin p, (nSeq k : ℝ) * ξ k) := by
    have hsum : ∑ i : Fin p, y i =
        (realMellinW ξ)⁻¹ * (∑ i : Fin p, ξ i * ((nSeq i : ℝ) / (n : ℝ)) - ∑ i : Fin p, ξ i) := by
      simp only [y, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h1 : (1 : ℝ) = (realMellinW ξ)⁻¹ * (1 + ∑ i : Fin p, ξ i) :=
      (inv_mul_cancel₀ hξ.ne').symm
    calc 1 + ∑ i : Fin p, y i
        = (realMellinW ξ)⁻¹ * (1 + ∑ i : Fin p, ξ i) +
            (realMellinW ξ)⁻¹ *
              (∑ i : Fin p, ξ i * ((nSeq i : ℝ) / (n : ℝ)) - ∑ i : Fin p, ξ i) := by
          rw [hsum, ← h1]
      _ = (realMellinW ξ)⁻¹ * (1 + ∑ i : Fin p, ξ i * ((nSeq i : ℝ) / (n : ℝ))) := by ring
      _ = (realMellinW ξ)⁻¹ * (1 + (1 / (n : ℝ)) * ∑ k : Fin p, (nSeq k : ℝ) * ξ k) := by
          congr 2; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hprod, hfac, ← mul_assoc, ← Real.rpow_neg_one (realMellinW ξ), ← Real.rpow_add hξ,
    realMellinW_apply]
  have hexp : ↑(∑ k : Fin p, nSeq k) / (n : ℝ) - (p : ℝ) + -1 =
      ↑(∑ k : Fin p, nSeq k) / (n : ℝ) - (p : ℝ) - 1 := by ring
  rw [hexp]

/-- Positivity of the Jacobian determinant of `realMellinPsi` on `[0, ∞)^p`. -/
theorem det_fderiv_realMellinPsi_pos {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ)
    {ξ : Fin p → ℝ} (hξ : ξ ∈ Set.Ici (0 : Fin p → ℝ)) :
    0 < LinearMap.det (fderiv ℝ (realMellinPsi n nSeq) ξ).toLinearMap := by
  have hwpos : 0 < realMellinW ξ := realMellinW_pos_of_mem_Ici hξ
  rw [det_fderiv_realMellinPsi n nSeq hwpos]
  have h1 := Real.rpow_pos_of_pos hwpos (((∑ k : Fin p, nSeq k : ℕ) : ℝ) / (n : ℝ) - (p : ℝ) - 1)
  have hsum : 0 ≤ ∑ k : Fin p, (nSeq k : ℝ) * ξ k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hξ k)
  have h2 : 0 < 1 + (1 / (n : ℝ)) * ∑ k : Fin p, (nSeq k : ℝ) * ξ k := by
    have : 0 ≤ (1 / (n : ℝ)) := by positivity
    nlinarith
  exact mul_pos h1 h2

/-- At every `x₀ ∈ [0, ∞)^p`, `realMellinPsiInv n nSeq` agrees on `[0, ∞)^p` near `x₀` with a
local `AnalyticAt ℝ` inverse of `realMellinPsi n nSeq`. -/
theorem analyticOn_realMellinPsiInv_Ici {p n : ℕ} {nSeq : Fin p → ℕ}
    (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n) :
    AnalyticOn ℝ (realMellinPsiInv n nSeq) (Set.Ici 0) := by
  intro x₀ hx₀
  let ξ₀ : Fin p → ℝ := realMellinPsiInv n nSeq x₀
  have hξ₀_mem : ξ₀ ∈ Set.Ici (0 : Fin p → ℝ) := mapsTo_realMellinPsiInv_Ici n nSeq hx₀
  have hξ₀_eq : realMellinPsi n nSeq ξ₀ = x₀ := rightInvOn_realMellinPsiInv hPos hLt hx₀
  have hξ₀_w : 0 < realMellinW ξ₀ := realMellinW_pos_of_mem_Ici hξ₀_mem
  have hψ_an : AnalyticAt ℝ (realMellinPsi n nSeq) ξ₀ :=
    analyticOnNhd_realMellinPsi n nSeq ξ₀ hξ₀_w
  let i : (Fin p → ℝ) ≃L[ℝ] (Fin p → ℝ) :=
    (fderiv ℝ (realMellinPsi n nSeq) ξ₀).toContinuousLinearEquivOfDetNeZero
      (det_fderiv_realMellinPsi_pos n nSeq hξ₀_mem).ne'
  have hfd : HasStrictFDerivAt (realMellinPsi n nSeq) (i : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ)) ξ₀ := by
    simpa [i] using hψ_an.hasStrictFDerivAt
  let R := hfd.toOpenPartialHomeomorph (realMellinPsi n nSeq)
  have hξ₀_src : ξ₀ ∈ R.source := hfd.mem_toOpenPartialHomeomorph_source
  have hx₀_tgt : x₀ ∈ R.target := hξ₀_eq ▸ R.map_source hξ₀_src
  have hR_an : AnalyticAt ℝ R.symm x₀ := by
    rw [← hξ₀_eq]
    refine R.analyticAt_symm' (i := i) hξ₀_src hψ_an ?_
    change fderiv ℝ (realMellinPsi n nSeq) ξ₀ = (i : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ))
    ext v k; simp [i]
  have hsymm_tendsto : Filter.Tendsto R.symm (nhds x₀) (nhds ξ₀) := by
    have hlim : R.symm x₀ = ξ₀ := by rw [← hξ₀_eq]; exact R.left_inv hξ₀_src
    rw [← hlim]; exact (R.continuousAt_symm hx₀_tgt).tendsto
  have hw_pull : ∀ᶠ x in nhds x₀, 0 < realMellinW (R.symm x) :=
    hsymm_tendsto.eventually
      ((analyticAt_realMellinW ξ₀).continuousAt.tendsto.eventually (lt_mem_nhds hξ₀_w))
  have htgt_mem : ∀ᶠ x in nhds x₀, x ∈ R.target := R.open_target.mem_nhds hx₀_tgt
  have hEq : realMellinPsiInv n nSeq =ᶠ[nhdsWithin x₀ (Set.Ici 0)] R.symm := by
    filter_upwards [nhdsWithin_le_nhds (htgt_mem.and hw_pull),
      self_mem_nhdsWithin] with x hx_and hx_Ici
    have hψ_symm : realMellinPsi n nSeq (R.symm x) = x := R.right_inv hx_and.1
    have hsymm_Ici : R.symm x ∈ Set.Ici (0 : Fin p → ℝ) := fun k ↦ by
      have hk := congr_fun hψ_symm k
      rw [realMellinPsi_apply] at hk
      exact nonneg_of_mul_nonneg_left (hk ▸ hx_Ici k) (Real.rpow_pos_of_pos hx_and.2 _)
    have hleft := leftInvOn_realMellinPsiInv hPos hLt hsymm_Ici
    rwa [hψ_symm] at hleft
  have hx₀_symm : realMellinPsiInv n nSeq x₀ = R.symm x₀ := by
    change ξ₀ = R.symm x₀; rw [← hξ₀_eq]; exact (R.left_inv hξ₀_src).symm
  exact hR_an.analyticWithinAt.congr_of_eventuallyEq hEq hx₀_symm

/-- On the open positive orthant `(0, ∞)^p`, `realMellinPsiInv` is `C^∞` (`ContDiffOn ℝ ⊤`). -/
theorem contDiffOn_realMellinPsiInv_posOrthant {p n : ℕ} {nSeq : Fin p → ℕ}
    (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n) :
    ContDiffOn ℝ ⊤ (realMellinPsiInv n nSeq) (Set.pi Set.univ fun _ ↦ Set.Ioi 0) :=
  ((analyticOn_realMellinPsiInv_Ici hPos hLt).mono
    fun _ hx i ↦ (hx i trivial).le).contDiffOn
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi).uniqueDiffOn

/-- The constructed principal solution `Z(x) := W(Ψ⁻¹(x))^{-1/n}` of
`realMellinReducedPoly n nSeq x Z = 0`. -/
noncomputable def mellinPrincipalSolution {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ)
    (x : Fin p → ℝ) : ℝ :=
  (realMellinW (realMellinPsiInv n nSeq x)) ^ (-(1 / (n : ℝ)))

theorem mellinPrincipalSolution_def {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) (x : Fin p → ℝ) :
    mellinPrincipalSolution n nSeq x =
      (realMellinW (realMellinPsiInv n nSeq x)) ^ (-(1 / (n : ℝ))) := rfl

@[simp, grind =]
theorem mellinPrincipalSolution_apply {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) (x : Fin p → ℝ) :
    mellinPrincipalSolution n nSeq x =
      (realMellinW (realMellinPsiInv n nSeq x)) ^ (-(1 / (n : ℝ))) := rfl

/-- Normalization `Z(0) = 1` of `mellinPrincipalSolution`. -/
@[grind =]
theorem mellinPrincipalSolution_zero (p n : ℕ) (nSeq : Fin p → ℕ) :
    mellinPrincipalSolution n nSeq 0 = 1 := by simp [mellinPrincipalSolution]

/-- Strict positivity of `mellinPrincipalSolution`. -/
theorem mellinPrincipalSolution_pos {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) (x : Fin p → ℝ) :
    0 < mellinPrincipalSolution n nSeq x :=
  Real.rpow_pos_of_pos (realMellinW_pos_of_mem_Ici (realMellinPsiInv_mem_Ici n nSeq x)) _

/-- `mellinPrincipalSolution` takes values in `(0, 1]`. -/
theorem mellinPrincipalSolution_mem_Ioc {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) (x : Fin p → ℝ) :
    mellinPrincipalSolution n nSeq x ∈ Set.Ioc 0 1 := by
  refine ⟨mellinPrincipalSolution_pos n nSeq x, ?_⟩
  rw [mellinPrincipalSolution_apply]
  have hexp : -(1 / (n : ℝ)) ≤ 0 := neg_nonpos.mpr (one_div_nonneg.mpr (Nat.cast_nonneg n))
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (one_le_realMellinW_of_mem_Ici (realMellinPsiInv_mem_Ici n nSeq x)) hexp

/-- For `1 ≤ p` and `0 < nSeq i < n`, `mellinPrincipalSolution n nSeq` satisfies
`IsMellinPrincipalSolution n nSeq`. -/
theorem isMellinPrincipalSolution_mellinPrincipalSolution {p n : ℕ} {nSeq : Fin p → ℕ}
    (hp : 1 ≤ p) (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n) :
    IsMellinPrincipalSolution n nSeq (mellinPrincipalSolution n nSeq) := by
  refine ⟨?_, ?_, mellinPrincipalSolution_zero p n nSeq⟩
  · have hw_an : AnalyticOn ℝ (fun x ↦ realMellinW (realMellinPsiInv n nSeq x)) (Set.Ici 0) :=
      fun x hx ↦ (analyticAt_realMellinW _).comp_analyticWithinAt
        ((analyticOn_realMellinPsiInv_Ici hPos hLt) x hx)
    intro x hx
    have hfx_pos := realMellinW_pos_of_mem_Ici (mapsTo_realMellinPsiInv_Ici n nSeq hx)
    have hlog : AnalyticWithinAt ℝ
        (fun y ↦ Real.log (realMellinW (realMellinPsiInv n nSeq y))) (Set.Ici 0) x :=
      AnalyticAt.comp_analyticWithinAt (g := Real.log)
        (f := fun y ↦ realMellinW (realMellinPsiInv n nSeq y))
        (analyticAt_log hfx_pos) (hw_an x hx)
    have hexp : AnalyticWithinAt ℝ
        (fun y ↦ Real.exp (Real.log (realMellinW (realMellinPsiInv n nSeq y)) * -(1 / (n : ℝ))))
        (Set.Ici 0) x :=
      (hlog.mul analyticWithinAt_const).rexp
    refine hexp.congr ?_ ?_
    · intro y hy
      rw [mellinPrincipalSolution_apply]
      exact Real.rpow_def_of_pos (realMellinW_pos_of_mem_Ici
        (mapsTo_realMellinPsiInv_Ici n nSeq hy)) _
    · rw [mellinPrincipalSolution_apply]
      exact Real.rpow_def_of_pos hfx_pos _
  · intro x hx
    let ξ := realMellinPsiInv n nSeq x
    have hξ_mem := mapsTo_realMellinPsiInv_Ici n nSeq hx
    have hw_pos := realMellinW_pos_of_mem_Ici hξ_mem
    have hlem2 := mellinReducedPoly_complexMellinPsi_eq_zero hp hLt
      (mem_Ici_ofReal_compl_mellinCutLocus hξ_mem)
    rw [complexMellinPsi_ofReal n nSeq hw_pos, rightInvOn_realMellinPsiInv hPos hLt hx,
      mellinW_ofReal] at hlem2
    have hcast : ((realMellinW ξ : ℂ) ^ (-1 / (n : ℂ))) =
        ((mellinPrincipalSolution n nSeq x : ℝ) : ℂ) := by
      rw [mellinPrincipalSolution_apply, Complex.ofReal_cpow hw_pos.le]
      congr 1; push_cast; ring
    rw [hcast, mellinReducedPoly_ofReal] at hlem2
    exact Complex.ofReal_eq_zero.mp hlem2

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `mellinPrincipalSolution` on `(0, ∞)^p`. -/
theorem contDiffOn_mellinPrincipalSolution_posOrthant {p n : ℕ} {nSeq : Fin p → ℕ}
    (hp : 1 ≤ p) (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n) :
    ContDiffOn ℝ ⊤ (mellinPrincipalSolution n nSeq) (Set.pi Set.univ fun _ ↦ Set.Ioi 0) :=
  ((isMellinPrincipalSolution_mellinPrincipalSolution hp hPos hLt).1.mono
    fun _ hx i ↦ (hx i trivial).le).contDiffOn
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi).uniqueDiffOn

/-- The exact image of `mellinPrincipalSolution n nSeq` on `[0, ∞)^p` is `(0, 1]`. -/
theorem image_mellinPrincipalSolution_Ici_eq_Ioc {p n : ℕ} {nSeq : Fin p → ℕ}
    (hp : 1 ≤ p) (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n) :
    Set.image (mellinPrincipalSolution n nSeq) (Set.Ici 0) = Set.Ioc 0 1 := by
  have i0 : Fin p := ⟨0, hp⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans (hPos i0) (hLt i0))
  ext z; simp only [Set.mem_image, Set.mem_Ioc]
  refine ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ mellinPrincipalSolution_mem_Ioc n nSeq x, fun ⟨hz0, hz1⟩ ↦ ?_⟩
  let s : ℝ := z ^ (-(n : ℝ)) - 1
  have hs_nonneg : 0 ≤ s := by
    have : 1 ≤ z ^ (-(n : ℝ)) := by
      rw [← Real.one_rpow (-(n : ℝ))]; exact Real.rpow_le_rpow_of_nonpos hz0 hz1 (by norm_num)
    linarith
  let ξ : Fin p → ℝ := s • Pi.single i0 (1 : ℝ)
  have hξ_mem : ξ ∈ Set.Ici (0 : Fin p → ℝ) := fun i ↦ by
    simp only [ξ, Pi.smul_apply, smul_eq_mul, Pi.single_apply]; split_ifs <;> positivity
  have hw_eq : realMellinW ξ = z ^ (-(n : ℝ)) := by
    rw [realMellinW_apply]
    simp only [ξ, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single i0]
    · simp [s]
    · intro b _ hb
      simp [hb]
    · intro hi; exact absurd (Finset.mem_univ i0) hi
  refine ⟨realMellinPsi n nSeq ξ, (bijOn_realMellinPsi_Ici hPos hLt).mapsTo hξ_mem, ?_⟩
  rw [mellinPrincipalSolution_apply, leftInvOn_realMellinPsiInv hPos hLt hξ_mem,
    hw_eq, ← Real.rpow_mul hz0.le]
  have hexp : -(n : ℝ) * -(1 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
  rw [hexp, Real.rpow_one]

end Lemma3

section Errata

/-- For `1 ≤ p`, `0 < nSeq i < n`, and any nonzero `x ∈ [0, ∞)^p`,
`mellinPrincipalSolution n nSeq x < 1`, so `mellinPrincipalSolution n nSeq x ∉ [1, ∞)`. -/
theorem mellinPrincipalSolution_not_mem_Ici_one_of_ne_zero {p n : ℕ} {nSeq : Fin p → ℕ}
    (hp : 1 ≤ p) (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n)
    {x : Fin p → ℝ} (hx : x ∈ Set.Ici (0 : Fin p → ℝ)) (hx0 : x ≠ 0) :
    mellinPrincipalSolution n nSeq x ∉ Set.Ici (1 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans (hPos ⟨0, hp⟩) (hLt ⟨0, hp⟩))
  have hξ_mem := mapsTo_realMellinPsiInv_Ici n nSeq hx
  have hξ_ne : realMellinPsiInv n nSeq x ≠ 0 := fun h0 ↦ by
    have hEq := rightInvOn_realMellinPsiInv hPos hLt hx
    rw [h0, realMellinPsi_zero] at hEq; exact hx0 hEq.symm
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hξ_ne
  have hsum_pos : 0 < ∑ k : Fin p, realMellinPsiInv n nSeq x k :=
    lt_of_lt_of_le (lt_of_le_of_ne (hξ_mem j) hj.symm)
      (Finset.single_le_sum (fun k _ ↦ hξ_mem k) (Finset.mem_univ j))
  have hw_gt_one : 1 < realMellinW (realMellinPsiInv n nSeq x) := by
    rw [realMellinW_apply]; linarith
  have hexp_neg : -(1 / (n : ℝ)) < 0 := neg_neg_of_pos (one_div_pos.mpr hn_pos)
  exact not_le.mpr <| Real.rpow_lt_one_of_one_lt_of_neg hw_gt_one hexp_neg

/-- For `n = 2, p = 1, nSeq = ![1]` and `x = ![3 / 2]`, `mellinPrincipalSolution 2 ![1] ![3 / 2]`
evaluates to `1 / 2 ∉ [1, ∞)`. -/
theorem mellinPrincipalSolution_quad_three_halves :
    mellinPrincipalSolution 2 ![1] ![(3 / 2 : ℝ)] = 1 / 2 ∧
      mellinPrincipalSolution 2 ![1] ![(3 / 2 : ℝ)] ∉ Set.Ici (1 : ℝ) := by
  have hPos : ∀ i : Fin 1, 0 < ![1] i := fun _ ↦ by norm_num
  have hLt : ∀ i : Fin 1, ![1] i < 2 := fun _ ↦ by norm_num
  let ξ : Fin 1 → ℝ := ![(3 : ℝ)]
  have hξ_mem : ξ ∈ Set.Ici (0 : Fin 1 → ℝ) := fun i ↦ by fin_cases i; norm_num [ξ]
  have hw : realMellinW ξ = 4 := by rw [realMellinW_apply, Fin.sum_univ_one]; norm_num [ξ]
  have hpsi : realMellinPsi 2 ![1] ξ = ![(3 / 2 : ℝ)] := by
    ext i; fin_cases i; rw [realMellinPsi_apply, hw]
    have hpow : (4 : ℝ) ^ ((1 : ℝ) / 2 - 1) = 1 / 2 := by
      have hexp : ((1 : ℝ) / 2 - 1) = -(1 / 2 : ℝ) := by ring
      rw [hexp, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    norm_num [ξ, hpow]
  have hinv : realMellinPsiInv 2 ![1] ![(3 / 2 : ℝ)] = ξ := by
    rw [← hpsi]; exact leftInvOn_realMellinPsiInv hPos hLt hξ_mem
  have hz : mellinPrincipalSolution 2 ![1] ![(3 / 2 : ℝ)] = 1 / 2 := by
    rw [mellinPrincipalSolution_apply, hinv, hw,
      show -(1 / ((2 : ℕ) : ℝ)) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hz, ?_⟩; rw [hz, Set.mem_Ici]; norm_num

end Errata

section Remark1

/-- The quadratic Mellin coordinate map `Ψ(z) = z * (1 + z)^{-1/2}` on `ℂ \ (-∞, -1]`. -/
noncomputable def quadMellinPsi (z : ℂ) : ℂ := z * (1 + z) ^ (-(1 / 2 : ℂ))

/-- The inverse quadratic Mellin map
`Ψ⁻¹(w) = -1 + (w/2 + (1 + (w/2)^2)^{1/2})^2` on `ℂ \ i((-\infty, -2] ∪ [2, \infty))`. -/
noncomputable def quadMellinPsiInv (w : ℂ) : ℂ :=
  -1 + (w / 2 + (1 + (w / 2) ^ 2) ^ (1 / 2 : ℂ)) ^ 2

theorem quadMellinPsi_def (z : ℂ) : quadMellinPsi z = z * (1 + z) ^ (-(1 / 2 : ℂ)) := rfl

theorem quadMellinPsiInv_def (w : ℂ) :
    quadMellinPsiInv w = -1 + (w / 2 + (1 + (w / 2) ^ 2) ^ (1 / 2 : ℂ)) ^ 2 := rfl

@[simp, grind =]
theorem quadMellinPsi_apply (z : ℂ) : quadMellinPsi z = z * (1 + z) ^ (-(1 / 2 : ℂ)) := rfl

@[simp, grind =]
theorem quadMellinPsiInv_apply (w : ℂ) :
    quadMellinPsiInv w = -1 + (w / 2 + (1 + (w / 2) ^ 2) ^ (1 / 2 : ℂ)) ^ 2 := rfl

/-- Specialization of `complexMellinPsi 2 ![1]` to `quadMellinPsi`. -/
@[grind =]
theorem complexMellinPsi_quad_eq (z : ℂ) :
    complexMellinPsi 2 ![1] ![z] 0 = quadMellinPsi z := by
  simp only [complexMellinPsi_apply, mellinW_apply, Fin.sum_univ_one, Matrix.cons_val_zero,
    Nat.cast_one, Nat.cast_ofNat, quadMellinPsi_apply]
  congr 2; norm_num

/-- Complex differentiability of `quadMellinPsi` on `{z | 1 + z ∈ Complex.slitPlane}`. -/
theorem differentiableOn_quadMellinPsi :
    DifferentiableOn ℂ quadMellinPsi {z : ℂ | 1 + z ∈ Complex.slitPlane} := fun _ hz ↦
  differentiableWithinAt_id.mul
    ((differentiableAt_id.const_add 1).differentiableWithinAt.cpow_const hz)

private lemma one_add_sq_half_mem_slitPlane_iff (w : ℂ) :
    1 + (w / 2) ^ 2 ∈ Complex.slitPlane ↔ ¬ (w.re = 0 ∧ 2 ≤ |w.im|) := by
  rw [Complex.mem_slitPlane_iff, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
    zero_add]
  have hsq_re : ((w / 2) ^ 2).re = (w.re ^ 2 - w.im ^ 2) / 4 := by
    simp only [sq, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.mul_re]; ring
  have hsq_im : ((w / 2) ^ 2).im = w.re * w.im / 2 := by
    simp only [sq, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.mul_im]; ring
  rw [hsq_re, hsq_im]
  constructor
  · rintro (hre | him) ⟨hre0, him2⟩
    · rw [hre0] at hre
      have hsq : w.im ^ 2 < 4 := by linarith
      rw [← sq_abs] at hsq; nlinarith [abs_nonneg w.im]
    · rw [hre0, zero_mul, zero_div] at him; exact him rfl
  · intro hnot
    by_cases hre0 : w.re = 0
    · left
      have hlt : |w.im| < 2 := lt_of_not_ge fun hge ↦ hnot ⟨hre0, hge⟩
      have hsq_lt : w.im ^ 2 < 4 := by rw [← sq_abs]; nlinarith [abs_nonneg w.im]
      rw [hre0]; linarith
    · by_cases him0 : w.im = 0
      · left; rw [him0]; nlinarith [sq_pos_of_ne_zero hre0]
      · right; exact div_ne_zero (mul_ne_zero hre0 him0) two_ne_zero

/-- Complex differentiability of `quadMellinPsiInv` outside the imaginary rays `|Im w| ≥ 2`. -/
theorem differentiableOn_quadMellinPsiInv :
    DifferentiableOn ℂ quadMellinPsiInv {w : ℂ | ¬ (w.re = 0 ∧ 2 ≤ |w.im|)} := by
  intro w hw
  have h1 : DifferentiableWithinAt ℂ (fun ζ : ℂ ↦ 1 + (ζ / 2) ^ 2)
      {w : ℂ | ¬ (w.re = 0 ∧ 2 ≤ |w.im|)} w :=
    (differentiableAt_const (1 : ℂ)).differentiableWithinAt.add
      ((differentiableAt_id.div_const (2 : ℂ)).pow 2).differentiableWithinAt
  have h2 : DifferentiableWithinAt ℂ (fun ζ : ℂ ↦ (1 + (ζ / 2) ^ 2) ^ (1 / 2 : ℂ))
      {w : ℂ | ¬ (w.re = 0 ∧ 2 ≤ |w.im|)} w :=
    h1.cpow_const ((one_add_sq_half_mem_slitPlane_iff w).mpr hw)
  have h3 : DifferentiableWithinAt ℂ
      (fun ζ : ℂ ↦ (ζ / 2 + (1 + (ζ / 2) ^ 2) ^ (1 / 2 : ℂ)) ^ 2)
      {w : ℂ | ¬ (w.re = 0 ∧ 2 ≤ |w.im|)} w :=
    ((differentiableAt_id.div_const (2 : ℂ)).differentiableWithinAt.add h2).pow 2
  exact (differentiableAt_const (-1 : ℂ)).differentiableWithinAt.add h3

private lemma half_cpow_re_pos {u : ℂ} (hu : u ∈ Complex.slitPlane) :
    0 < (u ^ (1 / 2 : ℂ)).re := by
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hu), mul_one_div,
    Complex.exp_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.log_im]
  have h1 := Complex.neg_pi_lt_arg u
  have h2 := lt_of_le_of_ne (Complex.arg_le_pi u) (Complex.slitPlane_arg_ne_pi hu)
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

private lemma quadMellinPsi_eq_sub_inv {z : ℂ} (hz : 1 + z ∈ Complex.slitPlane) :
    quadMellinPsi z = (1 + z) ^ (1 / 2 : ℂ) - ((1 + z) ^ (1 / 2 : ℂ))⁻¹ ∧
      ((1 + z) ^ (1 / 2 : ℂ)) ^ 2 = 1 + z ∧ 0 < ((1 + z) ^ (1 / 2 : ℂ)).re := by
  have hs_re : 0 < ((1 + z) ^ (1 / 2 : ℂ)).re := half_cpow_re_pos hz
  have hs_sq : ((1 + z) ^ (1 / 2 : ℂ)) ^ 2 = 1 + z := by simp [one_div]
  have hs_ne : (1 + z) ^ (1 / 2 : ℂ) ≠ 0 := fun h ↦ by
    rw [h, Complex.zero_re] at hs_re; exact lt_irrefl _ hs_re
  refine ⟨?_, hs_sq, hs_re⟩
  rw [quadMellinPsi_apply, show (1 + z) ^ (-(1 / 2 : ℂ)) = ((1 + z) ^ (1 / 2 : ℂ))⁻¹ from
      Complex.cpow_neg (1 + z) (1 / 2 : ℂ)]
  have hsub : z = (1 + z) - 1 := by ring
  calc z * ((1 + z) ^ (1 / 2 : ℂ))⁻¹
      = ((1 + z) - 1) * ((1 + z) ^ (1 / 2 : ℂ))⁻¹ := by rw [← hsub]
    _ = ((1 + z) ^ (1 / 2 : ℂ) * (1 + z) ^ (1 / 2 : ℂ) - 1) * ((1 + z) ^ (1 / 2 : ℂ))⁻¹ := by
        rw [← sq, hs_sq]
    _ = (1 + z) ^ (1 / 2 : ℂ) - ((1 + z) ^ (1 / 2 : ℂ))⁻¹ := by
        have hne : (1 + z) ^ (1 / 2 : ℂ) ≠ 0 := hs_ne
        field_simp [hne]

/-- Left-inverse identity `quadMellinPsiInv (quadMellinPsi z) = z` for `1 + z ∈ slitPlane`. -/
theorem quadMellinPsiInv_quadMellinPsi {z : ℂ} (hz : 1 + z ∈ Complex.slitPlane) :
    quadMellinPsiInv (quadMellinPsi z) = z := by
  obtain ⟨hpsi, hs_sq, hs_re⟩ := quadMellinPsi_eq_sub_inv hz
  set s : ℂ := (1 + z) ^ (1 / 2 : ℂ)
  have hs_ne : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs_re; exact lt_irrefl _ hs_re
  have hinner_eq : 1 + (quadMellinPsi z / 2) ^ 2 = ((s + s⁻¹) / 2) ^ 2 := by
    rw [hpsi]; field_simp [hs_ne]; ring
  have hhalf_re : 0 < ((s + s⁻¹) / 2).re := by
    rw [Complex.div_ofNat_re, Complex.add_re, Complex.inv_re]
    linarith [add_pos hs_re (div_pos hs_re (Complex.normSq_pos.mpr hs_ne))]
  have hsqrt_eq : (1 + (quadMellinPsi z / 2) ^ 2) ^ (1 / 2 : ℂ) = (s + s⁻¹) / 2 := by
    rw [hinner_eq]; simpa [one_div] using Complex.sq_cpow_two_inv hhalf_re
  rw [quadMellinPsiInv_apply, hsqrt_eq, hpsi,
    show (s - s⁻¹) / 2 + (s + s⁻¹) / 2 = s by ring, hs_sq]; ring

/-- `quadMellinPsi` maps `{z : ℂ | 1 + z ∈ Complex.slitPlane}` bijectively onto
`{w : ℂ | ¬ (w.re = 0 ∧ 2 ≤ |w.im|)}` with inverse `quadMellinPsiInv`. -/
theorem bijOn_quadMellinPsi :
    Set.BijOn quadMellinPsi
      {z : ℂ | 1 + z ∈ Complex.slitPlane}
      {w : ℂ | ¬ (w.re = 0 ∧ 2 ≤ |w.im|)} := by
  have hmaps : Set.MapsTo quadMellinPsi
      {z : ℂ | 1 + z ∈ Complex.slitPlane} {w : ℂ | ¬ (w.re = 0 ∧ 2 ≤ |w.im|)} := by
    intro z hz
    rw [Set.mem_ofPred]
    obtain ⟨hpsi, _, hs_re⟩ := quadMellinPsi_eq_sub_inv hz
    set s : ℂ := (1 + z) ^ (1 / 2 : ℂ)
    rintro ⟨hre0, him2⟩
    rw [hpsi] at hre0 him2
    have hre : s.re - s.re / Complex.normSq s = 0 := by
      simpa [Complex.sub_re, Complex.inv_re] using hre0
    have hnorm1 : Complex.normSq s = 1 := by
      have : s.re * (1 - (Complex.normSq s)⁻¹) = 0 := by
        linarith [show s.re / Complex.normSq s = s.re * (Complex.normSq s)⁻¹ by ring]
      exact inv_eq_one.mp (by linarith [(mul_eq_zero.mp this).resolve_left hs_re.ne'])
    have him_sq : s.im ^ 2 < 1 := by
      have hns : Complex.normSq s = s.re * s.re + s.im * s.im := Complex.normSq_apply s
      nlinarith [sq_pos_of_pos hs_re]
    have him_abs : |s.im| < 1 := by rw [← sq_abs] at him_sq; nlinarith [abs_nonneg s.im]
    have him_eq : (s - s⁻¹).im = 2 * s.im := by
      simp only [Complex.sub_im, Complex.inv_im, hnorm1, div_one]; ring
    rw [him_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at him2
    linarith
  have hright : ∀ w : ℂ, ¬ (w.re = 0 ∧ 2 ≤ |w.im|) →
      quadMellinPsi (quadMellinPsiInv w) = w ∧ 1 + quadMellinPsiInv w ∈ Complex.slitPlane := by
    intro w hw
    let r : ℂ := (1 + (w / 2) ^ 2) ^ (1 / 2 : ℂ)
    have hr_re : 0 < r.re := half_cpow_re_pos ((one_add_sq_half_mem_slitPlane_iff w).mpr hw)
    have hr_sq : r ^ 2 = 1 + (w / 2) ^ 2 := by simp [r, one_div]
    let s : ℂ := w / 2 + r
    have hs_ne : s ≠ 0 := fun hs0 ↦ by
      have hw2 : w / 2 = -r := eq_neg_of_add_eq_zero_left hs0
      have hr2 : r ^ 2 = 1 + r ^ 2 := by
        calc r ^ 2 = 1 + (w / 2) ^ 2 := hr_sq
          _ = 1 + (-r) ^ 2 := by rw [hw2]
          _ = 1 + r ^ 2 := by ring
      have h01 : (0 : ℂ) = 1 := by
        calc (0 : ℂ) = r ^ 2 - r ^ 2 := (sub_self _).symm
          _ = (1 + r ^ 2) - r ^ 2 := by rw [← hr2]
          _ = 1 := by ring
      exact zero_ne_one h01
    have hs_inv : s⁻¹ = r - w / 2 := inv_eq_of_mul_eq_one_right (by calc
      (w / 2 + r) * (r - w / 2) = r ^ 2 - (w / 2) ^ 2 := by ring
      _ = 1 := by rw [hr_sq]; ring)
    have hs_re : 0 < s.re := by
      have hre_add := congrArg Complex.re (show s + s⁻¹ = 2 * r by rw [hs_inv]; dsimp [s]; ring)
      simp only [Complex.add_re, Complex.inv_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, zero_mul, sub_zero] at hre_add
      have hnorm_pos : 0 < Complex.normSq s := Complex.normSq_pos.mpr hs_ne
      have hpos_prod : 0 < s.re * (1 + (Complex.normSq s)⁻¹) := by
        linarith [mul_pos two_pos hr_re,
          show s.re * (1 + (Complex.normSq s)⁻¹) = s.re + s.re / Complex.normSq s by ring]
      exact pos_of_mul_pos_left hpos_prod (by positivity)
    have hs2_slit : s ^ 2 ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_cases him0 : (s ^ 2).im = 0
      · left
        have h2reim : 2 * s.re * s.im = 0 := by
          have : (s ^ 2).im = 2 * s.re * s.im := by simp [sq, Complex.mul_im]; ring
          exact this.symm.trans him0
        have him_s0 : s.im = 0 := (mul_eq_zero.mp h2reim).elim
          (fun h ↦ absurd ((mul_eq_zero.mp h).resolve_left two_ne_zero) hs_re.ne') id
        simp [sq, Complex.mul_re, him_s0, mul_pos hs_re hs_re]
      · exact Or.inr him0
    have h1add : 1 + quadMellinPsiInv w = s ^ 2 := by
      rw [quadMellinPsiInv_apply]; dsimp [s, r]; ring
    have hpsi : quadMellinPsi (quadMellinPsiInv w) = w := by
      rw [quadMellinPsi_apply, h1add, Complex.cpow_neg,
        show (s ^ 2) ^ (1 / 2 : ℂ) = s by simpa [one_div] using Complex.sq_cpow_two_inv hs_re,
        show quadMellinPsiInv w = s ^ 2 - 1 by rw [quadMellinPsiInv_apply]; dsimp [s, r]; ring]
      calc (s ^ 2 - 1) * s⁻¹ = s - s⁻¹ := by field_simp [hs_ne]
        _ = (w / 2 + r) - (r - w / 2) := by rw [hs_inv]
        _ = w := by ring
    exact ⟨hpsi, h1add ▸ hs2_slit⟩
  refine ⟨hmaps, fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_, fun w hw ↦
    ⟨quadMellinPsiInv w, (hright w hw).2, (hright w hw).1⟩⟩
  rw [← quadMellinPsiInv_quadMellinPsi hz₁, hEq, quadMellinPsiInv_quadMellinPsi hz₂]

/-- Logarithmic parametrization `quadMellinPsi (-1 + exp (s + i t)) = 2 sinh ((s + i t) / 2)` for
`-π < t < π`. -/
theorem quadMellinPsi_neg_one_add_exp (s : ℝ) {t : ℝ} (ht1 : -Real.pi < t) (ht2 : t < Real.pi) :
    quadMellinPsi (-1 + Complex.exp ((s : ℂ) + (t : ℂ) * Complex.I)) =
      2 * Complex.sinh (((s : ℂ) + (t : ℂ) * Complex.I) / 2) := by
  let w : ℂ := (s : ℂ) + (t : ℂ) * Complex.I
  have hw_im : w.im = t := by simp [w]
  have hlog : Complex.log (Complex.exp w) = w :=
    Complex.log_exp (hw_im ▸ ht1) (hw_im ▸ ht2.le)
  have hexp_half : (Complex.exp w) ^ (-(1 / 2 : ℂ)) = Complex.exp (-(w / 2)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero w), hlog]; congr 1; ring
  rw [quadMellinPsi_apply, show 1 + (-1 + Complex.exp w) = Complex.exp w by ring, hexp_half]
  have hexp_mul : Complex.exp w * Complex.exp (-(w / 2)) = Complex.exp (w / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc (-1 + Complex.exp w) * Complex.exp (-(w / 2))
      = Complex.exp w * Complex.exp (-(w / 2)) - Complex.exp (-(w / 2)) := by ring
    _ = Complex.exp (w / 2) - Complex.exp (-(w / 2)) := by rw [hexp_mul]
    _ = 2 * Complex.sinh (w / 2) := by rw [Complex.sinh]; ring

/-- Under `ξ = -1 + exp (s + i t)` (`-π < t < π`),
`Re(quadMellinPsi ξ) = 2 sinh(s/2) cos(t/2)` and `Im(quadMellinPsi ξ) = 2 cosh(s/2) sin(t/2)`. -/
theorem quadMellinPsi_neg_one_add_exp_re_im (s : ℝ) {t : ℝ}
    (ht1 : -Real.pi < t) (ht2 : t < Real.pi) :
    (quadMellinPsi (-1 + Complex.exp ((s : ℂ) + (t : ℂ) * Complex.I))).re =
        2 * Real.sinh (s / 2) * Real.cos (t / 2) ∧
      (quadMellinPsi (-1 + Complex.exp ((s : ℂ) + (t : ℂ) * Complex.I))).im =
        2 * Real.cosh (s / 2) * Real.sin (t / 2) := by
  have hcmplx : 2 * Complex.sinh (((s : ℂ) + (t : ℂ) * Complex.I) / 2) =
      ((2 * Real.sinh (s / 2) * Real.cos (t / 2) : ℝ) : ℂ) +
        ((2 * Real.cosh (s / 2) * Real.sin (t / 2) : ℝ) : ℂ) * Complex.I := by
    rw [show ((s : ℂ) + (t : ℂ) * Complex.I) / 2 =
        ((s / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
      ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [quadMellinPsi_neg_one_add_exp s ht1 ht2, hcmplx]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, mul_one, zero_add, and_self]

/-- For fixed `t ∈ (-π, π)` with `t ≠ 0`, `w = quadMellinPsi (-1 + exp (s + i t))` traces the
hyperbola branch `(w.im / sin(t/2))^2 - (w.re / cos(t/2))^2 = 4` with `0 ≤ t * w.im`. -/
theorem quadMellinPsi_hyperbola (s : ℝ) {t : ℝ} (ht1 : -Real.pi < t) (ht2 : t < Real.pi)
    (ht0 : t ≠ 0) :
    let w := quadMellinPsi (-1 + Complex.exp ((s : ℂ) + (t : ℂ) * Complex.I))
    (w.im / Real.sin (t / 2)) ^ 2 - (w.re / Real.cos (t / 2)) ^ 2 = 4 ∧ 0 ≤ t * w.im := by
  intro w
  obtain ⟨hre, him⟩ := quadMellinPsi_neg_one_add_exp_re_im s ht1 ht2
  have hsin_ne : Real.sin (t / 2) ≠ 0 := (lt_or_gt_of_ne ht0).elim
    (fun h ↦ (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [Real.pi_pos])).ne)
    (fun h ↦ (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne')
  have hcos_pos : 0 < Real.cos (t / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  change (w.im / Real.sin (t / 2)) ^ 2 - (w.re / Real.cos (t / 2)) ^ 2 = 4 ∧ 0 ≤ t * w.im
  rw [hre, him]
  refine ⟨?_, ?_⟩
  · rw [show 2 * Real.cosh (s / 2) * Real.sin (t / 2) / Real.sin (t / 2) =
        2 * Real.cosh (s / 2) by field_simp [hsin_ne],
      show 2 * Real.sinh (s / 2) * Real.cos (t / 2) / Real.cos (t / 2) =
        2 * Real.sinh (s / 2) by field_simp [hcos_pos.ne']]
    calc (2 * Real.cosh (s / 2)) ^ 2 - (2 * Real.sinh (s / 2)) ^ 2
        = 4 * (Real.cosh (s / 2) ^ 2 - Real.sinh (s / 2) ^ 2) := by ring
      _ = 4 := by rw [Real.cosh_sq_sub_sinh_sq, mul_one]
  · have hcosh_pos := Real.cosh_pos (s / 2)
    rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · exact mul_nonneg_of_nonpos_of_nonpos hneg.le (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg zero_le_two hcosh_pos.le)
        (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [Real.pi_pos])).le)
    · exact mul_nonneg hpos.le (mul_nonneg (mul_nonneg zero_le_two hcosh_pos.le)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).le)

end Remark1

end Papers.arxiv_2110_00281
