module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, "On the prescribed-time
   attractivity and frozen-time eigenvalues of linear time-varying systems", arXiv:2112.12120
   (v1), https://arxiv.org/abs/2112.12120, DOI:
   https://doi.org/10.1016/j.automatica.2022.110173. Original paper copyright (c) 2021 Amir
   Shakouri, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2112_12120.Defs

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Differential Lyapunov Characterization and Weyl–Fulton Eigenvalue Inequalities

This module formalizes Lemmas 2–4 and Theorem 2 of Section 3 of Amir Shakouri,
*"On the prescribed-time attractivity and frozen-time eigenvalues of linear time-varying systems"*
(`arXiv:2112.12120v1`):

1. **Lemma 2** (`\eqref{eq:lem:2-1}`–`\eqref{eq:lem:2-4}`): trajectory quadratic
   form derivatives (`hasDerivWithinAt_quadForm_lyapunovDeriv`,
   `hasDerivAt_quadForm_lyapunovDeriv`), sufficiency of the differential Lyapunov inequalities
   (`quadForm_le_of_lyapunov_ineq`, `quadForm_lt_one_of_lyapunov_ineq`,
   `quadForm_lt_one_of_lyapunov_posDef`, `quadForm_lt_one_of_lyapunov_posDef_of_le_one`),
   the `1 × 1` boundary counterexample for strict `P(0) < R`
   (`exists_lem2_strict_boundary_counterexample`), and the bidirectional `C^1` ellipsoid
   equivalences (`quadForm_lt_one_iff_exists_lyapunov_posSemidef`,
   `quadForm_lt_one_of_le_one_iff_exists_lyapunov_posDef`, and their time-varying `Γ` forms
   `quadForm_lt_one_iff_exists_lyapunov_posSemidef_fun`,
   `quadForm_lt_one_of_le_one_iff_exists_lyapunov_posDef_fun`).
2. **Lemma 3 and Lemma 4** (`\eqref{eq:lem:3-1}`, and ):
   Weyl–Fulton eigenvalue sum inequalities (`eigenvalues₀_add_eigenvalues₀_le_of_add_eq`,
   `eigenvalues₀_add_eigenvalues₀_le_of_add_eq_of_index_eq`) and real symmetric extremum bounds
   (`minEigenvalueRe_add_spectralAbscissa_le_spectralAbscissa_add`,
   `minEigenvalueRe_add_spectralAbscissa_nonpos_of_neg_add_posSemidef`,
   `minEigenvalueRe_add_spectralAbscissa_neg_of_neg_add_posDef`,
   `minEigenvalueRe_le_minEigenvalueRe_of_sub_posSemidef`).
3. **Theorem 2** (`\eqref{eq:th:2-1}`–`\eqref{eq:th:2-2}`): necessary and
   sufficient `C^1` differential Lyapunov characterization of prescribed-time attractivity
   (`isPTAAt_of_exists_lyapunov_posSemidef`, `isPTAAt_of_exists_lyapunov`,
   `exists_lyapunov_of_isPTAAt`, `isPTAAt_iff_exists_lyapunov` for `ε > 0`, and
   `isPTAAt_iff_exists_lyapunov_Ioo` for `ε ∈ (0, τ)`).

## Main declarations

* `Papers.arxiv_2112_12120.hasDerivWithinAt_quadForm_lyapunovDeriv`,
  `Papers.arxiv_2112_12120.hasDerivAt_quadForm_lyapunovDeriv`,
  `Papers.arxiv_2112_12120.quadForm_le_of_lyapunov_ineq`,
  `Papers.arxiv_2112_12120.quadForm_lt_one_of_lyapunov_ineq`,
  `Papers.arxiv_2112_12120.quadForm_lt_one_of_lyapunov_posDef`,
  `Papers.arxiv_2112_12120.quadForm_lt_one_of_lyapunov_posDef_of_le_one`,
  `Papers.arxiv_2112_12120.exists_lem2_strict_boundary_counterexample`,
  `Papers.arxiv_2112_12120.quadForm_lt_one_iff_exists_lyapunov_posSemidef`,
  `Papers.arxiv_2112_12120.quadForm_lt_one_of_le_one_iff_exists_lyapunov_posDef`,
  `Papers.arxiv_2112_12120.quadForm_lt_one_iff_exists_lyapunov_posSemidef_fun`,
  `Papers.arxiv_2112_12120.quadForm_lt_one_of_le_one_iff_exists_lyapunov_posDef_fun`.
* `Papers.arxiv_2112_12120.eigenvalues₀_add_eigenvalues₀_le_of_add_eq`,
  `Papers.arxiv_2112_12120.eigenvalues₀_add_eigenvalues₀_le_of_add_eq_of_index_eq`,
  `Papers.arxiv_2112_12120.minEigenvalueRe_add_spectralAbscissa_le_spectralAbscissa_add`,
  `Papers.arxiv_2112_12120.minEigenvalueRe_add_spectralAbscissa_nonpos_of_neg_add_posSemidef`,
  `Papers.arxiv_2112_12120.minEigenvalueRe_add_spectralAbscissa_neg_of_neg_add_posDef`,
  `Papers.arxiv_2112_12120.minEigenvalueRe_le_minEigenvalueRe_of_sub_posSemidef`.
* `Papers.arxiv_2112_12120.isPTAAt_of_exists_lyapunov_posSemidef`,
  `Papers.arxiv_2112_12120.isPTAAt_of_exists_lyapunov`,
  `Papers.arxiv_2112_12120.exists_lyapunov_of_isPTAAt`,
  `Papers.arxiv_2112_12120.isPTAAt_iff_exists_lyapunov`,
  `Papers.arxiv_2112_12120.isPTAAt_iff_exists_lyapunov_Ioo`.

## Source correspondence

* Source paper: `arXiv:2112.12120v1`, `root.tex`.
*  (`\eqref{eq:lem:2-1}`–`\eqref{eq:lem:2-4}`):
  `quadForm_lt_one_iff_exists_lyapunov_posSemidef`,
  `quadForm_lt_one_of_le_one_iff_exists_lyapunov_posDef`,
  `quadForm_lt_one_iff_exists_lyapunov_posSemidef_fun`,
  `quadForm_lt_one_of_le_one_iff_exists_lyapunov_posDef_fun`,
  `exists_lem2_strict_boundary_counterexample`.
*  (`\eqref{eq:lem:3-1}`) and :
  `eigenvalues₀_add_eigenvalues₀_le_of_add_eq`,
  `eigenvalues₀_add_eigenvalues₀_le_of_add_eq_of_index_eq`,
  `minEigenvalueRe_add_spectralAbscissa_nonpos_of_neg_add_posSemidef`,
  `minEigenvalueRe_add_spectralAbscissa_neg_of_neg_add_posDef`.
*  (`\eqref{eq:th:2-1}`–`\eqref{eq:th:2-2}`):
  `isPTAAt_of_exists_lyapunov`, `exists_lyapunov_of_isPTAAt`, `isPTAAt_iff_exists_lyapunov`,
  `isPTAAt_iff_exists_lyapunov_Ioo`.
-/

public section

namespace Papers.arxiv_2112_12120

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Operator NNReal Topology

/-! ### Quadratic-Form Derivatives and Matrix Helpers -/

section QuadFormHelpers

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private lemma isHermitian_of_isSymm_real {M : Matrix ι ι ℝ} (h : M.IsSymm) :
    M.IsHermitian := by
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

omit [Fintype ι] in
private lemma isSymm_of_posDef_real {M : Matrix ι ι ℝ} (h : M.PosDef) : M.IsSymm := by
  have hH := h.isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hH

private lemma dotProduct_transpose_mul_add_mul_mulVec {A P : Matrix ι ι ℝ} (x : ι → ℝ) :
    (A *ᵥ x) ⬝ᵥ P *ᵥ x + x ⬝ᵥ P *ᵥ (A *ᵥ x) = x ⬝ᵥ (Aᵀ * P + P * A) *ᵥ x := by
  have h1 : (A *ᵥ x) ⬝ᵥ P *ᵥ x = x ⬝ᵥ (Aᵀ * P) *ᵥ x := by
    rw [dotProduct_comm (A *ᵥ x) (P *ᵥ x), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct_comm, Matrix.mulVec_mulVec]
  rw [h1, Matrix.mulVec_mulVec, Matrix.add_mulVec, dotProduct_add]

/-- **Quadratic-form derivative along LTV trajectories (`HasDerivWithinAt` form)**. -/
theorem hasDerivWithinAt_quadForm_lyapunovDeriv {A P P' : ℝ → Matrix ι ι ℝ} {x : ℝ → ι → ℝ}
    {S : Set ℝ} {s : ℝ}
    (hx : HasDerivWithinAt x (A s *ᵥ x s) S s) (hP : HasDerivWithinAt P (P' s) S s) :
    HasDerivWithinAt (fun r ↦ x r ⬝ᵥ P r *ᵥ x r)
      (x s ⬝ᵥ lyapunovDeriv (A s) (P s) (P' s) *ᵥ x s) S s := by
  have hxi : ∀ i : ι, HasDerivWithinAt (fun r ↦ x r i) ((A s *ᵥ x s) i) S s := fun i ↦ by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt s hx
  have hPij : ∀ i j : ι, HasDerivWithinAt (fun r ↦ P r i j) (P' s i j) S s := fun i j ↦
    ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap).hasFDerivAt.comp_hasDerivWithinAt s hP
  have hsum : HasDerivWithinAt (fun r ↦ ∑ i : ι, ∑ j : ι, x r i * P r i j * x r j)
      (∑ i : ι, ∑ j : ι, (((A s *ᵥ x s) i * P s i j + x s i * P' s i j) * x s j +
        x s i * P s i j * (A s *ᵥ x s) j)) S s := HasDerivWithinAt.fun_sum fun i _ ↦
      HasDerivWithinAt.fun_sum fun j _ ↦ ((hxi i).mul (hPij i j)).mul (hxi j)
  have hfun : (fun r ↦ ∑ i : ι, ∑ j : ι, x r i * P r i j * x r j) = fun r ↦ x r ⬝ᵥ P r *ᵥ x r := by
    ext r; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [hfun] at hsum; refine hsum.congr_deriv ?_
  set v : ι → ℝ := A s *ᵥ x s
  have hval : (∑ i : ι, ∑ j : ι, ((v i * P s i j + x s i * P' s i j) * x s j +
      x s i * P s i j * v j)) = x s ⬝ᵥ P' s *ᵥ x s + (v ⬝ᵥ P s *ᵥ x s + x s ⬝ᵥ P s *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hval, dotProduct_transpose_mul_add_mul_mulVec, lyapunovDeriv_def]
  simp only [Matrix.add_mulVec, dotProduct_add]; ring

/-- **Quadratic-form derivative along LTV trajectories (`HasDerivAt` form)**. -/
theorem hasDerivAt_quadForm_lyapunovDeriv {A P P' : ℝ → Matrix ι ι ℝ} {x : ℝ → ι → ℝ}
    {s : ℝ} (hx : HasDerivAt x (A s *ᵥ x s) s) (hP : HasDerivAt P (P' s) s) :
    HasDerivAt (fun r ↦ x r ⬝ᵥ P r *ᵥ x r)
      (x s ⬝ᵥ lyapunovDeriv (A s) (P s) (P' s) *ᵥ x s) s := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_quadForm_lyapunovDeriv hx.hasDerivWithinAt hP.hasDerivWithinAt

private lemma hasDerivWithinAt_transpose_mul_const_mul {As : Matrix ι ι ℝ} {Ψ : ℝ → Matrix ι ι ℝ}
    {Q : Matrix ι ι ℝ} {S : Set ℝ} {s : ℝ} (hΨ : HasDerivWithinAt Ψ (-(Ψ s * As)) S s) :
    HasDerivWithinAt (fun r ↦ (Ψ r)ᵀ * Q * Ψ r)
      (-(Asᵀ * ((Ψ s)ᵀ * Q * Ψ s) + ((Ψ s)ᵀ * Q * Ψ s) * As)) S s := by
  classical
  let trCLM : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
    (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hΨT : HasDerivWithinAt (fun r ↦ (Ψ r)ᵀ) (-(Asᵀ * (Ψ s)ᵀ)) S s := by
    refine (trCLM.hasFDerivAt.comp_hasDerivWithinAt s hΨ).congr_deriv ?_
    change (-(Ψ s * As))ᵀ = -(Asᵀ * (Ψ s)ᵀ); rw [Matrix.transpose_neg, Matrix.transpose_mul]
  refine ((hΨT.mul_const Q).mul hΨ).congr_deriv ?_
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, ← neg_add]

private lemma isSymm_transpose_mul_mul {M B : Matrix ι ι ℝ} (hB : B.IsSymm) :
    (Mᵀ * B * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hB.eq, Matrix.mul_assoc]

private lemma dotProduct_mulVec_transpose_mul_mul (M B : Matrix ι ι ℝ) (v : ι → ℝ) :
    (M *ᵥ v) ⬝ᵥ B *ᵥ (M *ᵥ v) = v ⬝ᵥ (Mᵀ * B * M) *ᵥ v := by
  rw [dotProduct_comm (M *ᵥ v) (B *ᵥ (M *ᵥ v)), Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private lemma posDef_transpose_mul_mul_of_mul_eq_one [DecidableEq ι] {Φ Ψ Δ : Matrix ι ι ℝ}
    (hΦΨ : Φ * Ψ = 1) (hΔ : Δ.PosDef) : (Ψᵀ * Δ * Ψ).PosDef := by
  refine (Matrix.posDef_iff_dotProduct_mulVec (M := Ψᵀ * Δ * Ψ)).mpr
    ⟨isHermitian_of_isSymm_real (isSymm_transpose_mul_mul (isSymm_of_posDef_real hΔ)),
      fun v hv ↦ ?_⟩
  rw [star_trivial, ← dotProduct_mulVec_transpose_mul_mul]
  have hΨv_ne : Ψ *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
    calc v = (Φ * Ψ) *ᵥ v := by rw [hΦΨ, Matrix.one_mulVec]
      _ = Φ *ᵥ (Ψ *ᵥ v) := (Matrix.mulVec_mulVec v Φ Ψ).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  simpa only [star_trivial] using hΔ.dotProduct_mulVec_pos hΨv_ne

end QuadFormHelpers

/-! ### Lemma 2: Finite-Horizon Differential Lyapunov Ellipsoid Characterization -/

section Lemma2

variable {ι : Type*} [Fintype ι]

private lemma continuousOn_quadForm {P : ℝ → Matrix ι ι ℝ} {x : ℝ → ι → ℝ} {S : Set ℝ}
    (hP : ContinuousOn P S) (hx : ContinuousOn x S) :
    ContinuousOn (fun r ↦ x r ⬝ᵥ P r *ᵥ x r) S :=
  (continuous_fst.dotProduct (continuous_snd.matrix_mulVec continuous_fst)).comp_continuousOn
    (hx.prodMk hP)

private lemma dotProduct_le_of_sub_posSemidef {M N : Matrix ι ι ℝ} (h : (M - N).PosSemidef)
    (v : ι → ℝ) : v ⬝ᵥ N *ᵥ v ≤ v ⬝ᵥ M *ᵥ v := by
  have h0 : 0 ≤ v ⬝ᵥ (M - N) *ᵥ v := h.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, dotProduct_sub] at h0; linarith

private lemma dotProduct_lt_of_sub_posDef {M N : Matrix ι ι ℝ} (h : (M - N).PosDef)
    {v : ι → ℝ} (hv : v ≠ 0) : v ⬝ᵥ N *ᵥ v < v ⬝ᵥ M *ᵥ v := by
  have h0 : 0 < v ⬝ᵥ (M - N) *ᵥ v := h.dotProduct_mulVec_pos hv
  rw [Matrix.sub_mulVec, dotProduct_sub] at h0; linarith

private lemma is_const_on_Icc_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ s ∈ Icc 0 t, HasDerivWithinAt f 0 (Icc 0 t) s) {s : ℝ} (hs : s ∈ Icc 0 t) :
    f s = f 0 := by
  have hcont : ContinuousOn f (Icc 0 t) := fun r hr ↦ (hf r hr).continuousWithinAt
  have hd : ∀ r ∈ interior (Icc 0 t), HasDerivWithinAt f 0 (interior (Icc 0 t)) r := fun r hr ↦ by
    rw [interior_Icc] at hr ⊢; exact (hf r ⟨hr.1.le, hr.2.le⟩).mono Ioo_subset_Icc_self
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  exact le_antisymm
    (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hcont hd (fun _ _ ↦ le_rfl) h0 hs hs.1)
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hcont hd (fun _ _ ↦ le_rfl) h0 hs hs.1)

/-- **Differential Lyapunov quadratic-form comparison**. -/
theorem quadForm_le_of_lyapunov_ineq {A P P' : ℝ → Matrix ι ι ℝ} {R Γ : Matrix ι ι ℝ}
    {x : ℝ → ι → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hP_cont : ContinuousOn P (Icc 0 t))
    (hP_deriv : ∀ s ∈ Ioo 0 t, HasDerivWithinAt P (P' s) (Icc 0 t) s)
    (hLyap : ∀ s ∈ Ioo 0 t, (-(lyapunovDeriv (A s) (P s) (P' s))).PosSemidef)
    (hTerm : (P t - Γ).PosSemidef) (hInit : (R - P 0).PosSemidef)
    (hx : ∀ s ∈ Icc 0 t, HasDerivWithinAt x (A s *ᵥ x s) (Icc 0 t) s) :
    x t ⬝ᵥ Γ *ᵥ x t ≤ x t ⬝ᵥ P t *ᵥ x t ∧ x t ⬝ᵥ P t *ᵥ x t ≤ x 0 ⬝ᵥ P 0 *ᵥ x 0 ∧
      x 0 ⬝ᵥ P 0 *ᵥ x 0 ≤ x 0 ⬝ᵥ R *ᵥ x 0 ∧ x t ⬝ᵥ Γ *ᵥ x t ≤ x 0 ⬝ᵥ R *ᵥ x 0 := by
  let V : ℝ → ℝ := fun s ↦ x s ⬝ᵥ P s *ᵥ x s
  have hV_cont : ContinuousOn V (Icc 0 t) :=
    continuousOn_quadForm hP_cont (fun s hs ↦ (hx s hs).continuousWithinAt)
  have hV_deriv : ∀ s ∈ interior (Icc 0 t),
      HasDerivWithinAt V (x s ⬝ᵥ lyapunovDeriv (A s) (P s) (P' s) *ᵥ x s)
        (interior (Icc 0 t)) s := fun s hs ↦ by
    rw [interior_Icc] at hs ⊢
    exact hasDerivWithinAt_quadForm_lyapunovDeriv
      ((hx s ⟨hs.1.le, hs.2.le⟩).mono Ioo_subset_Icc_self)
      ((hP_deriv s hs).mono Ioo_subset_Icc_self)
  have hV_nonpos : ∀ s ∈ interior (Icc 0 t),
      x s ⬝ᵥ lyapunovDeriv (A s) (P s) (P' s) *ᵥ x s ≤ 0 := fun s hs ↦ by
    rw [interior_Icc] at hs
    have hnn := (hLyap s hs).dotProduct_mulVec_nonneg (x s)
    rw [Matrix.neg_mulVec, dotProduct_neg, star_trivial] at hnn; linarith
  have hV_anti : AntitoneOn V (Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hV_cont hV_deriv hV_nonpos
  have h1 : x t ⬝ᵥ Γ *ᵥ x t ≤ V t := dotProduct_le_of_sub_posSemidef hTerm (x t)
  have h2 : V t ≤ V 0 := hV_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have h3 : V 0 ≤ x 0 ⬝ᵥ R *ᵥ x 0 := dotProduct_le_of_sub_posSemidef hInit (x 0)
  exact ⟨h1, h2, h3, (h1.trans h2).trans h3⟩

/-- **Sufficiency of the differential Lyapunov inequalities (`PosSemidef` form)**. -/
theorem quadForm_lt_one_of_lyapunov_ineq {A P P' : ℝ → Matrix ι ι ℝ} {R Γ : Matrix ι ι ℝ}
    {x : ℝ → ι → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hP_cont : ContinuousOn P (Icc 0 t))
    (hP_deriv : ∀ s ∈ Ioo 0 t, HasDerivWithinAt P (P' s) (Icc 0 t) s)
    (hLyap : ∀ s ∈ Ioo 0 t, (-(lyapunovDeriv (A s) (P s) (P' s))).PosSemidef)
    (hTerm : (P t - Γ).PosSemidef) (hInit : (R - P 0).PosSemidef)
    (hx : ∀ s ∈ Icc 0 t, HasDerivWithinAt x (A s *ᵥ x s) (Icc 0 t) s)
    (hx0 : x 0 ⬝ᵥ R *ᵥ x 0 < 1) : x t ⬝ᵥ Γ *ᵥ x t < 1 :=
  (quadForm_le_of_lyapunov_ineq ht hP_cont hP_deriv hLyap hTerm hInit hx).2.2.2.trans_lt hx0

/-- **Sufficiency of the strict differential Lyapunov inequalities (`PosDef` form)**. -/
theorem quadForm_lt_one_of_lyapunov_posDef {A P P' : ℝ → Matrix ι ι ℝ} {R Γ : Matrix ι ι ℝ}
    {x : ℝ → ι → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hP_cont : ContinuousOn P (Icc 0 t))
    (hP_deriv : ∀ s ∈ Ioo 0 t, HasDerivWithinAt P (P' s) (Icc 0 t) s)
    (hLyap : ∀ s ∈ Ioo 0 t, (-(lyapunovDeriv (A s) (P s) (P' s))).PosDef)
    (hTerm : (P t - Γ).PosSemidef) (hInit : (R - P 0).PosDef)
    (hx : ∀ s ∈ Icc 0 t, HasDerivWithinAt x (A s *ᵥ x s) (Icc 0 t) s)
    (hx0 : x 0 ⬝ᵥ R *ᵥ x 0 < 1) : x t ⬝ᵥ Γ *ᵥ x t < 1 :=
  quadForm_lt_one_of_lyapunov_ineq ht hP_cont hP_deriv
    (fun s hs ↦ (hLyap s hs).posSemidef) hTerm hInit.posSemidef hx hx0

/-- **Strict closed-ellipsoid contraction under `P(0) < R`**. -/
theorem quadForm_lt_one_of_lyapunov_posDef_of_le_one {A P P' : ℝ → Matrix ι ι ℝ}
    {R Γ : Matrix ι ι ℝ} {x : ℝ → ι → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hP_cont : ContinuousOn P (Icc 0 t))
    (hP_deriv : ∀ s ∈ Ioo 0 t, HasDerivWithinAt P (P' s) (Icc 0 t) s)
    (hLyap : ∀ s ∈ Ioo 0 t, (-(lyapunovDeriv (A s) (P s) (P' s))).PosSemidef)
    (hTerm : (P t - Γ).PosSemidef) (hInit : (R - P 0).PosDef)
    (hx : ∀ s ∈ Icc 0 t, HasDerivWithinAt x (A s *ᵥ x s) (Icc 0 t) s)
    (hne : x 0 ≠ 0) (hx0 : x 0 ⬝ᵥ R *ᵥ x 0 ≤ 1) : x t ⬝ᵥ Γ *ᵥ x t < 1 := by
  obtain ⟨h1, h2, _⟩ :=
    quadForm_le_of_lyapunov_ineq ht hP_cont hP_deriv hLyap hTerm hInit.posSemidef hx
  exact ((h1.trans h2).trans_lt (dotProduct_lt_of_sub_posDef hInit hne)).trans_le hx0

private lemma antitone_endpoints_of_finset (S : Finset ℝ) {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ s ∈ Ioo a b \ (S : Set ℝ), HasDerivWithinAt f (f' s) (Icc a b) s)
    (hf_nonpos : ∀ s ∈ Ioo a b \ (S : Set ℝ), f' s ≤ 0) :
    f b ≤ f a := by
  suffices h : ∀ (n : ℕ) {a b : ℝ}, a ≤ b →
      (S.filter (fun s ↦ a < s ∧ s < b)).card = n →
      ContinuousOn f (Icc a b) →
      (∀ s ∈ Ioo a b \ (S : Set ℝ), HasDerivWithinAt f (f' s) (Icc a b) s) →
      (∀ s ∈ Ioo a b \ (S : Set ℝ), f' s ≤ 0) →
      f b ≤ f a from
    h _ hab rfl hf_cont hf_deriv hf_nonpos
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hab hcard hcont hderiv hnonpos
    set T := S.filter (fun s ↦ a < s ∧ s < b)
    by_cases hT : T.Nonempty
    · let c := T.min' hT
      have hc_mem : c ∈ T := Finset.min'_mem T hT
      have hac : a < c := (Finset.mem_filter.mp hc_mem).2.1
      have hcb : c < b := (Finset.mem_filter.mp hc_mem).2.2
      have hIcc_ac : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hcb.le
      have hIcc_cb : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hac.le
      have hfc : f c ≤ f a := by
        have hanti : AntitoneOn f (Icc a c) := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc a c)
            (hcont.mono hIcc_ac) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
          · rw [interior_Icc] at hs
            have hs_not_S : s ∉ (S : Set ℝ) := fun hsS ↦
              not_lt_of_ge (Finset.min'_le T s (Finset.mem_filter.mpr ⟨hsS, hs.1, hs.2.trans hcb⟩))
                hs.2
            exact (hderiv s ⟨⟨hs.1, hs.2.trans hcb⟩, hs_not_S⟩).mono
              (by rw [interior_Icc]; exact Ioo_subset_Icc_self.trans hIcc_ac)
          · rw [interior_Icc] at hs
            have hs_not_S : s ∉ (S : Set ℝ) := fun hsS ↦
              not_lt_of_ge (Finset.min'_le T s (Finset.mem_filter.mpr ⟨hsS, hs.1, hs.2.trans hcb⟩))
                hs.2
            exact hnonpos s ⟨⟨hs.1, hs.2.trans hcb⟩, hs_not_S⟩
        exact hanti ⟨le_rfl, hac.le⟩ ⟨hac.le, le_rfl⟩ hac.le
      have hfb : f b ≤ f c := by
        set T' := S.filter (fun s ↦ c < s ∧ s < b)
        have hT'_ssub : T' ⊂ T := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun s hs ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨hsS, hcs, hsb⟩ := Finset.mem_filter.mp hs
            exact Finset.mem_filter.mpr ⟨hsS, hac.trans hcs, hsb⟩
          · have hc_T' : c ∈ T' := heq ▸ hc_mem
            exact lt_irrefl c (Finset.mem_filter.mp hc_T').2.1
        have hT'_lt : T'.card < n := hcard ▸ Finset.card_lt_card hT'_ssub
        exact ih T'.card hT'_lt hcb.le rfl (hcont.mono hIcc_cb)
          (fun s hs ↦ (hderiv s ⟨⟨hac.trans hs.1.1, hs.1.2⟩, hs.2⟩).mono hIcc_cb)
          (fun s hs ↦ hnonpos s ⟨⟨hac.trans hs.1.1, hs.1.2⟩, hs.2⟩)
      exact hfb.trans hfc
    · have hanti : AntitoneOn f (Icc a b) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc a b) hcont
          (fun s hs ↦ ?_) (fun s hs ↦ ?_)
        · rw [interior_Icc] at hs
          have hs_not_S : s ∉ (S : Set ℝ) := fun hsS ↦
            hT ⟨s, Finset.mem_filter.mpr ⟨hsS, hs.1, hs.2⟩⟩
          exact (hderiv s ⟨hs, hs_not_S⟩).mono (by rw [interior_Icc]; exact Ioo_subset_Icc_self)
        · rw [interior_Icc] at hs
          have hs_not_S : s ∉ (S : Set ℝ) := fun hsS ↦
            hT ⟨s, Finset.mem_filter.mpr ⟨hsS, hs.1, hs.2⟩⟩
          exact hnonpos s ⟨hs, hs_not_S⟩
      exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- **Boundary counterexample to the literal forward implication of strict `P(0) < R` in Lemma 2**
(`\eqref{eq:lem:2-1}`–`\eqref{eq:lem:2-4}`): for the smooth
(`ContDiffOn`/`ContinuousOn`) LTV system `A = 0`, `R = 1`, `Γ = 1` on `Fin 1` (admitting a
nontrivial trajectory `x 0 ≠ 0`), open-ellipsoid invariance holds at `t = 1` while for every
finite breakpoint set `S : Finset ℝ` no continuous piecewise-differentiable symmetric `P`
(differentiable off `S`) satisfies the differential Lyapunov inequality with strict `P(0) < R`. -/
theorem exists_lem2_strict_boundary_counterexample :
    ∃ (A : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (R Γ : Matrix (Fin 1) (Fin 1) ℝ),
      ContDiffOn ℝ ⊤ A (Icc 0 1) ∧ R.PosDef ∧ Γ.PosDef ∧
      (∃ x : ℝ → Fin 1 → ℝ,
        (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (A s *ᵥ x s) (Icc 0 1) s) ∧ x 0 ≠ 0) ∧
      (∀ x : ℝ → Fin 1 → ℝ, (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (A s *ᵥ x s) (Icc 0 1) s) →
        x 0 ⬝ᵥ R *ᵥ x 0 < 1 → x 1 ⬝ᵥ Γ *ᵥ x 1 < 1) ∧
      ∀ S : Finset ℝ, ¬ ∃ P P' : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
        ContinuousOn P (Icc 0 1) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1 \ (S : Set ℝ), (P s).IsSymm) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1 \ (S : Set ℝ), HasDerivWithinAt P (P' s) (Icc 0 1) s) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1 \ (S : Set ℝ),
          (-(lyapunovDeriv (A s) (P s) (P' s))).PosSemidef) ∧
        (P 1 - Γ).PosSemidef ∧ (R - P 0).PosDef := by
  refine ⟨fun _ ↦ 0, 1, 1, contDiffOn_const, Matrix.PosDef.one, Matrix.PosDef.one, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ ↦ 1, fun s _ ↦ ?_, fun h0 ↦ one_ne_zero (congrFun h0 0)⟩
    rw [Matrix.zero_mulVec]
    exact hasDerivWithinAt_const s (Icc 0 1) (fun _ : Fin 1 ↦ (1 : ℝ))
  · intro x hx hx0
    have hconst : x 1 = x 0 := by
      ext i
      refine is_const_on_Icc_of_hasDerivWithinAt_zero (f := fun r ↦ x r i) zero_le_one
        (fun s hs ↦ ?_) ⟨zero_le_one, le_rfl⟩
      have hs' := (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt s
        (hx s hs)
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, Matrix.zero_mulVec,
        Pi.zero_apply] using hs'
    rwa [hconst]
  · rintro S ⟨P, P', hP_cont, _, hP_deriv, hLyap, hTerm, hInit⟩
    let e : Fin 1 → ℝ := fun _ ↦ 1
    have he : e ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
    have hP10 : P 1 0 0 ≤ P 0 0 0 := by
      let clm : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ :=
        (Matrix.entryLinearMap ℝ ℝ (0 : Fin 1) (0 : Fin 1)).toContinuousLinearMap
      have hf_cont : ContinuousOn (fun r ↦ P r 0 0) (Icc 0 1) :=
        clm.continuous.comp_continuousOn hP_cont
      have hf_deriv : ∀ s ∈ Ioo (0 : ℝ) 1 \ (S : Set ℝ),
          HasDerivWithinAt (fun r ↦ P r 0 0) (P' s 0 0) (Icc 0 1) s := fun s hs ↦
        clm.hasFDerivAt.comp_hasDerivWithinAt s (hP_deriv s hs)
      refine antitone_endpoints_of_finset S zero_le_one hf_cont hf_deriv (fun s hs ↦ ?_)
      have hnn := (hLyap s hs).dotProduct_mulVec_nonneg e
      rw [lyapunovDeriv_def, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero,
        add_zero, Matrix.neg_mulVec, dotProduct_neg, star_trivial, neg_nonneg] at hnn
      simpa only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, e, one_mul, mul_one] using hnn
    have h1 : (1 : ℝ) ≤ P 1 0 0 := by
      have hle := dotProduct_le_of_sub_posSemidef hTerm e
      simpa only [e, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.one_apply_eq, one_mul,
        mul_one] using hle
    have h0 : P 0 0 0 < 1 := by
      have hlt := dotProduct_lt_of_sub_posDef hInit he
      simpa only [e, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.one_apply_eq, one_mul,
        mul_one] using hlt
    linarith

/-- **Counterexample to the literal strict `PosDef` formulation of Lemma 2**
(`\eqref{eq:lem:2-1}`–`\eqref{eq:lem:2-4}`): for the smooth
(`ContDiffOn`/`ContinuousOn`) LTV system `A = 0`, `R = 1`, `Γ = 1` on `Fin 1` (admitting a
nontrivial trajectory `x 0 ≠ 0`), open-ellipsoid invariance holds at `t = 1` while for every
finite breakpoint set `S : Finset ℝ` no continuous piecewise-differentiable symmetric `P`
(differentiable off `S`) satisfies `-(P' + Aᵀ P + P A) > 0`, `P(1) ≥ Γ`, and `P(0) < R`. -/
theorem exists_lem2_literal_counterexample :
    ∃ (A : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (R Γ : Matrix (Fin 1) (Fin 1) ℝ),
      ContDiffOn ℝ ⊤ A (Icc 0 1) ∧ R.PosDef ∧ Γ.PosDef ∧
      (∃ x : ℝ → Fin 1 → ℝ,
        (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (A s *ᵥ x s) (Icc 0 1) s) ∧ x 0 ≠ 0) ∧
      (∀ x : ℝ → Fin 1 → ℝ, (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (A s *ᵥ x s) (Icc 0 1) s) →
        x 0 ⬝ᵥ R *ᵥ x 0 < 1 → x 1 ⬝ᵥ Γ *ᵥ x 1 < 1) ∧
      ∀ S : Finset ℝ, ¬ ∃ P P' : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
        ContinuousOn P (Icc 0 1) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1 \ (S : Set ℝ), (P s).IsSymm) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1 \ (S : Set ℝ), HasDerivWithinAt P (P' s) (Icc 0 1) s) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1 \ (S : Set ℝ),
          (-(lyapunovDeriv (A s) (P s) (P' s))).PosDef) ∧
        (P 1 - Γ).PosSemidef ∧ (R - P 0).PosDef := by
  obtain ⟨A, R, Γ, hA, hR, hΓ, hx, hinv, hno⟩ := exists_lem2_strict_boundary_counterexample
  exact ⟨A, R, Γ, hA, hR, hΓ, hx, hinv, fun S ⟨P, P', hPc, hPs, hPd, hLyap, hTerm, hInit⟩ ↦
    hno S ⟨P, P', hPc, hPs, hPd, fun s hs ↦ (hLyap s hs).posSemidef, hTerm, hInit⟩⟩

private lemma hasDerivWithinAt_fundamental_mulVec {A Φ : ℝ → Matrix ι ι ℝ} {S : Set ℝ} {s : ℝ}
    (v : ι → ℝ) (hΦ : HasDerivWithinAt Φ (A s * Φ s) S s) :
    HasDerivWithinAt (fun r ↦ Φ r *ᵥ v) (A s *ᵥ (Φ s *ᵥ v)) S s := by
  let mvCLM : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) :=
    { toFun := fun M ↦ M *ᵥ v, map_add' := fun M N ↦ Matrix.add_mulVec M N v,
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M v,
      cont := continuous_id.matrix_mulVec continuous_const }
  exact (mvCLM.hasFDerivAt.comp_hasDerivWithinAt s hΦ).congr_deriv
    (Matrix.mulVec_mulVec v (A s) (Φ s)).symm

private lemma quadForm_smul_self (M : Matrix ι ι ℝ) (c : ℝ) (v : ι → ℝ) :
    (c • v) ⬝ᵥ M *ᵥ (c • v) = c ^ 2 * (v ⬝ᵥ M *ᵥ v) := by
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring

/-- **Lemma 2 (open-ellipsoid `C^1` repair)**: bidirectional equivalence between
open-ellipsoid invariance `x(0)ᵀ R x(0) < 1 → x(t)ᵀ Γ x(t) < 1` and the non-strict `C^1`
differential Lyapunov inequalities on `[0, t]`. -/
theorem quadForm_lt_one_iff_exists_lyapunov_posSemidef
    {A : ℝ → Matrix ι ι ℝ} {R Γ : Matrix ι ι ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hA : ContinuousOn A (Icc 0 t)) (hR : R.PosDef) (hΓ : Γ.IsSymm) :
    (∀ x : ℝ → ι → ℝ, (∀ s ∈ Icc 0 t, HasDerivWithinAt x (A s *ᵥ x s) (Icc 0 t) s) →
      x 0 ⬝ᵥ R *ᵥ x 0 < 1 → x t ⬝ᵥ Γ *ᵥ x t < 1) ↔
    ∃ P P' : ℝ → Matrix ι ι ℝ, ContinuousOn P (Icc 0 t) ∧ ContinuousOn P' (Icc 0 t) ∧
      (∀ s ∈ Icc 0 t, (P s).IsSymm) ∧
      (∀ s ∈ Icc 0 t, HasDerivWithinAt P (P' s) (Icc 0 t) s) ∧
      (∀ s ∈ Ioo 0 t, (-(lyapunovDeriv (A s) (P s) (P' s))).PosSemidef) ∧
      (P t - Γ).PosSemidef ∧ (R - P 0).PosSemidef := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨P, P', hPc, _, _, hPd, hLyap, hTerm, hInit⟩ x hx hx0 ↦
    quadForm_lt_one_of_lyapunov_ineq ht hPc
      (fun s hs ↦ hPd s ⟨hs.1.le, hs.2.le⟩) hLyap hTerm hInit hx hx0⟩
  obtain ⟨Φ, Ψ, hΦ0, hΨ0, hinv, hΦ_deriv, hΨ_deriv⟩ := fundamental_and_inverse_on_Icc ht hA
  let Q : Matrix ι ι ℝ := (Φ t)ᵀ * Γ * Φ t
  have hQ_symm : Q.IsSymm := isSymm_transpose_mul_mul hΓ
  have hRQ : (R - Q).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_of_isSymm_real ((isSymm_of_posDef_real hR).sub hQ_symm), fun v ↦ ?_⟩
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
    by_cases hv : v = 0
    · simp [hv]
    · have hRv_pos : 0 < v ⬝ᵥ R *ᵥ v := by
        simpa only [star_trivial] using hR.dotProduct_mulVec_pos hv
      by_contra! hlt
      let M : ℝ := (v ⬝ᵥ R *ᵥ v + v ⬝ᵥ Q *ᵥ v) / 2
      have hM_pos : 0 < M := by dsimp [M]; linarith
      let c : ℝ := (Real.sqrt M)⁻¹
      have hc2 : c ^ 2 = M⁻¹ := by dsimp [c]; rw [inv_pow, Real.sq_sqrt hM_pos.le]
      let w : ι → ℝ := c • v
      have hwR : w ⬝ᵥ R *ᵥ w < 1 := by
        rw [quadForm_smul_self, hc2, inv_mul_lt_iff₀ hM_pos, mul_one]; dsimp [M]; linarith
      have hwQ : 1 < w ⬝ᵥ Q *ᵥ w := by
        rw [quadForm_smul_self, hc2, lt_inv_mul_iff₀ hM_pos, mul_one]; dsimp [M]; linarith
      let x : ℝ → ι → ℝ := fun s ↦ Φ s *ᵥ w
      have hx0 : x 0 = w := by dsimp [x]; rw [hΦ0, Matrix.one_mulVec]
      have hxt : x t ⬝ᵥ Γ *ᵥ x t < 1 :=
        h x (fun s hs ↦ hasDerivWithinAt_fundamental_mulVec w (hΦ_deriv s hs)) (hx0.symm ▸ hwR)
      linarith [dotProduct_mulVec_transpose_mul_mul (Φ t) Γ w]
  let P : ℝ → Matrix ι ι ℝ := fun s ↦ (Ψ s)ᵀ * Q * Ψ s
  let P' : ℝ → Matrix ι ι ℝ := fun s ↦ -((A s)ᵀ * P s + P s * A s)
  have hP_deriv : ∀ s ∈ Icc 0 t, HasDerivWithinAt P (P' s) (Icc 0 t) s :=
    fun s hs ↦ hasDerivWithinAt_transpose_mul_const_mul (hΨ_deriv s hs)
  have hP_cont : ContinuousOn P (Icc 0 t) := fun s hs ↦ (hP_deriv s hs).continuousWithinAt
  have hA_tr : ContinuousOn (fun s ↦ (A s)ᵀ) (Icc 0 t) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (continuous_apply i).comp_continuousOn ((continuous_apply j).comp_continuousOn hA)
  have hP'_cont : ContinuousOn P' (Icc 0 t) :=
    ((hA_tr.mul hP_cont).add (hP_cont.mul hA)).neg
  refine ⟨P, P', hP_cont, hP'_cont,
    fun s _ ↦ isSymm_transpose_mul_mul hQ_symm, hP_deriv, ?_, ?_, ?_⟩
  · intro s _
    have h0 : lyapunovDeriv (A s) (P s) (P' s) = 0 := by dsimp [P']; rw [lyapunovDeriv_def]; abel
    rw [h0, neg_zero]; exact Matrix.PosSemidef.zero
  · have hPt : P t = Γ := by
      dsimp [P, Q]
      have h1 : (Ψ t)ᵀ * ((Φ t)ᵀ * Γ * Φ t) * Ψ t = (Φ t * Ψ t)ᵀ * Γ * (Φ t * Ψ t) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [h1, (hinv t ⟨ht, le_rfl⟩).1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rw [hPt, sub_self]; exact Matrix.PosSemidef.zero
  · have hP0 : P 0 = Q := by
      dsimp [P]; rw [hΨ0, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rwa [hP0]

/-- **Lemma 2 (closed-to-open `C^1` contraction equivalence)**
(`\eqref{eq:lem:2-2}`–`\eqref{eq:lem:2-4}`): bidirectional equivalence between closed-to-open
ellipsoid contraction (`x(0) ≠ 0 → x(0)ᵀ R x(0) ≤ 1 → x(t)ᵀ Γ x(t) < 1`) and the strict `C^1`
differential Lyapunov inequalities on `[0, t]`. -/
theorem quadForm_lt_one_of_le_one_iff_exists_lyapunov_posDef
    {A : ℝ → Matrix ι ι ℝ} {R Γ : Matrix ι ι ℝ} {t : ℝ} (ht : 0 < t)
    (hA : ContinuousOn A (Icc 0 t)) (hR : R.PosDef) (hΓ : Γ.IsSymm) :
    (∀ x : ℝ → ι → ℝ, (∀ s ∈ Icc 0 t, HasDerivWithinAt x (A s *ᵥ x s) (Icc 0 t) s) →
      x 0 ≠ 0 → x 0 ⬝ᵥ R *ᵥ x 0 ≤ 1 → x t ⬝ᵥ Γ *ᵥ x t < 1) ↔
    ∃ P P' : ℝ → Matrix ι ι ℝ, ContinuousOn P (Icc 0 t) ∧ ContinuousOn P' (Icc 0 t) ∧
      (∀ s ∈ Icc 0 t, (P s).IsSymm) ∧
      (∀ s ∈ Icc 0 t, HasDerivWithinAt P (P' s) (Icc 0 t) s) ∧
      (∀ s ∈ Ioo 0 t, (-(lyapunovDeriv (A s) (P s) (P' s))).PosDef) ∧
      (P t - Γ).PosSemidef ∧ (R - P 0).PosDef := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨P, P', hPc, _, _, hPd, hLyap, hTerm, hInit⟩ x hx hne hx0 ↦
    quadForm_lt_one_of_lyapunov_posDef_of_le_one ht.le hPc
      (fun s hs ↦ hPd s ⟨hs.1.le, hs.2.le⟩)
      (fun s hs ↦ (hLyap s hs).posSemidef) hTerm hInit hx hne hx0⟩
  obtain ⟨Φ, Ψ, hΦ0, hΨ0, hinv, hΦ_deriv, hΨ_deriv⟩ := fundamental_and_inverse_on_Icc ht.le hA
  let Q : Matrix ι ι ℝ := (Φ t)ᵀ * Γ * Φ t
  have hQ_symm : Q.IsSymm := isSymm_transpose_mul_mul hΓ
  let Δ : Matrix ι ι ℝ := R - Q
  have hΔ_symm : Δ.IsSymm := (isSymm_of_posDef_real hR).sub hQ_symm
  have hΔ_posDef : Δ.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_of_isSymm_real hΔ_symm, fun v hv ↦ ?_⟩
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_pos]
    have hRv_pos : 0 < v ⬝ᵥ R *ᵥ v := by simpa only [star_trivial] using hR.dotProduct_mulVec_pos hv
    let c : ℝ := (Real.sqrt (v ⬝ᵥ R *ᵥ v))⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hRv_pos)
    have hc2 : c ^ 2 = (v ⬝ᵥ R *ᵥ v)⁻¹ := by dsimp [c]; rw [inv_pow, Real.sq_sqrt hRv_pos.le]
    let w : ι → ℝ := c • v
    have hw_ne : w ≠ 0 := smul_ne_zero hc_pos.ne' hv
    have hwR_eq : w ⬝ᵥ R *ᵥ w = c ^ 2 * (v ⬝ᵥ R *ᵥ v) := quadForm_smul_self R c v
    have hwR : w ⬝ᵥ R *ᵥ w = 1 := by rw [hwR_eq, hc2, inv_mul_cancel₀ hRv_pos.ne']
    let x : ℝ → ι → ℝ := fun s ↦ Φ s *ᵥ w
    have hx0 : x 0 = w := by dsimp [x]; rw [hΦ0, Matrix.one_mulVec]
    have hxt : x t ⬝ᵥ Γ *ᵥ x t < 1 :=
      h x (fun s hs ↦ hasDerivWithinAt_fundamental_mulVec w (hΦ_deriv s hs))
        (hx0.symm ▸ hw_ne) (hx0.symm ▸ hwR.le)
    have hxt_eq : x t ⬝ᵥ Γ *ᵥ x t = c ^ 2 * (v ⬝ᵥ Q *ᵥ v) := by
      rw [dotProduct_mulVec_transpose_mul_mul (Φ t) Γ w]; exact quadForm_smul_self Q c v
    rw [hxt_eq, ← hwR, hwR_eq] at hxt; exact lt_of_mul_lt_mul_left hxt (sq_nonneg c)
  let P₁ : ℝ → Matrix ι ι ℝ := fun s ↦ (Ψ s)ᵀ * Q * Ψ s
  let P₁' : ℝ → Matrix ι ι ℝ := fun s ↦ -((A s)ᵀ * P₁ s + P₁ s * A s)
  let P₂ : ℝ → Matrix ι ι ℝ := fun s ↦ (Ψ s)ᵀ * Δ * Ψ s
  let P₂' : ℝ → Matrix ι ι ℝ := fun s ↦ -((A s)ᵀ * P₂ s + P₂ s * A s)
  let α : ℝ → ℝ := fun s ↦ (t - s) / (2 * t)
  let P : ℝ → Matrix ι ι ℝ := fun s ↦ P₁ s + α s • P₂ s
  let P' : ℝ → Matrix ι ι ℝ := fun s ↦ P₁' s + (α s • P₂' s + (-(1 / (2 * t))) • P₂ s)
  have hd1 : ∀ s ∈ Icc 0 t, HasDerivWithinAt P₁ (P₁' s) (Icc 0 t) s :=
    fun s hs ↦ hasDerivWithinAt_transpose_mul_const_mul (hΨ_deriv s hs)
  have hd2 : ∀ s ∈ Icc 0 t, HasDerivWithinAt P₂ (P₂' s) (Icc 0 t) s :=
    fun s hs ↦ hasDerivWithinAt_transpose_mul_const_mul (hΨ_deriv s hs)
  have hP_deriv : ∀ s ∈ Icc 0 t, HasDerivWithinAt P (P' s) (Icc 0 t) s := fun s hs ↦ by
    have hα : HasDerivWithinAt α (-(1 / (2 * t))) (Icc 0 t) s := by
      have hd : HasDerivAt α (-(1 / (2 * t))) s := by
        dsimp [α]; simpa [neg_div] using ((hasDerivAt_id s).const_sub t).div_const (2 * t)
      exact hd.hasDerivWithinAt
    exact (hd1 s hs).add (hα.smul (hd2 s hs))
  have hP1_cont : ContinuousOn P₁ (Icc 0 t) := fun s hs ↦ (hd1 s hs).continuousWithinAt
  have hP2_cont : ContinuousOn P₂ (Icc 0 t) := fun s hs ↦ (hd2 s hs).continuousWithinAt
  have hA_tr : ContinuousOn (fun s ↦ (A s)ᵀ) (Icc 0 t) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (continuous_apply i).comp_continuousOn ((continuous_apply j).comp_continuousOn hA)
  have hP1'_cont : ContinuousOn P₁' (Icc 0 t) :=
    ((hA_tr.mul hP1_cont).add (hP1_cont.mul hA)).neg
  have hP2'_cont : ContinuousOn P₂' (Icc 0 t) :=
    ((hA_tr.mul hP2_cont).add (hP2_cont.mul hA)).neg
  have hα_cont : ContinuousOn α (Icc 0 t) :=
    ((continuousOn_const.sub continuousOn_id).div_const (2 * t))
  have hP'_cont : ContinuousOn P' (Icc 0 t) :=
    hP1'_cont.add ((hα_cont.smul hP2'_cont).add (hP2_cont.const_smul (-(1 / (2 * t)))))
  refine ⟨P, P', fun s hs ↦ (hP_deriv s hs).continuousWithinAt, hP'_cont,
    fun s _ ↦ (isSymm_transpose_mul_mul hQ_symm).add
      ((isSymm_transpose_mul_mul hΔ_symm).smul (α s)), hP_deriv, ?_, ?_, ?_⟩
  · intro s hs
    have hLyap_eq : -(lyapunovDeriv (A s) (P s) (P' s)) = (1 / (2 * t)) • P₂ s := by
      dsimp [P, P', P₁', P₂']
      rw [lyapunovDeriv_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      ext i j; simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hLyap_eq]
    exact (posDef_transpose_mul_mul_of_mul_eq_one (hinv s ⟨hs.1.le, hs.2.le⟩).1 hΔ_posDef).smul
      (by positivity)
  · have hPt : P t = Γ := by
      have hαt : α t = 0 := by dsimp [α]; rw [sub_self, zero_div]
      dsimp [P, P₁, Q]; rw [hαt, zero_smul, add_zero]
      have h1 : (Ψ t)ᵀ * ((Φ t)ᵀ * Γ * Φ t) * Ψ t = (Φ t * Ψ t)ᵀ * Γ * (Φ t * Ψ t) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [h1, (hinv t ⟨ht.le, le_rfl⟩).1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rw [hPt, sub_self]; exact Matrix.PosSemidef.zero
  · have hP0 : R - P 0 = (1 / (2 : ℝ)) • Δ := by
      have hα0 : α 0 = 1 / 2 := by dsimp [α]; rw [sub_zero]; field_simp [ht.ne']
      dsimp [P, P₁, P₂, Δ]
      rw [hα0, hΨ0, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hP0]; exact hΔ_posDef.smul (by norm_num)

/-- **Lemma 2 (time-varying `Γ`, open-ellipsoid `C^1` repair)**
(`\eqref{eq:lem:2-1}`–`\eqref{eq:lem:2-4}`): bidirectional equivalence between open-ellipsoid
invariance `x(0)ᵀ R x(0) < 1 → x(t)ᵀ Γ(t) x(t) < 1` and the non-strict `C^1` differential Lyapunov
inequalities on `[0, t]`. -/
theorem quadForm_lt_one_iff_exists_lyapunov_posSemidef_fun
    {A : ℝ → Matrix ι ι ℝ} {R : Matrix ι ι ℝ} {Γ : ℝ → Matrix ι ι ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hA : ContinuousOn A (Icc 0 t)) (hR : R.PosDef) (hΓ : (Γ t).IsSymm) :
    (∀ x : ℝ → ι → ℝ, (∀ s ∈ Icc 0 t, HasDerivWithinAt x (A s *ᵥ x s) (Icc 0 t) s) →
      x 0 ⬝ᵥ R *ᵥ x 0 < 1 → x t ⬝ᵥ Γ t *ᵥ x t < 1) ↔
    ∃ P P' : ℝ → Matrix ι ι ℝ, ContinuousOn P (Icc 0 t) ∧ ContinuousOn P' (Icc 0 t) ∧
      (∀ s ∈ Icc 0 t, (P s).IsSymm) ∧
      (∀ s ∈ Icc 0 t, HasDerivWithinAt P (P' s) (Icc 0 t) s) ∧
      (∀ s ∈ Ioo 0 t, (-(lyapunovDeriv (A s) (P s) (P' s))).PosSemidef) ∧
      (P t - Γ t).PosSemidef ∧ (R - P 0).PosSemidef :=
  quadForm_lt_one_iff_exists_lyapunov_posSemidef ht hA hR hΓ

/-- **Lemma 2 (time-varying `Γ`, closed-to-open `C^1` contraction equivalence)**
(`\eqref{eq:lem:2-1}`–`\eqref{eq:lem:2-4}`): bidirectional equivalence between closed-to-open
ellipsoid contraction (`x(0) ≠ 0 → x(0)ᵀ R x(0) ≤ 1 → x(t)ᵀ Γ(t) x(t) < 1`) and the strict `C^1`
differential Lyapunov inequalities on `[0, t]`. -/
theorem quadForm_lt_one_of_le_one_iff_exists_lyapunov_posDef_fun
    {A : ℝ → Matrix ι ι ℝ} {R : Matrix ι ι ℝ} {Γ : ℝ → Matrix ι ι ℝ} {t : ℝ} (ht : 0 < t)
    (hA : ContinuousOn A (Icc 0 t)) (hR : R.PosDef) (hΓ : (Γ t).IsSymm) :
    (∀ x : ℝ → ι → ℝ, (∀ s ∈ Icc 0 t, HasDerivWithinAt x (A s *ᵥ x s) (Icc 0 t) s) →
      x 0 ≠ 0 → x 0 ⬝ᵥ R *ᵥ x 0 ≤ 1 → x t ⬝ᵥ Γ t *ᵥ x t < 1) ↔
    ∃ P P' : ℝ → Matrix ι ι ℝ, ContinuousOn P (Icc 0 t) ∧ ContinuousOn P' (Icc 0 t) ∧
      (∀ s ∈ Icc 0 t, (P s).IsSymm) ∧
      (∀ s ∈ Icc 0 t, HasDerivWithinAt P (P' s) (Icc 0 t) s) ∧
      (∀ s ∈ Ioo 0 t, (-(lyapunovDeriv (A s) (P s) (P' s))).PosDef) ∧
      (P t - Γ t).PosSemidef ∧ (R - P 0).PosDef :=
  quadForm_lt_one_of_le_one_iff_exists_lyapunov_posDef ht hA hR hΓ

end Lemma2

/-! ### Lemmas 3 and 4: Weyl–Fulton Eigenvalue Inequalities -/

section Lemma3And4

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- **Lemma 3 (inequality index form)** (`\eqref{eq:lem:3-1}`): Weyl–Fulton
additive lower eigenvalue inequality `a_i + b_j ≤ c_k` for Hermitian matrices `A + B = C`. -/
theorem eigenvalues₀_add_eigenvalues₀_le_of_add_eq {A B C : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) (hABC : A + B = C)
    {i j k : Fin (Fintype.card ι)} (hk : (k : ℕ) + Fintype.card ι ≤ (i : ℕ) + (j : ℕ) + 1) :
    hA.eigenvalues₀ i + hB.eigenvalues₀ j ≤ hC.eigenvalues₀ k := by
  subst hABC; exact hA.le_eigenvalues₀_add hB hk

/-- **Lemma 3 (equality index form)** (`\eqref{eq:lem:3-1}`): if `A + B = C` for
Hermitian matrices and `k + n = i + j + 1` (0-indexed equivalent of `i + j = n + k`), then
`a_i + b_j ≤ c_k`. -/
theorem eigenvalues₀_add_eigenvalues₀_le_of_add_eq_of_index_eq {A B C : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) (hABC : A + B = C)
    {i j k : Fin (Fintype.card ι)} (hk : (k : ℕ) + Fintype.card ι = (i : ℕ) + (j : ℕ) + 1) :
    hA.eigenvalues₀ i + hB.eigenvalues₀ j ≤ hC.eigenvalues₀ k :=
  eigenvalues₀_add_eigenvalues₀_le_of_add_eq hA hB hC hABC hk.le

variable [Nonempty ι]

/-- For symmetric real square matrices `A, B`,
`minEigenvalueRe A + B.spectralAbscissa ≤ (A + B).spectralAbscissa`. -/
theorem minEigenvalueRe_add_spectralAbscissa_le_spectralAbscissa_add {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    minEigenvalueRe A + B.spectralAbscissa ≤ (A + B).spectralAbscissa := by
  have hAH := isHermitian_of_isSymm_real hA
  have hBH := isHermitian_of_isSymm_real hB
  have hABH : (A + B).IsHermitian := hAH.add hBH
  rw [minEigenvalueRe_eq_minEigenvalue_of_isHermitian hAH,
    spectralAbscissa_eq_maxEigenvalue_of_isHermitian hBH,
    spectralAbscissa_eq_maxEigenvalue_of_isHermitian hABH,
    hAH.minEigenvalue_eq_eigenvalues₀_last, hBH.maxEigenvalue_def, hABH.maxEigenvalue_def]
  exact eigenvalues₀_add_eigenvalues₀_le_of_add_eq_of_index_eq hAH hBH hABH rfl
    (by dsimp; have := Fintype.card_pos (α := ι); omega)

/-- **Lemma 4 (non-strict form)**: if `A` and `B` are real symmetric and
`-(A + B)` is positive semidefinite, then `minEigenvalueRe A + B.spectralAbscissa ≤ 0`. -/
theorem minEigenvalueRe_add_spectralAbscissa_nonpos_of_neg_add_posSemidef {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hAB : (-(A + B)).PosSemidef) :
    minEigenvalueRe A + B.spectralAbscissa ≤ 0 := by
  have hABH : (A + B).IsHermitian :=
    (isHermitian_of_isSymm_real hA).add (isHermitian_of_isSymm_real hB)
  have h0 : 0 ≤ hABH.neg.minEigenvalue := hABH.neg.posSemidef_iff_minEigenvalue_nonneg.mp hAB
  rw [hABH.minEigenvalue_neg, ← spectralAbscissa_eq_maxEigenvalue_of_isHermitian hABH] at h0
  linarith [minEigenvalueRe_add_spectralAbscissa_le_spectralAbscissa_add hA hB]

/-- **Lemma 4 (strict form)**: if `A` and `B` are real symmetric and `-(A + B)`
is positive definite, then `minEigenvalueRe A + B.spectralAbscissa < 0`. -/
theorem minEigenvalueRe_add_spectralAbscissa_neg_of_neg_add_posDef {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hAB : (-(A + B)).PosDef) :
    minEigenvalueRe A + B.spectralAbscissa < 0 := by
  have hABH : (A + B).IsHermitian :=
    (isHermitian_of_isSymm_real hA).add (isHermitian_of_isSymm_real hB)
  have h0 : 0 < hABH.neg.minEigenvalue := hABH.neg.posDef_iff_minEigenvalue_pos.mp hAB
  rw [hABH.minEigenvalue_neg, ← spectralAbscissa_eq_maxEigenvalue_of_isHermitian hABH] at h0
  linarith [minEigenvalueRe_add_spectralAbscissa_le_spectralAbscissa_add hA hB]

/-- Loewner monotonicity of `minEigenvalueRe` for symmetric real matrices. -/
theorem minEigenvalueRe_le_minEigenvalueRe_of_sub_posSemidef {P Γ : Matrix ι ι ℝ}
    (hP : P.IsSymm) (hΓ : Γ.IsSymm) (hPΓ : (P - Γ).PosSemidef) :
    minEigenvalueRe Γ ≤ minEigenvalueRe P := by
  have hneg_add : (-(Γ + -P)).PosSemidef := by
    have heq : -(Γ + -P) = P - Γ := by abel
    rwa [heq]
  have hle := minEigenvalueRe_add_spectralAbscissa_nonpos_of_neg_add_posSemidef hΓ hP.neg hneg_add
  rw [spectralAbscissa_neg_eq_neg_minEigenvalueRe] at hle
  linarith

end Lemma3And4

/-! ### Theorem 2: Differential Lyapunov Characterization of Prescribed-Time Attractivity -/

section Theorem2

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] [Nonempty ι] in
private lemma norm_toLp_two_sq_eq_dotProduct (v : ι → ℝ) : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, Real.norm_eq_abs, sq]

omit [DecidableEq ι] [Nonempty ι] in
private lemma quadForm_antitoneOn_Ico {A : ℝ → ℝ → Matrix ι ι ℝ} {P P' : ℝ → Matrix ι ι ℝ}
    {x : ℝ → ι → ℝ} {t₀ τ : ℝ}
    (hP_deriv : ∀ t ∈ Ico t₀ τ, HasDerivWithinAt P (P' t) (Ico t₀ τ) t)
    (hLyap : ∀ t ∈ Ico t₀ τ, (-(lyapunovDeriv (A t τ) (P t) (P' t))).PosSemidef)
    (hx : ∀ t ∈ Ico t₀ τ, HasDerivWithinAt x (A t τ *ᵥ x t) (Ico t₀ τ) t) :
    AntitoneOn (fun t ↦ x t ⬝ᵥ P t *ᵥ x t) (Ico t₀ τ) := by
  have hV_deriv : ∀ t ∈ Ico t₀ τ, HasDerivWithinAt (fun r ↦ x r ⬝ᵥ P r *ᵥ x r)
        (x t ⬝ᵥ lyapunovDeriv (A t τ) (P t) (P' t) *ᵥ x t) (Ico t₀ τ) t :=
    fun t ht ↦ hasDerivWithinAt_quadForm_lyapunovDeriv (A := fun r ↦ A r τ)
      (hx t ht) (hP_deriv t ht)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico t₀ τ)
    (fun t ht ↦ (hV_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hV_deriv t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
  have hnn := (hLyap t (interior_subset ht)).dotProduct_mulVec_nonneg (x t)
  rw [Matrix.neg_mulVec, dotProduct_neg, star_trivial] at hnn; linarith

private lemma norm_toLp_two_le_sqrt_div_minEigenvalueRe {P : Matrix ι ι ℝ} {v : ι → ℝ} {C : ℝ}
    (hP : P.IsSymm) (hlam : 0 < minEigenvalueRe P) (hquad : v ⬝ᵥ P *ᵥ v ≤ C) :
    ‖WithLp.toLp 2 v‖ ≤ Real.sqrt (C / minEigenvalueRe P) := by
  have hPH := isHermitian_of_isSymm_real hP
  have hray : minEigenvalueRe P * ‖WithLp.toLp 2 v‖ ^ 2 ≤ C := by
    rw [minEigenvalueRe_eq_minEigenvalue_of_isHermitian hPH, norm_toLp_two_sq_eq_dotProduct]
    exact (hPH.minEigenvalue_mul_dotProduct_le v).trans hquad
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 v))]
  exact Real.sqrt_le_sqrt ((le_div_iff₀' hlam).mpr hray)

private lemma inv_norm_toLpCLM_sq_le_minEigenvalueRe {Φ Ψ : Matrix ι ι ℝ} {c : ℝ}
    (hΦΨ : Φ * Ψ = 1) (hc : 1 ≤ c) : 0 < ‖Matrix.toLpCLM 2 Φ‖ ^ 2 ∧
      (‖Matrix.toLpCLM 2 Φ‖ ^ 2)⁻¹ ≤ minEigenvalueRe (c • (Ψᵀ * (1 : Matrix ι ι ℝ) * Ψ)) := by
  let G : Matrix ι ι ℝ := Ψᵀ * (1 : Matrix ι ι ℝ) * Ψ
  let P : Matrix ι ι ℝ := c • G
  have hPt_herm : P.IsHermitian :=
    isHermitian_of_isSymm_real ((isSymm_transpose_mul_mul Matrix.isSymm_one).smul c)
  obtain ⟨i, hi⟩ := hPt_herm.isLeast_range_eigenvalues_minEigenvalue.1
  let u : EuclideanSpace ℝ ι := hPt_herm.eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 := hPt_herm.eigenvectorBasis.norm_eq_one i
  have hu_eig : P *ᵥ u.ofLp = hPt_herm.minEigenvalue • u.ofLp := by
    rw [← hi]; exact hPt_herm.mulVec_eigenvectorBasis i
  have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    rw [← norm_toLp_two_sq_eq_dotProduct, WithLp.toLp_ofLp, hu_norm, one_pow]
  have hu_P : u.ofLp ⬝ᵥ P *ᵥ u.ofLp = hPt_herm.minEigenvalue := by
    rw [hu_eig, dotProduct_smul, smul_eq_mul, hu_dot, mul_one]
  have hu_G : u.ofLp ⬝ᵥ G *ᵥ u.ofLp = ‖Matrix.toLpCLM 2 Ψ u‖ ^ 2 := by
    dsimp [G]
    rw [← dotProduct_mulVec_transpose_mul_mul, Matrix.one_mulVec, ← norm_toLp_two_sq_eq_dotProduct,
      Matrix.toLpCLM_apply]
  have hG_le_P : ‖Matrix.toLpCLM 2 Ψ u‖ ^ 2 ≤ hPt_herm.minEigenvalue := by
    rw [← hu_P, ← hu_G]; dsimp [P]; rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hnn : 0 ≤ u.ofLp ⬝ᵥ G *ᵥ u.ofLp := by rw [hu_G]; exact sq_nonneg _
    nlinarith
  have hΦΨ_u : Matrix.toLpCLM 2 Φ (Matrix.toLpCLM 2 Ψ u) = u := by
    rw [Matrix.toLpCLM_apply, Matrix.toLpCLM_apply]
    ext k; change (Φ *ᵥ (Ψ *ᵥ u.ofLp)) k = u.ofLp k
    rw [Matrix.mulVec_mulVec, hΦΨ, Matrix.one_mulVec]
  have h1_le : 1 ≤ ‖Matrix.toLpCLM 2 Φ‖ * ‖Matrix.toLpCLM 2 Ψ u‖ := by
    calc (1 : ℝ) = ‖u‖ := hu_norm.symm
      _ = ‖Matrix.toLpCLM 2 Φ (Matrix.toLpCLM 2 Ψ u)‖ := by rw [hΦΨ_u]
      _ ≤ ‖Matrix.toLpCLM 2 Φ‖ * ‖Matrix.toLpCLM 2 Ψ u‖ := (Matrix.toLpCLM 2 Φ).le_opNorm _
  have h1_le_sq : 1 ≤ ‖Matrix.toLpCLM 2 Φ‖ ^ 2 * ‖Matrix.toLpCLM 2 Ψ u‖ ^ 2 := by
    have hsq := mul_self_le_mul_self zero_le_one h1_le; nlinarith
  have hΦ_pos : 0 < ‖Matrix.toLpCLM 2 Φ‖ ^ 2 := by nlinarith [sq_nonneg ‖Matrix.toLpCLM 2 Ψ u‖]
  refine ⟨hΦ_pos, ?_⟩
  rw [minEigenvalueRe_eq_minEigenvalue_of_isHermitian hPt_herm, inv_le_iff_one_le_mul₀' hΦ_pos]
  exact h1_le_sq.trans (mul_le_mul_of_nonneg_left hG_le_P hΦ_pos.le)

/-- **Theorem 2 (sufficiency, `PosSemidef` form)**. -/
theorem isPTAAt_of_exists_lyapunov_posSemidef {A : ℝ → ℝ → Matrix ι ι ℝ} {τ ε : ℝ}
    (hτ : 0 < τ) (hε : 0 < ε) {P P' : ℝ → Matrix ι ι ℝ}
    (hP_symm : ∀ t ∈ Ico (τ - ε) τ, (P t).IsSymm)
    (hP_deriv : ∀ t ∈ Ico (τ - ε) τ, HasDerivWithinAt P (P' t) (Ico (τ - ε) τ) t)
    (hLyap : ∀ t ∈ Ico (τ - ε) τ, (-(lyapunovDeriv (A t τ) (P t) (P' t))).PosSemidef)
    (hlim : Tendsto (fun t ↦ minEigenvalueRe (P t)) (𝓝[<] τ) atTop) : IsPTAAt A τ := by
  rw [isPTAAt_iff]; refine ⟨hτ, fun x hx ↦ ?_⟩
  let ε' : ℝ := min (ε / 2) (τ / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos hτ)
  have hε'_lt : ε' < τ := (min_le_right _ _).trans_lt (half_lt_self hτ)
  have hε'_le : ε' ≤ ε := (min_le_left _ _).trans (half_le_self hε.le)
  have hsub_ε : Ico (τ - ε') τ ⊆ Ico (τ - ε) τ := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have ht₀_pos : 0 < τ - ε' := sub_pos.mpr hε'_lt
  have ht₀_lt : τ - ε' < τ := sub_lt_self τ hε'_pos
  have hsub : Ico (τ - ε') τ ⊆ Ico 0 τ := fun t ht ↦ ⟨ht₀_pos.le.trans ht.1, ht.2⟩
  have hV_anti := quadForm_antitoneOn_Ico
    (fun t ht ↦ (hP_deriv t (hsub_ε ht)).mono hsub_ε)
    (fun t ht ↦ hLyap t (hsub_ε ht))
    (fun t ht ↦ (isLTVSolutionOn_iff.mp hx t (hsub ht)).mono hsub)
  let C : ℝ := |x (τ - ε') ⬝ᵥ P (τ - ε') *ᵥ x (τ - ε')|
  have hdiv : Tendsto (fun t ↦ C / minEigenvalueRe (P t)) (𝓝[<] τ) (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hlim)
  have hsqrt : Tendsto (fun t ↦ Real.sqrt (C / minEigenvalueRe (P t))) (𝓝[<] τ) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hdiv
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsqrt
  filter_upwards [Ico_mem_nhdsLT ht₀_lt, hlim.eventually_gt_atTop 0] with t ht hlam_pos
  exact norm_toLp_two_le_sqrt_div_minEigenvalueRe (hP_symm t (hsub_ε ht)) hlam_pos
    ((hV_anti ⟨le_rfl, ht₀_lt⟩ ht ht.1).trans (le_abs_self _))

/-- **Theorem 2 (sufficiency, strict `PosDef` form)**. -/
theorem isPTAAt_of_exists_lyapunov {A : ℝ → ℝ → Matrix ι ι ℝ} {τ ε : ℝ}
    (hτ : 0 < τ) (hε : 0 < ε) {P P' : ℝ → Matrix ι ι ℝ}
    (hP_symm : ∀ t ∈ Ico (τ - ε) τ, (P t).IsSymm)
    (hP_deriv : ∀ t ∈ Ico (τ - ε) τ, HasDerivWithinAt P (P' t) (Ico (τ - ε) τ) t)
    (hLyap : ∀ t ∈ Ico (τ - ε) τ, (-(lyapunovDeriv (A t τ) (P t) (P' t))).PosDef)
    (hlim : Tendsto (fun t ↦ minEigenvalueRe (P t)) (𝓝[<] τ) atTop) : IsPTAAt A τ :=
  isPTAAt_of_exists_lyapunov_posSemidef hτ hε hP_symm hP_deriv
    (fun t ht ↦ (hLyap t ht).posSemidef) hlim

/-- **Theorem 2 (necessity, `C^1` construction)**: if `A(·, τ)` is continuous on `[0, τ)` and
prescribed-time attractive at `τ`, then `P(t) = (τ + 1 - t) • (Ψ(t)ᵀ * Ψ(t))` is a continuously
differentiable (`ContinuousOn P'`) positive-definite symmetric solution of `\eqref{eq:th:2-1}` and
`\eqref{eq:th:2-2}` on `[0, τ)`. -/
theorem exists_lyapunov_of_isPTAAt {A : ℝ → ℝ → Matrix ι ι ℝ} {τ : ℝ}
    (hA : ContinuousOn (fun t ↦ A t τ) (Ico 0 τ)) (hPTA : IsPTAAt A τ) :
    ∃ P P' : ℝ → Matrix ι ι ℝ,
      ContinuousOn P' (Ico 0 τ) ∧
      (∀ t ∈ Ico 0 τ, (P t).IsSymm) ∧ (∀ t ∈ Ico 0 τ, (P t).PosDef) ∧
      (∀ t ∈ Ico 0 τ, HasDerivWithinAt P (P' t) (Ico 0 τ) t) ∧
      (∀ t ∈ Ico 0 τ, (-(lyapunovDeriv (A t τ) (P t) (P' t))).PosDef) ∧
      Tendsto (fun t ↦ minEigenvalueRe (P t)) (𝓝[<] τ) atTop := by
  obtain ⟨hτ, hPTA'⟩ := isPTAAt_iff.mp hPTA
  obtain ⟨Φ, Ψ, _, _, hinv, hΦ_cols, _, hΨ_deriv⟩ := fundamental_and_inverse_on_Ico hA
  have hΦ_tendsto : Tendsto Φ (𝓝[<] τ) (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    refine squeeze_zero_norm (fun t ↦ ?_) (hPTA' (fun t k ↦ Φ t k j) (hΦ_cols j))
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (fun k ↦ Φ t k j)) i
  let G : ℝ → Matrix ι ι ℝ := fun t ↦ (Ψ t)ᵀ * (1 : Matrix ι ι ℝ) * Ψ t
  let G' : ℝ → Matrix ι ι ℝ := fun t ↦ -((A t τ)ᵀ * G t + G t * A t τ)
  let P : ℝ → Matrix ι ι ℝ := fun t ↦ (τ + 1 - t) • G t
  let P' : ℝ → Matrix ι ι ℝ := fun t ↦ (τ + 1 - t) • G' t + (-1 : ℝ) • G t
  have hG_deriv : ∀ t ∈ Ico 0 τ, HasDerivWithinAt G (G' t) (Ico 0 τ) t :=
    fun t ht ↦ hasDerivWithinAt_transpose_mul_const_mul (hΨ_deriv t ht)
  have hG_cont : ContinuousOn G (Ico 0 τ) := fun t ht ↦ (hG_deriv t ht).continuousWithinAt
  have hA_tr : ContinuousOn (fun t ↦ (A t τ)ᵀ) (Ico 0 τ) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (continuous_apply i).comp_continuousOn ((continuous_apply j).comp_continuousOn hA)
  have hG'_cont : ContinuousOn G' (Ico 0 τ) :=
    ((hA_tr.mul hG_cont).add (hG_cont.mul hA)).neg
  have hP'_cont : ContinuousOn P' (Ico 0 τ) :=
    ((continuousOn_const.sub continuousOn_id).smul hG'_cont).add (hG_cont.const_smul (-1 : ℝ))
  have hG_symm : ∀ t, (G t).IsSymm := fun _ ↦ isSymm_transpose_mul_mul Matrix.isSymm_one
  have hG_posDef : ∀ t ∈ Ico 0 τ, (G t).PosDef := fun t ht ↦
    posDef_transpose_mul_mul_of_mul_eq_one (hinv t ht).1 Matrix.PosDef.one
  refine ⟨P, P', hP'_cont, fun t _ ↦ (hG_symm t).smul (τ + 1 - t),
    fun t ht ↦ (hG_posDef t ht).smul (by linarith [ht.2]),
    fun t ht ↦ (((hasDerivAt_id t).const_sub (τ + 1)).hasDerivWithinAt).smul (hG_deriv t ht),
    ?_, ?_⟩
  · intro t ht
    have hLyap_eq : -(lyapunovDeriv (A t τ) (P t) (P' t)) = G t := by
      dsimp [P, P', G']; rw [lyapunovDeriv_def, Matrix.mul_smul, Matrix.smul_mul]
      ext i j; simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hLyap_eq]; exact hG_posDef t ht
  · have hnorm_sq_tendsto :
        Tendsto (fun t ↦ ‖Matrix.toLpCLM 2 (Φ t)‖ ^ 2) (𝓝[<] τ) (𝓝 0) := by
      have h0 : ‖Matrix.toLpCLM 2 (0 : Matrix ι ι ℝ)‖ ^ 2 = 0 := by simp
      rw [← h0]
      exact (((continuous_pow 2).comp continuous_norm).comp
        (Matrix.continuous_toLpCLM 2)).tendsto 0 |>.comp hΦ_tendsto
    have hnhdsGT : Tendsto (fun t ↦ ‖Matrix.toLpCLM 2 (Φ t)‖ ^ 2) (𝓝[<] τ) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hnorm_sq_tendsto, by
        filter_upwards [Ico_mem_nhdsLT hτ] with t ht
        exact (inv_norm_toLpCLM_sq_le_minEigenvalueRe (c := 1) (hinv t ht).1 le_rfl).1⟩
    refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.comp hnhdsGT)
    filter_upwards [Ico_mem_nhdsLT hτ] with t ht
    exact (inv_norm_toLpCLM_sq_le_minEigenvalueRe (hinv t ht).1 (by linarith [ht.2])).2

/-- **Theorem 2** (`\eqref{eq:th:2-1}`–`\eqref{eq:th:2-2}`): a continuous LTV
system `x' = A(t, τ) x` on `[0, τ)` is prescribed-time attractive at `τ` if and only if there
exists `ε > 0` and a continuously differentiable symmetric matrix function `P` on `[τ - ε, τ)`
satisfying `\eqref{eq:th:2-1}` and `\eqref{eq:th:2-2}`. -/
theorem isPTAAt_iff_exists_lyapunov {A : ℝ → ℝ → Matrix ι ι ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hA : ContinuousOn (fun t ↦ A t τ) (Ico 0 τ)) :
    IsPTAAt A τ ↔ ∃ ε > 0, ∃ P P' : ℝ → Matrix ι ι ℝ,
      ContinuousOn P' (Ico (τ - ε) τ) ∧
      (∀ t ∈ Ico (τ - ε) τ, (P t).IsSymm) ∧
      (∀ t ∈ Ico (τ - ε) τ, HasDerivWithinAt P (P' t) (Ico (τ - ε) τ) t) ∧
      (∀ t ∈ Ico (τ - ε) τ, (-(lyapunovDeriv (A t τ) (P t) (P' t))).PosDef) ∧
      Tendsto (fun t ↦ minEigenvalueRe (P t)) (𝓝[<] τ) atTop := by
  refine ⟨fun hPTA ↦ ?_,
    fun ⟨ε, hε, P, P', _, hPs, hPd, hLyap, hlim⟩ ↦
      isPTAAt_of_exists_lyapunov hτ hε hPs hPd hLyap hlim⟩
  obtain ⟨P, P', hP'_cont, hPs, _, hPd, hLyap, hlim⟩ := exists_lyapunov_of_isPTAAt hA hPTA
  have hsub : Ico (τ - τ / 2) τ ⊆ Ico 0 τ := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  exact ⟨τ / 2, half_pos hτ, P, P', hP'_cont.mono hsub, fun t ht ↦ hPs t (hsub ht),
    fun t ht ↦ (hPd t (hsub ht)).mono hsub, fun t ht ↦ hLyap t (hsub ht), hlim⟩

/-- **Theorem 2 (`ε ∈ (0, τ)` form)** (`\eqref{eq:th:2-1}`–`\eqref{eq:th:2-2}`):
a continuous LTV system `x' = A(t, τ) x` on `[0, τ)` is prescribed-time attractive at `τ` if and
only if there exists `ε ∈ (0, τ)` and a continuously differentiable symmetric matrix function `P`
on `[τ - ε, τ)` satisfying `\eqref{eq:th:2-1}` and `\eqref{eq:th:2-2}`. -/
theorem isPTAAt_iff_exists_lyapunov_Ioo {A : ℝ → ℝ → Matrix ι ι ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hA : ContinuousOn (fun t ↦ A t τ) (Ico 0 τ)) :
    IsPTAAt A τ ↔ ∃ ε ∈ Ioo 0 τ, ∃ P P' : ℝ → Matrix ι ι ℝ,
      ContinuousOn P' (Ico (τ - ε) τ) ∧
      (∀ t ∈ Ico (τ - ε) τ, (P t).IsSymm) ∧
      (∀ t ∈ Ico (τ - ε) τ, HasDerivWithinAt P (P' t) (Ico (τ - ε) τ) t) ∧
      (∀ t ∈ Ico (τ - ε) τ, (-(lyapunovDeriv (A t τ) (P t) (P' t))).PosDef) ∧
      Tendsto (fun t ↦ minEigenvalueRe (P t)) (𝓝[<] τ) atTop := by
  refine ⟨fun hPTA ↦ ?_,
    fun ⟨ε, hε, P, P', _, hPs, hPd, hLyap, hlim⟩ ↦
      isPTAAt_of_exists_lyapunov hτ hε.1 hPs hPd hLyap hlim⟩
  obtain ⟨P, P', hP'_cont, hPs, _, hPd, hLyap, hlim⟩ := exists_lyapunov_of_isPTAAt hA hPTA
  have hε : τ / 2 ∈ Ioo 0 τ := ⟨half_pos hτ, half_lt_self hτ⟩
  have hsub : Ico (τ - τ / 2) τ ⊆ Ico 0 τ := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  exact ⟨τ / 2, hε, P, P', hP'_cont.mono hsub, fun t ht ↦ hPs t (hsub ht),
    fun t ht ↦ (hPd t (hsub ht)).mono hsub, fun t ht ↦ hLyap t (hsub ht), hlim⟩

end Theorem2

end Papers.arxiv_2112_12120
