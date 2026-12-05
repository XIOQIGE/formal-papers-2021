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

public import Papers.arxiv_2101_01639.ManifoldEstimation
public import Papers.arxiv_2101_01639.OrientationFIM

/-!
# Counterexamples for Compiled Statement Errata

Formal counterexamples verifying three mathematical discrepancies in the compiled text of
`arXiv:2101.01639v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
evaluated directly against the definitions formalized in `OrientationFIM` and
`ManifoldEstimation`.

## Main declarations

* `erratum_nullSpaceBasis_not_orthonormal`: Section III-A (prose before eq. (14), line 273) and
  Section III-C (eq. (20)) claim that `nullSpaceBasisMat R` ($\mathbf{M} \in \mathbb{R}^{9 \times
  3}$) has orthonormal columns ($\mathbf{M}^\top \mathbf{M} = \mathbf{I}_3$), whereas
  $\mathbf{M}^\top \mathbf{M} = 2\mathbf{I}_3$ for every $\mathbf{R} \in \mathrm{SO}(3)$.
* `erratum_oeb_missing_square`: Section III-C (eqs. (21)–(22)) writes
  $\sqrt{\mathbb{E}\{\Vert \mathbf{r} - \hat{\mathbf{r}} \Vert\}} =
  \sqrt{\mathbb{E}\{\Vert \mathbf{R} - \hat{\mathbf{R}} \Vert_F^2\}}$, omitting the square on
  $\Vert \mathbf{r} - \hat{\mathbf{r}} \Vert$.
* `paperLSGradient`, `erratum_ls_gradient_norm_typo`: Section IV-B (eq. (31)) writes
  $\partial \Vert \mathbf{U} - \mathbf{R}\mathbf{Q} \Vert_F^2 / \partial \mathbf{R} =
  -2 \Vert \mathbf{U} - \mathbf{R}\mathbf{Q} \Vert_F \mathbf{Q}^\top$ instead of the true
  Euclidean matrix gradient `lsObjectiveGrad U Q R` $= -2(\mathbf{U} - \mathbf{R}\mathbf{Q})
  \mathbf{Q}^\top$.

## Source correspondence

* Section III-A (prose before eq. (14), line 273) & Section III-C (`\label{matrix_M}`, eq. (20)):
  `erratum_nullSpaceBasis_not_orthonormal`.
* Section III-C (`\label{OEB}`, eqs. (21)–(22)): `erratum_oeb_missing_square`.
* Section IV-B (eq. (31)): `paperLSGradient`, `erratum_ls_gradient_norm_typo`.

## Formalization notes

All three theorems formalize compiled statement discrepancies documented in
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2101_01639

open Matrix EuclideanSpace
open scoped Real

/-! ### 1. Discrepancy 1: Missing $1/\sqrt{2}$ Normalization in $\mathbf{M}$ (Sec. III-A L273 &
Eq. (20)) -/

/-- **Erratum 1 counterexample** (Section III-A prose before eq. (14), line 273, and Section
III-C eq. (20)):
At $\mathbf{R} = \mathbf{I}_3 \in \mathrm{SO}(3)$, `nullSpaceBasisMat R` satisfies
$\mathbf{M}^\top \mathbf{M} = 2\mathbf{I}_3 \neq \mathbf{I}_3$, refuting the claim that
$\mathbf{M}$ has orthonormal columns. -/
theorem erratum_nullSpaceBasis_not_orthonormal :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
      R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      let M := nullSpaceBasisMat R
      Mᵀ * M = (2 : ℝ) • 1 ∧
      Mᵀ * M ≠ 1 := by
  refine ⟨1, Submonoid.one_mem _,
    transpose_mul_nullSpaceBasisMat (transpose_mul_self_of_mem_so3 (Submonoid.one_mem _)), ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  rw [transpose_mul_nullSpaceBasisMat (transpose_mul_self_of_mem_so3 (Submonoid.one_mem _))] at h00
  simp at h00

/-! ### 2. Discrepancy 2: Omitted Square on Error Norm (Eqs. (21)–(22)) -/

/-- **Erratum 2 counterexample** (Section III-C eqs. (21)–(22)):
For deterministic $\mathbf{R} = \mathbf{I}_3 \in \mathrm{SO}(3)$ and $\hat{\mathbf{R}} =
-\mathbf{I}_3$, $\Vert \mathbf{r} - \hat{\mathbf{r}} \Vert = \sqrt{12}$ while
$\Vert \mathbf{R} - \hat{\mathbf{R}} \Vert_F^2 = 12$, so
$\sqrt{\Vert \mathbf{r} - \hat{\mathbf{r}} \Vert} = \sqrt{\sqrt{12}} \neq \sqrt{12} =
\sqrt{\Vert \mathbf{R} - \hat{\mathbf{R}} \Vert_F^2}$. -/
theorem erratum_oeb_missing_square :
    ∃ (R Rhat : Matrix (Fin 3) (Fin 3) ℝ),
      R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      ‖WithLp.toLp 2 (vecMat3 R) - WithLp.toLp 2 (vecMat3 Rhat)‖ = Real.sqrt 12 ∧
      frobInner (R - Rhat) (R - Rhat) = 12 ∧
      Real.sqrt ‖WithLp.toLp 2 (vecMat3 R) - WithLp.toLp 2 (vecMat3 Rhat)‖ ≠
        Real.sqrt (frobInner (R - Rhat) (R - Rhat)) := by
  have hsub_eq : (1 : Matrix (Fin 3) (Fin 3) ℝ) - (-1) = (2 : ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hfrob_val : frobInner ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (-1)) (1 - (-1)) = 12 := by
    rw [hsub_eq, frobInner_eq_sum]
    simp [Fin.sum_univ_three]
    norm_num
  have hnorm_val :
      ‖WithLp.toLp 2 (vecMat3 (1 : Matrix (Fin 3) (Fin 3) ℝ)) -
        WithLp.toLp 2 (vecMat3 (-1 : Matrix (Fin 3) (Fin 3) ℝ))‖ = Real.sqrt 12 := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    have hsum : (∑ k : Fin 9, (vecMat3 (1 : Matrix (Fin 3) (Fin 3) ℝ) k - vecMat3 (-1) k) ^ 2) =
        12 := by
      rw [sum_sq_vecMat3_sub 1 (-1)]
      simpa [frobInner_def] using hfrob_val
    simpa [Real.norm_eq_abs, sq_abs] using hsum
  refine ⟨1, -1, Submonoid.one_mem _, hnorm_val, hfrob_val, ?_⟩
  rw [hnorm_val, hfrob_val]
  intro heq
  have h1 := congrArg (· ^ 2) heq
  rw [Real.sq_sqrt (Real.sqrt_nonneg 12), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)] at h1
  have h2 := congrArg (· ^ 2) h1
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)] at h2
  norm_num at h2

/-! ### 3. Discrepancy 3: Incorrect Frobenius Norm Factor in LS Gradient (Eq. (31)) -/

/-- The formula printed in Section IV-B, eq. (31) of `arXiv:2101.01639v1` for the gradient of
$\Vert \mathbf{U} - \mathbf{R}\mathbf{Q} \Vert_F^2$ with respect to $\mathbf{R}$, specialized to
the square case $|\mathcal{M}| = 3$: $-2 \Vert \mathbf{U} - \mathbf{R}\mathbf{Q} \Vert_F
\mathbf{Q}^\top$. -/
noncomputable def paperLSGradient (U Q R : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (-2 * Real.sqrt (lsObjective U Q R)) • Qᵀ

/-- Definitional expansion of `paperLSGradient`. -/
theorem paperLSGradient_def (U Q R : Matrix (Fin 3) (Fin 3) ℝ) :
    paperLSGradient U Q R = (-2 * Real.sqrt (lsObjective U Q R)) • Qᵀ := rfl

/-- **Erratum 3 counterexample** (Section IV-B eq. (31)):
Even in the square case $|\mathcal{M}| = 3$ where matrix dimensions match, taking
$\mathbf{Q} = \mathbf{I}_3$, $\mathbf{R} = \mathbf{I}_3 \in \mathrm{SO}(3)$, and
$\mathbf{U} = 2\mathbf{I}_3$ gives `paperLSGradient U Q R = -2 * √3 • 1 ≠ -2 • 1 =
lsObjectiveGrad U Q R`. -/
theorem erratum_ls_gradient_norm_typo :
    ∃ (U Q R : Matrix (Fin 3) (Fin 3) ℝ),
      R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      paperLSGradient U Q R ≠ lsObjectiveGrad U Q R := by
  refine ⟨(2 : ℝ) • 1, 1, 1, Submonoid.one_mem _, ?_⟩
  have hsub : (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - 1 * 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hls : lsObjective ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1 1 = 3 := by
    rw [lsObjective_def, hsub, frobInner_eq_sum]
    simp [Fin.sum_univ_three]
    norm_num
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  rw [paperLSGradient_def, lsObjectiveGrad_def, hls, hsub] at h00
  simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul] at h00
  have hsq := congrArg (· ^ 2) h00
  have hsq' : 4 * Real.sqrt 3 ^ 2 = 4 := by linarith
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq'
  norm_num at hsq'

end Papers.arxiv_2101_01639
