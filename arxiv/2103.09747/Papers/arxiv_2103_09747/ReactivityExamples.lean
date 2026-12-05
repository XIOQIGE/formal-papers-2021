module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter D. Harrington, Mark A. Lewis, P. van
   den Driessche, "A framework for studying transients in marine metapopulations",
   arXiv:2103.09747 (v1), https://arxiv.org/abs/2103.09747, DOI:
   https://doi.org/10.1137/21M140451X. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_09747.ReactivityStability

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Norm Comparison Examples and Continuous-vs.-Discrete Reactivity

This module formalizes Section 2.2 (Examples 1–2) and the
continuous-versus-discrete $\ell_1$ reactivity analysis of Section 7 (lines 984–987) from Peter D.
Harrington, Mark A. Lewis, and P. van den Driessche, *A Framework for Studying Transients in Marine
Metapopulations* (`arXiv:2103.09747v1`), verified under standard Lean axioms:

1. **Comparison of $\ell_1$ and $\ell_2$ reactivity (Section 2.2, Examples 1–2)**: explicit
   $2 \times 2$ Metzler matrices (including irreducible Hurwitz-stable systems) demonstrating that
   neither $\ell_1$ reactivity nor $\ell_2$ reactivity implies the other.
2. **Continuous-time versus discrete-time $\ell_1$ reactivity (Section 7, lines 984–987)**:
   inheritance of discrete-time $\ell_1$ reactivity by $e^{\tau A}$ for sufficiently small step
   sizes $\tau > 0$, contrasted with the explicit $\varepsilon = 9/10$, $\tau = 1$ system where
   continuous-time $\ell_1$ reactivity holds while every column sum of $e^{A}$ is strictly less
   than $1$.

-/

@[expose] public section

namespace Papers.arxiv_2103_09747

open Filter Matrix NormedSpace Set
open scoped InnerProductSpace Matrix Topology

private lemma pi_single_one_nonneg {ι : Type*} [DecidableEq ι] (j k : ι) :
    0 ≤ (Pi.single j (1 : ℝ) : ι → ℝ) k := by
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [Pi.single_eq_of_ne hkj]

/-! ### 3. Section 2.2: Norm comparison Examples 1 and 2 -/

section NormComparisonExamples

private lemma isBlockIrreducible_fin_two_of_offDiag_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : M 0 1 ≠ 0) (h10 : M 1 0 ≠ 0) :
    M.IsBlockIrreducible := by
  refine ⟨inferInstance, ?_⟩
  rintro ⟨s, ⟨x, hx⟩, hs_ne, hzero⟩
  have hex : ∃ y : Fin 2, y ∉ s := by
    by_contra hall; push Not at hall; exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨y, hy⟩ := hex
  fin_cases y <;> fin_cases x
  · exact hy hx
  · exact h01 (hzero 0 hy 1 hx)
  · exact h10 (hzero 1 hy 0 hx)
  · exact hy hx

private lemma sup_univ_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [huniv]

/-- **Example 1 matrix** $A = \begin{bmatrix} -1 & 0 \\ 1 & 0 \end{bmatrix}$ (Section 2.2, line
191), which is $\ell_2$-reactive (including on nonnegative initial vectors) yet not
$\ell_1$-reactive. -/
def example1Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-1 : ℝ), 0], ![1, 0]]

/-- Definitional expansion of `example1Matrix`. -/
theorem example1Matrix_def :
    example1Matrix = Matrix.of ![![(-1 : ℝ), 0], ![1, 0]] :=
  rfl

/-- `example1Matrix` is a Metzler matrix. -/
theorem isMetzler_example1Matrix : example1Matrix.IsMetzler := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [example1Matrix] at hij ⊢

/-- `example1Matrix` has $\ell_1$ reactivity equal to `0`. -/
theorem l1Reactivity_example1Matrix : l1Reactivity example1Matrix = 0 := by
  rw [l1Reactivity_eq_sup_colSum isMetzler_example1Matrix, sup_univ_fin_two]
  simp [Fin.sum_univ_two, example1Matrix]

/-- `example1Matrix` is not reactive in the $\ell_1$ norm. -/
theorem not_isL1Reactive_example1Matrix : ¬ IsL1Reactive example1Matrix := by
  rw [isL1Reactive_iff, l1Reactivity_example1Matrix]
  exact lt_irrefl 0

/-- `example1Matrix` has $\ell_2$ reactivity $(-1 + \sqrt{2}) / 2$. -/
theorem l2Reactivity_example1Matrix :
    l2Reactivity example1Matrix = (-1 + Real.sqrt 2) / 2 := by
  rw [l2Reactivity_eq_maxEigenvalue_symmPart,
    (isHermitian_symmPart example1Matrix).maxEigenvalue_fin_two]
  have htr : (symmPart example1Matrix).trace = -1 := by
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, symmPart_apply, example1Matrix,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hdet : (symmPart example1Matrix).det = -1 / 4 := by
    rw [Matrix.det_fin_two]
    simp only [symmPart_apply, example1Matrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  simp only [RCLike.re_to_real, htr, hdet]
  congr 2; congr 1; norm_num

/-- `example1Matrix` is reactive in the $\ell_2$ norm. -/
theorem isL2Reactive_example1Matrix : IsL2Reactive example1Matrix := by
  rw [isL2Reactive_iff, l2Reactivity_example1Matrix]
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  linarith

/-- Nonnegative-quadrant witness for Example 1 (Figure 1): a strictly
positive initial vector `x₀` has strictly positive initial $\ell_2$ growth rate. -/
theorem exists_nonneg_pos_l2InitialGrowthRate_example1Matrix :
    ∃ x₀ : EuclideanSpace ℝ (Fin 2),
      (∀ j : Fin 2, 0 ≤ x₀.ofLp j) ∧ x₀ ≠ 0 ∧ 0 < l2InitialGrowthRate example1Matrix x₀ := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  have hx_nonneg : ∀ j : Fin 2, 0 ≤ x₀.ofLp j := fun j ↦ by fin_cases j <;> simp [x₀]
  have hx_ne : x₀ ≠ 0 := fun h ↦ by
    have h0 : x₀.ofLp 0 = 0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [x₀] at h0
  refine ⟨x₀, hx_nonneg, hx_ne, ?_⟩
  rw [l2InitialGrowthRate_eq_rayleigh example1Matrix hx_ne, inner_symmPart_toEuclideanLin]
  refine div_pos ?_ (sq_pos_of_pos (norm_pos_iff.mpr hx_ne))
  simp [PiLp.inner_apply, Matrix.toLpLin_apply, Fin.sum_univ_two, example1Matrix, x₀]

/-- **Perturbed Example 1 matrix**
$A_\varepsilon = \begin{bmatrix} -1 & \varepsilon / 2 \\ 1 & -\varepsilon \end{bmatrix}$ (Section
2.2, line 207). -/
noncomputable def example1PerturbedMatrix (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-1 : ℝ), ε / 2], ![1, -ε]]

/-- Definitional expansion of `example1PerturbedMatrix`. -/
theorem example1PerturbedMatrix_def (ε : ℝ) :
    example1PerturbedMatrix ε = Matrix.of ![![(-1 : ℝ), ε / 2], ![1, -ε]] :=
  rfl

/-- For $\varepsilon \ge 0$, `example1PerturbedMatrix ε` is Metzler. -/
theorem isMetzler_example1PerturbedMatrix {ε : ℝ} (hε : 0 ≤ ε) :
    (example1PerturbedMatrix ε).IsMetzler := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [example1PerturbedMatrix, ne_eq, not_true_eq_false,
    Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hij ⊢ <;> linarith

/-- For $\varepsilon \ne 0$, `example1PerturbedMatrix ε` is block-irreducible. -/
theorem isBlockIrreducible_example1PerturbedMatrix {ε : ℝ} (hε : ε ≠ 0) :
    (example1PerturbedMatrix ε).IsBlockIrreducible :=
  isBlockIrreducible_fin_two_of_offDiag_ne_zero
    (by simp [example1PerturbedMatrix, hε]) (by simp [example1PerturbedMatrix])

/-- For $\varepsilon > 0$, `example1PerturbedMatrix ε` is Hurwitz-stable. -/
theorem isHurwitzStable_example1PerturbedMatrix {ε : ℝ} (hε : 0 < ε) :
    (example1PerturbedMatrix ε).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff]
  have htr : (example1PerturbedMatrix ε).trace = -1 - ε := by
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, example1PerturbedMatrix,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hdet : (example1PerturbedMatrix ε).det = ε / 2 := by
    rw [Matrix.det_fin_two]
    simp only [example1PerturbedMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [htr, hdet]
  exact ⟨by linarith, by linarith⟩

/-- For $\varepsilon \ge 0$, `example1PerturbedMatrix ε` is not reactive in $\ell_1$. -/
theorem not_isL1Reactive_example1PerturbedMatrix {ε : ℝ} (hε : 0 ≤ ε) :
    ¬ IsL1Reactive (example1PerturbedMatrix ε) := by
  rw [isL1Reactive_iff, l1Reactivity_eq_sup_colSum (isMetzler_example1PerturbedMatrix hε),
    sup_univ_fin_two, not_lt]
  simp only [Fin.sum_univ_two, example1PerturbedMatrix, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact max_le (by norm_num) (by linarith)

/-- For $\varepsilon < 1/3$, `example1PerturbedMatrix ε` is reactive in $\ell_2$. -/
theorem isL2Reactive_example1PerturbedMatrix {ε : ℝ} (hε : ε < 1 / 3) :
    IsL2Reactive (example1PerturbedMatrix ε) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  have hx_ne : x₀ ≠ 0 := fun h ↦ by
    have h0 : x₀.ofLp 0 = 0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [x₀] at h0
  have hpos : 0 < l2InitialGrowthRate (example1PerturbedMatrix ε) x₀ := by
    rw [l2InitialGrowthRate_eq_rayleigh (example1PerturbedMatrix ε) hx_ne,
      inner_symmPart_toEuclideanLin]
    refine div_pos ?_ (sq_pos_of_pos (norm_pos_iff.mpr hx_ne))
    have hquad : ⟪x₀, (example1PerturbedMatrix ε).toEuclideanLin x₀⟫_ℝ = 1 - 3 * ε := by
      simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, example1PerturbedMatrix, x₀,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    linarith
  rw [isL2Reactive_iff, l2Reactivity_def]
  exact hpos.trans_le
    (le_csSup (bddAbove_l2InitialGrowthRate_set (example1PerturbedMatrix ε)) ⟨x₀, hx_ne, rfl⟩)

/-- Combined Example 1 perturbation theorem (Section 2.2, line 207) for $0 < \varepsilon < 1/3$. -/
theorem example1PerturbedMatrix_properties {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 3) :
    (example1PerturbedMatrix ε).IsMetzler ∧
      (example1PerturbedMatrix ε).IsBlockIrreducible ∧
      (example1PerturbedMatrix ε).IsHurwitzStable ∧
      ¬ IsL1Reactive (example1PerturbedMatrix ε) ∧
      IsL2Reactive (example1PerturbedMatrix ε) :=
  ⟨isMetzler_example1PerturbedMatrix hε₀.le,
    isBlockIrreducible_example1PerturbedMatrix hε₀.ne',
    isHurwitzStable_example1PerturbedMatrix hε₀,
    not_isL1Reactive_example1PerturbedMatrix hε₀.le,
    isL2Reactive_example1PerturbedMatrix hε₁⟩

/-- **Example 2 matrix** $A = \begin{bmatrix} -1 & 3/2 \\ 1/3 & -1 \end{bmatrix}$ (Section 2.2,
lines 209–217), an irreducible Hurwitz-stable Metzler matrix that is $\ell_1$-reactive yet not
$\ell_2$-reactive. -/
noncomputable def example2Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-1 : ℝ), 3 / 2], ![1 / 3, -1]]

/-- Definitional expansion of `example2Matrix`. -/
theorem example2Matrix_def :
    example2Matrix = Matrix.of ![![(-1 : ℝ), 3 / 2], ![1 / 3, -1]] :=
  rfl

/-- `example2Matrix` is a Metzler matrix. -/
theorem isMetzler_example2Matrix : example2Matrix.IsMetzler := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · norm_num [example2Matrix]
  · norm_num [example2Matrix]
  · exact absurd rfl hij

/-- `example2Matrix` is block-irreducible. -/
theorem isBlockIrreducible_example2Matrix : example2Matrix.IsBlockIrreducible := by
  apply isBlockIrreducible_fin_two_of_offDiag_ne_zero <;> simp [example2Matrix]

/-- `example2Matrix` is Hurwitz-stable. -/
theorem isHurwitzStable_example2Matrix : example2Matrix.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff]
  have htr : example2Matrix.trace = -2 := by
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, example2Matrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hdet : example2Matrix.det = 1 / 2 := by
    rw [Matrix.det_fin_two]
    simp only [example2Matrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  rw [htr, hdet]; norm_num

/-- `example2Matrix` has $\ell_1$ reactivity equal to $1 / 2$. -/
theorem l1Reactivity_example2Matrix : l1Reactivity example2Matrix = 1 / 2 := by
  rw [l1Reactivity_eq_sup_colSum isMetzler_example2Matrix, sup_univ_fin_two]
  simp only [Fin.sum_univ_two, example2Matrix, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- `example2Matrix` is reactive in the $\ell_1$ norm. -/
theorem isL1Reactive_example2Matrix : IsL1Reactive example2Matrix := by
  rw [isL1Reactive_iff, l1Reactivity_example2Matrix]; norm_num

/-- `example2Matrix` has $\ell_2$ reactivity equal to $-1 / 12$. -/
theorem l2Reactivity_example2Matrix : l2Reactivity example2Matrix = -1 / 12 := by
  rw [l2Reactivity_eq_maxEigenvalue_symmPart,
    (isHermitian_symmPart example2Matrix).maxEigenvalue_fin_two]
  have htr : (symmPart example2Matrix).trace = -2 := by
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, symmPart_apply, example2Matrix,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hdet : (symmPart example2Matrix).det = 23 / 144 := by
    rw [Matrix.det_fin_two]
    simp only [symmPart_apply, example2Matrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  simp only [RCLike.re_to_real, htr, hdet]
  have hdisc : ((-2 : ℝ) ^ 2 - 4 * (23 / 144)) = (11 / 6 : ℝ) ^ 2 := by norm_num
  rw [hdisc, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 6)]
  norm_num

/-- `example2Matrix` is not reactive in the $\ell_2$ norm. -/
theorem not_isL2Reactive_example2Matrix : ¬ IsL2Reactive example2Matrix := by
  rw [isL2Reactive_iff, l2Reactivity_example2Matrix]; norm_num

end NormComparisonExamples

/-! ### 4. Section 7 Discussion: Continuous-time vs. discrete-time $\ell_1$ reactivity -/

section DiscreteVsContinuous

/-- Predicate asserting that a discrete-time metapopulation projection matrix `B` is reactive in
the $\ell_1$ norm (`∃ j, 1 < ∑ i, B i j`). -/
def IsDiscreteL1Reactive {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) : Prop :=
  ∃ j : ι, 1 < ∑ i : ι, B i j

/-- Definitional expansion of `IsDiscreteL1Reactive`. -/
theorem isDiscreteL1Reactive_def {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) :
    IsDiscreteL1Reactive B = (∃ j : ι, 1 < ∑ i : ι, B i j) :=
  rfl

/-- Equivalence characterization of `IsDiscreteL1Reactive`. -/
@[simp, grind =]
theorem isDiscreteL1Reactive_iff {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ} :
    IsDiscreteL1Reactive B ↔ ∃ j : ι, 1 < ∑ i : ι, B i j :=
  Iff.rfl

/-- For an entrywise nonnegative projection matrix `B`, `IsDiscreteL1Reactive B` holds iff some
nonnegative initial population vector grows in total $\ell_1$ size in one step. -/
theorem isDiscreteL1Reactive_iff_exists_l1Norm_lt {ι : Type*} [Fintype ι]
    {B : Matrix ι ι ℝ} (hB : B.IsEntrywiseNonneg) :
    IsDiscreteL1Reactive B ↔
      ∃ x₀ : ι → ℝ, (∀ j, 0 ≤ x₀ j) ∧ l1Norm x₀ < l1Norm (B *ᵥ x₀) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj⟩
    refine ⟨Pi.single j 1, pi_single_one_nonneg j, ?_⟩
    rw [l1Norm_single_one, l1Norm_of_nonneg (hB.mulVec_nonneg (pi_single_one_nonneg j))]
    simpa [Matrix.mulVec_single_one] using hj
  · rintro ⟨x₀, hx₀, hlt⟩
    by_contra hno
    rw [isDiscreteL1Reactive_iff] at hno
    push Not at hno
    have hle : l1Norm (B *ᵥ x₀) ≤ l1Norm x₀ := by
      rw [l1Norm_of_nonneg (hB.mulVec_nonneg hx₀), l1Norm_of_nonneg hx₀,
        sum_mulVec_eq_sum_patchInitialGrowthRate_mul]
      calc ∑ j : ι, patchInitialGrowthRate B j * x₀ j
        _ = ∑ j : ι, (∑ i : ι, B i j) * x₀ j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [patchInitialGrowthRate_eq_colSum]
        _ ≤ ∑ j : ι, 1 * x₀ j := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hno j) (hx₀ j)
        _ = ∑ j : ι, x₀ j := by simp
    exact hlt.not_ge hle

/-- **Continuous-to-discrete $\ell_1$ reactivity bridge (Section 7, lines 984–985)**: if a Metzler
system $x' = A x$ on a nonempty patch set is continuous-time $\ell_1$-reactive, then for all
sufficiently small $\tau > 0$ the discrete transition matrix $e^{\tau A}$ has a column sum strictly
exceeding `1`. -/
theorem exists_pos_forall_Ioo_one_lt_colSum_exp_of_isL1Reactive {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsMetzler) (hre : IsL1Reactive A) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Set.Ioo 0 τ₀, ∃ j : ι, 1 < ∑ i : ι, NormedSpace.exp (τ • A) i j := by
  obtain ⟨j, hj⟩ := (isL1Reactive_iff_exists_pos_colSum hA).mp hre
  let g : ℝ → ℝ := fun τ ↦ ∑ i : ι, NormedSpace.exp (τ • A) i j
  have hg0 : g 0 = 1 := by
    simp only [g, zero_smul, NormedSpace.exp_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Matrix.one_apply_ne hij]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hdg : HasDerivAt g (∑ i : ι, A i j) 0 :=
    HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ Matrix.hasDerivAt_exp_smul_apply_zero A i j
  have hslope : Tendsto (fun τ : ℝ ↦ τ⁻¹ • (g τ - g 0)) (𝓝[>] 0) (𝓝 (∑ i : ι, A i j)) := by
    simpa only [zero_add] using hdg.tendsto_slope_zero_right
  obtain ⟨τ₀, hτ₀, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hslope.eventually (Ioi_mem_nhds hj))
  refine ⟨τ₀, hτ₀, fun τ hτ ↦ ⟨j, ?_⟩⟩
  have hmem : τ ∈ Metric.ball (0 : ℝ) τ₀ ∩ Set.Ioi 0 := by
    refine ⟨?_, hτ.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ.1]
    exact hτ.2
  have hpos : 0 < τ⁻¹ * (g τ - 1) := by simpa [hg0, smul_eq_mul] using hball hmem
  have hm := mul_pos hτ.1 hpos
  rw [← mul_assoc, mul_inv_cancel₀ hτ.1.ne', one_mul] at hm
  linarith

/-- Discrete-reactivity restatement of `exists_pos_forall_Ioo_one_lt_colSum_exp_of_isL1Reactive`. -/
theorem exists_pos_forall_Ioo_isDiscreteL1Reactive_exp_of_isL1Reactive {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsMetzler) (hre : IsL1Reactive A) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Set.Ioo 0 τ₀, IsDiscreteL1Reactive (NormedSpace.exp (τ • A)) :=
  exists_pos_forall_Ioo_one_lt_colSum_exp_of_isL1Reactive hA hre

/-- **Section 7 fixed-step counterexample matrix** (Eq. (8) at
$\varepsilon = 9 / 10$, line 986):
$A = \begin{bmatrix} -1 & (9/10)/2 \\ 1/(9/10) & -1 \end{bmatrix}$. -/
noncomputable def section7CounterexampleMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-1 : ℝ), (9 / 10) / 2], ![1 / (9 / 10), -1]]

/-- Definitional expansion of `section7CounterexampleMatrix`. -/
theorem section7CounterexampleMatrix_def :
    section7CounterexampleMatrix = Matrix.of ![![(-1 : ℝ), (9 / 10) / 2], ![1 / (9 / 10), -1]] :=
  rfl

/-- `section7CounterexampleMatrix` is a Metzler matrix. -/
theorem isMetzler_section7CounterexampleMatrix : section7CounterexampleMatrix.IsMetzler := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · norm_num [section7CounterexampleMatrix]
  · norm_num [section7CounterexampleMatrix]
  · exact absurd rfl hij

/-- `section7CounterexampleMatrix` has continuous-time $\ell_1$ reactivity $1 / 9$. -/
theorem l1Reactivity_section7CounterexampleMatrix :
    l1Reactivity section7CounterexampleMatrix = 1 / 9 := by
  rw [l1Reactivity_eq_sup_colSum isMetzler_section7CounterexampleMatrix, sup_univ_fin_two]
  simp only [Fin.sum_univ_two, section7CounterexampleMatrix, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- `section7CounterexampleMatrix` is continuous-time $\ell_1$-reactive. -/
theorem isL1Reactive_section7CounterexampleMatrix :
    IsL1Reactive section7CounterexampleMatrix := by
  rw [isL1Reactive_iff, l1Reactivity_section7CounterexampleMatrix]; norm_num

private noncomputable def section7InvolutionMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(0 : ℝ), 9 * Real.sqrt 2 / 20], ![10 * Real.sqrt 2 / 9, 0]]

private lemma sqrt_two_inv_eq_div : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := fun h ↦ by rw [h, mul_zero] at hsq; norm_num at hsq
  exact mul_right_cancel₀ hne (by rw [inv_mul_cancel₀ hne]; nlinarith [hsq])

private lemma section7InvolutionMatrix_sq :
    section7InvolutionMatrix * section7InvolutionMatrix = 1 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, section7InvolutionMatrix, Fin.zero_eta,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq]
    nlinarith [hsq]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, section7InvolutionMatrix]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, section7InvolutionMatrix]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, section7InvolutionMatrix, Fin.mk_one,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq]
    nlinarith [hsq]

private lemma section7CounterexampleMatrix_decomp :
    section7CounterexampleMatrix =
      (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (Real.sqrt 2)⁻¹ • section7InvolutionMatrix := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j
  · simp [section7CounterexampleMatrix, section7InvolutionMatrix]
  · simp only [section7CounterexampleMatrix, section7InvolutionMatrix, sqrt_two_inv_eq_div,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul]
    nlinarith [hsq]
  · simp only [section7CounterexampleMatrix, section7InvolutionMatrix, sqrt_two_inv_eq_div,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
    nlinarith [hsq]
  · simp [section7CounterexampleMatrix, section7InvolutionMatrix]

private noncomputable def section7ExpClosedForm (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let ePos := Real.exp ((-1 + (Real.sqrt 2)⁻¹) * t)
  let eNeg := Real.exp ((-1 - (Real.sqrt 2)⁻¹) * t)
  ((ePos + eNeg) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    ((ePos - eNeg) / 2) • section7InvolutionMatrix

private lemma hasDerivAt_section7ExpClosedForm_apply (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s : ℝ ↦ section7ExpClosedForm s i j)
      ((section7ExpClosedForm t * section7CounterexampleMatrix) i j) t := by
  let rPos : ℝ := -1 + (Real.sqrt 2)⁻¹
  let rNeg : ℝ := -1 - (Real.sqrt 2)⁻¹
  have hdPos : HasDerivAt (fun s : ℝ ↦ Real.exp (rPos * s))
      (Real.exp (rPos * t) * rPos) t := by
    simpa [mul_comm rPos] using ((hasDerivAt_id t).const_mul rPos).exp
  have hdNeg : HasDerivAt (fun s : ℝ ↦ Real.exp (rNeg * s))
      (Real.exp (rNeg * t) * rNeg) t := by
    simpa [mul_comm rNeg] using ((hasDerivAt_id t).const_mul rNeg).exp
  have hfun : (fun s : ℝ ↦ section7ExpClosedForm s i j) = fun s : ℝ ↦
      ((Real.exp (rPos * s) + Real.exp (rNeg * s)) / 2) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j +
        ((Real.exp (rPos * s) - Real.exp (rNeg * s)) / 2) * section7InvolutionMatrix i j := by
    funext s; rfl
  rw [hfun]
  have hd := (((hdPos.add hdNeg).div_const 2).mul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)).add
    (((hdPos.sub hdNeg).div_const 2).mul_const (section7InvolutionMatrix i j))
  refine hd.congr_deriv ?_
  have hprod : section7ExpClosedForm t * section7CounterexampleMatrix =
      ((Real.exp (rPos * t) * rPos + Real.exp (rNeg * t) * rNeg) / 2) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      ((Real.exp (rPos * t) * rPos - Real.exp (rNeg * t) * rNeg) / 2) •
        section7InvolutionMatrix := by
    change (((Real.exp (rPos * t) + Real.exp (rNeg * t)) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        ((Real.exp (rPos * t) - Real.exp (rNeg * t)) / 2) • section7InvolutionMatrix) *
      section7CounterexampleMatrix = _
    rw [section7CounterexampleMatrix_decomp, add_mul, mul_add, mul_add,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, section7InvolutionMatrix_sq,
      smul_smul, smul_smul, smul_smul, smul_smul]
    ext a b
    simp only [rPos, rNeg, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hprod]
  simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

private lemma exp_smul_section7CounterexampleMatrix (t : ℝ) :
    NormedSpace.exp (t • section7CounterexampleMatrix) = section7ExpClosedForm t := by
  let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
    section7ExpClosedForm s * NormedSpace.exp (s • (-section7CounterexampleMatrix))
  have hd_neg : ∀ s : ℝ, ∀ k j : Fin 2,
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-section7CounterexampleMatrix)) k j)
        (-(section7CounterexampleMatrix *
          NormedSpace.exp (s • (-section7CounterexampleMatrix))) k j) s := fun s k j ↦ by
    refine (Matrix.hasDerivAt_exp_smul_const_apply
      (-section7CounterexampleMatrix) s k j).congr_deriv ?_
    have hcomm : NormedSpace.exp (s • (-section7CounterexampleMatrix)) *
        (-section7CounterexampleMatrix) =
        (-section7CounterexampleMatrix) *
          NormedSpace.exp (s • (-section7CounterexampleMatrix)) := by
      open scoped Matrix.Norms.Operator in
      exact (((Commute.refl (-section7CounterexampleMatrix)).smul_right s).exp_right).eq.symm
    rw [hcomm, Matrix.neg_mul, Matrix.neg_apply]
  have hdG : ∀ s : ℝ, ∀ i j : Fin 2, HasDerivAt (fun u : ℝ ↦ G u i j) 0 s := fun s i j ↦ by
    have hfun : (fun u : ℝ ↦ G u i j) = fun u ↦ ∑ k : Fin 2,
        section7ExpClosedForm u i k *
          NormedSpace.exp (u • (-section7CounterexampleMatrix)) k j := by
      funext u; rfl
    rw [hfun]
    have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      (hasDerivAt_section7ExpClosedForm_apply s i k).mul (hd_neg s k j)
    refine hsum.congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hG_one : G t = 1 := by
    ext i j
    have heq := is_const_of_deriv_eq_zero
      (fun s ↦ (hdG s i j).differentiableAt) (fun s ↦ (hdG s i j).deriv) t 0
    have h0 : G 0 = 1 := by simp [G, section7ExpClosedForm]
    rw [heq, h0]
  have hcomm_t :
      Commute (t • (-section7CounterexampleMatrix)) (t • section7CounterexampleMatrix) := by
    simp [smul_neg]
  have hexp_inv : NormedSpace.exp (t • (-section7CounterexampleMatrix)) *
      NormedSpace.exp (t • section7CounterexampleMatrix) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm_t]
    simp [smul_neg]
  calc NormedSpace.exp (t • section7CounterexampleMatrix)
    _ = 1 * NormedSpace.exp (t • section7CounterexampleMatrix) := (Matrix.one_mul _).symm
    _ = G t * NormedSpace.exp (t • section7CounterexampleMatrix) := by rw [hG_one]
    _ = section7ExpClosedForm t *
          (NormedSpace.exp (t • (-section7CounterexampleMatrix)) *
            NormedSpace.exp (t • section7CounterexampleMatrix)) := Matrix.mul_assoc _ _ _
    _ = section7ExpClosedForm t := by rw [hexp_inv, Matrix.mul_one]

/-- **Section 7 fixed-step counterexample (line 986)**: although `section7CounterexampleMatrix` is
continuous-time $\ell_1$-reactive (`l1Reactivity = 1 / 9 > 0`), at discrete step size $\tau = 1$
every column sum of $e^{1 \cdot A}$ is strictly less than `1` (hence $e^{A}$ is not discrete-time
$\ell_1$-reactive). -/
theorem colSum_exp_one_section7CounterexampleMatrix_lt_one :
    IsL1Reactive section7CounterexampleMatrix ∧
      (∀ j : Fin 2, ∑ i : Fin 2, NormedSpace.exp ((1 : ℝ) • section7CounterexampleMatrix) i j < 1) ∧
      ¬ IsDiscreteL1Reactive (NormedSpace.exp ((1 : ℝ) • section7CounterexampleMatrix)) := by
  have hcol : ∀ j : Fin 2,
      ∑ i : Fin 2, NormedSpace.exp ((1 : ℝ) • section7CounterexampleMatrix) i j < 1 := by
    have hsqrt_lo : (7 / 5 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqrt_hi : Real.sqrt 2 < 17 / 12 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    let ePos : ℝ := Real.exp (-1 + (Real.sqrt 2)⁻¹)
    let eNeg : ℝ := Real.exp (-1 - (Real.sqrt 2)⁻¹)
    have hePos_pos : 0 < ePos := Real.exp_pos _
    have hePos_lt_one : ePos < 1 := by rw [Real.exp_lt_one_iff, sqrt_two_inv_eq_div]; linarith
    have hePos_le : ePos < 24 / 31 := by
      have hexp_lt : ePos < Real.exp (-(7 / 24 : ℝ)) := by
        apply Real.exp_strictMono; rw [sqrt_two_inv_eq_div]; linarith
      have h31 : (31 / 24 : ℝ) ≤ Real.exp (7 / 24) := by
        linarith [Real.add_one_le_exp (7 / 24 : ℝ)]
      have hinv : Real.exp (-(7 / 24 : ℝ)) ≤ 24 / 31 := by
        rw [Real.exp_neg]; simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 31 / 24) h31
      exact hexp_lt.trans_le hinv
    have heNeg_le_ePos : eNeg ≤ ePos := by
      apply Real.exp_monotone; rw [sqrt_two_inv_eq_div]; linarith
    have heNeg_factor : eNeg = ePos * Real.exp (-Real.sqrt 2) := by
      dsimp [ePos, eNeg]; rw [← Real.exp_add]; congr 1; rw [sqrt_two_inv_eq_div]; ring
    have hexp_sqrt_gt : (1 / 6 : ℝ) < Real.exp (-Real.sqrt 2) := by
      have hmono : Real.exp ((4 : ℕ) * (-17 / 48 : ℝ)) < Real.exp (-Real.sqrt 2) := by
        apply Real.exp_strictMono; push_cast; linarith
      rw [Real.exp_nat_mul] at hmono
      have hbase : (31 / 48 : ℝ) ≤ Real.exp (-17 / 48) := by
        linarith [Real.add_one_le_exp (-17 / 48 : ℝ)]
      have hpow : (31 / 48 : ℝ) ^ 4 ≤ Real.exp (-17 / 48) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hbase 4
      exact ((by norm_num : (1 / 6 : ℝ) ≤ (31 / 48 : ℝ) ^ 4).trans hpow).trans_lt hmono
    have hcol0 : ∑ i : Fin 2, section7ExpClosedForm 1 i 0 < 1 := by
      have heq0 : ∑ i : Fin 2, section7ExpClosedForm 1 i 0 =
          (ePos + eNeg) / 2 + (ePos - eNeg) / 2 * (10 * Real.sqrt 2 / 9) := by
        simp only [Fin.sum_univ_two, section7ExpClosedForm, section7InvolutionMatrix, mul_one,
          Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
        ring
      rw [heq0, show (ePos + eNeg) / 2 + (ePos - eNeg) / 2 * (10 * Real.sqrt 2 / 9) =
          ePos * ((1 / 2 + 5 * Real.sqrt 2 / 9) -
            (5 * Real.sqrt 2 / 9 - 1 / 2) * Real.exp (-Real.sqrt 2)) by rw [heNeg_factor]; ring]
      have hprod_gt : (5 / 18 : ℝ) * (1 / 6) <
          (5 * Real.sqrt 2 / 9 - 1 / 2) * Real.exp (-Real.sqrt 2) :=
        mul_lt_mul (by linarith) hexp_sqrt_gt.le (by norm_num) (by linarith)
      have hbrack_lt : (1 / 2 + 5 * Real.sqrt 2 / 9) -
          (5 * Real.sqrt 2 / 9 - 1 / 2) * Real.exp (-Real.sqrt 2) < 67 / 54 := by linarith
      calc ePos * ((1 / 2 + 5 * Real.sqrt 2 / 9) -
            (5 * Real.sqrt 2 / 9 - 1 / 2) * Real.exp (-Real.sqrt 2))
        _ < ePos * (67 / 54) := mul_lt_mul_of_pos_left hbrack_lt hePos_pos
        _ < (24 / 31) * (67 / 54) := mul_lt_mul_of_pos_right hePos_le (by norm_num)
        _ < 1 := by norm_num
    have hcol1 : ∑ i : Fin 2, section7ExpClosedForm 1 i 1 < 1 := by
      have heq1 : ∑ i : Fin 2, section7ExpClosedForm 1 i 1 =
          ePos - (1 / 2 - 9 * Real.sqrt 2 / 40) * (ePos - eNeg) := by
        simp only [Fin.sum_univ_two, section7ExpClosedForm, section7InvolutionMatrix, mul_one,
          Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
        ring
      have hsub_nonneg : 0 ≤ (1 / 2 - 9 * Real.sqrt 2 / 40) * (ePos - eNeg) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr heNeg_le_ePos)
      linarith
    intro j
    rw [exp_smul_section7CounterexampleMatrix 1]
    fin_cases j
    · exact hcol0
    · exact hcol1
  refine ⟨isL1Reactive_section7CounterexampleMatrix, hcol, ?_⟩
  rw [isDiscreteL1Reactive_iff]
  push Not
  exact fun j ↦ (hcol j).le

end DiscreteVsContinuous

end Papers.arxiv_2103_09747
