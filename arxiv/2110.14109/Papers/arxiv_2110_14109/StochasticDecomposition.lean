module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Pan, Haishan Ye, Tong Zhang,
   "Eigencurve: Optimal Learning Rate Schedule for SGD on Quadratic Objectives with Skewed
   Hessian Spectrums", arXiv:2110.14109 (v1), https://arxiv.org/abs/2110.14109. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14109.Defs
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Stochastic Quadratic Decomposition, Variance, and Bias Bounds

Formalizes the quadratic excess risk identity (`expectedQuadraticObj_sub_eq`), contraction
matrix spectral/trace/diagonal identities (`stepContraction`, `quadForm_stepContraction_eq_sum`,
`trace_stepContraction_sq_eq_sum`, `quadForm_diagonal`, `quadForm_stepContraction_diagonal`),
Loewner trace monotonicity (`trace_mul_le_of_posSemidef_sub`), pathwise SGD recursion
(`sgdIterate_sub_eq`), `L²` and orthogonality bounds (`sgdIterate_memLp_two`, `noiseVec_memLp_two`,
`noiseCov_posSemidef`, `integral_noiseVec_quad_offdiag_eq_zero`), `lem:decomp`
(`expected_quadraticError_decomp`), `lem:var` (`varianceTerm_le_of_noiseCov_le`), `lem:bias`
(`biasTerm_le` under `0 ≤ η_k ≤ 1 / L`), and `lem_bias_counterexample`. Standard Lean axioms only.

## Source correspondence

* Appendix E (`main.tex:2009-2234`): `lem:decomp`, `lem:var`, `lem:bias`.
* Appendix E (`main.tex:3063-3107`): `expectedQuadraticObj_sub_eq`.

## Formalization Notes

* `main.tex:2206-2234` (`lem:bias`) omits `0 ≤ η_k ≤ 1 / L` (or `η_k ≤ 2 / L`) when squaring
  `1 - η_k λ_j ≤ exp(-η_k λ_j)`; `lem_bias_counterexample` refutes the unguarded claim.
-/

public section

namespace Papers.arxiv_2110_14109

open scoped Matrix InnerProductSpace

/-! ### Quadratic excess risk identity -/

section ExcessRisk

private lemma herm_transpose_eq {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) :
    Hᵀ = H := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hH.eq

private lemma dot_mulVec_symm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (u v : Fin d → ℝ) : u ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ (H *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, herm_transpose_eq hH, dotProduct_comm]

private lemma quad_dot_mulVec_eq_sum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = ∑ i : Fin d, ∑ j : Fin d, M i j * (u i * v j) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma mulVec_dotProduct_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u y : Fin d → ℝ) : (A *ᵥ u) ⬝ᵥ y = u ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm _ y, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- Quadratic excess risk identity `f(w) - f(w_*) = (1/2) (w - w_*)ᵀ H (w - w_*)`. -/
theorem expectedQuadraticObj_sub_eq {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) {b w_star : Fin d → ℝ} (hw : H *ᵥ w_star = b) (w : Fin d → ℝ) :
    expectedQuadraticObj H b w - expectedQuadraticObj H b w_star =
      (1 / 2 : ℝ) * ((w - w_star) ⬝ᵥ (H *ᵥ (w - w_star))) := by
  have hb (u : Fin d → ℝ) : b ⬝ᵥ u = w_star ⬝ᵥ (H *ᵥ u) := by
    rw [← hw, dotProduct_comm _ u, dot_mulVec_symm hH]
  simp only [expectedQuadraticObj_apply, hb, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
  rw [dot_mulVec_symm hH w w_star]; ring

/-- Quadratic excess risk identity specialized to `w_* = H⁻¹ b` for `H.PosDef`. -/
theorem expectedQuadraticObj_sub_eq_of_posDef {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (b w : Fin d → ℝ) :
    expectedQuadraticObj H b w - expectedQuadraticObj H b (H⁻¹ *ᵥ b) =
      (1 / 2 : ℝ) * ((w - H⁻¹ *ᵥ b) ⬝ᵥ (H *ᵥ (w - H⁻¹ *ᵥ b))) :=
  expectedQuadraticObj_sub_eq hH.1 (by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hH.det_pos.ne'.isUnit, Matrix.one_mulVec]) w

end ExcessRisk

/-! ### Contraction matrix and spectral identities -/

section StepContraction

/-- Contraction matrix product `∏_{k ∈ [a, b)} (I - η_k H)` for indices `a ≤ k < b`. -/
noncomputable def stepContraction {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (η : ℕ → ℝ) (a b : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  ((List.range (b - a)).map fun i ↦ 1 - η (a + i) • H).prod

theorem stepContraction_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (η : ℕ → ℝ) (a b : ℕ) :
    stepContraction H η a b =
      ((List.range (b - a)).map fun i ↦ 1 - η (a + i) • H).prod := by rfl

@[simp]
theorem stepContraction_self {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (η : ℕ → ℝ) (a : ℕ) :
    stepContraction H η a a = 1 := by simp [stepContraction]

theorem stepContraction_empty {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (η : ℕ → ℝ)
    {a b : ℕ} (h : b ≤ a) : stepContraction H η a b = 1 := by
  simp [stepContraction, Nat.sub_eq_zero_of_le h]

theorem stepContraction_succ_right {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (η : ℕ → ℝ)
    {a b : ℕ} (hab : a ≤ b) :
    stepContraction H η a (b + 1) = stepContraction H η a b * (1 - η b • H) := by
  rw [stepContraction_def, show b + 1 - a = (b - a) + 1 by omega, List.range_succ,
    List.map_append, List.prod_append]
  simp [← stepContraction_def, show a + (b - a) = b by omega]

theorem stepContraction_succ_left {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (η : ℕ → ℝ)
    {a b : ℕ} (hab : a < b) :
    stepContraction H η a b = (1 - η a • H) * stepContraction H η (a + 1) b := by
  rw [stepContraction_def, show b - a = (b - (a + 1)) + 1 by omega, List.range_succ_eq_map,
    List.map_cons, List.prod_cons, add_zero, List.map_map, Function.comp_def, stepContraction_def]
  congr 2; exact List.map_congr_left fun i _ ↦ by rw [show a + (i + 1) = (a + 1) + i by omega]

theorem commute_H_stepContraction {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (η : ℕ → ℝ) (a b : ℕ) : Commute H (stepContraction H η a b) := by
  rw [stepContraction_def]; refine Commute.list_prod_right _ H fun M hM ↦ ?_
  rcases List.mem_map.mp hM with ⟨i, _, rfl⟩
  exact (Commute.one_right H).sub_right ((Commute.refl H).smul_right _)

theorem commute_one_sub_smul_stepContraction {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (η : ℕ → ℝ) (c : ℝ) (a b : ℕ) : Commute (1 - c • H) (stepContraction H η a b) :=
  (Commute.one_left _).sub_left ((commute_H_stepContraction H η a b).smul_left c)

theorem commute_stepContraction {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (η : ℕ → ℝ) (a₁ b₁ a₂ b₂ : ℕ) :
    Commute (stepContraction H η a₁ b₁) (stepContraction H η a₂ b₂) := by
  rw [stepContraction_def]; refine Commute.list_prod_left _ _ fun M hM ↦ ?_
  rcases List.mem_map.mp hM with ⟨i, _, rfl⟩
  exact commute_one_sub_smul_stepContraction H η (η (a₁ + i)) a₂ b₂

theorem stepContraction_eq_conjStarAlgAut_diagonal {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (η : ℕ → ℝ) (a b : ℕ) :
    stepContraction H η a b =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) hH.eigenvectorUnitary
        (Matrix.diagonal fun j ↦ ∏ k ∈ Finset.Ico a b, (1 - η k * hH.eigenvalues j)) := by
  by_cases hab : a ≤ b
  · induction b, hab using Nat.le_induction with
    | base => simp [Matrix.diagonal_one]
    | succ b hab ih =>
      rw [stepContraction_succ_right _ _ hab, ih, show 1 - η b • H =
          Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) hH.eigenvectorUnitary
            (Matrix.diagonal fun j ↦ 1 - η b * hH.eigenvalues j) by
          simpa using Matrix.IsHermitian.one_sub_smul_eq_conjStarAlgAut_diagonal hH (η b),
        ← map_mul, Matrix.diagonal_mul_diagonal]
      congr 2; ext j; rw [Finset.prod_Ico_succ_top hab]
  · simp [stepContraction_empty H η (le_of_not_ge hab),
      Finset.Ico_eq_empty_of_le (le_of_not_ge hab), Matrix.diagonal_one]

theorem stepContraction_isHermitian {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (η : ℕ → ℝ) (a b : ℕ) : (stepContraction H η a b).IsHermitian := by
  rw [stepContraction_eq_conjStarAlgAut_diagonal hH, Unitary.conjStarAlgAut_apply,
    Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
    (Matrix.isHermitian_diagonal _).eq, mul_assoc]

theorem stepContraction_mulVec_eigenvectorBasis {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (η : ℕ → ℝ) (a b : ℕ) (j : Fin d) :
    stepContraction H η a b *ᵥ (hH.eigenvectorBasis j).ofLp =
      (∏ k ∈ Finset.Ico a b, (1 - η k * hH.eigenvalues j)) • (hH.eigenvectorBasis j).ofLp := by
  by_cases hab : a ≤ b
  · induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      rw [stepContraction_succ_right _ _ hab, ← Matrix.mulVec_mulVec,
        show (1 - η b • H) *ᵥ (hH.eigenvectorBasis j).ofLp =
          (1 - η b * hH.eigenvalues j) • (hH.eigenvectorBasis j).ofLp by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
            hH.mulVec_eigenvectorBasis j, smul_smul, sub_smul, one_smul],
        Matrix.mulVec_smul, ih, smul_smul, Finset.prod_Ico_succ_top hab, mul_comm]
  · simp [stepContraction_empty H η (le_of_not_ge hab),
      Finset.Ico_eq_empty_of_le (le_of_not_ge hab)]

/-- Spectral expansion of `x ⬝ᵥ (H *ᵥ x)` in the orthonormal eigenbasis of `H`. -/
theorem quadForm_eq_sum_eigenvalues {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (x : Fin d → ℝ) :
    x ⬝ᵥ (H *ᵥ x) = ∑ j : Fin d, hH.eigenvalues j * ((hH.eigenvectorBasis j).ofLp ⬝ᵥ x) ^ 2 := by
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hinner : x ⬝ᵥ (H *ᵥ x) = ⟪v, H.toEuclideanLin v⟫_ℝ := by
    simp [v, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm]
  rw [hinner, ← hH.eigenvectorBasis.sum_repr' v, hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, sq_abs]

/-- Spectral formula for the quadratic form `(stepContraction H η a b *ᵥ x)ᵀ H (...)`. -/
theorem quadForm_stepContraction_eq_sum {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (η : ℕ → ℝ) (a b : ℕ) (x : Fin d → ℝ) :
    (stepContraction H η a b *ᵥ x) ⬝ᵥ (H *ᵥ (stepContraction H η a b *ᵥ x)) =
      ∑ j : Fin d, hH.eigenvalues j * ((hH.eigenvectorBasis j).ofLp ⬝ᵥ x) ^ 2 *
        (∏ k ∈ Finset.Ico a b, (1 - η k * hH.eigenvalues j)) ^ 2 := by
  rw [quadForm_eq_sum_eigenvalues hH]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    herm_transpose_eq (stepContraction_isHermitian hH η a b),
    stepContraction_mulVec_eigenvectorBasis hH η a b j, smul_dotProduct, smul_eq_mul]; ring

/-- Spectral trace formula for `((stepContraction H η a b)ᵀ * H * stepContraction H η a b * H)`. -/
theorem trace_stepContraction_sq_eq_sum {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (η : ℕ → ℝ) (a b : ℕ) :
    ((stepContraction H η a b)ᵀ * H * stepContraction H η a b * H).trace =
      ∑ j : Fin d, hH.eigenvalues j ^ 2 *
        (∏ k ∈ Finset.Ico a b, (1 - η k * hH.eigenvalues j)) ^ 2 := by
  rw [herm_transpose_eq (stepContraction_isHermitian hH η a b),
    stepContraction_eq_conjStarAlgAut_diagonal hH η a b]
  have hHspec : H = Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) hH.eigenvectorUnitary
      (Matrix.diagonal hH.eigenvalues) := by simpa using hH.spectral_theorem
  conv_lhs => arg 1; arg 1; arg 1; arg 2; rw [hHspec]
  conv_lhs => arg 1; arg 2; rw [hHspec]
  simp only [← map_mul, Matrix.diagonal_mul_diagonal]
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2, Matrix.one_mul, Matrix.trace_diagonal]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic form of a diagonal matrix `Matrix.diagonal lam`. -/
theorem quadForm_diagonal {d : ℕ} (lam x : Fin d → ℝ) :
    x ⬝ᵥ (Matrix.diagonal lam *ᵥ x) = ∑ j : Fin d, lam j * (x j) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Contraction matrix for a diagonal Hessian `Matrix.diagonal lam`. -/
theorem stepContraction_diagonal {d : ℕ} (lam : Fin d → ℝ) (η : ℕ → ℝ) (a b : ℕ) :
    stepContraction (Matrix.diagonal lam) η a b =
      Matrix.diagonal (fun j ↦ ∏ k ∈ Finset.Ico a b, (1 - η k * lam j)) := by
  by_cases hab : a ≤ b
  · induction b, hab using Nat.le_induction with
    | base => simp [Matrix.diagonal_one]
    | succ b hab ih =>
      rw [stepContraction_succ_right _ _ hab, ih,
        show 1 - η b • Matrix.diagonal lam = Matrix.diagonal fun j ↦ 1 - η b * lam j by
          ext i j; by_cases hij : i = j <;> simp [hij],
        Matrix.diagonal_mul_diagonal]
      congr 1; ext j; rw [Finset.prod_Ico_succ_top hab]
  · simp [stepContraction_empty _ η (le_of_not_ge hab),
      Finset.Ico_eq_empty_of_le (le_of_not_ge hab), Matrix.diagonal_one]

/-- Diagonal-matrix version of `quadForm_stepContraction_eq_sum` without basis reindexing. -/
theorem quadForm_stepContraction_diagonal {d : ℕ} (lam : Fin d → ℝ) (η : ℕ → ℝ)
    (a b : ℕ) (x : Fin d → ℝ) :
    (stepContraction (Matrix.diagonal lam) η a b *ᵥ x) ⬝ᵥ
        (Matrix.diagonal lam *ᵥ (stepContraction (Matrix.diagonal lam) η a b *ᵥ x)) =
      ∑ j : Fin d, lam j * (x j) ^ 2 * (∏ k ∈ Finset.Ico a b, (1 - η k * lam j)) ^ 2 := by
  rw [stepContraction_diagonal, quadForm_diagonal]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mulVec_diagonal]; ring

end StepContraction

/-! ### Loewner trace monotonicity -/

section TraceMonotonicity

open scoped MatrixOrder in
private lemma trace_sqrt_conj_nonneg {d : ℕ} {D C : Matrix (Fin d) (Fin d) ℝ}
    (hD : D.PosSemidef) (hC : C.PosSemidef) : 0 ≤ (C * D).trace := by
  have hpsd := hD.conjTranspose_mul_mul_same (CFC.sqrt C)
  rw [(Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).1.eq] at hpsd
  rw [Matrix.trace_mul_comm C D, ← hC.trace_sqrt_mul_mul_sqrt D]
  exact hpsd.trace_nonneg

/-- Loewner trace monotonicity `(C * A).trace ≤ (C * B).trace` from `(B - A).PosSemidef`. -/
theorem trace_mul_le_of_posSemidef_sub {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℝ}
    (hBA : (B - A).PosSemidef) (hC : C.PosSemidef) : (C * A).trace ≤ (C * B).trace :=
  sub_nonneg.mp <| by rw [← Matrix.trace_sub, ← Matrix.mul_sub]; exact trace_sqrt_conj_nonneg hBA hC

/-- Congruence Loewner trace monotonicity `(Mᵀ * A * M).trace ≤ (Mᵀ * B * M).trace`. -/
theorem trace_transpose_mul_le {d m : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hBA : (B - A).PosSemidef) (M : Matrix (Fin d) (Fin m) ℝ) :
    (Mᵀ * A * M).trace ≤ (Mᵀ * B * M).trace :=
  sub_nonneg.mp <| by
    rw [← Matrix.trace_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hBA.conjTranspose_mul_mul_same M : (Mᵀ * (B - A) * M).PosSemidef).trace_nonneg

end TraceMonotonicity

/-! ### Pathwise recursion and L² independence -/

section PathwiseAndL2

open MeasureTheory ProbabilityTheory

private lemma integrable_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  rw [show (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i from funext fun _ ↦ by simp]
  exact Finset.sum_induction f (fun g ↦ Integrable g P) (fun _ _ ha hb ↦ ha.add hb)
    (integrable_zero _ _ _) hf

private lemma integral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (by simp)) (integrable_finset_sum' P s f fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  rw [show (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i from funext fun _ ↦ by simp]
  exact Finset.sum_induction f (fun g ↦ MemLp g 2 P) (fun _ _ ha hb ↦ ha.add hb) MemLp.zero hf

/-- One-step pathwise recursion for `sgdIterate` around `w_star` with `H *ᵥ w_star = b`. -/
theorem sgdIterate_succ_sub_eq {d : ℕ} (H_samp : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : ℕ → Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ) (b w_star : Fin d → ℝ)
    (hw : H *ᵥ w_star = b) (η : ℕ → ℝ) (w₀ : Fin d → ℝ) (t : ℕ) :
    sgdIterate H_samp b_samp η w₀ (t + 1) - w_star =
      (1 - η t • H) *ᵥ (sgdIterate H_samp b_samp η w₀ t - w_star) +
        η t • noiseVec H b (H_samp t) (b_samp t) (sgdIterate H_samp b_samp η w₀ t) := by
  rw [sgdIterate_succ, noiseVec_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.mulVec_sub, hw]
  ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Multi-step pathwise error expansion (`eq:rec`, `main.tex:2045`). -/
theorem sgdIterate_sub_eq {d : ℕ} (H_samp : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : ℕ → Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ) (b w_star : Fin d → ℝ)
    (hw : H *ᵥ w_star = b) (η : ℕ → ℝ) (w₀ : Fin d → ℝ) (t : ℕ) :
    sgdIterate H_samp b_samp η w₀ (t + 1) - w_star =
      stepContraction H η 0 (t + 1) *ᵥ (w₀ - w_star) +
        ∑ τ ∈ Finset.range (t + 1), η τ • (stepContraction H η (τ + 1) (t + 1) *ᵥ
          noiseVec H b (H_samp τ) (b_samp τ) (sgdIterate H_samp b_samp η w₀ τ)) := by
  induction t with
  | zero =>
    rw [sgdIterate_succ_sub_eq H_samp b_samp H b w_star hw η w₀ 0, sgdIterate_zero,
      stepContraction_succ_right H η (Nat.zero_le 0), stepContraction_self, one_mul]; simp
  | succ t ih =>
    rw [sgdIterate_succ_sub_eq H_samp b_samp H b w_star hw η w₀ (t + 1), ih, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, (commute_one_sub_smul_stepContraction H η (η (t + 1)) 0 (t + 1)).eq,
      ← stepContraction_succ_right H η (Nat.zero_le (t + 1)), Matrix.mulVec_sum, add_assoc]
    conv_rhs => rw [Finset.sum_range_succ, stepContraction_self, Matrix.one_mulVec]
    congr 2; exact Finset.sum_congr rfl fun τ hτ ↦ by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        (commute_one_sub_smul_stepContraction H η (η (t + 1)) (τ + 1) (t + 1)).eq,
        ← stepContraction_succ_right H η (Nat.succ_le_of_lt (Finset.mem_range.mp hτ))]

private lemma memLp_mul_of_indep {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hind : Indep m₁ m₂ P) {f g : Ω → ℝ}
    (hf_m : @Measurable Ω ℝ m₁ inferInstance f) (hg_m : @Measurable Ω ℝ m₂ inferInstance g)
    (hf_L2 : MemLp f 2 P) (hg_L2 : MemLp g 2 P) : MemLp (fun ω ↦ f ω * g ω) 2 P := by
  have hfm : @Measurable Ω ℝ mΩ inferInstance f := hf_m.mono (ma' := mΩ) hm₁ le_rfl
  have hgm : @Measurable Ω ℝ mΩ inferInstance g := hg_m.mono (ma' := mΩ) hm₂ le_rfl
  refine (@memLp_two_iff_integrable_sq Ω mΩ P _ (hfm.mul hgm).aestronglyMeasurable).mpr ?_
  exact ((((IndepFun_iff_Indep f g P).mpr (indep_of_indep_of_le hind
      (measurable_iff_comap_le.mp hf_m) (measurable_iff_comap_le.mp hg_m))).comp
      (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul
    ((memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).mp hf_L2)
    ((memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).mp hg_L2)).congr
    (Filter.Eventually.of_forall fun ω ↦ by simp; ring)

private lemma integral_mul_eq_zero_of_indep_mean_zero {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (hind : Indep m₁ m₂ P) {X Y : Ω → ℝ}
    (hX_m : @Measurable Ω ℝ m₁ inferInstance X) (hY_m : @Measurable Ω ℝ m₂ inferInstance Y)
    (hX_int : Integrable X P) (hY_int : Integrable Y P) (hX_mean : ∫ ω, X ω ∂P = 0) :
    Integrable (fun ω ↦ X ω * Y ω) P ∧ ∫ ω, X ω * Y ω ∂P = 0 := by
  have hXY := (IndepFun_iff_Indep X Y P).mpr
    (indep_of_indep_of_le hind (measurable_iff_comap_le.mp hX_m) (measurable_iff_comap_le.mp hY_m))
  refine ⟨hXY.integrable_mul hX_int hY_int, ?_⟩
  rw [hXY.integral_fun_mul_eq_mul_integral (hX_m.mono (ma' := mΩ) hm₁ le_rfl).aestronglyMeasurable
    (hY_m.mono (ma' := mΩ) hm₂ le_rfl).aestronglyMeasurable]
  change (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P) = 0; rw [hX_mean, zero_mul]

section PrivateL2
variable {Ω : Type*} {d : ℕ}
  (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ) (b_samp : Ω → ℕ → Fin d → ℝ)

@[instance_reducible] private def sampleStepMS (t : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω ↦ (H_samp ω t, b_samp ω t)) inferInstance

@[instance_reducible] private def sampleFilt (t : ℕ) : MeasurableSpace Ω :=
  ⨆ s ∈ Set.Iio t, sampleStepMS H_samp b_samp s

private lemma sampleFilt_mono : Monotone (sampleFilt H_samp b_samp) := fun _ _ hst ↦ iSup₂_le
  fun u hu ↦ le_iSup₂_of_le (f := fun s _ ↦ sampleStepMS H_samp b_samp s) u
    (lt_of_lt_of_le hu hst) le_rfl

private lemma step_le_sampleFilt_succ (t : ℕ) :
    sampleStepMS H_samp b_samp t ≤ sampleFilt H_samp b_samp (t + 1) :=
  le_iSup₂_of_le (f := fun s _ ↦ sampleStepMS H_samp b_samp s) t (Nat.lt_succ_self t) le_rfl

private lemma measurable_H_entry_at (t : ℕ) (i j : Fin d) :
    @Measurable Ω ℝ (sampleStepMS H_samp b_samp t) inferInstance (fun ω ↦ H_samp ω t i j) :=
  ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst).comp
    (measurable_iff_comap_le.2 le_rfl)

private lemma measurable_b_entry_at (t : ℕ) (i : Fin d) :
    @Measurable Ω ℝ (sampleStepMS H_samp b_samp t) inferInstance (fun ω ↦ b_samp ω t i) :=
  ((measurable_pi_apply (X := fun _ : Fin d ↦ ℝ) i).comp measurable_snd).comp
    (measurable_iff_comap_le.2 (le_rfl : sampleStepMS H_samp b_samp t ≤ _))

section WithProb
variable [mΩ : MeasurableSpace Ω] (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
  (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
include hHm hbm

private lemma sampleStepMS_le (t : ℕ) : sampleStepMS H_samp b_samp t ≤ mΩ :=
  measurable_iff_comap_le.mp
    ((Measurable.of_eval_matrix _ (hHm t)).prodMk (Measurable.of_eval (hbm t)))

private lemma sampleFilt_le (t : ℕ) : sampleFilt H_samp b_samp t ≤ mΩ :=
  iSup₂_le fun s _ ↦ sampleStepMS_le H_samp b_samp hHm hbm s

variable (P : Measure Ω) (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
  (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
  (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P)
include P hindep

private lemma indep_step_sampleFilt (t : ℕ) :
    Indep (sampleStepMS H_samp b_samp t) (sampleFilt H_samp b_samp t) P := by
  simpa [sampleFilt] using indep_iSup_of_disjoint (sampleStepMS_le H_samp b_samp hHm hbm)
    hindep.iIndep (Set.disjoint_singleton_left.mpr (Set.notMem_Iio.mpr le_rfl))

include hHL2 in
private lemma sampleMatMul_measurable_and_memLp (t : ℕ) {w : Ω → Fin d → ℝ}
    (hw_m : ∀ k, @Measurable Ω ℝ (sampleFilt H_samp b_samp t) inferInstance (fun ω ↦ w ω k))
    (hw_L2 : ∀ k, MemLp (fun ω ↦ w ω k) 2 P) (j : Fin d) :
    @Measurable Ω ℝ (sampleFilt H_samp b_samp (t + 1)) inferInstance
      (fun ω ↦ (H_samp ω t *ᵥ w ω) j) ∧ MemLp (fun ω ↦ (H_samp ω t *ᵥ w ω) j) 2 P := by
  rw [show (fun ω ↦ (H_samp ω t *ᵥ w ω) j) = fun ω ↦ ∑ k : Fin d, H_samp ω t j k * w ω k by
    ext ω; simp [Matrix.mulVec, dotProduct]]
  refine ⟨Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_H_entry_at H_samp b_samp t j k).mono
        (step_le_sampleFilt_succ H_samp b_samp t) le_rfl).mul
      ((hw_m k).mono (sampleFilt_mono H_samp b_samp (Nat.le_succ t)) le_rfl),
    memLp_finset_sum_real Finset.univ _ fun k _ ↦ memLp_mul_of_indep _ _
      (sampleStepMS_le H_samp b_samp hHm hbm t) (sampleFilt_le H_samp b_samp hHm hbm t)
      (indep_step_sampleFilt H_samp b_samp hHm hbm P hindep t)
      (measurable_H_entry_at H_samp b_samp t j k) (hw_m k) (hHL2 t j k) (hw_L2 k)⟩

variable [IsProbabilityMeasure P]
include hHL2 hbL2

private lemma sgdIterate_measurable_and_memLp (η : ℕ → ℝ) (w₀ : Fin d → ℝ) (t : ℕ) :
    ∀ j, @Measurable Ω ℝ (sampleFilt H_samp b_samp t) inferInstance
        (fun ω ↦ sgdIterate (H_samp ω) (b_samp ω) η w₀ t j) ∧
      MemLp (fun ω ↦ sgdIterate (H_samp ω) (b_samp ω) η w₀ t j) 2 P := by
  induction t with
  | zero => intro j; simp only [sgdIterate_zero]; exact ⟨measurable_const, memLp_const (w₀ j)⟩
  | succ t ih =>
    intro j; let w ω := sgdIterate (H_samp ω) (b_samp ω) η w₀ t
    have hmul := sampleMatMul_measurable_and_memLp H_samp b_samp hHm hbm P hindep hHL2 t
      (fun k ↦ (ih k).1) (fun k ↦ (ih k).2) j
    rw [show (fun ω ↦ sgdIterate (H_samp ω) (b_samp ω) η w₀ (t + 1) j) = fun ω ↦
        w ω j - η t * ((H_samp ω t *ᵥ w ω) j - b_samp ω t j) by ext ω; simp [w, sgdIterate_succ]]
    exact ⟨((ih j).1.mono (sampleFilt_mono H_samp b_samp (Nat.le_succ t)) le_rfl).sub
      (measurable_const.mul (hmul.1.sub ((measurable_b_entry_at H_samp b_samp t j).mono
        (step_le_sampleFilt_succ H_samp b_samp t) le_rfl))),
      (ih j).2.sub ((hmul.2.sub (hbL2 t j)).const_mul (η t))⟩

private lemma noiseVec_measurable_and_memLp (η : ℕ → ℝ) (w₀ : Fin d → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (τ : ℕ) (j : Fin d) :
    @Measurable Ω ℝ (sampleFilt H_samp b_samp (τ + 1)) inferInstance
      (fun ω ↦ noiseVec H b (H_samp ω τ) (b_samp ω τ)
        (sgdIterate (H_samp ω) (b_samp ω) η w₀ τ) j) ∧
    MemLp (fun ω ↦ noiseVec H b (H_samp ω τ) (b_samp ω τ)
        (sgdIterate (H_samp ω) (b_samp ω) η w₀ τ) j) 2 P := by
  let w ω := sgdIterate (H_samp ω) (b_samp ω) η w₀ τ
  have hw := sgdIterate_measurable_and_memLp H_samp b_samp hHm hbm P hindep hHL2 hbL2 η w₀ τ
  have hmul := sampleMatMul_measurable_and_memLp H_samp b_samp hHm hbm P hindep hHL2 τ
    (fun k ↦ (hw k).1) (fun k ↦ (hw k).2) j
  rw [show (fun ω ↦ noiseVec H b (H_samp ω τ) (b_samp ω τ) (w ω) j) = fun ω ↦
      ((∑ k : Fin d, H j k * w ω k) - b j) - ((H_samp ω τ *ᵥ w ω) j - b_samp ω τ j) by
      ext ω; simp [noiseVec_apply, Matrix.mulVec, dotProduct]]
  exact ⟨((Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul
      ((hw k).1.mono (sampleFilt_mono H_samp b_samp (Nat.le_succ τ)) le_rfl)).sub
      measurable_const).sub (hmul.1.sub ((measurable_b_entry_at H_samp b_samp τ j).mono
      (step_le_sampleFilt_succ H_samp b_samp τ) le_rfl)),
    ((memLp_finset_sum_real Finset.univ (fun k ω ↦ H j k * w ω k)
      (fun k _ ↦ (hw k).2.const_mul (H j k))).sub (memLp_const (b j))).sub
      (hmul.2.sub (hbL2 τ j))⟩

private lemma integral_past_mul_noiseVec_eq_zero (η : ℕ → ℝ) (w₀ : Fin d → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j)
    (hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i) {τ' : ℕ} (g : Ω → ℝ)
    (hg_m : @Measurable Ω ℝ (sampleFilt H_samp b_samp τ') inferInstance g)
    (hg_L2 : MemLp g 2 P) (j : Fin d) :
    ∫ ω, g ω * noiseVec H b (H_samp ω τ') (b_samp ω τ')
      (sgdIterate (H_samp ω) (b_samp ω) η w₀ τ') j ∂P = 0 := by
  let w ω := sgdIterate (H_samp ω) (b_samp ω) η w₀ τ'
  have hw := sgdIterate_measurable_and_memLp H_samp b_samp hHm hbm P hindep hHL2 hbL2 η w₀ τ'
  have hm_le := sampleStepMS_le H_samp b_samp hHm hbm τ'
  have hf_le := sampleFilt_le H_samp b_samp hHm hbm τ'
  have hind := indep_step_sampleFilt H_samp b_samp hHm hbm P hindep τ'
  have hHi (k) := (hHL2 τ' j k).integrable one_le_two
  have hbi := (hbL2 τ' j).integrable one_le_two
  rw [show (fun ω ↦ g ω * noiseVec H b (H_samp ω τ') (b_samp ω τ') (w ω) j) = fun ω ↦
      (∑ k : Fin d, (H j k - H_samp ω τ' j k) * (g ω * w ω k)) -
        (b j - b_samp ω τ' j) * g ω from funext fun ω ↦ by
    simp only [w, noiseVec_apply, Matrix.mulVec, dotProduct, Pi.sub_apply]
    rw [mul_sub, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, sub_sub_sub_comm,
      ← Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun k _ ↦ by ring) (by ring)]
  have h1 (k : Fin d) := integral_mul_eq_zero_of_indep_mean_zero _ _ hm_le hf_le hind
    (X := fun ω ↦ H j k - H_samp ω τ' j k) (Y := fun ω ↦ g ω * w ω k)
    (measurable_const.sub (measurable_H_entry_at H_samp b_samp τ' j k)) (hg_m.mul (hw k).1)
    ((integrable_const _).sub (hHi k)) (memLp_one_iff_integrable.mp (hg_L2.mul (hw k).2))
    (by rw [integral_sub (integrable_const _) (hHi k), integral_const, hH_mean]; simp)
  have h2 := integral_mul_eq_zero_of_indep_mean_zero _ _ hm_le hf_le hind
    (X := fun ω ↦ b j - b_samp ω τ' j) (Y := g)
    (measurable_const.sub (measurable_b_entry_at H_samp b_samp τ' j)) hg_m
    ((integrable_const _).sub hbi) (hg_L2.integrable one_le_two)
    (by rw [integral_sub (integrable_const _) hbi, integral_const, hb_mean]; simp)
  rw [integral_sub (integrable_finset_sum' P Finset.univ _ fun k _ ↦ (h1 k).1) h2.1,
    integral_finset_sum' P Finset.univ _ fun k _ ↦ (h1 k).1, h2.2, sub_zero]
  exact Finset.sum_eq_zero fun k _ ↦ (h1 k).2

end WithProb
end PrivateL2

/-- Every coordinate of `sgdIterate` at time `t` lies in `L²(P)`. -/
theorem sgdIterate_memLp_two {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : Ω → ℕ → Fin d → ℝ) (η : ℕ → ℝ) (w₀ : Fin d → ℝ)
    (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P) (t : ℕ) (j : Fin d) :
    MemLp (fun ω ↦ sgdIterate (H_samp ω) (b_samp ω) η w₀ t j) 2 P :=
  (sgdIterate_measurable_and_memLp H_samp b_samp hHm hbm P hindep hHL2 hbL2 η w₀ t j).2

/-- The outer-product noise covariance matrix `noiseCov` is positive semidefinite in `L²(P)`. -/
theorem noiseCov_posSemidef {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (H_samp : Ω → Matrix (Fin d) (Fin d) ℝ) (b_samp : Ω → Fin d → ℝ) (w : Ω → Fin d → ℝ)
    (hnL2 : ∀ j, MemLp (fun ω ↦ noiseVec H b (H_samp ω) (b_samp ω) (w ω) j) 2 P) :
    (noiseCov P H b H_samp b_samp w).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (noiseCov_isHermitian _ _ _ _ _ _) fun x ↦ ?_
  simp only [star_trivial]
  let n ω := noiseVec H b (H_samp ω) (b_samp ω) (w ω)
  have hint (i j : Fin d) : Integrable (fun ω ↦ x i * (n ω i * n ω j * x j)) P := by
    simpa [n, mul_assoc] using
      ((memLp_one_iff_integrable.mp ((hnL2 i).mul (hnL2 j))).mul_const _).const_mul _
  suffices x ⬝ᵥ (noiseCov P H b H_samp b_samp w *ᵥ x) = ∫ ω, (x ⬝ᵥ n ω) ^ 2 ∂P from
    this ▸ integral_nonneg fun _ ↦ sq_nonneg _
  trans ∑ i : Fin d, ∑ j : Fin d, ∫ ω, x i * (n ω i * n ω j * x j) ∂P
  · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, noiseCov_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [← integral_mul_const, ← integral_const_mul]
  simp_rw [← integral_finset_sum' P Finset.univ _ fun j _ ↦ hint _ j]
  rw [← integral_finset_sum' P Finset.univ _ fun i _ ↦
    integrable_finset_sum' P Finset.univ _ fun j _ ↦ hint i j]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

section PublicNoise

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
  (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ) (b_samp : Ω → ℕ → Fin d → ℝ)
  (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (η : ℕ → ℝ) (w₀ : Fin d → ℝ)
  (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
  (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
  (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
  (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
  (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P)
include hindep hHm hbm hHL2 hbL2

/-- Every coordinate of the SGD noise vector at step `τ` lies in `L²(P)`. -/
theorem noiseVec_memLp_two (τ : ℕ) (j : Fin d) :
    MemLp (fun ω ↦ noiseVec H b (H_samp ω τ) (b_samp ω τ)
        (sgdIterate (H_samp ω) (b_samp ω) η w₀ τ) j) 2 P :=
  (noiseVec_measurable_and_memLp H_samp b_samp hHm hbm P hindep hHL2 hbL2 η w₀ H b τ j).2

section MeanZero

variable (hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j)
  (hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i)
include hH_mean hb_mean

/-- Mean-zero property `𝔼[n_t] = 0` of the SGD noise vector. -/
theorem integral_noiseVec_eq_zero (t : ℕ) (j : Fin d) :
    ∫ ω, noiseVec H b (H_samp ω t) (b_samp ω t)
      (sgdIterate (H_samp ω) (b_samp ω) η w₀ t) j ∂P = 0 := by
  simpa using integral_past_mul_noiseVec_eq_zero H_samp b_samp hHm hbm P hindep hHL2 hbL2 η w₀
    H b hH_mean hb_mean (fun _ ↦ (1 : ℝ)) measurable_const (memLp_const 1) j

/-- Orthogonality of noise coordinates at distinct steps `τ < τ'`: `𝔼[n_τ i * n_{τ'} j] = 0`. -/
theorem integral_noiseVec_mul_eq_zero {τ τ' : ℕ} (hτ : τ < τ') (i j : Fin d) :
    ∫ ω, noiseVec H b (H_samp ω τ) (b_samp ω τ)
        (sgdIterate (H_samp ω) (b_samp ω) η w₀ τ) i *
      noiseVec H b (H_samp ω τ') (b_samp ω τ')
        (sgdIterate (H_samp ω) (b_samp ω) η w₀ τ') j ∂P = 0 := by
  have hn := noiseVec_measurable_and_memLp H_samp b_samp hHm hbm P hindep hHL2 hbL2 η w₀ H b τ i
  exact integral_past_mul_noiseVec_eq_zero H_samp b_samp hHm hbm P hindep hHL2 hbL2 η w₀ H b
    hH_mean hb_mean _ (hn.1.mono (sampleFilt_mono H_samp b_samp hτ) le_rfl) hn.2 j

/-- Off-diagonal quadratic noise expectation vanishes for all `τ ≠ τ'` and any `M`. -/
theorem integral_noiseVec_quad_offdiag_eq_zero (M : Matrix (Fin d) (Fin d) ℝ)
    {τ τ' : ℕ} (hne : τ ≠ τ') :
    ∫ ω, noiseVec H b (H_samp ω τ) (b_samp ω τ)
        (sgdIterate (H_samp ω) (b_samp ω) η w₀ τ) ⬝ᵥ
      (M *ᵥ noiseVec H b (H_samp ω τ') (b_samp ω τ')
        (sgdIterate (H_samp ω) (b_samp ω) η w₀ τ')) ∂P = 0 := by
  let n ω s := noiseVec H b (H_samp ω s) (b_samp ω s) (sgdIterate (H_samp ω) (b_samp ω) η w₀ s)
  have hnL2 := noiseVec_memLp_two P H_samp b_samp H b η w₀ hindep hHm hbm hHL2 hbL2
  have hint (i j : Fin d) : Integrable (fun ω ↦ M i j * (n ω τ i * n ω τ' j)) P :=
    (memLp_one_iff_integrable.mp ((hnL2 τ i).mul (hnL2 τ' j))).const_mul (M i j)
  have hzero (i j : Fin d) : ∫ ω, n ω τ i * n ω τ' j ∂P = 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact integral_noiseVec_mul_eq_zero P H_samp b_samp H b η w₀
        hindep hHm hbm hHL2 hbL2 hH_mean hb_mean hlt i j
    · rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)]
      exact integral_noiseVec_mul_eq_zero P H_samp b_samp H b η w₀
        hindep hHm hbm hHL2 hbL2 hH_mean hb_mean hgt j i
  change ∫ ω, n ω τ ⬝ᵥ (M *ᵥ n ω τ') ∂P = 0
  simp_rw [quad_dot_mulVec_eq_sum]
  rw [integral_finset_sum' P _ _ fun i _ ↦ integrable_finset_sum' P _ _ fun j _ ↦ hint i j]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [integral_finset_sum' P _ _ fun j _ ↦ hint i j]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hzero i j, mul_zero]

end MeanZero
end PublicNoise
end PathwiseAndL2

/-! ### Bias-variance decomposition, variance bound, and bias bound -/

section DecompVarBias

open MeasureTheory

/-- Stochastic quadratic error bias-variance decomposition. -/
theorem expected_quadraticError_decomp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    {b w_star : Fin d → ℝ} (hw : H *ᵥ w_star = b) (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : Ω → ℕ → Fin d → ℝ) (η : ℕ → ℝ) (w₀ : Fin d → ℝ)
    (hindep : ProbabilityTheory.iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P)
    (hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j)
    (hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i) (T : ℕ) :
    ∫ ω, (sgdIterate (H_samp ω) (b_samp ω) η w₀ (T + 1) - w_star) ⬝ᵥ
        (H *ᵥ (sgdIterate (H_samp ω) (b_samp ω) η w₀ (T + 1) - w_star)) ∂P =
      (stepContraction H η 0 (T + 1) *ᵥ (w₀ - w_star)) ⬝ᵥ
        (H *ᵥ (stepContraction H η 0 (T + 1) *ᵥ (w₀ - w_star))) +
      ∑ τ ∈ Finset.range (T + 1), η τ ^ 2 *
        ∫ ω, (stepContraction H η (τ + 1) (T + 1) *ᵥ
            noiseVec H b (H_samp ω τ) (b_samp ω τ)
              (sgdIterate (H_samp ω) (b_samp ω) η w₀ τ)) ⬝ᵥ
          (H *ᵥ (stepContraction H η (τ + 1) (T + 1) *ᵥ
            noiseVec H b (H_samp ω τ) (b_samp ω τ)
              (sgdIterate (H_samp ω) (b_samp ω) η w₀ τ))) ∂P := by
  let v₀ := stepContraction H η 0 (T + 1) *ᵥ (w₀ - w_star)
  let n ω τ := noiseVec H b (H_samp ω τ) (b_samp ω τ) (sgdIterate (H_samp ω) (b_samp ω) η w₀ τ)
  let u ω τ := η τ • (stepContraction H η (τ + 1) (T + 1) *ᵥ n ω τ)
  have hnL2 := noiseVec_memLp_two P H_samp b_samp H b η w₀ hindep hHm hbm hHL2 hbL2
  have hcross_eq (τ ω) : v₀ ⬝ᵥ (H *ᵥ u ω τ) = ∑ j : Fin d,
      (η τ * ((H * stepContraction H η (τ + 1) (T + 1))ᵀ *ᵥ v₀) j) * n ω τ j := by
    simp only [u, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcross_int (τ) : Integrable (fun ω ↦ v₀ ⬝ᵥ (H *ᵥ u ω τ)) P := by
    simp_rw [hcross_eq τ]
    exact integrable_finset_sum' P _ _ fun j _ ↦ ((hnL2 τ j).integrable one_le_two).const_mul _
  have hquad_eq (τ τ' ω) : u ω τ ⬝ᵥ (H *ᵥ u ω τ') = (η τ * η τ') * (n ω τ ⬝ᵥ
      (((stepContraction H η (τ + 1) (T + 1))ᵀ * H *
        stepContraction H η (τ' + 1) (T + 1)) *ᵥ n ω τ')) := by
    simp only [u, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [mulVec_dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; ring
  have hquad_int (τ τ') : Integrable (fun ω ↦ u ω τ ⬝ᵥ (H *ᵥ u ω τ')) P := by
    simp_rw [hquad_eq τ τ', quad_dot_mulVec_eq_sum]
    exact (integrable_finset_sum' P _ _ fun i _ ↦ integrable_finset_sum' P _ _ fun j _ ↦
      (memLp_one_iff_integrable.mp ((hnL2 τ i).mul (hnL2 τ' j))).const_mul _).const_mul _
  have hexpand (ω) : (sgdIterate (H_samp ω) (b_samp ω) η w₀ (T + 1) - w_star) ⬝ᵥ
        (H *ᵥ (sgdIterate (H_samp ω) (b_samp ω) η w₀ (T + 1) - w_star)) =
      v₀ ⬝ᵥ (H *ᵥ v₀) + (2 * (∑ τ ∈ Finset.range (T + 1), v₀ ⬝ᵥ (H *ᵥ u ω τ)) +
        ∑ τ ∈ Finset.range (T + 1), ∑ τ' ∈ Finset.range (T + 1), u ω τ ⬝ᵥ (H *ᵥ u ω τ')) := by
    rw [sgdIterate_sub_eq (H_samp ω) (b_samp ω) H b w_star hw η w₀ T]
    change (v₀ + ∑ τ ∈ Finset.range (T + 1), u ω τ) ⬝ᵥ
      (H *ᵥ (v₀ + ∑ τ ∈ Finset.range (T + 1), u ω τ)) = _
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dot_mulVec_symm hH (∑ τ ∈ Finset.range (T + 1), u ω τ) v₀, Matrix.mulVec_sum,
      dotProduct_sum, sum_dotProduct]; simp_rw [dotProduct_sum]; ring
  have hint_c :=
    (integrable_finset_sum' P (Finset.range (T + 1)) _ fun τ _ ↦ hcross_int τ).const_mul 2
  have hqr (τ) := integrable_finset_sum' P (Finset.range (T + 1)) _ fun τ' _ ↦ hquad_int τ τ'
  have hint_q := integrable_finset_sum' P (Finset.range (T + 1)) _ fun τ _ ↦ hqr τ
  have hcross_zero : ∫ ω, 2 * ∑ τ ∈ Finset.range (T + 1), v₀ ⬝ᵥ (H *ᵥ u ω τ) ∂P = 0 := by
    rw [integral_const_mul, integral_finset_sum' P _ _ fun τ _ ↦ hcross_int τ]
    refine mul_eq_zero_of_right 2 (Finset.sum_eq_zero fun τ _ ↦ ?_)
    simp_rw [hcross_eq τ]
    rw [integral_finset_sum' P _ _ fun j _ ↦ ((hnL2 τ j).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, integral_noiseVec_eq_zero P
      H_samp b_samp H b η w₀ hindep hHm hbm hHL2 hbL2 hH_mean hb_mean τ j, mul_zero]
  simp_rw [hexpand]
  rw [integral_add (f := fun _ ↦ v₀ ⬝ᵥ (H *ᵥ v₀)) (g := fun ω ↦ 2 * ∑ τ ∈ Finset.range (T + 1),
      v₀ ⬝ᵥ (H *ᵥ u ω τ) + ∑ τ ∈ Finset.range (T + 1), ∑ τ' ∈ Finset.range (T + 1),
      u ω τ ⬝ᵥ (H *ᵥ u ω τ')) (integrable_const _) (hint_c.add hint_q),
    integral_add hint_c hint_q, integral_const, smul_eq_mul, probReal_univ, one_mul,
    hcross_zero, zero_add, integral_finset_sum' P _ _ fun τ _ ↦ hqr τ]
  refine congrArg (v₀ ⬝ᵥ (H *ᵥ v₀) + ·) (Finset.sum_congr rfl fun τ hτ ↦ ?_)
  rw [integral_finset_sum' P _ _ fun τ' _ ↦ hquad_int τ τ',
    Finset.sum_eq_single τ (fun τ' _ hne ↦ by
      simp_rw [hquad_eq τ τ', integral_const_mul]
      rw [integral_noiseVec_quad_offdiag_eq_zero P H_samp b_samp H b η w₀
        hindep hHm hbm hHL2 hbL2 hH_mean hb_mean _ hne.symm, mul_zero]) (absurd hτ),
    ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    simp only [u, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring)

/-- Variance term bound under Loewner noise covariance domination. -/
theorem varianceTerm_le_of_noiseCov_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) (b : Fin d → ℝ)
    (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ) (b_samp : Ω → ℕ → Fin d → ℝ)
    (w : Ω → ℕ → Fin d → ℝ) (η : ℕ → ℝ) (σ : ℝ) (T : ℕ)
    (hnL2 : ∀ τ ≤ T, ∀ j, MemLp (fun ω ↦ noiseVec H b (H_samp ω τ) (b_samp ω τ) (w ω τ) j) 2 P)
    (hvar : ∀ τ ≤ T, (σ ^ 2 • H - noiseCov P H b (fun ω ↦ H_samp ω τ)
      (fun ω ↦ b_samp ω τ) (fun ω ↦ w ω τ)).PosSemidef) :
    ∑ τ ∈ Finset.range (T + 1), η τ ^ 2 *
        ∫ ω, (stepContraction H η (τ + 1) (T + 1) *ᵥ
            noiseVec H b (H_samp ω τ) (b_samp ω τ) (w ω τ)) ⬝ᵥ
          (H *ᵥ (stepContraction H η (τ + 1) (T + 1) *ᵥ
            noiseVec H b (H_samp ω τ) (b_samp ω τ) (w ω τ))) ∂P ≤
      σ ^ 2 * ∑ j : Fin d, hH.eigenvalues j ^ 2 *
        ∑ k ∈ Finset.range (T + 1), η k ^ 2 *
          (∏ i ∈ Finset.Ico (k + 1) (T + 1), (1 - η i * hH.eigenvalues j)) ^ 2 := by
  let n ω τ := noiseVec H b (H_samp ω τ) (b_samp ω τ) (w ω τ)
  have hterm : ∀ τ ∈ Finset.range (T + 1),
      ∫ ω, (stepContraction H η (τ + 1) (T + 1) *ᵥ n ω τ) ⬝ᵥ
        (H *ᵥ (stepContraction H η (τ + 1) (T + 1) *ᵥ n ω τ)) ∂P ≤
      σ ^ 2 * ((stepContraction H η (τ + 1) (T + 1))ᵀ * H *
        stepContraction H η (τ + 1) (T + 1) * H).trace := fun τ hτ ↦ by
    have hτle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hτ)
    let Pτ := stepContraction H η (τ + 1) (T + 1); let M := Pτᵀ * H * Pτ
    let cov := noiseCov P H b (fun ω ↦ H_samp ω τ) (fun ω ↦ b_samp ω τ) (fun ω ↦ w ω τ)
    have hcov_psd := noiseCov_posSemidef P H b _ _ _ (hnL2 τ hτle)
    have hint (i j : Fin d) : Integrable (fun ω ↦ M i j * (n ω τ i * n ω τ j)) P :=
      (memLp_one_iff_integrable.mp ((hnL2 τ hτle i).mul (hnL2 τ hτle j))).const_mul (M i j)
    have hquad_tr : ∫ ω, (Pτ *ᵥ n ω τ) ⬝ᵥ (H *ᵥ (Pτ *ᵥ n ω τ)) ∂P = (M * cov).trace := by
      simp_rw [mulVec_dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        quad_dot_mulVec_eq_sum]
      rw [integral_finset_sum' P _ _ fun i _ ↦ integrable_finset_sum' P _ _ fun j _ ↦ hint i j]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, cov, noiseCov_apply]
      refine Finset.sum_congr rfl fun i _ ↦ (integral_finset_sum' P _ _ fun j _ ↦
        hint i j).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [integral_const_mul]; congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
    rw [hquad_tr]
    by_cases hσ : σ = 0
    · subst hσ
      have hcov0 : cov = 0 := (Matrix.PosSemidef.trace_eq_zero_iff hcov_psd).mp (le_antisymm
        (by simpa using (by simpa using hvar τ hτle : (-cov).PosSemidef).trace_nonneg)
        hcov_psd.trace_nonneg)
      simp [hcov0]
    · have hσpos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
      have hH_psd : H.PosSemidef := by simpa [smul_smul, inv_mul_cancel₀ hσpos.ne',
        sub_add_cancel] using ((hvar τ hτle).add hcov_psd).smul (inv_pos.mpr hσpos).le
      have hM_psd : M.PosSemidef := by simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial]
        using hH_psd.conjTranspose_mul_mul_same Pτ
      simpa [M, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_assoc] using
        trace_mul_le_of_posSemidef_sub (hvar τ hτle) hM_psd
  refine (Finset.sum_le_sum fun τ hτ ↦
    mul_le_mul_of_nonneg_left (hterm τ hτ) (sq_nonneg _)).trans_eq ?_
  simp_rw [trace_stepContraction_sq_eq_sum hH, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Repaired exponential bias decay bound under the step-size bound `0 ≤ η k ≤ 1 / L`. -/
theorem biasTerm_le {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    {μ L : ℝ} (hμ : ∀ j, hH.eigenvalues j ≠ 0 → μ ≤ hH.eigenvalues j)
    (hHL : ∀ j, 0 ≤ hH.eigenvalues j ∧ hH.eigenvalues j ≤ L) (hL : 0 < L)
    {η : ℕ → ℝ} {T : ℕ} (hη : ∀ k ≤ T, 0 ≤ η k ∧ η k ≤ 1 / L) (v : Fin d → ℝ) :
    (stepContraction H η 0 (T + 1) *ᵥ v) ⬝ᵥ (H *ᵥ (stepContraction H η 0 (T + 1) *ᵥ v)) ≤
      (v ⬝ᵥ (H *ᵥ v)) * Real.exp (-2 * μ * ∑ k ∈ Finset.range (T + 1), η k) := by
  rw [quadForm_stepContraction_eq_sum hH, quadForm_eq_sum_eigenvalues hH, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj0 : hH.eigenvalues j = 0
  · simp [hj0]
  · have hj_pos : 0 < hH.eigenvalues j := lt_of_le_of_ne (hHL j).1 (Ne.symm hj0)
    have hfac (k) (hk : k ∈ Finset.range (T + 1)) : 0 ≤ 1 - η k * hH.eigenvalues j ∧
        1 - η k * hH.eigenvalues j ≤ Real.exp (-(η k * hH.eigenvalues j)) :=
      ⟨sub_nonneg.mpr <| (mul_le_mul_of_nonneg_right (hη k (Nat.lt_succ_iff.mp
          (Finset.mem_range.mp hk))).2 hj_pos.le).trans ((mul_le_mul_of_nonneg_left
          (hHL j).2 (by positivity)).trans_eq (one_div_mul_cancel hL.ne')),
        by simpa [sub_eq_neg_add] using Real.add_one_le_exp (-(η k * hH.eigenvalues j))⟩
    have hprod_le : ∏ k ∈ Finset.Ico 0 (T + 1), (1 - η k * hH.eigenvalues j) ≤
        Real.exp (-hH.eigenvalues j * ∑ k ∈ Finset.range (T + 1), η k) := by
      rw [Nat.Ico_zero_eq_range]; refine (Finset.prod_le_prod₀ (fun k hk ↦ (hfac k hk).1)
        (fun k hk ↦ (hfac k hk).2)).trans_eq ?_
      rw [← Real.exp_sum]; congr 1; simp only [Finset.sum_neg_distrib, ← Finset.sum_mul]; ring
    have hsq_le : (∏ k ∈ Finset.Ico 0 (T + 1), (1 - η k * hH.eigenvalues j)) ^ 2 ≤
        Real.exp (-2 * hH.eigenvalues j * ∑ k ∈ Finset.range (T + 1), η k) :=
      (sq_le_sq' (le_trans (neg_nonpos.mpr (Real.exp_pos _).le) (by
        rw [Nat.Ico_zero_eq_range]; exact Finset.prod_nonneg fun k hk ↦ (hfac k hk).1))
        hprod_le).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)
    exact mul_le_mul_of_nonneg_left (hsq_le.trans <| Real.exp_le_exp.mpr (by
      nlinarith [hμ j hj0, Finset.sum_nonneg fun k hk ↦
        (hη k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).1]))
      (mul_nonneg hj_pos.le (sq_nonneg _))

/-- Bias decay bound for `H.PosDef` using `hessianMinEig` and `hessianMaxEig`. -/
theorem biasTerm_le_of_posDef {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) {η : ℕ → ℝ} {T : ℕ}
    (hη : ∀ k ≤ T, 0 ≤ η k ∧ η k ≤ 1 / hessianMaxEig hH.1) (v : Fin d → ℝ) :
    (stepContraction H η 0 (T + 1) *ᵥ v) ⬝ᵥ (H *ᵥ (stepContraction H η 0 (T + 1) *ᵥ v)) ≤
      (v ⬝ᵥ (H *ᵥ v)) * Real.exp (-2 * hessianMinEig hH.1 * ∑ k ∈ Finset.range (T + 1), η k) :=
  biasTerm_le hH.1 (fun j _ ↦ hessianMinEig_le_eigenvalues hH.1 j)
    (fun j ↦ ⟨(hH.eigenvalues_pos j).le, eigenvalues_le_hessianMaxEig hH.1 j⟩)
    (hessianMaxEig_pos hH) hη v

/-- Counterexample refuting unguarded `lem:bias` (`H = I_1`, `η _ = 2`, `v _ = 1`, `T = 0`). -/
theorem lem_bias_counterexample :
    ∃ (H : Matrix (Fin 1) (Fin 1) ℝ) (hH : H.IsHermitian) (η : ℕ → ℝ)
      (v : Fin 1 → ℝ) (T : ℕ), (∀ j, 0 < hH.eigenvalues j) ∧
      ¬ ((stepContraction H η 0 (T + 1) *ᵥ v) ⬝ᵥ
          (H *ᵥ (stepContraction H η 0 (T + 1) *ᵥ v)) ≤
        (v ⬝ᵥ (H *ᵥ v)) * Real.exp (-2 * hessianMinEig hH * ∑ k ∈ Finset.range (T + 1), η k)) := by
  let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ 1
  have hH : H.IsHermitian := Matrix.isHermitian_diagonal _
  have heig0 : hH.eigenvalues 0 = 1 := by simpa [H] using hH.trace_eq_sum_eigenvalues.symm
  have hmin : hessianMinEig hH = 1 := by
    simp [hessianMinEig_def, Finset.univ_unique, Fin.default_eq_zero, heig0]
  refine ⟨H, hH, fun _ ↦ 2, fun _ ↦ 1, 0, fun j ↦ by simp [Fin.eq_zero j, heig0], ?_⟩
  rw [quadForm_stepContraction_diagonal, quadForm_diagonal, hmin]
  simp only [Fin.sum_univ_one, Nat.Ico_zero_eq_range]; norm_num

end DecompVarBias

end Papers.arxiv_2110_14109
