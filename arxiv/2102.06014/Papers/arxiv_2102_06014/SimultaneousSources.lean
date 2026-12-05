/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagi Buchatsky and Eran Treister, "Full
   waveform inversion using extended and simultaneous sources", arXiv:2102.06014 (v2),
   https://arxiv.org/abs/2102.06014. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.HansonWright.ComplexHutchinson

import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Simultaneous Sources and Randomized Trace Estimation

This module formalizes Rademacher random probing matrices, multi-vector Rademacher Hutchinson
trace estimation, deterministic Frobenius and weighted Hermitian residual bridges, exact
unbiasedness and `1 / |p|` variance scaling for simultaneous-source FWI estimators under both
Rademacher and real standard Gaussian probes, and the line 243 discrepancy counterexample.

## Main declarations

1. **Rademacher random matrices** (`Papers.arxiv_2102_06014`): `IsRademacherMatrix`,
   `isRademacherMatrix_def`, `isRademacherMatrix_iff`, `IsRademacherMatrix.of_map_eq`,
   `IsRademacherMatrix.iIndepFun`, `IsRademacherMatrix.hasLaw_entry`,
   `IsRademacherMatrix.aemeasurable_entry`, `IsRademacherMatrix.isProbabilityMeasure`,
   `IsRademacherMatrix.integrable_entry`, `IsRademacherMatrix.integrable_entry_pow`,
   `IsRademacherMatrix.integral_entry`, `IsRademacherMatrix.integral_entry_sq`,
   `IsRademacherMatrix.variance_entry`, `IsRademacherMatrix.ae_entry_eq_one_or_neg_one`,
   `IsRademacherMatrix.col`, `IsRademacherMatrix.iIndepFun_cols`, `isRademacherMatrix_pi`,
   `exists_isRademacherMatrix`, `exists_not_isRademacherMatrix`.
2. **Multi-vector Rademacher Hutchinson estimation** (`Papers.arxiv_2102_06014`):
   `integral_hutchinsonMatrixEst_rademacher_eq_trace`,
   `integral_re_hutchinsonMatrixEst_rademacher_eq_re_trace`,
   `variance_re_hutchinsonMatrixEst_rademacher`, `variance_re_hutchinsonMatrixEst_rademacher_le`.
3. **Deterministic trace and residual bridges** (`Papers.arxiv_2102_06014`):
   `norm_sq_eq_trace_transpose_mul`, `sum_sq_mulVec_eq_reQuadFormReal`,
   `frobenius_norm_sq_mul_eq_sum_col_normSq`,
   `frobenius_norm_sq_mul_eq_card_mul_re_hutchinsonMatrixEst`,
   `avg_frobenius_norm_sq_mul_eq_re_hutchinsonMatrixEst`,
   `trace_conjTranspose_mul_mul_eq_card_mul_hutchinsonMatrixEst`,
   `re_trace_conjTranspose_mul_mul_eq_card_mul_re_hutchinsonMatrixEst`,
   `avg_re_trace_conjTranspose_mul_mul_eq_re_hutchinsonMatrixEst`,
   `sum_dotProduct_star_mulVec_eq_trace`, `sum_re_dotProduct_star_mulVec_eq_re_trace`.
4. **Simultaneous-sources unbiasedness and `1 / |p|` variance** (`Papers.arxiv_2102_06014`):
   `integral_sum_sq_mulVec_rademacher`, `integral_sum_sq_mulVec_gaussian`,
   `integral_avg_frobenius_norm_sq_mul_rademacher`, `integral_avg_frobenius_norm_sq_mul_gaussian`,
   `variance_avg_frobenius_norm_sq_mul_rademacher`, `variance_avg_frobenius_norm_sq_mul_gaussian`,
   `integral_simultaneous_weighted_trace_rademacher`,
   `integral_simultaneous_weighted_trace_gaussian`,
   `variance_simultaneous_weighted_trace_rademacher`,
   `variance_simultaneous_weighted_trace_rademacher_le`,
   `variance_simultaneous_weighted_trace_gaussian`,
   `variance_simultaneous_weighted_trace_gaussian_le`.
5. **Discrepancy counterexample, repaired identity, and `Fin 2` witness**
   (`Papers.arxiv_2102_06014`): `avg_col_norm_sq_mul_eq_avg_frobenius_norm_sq`,
   `line243_norm_not_sq_counterexample`, `exists_simultaneous_sources_fin_two_witness`.

## Source correspondence

* `main.tex` (``):
  - `` (L240–243): real Frobenius trace identity, single-probe and
    multi-probe Rademacher and Gaussian trace estimation.
  - `` (L258–260): columnwise residual splitting and simultaneous-sources
    weighted matrix trace approximation.

## Formalization notes

* Line 243 of `main.tex` writes
  `1/p ∑_{i=1}^p ‖A x_i‖_2 = (1/p) ‖A X‖_F^2`,
  omitting the square on `‖A x_i‖_2`. Formalized via the `1 × 1` counterexample
  `Papers.arxiv_2102_06014.line243_norm_not_sq_counterexample` (`2 ≠ 4`) and repaired
  in `Papers.arxiv_2102_06014.avg_col_norm_sq_mul_eq_avg_frobenius_norm_sq` and
  `Papers.arxiv_2102_06014.frobenius_norm_sq_mul_eq_sum_col_normSq`.
-/

public section

namespace Papers.arxiv_2102_06014

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

/-! ### 1. Rademacher Random Matrices -/

section RademacherMatrices

variable {Ω m n : Type*}

section Defs

variable [MeasurableSpace Ω]

/-- A random matrix `X : Ω → Matrix m n ℝ` is a Rademacher matrix under `μ` if all entries
`X_{ij}` are mutually independent and each entry has law `TauCeti.Probability.rademacherMeasure`. -/
def IsRademacherMatrix (μ : Measure Ω) (X : Ω → Matrix m n ℝ) : Prop :=
  iIndepFun (fun p : m × n ↦ fun ω ↦ X ω p.1 p.2) μ ∧
    ∀ (i : m) (j : n), HasLaw (fun ω ↦ X ω i j) TauCeti.Probability.rademacherMeasure μ

/-- Definitional unfolding of `IsRademacherMatrix`. -/
lemma isRademacherMatrix_def (μ : Measure Ω) (X : Ω → Matrix m n ℝ) :
    IsRademacherMatrix μ X = (iIndepFun (fun p : m × n ↦ fun ω ↦ X ω p.1 p.2) μ ∧
      ∀ (i : m) (j : n), HasLaw (fun ω ↦ X ω i j) TauCeti.Probability.rademacherMeasure μ) := by
  rfl

/-- Equivalence characterization of `IsRademacherMatrix`. -/
@[grind =]
lemma isRademacherMatrix_iff (μ : Measure Ω) (X : Ω → Matrix m n ℝ) :
    IsRademacherMatrix μ X ↔
      iIndepFun (fun p : m × n ↦ fun ω ↦ X ω p.1 p.2) μ ∧
        ∀ (i : m) (j : n), HasLaw (fun ω ↦ X ω i j) TauCeti.Probability.rademacherMeasure μ := by
  rfl

/-- Construct `IsRademacherMatrix` from entrywise independence and pushforward equalities to
`TauCeti.Probability.rademacherMeasure` (`AEMeasurable` is automatic). -/
lemma IsRademacherMatrix.of_map_eq {μ : Measure Ω} {X : Ω → Matrix m n ℝ}
    (hind : iIndepFun (fun p : m × n ↦ fun ω ↦ X ω p.1 p.2) μ)
    (hmap : ∀ i j, Measure.map (fun ω ↦ X ω i j) μ = TauCeti.Probability.rademacherMeasure) :
    IsRademacherMatrix μ X :=
  ⟨hind, fun i j ↦ ⟨TauCeti.Probability.aemeasurable_of_map_eq_rademacherMeasure (hmap i j),
    hmap i j⟩⟩

section API

variable {μ : Measure Ω} {X : Ω → Matrix m n ℝ}

/-- Mutual independence of the entries of a Rademacher random matrix. -/
lemma IsRademacherMatrix.iIndepFun (hX : IsRademacherMatrix μ X) :
    ProbabilityTheory.iIndepFun (fun p : m × n ↦ fun ω ↦ X ω p.1 p.2) μ := hX.1

/-- Each entry of a Rademacher random matrix has law `TauCeti.Probability.rademacherMeasure`. -/
lemma IsRademacherMatrix.hasLaw_entry (hX : IsRademacherMatrix μ X) (i : m) (j : n) :
    HasLaw (fun ω ↦ X ω i j) TauCeti.Probability.rademacherMeasure μ := hX.2 i j

/-- Each entry of a Rademacher random matrix is `AEMeasurable`. -/
lemma IsRademacherMatrix.aemeasurable_entry (hX : IsRademacherMatrix μ X) (i : m) (j : n) :
    AEMeasurable (fun ω ↦ X ω i j) μ := (hX.hasLaw_entry i j).aemeasurable

/-- The underlying measure of a Rademacher random matrix is a probability measure. -/
lemma IsRademacherMatrix.isProbabilityMeasure (hX : IsRademacherMatrix μ X) :
    IsProbabilityMeasure μ := hX.iIndepFun.isProbabilityMeasure

/-- Every entry of a Rademacher random matrix is integrable. -/
lemma IsRademacherMatrix.integrable_entry (hX : IsRademacherMatrix μ X) (i : m) (j : n) :
    Integrable (fun ω ↦ X ω i j) μ :=
  (hX.hasLaw_entry i j).integrable_comp (TauCeti.Probability.integrable_rademacherMeasure id)

/-- Every natural power of an entry of a Rademacher random matrix is integrable. -/
lemma IsRademacherMatrix.integrable_entry_pow (hX : IsRademacherMatrix μ X) (i : m) (j : n)
    (r : ℕ) : Integrable (fun ω ↦ X ω i j ^ r) μ :=
  (hX.hasLaw_entry i j).integrable_comp (TauCeti.Probability.integrable_pow_rademacherMeasure r)

/-- Every entry of a Rademacher random matrix has expectation zero. -/
lemma IsRademacherMatrix.integral_entry (hX : IsRademacherMatrix μ X) (i : m) (j : n) :
    ∫ ω, X ω i j ∂μ = 0 := by
  rw [(hX.hasLaw_entry i j).integral_eq, TauCeti.Probability.integral_id_rademacherMeasure]

/-- Every entry of a Rademacher random matrix has second moment one. -/
lemma IsRademacherMatrix.integral_entry_sq (hX : IsRademacherMatrix μ X) (i : m) (j : n) :
    ∫ ω, X ω i j ^ 2 ∂μ = 1 := by
  change ∫ ω, ((fun x : ℝ ↦ x ^ 2) ∘ fun ω ↦ X ω i j) ω ∂μ = 1
  rw [(hX.hasLaw_entry i j).integral_comp (by fun_prop),
    TauCeti.Probability.integral_pow_rademacherMeasure 2]; simp

/-- Every entry of a Rademacher random matrix has variance one. -/
lemma IsRademacherMatrix.variance_entry (hX : IsRademacherMatrix μ X) (i : m) (j : n) :
    variance (fun ω ↦ X ω i j) μ = 1 := by
  rw [(hX.hasLaw_entry i j).variance_eq, TauCeti.Probability.variance_id_rademacherMeasure]

/-- Every entry of a Rademacher random matrix takes values in `{1, -1}` almost surely. -/
lemma IsRademacherMatrix.ae_entry_eq_one_or_neg_one (hX : IsRademacherMatrix μ X) (i : m) (j : n) :
    ∀ᵐ ω ∂μ, X ω i j = 1 ∨ X ω i j = -1 :=
  TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (hX.hasLaw_entry i j).map_eq

/-- Each column `j` of a Rademacher random matrix has mutually independent entries each distributed
according to `TauCeti.Probability.rademacherMeasure`. -/
lemma IsRademacherMatrix.col (hX : IsRademacherMatrix μ X) (j : n) :
    ProbabilityTheory.iIndepFun (fun i : m ↦ fun ω ↦ X ω i j) μ ∧
      ∀ i : m, HasLaw (fun ω ↦ X ω i j) TauCeti.Probability.rademacherMeasure μ :=
  ⟨hX.iIndepFun.precomp (g := fun i : m ↦ (i, j)) fun _ _ h ↦ (Prod.mk.inj h).1,
    fun i ↦ hX.hasLaw_entry i j⟩

/-- The columns of a finite Rademacher random matrix are mutually independent random vectors. -/
theorem IsRademacherMatrix.iIndepFun_cols [Finite m] [Finite n]
    (hX : IsRademacherMatrix μ X) :
    ProbabilityTheory.iIndepFun (fun j ω i ↦ X ω i j) μ := by
  cases nonempty_fintype m; cases nonempty_fintype n
  have hprob : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hmeas (i : m) (j : n) : AEMeasurable (fun ω ↦ X ω i j) μ := hX.aemeasurable_entry i j
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ AEMeasurable.of_eval fun i ↦ hmeas i j)]
  let e : (m × n → ℝ) ≃ᵐ (n → m → ℝ) :=
    ⟨{ toFun := fun f j i ↦ f (i, j), invFun := fun g p ↦ g p.2 p.1,
       left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl },
     measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i, j),
     measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.1).comp (measurable_pi_apply p.2)⟩
  have hprob_entry (i : m) (j : n) : IsProbabilityMeasure (μ.map (fun ω ↦ X ω i j)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hmeas i j) .univ, Set.preimage_univ, measure_univ]⟩
  have he_map : (Measure.pi fun j : n ↦ Measure.pi fun i : m ↦ μ.map (fun ω ↦ X ω i j)).map
      e.symm = Measure.pi fun p : m × n ↦ μ.map (fun ω ↦ X ω p.1 p.2) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply e.symm.measurable (.univ_pi hs), show e.symm ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun j : n ↦ Set.univ.pi fun i : m ↦ s (i, j) by
      ext f; simp only [mem_preimage, Set.mem_pi, mem_univ, forall_const, Prod.forall]
      exact forall_comm, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type_right fun p : m × n ↦ μ.map (fun ω ↦ X ω p.1 p.2) (s p)).symm
  rw [show μ.map (fun ω j i ↦ X ω i j) =
        (μ.map (fun (ω : Ω) (p : m × n) ↦ X ω p.1 p.2)).map e by
      rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
        (AEMeasurable.of_eval fun p ↦ hmeas p.1 p.2)]; rfl,
    show μ.map (fun (ω : Ω) (p : m × n) ↦ X ω p.1 p.2) =
        Measure.pi fun p ↦ μ.map (fun ω ↦ X ω p.1 p.2) from
      hX.iIndepFun.map_fun_eq_pi_map fun p ↦ hmeas p.1 p.2,
    ← he_map, Measure.map_map e.measurable e.symm.measurable]
  simp only [MeasurableEquiv.self_comp_symm, Measure.map_id]; congr 1; funext j
  exact ((hX.col j).1.map_fun_eq_pi_map fun i ↦ hmeas i j).symm

end API

end Defs

/-- Canonical product-measure construction of a Rademacher random matrix on `m × n → ℝ`. -/
theorem isRademacherMatrix_pi [Fintype m] [Fintype n] :
    IsRademacherMatrix (Measure.pi fun _ : m × n ↦ TauCeti.Probability.rademacherMeasure)
      (fun ω ↦ Matrix.of fun i j ↦ ω (i, j)) := by
  refine ⟨?_, fun i j ↦ ⟨(measurable_pi_apply (i, j)).aemeasurable,
    (measurePreserving_eval (fun _ : m × n ↦ TauCeti.Probability.rademacherMeasure)
      (i, j)).map_eq⟩⟩
  simpa using iIndepFun_pi (μ := fun _ : m × n ↦ TauCeti.Probability.rademacherMeasure)
    (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)

/-- Non-vacuity witness for `IsRademacherMatrix` on the nontrivial space `Fin 2 × Fin 2 → ℝ`. -/
theorem exists_isRademacherMatrix :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Ω → Matrix (Fin 2) (Fin 2) ℝ),
      IsRademacherMatrix μ X :=
  ⟨Fin 2 × Fin 2 → ℝ, inferInstance, inferInstance,
    Measure.pi fun _ : Fin 2 × Fin 2 ↦ TauCeti.Probability.rademacherMeasure, inferInstance,
    fun ω ↦ Matrix.of fun i j ↦ ω (i, j), isRademacherMatrix_pi⟩

/-- Non-tautology witness: the zero matrix on a nontrivial probability space is not Rademacher. -/
theorem exists_not_isRademacherMatrix :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Ω → Matrix (Fin 2) (Fin 2) ℝ),
      ¬ IsRademacherMatrix μ X := by
  refine ⟨Fin 2 × Fin 2 → ℝ, inferInstance, inferInstance,
    Measure.pi fun _ : Fin 2 × Fin 2 ↦ TauCeti.Probability.rademacherMeasure, inferInstance, 0,
    fun hX ↦ one_ne_zero ((hX.variance_entry 0 0).symm.trans (variance_zero _))⟩

end RademacherMatrices

/-! ### 2. Multi-Vector Rademacher Hutchinson Trace Estimation -/

section RademacherHutchinson

variable {Ω n p : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma integrable_hutchinsonMatrixEst_rademacher [Fintype n] [Fintype p]
    (A : Matrix n n ℂ) {X : Ω → Matrix n p ℝ} (hX : IsRademacherMatrix μ X) :
    Integrable (fun ω ↦ hutchinsonMatrixEst A (X ω)) μ := by
  simp_rw [hutchinsonMatrixEst_eq_avg]
  exact (integrable_finsetSum Finset.univ fun k _ ↦
    integrable_complexQuadForm A (hX.col k).1 (fun i ↦ hX.integrable_entry i k)
      (fun i ↦ hX.integrable_entry_pow i k 2)).const_mul _

/-- **Complex unbiasedness of `hutchinsonMatrixEst`** under a Rademacher probing matrix (`p`
nonempty): `∫ ω, hutchinsonMatrixEst A (X ω) ∂μ = A.trace`. -/
theorem integral_hutchinsonMatrixEst_rademacher_eq_trace [Fintype n] [Fintype p] [Nonempty p]
    (A : Matrix n n ℂ) {X : Ω → Matrix n p ℝ} (hX : IsRademacherMatrix μ X) :
    ∫ ω, hutchinsonMatrixEst A (X ω) ∂μ = A.trace := by
  simp_rw [hutchinsonMatrixEst_eq_avg]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦
    integrable_complexQuadForm A (hX.col k).1 (fun i ↦ hX.integrable_entry i k)
      (fun i ↦ hX.integrable_entry_pow i k 2)]
  simp_rw [fun k ↦ integral_complexQuadForm_eq_trace A (hX.col k).1
    (fun i ↦ hX.integrable_entry i k) (fun i ↦ hX.integrable_entry_pow i k 2)
    (fun i ↦ hX.integral_entry i k) (fun i ↦ hX.integral_entry_sq i k),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- **Real-part unbiasedness of `hutchinsonMatrixEst`** under a Rademacher probing matrix (`p`
nonempty): `∫ ω, (hutchinsonMatrixEst A (X ω)).re ∂μ = A.trace.re`. -/
theorem integral_re_hutchinsonMatrixEst_rademacher_eq_re_trace [Fintype n] [Fintype p]
    [Nonempty p] (A : Matrix n n ℂ) {X : Ω → Matrix n p ℝ} (hX : IsRademacherMatrix μ X) :
    ∫ ω, (hutchinsonMatrixEst A (X ω)).re ∂μ = A.trace.re := by
  simpa using (integral_re (integrable_hutchinsonMatrixEst_rademacher A hX)).trans
    (congr_arg Complex.re (integral_hutchinsonMatrixEst_rademacher_eq_trace A hX))

private lemma memLp_two_reQuadFormReal_rademacher [Fintype n] (A : Matrix n n ℂ)
    {X : Ω → Matrix n p ℝ} (hX : IsRademacherMatrix μ X) (k : p) :
    MemLp (fun ω ↦ reQuadFormReal A (fun i ↦ X ω i k)) 2 μ := by
  have hprob : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hae : ∀ᵐ ω ∂μ, ∀ i : n, X ω i k = 1 ∨ X ω i k = -1 :=
    ae_all_iff.mpr fun i ↦ hX.ae_entry_eq_one_or_neg_one i k
  have hm : AEMeasurable (fun ω ↦ reQuadFormReal A (fun i ↦ X ω i k)) μ := by
    simp_rw [reQuadFormReal_eq_sum]
    exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        ((hX.aemeasurable_entry i k).const_mul _).mul (hX.aemeasurable_entry j k)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable
    ((∑ i : n, ∑ j : n, |(A i j).re|) ^ 2) (hae.mono fun ω hω ↦ ?_)
  have habs (i : n) : |X ω i k| = 1 := by rcases hω i with h | h <;> simp [h]
  have hle : |reQuadFormReal A (fun i ↦ X ω i k)| ≤ ∑ i : n, ∑ j : n, |(A i j).re| := by
    rw [reQuadFormReal_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    simp [abs_mul, habs]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hab := abs_le.mp hle
  exact sq_le_sq' hab.1 hab.2

/-- **Multi-vector Rademacher variance scaling**: for Hermitian `A : Matrix n n ℂ` and nonempty
`p`, averaging `|p|` independent Rademacher probes divides the off-diagonal variance by `|p|`. -/
theorem variance_re_hutchinsonMatrixEst_rademacher [Fintype n] [DecidableEq n] [Fintype p]
    [Nonempty p] {A : Matrix n n ℂ} (hA : A.IsHermitian) {X : Ω → Matrix n p ℝ}
    (hX : IsRademacherMatrix μ X) :
    variance (fun ω ↦ (hutchinsonMatrixEst A (X ω)).re) μ =
      (2 * ∑ i : n, ∑ j : n, (A.map Complex.re).offDiagPart i j ^ 2) / Fintype.card p := by
  have hind_cols : iIndepFun (fun k ω ↦ reQuadFormReal A (fun i ↦ X ω i k)) μ :=
    hX.iIndepFun_cols.comp (fun _ (v : n → ℝ) ↦ reQuadFormReal A v) fun _ ↦ by
      simp_rw [reQuadFormReal_eq_sum]
      exact Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_const.mul (measurable_pi_apply i)).mul (measurable_pi_apply j)
  have hfun : (fun ω ↦ (hutchinsonMatrixEst A (X ω)).re) =
      fun ω ↦ (Fintype.card p : ℝ)⁻¹ * ∑ k : p, reQuadFormReal A (fun i ↦ X ω i k) :=
    funext fun ω ↦ re_hutchinsonMatrixEst_eq_avg A (X ω)
  have hsum : variance (fun ω ↦ ∑ k : p, reQuadFormReal A (fun i ↦ X ω i k)) μ =
      ∑ k : p, variance (fun ω ↦ reQuadFormReal A (fun i ↦ X ω i k)) μ := by
    rw [show (fun ω ↦ ∑ k : p, reQuadFormReal A (fun i ↦ X ω i k)) =
      ∑ k : p, fun ω ↦ reQuadFormReal A (fun i ↦ X ω i k) from funext fun ω ↦ by simp]
    exact IndepFun.variance_sum (fun k _ ↦ memLp_two_reQuadFormReal_rademacher A hX k)
      fun _ _ _ _ hne ↦ hind_cols.indepFun hne
  rw [hfun, variance_const_mul, hsum]
  simp_rw [fun k ↦ variance_reQuadFormReal_rademacher hA (hX.col k).1 (hX.col k).2,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hp : (Fintype.card p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hp]

open scoped Matrix.Norms.Frobenius in
/-- **Multi-vector Rademacher Frobenius variance upper bound**:
`variance (fun ω ↦ (hutchinsonMatrixEst A (X ω)).re) μ ≤ 2 * ‖A‖ ^ 2 / Fintype.card p`. -/
theorem variance_re_hutchinsonMatrixEst_rademacher_le [Fintype n] [Fintype p] [Nonempty p]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {X : Ω → Matrix n p ℝ}
    (hX : IsRademacherMatrix μ X) :
    variance (fun ω ↦ (hutchinsonMatrixEst A (X ω)).re) μ ≤
      2 * ‖A‖ ^ 2 / Fintype.card p := by
  classical
  rw [variance_re_hutchinsonMatrixEst_rademacher hA hX]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) (Nat.cast_nonneg _)
  refine (Matrix.sum_sq_offDiagPart_le (A.map Complex.re)).trans ?_
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq A]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.map_apply, Complex.normSq_apply, sq]
  linarith [mul_self_nonneg (A i j).im]

end RademacherHutchinson

/-! ### 3. Deterministic Trace and Residual Bridges -/

section DeterministicBridges

open scoped Matrix.Norms.Frobenius

variable {nr ns p : Type*}

open scoped InnerProductSpace in
private lemma frobenius_norm_sq_eq_sum_sq [Fintype nr] [Fintype ns] (A : Matrix nr ns ℝ) :
    ‖A‖ ^ 2 = ∑ r : nr, ∑ s : ns, A r s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp_rw [sq]

/-- **Frobenius trace identity**: for any real matrix `A`, `‖A‖ ^ 2 = (Aᵀ * A).trace`. -/
theorem norm_sq_eq_trace_transpose_mul [Fintype nr] [Fintype ns] (A : Matrix nr ns ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- Single-probe quadratic bridge: `‖A *ᵥ x‖₂² = reQuadFormReal ((Aᵀ * A).map Complex.ofReal) x`. -/
theorem sum_sq_mulVec_eq_reQuadFormReal [Fintype nr] [Fintype ns]
    (A : Matrix nr ns ℝ) (x : ns → ℝ) :
    ∑ r : nr, ((A *ᵥ x) r) ^ 2 = reQuadFormReal ((Aᵀ * A).map Complex.ofReal) x := by
  rw [reQuadFormReal_eq_sum]
  simp only [Matrix.mulVec, dotProduct, sq, Matrix.map_apply, Complex.ofReal_re,
    Matrix.mul_apply, Matrix.transpose_apply]
  calc ∑ r : nr, (∑ s₁ : ns, A r s₁ * x s₁) * (∑ s₂ : ns, A r s₂ * x s₂)
      = ∑ r : nr, ∑ s₁ : ns, ∑ s₂ : ns, (A r s₁ * A r s₂) * x s₁ * x s₂ :=
        Finset.sum_congr rfl fun r _ ↦ by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun s₁ _ ↦
            Finset.sum_congr rfl fun s₂ _ ↦ by ring
    _ = ∑ s₁ : ns, ∑ s₂ : ns, (∑ r : nr, A r s₁ * A r s₂) * x s₁ * x s₂ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
        rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]

/-- Columnwise decomposition of the real matrix-product Frobenius norm squared:
`‖A * X‖ ^ 2 = ∑ k : p, ∑ r : nr, ((A *ᵥ fun s ↦ X s k) r) ^ 2`. -/
theorem frobenius_norm_sq_mul_eq_sum_col_normSq [Fintype nr] [Fintype ns] [Fintype p]
    (A : Matrix nr ns ℝ) (X : Matrix ns p ℝ) :
    ‖A * X‖ ^ 2 = ∑ k : p, ∑ r : nr, ((A *ᵥ fun s ↦ X s k) r) ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Bridge from `‖A * X‖ ^ 2` to
`|p| * (hutchinsonMatrixEst ((Aᵀ * A).map Complex.ofReal) X).re`. -/
theorem frobenius_norm_sq_mul_eq_card_mul_re_hutchinsonMatrixEst [Fintype nr] [Fintype ns]
    [Fintype p] (A : Matrix nr ns ℝ) (X : Matrix ns p ℝ) :
    ‖A * X‖ ^ 2 =
      (Fintype.card p : ℝ) * (hutchinsonMatrixEst ((Aᵀ * A).map Complex.ofReal) X).re := by
  rw [frobenius_norm_sq_mul_eq_sum_col_normSq, re_hutchinsonMatrixEst_eq_avg]
  simp_rw [sum_sq_mulVec_eq_reQuadFormReal]
  by_cases hp : Fintype.card p = 0
  · have hemp : IsEmpty p := Fintype.card_eq_zero_iff.mp hp; simp
  · rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp), one_mul]

/-- Divided Frobenius bridge:
`(|p| : ℝ)⁻¹ * ‖A * X‖ ^ 2 = (hutchinsonMatrixEst ((Aᵀ * A).map Complex.ofReal) X).re`. -/
theorem avg_frobenius_norm_sq_mul_eq_re_hutchinsonMatrixEst [Fintype nr] [Fintype ns]
    [Fintype p] (A : Matrix nr ns ℝ) (X : Matrix ns p ℝ) :
    (Fintype.card p : ℝ)⁻¹ * ‖A * X‖ ^ 2 =
      (hutchinsonMatrixEst ((Aᵀ * A).map Complex.ofReal) X).re := by
  rw [frobenius_norm_sq_mul_eq_sum_col_normSq, re_hutchinsonMatrixEst_eq_avg]
  simp_rw [sum_sq_mulVec_eq_reQuadFormReal]

/-- Complex weighted trace identity (`(A * Xℂ)ᴴ W (A * Xℂ)`). -/
theorem trace_conjTranspose_mul_mul_eq_card_mul_hutchinsonMatrixEst [Fintype nr] [Fintype ns]
    [Fintype p] (A : Matrix nr ns ℂ) (W : Matrix nr nr ℂ) (X : Matrix ns p ℝ) :
    ((A * X.map Complex.ofReal)ᴴ * W * (A * X.map Complex.ofReal)).trace =
      (Fintype.card p : ℂ) * hutchinsonMatrixEst (Aᴴ * W * A) X := by
  rw [hutchinsonMatrixEst_def]
  have hmat : (A * X.map Complex.ofReal)ᴴ * W * (A * X.map Complex.ofReal) =
      (X.map Complex.ofReal)ᴴ * (Aᴴ * W * A) * (X.map Complex.ofReal) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  by_cases hp : Fintype.card p = 0
  · have hemp : IsEmpty p := Fintype.card_eq_zero_iff.mp hp; simp [Matrix.trace]
  · rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp), one_mul, hmat]

/-- Weighted complex residual bridge (``). -/
theorem re_trace_conjTranspose_mul_mul_eq_card_mul_re_hutchinsonMatrixEst [Fintype nr]
    [Fintype ns] [Fintype p] (A : Matrix nr ns ℂ) (W : Matrix nr nr ℂ) (X : Matrix ns p ℝ) :
    Complex.re (((A * X.map Complex.ofReal)ᴴ * W * (A * X.map Complex.ofReal)).trace) =
      (Fintype.card p : ℝ) * (hutchinsonMatrixEst (Aᴴ * W * A) X).re := by
  have hre := congr_arg Complex.re
    (trace_conjTranspose_mul_mul_eq_card_mul_hutchinsonMatrixEst A W X)
  simpa [Complex.mul_re] using hre

/-- Normalized weighted complex residual bridge. -/
theorem avg_re_trace_conjTranspose_mul_mul_eq_re_hutchinsonMatrixEst [Fintype nr] [Fintype ns]
    [Fintype p] (A : Matrix nr ns ℂ) (W : Matrix nr nr ℂ) (X : Matrix ns p ℝ) :
    (Fintype.card p : ℝ)⁻¹ *
        Complex.re (((A * X.map Complex.ofReal)ᴴ * W * (A * X.map Complex.ofReal)).trace) =
      (hutchinsonMatrixEst (Aᴴ * W * A) X).re := by
  by_cases hp : Fintype.card p = 0
  · have hemp : IsEmpty p := Fintype.card_eq_zero_iff.mp hp; simp [re_hutchinsonMatrixEst_eq_avg]
  · rw [re_trace_conjTranspose_mul_mul_eq_card_mul_re_hutchinsonMatrixEst, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp), one_mul]

/-- Column-sum decomposition of a weighted matrix trace:
`∑ s : ns, (star fun r ↦ A r s) ⬝ᵥ (W *ᵥ fun r ↦ A r s) = (Aᴴ * W * A).trace`. -/
theorem sum_dotProduct_star_mulVec_eq_trace [Fintype nr] [Fintype ns]
    (A : Matrix nr ns ℂ) (W : Matrix nr nr ℂ) :
    ∑ s : ns, (star fun r ↦ A r s) ⬝ᵥ (W *ᵥ fun r ↦ A r s) = (Aᴴ * W * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, dotProduct, Matrix.mulVec, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Split residual column-sum identity (first equality of ``):
`∑ s : ns, Complex.re (dotProduct (star fun r ↦ A r s) (W *ᵥ fun r ↦ A r s)) =
  Complex.re ((Aᴴ * W * A).trace)`. -/
theorem sum_re_dotProduct_star_mulVec_eq_re_trace [Fintype nr] [Fintype ns]
    (A : Matrix nr ns ℂ) (W : Matrix nr nr ℂ) :
    ∑ s : ns, Complex.re (dotProduct (star fun r ↦ A r s) (W *ᵥ fun r ↦ A r s)) =
      Complex.re ((Aᴴ * W * A).trace) := by
  simpa [Complex.re_sum] using congr_arg Complex.re (sum_dotProduct_star_mulVec_eq_trace A W)

end DeterministicBridges

/-! ### 4. Simultaneous Sources Unbiasedness and Exact `1 / |p|` Variance Theorems -/

section SimultaneousSourcesStochastic

variable {Ω nr ns p : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma isHermitian_map_ofReal_transpose_mul_self [Fintype nr] (A : Matrix nr ns ℝ) :
    ((Aᵀ * A).map Complex.ofReal).IsHermitian := by
  ext s₁ s₂
  simp [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
    mul_comm]

open scoped Matrix.Norms.Frobenius in
/-- **Single-probe Rademacher Frobenius unbiasedness (``)**. -/
theorem integral_sum_sq_mulVec_rademacher [Fintype nr] [Fintype ns] (A : Matrix nr ns ℝ)
    {x : Ω → ns → ℝ} (hindep : iIndepFun (fun s ω ↦ x ω s) μ)
    (hx : ∀ s, HasLaw (fun ω ↦ x ω s) TauCeti.Probability.rademacherMeasure μ) :
    ∫ ω, ∑ r : nr, ((A *ᵥ x ω) r) ^ 2 ∂μ = ‖A‖ ^ 2 := by
  simp_rw [sum_sq_mulVec_eq_reQuadFormReal]
  have heq : (fun ω ↦ reQuadFormReal ((Aᵀ * A).map Complex.ofReal) (x ω)) =
      hutchinsonEst (((Aᵀ * A).map Complex.ofReal).map Complex.re) (fun s ω ↦ x ω s) :=
    funext fun ω ↦ reQuadFormReal_eq_hutchinsonEst ((Aᵀ * A).map Complex.ofReal)
      (fun s ω' ↦ x ω' s) ω
  rw [heq, integral_hutchinsonEst_eq_trace_rademacher _ hindep hx,
    show (((Aᵀ * A).map Complex.ofReal).map Complex.re) = Aᵀ * A by ext; simp,
    ← norm_sq_eq_trace_transpose_mul]

open scoped Matrix.Norms.Frobenius in
/-- **Single-probe Gaussian Frobenius unbiasedness (``)**. -/
theorem integral_sum_sq_mulVec_gaussian [Fintype nr] [Fintype ns] (A : Matrix nr ns ℝ)
    {x : Ω → ns → ℝ} (hx : IsRealGaussianVector μ x) :
    ∫ ω, ∑ r : nr, ((A *ᵥ x ω) r) ^ 2 ∂μ = ‖A‖ ^ 2 := by
  simp_rw [sum_sq_mulVec_eq_reQuadFormReal]
  rw [integral_reQuadFormReal_gaussian_eq_re_trace ((Aᵀ * A).map Complex.ofReal) hx]
  simp [Matrix.trace, Matrix.diag_apply, norm_sq_eq_trace_transpose_mul]

open scoped Matrix.Norms.Frobenius in
/-- **Multi-probe Rademacher Frobenius unbiasedness (``)**. -/
theorem integral_avg_frobenius_norm_sq_mul_rademacher [Fintype nr] [Fintype ns] [Fintype p]
    [Nonempty p] (A : Matrix nr ns ℝ) {X : Ω → Matrix ns p ℝ} (hX : IsRademacherMatrix μ X) :
    ∫ ω, (Fintype.card p : ℝ)⁻¹ * ‖A * X ω‖ ^ 2 ∂μ = ‖A‖ ^ 2 := by
  simp_rw [avg_frobenius_norm_sq_mul_eq_re_hutchinsonMatrixEst]
  rw [integral_re_hutchinsonMatrixEst_rademacher_eq_re_trace ((Aᵀ * A).map Complex.ofReal) hX]
  simp [Matrix.trace, Matrix.diag_apply, norm_sq_eq_trace_transpose_mul]

open scoped Matrix.Norms.Frobenius in
/-- **Multi-probe Gaussian Frobenius unbiasedness (``)**. -/
theorem integral_avg_frobenius_norm_sq_mul_gaussian [Fintype nr] [Fintype ns] [Fintype p]
    [Nonempty p] (A : Matrix nr ns ℝ) {X : Ω → Matrix ns p ℝ} (hX : IsRealGaussianMatrix μ X) :
    ∫ ω, (Fintype.card p : ℝ)⁻¹ * ‖A * X ω‖ ^ 2 ∂μ = ‖A‖ ^ 2 := by
  simp_rw [avg_frobenius_norm_sq_mul_eq_re_hutchinsonMatrixEst]
  rw [integral_re_hutchinsonMatrixEst_gaussian_eq_re_trace ((Aᵀ * A).map Complex.ofReal) hX]
  simp [Matrix.trace, Matrix.diag_apply, norm_sq_eq_trace_transpose_mul]

open scoped Matrix.Norms.Frobenius in
/-- **Multi-probe Rademacher Frobenius exact `1 / |p|` variance (``)**. -/
theorem variance_avg_frobenius_norm_sq_mul_rademacher [Fintype nr] [Fintype ns] [DecidableEq ns]
    [Fintype p] [Nonempty p] (A : Matrix nr ns ℝ) {X : Ω → Matrix ns p ℝ}
    (hX : IsRademacherMatrix μ X) :
    variance (fun ω ↦ (Fintype.card p : ℝ)⁻¹ * ‖A * X ω‖ ^ 2) μ =
      (2 * ∑ s₁ : ns, ∑ s₂ : ns, (Aᵀ * A).offDiagPart s₁ s₂ ^ 2) / Fintype.card p := by
  simp_rw [avg_frobenius_norm_sq_mul_eq_re_hutchinsonMatrixEst]
  rw [variance_re_hutchinsonMatrixEst_rademacher (isHermitian_map_ofReal_transpose_mul_self A) hX,
    show ((Aᵀ * A).map Complex.ofReal).map Complex.re = Aᵀ * A by ext; simp]

open scoped Matrix.Norms.Frobenius in
/-- **Multi-probe Gaussian Frobenius exact `1 / |p|` variance (``)**. -/
theorem variance_avg_frobenius_norm_sq_mul_gaussian [Fintype nr] [Fintype ns] [Fintype p]
    [Nonempty p] (A : Matrix nr ns ℝ) {X : Ω → Matrix ns p ℝ} (hX : IsRealGaussianMatrix μ X) :
    variance (fun ω ↦ (Fintype.card p : ℝ)⁻¹ * ‖A * X ω‖ ^ 2) μ =
      (2 * ∑ s₁ : ns, ∑ s₂ : ns, (Aᵀ * A) s₁ s₂ ^ 2) / Fintype.card p := by
  simp_rw [avg_frobenius_norm_sq_mul_eq_re_hutchinsonMatrixEst]
  rw [variance_re_hutchinsonMatrixEst_gaussian (isHermitian_map_ofReal_transpose_mul_self A) hX]
  simp

/-- **Simultaneous-sources weighted trace unbiasedness under Rademacher probes
(``)** for any `A : Matrix nr ns ℂ`, `W : Matrix nr nr ℂ`, nonempty `p`. -/
theorem integral_simultaneous_weighted_trace_rademacher [Fintype nr] [Fintype ns] [Fintype p]
    [Nonempty p] (A : Matrix nr ns ℂ) (W : Matrix nr nr ℂ) {X : Ω → Matrix ns p ℝ}
    (hX : IsRademacherMatrix μ X) :
    ∫ ω, (Fintype.card p : ℝ)⁻¹ * Complex.re (((A * (X ω).map Complex.ofReal)ᴴ * W *
        (A * (X ω).map Complex.ofReal)).trace) ∂μ =
      ∑ s : ns, Complex.re (dotProduct (star fun r ↦ A r s) (W *ᵥ fun r ↦ A r s)) := by
  simp_rw [avg_re_trace_conjTranspose_mul_mul_eq_re_hutchinsonMatrixEst]
  rw [integral_re_hutchinsonMatrixEst_rademacher_eq_re_trace (Aᴴ * W * A) hX,
    sum_re_dotProduct_star_mulVec_eq_re_trace]

/-- **Simultaneous-sources weighted trace unbiasedness under real Gaussian probes
(``)** for any `A : Matrix nr ns ℂ`, `W : Matrix nr nr ℂ`, nonempty `p`. -/
theorem integral_simultaneous_weighted_trace_gaussian [Fintype nr] [Fintype ns] [Fintype p]
    [Nonempty p] (A : Matrix nr ns ℂ) (W : Matrix nr nr ℂ) {X : Ω → Matrix ns p ℝ}
    (hX : IsRealGaussianMatrix μ X) :
    ∫ ω, (Fintype.card p : ℝ)⁻¹ * Complex.re (((A * (X ω).map Complex.ofReal)ᴴ * W *
        (A * (X ω).map Complex.ofReal)).trace) ∂μ =
      ∑ s : ns, Complex.re (dotProduct (star fun r ↦ A r s) (W *ᵥ fun r ↦ A r s)) := by
  simp_rw [avg_re_trace_conjTranspose_mul_mul_eq_re_hutchinsonMatrixEst]
  rw [integral_re_hutchinsonMatrixEst_gaussian_eq_re_trace (Aᴴ * W * A) hX,
    sum_re_dotProduct_star_mulVec_eq_re_trace]

/-- **Simultaneous-sources Rademacher exact `1 / |p|` variance (``)**. -/
theorem variance_simultaneous_weighted_trace_rademacher [Fintype nr] [Fintype ns] [DecidableEq ns]
    [Fintype p] [Nonempty p] (A : Matrix nr ns ℂ) {W : Matrix nr nr ℂ} (hW : W.IsHermitian)
    {X : Ω → Matrix ns p ℝ} (hX : IsRademacherMatrix μ X) :
    variance (fun ω ↦ (Fintype.card p : ℝ)⁻¹ * Complex.re (((A * (X ω).map Complex.ofReal)ᴴ * W *
        (A * (X ω).map Complex.ofReal)).trace)) μ =
      (2 * ∑ s₁ : ns, ∑ s₂ : ns, ((Aᴴ * W * A).map Complex.re).offDiagPart s₁ s₂ ^ 2) /
        Fintype.card p := by
  simp_rw [avg_re_trace_conjTranspose_mul_mul_eq_re_hutchinsonMatrixEst]
  exact variance_re_hutchinsonMatrixEst_rademacher
    (Matrix.isHermitian_conjTranspose_mul_mul A hW) hX

open scoped Matrix.Norms.Frobenius in
/-- **Simultaneous-sources Rademacher Frobenius variance bound** for Hermitian `W`. -/
theorem variance_simultaneous_weighted_trace_rademacher_le [Fintype nr] [Fintype ns] [Fintype p]
    [Nonempty p] (A : Matrix nr ns ℂ) {W : Matrix nr nr ℂ} (hW : W.IsHermitian)
    {X : Ω → Matrix ns p ℝ} (hX : IsRademacherMatrix μ X) :
    variance (fun ω ↦ (Fintype.card p : ℝ)⁻¹ * Complex.re (((A * (X ω).map Complex.ofReal)ᴴ * W *
        (A * (X ω).map Complex.ofReal)).trace)) μ ≤ 2 * ‖Aᴴ * W * A‖ ^ 2 / Fintype.card p := by
  simp_rw [avg_re_trace_conjTranspose_mul_mul_eq_re_hutchinsonMatrixEst]
  exact variance_re_hutchinsonMatrixEst_rademacher_le
    (Matrix.isHermitian_conjTranspose_mul_mul A hW) hX

/-- **Simultaneous-sources Gaussian exact `1 / |p|` variance (``)**. -/
theorem variance_simultaneous_weighted_trace_gaussian [Fintype nr] [Fintype ns] [Fintype p]
    [Nonempty p] (A : Matrix nr ns ℂ) {W : Matrix nr nr ℂ} (hW : W.IsHermitian)
    {X : Ω → Matrix ns p ℝ} (hX : IsRealGaussianMatrix μ X) :
    variance (fun ω ↦ (Fintype.card p : ℝ)⁻¹ * Complex.re (((A * (X ω).map Complex.ofReal)ᴴ * W *
        (A * (X ω).map Complex.ofReal)).trace)) μ =
      (2 * ∑ s₁ : ns, ∑ s₂ : ns, ((Aᴴ * W * A) s₁ s₂).re ^ 2) / Fintype.card p := by
  simp_rw [avg_re_trace_conjTranspose_mul_mul_eq_re_hutchinsonMatrixEst]
  exact variance_re_hutchinsonMatrixEst_gaussian
    (Matrix.isHermitian_conjTranspose_mul_mul A hW) hX

open scoped Matrix.Norms.Frobenius in
/-- **Simultaneous-sources Gaussian Frobenius variance bound** for Hermitian `W`. -/
theorem variance_simultaneous_weighted_trace_gaussian_le [Fintype nr] [Fintype ns] [Fintype p]
    [Nonempty p] (A : Matrix nr ns ℂ) {W : Matrix nr nr ℂ} (hW : W.IsHermitian)
    {X : Ω → Matrix ns p ℝ} (hX : IsRealGaussianMatrix μ X) :
    variance (fun ω ↦ (Fintype.card p : ℝ)⁻¹ * Complex.re (((A * (X ω).map Complex.ofReal)ᴴ * W *
        (A * (X ω).map Complex.ofReal)).trace)) μ ≤ 2 * ‖Aᴴ * W * A‖ ^ 2 / Fintype.card p := by
  simp_rw [avg_re_trace_conjTranspose_mul_mul_eq_re_hutchinsonMatrixEst]
  exact variance_re_hutchinsonMatrixEst_gaussian_le
    (Matrix.isHermitian_conjTranspose_mul_mul A hW) hX

end SimultaneousSourcesStochastic

/-! ### 5. Line 243 Discrepancy Counterexample, Repaired Identity, and `Fin 2` Witness -/

section ErrataAndWitnesses

open scoped Matrix.Norms.Frobenius

variable {nr ns p : Type*}

/-- **Repaired line 243 identity**: averaging the squared Euclidean norms of the columns of `A * X`
equals `(Fintype.card p : ℝ)⁻¹ * ‖A * X‖ ^ 2`. -/
theorem avg_col_norm_sq_mul_eq_avg_frobenius_norm_sq [Fintype nr] [Fintype ns] [Fintype p]
    (A : Matrix nr ns ℝ) (X : Matrix ns p ℝ) :
    (Fintype.card p : ℝ)⁻¹ * ∑ k : p, (Real.sqrt (∑ r : nr, ((A *ᵥ fun s ↦ X s k) r) ^ 2)) ^ 2 =
      (Fintype.card p : ℝ)⁻¹ * ‖A * X‖ ^ 2 := by
  rw [frobenius_norm_sq_mul_eq_sum_col_normSq]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Discrepancy counterexample for line 243**: taking `1 × 1` matrices `A = [[2]]` and `X = [[1]]`
(entries in `{-1, 1}`), omitting the square on `‖A x_i‖₂` yields `2 ≠ 4 = ‖A * X‖_F^2`. -/
theorem line243_norm_not_sq_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℝ))
    let X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ : Fin 1 ↦ (1 : ℝ))
    (∀ i j, X i j = 1 ∨ X i j = -1) ∧
      (∑ i : Fin 1, Real.sqrt (∑ r : Fin 1, ((A *ᵥ fun s ↦ X s i) r) ^ 2) ≠
        ∑ r : Fin 1, ∑ k : Fin 1, (A * X) r k ^ 2) ∧
      ((Fintype.card (Fin 1) : ℝ)⁻¹ *
          ∑ i : Fin 1, Real.sqrt (∑ r : Fin 1, ((A *ᵥ fun s ↦ X s i) r) ^ 2) ≠
        (Fintype.card (Fin 1) : ℝ)⁻¹ * ‖A * X‖ ^ 2) := by
  dsimp only
  refine ⟨fun _ _ ↦ Or.inl rfl, ?_, ?_⟩
  · simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]; norm_num
  · rw [frobenius_norm_sq_eq_sum_sq]; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]; norm_num

/-- Concrete nontrivial `Fin 2` Rademacher simultaneous-sources witness (`2 × 2` complex
forward operator `A`, `2 × 2` Hermitian weight `W`, and `p = 2` simultaneous sources),
verifying unbiasedness (`= 10`) and exact halved variance (`= 64 / 2 = 32`). -/
theorem exists_simultaneous_sources_fin_two_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (A : Matrix (Fin 2) (Fin 2) ℂ) (W : Matrix (Fin 2) (Fin 2) ℂ)
      (X : Ω → Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure μ ∧ W.IsHermitian ∧ IsRademacherMatrix μ X ∧
        (∫ ω, (Fintype.card (Fin 2) : ℝ)⁻¹ * Complex.re (((A * (X ω).map Complex.ofReal)ᴴ * W *
          (A * (X ω).map Complex.ofReal)).trace) ∂μ = 10) ∧
        variance (fun ω ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ *
          Complex.re (((A * (X ω).map Complex.ofReal)ᴴ * W *
            (A * (X ω).map Complex.ofReal)).trace)) μ = 32 := by
  let μ : Measure (Fin 2 × Fin 2 → ℝ) :=
    Measure.pi fun _ : Fin 2 × Fin 2 ↦ TauCeti.Probability.rademacherMeasure
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 1 else 2
  let X : (Fin 2 × Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun ω ↦ Matrix.of fun i j ↦ ω (i, j)
  have hX : IsRademacherMatrix μ X := isRademacherMatrix_pi
  refine ⟨Fin 2 × Fin 2 → ℝ, inferInstance, inferInstance, μ, A, 1, X, inferInstance,
    Matrix.isHermitian_one, hX, ?_, ?_⟩
  · rw [integral_simultaneous_weighted_trace_rademacher A 1 hX]
    simp [Matrix.one_mulVec, Fin.sum_univ_two, dotProduct, A, map_ofNat]; norm_num
  · rw [variance_simultaneous_weighted_trace_rademacher A Matrix.isHermitian_one hX]
    have hmat : Aᴴ * 1 * A = Matrix.of fun i j : Fin 2 ↦ if i = j then (5 : ℂ) else 4 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat] <;>
        norm_num
    rw [hmat]; simp [Fin.sum_univ_two]; norm_num

end ErrataAndWitnesses

end

end Papers.arxiv_2102_06014
