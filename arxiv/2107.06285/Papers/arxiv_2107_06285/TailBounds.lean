module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "T product
   Tensors Part I: Inequalities", arXiv:2107.06285 (arXiv:2107.06285v2),
   https://arxiv.org/abs/2107.06285. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2107_06285.LiebConcavity

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Exponential.Log

/-!
# Tail Bounds by Concatenation of Lieb's Concavity

This module formalizes Section 4 of Shih Yu Chang and Yimin Wei, *T-product Tensors—Part I:
Inequalities* (`arXiv:2107.06285v2`, `T-Product_I_Inequalities_0810.tex`), under standard Lean
axioms.

## Source correspondence

- Lemma 12 (Laplace transform method, eigenvalue version, Section 4.1):
  `laplace_transform_eigenvalue_at`, `laplace_transform_eigenvalue`.
- Lemma 13 (Markov's inequality for random vectors, Section 4.1): `markov_random_vector`.
- Lemma 14 (Laplace transform method, eigentuple version, Section 4.1, repaired):
  `laplace_transform_eigentuple_fourier_at`, `laplace_transform_eigentuple_fourier`,
  `laplace_transform_eigentuple_spatial_at`, `laplace_transform_eigentuple_spatial`.
- Lemma 15 (subadditivity of tensor CGFs, Section 4.2):
  `subadditivity_tensor_cgfs_shift`, `subadditivity_tensor_cgfs`.
- Theorem 1.6 (master tail bound for independent sums, eigenvalue version, Sections 1.2 and 4.2):
  `master_tail_bound_eigenvalue`.
- Corollaries 3 & 4 (Section 4.2):
  `cor_master_tail_bound_eigenvalue_dom`, `cor_master_tail_bound_eigenvalue_avg`.
- Theorem 1.7 (master tail bound, eigentuple version, Sections 1.2 and 4.2),
  Corollary 5, and Corollary 6 (Section 4.2):
  `master_tail_bound_eigentuple_fourier`, `master_tail_bound_eigentuple_spatial`,
  `cor_master_tail_bound_eigentuple_dom_fourier`, `cor_master_tail_bound_eigentuple_dom_spatial`,
  `cor_master_tail_bound_eigentuple_avg_fourier`, `cor_master_tail_bound_eigentuple_avg_spatial`.
- Intended-domain non-vacuity witness: `nonvacuous_tail_bounds_witness`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2107_06285

/-! ### 1. Hermitian Closure, Spectral Mapping, and Trace-Eigenvalue Bounds -/

/-- A finite sum of Hermitian T-product tensors is Hermitian. -/
theorem isTHermitian_finset_sum {ι : Type*} {m p : ℕ} (s : Finset ι)
    {A : ι → TTensor m m p} (hA : ∀ i ∈ s, (A i).IsTHermitian) :
    (∑ i ∈ s, A i).IsTHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, TTensor.isTHermitian_iff_bcirc, bcirc_zero]
      exact Matrix.isHermitian_zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, TTensor.isTHermitian_iff_bcirc, bcirc_add]
      exact ((TTensor.isTHermitian_iff_bcirc _).mp (hA a (Finset.mem_insert_self a s))).add
        ((TTensor.isTHermitian_iff_bcirc _).mp
          (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)))

private lemma isTHermitian_smul_real {m p : ℕ} {A : TTensor m m p} (hA : A.IsTHermitian) (r : ℝ) :
    (r • A).IsTHermitian := by
  rw [TTensor.isTHermitian_iff_bcirc, bcirc_smul_real, Matrix.IsHermitian,
    Matrix.conjTranspose_smul, star_trivial, ((TTensor.isTHermitian_iff_bcirc A).mp hA).eq]

private lemma isTHermitian_add {m p : ℕ} {A B : TTensor m m p} (hA : A.IsTHermitian)
    (hB : B.IsTHermitian) : (A + B).IsTHermitian := by
  rw [TTensor.isTHermitian_iff_bcirc, bcirc_add]
  exact ((TTensor.isTHermitian_iff_bcirc A).mp hA).add ((TTensor.isTHermitian_iff_bcirc B).mp hB)

private lemma isTHermitian_log {m p : ℕ} [NeZero p] {A : TTensor m m p} (hA : A.IsTHermitian) :
    A.log.IsTHermitian := TTensor.log_eq_cfcTensor A ▸ isTHermitian_cfcTensor Real.log hA

private lemma isTPD_finset_sum {ι : Type*} {m p : ℕ} {s : Finset ι} (hs : s.Nonempty)
    {A : ι → TTensor m m p} (hA : ∀ i ∈ s, (A i).IsTPD) : (∑ i ∈ s, A i).IsTPD := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simpa using hA a (Finset.mem_insert_self a ∅)
      · rw [TTensor.isTPD_iff_bcirc, bcirc_add]
        exact ((TTensor.isTPD_iff_bcirc _).mp (hA a (Finset.mem_insert_self a s))).add
          ((TTensor.isTPD_iff_bcirc _).mp (ih hne fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)))

private lemma aemeasurable_smul_ttensor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m p : ℕ} {X : Ω → TTensor m m p} (hXm : AEMeasurable X μ) (t : ℝ) :
    AEMeasurable (fun ω ↦ t • X ω) μ :=
  (continuous_const_smul t).measurable.comp_aemeasurable hXm

private lemma isTPD_integral_exp_smul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m p : ℕ} {X : Ω → TTensor m m p}
    (hXm : AEMeasurable X μ) (hXH : ∀ᵐ ω ∂μ, (X ω).IsTHermitian)
    {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) (t : ℝ) : (∫ ω, (t • X ω).exp ∂μ).IsTPD :=
  isTPD_integral_exp_of_ae_norm_le (aemeasurable_smul_ttensor hXm t)
    (hXH.mono fun _ hH ↦ isTHermitian_smul_real hH t) (b := |t| * b)
    (hXb.mono fun _ hb ↦ by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg t))

/-- The average `(n : ℝ)⁻¹ • ∑ i, ∫ ω, (t • X i ω).exp ∂μ` is TPD for `[NeZero n]` and
a.e. Hermitian norm-bounded `X i`. -/
theorem isTPD_avg_integral_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m p : ℕ} [NeZero n] {X : Fin n → Ω → TTensor m m p}
    (hXm : ∀ i : Fin n, AEMeasurable (X i) μ) (hXH : ∀ i : Fin n, ∀ᵐ ω ∂μ, (X i ω).IsTHermitian)
    {b : Fin n → ℝ} (hXb : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i) (t : ℝ) :
    ((n : ℝ)⁻¹ • ∑ i : Fin n, ∫ ω, (t • X i ω).exp ∂μ).IsTPD := by
  rw [TTensor.isTPD_iff_bcirc, bcirc_smul_real]
  exact ((TTensor.isTPD_iff_bcirc _).mp (isTPD_finset_sum Finset.univ_nonempty fun i _ ↦
    isTPD_integral_exp_smul (hXm i) (hXH i) (hXb i) t)).smul
      (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)))

private lemma maxEigenvalue_congr {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by subst h; rfl

private lemma maxEigenvalue_cfc_of_monotoneOn {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : MonotoneOn f (spectrum ℝ A)) :
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f A)).maxEigenvalue =
      f hA.maxEigenvalue := by
  set hM := Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f A)
  have hspec : spectrum ℝ (cfc f A) = f '' spectrum ℝ A :=
    cfc_map_spectrum f A (Matrix.isHermitian_iff_isSelfAdjoint.mp hA)
      (A.finite_real_spectrum.continuousOn f)
  have hmax_mem : hA.maxEigenvalue ∈ spectrum ℝ A := by
    rw [hA.maxEigenvalue_def,
      ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hA ⟨0, Fintype.card_pos⟩]
    exact hA.eigenvalues_mem_spectrum_real _
  refine le_antisymm ?_ ?_
  · rw [hM.maxEigenvalue_eq_sSup_range]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    have hmem : hM.eigenvalues i ∈ spectrum ℝ (cfc f A) := hM.eigenvalues_mem_spectrum_real i
    rw [hspec] at hmem; rcases hmem with ⟨μ, hμ, hμ_eq⟩; rw [← hμ_eq]
    have hμ_le : μ ≤ hA.maxEigenvalue := by
      rw [hA.spectrum_real_eq_range_eigenvalues] at hμ
      rcases hμ with ⟨j, rfl⟩; exact hA.eigenvalues_le_maxEigenvalue j
    exact hf hμ hmax_mem hμ_le
  · have hfmem : f hA.maxEigenvalue ∈ spectrum ℝ (cfc f A) := hspec ▸ ⟨_, hmax_mem, rfl⟩
    rw [hM.spectrum_real_eq_range_eigenvalues] at hfmem
    rcases hfmem with ⟨j, hj⟩; rw [← hj]; exact hM.eigenvalues_le_maxEigenvalue j

private lemma smul_matrix_eq_cfc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (r : ℝ) : r • A = cfc (fun x : ℝ ↦ r * x) A := by
  have hfun : (fun x : ℝ ↦ r * x) = fun x ↦ (fun _ ↦ r) x * id x := rfl
  rw [hfun, cfc_mul (fun _ : ℝ ↦ r) id A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),
    cfc_const r A hA.isSelfAdjoint, cfc_id ℝ A (ha := hA.isSelfAdjoint),
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]

private lemma maxEigenvalue_exp_eq {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    hA.posDef_exp.isHermitian.maxEigenvalue = Real.exp hA.maxEigenvalue := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  have heq : NormedSpace.exp A = cfc Real.exp A :=
    (CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint).symm
  rw [maxEigenvalue_congr heq _ (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))]
  exact maxEigenvalue_cfc_of_monotoneOn hA (Real.exp_monotone.monotoneOn _)

private lemma maxEigenvalue_smul_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {r : ℝ} (hr : 0 ≤ r) (hrA : (r • A).IsHermitian) :
    hrA.maxEigenvalue = r * hA.maxEigenvalue := by
  rw [maxEigenvalue_congr (smul_matrix_eq_cfc hA r) _
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))]
  exact maxEigenvalue_cfc_of_monotoneOn hA fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h hr

private lemma maxEigenvalue_le_re_trace_of_posSemidef {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    hA.isHermitian.maxEigenvalue ≤ A.trace.re := by
  let idx : ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) ⟨0, Fintype.card_pos⟩
  have htr : A.trace.re = ∑ i : ι, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]; simp
  rw [htr, hA.isHermitian.maxEigenvalue_def,
    ← hA.isHermitian.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩]
  exact Finset.single_le_sum (f := fun i ↦ hA.isHermitian.eigenvalues i)
    (fun i _ ↦ hA.eigenvalues_nonneg i) (Finset.mem_univ idx)

private lemma lambdaMax_exp_eq {m p : ℕ} [NeZero m] [NeZero p] {C : TTensor m m p}
    (hC : C.IsTHermitian) :
    C.exp.lambdaMax hC.isTPD_exp.isTHermitian = Real.exp (C.lambdaMax hC) := by
  have hbC := (TTensor.isTHermitian_iff_bcirc C).mp hC
  rw [TTensor.lambdaMax_def, TTensor.lambdaMax_def,
    maxEigenvalue_congr (bcirc_exp C) _ hbC.posDef_exp.isHermitian]
  exact maxEigenvalue_exp_eq hbC

private lemma lambdaMax_log_eq {m p : ℕ} [NeZero m] [NeZero p] {Y : TTensor m m p} (hY : Y.IsTPD) :
    Y.log.lambdaMax (isTHermitian_log hY.isTHermitian) =
      Real.log (Y.lambdaMax hY.isTHermitian) := by
  have hbY := (TTensor.isTPD_iff_bcirc Y).mp hY
  have hspec_pos : spectrum ℝ (bcirc Y) ⊆ Set.Ioi 0 := by
    rw [hbY.isHermitian.spectrum_real_eq_range_eigenvalues, Set.range_subset_iff]
    exact fun i ↦ hbY.eigenvalues_pos i
  rw [TTensor.lambdaMax_def, TTensor.lambdaMax_def,
    maxEigenvalue_congr (bcirc_log hY.isTHermitian) _
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))]
  exact maxEigenvalue_cfc_of_monotoneOn hbY.isHermitian
    (Real.strictMonoOn_log.monotoneOn.mono hspec_pos)

private lemma lambdaMax_smul_nonneg {m p : ℕ} [NeZero m] [NeZero p] {C : TTensor m m p}
    (hC : C.IsTHermitian) {r : ℝ} (hr : 0 ≤ r) :
    (r • C).lambdaMax (isTHermitian_smul_real hC r) = r * C.lambdaMax hC := by
  have hbC := (TTensor.isTHermitian_iff_bcirc C).mp hC
  have hrC : (r • bcirc C).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hbC.eq]
  rw [TTensor.lambdaMax_def, TTensor.lambdaMax_def,
    maxEigenvalue_congr (bcirc_smul_real r C) _ hrC]
  exact maxEigenvalue_smul_nonneg hbC hr hrC

private lemma re_trace_nonneg_of_isTPSD {m p : ℕ} {Y : TTensor m m p} (hY : Y.IsTPSD) :
    0 ≤ Y.trace.re := by
  have hbY := (TTensor.isTPSD_iff_bcirc Y).mp hY
  rw [TTensor.trace_def, hbY.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using hbY.eigenvalues_nonneg i

private lemma lambdaMax_le_re_trace_of_isTPSD {m p : ℕ} [NeZero m] [NeZero p]
    {Y : TTensor m m p} (hY : Y.IsTPSD) : Y.lambdaMax hY.isTHermitian ≤ Y.trace.re := by
  rw [TTensor.lambdaMax_def, TTensor.trace_def]
  exact maxEigenvalue_le_re_trace_of_posSemidef ((TTensor.isTPSD_iff_bcirc Y).mp hY)

private lemma re_trace_le_mul_lambdaMax {m p : ℕ} [NeZero m] [NeZero p]
    {Y : TTensor m m p} (hY : Y.IsTHermitian) : Y.trace.re ≤ (m * p : ℝ) * Y.lambdaMax hY := by
  have hbY := (TTensor.isTHermitian_iff_bcirc Y).mp hY
  rw [TTensor.trace_def, TTensor.lambdaMax_def, hbY.trace_eq_sum_eigenvalues, Complex.re_sum]
  calc
    ∑ i : Fin p × Fin m, ((hbY.eigenvalues i : ℂ)).re
      = ∑ i : Fin p × Fin m, hbY.eigenvalues i := by simp
    _ ≤ ∑ _i : Fin p × Fin m, hbY.maxEigenvalue :=
        Finset.sum_le_sum fun i _ ↦ hbY.eigenvalues_le_maxEigenvalue i
    _ = (m * p : ℝ) * hbY.maxEigenvalue := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma sum_exp_dMax_le_re_trace_exp {m p : ℕ} [NeZero m] [NeZero p]
    {C : TTensor m m p} (hC : C.IsTHermitian) {t : ℝ} (ht : 0 ≤ t) :
    ∑ k : Fin p, Real.exp (t * (vecDFT (C.dMax hC) k).re) ≤ ((t • C).exp.trace).re := by
  have hk := (isTHermitian_iff_fourierSlice C).mp hC
  rw [trace_eq_sum_trace_fourierSlice, Complex.re_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have htk : (t • fourierSlice C k).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, (hk k).eq]
  rw [fourierSlice_exp, fourierSlice_smul_real, vecDFT_dMax, Complex.ofReal_re,
    ← maxEigenvalue_smul_nonneg (hk k) ht htk, ← maxEigenvalue_exp_eq htk]
  exact maxEigenvalue_le_re_trace_of_posSemidef htk.posDef_exp.posSemidef

private lemma re_vecDFT_vecExpOdot_real {p : ℕ} [NeZero p] {bvec : Fin p → ℂ}
    (hb : ∀ j : Fin p, (vecDFT bvec j).im = 0) (t : ℝ) (j : Fin p) :
    (vecDFT (vecExpOdot (t • bvec)) j).re = Real.exp (t * (vecDFT bvec j).re) := by
  have hsmul : t • bvec = (t : ℂ) • bvec := funext fun k ↦ by simp [Complex.real_smul]
  have hreal : vecDFT bvec j = ((vecDFT bvec j).re : ℂ) := Complex.ext rfl (by simp [hb j])
  rw [vecDFT_vecExpOdot, hsmul, vecDFT_smul, Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [hreal]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_re]

private lemma re_vecExpOdot_le_inv_sum_exp {p : ℕ} [NeZero p] {bvec : Fin p → ℂ}
    (hb : ∀ j : Fin p, (vecDFT bvec j).im = 0) (t : ℝ) (j : Fin p) :
    (vecExpOdot (t • bvec) j).re ≤
      (p : ℝ)⁻¹ * ∑ l : Fin p, Real.exp (t * (vecDFT bvec l).re) := by
  have hsmul : t • bvec = (t : ℂ) • bvec := funext fun k ↦ by simp [Complex.real_smul]
  have hidft : vecExpOdot (t • bvec) j =
      (p : ℂ)⁻¹ * ∑ l : Fin p, ((Real.exp (t * (vecDFT bvec l).re) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (l : ℂ) / (p : ℂ)) := by
    rw [← congrFun (vecIDFT_vecDFT (vecExpOdot (t • bvec))) j, vecIDFT_apply]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_; congr 1
    have hreal : vecDFT bvec l = ((vecDFT bvec l).re : ℂ) := Complex.ext rfl (by simp [hb l])
    rw [vecDFT_vecExpOdot, hsmul, vecDFT_smul, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [hreal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
  refine (Complex.re_le_norm _).trans ?_
  rw [hidft, norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)) (inv_nonneg.mpr (Nat.cast_nonneg p))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp,
    show (2 * Real.pi * Complex.I * (j : ℂ) * (l : ℂ) / (p : ℂ)).re = 0 by
      rw [show 2 * Real.pi * Complex.I * (j : ℂ) * (l : ℂ) / (p : ℂ) =
          (((2 * Real.pi * (j : ℝ) * (l : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) by
        push_cast; ring]; simp,
    Real.exp_zero, mul_one]

private lemma integrable_re_trace_exp_smul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m p : ℕ} {X : Ω → TTensor m m p} (hXm : AEMeasurable X μ)
    {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) (t : ℝ) :
    Integrable (fun ω ↦ ((t • X ω).exp.trace).re) μ := by
  have h := integrable_re_trace_exp_add_of_ae_norm_le (0 : TTensor m m p)
    (aemeasurable_smul_ttensor hXm t) (b := |t| * b) (by
      filter_upwards [hXb] with ω hb
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg t))
  simpa only [zero_add] using h

/-! ### 2. Laplace Transform Method and Vector Markov Inequality (Section 4.1) -/

/-- **Lemma 12 (Laplace transform method, eigenvalue version, fixed `t > 0`)**:
`P(λ_max(X) ≥ θ) ≤ exp(-θ t) * E[Re Tr(exp(t X))]`. -/
theorem laplace_transform_eigenvalue_at {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m p : ℕ} [NeZero m] [NeZero p] {X : Ω → TTensor m m p}
    (hXm : AEMeasurable X μ) (hXH : ∀ ω, (X ω).IsTHermitian)
    {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) (θ : ℝ) {t : ℝ} (ht : 0 < t) :
    (μ {ω | θ ≤ (X ω).lambdaMax (hXH ω)}).toReal ≤
      Real.exp (-θ * t) * ∫ ω, ((t • X ω).exp.trace).re ∂μ := by
  have hsub : {ω | θ ≤ (X ω).lambdaMax (hXH ω)} ⊆
      {ω | Real.exp (θ * t) ≤ ((t • X ω).exp.trace).re} := by
    intro ω hω
    have htH : (t • X ω).IsTHermitian := isTHermitian_smul_real (hXH ω) t
    have h1 : Real.exp (θ * t) ≤ Real.exp (t * (X ω).lambdaMax (hXH ω)) :=
      Real.exp_le_exp.mpr (by nlinarith [Set.mem_ofPred.mp hω])
    have h2 : Real.exp (t * (X ω).lambdaMax (hXH ω)) = (t • X ω).exp.lambdaMax
        htH.isTPD_exp.isTHermitian := by
      rw [lambdaMax_exp_eq htH, lambdaMax_smul_nonneg (hXH ω) ht.le]
    exact h1.trans (h2.le.trans (lambdaMax_le_re_trace_of_isTPSD htH.isTPD_exp.isTPSD))
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦
      re_trace_nonneg_of_isTPSD (isTHermitian_smul_real (hXH ω) t).isTPD_exp.isTPSD)
    (integrable_re_trace_exp_smul hXm hXb t) (Real.exp (θ * t))
  rw [MeasureTheory.measureReal_def] at hmarkov
  have hmul : Real.exp (θ * t) * (μ {ω | θ ≤ (X ω).lambdaMax (hXH ω)}).toReal ≤
      ∫ ω, ((t • X ω).exp.trace).re ∂μ :=
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub))
      (Real.exp_pos _).le).trans hmarkov
  have hprod := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (-θ * t)).le
  rwa [← mul_assoc, ← Real.exp_add, show -θ * t + θ * t = 0 by ring, Real.exp_zero, one_mul] at
    hprod

/-- **Lemma 12 (Laplace transform method, eigenvalue version)**:
`P(λ_max(X) ≥ θ) ≤ ⨅ t > 0, exp(-θ t) * E[Re Tr(exp(t X))]`. -/
theorem laplace_transform_eigenvalue {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m p : ℕ} [NeZero m] [NeZero p] {X : Ω → TTensor m m p}
    (hXm : AEMeasurable X μ) (hXH : ∀ ω, (X ω).IsTHermitian)
    {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) (θ : ℝ) :
    (μ {ω | θ ≤ (X ω).lambdaMax (hXH ω)}).toReal ≤
      ⨅ t : {t : ℝ // 0 < t}, Real.exp (-θ * t.1) * ∫ ω, ((t.1 • X ω).exp.trace).re ∂μ := by
  have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, zero_lt_one⟩⟩
  exact le_ciInf fun t ↦ laplace_transform_eigenvalue_at hXm hXH hXb θ t.2

/-- **Lemma 13 (Markov's inequality for random vectors)**:
for nonnegative integrable `X : Ω → Fin p → ℝ` and `a > 0`,
`P(∀ i, a i ≤ X i) ≤ min_i (E[X i] / a i)`. -/
theorem markov_random_vector {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {p : ℕ} [NeZero p] {X : Ω → Fin p → ℝ} (hXint : ∀ i : Fin p, Integrable (fun ω ↦ X ω i) μ)
    (hXnn : ∀ᵐ ω ∂μ, ∀ i : Fin p, 0 ≤ X ω i) {a : Fin p → ℝ} (ha : ∀ i : Fin p, 0 < a i) :
    (μ {ω | ∀ i : Fin p, a i ≤ X ω i}).toReal ≤
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin p ↦ (∫ ω, X ω i ∂μ) / a i) := by
  rw [Finset.le_inf'_iff]; intro i _
  have hsub : {ω | ∀ j : Fin p, a j ≤ X ω j} ⊆ {ω | a i ≤ X ω i} := fun _ hω ↦ hω i
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (hXnn.mono fun _ h ↦ h i) (hXint i) (a i)
  rw [MeasureTheory.measureReal_def] at hmarkov
  rw [le_div_iff₀ (ha i), mul_comm]
  exact (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)) (ha i).le).trans hmarkov

/-- **Lemma 14 (Laplace transform method, eigentuple version, Fourier form, fixed `t > 0`)**:
`P(bvec ≤_F d_max(X)) ≤ min_j (E[Re Tr(exp(t X))] / Re(vecDFT (vecExpOdot (t • bvec)) j))`. -/
theorem laplace_transform_eigentuple_fourier_at {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m p : ℕ} [NeZero m] [NeZero p] {X : Ω → TTensor m m p}
    (hXm : AEMeasurable X μ) (hXH : ∀ ω, (X ω).IsTHermitian)
    {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) {bvec : Fin p → ℂ}
    (hb : ∀ j : Fin p, (vecDFT bvec j).im = 0) {t : ℝ} (ht : 0 < t) :
    (μ {ω | fourierLE bvec ((X ω).dMax (hXH ω))}).toReal ≤
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin p ↦
        (∫ ω, ((t • X ω).exp.trace).re ∂μ) / (vecDFT (vecExpOdot (t • bvec)) j).re) := by
  have ha : ∀ j : Fin p, 0 < (vecDFT (vecExpOdot (t • bvec)) j).re := fun j ↦ by
    rw [re_vecDFT_vecExpOdot_real hb t j]; exact Real.exp_pos _
  have hsub : {ω | fourierLE bvec ((X ω).dMax (hXH ω))} ⊆
      {ω | ∀ j : Fin p, (vecDFT (vecExpOdot (t • bvec)) j).re ≤ ((t • X ω).exp.trace).re} := by
    intro ω hω j; rw [re_vecDFT_vecExpOdot_real hb t j]
    have h1 : Real.exp (t * (vecDFT bvec j).re) ≤
        Real.exp (t * (vecDFT ((X ω).dMax (hXH ω)) j).re) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (((fourierLE_iff _ _).mp hω).2 j) ht.le)
    have h2 : Real.exp (t * (vecDFT ((X ω).dMax (hXH ω)) j).re) ≤
        ∑ k : Fin p, Real.exp (t * (vecDFT ((X ω).dMax (hXH ω)) k).re) :=
      Finset.single_le_sum (f := fun k ↦ Real.exp (t * (vecDFT ((X ω).dMax (hXH ω)) k).re))
        (fun k _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j)
    exact h1.trans (h2.trans (sum_exp_dMax_le_re_trace_exp (hXH ω) ht.le))
  refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans ?_
  exact markov_random_vector (X := fun ω (_ : Fin p) ↦ ((t • X ω).exp.trace).re)
    (fun _ ↦ integrable_re_trace_exp_smul hXm hXb t)
    (Eventually.of_forall fun ω _ ↦
      re_trace_nonneg_of_isTPSD (isTHermitian_smul_real (hXH ω) t).isTPD_exp.isTPSD) ha

/-- **Lemma 14 (Laplace transform method, eigentuple version, Fourier form)**:
infimum over `t > 0` of the Fourier-denominator Laplace transform bound. -/
theorem laplace_transform_eigentuple_fourier {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m p : ℕ} [NeZero m] [NeZero p] {X : Ω → TTensor m m p}
    (hXm : AEMeasurable X μ) (hXH : ∀ ω, (X ω).IsTHermitian)
    {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) {bvec : Fin p → ℂ}
    (hb : ∀ j : Fin p, (vecDFT bvec j).im = 0) :
    (μ {ω | fourierLE bvec ((X ω).dMax (hXH ω))}).toReal ≤
      ⨅ t : {t : ℝ // 0 < t}, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin p ↦
        (∫ ω, ((t.1 • X ω).exp.trace).re ∂μ) / (vecDFT (vecExpOdot (t.1 • bvec)) j).re) := by
  have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, zero_lt_one⟩⟩
  exact le_ciInf fun t ↦ laplace_transform_eigentuple_fourier_at hXm hXH hXb hb t.2

/-- **Lemma 14 (Laplace transform method, eigentuple version, spatial, fixed `t > 0`)**:
when every spatial entry of `vecExpOdot (t • bvec)` has positive real part,
`P(bvec ≤_F d_max(X)) ≤ min_j (E[Re Tr(exp(t X))] / Re(vecExpOdot (t • bvec) j))`. -/
theorem laplace_transform_eigentuple_spatial_at {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m p : ℕ} [NeZero m] [NeZero p] {X : Ω → TTensor m m p}
    (hXm : AEMeasurable X μ) (hXH : ∀ ω, (X ω).IsTHermitian)
    {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) {bvec : Fin p → ℂ}
    (hb : ∀ j : Fin p, (vecDFT bvec j).im = 0) {t : ℝ} (ht : 0 < t)
    (htpos : ∀ j : Fin p, 0 < (vecExpOdot (t • bvec) j).re) :
    (μ {ω | fourierLE bvec ((X ω).dMax (hXH ω))}).toReal ≤
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin p ↦
        (∫ ω, ((t • X ω).exp.trace).re ∂μ) / (vecExpOdot (t • bvec) j).re) := by
  have hinv_le : (p : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos p))
  have hsub : {ω | fourierLE bvec ((X ω).dMax (hXH ω))} ⊆
      {ω | ∀ j : Fin p, (vecExpOdot (t • bvec) j).re ≤ ((t • X ω).exp.trace).re} := by
    intro ω hω j
    have h2 : ∑ l : Fin p, Real.exp (t * (vecDFT bvec l).re) ≤
        ∑ l : Fin p, Real.exp (t * (vecDFT ((X ω).dMax (hXH ω)) l).re) :=
      Finset.sum_le_sum fun l _ ↦
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (((fourierLE_iff _ _).mp hω).2 l) ht.le)
    have htr_nn : 0 ≤ ((t • X ω).exp.trace).re :=
      re_trace_nonneg_of_isTPSD (isTHermitian_smul_real (hXH ω) t).isTPD_exp.isTPSD
    calc
      (vecExpOdot (t • bvec) j).re
        ≤ (p : ℝ)⁻¹ * ∑ l : Fin p, Real.exp (t * (vecDFT bvec l).re) :=
          re_vecExpOdot_le_inv_sum_exp hb t j
      _ ≤ (p : ℝ)⁻¹ * ((t • X ω).exp.trace).re :=
          mul_le_mul_of_nonneg_left (h2.trans (sum_exp_dMax_le_re_trace_exp (hXH ω) ht.le))
            (inv_nonneg.mpr (Nat.cast_nonneg p))
      _ ≤ 1 * ((t • X ω).exp.trace).re := mul_le_mul_of_nonneg_right hinv_le htr_nn
      _ = ((t • X ω).exp.trace).re := one_mul _
  refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans ?_
  exact markov_random_vector (X := fun ω (_ : Fin p) ↦ ((t • X ω).exp.trace).re)
    (fun _ ↦ integrable_re_trace_exp_smul hXm hXb t)
    (Eventually.of_forall fun ω _ ↦
      re_trace_nonneg_of_isTPSD (isTHermitian_smul_real (hXH ω) t).isTPD_exp.isTPSD) htpos

/-- **Lemma 14 (Laplace transform method, eigentuple version, spatial, infimum form)**:
infimum over all `t > 0` where every spatial entry of `vecExpOdot (t • bvec)` has positive
real part. -/
theorem laplace_transform_eigentuple_spatial {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m p : ℕ} [NeZero m] [NeZero p] {X : Ω → TTensor m m p}
    (hXm : AEMeasurable X μ) (hXH : ∀ ω, (X ω).IsTHermitian)
    {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) {bvec : Fin p → ℂ}
    (hb : ∀ j : Fin p, (vecDFT bvec j).im = 0)
    (hne : ∃ t : ℝ, 0 < t ∧ ∀ j : Fin p, 0 < (vecExpOdot (t • bvec) j).re) :
    (μ {ω | fourierLE bvec ((X ω).dMax (hXH ω))}).toReal ≤
      ⨅ t : {t : ℝ // 0 < t ∧ ∀ j : Fin p, 0 < (vecExpOdot (t • bvec) j).re},
        Finset.univ.inf' Finset.univ_nonempty (fun j : Fin p ↦
          (∫ ω, ((t.1 • X ω).exp.trace).re ∂μ) / (vecExpOdot (t.1 • bvec) j).re) := by
  obtain ⟨t₀, ht₀⟩ := hne
  have : Nonempty {t : ℝ // 0 < t ∧ ∀ j : Fin p, 0 < (vecExpOdot (t • bvec) j).re} := ⟨⟨t₀, ht₀⟩⟩
  exact le_ciInf fun t ↦ laplace_transform_eigentuple_spatial_at hXm hXH hXb hb t.2.1 t.2.2

/-! ### 3. Subadditivity of Tensor Cumulant-Generating Functions (Section 4.2) -/

private lemma continuous_ttensor_exp (m p : ℕ) :
    Continuous (TTensor.exp : TTensor m m p → TTensor m m p) := by
  let _ : NormedAlgebra ℚ (TTensor m m p) := .restrictScalars ℚ ℂ (TTensor m m p)
  rw [show (TTensor.exp : TTensor m m p → TTensor m m p) = NormedSpace.exp from
    funext TTensor.exp_def]
  exact NormedSpace.exp_continuous

private lemma continuous_re_trace_ttensor (m p : ℕ) :
    Continuous (fun C : TTensor m m p ↦ C.trace.re) := by
  rw [show (fun C : TTensor m m p ↦ C.trace.re) = fun C ↦ ∑ i : Fin p × Fin m, (bcirc C i i).re by
    ext C; rw [TTensor.trace_def, Matrix.trace, Complex.re_sum]; rfl]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    Complex.continuous_re.comp ((continuous_apply_apply i i).comp (continuous_bcirc m m p))

private lemma isClosed_isTHermitian (m p : ℕ) :
    IsClosed {C : TTensor m m p | C.IsTHermitian} := by
  have heq : {C : TTensor m m p | C.IsTHermitian} = {C | C.conjTranspose = C} :=
    Set.ext fun C ↦ TTensor.isTHermitian_def C
  rw [heq]
  exact isClosed_eq (LinearMap.continuous_of_finiteDimensional
    ({ toFun := TTensor.conjTranspose
       map_add' := fun _ _ ↦ bcirc_injective (by simp)
       map_smul' := fun _ _ ↦ bcirc_injective (by simp) } :
      TTensor m m p →ₗ[ℝ] TTensor m m p)) continuous_id

private lemma aemeasurable_finset_sum_ttensor {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m p : ℕ} (s : Finset ι) {f : ι → Ω → TTensor m m p} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
        funext fun ω ↦ Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma ae_isTHermitian_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m p : ℕ} (s : Finset ι) {f : ι → Ω → TTensor m m p}
    (hf : ∀ i ∈ s, ∀ᵐ ω ∂μ, (f i ω).IsTHermitian) :
    ∀ᵐ ω ∂μ, (∑ i ∈ s, f i ω).IsTHermitian :=
  ((ae_ball_iff s.countable_toSet).mpr hf).mono fun _ hω ↦ isTHermitian_finset_sum s hω

private lemma ae_norm_finset_sum_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m p : ℕ} (s : Finset ι) {f : ι → Ω → TTensor m m p}
    {b : ι → ℝ} (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖f i ω‖ ≤ b i) :
    ∀ᵐ ω ∂μ, ‖∑ i ∈ s, f i ω‖ ≤ ∑ i ∈ s, b i :=
  ((ae_ball_iff s.countable_toSet).mpr hb).mono fun _ hω ↦
    (norm_sum_le s fun i ↦ f i _).trans (Finset.sum_le_sum hω)

private lemma indepFun_sum_castSucc_last {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n m p : ℕ} {X : Fin (n + 1) → Ω → TTensor m m p}
    (hInd : iIndepFun X μ) (hXm : ∀ i : Fin (n + 1), AEMeasurable (X i) μ) (t : ℝ) :
    IndepFun (fun ω ↦ ∑ i : Fin n, t • X i.castSucc ω) (fun ω ↦ t • X (Fin.last n) ω) μ := by
  let Sset : Finset (Fin (n + 1)) := Finset.univ.image Fin.castSucc
  have hdisj : Disjoint Sset {Fin.last n} :=
    Finset.disjoint_singleton_right.mpr (by
      simp only [Sset, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact Fin.castSucc_ne_last)
  let lastIdx : ({Fin.last n} : Finset (Fin (n + 1))) := ⟨Fin.last n, Finset.mem_singleton_self _⟩
  let φ : (Sset → TTensor m m p) → TTensor m m p := fun g ↦ ∑ i : Sset, t • g i
  let ψ : (({Fin.last n} : Finset (Fin (n + 1))) → TTensor m m p) → TTensor m m p :=
    fun g ↦ t • g lastIdx
  have hcomp := (hInd.indepFun_finset₀ Sset {Fin.last n} hdisj hXm).comp
    (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_const_smul t).comp (continuous_apply i)).measurable
    ((continuous_const_smul t).comp (continuous_apply lastIdx)).measurable
  have heqL : φ ∘ (fun ω (i : Sset) ↦ X i ω) = fun ω ↦ ∑ i : Fin n, t • X i.castSucc ω := by
    ext ω; dsimp only [Function.comp_apply, φ]
    rw [Finset.sum_coe_sort Sset (fun i ↦ t • X i ω),
      Finset.sum_image (fun a _ b _ h ↦ Fin.castSucc_injective n h)]
  exact heqL ▸ hcomp

/-- **Lemma 15 (subadditivity of tensor CGFs, with deterministic Hermitian shift `A`)**:
`E[Re Tr(exp(A + ∑ i, t X_i))] ≤ Re Tr(exp(A + ∑ i, log E[exp(t X_i)]))`. -/
theorem subadditivity_tensor_cgfs_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m p : ℕ} [NeZero p] {X : Fin n → Ω → TTensor m m p}
    (hInd : iIndepFun X μ) (hXm : ∀ i : Fin n, AEMeasurable (X i) μ)
    (hXH : ∀ i : Fin n, ∀ᵐ ω ∂μ, (X i ω).IsTHermitian)
    {b : Fin n → ℝ} (hXb : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i)
    (t : ℝ) {A : TTensor m m p} (hA : A.IsTHermitian) :
    ∫ ω, ((A + ∑ i : Fin n, t • X i ω).exp.trace).re ∂μ ≤
      ((A + ∑ i : Fin n, (∫ ω, (t • X i ω).exp ∂μ).log).exp.trace).re := by
  induction n generalizing A with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, integral_const,
        MeasureTheory.probReal_univ, smul_eq_mul, one_mul, le_refl]
  | succ n ih =>
      let S : Ω → TTensor m m p := fun ω ↦ ∑ i : Fin n, t • X i.castSucc ω
      let Y : Ω → TTensor m m p := fun ω ↦ t • X (Fin.last n) ω
      have hSm : AEMeasurable S μ := aemeasurable_finset_sum_ttensor Finset.univ
        fun i _ ↦ aemeasurable_smul_ttensor (hXm i.castSucc) t
      have hYm : AEMeasurable Y μ := aemeasurable_smul_ttensor (hXm (Fin.last n)) t
      have hSH : ∀ᵐ ω ∂μ, (S ω).IsTHermitian := ae_isTHermitian_finset_sum Finset.univ
        fun i _ ↦ (hXH i.castSucc).mono fun _ hH ↦ isTHermitian_smul_real hH t
      have hYH : ∀ᵐ ω ∂μ, (Y ω).IsTHermitian :=
        (hXH (Fin.last n)).mono fun _ hH ↦ isTHermitian_smul_real hH t
      have hSb : ∀ᵐ ω ∂μ, ‖S ω‖ ≤ ∑ i : Fin n, |t| * b i.castSucc :=
        ae_norm_finset_sum_le Finset.univ fun i _ ↦ (hXb i.castSucc).mono fun _ hb ↦ by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg t)
      have hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ |t| * b (Fin.last n) :=
        (hXb (Fin.last n)).mono fun _ hb ↦ by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg t)
      have hmap_prod : μ.map (fun ω ↦ (S ω, Y ω)) = (μ.map S).prod (μ.map Y) :=
        (indepFun_iff_map_prod_eq_prod_map_map hSm hYm).mp
          (indepFun_sum_castSucc_last hInd hXm t)
      have : IsProbabilityMeasure (μ.map S) :=
        ⟨by rw [Measure.map_apply_of_aemeasurable hSm .univ, preimage_univ, measure_univ]⟩
      have : IsProbabilityMeasure (μ.map Y) :=
        ⟨by rw [Measure.map_apply_of_aemeasurable hYm .univ, preimage_univ, measure_univ]⟩
      let f : TTensor m m p × TTensor m m p → ℝ := fun q ↦ ((A + q.1 + q.2).exp.trace).re
      have hf_cont : Continuous f := (continuous_re_trace_ttensor m p).comp <|
        (continuous_ttensor_exp m p).comp <|
          (continuous_const.add continuous_fst).add continuous_snd
      have hf_prod_int : Integrable f ((μ.map S).prod (μ.map Y)) := by
        rw [← hmap_prod]
        refine (integrable_map_measure hf_cont.aestronglyMeasurable (hSm.prodMk hYm)).mpr ?_
        have hsum_b : ∀ᵐ ω ∂μ, ‖S ω + Y ω‖ ≤
            (∑ i : Fin n, |t| * b i.castSucc) + |t| * b (Fin.last n) := by
          filter_upwards [hSb, hYb] with ω h1 h2; exact (norm_add_le _ _).trans (add_le_add h1 h2)
        have hint := integrable_re_trace_exp_add_of_ae_norm_le A (hSm.add hYm) hsum_b
        have hfun : (f ∘ fun ω ↦ (S ω, Y ω)) = fun ω ↦ ((A + (S ω + Y ω)).exp.trace).re :=
          funext fun ω ↦ by simp only [Function.comp_apply, f, add_assoc]
        rwa [hfun]
      have hLHS_eq : ∫ ω, ((A + ∑ i : Fin (n + 1), t • X i ω).exp.trace).re ∂μ =
          ∫ s, (∫ y, ((A + s + y).exp.trace).re ∂(μ.map Y)) ∂(μ.map S) := by
        have hfun : (fun ω ↦ ((A + ∑ i : Fin (n + 1), t • X i ω).exp.trace).re) =
            fun ω ↦ f (S ω, Y ω) :=
          funext fun ω ↦ by simp only [f, S, Y, Fin.sum_univ_castSucc, add_assoc]
        calc
          ∫ ω, ((A + ∑ i : Fin (n + 1), t • X i ω).exp.trace).re ∂μ
            = ∫ ω, f (S ω, Y ω) ∂μ := by rw [hfun]
          _ = ∫ q, f q ∂(μ.map (fun ω ↦ (S ω, Y ω))) :=
              (integral_map (hSm.prodMk hYm) hf_cont.aestronglyMeasurable).symm
          _ = ∫ q, f q ∂((μ.map S).prod (μ.map Y)) := by rw [hmap_prod]
          _ = ∫ s, (∫ y, ((A + s + y).exp.trace).re ∂(μ.map Y)) ∂(μ.map S) :=
              integral_prod f hf_prod_int
      have hSH_map : ∀ᵐ s ∂(μ.map S), s.IsTHermitian :=
        (ae_map_iff hSm (isClosed_isTHermitian m p).measurableSet).mpr hSH
      have hYH_map : ∀ᵐ y ∂(μ.map Y), y.IsTHermitian :=
        (ae_map_iff hYm (isClosed_isTHermitian m p).measurableSet).mpr hYH
      have hYb_map : ∀ᵐ y ∂(μ.map Y), ‖y‖ ≤ |t| * b (Fin.last n) :=
        (ae_map_iff hYm (isClosed_le continuous_norm continuous_const).measurableSet).mpr hYb
      have hYexp_eq : ∫ y, y.exp ∂(μ.map Y) = ∫ ω, (Y ω).exp ∂μ :=
        integral_map hYm (continuous_ttensor_exp m p).aestronglyMeasurable
      set Klast : TTensor m m p := (∫ ω, (Y ω).exp ∂μ).log
      have hKlast_H : Klast.IsTHermitian :=
        isTHermitian_log (isTPD_integral_exp_of_ae_norm_le hYm hYH hYb).isTHermitian
      have hinner_le : ∀ᵐ s ∂(μ.map S),
          ∫ y, ((A + s + y).exp.trace).re ∂(μ.map Y) ≤ (((A + Klast) + s).exp.trace).re := by
        filter_upwards [hSH_map] with s hs
        have hlieb := cor_lieb_concavity_expectation (A := A + s) (isTHermitian_add hA hs)
          (X := id) aemeasurable_id hYH_map hYb_map
        dsimp only [id] at hlieb; rw [hYexp_eq] at hlieb
        simpa only [Klast, add_assoc, add_comm s Klast] using hlieb
      have hcontS : Continuous (fun s : TTensor m m p ↦ (((A + Klast) + s).exp.trace).re) :=
        (continuous_re_trace_ttensor m p).comp <|
          (continuous_ttensor_exp m p).comp (continuous_const.add continuous_id)
      have hRHS_map_int : Integrable (fun s ↦ (((A + Klast) + s).exp.trace).re) (μ.map S) :=
        (integrable_map_measure hcontS.aestronglyMeasurable hSm).mpr
          (integrable_re_trace_exp_add_of_ae_norm_le (A + Klast) hSm hSb)
      have hstep : ∫ ω, ((A + ∑ i : Fin (n + 1), t • X i ω).exp.trace).re ∂μ ≤
          ∫ ω, (((A + Klast) + S ω).exp.trace).re ∂μ := by
        rw [hLHS_eq]
        exact (integral_mono_ae hf_prod_int.integral_prod_left hRHS_map_int hinner_le).trans_eq
          (integral_map hSm hcontS.aestronglyMeasurable)
      have hIH := ih (X := fun i : Fin n ↦ X i.castSucc) (b := fun i : Fin n ↦ b i.castSucc)
        (hInd.precomp (Fin.castSucc_injective n)) (fun i ↦ hXm i.castSucc)
        (fun i ↦ hXH i.castSucc) (fun i ↦ hXb i.castSucc) (isTHermitian_add hA hKlast_H)
      refine hstep.trans (hIH.trans_eq ?_)
      congr 3; rw [Fin.sum_univ_castSucc]; dsimp only [Klast, Y]; abel

/-- **Lemma 15 (subadditivity of tensor CGFs)**:
`E[Re Tr(exp(∑ i, t X_i))] ≤ Re Tr(exp(∑ i, log E[exp(t X_i)]))`. -/
theorem subadditivity_tensor_cgfs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m p : ℕ} [NeZero p] {X : Fin n → Ω → TTensor m m p}
    (hInd : iIndepFun X μ) (hXm : ∀ i : Fin n, AEMeasurable (X i) μ)
    (hXH : ∀ i : Fin n, ∀ᵐ ω ∂μ, (X i ω).IsTHermitian)
    {b : Fin n → ℝ} (hXb : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i) (t : ℝ) :
    ∫ ω, ((∑ i : Fin n, t • X i ω).exp.trace).re ∂μ ≤
      ((∑ i : Fin n, (∫ ω, (t • X i ω).exp ∂μ).log).exp.trace).re := by
  have h0 : (0 : TTensor m m p).IsTHermitian := by
    rw [TTensor.isTHermitian_iff_bcirc, bcirc_zero]; exact Matrix.isHermitian_zero
  simpa only [zero_add] using subadditivity_tensor_cgfs_shift hInd hXm hXH hXb t h0

/-! ### 4. Finite-Sum Logarithm Concavity and Reusable Trace-Bound Combinators -/

private lemma smul_le_smul_of_nonneg_left_ttensor {m p : ℕ} {A B : TTensor m m p} (hAB : A ≤ B)
    {r : ℝ} (hr : 0 ≤ r) : r • A ≤ r • B := by
  rw [le_iff_bcirc_le, Matrix.le_iff] at hAB ⊢
  rw [bcirc_smul_real, bcirc_smul_real, ← smul_sub]; exact hAB.smul hr

private lemma add_le_add_left_ttensor {m p : ℕ} {A B : TTensor m m p} (h : A ≤ B)
    (C : TTensor m m p) : C + A ≤ C + B := by
  rw [le_iff_bcirc_le, bcirc_add, bcirc_add]
  exact add_le_add_right (le_iff_bcirc_le.mp h) (bcirc C)

private lemma posSemidef_finset_sum {ι κ : Type*} (t : Finset ι) {M : ι → Matrix κ κ ℂ}
    (hM : ∀ x ∈ t, (M x).PosSemidef) : (∑ x ∈ t, M x).PosSemidef := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert c t hc ih =>
      rw [Finset.sum_insert hc]
      exact (hM c (Finset.mem_insert_self c t)).add
        (ih fun x hx ↦ hM x (Finset.mem_insert_of_mem hx))

private lemma finset_sum_smul_log_le {ι : Type*} {m p : ℕ} [NeZero p] (s : Finset ι)
    {w : ι → ℝ} {Y : ι → TTensor m m p} (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hY : ∀ i ∈ s, (Y i).IsTPD) : ∑ i ∈ s, w i • (Y i).log ≤ (∑ i ∈ s, w i • Y i).log := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hw1
  | insert a s ha ih =>
      rw [Finset.sum_insert ha] at hw1
      have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
      have hws_nn : 0 ≤ ∑ i ∈ s, w i :=
        Finset.sum_nonneg fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
      have hwa_le : w a ≤ 1 := by linarith
      rcases hwa_le.eq_or_lt with hwa1 | hwa_lt
      · have hzero : ∀ i ∈ s, w i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)).mp
            (by linarith)
        have hs1 : ∑ i ∈ s, w i • (Y i).log = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, zero_smul]
        have hs2 : ∑ i ∈ s, w i • Y i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, zero_smul]
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hwa1, hs1, hs2]
        simp only [one_smul, add_zero, le_rfl]
      · have hr : 0 < 1 - w a := sub_pos.mpr hwa_lt
        let w' : ι → ℝ := fun i ↦ (1 - w a)⁻¹ * w i
        have hw'_nn : ∀ i ∈ s, 0 ≤ w' i := fun i hi ↦
          mul_nonneg (inv_nonneg.mpr hr.le) (hw i (Finset.mem_insert_of_mem hi))
        have hw'_sum : ∑ i ∈ s, w' i = 1 := by
          dsimp only [w']; rw [← Finset.mul_sum, show ∑ i ∈ s, w i = 1 - w a by linarith,
            inv_mul_cancel₀ hr.ne']
        have hZ_tpd : (∑ i ∈ s, w' i • Y i).IsTPD := by
          have hex : ∃ i₀ ∈ s, 0 < w' i₀ := by
            by_contra hall; push Not at hall
            have h0 : ∑ i ∈ s, w' i = 0 :=
              Finset.sum_eq_zero fun i hi ↦ le_antisymm (hall i hi) (hw'_nn i hi)
            linarith
          rcases hex with ⟨i₀, hi₀, hw'i₀⟩
          rw [TTensor.isTPD_iff_bcirc, bcirc_sum, ← Finset.add_sum_erase _ _ hi₀, bcirc_smul_real]
          exact (((TTensor.isTPD_iff_bcirc _).mp
              (hY i₀ (Finset.mem_insert_of_mem hi₀))).smul hw'i₀).add_posSemidef
            (posSemidef_finset_sum (s.erase i₀) fun x hx ↦ by
              rw [bcirc_smul_real]
              exact ((TTensor.isTPD_iff_bcirc _).mp
                (hY x (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hx)))).posSemidef.smul
                (hw'_nn x (Finset.mem_of_mem_erase hx)))
        have hIH := ih hw'_nn hw'_sum fun i hi ↦ hY i (Finset.mem_insert_of_mem hi)
        have hconc := log_concaveOn_tpd (hY a (Finset.mem_insert_self a s)) hZ_tpd hwa hwa_le
        have hscale1 : (1 - w a) • ∑ i ∈ s, w' i • (Y i).log = ∑ i ∈ s, w i • (Y i).log := by
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [w']; rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
        have hscale2 : (1 - w a) • ∑ i ∈ s, w' i • Y i = ∑ i ∈ s, w i • Y i := by
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [w']; rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← hscale1, ← hscale2]
        exact (add_le_add_left_ttensor
          (smul_le_smul_of_nonneg_left_ttensor hIH hr.le) (w a • (Y a).log)).trans hconc

private lemma re_trace_exp_sum_log_le_dom {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m p : ℕ} [NeZero m] [NeZero p] {X : Fin n → Ω → TTensor m m p}
    (hXm : ∀ i : Fin n, AEMeasurable (X i) μ) (hXH : ∀ i : Fin n, ∀ᵐ ω ∂μ, (X i ω).IsTHermitian)
    {b : Fin n → ℝ} (hXb : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i)
    {f : ℝ → ℝ} {A : Fin n → TTensor m m p} (hAH : ∀ i : Fin n, (A i).IsTHermitian)
    {t : ℝ} (hft : 0 ≤ f t) (hdom : ∀ i : Fin n, (∫ ω, (t • X i ω).exp ∂μ).log ≤ f t • A i) :
    ((∑ i : Fin n, (∫ ω, (t • X i ω).exp ∂μ).log).exp.trace).re ≤
      (m * p : ℝ) * Real.exp (f t * (∑ i : Fin n, A i).lambdaMax
        (isTHermitian_finset_sum Finset.univ fun i _ ↦ hAH i)) := by
  have hsum_A_H := isTHermitian_finset_sum Finset.univ fun i _ ↦ hAH i
  have hlog_H : (∑ i : Fin n, (∫ ω, (t • X i ω).exp ∂μ).log).IsTHermitian :=
    isTHermitian_finset_sum Finset.univ fun i _ ↦
      isTHermitian_log (isTPD_integral_exp_smul (hXm i) (hXH i) (hXb i) t).isTHermitian
  have hle : ∑ i : Fin n, (∫ ω, (t • X i ω).exp ∂μ).log ≤ f t • ∑ i : Fin n, A i := by
    rw [Finset.smul_sum]; exact Finset.sum_le_sum fun i _ ↦ hdom i
  have hfA_H := isTHermitian_smul_real hsum_A_H (f t)
  calc
    ((∑ i : Fin n, (∫ ω, (t • X i ω).exp ∂μ).log).exp.trace).re
      ≤ ((f t • ∑ i : Fin n, A i).exp.trace).re := re_trace_exp_le_of_le hlog_H hfA_H hle
    _ ≤ (m * p : ℝ) * (f t • ∑ i : Fin n, A i).exp.lambdaMax hfA_H.isTPD_exp.isTHermitian :=
        re_trace_le_mul_lambdaMax hfA_H.isTPD_exp.isTHermitian
    _ = (m * p : ℝ) * Real.exp (f t * (∑ i : Fin n, A i).lambdaMax hsum_A_H) := by
        rw [lambdaMax_exp_eq hfA_H, lambdaMax_smul_nonneg hsum_A_H hft]

private lemma re_trace_exp_sum_log_le_avg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m p : ℕ} [NeZero n] [NeZero m] [NeZero p]
    {X : Fin n → Ω → TTensor m m p} (hXm : ∀ i : Fin n, AEMeasurable (X i) μ)
    (hXH : ∀ i : Fin n, ∀ᵐ ω ∂μ, (X i ω).IsTHermitian)
    {b : Fin n → ℝ} (hXb : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i) (t : ℝ) :
    ((∑ i : Fin n, (∫ ω, (t • X i ω).exp ∂μ).log).exp.trace).re ≤
      (m * p : ℝ) * Real.exp ((n : ℝ) * Real.log
        (((n : ℝ)⁻¹ • ∑ i : Fin n, ∫ ω, (t • X i ω).exp ∂μ).lambdaMax
          (isTPD_avg_integral_exp hXm hXH hXb t).isTHermitian)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hY_tpd : ∀ i : Fin n, (∫ ω, (t • X i ω).exp ∂μ).IsTPD :=
    fun i ↦ isTPD_integral_exp_smul (hXm i) (hXH i) (hXb i) t
  set M := (n : ℝ)⁻¹ • ∑ i : Fin n, ∫ ω, (t • X i ω).exp ∂μ
  have hM_tpd : M.IsTPD := isTPD_avg_integral_exp hXm hXH hXb t
  have hlog_H : (∑ i : Fin n, (∫ ω, (t • X i ω).exp ∂μ).log).IsTHermitian :=
    isTHermitian_finset_sum Finset.univ fun i _ ↦ isTHermitian_log (hY_tpd i).isTHermitian
  have hconc := finset_sum_smul_log_le Finset.univ (w := fun _ : Fin n ↦ (n : ℝ)⁻¹)
    (Y := fun i ↦ ∫ ω, (t • X i ω).exp ∂μ) (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
    (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']) (fun i _ ↦ hY_tpd i)
  have hle : ∑ i : Fin n, (∫ ω, (t • X i ω).exp ∂μ).log ≤ (n : ℝ) • M.log := by
    have hscaled := smul_le_smul_of_nonneg_left_ttensor hconc hn_pos.le
    rw [Finset.smul_sum] at hscaled
    have hL : ∑ i : Fin n, (n : ℝ) • ((n : ℝ)⁻¹ • (∫ ω, (t • X i ω).exp ∂μ).log) =
        ∑ i : Fin n, (∫ ω, (t • X i ω).exp ∂μ).log :=
      Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
    have hR : ∑ i : Fin n, (n : ℝ)⁻¹ • ∫ ω, (t • X i ω).exp ∂μ = M := by
      dsimp only [M]; rw [Finset.smul_sum]
    rwa [hL, hR] at hscaled
  have hnM_H := isTHermitian_smul_real (isTHermitian_log hM_tpd.isTHermitian) (n : ℝ)
  calc
    ((∑ i : Fin n, (∫ ω, (t • X i ω).exp ∂μ).log).exp.trace).re
      ≤ (((n : ℝ) • M.log).exp.trace).re := re_trace_exp_le_of_le hlog_H hnM_H hle
    _ ≤ (m * p : ℝ) * ((n : ℝ) • M.log).exp.lambdaMax hnM_H.isTPD_exp.isTHermitian :=
        re_trace_le_mul_lambdaMax hnM_H.isTPD_exp.isTHermitian
    _ = (m * p : ℝ) * Real.exp ((n : ℝ) * Real.log (M.lambdaMax hM_tpd.isTHermitian)) := by
        rw [lambdaMax_exp_eq hnM_H, lambdaMax_smul_nonneg (isTHermitian_log hM_tpd.isTHermitian)
          hn_pos.le, lambdaMax_log_eq hM_tpd]

private lemma mul_inf'_eq {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (c : ℝ) (hc : 0 ≤ c)
    (g : ι → ℝ) : c * s.inf' hs g = s.inf' hs (fun i ↦ c * g i) := by
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]; exact fun i hi ↦ mul_le_mul_of_nonneg_left (Finset.inf'_le g hi) hc
  · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' hs g
    rw [heq]; exact Finset.inf'_le (fun i ↦ c * g i) hi₀

private lemma le_mul_ciInf_of_nonneg {ι : Type*} [Nonempty ι] {a c : ℝ} (hc : 0 ≤ c)
    {g : ι → ℝ} (h : ∀ i, a ≤ c * g i) : a ≤ c * ⨅ i, g i := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simpa using h (Classical.arbitrary ι)
  · rw [← div_le_iff₀' hc_pos]; exact le_ciInf fun i ↦ (div_le_iff₀' hc_pos).mpr (h i)

private lemma tail_eigenvalue_at_of_trace_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m p : ℕ} [NeZero m] [NeZero p] {X : Fin n → Ω → TTensor m m p}
    (hInd : iIndepFun X μ) (hXm : ∀ i : Fin n, AEMeasurable (X i) μ)
    (hXH : ∀ i : Fin n, ∀ ω, (X i ω).IsTHermitian)
    {b : Fin n → ℝ} (hXb : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i)
    (θ : ℝ) {t : ℝ} (ht : 0 < t) {U : ℝ}
    (hU : ((∑ i : Fin n, (∫ ω, (t • X i ω).exp ∂μ).log).exp.trace).re ≤ U) :
    (μ {ω | θ ≤ (∑ i : Fin n, X i ω).lambdaMax
        (isTHermitian_finset_sum Finset.univ fun i _ ↦ hXH i ω)}).toReal ≤
      Real.exp (-t * θ) * U := by
  have hlap := laplace_transform_eigenvalue_at
    (aemeasurable_finset_sum_ttensor Finset.univ fun i _ ↦ hXm i)
    (fun ω ↦ isTHermitian_finset_sum Finset.univ fun i _ ↦ hXH i ω)
    (ae_norm_finset_sum_le Finset.univ fun i _ ↦ hXb i) θ ht
  have hsub := subadditivity_tensor_cgfs hInd hXm (fun i ↦ Eventually.of_forall (hXH i)) hXb t
  have hsmul : ∀ ω, t • ∑ i : Fin n, X i ω = ∑ i : Fin n, t • X i ω := fun _ ↦ Finset.smul_sum
  simp_rw [hsmul] at hlap; rw [show -θ * t = -t * θ by ring] at hlap
  exact hlap.trans (mul_le_mul_of_nonneg_left (hsub.trans hU) (Real.exp_pos _).le)

private lemma tail_eigentuple_fourier_at_of_trace_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n m p : ℕ} [NeZero m] [NeZero p]
    {X : Fin n → Ω → TTensor m m p} (hInd : iIndepFun X μ)
    (hXm : ∀ i : Fin n, AEMeasurable (X i) μ) (hXH : ∀ i : Fin n, ∀ ω, (X i ω).IsTHermitian)
    {b : Fin n → ℝ} (hXb : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i) {bvec : Fin p → ℂ}
    (hb : ∀ j : Fin p, (vecDFT bvec j).im = 0) {t : ℝ} (ht : 0 < t) {U : ℝ}
    (hU : ((∑ i : Fin n, (∫ ω, (t • X i ω).exp ∂μ).log).exp.trace).re ≤ U) :
    (μ {ω | fourierLE bvec ((∑ i : Fin n, X i ω).dMax
        (isTHermitian_finset_sum Finset.univ fun i _ ↦ hXH i ω))}).toReal ≤
      Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin p ↦ U / (vecDFT (vecExpOdot (t • bvec)) j).re) := by
  have hlap := laplace_transform_eigentuple_fourier_at
    (aemeasurable_finset_sum_ttensor Finset.univ fun i _ ↦ hXm i)
    (fun ω ↦ isTHermitian_finset_sum Finset.univ fun i _ ↦ hXH i ω)
    (ae_norm_finset_sum_le Finset.univ fun i _ ↦ hXb i) hb ht
  have hsub := subadditivity_tensor_cgfs hInd hXm (fun i ↦ Eventually.of_forall (hXH i)) hXb t
  have hsmul : ∀ ω, t • ∑ i : Fin n, X i ω = ∑ i : Fin n, t • X i ω := fun _ ↦ Finset.smul_sum
  simp_rw [hsmul] at hlap
  refine hlap.trans (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_)
  have hpos : 0 < (vecDFT (vecExpOdot (t • bvec)) j).re := by
    rw [re_vecDFT_vecExpOdot_real hb t j]; exact Real.exp_pos _
  exact (Finset.inf'_le _ (Finset.mem_univ j)).trans
    (div_le_div_of_nonneg_right (hsub.trans hU) hpos.le)

private lemma tail_eigentuple_spatial_at_of_trace_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n m p : ℕ} [NeZero m] [NeZero p]
    {X : Fin n → Ω → TTensor m m p} (hInd : iIndepFun X μ)
    (hXm : ∀ i : Fin n, AEMeasurable (X i) μ) (hXH : ∀ i : Fin n, ∀ ω, (X i ω).IsTHermitian)
    {b : Fin n → ℝ} (hXb : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i) {bvec : Fin p → ℂ}
    (hb : ∀ j : Fin p, (vecDFT bvec j).im = 0) {t : ℝ} (ht : 0 < t)
    (htpos : ∀ j : Fin p, 0 < (vecExpOdot (t • bvec) j).re) {U : ℝ}
    (hU : ((∑ i : Fin n, (∫ ω, (t • X i ω).exp ∂μ).log).exp.trace).re ≤ U) :
    (μ {ω | fourierLE bvec ((∑ i : Fin n, X i ω).dMax
        (isTHermitian_finset_sum Finset.univ fun i _ ↦ hXH i ω))}).toReal ≤
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin p ↦ U / (vecExpOdot (t • bvec) j).re) := by
  have hlap := laplace_transform_eigentuple_spatial_at
    (aemeasurable_finset_sum_ttensor Finset.univ fun i _ ↦ hXm i)
    (fun ω ↦ isTHermitian_finset_sum Finset.univ fun i _ ↦ hXH i ω)
    (ae_norm_finset_sum_le Finset.univ fun i _ ↦ hXb i) hb ht htpos
  have hsub := subadditivity_tensor_cgfs hInd hXm (fun i ↦ Eventually.of_forall (hXH i)) hXb t
  have hsmul : ∀ ω, t • ∑ i : Fin n, X i ω = ∑ i : Fin n, t • X i ω := fun _ ↦ Finset.smul_sum
  simp_rw [hsmul] at hlap
  refine hlap.trans (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_)
  exact (Finset.inf'_le _ (Finset.mem_univ j)).trans
    (div_le_div_of_nonneg_right (hsub.trans hU) (htpos j).le)

/-! ### 5. Theorem 1.6 and Corollaries 3 & 4 (Eigenvalue Tail Bounds) -/

/-- **Theorem 1.6 (master tail bound for independent sums, eigenvalue version)**:
`P(λ_max(∑ i, X_i) ≥ θ) ≤ ⨅ t > 0, exp(-t θ) * Re Tr(exp(∑ i, log E[exp(t X_i)]))`. -/
theorem master_tail_bound_eigenvalue {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m p : ℕ} [NeZero m] [NeZero p] {X : Fin n → Ω → TTensor m m p}
    (hInd : iIndepFun X μ) (hXm : ∀ i : Fin n, AEMeasurable (X i) μ)
    (hXH : ∀ i : Fin n, ∀ ω, (X i ω).IsTHermitian)
    {b : Fin n → ℝ} (hXb : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i) (θ : ℝ) :
    (μ {ω | θ ≤ (∑ i : Fin n, X i ω).lambdaMax
        (isTHermitian_finset_sum Finset.univ fun i _ ↦ hXH i ω)}).toReal ≤
      ⨅ t : {t : ℝ // 0 < t}, Real.exp (-t.1 * θ) *
        ((∑ i : Fin n, (∫ ω, (t.1 • X i ω).exp ∂μ).log).exp.trace).re := by
  have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, zero_lt_one⟩⟩
  exact le_ciInf fun t ↦ tail_eigenvalue_at_of_trace_bound hInd hXm hXH hXb θ t.2 le_rfl

/-- **Corollary 3 (dominated CGF eigenvalue tail bound)**:
if `log E[exp(t X_i)] ≤ f(t) A_i` for Hermitian `A_i` and `f(t) ≥ 0` (`t > 0`), then
`P(λ_max(∑ i, X_i) ≥ θ) ≤ m p * ⨅ t > 0, exp(-t θ + f(t) λ_max(∑ i, A_i))`. -/
theorem cor_master_tail_bound_eigenvalue_dom {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m p : ℕ} [NeZero m] [NeZero p] {X : Fin n → Ω → TTensor m m p}
    (hInd : iIndepFun X μ) (hXm : ∀ i : Fin n, AEMeasurable (X i) μ)
    (hXH : ∀ i : Fin n, ∀ ω, (X i ω).IsTHermitian)
    {b : Fin n → ℝ} (hXb : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i)
    {f : ℝ → ℝ} (hf : ∀ t : ℝ, 0 < t → 0 ≤ f t)
    {A : Fin n → TTensor m m p} (hAH : ∀ i : Fin n, (A i).IsTHermitian)
    (hdom : ∀ t : ℝ, 0 < t → ∀ i : Fin n, (∫ ω, (t • X i ω).exp ∂μ).log ≤ f t • A i) (θ : ℝ) :
    (μ {ω | θ ≤ (∑ i : Fin n, X i ω).lambdaMax
        (isTHermitian_finset_sum Finset.univ fun i _ ↦ hXH i ω)}).toReal ≤
      (m * p : ℝ) * ⨅ t : {t : ℝ // 0 < t},
        Real.exp (-t.1 * θ + f t.1 * (∑ i : Fin n, A i).lambdaMax
          (isTHermitian_finset_sum Finset.univ fun i _ ↦ hAH i)) := by
  have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, zero_lt_one⟩⟩
  refine le_mul_ciInf_of_nonneg (by positivity) fun t ↦ ?_
  have h := tail_eigenvalue_at_of_trace_bound hInd hXm hXH hXb θ t.2
    (re_trace_exp_sum_log_le_dom hXm (fun i ↦ Eventually.of_forall (hXH i)) hXb hAH
      (hf t.1 t.2) (hdom t.1 t.2))
  exact h.trans_eq (by rw [Real.exp_add]; ring)

/-- **Corollary 4 (average MGF eigenvalue tail bound)**:
`P(λ_max(∑ i, X_i) ≥ θ) ≤ m p * ⨅ t > 0, exp(-t θ + n log λ_max((1/n) ∑ i, E[exp(t X_i)]))`. -/
theorem cor_master_tail_bound_eigenvalue_avg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m p : ℕ} [NeZero n] [NeZero m] [NeZero p]
    {X : Fin n → Ω → TTensor m m p} (hInd : iIndepFun X μ)
    (hXm : ∀ i : Fin n, AEMeasurable (X i) μ) (hXH : ∀ i : Fin n, ∀ ω, (X i ω).IsTHermitian)
    {b : Fin n → ℝ} (hXb : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i) (θ : ℝ) :
    (μ {ω | θ ≤ (∑ i : Fin n, X i ω).lambdaMax
        (isTHermitian_finset_sum Finset.univ fun i _ ↦ hXH i ω)}).toReal ≤
      (m * p : ℝ) * ⨅ t : {t : ℝ // 0 < t},
        Real.exp (-t.1 * θ + (n : ℝ) * Real.log
          (((n : ℝ)⁻¹ • ∑ i : Fin n, ∫ ω, (t.1 • X i ω).exp ∂μ).lambdaMax
            (isTPD_avg_integral_exp hXm (fun i ↦ Eventually.of_forall (hXH i)) hXb t.1
              ).isTHermitian)) := by
  have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, zero_lt_one⟩⟩
  refine le_mul_ciInf_of_nonneg (by positivity) fun t ↦ ?_
  have h := tail_eigenvalue_at_of_trace_bound hInd hXm hXH hXb θ t.2
    (re_trace_exp_sum_log_le_avg hXm (fun i ↦ Eventually.of_forall (hXH i)) hXb t.1)
  exact h.trans_eq (by rw [Real.exp_add]; ring)

/-! ### 6. Theorem 1.7 and Corollaries 5 & 6 (Eigentuple Tail Bounds) -/

/-- **Theorem 1.7 (master tail bound, eigentuple version, Fourier form)**:
bounds `P(bvec ≤_F d_max(∑ i, X_i))` using Fourier denominators
`Re(vecDFT (vecExpOdot (t • bvec)) j)`. -/
theorem master_tail_bound_eigentuple_fourier {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m p : ℕ} [NeZero m] [NeZero p] {X : Fin n → Ω → TTensor m m p}
    (hInd : iIndepFun X μ) (hXm : ∀ i : Fin n, AEMeasurable (X i) μ)
    (hXH : ∀ i : Fin n, ∀ ω, (X i ω).IsTHermitian)
    {b : Fin n → ℝ} (hXb : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i)
    {bvec : Fin p → ℂ} (hb : ∀ j : Fin p, (vecDFT bvec j).im = 0) :
    (μ {ω | fourierLE bvec ((∑ i : Fin n, X i ω).dMax
        (isTHermitian_finset_sum Finset.univ fun i _ ↦ hXH i ω))}).toReal ≤
      ⨅ t : {t : ℝ // 0 < t}, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin p ↦
        ((∑ i : Fin n, (∫ ω, (t.1 • X i ω).exp ∂μ).log).exp.trace).re /
          (vecDFT (vecExpOdot (t.1 • bvec)) j).re) := by
  have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, zero_lt_one⟩⟩
  exact le_ciInf fun t ↦
    tail_eigentuple_fourier_at_of_trace_bound hInd hXm hXH hXb hb t.2 le_rfl

/-- **Theorem 1.7 (master tail bound, eigentuple version, spatial denominator form)**:
bounds `P(bvec ≤_F d_max(∑ i, X_i))` using spatial denominators `Re(vecExpOdot (t • bvec) j)`. -/
theorem master_tail_bound_eigentuple_spatial {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m p : ℕ} [NeZero m] [NeZero p] {X : Fin n → Ω → TTensor m m p}
    (hInd : iIndepFun X μ) (hXm : ∀ i : Fin n, AEMeasurable (X i) μ)
    (hXH : ∀ i : Fin n, ∀ ω, (X i ω).IsTHermitian)
    {b : Fin n → ℝ} (hXb : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i)
    {bvec : Fin p → ℂ} (hb : ∀ j : Fin p, (vecDFT bvec j).im = 0)
    (hne : ∃ t : ℝ, 0 < t ∧ ∀ j : Fin p, 0 < (vecExpOdot (t • bvec) j).re) :
    (μ {ω | fourierLE bvec ((∑ i : Fin n, X i ω).dMax
        (isTHermitian_finset_sum Finset.univ fun i _ ↦ hXH i ω))}).toReal ≤
      ⨅ t : {t : ℝ // 0 < t ∧ ∀ j : Fin p, 0 < (vecExpOdot (t • bvec) j).re},
        Finset.univ.inf' Finset.univ_nonempty (fun j : Fin p ↦
          ((∑ i : Fin n, (∫ ω, (t.1 • X i ω).exp ∂μ).log).exp.trace).re /
            (vecExpOdot (t.1 • bvec) j).re) := by
  obtain ⟨t₀, ht₀⟩ := hne
  have : Nonempty {t : ℝ // 0 < t ∧ ∀ j : Fin p, 0 < (vecExpOdot (t • bvec) j).re} := ⟨⟨t₀, ht₀⟩⟩
  exact le_ciInf fun t ↦
    tail_eigentuple_spatial_at_of_trace_bound hInd hXm hXH hXb hb t.2.1 t.2.2 le_rfl

/-- **Corollary 5 (Fourier form)**: dominated CGF eigentuple tail bound
with Fourier denominators. -/
theorem cor_master_tail_bound_eigentuple_dom_fourier {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n m p : ℕ} [NeZero m] [NeZero p]
    {X : Fin n → Ω → TTensor m m p} (hInd : iIndepFun X μ)
    (hXm : ∀ i : Fin n, AEMeasurable (X i) μ) (hXH : ∀ i : Fin n, ∀ ω, (X i ω).IsTHermitian)
    {b : Fin n → ℝ} (hXb : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i)
    {f : ℝ → ℝ} (hf : ∀ t : ℝ, 0 < t → 0 ≤ f t)
    {A : Fin n → TTensor m m p} (hAH : ∀ i : Fin n, (A i).IsTHermitian)
    (hdom : ∀ t : ℝ, 0 < t → ∀ i : Fin n, (∫ ω, (t • X i ω).exp ∂μ).log ≤ f t • A i)
    {bvec : Fin p → ℂ} (hb : ∀ j : Fin p, (vecDFT bvec j).im = 0) :
    (μ {ω | fourierLE bvec ((∑ i : Fin n, X i ω).dMax
        (isTHermitian_finset_sum Finset.univ fun i _ ↦ hXH i ω))}).toReal ≤
      (m * p : ℝ) * ⨅ t : {t : ℝ // 0 < t}, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin p ↦
        Real.exp (f t.1 * (∑ i : Fin n, A i).lambdaMax
            (isTHermitian_finset_sum Finset.univ fun i _ ↦ hAH i)) /
          (vecDFT (vecExpOdot (t.1 • bvec)) j).re) := by
  have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, zero_lt_one⟩⟩
  refine le_mul_ciInf_of_nonneg (by positivity) fun t ↦ ?_
  rw [mul_inf'_eq _ _ _ (by positivity)]
  simpa only [mul_div_assoc] using tail_eigentuple_fourier_at_of_trace_bound hInd hXm hXH hXb hb t.2
    (re_trace_exp_sum_log_le_dom hXm (fun i ↦ Eventually.of_forall (hXH i)) hXb hAH
      (hf t.1 t.2) (hdom t.1 t.2))

/-- **Corollary 5 (spatial denominator form)**: dominated CGF eigentuple tail
bound with spatial denominators. -/
theorem cor_master_tail_bound_eigentuple_dom_spatial {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n m p : ℕ} [NeZero m] [NeZero p]
    {X : Fin n → Ω → TTensor m m p} (hInd : iIndepFun X μ)
    (hXm : ∀ i : Fin n, AEMeasurable (X i) μ) (hXH : ∀ i : Fin n, ∀ ω, (X i ω).IsTHermitian)
    {b : Fin n → ℝ} (hXb : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i)
    {f : ℝ → ℝ} (hf : ∀ t : ℝ, 0 < t → 0 ≤ f t)
    {A : Fin n → TTensor m m p} (hAH : ∀ i : Fin n, (A i).IsTHermitian)
    (hdom : ∀ t : ℝ, 0 < t → ∀ i : Fin n, (∫ ω, (t • X i ω).exp ∂μ).log ≤ f t • A i)
    {bvec : Fin p → ℂ} (hb : ∀ j : Fin p, (vecDFT bvec j).im = 0)
    (hne : ∃ t : ℝ, 0 < t ∧ ∀ j : Fin p, 0 < (vecExpOdot (t • bvec) j).re) :
    (μ {ω | fourierLE bvec ((∑ i : Fin n, X i ω).dMax
        (isTHermitian_finset_sum Finset.univ fun i _ ↦ hXH i ω))}).toReal ≤
      (m * p : ℝ) *
        ⨅ t : {t : ℝ // 0 < t ∧ ∀ j : Fin p, 0 < (vecExpOdot (t • bvec) j).re},
          Finset.univ.inf' Finset.univ_nonempty (fun j : Fin p ↦
            Real.exp (f t.1 * (∑ i : Fin n, A i).lambdaMax
                (isTHermitian_finset_sum Finset.univ fun i _ ↦ hAH i)) /
              (vecExpOdot (t.1 • bvec) j).re) := by
  obtain ⟨t₀, ht₀⟩ := hne
  have : Nonempty {t : ℝ // 0 < t ∧ ∀ j : Fin p, 0 < (vecExpOdot (t • bvec) j).re} := ⟨⟨t₀, ht₀⟩⟩
  refine le_mul_ciInf_of_nonneg (by positivity) fun t ↦ ?_
  rw [mul_inf'_eq _ _ _ (by positivity)]
  simpa only [mul_div_assoc] using tail_eigentuple_spatial_at_of_trace_bound hInd hXm hXH hXb hb
    t.2.1 t.2.2 (re_trace_exp_sum_log_le_dom hXm (fun i ↦ Eventually.of_forall (hXH i)) hXb hAH
      (hf t.1 t.2.1) (hdom t.1 t.2.1))

/-- **Corollary 6 (Fourier form)**: average-MGF eigentuple tail bound with
Fourier denominators. -/
theorem cor_master_tail_bound_eigentuple_avg_fourier {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n m p : ℕ} [NeZero n] [NeZero m] [NeZero p]
    {X : Fin n → Ω → TTensor m m p} (hInd : iIndepFun X μ)
    (hXm : ∀ i : Fin n, AEMeasurable (X i) μ) (hXH : ∀ i : Fin n, ∀ ω, (X i ω).IsTHermitian)
    {b : Fin n → ℝ} (hXb : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i)
    {bvec : Fin p → ℂ} (hb : ∀ j : Fin p, (vecDFT bvec j).im = 0) :
    (μ {ω | fourierLE bvec ((∑ i : Fin n, X i ω).dMax
        (isTHermitian_finset_sum Finset.univ fun i _ ↦ hXH i ω))}).toReal ≤
      (m * p : ℝ) * ⨅ t : {t : ℝ // 0 < t}, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin p ↦
        Real.exp ((n : ℝ) * Real.log
            (((n : ℝ)⁻¹ • ∑ i : Fin n, ∫ ω, (t.1 • X i ω).exp ∂μ).lambdaMax
              (isTPD_avg_integral_exp hXm (fun i ↦ Eventually.of_forall (hXH i)) hXb t.1
                ).isTHermitian)) /
          (vecDFT (vecExpOdot (t.1 • bvec)) j).re) := by
  have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, zero_lt_one⟩⟩
  refine le_mul_ciInf_of_nonneg (by positivity) fun t ↦ ?_
  rw [mul_inf'_eq _ _ _ (by positivity)]
  simpa only [mul_div_assoc] using tail_eigentuple_fourier_at_of_trace_bound hInd hXm hXH hXb hb t.2
    (re_trace_exp_sum_log_le_avg hXm (fun i ↦ Eventually.of_forall (hXH i)) hXb t.1)

/-- **Corollary 6 (spatial denominator form)**: average-MGF eigentuple tail
bound with spatial denominators. -/
theorem cor_master_tail_bound_eigentuple_avg_spatial {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n m p : ℕ} [NeZero n] [NeZero m] [NeZero p]
    {X : Fin n → Ω → TTensor m m p} (hInd : iIndepFun X μ)
    (hXm : ∀ i : Fin n, AEMeasurable (X i) μ) (hXH : ∀ i : Fin n, ∀ ω, (X i ω).IsTHermitian)
    {b : Fin n → ℝ} (hXb : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b i)
    {bvec : Fin p → ℂ} (hb : ∀ j : Fin p, (vecDFT bvec j).im = 0)
    (hne : ∃ t : ℝ, 0 < t ∧ ∀ j : Fin p, 0 < (vecExpOdot (t • bvec) j).re) :
    (μ {ω | fourierLE bvec ((∑ i : Fin n, X i ω).dMax
        (isTHermitian_finset_sum Finset.univ fun i _ ↦ hXH i ω))}).toReal ≤
      (m * p : ℝ) *
        ⨅ t : {t : ℝ // 0 < t ∧ ∀ j : Fin p, 0 < (vecExpOdot (t • bvec) j).re},
          Finset.univ.inf' Finset.univ_nonempty (fun j : Fin p ↦
            Real.exp ((n : ℝ) * Real.log
                (((n : ℝ)⁻¹ • ∑ i : Fin n, ∫ ω, (t.1 • X i ω).exp ∂μ).lambdaMax
                  (isTPD_avg_integral_exp hXm (fun i ↦ Eventually.of_forall (hXH i)) hXb t.1
                    ).isTHermitian)) /
              (vecExpOdot (t.1 • bvec) j).re) := by
  obtain ⟨t₀, ht₀⟩ := hne
  have : Nonempty {t : ℝ // 0 < t ∧ ∀ j : Fin p, 0 < (vecExpOdot (t • bvec) j).re} := ⟨⟨t₀, ht₀⟩⟩
  refine le_mul_ciInf_of_nonneg (by positivity) fun t ↦ ?_
  rw [mul_inf'_eq _ _ _ (by positivity)]
  simpa only [mul_div_assoc] using tail_eigentuple_spatial_at_of_trace_bound hInd hXm hXH hXb hb
    t.2.1 t.2.2 (re_trace_exp_sum_log_le_avg hXm (fun i ↦ Eventually.of_forall (hXH i)) hXb t.1)

/-! ### 7. Intended-Domain Non-Vacuity Witness -/

/-- Intended-domain non-vacuity witness for Section 4 tail bounds: two independent random
non-commuting Hermitian T-product tensors in `TTensor 2 2 2` on the uniform product space
`Fin 2 × Fin 2`, jointly satisfying all hypotheses of Theorems 1.6–1.7 and their corollaries. -/
theorem nonvacuous_tail_bounds_witness :
    ∃ (_ : MeasurableSpace (Fin 2 × Fin 2)) (μ : Measure (Fin 2 × Fin 2))
      (X : Fin 2 → Fin 2 × Fin 2 → TTensor 2 2 2),
      IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ i : Fin 2, AEMeasurable (X i) μ) ∧
      (∀ i : Fin 2, ∀ ω : Fin 2 × Fin 2, (X i ω).IsTHermitian) ∧
      (∃ b : ℝ, ∀ i : Fin 2, ∀ ω : Fin 2 × Fin 2, ‖X i ω‖ ≤ b) ∧
      (∃ ω : Fin 2 × Fin 2, tprod (X 0 ω) (X 1 ω) ≠ tprod (X 1 ω) (X 0 ω)) := by
  let _ : MeasurableSpace (Fin 2) := ⊤
  have : MeasurableSingletonClass (Fin 2) := ⟨fun _ ↦ trivial⟩
  let mΩ : MeasurableSpace (Fin 2 × Fin 2) := inferInstance
  let ν : Measure (Fin 2) :=
    (1 / 2 : ENNReal) • Measure.dirac 0 + (1 / 2 : ENNReal) • Measure.dirac 1
  have : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  let μ : Measure (Fin 2 × Fin 2) := ν.prod ν
  have : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure ν ν
  let A : TTensor 2 2 2 :=
    ⟨fun i j k ↦ if k = 0 then (if i ≠ j then 1 else 0) else (if i = j then 1 else 0)⟩
  let B : TTensor 2 2 2 :=
    ⟨fun i j k ↦
      if k = 0 then (if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0) else 0⟩
  have hAH : A.IsTHermitian := by
    rw [TTensor.isTHermitian_def]; apply TTensor.ext_apply; intro i j k
    rw [TTensor.conjTranspose_apply]; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [A]
  have hBH : B.IsTHermitian := by
    rw [TTensor.isTHermitian_def]; apply TTensor.ext_apply; intro i j k
    rw [TTensor.conjTranspose_apply]; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [B]
  let f₀ : Fin 2 → TTensor 2 2 2 := fun s ↦ (if s = 0 then (1 : ℝ) else -1) • A
  let f₁ : Fin 2 → TTensor 2 2 2 := fun t ↦ (if t = 0 then (1 : ℝ) else -1) • B
  let X : Fin 2 → Fin 2 × Fin 2 → TTensor 2 2 2 := ![fun ω ↦ f₀ ω.1, fun ω ↦ f₁ ω.2]
  have hXm : ∀ i : Fin 2, Measurable (X i) := fun i ↦ by
    fin_cases i
    · exact (measurable_of_countable f₀).comp measurable_fst
    · exact (measurable_of_countable f₁).comp measurable_snd
  have hInd_pair : IndepFun (X 0) (X 1) μ := by
    have hfst_snd : IndepFun (Prod.fst : Fin 2 × Fin 2 → Fin 2) Prod.snd μ := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable]
      simp [μ, Measure.map_fst_prod, Measure.map_snd_prod]
    exact hfst_snd.comp (measurable_of_countable f₀) (measurable_of_countable f₁)
  have hInd : iIndepFun X μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · have hS : S = {0, 1} := by
        ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; fin_cases i <;> simp [h0, h1]
      subst hS; rw [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
      have hinter : (⋂ i ∈ ({0, 1} : Finset (Fin 2)), X i ⁻¹' sets i) =
          X 0 ⁻¹' sets 0 ∩ X 1 ⁻¹' sets 1 := by simp
      rw [hinter]
      exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hInd_pair)
        (sets 0) (sets 1) (hsets 0 (by simp)) (hsets 1 (by simp))
    · have hS : S = {0} := by
        ext i; simp only [Finset.mem_singleton]; fin_cases i <;> simp [h0, h1]
      subst hS; simp
    · have hS : S = {1} := by
        ext i; simp only [Finset.mem_singleton]; fin_cases i <;> simp [h0, h1]
      subst hS; simp
    · have hS : S = ∅ := by
        ext i; simp only [Finset.notMem_empty, iff_false]; fin_cases i <;> simp [h0, h1]
      subst hS; simp
  refine ⟨mΩ, μ, X, inferInstance, hInd, fun i ↦ (hXm i).aemeasurable, fun i ω ↦ ?_,
    ⟨max ‖A‖ ‖B‖, fun i ω ↦ ?_⟩, ⟨(0, 0), ?_⟩⟩
  · fin_cases i
    · exact isTHermitian_smul_real hAH _
    · exact isTHermitian_smul_real hBH _
  · fin_cases i
    · change ‖(if ω.1 = 0 then (1 : ℝ) else -1) • A‖ ≤ max ‖A‖ ‖B‖
      rw [norm_smul, Real.norm_eq_abs,
        show |if ω.1 = 0 then (1 : ℝ) else -1| = 1 by split_ifs <;> norm_num, one_mul]
      exact le_max_left _ _
    · change ‖(if ω.2 = 0 then (1 : ℝ) else -1) • B‖ ≤ max ‖A‖ ‖B‖
      rw [norm_smul, Real.norm_eq_abs,
        show |if ω.2 = 0 then (1 : ℝ) else -1| = 1 by split_ifs <;> norm_num, one_mul]
      exact le_max_right _ _
  · intro heq
    have h01 := congrFun (congrFun (congrFun (congrArg TTensor.entry heq) 0) 1) 0
    change tprod (X 0 (0, 0)) (X 1 (0, 0)) 0 1 0 = tprod (X 1 (0, 0)) (X 0 (0, 0)) 0 1 0 at h01
    rw [show X 0 (0, 0) = A by simp [X, f₀], show X 1 (0, 0) = B by simp [X, f₁]] at h01
    simp [tprod_apply, Fin.sum_univ_two, A, B] at h01; norm_num at h01

end Papers.arxiv_2107_06285
