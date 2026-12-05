module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, "Efficient
   Tomography of Non-Interacting Fermion States", arXiv:2102.10458,
   https://arxiv.org/abs/2102.10458. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Probability.Product
public import Papers.arxiv_2102_10458.Algorithm
public import Papers.arxiv_2102_10458.Beamsplitters
public import Papers.arxiv_2102_10458.Examples

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 4: Connections to Quantum State Tomography and Non-Vacuity Witnesses

This module formalizes Section 4 (`sec:tomography`, `main.tex:953–966`) of Scott Aaronson and
Sabee Grewal, *"Efficient Learning of Non-Interacting Fermion Distributions"* (`arXiv:2102.10458`),
plus unconditional non-degenerate joint-hypothesis non-vacuity witnesses for the headline theorems.

## Main definitions

* `tomoBasisDist ρ hρ b`: Born-rule outcome `PMF (Fin d)` for measuring a `d`-dimensional density
  matrix `ρ` in matching basis `b : BasisIdx d`.
* `tomoExperimentPMF ρ hρ N`: joint product distribution over `N` independent shots per basis
  across all `1 + 2 * matchingCount d ≤ 2 * d + 1` matching bases.
* `tomoEstimate d N ω`: Hermitian paired-difference density matrix estimator constructed from the
  matching-basis outcomes.

## Main results

* `traceDistance_le_half_pow_three_halves_mul` (`main.tex:963`): for Hermitian `ρ, ρ̂`, entrywise
  error `≤ γ` implies `D_tr(ρ̂, ρ) ≤ (1/2) d^{3/2} γ` (proved unconditionally via Cauchy–Schwarz and
  the Frobenius norm, bypassing Fact 3.6).
* `section_4_tomography_guarantee` (`main.tex:957–966`): using the `≤ 2 d + 1` matching bases and
  `N = ⌈16 d² log(2/δ) / ε²⌉₊` copies per basis, `tomoEstimate` achieves `D_tr(ρ̂, ρ) ≤ ε` with
  probability `≥ 1 - δ` using `O(d³ log(2/δ) / ε²)` copies (which also implies the paper's
  `O(d⁴ log(2/δ) / ε²)` copy and `O(d⁵ log(2/δ) / ε²)` classical operation bounds).
* `nonvacuity_main_result` and `nonvacuity_tomography`: unconditional non-degenerate witnesses on
  `exampleComplexA` (`m = 4, n = 2`) and a `3 × 3` mixed quantum state (`d = 3`).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_10458

open Matrix Finset
open scoped MatrixOrder ComplexOrder BigOperators NNReal ENNReal Cslib.Probability.PMF

/-! ### Deterministic trace-distance bound (`main.tex:963`) -/

private theorem hermitian_sum_sq_eigenvalues_eq_frobenius {d : ℕ}
    {E : Matrix (Fin d) (Fin d) ℂ} (hE : E.IsHermitian) :
    ∑ i : Fin d, hE.eigenvalues i ^ 2 = ∑ i : Fin d, ∑ j : Fin d, ‖E i j‖ ^ 2 := by
  let U : Matrix (Fin d) (Fin d) ℂ := hE.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hE.eigenvectorUnitary.property
  have hSpec : E = U * Matrix.diagonal (fun i => (hE.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hE.spectral_theorem
  have hE2 : E * E = U * Matrix.diagonal (fun i => (hE.eigenvalues i : ℂ) ^ 2) * Uᴴ := by
    calc E * E
        = (U * Matrix.diagonal (fun i => (hE.eigenvalues i : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => (hE.eigenvalues i : ℂ)) * Uᴴ) := by
          conv_lhs => rw [hSpec]
      _ = U * Matrix.diagonal (fun i => (hE.eigenvalues i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (hE.eigenvalues i : ℂ)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (hE.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i => (hE.eigenvalues i : ℂ))) * Uᴴ := by
          rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (hE.eigenvalues i : ℂ) ^ 2) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 3; ext i; ring
  have htr1 : (E * E).trace = ∑ i : Fin d, ((hE.eigenvalues i ^ 2 : ℝ) : ℂ) := by
    rw [hE2, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
    push_cast; rfl
  have htr2 : (E * E).trace = ∑ i : Fin d, ∑ j : Fin d, ((‖E i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hji : E j i = star (E i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hE.eq j) i).symm
    rw [hji, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hre := congrArg Complex.re (htr1.symm.trans htr2)
  simpa [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using hre

/-- Trace distance between Hermitian matrices bounded by `(1/2) √d ‖ρ̂ - ρ‖_F`. -/
theorem traceDistance_le_half_sqrt_mul_frobenius {d : ℕ}
    {ρ ρhat : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsHermitian) (hρhat : ρhat.IsHermitian) :
    Cslib.Quantum.traceDistance ρhat ρ ≤
      (1 / 2 : ℝ) * Real.sqrt (d : ℝ) *
        Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖(ρhat - ρ) i j‖ ^ 2) := by
  have hE : (ρhat - ρ).IsHermitian := hρhat.sub hρ
  rw [Cslib.Quantum.traceDistance, Matrix.IsHermitian.traceNorm_eq_sum_abs_eigenvalues hE]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ => (1 : ℝ)) (fun i => |hE.eigenvalues i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sq_abs] at hcs
  rw [hermitian_sum_sq_eigenvalues_eq_frobenius hE] at hcs
  have hsum_nn : 0 ≤ ∑ i : Fin d, |hE.eigenvalues i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsqrt : ∑ i : Fin d, |hE.eigenvalues i| ≤
      Real.sqrt (d : ℝ) * Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖(ρhat - ρ) i j‖ ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg d)]
    exact Real.le_sqrt_of_sq_le hcs
  linarith

/-- Section 4 deterministic trace-distance bound (`main.tex:963`): if two `d × d` Hermitian
matrices `ρ, ρ̂` satisfy `‖(ρ̂ - ρ) i j‖ ≤ γ` for all `i, j`, then
`D_tr(ρ̂, ρ) ≤ (1/2) d^{3/2} γ`. -/
theorem traceDistance_le_half_pow_three_halves_mul {d : ℕ}
    {ρ ρhat : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsHermitian) (hρhat : ρhat.IsHermitian)
    {γ : ℝ} (hγ : 0 ≤ γ) (hEntry : ∀ i j, ‖(ρhat - ρ) i j‖ ≤ γ) :
    Cslib.Quantum.traceDistance ρhat ρ ≤ (1 / 2 : ℝ) * (d : ℝ) ^ (3 / 2 : ℝ) * γ := by
  have hfrob : ∑ i : Fin d, ∑ j : Fin d, ‖(ρhat - ρ) i j‖ ^ 2 ≤ ((d : ℝ) * γ) ^ 2 := by
    calc ∑ i : Fin d, ∑ j : Fin d, ‖(ρhat - ρ) i j‖ ^ 2
        ≤ ∑ _i : Fin d, ∑ _j : Fin d, γ ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hEntry i j) 2
      _ = ((d : ℝ) * γ) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hsqrt_frob : Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖(ρhat - ρ) i j‖ ^ 2) ≤ (d : ℝ) * γ := by
    calc Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖(ρhat - ρ) i j‖ ^ 2)
        ≤ Real.sqrt (((d : ℝ) * γ) ^ 2) := Real.sqrt_le_sqrt hfrob
      _ = (d : ℝ) * γ := Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg d) hγ)
  have hd_pow : Real.sqrt (d : ℝ) * (d : ℝ) = (d : ℝ) ^ (3 / 2 : ℝ) := by
    by_cases hd0 : d = 0
    · subst hd0; norm_num
    · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
      calc Real.sqrt (d : ℝ) * (d : ℝ)
          = (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 : ℝ) := by rw [Real.sqrt_eq_rpow, Real.rpow_one]
        _ = (d : ℝ) ^ ((1 / 2 : ℝ) + 1) := (Real.rpow_add hd_pos _ _).symm
        _ = (d : ℝ) ^ (3 / 2 : ℝ) := by norm_num
  calc Cslib.Quantum.traceDistance ρhat ρ
      ≤ (1 / 2 : ℝ) * Real.sqrt (d : ℝ) *
          Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖(ρhat - ρ) i j‖ ^ 2) :=
        traceDistance_le_half_sqrt_mul_frobenius hρ hρhat
    _ ≤ (1 / 2 : ℝ) * Real.sqrt (d : ℝ) * ((d : ℝ) * γ) := by
        gcongr
    _ = (1 / 2 : ℝ) * (Real.sqrt (d : ℝ) * (d : ℝ)) * γ := by ring
    _ = (1 / 2 : ℝ) * (d : ℝ) ^ (3 / 2 : ℝ) * γ := by rw [hd_pow]

/-! ### Matching-basis quantum state tomography model and estimator -/

private theorem densityMatrix_diag_nonneg {d : ℕ} {σ : Matrix (Fin d) (Fin d) ℂ}
    (hσ : Cslib.Quantum.IsDensityMatrix σ) (a : Fin d) : 0 ≤ (σ a a).re :=
  (Complex.nonneg_iff.mp hσ.posSemidef.diag_nonneg).1

private theorem densityMatrix_sum_diag_re {d : ℕ} {σ : Matrix (Fin d) (Fin d) ℂ}
    (hσ : Cslib.Quantum.IsDensityMatrix σ) : ∑ a : Fin d, (σ a a).re = 1 := by
  have htr := congrArg Complex.re hσ.trace_eq_one
  simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using htr

/-- Born-rule outcome `PMF` on `Fin d` obtained by applying `basisUnitary d b` to density matrix
`ρ` and measuring in the computational basis. -/
noncomputable def tomoBasisDist {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (b : BasisIdx d) : PMF (Fin d) :=
  let U : Matrix (Fin d) (Fin d) ℂ := basisUnitary d b
  let σ := U * ρ * Uᴴ
  have hσ : Cslib.Quantum.IsDensityMatrix σ := hρ.conj_unitary (basisUnitary d b).property
  PMF.ofFintype (fun a : Fin d => ENNReal.ofReal (σ a a).re) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => densityMatrix_diag_nonneg hσ a),
      densityMatrix_sum_diag_re hσ, ENNReal.ofReal_one])

theorem tomoBasisDist_toReal {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (b : BasisIdx d) (a : Fin d) :
    (tomoBasisDist ρ hρ b a).toReal =
      (((basisUnitary d b : Matrix (Fin d) (Fin d) ℂ) * ρ *
        (basisUnitary d b : Matrix (Fin d) (Fin d) ℂ)ᴴ) a a).re := by
  have hσ : Cslib.Quantum.IsDensityMatrix ((basisUnitary d b : Matrix (Fin d) (Fin d) ℂ) * ρ *
      (basisUnitary d b : Matrix (Fin d) (Fin d) ℂ)ᴴ) :=
    hρ.conj_unitary (basisUnitary d b).property
  simp only [tomoBasisDist, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (densityMatrix_diag_nonneg hσ a)

/-- Product `PMF` over `N` independent copies of `ρ` measured in each of the `O(d)` matching bases
indexed by `BasisIdx d`. -/
noncomputable def tomoExperimentPMF {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (N : ℕ) :
    PMF (BasisIdx d × Fin N → Fin d) :=
  Cslib.Probability.PMF.pi (fun idx : BasisIdx d × Fin N => tomoBasisDist ρ hρ idx.1)

/-- Empirical frequency of computational-basis outcome `a` in measurement basis `b`. -/
noncomputable def tomoEmpFreq (d N : ℕ) (ω : BasisIdx d × Fin N → Fin d)
    (b : BasisIdx d) (a : Fin d) : ℝ :=
  (∑ t : Fin N, if ω (b, t) = a then (1 : ℝ) else 0) / (N : ℝ)

/-- Hermitian density matrix estimator constructed from matching-basis measurement outcomes via the
paired-difference beamsplitter formulas. -/
noncomputable def tomoEstimate (d N : ℕ) (ω : BasisIdx d × Fin N → Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j =>
    if hij : i = j then
      (tomoEmpFreq d N ω .std i : ℂ)
    else if i < j then
      let ℓ := pairRound d i j hij
      let rePart := (tomoEmpFreq d N ω (.realPair ℓ) i - tomoEmpFreq d N ω (.realPair ℓ) j) / 2
      let imPart := (tomoEmpFreq d N ω (.imagPair ℓ) i - tomoEmpFreq d N ω (.imagPair ℓ) j) / 2
      (rePart : ℂ) + (imPart : ℂ) * Complex.I
    else
      let ℓ := pairRound d j i (Ne.symm hij)
      let rePart := (tomoEmpFreq d N ω (.realPair ℓ) j - tomoEmpFreq d N ω (.realPair ℓ) i) / 2
      let imPart := (tomoEmpFreq d N ω (.imagPair ℓ) j - tomoEmpFreq d N ω (.imagPair ℓ) i) / 2
      (rePart : ℂ) - (imPart : ℂ) * Complex.I

theorem tomoEstimate_isHermitian (d N : ℕ) (ω : BasisIdx d × Fin N → Fin d) :
    (tomoEstimate d N ω).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, tomoEstimate, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    by_cases hlt : i < j
    · have hnot : ¬ j < i := not_lt.mpr hlt.le
      simp only [hij, hji, hlt, hnot, ↓reduceDIte, ↓reduceIte, Complex.star_def, map_sub, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    · have hlt' : j < i := lt_of_le_of_ne (not_lt.mp hlt) hji
      simp only [hij, hji, hlt, hlt', ↓reduceDIte, ↓reduceIte, Complex.star_def, map_add, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      ring

/-- Copies per measurement basis for Section 4 quantum state tomography. -/
noncomputable def tomoCopiesPerBasis (d : ℕ) (ε δ : ℝ) : ℕ :=
  Nat.ceil (16 * (d : ℝ) ^ 2 * Real.log (2 / δ) / ε ^ 2)

/-! ### Variance and bounded-differences analysis of `‖tomoEstimate - ρ‖_F` -/

private theorem pi_indep_avg_var_eq {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : ι → PMF α) (N : ℕ) (hN : 0 < N) (b : ι) (g : α → ℝ) :
    let q := Cslib.Probability.PMF.pi (fun idx : ι × Fin N => p idx.1)
    let μ := ∑ a : α, (p b a).toReal * g a
    ∑ ω : ι × Fin N → α, (q ω).toReal *
      ((∑ t : Fin N, g (ω (b, t))) / (N : ℝ) - μ) ^ 2 =
      (∑ a : α, (p b a).toReal * (g a - μ) ^ 2) / (N : ℝ) := by
  intro q μ
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  have hsum1 : ∀ i, ∑ a : α, (p i a).toReal = 1 := fun i => by
    have hts := (p i).tsum_coe
    rw [tsum_fintype] at hts
    have h1 := congrArg ENNReal.toReal hts
    rwa [ENNReal.toReal_sum (fun a _ => (p i).apply_ne_top a), ENNReal.toReal_one] at h1
  have hcent : ∀ ω : ι × Fin N → α, ((∑ t : Fin N, g (ω (b, t))) / (N : ℝ) - μ) ^ 2 =
      (∑ t : Fin N, ∑ s : Fin N, (g (ω (b, t)) - μ) * (g (ω (b, s)) - μ)) / (N : ℝ) ^ 2 := by
    intro ω
    have hsub : (∑ t : Fin N, g (ω (b, t))) / (N : ℝ) - μ =
        (∑ t : Fin N, (g (ω (b, t)) - μ)) / (N : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hN0]
    rw [hsub, div_pow, sq, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun t _ => Finset.mul_sum _ _ _
  simp_rw [hcent, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hpair : ∀ t s : Fin N,
      ∑ ω, (q ω).toReal * ((g (ω (b, t)) - μ) * (g (ω (b, s)) - μ)) =
        if t = s then ∑ a : α, (p b a).toReal * (g a - μ) ^ 2 else 0 := by
    intro t s
    by_cases hts : t = s
    · subst hts
      simp only [↓reduceIte, ← sq]
      simpa [q] using Cslib.Probability.PMF.sum_pi_mul_eval
        (fun idx : ι × Fin N => p idx.1) (b, t) (fun a => (g a - μ) ^ 2)
    · simp only [hts, ↓reduceIte]
      have hne : (b, t) ≠ (b, s) := fun h => hts (Prod.mk.inj h).2
      -- Factor via `Fintype.prod_sum` with `h idx a = g a - μ` on `(b,t)` and `(b,s)`, else `1`
      let factor : ι × Fin N → α → ℝ := fun idx a =>
        if idx = (b, t) ∨ idx = (b, s) then g a - μ else 1
      have hprod_eq : ∀ ω : ι × Fin N → α,
          (g (ω (b, t)) - μ) * (g (ω (b, s)) - μ) = ∏ idx : ι × Fin N, factor idx (ω idx) := by
        intro ω
        have hsub : ∏ idx : ι × Fin N, factor idx (ω idx) =
            ∏ idx ∈ ({(b, t), (b, s)} : Finset (ι × Fin N)), factor idx (ω idx) := by
          refine (Finset.prod_subset (Finset.subset_univ _) fun idx _ hmem => ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
          simp [factor, hmem.1, hmem.2]
        rw [hsub, Finset.prod_pair hne]
        simp [factor]
      simp_rw [hprod_eq]
      have hfac : ∀ ω : ι × Fin N → α,
          (q ω).toReal * ∏ idx : ι × Fin N, factor idx (ω idx) =
            ∏ idx : ι × Fin N, (p idx.1 (ω idx)).toReal * factor idx (ω idx) := fun ω => by
        rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
      simp_rw [hfac]
      rw [← Fintype.prod_sum (fun idx a => (p idx.1 a).toReal * factor idx a)]
      refine Finset.prod_eq_zero (Finset.mem_univ (b, t)) ?_
      simp only [factor, true_or, ↓reduceIte, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hsum1 b, one_mul]
      exact sub_self _
  have hsum_ts :
      ∑ t : Fin N, ∑ ω, ∑ s : Fin N, (q ω).toReal * ((g (ω (b, t)) - μ) * (g (ω (b, s)) - μ)) =
        (N : ℝ) * ∑ a : α, (p b a).toReal * (g a - μ) ^ 2 := by
    calc ∑ t : Fin N, ∑ ω, ∑ s : Fin N, _
        = ∑ t : Fin N, ∑ s : Fin N, ∑ ω, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t : Fin N, ∑ s : Fin N,
            if t = s then ∑ a : α, (p b a).toReal * (g a - μ) ^ 2 else 0 :=
          Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => hpair t s
      _ = ∑ _t : Fin N, ∑ a : α, (p b a).toReal * (g a - μ) ^ 2 := by
          refine Finset.sum_congr rfl fun t _ => by simp
      _ = (N : ℝ) * ∑ a : α, (p b a).toReal * (g a - μ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_ts]
  field_simp [hN0]

private theorem tomo_frobenius_sq_expect_le {d N : ℕ} (hN : 0 < N)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    ∑ ω : BasisIdx d × Fin N → Fin d,
      (tomoExperimentPMF ρ hρ N ω).toReal *
        (∑ i : Fin d, ∑ j : Fin d, ‖(tomoEstimate d N ω - ρ) i j‖ ^ 2) ≤
      ((d : ℝ) + 1) / (N : ℝ) := by
  have hHerm : ρ.IsHermitian := hρ.posSemidef.isHermitian
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  -- Swap sum over `ω` inside `(i, j)`
  have hswap :
      ∑ ω, (tomoExperimentPMF ρ hρ N ω).toReal *
          (∑ i : Fin d, ∑ j : Fin d, ‖(tomoEstimate d N ω - ρ) i j‖ ^ 2) =
        ∑ i : Fin d, ∑ j : Fin d,
          ∑ ω, (tomoExperimentPMF ρ hρ N ω).toReal * ‖(tomoEstimate d N ω - ρ) i j‖ ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hswap]
  -- Split diagonal (`i = j`) and off-diagonal (`i ≠ j`)
  have hdiag_bound : ∀ i : Fin d,
      ∑ ω, (tomoExperimentPMF ρ hρ N ω).toReal * ‖(tomoEstimate d N ω - ρ) i i‖ ^ 2 ≤
        (ρ i i).re / (N : ℝ) := by
    intro i
    have hρim : (ρ i i).im = 0 := by
      have h := congrArg Complex.im (congrFun (congrFun hHerm.eq i) i)
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
      linarith
    have hnorm : ∀ ω, ‖(tomoEstimate d N ω - ρ) i i‖ ^ 2 =
        (tomoEmpFreq d N ω .std i - (ρ i i).re) ^ 2 := fun ω => by
      have hρi : ρ i i = ((ρ i i).re : ℂ) := by apply Complex.ext <;> simp [hρim]
      simp only [Matrix.sub_apply, tomoEstimate, Matrix.of_apply, ↓reduceDIte]
      rw [hρi, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_re]
    simp_rw [hnorm]
    let g : Fin d → ℝ := fun a => if a = i then 1 else 0
    have hμ : ∑ a : Fin d, (tomoBasisDist ρ hρ .std a).toReal * g a = (ρ i i).re := by
      simp [g, tomoBasisDist_toReal]
    have hvar := pi_indep_avg_var_eq (fun b => tomoBasisDist ρ hρ b) N hN .std g
    dsimp only at hvar
    rw [hμ] at hvar
    change ∑ ω, (tomoExperimentPMF ρ hρ N ω).toReal *
      ((∑ t : Fin N, g (ω (.std, t))) / (N : ℝ) - (ρ i i).re) ^ 2 = _ at hvar
    have heq : ∑ ω, (tomoExperimentPMF ρ hρ N ω).toReal *
        (tomoEmpFreq d N ω .std i - (ρ i i).re) ^ 2 =
        (∑ a : Fin d, (tomoBasisDist ρ hρ .std a).toReal * (g a - (ρ i i).re) ^ 2) / (N : ℝ) := by
      simpa [tomoEmpFreq, g] using hvar
    rw [heq]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    have hsum1 : ∑ a : Fin d, (tomoBasisDist ρ hρ .std a).toReal = 1 := by
      simp_rw [tomoBasisDist_toReal, basisUnitary_std]
      simpa using densityMatrix_sum_diag_re hρ
    have hvar_exp : ∑ a : Fin d, (tomoBasisDist ρ hρ .std a).toReal * (g a - (ρ i i).re) ^ 2 =
        (∑ a : Fin d, (tomoBasisDist ρ hρ .std a).toReal * g a ^ 2) - (ρ i i).re ^ 2 := by
      have hpt : ∀ a, (tomoBasisDist ρ hρ .std a).toReal * (g a - (ρ i i).re) ^ 2 =
          (tomoBasisDist ρ hρ .std a).toReal * g a ^ 2 -
          2 * (ρ i i).re * ((tomoBasisDist ρ hρ .std a).toReal * g a) +
          (ρ i i).re ^ 2 * (tomoBasisDist ρ hρ .std a).toReal := fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hμ, hsum1]
      ring
    have hg2 : ∑ a : Fin d, (tomoBasisDist ρ hρ .std a).toReal * g a ^ 2 = (ρ i i).re := by
      have hsq : ∀ a, g a ^ 2 = g a := fun a => by dsimp [g]; split_ifs <;> norm_num
      simp_rw [hsq]; exact hμ
    rw [hvar_exp, hg2]
    nlinarith [sq_nonneg (ρ i i).re]
  have hoff_lt_bound : ∀ {i j : Fin d} (hij : i < j),
      let ℓ := pairRound d i j (ne_of_lt hij)
      ∑ ω, (tomoExperimentPMF ρ hρ N ω).toReal * ‖(tomoEstimate d N ω - ρ) i j‖ ^ 2 ≤
        (((tomoBasisDist ρ hρ (.realPair ℓ) i).toReal +
          (tomoBasisDist ρ hρ (.realPair ℓ) j).toReal) / 4 +
         ((tomoBasisDist ρ hρ (.imagPair ℓ) i).toReal +
          (tomoBasisDist ρ hρ (.imagPair ℓ) j).toReal) / 4) / (N : ℝ) := by
    intro i j hij ℓ
    have hne : i ≠ j := ne_of_lt hij
    have hmatch : matchingPartner d ℓ i = j := matchingPartner_pairRound d i j hne
    have hnorm : ∀ ω, ‖(tomoEstimate d N ω - ρ) i j‖ ^ 2 =
        ((tomoEmpFreq d N ω (.realPair ℓ) i - tomoEmpFreq d N ω (.realPair ℓ) j) / 2 -
          (ρ i j).re) ^ 2 +
        ((tomoEmpFreq d N ω (.imagPair ℓ) i - tomoEmpFreq d N ω (.imagPair ℓ) j) / 2 -
          (ρ i j).im) ^ 2 := fun ω => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Matrix.sub_apply, tomoEstimate, Matrix.of_apply, hne, hij, ↓reduceDIte, ↓reduceIte,
        Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
      ring
    simp_rw [hnorm, mul_add, Finset.sum_add_distrib]
    let g : Fin d → ℝ := fun a => ((if a = i then (1 : ℝ) else 0) - (if a = j then 1 else 0)) / 2
    have hg_sq : ∀ a : Fin d, g a ^ 2 =
        ((if a = i then (1 : ℝ) else 0) + (if a = j then 1 else 0)) / 4 := fun a => by
      dsimp only [g]
      by_cases hai : a = i
      · subst hai; simp [hne]; norm_num
      · by_cases haj : a = j
        · subst haj; simp [Ne.symm hne]; norm_num
        · simp [hai, haj]
    have hsum_g : ∀ (b : BasisIdx d) (ω : BasisIdx d × Fin N → Fin d),
        (tomoEmpFreq d N ω b i - tomoEmpFreq d N ω b j) / 2 =
          (∑ t : Fin N, g (ω (b, t))) / (N : ℝ) := fun b ω => by
      simp only [tomoEmpFreq, g, ← Finset.sum_div, Finset.sum_sub_distrib]
      ring
    have hμ_re : ∑ a : Fin d, (tomoBasisDist ρ hρ (.realPair ℓ) a).toReal * g a = (ρ i j).re := by
      have hlin : ∀ a, (tomoBasisDist ρ hρ (.realPair ℓ) a).toReal * g a =
          ((tomoBasisDist ρ hρ (.realPair ℓ) a).toReal * (if a = i then (1 : ℝ) else 0) -
           (tomoBasisDist ρ hρ (.realPair ℓ) a).toReal * (if a = j then (1 : ℝ) else 0)) / 2 :=
        fun _ => by dsimp [g]; ring
      simp_rw [hlin]
      simp only [← Finset.sum_div, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, tomoBasisDist_toReal,
        basisUnitary_realPair, realBeamsplitterUnitary_coe]
      exact realBeamsplitter_paired_diff hHerm ℓ hij hmatch
    have hμ_im : ∑ a : Fin d, (tomoBasisDist ρ hρ (.imagPair ℓ) a).toReal * g a = (ρ i j).im := by
      have hlin : ∀ a, (tomoBasisDist ρ hρ (.imagPair ℓ) a).toReal * g a =
          ((tomoBasisDist ρ hρ (.imagPair ℓ) a).toReal * (if a = i then (1 : ℝ) else 0) -
           (tomoBasisDist ρ hρ (.imagPair ℓ) a).toReal * (if a = j then (1 : ℝ) else 0)) / 2 :=
        fun _ => by dsimp [g]; ring
      simp_rw [hlin]
      simp only [← Finset.sum_div, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, tomoBasisDist_toReal,
        basisUnitary_imagPair, imagBeamsplitterUnitary_coe]
      exact imagBeamsplitter_paired_diff hHerm ℓ hij hmatch
    have hvar_b : ∀ (b : BasisIdx d) (μval : ℝ),
        (∑ a : Fin d, (tomoBasisDist ρ hρ b a).toReal * g a = μval) →
        ∑ ω, (tomoExperimentPMF ρ hρ N ω).toReal *
          ((tomoEmpFreq d N ω b i - tomoEmpFreq d N ω b j) / 2 - μval) ^ 2 ≤
          ((tomoBasisDist ρ hρ b i).toReal + (tomoBasisDist ρ hρ b j).toReal) / 4 / (N : ℝ) := by
      intro b μval hμb
      simp_rw [hsum_g b]
      have h1 := pi_indep_avg_var_eq (fun b' => tomoBasisDist ρ hρ b') N hN b g
      dsimp only at h1
      rw [hμb] at h1
      change ∑ ω, (tomoExperimentPMF ρ hρ N ω).toReal *
        ((∑ t : Fin N, g (ω (b, t))) / (N : ℝ) - μval) ^ 2 = _ at h1
      rw [h1]
      refine div_le_div_of_nonneg_right ?_ hN_pos.le
      have hsum1 : ∑ a : Fin d, (tomoBasisDist ρ hρ b a).toReal = 1 := by
        simp_rw [tomoBasisDist_toReal]
        exact densityMatrix_sum_diag_re (hρ.conj_unitary (basisUnitary d b).property)
      have hexp : ∑ a : Fin d, (tomoBasisDist ρ hρ b a).toReal * (g a - μval) ^ 2 =
          (∑ a : Fin d, (tomoBasisDist ρ hρ b a).toReal * g a ^ 2) - μval ^ 2 := by
        have hpt : ∀ a, (tomoBasisDist ρ hρ b a).toReal * (g a - μval) ^ 2 =
            (tomoBasisDist ρ hρ b a).toReal * g a ^ 2 -
            2 * μval * ((tomoBasisDist ρ hρ b a).toReal * g a) +
            μval ^ 2 * (tomoBasisDist ρ hρ b a).toReal := fun _ => by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hμb, hsum1]
        ring
      have hg2 : ∑ a : Fin d, (tomoBasisDist ρ hρ b a).toReal * g a ^ 2 =
          ((tomoBasisDist ρ hρ b i).toReal + (tomoBasisDist ρ hρ b j).toReal) / 4 := by
        simp_rw [hg_sq]
        simp only [← mul_div_assoc, ← Finset.sum_div, mul_add, Finset.sum_add_distrib,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hexp, hg2]
      nlinarith [sq_nonneg μval]
    have hre := hvar_b (.realPair ℓ) (ρ i j).re hμ_re
    have him := hvar_b (.imagPair ℓ) (ρ i j).im hμ_im
    rw [add_div]
    exact add_le_add hre him
  have hsym_norm : ∀ (i j : Fin d) (ω : BasisIdx d × Fin N → Fin d),
      ‖(tomoEstimate d N ω - ρ) j i‖ ^ 2 = ‖(tomoEstimate d N ω - ρ) i j‖ ^ 2 := by
    intro i j ω
    have hE : (tomoEstimate d N ω - ρ).IsHermitian := (tomoEstimate_isHermitian d N ω).sub hHerm
    have hji : (tomoEstimate d N ω - ρ) j i = star ((tomoEstimate d N ω - ρ) i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hE.eq j) i).symm
    rw [hji, norm_star]
  -- Bound the full double sum via diagonal + sum over matching rounds `ℓ`
  have hsplit :
      ∑ i : Fin d, ∑ j : Fin d,
          ∑ ω, (tomoExperimentPMF ρ hρ N ω).toReal * ‖(tomoEstimate d N ω - ρ) i j‖ ^ 2 =
        (∑ i : Fin d, ∑ ω,
          (tomoExperimentPMF ρ hρ N ω).toReal * ‖(tomoEstimate d N ω - ρ) i i‖ ^ 2) +
        (∑ i : Fin d, ∑ j : Fin d, if i ≠ j then
          ∑ ω, (tomoExperimentPMF ρ hρ N ω).toReal *
            ‖(tomoEstimate d N ω - ρ) i j‖ ^ 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    have hfilt : ∑ j : Fin d, (if i ≠ j then
        ∑ ω, (tomoExperimentPMF ρ hρ N ω).toReal * ‖(tomoEstimate d N ω - ρ) i j‖ ^ 2 else 0) =
        ∑ j ∈ Finset.univ.erase i,
          ∑ ω, (tomoExperimentPMF ρ hρ N ω).toReal * ‖(tomoEstimate d N ω - ρ) i j‖ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1.symm]
    exact hfilt.symm
  rw [hsplit]
  have hdiag_sum :
      ∑ i : Fin d, ∑ ω, (tomoExperimentPMF ρ hρ N ω).toReal * ‖(tomoEstimate d N ω - ρ) i i‖ ^ 2 ≤
        1 / (N : ℝ) := by
    calc _ ≤ ∑ i : Fin d, (ρ i i).re / (N : ℝ) := Finset.sum_le_sum fun i _ => hdiag_bound i
      _ = (∑ i : Fin d, (ρ i i).re) / (N : ℝ) := (Finset.sum_div _ _ _).symm
      _ = 1 / (N : ℝ) := by rw [densityMatrix_sum_diag_re hρ]
  have hoff_sum :
      ∑ i : Fin d, ∑ j : Fin d, (if i ≠ j then
        ∑ ω, (tomoExperimentPMF ρ hρ N ω).toReal * ‖(tomoEstimate d N ω - ρ) i j‖ ^ 2 else 0) ≤
        (d : ℝ) / (N : ℝ) := by
    have hpt : ∀ i j : Fin d, (if i ≠ j then
        ∑ ω, (tomoExperimentPMF ρ hρ N ω).toReal * ‖(tomoEstimate d N ω - ρ) i j‖ ^ 2 else 0) ≤
        ∑ ℓ : Fin (matchingCount d), if matchingPartner d ℓ i = j ∧ i ≠ j then
          (((tomoBasisDist ρ hρ (.realPair ℓ) i).toReal +
            (tomoBasisDist ρ hρ (.realPair ℓ) j).toReal) / 4 +
           ((tomoBasisDist ρ hρ (.imagPair ℓ) i).toReal +
            (tomoBasisDist ρ hρ (.imagPair ℓ) j).toReal) / 4) / (N : ℝ) else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, ↓reduceIte, ne_eq, not_false_eq_true, and_true]
        set ℓ0 := pairRound d i j hij
        have hcollapse :
            ∑ ℓ : Fin (matchingCount d), (if matchingPartner d ℓ i = j then
              (((tomoBasisDist ρ hρ (.realPair ℓ) i).toReal +
                (tomoBasisDist ρ hρ (.realPair ℓ) j).toReal) / 4 +
               ((tomoBasisDist ρ hρ (.imagPair ℓ) i).toReal +
                (tomoBasisDist ρ hρ (.imagPair ℓ) j).toReal) / 4) / (N : ℝ) else 0) =
            (((tomoBasisDist ρ hρ (.realPair ℓ0) i).toReal +
              (tomoBasisDist ρ hρ (.realPair ℓ0) j).toReal) / 4 +
             ((tomoBasisDist ρ hρ (.imagPair ℓ0) i).toReal +
              (tomoBasisDist ρ hρ (.imagPair ℓ0) j).toReal) / 4) / (N : ℝ) := by
          refine Finset.sum_eq_single ℓ0 (fun ℓ _ hℓ => ?_)
            (fun h => (h (Finset.mem_univ _)).elim) |>.trans ?_
          · have hnot : matchingPartner d ℓ i ≠ j := fun h =>
              hℓ (pairRound_unique d i j hij ℓ h)
            simp [hnot]
          · simp [ℓ0, matchingPartner_pairRound d i j hij]
        rw [hcollapse]
        by_cases hlt : i < j
        · exact hoff_lt_bound hlt
        · have hlt' : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
          have hℓsym : ℓ0 = pairRound d j i (ne_of_lt hlt') := (pairRound_symm d i j hij).symm
          have h := hoff_lt_bound hlt'
          dsimp only at h
          simp_rw [hsym_norm j i]
          rw [← hℓsym] at h
          exact h.trans_eq (by ring)
    calc _ ≤ ∑ i : Fin d, ∑ j : Fin d, ∑ ℓ : Fin (matchingCount d),
            if matchingPartner d ℓ i = j ∧ i ≠ j then
              (((tomoBasisDist ρ hρ (.realPair ℓ) i).toReal +
                (tomoBasisDist ρ hρ (.realPair ℓ) j).toReal) / 4 +
               ((tomoBasisDist ρ hρ (.imagPair ℓ) i).toReal +
                (tomoBasisDist ρ hρ (.imagPair ℓ) j).toReal) / 4) / (N : ℝ) else 0 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = ∑ ℓ : Fin (matchingCount d), ∑ i : Fin d,
            if i ≠ matchingPartner d ℓ i then
              (((tomoBasisDist ρ hρ (.realPair ℓ) i).toReal +
                (tomoBasisDist ρ hρ (.realPair ℓ) (matchingPartner d ℓ i)).toReal) / 4 +
               ((tomoBasisDist ρ hρ (.imagPair ℓ) i).toReal +
                (tomoBasisDist ρ hρ (.imagPair ℓ) (matchingPartner d ℓ i)).toReal) / 4) / (N : ℝ)
            else 0 := by
          have hswap1 :
              ∑ i : Fin d, ∑ j : Fin d, ∑ ℓ : Fin (matchingCount d),
                (if matchingPartner d ℓ i = j ∧ i ≠ j then
                  (((tomoBasisDist ρ hρ (.realPair ℓ) i).toReal +
                    (tomoBasisDist ρ hρ (.realPair ℓ) j).toReal) / 4 +
                   ((tomoBasisDist ρ hρ (.imagPair ℓ) i).toReal +
                    (tomoBasisDist ρ hρ (.imagPair ℓ) j).toReal) / 4) / (N : ℝ) else 0) =
              ∑ ℓ : Fin (matchingCount d), ∑ i : Fin d, ∑ j : Fin d,
                (if matchingPartner d ℓ i = j ∧ i ≠ j then
                  (((tomoBasisDist ρ hρ (.realPair ℓ) i).toReal +
                    (tomoBasisDist ρ hρ (.realPair ℓ) j).toReal) / 4 +
                   ((tomoBasisDist ρ hρ (.imagPair ℓ) i).toReal +
                    (tomoBasisDist ρ hρ (.imagPair ℓ) j).toReal) / 4) / (N : ℝ) else 0) := by
            calc _ = ∑ i : Fin d, ∑ ℓ : Fin (matchingCount d), ∑ j : Fin d, _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ ℓ : Fin (matchingCount d), ∑ i : Fin d, ∑ j : Fin d, _ := Finset.sum_comm
          rw [hswap1]
          refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_eq_single (matchingPartner d ℓ i)
            (fun j _ hjp => by simp [hjp.symm]) (fun h => (h (Finset.mem_univ _)).elim) |>.trans ?_
          simp
      _ ≤ ∑ ℓ : Fin (matchingCount d), ∑ i : Fin d,
            (((tomoBasisDist ρ hρ (.realPair ℓ) i).toReal +
              (tomoBasisDist ρ hρ (.realPair ℓ) (matchingPartner d ℓ i)).toReal) / 4 +
             ((tomoBasisDist ρ hρ (.imagPair ℓ) i).toReal +
              (tomoBasisDist ρ hρ (.imagPair ℓ) (matchingPartner d ℓ i)).toReal) / 4) /
              (N : ℝ) := by
          refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · exact le_rfl
          · positivity
      _ = ∑ _ℓ : Fin (matchingCount d), (1 : ℝ) / (N : ℝ) := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          let e : Fin d ≃ Fin d :=
            ⟨matchingPartner d ℓ, matchingPartner d ℓ,
              matchingPartner_involutive d ℓ, matchingPartner_involutive d ℓ⟩
          have hsum_b : ∀ b : BasisIdx d,
              ∑ i : Fin d, (tomoBasisDist ρ hρ b i).toReal = 1 := fun b => by
            simp_rw [tomoBasisDist_toReal]
            exact densityMatrix_sum_diag_re (hρ.conj_unitary (basisUnitary d b).property)
          have hsum_p : ∀ b : BasisIdx d,
              ∑ i : Fin d, (tomoBasisDist ρ hρ b (matchingPartner d ℓ i)).toReal = 1 := fun b =>
            (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans (hsum_b b)
          rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
            Finset.sum_add_distrib, Finset.sum_add_distrib,
            hsum_b (.realPair ℓ), hsum_p (.realPair ℓ),
            hsum_b (.imagPair ℓ), hsum_p (.imagPair ℓ)]
          ring
      _ = (matchingCount d : ℝ) / (N : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (d : ℝ) / (N : ℝ) := by
          gcongr
          exact_mod_cast matchingCount_le d
  linarith [show ((d : ℝ) + 1) / (N : ℝ) = 1 / (N : ℝ) + (d : ℝ) / (N : ℝ) by ring]

private theorem tomo_frobenius_hasBoundedDifferences {d N : ℕ} (hN : 0 < N)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Cslib.Probability.HasBoundedDifferences
      (fun ω : BasisIdx d × Fin N → Fin d =>
        Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖(tomoEstimate d N ω - ρ) i j‖ ^ 2))
      (fun _ => Real.sqrt 2 / (N : ℝ)) := by
  intro ω idx a
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let ω' := Function.update ω idx a
  -- Frobenius triangle inequality via `EuclideanSpace ℂ (Fin d × Fin d)`
  let toVec : Matrix (Fin d) (Fin d) ℂ → EuclideanSpace ℂ (Fin d × Fin d) :=
    fun M => WithLp.toLp 2 (fun p => M p.1 p.2)
  have hnorm_toVec : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      ‖toVec M‖ = Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2) := fun M => by
    rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  have htri :
      |Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖(tomoEstimate d N ω' - ρ) i j‖ ^ 2) -
        Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖(tomoEstimate d N ω - ρ) i j‖ ^ 2)| ≤
        Real.sqrt (∑ i : Fin d, ∑ j : Fin d,
          ‖(tomoEstimate d N ω' - tomoEstimate d N ω) i j‖ ^ 2) := by
    rw [← hnorm_toVec, ← hnorm_toVec, ← hnorm_toVec]
    have hsub : toVec (tomoEstimate d N ω' - ρ) - toVec (tomoEstimate d N ω - ρ) =
        toVec (tomoEstimate d N ω' - tomoEstimate d N ω) := by
      ext ⟨i, j⟩; simp [toVec]
    rw [← hsub]
    exact abs_norm_sub_norm_le _ _
  refine htri.trans ?_
  suffices hsq : ∑ i : Fin d, ∑ j : Fin d,
      ‖(tomoEstimate d N ω' - tomoEstimate d N ω) i j‖ ^ 2 ≤ 2 / (N : ℝ) ^ 2 by
    calc Real.sqrt (∑ i : Fin d, ∑ j : Fin d,
            ‖(tomoEstimate d N ω' - tomoEstimate d N ω) i j‖ ^ 2)
        ≤ Real.sqrt (2 / (N : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 2 / (N : ℝ) := by
          rw [Real.sqrt_div (by norm_num), Real.sqrt_sq hN_pos.le]
  -- Compute how `tomoEmpFreq` changes under updating `idx = (b0, t0)` to `a`
  rcases idx with ⟨b0, t0⟩
  have hfreq_ne : ∀ b : BasisIdx d, b ≠ b0 → ∀ x : Fin d,
      tomoEmpFreq d N ω' b x = tomoEmpFreq d N ω b x := by
    intro b hb x
    simp only [tomoEmpFreq]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have hne : (b, t) ≠ (b0, t0) := fun h => hb (Prod.mk.inj h).1
    simp [ω', Function.update_of_ne hne]
  have hfreq_diff : ∀ x : Fin d,
      tomoEmpFreq d N ω' b0 x - tomoEmpFreq d N ω b0 x =
        ((if a = x then (1 : ℝ) else 0) - (if ω (b0, t0) = x then 1 else 0)) / (N : ℝ) := by
    intro x
    simp only [tomoEmpFreq, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine (Finset.sum_eq_single t0 (fun t _ ht => ?_)
      (fun h => (h (Finset.mem_univ _)).elim)).trans ?_
    · have hne : (b0, t) ≠ (b0, t0) := fun h => ht (Prod.mk.inj h).2
      simp [ω', Function.update_of_ne hne]
    · simp [ω']
  cases b0 with
  | std =>
      have hoff : ∀ i j : Fin d, i ≠ j →
          (tomoEstimate d N ω' - tomoEstimate d N ω) i j = 0 := by
        intro i j hij
        simp only [Matrix.sub_apply, tomoEstimate, Matrix.of_apply, hij, ↓reduceDIte]
        by_cases hlt : i < j
        · simp only [hlt, ↓reduceIte, hfreq_ne (.realPair _) (by simp),
            hfreq_ne (.imagPair _) (by simp), sub_self]
        · simp only [hlt, ↓reduceIte, hfreq_ne (.realPair _) (by simp),
            hfreq_ne (.imagPair _) (by simp), sub_self]
      have hdiag : ∀ i : Fin d,
          ‖(tomoEstimate d N ω' - tomoEstimate d N ω) i i‖ ^ 2 =
            (((if a = i then (1 : ℝ) else 0) -
              (if ω (.std, t0) = i then 1 else 0)) / (N : ℝ)) ^ 2 := by
        intro i
        simp only [Matrix.sub_apply, tomoEstimate, Matrix.of_apply, ↓reduceDIte,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs, hfreq_diff i]
      have hcollapse :
          ∑ i : Fin d, ∑ j : Fin d, ‖(tomoEstimate d N ω' - tomoEstimate d N ω) i j‖ ^ 2 =
            ∑ i : Fin d, ‖(tomoEstimate d N ω' - tomoEstimate d N ω) i i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_eq_single i (fun j _ hji => by simp [hoff i j hji.symm])
            (fun h => (h (Finset.mem_univ _)).elim)
      rw [hcollapse]
      simp_rw [hdiag, div_pow, ← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have hpt : ∀ i : Fin d,
          ((if a = i then (1 : ℝ) else 0) - (if ω (.std, t0) = i then 1 else 0)) ^ 2 ≤
            (if a = i then (1 : ℝ) else 0) + (if ω (.std, t0) = i then 1 else 0) := fun i => by
        split_ifs <;> norm_num
      calc ∑ i : Fin d, _ ≤ ∑ i : Fin d,
            ((if a = i then (1 : ℝ) else 0) + (if ω (.std, t0) = i then 1 else 0)) :=
            Finset.sum_le_sum fun i _ => hpt i
        _ = 2 := by rw [Finset.sum_add_distrib]; simp; norm_num
  | realPair ℓ0 =>
      have hterm : ∀ i j : Fin d,
          ‖(tomoEstimate d N ω' - tomoEstimate d N ω) i j‖ ^ 2 ≤
            if matchingPartner d ℓ0 i = j ∧ i ≠ j then
              (((if a = i then (1 : ℝ) else 0) + (if a = j then 1 else 0) +
                (if ω (.realPair ℓ0, t0) = i then 1 else 0) +
                (if ω (.realPair ℓ0, t0) = j then 1 else 0)) / (2 * (N : ℝ))) ^ 2
            else 0 := by
        intro i j
        by_cases hij : i = j
        · subst hij
          simp [Matrix.sub_apply, tomoEstimate, hfreq_ne .std (by simp)]
        · have hne : i ≠ j := hij
          by_cases hmatch : matchingPartner d ℓ0 i = j
          · simp only [hmatch, hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            have hpr : pairRound d i j hne = ℓ0 := (pairRound_unique d i j hne ℓ0 hmatch).symm
            have hpr' : pairRound d j i hne.symm = ℓ0 := (pairRound_symm d i j hne).trans hpr
            have hdiff_abs :
                |(tomoEmpFreq d N ω' (.realPair ℓ0) i - tomoEmpFreq d N ω' (.realPair ℓ0) j) / 2 -
                  (tomoEmpFreq d N ω (.realPair ℓ0) i - tomoEmpFreq d N ω (.realPair ℓ0) j) / 2| ≤
                ((if a = i then (1 : ℝ) else 0) + (if a = j then 1 else 0) +
                  (if ω (.realPair ℓ0, t0) = i then 1 else 0) +
                  (if ω (.realPair ℓ0, t0) = j then 1 else 0)) / (2 * (N : ℝ)) := by
              have hrew :
                  (tomoEmpFreq d N ω' (.realPair ℓ0) i - tomoEmpFreq d N ω' (.realPair ℓ0) j) / 2 -
                    (tomoEmpFreq d N ω (.realPair ℓ0) i - tomoEmpFreq d N ω (.realPair ℓ0) j) / 2 =
                  ((tomoEmpFreq d N ω' (.realPair ℓ0) i - tomoEmpFreq d N ω (.realPair ℓ0) i) -
                    (tomoEmpFreq d N ω' (.realPair ℓ0) j -
                      tomoEmpFreq d N ω (.realPair ℓ0) j)) / 2 := by
                ring
              rw [hrew, hfreq_diff i, hfreq_diff j]
              have hcomb :
                  (((if a = i then (1 : ℝ) else 0) - (if ω (.realPair ℓ0, t0) = i then 1 else 0)) /
                      (N : ℝ) -
                    ((if a = j then (1 : ℝ) else 0) - (if ω (.realPair ℓ0, t0) = j then 1 else 0)) /
                      (N : ℝ)) / 2 =
                  (((if a = i then (1 : ℝ) else 0) - (if a = j then 1 else 0)) -
                    ((if ω (.realPair ℓ0, t0) = i then 1 else 0) -
                      (if ω (.realPair ℓ0, t0) = j then 1 else 0))) / (2 * (N : ℝ)) := by ring
              rw [hcomb, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * N)]
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              split_ifs <;> norm_num
            by_cases hlt : i < j
            · have hval : (tomoEstimate d N ω' - tomoEstimate d N ω) i j =
                  (((tomoEmpFreq d N ω' (.realPair ℓ0) i -
                      tomoEmpFreq d N ω' (.realPair ℓ0) j) / 2 -
                    (tomoEmpFreq d N ω (.realPair ℓ0) i - tomoEmpFreq d N ω (.realPair ℓ0) j) / 2 :
                      ℝ) : ℂ) := by
                simp only [Matrix.sub_apply, tomoEstimate, Matrix.of_apply, hne, hlt, ↓reduceDIte,
                  hpr, hfreq_ne (.imagPair ℓ0) (by simp)]
                push_cast; ring
              rw [hval, Complex.norm_real, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
            · have hval : (tomoEstimate d N ω' - tomoEstimate d N ω) i j =
                  (-(((tomoEmpFreq d N ω' (.realPair ℓ0) i -
                      tomoEmpFreq d N ω' (.realPair ℓ0) j) / 2 -
                    (tomoEmpFreq d N ω (.realPair ℓ0) i - tomoEmpFreq d N ω (.realPair ℓ0) j) / 2 :
                      ℝ) : ℂ)) := by
                simp only [Matrix.sub_apply, tomoEstimate, Matrix.of_apply, hne, hlt, ↓reduceDIte,
                  hpr', hfreq_ne (.imagPair ℓ0) (by simp)]
                push_cast; ring
              rw [hval, norm_neg, Complex.norm_real, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
          · simp only [hmatch, false_and, ↓reduceIte]
            have hpr_ne : pairRound d i j hne ≠ ℓ0 := fun h =>
              hmatch (by rw [← h, matchingPartner_pairRound])
            have hpr_ne' : pairRound d j i hne.symm ≠ ℓ0 := fun h =>
              hpr_ne ((pairRound_symm d i j hne).symm.trans h)
            have hzero : (tomoEstimate d N ω' - tomoEstimate d N ω) i j = 0 := by
              simp only [Matrix.sub_apply, tomoEstimate, Matrix.of_apply, hne, ↓reduceDIte]
              by_cases hlt : i < j
              · simp [hlt, hfreq_ne (.realPair (pairRound d i j hne)) (by simp [hpr_ne]),
                  hfreq_ne (.imagPair (pairRound d i j hne)) (by simp)]
              · simp [hlt, hfreq_ne (.realPair (pairRound d j i hne.symm)) (by simp [hpr_ne']),
                  hfreq_ne (.imagPair (pairRound d j i hne.symm)) (by simp)]
            simp [hzero]
      -- Each of `a` and `ω(.realPair ℓ0, t0)` hits at most 2 directed pairs `(x, p x)`, `(p x, x)`.
      calc ∑ i : Fin d, ∑ j : Fin d, ‖(tomoEstimate d N ω' - tomoEstimate d N ω) i j‖ ^ 2
          ≤ ∑ i : Fin d, ∑ j : Fin d,
              if matchingPartner d ℓ0 i = j ∧ i ≠ j then
                (((if a = i then (1 : ℝ) else 0) + (if a = j then 1 else 0) +
                  (if ω (.realPair ℓ0, t0) = i then 1 else 0) +
                  (if ω (.realPair ℓ0, t0) = j then 1 else 0)) / (2 * (N : ℝ))) ^ 2
              else 0 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
        _ = ∑ i : Fin d,
              if i ≠ matchingPartner d ℓ0 i then
                (((if a = i then (1 : ℝ) else 0) + (if a = matchingPartner d ℓ0 i then 1 else 0) +
                  (if ω (.realPair ℓ0, t0) = i then 1 else 0) +
                  (if ω (.realPair ℓ0, t0) = matchingPartner d ℓ0 i then 1 else 0)) /
                  (2 * (N : ℝ))) ^ 2
              else 0 := by
            refine Finset.sum_congr rfl fun i _ =>
              Finset.sum_eq_single (matchingPartner d ℓ0 i)
                (fun j _ hjp => by simp [hjp.symm])
                (fun h => (h (Finset.mem_univ _)).elim) |>.trans (by simp)
        _ ≤ ∑ i : Fin d,
              ((if a = i then (1 : ℝ) else 0) + (if a = matchingPartner d ℓ0 i then 1 else 0) +
               (if ω (.realPair ℓ0, t0) = i then 1 else 0) +
               (if ω (.realPair ℓ0, t0) = matchingPartner d ℓ0 i then 1 else 0)) /
              (2 * (N : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hne : i ≠ matchingPartner d ℓ0 i
            · rw [ite_eq_left hne]
              set S : ℝ := (if a = i then (1 : ℝ) else 0) +
                (if a = matchingPartner d ℓ0 i then 1 else 0) +
                (if ω (.realPair ℓ0, t0) = i then 1 else 0) +
                (if ω (.realPair ℓ0, t0) = matchingPartner d ℓ0 i then 1 else 0)
              have hnum : S ^ 2 ≤ 2 * S := by
                have h1 : (if a = i then (1 : ℝ) else 0) +
                    (if a = matchingPartner d ℓ0 i then 1 else 0) ≤ 1 := by
                  by_cases h1 : a = i <;> by_cases h2 : a = matchingPartner d ℓ0 i
                  · exact absurd (h1.symm.trans h2) hne
                  · rw [ite_eq_left h1, ite_eq_right h2]; norm_num
                  · rw [ite_eq_right h1, ite_eq_left h2]; norm_num
                  · rw [ite_eq_right h1, ite_eq_right h2]; norm_num
                have h2 : (if ω (.realPair ℓ0, t0) = i then (1 : ℝ) else 0) +
                    (if ω (.realPair ℓ0, t0) = matchingPartner d ℓ0 i then 1 else 0) ≤ 1 := by
                  by_cases ha : ω (.realPair ℓ0, t0) = i <;>
                    by_cases hb : ω (.realPair ℓ0, t0) = matchingPartner d ℓ0 i
                  · exact absurd (ha.symm.trans hb) hne
                  · rw [ite_eq_left ha, ite_eq_right hb]; norm_num
                  · rw [ite_eq_right ha, ite_eq_left hb]; norm_num
                  · rw [ite_eq_right ha, ite_eq_right hb]; norm_num
                have hnn : 0 ≤ S := by dsimp only [S]; split_ifs <;> norm_num
                dsimp only [S] at hnn ⊢
                nlinarith
              rw [div_pow, mul_pow]
              calc S ^ 2 / (2 ^ 2 * (N : ℝ) ^ 2)
                  ≤ (2 * S) / (2 ^ 2 * (N : ℝ) ^ 2) :=
                    div_le_div_of_nonneg_right hnum (by positivity)
                _ = S / (2 * (N : ℝ) ^ 2) := by ring
            · rw [ite_eq_right hne]
              exact div_nonneg (by split_ifs <;> norm_num) (by positivity)
        _ = 2 / (N : ℝ) ^ 2 := by
            let e : Fin d ≃ Fin d :=
              ⟨matchingPartner d ℓ0, matchingPartner d ℓ0,
                matchingPartner_involutive d ℓ0, matchingPartner_involutive d ℓ0⟩
            have hsum_p : ∀ c : Fin d,
                ∑ i : Fin d, (if c = matchingPartner d ℓ0 i then (1 : ℝ) else 0) = 1 := fun c =>
              (Fintype.sum_equiv e _ (fun j => if c = j then (1 : ℝ) else 0)
                (fun _ => rfl)).trans (by simp)
            rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
              Finset.sum_add_distrib, hsum_p a, hsum_p (ω (.realPair ℓ0, t0))]
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            ring
  | imagPair ℓ0 =>
      have hterm : ∀ i j : Fin d,
          ‖(tomoEstimate d N ω' - tomoEstimate d N ω) i j‖ ^ 2 ≤
            if matchingPartner d ℓ0 i = j ∧ i ≠ j then
              (((if a = i then (1 : ℝ) else 0) + (if a = j then 1 else 0) +
                (if ω (.imagPair ℓ0, t0) = i then 1 else 0) +
                (if ω (.imagPair ℓ0, t0) = j then 1 else 0)) / (2 * (N : ℝ))) ^ 2
            else 0 := by
        intro i j
        by_cases hij : i = j
        · subst hij
          simp [Matrix.sub_apply, tomoEstimate, hfreq_ne .std (by simp)]
        · have hne : i ≠ j := hij
          by_cases hmatch : matchingPartner d ℓ0 i = j
          · simp only [hmatch, hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            have hpr : pairRound d i j hne = ℓ0 := (pairRound_unique d i j hne ℓ0 hmatch).symm
            have hpr' : pairRound d j i hne.symm = ℓ0 := (pairRound_symm d i j hne).trans hpr
            have hdiff_abs :
                |(tomoEmpFreq d N ω' (.imagPair ℓ0) i - tomoEmpFreq d N ω' (.imagPair ℓ0) j) / 2 -
                  (tomoEmpFreq d N ω (.imagPair ℓ0) i - tomoEmpFreq d N ω (.imagPair ℓ0) j) / 2| ≤
                ((if a = i then (1 : ℝ) else 0) + (if a = j then 1 else 0) +
                  (if ω (.imagPair ℓ0, t0) = i then 1 else 0) +
                  (if ω (.imagPair ℓ0, t0) = j then 1 else 0)) / (2 * (N : ℝ)) := by
              have hrew :
                  (tomoEmpFreq d N ω' (.imagPair ℓ0) i - tomoEmpFreq d N ω' (.imagPair ℓ0) j) / 2 -
                    (tomoEmpFreq d N ω (.imagPair ℓ0) i - tomoEmpFreq d N ω (.imagPair ℓ0) j) / 2 =
                  ((tomoEmpFreq d N ω' (.imagPair ℓ0) i - tomoEmpFreq d N ω (.imagPair ℓ0) i) -
                    (tomoEmpFreq d N ω' (.imagPair ℓ0) j -
                      tomoEmpFreq d N ω (.imagPair ℓ0) j)) / 2 := by
                ring
              rw [hrew, hfreq_diff i, hfreq_diff j]
              have hcomb :
                  (((if a = i then (1 : ℝ) else 0) - (if ω (.imagPair ℓ0, t0) = i then 1 else 0)) /
                      (N : ℝ) -
                    ((if a = j then (1 : ℝ) else 0) - (if ω (.imagPair ℓ0, t0) = j then 1 else 0)) /
                      (N : ℝ)) / 2 =
                  (((if a = i then (1 : ℝ) else 0) - (if a = j then 1 else 0)) -
                    ((if ω (.imagPair ℓ0, t0) = i then 1 else 0) -
                      (if ω (.imagPair ℓ0, t0) = j then 1 else 0))) / (2 * (N : ℝ)) := by ring
              rw [hcomb, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * N)]
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              split_ifs <;> norm_num
            by_cases hlt : i < j
            · have hval : (tomoEstimate d N ω' - tomoEstimate d N ω) i j =
                  (((tomoEmpFreq d N ω' (.imagPair ℓ0) i -
                      tomoEmpFreq d N ω' (.imagPair ℓ0) j) / 2 -
                    (tomoEmpFreq d N ω (.imagPair ℓ0) i - tomoEmpFreq d N ω (.imagPair ℓ0) j) / 2 :
                      ℝ) : ℂ) * Complex.I := by
                simp only [Matrix.sub_apply, tomoEstimate, Matrix.of_apply, hne, hlt, ↓reduceDIte,
                  hpr, hfreq_ne (.realPair ℓ0) (by simp)]
                push_cast; ring
              rw [hval, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
            · have hval : (tomoEstimate d N ω' - tomoEstimate d N ω) i j =
                  (((tomoEmpFreq d N ω' (.imagPair ℓ0) i -
                      tomoEmpFreq d N ω' (.imagPair ℓ0) j) / 2 -
                    (tomoEmpFreq d N ω (.imagPair ℓ0) i - tomoEmpFreq d N ω (.imagPair ℓ0) j) / 2 :
                      ℝ) : ℂ) * Complex.I := by
                simp only [Matrix.sub_apply, tomoEstimate, Matrix.of_apply, hne, hlt, ↓reduceDIte,
                  hpr', hfreq_ne (.realPair ℓ0) (by simp)]
                push_cast; ring
              rw [hval, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
          · simp only [hmatch, false_and, ↓reduceIte]
            have hpr_ne : pairRound d i j hne ≠ ℓ0 := fun h =>
              hmatch (by rw [← h, matchingPartner_pairRound])
            have hpr_ne' : pairRound d j i hne.symm ≠ ℓ0 := fun h =>
              hpr_ne ((pairRound_symm d i j hne).symm.trans h)
            have hzero : (tomoEstimate d N ω' - tomoEstimate d N ω) i j = 0 := by
              simp only [Matrix.sub_apply, tomoEstimate, Matrix.of_apply, hne, ↓reduceDIte]
              by_cases hlt : i < j
              · simp [hlt, hfreq_ne (.imagPair (pairRound d i j hne)) (by simp [hpr_ne]),
                  hfreq_ne (.realPair (pairRound d i j hne)) (by simp)]
              · simp [hlt, hfreq_ne (.imagPair (pairRound d j i hne.symm)) (by simp [hpr_ne']),
                  hfreq_ne (.realPair (pairRound d j i hne.symm)) (by simp)]
            simp [hzero]
      calc ∑ i : Fin d, ∑ j : Fin d, ‖(tomoEstimate d N ω' - tomoEstimate d N ω) i j‖ ^ 2
          ≤ ∑ i : Fin d, ∑ j : Fin d,
              if matchingPartner d ℓ0 i = j ∧ i ≠ j then
                (((if a = i then (1 : ℝ) else 0) + (if a = j then 1 else 0) +
                  (if ω (.imagPair ℓ0, t0) = i then 1 else 0) +
                  (if ω (.imagPair ℓ0, t0) = j then 1 else 0)) / (2 * (N : ℝ))) ^ 2
              else 0 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
        _ = ∑ i : Fin d,
              if i ≠ matchingPartner d ℓ0 i then
                (((if a = i then (1 : ℝ) else 0) + (if a = matchingPartner d ℓ0 i then 1 else 0) +
                  (if ω (.imagPair ℓ0, t0) = i then 1 else 0) +
                  (if ω (.imagPair ℓ0, t0) = matchingPartner d ℓ0 i then 1 else 0)) /
                  (2 * (N : ℝ))) ^ 2
              else 0 := by
            refine Finset.sum_congr rfl fun i _ =>
              Finset.sum_eq_single (matchingPartner d ℓ0 i)
                (fun j _ hjp => by simp [hjp.symm])
                (fun h => (h (Finset.mem_univ _)).elim) |>.trans (by simp)
        _ ≤ ∑ i : Fin d,
              ((if a = i then (1 : ℝ) else 0) + (if a = matchingPartner d ℓ0 i then 1 else 0) +
               (if ω (.imagPair ℓ0, t0) = i then 1 else 0) +
               (if ω (.imagPair ℓ0, t0) = matchingPartner d ℓ0 i then 1 else 0)) /
              (2 * (N : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hne : i ≠ matchingPartner d ℓ0 i
            · rw [ite_eq_left hne]
              set S : ℝ := (if a = i then (1 : ℝ) else 0) +
                (if a = matchingPartner d ℓ0 i then 1 else 0) +
                (if ω (.imagPair ℓ0, t0) = i then 1 else 0) +
                (if ω (.imagPair ℓ0, t0) = matchingPartner d ℓ0 i then 1 else 0)
              have hnum : S ^ 2 ≤ 2 * S := by
                have h1 : (if a = i then (1 : ℝ) else 0) +
                    (if a = matchingPartner d ℓ0 i then 1 else 0) ≤ 1 := by
                  by_cases h1 : a = i <;> by_cases h2 : a = matchingPartner d ℓ0 i
                  · exact absurd (h1.symm.trans h2) hne
                  · rw [ite_eq_left h1, ite_eq_right h2]; norm_num
                  · rw [ite_eq_right h1, ite_eq_left h2]; norm_num
                  · rw [ite_eq_right h1, ite_eq_right h2]; norm_num
                have h2 : (if ω (.imagPair ℓ0, t0) = i then (1 : ℝ) else 0) +
                    (if ω (.imagPair ℓ0, t0) = matchingPartner d ℓ0 i then 1 else 0) ≤ 1 := by
                  by_cases ha : ω (.imagPair ℓ0, t0) = i <;>
                    by_cases hb : ω (.imagPair ℓ0, t0) = matchingPartner d ℓ0 i
                  · exact absurd (ha.symm.trans hb) hne
                  · rw [ite_eq_left ha, ite_eq_right hb]; norm_num
                  · rw [ite_eq_right ha, ite_eq_left hb]; norm_num
                  · rw [ite_eq_right ha, ite_eq_right hb]; norm_num
                have hnn : 0 ≤ S := by dsimp only [S]; split_ifs <;> norm_num
                dsimp only [S] at hnn ⊢
                nlinarith
              rw [div_pow, mul_pow]
              calc S ^ 2 / (2 ^ 2 * (N : ℝ) ^ 2)
                  ≤ (2 * S) / (2 ^ 2 * (N : ℝ) ^ 2) :=
                    div_le_div_of_nonneg_right hnum (by positivity)
                _ = S / (2 * (N : ℝ) ^ 2) := by ring
            · rw [ite_eq_right hne]
              exact div_nonneg (by split_ifs <;> norm_num) (by positivity)
        _ = 2 / (N : ℝ) ^ 2 := by
            let e : Fin d ≃ Fin d :=
              ⟨matchingPartner d ℓ0, matchingPartner d ℓ0,
                matchingPartner_involutive d ℓ0, matchingPartner_involutive d ℓ0⟩
            have hsum_p : ∀ c : Fin d,
                ∑ i : Fin d, (if c = matchingPartner d ℓ0 i then (1 : ℝ) else 0) = 1 := fun c =>
              (Fintype.sum_equiv e _ (fun j => if c = j then (1 : ℝ) else 0)
                (fun _ => rfl)).trans (by simp)
            rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
              Finset.sum_add_distrib, hsum_p a, hsum_p (ω (.imagPair ℓ0, t0))]
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            ring

private theorem half_le_log_two' : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    have hinv : (Real.exp (1 / 2))⁻¹ = Real.exp (-1 / 2) := by
      rw [← Real.exp_neg]; ring_nf
    rw [← hinv] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h2

/-- **Section 4 Quantum State Tomography Guarantee (`main.tex:957–966`)**: measuring copies of an
unknown `d`-dimensional density matrix `ρ` (`d ≥ 1`) in the `≤ 2 d + 1` matching bases with
`N = tomoCopiesPerBasis d ε δ` copies per basis achieves trace distance
`D_tr(tomoEstimate d N ω, ρ) ≤ ε` with probability at least `1 - δ`, using
`O(d³ log(2/δ) / ε²)` copies (which implies Section 4's `O(d⁴ log(2/δ) / ε²)` copy and
`O(d⁵ log(2/δ) / ε²)` classical operation bounds). -/
theorem section_4_tomography_guarantee {d : ℕ} (hd : 0 < d)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let N := tomoCopiesPerBasis d ε δ
    Fintype.card (BasisIdx d) ≤ 2 * d + 1 ∧
    (totalCopies d N : ℝ) ≤
      (2 * (d : ℝ) + 1) * (16 * (d : ℝ) ^ 2 * Real.log (2 / δ) / ε ^ 2 + 1) ∧
    (totalCopies d N : ℝ) ≤
      (2 * (d : ℝ) + 1) * (16 * (d : ℝ) ^ 3 * Real.log (2 / δ) / ε ^ 2 + 1) ∧
    (tomoExperimentPMF ρ hρ N).toOuterMeasure
      {ω | ε < Cslib.Quantum.traceDistance (tomoEstimate d N ω) ρ} ≤
      ENNReal.ofReal δ := by
  intro N
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 / δ) :=
    half_le_log_two'.trans (Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith))
  have hlog_pos : 0 < Real.log (2 / δ) := lt_of_lt_of_le (by norm_num) hlog_ge
  have hbasis : Fintype.card (BasisIdx d) ≤ 2 * d + 1 := card_basisIdx_le d
  have hN_ge : 16 * (d : ℝ) ^ 2 * Real.log (2 / δ) / ε ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ 16 * (d : ℝ) ^ 2 * Real.log (2 / δ) / ε ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hN_pos_real : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN_ge
  have hN_pos : 0 < N := Nat.cast_pos.mp hN_pos_real
  have hcopies3 : (totalCopies d N : ℝ) ≤
      (2 * (d : ℝ) + 1) * (16 * (d : ℝ) ^ 2 * Real.log (2 / δ) / ε ^ 2 + 1) := by
    have hcard_r : (Fintype.card (BasisIdx d) : ℝ) ≤ 2 * (d : ℝ) + 1 := by exact_mod_cast hbasis
    rw [totalCopies_eq]; push_cast
    exact mul_le_mul hcard_r hN_le (Nat.cast_nonneg N) (by positivity)
  have hcopies4 : (totalCopies d N : ℝ) ≤
      (2 * (d : ℝ) + 1) * (16 * (d : ℝ) ^ 3 * Real.log (2 / δ) / ε ^ 2 + 1) := by
    refine hcopies3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hd23 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd23 (by norm_num : (0 : ℝ) ≤ 16))
      (div_nonneg hlog_pos.le (sq_nonneg ε))
    linarith [show 16 * (d : ℝ) ^ 2 * Real.log (2 / δ) / ε ^ 2 =
        16 * (d : ℝ) ^ 2 * (Real.log (2 / δ) / ε ^ 2) by ring,
      show 16 * (d : ℝ) ^ 3 * Real.log (2 / δ) / ε ^ 2 =
        16 * (d : ℝ) ^ 3 * (Real.log (2 / δ) / ε ^ 2) by ring]
  refine ⟨hbasis, hcopies3, hcopies4, ?_⟩
  let f : (BasisIdx d × Fin N → Fin d) → ℝ := fun ω =>
    Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖(tomoEstimate d N ω - ρ) i j‖ ^ 2)
  -- Step 1: Jensen's inequality on `𝔼[f] ≤ √(𝔼[f²]) ≤ √((d + 1) / N) ≤ ε / √d`
  have hmean_le : ∑ ω, (tomoExperimentPMF ρ hρ N ω).toReal * f ω ≤ ε / Real.sqrt (d : ℝ) := by
    have hsum1 : ∑ ω, (tomoExperimentPMF ρ hρ N ω).toReal = 1 := by
      have hts := (tomoExperimentPMF ρ hρ N).tsum_coe
      rw [tsum_fintype] at hts
      have h1 := congrArg ENNReal.toReal hts
      rwa [ENNReal.toReal_sum (fun ω _ => (tomoExperimentPMF ρ hρ N).apply_ne_top ω),
        ENNReal.toReal_one] at h1
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (BasisIdx d × Fin N → Fin d))
      (fun ω => Real.sqrt (tomoExperimentPMF ρ hρ N ω).toReal)
      (fun ω => Real.sqrt (tomoExperimentPMF ρ hρ N ω).toReal * f ω)
    have hlhs :
        ∑ ω, Real.sqrt (tomoExperimentPMF ρ hρ N ω).toReal *
          (Real.sqrt (tomoExperimentPMF ρ hρ N ω).toReal * f ω) =
          ∑ ω, (tomoExperimentPMF ρ hρ N ω).toReal * f ω := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have hrhs1 : ∑ ω, Real.sqrt (tomoExperimentPMF ρ hρ N ω).toReal ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]
      exact hsum1
    have hrhs2 :
        ∑ ω, (Real.sqrt (tomoExperimentPMF ρ hρ N ω).toReal * f ω) ^ 2 =
          ∑ ω, (tomoExperimentPMF ρ hρ N ω).toReal *
            (∑ i : Fin d, ∑ j : Fin d, ‖(tomoEstimate d N ω - ρ) i j‖ ^ 2) := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [hlhs, hrhs1, one_mul, hrhs2] at hcs
    have hsq_le : (∑ ω, (tomoExperimentPMF ρ hρ N ω).toReal * f ω) ^ 2 ≤
        (ε / Real.sqrt (d : ℝ)) ^ 2 := by
      have h1 := hcs.trans (tomo_frobenius_sq_expect_le hN_pos hρ)
      have h2 : ((d : ℝ) + 1) / (N : ℝ) ≤ ε ^ 2 / (d : ℝ) := by
        rw [div_le_div_iff₀ hN_pos_real hd_pos]
        have hN_ge8 : 8 * (d : ℝ) ^ 2 / ε ^ 2 ≤ (N : ℝ) := by
          have := mul_le_mul_of_nonneg_left hlog_ge (by positivity : (0 : ℝ) ≤ 16 * (d : ℝ) ^ 2)
          have hdiv := div_le_div_of_nonneg_right this (sq_nonneg ε)
          linarith [show 16 * (d : ℝ) ^ 2 * (1 / 2) / ε ^ 2 = 8 * (d : ℝ) ^ 2 / ε ^ 2 by ring]
        have hmul := mul_le_mul_of_nonneg_right hN_ge8 (sq_nonneg ε)
        have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
        rw [div_mul_cancel₀ _ hε2] at hmul
        nlinarith
      rw [div_pow, Real.sq_sqrt hd_pos.le]
      exact h1.trans h2
    have hmean_nn : 0 ≤ ∑ ω, (tomoExperimentPMF ρ hρ N ω).toReal * f ω :=
      Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
    nlinarith [show (0 : ℝ) ≤ ε / Real.sqrt (d : ℝ) by positivity]
  -- Step 2: Inclusion `{ε < traceDistance} ⊆ {𝔼[f] + ε / √d ≤ f}`
  have hsub :
      {ω | ε < Cslib.Quantum.traceDistance (tomoEstimate d N ω) ρ} ⊆
        {ω | (∑ y, (tomoExperimentPMF ρ hρ N y).toReal * f y) + ε / Real.sqrt (d : ℝ) ≤ f ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have htd := traceDistance_le_half_sqrt_mul_frobenius hρ.posSemidef.isHermitian
      (tomoEstimate_isHermitian d N ω)
    have hf_ge : 2 * ε / Real.sqrt (d : ℝ) ≤ f ω := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hd_pos)]
      dsimp only [f]
      linarith
    linarith [show 2 * ε / Real.sqrt (d : ℝ) =
      ε / Real.sqrt (d : ℝ) + ε / Real.sqrt (d : ℝ) by ring]
  -- Step 3: McDiarmid's inequality
  have hbd := tomo_frobenius_hasBoundedDifferences hN_pos ρ
  have hmc := hbd.pi_ge_mean_add (fun idx : BasisIdx d × Fin N => tomoBasisDist ρ hρ idx.1)
    (ε := ε / Real.sqrt (d : ℝ)) (by positivity)
  change ((tomoExperimentPMF ρ hρ N).toOuterMeasure _).toReal ≤ _ at hmc
  have hcsq :
      ∑ _idx : BasisIdx d × Fin N, (Real.sqrt 2 / (N : ℝ)) ^ 2 ≤ 6 * (d : ℝ) / (N : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      div_pow, Real.sq_sqrt (by norm_num)]
    have hb : (Fintype.card (BasisIdx d) : ℝ) ≤ 2 * (d : ℝ) + 1 := by exact_mod_cast hbasis
    have hcard_le : ((Fintype.card (BasisIdx d) * N : ℕ) : ℝ) * (2 / (N : ℝ) ^ 2) =
        2 * (Fintype.card (BasisIdx d) : ℝ) / (N : ℝ) := by
      push_cast; field_simp [hN_pos_real.ne']
    rw [hcard_le]
    refine div_le_div_of_nonneg_right ?_ hN_pos_real.le
    linarith
  have hcsq_pos : 0 < ∑ _idx : BasisIdx d × Fin N, (Real.sqrt 2 / (N : ℝ)) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      div_pow, Real.sq_sqrt (by norm_num)]
    have hb_pos : 0 < Fintype.card (BasisIdx d) := by rw [card_basisIdx]; omega
    positivity
  have hexp_le :
      Real.exp (-2 * (ε / Real.sqrt (d : ℝ)) ^ 2 /
        ∑ _idx : BasisIdx d × Fin N, (Real.sqrt 2 / (N : ℝ)) ^ 2) ≤ δ := by
    have harg : Real.log (2 / δ) ≤
        2 * (ε / Real.sqrt (d : ℝ)) ^ 2 /
          ∑ _idx : BasisIdx d × Fin N, (Real.sqrt 2 / (N : ℝ)) ^ 2 := by
      rw [le_div_iff₀ hcsq_pos,
        show (ε / Real.sqrt (d : ℝ)) ^ 2 = ε ^ 2 / (d : ℝ) by rw [div_pow, Real.sq_sqrt hd_pos.le]]
      have h1 : Real.log (2 / δ) * (6 * (d : ℝ) / (N : ℝ)) ≤ 2 * (ε ^ 2 / (d : ℝ)) := by
        rw [show Real.log (2 / δ) * (6 * (d : ℝ) / (N : ℝ)) =
            6 * (d : ℝ) * Real.log (2 / δ) / (N : ℝ) by ring,
          show 2 * (ε ^ 2 / (d : ℝ)) = 2 * ε ^ 2 / (d : ℝ) by ring,
          div_le_div_iff₀ hN_pos_real hd_pos]
        have hmul := mul_le_mul_of_nonneg_right hN_ge (sq_nonneg ε)
        have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
        rw [div_mul_cancel₀ _ hε2] at hmul
        nlinarith
      exact (mul_le_mul_of_nonneg_left hcsq hlog_pos.le).trans h1
    have h2 : Real.exp (-2 * (ε / Real.sqrt (d : ℝ)) ^ 2 /
        ∑ _idx : BasisIdx d × Fin N, (Real.sqrt 2 / (N : ℝ)) ^ 2) ≤ δ / 2 := by
      calc Real.exp (-2 * (ε / Real.sqrt (d : ℝ)) ^ 2 /
              ∑ _idx : BasisIdx d × Fin N, (Real.sqrt 2 / (N : ℝ)) ^ 2)
          = (Real.exp (2 * (ε / Real.sqrt (d : ℝ)) ^ 2 /
              ∑ _idx : BasisIdx d × Fin N, (Real.sqrt 2 / (N : ℝ)) ^ 2))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
        _ ≤ (Real.exp (Real.log (2 / δ)))⁻¹ :=
            inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr harg)
        _ = δ / 2 := by rw [Real.exp_log (by positivity), inv_div]
    linarith
  have hmono := ENNReal.toReal_mono
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono (μ := (tomoExperimentPMF ρ hρ N).toOuterMeasure) hsub)
  have hreal_le :
      ((tomoExperimentPMF ρ hρ N).toOuterMeasure
        {ω | ε < Cslib.Quantum.traceDistance (tomoEstimate d N ω) ρ}).toReal ≤ δ :=
    hmono.trans (hmc.trans hexp_le)
  have hne_top := Cslib.Probability.PMF.toOuterMeasure_ne_top (tomoExperimentPMF ρ hρ N)
    {ω | ε < Cslib.Quantum.traceDistance (tomoEstimate d N ω) ρ}
  rw [← ENNReal.ofReal_toReal hne_top]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Joint non-vacuity witness for `main_result` and `main_result_log_inv` (Theorem 1.1) on the
non-diagonal complex `4 × 2` matrix `exampleComplexA` (`m = 4, n = 2, ε = 1/4, δ = 1/4`). -/
theorem nonvacuity_main_result :
    let N := copiesPerBasis 4 2 (1 / 4) (1 / 4)
    Fintype.card (BasisIdx 4) ≤ 9 ∧
    (fermionExperimentPMF exampleComplexA exampleComplexA_isColOrthonormal N).toOuterMeasure
      {ω | (1 / 4 : ℝ) <
        dist (fermionDistOfKernel (learnedKernel 4 2 N ω)
          (isFermionKernel_learnedKernel (by omega) N ω))
          (fermionDist exampleComplexA exampleComplexA_isColOrthonormal)} ≤
      ENNReal.ofReal (1 / 4) := by
  obtain ⟨h1, _, _, h4⟩ :=
    main_result_log_inv exampleComplexA_isColOrthonormal (ε := 1 / 4) (δ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by simpa using h1, h4⟩

/-- Joint non-vacuity witness for `section_4_tomography_guarantee` on a non-diagonal `3 × 3` mixed
density matrix `ρ = (1/2) |ψ⟩⟨ψ| + (1/2) (I_3 / 3)` (`d = 3, ε = 1/4, δ = 1/4`). -/
theorem nonvacuity_tomography :
    ∃ (ρ : Matrix (Fin 3) (Fin 3) ℂ) (hρ : Cslib.Quantum.IsDensityMatrix ρ),
      ρ 0 1 ≠ 0 ∧
      let N := tomoCopiesPerBasis 3 (1 / 4) (1 / 4)
      Fintype.card (BasisIdx 3) ≤ 7 ∧
      (tomoExperimentPMF ρ hρ N).toOuterMeasure
        {ω | (1 / 4 : ℝ) < Cslib.Quantum.traceDistance (tomoEstimate 3 N ω) ρ} ≤
        ENNReal.ofReal (1 / 4) := by
  let ψ : EuclideanSpace ℂ (Fin 3) :=
    WithLp.toLp 2 ![(1 / Real.sqrt 2 : ℂ), (1 / Real.sqrt 2 : ℂ), 0]
  have hψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      simp [ψ, Fin.sum_univ_three, inv_pow, hsq2]
      norm_num
    nlinarith [norm_nonneg ψ]
  let ρ : Matrix (Fin 3) (Fin 3) ℂ :=
    ((1 / 2 : ℝ) : ℂ) • Cslib.Quantum.pureState ψ +
      ((1 / 6 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  have hρ : Cslib.Quantum.IsDensityMatrix ρ := by
    refine ⟨?_, ?_⟩
    · have h1 : (((1 / 2 : ℝ) : ℂ) • Cslib.Quantum.pureState ψ).PosSemidef := by
        rw [show ((1 / 2 : ℝ) : ℂ) • Cslib.Quantum.pureState ψ =
          (1 / 2 : ℝ) • Cslib.Quantum.pureState ψ by
          ext i j; simp [Complex.real_smul]]
        exact (Cslib.Quantum.posSemidef_pureState ψ).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h2 : (((1 / 6 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).PosSemidef := by
        rw [show ((1 / 6 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
          (1 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) by
          ext i j; simp [Complex.real_smul]]
        exact (Matrix.PosSemidef.one (n := Fin 3) (R := ℂ)).smul
          (by norm_num : (0 : ℝ) ≤ 1 / 6)
      exact h1.add h2
    · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Cslib.Quantum.trace_pureState,
        hψ, Matrix.trace_one, Fintype.card_fin]
      push_cast; norm_num
  have h01 : ρ 0 1 ≠ 0 := by
    simp only [ρ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Cslib.Quantum.pureState_apply,
      ψ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1), mul_zero, add_zero]
    have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hinv_ne : (1 / (Real.sqrt 2 : ℂ)) ≠ 0 := div_ne_zero one_ne_zero hsqrt2
    exact mul_ne_zero (by norm_num) (mul_ne_zero hinv_ne (star_ne_zero.mpr hinv_ne))
  obtain ⟨h1, _, _, h4⟩ :=
    section_4_tomography_guarantee (d := 3) (by norm_num) hρ (ε := 1 / 4) (δ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨ρ, hρ, h01, by simpa using h1, h4⟩

end Papers.arxiv_2102_10458
