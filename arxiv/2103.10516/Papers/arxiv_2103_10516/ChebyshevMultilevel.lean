module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, Devon Troester, "A Multilevel
   Approach to Stochastic Trace Estimation", arXiv:2103.10516, https://arxiv.org/abs/2103.10516.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10516.ChebyshevLevels
public import Papers.arxiv_2103_10516.MultilevelBounds

import Papers.arxiv_2103_10516.HutchinsonTriangle

/-!
# Chebyshev Multilevel Trace Estimation, Spectral Error Bounds, and Joint Non-Vacuity

This module unites `HutchinsonTriangle`, `ChebyshevLevels`, and `MultilevelBounds` to complete the
formalization of Sections 4 and 5.2 of Eric Hallman and Devon Troester, *A Multilevel Approach to
Stochastic Trace Estimation* (`arXiv:2103.10516v1`, `main.tex`):

1. **Chebyshev multilevel trace estimator and level-matrix equivalence (§4)**:
   defines `Papers.arxiv_2103_10516.chebyshevMultilevelEst` summing levelwise sample averages of
   `Papers.arxiv_2103_10516.chebyshevLevelQuad`, proves its exact pointwise equivalence with
   `Papers.arxiv_2103_10516.multilevelTraceEst` applied to
   `Papers.arxiv_2103_10516.chebyshevLevelMatrix`, and establishes Rademacher unbiasedness and
   exact levelwise variance for `Polynomial.aeval A (chebyshevInterpPoly n c)`.
2. **Chebyshev multilevel concentration and deterministic spectral approximation (§4 & §5.2)**:
   specializes both the sub-gamma tail inequality and the $(\varepsilon, \delta)$ sample-allocation
   guarantee directly to `chebyshevMultilevelEst`, proves the deterministic eigenvalue-sum trace
   error bound `|(aeval A p_n).trace - (cfc f A).trace| ≤ Fintype.card d * η` on `[-1, 1]` (together
   with its affine spectral-rescaling generalization on `[a, b]`), and combines stochastic and
   deterministic errors into an end-to-end tail guarantee for `(cfc f A).trace`.
3. **Joint intended-domain non-vacuity witness**:
   constructs a concrete non-diagonal symmetric `3 × 3` matrix `A` with `spectrum ℝ A ⊆ [-1, 1]`,
   the rescaled square-root function `f(x) = √(24 * x + 25)`, its exact degree-`2`
   Chebyshev-Lobatto interpolating coefficients `chebyshevInterpCoeffs 2 f`, the two-level
   admissible partition `![-1, 1, 2]`, positive matvec costs `chebyshevStandardCost`, and positive
   sample counts on the product Rademacher space simultaneously satisfying nodal interpolation,
   nonzero off-diagonal level matrices, and both polynomial and spectral `cfc` concentration bounds.

All declarations live in `namespace Papers.arxiv_2103_10516` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

All public declarations live in `namespace Papers.arxiv_2103_10516`:

* Nodal interpolation and admissible cost helpers:
  `Papers.arxiv_2103_10516.eval_chebyshevInterpPoly_clenshawCurtisNode`,
  `Papers.arxiv_2103_10516.IsAdmissibleLevelSeq.pos`,
  `Papers.arxiv_2103_10516.IsAdmissibleLevelSeq.univ_nonempty`,
  `Papers.arxiv_2103_10516.IsAdmissibleLevelSeq.chebyshevStandardCost_pos`.
* Deterministic spectral approximation bounds:
  `Papers.arxiv_2103_10516.abs_trace_aeval_chebyshevInterpPoly_sub_trace_cfc_le`,
  `Papers.arxiv_2103_10516.abs_trace_aeval_spectralRescaledMatrix_sub_trace_cfc_le`.
* Chebyshev multilevel estimator, moments, and concentration:
  `Papers.arxiv_2103_10516.chebyshevMultilevelEst`,
  `Papers.arxiv_2103_10516.chebyshevMultilevelEst_def`,
  `Papers.arxiv_2103_10516.chebyshevMultilevelEst_zero_levels`,
  `Papers.arxiv_2103_10516.chebyshevMultilevelEst_zero_coeffs`,
  `Papers.arxiv_2103_10516.chebyshevMultilevelEst_eq_multilevelTraceEst`,
  `Papers.arxiv_2103_10516.integral_chebyshevMultilevelEst_eq_trace_aeval`,
  `Papers.arxiv_2103_10516.variance_chebyshevMultilevelEst_rademacher`,
  `Papers.arxiv_2103_10516.measureReal_abs_chebyshevMultilevelEst_sub_trace_aeval_ge_le`,
  `Papers.arxiv_2103_10516.measureReal_abs_chebyshevMultilevelEst_sub_trace_aeval_ge_le_delta`,
  `Papers.arxiv_2103_10516.measureReal_abs_chebyshevMultilevelEst_sub_trace_cfc_gt_le_delta`.
* Joint intended-domain non-vacuity witness:
  `Papers.arxiv_2103_10516.exists_joint_chebyshev_multilevel_trace_witness`.

## Source correspondence

* `main.tex` (`arXiv:2103.10516v1`, all in
  `Papers.arxiv_2103_10516`):
  - `\label{eqn:multiEstimator}`, `\label{def:bmat}`, `\label{eqn:multiEstimator2}` (lines
    199–211): `chebyshevMultilevelEst`, `chebyshevMultilevelEst_eq_multilevelTraceEst`,
    `integral_chebyshevMultilevelEst_eq_trace_aeval`,
    `variance_chebyshevMultilevelEst_rademacher`.
  - `\label{thm:dethm}`, `\label{eqn:multiBound}`, `\label{eqn:demu}` specialized to Chebyshev
    level matrices (lines 220–241):
    `measureReal_abs_chebyshevMultilevelEst_sub_trace_aeval_ge_le`,
    `measureReal_abs_chebyshevMultilevelEst_sub_trace_aeval_ge_le_delta`.
  - Section 5.2 polynomial-degree vs. sampling error decomposition (lines 336–348):
    `abs_trace_aeval_chebyshevInterpPoly_sub_trace_cfc_le`,
    `abs_trace_aeval_spectralRescaledMatrix_sub_trace_cfc_le`,
    `measureReal_abs_chebyshevMultilevelEst_sub_trace_cfc_gt_le_delta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_10516

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix Polynomial

/-! ### 1. Nodal Interpolation & Admissible Partition Bridges -/

section NodalAndPartitionBridges

/-- If `c : ℕ → ℝ` agrees with `chebyshevInterpCoeffs n f` on `{0, …, n}`, then
`chebyshevInterpPoly n c` matches `f` at every Chebyshev-Lobatto node
`Polynomial.Chebyshev.clenshawCurtisNode n k`. -/
theorem eval_chebyshevInterpPoly_clenshawCurtisNode {n : ℕ} {f : ℝ → ℝ} {c : ℕ → ℝ}
    (hc : ∀ j : Fin (n + 1), c j.val = chebyshevInterpCoeffs n f j) (k : Fin (n + 1)) :
    (chebyshevInterpPoly n c).eval (Polynomial.Chebyshev.clenshawCurtisNode n k) =
      f (Polynomial.Chebyshev.clenshawCurtisNode n k) := by
  rw [chebyshevInterpPoly_def, ← Fin.sum_univ_eq_sum_range]
  simp_rw [hc]
  exact eval_sum_chebyshevInterpCoeffs_clenshawCurtisNode n f k

/-- Every admissible level sequence `IsAdmissibleLevelSeq ℓ L seq` has a positive number of levels
`0 < L`. -/
theorem IsAdmissibleLevelSeq.pos {ℓ L : ℕ} {seq : Fin (L + 1) → ℤ}
    (hseq : IsAdmissibleLevelSeq ℓ L seq) : 0 < L :=
  ((isAdmissibleLevelSeq_iff ℓ L seq).mp hseq).1

/-- For any admissible level sequence `IsAdmissibleLevelSeq ℓ L seq`, `Finset.univ : Finset (Fin L)`
is nonempty. -/
theorem IsAdmissibleLevelSeq.univ_nonempty {ℓ L : ℕ} {seq : Fin (L + 1) → ℤ}
    (hseq : IsAdmissibleLevelSeq ℓ L seq) : (Finset.univ : Finset (Fin L)).Nonempty :=
  ⟨⟨0, hseq.pos⟩, Finset.mem_univ _⟩

/-- If `seq` is an admissible level sequence whose first positive-index level satisfies
`0 < seq ⟨1, _⟩`, then `chebyshevStandardCost (seq k.castSucc) (seq k.succ)` is strictly positive at
every level `k : Fin L`. -/
theorem IsAdmissibleLevelSeq.chebyshevStandardCost_pos {ℓ L : ℕ} {seq : Fin (L + 1) → ℤ}
    (hseq : IsAdmissibleLevelSeq ℓ L seq)
    (h1 : 0 < seq ⟨1, Nat.succ_lt_succ hseq.pos⟩) (k : Fin L) :
    0 < chebyshevStandardCost (seq k.castSucc) (seq k.succ) := by
  obtain ⟨hL, _, _, hmono, _⟩ := (isAdmissibleLevelSeq_iff ℓ L seq).mp hseq
  have hk1 : (⟨1, Nat.succ_lt_succ hL⟩ : Fin (L + 1)) ≤ k.succ :=
    Fin.mk_le_of_le_val (Nat.succ_le_succ (Nat.zero_le k.val))
  have hpos : (0 : ℤ) < seq k.succ := lt_of_lt_of_le h1 (hmono.monotone hk1)
  rw [chebyshevStandardCost_of_nonneg _ hpos.le]
  exact_mod_cast hpos

end NodalAndPartitionBridges

/-! ### 2. Deterministic Spectral Polynomial Approximation Bounds -/

section SpectralApproximation

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Deterministic spectral trace approximation bound**: for a real symmetric matrix
`A : Matrix d d ℝ` with `spectrum ℝ A ⊆ Set.Icc (-1) 1`, if `chebyshevInterpPoly n c` uniformly
approximates `f : ℝ → ℝ` within `η` on `[-1, 1]`, then the trace of `aeval A (chebyshevInterpPoly n
c)` approximates `(cfc f A).trace` within `Fintype.card d * η`. -/
theorem abs_trace_aeval_chebyshevInterpPoly_sub_trace_cfc_le {A : Matrix d d ℝ}
    (hA : A.IsSymm) (hspec : spectrum ℝ A ⊆ Set.Icc (-1 : ℝ) 1) {n : ℕ} {c : ℕ → ℝ}
    {f : ℝ → ℝ} {η : ℝ}
    (hf : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(chebyshevInterpPoly n c).eval x - f x| ≤ η) :
    |(Polynomial.aeval A (chebyshevInterpPoly n c)).trace - (cfc f A).trace| ≤
      (Fintype.card d : ℝ) * η := by
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [← cfc_eval_chebyshevInterpPoly hA n c, trace_cfc_eq_sum_eigenvalues hA,
    trace_cfc_eq_sum_eigenvalues hA, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : d, |(chebyshevInterpPoly n c).eval (hH.eigenvalues i) - f (hH.eigenvalues i)|
      ≤ ∑ _i : d, η := Finset.sum_le_sum fun i _ ↦
        hf (hH.eigenvalues i) (hspec (hH.eigenvalues_mem_spectrum_real i))
    _ = (Fintype.card d : ℝ) * η := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Affinely rescaled deterministic spectral trace approximation bound**: for a real symmetric
matrix `A : Matrix d d ℝ` with `a < b` and `spectrum ℝ A ⊆ Set.Icc a b`, if `chebyshevInterpPoly n
c` uniformly approximates `f ∘ spectralAffineInv a b` within `η` on `[-1, 1]`, then the trace of
`aeval (spectralRescaledMatrix a b A) (chebyshevInterpPoly n c)` approximates `(cfc f A).trace`
within `Fintype.card d * η`. -/
theorem abs_trace_aeval_spectralRescaledMatrix_sub_trace_cfc_le {A : Matrix d d ℝ}
    (hA : A.IsSymm) {a b : ℝ} (hab : a < b) (hspec : spectrum ℝ A ⊆ Set.Icc a b)
    {n : ℕ} {c : ℕ → ℝ} {f : ℝ → ℝ} {η : ℝ}
    (hf : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |(chebyshevInterpPoly n c).eval y - f (spectralAffineInv a b y)| ≤ η) :
    |(Polynomial.aeval (spectralRescaledMatrix a b A) (chebyshevInterpPoly n c)).trace -
        (cfc f A).trace| ≤
      (Fintype.card d : ℝ) * η := by
  rw [← trace_cfc_comp_spectralAffineInv hA hab f]
  exact abs_trace_aeval_chebyshevInterpPoly_sub_trace_cfc_le
    (isSymm_spectralRescaledMatrix hA a b)
    (spectrum_spectralRescaledMatrix_subset_Icc hab hspec) hf

end SpectralApproximation

/-! ### 3. Chebyshev Multilevel Estimator, Unbiasedness, and Concentration -/

section ChebyshevMultilevelEstimator

variable {Ω d : Type*} [Fintype d] [DecidableEq d]

/-- Chebyshev multilevel stochastic trace estimator summing `L` levelwise sample averages of the
Chebyshev level quadratic forms `chebyshevLevelQuad A n c (seq k.castSucc) (seq k.succ)`. -/
noncomputable def chebyshevMultilevelEst (A : Matrix d d ℝ) (n : ℕ) (c : ℕ → ℝ) {L : ℕ}
    (seq : Fin (L + 1) → ℤ) (m : Fin L → ℕ) (z : (k : Fin L) → Fin (m k) → d → Ω → ℝ)
    (ω : Ω) : ℝ :=
  ∑ k : Fin L, ∑ i : Fin (m k),
    (m k : ℝ)⁻¹ * chebyshevLevelQuad A n c (seq k.castSucc) (seq k.succ) (z k i) ω

/-- Definitional formula for `Papers.arxiv_2103_10516.chebyshevMultilevelEst`. -/
theorem chebyshevMultilevelEst_def (A : Matrix d d ℝ) (n : ℕ) (c : ℕ → ℝ) {L : ℕ}
    (seq : Fin (L + 1) → ℤ) (m : Fin L → ℕ) (z : (k : Fin L) → Fin (m k) → d → Ω → ℝ)
    (ω : Ω) :
    chebyshevMultilevelEst A n c seq m z ω =
      ∑ k : Fin L, ∑ i : Fin (m k),
        (m k : ℝ)⁻¹ * chebyshevLevelQuad A n c (seq k.castSucc) (seq k.succ) (z k i) ω := by
  rfl

@[simp, grind =]
theorem chebyshevMultilevelEst_zero_levels (A : Matrix d d ℝ) (n : ℕ) (c : ℕ → ℝ)
    (seq : Fin 1 → ℤ) (m : Fin 0 → ℕ) (z : (k : Fin 0) → Fin (m k) → d → Ω → ℝ) (ω : Ω) :
    chebyshevMultilevelEst A n c seq m z ω = 0 := by
  simp [chebyshevMultilevelEst_def]

@[simp, grind =]
theorem chebyshevMultilevelEst_zero_coeffs (A : Matrix d d ℝ) (n : ℕ) {L : ℕ}
    (seq : Fin (L + 1) → ℤ) (m : Fin L → ℕ) (z : (k : Fin L) → Fin (m k) → d → Ω → ℝ)
    (ω : Ω) :
    chebyshevMultilevelEst A n 0 seq m z ω = 0 := by
  rw [chebyshevMultilevelEst_def]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  rw [chebyshevLevelQuad_def]
  simp

/-- **Equivalence of the level-quadratic-form and level-matrix Chebyshev multilevel estimators**:
`chebyshevMultilevelEst A n c seq m z ω` coincides identically with `multilevelTraceEst` applied to
the Chebyshev level matrices `k ↦ chebyshevLevelMatrix A n c (seq k.castSucc) (seq k.succ)`. -/
theorem chebyshevMultilevelEst_eq_multilevelTraceEst (A : Matrix d d ℝ) (n : ℕ) (c : ℕ → ℝ)
    {L : ℕ} (seq : Fin (L + 1) → ℤ) (m : Fin L → ℕ)
    (z : (k : Fin L) → Fin (m k) → d → Ω → ℝ) (ω : Ω) :
    chebyshevMultilevelEst A n c seq m z ω =
      multilevelTraceEst
        (fun k : Fin L ↦ chebyshevLevelMatrix A n c (seq k.castSucc) (seq k.succ))
        m z ω := by
  rw [chebyshevMultilevelEst_def, multilevelTraceEst_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [chebyshevLevelQuad_eq_quadForm_chebyshevLevelMatrix]

end ChebyshevMultilevelEstimator

section ChebyshevMultilevelBounds

variable {Ω d : Type*} [MeasurableSpace Ω] [Fintype d] [DecidableEq d] {P : Measure Ω}

/-- **Unbiasedness of the Chebyshev multilevel trace estimator**: for any admissible level sequence
`IsAdmissibleLevelSeq n L seq`, positive sample sizes `0 < m k`, and mutually independent Rademacher
probing entries `z`, the expectation of `chebyshevMultilevelEst` equals the trace of
`aeval A (chebyshevInterpPoly n c)`. -/
theorem integral_chebyshevMultilevelEst_eq_trace_aeval (A : Matrix d d ℝ) {n L : ℕ} (c : ℕ → ℝ)
    {seq : Fin (L + 1) → ℤ} (hseq : IsAdmissibleLevelSeq n L seq)
    {m : Fin L → ℕ} (hm : ∀ k, 0 < m k) {z : (k : Fin L) → Fin (m k) → d → Ω → ℝ}
    (hindep : iIndepFun (fun p : (Σ k : Fin L, Fin (m k)) × d ↦ z p.1.1 p.1.2 p.2) P)
    (hz : ∀ k i j, HasLaw (z k i j) TauCeti.Probability.rademacherMeasure P) :
    ∫ ω, chebyshevMultilevelEst A n c seq m z ω ∂P =
      (Polynomial.aeval A (chebyshevInterpPoly n c)).trace := by
  simp_rw [chebyshevMultilevelEst_eq_multilevelTraceEst]
  exact integral_multilevelTraceEst_eq_trace_rademacher
    (aeval_chebyshevInterpPoly_eq_sum_chebyshevLevelMatrix A c hseq) hm hindep hz

/-- Exact Rademacher variance of `chebyshevMultilevelEst` for a symmetric matrix `A`, positive
sample sizes `0 < m k`, and mutually independent Rademacher probing entries `z`. -/
theorem variance_chebyshevMultilevelEst_rademacher {A : Matrix d d ℝ} (hA : A.IsSymm)
    (n : ℕ) (c : ℕ → ℝ) {L : ℕ} (seq : Fin (L + 1) → ℤ) {m : Fin L → ℕ} (hm : ∀ k, 0 < m k)
    {z : (k : Fin L) → Fin (m k) → d → Ω → ℝ}
    (hindep : iIndepFun (fun p : (Σ k : Fin L, Fin (m k)) × d ↦ z p.1.1 p.1.2 p.2) P)
    (hz : ∀ k i j, HasLaw (z k i j) TauCeti.Probability.rademacherMeasure P) :
    variance (chebyshevMultilevelEst A n c seq m z) P =
      ∑ k : Fin L,
        (2 * ∑ i : d, ∑ j : d,
          (chebyshevLevelMatrix A n c (seq k.castSucc) (seq k.succ)).offDiagPart i j ^ 2) /
          (m k : ℝ) := by
  have heq : chebyshevMultilevelEst A n c seq m z =
      multilevelTraceEst
        (fun k : Fin L ↦ chebyshevLevelMatrix A n c (seq k.castSucc) (seq k.succ)) m z :=
    funext (chebyshevMultilevelEst_eq_multilevelTraceEst A n c seq m z)
  rw [heq]
  exact variance_multilevelTraceEst_rademacher
    (fun k ↦ isSymm_chebyshevLevelMatrix hA n c (seq k.castSucc) (seq k.succ)) hm hindep hz

/-- **Chebyshev multilevel Rademacher tail inequality**: for any admissible level sequence
`IsAdmissibleLevelSeq n L seq`, positive sample counts `0 < m k`, mutually independent Rademacher
probing entries `z`, and `0 < ε`, the tail probability that `chebyshevMultilevelEst` deviates from
`(aeval A (chebyshevInterpPoly n c)).trace` by at least `ε` satisfies the multilevel sub-gamma
bound in terms of the off-diagonal Chebyshev level matrices. -/
theorem measureReal_abs_chebyshevMultilevelEst_sub_trace_aeval_ge_le
    (A : Matrix d d ℝ) {n L : ℕ} (c : ℕ → ℝ) {seq : Fin (L + 1) → ℤ}
    (hseq : IsAdmissibleLevelSeq n L seq) {m : Fin L → ℕ} (hm : ∀ k, 0 < m k)
    {z : (k : Fin L) → Fin (m k) → d → Ω → ℝ}
    (hindep : iIndepFun (fun p : (Σ k : Fin L, Fin (m k)) × d ↦ z p.1.1 p.1.2 p.2) P)
    (hz : ∀ k i j, HasLaw (z k i j) TauCeti.Probability.rademacherMeasure P)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |chebyshevMultilevelEst A n c seq m z ω -
        (Polynomial.aeval A (chebyshevInterpPoly n c)).trace|} ≤
      2 * Real.exp ((-ε ^ 2 / 8) /
        ((∑ k : Fin L,
            (open scoped Matrix.Norms.Frobenius in
              ‖(chebyshevLevelMatrix A n c (seq k.castSucc) (seq k.succ)).offDiagPart‖) ^ 2 /
              (m k : ℝ)) +
          ε * Finset.univ.sup' hseq.univ_nonempty (fun k : Fin L ↦
            (open scoped Matrix.Norms.L2Operator in
              ‖(chebyshevLevelMatrix A n c (seq k.castSucc) (seq k.succ)).offDiagPart‖) /
              (m k : ℝ)))) := by
  simp_rw [chebyshevMultilevelEst_eq_multilevelTraceEst]
  exact @measureReal_abs_multilevelTraceEst_sub_trace_ge_le Ω d _ _ _ P L ⟨hseq.pos.ne'⟩
    (Polynomial.aeval A (chebyshevInterpPoly n c))
    (fun k : Fin L ↦ chebyshevLevelMatrix A n c (seq k.castSucc) (seq k.succ))
    (aeval_chebyshevInterpPoly_eq_sum_chebyshevLevelMatrix A c hseq) m hm z hindep hz ε hε

/-- **Chebyshev multilevel `(ε, δ)` sample-allocation error guarantee**: under an admissible level
sequence `IsAdmissibleLevelSeq n L seq`, positive sample sizes `0 < m k`, positive per-sample level
costs `0 < C k`, `0 < ε`, `0 < δ`, and `m k ≥ μ * √(V_k / C_k)` for the off-diagonal Chebyshev level
matrices, `chebyshevMultilevelEst` deviates from `(aeval A (chebyshevInterpPoly n c)).trace` by at
least `ε` with probability at most `δ`. -/
theorem measureReal_abs_chebyshevMultilevelEst_sub_trace_aeval_ge_le_delta
    (A : Matrix d d ℝ) {n L : ℕ} (c : ℕ → ℝ) {seq : Fin (L + 1) → ℤ}
    (hseq : IsAdmissibleLevelSeq n L seq) {m : Fin L → ℕ} (hm : ∀ k, 0 < m k)
    {z : (k : Fin L) → Fin (m k) → d → Ω → ℝ}
    (hindep : iIndepFun (fun p : (Σ k : Fin L, Fin (m k)) × d ↦ z p.1.1 p.1.2 p.2) P)
    (hz : ∀ k i j, HasLaw (z k i j) TauCeti.Probability.rademacherMeasure P)
    {C : Fin L → ℝ} (hC : ∀ k, 0 < C k) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm_ge : ∀ k : Fin L,
      multilevelSampleMultiplier
        (fun j ↦ (chebyshevLevelMatrix A n c (seq j.castSucc) (seq j.succ)).offDiagPart)
        C ε δ *
        √(multilevelErrorProxy
          (chebyshevLevelMatrix A n c (seq k.castSucc) (seq k.succ)).offDiagPart ε / C k) ≤
        (m k : ℝ)) :
    P.real {ω | ε ≤ |chebyshevMultilevelEst A n c seq m z ω -
        (Polynomial.aeval A (chebyshevInterpPoly n c)).trace|} ≤ δ := by
  simp_rw [chebyshevMultilevelEst_eq_multilevelTraceEst]
  exact @measureReal_abs_multilevelTraceEst_sub_trace_ge_le_delta Ω d _ _ _ P L ⟨hseq.pos.ne'⟩
    (Polynomial.aeval A (chebyshevInterpPoly n c))
    (fun k : Fin L ↦ chebyshevLevelMatrix A n c (seq k.castSucc) (seq k.succ))
    (aeval_chebyshevInterpPoly_eq_sum_chebyshevLevelMatrix A c hseq) m hm z hindep hz C hC
    ε δ hε hδ hm_ge

/-- **End-to-end Chebyshev multilevel spectral trace `(ε + d η, δ)` guarantee**: when `A` is
symmetric with `spectrum ℝ A ⊆ [-1, 1]`, `chebyshevInterpPoly n c` uniformly approximates `f` within
`η` on `[-1, 1]`, and the sample counts `m` satisfy the multilevel `(ε, δ)` allocation for an
admissible partition `seq`, the total error `|chebyshevMultilevelEst A n c seq m z ω - (cfc f
A).trace|` exceeds `ε + Fintype.card d * η` with probability at most `δ`. -/
theorem measureReal_abs_chebyshevMultilevelEst_sub_trace_cfc_gt_le_delta
    {A : Matrix d d ℝ} (hA : A.IsSymm) (hspec : spectrum ℝ A ⊆ Set.Icc (-1 : ℝ) 1)
    {n L : ℕ} {c : ℕ → ℝ} {f : ℝ → ℝ} {η : ℝ}
    (hf : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(chebyshevInterpPoly n c).eval x - f x| ≤ η)
    {seq : Fin (L + 1) → ℤ} (hseq : IsAdmissibleLevelSeq n L seq)
    {m : Fin L → ℕ} (hm : ∀ k, 0 < m k) {z : (k : Fin L) → Fin (m k) → d → Ω → ℝ}
    (hindep : iIndepFun (fun p : (Σ k : Fin L, Fin (m k)) × d ↦ z p.1.1 p.1.2 p.2) P)
    (hz : ∀ k i j, HasLaw (z k i j) TauCeti.Probability.rademacherMeasure P)
    {C : Fin L → ℝ} (hC : ∀ k, 0 < C k) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm_ge : ∀ k : Fin L,
      multilevelSampleMultiplier
        (fun j ↦ (chebyshevLevelMatrix A n c (seq j.castSucc) (seq j.succ)).offDiagPart)
        C ε δ *
        √(multilevelErrorProxy
          (chebyshevLevelMatrix A n c (seq k.castSucc) (seq k.succ)).offDiagPart ε / C k) ≤
        (m k : ℝ)) :
    P.real {ω | ε + (Fintype.card d : ℝ) * η <
        |chebyshevMultilevelEst A n c seq m z ω - (cfc f A).trace|} ≤ δ := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hdet := abs_trace_aeval_chebyshevInterpPoly_sub_trace_cfc_le hA hspec hf
  have hsub :
      {ω | ε + (Fintype.card d : ℝ) * η <
          |chebyshevMultilevelEst A n c seq m z ω - (cfc f A).trace|} ⊆
        {ω | ε ≤ |chebyshevMultilevelEst A n c seq m z ω -
            (Polynomial.aeval A (chebyshevInterpPoly n c)).trace|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    set est := chebyshevMultilevelEst A n c seq m z ω
    set trP := (Polynomial.aeval A (chebyshevInterpPoly n c)).trace
    set trF := (cfc f A).trace
    have htri : |est - trF| ≤ |est - trP| + |trP - trF| := by
      simpa [sub_add_sub_cancel] using abs_add_le (est - trP) (trP - trF)
    linarith
  exact (measureReal_mono hsub).trans
    (measureReal_abs_chebyshevMultilevelEst_sub_trace_aeval_ge_le_delta
      A c hseq hm hindep hz hC hε hδ hm_ge)

end ChebyshevMultilevelBounds

/-! ### 4. End-to-End Joint Intended-Domain Non-Vacuity Witness -/

section JointWitness

private def witnessOffDiag01 (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then r else 0

private lemma frobenius_sq_witnessOffDiag01 (r : ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖witnessOffDiag01 r‖) ^ 2 = 2 * r ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, witnessOffDiag01,
    Matrix.of_apply]
  norm_num
  ring

private lemma l2_opNorm_witnessOffDiag01 (r : ℝ) :
    (open scoped Matrix.Norms.L2Operator in ‖witnessOffDiag01 r‖) = |r| := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_def]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg r) fun v ↦ ?_
    have hsq : ‖(witnessOffDiag01 r).toEuclideanLin v‖ ^ 2 ≤ (|r| * ‖v‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, sq_abs, PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_three, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, witnessOffDiag01, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
      have hv2 : 0 ≤ v.ofLp 2 ^ 2 := sq_nonneg _
      have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
      norm_num
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg r) (norm_nonneg v))).mp hsq
  · let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
    have he₀ : ‖e₀‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]
      simp [e₀, Pi.single_apply]
    have h1 : ‖(witnessOffDiag01 r).toEuclideanLin e₀‖ = |r| := by
      refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg r)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, sq_abs]
      simp [e₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        witnessOffDiag01, Real.norm_eq_abs, sq_abs]
    have hle := (witnessOffDiag01 r).toEuclideanLin.toContinuousLinearMap.le_opNorm e₀
    change ‖(witnessOffDiag01 r).toEuclideanLin e₀‖ ≤ _ at hle
    rwa [h1, he₀, mul_one] at hle

private noncomputable def witnessScaledProj : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (1 / 500 : ℝ)
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (1 / 250 : ℝ)
    else if i = 1 ∧ j = 1 then (1 / 125 : ℝ)
    else 0

private lemma witnessScaledProj_isSymm : witnessScaledProj.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessScaledProj, Matrix.transpose_apply]

private lemma witnessScaledProj_mul_self :
    witnessScaledProj * witnessScaledProj = (1 / 100 : ℝ) • witnessScaledProj := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessScaledProj, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma witnessScaledProj_spectrum_subset_Icc :
    spectrum ℝ witnessScaledProj ⊆ Set.Icc (-1 : ℝ) 1 := by
  intro μ hμ
  let p : ℝ := μ * (μ - 1 / 100)
  by_cases hp : p = 0
  · rcases mul_eq_zero.mp hp with h0 | h1
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  · exfalso
    let Q : Matrix (Fin 3) (Fin 3) ℝ := (μ - 1 / 100) • 1 + witnessScaledProj
    have hprodL : (algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) μ - witnessScaledProj) * Q =
        p • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [Algebra.algebraMap_eq_smul_one, show Q = (μ - 1 / 100) • 1 + witnessScaledProj from rfl,
        sub_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, smul_mul_assoc, one_mul,
        mul_smul_comm, mul_one, witnessScaledProj_mul_self, smul_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, p]
      ring
    have hprodR : Q * (algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) μ - witnessScaledProj) =
        p • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [Algebra.algebraMap_eq_smul_one, show Q = (μ - 1 / 100) • 1 + witnessScaledProj from rfl,
        add_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, smul_mul_assoc, one_mul,
        mul_smul_comm, mul_one, witnessScaledProj_mul_self, smul_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, p]
      ring
    let B : Matrix (Fin 3) (Fin 3) ℝ := p⁻¹ • Q
    have hL : (algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) μ - witnessScaledProj) * B = 1 := by
      rw [show B = p⁻¹ • Q from rfl, mul_smul_comm, hprodL, smul_smul, inv_mul_cancel₀ hp,
        one_smul]
    have hR : B * (algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) μ - witnessScaledProj) = 1 := by
      rw [show B = p⁻¹ • Q from rfl, smul_mul_assoc, hprodR, smul_smul, inv_mul_cancel₀ hp,
        one_smul]
    exact spectrum.mem_iff.mp hμ ⟨⟨_, B, hL, hR⟩, rfl⟩

private lemma witness_chebyshevInterpCoeffs_sqrt :
    chebyshevInterpCoeffs 2 (fun x ↦ √(24 * x + 25)) =
      ![(9 / 2 : ℝ), 3, -1 / 2] := by
  symm
  refine eq_chebyshevInterpCoeffs_of_eval_clenshawCurtisNode fun k ↦ ?_
  have hev (x : ℝ) :
      (∑ j : Fin 3, Polynomial.C (![(9 / 2 : ℝ), 3, -1 / 2] j) * Polynomial.Chebyshev.T ℝ j).eval
        x = 5 + 3 * x - x ^ 2 := by
    rw [Fin.sum_univ_three]
    simp [Polynomial.Chebyshev.T_two]
    ring
  rw [hev]
  fin_cases k
  · change 5 + 3 * Polynomial.Chebyshev.clenshawCurtisNode 2 0 -
        Polynomial.Chebyshev.clenshawCurtisNode 2 0 ^ 2 =
      √(24 * Polynomial.Chebyshev.clenshawCurtisNode 2 0 + 25)
    rw [Polynomial.Chebyshev.clenshawCurtisNode_zero,
      show (24 : ℝ) * 1 + 25 = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · change 5 + 3 * Polynomial.Chebyshev.clenshawCurtisNode 2 1 -
        Polynomial.Chebyshev.clenshawCurtisNode 2 1 ^ 2 =
      √(24 * Polynomial.Chebyshev.clenshawCurtisNode 2 1 + 25)
    rw [Polynomial.Chebyshev.clenshawCurtisNode_eq_cos]
    simp only [Fin.val_one, Nat.cast_one, one_mul, Nat.cast_ofNat, Real.cos_pi_div_two]
    rw [show (24 : ℝ) * 0 + 25 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · change 5 + 3 * Polynomial.Chebyshev.clenshawCurtisNode 2 2 -
        Polynomial.Chebyshev.clenshawCurtisNode 2 2 ^ 2 =
      √(24 * Polynomial.Chebyshev.clenshawCurtisNode 2 2 + 25)
    rw [Polynomial.Chebyshev.clenshawCurtisNode_eq_cos]
    have hcos : Real.cos (((2 : ℕ) : ℝ) * Real.pi / (2 : ℕ)) = -1 := by
      rw [show ((2 : ℕ) : ℝ) * Real.pi / (2 : ℕ) = Real.pi by push_cast; ring, Real.cos_pi]
    simp only [Fin.val_two, hcos]
    rw [show (24 : ℝ) * (-1) + 25 = 1 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

private lemma abs_quad_sub_sqrt_le_two {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(5 + 3 * x - x ^ 2) - √(24 * x + 25)| ≤ 2 := by
  rcases hx with ⟨hx1, hx2⟩
  have hx_sq : x ^ 2 ≤ 1 := by nlinarith
  have hp_ge : 1 ≤ 5 + 3 * x - x ^ 2 := by nlinarith
  have harg : 1 ≤ 24 * x + 25 := by linarith
  have hsqrt_ge : 1 ≤ √(24 * x + 25) := Real.le_sqrt_of_sq_le (by linarith)
  have hsum_pos : 0 < (5 + 3 * x - x ^ 2) + √(24 * x + 25) := by linarith
  have hdiff_sq :
      ((5 + 3 * x - x ^ 2) - √(24 * x + 25)) * ((5 + 3 * x - x ^ 2) + √(24 * x + 25)) =
        x * (1 - x ^ 2) * (6 - x) := by
    calc ((5 + 3 * x - x ^ 2) - √(24 * x + 25)) * ((5 + 3 * x - x ^ 2) + √(24 * x + 25))
        = (5 + 3 * x - x ^ 2) ^ 2 - √(24 * x + 25) ^ 2 := by ring
      _ = (5 + 3 * x - x ^ 2) ^ 2 - (24 * x + 25) := by rw [Real.sq_sqrt (by linarith)]
      _ = x * (1 - x ^ 2) * (6 - x) := by ring
  have habs_prod :
      |(5 + 3 * x - x ^ 2) - √(24 * x + 25)| * ((5 + 3 * x - x ^ 2) + √(24 * x + 25)) ≤ 4 := by
    have h1 : |(5 + 3 * x - x ^ 2) - √(24 * x + 25)| * ((5 + 3 * x - x ^ 2) + √(24 * x + 25)) =
        |x| * (1 - x ^ 2) * (6 - x) := by
      have h0 := congr_arg abs hdiff_sq
      rw [abs_mul, abs_of_pos hsum_pos, abs_mul, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ 1 - x ^ 2),
        abs_of_nonneg (by linarith : 0 ≤ 6 - x)] at h0
      exact h0
    have h2 : 2 * (|x| * (1 - x ^ 2)) ≤ 1 := by
      nlinarith [abs_nonneg x, sq_abs x,
        mul_nonneg (abs_nonneg x) (sq_nonneg (|x| - 3 / 5)), sq_nonneg (|x| - 17 / 30)]
    have h6 : 0 ≤ 6 - x ∧ 6 - x ≤ 7 := ⟨by linarith, by linarith⟩
    nlinarith [mul_nonneg (abs_nonneg x) (show 0 ≤ 1 - x ^ 2 by linarith)]
  nlinarith [abs_nonneg ((5 + 3 * x - x ^ 2) - √(24 * x + 25))]

/-- **End-to-end joint intended-domain non-vacuity witness**: on `Fin 3`, there exist a concrete
symmetric non-diagonal matrix `A` with `spectrum ℝ A ⊆ [-1, 1]`, the rescaled square-root function
`f(x) = √(24 * x + 25)`, its exact degree-`2` Chebyshev-Lobatto interpolating coefficient sequence
`c`, the two-level admissible partition `seq = ![-1, 1, 2]`, positive standard matvec costs `C`,
tolerance `ε = 1`, failure threshold `δ = 1 / 4`, uniform polynomial error bound `η = 2`, and
positive sample counts `m : Fin 2 → ℕ` on the product Rademacher probability space `P` such that:
1. `A` is symmetric, non-diagonal (`A.offDiagPart ≠ 0`), and satisfies `spectrum ℝ A ⊆ [-1, 1]`,
2. `chebyshevInterpPoly 2 c` interpolates `f` at all three Chebyshev-Lobatto nodes
   `clenshawCurtisNode 2 k` and uniformly approximates `f` within `η` on `[-1, 1]`,
3. both Chebyshev level matrices have nonzero off-diagonal parts (so the exponential-bound
   denominator is strictly positive), and
4. `chebyshevMultilevelEst` is unbiased for `(aeval A (chebyshevInterpPoly 2 c)).trace` and
   satisfies both the polynomial `(ε, δ)` tail bound and the end-to-end `(ε + 3 * η, δ)` spectral
   `cfc f A` tail bound. -/
theorem exists_joint_chebyshev_multilevel_trace_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (f : ℝ → ℝ) (c : ℕ → ℝ) (seq : Fin 3 → ℤ)
      (C : Fin 2 → ℝ) (m : Fin 2 → ℕ) (ε δ η : ℝ),
      let P : Measure ((Σ k : Fin 2, Fin (m k)) × Fin 3 → ℝ) :=
        Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
      let z : (k : Fin 2) → Fin (m k) → Fin 3 → ((Σ k : Fin 2, Fin (m k)) × Fin 3 → ℝ) → ℝ :=
        fun k i j ω ↦ ω (⟨k, i⟩, j)
      IsProbabilityMeasure P ∧
        A.IsSymm ∧ A.offDiagPart ≠ 0 ∧ spectrum ℝ A ⊆ Set.Icc (-1 : ℝ) 1 ∧
        (∀ j : Fin 3, c j.val = chebyshevInterpCoeffs 2 f j) ∧
        (∀ k : Fin 3,
          (chebyshevInterpPoly 2 c).eval
              (Polynomial.Chebyshev.clenshawCurtisNode 2 k) =
            f (Polynomial.Chebyshev.clenshawCurtisNode 2 k)) ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1,
          |(chebyshevInterpPoly 2 c).eval x - f x| ≤ η) ∧
        seq = ![-1, 1, 2] ∧ IsAdmissibleLevelSeq 2 2 seq ∧
        C = (fun k : Fin 2 ↦ chebyshevStandardCost (seq k.castSucc) (seq k.succ)) ∧
        (∀ k, 0 < C k) ∧ (∀ k, 0 < m k) ∧
        ε = 1 ∧ δ = 1 / 4 ∧ η = 2 ∧
        iIndepFun (fun p : (Σ k : Fin 2, Fin (m k)) × Fin 3 ↦ z p.1.1 p.1.2 p.2) P ∧
        (∀ k i j, HasLaw (z k i j) TauCeti.Probability.rademacherMeasure P) ∧
        (chebyshevLevelMatrix A 2 c (-1) 1).offDiagPart ≠ 0 ∧
        (chebyshevLevelMatrix A 2 c 1 2).offDiagPart ≠ 0 ∧
        0 < ((∑ k : Fin 2,
              (open scoped Matrix.Norms.Frobenius in
                ‖(chebyshevLevelMatrix A 2 c (seq k.castSucc) (seq k.succ)).offDiagPart‖) ^
                2 / (m k : ℝ)) +
            ε * Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 2 ↦
              (open scoped Matrix.Norms.L2Operator in
                ‖(chebyshevLevelMatrix A 2 c (seq k.castSucc) (seq k.succ)).offDiagPart‖) /
                (m k : ℝ))) ∧
        ∫ ω, chebyshevMultilevelEst A 2 c seq m z ω ∂P =
          (Polynomial.aeval A (chebyshevInterpPoly 2 c)).trace ∧
        P.real {ω | ε ≤ |chebyshevMultilevelEst A 2 c seq m z ω -
            (Polynomial.aeval A (chebyshevInterpPoly 2 c)).trace|} ≤ δ ∧
        P.real {ω | ε + 3 * η <
            |chebyshevMultilevelEst A 2 c seq m z ω - (cfc f A).trace|} ≤ δ := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := witnessScaledProj
  let f : ℝ → ℝ := fun x ↦ √(24 * x + 25)
  let c : ℕ → ℝ := fun j ↦
    if h : j < 3 then chebyshevInterpCoeffs 2 f ⟨j, h⟩ else 0
  let seq : Fin 3 → ℤ := ![-1, 1, 2]
  let C : Fin 2 → ℝ := fun k ↦ chebyshevStandardCost (seq k.castSucc) (seq k.succ)
  let m : Fin 2 → ℕ := ![2, 1]
  refine ⟨A, f, c, seq, C, m, 1, 1 / 4, 2, ?_⟩
  let P : Measure ((Σ k : Fin 2, Fin (m k)) × Fin 3 → ℝ) :=
    Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
  let z : (k : Fin 2) → Fin (m k) → Fin 3 → ((Σ k : Fin 2, Fin (m k)) × Fin 3 → ℝ) → ℝ :=
    fun k i j ω ↦ ω (⟨k, i⟩, j)
  have hc_fin (j : Fin 3) : c j.val = chebyshevInterpCoeffs 2 f j := by
    simp [c, j.isLt]
  have hc0 : c 0 = 9 / 2 :=
    (hc_fin 0).trans (by rw [show f = fun x ↦ √(24 * x + 25) from rfl,
      witness_chebyshevInterpCoeffs_sqrt]; rfl)
  have hc1 : c 1 = 3 :=
    (hc_fin 1).trans (by rw [show f = fun x ↦ √(24 * x + 25) from rfl,
      witness_chebyshevInterpCoeffs_sqrt]; rfl)
  have hc2 : c 2 = -1 / 2 :=
    (hc_fin 2).trans (by rw [show f = fun x ↦ √(24 * x + 25) from rfl,
      witness_chebyshevInterpCoeffs_sqrt]; rfl)
  have hinterp (k : Fin 3) :
      (chebyshevInterpPoly 2 c).eval
          (Polynomial.Chebyshev.clenshawCurtisNode 2 k) =
        f (Polynomial.Chebyshev.clenshawCurtisNode 2 k) :=
    eval_chebyshevInterpPoly_clenshawCurtisNode hc_fin k
  have heval_poly (x : ℝ) :
      (chebyshevInterpPoly 2 c).eval x = 5 + 3 * x - x ^ 2 := by
    rw [chebyshevInterpPoly_def, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1, hc2]
    simp [Polynomial.Chebyshev.T_two]
    ring
  have hf_err : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(chebyshevInterpPoly 2 c).eval x - f x| ≤ 2 := fun x hx ↦ by
    rw [heval_poly x]
    exact abs_quad_sub_sqrt_le_two hx
  have hA_off : A.offDiagPart ≠ 0 := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    rw [Matrix.offDiagPart_apply_of_ne _ (by decide), Matrix.zero_apply] at h01
    norm_num [A, witnessScaledProj] at h01
  have hseq : IsAdmissibleLevelSeq 2 2 seq := by
    rw [isAdmissibleLevelSeq_iff]
    refine ⟨by omega, rfl, by decide, fun i j hij ↦ ?_, rfl⟩
    fin_cases i <;> fin_cases j <;> simp_all [seq]
  have hC0 : C 0 = 1 := by
    change chebyshevStandardCost (-1) 1 = 1
    rw [chebyshevStandardCost_of_nonneg (-1) (by omega : (0 : ℤ) ≤ 1)]
    norm_num
  have hC1 : C 1 = 2 := by
    change chebyshevStandardCost 1 2 = 2
    rw [chebyshevStandardCost_of_nonneg 1 (by omega : (0 : ℤ) ≤ 2)]
    norm_num
  have hC_pos (k : Fin 2) : 0 < C k := by
    fin_cases k
    · change 0 < C 0; rw [hC0]; exact zero_lt_one
    · change 0 < C 1; rw [hC1]; exact zero_lt_two
  have hm_pos (k : Fin 2) : 0 < m k := by fin_cases k <;> simp [m]
  have hindep : iIndepFun (fun p : (Σ k : Fin 2, Fin (m k)) × Fin 3 ↦ z p.1.1 p.1.2 p.2) P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hz (k : Fin 2) (i : Fin (m k)) (j : Fin 3) :
      HasLaw (z k i j) TauCeti.Probability.rademacherMeasure P := by
    let idx : (Σ k' : Fin 2, Fin (m k')) × Fin 3 := (⟨k, i⟩, j)
    exact ⟨(measurable_pi_apply idx).aemeasurable, (measurePreserving_eval _ idx).map_eq⟩
  have hB0 : (chebyshevLevelMatrix A 2 c (-1) 1).offDiagPart =
      witnessOffDiag01 (3 / 250) := by
    have hf01 : (Finset.range 3).filter (fun j : ℕ ↦ (-1 : ℤ) < (j : ℤ) ∧ (j : ℤ) ≤ 1) =
        {0, 1} := by decide
    rw [chebyshevLevelMatrix_def, hf01, Finset.sum_pair (by decide), hc0, hc1,
      Nat.cast_zero, Nat.cast_one, aeval_chebyshev_T_zero, aeval_chebyshev_T_one]
    ext i j
    by_cases hij : i = j
    · subst hij; fin_cases i <;> simp [witnessOffDiag01]
    · rw [Matrix.offDiagPart_apply_of_ne _ hij]
      fin_cases i <;> fin_cases j <;>
        simp_all [A, witnessScaledProj, witnessOffDiag01] <;> norm_num
  have hB1 : (chebyshevLevelMatrix A 2 c 1 2).offDiagPart =
      witnessOffDiag01 (-1 / 25000) := by
    have hf12 : (Finset.range 3).filter (fun j : ℕ ↦ (1 : ℤ) < (j : ℤ) ∧ (j : ℤ) ≤ 2) =
        {2} := by decide
    have hT2 : Polynomial.aeval A (Polynomial.Chebyshev.T ℝ 2) =
        (2 : ℝ) • (A * A) - 1 := by
      simpa [aeval_chebyshev_T_zero, aeval_chebyshev_T_one] using
        aeval_chebyshev_T_add_two A 0
    rw [chebyshevLevelMatrix_def, hf12, Finset.sum_singleton, hc2]
    change ((-1 / 2 : ℝ) • Polynomial.aeval A (Polynomial.Chebyshev.T ℝ 2)).offDiagPart = _
    rw [hT2, show A * A = (1 / 100 : ℝ) • A from witnessScaledProj_mul_self]
    ext i j
    by_cases hij : i = j
    · subst hij; fin_cases i <;> simp [witnessOffDiag01]
    · rw [Matrix.offDiagPart_apply_of_ne _ hij]
      fin_cases i <;> fin_cases j <;>
        simp_all [A, witnessScaledProj, witnessOffDiag01] <;> norm_num
  have hB0_ne : (chebyshevLevelMatrix A 2 c (-1) 1).offDiagPart ≠ 0 := by
    rw [hB0]; intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [witnessOffDiag01] at h01
  have hB1_ne : (chebyshevLevelMatrix A 2 c 1 2).offDiagPart ≠ 0 := by
    rw [hB1]; intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [witnessOffDiag01] at h01
  let B : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun k ↦ (chebyshevLevelMatrix A 2 c (seq k.castSucc) (seq k.succ)).offDiagPart
  have hBk0 : B 0 = witnessOffDiag01 (3 / 250) := hB0
  have hBk1 : B 1 = witnessOffDiag01 (-1 / 25000) := hB1
  have hV0 : multilevelErrorProxy (B 0) 1 = 192 / 15625 := by
    rw [multilevelErrorProxy_def, hBk0, frobenius_sq_witnessOffDiag01, l2_opNorm_witnessOffDiag01]
    norm_num
  have hV1 : multilevelErrorProxy (B 1) 1 = 12501 / 312500000 := by
    rw [multilevelErrorProxy_def, hBk1, frobenius_sq_witnessOffDiag01, l2_opNorm_witnessOffDiag01]
    norm_num
  have hsqrt0 : √(multilevelErrorProxy (B 0) 1 * C 0) ≤ 14 / 125 := by
    rw [hV0, hC0, Real.sqrt_le_iff]
    norm_num
  have hsqrt1 : √(multilevelErrorProxy (B 1) 1 * C 1) ≤ 1 / 100 := by
    rw [hV1, hC1, Real.sqrt_le_iff]
    norm_num
  have hlog8_le : Real.log (2 / (1 / 4 : ℝ)) ≤ 3 := by
    rw [show (2 / (1 / 4 : ℝ)) = 8 by norm_num]
    have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h8_le_exp3 : (8 : ℝ) ≤ Real.exp 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ zero_le_two h2_le_exp1 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    exact (Real.log_le_log (by norm_num) h8_le_exp3).trans_eq (Real.log_exp 3)
  have hlog8_nn : 0 ≤ Real.log (2 / (1 / 4 : ℝ)) := by
    rw [show (2 / (1 / 4 : ℝ)) = 8 by norm_num]
    exact Real.log_nonneg (by norm_num)
  have hμ_le : multilevelSampleMultiplier B C 1 (1 / 4) ≤ 366 / 125 := by
    rw [multilevelSampleMultiplier_def, Fin.sum_univ_two]
    set s₀ := √(multilevelErrorProxy (B 0) 1 * C 0)
    set s₁ := √(multilevelErrorProxy (B 1) 1 * C 1)
    have hs0_nn : 0 ≤ s₀ := Real.sqrt_nonneg _
    have hs1_nn : 0 ≤ s₁ := Real.sqrt_nonneg _
    have hsum_le : s₀ + s₁ ≤ 61 / 500 := by linarith [hsqrt0, hsqrt1]
    have h1 : (1 : ℝ)⁻¹ ^ 2 = 1 := by norm_num
    rw [h1]
    nlinarith
  have hμ_nn : 0 ≤ multilevelSampleMultiplier B C 1 (1 / 4) :=
    multilevelSampleMultiplier_nonneg B C 1 (by norm_num) (by norm_num)
  have hm_ge (k : Fin 2) :
      multilevelSampleMultiplier B C 1 (1 / 4) *
        √(multilevelErrorProxy (B k) 1 / C k) ≤ (m k : ℝ) := by
    fin_cases k
    · change multilevelSampleMultiplier B C 1 (1 / 4) *
          √(multilevelErrorProxy (B 0) 1 / C 0) ≤ (m 0 : ℝ)
      have hdiv0 : √(multilevelErrorProxy (B 0) 1 / C 0) ≤ 14 / 125 := by
        rw [hV0, hC0, Real.sqrt_le_iff]; norm_num
      set r₀ := √(multilevelErrorProxy (B 0) 1 / C 0)
      have hr0_nn : 0 ≤ r₀ := Real.sqrt_nonneg _
      have hm0 : (m 0 : ℝ) = 2 := by simp [m]
      rw [hm0]
      nlinarith
    · change multilevelSampleMultiplier B C 1 (1 / 4) *
          √(multilevelErrorProxy (B 1) 1 / C 1) ≤ (m 1 : ℝ)
      have hdiv1 : √(multilevelErrorProxy (B 1) 1 / C 1) ≤ 1 / 100 := by
        rw [hV1, hC1, Real.sqrt_le_iff]; norm_num
      set r₁ := √(multilevelErrorProxy (B 1) 1 / C 1)
      have hr1_nn : 0 ≤ r₁ := Real.sqrt_nonneg _
      have hm1 : (m 1 : ℝ) = 1 := by simp [m]
      rw [hm1]
      nlinarith
  have hden_pos :
      0 < ((∑ k : Fin 2,
            (open scoped Matrix.Norms.Frobenius in ‖B k‖) ^ 2 / (m k : ℝ)) +
          1 * Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 2 ↦
            (open scoped Matrix.Norms.L2Operator in ‖B k‖) / (m k : ℝ))) := by
    have hf0 : (open scoped Matrix.Norms.Frobenius in ‖B 0‖) ^ 2 = 9 / 31250 := by
      rw [hBk0, frobenius_sq_witnessOffDiag01]; norm_num
    have hf1 : (open scoped Matrix.Norms.Frobenius in ‖B 1‖) ^ 2 = 1 / 312500000 := by
      rw [hBk1, frobenius_sq_witnessOffDiag01]; norm_num
    set supVal := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 2 ↦
      (open scoped Matrix.Norms.L2Operator in ‖B k‖) / (m k : ℝ))
    have hsup_nn : 0 ≤ supVal :=
      (div_nonneg (open scoped Matrix.Norms.L2Operator in norm_nonneg (B 0))
        (Nat.cast_nonneg (m 0))).trans
        (Finset.le_sup' (fun k : Fin 2 ↦
          (open scoped Matrix.Norms.L2Operator in ‖B k‖) / (m k : ℝ)) (Finset.mem_univ 0))
    rw [Fin.sum_univ_two, hf0, hf1]
    have hm0 : (m 0 : ℝ) = 2 := by simp [m]
    have hm1 : (m 1 : ℝ) = 1 := by simp [m]
    rw [hm0, hm1]
    linarith
  have htail_poly := measureReal_abs_chebyshevMultilevelEst_sub_trace_aeval_ge_le_delta
    A c hseq hm_pos hindep hz hC_pos zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hm_ge
  have htail_cfc := measureReal_abs_chebyshevMultilevelEst_sub_trace_cfc_gt_le_delta
    witnessScaledProj_isSymm witnessScaledProj_spectrum_subset_Icc hf_err hseq hm_pos hindep hz
    hC_pos zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hm_ge
  rw [Fintype.card_fin, Nat.cast_ofNat] at htail_cfc
  exact ⟨inferInstance, witnessScaledProj_isSymm, hA_off, witnessScaledProj_spectrum_subset_Icc,
    hc_fin, hinterp, hf_err, rfl, hseq, rfl, hC_pos, hm_pos, rfl, rfl, rfl, hindep, hz,
    hB0_ne, hB1_ne, hden_pos,
    integral_chebyshevMultilevelEst_eq_trace_aeval A c hseq hm_pos hindep hz,
    htail_poly, htail_cfc⟩

end JointWitness

end Papers.arxiv_2103_10516

end
