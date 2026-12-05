module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laigang Guo, Chun-Ming Yuan, Xiao-Shan Gao,
   "A Generalization of the Concavity of R\'{e}nyi Entropy Power", arXiv:2103.06650 (v1),
   https://arxiv.org/abs/2103.06650, DOI: https://doi.org/10.3390/e23121593. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06650.MainTheorems
public import Papers.arxiv_2103_06650.QuadraticReduction
public import Papers.arxiv_2103_06650.QuantifierElimination
public import Papers.arxiv_2103_06650.Witnesses
public import PaperLib.InformationTheory.Renyi.Barenblatt
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# Formalization Notes Counterexamples and Gaussian Slice Witnesses

Unconditional counterexamples and intended-domain slice witnesses for `arXiv:2103.06650v1`:
1. **Table 1 column-index erratum (`erratum2_table_index`)**: at `(n, p, μ) = (2, 11 / 5, 2)`
   (`main.tex` Section 3.4, line 1110), `tableEntry 1 1 2 (11 / 5) 2` is false while
   `tableEntry 1 2 2 (11 / 5) 2` holds.
2. **Unconditional Barenblatt `μ < 0` concavity failure**
   (`erratum1_barenblatt_neg_mu_not_concave`):
   at `(n, p, μ) = (1, 7 / 6, -1 / 12)`, Table 1 cell `𝕋(4, 3)`, `phiFormula`, `problemIII`, and
   `p ≥ 1 - μ / n` all hold, yet for a normalized Barenblatt self-similar probability density
   solution `barenblattSolution (7 / 6) C` on `(0, ∞) × ℝ¹`, the generalized Rényi entropy power
   has strictly positive second time derivative everywhere on `(0, ∞)` and is not concave on
   `(0, ∞)`.
3. **Unconditional Gaussian slice disproof of `\eqref{E2n}` (`erratum1_gaussian_slice_e2n_pos`)**:
   the `1`-dimensional standard Gaussian `stdGauss1D = isotropicGaussianPDF 1` is a strictly
   positive `C^4` probability density satisfying `HasFourthOrderJetDecay (3 / 2) stdGauss1D`, while
   at `(n, p, μ) = (1, 3 / 2, -1 / 10)` both `phiFormula 1 (3 / 2) (-1 / 10)` and
   `p ≥ 1 - μ / n` hold yet the fourth-order integral and the right-hand side of `\eqref{E2n}` are
   strictly positive.
4. **Intended-domain non-vacuity witnesses (`nonvacuity_pos_mu_stdGauss1D`,
   `nonvacuity_witness2D_concaveOn`)**: on `stdGauss1D` at `(1, 3 / 2, barenblattMu 1 (3 / 2))` and
   on `witnessBarenblatt2D` at `(2, 5 / 6, 1)`, all standing hypotheses hold jointly and yield
   `0 ≤ ∫ u^{3p-6} E_{2,n}` as well as monotonicity and `ConcaveOn ℝ (Ioi 0)` concavity of
   `genRenyiEntropyPower 1 (5 / 6) (witnessBarenblatt2D t)`.

## Main declarations

- `Papers.arxiv_2103_06650.erratum2_table_index`
- `Papers.arxiv_2103_06650.erratum1_barenblatt_neg_mu_not_concave`
- `Papers.arxiv_2103_06650.stdGauss1D`
- `Papers.arxiv_2103_06650.hasFourthOrderJetDecay_stdGauss1D`
- `Papers.arxiv_2103_06650.counterexample_params_satisfy_phi`
- `Papers.arxiv_2103_06650.e2n_integral_pos_stdGauss1D_neg_mu`
- `Papers.arxiv_2103_06650.erratum1_gaussian_slice_e2n_pos`
- `Papers.arxiv_2103_06650.nonvacuity_pos_mu_stdGauss1D`
- `Papers.arxiv_2103_06650.nonvacuity_witness2D_concaveOn`

## Source correspondence

- `arXiv:2103.06650v1`, Section 2.1, Section 2.4 (`\eqref{E2n}`, `Lemma \ref{lm-pr1}`,
  `Theorem \ref{th-m1}`), and Section 3 (`Theorem \ref{th-main1}`):
  `erratum1_barenblatt_neg_mu_not_concave`, `counterexample_params_satisfy_phi`,
  `e2n_integral_pos_stdGauss1D_neg_mu`, `erratum1_gaussian_slice_e2n_pos`,
  `nonvacuity_pos_mu_stdGauss1D`.
- `arXiv:2103.06650v1`, Section 3.4, line 1110: `erratum2_table_index`.

## Formalization notes

Documents the `μ < 0` sign reversal in `\eqref{E2n}`, `Lemma \ref{lm-pr1}`, `Theorem \ref{th-m1}`,
and `Theorem \ref{th-main1}`, and the Table 1 cell typo `\mathbb{T}(1,1)` vs. `\mathbb{T}(1,2)` at
`main.tex` line 1110 (see `Papers/arxiv_2103_06650/README.md`).
-/

public section

noncomputable section

open InformationTheory InnerProductSpace Laplacian MeasureTheory Polynomial Real Set
open scoped ContDiff

namespace Papers.arxiv_2103_06650

section TableIndexErratum

/-- **Erratum 2 (`arXiv:2103.06650v1`, `main.tex` line 1110)**: for `(n, p, μ) = (2, 11 / 5, 2)`,
the Table 1 cell `𝕋(1, 1)` is empty (`False`, since column indices start at `j = 2`), whereas
`𝕋(1, 2)` holds. -/
theorem erratum2_table_index :
    ¬ tableEntry 1 1 2 (11 / 5) 2 ∧ tableEntry 1 2 2 (11 / 5) 2 := by
  refine ⟨fun h ↦ ((tableEntry_def 1 1 2 (11 / 5) 2).mp h).2, ?_⟩
  rw [tableEntry_def]
  have hsqrt17 : Real.sqrt 17 < 5 := by
    rw [show (5 : ℝ) = Real.sqrt 25 by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [tableRowCond_def, n2Param_def]
    norm_num at hsqrt17 ⊢
    linarith
  · rw [tableColCond_def, theta1_def, theta4_def, theta5_def]
    norm_num

end TableIndexErratum

section BarenblattNegMuCounterexample

private lemma barenblatt_neg_mu_params :
    tableEntry 4 3 1 (7 / 6) (-1 / 12) ∧
      phiFormula 1 (7 / 6) (-1 / 12) ∧
      problemIII 1 (7 / 6) (-1 / 12) ∧
      (7 / 6 : ℝ) ≥ 1 - (-1 / 12 : ℝ) / (1 : ℕ) ∧
      (-1 / 12 : ℝ) < 0 := by
  have hrow4 : tableRowCond 4 (7 / 6) := by
    rw [tableRowCond_def]
    exact ⟨by linarith [n1Param_lt_one], by norm_num, by norm_num⟩
  have hcol43 : tableColCond 4 3 1 (7 / 6) (-1 / 12) := by
    rw [tableColCond_def, phi3Cond_def, theta7_def, theta4_def, theta2_def]
    norm_num
  have ht43 : tableEntry 4 3 1 (7 / 6) (-1 / 12) :=
    (tableEntry_def 4 3 1 (7 / 6) (-1 / 12)).mpr ⟨hrow4, hcol43⟩
  have hphi : phiFormula 1 (7 / 6) (-1 / 12) :=
    (phiFormula_def 1 (7 / 6) (-1 / 12)).mpr ⟨4, by decide, 3, by decide, ht43⟩
  exact ⟨ht43, hphi,
    problemIII_of_phiFormula le_rfl (by norm_num) (by norm_num) (-1 / 12) hphi,
    by norm_num, by norm_num⟩

private lemma genRenyiEntropyPower_barenblatt_neg_mu_eq {C s : ℝ}
    (hs : 0 < s)
    (hI : 0 < ∫ x : EuclideanSpace ℝ (Fin 1), (barenblattProfile (7 / 6) C x) ^ (7 / 6 : ℝ)) :
    genRenyiEntropyPower (-1 / 12) (7 / 6)
        (barenblattSolution (7 / 6) C s : EuclideanSpace ℝ (Fin 1) → ℝ) =
      Real.exp ((-1 / 12 : ℝ) *
        renyiDiffEntropy (7 / 6) (barenblattProfile (7 / 6) C : EuclideanSpace ℝ (Fin 1) → ℝ)) *
        s ^ (-1 / 26 : ℝ) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hmu_eq : barenblattMu 1 (7 / 6) = 13 / 6 := by
    rw [barenblattMu_def]
    norm_num
  have hmu_ne : barenblattMu (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) (7 / 6) ≠ 0 := by
    rw [hfin, hmu_eq]
    norm_num
  set H0 : ℝ :=
    renyiDiffEntropy (7 / 6) (barenblattProfile (7 / 6) C : EuclideanSpace ℝ (Fin 1) → ℝ)
  rw [genRenyiEntropyPower_of_pos zero_lt_one,
    renyiDiffEntropy_barenblattSolution hs (by norm_num) hmu_ne hI, hfin, hmu_eq]
  have hexp :
      ((-1 / 12 : ℝ) / (1 : ℕ)) * (H0 + ((1 : ℕ) : ℝ) / (13 / 6) * Real.log s) =
        (-1 / 12 : ℝ) * H0 + Real.log s * (-1 / 26 : ℝ) := by
    push_cast
    ring
  rw [hexp, Real.exp_add, ← Real.rpow_def_of_pos hs]

private lemma hasDerivAt_genRenyiEntropyPower_barenblatt_neg_mu {C s : ℝ}
    (hs : 0 < s)
    (hI : 0 < ∫ x : EuclideanSpace ℝ (Fin 1), (barenblattProfile (7 / 6) C x) ^ (7 / 6 : ℝ)) :
    HasDerivAt
      (fun r ↦ genRenyiEntropyPower (-1 / 12) (7 / 6)
        (barenblattSolution (7 / 6) C r : EuclideanSpace ℝ (Fin 1) → ℝ))
      (Real.exp ((-1 / 12 : ℝ) *
          renyiDiffEntropy (7 / 6) (barenblattProfile (7 / 6) C : EuclideanSpace ℝ (Fin 1) → ℝ)) *
        ((-1 / 26 : ℝ) * s ^ (-27 / 26 : ℝ))) s := by
  set K : ℝ := Real.exp ((-1 / 12 : ℝ) *
    renyiDiffEntropy (7 / 6) (barenblattProfile (7 / 6) C : EuclideanSpace ℝ (Fin 1) → ℝ))
  have hd0 : HasDerivAt (fun r : ℝ ↦ K * r ^ (-1 / 26 : ℝ))
      (K * ((-1 / 26 : ℝ) * s ^ (-27 / 26 : ℝ))) s := by
    simpa [show (-1 / 26 : ℝ) - 1 = -27 / 26 by norm_num] using
      (Real.hasDerivAt_rpow_const (p := -1 / 26) (Or.inl hs.ne')).const_mul K
  refine hd0.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with r hr
  exact genRenyiEntropyPower_barenblatt_neg_mu_eq hr hI

/-- **Erratum 1 — Unconditional Barenblatt counterexample (`arXiv:2103.06650v1`, `main.tex`
lines 441–444, 728, 743–751)**: at `(n, p, μ) = (1, 7 / 6, -1 / 12)`, Table 1 cell `𝕋(4, 3)`,
`phiFormula`, `problemIII`, and `p ≥ 1 - μ / n` all hold, yet for a normalized Barenblatt
self-similar probability density solution `barenblattSolution (7 / 6) C` on `(0, ∞) × ℝ¹`,
`t ↦ genRenyiEntropyPower (-1 / 12) (7 / 6) (barenblattSolution (7 / 6) C t)` has strictly
positive second derivative everywhere on `(0, ∞)` and is not concave on `(0, ∞)`. -/
theorem erratum1_barenblatt_neg_mu_not_concave :
    tableEntry 4 3 1 (7 / 6) (-1 / 12) ∧
      phiFormula 1 (7 / 6) (-1 / 12) ∧
      problemIII 1 (7 / 6) (-1 / 12) ∧
      (7 / 6 : ℝ) ≥ 1 - (-1 / 12 : ℝ) / (1 : ℕ) ∧
      (-1 / 12 : ℝ) < 0 ∧
      ∃ C > 0,
        (∀ t > 0,
          IsProbabilityDensity
            (barenblattSolution (7 / 6) C t : EuclideanSpace ℝ (Fin 1) → ℝ)) ∧
        (∀ t > 0,
          0 < deriv (fun s ↦ deriv (fun r ↦
            genRenyiEntropyPower (-1 / 12) (7 / 6)
              (barenblattSolution (7 / 6) C r : EuclideanSpace ℝ (Fin 1) → ℝ)) s) t) ∧
        ¬ ConcaveOn ℝ (Ioi (0 : ℝ))
          (fun t ↦ genRenyiEntropyPower (-1 / 12) (7 / 6)
            (barenblattSolution (7 / 6) C t : EuclideanSpace ℝ (Fin 1) → ℝ)) := by
  obtain ⟨ht43, hphi, hprob, hp_ge, hmu_neg⟩ := barenblatt_neg_mu_params
  obtain ⟨C, hC, hM_mom, _, hMp_pos⟩ :=
    exists_hasFiniteSecondMoment_barenblattProfile
      (E := EuclideanSpace ℝ (Fin 1)) (p := 7 / 6) (by norm_num)
  have hmu_ne : barenblattMu (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) (7 / 6) ≠ 0 := by
    rw [finrank_euclideanSpace_fin, barenblattMu_def]
    norm_num
  let f : ℝ → ℝ := fun t ↦ genRenyiEntropyPower (-1 / 12) (7 / 6)
    (barenblattSolution (7 / 6) C t : EuclideanSpace ℝ (Fin 1) → ℝ)
  set K : ℝ := Real.exp ((-1 / 12 : ℝ) *
    renyiDiffEntropy (7 / 6) (barenblattProfile (7 / 6) C : EuclideanSpace ℝ (Fin 1) → ℝ))
  have hdf2 (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s ↦ deriv f s)
        ((K * (-1 / 26 : ℝ)) * ((-27 / 26 : ℝ) * t ^ (-53 / 26 : ℝ))) t := by
    have hd0 : HasDerivAt (fun s : ℝ ↦ (K * (-1 / 26 : ℝ)) * s ^ (-27 / 26 : ℝ))
        ((K * (-1 / 26 : ℝ)) * ((-27 / 26 : ℝ) * t ^ (-53 / 26 : ℝ))) t := by
      simpa [show (-27 / 26 : ℝ) - 1 = -53 / 26 by norm_num] using
        (Real.hasDerivAt_rpow_const (p := -27 / 26) (Or.inl ht.ne')).const_mul
          (K * (-1 / 26 : ℝ))
    refine hd0.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [(hasDerivAt_genRenyiEntropyPower_barenblatt_neg_mu hs hMp_pos).deriv]
    ring
  have hdf2_pos (t : ℝ) (ht : 0 < t) : 0 < deriv (fun s ↦ deriv f s) t := by
    rw [(hdf2 t ht).deriv,
      show (K * (-1 / 26 : ℝ)) * ((-27 / 26 : ℝ) * t ^ (-53 / 26 : ℝ)) =
        (27 / 676 : ℝ) * K * t ^ (-53 / 26 : ℝ) by ring]
    exact mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (Real.rpow_pos_of_pos ht _)
  have hnot_conc : ¬ ConcaveOn ℝ (Ioi (0 : ℝ)) f := by
    have hcont : ContinuousOn f (Ioi (0 : ℝ)) := fun t ht ↦
      (hasDerivAt_genRenyiEntropyPower_barenblatt_neg_mu ht hMp_pos).continuousAt.continuousWithinAt
    have hsc : StrictConvexOn ℝ (Ioi (0 : ℝ)) f :=
      strictConvexOn_of_deriv2_pos' (convex_Ioi (0 : ℝ)) hcont fun t ht ↦ by
        simpa [Function.iterate_succ, Function.iterate_zero] using hdf2_pos t ht
    intro hconc
    have hlt := hsc.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num) (show (2 : ℝ) ∈ Ioi 0 by norm_num)
      (by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
      (by norm_num)
    have hle := hconc.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num) (show (2 : ℝ) ∈ Ioi 0 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    linarith
  exact ⟨ht43, hphi, hprob, hp_ge, hmu_neg, C, hC,
    fun t ht ↦ isProbabilityDensity_barenblattSolution ht hmu_ne hM_mom.isProbabilityDensity,
    hdf2_pos, hnot_conc⟩

end BarenblattNegMuCounterexample

section GaussianJetComputations

/-- The `1`-dimensional standard isotropic Gaussian probability density on
`EuclideanSpace ℝ (Fin 1)`. -/
def stdGauss1D : EuclideanSpace ℝ (Fin 1) → ℝ :=
  isotropicGaussianPDF 1

theorem stdGauss1D_def :
    stdGauss1D = (isotropicGaussianPDF 1 : EuclideanSpace ℝ (Fin 1) → ℝ) := by rfl

private lemma stdGauss1D_pos (x : EuclideanSpace ℝ (Fin 1)) : 0 < stdGauss1D x :=
  isotropicGaussianPDF_pos zero_lt_one x

private lemma stdGauss1D_contDiff {k : WithTop ℕ∞} : ContDiff ℝ k stdGauss1D :=
  contDiff_isotropicGaussianPDF 1

private lemma stdGauss1D_isDensity : IsProbabilityDensity stdGauss1D :=
  isProbabilityDensity_isotropicGaussianPDF zero_lt_one

private lemma continuous_coord0_fin1 :
    Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  ((ContinuousLinearMap.proj (0 : Fin 1)).comp
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap).continuous

private lemma stdGauss1D_apply (x : EuclideanSpace ℝ (Fin 1)) :
    stdGauss1D x = (2 * π) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x 0) ^ 2 / 2) := by
  rw [stdGauss1D_def, isotropicGaussianPDF_apply zero_lt_one]
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) = 1 := by simp
  have hnorm : ‖x‖ ^ 2 = (x 0) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hdim, hnorm]
  ring_nf

private lemma coordinateDeriv_comp_zero {ψ ψ' : ℝ → ℝ}
    (hψ : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s) (x : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.coordinateDeriv [(0 : Fin 1)] (fun y : EuclideanSpace ℝ (Fin 1) ↦ ψ (y 0)) x =
      ψ' (x 0) := by
  let L0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hL0_apply : ∀ y : EuclideanSpace ℝ (Fin 1), L0 y = y 0 := fun _ ↦ rfl
  have hL0_single : L0 (EuclideanSpace.single (0 : Fin 1) 1) = 1 := by
    simp [hL0_apply]
  have hcomp : (fun y : EuclideanSpace ℝ (Fin 1) ↦ ψ (y 0)) = ψ ∘ L0 := rfl
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hcomp]
  have hf : HasFDerivAt (ψ ∘ L0) (ψ' (L0 x) • L0) x :=
    (hψ (L0 x)).comp_hasFDerivAt x L0.hasFDerivAt
  rw [hf.fderiv, smul_apply, hL0_single, smul_eq_mul, mul_one, hL0_apply]

private lemma coordinateDeriv_cubic_mul_stdGauss1D (a b c d : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.coordinateDeriv [(0 : Fin 1)]
        (fun y ↦ (a * (y 0) ^ 3 + b * (y 0) ^ 2 + c * (y 0) + d) * stdGauss1D y) x =
      (-a * (x 0) ^ 4 - b * (x 0) ^ 3 + (3 * a - c) * (x 0) ^ 2 +
        (2 * b - d) * (x 0) + c) * stdGauss1D x := by
  have hfun :
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        (a * (y 0) ^ 3 + b * (y 0) ^ 2 + c * (y 0) + d) * stdGauss1D y) =
      fun y ↦ (a * (y 0) ^ 3 + b * (y 0) ^ 2 + c * (y 0) + d) *
        ((2 * π) ^ (-(1 / 2 : ℝ)) * Real.exp (-(y 0) ^ 2 / 2)) :=
    funext fun y ↦ by rw [stdGauss1D_apply]
  rw [hfun]
  have h := coordinateDeriv_comp_zero
    (ψ := fun s : ℝ ↦
      (a * s ^ 3 + b * s ^ 2 + c * s + d) *
        ((2 * π) ^ (-(1 / 2 : ℝ)) * Real.exp (-s ^ 2 / 2)))
    (ψ' := fun s : ℝ ↦
      (-a * s ^ 4 - b * s ^ 3 + (3 * a - c) * s ^ 2 + (2 * b - d) * s + c) *
        ((2 * π) ^ (-(1 / 2 : ℝ)) * Real.exp (-s ^ 2 / 2)))
    (fun s ↦ by
      have hexp : HasDerivAt (fun r : ℝ ↦ -r ^ 2 / 2) (-s) s :=
        (((hasDerivAt_pow 2 s).neg).div_const (2 : ℝ)).congr_deriv (by ring)
      have hpoly : HasDerivAt (fun r : ℝ ↦ a * r ^ 3 + b * r ^ 2 + c * r + d)
          (3 * a * s ^ 2 + 2 * b * s + c) s := by
        have h3 := (hasDerivAt_pow 3 s).const_mul a
        have h2 := (hasDerivAt_pow 2 s).const_mul b
        have h1 := (hasDerivAt_id s).const_mul c
        exact (((h3.add h2).add h1).add_const d).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun r ↦ by simp [Pi.add_apply]) |>.congr_deriv (by ring)
      exact (hpoly.mul (hexp.exp.const_mul ((2 * π) ^ (-(1 / 2 : ℝ))))).congr_deriv (by ring)) x
  rw [h, ← stdGauss1D_apply]

private def hermiteCoeffPoly : Fin 15 → ℝ[X]
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -X
  | ⟨2, _⟩ => -X
  | ⟨3, _⟩ => X ^ 2 - 1
  | ⟨4, _⟩ => X ^ 2 - 1
  | ⟨5, _⟩ => X ^ 2 - 1
  | ⟨6, _⟩ => -X ^ 3 + 3 * X
  | ⟨7, _⟩ => -X ^ 3 + 3 * X
  | ⟨8, _⟩ => -X ^ 3 + 3 * X
  | ⟨9, _⟩ => -X ^ 3 + 3 * X
  | ⟨10, _⟩ => X ^ 4 - 6 * X ^ 2 + 3
  | ⟨11, _⟩ => X ^ 4 - 6 * X ^ 2 + 3
  | ⟨12, _⟩ => X ^ 4 - 6 * X ^ 2 + 3
  | ⟨13, _⟩ => X ^ 4 - 6 * X ^ 2 + 3
  | ⟨14, _⟩ => X ^ 4 - 6 * X ^ 2 + 3

private lemma gauss_order1 (x : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.coordinateDeriv [(0 : Fin 1)] stdGauss1D x = -(x 0) * stdGauss1D x := by
  have h := coordinateDeriv_cubic_mul_stdGauss1D 0 0 0 1 x
  have hfun :
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        (0 * (y 0) ^ 3 + 0 * (y 0) ^ 2 + 0 * (y 0) + 1) * stdGauss1D y) = stdGauss1D :=
    funext fun y ↦ by ring
  rw [hfun] at h
  exact h.trans (by ring)

private lemma gauss_order2 (x : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.coordinateDeriv [(0 : Fin 1), 0] stdGauss1D x =
      ((x 0) ^ 2 - 1) * stdGauss1D x := by
  change TauCeti.coordinateDeriv ([(0 : Fin 1)] ++ [0]) stdGauss1D x = _
  rw [TauCeti.coordinateDeriv_append, funext gauss_order1]
  have h := coordinateDeriv_cubic_mul_stdGauss1D 0 0 (-1) 0 x
  have hfun :
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        (0 * (y 0) ^ 3 + 0 * (y 0) ^ 2 + -1 * (y 0) + 0) * stdGauss1D y) =
      fun y ↦ -(y 0) * stdGauss1D y :=
    funext fun y ↦ by ring
  rw [hfun] at h
  exact h.trans (by ring)

private lemma gauss_order3 (x : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.coordinateDeriv [(0 : Fin 1), 0, 0] stdGauss1D x =
      (-(x 0) ^ 3 + 3 * (x 0)) * stdGauss1D x := by
  change TauCeti.coordinateDeriv ([(0 : Fin 1)] ++ [0, 0]) stdGauss1D x = _
  rw [TauCeti.coordinateDeriv_append, funext gauss_order2]
  have h := coordinateDeriv_cubic_mul_stdGauss1D 0 1 0 (-1) x
  have hfun :
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        (0 * (y 0) ^ 3 + 1 * (y 0) ^ 2 + 0 * (y 0) + -1) * stdGauss1D y) =
      fun y ↦ ((y 0) ^ 2 - 1) * stdGauss1D y :=
    funext fun y ↦ by ring
  rw [hfun] at h
  exact h.trans (by ring)

private lemma gauss_order4 (x : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.coordinateDeriv [(0 : Fin 1), 0, 0, 0] stdGauss1D x =
      ((x 0) ^ 4 - 6 * (x 0) ^ 2 + 3) * stdGauss1D x := by
  change TauCeti.coordinateDeriv ([(0 : Fin 1)] ++ [0, 0, 0]) stdGauss1D x = _
  rw [TauCeti.coordinateDeriv_append, funext gauss_order3]
  have h := coordinateDeriv_cubic_mul_stdGauss1D (-1) 0 3 0 x
  have hfun :
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        (-1 * (y 0) ^ 3 + 0 * (y 0) ^ 2 + 3 * (y 0) + 0) * stdGauss1D y) =
      fun y ↦ (-(y 0) ^ 3 + 3 * (y 0)) * stdGauss1D y :=
    funext fun y ↦ by ring
  rw [hfun] at h
  exact h.trans (by ring)

private lemma jetVar_stdGauss1D (k : Fin 15) (x : EuclideanSpace ℝ (Fin 1)) :
    jetVar 0 0 stdGauss1D x k = (hermiteCoeffPoly k).eval (x 0) * stdGauss1D x := by
  fin_cases k <;>
    simp [jetVar_def, jetDeriv_def, hermiteCoeffPoly,
      gauss_order1, gauss_order2, gauss_order3, gauss_order4]

private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ[X]) (t : ℝ) :
    (∑ i ∈ s, g i).eval t = ∑ i ∈ s, (g i).eval t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]

private lemma poly_eval_prod {ι : Type*} (s : Finset ι) (g : ι → ℝ[X]) (t : ℝ) :
    (∏ i ∈ s, g i).eval t = ∏ i ∈ s, (g i).eval t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, eval_mul, ih]

private lemma evalJet_stdGauss1D_of_homogeneous {d : ℕ} (P : MvPolynomial (Fin 15) ℝ)
    (hdeg : ∀ m ∈ P.support, (∑ i : Fin 15, m i) = d) :
    ∃ poly : ℝ[X], ∀ x : EuclideanSpace ℝ (Fin 1),
      evalJet 0 0 stdGauss1D x P = poly.eval (x 0) * (stdGauss1D x) ^ d := by
  refine ⟨∑ m ∈ P.support, C (P.coeff m) * ∏ i : Fin 15, (hermiteCoeffPoly i) ^ (m i), fun x ↦ ?_⟩
  rw [evalJet_def, MvPolynomial.eval_eq', poly_eval_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [eval_mul, eval_C, poly_eval_prod]
  simp_rw [eval_pow, jetVar_stdGauss1D, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg m hm]
  ring

private lemma integrable_poly_mul_stdGauss1D_rpow {r : ℝ} (hr : 0 < r) (poly : ℝ[X]) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      poly.eval (x 0) * (stdGauss1D x) ^ r) volume := by
  set e := realToEuclideanFin1
  have hmp := e.measurePreserving
  have hemb := e.toHomeomorph.measurableEmbedding
  refine (hmp.integrable_comp_emb hemb).mp ?_
  let c0 : ℝ := ((2 * π) ^ (-(1 / 2 : ℝ))) ^ r
  have he_sq : ∀ t : ℝ, ((e t) 0) ^ 2 = t ^ 2 := fun t ↦ by
    have hnorm : ‖e t‖ ^ 2 = ((e t) 0) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
    rw [← hnorm, e.norm_map, Real.norm_eq_abs, sq_abs]
  have he_lin : ∀ t : ℝ, (e t) 0 = (e 1) 0 * t := fun t ↦ by
    conv_lhs => rw [← mul_one t, ← smul_eq_mul, e.map_smul]
    simp [mul_comm]
  have hrpow : ∀ t : ℝ, (stdGauss1D (e t)) ^ r =
      c0 * Real.exp (-(r / 2) * t ^ 2) := fun t ↦ by
    rw [stdGauss1D_apply, he_sq,
      Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le,
      ← Real.exp_mul]
    congr 2; ring
  let q : ℝ[X] := poly.comp (C ((e 1) 0) * X)
  have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      poly.eval (x 0) * (stdGauss1D x) ^ r) ∘ e =
      fun t : ℝ ↦ q.eval t * (c0 * Real.exp (-(r / 2) * t ^ 2)) :=
    funext fun t ↦ by
      simp only [Function.comp_apply, q, eval_comp, eval_mul, eval_C, eval_X, ← he_lin, hrpow]
  rw [hfun]
  refine Polynomial.induction_on' q ?_ ?_
  · intro p q hp hq
    exact (hp.add hq).congr (ae_of_all _ fun t ↦ by
      dsimp only [Pi.add_apply]
      rw [eval_add, add_mul])
  · intro m a
    have hint : Integrable (fun t : ℝ ↦ t ^ m * Real.exp (-(r / 2) * t ^ 2)) volume := by
      have h0 := integrable_rpow_mul_exp_neg_mul_sq (half_pos hr)
        (show (-1 : ℝ) < (m : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) m])
      simpa [Real.rpow_natCast] using h0
    have hrew : (fun t : ℝ ↦ (monomial m a).eval t * (c0 * Real.exp (-(r / 2) * t ^ 2))) =
        fun t : ℝ ↦ (a * c0) * (t ^ m * Real.exp (-(r / 2) * t ^ 2)) :=
      funext fun t ↦ by
        simp only [eval_monomial]
        ring
    rw [hrew]
    exact hint.const_mul (a * c0)

/-- The `1`-dimensional standard Gaussian satisfies
`HasFourthOrderJetDecay (3 / 2) stdGauss1D`. -/
theorem hasFourthOrderJetDecay_stdGauss1D : HasFourthOrderJetDecay (3 / 2) stdGauss1D := by
  rw [hasFourthOrderJetDecay_iff]
  intro a b m
  rw [Fin.eq_zero a, Fin.eq_zero b]
  have hdeg_mon (d : ℕ) (hd : (∑ i : Fin 15, m i) = d) :
      ∀ m' ∈ (MvPolynomial.monomial m (1 : ℝ)).support, (∑ i : Fin 15, m' i) = d := by
    intro m' hm'
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')]
    exact hd
  refine ⟨fun ⟨hd, _⟩ ↦ ?_, fun ⟨hd, _⟩ ↦ ?_⟩
  · obtain ⟨poly, hpoly⟩ := evalJet_stdGauss1D_of_homogeneous
      (MvPolynomial.monomial m 1) (hdeg_mon 3 hd)
    refine (integrable_poly_mul_stdGauss1D_rpow (by norm_num : (0 : ℝ) < 5 / 2) poly).congr
      (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hpoly x]
    have hexp : (stdGauss1D x) ^ (3 * (3 / 2 : ℝ) - 5) * (stdGauss1D x) ^ (3 : ℕ) =
        (stdGauss1D x) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (stdGauss1D x) 3, ← Real.rpow_add (stdGauss1D_pos x),
        show (3 * (3 / 2 : ℝ) - 5) + ((3 : ℕ) : ℝ) = 5 / 2 by norm_num]
    rw [← hexp]
    ring
  · obtain ⟨poly, hpoly⟩ := evalJet_stdGauss1D_of_homogeneous
      (MvPolynomial.monomial m 1) (hdeg_mon 4 hd)
    refine (integrable_poly_mul_stdGauss1D_rpow (by norm_num : (0 : ℝ) < 5 / 2) poly).congr
      (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hpoly x]
    have hexp : (stdGauss1D x) ^ (3 * (3 / 2 : ℝ) - 6) * (stdGauss1D x) ^ (4 : ℕ) =
        (stdGauss1D x) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (stdGauss1D x) 4, ← Real.rpow_add (stdGauss1D_pos x),
        show (3 * (3 / 2 : ℝ) - 6) + ((4 : ℕ) : ℝ) = 5 / 2 by norm_num]
    rw [← hexp]
    ring

private lemma i1Total_dim1_eq_zero (p : ℝ) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) : i1Total p f x = 0 := by
  rw [i1Total_def, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton]
  change i1Term p f x 0 0 = 0
  rw [i1Term_def]
  push_cast
  ring

end GaussianJetComputations

section GaussianCounterexampleAndWitness

/-- At `(n, p, μ) = (1, 3 / 2, -1 / 10)`, Table 1 cell `𝕋(3, 2)` holds, hence `phiFormula`,
`problemIII`, and `p ≥ 1 - μ / n` all hold even though `μ < 0`. -/
theorem counterexample_params_satisfy_phi :
    tableEntry 3 2 1 (3 / 2) (-1 / 10) ∧
      phiFormula 1 (3 / 2) (-1 / 10) ∧
      problemIII 1 (3 / 2) (-1 / 10) ∧
      (3 / 2 : ℝ) ≥ 1 - (-1 / 10 : ℝ) / (1 : ℕ) ∧
      (-1 / 10 : ℝ) < 0 := by
  have hsqrt17 : (4 : ℝ) < Real.sqrt 17 := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrow3 : tableRowCond 3 (3 / 2) := by
    rw [tableRowCond_def, n2Param_def]
    norm_num at hsqrt17 ⊢
    linarith
  have hcol32 : tableColCond 3 2 1 (3 / 2) (-1 / 10) := by
    rw [tableColCond_def, theta1_def, theta4_def, theta5_def]
    norm_num
  have ht32 : tableEntry 3 2 1 (3 / 2) (-1 / 10) :=
    (tableEntry_def 3 2 1 (3 / 2) (-1 / 10)).mpr ⟨hrow3, hcol32⟩
  have hphi : phiFormula 1 (3 / 2) (-1 / 10) :=
    (phiFormula_def 1 (3 / 2) (-1 / 10)).mpr ⟨3, by decide, 2, by decide, ht32⟩
  exact ⟨ht32, hphi,
    problemIII_of_phiFormula le_rfl (by norm_num) (by norm_num) (-1 / 10) hphi,
    by norm_num, by norm_num⟩

/-- On `stdGauss1D` at `(n, p, μ) = (1, 3 / 2, -1 / 10)`, the fourth-order integral is strictly
positive:
`0 < ∫ x, (stdGauss1D x) ^ (3 * (3 / 2) - 6) * e2nDensity (3 / 2) (-1 / 10) stdGauss1D x`. -/
theorem e2n_integral_pos_stdGauss1D_neg_mu :
    0 < ∫ x, (stdGauss1D x) ^ (3 * (3 / 2 : ℝ) - 6) *
      e2nDensity (3 / 2) (-1 / 10) stdGauss1D x := by
  have he2n_int :
      Integrable
        (fun x ↦ (stdGauss1D x) ^ (3 * (3 / 2 : ℝ) - 6) *
          e2nDensity (3 / 2) (-1 / 10) stdGauss1D x)
        volume :=
    integrable_rpow_mul_e2nDensity (-1 / 10) hasFourthOrderJetDecay_stdGauss1D
  let gC : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
    (stdGauss1D x) ^ (3 * (3 / 2 : ℝ) - 6) *
      evalJet (0 : Fin 1) 0 stdGauss1D x (quadReductionConstraintPoly 1 (3 / 2) (-1 / 10) 0)
  have hgC_int : Integrable gC volume :=
    integrable_rpow_mul_quadReductionConstraint (by norm_num) (-1 / 10) 0
      hasFourthOrderJetDecay_stdGauss1D 0 0
  have hgC_zero : ∫ x, gC x = 0 :=
    integral_rpow_mul_quadReductionConstraint_eq_zero (by norm_num) (-1 / 10) 0
      stdGauss1D_contDiff stdGauss1D_pos hasFourthOrderJetDecay_stdGauss1D 0 0
  let S : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
    (stdGauss1D x) ^ (3 * (3 / 2 : ℝ) - 6) *
      evalJet (0 : Fin 1) 0 stdGauss1D x
        (lJetPoly 1 (3 / 2) (-1 / 10) 0 + quadReductionConstraintPoly 1 (3 / 2) (-1 / 10) 0)
  have hS_eq : ∀ x, S x =
      2 * ((stdGauss1D x) ^ (3 * (3 / 2 : ℝ) - 6) *
        e2nDensity (3 / 2) (-1 / 10) stdGauss1D x) + gC x := fun x ↦ by
    have hsym := evalJet_lJetPoly_symm_sum (3 / 2) (-1 / 10) 0
      stdGauss1D_contDiff stdGauss1D_pos x
    simp only [Finset.univ_unique, Finset.sum_singleton] at hsym
    have hdef0 : (default : Fin 1) = 0 := rfl
    rw [hdef0] at hsym
    dsimp only [S, gC]
    rw [evalJet_add, mul_add, hsym, i1Total_dim1_eq_zero]
    ring
  have hS_formula : ∀ x, S x =
      (stdGauss1D x) ^ (3 * (3 / 2 : ℝ) - 6) *
        ((26 / 5 : ℝ) * (evalJet (0 : Fin 1) 0 stdGauss1D x jm2 +
          (1 / 52 : ℝ) * evalJet (0 : Fin 1) 0 stdGauss1D x jm5) ^ 2 +
          (207 / 520 : ℝ) * (evalJet (0 : Fin 1) 0 stdGauss1D x jm5) ^ 2) := fun x ↦ by
    dsimp only [S]
    rw [lJetPoly_add_constraint_eq_lHat_add_p7 (by omega) (by norm_num) (-1 / 10) 0,
      lHatJetPoly_add_p7_rHat7 (by omega) (3 / 2) (-1 / 10) 0]
    simp only [evalJet_add, evalJet_mul, evalJet_pow, evalJet_C]
    rw [quadCoeffA1_def, quadCoeffA2_def, quadCoeffA3_def]
    congr 1
    norm_num
    ring
  have hS_nonneg : ∀ x, 0 ≤ S x := fun x ↦ by
    rw [hS_formula]
    refine mul_nonneg (Real.rpow_nonneg (stdGauss1D_pos x).le _) ?_
    positivity
  have hS_pos_zero : 0 < S 0 := by
    rw [hS_formula]
    refine mul_pos (Real.rpow_pos_of_pos (stdGauss1D_pos 0) _) ?_
    have hm5 : evalJet (0 : Fin 1) 0 stdGauss1D 0 jm5 = 0 := by
      simp [evalJet_jm5, jetDeriv_def, gauss_order1]
    have hm2 : evalJet (0 : Fin 1) 0 stdGauss1D 0 jm2 = -(stdGauss1D 0) ^ 2 := by
      simp [evalJet_jm2, jetDeriv_def, gauss_order2]
      ring
    rw [hm5, hm2]
    have hsq : 0 < (-(stdGauss1D 0) ^ 2) ^ 2 :=
      sq_pos_of_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (stdGauss1D_pos 0).ne'))
    linarith
  have hS_cont : Continuous S := by
    have hcg : Continuous stdGauss1D := (stdGauss1D_contDiff (k := 1)).continuous
    have hc_jm2 : Continuous (fun x ↦ evalJet (0 : Fin 1) 0 stdGauss1D x jm2) := by
      rw [show (fun x ↦ evalJet (0 : Fin 1) 0 stdGauss1D x jm2) =
          fun x ↦ stdGauss1D x * (((x 0) ^ 2 - 1) * stdGauss1D x) from
        funext fun x ↦ by simp [evalJet_jm2, jetDeriv_def, gauss_order2]]
      exact hcg.mul (((continuous_coord0_fin1.pow 2).sub continuous_const).mul hcg)
    have hc_jm5 : Continuous (fun x ↦ evalJet (0 : Fin 1) 0 stdGauss1D x jm5) := by
      rw [show (fun x ↦ evalJet (0 : Fin 1) 0 stdGauss1D x jm5) =
          fun x ↦ (-(x 0) * stdGauss1D x) * (-(x 0) * stdGauss1D x) from
        funext fun x ↦ by simp [evalJet_jm5, jetDeriv_def, gauss_order1]]
      exact (continuous_coord0_fin1.neg.mul hcg).mul (continuous_coord0_fin1.neg.mul hcg)
    rw [funext hS_formula]
    exact (hcg.rpow_const fun x ↦ Or.inl (stdGauss1D_pos x).ne').mul
      (((continuous_const.mul ((hc_jm2.add (continuous_const.mul hc_jm5)).pow 2))).add
        (continuous_const.mul (hc_jm5.pow 2)))
  have hS_int : Integrable S volume := by
    rw [funext hS_eq]
    exact (he2n_int.const_mul 2).add hgC_int
  have hIntS_pos : 0 < ∫ x, S x := by
    refine (integral_pos_iff_support_of_nonneg hS_nonneg hS_int).2 ?_
    exact (isOpen_ne_fun hS_cont continuous_const).measure_pos volume ⟨0, hS_pos_zero.ne'⟩
  rw [funext hS_eq, integral_add (he2n_int.const_mul 2) hgC_int,
    integral_const_mul, hgC_zero, add_zero] at hIntS_pos
  linarith

/-- **Erratum 1 — Unconditional Schwartz Gaussian slice disproof of `\eqref{E2n}`
(`arXiv:2103.06650v1`, `main.tex` lines 387–412)**: on `stdGauss1D = isotropicGaussianPDF 1` at
`(n, p, μ) = (1, 3 / 2, -1 / 10)`, all standing regularity, positivity, probability-density,
fourth-order jet decay, and Table 1 parameter hypotheses hold jointly while both the fourth-order
integral and the right-hand side of `\eqref{E2n}` are strictly positive (violating the claimed
`≤ 0` bound). -/
theorem erratum1_gaussian_slice_e2n_pos :
    IsProbabilityDensity stdGauss1D ∧
      ContDiff ℝ 4 stdGauss1D ∧
      (∀ x, 0 < stdGauss1D x) ∧
      HasFourthOrderJetDecay (3 / 2) stdGauss1D ∧
      phiFormula 1 (3 / 2) (-1 / 10) ∧
      (3 / 2 : ℝ) ≥ 1 - (-1 / 10 : ℝ) / (1 : ℕ) ∧
      0 < ∫ x, (stdGauss1D x) ^ (3 * (3 / 2 : ℝ) - 6) *
        e2nDensity (3 / 2) (-1 / 10) stdGauss1D x ∧
      0 < -((3 / 2 : ℝ) ^ 2 * (-1 / 10 : ℝ) / (1 : ℝ) ^ 2) *
        Real.exp (((-1 / 10 : ℝ) / (1 : ℝ)) * renyiDiffEntropy (3 / 2) stdGauss1D) *
        (∫ x, (stdGauss1D x) ^ (3 / 2 : ℝ))⁻¹ *
        ∫ x, (stdGauss1D x) ^ (3 * (3 / 2 : ℝ) - 6) *
          e2nDensity (3 / 2) (-1 / 10) stdGauss1D x := by
  obtain ⟨_, hphi, _, hp_ge, _⟩ := counterexample_params_satisfy_phi
  have hint_rpow : Integrable (fun x ↦ (stdGauss1D x) ^ (3 / 2 : ℝ)) volume := by
    simpa using integrable_poly_mul_stdGauss1D_rpow (by norm_num : (0 : ℝ) < 3 / 2) 1
  have hup_pos : 0 < ∫ x, (stdGauss1D x) ^ (3 / 2 : ℝ) := by
    have hcont : Continuous (fun x ↦ (stdGauss1D x) ^ (3 / 2 : ℝ)) :=
      (stdGauss1D_contDiff (k := 1)).continuous.rpow_const
        fun x ↦ Or.inl (stdGauss1D_pos x).ne'
    refine (integral_pos_iff_support_of_nonneg
      (fun x ↦ Real.rpow_nonneg (stdGauss1D_pos x).le _) hint_rpow).2 ?_
    exact (isOpen_ne_fun hcont continuous_const).measure_pos volume
      ⟨0, (Real.rpow_pos_of_pos (stdGauss1D_pos 0) _).ne'⟩
  have he2n := e2n_integral_pos_stdGauss1D_neg_mu
  exact ⟨stdGauss1D_isDensity, stdGauss1D_contDiff, stdGauss1D_pos,
    hasFourthOrderJetDecay_stdGauss1D, hphi, hp_ge, he2n,
    mul_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (inv_pos.mpr hup_pos)) he2n⟩

/-- **Gaussian positive-`μ` non-vacuity witness**: on `stdGauss1D = isotropicGaussianPDF 1` in
dimension `n = 1` with `p = 3 / 2` and `μ = barenblattMu 1 (3 / 2) = 5 / 2`, all standing
hypotheses (`IsProbabilityDensity`, `ContDiff ℝ 4`, `0 < stdGauss1D x`, `HasFourthOrderJetDecay`,
`tableEntry 3 4`, `phiFormula`) hold jointly and yield
`0 ≤ ∫ x, (stdGauss1D x) ^ (3 * (3 / 2) - 6) * e2nDensity (3 / 2) (5 / 2) stdGauss1D x`. -/
theorem nonvacuity_pos_mu_stdGauss1D :
    IsProbabilityDensity stdGauss1D ∧
      ContDiff ℝ 4 stdGauss1D ∧
      (∀ x, 0 < stdGauss1D x) ∧
      HasFourthOrderJetDecay (3 / 2) stdGauss1D ∧
      tableEntry 3 4 1 (3 / 2) (barenblattMu 1 (3 / 2)) ∧
      phiFormula 1 (3 / 2) (barenblattMu 1 (3 / 2)) ∧
      0 ≤ ∫ x, (stdGauss1D x) ^ (3 * (3 / 2 : ℝ) - 6) *
        e2nDensity (3 / 2) (barenblattMu 1 (3 / 2)) stdGauss1D x := by
  have hsqrt17 : (4 : ℝ) < Real.sqrt 17 := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrow3 : tableRowCond 3 (3 / 2) := by
    rw [tableRowCond_def, n2Param_def]
    norm_num at hsqrt17 ⊢
    linarith
  have hcol34 : tableColCond 3 4 1 (3 / 2) (barenblattMu 1 (3 / 2)) := by
    rw [tableColCond_def, phi1Cond_def, phi2Cond_def, barenblattMu_def]
    exact ⟨by norm_num, rfl⟩
  have ht34 : tableEntry 3 4 1 (3 / 2) (barenblattMu 1 (3 / 2)) :=
    (tableEntry_def 3 4 1 (3 / 2) (barenblattMu 1 (3 / 2))).mpr ⟨hrow3, hcol34⟩
  have hphi : phiFormula 1 (3 / 2) (barenblattMu 1 (3 / 2)) :=
    (phiFormula_def 1 (3 / 2) (barenblattMu 1 (3 / 2))).mpr ⟨3, by decide, 4, by decide, ht34⟩
  obtain ⟨c1, hc1, hquad, _⟩ :=
    (problemIII_def 1 (3 / 2) (barenblattMu 1 (3 / 2))).mp
      (problemIII_of_phiFormula le_rfl (by norm_num) (by norm_num) _ hphi)
  exact ⟨stdGauss1D_isDensity, stdGauss1D_contDiff, stdGauss1D_pos,
    hasFourthOrderJetDecay_stdGauss1D, ht34, hphi,
    e2n_integral_nonneg_of_quadForm le_rfl (by norm_num) hc1 hquad
      stdGauss1D_contDiff stdGauss1D_pos hasFourthOrderJetDecay_stdGauss1D⟩

/-- **End-to-end multidimensional non-Savaré–Toscani PDE non-vacuity witness**: on
`witnessBarenblatt2D` in dimension `n = 2` with `p = 5 / 6` and `μ = 1` (cell `𝕋(4, 3)`, outside
the Savaré–Toscani manifold `¬ phi2Cond 2 (5 / 6) 1`), all standing hypotheses of `theorem_main1`,
`theorem_main1_concaveOn`, and `deriv_genRenyiEntropyPower_nonneg` hold jointly and yield
monotonicity and `ConcaveOn ℝ (Ioi 0)` concavity of `t ↦ genRenyiEntropyPower 1 (5 / 6) (u t)`. -/
theorem nonvacuity_witness2D_concaveOn :
    tableEntry 4 3 2 (5 / 6) 1 ∧
      phiFormula 2 (5 / 6) 1 ∧
      ¬ phi2Cond 2 (5 / 6) 1 ∧
      IsRegularNonlinearHeatSolution 2 (5 / 6) witnessBarenblatt2D ∧
      (∀ t > 0, HasFourthOrderJetDecay (5 / 6) (witnessBarenblatt2D t)) ∧
      (∀ t > 0,
        0 ≤ deriv (fun s ↦ genRenyiEntropyPower 1 (5 / 6) (witnessBarenblatt2D s)) t) ∧
      ConcaveOn ℝ (Ioi (0 : ℝ))
        (fun t ↦ genRenyiEntropyPower 1 (5 / 6) (witnessBarenblatt2D t)) :=
  ⟨witness2D_params.1, witness2D_params.2.1, witness2D_params.2.2,
    witness2D_isRegular, witness2D_hasFourthOrderJetDecay,
    fun t ht ↦ deriv_genRenyiEntropyPower_nonneg (by decide) (by norm_num) zero_le_one
      witness2D_isRegular ht,
    theorem_main1_concaveOn (by decide) (by norm_num) (by norm_num) zero_le_one
      witness2D_params.2.1 witness2D_isRegular witness2D_hasFourthOrderJetDecay⟩

end GaussianCounterexampleAndWitness

end Papers.arxiv_2103_06650
