module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Squarcini, "Multipoint correlation
   functions at phase separation. Exact results from field theory", arXiv:2104.05073 (v1),
   https://arxiv.org/abs/2104.05073, DOI: https://doi.org/10.1007/JHEP11(2021)096. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2104_05073.SpinCorrelators
public import Papers.arxiv_2104_05073.TripletSpecialFunctions

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetric Triplet Spin Correlations, Asymptotics, and Transverse Derivative

This module formalizes the cluster evaluations and exact closed-form three-point spin correlation
function `g_3(x, y) = ⟨σ(0, y) σ(x, 0) σ(0, -y)⟩_{ab}` on a phase-separated strip, together with
its `x → ±∞` clustering limits to the repaired interface pair correlator, the special-height
reduction at `τ = 1 / 3` (`y = R / 6`), the collinear three-point leading formula along `x = 0`,
small-`y` power-law asymptotics, and the transverse `x`-derivative from Alessio Squarcini,
*"Multipoint correlation functions at phase separation. Exact results from field theory"*,
`arXiv:2104.05073v1`, under standard Lean axioms.

## Main declarations

* **Symmetric triplet coordinates and cluster evaluations**:
  `symmetricTriplet_tau`, `symmetricTriplet_corrMatrix`,
  `stripClusterFun_symmetricTriplet_singleton_zero`,
  `stripClusterFun_symmetricTriplet_singleton_one`,
  `stripClusterFun_symmetricTriplet_singleton_two`,
  `stripClusterFun_symmetricTriplet_pair_zero_one`,
  `stripClusterFun_symmetricTriplet_pair_one_two`,
  `stripClusterFun_symmetricTriplet_pair_zero_two`, `stripClusterFun_symmetricTriplet`,
  `tripletCorrelator`, `tripletCorrelator_eq`.
* **Clustering, special height `τ = 1 / 3`, collinear limits, asymptotics, and derivative**:
  `interfacePairConfig`, `interfacePairCorrelator`, `interfacePairCorrelator_eq`,
  `interfacePairCorrelator_ne_unscaled_arcsin`, `tendsto_tripletCorrelator_atBot`,
  `tendsto_tripletCorrelator_atTop`, `tripletFunY_one_third`, `owensT_sqrt_two_one`,
  `tripletFunK_one_third`, `tripletCorrelator_zero`, `spinCorrelator_collinear_three`,
  `abs_tripletCorrelator_zero_sub_asymptotic_le`, `tripletCorrelatorAtY`,
  `isBigO_tripletCorrelator_zero_sub_asymptotic`, `hasDerivAt_tripletCorrelator`,
  `deriv_tripletCorrelator`.

## Source correspondence

* `multipoint.tex` (`arXiv:2104.05073v1`):
  * Sec. 3.4 (`(29012021_1758)`, `(29012021_1804)`, line 1948, `(09042021_0931)`,
    `(29012021_1836)`, `(08042021_1153)`).
  * Appendix B.1 (1-, 2-, and 3-body cluster evaluations) and B.2 (leading collinear formula).

## Formalization Notes

* In Sec. 3.4 (`multipoint.tex`, line 1948), the displayed formula for the interface pair
  correlator `⟨σ(0, y) σ(0, -y)⟩_{ab}` omits the factor `2 / π` before `arcsin (ρ₁₂ ^ 2)`
  coming from `𝒢_2(x₁, x₃) = (2 / π) arcsin (ρ₁₂ ^ 2)` in Appendix B.1 (line 2553);
  `interfacePairCorrelator_eq` retains `2 / π`, with disproof
  `interfacePairCorrelator_ne_unscaled_arcsin`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2104_05073

/-! ### 1. Cluster Evaluations and Closed-Form Symmetric Triplet Correlator -/

section TripletClusterAndMainTheorem

private lemma rescaledY_pos_of_pos {R y : ℝ} (hR : 0 < R) (hy0 : 0 < y) : 0 < rescaledY R y := by
  rw [rescaledY_def]; positivity

private lemma rescaledY_lt_one_of_lt {R y : ℝ} (hR : 0 < R) (hyR : y < R / 2) :
    rescaledY R y < 1 := by rw [rescaledY_def, div_lt_one hR]; linarith

/-- Rescaled vertical coordinates `![rescaledY R y, 0, -rescaledY R y]` of
`symmetricTripletConfig`. -/
theorem symmetricTriplet_tau {R m x y : ℝ} (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) :
    (symmetricTripletConfig R m x y hR hm hy0 hyR).tau =
      ![rescaledY R y, 0, -rescaledY R y] := by
  ext j; fin_cases j <;> simp [StripConfig.tau_def, symmetricTripletConfig_def, rescaledY_def]; ring

private lemma symmetricTriplet_chi {R m x y : ℝ} (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) :
    (symmetricTripletConfig R m x y hR hm hy0 hyR).chi = ![0, rescaledX R m x, 0] := by
  ext j; fin_cases j <;> simp [StripConfig.chi_def, chiVar_def, rescaledX_def,
    symmetricTripletConfig_def, rescaledY_def, kappaFactor_def]

/-- Brownian-bridge correlation matrix of `symmetricTripletConfig`. -/
theorem symmetricTriplet_corrMatrix {R m x y : ℝ} (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) :
    (symmetricTripletConfig R m x y hR hm hy0 hyR).corrMatrix =
      corrMat3 (tripletCorrRho (rescaledY R y))
        (tripletCorrRho (rescaledY R y) ^ 2) (tripletCorrRho (rescaledY R y)) := by
  have h0 : 0 ≤ rescaledY R y := (rescaledY_pos_of_pos hR hy0).le
  have h1 : rescaledY R y < 1 := rescaledY_lt_one_of_lt hR hyR
  have habs : |rescaledY R y| < 1 := abs_lt.mpr ⟨by linarith, h1⟩
  ext i j
  rw [StripConfig.corrMatrix_def, symmetricTriplet_tau, bridgeCorrMatrix_def, corrMat3_def]
  fin_cases i <;> fin_cases j <;>
    simp [bridgeCorrCoeff_self habs, bridgeCorrCoeff_self (by norm_num : |(0 : ℝ)| < 1),
      bridgeCorrCoeff_self (by rwa [abs_neg] : |-rescaledY R y| < 1),
      bridgeCorrCoeff_zero_right h0 h1, bridgeCorrCoeff_zero_left h0 h1,
      bridgeCorrCoeff_symm_neg h0 h1, bridgeCorrCoeff_symm 0 (rescaledY R y),
      bridgeCorrCoeff_symm (-rescaledY R y) (rescaledY R y),
      bridgeCorrCoeff_symm (-rescaledY R y) 0]

private lemma gaussianCDFSubset_singleton_of_diag_one {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (z : Fin n → ℝ) (j : Fin n) (hj : S j j = 1) :
    gaussianCDFSubset S z {j} = (1 + TauCeti.Real.erf (z j / √2)) / 2 := by
  let e1 : Fin ({j} : Finset (Fin n)).card ≃ Fin 1 :=
    (Fin.castOrderIso (Finset.card_singleton j)).toEquiv
  have he : ∀ k : Fin ({j} : Finset (Fin n)).card, subsetEmbed {j} k = j := fun k =>
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({j} : Finset (Fin n)) rfl k)
  rw [gaussianCDFSubset_def, ← gaussianCDF_equiv e1.symm,
    gaussianCDF_finOne _ (by simp [he, hj])]; simp [he]

private lemma stripClusterFun_two_eq (d : StripConfig 2) :
    stripClusterFun d =
      4 * gaussianCDF (Matrix.equicorr (Fin 2) (d.corrMatrix 0 1)) (fun j => √2 * d.chi j) -
        TauCeti.Real.erf (d.chi 0) - TauCeti.Real.erf (d.chi 1) - 1 := by
  have hmat : d.corrMatrix = Matrix.equicorr (Fin 2) (d.corrMatrix 0 1) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [StripConfig.corrMatrix_def, bridgeCorrMatrix_def,
        bridgeCorrCoeff_self (d.abs_tau_lt_one _), bridgeCorrCoeff_symm, Matrix.equicorr_apply]
  conv_lhs => rw [stripClusterFun_def, hmat]
  rw [clusterPoly_two,
    gaussianCDFSubset_singleton_of_diag_one _ 0 (by simp [Matrix.equicorr_apply]),
    gaussianCDFSubset_singleton_of_diag_one _ 1 (by simp [Matrix.equicorr_apply])]
  simp only [mul_div_cancel_left₀ _ (by positivity : √2 ≠ 0)]; ring

private lemma stripClusterFun_removePoint (c : StripConfig 3) (k : Fin 3) :
    stripClusterFun (c.removePoint k) =
      4 * gaussianCDF (Matrix.equicorr (Fin 2) (c.corrMatrix (k.succAbove 0) (k.succAbove 1)))
          (fun j => √2 * c.chi (k.succAbove j)) -
        TauCeti.Real.erf (c.chi (k.succAbove 0)) -
        TauCeti.Real.erf (c.chi (k.succAbove 1)) - 1 := by
  rw [stripClusterFun_two_eq, StripConfig.corrMatrix_removePoint]; rfl

/-- One-body cluster evaluation `𝒢_1(x₁) = 0` at the top insertion `(0, y)` of
`symmetricTripletConfig`. -/
@[simp]
theorem stripClusterFun_symmetricTriplet_singleton_zero (R m x y : ℝ)
    (hR : 0 < R) (hm : 0 < m) (hy0 : 0 < y) (hyR : y < R / 2) :
    stripClusterFun ((symmetricTripletConfig R m x y hR hm hy0 hyR).restrictSubset {0}) = 0 := by
  rw [stripClusterFun_restrictSubset_singleton, stripClusterFun_one_eq_erf,
    StripConfig.chi_restrictSingleton, symmetricTriplet_chi]; simp [TauCeti.Real.erf_zero]

/-- One-body cluster evaluation `𝒢_1(x₂) = erf (rescaledX R m x)` at the middle insertion `(x, 0)`
of `symmetricTripletConfig`. -/
@[simp]
theorem stripClusterFun_symmetricTriplet_singleton_one (R m x y : ℝ)
    (hR : 0 < R) (hm : 0 < m) (hy0 : 0 < y) (hyR : y < R / 2) :
    stripClusterFun ((symmetricTripletConfig R m x y hR hm hy0 hyR).restrictSubset {1}) =
      TauCeti.Real.erf (rescaledX R m x) := by
  rw [stripClusterFun_restrictSubset_singleton, stripClusterFun_one_eq_erf,
    StripConfig.chi_restrictSingleton, symmetricTriplet_chi]; simp

/-- One-body cluster evaluation `𝒢_1(x₃) = 0` at the bottom insertion `(0, -y)` of
`symmetricTripletConfig`. -/
@[simp]
theorem stripClusterFun_symmetricTriplet_singleton_two (R m x y : ℝ)
    (hR : 0 < R) (hm : 0 < m) (hy0 : 0 < y) (hyR : y < R / 2) :
    stripClusterFun ((symmetricTripletConfig R m x y hR hm hy0 hyR).restrictSubset {2}) = 0 := by
  rw [stripClusterFun_restrictSubset_singleton, stripClusterFun_one_eq_erf,
    StripConfig.chi_restrictSingleton, symmetricTriplet_chi]; simp [TauCeti.Real.erf_zero]

private lemma abs_tripletCorrRho_rescaledY {R y : ℝ} (hR : 0 < R) (hy0 : 0 < y)
    (hyR : y < R / 2) : |tripletCorrRho (rescaledY R y)| < 1 :=
  abs_tripletCorrRho_lt_one (rescaledY_pos_of_pos hR hy0) (rescaledY_lt_one_of_lt hR hyR)

/-- Two-body cluster evaluation `𝒢_2(x₁, x₂) = 4 * owensT (√2 * η) (tripletRatioR τ)` on `{0, 1}`
for `symmetricTripletConfig`. -/
theorem stripClusterFun_symmetricTriplet_pair_zero_one (R m x y : ℝ)
    (hR : 0 < R) (hm : 0 < m) (hy0 : 0 < y) (hyR : y < R / 2) :
    stripClusterFun ((symmetricTripletConfig R m x y hR hm hy0 hyR).restrictSubset {0, 1}) =
      4 * Real.owensT (√2 * rescaledX R m x) (tripletRatioR (rescaledY R y)) := by
  rw [show ({0, 1} : Finset (Fin 3)) = Finset.univ.map (removeIdx 2) by decide,
    stripClusterFun_restrictSubset_map_removeIdx, stripClusterFun_restrictSubset_univ,
    stripClusterFun_removePoint,
    show (symmetricTripletConfig R m x y hR hm hy0 hyR).corrMatrix
      ((2 : Fin 3).succAbove 0) ((2 : Fin 3).succAbove 1) = tripletCorrRho (rescaledY R y) by
      rw [symmetricTriplet_corrMatrix]; rfl,
    show (fun j : Fin 2 =>
      √2 * (symmetricTripletConfig R m x y hR hm hy0 hyR).chi ((2 : Fin 3).succAbove j)) =
      ![0, √2 * rescaledX R m x] by ext j; fin_cases j <;> simp [symmetricTriplet_chi]; rfl,
    symmetricTriplet_chi]
  change 4 * gaussianCDF (Matrix.equicorr (Fin 2) (tripletCorrRho (rescaledY R y)))
      ![0, √2 * rescaledX R m x] - TauCeti.Real.erf 0 - TauCeti.Real.erf (rescaledX R m x) - 1 = _
  rw [gaussianCDF_equicorr_left_zero (abs_tripletCorrRho_rescaledY hR hy0 hyR),
    TauCeti.Real.erf_zero, ← tripletRatioR_def]; ring

/-- Two-body cluster evaluation `𝒢_2(x₂, x₃) = 4 * owensT (√2 * η) (tripletRatioR τ)` on `{1, 2}`
for `symmetricTripletConfig`. -/
theorem stripClusterFun_symmetricTriplet_pair_one_two (R m x y : ℝ)
    (hR : 0 < R) (hm : 0 < m) (hy0 : 0 < y) (hyR : y < R / 2) :
    stripClusterFun ((symmetricTripletConfig R m x y hR hm hy0 hyR).restrictSubset {1, 2}) =
      4 * Real.owensT (√2 * rescaledX R m x) (tripletRatioR (rescaledY R y)) := by
  rw [show ({1, 2} : Finset (Fin 3)) = Finset.univ.map (removeIdx 0) by decide,
    stripClusterFun_restrictSubset_map_removeIdx, stripClusterFun_restrictSubset_univ,
    stripClusterFun_removePoint,
    show (symmetricTripletConfig R m x y hR hm hy0 hyR).corrMatrix
      ((0 : Fin 3).succAbove 0) ((0 : Fin 3).succAbove 1) = tripletCorrRho (rescaledY R y) by
      rw [symmetricTriplet_corrMatrix]; rfl,
    show (fun j : Fin 2 =>
      √2 * (symmetricTripletConfig R m x y hR hm hy0 hyR).chi ((0 : Fin 3).succAbove j)) =
      ![√2 * rescaledX R m x, 0] by ext j; fin_cases j <;> simp [symmetricTriplet_chi],
    symmetricTriplet_chi]
  change 4 * gaussianCDF (Matrix.equicorr (Fin 2) (tripletCorrRho (rescaledY R y)))
      ![√2 * rescaledX R m x, 0] - TauCeti.Real.erf (rescaledX R m x) - TauCeti.Real.erf 0 - 1 = _
  rw [gaussianCDF_equicorr_right_zero (abs_tripletCorrRho_rescaledY hR hy0 hyR),
    TauCeti.Real.erf_zero, ← tripletRatioR_def]; ring

/-- Two-body cluster evaluation `𝒢_2(x₁, x₃) = (2 / π) * arcsin (tripletCorrRho τ ^ 2)` on `{0, 2}`
for `symmetricTripletConfig`. -/
theorem stripClusterFun_symmetricTriplet_pair_zero_two (R m x y : ℝ)
    (hR : 0 < R) (hm : 0 < m) (hy0 : 0 < y) (hyR : y < R / 2) :
    stripClusterFun ((symmetricTripletConfig R m x y hR hm hy0 hyR).restrictSubset {0, 2}) =
      (2 / Real.pi) * Real.arcsin (tripletCorrRho (rescaledY R y) ^ 2) := by
  rw [show ({0, 2} : Finset (Fin 3)) = Finset.univ.map (removeIdx 1) by decide,
    stripClusterFun_restrictSubset_map_removeIdx, stripClusterFun_restrictSubset_univ,
    stripClusterFun_removePoint]
  have hsq_le : |tripletCorrRho (rescaledY R y) ^ 2| ≤ 1 := by
    rw [abs_sq]; nlinarith [abs_lt.mp (abs_tripletCorrRho_rescaledY hR hy0 hyR)]
  rw [show (symmetricTripletConfig R m x y hR hm hy0 hyR).corrMatrix
      ((1 : Fin 3).succAbove 0) ((1 : Fin 3).succAbove 1) =
      tripletCorrRho (rescaledY R y) ^ 2 by rw [symmetricTriplet_corrMatrix]; rfl,
    show (fun j : Fin 2 =>
      √2 * (symmetricTripletConfig R m x y hR hm hy0 hyR).chi ((1 : Fin 3).succAbove j)) = 0 by
      ext j; fin_cases j <;> simp [symmetricTriplet_chi],
    symmetricTriplet_chi]
  change 4 * gaussianCDF (Matrix.equicorr (Fin 2) (tripletCorrRho (rescaledY R y) ^ 2)) 0 -
      TauCeti.Real.erf 0 - TauCeti.Real.erf 0 - 1 = _
  rw [gaussianCDF_equicorr_zero hsq_le, TauCeti.Real.erf_zero]; ring

private lemma gaussianCDFSubset_pair_of_diag_one {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S.IsSymm) (hdiag : ∀ i : Fin 3, S i i = 1) (z : Fin 3 → ℝ)
    {a b : Fin 3} (hab : a < b) :
    gaussianCDFSubset S z {a, b} = gaussianCDF (Matrix.equicorr (Fin 2) (S a b)) ![z a, z b] := by
  have hcard : ({a, b} : Finset (Fin 3)).card = 2 := Finset.card_pair hab.ne
  let eCard : Fin ({a, b} : Finset (Fin 3)).card ≃ Fin 2 := (Fin.castOrderIso hcard).toEquiv
  let f : Fin ({a, b} : Finset (Fin 3)).card → Fin 3 := fun k => ![a, b] (eCard k)
  have hf_mem : ∀ k, f k ∈ ({a, b} : Finset (Fin 3)) := fun k => by
    generalize hk : eCard k = m; fin_cases m <;> simp [f, hk]
  have hf_mono : StrictMono f := fun i j hij => by
    have hij' := (Fin.castOrderIso hcard).strictMono hij
    generalize hi : eCard i = m at hij'; generalize hj : eCard j = l at hij'
    fin_cases m <;> fin_cases l <;> simp_all [f]
  have heq : ⇑(subsetEmbed ({a, b} : Finset (Fin 3))) = f := by
    rw [subsetEmbed_def]; exact (Finset.orderEmbOfFin_unique rfl hf_mem hf_mono).symm
  rw [gaussianCDFSubset_def, show S.submatrix (subsetEmbed ({a, b} : Finset (Fin 3)))
      (subsetEmbed ({a, b} : Finset (Fin 3))) =
        (Matrix.equicorr (Fin 2) (S a b)).submatrix eCard eCard by
      ext i j; simp only [Matrix.submatrix_apply, heq, f]
      generalize eCard i = m; generalize eCard j = l
      fin_cases m <;> fin_cases l <;> simp [Matrix.equicorr_apply, hdiag, hS.apply a b],
    show z ∘ subsetEmbed ({a, b} : Finset (Fin 3)) = (![z a, z b] : Fin 2 → ℝ) ∘ eCard by
      ext k; simp only [Function.comp_apply, heq, f]; generalize eCard k = m; fin_cases m <;> simp,
    gaussianCDF_equiv eCard]

/-- Three-body cluster evaluation `𝒢_3(x₁, x₂, x₃) = tripletFunY (rescaledX R m x) (rescaledY R y)`
for `symmetricTripletConfig`. -/
theorem stripClusterFun_symmetricTriplet (R m x y : ℝ)
    (hR : 0 < R) (hm : 0 < m) (hy0 : 0 < y) (hyR : y < R / 2) :
    stripClusterFun (symmetricTripletConfig R m x y hR hm hy0 hyR) =
      tripletFunY (rescaledX R m x) (rescaledY R y) := by
  let η := rescaledX R m x; let τ := rescaledY R y; let ρ := tripletCorrRho τ
  let S := corrMat3 ρ (ρ ^ 2) ρ
  have habs := abs_tripletCorrRho_rescaledY hR hy0 hyR
  have hsq_le : |ρ ^ 2| ≤ 1 := by rw [abs_sq]; nlinarith [abs_lt.mp habs]
  have hsym : S.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [S, corrMat3_def]
  have hdiag : ∀ i : Fin 3, S i i = 1 := fun i => by fin_cases i <;> simp [S, corrMat3_def]
  rw [stripClusterFun_def, symmetricTriplet_corrMatrix,
    show (fun j : Fin 3 => √2 * (symmetricTripletConfig R m x y hR hm hy0 hyR).chi j) =
      ![0, √2 * η, 0] by ext j; fin_cases j <;> simp [symmetricTriplet_chi, η]]
  change clusterPoly 3 S ![0, √2 * η, 0] = tripletFunY η τ; rw [clusterPoly_three]
  have h01 : gaussianCDFSubset S ![0, √2 * η, 0] {0, 1} =
      1 / 4 + 1 / 4 * TauCeti.Real.erf η + Real.owensT (√2 * η) (tripletRatioR τ) := by
    rw [gaussianCDFSubset_pair_of_diag_one hsym hdiag _ (by decide), tripletRatioR_def]
    simpa [S, corrMat3_def, ρ] using gaussianCDF_equicorr_left_zero habs η
  have h02 : gaussianCDFSubset S ![0, √2 * η, 0] {0, 2} =
      1 / 4 + Real.arcsin (ρ ^ 2) / (2 * Real.pi) := by
    rw [gaussianCDFSubset_pair_of_diag_one hsym hdiag _ (by decide),
      show (![(![0, √2 * η, 0] : Fin 3 → ℝ) 0, (![0, √2 * η, 0] : Fin 3 → ℝ) 2] : Fin 2 → ℝ) =
        0 by ext k; fin_cases k <;> simp]
    simpa [S, corrMat3_def] using gaussianCDF_equicorr_zero hsq_le
  have h12 : gaussianCDFSubset S ![0, √2 * η, 0] {1, 2} =
      1 / 4 + 1 / 4 * TauCeti.Real.erf η + Real.owensT (√2 * η) (tripletRatioR τ) := by
    rw [gaussianCDFSubset_pair_of_diag_one hsym hdiag _ (by decide), tripletRatioR_def]
    simpa [S, corrMat3_def, ρ] using gaussianCDF_equicorr_right_zero habs η
  have hsqrt2 : √2 ≠ 0 := by positivity
  have h3 := gaussianCDF_corrMat3_symm_mid habs η; change gaussianCDF S ![0, √2 * η, 0] = _ at h3
  rw [h3, h01, h02, h12, gaussianCDFSubset_singleton_of_diag_one _ 0 (hdiag 0),
    gaussianCDFSubset_singleton_of_diag_one _ 1 (hdiag 1),
    gaussianCDFSubset_singleton_of_diag_one _ 2 (hdiag 2), tripletFunY_def, tripletRatioR_def]
  simp [TauCeti.Real.erf_zero, mul_div_cancel_left₀ η hsqrt2]; dsimp only [ρ]; ring

/-- Leading-order symmetric triplet spin correlation function
`g_3(x, y) = ⟨σ(0, y) σ(x, 0) σ(0, -y)⟩_{ab}` for identical spin insertions with vacuum
expectation values `(vevA, vevB)`. -/
def tripletCorrelator (R m x y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) (vevA vevB : ℝ) : ℝ :=
  spinCorrelator (symmetricTripletConfig R m x y hR hm hy0 hyR) (fun _ => vevA) (fun _ => vevB)

/-- Definitional unfolding of `tripletCorrelator`. -/
theorem tripletCorrelator_def (R m x y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) (vevA vevB : ℝ) :
    tripletCorrelator R m x y hR hm hy0 hyR vevA vevB =
      spinCorrelator (symmetricTripletConfig R m x y hR hm hy0 hyR)
        (fun _ => vevA) (fun _ => vevB) := by rfl

/-- Exact closed-form evaluation of the symmetric triplet spin correlation function `g_3(x, y)` in
terms of `tripletFunY`, `tripletFunK`, and `erf`. -/
theorem tripletCorrelator_eq (R m x y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) (vevA vevB : ℝ) :
    tripletCorrelator R m x y hR hm hy0 hyR vevA vevB =
      -((vevA - vevB) / 2) ^ 3 * tripletFunY (rescaledX R m x) (rescaledY R y) +
        (vevA - vevB) ^ 2 * (vevA + vevB) / 8 *
          tripletFunK (rescaledX R m x) (rescaledY R y) -
        (vevA - vevB) * (vevA + vevB) ^ 2 / 8 *
          TauCeti.Real.erf (rescaledX R m x) + ((vevA + vevB) / 2) ^ 3 := by
  let c := symmetricTripletConfig R m x y hR hm hy0 hyR
  have hrm : ∀ (k : Fin 3) (L : Finset (Fin 3)), Finset.univ.map (removeIdx k) = L →
      stripClusterFun (c.removePoint k) = stripClusterFun (c.restrictSubset L) := fun k L hL => by
    rw [← stripClusterFun_restrictSubset_univ, ← stripClusterFun_restrictSubset_map_removeIdx, hL]
  rw [tripletCorrelator_def, spinCorrelator_three, hrm 2 {0, 1} (by decide),
    hrm 1 {0, 2} (by decide), hrm 0 {1, 2} (by decide),
    stripClusterFun_symmetricTriplet_pair_zero_one, stripClusterFun_symmetricTriplet_pair_zero_two,
    stripClusterFun_symmetricTriplet_pair_one_two, ← stripClusterFun_restrictSubset_singleton _ 0,
    stripClusterFun_symmetricTriplet_singleton_zero, ← stripClusterFun_restrictSubset_singleton _ 1,
    stripClusterFun_symmetricTriplet_singleton_one, ← stripClusterFun_restrictSubset_singleton _ 2,
    stripClusterFun_symmetricTriplet_singleton_two, stripClusterFun_symmetricTriplet,
    vevHalfJump_def, vevAvg_def, tripletFunK_def]; ring

end TripletClusterAndMainTheorem

/-! ### 2. Clustering, Special Height `τ = 1 / 3`, Collinear Limits, Asymptotics, and Derivative -/

section TripletProperties

/-- Symmetric two-point strip configuration `(0, y), (0, -y)` along the interface line `x = 0`. -/
def interfacePairConfig (R m y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) : StripConfig 2 where
  R := R; m := m; x := ![0, 0]; y := ![y, -y]; hR := hR; hm := hm; hy_top _ := hyR
  hy_strictAnti := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  hy_bot _ := by simp; linarith

/-- Definitional unfolding of `interfacePairConfig`. -/
theorem interfacePairConfig_def (R m y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) :
    interfacePairConfig R m y hR hm hy0 hyR =
      { R := R, m := m, x := ![0, 0], y := ![y, -y], hR := hR, hm := hm, hy_top := fun _ => hyR,
        hy_strictAnti := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all,
        hy_bot := fun _ => by simp; linarith } := by rfl

private lemma symmetricTriplet_removePoint_one (R m x y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) :
    (symmetricTripletConfig R m x y hR hm hy0 hyR).removePoint 1 =
      interfacePairConfig R m y hR hm hy0 hyR := by
  ext j <;> first
    | rfl
    | (fin_cases j <;> simp [symmetricTripletConfig_def, interfacePairConfig_def])

private lemma symmetricTriplet_updateX_one (R m x₀ x y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) :
    (symmetricTripletConfig R m x₀ y hR hm hy0 hyR).updateX 1 x =
      symmetricTripletConfig R m x y hR hm hy0 hyR := by
  ext j <;> first | rfl | (fin_cases j <;> simp [symmetricTripletConfig_def])

/-- Leading-order two-point spin correlation function `⟨σ(0, y) σ(0, -y)⟩_{ab}` along the
interface line `x = 0`. -/
def interfacePairCorrelator (R m y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) (vevA vevB : ℝ) : ℝ :=
  spinCorrelator (interfacePairConfig R m y hR hm hy0 hyR) (fun _ => vevA) (fun _ => vevB)

/-- Definitional unfolding of `interfacePairCorrelator`. -/
theorem interfacePairCorrelator_def (R m y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) (vevA vevB : ℝ) :
    interfacePairCorrelator R m y hR hm hy0 hyR vevA vevB =
      spinCorrelator (interfacePairConfig R m y hR hm hy0 hyR)
        (fun _ => vevA) (fun _ => vevB) := by rfl

/-- Closed-form evaluation of `interfacePairCorrelator`, retaining the `(2 / π)` factor before
`arcsin (tripletCorrRho (rescaledY R y) ^ 2)`. -/
theorem interfacePairCorrelator_eq (R m y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) (vevA vevB : ℝ) :
    interfacePairCorrelator R m y hR hm hy0 hyR vevA vevB =
      ((vevA + vevB) / 2) ^ 2 +
        ((vevA - vevB) / 2) ^ 2 * (2 / Real.pi) *
          Real.arcsin (tripletCorrRho (rescaledY R y) ^ 2) := by
  let d := interfacePairConfig R m y hR hm hy0 hyR
  have h2 : stripClusterFun d =
      (2 / Real.pi) * Real.arcsin (tripletCorrRho (rescaledY R y) ^ 2) := by
    dsimp only [d]
    rw [(symmetricTriplet_removePoint_one R m 0 y hR hm hy0 hyR).symm,
      ← stripClusterFun_restrictSubset_univ, ← stripClusterFun_restrictSubset_map_removeIdx,
      show Finset.univ.map (removeIdx 1) = ({0, 2} : Finset (Fin 3)) by decide,
      stripClusterFun_symmetricTriplet_pair_zero_two]
  have h1 : ∀ k : Fin 2, stripClusterFun (d.restrictSingleton k) = 0 := fun k => by
    rw [stripClusterFun_one_eq_erf, StripConfig.chi_restrictSingleton, StripConfig.chi_def,
      chiVar_def, rescaledX_def]
    fin_cases k <;> simp [d, interfacePairConfig_def, TauCeti.Real.erf_zero]
  rw [interfacePairCorrelator_def, spinCorrelator_two, h2, h1 0, h1 1,
    vevHalfJump_def, vevAvg_def]; ring

/-- Genuine-carrier counterexample showing that omitting `2 / π` before `arcsin (ρ₁₂ ^ 2)` in the
interface pair correlator (Sec. 3.4, line 1948) disagrees with `interfacePairCorrelator`. -/
theorem interfacePairCorrelator_ne_unscaled_arcsin :
    interfacePairCorrelator 4 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (-1) 1 ≠
      (((-1 : ℝ) + 1) / 2) ^ 2 +
        (((-1 : ℝ) - 1) / 2) ^ 2 * Real.arcsin (tripletCorrRho (rescaledY 4 1) ^ 2) := by
  rw [interfacePairCorrelator_eq]
  have hρ_pos : 0 < tripletCorrRho (rescaledY 4 1) ^ 2 := by
    rw [tripletCorrRho_sq (by rw [rescaledY_def]; norm_num) (by rw [rescaledY_def]; norm_num),
      rescaledY_def]; norm_num
  have harcsin_pos := Real.arcsin_pos.mpr hρ_pos
  have h2pi_lt : 2 / Real.pi < 1 := by rw [div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]
  intro heq; nlinarith

private lemma tripletCorrelator_eq_updateX_one (R m y vevA vevB : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) :
    (fun x => spinCorrelator ((symmetricTripletConfig R m 0 y hR hm hy0 hyR).updateX 1 x)
        (fun _ => vevA) (fun _ => vevB)) =
      fun x => tripletCorrelator R m x y hR hm hy0 hyR vevA vevB := by
  ext x; rw [symmetricTriplet_updateX_one, tripletCorrelator_def]

/-- Clustering limit of `tripletCorrelator` as `x → -∞`:
`lim_{x → -∞} g_3(x, y) = vevA * interfacePairCorrelator R m y ... vevA vevB`. -/
theorem tendsto_tripletCorrelator_atBot (R m y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) (vevA vevB : ℝ) :
    Tendsto (fun x => tripletCorrelator R m x y hR hm hy0 hyR vevA vevB) atBot
      (𝓝 (vevA * interfacePairCorrelator R m y hR hm hy0 hyR vevA vevB)) := by
  have hlim := tendsto_spinCorrelator_atBot (symmetricTripletConfig R m 0 y hR hm hy0 hyR) 1
    (fun _ => vevA) (fun _ => vevB)
  rwa [tripletCorrelator_eq_updateX_one, symmetricTriplet_removePoint_one] at hlim

/-- Clustering limit of `tripletCorrelator` as `x → +∞`:
`lim_{x → +∞} g_3(x, y) = vevB * interfacePairCorrelator R m y ... vevA vevB`. -/
theorem tendsto_tripletCorrelator_atTop (R m y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) (vevA vevB : ℝ) :
    Tendsto (fun x => tripletCorrelator R m x y hR hm hy0 hyR vevA vevB) atTop
      (𝓝 (vevB * interfacePairCorrelator R m y hR hm hy0 hyR vevA vevB)) := by
  have hlim := tendsto_spinCorrelator_atTop (symmetricTripletConfig R m 0 y hR hm hy0 hyR) 1
    (fun _ => vevA) (fun _ => vevB)
  rwa [tripletCorrelator_eq_updateX_one, symmetricTriplet_removePoint_one] at hlim

/-- At the special height `τ = 1 / 3` (`y = R / 6`, `r = 1`), `tripletFunY η (1 / 3)` reduces to
`(1 / 3) * erf η ^ 3`. -/
theorem tripletFunY_one_third (η : ℝ) :
    tripletFunY η (1 / 3) = (1 / 3) * TauCeti.Real.erf η ^ 3 := by
  rw [tripletFunY_def, tripletRatioR_one_third]; simp only [one_mul]
  let F : ℝ → ℝ := fun u => (1 / 3 : ℝ) * TauCeti.Real.erf u ^ 3
  let f : ℝ → ℝ := fun u => Real.exp (-u ^ 2) * TauCeti.Real.erf u ^ 2
  have hderiv : ∀ u ∈ uIcc 0 η, HasDerivAt F ((2 / √Real.pi) * f u) u := fun u _ =>
    (((TauCeti.Real.hasDerivAt_erf u).pow 3).const_mul (1 / 3 : ℝ)).congr_deriv
      (by simp only [f]; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (by fun_prop : Continuous f)).intervalIntegrable 0 η)
  rw [intervalIntegral.integral_const_mul] at hftc
  simpa [F, TauCeti.Real.erf_zero] using hftc

/-- Special value `owensT (√2 * η) 1 = (1 / 8) * (1 - erf η ^ 2)`. -/
theorem owensT_sqrt_two_one (η : ℝ) :
    Real.owensT (√2 * η) 1 = (1 / 8) * (1 - TauCeti.Real.erf η ^ 2) := by
  let G : ℝ → ℝ := fun x => Real.owensT (√2 * x) 1 - (1 / 8) * (1 - TauCeti.Real.erf x ^ 2)
  have hG_deriv : ∀ x : ℝ, HasDerivAt G 0 x := fun x =>
    ((hasDerivAt_owensT_sqrt_two 1 x).sub
      (((hasDerivAt_const x (1 : ℝ)).sub ((TauCeti.Real.hasDerivAt_erf x).pow 2)).const_mul
        (1 / 8 : ℝ))).congr_deriv (by simp only [one_mul]; ring)
  have hconst := is_const_of_deriv_eq_zero (fun x => (hG_deriv x).differentiableAt)
    (fun x => (hG_deriv x).deriv) η 0
  have hG0 : G 0 = 0 := by
    simp only [G, mul_zero, Real.owensT_zero_left, Real.arctan_one, TauCeti.Real.erf_zero]
    field_simp [Real.pi_ne_zero]; ring
  rw [hG0] at hconst; dsimp only [G] at hconst; linarith

/-- At the special height `τ = 1 / 3` (`y = R / 6`), `tripletFunK η (1 / 3) = 4 / 3 - erf η ^ 2`. -/
theorem tripletFunK_one_third (η : ℝ) :
    tripletFunK η (1 / 3) = 4 / 3 - TauCeti.Real.erf η ^ 2 := by
  have harcsin : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
  rw [tripletFunK_def, show tripletCorrRho (1 / 3) ^ 2 = 1 / 2 by
      rw [tripletCorrRho_sq (by norm_num) (by norm_num)]; norm_num,
    harcsin, tripletRatioR_one_third, owensT_sqrt_two_one]
  field_simp [Real.pi_ne_zero]; ring

/-- Leading-order symmetric triplet spin correlator along the interface line `x = 0`. -/
theorem tripletCorrelator_zero (R m y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) (vevA vevB : ℝ) :
    tripletCorrelator R m 0 y hR hm hy0 hyR vevA vevB =
      (vevA - vevB) ^ 2 * (vevA + vevB) / (4 * Real.pi) *
          (2 * Real.arcsin (tripletCorrRho (rescaledY R y)) +
            Real.arcsin (tripletCorrRho (rescaledY R y) ^ 2)) +
        ((vevA + vevB) / 2) ^ 3 := by
  rw [tripletCorrelator_eq, show rescaledX R m 0 = 0 by simp [rescaledX_def],
    tripletFunY_zero_left, tripletFunK_zero_left (rescaledY_pos_of_pos hR hy0)
      (rescaledY_lt_one_of_lt hR hyR), TauCeti.Real.erf_zero]
  ring

private lemma stripConfig_corrMatrix_abs_le_one {n : ℕ} (c : StripConfig n) (i j : Fin n) :
    |c.corrMatrix i j| ≤ 1 := by
  rw [StripConfig.corrMatrix_def, bridgeCorrMatrix_def, Matrix.of_apply,
    abs_of_pos (bridgeCorrCoeff_pos (c.abs_tau_lt_one i) (c.abs_tau_lt_one j))]
  rcases lt_trichotomy (c.tau i) (c.tau j) with hlt | heq | hgt
  · rw [bridgeCorrCoeff_symm]
    exact (bridgeCorrCoeff_lt_one (c.abs_tau_lt_one j) (c.abs_tau_lt_one i) hlt).le
  · rw [heq, bridgeCorrCoeff_self (c.abs_tau_lt_one j)]
  · exact (bridgeCorrCoeff_lt_one (c.abs_tau_lt_one i) (c.abs_tau_lt_one j) hgt).le

/-- General leading-order three-point spin correlator along the interface line `c.x = 0` for
arbitrary vertical positions `c : StripConfig 3` and identical spin insertions. -/
theorem spinCorrelator_collinear_three (c : StripConfig 3) (hx : c.x = 0) (vevA vevB : ℝ) :
    spinCorrelator c (fun _ => vevA) (fun _ => vevB) =
      ((vevA + vevB) / 2) ^ 3 +
        1 / (2 * Real.pi) * (vevA - vevB) ^ 2 * ((vevA + vevB) / 2) *
          (Real.arcsin (c.corrMatrix 0 1) + Real.arcsin (c.corrMatrix 0 2) +
            Real.arcsin (c.corrMatrix 1 2)) := by
  let S := corrMat3 (c.corrMatrix 0 1) (c.corrMatrix 0 2) (c.corrMatrix 1 2)
  have hdiag : ∀ i : Fin 3, c.corrMatrix i i = 1 := fun i => by
    rw [StripConfig.corrMatrix_def, bridgeCorrMatrix_def, Matrix.of_apply]
    exact bridgeCorrCoeff_self (c.abs_tau_lt_one i)
  have hsym : c.corrMatrix.IsSymm := bridgeCorrMatrix_isSymm c.tau
  have hmat : c.corrMatrix = S := by
    ext i j; fin_cases i <;> fin_cases j <;> dsimp <;>
      simp [S, corrMat3_def, hdiag, hsym.apply 1 0, hsym.apply 2 0, hsym.apply 2 1]
  have hchi : c.chi = 0 := by ext j; simp [StripConfig.chi_def, chiVar_def, rescaledX_def, hx]
  have hsymS : S.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [S, corrMat3_def]
  have hdiagS : ∀ i : Fin 3, S i i = 1 := fun i => by fin_cases i <;> simp [S, corrMat3_def]
  have hc3 : stripClusterFun c = 0 := by
    rw [stripClusterFun_def, hmat, show (fun j : Fin 3 => √2 * c.chi j) = 0 by ext j; simp [hchi],
      clusterPoly_three, gaussianCDF_corrMat3_zero (hmat ▸ c.corrMatrix_posSemidef)]
    have hp : ∀ (a b : Fin 3), a < b →
        gaussianCDFSubset S 0 {a, b} = 1 / 4 + Real.arcsin (S a b) / (2 * Real.pi) :=
      fun a b hab => by
        rw [gaussianCDFSubset_pair_of_diag_one hsymS hdiagS 0 hab,
          show (![(0 : Fin 3 → ℝ) a, (0 : Fin 3 → ℝ) b] : Fin 2 → ℝ) = 0 by
            ext k; fin_cases k <;> rfl,
          gaussianCDF_equicorr_zero (hmat ▸ stripConfig_corrMatrix_abs_le_one c a b)]
    rw [hp 0 1 (by decide), hp 0 2 (by decide), hp 1 2 (by decide),
      gaussianCDFSubset_singleton_of_diag_one 0 0 (hdiagS 0),
      gaussianCDFSubset_singleton_of_diag_one 0 1 (hdiagS 1),
      gaussianCDFSubset_singleton_of_diag_one 0 2 (hdiagS 2)]
    simp [S, corrMat3_def, TauCeti.Real.erf_zero]; ring
  have hc2 : ∀ k : Fin 3, stripClusterFun (c.removePoint k) =
      (2 / Real.pi) * Real.arcsin ((c.removePoint k).corrMatrix 0 1) := fun k => by
    have hd_chi : (c.removePoint k).chi = 0 := by
      ext j; change c.chi (k.succAbove j) = 0; simp [hchi]
    rw [stripClusterFun_two_eq, show (fun j : Fin 2 => √2 * (c.removePoint k).chi j) = 0 by
      ext j; simp [hd_chi], hd_chi,
      gaussianCDF_equicorr_zero (stripConfig_corrMatrix_abs_le_one (c.removePoint k) 0 1)]
    simp [TauCeti.Real.erf_zero]; ring
  have hc1 : ∀ k : Fin 3, stripClusterFun (c.restrictSingleton k) = 0 := fun k => by
    rw [stripClusterFun_one_eq_erf, StripConfig.chi_restrictSingleton, hchi]
    simp [TauCeti.Real.erf_zero]
  rw [spinCorrelator_three, hc3, hc2 0, hc2 1, hc2 2, hc1 0, hc1 1, hc1 2,
    vevHalfJump_def, vevAvg_def]
  simp [StripConfig.corrMatrix_removePoint, removeIdx_def,
    show (1 : Fin 3).succAbove 0 = 0 from rfl, show (1 : Fin 3).succAbove 1 = 2 from rfl,
    show (2 : Fin 3).succAbove 0 = 0 from rfl, show (2 : Fin 3).succAbove 1 = 1 from rfl]; ring

private lemma arcsin_eq_pi_div_two_sub_arcsin_sqrt {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    Real.arcsin ρ = Real.pi / 2 - Real.arcsin √(1 - ρ ^ 2) := by
  have ha_nn : 0 ≤ Real.arcsin √(1 - ρ ^ 2) := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
  have ha_le : Real.arcsin √(1 - ρ ^ 2) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsin : Real.sin (Real.pi / 2 - Real.arcsin √(1 - ρ ^ 2)) = ρ := by
    rw [Real.sin_pi_div_two_sub, Real.cos_arcsin, Real.sq_sqrt (by nlinarith), sub_sub_cancel,
      Real.sqrt_sq h0]
  exact (Real.arcsin_sin (by linarith) (by linarith)).symm.trans (congrArg Real.arcsin hsin) |>.symm

private lemma arcsin_sub_self_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu_sq : u ^ 2 ≤ 8 / 9) :
    0 ≤ Real.arcsin u - u ∧ Real.arcsin u - u ≤ (3 / 4) * u ^ 3 := by
  have hu1 : u < 1 := by nlinarith
  have hasd : ∀ t ∈ Set.Ioo 0 u, HasDerivAt (fun x => Real.arcsin x - x)
      (1 / √(1 - t ^ 2) - 1) t := fun t ht =>
    (Real.hasDerivAt_arcsin (x := t) (by linarith [ht.1]) (ht.2.trans hu1).ne).sub
      (hasDerivAt_id t)
  have hm1 : MonotoneOn (fun x => Real.arcsin x - x) (Set.Icc 0 u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (by fun_prop)
      (fun t ht => by
        rw [interior_Icc] at ht; exact (hasd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht; rw [(hasd t ht).deriv, sub_nonneg,
          one_le_div (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2.trans hu1])), Real.sqrt_le_one]
        nlinarith [ht.1])
  have hlow := hm1 (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
  simp only [Real.arcsin_zero, sub_zero] at hlow
  let g₂ : ℝ → ℝ := fun t => (3 / 4 : ℝ) * t ^ 3 - (Real.arcsin t - t)
  have hg₂_d : ∀ t ∈ Set.Ioo 0 u, HasDerivAt g₂
      ((3 / 4 : ℝ) * (3 * t ^ (3 - 1) * 1) - (1 / √(1 - t ^ 2) - 1)) t := fun t ht =>
    (((hasDerivAt_id t).pow 3).const_mul (3 / 4 : ℝ)).sub (hasd t ht)
  have hm2 : MonotoneOn g₂ (Set.Icc 0 u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (by fun_prop)
      (fun t ht => by
        rw [interior_Icc] at ht; exact (hg₂_d t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        have ht1 : t < 1 := ht.2.trans hu1; have ht_sq : t ^ 2 ≤ 8 / 9 := by nlinarith [ht.1, ht.2]
        let s : ℝ := √(1 - t ^ 2); have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
        have hs_sq : 1 - s ^ 2 = t ^ 2 := by
          have := Real.sq_sqrt (show 0 ≤ 1 - t ^ 2 by linarith); linarith
        have hs_ge : 1 / 3 ≤ s := by nlinarith [hs_pos]
        have hs_le : s ≤ 1 := by nlinarith [hs_pos, ht.1]
        rw [(hg₂_d t ht).deriv, show (3 / 4 : ℝ) * (3 * t ^ (3 - 1) * 1) - (1 / s - 1) =
            (1 - s) * ((9 / 4) * s * (1 + s) - 1) / s by
          rw [show (3 / 4 : ℝ) * (3 * t ^ (3 - 1) * 1) = (9 / 4) * t ^ 2 by norm_num; ring, ← hs_sq]
          field_simp [hs_pos.ne']; ring]
        exact div_nonneg (mul_nonneg (by linarith) (by nlinarith)) hs_pos.le)
  have hhigh := hm2 (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
  simp only [g₂, Real.arcsin_zero, sub_zero] at hhigh; exact ⟨hlow, by linarith⟩

private lemma abs_sqrt_mul_sub_arcsin_le {u c q A B : ℝ} (hq : 0 < q) (hu0 : 0 ≤ u)
    (hu_sq : u ^ 2 ≤ 8 / 9) (hu_le : u ≤ c * √q) (hdiff : c * √q - u ≤ A * (q * √q))
    (hcube : (3 / 4 : ℝ) * u ^ 3 ≤ B * (q * √q)) (hAB : A ≤ B) :
    |c * √q - Real.arcsin u| ≤ B * (q * √q) := by
  have hb := arcsin_sub_self_bounds hu0 hu_sq
  have hq_nn : 0 ≤ q * √q := mul_nonneg hq.le (Real.sqrt_nonneg q)
  rw [abs_le]; constructor <;> linarith [hb.1, hb.2, mul_le_mul_of_nonneg_right hAB hq_nn]

private lemma abs_two_sqrt_sub_arcsin_le {q : ℝ} (hq0 : 0 < q) (hq4 : q ≤ 1 / 4) :
    |2 * √q - Real.arcsin √(1 - tripletCorrRho (2 * q) ^ 2)| ≤ 6 * (q * √q) := by
  have hsub : 1 - tripletCorrRho (2 * q) ^ 2 = 4 * q / (1 + 2 * q) := by
    rw [tripletCorrRho_sq (by linarith) (by linarith)]
    field_simp [show 1 + 2 * q ≠ 0 by linarith]; ring
  let u : ℝ := √(1 - tripletCorrRho (2 * q) ^ 2)
  have hu_sq : u ^ 2 = 4 * q / (1 + 2 * q) := by
    dsimp only [u]; rw [Real.sq_sqrt (by rw [hsub]; positivity), hsub]
  have hu_eq : u = 2 * √q / √(1 + 2 * q) := by
    have hsq1 : 1 - tripletCorrRho (2 * q) ^ 2 = (2 * √q / √(1 + 2 * q)) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hq0.le, Real.sq_sqrt (by linarith), hsub]; ring
    dsimp only [u]; rw [hsq1, Real.sqrt_sq (by positivity)]
  have h1 : 1 ≤ √(1 + 2 * q) := Real.one_le_sqrt.mpr (by linarith)
  have hu_le : u ≤ 2 * √q := by rw [hu_eq]; exact div_le_self (by positivity) h1
  refine abs_sqrt_mul_sub_arcsin_le hq0 (Real.sqrt_nonneg _)
    (by rw [hu_sq, div_le_iff₀ (by linarith)]; linarith) hu_le ?_ ?_ (by norm_num : (2 : ℝ) ≤ 6)
  · change 2 * √q - u ≤ 2 * (q * √q)
    have hsq : √(1 + 2 * q) ^ 2 = 1 + 2 * q := Real.sq_sqrt (by linarith)
    have hne1 : √(1 + 2 * q) ≠ 0 := by positivity
    have hne2 : 1 + √(1 + 2 * q) ≠ 0 := by positivity
    rw [hu_eq, show 2 * √q - 2 * √q / √(1 + 2 * q) =
        2 * √q * (√(1 + 2 * q) ^ 2 - 1) / (√(1 + 2 * q) * (1 + √(1 + 2 * q))) by
      field_simp [hne1, hne2]; ring,
      hsq, show 2 * √q * (1 + 2 * q - 1) = 4 * (q * √q) by ring, div_le_iff₀ (by positivity)]
    have hden : 2 ≤ √(1 + 2 * q) * (1 + √(1 + 2 * q)) := by nlinarith
    nlinarith [mul_nonneg hq0.le (Real.sqrt_nonneg q)]
  · change (3 / 4 : ℝ) * u ^ 3 ≤ 6 * (q * √q)
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu_le 3
    rw [show (2 * √q) ^ 3 = 8 * (√q ^ 2 * √q) by ring, Real.sq_sqrt hq0.le] at h3; linarith

private lemma abs_two_sqrt_two_sub_arcsin_le {q : ℝ} (hq0 : 0 < q) (hq4 : q ≤ 1 / 4) :
    |2 * √2 * √q - Real.arcsin √(1 - (tripletCorrRho (2 * q) ^ 2) ^ 2)| ≤ 18 * (q * √q) := by
  have hsub : 1 - (tripletCorrRho (2 * q) ^ 2) ^ 2 = 8 * q / (1 + 2 * q) ^ 2 := by
    rw [tripletCorrRho_sq (by linarith) (by linarith)]
    field_simp [show 1 + 2 * q ≠ 0 by linarith]; ring
  let u : ℝ := √(1 - (tripletCorrRho (2 * q) ^ 2) ^ 2)
  have hu_sq : u ^ 2 = 8 * q / (1 + 2 * q) ^ 2 := by
    dsimp only [u]; rw [Real.sq_sqrt (by rw [hsub]; positivity), hsub]
  have hu_eq : u = 2 * √2 * √q / (1 + 2 * q) := by
    have hsq2 : 1 - (tripletCorrRho (2 * q) ^ 2) ^ 2 = (2 * √2 * √q / (1 + 2 * q)) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt two_pos.le, Real.sq_sqrt hq0.le, hsub]; ring
    dsimp only [u]; rw [hsq2, Real.sqrt_sq (by positivity)]
  have hsqrt2_le : √2 ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hu_le : u ≤ 2 * √2 * √q := by rw [hu_eq]; exact div_le_self (by positivity) (by linarith)
  have hq_nn : 0 ≤ q * √q := mul_nonneg hq0.le (Real.sqrt_nonneg q)
  refine abs_sqrt_mul_sub_arcsin_le hq0 (Real.sqrt_nonneg _)
    (by rw [hu_sq, div_le_iff₀ (by positivity)]; nlinarith) hu_le ?_ ?_ (by norm_num : (6 : ℝ) ≤ 18)
  · change 2 * √2 * √q - u ≤ 6 * (q * √q)
    rw [hu_eq, show 2 * √2 * √q - 2 * √2 * √q / (1 + 2 * q) =
        4 * √2 * (q * √q) / (1 + 2 * q) by field_simp [show 1 + 2 * q ≠ 0 by linarith]; ring,
      div_le_iff₀ (by linarith)]; nlinarith [mul_le_mul_of_nonneg_right hsqrt2_le hq_nn]
  · change (3 / 4 : ℝ) * u ^ 3 ≤ 18 * (q * √q)
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu_le 3
    rw [show (2 * √2 * √q) ^ 3 = 8 * (√2 ^ 2 * √2) * (√q ^ 2 * √q) by ring,
      Real.sq_sqrt two_pos.le, Real.sq_sqrt hq0.le] at h3
    nlinarith [mul_le_mul_of_nonneg_right hsqrt2_le hq_nn]

private lemma abs_two_arcsin_add_arcsin_sq_sub_le {R y : ℝ} (hR : 0 < R)
    (hy0 : 0 < y) (hy4 : y ≤ R / 4) :
    |(2 * Real.arcsin (tripletCorrRho (rescaledY R y)) +
        Real.arcsin (tripletCorrRho (rescaledY R y) ^ 2)) -
      (3 * Real.pi / 2 - (4 + 2 * √2) * √(y / R))| ≤ 40 * (y / R) ^ ((3 : ℝ) / 2) := by
  let q : ℝ := y / R; have hq0 : 0 < q := div_pos hy0 hR
  have hq4 : q ≤ 1 / 4 := by dsimp only [q]; rw [div_le_iff₀ hR]; linarith
  let ρ : ℝ := tripletCorrRho (2 * q)
  have hρ0 : 0 ≤ ρ := (tripletCorrRho_pos (abs_lt.mpr ⟨by linarith, by linarith⟩)).le
  have hρ1 : ρ ≤ 1 := (tripletCorrRho_lt_one (by linarith) (by linarith)).le
  have hq_rpow : q ^ ((3 : ℝ) / 2) = q * √q := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hq0, Real.rpow_one]
    rw [Real.sqrt_eq_rpow]
  have hb1 := abs_two_sqrt_sub_arcsin_le hq0 hq4; have hb2 := abs_two_sqrt_two_sub_arcsin_le hq0 hq4
  rw [show rescaledY R y = 2 * q by simp only [rescaledY_def, q]; ring]
  change |(2 * Real.arcsin ρ + Real.arcsin (ρ ^ 2)) -
    (3 * Real.pi / 2 - (4 + 2 * √2) * √q)| ≤ 40 * q ^ ((3 : ℝ) / 2)
  rw [arcsin_eq_pi_div_two_sub_arcsin_sqrt hρ0 hρ1,
    arcsin_eq_pi_div_two_sub_arcsin_sqrt (sq_nonneg ρ) (by nlinarith), hq_rpow,
    show (2 * (Real.pi / 2 - Real.arcsin √(1 - ρ ^ 2)) +
        (Real.pi / 2 - Real.arcsin √(1 - (ρ ^ 2) ^ 2))) -
      (3 * Real.pi / 2 - (4 + 2 * √2) * √q) =
      2 * (2 * √q - Real.arcsin √(1 - ρ ^ 2)) +
        (2 * √2 * √q - Real.arcsin √(1 - (ρ ^ 2) ^ 2)) by ring]
  have htri : |2 * (2 * √q - Real.arcsin √(1 - ρ ^ 2)) +
        (2 * √2 * √q - Real.arcsin √(1 - (ρ ^ 2) ^ 2))| ≤
      2 * (6 * (q * √q)) + 18 * (q * √q) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hb2)
    rw [abs_mul, abs_of_pos two_pos]; exact mul_le_mul_of_nonneg_left hb1 two_pos.le
  linarith [mul_nonneg hq0.le (Real.sqrt_nonneg q)]

/-- Explicit small-`y` power-law bound on `tripletCorrelator R m 0 y` for `0 < y ≤ R / 4`: the
remainder beyond the `√(y / R)` interfacial law is bounded by `C * (y / R) ^ (3 / 2)`. -/
theorem abs_tripletCorrelator_zero_sub_asymptotic_le (R m y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hy4 : y ≤ R / 4) (vevA vevB : ℝ) :
    |tripletCorrelator R m 0 y hR hm hy0 (by linarith) vevA vevB -
        ((vevA - vevB) ^ 2 * (vevA + vevB) / (4 * Real.pi) *
            (3 * Real.pi / 2 - (4 + 2 * √2) * √(y / R)) +
          ((vevA + vevB) / 2) ^ 3)| ≤
      (10 / Real.pi * |(vevA - vevB) ^ 2 * (vevA + vevB)|) * (y / R) ^ ((3 : ℝ) / 2) := by
  rw [tripletCorrelator_zero]
  let A := (vevA - vevB) ^ 2 * (vevA + vevB) / (4 * Real.pi)
  let D := (2 * Real.arcsin (tripletCorrRho (rescaledY R y)) +
    Real.arcsin (tripletCorrRho (rescaledY R y) ^ 2)) - (3 * Real.pi / 2 - (4 + 2 * √2) * √(y / R))
  rw [show (A * (2 * Real.arcsin (tripletCorrRho (rescaledY R y)) +
        Real.arcsin (tripletCorrRho (rescaledY R y) ^ 2)) + ((vevA + vevB) / 2) ^ 3) -
      (A * (3 * Real.pi / 2 - (4 + 2 * √2) * √(y / R)) + ((vevA + vevB) / 2) ^ 3) = A * D by ring,
    abs_mul]
  have hA : |A| = |(vevA - vevB) ^ 2 * (vevA + vevB)| / (4 * Real.pi) := by
    simp only [A, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4),
      abs_of_pos Real.pi_pos]
  have hD := abs_two_arcsin_add_arcsin_sq_sub_le hR hy0 hy4
  calc |A| * |D|
      ≤ (|(vevA - vevB) ^ 2 * (vevA + vevB)| / (4 * Real.pi)) *
          (40 * (y / R) ^ ((3 : ℝ) / 2)) := by
        rw [hA]; exact mul_le_mul_of_nonneg_left hD (by positivity)
    _ = (10 / Real.pi * |(vevA - vevB) ^ 2 * (vevA + vevB)|) * (y / R) ^ ((3 : ℝ) / 2) := by ring

/-- Unconstrained-`y` wrapper of `tripletCorrelator` (guarded to `0` outside `0 < y < R / 2`) for
filter asymptotics as `y → 0⁺`. -/
def tripletCorrelatorAtY (R m x y vevA vevB : ℝ) : ℝ :=
  if h : 0 < R ∧ 0 < m ∧ 0 < y ∧ y < R / 2 then
    tripletCorrelator R m x y h.1 h.2.1 h.2.2.1 h.2.2.2 vevA vevB
  else 0

/-- Definitional unfolding of `tripletCorrelatorAtY`. -/
theorem tripletCorrelatorAtY_def (R m x y vevA vevB : ℝ) :
    tripletCorrelatorAtY R m x y vevA vevB =
      if h : 0 < R ∧ 0 < m ∧ 0 < y ∧ y < R / 2 then
        tripletCorrelator R m x y h.1 h.2.1 h.2.2.1 h.2.2.2 vevA vevB
      else 0 := by rfl

/-- Agreement of `tripletCorrelatorAtY` with `tripletCorrelator` on `0 < y < R / 2`. -/
@[simp]
theorem tripletCorrelatorAtY_of_valid {R m x y : ℝ} (vevA vevB : ℝ)
    (hR : 0 < R) (hm : 0 < m) (hy0 : 0 < y) (hyR : y < R / 2) :
    tripletCorrelatorAtY R m x y vevA vevB =
      tripletCorrelator R m x y hR hm hy0 hyR vevA vevB := by
  simp [tripletCorrelatorAtY_def, hR, hm, hy0, hyR]

/-- Small-`y` `O((y / R) ^ (3 / 2))` asymptotic expansion of `tripletCorrelator` along `x = 0` as
`y → 0⁺` (`𝓝[>] 0`). -/
theorem isBigO_tripletCorrelator_zero_sub_asymptotic {R m : ℝ} (hR : 0 < R) (hm : 0 < m)
    (vevA vevB : ℝ) :
    (fun y => tripletCorrelatorAtY R m 0 y vevA vevB -
        ((vevA - vevB) ^ 2 * (vevA + vevB) / (4 * Real.pi) *
            (3 * Real.pi / 2 - (4 + 2 * √2) * √(y / R)) + ((vevA + vevB) / 2) ^ 3))
      =O[𝓝[>] 0] (fun y => (y / R) ^ ((3 : ℝ) / 2)) := by
  refine IsBigO.of_bound (10 / Real.pi * |(vevA - vevB) ^ 2 * (vevA + vevB)|) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < R / 4 by positivity)] with y hy
  rw [tripletCorrelatorAtY_of_valid vevA vevB hR hm hy.1 (by linarith [hy.2]), Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (div_pos hy.1 hR) _)]
  exact abs_tripletCorrelator_zero_sub_asymptotic_le R m y hR hm hy.1 hy.2.le vevA vevB

private lemma hasDerivAt_tripletFunY_left (η τ : ℝ) :
    HasDerivAt (fun z => tripletFunY z τ)
      ((2 / √Real.pi) * (Real.exp (-η ^ 2) * TauCeti.Real.erf (tripletRatioR τ * η) ^ 2)) η := by
  let f : ℝ → ℝ := fun u => Real.exp (-u ^ 2) * TauCeti.Real.erf (tripletRatioR τ * u) ^ 2
  have hf : Continuous f := by fun_prop
  simpa [tripletFunY_def, f] using (intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable 0 η) (hf.stronglyMeasurableAtFilter volume (𝓝 η))
    hf.continuousAt).const_mul (2 / √Real.pi)

private lemma hasDerivAt_tripletFunK_left (η τ : ℝ) :
    HasDerivAt (fun z => tripletFunK z τ)
      (-(4 / √Real.pi) * (Real.exp (-η ^ 2) * TauCeti.Real.erf (tripletRatioR τ * η))) η := by
  simp_rw [tripletFunK_def]
  exact (((hasDerivAt_const η ((2 / Real.pi) * Real.arcsin (tripletCorrRho τ ^ 2))).add
    ((hasDerivAt_owensT_sqrt_two (tripletRatioR τ) η).const_mul 8))).congr_deriv (by ring)

/-- Transverse `x`-derivative `HasDerivAt` of `tripletCorrelator`, exhibiting the Gaussian
confinement factor `exp (-η ^ 2)`. -/
theorem hasDerivAt_tripletCorrelator (R m x y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) (vevA vevB : ℝ) :
    HasDerivAt (fun x' => tripletCorrelator R m x' y hR hm hy0 hyR vevA vevB)
      (-(vevA - vevB) / (4 * √Real.pi * corrScale R m) * Real.exp (-rescaledX R m x ^ 2) *
        ((vevA - vevB) ^ 2 *
            TauCeti.Real.erf (tripletRatioR (rescaledY R y) * rescaledX R m x) ^ 2 +
          2 * (vevA ^ 2 - vevB ^ 2) *
            TauCeti.Real.erf (tripletRatioR (rescaledY R y) * rescaledX R m x) +
          (vevA + vevB) ^ 2)) x := by
  let η : ℝ := rescaledX R m x; let τ : ℝ := rescaledY R y
  have hη : HasDerivAt (fun x' => rescaledX R m x') (1 / corrScale R m) x := by
    simpa [rescaledX_def, one_div] using (hasDerivAt_id x).div_const (corrScale R m)
  rw [show (fun x' => tripletCorrelator R m x' y hR hm hy0 hyR vevA vevB) = fun x' =>
      -((vevA - vevB) / 2) ^ 3 * tripletFunY (rescaledX R m x') τ +
        (vevA - vevB) ^ 2 * (vevA + vevB) / 8 * tripletFunK (rescaledX R m x') τ -
        (vevA - vevB) * (vevA + vevB) ^ 2 / 8 * TauCeti.Real.erf (rescaledX R m x') +
        ((vevA + vevB) / 2) ^ 3 by
      ext x'; exact tripletCorrelator_eq R m x' y hR hm hy0 hyR vevA vevB]
  have hY := ((hasDerivAt_tripletFunY_left η τ).comp x hη).const_mul (-((vevA - vevB) / 2) ^ 3)
  have hK := ((hasDerivAt_tripletFunK_left η τ).comp x hη).const_mul
    ((vevA - vevB) ^ 2 * (vevA + vevB) / 8)
  have hE := ((TauCeti.Real.hasDerivAt_erf η).comp x hη).const_mul
    ((vevA - vevB) * (vevA + vevB) ^ 2 / 8)
  refine ((hY.add hK).sub hE).add (hasDerivAt_const x (((vevA + vevB) / 2) ^ 3)) |>.congr_deriv ?_
  have hlam : corrScale R m ≠ 0 := (corrScale_pos hR hm).ne'
  have hpi : √Real.pi ≠ 0 := by positivity
  dsimp only [η, τ]; field_simp; ring

/-- Transverse `x`-derivative `deriv` of `tripletCorrelator`. -/
theorem deriv_tripletCorrelator (R m x y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) (vevA vevB : ℝ) :
    deriv (fun x' => tripletCorrelator R m x' y hR hm hy0 hyR vevA vevB) x =
      (-(vevA - vevB) / (4 * √Real.pi * corrScale R m) * Real.exp (-rescaledX R m x ^ 2) *
        ((vevA - vevB) ^ 2 *
            TauCeti.Real.erf (tripletRatioR (rescaledY R y) * rescaledX R m x) ^ 2 +
          2 * (vevA ^ 2 - vevB ^ 2) *
            TauCeti.Real.erf (tripletRatioR (rescaledY R y) * rescaledX R m x) +
          (vevA + vevB) ^ 2)) :=
  (hasDerivAt_tripletCorrelator R m x y hR hm hy0 hyR vevA vevB).deriv

end TripletProperties

end Papers.arxiv_2104_05073
