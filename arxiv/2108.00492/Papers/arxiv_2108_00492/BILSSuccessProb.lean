module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinming Wen, Xiao Wen Chang, "On the
   Success Probability of Three Detectors for the Box-Constrained Integer Linear Model",
   arXiv:2108.00492 (v1), https://arxiv.org/abs/2108.00492. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_00492.SuccessProb

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic

/-!
# BILS Success Probabilities, Upper Bounds, and Babai–BILS Comparisons

This module formalizes Section II-D, Section III-B (`\eqref{e:PBBBL}` and Theorem 10), and
Appendices B–C of Jinming Wen and Xiao-Wen Chang (`arXiv:2108.00492v1`).

## Main declarations

* `hasLaw_dotProduct_gaussianVecMeasure`, `gaussianVecMeasure_hyperplane_eq_zero`,
  `gaussianVecMeasure_real_halfspace_eq`: 1D Gaussian law, hyperplane nullity, half-space mass.
* `exists_isBILSSolution`, `exists_isOILSSolution`: existence of canonical measurable BILS and
  OILS solution selectors.
* `bilsVoronoiRegion`, `oilsVoronoiRegion`, `bilsBoundaryTieSet`: Voronoi regions `\eqref{e:S}`
  and tie boundary `\eqref{e:S3}`.
* `detBILSSuccessProb_eq_measureReal`, `detBILSSuccessProb_eq_integral`,
  `detBILSSuccessProb_eq_of_isBILSSolution`: Theorem 5 and tie-breaking invariance.
* `ordILSSuccessProb_eq_measureReal`, `ordILSSuccessProb_eq_integral`,
  `ordILSSuccessProb_eq_of_isOILSSolution`, `ordILSSuccessProb_le_detBILSSuccessProb`:
  Corollary 4 (`\label{c:POLBL}`) and invariance to tie-breaking and `\hat{x}`.
* `norm_upperCol_eq_norm_col`, `detBILSSuccessProb_le_half_one_add_phiSigma_of_ne`,
  `detBILSSuccessProb_le_half_one_add_phiSigma_col`,
  `detBILSSuccessProb_le_half_one_add_phiSigma_min_col`,
  `detBILSSuccessProb_le_half_one_add_phiSigma_min_upperCol`,
  `ordILSSuccessProb_le_half_one_add_phiSigma_min_col`: Theorem 6 (`\label{t:PBLDUB}`).
* `randBILSSuccessProb_eq_sum_detBILSSuccessProb`, `randBILSSuccessProb_eq_of_isBILSSolution`,
  `ordILSSuccessProb_le_randBILSSuccessProb`: Theorem 7 (`\label{t:PBLR}`), tie-breaking
  invariance, and Corollary 5 (`\label{c:POLBLR}`).
* `randDetectorSuccessProb_le_randBILSSuccessProb`,
  `randBoxBabaiSuccessProb_le_randBILSSuccessProb`,
  `randBoxRoundingSuccessProb_le_randBILSSuccessProb`: MAP optimality of BILS (`\eqref{e:PBBBL}`).
* `ordBabaiSuccessProb_le_measureReal_oilsVoronoiRegion`,
  `ordBabaiSuccessProb_le_ordILSSuccessProb`,
  `detBoxBabaiSuccessProb_le_detBILSSuccessProb_of_interior`: Theorem 10 (`\label{t:BBBL1}`).

## Source correspondence

* Section II-D (Theorems 5–7, Corollaries 4–5), Section III-B (Theorem 10), Appendices B–C.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real Matrix
open scoped Topology ENNReal NNReal
namespace Papers.arxiv_2108_00492

/-! ### 1. Linear functionals of isotropic Gaussian noise -/
private theorem hasLaw_finsetSum_mul_gaussianVecMeasure {n : ℕ} (w : Fin n → ℝ) (σ : ℝ) (s : Finset
    (Fin n)) : HasLaw (fun ξ : Fin n → ℝ => ∑ i ∈ s, w i * ξ i) (gaussianReal 0 ⟨σ ^ 2 * ∑ i ∈ s, w
    i ^ 2, mul_nonneg (sq_nonneg σ) (Finset.sum_nonneg fun i _ => sq_nonneg (w i))⟩)
    (gaussianVecMeasure n σ) := by
  let v₀ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hindep : iIndepFun (fun (i : Fin n) (ξ : Fin n → ℝ) => w i * ξ i) (gaussianVecMeasure n σ) :=
    by
    rw [gaussianVecMeasure_def]
    exact iIndepFun_pi (μ := fun _ : Fin n => gaussianReal 0 v₀) (X := fun i (t : ℝ) => w i * t) fun
      i => (measurable_const.mul measurable_id).aemeasurable
  have hcoord : ∀ i : Fin n, HasLaw (fun ξ : Fin n → ℝ => w i * ξ i) (gaussianReal 0 ⟨σ ^ 2 * w i ^
    2, mul_nonneg (sq_nonneg σ) (sq_nonneg (w i))⟩)
      (gaussianVecMeasure n σ) := fun i => by
    have heval : HasLaw (fun ξ : Fin n → ℝ => ξ i) (gaussianReal 0 v₀) (gaussianVecMeasure n σ) :=
      by
      rw [gaussianVecMeasure_def]
      exact (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 v₀) i).hasLaw
    have hmul := gaussianReal_const_mul heval (w i)
    have hlaw_eq : gaussianReal (w i * 0) (NNReal.mk (w i ^ 2) (sq_nonneg _) * v₀) = gaussianReal 0
      ⟨σ ^ 2 * w i ^ 2, mul_nonneg (sq_nonneg σ) (sq_nonneg (w i))⟩ := by
      congr 1; · ring
      · apply Subtype.ext; change w i ^ 2 * σ ^ 2 = σ ^ 2 * w i ^ 2; ring
    rwa [hlaw_eq] at hmul
  induction s using Finset.induction with
  | empty =>
    refine ⟨aemeasurable_const, ?_⟩
    simp only [Finset.sum_empty, mul_zero, Measure.map_const, measure_univ, one_smul]
    exact (gaussianReal_zero_var 0).symm
  | insert i s hi ih =>
    have hind_pair : IndepFun (fun ξ : Fin n → ℝ => w i * ξ i) (fun ξ : Fin n → ℝ => ∑ j ∈ s, w j *
      ξ j) (gaussianVecMeasure n σ) := by
      convert (hindep.indepFun_finsetSum_of_notMem (fun j => measurable_const.mul
        (measurable_pi_apply j)) hi).symm with ξ; simp
    have hmap := gaussianReal_add_gaussianReal_of_indepFun hind_pair (hcoord i) ih
    have hfun : (fun ξ : Fin n → ℝ => ∑ j ∈ insert i s, w j * ξ j) = ((fun ξ : Fin n → ℝ => w i * ξ
      i) + (fun ξ : Fin n → ℝ => ∑ j ∈ s, w j * ξ j)) := by ext ξ; simp [Finset.sum_insert hi]
    rw [hfun]; refine ⟨(hcoord i).aemeasurable.add ih.aemeasurable, ?_⟩; rw [hmap]
    congr 1; · ring
    · apply Subtype.ext
      change σ ^ 2 * w i ^ 2 + σ ^ 2 * ∑ j ∈ s, w j ^ 2 = σ ^ 2 * ∑ j ∈ insert i s, w j ^ 2
      rw [Finset.sum_insert hi]; ring
/-- Linear functional `ξ ↦ w ⬝ᵥ ξ` has law `\mathcal{N}(0, \sigma^2 \|w\|_2^2)`. -/
theorem hasLaw_dotProduct_gaussianVecMeasure {n : ℕ} (w : Fin n → ℝ) (σ : ℝ) : HasLaw (fun ξ : Fin n
    → ℝ => w ⬝ᵥ ξ) (gaussianReal 0 ⟨σ ^ 2 * ‖WithLp.toLp 2 w‖ ^ 2, by positivity⟩)
    (gaussianVecMeasure n σ) := by
  have h := hasLaw_finsetSum_mul_gaussianVecMeasure w σ Finset.univ
  have hnorm : ∑ i : Fin n, w i ^ 2 = ‖WithLp.toLp 2 w‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs]
  have hvar : (⟨σ ^ 2 * ∑ i : Fin n, w i ^ 2, mul_nonneg (sq_nonneg σ) (Finset.sum_nonneg fun i _ =>
    sq_nonneg (w i))⟩ : ℝ≥0) = ⟨σ ^ 2 * ‖WithLp.toLp 2 w‖ ^ 2, by positivity⟩ := by
    apply Subtype.ext; change σ ^ 2 * ∑ i : Fin n, w i ^ 2 = σ ^ 2 * ‖WithLp.toLp 2 w‖ ^ 2
    rw [hnorm]
  rwa [hvar] at h
/-- Nondegenerate hyperplane `{ξ | w ⬝ᵥ ξ = c}` (`w ≠ 0`) has Gaussian measure zero (`0 < σ`). -/
theorem gaussianVecMeasure_hyperplane_eq_zero {n : ℕ} {w : Fin n → ℝ} {σ : ℝ} (hσ : 0 < σ) (hw : w ≠
    0) (c : ℝ) : gaussianVecMeasure n σ {ξ : Fin n → ℝ | w ⬝ᵥ ξ = c} = 0 := by
  have hlaw := hasLaw_dotProduct_gaussianVecMeasure w σ
  have hw_pos : 0 < ‖WithLp.toLp 2 w‖ := norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr hw)
  have hv_ne : (⟨σ ^ 2 * ‖WithLp.toLp 2 w‖ ^ 2, by positivity⟩ : ℝ≥0) ≠ 0 := fun h =>
    (mul_pos (sq_pos_of_pos hσ) (sq_pos_of_pos hw_pos)).ne' (congrArg NNReal.toReal h)
  have : NullSingletonClass (gaussianReal 0 ⟨σ ^ 2 * ‖WithLp.toLp 2 w‖ ^ 2, by positivity⟩) :=
    nullSingletonClass_gaussianReal hv_ne
  change gaussianVecMeasure n σ ((fun ξ : Fin n → ℝ => w ⬝ᵥ ξ) ⁻¹' {c}) = 0
  rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton c),
    hlaw.map_eq, measure_singleton]
/-- Half-space `{ξ | 2 (w ⬝ᵥ ξ) ≤ ‖w‖₂²}` (`w ≠ 0`) has mass `(1 + \phi_\sigma(\|w\|_2)) / 2`. -/
theorem gaussianVecMeasure_real_halfspace_eq {n : ℕ} {w : Fin n → ℝ} {σ : ℝ} (hσ : 0 < σ) (hw : w ≠
    0) : (gaussianVecMeasure n σ).real {ξ : Fin n → ℝ | 2 * (w ⬝ᵥ ξ) ≤ ‖WithLp.toLp 2 w‖ ^ 2} = (1 +
    phiSigma σ ‖WithLp.toLp 2 w‖) / 2 := by
  set r : ℝ := ‖WithLp.toLp 2 w‖
  have hr : 0 < r := norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr hw)
  have hlaw := gaussianReal_const_mul (hasLaw_dotProduct_gaussianVecMeasure w σ) r⁻¹
  have hlaw_eq : gaussianReal (r⁻¹ * 0) (NNReal.mk (r⁻¹ ^ 2) (sq_nonneg _) * ⟨σ ^ 2 * r ^ 2, by
    positivity⟩) = gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
    congr 1; · ring
    · apply Subtype.ext; change r⁻¹ ^ 2 * (σ ^ 2 * r ^ 2) = σ ^ 2
      have hrne : r ≠ 0 := hr.ne'; field_simp
  rw [hlaw_eq] at hlaw
  have hset : {ξ : Fin n → ℝ | 2 * (w ⬝ᵥ ξ) ≤ r ^ 2} = (fun ξ : Fin n → ℝ => r⁻¹ * (w ⬝ᵥ ξ)) ⁻¹'
    Set.Iic (r / 2) := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, inv_mul_le_iff₀ hr]
    constructor <;> intro h <;> linarith
  rw [hset, measureReal_def, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
    measurableSet_Iic, hlaw.map_eq, ← measureReal_def, gaussianReal_real_Iic_half hσ r]
/-! ### 2. Existence of a canonical measurable BILS selector -/
private theorem measurable_qrBilsObjective_comp {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) {g : (Fin n →
    ℝ) → (Fin n → ℤ)} (hg : Measurable g) : Measurable fun ytilde : Fin n → ℝ => qrBilsObjective R
    ytilde (g ytilde) := by
  have hvec : Measurable fun ytilde : Fin n → ℝ => WithLp.toLp 2 (ytilde - R *ᵥ intVecToReal (g
    ytilde)) := (WithLp.measurable_toLp 2 _).comp (measurable_id.sub ((Measurable.of_discrete (f :=
    fun x : Fin n → ℤ => R *ᵥ intVecToReal x)).comp hg))
  have hfn : (fun ytilde : Fin n → ℝ => qrBilsObjective R ytilde (g ytilde)) = fun ytilde : Fin n →
    ℝ => ‖WithLp.toLp 2 (ytilde - R *ᵥ intVecToReal (g ytilde))‖ ^ 2 := by
    ext ytilde; exact qrBilsObjective_def R ytilde (g ytilde)
  rw [hfn]; exact (continuous_pow 2).measurable.comp (continuous_norm.measurable.comp hvec)
private def selectMinList {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (default : Fin n → ℤ) :
    List (Fin n → ℤ) → (Fin n → ℝ) → (Fin n → ℤ)
  | [], _ => default
  | x :: xs, ytilde =>
    let best := selectMinList R default xs ytilde
    if qrBilsObjective R ytilde x ≤ qrBilsObjective R ytilde best then x else best
private theorem measurable_selectMinList {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (default : Fin n → ℤ) : ∀ L : List (Fin n → ℤ), Measurable (selectMinList R default L)
  | [] => measurable_const
  | _ :: xs =>
    let ih := measurable_selectMinList R default xs
    Measurable.ite (measurableSet_le (measurable_qrBilsObjective_comp R measurable_const)
      (measurable_qrBilsObjective_comp R ih)) measurable_const ih
private theorem selectMinList_mem {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    {default : Fin n → ℤ} {s : Set (Fin n → ℤ)} (hdef : default ∈ s) :
    ∀ {L : List (Fin n → ℤ)}, (∀ x ∈ L, x ∈ s) → ∀ ytilde : Fin n → ℝ, selectMinList R default L
      ytilde ∈ s
  | [], _, _ => hdef
  | x :: _, hL, ytilde => by
    dsimp [selectMinList]; split_ifs
    · exact hL x List.mem_cons_self
    · exact selectMinList_mem R hdef (fun y hy => hL y (List.mem_cons_of_mem x hy)) ytilde
private theorem qrBilsObjective_selectMinList_le {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (default : Fin n → ℤ) (ytilde : Fin n → ℝ) : ∀ {L : List (Fin n → ℤ)} {x : Fin n → ℤ}, x ∈ L →
      qrBilsObjective R ytilde (selectMinList R default L ytilde) ≤ qrBilsObjective R ytilde x
  | [], _, hx => nomatch hx
  | y :: ys, x, hx => by
    have h1 : qrBilsObjective R ytilde (selectMinList R default (y :: ys) ytilde) ≤
        qrBilsObjective R ytilde y := by dsimp [selectMinList]; split_ifs with h <;> linarith
    have h2 : qrBilsObjective R ytilde (selectMinList R default (y :: ys) ytilde) ≤ qrBilsObjective
      R ytilde (selectMinList R default ys ytilde) := by
      dsimp [selectMinList]; split_ifs with h <;> linarith
    rcases List.mem_cons.mp hx with rfl | hm
    · exact h1
    · exact h2.trans (qrBilsObjective_selectMinList_le R default ytilde hm)
/-- Existence of a measurable BILS solution selector `x^{BL}` on `bilsBox ℓ u`. -/
theorem exists_isBILSSolution {n : ℕ} {ℓ u : Fin n → ℤ} (hlu : ∀ i, ℓ i ≤ u i) (R : Matrix (Fin n)
    (Fin n) ℝ) : ∃ xBL : (Fin n → ℝ) → (Fin n → ℤ), IsBILSSolution ℓ u R xBL := by
  refine ⟨selectMinList R ℓ (bilsFinbox ℓ u).toList, ?_⟩; rw [isBILSSolution_def]
  have hℓ : ℓ ∈ bilsBox ℓ u := mem_bilsBox_iff.mpr fun i => ⟨le_rfl, hlu i⟩
  refine ⟨measurable_selectMinList R ℓ (bilsFinbox ℓ u).toList, fun ytilde => ⟨?_, ?_⟩⟩
  · refine selectMinList_mem R hℓ (fun x hx => ?_) ytilde
    rwa [Finset.mem_toList, mem_bilsFinbox_iff, ← mem_bilsBox_iff] at hx
  · intro x hx; apply qrBilsObjective_selectMinList_le R ℓ ytilde
    rwa [Finset.mem_toList, mem_bilsFinbox_iff, ← mem_bilsBox_iff]
/-! ### 3. Voronoi regions, tie boundaries, and Section II-D BILS theorems -/
/-- The BILS Voronoi region `\mathcal{S}^{\mathrm{BL}}(\hat{x})` from `\eqref{e:S}`. -/
def bilsVoronoiRegion {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ)
    (xhat : Fin n → ℤ) : Set (Fin n → ℝ) := {ξ : Fin n → ℝ | ∀ x ∈ bilsBox ℓ u,
    2 * ((intVecToReal x - intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ ξ)) ≤ ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x -
      intVecToReal xhat))‖ ^ 2}
theorem bilsVoronoiRegion_def {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ) (xhat : Fin n
    → ℤ) : bilsVoronoiRegion ℓ u R xhat = {ξ : Fin n → ℝ | ∀ x ∈ bilsBox ℓ u, 2 * ((intVecToReal x -
    intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ ξ)) ≤ ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x - intVecToReal xhat))‖ ^
    2} := rfl
@[simp, grind =] theorem mem_bilsVoronoiRegion_iff {n : ℕ} {ℓ u : Fin n → ℤ} {R : Matrix (Fin n)
    (Fin n) ℝ} {xhat : Fin n → ℤ} {ξ : Fin n → ℝ} : ξ ∈ bilsVoronoiRegion ℓ u R xhat ↔ ∀ x ∈ bilsBox
    ℓ u, 2 * ((intVecToReal x - intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ ξ)) ≤ ‖WithLp.toLp 2 (R *ᵥ
    (intVecToReal x - intVecToReal xhat))‖ ^ 2 := Iff.rfl
private theorem measurable_two_mul_dotProduct_transpose_mulVec {n : ℕ} (R : Matrix (Fin n) (Fin n)
    ℝ) (v : Fin n → ℝ) : Measurable fun ξ : Fin n → ℝ => 2 * (v ⬝ᵥ (Rᵀ *ᵥ ξ)) := by
  have h : (fun ξ : Fin n → ℝ => 2 * (v ⬝ᵥ (Rᵀ *ᵥ ξ))) = fun ξ : Fin n → ℝ => 2 * ∑ i : Fin n, (R *ᵥ
    v) i * ξ i := by ext ξ; rw [dotProduct_mulVec, vecMul_transpose, dotProduct]
  rw [h]; exact measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_const.mul
    (measurable_pi_apply i))
/-- The BILS Voronoi region `bilsVoronoiRegion ℓ u R xhat` is measurable. -/
theorem measurableSet_bilsVoronoiRegion {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ)
    (xhat : Fin n → ℤ) : MeasurableSet (bilsVoronoiRegion ℓ u R xhat) := by
  have h : bilsVoronoiRegion ℓ u R xhat = ⋂ x ∈ bilsBox ℓ u, {ξ : Fin n → ℝ | 2 * ((intVecToReal x -
    intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ ξ)) ≤ ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x - intVecToReal xhat))‖ ^
    2} := by ext ξ; simp [bilsVoronoiRegion_def]
  rw [h]; exact (bilsBox_finite ℓ u).measurableSet_biInter fun x _ => measurableSet_le
    (measurable_two_mul_dotProduct_transpose_mulVec R _) measurable_const
/-- The OILS Voronoi region `\mathcal{S}^{OL}(\hat{x})` from Corollary 4 (`\label{c:POLBL}`). -/
def oilsVoronoiRegion {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (xhat : Fin n → ℤ) : Set (Fin n → ℝ) :=
  {ξ : Fin n → ℝ | ∀ x : Fin n → ℤ, 2 * ((intVecToReal x - intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ ξ)) ≤
    ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x - intVecToReal xhat))‖ ^ 2}
theorem oilsVoronoiRegion_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (xhat : Fin n → ℤ) :
    oilsVoronoiRegion R xhat = {ξ : Fin n → ℝ | ∀ x : Fin n → ℤ, 2 * ((intVecToReal x - intVecToReal
    xhat) ⬝ᵥ (Rᵀ *ᵥ ξ)) ≤ ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x - intVecToReal xhat))‖ ^ 2} := rfl
@[simp, grind =] theorem mem_oilsVoronoiRegion_iff {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} {xhat :
    Fin n → ℤ} {ξ : Fin n → ℝ} : ξ ∈ oilsVoronoiRegion R xhat ↔ ∀ x : Fin n → ℤ, 2 * ((intVecToReal
    x - intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ ξ)) ≤ ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x - intVecToReal
    xhat))‖ ^ 2 := Iff.rfl
/-- The OILS Voronoi region `oilsVoronoiRegion R xhat` is independent of `\hat{x}`. -/
theorem oilsVoronoiRegion_eq_zero {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (xhat : Fin n → ℤ) :
    oilsVoronoiRegion R xhat = oilsVoronoiRegion R 0 := by
  ext ξ; simp only [mem_oilsVoronoiRegion_iff, intVecToReal_zero, sub_zero, ← intVecToReal_sub]
  exact ⟨fun h z => by simpa using h (z + xhat), fun h x => h (x - xhat)⟩
/-- Inclusion `\mathcal{S}^{OL}(\hat{x}) \subseteq \mathcal{S}^{BL}(\hat{x})` (Corollary 4). -/
theorem oilsVoronoiRegion_subset_bilsVoronoiRegion {n : ℕ} (ℓ u : Fin n → ℤ)
    (R : Matrix (Fin n) (Fin n) ℝ) (xhat : Fin n → ℤ) :
    oilsVoronoiRegion R xhat ⊆ bilsVoronoiRegion ℓ u R xhat := fun _ hξ x _ => hξ x
/-- The OILS Voronoi region `oilsVoronoiRegion R xhat` is measurable. -/
theorem measurableSet_oilsVoronoiRegion {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (xhat : Fin n → ℤ) :
    MeasurableSet (oilsVoronoiRegion R xhat) := by
  have h : oilsVoronoiRegion R xhat = ⋂ x : Fin n → ℤ, {ξ : Fin n → ℝ | 2 * ((intVecToReal x -
    intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ ξ)) ≤ ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x - intVecToReal xhat))‖ ^
    2} := by ext ξ; simp [oilsVoronoiRegion_def]
  rw [h]; exact MeasurableSet.iInter fun x => measurableSet_le
    (measurable_two_mul_dotProduct_transpose_mulVec R _) measurable_const
/-- The BILS tie-boundary hyperplane union `\mathcal{S}_3` from Appendix B (`\eqref{e:S3}`). -/
def bilsBoundaryTieSet {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ)
    (xhat : Fin n → ℤ) : Set (Fin n → ℝ) := {ξ : Fin n → ℝ | ∃ x ∈ bilsBox ℓ u, x ≠ xhat ∧
    2 * ((intVecToReal x - intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ ξ)) = ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x -
      intVecToReal xhat))‖ ^ 2}
theorem bilsBoundaryTieSet_def {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ) (xhat : Fin
    n → ℤ) : bilsBoundaryTieSet ℓ u R xhat = {ξ : Fin n → ℝ | ∃ x ∈ bilsBox ℓ u, x ≠ xhat ∧ 2 *
    ((intVecToReal x - intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ ξ)) = ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x -
    intVecToReal xhat))‖ ^ 2} := rfl
@[simp, grind =] theorem mem_bilsBoundaryTieSet_iff {n : ℕ} {ℓ u : Fin n → ℤ} {R : Matrix (Fin n)
    (Fin n) ℝ} {xhat : Fin n → ℤ} {ξ : Fin n → ℝ} : ξ ∈ bilsBoundaryTieSet ℓ u R xhat ↔ ∃ x ∈
    bilsBox ℓ u, x ≠ xhat ∧ 2 * ((intVecToReal x - intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ ξ)) = ‖WithLp.toLp 2
    (R *ᵥ (intVecToReal x - intVecToReal xhat))‖ ^ 2 := Iff.rfl
private theorem qrBilsObjective_model_sub_eq {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (xhat x : Fin n
    → ℤ) (ξ : Fin n → ℝ) : qrBilsObjective R (R *ᵥ intVecToReal xhat + ξ) x - qrBilsObjective R (R
    *ᵥ intVecToReal xhat + ξ) xhat = ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x - intVecToReal xhat))‖ ^ 2
    - 2 * ((intVecToReal x - intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ ξ)) := by
  have hnorm : ∀ u : Fin n → ℝ, ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := fun u => by
    rw [PiLp.norm_sq_eq_of_L2, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq]
  rw [qrBilsObjective_def, qrBilsObjective_def, add_sub_cancel_left]
  set w : Fin n → ℝ := R *ᵥ (intVecToReal x - intVecToReal xhat)
  have hdiff : R *ᵥ intVecToReal xhat + ξ - R *ᵥ intVecToReal x = ξ - w := by
    dsimp [w]; rw [mulVec_sub]; abel
  have hwξ : (intVecToReal x - intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ ξ) = w ⬝ᵥ ξ := by
    dsimp [w]; rw [dotProduct_mulVec, vecMul_transpose]
  rw [hdiff, hnorm (ξ - w), hnorm ξ, hnorm w, hwξ, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_comm ξ w]
  ring
/-- Appendix B least-squares comparison identity (`\label{ss:pfPBLD}`). -/
theorem qrBilsObjective_model_le_iff {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (xhat x : Fin n → ℤ) (ξ
    : Fin n → ℝ) : qrBilsObjective R (R *ᵥ intVecToReal xhat + ξ) xhat ≤ qrBilsObjective R (R *ᵥ
    intVecToReal xhat + ξ) x ↔ 2 * ((intVecToReal x - intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ ξ)) ≤
    ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x - intVecToReal xhat))‖ ^ 2 := by
  rw [← sub_nonneg, qrBilsObjective_model_sub_eq, sub_nonneg]
private theorem qrBilsObjective_model_eq_iff {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (xhat x : Fin n
    → ℤ) (ξ : Fin n → ℝ) : qrBilsObjective R (R *ᵥ intVecToReal xhat + ξ) xhat = qrBilsObjective R
    (R *ᵥ intVecToReal xhat + ξ) x ↔ 2 * ((intVecToReal x - intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ ξ)) =
    ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x - intVecToReal xhat))‖ ^ 2 := by
  rw [eq_comm, ← sub_eq_zero, qrBilsObjective_model_sub_eq, sub_eq_zero, eq_comm]
/-- First inclusion of `\eqref{e:BLvconstraint}` in Appendix B (`\label{ss:pfPBLD}`). -/
theorem bilsVoronoiRegion_sdiff_subset_success {n : ℕ} {ℓ u : Fin n → ℤ} {R : Matrix (Fin n) (Fin n)
    ℝ} {xBL : (Fin n → ℝ) → (Fin n → ℤ)} (hBL : IsBILSSolution ℓ u R xBL) {xhat : Fin n → ℤ} (hxhat
    : xhat ∈ bilsBox ℓ u) : bilsVoronoiRegion ℓ u R xhat \ bilsBoundaryTieSet ℓ u R xhat ⊆ {ξ : Fin
    n → ℝ | xBL (R *ᵥ intVecToReal xhat + ξ) = xhat} := by
  rintro ξ ⟨hS₂, hS₃⟩; simp only [Set.mem_ofPred_eq]; set x := xBL (R *ᵥ intVecToReal xhat + ξ)
  obtain ⟨hx_mem, hx_min⟩ := (isBILSSolution_def ℓ u R xBL |>.mp hBL).2 (R *ᵥ intVecToReal xhat + ξ)
  have hle₁ := (qrBilsObjective_model_le_iff R xhat x ξ).mpr (hS₂ x hx_mem)
  have htie := (qrBilsObjective_model_eq_iff R xhat x ξ).mp (le_antisymm hle₁ (hx_min xhat hxhat))
  by_contra hne; exact hS₃ ⟨x, hx_mem, hne, htie⟩
/-- Second inclusion of `\eqref{e:BLvconstraint}` in Appendix B (`\label{ss:pfPBLD}`). -/
theorem success_subset_bilsVoronoiRegion {n : ℕ} {ℓ u : Fin n → ℤ} {R : Matrix (Fin n) (Fin n) ℝ}
    {xBL : (Fin n → ℝ) → (Fin n → ℤ)} (hBL : IsBILSSolution ℓ u R xBL) (xhat : Fin n → ℤ) : {ξ : Fin
    n → ℝ | xBL (R *ᵥ intVecToReal xhat + ξ) = xhat} ⊆ bilsVoronoiRegion ℓ u R xhat := by
  intro ξ hξ x hx; simp only [Set.mem_ofPred_eq] at hξ
  have hmin := ((isBILSSolution_def ℓ u R xBL |>.mp hBL).2 (R *ᵥ intVecToReal xhat + ξ)).2 x hx
  rw [hξ] at hmin; exact (qrBilsObjective_model_le_iff R xhat x ξ).mp hmin
private theorem mulVec_sub_intVecToReal_ne_zero {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsUnit R.det) {x xhat : Fin n → ℤ} (hne : x ≠ xhat) :
    R *ᵥ (intVecToReal x - intVecToReal xhat) ≠ 0 := fun hzero => by
  have hinv := congrArg (fun v : Fin n → ℝ => R⁻¹ *ᵥ v) hzero
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul R hR, one_mulVec, mulVec_zero, sub_eq_zero] at hinv
  exact hne (intVecToReal_injective hinv)
private theorem gaussianVecMeasure_tie_hyperplane_eq_zero {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR
    : IsUnit R.det) {σ : ℝ} (hσ : 0 < σ) {x xhat : Fin n → ℤ} (hne : x ≠ xhat) : gaussianVecMeasure
    n σ {ξ : Fin n → ℝ | 2 * ((intVecToReal x - intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ ξ)) = ‖WithLp.toLp 2 (R
    *ᵥ (intVecToReal x - intVecToReal xhat))‖ ^ 2} = 0 := by
  set w : Fin n → ℝ := R *ᵥ (intVecToReal x - intVecToReal xhat)
  have hw : (2 : ℝ) • w ≠ 0 := smul_ne_zero two_ne_zero (mulVec_sub_intVecToReal_ne_zero hR hne)
  have hset : {ξ : Fin n → ℝ | 2 * ((intVecToReal x - intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ ξ)) =
    ‖WithLp.toLp 2 w‖ ^ 2} = {ξ : Fin n → ℝ | ((2 : ℝ) • w) ⬝ᵥ ξ = ‖WithLp.toLp 2 w‖ ^ 2} := by
    ext ξ; simp only [Set.mem_ofPred_eq, smul_dotProduct, smul_eq_mul, dotProduct_mulVec,
      vecMul_transpose, w]
  rw [hset]; exact gaussianVecMeasure_hyperplane_eq_zero hσ hw _
private theorem gaussianVecMeasure_all_tie_hyperplanes_eq_zero {n : ℕ} {R : Matrix (Fin n) (Fin n)
    ℝ} (hR : IsUnit R.det) {σ : ℝ} (hσ : 0 < σ) (xhat : Fin n → ℤ) : gaussianVecMeasure n σ {ξ : Fin
    n → ℝ | ∃ x : Fin n → ℤ, x ≠ xhat ∧ 2 * ((intVecToReal x - intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ ξ)) =
    ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x - intVecToReal xhat))‖ ^ 2} = 0 := by
  have hset : {ξ : Fin n → ℝ | ∃ x : Fin n → ℤ, x ≠ xhat ∧ 2 * ((intVecToReal x - intVecToReal xhat)
    ⬝ᵥ (Rᵀ *ᵥ ξ)) = ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x - intVecToReal xhat))‖ ^ 2} = ⋃ x : Fin n →
    ℤ, ⋃ (_ : x ≠ xhat), {ξ : Fin n → ℝ | 2 * ((intVecToReal x - intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ ξ)) =
          ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x - intVecToReal xhat))‖ ^ 2} := by ext ξ; simp
  rw [hset]
  exact measure_iUnion_null fun x => measure_iUnion_null fun hne =>
    gaussianVecMeasure_tie_hyperplane_eq_zero hR hσ hne
/-- Equation `\eqref{e:PS2}` in Appendix B: `\Pr(\tilde{v} \in \mathcal{S}_3) = 0`. -/
theorem gaussianVecMeasure_bilsBoundaryTieSet_eq_zero {n : ℕ} (ℓ u : Fin n → ℤ) {R : Matrix (Fin n)
    (Fin n) ℝ} (hR : IsUnit R.det) {σ : ℝ} (hσ : 0 < σ) (xhat : Fin n → ℤ) : gaussianVecMeasure n σ
    (bilsBoundaryTieSet ℓ u R xhat) = 0 := by
  refine measure_mono_null (fun _ hξ => ?_) (gaussianVecMeasure_all_tie_hyperplanes_eq_zero hR hσ
    xhat)
  rcases hξ with ⟨x, _, hne, htie⟩; exact ⟨x, hne, htie⟩
/-- **Theorem 5** (`\label{t:PBLD}`, `\eqref{e:PV}`): `P_D^{BL}` as Voronoi Gaussian mass. -/
theorem detBILSSuccessProb_eq_measureReal {n : ℕ} {ℓ u : Fin n → ℤ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsUnit R.det) {σ : ℝ} (hσ : 0 < σ) {xBL : (Fin n → ℝ) → (Fin n → ℤ)} (hBL : IsBILSSolution
    ℓ u R xBL) {xhat : Fin n → ℤ} (hxhat : xhat ∈ bilsBox ℓ u) : detBILSSuccessProb R σ xBL xhat =
    (gaussianVecMeasure n σ).real (bilsVoronoiRegion ℓ u R xhat) := by
  rw [detBILSSuccessProb_def, detDetectorSuccessProb_def, measureReal_def, measureReal_def]
  congr 1; apply le_antisymm (measure_mono (success_subset_bilsVoronoiRegion hBL xhat))
  calc
    gaussianVecMeasure n σ (bilsVoronoiRegion ℓ u R xhat) ≤ gaussianVecMeasure n σ
      (bilsVoronoiRegion ℓ u R xhat \ bilsBoundaryTieSet ℓ u R xhat) + gaussianVecMeasure n σ
      (bilsBoundaryTieSet ℓ u R xhat) := (measure_mono (Set.subset_sdiff_union _ _)).trans
      (measure_union_le _ _)
    _ = gaussianVecMeasure n σ (bilsVoronoiRegion ℓ u R xhat \ bilsBoundaryTieSet ℓ u R xhat) := by
      rw [gaussianVecMeasure_bilsBoundaryTieSet_eq_zero ℓ u hR hσ xhat, add_zero]
    _ ≤ gaussianVecMeasure n σ {v : Fin n → ℝ | xBL (R *ᵥ intVecToReal xhat + v) = xhat} :=
      measure_mono (bilsVoronoiRegion_sdiff_subset_success hBL hxhat)
/-- **Theorem 5** (`\label{t:PBLD}`, `\eqref{e:PBLD}`): Gaussian integral form of `P_D^{BL}`. -/
theorem detBILSSuccessProb_eq_integral {n : ℕ} {ℓ u : Fin n → ℤ} {R : Matrix (Fin n) (Fin n) ℝ} (hR
    : IsUnit R.det) {σ : ℝ} (hσ : 0 < σ) {xBL : (Fin n → ℝ) → (Fin n → ℤ)} (hBL : IsBILSSolution ℓ u
    R xBL) {xhat : Fin n → ℤ} (hxhat : xhat ∈ bilsBox ℓ u) : detBILSSuccessProb R σ xBL xhat =
    ((Real.sqrt (2 * Real.pi) * σ) ^ n)⁻¹ * ∫ ξ in bilsVoronoiRegion ℓ u R xhat, Real.exp
    (-‖WithLp.toLp 2 ξ‖ ^ 2 / (2 * σ ^ 2)) := by
  rw [detBILSSuccessProb_eq_measureReal hR hσ hBL hxhat, gaussianVecMeasure_real_eq_integral hσ]
/-- `P_D^{BL}(\hat{x})` is independent of tie-breaking among BILS minimizers (Appendix B). -/
theorem detBILSSuccessProb_eq_of_isBILSSolution {n : ℕ} {ℓ u : Fin n → ℤ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R.det) {σ : ℝ} (hσ : 0 < σ)
    {xBL₁ xBL₂ : (Fin n → ℝ) → (Fin n → ℤ)} (hBL₁ : IsBILSSolution ℓ u R xBL₁)
    (hBL₂ : IsBILSSolution ℓ u R xBL₂) {xhat : Fin n → ℤ} (hxhat : xhat ∈ bilsBox ℓ u) :
    detBILSSuccessProb R σ xBL₁ xhat = detBILSSuccessProb R σ xBL₂ xhat := by
  rw [detBILSSuccessProb_eq_measureReal hR hσ hBL₁ hxhat,
    detBILSSuccessProb_eq_measureReal hR hσ hBL₂ hxhat]
/-- **Corollary 4** (`\label{c:POLBL}`, measure form): `P^{OL}` as Gaussian Voronoi mass. -/
theorem ordILSSuccessProb_eq_measureReal {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R.det)
    {σ : ℝ} (hσ : 0 < σ) {xOL : (Fin n → ℝ) → (Fin n → ℤ)} (hOL : IsOILSSolution R xOL) (xhat : Fin
    n → ℤ) : ordILSSuccessProb R σ xOL xhat = (gaussianVecMeasure n σ).real (oilsVoronoiRegion R
    xhat) := by
  rw [ordILSSuccessProb_def, detDetectorSuccessProb_def, measureReal_def, measureReal_def]; congr 1
  let T : Set (Fin n → ℝ) := {ξ : Fin n → ℝ | ∃ x : Fin n → ℤ, x ≠ xhat ∧ 2 * ((intVecToReal x -
    intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ ξ)) = ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x - intVecToReal xhat))‖ ^
    2}
  have hsub₁ : {v : Fin n → ℝ | xOL (R *ᵥ intVecToReal xhat + v) = xhat} ⊆
      oilsVoronoiRegion R xhat := fun ξ hξ x => by
    simp only [Set.mem_ofPred_eq] at hξ
    have hmin := (isOILSSolution_def R xOL |>.mp hOL).2 (R *ᵥ intVecToReal xhat + ξ) x
    rw [hξ] at hmin; exact (qrBilsObjective_model_le_iff R xhat x ξ).mp hmin
  have hsub₂ : oilsVoronoiRegion R xhat \ T ⊆ {v : Fin n → ℝ | xOL (R *ᵥ intVecToReal xhat + v) =
    xhat} := by
    rintro ξ ⟨hS₂, hT⟩; simp only [Set.mem_ofPred_eq]; set x := xOL (R *ᵥ intVecToReal xhat + ξ)
    have hle₁ := (qrBilsObjective_model_le_iff R xhat x ξ).mpr (hS₂ x)
    have hle₂ := (isOILSSolution_def R xOL |>.mp hOL).2 (R *ᵥ intVecToReal xhat + ξ) xhat
    have htie := (qrBilsObjective_model_eq_iff R xhat x ξ).mp (le_antisymm hle₁ hle₂)
    by_contra hne; exact hT ⟨x, hne, htie⟩
  apply le_antisymm (measure_mono hsub₁)
  calc
    gaussianVecMeasure n σ (oilsVoronoiRegion R xhat) ≤ gaussianVecMeasure n σ (oilsVoronoiRegion R
      xhat \ T) + gaussianVecMeasure n σ T := (measure_mono (Set.subset_sdiff_union _ _)).trans
      (measure_union_le _ _)
    _ = gaussianVecMeasure n σ (oilsVoronoiRegion R xhat \ T) := by
      rw [gaussianVecMeasure_all_tie_hyperplanes_eq_zero hR hσ xhat, add_zero]
    _ ≤ gaussianVecMeasure n σ {v : Fin n → ℝ | xOL (R *ᵥ intVecToReal xhat + v) = xhat} :=
      measure_mono hsub₂
/-- **Corollary 4** (`\label{c:POLBL}`, integral form): Gaussian integral form of `P^{OL}`. -/
theorem ordILSSuccessProb_eq_integral {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R.det) {σ
    : ℝ} (hσ : 0 < σ) {xOL : (Fin n → ℝ) → (Fin n → ℤ)} (hOL : IsOILSSolution R xOL) (xhat : Fin n →
    ℤ) : ordILSSuccessProb R σ xOL xhat = ((Real.sqrt (2 * Real.pi) * σ) ^ n)⁻¹ * ∫ ξ in
    oilsVoronoiRegion R xhat, Real.exp (-‖WithLp.toLp 2 ξ‖ ^ 2 / (2 * σ ^ 2)) := by
  rw [ordILSSuccessProb_eq_measureReal hR hσ hOL xhat, gaussianVecMeasure_real_eq_integral hσ]
/-- `P^{OL}` is independent of both tie-breaking among OILS minimizers and the true vector
`\hat{x} \in \mathbb{Z}^n` (Corollary 4). -/
theorem ordILSSuccessProb_eq_of_isOILSSolution {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsUnit R.det) {σ : ℝ} (hσ : 0 < σ) {xOL₁ xOL₂ : (Fin n → ℝ) → (Fin n → ℤ)}
    (hOL₁ : IsOILSSolution R xOL₁) (hOL₂ : IsOILSSolution R xOL₂) (xhat₁ xhat₂ : Fin n → ℤ) :
    ordILSSuccessProb R σ xOL₁ xhat₁ = ordILSSuccessProb R σ xOL₂ xhat₂ := by
  rw [ordILSSuccessProb_eq_measureReal hR hσ hOL₁ xhat₁,
    ordILSSuccessProb_eq_measureReal hR hσ hOL₂ xhat₂,
    oilsVoronoiRegion_eq_zero R xhat₁, oilsVoronoiRegion_eq_zero R xhat₂]
/-- **Corollary 4** (`\label{c:POLBL}`): `P^{OL} \le P_D^{BL}(\hat{x})`. -/
theorem ordILSSuccessProb_le_detBILSSuccessProb {n : ℕ} {ℓ u : Fin n → ℤ} {R : Matrix (Fin n) (Fin
    n) ℝ} (hR : IsUnit R.det) {σ : ℝ} (hσ : 0 < σ) {xOL xBL : (Fin n → ℝ) → (Fin n → ℤ)} (hOL :
    IsOILSSolution R xOL) (hBL : IsBILSSolution ℓ u R xBL) {xhat : Fin n → ℤ} (hxhat : xhat ∈
    bilsBox ℓ u) : ordILSSuccessProb R σ xOL xhat ≤ detBILSSuccessProb R σ xBL xhat := by
  rw [ordILSSuccessProb_eq_measureReal hR hσ hOL xhat, detBILSSuccessProb_eq_measureReal hR hσ hBL
    hxhat]
  exact measureReal_mono (oilsVoronoiRegion_subset_bilsVoronoiRegion ℓ u R xhat)
/-- **Theorem 6, part 1** (`\label{t:PBLDUB}`, `\eqref{e:PBLDUB1}`): pairwise upper bound. -/
theorem detBILSSuccessProb_le_half_one_add_phiSigma_of_ne {n : ℕ} {ℓ u : Fin n → ℤ} {R : Matrix (Fin
    n) (Fin n) ℝ} (hR : IsUnit R.det) {σ : ℝ} (hσ : 0 < σ) {xBL : (Fin n → ℝ) → (Fin n → ℤ)} (hBL :
    IsBILSSolution ℓ u R xBL) {xhat x : Fin n → ℤ} (hxhat : xhat ∈ bilsBox ℓ u) (hx : x ∈ bilsBox ℓ
    u) (hne : x ≠ xhat) : detBILSSuccessProb R σ xBL xhat ≤ (1 + phiSigma σ ‖WithLp.toLp 2 (R *ᵥ
    (intVecToReal x - intVecToReal xhat))‖) / 2 := by
  set w : Fin n → ℝ := R *ᵥ (intVecToReal x - intVecToReal xhat)
  have hw : w ≠ 0 := mulVec_sub_intVecToReal_ne_zero hR hne
  rw [detBILSSuccessProb_eq_measureReal hR hσ hBL hxhat, ← gaussianVecMeasure_real_halfspace_eq hσ
    hw]
  refine measureReal_mono fun ξ hξ => ?_
  have h := hξ x hx; rw [dotProduct_mulVec, vecMul_transpose] at h; exact h
/-- Columnwise upper bound in **Theorem 6** (`\label{t:PBLDUB}`). -/
theorem detBILSSuccessProb_le_half_one_add_phiSigma_col {n : ℕ} {ℓ u : Fin n → ℤ} (hlu : ∀ i, ℓ i <
    u i) {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R.det) {σ : ℝ} (hσ : 0 < σ) {xBL : (Fin n → ℝ)
    → (Fin n → ℤ)} (hBL : IsBILSSolution ℓ u R xBL) {xhat : Fin n → ℤ} (hxhat : xhat ∈ bilsBox ℓ u)
    (i : Fin n) : detBILSSuccessProb R σ xBL xhat ≤ (1 + phiSigma σ ‖WithLp.toLp 2 (fun k => R k
    i)‖) / 2 := by
  classical
  have hx_box := mem_bilsBox_iff.mp hxhat
  by_cases hlt : xhat i < u i
  · let x : Fin n → ℤ := xhat + Pi.single i 1
    have hx_mem : x ∈ bilsBox ℓ u := mem_bilsBox_iff.mpr fun j => by
      by_cases hji : j = i
      · subst hji; simp only [x, Pi.add_apply, Pi.single_eq_same]; have := hx_box j; omega
      · simp only [x, Pi.add_apply, Pi.single_eq_of_ne hji, add_zero]; exact hx_box j
    have hne : x ≠ xhat := fun h => by
      have := congrFun h i; simp only [x, Pi.add_apply, Pi.single_eq_same] at this; omega
    have hcol : R *ᵥ (intVecToReal x - intVecToReal xhat) = fun k => R k i := by
      rw [← intVecToReal_sub, show x - xhat = Pi.single i 1 from add_sub_cancel_left xhat _]
      ext k; simp [mulVec, dotProduct, Pi.single_apply]
    simpa [hcol] using detBILSSuccessProb_le_half_one_add_phiSigma_of_ne hR hσ hBL hxhat hx_mem hne
  · let x : Fin n → ℤ := xhat - Pi.single i 1
    have hx_mem : x ∈ bilsBox ℓ u := mem_bilsBox_iff.mpr fun j => by
      by_cases hji : j = i
      · subst hji; simp only [x, Pi.sub_apply, Pi.single_eq_same]
        have := hx_box j; have := hlu j; omega
      · simp only [x, Pi.sub_apply, Pi.single_eq_of_ne hji, sub_zero]; exact hx_box j
    have hne : x ≠ xhat := fun h => by
      have := congrFun h i; simp only [x, Pi.sub_apply, Pi.single_eq_same] at this; omega
    have hcol : WithLp.toLp 2 (R *ᵥ (intVecToReal x - intVecToReal xhat)) = -WithLp.toLp 2 (fun k =>
      R k i) := by
      rw [← intVecToReal_sub, show x - xhat = -Pi.single i 1 from sub_sub_cancel_left xhat _]
      ext k; simp [mulVec, dotProduct, Pi.single_apply]
    have hbound := detBILSSuccessProb_le_half_one_add_phiSigma_of_ne hR hσ hBL hxhat hx_mem hne
    rwa [hcol, norm_neg] at hbound
/-- For upper triangular `R`, the Euclidean norm of the truncated upper column `R_{1:i,i}` equals
the full column norm `‖R e_i‖₂` (`\eqref{e:PBLDUB}`). -/
theorem norm_upperCol_eq_norm_col {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.BlockTriangular id) (i : Fin n) :
    ‖WithLp.toLp 2 (fun k : Fin (i.1 + 1) =>
        R ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_of_lt i.2)⟩ i)‖ =
      ‖WithLp.toLp 2 (fun k : Fin n => R k i)‖ := by
  have hsq : ‖WithLp.toLp 2 (fun k : Fin (i.1 + 1) =>
        R ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_of_lt i.2)⟩ i)‖ ^ 2 =
      ‖WithLp.toLp 2 (fun k : Fin n => R k i)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => k.1 ≤ i.1)]
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬k.1 ≤ i.1), R k i ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hlt : i < k := Nat.lt_of_not_ge (Finset.mem_filter.mp hk).2
        rw [hR hlt, zero_pow two_ne_zero]
    rw [hzero, add_zero]
    refine Finset.sum_bij
      (fun (k : Fin (i.1 + 1)) _ => ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_of_lt i.2)⟩)
      (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp k.2⟩)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := n)) h))
      (fun k hk => ⟨⟨k.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2⟩,
        Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun k : Fin (i.1 + 1) =>
      R ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_of_lt i.2)⟩ i)),
    norm_nonneg (WithLp.toLp 2 (fun k : Fin n => R k i))]
/-- **Theorem 6, part 2** (`\label{t:PBLDUB}`, `\eqref{e:PBLDUB}`): min-column upper bound. -/
theorem detBILSSuccessProb_le_half_one_add_phiSigma_min_col {n : ℕ} [NeZero n] {ℓ u : Fin n → ℤ}
    (hlu : ∀ i, ℓ i < u i) {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R.det) {σ : ℝ} (hσ : 0 < σ)
    {xBL : (Fin n → ℝ) → (Fin n → ℤ)} (hBL : IsBILSSolution ℓ u R xBL) {xhat : Fin n → ℤ} (hxhat :
    xhat ∈ bilsBox ℓ u) : detBILSSuccessProb R σ xBL xhat ≤ (1 + phiSigma σ (Finset.univ.inf'
    Finset.univ_nonempty fun i : Fin n => ‖WithLp.toLp 2 (fun k => R k i)‖)) / 2 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin n => ‖WithLp.toLp
    2 (fun k => R k i)‖)
  rw [hi]; exact detBILSSuccessProb_le_half_one_add_phiSigma_col hlu hR hσ hBL hxhat i
/-- **Theorem 6, part 2** (`\label{t:PBLDUB}`, `\eqref{e:PBLDUB}`): literal upper-column form
`P_D^{BL} \le \frac{1}{2}[1 + \phi_\sigma(\min_i \|R_{1:i,i}\|_2)]` for upper triangular `R`. -/
theorem detBILSSuccessProb_le_half_one_add_phiSigma_min_upperCol {n : ℕ} [NeZero n]
    {ℓ u : Fin n → ℤ} (hlu : ∀ i, ℓ i < u i) {R : Matrix (Fin n) (Fin n) ℝ}
    (hR_tri : R.BlockTriangular id) (hR : IsUnit R.det) {σ : ℝ} (hσ : 0 < σ)
    {xBL : (Fin n → ℝ) → (Fin n → ℤ)} (hBL : IsBILSSolution ℓ u R xBL)
    {xhat : Fin n → ℤ} (hxhat : xhat ∈ bilsBox ℓ u) :
    detBILSSuccessProb R σ xBL xhat ≤
      (1 + phiSigma σ (Finset.univ.inf' Finset.univ_nonempty fun i : Fin n =>
        ‖WithLp.toLp 2 (fun k : Fin (i.1 + 1) =>
          R ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_of_lt i.2)⟩ i)‖)) / 2 := by
  have hfn : (fun i : Fin n => ‖WithLp.toLp 2 (fun k : Fin (i.1 + 1) =>
        R ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_of_lt i.2)⟩ i)‖) =
      fun i : Fin n => ‖WithLp.toLp 2 (fun k : Fin n => R k i)‖ :=
    funext fun i => norm_upperCol_eq_norm_col hR_tri i
  rw [hfn]
  exact detBILSSuccessProb_le_half_one_add_phiSigma_min_col hlu hR hσ hBL hxhat
/-- Remark after **Theorem 6**: the upper bound `\eqref{e:PBLDUB}` also bounds `P^{OL}`. -/
theorem ordILSSuccessProb_le_half_one_add_phiSigma_min_col {n : ℕ} [NeZero n] {R : Matrix (Fin n)
    (Fin n) ℝ} (hR : IsUnit R.det) {σ : ℝ} (hσ : 0 < σ) {xOL : (Fin n → ℝ) → (Fin n → ℤ)} (hOL :
    IsOILSSolution R xOL) (xhat : Fin n → ℤ) : ordILSSuccessProb R σ xOL xhat ≤ (1 + phiSigma σ
    (Finset.univ.inf' Finset.univ_nonempty fun i : Fin n => ‖WithLp.toLp 2 (fun k => R k i)‖)) / 2
    := by
  let ℓ : Fin n → ℤ := fun i => xhat i - 1; let u : Fin n → ℤ := fun i => xhat i + 1
  have hlu : ∀ i, ℓ i < u i := fun i => by dsimp [ℓ, u]; omega
  have hxhat : xhat ∈ bilsBox ℓ u := mem_bilsBox_iff.mpr fun i => by dsimp [ℓ, u]; omega
  obtain ⟨xBL, hBL⟩ := exists_isBILSSolution (fun i => (hlu i).le) R
  exact (ordILSSuccessProb_le_detBILSSuccessProb hR hσ hOL hBL hxhat).trans
    (detBILSSuccessProb_le_half_one_add_phiSigma_min_col hlu hR hσ hBL hxhat)
/-- **Theorem 7** (`\label{t:PBLR}`, `\eqref{e:PBLR}`): `P_R^{BL}` as box average of `P_D^{BL}`. -/
theorem randBILSSuccessProb_eq_sum_detBILSSuccessProb {n : ℕ} {ℓ u : Fin n → ℤ} (hlu : ∀ i, ℓ i ≤ u
    i) (R : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) {xBL : (Fin n → ℝ) → (Fin n → ℤ)} (hBL :
    IsBILSSolution ℓ u R xBL) : randBILSSuccessProb ℓ u R σ xBL = (∏ i : Fin n, ((u i - ℓ i + 1 : ℤ)
    : ℝ))⁻¹ * ∑ xbar ∈ bilsFinbox ℓ u, detBILSSuccessProb R σ xBL xbar := by
  rw [randBILSSuccessProb_def, randDetectorSuccessProb_eq_sum_detDetectorSuccessProb hlu R σ
    (isBILSSolution_def ℓ u R xBL |>.mp hBL).1]
  simp only [detBILSSuccessProb_def]
/-- `P_R^{BL}` is independent of tie-breaking among BILS minimizers (Theorem 7). -/
theorem randBILSSuccessProb_eq_of_isBILSSolution {n : ℕ} {ℓ u : Fin n → ℤ} (hlu : ∀ i, ℓ i ≤ u i)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R.det) {σ : ℝ} (hσ : 0 < σ)
    {xBL₁ xBL₂ : (Fin n → ℝ) → (Fin n → ℤ)} (hBL₁ : IsBILSSolution ℓ u R xBL₁)
    (hBL₂ : IsBILSSolution ℓ u R xBL₂) :
    randBILSSuccessProb ℓ u R σ xBL₁ = randBILSSuccessProb ℓ u R σ xBL₂ := by
  rw [randBILSSuccessProb_eq_sum_detBILSSuccessProb hlu R σ hBL₁,
    randBILSSuccessProb_eq_sum_detBILSSuccessProb hlu R σ hBL₂]
  congr 1
  exact Finset.sum_congr rfl fun xbar hxbar =>
    detBILSSuccessProb_eq_of_isBILSSolution hR hσ hBL₁ hBL₂
      (mem_bilsBox_iff.mpr (mem_bilsFinbox_iff.mp hxbar))
/-- **Corollary 5** (`\label{c:POLBLR}`): `P^{OL} \le P_R^{BL}`. -/
theorem ordILSSuccessProb_le_randBILSSuccessProb {n : ℕ} {ℓ u : Fin n → ℤ} (hlu : ∀ i, ℓ i ≤ u i) {R
    : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R.det) {σ : ℝ} (hσ : 0 < σ) {xOL xBL : (Fin n → ℝ) →
    (Fin n → ℤ)} (hOL : IsOILSSolution R xOL) (hBL : IsBILSSolution ℓ u R xBL) (xhat : Fin n → ℤ) :
    ordILSSuccessProb R σ xOL xhat ≤ randBILSSuccessProb ℓ u R σ xBL := by
  have hprod_pos : 0 < ∏ i : Fin n, ((u i - ℓ i + 1 : ℤ) : ℝ) :=
    Finset.prod_pos fun i _ => by have := hlu i; exact_mod_cast (by omega : (0 : ℤ) < u i - ℓ i + 1)
  have hsum : ordILSSuccessProb R σ xOL xhat * ((bilsFinbox ℓ u).card : ℝ) ≤ ∑ xbar ∈ bilsFinbox ℓ
    u, detBILSSuccessProb R σ xBL xbar := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun xbar hxbar => ?_
    have hxbar_box : xbar ∈ bilsBox ℓ u := mem_bilsBox_iff.mpr (mem_bilsFinbox_iff.mp hxbar)
    have hOL_eq : ordILSSuccessProb R σ xOL xhat = ordILSSuccessProb R σ xOL xbar := by
      rw [ordILSSuccessProb_eq_measureReal hR hσ hOL xhat, ordILSSuccessProb_eq_measureReal hR hσ
        hOL xbar, oilsVoronoiRegion_eq_zero R xhat, oilsVoronoiRegion_eq_zero R xbar]
    rw [hOL_eq]; exact ordILSSuccessProb_le_detBILSSuccessProb hR hσ hOL hBL hxbar_box
  rw [randBILSSuccessProb_eq_sum_detBILSSuccessProb hlu R σ hBL, ← card_bilsFinbox_eq_prod hlu]
  rw [card_bilsFinbox_eq_prod hlu] at hsum ⊢; exact (le_inv_mul_iff₀ hprod_pos).mpr (by linarith)
/-! ### 4. Section III-B: MAP optimality of BILS and Theorem 10 -/
private theorem lintegral_gaussianKernel_ne_top (n : ℕ) {σ : ℝ} (hσ : 0 < σ) : (∫⁻ ξ : Fin n → ℝ,
    ENNReal.ofReal (Real.exp (-‖WithLp.toLp 2 ξ‖ ^ 2 / (2 * σ ^ 2)))) ≠ ⊤ := by
  have huniv := gaussianVecMeasure_real_eq_integral (n := n) hσ Set.univ
  rw [probReal_univ, Measure.restrict_univ, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ =>
    Real.exp_nonneg _) (by fun_prop)] at huniv
  intro htop; rw [htop, ENNReal.toReal_top, mul_zero] at huniv; exact one_ne_zero huniv
private theorem setIntegral_gaussianKernel_detector_eq_toReal {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) {D : (Fin n → ℝ) → (Fin n → ℤ)} (hD : Measurable D) (xbar : Fin n → ℤ) : (∫ v in {v :
    Fin n → ℝ | D (R *ᵥ intVecToReal xbar + v) = xbar}, Real.exp (-‖WithLp.toLp 2 v‖ ^ 2 / (2 * σ ^
    2))) = (∫⁻ ytilde : Fin n → ℝ, ({ytilde : Fin n → ℝ | D ytilde = xbar}).indicator (fun ytilde =>
    ENNReal.ofReal (Real.exp (-qrBilsObjective R ytilde xbar / (2 * σ ^ 2)))) ytilde).toReal := by
  have hS : MeasurableSet {v : Fin n → ℝ | D (R *ᵥ intVecToReal xbar + v) = xbar} :=
    measurableSet_eq_fun (hD.comp (measurable_const.add measurable_id)) measurable_const
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => Real.exp_nonneg _) (by fun_prop), ←
    lintegral_indicator hS]
  congr 1
  have hshift := lintegral_sub_right_eq_self (μ := (volume : Measure (Fin n → ℝ))) (fun v : Fin n →
    ℝ => ({v : Fin n → ℝ | D (R *ᵥ intVecToReal xbar + v) = xbar}).indicator (fun v =>
    ENNReal.ofReal (Real.exp (-‖WithLp.toLp 2 v‖ ^ 2 / (2 * σ ^ 2)))) v) (R *ᵥ intVecToReal xbar)
  rw [← hshift]; refine lintegral_congr fun ytilde => ?_
  by_cases h : D ytilde = xbar
  · have h' : D (R *ᵥ intVecToReal xbar + (ytilde - R *ᵥ intVecToReal xbar)) = xbar := by
      simpa using h
    rw [Set.indicator_of_mem h', Set.indicator_of_mem h, qrBilsObjective_def]
  · have h' : D (R *ᵥ intVecToReal xbar + (ytilde - R *ᵥ intVecToReal xbar)) ≠ xbar := by
      simpa using h
    rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]
/-- MAP optimality of BILS under a uniform prior on `\mathcal{B}`: `P_R(D) \le P_R^{BL}`. -/
theorem randDetectorSuccessProb_le_randBILSSuccessProb {n : ℕ} {ℓ u : Fin n → ℤ} (hlu : ∀ i, ℓ i ≤ u
    i) (R : Matrix (Fin n) (Fin n) ℝ) {σ : ℝ} (hσ : 0 < σ) {D xBL : (Fin n → ℝ) → (Fin n → ℤ)} (hD :
    Measurable D) (hBL : IsBILSSolution ℓ u R xBL) : randDetectorSuccessProb ℓ u R σ D ≤
    randBILSSuccessProb ℓ u R σ xBL := by
  obtain ⟨hBL_meas, hBL_opt⟩ := isBILSSolution_def ℓ u R xBL |>.mp hBL
  rw [randDetectorSuccessProb_eq_sum_detDetectorSuccessProb hlu R σ hD, randBILSSuccessProb_def,
    randDetectorSuccessProb_eq_sum_detDetectorSuccessProb hlu R σ hBL_meas]
  have hprod_nn : 0 ≤ (∏ i : Fin n, ((u i - ℓ i + 1 : ℤ) : ℝ))⁻¹ :=
    inv_nonneg.mpr (Finset.prod_nonneg fun i _ => by
      have := hlu i; exact_mod_cast (by omega : (0 : ℤ) ≤ u i - ℓ i + 1))
  refine mul_le_mul_of_nonneg_left ?_ hprod_nn
  simp_rw [detDetectorSuccessProb_def, gaussianVecMeasure_real_eq_integral hσ, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let ind (F : (Fin n → ℝ) → (Fin n → ℤ)) (xbar : Fin n → ℤ) (ytilde : Fin n → ℝ) : ℝ≥0∞ := ({ytilde
    : Fin n → ℝ | F ytilde = xbar}).indicator (fun ytilde => ENNReal.ofReal (Real.exp
    (-qrBilsObjective R ytilde xbar / (2 * σ ^ 2)))) ytilde
  have hind_meas : ∀ {F : (Fin n → ℝ) → (Fin n → ℤ)}, Measurable F → ∀ xbar : Fin n → ℤ, Measurable
    (ind F xbar) := fun hF xbar => Measurable.indicator (((measurable_qrBilsObjective_comp R
    measurable_const).neg.div_const (2 * σ ^ 2)).exp.ennreal_ofReal) (measurableSet_eq_fun hF
    measurable_const)
  have hind_ne_top : ∀ (F : (Fin n → ℝ) → (Fin n → ℤ)) (xbar : Fin n → ℤ),
      (∫⁻ ytilde, ind F xbar ytilde) ≠ ⊤ := fun F xbar => by
    refine ne_top_of_le_ne_top (lintegral_gaussianKernel_ne_top n hσ) ?_
    rw [← lintegral_sub_right_eq_self (μ := (volume : Measure (Fin n → ℝ))) (fun v : Fin n → ℝ =>
      ENNReal.ofReal (Real.exp (-‖WithLp.toLp 2 v‖ ^ 2 / (2 * σ ^ 2)))) (R *ᵥ intVecToReal xbar)]
    refine lintegral_mono fun ytilde => (Set.indicator_le_self _ _ ytilde).trans_eq ?_
    rw [qrBilsObjective_def]
  simp_rw [setIntegral_gaussianKernel_detector_eq_toReal R σ hD,
    setIntegral_gaussianKernel_detector_eq_toReal R σ hBL_meas]
  change (∑ xbar ∈ bilsFinbox ℓ u, (∫⁻ ytilde, ind D xbar ytilde).toReal) ≤ ∑ xbar ∈ bilsFinbox ℓ u,
    (∫⁻ ytilde, ind xBL xbar ytilde).toReal
  rw [← ENNReal.toReal_sum (fun xbar _ => hind_ne_top D xbar), ← ENNReal.toReal_sum (fun xbar _ =>
    hind_ne_top xBL xbar), ← lintegral_finsetSum _ (fun xbar _ => hind_meas hD xbar), ←
    lintegral_finsetSum _ (fun xbar _ => hind_meas hBL_meas xbar)]
  have hsum_ne_top : (∫⁻ ytilde, ∑ xbar ∈ bilsFinbox ℓ u, ind xBL xbar ytilde) ≠ ⊤ := by
    rw [lintegral_finsetSum _ (fun xbar _ => hind_meas hBL_meas xbar)]
    exact ENNReal.sum_ne_top.mpr fun xbar _ => hind_ne_top xBL xbar
  refine ENNReal.toReal_mono hsum_ne_top (lintegral_mono fun ytilde => ?_)
  have hrhs : ∑ xbar ∈ bilsFinbox ℓ u, ind xBL xbar ytilde = ENNReal.ofReal (Real.exp
    (-qrBilsObjective R ytilde (xBL ytilde) / (2 * σ ^ 2))) := by
    have hmem : xBL ytilde ∈ bilsFinbox ℓ u := by
      rw [mem_bilsFinbox_iff, ← mem_bilsBox_iff]; exact (hBL_opt ytilde).1
    rw [Finset.sum_eq_single (xBL ytilde)]
    · dsimp [ind]; rw [Set.indicator_of_mem rfl]
    · intro xbar _ hne; dsimp [ind]; exact Set.indicator_of_notMem (Ne.symm hne) _
    · intro hnot; exact absurd hmem hnot
  rw [hrhs]
  by_cases hD_mem : D ytilde ∈ bilsFinbox ℓ u
  · rw [Finset.sum_eq_single (D ytilde)]
    · dsimp [ind]; rw [Set.indicator_of_mem rfl]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hle : qrBilsObjective R ytilde (xBL ytilde) ≤ qrBilsObjective R ytilde (D ytilde) :=
        (hBL_opt ytilde).2 (D ytilde) (by rwa [mem_bilsBox_iff, ← mem_bilsFinbox_iff])
      exact div_le_div_of_nonneg_right (neg_le_neg hle) (by positivity)
    · intro xbar _ hne; dsimp [ind]; exact Set.indicator_of_notMem (Ne.symm hne) _
    · intro hnot; exact absurd hD_mem hnot
  · rw [Finset.sum_eq_zero]
    · exact zero_le
    · intro xbar hxbar; dsimp [ind]
      exact Set.indicator_of_notMem (fun h : D ytilde = xbar => hD_mem (h.symm ▸ hxbar)) _
/-- Equation `\eqref{e:PBBBL}` in Section III-B (`\label{s:PBBBL}`): `P_R^{BB} \le P_R^{BL}`. -/
theorem randBoxBabaiSuccessProb_le_randBILSSuccessProb {n : ℕ} {ℓ u : Fin n → ℤ} (hlu : ∀ i, ℓ i ≤ u
    i) (R : Matrix (Fin n) (Fin n) ℝ) {σ : ℝ} (hσ : 0 < σ) {xBL : (Fin n → ℝ) → (Fin n → ℤ)} (hBL :
    IsBILSSolution ℓ u R xBL) : randBoxBabaiSuccessProb ℓ u R σ ≤ randBILSSuccessProb ℓ u R σ xBL :=
    by
  rw [randBoxBabaiSuccessProb_def]
  exact randDetectorSuccessProb_le_randBILSSuccessProb hlu R hσ (measurable_boxBabaiDetector ℓ u R)
    hBL
/-- Section III-B random-parameter comparison for box rounding: `P_R^{BR} \le P_R^{BL}`. -/
theorem randBoxRoundingSuccessProb_le_randBILSSuccessProb {n : ℕ} {ℓ u : Fin n → ℤ} (hlu : ∀ i, ℓ i
    ≤ u i) (R : Matrix (Fin n) (Fin n) ℝ) {σ : ℝ} (hσ : 0 < σ) {xBL : (Fin n → ℝ) → (Fin n → ℤ)}
    (hBL : IsBILSSolution ℓ u R xBL) : randBoxRoundingSuccessProb ℓ u R σ ≤ randBILSSuccessProb ℓ u
    R σ xBL := by
  rw [randBoxRoundingSuccessProb_def]
  exact randDetectorSuccessProb_le_randBILSSuccessProb hlu R hσ (measurable_boxRoundingDetector ℓ u
    R) hBL
private theorem exists_sub_mulVec_mem_oilsVoronoiRegion_zero {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsUnit R.det) (ξ : Fin n → ℝ) :
    ∃ w : Fin n → ℤ, ξ - R *ᵥ intVecToReal w ∈ oilsVoronoiRegion R 0 := by
  set r : ℝ := ‖WithLp.toLp 2 ξ‖; set C : ℝ := ∑ i : Fin n, ∑ j : Fin n, |R⁻¹ i j|
  set M : ℤ := max 0 ⌈C * (2 * r)⌉
  let B : Finset (Fin n → ℤ) := Finset.Icc (fun _ : Fin n => -M) (fun _ : Fin n => M)
  have h0_mem : (0 : Fin n → ℤ) ∈ B := by
    simp only [B, Finset.mem_Icc, Pi.le_def, Pi.zero_apply]
    exact ⟨fun _ => neg_nonpos.mpr (le_max_left 0 _), fun _ => le_max_left 0 _⟩
  have hsub_B : ∀ z : Fin n → ℤ, qrBilsObjective R ξ z ≤ qrBilsObjective R ξ 0 → z ∈ B := by
    intro z hz
    rw [qrBilsObjective_def, qrBilsObjective_def, intVecToReal_zero, mulVec_zero, sub_zero] at hz
    have hnorm_sub : ‖WithLp.toLp 2 (ξ - R *ᵥ intVecToReal z)‖ ≤ r := by
      nlinarith [norm_nonneg (WithLp.toLp 2 ξ),
        norm_nonneg (WithLp.toLp 2 (ξ - R *ᵥ intVecToReal z))]
    have hnorm_Rz : ‖WithLp.toLp 2 (R *ᵥ intVecToReal z)‖ ≤ 2 * r := by
      have htri := norm_sub_le (WithLp.toLp 2 ξ) (WithLp.toLp 2 (ξ - R *ᵥ intVecToReal z))
      simp only [← WithLp.toLp_sub, sub_sub_cancel] at htri; linarith
    have hcoord : ∀ i : Fin n, |(z i : ℝ)| ≤ C * (2 * r) := fun i => by
      have hinv : intVecToReal z = R⁻¹ *ᵥ (R *ᵥ intVecToReal z) := by
        rw [mulVec_mulVec, Matrix.nonsing_inv_mul R hR, one_mulVec]
      have hi : (z i : ℝ) = ∑ j : Fin n, R⁻¹ i j * (R *ᵥ intVecToReal z) j := by
        simpa [intVecToReal_apply, mulVec, dotProduct] using congrFun hinv i
      calc
        |(z i : ℝ)| = |∑ j : Fin n, R⁻¹ i j * (R *ᵥ intVecToReal z) j| := by rw [hi]
        _ ≤ ∑ j : Fin n, |R⁻¹ i j| * |(R *ᵥ intVecToReal z) j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ => abs_mul _ _)
        _ ≤ ∑ j : Fin n, |R⁻¹ i j| * ‖WithLp.toLp 2 (R *ᵥ intVecToReal z)‖ :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using
              PiLp.norm_apply_le (p := 2) (WithLp.toLp 2 (R *ᵥ intVecToReal z)) j) (abs_nonneg _)
        _ = (∑ j : Fin n, |R⁻¹ i j|) * ‖WithLp.toLp 2 (R *ᵥ intVecToReal z)‖ :=
          (Finset.sum_mul _ _ _).symm
        _ ≤ C * (2 * r) := mul_le_mul
          (Finset.single_le_sum (f := fun k : Fin n => ∑ j : Fin n, |R⁻¹ k j|)
            (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
          hnorm_Rz (norm_nonneg _)
          (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
    simp only [B, Finset.mem_Icc, Pi.le_def]; refine ⟨fun i => ?_, fun i => ?_⟩
    · exact_mod_cast (by
        linarith [(abs_le.mp (hcoord i)).1, Int.le_ceil (C * (2 * r)),
          (Int.cast_le (R := ℝ)).mpr (le_max_right 0 ⌈C * (2 * r)⌉)] : -(M : ℝ) ≤ (z i : ℝ))
    · exact_mod_cast (by
        linarith [(abs_le.mp (hcoord i)).2, Int.le_ceil (C * (2 * r)),
          (Int.cast_le (R := ℝ)).mpr (le_max_right 0 ⌈C * (2 * r)⌉)] : (z i : ℝ) ≤ (M : ℝ))
  obtain ⟨w, hwB, hw_min⟩ := Finset.exists_min_image B (qrBilsObjective R ξ) ⟨0, h0_mem⟩
  refine ⟨w, fun x => ?_⟩; rw [← qrBilsObjective_model_le_iff]
  have h1 : qrBilsObjective R (R *ᵥ intVecToReal 0 + (ξ - R *ᵥ intVecToReal w)) 0 =
      qrBilsObjective R ξ w := by simp [qrBilsObjective_def]
  have h2 : qrBilsObjective R (R *ᵥ intVecToReal 0 + (ξ - R *ᵥ intVecToReal w)) x =
      qrBilsObjective R ξ (w + x) := by simp [qrBilsObjective_def, mulVec_add, sub_sub]
  rw [h1, h2]; by_cases hwx : w + x ∈ B
  · exact hw_min (w + x) hwx
  · exact (hw_min 0 h0_mem).trans (le_of_not_ge fun hle => hwx (hsub_B (w + x) hle))
/-- Existence of a measurable OILS solution selector `x^{OL}` for any nonsingular `R`. -/
theorem exists_isOILSSolution {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R.det) :
    ∃ xOL : (Fin n → ℝ) → (Fin n → ℤ), IsOILSSolution R xOL := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (Fin n → ℤ)
  let S : (Fin n → ℤ) → Set (Fin n → ℝ) := fun w =>
    {ytilde : Fin n → ℝ | ∀ x : Fin n → ℤ, qrBilsObjective R ytilde w ≤ qrBilsObjective R ytilde x}
  have hS_meas : ∀ w : Fin n → ℤ, MeasurableSet (S w) := fun w => by
    have h : S w = ⋂ x : Fin n → ℤ,
        {ytilde : Fin n → ℝ | qrBilsObjective R ytilde w ≤ qrBilsObjective R ytilde x} := by
      ext ytilde; simp [S]
    rw [h]
    exact MeasurableSet.iInter fun x => measurableSet_le
      (measurable_qrBilsObjective_comp R measurable_const)
      (measurable_qrBilsObjective_comp R measurable_const)
  have hex : ∀ ytilde : Fin n → ℝ, ∃ k : ℕ, ytilde ∈ S (e k) := fun ytilde => by
    obtain ⟨w, hw⟩ := exists_sub_mulVec_mem_oilsVoronoiRegion_zero hR ytilde
    obtain ⟨k, rfl⟩ := he w
    refine ⟨k, fun x => ?_⟩
    have h0 := (qrBilsObjective_model_le_iff R 0 (x - e k) (ytilde - R *ᵥ intVecToReal (e k))).mpr
      (hw (x - e k))
    have h1 : qrBilsObjective R (R *ᵥ intVecToReal 0 + (ytilde - R *ᵥ intVecToReal (e k))) 0 =
        qrBilsObjective R ytilde (e k) := by simp [qrBilsObjective_def]
    have h2 : qrBilsObjective R
          (R *ᵥ intVecToReal 0 + (ytilde - R *ᵥ intVecToReal (e k))) (x - e k) =
        qrBilsObjective R ytilde x := by
      simp [qrBilsObjective_def, intVecToReal_sub, mulVec_sub, sub_sub_sub_cancel_right]
    rwa [h1, h2] at h0
  let xOL : (Fin n → ℝ) → (Fin n → ℤ) := fun ytilde => e (Nat.find (hex ytilde))
  refine ⟨xOL, ?_⟩
  rw [isOILSSolution_def]
  refine ⟨?_, fun ytilde => Nat.find_spec (hex ytilde)⟩
  refine Measurable.of_discrete.comp (fun s _ => ?_)
  have hpre : (fun ytilde => Nat.find (hex ytilde)) ⁻¹' s =
      ⋃ k ∈ s, (S (e k) \ ⋃ j < k, S (e j)) := by
    ext ytilde
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_sdiff, exists_prop, not_exists]
    exact ⟨fun hk => ⟨_, hk, Nat.find_spec (hex ytilde),
        fun j hj => Nat.find_min (hex ytilde) hj.1 hj.2⟩,
      fun ⟨k, hk, hmem, hmin⟩ => by
        have hfind : Nat.find (hex ytilde) = k :=
          le_antisymm (Nat.find_min' (hex ytilde) hmem)
            (not_lt.mp fun hlt => hmin _ ⟨hlt, Nat.find_spec (hex ytilde)⟩)
        rwa [hfind]⟩
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun k _ =>
    (hS_meas (e k)).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      hS_meas (e j))
/-- Voronoi/Babai partition inequality (`\cite{Teu99}`): `P^{OB} \le \Pr(\mathcal{S}^{OL})`. -/
theorem ordBabaiSuccessProb_le_measureReal_oilsVoronoiRegion {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) {σ : ℝ} (hσ : 0 < σ) (xhat : Fin n → ℤ) :
    ordBabaiSuccessProb R σ ≤ (gaussianVecMeasure n σ).real (oilsVoronoiRegion R xhat) := by
  have hR_unit : IsUnit R.det := by
    rw [Matrix.det_of_isUpperTriangular hR, isUnit_iff_ne_zero]
    exact (Finset.prod_pos fun i _ => hR_pos i).ne'
  rw [oilsVoronoiRegion_eq_zero R xhat, ordBabaiSuccessProb_def, detDetectorSuccessProb_def]
  let V_OB : Set (Fin n → ℝ) := {ξ : Fin n → ℝ | ∀ i, ξ i / R i i ∈ Set.Ioc (-1 / 2) (1 / 2)}
  have hOB_set : {v : Fin n → ℝ | ordBabaiDetector R (R *ᵥ intVecToReal 0 + v) = 0} = V_OB := by
    ext v; exact ordBabaiDetector_eq_iff hR hR_pos 0 v
  rw [hOB_set]; let V_OL : Set (Fin n → ℝ) := oilsVoronoiRegion R 0
  let P (w : Fin n → ℤ) : Set (Fin n → ℝ) := V_OB ∩ (fun ξ : Fin n → ℝ => ξ - R *ᵥ intVecToReal w)
    ⁻¹' V_OL
  let Q (w : Fin n → ℤ) : Set (Fin n → ℝ) := V_OL ∩ (fun η : Fin n → ℝ => η + R *ᵥ intVecToReal w)
    ⁻¹' V_OB
  have hV_OB_meas : MeasurableSet V_OB := by
    have h : V_OB = ⋂ i : Fin n, (fun ξ : Fin n → ℝ => ξ i / R i i) ⁻¹' Set.Ioc (-1 / 2) (1 / 2) :=
      by
      ext ξ; simp [V_OB]
    rw [h]; exact MeasurableSet.iInter fun i => measurableSet_Ioc.preimage (by fun_prop)
  have hQ_meas : ∀ w : Fin n → ℤ, MeasurableSet (Q w) := fun w => (measurableSet_oilsVoronoiRegion R
    0).inter (hV_OB_meas.preimage (measurable_add_const (R *ᵥ intVecToReal w)))
  have hQ_disj : Pairwise fun w₁ w₂ => Disjoint (Q w₁) (Q w₂) := by
    intro w₁ w₂ hne; rw [Set.disjoint_left]; rintro η ⟨_, hη₁⟩ ⟨_, hη₂⟩
    have hdet : ∀ w : Fin n → ℤ, η + R *ᵥ intVecToReal w ∈ V_OB →
        ordBabaiDetector R η = -w := fun w hw => by
      have hw' : ordBabaiDetector R (R *ᵥ intVecToReal (-w) + (η + R *ᵥ intVecToReal w)) = -w :=
        (ordBabaiDetector_eq_iff hR hR_pos (-w) (η + R *ᵥ intVecToReal w)).mpr hw
      have heq : R *ᵥ intVecToReal (-w) + (η + R *ᵥ intVecToReal w) = η := by
        have hneg : intVecToReal (-w) = -intVecToReal w := by ext i; simp [intVecToReal_def]
        rw [hneg, mulVec_neg]; abel
      rwa [heq] at hw'
    exact hne (neg_injective ((hdet w₁ hη₁).symm.trans (hdet w₂ hη₂)))
  have hPQ_le : ∀ w : Fin n → ℤ,
      gaussianVecMeasure n σ (P w) ≤ gaussianVecMeasure n σ (Q w) := fun w => by
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
    change (gaussianVecMeasure n σ).real (P w) ≤ (gaussianVecMeasure n σ).real (Q w)
    rw [gaussianVecMeasure_real_eq_integral hσ (P w), gaussianVecMeasure_real_eq_integral hσ (Q w)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hP_meas : MeasurableSet (P w) := hV_OB_meas.inter ((measurableSet_oilsVoronoiRegion R
      0).preimage (measurable_sub_const (R *ᵥ intVecToReal w)))
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => Real.exp_nonneg _) (by fun_prop),
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => Real.exp_nonneg _) (by fun_prop), ←
      lintegral_indicator hP_meas, ← lintegral_indicator (hQ_meas w)]
    have hne_top : (∫⁻ η, (Q w).indicator (fun η => ENNReal.ofReal (Real.exp (-‖WithLp.toLp 2 η‖ ^ 2
      / (2 * σ ^ 2)))) η) ≠ ⊤ := ne_top_of_le_ne_top (lintegral_gaussianKernel_ne_top n hσ)
      (lintegral_mono fun η => Set.indicator_le_self _ _ η)
    refine ENNReal.toReal_mono hne_top ?_
    rw [← lintegral_add_right_eq_self (μ := (volume : Measure (Fin n → ℝ))) (fun ξ : Fin n → ℝ => (P
      w).indicator (fun ξ => ENNReal.ofReal (Real.exp (-‖WithLp.toLp 2 ξ‖ ^ 2 / (2 * σ ^ 2)))) ξ) (R
      *ᵥ intVecToReal w)]
    refine lintegral_mono fun η => ?_
    by_cases hη : η ∈ Q w
    · have hξ : η + R *ᵥ intVecToReal w ∈ P w := ⟨hη.2, by simpa [Set.mem_preimage] using hη.1⟩
      rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hη]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hnorm_le : ‖WithLp.toLp 2 η‖ ^ 2 ≤ ‖WithLp.toLp 2 (η + R *ᵥ intVecToReal w)‖ ^ 2 := by
        have h0 := (qrBilsObjective_model_le_iff R 0 (-w) η).mpr (hη.1 (-w))
        have hneg : intVecToReal (-w) = -intVecToReal w := by ext i; simp [intVecToReal_def]
        simpa [qrBilsObjective_def, hneg, mulVec_neg, sub_neg_eq_add] using h0
      exact div_le_div_of_nonneg_right (neg_le_neg hnorm_le) (by positivity)
    · have hξ : η + R *ᵥ intVecToReal w ∉ P w := fun h => hη ⟨by simpa [Set.mem_preimage] using h.2,
      h.1⟩
      rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hη]
  have hcover : V_OB ⊆ ⋃ w : Fin n → ℤ, P w := fun ξ hξ => by
    obtain ⟨w, hw⟩ := exists_sub_mulVec_mem_oilsVoronoiRegion_zero hR_unit ξ
    exact Set.mem_iUnion.mpr ⟨w, hξ, hw⟩
  rw [measureReal_def, measureReal_def]; refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  calc
    gaussianVecMeasure n σ V_OB ≤ gaussianVecMeasure n σ (⋃ w : Fin n → ℤ, P w) := measure_mono
      hcover
    _ ≤ ∑' w : Fin n → ℤ, gaussianVecMeasure n σ (P w) := measure_iUnion_le P
    _ ≤ ∑' w : Fin n → ℤ, gaussianVecMeasure n σ (Q w) := tsum_le_tsum hPQ_le
    _ = gaussianVecMeasure n σ (⋃ w : Fin n → ℤ, Q w) := (measure_iUnion hQ_disj hQ_meas).symm
    _ ≤ gaussianVecMeasure n σ V_OL := measure_mono (Set.iUnion_subset fun w _ hη => hη.1)
/-- Ordinary Babai vs. OILS success-probability inequality (`\cite{Teu99}`): `P^{OB} \le P^{OL}`. -/
theorem ordBabaiSuccessProb_le_ordILSSuccessProb {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR :
    R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) {σ : ℝ} (hσ : 0 < σ) {xOL : (Fin n → ℝ) → (Fin n
    → ℤ)} (hOL : IsOILSSolution R xOL) (xhat : Fin n → ℤ) : ordBabaiSuccessProb R σ ≤
    ordILSSuccessProb R σ xOL xhat := by
  have hR_unit : IsUnit R.det := by
    rw [Matrix.det_of_isUpperTriangular hR, isUnit_iff_ne_zero]
    exact (Finset.prod_pos fun i _ => hR_pos i).ne'
  rw [ordILSSuccessProb_eq_measureReal hR_unit hσ hOL xhat]
  exact ordBabaiSuccessProb_le_measureReal_oilsVoronoiRegion hR hR_pos hσ xhat
/-- **Theorem 10** (`\label{t:BBBL1}`, `\eqref{e:BBBL1}`): `P_D^{BB} \le P_D^{BL}` in interior. -/
theorem detBoxBabaiSuccessProb_le_detBILSSuccessProb_of_interior {n : ℕ} {ℓ u : Fin n → ℤ} {R :
    Matrix (Fin n) (Fin n) ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) {σ : ℝ} (hσ : 0
    < σ) {xhat : Fin n → ℤ} (hint : ∀ i, ℓ i < xhat i ∧ xhat i < u i) {xBL : (Fin n → ℝ) → (Fin n →
    ℤ)} (hBL : IsBILSSolution ℓ u R xBL) : detBoxBabaiSuccessProb ℓ u R σ xhat ≤ detBILSSuccessProb
    R σ xBL xhat := by
  have hR_unit : IsUnit R.det := by
    rw [Matrix.det_of_isUpperTriangular hR, isUnit_iff_ne_zero]
    exact (Finset.prod_pos fun i _ => hR_pos i).ne'
  have hlu : ∀ i, ℓ i < u i := fun i => (hint i).1.trans (hint i).2
  have hxhat : xhat ∈ bilsBox ℓ u := mem_bilsBox_iff.mpr fun i => ⟨(hint i).1.le, (hint i).2.le⟩
  have hBB_eq_OB : detBoxBabaiSuccessProb ℓ u R σ xhat = ordBabaiSuccessProb R σ := by
    rw [detBoxBabaiSuccessProb_def, ordBabaiSuccessProb_def, detDetectorSuccessProb_def,
      detDetectorSuccessProb_def]
    congr 1; ext v
    simp only [Set.mem_ofPred_eq, boxBabaiDetector_eq_iff hR hR_pos hlu hxhat v,
      ordBabaiDetector_eq_iff hR hR_pos 0 v]
    refine forall_congr' fun i => ?_
    rw [boxRoundingInterval_of_lt_of_lt (hint i).1 (hint i).2]
  rw [hBB_eq_OB, detBILSSuccessProb_eq_measureReal hR_unit hσ hBL hxhat]
  exact (ordBabaiSuccessProb_le_measureReal_oilsVoronoiRegion hR hR_pos hσ xhat).trans
    (measureReal_mono (oilsVoronoiRegion_subset_bilsVoronoiRegion ℓ u R xhat))
end Papers.arxiv_2108_00492
