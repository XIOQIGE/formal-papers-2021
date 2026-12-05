module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Hofmann, Peter Mathé, "The degree of
   ill-posedness of composite linear ill-posed problems with focus on the impact of the
   non-compact Hausdorff moment operator", arXiv:2111.01036, https://arxiv.org/abs/2111.01036,
   DOI: https://doi.org/10.1553/etna_vol57s1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.LegendreBasis
public import PaperLib.Analysis.Matrix.HilbertInverse
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2111_01036.Operators
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import PaperLib.Analysis.OperatorIdeal.WeakSchatten.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Truncated Coordinate Projections and Lemma 1 (`\label{lem:PAQ}`)

This module formalizes the finite-rank coordinate projections $P_n$ on $\ell^2(\mathbb{N})$ and
Lemma 1 (`\label{lem:PAQ}`, lines 470–521) of Hofmann and Mathé (`arXiv:2111.01036`), relating
$P_n B^{(H)} Q_n$, the finite Hilbert section $H_n$, the smallest singular value
$\sigma_n(P_n B^{(H)}) = \|H_n^{-1}\|^{-1/2}$ (together with the $n = 2$ counterexample to the
sign in the exponent), and the Legendre-projection stability bound.

## Main declarations

- `Papers.«arxiv-2111.01036».seqTruncProj`, `Papers.«arxiv-2111.01036».seqTruncEmbed`,
  `Papers.«arxiv-2111.01036».seqCoordProjOp`: coordinate restriction
  $\ell^2(\mathbb{N}) \to \ell^2_n$, isometric coordinate embedding
  $\ell^2_n \to \ell^2(\mathbb{N})$, and finite-rank coordinate projection $P_n$.
- `Papers.«arxiv-2111.01036».seqCoordProjOp_comp_hausdorffMomentOp_comp_legendreProjL`,
  `Papers.«arxiv-2111.01036».seqTruncProj_comp_hausdorffMomentOp_comp_adjoint`,
  `Papers.«arxiv-2111.01036».singularValue_seqCoordProjOp_comp_hausdorffMomentOp_last`,
  `Papers.«arxiv-2111.01036».counterexample_lemma1_singularValue_two`,
  `Papers.«arxiv-2111.01036».norm_legendreProjL_le_div_singularValue`,
  `Papers.«arxiv-2111.01036».norm_legendreProjL_le_rpow_norm_inv_hilbert_mul`,
  `Papers.«arxiv-2111.01036».norm_legendreProjL_le_exp_two_mul`: Lemma 1 (`\label{lem:PAQ}`) and its
  exponential stability consequence (`\label{eq:firstsum}`).

## Source correspondence

- `HM-arxiv.tex`, Section 3 (`\label{sec:HMP}`, lines 470–573):
  Lemma 1 (`\label{lem:PAQ}`) and the exponential stability bound (`\label{eq:firstsum}`).

## Formalization Notes

- In Lemma 1 (IV) (`HM-arxiv.tex`, lines 480–481), the paper states
  $\sigma_n(P_n B) = \|H_n^{-1}\|_{\ell^2_n \to \ell^2_n}^{1/2}$ without the minus sign in the
  exponent, whereas the proof (line 515) derives $\sigma_n^2(P_n B) = \sigma_n(H_n) =
  \|H_n^{-1}\|^{-1}$, i.e. $\sigma_n(P_n B) = \|H_n^{-1}\|^{-1/2}$ (and the consequence at
  lines 484–486 already writes $+1/2$). At $n = 2$,
  `counterexample_lemma1_singularValue_two` proves
  `((seqCoordProjOp 2 ∘L hausdorffMomentOp).singularValue 1 : ℝ) ≠`
  `‖Ring.inverse (Matrix.hilbertMatrixEuclidean 2)‖ ^ (1 / 2 : ℝ)`, and
  `singularValue_seqCoordProjOp_comp_hausdorffMomentOp_last` records the repaired formula.
-/

namespace Papers.arxiv_2111_01036

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Polynomial Real

section TruncatedCoordinateProjection

private noncomputable def seqTruncProjLinear (n : ℕ) : SeqL2 →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i : Fin n ↦ x (i : ℕ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma norm_seqTruncProjLinear_sq_le (n : ℕ) (x : SeqL2) :
    ‖seqTruncProjLinear n x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  simp_rw [h2, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hlp
  rw [hlp]
  have hsum : ∑ i : Fin n, ‖seqTruncProjLinear n x i‖ ^ 2 =
      ∑ m ∈ Finset.range n, (x m) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ (x m) ^ 2) n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖x (i : ℕ)‖ ^ 2 = (x (i : ℕ)) ^ 2
    rw [Real.norm_eq_abs, sq_abs]
  rw [hsum]
  have hsumm : Summable fun m : ℕ ↦ (x m) ^ 2 := by
    simpa [h2, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  exact hsumm.sum_le_tsum (Finset.range n) (fun _ _ ↦ sq_nonneg _)

/-- Coordinate restriction from $\ell^2(\mathbb{N})$ onto the first $n$ coordinates
$\ell^2_n = \mathbb{R}^n$. -/
noncomputable def seqTruncProj (n : ℕ) : SeqL2 →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous (seqTruncProjLinear n) 1 fun x ↦ by
    rw [one_mul]
    exact le_of_sq_le_sq (norm_seqTruncProjLinear_sq_le n x) (norm_nonneg x)

/-- Coordinate evaluation of `seqTruncProj n x`. -/
@[simp]
theorem seqTruncProj_apply (n : ℕ) (x : SeqL2) (i : Fin n) :
    seqTruncProj n x i = x (i : ℕ) := by
  rw [seqTruncProj]
  rfl

/-- Pointwise norm bound `‖seqTruncProj n x‖ ≤ ‖x‖`. -/
theorem norm_seqTruncProj_apply_le (n : ℕ) (x : SeqL2) :
    ‖seqTruncProj n x‖ ≤ ‖x‖ :=
  le_of_sq_le_sq (norm_seqTruncProjLinear_sq_le n x) (norm_nonneg x)

/-- Operator norm bound `‖seqTruncProj n‖ ≤ 1`. -/
theorem norm_seqTruncProj_le (n : ℕ) : ‖seqTruncProj n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma memℓp_seqTruncEmbed (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    Memℓp (fun m : ℕ ↦ if h : m < n then v ⟨m, h⟩ else 0) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine summable_of_ne_finset_zero (s := Finset.range n) fun m hm ↦ ?_
  have hlt : ¬ m < n := by simpa using hm
  simp [hlt]

private noncomputable def seqTruncEmbedLinear (n : ℕ) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] SeqL2 where
  toFun v := ⟨fun m : ℕ ↦ if h : m < n then v ⟨m, h⟩ else 0, memℓp_seqTruncEmbed n v⟩
  map_add' u v := by
    ext m
    change (if h : m < n then (u + v) ⟨m, h⟩ else 0) =
      (if h : m < n then u ⟨m, h⟩ else 0) + (if h : m < n then v ⟨m, h⟩ else 0)
    by_cases h : m < n <;> simp [h]
  map_smul' c v := by
    ext m
    change (if h : m < n then (c • v) ⟨m, h⟩ else 0) =
      c * (if h : m < n then v ⟨m, h⟩ else 0)
    by_cases h : m < n <;> simp [h]

private lemma norm_seqTruncEmbedLinear_eq (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖seqTruncEmbedLinear n v‖ = ‖v‖ := by
  have hsq : ‖seqTruncEmbedLinear n v‖ ^ 2 = ‖v‖ ^ 2 := by
    have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (seqTruncEmbedLinear n v)
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    simp_rw [h2, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hlp
    rw [hlp, tsum_eq_sum (s := Finset.range n) fun m hm ↦ ?_]
    · rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        ← Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ (seqTruncEmbedLinear n v m) ^ 2) n]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (if h : (i : ℕ) < n then v ⟨i, h⟩ else 0) ^ 2 = ‖v i‖ ^ 2
      simp [i.isLt, Real.norm_eq_abs, sq_abs]
    · have hlt : ¬ m < n := by simpa using hm
      change (if h : m < n then v ⟨m, h⟩ else 0) ^ 2 = 0
      simp [hlt]
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg v))
    (le_of_sq_le_sq hsq.ge (norm_nonneg _))

/-- Isometric zero-padded embedding from $\ell^2_n = \mathbb{R}^n$ into $\ell^2(\mathbb{N})$. -/
noncomputable def seqTruncEmbed (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] SeqL2 :=
  LinearMap.mkContinuous (seqTruncEmbedLinear n) 1 fun v ↦ by
    rw [one_mul]
    exact le_of_eq (norm_seqTruncEmbedLinear_eq n v)

/-- Coordinate evaluation of `seqTruncEmbed n v`. -/
@[simp]
theorem seqTruncEmbed_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    seqTruncEmbed n v m = if h : m < n then v ⟨m, h⟩ else 0 := by
  rw [seqTruncEmbed]
  rfl

/-- `seqTruncEmbed n` is norm-preserving: `‖seqTruncEmbed n v‖ = ‖v‖`. -/
theorem norm_seqTruncEmbed_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖seqTruncEmbed n v‖ = ‖v‖ :=
  norm_seqTruncEmbedLinear_eq n v

/-- Operator norm bound `‖seqTruncEmbed n‖ ≤ 1`. -/
theorem norm_seqTruncEmbed_le (n : ℕ) : ‖seqTruncEmbed n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Orthogonal projection $P_n : \ell^2(\mathbb{N}) \to \ell^2(\mathbb{N})$ onto the first $n$
coordinates. -/
noncomputable def seqCoordProjOp (n : ℕ) : SeqL2 →L[ℝ] SeqL2 :=
  (seqTruncEmbed n).comp (seqTruncProj n)

/-- Definitional equation for `seqCoordProjOp`. -/
theorem seqCoordProjOp_def (n : ℕ) :
    seqCoordProjOp n = (seqTruncEmbed n).comp (seqTruncProj n) := by
  rw [seqCoordProjOp]

/-- Coordinate evaluation of `seqCoordProjOp n x`. -/
@[simp]
theorem seqCoordProjOp_apply (n : ℕ) (x : SeqL2) (m : ℕ) :
    seqCoordProjOp n x m = if m < n then x m else 0 := by
  rw [seqCoordProjOp_def, ContinuousLinearMap.comp_apply, seqTruncEmbed_apply]
  split_ifs with h
  · rw [seqTruncProj_apply]
  · rfl

/-- Pointwise norm bound `‖seqCoordProjOp n x‖ ≤ ‖x‖`. -/
theorem norm_seqCoordProjOp_apply_le (n : ℕ) (x : SeqL2) :
    ‖seqCoordProjOp n x‖ ≤ ‖x‖ := by
  rw [seqCoordProjOp_def, ContinuousLinearMap.comp_apply, norm_seqTruncEmbed_apply]
  exact norm_seqTruncProj_apply_le n x

/-- Operator norm bound `‖seqCoordProjOp n‖ ≤ 1`. -/
theorem norm_seqCoordProjOp_le (n : ℕ) : ‖seqCoordProjOp n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    exact norm_seqCoordProjOp_apply_le n x

/-- Left-invertibility of `seqTruncEmbed n` by `seqTruncProj n`:
`seqTruncProj n ∘L seqTruncEmbed n = id`. -/
theorem seqTruncProj_comp_seqTruncEmbed_eq_id (n : ℕ) :
    (seqTruncProj n).comp (seqTruncEmbed n) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext v i
  simp [i.isLt]

/-- Adjoint identity `ContinuousLinearMap.adjoint (seqTruncEmbed n) = seqTruncProj n`. -/
theorem adjoint_seqTruncEmbed_eq_seqTruncProj (n : ℕ) :
    ContinuousLinearMap.adjoint (seqTruncEmbed n) = seqTruncProj n := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum, PiLp.inner_apply,
    tsum_eq_sum (s := Finset.range n) fun m hm ↦ ?_]
  · rw [← Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ ⟪x m, seqTruncEmbed n v m⟫_ℝ) n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [i.isLt]
  · have hlt : ¬ m < n := by simpa using hm
    simp [hlt]

/-- Adjoint identity `ContinuousLinearMap.adjoint (seqTruncProj n) = seqTruncEmbed n`. -/
theorem adjoint_seqTruncProj_eq_seqTruncEmbed (n : ℕ) :
    ContinuousLinearMap.adjoint (seqTruncProj n) = seqTruncEmbed n := by
  rw [← adjoint_seqTruncEmbed_eq_seqTruncProj, ContinuousLinearMap.adjoint_adjoint]

end TruncatedCoordinateProjection

section Lemma1PAQ

private noncomputable abbrev unitMeasure : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)

private lemma intervalIntegral_eq_integral_unit (f : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t, f t ∂unitMeasure := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma inner_l2Unit_eq_intervalIntegral (x y : L2Unit) :
    ⟪x, y⟫_ℝ = ∫ t in (0 : ℝ)..1, x t * y t := by
  rw [L2.inner_def, intervalIntegral_eq_integral_unit]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_l2Unit_sq_eq_intervalIntegral (x : L2Unit) :
    ‖x‖ ^ 2 = ∫ t in (0 : ℝ)..1, (x t) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_l2Unit_eq_intervalIntegral]
  refine intervalIntegral.integral_congr fun t _ ↦ (sq (x t)).symm

/-- **Lemma 1 (I) (`\label{lem:PAQ}`, line 472)**:
$P_n B^{(H)} Q_n = P_n B^{(H)}$ for every $n \in \mathbb{N}$. -/
theorem seqCoordProjOp_comp_hausdorffMomentOp_comp_legendreProjL (n : ℕ) :
    seqCoordProjOp n ∘L (hausdorffMomentOp ∘L Polynomial.legendreProjL n) =
      seqCoordProjOp n ∘L hausdorffMomentOp := by
  refine ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun m ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, seqCoordProjOp_apply]
  split_ifs with hm
  · rw [hausdorffMomentOp_apply, hausdorffMomentOp_apply]
    let pm : ℝ[X] := Polynomial.X ^ m
    have hdeg : pm.natDegree < n := by
      simpa [pm] using hm
    let qm : L2Unit := (Polynomial.memLp_poly_eval pm).toLp (fun t ↦ pm.eval t)
    have hqm_mem : qm ∈ Polynomial.legendreSubspace n :=
      Polynomial.mem_legendreSubspace_of_natDegree_lt hdeg
    have hqm_inner : ∀ y : L2Unit, ⟪qm, y⟫_ℝ = ∫ t in (0 : ℝ)..1, t ^ m * y t := by
      intro y
      rw [inner_l2Unit_eq_intervalIntegral, intervalIntegral_eq_integral_unit,
        intervalIntegral_eq_integral_unit]
      refine integral_congr_ae ?_
      filter_upwards [(Polynomial.memLp_poly_eval pm).coeFn_toLp] with t ht
      rw [ht]
      simp [pm]
    rw [← hqm_inner (Polynomial.legendreProjL n x), ← hqm_inner x]
    have horth : ⟪qm, x - Polynomial.legendreProjL n x⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).1
        ((Polynomial.legendreSubspace n).sub_starProjection_mem_orthogonal x) qm hqm_mem
    rw [inner_sub_right] at horth
    linarith
  · rfl

private noncomputable def finPolyLp {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : L2Unit :=
  (Polynomial.memLp_of_continuousOn_Icc
    (continuous_finsetSum Finset.univ fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) ↦
      continuous_const.mul (continuous_pow (j : ℕ))).continuousOn).toLp
    (fun t : ℝ ↦ ∑ j : Fin n, w j * t ^ (j : ℕ))

private lemma finPolyLp_coeFn_ae {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ t ∂unitMeasure, finPolyLp w t = ∑ j : Fin n, w j * t ^ (j : ℕ) :=
  (Polynomial.memLp_of_continuousOn_Icc
    (continuous_finsetSum Finset.univ fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) ↦
      continuous_const.mul (continuous_pow (j : ℕ))).continuousOn).coeFn_toLp

private lemma adjoint_seqTruncProj_comp_hausdorffMomentOp_apply {n : ℕ}
    (w : EuclideanSpace ℝ (Fin n)) :
    ContinuousLinearMap.adjoint ((seqTruncProj n).comp hausdorffMomentOp) w = finPolyLp w := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply, PiLp.inner_apply,
    inner_l2Unit_eq_intervalIntegral, intervalIntegral_eq_integral_unit]
  have hae : (fun t : ℝ ↦ finPolyLp w t * x t) =ᵐ[unitMeasure]
      fun t : ℝ ↦ ∑ j : Fin n, w j * (t ^ (j : ℕ) * x t) := by
    filter_upwards [finPolyLp_coeFn_ae w] with t ht
    rw [ht, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [integral_congr_ae hae, ← intervalIntegral_eq_integral_unit]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      IntervalIntegrable (fun t : ℝ ↦ w j * (t ^ (j : ℕ) * x t)) MeasureTheory.volume 0 1 := by
    intro j _
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_pow (j : ℕ) : Continuous fun t : ℝ ↦ t ^ (j : ℕ)).continuousOn
    have hint_j : Integrable (fun t : ℝ ↦ (w j * t ^ (j : ℕ)) * x t) unitMeasure := by
      refine ((Lp.memLp x).integrable one_le_two).bdd_mul (c := |w j| * C)
        ((continuous_const.mul (continuous_pow (j : ℕ))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa using hC t (Ioo_subset_Icc_self ht)) (abs_nonneg _)
    exact hint_j.congr (Filter.Eventually.of_forall fun t ↦ mul_assoc _ _ _)
  rw [intervalIntegral.integral_finsetSum hint]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, seqTruncProj_apply, hausdorffMomentOp_apply,
    RCLike.inner_apply, conj_trivial]
  ring

/-- **Lemma 1 (II) (`\label{lem:PAQ}`, line 473)**:
$(P_n B^{(H)}) (P_n B^{(H)})^* = H_n$ on $\ell^2_n$ for every $n \in \mathbb{N}$. -/
theorem seqTruncProj_comp_hausdorffMomentOp_comp_adjoint (n : ℕ) :
    ((seqTruncProj n).comp hausdorffMomentOp).comp
        (ContinuousLinearMap.adjoint ((seqTruncProj n).comp hausdorffMomentOp)) =
      Matrix.hilbertMatrixEuclidean n := by
  let T : L2Unit →L[ℝ] EuclideanSpace ℝ (Fin n) := (seqTruncProj n).comp hausdorffMomentOp
  have hdiag : ∀ w : EuclideanSpace ℝ (Fin n),
      ⟪w, (T.comp (ContinuousLinearMap.adjoint T)) w⟫_ℝ =
        ⟪w, Matrix.hilbertMatrixEuclidean n w⟫_ℝ := by
    intro w
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq, adjoint_seqTruncProj_comp_hausdorffMomentOp_apply,
      norm_l2Unit_sq_eq_intervalIntegral, intervalIntegral_eq_integral_unit,
      Matrix.inner_hilbertMatrixEuclidean_eq_integral, intervalIntegral_eq_integral_unit]
    refine integral_congr_ae ?_
    filter_upwards [finPolyLp_coeFn_ae w] with t ht
    rw [ht]
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℝ fun u ↦ ?_
  have hpol : ∀ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      IsSelfAdjoint A →
      2 * ⟪u, A v⟫_ℝ = ⟪u + v, A (u + v)⟫_ℝ - ⟪u, A u⟫_ℝ - ⟪v, A v⟫_ℝ := by
    intro A hA
    have hsym : ⟪v, A u⟫_ℝ = ⟪u, A v⟫_ℝ := by
      calc ⟪v, A u⟫_ℝ = ⟪ContinuousLinearMap.adjoint A v, u⟫_ℝ :=
            (ContinuousLinearMap.adjoint_inner_left A u v).symm
        _ = ⟪A v, u⟫_ℝ := by rw [hA.adjoint_eq]
        _ = ⟪u, A v⟫_ℝ := real_inner_comm _ _
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsym]
    linarith
  have hT_sa : IsSelfAdjoint (T.comp (ContinuousLinearMap.adjoint T)) :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mpr
      (by rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint])
  have hH_sa : IsSelfAdjoint (Matrix.hilbertMatrixEuclidean n) :=
    Matrix.isSelfAdjoint_hilbertMatrixEuclidean n
  have h2 := hpol (T.comp (ContinuousLinearMap.adjoint T)) hT_sa
  have h2' := hpol (Matrix.hilbertMatrixEuclidean n) hH_sa
  rw [hdiag (u + v), hdiag u, hdiag v] at h2
  change 2 * ⟪u, (T.comp (ContinuousLinearMap.adjoint T)) v⟫_ℝ =
    ⟪u + v, Matrix.hilbertMatrixEuclidean n (u + v)⟫_ℝ -
      ⟪u, Matrix.hilbertMatrixEuclidean n u⟫_ℝ -
      ⟪v, Matrix.hilbertMatrixEuclidean n v⟫_ℝ at h2
  linarith

/-- The singular values of $P_n B^{(H)} : L^2(0, 1) \to \ell^2(\mathbb{N})$ agree with those of
the truncated operator $\pi_n B^{(H)} : L^2(0, 1) \to \ell^2_n$. -/
theorem singularValue_seqCoordProjOp_comp_hausdorffMomentOp_eq (n k : ℕ) :
    (seqCoordProjOp n ∘L hausdorffMomentOp).singularValue k =
      ((seqTruncProj n).comp hausdorffMomentOp).singularValue k := by
  let T : L2Unit →L[ℝ] EuclideanSpace ℝ (Fin n) := (seqTruncProj n).comp hausdorffMomentOp
  have hfac : seqCoordProjOp n ∘L hausdorffMomentOp = (seqTruncEmbed n).comp T := by
    ext x m
    simp [T, seqCoordProjOp_def]
  refine le_antisymm ?_ ?_
  · rw [hfac]
    calc ((seqTruncEmbed n).comp T).singularValue k
        ≤ ‖seqTruncEmbed n‖₊ * T.singularValue k :=
          (seqTruncEmbed n).singularValue_comp_le_left T k
      _ ≤ 1 * T.singularValue k := by
          gcongr
          exact_mod_cast norm_seqTruncEmbed_le n
      _ = T.singularValue k := one_mul _
  · have hleft : T = (seqTruncProj n).comp (seqCoordProjOp n ∘L hausdorffMomentOp) := by
      rw [hfac, ← ContinuousLinearMap.comp_assoc, seqTruncProj_comp_seqTruncEmbed_eq_id,
        ContinuousLinearMap.id_comp]
    have hcomp := (seqTruncProj n).singularValue_comp_le_left
      (seqCoordProjOp n ∘L hausdorffMomentOp) k
    rw [← hleft] at hcomp
    calc T.singularValue k
        ≤ ‖seqTruncProj n‖₊ * (seqCoordProjOp n ∘L hausdorffMomentOp).singularValue k := hcomp
      _ ≤ 1 * (seqCoordProjOp n ∘L hausdorffMomentOp).singularValue k := by
          gcongr
          exact_mod_cast norm_seqTruncProj_le n
      _ = (seqCoordProjOp n ∘L hausdorffMomentOp).singularValue k := one_mul _

/-- **Lemma 1 (IV), repaired (`\label{lem:PAQ}`, line 480)**:
For every $1 \le n$, the $n$-th ($0$-indexed: `(n - 1)`-st) singular value of $P_n B^{(H)}$ equals
$\|H_n^{-1}\|^{-1/2}$. -/
theorem singularValue_seqCoordProjOp_comp_hausdorffMomentOp_last {n : ℕ} (hn : 1 ≤ n) :
    ((seqCoordProjOp n ∘L hausdorffMomentOp).singularValue (n - 1) : ℝ) =
      ‖Ring.inverse (Matrix.hilbertMatrixEuclidean n)‖ ^ (-(1 / 2 : ℝ)) := by
  let T : L2Unit →L[ℝ] EuclideanSpace ℝ (Fin n) := (seqTruncProj n).comp hausdorffMomentOp
  have hsq : ((seqCoordProjOp n ∘L hausdorffMomentOp).singularValue (n - 1) : ℝ) ^ 2 =
      ‖Ring.inverse (Matrix.hilbertMatrixEuclidean n)‖⁻¹ := by
    rw [singularValue_seqCoordProjOp_comp_hausdorffMomentOp_eq]
    have hgram := ContinuousLinearMap.singularValue_self_comp_adjoint T (n - 1)
    have hgram_r : ((T.comp (ContinuousLinearMap.adjoint T)).singularValue (n - 1) : ℝ) =
        (T.singularValue (n - 1) : ℝ) ^ 2 := by
      exact_mod_cast hgram
    rw [← hgram_r, seqTruncProj_comp_hausdorffMomentOp_comp_adjoint,
      Matrix.singularValue_hilbertMatrixEuclidean_last hn]
  have hinv_pos : 0 < ‖Ring.inverse (Matrix.hilbertMatrixEuclidean n)‖ :=
    lt_of_lt_of_le zero_lt_one (Matrix.one_le_norm_inv_hilbertMatrixEuclidean hn)
  have hsv_nn : 0 ≤ ((seqCoordProjOp n ∘L hausdorffMomentOp).singularValue (n - 1) : ℝ) :=
    NNReal.coe_nonneg _
  have hrhs_nn : 0 ≤ ‖Ring.inverse (Matrix.hilbertMatrixEuclidean n)‖ ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg hinv_pos.le _
  have hrhs_sq : (‖Ring.inverse (Matrix.hilbertMatrixEuclidean n)‖ ^ (-(1 / 2 : ℝ))) ^ 2 =
      ‖Ring.inverse (Matrix.hilbertMatrixEuclidean n)‖⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hinv_pos.le]
    norm_num [Real.rpow_neg_one]
  exact le_antisymm
    (le_of_sq_le_sq (hsq.trans hrhs_sq.symm).le hrhs_nn)
    (le_of_sq_le_sq (hrhs_sq.trans hsq.symm).le hsv_nn)

/-- Strict positivity of `((seqCoordProjOp n ∘L hausdorffMomentOp).singularValue (n - 1) : ℝ)` for
all $1 \le n$. -/
theorem singularValue_seqCoordProjOp_comp_hausdorffMomentOp_last_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < ((seqCoordProjOp n ∘L hausdorffMomentOp).singularValue (n - 1) : ℝ) := by
  rw [singularValue_seqCoordProjOp_comp_hausdorffMomentOp_last hn]
  have hinv_pos : 0 < ‖Ring.inverse (Matrix.hilbertMatrixEuclidean n)‖ :=
    lt_of_lt_of_le zero_lt_one (Matrix.one_le_norm_inv_hilbertMatrixEuclidean hn)
  exact Real.rpow_pos_of_pos hinv_pos _

/-- **Source Erratum Counterexample (`\label{lem:PAQ}`, lines 480–481)**:
At $n = 2$, $\sigma_2(P_2 B^{(H)}) = \|H_2^{-1}\|^{-1/2} < 1 < \|H_2^{-1}\|^{1/2}$, refuting the
sign in the exponent of the paper's stated identity $\sigma_n(P_n B) = \|H_n^{-1}\|^{1/2}$. -/
theorem counterexample_lemma1_singularValue_two :
    ((seqCoordProjOp 2 ∘L hausdorffMomentOp).singularValue 1 : ℝ) ≠
      ‖Ring.inverse (Matrix.hilbertMatrixEuclidean 2)‖ ^ (1 / 2 : ℝ) := by
  have h2 := singularValue_seqCoordProjOp_comp_hausdorffMomentOp_last (by decide : 1 ≤ 2)
  norm_num at h2
  rw [h2]
  have hgt : 1 < ‖Ring.inverse (Matrix.hilbertMatrixEuclidean 2)‖ :=
    Matrix.hilbertMatrixEuclidean_two_inv_norm_gt_one.1
  have hlt1 : ‖Ring.inverse (Matrix.hilbertMatrixEuclidean 2)‖ ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hgt (by norm_num)
  have hgt1 : 1 < ‖Ring.inverse (Matrix.hilbertMatrixEuclidean 2)‖ ^ (1 / 2 : ℝ) :=
    Real.one_lt_rpow hgt (by norm_num)
  linarith

private lemma finrank_legendreSubspace (n : ℕ) :
    Module.finrank ℝ (Polynomial.legendreSubspace n) = n := by
  let b : Fin n → L2Unit := fun i ↦ Polynomial.shiftedLegendreHilbertBasis (i : ℕ)
  have hb_li : LinearIndependent ℝ b :=
    Polynomial.shiftedLegendreHilbertBasis.orthonormal.linearIndependent.comp
      Fin.val Fin.val_injective
  have hb_range : Set.range b =
      Polynomial.shiftedLegendreHilbertBasis '' (Finset.range n : Set ℕ) := by
    ext y
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Finset.mem_range, b]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨m, hm, hmy⟩ ↦ ⟨⟨m, hm⟩, hmy⟩⟩
  have hspan : Submodule.span ℝ (Set.range b) = Polynomial.legendreSubspace n := by
    rw [hb_range]
    rfl
  rw [← hspan, finrank_span_eq_card hb_li, Fintype.card_fin]

/-- **Lemma 1 (III) (`\label{lem:PAQ}`, lines 477–478)**:
For every $1 \le n$ and every $x \in L^2(0, 1)$,
$\|Q_n x\|_{L^2(0, 1)} \le \|P_n B^{(H)} x\|_{\ell^2} / \sigma_n(P_n B^{(H)})$. -/
theorem norm_legendreProjL_le_div_singularValue {n : ℕ} (hn : 1 ≤ n) (x : L2Unit) :
    ‖Polynomial.legendreProjL n x‖ ≤
      ‖seqCoordProjOp n (hausdorffMomentOp x)‖ /
        ((seqCoordProjOp n ∘L hausdorffMomentOp).singularValue (n - 1) : ℝ) := by
  let A : L2Unit →L[ℝ] SeqL2 := seqCoordProjOp n ∘L hausdorffMomentOp
  let V : Submodule ℝ L2Unit := Polynomial.legendreSubspace n
  let z : L2Unit := Polynomial.legendreProjL n x
  have hσ_pos : 0 < (A.singularValue (n - 1) : ℝ) :=
    singularValue_seqCoordProjOp_comp_hausdorffMomentOp_last_pos hn
  have hAz : A z = seqCoordProjOp n (hausdorffMomentOp x) := by
    have hI := DFunLike.congr_fun
      (seqCoordProjOp_comp_hausdorffMomentOp_comp_legendreProjL n) x
    simpa [A, z] using hI
  rw [← hAz, le_div_iff₀ hσ_pos]
  rcases eq_or_ne z 0 with hz0 | hz_ne
  · change ‖z‖ * _ ≤ _
    simp [hz0]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hz_mem : z ∈ V := Polynomial.legendreProjL_mem n x
    let zV : V := ⟨z, hz_mem⟩
    have hzV_ne : zV ≠ 0 := fun h ↦ hz_ne (congrArg Subtype.val h)
    let U_V : Submodule ℝ V := (ℝ ∙ zV)ᗮ
    let U : Submodule ℝ L2Unit := U_V.map V.subtype
    have hU_le_V : U ≤ V := Submodule.map_subtype_le V U_V
    have hU_finrank : Module.finrank ℝ U = n - 1 := by
      have hmap_eq : Module.finrank ℝ U = Module.finrank ℝ U_V :=
        (Submodule.equivMapOfInjective V.subtype Subtype.val_injective U_V).finrank_eq.symm
      have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ zV)
      rw [finrank_span_singleton hzV_ne, finrank_legendreSubspace n] at hadd
      dsimp only [U_V] at hmap_eq
      omega
    have hU_rank : Module.rank ℝ U ≤ ((n - 1 : ℕ) : Cardinal) := by
      rw [← Module.finrank_eq_rank, hU_finrank]
    let R : L2Unit →L[ℝ] SeqL2 := A ∘L U.starProjection
    have hR_rank : R.rank ≤ ((n - 1 : ℕ) : Cardinal) :=
      A.rank_comp_starProjection_le hU_rank
    have hσ_le : (A.singularValue (n - 1) : ℝ) ≤ ‖A - R‖ := by
      exact_mod_cast A.singularValue_le_nnnorm_sub hR_rank
    have hAR_le : ‖A - R‖ ≤ ‖A z‖ / ‖z‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
      let v : L2Unit := Polynomial.legendreProjL n y
      have hv_mem : v ∈ V := Polynomial.legendreProjL_mem n y
      have hv_norm : ‖v‖ ≤ ‖y‖ :=
        V.norm_starProjection_apply_le y
      have hAv : A v = A y := by
        have hI := DFunLike.congr_fun
          (seqCoordProjOp_comp_hausdorffMomentOp_comp_legendreProjL n) y
        simpa [A, v] using hI
      have hU_proj : U.starProjection y = U.starProjection v := by
        rw [← sub_eq_zero, ← map_sub]
        have horth : y - v ∈ Uᗮ := by
          intro u hu
          have hy_orth : y - v ∈ Vᗮ := V.sub_starProjection_mem_orthogonal y
          exact (Submodule.mem_orthogonal V (y - v)).1 hy_orth u (hU_le_V hu)
        have h0 := U.orthogonalProjectionOnto_apply_of_mem_orthogonal horth
        rw [Submodule.starProjection_apply, h0]
        rfl
      let w : L2Unit := v - (U.starProjection v : L2Unit)
      have hw_mem_V : w ∈ V := V.sub_mem hv_mem (hU_le_V (U.starProjection_apply_mem v))
      have hw_orth_U : w ∈ Uᗮ := U.sub_starProjection_mem_orthogonal v
      let wV : V := ⟨w, hw_mem_V⟩
      have hwV_orth : wV ∈ U_Vᗮ := by
        rw [Submodule.mem_orthogonal]
        intro uV huV
        have huU : (uV : L2Unit) ∈ U := ⟨uV, huV, rfl⟩
        exact (Submodule.mem_orthogonal U w).1 hw_orth_U (uV : L2Unit) huU
      have hwV_span : wV ∈ (ℝ ∙ zV) := by
        rwa [Submodule.orthogonal_orthogonal (ℝ ∙ zV)] at hwV_orth
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hwV_span
      have hw_eq : w = c • z := (congrArg Subtype.val hc).symm
      have hw_norm : ‖w‖ ≤ ‖y‖ := by
        have hw_le_v : ‖w‖ ≤ ‖v‖ := by
          have hsub : Uᗮ.starProjection v = w := Submodule.starProjection_orthogonal_val v
          rw [← hsub]
          exact Uᗮ.norm_starProjection_apply_le v
        exact hw_le_v.trans hv_norm
      have hdiff : (A - R) y = c • A z := by
        simp only [sub_apply, ContinuousLinearMap.comp_apply, R]
        rw [← hAv, hU_proj, ← map_sub]
        change A w = c • A z
        rw [hw_eq, map_smul]
      rw [hw_eq, norm_smul, Real.norm_eq_abs] at hw_norm
      rw [hdiff, norm_smul, Real.norm_eq_abs]
      calc |c| * ‖A z‖ = (‖A z‖ / ‖z‖) * (|c| * ‖z‖) := by
            field_simp [hz_pos.ne']
        _ ≤ (‖A z‖ / ‖z‖) * ‖y‖ :=
            mul_le_mul_of_nonneg_left hw_norm (by positivity)
    have hmul := mul_le_mul_of_nonneg_right (hσ_le.trans hAR_le) hz_pos.le
    rwa [div_mul_cancel₀ _ hz_pos.ne', mul_comm] at hmul

/-- **Lemma 1 consequence (`\label{lem:PAQ}`, lines 484–486, repaired exponent)**:
For every $1 \le n$ and every $x \in L^2(0, 1)$,
$\|Q_n x\|_{L^2(0, 1)} \le \|H_n^{-1}\|^{1/2} \|P_n B^{(H)} x\|_{\ell^2}$. -/
theorem norm_legendreProjL_le_rpow_norm_inv_hilbert_mul {n : ℕ} (hn : 1 ≤ n) (x : L2Unit) :
    ‖Polynomial.legendreProjL n x‖ ≤
      ‖Ring.inverse (Matrix.hilbertMatrixEuclidean n)‖ ^ (1 / 2 : ℝ) *
        ‖seqCoordProjOp n (hausdorffMomentOp x)‖ := by
  have h1 := norm_legendreProjL_le_div_singularValue hn x
  rw [singularValue_seqCoordProjOp_comp_hausdorffMomentOp_last hn] at h1
  have hinv_nn : 0 ≤ ‖Ring.inverse (Matrix.hilbertMatrixEuclidean n)‖ := norm_nonneg _
  refine h1.trans_eq ?_
  rw [div_eq_mul_inv, ← Real.rpow_neg hinv_nn, neg_neg, mul_comm]

/-- Exponential Legendre-projection stability bound (`\label{eq:firstsum}`, lines 567–573):
For every $1 \le n$ and every $x \in L^2(0, 1)$,
$\|Q_n x\|_{L^2(0, 1)} \le e^{2n} \|B^{(H)} x\|_{\ell^2}$. -/
theorem norm_legendreProjL_le_exp_two_mul {n : ℕ} (hn : 1 ≤ n) (x : L2Unit) :
    ‖Polynomial.legendreProjL n x‖ ≤ Real.exp (2 * (n : ℝ)) * ‖hausdorffMomentOp x‖ := by
  have h1 := norm_legendreProjL_le_rpow_norm_inv_hilbert_mul hn x
  have hinv_le : ‖Ring.inverse (Matrix.hilbertMatrixEuclidean n)‖ ≤ Real.exp (4 * (n : ℝ)) :=
    Matrix.norm_inv_hilbertMatrixEuclidean_le n
  have hrpow_le : ‖Ring.inverse (Matrix.hilbertMatrixEuclidean n)‖ ^ (1 / 2 : ℝ) ≤
      Real.exp (2 * (n : ℝ)) := by
    calc ‖Ring.inverse (Matrix.hilbertMatrixEuclidean n)‖ ^ (1 / 2 : ℝ)
        ≤ (Real.exp (4 * (n : ℝ))) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) hinv_le (by norm_num)
      _ = Real.exp (2 * (n : ℝ)) := by
          rw [← Real.exp_mul]
          congr 1
          ring
  calc ‖Polynomial.legendreProjL n x‖
      ≤ ‖Ring.inverse (Matrix.hilbertMatrixEuclidean n)‖ ^ (1 / 2 : ℝ) *
          ‖seqCoordProjOp n (hausdorffMomentOp x)‖ := h1
    _ ≤ Real.exp (2 * (n : ℝ)) * ‖hausdorffMomentOp x‖ :=
        mul_le_mul hrpow_le (norm_seqCoordProjOp_apply_le n _) (norm_nonneg _)
          (Real.exp_pos _).le

end Lemma1PAQ

end

end Papers.arxiv_2111_01036
