module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Hanin, "Random neural networks in the
   infinite width limit as Gaussian processes", arXiv:2107.01562,
   https://arxiv.org/abs/2107.01562, DOI: https://doi.org/10.1214/23-aap1933. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01562.NetworkDefs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Collective Observables, Moments, and Conditional Gaussian Laws

This module develops collective observables, `MemLp` integrability bounds, width-1 row marginal
invariance, and the conditional Gaussian law of the last layer given earlier parameters.

## Main declarations

- **Collective observables and output blocks**:
  `Papers.«arxiv-2107.01562».collectiveObs`,
  `Papers.«arxiv-2107.01562».measurable_collectiveObs`,
  `Papers.«arxiv-2107.01562».preActOut`,
  `Papers.«arxiv-2107.01562».preActOutBlock`,
  `Papers.«arxiv-2107.01562».condCovMatrix_eq_collectiveObs`,
  `Papers.«arxiv-2107.01562».tr_condCovMatrix_pow_le_collectiveObs`.
- **All-moments `MemLp` and row invariance**:
  `Papers.«arxiv-2107.01562».memLp_preAct_apply`,
  `Papers.«arxiv-2107.01562».memLp_poly_preAct_row`,
  `Papers.«arxiv-2107.01562».memLp_collectiveObs`,
  `Papers.«arxiv-2107.01562».integral_collectiveObs_eq_row`,
  `Papers.«arxiv-2107.01562».map_preActOut_row_eq_width_one`.
- **Conditional Gaussian law of the last layer**:
  `Papers.«arxiv-2107.01562».map_layerMeasure_preAct_eq_pi_multivariateGaussian`,
  `Papers.«arxiv-2107.01562».map_layerMeasure_preAct_row_eq_multivariateGaussian`,
  `Papers.«arxiv-2107.01562».charFun_map_layerMeasure_preAct_block`.

## Source correspondence

Formalizes the collective observable infrastructure and conditional Gaussian laws from Boris Hanin,
*Random Neural Networks in the Infinite Width Limit as Gaussian Processes*
(`NN_GP.tex`), Sections `S:Gaussian-proof` and `S:collective-proof`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace Papers.arxiv_2107_01562

/-! ### 1. Collective observables and output vector packaging -/

section CollectiveObs

/-- Collective observable at layer `d + 1`: the neuron average of a test function `f` applied to
the vector of pre-activations across an input family `x`. -/
noncomputable def collectiveObs (σ : ℝ → ℝ) (C_W : ℝ) {d : ℕ} (n : Fin (d + 2) → ℕ)
    {ι : Type*} (f : EuclideanSpace ℝ ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin (n 0))) (θ : NetParams n) : ℝ :=
  (1 / (n (Fin.last (d + 1)) : ℝ)) *
    ∑ i : Fin (n (Fin.last (d + 1))),
      f (WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) i)

theorem collectiveObs_def (σ : ℝ → ℝ) (C_W : ℝ) {d : ℕ} (n : Fin (d + 2) → ℕ)
    {ι : Type*} (f : EuclideanSpace ℝ ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin (n 0))) :
    collectiveObs σ C_W n f x = fun θ ↦
      (1 / (n (Fin.last (d + 1)) : ℝ)) *
        ∑ i : Fin (n (Fin.last (d + 1))),
          f (WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) i) := rfl

@[simp, grind =]
theorem collectiveObs_apply (σ : ℝ → ℝ) (C_W : ℝ) {d : ℕ} (n : Fin (d + 2) → ℕ)
    {ι : Type*} (f : EuclideanSpace ℝ ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin (n 0))) (θ : NetParams n) :
    collectiveObs σ C_W n f x θ =
      (1 / (n (Fin.last (d + 1)) : ℝ)) *
        ∑ i : Fin (n (Fin.last (d + 1))),
          f (WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) i) := rfl

/-- A collective observable is measurable in the network parameters whenever `σ` and `f` are
measurable. -/
theorem measurable_collectiveObs {σ : ℝ → ℝ} (hσ : Measurable σ) (C_W : ℝ) {d : ℕ}
    (n : Fin (d + 2) → ℕ) {ι : Type*} {f : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f)
    (x : ι → EuclideanSpace ℝ (Fin (n 0))) :
    Measurable (collectiveObs σ C_W n f x) := by
  rw [collectiveObs_def]
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
  refine hf.comp ((WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun α ↦ ?_))
  exact measurable_preAct_apply hσ C_W n (x α) i

/-- Collective observables are invariant under permutations of the last-layer output neurons. -/
theorem collectiveObs_permNetParams (σ : ℝ → ℝ) (C_W : ℝ) {d : ℕ} (n : Fin (d + 2) → ℕ)
    {ι : Type*} (f : EuclideanSpace ℝ ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin (n 0)))
    (e : Fin (n (Fin.last (d + 1))) ≃ Fin (n (Fin.last (d + 1)))) (θ : NetParams n) :
    collectiveObs σ C_W n f x (permNetParams e θ) = collectiveObs σ C_W n f x θ := by
  simp only [collectiveObs_apply, preAct_permNetParams]
  congr 1
  exact Equiv.sum_comp e fun i ↦ f (WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) i)

/-- Output pre-activations of a `fullWidths n₀ nOut w` network packaged as a `Fin nOut`-indexed
family of vectors in `EuclideanSpace ℝ ι`. -/
noncomputable def preActOut (σ : ℝ → ℝ) (C_W : ℝ) {d : ℕ} (n₀ nOut : ℕ) (w : Fin d → ℕ)
    {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin n₀)) (θ : NetParams (fullWidths n₀ nOut w))
    (i : Fin nOut) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun α ↦
    preAct σ C_W (fullWidths n₀ nOut w) θ (x α) (i.cast (fullWidths_last n₀ nOut w).symm)

theorem preActOut_def (σ : ℝ → ℝ) (C_W : ℝ) {d : ℕ} (n₀ nOut : ℕ) (w : Fin d → ℕ)
    {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin n₀)) (θ : NetParams (fullWidths n₀ nOut w)) :
    preActOut σ C_W n₀ nOut w x θ = fun i : Fin nOut ↦
      WithLp.toLp 2 fun α ↦
        preAct σ C_W (fullWidths n₀ nOut w) θ (x α)
          (i.cast (fullWidths_last n₀ nOut w).symm) := rfl

@[simp, grind =]
theorem preActOut_apply (σ : ℝ → ℝ) (C_W : ℝ) {d : ℕ} (n₀ nOut : ℕ) (w : Fin d → ℕ)
    {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin n₀)) (θ : NetParams (fullWidths n₀ nOut w))
    (i : Fin nOut) (α : ι) :
    preActOut σ C_W n₀ nOut w x θ i α =
      preAct σ C_W (fullWidths n₀ nOut w) θ (x α)
        (i.cast (fullWidths_last n₀ nOut w).symm) := rfl

/-- `preActOut` is measurable in `θ` when `σ` is measurable. -/
theorem measurable_preActOut {σ : ℝ → ℝ} (hσ : Measurable σ) (C_W : ℝ) {d : ℕ} (n₀ nOut : ℕ)
    (w : Fin d → ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin n₀)) :
    Measurable (preActOut σ C_W n₀ nOut w x) :=
  measurable_pi_iff.mpr fun _ ↦ (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun α ↦ measurable_preAct_apply hσ C_W (fullWidths n₀ nOut w) (x α) _)

/-- Output pre-activations of a `fullWidths n₀ nOut w` network packaged as a single vector in
`EuclideanSpace ℝ (Fin nOut × ι)`. -/
noncomputable def preActOutBlock (σ : ℝ → ℝ) (C_W : ℝ) {d : ℕ} (n₀ nOut : ℕ) (w : Fin d → ℕ)
    {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin n₀)) (θ : NetParams (fullWidths n₀ nOut w)) :
    EuclideanSpace ℝ (Fin nOut × ι) :=
  WithLp.toLp 2 fun p : Fin nOut × ι ↦ preActOut σ C_W n₀ nOut w x θ p.1 p.2

theorem preActOutBlock_def (σ : ℝ → ℝ) (C_W : ℝ) {d : ℕ} (n₀ nOut : ℕ) (w : Fin d → ℕ)
    {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin n₀)) :
    preActOutBlock σ C_W n₀ nOut w x = fun θ ↦
      WithLp.toLp 2 fun p : Fin nOut × ι ↦ preActOut σ C_W n₀ nOut w x θ p.1 p.2 := rfl

@[simp, grind =]
theorem preActOutBlock_apply (σ : ℝ → ℝ) (C_W : ℝ) {d : ℕ} (n₀ nOut : ℕ) (w : Fin d → ℕ)
    {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin n₀)) (θ : NetParams (fullWidths n₀ nOut w))
    (p : Fin nOut × ι) :
    preActOutBlock σ C_W n₀ nOut w x θ p = preActOut σ C_W n₀ nOut w x θ p.1 p.2 := rfl

/-- `preActOutBlock` is measurable in `θ` when `σ` is measurable. -/
theorem measurable_preActOutBlock {σ : ℝ → ℝ} (hσ : Measurable σ) (C_W : ℝ) {d : ℕ} (n₀ nOut : ℕ)
    (w : Fin d → ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin n₀)) :
    Measurable (preActOutBlock σ C_W n₀ nOut w x) :=
  (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun p ↦ by
    simpa only [preActOut_apply] using
      measurable_preAct_apply hσ C_W (fullWidths n₀ nOut w) (x p.2) _)

/-- Rewrite `collectiveObs` on `fullWidths n₀ nOut w` using `preActOut`. -/
theorem collectiveObs_fullWidths_eq_preActOut (σ : ℝ → ℝ) (C_W : ℝ) {d : ℕ} (n₀ nOut : ℕ)
    (w : Fin d → ℕ) {ι : Type*} (f : EuclideanSpace ℝ ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin n₀)) (θ : NetParams (fullWidths n₀ nOut w)) :
    collectiveObs σ C_W (fullWidths n₀ nOut w) f x θ =
      (1 / (nOut : ℝ)) * ∑ i : Fin nOut, f (preActOut σ C_W n₀ nOut w x θ i) := by
  dsimp only [collectiveObs]
  have h1 : (1 / (fullWidths n₀ nOut w (Fin.last (d + 1)) : ℝ)) = 1 / (nOut : ℝ) := by
    rw [fullWidths_last]
  rw [h1]
  congr 1
  refine (Finset.sum_equiv (finCongr (fullWidths_last n₀ nOut w).symm)
    (by simp) (fun i _ ↦ ?_)).symm
  rfl

/-- Every entry of `condCovMatrix` is a collective observable when the layer width is positive. -/
theorem condCovMatrix_eq_collectiveObs (σ : ℝ → ℝ) (C_W : ℝ) (C_b : ℝ≥0) {d : ℕ}
    (n : Fin (d + 2) → ℕ) (hn : 0 < n (Fin.last (d + 1))) (θ : NetParams n) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin (n 0))) (α β : ι) :
    condCovMatrix σ C_W C_b n θ x α β =
      collectiveObs σ C_W n (fun z : EuclideanSpace ℝ ι ↦ (C_b : ℝ) + C_W * σ (z α) * σ (z β))
        x θ := by
  rw [condCovMatrix_apply, collectiveObs_apply]
  have hn_ne : (n (Fin.last (d + 1)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_add, ← mul_assoc, one_div, inv_mul_cancel₀ hn_ne, one_mul]
  congr 1
  have hsum_eq :
      ∑ i : Fin (n (Fin.last (d + 1))),
        C_W * σ (preAct σ C_W n θ (x α) i) * σ (preAct σ C_W n θ (x β) i) =
      C_W * ∑ i : Fin (n (Fin.last (d + 1))),
        σ (preAct σ C_W n θ (x α) i) * σ (preAct σ C_W n θ (x β) i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  change _ = (n (Fin.last (d + 1)) : ℝ)⁻¹ *
    ∑ i : Fin (n (Fin.last (d + 1))),
      C_W * σ (preAct σ C_W n θ (x α) i) * σ (preAct σ C_W n θ (x β) i)
  rw [hsum_eq]
  ring

/-- Polynomial-in-trace bound via Jensen's inequality: `(tr Σ)^r` is bounded by a collective
observable of the diagonal post-activations when `0 < n (Fin.last (d + 1))` and `0 ≤ C_W`. -/
theorem tr_condCovMatrix_pow_le_collectiveObs (σ : ℝ → ℝ) {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0)
    {d : ℕ} (n : Fin (d + 2) → ℕ) (hn : 0 < n (Fin.last (d + 1))) (θ : NetParams n)
    {ι : Type*} [Fintype ι] (x : ι → EuclideanSpace ℝ (Fin (n 0))) (r : ℕ) :
    (∑ α : ι, condCovMatrix σ C_W C_b n θ x α α) ^ r ≤
      collectiveObs σ C_W n
        (fun z : EuclideanSpace ℝ ι ↦ (∑ α : ι, ((C_b : ℝ) + C_W * σ (z α) ^ 2)) ^ r) x θ := by
  let m : ℕ := n (Fin.last (d + 1))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hn
  let y : Fin m → ℝ := fun j ↦ ∑ α : ι, ((C_b : ℝ) + C_W * σ (preAct σ C_W n θ (x α) j) ^ 2)
  have htr_eq : ∑ α : ι, condCovMatrix σ C_W C_b n θ x α α =
      ∑ j : Fin m, ((1 / (m : ℝ)) * y j) := by
    have hα : ∀ α : ι, condCovMatrix σ C_W C_b n θ x α α =
        ∑ j : Fin m, (1 / (m : ℝ)) * ((C_b : ℝ) + C_W * σ (preAct σ C_W n θ (x α) j) ^ 2) := by
      intro α
      rw [condCovMatrix_apply, Finset.mul_sum]
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, one_div]
      rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by rw [sq]; ring
    simp_rw [hα]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [y, Finset.mul_sum]
  have hy_nn : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ y j := fun j _ ↦
    Finset.sum_nonneg fun α _ ↦ add_nonneg C_b.coe_nonneg (mul_nonneg hCW (sq_nonneg _))
  have hw_nn : ∀ j ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) ≤ 1 / (m : ℝ) :=
    fun _ _ ↦ by positivity
  have hw_sum : ∑ _j ∈ (Finset.univ : Finset (Fin m)), (1 / (m : ℝ)) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ hm_pos.ne'
  calc (∑ α : ι, condCovMatrix σ C_W C_b n θ x α α) ^ r
      = (∑ j : Fin m, (1 / (m : ℝ)) * y j) ^ r := by rw [htr_eq]
    _ ≤ ∑ j : Fin m, (1 / (m : ℝ)) * y j ^ r :=
        Real.pow_arith_mean_le_arith_mean_pow Finset.univ _ y hw_nn hw_sum hy_nn r
    _ = collectiveObs σ C_W n
          (fun z : EuclideanSpace ℝ ι ↦ (∑ α : ι, ((C_b : ℝ) + C_W * σ (z α) ^ 2)) ^ r) x θ := by
        rw [collectiveObs_apply, ← Finset.mul_sum]

end CollectiveObs

/-! ### 2. All-moments `MemLp` bounds and row marginal invariance -/

section MomentsAndRowInvariance

theorem memLp_poly_of_memLp_all {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {g : ℝ → ℝ} (hg_meas : Measurable g) {C : ℝ} {k : ℕ}
    (hg_bound : ∀ u : ℝ, |g u| ≤ C * (1 + |u| ^ k)) {h : Ω → ℝ}
    (hh : ∀ q : ℕ, MemLp h q ν) (p : ℕ) :
    MemLp (fun ω ↦ g (h ω)) p ν := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ g (h ω)) ν :=
    (hg_meas.comp_aemeasurable (hh 1).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp
  · simpa only [Nat.cast_zero] using memLp_zero_iff_aestronglyMeasurable.mpr hmeas
  · have hC : 0 ≤ C := by
      have h0 : (0 : ℝ) ≤ C * (1 + |(0 : ℝ)| ^ k) := (abs_nonneg _).trans (hg_bound 0)
      exact nonneg_of_mul_nonneg_left h0 (by positivity)
    rw [← integrable_norm_rpow_iff hmeas (Nat.cast_ne_zero.mpr hp) (ENNReal.natCast_ne_top p)]
    have hpk_int : Integrable (fun ω ↦ |h ω| ^ (k * p)) ν := by
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · refine ((hh (k * p)).integrable_norm_pow (mul_ne_zero hk hp)).congr (.of_forall fun ω ↦ ?_)
        dsimp only; rw [Real.norm_eq_abs]
    have hdom_int : Integrable (fun ω ↦ C ^ p * 2 ^ p * (1 + |h ω| ^ (k * p))) ν :=
      ((integrable_const (1 : ℝ)).add hpk_int).const_mul _
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
    refine hdom_int.mono' (hmeas.norm.pow p) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_abs]
    have h1 : (1 + |h ω| ^ k) ^ p ≤ 2 ^ p * (1 + |h ω| ^ (k * p)) := by
      rcases le_total (|h ω| ^ k) 1 with hx | hx
      · calc (1 + |h ω| ^ k) ^ p ≤ (2 : ℝ) ^ p := by gcongr; linarith
          _ = 2 ^ p * 1 := (mul_one _).symm
          _ ≤ 2 ^ p * (1 + |h ω| ^ (k * p)) := by
              gcongr; linarith [pow_nonneg (abs_nonneg (h ω)) (k * p)]
      · calc (1 + |h ω| ^ k) ^ p ≤ (2 * |h ω| ^ k) ^ p := by gcongr; linarith
          _ = 2 ^ p * |h ω| ^ (k * p) := by rw [mul_pow, ← pow_mul]
          _ ≤ 2 ^ p * (1 + |h ω| ^ (k * p)) := by gcongr; linarith
    calc |g (h ω)| ^ p ≤ (C * (1 + |h ω| ^ k)) ^ p := pow_le_pow_left₀ (abs_nonneg _) (hg_bound _) p
      _ = C ^ p * (1 + |h ω| ^ k) ^ p := mul_pow C _ p
      _ ≤ C ^ p * (2 ^ p * (1 + |h ω| ^ (k * p))) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hC p)
      _ = C ^ p * 2 ^ p * (1 + |h ω| ^ (k * p)) := by ring

private theorem memLp_prod_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    {f : α → ℝ} {g : β → ℝ} (hf : ∀ q : ℕ, MemLp f q μ) (hg : ∀ q : ℕ, MemLp g q ν) (p : ℕ) :
    MemLp (fun z : α × β ↦ f z.1 * g z.2) p (μ.prod ν) := by
  have hmeas : AEStronglyMeasurable (fun z : α × β ↦ f z.1 * g z.2) (μ.prod ν) :=
    ((hf 1).aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      ((hg 1).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  rcases eq_or_ne p 0 with rfl | hp
  · simpa only [Nat.cast_zero] using memLp_zero_iff_aestronglyMeasurable.mpr hmeas
  · rw [← integrable_norm_rpow_iff hmeas (Nat.cast_ne_zero.mpr hp) (ENNReal.natCast_ne_top p)]
    refine (((hf p).integrable_norm_pow hp).mul_prod
      ((hg p).integrable_norm_pow hp)).congr (.of_forall fun z ↦ ?_)
    dsimp only; rw [ENNReal.toReal_natCast, Real.rpow_natCast, norm_mul, mul_pow]

/-- Every pre-activation coordinate belongs to `L^p(netMeasure μ₁ μDeep C_b n)` for all `p : ℕ`
under polynomial-growth activations and all-moments weight distributions. -/
theorem memLp_preAct_apply {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep) (C_W : ℝ) (C_b : ℝ≥0) :
    ∀ {d : ℕ} (n : Fin (d + 2) → ℕ) (x : EuclideanSpace ℝ (Fin (n 0)))
      (i : Fin (n (Fin.last (d + 1)))) (p : ℕ),
      MemLp (fun θ : NetParams n ↦ preAct σ C_W n θ x i) p (netMeasure μ₁ μDeep C_b n)
  | 0, n, x, i, p => by
    have := hμ₁.isProbabilityMeasure
    have := hμDeep.isProbabilityMeasure
    have hbias : MemLp (fun θ : NetParams n ↦ θ.2 i) p (netMeasure μ₁ μDeep C_b n) := by
      rw [netMeasure_zero, layerMeasure_def]
      exact (memLp_id_gaussianReal' (p : ℝ≥0∞) (by simp)).comp_measurePreserving <|
        (MeasureTheory.measurePreserving_eval (fun _ ↦ gaussianReal 0 C_b) i).comp
          MeasureTheory.measurePreserving_snd
    have hweight : ∀ j : Fin (n 0),
        MemLp (fun θ : NetParams n ↦ θ.1 i j) p (netMeasure μ₁ μDeep C_b n) := fun j ↦ by
      rw [netMeasure_zero, layerMeasure_def]
      exact (hμ₁.2.2.2 p).comp_measurePreserving <|
        (MeasureTheory.measurePreserving_eval (fun _ ↦ μ₁) j).comp <|
          (MeasureTheory.measurePreserving_eval (fun _ ↦ Measure.pi fun _ ↦ μ₁) i).comp
            MeasureTheory.measurePreserving_fst
    have hsum : MemLp (fun θ : NetParams n ↦ ∑ j : Fin (n 0), θ.1 i j * x j) p
        (netMeasure μ₁ μDeep C_b n) := memLp_finsetSum _ fun j _ ↦ (hweight j).mul_const (x j)
    refine (hbias.add (hsum.const_mul (Real.sqrt (C_W / (n 0 : ℝ))))).ae_eq (.of_forall fun θ ↦ ?_)
    simp only [Pi.add_apply, preAct_zero_apply]
  | d + 1, n, x, i, p => by
    have := hμ₁.isProbabilityMeasure
    have := hμDeep.isProbabilityMeasure
    obtain ⟨Cσ, kσ, _, hσ_bound⟩ := hσ.exists_nat_poly_bound
    have hbias : MemLp (fun θ : NetParams n ↦ θ.2.2 i) p (netMeasure μ₁ μDeep C_b n) := by
      rw [netMeasure_succ, layerMeasure_def]
      exact (memLp_id_gaussianReal' (p : ℝ≥0∞) (by simp)).comp_measurePreserving <|
        (MeasureTheory.measurePreserving_eval (fun _ ↦ gaussianReal 0 C_b) i).comp <|
          MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_snd
    have hterm : ∀ j : Fin (n (Fin.last (d + 1)).castSucc),
        MemLp (fun θ : NetParams n ↦
          θ.2.1 i j * σ (preAct σ C_W (Fin.init n) θ.1 x j)) p (netMeasure μ₁ μDeep C_b n) := by
      intro j
      have hw : ∀ q : ℕ, MemLp (fun θ₂ : LayerParams (n (Fin.last (d + 1)).castSucc)
          (n (Fin.last (d + 2))) ↦ θ₂.1 i j) q
          (layerMeasure μDeep C_b (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2)))) :=
        fun q ↦ by
          rw [layerMeasure_def]
          exact (hμDeep.2.2.2 q).comp_measurePreserving <|
            (MeasureTheory.measurePreserving_eval (fun _ ↦ μDeep) j).comp <|
              (MeasureTheory.measurePreserving_eval
                (fun _ ↦ Measure.pi fun _ ↦ μDeep) i).comp
                MeasureTheory.measurePreserving_fst
      have hact : ∀ q : ℕ, MemLp (fun θ₁ : NetParams (Fin.init n) ↦
          σ (preAct σ C_W (Fin.init n) θ₁ x j)) q (netMeasure μ₁ μDeep C_b (Fin.init n)) :=
        fun q ↦ memLp_poly_of_memLp_all hσ.measurable hσ_bound
          (memLp_preAct_apply hσ hμ₁ hμDeep C_W C_b (Fin.init n) x j) q
      rw [netMeasure_succ]
      exact (memLp_prod_mul hact hw p).ae_eq (.of_forall fun θ ↦ mul_comm _ _)
    have hsum : MemLp (fun θ : NetParams n ↦
        ∑ j : Fin (n (Fin.last (d + 1)).castSucc),
          θ.2.1 i j * σ (preAct σ C_W (Fin.init n) θ.1 x j)) p
        (netMeasure μ₁ μDeep C_b n) :=
      memLp_finsetSum Finset.univ fun j _ ↦ hterm j
    refine (hbias.add (hsum.const_mul
      (Real.sqrt (C_W / (n (Fin.last (d + 1)).castSucc : ℝ))))).ae_eq (.of_forall fun θ ↦ ?_)
    simp only [Pi.add_apply, preAct_succ_apply]

/-- Any measurable polynomially bounded function of a neuron's pre-activation vector across `ι`
belongs to `L^p(netMeasure μ₁ μDeep C_b n)` for every `p : ℕ`. -/
theorem memLp_poly_preAct_row {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep) (C_W : ℝ) (C_b : ℝ≥0) {d : ℕ}
    (n : Fin (d + 2) → ℕ) {ι : Type*} [Fintype ι] (x : ι → EuclideanSpace ℝ (Fin (n 0)))
    (i : Fin (n (Fin.last (d + 1)))) {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    {C : ℝ} {k : ℕ} (hf_bound : ∀ z, |f z| ≤ C * (1 + ‖z‖ ^ k)) (p : ℕ) :
    MemLp (fun θ : NetParams n ↦ f (WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) i)) p
      (netMeasure μ₁ μDeep C_b n) := by
  have := hμ₁.isProbabilityMeasure
  have := hμDeep.isProbabilityMeasure
  let row : NetParams n → EuclideanSpace ℝ ι :=
    fun θ ↦ WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) i
  have hrow_meas : Measurable row := (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun α ↦ measurable_preAct_apply hσ.measurable C_W n (x α) i)
  have hf_aem : AEStronglyMeasurable (fun θ ↦ f (row θ)) (netMeasure μ₁ μDeep C_b n) :=
    (hf_meas.comp hrow_meas).aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp
  · simpa only [Nat.cast_zero] using memLp_zero_iff_aestronglyMeasurable.mpr hf_aem
  · have hC : 0 ≤ C := by
      have h0 : (0 : ℝ) ≤ C * (1 + ‖(0 : EuclideanSpace ℝ ι)‖ ^ k) :=
        (abs_nonneg _).trans (hf_bound 0)
      exact nonneg_of_mul_nonneg_left h0 (by positivity)
    rw [← integrable_norm_rpow_iff hf_aem (Nat.cast_ne_zero.mpr hp) (ENNReal.natCast_ne_top p)]
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
    rcases isEmpty_or_nonempty ι with hι | hι
    · refine (integrable_const (C ^ p * 2 ^ p)).mono' (hf_aem.norm.pow p) (.of_forall fun θ ↦ ?_)
      have hnorm0 : ‖row θ‖ = 0 := by simp [Subsingleton.elim (row θ) 0]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_abs]
      calc |f (row θ)| ^ p ≤ (C * (1 + ‖row θ‖ ^ k)) ^ p :=
            pow_le_pow_left₀ (abs_nonneg _) (hf_bound _) p
        _ ≤ (C * 2) ^ p := by
            rw [hnorm0]
            have h0k : (0 : ℝ) ^ k ≤ 1 := by cases k <;> simp
            exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hC) p
        _ = C ^ p * 2 ^ p := mul_pow C 2 p
    · let N : ℕ := Fintype.card ι
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      let M : ℕ := k * p
      have hcoord_int : ∀ α : ι,
          Integrable (fun θ ↦ preAct σ C_W n θ (x α) i ^ (2 * M))
            (netMeasure μ₁ μDeep C_b n) := fun α ↦ by
        rcases eq_or_ne M 0 with hM | hM
        · simp [hM]
        · have hmem := (memLp_preAct_apply hσ hμ₁ hμDeep C_W C_b n (x α) i
            (2 * M)).integrable_norm_pow (mul_ne_zero two_ne_zero hM)
          refine hmem.congr (.of_forall fun θ ↦ ?_)
          dsimp only; rw [Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
      have hdom_int : Integrable (fun θ ↦ C ^ p * 2 ^ p *
          (1 + (2 : ℝ) ^ M * (1 + (N : ℝ) ^ M *
            ∑ α : ι, preAct σ C_W n θ (x α) i ^ (2 * M)))) (netMeasure μ₁ μDeep C_b n) :=
        ((integrable_const (1 : ℝ)).add (((integrable_const (1 : ℝ)).add
          ((integrable_finsetSum _ fun α _ ↦ hcoord_int α).const_mul _)).const_mul _)).const_mul _
      refine hdom_int.mono' (hf_aem.norm.pow p) (.of_forall fun θ ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_abs]
      have hsq : ‖row θ‖ ^ 2 = ∑ α : ι, preAct σ C_W n θ (x α) i ^ 2 := by
        simp only [row, EuclideanSpace.real_norm_sq_eq]
      have hpow_jensen : (∑ α : ι, preAct σ C_W n θ (x α) i ^ 2) ^ M ≤
          (N : ℝ) ^ M * ∑ α : ι, preAct σ C_W n θ (x α) i ^ (2 * M) := by
        have hw_nn : ∀ _α ∈ (Finset.univ : Finset ι), (0 : ℝ) ≤ (N : ℝ)⁻¹ := fun _ _ ↦ by positivity
        have hw_sum : ∑ _α ∈ (Finset.univ : Finset ι), (N : ℝ)⁻¹ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
          exact mul_inv_cancel₀ hN_pos.ne'
        have hj := Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ ↦ (N : ℝ)⁻¹)
          (fun α ↦ preAct σ C_W n θ (x α) i ^ 2) hw_nn hw_sum
          (fun _ _ ↦ sq_nonneg _) M
        have h1 : (∑ α : ι, (N : ℝ)⁻¹ * preAct σ C_W n θ (x α) i ^ 2) ^ M =
            (N : ℝ)⁻¹ ^ M * (∑ α : ι, preAct σ C_W n θ (x α) i ^ 2) ^ M := by
          rw [← Finset.mul_sum, mul_pow]
        have h2 : ∑ α : ι, (N : ℝ)⁻¹ * (preAct σ C_W n θ (x α) i ^ 2) ^ M =
            (N : ℝ)⁻¹ * ∑ α : ι, preAct σ C_W n θ (x α) i ^ (2 * M) := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun α _ ↦ by rw [← pow_mul]
        rw [h1, h2] at hj
        have hsum_nn : 0 ≤ ∑ α : ι, preAct σ C_W n θ (x α) i ^ (2 * M) :=
          Finset.sum_nonneg fun α _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) M
        calc (∑ α : ι, preAct σ C_W n θ (x α) i ^ 2) ^ M
            = (N : ℝ) ^ M * ((N : ℝ)⁻¹ ^ M * (∑ α : ι, preAct σ C_W n θ (x α) i ^ 2) ^ M) := by
              rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hN_pos.ne', one_pow, one_mul]
          _ ≤ (N : ℝ) ^ M * ((N : ℝ)⁻¹ * ∑ α : ι, preAct σ C_W n θ (x α) i ^ (2 * M)) :=
              mul_le_mul_of_nonneg_left hj (pow_nonneg hN_pos.le M)
          _ ≤ (N : ℝ) ^ M * (1 * ∑ α : ι, preAct σ C_W n θ (x α) i ^ (2 * M)) := by
              have hinv_le : (N : ℝ)⁻¹ ≤ 1 :=
                inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
              gcongr
          _ = (N : ℝ) ^ M * ∑ α : ι, preAct σ C_W n θ (x α) i ^ (2 * M) := by rw [one_mul]
      have h1_le : (1 + ‖row θ‖ ^ k) ^ p ≤ 2 ^ p * (1 + (2 : ℝ) ^ M *
          (1 + (N : ℝ) ^ M * ∑ α : ι, preAct σ C_W n θ (x α) i ^ (2 * M))) := by
        have hstep1 : (1 + ‖row θ‖ ^ k) ^ p ≤ 2 ^ p * (1 + ‖row θ‖ ^ M) := by
          rcases le_total (‖row θ‖ ^ k) 1 with hx | hx
          · calc (1 + ‖row θ‖ ^ k) ^ p ≤ (2 : ℝ) ^ p := by gcongr; linarith
              _ = 2 ^ p * 1 := (mul_one _).symm
              _ ≤ 2 ^ p * (1 + ‖row θ‖ ^ M) := by
                  gcongr; linarith [pow_nonneg (norm_nonneg (row θ)) M]
          · calc (1 + ‖row θ‖ ^ k) ^ p ≤ (2 * ‖row θ‖ ^ k) ^ p := by gcongr; linarith
              _ = 2 ^ p * ‖row θ‖ ^ M := by rw [mul_pow, ← pow_mul]
              _ ≤ 2 ^ p * (1 + ‖row θ‖ ^ M) := by gcongr; linarith
        have hstep2 : ‖row θ‖ ^ M ≤ (1 + ‖row θ‖ ^ 2) ^ M :=
          pow_le_pow_left₀ (norm_nonneg _) (by nlinarith [sq_nonneg (‖row θ‖ - 1 / 2)]) M
        have hstep3 : (1 + ‖row θ‖ ^ 2) ^ M ≤ 2 ^ M * (1 + ‖row θ‖ ^ (2 * M)) := by
          rcases le_total (‖row θ‖ ^ 2) 1 with hx | hx
          · calc (1 + ‖row θ‖ ^ 2) ^ M ≤ (2 : ℝ) ^ M := by gcongr; linarith
              _ = 2 ^ M * 1 := (mul_one _).symm
              _ ≤ 2 ^ M * (1 + ‖row θ‖ ^ (2 * M)) := by
                  gcongr; linarith [pow_nonneg (norm_nonneg (row θ)) (2 * M)]
          · calc (1 + ‖row θ‖ ^ 2) ^ M ≤ (2 * ‖row θ‖ ^ 2) ^ M := by gcongr; linarith
              _ = 2 ^ M * ‖row θ‖ ^ (2 * M) := by rw [mul_pow, ← pow_mul]
              _ ≤ 2 ^ M * (1 + ‖row θ‖ ^ (2 * M)) := by gcongr; linarith
        have hstep4 : ‖row θ‖ ^ (2 * M) = (∑ α : ι, preAct σ C_W n θ (x α) i ^ 2) ^ M := by
          rw [pow_mul, hsq]
        calc (1 + ‖row θ‖ ^ k) ^ p ≤ 2 ^ p * (1 + ‖row θ‖ ^ M) := hstep1
          _ ≤ 2 ^ p * (1 + 2 ^ M * (1 + ‖row θ‖ ^ (2 * M))) := by
              gcongr; exact hstep2.trans hstep3
          _ ≤ 2 ^ p * (1 + 2 ^ M * (1 + (N : ℝ) ^ M *
                ∑ α : ι, preAct σ C_W n θ (x α) i ^ (2 * M))) := by
              rw [hstep4]; gcongr
      calc |f (row θ)| ^ p ≤ (C * (1 + ‖row θ‖ ^ k)) ^ p :=
            pow_le_pow_left₀ (abs_nonneg _) (hf_bound _) p
        _ = C ^ p * (1 + ‖row θ‖ ^ k) ^ p := mul_pow C _ p
        _ ≤ C ^ p * (2 ^ p * (1 + (2 : ℝ) ^ M * (1 + (N : ℝ) ^ M *
              ∑ α : ι, preAct σ C_W n θ (x α) i ^ (2 * M)))) :=
            mul_le_mul_of_nonneg_left h1_le (pow_nonneg hC p)
        _ = C ^ p * 2 ^ p * (1 + (2 : ℝ) ^ M * (1 + (N : ℝ) ^ M *
              ∑ α : ι, preAct σ C_W n θ (x α) i ^ (2 * M))) := by ring

/-- Every collective observable of a measurable polynomially bounded function belongs to
`L^p(netMeasure μ₁ μDeep C_b n)` for all `p : ℕ`. -/
theorem memLp_collectiveObs {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep) (C_W : ℝ) (C_b : ℝ≥0) {d : ℕ}
    (n : Fin (d + 2) → ℕ) {ι : Type*} [Fintype ι] (x : ι → EuclideanSpace ℝ (Fin (n 0)))
    {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    {C : ℝ} {k : ℕ} (hf_bound : ∀ z, |f z| ≤ C * (1 + ‖z‖ ^ k)) (p : ℕ) :
    MemLp (collectiveObs σ C_W n f x) p (netMeasure μ₁ μDeep C_b n) := by
  rw [collectiveObs_def]
  exact (memLp_finsetSum _ fun i _ ↦
    memLp_poly_preAct_row hσ hμ₁ hμDeep C_W C_b n x i hf_meas hf_bound p).const_mul _

/-- Expectation of a collective observable equals the expectation of a single row when the output
width is positive. -/
theorem integral_collectiveObs_eq_row {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep) (C_W : ℝ) (C_b : ℝ≥0) {d : ℕ}
    (n : Fin (d + 2) → ℕ) (hn : 0 < n (Fin.last (d + 1))) {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin (n 0))) {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    {C : ℝ} {k : ℕ} (hf_bound : ∀ z, |f z| ≤ C * (1 + ‖z‖ ^ k)) :
    ∫ θ, collectiveObs σ C_W n f x θ ∂(netMeasure μ₁ μDeep C_b n) =
      ∫ θ, f (WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) ⟨0, hn⟩)
        ∂(netMeasure μ₁ μDeep C_b n) := by
  have := hμ₁.isProbabilityMeasure
  have := hμDeep.isProbabilityMeasure
  have hint : ∀ i : Fin (n (Fin.last (d + 1))),
      Integrable (fun θ ↦ f (WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) i))
        (netMeasure μ₁ μDeep C_b n) := fun i ↦ by
    simpa using (memLp_poly_preAct_row hσ hμ₁ hμDeep C_W C_b n x i hf_meas hf_bound 1).integrable
      (by simp)
  have heq : ∀ i : Fin (n (Fin.last (d + 1))),
      ∫ θ, f (WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) i) ∂(netMeasure μ₁ μDeep C_b n) =
        ∫ θ, f (WithLp.toLp 2 fun α ↦ preAct σ C_W n θ (x α) ⟨0, hn⟩)
          ∂(netMeasure μ₁ μDeep C_b n) := fun i ↦
    ((identDistrib_preAct_row hσ.measurable C_W μ₁ μDeep C_b n x i ⟨0, hn⟩).comp
      hf_meas).integral_eq
  rw [collectiveObs_def, integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i]
  simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n (Fin.last (d + 1)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hn_ne, one_mul]

theorem measurePreserving_layerMeasure_eval (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (C_b : ℝ≥0) {m k : ℕ} (i : Fin k) :
    MeasurePreserving (fun p : LayerParams m k ↦ (p.1 i, p.2 i)) (layerMeasure μ C_b m k)
      ((Measure.pi fun _ : Fin m ↦ μ).prod (gaussianReal 0 C_b)) := by
  have h1 := (measurePreserving_arrowProdEquivProdArrow (Fin m → ℝ) ℝ (Fin k)
    (fun _ ↦ Measure.pi fun _ : Fin m ↦ μ) (fun _ ↦ gaussianReal 0 C_b)).symm
  have h2 := measurePreserving_eval
    (fun _ : Fin k ↦ (Measure.pi fun _ : Fin m ↦ μ).prod (gaussianReal 0 C_b)) i
  rw [layerMeasure_def]
  have heq : (fun p : LayerParams m k ↦ (p.1 i, p.2 i)) =
      Function.eval i ∘ (MeasurableEquiv.arrowProdEquivProdArrow (Fin m → ℝ) ℝ (Fin k)).symm := by
    ext p <;> rfl
  rw [heq]
  exact h2.comp h1

theorem map_layerMeasure_single_row (C_W : ℝ) (μ₁ : Measure ℝ) [IsProbabilityMeasure μ₁]
    (C_b : ℝ≥0) {m k : ℕ} (i : Fin k) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin m)) :
    (layerMeasure μ₁ C_b m k).map
        (fun θ : LayerParams m k ↦ (WithLp.toLp 2 fun α ↦
          θ.2 i + Real.sqrt (C_W / (m : ℝ)) *
            ∑ j : Fin m, θ.1 i j * x α j : EuclideanSpace ℝ ι)) =
      ((Measure.pi fun _ : Fin m ↦ μ₁).prod (gaussianReal 0 C_b)).map
        (fun p : (Fin m → ℝ) × ℝ ↦ (WithLp.toLp 2 fun α ↦
          p.2 + Real.sqrt (C_W / (m : ℝ)) *
            ∑ j : Fin m, p.1 j * x α j : EuclideanSpace ℝ ι)) := by
  let g : (Fin m → ℝ) × ℝ → EuclideanSpace ℝ ι := fun p ↦ WithLp.toLp 2 fun α ↦
    p.2 + Real.sqrt (C_W / (m : ℝ)) * ∑ j : Fin m, p.1 j * x α j
  have hg : Measurable g := (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun α ↦
    measurable_snd.add (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp measurable_fst).mul measurable_const)))
  have mp := measurePreserving_layerMeasure_eval μ₁ C_b (m := m) i
  have heq : (fun θ : LayerParams m k ↦ (WithLp.toLp 2 fun α ↦
      θ.2 i + Real.sqrt (C_W / (m : ℝ)) *
        ∑ j : Fin m, θ.1 i j * x α j : EuclideanSpace ℝ ι)) =
      g ∘ fun p : LayerParams m k ↦ (p.1 i, p.2 i) := rfl
  rw [heq, ← Measure.map_map hg mp.measurable, mp.map_eq]

private theorem map_netMeasure_succ_row {σ : ℝ → ℝ} (hσ : Measurable σ) (C_W : ℝ)
    (μ₁ μDeep : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μDeep] (C_b : ℝ≥0)
    {d n₀ : ℕ} {n : Fin (d + 3) → ℕ} {nInit : Fin (d + 2) → ℕ} (hn : Fin.init n = nInit)
    (hn0 : n 0 = n₀) (hnInit0 : nInit 0 = n₀)
    (hk : 0 < n (Fin.last (d + 2))) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin n₀)) :
    (netMeasure μ₁ μDeep C_b n).map
        (fun θ ↦ (WithLp.toLp 2 fun α ↦
          preAct σ C_W n θ (WithLp.toLp 2 fun l ↦ x α (l.cast hn0)) ⟨0, hk⟩ :
          EuclideanSpace ℝ ι)) =
      ((netMeasure μ₁ μDeep C_b nInit).prod
          ((Measure.pi fun _ : Fin (nInit (Fin.last (d + 1))) ↦ μDeep).prod
            (gaussianReal 0 C_b))).map
        (fun p ↦ (WithLp.toLp 2 fun α ↦ p.2.2 +
          Real.sqrt (C_W / (nInit (Fin.last (d + 1)) : ℝ)) *
            ∑ j : Fin (nInit (Fin.last (d + 1))),
              p.2.1 j * σ (preAct σ C_W nInit p.1
                (WithLp.toLp 2 fun l ↦ x α (l.cast hnInit0)) j) :
            EuclideanSpace ℝ ι)) := by
  subst hn
  let rowFn : NetParams (Fin.init n) × ((Fin (n (Fin.last (d + 1)).castSucc) → ℝ) × ℝ) →
      EuclideanSpace ℝ ι :=
    fun p ↦ WithLp.toLp 2 fun α ↦ p.2.2 + Real.sqrt (C_W / (n (Fin.last (d + 1)).castSucc : ℝ)) *
      ∑ j : Fin (n (Fin.last (d + 1)).castSucc),
        p.2.1 j * σ (preAct σ C_W (Fin.init n) p.1
          (WithLp.toLp 2 fun l ↦ x α (l.cast hn0)) j)
  have hrowFn : Measurable rowFn := (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun α ↦ (measurable_snd.comp measurable_snd).add
      (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)).mul
          (hσ.comp ((measurable_preAct_apply hσ C_W (Fin.init n)
            (WithLp.toLp 2 fun l ↦ x α (l.cast hn0)) j).comp measurable_fst)))))
  have mp := (MeasurePreserving.id (netMeasure μ₁ μDeep C_b (Fin.init n))).prod
    (measurePreserving_layerMeasure_eval μDeep C_b
      (m := n (Fin.last (d + 1)).castSucc) ⟨0, hk⟩)
  have hmap_eq : (netMeasure μ₁ μDeep C_b n).map
        (fun θ ↦ (WithLp.toLp 2 fun α ↦
          preAct σ C_W n θ (WithLp.toLp 2 fun l ↦ x α (l.cast hn0)) ⟨0, hk⟩ :
          EuclideanSpace ℝ ι)) =
      ((netMeasure μ₁ μDeep C_b (Fin.init n)).prod
        (layerMeasure μDeep C_b (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2))))).map
        (rowFn ∘ Prod.map id fun p ↦ (p.1 ⟨0, hk⟩, p.2 ⟨0, hk⟩)) := by
    rw [netMeasure_succ]
    congr 1
  rw [hmap_eq, ← Measure.map_map hrowFn mp.measurable, mp.map_eq]
  exact congrArg (fun f ↦ Measure.map f _) rfl

/-- Marginal distribution of row `0` of `preActOut` under `netMeasure` is independent of the
output width `k ≥ 1`. -/
theorem map_preActOut_row_eq_width_one {σ : ℝ → ℝ} (hσ : Measurable σ) (C_W : ℝ)
    (μ₁ μDeep : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μDeep] (C_b : ℝ≥0) :
    ∀ {d : ℕ} (n₀ k : ℕ) (hk : 0 < k) (w : Fin d → ℕ) {ι : Type*}
      (x : ι → EuclideanSpace ℝ (Fin n₀)),
      (netMeasure μ₁ μDeep C_b (fullWidths n₀ k w)).map
          (fun θ ↦ preActOut σ C_W n₀ k w x θ ⟨0, hk⟩) =
        (netMeasure μ₁ μDeep C_b (fullWidths n₀ 1 w)).map
          (fun θ ↦ preActOut σ C_W n₀ 1 w x θ 0)
  | 0, n₀, k, hk, w, ι, x => by
    have hmap_k : (netMeasure μ₁ μDeep C_b (fullWidths n₀ k w)).map
          (fun θ ↦ preActOut σ C_W n₀ k w x θ ⟨0, hk⟩) =
        ((Measure.pi fun _ : Fin n₀ ↦ μ₁).prod (gaussianReal 0 C_b)).map
          (fun p : (Fin n₀ → ℝ) × ℝ ↦ (WithLp.toLp 2 fun α ↦
            p.2 + Real.sqrt (C_W / (n₀ : ℝ)) * ∑ j : Fin n₀, p.1 j * x α j :
              EuclideanSpace ℝ ι)) := by
      rw [netMeasure_zero]
      have hfn : (fun θ ↦ preActOut σ C_W n₀ k w x θ ⟨0, hk⟩) =
          (fun θ : LayerParams (fullWidths n₀ k w 0) (fullWidths n₀ k w 1) ↦
            (WithLp.toLp 2 fun α ↦
              θ.2 ((⟨0, hk⟩ : Fin k).cast (fullWidths_last n₀ k w).symm) +
                Real.sqrt (C_W / (fullWidths n₀ k w 0 : ℝ)) *
                  ∑ j : Fin (fullWidths n₀ k w 0),
                    θ.1 ((⟨0, hk⟩ : Fin k).cast (fullWidths_last n₀ k w).symm) j * x α j :
              EuclideanSpace ℝ ι)) := by
        ext θ α
        exact preAct_zero_apply σ C_W (fullWidths n₀ k w) θ (x α)
          ((⟨0, hk⟩ : Fin k).cast (fullWidths_last n₀ k w).symm)
      rw [hfn]
      exact map_layerMeasure_single_row C_W μ₁ C_b _ x
    have hmap_1 : (netMeasure μ₁ μDeep C_b (fullWidths n₀ 1 w)).map
          (fun θ ↦ preActOut σ C_W n₀ 1 w x θ 0) =
        ((Measure.pi fun _ : Fin n₀ ↦ μ₁).prod (gaussianReal 0 C_b)).map
          (fun p : (Fin n₀ → ℝ) × ℝ ↦ (WithLp.toLp 2 fun α ↦
            p.2 + Real.sqrt (C_W / (n₀ : ℝ)) * ∑ j : Fin n₀, p.1 j * x α j :
              EuclideanSpace ℝ ι)) := by
      rw [netMeasure_zero]
      have hfn : (fun θ ↦ preActOut σ C_W n₀ 1 w x θ 0) =
          (fun θ : LayerParams (fullWidths n₀ 1 w 0) (fullWidths n₀ 1 w 1) ↦
            (WithLp.toLp 2 fun α ↦
              θ.2 ((0 : Fin 1).cast (fullWidths_last n₀ 1 w).symm) +
                Real.sqrt (C_W / (fullWidths n₀ 1 w 0 : ℝ)) *
                  ∑ j : Fin (fullWidths n₀ 1 w 0),
                    θ.1 ((0 : Fin 1).cast (fullWidths_last n₀ 1 w).symm) j * x α j :
              EuclideanSpace ℝ ι)) := by
        ext θ α
        exact preAct_zero_apply σ C_W (fullWidths n₀ 1 w) θ (x α)
          ((0 : Fin 1).cast (fullWidths_last n₀ 1 w).symm)
      rw [hfn]
      exact map_layerMeasure_single_row C_W μ₁ C_b _ x
    rw [hmap_k, hmap_1]
  | d + 1, n₀, k, hk, w, ι, x => by
    let nInit := fullWidths n₀ (w (Fin.last d)) (Fin.init w)
    have hinitK : Fin.init (fullWidths n₀ k w) = nInit := init_fullWidths_succ n₀ k w
    have hinit1 : Fin.init (fullWidths n₀ 1 w) = nInit := init_fullWidths_succ n₀ 1 w
    have hk_pos : 0 < fullWidths n₀ k w (Fin.last (d + 2)) := by rw [fullWidths_last]; exact hk
    have h1_pos : 0 < fullWidths n₀ 1 w (Fin.last (d + 2)) := by
      rw [fullWidths_last]; exact Nat.one_pos
    have hk_eq : (fun θ ↦ preActOut σ C_W n₀ k w x θ ⟨0, hk⟩) =
        fun θ ↦ WithLp.toLp 2 fun α ↦ preAct σ C_W (fullWidths n₀ k w) θ
          (WithLp.toLp 2 fun l ↦ x α (l.cast (fullWidths_zero n₀ k w))) ⟨0, hk_pos⟩ := by
      ext θ α; rfl
    have h1_eq : (fun θ ↦ preActOut σ C_W n₀ 1 w x θ 0) =
        fun θ ↦ WithLp.toLp 2 fun α ↦ preAct σ C_W (fullWidths n₀ 1 w) θ
          (WithLp.toLp 2 fun l ↦ x α (l.cast (fullWidths_zero n₀ 1 w))) ⟨0, h1_pos⟩ := by
      ext θ α; rfl
    rw [hk_eq, h1_eq,
      map_netMeasure_succ_row hσ C_W μ₁ μDeep C_b hinitK (fullWidths_zero n₀ k w)
        (fullWidths_zero n₀ (w (Fin.last d)) (Fin.init w)) hk_pos x,
      map_netMeasure_succ_row hσ C_W μ₁ μDeep C_b hinit1 (fullWidths_zero n₀ 1 w)
        (fullWidths_zero n₀ (w (Fin.last d)) (Fin.init w)) h1_pos x]

end MomentsAndRowInvariance

/-! ### 3. Conditional Gaussian law of the last layer -/

section ConditionalGaussian

private theorem map_gaussianReal_zero_one_sqrt (C_b : ℝ≥0) :
    (gaussianReal 0 1).map (fun t : ℝ ↦ Real.sqrt (C_b : ℝ) * t) = gaussianReal 0 C_b := by
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.coe_injective
  simp [Real.sq_sqrt C_b.coe_nonneg]

private theorem map_layerMeasure_singleRow_eq_multivariateGaussian {C_W : ℝ} (hCW : 0 ≤ C_W)
    (C_b : ℝ≥0) (m : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → Fin m → ℝ) :
    ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod (gaussianReal 0 C_b)).map
        (fun p : (Fin m → ℝ) × ℝ ↦ (WithLp.toLp 2 fun α ↦
          p.2 + Real.sqrt (C_W / (m : ℝ)) * ∑ j : Fin m, p.1 j * a α j : EuclideanSpace ℝ ι)) =
      multivariateGaussian 0
        (Matrix.of fun α β ↦ (C_b : ℝ) + (C_W / (m : ℝ)) * ∑ j : Fin m, a α j * a β j) := by
  let L : Matrix ι (Fin m ⊕ Unit) ℝ := Matrix.of fun α s ↦ match s with
    | Sum.inl j => Real.sqrt (C_W / (m : ℝ)) * a α j
    | Sum.inr () => Real.sqrt (C_b : ℝ)
  let e : EuclideanSpace ℝ (Fin m ⊕ Unit) → (Fin m → ℝ) × ℝ :=
    fun z ↦ (fun j ↦ z (Sum.inl j), Real.sqrt (C_b : ℝ) * z (Sum.inr ()))
  have he_map : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m ⊕ Unit)) 1).map e =
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod (gaussianReal 0 C_b) := by
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi]
    simp only [PiLp.zero_apply]
    let q := (Measure.pi fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1).prod
      (Measure.pi fun _ : Unit ↦ gaussianReal (0 : ℝ) 1)
    have hsplit : (Measure.pi fun _ : Fin m ⊕ Unit ↦ gaussianReal (0 : ℝ) 1).map
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Unit ↦ ℝ)) = q :=
      (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Unit ↦ gaussianReal 0 1)).map_eq
    have hunit : (Measure.pi fun _ : Unit ↦ gaussianReal (0 : ℝ) 1).map
        (fun u : Unit → ℝ ↦ Real.sqrt (C_b : ℝ) * u ()) = gaussianReal 0 C_b := by
      have mp := measurePreserving_funUnique (gaussianReal (0 : ℝ) 1) Unit
      have hcomp_u : (fun u : Unit → ℝ ↦ Real.sqrt (C_b : ℝ) * u ()) =
          (fun t : ℝ ↦ Real.sqrt (C_b : ℝ) * t) ∘ ⇑(MeasurableEquiv.funUnique Unit ℝ) := rfl
      rw [hcomp_u, ← Measure.map_map (by fun_prop) mp.measurable, mp.map_eq]
      exact map_gaussianReal_zero_one_sqrt C_b
    have hprod_map : q.map (Prod.map id fun u : Unit → ℝ ↦ Real.sqrt (C_b : ℝ) * u ()) =
        (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod (gaussianReal 0 C_b) := by
      have hg_m : Measurable (fun u : Unit → ℝ ↦ Real.sqrt (C_b : ℝ) * u ()) := by fun_prop
      rw [← hunit, ← Measure.map_id (μ := Measure.pi fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1),
        ← Measure.map_prod_map (Measure.pi fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1)
          (Measure.pi fun _ : Unit ↦ gaussianReal (0 : ℝ) 1) measurable_id hg_m]
    have he_comp : e ∘ (WithLp.toLp 2) =
        (Prod.map id fun u : Unit → ℝ ↦ Real.sqrt (C_b : ℝ) * u ()) ∘
          ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Unit ↦ ℝ)) := rfl
    rw [Measure.map_map (by fun_prop) (by fun_prop), he_comp,
      ← Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _), hsplit, hprod_map]
  have hcomp : (fun z : EuclideanSpace ℝ (Fin m ⊕ Unit) ↦
      (WithLp.toLp 2 fun α ↦ (e z).2 +
        Real.sqrt (C_W / (m : ℝ)) * ∑ j : Fin m, (e z).1 j * a α j : EuclideanSpace ℝ ι)) =
      fun z ↦ L.toEuclideanLin z + 0 := by
    ext z α
    simp only [e, L, add_zero, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_unique, Matrix.of_apply, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcov : L * (1 : Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℝ) * L.transpose =
      Matrix.of fun α β ↦ (C_b : ℝ) + (C_W / (m : ℝ)) * ∑ j : Fin m, a α j * a β j := by
    ext α β
    simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, L,
      Fintype.sum_sum_type, Fintype.sum_unique]
    rw [Real.mul_self_sqrt C_b.coe_nonneg]
    have hsq : Real.sqrt (C_W / (m : ℝ)) * Real.sqrt (C_W / (m : ℝ)) = C_W / (m : ℝ) :=
      Real.mul_self_sqrt (div_nonneg hCW (Nat.cast_nonneg m))
    calc (∑ j : Fin m, Real.sqrt (C_W / (m : ℝ)) * a α j *
            (Real.sqrt (C_W / (m : ℝ)) * a β j)) + (C_b : ℝ)
        = (C_b : ℝ) + ∑ j : Fin m,
            (Real.sqrt (C_W / (m : ℝ)) * Real.sqrt (C_W / (m : ℝ))) * (a α j * a β j) := by
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (C_b : ℝ) + (C_W / (m : ℝ)) * ∑ j : Fin m, a α j * a β j := by
          rw [hsq, Finset.mul_sum]
  rw [← he_map, Measure.map_map (by fun_prop) (by fun_prop)]
  have hrew : ((fun p : (Fin m → ℝ) × ℝ ↦ (WithLp.toLp 2 fun α ↦
      p.2 + Real.sqrt (C_W / (m : ℝ)) * ∑ j : Fin m, p.1 j * a α j : EuclideanSpace ℝ ι)) ∘ e) =
      fun z ↦ L.toEuclideanLin z + 0 := hcomp
  rw [hrew, TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L 0,
    map_zero, zero_add, hcov]

/-- Conditional on the parameters `θ₁` of the first `d + 1` layers, when the last layer uses
standard Gaussian weights and variance-`C_b` Gaussian biases, the output rows across `ι` are i.i.d.
centered multivariate Gaussians with covariance `condCovMatrix σ C_W C_b (Fin.init n) θ₁ x`. -/
theorem map_layerMeasure_preAct_eq_pi_multivariateGaussian
    {σ : ℝ → ℝ} (C_W : ℝ) (hCW : 0 ≤ C_W) (C_b : ℝ≥0) {d : ℕ} (n : Fin (d + 3) → ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin (n 0)))
    (θ₁ : NetParams (Fin.init n)) :
    (layerMeasure (gaussianReal 0 1) C_b
        (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2)))).map
        (fun θ₂ i ↦ (WithLp.toLp 2 fun α ↦ preAct σ C_W n (θ₁, θ₂) (x α) i :
          EuclideanSpace ℝ ι)) =
      Measure.pi fun _ : Fin (n (Fin.last (d + 2))) ↦
        multivariateGaussian 0 (condCovMatrix σ C_W C_b (Fin.init n) θ₁ x) := by
  let m := n (Fin.last (d + 1)).castSucc
  let k := n (Fin.last (d + 2))
  let a : ι → Fin m → ℝ := fun α j ↦ σ (preAct σ C_W (Fin.init n) θ₁ (x α) j)
  let singleRow : (Fin m → ℝ) × ℝ → EuclideanSpace ℝ ι :=
    fun p ↦ WithLp.toLp 2 fun α ↦ p.2 + Real.sqrt (C_W / (m : ℝ)) * ∑ j : Fin m, p.1 j * a α j
  have hsingleMeas : Measurable singleRow := (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun α ↦ measurable_snd.add (measurable_const.mul
      (Finset.measurable_sum _ fun j _ ↦ ((measurable_pi_apply j).comp measurable_fst).mul
        measurable_const)))
  have hsingleMap : ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod (gaussianReal 0 C_b)).map
      singleRow = multivariateGaussian 0 (condCovMatrix σ C_W C_b (Fin.init n) θ₁ x) := by
    have hcov_eq : (Matrix.of fun α β ↦ (C_b : ℝ) + (C_W / (m : ℝ)) * ∑ j : Fin m, a α j * a β j) =
        condCovMatrix σ C_W C_b (Fin.init n) θ₁ x := by
      ext α β
      simp only [Matrix.of_apply, a, m]
      rfl
    rw [← hcov_eq]
    exact map_layerMeasure_singleRow_eq_multivariateGaussian hCW C_b m a
  have mp_split := (measurePreserving_arrowProdEquivProdArrow (Fin m → ℝ) ℝ (Fin k)
    (fun _ ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) (fun _ ↦ gaussianReal 0 C_b)).symm
  let rowFun : (Fin k → (Fin m → ℝ) × ℝ) → Fin k → EuclideanSpace ℝ ι :=
    fun f i ↦ singleRow (f i)
  have hrowFun_meas : Measurable rowFun :=
    measurable_pi_iff.mpr fun i ↦ hsingleMeas.comp (measurable_pi_apply i)
  have hpi : (fun θ₂ : LayerParams m k ↦ fun i : Fin k ↦
      (WithLp.toLp 2 fun α ↦ preAct σ C_W n (θ₁, θ₂) (x α) i : EuclideanSpace ℝ ι)) =
      rowFun ∘ (MeasurableEquiv.arrowProdEquivProdArrow (Fin m → ℝ) ℝ (Fin k)).symm := by
    ext θ₂ i α
    simp only [Function.comp_apply, rowFun, singleRow, a, m]
    rfl
  have hmap_comp :
      (layerMeasure (gaussianReal 0 1) C_b m k).map (fun θ₂ i ↦
        (WithLp.toLp 2 fun α ↦ preAct σ C_W n (θ₁, θ₂) (x α) i : EuclideanSpace ℝ ι)) =
      ((layerMeasure (gaussianReal 0 1) C_b m k).map
        (⇑(MeasurableEquiv.arrowProdEquivProdArrow (Fin m → ℝ) ℝ (Fin k)).symm)).map
        rowFun := by
    rw [hpi, ← Measure.map_map hrowFun_meas mp_split.measurable]
  have hmp_eq : (layerMeasure (gaussianReal 0 1) C_b m k).map
      (⇑(MeasurableEquiv.arrowProdEquivProdArrow (Fin m → ℝ) ℝ (Fin k)).symm) =
      Measure.pi fun _ : Fin k ↦ (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
        (gaussianReal 0 C_b) := by
    simpa only [layerMeasure_def] using mp_split.map_eq
  change (layerMeasure (gaussianReal 0 1) C_b m k).map _ = _
  rw [hmap_comp, hmp_eq]
  change (Measure.pi fun _ : Fin k ↦ (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
    (gaussianReal 0 C_b)).map (fun f (i : Fin k) ↦ singleRow (f i)) = _
  rw [Measure.pi_map_pi fun _ ↦ hsingleMeas.aemeasurable]
  congr 1
  funext i
  exact hsingleMap

/-- Each individual row `i` of the last layer, conditional on `θ₁`, has law
`multivariateGaussian 0 (condCovMatrix σ C_W C_b (Fin.init n) θ₁ x)`. -/
theorem map_layerMeasure_preAct_row_eq_multivariateGaussian
    {σ : ℝ → ℝ} (C_W : ℝ) (hCW : 0 ≤ C_W) (C_b : ℝ≥0) {d : ℕ} (n : Fin (d + 3) → ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin (n 0)))
    (θ₁ : NetParams (Fin.init n)) (i : Fin (n (Fin.last (d + 2)))) :
    (layerMeasure (gaussianReal 0 1) C_b
        (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2)))).map
        (fun θ₂ ↦ (WithLp.toLp 2 fun α ↦ preAct σ C_W n (θ₁, θ₂) (x α) i :
          EuclideanSpace ℝ ι)) =
      multivariateGaussian 0 (condCovMatrix σ C_W C_b (Fin.init n) θ₁ x) := by
  have hpi := map_layerMeasure_preAct_eq_pi_multivariateGaussian (σ := σ) C_W hCW C_b n x θ₁
  have hmeas_all : Measurable (fun θ₂ j ↦ (WithLp.toLp 2 fun α ↦
      preAct σ C_W n (θ₁, θ₂) (x α) j : EuclideanSpace ℝ ι)) :=
    measurable_pi_iff.mpr fun j ↦ (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun α ↦ by
      let f : LayerParams (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2))) → ℝ :=
        fun θ₂ ↦ θ₂.2 j + Real.sqrt (C_W / (n (Fin.last (d + 1)).castSucc : ℝ)) *
          ∑ l, θ₂.1 j l * σ (preAct σ C_W (Fin.init n) θ₁ (x α) l)
      have hf : Measurable f := by fun_prop
      have heq : (fun θ₂ ↦ preAct σ C_W n (θ₁, θ₂) (x α) j) = f := by
        ext θ₂; exact preAct_succ_apply σ C_W n (θ₁, θ₂) (x α) j
      rw [heq]; exact hf)
  calc (layerMeasure (gaussianReal 0 1) C_b
          (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2)))).map
          (fun θ₂ ↦ (WithLp.toLp 2 fun α ↦ preAct σ C_W n (θ₁, θ₂) (x α) i :
            EuclideanSpace ℝ ι))
      = ((layerMeasure (gaussianReal 0 1) C_b
          (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2)))).map
          (fun θ₂ j ↦ (WithLp.toLp 2 fun α ↦ preAct σ C_W n (θ₁, θ₂) (x α) j :
            EuclideanSpace ℝ ι))).map (Function.eval i) := by
        rw [Measure.map_map (measurable_pi_apply i) hmeas_all]
        rfl
    _ = (Measure.pi fun _ : Fin (n (Fin.last (d + 2))) ↦
          multivariateGaussian 0 (condCovMatrix σ C_W C_b (Fin.init n) θ₁ x)).map
          (Function.eval i) := by rw [hpi]
    _ = multivariateGaussian 0 (condCovMatrix σ C_W C_b (Fin.init n) θ₁ x) :=
        (measurePreserving_eval _ i).map_eq

/-- Conditional characteristic function of the last layer's `Fin k × ι` pre-activation block given
`θ₁`. -/
theorem charFun_map_layerMeasure_preAct_block
    {σ : ℝ → ℝ} (C_W : ℝ) (hCW : 0 ≤ C_W) (C_b : ℝ≥0) {d : ℕ} (n : Fin (d + 3) → ℕ)
    {ι : Type*} [Fintype ι] (x : ι → EuclideanSpace ℝ (Fin (n 0)))
    (θ₁ : NetParams (Fin.init n)) (ξ : EuclideanSpace ℝ (Fin (n (Fin.last (d + 2))) × ι)) :
    charFun ((layerMeasure (gaussianReal 0 1) C_b
        (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2)))).map
        (fun θ₂ ↦ (WithLp.toLp 2 fun p : Fin (n (Fin.last (d + 2))) × ι ↦
          preAct σ C_W n (θ₁, θ₂) (x p.2) p.1 :
          EuclideanSpace ℝ (Fin (n (Fin.last (d + 2))) × ι)))) ξ =
      Complex.ofReal (Real.exp (-(∑ i : Fin (n (Fin.last (d + 2))),
        ((WithLp.toLp 2 fun α ↦ ξ (i, α)).ofLp) ⬝ᵥ
          ((condCovMatrix σ C_W C_b (Fin.init n) θ₁ x).mulVec
            ((WithLp.toLp 2 fun α ↦ ξ (i, α)).ofLp))) / 2)) := by
  classical
  let k := n (Fin.last (d + 2))
  let Sθ := condCovMatrix σ C_W C_b (Fin.init n) θ₁ x
  have hS_psd : Sθ.PosSemidef := condCovMatrix_posSemidef σ hCW C_b (Fin.init n) θ₁ x
  let toBlock : (Fin k → EuclideanSpace ℝ ι) → EuclideanSpace ℝ (Fin k × ι) :=
    fun z ↦ WithLp.toLp 2 fun p ↦ z p.1 p.2
  have htoBlock_meas : Measurable toBlock := by fun_prop
  have hpi := map_layerMeasure_preAct_eq_pi_multivariateGaussian (σ := σ) C_W hCW C_b n x θ₁
  have hmeas_all : Measurable (fun θ₂ (i : Fin k) ↦ (WithLp.toLp 2 fun α ↦
      preAct σ C_W n (θ₁, θ₂) (x α) i : EuclideanSpace ℝ ι)) :=
    measurable_pi_iff.mpr fun j ↦ (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun α ↦ by
      let f : LayerParams (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2))) → ℝ :=
        fun θ₂ ↦ θ₂.2 j + Real.sqrt (C_W / (n (Fin.last (d + 1)).castSucc : ℝ)) *
          ∑ l, θ₂.1 j l * σ (preAct σ C_W (Fin.init n) θ₁ (x α) l)
      have hf : Measurable f := by fun_prop
      have heq : (fun θ₂ ↦ preAct σ C_W n (θ₁, θ₂) (x α) j) = f := by
        ext θ₂; exact preAct_succ_apply σ C_W n (θ₁, θ₂) (x α) j
      rw [heq]; exact hf)
  have hblock_eq : ((layerMeasure (gaussianReal 0 1) C_b
      (n (Fin.last (d + 1)).castSucc) k).map
      (fun θ₂ ↦ (WithLp.toLp 2 fun p : Fin k × ι ↦
        preAct σ C_W n (θ₁, θ₂) (x p.2) p.1 : EuclideanSpace ℝ (Fin k × ι)))) =
      (Measure.pi fun _ : Fin k ↦ multivariateGaussian 0 Sθ).map toBlock := by
    rw [← hpi, Measure.map_map htoBlock_meas hmeas_all]
    rfl
  rw [hblock_eq, charFun_apply, integral_map htoBlock_meas.aemeasurable (by fun_prop)]
  let ξrow : Fin k → EuclideanSpace ℝ ι := fun i ↦ WithLp.toLp 2 fun α ↦ ξ (i, α)
  have hinner : ∀ z : Fin k → EuclideanSpace ℝ ι,
      Complex.exp ((⟪toBlock z, ξ⟫ : ℂ) * Complex.I) =
        ∏ i : Fin k, Complex.exp ((⟪z i, ξrow i⟫ : ℂ) * Complex.I) := fun z ↦ by
    have hin : ⟪toBlock z, ξ⟫ = ∑ i : Fin k, ⟪z i, ξrow i⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toBlock, ξrow]
      rw [Fintype.sum_prod_type]
    rw [hin, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [hinner]
  rw [integral_fintype_prod_eq_prod (fun i (u : EuclideanSpace ℝ ι) ↦
    Complex.exp ((⟪u, ξrow i⟫ : ℂ) * Complex.I))]
  have hcf : ∀ i : Fin k,
      ∫ u : EuclideanSpace ℝ ι, Complex.exp ((⟪u, ξrow i⟫ : ℂ) * Complex.I)
        ∂multivariateGaussian 0 Sθ =
        Complex.exp (-(((ξrow i).ofLp ⬝ᵥ Sθ.mulVec (ξrow i).ofLp : ℝ) : ℂ) / 2) := fun i ↦ by
    have h := charFun_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hS_psd (ξrow i)
    simpa only [charFun_apply, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, neg_div]
      using h
  simp_rw [hcf, ← Complex.exp_sum]
  rw [Complex.ofReal_exp]
  congr 1
  simp_rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  push_cast
  rfl

end ConditionalGaussian

end Papers.arxiv_2107_01562
