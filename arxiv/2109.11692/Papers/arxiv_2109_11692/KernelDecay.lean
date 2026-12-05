module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Alfano, Patrick Rebeschini,
   "Dimension-Free Rates for Natural Policy Gradient in Multi-Agent Reinforcement Learning",
   arXiv:2109.11692 (v1), https://arxiv.org/abs/2109.11692. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import Papers.arxiv_2109_11692.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Dobrushin Kernel Contraction and Multi-Step Marginal Decay

Formalization of Appendix B.1 (`\label{app:exp_decay}`: Lemma 11 `\label{lemma}`, Lemma 12
`\label{lemma:3}`, Lemma 14 `\label{lemma:value}`, and Lemma 13 `\label{lemma:2}`) of Carlo Alfano
and Patrick Rebeschini, *"Dimension-Free Rates for Natural Policy Gradient in Multi-Agent
Reinforcement Learning"* (`arXiv:2109.11692v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2109_11692.pmf_toMeasure_real_singleton`,
  `Papers.arxiv_2109_11692.abs_expectation_pmf_sub_le`,
  `Papers.arxiv_2109_11692.probTvDist_pmf_bind_le`,
  `Papers.arxiv_2109_11692.weighted_dobrushin_step`: finite-PMF expectation/total-variation
  identities and weighted Dobrushin kernel transport step.
- `Papers.arxiv_2109_11692.abs_expectation_prodPMF_sub_le` (**Lemma 11**):
  product-distribution expectation difference bound in terms of coordinate total-variation
  distances and single-site oscillations.
- `Papers.arxiv_2109_11692.probTvDist_localTrans_splice_le_sum`,
  `Papers.arxiv_2109_11692.probTvDist_localTrans_splice_le_exp`,
  `Papers.arxiv_2109_11692.probTvDist_mdpTrans_splice_le_sum`,
  `Papers.arxiv_2109_11692.probTvDist_mdpTrans_splice_le_exp` (**Lemma 12**):
  subset perturbation total-variation bounds for factorized transition kernels under Dobrushin
  spatial correlation decay.
- `Papers.arxiv_2109_11692.nStepTrans`, `Papers.arxiv_2109_11692.nStepMarginal`,
  `Papers.arxiv_2109_11692.nStepSiteSens`,
  `Papers.arxiv_2109_11692.sum_exp_mul_nStepSiteSens_le_pow` (**Lemma 14**),
  `Papers.arxiv_2109_11692.probTvDist_nStepMarginal_ball_le` (**Lemma 13**):
  multi-step transition kernels, single-site total-variation sensitivities, and exponential ball
  decay of $t$-step coordinate marginals.

## Source correspondence

Corresponds to `MARL_NPG.tex` (`arXiv:2109.11692v1`):
- Appendix B.1: Lemmas 11, 12, 14, and 13.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Proposition 6.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_11692

/-! ### Helper Identities for Finite PMF Expectations and Total Variation -/

section PMFHelpers

/-- Evaluation of `μ.toMeasure.real` on a singleton `{y}`. -/
lemma pmf_toMeasure_real_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) (y : α) :
    μ.toMeasure.real {y} = (μ y).toReal := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton μ y (measurableSet_singleton y)]

/-- Single-variable expectation difference bound via the midpoint `(M + m) / 2` shift
(lines 500–505 of `MARL_NPG.tex`). -/
lemma abs_expectation_pmf_sub_le {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : PMF α) {g : α → ℝ} {m M : ℝ}
    (hg : ∀ y : α, m ≤ g y ∧ g y ≤ M) :
    |∑ y : α, (μ y).toReal * g y - ∑ y : α, (ν y).toReal * g y| ≤
      ProbabilityTheory.probTvDist μ.toMeasure ν.toMeasure * (M - m) := by
  obtain ⟨y₀, -⟩ := μ.support_nonempty
  have hmM : 0 ≤ M - m := by linarith [(hg y₀).1, (hg y₀).2]
  let mid : ℝ := (M + m) / 2
  have hsum_μ : ∑ y : α, (μ y).toReal * mid = mid := by
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hsum_ν : ∑ y : α, (ν y).toReal * mid = mid := by
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hrewrite :
      ∑ y : α, (μ y).toReal * g y - ∑ y : α, (ν y).toReal * g y =
        ∑ y : α, ((μ y).toReal - (ν y).toReal) * (g y - mid) := by
    have h1 :
        ∑ y : α, (μ y).toReal * g y - ∑ y : α, (ν y).toReal * g y =
          (∑ y : α, (μ y).toReal * g y - ∑ y : α, (μ y).toReal * mid) -
            (∑ y : α, (ν y).toReal * g y - ∑ y : α, (ν y).toReal * mid) := by linarith
    rw [h1, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hmid_bound : ∀ y : α, |g y - mid| ≤ (M - m) / 2 := fun y ↦ by
    rw [abs_le]; dsimp only [mid]; constructor <;> linarith [(hg y).1, (hg y).2]
  have htv :
      ProbabilityTheory.probTvDist μ.toMeasure ν.toMeasure =
        (1 / 2 : ℝ) * ∑ y : α, |(μ y).toReal - (ν y).toReal| := by
    rw [InformationTheory.probTvDist_eq_half_sum_abs]
    congr 1
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [pmf_toMeasure_real_singleton, pmf_toMeasure_real_singleton]
  calc
    |∑ y : α, (μ y).toReal * g y - ∑ y : α, (ν y).toReal * g y|
        = |∑ y : α, ((μ y).toReal - (ν y).toReal) * (g y - mid)| := by rw [hrewrite]
    _ ≤ ∑ y : α, |((μ y).toReal - (ν y).toReal) * (g y - mid)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y : α, |(μ y).toReal - (ν y).toReal| * ((M - m) / 2) :=
        Finset.sum_le_sum fun y _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hmid_bound y) (abs_nonneg _)
    _ = ((1 / 2 : ℝ) * ∑ y : α, |(μ y).toReal - (ν y).toReal|) * (M - m) := by
        rw [← Finset.sum_mul]; ring
    _ = ProbabilityTheory.probTvDist μ.toMeasure ν.toMeasure * (M - m) := by rw [← htv]

/-- Data-processing inequality for `PMF.bind`: pushing two PMFs through a common kernel `K`
cannot increase normalized total-variation distance. -/
lemma probTvDist_pmf_bind_le {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ ν : PMF α) (K : α → PMF β) :
    ProbabilityTheory.probTvDist (μ.bind K).toMeasure (ν.bind K).toMeasure ≤
      ProbabilityTheory.probTvDist μ.toMeasure ν.toMeasure := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  rw [ProbabilityTheory.probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB]
    classical
    let g : α → ℝ := fun y ↦ (K y).toMeasure.real B
    have hg : ∀ y : α, 0 ≤ g y ∧ g y ≤ 1 := fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
    let s : Finset β := Finset.univ.filter (· ∈ B)
    have hdecomp : B = (s : Set β) := by ext b; simp [s]
    have hreal (μ' : PMF β) : μ'.toMeasure.real B = ∑ b ∈ s, (μ' b).toReal := by
      conv_lhs => rw [measureReal_def, hdecomp]
      rw [PMF.toMeasure_apply_finset, ENNReal.toReal_sum fun b _ ↦ μ'.apply_ne_top b]
    have hexp (η : PMF α) : (η.bind K).toMeasure.real B = ∑ y : α, (η y).toReal * g y := by
      rw [hreal (η.bind K)]
      simp only [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum
          (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.mul_sum, ← hreal (K y)]
    rw [hexp μ, hexp ν]
    simpa only [sub_zero, mul_one] using abs_expectation_pmf_sub_le μ ν hg
  · rw [ciSup_neg hB, Real.sSup_empty]
    exact ProbabilityTheory.probTvDist_nonneg _ _

/-- Single-coordinate replacement bound for `ProbabilityTheory.prodPMF`. -/
private lemma abs_expectation_prodPMF_update_le {K : Type*} [Fintype K] [DecidableEq K]
    {X : K → Type*} [∀ k, Fintype (X k)] [∀ k, MeasurableSpace (X k)]
    [∀ k, MeasurableSingletonClass (X k)] (r : ∀ j, PMF (X j)) (k : K)
    (μ ν : PMF (X k)) {f : (∀ j, X j) → ℝ} {m M : ℝ}
    (hf : ∀ x : ∀ j, X j, m ≤ f x ∧ f x ≤ M) :
    |∑ x : ∀ j, X j,
          (ProbabilityTheory.prodPMF (ProbabilityTheory.updateCoord r k μ) x).toReal * f x -
        ∑ x : ∀ j, X j,
          (ProbabilityTheory.prodPMF (ProbabilityTheory.updateCoord r k ν) x).toReal * f x| ≤
      ProbabilityTheory.probTvDist μ.toMeasure ν.toMeasure * ProbabilityTheory.siteOsc f k := by
  obtain ⟨y₀, -⟩ := μ.support_nonempty
  have : Nonempty (X k) := ⟨y₀⟩
  have hbdd : ∃ B, ∀ x : ∀ j, X j, |f x| ≤ B := by
    refine ⟨max |m| |M|, fun x ↦ abs_le.mpr ⟨?_, ?_⟩⟩
    · have := (hf x).1; have := neg_abs_le m; linarith [le_max_left |m| |M|]
    · have := (hf x).2; have := le_abs_self M; linarith [le_max_right |m| |M|]
  let e : (∀ j, X j) ≃ X k × (∀ j : {j : K // j ≠ k}, X j.1) := Equiv.piSplitAt k X
  let embed (x_rest : ∀ j : {j : K // j ≠ k}, X j.1) (y : X k) : ∀ j, X j :=
    e.symm (y, x_rest)
  have hprod_factor (η : PMF (X k)) (x_rest : ∀ j : {j : K // j ≠ k}, X j.1) (y : X k) :
      (ProbabilityTheory.prodPMF (ProbabilityTheory.updateCoord r k η)
          (embed x_rest y)).toReal =
        (η y).toReal * ∏ j : {j : K // j ≠ k}, (r j.1 (x_rest j)).toReal := by
    rw [ProbabilityTheory.toReal_prodPMF_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [ProbabilityTheory.updateCoord_same, embed, e, Equiv.piSplitAt_symm_apply]
    congr 1
    refine (Finset.prod_bij (fun (j : {j : K // j ≠ k}) _ ↦ j.1)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ ?_)).symm
    simp [ProbabilityTheory.updateCoord_of_ne j.2, j.2]
  have hsum_split (η : PMF (X k)) :
      ∑ x : ∀ j, X j,
          (ProbabilityTheory.prodPMF (ProbabilityTheory.updateCoord r k η) x).toReal * f x =
        ∑ x_rest : ∀ j : {j : K // j ≠ k}, X j.1,
          (∏ j : {j : K // j ≠ k}, (r j.1 (x_rest j)).toReal) *
            ∑ y : X k, (η y).toReal * f (embed x_rest y) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x_rest _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change (ProbabilityTheory.prodPMF (ProbabilityTheory.updateCoord r k η)
        (embed x_rest y)).toReal * f (embed x_rest y) = _
    rw [hprod_factor]; ring
  have hinner (x_rest : ∀ j : {j : K // j ≠ k}, X j.1) :
      |∑ y : X k, (μ y).toReal * f (embed x_rest y) -
          ∑ y : X k, (ν y).toReal * f (embed x_rest y)| ≤
        ProbabilityTheory.probTvDist μ.toMeasure ν.toMeasure *
          ProbabilityTheory.siteOsc f k := by
    let g : X k → ℝ := fun y ↦ f (embed x_rest y)
    let m' : ℝ := Finset.univ.inf' Finset.univ_nonempty g
    let M' : ℝ := Finset.univ.sup' Finset.univ_nonempty g
    have hg' : ∀ y : X k, m' ≤ g y ∧ g y ≤ M' := fun y ↦
      ⟨Finset.inf'_le g (Finset.mem_univ y), Finset.le_sup' g (Finset.mem_univ y)⟩
    obtain ⟨ymin, -, hymin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
    obtain ⟨ymax, -, hymax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
    have hosc : M' - m' ≤ ProbabilityTheory.siteOsc f k := by
      have hle : m' ≤ M' := (hg' y₀).1.trans (hg' y₀).2
      dsimp only [M', m']
      rw [hymax, hymin, ← abs_of_nonneg (by linarith : 0 ≤ g ymax - g ymin)]
      refine ProbabilityTheory.abs_sub_le_siteOsc hbdd fun j hj ↦ ?_
      simp [embed, e, Equiv.piSplitAt_symm_apply, hj]
    exact (abs_expectation_pmf_sub_le μ ν hg').trans
      (mul_le_mul_of_nonneg_left hosc (ProbabilityTheory.probTvDist_nonneg _ _))
  have hweights_sum :
      ∑ x_rest : ∀ j : {j : K // j ≠ k}, X j.1,
        ∏ j : {j : K // j ≠ k}, (r j.1 (x_rest j)).toReal = 1 := by
    rw [← Fintype.prod_sum (fun (j : {j : K // j ≠ k}) y ↦ (r j.1 y).toReal)]
    exact Finset.prod_eq_one fun j _ ↦ PMF.sum_toReal_eq_one (r j.1)
  rw [hsum_split μ, hsum_split ν, ← Finset.sum_sub_distrib]
  calc
    |∑ x_rest : ∀ j : {j : K // j ≠ k}, X j.1,
        ((∏ j : {j : K // j ≠ k}, (r j.1 (x_rest j)).toReal) *
            ∑ y : X k, (μ y).toReal * f (embed x_rest y) -
          (∏ j : {j : K // j ≠ k}, (r j.1 (x_rest j)).toReal) *
            ∑ y : X k, (ν y).toReal * f (embed x_rest y))|
        ≤ ∑ x_rest : ∀ j : {j : K // j ≠ k}, X j.1,
            (∏ j : {j : K // j ≠ k}, (r j.1 (x_rest j)).toReal) *
              |∑ y : X k, (μ y).toReal * f (embed x_rest y) -
                ∑ y : X k, (ν y).toReal * f (embed x_rest y)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x_rest _ ↦ ?_)
          rw [← mul_sub, abs_mul,
            abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
    _ ≤ ∑ x_rest : ∀ j : {j : K // j ≠ k}, X j.1,
          (∏ j : {j : K // j ≠ k}, (r j.1 (x_rest j)).toReal) *
            (ProbabilityTheory.probTvDist μ.toMeasure ν.toMeasure *
              ProbabilityTheory.siteOsc f k) :=
        Finset.sum_le_sum fun x_rest _ ↦
          mul_le_mul_of_nonneg_left (hinner x_rest)
            (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    _ = ProbabilityTheory.probTvDist μ.toMeasure ν.toMeasure *
          ProbabilityTheory.siteOsc f k := by
        rw [← Finset.sum_mul, hweights_sum, one_mul]

/-- Subset row-sum bound `∑_{j ∈ J} C_{ij} ≤ ρ exp(-β d(J, i))` from weighted Dobrushin
row decay. -/
private lemma sum_subset_le_rho_exp {K : Type*} [Fintype K] (G : SimpleGraph K)
    (C : K → K → ℝ) {β ρ : ℝ} (hC_nonneg : ∀ i j, 0 ≤ C i j) (hβ : 0 ≤ β)
    (hrow : ∀ i : K, ∑ j : K, Real.exp (β * (G.dist i j : ℝ)) * C i j ≤ ρ)
    (J : Finset K) (hJ : J.Nonempty) (i : K) :
    ∑ j ∈ J, C i j ≤ ρ * Real.exp (-β * (setDist G J hJ i : ℝ)) := by
  have hsum : Real.exp (β * (setDist G J hJ i : ℝ)) * ∑ j ∈ J, C i j ≤ ρ := by
    rw [Finset.mul_sum]
    calc
      ∑ j ∈ J, Real.exp (β * (setDist G J hJ i : ℝ)) * C i j
          ≤ ∑ j ∈ J, Real.exp (β * (G.dist i j : ℝ)) * C i j := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hd : (setDist G J hJ i : ℝ) ≤ (G.dist i j : ℝ) := by
              exact_mod_cast (setDist_le_of_mem G hJ hj i).trans_eq G.dist_comm
            exact mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hβ)) (hC_nonneg i j)
      _ ≤ ∑ j : K, Real.exp (β * (G.dist i j : ℝ)) * C i j :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ mul_nonneg (Real.exp_nonneg _) (hC_nonneg i j)
      _ ≤ ρ := hrow i
  have hfactor :
      ∑ j ∈ J, C i j =
        (Real.exp (β * (setDist G J hJ i : ℝ)) * ∑ j ∈ J, C i j) *
          Real.exp (-β * (setDist G J hJ i : ℝ)) := by
    rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; simp
  rw [hfactor]
  exact mul_le_mul_of_nonneg_right hsum (Real.exp_nonneg _)

/-- Weighted Dobrushin kernel transport step using the graph triangle inequality. -/
lemma weighted_dobrushin_step {K : Type*} [Fintype K] {G : SimpleGraph K}
    (hconn : G.Connected) {C : K → K → ℝ} {β ρ : ℝ} (hβ : 0 ≤ β)
    (hC_nn : ∀ i j, 0 ≤ C i j)
    (hrow : ∀ k : K, ∑ j : K, Real.exp (β * (G.dist k j : ℝ)) * C k j ≤ ρ)
    (u : K → ℝ) (hu_nn : ∀ m, 0 ≤ u m) (k : K) :
    ∑ j : K, Real.exp (β * (G.dist k j : ℝ)) * ∑ m : K, C m j * u m ≤
      (∑ m : K, Real.exp (β * (G.dist k m : ℝ)) * u m) * ρ := by
  calc
    ∑ j : K, Real.exp (β * (G.dist k j : ℝ)) * ∑ m : K, C m j * u m
        = ∑ m : K, (Real.exp (β * (G.dist k m : ℝ)) * u m) *
            ∑ j : K, Real.exp (β * ((G.dist k j : ℝ) - (G.dist k m : ℝ))) * C m j := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hexp : Real.exp (β * (G.dist k j : ℝ)) =
              Real.exp (β * (G.dist k m : ℝ)) *
                Real.exp (β * ((G.dist k j : ℝ) - (G.dist k m : ℝ))) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring
    _ ≤ ∑ m : K, (Real.exp (β * (G.dist k m : ℝ)) * u m) *
          ∑ j : K, Real.exp (β * (G.dist m j : ℝ)) * C m j := by
        refine Finset.sum_le_sum fun m _ ↦
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
            (mul_nonneg (Real.exp_nonneg _) (hu_nn m))
        have htri : (G.dist k j : ℝ) - (G.dist k m : ℝ) ≤ (G.dist m j : ℝ) := by
          have hd : (G.dist k j : ℝ) ≤ (G.dist k m : ℝ) + (G.dist m j : ℝ) := by
            exact_mod_cast (hconn.dist_triangle : G.dist k j ≤ G.dist k m + G.dist m j)
          linarith
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htri hβ)) (hC_nn m j)
    _ ≤ ∑ m : K, (Real.exp (β * (G.dist k m : ℝ)) * u m) * ρ :=
        Finset.sum_le_sum fun m _ ↦
          mul_le_mul_of_nonneg_left (hrow m) (mul_nonneg (Real.exp_nonneg _) (hu_nn m))
    _ = (∑ m : K, Real.exp (β * (G.dist k m : ℝ)) * u m) * ρ := (Finset.sum_mul _ _ _).symm

end PMFHelpers

/-! ### Lemma 11: Product-Distribution Expectation Difference Bound -/

section Lemma11

/-- **Lemma 11** — For two product distributions `ProbabilityTheory.prodPMF p`
and `ProbabilityTheory.prodPMF q` on $\prod_{k \in \mathcal{K}} \mathcal{X}_k$ and any bounded
function $f : (\forall k, \mathcal{X}_k) \to [m, M]$,
$$\left|\mathbb{E}_{x \sim p}[f(x)] - \mathbb{E}_{x \sim q}[f(x)]\right| \le
  \sum_{k \in \mathcal{K}} d_{\mathrm{TV}}(p_k, q_k) \, \delta_k(f).$$ -/
theorem abs_expectation_prodPMF_sub_le {K : Type*} [Fintype K] [DecidableEq K]
    {X : K → Type*} [∀ k, Fintype (X k)] [∀ k, MeasurableSpace (X k)]
    [∀ k, MeasurableSingletonClass (X k)]
    (p q : ∀ k, PMF (X k)) {f : (∀ k, X k) → ℝ} {m M : ℝ}
    (hf : ∀ x : ∀ k, X k, m ≤ f x ∧ f x ≤ M) :
    |∑ x : ∀ k, X k, (ProbabilityTheory.prodPMF p x).toReal * f x -
        ∑ x : ∀ k, X k, (ProbabilityTheory.prodPMF q x).toReal * f x| ≤
      ∑ k : K, ProbabilityTheory.probTvDist (p k).toMeasure (q k).toMeasure *
        ProbabilityTheory.siteOsc f k := by
  have hfinset : ∀ s : Finset K,
      |∑ x : ∀ k, X k,
            (ProbabilityTheory.prodPMF (ProbabilityTheory.spliceConfig s p q) x).toReal * f x -
          ∑ x : ∀ k, X k, (ProbabilityTheory.prodPMF q x).toReal * f x| ≤
        ∑ k ∈ s, ProbabilityTheory.probTvDist (p k).toMeasure (q k).toMeasure *
          ProbabilityTheory.siteOsc f k := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons k s hk ih =>
      rw [ProbabilityTheory.spliceConfig_cons hk, Finset.sum_cons]
      set r := ProbabilityTheory.spliceConfig s p q
      have hself : ProbabilityTheory.updateCoord r k (q k) = r := by
        rw [← ProbabilityTheory.spliceConfig_of_notMem hk (ξ' := p) (ξ := q),
          ProbabilityTheory.updateCoord_self]
      have hstep :
          |∑ x : ∀ k, X k,
                (ProbabilityTheory.prodPMF (ProbabilityTheory.updateCoord r k (p k)) x).toReal *
                  f x -
              ∑ x : ∀ k, X k, (ProbabilityTheory.prodPMF r x).toReal * f x| ≤
            ProbabilityTheory.probTvDist (p k).toMeasure (q k).toMeasure *
              ProbabilityTheory.siteOsc f k := by
        conv_lhs => arg 1; arg 2; rw [← hself]
        exact abs_expectation_prodPMF_update_le r k (p k) (q k) hf
      exact (abs_sub_le _ (∑ x, (ProbabilityTheory.prodPMF r x).toReal * f x) _).trans
        (add_le_add hstep ih)
  have huniv : ProbabilityTheory.spliceConfig Finset.univ p q = p := by ext k; simp
  simpa only [huniv] using hfinset Finset.univ

end Lemma11

/-! ### Lemma 12: Subset Perturbation Bounds for Factorized Kernels -/

section Lemma12

/-- **Lemma 12 (`\label{lemma:3}`, Part 1)** — If single-site perturbations of a local transition
kernel $P_i(\cdot \mid z)$ at site $j$ are bounded in total variation by $C_{ij}$, then
perturbing any subset $\mathcal{J} \subseteq \mathcal{K}$ incurs total-variation change at most
$\sum_{j \in \mathcal{J}} C_{ij}$. -/
theorem probTvDist_localTrans_splice_le_sum {K : Type*} {Z : K → Type*}
    [∀ k, MeasurableSpace (Z k)]
    (P_loc : ∀ i, (∀ j, Z j) → PMF (Z i)) (C : K → K → ℝ)
    (hC : ∀ (i j : K) (z : ∀ k, Z k) (z'_j : Z j),
      ProbabilityTheory.probTvDist
        (P_loc i z).toMeasure
        (P_loc i (ProbabilityTheory.updateCoord z j z'_j)).toMeasure ≤ C i j)
    (J : Finset K) (i : K) (z' z : ∀ k, Z k) :
    ProbabilityTheory.probTvDist
      (P_loc i (ProbabilityTheory.spliceConfig J z' z)).toMeasure
      (P_loc i z).toMeasure ≤ ∑ j ∈ J, C i j := by
  induction J using Finset.cons_induction with
  | empty => simp
  | cons j J hj ih =>
    rw [ProbabilityTheory.spliceConfig_cons hj, Finset.sum_cons]
    have hstep :
        ProbabilityTheory.probTvDist
          (P_loc i (ProbabilityTheory.updateCoord
            (ProbabilityTheory.spliceConfig J z' z) j (z' j))).toMeasure
          (P_loc i (ProbabilityTheory.spliceConfig J z' z)).toMeasure ≤ C i j := by
      rw [ProbabilityTheory.probTvDist_comm]
      exact hC i j (ProbabilityTheory.spliceConfig J z' z) (z' j)
    exact (ProbabilityTheory.probTvDist_triangle _ _ _).trans (add_le_add hstep ih)

/-- **Lemma 12 (`\label{lemma:3}`, Part 2)** — Under weighted row-sum decay
$\sum_{j \in \mathcal{K}} e^{\beta d(i, j)} C_{ij} \le \rho$, perturbing any nonempty subset
$\mathcal{J} \subseteq \mathcal{K}$ satisfies
$d_{\mathrm{TV}}(P_i(\cdot \mid z_{\mathcal{J}}, z_{-\mathcal{J}}),
P_i(\cdot \mid z'_{\mathcal{J}}, z_{-\mathcal{J}})) \le \rho e^{-\beta d(\mathcal{J}, i)}$. -/
theorem probTvDist_localTrans_splice_le_exp {K : Type*} [Fintype K] (G : SimpleGraph K)
    {Z : K → Type*} [∀ k, MeasurableSpace (Z k)]
    (P_loc : ∀ i, (∀ j, Z j) → PMF (Z i)) (C : K → K → ℝ) {β ρ : ℝ}
    (hC_nonneg : ∀ i j, 0 ≤ C i j) (hβ : 0 ≤ β)
    (hC : ∀ (i j : K) (z : ∀ k, Z k) (z'_j : Z j),
      ProbabilityTheory.probTvDist
        (P_loc i z).toMeasure
        (P_loc i (ProbabilityTheory.updateCoord z j z'_j)).toMeasure ≤ C i j)
    (hrow : ∀ i : K, ∑ j : K, Real.exp (β * (G.dist i j : ℝ)) * C i j ≤ ρ)
    (J : Finset K) (hJ : J.Nonempty) (i : K) (z' z : ∀ k, Z k) :
    ProbabilityTheory.probTvDist
      (P_loc i (ProbabilityTheory.spliceConfig J z' z)).toMeasure
      (P_loc i z).toMeasure ≤
      ρ * Real.exp (-β * (setDist G J hJ i : ℝ)) := by
  exact (probTvDist_localTrans_splice_le_sum P_loc C hC J i z' z).trans
    (sum_subset_le_rho_exp G C hC_nonneg hβ hrow J hJ i)

/-- Specialization of Lemma 12 (Part 1) to MDP transition kernels `P i s a` under joint state-action
subset splicing. -/
theorem probTvDist_mdpTrans_splice_le_sum {K : Type*} [Fintype K] (G : SimpleGraph K)
    {S : K → Type*} [∀ k, MeasurableSpace (S k)] {A : K → Type*}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} {C : K → K → ℝ} {β ρ : ℝ}
    (hdyn : DobrushinDynamicsAssm G P γ C β ρ)
    (J : Finset K) (i : K) (s' s : GlobalState S) (a' a : GlobalAction A) :
    ProbabilityTheory.probTvDist
      (P i (ProbabilityTheory.spliceConfig J s' s)
        (ProbabilityTheory.spliceConfig J a' a)).toMeasure
      (P i s a).toMeasure ≤ ∑ j ∈ J, C i j := by
  rw [dobrushinDynamicsAssm_def] at hdyn
  rcases hdyn with ⟨_, _, _, _, hC, _⟩
  induction J using Finset.cons_induction with
  | empty => simp
  | cons j J hj ih =>
    rw [ProbabilityTheory.spliceConfig_cons hj, ProbabilityTheory.spliceConfig_cons hj,
      Finset.sum_cons]
    have hstep :
        ProbabilityTheory.probTvDist
          (P i (ProbabilityTheory.updateCoord (ProbabilityTheory.spliceConfig J s' s) j (s' j))
            (ProbabilityTheory.updateCoord
              (ProbabilityTheory.spliceConfig J a' a) j (a' j))).toMeasure
          (P i (ProbabilityTheory.spliceConfig J s' s)
            (ProbabilityTheory.spliceConfig J a' a)).toMeasure ≤ C i j := by
      rw [ProbabilityTheory.probTvDist_comm]
      exact hC i j _ _ (s' j) (a' j)
    exact (ProbabilityTheory.probTvDist_triangle _ _ _).trans (add_le_add hstep ih)

/-- Specialization of Lemma 12 (Part 2) to MDP transition kernels `P i s a` under nonempty joint
state-action subset splicing. -/
theorem probTvDist_mdpTrans_splice_le_exp {K : Type*} [Fintype K] (G : SimpleGraph K)
    {S : K → Type*} [∀ k, MeasurableSpace (S k)] {A : K → Type*}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} {C : K → K → ℝ} {β ρ : ℝ}
    (hdyn : DobrushinDynamicsAssm G P γ C β ρ)
    (J : Finset K) (hJ : J.Nonempty) (i : K)
    (s' s : GlobalState S) (a' a : GlobalAction A) :
    ProbabilityTheory.probTvDist
      (P i (ProbabilityTheory.spliceConfig J s' s)
        (ProbabilityTheory.spliceConfig J a' a)).toMeasure
      (P i s a).toMeasure ≤
      ρ * Real.exp (-β * (setDist G J hJ i : ℝ)) := by
  have hdyn' := hdyn
  rw [dobrushinDynamicsAssm_def] at hdyn'
  obtain ⟨hC_nn, hβ, _, _, _, hrow⟩ := hdyn'
  exact (probTvDist_mdpTrans_splice_le_sum G P hdyn J i s' s a' a).trans
    (sum_subset_le_rho_exp G C hC_nn hβ hrow J hJ i)

end Lemma12

/-! ### Lemmas 14 and 13: Multi-Step Transition Decay -/

section MultiStepDecay

/-- Exact $t$-step transition kernel $P^t(\cdot \mid z)$ of a factorized transition family
$P_k(\cdot \mid z)$ on $\prod_{k \in \mathcal{K}} \mathcal{Z}_k$, defined recursively on
$t \in \mathbb{N}$ by $P^0(\cdot \mid z) = \delta_z$ and
$P^{t+1}(\cdot \mid z) = \int P(\cdot \mid x)\, P^t(\mathrm{d}x \mid z)$. -/
def nStepTrans {K : Type*} [Fintype K] [DecidableEq K]
    {Z : K → Type*} [∀ k, Fintype (Z k)]
    (P : ∀ k, (∀ j, Z j) → PMF (Z k)) : ℕ → (∀ j, Z j) → PMF (∀ j, Z j)
  | 0, z => PMF.pure z
  | t + 1, z => (nStepTrans P t z).bind fun x ↦ ProbabilityTheory.prodPMF fun k ↦ P k x

/-- Base step `nStepTrans P 0 z = PMF.pure z`. -/
@[simp]
lemma nStepTrans_zero {K : Type*} [Fintype K] [DecidableEq K]
    {Z : K → Type*} [∀ k, Fintype (Z k)]
    (P : ∀ k, (∀ j, Z j) → PMF (Z k)) (z : ∀ j, Z j) :
    nStepTrans P 0 z = PMF.pure z := by rfl

/-- Recursive step of `nStepTrans`. -/
lemma nStepTrans_succ {K : Type*} [Fintype K] [DecidableEq K]
    {Z : K → Type*} [∀ k, Fintype (Z k)]
    (P : ∀ k, (∀ j, Z j) → PMF (Z k)) (t : ℕ) (z : ∀ j, Z j) :
    nStepTrans P (t + 1) z =
      (nStepTrans P t z).bind fun x ↦ ProbabilityTheory.prodPMF fun k ↦ P k x := by rfl

/-- $k$-th coordinate marginal $P^t_k(\cdot \mid z)$ of the $t$-step transition kernel. -/
def nStepMarginal {K : Type*} [Fintype K] [DecidableEq K]
    {Z : K → Type*} [∀ k, Fintype (Z k)]
    (P : ∀ k, (∀ j, Z j) → PMF (Z k)) (t : ℕ) (k : K) (z : ∀ j, Z j) : PMF (Z k) :=
  (nStepTrans P t z).map fun x ↦ x k

/-- Definitional unfolding of `nStepMarginal`. -/
lemma nStepMarginal_def {K : Type*} [Fintype K] [DecidableEq K]
    {Z : K → Type*} [∀ k, Fintype (Z k)]
    (P : ∀ k, (∀ j, Z j) → PMF (Z k)) (t : ℕ) (k : K) (z : ∀ j, Z j) :
    nStepMarginal P t k z = (nStepTrans P t z).map fun x ↦ x k := by rfl

/-- Single-site total-variation sensitivity
$\delta_i P^t_k = \sup_{z, z'_i} d_{\mathrm{TV}}(P^t_k(\cdot \mid z),
P^t_k(\cdot \mid z^{i \leftarrow z'_i}))$ of the $t$-step $k$-th marginal to site $i$. -/
def nStepSiteSens {K : Type*} [Fintype K] [DecidableEq K]
    {Z : K → Type*} [∀ k, Fintype (Z k)] [∀ k, MeasurableSpace (Z k)]
    (P : ∀ k, (∀ j, Z j) → PMF (Z k)) (t : ℕ) (k i : K) : ℝ :=
  sSup {r : ℝ | ∃ (z : ∀ j, Z j) (z'_i : Z i),
    r = ProbabilityTheory.probTvDist
      (nStepMarginal P t k z).toMeasure
      (nStepMarginal P t k (ProbabilityTheory.updateCoord z i z'_i)).toMeasure}

/-- Definitional unfolding of `nStepSiteSens`. -/
lemma nStepSiteSens_def {K : Type*} [Fintype K] [DecidableEq K]
    {Z : K → Type*} [∀ k, Fintype (Z k)] [∀ k, MeasurableSpace (Z k)]
    (P : ∀ k, (∀ j, Z j) → PMF (Z k)) (t : ℕ) (k i : K) :
    nStepSiteSens P t k i =
      sSup {r : ℝ | ∃ (z : ∀ j, Z j) (z'_i : Z i),
        r = ProbabilityTheory.probTvDist
          (nStepMarginal P t k z).toMeasure
          (nStepMarginal P t k (ProbabilityTheory.updateCoord z i z'_i)).toMeasure} := by rfl

/-- Chapman–Kolmogorov forward-backward decomposition
$P^{t+1}(\cdot \mid z) = \int P^t(\cdot \mid x)\, P(\mathrm{d}x \mid z)$. -/
lemma nStepTrans_succ_eq_bind_prodPMF {K : Type*} [Fintype K] [DecidableEq K]
    {Z : K → Type*} [∀ k, Fintype (Z k)]
    (P : ∀ k, (∀ j, Z j) → PMF (Z k)) (t : ℕ) (z : ∀ j, Z j) :
    nStepTrans P (t + 1) z =
      (ProbabilityTheory.prodPMF fun k ↦ P k z).bind (nStepTrans P t) := by
  induction t generalizing z with
  | zero => simp [nStepTrans]
  | succ t ih =>
    calc
      nStepTrans P (t + 2) z
          = (nStepTrans P (t + 1) z).bind
              (fun x ↦ ProbabilityTheory.prodPMF fun k ↦ P k x) := rfl
      _ = ((ProbabilityTheory.prodPMF fun k ↦ P k z).bind (nStepTrans P t)).bind
            (fun x ↦ ProbabilityTheory.prodPMF fun k ↦ P k x) := by rw [ih z]
      _ = (ProbabilityTheory.prodPMF fun k ↦ P k z).bind (nStepTrans P (t + 1)) := by
          rw [PMF.bind_bind]; rfl

/-- Single-site $t$-step sensitivity is nonnegative. -/
lemma nStepSiteSens_nonneg {K : Type*} [Fintype K] [DecidableEq K]
    {Z : K → Type*} [∀ k, Fintype (Z k)] [∀ k, MeasurableSpace (Z k)]
    (P : ∀ k, (∀ j, Z j) → PMF (Z k)) (t : ℕ) (k i : K) :
    0 ≤ nStepSiteSens P t k i := by
  rw [nStepSiteSens_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ ProbabilityTheory.probTvDist_nonneg _ _

private lemma nStepSiteSens_le_of_forall {K : Type*} [Fintype K] [DecidableEq K]
    {Z : K → Type*} [∀ k, Fintype (Z k)] [∀ k, MeasurableSpace (Z k)]
    (P : ∀ k, (∀ j, Z j) → PMF (Z k)) (t : ℕ) (k i : K) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ (z : ∀ j, Z j) (z'_i : Z i),
      ProbabilityTheory.probTvDist
        (nStepMarginal P t k z).toMeasure
        (nStepMarginal P t k (ProbabilityTheory.updateCoord z i z'_i)).toMeasure ≤ b) :
    nStepSiteSens P t k i ≤ b := by
  rw [nStepSiteSens_def]
  set S_set := {r : ℝ | ∃ (z : ∀ j, Z j) (z'_i : Z i),
    r = ProbabilityTheory.probTvDist
      (nStepMarginal P t k z).toMeasure
      (nStepMarginal P t k (ProbabilityTheory.updateCoord z i z'_i)).toMeasure}
  rcases S_set.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sSup_empty]; exact hb
  · exact csSup_le hne fun _ ⟨z, z'_i, hr⟩ ↦ hr ▸ h z z'_i

/-- Single-site perturbation of `nStepMarginal` is bounded by `nStepSiteSens`. -/
lemma probTvDist_nStepMarginal_update_le {K : Type*} [Fintype K] [DecidableEq K]
    {Z : K → Type*} [∀ k, Fintype (Z k)] [∀ k, MeasurableSpace (Z k)]
    (P : ∀ k, (∀ j, Z j) → PMF (Z k)) (t : ℕ) (k i : K)
    (z : ∀ j, Z j) (z'_i : Z i) :
    ProbabilityTheory.probTvDist
      (nStepMarginal P t k z).toMeasure
      (nStepMarginal P t k (ProbabilityTheory.updateCoord z i z'_i)).toMeasure ≤
      nStepSiteSens P t k i := by
  rw [nStepSiteSens_def]
  refine le_csSup ⟨1, ?_⟩ ⟨z, z'_i, rfl⟩
  rintro _ ⟨w, w', rfl⟩
  exact ProbabilityTheory.probTvDist_le_one _ _

private lemma siteOsc_nStepMarginal_real_le {K : Type*} [Fintype K] [DecidableEq K]
    {Z : K → Type*} [∀ k, Fintype (Z k)] [∀ k, MeasurableSpace (Z k)]
    (P : ∀ k, (∀ j, Z j) → PMF (Z k)) (t : ℕ) (k j : K)
    {B : Set (Z k)} (hB : MeasurableSet B) :
    ProbabilityTheory.siteOsc (fun x ↦ (nStepMarginal P t k x).toMeasure.real B) j ≤
      nStepSiteSens P t k j := by
  refine ProbabilityTheory.siteOsc_le_of_forall (nStepSiteSens_nonneg P t k j) fun x x' hxx' ↦ ?_
  have hx' : x' = ProbabilityTheory.updateCoord x j (x' j) :=
    ProbabilityTheory.eq_updateCoord_of_eq_outside fun m hm ↦ (hxx' m hm).symm
  refine (ProbabilityTheory.abs_measureReal_sub_le_probTvDist
    (nStepMarginal P t k x).toMeasure (nStepMarginal P t k x').toMeasure hB).trans ?_
  rw [hx']
  exact probTvDist_nStepMarginal_update_le P t k j x (x' j)

private lemma nStepMarginal_toMeasure_real_eq {K : Type*} [Fintype K] [DecidableEq K]
    {Z : K → Type*} [∀ k, Fintype (Z k)] [∀ k, MeasurableSpace (Z k)]
    [∀ k, MeasurableSingletonClass (Z k)]
    (P : ∀ k, (∀ j, Z j) → PMF (Z k)) (t : ℕ) (k : K) (z : ∀ j, Z j)
    (B : Set (Z k)) [DecidablePred (· ∈ B)] :
    (nStepMarginal P t k z).toMeasure.real B =
      ∑ y ∈ Finset.univ.filter (· ∈ B), (nStepMarginal P t k z y).toReal := by
  have hB_eq : B = (Finset.univ.filter (· ∈ B) : Set (Z k)) := by ext y; simp
  conv_lhs => rw [measureReal_def, hB_eq]
  rw [PMF.toMeasure_apply_finset (nStepMarginal P t k z) (Finset.univ.filter (· ∈ B)),
    ENNReal.toReal_sum fun y _ ↦ (nStepMarginal P t k z).apply_ne_top y]

/-- **Lemma 14** — Under weighted Dobrushin decay
$\sum_{j \in \mathcal{K}} e^{\beta d(k, j)} C_{kj} \le \rho$ on a connected graph $G$, the
$t$-step coordinate sensitivity satisfies
$$\sum_{i \in \mathcal{K}} e^{\beta d(k, i)} \delta_i P^t_k \le \rho^t.$$ -/
theorem sum_exp_mul_nStepSiteSens_le_pow {K : Type*} [Fintype K] [DecidableEq K]
    {G : SimpleGraph K} (hconn : G.Connected)
    {Z : K → Type*} [∀ k, Fintype (Z k)] [∀ k, MeasurableSpace (Z k)]
    [∀ k, MeasurableSingletonClass (Z k)]
    (P : ∀ k, (∀ j, Z j) → PMF (Z k)) (C : K → K → ℝ) {β ρ : ℝ}
    (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (hC_nonneg : ∀ i j, 0 ≤ C i j)
    (hC : ∀ (i j : K) (z : ∀ k, Z k) (z'_j : Z j),
      ProbabilityTheory.probTvDist
        (P i z).toMeasure
        (P i (ProbabilityTheory.updateCoord z j z'_j)).toMeasure ≤ C i j)
    (hrow : ∀ k : K, ∑ j : K, Real.exp (β * (G.dist k j : ℝ)) * C k j ≤ ρ)
    (t : ℕ) (k : K) :
    ∑ i : K, Real.exp (β * (G.dist k i : ℝ)) * nStepSiteSens P t k i ≤ ρ ^ t := by
  induction t generalizing k with
  | zero =>
    rw [pow_zero]
    have hdiag : nStepSiteSens P 0 k k ≤ 1 :=
      nStepSiteSens_le_of_forall P 0 k k zero_le_one fun _ _ ↦
        ProbabilityTheory.probTvDist_le_one _ _
    have hoff : ∀ i : K, i ≠ k → nStepSiteSens P 0 k i = 0 := fun i hik ↦
      le_antisymm (nStepSiteSens_le_of_forall P 0 k i le_rfl fun z z'_i ↦ by
        have hmarg : nStepMarginal P 0 k z =
            nStepMarginal P 0 k (ProbabilityTheory.updateCoord z i z'_i) := by
          simp [nStepMarginal, nStepTrans, PMF.pure_map,
            ProbabilityTheory.updateCoord_of_ne (Ne.symm hik)]
        rw [hmarg, ProbabilityTheory.probTvDist_self]) (nStepSiteSens_nonneg P 0 k i)
    rw [Finset.sum_eq_single k (fun i _ hik ↦ by rw [hoff i hik, mul_zero])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simpa [SimpleGraph.dist_self] using hdiag
  | succ t ih =>
    have hsens_step : ∀ i : K,
        nStepSiteSens P (t + 1) k i ≤ ∑ j : K, C j i * nStepSiteSens P t k j := by
      intro i
      refine nStepSiteSens_le_of_forall P (t + 1) k i
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC_nonneg j i) (nStepSiteSens_nonneg P t k j)) ?_
      intro z z'_i
      let z' := ProbabilityTheory.updateCoord z i z'_i
      rw [ProbabilityTheory.probTvDist_eq_iSup_abs_measureReal_sub]
      refine ciSup_le fun B ↦ ?_
      by_cases hB : MeasurableSet B
      · rw [ciSup_pos hB]
        classical
        let f : (∀ m, Z m) → ℝ := fun x ↦ (nStepMarginal P t k x).toMeasure.real B
        have hmarg_exp (w : ∀ m, Z m) :
            (nStepMarginal P (t + 1) k w).toMeasure.real B =
              ∑ x : ∀ m, Z m, (ProbabilityTheory.prodPMF (fun m ↦ P m w) x).toReal * f x := by
          rw [nStepMarginal_toMeasure_real_eq]
          have hmarg_apply (y : Z k) :
              (nStepMarginal P (t + 1) k w y).toReal =
                ∑ x : ∀ m, Z m, (ProbabilityTheory.prodPMF (fun m ↦ P m w) x).toReal *
                  (nStepMarginal P t k x y).toReal := by
            simp only [nStepMarginal, nStepTrans_succ_eq_bind_prodPMF, PMF.map_bind,
              PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
                (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
              ENNReal.toReal_mul]
          simp_rw [hmarg_apply]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.mul_sum, ← nStepMarginal_toMeasure_real_eq]
        rw [hmarg_exp z, hmarg_exp z']
        refine (abs_expectation_prodPMF_sub_le (fun m ↦ P m z) (fun m ↦ P m z')
          (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)).trans ?_
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul (hC j i z z'_i)
          (siteOsc_nStepMarginal_real_le P t k j hB) (ProbabilityTheory.siteOsc_nonneg f j)
          (hC_nonneg j i)
      · rw [ciSup_neg hB, Real.sSup_empty]
        exact Finset.sum_nonneg fun j _ ↦
          mul_nonneg (hC_nonneg j i) (nStepSiteSens_nonneg P t k j)
    calc
      ∑ i : K, Real.exp (β * (G.dist k i : ℝ)) * nStepSiteSens P (t + 1) k i
          ≤ ∑ i : K, Real.exp (β * (G.dist k i : ℝ)) *
              ∑ j : K, C j i * nStepSiteSens P t k j :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hsens_step i) (Real.exp_nonneg _)
      _ ≤ (∑ j : K, Real.exp (β * (G.dist k j : ℝ)) * nStepSiteSens P t k j) * ρ :=
            weighted_dobrushin_step hconn hβ hC_nonneg hrow (nStepSiteSens P t k)
              (nStepSiteSens_nonneg P t k) k
      _ ≤ ρ ^ t * ρ := mul_le_mul_of_nonneg_right (ih k) hρ
      _ = ρ ^ (t + 1) := (pow_succ ρ t).symm

/-- **Lemma 13** — If $z$ and $\widetilde{z}$ agree on $N^r_k$, then the
$t$-step coordinate marginals at $k$ satisfy
$d_{\mathrm{TV}}(P^t_k(\cdot \mid z), P^t_k(\cdot \mid \widetilde{z})) \le \rho^t e^{-\beta r}$. -/
theorem probTvDist_nStepMarginal_ball_le {K : Type*} [Fintype K] [DecidableEq K]
    {G : SimpleGraph K} (hconn : G.Connected)
    {Z : K → Type*} [∀ k, Fintype (Z k)] [∀ k, MeasurableSpace (Z k)]
    [∀ k, MeasurableSingletonClass (Z k)]
    (P : ∀ k, (∀ j, Z j) → PMF (Z k)) (C : K → K → ℝ) {β ρ : ℝ}
    (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (hC_nonneg : ∀ i j, 0 ≤ C i j)
    (hC : ∀ (i j : K) (z : ∀ k, Z k) (z'_j : Z j),
      ProbabilityTheory.probTvDist
        (P i z).toMeasure
        (P i (ProbabilityTheory.updateCoord z j z'_j)).toMeasure ≤ C i j)
    (hrow : ∀ k : K, ∑ j : K, Real.exp (β * (G.dist k j : ℝ)) * C k j ≤ ρ)
    (t : ℕ) (k : K) (r : ℕ) (z z' : ∀ j, Z j)
    (hz : ∀ j ∈ ball G k r, z j = z' j) :
    ProbabilityTheory.probTvDist
      (nStepMarginal P t k z).toMeasure
      (nStepMarginal P t k z').toMeasure ≤
      ρ ^ t * Real.exp (-β * (r : ℝ)) := by
  rw [ProbabilityTheory.probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB]
    let g : (∀ j, Z j) → ℝ := fun x ↦ (nStepMarginal P t k x).toMeasure.real B
    have hout : ∀ i : K, i ∉ ballCompl G k r → z i = z' i := fun i hi ↦
      hz i (notMem_ballCompl_iff.mp hi)
    have htele := ProbabilityTheory.abs_sub_le_sum_siteOsc_of_eq_outside (g := g)
      ⟨1, fun _ ↦ (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one⟩ hout
    have hweighted :
        Real.exp (β * (r : ℝ)) * ∑ i ∈ ballCompl G k r, nStepSiteSens P t k i ≤ ρ ^ t := by
      rw [Finset.mul_sum]
      calc
        ∑ i ∈ ballCompl G k r, Real.exp (β * (r : ℝ)) * nStepSiteSens P t k i
            ≤ ∑ i ∈ ballCompl G k r,
                Real.exp (β * (G.dist k i : ℝ)) * nStepSiteSens P t k i := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              rw [mem_ballCompl_iff] at hi
              have hr : (r : ℝ) ≤ (G.dist k i : ℝ) := by exact_mod_cast hi.le
              exact mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr hβ))
                (nStepSiteSens_nonneg P t k i)
        _ ≤ ∑ i : K, Real.exp (β * (G.dist k i : ℝ)) * nStepSiteSens P t k i :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦
              mul_nonneg (Real.exp_nonneg _) (nStepSiteSens_nonneg P t k i)
        _ ≤ ρ ^ t := sum_exp_mul_nStepSiteSens_le_pow hconn P C hβ hρ hC_nonneg hC hrow t k
    have hfactor :
        ∑ i ∈ ballCompl G k r, nStepSiteSens P t k i =
          (Real.exp (β * (r : ℝ)) * ∑ i ∈ ballCompl G k r, nStepSiteSens P t k i) *
            Real.exp (-β * (r : ℝ)) := by
      rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; simp
    calc
      |g z - g z'|
          ≤ ∑ i ∈ ballCompl G k r, ProbabilityTheory.siteOsc g i := htele
      _ ≤ ∑ i ∈ ballCompl G k r, nStepSiteSens P t k i :=
          Finset.sum_le_sum fun i _ ↦ siteOsc_nStepMarginal_real_le P t k i hB
      _ = (Real.exp (β * (r : ℝ)) * ∑ i ∈ ballCompl G k r, nStepSiteSens P t k i) *
            Real.exp (-β * (r : ℝ)) := hfactor
      _ ≤ ρ ^ t * Real.exp (-β * (r : ℝ)) :=
          mul_le_mul_of_nonneg_right hweighted (Real.exp_nonneg _)
  · rw [ciSup_neg hB, Real.sSup_empty]
    exact mul_nonneg (pow_nonneg hρ t) (Real.exp_nonneg _)

end MultiStepDecay

end Papers.arxiv_2109_11692
