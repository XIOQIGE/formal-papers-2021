/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Leonardos, Barnabé Monnot, Daniël
   Reijsbergen, Stratis Skoulakis, Georgios Piliouras, "Dynamical Analysis of the EIP-1559
   Ethereum Fee Market", arXiv:2102.10567 (v3), https://arxiv.org/abs/2102.10567. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10567.Model
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Kernel.Composition.Prod

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic EIP-1559 Base-Fee Markov Chain and Fluid Approximation

This module formalizes the discrete-time, continuous-space stochastic EIP-1559 base-fee process
from Section 2 and Section 3.1 of Leonardos et al. (`arXiv:2102.10567v3`).

## Main declarations

* `Papers.«arxiv-2102.10567».includedTxCount`: number of non-strategic transactions included in
  a block of capacity $T$ at base fee $b$.
* `Papers.«arxiv-2102.10567».arrivalValuationLaw`: joint law of Poisson($\lambda T$) arrivals and
  i.i.d. valuations drawn from $\mu$.
* `Papers.«arxiv-2102.10567».baseFeeMarkovKernel`: explicit one-step Markov transition kernel
  for the EIP-1559 base fee.
* `Papers.«arxiv-2102.10567».integral_includedTxCount_le`: one-step Wald upper bound Eq. (6).
* `Papers.«arxiv-2102.10567».baseFeeProcessLaw`: path law on `ℕ → ℝ` via `markovChainLaw`.
* `Papers.«arxiv-2102.10567».preliminary_markov_and_condExp_le`: Lemma 3.1
  establishing the Markov property (`IsMarkovChain`), reduction of `E[b_{t+1} | ℱ_t]` to
  `E[b_{t+1} | b_t]`, and the conditional expectation bound Eq. (5).
* `Papers.«arxiv-2102.10567».baseFeeStep_fluid_eq_nonAtomicMap`: fluid approximation identity
  (Remark 1).
* `Papers.«arxiv-2102.10567».preliminary_witness_uniform` and
  `Papers.«arxiv-2102.10567».not_condExp_le_nonAtomicMap_of_neg`: inhabited uniform-valuation
  witness and strict counterexample when $b_0 = -1 < 0$.

## Source correspondence

* `model.tex`: Remark 1, Eqs. (2), (3), and (4).
* `theoretical_analysis.tex`: Lemma 3.1, Eqs. (5) and (6).
-/

public section

namespace Papers.arxiv_2102_10567

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped NNReal

section TransitionKernel

/-- Number of non-strategic transactions included in a block of capacity `T` at base fee `b`
with minimum tip `eps`, when `n` transactions arrive with valuations `v : ℕ → ℝ`
(`theoretical_analysis.tex`, Lemma 3.1). -/
noncomputable def includedTxCount (T eps b : ℝ) (n : ℕ) (v : ℕ → ℝ) : ℝ :=
  min T (∑ i : Fin n, if b + eps ≤ v i then (1 : ℝ) else 0)

/-- Definitional unfolding of `includedTxCount`. -/
theorem includedTxCount_def :
    includedTxCount = fun T eps b n v ↦
      min T (∑ i : Fin n, if b + eps ≤ v i then (1 : ℝ) else 0) := by
  rfl

/-- Evaluation lemma for `includedTxCount`. -/
@[simp, grind =]
theorem includedTxCount_apply (T eps b : ℝ) (n : ℕ) (v : ℕ → ℝ) :
    includedTxCount T eps b n v =
      min T (∑ i : Fin n, if b + eps ≤ v i then (1 : ℝ) else 0) := by
  rfl

/-- Joint probability distribution of the Poisson(`lam * T`) arrival count and i.i.d.
valuations drawn from `μ` (`model.tex`, §2.2). -/
noncomputable def arrivalValuationLaw (μ : Measure ℝ) (lam T : ℝ) : Measure (ℕ × (ℕ → ℝ)) :=
  (poissonMeasure (Real.toNNReal (lam * T))).prod (Measure.infinitePi (fun _ : ℕ ↦ μ))

/-- Definitional unfolding of `arrivalValuationLaw`. -/
theorem arrivalValuationLaw_def (μ : Measure ℝ) (lam T : ℝ) :
    arrivalValuationLaw μ lam T =
      (poissonMeasure (Real.toNNReal (lam * T))).prod (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
  rfl

instance instIsProbabilityMeasureArrivalValuationLaw (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (lam T : ℝ) : IsProbabilityMeasure (arrivalValuationLaw μ lam T) := by
  rw [arrivalValuationLaw_def]
  infer_instance

/-- Deterministic one-step base-fee update map `((b, (n, v)) ↦ b_{t+1})` combining the current
base fee `b`, arrival count `n`, and valuations `v` (`model.tex`, Eq. (2)). -/
noncomputable def stepUpdate (d T eps : ℝ) (p : ℝ × (ℕ × (ℕ → ℝ))) : ℝ :=
  baseFeeStep d T (includedTxCount T eps p.1 p.2.1 p.2.2) p.1

/-- Definitional unfolding of `stepUpdate`. -/
theorem stepUpdate_def (d T eps : ℝ) :
    stepUpdate d T eps =
      fun p : ℝ × (ℕ × (ℕ → ℝ)) ↦
        baseFeeStep d T (includedTxCount T eps p.1 p.2.1 p.2.2) p.1 := by
  rfl

/-- Evaluation lemma for `stepUpdate`. -/
@[simp, grind =]
theorem stepUpdate_apply (d T eps : ℝ) (p : ℝ × (ℕ × (ℕ → ℝ))) :
    stepUpdate d T eps p = baseFeeStep d T (includedTxCount T eps p.1 p.2.1 p.2.2) p.1 := by
  rfl

private theorem measurable_rawSum_fixed (eps : ℝ) (n : ℕ) :
    Measurable (fun q : ℝ × (ℕ → ℝ) ↦
      ∑ i : Fin n, if q.1 + eps ≤ q.2 i then (1 : ℝ) else 0) := by
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hle : MeasurableSet {q : ℝ × (ℕ → ℝ) | q.1 + eps ≤ q.2 i} :=
    measurableSet_le (measurable_fst.add measurable_const)
      ((measurable_pi_apply (i : ℕ)).comp measurable_snd)
  exact Measurable.ite hle measurable_const measurable_const

/-- Measurability of the uncurried raw count map
`(b, (n, v)) ↦ ∑ i : Fin n, 1_{b + eps ≤ v i}`. -/
private theorem measurable_rawSum_uncurry (eps : ℝ) :
    Measurable (fun p : ℝ × (ℕ × (ℕ → ℝ)) ↦
      ∑ i : Fin p.2.1, if p.1 + eps ≤ p.2.2 i then (1 : ℝ) else 0) := by
  intro s hs
  have heq : (fun p : ℝ × (ℕ × (ℕ → ℝ)) ↦
      ∑ i : Fin p.2.1, if p.1 + eps ≤ p.2.2 i then (1 : ℝ) else 0) ⁻¹' s =
      ⋃ n : ℕ, ((fun p : ℝ × (ℕ × (ℕ → ℝ)) ↦ p.2.1) ⁻¹' {n}) ∩
        ((fun p : ℝ × (ℕ × (ℕ → ℝ)) ↦ (p.1, p.2.2)) ⁻¹'
          ((fun q : ℝ × (ℕ → ℝ) ↦
            ∑ i : Fin n, if q.1 + eps ≤ q.2 i then (1 : ℝ) else 0) ⁻¹' s)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro hp
      exact ⟨p.2.1, rfl, hp⟩
    · rintro ⟨n, rfl, hp⟩
      exact hp
  rw [heq]
  refine MeasurableSet.iUnion fun n ↦ MeasurableSet.inter ?_ ?_
  · exact (measurable_fst.comp measurable_snd) (measurableSet_singleton n)
  · exact (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      (measurable_rawSum_fixed eps n hs)

/-- Measurability of `stepUpdate d T eps`. -/
theorem measurable_stepUpdate (d T eps : ℝ) : Measurable (stepUpdate d T eps) := by
  rw [stepUpdate_def]
  have hcount :
      Measurable (fun p : ℝ × (ℕ × (ℕ → ℝ)) ↦ includedTxCount T eps p.1 p.2.1 p.2.2) := by
    simp_rw [includedTxCount_apply]
    exact measurable_const.min (measurable_rawSum_uncurry eps)
  simp_rw [baseFeeStep_apply]
  exact measurable_fst.mul
    (measurable_const.add (measurable_const.mul ((hcount.sub measurable_const).div_const _)))

/-- One-step Markov transition kernel for the discrete-time EIP-1559 base fee process
(`theoretical_analysis.tex`, Lemma 3.1). -/
noncomputable def baseFeeMarkovKernel (μ : Measure ℝ) (d lam T eps : ℝ) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ (arrivalValuationLaw μ lam T)).map (stepUpdate d T eps)

/-- Definitional unfolding of `baseFeeMarkovKernel`. -/
theorem baseFeeMarkovKernel_def (μ : Measure ℝ) (d lam T eps : ℝ) :
    baseFeeMarkovKernel μ d lam T eps =
      (Kernel.id ×ₖ Kernel.const ℝ (arrivalValuationLaw μ lam T)).map (stepUpdate d T eps) := by
  rfl

/-- `baseFeeMarkovKernel` is a Markov kernel whenever `μ` is a probability measure. -/
instance isMarkovKernel_baseFeeMarkovKernel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (d lam T eps : ℝ) : IsMarkovKernel (baseFeeMarkovKernel μ d lam T eps) := by
  rw [baseFeeMarkovKernel_def]
  exact ProbabilityTheory.Kernel.IsMarkovKernel.map _ (measurable_stepUpdate d T eps)

/-- Explicit pushforward description of `baseFeeMarkovKernel μ d lam T eps b`. -/
theorem baseFeeMarkovKernel_apply (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (d lam T eps b : ℝ) :
    baseFeeMarkovKernel μ d lam T eps b =
      (arrivalValuationLaw μ lam T).map
        (fun q ↦ baseFeeStep d T (includedTxCount T eps b q.1 q.2) b) := by
  rw [baseFeeMarkovKernel_def, Kernel.map_apply _ (measurable_stepUpdate d T eps),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_stepUpdate d T eps) measurable_prodMk_left]
  rfl

private theorem includedTxCount_le_max (T eps b : ℝ) (n : ℕ) (v : ℕ → ℝ) :
    |includedTxCount T eps b n v| ≤ max |min T 0| |T| := by
  rw [includedTxCount_apply]
  have hsum : 0 ≤ ∑ i : Fin n, if b + eps ≤ v i then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
  have hlo : min T 0 ≤ min T (∑ i : Fin n, if b + eps ≤ v i then (1 : ℝ) else 0) :=
    min_le_min_left T hsum
  have hhi : min T (∑ i : Fin n, if b + eps ≤ v i then (1 : ℝ) else 0) ≤ T := min_le_left _ _
  rw [abs_le]
  constructor
  · exact (neg_le.mpr (le_trans (neg_le_abs _) (le_max_left _ _))).trans hlo
  · exact hhi.trans ((le_abs_self T).trans (le_max_right _ _))

private theorem abs_baseFeeStep_includedTxCount_le (d T eps b : ℝ) (n : ℕ) (v : ℕ → ℝ) :
    |baseFeeStep d T (includedTxCount T eps b n v) b| ≤
      |b| * (1 + |d| * ((max |min T 0| |T| + |T / 2|) / |T / 2|)) := by
  rw [baseFeeStep_apply, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg b)
  calc
    |1 + d * ((includedTxCount T eps b n v - T / 2) / (T / 2))|
      ≤ |1| + |d * ((includedTxCount T eps b n v - T / 2) / (T / 2))| := abs_add_le _ _
    _ = 1 + |d| * (|includedTxCount T eps b n v - T / 2| / |T / 2|) := by
        rw [abs_one, abs_mul, abs_div]
    _ ≤ 1 + |d| * ((max |min T 0| |T| + |T / 2|) / |T / 2|) := by
        gcongr
        exact (abs_sub _ _).trans (add_le_add_left (includedTxCount_le_max T eps b n v) _)

private theorem includedTxCount_nonneg {T : ℝ} (hT : 0 ≤ T) (eps b : ℝ) (n : ℕ)
    (v : ℕ → ℝ) : 0 ≤ includedTxCount T eps b n v := by
  rw [includedTxCount_apply]
  exact le_min hT (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num)

private theorem includedTxCount_le_cap (T eps b : ℝ) (n : ℕ) (v : ℕ → ℝ) :
    includedTxCount T eps b n v ≤ T := by
  rw [includedTxCount_apply]
  exact min_le_left _ _

private theorem baseFeeStep_includedTxCount_nonneg {d T : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hT : 0 < T) {b : ℝ} (hb : 0 ≤ b) (eps : ℝ) (n : ℕ) (v : ℕ → ℝ) :
    0 ≤ baseFeeStep d T (includedTxCount T eps b n v) b := by
  rw [baseFeeStep_apply]
  have hT2 : 0 < T / 2 := half_pos hT
  have hg0 : 0 ≤ includedTxCount T eps b n v := includedTxCount_nonneg hT.le eps b n v
  have hdiv : -1 ≤ (includedTxCount T eps b n v - T / 2) / (T / 2) := by
    rw [le_div_iff₀ hT2]
    linarith
  have hmul : -d ≤ d * ((includedTxCount T eps b n v - T / 2) / (T / 2)) := by
    have := mul_le_mul_of_nonneg_left hdiv hd0
    linarith
  exact mul_nonneg hb (by linarith)

private theorem abs_baseFeeStep_includedTxCount_le_of_step {d T : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hT : 0 < T) (b eps : ℝ) (n : ℕ) (v : ℕ → ℝ) :
    |baseFeeStep d T (includedTxCount T eps b n v) b| ≤ (1 + d) * |b| := by
  rw [baseFeeStep_apply, abs_mul]
  have hT2 : 0 < T / 2 := half_pos hT
  have hg0 : 0 ≤ includedTxCount T eps b n v := includedTxCount_nonneg hT.le eps b n v
  have hgT : includedTxCount T eps b n v ≤ T := includedTxCount_le_cap T eps b n v
  have hdiv_lo : -1 ≤ (includedTxCount T eps b n v - T / 2) / (T / 2) := by
    rw [le_div_iff₀ hT2]; linarith
  have hdiv_hi : (includedTxCount T eps b n v - T / 2) / (T / 2) ≤ 1 := by
    rw [div_le_one hT2]; linarith
  have hfac0 : 0 ≤ 1 + d * ((includedTxCount T eps b n v - T / 2) / (T / 2)) := by
    have := mul_le_mul_of_nonneg_left hdiv_lo hd0
    linarith
  have hfac1 : 1 + d * ((includedTxCount T eps b n v - T / 2) / (T / 2)) ≤ 1 + d := by
    have := mul_le_mul_of_nonneg_left hdiv_hi hd0
    linarith
  rw [abs_of_nonneg hfac0, mul_comm (1 + d) |b|]
  exact mul_le_mul_of_nonneg_left hfac1 (abs_nonneg b)

end TransitionKernel

section OneStepExpectation

/-- For a real probability measure with continuous `cdf`, the closed upper tail `Ici x` has
probability equal to `survivalFun μ x`. -/
theorem measureReal_Ici_of_continuous_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Continuous (cdf μ)) (x : ℝ) : μ.real (Ici x) = survivalFun μ x := by
  have hsing : μ {x} = 0 := (Measure.continuousAt_cdf_iff μ x).mp hμ.continuousAt
  have hIoi : μ (Ici x) = μ (Ioi x) := by
    have hsub : Ici x ⊆ Ioi x ∪ {x} := fun y hy ↦
      (lt_or_eq_of_le hy).imp_right fun h ↦ h.symm
    refine le_antisymm ?_ (measure_mono Ioi_subset_Ici_self)
    calc
      μ (Ici x) ≤ μ (Ioi x ∪ {x}) := measure_mono hsub
      _ ≤ μ (Ioi x) + μ {x} := measure_union_le _ _
      _ = μ (Ioi x) := by simp [hsing]
  rw [measureReal_def, hIoi, ← measureReal_def, Measure.measureReal_Ioi_eq_one_sub_cdf,
    survivalFun_apply]

/-- Expected number of included non-strategic users given fixed arrival count `n : ℕ`. -/
theorem integral_sum_infinitePi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Continuous (cdf μ)) (b eps : ℝ) (n : ℕ) :
    ∫ v : ℕ → ℝ, (∑ i : Fin n, if b + eps ≤ v i then (1 : ℝ) else 0)
      ∂(Measure.infinitePi fun _ : ℕ ↦ μ) = (n : ℝ) * survivalFun μ (b + eps) := by
  let piMu : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun v : ℕ → ℝ ↦ if b + eps ≤ v i then (1 : ℝ) else 0) piMu := by
    intro i _
    have hm : Measurable (fun v : ℕ → ℝ ↦ if b + eps ≤ v i then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply (i : ℕ)))
        measurable_const measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun v ↦ ?_)
    split_ifs <;> norm_num
  rw [integral_finsetSum _ hint]
  have heach (i : Fin n) :
      ∫ v : ℕ → ℝ, (if b + eps ≤ v i then (1 : ℝ) else 0) ∂piMu = survivalFun μ (b + eps) := by
    let g : ℝ → ℝ := (Ici (b + eps)).indicator (1 : ℝ → ℝ)
    have hg_meas : Measurable g := measurable_const.indicator measurableSet_Ici
    have hcomp : (fun v : ℕ → ℝ ↦ if b + eps ≤ v i then (1 : ℝ) else 0) =
        fun v ↦ g (v i) := by
      funext v
      simp [g, Set.indicator_apply, Set.mem_Ici]
    rw [hcomp, ← integral_map (measurable_pi_apply (i : ℕ)).aemeasurable
      hg_meas.aestronglyMeasurable, Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ) (i : ℕ)]
    dsimp only [g]
    rw [integral_indicator_one measurableSet_Ici]
    exact measureReal_Ici_of_continuous_cdf hμ (b + eps)
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Integrability of the uncapped included-transaction count under `arrivalValuationLaw`. -/
theorem integrable_rawTxCount_arrivalValuationLaw (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (lam T b eps : ℝ) :
    Integrable (fun q : ℕ × (ℕ → ℝ) ↦ ∑ i : Fin q.1, if b + eps ≤ q.2 i then (1 : ℝ) else 0)
      (arrivalValuationLaw μ lam T) := by
  let piMu : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let r : ℝ≥0 := Real.toNNReal (lam * T)
  have hm_raw : Measurable (fun q : ℕ × (ℕ → ℝ) ↦
      ∑ i : Fin q.1, if b + eps ≤ q.2 i then (1 : ℝ) else 0) :=
    (measurable_rawSum_uncurry eps).comp (measurable_const.prodMk measurable_id)
  have hpoiss : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
    simpa only [Real.rpow_one] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (p := 1) (by norm_num)
  have hfst : Integrable (fun q : ℕ × (ℕ → ℝ) ↦ (q.1 : ℝ)) (arrivalValuationLaw μ lam T) := by
    rw [arrivalValuationLaw_def]
    refine (integrable_map_measure (f := Prod.fst) (g := fun n : ℕ ↦ (n : ℝ))
      measurable_from_top.aestronglyMeasurable measurable_fst.aemeasurable).mp ?_
    change Integrable (fun n : ℕ ↦ (n : ℝ)) (((poissonMeasure r).prod piMu).fst)
    rwa [Measure.fst_prod]
  refine Integrable.mono' hfst hm_raw.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
  have hnn : 0 ≤ ∑ i : Fin q.1, if b + eps ≤ q.2 i then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
  rw [Real.norm_of_nonneg hnn]
  calc
    ∑ i : Fin q.1, (if b + eps ≤ q.2 i then (1 : ℝ) else 0)
      ≤ ∑ _i : Fin q.1, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
    _ = (q.1 : ℝ) := by simp

/-- Uncapped Wald expectation under `arrivalValuationLaw`:
`E[∑_{i < N} 1_{v_i ≥ b + eps}] = lam * T * survivalFun μ (b + eps)`. -/
theorem integral_rawTxCount_arrivalValuationLaw {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Continuous (cdf μ)) {lam T : ℝ} (hlam : 0 ≤ lam) (hT : 0 ≤ T) (b eps : ℝ) :
    ∫ q : ℕ × (ℕ → ℝ), (∑ i : Fin q.1, if b + eps ≤ q.2 i then (1 : ℝ) else 0)
      ∂arrivalValuationLaw μ lam T = lam * T * survivalFun μ (b + eps) := by
  rw [arrivalValuationLaw_def,
    integral_prod _ (by simpa only [arrivalValuationLaw_def] using
      integrable_rawTxCount_arrivalValuationLaw μ lam T b eps)]
  simp_rw [integral_sum_infinitePi hμ b eps]
  rw [integral_mul_const, TauCeti.Probability.integral_natCast_poissonMeasure,
    Real.coe_toNNReal _ (mul_nonneg hlam hT)]

/-- Integrability of `includedTxCount` under `arrivalValuationLaw`. -/
theorem integrable_includedTxCount_arrivalValuationLaw (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (lam T b eps : ℝ) :
    Integrable (fun q : ℕ × (ℕ → ℝ) ↦ includedTxCount T eps b q.1 q.2)
      (arrivalValuationLaw μ lam T) := by
  have hm : Measurable (fun q : ℕ × (ℕ → ℝ) ↦ includedTxCount T eps b q.1 q.2) := by
    simp_rw [includedTxCount_apply]
    exact measurable_const.min
      ((measurable_rawSum_uncurry eps).comp (measurable_const.prodMk measurable_id))
  exact Integrable.of_bound hm.aestronglyMeasurable (max |min T 0| |T|)
    (Eventually.of_forall fun q ↦ by
      simpa only [Real.norm_eq_abs] using includedTxCount_le_max T eps b q.1 q.2)

/-- One-step Wald conditional expectation upper bound (`theoretical_analysis.tex`,
Eq. (6)):
`E[min(T, ∑_{i < N} 1_{v_i ≥ b + eps})] ≤ min(T, lam * T * survivalFun μ (b + eps))`. -/
theorem integral_includedTxCount_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Continuous (cdf μ)) {lam T : ℝ} (hlam : 0 ≤ lam) (hT : 0 ≤ T) (b eps : ℝ) :
    ∫ q : ℕ × (ℕ → ℝ), includedTxCount T eps b q.1 q.2 ∂arrivalValuationLaw μ lam T ≤
      min T (lam * T * survivalFun μ (b + eps)) := by
  have h1 : ∫ q : ℕ × (ℕ → ℝ), includedTxCount T eps b q.1 q.2 ∂arrivalValuationLaw μ lam T ≤
      T := by
    have hc : ∫ _q : ℕ × (ℕ → ℝ), T ∂arrivalValuationLaw μ lam T = T := by
      simp [integral_const]
    have hle : ∫ q : ℕ × (ℕ → ℝ), includedTxCount T eps b q.1 q.2 ∂arrivalValuationLaw μ lam T ≤
        ∫ _q : ℕ × (ℕ → ℝ), T ∂arrivalValuationLaw μ lam T :=
      integral_mono (integrable_includedTxCount_arrivalValuationLaw μ lam T b eps)
        (integrable_const T) fun q ↦ includedTxCount_le_cap T eps b q.1 q.2
    exact hle.trans_eq hc
  have h2 : ∫ q : ℕ × (ℕ → ℝ), includedTxCount T eps b q.1 q.2 ∂arrivalValuationLaw μ lam T ≤
      lam * T * survivalFun μ (b + eps) := by
    rw [← integral_rawTxCount_arrivalValuationLaw hμ hlam hT b eps]
    exact integral_mono (integrable_includedTxCount_arrivalValuationLaw μ lam T b eps)
      (integrable_rawTxCount_arrivalValuationLaw μ lam T b eps)
      fun q ↦ min_le_right _ _
  exact le_min h1 h2

/-- Integrability of `id` under `baseFeeMarkovKernel μ d lam T eps b`. -/
theorem integrable_id_baseFeeMarkovKernel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (d lam T eps b : ℝ) : Integrable id (baseFeeMarkovKernel μ d lam T eps b) := by
  rw [baseFeeMarkovKernel_apply]
  have hm : Measurable (fun q : ℕ × (ℕ → ℝ) ↦
      baseFeeStep d T (includedTxCount T eps b q.1 q.2) b) :=
    (measurable_stepUpdate d T eps).comp (measurable_const.prodMk measurable_id)
  refine (integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable).mpr ?_
  exact Integrable.of_bound hm.aestronglyMeasurable
    (|b| * (1 + |d| * ((max |min T 0| |T| + |T / 2|) / |T / 2|)))
    (Eventually.of_forall fun q ↦ by
      simpa only [Function.comp_def, id_eq, Real.norm_eq_abs] using
        abs_baseFeeStep_includedTxCount_le d T eps b q.1 q.2)

/-- Exact linearity of the one-step conditional expectation of `baseFeeMarkovKernel`:
`E[b' | b] = baseFeeStep d T (E[includedTxCount T eps b]) b`. -/
theorem integral_baseFeeMarkovKernel_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (d lam T eps b : ℝ) :
    ∫ b', b' ∂baseFeeMarkovKernel μ d lam T eps b =
      baseFeeStep d T
        (∫ q : ℕ × (ℕ → ℝ), includedTxCount T eps b q.1 q.2 ∂arrivalValuationLaw μ lam T) b := by
  have hm : Measurable (fun q : ℕ × (ℕ → ℝ) ↦
      baseFeeStep d T (includedTxCount T eps b q.1 q.2) b) :=
    (measurable_stepUpdate d T eps).comp (measurable_const.prodMk measurable_id)
  rw [baseFeeMarkovKernel_apply]
  change ∫ b', id b' ∂(arrivalValuationLaw μ lam T).map
      (fun q ↦ baseFeeStep d T (includedTxCount T eps b q.1 q.2) b) = _
  rw [integral_map hm.aemeasurable measurable_id.aestronglyMeasurable]
  simp_rw [id_eq, baseFeeStep_apply]
  have hint := integrable_includedTxCount_arrivalValuationLaw μ lam T b eps
  have hint_sub : Integrable (fun q : ℕ × (ℕ → ℝ) ↦
      (includedTxCount T eps b q.1 q.2 - T / 2) / (T / 2)) (arrivalValuationLaw μ lam T) :=
    (hint.sub (integrable_const (T / 2))).div_const (T / 2)
  rw [integral_const_mul, integral_add (integrable_const 1) (hint_sub.const_mul d),
    integral_const, smul_eq_mul, probReal_univ, one_mul,
    integral_const_mul, integral_div, integral_sub hint (integrable_const (T / 2)),
    integral_const, smul_eq_mul, probReal_univ, one_mul]

/-- One-step conditional expectation bound for `b ≥ 0` (`theoretical_analysis.tex`, Eq. (5)):
`∫ b', b' ∂(baseFeeMarkovKernel μ d lam T eps b) ≤ nonAtomicMap μ d lam eps b`. -/
theorem integral_baseFeeMarkovKernel_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Continuous (cdf μ)) {d lam T : ℝ} (hd : 0 ≤ d) (hlam : 0 ≤ lam) (hT : 0 < T)
    {b : ℝ} (hb : 0 ≤ b) (eps : ℝ) :
    ∫ b', b' ∂baseFeeMarkovKernel μ d lam T eps b ≤ nonAtomicMap μ d lam eps b := by
  rw [integral_baseFeeMarkovKernel_eq, baseFeeStep_apply, ← fluid_model_eq_nonAtomicMap hT]
  have hmin := integral_includedTxCount_le hμ hlam hT.le b eps
  have hT2 : 0 < T / 2 := half_pos hT
  have hfac : 0 ≤ b * (d / (T / 2)) := by positivity
  have hrew : b * (1 + d * ((∫ q, includedTxCount T eps b q.1 q.2
      ∂arrivalValuationLaw μ lam T - T / 2) / (T / 2))) =
      b + b * (d / (T / 2)) *
        (∫ q, includedTxCount T eps b q.1 q.2 ∂arrivalValuationLaw μ lam T - T / 2) := by
    ring
  rw [hrew]
  gcongr

end OneStepExpectation

section ProcessAndTheorem

/-- Path law of the discrete-time EIP-1559 base-fee stochastic process on `ℕ → ℝ` with initial
distribution `ν` (`theoretical_analysis.tex`, Lemma 3.1). -/
noncomputable def baseFeeProcessLaw (ν μ : Measure ℝ) [IsProbabilityMeasure μ]
    (d lam T eps : ℝ) : Measure (ℕ → ℝ) :=
  markovChainLaw ν (baseFeeMarkovKernel μ d lam T eps)

/-- Definitional unfolding of `baseFeeProcessLaw`. -/
theorem baseFeeProcessLaw_def (ν μ : Measure ℝ) [IsProbabilityMeasure μ] (d lam T eps : ℝ) :
    baseFeeProcessLaw ν μ d lam T eps = markovChainLaw ν (baseFeeMarkovKernel μ d lam T eps) := by
  rfl

instance instIsProbabilityMeasureBaseFeeProcessLaw (ν μ : Measure ℝ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (d lam T eps : ℝ) :
    IsProbabilityMeasure (baseFeeProcessLaw ν μ d lam T eps) := by
  rw [baseFeeProcessLaw_def]
  infer_instance

instance instIsFiniteMeasureBaseFeeProcessLaw (ν μ : Measure ℝ) [IsFiniteMeasure ν]
    [IsProbabilityMeasure μ] (d lam T eps : ℝ) :
    IsFiniteMeasure (baseFeeProcessLaw ν μ d lam T eps) := by
  rw [baseFeeProcessLaw_def]
  infer_instance

/-- The coordinate process `(ω, t) ↦ ω t` under `baseFeeProcessLaw` is a homogeneous Markov
chain relative to the natural history filtration `Filtration.piLE`. -/
theorem isMarkovChain_baseFeeProcess (ν μ : Measure ℝ) [IsFiniteMeasure ν]
    [IsProbabilityMeasure μ] (d lam T eps : ℝ) :
    IsMarkovChain Filtration.piLE (fun t (x : ℕ → ℝ) ↦ x t)
      (baseFeeMarkovKernel μ d lam T eps) (baseFeeProcessLaw ν μ d lam T eps) :=
  isMarkovChain_markovChainLaw ν (baseFeeMarkovKernel μ d lam T eps)

private theorem ae_nonneg_baseFeeKernel_of_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {d lam T : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hT : 0 < T) {b : ℝ} (hb : 0 ≤ b) (eps : ℝ) :
    ∀ᵐ b' ∂baseFeeMarkovKernel μ d lam T eps b, 0 ≤ b' := by
  rw [baseFeeMarkovKernel_apply]
  have hm : Measurable (fun q : ℕ × (ℕ → ℝ) ↦
      baseFeeStep d T (includedTxCount T eps b q.1 q.2) b) :=
    (measurable_stepUpdate d T eps).comp (measurable_const.prodMk measurable_id)
  refine (ae_map_iff hm.aemeasurable measurableSet_Ici).mpr ?_
  exact Eventually.of_forall fun q ↦
    baseFeeStep_includedTxCount_nonneg hd0 hd1 hT hb eps q.1 q.2

private theorem ae_nonneg_pow_comp {ν μ : Measure ℝ} [IsProbabilityMeasure μ]
    {d : ℝ} (lam : ℝ) {T : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hT : 0 < T) (eps : ℝ)
    (hν : ∀ᵐ b ∂ν, 0 ≤ b) :
    ∀ t : ℕ, ∀ᵐ b ∂(((baseFeeMarkovKernel μ d lam T eps) ^ t : Kernel ℝ ℝ) ∘ₘ ν), 0 ≤ b := by
  let κ := baseFeeMarkovKernel μ d lam T eps
  intro t
  induction t with
  | zero =>
    simpa [ProbabilityTheory.Kernel.one_def] using hν
  | succ t ih =>
    rw [add_comm, Kernel.pow_add, pow_one, ← Measure.comp_assoc]
    exact Measure.ae_comp_of_ae_ae measurableSet_Ici
      (ih.mono fun b hb ↦ ae_nonneg_baseFeeKernel_of_nonneg hd0 hd1 hT hb eps)

/-- Under `0 ≤ d ≤ 1`, `0 < T`, and a.e. nonnegative initial fee, the base fee `ω t` remains
almost surely nonnegative at every block height `t : ℕ`. -/
theorem ae_nonneg_baseFeeProcess {ν : Measure ℝ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (lam : ℝ) {d T : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hT : 0 < T) (eps : ℝ)
    (hν : ∀ᵐ b ∂ν, 0 ≤ b) (t : ℕ) :
    ∀ᵐ ω ∂baseFeeProcessLaw ν μ d lam T eps, 0 ≤ ω t := by
  have hpow := ae_nonneg_pow_comp (μ := μ) lam hd0 hd1 hT eps hν t
  rw [← Measure.markovChainLaw_map_eval (ν := ν) (κ := baseFeeMarkovKernel μ d lam T eps) t,
    ← baseFeeProcessLaw_def] at hpow
  exact (ae_map_iff (measurable_pi_apply t).aemeasurable measurableSet_Ici).mp hpow

private theorem integrable_id_baseFeeKernel_norm_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {d : ℝ} (lam : ℝ) {T : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hT : 0 < T) (eps b : ℝ) :
    ∫ b', ‖b'‖ ∂baseFeeMarkovKernel μ d lam T eps b ≤ (1 + d) * ‖b‖ := by
  rw [baseFeeMarkovKernel_apply]
  have hm : Measurable (fun q : ℕ × (ℕ → ℝ) ↦
      baseFeeStep d T (includedTxCount T eps b q.1 q.2) b) :=
    (measurable_stepUpdate d T eps).comp (measurable_const.prodMk measurable_id)
  rw [integral_map hm.aemeasurable measurable_norm.aestronglyMeasurable]
  have hint : Integrable (fun q : ℕ × (ℕ → ℝ) ↦
      ‖baseFeeStep d T (includedTxCount T eps b q.1 q.2) b‖)
      (arrivalValuationLaw μ lam T) := by
    refine Integrable.of_bound ((measurable_norm.comp hm).aestronglyMeasurable)
      ((1 + d) * |b|) (Eventually.of_forall fun q ↦ ?_)
    simpa only [Real.norm_eq_abs, abs_abs] using
      abs_baseFeeStep_includedTxCount_le_of_step hd0 hd1 hT b eps q.1 q.2
  have hc : ∫ _q : ℕ × (ℕ → ℝ), (1 + d) * ‖b‖ ∂arrivalValuationLaw μ lam T = (1 + d) * ‖b‖ := by
    simp [integral_const]
  have hle : ∫ q : ℕ × (ℕ → ℝ), ‖baseFeeStep d T (includedTxCount T eps b q.1 q.2) b‖
      ∂arrivalValuationLaw μ lam T ≤
      ∫ _q : ℕ × (ℕ → ℝ), (1 + d) * ‖b‖ ∂arrivalValuationLaw μ lam T :=
    integral_mono hint (integrable_const _) fun q ↦ by
      simpa only [Real.norm_eq_abs] using
        abs_baseFeeStep_includedTxCount_le_of_step hd0 hd1 hT b eps q.1 q.2
  exact hle.trans_eq hc

private theorem integrable_id_pow_comp {ν μ : Measure ℝ}
    [IsProbabilityMeasure μ] {d : ℝ} (lam : ℝ) {T : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hT : 0 < T)
    (eps : ℝ) (hν : Integrable id ν) :
    ∀ t : ℕ, Integrable id (((baseFeeMarkovKernel μ d lam T eps) ^ t : Kernel ℝ ℝ) ∘ₘ ν) := by
  let κ := baseFeeMarkovKernel μ d lam T eps
  intro t
  induction t with
  | zero =>
    simpa [ProbabilityTheory.Kernel.one_def] using hν
  | succ t ih =>
    rw [add_comm, Kernel.pow_add, pow_one, ← Measure.comp_assoc]
    set ρ := ((κ ^ t : Kernel ℝ ℝ) ∘ₘ ν)
    refine (Measure.integrable_comp_iff (κ := κ) (μ := ρ)
      measurable_id.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun b ↦ integrable_id_baseFeeMarkovKernel μ d lam T eps b
    · have hm : AEStronglyMeasurable (fun b : ℝ ↦ ∫ y, ‖y‖ ∂κ b) ρ :=
        measurable_id.stronglyMeasurable.norm.integral_kernel.aestronglyMeasurable
      have hdom : Integrable (fun b : ℝ ↦ (1 + d) * ‖b‖) ρ := by
        simpa only [id_eq] using ih.norm.const_mul (1 + d)
      refine Integrable.mono' hdom hm (Eventually.of_forall fun b ↦ ?_)
      have hnn : 0 ≤ ∫ y, ‖y‖ ∂κ b := integral_nonneg fun y ↦ norm_nonneg y
      simp only [id_eq, Real.norm_of_nonneg hnn]
      exact integrable_id_baseFeeKernel_norm_le lam hd0 hd1 hT eps b

/-- Under `0 ≤ d ≤ 1` and `0 < T`, if the initial distribution `ν` is integrable, then the
coordinate random variable `ω ↦ ω t` is integrable under `baseFeeProcessLaw` at every time `t`.
-/
theorem integrable_eval_baseFeeProcess {ν : Measure ℝ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (lam : ℝ) {d T : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hT : 0 < T)
    (eps : ℝ) (hν : Integrable id ν) (t : ℕ) :
    Integrable (fun ω : ℕ → ℝ ↦ ω t) (baseFeeProcessLaw ν μ d lam T eps) := by
  rw [baseFeeProcessLaw_def]
  refine (integrable_map_measure (f := fun ω : ℕ → ℝ ↦ ω t) (g := id)
    measurable_id.aestronglyMeasurable (measurable_pi_apply t).aemeasurable).mp ?_
  rw [Measure.markovChainLaw_map_eval]
  exact integrable_id_pow_comp lam hd0 hd1 hT eps hν t

/-- Exact Markov reduction of the conditional expectation of `b_{t+1}` given the history
filtration `Filtration.piLE t` to the one-step kernel integral at `x t`. -/
theorem condExp_baseFeeProcess_eq_kernel {ν : Measure ℝ} (μ : Measure ℝ) [IsFiniteMeasure ν]
    [IsProbabilityMeasure μ] (lam : ℝ) {d T : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hT : 0 < T)
    (eps : ℝ) (hν : Integrable id ν) (t : ℕ) :
    (baseFeeProcessLaw ν μ d lam T eps)[fun x : ℕ → ℝ ↦ x (t + 1) | Filtration.piLE t]
      =ᵐ[baseFeeProcessLaw ν μ d lam T eps]
        fun x ↦ ∫ b', b' ∂baseFeeMarkovKernel μ d lam T eps (x t) := by
  let κ := baseFeeMarkovKernel μ d lam T eps
  have htest : Integrable (fun y : ℕ → ℝ ↦ y 1)
      (markovChainLaw ((κ ^ t : Kernel ℝ ℝ) ∘ₘ ν) κ) := by
    have : IsFiniteMeasure ((κ ^ t : Kernel ℝ ℝ) ∘ₘ ν) := inferInstance
    rw [← baseFeeProcessLaw_def]
    exact integrable_eval_baseFeeProcess μ lam hd0 hd1 hT eps
      (integrable_id_pow_comp lam hd0 hd1 hT eps hν t) 1
  have hce := Measure.condExp_shift_iterate_markovChainLaw ν κ t htest
  have heq (b : ℝ) :
      (∫ y : ℕ → ℝ, y 1 ∂markovChainLaw (Measure.dirac b) κ) = ∫ b', b' ∂κ b := by
    have hmap := integral_map (μ := markovChainLaw (Measure.dirac b) κ)
      (φ := fun y : ℕ → ℝ ↦ y 1) (f := fun b' : ℝ ↦ b')
      (measurable_pi_apply 1).aemeasurable measurable_id.aestronglyMeasurable
    rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind κ.measurable] at hmap
    exact hmap.symm
  simpa only [baseFeeProcessLaw_def, TauCeti.Probability.shift_iterate_apply, Nat.add_comm 1 t,
    heq] using hce

/-- Equivalence of conditional expectations given the full history `Filtration.piLE t` and given
only the current base fee `b_t` (`MeasurableSpace.comap (fun x ↦ x t) inferInstance`). -/
theorem condExp_piLE_eq_condExp_comap {ν : Measure ℝ} (μ : Measure ℝ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (lam : ℝ) {d T : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hT : 0 < T)
    (eps : ℝ) (hν : Integrable id ν) (t : ℕ) :
    (baseFeeProcessLaw ν μ d lam T eps)[fun x : ℕ → ℝ ↦ x (t + 1) | Filtration.piLE t]
      =ᵐ[baseFeeProcessLaw ν μ d lam T eps]
        (baseFeeProcessLaw ν μ d lam T eps)[fun x : ℕ → ℝ ↦ x (t + 1) |
          MeasurableSpace.comap (fun x : ℕ → ℝ ↦ x t) inferInstance] := by
  let P := baseFeeProcessLaw ν μ d lam T eps
  let κ := baseFeeMarkovKernel μ d lam T eps
  let m : MeasurableSpace (ℕ → ℝ) :=
    MeasurableSpace.comap (fun x : ℕ → ℝ ↦ x t) (inferInstance : MeasurableSpace ℝ)
  have hm_le : m ≤ Filtration.piLE t := Measurable.comap_le (Filtration.adapted_piLE t)
  have hm_top := (Filtration.piLE (X := fun _ : ℕ ↦ ℝ)).le t
  have hce := condExp_baseFeeProcess_eq_kernel μ lam hd0 hd1 hT eps hν t
  let g : (ℕ → ℝ) → ℝ := fun x ↦ ∫ b', b' ∂κ (x t)
  have hg_meas : StronglyMeasurable[m] g :=
    (measurable_id.stronglyMeasurable.integral_kernel.measurable.comp
      (comap_measurable (fun x : ℕ → ℝ ↦ x t))).stronglyMeasurable
  have hg_int : Integrable g P := integrable_condExp.congr hce
  have hg_ce : P[g | m] =ᵐ[P] g :=
    (condExp_of_stronglyMeasurable (hm_le.trans hm_top) hg_meas hg_int).eventuallyEq
  have htower : P[P[fun x : ℕ → ℝ ↦ x (t + 1) | Filtration.piLE t] | m] =ᵐ[P]
      P[fun x : ℕ → ℝ ↦ x (t + 1) | m] :=
    condExp_condExp_of_le hm_le hm_top
  exact hce.trans (hg_ce.symm.trans ((condExp_congr_ae hce.symm).trans htower))

/-- General initial-law version of Lemma 3.1 (`theoretical_analysis.tex`, Eq. (5)):
for any integrable, a.e. nonnegative initial probability law `ν`, the
stochastic base-fee process `(b_t)` is a Markov chain, `E[b_{t+1} | ℱ_t] = E[b_{t+1} | b_t]`
a.s., and `E[b_{t+1} | ℱ_t] ≤ nonAtomicMap μ d lam eps (b_t)` almost surely. -/
theorem preliminary_markov_and_condExp_le_of_measure {ν μ : Measure ℝ} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (hμ : Continuous (cdf μ)) {d lam T : ℝ} (hT : 0 < T)
    (hlam : 1 / 2 < lam) (hd0 : 0 < d) (hd1 : d ≤ 1) (eps : ℝ)
    (hν0 : ∀ᵐ x ∂ν, 0 ≤ x) (hνint : Integrable id ν) :
    let P := baseFeeProcessLaw ν μ d lam T eps
    IsMarkovChain Filtration.piLE (fun t (x : ℕ → ℝ) ↦ x t)
      (baseFeeMarkovKernel μ d lam T eps) P ∧
    (∀ t : ℕ,
      P[fun x ↦ x (t + 1) | Filtration.piLE t] =ᵐ[P]
        P[fun x ↦ x (t + 1) | MeasurableSpace.comap (fun x ↦ x t) inferInstance]) ∧
    (∀ t : ℕ,
      P[fun x ↦ x (t + 1) | Filtration.piLE t] ≤ᵐ[P]
        fun x ↦ nonAtomicMap μ d lam eps (x t)) := by
  intro P
  refine ⟨isMarkovChain_baseFeeProcess ν μ d lam T eps,
    fun t ↦ condExp_piLE_eq_condExp_comap μ lam hd0.le hd1 hT eps hνint t, fun t ↦ ?_⟩
  have hce := condExp_baseFeeProcess_eq_kernel μ lam hd0.le hd1 hT eps hνint t
  have hnn := ae_nonneg_baseFeeProcess μ lam hd0.le hd1 hT eps hν0 t
  have hlam0 : 0 ≤ lam := by linarith
  filter_upwards [hce, hnn] with x hcex hnnx
  rw [hcex]
  exact integral_baseFeeMarkovKernel_le hμ hd0.le hlam0 hT hnnx eps

/-- Lemma 3.1 (`theoretical_analysis.tex`, Eq. (5)): started from a
deterministic initial base fee `b₀ ≥ 0`, with `0 < T`, `1 / 2 < lam`, `0 < d ≤ 1`, and
continuous valuation distribution `cdf μ`, the stochastic base-fee process `(b_t)` is a Markov
chain whose conditional expectation satisfies `E[b_{t+1} | ℱ_t] = E[b_{t+1} | b_t]` a.s. and
`E[b_{t+1} | ℱ_t] ≤ b_t + b_t d min(1, 2 λ \overline{F}(b_t + ε) - 1)` a.s. -/
theorem preliminary_markov_and_condExp_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Continuous (cdf μ)) {d lam T : ℝ} (hT : 0 < T) (hlam : 1 / 2 < lam)
    (hd0 : 0 < d) (hd1 : d ≤ 1) {b₀ : ℝ} (hb₀ : 0 ≤ b₀) (eps : ℝ) :
    let P := baseFeeProcessLaw (Measure.dirac b₀) μ d lam T eps
    IsMarkovChain Filtration.piLE (fun t (x : ℕ → ℝ) ↦ x t)
      (baseFeeMarkovKernel μ d lam T eps) P ∧
    (∀ t : ℕ,
      P[fun x ↦ x (t + 1) | Filtration.piLE t] =ᵐ[P]
        P[fun x ↦ x (t + 1) | MeasurableSpace.comap (fun x ↦ x t) inferInstance]) ∧
    (∀ t : ℕ,
      P[fun x ↦ x (t + 1) | Filtration.piLE t] ≤ᵐ[P]
        fun x ↦ nonAtomicMap μ d lam eps (x t)) := by
  have hdirac0 : ∀ᵐ x ∂Measure.dirac b₀, 0 ≤ x :=
    (ae_dirac_iff (measurableSet_le measurable_const measurable_id)).mpr hb₀
  exact preliminary_markov_and_condExp_le_of_measure hμ hT hlam hd0 hd1 eps
    hdirac0 (integrable_dirac (by simp))

/-- Corollary form of Eq. (5) directly conditioned on the current base fee `b_t`. -/
theorem condExp_comap_le_nonAtomicMap {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Continuous (cdf μ)) {d lam T : ℝ} (hT : 0 < T) (hlam : 1 / 2 < lam)
    (hd0 : 0 < d) (hd1 : d ≤ 1) {b₀ : ℝ} (hb₀ : 0 ≤ b₀) (eps : ℝ) (t : ℕ) :
    let P := baseFeeProcessLaw (Measure.dirac b₀) μ d lam T eps
    P[fun x ↦ x (t + 1) | MeasurableSpace.comap (fun x ↦ x t) inferInstance] ≤ᵐ[P]
      fun x ↦ nonAtomicMap μ d lam eps (x t) := by
  obtain ⟨_, hcomap, hle⟩ :=
    preliminary_markov_and_condExp_le hμ hT hlam hd0 hd1 hb₀ eps
  filter_upwards [hcomap t, hle t] with x heq hbound
  exact heq.symm.trans_le hbound

/-- Remark 1 (`model.tex`, Eq. (4)): replacing the random included
transaction count `g_t | b` by the deterministic fluid demand
`min(T, λ T \overline{F}(b + ε))` in `baseFeeStep` recovers `nonAtomicMap` identically. -/
theorem baseFeeStep_fluid_eq_nonAtomicMap {μ : Measure ℝ} {d lam eps T b : ℝ} (hT : 0 < T) :
    baseFeeStep d T (min T (lam * T * survivalFun μ (b + eps))) b =
      nonAtomicMap μ d lam eps b := by
  rw [baseFeeStep_apply, ← fluid_model_eq_nonAtomicMap hT]
  ring

/-- Combined Remark 1 and Lemma 3.1 statement: the conditional expectation
`E[b_{t+1} | b_t]` is bounded above a.s. by the fluid update
`baseFeeStep d T (min T (lam * T * survivalFun μ (b_t + eps))) b_t` (which equals
`nonAtomicMap μ d lam eps b_t`). -/
theorem condExp_le_fluid_approximation {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Continuous (cdf μ)) {d lam T : ℝ} (hT : 0 < T) (hlam : 1 / 2 < lam)
    (hd0 : 0 < d) (hd1 : d ≤ 1) {b₀ : ℝ} (hb₀ : 0 ≤ b₀) (eps : ℝ) (t : ℕ) :
    let P := baseFeeProcessLaw (Measure.dirac b₀) μ d lam T eps
    P[fun x ↦ x (t + 1) | MeasurableSpace.comap (fun x ↦ x t) inferInstance] ≤ᵐ[P]
      fun x ↦ baseFeeStep d T (min T (lam * T * survivalFun μ (x t + eps))) (x t) := by
  filter_upwards [condExp_comap_le_nonAtomicMap hμ hT hlam hd0 hd1 hb₀ eps t] with x hx
  rwa [baseFeeStep_fluid_eq_nonAtomicMap hT]

end ProcessAndTheorem

section WitnessAndErrata

local instance instIsProbabilityMeasureUniformOneTwo :
    IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 1 2) :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (1 : ℝ) < 2)

private theorem uniformMeasure_singleton_eq_zero (a b x : ℝ) :
    TauCeti.Probability.uniformMeasure a b {x} = 0 := by
  rw [TauCeti.Probability.uniformMeasure_apply,
    measure_mono_null Set.inter_subset_left (measure_singleton x), mul_zero]

private theorem continuous_cdf_uniformMeasure {a b : ℝ} (hab : a < b) :
    Continuous (cdf (TauCeti.Probability.uniformMeasure a b)) := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hnull : NullSingletonClass (TauCeti.Probability.uniformMeasure a b) :=
    ⟨fun x ↦ uniformMeasure_singleton_eq_zero a b x⟩
  exact Measure.continuous_cdf_of_noAtoms (TauCeti.Probability.uniformMeasure a b)

/-- Concrete inhabited non-degenerate witness for Lemma 3.1: uniform valuations on
`(1, 2]`, `b₀ = 1`, `d = 1 / 8`, `lam = 1`, `T = 1000`, `eps = 1 / 10`. -/
theorem preliminary_witness_uniform :
    let μ := TauCeti.Probability.uniformMeasure 1 2
    let P := baseFeeProcessLaw (Measure.dirac (1 : ℝ)) μ (1 / 8) 1 1000 (1 / 10)
    IsProbabilityMeasure P ∧
    IsMarkovChain Filtration.piLE (fun t (x : ℕ → ℝ) ↦ x t)
      (baseFeeMarkovKernel μ (1 / 8) 1 1000 (1 / 10)) P ∧
    (∀ t : ℕ,
      P[fun x ↦ x (t + 1) | Filtration.piLE t] ≤ᵐ[P]
        fun x ↦ nonAtomicMap μ (1 / 8) 1 (1 / 10) (x t)) ∧
    nonAtomicMap μ (1 / 8) 1 (1 / 10) 1 = 11 / 10 := by
  have hab : (1 : ℝ) < 2 := by norm_num
  have hcont : Continuous (cdf (TauCeti.Probability.uniformMeasure 1 2)) :=
    continuous_cdf_uniformMeasure hab
  obtain ⟨hmk, _, hle⟩ := preliminary_markov_and_condExp_le hcont
    (by norm_num : (0 : ℝ) < 1000) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 1) (1 / 10)
  refine ⟨inferInstance, hmk, hle, ?_⟩
  rw [nonAtomicMap_apply, survivalFun_apply, TauCeti.Probability.cdf_uniformMeasure hab]
  norm_num

/-- Erratum counterexample (`b₀ = -1 < 0`): when the initial base fee is negative, Jensen's strict
inequality `E[min(2, N)] ≤ 2 - 2 * exp(-2) < 2` reverses upon multiplication by `b₀ = -1`, so
the one-step conditional expectation is strictly greater than `nonAtomicMap`. -/
theorem integral_baseFeeMarkovKernel_neg_gt_nonAtomicMap :
    let μ := TauCeti.Probability.uniformMeasure 1 2
    nonAtomicMap μ (1 / 2) 1 0 (-1) <
      ∫ b', b' ∂baseFeeMarkovKernel μ (1 / 2) 1 2 0 (-1) := by
  intro μ
  have hab : (1 : ℝ) < 2 := by norm_num
  have hna : nonAtomicMap μ (1 / 2) 1 0 (-1) = -3 / 2 := by
    rw [nonAtomicMap_apply, survivalFun_apply, TauCeti.Probability.cdf_uniformMeasure hab]
    norm_num
  have hint_count := integrable_includedTxCount_arrivalValuationLaw μ 1 2 (-1) 0
  let g0 : ℕ → ℝ := ({0} : Set ℕ).indicator (1 : ℕ → ℝ)
  have hg0_meas : Measurable g0 := measurable_const.indicator (measurableSet_singleton 0)
  have hg0_int : Integrable (fun q : ℕ × (ℕ → ℝ) ↦ g0 q.1) (arrivalValuationLaw μ 1 2) := by
    refine Integrable.of_bound (hg0_meas.comp measurable_fst).aestronglyMeasurable 1
      (Eventually.of_forall fun q ↦ ?_)
    by_cases hq : q.1 = 0 <;> simp [g0, hq]
  let ind0 : ℕ × (ℕ → ℝ) → ℝ := fun q ↦ 2 - 2 * g0 q.1
  have hind0_int : Integrable ind0 (arrivalValuationLaw μ 1 2) :=
    (integrable_const (2 : ℝ)).sub (hg0_int.const_mul 2)
  have hle_pt : ∀ q : ℕ × (ℕ → ℝ),
      includedTxCount 2 0 (-1) q.1 q.2 ≤ ind0 q := by
    intro q
    by_cases hq : q.1 = 0
    · simp [ind0, g0, hq, includedTxCount_apply]
    · have hnot : q.1 ∉ ({0} : Set ℕ) := by simpa using hq
      have hcap := includedTxCount_le_cap 2 0 (-1) q.1 q.2
      simpa only [ind0, g0, Set.indicator_of_notMem hnot, mul_zero, sub_zero] using hcap
  have hmono : ∫ q : ℕ × (ℕ → ℝ), includedTxCount 2 0 (-1) q.1 q.2
      ∂arrivalValuationLaw μ 1 2 ≤ 2 - 2 * Real.exp (-2) := by
    calc
      ∫ q : ℕ × (ℕ → ℝ), includedTxCount 2 0 (-1) q.1 q.2 ∂arrivalValuationLaw μ 1 2
        ≤ ∫ q : ℕ × (ℕ → ℝ), ind0 q ∂arrivalValuationLaw μ 1 2 :=
          integral_mono hint_count hind0_int hle_pt
      _ = 2 - 2 * Real.exp (-2) := by
          dsimp only [ind0]
          rw [integral_sub (integrable_const (2 : ℝ)) (hg0_int.const_mul 2),
            integral_const, smul_eq_mul, probReal_univ, one_mul,
            integral_const_mul]
          have hfst : ∫ q : ℕ × (ℕ → ℝ), g0 q.1 ∂arrivalValuationLaw μ 1 2 =
              Real.exp (-2) := by
            rw [← integral_map measurable_fst.aemeasurable hg0_meas.aestronglyMeasurable]
            have hmap : (arrivalValuationLaw μ 1 2).map Prod.fst =
                poissonMeasure (Real.toNNReal (1 * 2)) := by
              rw [arrivalValuationLaw_def]
              exact Measure.fst_prod
            dsimp only [g0]
            rw [hmap, integral_indicator_one (measurableSet_singleton 0)]
            have hr : Real.toNNReal (1 * 2 : ℝ) = 2 := by norm_num
            rw [hr, TauCeti.Probability.poissonMeasure_real_singleton_zero]
            norm_num
          rw [hfst]
  have hlt_count : ∫ q : ℕ × (ℕ → ℝ), includedTxCount 2 0 (-1) q.1 q.2
      ∂arrivalValuationLaw μ 1 2 < 2 :=
    lt_of_le_of_lt hmono (by linarith [Real.exp_pos (-2)])
  rw [hna, integral_baseFeeMarkovKernel_eq, baseFeeStep_apply]
  linarith

/-- Full-process negation of Eq. (5) at `t = 0` when `b₀ = -1 < 0`: the filtration
conditional expectation bound `≤ᵐ[P]` fails strictly. -/
theorem not_condExp_le_nonAtomicMap_of_neg :
    let μ := TauCeti.Probability.uniformMeasure 1 2
    let P := baseFeeProcessLaw (Measure.dirac (-1 : ℝ)) μ (1 / 2) 1 2 0
    ¬ (P[fun x ↦ x 1 | Filtration.piLE 0] ≤ᵐ[P]
        fun x ↦ nonAtomicMap μ (1 / 2) 1 0 (x 0)) := by
  intro μ P
  have hce := condExp_baseFeeProcess_eq_kernel (ν := Measure.dirac (-1 : ℝ)) μ 1
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 2) 0 (integrable_dirac (by simp)) 0
  have h0 : ∀ᵐ x ∂P, x 0 = (-1 : ℝ) := by
    rw [show P = markovChainLaw (Measure.dirac (-1 : ℝ))
      (baseFeeMarkovKernel μ (1 / 2) 1 2 0) from baseFeeProcessLaw_def _ _ _ _ _ _]
    exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
      (baseFeeMarkovKernel μ (1 / 2) 1 2 0) (-1)
  have hgt := integral_baseFeeMarkovKernel_neg_gt_nonAtomicMap
  intro hle
  have hfalse : ∀ᵐ x ∂P, False := by
    filter_upwards [hce, h0, hle] with x hcex hx0 hlex
    have h1 : (P[fun x ↦ x 1 | Filtration.piLE 0]) x =
        ∫ b', b' ∂baseFeeMarkovKernel μ (1 / 2) 1 2 0 (-1) := by
      simpa only [hx0] using hcex
    have h2 : (P[fun x ↦ x 1 | Filtration.piLE 0]) x ≤
        nonAtomicMap μ (1 / 2) 1 0 (-1) := by
      simpa only [hx0] using hlex
    linarith
  exact absurd (ae_iff.mp hfalse) (by simp)

end WitnessAndErrata

end Papers.arxiv_2102_10567

