module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Manzo, Matteo Quattropani,
   Elisabetta Scoppola, "A probabilistic proof of Cooper and Frieze's "First Visit Time Lemma"",
   arXiv:2101.10748v1, https://arxiv.org/abs/2101.10748. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10748.SubMarkovPerron
public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import PaperLib.Probability.MarkovChain.FundamentalMatrix
public import PaperLib.Probability.MarkovProcess.StrongStationaryTime

import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.Visits

/-!
# Markov Chain Path-Law Bridge, Hitting Times, Local Times, and Minimal Strong Stationary Times

This module connects the finite-state matrix survival and Doob quantities of
`Papers.«arxiv-2101.10748».SubMarkovPerron` to canonical path-space probability measures in
`TauCeti.Probability.MarkovChain` and `PaperLib.Probability`:

1. **Canonical Markov chain & hitting-time bridge**: associates to any row-stochastic matrix
   `P : Matrix X X ℝ` and initial probability distribution `α : X → ℝ`
   (`ProbabilityTheory.IsProbDist`) the canonical transition kernel `mcKernel hP` and path law
   `mcLaw hP hα : Measure (ℕ → X)`, proves that the survival probability
   `(mcLaw hP hα).real {ω | (t : WithTop ℕ) < hittingTime x ω}` equals `survivalProb P x α t`,
   equates the tail series `∑' t : ℕ, survivalProb P x α t` to the expected hitting time via
   `Kernel.meanHittingTime` and `Matrix.IsUnichain.deviationMatrix`, and identifies the expected
   local time `∫ ω, (localTime x t ω : ℝ) ∂(mcLaw hP hα)` with `∑ s < t, (α ᵥ* P ^ s) x`.
2. **Strong Stationary Times & Levin–Peres Prop. 6.14 minimal SST (Eqs. (3.19)–(3.20))**: defines
   the discrete vector separation distance `vecSepDist α P π t = max_y (1 - μ_t^α(y) / π(y))`,
   bridges it to `ProbabilityTheory.separationDiscrepancy`, derives the Diaconis–Fill lower bound
   `vecSepDist α P π t ≤ μ.real {ω | (t : WithTop ℕ) < τ ω}` for any
   `ProbabilityTheory.IsStrongStationaryTime`, and constructs an explicit minimal strong
   stationary time (`ProbabilityTheory.IsSharpStrongStationaryTime`) on `(ℕ → X) × (ℕ → ℝ)`
   achieving equality `P_Ω.real {p | (t : WithTop ℕ) < τ p} = vecSepDist α P π t` for all `t : ℕ`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2101_10748

section PathLawBridge

variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Canonical Markov kernel induced by a row-stochastic matrix `P`. -/
@[expose] noncomputable def mcKernel {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X) :
    ProbabilityTheory.Kernel X X :=
  Matrix.rowStochastic.toKernel
    ((ProbabilityTheory.isStochasticMatrix_iff_mem_rowStochastic (M := P)).mpr hP).toRowStochastic

theorem mcKernel_def {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X) :
    mcKernel hP =
      Matrix.rowStochastic.toKernel
        ((ProbabilityTheory.isStochasticMatrix_iff_mem_rowStochastic (M := P)).mpr
          hP).toRowStochastic :=
  rfl

instance instIsMarkovKernel_mcKernel {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X) :
    IsMarkovKernel (mcKernel hP) := by
  dsimp [mcKernel]; infer_instance

/-- Canonical discrete-time path law on `ℕ → X` with transition matrix `P` and initial distribution
`α`. -/
@[expose] noncomputable def mcLaw {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    {α : X → ℝ} (hα : IsProbDist α) : Measure (ℕ → X) :=
  TauCeti.Probability.markovChainLaw hα.toPMF.toMeasure (mcKernel hP)

theorem mcLaw_def {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    {α : X → ℝ} (hα : IsProbDist α) :
    mcLaw hP hα = TauCeti.Probability.markovChainLaw hα.toPMF.toMeasure (mcKernel hP) :=
  rfl

instance instIsProbabilityMeasure_mcLaw {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    {α : X → ℝ} (hα : IsProbDist α) : IsProbabilityMeasure (mcLaw hP hα) := by
  dsimp [mcLaw]; infer_instance

/-- First hitting time $\tau_x = \inf \{t \ge 0 \mid X_t = x\}$ (Eq. (1.4)). -/
@[expose] noncomputable def hittingTime (x : X) (ω : ℕ → X) : WithTop ℕ :=
  hittingAfter (fun k (ω : ℕ → X) ↦ ω k) {x} 0 ω

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem hittingTime_def (x : X) (ω : ℕ → X) :
    hittingTime x ω = hittingAfter (fun k (ω : ℕ → X) ↦ ω k) {x} 0 ω := rfl

/-- Local occupation time $\zeta_t(x) := \sum_{s=0}^{t-1} \mathbf{1}_{X_s = x}$ (Eq. (2.1)). -/
@[expose] def localTime (x : X) (t : ℕ) (ω : ℕ → X) : ℕ :=
  ∑ s ∈ Finset.range t, if ω s = x then 1 else 0

/-- Expected local occupation time $\mathbb{E}_\alpha[\zeta_t(x)] =
\sum_{s=0}^{t-1} \mu_s^\alpha(x)$. -/
@[expose] noncomputable def expectedLocalTime (P : Matrix X X ℝ) (α : X → ℝ) (t : ℕ) (x : X) :
    ℝ :=
  ∑ s ∈ Finset.range t, (α ᵥ* P ^ s) x

omit [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem localTime_def (x : X) (t : ℕ) (ω : ℕ → X) :
    localTime x t ω = ∑ s ∈ Finset.range t, if ω s = x then 1 else 0 := rfl

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem expectedLocalTime_def (P : Matrix X X ℝ) (α : X → ℝ) (t : ℕ) (x : X) :
    expectedLocalTime P α t x = ∑ s ∈ Finset.range t, (α ᵥ* P ^ s) x := rfl

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private lemma sum_subtype_ne_eq (x : X) (f : X → ℝ) (hx : f x = 0) :
    ∑ w : {u : X // u ≠ x}, f w.1 = ∑ w : X, f w := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun w : X ↦ w ≠ x))
    (fun w ↦ by simp) f, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : w = x <;> simp [hw, hx]

omit [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] in
lemma hittingTime_gt_iff_forall_le (x : X) (ω : ℕ → X) (t : ℕ) :
    (t : WithTop ℕ) < hittingTime x ω ↔ ∀ s ≤ t, ω s ≠ x := by
  refine ⟨fun h s hs ↦ notMem_of_lt_hittingAfter
    (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs) h) (Nat.zero_le s), fun h ↦ ?_⟩
  classical
  rw [hittingTime, hittingAfter_def]
  dsimp only
  split_ifs with hex
  · change WithTop.some t < WithTop.some (sInf {j | 0 ≤ j ∧ ω j ∈ ({x} : Set X)})
    exact WithTop.coe_lt_coe.mpr
      (lt_of_not_ge fun hle ↦
        h _ hle (Nat.sInf_mem (s := {j | 0 ≤ j ∧ ω j ∈ ({x} : Set X)}) hex).2)
  · exact WithTop.coe_lt_top t

private lemma measurableSet_piLE_eval_preimage {α : Type*} [MeasurableSpace α]
    {s t : ℕ} (hst : s ≤ t) {A : Set α} (hA : MeasurableSet A) :
    MeasurableSet[Filtration.piLE t] ((fun ω : ℕ → α ↦ ω s) ⁻¹' A) :=
  (Filtration.piLE (X := fun _ : ℕ ↦ α)).mono hst _ (hA.preimage (Filtration.adapted_piLE s))

omit [Fintype X] [DecidableEq X] in
lemma measurableSet_hittingTime_gt (x : X) (t : ℕ) :
    MeasurableSet {ω : ℕ → X | (t : WithTop ℕ) < hittingTime x ω} := by
  have heq : {ω : ℕ → X | (t : WithTop ℕ) < hittingTime x ω} =
      ⋂ s ∈ Finset.Iic t, (fun ω : ℕ → X ↦ ω s) ⁻¹' ({x}ᶜ) := by
    ext ω
    simp [hittingTime_gt_iff_forall_le]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun s _ ↦
    (measurableSet_singleton x).compl.preimage (measurable_pi_apply s)

omit [Fintype X] [DecidableEq X] in
lemma measurableSet_hittingTime_gt_piLE (x : X) (t : ℕ) :
    MeasurableSet[Filtration.piLE t] {ω : ℕ → X | (t : WithTop ℕ) < hittingTime x ω} := by
  have heq : {ω : ℕ → X | (t : WithTop ℕ) < hittingTime x ω} =
      ⋂ s ∈ Finset.Iic t, (fun ω : ℕ → X ↦ ω s) ⁻¹' ({x}ᶜ) := by
    ext ω
    simp [hittingTime_gt_iff_forall_le]
  rw [heq]
  refine Finset.measurableSet_biInter _ fun s hs ↦ ?_
  exact measurableSet_piLE_eval_preimage (Finset.mem_Iic.mp hs) (measurableSet_singleton x).compl

lemma mcKernel_apply_singleton {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X) (z y : X) :
    mcKernel hP z {y} = ENNReal.ofReal (P z y) := by
  dsimp [mcKernel]
  rw [Matrix.rowStochastic.toKernel_apply_singleton, ← ENNReal.ofReal_coe_nnreal]
  congr 1
  exact Real.coe_toNNReal (P z y) (hP.1 z y)

lemma mcLaw_apply_eval_zero_singleton {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    {α : X → ℝ} (hα : IsProbDist α) (y : X) :
    mcLaw hP hα {ω | ω 0 = y} = ENNReal.ofReal (α y) := by
  have hmap : mcLaw hP hα {ω | ω 0 = y} = (mcLaw hP hα).map (fun ω ↦ ω 0) {y} := by
    rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton y)]
    rfl
  rw [hmap, mcLaw, TauCeti.Probability.markovChainLaw_map_eval_zero,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), IsProbDist.toPMF_apply]

/-- Single-time marginal probability $\mathbb{P}_\alpha(X_t = y) = (\alpha P^t)(y)$. -/
theorem mcLaw_real_eval_eq {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    {α : X → ℝ} (hα : IsProbDist α) (t : ℕ) (y : X) :
    (mcLaw hP hα).real {ω | ω t = y} = (α ᵥ* P ^ t) y := by
  let hSto := (ProbabilityTheory.isStochasticMatrix_iff_mem_rowStochastic (M := P)).mpr hP
  have hmap : (mcLaw hP hα).map (fun ω ↦ ω t) =
      ((mcKernel hP ^ t : ProbabilityTheory.Kernel X X) ∘ₘ hα.toPMF.toMeasure) := by
    dsimp [mcLaw]
    exact Measure.markovChainLaw_map_eval hα.toPMF.toMeasure (mcKernel hP) t
  have h1 : mcLaw hP hα {ω | ω t = y} = ((mcLaw hP hα).map (fun ω ↦ ω t)) {y} := by
    rw [Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton y)]
    rfl
  rw [measureReal_def, h1, hmap, Measure.bind_apply (measurableSet_singleton y)
    (ProbabilityTheory.Kernel.aemeasurable _), lintegral_fintype]
  have hterm (z : X) :
      hα.toPMF.toMeasure {z} * (mcKernel hP ^ t) z {y} = ENNReal.ofReal (α z * (P ^ t) z y) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z), IsProbDist.toPMF_apply]
    have hpow : (mcKernel hP ^ t) z {y} = ENNReal.ofReal ((P ^ t) z y) := by
      have hk : Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hSto ^ t) =
          (mcKernel hP) ^ t :=
        Matrix.rowStochastic.toKernel_pow (IsStochasticMatrix.toRowStochastic hSto) t
      rw [← hk, Matrix.rowStochastic.toKernel_apply_singleton, ← ENNReal.ofReal_coe_nnreal]
      congr 1
      have hpow_coe : ∀ (k : ℕ) (a b : X),
          (((IsStochasticMatrix.toRowStochastic hSto ^ k : Matrix.rowStochastic ℝ≥0 X) :
            Matrix X X ℝ≥0) a b : ℝ) = (P ^ k) a b := by
        intro k
        induction k with
        | zero =>
          intro a b
          simp only [pow_zero, OneMemClass.coe_one, Matrix.one_apply]
          split_ifs <;> simp
        | succ k ihk =>
          intro a b
          rw [pow_succ, Submonoid.coe_mul, Matrix.mul_apply, NNReal.coe_sum]
          simp_rw [NNReal.coe_mul, ihk]
          have h1 : ∀ c : X, ((IsStochasticMatrix.toRowStochastic hSto : Matrix X X ℝ≥0) c b : ℝ) =
              P c b := fun c ↦ Real.coe_toNNReal (P c b) (hP.1 c b)
          simp_rw [h1]
          simp [pow_succ, Matrix.mul_apply]
      exact hpow_coe t z y
    rw [hpow, ENNReal.ofReal_mul (hα.nonneg z)]
  rw [Finset.sum_congr rfl fun z _ ↦ (mul_comm _ _).trans (hterm z)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦
    mul_nonneg (hα.nonneg z) (Matrix.nonneg_of_mem_rowStochastic (pow_mem hP t)))]
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun z _ ↦
    mul_nonneg (hα.nonneg z) (Matrix.nonneg_of_mem_rowStochastic (pow_mem hP t)))]
  simp [Matrix.vecMul, dotProduct]

/-- Exact probability of avoiding $x$ up to time $t$ and landing at $y$ at time $t$:
$\mathbb{P}_\alpha(\tau_x > t, X_t = y) = \sum_{z \ne x} \alpha(z) ([P]_x)^t(z, y)$ for $y \ne x$,
and $0$ for $y = x$. -/
theorem mcLaw_real_hittingTime_gt_and_eq {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    {α : X → ℝ} (hα : IsProbDist α) (x : X) (t : ℕ) (y : X) :
    (mcLaw hP hα).real {ω | (t : WithTop ℕ) < hittingTime x ω ∧ ω t = y} =
      if hy : y = x then 0
      else ∑ z : {w : X // w ≠ x}, α z.1 * ((submatrixCompl P x) ^ t) z ⟨y, hy⟩ := by
  have hSub := isRowSubstochastic_submatrixCompl hP x
  have hmeas (s : ℕ) (u : X) :
      MeasurableSet[Filtration.piLE s]
        {ω : ℕ → X | (s : WithTop ℕ) < hittingTime x ω ∧ ω s = u} := by
    have heq : {ω : ℕ → X | (s : WithTop ℕ) < hittingTime x ω ∧ ω s = u} =
        {ω : ℕ → X | (s : WithTop ℕ) < hittingTime x ω} ∩
          (fun ω : ℕ → X ↦ ω s) ⁻¹' {u} := rfl
    rw [heq]
    exact (measurableSet_hittingTime_gt_piLE x s).inter
      (measurableSet_piLE_eval_preimage le_rfl (measurableSet_singleton u))
  have henn : ∀ (s : ℕ) (u : X),
      mcLaw hP hα {ω | (s : WithTop ℕ) < hittingTime x ω ∧ ω s = u} =
        ENNReal.ofReal (if hu : u = x then 0
          else ∑ z : {w : X // w ≠ x}, α z.1 * ((submatrixCompl P x) ^ s) z ⟨u, hu⟩) := by
    intro s
    induction s with
    | zero =>
      intro u
      by_cases hu : u = x
      · subst hu
        have hemp : {ω : ℕ → X | ((0 : ℕ) : WithTop ℕ) < hittingTime u ω ∧ ω 0 = u} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro h1 h2
          exact ((hittingTime_gt_iff_forall_le u ω 0).mp h1 0 le_rfl) h2
        rw [hemp, measure_empty]
        simp only [↓reduceDIte, ENNReal.ofReal_zero]
      · have heq : {ω : ℕ → X | ((0 : ℕ) : WithTop ℕ) < hittingTime x ω ∧ ω 0 = u} =
            {ω | ω 0 = u} := by
          ext ω
          simp only [Set.mem_ofPred_eq, hittingTime_gt_iff_forall_le, nonpos_iff_eq_zero, forall_eq]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hu, h⟩⟩
        rw [heq, mcLaw_apply_eval_zero_singleton hP hα u]
        simp only [hu, ↓reduceDIte]
        congr 1
        simp only [pow_zero, Matrix.one_apply, Subtype.ext_iff]
        symm
        exact (sum_subtype_ne_eq x (fun z : X ↦ α z * if z = u then 1 else 0)
          (by simp [Ne.symm hu])).trans (by simp)
    | succ s ih =>
      intro u
      by_cases hu : u = x
      · subst hu
        have hemp :
            {ω : ℕ → X | ((s + 1 : ℕ) : WithTop ℕ) < hittingTime u ω ∧ ω (s + 1) = u} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro h1 h2
          exact ((hittingTime_gt_iff_forall_le u ω (s + 1)).mp h1 (s + 1) le_rfl) h2
        rw [hemp, measure_empty]
        simp only [↓reduceDIte, ENNReal.ofReal_zero]
      · have hdecomp :
            {ω : ℕ → X | ((s + 1 : ℕ) : WithTop ℕ) < hittingTime x ω ∧ ω (s + 1) = u} =
            ⋃ z : X, (({ω : ℕ → X | (s : WithTop ℕ) < hittingTime x ω ∧ ω s = z} : Set (ℕ → X)) ∩
              ((fun ω : ℕ → X ↦ ω (s + 1)) ⁻¹' {u} : Set (ℕ → X))) := by
          ext ω
          simp only [Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff,
            hittingTime_gt_iff_forall_le]
          constructor
          · rintro ⟨hall, hu_eq⟩
            exact ⟨ω s, ⟨fun k hk ↦ hall k (Nat.le_succ_of_le hk), rfl⟩, hu_eq⟩
          · rintro ⟨z, ⟨hall, hz⟩, hu_eq⟩
            refine ⟨fun k hk ↦ ?_, hu_eq⟩
            rcases Nat.of_le_succ hk with hk' | rfl
            · exact hall k hk'
            · rw [hu_eq]; exact hu
        rw [hdecomp, measure_iUnion
            (f := fun z : X ↦
              ({ω : ℕ → X | (s : WithTop ℕ) < hittingTime x ω ∧ ω s = z} : Set (ℕ → X)) ∩
              ((fun ω : ℕ → X ↦ ω (s + 1)) ⁻¹' {u} : Set (ℕ → X)))
            (fun i j hij ↦ Set.disjoint_left.mpr fun ω hωi hωj ↦ hij (hωi.1.2.symm.trans hωj.1.2))
            (fun z ↦ (Filtration.le (Filtration.piLE (X := fun _ : ℕ ↦ X)) s _ (hmeas s z)).inter
              ((measurableSet_singleton u).preimage (measurable_pi_apply (s + 1))))]
        rw [tsum_fintype]
        have hstep (z : X) :
            mcLaw hP hα ({ω : ℕ → X | (s : WithTop ℕ) < hittingTime x ω ∧ ω s = z} ∩
              (fun ω : ℕ → X ↦ ω (s + 1)) ⁻¹' {u}) =
            ENNReal.ofReal (if hz : z = x then 0
              else (∑ w : {v : X // v ≠ x}, α w.1 * ((submatrixCompl P x) ^ s) w ⟨z, hz⟩) *
                P z u) := by
          have hmarkov : mcLaw hP hα ({ω : ℕ → X | (s : WithTop ℕ) < hittingTime x ω ∧ ω s = z} ∩
              (fun ω : ℕ → X ↦ ω (s + 1)) ⁻¹' {u}) =
              ∫⁻ ω in {ω : ℕ → X | (s : WithTop ℕ) < hittingTime x ω ∧ ω s = z},
                mcKernel hP (ω s) {u} ∂(mcLaw hP hα) := by
            dsimp [mcLaw]
            exact Measure.markovChainLaw_inter_preimage_eval_succ _ _ s (hmeas s z)
              (measurableSet_singleton u)
          have hcongr : ∫⁻ ω in {ω : ℕ → X | (s : WithTop ℕ) < hittingTime x ω ∧ ω s = z},
              mcKernel hP (ω s) {u} ∂(mcLaw hP hα) =
              ∫⁻ _ in {ω : ℕ → X | (s : WithTop ℕ) < hittingTime x ω ∧ ω s = z},
                mcKernel hP z {u} ∂(mcLaw hP hα) :=
            setLIntegral_congr_fun
              (Filtration.le (Filtration.piLE (X := fun _ : ℕ ↦ X)) s _ (hmeas s z))
              fun ω hω ↦ by rw [hω.2]
          rw [hmarkov, hcongr, setLIntegral_const, mcKernel_apply_singleton hP z u]
          by_cases hz : z = x
          · have hzero := ih z
            simp only [hz, dite_true, ENNReal.ofReal_zero] at hzero
            simp [hz, hzero]
          · rw [ih z]
            simp only [hz, dite_false]
            have hsum_nn : 0 ≤ ∑ w : {v : X // v ≠ x},
                α w.1 * ((submatrixCompl P x) ^ s) w ⟨z, hz⟩ :=
              Finset.sum_nonneg fun w _ ↦ mul_nonneg (hα.nonneg w.1) ((hSub.pow s).nonneg _ _)
            rw [mul_comm, ← ENNReal.ofReal_mul hsum_nn]
        simp_rw [hstep]
        simp only [hu, ↓reduceDIte]
        have hterm_nn (z : X) : 0 ≤ if hz : z = x then 0
            else (∑ w : {v : X // v ≠ x}, α w.1 * ((submatrixCompl P x) ^ s) w ⟨z, hz⟩) *
              P z u := by
          by_cases hz : z = x
          · simp [hz]
          · simp only [hz, dite_false]
            exact mul_nonneg (Finset.sum_nonneg fun w _ ↦
              mul_nonneg (hα.nonneg w.1) ((hSub.pow s).nonneg _ _))
              (Matrix.nonneg_of_mem_rowStochastic hP)
        rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hterm_nn z)]
        congr 1
        rw [← sum_subtype_ne_eq x (fun z : X ↦ if hz : z = x then 0
          else (∑ w : {v : X // v ≠ x}, α w.1 * ((submatrixCompl P x) ^ s) w ⟨z, hz⟩) * P z u)
          (by simp)]
        simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        simp only [z.2, dite_false, Finset.sum_mul, submatrixCompl_apply]
        refine Finset.sum_congr rfl fun w _ ↦ by ring
  rw [measureReal_def, henn t y]
  by_cases hy : y = x
  · simp [hy]
  · simp only [hy, dite_false]
    exact ENNReal.toReal_ofReal (Finset.sum_nonneg fun z _ ↦
      mul_nonneg (hα.nonneg z.1) ((hSub.pow t).nonneg _ _))

/-- Exact identity $\mathbb{P}_\alpha(\tau_x > t) = \sum_{z \ne x} \alpha(z) \sum_{y \ne x}
([P]_x)^t(z, y) = \mathrm{survivalProb}\,P\,x\,\alpha\,t$. -/
theorem mcLaw_real_hittingTime_gt_eq_survivalProb {P : Matrix X X ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ X) {α : X → ℝ} (hα : IsProbDist α) (x : X) (t : ℕ) :
    (mcLaw hP hα).real {ω | (t : WithTop ℕ) < hittingTime x ω} = survivalProb P x α t := by
  have hpart : {ω : ℕ → X | (t : WithTop ℕ) < hittingTime x ω} =
      ⋃ y : X, {ω : ℕ → X | (t : WithTop ℕ) < hittingTime x ω ∧ ω t = y} := by
    ext ω; simp
  rw [hpart, measureReal_iUnion_fintype
    (f := fun y : X ↦ {ω : ℕ → X | (t : WithTop ℕ) < hittingTime x ω ∧ ω t = y})
    (fun i j hij ↦ Set.disjoint_left.mpr fun ω hωi hωj ↦ hij (hωi.2.symm.trans hωj.2))
    (fun y ↦ (measurableSet_hittingTime_gt x t).inter
      ((measurableSet_singleton y).preimage (measurable_pi_apply t)))]
  simp_rw [mcLaw_real_hittingTime_gt_and_eq hP hα x t]
  rw [← sum_subtype_ne_eq x _ (by simp), survivalProb_def]
  rw [← sum_subtype_ne_eq x (fun z : X ↦ α z * survivalProbVec P x t z) (by simp)]
  have hlhs : ∀ y : {u : X // u ≠ x},
      (if hy : y.1 = x then 0
        else ∑ z : {w : X // w ≠ x}, α z.1 * ((submatrixCompl P x) ^ t) z ⟨y.1, hy⟩) =
      ∑ z : {w : X // w ≠ x}, α z.1 * ((submatrixCompl P x) ^ t) z y := by
    intro y
    simp only [y.2, ↓reduceDIte]
  have hrhs : ∀ z : {u : X // u ≠ x},
      α z.1 * survivalProbVec P x t z.1 =
      ∑ y : {w : X // w ≠ x}, α z.1 * ((submatrixCompl P x) ^ t) z y := by
    intro z
    rw [survivalProbVec_of_ne P z.2, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun y _ ↦ hlhs y, Finset.sum_congr rfl fun z _ ↦ hrhs z]
  exact Finset.sum_comm

private lemma integrable_finset_sum_of_mem {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero Ω ℝ μ
  | @insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_of_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_of_mem μ s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Expected local occupation time identity $\mathbb{E}_\alpha[\zeta_t(x)] =
\sum_{s=0}^{t-1} \mu_s^\alpha(x)$. -/
theorem expectedLocalTime_eq_integral {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    {α : X → ℝ} (hα : IsProbDist α) (t : ℕ) (x : X) :
    ∫ ω, (localTime x t ω : ℝ) ∂(mcLaw hP hα) = expectedLocalTime P α t x := by
  have hcast : (fun ω : ℕ → X ↦ (localTime x t ω : ℝ)) =
      fun ω ↦ ∑ s ∈ Finset.range t, ({ω : ℕ → X | ω s = x}).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    simp [localTime, Set.indicator_apply]
  rw [hcast, integral_finset_sum_of_integrable]
  · simp only [expectedLocalTime]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hmeas : MeasurableSet {ω : ℕ → X | ω s = x} :=
      (measurableSet_singleton x).preimage (measurable_pi_apply s)
    rw [integral_indicator_const 1 hmeas, smul_eq_mul, mul_one, mcLaw_real_eval_eq hP hα s x]
  · intro s _
    exact Integrable.indicator (integrable_const 1)
      ((measurableSet_singleton x).preimage (measurable_pi_apply s))

/-- Tail-sum expectation formula $\sum_{t=0}^\infty \mathbb{P}_\alpha(\tau_x > t) =
\sum_{y \in \mathcal{X}} \alpha(y) \, \mathbb{E}_y[\tau_x]$ for irreducible finite Markov chains. -/
theorem tsum_survivalProb_eq_sum_meanHittingTime [Nonempty X] {P : Matrix X X ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ X) (hIrr : P.IsIrreducible)
    {α : X → ℝ} (hα : IsProbDist α) (x : X) :
    ∑' t : ℕ, survivalProb P x α t =
      ∑ y : X, α y * ((mcKernel hP).meanHittingTime y x).toReal := by
  have hUni : P.IsUnichain :=
    hIrr.isUnichain ((ProbabilityTheory.isStochasticMatrix_iff_mem_rowStochastic (M := P)).mpr hP)
  have hterm (t : ℕ) : ENNReal.ofReal (survivalProb P x α t) =
      mcLaw hP hα {ω | (t : WithTop ℕ) < hittingTime x ω} := by
    rw [← mcLaw_real_hittingTime_gt_eq_survivalProb hP hα x t, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have htsum_enn : ∑' t : ℕ, ENNReal.ofReal (survivalProb P x α t) =
      ∫⁻ ω, ENat.toENNReal (hittingTime x ω) ∂(mcLaw hP hα) := by
    simp_rw [hterm]
    exact (lintegral_toENNReal_eq_tsum_measure_gt (mcLaw hP hα)
      (by
        have h1 : Measurable (hittingAfter (fun k (ω : ℕ → X) ↦ ω k) {x} 0) :=
          (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
            (measurableSet_singleton x)).measurable'
        exact h1)).symm
  have hdisint : ∫⁻ ω, ENat.toENNReal (hittingTime x ω) ∂(mcLaw hP hα) =
      ∑ y : X, ENNReal.ofReal (α y) * (mcKernel hP).meanHittingTime y x := by
    have h1 := Kernel.lintegral_hittingAfter_markovChainLaw_eq (mcKernel hP) hα.toPMF.toMeasure
      (measurableSet_singleton x)
    have h2 : ∫⁻ ω, ENat.toENNReal (hittingTime x ω) ∂(mcLaw hP hα) =
        ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n (ω : ℕ → X) ↦ ω n) {x} 0 ω)
          ∂TauCeti.Probability.markovChainLaw hα.toPMF.toMeasure (mcKernel hP) := rfl
    rw [h2, h1, lintegral_fintype]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), IsProbDist.toPMF_apply,
      Kernel.meanHittingTime_def, mul_comm]
  have hfin (y : X) : (mcKernel hP).meanHittingTime y x ≠ ⊤ := by
    have huniv : hUni.uniqueClosedClass = Set.univ := hIrr.uniqueClosedClass_eq_univ hUni
    have hx : x ∈ hUni.uniqueClosedClass := huniv ▸ Set.mem_univ x
    have h0 := (hUni.toReal_meanHittingTime_eq_fundamentalMatrix y hx).1
    dsimp [mcKernel]
    exact h0
  have hsum_ne_top : ∑' t : ℕ, ENNReal.ofReal (survivalProb P x α t) ≠ ⊤ := by
    rw [htsum_enn, hdisint]
    refine ENNReal.sum_ne_top.mpr fun y _ ↦ ?_
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin y)
  have hnn (t : ℕ) : 0 ≤ survivalProb P x α t := by
    rw [← mcLaw_real_hittingTime_gt_eq_survivalProb hP hα x t]
    exact measureReal_nonneg
  have hsumm : Summable (survivalProb P x α) := by
    have hs1 := ENNReal.summable_toReal hsum_ne_top
    refine hs1.congr fun t ↦ ENNReal.toReal_ofReal (hnn t)
  rw [← ENNReal.toReal_ofReal (tsum_nonneg hnn),
    ENNReal.ofReal_tsum_of_nonneg hnn hsumm, htsum_enn, hdisint, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hα.nonneg y)]
  · intro y _
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin y)

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
/-- Aldous–Fill expected hitting time identity at stationarity (Eqs. (3.1)–(3.3)):
$\mathbb{E}_\pi[\tau_x] = \sum_{t=0}^\infty \mathbb{P}_\pi(\tau_x > t) = \frac{D(x, x)}{\pi(x)}$,
where $D = Z - \Pi$ is the deviation matrix $D(x, x) = \sum_{t=0}^\infty (P^t(x, x) - \pi(x))$. -/
theorem tsum_survivalProb_stationary_eq_deviationMatrix_div [Nonempty X] {P : Matrix X X ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ X) (hIrr : P.IsIrreducible) (x : X) :
    let hUni := hIrr.isUnichain
      ((ProbabilityTheory.isStochasticMatrix_iff_mem_rowStochastic (M := P)).mpr hP)
    ∑' t : ℕ, survivalProb P x hUni.stationary t =
      hUni.deviationMatrix x x / hUni.stationary x := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  dsimp only
  let hUni := hIrr.isUnichain
    ((ProbabilityTheory.isStochasticMatrix_iff_mem_rowStochastic (M := P)).mpr hP)
  have huniv : hUni.uniqueClosedClass = Set.univ := hIrr.uniqueClosedClass_eq_univ hUni
  have hx : x ∈ hUni.uniqueClosedClass := huniv ▸ Set.mem_univ x
  have hπx : 0 < hUni.stationary x := (hUni.stationary_pos_iff_mem_uniqueClosedClass x).mpr hx
  rw [tsum_survivalProb_eq_sum_meanHittingTime hP hIrr hUni.isProbDist_stationary x]
  have hterm (y : X) :
      hUni.stationary y * ((mcKernel hP).meanHittingTime y x).toReal =
        hUni.stationary y * ((hUni.deviationMatrix x x - hUni.deviationMatrix y x) /
          hUni.stationary x) := by
    congr 1
    have h0 := hUni.toReal_meanHittingTime_eq_deviationMatrix y hx
    dsimp [mcKernel]
    exact h0
  simp_rw [hterm]
  have hcol : ∑ y : X, hUni.stationary y * hUni.deviationMatrix y x = 0 := by
    have hstat_D := congrFun hUni.stationary_vecMul_deviationMatrix x
    simpa [Matrix.vecMul, dotProduct] using hstat_D
  calc ∑ y : X, hUni.stationary y *
        ((hUni.deviationMatrix x x - hUni.deviationMatrix y x) / hUni.stationary x)
      = ((∑ y : X, hUni.stationary y) * hUni.deviationMatrix x x -
          ∑ y : X, hUni.stationary y * hUni.deviationMatrix y x) / hUni.stationary x := by
          simp_rw [mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
            ← Finset.sum_mul]
    _ = hUni.deviationMatrix x x / hUni.stationary x := by
          rw [hUni.isProbDist_stationary.sum_eq_one, hcol, one_mul, sub_zero]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
/-- Expected hitting time starting from the quasi-stationary distribution $\mu^\star_x$:
$\mathbb{E}_{\mu^\star_x}[\tau_x] = \sum_{t=0}^\infty \mathbb{P}_{\mu^\star_x}(\tau_x > t) =
(1 - \lambda_x)^{-1}$ (Eqs. (1.7), (2.2)). -/
theorem tsum_survivalProb_qsdProb_eq {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (hIrr : P.IsIrreducible) {x : X} [Nonempty {y : X // y ≠ x}]
    (hIrrSub : (submatrixCompl P x).IsIrreducible) :
    ∑' t : ℕ, survivalProb P x (qsdProb hIrrSub) t = (1 - perronEigenvalue P x)⁻¹ := by
  have hlam := perronRoot_submatrixCompl_pos_and_lt_one hP hIrr x hIrrSub
  simp_rw [survivalProb_qsdProb hIrrSub]
  exact tsum_geometric_of_lt_one hlam.1.le hlam.2

end PathLawBridge

section StrongStationary

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Discrete-time vector separation distance $\mathrm{sep}(\mu_t^\alpha, \pi) :=
\max_{y \in \mathcal{X}} \bigl[1 - \frac{\mu_t^\alpha(y)}{\pi(y)}\bigr]$ (Eq. (3.20)). -/
@[expose] noncomputable def vecSepDist [Nonempty X] (α : X → ℝ) (P : Matrix X X ℝ) (π : X → ℝ)
    (t : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun y : X ↦ 1 - (α ᵥ* P ^ t) y / π y)

theorem vecSepDist_def [Nonempty X] (α : X → ℝ) (P : Matrix X X ℝ) (π : X → ℝ) (t : ℕ) :
    vecSepDist α P π t =
      Finset.univ.sup' Finset.univ_nonempty (fun y : X ↦ 1 - (α ᵥ* P ^ t) y / π y) := rfl

theorem vecSepDist_nonneg [Nonempty X] {α π : X → ℝ} (hα : IsProbDist α)
    (hπ_pos : ∀ y : X, 0 < π y) (hπ_sum : ∑ y : X, π y = 1)
    {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X) (t : ℕ) :
    0 ≤ vecSepDist α P π t := by
  by_contra hlt
  push Not at hlt
  have hall : ∀ y : X, π y < (α ᵥ* P ^ t) y := fun y ↦ by
    have h1 : 1 - (α ᵥ* P ^ t) y / π y < 0 :=
      lt_of_le_of_lt (Finset.le_sup' (fun z ↦ 1 - (α ᵥ* P ^ t) z / π z) (Finset.mem_univ y)) hlt
    have h2 : 1 < (α ᵥ* P ^ t) y / π y := by linarith
    exact (one_lt_div (hπ_pos y)).mp h2
  have hsum_lt : ∑ y : X, π y < ∑ y : X, (α ᵥ* P ^ t) y :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ ↦ hall y
  have hrow_sum : ∑ y : X, (α ᵥ* P ^ t) y = 1 := by
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic (pow_mem hP t), mul_one,
      hα.sum_eq_one]
  linarith

theorem vecSepDist_le_one [Nonempty X] {α π : X → ℝ} (hα : IsProbDist α)
    (hπ_pos : ∀ y : X, 0 < π y) {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X) (t : ℕ) :
    vecSepDist α P π t ≤ 1 := by
  refine Finset.sup'_le _ _ fun y _ ↦ ?_
  have hnn : 0 ≤ (α ᵥ* P ^ t) y :=
    Finset.sum_nonneg fun z _ ↦
      mul_nonneg (hα.nonneg z) (Matrix.nonneg_of_mem_rowStochastic (pow_mem hP t))
  have hdiv : 0 ≤ (α ᵥ* P ^ t) y / π y := div_nonneg hnn (hπ_pos y).le
  linarith

theorem vecSepDist_antitone [Nonempty X] (α : X → ℝ) {P : Matrix X X ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ X) {π : X → ℝ} (hπ_pos : ∀ y : X, 0 < π y)
    (hπ_stat : π ᵥ* P = π) :
    Antitone (vecSepDist α P π) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  refine Finset.sup'_le _ _ fun y _ ↦ ?_
  set s := vecSepDist α P π t
  have hlow (z : X) : (1 - s) * π z ≤ (α ᵥ* P ^ t) z := by
    have h1 : 1 - (α ᵥ* P ^ t) z / π z ≤ s :=
      Finset.le_sup' (fun w ↦ 1 - (α ᵥ* P ^ t) w / π w) (Finset.mem_univ z)
    have h2 : 1 - s ≤ (α ᵥ* P ^ t) z / π z := by linarith
    exact (le_div_iff₀ (hπ_pos z)).mp h2
  have hstep : (1 - s) * π y ≤ (α ᵥ* P ^ (t + 1)) y := by
    calc (1 - s) * π y
        = (1 - s) * ∑ z : X, π z * P z y := by
          rw [← congrFun hπ_stat y]; simp [Matrix.vecMul, dotProduct]
      _ = ∑ z : X, ((1 - s) * π z) * P z y := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ by ring
      _ ≤ ∑ z : X, (α ᵥ* P ^ t) z * P z y :=
          Finset.sum_le_sum fun z _ ↦
            mul_le_mul_of_nonneg_right (hlow z) (Matrix.nonneg_of_mem_rowStochastic hP)
      _ = ((α ᵥ* P ^ t) ᵥ* P) y := by simp [Matrix.vecMul, dotProduct]
      _ = (α ᵥ* P ^ (t + 1)) y := by rw [pow_succ, Matrix.vecMul_vecMul]
  have hdiv : 1 - s ≤ (α ᵥ* P ^ (t + 1)) y / π y := (le_div_iff₀ (hπ_pos y)).mpr hstep
  linarith

theorem vecSepDist_le_sup_div_sub_one [Nonempty X] (α : X → ℝ) (P : Matrix X X ℝ)
    (π : X → ℝ) (t : ℕ) :
    vecSepDist α P π t ≤
      Finset.univ.sup' Finset.univ_nonempty (fun y : X ↦ |(α ᵥ* P ^ t) y / π y - 1|) := by
  refine Finset.sup'_le _ _ fun y _ ↦ ?_
  calc 1 - (α ᵥ* P ^ t) y / π y
      ≤ |1 - (α ᵥ* P ^ t) y / π y| := le_abs_self _
    _ = |(α ᵥ* P ^ t) y / π y - 1| := abs_sub_comm _ _
    _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun z : X ↦ |(α ᵥ* P ^ t) z / π z - 1|) :=
        Finset.le_sup' (fun z ↦ |(α ᵥ* P ^ t) z / π z - 1|) (Finset.mem_univ y)

/-- Bridge between `vecSepDist` and `ProbabilityTheory.separationDiscrepancy`. -/
theorem vecSepDist_eq_separationDiscrepancy [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    {α π : X → ℝ} (hα : IsProbDist α) (hπ : IsProbDist π) (hπ_pos : ∀ y : X, 0 < π y) (t : ℕ) :
    vecSepDist α P π t =
      ProbabilityTheory.separationDiscrepancy ((mcLaw hP hα).map (fun ω ↦ ω t))
        hπ.toPMF.toMeasure := by
  classical
  let μt : Measure X := (mcLaw hP hα).map (fun ω ↦ ω t)
  let ν : Measure X := hπ.toPMF.toMeasure
  have hμt_prob : IsProbabilityMeasure μt :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply t).aemeasurable).mpr inferInstance
  have hν_prob : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun y _ ↦ ?_
    have hνy : ν {y} ≠ 0 := by
      simp [ν, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
        IsProbDist.toPMF_apply, hπ_pos y]
    have hlow := ProbabilityTheory.one_sub_div_le_separationDiscrepancy μt ν
      (measurableSet_singleton y) hνy
    have hμy_real : μt.real {y} = (α ᵥ* P ^ t) y := by
      rw [measureReal_def, Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton y)]
      exact mcLaw_real_eval_eq hP hα t y
    have hνy_real : ν.real {y} = π y := by
      rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
        IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hπ.nonneg y)]
    rwa [hμy_real, hνy_real] at hlow
  · set s := vecSepDist α P π t
    have hs_le : s ≤ 1 := vecSepDist_le_one hα hπ_pos hP t
    refine ProbabilityTheory.separationDiscrepancy_le_of_le_smul μt ν hs_le ?_
    rw [Measure.le_iff]
    intro A _
    have hsing (y : X) : ENNReal.ofReal (1 - s) * ν {y} ≤ μt {y} := by
      have h1 : (1 - s) * π y ≤ (α ᵥ* P ^ t) y := by
        have hle : 1 - (α ᵥ* P ^ t) y / π y ≤ s :=
          Finset.le_sup' (fun w ↦ 1 - (α ᵥ* P ^ t) w / π w) (Finset.mem_univ y)
        exact (le_div_iff₀ (hπ_pos y)).mp (by linarith)
      have hμy : μt {y} = ENNReal.ofReal ((α ᵥ* P ^ t) y) := by
        rw [Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton y)]
        have hr := mcLaw_real_eval_eq hP hα t y
        rw [measureReal_def] at hr
        rw [← hr, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        rfl
      rw [hμy, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
        IsProbDist.toPMF_apply, ← ENNReal.ofReal_mul (by linarith)]
      exact ENNReal.ofReal_le_ofReal h1
    have hA_eq : A = ↑(Finset.univ.filter (· ∈ A)) := by
      ext y; simp
    rw [hA_eq]
    calc (ENNReal.ofReal (1 - s) • ν) ↑(Finset.univ.filter (· ∈ A))
        = ∑ y ∈ Finset.univ.filter (· ∈ A), ENNReal.ofReal (1 - s) * ν {y} := by
          rw [smul_apply, smul_eq_mul,
            ← sum_measure_singleton (s := Finset.univ.filter (· ∈ A)), Finset.mul_sum]
      _ ≤ ∑ y ∈ Finset.univ.filter (· ∈ A), μt {y} :=
          Finset.sum_le_sum fun y _ ↦ hsing y
      _ = μt ↑(Finset.univ.filter (· ∈ A)) := by
          rw [← sum_measure_singleton (s := Finset.univ.filter (· ∈ A))]

/-- Diaconis–Fill separation lower bound (Eq. (3.20)): for any strong stationary time
$\tau^\alpha_\pi$ of a realization $(Y_t)_{t \ge 0}$ of the Markov chain $(P, \alpha)$,
$\mathrm{sep}(\mu_t^\alpha, \pi) \le \mathbb{P}_\alpha(\tau^\alpha_\pi > t)$. -/
theorem vecSepDist_le_of_isStrongStationaryTime [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → X}
    {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    {α π : X → ℝ} (hα : IsProbDist α) (hπ : IsProbDist π) (hπ_pos : ∀ y : X, 0 < π y)
    (hlaw : μ.map (fun ω t ↦ Y t ω) = mcLaw hP hα)
    {τ : Ω → WithTop ℕ} (hτ : ProbabilityTheory.IsStrongStationaryTime μ Y hπ.toPMF.toMeasure τ)
    (t : ℕ) :
    vecSepDist α P π t ≤ μ.real {ω | (t : WithTop ℕ) < τ ω} := by
  have hν_prob : IsProbabilityMeasure hπ.toPMF.toMeasure := by infer_instance
  rw [vecSepDist_eq_separationDiscrepancy hP hα hπ hπ_pos t]
  have hmap : (mcLaw hP hα).map (fun ω ↦ ω t) = μ.map (Y t) := by
    rw [← hlaw, Measure.map_map (measurable_pi_apply t) (Measurable.of_eval hτ.2.1)]
    rfl
  rw [hmap]
  have hcompl : ({ω : Ω | τ ω ≤ (t : WithTop ℕ)}ᶜ : Set Ω) = {ω : Ω | (t : WithTop ℕ) < τ ω} := by
    ext ω; simp
  rw [← hcompl]
  exact ProbabilityTheory.separationDiscrepancy_le_of_isStrongStationaryTime μ hτ t

section MinimalSSTConstruction

/-- Uniform probability measure on $[0, 1] \subseteq \mathbb{R}$. -/
@[expose] noncomputable def unitIntervalProb : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

instance instIsProbabilityMeasure_unitIntervalProb :
    IsProbabilityMeasure unitIntervalProb := by
  constructor
  simp [unitIntervalProb]

/-- Product law of an i.i.d. sequence of $\mathrm{Uniform}[0, 1]$ random variables on `ℕ → ℝ`. -/
@[expose] noncomputable def iidUniformMeasure : Measure (ℕ → ℝ) :=
  TauCeti.Probability.markovChainLaw unitIntervalProb
    (ProbabilityTheory.Kernel.const ℝ unitIntervalProb)

instance instIsProbabilityMeasure_iidUniformMeasure :
    IsProbabilityMeasure iidUniformMeasure := by
  dsimp [iidUniformMeasure]; infer_instance

private lemma unitIntervalProb_Ioi (q : ℝ) (hq0 : 0 ≤ q) :
    unitIntervalProb (Set.Ioi q) = ENNReal.ofReal (1 - q) := by
  have hinter : Set.Ioi q ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc q 1 := by
    ext r
    simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, (hq0.trans_lt h1).le, h3⟩
  rw [unitIntervalProb, Measure.restrict_apply measurableSet_Ioi, hinter, Real.volume_Ioc]

lemma iidUniformMeasure_rect_le (t : ℕ) (q : ℕ → ℝ) (hq0 : ∀ k ≤ t, 0 ≤ q k)
    (hq1 : ∀ k ≤ t, q k ≤ 1) :
    iidUniformMeasure {u : ℕ → ℝ | ∀ k ≤ t, q k < u k} =
      ENNReal.ofReal (∏ k ∈ Finset.Iic t, (1 - q k)) := by
  induction t with
  | zero =>
    have heq : {u : ℕ → ℝ | ∀ k ≤ 0, q k < u k} = (fun u : ℕ → ℝ ↦ u 0) ⁻¹' Set.Ioi (q 0) := by
      ext u; simp
    have hIic0 : Finset.Iic (0 : ℕ) = {0} := by ext k; simp
    rw [heq, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi,
      iidUniformMeasure, TauCeti.Probability.markovChainLaw_map_eval_zero,
      unitIntervalProb_Ioi (q 0) (hq0 0 le_rfl), hIic0, Finset.prod_singleton]
  | succ t ih =>
    have hmeas : MeasurableSet[Filtration.piLE t] {u : ℕ → ℝ | ∀ k ≤ t, q k < u k} := by
      have heq : {u : ℕ → ℝ | ∀ k ≤ t, q k < u k} =
          ⋂ k ∈ Finset.Iic t, (fun u : ℕ → ℝ ↦ u k) ⁻¹' Set.Ioi (q k) := by
        ext u; simp
      rw [heq]
      refine Finset.measurableSet_biInter _ fun k hk ↦ ?_
      exact measurableSet_piLE_eval_preimage (Finset.mem_Iic.mp hk) measurableSet_Ioi
    have hsplit : {u : ℕ → ℝ | ∀ k ≤ t + 1, q k < u k} =
        {u : ℕ → ℝ | ∀ k ≤ t, q k < u k} ∩
          (fun u : ℕ → ℝ ↦ u (t + 1)) ⁻¹' Set.Ioi (q (t + 1)) := by
      ext u
      simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi]
      exact ⟨fun h ↦ ⟨fun k hk ↦ h k (Nat.le_succ_of_le hk), h (t + 1) le_rfl⟩,
        fun ⟨h1, h2⟩ k hk ↦ (Nat.of_le_succ hk).elim (h1 k) (fun h ↦ h ▸ h2)⟩
    have hIic_succ : Finset.Iic (t + 1) = insert (t + 1) (Finset.Iic t) := by
      ext k; simp; omega
    have hprod_nn : 0 ≤ ∏ k ∈ Finset.Iic t, (1 - q k) :=
      Finset.prod_nonneg fun k hk ↦ by linarith [hq1 k (Nat.le_succ_of_le (Finset.mem_Iic.mp hk))]
    have hstep_eq : iidUniformMeasure ({u : ℕ → ℝ | ∀ k ≤ t, q k < u k} ∩
        (fun u : ℕ → ℝ ↦ u (t + 1)) ⁻¹' Set.Ioi (q (t + 1))) =
        unitIntervalProb (Set.Ioi (q (t + 1))) *
          iidUniformMeasure {u : ℕ → ℝ | ∀ k ≤ t, q k < u k} := by
      dsimp [iidUniformMeasure]
      rw [Measure.markovChainLaw_inter_preimage_eval_succ _ _ t hmeas measurableSet_Ioi]
      simp only [ProbabilityTheory.Kernel.const_apply]
      rw [setLIntegral_const, mul_comm]
    rw [hsplit, hstep_eq,
      ih (fun k hk ↦ hq0 k (Nat.le_succ_of_le hk)) (fun k hk ↦ hq1 k (Nat.le_succ_of_le hk)),
      unitIntervalProb_Ioi (q (t + 1)) (hq0 (t + 1) le_rfl),
      ← ENNReal.ofReal_mul (by linarith [hq1 (t + 1) le_rfl]), hIic_succ,
      Finset.prod_insert (by simp), mul_comm]

/-- Discrete-time hazard probability $q_t(y)$ used to construct minimal strong stationary times
(Levin–Peres Prop. 6.14) and minimal conditional strong quasi-stationary times. -/
@[expose] noncomputable def minimalSSTHazard [Nonempty X] (α : X → ℝ) (P : Matrix X X ℝ)
    (π : X → ℝ) : ℕ → X → ℝ
  | 0, y =>
    if 0 < α y then (1 - vecSepDist α P π 0) * π y / α y else 0
  | t + 1, y =>
    let denom := (α ᵥ* P ^ (t + 1)) y - (1 - vecSepDist α P π t) * π y
    if 0 < denom then ((vecSepDist α P π t - vecSepDist α P π (t + 1)) * π y) / denom else 0

/-- The hazard probabilities `minimalSSTHazard` always lie in $[0, 1]$. -/
lemma minimalSSTHazard_bounds [Nonempty X] {α π : X → ℝ} (hα : IsProbDist α)
    (hπ_pos : ∀ y : X, 0 < π y)
    {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X) (hπ_stat : π ᵥ* P = π)
    (t : ℕ) (y : X) :
    0 ≤ minimalSSTHazard α P π t y ∧ minimalSSTHazard α P π t y ≤ 1 := by
  cases t with
  | zero =>
    dsimp [minimalSSTHazard]
    split_ifs with hαy
    · have hs0 := vecSepDist_le_one hα hπ_pos hP 0
      constructor
      · exact div_nonneg (mul_nonneg (by linarith) (hπ_pos y).le) hαy.le
      · rw [div_le_one hαy]
        have hle : 1 - (α ᵥ* P ^ 0) y / π y ≤ vecSepDist α P π 0 :=
          Finset.le_sup' (fun z ↦ 1 - (α ᵥ* P ^ 0) z / π z) (Finset.mem_univ y)
        simp only [pow_zero, Matrix.vecMul_one] at hle
        exact (le_div_iff₀ (hπ_pos y)).mp (by linarith)
    · exact ⟨le_rfl, zero_le_one⟩
  | succ t =>
    dsimp [minimalSSTHazard]
    split_ifs with hden
    · have hant : vecSepDist α P π (t + 1) ≤ vecSepDist α P π t :=
        vecSepDist_antitone α hP hπ_pos hπ_stat (Nat.le_succ t)
      constructor
      · exact div_nonneg (mul_nonneg (sub_nonneg.mpr hant) (hπ_pos y).le) hden.le
      · rw [div_le_one hden]
        have hle : 1 - (α ᵥ* P ^ (t + 1)) y / π y ≤ vecSepDist α P π (t + 1) :=
          Finset.le_sup' (fun z ↦ 1 - (α ᵥ* P ^ (t + 1)) z / π z) (Finset.mem_univ y)
        have hlow : (1 - vecSepDist α P π (t + 1)) * π y ≤ (α ᵥ* P ^ (t + 1)) y :=
          (le_div_iff₀ (hπ_pos y)).mp (by linarith)
        linarith
    · exact ⟨le_rfl, zero_le_one⟩

/-- Time-0 hazard survival identity for `minimalSSTHazard`. -/
lemma minimalSSTHazard_step_zero [Nonempty X] {α π : X → ℝ} (hα : IsProbDist α)
    (hπ_pos : ∀ y : X, 0 < π y) {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X) (y : X) :
    α y * (1 - minimalSSTHazard α P π 0 y) = α y - (1 - vecSepDist α P π 0) * π y := by
  dsimp [minimalSSTHazard]
  split_ifs with hαy
  · field_simp [hαy.ne']
  · have hα0 : α y = 0 := le_antisymm (not_lt.mp hαy) (hα.nonneg y)
    have hs1 : 1 ≤ vecSepDist α P π 0 := by
      have hle : 1 - (α ᵥ* P ^ 0) y / π y ≤ vecSepDist α P π 0 :=
        Finset.le_sup' (fun z ↦ 1 - (α ᵥ* P ^ 0) z / π z) (Finset.mem_univ y)
      simpa [hα0] using hle
    have hs_eq : vecSepDist α P π 0 = 1 :=
      le_antisymm (vecSepDist_le_one hα hπ_pos hP 0) hs1
    simp [hα0, hs_eq]

/-- Inductive step identity for `minimalSSTHazard` at time `t + 1`. -/
lemma minimalSSTHazard_step_succ [Nonempty X] {α π : X → ℝ}
    (hπ_pos : ∀ y : X, 0 < π y) {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (hπ_stat : π ᵥ* P = π) (t : ℕ) (y : X) :
    ((α ᵥ* P ^ (t + 1)) y - (1 - vecSepDist α P π t) * π y) *
      (1 - minimalSSTHazard α P π (t + 1) y) =
      (α ᵥ* P ^ (t + 1)) y - (1 - vecSepDist α P π (t + 1)) * π y := by
  dsimp [minimalSSTHazard]
  set denom := (α ᵥ* P ^ (t + 1)) y - (1 - vecSepDist α P π t) * π y
  split_ifs with hden
  · field_simp [hden.ne']
    ring
  · have hden_le : denom ≤ 0 := not_lt.mp hden
    have hant : vecSepDist α P π (t + 1) ≤ vecSepDist α P π t :=
      vecSepDist_antitone α hP hπ_pos hπ_stat (Nat.le_succ t)
    have hle : 1 - (α ᵥ* P ^ (t + 1)) y / π y ≤ vecSepDist α P π (t + 1) :=
      Finset.le_sup' (fun z ↦ 1 - (α ᵥ* P ^ (t + 1)) z / π z) (Finset.mem_univ y)
    have hlow : (1 - vecSepDist α P π (t + 1)) * π y ≤ (α ᵥ* P ^ (t + 1)) y :=
      (le_div_iff₀ (hπ_pos y)).mp (by linarith)
    have hdiff_le : (vecSepDist α P π t - vecSepDist α P π (t + 1)) * π y ≤ denom := by
      dsimp [denom]; linarith
    have hdiff_nn : 0 ≤ (vecSepDist α P π t - vecSepDist α P π (t + 1)) * π y :=
      mul_nonneg (sub_nonneg.mpr hant) (hπ_pos y).le
    have hdiff0 : (vecSepDist α P π t - vecSepDist α P π (t + 1)) * π y = 0 :=
      le_antisymm (hdiff_le.trans hden_le) hdiff_nn
    dsimp [denom] at *
    linarith

private noncomputable def minimalSSTTime [Nonempty X] (α : X → ℝ) (P : Matrix X X ℝ)
    (π : X → ℝ) (p : (ℕ → X) × (ℕ → ℝ)) : WithTop ℕ :=
  sInf {t : WithTop ℕ | ∃ n : ℕ, t = (n : WithTop ℕ) ∧ p.2 n ≤ minimalSSTHazard α P π n (p.1 n)}

private lemma minimalSSTTime_gt_iff [Nonempty X] (α : X → ℝ) (P : Matrix X X ℝ) (π : X → ℝ)
    (p : (ℕ → X) × (ℕ → ℝ)) (t : ℕ) :
    (t : WithTop ℕ) < minimalSSTTime α P π p ↔
      ∀ k ≤ t, minimalSSTHazard α P π k (p.1 k) < p.2 k := by
  constructor
  · intro h k hk
    by_contra hle
    push Not at hle
    have hmem : (k : WithTop ℕ) ∈
        {u : WithTop ℕ | ∃ n : ℕ, u = (n : WithTop ℕ) ∧ p.2 n ≤ minimalSSTHazard α P π n (p.1 n)} :=
      ⟨k, rfl, hle⟩
    exact not_lt.mpr ((sInf_le hmem).trans (WithTop.coe_le_coe.mpr hk)) h
  · intro h
    rw [minimalSSTTime, lt_sInf_iff]
    refine ⟨((t + 1 : ℕ) : WithTop ℕ), WithTop.coe_lt_coe.mpr (Nat.lt_succ_self t), ?_⟩
    rintro _ ⟨n, rfl, hle⟩
    exact WithTop.coe_le_coe.mpr
      (Nat.succ_le_of_lt (lt_of_not_ge fun hnt ↦ not_lt.mpr hle (h n hnt)))

end MinimalSSTConstruction

end StrongStationary

/-- **Existence of a minimal strong stationary time (Levin–Peres Prop. 6.14)**:
for any finite irreducible Markov chain $(P, \alpha)$ with strictly positive stationary distribution
$\pi$, there exists a probability space $(\Omega, \mathbb{P})$, a realization $(Y_t)_{t \ge 0}$ with
law $\mathbb{P}_\alpha$, and a sharp strong stationary time $\tau^\alpha_\pi$ satisfying
$\mathbb{P}_\alpha(\tau^\alpha_\pi > t) = \mathrm{sep}(\mu_t^\alpha, \pi)$ for all $t \ge 0$. -/
theorem exists_minimalStrongStationaryTime.{u} {X : Type u} [Fintype X] [DecidableEq X]
    [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    {α π : X → ℝ} (hα : IsProbDist α) (hπ : IsProbDist π)
    (hπ_pos : ∀ y : X, 0 < π y) (hπ_stat : π ᵥ* P = π) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Y : ℕ → Ω → X) (τ : Ω → WithTop ℕ),
      μ.map (fun ω t ↦ Y t ω) = mcLaw hP hα ∧
      ProbabilityTheory.IsSharpStrongStationaryTime μ Y hπ.toPMF.toMeasure τ ∧
      ∀ t : ℕ, μ.real {ω | (t : WithTop ℕ) < τ ω} = vecSepDist α P π t := by
  let Ω : Type u := (ℕ → X) × (ℕ → ℝ)
  let μ : Measure Ω := (mcLaw hP hα).prod iidUniformMeasure
  let Y : ℕ → Ω → X := fun t p ↦ p.1 t
  let τ : Ω → WithTop ℕ := minimalSSTTime α P π
  have hY_meas (t : ℕ) : Measurable (Y t) := (measurable_pi_apply t).comp measurable_fst
  have hτ_gt_meas (t : ℕ) : MeasurableSet {p : Ω | (t : WithTop ℕ) < τ p} := by
    have heq : {p : Ω | (t : WithTop ℕ) < τ p} =
        ⋂ k ∈ Finset.Iic t, {p : Ω | minimalSSTHazard α P π k (p.1 k) < p.2 k} := by
      ext p
      simp only [Set.mem_ofPred_eq, mem_iInter]
      exact (minimalSSTTime_gt_iff α P π p t).trans (by simp [Finset.mem_Iic])
    rw [heq]
    refine Finset.measurableSet_biInter _ fun k _ ↦ ?_
    exact measurableSet_lt ((measurable_of_finite (minimalSSTHazard α P π k)).comp (hY_meas k))
      ((measurable_pi_apply k).comp measurable_snd)
  have hτ_le_meas (t : ℕ) : MeasurableSet {p : Ω | τ p ≤ (t : WithTop ℕ)} := by
    have heq : {p : Ω | τ p ≤ (t : WithTop ℕ)} = {p : Ω | (t : WithTop ℕ) < τ p}ᶜ := by
      ext p; simp
    rw [heq]; exact (hτ_gt_meas t).compl
  have hsurv_and_eq : ∀ (t : ℕ) (y : X),
      μ.real {p : Ω | (t : WithTop ℕ) < τ p ∧ p.1 t = y} =
        (α ᵥ* P ^ t) y - (1 - vecSepDist α P π t) * π y := by
    intro t
    induction t with
    | zero =>
      intro y
      have hset : {p : Ω | ((0 : ℕ) : WithTop ℕ) < τ p ∧ p.1 0 = y} =
          {ω : ℕ → X | ω 0 = y} ×ˢ {u : ℕ → ℝ | ∀ k ≤ 0, minimalSSTHazard α P π k y < u k} := by
        ext ⟨ω, u⟩
        simp only [Set.mem_ofPred_eq]
        rw [minimalSSTTime_gt_iff]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, fun k hk ↦ ?_⟩, fun ⟨h2, h1⟩ ↦ ⟨fun k hk ↦ ?_, h2⟩⟩
        · have hk0 : k = 0 := Nat.le_zero.mp hk
          subst hk0; rw [← h2]; exact h1 0 le_rfl
        · have hk0 : k = 0 := Nat.le_zero.mp hk
          subst hk0; rw [h2]; exact h1 0 le_rfl
      have hb := minimalSSTHazard_bounds hα hπ_pos hP hπ_stat 0 y
      have hIic0 : Finset.Iic (0 : ℕ) = {0} := by ext k; simp
      rw [measureReal_def, hset, Measure.prod_prod, mcLaw_apply_eval_zero_singleton hP hα y,
        iidUniformMeasure_rect_le 0 _ (fun k hk ↦ (Nat.le_zero.mp hk) ▸ hb.1)
          (fun k hk ↦ (Nat.le_zero.mp hk) ▸ hb.2),
        hIic0, Finset.prod_singleton, ← ENNReal.ofReal_mul (hα.nonneg y),
        ENNReal.toReal_ofReal (mul_nonneg (hα.nonneg y) (by linarith [hb.2]))]
      simpa using minimalSSTHazard_step_zero hα hπ_pos hP y
    | succ t ih =>
      intro y
      have hfiber (ω : ℕ → X) :
          iidUniformMeasure {u : ℕ → ℝ | ((t + 1 : ℕ) : WithTop ℕ) < τ (ω, u)} =
            iidUniformMeasure {u : ℕ → ℝ | (t : WithTop ℕ) < τ (ω, u)} *
              ENNReal.ofReal (1 - minimalSSTHazard α P π (t + 1) (ω (t + 1))) := by
        have hb (k : ℕ) := minimalSSTHazard_bounds hα hπ_pos hP hπ_stat k (ω k)
        have h1 : {u : ℕ → ℝ | ((t + 1 : ℕ) : WithTop ℕ) < τ (ω, u)} =
            {u : ℕ → ℝ | ∀ k ≤ t + 1, minimalSSTHazard α P π k (ω k) < u k} := by
          ext u; exact minimalSSTTime_gt_iff α P π (ω, u) (t + 1)
        have h2 : {u : ℕ → ℝ | (t : WithTop ℕ) < τ (ω, u)} =
            {u : ℕ → ℝ | ∀ k ≤ t, minimalSSTHazard α P π k (ω k) < u k} := by
          ext u; exact minimalSSTTime_gt_iff α P π (ω, u) t
        have hIic_succ : Finset.Iic (t + 1) = insert (t + 1) (Finset.Iic t) := by
          ext k; simp; omega
        rw [h1, h2, iidUniformMeasure_rect_le (t + 1) _ (fun k _ ↦ (hb k).1) (fun k _ ↦ (hb k).2),
          iidUniformMeasure_rect_le t _ (fun k _ ↦ (hb k).1) (fun k _ ↦ (hb k).2)]
        have hprod_nn : 0 ≤ ∏ k ∈ Finset.Iic t, (1 - minimalSSTHazard α P π k (ω k)) :=
          Finset.prod_nonneg fun k _ ↦ by linarith [(hb k).2]
        rw [← ENNReal.ofReal_mul hprod_nn]
        congr 1
        rw [hIic_succ, Finset.prod_insert (by simp), mul_comm]
      let g : (ℕ → X) → ℝ≥0∞ := fun ω ↦
        iidUniformMeasure {u : ℕ → ℝ | (t : WithTop ℕ) < τ (ω, u)}
      have hg_const_eq : g = fun ω ↦ ENNReal.ofReal
          (∏ k ∈ Finset.Iic t, (1 - minimalSSTHazard α P π k (ω k))) := by
        ext ω
        have hb (k : ℕ) := minimalSSTHazard_bounds hα hπ_pos hP hπ_stat k (ω k)
        have h2 : {u : ℕ → ℝ | (t : WithTop ℕ) < τ (ω, u)} =
            {u : ℕ → ℝ | ∀ k ≤ t, minimalSSTHazard α P π k (ω k) < u k} := by
          ext u; exact minimalSSTTime_gt_iff α P π (ω, u) t
        dsimp [g]
        rw [h2, iidUniformMeasure_rect_le t _ (fun k _ ↦ (hb k).1) (fun k _ ↦ (hb k).2)]
      have hg_meas : Measurable g := by
        rw [hg_const_eq]
        exact Measurable.ennreal_ofReal (Finset.measurable_prod _ fun k _ ↦
          measurable_const.sub
            ((measurable_of_finite (minimalSSTHazard α P π k)).comp (measurable_pi_apply k)))
      have hmeas_prod :
          MeasurableSet {p : Ω | ((t + 1 : ℕ) : WithTop ℕ) < τ p ∧ p.1 (t + 1) = y} :=
        (hτ_gt_meas (t + 1)).inter ((measurableSet_singleton y).preimage (hY_meas (t + 1)))
      have hmeas_t : MeasurableSet {p : Ω | (t : WithTop ℕ) < τ p} := hτ_gt_meas t
      have hprod_eval : μ {p : Ω | ((t + 1 : ℕ) : WithTop ℕ) < τ p ∧ p.1 (t + 1) = y} =
          (∫⁻ ω in (fun ω : ℕ → X ↦ ω (t + 1)) ⁻¹' {y}, g ω ∂(mcLaw hP hα)) *
            ENNReal.ofReal (1 - minimalSSTHazard α P π (t + 1) y) := by
        rw [Measure.prod_apply hmeas_prod]
        have hsec (ω : ℕ → X) :
            iidUniformMeasure (Prod.mk ω ⁻¹'
              {p : Ω | ((t + 1 : ℕ) : WithTop ℕ) < τ p ∧ p.1 (t + 1) = y}) =
            if ω (t + 1) = y then g ω * ENNReal.ofReal (1 - minimalSSTHazard α P π (t + 1) y)
            else 0 := by
          split_ifs with hy_eq
          · have hpre : Prod.mk ω ⁻¹'
                {p : Ω | ((t + 1 : ℕ) : WithTop ℕ) < τ p ∧ p.1 (t + 1) = y} =
                {u : ℕ → ℝ | ((t + 1 : ℕ) : WithTop ℕ) < τ (ω, u)} := by
              ext u
              simp only [mem_preimage, Set.mem_ofPred_eq]
              exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hy_eq⟩⟩
            rw [hpre, hfiber ω, hy_eq]
          · have hpre : Prod.mk ω ⁻¹'
                {p : Ω | ((t + 1 : ℕ) : WithTop ℕ) < τ p ∧ p.1 (t + 1) = y} = ∅ := by
              ext u
              simp only [mem_preimage, mem_empty_iff_false, iff_false]
              exact fun (h : (ω, u) ∈
                  {p : Ω | ((t + 1 : ℕ) : WithTop ℕ) < τ p ∧ p.1 (t + 1) = y}) ↦
                hy_eq h.2
            rw [hpre, measure_empty]
        simp_rw [hsec]
        have hind : (fun ω : ℕ → X ↦
            if ω (t + 1) = y then g ω * ENNReal.ofReal (1 - minimalSSTHazard α P π (t + 1) y)
            else 0) =
            fun ω ↦ ((fun ω : ℕ → X ↦ ω (t + 1)) ⁻¹' {y}).indicator
              (fun ω ↦ g ω * ENNReal.ofReal (1 - minimalSSTHazard α P π (t + 1) y)) ω := by
          ext ω
          by_cases h : ω (t + 1) = y <;> simp [h]
        rw [hind,
          lintegral_indicator ((measurableSet_singleton y).preimage (measurable_pi_apply (t + 1))),
          lintegral_mul_const _ hg_meas]
      have hg_split : ∫⁻ ω in (fun ω : ℕ → X ↦ ω (t + 1)) ⁻¹' {y}, g ω ∂(mcLaw hP hα) =
          ∑ z : X, ∫⁻ ω in (({ω : ℕ → X | ω t = z} : Set (ℕ → X)) ∩
            ((fun ω : ℕ → X ↦ ω (t + 1)) ⁻¹' {y} : Set (ℕ → X))), g ω ∂(mcLaw hP hα) := by
        have hpart : (fun ω : ℕ → X ↦ ω (t + 1)) ⁻¹' {y} =
            ⋃ z : X, (({ω : ℕ → X | ω t = z} : Set (ℕ → X)) ∩
              ((fun ω : ℕ → X ↦ ω (t + 1)) ⁻¹' {y} : Set (ℕ → X))) := by
          ext ω; simp
        conv_lhs => rw [hpart]
        rw [lintegral_iUnion
            (s := fun z : X ↦ (({ω : ℕ → X | ω t = z} : Set (ℕ → X)) ∩
              ((fun ω : ℕ → X ↦ ω (t + 1)) ⁻¹' {y} : Set (ℕ → X))))
            (fun z ↦ ((measurableSet_singleton z).preimage (measurable_pi_apply t)).inter
              ((measurableSet_singleton y).preimage (measurable_pi_apply (t + 1))))
            (fun i j hij ↦ Set.disjoint_left.mpr fun ω hωi hωj ↦ hij (hωi.1.symm.trans hωj.1))]
        rw [tsum_fintype]
      have hg_term (z : X) :
          ∫⁻ ω in (({ω : ℕ → X | ω t = z} : Set (ℕ → X)) ∩
            ((fun ω : ℕ → X ↦ ω (t + 1)) ⁻¹' {y} : Set (ℕ → X))), g ω ∂(mcLaw hP hα) =
          ENNReal.ofReal (((α ᵥ* P ^ t) z - (1 - vecSepDist α P π t) * π z) * P z y) := by
        have hih_z := ih z
        change (μ ({p : Ω | (t : WithTop ℕ) < τ p} ∩ Y t ⁻¹' {z})).toReal = _ at hih_z
        rw [Measure.prod_apply
          (hmeas_t.inter ((measurableSet_singleton z).preimage (hY_meas t)))] at hih_z
        have hsec_z : ∫⁻ ω, iidUniformMeasure (Prod.mk ω ⁻¹'
            ({p : Ω | (t : WithTop ℕ) < τ p} ∩ Y t ⁻¹' {z})) ∂(mcLaw hP hα) =
            ∫⁻ ω in {ω : ℕ → X | ω t = z}, g ω ∂(mcLaw hP hα) := by
          have hset_eq : (fun ω : ℕ → X ↦ ω t) ⁻¹' {z} = {ω : ℕ → X | ω t = z} := rfl
          rw [← hset_eq, ← lintegral_indicator
            ((measurableSet_singleton z).preimage (measurable_pi_apply t)) g]
          congr 1; ext ω
          by_cases hz : ω t = z
          · have hpre : Prod.mk ω ⁻¹' ({p : Ω | (t : WithTop ℕ) < τ p} ∩ Y t ⁻¹' {z}) =
                {u : ℕ → ℝ | (t : WithTop ℕ) < τ (ω, u)} := by
              ext u
              simp only [mem_preimage, mem_inter_iff, Set.mem_ofPred_eq, Y, hz]
              exact and_iff_left (mem_singleton z)
            simp [hz, hpre, g]
          · have hpre : Prod.mk ω ⁻¹' ({p : Ω | (t : WithTop ℕ) < τ p} ∩ Y t ⁻¹' {z}) = ∅ := by
              ext u; simp [Y, hz]
            simp [hz, hpre]
        rw [hsec_z] at hih_z
        have hfin_int : ∫⁻ ω in {ω : ℕ → X | ω t = z}, g ω ∂(mcLaw hP hα) ≠ ⊤ := by
          refine ne_top_of_le_ne_top
            (measure_ne_top (mcLaw hP hα) {ω : ℕ → X | ω t = z}) ?_
          calc ∫⁻ ω in {ω : ℕ → X | ω t = z}, g ω ∂(mcLaw hP hα)
              ≤ ∫⁻ _ in {ω : ℕ → X | ω t = z}, 1 ∂(mcLaw hP hα) :=
                setLIntegral_mono' ((measurableSet_singleton z).preimage (measurable_pi_apply t))
                  fun _ _ ↦ prob_le_one
            _ = (mcLaw hP hα) {ω : ℕ → X | ω t = z} := setLIntegral_one _
        have hih_enn : ∫⁻ ω in {ω : ℕ → X | ω t = z}, g ω ∂(mcLaw hP hα) =
            ENNReal.ofReal ((α ᵥ* P ^ t) z - (1 - vecSepDist α P π t) * π z) := by
          rw [← hih_z, ENNReal.ofReal_toReal hfin_int]
        have hstep_markov :
            ∫⁻ ω in (({ω : ℕ → X | ω t = z} : Set (ℕ → X)) ∩
              ((fun ω : ℕ → X ↦ ω (t + 1)) ⁻¹' {y} : Set (ℕ → X))), g ω ∂(mcLaw hP hα) =
            (∫⁻ ω in {ω : ℕ → X | ω t = z}, g ω ∂(mcLaw hP hα)) *
              ENNReal.ofReal (P z y) := by
          let pref : (ℕ → X) → (Fin (t + 1) → X) := fun ω i ↦ ω i.1
          have hpref_meas : Measurable[Filtration.piLE t] pref :=
            @Measurable.of_eval _ _ _ (Filtration.piLE t) _ _ fun i ↦
              (Filtration.adapted_piLE i.1).mono
                ((Filtration.piLE (X := fun _ : ℕ ↦ X)).mono (Nat.lt_succ_iff.mp i.2)) le_rfl
          have hconst_on_fiber (c : Fin (t + 1) → X) (ω : ℕ → X) (hω : pref ω = c) :
              g ω = ENNReal.ofReal (∏ i : Fin (t + 1),
                (1 - minimalSSTHazard α P π i.1 (c i))) := by
            rw [hg_const_eq]
            dsimp only
            congr 1
            have hprod_eq : ∏ k ∈ Finset.Iic t, (1 - minimalSSTHazard α P π k (ω k)) =
                ∏ i : Fin (t + 1), (1 - minimalSSTHazard α P π i.1 (ω i.1)) := by
              refine Finset.prod_bij
                (fun k hk ↦ (⟨k, Nat.lt_succ_of_le (Finset.mem_Iic.mp hk)⟩ : Fin (t + 1)))
                (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.mk.inj h)
                (fun i _ ↦ ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2), rfl⟩)
                (fun _ _ ↦ rfl)
            rw [hprod_eq]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [← hω]
          have hpart_c : {ω : ℕ → X | ω t = z} =
              ⋃ c ∈ Finset.univ.filter (fun c : Fin (t + 1) → X ↦ c (Fin.last t) = z),
                pref ⁻¹' {c} := by
            ext ω
            simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
              true_and, mem_iUnion, exists_prop, mem_preimage, mem_singleton_iff, pref]
            exact ⟨fun h ↦ ⟨fun i ↦ ω i.1, h, rfl⟩,
              fun ⟨c, hc, hω⟩ ↦ by
                have hlast := congrFun hω (Fin.last t)
                simpa [Fin.last] using hlast.trans hc⟩
          have hfib_meas (c : Fin (t + 1) → X) : MeasurableSet[Filtration.piLE t] (pref ⁻¹' {c}) :=
            (measurableSet_singleton c).preimage hpref_meas
          have hfib_meas_top (c : Fin (t + 1) → X) : MeasurableSet (pref ⁻¹' {c}) :=
            Filtration.le (Filtration.piLE (X := fun _ : ℕ ↦ X)) t _ (hfib_meas c)
          have hfib_disj : PairwiseDisjoint
              (Finset.univ.filter (fun c : Fin (t + 1) → X ↦ c (Fin.last t) = z) :
                Set (Fin (t + 1) → X)) (fun c ↦ pref ⁻¹' {c}) := fun c₁ _ c₂ _ hne ↦
            Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
          have hlhs_part : (({ω : ℕ → X | ω t = z} : Set (ℕ → X)) ∩
              ((fun ω : ℕ → X ↦ ω (t + 1)) ⁻¹' {y} : Set (ℕ → X))) =
              ⋃ c ∈ Finset.univ.filter (fun c : Fin (t + 1) → X ↦ c (Fin.last t) = z),
                ((pref ⁻¹' {c} : Set (ℕ → X)) ∩
                  ((fun ω : ℕ → X ↦ ω (t + 1)) ⁻¹' {y} : Set (ℕ → X))) := by
            rw [hpart_c, iUnion₂_inter]
          let S_z := Finset.univ.filter (fun c : Fin (t + 1) → X ↦ c (Fin.last t) = z)
          rw [hlhs_part, lintegral_biUnion_finset (s := S_z)
              (fun c₁ hc₁ c₂ hc₂ hne ↦
                (hfib_disj hc₁ hc₂ hne).mono inter_subset_left inter_subset_left)
              (fun c _ ↦ (hfib_meas_top c).inter
                ((measurableSet_singleton y).preimage (measurable_pi_apply (t + 1)))) g]
          rw [hpart_c, lintegral_biUnion_finset (s := S_z) hfib_disj (fun c _ ↦ hfib_meas_top c) g]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          have hcz : c (Fin.last t) = z := (Finset.mem_filter.mp hc).2
          have h1 : ∫⁻ ω in ((pref ⁻¹' {c} : Set (ℕ → X)) ∩
              ((fun ω : ℕ → X ↦ ω (t + 1)) ⁻¹' {y} : Set (ℕ → X))),
              g ω ∂(mcLaw hP hα) =
              ENNReal.ofReal (∏ i : Fin (t + 1), (1 - minimalSSTHazard α P π i.1 (c i))) *
                mcLaw hP hα ((pref ⁻¹' {c} : Set (ℕ → X)) ∩
                  ((fun ω : ℕ → X ↦ ω (t + 1)) ⁻¹' {y} : Set (ℕ → X))) := by
            rw [setLIntegral_congr_fun ((hfib_meas_top c).inter
                ((measurableSet_singleton y).preimage (measurable_pi_apply (t + 1))))
              (fun ω hω ↦ hconst_on_fiber c ω hω.1), setLIntegral_const, mul_comm]
          have h2 : ∫⁻ ω in (pref ⁻¹' {c} : Set (ℕ → X)), g ω ∂(mcLaw hP hα) =
              ENNReal.ofReal (∏ i : Fin (t + 1), (1 - minimalSSTHazard α P π i.1 (c i))) *
                mcLaw hP hα (pref ⁻¹' {c} : Set (ℕ → X)) := by
            rw [setLIntegral_congr_fun (hfib_meas_top c) (fun ω hω ↦ hconst_on_fiber c ω hω),
              setLIntegral_const, mul_comm]
          rw [h1, h2, mul_assoc]
          congr 1
          dsimp [mcLaw]
          rw [Measure.markovChainLaw_inter_preimage_eval_succ _ _ t (hfib_meas c)
            (measurableSet_singleton y)]
          rw [setLIntegral_congr_fun (hfib_meas_top c) (g := fun _ ↦ ENNReal.ofReal (P z y))
            (fun ω hω ↦ by
              have hωt : ω t = z := by simpa [pref] using (congrFun hω (Fin.last t)).trans hcz
              rw [hωt, mcKernel_apply_singleton hP z y]),
            setLIntegral_const, mul_comm]
        rw [hstep_markov, hih_enn]
        have hdiff_nn : 0 ≤ (α ᵥ* P ^ t) z - (1 - vecSepDist α P π t) * π z := by
          have hle : 1 - (α ᵥ* P ^ t) z / π z ≤ vecSepDist α P π t :=
            Finset.le_sup' (fun w ↦ 1 - (α ᵥ* P ^ t) w / π w) (Finset.mem_univ z)
          have hlow : (1 - vecSepDist α P π t) * π z ≤ (α ᵥ* P ^ t) z :=
            (le_div_iff₀ (hπ_pos z)).mp (by linarith)
          linarith
        rw [← ENNReal.ofReal_mul hdiff_nn]
      rw [measureReal_def, hprod_eval, hg_split]
      simp_rw [hg_term]
      have hterm_nn (z : X) :
          0 ≤ ((α ᵥ* P ^ t) z - (1 - vecSepDist α P π t) * π z) * P z y := by
        have hle : 1 - (α ᵥ* P ^ t) z / π z ≤ vecSepDist α P π t :=
          Finset.le_sup' (fun w ↦ 1 - (α ᵥ* P ^ t) w / π w) (Finset.mem_univ z)
        have hlow : (1 - vecSepDist α P π t) * π z ≤ (α ᵥ* P ^ t) z :=
          (le_div_iff₀ (hπ_pos z)).mp (by linarith)
        exact mul_nonneg (by linarith) (Matrix.nonneg_of_mem_rowStochastic hP)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hterm_nn z)]
      have hby := minimalSSTHazard_bounds hα hπ_pos hP hπ_stat (t + 1) y
      rw [← ENNReal.ofReal_mul (Finset.sum_nonneg fun z _ ↦ hterm_nn z),
        ENNReal.toReal_ofReal (mul_nonneg (Finset.sum_nonneg fun z _ ↦ hterm_nn z)
          (by linarith [hby.2]))]
      have hsum_eq : ∑ z : X, ((α ᵥ* P ^ t) z - (1 - vecSepDist α P π t) * π z) * P z y =
          (α ᵥ* P ^ (t + 1)) y - (1 - vecSepDist α P π t) * π y := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        have h1 : ∑ z : X, (α ᵥ* P ^ t) z * P z y = (α ᵥ* P ^ (t + 1)) y := by
          rw [pow_succ, ← Matrix.vecMul_vecMul]; simp [Matrix.vecMul, dotProduct]
        have h2 : ∑ z : X, π z * P z y = π y := by
          have := congrFun hπ_stat y; simpa [Matrix.vecMul, dotProduct] using this
        rw [h1, h2]
      rw [hsum_eq]
      exact minimalSSTHazard_step_succ hπ_pos hP hπ_stat t y
  have hle_and_eq (t : ℕ) (y : X) :
      μ.real {p : Ω | τ p ≤ (t : WithTop ℕ) ∧ p.1 t = y} = (1 - vecSepDist α P π t) * π y := by
    have hdisj : Disjoint {p : Ω | τ p ≤ (t : WithTop ℕ) ∧ p.1 t = y}
        {p : Ω | (t : WithTop ℕ) < τ p ∧ p.1 t = y} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.1 h2.1
    have hunion : {p : Ω | τ p ≤ (t : WithTop ℕ) ∧ p.1 t = y} ∪
        {p : Ω | (t : WithTop ℕ) < τ p ∧ p.1 t = y} = {p : Ω | p.1 t = y} := by
      ext p
      simp only [mem_union, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim And.right And.right, fun h ↦ by
        rcases le_or_gt (τ p) (t : WithTop ℕ) with hle | hgt
        · exact Or.inl ⟨hle, h⟩
        · exact Or.inr ⟨hgt, h⟩⟩
    have hsum := measureReal_union (μ := μ) hdisj
      ((hτ_gt_meas t).inter ((measurableSet_singleton y).preimage (hY_meas t)))
    rw [hunion] at hsum
    have hmarg : μ.real {p : Ω | p.1 t = y} = (α ᵥ* P ^ t) y := by
      have hset : {p : Ω | p.1 t = y} = {ω : ℕ → X | ω t = y} ×ˢ Set.univ := by
        ext ⟨ω, u⟩
        exact ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩
      rw [measureReal_def, hset, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
      exact mcLaw_real_eval_eq hP hα t y
    rw [hmarg, hsurv_and_eq t y] at hsum
    linarith
  have hle_prob (t : ℕ) : μ.real {p : Ω | τ p ≤ (t : WithTop ℕ)} = 1 - vecSepDist α P π t := by
    have hpart : {p : Ω | τ p ≤ (t : WithTop ℕ)} =
        ⋃ y : X, {p : Ω | τ p ≤ (t : WithTop ℕ) ∧ p.1 t = y} := by ext p; simp
    rw [hpart, measureReal_iUnion_fintype (μ := μ)
      (f := fun y : X ↦ {p : Ω | τ p ≤ (t : WithTop ℕ) ∧ p.1 t = y})
      (fun i j hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.2.symm.trans h2.2))
      (fun y ↦ (hτ_le_meas t).inter ((measurableSet_singleton y).preimage (hY_meas t)))]
    simp_rw [hle_and_eq t, ← Finset.mul_sum, hπ.sum_eq_one, mul_one]
  have hgt_prob (t : ℕ) : μ.real {p : Ω | (t : WithTop ℕ) < τ p} = vecSepDist α P π t := by
    have hcompl : {p : Ω | (t : WithTop ℕ) < τ p} = {p : Ω | τ p ≤ (t : WithTop ℕ)}ᶜ := by
      ext p; simp
    rw [hcompl, probReal_compl_eq_one_sub (hτ_le_meas t), hle_prob t]
    ring
  have hsst : ProbabilityTheory.IsStrongStationaryTime μ Y hπ.toPMF.toMeasure τ := by
    refine ⟨hτ_le_meas, hY_meas, fun t A _ ↦ ?_⟩
    classical
    have hpart : {p : Ω | τ p ≤ (t : WithTop ℕ)} ∩ Y t ⁻¹' A =
        ⋃ y ∈ Finset.univ.filter (· ∈ A), {p : Ω | τ p ≤ (t : WithTop ℕ) ∧ p.1 t = y} := by
      ext p; simp [Y, and_comm]
    have hA_eq : A = ↑(Finset.univ.filter (· ∈ A)) := by
      ext y; simp
    have hreal_eq : μ.real ({p : Ω | τ p ≤ (t : WithTop ℕ)} ∩ Y t ⁻¹' A) =
        (μ {p : Ω | τ p ≤ (t : WithTop ℕ)} * hπ.toPMF.toMeasure A).toReal := by
      rw [hpart, measureReal_biUnion_finset (μ := μ)
        (f := fun y : X ↦ {p : Ω | τ p ≤ (t : WithTop ℕ) ∧ p.1 t = y})
        (fun i _ j _ hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.2.symm.trans h2.2))
        (fun y _ ↦ (hτ_le_meas t).inter ((measurableSet_singleton y).preimage (hY_meas t)))]
      simp_rw [hle_and_eq t]
      rw [← Finset.mul_sum, ← hle_prob t, ENNReal.toReal_mul, ← measureReal_def]
      congr 1
      conv_rhs => rw [hA_eq]
      rw [← sum_measure_singleton (s := Finset.univ.filter (· ∈ A)),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
        IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hπ.nonneg y)]
    have hne1 : μ ({p : Ω | τ p ≤ (t : WithTop ℕ)} ∩ Y t ⁻¹' A) ≠ ⊤ := measure_ne_top _ _
    have hne2 : μ {p : Ω | τ p ≤ (t : WithTop ℕ)} * hπ.toPMF.toMeasure A ≠ ⊤ :=
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    rw [measureReal_def] at hreal_eq
    exact (ENNReal.toReal_eq_toReal_iff' hne1 hne2).mp hreal_eq
  have hlaw : μ.map (fun p t ↦ Y t p) = mcLaw hP hα := by
    have hfst : (fun p : Ω ↦ fun t : ℕ ↦ Y t p) = Prod.fst := rfl
    rw [hfst, Measure.map_fst_prod, measure_univ, one_smul]
  refine ⟨Ω, inferInstance, μ, inferInstance, Y, τ, hlaw, ⟨hsst, fun t ↦ ?_⟩, hgt_prob⟩
  have hmap : (mcLaw hP hα).map (fun ω ↦ ω t) = μ.map (Y t) := by
    rw [← hlaw, Measure.map_map (measurable_pi_apply t) (Measurable.of_eval hY_meas)]
    rfl
  rw [← hmap, ← vecSepDist_eq_separationDiscrepancy hP hα hπ hπ_pos t, ← hgt_prob t]
  congr 1
  ext ω
  simp

end Papers.arxiv_2101_10748
