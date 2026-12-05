module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilip Arumugam, Benjamin Van Roy, "The
   Value of Information When Deciding What to Learn", arXiv:2110.13973 (v1),
   https://arxiv.org/abs/2110.13973. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13973.SequentialDecision
public import Papers.arxiv_2110_13973.Defs

/-!
# Multi-Armed Bandit Learning Targets, BLAIDS, and Variance-BLAIDS Carriers

Multi-armed bandit reward models, squared-regret target-action distortion, $\varepsilon$-satisficing
target actions, and exact and sample-based Blahut–Arimoto Information-Directed Sampling (BLAIDS)
and Information-Directed Sampling (IDS) quantities for `arXiv:2110.13973v1` (*The Value of
Information When Deciding What to Learn*, Dilip Arumugam and Benjamin Van Roy), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_13973.BanditRewardModel`,
  `Papers.arxiv_2110_13973.BanditRewardModel.toSeqDecisionEnv`,
  `Papers.arxiv_2110_13973.BanditRewardModel.meanReward`,
  `Papers.arxiv_2110_13973.BanditRewardModel.optimalMeanReward`,
  `Papers.arxiv_2110_13973.BanditRewardModel.targetActionDistortion`,
  `Papers.arxiv_2110_13973.BanditRewardModel.satisficingTargetAction`.
- `Papers.arxiv_2110_13973.blaidsActionRegret`,
  `Papers.arxiv_2110_13973.blaidsExpectedRegret`,
  `Papers.arxiv_2110_13973.blaidsTargetObsJointPMF`,
  `Papers.arxiv_2110_13973.blaidsInfoGain`,
  `Papers.arxiv_2110_13973.blaidsInfoRatio`, `Papers.arxiv_2110_13973.idsInfoRatio`.
- `Papers.arxiv_2110_13973.blaidsCondMeanReward`,
  `Papers.arxiv_2110_13973.blaidsUncondMeanReward`,
  `Papers.arxiv_2110_13973.blaidsRewardVariance`,
  `Papers.arxiv_2110_13973.varianceBlaidsRatio`,
  `Papers.arxiv_2110_13973.sampleInducedMarginal`,
  `Papers.arxiv_2110_13973.sampleRewardVarianceBlaids`,
  `Papers.arxiv_2110_13973.optSampleSet`,
  `Papers.arxiv_2110_13973.sampleRewardVarianceIds`.

## Source correspondence

In `neurips_arxiv.tex` (`arXiv:2110.13973v1`):
- Section 3.2 (``, lines 278–293): `BanditRewardModel`, `blaidsActionRegret`,
  `blaidsExpectedRegret`, `blaidsTargetObsJointPMF`, `blaidsInfoGain`, `blaidsInfoRatio`,
  `idsInfoRatio`, `blaidsCondMeanReward`, `blaidsUncondMeanReward`, `blaidsRewardVariance`,
  `varianceBlaidsRatio`, `sampleInducedMarginal`, `sampleRewardVarianceBlaids`, `optSampleSet`,
  `sampleRewardVarianceIds`.
- Appendix D (lines 546–552): `BanditRewardModel.satisficingTargetAction`,
  `BanditRewardModel.targetActionDistortion_satisficingTargetAction_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2110_13973

section BanditModel

/-- Parametric multi-armed bandit reward model associating each environment realization `e : Θ`
and action `a : A` with an observation law `obsDist e a : PMF O` and reward `obsReward a o`. -/
@[ext]
structure BanditRewardModel (Θ A O : Type*) where
  /-- Environment-conditioned next-observation distribution for each arm. -/
  obsDist : Θ → A → PMF O
  /-- Reward function mapping action and observation to a real payoff. -/
  obsReward : A → O → ℝ

/-- Embed an environment realization `e : Θ` of a `BanditRewardModel` as a stationary
`SeqDecisionEnv`. -/
def BanditRewardModel.toSeqDecisionEnv {Θ A O : Type*} (M : BanditRewardModel Θ A O) (e : Θ) :
    SeqDecisionEnv A O :=
  SeqDecisionEnv.ofBandit (M.obsDist e) M.obsReward

lemma BanditRewardModel.toSeqDecisionEnv_def {Θ A O : Type*} (M : BanditRewardModel Θ A O)
    (e : Θ) :
    M.toSeqDecisionEnv e = SeqDecisionEnv.ofBandit (M.obsDist e) M.obsReward := by rfl

@[simp, grind =]
theorem BanditRewardModel.obsKernel_toSeqDecisionEnv {Θ A O : Type*}
    (M : BanditRewardModel Θ A O) (e : Θ) (t : ℕ) (h : ActionObsHistory A O t) (a : A) :
    (M.toSeqDecisionEnv e).obsKernel t h a = M.obsDist e a := by
  rw [BanditRewardModel.toSeqDecisionEnv_def, SeqDecisionEnv.obsKernel_ofBandit]

@[simp, grind =]
theorem BanditRewardModel.reward_toSeqDecisionEnv {Θ A O : Type*}
    (M : BanditRewardModel Θ A O) (e : Θ) (t : ℕ) (h : ActionObsHistory A O t) (a : A) (o : O) :
    (M.toSeqDecisionEnv e).reward t h a o = M.obsReward a o := by
  rw [BanditRewardModel.toSeqDecisionEnv_def, SeqDecisionEnv.reward_ofBandit]

/-- The sequential environment induced by a `BanditRewardModel` is a bandit environment. -/
theorem BanditRewardModel.isBandit_toSeqDecisionEnv {Θ A O : Type*}
    (M : BanditRewardModel Θ A O) (e : Θ) :
    (M.toSeqDecisionEnv e).IsBandit := by
  exact SeqDecisionEnv.isBandit_ofBandit _ _

/-- Mean arm reward $\overline{R}_e(a) = \sum_{o \in \mathcal{O}} \mathbb{P}(O = o \mid e, a)
\, r(a, o)$ in environment `e`. -/
def BanditRewardModel.meanReward {Θ A O : Type*} [Fintype O] (M : BanditRewardModel Θ A O)
    (e : Θ) (a : A) : ℝ :=
  ∑ o : O, (M.obsDist e a o).toReal * M.obsReward a o

lemma BanditRewardModel.meanReward_def {Θ A O : Type*} [Fintype O] (M : BanditRewardModel Θ A O)
    (e : Θ) (a : A) :
    M.meanReward e a = ∑ o : O, (M.obsDist e a o).toReal * M.obsReward a o := by rfl

/-- Optimal mean arm reward $\overline{R}^\star_e = \max_{a \in \mathcal{A}} \overline{R}_e(a)$
in environment `e`. -/
def BanditRewardModel.optimalMeanReward {Θ A O : Type*} [Fintype A] [Nonempty A] [Fintype O]
    (M : BanditRewardModel Θ A O) (e : Θ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (M.meanReward e)

lemma BanditRewardModel.optimalMeanReward_def {Θ A O : Type*} [Fintype A] [Nonempty A]
    [Fintype O] (M : BanditRewardModel Θ A O) (e : Θ) :
    M.optimalMeanReward e = Finset.univ.sup' Finset.univ_nonempty (M.meanReward e) := by rfl

/-- Every arm's mean reward is at most `optimalMeanReward`. -/
theorem BanditRewardModel.meanReward_le_optimalMeanReward {Θ A O : Type*} [Fintype A]
    [Nonempty A] [Fintype O] (M : BanditRewardModel Θ A O) (e : Θ) (a : A) :
    M.meanReward e a ≤ M.optimalMeanReward e := by
  exact Finset.le_sup' (M.meanReward e) (Finset.mem_univ a)

/-- Over a finite nonempty arm set, some arm achieves `optimalMeanReward`. -/
theorem BanditRewardModel.exists_meanReward_eq_optimalMeanReward {Θ A O : Type*} [Fintype A]
    [Nonempty A] [Fintype O] (M : BanditRewardModel Θ A O) (e : Θ) :
    ∃ a : A, M.meanReward e a = M.optimalMeanReward e := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (M.meanReward e)
  exact ⟨a, ha.symm⟩

/-- Squared-regret target-action distortion $d(e, a) = (\overline{R}^\star_e -
\overline{R}_e(a))^2$ for multi-armed bandits. -/
def BanditRewardModel.targetActionDistortion {Θ A O : Type*} [Fintype A] [Nonempty A]
    [Fintype O] (M : BanditRewardModel Θ A O) (e : Θ) (a : A) : ℝ :=
  (M.optimalMeanReward e - M.meanReward e a) ^ 2

lemma BanditRewardModel.targetActionDistortion_def {Θ A O : Type*} [Fintype A] [Nonempty A]
    [Fintype O] (M : BanditRewardModel Θ A O) (e : Θ) (a : A) :
    M.targetActionDistortion e a = (M.optimalMeanReward e - M.meanReward e a) ^ 2 := by rfl

/-- Target-action distortion is always nonnegative. -/
theorem BanditRewardModel.targetActionDistortion_nonneg {Θ A O : Type*} [Fintype A] [Nonempty A]
    [Fintype O] (M : BanditRewardModel Θ A O) (e : Θ) (a : A) :
    0 ≤ M.targetActionDistortion e a := by
  exact sq_nonneg _

/-- Target-action distortion vanishes if and only if arm `a` achieves `optimalMeanReward`. -/
theorem BanditRewardModel.targetActionDistortion_eq_zero_iff {Θ A O : Type*} [Fintype A]
    [Nonempty A] [Fintype O] (M : BanditRewardModel Θ A O) (e : Θ) (a : A) :
    M.targetActionDistortion e a = 0 ↔ M.meanReward e a = M.optimalMeanReward e := by
  rw [BanditRewardModel.targetActionDistortion_def, sq_eq_zero_iff, sub_eq_zero, eq_comm]

/-- At least one arm achieves mean reward within `ε` of `optimalMeanReward` when `0 ≤ ε`. -/
theorem BanditRewardModel.satisficingFilter_nonempty {Θ A O : Type*} [Fintype A] [Nonempty A]
    [Fintype O] (M : BanditRewardModel Θ A O) {ε : ℝ} (hε : 0 ≤ ε) (e : Θ) :
    (@Finset.filter A (fun a ↦ M.optimalMeanReward e - ε ≤ M.meanReward e a)
      (Classical.decPred _) Finset.univ).Nonempty := by
  obtain ⟨a, ha⟩ := M.exists_meanReward_eq_optimalMeanReward e
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, by linarith⟩⟩

/-- Hand-crafted satisficing target action $\chi = \min\{a \in \mathcal{A} \mid
\overline{R}_e(a) \ge \overline{R}^\star_e - \varepsilon\}$ with respect to a linear order on
arms. -/
def BanditRewardModel.satisficingTargetAction {Θ A O : Type*} [Fintype A] [Nonempty A]
    [LinearOrder A] [Fintype O] (M : BanditRewardModel Θ A O) {ε : ℝ} (hε : 0 ≤ ε) (e : Θ) :
    A :=
  (@Finset.filter A (fun a ↦ M.optimalMeanReward e - ε ≤ M.meanReward e a)
    (Classical.decPred _) Finset.univ).min' (M.satisficingFilter_nonempty hε e)

lemma BanditRewardModel.satisficingTargetAction_def {Θ A O : Type*} [Fintype A] [Nonempty A]
    [LinearOrder A] [Fintype O] (M : BanditRewardModel Θ A O) {ε : ℝ} (hε : 0 ≤ ε) (e : Θ) :
    M.satisficingTargetAction hε e =
      (@Finset.filter A (fun a ↦ M.optimalMeanReward e - ε ≤ M.meanReward e a)
        (Classical.decPred _) Finset.univ).min' (M.satisficingFilter_nonempty hε e) := by rfl

/-- The satisficing target action achieves mean reward within `ε` of `optimalMeanReward`. -/
theorem BanditRewardModel.optimalMeanReward_sub_le_meanReward_satisficingTargetAction
    {Θ A O : Type*} [Fintype A] [Nonempty A] [LinearOrder A] [Fintype O]
    (M : BanditRewardModel Θ A O) {ε : ℝ} (hε : 0 ≤ ε) (e : Θ) :
    M.optimalMeanReward e - ε ≤ M.meanReward e (M.satisficingTargetAction hε e) := by
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (M.satisficingFilter_nonempty hε e))).2

/-- The satisficing target action is the least arm in the linear order achieving mean reward at
least `M.optimalMeanReward e - ε`. -/
theorem BanditRewardModel.satisficingTargetAction_le_of_ge {Θ A O : Type*} [Fintype A]
    [Nonempty A] [LinearOrder A] [Fintype O] (M : BanditRewardModel Θ A O) {ε : ℝ} (hε : 0 ≤ ε)
    (e : Θ) {a : A} (ha : M.optimalMeanReward e - ε ≤ M.meanReward e a) :
    M.satisficingTargetAction hε e ≤ a := by
  exact Finset.min'_le _ a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)

/-- Order characterization of `BanditRewardModel.satisficingTargetAction`. -/
theorem BanditRewardModel.satisficingTargetAction_eq_iff {Θ A O : Type*} [Fintype A]
    [Nonempty A] [LinearOrder A] [Fintype O] (M : BanditRewardModel Θ A O) {ε : ℝ} (hε : 0 ≤ ε)
    (e : Θ) (a : A) :
    M.satisficingTargetAction hε e = a ↔
      M.optimalMeanReward e - ε ≤ M.meanReward e a ∧
        ∀ b : A, M.optimalMeanReward e - ε ≤ M.meanReward e b → a ≤ b := by
  constructor
  · rintro rfl
    exact ⟨M.optimalMeanReward_sub_le_meanReward_satisficingTargetAction hε e,
      fun b hb ↦ M.satisficingTargetAction_le_of_ge hε e hb⟩
  · rintro ⟨ha, hmin⟩
    exact le_antisymm (M.satisficingTargetAction_le_of_ge hε e ha)
      (hmin _ (M.optimalMeanReward_sub_le_meanReward_satisficingTargetAction hε e))

/-- Squared-regret distortion of `satisficingTargetAction` is at most `ε ^ 2`. -/
theorem BanditRewardModel.targetActionDistortion_satisficingTargetAction_le {Θ A O : Type*}
    [Fintype A] [Nonempty A] [LinearOrder A] [Fintype O] (M : BanditRewardModel Θ A O) {ε : ℝ}
    (hε : 0 ≤ ε) (e : Θ) :
    M.targetActionDistortion e (M.satisficingTargetAction hε e) ≤ ε ^ 2 := by
  rw [BanditRewardModel.targetActionDistortion_def]
  have hge := M.optimalMeanReward_sub_le_meanReward_satisficingTargetAction hε e
  have hle := M.meanReward_le_optimalMeanReward e (M.satisficingTargetAction hε e)
  nlinarith

end BanditModel

section BlaidsAndIds

/-- Expected target-action regret $\Delta_t(a) = \mathbb{E}_{\mathcal{E}, \chi}[\overline{R}(\chi)
- \overline{R}(a)]$ of arm `a` under posterior `p` and target channel `W`. -/
def blaidsActionRegret {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a : A) : ℝ :=
  ∑ e : Θ, ∑ a_tar : A,
    (p e).toReal * (W e a_tar).toReal * (M.meanReward e a_tar - M.meanReward e a)

lemma blaidsActionRegret_def {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a : A) :
    blaidsActionRegret M p W a =
      ∑ e : Θ, ∑ a_tar : A,
        (p e).toReal * (W e a_tar).toReal * (M.meanReward e a_tar - M.meanReward e a) := by rfl

/-- Policy-averaged expected target regret $\mathbb{E}_\pi[\Delta_t(A_t)]$. -/
def blaidsExpectedRegret {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) : ℝ :=
  ∑ a : A, (π a).toReal * blaidsActionRegret M p W a

lemma blaidsExpectedRegret_def {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) :
    blaidsExpectedRegret M p W π = ∑ a : A, (π a).toReal * blaidsActionRegret M p W a := by rfl

@[simp, grind =]
theorem blaidsExpectedRegret_pure {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a : A) :
    blaidsExpectedRegret M p W (PMF.pure a) = blaidsActionRegret M p W a := by
  classical
  simp [blaidsExpectedRegret, PMF.pure_apply, apply_ite ENNReal.toReal]

/-- Joint probability mass function of $(\chi, (A_t, O_{t+1}))$ under posterior `p`, target
channel `W`, action distribution `π` (conditionally independent of $(\mathcal{E}, \chi)$), and
observation law `M.obsDist`. -/
def blaidsTargetObsJointPMF {Θ A O : Type*} (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) : PMF (A × (A × O)) :=
  (InformationTheory.channelJointPMF p W).bind fun ez ↦
    π.bind fun a ↦ (M.obsDist ez.1 a).map fun o ↦ (ez.2, (a, o))

lemma blaidsTargetObsJointPMF_def {Θ A O : Type*} (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) :
    blaidsTargetObsJointPMF M p W π =
      (InformationTheory.channelJointPMF p W).bind fun ez ↦
        π.bind fun a ↦ (M.obsDist ez.1 a).map fun o ↦ (ez.2, (a, o)) := by rfl

/-- First marginal of `blaidsTargetObsJointPMF` equals the induced target marginal
`InformationTheory.channelOutputPMF p W`. -/
theorem map_fst_blaidsTargetObsJointPMF {Θ A O : Type*} (M : BanditRewardModel Θ A O)
    (p : PMF Θ) (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) :
    (blaidsTargetObsJointPMF M p W π).map Prod.fst = InformationTheory.channelOutputPMF p W := by
  rw [blaidsTargetObsJointPMF_def, PMF.map_bind]
  have hinner : ∀ ez : Θ × A,
      (π.bind fun a ↦ (M.obsDist ez.1 a).map fun o ↦ (ez.2, (a, o))).map Prod.fst =
        PMF.pure ez.2 := by
    intro ez
    ext a'
    rw [PMF.map_bind]
    simp only [PMF.bind_apply, PMF.map_comp, Function.comp_def, PMF.pure_apply]
    by_cases ha' : a' = ez.2
    · subst ha'
      have h1 : ∀ a : A, ((M.obsDist ez.1 a).map fun _ ↦ ez.2) ez.2 = 1 := by
        intro a
        rw [PMF.map_apply]
        simp only [↓reduceIte]
        exact (M.obsDist ez.1 a).tsum_coe
      simp_rw [h1, mul_one]
      simp only [↓reduceIte]
      exact π.tsum_coe
    · split_ifs
      refine tsum_eq_zero_iff.mpr fun a ↦ ?_
      rw [mul_eq_zero]; right
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun _ ↦ ?_
      split_ifs
      rfl
  simp_rw [hinner]
  ext a_tar
  rw [← InformationTheory.map_snd_channelJointPMF p W, PMF.map_apply]
  simp [PMF.bind_apply, PMF.pure_apply]

@[simp, grind =]
theorem toReal_blaidsTargetObsJointPMF_apply {Θ A O : Type*} [Fintype Θ]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) (a_tar a : A) (o : O) :
    (blaidsTargetObsJointPMF M p W π (a_tar, (a, o))).toReal =
      ∑ e : Θ,
        (p e).toReal * (W e a_tar).toReal * (π a).toReal * (M.obsDist e a o).toReal := by
  have hF_zero : ∀ ez : Θ × A, ez.2 ≠ a_tar →
      (π.bind fun a₁ ↦ (M.obsDist ez.1 a₁).map fun o₁ ↦ (ez.2, (a₁, o₁)))
        (a_tar, (a, o)) = 0 := by
    intro ez hez
    rw [PMF.bind_apply]
    refine tsum_eq_zero_iff.mpr fun a₁ ↦ ?_
    rw [mul_eq_zero]; right
    rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun o₁ ↦ ?_
    split_ifs with h
    · exact absurd (Prod.mk.inj h).1.symm hez
    · rfl
  have hF_eq : ∀ e : Θ,
      (π.bind fun a₁ ↦ (M.obsDist e a₁).map fun o₁ ↦ (a_tar, (a₁, o₁))) (a_tar, (a, o)) =
        π a * M.obsDist e a o := by
    intro e
    rw [PMF.bind_apply, tsum_eq_single a]
    · congr 1
      rw [PMF.map_apply, tsum_eq_single o]
      · simp
      · intro o₁ ho₁
        split_ifs with h
        · exact absurd (Prod.mk.inj (Prod.mk.inj h).2).2.symm ho₁
        · rfl
    · intro a₁ ha₁
      rw [mul_eq_zero]; right
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun o₁ ↦ ?_
      split_ifs with h
      · exact absurd (Prod.mk.inj (Prod.mk.inj h).2).1.symm ha₁
      · rfl
  have hval : blaidsTargetObsJointPMF M p W π (a_tar, (a, o)) =
      ∑ e : Θ, p e * W e a_tar * (π a * M.obsDist e a o) := by
    rw [blaidsTargetObsJointPMF_def, InformationTheory.channelJointPMF_def,
      PMF.bind_bind, PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [mul_assoc]
    congr 1
    rw [PMF.bind_apply, tsum_eq_single (e, a_tar)]
    · rw [hF_eq e]
      congr 1
      rw [PMF.map_apply, tsum_eq_single a_tar]
      · simp
      · intro a' ha'
        split_ifs with h
        · exact absurd (Prod.mk.inj h).2.symm ha'
        · rfl
    · intro ez hez
      by_cases h2 : ez.2 = a_tar
      · rw [mul_eq_zero]; left
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun a' ↦ ?_
        split_ifs with h
        · exact absurd (Prod.ext (Prod.mk.inj h).1 h2) hez
        · rfl
      · rw [hF_zero ez h2, mul_zero]
  rw [hval, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [ENNReal.toReal_mul, mul_assoc]
  · intro e _
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (p.apply_ne_top e) ((W e).apply_ne_top a_tar))
      (ENNReal.mul_ne_top (π.apply_ne_top a) ((M.obsDist e a).apply_ne_top o))

/-- Expected information gain $\mathbb{I}(\chi; A_t, O_{t+1} \mid H_t)$ (in nats) under
posterior `p`, target channel `W`, and action distribution `π`. -/
def blaidsInfoGain {Θ A O : Type*} [MeasurableSpace A] [MeasurableSpace O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) : ℝ :=
  (InformationTheory.mutualInfo (blaidsTargetObsJointPMF M p W π).toMeasure).toReal

lemma blaidsInfoGain_def {Θ A O : Type*} [MeasurableSpace A] [MeasurableSpace O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) :
    blaidsInfoGain M p W π =
      (InformationTheory.mutualInfo (blaidsTargetObsJointPMF M p W π).toMeasure).toReal := by rfl

/-- Information gain `blaidsInfoGain` is always nonnegative. -/
theorem blaidsInfoGain_nonneg {Θ A O : Type*} [MeasurableSpace A] [MeasurableSpace O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) :
    0 ≤ blaidsInfoGain M p W π := by
  exact ENNReal.toReal_nonneg

/-- Blahut–Arimoto Information-Directed Sampling ratio
$\Psi_t(\pi) = \mathbb{E}_\pi[\Delta_t(A_t)]^2 / \mathbb{I}(\chi; A_t, O_{t+1} \mid H_t)$. -/
def blaidsInfoRatio {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O] [MeasurableSpace A]
    [MeasurableSpace O] (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) : ℝ :=
  blaidsExpectedRegret M p W π ^ 2 / blaidsInfoGain M p W π

lemma blaidsInfoRatio_def {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O] [MeasurableSpace A]
    [MeasurableSpace O] (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) :
    blaidsInfoRatio M p W π =
      blaidsExpectedRegret M p W π ^ 2 / blaidsInfoGain M p W π := by rfl

/-- Standard Information-Directed Sampling ratio with deterministic optimal-action selector
`aStar : Θ → A`, realized as `blaidsInfoRatio` for the pure channel
`fun e ↦ PMF.pure (aStar e)`. -/
def idsInfoRatio {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O] [MeasurableSpace A]
    [MeasurableSpace O] (M : BanditRewardModel Θ A O) (p : PMF Θ) (aStar : Θ → A)
    (π : PMF A) : ℝ :=
  blaidsInfoRatio M p (fun e ↦ PMF.pure (aStar e)) π

lemma idsInfoRatio_def {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O] [MeasurableSpace A]
    [MeasurableSpace O] (M : BanditRewardModel Θ A O) (p : PMF Θ) (aStar : Θ → A)
    (π : PMF A) :
    idsInfoRatio M p aStar π = blaidsInfoRatio M p (fun e ↦ PMF.pure (aStar e)) π := by rfl

/-- Target-conditioned mean reward $\mathbb{E}[\overline{R}(a) \mid \chi = \tilde{a}, H_t]$
under posterior `p` and target channel `W` (`0` outside the support of the induced target
marginal). -/
def blaidsCondMeanReward {Θ A O : Type*} [Fintype Θ] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a_tar a : A) : ℝ :=
  if (InformationTheory.channelOutputPMF p W a_tar).toReal = 0 then 0
  else (∑ e : Θ, (p e).toReal * (W e a_tar).toReal * M.meanReward e a) /
    (InformationTheory.channelOutputPMF p W a_tar).toReal

lemma blaidsCondMeanReward_def {Θ A O : Type*} [Fintype Θ] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a_tar a : A) :
    blaidsCondMeanReward M p W a_tar a =
      if (InformationTheory.channelOutputPMF p W a_tar).toReal = 0 then 0
      else (∑ e : Θ, (p e).toReal * (W e a_tar).toReal * M.meanReward e a) /
        (InformationTheory.channelOutputPMF p W a_tar).toReal := by rfl

/-- Multiplying `blaidsCondMeanReward` by the target marginal probability recovers the joint
environment-weighted reward sum unconditionally. -/
theorem mul_blaidsCondMeanReward {Θ A O : Type*} [Fintype Θ] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a_tar a : A) :
    (InformationTheory.channelOutputPMF p W a_tar).toReal * blaidsCondMeanReward M p W a_tar a =
      ∑ e : Θ, (p e).toReal * (W e a_tar).toReal * M.meanReward e a := by
  rw [blaidsCondMeanReward_def]
  split_ifs with h0
  · rw [mul_zero]
    have hsum : ∑ e : Θ, (p e).toReal * (W e a_tar).toReal = 0 := by
      have h1 : (InformationTheory.channelOutputPMF p W a_tar).toReal =
          ∑ e : Θ, (p e).toReal * (W e a_tar).toReal := by
        rw [InformationTheory.channelOutputPMF_apply_fintype, ENNReal.toReal_sum]
        · simp [ENNReal.toReal_mul]
        · intro e _
          exact ENNReal.mul_ne_top (p.apply_ne_top e) ((W e).apply_ne_top a_tar)
      exact h1.symm.trans h0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hsum
    symm
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [hall e he, zero_mul]
  · exact mul_div_cancel₀ _ h0

/-- Posterior mean reward $\mathbb{E}[\overline{R}(a) \mid H_t]$ of arm `a`. -/
def blaidsUncondMeanReward {Θ A O : Type*} [Fintype Θ] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ) (a : A) : ℝ :=
  ∑ e : Θ, (p e).toReal * M.meanReward e a

lemma blaidsUncondMeanReward_def {Θ A O : Type*} [Fintype Θ] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ) (a : A) :
    blaidsUncondMeanReward M p a = ∑ e : Θ, (p e).toReal * M.meanReward e a := by rfl

/-- Variance $v_t(a) = \mathbb{V}[\mathbb{E}[\overline{R}(a) \mid \chi, H_t] \mid H_t]$ of the
target-conditioned mean reward of arm `a`. -/
def blaidsRewardVariance {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a : A) : ℝ :=
  ∑ a_tar : A, (InformationTheory.channelOutputPMF p W a_tar).toReal *
    (blaidsCondMeanReward M p W a_tar a - blaidsUncondMeanReward M p a) ^ 2

lemma blaidsRewardVariance_def {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a : A) :
    blaidsRewardVariance M p W a =
      ∑ a_tar : A, (InformationTheory.channelOutputPMF p W a_tar).toReal *
        (blaidsCondMeanReward M p W a_tar a - blaidsUncondMeanReward M p a) ^ 2 := by rfl

/-- Target-conditioned mean reward variance `blaidsRewardVariance` is always nonnegative. -/
theorem blaidsRewardVariance_nonneg {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a : A) :
    0 ≤ blaidsRewardVariance M p W a := by
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Variance-BLAIDS surrogate information ratio
$\mathbb{E}_\pi[\Delta_t(A_t)]^2 / \mathbb{E}_\pi[v_t(A_t)]$. -/
def varianceBlaidsRatio {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) : ℝ :=
  blaidsExpectedRegret M p W π ^ 2 / ∑ a : A, (π a).toReal * blaidsRewardVariance M p W a

lemma varianceBlaidsRatio_def {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) :
    varianceBlaidsRatio M p W π =
      blaidsExpectedRegret M p W π ^ 2 /
        ∑ a : A, (π a).toReal * blaidsRewardVariance M p W a := by rfl

/-- Sample-induced marginal target weight $q(\tilde{a}) = \frac{1}{z} \sum_{i=1}^z
p(\tilde{a} \mid e_i)$ across `z` posterior samples. -/
def sampleInducedMarginal {A : Type*} {z : ℕ} (W_sample : Fin z → PMF A) (a_tar : A) : ℝ :=
  (z : ℝ)⁻¹ * ∑ i : Fin z, (W_sample i a_tar).toReal

lemma sampleInducedMarginal_def {A : Type*} {z : ℕ} (W_sample : Fin z → PMF A) (a_tar : A) :
    sampleInducedMarginal W_sample a_tar =
      (z : ℝ)⁻¹ * ∑ i : Fin z, (W_sample i a_tar).toReal := by rfl

/-- Sample-induced target marginal weights are nonnegative. -/
theorem sampleInducedMarginal_nonneg {A : Type*} {z : ℕ} (W_sample : Fin z → PMF A)
    (a_tar : A) :
    0 ≤ sampleInducedMarginal W_sample a_tar := by
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

/-- Over a finite arm set and positive sample count `0 < z`, `sampleInducedMarginal` sums to
`1`. -/
theorem sum_sampleInducedMarginal {A : Type*} [Fintype A] {z : ℕ} (hz : 0 < z)
    (W_sample : Fin z → PMF A) :
    ∑ a_tar : A, sampleInducedMarginal W_sample a_tar = 1 := by
  simp_rw [sampleInducedMarginal_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ i : Fin z, ∑ a_tar : A, (W_sample i a_tar).toReal = 1 := by
    intro i
    have htsum := (W_sample i).tsum_coe
    rw [tsum_fintype] at htsum
    rw [← ENNReal.toReal_sum (fun a _ ↦ (W_sample i).apply_ne_top a), htsum, ENNReal.toReal_one]
  simp [h1, Nat.cast_ne_zero.mpr hz.ne']

/-- Sample-based variance-BLAIDS reward variance estimator across `z` posterior environment
samples `eSample` with per-sample target channels `W_sample`. -/
def sampleRewardVarianceBlaids {Θ A O : Type*} [Fintype A] [Fintype O] {z : ℕ}
    (M : BanditRewardModel Θ A O) (eSample : Fin z → Θ) (W_sample : Fin z → PMF A) (a : A) :
    ℝ :=
  ∑ a_tar : A, sampleInducedMarginal W_sample a_tar *
    ((z : ℝ)⁻¹ * (∑ i : Fin z,
        (W_sample i a_tar).toReal / sampleInducedMarginal W_sample a_tar *
          M.meanReward (eSample i) a) -
      (z : ℝ)⁻¹ * ∑ i : Fin z, M.meanReward (eSample i) a) ^ 2

lemma sampleRewardVarianceBlaids_def {Θ A O : Type*} [Fintype A] [Fintype O] {z : ℕ}
    (M : BanditRewardModel Θ A O) (eSample : Fin z → Θ) (W_sample : Fin z → PMF A) (a : A) :
    sampleRewardVarianceBlaids M eSample W_sample a =
      ∑ a_tar : A, sampleInducedMarginal W_sample a_tar *
        ((z : ℝ)⁻¹ * (∑ i : Fin z,
            (W_sample i a_tar).toReal / sampleInducedMarginal W_sample a_tar *
              M.meanReward (eSample i) a) -
          (z : ℝ)⁻¹ * ∑ i : Fin z, M.meanReward (eSample i) a) ^ 2 := by rfl

/-- Sample-based variance-BLAIDS reward variance is always nonnegative. -/
theorem sampleRewardVarianceBlaids_nonneg {Θ A O : Type*} [Fintype A] [Fintype O] {z : ℕ}
    (M : BanditRewardModel Θ A O) (eSample : Fin z → Θ) (W_sample : Fin z → PMF A) (a : A) :
    0 ≤ sampleRewardVarianceBlaids M eSample W_sample a := by
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sampleInducedMarginal_nonneg _ _) (sq_nonneg _)

/-- Partition cell $\mathcal{E}^\star_{\tilde{a}} = \{i \in \{0, \dots, z - 1\} \mid
a^\star(e_i) = \tilde{a}\}$ of sample indices where `aStar` selects `a_tar`. -/
def optSampleSet {Θ A : Type*} [DecidableEq A] {z : ℕ} (eSample : Fin z → Θ) (aStar : Θ → A)
    (a_tar : A) : Finset (Fin z) :=
  Finset.univ.filter fun i : Fin z ↦ aStar (eSample i) = a_tar

lemma optSampleSet_def {Θ A : Type*} [DecidableEq A] {z : ℕ} (eSample : Fin z → Θ)
    (aStar : Θ → A) (a_tar : A) :
    optSampleSet eSample aStar a_tar =
      Finset.univ.filter fun i : Fin z ↦ aStar (eSample i) = a_tar := by rfl

@[simp, grind =]
theorem mem_optSampleSet_iff {Θ A : Type*} [DecidableEq A] {z : ℕ} {eSample : Fin z → Θ}
    {aStar : Θ → A} {a_tar : A} {i : Fin z} :
    i ∈ optSampleSet eSample aStar a_tar ↔ aStar (eSample i) = a_tar := by
  simp [optSampleSet]

/-- Sample-based variance-IDS reward variance estimator partitioning posterior samples by their
optimal action `aStar`. -/
def sampleRewardVarianceIds {Θ A O : Type*} [Fintype A] [DecidableEq A] [Fintype O] {z : ℕ}
    (M : BanditRewardModel Θ A O) (eSample : Fin z → Θ) (aStar : Θ → A) (a : A) : ℝ :=
  ∑ a_tar : A,
    ((optSampleSet eSample aStar a_tar).card : ℝ) / (z : ℝ) *
      (((optSampleSet eSample aStar a_tar).card : ℝ)⁻¹ *
          (∑ i ∈ optSampleSet eSample aStar a_tar, M.meanReward (eSample i) a) -
        (z : ℝ)⁻¹ * ∑ i : Fin z, M.meanReward (eSample i) a) ^ 2

lemma sampleRewardVarianceIds_def {Θ A O : Type*} [Fintype A] [DecidableEq A] [Fintype O]
    {z : ℕ} (M : BanditRewardModel Θ A O) (eSample : Fin z → Θ) (aStar : Θ → A) (a : A) :
    sampleRewardVarianceIds M eSample aStar a =
      ∑ a_tar : A,
        ((optSampleSet eSample aStar a_tar).card : ℝ) / (z : ℝ) *
          (((optSampleSet eSample aStar a_tar).card : ℝ)⁻¹ *
              (∑ i ∈ optSampleSet eSample aStar a_tar, M.meanReward (eSample i) a) -
            (z : ℝ)⁻¹ * ∑ i : Fin z, M.meanReward (eSample i) a) ^ 2 := by rfl

/-- Sample-based variance-IDS reward variance is always nonnegative. -/
theorem sampleRewardVarianceIds_nonneg {Θ A O : Type*} [Fintype A] [DecidableEq A] [Fintype O]
    {z : ℕ} (M : BanditRewardModel Θ A O) (eSample : Fin z → Θ) (aStar : Θ → A) (a : A) :
    0 ≤ sampleRewardVarianceIds M eSample aStar a := by
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _)

end BlaidsAndIds

end Papers.arxiv_2110_13973

end

end
