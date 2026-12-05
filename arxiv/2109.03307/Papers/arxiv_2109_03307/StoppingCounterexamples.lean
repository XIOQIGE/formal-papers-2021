module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafal Wisniewski, Manuela L. Bujorianu,
   "Safe Dynamic Programming", arXiv:2109.03307 (arXiv:2109.03307v1),
   https://arxiv.org/abs/2109.03307. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03307.CountableBellman
public import Papers.arxiv_2109_03307.StoppingSafety
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Infinite-Carrier Counterexamples for Lemmas 1–3 and Minimal Safety DP

This module formalizes compiling infinite-state and infinite-action counterexamples showing that
the finite `[Finite X] [Fintype U]` hypotheses in Lemmas 1–3 and `minSafetyFun_bellman` of
Rafal Wisniewski and Manuela L. Bujorianu, *Safe Dynamic Programming* (`arXiv:2109.03307v1`), are
mathematically necessary, under standard Lean axioms:

* `Papers.«arxiv-2109.03307».discrepancy_lemma1_infinite_counterexample`: on `X = Bool, U = ℕ`,
  even with 1-step absorption (`∀ π, IsTransientOn ...`) and bounded nonnegative costs,
  `optimalValue = 0` is unattained by any stationary or pure policy.
* `Papers.«arxiv-2109.03307».discrepancy_lemma2_infinite_counterexample`: on `X = ℕ, U = Unit`,
  even when every policy is transient with summable Green kernel and bounded stage costs,
  the countable Bellman equation admits infinitely many unbounded fixed points
  `V_C(j) = 2 + C 2^{j-1}` (`C > 0`) strictly above `optimalValue = 2`, breaking Lemma 1
  uniqueness and Lemma 2's LP bound.
* `Papers.«arxiv-2109.03307».discrepancy_lemma3_infinite_counterexample`: on `X = ℕ, U = Unit`,
  under transience and summable Green kernel, Lemma 3 part 3 fails for the unbounded initial
  vector `S₀(j) = 4^{j-2}`, showing boundedness of `S₀` in
  `tendsto_safetyIter_countable_of_bounded` is essential.
* `Papers.«arxiv-2109.03307».discrepancy_minSafetyFun_infinite_counterexample`: on `X = Fin 3`,
  `U = ℕ`, even with 1-step absorption for all policies, `minSafetyFun(0) = 0` is unattained.

## Source correspondence

* `\label{Lemma.RLAlgorithms}` — `discrepancy_lemma1_infinite_counterexample`.
* `\label{SupremumValueunction}`, `\label{eq.BellmanEquationcompact}` —
  `discrepancy_lemma2_infinite_counterexample`.
* `\label{Lemma.MatrixSafety}`, `\label{Eq.SafetyAsDynamicSystem}` —
  `discrepancy_lemma3_infinite_counterexample`.
* `\label{Eq.IterativeBellaman0}` — `discrepancy_minSafetyFun_infinite_counterexample`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology

namespace Papers.arxiv_2109_03307

section InfiniteStoppingAndSafetyCounterexamples

private theorem ennreal_hasSum_toReal_sc {α : Type*} {f : α → ℝ≥0∞} (hf : ∑' x, f x ≠ ⊤) :
    HasSum (fun x ↦ (f x).toReal) (∑' x, f x).toReal := by
  have hnt : ∀ x, f x ≠ ⊤ := ne_top_of_tsum_ne_top hf
  let g : α → NNReal := fun x ↦ (f x).toNNReal
  have hg_eq : f = fun x ↦ (g x : ℝ≥0∞) := funext fun x ↦ (ENNReal.coe_toNNReal (hnt x)).symm
  have hs : Summable g := ENNReal.tsum_coe_ne_top_iff_summable.1 (hg_eq ▸ hf)
  rw [hg_eq, ← ENNReal.coe_tsum hs, ENNReal.coe_toReal]
  simpa [g] using NNReal.hasSum_coe.2 hs.hasSum

/-! ### Counterexample 1: Infinite Actions Break Policy Attainment in Lemma 1 -/

/-- **Infinite-action Lemma 1 counterexample** (`\label{Lemma.RLAlgorithms}`):
on `X = Bool, U = ℕ` with target `E = {true}`, 1-step absorption (`P_c _ _ = PMF.pure true`),
and bounded nonnegative costs `ρ u false = 1 / (u + 1)`, every policy is transient on `Eᶜ`,
`optimalValue P_c ρ E false = 0`, yet `0 < stoppedCost P_c ρ E π false` for every policy `π`,
so no policy attains the optimal value. -/
theorem discrepancy_lemma1_infinite_counterexample :
    ∃ (P_c : Bool → ℕ → PMF Bool) (ρ : ℕ → Bool → ℝ),
      let E : Set Bool := {true}; let H := Eᶜ
      (∀ u x, 0 ≤ ρ u x) ∧ (∀ u, ∀ e ∈ E, ρ u e = 0) ∧
      (∀ π : Policy Bool ℕ, IsTransientOn (inducedTransition P_c π) H) ∧
      optimalValue P_c ρ E false = 0 ∧
      (∀ π : Policy Bool ℕ, stoppedCost P_c ρ E π false ≠ optimalValue P_c ρ E false) := by
  classical
  let P_c : Bool → ℕ → PMF Bool := fun _ _ ↦ PMF.pure true
  let ρ : ℕ → Bool → ℝ := fun u x ↦ if x then 0 else 1 / ((u : ℝ) + 1)
  let E : Set Bool := {true}; let H := Eᶜ
  have hP_eq : ∀ (π : Policy Bool ℕ) (y : Bool), inducedTransition P_c π y = PMF.pure true :=
    fun π y ↦ by ext z; rw [inducedTransition_apply]; simp [P_c]
  have hnull_succ : ∀ (π : Policy Bool ℕ) (x : Bool) (t : ℕ),
      chainPointLaw (inducedTransition P_c π) x {w | w (t + 1) = false} = 0 := fun π x t ↦ by
    rw [chainPointLaw_def, ← Set.univ_inter {w : ℕ → Bool | w (t + 1) = false},
      chainLaw_inter_eval_succ (Measure.dirac x) _ (t := t) MeasurableSet.univ false]
    refine tsum_eq_zero_iff.2 fun y ↦ ?_
    rw [hP_eq π y, PMF.pure_apply]; simp
  have hTrans : ∀ π : Policy Bool ℕ, IsTransientOn (inducedTransition P_c π) H := fun π ↦ by
    rw [isTransientOn_iff]; intro x _
    have hsub : {w : ℕ → Bool | ∃ᶠ t in atTop, w t ∈ H} ⊆
        ⋃ t : ℕ, {w : ℕ → Bool | w (t + 1) = false} := by
      intro w hw
      obtain ⟨t, ht1, htH⟩ := Filter.Frequently.forall_exists_of_atTop hw 1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht1
      have hm : w (m + 1) = false := by
        cases h : w (m + 1) <;> [rfl; exact False.elim (htH (by simp [E, Nat.add_comm, h]))]
      exact Set.mem_iUnion.2 ⟨m, hm⟩
    exact measure_mono_null hsub (measure_iUnion_null fun t ↦ hnull_succ π x t)
  have hρ_nn : ∀ u x, 0 ≤ ρ u x := fun u x ↦ by
    dsimp only [ρ]; cases x <;> [positivity; norm_num]
  have hρ_bd : ∃ C : ℝ, ∀ u x, |ρ u x| ≤ C := ⟨1, fun u x ↦ by
    dsimp only [ρ]; cases x
    · simp only [Bool.false_eq_true, ↓reduceIte,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (u + 1))]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) u]) (by positivity)
    · norm_num⟩
  have hρE : ∀ u, ∀ e ∈ E, ρ u e = 0 := fun u e he ↦ by
    have : e = true := by simpa [E] using he
    subst this; simp [ρ]
  have hcost : ∀ π : Policy Bool ℕ,
      stoppedCost P_c ρ E π false = ∑' u : ℕ, (π false u).toReal * (1 / ((u : ℝ) + 1)) := fun π ↦ by
    have hsum_lt : ∀ i : ↥Eᶜ, Summable fun t : ℕ ↦
        (chainPointLaw (inducedTransition P_c π) i.1).real
          {w | (t : WithTop ℕ) < firstHitTime E w} := by
      intro i
      refine summable_of_ne_finset_zero (s := {0}) fun t ht ↦ ?_
      have ht0 : t ≠ 0 := Finset.mem_singleton.not.1 ht
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
      have hsub : {w : ℕ → Bool | ((m.succ : ℕ) : WithTop ℕ) < firstHitTime E w} ⊆
          {w : ℕ → Bool | w 1 = false} := fun w hw ↦ by
        have hnot : w 1 ∉ E := lt_firstHitTime_iff.1 hw 1 (by omega)
        change w 1 = false
        cases h1 : w 1 <;> [rfl; exact False.elim (hnot (by simp [E, h1]))]
      have hm0 : chainPointLaw (inducedTransition P_c π) i.1
          {w | ((m.succ : ℕ) : WithTop ℕ) < firstHitTime E w} = 0 :=
        measure_mono_null hsub (hnull_succ π i.1 0)
      rw [measureReal_def, show {w : ℕ → Bool | (m.succ : WithTop ℕ) < firstHitTime E w} =
        {w | ((m.succ : ℕ) : WithTop ℕ) < firstHitTime E w} from rfl, hm0, ENNReal.toReal_zero]
    let f₀ : ↥Eᶜ := ⟨false, by simp [E]⟩
    have hf₀_uniq : ∀ j : ↥Eᶜ, j = f₀ := fun j ↦ by
      cases hj : j.1
      · exact Subtype.ext hj
      · exact False.elim (j.2 (by simp [E, hj]))
    have hst := stoppedCost_eq_tsum_mdpGreenKernel_of_summable_prob_lt P_c hρ_bd hρE π hsum_lt f₀
    have hG : mdpGreenKernel P_c Eᶜ π f₀ f₀ = 1 := by
      rw [mdpGreenKernel_def, greenKernel_def]
      rw [tsum_eq_single 0 fun t ht ↦ ?_]
      · rw [tabooKernelPow_zero]; simp
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
        rw [tabooKernelPow_succ_right]
        exact (tsum_congr fun m ↦ by rw [hP_eq π m.1, PMF.pure_apply]; simp).trans tsum_zero
    rw [tsum_eq_single f₀ fun j hj ↦ False.elim (hj (hf₀_uniq j)), hG, one_mul,
      stageCostKernel_apply] at hst
    exact hst.trans (tsum_congr fun u ↦ by simp [f₀, ρ])
  have hpos : ∀ π : Policy Bool ℕ, 0 < stoppedCost P_c ρ E π false := fun π ↦ by
    rw [hcost π]
    have hsum1 : ∑' u : ℕ, policyMatrix π false u = 1 := sum_policyMatrix_row_tsum π false
    have hex : ∃ u₀ : ℕ, 0 < (π false u₀).toReal := by
      by_contra hno
      push Not at hno
      have h0 : ∀ u : ℕ, policyMatrix π false u = 0 := fun u ↦
        le_antisymm (by simpa [policyMatrix_apply] using hno u) (policyMatrix_nonneg π false u)
      have hz : ∑' u : ℕ, policyMatrix π false u = 0 := by
        rw [tsum_congr h0, tsum_zero]
      linarith
    obtain ⟨u₀, hu₀⟩ := hex
    have hsumm : Summable fun u : ℕ ↦ (π false u).toReal * (1 / ((u : ℝ) + 1)) := by
      have hdom : Summable fun u : ℕ ↦ policyMatrix π false u := summable_policyMatrix_row π false
      refine hdom.of_nonneg_of_le (fun u ↦ mul_nonneg ENNReal.toReal_nonneg (by positivity))
        fun u ↦ ?_
      rw [policyMatrix_apply]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg
        (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) u]) (by positivity))
    have hle : (π false u₀).toReal * (1 / ((u₀ : ℝ) + 1)) ≤
        ∑' u : ℕ, (π false u).toReal * (1 / ((u : ℝ) + 1)) :=
      hsumm.le_tsum u₀ fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (by positivity)
    exact lt_of_lt_of_le (mul_pos hu₀ (by positivity)) hle
  have hopt : optimalValue P_c ρ E false = 0 := by
    have hnn : ∀ π : Policy Bool ℕ, 0 ≤ stoppedCost P_c ρ E π false := fun π ↦ (hpos π).le
    have hpure : ∀ n : ℕ, stoppedCost P_c ρ E (purePolicy (fun _ ↦ n)) false =
        1 / ((n : ℝ) + 1) := fun n ↦ by
      rw [hcost]
      rw [tsum_eq_single n fun u hu ↦ by simp [purePolicy_apply, PMF.pure_apply, hu]]
      simp [purePolicy_apply, PMF.pure_apply]
    have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hge : 0 ≤ optimalValue P_c ρ E false := by
      rw [optimalValue_def]; exact le_ciInf hnn
    have hle : optimalValue P_c ρ E false ≤ 0 := by
      refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
      rw [← hpure n, optimalValue_def]
      exact ciInf_le ⟨0, by rintro _ ⟨π, rfl⟩; exact hnn π⟩ (purePolicy (fun _ ↦ n))
    exact le_antisymm hle hge
  refine ⟨P_c, ρ, hρ_nn, hρE, hTrans, hopt, fun π heq ↦ ?_⟩
  linarith [hpos π]

/-! ### Counterexample 2: Infinite States Break Bellman Uniqueness & LP Bound in Lemmas 1–2 -/

private def natHalfLadderPMF (n : ℕ) : PMF ℕ :=
  ⟨fun y ↦ (if y = n + 2 then ENNReal.ofReal (1 / 2) else 0) +
      if y = 0 then ENNReal.ofReal (1 / 2) else 0, by
    have h1 : HasSum (fun y : ℕ ↦ if y = n + 2 then ENNReal.ofReal (1 / 2) else 0)
        (ENNReal.ofReal (1 / 2)) := hasSum_ite_eq _ _
    have h2 : HasSum (fun y : ℕ ↦ if y = 0 then ENNReal.ofReal (1 / 2) else 0)
        (ENNReal.ofReal (1 / 2)) := hasSum_ite_eq _ _
    have hone : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    exact hone ▸ h1.add h2⟩

private lemma natHalfLadderPMF_succ (n : ℕ) :
    natHalfLadderPMF n (n + 2) = ENNReal.ofReal (1 / 2) := by
  dsimp only [natHalfLadderPMF, DFunLike.coe]; simp

private lemma natHalfLadderPMF_zero (n : ℕ) :
    natHalfLadderPMF n 0 = ENNReal.ofReal (1 / 2) := by
  dsimp only [natHalfLadderPMF, DFunLike.coe]; simp

private lemma natHalfLadderPMF_eq_zero {n y : ℕ} (hy1 : y ≠ n + 2) (hy2 : y ≠ 0) :
    natHalfLadderPMF n y = 0 := by
  dsimp only [natHalfLadderPMF, DFunLike.coe]; simp [hy1, hy2]

private lemma natHalfLadder_tabooKernelPow (P : ℕ → PMF ℕ)
    (hstep : ∀ n : ℕ, P (n + 1) = natHalfLadderPMF n) :
    let E : Set ℕ := {0}
    ∀ (t a : ℕ) (j : ↥Eᶜ),
      tabooKernelPow P Eᶜ t ⟨a + 1, by simp [E]⟩ j =
        if j.1 = a + 1 + t then (1 / 2 : ℝ) ^ t else 0 := by
  intro E t
  induction t with
  | zero =>
    intro a j
    rw [tabooKernelPow_zero]
    by_cases hja : j.1 = a + 1
    · have hj : (⟨a + 1, by simp [E]⟩ : ↥Eᶜ) = j := Subtype.ext hja.symm
      subst hj; simp
    · have hj : (⟨a + 1, by simp [E]⟩ : ↥Eᶜ) ≠ j := fun h ↦ hja (congrArg Subtype.val h).symm
      simp [hj, hja]
  | succ t ih =>
    intro a j
    rw [tabooKernelPow_succ_left]
    have hsingle : ∀ m : ↥Eᶜ, m ≠ ⟨a + 2, by simp [E]⟩ →
        (P (a + 1) m.1).toReal * tabooKernelPow P Eᶜ t m j = 0 := fun m hm ↦ by
      have hm0 : m.1 ≠ 0 := m.2
      have hma : m.1 ≠ a + 2 := fun h ↦ hm (Subtype.ext h)
      rw [hstep a, natHalfLadderPMF_eq_zero hma hm0, ENNReal.toReal_zero, zero_mul]
    rw [tsum_eq_single ⟨a + 2, by simp [E]⟩ hsingle, hstep a, natHalfLadderPMF_succ,
      ENNReal.toReal_ofReal (by norm_num), ih (a + 1) j]
    by_cases hja : j.1 = a + 1 + (t + 1)
    · have hja' : a + 1 + (t + 1) = a + 1 + 1 + t := by omega
      simp [hja, ← hja', pow_succ']
    · have hja' : j.1 ≠ a + 1 + 1 + t := by omega
      simp [hja, hja']

private lemma nat_ae_stay_absorbing (P : ℕ → PMF ℕ) {S : Set ℕ}
    (habs : ∀ x ∈ S, P x = PMF.pure x) (x : ℕ) :
    ∀ᵐ w ∂chainPointLaw P x, ∀ s t : ℕ, s ≤ t → w s ∈ S → w t ∈ S := by
  rw [ae_all_iff]; intro s; rw [ae_all_iff]; intro t
  by_cases hst : s ≤ t
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hst; clear hst
    have hnull : chainPointLaw P x {w | w s ∈ S ∧ w (s + m) ∉ S} = 0 := by
      induction m with
      | zero => simp
      | succ m ih =>
        let A : Set (ℕ → ℕ) := {w | w s ∈ S}
        have hAm : MeasurableSet[pathFiltration ℕ (s + m)] A :=
          (pathFiltration ℕ).mono (Nat.le_add_right s m) _
            ((adapted_coord ℕ s) (DiscreteMeasurableSpace.forall_measurableSet S))
        have hsub : {w : ℕ → ℕ | w s ∈ S ∧ w (s + (m + 1)) ∉ S} ⊆
            {w | w s ∈ S ∧ w (s + m) ∉ S} ∪
              ⋃ j ∈ Sᶜ, A ∩ {w | w (s + m) ∈ S} ∩ {w | w (s + m + 1) = j} := by
          intro w hw
          by_cases hsm : w (s + m) ∈ S
          · exact Or.inr (Set.mem_biUnion hw.2 ⟨⟨hw.1, hsm⟩, rfl⟩)
          · exact Or.inl ⟨hw.1, hsm⟩
        refine measure_mono_null hsub (measure_union_null ih ?_)
        refine (measure_biUnion_null_iff (Set.to_countable _)).2 fun j hj ↦ ?_
        have hBm : MeasurableSet[pathFiltration ℕ (s + m)] (A ∩ {w | w (s + m) ∈ S}) :=
          hAm.inter ((adapted_coord ℕ (s + m)) (DiscreteMeasurableSpace.forall_measurableSet S))
        rw [chainPointLaw_def, chainLaw_inter_eval_succ _ P hBm j]
        refine tsum_eq_zero_iff.2 fun y ↦ ?_
        by_cases hyS : y ∈ S
        · have hjy : j ≠ y := fun h ↦ hj (h ▸ hyS)
          simp [habs y hyS, PMF.pure_apply, hjy]
        · have hemp : A ∩ {w | w (s + m) ∈ S} ∩ {w | w (s + m) = y} = ∅ := by
            ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false, not_and]; intro h1 h2; exact hyS (h2 ▸ h1.2)
          rw [hemp, measure_empty, zero_mul]
    have hset : {w : ℕ → ℕ | ¬(s ≤ s + m → w s ∈ S → w (s + m) ∈ S)} =
        {w | w s ∈ S ∧ w (s + m) ∉ S} := by
      ext w; simp only [Set.mem_ofPred_eq]; push Not
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.le_add_right s m, h⟩⟩
    exact ae_iff.2 (by rwa [hset])
  · exact Eventually.of_forall fun _ h ↦ False.elim (hst h)

/-- **Infinite-state Lemma 1 / Lemma 2 counterexample** (`\label{eq.BellmanEquationcompact}`,
`\label{SupremumValueunction}`): on `X = ℕ, U = Unit` with absorbing target `E = {0}` and
`P_c (n + 1) _ = (1/2) δ_0 + (1/2) δ_{n+2}`, every policy is transient on `Eᶜ` with summable
Green kernel and bounded stage costs `ρ _ (n + 1) = 1` (`ρ _ 0 = 0`), yielding bounded
`optimalValue P_c ρ E (n + 1) = 2`. Yet for every `C ≥ 0`, `V_C(j) = 2 + C * 2^(j.1 - 1)` solves
both the countable Bellman equation and the countable Laplacian inequality while diverging to `+∞`
and strictly exceeding `optimalValue` when `C > 0`. -/
theorem discrepancy_lemma2_infinite_counterexample :
    ∃ (P_c : ℕ → Unit → PMF ℕ) (ρ : Unit → ℕ → ℝ),
      let E : Set ℕ := {0}; let H := Eᶜ
      (∀ u x, 0 ≤ ρ u x) ∧ (∀ u, ∀ e ∈ E, ρ u e = 0) ∧
      (∀ π : Policy ℕ Unit, IsTransientOn (inducedTransition P_c π) H ∧
        ∀ i : ↥H, Summable (mdpGreenKernel P_c H π i)) ∧
      (∀ j : ↥H, optimalValue P_c ρ E j.1 = 2) ∧
      ∀ C : ℝ, 0 ≤ C →
        let V : ↥H → ℝ := fun j ↦ 2 + C * (2 : ℝ) ^ (j.1 - 1)
        (∀ j : ↥H, V j = ⨅ π : Policy ℕ Unit,
          (stageCostKernel ρ H π j + ∑' m : ↥H, mdpTabooMatrix P_c H π j m * V m)) ∧
        (∀ π : Policy ℕ Unit, ∀ j : ↥H,
          V j - ∑' m : ↥H, mdpTabooMatrix P_c H π j m * V m ≤ stageCostKernel ρ H π j) ∧
        (0 < C → ∀ j : ↥H, optimalValue P_c ρ E j.1 < V j) := by
  classical
  let P_c : ℕ → Unit → PMF ℕ := fun x _ ↦ if x = 0 then PMF.pure 0 else natHalfLadderPMF (x - 1)
  let ρ : Unit → ℕ → ℝ := fun _ x ↦ if x = 0 then 0 else 1
  let E : Set ℕ := {0}; let H := Eᶜ
  have hρ_nn : ∀ u x, 0 ≤ ρ u x := fun _ x ↦ by dsimp only [ρ]; split_ifs <;> norm_num
  have hρ_bd : ∃ C : ℝ, ∀ u x, |ρ u x| ≤ C := ⟨1, fun _ x ↦ by
    dsimp only [ρ]; split_ifs <;> norm_num⟩
  have hρE : ∀ u, ∀ e ∈ E, ρ u e = 0 := fun _ e he ↦ by
    have : e = 0 := by simpa [E] using he
    subst this; simp [ρ]
  have hP0 : ∀ π : Policy ℕ Unit, inducedTransition P_c π 0 = PMF.pure 0 := fun π ↦ by
    have hπ0 : π 0 () = 1 := by simpa [tsum_fintype] using (π 0).tsum_coe
    ext y; rw [inducedTransition_apply, PMF.bind_apply]
    simp [P_c, tsum_fintype, hπ0]
  have hPn : ∀ (π : Policy ℕ Unit) (n : ℕ),
      inducedTransition P_c π (n + 1) = natHalfLadderPMF n := fun π n ↦ by
    have hπn : π (n + 1) () = 1 := by simpa [tsum_fintype] using (π (n + 1)).tsum_coe
    ext y; rw [inducedTransition_apply, PMF.bind_apply]
    simp [P_c, tsum_fintype, hπn]
  have hTab : ∀ (π : Policy ℕ Unit) (t a : ℕ) (j : ↥H),
      tabooKernelPow (inducedTransition P_c π) H t ⟨a + 1, by simp [H, E]⟩ j =
        if j.1 = a + 1 + t then (1 / 2 : ℝ) ^ t else 0 := fun π ↦
    natHalfLadder_tabooKernelPow (inducedTransition P_c π) (hPn π)
  have hprob_lt : ∀ (π : Policy ℕ Unit) (a t : ℕ),
      (chainPointLaw (inducedTransition P_c π) (a + 1)).real
        {w | (t : WithTop ℕ) < firstHitTime E w} = (1 / 2 : ℝ) ^ t := fun π a t ↦ by
    let S : ↥H → Set (ℕ → ℕ) := fun j ↦ {w | (t : WithTop ℕ) < firstHitTime E w ∧ w t = j.1}
    have hdisj : Pairwise (Disjoint on S) := fun _ _ hab ↦
      Set.disjoint_left.2 fun _ h1 h2 ↦ hab (Subtype.ext (h1.2.symm.trans h2.2))
    have hmeas : ∀ j : ↥H, MeasurableSet (S j) := fun j ↦
      ((pathFiltration ℕ).le t _ ((isStoppingTime_firstHitTime E).measurableSet_gt t)).inter
        ((measurableSet_singleton j.1).preimage (measurable_pi_apply t))
    have hun : {w : ℕ → ℕ | (t : WithTop ℕ) < firstHitTime E w} = ⋃ j : ↥H, S j := by
      ext w; simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun h ↦ ⟨⟨w t, lt_firstHitTime_iff.1 h t le_rfl⟩, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
    have hne : ∑' j : ↥H, chainPointLaw (inducedTransition P_c π) (a + 1) (S j) ≠ ⊤ := by
      rw [← measure_iUnion hdisj hmeas]; exact measure_ne_top _ _
    have hhas := ennreal_hasSum_toReal_sc hne
    have hterm : ∀ j : ↥H,
        (chainPointLaw (inducedTransition P_c π) (a + 1) (S j)).toReal =
          tabooKernelPow (inducedTransition P_c π) H t ⟨a + 1, by simp [H, E]⟩ j := fun j ↦ by
      rw [tabooKernelPow_def, measureReal_def]; congr 2; ext w
      simp only [S, Set.mem_ofPred_eq, lt_firstHitTime_iff, H, Set.mem_compl_iff]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ h1 s hs.le, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ ?_, h2⟩⟩
      exact hs.eq_or_lt.elim (fun | rfl => h2.symm ▸ j.2) (h1 s)
    simp_rw [hterm] at hhas
    rw [measureReal_def, hun, measure_iUnion hdisj hmeas, ← hhas.tsum_eq]
    simp_rw [hTab π t a]
    rw [tsum_eq_single ⟨a + 1 + t, by simp [H, E]⟩ fun j hj ↦
      ite_eq_right (fun h ↦ hj (Subtype.ext h))]
    simp
  have hTrans : ∀ π : Policy ℕ Unit, IsTransientOn (inducedTransition P_c π) H ∧
      ∀ i : ↥H, Summable (mdpGreenKernel P_c H π i) := fun π ↦ by
    have hsum_lt : ∀ i : ↥H, Summable fun t : ℕ ↦
        (chainPointLaw (inducedTransition P_c π) i.1).real
          {w | (t : WithTop ℕ) < firstHitTime E w} := fun i ↦ by
      have hi0 : i.1 ≠ 0 := i.2
      obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      have heq : (fun t : ℕ ↦ (chainPointLaw (inducedTransition P_c π) i.1).real
          {w | (t : WithTop ℕ) < firstHitTime E w}) = fun t ↦ (1 / 2 : ℝ) ^ t :=
        funext fun t ↦ by rw [ha, hprob_lt π a t]
      rw [heq]
      exact summable_geometric_two
    have hTT : IsTabooTransientOn (inducedTransition P_c π) H := by
      rw [isTabooTransientOn_iff]; intro x hx
      have hlim : Tendsto (fun t : ℕ ↦ (chainPointLaw (inducedTransition P_c π) x).real
          {w | (t : WithTop ℕ) < firstHitTime E w}) atTop (𝓝 0) :=
        (hsum_lt ⟨x, hx⟩).tendsto_atTop_zero
      have hle : ∀ t : ℕ, (chainPointLaw (inducedTransition P_c π) x).real
          {w | ∀ s : ℕ, w s ∈ H} ≤ (chainPointLaw (inducedTransition P_c π) x).real
          {w | (t : WithTop ℕ) < firstHitTime E w} := fun t ↦
        measureReal_mono fun w hw ↦ lt_firstHitTime_iff.2 fun s _ ↦ hw s
      have h0 : (chainPointLaw (inducedTransition P_c π) x).real {w | ∀ s : ℕ, w s ∈ H} = 0 :=
        le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hle)) measureReal_nonneg
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0
    refine ⟨?_, fun i ↦ (summable_mdpGreenKernel_iff_summable_prob_lt_firstHitTime
        P_c π hTT i).2 (hsum_lt i)⟩
    rw [isTransientOn_iff]; intro x _
    have hae := nat_ae_stay_absorbing (inducedTransition P_c π) (S := E)
      (fun e he ↦ by rw [Set.mem_singleton_iff.1 he, hP0 π]) x
    have hsub : {w : ℕ → ℕ | ∃ᶠ t in atTop, w t ∈ H} ⊆
        {w | ∃ s : ℕ, (∀ t ≥ s, w t ∈ H)} ∪ {w | ∃ s t : ℕ, s ≤ t ∧ w s ∈ E ∧ w t ∉ E} := by
      intro w hw
      by_cases hstay : ∀ s t : ℕ, s ≤ t → w s ∈ E → w t ∈ E
      · by_cases hs0 : ∃ s : ℕ, w s ∈ E
        · obtain ⟨s, hs⟩ := hs0
          obtain ⟨t, hts, htH⟩ := Filter.Frequently.forall_exists_of_atTop hw s
          exact False.elim (htH (hstay s t hts hs))
        · exact Or.inl ⟨0, fun t _ htE ↦ hs0 ⟨t, htE⟩⟩
      · right; push Not at hstay; exact hstay
    have hstay_null : chainPointLaw (inducedTransition P_c π) x
        {w | ∃ s : ℕ, ∀ t ≥ s, w t ∈ H} = 0 := by
      have hun_sub : {w : ℕ → ℕ | ∃ s : ℕ, ∀ t ≥ s, w t ∈ H} ⊆
          ⋃ s : ℕ, ⋃ j : ↥H, {w | w s = j.1} ∩ {w | pathShift s w ∈ {u | ∀ t : ℕ, u t ∈ H}} := by
        rintro w ⟨s, hs⟩
        refine Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨⟨w s, hs s le_rfl⟩, rfl, ?_⟩⟩
        intro t; rw [pathShift_apply]; exact hs (t + s) (Nat.le_add_left s t)
      refine measure_mono_null hun_sub (measure_iUnion_null fun s ↦ measure_iUnion_null fun j ↦ ?_)
      have hBm : MeasurableSet {u : ℕ → ℕ | ∀ t : ℕ, u t ∈ H} := by
        rw [show {u : ℕ → ℕ | ∀ t : ℕ, u t ∈ H} = ⋂ t : ℕ, (fun f : ℕ → ℕ ↦ f t) ⁻¹' H by
          ext u; simp]
        exact MeasurableSet.iInter fun t ↦
          (DiscreteMeasurableSpace.forall_measurableSet H).preimage (measurable_pi_apply t)
      change chainPointLaw (inducedTransition P_c π) x
        ((fun (t : ℕ) (ω : ℕ → ℕ) ↦ ω t) s ⁻¹' {j.1} ∩
          {w | pathShift s w ∈ {u | ∀ t : ℕ, u t ∈ H}}) = 0
      rw [chainPointLaw_inter_shift_pow (inducedTransition P_c π) x j.1
        ((adapted_coord ℕ s) (measurableSet_singleton j.1)) (fun _ h ↦ h) hBm,
        (isTabooTransientOn_iff _ _).1 hTT j.1 j.2, mul_zero]
    have hcomp : {w : ℕ → ℕ | ∃ s t : ℕ, s ≤ t ∧ w s ∈ E ∧ w t ∉ E} =
        {w | ¬∀ s t : ℕ, s ≤ t → w s ∈ E → w t ∈ E} := by
      ext w; simp [not_imp]
    exact measure_mono_null hsub (measure_union_null hstay_null (hcomp ▸ ae_iff.1 hae))
  have hG : ∀ (π : Policy ℕ Unit) (a b : ℕ),
      mdpGreenKernel P_c H π ⟨a + 1, by simp [H, E]⟩ ⟨b + 1, by simp [H, E]⟩ =
        if a ≤ b then (1 / 2 : ℝ) ^ (b - a) else 0 := fun π a b ↦ by
    rw [mdpGreenKernel_def, greenKernel_def]
    simp_rw [hTab π _ a ⟨b + 1, by simp [H, E]⟩]
    by_cases hab : a ≤ b
    · rw [ite_eq_left hab, tsum_eq_single (b - a) fun t ht ↦ ?_]
      · have heq : b + 1 = a + 1 + (b - a) := by omega
        simp [heq]
      · have hne : b + 1 ≠ a + 1 + t := by omega
        simp [hne]
    · rw [ite_eq_right hab]
      refine (tsum_congr fun t ↦ ?_).trans tsum_zero
      have hne : b + 1 ≠ a + 1 + t := by omega
      simp [hne]
  have hopt_val : ∀ (π : Policy ℕ Unit) (j : ↥H), stoppedCost P_c ρ E π j.1 = 2 := fun π j ↦ by
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero j.2
    have hj : j = ⟨a + 1, by simp [H, E]⟩ := Subtype.ext ha
    subst hj
    have hsum_lt : ∀ i : ↥H, Summable fun t : ℕ ↦
        (chainPointLaw (inducedTransition P_c π) i.1).real
          {w | (t : WithTop ℕ) < firstHitTime E w} := fun i ↦
      (summable_mdpGreenKernel_iff_summable_prob_lt_firstHitTime P_c π
        (hTrans π).1.isTabooTransientOn i).1 ((hTrans π).2 i)
    rw [stoppedCost_eq_tsum_mdpGreenKernel_of_summable_prob_lt P_c hρ_bd hρE π hsum_lt]
    let e : ℕ ≃ ↥H := ⟨fun b ↦ ⟨b + 1, by simp [H, E]⟩, fun y ↦ y.1 - 1,
      fun b ↦ by simp, fun ⟨y, hy⟩ ↦ Subtype.ext (by
        dsimp only
        have hy0 : y ≠ 0 := by simpa [H, E] using hy
        omega)⟩
    rw [← e.tsum_eq (fun m ↦ mdpGreenKernel P_c H π ⟨a + 1, by simp [H, E]⟩ m *
      stageCostKernel ρ H π m)]
    have hterm : ∀ b : ℕ, mdpGreenKernel P_c H π ⟨a + 1, by simp [H, E]⟩ (e b) *
        stageCostKernel ρ H π (e b) = if a ≤ b then (1 / 2 : ℝ) ^ (b - a) else 0 := fun b ↦ by
      have hR : stageCostKernel ρ H π (e b) = 1 := by
        rw [stageCostKernel_apply, tsum_fintype]
        have hπ1 : (π (b + 1) ()).toReal = 1 := by
          simpa [policyMatrix_apply] using sum_policyMatrix_row π (b + 1)
        simp [e, hπ1, ρ]
      simp only [e, Equiv.coe_fn_mk] at hR ⊢
      rw [hG π a b, hR, mul_one]
    rw [tsum_congr hterm]
    let g : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    have hsplit : ∑' b : ℕ, (if a ≤ b then (1 / 2 : ℝ) ^ (b - a) else 0) = ∑' k : ℕ, g k := by
      have hsum_g : Summable g := summable_geometric_two
      have hshift : (fun b : ℕ ↦ if a ≤ b then (1 / 2 : ℝ) ^ (b - a) else 0) =
          Function.extend (fun k : ℕ ↦ a + k) g 0 := by
        ext b
        by_cases hab : a ≤ b
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
          have hk : Function.extend (fun k : ℕ ↦ a + k) g 0 (a + k) = g k :=
            (add_right_injective a).extend_apply g 0 k
          rw [ite_eq_left hab, hk]; simp [g]
        · have hnotin : b ∉ Set.range (fun k : ℕ ↦ a + k) := by
            rintro ⟨k, rfl⟩; exact hab (Nat.le_add_right a k)
          rw [ite_eq_right hab, Function.extend_apply' _ _ _ hnotin]; rfl
      rw [hshift, tsum_extend_zero (add_right_injective a)]
    rw [hsplit]; exact tsum_geometric_two
  have hopt : ∀ j : ↥H, optimalValue P_c ρ E j.1 = 2 := fun j ↦ by
    rw [optimalValue_def]
    simp_rw [hopt_val _ j]
    exact ciInf_const
  refine ⟨P_c, ρ, hρ_nn, hρE, hTrans, hopt, fun C hC0 ↦ ?_⟩
  let V : ↥H → ℝ := fun j ↦ 2 + C * (2 : ℝ) ^ (j.1 - 1)
  have hBell_eval : ∀ (π : Policy ℕ Unit) (j : ↥H),
      stageCostKernel ρ H π j + ∑' m : ↥H, mdpTabooMatrix P_c H π j m * V m = V j := fun π j ↦ by
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero j.2
    have hj : j = ⟨a + 1, by simp [H, E]⟩ := Subtype.ext ha
    subst hj
    have hπ1 : (π (a + 1) ()).toReal = 1 := by
      simpa [policyMatrix_apply] using sum_policyMatrix_row π (a + 1)
    have hR : stageCostKernel ρ H π ⟨a + 1, by simp [H, E]⟩ = 1 := by
      rw [stageCostKernel_apply, tsum_fintype]; simp [hπ1, ρ]
    have hQ : (∑' m : ↥H, mdpTabooMatrix P_c H π ⟨a + 1, by simp [H, E]⟩ m * V m) =
        (1 / 2 : ℝ) * V ⟨a + 2, by simp [H, E]⟩ := by
      rw [tsum_eq_single ⟨a + 2, by simp [H, E]⟩ fun m hm ↦ ?_]
      · rw [mdpTabooMatrix_apply, hPn π a, natHalfLadderPMF_succ,
          ENNReal.toReal_ofReal (by norm_num)]
      · have hma : m.1 ≠ a + 2 := fun h ↦ hm (Subtype.ext h)
        rw [mdpTabooMatrix_apply, hPn π a, natHalfLadderPMF_eq_zero hma m.2,
          ENNReal.toReal_zero, zero_mul]
    rw [hR, hQ]
    dsimp only [V]
    simp only [Nat.add_sub_cancel, show a + 2 - 1 = a + 1 by omega, pow_succ']
    ring
  refine ⟨fun j ↦ ?_, fun π j ↦ ?_, fun hCpos j ↦ ?_⟩
  · exact ((iInf_congr fun π ↦ hBell_eval π j).trans ciInf_const).symm
  · linarith [hBell_eval π j]
  · rw [hopt j]; dsimp only [V]
    linarith [mul_pos hCpos (pow_pos (by norm_num : (0 : ℝ) < 2) (j.1 - 1))]

/-! ### Counterexample 3: Unbounded Initial Vector Breaks Countable Lemma 3 Part 3 -/

private def natBranchPMF (n : ℕ) : PMF ℕ :=
  ⟨fun y ↦ (if y = n + 3 then ENNReal.ofReal (1 / 2) else 0) +
      (if y = 0 then ENNReal.ofReal (1 / 4) else 0) +
      if y = 1 then ENNReal.ofReal (1 / 4) else 0, by
    have h1 : HasSum (fun y : ℕ ↦ if y = n + 3 then ENNReal.ofReal (1 / 2) else 0)
        (ENNReal.ofReal (1 / 2)) := hasSum_ite_eq _ _
    have h2 : HasSum (fun y : ℕ ↦ if y = 0 then ENNReal.ofReal (1 / 4) else 0)
        (ENNReal.ofReal (1 / 4)) := hasSum_ite_eq _ _
    have h3 : HasSum (fun y : ℕ ↦ if y = 1 then ENNReal.ofReal (1 / 4) else 0)
        (ENNReal.ofReal (1 / 4)) := hasSum_ite_eq _ _
    have hone : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 4) +
        ENNReal.ofReal (1 / 4) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    exact hone ▸ (h1.add h2).add h3⟩

private lemma natBranchPMF_succ (n : ℕ) :
    natBranchPMF n (n + 3) = ENNReal.ofReal (1 / 2) := by
  dsimp only [natBranchPMF, DFunLike.coe]; simp

private lemma natBranchPMF_zero (n : ℕ) :
    natBranchPMF n 0 = ENNReal.ofReal (1 / 4) := by
  dsimp only [natBranchPMF, DFunLike.coe]; simp

private lemma natBranchPMF_eq_zero {n y : ℕ} (hy1 : y ≠ n + 3) (hy2 : y ≠ 0) (hy3 : y ≠ 1) :
    natBranchPMF n y = 0 := by
  dsimp only [natBranchPMF, DFunLike.coe]; simp [hy1, hy2, hy3]

private lemma natBranch_tabooKernelPow (P : ℕ → PMF ℕ)
    (hstep : ∀ n : ℕ, P (n + 2) = natBranchPMF n) :
    let U_forb : Set ℕ := {0}; let E : Set ℕ := {1}; let H := (U_forb ∪ E)ᶜ
    ∀ (t a : ℕ) (j : ↥H),
      tabooKernelPow P H t ⟨a + 2, by simp [H, U_forb, E]⟩ j =
        if j.1 = a + 2 + t then (1 / 2 : ℝ) ^ t else 0 := by
  intro U_forb E H t
  induction t with
  | zero =>
    intro a j
    rw [tabooKernelPow_zero]
    by_cases hja : j.1 = a + 2
    · have hj : (⟨a + 2, by simp [H, U_forb, E]⟩ : ↥H) = j := Subtype.ext hja.symm
      subst hj; simp
    · have hj : (⟨a + 2, by simp [H, U_forb, E]⟩ : ↥H) ≠ j :=
        fun h ↦ hja (congrArg Subtype.val h).symm
      simp [hj, hja]
  | succ t ih =>
    intro a j
    rw [tabooKernelPow_succ_left]
    have hsingle : ∀ m : ↥H, m ≠ ⟨a + 3, by simp [H, U_forb, E]⟩ →
        (P (a + 2) m.1).toReal * tabooKernelPow P H t m j = 0 := fun m hm ↦ by
      have hm_mem := m.2
      simp only [H, U_forb, E, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff,
        not_or] at hm_mem
      have hma : m.1 ≠ a + 3 := fun h ↦ hm (Subtype.ext h)
      rw [hstep a, natBranchPMF_eq_zero hma hm_mem.1 hm_mem.2, ENNReal.toReal_zero, zero_mul]
    rw [tsum_eq_single ⟨a + 3, by simp [H, U_forb, E]⟩ hsingle, hstep a, natBranchPMF_succ,
      ENNReal.toReal_ofReal (by norm_num), ih (a + 1) j]
    by_cases hja : j.1 = a + 2 + (t + 1)
    · have hja' : a + 2 + (t + 1) = a + 1 + 2 + t := by omega
      simp [hja, ← hja', pow_succ']
    · have hja' : j.1 ≠ a + 1 + 2 + t := by omega
      simp [hja, hja']

/-- **Infinite-state Lemma 3 counterexample** (`\label{Lemma.MatrixSafety}`):
on `X = ℕ, U = Unit` with `U_forb = {0}`, `E = {1}`, `H = (U_forb ∪ E)ᶜ = {2, 3, …}`, and
`P_c (n + 2) _ = (1/4) δ_0 + (1/4) δ_1 + (1/2) δ_{n+3}`, the unique policy is transient on `H`
with summable Green kernel and `safetyFun P_c U_forb E π 2 = 1 / 2`, yet iteration of
`safetyStepCountable` from the unbounded initial vector `S₀(j) = 4^(j.1 - 2)` satisfies
`(safetyStepCountable P_c U_forb E π)^[m] S₀ ⟨2, _⟩ ≥ 2^m → +∞`, demonstrating that uniform
boundedness of `S₀` in `tendsto_safetyIter_countable_of_bounded` is necessary. -/
theorem discrepancy_lemma3_infinite_counterexample :
    ∃ (P_c : ℕ → Unit → PMF ℕ) (π : Policy ℕ Unit),
      let U_forb : Set ℕ := {0}; let E : Set ℕ := {1}; let H := (U_forb ∪ E)ᶜ
      let s₂ : ↥H := ⟨2, by simp [H, U_forb, E]⟩
      let S₀ : ↥H → ℝ := fun j ↦ (4 : ℝ) ^ (j.1 - 2)
      Disjoint U_forb E ∧ IsTransientOn (inducedTransition P_c π) H ∧
      Summable (mdpGreenKernel P_c H π s₂) ∧
      safetyFun P_c U_forb E π 2 = 1 / 2 ∧
      (∀ m : ℕ, (2 : ℝ) ^ m ≤ (safetyStepCountable P_c U_forb E π)^[m] S₀ s₂) ∧
      Tendsto (fun m ↦ (safetyStepCountable P_c U_forb E π)^[m] S₀ s₂) atTop atTop := by
  classical
  let P_c : ℕ → Unit → PMF ℕ := fun x _ ↦ if x ≤ 1 then PMF.pure x else natBranchPMF (x - 2)
  let π : Policy ℕ Unit := purePolicy (fun _ ↦ ())
  let U_forb : Set ℕ := {0}; let E : Set ℕ := {1}; let H := (U_forb ∪ E)ᶜ
  let s₂ : ↥H := ⟨2, by simp [H, U_forb, E]⟩
  let S₀ : ↥H → ℝ := fun j ↦ (4 : ℝ) ^ (j.1 - 2)
  have hUE : Disjoint U_forb E := by simp [U_forb, E]
  have hP01 : ∀ x ∈ U_forb ∪ E, inducedTransition P_c π x = PMF.pure x := fun x hx ↦ by
    have hxle : x ≤ 1 := by
      rcases hx with hx | hx <;> simp only [U_forb, E, Set.mem_singleton_iff] at hx <;> omega
    dsimp only [π]; rw [inducedTransition_purePolicy]; simp [P_c, hxle]
  have hPn : ∀ n : ℕ, inducedTransition P_c π (n + 2) = natBranchPMF n := fun n ↦ by
    dsimp only [π]; rw [inducedTransition_purePolicy]; simp [P_c]
  have hTab : ∀ (t a : ℕ) (j : ↥H),
      tabooKernelPow (inducedTransition P_c π) H t ⟨a + 2, by simp [H, U_forb, E]⟩ j =
        if j.1 = a + 2 + t then (1 / 2 : ℝ) ^ t else 0 :=
    natBranch_tabooKernelPow (inducedTransition P_c π) hPn
  have hprob_lt : ∀ (a t : ℕ),
      (chainPointLaw (inducedTransition P_c π) (a + 2)).real
        {w | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w} = (1 / 2 : ℝ) ^ t := fun a t ↦ by
    let S : ↥H → Set (ℕ → ℕ) :=
      fun j ↦ {w | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w ∧ w t = j.1}
    have hdisj : Pairwise (Disjoint on S) := fun _ _ hab ↦
      Set.disjoint_left.2 fun _ h1 h2 ↦ hab (Subtype.ext (h1.2.symm.trans h2.2))
    have hmeas : ∀ j : ↥H, MeasurableSet (S j) := fun j ↦
      ((pathFiltration ℕ).le t _ ((isStoppingTime_firstHitTime _).measurableSet_gt t)).inter
        ((measurableSet_singleton j.1).preimage (measurable_pi_apply t))
    have hun : {w : ℕ → ℕ | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w} = ⋃ j : ↥H, S j := by
      ext w; simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun h ↦ ⟨⟨w t, lt_firstHitTime_iff.1 h t le_rfl⟩, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
    have hne : ∑' j : ↥H, chainPointLaw (inducedTransition P_c π) (a + 2) (S j) ≠ ⊤ := by
      rw [← measure_iUnion hdisj hmeas]; exact measure_ne_top _ _
    have hhas := ennreal_hasSum_toReal_sc hne
    have hterm : ∀ j : ↥H,
        (chainPointLaw (inducedTransition P_c π) (a + 2) (S j)).toReal =
          tabooKernelPow (inducedTransition P_c π) H t ⟨a + 2, by simp [H, U_forb, E]⟩ j :=
      fun j ↦ by
        rw [tabooKernelPow_def, measureReal_def]; congr 2; ext w
        simp only [S, Set.mem_ofPred_eq, lt_firstHitTime_iff, H, Set.mem_compl_iff]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ h1 s hs.le, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ ?_, h2⟩⟩
        exact hs.eq_or_lt.elim (fun | rfl => h2.symm ▸ j.2) (h1 s)
    simp_rw [hterm] at hhas
    rw [measureReal_def, hun, measure_iUnion hdisj hmeas, ← hhas.tsum_eq]
    simp_rw [hTab t a]
    rw [tsum_eq_single ⟨a + 2 + t, by
        simp only [H, U_forb, E, Set.mem_compl_iff, Set.mem_union,
          Set.mem_singleton_iff, not_or]; omega⟩
      fun j hj ↦ ite_eq_right (fun h ↦ hj (Subtype.ext h))]
    simp
  have hsum_lt : ∀ i : ↥H, Summable fun t : ℕ ↦
      (chainPointLaw (inducedTransition P_c π) i.1).real
        {w | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w} := fun i ↦ by
    have hi_ge : 2 ≤ i.1 := by
      have hi := i.2
      simp only [H, U_forb, E, Set.mem_compl_iff, Set.mem_union,
        Set.mem_singleton_iff, not_or] at hi
      omega
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' hi_ge
    have heq : (fun t : ℕ ↦ (chainPointLaw (inducedTransition P_c π) i.1).real
        {w | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w}) = fun t ↦ (1 / 2 : ℝ) ^ t :=
      funext fun t ↦ by rw [ha, hprob_lt a t]
    rw [heq]; exact summable_geometric_two
  have hTT : IsTabooTransientOn (inducedTransition P_c π) H := by
    rw [isTabooTransientOn_iff]; intro x hx
    have hlim : Tendsto (fun t : ℕ ↦ (chainPointLaw (inducedTransition P_c π) x).real
        {w | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w}) atTop (𝓝 0) :=
      (hsum_lt ⟨x, hx⟩).tendsto_atTop_zero
    have hle : ∀ t : ℕ, (chainPointLaw (inducedTransition P_c π) x).real
        {w | ∀ s : ℕ, w s ∈ H} ≤ (chainPointLaw (inducedTransition P_c π) x).real
        {w | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w} := fun t ↦
      measureReal_mono fun w hw ↦ lt_firstHitTime_iff.2 fun s _ ↦ hw s
    have h0 : (chainPointLaw (inducedTransition P_c π) x).real {w | ∀ s : ℕ, w s ∈ H} = 0 :=
      le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hle)) measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0
  have hTrans : IsTransientOn (inducedTransition P_c π) H := by
    rw [isTransientOn_iff]; intro x _
    have hae := nat_ae_stay_absorbing (inducedTransition P_c π) hP01 x
    have hsub : {w : ℕ → ℕ | ∃ᶠ t in atTop, w t ∈ H} ⊆
        {w | ∃ s : ℕ, ∀ t ≥ s, w t ∈ H} ∪
          {w | ∃ s t : ℕ, s ≤ t ∧ w s ∈ U_forb ∪ E ∧ w t ∉ U_forb ∪ E} := by
      intro w hw
      by_cases hstay : ∀ s t : ℕ, s ≤ t → w s ∈ U_forb ∪ E → w t ∈ U_forb ∪ E
      · by_cases hs0 : ∃ s : ℕ, w s ∈ U_forb ∪ E
        · obtain ⟨s, hs⟩ := hs0
          obtain ⟨t, hts, htH⟩ := Filter.Frequently.forall_exists_of_atTop hw s
          exact False.elim (htH (hstay s t hts hs))
        · exact Or.inl ⟨0, fun t _ htUE ↦ hs0 ⟨t, htUE⟩⟩
      · right; push Not at hstay; exact hstay
    have hstay_null : chainPointLaw (inducedTransition P_c π) x
        {w | ∃ s : ℕ, ∀ t ≥ s, w t ∈ H} = 0 := by
      have hun_sub : {w : ℕ → ℕ | ∃ s : ℕ, ∀ t ≥ s, w t ∈ H} ⊆
          ⋃ s : ℕ, ⋃ j : ↥H, {w | w s = j.1} ∩ {w | pathShift s w ∈ {u | ∀ t : ℕ, u t ∈ H}} := by
        rintro w ⟨s, hs⟩
        refine Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨⟨w s, hs s le_rfl⟩, rfl, ?_⟩⟩
        intro t; rw [pathShift_apply]; exact hs (t + s) (Nat.le_add_left s t)
      refine measure_mono_null hun_sub (measure_iUnion_null fun s ↦ measure_iUnion_null fun j ↦ ?_)
      have hBm : MeasurableSet {u : ℕ → ℕ | ∀ t : ℕ, u t ∈ H} := by
        rw [show {u : ℕ → ℕ | ∀ t : ℕ, u t ∈ H} = ⋂ t : ℕ, (fun f : ℕ → ℕ ↦ f t) ⁻¹' H by
          ext u; simp]
        exact MeasurableSet.iInter fun t ↦
          (DiscreteMeasurableSpace.forall_measurableSet H).preimage (measurable_pi_apply t)
      change chainPointLaw (inducedTransition P_c π) x
        ((fun (t : ℕ) (ω : ℕ → ℕ) ↦ ω t) s ⁻¹' {j.1} ∩
          {w | pathShift s w ∈ {u | ∀ t : ℕ, u t ∈ H}}) = 0
      rw [chainPointLaw_inter_shift_pow (inducedTransition P_c π) x j.1
        ((adapted_coord ℕ s) (measurableSet_singleton j.1)) (fun _ h ↦ h) hBm,
        (isTabooTransientOn_iff _ _).1 hTT j.1 j.2, mul_zero]
    have hcomp : {w : ℕ → ℕ | ∃ s t : ℕ, s ≤ t ∧ w s ∈ U_forb ∪ E ∧ w t ∉ U_forb ∪ E} =
        {w | ¬∀ s t : ℕ, s ≤ t → w s ∈ U_forb ∪ E → w t ∈ U_forb ∪ E} := by
      ext w; simp [not_imp]
    exact measure_mono_null hsub (measure_union_null hstay_null (hcomp ▸ ae_iff.1 hae))
  have hsumG : Summable (mdpGreenKernel P_c H π s₂) :=
    (summable_mdpGreenKernel_iff_summable_prob_lt_firstHitTime P_c π hTT s₂).2 (hsum_lt s₂)
  have hK : ∀ j : ↥H, forbiddenStepVec P_c U_forb H π j = 1 / 4 := fun j ↦ by
    have hj_ge : 2 ≤ j.1 := by
      have hj := j.2
      simp only [H, U_forb, E, Set.mem_compl_iff, Set.mem_union,
        Set.mem_singleton_iff, not_or] at hj
      omega
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' hj_ge
    rw [forbiddenStepVec_eq_tsum_inducedTransition]
    rw [tsum_eq_single ⟨0, Set.mem_singleton 0⟩ fun k hk ↦
      False.elim (hk (Subtype.ext (Set.mem_singleton_iff.1 k.2)))]
    rw [ha, hPn a, natBranchPMF_zero, ENNReal.toReal_ofReal (by norm_num)]
  have hG2 : ∀ b : ℕ, mdpGreenKernel P_c H π s₂ ⟨b + 2, by simp [H, U_forb, E]⟩ =
      (1 / 2 : ℝ) ^ b := fun b ↦ by
    rw [mdpGreenKernel_def, greenKernel_def]
    simp_rw [show s₂ = ⟨0 + 2, by simp [H, U_forb, E]⟩ from rfl,
      hTab _ 0 ⟨b + 2, by simp [H, U_forb, E]⟩]
    rw [tsum_eq_single b fun t ht ↦ ite_eq_right (fun h ↦ ht (by omega)), ite_eq_left (by omega)]
  have hS2 : safetyFun P_c U_forb E π 2 = 1 / 2 := by
    change safetyFun P_c U_forb E π s₂.1 = 1 / 2
    rw [safetyFun_eq_tsum_mdpGreenKernel P_c hUE π s₂]
    let e : ℕ ≃ ↥H := ⟨fun b ↦ ⟨b + 2, by simp [H, U_forb, E]⟩, fun y ↦ y.1 - 2,
      fun _ ↦ by simp, fun ⟨y, hy⟩ ↦ Subtype.ext (by
        dsimp only
        have hy_ge : 2 ≤ y := by
          simp only [H, U_forb, E, Set.mem_compl_iff, Set.mem_union,
            Set.mem_singleton_iff, not_or] at hy
          omega
        omega)⟩
    rw [← e.tsum_eq (fun m ↦ mdpGreenKernel P_c H π s₂ m *
      forbiddenStepVec P_c U_forb H π m)]
    have hterm : ∀ b : ℕ, mdpGreenKernel P_c H π s₂ (e b) *
        forbiddenStepVec P_c U_forb H π (e b) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ b := fun b ↦ by
      simp only [e, Equiv.coe_fn_mk]; rw [hG2 b, hK, mul_comm]
    rw [tsum_congr hterm, tsum_mul_left, tsum_geometric_two]; norm_num
  have hdiv : ∀ (m : ℕ) (j : ↥H),
      (2 : ℝ) ^ m * (4 : ℝ) ^ (j.1 - 2) ≤ (safetyStepCountable P_c U_forb E π)^[m] S₀ j := by
    intro m
    induction m with
    | zero => intro j; simp [S₀]
    | succ m ih =>
      intro j
      have hj_ge : 2 ≤ j.1 := by
        have hj := j.2
        simp only [H, U_forb, E, Set.mem_compl_iff, Set.mem_union,
          Set.mem_singleton_iff, not_or] at hj
        omega
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' hj_ge
      rw [Function.iterate_succ_apply', safetyStepCountable_apply]
      have hj' : j = ⟨a + 2, by simp [H, U_forb, E]⟩ := Subtype.ext ha
      rw [hj']
      have hts : (∑' k : ↥H, mdpTabooMatrix P_c H π ⟨a + 2, by simp [H, U_forb, E]⟩ k *
            (safetyStepCountable P_c U_forb E π)^[m] S₀ k) =
          (1 / 2 : ℝ) * (safetyStepCountable P_c U_forb E π)^[m] S₀
            ⟨a + 3, by simp [U_forb, E]⟩ := by
        rw [tsum_eq_single ⟨a + 3, by simp [H, U_forb, E]⟩ fun k hk ↦ ?_]
        · rw [mdpTabooMatrix_apply, hPn a, natBranchPMF_succ, ENNReal.toReal_ofReal (by norm_num)]
        · have hk_mem := k.2
          simp only [H, U_forb, E, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff,
            not_or] at hk_mem
          have hka : k.1 ≠ a + 3 := fun h ↦ hk (Subtype.ext h)
          rw [mdpTabooMatrix_apply, hPn a, natBranchPMF_eq_zero hka hk_mem.1 hk_mem.2,
            ENNReal.toReal_zero, zero_mul]
      rw [hts, hK]
      have hih := ih ⟨a + 3, by simp [H, U_forb, E]⟩
      simp only [show a + 3 - 2 = a + 1 by omega, show a + 2 - 2 = a by omega] at hih ⊢
      have hmul : (2 : ℝ) ^ (m + 1) * (4 : ℝ) ^ a ≤
          (1 / 2 : ℝ) * (safetyStepCountable P_c U_forb E π)^[m] S₀
            ⟨a + 3, by simp [U_forb, E]⟩ := by
        have h1 : (2 : ℝ) ^ (m + 1) * (4 : ℝ) ^ a =
            (1 / 2 : ℝ) * ((2 : ℝ) ^ m * (4 : ℝ) ^ (a + 1)) := by
          rw [pow_succ', pow_succ']; ring
        rw [h1]; exact mul_le_mul_of_nonneg_left hih (by norm_num)
      linarith
  have hge_s2 : ∀ m : ℕ, (2 : ℝ) ^ m ≤ (safetyStepCountable P_c U_forb E π)^[m] S₀ s₂ := fun m ↦ by
    simpa [s₂] using hdiv m s₂
  have hlim : Tendsto (fun m ↦ (safetyStepCountable P_c U_forb E π)^[m] S₀ s₂) atTop atTop :=
    tendsto_atTop_mono hge_s2 (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  exact ⟨P_c, π, hUE, hTrans, hsumG, hS2, hge_s2, hlim⟩

/-! ### Counterexample 4: Infinite Actions Break Policy Attainment in `minSafetyFun` -/

private def fin3SafetyPMF (u : ℕ) : PMF (Fin 3) :=
  ⟨fun y ↦ if y = 1 then ENNReal.ofReal (1 / ((u : ℝ) + 2)) else
      if y = 2 then ENNReal.ofReal (((u : ℝ) + 1) / ((u : ℝ) + 2)) else 0, by
    have hsum : (∑ y : Fin 3, if y = 1 then ENNReal.ofReal (1 / ((u : ℝ) + 2)) else
        if y = 2 then ENNReal.ofReal (((u : ℝ) + 1) / ((u : ℝ) + 2)) else 0) = 1 := by
      rw [Fin.sum_univ_three]
      simp only [Fin.reduceEq, ↓reduceIte, zero_add]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
      norm_num [show (1 : ℝ) + (u + 1) = u + 2 by ring, div_self (by positivity : (u : ℝ) + 2 ≠ 0)]
    simpa only [hsum] using hasSum_fintype
      (fun y : Fin 3 ↦ if y = 1 then ENNReal.ofReal (1 / ((u : ℝ) + 2)) else
        if y = 2 then ENNReal.ofReal (((u : ℝ) + 1) / ((u : ℝ) + 2)) else 0)⟩

private lemma fin3SafetyPMF_one (u : ℕ) :
    fin3SafetyPMF u 1 = ENNReal.ofReal (1 / ((u : ℝ) + 2)) := by
  dsimp only [fin3SafetyPMF, DFunLike.coe]; simp

private lemma fin3SafetyPMF_zero (u : ℕ) : fin3SafetyPMF u 0 = 0 := by
  dsimp only [fin3SafetyPMF, DFunLike.coe]; simp

/-- **Infinite-action minimal-safety counterexample** (`\label{Eq.IterativeBellaman0}`):
on `X = Fin 3, U = ℕ` with `U_forb = {1}`, `E = {2}`, and `P_c 0 u` jumping to `1` with
probability `1 / (u + 2)` and to `2` with probability `(u + 1) / (u + 2)`, every policy is
transient on `H = {0}` and `minSafetyFun P_c U_forb E 0 = 0`, yet no policy attains
`safetyFun P_c U_forb E π 0 = 0`. -/
theorem discrepancy_minSafetyFun_infinite_counterexample :
    ∃ (P_c : Fin 3 → ℕ → PMF (Fin 3)),
      let U_forb : Set (Fin 3) := {1}; let E : Set (Fin 3) := {2}; let H := (U_forb ∪ E)ᶜ
      Disjoint U_forb E ∧
      (∀ π : Policy (Fin 3) ℕ, IsTransientOn (inducedTransition P_c π) H) ∧
      minSafetyFun P_c U_forb E 0 = 0 ∧
      ∀ π : Policy (Fin 3) ℕ, safetyFun P_c U_forb E π 0 ≠ minSafetyFun P_c U_forb E 0 := by
  classical
  let P_c : Fin 3 → ℕ → PMF (Fin 3) := fun x u ↦ match x with
    | 0 => fin3SafetyPMF u
    | 1 => PMF.pure 1
    | 2 => PMF.pure 2
  let U_forb : Set (Fin 3) := {1}; let E : Set (Fin 3) := {2}; let H := (U_forb ∪ E)ᶜ
  have hUE : Disjoint U_forb E := by simp [U_forb, E]
  have hfin3 : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := by intro z; fin_cases z <;> simp
  have hP0_zero : ∀ (π : Policy (Fin 3) ℕ) (y : Fin 3),
      (inducedTransition P_c π y 0).toReal = 0 := fun π y ↦ by
    rw [inducedTransition_toReal_eq_tsum]
    refine (tsum_congr fun u ↦ ?_).trans tsum_zero
    fin_cases y <;> simp [P_c, fin3SafetyPMF_zero, PMF.pure_apply]
  have hnull_succ : ∀ (π : Policy (Fin 3) ℕ) (x : Fin 3) (t : ℕ),
      chainPointLaw (inducedTransition P_c π) x {w | w (t + 1) = 0} = 0 := fun π x t ↦ by
    rw [chainPointLaw_def, ← Set.univ_inter {w : ℕ → Fin 3 | w (t + 1) = 0},
      chainLaw_inter_eval_succ (Measure.dirac x) _ (t := t) MeasurableSet.univ 0]
    refine tsum_eq_zero_iff.2 fun y ↦ ?_
    have hy0 : inducedTransition P_c π y 0 = 0 :=
      ((@ENNReal.toReal_eq_zero_iff _).1 (hP0_zero π y)).resolve_right (PMF.apply_ne_top _ _)
    rw [hy0, mul_zero]
  have hTrans : ∀ π : Policy (Fin 3) ℕ, IsTransientOn (inducedTransition P_c π) H := fun π ↦ by
    rw [isTransientOn_iff]; intro x _
    have hsub : {w : ℕ → Fin 3 | ∃ᶠ t in atTop, w t ∈ H} ⊆
        ⋃ t : ℕ, {w : ℕ → Fin 3 | w (t + 1) = 0} := by
      intro w hw
      obtain ⟨t, ht1, htH⟩ := Filter.Frequently.forall_exists_of_atTop hw 1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht1
      have hm : w (m + 1) = 0 := by
        rcases hfin3 (w (m + 1)) with h | h | h
        · exact h
        · exact False.elim (htH (Set.mem_union_left E (by simpa [U_forb, Nat.add_comm] using h)))
        · exact False.elim (htH (Set.mem_union_right U_forb
            (by simpa [E, Nat.add_comm] using h)))
      exact Set.mem_iUnion.2 ⟨m, hm⟩
    exact measure_mono_null hsub (measure_iUnion_null fun t ↦ hnull_succ π x t)
  have hsafe : ∀ π : Policy (Fin 3) ℕ,
      safetyFun P_c U_forb E π 0 = ∑' u : ℕ, (π 0 u).toReal * (1 / ((u : ℝ) + 2)) := fun π ↦ by
    let h₀ : ↥H := ⟨0, by simp [H, U_forb, E]⟩
    have hh₀_uniq : ∀ j : ↥H, j = h₀ := fun j ↦ by
      rcases hfin3 j.1 with h | h | h
      · exact Subtype.ext h
      · exact False.elim (j.2 (Set.mem_union_left E (by simpa [U_forb] using h)))
      · exact False.elim (j.2 (Set.mem_union_right U_forb (by simpa [E] using h)))
    rw [show safetyFun P_c U_forb E π 0 = safetyFun P_c U_forb E π h₀.1 from rfl,
      safetyFun_eq_tsum_mdpGreenKernel P_c hUE π h₀]
    have hG : mdpGreenKernel P_c H π h₀ h₀ = 1 := by
      rw [mdpGreenKernel_def, greenKernel_def, tsum_eq_single 0 fun t ht ↦ ?_]
      · rw [tabooKernelPow_zero]; simp
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
        rw [tabooKernelPow_succ_right]
        exact (tsum_congr fun m ↦ by rw [hP0_zero π m.1, mul_zero]).trans tsum_zero
    rw [tsum_eq_single h₀ fun j hj ↦ False.elim (hj (hh₀_uniq j)), hG, one_mul,
      forbiddenStepVec_apply]
    refine tsum_congr fun u ↦ ?_
    rw [policyMatrix_apply, tsum_eq_single ⟨1, Set.mem_singleton 1⟩ fun k hk ↦
      False.elim (hk (Subtype.ext (Set.mem_singleton_iff.1 k.2)))]
    change (π 0 u).toReal * (fin3SafetyPMF u 1).toReal = (π 0 u).toReal * (1 / ((u : ℝ) + 2))
    rw [fin3SafetyPMF_one, ENNReal.toReal_ofReal (by positivity)]
  have hpos : ∀ π : Policy (Fin 3) ℕ, 0 < safetyFun P_c U_forb E π 0 := fun π ↦ by
    rw [hsafe π]
    have hsum1 : ∑' u : ℕ, policyMatrix π 0 u = 1 := sum_policyMatrix_row_tsum π 0
    have hex : ∃ u₀ : ℕ, 0 < (π 0 u₀).toReal := by
      by_contra hno; push Not at hno
      have h0 : ∀ u : ℕ, policyMatrix π 0 u = 0 := fun u ↦
        le_antisymm (by simpa [policyMatrix_apply] using hno u) (policyMatrix_nonneg π 0 u)
      have hz : ∑' u : ℕ, policyMatrix π 0 u = 0 := by rw [tsum_congr h0, tsum_zero]
      linarith
    obtain ⟨u₀, hu₀⟩ := hex
    have hsumm : Summable fun u : ℕ ↦ (π 0 u).toReal * (1 / ((u : ℝ) + 2)) :=
      (summable_policyMatrix_row π 0).of_nonneg_of_le
        (fun u ↦ mul_nonneg ENNReal.toReal_nonneg (by positivity))
        fun u ↦ by
          rw [policyMatrix_apply]
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg
            (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) u]) (by positivity))
    exact lt_of_lt_of_le (mul_pos hu₀ (by positivity))
      (hsumm.le_tsum u₀ fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (by positivity))
  have hmin : minSafetyFun P_c U_forb E 0 = 0 := by
    have hpure : ∀ n : ℕ, safetyFun P_c U_forb E (purePolicy (fun _ ↦ n)) 0 =
        1 / ((n : ℝ) + 2) := fun n ↦ by
      rw [hsafe, tsum_eq_single n fun u hu ↦ by simp [purePolicy_apply, PMF.pure_apply, hu]]
      simp [purePolicy_apply, PMF.pure_apply]
    have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hge : 0 ≤ minSafetyFun P_c U_forb E 0 := by
      rw [minSafetyFun_def]; exact le_ciInf fun π ↦ safetyFun_nonneg P_c U_forb E π 0
    have hle : minSafetyFun P_c U_forb E 0 ≤ 0 := by
      refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
      rw [← hpure n, minSafetyFun_def]
      exact ciInf_le ⟨0, by rintro _ ⟨π, rfl⟩; exact safetyFun_nonneg P_c U_forb E π 0⟩
        (purePolicy (fun _ ↦ n))
    exact le_antisymm hle hge
  refine ⟨P_c, hUE, hTrans, hmin, fun π heq ↦ ?_⟩
  linarith [hpos π]

end InfiniteStoppingAndSafetyCounterexamples

end Papers.arxiv_2109_03307
