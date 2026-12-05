module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Iyer, Avishay Tal, Michael
   Whitmeyer, "Junta Distance Approximation with Sub-Exponential Queries", arXiv:2106.00287,
   https://arxiv.org/abs/2106.00287. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00287.LambdaEstimate

import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinate-Oracle Pruning (§4.4: Algorithm 3, Claim 4.14, Lemmas 4.15 & 4.13)

Formalizes the coordinate-oracle pruning algorithm and analysis of Section 4.4
(`main-no-comments.tex:770-896`) of Iyer, Tal, and Whitmeyer (`arXiv:2106.00287`) under standard
Lean axioms:

* `sampleProportional`: zero-query rational-grid multinomial sampler from score estimates.
* `runChainWithBad_not_goal_le`: adaptive supermartingale concentration bound for sequential
  coordinate/subset discovery processes.
* **Lemma 4.15 (`lemma:small-mass-loss-okay`, `main-no-comments.tex:871-888`)**:
  `lemma_small_mass_loss_okay`.
* **Algorithm 3 (`algReduceOracles`, `main-no-comments.tex:770-795`)**, **Claim 4.14
  (`claim_Sprime_correctness`, `main-no-comments.tex:814-868`)**, and **Lemma 4.13
  (`lemma_dmn_improvement_correctness`, `main-no-comments.tex:799-803,890-895`)**.
-/

public section

namespace Papers.arxiv_2106_00287

open Cslib Cslib.BitString Cslib.Probability PaperLib PaperLib.BooleanFunction Finset
open scoped BigOperators ENNReal

section OraclePruning

/-! ### Rational-Grid Proportional Sampling and Adaptive Hit Supermartingale -/

/-- Zero-query proportional sampler on a nonempty finite type `α` from real score estimates
`lamEst : α → ℝ` quantized at resolution `Q_grid : ℕ` via `w a = ⌈max 0 (lamEst a) * Q_grid⌉₊`. -/
@[expose] public noncomputable def sampleProportional {Query : Type*} {spec : Query → Type}
    {α : Type} [Fintype α] [Nonempty α]
    (lamEst : α → ℝ) (Q_grid : ℕ) : ProbOracleComp spec α :=
  let w : α → ℕ := fun a ↦ Nat.ceil (max 0 (lamEst a) * (Q_grid : ℝ))
  if hpos : 0 < Fintype.card (Σ a : α, Fin (w a)) then
    @sampleUniform Query spec (Σ a : α, Fin (w a)) _ (Fintype.card_pos_iff.mp hpos) >>=
      fun p ↦ pure p.1
  else
    sampleUniform α

/-- `sampleProportional` makes `0` external oracle queries. -/
public theorem isQueryBounded_sampleProportional {Query : Type*} {spec : Query → Type}
    {α : Type} [Fintype α] [Nonempty α]
    (lamEst : α → ℝ) (Q_grid : ℕ) :
    ProbOracleComp.IsQueryBounded (sampleProportional (spec := spec) lamEst Q_grid) 0 := by
  dsimp [sampleProportional]
  split_ifs with hpos
  · simpa using (@isQueryBounded_sampleUniform Query spec (Σ a : α, Fin _) _
      (Fintype.card_pos_iff.mp hpos)).bind fun p ↦ OracleComp.IsCostBounded.pure p.1 0
  · exact isQueryBounded_sampleUniform α

/-- Output distribution of `sampleProportional` when at least one grid weight is positive. -/
public theorem evalWith_sampleProportional_of_nonempty {Query : Type*} {spec : Query → Type}
    (ora : (q : Query) → PMF (spec q))
    {α : Type} [Fintype α] [Nonempty α]
    (lamEst : α → ℝ) (Q_grid : ℕ)
    (hne : Nonempty (Σ a : α, Fin (Nat.ceil (max 0 (lamEst a) * (Q_grid : ℝ))))) :
    OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle ora)
      (sampleProportional lamEst Q_grid) =
    (@PMF.uniformOfFintype
      (Σ a : α, Fin (Nat.ceil (max 0 (lamEst a) * (Q_grid : ℝ)))) _ hne).map Sigma.fst := by
  have hpos : 0 < Fintype.card
      (Σ a : α, Fin (Nat.ceil (max 0 (lamEst a) * (Q_grid : ℝ)))) :=
    @Fintype.card_pos _ _ hne
  dsimp [sampleProportional]
  rw [dite_eq_left hpos]
  simp only [OracleComp.evalWith_bind, OracleComp.evalWith_pure, evalWith_sampleUniform]
  ext a; simp [PMF.bind_apply, PMF.map_apply]

/-- Lower bound on the probability that `sampleProportional lamEst Q_grid` lands in `V : Finset α`:
whenever `1 ≤ Q_grid`, `0 < B`, and `(∑ a, max 0 (lamEst a)) + card α / Q_grid ≤ B`, `V` is hit
with probability at least `(∑ a ∈ V, lamEst a) / B`. -/
public theorem sampleProportional_mem_prob_ge {Query : Type*} {spec : Query → Type}
    (ora : (q : Query) → PMF (spec q))
    {α : Type} [Fintype α] [Nonempty α]
    (lamEst : α → ℝ) {Q_grid : ℕ} (hQ : 1 ≤ Q_grid)
    {B : ℝ} (hB : 0 < B)
    (hsum_ub : (∑ a : α, max 0 (lamEst a)) + (Fintype.card α : ℝ) / (Q_grid : ℝ) ≤ B)
    (V : Finset α) :
    (∑ a ∈ V, lamEst a) / B ≤
      ((OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle ora)
        (sampleProportional lamEst Q_grid)).toOuterMeasure (V : Set α)).toReal := by
  classical
  by_cases hV_pos : ∑ a ∈ V, lamEst a ≤ 0
  · exact (div_nonpos_of_nonpos_of_nonneg hV_pos hB.le).trans ENNReal.toReal_nonneg
  · push Not at hV_pos
    let w (a : α) : ℕ := Nat.ceil (max 0 (lamEst a) * (Q_grid : ℝ))
    have hQR_pos : (0 : ℝ) < Q_grid := by positivity
    have hex_pos : ∃ a₀ ∈ V, 0 < lamEst a₀ := by
      by_contra hall
      push Not at hall
      have : ∑ a ∈ V, lamEst a ≤ 0 := sum_nonpos hall
      linarith
    obtain ⟨a₀, _, ha₀⟩ := hex_pos
    have hwa₀ : 0 < w a₀ := Nat.ceil_pos.mpr (mul_pos (lt_max_of_lt_right ha₀) hQR_pos)
    have hne : Nonempty (Σ a : α, Fin (w a)) := ⟨⟨a₀, ⟨0, hwa₀⟩⟩⟩
    rw [evalWith_sampleProportional_of_nonempty ora lamEst Q_grid hne,
      PMF.toOuterMeasure_map_apply]
    have hcard_eq :=
      @Cslib.Probability.PMF.card_filter_univ_eq_card_mul_toOuterMeasure_uniformOfFintype
      (Σ a : α, Fin (w a)) _ hne (fun p ↦ p.1 ∈ V) _
    have htot_card : Fintype.card (Σ a : α, Fin (w a)) = ∑ a : α, w a := by
      simp [Fintype.card_sigma]
    have hhit_card : ((univ : Finset (Σ a : α, Fin (w a))).filter (fun p ↦ p.1 ∈ V)).card =
        ∑ a ∈ V, w a := by
      have hbij : ((univ : Finset (Σ a : α, Fin (w a))).filter (fun p ↦ p.1 ∈ V)) =
          V.sigma fun a ↦ (univ : Finset (Fin (w a))) := by ext ⟨a, idx⟩; simp
      rw [hbij, card_sigma]; simp
    have hprob_eq :
        ((@PMF.uniformOfFintype (Σ a : α, Fin (w a)) _ hne).toOuterMeasure
          (Sigma.fst ⁻¹' (V : Set α))).toReal =
        (∑ a ∈ V, (w a : ℝ)) / (∑ a : α, (w a : ℝ)) := by
      have htot_pos : (0 : ℝ) < ∑ a : α, (w a : ℝ) := by
        have : w a₀ ≤ ∑ a : α, w a := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ a₀)
        exact_mod_cast lt_of_lt_of_le hwa₀ this
      have hset : Sigma.fst ⁻¹' (V : Set α) = {p : Σ a : α, Fin (w a) | p.1 ∈ V} := rfl
      rw [hset]
      rw [htot_card, hhit_card] at hcard_eq
      push_cast at hcard_eq
      exact (eq_div_iff htot_pos.ne').mpr (by linarith)
    rw [hprob_eq]
    have hnum_ge : (∑ a ∈ V, lamEst a) * (Q_grid : ℝ) ≤ ∑ a ∈ V, (w a : ℝ) := by
      rw [sum_mul]
      refine sum_le_sum fun a _ ↦ ?_
      have h1 : lamEst a * (Q_grid : ℝ) ≤ max 0 (lamEst a) * (Q_grid : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right 0 _) hQR_pos.le
      exact h1.trans (Nat.le_ceil _)
    have hden_le : (∑ a : α, (w a : ℝ)) ≤ B * (Q_grid : ℝ) := by
      calc ∑ a : α, (w a : ℝ)
          ≤ ∑ a : α, (max 0 (lamEst a) * (Q_grid : ℝ) + 1) :=
            sum_le_sum fun a _ ↦ (Nat.ceil_lt_add_one (by positivity)).le
        _ = (∑ a : α, max 0 (lamEst a)) * (Q_grid : ℝ) + (Fintype.card α : ℝ) := by
            rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul, mul_one]
        _ = ((∑ a : α, max 0 (lamEst a)) + (Fintype.card α : ℝ) / (Q_grid : ℝ)) *
              (Q_grid : ℝ) := by field_simp
        _ ≤ B * (Q_grid : ℝ) := mul_le_mul_of_nonneg_right hsum_ub hQR_pos.le
    have hden_pos : (0 : ℝ) < ∑ a : α, (w a : ℝ) := by
      have : w a₀ ≤ ∑ a : α, w a := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ a₀)
      exact_mod_cast lt_of_lt_of_le hwa₀ this
    calc (∑ a ∈ V, lamEst a) / B
        = ((∑ a ∈ V, lamEst a) * (Q_grid : ℝ)) / (B * (Q_grid : ℝ)) := by
          field_simp
      _ ≤ (∑ a ∈ V, (w a : ℝ)) / (B * (Q_grid : ℝ)) :=
          div_le_div_of_nonneg_right hnum_ge (by positivity)
      _ ≤ (∑ a ∈ V, (w a : ℝ)) / (∑ a : α, (w a : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le

/-- Execute `n` sequential transitions of `step : S → PMF (S × Bool)`, accumulating the sticky
error flag `bad : Bool`. -/
@[expose] public noncomputable def runChainWithBad {S : Type*} (step : S → PMF (S × Bool)) :
    ℕ → S × Bool → PMF (S × Bool)
  | 0, sb => PMF.pure sb
  | m + 1, (s, bad) =>
    (step s).bind fun (s', b') ↦ runChainWithBad step m (s', bad || b')

/-- Adaptive supermartingale concentration for `n`-step progress chains with sticky bad-event flag:
if each step incurs `bad = true` with probability `≤ δ_step`, preserves `Goal` and `cnt` whenever
`bad = false`, and from any `s ∉ Goal` achieves `bad = true ∨ s' ∈ Goal ∨ cnt s + 1 ≤ cnt s'` with
probability `≥ p₀`, then starting from `(s₀, false)` with `cnt s' ≤ K` outside `Goal`:
(1) on `bad = false`, `s_n ∉ Goal` occurs with probability `≤ exp (K - n * p₀ / 2)`; and
(2) unconditionally, `s_n ∉ Goal` occurs with probability `≤ n * δ_step + exp (K - n * p₀ / 2)`. -/
public theorem runChainWithBad_not_goal_le {S : Type*} [Finite S]
    (step : S → PMF (S × Bool))
    (cnt : S → ℕ) (Goal : Set S)
    {p₀ δ_step : ℝ} (_hp₀0 : 0 ≤ p₀) (_hp₀1 : p₀ ≤ 1) (hδ0 : 0 ≤ δ_step)
    (hbad_le : ∀ s, ((step s).toOuterMeasure {sb | sb.2 = true}).toReal ≤ δ_step)
    (hGoal_mono : ∀ s s', s ∈ Goal → step s (s', false) ≠ 0 → s' ∈ Goal)
    (hcnt_mono : ∀ s s', step s (s', false) ≠ 0 → cnt s ≤ cnt s')
    (hprog : ∀ s, s ∉ Goal →
      p₀ ≤ ((step s).toOuterMeasure
        {sb : S × Bool | sb.2 = true ∨ sb.1 ∈ Goal ∨ cnt s + 1 ≤ cnt sb.1}).toReal)
    {K : ℕ} (hcap : ∀ s, s ∉ Goal → cnt s ≤ K)
    (n : ℕ) (s₀ : S) :
    (((runChainWithBad step n (s₀, false)).toOuterMeasure
        {sb | sb.1 ∉ Goal ∧ sb.2 = false}).toReal ≤
        Real.exp ((K : ℝ) - (n : ℝ) * p₀ / 2)) ∧
      (((runChainWithBad step n (s₀, false)).toOuterMeasure
        {sb | sb.1 ∉ Goal}).toReal ≤
        (n : ℝ) * δ_step + Real.exp ((K : ℝ) - (n : ℝ) * p₀ / 2)) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let pot (sb : S × Bool) : ℝ :=
    if sb.2 = true ∨ sb.1 ∈ Goal then 0 else (1 / 2 : ℝ) ^ (cnt sb.1)
  have hpot_nn (sb : S × Bool) : 0 ≤ pot sb := by
    dsimp [pot]; split_ifs <;> positivity
  have hpot_le1 (sb : S × Bool) : pot sb ≤ 1 := by
    dsimp [pot]
    split_ifs
    · norm_num
    · exact pow_le_one₀ (by norm_num) (by norm_num)
  have hstep_pot (s : S) (bad : Bool) :
      (∑ sb' : S × Bool,
        ((step s).map (fun (s', b') ↦ (s', bad || b')) sb').toReal * pot sb') ≤
        Real.exp (-p₀ / 2) * pot (s, bad) := by
    rw [Cslib.Probability.PMF.sum_map_mul]
    by_cases h0 : bad = true ∨ s ∈ Goal
    · have hzero : (∑ sb : S × Bool, (step s sb).toReal * pot (sb.1, bad || sb.2)) = 0 := by
        refine sum_eq_zero fun ⟨s', b'⟩ _ ↦ ?_
        by_cases hs_z : step s (s', b') = 0
        · simp [hs_z]
        · rcases h0 with rfl | hsG
          · simp [pot]
          · cases b'
            · have hs'G := hGoal_mono s s' hsG hs_z
              simp [pot, hs'G]
            · simp [pot]
      rw [hzero]
      dsimp [pot]
      rw [ite_eq_left h0, mul_zero]
    · push Not at h0
      obtain ⟨hbad_f, hs_notG⟩ := h0
      have hbad0 : bad = false := Bool.eq_false_iff.mpr hbad_f
      subst hbad0
      have hpot_s : pot (s, false) = (1 / 2 : ℝ) ^ (cnt s) := by simp [pot, hs_notG]
      rw [hpot_s]
      let HitSet : Set (S × Bool) :=
        {sb | sb.2 = true ∨ sb.1 ∈ Goal ∨ cnt s + 1 ≤ cnt sb.1}
      have hpt (sb : S × Bool) :
          (step s sb).toReal * pot (sb.1, false || sb.2) ≤
            (step s sb).toReal *
              ((1 - (1 / 2 : ℝ) * if sb ∈ HitSet then 1 else 0) * (1 / 2 : ℝ) ^ (cnt s)) := by
        by_cases hs_z : step s sb = 0
        · simp [hs_z]
        · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases hhit : sb ∈ HitSet
          · rw [ite_eq_left hhit]
            dsimp [pot]
            simp only [Bool.false_or]
            split_ifs with hdone
            · positivity
            · push Not at hdone
              rcases hhit with hb | hg | hinc
              · exact absurd hb hdone.1
              · exact absurd hg hdone.2
              · calc (1 / 2 : ℝ) ^ cnt sb.1
                    ≤ (1 / 2 : ℝ) ^ (cnt s + 1) :=
                      pow_le_pow_of_le_one (by norm_num) (by norm_num) hinc
                  _ = (1 - (1 / 2 : ℝ) * 1) * (1 / 2 : ℝ) ^ cnt s := by rw [pow_succ]; ring
          · rw [ite_eq_right hhit, mul_zero, sub_zero, one_mul]
            have hnot : ¬(sb.2 = true ∨ sb.1 ∈ Goal ∨ cnt s + 1 ≤ cnt sb.1) := hhit
            push Not at hnot
            have hb0 : sb.2 = false := Bool.eq_false_iff.mpr hnot.1
            have hmono := hcnt_mono s sb.1 (by rwa [← hb0])
            dsimp [pot]
            simp only [Bool.false_or, hb0, Bool.false_eq_true, hnot.2.1, or_self, ↓reduceIte]
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hmono
      calc ∑ sb : S × Bool, (step s sb).toReal * pot (sb.1, false || sb.2)
          ≤ ∑ sb : S × Bool, (step s sb).toReal *
              ((1 - (1 / 2 : ℝ) * if sb ∈ HitSet then 1 else 0) * (1 / 2 : ℝ) ^ cnt s) :=
            sum_le_sum fun sb _ ↦ hpt sb
        _ = (1 - (1 / 2 : ℝ) * ((step s).toOuterMeasure HitSet).toReal) *
              (1 / 2 : ℝ) ^ cnt s := by
            rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
            simp only [sub_mul, one_mul, mul_sub, sum_sub_distrib,
              Cslib.Probability.PMF.sum_toReal, ← sum_mul]
            congr 1
            rw [mul_sum, sum_mul]
            exact sum_congr rfl fun sb _ ↦ by ring
        _ ≤ (1 - p₀ / 2) * (1 / 2 : ℝ) ^ cnt s := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith [hprog s hs_notG]
        _ ≤ Real.exp (-p₀ / 2) * (1 / 2 : ℝ) ^ cnt s :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-p₀ / 2)])
              (by positivity)
  have hchain_pot : ∀ (m : ℕ) (sb₀ : S × Bool),
      (∑ sb : S × Bool, (runChainWithBad step m sb₀ sb).toReal * pot sb) ≤
        Real.exp (-(m : ℝ) * p₀ / 2) * pot sb₀ := by
    intro m; induction m with
    | zero =>
      intro sb₀; rw [sum_eq_single sb₀]
      · simp [runChainWithBad]
      · intro sb _ hne; simp [runChainWithBad, hne]
      · simp
    | succ m ih =>
      rintro ⟨s, bad⟩
      have heq_bind : runChainWithBad step (m + 1) (s, bad) =
          ((step s).map fun (s', b') ↦ (s', bad || b')).bind
            fun sb₁ ↦ runChainWithBad step m sb₁ := by
        simp [runChainWithBad, PMF.bind_map, Function.comp_def]
      rw [heq_bind, Cslib.Probability.PMF.sum_bind_mul]
      calc ∑ sb₁ : S × Bool,
            (((step s).map fun (s', b') ↦ (s', bad || b')) sb₁).toReal *
              ∑ sb : S × Bool, (runChainWithBad step m sb₁ sb).toReal * pot sb
          ≤ ∑ sb₁ : S × Bool,
              (((step s).map fun (s', b') ↦ (s', bad || b')) sb₁).toReal *
                (Real.exp (-(m : ℝ) * p₀ / 2) * pot sb₁) :=
            sum_le_sum fun sb₁ _ ↦
              mul_le_mul_of_nonneg_left (ih sb₁) ENNReal.toReal_nonneg
        _ = Real.exp (-(m : ℝ) * p₀ / 2) *
              ∑ sb₁ : S × Bool,
                (((step s).map fun (s', b') ↦ (s', bad || b')) sb₁).toReal * pot sb₁ := by
            rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
        _ ≤ Real.exp (-(m : ℝ) * p₀ / 2) * (Real.exp (-p₀ / 2) * pot (s, bad)) :=
            mul_le_mul_of_nonneg_left (hstep_pot s bad) (Real.exp_pos _).le
        _ = Real.exp (-((m + 1 : ℕ) : ℝ) * p₀ / 2) * pot (s, bad) := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  have hpart1 : ((runChainWithBad step n (s₀, false)).toOuterMeasure
      {sb | sb.1 ∉ Goal ∧ sb.2 = false}).toReal ≤
      Real.exp ((K : ℝ) - (n : ℝ) * p₀ / 2) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    have hmarkov :
        (∑ sb : S × Bool, (runChainWithBad step n (s₀, false) sb).toReal *
          if sb ∈ {sb | sb.1 ∉ Goal ∧ sb.2 = false} then 1 else 0) ≤
        (2 : ℝ) ^ K * ∑ sb : S × Bool, (runChainWithBad step n (s₀, false) sb).toReal * pot sb := by
      rw [mul_sum]
      refine sum_le_sum fun sb _ ↦ ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      split_ifs with hsb
      · obtain ⟨hnotG, hbf⟩ := hsb
        have hpot_eq : pot sb = (1 / 2 : ℝ) ^ (cnt sb.1) := by simp [pot, hbf, hnotG]
        rw [hpot_eq]
        have hleK := hcap sb.1 hnotG
        have hpow_ge : (1 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) ^ (cnt sb.1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hleK
        calc (1 : ℝ) = (2 : ℝ) ^ K * (1 / 2 : ℝ) ^ K := by rw [← mul_pow]; norm_num
          _ ≤ (2 : ℝ) ^ K * (1 / 2 : ℝ) ^ cnt sb.1 :=
              mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      · exact mul_nonneg (by positivity) (hpot_nn sb)
    have h2K_exp : (2 : ℝ) ^ K ≤ Real.exp (K : ℝ) := by
      calc (2 : ℝ) ^ K
          ≤ (Real.exp 1) ^ K :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) K
        _ = Real.exp (K : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    calc (∑ sb : S × Bool, _)
        ≤ (2 : ℝ) ^ K * (Real.exp (-(n : ℝ) * p₀ / 2) * pot (s₀, false)) :=
          hmarkov.trans (mul_le_mul_of_nonneg_left (hchain_pot n (s₀, false)) (by positivity))
      _ ≤ Real.exp (K : ℝ) * (Real.exp (-(n : ℝ) * p₀ / 2) * 1) :=
          mul_le_mul h2K_exp
            (mul_le_mul_of_nonneg_left (hpot_le1 (s₀, false)) (Real.exp_pos _).le)
            (mul_nonneg (Real.exp_pos _).le (hpot_nn _)) (Real.exp_pos _).le
      _ = Real.exp ((K : ℝ) - (n : ℝ) * p₀ / 2) := by
          rw [mul_one, ← Real.exp_add]; congr 1; ring
  have hbad_chain : ∀ (m : ℕ) (s : S),
      ((runChainWithBad step m (s, false)).toOuterMeasure {sb | sb.2 = true}).toReal ≤
        (m : ℝ) * δ_step := by
    intro m; induction m with
    | zero =>
      intro s
      have hnot : (s, false) ∉ ({sb : S × Bool | sb.2 = true} : Set (S × Bool)) := by simp
      rw [runChainWithBad, PMF.toOuterMeasure_pure_apply, ite_eq_right hnot, ENNReal.toReal_zero,
        Nat.cast_zero, zero_mul]
    | succ m ih =>
      intro s
      simp only [runChainWithBad, Nat.cast_add, Nat.cast_one]
      rw [show ((m : ℝ) + 1) * δ_step = δ_step + (m : ℝ) * δ_step by ring]
      let G0 : Set (S × Bool) := {sb | sb.2 = false}
      have hG0c : G0ᶜ = {sb | sb.2 = true} := by ext sb; cases sb.2 <;> simp [G0]
      refine toOuterMeasure_bind_le_add (step s) _ G0 _
        (hG0c ▸ hbad_le s) (mul_nonneg (Nat.cast_nonneg m) hδ0) fun ⟨s', b'⟩ hb' ↦ ?_
      have hb'0 : b' = false := hb'
      subst hb'0
      exact ih s'
  refine ⟨hpart1, ?_⟩
  have hcov : ({sb : S × Bool | sb.1 ∉ Goal} : Set (S × Bool)) ⊆
      {sb | sb.2 = true} ∪ {sb | sb.1 ∉ Goal ∧ sb.2 = false} := by
    intro ⟨s, b⟩ hs
    cases b
    · exact Or.inr ⟨hs, rfl⟩
    · exact Or.inl rfl
  set μCh := (runChainWithBad step n (s₀, false)).toOuterMeasure
  have hu := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
      Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩)
    ((MeasureTheory.measure_mono (μ := μCh) hcov).trans
      (MeasureTheory.measure_union_le (μ := μCh) _ _))
  rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at hu
  linarith [hbad_chain n s₀]

/-! ### Lemma 4.15: Small Fourier Mass Loss Preserves Junta Correlation -/

/-- Variance nonnegativity / Cauchy–Schwarz on hypercube expectations:
`(𝔼 x, φ x)^2 ≤ 𝔼 x, φ x^2`. -/
public theorem sq_expect_le_expect_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : (ι → Bool) → ℝ) :
    (𝔼 x, φ x) ^ 2 ≤ 𝔼 x, φ x ^ 2 := by
  set μ := 𝔼 y, φ y
  have hnn : 0 ≤ 𝔼 x, (φ x - μ) ^ 2 := expect_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand : (fun x ↦ (φ x - μ) ^ 2) = fun x ↦ φ x ^ 2 - (2 * μ * φ x - μ ^ 2) := by
    ext x; ring
  rw [hexpand, expect_sub_distrib, expect_sub_distrib, ← mul_expect,
    expect_const univ_nonempty] at hnn
  change 0 ≤ (𝔼 x, φ x ^ 2) - (2 * μ * μ - μ ^ 2) at hnn
  linarith

/-- Difference of $L^1$ norms of subset projections is bounded by the $L^2$ Fourier mass on
`U \ P(U')`. -/
public theorem abs_expect_abs_projAvg_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) {U' U : Finset ι} (hU' : U' ⊆ U) :
    |(𝔼 x, |projAvg U f x|) - (𝔼 x, |projAvg U' f x|)| ≤
      Real.sqrt (∑ S with S ⊆ U ∧ ¬(S ⊆ U'), fourierCoeff f S ^ 2) := by
  let diffFn (x : ι → Bool) : ℝ := projAvg U f x - projAvg U' f x
  have hdiff_l2 : (𝔼 x, diffFn x ^ 2) =
      ∑ S with S ⊆ U ∧ ¬(S ⊆ U'), fourierCoeff f S ^ 2 := by
    rw [expect_sq_eq_sum_fourierCoeff_sq]
    have hfc (S : Finset ι) :
        fourierCoeff diffFn S = if S ⊆ U ∧ ¬(S ⊆ U') then fourierCoeff f S else 0 := by
      have hlin : fourierCoeff diffFn S =
          fourierCoeff (projAvg U f) S - fourierCoeff (projAvg U' f) S := by
        simp [diffFn, fourierCoeff, sub_mul, expect_sub_distrib]
      rw [hlin, fourierCoeff_subsetProjection, fourierCoeff_subsetProjection]
      by_cases hSU : S ⊆ U
      · by_cases hSU' : S ⊆ U' <;> simp [hSU, hSU']
      · have hnotU' : ¬(S ⊆ U') := fun h ↦ hSU (h.trans hU')
        simp [hSU, hnotU']
    simp_rw [hfc, ite_pow, zero_pow two_ne_zero, ← sum_filter]
  have hl1 : |(𝔼 x, |projAvg U f x|) - (𝔼 x, |projAvg U' f x|)| ≤ 𝔼 x, |diffFn x| := by
    rw [← expect_sub_distrib]
    exact (abs_expect_le _ _).trans (expect_le_expect fun x _ ↦ abs_abs_sub_abs_le _ _)
  have hcs : 𝔼 x, |diffFn x| ≤ Real.sqrt (𝔼 x, diffFn x ^ 2) := by
    have hsq := sq_expect_le_expect_sq (fun x ↦ |diffFn x|)
    simp only [sq_abs] at hsq
    have hnn : 0 ≤ 𝔼 x, |diffFn x| := expect_nonneg fun _ _ ↦ abs_nonneg _
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq
  rw [← hdiff_l2]
  exact hl1.trans hcs

/-- Lemma 4.15 (`lemma:small-mass-loss-okay`, `main-no-comments.tex:871-888`): if `T' ⊆ T` captures
all but at most `ε² / 4` (`0 ≤ ε`) of the squared Fourier mass of `f` on subsets of `T`, then the
maximum correlation of `f` with `k`-juntas on `T'` differs from its maximum correlation with
`k`-juntas on `T` by at most `ε`. -/
public theorem lemma_small_mass_loss_okay {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (k : ℕ) {T T' : Finset ι} (hsub : T' ⊆ T)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hmass : (∑ S with S ⊆ T, fourierCoeff f S ^ 2) - ε ^ 2 / 4 ≤
      ∑ S with S ⊆ T', fourierCoeff f S ^ 2) :
    |corrWithClass f (juntasOn T k) - corrWithClass f (juntasOn T' k)| ≤ ε := by
  classical
  have hmono_set : juntasOn T' k ⊆ juntasOn T k := juntasOn_mono hsub le_rfl
  have hbdd (W : Finset ι) : BddAbove ((fun g ↦ corr f (toRealSign g)) '' juntasOn W k) :=
    Set.Finite.bddAbove ((Set.toFinite (juntasOn W k)).image _)
  have hle : corrWithClass f (juntasOn T' k) ≤ corrWithClass f (juntasOn T k) :=
    csSup_le_csSup (hbdd T) ((juntasOn_nonempty T' k).image _) (Set.image_mono hmono_set)
  obtain ⟨g₀, hg₀_mem, hg₀_max⟩ := Set.Finite.exists_maximalFor
    (fun g ↦ corr f (toRealSign g)) (juntasOn T k) (Set.toFinite _) (juntasOn_nonempty T k)
  have hsup_T : corrWithClass f (juntasOn T k) ≤ corr f (toRealSign g₀) := by
    refine csSup_le ((juntasOn_nonempty T k).image _) ?_
    rintro _ ⟨g, hg, rfl⟩
    by_contra hlt
    exact not_lt.mpr (hg₀_max hg (le_of_not_ge hlt)) (lt_of_not_ge hlt)
  obtain ⟨U, hUT, hUk, hg₀_dep⟩ := hg₀_mem
  have hcorr_U : corr f (toRealSign g₀) ≤ 𝔼 x, |projAvg U f x| :=
    expect_mul_signVal_le_expect_abs_subsetProjection f hg₀_dep
  set U' := U ∩ T'
  have hU'_mem : signRound (projAvg U' f) ∈ juntasOn T' k :=
    ⟨U', inter_subset_right, (card_le_card inter_subset_left).trans hUk,
      (claim_maximum_correlation_junta f U').1⟩
  have hsup_T' : (𝔼 x, |projAvg U' f x|) ≤ corrWithClass f (juntasOn T' k) := by
    rw [← (claim_maximum_correlation_junta f U').2.1]
    exact le_csSup (hbdd T') ⟨signRound (projAvg U' f), hU'_mem, rfl⟩
  have hdiff_proj := abs_expect_abs_projAvg_sub_le f (inter_subset_left : U' ⊆ U)
  have hsub_mass :
      (∑ S with S ⊆ U ∧ ¬(S ⊆ U'), fourierCoeff f S ^ 2) ≤ ε ^ 2 / 4 := by
    have hfilt_sub : (univ.filter fun S : Finset ι ↦ S ⊆ U ∧ ¬(S ⊆ U')) ⊆
        univ.filter (fun S : Finset ι ↦ S ⊆ T ∧ ¬(S ⊆ T')) := by
      intro S hS
      obtain ⟨_, hSU, hnotU'⟩ := mem_filter.mp hS
      refine mem_filter.mpr ⟨mem_univ S, hSU.trans hUT, fun hST' ↦ hnotU' (subset_inter hSU hST')⟩
    have hsplit : (∑ S with S ⊆ T', fourierCoeff f S ^ 2) +
        (∑ S with S ⊆ T ∧ ¬(S ⊆ T'), fourierCoeff f S ^ 2) =
        ∑ S with S ⊆ T, fourierCoeff f S ^ 2 := by
      have heq1 : (univ.filter fun S : Finset ι ↦ S ⊆ T') =
          (univ.filter fun S : Finset ι ↦ S ⊆ T).filter (· ⊆ T') := by
        ext S; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h ↦ ⟨h.trans hsub, h⟩, fun h ↦ h.2⟩
      have heq2 : (univ.filter fun S : Finset ι ↦ S ⊆ T ∧ ¬(S ⊆ T')) =
          (univ.filter fun S : Finset ι ↦ S ⊆ T).filter (fun S ↦ ¬(S ⊆ T')) := by
        ext S; simp
      rw [heq1, heq2, sum_filter_add_sum_filter_not]
    have hle_tot :=
      sum_le_sum_of_subset_of_nonneg hfilt_sub fun S _ _ ↦ sq_nonneg (fourierCoeff f S)
    linarith
  have hsqrt_le : Real.sqrt (∑ S with S ⊆ U ∧ ¬(S ⊆ U'), fourierCoeff f S ^ 2) ≤ ε / 2 := by
    calc Real.sqrt (∑ S with S ⊆ U ∧ ¬(S ⊆ U'), fourierCoeff f S ^ 2)
        ≤ Real.sqrt (ε ^ 2 / 4) := Real.sqrt_le_sqrt hsub_mass
      _ = ε / 2 := by
          rw [show ε ^ 2 / 4 = (ε / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  have h1 := (le_abs_self _).trans (hdiff_proj.trans hsqrt_le)
  linarith

/-! ### Algorithm 3 (`algReduceOracles`), Claim 4.14, and Lemma 4.13 -/

/-- Number of coordinate-sampling rounds `⌈60 * (k + log(2/δ)) / ε²⌉₊ + 1` in Algorithm 3
(`alg:reduce-number-of-oracles`, `main-no-comments.tex:777`). -/
@[expose] public noncomputable def pruneRoundCount (k : ℕ) (ε δ : ℝ) : ℕ :=
  Nat.ceil (60 * ((k : ℝ) + Real.log (2 / δ)) / ε ^ 2) + 1

/-- `pruneRoundCount k ε δ` is always at least `1`. -/
public theorem pruneRoundCount_pos (k : ℕ) (ε δ : ℝ) : 1 ≤ pruneRoundCount k ε δ :=
  Nat.le_add_left 1 _

/-- Lower bound on `pruneRoundCount k ε δ` from any natural bound on its ceiling argument. -/
public theorem pruneRoundCount_ge_of_le {k n : ℕ} {ε δ : ℝ}
    (h : (n : ℝ) ≤ 60 * ((k : ℝ) + Real.log (2 / δ)) / ε ^ 2) :
    n ≤ pruneRoundCount k ε δ := by
  have hn : n ≤ ⌈60 * ((k : ℝ) + Real.log (2 / δ)) / ε ^ 2⌉₊ := by
    exact_mod_cast h.trans (Nat.le_ceil _)
  exact hn.trans (Nat.le_succ _)

/-- Real-cast upper bound on `pruneRoundCount k ε δ`. -/
public theorem pruneRoundCount_cast_le_max_add_two (k : ℕ) (ε δ : ℝ) :
    (pruneRoundCount k ε δ : ℝ) ≤
      max 0 (60 * ((k : ℝ) + Real.log (2 / δ)) / ε ^ 2) + 2 := by
  rw [pruneRoundCount, Nat.cast_add, Nat.cast_one]
  set x := 60 * ((k : ℝ) + Real.log (2 / δ)) / ε ^ 2
  rcases le_or_gt x 0 with hx0 | hx_pos
  · rw [Nat.ceil_eq_zero.mpr hx0, Nat.cast_zero]
    linarith [le_max_left 0 x]
  · linarith [(Nat.ceil_lt_add_one hx_pos.le).le, le_max_right 0 x]

/-- Worst-case per-round `WithCoordAlg` query bound of Algorithm 3. -/
@[expose] public noncomputable def pruneRoundQueryBound (m k : ℕ) (ε δ : ℝ) : ℕ :=
  let ε_eff := min 2 ε
  let m_rounds := pruneRoundCount k ε_eff δ
  let ε_acc := ε_eff ^ 2 / (96 * max 1 (m : ℝ))
  let δ_round := δ / (2 * (m_rounds : ℝ))
  let δ_imp := ε_acc / (8 * ((lambdaCoordHorizon k : ℝ) + 1))
  let R_imp := samplingInnerReps m δ_imp
  lambdaCoordEvalCount k m (ε_acc / 2) δ_round * (m + m ^ 2 * R_imp + 1)

/-- Single round of Algorithm 3 (`main-no-comments.tex:779-789`): given the already-selected
oracle index set `chosen : Finset (Fin m)`, samples `z` on `chosen`, estimates `λ` on the remaining
oracles via `algLambdaEstimate`, and adds one proportionally sampled oracle index. -/
public noncomputable def algReduceOraclesStep {ι : Type} [Fintype ι] [DecidableEq ι]
    (m k : ℕ) (ε δ : ℝ) (chosen : Finset (Fin m)) :
    WithCoordAlg ι m (Finset (Fin m)) :=
  let rem := (univ : Finset (Fin m)) \ chosen
  let k' := #rem
  if hk'0 : k' = 0 then
    pure chosen
  else
    let e : Fin k' ↪o Fin m := rem.orderEmbOfFin rfl
    let ε_eff := min 2 ε
    let m_rounds := pruneRoundCount k ε_eff δ
    let ε_acc := ε_eff ^ 2 / (96 * max 1 (m : ℝ))
    let δ_round := δ / (2 * (m_rounds : ℝ))
    let δ_imp := ε_acc / (8 * ((lambdaCoordHorizon k : ℝ) + 1))
    let R_imp := samplingInnerReps m δ_imp
    let Q_grid := Nat.ceil (96 * max 1 (m : ℝ) / ε_eff ^ 2) + 1
    have hne : Nonempty (Fin k') := ⟨⟨0, Nat.pos_of_ne_zero hk'0⟩⟩
    sampleUniform (Fin m → Bool) >>= fun zFull ↦
      let A_round : (Fin k' → Bool) → WithCoordAlg ι m Bool :=
        fun x ↦ algImplicitJunta m R_imp (embedCoord e x zFull)
      algLambdaEstimate A_round k (ε_acc / 2) δ_round >>= fun lamEst ↦
        (fun r_pick ↦ insert (e r_pick) chosen) <$>
          @sampleProportional _ _ (Fin k') _ hne lamEst Q_grid

/-- Iterate `algReduceOraclesStep` for `t` sequential rounds. -/
public noncomputable def algReduceOraclesLoop {ι : Type} [Fintype ι] [DecidableEq ι]
    (m k : ℕ) (ε δ : ℝ) : ℕ → Finset (Fin m) → WithCoordAlg ι m (Finset (Fin m))
  | 0, chosen => pure chosen
  | t + 1, chosen =>
    algReduceOraclesStep m k ε δ chosen >>= fun chosen' ↦
      algReduceOraclesLoop m k ε δ t chosen'

/-- Algorithm 3 (`alg:reduce-number-of-oracles`, `main-no-comments.tex:770-795`): prunes `m`
coordinate oracles down to a subset `chosen : Finset (Fin m)` of size at most
`pruneRoundCount k (min 2 ε) δ` (`= O((k + log(1/δ)) / ε²)`). -/
public noncomputable def algReduceOracles {ι : Type} [Fintype ι] [DecidableEq ι]
    (m k : ℕ) (ε δ : ℝ) : WithCoordAlg ι m (Finset (Fin m)) :=
  algReduceOraclesLoop m k ε δ (pruneRoundCount k (min 2 ε) δ) ∅

/-- Expected squared `U`-Fourier coefficient under random restriction along `embedCoord e x zFull`
(`main-no-comments.tex:837-839`). -/
public theorem expect_fourierCoeff_embedCoord_sq {m k' : ℕ}
    {e : Fin k' → Fin m} (he : Function.Injective e)
    (g : (Fin m → Bool) → ℝ) (U : Finset (Fin k')) :
    (𝔼 zFull : Fin m → Bool,
      fourierCoeff (fun x : Fin k' → Bool ↦ g (embedCoord e x zFull)) U ^ 2) =
    ∑ W : Finset (Fin m) with (univ.filter fun r : Fin k' ↦ e r ∈ W) = U,
      fourierCoeff g W ^ 2 := by
  set rem : Finset (Fin m) := univ.image e
  let projW (W : Finset (Fin m)) : Finset (Fin k') := univ.filter fun r ↦ e r ∈ W
  have hproj_img (W : Finset (Fin m)) : (projW W).image e = W ∩ rem := by
    ext u
    simp only [projW, rem, mem_image, mem_filter, mem_univ, true_and, mem_inter]
    exact ⟨by rintro ⟨r, hrW, rfl⟩; exact ⟨hrW, r, rfl⟩,
      by rintro ⟨huW, r, rfl⟩; exact ⟨r, huW, rfl⟩⟩
  have hchi_split (W : Finset (Fin m)) (x : Fin k' → Bool) (zFull : Fin m → Bool) :
      chi ℝ W (embedCoord e x zFull) = chi ℝ (projW W) x * chi ℝ (W \ rem) zFull := by
    conv_lhs => rw [← inter_union_sdiff W rem]
    rw [chi_union disjoint_inf_sdiff, ← hproj_img W]
    congr 1
    · rw [chi_eq_prod_signVal, chi_eq_prod_signVal, prod_image he.injOn]
      exact prod_congr rfl fun r _ ↦ by simp [embedCoord_apply_jFn he]
    · refine prod_congr rfl fun u hu ↦ ?_
      rw [embedCoord_apply_not_mem e x zFull (mem_sdiff.mp hu).2]
  have hfc_z (zFull : Fin m → Bool) :
      fourierCoeff (fun x : Fin k' → Bool ↦ g (embedCoord e x zFull)) U =
        ∑ W with projW W = U, fourierCoeff g W * chi ℝ (W \ rem) zFull := by
    have hexp (y : Fin m → Bool) : g y = ∑ W, fourierCoeff g W * chi ℝ W y :=
      (sum_fourierCoeff_mul_chi g y).symm
    change (𝔼 x : Fin k' → Bool, g (embedCoord e x zFull) * chi ℝ U x) = _
    conv_lhs =>
      arg 2; ext x; rw [hexp (embedCoord e x zFull), sum_mul]
    rw [expect_sum_comm]
    have hterm (W : Finset (Fin m)) :
        (𝔼 x : Fin k' → Bool,
          fourierCoeff g W * chi ℝ W (embedCoord e x zFull) * chi ℝ U x) =
        if projW W = U then fourierCoeff g W * chi ℝ (W \ rem) zFull else 0 := by
      simp_rw [hchi_split W]
      have hpull :
          (fun x : Fin k' → Bool ↦
            fourierCoeff g W * (chi ℝ (projW W) x * chi ℝ (W \ rem) zFull) * chi ℝ U x) =
          fun x ↦ (fourierCoeff g W * chi ℝ (W \ rem) zFull) * (chi ℝ (projW W) x * chi ℝ U x) := by
        ext x; ring
      rw [hpull, ← mul_expect]
      change (fourierCoeff g W * chi ℝ (W \ rem) zFull) * fourierCoeff (chi ℝ (projW W)) U = _
      by_cases hWU : projW W = U
      · simp [hWU, fourierCoeff_chi]
      · simp [hWU, fourierCoeff_chi]
    simp_rw [hterm, ← sum_filter]
  simp_rw [hfc_z, sq, sum_mul, mul_sum]
  rw [expect_sum_comm]
  refine sum_congr rfl fun W₁ hW₁ ↦ ?_
  rw [expect_sum_comm]
  rw [sum_eq_single W₁]
  · have hpull :
        (fun zFull : Fin m → Bool ↦
          fourierCoeff g W₁ * chi ℝ (W₁ \ rem) zFull *
            (fourierCoeff g W₁ * chi ℝ (W₁ \ rem) zFull)) =
        fun zFull ↦ fourierCoeff g W₁ ^ 2 *
          (chi ℝ (W₁ \ rem) zFull * chi ℝ (W₁ \ rem) zFull) := by
      ext zFull; ring
    rw [hpull, ← mul_expect]
    change fourierCoeff g W₁ ^ 2 * fourierCoeff (chi ℝ (W₁ \ rem)) (W₁ \ rem) = _
    simp [fourierCoeff_chi, sq]
  · intro W₂ hW₂ hne
    have hpull :
        (fun zFull : Fin m → Bool ↦
          fourierCoeff g W₁ * chi ℝ (W₁ \ rem) zFull *
            (fourierCoeff g W₂ * chi ℝ (W₂ \ rem) zFull)) =
        fun zFull ↦ (fourierCoeff g W₁ * fourierCoeff g W₂) *
          (chi ℝ (W₁ \ rem) zFull * chi ℝ (W₂ \ rem) zFull) := by
      ext zFull; ring
    rw [hpull, ← mul_expect]
    change (fourierCoeff g W₁ * fourierCoeff g W₂) *
      fourierCoeff (chi ℝ (W₁ \ rem)) (W₂ \ rem) = 0
    have hsdiff_ne : W₂ \ rem ≠ W₁ \ rem := by
      intro heq_sd
      apply hne
      have hinter_eq : W₂ ∩ rem = W₁ ∩ rem := by
        rw [← hproj_img W₂, ← hproj_img W₁]
        have h2 : projW W₂ = U := (mem_filter.mp hW₂).2
        have h1 : projW W₁ = U := (mem_filter.mp hW₁).2
        rw [h2, h1]
      rw [← inter_union_sdiff W₂ rem, ← inter_union_sdiff W₁ rem, hinter_eq, heq_sd]
    simp [fourierCoeff_chi, Ne.symm hsdiff_ne]
  · intro hnot; exact absurd hW₁ hnot

/-- Worst-case query bound and output cardinality / subset invariant of `algReduceOracles`. -/
public theorem algReduceOracles_query_and_card {ι : Type} [Fintype ι] [DecidableEq ι]
    (m k : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let m_rounds := pruneRoundCount k (min 2 ε) δ
    ProbOracleComp.IsQueryBounded (algReduceOracles (ι := ι) m k ε δ)
        (m_rounds * pruneRoundQueryBound m k ε δ) ∧
      ∀ (f : (ι → Bool) → Bool) (jFn : Fin m → ι) (chosen : Finset (Fin m)),
        evalWithCoord (algReduceOracles m k ε δ) f jFn chosen ≠ 0 →
          #chosen ≤ m_rounds := by
  intro m_rounds
  have hε_eff : 0 < min 2 ε := lt_min (by norm_num) hε
  have hstep_q (chosen : Finset (Fin m)) :
      ProbOracleComp.IsQueryBounded (algReduceOraclesStep (ι := ι) m k ε δ chosen)
        (pruneRoundQueryBound m k ε δ) := by
    dsimp [algReduceOraclesStep]
    split_ifs with hk'0
    · exact (OracleComp.IsCostBounded.pure chosen 0).mono (Nat.zero_le _)
    · set rem := (univ : Finset (Fin m)) \ chosen
      set k' := #rem
      have hk'_le_m : k' ≤ m := by simpa using card_le_univ rem
      set ε_eff := min 2 ε
      set ε_acc := ε_eff ^ 2 / (96 * max 1 (m : ℝ))
      have hε_acc : 0 < ε_acc := by positivity
      set δ_round := δ / (2 * (m_rounds : ℝ))
      have hδ_round : 0 < δ_round := by dsimp [δ_round, m_rounds, pruneRoundCount]; positivity
      set δ_imp := ε_acc / (8 * ((lambdaCoordHorizon k : ℝ) + 1))
      set R_imp := samplingInnerReps m δ_imp
      set Q_grid := Nat.ceil (96 * max 1 (m : ℝ) / ε_eff ^ 2) + 1
      have hne : Nonempty (Fin k') := ⟨⟨0, Nat.pos_of_ne_zero hk'0⟩⟩
      let e : Fin k' ↪o Fin m := rem.orderEmbOfFin rfl
      have hAq (zFull : Fin m → Bool) (x : Fin k' → Bool) :
          ProbOracleComp.IsQueryBounded
            (algImplicitJunta (ι := ι) m R_imp (embedCoord e x zFull))
            (m + m ^ 2 * R_imp + 1) :=
        (isQueryBounded_algSampling m R_imp _).bind fun y ↦ isQueryBounded_queryFnCoord y
      have hmono_eval :
          lambdaCoordEvalCount k k' (ε_acc / 2) δ_round * (m + m ^ 2 * R_imp + 1) ≤
            pruneRoundQueryBound m k ε δ :=
        Nat.mul_le_mul_right _
          (lambdaCoordEvalCount_mono_k' k hk'_le_m (by positivity) hδ_round)
      have hinner := (isQueryBounded_sampleUniform (Fin m → Bool)).bind fun zFull ↦
        (isQueryBounded_algLambdaEstimate (hAq zFull) k (ε_acc / 2) δ_round).bind fun lamEst ↦
          isQueryBounded_map (fun r_pick ↦ insert (e r_pick) chosen)
            (@isQueryBounded_sampleProportional _ _ (Fin k') _ hne lamEst Q_grid)
      exact hinner.mono (by omega)
  have hloop_q : ∀ (t : ℕ) (chosen : Finset (Fin m)),
      ProbOracleComp.IsQueryBounded (algReduceOraclesLoop (ι := ι) m k ε δ t chosen)
        (t * pruneRoundQueryBound m k ε δ) := by
    intro t; induction t with
    | zero =>
      intro chosen; simpa [algReduceOraclesLoop] using OracleComp.IsCostBounded.pure chosen 0
    | succ t ih =>
      intro chosen
      dsimp [algReduceOraclesLoop]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (t * pruneRoundQueryBound m k ε δ)]
      exact (hstep_q chosen).bind fun chosen' ↦ ih chosen'
  have hstep_card (f : (ι → Bool) → Bool) (jFn : Fin m → ι)
      (c c' : Finset (Fin m))
      (hsupp : evalWithCoord (algReduceOraclesStep m k ε δ c) f jFn c' ≠ 0) :
      #c' ≤ #c + 1 := by
    dsimp [algReduceOraclesStep] at hsupp
    split_ifs at hsupp with hk'0
    · rw [evalWithCoord_pure, PMF.pure_apply] at hsupp
      split_ifs at hsupp with heq
      · subst heq; omega
      · exact absurd rfl hsupp
    · simp only [evalWithCoord_bind, evalWithCoord_map,
        PMF.bind_apply, PMF.map_apply] at hsupp
      by_contra hgt
      apply hsupp
      refine tsum_eq_zero_iff.mpr fun zFull ↦ mul_eq_zero_of_right _ ?_
      refine tsum_eq_zero_iff.mpr fun lamEst ↦ mul_eq_zero_of_right _ ?_
      refine tsum_eq_zero_iff.mpr fun r_pick ↦ ?_
      split_ifs with heq
      · subst heq
        exact absurd (card_insert_le _ c) hgt
      · rfl
  have hloop_card (f : (ι → Bool) → Bool) (jFn : Fin m → ι) :
      ∀ (t : ℕ) (c c' : Finset (Fin m)),
        evalWithCoord (algReduceOraclesLoop m k ε δ t c) f jFn c' ≠ 0 →
          #c' ≤ #c + t := by
    intro t; induction t with
    | zero =>
      intro c c' hsupp
      simp only [algReduceOraclesLoop, evalWithCoord_pure, PMF.pure_apply] at hsupp
      split_ifs at hsupp with heq
      · subst heq; omega
      · exact absurd rfl hsupp
    | succ t ih =>
      intro c c' hsupp
      simp only [algReduceOraclesLoop, evalWithCoord_bind, PMF.bind_apply] at hsupp
      have hex : ∃ c₁, evalWithCoord (algReduceOraclesStep m k ε δ c) f jFn c₁ ≠ 0 ∧
          evalWithCoord (algReduceOraclesLoop m k ε δ t c₁) f jFn c' ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hsupp
        refine tsum_eq_zero_iff.mpr fun c₁ ↦ ?_
        by_cases h1 : evalWithCoord (algReduceOraclesStep m k ε δ c) f jFn c₁ = 0
        · rw [h1, zero_mul]
        · rw [hall c₁ h1, mul_zero]
      obtain ⟨c₁, hc₁, hc'⟩ := hex
      have h1 := hstep_card f jFn c c₁ hc₁
      have h2 := ih c₁ c' hc'
      omega
  refine ⟨hloop_q m_rounds ∅, fun f jFn chosen hsupp ↦ ?_⟩
  simpa using hloop_card f jFn m_rounds ∅ chosen hsupp

/-- Claim 4.14 (`claim:Sprime-correctness`, `main-no-comments.tex:814-868`): for any coordinate
subset `T ⊆ univ.image jFn` of size `#T ≤ k`, running `algReduceOracles m k ε δ` against exact
coordinate oracles `jFn` returns `chosen : Finset (Fin m)` (`S' = chosen.image jFn`) such that
with probability at least `1 - δ` (at least `1 - δ/2` on the `λ`-estimation accuracy event `E`,
which holds with probability at least `1 - δ/2`), either `T ⊆ S'` or `T' = T ∩ S'` captures all
but at most `ε² / 4` of the Fourier mass of `f` on `T`. -/
public theorem claim_Sprime_correctness {ι : Type} [Fintype ι] [DecidableEq ι]
    {m k : ℕ} (f : (ι → Bool) → Bool) {jFn : Fin m → ι} (hinj : Function.Injective jFn)
    {T : Finset ι} (hTS : T ⊆ univ.image jFn) (hTk : #T ≤ k)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ((evalWithCoord (algReduceOracles m k ε δ) f jFn).toOuterMeasure
      {chosen : Finset (Fin m) |
        ¬(T ⊆ chosen.image jFn ∨
          (∑ S with S ⊆ T, fourierCoeff (toRealSign f) S ^ 2) - ε ^ 2 / 4 ≤
            ∑ S with S ⊆ T ∩ chosen.image jFn, fourierCoeff (toRealSign f) S ^ 2)}).toReal ≤
      δ := by
  set F := toRealSign f
  set g := implicitJunta f jFn
  set T_idx : Finset (Fin m) := univ.filter fun r ↦ jFn r ∈ T
  have hT_img : T_idx.image jFn = T := by
    ext i
    simp only [T_idx, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr,
      fun hiT ↦ by
        obtain ⟨r, _, rfl⟩ := mem_image.mp (hTS hiT)
        exact ⟨r, hiT, rfl⟩⟩
  have hT_idx_k : #T_idx ≤ k := by
    rwa [← hT_img, card_image_of_injective T_idx hinj] at hTk
  have hmass_eq (W' : Finset (Fin m)) :
      (∑ W with W ⊆ W', fourierCoeff g W ^ 2) =
        ∑ S with S ⊆ W'.image jFn, fourierCoeff F S ^ 2 := by
    have himg_filt :
        (univ.filter fun S : Finset ι ↦ S ⊆ W'.image jFn) =
          (univ.filter fun W : Finset (Fin m) ↦ W ⊆ W').image (fun W ↦ W.image jFn) := by
      ext S; simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hSW'
        refine ⟨univ.filter fun r ↦ jFn r ∈ S, fun r hr ↦ ?_, ?_⟩
        · obtain ⟨r', hr'W', heq⟩ := mem_image.mp (hSW' (mem_filter.mp hr).2)
          exact hinj heq ▸ hr'W'
        · ext i
          simp only [mem_image, mem_filter, mem_univ, true_and]
          exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr,
            fun hiS ↦ by
              obtain ⟨r, _, rfl⟩ := mem_image.mp (hSW' hiS)
              exact ⟨r, hiS, rfl⟩⟩
      · rintro ⟨W, hWW', rfl⟩
        exact image_subset_image hWW'
    have hinj_set : Function.Injective (fun W : Finset (Fin m) ↦ W.image jFn) :=
      fun W₁ W₂ h ↦ by
        ext r
        have := Finset.ext_iff.mp h (jFn r)
        simpa [hinj.eq_iff] using this
    rw [himg_filt, sum_image hinj_set.injOn]
    exact sum_congr rfl fun W _ ↦ by rw [fourierCoeff_implicitJunta f hinj W]
  have hinter_img (c : Finset (Fin m)) :
      (T_idx ∩ c).image jFn = T ∩ c.image jFn := by
    rw [image_inter T_idx c hinj, hT_img]
  let Goal : Set (Finset (Fin m)) :=
    {c | T_idx ⊆ c ∨
      (∑ W with W ⊆ T_idx, fourierCoeff g W ^ 2) - ε ^ 2 / 4 ≤
        ∑ W with W ⊆ T_idx ∩ c, fourierCoeff g W ^ 2}
  have hgoal_sub :
      {chosen : Finset (Fin m) |
        ¬(T ⊆ chosen.image jFn ∨
          (∑ S with S ⊆ T, fourierCoeff F S ^ 2) - ε ^ 2 / 4 ≤
            ∑ S with S ⊆ T ∩ chosen.image jFn, fourierCoeff F S ^ 2)} ⊆ Goalᶜ := by
    intro c hc hG
    apply hc
    rcases hG with hsub | hmass
    · left; rw [← hT_img]; exact image_subset_image hsub
    · right
      rwa [hmass_eq T_idx, hT_img, hmass_eq (T_idx ∩ c), hinter_img c] at hmass
  by_cases hδ1 : 1 ≤ δ
  · have hle1 :
        ((evalWithCoord (algReduceOracles m k ε δ) f jFn).toOuterMeasure
          {chosen : Finset (Fin m) |
            ¬(T ⊆ chosen.image jFn ∨
              (∑ S with S ⊆ T, fourierCoeff F S ^ 2) - ε ^ 2 / 4 ≤
                ∑ S with S ⊆ T ∩ chosen.image jFn, fourierCoeff F S ^ 2)}).toReal ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top
        (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)).trans_eq ENNReal.toReal_one
    exact hle1.trans hδ1
  · push Not at hδ1
    by_cases hε2 : 2 < ε
    · have hparseval : ∑ S with S ⊆ T, fourierCoeff F S ^ 2 ≤ 1 := by
        calc ∑ S with S ⊆ T, fourierCoeff F S ^ 2
            ≤ ∑ S : Finset ι, fourierCoeff F S ^ 2 :=
              sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
          _ = 𝔼 x, F x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq F).symm
          _ = 1 := by simp [F]
      have hempty_bad :
          {chosen : Finset (Fin m) |
            ¬(T ⊆ chosen.image jFn ∨
              (∑ S with S ⊆ T, fourierCoeff F S ^ 2) - ε ^ 2 / 4 ≤
                ∑ S with S ⊆ T ∩ chosen.image jFn, fourierCoeff F S ^ 2)} = ∅ := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        right
        have hnn : 0 ≤ ∑ S with S ⊆ T ∩ c.image jFn, fourierCoeff F S ^ 2 :=
          sum_nonneg fun _ _ ↦ sq_nonneg _
        have hgt1 : 1 < ε ^ 2 / 4 := by nlinarith
        linarith
      rw [hempty_bad]
      simp [hδ.le]
    · push Not at hε2
      have hε_eff_eq : min 2 ε = ε := min_eq_right hε2
      set ε_eff := min 2 ε
      have hε_eff : 0 < ε_eff := hε_eff_eq.symm ▸ hε
      set m_rounds := pruneRoundCount k ε_eff δ
      set ε_acc := ε_eff ^ 2 / (96 * max 1 (m : ℝ))
      have hε_acc : 0 < ε_acc := by positivity
      set δ_round := δ / (2 * (m_rounds : ℝ))
      have hδ_round : 0 < δ_round := by dsimp [δ_round, m_rounds, pruneRoundCount]; positivity
      set δ_imp := ε_acc / (8 * ((lambdaCoordHorizon k : ℝ) + 1))
      have hδ_imp : 0 < δ_imp := by positivity
      set R_imp := samplingInnerReps m δ_imp
      set Q_grid := Nat.ceil (96 * max 1 (m : ℝ) / ε_eff ^ 2) + 1
      let stepWithBad (c : Finset (Fin m)) : PMF (Finset (Fin m) × Bool) :=
        let rem := (univ : Finset (Fin m)) \ c
        let k' := #rem
        if hk'0 : k' = 0 then
          PMF.pure (c, false)
        else
          let e : Fin k' ↪o Fin m := rem.orderEmbOfFin rfl
          have hne : Nonempty (Fin k') := ⟨⟨0, Nat.pos_of_ne_zero hk'0⟩⟩
          (PMF.uniformOfFintype (Fin m → Bool)).bind fun zFull ↦
            let f_z : (Fin k' → Bool) → ℝ := fun x ↦ g (embedCoord e x zFull)
            let A_round : (Fin k' → Bool) → WithCoordAlg ι m Bool :=
              fun x ↦ algImplicitJunta m R_imp (embedCoord e x zFull)
            (evalWithCoord (algLambdaEstimate A_round k (ε_acc / 2) δ_round) f jFn).bind
              fun lamEst ↦
                let b' : Bool := decide (¬∀ r : Fin k', |lamEst r - lambdaCoord k r f_z| ≤ ε_acc)
                (evalWithCoord (@sampleProportional _ _ (Fin k') _ hne lamEst Q_grid) f jFn).map
                  fun r_pick ↦ (insert (e r_pick) c, b')
      have hstep_fst (c : Finset (Fin m)) :
          (stepWithBad c).map Prod.fst =
            evalWithCoord (algReduceOraclesStep m k ε δ c) f jFn := by
        dsimp [stepWithBad, algReduceOraclesStep]
        split_ifs with hk'0
        · simp [evalWithCoord_pure]
        · simp only [evalWithCoord_bind, evalWithCoord_map, evalWithCoord_sampleUniform,
            PMF.map_bind, PMF.map_comp, Function.comp_def]
          rfl
      have hloop_eq : ∀ (t : ℕ) (c : Finset (Fin m)) (bad : Bool),
          (runChainWithBad stepWithBad t (c, bad)).map Prod.fst =
            evalWithCoord (algReduceOraclesLoop m k ε δ t c) f jFn := by
        intro t; induction t with
        | zero =>
          intro c _; simp [runChainWithBad, algReduceOraclesLoop, evalWithCoord_pure]
        | succ t ih =>
          intro c bad
          simp only [runChainWithBad, PMF.map_bind, algReduceOraclesLoop]
          have hrhs : evalWithCoord
              (algReduceOraclesStep m k ε δ c >>= algReduceOraclesLoop m k ε δ t) f jFn =
              (evalWithCoord (algReduceOraclesStep m k ε δ c) f jFn).bind fun c' ↦
                evalWithCoord (algReduceOraclesLoop m k ε δ t c') f jFn :=
            evalWithCoord_bind _ _ _ _
          rw [hrhs, ← hstep_fst c, PMF.bind_map, Function.comp_def]
          congr 1; funext ⟨c', b'⟩; dsimp only
          exact ih c' (bad || b')
      let cnt (c : Finset (Fin m)) : ℕ := #(T_idx ∩ c)
      have hstep_sub (c c' : Finset (Fin m)) (b' : Bool)
          (hsupp : stepWithBad c (c', b') ≠ 0) : c ⊆ c' := by
        dsimp [stepWithBad] at hsupp
        split_ifs at hsupp with hk'0
        · simp only [PMF.pure_apply, Prod.mk.injEq] at hsupp
          split_ifs at hsupp with heq
          · exact heq.1 ▸ Subset.rfl
          · exact absurd rfl hsupp
        · simp only [PMF.bind_apply, PMF.map_apply] at hsupp
          by_contra hnsub; apply hsupp
          refine tsum_eq_zero_iff.mpr fun zFull ↦ mul_eq_zero_of_right _ ?_
          refine tsum_eq_zero_iff.mpr fun lamEst ↦ mul_eq_zero_of_right _ ?_
          refine tsum_eq_zero_iff.mpr fun r_pick ↦ ?_
          split_ifs with heq
          · exact absurd ((Prod.mk.inj heq).1 ▸ subset_insert _ c) hnsub
          · rfl
      have hGoal_mono (c c' : Finset (Fin m)) (hc : c ∈ Goal)
          (hsupp : stepWithBad c (c', false) ≠ 0) : c' ∈ Goal := by
        have hsub := hstep_sub c c' false hsupp
        rcases hc with hT | hmass
        · exact Or.inl (hT.trans hsub)
        · right
          refine hmass.trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ sq_nonneg _)
          exact monotone_filter_right univ fun W _ hW ↦
            subset_inter (le_inf_iff.mp hW).1 ((le_inf_iff.mp hW).2.trans hsub)
      have hcnt_mono (c c' : Finset (Fin m)) (hsupp : stepWithBad c (c', false) ≠ 0) :
          cnt c ≤ cnt c' :=
        card_le_card fun x hx ↦
          mem_inter.mpr ⟨(mem_inter.mp hx).1, hstep_sub c c' false hsupp (mem_inter.mp hx).2⟩
      have hbad_le (c : Finset (Fin m)) :
          ((stepWithBad c).toOuterMeasure {sb | sb.2 = true}).toReal ≤ δ_round := by
        dsimp [stepWithBad]
        split_ifs with hk'0
        · have hnot : (c, false) ∉ ({sb : Finset (Fin m) × Bool | sb.2 = true} : Set _) := by simp
          rw [PMF.toOuterMeasure_pure_apply, ite_eq_right hnot, ENNReal.toReal_zero]
          exact hδ_round.le
        · set rem := (univ : Finset (Fin m)) \ c
          set k' := #rem
          let e : Fin k' ↪o Fin m := rem.orderEmbOfFin rfl
          have hne : Nonempty (Fin k') := ⟨⟨0, Nat.pos_of_ne_zero hk'0⟩⟩
          refine (toOuterMeasure_bind_le_add (PMF.uniformOfFintype (Fin m → Bool)) _ Set.univ _
            (by simp) hδ_round.le fun zFull _ ↦ ?_).trans_eq (zero_add δ_round)
          let f_z : (Fin k' → Bool) → ℝ := fun x ↦ g (embedCoord e x zFull)
          let A_round : (Fin k' → Bool) → WithCoordAlg ι m Bool :=
            fun x ↦ algImplicitJunta m R_imp (embedCoord e x zFull)
          let h_A : (Fin k' → Bool) → ℝ :=
            fun x ↦ pmfSignExpect (evalWithCoord (A_round x) f jFn)
          have hAlg_A : IsRandomizedBoundedAlg (exactCoordHandler f jFn) h_A A_round :=
            isRandomizedBoundedAlg_of_prog (exactCoordHandler f jFn) A_round
          have hAq (x : Fin k' → Bool) :
              ProbOracleComp.IsQueryBounded (A_round x) (m + m ^ 2 * R_imp + 1) :=
            (isQueryBounded_algSampling m R_imp _).bind fun y ↦ isQueryBounded_queryFnCoord y
          have hlam_sp := lemma_lambda_i_correctness hAlg_A hAq k
            (by positivity : 0 < ε_acc / 2) hδ_round
          have hdiff_lam (r : Fin k') : |lambdaCoord k r h_A - lambdaCoord k r f_z| ≤
            ε_acc / 2 := by
            have hpt_diff (x : Fin k' → Bool) : |h_A x - f_z x| ≤ 2 * δ_imp :=
              ((theorem_implicit_junta_access f hinj).2 (embedCoord e x zFull) hδ_imp le_rfl).2
            have hab := abs_lambdaCoord_sub_le k r hAlg_A.abs_le_one
              (fun x ↦ abs_implicitJunta_le_one f jFn _) hpt_diff
            have heq_rhs : 2 * ((lambdaCoordHorizon k : ℝ) + 1) * (2 * δ_imp) = ε_acc / 2 := by
              dsimp [δ_imp]
              have hne_h : ((lambdaCoordHorizon k : ℝ) + 1) ≠ 0 := by positivity
              field_simp
              ring
            linarith
          let GoodLam : Set (Fin k' → ℝ) :=
            {lamEst | ∀ r : Fin k', |lamEst r - lambdaCoord k r h_A| ≤ ε_acc / 2}
          have hGoodLam_c : GoodLamᶜ =
              {lamEst | ¬∀ r : Fin k', |lamEst r - lambdaCoord k r h_A| ≤ ε_acc / 2} := rfl
          refine (toOuterMeasure_bind_le_add _ _ GoodLam _
            (hGoodLam_c ▸ hlam_sp.2) le_rfl fun lamEst hgood ↦ ?_).trans_eq (add_zero δ_round)
          have hall_acc : ∀ r : Fin k', |lamEst r - lambdaCoord k r f_z| ≤ ε_acc := fun r ↦ by
            have h1 := hgood r
            have h2 := hdiff_lam r
            have htri := abs_add_le (lamEst r - lambdaCoord k r h_A)
              (lambdaCoord k r h_A - lambdaCoord k r f_z)
            rw [sub_add_sub_cancel] at htri
            linarith
          have hb'_false : decide (¬∀ r : Fin k', |lamEst r - lambdaCoord k r f_z| ≤ ε_acc) =
              false := decide_eq_false (not_not.mpr hall_acc)
          rw [PMF.toOuterMeasure_map_apply]
          have hempty :
              ((fun r_pick : Fin k' ↦
                (insert (e r_pick) c,
                  decide (¬∀ r : Fin k', |lamEst r - lambdaCoord k r f_z| ≤ ε_acc))) ⁻¹'
                {sb : Finset (Fin m) × Bool | sb.2 = true}) = ∅ := by
            ext r_pick
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, hb'_false, Bool.false_eq_true,
              Set.mem_empty_iff_false]
          rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
      have hprog (c : Finset (Fin m)) (hc_notG : c ∉ Goal) :
          ε_eff ^ 2 / 30 ≤ ((stepWithBad c).toOuterMeasure
            {sb | sb.2 = true ∨ sb.1 ∈ Goal ∨ cnt c + 1 ≤ cnt sb.1}).toReal := by
        have hk'0 : #(univ \ c) ≠ 0 := by
          intro h0
          apply hc_notG
          left
          intro u _
          by_contra huc
          have : u ∈ univ \ c := mem_sdiff.mpr ⟨mem_univ u, huc⟩
          rw [card_eq_zero.mp h0] at this
          exact notMem_empty u this
        dsimp [stepWithBad]
        rw [dite_eq_right hk'0]
        set rem := (univ : Finset (Fin m)) \ c
        set k' := #rem
        have hk'_le_m : k' ≤ m := by simpa using card_le_univ rem
        let e : Fin k' ↪o Fin m := rem.orderEmbOfFin rfl
        have hne : Nonempty (Fin k') := ⟨⟨0, Nat.pos_of_ne_zero hk'0⟩⟩
        set V := T_idx \ c
        set V_idx : Finset (Fin k') := univ.filter fun r ↦ e r ∈ V
        have hV_idx_k : #V_idx ≤ k := by
          have hinj_e : Function.Injective e := e.injective
          have himg_sub : V_idx.image e ⊆ T_idx := by
            intro u hu
            obtain ⟨r, hr, rfl⟩ := mem_image.mp hu
            exact (mem_sdiff.mp (mem_filter.mp hr).2).1
          rw [← card_image_of_injective V_idx hinj_e]
          exact (card_le_card himg_sub).trans hT_idx_k
        have hV_idx_k' : #V_idx ≤ k' := by simpa using card_le_univ V_idx
        let HitSet : Set (Finset (Fin m) × Bool) :=
          {sb | sb.2 = true ∨ sb.1 ∈ Goal ∨ cnt c + 1 ≤ cnt sb.1}
        have hinsert_hit (r_pick : Fin k') (hr : r_pick ∈ V_idx) (b' : Bool) :
            (insert (e r_pick) c, b') ∈ HitSet := by
          right; right
          have heV : e r_pick ∈ T_idx \ c := (mem_filter.mp hr).2
          obtain ⟨heT, he_notc⟩ := mem_sdiff.mp heV
          have hinter_ins : T_idx ∩ insert (e r_pick) c = insert (e r_pick) (T_idx ∩ c) := by
            ext u; simp only [mem_inter, mem_insert]
            exact ⟨fun ⟨huT, huc⟩ ↦ huc.elim Or.inl (fun h ↦ Or.inr ⟨huT, h⟩),
              fun h ↦ h.elim (fun hu ↦ ⟨hu ▸ heT, Or.inl hu⟩) (fun ⟨huT, huc⟩ ↦ ⟨huT, Or.inr huc⟩)⟩
          have hnot_mem : e r_pick ∉ T_idx ∩ c := fun h ↦ he_notc (mem_inter.mp h).2
          dsimp [cnt]
          rw [hinter_ins, card_insert_of_notMem hnot_mem]
        let f_z (zFull : Fin m → Bool) (x : Fin k' → Bool) : ℝ := g (embedCoord e x zFull)
        have hcond_lb (zFull : Fin m → Bool) (lamEst : Fin k' → ℝ) :
            ((1 / 6 : ℝ) * ∑ U with U.Nonempty ∧ U ⊆ V_idx, fourierCoeff (f_z zFull) U ^ 2) -
              ε_eff ^ 2 / 288 ≤
            (((evalWithCoord (@sampleProportional _ _ (Fin k') _ hne lamEst Q_grid) f jFn).map
              fun r_pick ↦
                (insert (e r_pick) c,
                  decide (¬∀ r : Fin k', |lamEst r - lambdaCoord k r (f_z zFull)| ≤ ε_acc))
              ).toOuterMeasure HitSet).toReal := by
          rw [PMF.toOuterMeasure_map_apply]
          by_cases hall_acc : ∀ r : Fin k', |lamEst r - lambdaCoord k r (f_z zFull)| ≤ ε_acc
          · have hsub_pre : (V_idx : Set (Fin k')) ⊆
                (fun r_pick : Fin k' ↦
                  (insert (e r_pick) c,
                    decide (¬∀ r : Fin k', |lamEst r - lambdaCoord k r (f_z zFull)| ≤ ε_acc))) ⁻¹'
                  HitSet :=
              fun r_pick hr ↦ hinsert_hit r_pick hr _
            refine le_trans ?_ (ENNReal.toReal_mono
              (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
              (MeasureTheory.measure_mono hsub_pre))
            have hsum_lam_ub : ∑ r : Fin k', lambdaCoord k r (f_z zFull) ≤ 2 := by
              have hpt_ub (r : Fin k') :
                  lambdaCoord k r (f_z zFull) ≤ 2 * normInf r (f_z zFull) :=
                (theorem_ninf_ub_lb k r (f_z zFull)).2
              calc ∑ r : Fin k', lambdaCoord k r (f_z zFull)
                  ≤ ∑ r : Fin k', 2 * normInf r (f_z zFull) := sum_le_sum fun r _ ↦ hpt_ub r
                _ = 2 * (𝔼 x, (f_z zFull x - 𝔼 y, f_z zFull y) ^ 2) := by
                    rw [← mul_sum]; congr 1
                    exact sum_normalizedInfluence_eq_variance (f_z zFull)
                _ ≤ 2 * 1 := by
                    gcongr
                    rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq]
                    calc ∑ S with S ≠ ∅, fourierCoeff (f_z zFull) S ^ 2
                        ≤ ∑ S : Finset (Fin k'), fourierCoeff (f_z zFull) S ^ 2 :=
                          sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
                      _ = 𝔼 x, f_z zFull x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq _).symm
                      _ ≤ 𝔼 _x : Fin k' → Bool, (1 : ℝ) :=
                          expect_le_expect fun x _ ↦ by
                            have hb := abs_implicitJunta_le_one f jFn (embedCoord e x zFull)
                            have hsq : |f_z zFull x| ^ 2 ≤ 1 ^ 2 :=
                              pow_le_pow_left₀ (abs_nonneg _) hb 2
                            simpa [sq_abs] using hsq
                      _ = 1 := expect_const univ_nonempty 1
                _ = 2 := mul_one 2
            have hε_eff_sq_le4 : ε_eff ^ 2 ≤ 4 := by
              have hle2 : ε_eff ≤ 2 := min_le_left 2 ε
              nlinarith [hε_eff.le]
            have hk'_le_max : (k' : ℝ) ≤ max 1 (m : ℝ) :=
              (Nat.cast_le.mpr hk'_le_m).trans (le_max_right 1 (m : ℝ))
            have hk'_acc : (k' : ℝ) * ε_acc ≤ ε_eff ^ 2 / 96 := by
              dsimp [ε_acc]
              calc (k' : ℝ) * (ε_eff ^ 2 / (96 * max 1 (m : ℝ)))
                  ≤ max 1 (m : ℝ) * (ε_eff ^ 2 / (96 * max 1 (m : ℝ))) :=
                    mul_le_mul_of_nonneg_right hk'_le_max (by positivity)
                _ = ε_eff ^ 2 / 96 := by
                    have hne_m : max 1 (m : ℝ) ≠ 0 := by positivity
                    field_simp
            have hgrid_ub : (Fintype.card (Fin k') : ℝ) / (Q_grid : ℝ) ≤ ε_eff ^ 2 / 96 := by
              rw [Fintype.card_fin]
              have hQ_ge : 96 * max 1 (m : ℝ) / ε_eff ^ 2 ≤ Q_grid := by
                dsimp [Q_grid]; push_cast
                linarith [Nat.le_ceil (96 * max 1 (m : ℝ) / ε_eff ^ 2)]
              have hQ_pos : (0 : ℝ) < Q_grid := by positivity
              rw [div_le_iff₀ hQ_pos]
              calc (k' : ℝ) ≤ max 1 (m : ℝ) := hk'_le_max
                _ = (ε_eff ^ 2 / 96) * (96 * max 1 (m : ℝ) / ε_eff ^ 2) := by
                    have hne_e : ε_eff ^ 2 ≠ 0 := by positivity
                    field_simp
                _ ≤ (ε_eff ^ 2 / 96) * (Q_grid : ℝ) :=
                    mul_le_mul_of_nonneg_left hQ_ge (by positivity)
            have hB3 : (∑ r : Fin k', max 0 (lamEst r)) +
                (Fintype.card (Fin k') : ℝ) / (Q_grid : ℝ) ≤ 3 := by
              have hmax_sum : ∑ r : Fin k', max 0 (lamEst r) ≤
                  (∑ r : Fin k', lambdaCoord k r (f_z zFull)) + (k' : ℝ) * ε_acc := by
                have hpt (r : Fin k') : max 0 (lamEst r) ≤ lambdaCoord k r (f_z zFull) + ε_acc := by
                  have hlam_nn : 0 ≤ lambdaCoord k r (f_z zFull) :=
                    (mul_nonneg (by norm_num) (lowDegreeNormalizedInfluence_nonneg k r _)).trans
                      (theorem_ninf_ub_lb k r (f_z zFull)).1
                  refine max_le (by linarith) ?_
                  linarith [(abs_le.mp (hall_acc r)).2]
                calc ∑ r : Fin k', max 0 (lamEst r)
                    ≤ ∑ r : Fin k', (lambdaCoord k r (f_z zFull) + ε_acc) :=
                      sum_le_sum fun r _ ↦ hpt r
                  _ = (∑ r : Fin k', lambdaCoord k r (f_z zFull)) + (k' : ℝ) * ε_acc := by
                      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
              linarith
            have hprop := @sampleProportional_mem_prob_ge _ _ (exactCoordHandler f jFn)
              (Fin k') _ hne lamEst Q_grid (by dsimp [Q_grid]; omega) (B := 3) (by norm_num)
              hB3 V_idx
            refine le_trans ?_ hprop
            have hV_lb :
                (1 / 2 : ℝ) * (∑ U with U.Nonempty ∧ U ⊆ V_idx, fourierCoeff (f_z zFull) U ^ 2) -
                  ε_eff ^ 2 / 96 ≤ ∑ r ∈ V_idx, lamEst r := by
              have h1 : ∑ U with U.Nonempty ∧ U ⊆ V_idx, fourierCoeff (f_z zFull) U ^ 2 ≤
                  ∑ r ∈ V_idx, lowDegNormInf k r (f_z zFull) :=
                sum_fourierCoeff_sq_subset_le_sum_lowDegreeNormalizedInfluence hV_idx_k (f_z zFull)
              have h2 : (1 / 2 : ℝ) * ∑ r ∈ V_idx, lowDegNormInf k r (f_z zFull) ≤
                  ∑ r ∈ V_idx, lambdaCoord k r (f_z zFull) := by
                rw [mul_sum]
                exact sum_le_sum fun r _ ↦ (theorem_ninf_ub_lb k r (f_z zFull)).1
              have h3 : (∑ r ∈ V_idx, lambdaCoord k r (f_z zFull)) - (#V_idx : ℝ) * ε_acc ≤
                  ∑ r ∈ V_idx, lamEst r := by
                have hpt (r : Fin k') : lambdaCoord k r (f_z zFull) - ε_acc ≤ lamEst r := by
                  linarith [(abs_le.mp (hall_acc r)).1]
                calc (∑ r ∈ V_idx, lambdaCoord k r (f_z zFull)) - (#V_idx : ℝ) * ε_acc
                    = ∑ r ∈ V_idx, (lambdaCoord k r (f_z zFull) - ε_acc) := by
                      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
                  _ ≤ ∑ r ∈ V_idx, lamEst r := sum_le_sum fun r _ ↦ hpt r
              have hV_acc : (#V_idx : ℝ) * ε_acc ≤ ε_eff ^ 2 / 96 :=
                (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hV_idx_k') hε_acc.le).trans hk'_acc
              linarith
            linarith
          · have hb'_true :
                decide (¬∀ r : Fin k', |lamEst r - lambdaCoord k r (f_z zFull)| ≤ ε_acc) = true :=
              decide_eq_true hall_acc
            have huniv_pre :
                ((fun r_pick : Fin k' ↦
                  (insert (e r_pick) c,
                    decide (¬∀ r : Fin k', |lamEst r - lambdaCoord k r (f_z zFull)| ≤ ε_acc))) ⁻¹'
                  HitSet) = Set.univ := by
              ext r_pick
              simp only [HitSet, Set.mem_preimage, Set.mem_ofPred_eq, hb'_true, true_or,
                Set.mem_univ]
            rw [huniv_pre]
            have hprob1 :
                ((evalWithCoord (@sampleProportional _ _ (Fin k') _ hne lamEst Q_grid)
                  f jFn).toOuterMeasure Set.univ).toReal = 1 := by
              rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
              simp [Cslib.Probability.PMF.sum_toReal]
            rw [hprob1]
            have hparseval_fz :
                ∑ U with U.Nonempty ∧ U ⊆ V_idx, fourierCoeff (f_z zFull) U ^ 2 ≤ 1 := by
              calc ∑ U with U.Nonempty ∧ U ⊆ V_idx, fourierCoeff (f_z zFull) U ^ 2
                  ≤ ∑ U : Finset (Fin k'), fourierCoeff (f_z zFull) U ^ 2 :=
                    sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
                _ = 𝔼 x, f_z zFull x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq _).symm
                _ ≤ 𝔼 _x : Fin k' → Bool, (1 : ℝ) :=
                    expect_le_expect fun x _ ↦ by
                      have hb := abs_implicitJunta_le_one f jFn (embedCoord e x zFull)
                      have hsq : |f_z zFull x| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
                      simpa [sq_abs] using hsq
                _ = 1 := expect_const univ_nonempty 1
            linarith [show (0 : ℝ) ≤ ε_eff ^ 2 / 288 by positivity]
        let val (zFull : Fin m → Bool) : ℝ :=
          max 0 (((1 / 6 : ℝ) *
            ∑ U with U.Nonempty ∧ U ⊆ V_idx, fourierCoeff (f_z zFull) U ^ 2) -
              ε_eff ^ 2 / 288)
        have hval_nn (zFull : Fin m → Bool) : 0 ≤ val zFull := le_max_left 0 _
        let pLam (zFull : Fin m → Bool) : PMF (Fin k' → ℝ) :=
          evalWithCoord (algLambdaEstimate
            (fun x ↦ algImplicitJunta m R_imp (embedCoord e x zFull)) k (ε_acc / 2) δ_round) f jFn
        let qInner (zFull : Fin m → Bool) (lamEst : Fin k' → ℝ) : PMF (Finset (Fin m) × Bool) :=
          (evalWithCoord (@sampleProportional _ _ (Fin k') _ hne lamEst Q_grid) f jFn).map
            fun r_pick ↦
              (insert (e r_pick) c,
                decide (¬∀ r : Fin k', |lamEst r - lambdaCoord k r (f_z zFull)| ≤ ε_acc))
        have hle_lam (zFull : Fin m → Bool) :
            ENNReal.ofReal (val zFull) ≤
              ((pLam zFull).bind (qInner zFull)).toOuterMeasure HitSet := by
          rw [PMF.toOuterMeasure_bind_apply]
          have hpt (lamEst : Fin k' → ℝ) :
              ENNReal.ofReal (val zFull) ≤ (qInner zFull lamEst).toOuterMeasure HitSet :=
            (ENNReal.ofReal_le_iff_le_toReal
              (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)).mpr
              (max_le ENNReal.toReal_nonneg (hcond_lb zFull lamEst))
          calc ENNReal.ofReal (val zFull)
              = (∑' lamEst, pLam zFull lamEst) * ENNReal.ofReal (val zFull) := by
                rw [(pLam zFull).tsum_coe, one_mul]
            _ = ∑' lamEst, pLam zFull lamEst * ENNReal.ofReal (val zFull) :=
                ENNReal.tsum_mul_right.symm
            _ ≤ ∑' lamEst, pLam zFull lamEst * (qInner zFull lamEst).toOuterMeasure HitSet :=
                tsum_le_tsum fun lamEst ↦ mul_le_mul_right (hpt lamEst) _
        have houter_enn :
            ∑ zFull : Fin m → Bool,
              PMF.uniformOfFintype (Fin m → Bool) zFull * ENNReal.ofReal (val zFull) ≤
            ((PMF.uniformOfFintype (Fin m → Bool)).bind fun zFull ↦
              (pLam zFull).bind (qInner zFull)).toOuterMeasure HitSet := by
          rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
          exact sum_le_sum fun zFull _ ↦ mul_le_mul_right (hle_lam zFull) _
        have houter_real := ENNReal.toReal_mono
          (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) houter_enn
        rw [ENNReal.toReal_sum fun zFull _ ↦
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top] at houter_real
        have hsum_val :
            (∑ zFull : Fin m → Bool,
              (PMF.uniformOfFintype (Fin m → Bool) zFull * ENNReal.ofReal (val zFull)).toReal) =
            𝔼 zFull : Fin m → Bool, val zFull := by
          simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hval_nn _)]
          exact Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul val
        rw [hsum_val] at houter_real
        refine le_trans ?_ houter_real
        have hexp_ge :
            (𝔼 zFull : Fin m → Bool,
              (((1 / 6 : ℝ) * ∑ U with U.Nonempty ∧ U ⊆ V_idx, fourierCoeff (f_z zFull) U ^ 2) -
                ε_eff ^ 2 / 288)) ≤
            𝔼 zFull : Fin m → Bool, val zFull :=
          expect_le_expect fun zFull _ ↦ le_max_right 0 _
        refine le_trans ?_ hexp_ge
        rw [expect_sub_distrib, expect_const univ_nonempty, ← mul_expect, expect_sum_comm]
        have hexp_fz (U : Finset (Fin k')) :
            (𝔼 zFull : Fin m → Bool, fourierCoeff (f_z zFull) U ^ 2) =
              ∑ W : Finset (Fin m) with (univ.filter fun r : Fin k' ↦ e r ∈ W) = U,
                fourierCoeff g W ^ 2 :=
          expect_fourierCoeff_embedCoord_sq e.injective g U
        simp_rw [hexp_fz]
        have hrem_img : univ.image e = rem := by
          refine eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_
          · obtain ⟨r, _, rfl⟩ := mem_image.mp hu
            exact Finset.orderEmbOfFin_mem rem rfl r
          · rw [card_image_of_injective univ e.injective, card_univ, Fintype.card_fin]
        let projW (W : Finset (Fin m)) : Finset (Fin k') := univ.filter fun r ↦ e r ∈ W
        have hfib_sum :
            (∑ U with U.Nonempty ∧ U ⊆ V_idx,
              ∑ W with projW W = U, fourierCoeff g W ^ 2) =
            ∑ W with (projW W).Nonempty ∧ projW W ⊆ V_idx, fourierCoeff g W ^ 2 := by
          have hbiU :
              (univ.filter fun W : Finset (Fin m) ↦ (projW W).Nonempty ∧ projW W ⊆ V_idx) =
              (univ.filter fun U : Finset (Fin k') ↦ U.Nonempty ∧ U ⊆ V_idx).biUnion
                fun U ↦ univ.filter fun W : Finset (Fin m) ↦ projW W = U := by
            ext W
            simp only [mem_filter, mem_univ, true_and, mem_biUnion]
            exact ⟨fun h ↦ ⟨projW W, h, rfl⟩, by rintro ⟨U, hU, rfl⟩; exact hU⟩
          rw [hbiU, sum_biUnion]
          intro U₁ _ U₂ _ hne
          exact disjoint_filter.mpr fun W _ h1 h2 ↦ hne (h1.symm.trans h2)
        rw [hfib_sum]
        have hsub_W :
            (univ.filter fun W : Finset (Fin m) ↦ W ⊆ T_idx ∧ ¬(W ⊆ T_idx ∩ c)) ⊆
              univ.filter fun W : Finset (Fin m) ↦ (projW W).Nonempty ∧ projW W ⊆ V_idx := by
          intro W hW
          obtain ⟨_, hWT, hnotWc⟩ := mem_filter.mp hW
          refine mem_filter.mpr ⟨mem_univ W, ?_, ?_⟩
          · have hex_u : ∃ u ∈ W, u ∉ c := by
              by_contra hall
              push Not at hall
              exact hnotWc fun u hu ↦ mem_inter.mpr ⟨hWT hu, hall u hu⟩
            obtain ⟨u₀, hu₀W, hu₀_notc⟩ := hex_u
            have hu₀_rem : u₀ ∈ rem := mem_sdiff.mpr ⟨mem_univ u₀, hu₀_notc⟩
            rw [← hrem_img] at hu₀_rem
            obtain ⟨r₀, _, rfl⟩ := mem_image.mp hu₀_rem
            exact ⟨r₀, mem_filter.mpr ⟨mem_univ r₀, hu₀W⟩⟩
          · intro r hr
            have heW : e r ∈ W := (mem_filter.mp hr).2
            have he_rem : e r ∈ rem := Finset.orderEmbOfFin_mem rem rfl r
            exact mem_filter.mpr ⟨mem_univ r, mem_sdiff.mpr ⟨hWT heW, (mem_sdiff.mp he_rem).2⟩⟩
        have hmass_gap :
            ε_eff ^ 2 / 4 ≤ ∑ W with W ⊆ T_idx ∧ ¬(W ⊆ T_idx ∩ c), fourierCoeff g W ^ 2 := by
          have hnot_goal : ¬(T_idx ⊆ c ∨
              (∑ W with W ⊆ T_idx, fourierCoeff g W ^ 2) - ε ^ 2 / 4 ≤
                ∑ W with W ⊆ T_idx ∩ c, fourierCoeff g W ^ 2) := hc_notG
          push Not at hnot_goal
          have hsplit :
              (∑ W with W ⊆ T_idx ∩ c, fourierCoeff g W ^ 2) +
                (∑ W with W ⊆ T_idx ∧ ¬(W ⊆ T_idx ∩ c), fourierCoeff g W ^ 2) =
                ∑ W with W ⊆ T_idx, fourierCoeff g W ^ 2 := by
            have heq1 : (univ.filter fun W : Finset (Fin m) ↦ W ⊆ T_idx ∩ c) =
                (univ.filter fun W : Finset (Fin m) ↦ W ⊆ T_idx).filter (· ⊆ T_idx ∩ c) := by
              ext W; simp only [mem_filter, mem_univ, true_and]
              exact ⟨fun h ↦ ⟨h.trans inter_subset_left, h⟩, fun h ↦ h.2⟩
            have heq2 :
                (univ.filter fun W : Finset (Fin m) ↦ W ⊆ T_idx ∧ ¬(W ⊆ T_idx ∩ c)) =
                  (univ.filter fun W : Finset (Fin m) ↦ W ⊆ T_idx).filter
                    (fun W ↦ ¬(W ⊆ T_idx ∩ c)) := by
              ext W; simp
            rw [heq1, heq2, sum_filter_add_sum_filter_not]
          rw [hε_eff_eq]
          linarith [hnot_goal.2]
        have hmass_le :
            ∑ W with W ⊆ T_idx ∧ ¬(W ⊆ T_idx ∩ c), fourierCoeff g W ^ 2 ≤
              ∑ W with (projW W).Nonempty ∧ projW W ⊆ V_idx, fourierCoeff g W ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub_W fun W _ _ ↦ sq_nonneg (fourierCoeff g W)
        linarith [sq_nonneg ε_eff]
      have hε_eff_sq_le4 : ε_eff ^ 2 ≤ 4 := by
        have hle2 : ε_eff ≤ 2 := min_le_left 2 ε
        nlinarith [hε_eff.le]
      have hchain := runChainWithBad_not_goal_le stepWithBad cnt Goal
        (p₀ := ε_eff ^ 2 / 30) (δ_step := δ_round)
        (by positivity) (by linarith) hδ_round.le
        hbad_le hGoal_mono hcnt_mono (fun c hc ↦ hprog c hc)
        (K := k) (fun c _ ↦ (card_le_card inter_subset_left).trans hT_idx_k)
        m_rounds ∅
      have hev_goal :
          ((evalWithCoord (algReduceOracles m k ε δ) f jFn).toOuterMeasure Goalᶜ).toReal =
            ((runChainWithBad stepWithBad m_rounds (∅, false)).toOuterMeasure
              {sb | sb.1 ∉ Goal}).toReal := by
        dsimp [algReduceOracles]
        rw [← hloop_eq m_rounds ∅ false, PMF.toOuterMeasure_map_apply]
        rfl
      refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hgoal_sub)).trans ?_
      rw [hev_goal]
      refine hchain.2.trans ?_
      have hm_pos : (0 : ℝ) < m_rounds := by dsimp [m_rounds, pruneRoundCount]; positivity
      have hterm1 : (m_rounds : ℝ) * δ_round = δ / 2 := by
        dsimp [δ_round]
        have hne_m : (m_rounds : ℝ) ≠ 0 := hm_pos.ne'
        field_simp
      have hterm2 : Real.exp ((k : ℝ) - (m_rounds : ℝ) * (ε_eff ^ 2 / 30) / 2) ≤ δ / 2 := by
        have hm_ge : 60 * ((k : ℝ) + Real.log (2 / δ)) / ε_eff ^ 2 ≤ m_rounds := by
          dsimp [m_rounds, pruneRoundCount]; push_cast
          linarith [Nat.le_ceil (60 * ((k : ℝ) + Real.log (2 / δ)) / ε_eff ^ 2)]
        have hm_mul : 60 * ((k : ℝ) + Real.log (2 / δ)) ≤ (m_rounds : ℝ) * ε_eff ^ 2 :=
          (div_le_iff₀ (by positivity)).mp hm_ge
        have hexp_arg : (k : ℝ) - (m_rounds : ℝ) * (ε_eff ^ 2 / 30) / 2 ≤ -Real.log (2 / δ) := by
          linarith
        have hpos_half : 0 < δ / 2 := by positivity
        rw [← Real.exp_log hpos_half]
        refine Real.exp_le_exp.mpr ?_
        have hinv : Real.log (δ / 2) = -Real.log (2 / δ) := by
          rw [show δ / 2 = (2 / δ)⁻¹ by field_simp, Real.log_inv]
        linarith
      linarith

/-- Lemma 4.13 (`lemma:DMN-impovement-correctness`, `main-no-comments.tex:799-803,890-895`):
for injective `jFn : Fin m → ι` with `S = univ.image jFn`, `algReduceOracles m k ε δ` uses at most
`pruneRoundCount k (min 2 ε) δ * pruneRoundQueryBound m k ε δ` queries, always outputs `chosen` of
cardinality at most `pruneRoundCount k (min 2 ε) δ`, and with probability at least `1 - δ`
satisfies `corrWithClass (toRealSign f) (juntasOn S k) -
  corrWithClass (toRealSign f) (juntasOn (chosen.image jFn) k) ≤ ε`. -/
public theorem lemma_dmn_improvement_correctness {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (k : ℕ) (f : (ι → Bool) → Bool) {jFn : Fin m → ι} (hinj : Function.Injective jFn)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let m_rounds := pruneRoundCount k (min 2 ε) δ
    ProbOracleComp.IsQueryBounded (algReduceOracles (ι := ι) m k ε δ)
        (m_rounds * pruneRoundQueryBound m k ε δ) ∧
      ((evalWithCoord (algReduceOracles m k ε δ) f jFn).toOuterMeasure
        {chosen : Finset (Fin m) |
          ¬(#chosen ≤ m_rounds ∧
            corrWithClass (toRealSign f) (juntasOn (univ.image jFn) k) -
              corrWithClass (toRealSign f) (juntasOn (chosen.image jFn) k) ≤ ε)}).toReal ≤
        δ := by
  intro m_rounds
  classical
  obtain ⟨hq, hcard⟩ := algReduceOracles_query_and_card (ι := ι) m k hε hδ
  refine ⟨hq, ?_⟩
  set S := univ.image jFn
  set F := toRealSign f
  have hbdd (W : Finset ι) : BddAbove ((fun g ↦ corr F (toRealSign g)) '' juntasOn W k) :=
    Set.Finite.bddAbove ((Set.toFinite (juntasOn W k)).image _)
  obtain ⟨g₀, hg₀_mem, hg₀_max⟩ := Set.Finite.exists_maximalFor
    (fun g ↦ corr F (toRealSign g)) (juntasOn S k) (Set.toFinite _) (juntasOn_nonempty S k)
  have hsup_S : corrWithClass F (juntasOn S k) ≤ corr F (toRealSign g₀) := by
    refine csSup_le ((juntasOn_nonempty S k).image _) ?_
    rintro _ ⟨g, hg, rfl⟩
    by_contra hlt
    exact not_lt.mpr (hg₀_max hg (le_of_not_ge hlt)) (lt_of_not_ge hlt)
  obtain ⟨T, hTS, hTk, hg₀_dep⟩ := hg₀_mem
  have hg₀_mem_T : g₀ ∈ juntasOn T k := ⟨T, Subset.rfl, hTk, hg₀_dep⟩
  have hsup_T : corr F (toRealSign g₀) ≤ corrWithClass F (juntasOn T k) :=
    le_csSup (hbdd T) ⟨g₀, hg₀_mem_T, rfl⟩
  have hclaim := claim_Sprime_correctness f hinj hTS hTk hε hδ
  set pOut := evalWithCoord (algReduceOracles m k ε δ) f jFn
  have hle_om :
      pOut.toOuterMeasure
        {chosen : Finset (Fin m) |
          ¬(#chosen ≤ m_rounds ∧
            corrWithClass F (juntasOn S k) -
              corrWithClass F (juntasOn (chosen.image jFn) k) ≤ ε)} ≤
      pOut.toOuterMeasure
        {chosen : Finset (Fin m) |
          ¬(T ⊆ chosen.image jFn ∨
            (∑ R with R ⊆ T, fourierCoeff F R ^ 2) - ε ^ 2 / 4 ≤
              ∑ R with R ⊆ T ∩ chosen.image jFn, fourierCoeff F R ^ 2)} := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun chosen ↦ ?_
    by_cases hp0 : pOut chosen = 0
    · simp [Set.indicator_apply, hp0]
    · have hcard_c : #chosen ≤ m_rounds := hcard f jFn chosen hp0
      by_cases hgood :
          T ⊆ chosen.image jFn ∨
            (∑ R with R ⊆ T, fourierCoeff F R ^ 2) - ε ^ 2 / 4 ≤
              ∑ R with R ⊆ T ∩ chosen.image jFn, fourierCoeff F R ^ 2
      · have hcorr_ok :
            corrWithClass F (juntasOn S k) -
              corrWithClass F (juntasOn (chosen.image jFn) k) ≤ ε := by
          rcases hgood with hT_sub | hmass
          · have hg₀_c : g₀ ∈ juntasOn (chosen.image jFn) k := ⟨T, hT_sub, hTk, hg₀_dep⟩
            have hge : corr F (toRealSign g₀) ≤
                corrWithClass F (juntasOn (chosen.image jFn) k) :=
              le_csSup (hbdd _) ⟨g₀, hg₀_c, rfl⟩
            linarith
          · have hloss := lemma_small_mass_loss_okay F k
              (inter_subset_left : T ∩ chosen.image jFn ⊆ T) hε.le hmass
            have hmono_c :
                corrWithClass F (juntasOn (T ∩ chosen.image jFn) k) ≤
                  corrWithClass F (juntasOn (chosen.image jFn) k) :=
              csSup_le_csSup (hbdd _) ((juntasOn_nonempty _ k).image _)
                (Set.image_mono (juntasOn_mono inter_subset_right le_rfl))
            have h1 := (abs_le.mp hloss).2
            linarith
        have hnot_bad :
            chosen ∉ {c : Finset (Fin m) |
              ¬(#c ≤ m_rounds ∧
                corrWithClass F (juntasOn S k) -
                  corrWithClass F (juntasOn (c.image jFn) k) ≤ ε)} :=
          fun hbad ↦ hbad ⟨hcard_c, hcorr_ok⟩
        rw [Set.indicator_of_notMem hnot_bad]
        exact zero_le
      · have hmem_rhs :
            chosen ∈ {c : Finset (Fin m) |
              ¬(T ⊆ c.image jFn ∨
                (∑ R with R ⊆ T, fourierCoeff F R ^ 2) - ε ^ 2 / 4 ≤
                  ∑ R with R ⊆ T ∩ c.image jFn, fourierCoeff F R ^ 2)} := hgood
        rw [Set.indicator_of_mem hmem_rhs]
        exact Set.indicator_le_self _ _ chosen
  exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hle_om).trans hclaim

end OraclePruning

end Papers.arxiv_2106_00287
