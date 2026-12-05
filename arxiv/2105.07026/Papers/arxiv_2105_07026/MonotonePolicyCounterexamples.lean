module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Asadi, Sarah Nurre Pinkley, "A
   Monotone Approximate Dynamic Programming Approach for the Stochastic Scheduling, Allocation,
   and Inventory Replenishment Problem: Applications to Drone and Electric Vehicle Battery Swap
   Stations", arXiv:2105.07026, https://arxiv.org/abs/2105.07026, DOI:
   https://doi.org/10.1287/trsc.2021.1108. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07026.MonotonePolicyBase

import Mathlib.Tactic.Positivity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexamples to Puterman Condition 4, Compiled Lemma 3, Claim 1, and Constant-$U$ Theorem 1

Counterexamples from Section 4.1 and Appendix A of
Asadi and Nurre Pinkley (`arXiv:2105.07026v1`), constructed on strictly non-degenerate stations
(`0 < plugins`, `0 < degradation < 1`, `0 < beta`, `0 < chargeCost t`, `0 < dischargeRev t ≤ beta`,
`0 < replaceCost t`, and non-degenerate two-point stochastic demand):

- `thm1_violates_puterman_cond4_operational`, `thm1_violates_puterman_cond4`: disproof of
  Puterman Condition 4.
- `lema2_floor_rounding_counterexample`, `lema2_discretized_counterexample`: counterexamples to
  floor-vs-ceiling equivalence and literal discretized absorption in compiled Lemma 3.
- `claim1_counterexample`: counterexample to `Claim 1` in the proof of Theorem 1.
- `thm2_counterexample_operational_constU`: counterexample to literal Theorem 1
  on operational states under constant replacement bound $U$ with $a^1_t \neq 0$.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2105_07026

/-! ### Shared Non-Degenerate Witness Helpers -/

private def twoPointDemand01 : PMF ℕ :=
  (PMF.ofFintype (fun _ : Bool ↦ (1 / 2 : ENNReal))
    (by simp only [Fintype.sum_bool, one_div, ENNReal.inv_two_add_inv_two])).map
      (fun b : Bool ↦ if b then 1 else 0)

private lemma rawNextCap_nonneg_charge (st : BatterySwapStation)
    (s2 : Fin (st.gridSteps + 2)) (a1 a2 : ℕ) :
    st.rawNextCap s2 ((a1 : ℤ), a2) =
      (st.capVal s2 * ((st.batteries : ℝ) - (a2 : ℝ)) + (a2 : ℝ) -
        st.degradation * (a1 : ℝ)) / (st.batteries : ℝ) := by
  rw [BatterySwapStation.rawNextCap_eq_simplified,
    posAction_of_nonneg (Int.natCast_nonneg a1),
    negAction_of_nonneg (Int.natCast_nonneg a1), Int.toNat_natCast]
  norm_num

private lemma nextCap_of_raw_bounds (st : BatterySwapStation)
    {s2 : Fin (st.gridSteps + 2)} (hs2 : s2 ≠ 0) (a : ℤ × ℕ) (m : ℕ)
    (hm : m ≤ st.gridSteps)
    (hlo : st.threshold + ((m : ℝ) - 1 / 2) * st.eps ≤ st.rawNextCap s2 a)
    (hhi : st.rawNextCap s2 a < st.threshold + ((m : ℝ) + 1 / 2) * st.eps) :
    st.nextCap s2 a = ⟨m + 1, by omega⟩ :=
  st.nextCap_eq_succ_of_roundGridIndex hs2 hm
    ((st.roundGridIndex_eq_iff _ m).mpr ⟨hlo, hhi⟩)

private def mkTwoPointStation (M Φ L : ℕ) (hM : 0 < M) (hL : 0 < L)
    (ε δ β chgCost disRev replCost : ℝ) (hε : 0 < ε)
    (hEnd : (4 / 5 : ℝ) + (L : ℝ) * ε = 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hβ : 0 < β)
    (hK : 0 < chgCost) (hJ0 : 0 < disRev) (hJβ : disRev ≤ β) (hR : 0 < replCost) :
    BatterySwapStation where
  batteries := M
  batteries_pos := hM
  plugins := Φ
  horizon := 2
  horizon_pos := by decide
  threshold := 4 / 5
  threshold_pos := by norm_num
  threshold_lt_one := by norm_num
  gridSteps := L
  gridSteps_pos := hL
  eps := ε
  eps_pos := hε
  grid_end := hEnd
  degradation := δ
  degradation_nonneg := hδ0.le
  degradation_le_one := hδ1.le
  beta := β
  beta_nonneg := hβ.le
  chargeCost := fun _ ↦ chgCost
  chargeCost_nonneg := fun _ ↦ hK.le
  dischargeRev := fun _ ↦ disRev
  dischargeRev_nonneg := fun _ ↦ hJ0.le
  dischargeRev_le_beta := fun _ ↦ hJβ
  replaceCost := fun _ ↦ replCost
  replaceCost_nonneg := fun _ ↦ hR.le
  demand := fun _ ↦ twoPointDemand01

private lemma zero_state_mem_feasActions (st : BatterySwapStation)
    (s1 : Fin (st.batteries + 1)) (s2 : Fin (st.gridSteps + 2))
    (a1 : ℤ) (a2 : ℕ) (hs1 : s1.1 = 0) (hs2 : s2 ≠ 0)
    (ha2 : a2 ≤ st.batteries) (h0 : 0 ≤ a1)
    (h1 : a1 ≤ ((st.batteries - a2 : ℕ) : ℤ)) (h2 : a1 ≤ (st.plugins : ℤ)) :
    (a1, a2) ∈ st.feasActions (s1, s2) := by
  rw [st.mem_feasActions_pos_iff hs2, hs1, Nat.sub_zero, Nat.cast_zero, neg_zero]
  exact ⟨ha2, max_le h0 (by omega), le_min h1 h2⟩

private lemma zero_state_mem_feasActions_of_eq (st : BatterySwapStation)
    {M Φ : ℕ} (hM : st.batteries = M) (hΦ : st.plugins = Φ)
    (s1 : Fin (st.batteries + 1)) (s2 : Fin (st.gridSteps + 2))
    (a1 : ℤ) (a2 : ℕ) (hs1 : s1.1 = 0) (hs2 : s2 ≠ 0)
    (ha2 : a2 ≤ M) (h0 : 0 ≤ a1)
    (h1 : a1 ≤ ((M - a2 : ℕ) : ℤ)) (h2 : a1 ≤ (Φ : ℤ)) :
    (a1, a2) ∈ st.feasActions (s1, s2) :=
  zero_state_mem_feasActions st s1 s2 a1 a2 hs1 hs2
    (hM ▸ ha2) h0 (hM ▸ h1) (hΦ ▸ h2)

private lemma stage1_greedy_of_opt (st : BatterySwapStation) (hN : st.horizon = 2)
    (feas : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → Finset (ℤ × ℕ))
    (hfeas : ∀ t s, (feas t s).Nonempty)
    (π : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ)
    (hπfeas : ProbabilityTheory.IsFhFeasiblePolicy feas st.horizon π)
    (hπopt : ∀ t ≤ st.horizon,
      ProbabilityTheory.fhPolicyValue st.transitionPMF st.expectedReward
        st.terminalReward st.horizon π t =
      ProbabilityTheory.fhOptValue feas hfeas st.transitionPMF st.expectedReward
        st.terminalReward st.horizon t) :
    ProbabilityTheory.IsFhStageGreedy feas hfeas st.transitionPMF
      st.expectedReward 1 st.terminalReward (π 1) := by
  have hgreedy := ((ProbabilityTheory.fhPolicyValue_eq_fhOptValue_iff_greedy feas hfeas
    st.transitionPMF st.expectedReward st.terminalReward st.horizon).mp
    ⟨hπfeas, hπopt⟩) 1 (by rw [hN]; decide)
  rw [show (1 + 1 : ℕ) = st.horizon from hN.symm,
    ProbabilityTheory.fhOptValue_terminal feas hfeas st.transitionPMF
      st.expectedReward st.terminalReward st.horizon] at hgreedy
  exact hgreedy

private lemma fhActionVal_terminal_s1_zero_nonneg (st : BatterySwapStation)
    (s1 : Fin (st.batteries + 1)) (hs1 : s1.1 = 0)
    {u : Fin (st.gridSteps + 2)} (hu : u ≠ 0) {a1 a2 : ℕ}
    (ha : ((a1 : ℤ), a2) ∈ st.feasActions (s1, u))
    (hnc : st.nextCap u ((a1 : ℤ), a2) ≠ 0) :
    ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward 1 st.terminalReward
        (s1, u) ((a1 : ℤ), a2) =
      -(st.chargeCost 1 * (a1 : ℝ)) - st.replaceCost 1 * (a2 : ℝ) +
        st.swapRate (st.nextCap u ((a1 : ℤ), a2)) * ((a1 : ℝ) + (a2 : ℝ)) := by
  have hq := ProbabilityTheory.fhActionVal_disturbance_eq
    st.cappedDemand (fun _ ↦ st.transitionMap)
    (fun k s a d ↦ st.realizedReward k s a d.1) 1 st.terminalReward (s1, u) ((a1 : ℤ), a2)
  have hrew_fn : (fun k ↦ ProbabilityTheory.fhDisturbanceReward (st.cappedDemand k)
      (fun s a d ↦ st.realizedReward k s a d.1)) = st.expectedReward := rfl
  have hker_fn : (fun k ↦ ProbabilityTheory.fhDisturbanceKernel (st.cappedDemand k)
      (fun s a d ↦ st.transitionMap s a d)) = st.transitionPMF := rfl
  rw [hrew_fn, hker_fn] at hq
  have hneg1 : negAction (a1 : ℤ) = 0 := negAction_of_nonneg (Int.natCast_nonneg a1)
  have hpos1 : posAction (a1 : ℤ) = a1 := by
    rw [posAction_of_nonneg (Int.natCast_nonneg a1), Int.toNat_natCast]
  have hrew : ∀ d : ℕ, st.realizedReward 1 (s1, u) ((a1 : ℤ), a2) d =
      -(st.chargeCost 1 * (a1 : ℝ)) - st.replaceCost 1 * (a2 : ℝ) := fun d ↦ by
    rw [BatterySwapStation.realizedReward_def]
    simp only [hu, ↓reduceIte, hs1, hneg1, hpos1]; norm_num
  have hterm : ∀ d : Fin (st.batteries + 1),
      st.terminalReward (st.transitionMap (s1, u) ((a1 : ℤ), a2) d) =
        st.swapRate (st.nextCap u ((a1 : ℤ), a2)) * ((a1 : ℝ) + (a2 : ℝ)) := fun d ↦ by
    have hch : (st.nextCharge (s1, u) ((a1 : ℤ), a2) d.1).1 = a2 + a1 := by
      rw [st.nextCharge_val_of_feas hu ha d.1, hs1, hpos1, hneg1]; omega
    change st.terminalReward (st.nextCharge (s1, u) ((a1 : ℤ), a2) d.1,
      st.nextCap u ((a1 : ℤ), a2)) = _
    rw [BatterySwapStation.terminalReward_def]
    simp only [hnc, ↓reduceIte]
    rw [hch]; push_cast; ring
  rw [hq]
  simp_rw [hrew, hterm]
  rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma fhActionVal_terminal_s1_zero (st : BatterySwapStation)
    (s1 : Fin (st.batteries + 1)) (hs1 : s1.1 = 0)
    {u : Fin (st.gridSteps + 2)} (hu : u ≠ 0) {a2 : ℕ}
    (ha : ((0 : ℤ), a2) ∈ st.feasActions (s1, u))
    (hnc : st.nextCap u ((0 : ℤ), a2) ≠ 0) :
    ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward 1 st.terminalReward
        (s1, u) ((0 : ℤ), a2) =
      -(st.replaceCost 1 * (a2 : ℝ)) +
        st.swapRate (st.nextCap u ((0 : ℤ), a2)) * (a2 : ℝ) := by
  have h := fhActionVal_terminal_s1_zero_nonneg st s1 hs1 hu (a1 := 0) ha hnc
  simp only [Nat.cast_zero, mul_zero, neg_zero, zero_sub, zero_add] at h
  exact h

/-! ### Disproof of Puterman Condition 4 (Lemma 1) -/

private lemma upperTailKernel_opCapKernel_eval (st : BatterySwapStation)
    (s1 : Fin (st.batteries + 1)) (a1 : ℤ)
    (k u : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0}) (b : ℕ)
    (hb : st.nextCap u.1 (a1, b) ≠ 0) :
    ProbabilityTheory.upperTailKernel (st.opCapKernel a1) k u b =
      ProbabilityTheory.upperTailKernel (st.capMarginalPMF s1 a1 0) k.1 u.1 b := by
  rw [ProbabilityTheory.upperTailKernel_apply, ProbabilityTheory.pmfUpperTail_def,
    st.opCapKernel_eq_pure hb, Finset.sum_filter, st.lema3_upperTailKernel_eq]
  let dst : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} := ⟨st.nextCap u.1 (a1, b), hb⟩
  rw [Finset.sum_eq_single dst]
  · have hkd : k ≤ dst ↔ k.1 ≤ st.nextCap u.1 (a1, b) := Iff.rfl
    by_cases hk : k.1 ≤ st.nextCap u.1 (a1, b) <;> simp [dst, hk, hkd]
  · intro j _ hj
    have hne : j ≠ ⟨st.nextCap u.1 (a1, b), hb⟩ := hj
    split_ifs
    · simp [PMF.pure_apply, hne]
    · rfl
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

private def cond4OpStation : BatterySwapStation :=
  mkTwoPointStation 10 10 2 (by decide) (by decide) (1 / 10) (1 / 100) 10 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Operational-state disproof of Puterman Condition 4: even when restricted to
operational states `{s2 : Fin (st.gridSteps + 2) // s2 ≠ 0}` on a strictly non-degenerate station,
upper-tail subadditivity (`IsSubadditiveOn`) fails. -/
theorem thm1_violates_puterman_cond4_operational :
    ∃ (st : BatterySwapStation) (s1 : Fin (st.batteries + 1)) (a1 : ℤ) (t : ℕ)
      (k s2' s2 : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0}) (a2' a2 : ℕ),
      0 < st.degradation ∧ 0 < st.replaceCost 0 ∧
      s2' ≤ s2 ∧ a2' ≤ a2 ∧
        (a1, a2') ∈ st.feasActions (s1, s2'.1) ∧
        (a1, a2) ∈ st.feasActions (s1, s2.1) ∧
        ¬ ProbabilityTheory.IsSubadditiveOn (st.feasReplSet s1 : Set ℕ)
          (fun u : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} ↦
            ProbabilityTheory.upperTailKernel (st.capMarginalPMF s1 a1 t) k.1 u.1) ∧
        ¬ ProbabilityTheory.IsSubadditiveOn (st.feasReplSet s1 : Set ℕ)
          (ProbabilityTheory.upperTailKernel (st.opCapKernel a1) k) ∧
        ProbabilityTheory.upperTailKernel (st.capMarginalPMF s1 a1 t) k.1 s2.1 a2 +
          ProbabilityTheory.upperTailKernel (st.capMarginalPMF s1 a1 t) k.1 s2'.1 a2' >
          ProbabilityTheory.upperTailKernel (st.capMarginalPMF s1 a1 t) k.1 s2'.1 a2 +
          ProbabilityTheory.upperTailKernel (st.capMarginalPMF s1 a1 t) k.1 s2.1 a2' := by
  let st := cond4OpStation
  have hM : st.batteries = 10 := rfl
  have hΦ : st.plugins = 10 := rfl
  have hL : st.gridSteps = 2 := rfl
  have hth : st.threshold = 4 / 5 := rfl
  have heps : st.eps = 1 / 10 := rfl
  have hdeg : st.degradation = 1 / 100 := rfl
  have hrc : st.replaceCost 0 = 1 := rfl
  let s1 : Fin (st.batteries + 1) := 0
  let s2' : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} := ⟨⟨1, by omega⟩, by simp⟩
  let s2 : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} := ⟨⟨2, by omega⟩, by simp⟩
  let k : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} := ⟨⟨3, by omega⟩, by simp⟩
  have hsle : s2' ≤ s2 := Subtype.mk_le_mk.mpr (Fin.mk_le_mk.mpr (by omega))
  have hfeas0 : ((1 : ℤ), 0) ∈ st.feasActions (s1, s2'.1) :=
    zero_state_mem_feasActions_of_eq st hM hΦ s1 s2'.1 1 0 rfl s2'.2 (by omega)
      (by omega) (by omega) (by omega)
  have hfeas6 : ((1 : ℤ), 6) ∈ st.feasActions (s1, s2.1) :=
    zero_state_mem_feasActions_of_eq st hM hΦ s1 s2.1 1 6 rfl s2.2 (by omega)
      (by omega) (by omega) (by omega)
  have hc1 : st.capVal s2'.1 = 4 / 5 := by
    rw [show s2'.1 = ⟨0 + 1, by omega⟩ from rfl, st.capVal_succ, hth]; norm_num
  have hc2 : st.capVal s2.1 = 9 / 10 := by
    rw [show s2.1 = ⟨1 + 1, by omega⟩ from rfl, st.capVal_succ, hth, heps]; norm_num
  have hnc_v : ∀ (u : Fin (st.gridSteps + 2)) (hu : u ≠ 0) (c : ℝ) (hc : st.capVal u = c)
      (m : ℕ) (hm : m ≤ st.gridSteps) (a2 : ℕ),
      4 / 5 + ((m : ℝ) - 1 / 2) * (1 / 10) ≤
        (c * (10 - (a2 : ℝ)) + (a2 : ℝ) - 1 / 100) / 10 →
      (c * (10 - (a2 : ℝ)) + (a2 : ℝ) - 1 / 100) / 10 <
        4 / 5 + ((m : ℝ) + 1 / 2) * (1 / 10) →
      st.nextCap u (1, a2) = ⟨m + 1, by omega⟩ := fun u hu c hc m hm a2 hlo hhi ↦ by
    refine nextCap_of_raw_bounds st hu (1, a2) m hm ?_ ?_ <;>
      · rw [show ((1 : ℤ), a2) = (((1 : ℕ) : ℤ), a2) from rfl,
          rawNextCap_nonneg_charge, hc, hM, hdeg, hth, heps]; linarith
  have hA : st.nextCap s2.1 (1, 6) = ⟨3, by omega⟩ :=
    hnc_v s2.1 s2.2 (9 / 10) hc2 2 le_rfl 6 (by norm_num) (by norm_num)
  have hB : st.nextCap s2'.1 (1, 6) = ⟨2, by omega⟩ :=
    hnc_v s2'.1 s2'.2 (4 / 5) hc1 1 (by omega) 6 (by norm_num) (by norm_num)
  have hC : st.nextCap s2.1 (1, 0) = ⟨2, by omega⟩ :=
    hnc_v s2.1 s2.2 (9 / 10) hc2 1 (by omega) 0 (by norm_num) (by norm_num)
  have hD : st.nextCap s2'.1 (1, 0) = ⟨1, by omega⟩ :=
    hnc_v s2'.1 s2'.2 (4 / 5) hc1 0 (by omega) 0 (by norm_num) (by norm_num)
  have hs1 : s1.1 = 0 := rfl
  have ha0 : (0 : ℕ) ∈ st.feasReplSet s1 :=
    Finset.mem_range.mpr (by rw [hs1, hM]; omega)
  have ha6 : (6 : ℕ) ∈ st.feasReplSet s1 :=
    Finset.mem_range.mpr (by rw [hs1, hM]; omega)
  have h1 : k.1 ≤ ⟨3, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
  have h2 : ¬ k.1 ≤ ⟨2, by omega⟩ := by simp [Fin.le_def, k]
  have h3 : ¬ k.1 ≤ ⟨1, by omega⟩ := by simp [Fin.le_def, k]
  have hviol : ProbabilityTheory.upperTailKernel (st.capMarginalPMF s1 1 0) k.1 s2.1 6 +
      ProbabilityTheory.upperTailKernel (st.capMarginalPMF s1 1 0) k.1 s2'.1 0 >
      ProbabilityTheory.upperTailKernel (st.capMarginalPMF s1 1 0) k.1 s2'.1 6 +
      ProbabilityTheory.upperTailKernel (st.capMarginalPMF s1 1 0) k.1 s2.1 0 := by
    rw [st.lema3_upperTailKernel_eq, st.lema3_upperTailKernel_eq,
      st.lema3_upperTailKernel_eq, st.lema3_upperTailKernel_eq, hA, hB, hC, hD]
    simp only [h1, h2, h3, ↓reduceIte]; norm_num
  have hnsub_sub : ¬ ProbabilityTheory.IsSubadditiveOn (st.feasReplSet s1 : Set ℕ)
      (fun u : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} ↦
        ProbabilityTheory.upperTailKernel (st.capMarginalPMF s1 1 0) k.1 u.1) := fun hsub ↦
    by linarith [hsub hsle 0 ha0 6 ha6 (by omega)]
  have hnsub_op : ¬ ProbabilityTheory.IsSubadditiveOn (st.feasReplSet s1 : Set ℕ)
      (ProbabilityTheory.upperTailKernel (st.opCapKernel 1) k) := by
    intro hsub
    have hq := hsub hsle 0 ha0 6 ha6 (by omega)
    rw [upperTailKernel_opCapKernel_eval st s1 1 k s2 6 (by rw [hA]; simp),
      upperTailKernel_opCapKernel_eval st s1 1 k s2' 0 (by rw [hD]; simp),
      upperTailKernel_opCapKernel_eval st s1 1 k s2' 6 (by rw [hB]; simp),
      upperTailKernel_opCapKernel_eval st s1 1 k s2 0 (by rw [hC]; simp)] at hq
    linarith
  exact ⟨st, s1, 1, 0, k, s2', s2, 0, 6, by rw [hdeg]; norm_num, by rw [hrc]; norm_num,
    hsle, by omega, hfeas0, hfeas6, hnsub_sub, hnsub_op, hviol⟩

/-- Lemma 1 (`\label{Thm1}`, `TS_Manuscript.tex:436, 1281`): Puterman Condition 4
(subadditivity of the upper-tail kernel $q_t(k \mid s^2_t, a^2_t)$ on $S^2 \times A'$) fails in
general on operational states and feasible actions ($1 + 0 > 0 + 0$). -/
theorem thm1_violates_puterman_cond4 :
    ∃ (st : BatterySwapStation) (s1 : Fin (st.batteries + 1)) (a1 : ℤ) (t : ℕ)
      (k s2' s2 : Fin (st.gridSteps + 2)) (a2' a2 : ℕ),
      s2' ≠ 0 ∧ s2' ≤ s2 ∧ a2' ≤ a2 ∧
        (a1, a2') ∈ st.feasActions (s1, s2') ∧
        (a1, a2) ∈ st.feasActions (s1, s2) ∧
        ¬ ProbabilityTheory.IsSubadditiveOn (st.feasReplSet s1 : Set ℕ)
          (ProbabilityTheory.upperTailKernel (st.capMarginalPMF s1 a1 t) k) ∧
        ProbabilityTheory.upperTailKernel (st.capMarginalPMF s1 a1 t) k s2 a2 +
          ProbabilityTheory.upperTailKernel (st.capMarginalPMF s1 a1 t) k s2' a2' >
          ProbabilityTheory.upperTailKernel (st.capMarginalPMF s1 a1 t) k s2' a2 +
          ProbabilityTheory.upperTailKernel (st.capMarginalPMF s1 a1 t) k s2 a2' := by
  obtain ⟨st, s1, a1, t, k, s2', s2, a2', a2, _, _, hsle, hale, hf0, hf6, hnsub, _, hviol⟩ :=
    thm1_violates_puterman_cond4_operational
  exact ⟨st, s1, a1, t, k.1, s2'.1, s2.1, a2', a2, s2'.2, hsle, hale, hf0, hf6,
    fun hsub ↦ hnsub (fun u v huv a ha b hb hab ↦ hsub huv a ha b hb hab), hviol⟩

/-! ### Counterexamples to Compiled Lemma 3, Claim 1,
  and Constant-$U$ Theorem 1 -/

private lemma lema2_station_witness (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlo : 775 / 1000 ≤ (8 - δ) / 10) :
    let st := mkTwoPointStation 10 10 4 (by decide) (by decide) (1 / 20) δ 10 1 1 1
      (by norm_num) (by norm_num) hδ0 hδ1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    let s1 : Fin (st.batteries + 1) := 0
    let s2 : Fin (st.gridSteps + 2) := ⟨1, by dsimp [st, mkTwoPointStation]; decide⟩
    s2 ≠ 0 ∧ s2 < ⟨st.gridSteps + 1, Nat.lt_succ_self _⟩ ∧
      ((1 : ℤ), 0) ∈ st.feasActions (s1, s2) ∧
      st.absorbingRealBound s2 1 = 5 * δ ∧
      st.rawNextCap s2 (1, 0) = (8 - δ) / 10 ∧
      st.nextCap s2 (1, 0) = s2 := by
  intro st s1 s2
  have hM : st.batteries = 10 := rfl
  have hΦ : st.plugins = 10 := rfl
  have hL : st.gridSteps = 4 := rfl
  have hth : st.threshold = 4 / 5 := rfl
  have heps : st.eps = 1 / 20 := rfl
  have hdeg : st.degradation = δ := rfl
  have hs2ne : s2 ≠ 0 := by simp [s2]
  have hs2lt : s2 < ⟨st.gridSteps + 1, Nat.lt_succ_self _⟩ := Fin.mk_lt_mk.mpr (by omega)
  have hfeas : ((1 : ℤ), 0) ∈ st.feasActions (s1, s2) :=
    zero_state_mem_feasActions_of_eq st hM hΦ s1 s2 1 0 rfl hs2ne (by omega)
      (by omega) (by omega) (by omega)
  have hc : st.capVal s2 = 4 / 5 := by
    rw [show s2 = ⟨0 + 1, by omega⟩ from rfl, st.capVal_succ, hth]; norm_num
  have hreal : st.absorbingRealBound s2 1 = 5 * δ := by
    rw [BatterySwapStation.absorbingRealBound_def, hc, hdeg, hM, hth]
    have hp : posAction (1 : ℤ) = 1 := by simp [posAction_def]
    have hn : negAction (1 : ℤ) = 0 := by simp [negAction_def]
    rw [hp, hn]; ring
  have hraw : st.rawNextCap s2 (1, 0) = (8 - δ) / 10 := by
    rw [show ((1 : ℤ), (0 : ℕ)) = (((1 : ℕ) : ℤ), 0) from rfl,
      rawNextCap_nonneg_charge, hc, hM, hdeg]
    ring
  have hnc : st.nextCap s2 (1, 0) = s2 := by
    refine nextCap_of_raw_bounds st hs2ne (1, 0) 0 (by omega) ?_ ?_ <;>
      · rw [hraw, hth, heps]; norm_num; linarith
  exact ⟨hs2ne, hs2lt, hfeas, hreal, hraw, hnc⟩

/-- Counterexample witnessing floor-vs-ceiling and rounding discrepancies in compiled Lemma 3
(`\label{lema2}`, `TS_Manuscript.tex:1109, 1130, 1172–1173`): `a2 = 0` satisfies
`absorbingThreshold s2 1 = 0 ≤ 0`, yet `rawNextCap s2 (1, 0) = 79 / 100 < 4 / 5`, whereas grid
rounding keeps `nextCap s2 (1, 0) = s2 ≠ 0`. -/
theorem lema2_floor_rounding_counterexample :
    ∃ (st : BatterySwapStation) (s1 : Fin (st.batteries + 1))
      (s2 : Fin (st.gridSteps + 2)) (a1 : ℤ) (a2 : ℕ),
      s2 ≠ 0 ∧ s2 < ⟨st.gridSteps + 1, Nat.lt_succ_self _⟩ ∧
        (a1, a2) ∈ st.feasActions (s1, s2) ∧
        st.absorbingRealBound s2 a1 = 1 / 2 ∧
        st.absorbingThreshold s2 a1 ≤ (a2 : ℤ) ∧
        st.rawNextCap s2 (a1, a2) < st.threshold ∧
        st.nextCap s2 (a1, a2) = s2 ∧
        st.nextCap s2 (a1, a2) ≠ 0 := by
  let st := mkTwoPointStation 10 10 4 (by decide) (by decide) (1 / 20) (1 / 10) 10 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let s1 : Fin (st.batteries + 1) := 0
  let s2 : Fin (st.gridSteps + 2) := ⟨1, by dsimp [st, mkTwoPointStation]; decide⟩
  obtain ⟨hs2ne, hs2lt, hfeas, hreal, hraw, hnc⟩ :=
    lema2_station_witness (1 / 10) (by norm_num) (by norm_num) (by norm_num)
  have hreal' : st.absorbingRealBound s2 1 = 1 / 2 := hreal.trans (by norm_num)
  have hfl : st.absorbingThreshold s2 1 = 0 := by
    rw [BatterySwapStation.absorbingThreshold_def, hreal']
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hlt : st.rawNextCap s2 (1, 0) < st.threshold := by
    change st.rawNextCap s2 (1, 0) < 4 / 5
    rw [hraw]; norm_num
  exact ⟨st, s1, s2, 1, 0, hs2ne, hs2lt, hfeas, hreal',
    by rw [hfl]; rfl, hlt, hnc, by rw [hnc]; exact hs2ne⟩

/-- Direct disproof of literal compiled Lemma 3 for the discretized MDP transition
`nextCap`: with `δ = 21/100`, `a2 = 0` satisfies `(0 : ℤ) < absorbingThreshold s2 1` (`0 < 1`)
and `rawNextCap s2 (1, 0) = 779/1000 < 4/5`, yet `nextCap s2 (1, 0) = s2 ≠ 0`. -/
theorem lema2_discretized_counterexample :
    ∃ (st : BatterySwapStation) (s1 : Fin (st.batteries + 1))
      (s2 : Fin (st.gridSteps + 2)) (a1 : ℤ) (a2 : ℕ),
      s2 ≠ 0 ∧ s2 < ⟨st.gridSteps + 1, Nat.lt_succ_self _⟩ ∧
        (a1, a2) ∈ st.feasActions (s1, s2) ∧
        (a2 : ℤ) < st.absorbingThreshold s2 a1 ∧
        st.rawNextCap s2 (a1, a2) < st.threshold ∧
        st.nextCap s2 (a1, a2) = s2 ∧
        st.nextCap s2 (a1, a2) ≠ 0 := by
  let st := mkTwoPointStation 10 10 4 (by decide) (by decide) (1 / 20) (21 / 100) 10 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let s1 : Fin (st.batteries + 1) := 0
  let s2 : Fin (st.gridSteps + 2) := ⟨1, by dsimp [st, mkTwoPointStation]; decide⟩
  obtain ⟨hs2ne, hs2lt, hfeas, hreal, hraw, hnc⟩ :=
    lema2_station_witness (21 / 100) (by norm_num) (by norm_num) (by norm_num)
  have hfl : st.absorbingThreshold s2 1 = 1 := by
    rw [BatterySwapStation.absorbingThreshold_def, hreal]
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hlt : st.rawNextCap s2 (1, 0) < st.threshold := by
    change st.rawNextCap s2 (1, 0) < 4 / 5
    rw [hraw]; norm_num
  exact ⟨st, s1, s2, 1, 0, hs2ne, hs2lt, hfeas,
    by rw [hfl]; omega, hlt, hnc, by rw [hnc]; exact hs2ne⟩

private def claim1Station : BatterySwapStation :=
  mkTwoPointStation 100 100 20 (by decide) (by decide) (1 / 100) (1 / 100) 10 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma claim1_counterexample_of_params (st : BatterySwapStation)
    (hM : st.batteries = 100) (hΦ : st.plugins = 100) (hL : st.gridSteps = 20)
    (hth : st.threshold = 4 / 5) (heps : st.eps = 1 / 100) (hdeg : st.degradation = 1 / 100) :
    ∃ (s1 : Fin (st.batteries + 1)) (s2 : Fin (st.gridSteps + 2)) (a1 : ℤ) (a2' a2 : ℕ),
      s2 ≠ 0 ∧ s2 < ⟨st.gridSteps + 1, Nat.lt_succ_self _⟩ ∧
        a2' ≤ a2 ∧ (a1, a2') ∈ st.feasActions (s1, s2) ∧
        (a1, a2) ∈ st.feasActions (s1, s2) ∧
        ((a2 - a2' : ℕ) : ℝ) ≤ (st.batteries : ℝ) * st.eps / (2 * (1 - st.capVal s2)) ∧
        st.rawNextCap s2 (a1, a2) - st.rawNextCap s2 (a1, a2') ≤ st.eps / 2 ∧
        st.nextCap s2 (a1, a2) ≠ st.nextCap s2 (a1, a2') := by
  let s1 : Fin (st.batteries + 1) := 0
  let s2 : Fin (st.gridSteps + 2) := ⟨2, by omega⟩
  have hs2ne : s2 ≠ 0 := by simp [s2]
  have hs2lt : s2 < ⟨st.gridSteps + 1, Nat.lt_succ_self _⟩ := Fin.mk_lt_mk.mpr (by omega)
  have hs1_val : s1.1 = 0 := rfl
  have hfeas0 : ((60 : ℤ), 0) ∈ st.feasActions (s1, s2) :=
    zero_state_mem_feasActions_of_eq st hM hΦ s1 s2 60 0 hs1_val hs2ne (by omega)
      (by omega) (by omega) (by omega)
  have hfeas2 : ((60 : ℤ), 2) ∈ st.feasActions (s1, s2) :=
    zero_state_mem_feasActions_of_eq st hM hΦ s1 s2 60 2 hs1_val hs2ne (by omega)
      (by omega) (by omega) (by omega)
  have hc : st.capVal s2 = 81 / 100 := by
    rw [show s2 = ⟨1 + 1, by omega⟩ from rfl, st.capVal_succ, hth, heps]; norm_num
  have hraw2 : st.rawNextCap s2 (60, 2) = 8078 / 10000 := by
    rw [show ((60 : ℤ), (2 : ℕ)) = (((60 : ℕ) : ℤ), 2) from rfl,
      rawNextCap_nonneg_charge, hc, hM, hdeg]; norm_num
  have hraw0 : st.rawNextCap s2 (60, 0) = 8040 / 10000 := by
    rw [show ((60 : ℤ), (0 : ℕ)) = (((60 : ℕ) : ℤ), 0) from rfl,
      rawNextCap_nonneg_charge, hc, hM, hdeg]; norm_num
  have hbound : ((2 - 0 : ℕ) : ℝ) ≤ (st.batteries : ℝ) * st.eps / (2 * (1 - st.capVal s2)) := by
    rw [hc, hM, heps]; norm_num
  have hdiff : st.rawNextCap s2 (60, 2) - st.rawNextCap s2 (60, 0) ≤ st.eps / 2 := by
    rw [hraw2, hraw0, heps]; norm_num
  have hn2 : st.nextCap s2 (60, 2) = ⟨2, by omega⟩ :=
    nextCap_of_raw_bounds st hs2ne (60, 2) 1 (by omega)
      (by rw [hraw2, hth, heps]; norm_num) (by rw [hraw2, hth, heps]; norm_num)
  have hn0 : st.nextCap s2 (60, 0) = ⟨1, by omega⟩ :=
    nextCap_of_raw_bounds st hs2ne (60, 0) 0 (by omega)
      (by rw [hraw0, hth, heps]; norm_num) (by rw [hraw0, hth, heps]; norm_num)
  exact ⟨s1, s2, 60, 0, 2, hs2ne, hs2lt, by omega, hfeas0, hfeas2, hbound, hdiff,
    by rw [hn2, hn0]; simp⟩

/-- Counterexample to `Claim 1` in the proof of Theorem 1 (`TS_Manuscript.tex:1428`):
`j2A - j2C ≤ eps / 2` and `a2 - a2' ≤ M * eps / (2 * (1 - capVal s2))` hold, yet
`nextCap s2 (60, 2) ≠ nextCap s2 (60, 0)` because `0.8078` and `0.8040` straddle the midpoint
`0.805`. -/
theorem claim1_counterexample :
    ∃ (st : BatterySwapStation) (s1 : Fin (st.batteries + 1))
      (s2 : Fin (st.gridSteps + 2)) (a1 : ℤ) (a2' a2 : ℕ),
      s2 ≠ 0 ∧ s2 < ⟨st.gridSteps + 1, Nat.lt_succ_self _⟩ ∧
        a2' ≤ a2 ∧ (a1, a2') ∈ st.feasActions (s1, s2) ∧
        (a1, a2) ∈ st.feasActions (s1, s2) ∧
        ((a2 - a2' : ℕ) : ℝ) ≤ (st.batteries : ℝ) * st.eps / (2 * (1 - st.capVal s2)) ∧
        st.rawNextCap s2 (a1, a2) - st.rawNextCap s2 (a1, a2') ≤ st.eps / 2 ∧
        st.nextCap s2 (a1, a2) ≠ st.nextCap s2 (a1, a2') := by
  obtain ⟨s1, s2, a1, a2', a2, h⟩ :=
    claim1_counterexample_of_params claim1Station rfl rfl rfl rfl rfl rfl
  exact ⟨claim1Station, s1, s2, a1, a2', a2, h⟩

private def constUStation : BatterySwapStation :=
  mkTwoPointStation 100 55 20 (by decide) (by decide) (1 / 100) (1 / 100) 100 1 1 382
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma constU_swapRate (st : BatterySwapStation) (hth : st.threshold = 4 / 5)
    (heps : st.eps = 1 / 100) (hβ : st.beta = 100)
    (m : ℕ) (hm : m ≤ st.gridSteps) :
    st.swapRate ⟨m + 1, by omega⟩ = 100 + 5 * (m : ℝ) := by
  have hne : (⟨m + 1, by omega⟩ : Fin (st.gridSteps + 2)) ≠ 0 := by simp
  simp only [BatterySwapStation.swapRate_def, hne, ↓reduceIte, st.capVal_succ, hβ, hth, heps]
  ring

private lemma constU_nextCap_step (st : BatterySwapStation) (hM : st.batteries = 100)
    (hth : st.threshold = 4 / 5) (heps : st.eps = 1 / 100) (hdeg : st.degradation = 1 / 100)
    {u : Fin (st.gridSteps + 2)} (hu : u ≠ 0)
    {c : ℝ} (hc : st.capVal u = c) (m : ℕ) (hm : m ≤ st.gridSteps) (a1n a2 : ℕ)
    (hlo : 4 / 5 + ((m : ℝ) - 1 / 2) * (1 / 100) ≤
      (c * (100 - (a2 : ℝ)) + (a2 : ℝ) - (1 / 100) * (a1n : ℝ)) / 100)
    (hhi : (c * (100 - (a2 : ℝ)) + (a2 : ℝ) - (1 / 100) * (a1n : ℝ)) / 100 <
      4 / 5 + ((m : ℝ) + 1 / 2) * (1 / 100)) :
    st.nextCap u ((a1n : ℤ), a2) = ⟨m + 1, by omega⟩ := by
  refine nextCap_of_raw_bounds st hu ((a1n : ℤ), a2) m hm ?_ ?_ <;>
    · rwa [rawNextCap_nonneg_charge, hc, hM, hdeg, hth, heps]

private lemma constU_opt_unique (st : BatterySwapStation)
    (hM : st.batteries = 100) (hΦ : st.plugins = 55) (hth : st.threshold = 4 / 5)
    (heps : st.eps = 1 / 100) (hdeg : st.degradation = 1 / 100)
    (hcc : st.chargeCost 1 = 1) (hrc : st.replaceCost 1 = 382)
    (s1 : Fin (st.batteries + 1)) (hs1 : s1.1 = 0)
    {u : Fin (st.gridSteps + 2)} (hu : u ≠ 0) {c : ℝ} (hc : st.capVal u = c)
    (hc_cases : c = 81 / 100 ∨ c = 82 / 100)
    (m targetA2 : ℕ) (hm : m ≤ st.gridSteps)
    (hm_cases : (m = 1 ∧ targetA2 = 0) ∨ (m = 2 ∧ targetA2 = 1))
    (hsw : st.swapRate ⟨m + 1, by omega⟩ = 100 + 5 * (m : ℝ))
    (hsw_pred : st.swapRate ⟨m, by omega⟩ = 100 + 5 * ((m - 1 : ℕ) : ℝ))
    (hnc0_lo : ∀ a1n : ℕ, a1n ≤ 50 → st.nextCap u ((a1n : ℤ), 0) = ⟨m + 1, by omega⟩)
    (hnc0_hi : ∀ a1n : ℕ, 51 ≤ a1n → a1n ≤ 55 →
      st.nextCap u ((a1n : ℤ), 0) = ⟨m, by omega⟩)
    (hnc1 : ∀ a1n : ℕ, a1n ≤ 55 → st.nextCap u ((a1n : ℤ), 1) = ⟨m + 1, by omega⟩)
    {a : ℤ × ℕ} (ha : a ∈ (st.feasActions (s1, u)).filter (fun x ↦ x.2 ≤ 1))
    (hmax : ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward
      1 st.terminalReward (s1, u) ((55 : ℤ), targetA2) ≤
      ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward
      1 st.terminalReward (s1, u) a) :
    a = (55, targetA2) := by
  have hq : ∀ {x1 : ℤ} {x2 : ℕ},
      (x1, x2) ∈ (st.feasActions (s1, u)).filter (fun x ↦ x.2 ≤ 1) →
      ∃ x1n : ℕ, x1n ≤ 55 ∧ x1 = (x1n : ℤ) ∧ x2 ≤ 1 ∧
        ProbabilityTheory.fhActionVal st.transitionPMF st.expectedReward 1
          st.terminalReward (s1, u) (x1, x2) =
          -(x1n : ℝ) - 382 * (x2 : ℝ) +
            st.swapRate (st.nextCap u (x1, x2)) * ((x1n : ℝ) + (x2 : ℝ)) := by
    intro x1 x2 hx
    rw [Finset.mem_filter] at hx
    obtain ⟨_, hlo, hhi⟩ := (st.mem_feasActions_pos_iff hu).mp hx.1
    have h0le : 0 ≤ x1 := by
      have hmax0 : max (-(s1.1 : ℤ)) (-(st.plugins : ℤ)) = 0 := by rw [hs1, hΦ]; norm_num
      omega
    have hx1_55 : x1 ≤ 55 := by have := hhi.trans (min_le_right _ _); rw [hΦ] at this; omega
    have hx1n : x1 = (x1.toNat : ℤ) := (Int.toNat_of_nonneg h0le).symm
    have hnc : st.nextCap u (x1, x2) ≠ 0 := by
      intro hz
      have hlt := (st.nextCap_eq_zero_iff hu (x1, x2)).mp hz
      have hlb : st.threshold - st.eps / 2 ≤ st.rawNextCap u (x1, x2) := by
        rw [hx1n, rawNextCap_nonneg_charge, hc, hM, hdeg, hth, heps]
        have : (x1.toNat : ℝ) ≤ 55 := by exact_mod_cast (by omega : x1.toNat ≤ 55)
        have : (0 : ℝ) ≤ x2 := Nat.cast_nonneg x2
        have : (x2 : ℝ) ≤ 1 := by exact_mod_cast hx.2
        rcases hc_cases with rfl | rfl <;> nlinarith
      linarith
    refine ⟨x1.toNat, by omega, hx1n, hx.2, ?_⟩
    have hval := fhActionVal_terminal_s1_zero_nonneg st s1 hs1 hu
      (hx1n ▸ hx.1) (hx1n ▸ hnc)
    rw [← hx1n] at hval; rw [hval, hcc, hrc]; ring
  rcases a with ⟨a1, a2⟩
  have htarget : targetA2 ≤ 1 := by rcases hm_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have h55_mem : ((55 : ℤ), targetA2) ∈ (st.feasActions (s1, u)).filter (fun x ↦ x.2 ≤ 1) :=
    Finset.mem_filter.mpr ⟨zero_state_mem_feasActions_of_eq st hM hΦ s1 u 55 targetA2
      hs1 hu (by omega) (by omega) (by omega) (by omega), htarget⟩
  obtain ⟨a1n, ha1n55, ha1eq, ha2le, hq_a⟩ := hq ha
  obtain ⟨w55, _, hw55, _, hq_55⟩ := hq h55_mem
  rw [show w55 = 55 by omega] at hq_55
  rw [hq_a, hq_55] at hmax
  have h55_rhs : -((55 : ℕ) : ℝ) - 382 * (targetA2 : ℝ) +
      st.swapRate (st.nextCap u ((55 : ℤ), targetA2)) * (((55 : ℕ) : ℝ) + (targetA2 : ℝ)) =
      if targetA2 = 0 then -(55 : ℝ) + (55 : ℝ) * (100 + 5 * ((m - 1 : ℕ) : ℝ))
      else -(55 : ℝ) - 382 + 56 * (100 + 5 * (m : ℝ)) := by
    rcases hm_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h55 := hnc0_hi 55 (by decide) le_rfl
      rw [show ((55 : ℕ) : ℤ) = 55 from rfl] at h55
      simp only [CharP.cast_eq_zero, mul_zero, add_zero, ↓reduceIte]
      rw [h55, hsw_pred]; norm_num
    · have h55 := hnc1 55 le_rfl
      rw [show ((55 : ℕ) : ℤ) = 55 from rfl] at h55
      simp only [Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one]
      rw [h55, hsw]; norm_num
  simp only [Nat.cast_ofNat] at h55_rhs hmax
  rw [h55_rhs] at hmax
  rcases Nat.eq_zero_or_pos a2 with rfl | ha2_pos
  · simp only [CharP.cast_eq_zero, mul_zero, sub_zero, add_zero] at hmax
    by_cases ha1_50 : a1n ≤ 50
    · rw [ha1eq, hnc0_lo a1n ha1_50, hsw] at hmax
      have : (a1n : ℝ) ≤ 50 := by exact_mod_cast ha1_50
      rcases hm_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hmax <;> linarith
    · have h51 : 51 ≤ a1n := by omega
      rw [ha1eq, hnc0_hi a1n h51 ha1n55, hsw_pred] at hmax
      rcases hm_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have : (a1n : ℝ) ≤ 55 := by exact_mod_cast ha1n55
        simp at hmax
        have ha1_eq55 : a1n = 55 := by
          by_contra hne
          have : (a1n : ℝ) < 55 := by exact_mod_cast (by omega : a1n < 55)
          linarith
        exact Prod.ext (by rw [ha1eq, ha1_eq55]; rfl) rfl
      · have : (a1n : ℝ) ≤ 55 := by exact_mod_cast ha1n55
        simp at hmax; linarith
  · have ha2_1 : a2 = 1 := by omega
    subst ha2_1
    simp only [Nat.cast_one, mul_one] at hmax
    rw [ha1eq, hnc1 a1n ha1n55, hsw] at hmax
    rcases hm_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : (a1n : ℝ) ≤ 55 := by exact_mod_cast ha1n55
      simp at hmax; linarith
    · have ha1_eq55 : a1n = 55 := by
        by_contra hne
        have : (a1n : ℝ) < 55 := by exact_mod_cast (by omega : a1n < 55)
        simp at hmax; linarith
      exact Prod.ext (by rw [ha1eq, ha1_eq55]; rfl) rfl

private lemma thm2_constU_of_params (st : BatterySwapStation)
    (hM : st.batteries = 100) (hΦ : st.plugins = 55) (hL : st.gridSteps = 20)
    (hth : st.threshold = 4 / 5) (heps : st.eps = 1 / 100) (hdeg : st.degradation = 1 / 100)
    (hβ : st.beta = 100) (hN : st.horizon = 2)
    (hcc : st.chargeCost 1 = 1) (hrc : st.replaceCost 1 = 382) :
    ∃ (U : ℕ) (s1 : Fin (st.batteries + 1))
      (s2' s2 : Fin (st.gridSteps + 2)),
      s2' ≠ 0 ∧ s2 ≠ 0 ∧ s2' < s2 ∧
      (U : ℝ) < (st.batteries : ℝ) * st.eps / (2 * (1 - st.threshold)) ∧
      let feasConstU : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → Finset (ℤ × ℕ) :=
        fun _ s ↦ (st.feasActions s).filter fun a ↦ a.2 ≤ U
      (∀ t : ℕ, ∀ u v : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0},
        feasConstU t (s1, u.1) = feasConstU t (s1, v.1)) ∧
      ∀ (hfeas : ∀ t s, (feasConstU t s).Nonempty)
        (π : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ),
        ProbabilityTheory.IsFhFeasiblePolicy feasConstU st.horizon π →
        (∀ t ≤ st.horizon,
          ProbabilityTheory.fhPolicyValue st.transitionPMF st.expectedReward st.terminalReward
            st.horizon π t =
          ProbabilityTheory.fhOptValue feasConstU hfeas st.transitionPMF st.expectedReward
            st.terminalReward st.horizon t) →
        (π 1 (s1, s2')).2 = 0 ∧ (π 1 (s1, s2)).2 = 1 ∧
          (π 1 (s1, s2')).2 < (π 1 (s1, s2)).2 ∧
          ¬ Antitone (fun u : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} ↦
            (π 1 (s1, u.1)).2) := by
  let s1 : Fin (st.batteries + 1) := 0
  let s2' : Fin (st.gridSteps + 2) := ⟨2, by omega⟩
  let s2 : Fin (st.gridSteps + 2) := ⟨3, by omega⟩
  have hs2'ne : s2' ≠ 0 := by simp [s2']
  have hs2ne : s2 ≠ 0 := by simp [s2]
  have hs2lt : s2' < s2 := Fin.mk_lt_mk.mpr (by omega)
  have hUbound : ((1 : ℕ) : ℝ) < (st.batteries : ℝ) * st.eps / (2 * (1 - st.threshold)) := by
    rw [hM, heps, hth]; norm_num
  refine ⟨1, s1, s2', s2, hs2'ne, hs2ne, hs2lt, hUbound, ?_⟩
  dsimp only
  have hsame : ∀ (t : ℕ) (u v : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0}),
      (st.feasActions (s1, u.1)).filter (fun a ↦ a.2 ≤ 1) =
        (st.feasActions (s1, v.1)).filter (fun a ↦ a.2 ≤ 1) := fun t u v ↦ by
    ext ⟨a1, a2⟩
    simp only [Finset.mem_filter, st.mem_feasActions_pos_iff u.2, st.mem_feasActions_pos_iff v.2]
  refine ⟨hsame, fun hfeas π hπfeas hπopt ↦ ?_⟩
  have hgreedy := stage1_greedy_of_opt st hN _ hfeas π hπfeas hπopt
  obtain ⟨hfeas_pi, hmax⟩ := (ProbabilityTheory.isFhStageGreedy_iff_forall _ _ _ _).mp hgreedy
  have hc2 : st.capVal s2' = 81 / 100 := by
    rw [show s2' = ⟨1 + 1, by omega⟩ from rfl, st.capVal_succ, hth, heps]; norm_num
  have hc3 : st.capVal s2 = 82 / 100 := by
    rw [show s2 = ⟨2 + 1, by omega⟩ from rfl, st.capVal_succ, hth, heps]; norm_num
  have hs1_val : s1.1 = 0 := rfl
  have h55_0_mem : ((55 : ℤ), 0) ∈ (st.feasActions (s1, s2')).filter (fun a ↦ a.2 ≤ 1) :=
    Finset.mem_filter.mpr ⟨zero_state_mem_feasActions_of_eq st hM hΦ s1 s2' 55 0
      hs1_val hs2'ne (by omega) (by omega) (by omega) (by omega), by omega⟩
  have h55_1_mem : ((55 : ℤ), 1) ∈ (st.feasActions (s1, s2)).filter (fun a ↦ a.2 ≤ 1) :=
    Finset.mem_filter.mpr ⟨zero_state_mem_feasActions_of_eq st hM hΦ s1 s2 55 1
      hs1_val hs2ne (by omega) (by omega) (by omega) (by omega), by omega⟩
  have hpi_s2' : π 1 (s1, s2') = (55, 0) :=
    constU_opt_unique st hM hΦ hth heps hdeg hcc hrc s1 hs1_val hs2'ne hc2 (Or.inl rfl) 1 0
      (by omega) (Or.inl ⟨rfl, rfl⟩)
      (constU_swapRate st hth heps hβ 1 (by omega)) (constU_swapRate st hth heps hβ 0 (by omega))
      (fun a1n ha1n ↦ constU_nextCap_step st hM hth heps hdeg hs2'ne hc2 1 (by omega) a1n 0
        (by simp; linarith [show (a1n : ℝ) ≤ 50 by exact_mod_cast ha1n])
        (by simp; linarith [Nat.cast_nonneg (α := ℝ) a1n]))
      (fun a1n h51 h55 ↦ constU_nextCap_step st hM hth heps hdeg hs2'ne hc2 0 (by omega) a1n 0
        (by simp; linarith [show (a1n : ℝ) ≤ 55 by exact_mod_cast h55])
        (by simp; linarith [show (51 : ℝ) ≤ a1n by exact_mod_cast h51]))
      (fun a1n ha1n ↦ constU_nextCap_step st hM hth heps hdeg hs2'ne hc2 1 (by omega) a1n 1
        (by simp; linarith [show (a1n : ℝ) ≤ 55 by exact_mod_cast ha1n])
        (by simp; linarith [Nat.cast_nonneg (α := ℝ) a1n]))
      (hfeas_pi (s1, s2')) (hmax (s1, s2') (55, 0) h55_0_mem)
  have hpi_s2 : π 1 (s1, s2) = (55, 1) :=
    constU_opt_unique st hM hΦ hth heps hdeg hcc hrc s1 hs1_val hs2ne hc3 (Or.inr rfl) 2 1
      (by omega) (Or.inr ⟨rfl, rfl⟩)
      (constU_swapRate st hth heps hβ 2 (by omega)) (constU_swapRate st hth heps hβ 1 (by omega))
      (fun a1n ha1n ↦ constU_nextCap_step st hM hth heps hdeg hs2ne hc3 2 (by omega) a1n 0
        (by simp; linarith [show (a1n : ℝ) ≤ 50 by exact_mod_cast ha1n])
        (by simp; linarith [Nat.cast_nonneg (α := ℝ) a1n]))
      (fun a1n h51 h55 ↦ constU_nextCap_step st hM hth heps hdeg hs2ne hc3 1 (by omega) a1n 0
        (by simp; linarith [show (a1n : ℝ) ≤ 55 by exact_mod_cast h55])
        (by simp; linarith [show (51 : ℝ) ≤ a1n by exact_mod_cast h51]))
      (fun a1n ha1n ↦ constU_nextCap_step st hM hth heps hdeg hs2ne hc3 2 (by omega) a1n 1
        (by simp; linarith [show (a1n : ℝ) ≤ 55 by exact_mod_cast ha1n])
        (by simp; linarith [Nat.cast_nonneg (α := ℝ) a1n]))
      (hfeas_pi (s1, s2)) (hmax (s1, s2) (55, 1) h55_1_mem)
  refine ⟨by rw [hpi_s2'], by rw [hpi_s2], by rw [hpi_s2', hpi_s2]; omega, ?_⟩
  intro hanti
  have hle := hanti (Subtype.mk_le_mk.mpr hs2lt.le :
    (⟨s2', hs2'ne⟩ : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0}) ≤ ⟨s2, hs2ne⟩)
  dsimp only at hle; rw [hpi_s2', hpi_s2] at hle; omega

/-- Counterexample to Theorem 1 on operational states with a constant replacement
bound $U = 1 < \frac{M \varepsilon}{2(1 - \theta)} = \frac{5}{2}$ and identical feasible action
sets across all operational states: when $a^1_t \neq 0$ is permitted, every optimal policy chooses
$a^2 = 0$ at $s^2 = 0.81$ and $a^2 = 1$ at $s^2 = 0.82$. -/
theorem thm2_counterexample_operational_constU :
    ∃ (st : BatterySwapStation) (U : ℕ) (s1 : Fin (st.batteries + 1))
      (s2' s2 : Fin (st.gridSteps + 2)),
      s2' ≠ 0 ∧ s2 ≠ 0 ∧ s2' < s2 ∧
      (U : ℝ) < (st.batteries : ℝ) * st.eps / (2 * (1 - st.threshold)) ∧
      let feasConstU : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → Finset (ℤ × ℕ) :=
        fun _ s ↦ (st.feasActions s).filter fun a ↦ a.2 ≤ U
      (∀ t : ℕ, ∀ u v : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0},
        feasConstU t (s1, u.1) = feasConstU t (s1, v.1)) ∧
      ∀ (hfeas : ∀ t s, (feasConstU t s).Nonempty)
        (π : ℕ → Fin (st.batteries + 1) × Fin (st.gridSteps + 2) → ℤ × ℕ),
        ProbabilityTheory.IsFhFeasiblePolicy feasConstU st.horizon π →
        (∀ t ≤ st.horizon,
          ProbabilityTheory.fhPolicyValue st.transitionPMF st.expectedReward st.terminalReward
            st.horizon π t =
          ProbabilityTheory.fhOptValue feasConstU hfeas st.transitionPMF st.expectedReward
            st.terminalReward st.horizon t) →
        (π 1 (s1, s2')).2 = 0 ∧ (π 1 (s1, s2)).2 = 1 ∧
          (π 1 (s1, s2')).2 < (π 1 (s1, s2)).2 ∧
          ¬ Antitone (fun u : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} ↦
            (π 1 (s1, u.1)).2) := by
  obtain ⟨U, s1, s2', s2, h⟩ :=
    thm2_constU_of_params constUStation rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact ⟨constUStation, U, s1, s2', s2, h⟩

end Papers.arxiv_2105_07026

end
end
