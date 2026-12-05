module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales Ponce, "The Pony Express Communication Problem", arXiv:2105.03545,
   https://arxiv.org/abs/2105.03545. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03545.BroadcastDecisionComplete

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section 4.2: Offline Broadcast Approximation Scheme and Optimal Schedule Attainment

This module formalizes the offline Broadcast results of *The Pony Express Communication Problem*
(`arXiv:2105.03545`, `main.tex:704, 1067-1147`):

- Compactness attainment of an optimal Broadcast schedule (`exists_optBroadcast_schedule`) and the
  full optimal-schedule form of Lemma 4.1 (`lemma:b_helper`, `main.tex:704`).
- The exact bisection-based offline FPTAS (`brOfflineFptasAlg`, `thm_br_offline_fptas`) and
  additive `ε`-approximation scheme (`brOfflineAdditiveAlg`, `thm_br_offline_additive`,
  `thm_br_offline`, `thm:br_offline`, `main.tex:1072`) running in `Cslib.Algorithms.Lean.TimeM ℕ`
  in `O(n^2 log(1/ε))` (hence `O(n^2 log n log(1/ε))`) time.
- Concrete witnesses (`thm_br_offline_formula_discrepancy`) for the equal-speed denominator and
  incoming-relay gaps in the proof formula of `main.tex:1096-1108`.

## Main definitions

- `brBisectM`: binary search over `[lo, hi]` querying `canBroadcastAlg` in `TimeM ℕ`.
- `brOfflineFptasAlg`: `(1 + ε)`-multiplicative FPTAS for offline Broadcast.
- `brOfflineAdditiveAlg`: additive `ε`-approximation algorithm for offline Broadcast.

## Main results

- `exists_optBroadcast_schedule`: every nonempty Broadcast instance on `[-1, 1]` attains
  `optBroadcast r`.
- `lemma_b_helper`: optimal-schedule form of Lemma 4.1 (`lemma:b_helper`).
- `thm_br_offline_fptas`: multiplicative `(1 + ε)` FPTAS running in `O(n^2 log(1/ε))` ticks.
- `thm_br_offline_additive`, `thm_br_offline`: additive `ε`-approximation (`thm:br_offline`).
- `thm_br_offline_formula_discrepancy`: concrete witnesses for `main.tex:1096-1108`.
-/

public section

namespace Papers.arxiv_2105_03545

open Cslib.Algorithms.Lean Filter Topology

/-! ### Part 1: McShane Extension, Compactness Attainment, and Lemma 4.1 (`lemma:b_helper`) -/

/-- Finite McShane-Whitney `v`-Lipschitz extension interpolating a finite table `(ts a, ys a)`. -/
private noncomputable def mcShaneTraj {m : ℕ} (hm : 0 < m) (v : ℝ) (ts ys : Fin m → ℝ)
    (t : ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun a ↦ ys a + v * |t - ts a|)

private theorem mcShaneTraj_lip {m : ℕ} (hm : 0 < m) {v : ℝ} (hv : 0 < v)
    (ts ys : Fin m → ℝ) :
    LipschitzWith ⟨v, hv.le⟩ (mcShaneTraj hm v ts ys) := by
  apply lipschitzWith_of_abs_sub_le
  intro t₁ t₂
  have hle : ∀ x y : ℝ, mcShaneTraj hm v ts ys x - mcShaneTraj hm v ts ys y ≤ v * |x - y| := by
    intro x y
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf'
      (⟨⟨0, hm⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin m)).Nonempty)
      (fun a ↦ ys a + v * |y - ts a|)
    have h1 : mcShaneTraj hm v ts ys x ≤ ys a + v * |x - ts a| :=
      Finset.inf'_le (fun b ↦ ys b + v * |x - ts b|) (Finset.mem_univ a)
    have h2 : mcShaneTraj hm v ts ys y = ys a + v * |y - ts a| := ha
    have htri : |x - ts a| ≤ |x - y| + |y - ts a| := abs_sub_le x y (ts a)
    nlinarith
  change |mcShaneTraj hm v ts ys t₁ - mcShaneTraj hm v ts ys t₂| ≤ v * |t₁ - t₂|
  rw [abs_le]
  exact ⟨by have := hle t₂ t₁; rw [abs_sub_comm] at this; linarith, hle t₁ t₂⟩

private theorem mcShaneTraj_eval {m : ℕ} (hm : 0 < m) {v : ℝ} (ts ys : Fin m → ℝ)
    (hcompat : ∀ a b : Fin m, |ys a - ys b| ≤ v * |ts a - ts b|) (b : Fin m) :
    mcShaneTraj hm v ts ys (ts b) = ys b := by
  apply le_antisymm
  · have h := Finset.inf'_le (f := fun a ↦ ys a + v * |ts b - ts a|) (Finset.mem_univ b)
    simpa [mcShaneTraj] using h
  · apply Finset.le_inf'
    intro a _
    have h1 := (abs_le.mp (hcompat b a)).2
    linarith

/-- Every nonempty Broadcast instance on `[-1, 1]` admits a genuine Lipschitz schedule achieving
the exact infimum `optBroadcast r`. -/
theorem exists_optBroadcast_schedule {n : ℕ} {r : Fin n → Robot}
    (hn : 0 < n) (hi : OnSymmInterval r) :
    ∃ s : Schedule r, SolvesBroadcast s (optBroadcast r) := by
  classical
  set Tstar := optBroadcast r
  have hTstar_nn : 0 ≤ Tstar := optBroadcast_nonneg r
  set Vmax := maxSpeed r hn
  have hVmax_pos : 0 < Vmax := maxSpeed_pos r hn
  -- For every `k : ℕ`, pick a schedule `sSeq k` solving Broadcast by `Tstar + 1 / (k + 1)`.
  have hex_seq : ∀ k : ℕ, ∃ s : Schedule r, SolvesBroadcast s (Tstar + 1 / ((k : ℝ) + 1)) := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hlt : ∃ s : Schedule r, ∃ T : ℝ,
        SolvesBroadcast s T ∧ T < Tstar + 1 / ((k : ℝ) + 1) := by
      by_contra hall
      push Not at hall
      have hle : Tstar + 1 / ((k : ℝ) + 1) ≤ Tstar :=
        le_optBroadcast hn fun s T hs ↦ hall s T hs
      linarith
    obtain ⟨s, T, hs, hTlt⟩ := hlt
    exact ⟨s, hs.mono hTlt.le⟩
  choose sSeq hsSeq using hex_seq
  -- Extract injective minimal relay chains `cPos k`, `cNeg k` for every `k`.
  have hchains : ∀ k : ℕ, ∃ (cP : RelayChain (sSeq k)) (cN : RelayChain (sSeq k).reflect),
      (sSeq k).traj cP.lastRobot cP.endTime = 1 ∧ cP.endTime ≤ Tstar + 1 / ((k : ℝ) + 1) ∧
      (sSeq k).traj cN.lastRobot cN.endTime = -1 ∧ cN.endTime ≤ Tstar + 1 / ((k : ℝ) + 1) ∧
      Function.Injective cP.rob ∧ Function.Injective cN.rob := by
    intro k
    obtain ⟨cP, cN, h1, h2, h3, h4, h5, h6, _⟩ := lemma_b_helper_of_schedule (hsSeq k)
    exact ⟨cP, cN, h1, h2, h3, h4, h5, h6⟩
  choose cP cN hcP_pos hcP_le hcN_pos hcN_le hinjP hinjN using hchains
  have hlenP : ∀ k, (cP k).len < n := fun k ↦ by
    have h := Fintype.card_le_of_injective (cP k).rob (hinjP k)
    simp only [Fintype.card_fin] at h; omega
  have hlenN : ∀ k, (cN k).len < n := fun k ↦ by
    have h := Fintype.card_le_of_injective (cN k).rob (hinjN k)
    simp only [Fintype.card_fin] at h; omega
  -- Discrete combinatorial configuration: chain lengths and robot-index sequences (padded by `0`).
  let i0 : Fin n := ⟨0, hn⟩
  let cfg : ℕ → (Fin n × (Fin n → Fin n)) × (Fin n × (Fin n → Fin n)) := fun k ↦
    ((⟨(cP k).len, hlenP k⟩, fun idx ↦
        if h : idx.val ≤ (cP k).len then (cP k).rob ⟨idx.val, by omega⟩ else i0),
     (⟨(cN k).len, hlenN k⟩, fun idx ↦
        if h : idx.val ≤ (cN k).len then (cN k).rob ⟨idx.val, by omega⟩ else i0))
  obtain ⟨c₀, hinf⟩ := Finite.exists_infinite_fiber cfg
  have hinf_set : Set.Infinite {k : ℕ | cfg k = c₀} := Set.infinite_coe_iff.mp hinf
  let φ : ℕ → ℕ := Nat.nth (fun k ↦ cfg k = c₀)
  have hφ_mem : ∀ m : ℕ, cfg (φ m) = c₀ := fun m ↦ Nat.nth_mem_of_infinite hinf_set m
  have hφ_mono : StrictMono φ := Nat.nth_strictMono hinf_set
  have hφ_ge : ∀ m : ℕ, m ≤ φ m := hφ_mono.id_le
  -- Constant lengths and robot maps along `φ`.
  set LP : ℕ := c₀.1.1.val
  set LN : ℕ := c₀.2.1.val
  have hLP_lt : LP < n := c₀.1.1.isLt
  have hLN_lt : LN < n := c₀.2.1.isLt
  have hlenP_eq : ∀ m, (cP (φ m)).len = LP := fun m ↦ by
    have h := congrArg (fun x ↦ x.1.1.val) (hφ_mem m); exact h
  have hlenN_eq : ∀ m, (cN (φ m)).len = LN := fun m ↦ by
    have h := congrArg (fun x ↦ x.2.1.val) (hφ_mem m); exact h
  let robP : Fin (LP + 1) → Fin n := fun idx ↦ c₀.1.2 ⟨idx.val, by omega⟩
  let robN : Fin (LN + 1) → Fin n := fun idx ↦ c₀.2.2 ⟨idx.val, by omega⟩
  have hrobP_eq : ∀ m (idx : Fin (LP + 1)),
      (cP (φ m)).rob ⟨idx.val, by rw [hlenP_eq m]; exact idx.isLt⟩ = robP idx := fun m idx ↦ by
    have h := congrFun (congrArg (fun x ↦ x.1.2) (hφ_mem m)) ⟨idx.val, by omega⟩
    have hle : idx.val ≤ (cP (φ m)).len := by rw [hlenP_eq m]; omega
    simpa [cfg, hle, robP] using h
  have hrobN_eq : ∀ m (idx : Fin (LN + 1)),
      (cN (φ m)).rob ⟨idx.val, by rw [hlenN_eq m]; exact idx.isLt⟩ = robN idx := fun m idx ↦ by
    have h := congrFun (congrArg (fun x ↦ x.2.2) (hφ_mem m)) ⟨idx.val, by omega⟩
    have hle : idx.val ≤ (cN (φ m)).len := by rw [hlenN_eq m]; omega
    simpa [cfg, hle, robN] using h
  -- Pack all 8 time/position coordinates for each `idx : Fin n` at step `φ m`.
  let vec : ℕ → (Fin 8 × Fin n) → ℝ := fun m p ↦
    match p.1.val with
    | 0 => if h : p.2.val ≤ LP then
        (cP (φ m)).tStart ⟨p.2.val, by rw [hlenP_eq m]; omega⟩ else 0
    | 1 => if h : p.2.val ≤ LP then
        (cP (φ m)).tEnd ⟨p.2.val, by rw [hlenP_eq m]; omega⟩ else 0
    | 2 => if h : p.2.val ≤ LP then
        (sSeq (φ m)).traj (robP ⟨p.2.val, by omega⟩)
          ((cP (φ m)).tStart ⟨p.2.val, by rw [hlenP_eq m]; omega⟩) else 0
    | 3 => if h : p.2.val ≤ LP then
        (sSeq (φ m)).traj (robP ⟨p.2.val, by omega⟩)
          ((cP (φ m)).tEnd ⟨p.2.val, by rw [hlenP_eq m]; omega⟩) else 0
    | 4 => if h : p.2.val ≤ LN then
        (cN (φ m)).tStart ⟨p.2.val, by rw [hlenN_eq m]; omega⟩ else 0
    | 5 => if h : p.2.val ≤ LN then
        (cN (φ m)).tEnd ⟨p.2.val, by rw [hlenN_eq m]; omega⟩ else 0
    | 6 => if h : p.2.val ≤ LN then
        (sSeq (φ m)).traj (robN ⟨p.2.val, by omega⟩)
          ((cN (φ m)).tStart ⟨p.2.val, by rw [hlenN_eq m]; omega⟩) else 0
    | _ => if h : p.2.val ≤ LN then
        (sSeq (φ m)).traj (robN ⟨p.2.val, by omega⟩)
          ((cN (φ m)).tEnd ⟨p.2.val, by rw [hlenN_eq m]; omega⟩) else 0
  -- Uniform compact box `[-B, B]` for all coordinates of `vec m`.
  set B : ℝ := 1 + Vmax * (Tstar + 1) + (Tstar + 1)
  have hB_nn : 0 ≤ B := by positivity
  have hinv_le1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k ↦ by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have htraj_bd : ∀ (k : ℕ) (u : Fin n) (t : ℝ), 0 ≤ t → t ≤ Tstar + 1 →
      |(sSeq k).traj u t| ≤ B := fun k u t ht0 ht1 ↦ by
    have h1 := (sSeq k).abs_sub_init_le u ht0
    have hpos_bd : |(r u).pos| ≤ 1 := abs_le.mpr (onSymmInterval_iff.mp hi u)
    have hv_le : (r u).speed ≤ Vmax := le_maxSpeed r hn u
    have htri : |(sSeq k).traj u t| ≤ |(sSeq k).traj u t - (r u).pos| + |(r u).pos| := by
      simpa using abs_add_le ((sSeq k).traj u t - (r u).pos) (r u).pos
    have hmul : (r u).speed * t ≤ Vmax * (Tstar + 1) :=
      mul_le_mul hv_le ht1 ht0 hVmax_pos.le
    linarith [hTstar_nn]
  have hvec_mem : ∀ m : ℕ, vec m ∈ Set.pi Set.univ (fun _ : Fin 8 × Fin n ↦ Set.Icc (-B) B) := by
    intro m ⟨a, idx⟩ _
    have h1 := hinv_le1 (φ m)
    have hP_le1 : (cP (φ m)).endTime ≤ Tstar + 1 := le_trans (hcP_le (φ m)) (by linarith)
    have hN_le1 : (cN (φ m)).endTime ≤ Tstar + 1 := le_trans (hcN_le (φ m)) (by linarith)
    have htime_in : ∀ t : ℝ, 0 ≤ t → t ≤ Tstar + 1 → t ∈ Set.Icc (-B) B := fun t h0 h2 ↦
      ⟨by linarith, by linarith [mul_nonneg hVmax_pos.le (show 0 ≤ Tstar + 1 by linarith)]⟩
    fin_cases a
    · simp only [vec]; split_ifs with hle
      · exact htime_in _ ((cP (φ m)).tStart_nonneg _)
          (le_trans (le_trans ((cP (φ m)).leg_le _) ((cP (φ m)).tEnd_mono (Fin.le_last _))) hP_le1)
      · exact ⟨by linarith, hB_nn⟩
    · simp only [vec]; split_ifs with hle
      · exact htime_in _ ((cP (φ m)).tEnd_nonneg _)
          (le_trans ((cP (φ m)).tEnd_mono (Fin.le_last _)) hP_le1)
      · exact ⟨by linarith, hB_nn⟩
    · simp only [vec]; split_ifs with hle
      · exact abs_le.mp (htraj_bd _ _ _ ((cP (φ m)).tStart_nonneg _)
          (le_trans (le_trans ((cP (φ m)).leg_le _) ((cP (φ m)).tEnd_mono (Fin.le_last _))) hP_le1))
      · exact ⟨by linarith, hB_nn⟩
    · simp only [vec]; split_ifs with hle
      · exact abs_le.mp (htraj_bd _ _ _ ((cP (φ m)).tEnd_nonneg _)
          (le_trans ((cP (φ m)).tEnd_mono (Fin.le_last _)) hP_le1))
      · exact ⟨by linarith, hB_nn⟩
    · simp only [vec]; split_ifs with hle
      · exact htime_in _ ((cN (φ m)).tStart_nonneg _)
          (le_trans (le_trans ((cN (φ m)).leg_le _) ((cN (φ m)).tEnd_mono (Fin.le_last _))) hN_le1)
      · exact ⟨by linarith, hB_nn⟩
    · simp only [vec]; split_ifs with hle
      · exact htime_in _ ((cN (φ m)).tEnd_nonneg _)
          (le_trans ((cN (φ m)).tEnd_mono (Fin.le_last _)) hN_le1)
      · exact ⟨by linarith, hB_nn⟩
    · simp only [vec]; split_ifs with hle
      · exact abs_le.mp (htraj_bd _ _ _ ((cN (φ m)).tStart_nonneg _)
          (le_trans (le_trans ((cN (φ m)).leg_le _) ((cN (φ m)).tEnd_mono (Fin.le_last _))) hN_le1))
      · exact ⟨by linarith, hB_nn⟩
    · simp only [vec]; split_ifs with hle
      · exact abs_le.mp (htraj_bd _ _ _ ((cN (φ m)).tEnd_nonneg _)
          (le_trans ((cN (φ m)).tEnd_mono (Fin.le_last _)) hN_le1))
      · exact ⟨by linarith, hB_nn⟩
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin 8 × Fin n ↦ Set.Icc (-B) B)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨vstar, _, ψ, hψ_mono, hv_tend⟩ := hcomp.tendsto_subseq hvec_mem
  have hcoord : ∀ a : Fin 8, ∀ idx : Fin n,
      Tendsto (fun m ↦ vec (ψ m) (a, idx)) atTop (𝓝 (vstar (a, idx))) := fun a idx ↦
    (tendsto_pi_nhds.mp hv_tend) (a, idx)
  -- `Tstar + 1 / (φ (ψ m) + 1) → Tstar`.
  have hT_tend : Tendsto (fun m ↦ Tstar + 1 / ((φ (ψ m) : ℝ) + 1)) atTop (𝓝 Tstar) := by
    have hsub_ge : ∀ m : ℕ, m ≤ φ (ψ m) := fun m ↦ le_trans (hψ_mono.id_le m) (hφ_ge (ψ m))
    have hnat_inv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨Nat.ceil (1 / ε), fun m hm ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      have hm1 : 1 / ε < (m : ℝ) + 1 := by
        have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (1 / ε) : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      rw [div_lt_iff₀ (by positivity)]
      have h3 := (div_lt_iff₀ hε).mp hm1
      linarith
    have hinv0 : Tendsto (fun m : ℕ ↦ 1 / ((φ (ψ m) : ℝ) + 1)) atTop (𝓝 0) := by
      refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_) hnat_inv
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (hsub_ge m) 1)
    simpa using tendsto_const_nhds.add hinv0
  -- Convenience shorthands for limit times/positions.
  let tPS : Fin (LP + 1) → ℝ := fun i ↦ vstar (0, ⟨i.val, by omega⟩)
  let tPE : Fin (LP + 1) → ℝ := fun i ↦ vstar (1, ⟨i.val, by omega⟩)
  let xPS : Fin (LP + 1) → ℝ := fun i ↦ vstar (2, ⟨i.val, by omega⟩)
  let xPE : Fin (LP + 1) → ℝ := fun i ↦ vstar (3, ⟨i.val, by omega⟩)
  let tNS : Fin (LN + 1) → ℝ := fun j ↦ vstar (4, ⟨j.val, by omega⟩)
  let tNE : Fin (LN + 1) → ℝ := fun j ↦ vstar (5, ⟨j.val, by omega⟩)
  let xNS : Fin (LN + 1) → ℝ := fun j ↦ vstar (6, ⟨j.val, by omega⟩)
  let xNE : Fin (LN + 1) → ℝ := fun j ↦ vstar (7, ⟨j.val, by omega⟩)
  -- Helper lemmas for coordinatewise convergence of `tPS, tPE, xPS, xPE, tNS, tNE, xNS, xNE`.
  have htPS_t : ∀ i : Fin (LP + 1),
      Tendsto (fun m ↦ (cP (φ (ψ m))).tStart ⟨i.val, by rw [hlenP_eq]; exact i.isLt⟩)
        atTop (𝓝 (tPS i)) := fun i ↦ by
    have h := hcoord 0 ⟨i.val, by omega⟩
    have hle : i.val ≤ LP := by omega
    simpa [vec, hle, tPS] using h
  have htPE_t : ∀ i : Fin (LP + 1),
      Tendsto (fun m ↦ (cP (φ (ψ m))).tEnd ⟨i.val, by rw [hlenP_eq]; exact i.isLt⟩)
        atTop (𝓝 (tPE i)) := fun i ↦ by
    have h := hcoord 1 ⟨i.val, by omega⟩
    have hle : i.val ≤ LP := by omega
    simpa [vec, hle, tPE] using h
  have hxPS_t : ∀ i : Fin (LP + 1),
      Tendsto (fun m ↦ (sSeq (φ (ψ m))).traj (robP i)
        ((cP (φ (ψ m))).tStart ⟨i.val, by rw [hlenP_eq]; exact i.isLt⟩))
        atTop (𝓝 (xPS i)) := fun i ↦ by
    have h := hcoord 2 ⟨i.val, by omega⟩
    have hle : i.val ≤ LP := by omega
    simpa [vec, hle, xPS] using h
  have hxPE_t : ∀ i : Fin (LP + 1),
      Tendsto (fun m ↦ (sSeq (φ (ψ m))).traj (robP i)
        ((cP (φ (ψ m))).tEnd ⟨i.val, by rw [hlenP_eq]; exact i.isLt⟩))
        atTop (𝓝 (xPE i)) := fun i ↦ by
    have h := hcoord 3 ⟨i.val, by omega⟩
    have hle : i.val ≤ LP := by omega
    simpa [vec, hle, xPE] using h
  have htNS_t : ∀ j : Fin (LN + 1),
      Tendsto (fun m ↦ (cN (φ (ψ m))).tStart ⟨j.val, by rw [hlenN_eq]; exact j.isLt⟩)
        atTop (𝓝 (tNS j)) := fun j ↦ by
    have h := hcoord 4 ⟨j.val, by omega⟩
    have hle : j.val ≤ LN := by omega
    simpa [vec, hle, tNS] using h
  have htNE_t : ∀ j : Fin (LN + 1),
      Tendsto (fun m ↦ (cN (φ (ψ m))).tEnd ⟨j.val, by rw [hlenN_eq]; exact j.isLt⟩)
        atTop (𝓝 (tNE j)) := fun j ↦ by
    have h := hcoord 5 ⟨j.val, by omega⟩
    have hle : j.val ≤ LN := by omega
    simpa [vec, hle, tNE] using h
  have hxNS_t : ∀ j : Fin (LN + 1),
      Tendsto (fun m ↦ (sSeq (φ (ψ m))).traj (robN j)
        ((cN (φ (ψ m))).tStart ⟨j.val, by rw [hlenN_eq]; exact j.isLt⟩))
        atTop (𝓝 (xNS j)) := fun j ↦ by
    have h := hcoord 6 ⟨j.val, by omega⟩
    have hle : j.val ≤ LN := by omega
    simpa [vec, hle, xNS] using h
  have hxNE_t : ∀ j : Fin (LN + 1),
      Tendsto (fun m ↦ (sSeq (φ (ψ m))).traj (robN j)
        ((cN (φ (ψ m))).tEnd ⟨j.val, by rw [hlenN_eq]; exact j.isLt⟩))
        atTop (𝓝 (xNE j)) := fun j ↦ by
    have h := hcoord 7 ⟨j.val, by omega⟩
    have hle : j.val ≤ LN := by omega
    simpa [vec, hle, xNE] using h
  -- Limit properties of the two chains.
  have htPS0_nn : 0 ≤ tPS 0 :=
    ge_of_tendsto (htPS_t 0) (Eventually.of_forall fun m ↦ (cP (φ (ψ m))).tStart_nonneg _)
  have htNS0_nn : 0 ≤ tNS 0 :=
    ge_of_tendsto (htNS_t 0) (Eventually.of_forall fun m ↦ (cN (φ (ψ m))).tStart_nonneg _)
  have hlegP_le : ∀ i : Fin (LP + 1), tPS i ≤ tPE i := fun i ↦
    le_of_tendsto_of_tendsto (htPS_t i) (htPE_t i)
      (Eventually.of_forall fun m ↦ (cP (φ (ψ m))).leg_le _)
  have hlegN_le : ∀ j : Fin (LN + 1), tNS j ≤ tNE j := fun j ↦
    le_of_tendsto_of_tendsto (htNS_t j) (htNE_t j)
      (Eventually.of_forall fun m ↦ (cN (φ (ψ m))).leg_le _)
  have htP_end : tPE (Fin.last LP) ≤ Tstar :=
    le_of_tendsto_of_tendsto (htPE_t (Fin.last LP)) hT_tend (Eventually.of_forall fun m ↦ by
      have h := hcP_le (φ (ψ m))
      have heq : (⟨(Fin.last LP).val, by rw [hlenP_eq (ψ m)]; exact (Fin.last LP).isLt⟩ :
          Fin ((cP (φ (ψ m))).len + 1)) = Fin.last (cP (φ (ψ m))).len :=
        Fin.ext (by simp [Fin.last, hlenP_eq])
      dsimp only; rw [heq]; exact h)
  have htN_end : tNE (Fin.last LN) ≤ Tstar :=
    le_of_tendsto_of_tendsto (htNE_t (Fin.last LN)) hT_tend (Eventually.of_forall fun m ↦ by
      have h := hcN_le (φ (ψ m))
      have heq : (⟨(Fin.last LN).val, by rw [hlenN_eq (ψ m)]; exact (Fin.last LN).isLt⟩ :
          Fin ((cN (φ (ψ m))).len + 1)) = Fin.last (cN (φ (ψ m))).len :=
        Fin.ext (by simp [Fin.last, hlenN_eq])
      dsimp only; rw [heq]; exact h)
  have hxPS0 : xPS 0 = 0 := by
    apply tendsto_nhds_unique (hxPS_t 0)
    have hconst : (fun m ↦ (sSeq (φ (ψ m))).traj (robP 0)
        ((cP (φ (ψ m))).tStart ⟨(0 : Fin (LP + 1)).val, by rw [hlenP_eq]; exact (0 : Fin (LP +
          1)).isLt⟩)) =
        fun _ ↦ (0 : ℝ) := by
      ext m; rw [← hrobP_eq (ψ m) 0]; exact (cP (φ (ψ m))).start_at_zero
    rw [hconst]; exact tendsto_const_nhds
  have hxNS0 : xNS 0 = 0 := by
    apply tendsto_nhds_unique (hxNS_t 0)
    have hconst : (fun m ↦ (sSeq (φ (ψ m))).traj (robN 0)
        ((cN (φ (ψ m))).tStart ⟨(0 : Fin (LN + 1)).val, by rw [hlenN_eq]; exact (0 : Fin (LN +
          1)).isLt⟩)) =
        fun _ ↦ (0 : ℝ) := by
      ext m; rw [← hrobN_eq (ψ m) 0]
      have h0 := (cN (φ (ψ m))).start_at_zero
      simp only [Schedule.reflect_traj, neg_eq_zero] at h0; exact h0
    rw [hconst]; exact tendsto_const_nhds
  have hxPE_last : xPE (Fin.last LP) = 1 := by
    apply tendsto_nhds_unique (hxPE_t (Fin.last LP))
    have hconst : (fun m ↦ (sSeq (φ (ψ m))).traj (robP (Fin.last LP))
        ((cP (φ (ψ m))).tEnd ⟨(Fin.last LP).val, by rw [hlenP_eq]; exact (Fin.last LP).isLt⟩)) =
        fun _ ↦ (1 : ℝ) := by
      ext m; rw [← hrobP_eq (ψ m) (Fin.last LP)]
      have heq : (⟨(Fin.last LP).val, by rw [hlenP_eq (ψ m)]; exact (Fin.last LP).isLt⟩ :
          Fin ((cP (φ (ψ m))).len + 1)) = Fin.last (cP (φ (ψ m))).len :=
        Fin.ext (by simp [Fin.last, hlenP_eq])
      rw [heq]; exact hcP_pos (φ (ψ m))
    rw [hconst]; exact tendsto_const_nhds
  have hxNE_last : xNE (Fin.last LN) = -1 := by
    apply tendsto_nhds_unique (hxNE_t (Fin.last LN))
    have hconst : (fun m ↦ (sSeq (φ (ψ m))).traj (robN (Fin.last LN))
        ((cN (φ (ψ m))).tEnd ⟨(Fin.last LN).val, by rw [hlenN_eq]; exact (Fin.last LN).isLt⟩)) =
        fun _ ↦ (-1 : ℝ) := by
      ext m; rw [← hrobN_eq (ψ m) (Fin.last LN)]
      have heq : (⟨(Fin.last LN).val, by rw [hlenN_eq (ψ m)]; exact (Fin.last LN).isLt⟩ :
          Fin ((cN (φ (ψ m))).len + 1)) = Fin.last (cN (φ (ψ m))).len :=
        Fin.ext (by simp [Fin.last, hlenN_eq])
      rw [heq]; exact hcN_pos (φ (ψ m))
    rw [hconst]; exact tendsto_const_nhds
  have hlinkP_t : ∀ i : Fin LP, tPE i.castSucc = tPS i.succ := fun i ↦ by
    apply tendsto_nhds_unique (htPE_t i.castSucc)
    convert htPS_t i.succ using 1; ext m
    exact (cP (φ (ψ m))).time_link ⟨i.val, by rw [hlenP_eq]; exact i.isLt⟩
  have hlinkP_x : ∀ i : Fin LP, xPE i.castSucc = xPS i.succ := fun i ↦ by
    apply tendsto_nhds_unique (hxPE_t i.castSucc)
    convert hxPS_t i.succ using 1; ext m
    rw [← hrobP_eq (ψ m) i.castSucc, ← hrobP_eq (ψ m) i.succ]
    exact (cP (φ (ψ m))).pos_link ⟨i.val, by rw [hlenP_eq]; exact i.isLt⟩
  have hlinkN_t : ∀ j : Fin LN, tNE j.castSucc = tNS j.succ := fun j ↦ by
    apply tendsto_nhds_unique (htNE_t j.castSucc)
    convert htNS_t j.succ using 1; ext m
    exact (cN (φ (ψ m))).time_link ⟨j.val, by rw [hlenN_eq]; exact j.isLt⟩
  have hlinkN_x : ∀ j : Fin LN, xNE j.castSucc = xNS j.succ := fun j ↦ by
    apply tendsto_nhds_unique (hxNE_t j.castSucc)
    convert hxNS_t j.succ using 1; ext m
    rw [← hrobN_eq (ψ m) j.castSucc, ← hrobN_eq (ψ m) j.succ]
    have h := (cN (φ (ψ m))).pos_link ⟨j.val, by rw [hlenN_eq]; exact j.isLt⟩
    simp only [Schedule.reflect_traj, neg_inj] at h; exact h
  -- For every robot `u`, pick its unique appearance (if any) in `robP` and in `robN`, and build
  -- its 5-point McShane Lipschitz trajectory.
  have hrobP_inj : Function.Injective robP := fun i₁ i₂ hEq ↦ by
    have hEq' : (cP (φ 0)).rob ⟨i₁.val, by rw [hlenP_eq 0]; exact i₁.isLt⟩ =
        (cP (φ 0)).rob ⟨i₂.val, by rw [hlenP_eq 0]; exact i₂.isLt⟩ := by
      rw [hrobP_eq 0 i₁, hrobP_eq 0 i₂]; exact hEq
    exact Fin.ext (by simpa using congrArg Fin.val (hinjP (φ 0) hEq'))
  have hrobN_inj : Function.Injective robN := fun j₁ j₂ hEq ↦ by
    have hEq' : (cN (φ 0)).rob ⟨j₁.val, by rw [hlenN_eq 0]; exact j₁.isLt⟩ =
        (cN (φ 0)).rob ⟨j₂.val, by rw [hlenN_eq 0]; exact j₂.isLt⟩ := by
      rw [hrobN_eq 0 j₁, hrobN_eq 0 j₂]; exact hEq
    exact Fin.ext (by simpa using congrArg Fin.val (hinjN (φ 0) hEq'))
  let pIdx (u : Fin n) : Option (Fin (LP + 1)) :=
    (List.finRange (LP + 1)).find? (fun i ↦ decide (robP i = u))
  let nIdx (u : Fin n) : Option (Fin (LN + 1)) :=
    (List.finRange (LN + 1)).find? (fun j ↦ decide (robN j = u))
  have hpIdx_eq : ∀ i : Fin (LP + 1), pIdx (robP i) = some i := fun i ↦ by
    cases h : pIdx (robP i) with
    | none =>
      have hf := List.find?_eq_none.mp h i (List.mem_finRange i)
      simp at hf
    | some i' =>
      have hrob : robP i' = robP i :=
        of_decide_eq_true (List.find?_some (p := fun k : Fin (LP + 1) ↦ decide (robP k = robP i)) h)
      rw [hrobP_inj hrob]
  have hnIdx_eq : ∀ j : Fin (LN + 1), nIdx (robN j) = some j := fun j ↦ by
    cases h : nIdx (robN j) with
    | none =>
      have hf := List.find?_eq_none.mp h j (List.mem_finRange j)
      simp at hf
    | some j' =>
      have hrob : robN j' = robN j :=
        of_decide_eq_true (List.find?_some (p := fun k : Fin (LN + 1) ↦ decide (robN k = robN j)) h)
      rw [hrobN_inj hrob]
  let ts (u : Fin n) : Fin 5 → ℝ := fun a ↦
    match a.val with
    | 0 => 0
    | 1 => match pIdx u with | some i => tPS i | none => 0
    | 2 => match pIdx u with | some i => tPE i | none => 0
    | 3 => match nIdx u with | some j => tNS j | none => 0
    | _ => match nIdx u with | some j => tNE j | none => 0
  let ys (u : Fin n) : Fin 5 → ℝ := fun a ↦
    match a.val with
    | 0 => (r u).pos
    | 1 => match pIdx u with | some i => xPS i | none => (r u).pos
    | 2 => match pIdx u with | some i => xPE i | none => (r u).pos
    | 3 => match nIdx u with | some j => xNS j | none => (r u).pos
    | _ => match nIdx u with | some j => xNE j | none => (r u).pos
  -- Each `(ts u a, ys u a)` is the limit of `(tSeq m, (sSeq (φ (ψ m))).traj u (tSeq m))`.
  have hpoint_lim : ∀ (u : Fin n) (a : Fin 5),
      ∃ tSeq : ℕ → ℝ,
        Tendsto tSeq atTop (𝓝 (ts u a)) ∧
        Tendsto (fun m ↦ (sSeq (φ (ψ m))).traj u (tSeq m)) atTop (𝓝 (ys u a)) := by
    intro u a
    fin_cases a
    · exact ⟨fun _ ↦ 0, tendsto_const_nhds, by
        simp [ys, (sSeq _).init u]⟩
    · cases hp : pIdx u with
      | none =>
        exact ⟨fun _ ↦ 0, by simp [ts, hp], by
          simp [ys, hp, (sSeq _).init u]⟩
      | some i =>
        have hru : robP i = u :=
          of_decide_eq_true (List.find?_some (p := fun k : Fin (LP + 1) ↦ decide (robP k = u)) hp)
        refine ⟨fun m ↦ (cP (φ (ψ m))).tStart ⟨i.val, by rw [hlenP_eq]; exact i.isLt⟩,
          by simpa [ts, hp] using htPS_t i, ?_⟩
        simpa [ys, hp, hru] using hxPS_t i
    · cases hp : pIdx u with
      | none =>
        exact ⟨fun _ ↦ 0, by simp [ts, hp], by
          simp [ys, hp, (sSeq _).init u]⟩
      | some i =>
        have hru : robP i = u :=
          of_decide_eq_true (List.find?_some (p := fun k : Fin (LP + 1) ↦ decide (robP k = u)) hp)
        refine ⟨fun m ↦ (cP (φ (ψ m))).tEnd ⟨i.val, by rw [hlenP_eq]; exact i.isLt⟩,
          by simpa [ts, hp] using htPE_t i, ?_⟩
        simpa [ys, hp, hru] using hxPE_t i
    · cases hn' : nIdx u with
      | none =>
        exact ⟨fun _ ↦ 0, by simp [ts, hn'], by
          simp [ys, hn', (sSeq _).init u]⟩
      | some j =>
        have hru : robN j = u :=
          of_decide_eq_true (List.find?_some (p := fun k : Fin (LN + 1) ↦ decide (robN k = u)) hn')
        refine ⟨fun m ↦ (cN (φ (ψ m))).tStart ⟨j.val, by rw [hlenN_eq]; exact j.isLt⟩,
          by simpa [ts, hn'] using htNS_t j, ?_⟩
        simpa [ys, hn', hru] using hxNS_t j
    · cases hn' : nIdx u with
      | none =>
        exact ⟨fun _ ↦ 0, by simp [ts, hn'], by
          simp [ys, hn', (sSeq _).init u]⟩
      | some j =>
        have hru : robN j = u :=
          of_decide_eq_true (List.find?_some (p := fun k : Fin (LN + 1) ↦ decide (robN k = u)) hn')
        refine ⟨fun m ↦ (cN (φ (ψ m))).tEnd ⟨j.val, by rw [hlenN_eq]; exact j.isLt⟩,
          by simpa [ts, hn'] using htNE_t j, ?_⟩
        simpa [ys, hn', hru] using hxNE_t j
  have hcompat : ∀ (u : Fin n) (a b : Fin 5),
      |ys u a - ys u b| ≤ (r u).speed * |ts u a - ts u b| := fun u a b ↦ by
    obtain ⟨tA, htA, hyA⟩ := hpoint_lim u a
    obtain ⟨tB, htB, hyB⟩ := hpoint_lim u b
    have hL : Tendsto (fun m ↦ |(sSeq (φ (ψ m))).traj u (tA m) - (sSeq (φ (ψ m))).traj u (tB m)|)
        atTop (𝓝 |ys u a - ys u b|) := (hyA.sub hyB).abs
    have hR : Tendsto (fun m ↦ (r u).speed * |tA m - tB m|)
        atTop (𝓝 ((r u).speed * |ts u a - ts u b|)) :=
      tendsto_const_nhds.mul (htA.sub htB).abs
    exact le_of_tendsto_of_tendsto hL hR
      (Eventually.of_forall fun m ↦ (sSeq (φ (ψ m))).abs_sub_le u (tA m) (tB m))
  -- Build the optimal schedule `s*` via McShane extension for every robot `u`.
  let sStar : Schedule r := {
    traj := fun u t ↦ mcShaneTraj (by norm_num : 0 < 5) (r u).speed (ts u) (ys u) t
    init := fun u ↦ by
      have h := mcShaneTraj_eval (by norm_num : 0 < 5) (ts u) (ys u) (hcompat u) 0
      simpa [ts, ys] using h
    speed_bound := fun u ↦ mcShaneTraj_lip (by norm_num : 0 < 5) (r u).speed_pos (ts u) (ys u) }
  have hsP_s : ∀ i : Fin (LP + 1), sStar.traj (robP i) (tPS i) = xPS i := fun i ↦ by
    have h := mcShaneTraj_eval (by norm_num : 0 < 5) (ts (robP i)) (ys (robP i))
      (hcompat (robP i)) 1
    simpa [sStar, ts, ys, hpIdx_eq i] using h
  have hsP_e : ∀ i : Fin (LP + 1), sStar.traj (robP i) (tPE i) = xPE i := fun i ↦ by
    have h := mcShaneTraj_eval (by norm_num : 0 < 5) (ts (robP i)) (ys (robP i))
      (hcompat (robP i)) 2
    simpa [sStar, ts, ys, hpIdx_eq i] using h
  have hsN_s : ∀ j : Fin (LN + 1), sStar.traj (robN j) (tNS j) = xNS j := fun j ↦ by
    have h := mcShaneTraj_eval (by norm_num : 0 < 5) (ts (robN j)) (ys (robN j))
      (hcompat (robN j)) 3
    simpa [sStar, ts, ys, hnIdx_eq j] using h
  have hsN_e : ∀ j : Fin (LN + 1), sStar.traj (robN j) (tNE j) = xNE j := fun j ↦ by
    have h := mcShaneTraj_eval (by norm_num : 0 < 5) (ts (robN j)) (ys (robN j))
      (hcompat (robN j)) 4
    simpa [sStar, ts, ys, hnIdx_eq j] using h
  -- Inductively prove `HasMessage sStar (robP i) (tPE i)` and `HasMessage sStar (robN j) (tNE j)`.
  have hmsgP : ∀ (k : ℕ) (hk : k ≤ LP),
      HasMessage sStar (robP ⟨k, by omega⟩) (tPE ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      change HasMessage sStar (robP 0) (tPE 0)
      exact .wait _ (hlegP_le 0) (.source _ _ htPS0_nn (by rw [hsP_s 0, hxPS0]))
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      let i0' : Fin LP := ⟨k, by omega⟩
      have hmeet : sStar.traj (robP i0'.castSucc) (tPE i0'.castSucc) =
          sStar.traj (robP i0'.succ) (tPE i0'.castSucc) := by
        rw [hsP_e i0'.castSucc, hlinkP_t i0', hsP_s i0'.succ, hlinkP_x i0']
      have hrel : HasMessage sStar (robP i0'.succ) (tPS i0'.succ) := by
        rw [← hlinkP_t i0']; exact .relay hprev hmeet
      exact .wait _ (hlegP_le i0'.succ) hrel
  have hmsgN : ∀ (k : ℕ) (hk : k ≤ LN),
      HasMessage sStar (robN ⟨k, by omega⟩) (tNE ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      change HasMessage sStar (robN 0) (tNE 0)
      exact .wait _ (hlegN_le 0) (.source _ _ htNS0_nn (by rw [hsN_s 0, hxNS0]))
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      let j0' : Fin LN := ⟨k, by omega⟩
      have hmeet : sStar.traj (robN j0'.castSucc) (tNE j0'.castSucc) =
          sStar.traj (robN j0'.succ) (tNE j0'.castSucc) := by
        rw [hsN_e j0'.castSucc, hlinkN_t j0', hsN_s j0'.succ, hlinkN_x j0']
      have hrel : HasMessage sStar (robN j0'.succ) (tNS j0'.succ) := by
        rw [← hlinkN_t j0']; exact .relay hprev hmeet
      exact .wait _ (hlegN_le j0'.succ) hrel
  refine ⟨sStar, solvesBroadcast_iff.mpr ⟨hTstar_nn,
    ⟨tPE (Fin.last LP), htP_end, delivered_iff.mpr ⟨robP (Fin.last LP),
      hmsgP LP le_rfl, by rw [hsP_e (Fin.last LP), hxPE_last]⟩⟩,
    ⟨tNE (Fin.last LN), htN_end, delivered_iff.mpr ⟨robN (Fin.last LN),
      hmsgN LN le_rfl, by rw [hsN_e (Fin.last LN), hxNE_last]⟩⟩⟩⟩

/-- **Lemma 4.1 (`lemma:b_helper`, `main.tex:704`)**: Every nonempty Broadcast instance on `[-1, 1]`
admits an optimal schedule achieving `optBroadcast r` with injective minimal delivery chains `cPos`
(to `+1`) and `cNeg` (to `-1`) sharing at most one robot. -/
theorem lemma_b_helper {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (hi : OnSymmInterval r) :
    ∃ (s : Schedule r) (cPos : RelayChain s) (cNeg : RelayChain s.reflect),
      SolvesBroadcast s (optBroadcast r) ∧
      s.traj cPos.lastRobot cPos.endTime = 1 ∧ cPos.endTime ≤ optBroadcast r ∧
      s.traj cNeg.lastRobot cNeg.endTime = -1 ∧ cNeg.endTime ≤ optBroadcast r ∧
      Function.Injective cPos.rob ∧ Function.Injective cNeg.rob ∧
      Set.Subsingleton {u : Fin n | (∃ k, cPos.rob k = u) ∧ (∃ j, cNeg.rob j = u)} := by
  obtain ⟨s, hs⟩ := exists_optBroadcast_schedule hn hi
  obtain ⟨cPos, cNeg, h1, h2, h3, h4, h5, h6, _, _, _, _, hsub⟩ :=
    lemma_b_helper_of_schedule hs
  exact ⟨s, cPos, cNeg, hs, h1, h2, h3, h4, h5, h6, hsub⟩

/-! ### Part 2: Bisection FPTAS and Additive Scheme (`thm:br_offline`, `main.tex:1072`) -/

/-- Exact binary search over `[lo, hi]` performing `k` bisection steps via `canBroadcastAlg`,
charging exact ticks in `TimeM ℕ`. -/
noncomputable def brBisectM {n : ℕ} (r : Fin n → Robot) : ℕ → ℝ → ℝ → TimeM ℕ ℝ
  | 0, _, hi => pure hi
  | k + 1, lo, hi =>
      let mid := (lo + hi) / 2
      canBroadcastAlg r mid >>= fun ok ↦
      if ok then brBisectM r k lo mid else brBisectM r k mid hi

/-- Runtime bound for `k` bisection steps of `brBisectM`: at most `50 * (n + 1)^2 * k` ticks. -/
theorem brBisectM_time {n : ℕ} (r : Fin n → Robot) (k : ℕ) (lo hi : ℝ) :
    (brBisectM r k lo hi).time ≤ k * (50 * (n + 1) * (n + 1)) := by
  induction k generalizing lo hi with
  | zero => simp [brBisectM]
  | succ k ih =>
    simp only [brBisectM, TimeM.time_bind]
    have h1 := canBroadcastAlg_time r ((lo + hi) / 2)
    by_cases hok : (canBroadcastAlg r ((lo + hi) / 2)).ret = true
    · simp only [hok, ↓reduceIte]
      have h2 := ih lo ((lo + hi) / 2)
      nlinarith
    · simp only [hok, Bool.false_eq_true, ↓reduceIte]
      have h2 := ih ((lo + hi) / 2) hi
      nlinarith

/-- Correctness invariant for `brBisectM`: preserves `lo ≤ optBroadcast r ≤ hi` with feasibility
at `hi`, halving `hi - lo` on every step. -/
theorem brBisectM_spec {n : ℕ} {r : Fin n → Robot} (hn : 0 < n) (hseg : OnSymmInterval r)
    (k : ℕ) {lo hi : ℝ}
    (hlo : lo ≤ optBroadcast r) (hhi : ∃ s : Schedule r, SolvesBroadcast s hi) :
    let T := (brBisectM r k lo hi).ret
    optBroadcast r ≤ T ∧ T ≤ optBroadcast r + (hi - lo) / (2 : ℝ) ^ k ∧
    ∃ s : Schedule r, SolvesBroadcast s T := by
  induction k generalizing lo hi with
  | zero =>
    obtain ⟨s, hs⟩ := hhi
    simp only [brBisectM, TimeM.ret_pure, pow_zero, div_one]
    exact ⟨optBroadcast_le hs, by linarith, ⟨s, hs⟩⟩
  | succ k ih =>
    simp only [brBisectM, TimeM.ret_bind]
    set mid := (lo + hi) / 2
    by_cases hok : (canBroadcastAlg r mid).ret = true
    · simp only [hok, ↓reduceIte]
      have hmid_feas : ∃ s : Schedule r, SolvesBroadcast s mid :=
        canBroadcastAlg_sound hseg hok
      have hrec := ih hlo hmid_feas
      refine ⟨hrec.1, ?_, hrec.2.2⟩
      have hdiv : (mid - lo) / (2 : ℝ) ^ k = (hi - lo) / (2 : ℝ) ^ (k + 1) := by
        simp only [mid, pow_succ]; ring
      linarith [hrec.2.1]
    · simp only [hok, Bool.false_eq_true, ↓reduceIte]
      have hmid_le : mid ≤ optBroadcast r := by
        apply le_optBroadcast hn
        intro s T hsT
        by_contra hlt
        have hfeas : SolvesBroadcast s mid := hsT.mono (not_le.mp hlt).le
        exact hok (canBroadcastAlg_complete ⟨s, hfeas⟩)
      have hrec := ih hmid_le hhi
      refine ⟨hrec.1, ?_, hrec.2.2⟩
      have hdiv : (hi - mid) / (2 : ℝ) ^ k = (hi - lo) / (2 : ℝ) ^ (k + 1) := by
        simp only [mid, pow_succ]; ring
      linarith [hrec.2.1]

/-- Helper: feasibility at the upper endpoint `4 / maxSpeed r hn`. -/
private theorem feasible_four_div_maxSpeed {n : ℕ} (r : Fin n → Robot) (hn : 0 < n)
    (hi : OnSymmInterval r) :
    ∃ s : Schedule r, SolvesBroadcast s (4 / maxSpeed r hn) := by
  obtain ⟨i, hsp⟩ := exists_maxSpeed r hn
  obtain ⟨s, hs⟩ := exists_solo_broadcast r i
  have habs : |(r i).pos| ≤ 1 := abs_le.mpr (onSymmInterval_iff.mp hi i)
  have hle : (|(r i).pos| + 3) / (r i).speed ≤ 4 / maxSpeed r hn := by
    rw [hsp]; exact div_le_div_of_nonneg_right (by linarith) (maxSpeed_pos r hn).le
  exact ⟨s, hs.mono hle⟩

/-- Multiplicative `(1 + ε)` FPTAS for the offline Broadcast problem in `TimeM ℕ`. -/
noncomputable def brOfflineFptasAlg {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (ε : ℝ) :
    TimeM ℕ ℝ :=
  let v := maxSpeed r hn
  let k := Nat.clog 2 (Nat.ceil (3 / ε))
  brBisectM r k (1 / v) (4 / v)

/-- **FPTAS Theorem (`thm:br_offline`, multiplicative form)**: For every `ε > 0` and nonempty
Broadcast instance on `[-1, 1]`, `brOfflineFptasAlg r hn ε` outputs a feasible Broadcast time `T`
satisfying `optBroadcast r ≤ T ≤ (1 + ε) * optBroadcast r` in at most
`50 * (n + 1)^2 * ⌈log₂ ⌈3 / ε⌉⌉` ticks (`O(n^2 log(1/ε))`). -/
theorem thm_br_offline_fptas {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (hi : OnSymmInterval r)
    {ε : ℝ} (hε : 0 < ε) :
    let res := brOfflineFptasAlg r hn ε
    optBroadcast r ≤ res.ret ∧
    res.ret ≤ (1 + ε) * optBroadcast r ∧
    (∃ s : Schedule r, SolvesBroadcast s res.ret) ∧
    res.time ≤ Nat.clog 2 (Nat.ceil (3 / ε)) * (50 * (n + 1) * (n + 1)) := by
  dsimp only [brOfflineFptasAlg]
  set v := maxSpeed r hn
  set k := Nat.clog 2 (Nat.ceil (3 / ε))
  have hv_pos : 0 < v := maxSpeed_pos r hn
  have hspec := brBisectM_spec hn hi k (inv_maxSpeed_le_optBroadcast r hn)
    (feasible_four_div_maxSpeed r hn hi)
  refine ⟨hspec.1, ?_, hspec.2.2, brBisectM_time r k (1 / v) (4 / v)⟩
  have h2k_nat : Nat.ceil (3 / ε) ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) _
  have h2k : 3 / ε ≤ (2 : ℝ) ^ k :=
    le_trans (Nat.le_ceil (3 / ε)) (by exact_mod_cast h2k_nat)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdiff : (4 / v - 1 / v) / (2 : ℝ) ^ k = (3 / v) / (2 : ℝ) ^ k := by ring
  have herr_le : (4 / v - 1 / v) / (2 : ℝ) ^ k ≤ ε / v := by
    rw [hdiff, div_le_iff₀ h2k_pos]
    have h1 : 3 ≤ ε * (2 : ℝ) ^ k := by
      have h0 := (div_le_iff₀ hε).mp h2k; linarith
    have h2 := div_le_div_of_nonneg_right h1 hv_pos.le
    simpa [mul_div_right_comm] using h2
  have hinv_le : ε / v ≤ ε * optBroadcast r := by
    have h1 : 1 / v ≤ optBroadcast r := inv_maxSpeed_le_optBroadcast r hn
    have h2 := mul_le_mul_of_nonneg_left h1 hε.le
    rw [div_eq_mul_inv]
    simpa [one_div] using h2
  linarith [hspec.2.1]

/-- Additive `ε`-approximation algorithm for the offline Broadcast problem in `TimeM ℕ`. -/
noncomputable def brOfflineAdditiveAlg {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (ε : ℝ) :
    TimeM ℕ ℝ :=
  let v := maxSpeed r hn
  let k := Nat.clog 2 (Nat.ceil (3 / (ε * v)))
  brBisectM r k (1 / v) (4 / v)

/-- **Theorem 4.4 (`thm:br_offline`, scale-general additive form)**: For every `ε > 0` and nonempty
Broadcast instance on `[-1, 1]`, `brOfflineAdditiveAlg r hn ε` outputs a feasible Broadcast time
`T` satisfying `optBroadcast r ≤ T ≤ optBroadcast r + ε` in at most
`50 * (n + 1)^2 * ⌈log₂ ⌈3 / (ε * maxSpeed r hn)⌉⌉` ticks. -/
theorem thm_br_offline_additive {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (hi : OnSymmInterval r)
    {ε : ℝ} (hε : 0 < ε) :
    let res := brOfflineAdditiveAlg r hn ε
    optBroadcast r ≤ res.ret ∧
    res.ret ≤ optBroadcast r + ε ∧
    (∃ s : Schedule r, SolvesBroadcast s res.ret) ∧
    res.time ≤ Nat.clog 2 (Nat.ceil (3 / (ε * maxSpeed r hn))) * (50 * (n + 1) * (n + 1)) := by
  dsimp only [brOfflineAdditiveAlg]
  set v := maxSpeed r hn
  set k := Nat.clog 2 (Nat.ceil (3 / (ε * v)))
  have hv_pos : 0 < v := maxSpeed_pos r hn
  have hspec := brBisectM_spec hn hi k (inv_maxSpeed_le_optBroadcast r hn)
    (feasible_four_div_maxSpeed r hn hi)
  refine ⟨hspec.1, ?_, hspec.2.2, brBisectM_time r k (1 / v) (4 / v)⟩
  have h2k_nat : Nat.ceil (3 / (ε * v)) ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) _
  have h2k : 3 / (ε * v) ≤ (2 : ℝ) ^ k :=
    le_trans (Nat.le_ceil (3 / (ε * v))) (by exact_mod_cast h2k_nat)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdiff : (4 / v - 1 / v) / (2 : ℝ) ^ k = (3 / v) / (2 : ℝ) ^ k := by ring
  have herr_le : (4 / v - 1 / v) / (2 : ℝ) ^ k ≤ ε := by
    rw [hdiff, div_le_iff₀ h2k_pos]
    have h1 : 3 ≤ (2 : ℝ) ^ k * (ε * v) := (div_le_iff₀ (mul_pos hε hv_pos)).mp h2k
    rw [div_le_iff₀ hv_pos]; linarith
  linarith [hspec.2.1]

/-- **Theorem 4.4 (`thm:br_offline`, `main.tex:1072`)**: Under unit-normalized maximum speed
`1 ≤ maxSpeed r hn`, for every `ε > 0`, `brOfflineAdditiveAlg r hn ε` finds a feasible Broadcast
solution within an additive factor `ε` of `optBroadcast r` in at most
`50 * (n + 1)^2 * ⌈log₂ ⌈3 / ε⌉⌉` ticks (hence `O(n^2 log n log(1/ε))`). -/
theorem thm_br_offline {n : ℕ} (r : Fin n → Robot) (hn : 0 < n) (hi : OnSymmInterval r)
    (hnorm : 1 ≤ maxSpeed r hn) {ε : ℝ} (hε : 0 < ε) :
    let res := brOfflineAdditiveAlg r hn ε
    optBroadcast r ≤ res.ret ∧
    res.ret ≤ optBroadcast r + ε ∧
    (∃ s : Schedule r, SolvesBroadcast s res.ret) ∧
    res.time ≤ Nat.clog 2 (Nat.ceil (3 / ε)) * (50 * (n + 1) * (n + 1)) := by
  have h := thm_br_offline_additive r hn hi hε
  refine ⟨h.1, h.2.1, h.2.2.1, le_trans h.2.2.2 ?_⟩
  apply Nat.mul_le_mul_right
  apply Nat.clog_mono_right
  apply Nat.ceil_mono
  exact div_le_div_of_nonneg_left (by norm_num) hε (by nlinarith)

/-! ### Part 3: Formalization Note Witness for `main.tex:1096-1108` -/

/-- Concrete witnesses for two gaps in the proof formula of `main.tex:1096-1108`:
1. Two opposite-side robots with equal speeds (`v(l) = v(r) = 1`) make the denominator
   `v(l) - v(r)` in `(p(r) - p(l)) / (v(l) - v(r))` (`main.tex:1097`) vanish.
2. On the 3-robot right-side instance `r = ![⟨0, 1/5⟩, ⟨9/10, 1⟩, ⟨17/20, 3/10⟩]` (`L = ∅`),
   a `k = 1` incoming relay `r 0 → r 1 → r 2` achieves `optBroadcast r ≤ 71 / 26`, strictly
   beating every schedule in which `r 1` picks up the message solo at `0` (`≥ 83 / 26` for
   `r 1 → r 2`, `39 / 10` solo or disjoint). -/
theorem thm_br_offline_formula_discrepancy :
    (let rEq : Fin 2 → Robot := ![⟨-1 / 2, 1, by norm_num⟩, ⟨1 / 2, 1, by norm_num⟩]
     OnSymmInterval rEq ∧ DistinctPos rEq ∧
     (rEq 0).pos < 0 ∧ 0 ≤ (rEq 1).pos ∧ (rEq 0).speed - (rEq 1).speed = 0) ∧
    (let r3 : Fin 3 → Robot :=
       ![⟨0, 1 / 5, by norm_num⟩, ⟨9 / 10, 1, by norm_num⟩, ⟨17 / 20, 3 / 10, by norm_num⟩]
     OnSymmInterval r3 ∧ DistinctPos r3 ∧ (∀ i : Fin 3, 0 ≤ (r3 i).pos) ∧
     optBroadcast r3 ≤ 71 / 26 ∧ (71 / 26 : ℝ) < 83 / 26) := by
  constructor
  · intro rEq
    refine ⟨?_, ?_, by norm_num [rEq], by norm_num [rEq], by norm_num [rEq]⟩
    · rw [onSymmInterval_iff]; intro i; fin_cases i <;> norm_num [rEq]
    · rw [distinctPos_iff]; intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [rEq] at hij)
  · intro r3
    refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
    · rw [onSymmInterval_iff]; intro i; fin_cases i <;> norm_num [r3]
    · rw [distinctPos_iff]; intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [r3] at hij)
    · intro i; fin_cases i <;> norm_num [r3]
    · -- Construct the explicit `k = 1` relay schedule `r3 0 → r3 1 → r3 2` delivering by `71 / 26`.
      let L0 : RelayLeg 3 := { rob := 0, t1 := 0, t2 := 3 / 4, x1 := 0, x2 := 3 / 20 }
      let L1P : RelayLeg 3 := { rob := 1, t1 := 3 / 4, t2 := 29 / 26, x1 := 3 / 20, x2 := 67 / 130 }
      let L2 : RelayLeg 3 := { rob := 2, t1 := 29 / 26, t2 := 71 / 26, x1 := 67 / 130, x2 := 1 }
      let L1N : RelayLeg 3 := { rob := 1, t1 := 212 / 130, t2 := 342 / 130, x1 := 0, x2 := 1 }
      have hL0 : ValidLeg r3 L0 := by rw [validLeg_iff]; norm_num [L0, r3]
      have hL1P : ValidLeg r3 L1P := by rw [validLeg_iff]; norm_num [L1P, r3]
      have hL2 : ValidLeg r3 L2 := by rw [validLeg_iff]; norm_num [L2, r3]
      have hL1N : ValidLeg (reflectRobots r3) L1N := by
        rw [validLeg_iff]; norm_num [L1N, reflectRobots_apply, Robot.reflect_pos,
          Robot.reflect_speed, r3]
      have hP : ValidPlan r3 [L0, L1P, L2] 0 0 1 (71 / 26) :=
        .cons rfl rfl hL0 (.cons rfl rfl hL1P (.cons rfl rfl hL2 (.nil rfl rfl (by norm_num))))
      have hN : ValidPlan (reflectRobots r3) [L1N] 0 (212 / 130) 1 (342 / 130) :=
        .cons rfl rfl hL1N (.nil rfl rfl (by norm_num))
      obtain ⟨s, hs⟩ := plans_shared_to_broadcast (w := 1) (LP := L1P) (LN := L1N)
        hP hN le_rfl (by norm_num) (by decide) (by decide)
        (by simp) rfl (by simp) rfl
        (fun L hL M hM hEq ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hL hM
          rcases hM with rfl
          rcases hL with rfl | rfl | rfl
          · simp [L0, L1N] at hEq
          · rfl
          · simp [L2, L1N] at hEq)
        (by norm_num [L1P, L1N]) (by norm_num [L1P, L1N, r3])
      exact optBroadcast_le hs

end Papers.arxiv_2105_03545
