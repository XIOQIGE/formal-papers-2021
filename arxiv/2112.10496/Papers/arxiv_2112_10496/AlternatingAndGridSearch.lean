module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Koolivand, Mohammad Hossein
   Bahonar, Mohammad Sadegh Fazel, "Improving Energy Efficiency of Massive MIMO Relay Systems
   using Power Bisection Allocation for Cell-Edge Users", arXiv:2112.10496 (v1),
   https://arxiv.org/abs/2112.10496, DOI: https://doi.org/10.1109/IranianCEE.2019.8786368.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10496.PowerBisectionAlgorithm
public import PaperLib.Optimization.Nonconvex.OneDimUnimodal.Search

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Alternating Optimization (AOP), 1-D/2-D Grid Search, and Simulation Modes

Formalization of QoS monotonicity, global maximum energy efficiency, 2-D exhaustive grid search
(`TDS`), 1-D PB-ODS hybrids (`PBR-ODSB`, `PBB-ODSR`), alternating optimization (`AOP`) convergence
and cluster-point coordinatewise optimality, power-allocation modes, and end-to-end sample
theorems in Koolivand, Bahonar, and Fazel (`arXiv:2112.10496v1`), proved under standard Lean
axioms.

## Main declarations

- `RelayChannel.{userRate_mono_left,userRate_mono_right,userRate_mono_prod,
  feasibleSet_nonempty_iff_maxCorner,pos_of_mem_feasibleSet_of_posRate,globalOptEE,
  globalOptEE_attained,le_globalOptEE,globalOptEE_nonneg}`.
- `RelayChannel.{tdsGridEE,pbrOdsbEE,pbbOdsrEE,tdsGridEE_le_pbrOdsbEE,tdsGridEE_le_pbbOdsrEE,
  pbrOdsbEE_le_globalOptEE,pbbOdsrEE_le_globalOptEE,tdsGridEE_le_globalOptEE,tendsto_tdsGridEE,
  tendsto_pbrOdsbEE,tendsto_pbbOdsrEE}`.
- `RelayChannel.{aopStep,aopIter,aopIter_pos,aopIter_mem_feasibleSet,aopStep_ee_le,
  aopStep_ee_lt_of_ne,aopIter_ee_mono,aopIter_ee_le_globalOptEE,aopIter_finite_termination,
  aopIter_cluster_coordinatewise_optimal}`.
- `PowerAllocMode`, `RelayChannel.{IsModePoint,isModePoint_tds_iff,maxBs_spectralEfficiency_ge,
  maxRelay_spectralEfficiency_ge,maxPower_ee_se_tradeoff}`, `sample_maxPower_suboptimal`,
  `sample_aop_and_grid_summary`.

## Source correspondence

Anchored to `bare_conf.tex` (`arXiv:2112.10496v1`): Section IV
lines 284–293, 334–339, and 381–406, Section V lines 437–505
(Table II, ,
), and Section VI lines 517–528.
-/

public section
namespace Papers.arxiv_2112_10496
open Filter Set PaperLib
open scoped Topology

section FeasibilityAndGlobalOptimum
variable {K N_r N_b : ℕ} (ch : RelayChannel K N_r N_b)
/-- Monotonicity of `P_b ↦ R_k(P_b, P_r)` on `[0, ∞)` for `P_r ≥ 0`. -/
theorem RelayChannel.userRate_mono_left {P_b P_b' P_r : ℝ} (hPb : 0 ≤ P_b) (hbb : P_b ≤ P_b')
    (hPr : 0 ≤ P_r) : ch.userRate P_b P_r ≤ ch.userRate P_b' P_r := by
  rcases hPr.eq_or_lt with rfl | h; · simp
  have h1 := (ch.strictMono_sumRate_bs h).monotoneOn hPb (hPb.trans hbb) hbb
  rw [ch.sumRate_eq_mul_userRate, ch.sumRate_eq_mul_userRate] at h1
  exact le_of_mul_le_mul_left h1 (Nat.cast_pos.mpr ch.users_pos)
/-- Monotonicity of `P_r ↦ R_k(P_b, P_r)` on `[0, ∞)` for `P_b ≥ 0`. -/
theorem RelayChannel.userRate_mono_right {P_b P_r P_r' : ℝ} (hPb : 0 ≤ P_b) (hPr : 0 ≤ P_r)
    (hrr : P_r ≤ P_r') : ch.userRate P_b P_r ≤ ch.userRate P_b P_r' := by
  rcases hPb.eq_or_lt with rfl | h; · simp
  have h1 := (ch.strictMono_sumRate_relay h).monotoneOn hPr (hPr.trans hrr) hrr
  rw [ch.sumRate_eq_mul_userRate, ch.sumRate_eq_mul_userRate] at h1
  exact le_of_mul_le_mul_left h1 (Nat.cast_pos.mpr ch.users_pos)
/-- Joint monotonicity of `(P_b, P_r) ↦ R_k(P_b, P_r)` on `[0, ∞) × [0, ∞)`. -/
theorem RelayChannel.userRate_mono_prod {P_b P_b' P_r P_r' : ℝ} (hPb : 0 ≤ P_b) (hPr : 0 ≤ P_r)
    (hbb : P_b ≤ P_b') (hrr : P_r ≤ P_r') : ch.userRate P_b P_r ≤ ch.userRate P_b' P_r' :=
  (ch.userRate_mono_left hPb hbb hPr).trans (ch.userRate_mono_right (hPb.trans hbb) hPr hrr)
/-- Nonemptiness of `feasibleSet spec` iff `(P_{b,max}, P_{r,max}) ∈ feasibleSet spec`. -/
theorem RelayChannel.feasibleSet_nonempty_iff_maxCorner (spec : OptimizationSpec K) :
    (ch.feasibleSet spec).Nonempty ↔
      (spec.maxBsPower, spec.maxRelayPower) ∈ ch.feasibleSet spec :=
  ⟨fun ⟨_, hp⟩ ↦ (ch.mem_feasibleSet_iff spec _).mpr ⟨spec.maxBsPower_nonneg, le_rfl,
    spec.maxRelayPower_nonneg, le_rfl, fun k ↦ by
      rw [ch.mem_feasibleSet_iff] at hp
      exact (hp.2.2.2.2 k).trans (ch.userRate_mono_prod hp.1 hp.2.2.1 hp.2.1 hp.2.2.2.1)⟩,
    fun h ↦ ⟨_, h⟩⟩
/-- Strict positivity of both transmit powers under any positive QoS rate requirement. -/
theorem RelayChannel.pos_of_mem_feasibleSet_of_posRate {spec : OptimizationSpec K}
    (hpos : ∃ k, 0 < spec.minUserRate k) {p : ℝ × ℝ} (hp : p ∈ ch.feasibleSet spec) :
    0 < p.1 ∧ 0 < p.2 := by
  rw [ch.mem_feasibleSet_iff] at hp; obtain ⟨k, hk⟩ := hpos
  have hr : 0 < ch.userRate p.1 p.2 := hk.trans_le (hp.2.2.2.2 k)
  exact ⟨lt_of_le_of_ne hp.1 fun h ↦ by simp [← h] at hr,
    lt_of_le_of_ne hp.2.2.1 fun h ↦ by simp [← h] at hr⟩
/-- Global supremum of energy efficiency over `feasibleSet spec` (`0` if empty). -/
noncomputable def RelayChannel.globalOptEE (pm : PowerModel) (spec : OptimizationSpec K) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ ch.energyEfficiency pm p.1 p.2) '' ch.feasibleSet spec)
theorem RelayChannel.globalOptEE_def (pm : PowerModel) (spec : OptimizationSpec K) :
    ch.globalOptEE pm spec =
      sSup ((fun p : ℝ × ℝ ↦ ch.energyEfficiency pm p.1 p.2) '' ch.feasibleSet spec) := by rfl
private lemma globalOptEE_isGreatest (pm : PowerModel) (spec : OptimizationSpec K)
    (hne : (ch.feasibleSet spec).Nonempty) : ∃ p ∈ ch.feasibleSet spec, IsGreatest
      ((fun q : ℝ × ℝ ↦ ch.energyEfficiency pm q.1 q.2) '' ch.feasibleSet spec)
      (ch.energyEfficiency pm p.1 p.2) := by
  obtain ⟨p, hp, hm⟩ := ch.exists_globalMax_energyEfficiency pm spec hne
  exact ⟨p, hp, ⟨p, hp, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hm hq⟩
/-- Attainment of `globalOptEE` whenever `feasibleSet spec` is nonempty. -/
theorem RelayChannel.globalOptEE_attained (pm : PowerModel) (spec : OptimizationSpec K)
    (hne : (ch.feasibleSet spec).Nonempty) : ∃ p_star ∈ ch.feasibleSet spec,
      ch.energyEfficiency pm p_star.1 p_star.2 = ch.globalOptEE pm spec :=
  let ⟨p, hp, hgt⟩ := globalOptEE_isGreatest ch pm spec hne
  ⟨p, hp, by rw [RelayChannel.globalOptEE_def, hgt.csSup_eq]⟩
/-- Global upper bound `η_EE(p) ≤ globalOptEE` for every `p ∈ feasibleSet spec`. -/
theorem RelayChannel.le_globalOptEE (pm : PowerModel) (spec : OptimizationSpec K) {p : ℝ × ℝ}
    (hp : p ∈ ch.feasibleSet spec) : ch.energyEfficiency pm p.1 p.2 ≤ ch.globalOptEE pm spec :=
  let ⟨_, _, hgt⟩ := globalOptEE_isGreatest ch pm spec ⟨p, hp⟩
  by rw [RelayChannel.globalOptEE_def, hgt.csSup_eq]; exact hgt.2 ⟨p, hp, rfl⟩
/-- Nonnegativity `0 ≤ globalOptEE`. -/
theorem RelayChannel.globalOptEE_nonneg (pm : PowerModel) (spec : OptimizationSpec K) :
    0 ≤ ch.globalOptEE pm spec := by
  by_cases hne : (ch.feasibleSet spec).Nonempty
  · obtain ⟨p, hp, heq⟩ := ch.globalOptEE_attained pm spec hne
    rw [← heq, ch.mem_feasibleSet_iff] at *; exact ch.energyEfficiency_nonneg pm hp.1 hp.2.2.1
  · rw [RelayChannel.globalOptEE_def, Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty,
      Real.sSup_empty]
end FeasibilityAndGlobalOptimum

section ExhaustiveAndPartialGridSearch
variable {K N_r N_b : ℕ} (ch : RelayChannel K N_r N_b)
private lemma tendsto_energyEfficiency (pm : PowerModel) {α : Type*} {F : Filter α}
    {a b : α → ℝ} {a₀ b₀ : ℝ} (ha : Tendsto a F (𝓝 a₀)) (hb : Tendsto b F (𝓝 b₀))
    (ha_nn : ∀ᶠ i in F, 0 ≤ a i) (hb_nn : ∀ᶠ i in F, 0 ≤ b i) (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) :
    Tendsto (fun i ↦ ch.energyEfficiency pm (a i) (b i)) F (𝓝 (ch.energyEfficiency pm a₀ b₀)) :=
  ((ch.continuousOn_energyEfficiency pm).continuousWithinAt
    (show (a₀, b₀) ∈ Ici 0 ×ˢ Ici 0 from ⟨ha₀, hb₀⟩)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ha.prodMk_nhds hb, ha_nn.mp (hb_nn.mono fun _ h2 h1 ↦ ⟨h1, h2⟩)⟩)
private lemma top_relay_mem (spec : OptimizationSpec K) {P_b P_r : ℝ}
    (hp : (P_b, P_r) ∈ ch.feasibleSet spec) :
    (P_b, spec.maxRelayPower) ∈ ch.feasibleSet spec := by
  rw [ch.mem_feasibleSet_iff] at hp ⊢; exact ⟨hp.1, hp.2.1, spec.maxRelayPower_nonneg, le_rfl,
    fun k ↦ (hp.2.2.2.2 k).trans (ch.userRate_mono_right hp.1 hp.2.2.1 hp.2.2.2.1)⟩
private lemma relayBestResponse_of_top (pm : PowerModel) (spec : OptimizationSpec K) {P_b : ℝ}
    (htop : (P_b, spec.maxRelayPower) ∈ ch.feasibleSet spec) :
    (P_b, ch.relayBestResponse pm spec P_b) ∈ ch.feasibleSet spec ∧
      ∀ P_r, (P_b, P_r) ∈ ch.feasibleSet spec → ch.energyEfficiency pm P_b P_r ≤
        ch.energyEfficiency pm P_b (ch.relayBestResponse pm spec P_b) := by
  rw [ch.mem_feasibleSet_iff] at htop; dsimp only at htop
  rcases htop.1.eq_or_lt with h0 | hpos
  · subst h0; have hmin0 : spec.minUserRate = fun _ ↦ 0 := funext fun k ↦
      le_antisymm (by simpa using htop.2.2.2.2 k) (spec.minUserRate_nonneg k)
    refine ⟨(ch.mem_feasibleSet_iff spec _).mpr ?_, fun _ _ ↦ by simp⟩
    rw [RelayChannel.relayBestResponse_def, hmin0, ch.relayMinPower_zero_right,
      ch.unconstrainedRelayMax_zero, max_self, min_eq_right spec.maxRelayPower_nonneg]
    exact ⟨le_rfl, htop.2.1, le_rfl, spec.maxRelayPower_nonneg, fun _ ↦ by simp⟩
  · obtain ⟨hpole, hmin⟩ := (ch.forall_userRate_ge_iff_relayMinPower_of_pos hpos
      spec.maxRelayPower_nonneg spec.minUserRate_nonneg).mp htop.2.2.2.2
    exact ⟨ch.relayBestResponse_mem_feasibleSet pm spec hpos htop.2.1 hpole hmin, fun _ hPr ↦
      (ch.isMaxOn_energyEfficiency_relayBestResponse pm spec hpos hpole hmin).1
        (by rw [ch.mem_feasibleSet_iff] at hPr; exact ⟨⟨hPr.2.2.1, hPr.2.2.2.1⟩, hPr.2.2.2.2⟩)⟩
private lemma top_bs_mem (spec : OptimizationSpec K) {P_b P_r : ℝ}
    (hp : (P_b, P_r) ∈ ch.feasibleSet spec) : (spec.maxBsPower, P_r) ∈ ch.feasibleSet spec := by
  rw [ch.mem_feasibleSet_iff] at hp ⊢; exact ⟨spec.maxBsPower_nonneg, le_rfl, hp.2.2.1,
    hp.2.2.2.1, fun k ↦ (hp.2.2.2.2 k).trans (ch.userRate_mono_left hp.1 hp.2.1 hp.2.2.1)⟩
private lemma bsBestResponse_of_top (pm : PowerModel) (spec : OptimizationSpec K) {P_r : ℝ}
    (htop : (spec.maxBsPower, P_r) ∈ ch.feasibleSet spec) :
    (ch.bsBestResponse pm spec P_r, P_r) ∈ ch.feasibleSet spec ∧
      ∀ P_b, (P_b, P_r) ∈ ch.feasibleSet spec → ch.energyEfficiency pm P_b P_r ≤
        ch.energyEfficiency pm (ch.bsBestResponse pm spec P_r) P_r := by
  rw [ch.mem_feasibleSet_iff] at htop; dsimp only at htop
  rcases htop.2.2.1.eq_or_lt with h0 | hpos
  · obtain rfl : P_r = 0 := h0.symm
    have hmin0 : spec.minUserRate = fun _ ↦ 0 := funext fun k ↦
      le_antisymm (by simpa using htop.2.2.2.2 k) (spec.minUserRate_nonneg k)
    refine ⟨(ch.mem_feasibleSet_iff spec _).mpr ?_, fun _ _ ↦ by simp⟩
    rw [RelayChannel.bsBestResponse_def, hmin0, ch.bsMinPower_zero_right,
      ch.unconstrainedBsMax_zero, max_self, min_eq_right spec.maxBsPower_nonneg]
    exact ⟨le_rfl, spec.maxBsPower_nonneg, le_rfl, htop.2.2.2.1, fun _ ↦ by simp⟩
  · obtain ⟨hpole, hmin⟩ := (ch.forall_userRate_ge_iff_bsMinPower_of_pos spec.maxBsPower_nonneg
      hpos spec.minUserRate_nonneg).mp htop.2.2.2.2
    exact ⟨ch.bsBestResponse_mem_feasibleSet pm spec hpos htop.2.2.2.1 hpole hmin, fun _ hPb ↦
      (ch.isMaxOn_energyEfficiency_bsBestResponse pm spec hpos hpole hmin).1
        (by rw [ch.mem_feasibleSet_iff] at hPb; exact ⟨⟨hPb.1, hPb.2.1⟩, hPb.2.2.2.2⟩)⟩
/-- 2-D exhaustive uniform grid search (`TDS`) maximum EE over `[0, P_{b,max}] × [0, P_{r,max}]`.
-/
noncomputable def RelayChannel.tdsGridEE (pm : PowerModel) (spec : OptimizationSpec K)
    (N_b N_r : ℕ) : ℝ :=
  sSup ((fun ij : Fin (N_b + 1) × Fin (N_r + 1) ↦ ch.energyEfficiency pm
    (Optimization.uniformGridNode 0 spec.maxBsPower N_b ij.1)
    (Optimization.uniformGridNode 0 spec.maxRelayPower N_r ij.2)) ''
    {ij | (Optimization.uniformGridNode 0 spec.maxBsPower N_b ij.1,
      Optimization.uniformGridNode 0 spec.maxRelayPower N_r ij.2) ∈ ch.feasibleSet spec})
theorem RelayChannel.tdsGridEE_def (pm : PowerModel) (spec : OptimizationSpec K) (N_b N_r : ℕ) :
    ch.tdsGridEE pm spec N_b N_r = sSup ((fun ij : Fin (N_b + 1) × Fin (N_r + 1) ↦
      ch.energyEfficiency pm (Optimization.uniformGridNode 0 spec.maxBsPower N_b ij.1)
        (Optimization.uniformGridNode 0 spec.maxRelayPower N_r ij.2)) ''
      {ij | (Optimization.uniformGridNode 0 spec.maxBsPower N_b ij.1,
        Optimization.uniformGridNode 0 spec.maxRelayPower N_r ij.2) ∈ ch.feasibleSet spec}) := by
  rfl
/-- Nonnegativity `0 ≤ tdsGridEE`. -/
theorem RelayChannel.tdsGridEE_nonneg (pm : PowerModel) (spec : OptimizationSpec K)
    (N_b N_r : ℕ) : 0 ≤ ch.tdsGridEE pm spec N_b N_r := by
  rw [RelayChannel.tdsGridEE_def]; refine Real.sSup_nonneg ?_; rintro _ ⟨_, hij, rfl⟩
  change (Optimization.uniformGridNode _ _ _ _, Optimization.uniformGridNode _ _ _ _) ∈
    ch.feasibleSet spec at hij
  rw [ch.mem_feasibleSet_iff] at hij; exact ch.energyEfficiency_nonneg pm hij.1 hij.2.2.1
/-- Lower bound on `tdsGridEE` from any feasible uniform grid pair `(i, j)`. -/
theorem RelayChannel.le_tdsGridEE (pm : PowerModel) (spec : OptimizationSpec K) {N_b N_r : ℕ}
    (i : Fin (N_b + 1)) (j : Fin (N_r + 1))
    (hmem : (Optimization.uniformGridNode 0 spec.maxBsPower N_b i,
      Optimization.uniformGridNode 0 spec.maxRelayPower N_r j) ∈ ch.feasibleSet spec) :
    ch.energyEfficiency pm (Optimization.uniformGridNode 0 spec.maxBsPower N_b i)
      (Optimization.uniformGridNode 0 spec.maxRelayPower N_r j) ≤ ch.tdsGridEE pm spec N_b N_r :=
  RelayChannel.tdsGridEE_def ch pm spec N_b N_r ▸
    le_csSup ((Set.toFinite _).image _).bddAbove ⟨(i, j), hmem, rfl⟩
/-- `PBR-ODSB` maximum EE: 1-D BS uniform grid search paired with `relayBestResponse`. -/
noncomputable def RelayChannel.pbrOdsbEE (pm : PowerModel) (spec : OptimizationSpec K)
    (N_b : ℕ) : ℝ :=
  sSup ((fun i : Fin (N_b + 1) ↦ let P_b := Optimization.uniformGridNode 0 spec.maxBsPower N_b i
    ch.energyEfficiency pm P_b (ch.relayBestResponse pm spec P_b)) ''
    {i | (Optimization.uniformGridNode 0 spec.maxBsPower N_b i, spec.maxRelayPower) ∈
      ch.feasibleSet spec})
theorem RelayChannel.pbrOdsbEE_def (pm : PowerModel) (spec : OptimizationSpec K) (N_b : ℕ) :
    ch.pbrOdsbEE pm spec N_b = sSup ((fun i : Fin (N_b + 1) ↦
      let P_b := Optimization.uniformGridNode 0 spec.maxBsPower N_b i
      ch.energyEfficiency pm P_b (ch.relayBestResponse pm spec P_b)) ''
      {i | (Optimization.uniformGridNode 0 spec.maxBsPower N_b i, spec.maxRelayPower) ∈
        ch.feasibleSet spec}) := by rfl
/-- `PBB-ODSR` maximum EE: 1-D relay uniform grid search paired with `bsBestResponse`. -/
noncomputable def RelayChannel.pbbOdsrEE (pm : PowerModel) (spec : OptimizationSpec K)
    (N_r : ℕ) : ℝ :=
  sSup ((fun j : Fin (N_r + 1) ↦
    let P_r := Optimization.uniformGridNode 0 spec.maxRelayPower N_r j
    ch.energyEfficiency pm (ch.bsBestResponse pm spec P_r) P_r) ''
    {j | (spec.maxBsPower, Optimization.uniformGridNode 0 spec.maxRelayPower N_r j) ∈
      ch.feasibleSet spec})
theorem RelayChannel.pbbOdsrEE_def (pm : PowerModel) (spec : OptimizationSpec K) (N_r : ℕ) :
    ch.pbbOdsrEE pm spec N_r = sSup ((fun j : Fin (N_r + 1) ↦
      let P_r := Optimization.uniformGridNode 0 spec.maxRelayPower N_r j
      ch.energyEfficiency pm (ch.bsBestResponse pm spec P_r) P_r) ''
      {j | (spec.maxBsPower, Optimization.uniformGridNode 0 spec.maxRelayPower N_r j) ∈
        ch.feasibleSet spec}) := by rfl
private lemma maxCorner_mem (spec : OptimizationSpec K) (hne : (ch.feasibleSet spec).Nonempty) :
    (spec.maxBsPower, spec.maxRelayPower) ∈ ch.feasibleSet spec :=
  (ch.feasibleSet_nonempty_iff_maxCorner spec).mp hne
/-- `PBR-ODSB` dominates 2-D exhaustive grid search `TDS` at matching BS grid resolution `N_b`. -/
theorem RelayChannel.tdsGridEE_le_pbrOdsbEE (pm : PowerModel) (spec : OptimizationSpec K)
    {N_b N_r : ℕ} (hNb : 0 < N_b) (hNr : 0 < N_r) (hne : (ch.feasibleSet spec).Nonempty) :
    ch.tdsGridEE pm spec N_b N_r ≤ ch.pbrOdsbEE pm spec N_b := by
  rw [RelayChannel.tdsGridEE_def, RelayChannel.pbrOdsbEE_def]
  refine csSup_le ⟨_, (Fin.last N_b, Fin.last N_r), by
    simpa [Optimization.uniformGridNode_last 0 _ hNb, Optimization.uniformGridNode_last 0 _ hNr]
      using maxCorner_mem ch spec hne, rfl⟩ ?_
  rintro _ ⟨ij, hij, rfl⟩; have htop := top_relay_mem ch spec hij
  exact ((relayBestResponse_of_top ch pm spec htop).2 _ hij).trans
    (le_csSup ((Set.toFinite _).image _).bddAbove ⟨ij.1, htop, rfl⟩)
/-- `PBB-ODSR` dominates 2-D exhaustive grid search `TDS` at matching relay resolution `N_r`. -/
theorem RelayChannel.tdsGridEE_le_pbbOdsrEE (pm : PowerModel) (spec : OptimizationSpec K)
    {N_b N_r : ℕ} (hNb : 0 < N_b) (hNr : 0 < N_r) (hne : (ch.feasibleSet spec).Nonempty) :
    ch.tdsGridEE pm spec N_b N_r ≤ ch.pbbOdsrEE pm spec N_r := by
  rw [RelayChannel.tdsGridEE_def, RelayChannel.pbbOdsrEE_def]
  refine csSup_le ⟨_, (Fin.last N_b, Fin.last N_r), by
    simpa [Optimization.uniformGridNode_last 0 _ hNb, Optimization.uniformGridNode_last 0 _ hNr]
      using maxCorner_mem ch spec hne, rfl⟩ ?_
  rintro _ ⟨ij, hij, rfl⟩; have htop := top_bs_mem ch spec hij
  exact ((bsBestResponse_of_top ch pm spec htop).2 _ hij).trans
    (le_csSup ((Set.toFinite _).image _).bddAbove ⟨ij.2, htop, rfl⟩)
/-- Upper bound `pbrOdsbEE ≤ globalOptEE` for `0 < N_b` and nonempty `feasibleSet`. -/
theorem RelayChannel.pbrOdsbEE_le_globalOptEE (pm : PowerModel) (spec : OptimizationSpec K)
    {N_b : ℕ} (hNb : 0 < N_b) (hne : (ch.feasibleSet spec).Nonempty) :
    ch.pbrOdsbEE pm spec N_b ≤ ch.globalOptEE pm spec := by
  rw [RelayChannel.pbrOdsbEE_def]; refine csSup_le ⟨_, Fin.last N_b, by
    simpa [Optimization.uniformGridNode_last 0 _ hNb] using maxCorner_mem ch spec hne, rfl⟩ ?_
  rintro _ ⟨_, hi, rfl⟩
  exact ch.le_globalOptEE pm spec (relayBestResponse_of_top ch pm spec hi).1
/-- Upper bound `pbbOdsrEE ≤ globalOptEE` for `0 < N_r` and nonempty `feasibleSet`. -/
theorem RelayChannel.pbbOdsrEE_le_globalOptEE (pm : PowerModel) (spec : OptimizationSpec K)
    {N_r : ℕ} (hNr : 0 < N_r) (hne : (ch.feasibleSet spec).Nonempty) :
    ch.pbbOdsrEE pm spec N_r ≤ ch.globalOptEE pm spec := by
  rw [RelayChannel.pbbOdsrEE_def]; refine csSup_le ⟨_, Fin.last N_r, by
    simpa [Optimization.uniformGridNode_last 0 _ hNr] using maxCorner_mem ch spec hne, rfl⟩ ?_
  rintro _ ⟨_, hj, rfl⟩; exact ch.le_globalOptEE pm spec (bsBestResponse_of_top ch pm spec hj).1
/-- Upper bound `tdsGridEE ≤ globalOptEE` for `0 < N_b`, `0 < N_r`, and nonempty `feasibleSet`. -/
theorem RelayChannel.tdsGridEE_le_globalOptEE (pm : PowerModel) (spec : OptimizationSpec K)
    {N_b N_r : ℕ} (hNb : 0 < N_b) (hNr : 0 < N_r) (hne : (ch.feasibleSet spec).Nonempty) :
    ch.tdsGridEE pm spec N_b N_r ≤ ch.globalOptEE pm spec :=
  (ch.tdsGridEE_le_pbrOdsbEE pm spec hNb hNr hne).trans
    (ch.pbrOdsbEE_le_globalOptEE pm spec hNb hne)
private noncomputable def upperGridIndex (M x : ℝ) (N : ℕ) : Fin (N + 1) :=
  ⟨min N ⌈(N : ℝ) * x / M⌉₊, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
private lemma upperGridNode_bounds {M x : ℝ} (hM : 0 < M) (hx0 : 0 ≤ x) (hxM : x ≤ M)
    {N : ℕ} (hN : 0 < N) : let y := Optimization.uniformGridNode 0 M N (upperGridIndex M x N)
    x ≤ y ∧ y ≤ M ∧ y ≤ x + M / N := by
  dsimp only [upperGridIndex]; set k : ℕ := min N ⌈(N : ℝ) * x / M⌉₊
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hnode : Optimization.uniformGridNode 0 M N ⟨k, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ =
      (k : ℝ) * M / N := by rw [Optimization.uniformGridNode_def]; simp
  refine ⟨?_, (Optimization.uniformGridNode_mem_Icc hM.le hN _).2, ?_⟩
  · rw [hnode]; rcases le_total N ⌈(N : ℝ) * x / M⌉₊ with hle | hge
    · simp only [k, Nat.min_eq_left hle, mul_div_cancel_left₀ M hN_pos.ne']; exact hxM
    · have hk : (N : ℝ) * x / M ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans_eq (congrArg Nat.cast (Nat.min_eq_right hge).symm)
      rw [le_div_iff₀ hN_pos]; linarith [(div_le_iff₀ hM).mp hk]
  · rw [hnode, div_le_iff₀ hN_pos]
    have hk : (k : ℝ) ≤ (N : ℝ) * x / M + 1 := (Nat.cast_le.mpr (Nat.min_le_right _ _)).trans
      (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hN_pos.le hx0) hM.le)).le
    calc (k : ℝ) * M ≤ ((N : ℝ) * x / M + 1) * M := mul_le_mul_of_nonneg_right hk hM.le
      _ = (x + M / N) * N := by field_simp [hM.ne', hN_pos.ne']
private lemma tendsto_upperGridNode {M x : ℝ} (hM : 0 < M) (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    Tendsto (fun N ↦ Optimization.uniformGridNode 0 M N (upperGridIndex M x N)) atTop (𝓝 x) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))) : Tendsto (fun N : ℕ ↦ x + M / (N : ℝ)) _ _)
    ((eventually_ge_atTop 1).mono fun _ hN ↦ (upperGridNode_bounds hM hx0 hxM hN).1)
    ((eventually_ge_atTop 1).mono fun _ hN ↦ (upperGridNode_bounds hM hx0 hxM hN).2.2)
/-- **Convergence of 2-D Exhaustive Grid Search (`TDS`)**:
`tdsGridEE pm spec N N → globalOptEE`. -/
theorem RelayChannel.tendsto_tdsGridEE (pm : PowerModel) (spec : OptimizationSpec K)
    (hne : (ch.feasibleSet spec).Nonempty) :
    Tendsto (fun N ↦ ch.tdsGridEE pm spec N N) atTop (𝓝 (ch.globalOptEE pm spec)) := by
  obtain ⟨p, hp, hp_eq⟩ := ch.globalOptEE_attained pm spec hne; rw [ch.mem_feasibleSet_iff] at hp
  by_cases hzero : p.1 = 0 ∨ p.2 = 0
  · have hopt0 : ch.globalOptEE pm spec = 0 := by
      rw [← hp_eq]; rcases hzero with h | h <;> simp [h]
    rw [hopt0]; refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    exact (le_antisymm (hopt0 ▸ ch.tdsGridEE_le_globalOptEE pm spec hN hN hne)
      (ch.tdsGridEE_nonneg pm spec N N)).symm
  · push Not at hzero
    have hMb := (lt_of_le_of_ne hp.1 (Ne.symm hzero.1)).trans_le hp.2.1
    have hMr := (lt_of_le_of_ne hp.2.2.1 (Ne.symm hzero.2)).trans_le hp.2.2.2.1
    have hEE := hp_eq ▸ tendsto_energyEfficiency ch pm (tendsto_upperGridNode hMb hp.1 hp.2.1)
      (tendsto_upperGridNode hMr hp.2.2.1 hp.2.2.2.1) ((eventually_ge_atTop 1).mono fun _ hN ↦
        hp.1.trans (upperGridNode_bounds hMb hp.1 hp.2.1 hN).1)
      ((eventually_ge_atTop 1).mono fun _ hN ↦
        hp.2.2.1.trans (upperGridNode_bounds hMr hp.2.2.1 hp.2.2.2.1 hN).1) hp.1 hp.2.2.1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hEE tendsto_const_nhds
      ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
      ((eventually_ge_atTop 1).mono fun N hN ↦ ch.tdsGridEE_le_globalOptEE pm spec hN hN hne)
    have hb := upperGridNode_bounds hMb hp.1 hp.2.1 hN
    have hr := upperGridNode_bounds hMr hp.2.2.1 hp.2.2.2.1 hN
    exact ch.le_tdsGridEE pm spec _ _ ((ch.mem_feasibleSet_iff spec _).mpr ⟨hp.1.trans hb.1,
      hb.2.1, hp.2.2.1.trans hr.1, hr.2.1, fun k ↦
        (hp.2.2.2.2 k).trans (ch.userRate_mono_prod hp.1 hp.2.2.1 hb.1 hr.1)⟩)
/-- **Convergence of `PBR-ODSB`**: `pbrOdsbEE pm spec N → globalOptEE pm spec` as `N → ∞`. -/
theorem RelayChannel.tendsto_pbrOdsbEE (pm : PowerModel) (spec : OptimizationSpec K)
    (hne : (ch.feasibleSet spec).Nonempty) :
    Tendsto (fun N ↦ ch.pbrOdsbEE pm spec N) atTop (𝓝 (ch.globalOptEE pm spec)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (ch.tendsto_tdsGridEE pm spec hne) tendsto_const_nhds
    ((eventually_ge_atTop 1).mono fun _ hN ↦ ch.tdsGridEE_le_pbrOdsbEE pm spec hN hN hne)
    ((eventually_ge_atTop 1).mono fun _ hN ↦ ch.pbrOdsbEE_le_globalOptEE pm spec hN hne)
/-- **Convergence of `PBB-ODSR`**: `pbbOdsrEE pm spec N → globalOptEE pm spec` as `N → ∞`. -/
theorem RelayChannel.tendsto_pbbOdsrEE (pm : PowerModel) (spec : OptimizationSpec K)
    (hne : (ch.feasibleSet spec).Nonempty) :
    Tendsto (fun N ↦ ch.pbbOdsrEE pm spec N) atTop (𝓝 (ch.globalOptEE pm spec)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (ch.tendsto_tdsGridEE pm spec hne) tendsto_const_nhds
    ((eventually_ge_atTop 1).mono fun _ hN ↦ ch.tdsGridEE_le_pbbOdsrEE pm spec hN hN hne)
    ((eventually_ge_atTop 1).mono fun _ hN ↦ ch.pbbOdsrEE_le_globalOptEE pm spec hN hne)
end ExhaustiveAndPartialGridSearch

section AlternatingOptimization
variable {K N_r N_b : ℕ} (ch : RelayChannel K N_r N_b)
/-- Single outer step of alternating optimization (`AOP`). -/
noncomputable def RelayChannel.aopStep (pm : PowerModel) (spec : OptimizationSpec K)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  let p_r1 := ch.relayBestResponse pm spec p.1; (ch.bsBestResponse pm spec p_r1, p_r1)
theorem RelayChannel.aopStep_def (pm : PowerModel) (spec : OptimizationSpec K) (p : ℝ × ℝ) :
    ch.aopStep pm spec p = (ch.bsBestResponse pm spec (ch.relayBestResponse pm spec p.1),
      ch.relayBestResponse pm spec p.1) := by rfl
@[simp] theorem RelayChannel.aopStep_fst (pm : PowerModel) (spec : OptimizationSpec K)
    (p : ℝ × ℝ) : (ch.aopStep pm spec p).1 =
      ch.bsBestResponse pm spec (ch.relayBestResponse pm spec p.1) := by rfl
@[simp] theorem RelayChannel.aopStep_snd (pm : PowerModel) (spec : OptimizationSpec K)
    (p : ℝ × ℝ) : (ch.aopStep pm spec p).2 = ch.relayBestResponse pm spec p.1 := by rfl
/-- `n`-th iterate `(aopStep pm spec)^[n] p₀` of alternating optimization (`AOP`). -/
noncomputable def RelayChannel.aopIter (pm : PowerModel) (spec : OptimizationSpec K) (n : ℕ)
    (p₀ : ℝ × ℝ) : ℝ × ℝ := (ch.aopStep pm spec)^[n] p₀
theorem RelayChannel.aopIter_def (pm : PowerModel) (spec : OptimizationSpec K) (n : ℕ)
    (p₀ : ℝ × ℝ) : ch.aopIter pm spec n p₀ = (ch.aopStep pm spec)^[n] p₀ := by rfl
@[simp, grind =] theorem RelayChannel.aopIter_zero (pm : PowerModel) (spec : OptimizationSpec K)
    (p₀ : ℝ × ℝ) : ch.aopIter pm spec 0 p₀ = p₀ := by rfl
@[simp, grind =] theorem RelayChannel.aopIter_succ (pm : PowerModel) (spec : OptimizationSpec K)
    (n : ℕ) (p₀ : ℝ × ℝ) :
    ch.aopIter pm spec (n + 1) p₀ = ch.aopStep pm spec (ch.aopIter pm spec n p₀) :=
  Function.iterate_succ_apply' _ _ _
private lemma aopStep_bundle (pm : PowerModel) (spec : OptimizationSpec K) {p : ℝ × ℝ}
    (hp : p ∈ ch.feasibleSet spec) (hp1 : 0 < p.1) (hp2 : 0 < p.2) : let q := ch.aopStep pm spec p
    q ∈ ch.feasibleSet spec ∧ (0 < q.1 ∧ 0 < q.2) ∧
      (ch.energyEfficiency pm p.1 p.2 ≤ ch.energyEfficiency pm p.1 q.2 ∧
        ch.energyEfficiency pm p.1 q.2 ≤ ch.energyEfficiency pm q.1 q.2) ∧
      (q.2 ≠ p.2 → ch.energyEfficiency pm p.1 p.2 < ch.energyEfficiency pm p.1 q.2) ∧
      (q.1 ≠ p.1 → ch.energyEfficiency pm p.1 q.2 < ch.energyEfficiency pm q.1 q.2) := by
  rw [ch.mem_feasibleSet_iff] at hp
  obtain ⟨hpr, hfr⟩ := (ch.forall_userRate_ge_iff_relayMinPower_of_pos hp1 hp2.le
    spec.minUserRate_nonneg).mp hp.2.2.2.2
  have h1 := ch.relayBestResponse_mem_feasibleSet pm spec hp1 hp.2.1 hpr (hfr.trans hp.2.2.2.1)
  have hpr1_pos : 0 < ch.relayBestResponse pm spec p.1 := by
    rw [RelayChannel.relayBestResponse_def]; exact lt_min (hp2.trans_le hp.2.2.2.1)
      (lt_of_lt_of_le (ch.unconstrainedRelayMax_pos pm hp1) (le_max_right _ _))
  obtain ⟨hmr, hsr⟩ := ch.isMaxOn_energyEfficiency_relayBestResponse pm spec hp1 hpr
    (hfr.trans hp.2.2.2.1)
  rw [ch.mem_feasibleSet_iff] at h1; dsimp only at h1
  obtain ⟨hpb, hfb⟩ := (ch.forall_userRate_ge_iff_bsMinPower_of_pos hp1.le hpr1_pos
    spec.minUserRate_nonneg).mp h1.2.2.2.2
  have hpb1_pos : 0 < (ch.aopStep pm spec p).1 := by
    rw [RelayChannel.aopStep_fst, RelayChannel.bsBestResponse_def]
    exact lt_min (hp1.trans_le hp.2.1)
      (lt_of_lt_of_le (ch.unconstrainedBsMax_pos pm hpr1_pos) (le_max_right _ _))
  obtain ⟨hmb, hsb⟩ := ch.isMaxOn_energyEfficiency_bsBestResponse pm spec hpr1_pos hpb
    (hfb.trans hp.2.1)
  exact ⟨(ch.aopStep_def pm spec p).symm ▸ ch.bsBestResponse_mem_feasibleSet pm spec hpr1_pos
      h1.2.2.2.1 hpb (hfb.trans hp.2.1), ⟨hpb1_pos, hpr1_pos⟩,
    ⟨hmr ⟨⟨hp2.le, hp.2.2.2.1⟩, hp.2.2.2.2⟩, hmb ⟨⟨hp1.le, hp.2.1⟩, h1.2.2.2.2⟩⟩,
    fun hne ↦ hsr p.2 ⟨⟨hp2.le, hp.2.2.2.1⟩, hp.2.2.2.2⟩ hne.symm,
    fun hne ↦ hsb p.1 ⟨⟨hp1.le, hp.2.1⟩, h1.2.2.2.2⟩ hne.symm⟩
private lemma aopIter_bundle (pm : PowerModel) (spec : OptimizationSpec K) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ ch.feasibleSet spec) (hp₀1 : 0 < p₀.1) (hp₀2 : 0 < p₀.2) (l : ℕ) :
    ch.aopIter pm spec l p₀ ∈ ch.feasibleSet spec ∧
      0 < (ch.aopIter pm spec l p₀).1 ∧ 0 < (ch.aopIter pm spec l p₀).2 := by
  induction l with
  | zero => exact ⟨hp₀, hp₀1, hp₀2⟩
  | succ l ih =>
    rw [RelayChannel.aopIter_succ]; have hb := aopStep_bundle ch pm spec ih.1 ih.2.1 ih.2.2
    exact ⟨hb.1, hb.2.1⟩
/-- Strict positivity of both transmit powers along every `AOP` iterate. -/
theorem RelayChannel.aopIter_pos (pm : PowerModel) (spec : OptimizationSpec K) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ ch.feasibleSet spec) (hp₀1 : 0 < p₀.1) (hp₀2 : 0 < p₀.2) (l : ℕ) :
    0 < (ch.aopIter pm spec l p₀).1 ∧ 0 < (ch.aopIter pm spec l p₀).2 :=
  (aopIter_bundle ch pm spec hp₀ hp₀1 hp₀2 l).2
/-- Feasibility invariance of every `AOP` iterate inside `feasibleSet spec`. -/
theorem RelayChannel.aopIter_mem_feasibleSet (pm : PowerModel) (spec : OptimizationSpec K)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ ch.feasibleSet spec) (hp₀1 : 0 < p₀.1) (hp₀2 : 0 < p₀.2)
    (l : ℕ) : ch.aopIter pm spec l p₀ ∈ ch.feasibleSet spec :=
  (aopIter_bundle ch pm spec hp₀ hp₀1 hp₀2 l).1
/-- Coordinatewise nondecrease of energy efficiency across both half-steps of `aopStep`. -/
theorem RelayChannel.aopStep_ee_le (pm : PowerModel) (spec : OptimizationSpec K) {p : ℝ × ℝ}
    (hp : p ∈ ch.feasibleSet spec) (hp1 : 0 < p.1) (hp2 : 0 < p.2) :
    ch.energyEfficiency pm p.1 p.2 ≤ ch.energyEfficiency pm p.1 (ch.aopStep pm spec p).2 ∧
      ch.energyEfficiency pm p.1 (ch.aopStep pm spec p).2 ≤
        ch.energyEfficiency pm (ch.aopStep pm spec p).1 (ch.aopStep pm spec p).2 :=
  (aopStep_bundle ch pm spec hp hp1 hp2).2.2.1
/-- Strict energy-efficiency ascent across any non-stationary `aopStep`. -/
theorem RelayChannel.aopStep_ee_lt_of_ne (pm : PowerModel) (spec : OptimizationSpec K) {p : ℝ × ℝ}
    (hp : p ∈ ch.feasibleSet spec) (hp1 : 0 < p.1) (hp2 : 0 < p.2)
    (hne : ch.aopStep pm spec p ≠ p) : ch.energyEfficiency pm p.1 p.2 <
      ch.energyEfficiency pm (ch.aopStep pm spec p).1 (ch.aopStep pm spec p).2 := by
  have hb := aopStep_bundle ch pm spec hp hp1 hp2
  by_cases hr : (ch.aopStep pm spec p).2 = p.2
  · exact hb.2.2.1.1.trans_lt (hb.2.2.2.2 fun hb_eq ↦ hne (Prod.ext hb_eq hr))
  · exact (hb.2.2.2.1 hr).trans_le hb.2.2.1.2
/-- Monotonicity of energy efficiency along the `AOP` iterate sequence. -/
theorem RelayChannel.aopIter_ee_mono (pm : PowerModel) (spec : OptimizationSpec K) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ ch.feasibleSet spec) (hp₀1 : 0 < p₀.1) (hp₀2 : 0 < p₀.2) :
    Monotone fun l ↦
      ch.energyEfficiency pm (ch.aopIter pm spec l p₀).1 (ch.aopIter pm spec l p₀).2 :=
  monotone_nat_of_le_succ fun l ↦ by
    have h := ch.aopStep_ee_le pm spec (ch.aopIter_mem_feasibleSet pm spec hp₀ hp₀1 hp₀2 l)
      (ch.aopIter_pos pm spec hp₀ hp₀1 hp₀2 l).1 (ch.aopIter_pos pm spec hp₀ hp₀1 hp₀2 l).2
    simpa only [RelayChannel.aopIter_succ] using h.1.trans h.2
/-- Global upper bound on energy efficiency along every `AOP` iterate. -/
theorem RelayChannel.aopIter_ee_le_globalOptEE (pm : PowerModel) (spec : OptimizationSpec K)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ ch.feasibleSet spec) (hp₀1 : 0 < p₀.1) (hp₀2 : 0 < p₀.2)
    (l : ℕ) : ch.energyEfficiency pm (ch.aopIter pm spec l p₀).1 (ch.aopIter pm spec l p₀).2 ≤
      ch.globalOptEE pm spec :=
  ch.le_globalOptEE pm spec (ch.aopIter_mem_feasibleSet pm spec hp₀ hp₀1 hp₀2 l)
/-- **Finite Termination of `AOP`**: consecutive EE increments vanish below `ε`. -/
theorem RelayChannel.aopIter_finite_termination (pm : PowerModel) (spec : OptimizationSpec K)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ ch.feasibleSet spec) (hp₀1 : 0 < p₀.1) (hp₀2 : 0 < p₀.2) :
    ∀ ε > 0, ∃ l : ℕ, |ch.energyEfficiency pm (ch.aopIter pm spec (l + 1) p₀).1
        (ch.aopIter pm spec (l + 1) p₀).2 - ch.energyEfficiency pm (ch.aopIter pm spec l p₀).1
          (ch.aopIter pm spec l p₀).2| ≤ ε := fun ε hε ↦ by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (tendsto_atTop_ciSup
    (ch.aopIter_ee_mono pm spec hp₀ hp₀1 hp₀2) ⟨ch.globalOptEE pm spec, by
      rintro _ ⟨l, rfl⟩; exact ch.aopIter_ee_le_globalOptEE pm spec hp₀ hp₀1 hp₀2 l⟩).cauchySeq
    ε hε
  exact ⟨N, (hN (N + 1) (Nat.le_succ N) N le_rfl).le⟩
private lemma isMaxOn_Icc_of_Ioc_le {g : ℝ → ℝ} {l u x_opt E : ℝ}
    (hcont : ContinuousOn g (Set.Icc l u)) (hlu : l ≤ u) (hx : x_opt ∈ Set.Icc l u)
    (hgx : g x_opt = E) (hIoc : ∀ y ∈ Set.Ioc l u, g y ≤ E) : IsMaxOn g (Set.Icc l u) x_opt := by
  intro y hy; change g y ≤ g x_opt; rw [hgx]; rcases hy.1.eq_or_lt with hyl | hlt
  · rcases hlu.eq_or_lt with _ | hlu_lt
    · rw [show y = x_opt by linarith [hx.1, hx.2, hy.1, hy.2], hgx]
    · have hIoc_n : Set.Ioc l u ∈ 𝓝[>] l :=
        Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds hlu_lt))
      rw [← hyl]
      exact le_of_tendsto ((hcont.continuousWithinAt (Set.left_mem_Icc.mpr hlu)).tendsto.mono_left
        (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr
          (Filter.mem_of_superset hIoc_n Set.Ioc_subset_Icc_self))))
        (Filter.eventually_of_mem hIoc_n hIoc)
  · exact hIoc y ⟨hlt, hy.2⟩
private lemma isMaxOn_Icc_of_slice_tendsto (g : ℝ → ℝ → ℝ) (minP : ℝ → ℝ) {a : ℕ → ℝ}
    {a_lim y_lim U E_star : ℝ}
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (ha_pos : ∀ m, 0 < a m) (ha_lim : 0 < a_lim) (ha_t : Tendsto a atTop (𝓝 a_lim))
    (hmin_t : Tendsto (fun m ↦ minP (a m)) atTop (𝓝 (minP a_lim))) (hmin0 : 0 ≤ minP a_lim)
    (hy_mem : y_lim ∈ Set.Icc (minP a_lim) U) (hgy : g a_lim y_lim = E_star)
    (hmax : ∀ᶠ m in atTop, ∀ y ∈ Set.Icc (minP (a m)) U, g (a m) y ≤ E_star) :
    IsMaxOn (fun y ↦ g a_lim y) (Set.Icc (minP a_lim) U) y_lim := by
  refine isMaxOn_Icc_of_Ioc_le (hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hx ↦ ⟨ha_lim.le, hmin0.trans hx.1⟩) (hy_mem.1.trans hy_mem.2) hy_mem hgy fun y hy ↦ ?_
  have hy0 : 0 ≤ y := hmin0.trans hy.1.le
  have ht : Tendsto (fun m ↦ g (a m) y) atTop (𝓝 (g a_lim y)) := (hg_cont.continuousWithinAt
    (show (a_lim, y) ∈ Ici 0 ×ˢ Ici 0 from ⟨ha_lim.le, hy0⟩)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ha_t.prodMk_nhds tendsto_const_nhds,
      Eventually.of_forall fun m ↦ ⟨(ha_pos m).le, hy0⟩⟩)
  refine le_of_tendsto ht ?_
  filter_upwards [hmax, hmin_t.eventually (Iio_mem_nhds hy.1)] with m hm hlt
  exact hm y ⟨hlt.le, hy.2⟩
private lemma isMaxOn_relay_slice_of_tendsto (pm : PowerModel) (spec : OptimizationSpec K)
    {a : ℕ → ℝ} {a_lim p_lim2 E_star : ℝ} (ha_pos : ∀ m, 0 < a m) (ha_lim_pos : 0 < a_lim)
    (ha_tendsto : Tendsto a atTop (𝓝 a_lim)) (hp_lim_mem : (a_lim, p_lim2) ∈ ch.feasibleSet spec)
    (hp_lim_EE : ch.energyEfficiency pm a_lim p_lim2 = E_star)
    (hbound : ∀ m, ch.energyEfficiency pm (a m) (ch.relayBestResponse pm spec (a m)) ≤ E_star) :
    IsMaxOn (fun P_r ↦ ch.energyEfficiency pm a_lim P_r)
      {P_r ∈ Set.Icc 0 spec.maxRelayPower | ∀ k, spec.minUserRate k ≤ ch.userRate a_lim P_r}
      p_lim2 := by
  rw [ch.mem_feasibleSet_iff] at hp_lim_mem; dsimp only at hp_lim_mem
  obtain ⟨hpole, hmin⟩ := (ch.forall_userRate_ge_iff_relayMinPower_of_pos ha_lim_pos
    hp_lim_mem.2.2.1 spec.minUserRate_nonneg).mp hp_lim_mem.2.2.2.2
  rw [ch.qos_relaySet_eq_Icc ha_lim_pos spec.maxRelayPower spec.minUserRate_nonneg hpole]
  have hpole_rat := (ch.bsPole_iff ha_lim_pos.le spec.minUserRate).mp hpole
  have hmin_t : Tendsto (fun m ↦ ch.relayMinPower (a m) spec.minUserRate) atTop
      (𝓝 (ch.relayMinPower a_lim spec.minUserRate)) := by
    rw [ch.relayMinPower_eq_rational ha_lim_pos.le]
    refine (((continuous_const.mul (continuous_id.add continuous_const)).continuousAt.div
      (continuous_id.sub continuous_const).continuousAt
      (sub_ne_zero.mpr hpole_rat.ne')).tendsto.comp ha_tendsto).congr'
      (Eventually.of_forall fun m ↦ (ch.relayMinPower_eq_rational (ha_pos m).le _).symm)
  refine isMaxOn_Icc_of_slice_tendsto (fun x y ↦ ch.energyEfficiency pm x y)
    (fun x ↦ ch.relayMinPower x spec.minUserRate) (ch.continuousOn_energyEfficiency pm) ha_pos
    ha_lim_pos ha_tendsto hmin_t (ch.relayMinPower_nonneg spec.minUserRate_nonneg hpole)
    ⟨hmin, hp_lim_mem.2.2.2.1⟩ hp_lim_EE ?_
  filter_upwards [ha_tendsto.eventually (Ioi_mem_nhds hpole_rat)] with m hm_pole y hy
  have hm_p := (ch.bsPole_iff (ha_pos m).le spec.minUserRate).mpr hm_pole
  exact ((ch.isMaxOn_energyEfficiency_relayBestResponse pm spec (ha_pos m) hm_p
    (hy.1.trans hy.2)).1 (by rw [ch.qos_relaySet_eq_Icc (ha_pos m) spec.maxRelayPower
      spec.minUserRate_nonneg hm_p]; exact hy)).trans (hbound m)
private lemma isMaxOn_bs_slice_of_tendsto (pm : PowerModel) (spec : OptimizationSpec K)
    {b : ℕ → ℝ} {b_lim p_lim1 E_star : ℝ} (hb_pos : ∀ m, 0 < b m) (hb_lim_pos : 0 < b_lim)
    (hb_tendsto : Tendsto b atTop (𝓝 b_lim)) (hp_lim_mem : (p_lim1, b_lim) ∈ ch.feasibleSet spec)
    (hp_lim_EE : ch.energyEfficiency pm p_lim1 b_lim = E_star)
    (hbound : ∀ m, ch.energyEfficiency pm (ch.bsBestResponse pm spec (b m)) (b m) ≤ E_star) :
    IsMaxOn (fun P_b ↦ ch.energyEfficiency pm P_b b_lim)
      {P_b ∈ Set.Icc 0 spec.maxBsPower | ∀ k, spec.minUserRate k ≤ ch.userRate P_b b_lim}
      p_lim1 := by
  rw [ch.mem_feasibleSet_iff] at hp_lim_mem; dsimp only at hp_lim_mem
  obtain ⟨hpole, hmin⟩ := (ch.forall_userRate_ge_iff_bsMinPower_of_pos hp_lim_mem.1
    hb_lim_pos spec.minUserRate_nonneg).mp hp_lim_mem.2.2.2.2
  rw [ch.qos_bsSet_eq_Icc hb_lim_pos spec.maxBsPower spec.minUserRate_nonneg hpole]
  have hmin_c : ContinuousAt (fun x ↦ ch.bsMinPower x spec.minUserRate) b_lim := by
    simp_rw [funext (fun x ↦ ch.bsMinPower_def x spec.minUserRate)]
    exact (continuous_const.mul (continuous_id.add continuous_const)).continuousAt.div
      (continuous_id.sub continuous_const).continuousAt (sub_ne_zero.mpr hpole.ne')
  refine isMaxOn_Icc_of_slice_tendsto (fun x y ↦ ch.energyEfficiency pm y x)
    (fun x ↦ ch.bsMinPower x spec.minUserRate) ((ch.continuousOn_energyEfficiency pm).comp
      (continuous_snd.prodMk continuous_fst).continuousOn fun _ hx ↦ ⟨hx.2, hx.1⟩) hb_pos
    hb_lim_pos hb_tendsto (hmin_c.tendsto.comp hb_tendsto)
    (ch.bsMinPower_nonneg spec.minUserRate_nonneg hpole) ⟨hmin, hp_lim_mem.2.1⟩ hp_lim_EE ?_
  filter_upwards [hb_tendsto.eventually (Ioi_mem_nhds hpole)] with m hm_p y hy
  exact ((ch.isMaxOn_energyEfficiency_bsBestResponse pm spec (hb_pos m) hm_p
    (hy.1.trans hy.2)).1 (by rw [ch.qos_bsSet_eq_Icc (hb_pos m) spec.maxBsPower
      spec.minUserRate_nonneg hm_p]; exact hy)).trans (hbound m)
/-- **Cluster-Point Coordinatewise Optimality of `AOP`**: any feasible strictly positive
initialization has a convergent subsequence whose limit maximizes `η_EE` separately along both
the relay-power and BS-power slices. -/
theorem RelayChannel.aopIter_cluster_coordinatewise_optimal (pm : PowerModel)
    (spec : OptimizationSpec K) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ ch.feasibleSet spec)
    (hp₀1 : 0 < p₀.1) (hp₀2 : 0 < p₀.2) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p_lim ∈ ch.feasibleSet spec,
      Tendsto (fun m ↦ ch.aopIter pm spec (φ m) p₀) atTop (𝓝 p_lim) ∧
      IsMaxOn (fun P_r ↦ ch.energyEfficiency pm p_lim.1 P_r)
        {P_r ∈ Set.Icc 0 spec.maxRelayPower | ∀ k, spec.minUserRate k ≤ ch.userRate p_lim.1 P_r}
        p_lim.2 ∧
      IsMaxOn (fun P_b ↦ ch.energyEfficiency pm P_b p_lim.2)
        {P_b ∈ Set.Icc 0 spec.maxBsPower | ∀ k, spec.minUserRate k ≤ ch.userRate P_b p_lim.2}
        p_lim.1 := by
  let x := fun l ↦ ch.aopIter pm spec l p₀
  have hx_mem := fun l ↦ ch.aopIter_mem_feasibleSet pm spec hp₀ hp₀1 hp₀2 l
  have hx_pos := fun l ↦ ch.aopIter_pos pm spec hp₀ hp₀1 hp₀2 l
  obtain ⟨p_lim, hp_lim, φ, hφ_mono, hφ_lim⟩ := (ch.isCompact_feasibleSet spec).tendsto_subseq
    hx_mem
  let E : ℕ → ℝ := fun l ↦ ch.energyEfficiency pm (x l).1 (x l).2
  have hE_bdd : BddAbove (Set.range E) := ⟨ch.globalOptEE pm spec,
    by rintro _ ⟨l, rfl⟩; exact ch.aopIter_ee_le_globalOptEE pm spec hp₀ hp₀1 hp₀2 l⟩
  let E_star : ℝ := ⨆ l, E l
  have hE_lim := tendsto_atTop_ciSup (ch.aopIter_ee_mono pm spec hp₀ hp₀1 hp₀2) hE_bdd
  have hp_nn : 0 ≤ p_lim.1 ∧ 0 ≤ p_lim.2 := by
    have h := hp_lim; rw [ch.mem_feasibleSet_iff] at h; exact ⟨h.1, h.2.2.1⟩
  have hp_EE : ch.energyEfficiency pm p_lim.1 p_lim.2 = E_star := tendsto_nhds_unique
    (tendsto_energyEfficiency ch pm ((continuous_fst.tendsto p_lim).comp hφ_lim)
      ((continuous_snd.tendsto p_lim).comp hφ_lim)
      (Eventually.of_forall fun m ↦ (hx_pos (φ m)).1.le)
      (Eventually.of_forall fun m ↦ (hx_pos (φ m)).2.le) hp_nn.1 hp_nn.2)
    (hE_lim.comp hφ_mono.tendsto_atTop)
  have hp_EE_pos : 0 < ch.energyEfficiency pm p_lim.1 p_lim.2 := by
    rw [hp_EE]; exact lt_of_lt_of_le (ch.energyEfficiency_pos pm hp₀1 hp₀2) (le_ciSup hE_bdd 0)
  have hp_pos1 : 0 < p_lim.1 := lt_of_le_of_ne hp_nn.1 fun h0 ↦ by simp [← h0] at hp_EE_pos
  have hp_pos2 : 0 < p_lim.2 := lt_of_le_of_ne hp_nn.2 fun h0 ↦ by simp [← h0] at hp_EE_pos
  have hmid : ∀ m, E m ≤ ch.energyEfficiency pm (x m).1 (ch.relayBestResponse pm spec (x m).1) ∧
      ch.energyEfficiency pm (x m).1 (ch.relayBestResponse pm spec (x m).1) ≤ E (m + 1) := by
    intro m; have h := ch.aopStep_ee_le pm spec (hx_mem m) (hx_pos m).1 (hx_pos m).2
    rw [RelayChannel.aopStep_snd] at h
    simpa only [E, x, RelayChannel.aopIter_succ, RelayChannel.aopStep_def] using h
  have hmax_r := isMaxOn_relay_slice_of_tendsto ch pm spec (fun m ↦ (hx_pos (φ m)).1) hp_pos1
    ((continuous_fst.tendsto p_lim).comp hφ_lim) hp_lim hp_EE fun m ↦
    (hmid (φ m)).2.trans (le_ciSup hE_bdd (φ m + 1))
  let b' : ℕ → ℝ := fun m ↦ ch.relayBestResponse pm spec (x (φ m)).1
  have hb'_eq : ∀ m, b' m = (x (φ m + 1)).2 := fun m ↦ by
    dsimp only [b', x]; rw [RelayChannel.aopIter_succ, RelayChannel.aopStep_snd]
  have hb'_tend : Tendsto b' atTop (𝓝 p_lim.2) := by
    have hm := hp_lim; rw [ch.mem_feasibleSet_iff] at hm
    obtain ⟨hpole, hmin⟩ := (ch.forall_userRate_ge_iff_relayMinPower_of_pos hp_pos1
      hp_nn.2 spec.minUserRate_nonneg).mp hm.2.2.2.2
    have huniq := (ch.isMaxOn_energyEfficiency_relayBestResponse pm spec hp_pos1 hpole
      (hmin.trans hm.2.2.2.1)).2
    have hp_eq : p_lim.2 = ch.relayBestResponse pm spec p_lim.1 := by_contra fun hne ↦
      (huniq p_lim.2 ⟨⟨hp_nn.2, hm.2.2.2.1⟩, hm.2.2.2.2⟩ hne).not_ge
        (hmax_r (ch.relayBestResponse_mem_slice pm spec hp_pos1 hpole (hmin.trans hm.2.2.2.1)))
    by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    obtain ⟨ψ, hψ_m, hψ_d⟩ :=
      Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.mpr hfreq)
    have hIcc : ∀ k, b' (ψ k) ∈ Set.Icc 0 spec.maxRelayPower := fun k ↦ by
      rw [hb'_eq]; have h := hx_mem (φ (ψ k) + 1); rw [ch.mem_feasibleSet_iff] at h
      exact ⟨h.2.2.1, h.2.2.2.1⟩
    obtain ⟨b_t, hb_t, χ, hχ_m, hχ_l⟩ := isCompact_Icc.tendsto_subseq hIcc
    let idx := fun k ↦ φ (ψ (χ k))
    have hidx : StrictMono idx := hφ_mono.comp (hψ_m.comp hχ_m)
    have ha_s : Tendsto (fun k ↦ (x (idx k)).1) atTop (𝓝 p_lim.1) :=
      ((continuous_fst.tendsto p_lim).comp hφ_lim).comp (hψ_m.comp hχ_m).tendsto_atTop
    have hf := (ch.isCompact_feasibleSet spec).isClosed.mem_of_tendsto (ha_s.prodMk_nhds hχ_l)
      (Eventually.of_forall fun k ↦
        (relayBestResponse_of_top ch pm spec (top_relay_mem ch spec (hx_mem (idx k)))).1)
    have hE_s := tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hE_lim.comp hidx.tendsto_atTop) tendsto_const_nhds
      (Eventually.of_forall fun k ↦ (hmid (idx k)).1)
      (Eventually.of_forall fun k ↦ (hmid (idx k)).2.trans (le_ciSup hE_bdd _))
    have hE_c := tendsto_energyEfficiency ch pm ha_s hχ_l
      (Eventually.of_forall fun k ↦ (hx_pos (idx k)).1.le)
      (Eventually.of_forall fun k ↦ (hIcc (χ k)).1) hp_pos1.le hb_t.1
    have hb_eq : b_t = p_lim.2 := by
      rw [hp_eq]; by_contra hne; rw [ch.mem_feasibleSet_iff] at hf
      have hlt := huniq b_t ⟨hb_t, hf.2.2.2.2⟩ hne
      have hEt := tendsto_nhds_unique hE_c hE_s
      linarith [show ch.energyEfficiency pm p_lim.1 (ch.relayBestResponse pm spec p_lim.1) =
        E_star by rw [← hp_eq, hp_EE]]
    obtain ⟨k, hk⟩ := ((hb_eq ▸ hχ_l).eventually (Metric.ball_mem_nhds p_lim.2 hε)).exists
    exact absurd hk (not_lt_of_ge (hψ_d (χ k)))
  have hmax_b := isMaxOn_bs_slice_of_tendsto ch pm spec
    (fun m ↦ by rw [hb'_eq]; exact (hx_pos (φ m + 1)).2) hp_pos2 hb'_tend hp_lim hp_EE
    fun m ↦ (show ch.energyEfficiency pm (ch.bsBestResponse pm spec (b' m)) (b' m) = E (φ m + 1)
      from by dsimp only [E, x, b']; rw [RelayChannel.aopIter_succ, RelayChannel.aopStep_def]) ▸
        le_ciSup hE_bdd (φ m + 1)
  exact ⟨φ, hφ_mono, p_lim, hp_lim, hφ_lim, hmax_r, hmax_b⟩
end AlternatingOptimization

section PowerModesAndSampleSummary
/-- Six downlink power-allocation modes compared for EE and SE tradeoffs. -/
inductive PowerAllocMode | maxBS | minBS | maxRelay | minRelay | aop | tds deriving DecidableEq
/-- Predicate characterizing when a feasible pair `(P_b, P_r)` realizes a power-allocation
mode. -/
def RelayChannel.IsModePoint {K N_r N_b : ℕ} (ch : RelayChannel K N_r N_b) (pm : PowerModel)
    (spec : OptimizationSpec K) (mode : PowerAllocMode) (p : ℝ × ℝ) : Prop :=
  p ∈ ch.feasibleSet spec ∧ match mode with
    | .maxBS => p.1 = spec.maxBsPower ∧ p.2 = ch.relayBestResponse pm spec spec.maxBsPower
    | .minBS => p.1 = ch.bsMinPower p.2 spec.minUserRate ∧ p.2 = ch.relayBestResponse pm spec p.1
    | .maxRelay => p.2 = spec.maxRelayPower ∧ p.1 = ch.bsBestResponse pm spec spec.maxRelayPower
    | .minRelay => p.2 = ch.relayMinPower p.1 spec.minUserRate ∧
        p.1 = ch.bsBestResponse pm spec p.2
    | .aop => ch.aopStep pm spec p = p
    | .tds => IsMaxOn (fun q ↦ ch.energyEfficiency pm q.1 q.2) (ch.feasibleSet spec) p
theorem RelayChannel.isModePoint_def {K N_r N_b : ℕ} (ch : RelayChannel K N_r N_b)
    (pm : PowerModel) (spec : OptimizationSpec K) (mode : PowerAllocMode) (p : ℝ × ℝ) :
    ch.IsModePoint pm spec mode p ↔ p ∈ ch.feasibleSet spec ∧ match mode with
      | .maxBS => p.1 = spec.maxBsPower ∧ p.2 = ch.relayBestResponse pm spec spec.maxBsPower
      | .minBS => p.1 = ch.bsMinPower p.2 spec.minUserRate ∧
          p.2 = ch.relayBestResponse pm spec p.1
      | .maxRelay => p.2 = spec.maxRelayPower ∧ p.1 = ch.bsBestResponse pm spec spec.maxRelayPower
      | .minRelay => p.2 = ch.relayMinPower p.1 spec.minUserRate ∧
          p.1 = ch.bsBestResponse pm spec p.2
      | .aop => ch.aopStep pm spec p = p
      | .tds => IsMaxOn (fun q ↦ ch.energyEfficiency pm q.1 q.2) (ch.feasibleSet spec) p :=
  Iff.rfl
/-- A feasible pair realizes the `tds` mode iff its energy efficiency equals `globalOptEE`. -/
@[simp] theorem RelayChannel.isModePoint_tds_iff {K N_r N_b : ℕ} (ch : RelayChannel K N_r N_b)
    (pm : PowerModel) (spec : OptimizationSpec K) (p : ℝ × ℝ) : ch.IsModePoint pm spec .tds p ↔
      p ∈ ch.feasibleSet spec ∧ ch.energyEfficiency pm p.1 p.2 = ch.globalOptEE pm spec := by
  rw [RelayChannel.isModePoint_def]
  refine and_congr_right fun hp ↦ ⟨fun hmax ↦ ?_, fun he q hq ↦ ?_⟩
  · obtain ⟨p_star, hp_star, hp_eq⟩ := ch.globalOptEE_attained pm spec ⟨p, hp⟩
    exact le_antisymm (ch.le_globalOptEE pm spec hp) (hp_eq ▸ hmax hp_star)
  · change ch.energyEfficiency pm q.1 q.2 ≤ ch.energyEfficiency pm p.1 p.2
    rw [he]; exact ch.le_globalOptEE pm spec hq
variable {K N_r N_b : ℕ} (ch : RelayChannel K N_r N_b)
/-- Increasing BS transmit power to `P_{b,max}` (`Max BS`) never decreases spectral efficiency. -/
theorem RelayChannel.maxBs_spectralEfficiency_ge (spec : OptimizationSpec K) {p : ℝ × ℝ}
    (hp : p ∈ ch.feasibleSet spec) :
    ch.spectralEfficiency p.1 p.2 ≤ ch.spectralEfficiency spec.maxBsPower p.2 := by
  rw [ch.mem_feasibleSet_iff] at hp; rcases hp.2.2.1.eq_or_lt with h0 | hpos
  · simp [RelayChannel.spectralEfficiency_def, ← h0]
  · exact (ch.strictMono_spectralEfficiency_bs hpos).monotoneOn hp.1 spec.maxBsPower_nonneg hp.2.1
/-- Increasing relay transmit power to `P_{r,max}` (`Max relay`) never decreases SE. -/
theorem RelayChannel.maxRelay_spectralEfficiency_ge (spec : OptimizationSpec K) {p : ℝ × ℝ}
    (hp : p ∈ ch.feasibleSet spec) :
    ch.spectralEfficiency p.1 p.2 ≤ ch.spectralEfficiency p.1 spec.maxRelayPower := by
  rw [ch.mem_feasibleSet_iff] at hp; rcases hp.1.eq_or_lt with h0 | hpos
  · simp [RelayChannel.spectralEfficiency_def, ← h0]
  · exact (ch.strictMono_spectralEfficiency_relay hpos).monotoneOn hp.2.2.1
      spec.maxRelayPower_nonneg hp.2.2.2.1
/-- **EE–SE Tradeoff of Maximum-Relay Allocation**: when
`relayBestResponse pm spec P_b < P_{r,max}`, `P_r = P_{r,max}` raises SE and lowers EE. -/
theorem RelayChannel.maxPower_ee_se_tradeoff (pm : PowerModel) (spec : OptimizationSpec K)
    {P_b : ℝ} (hPb : 0 < P_b) (hfeas : (P_b, spec.maxRelayPower) ∈ ch.feasibleSet spec)
    (hlt : ch.relayBestResponse pm spec P_b < spec.maxRelayPower) :
    ch.spectralEfficiency P_b (ch.relayBestResponse pm spec P_b) <
        ch.spectralEfficiency P_b spec.maxRelayPower ∧
      ch.energyEfficiency pm P_b spec.maxRelayPower <
        ch.energyEfficiency pm P_b (ch.relayBestResponse pm spec P_b) := by
  rw [ch.mem_feasibleSet_iff] at hfeas; dsimp only at hfeas
  obtain ⟨hpole, hmin⟩ := (ch.forall_userRate_ge_iff_relayMinPower_of_pos hPb
    spec.maxRelayPower_nonneg spec.minUserRate_nonneg).mp hfeas.2.2.2.2
  have hmem := ch.relayBestResponse_mem_slice pm spec hPb hpole (hmin.trans hfeas.2.2.2.1)
  have hst := (ch.isMaxOn_energyEfficiency_relayBestResponse pm spec hPb hpole
    (hmin.trans hfeas.2.2.2.1)).2
  exact ⟨ch.strictMono_spectralEfficiency_relay hPb hmem.1.1 spec.maxRelayPower_nonneg hlt,
    hst spec.maxRelayPower ⟨⟨spec.maxRelayPower_nonneg, le_rfl⟩, hfeas.2.2.2.2⟩ hlt.ne'⟩
/-- **End-to-End Sample Max-Power Suboptimality & EE–SE Tradeoff**: on `sampleRelayChannel`,
`(10, 8)` and `(5, 4)` are feasible, `SE(5, 4) < SE(10, 8)`, and `EE(10, 8) < EE(5, 4) ≤ opt`. -/
theorem sample_maxPower_suboptimal :
    ((10 : ℝ), (8 : ℝ)) ∈ sampleRelayChannel.feasibleSet sampleOptimizationSpec ∧
      ((5 : ℝ), (4 : ℝ)) ∈ sampleRelayChannel.feasibleSet sampleOptimizationSpec ∧
      sampleRelayChannel.spectralEfficiency 5 4 < sampleRelayChannel.spectralEfficiency 10 8 ∧
      sampleRelayChannel.energyEfficiency samplePowerModel 10 8 <
        sampleRelayChannel.energyEfficiency samplePowerModel 5 4 ∧
      sampleRelayChannel.energyEfficiency samplePowerModel 10 8 <
        sampleRelayChannel.globalOptEE samplePowerModel sampleOptimizationSpec := by
  have h54 := nonempty_feasibleSet_sample.1
  have h108 : ((10 : ℝ), (8 : ℝ)) ∈ sampleRelayChannel.feasibleSet sampleOptimizationSpec := by
    simpa only [sampleOptimizationSpec_maxBsPower, sampleOptimizationSpec_maxRelayPower] using
      (sampleRelayChannel.feasibleSet_nonempty_iff_maxCorner _).mp ⟨(5, 4), h54⟩
  have hse := (sampleRelayChannel.strictMono_spectralEfficiency_bs (P_r := 4) (by norm_num)
    (by norm_num : (5 : ℝ) ∈ Ici 0) (by norm_num : (10 : ℝ) ∈ Ici 0) (by norm_num)).trans
    (sampleRelayChannel.strictMono_spectralEfficiency_relay (P_b := 10) (by norm_num)
      (by norm_num : (4 : ℝ) ∈ Ici 0) (by norm_num : (8 : ℝ) ∈ Ici 0) (by norm_num))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrate : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → sampleRelayChannel.sumRate a b = (1 / Real.log 2) *
      Real.log ((a + 4 / 15) * (b + 1 / 12) / (1 / 12 * a + 4 / 15 * b + 1 / 45)) := by
    intro a b ha hb; rw [sampleRelayChannel.sumRate_eq_mul_log ha hb]; simp only [Nat.cast_ofNat]
    rw [sampleRelayChannel_bandwidth, sampleRelayChannel_bsTraceConst,
      sampleRelayChannel_relayTraceConst, sampleRelayChannel_relayNoiseVar,
      sampleRelayChannel_userNoiseVar, show (2 : ℝ) * 1 / (2 * Real.log 2) = 1 / Real.log 2 by
        field_simp [hlog2.ne']]; norm_num
  have hee : sampleRelayChannel.energyEfficiency samplePowerModel 10 8 <
      sampleRelayChannel.energyEfficiency samplePowerModel 5 4 := by
    simp only [RelayChannel.energyEfficiency_def, PowerModel.totalPower_def,
      samplePowerModel_ampEffBS, samplePowerModel_ampEffRelay, samplePowerModel_systemPower,
      hrate 10 8 (by norm_num) (by norm_num), hrate 5 4 (by norm_num) (by norm_num)]
    norm_num only
    have hpow : (4 : ℝ) * Real.log (7469 / 269) < 5 * Real.log (3871 / 271) := by
      rw [show (4 : ℝ) * Real.log (7469 / 269) = Real.log ((7469 / 269 : ℝ) ^ (4 : ℕ)) by
          rw [Real.log_pow]; norm_num,
        show (5 : ℝ) * Real.log (3871 / 271) = Real.log ((3871 / 271 : ℝ) ^ (5 : ℕ)) by
          rw [Real.log_pow]; norm_num]
      exact Real.log_lt_log (by positivity) (by norm_num)
    have h54 : (9871 / 1000 : ℝ) * 5 * Real.log (3871 / 271) <
        (12571 / 1000 : ℝ) * 4 * Real.log (3871 / 271) :=
      mul_lt_mul_of_pos_right (by norm_num) (Real.log_pos (by norm_num))
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_lt_mul_of_pos_left ((div_lt_div_iff₀ (by norm_num) (by norm_num)).mpr
      (by nlinarith)) (one_div_pos.mpr hlog2)
  exact ⟨h108, h54, hse, hee, hee.trans_le (sampleRelayChannel.le_globalOptEE _ _ h54)⟩
/-- **End-to-End Sample AOP & Grid Search Summary** on `(sampleRelayChannel, samplePowerModel,
sampleOptimizationSpec)` combining `AOP` properties and grid search convergence. -/
theorem sample_aop_and_grid_summary :
    (∀ l : ℕ, sampleRelayChannel.aopIter samplePowerModel sampleOptimizationSpec l (5, 4) ∈
        sampleRelayChannel.feasibleSet sampleOptimizationSpec ∧
      0 < (sampleRelayChannel.aopIter samplePowerModel sampleOptimizationSpec l (5, 4)).1 ∧
      0 < (sampleRelayChannel.aopIter samplePowerModel sampleOptimizationSpec l (5, 4)).2) ∧
    Monotone (fun l ↦ sampleRelayChannel.energyEfficiency samplePowerModel
      (sampleRelayChannel.aopIter samplePowerModel sampleOptimizationSpec l (5, 4)).1
      (sampleRelayChannel.aopIter samplePowerModel sampleOptimizationSpec l (5, 4)).2) ∧
    (∀ ε > 0, ∃ l : ℕ, |sampleRelayChannel.energyEfficiency samplePowerModel
        (sampleRelayChannel.aopIter samplePowerModel sampleOptimizationSpec (l + 1) (5, 4)).1
        (sampleRelayChannel.aopIter samplePowerModel sampleOptimizationSpec (l + 1) (5, 4)).2 -
      sampleRelayChannel.energyEfficiency samplePowerModel
        (sampleRelayChannel.aopIter samplePowerModel sampleOptimizationSpec l (5, 4)).1
        (sampleRelayChannel.aopIter samplePowerModel sampleOptimizationSpec l (5, 4)).2| ≤ ε) ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p_lim ∈ sampleRelayChannel.feasibleSet sampleOptimizationSpec,
      Tendsto (fun m ↦ sampleRelayChannel.aopIter samplePowerModel sampleOptimizationSpec
        (φ m) (5, 4)) atTop (𝓝 p_lim) ∧
      IsMaxOn (fun P_r ↦ sampleRelayChannel.energyEfficiency samplePowerModel p_lim.1 P_r)
        {P_r ∈ Set.Icc 0 sampleOptimizationSpec.maxRelayPower |
          ∀ k, sampleOptimizationSpec.minUserRate k ≤ sampleRelayChannel.userRate p_lim.1 P_r}
        p_lim.2 ∧
      IsMaxOn (fun P_b ↦ sampleRelayChannel.energyEfficiency samplePowerModel P_b p_lim.2)
        {P_b ∈ Set.Icc 0 sampleOptimizationSpec.maxBsPower |
          ∀ k, sampleOptimizationSpec.minUserRate k ≤ sampleRelayChannel.userRate P_b p_lim.2}
        p_lim.1) ∧
    (∀ N_b N_r : ℕ, 0 < N_b → 0 < N_r →
      sampleRelayChannel.tdsGridEE samplePowerModel sampleOptimizationSpec N_b N_r ≤
        sampleRelayChannel.pbrOdsbEE samplePowerModel sampleOptimizationSpec N_b ∧
      sampleRelayChannel.tdsGridEE samplePowerModel sampleOptimizationSpec N_b N_r ≤
        sampleRelayChannel.pbbOdsrEE samplePowerModel sampleOptimizationSpec N_r ∧
      sampleRelayChannel.pbrOdsbEE samplePowerModel sampleOptimizationSpec N_b ≤
        sampleRelayChannel.globalOptEE samplePowerModel sampleOptimizationSpec ∧
      sampleRelayChannel.pbbOdsrEE samplePowerModel sampleOptimizationSpec N_r ≤
        sampleRelayChannel.globalOptEE samplePowerModel sampleOptimizationSpec) ∧
    Tendsto (fun N ↦ sampleRelayChannel.tdsGridEE samplePowerModel sampleOptimizationSpec N N)
      atTop (𝓝 (sampleRelayChannel.globalOptEE samplePowerModel sampleOptimizationSpec)) ∧
    Tendsto (fun N ↦ sampleRelayChannel.pbrOdsbEE samplePowerModel sampleOptimizationSpec N)
      atTop (𝓝 (sampleRelayChannel.globalOptEE samplePowerModel sampleOptimizationSpec)) ∧
    Tendsto (fun N ↦ sampleRelayChannel.pbbOdsrEE samplePowerModel sampleOptimizationSpec N)
      atTop (𝓝 (sampleRelayChannel.globalOptEE samplePowerModel sampleOptimizationSpec)) := by
  have h54 := nonempty_feasibleSet_sample.1
  have hne : (sampleRelayChannel.feasibleSet sampleOptimizationSpec).Nonempty := ⟨(5, 4), h54⟩
  have hm := sampleRelayChannel.aopIter_mem_feasibleSet samplePowerModel _ h54 (by norm_num)
    (by norm_num)
  have hp := sampleRelayChannel.aopIter_pos samplePowerModel _ h54 (by norm_num) (by norm_num)
  exact ⟨fun l ↦ ⟨hm l, (hp l).1, (hp l).2⟩,
    sampleRelayChannel.aopIter_ee_mono samplePowerModel _ h54 (by norm_num) (by norm_num),
    sampleRelayChannel.aopIter_finite_termination samplePowerModel _ h54 (by norm_num)
      (by norm_num),
    sampleRelayChannel.aopIter_cluster_coordinatewise_optimal samplePowerModel _ h54 (by norm_num)
      (by norm_num),
    fun _ _ hNb hNr ↦ ⟨sampleRelayChannel.tdsGridEE_le_pbrOdsbEE _ _ hNb hNr hne,
      sampleRelayChannel.tdsGridEE_le_pbbOdsrEE _ _ hNb hNr hne,
      sampleRelayChannel.pbrOdsbEE_le_globalOptEE _ _ hNb hne,
      sampleRelayChannel.pbbOdsrEE_le_globalOptEE _ _ hNr hne⟩,
    sampleRelayChannel.tendsto_tdsGridEE _ _ hne, sampleRelayChannel.tendsto_pbrOdsbEE _ _ hne,
    sampleRelayChannel.tendsto_pbbOdsrEE _ _ hne⟩
end PowerModesAndSampleSummary
end Papers.arxiv_2112_10496
