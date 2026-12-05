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

public import Papers.arxiv_2112_10496.PowerAndEnergyEfficiency
public import Papers.arxiv_2112_10496.QosBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinate Best-Response Operators, Power Bisection Algorithm (PBA), and Stopping Erratum

Formalization of the exact coordinate best-response maps, geometric bracket expansion and
derivative-sign bisection of Algorithm 1 (PBA), convergence guarantees for relay and BS power
subproblems, and a counterexample to the paper's bracket-EE stopping test in Section IV of
Mohammad Koolivand, Mohammad Hossein Bahonar, and Mohammad Sadegh Fazel, *Improving Energy
Efficiency of Massive MIMO Relay Systems using Power Bisection Allocation for Cell-Edge Users*
(`arXiv:2112.10496v1`), verified under standard Lean axioms.

## Main declarations

- `RelayChannel.unconstrainedRelayMax`, `RelayChannel.relayBestResponse`,
  `RelayChannel.relayBestResponse_mem_slice`, `RelayChannel.relayBestResponse_mem_feasibleSet`,
  `RelayChannel.isMaxOn_energyEfficiency_relayBestResponse`: exact relay coordinate best response.
- `RelayChannel.unconstrainedBsMax`, `RelayChannel.bsBestResponse`,
  `RelayChannel.bsBestResponse_mem_slice`, `RelayChannel.bsBestResponse_mem_feasibleSet`,
  `RelayChannel.isMaxOn_energyEfficiency_bsBestResponse`: exact BS coordinate best response.
- `pbaExpandStep`, `pbaExpandIter`, `pbaExpandIter_terminates`,
  `pbaExpandIter_bracket_invariants`, `pbaApprox`, `pbaApprox_sub_le`, `tendsto_pbaApprox`,
  `RelayChannel.pbaRelayApprox`, `RelayChannel.tendsto_pbaRelayApprox`,
  `RelayChannel.pbaBsApprox`, `RelayChannel.tendsto_pbaBsApprox`: Algorithm 1 (PBA) and
  convergence.
- `pbaPaperStopCond`, `paperPbaStop_premature_termination_of_params`,
  `paperPbaStop_premature_termination`: Algorithm 1 bracket-EE stopping counterexample.

## Source correspondence & errata

Anchored to `bare_conf.tex` (`arXiv:2112.10496v1`, Section IV,
Algorithm 1 lines 295–332, lines 341–378). Lines 319–329 terminate bisection whenever
`|η_EE^(2) - η_EE^(1)| ≤ ε`; because `η_EE` is unimodal rather than injective across a
stationary maximizer, an expansion bracket with `η_EE(l) = η_EE(r)` exits before any bisection
step at an arbitrary suboptimal midpoint.
-/

public section
namespace Papers.arxiv_2112_10496
open Filter Set
open scoped Topology

section BestResponseOperators
variable {K N_r N_b : ℕ} (ch : RelayChannel K N_r N_b)

/-- Unconstrained global maximizer `P_r^*(P_b) > 0` of `P_r ↦ η_EE(P_b, P_r)` for `P_b > 0`,
and `0` for `P_b ≤ 0`. -/
noncomputable def RelayChannel.unconstrainedRelayMax (pm : PowerModel) (P_b : ℝ) : ℝ := by
  classical exact if h : 0 < P_b then
    Classical.choose (ch.existsUnique_unconstrainedMax_relay pm h).exists else 0

theorem RelayChannel.unconstrainedRelayMax_def (pm : PowerModel) (P_b : ℝ) :
    ch.unconstrainedRelayMax pm P_b = by
      classical exact if h : 0 < P_b then
        Classical.choose (ch.existsUnique_unconstrainedMax_relay pm h).exists else 0 := by rfl

private lemma unconstrainedRelayMax_spec (pm : PowerModel) {P_b : ℝ} (hPb : 0 < P_b) :
    0 < ch.unconstrainedRelayMax pm P_b ∧
      ch.relayEeDerivNum pm P_b (ch.unconstrainedRelayMax pm P_b) = 0 := by
  classical rw [RelayChannel.unconstrainedRelayMax_def]; simp only [hPb, ↓reduceDIte]
  exact Classical.choose_spec (ch.existsUnique_unconstrainedMax_relay pm hPb).exists

theorem RelayChannel.unconstrainedRelayMax_pos (pm : PowerModel) {P_b : ℝ} (hPb : 0 < P_b) :
    0 < ch.unconstrainedRelayMax pm P_b := (unconstrainedRelayMax_spec ch pm hPb).1

theorem RelayChannel.relayEeDerivNum_unconstrainedRelayMax (pm : PowerModel) {P_b : ℝ}
    (hPb : 0 < P_b) : ch.relayEeDerivNum pm P_b (ch.unconstrainedRelayMax pm P_b) = 0 :=
  (unconstrainedRelayMax_spec ch pm hPb).2

theorem RelayChannel.unconstrainedRelayMax_eq_of_zero (pm : PowerModel) {P_b : ℝ}
    (hPb : P_b ≤ 0) : ch.unconstrainedRelayMax pm P_b = 0 := by
  classical rw [RelayChannel.unconstrainedRelayMax_def]
  simp only [not_lt.mpr hPb, ↓reduceDIte]

@[simp] theorem RelayChannel.unconstrainedRelayMax_zero (pm : PowerModel) :
    ch.unconstrainedRelayMax pm 0 = 0 := ch.unconstrainedRelayMax_eq_of_zero pm le_rfl

/-- Exact relay coordinate best response maximizing `P_r ↦ η_EE(P_b, P_r)` over the feasible
relay slice for fixed `P_b`. -/
noncomputable def RelayChannel.relayBestResponse (pm : PowerModel) (spec : OptimizationSpec K)
    (P_b : ℝ) : ℝ :=
  min spec.maxRelayPower
    (max (ch.relayMinPower P_b spec.minUserRate) (ch.unconstrainedRelayMax pm P_b))

theorem RelayChannel.relayBestResponse_def (pm : PowerModel) (spec : OptimizationSpec K)
    (P_b : ℝ) : ch.relayBestResponse pm spec P_b = min spec.maxRelayPower
      (max (ch.relayMinPower P_b spec.minUserRate) (ch.unconstrainedRelayMax pm P_b)) := by rfl

private lemma relayBestResponse_bundle (pm : PowerModel) (spec : OptimizationSpec K) {P_b : ℝ}
    (hPb : 0 < P_b)
    (hpole : ch.maxSinrThreshold spec.minUserRate * ch.relayNoiseVar < ch.bsPowerNorm P_b ^ 2)
    (hfeas : ch.relayMinPower P_b spec.minUserRate ≤ spec.maxRelayPower) :
    let S := {P_r ∈ Set.Icc 0 spec.maxRelayPower | ∀ k, spec.minUserRate k ≤ ch.userRate P_b P_r}
    ch.relayBestResponse pm spec P_b ∈ S ∧
      IsMaxOn (fun P_r ↦ ch.energyEfficiency pm P_b P_r) S (ch.relayBestResponse pm spec P_b) ∧
      ∀ P_r ∈ S, P_r ≠ ch.relayBestResponse pm spec P_b → ch.energyEfficiency pm P_b P_r <
        ch.energyEfficiency pm P_b (ch.relayBestResponse pm spec P_b) := by
  have hclamp := ch.isMaxOn_energyEfficiency_relay_Icc_clamp pm hPb
    (ch.unconstrainedRelayMax_pos pm hPb) (ch.relayEeDerivNum_unconstrainedRelayMax pm hPb)
    (ch.relayMinPower_nonneg spec.minUserRate_nonneg hpole) hfeas
  have hS := ch.qos_relaySet_eq_Icc hPb spec.maxRelayPower spec.minUserRate_nonneg hpole
  dsimp only at hclamp ⊢; rw [← RelayChannel.relayBestResponse_def] at hclamp; rw [hS]
  exact ⟨hclamp.1, hclamp.2.1, hclamp.2.2.1⟩

theorem RelayChannel.relayBestResponse_mem_slice (pm : PowerModel) (spec : OptimizationSpec K)
    {P_b : ℝ} (hPb : 0 < P_b)
    (hpole : ch.maxSinrThreshold spec.minUserRate * ch.relayNoiseVar < ch.bsPowerNorm P_b ^ 2)
    (hfeas : ch.relayMinPower P_b spec.minUserRate ≤ spec.maxRelayPower) :
    ch.relayBestResponse pm spec P_b ∈
      {P_r ∈ Set.Icc 0 spec.maxRelayPower | ∀ k, spec.minUserRate k ≤ ch.userRate P_b P_r} :=
  (relayBestResponse_bundle ch pm spec hPb hpole hfeas).1

theorem RelayChannel.relayBestResponse_mem_feasibleSet (pm : PowerModel)
    (spec : OptimizationSpec K) {P_b : ℝ} (hPb : 0 < P_b) (hPbmax : P_b ≤ spec.maxBsPower)
    (hpole : ch.maxSinrThreshold spec.minUserRate * ch.relayNoiseVar < ch.bsPowerNorm P_b ^ 2)
    (hfeas : ch.relayMinPower P_b spec.minUserRate ≤ spec.maxRelayPower) :
    (P_b, ch.relayBestResponse pm spec P_b) ∈ ch.feasibleSet spec := by
  have hmem := ch.relayBestResponse_mem_slice pm spec hPb hpole hfeas
  rw [ch.mem_feasibleSet_iff]; exact ⟨hPb.le, hPbmax, hmem.1.1, hmem.1.2, hmem.2⟩

theorem RelayChannel.isMaxOn_energyEfficiency_relayBestResponse (pm : PowerModel)
    (spec : OptimizationSpec K) {P_b : ℝ} (hPb : 0 < P_b)
    (hpole : ch.maxSinrThreshold spec.minUserRate * ch.relayNoiseVar < ch.bsPowerNorm P_b ^ 2)
    (hfeas : ch.relayMinPower P_b spec.minUserRate ≤ spec.maxRelayPower) :
    IsMaxOn (fun P_r ↦ ch.energyEfficiency pm P_b P_r)
        {P_r ∈ Set.Icc 0 spec.maxRelayPower | ∀ k, spec.minUserRate k ≤ ch.userRate P_b P_r}
        (ch.relayBestResponse pm spec P_b) ∧
      ∀ P_r ∈ {P_r ∈ Set.Icc 0 spec.maxRelayPower |
          ∀ k, spec.minUserRate k ≤ ch.userRate P_b P_r},
        P_r ≠ ch.relayBestResponse pm spec P_b → ch.energyEfficiency pm P_b P_r <
          ch.energyEfficiency pm P_b (ch.relayBestResponse pm spec P_b) :=
  (relayBestResponse_bundle ch pm spec hPb hpole hfeas).2

/-- Unconstrained global maximizer `P_b^*(P_r) > 0` of `P_b ↦ η_EE(P_b, P_r)` for `P_r > 0`,
and `0` for `P_r ≤ 0`. -/
noncomputable def RelayChannel.unconstrainedBsMax (pm : PowerModel) (P_r : ℝ) : ℝ := by
  classical exact if h : 0 < P_r then
    Classical.choose (ch.existsUnique_unconstrainedMax_bs pm h).exists else 0

theorem RelayChannel.unconstrainedBsMax_def (pm : PowerModel) (P_r : ℝ) :
    ch.unconstrainedBsMax pm P_r = by
      classical exact if h : 0 < P_r then
        Classical.choose (ch.existsUnique_unconstrainedMax_bs pm h).exists else 0 := by rfl

private lemma unconstrainedBsMax_spec (pm : PowerModel) {P_r : ℝ} (hPr : 0 < P_r) :
    0 < ch.unconstrainedBsMax pm P_r ∧
      ch.bsEeDerivNum pm (ch.unconstrainedBsMax pm P_r) P_r = 0 := by
  classical rw [RelayChannel.unconstrainedBsMax_def]; simp only [hPr, ↓reduceDIte]
  exact Classical.choose_spec (ch.existsUnique_unconstrainedMax_bs pm hPr).exists

theorem RelayChannel.unconstrainedBsMax_pos (pm : PowerModel) {P_r : ℝ} (hPr : 0 < P_r) :
    0 < ch.unconstrainedBsMax pm P_r := (unconstrainedBsMax_spec ch pm hPr).1

theorem RelayChannel.bsEeDerivNum_unconstrainedBsMax (pm : PowerModel) {P_r : ℝ}
    (hPr : 0 < P_r) : ch.bsEeDerivNum pm (ch.unconstrainedBsMax pm P_r) P_r = 0 :=
  (unconstrainedBsMax_spec ch pm hPr).2

theorem RelayChannel.unconstrainedBsMax_eq_of_zero (pm : PowerModel) {P_r : ℝ}
    (hPr : P_r ≤ 0) : ch.unconstrainedBsMax pm P_r = 0 := by
  classical rw [RelayChannel.unconstrainedBsMax_def]
  simp only [not_lt.mpr hPr, ↓reduceDIte]

@[simp] theorem RelayChannel.unconstrainedBsMax_zero (pm : PowerModel) :
    ch.unconstrainedBsMax pm 0 = 0 := ch.unconstrainedBsMax_eq_of_zero pm le_rfl

/-- Exact BS coordinate best response maximizing `P_b ↦ η_EE(P_b, P_r)` over the feasible BS
slice for fixed `P_r`. -/
noncomputable def RelayChannel.bsBestResponse (pm : PowerModel) (spec : OptimizationSpec K)
    (P_r : ℝ) : ℝ :=
  min spec.maxBsPower
    (max (ch.bsMinPower P_r spec.minUserRate) (ch.unconstrainedBsMax pm P_r))

theorem RelayChannel.bsBestResponse_def (pm : PowerModel) (spec : OptimizationSpec K)
    (P_r : ℝ) : ch.bsBestResponse pm spec P_r = min spec.maxBsPower
      (max (ch.bsMinPower P_r spec.minUserRate) (ch.unconstrainedBsMax pm P_r)) := by rfl

private lemma bsBestResponse_bundle (pm : PowerModel) (spec : OptimizationSpec K) {P_r : ℝ}
    (hPr : 0 < P_r)
    (hpole : ch.maxSinrThreshold spec.minUserRate * ch.relayTraceConst * ch.userNoiseVar < P_r)
    (hfeas : ch.bsMinPower P_r spec.minUserRate ≤ spec.maxBsPower) :
    let S := {P_b ∈ Set.Icc 0 spec.maxBsPower | ∀ k, spec.minUserRate k ≤ ch.userRate P_b P_r}
    ch.bsBestResponse pm spec P_r ∈ S ∧
      IsMaxOn (fun P_b ↦ ch.energyEfficiency pm P_b P_r) S (ch.bsBestResponse pm spec P_r) ∧
      ∀ P_b ∈ S, P_b ≠ ch.bsBestResponse pm spec P_r → ch.energyEfficiency pm P_b P_r <
        ch.energyEfficiency pm (ch.bsBestResponse pm spec P_r) P_r := by
  have hclamp := ch.isMaxOn_energyEfficiency_bs_Icc_clamp pm hPr
    (ch.unconstrainedBsMax_pos pm hPr) (ch.bsEeDerivNum_unconstrainedBsMax pm hPr)
    (ch.bsMinPower_nonneg spec.minUserRate_nonneg hpole) hfeas
  have hS := ch.qos_bsSet_eq_Icc hPr spec.maxBsPower spec.minUserRate_nonneg hpole
  dsimp only at hclamp ⊢; rw [← RelayChannel.bsBestResponse_def] at hclamp; rw [hS]
  exact ⟨hclamp.1, hclamp.2.1, hclamp.2.2.1⟩

theorem RelayChannel.bsBestResponse_mem_slice (pm : PowerModel) (spec : OptimizationSpec K)
    {P_r : ℝ} (hPr : 0 < P_r)
    (hpole : ch.maxSinrThreshold spec.minUserRate * ch.relayTraceConst * ch.userNoiseVar < P_r)
    (hfeas : ch.bsMinPower P_r spec.minUserRate ≤ spec.maxBsPower) :
    ch.bsBestResponse pm spec P_r ∈
      {P_b ∈ Set.Icc 0 spec.maxBsPower | ∀ k, spec.minUserRate k ≤ ch.userRate P_b P_r} :=
  (bsBestResponse_bundle ch pm spec hPr hpole hfeas).1

theorem RelayChannel.bsBestResponse_mem_feasibleSet (pm : PowerModel)
    (spec : OptimizationSpec K) {P_r : ℝ} (hPr : 0 < P_r) (hPrmax : P_r ≤ spec.maxRelayPower)
    (hpole : ch.maxSinrThreshold spec.minUserRate * ch.relayTraceConst * ch.userNoiseVar < P_r)
    (hfeas : ch.bsMinPower P_r spec.minUserRate ≤ spec.maxBsPower) :
    (ch.bsBestResponse pm spec P_r, P_r) ∈ ch.feasibleSet spec := by
  have hmem := ch.bsBestResponse_mem_slice pm spec hPr hpole hfeas
  rw [ch.mem_feasibleSet_iff]; exact ⟨hmem.1.1, hmem.1.2, hPr.le, hPrmax, hmem.2⟩

theorem RelayChannel.isMaxOn_energyEfficiency_bsBestResponse (pm : PowerModel)
    (spec : OptimizationSpec K) {P_r : ℝ} (hPr : 0 < P_r)
    (hpole : ch.maxSinrThreshold spec.minUserRate * ch.relayTraceConst * ch.userNoiseVar < P_r)
    (hfeas : ch.bsMinPower P_r spec.minUserRate ≤ spec.maxBsPower) :
    IsMaxOn (fun P_b ↦ ch.energyEfficiency pm P_b P_r)
        {P_b ∈ Set.Icc 0 spec.maxBsPower | ∀ k, spec.minUserRate k ≤ ch.userRate P_b P_r}
        (ch.bsBestResponse pm spec P_r) ∧
      ∀ P_b ∈ {P_b ∈ Set.Icc 0 spec.maxBsPower | ∀ k, spec.minUserRate k ≤ ch.userRate P_b P_r},
        P_b ≠ ch.bsBestResponse pm spec P_r → ch.energyEfficiency pm P_b P_r <
          ch.energyEfficiency pm (ch.bsBestResponse pm spec P_r) P_r :=
  (bsBestResponse_bundle ch pm spec hPr hpole hfeas).2

theorem RelayChannel.strictAntiOn_energyEfficiency_relay_Ici (pm : PowerModel) {P_b : ℝ}
    (hPb : 0 < P_b) : StrictAntiOn (fun P_r ↦ ch.energyEfficiency pm P_b P_r)
      (Set.Ici (ch.unconstrainedRelayMax pm P_b)) := by
  have hxstar := ch.unconstrainedRelayMax_pos pm hPb
  have hzero := ch.relayEeDerivNum_unconstrainedRelayMax pm hPb
  refine strictAntiOn_of_deriv_neg (convex_Ici _) ?_ fun x hx ↦ ?_
  · exact (ch.continuousOn_energyEfficiency pm).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun x hx' ↦ ⟨hPb.le, hxstar.le.trans hx'⟩
  · rw [interior_Ici] at hx; have hx0 : 0 < x := hxstar.trans hx
    rw [(ch.hasDerivAt_energyEfficiency_relay pm hPb hx0).deriv]
    exact div_neg_of_neg_of_pos
      (hzero ▸ ch.strictAntiOn_relayEeDerivNum pm hPb hxstar.le hx0.le hx)
      (sq_pos_of_pos (pm.totalPower_pos K N_r N_b hPb.le hx0.le))
end BestResponseOperators

section PowerBisectionAlgorithm
/-- Single Phase-1 geometric bracket-expansion step of Algorithm 1 (PBA): advances
`(P^(2), P^(1))` to `(P^(1), min(κ P^(1), u))` while `0 < ψ P^(1)` and `P^(1) < u`, otherwise
stays fixed. -/
noncomputable def pbaExpandStep (ψ : ℝ → ℝ) (κ u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := by
  classical exact if 0 < ψ p.2 ∧ p.2 < u then (p.2, min (κ * p.2) u) else p
theorem pbaExpandStep_def (ψ : ℝ → ℝ) (κ u : ℝ) (p : ℝ × ℝ) : pbaExpandStep ψ κ u p = by
    classical exact if 0 < ψ p.2 ∧ p.2 < u then (p.2, min (κ * p.2) u) else p := by rfl

/-- `n`-step iterate of Phase-1 geometric bracket expansion starting from `(l, l)`. -/
noncomputable def pbaExpandIter (ψ : ℝ → ℝ) (κ u : ℝ) (n : ℕ) (l : ℝ) : ℝ × ℝ :=
  (pbaExpandStep ψ κ u)^[n] (l, l)
theorem pbaExpandIter_def (ψ : ℝ → ℝ) (κ u : ℝ) (n : ℕ) (l : ℝ) :
    pbaExpandIter ψ κ u n l = (pbaExpandStep ψ κ u)^[n] (l, l) := by rfl
@[simp, grind =] theorem pbaExpandIter_zero (ψ : ℝ → ℝ) (κ u l : ℝ) :
    pbaExpandIter ψ κ u 0 l = (l, l) := by rfl
@[simp, grind =] theorem pbaExpandIter_succ (ψ : ℝ → ℝ) (κ u : ℝ) (n : ℕ) (l : ℝ) :
    pbaExpandIter ψ κ u (n + 1) l = pbaExpandStep ψ κ u (pbaExpandIter ψ κ u n l) :=
  Function.iterate_succ_apply' _ _ _

private lemma pbaExpandIter_stable_of_stop (ψ : ℝ → ℝ) (κ u l : ℝ) {N : ℕ}
    (hstop : ¬ (0 < ψ (pbaExpandIter ψ κ u N l).2 ∧ (pbaExpandIter ψ κ u N l).2 < u)) :
    ∀ m ≥ N, pbaExpandIter ψ κ u m l = pbaExpandIter ψ κ u N l := by
  classical intro m hm; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, pbaExpandIter_succ, ih (Nat.le_add_right N k), pbaExpandStep_def]
    simp only [hstop, ↓reduceIte]

/-- Finite termination and stabilization of Phase-1 geometric bracket expansion for `κ > 1` and
`0 < l ≤ u`. -/
theorem pbaExpandIter_terminates (ψ : ℝ → ℝ) {κ l u : ℝ} (hκ : 1 < κ) (hl : 0 < l)
    (_hlu : l ≤ u) : ∃ N : ℕ,
      ¬ (0 < ψ (pbaExpandIter ψ κ u N l).2 ∧ (pbaExpandIter ψ κ u N l).2 < u) ∧
        ∀ m ≥ N, pbaExpandIter ψ κ u m l = pbaExpandIter ψ κ u N l := by
  classical
  suffices hstop : ∃ N : ℕ,
      ¬ (0 < ψ (pbaExpandIter ψ κ u N l).2 ∧ (pbaExpandIter ψ κ u N l).2 < u) by
    obtain ⟨N, hN⟩ := hstop; exact ⟨N, hN, pbaExpandIter_stable_of_stop ψ κ u l hN⟩
  by_contra hnever; push Not at hnever
  have hgeom : ∀ n : ℕ, (pbaExpandIter ψ κ u n l).2 = κ ^ n * l := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pbaExpandIter_succ, pbaExpandStep_def, ite_eq_left_iff.mpr fun h ↦ absurd (hnever n) h]
      have hlt : min (κ * (pbaExpandIter ψ κ u n l).2) u < u := by
        have hsucc := (hnever (n + 1)).2
        rwa [pbaExpandIter_succ, pbaExpandStep_def,
          ite_eq_left_iff.mpr fun h ↦ absurd (hnever n) h] at hsucc
      rw [min_eq_left (lt_of_not_ge fun hge ↦ by simp [min_eq_right hge] at hlt).le,
        ih, pow_succ', mul_assoc]
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hκ).eventually_gt_atTop (u / l)).exists
  have hlt := (hnever N).2; rw [hgeom N] at hlt; exact not_lt_of_gt ((div_lt_iff₀ hl).mp hN) hlt

theorem pbaExpandIter_stabilized_unique (ψ : ℝ → ℝ) (κ u l : ℝ) {N₁ N₂ : ℕ}
    (h₁ : ¬ (0 < ψ (pbaExpandIter ψ κ u N₁ l).2 ∧ (pbaExpandIter ψ κ u N₁ l).2 < u))
    (h₂ : ¬ (0 < ψ (pbaExpandIter ψ κ u N₂ l).2 ∧ (pbaExpandIter ψ κ u N₂ l).2 < u)) :
    pbaExpandIter ψ κ u N₁ l = pbaExpandIter ψ κ u N₂ l :=
  (pbaExpandIter_stable_of_stop ψ κ u l h₁ (max N₁ N₂) (le_max_left _ _)).symm.trans
    (pbaExpandIter_stable_of_stop ψ κ u l h₂ (max N₁ N₂) (le_max_right _ _))

private lemma pbaExpandIter_step_invariants {ψ : ℝ → ℝ} {κ l u : ℝ} (hκ : 1 < κ) (hl : 0 < l)
    (hlu : l < u) (hψl : 0 < ψ l) (n : ℕ) : let p := pbaExpandIter ψ κ u n l
    l ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ u ∧ 0 < ψ p.1 ∧ (n = 0 ∨ p.1 < p.2) := by
  classical induction n with
  | zero => exact ⟨le_rfl, le_rfl, hlu.le, hψl, Or.inl rfl⟩
  | succ n ih =>
    dsimp only at ih ⊢; rw [pbaExpandIter_succ, pbaExpandStep_def]
    split_ifs with hcond
    · refine ⟨ih.1.trans ih.2.1, le_min (le_mul_of_one_le_left
        (hl.le.trans (ih.1.trans ih.2.1)) hκ.le) hcond.2.le, min_le_right _ _, hcond.1,
        Or.inr (lt_min (lt_mul_of_one_lt_left (lt_of_lt_of_le hl (ih.1.trans ih.2.1)) hκ)
          hcond.2)⟩
    · have hne0 : n ≠ 0 := by rintro rfl; exact hcond (by simpa using And.intro hψl hlu)
      exact ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, Or.inr (ih.2.2.2.2.resolve_left hne0)⟩

/-- Bracket invariants upon termination of Phase-1 expansion when `0 < ψ l` and `l < u`. -/
theorem pbaExpandIter_bracket_invariants {ψ : ℝ → ℝ} {κ l u : ℝ} (hκ : 1 < κ) (hl : 0 < l)
    (hlu : l < u) (hψl : 0 < ψ l) {N : ℕ}
    (hstop : ¬ (0 < ψ (pbaExpandIter ψ κ u N l).2 ∧ (pbaExpandIter ψ κ u N l).2 < u)) :
    let p := pbaExpandIter ψ κ u N l
    l ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ u ∧ 0 < ψ p.1 ∧ (ψ p.2 ≤ 0 ∨ p.2 = u) := by
  have hinv := pbaExpandIter_step_invariants hκ hl hlu hψl N; dsimp only at hinv ⊢
  have hne0 : N ≠ 0 := by rintro rfl; exact hstop (by simpa using And.intro hψl hlu)
  rw [not_and_or, not_lt, not_lt] at hstop
  exact ⟨hinv.1, hinv.2.2.2.2.resolve_left hne0, hinv.2.2.1, hinv.2.2.2.1,
    hstop.imp id fun hu ↦ le_antisymm hinv.2.2.1 hu⟩

/-- Canonical stabilized Phase-1 bracket `(P^(2), P^(1))` produced by `pbaExpandIter`. -/
noncomputable def pbaBracket (ψ : ℝ → ℝ) (κ l u : ℝ) : ℝ × ℝ := by
  classical exact if h : 0 < l ∧ l ≤ u ∧ 1 < κ then
    pbaExpandIter ψ κ u (Classical.choose (pbaExpandIter_terminates ψ h.2.2 h.1 h.2.1)) l
  else (l, l)
theorem pbaBracket_def (ψ : ℝ → ℝ) (κ l u : ℝ) : pbaBracket ψ κ l u = by
    classical exact if h : 0 < l ∧ l ≤ u ∧ 1 < κ then
      pbaExpandIter ψ κ u (Classical.choose (pbaExpandIter_terminates ψ h.2.2 h.1 h.2.1)) l
    else (l, l) := by rfl

private lemma pbaBracket_invariants {ψ : ℝ → ℝ} {κ l u : ℝ} (hκ : 1 < κ) (hl : 0 < l)
    (hlu : l < u) (hψl : 0 < ψ l) : let p := pbaBracket ψ κ l u
    l ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ u ∧ 0 < ψ p.1 ∧ (ψ p.2 ≤ 0 ∨ p.2 = u) := by
  classical rw [pbaBracket_def]; split_ifs with h
  · exact pbaExpandIter_bracket_invariants hκ hl hlu hψl
      (Classical.choose_spec (pbaExpandIter_terminates ψ h.2.2 h.1 h.2.1)).1
  · exact absurd ⟨hl, hlu.le, hκ⟩ h

/-- Full two-phase Algorithm 1 (PBA) iterate after `n` Phase-2 derivative-sign bisection steps. -/
noncomputable def pbaApprox (ψ : ℝ → ℝ) (κ l u : ℝ) (n : ℕ) : ℝ := by
  classical exact if ψ l ≤ 0 ∨ u ≤ l then l else let p := pbaBracket ψ κ l u
    if 0 ≤ ψ p.2 then p.2 else ((Optimization.derivSignBisectIter ψ n p.1 p.2).1 +
      (Optimization.derivSignBisectIter ψ n p.1 p.2).2) / 2
theorem pbaApprox_def (ψ : ℝ → ℝ) (κ l u : ℝ) (n : ℕ) : pbaApprox ψ κ l u n = by
    classical exact if ψ l ≤ 0 ∨ u ≤ l then l else let p := pbaBracket ψ κ l u
      if 0 ≤ ψ p.2 then p.2 else ((Optimization.derivSignBisectIter ψ n p.1 p.2).1 +
        (Optimization.derivSignBisectIter ψ n p.1 p.2).2) / 2 := by rfl

/-- Feasibility invariant `pbaApprox ψ κ l u n ∈ [l, u]` whenever `0 < l ≤ u` and `κ > 1`. -/
theorem pbaApprox_mem_Icc (ψ : ℝ → ℝ) {κ l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hκ : 1 < κ)
    (n : ℕ) : pbaApprox ψ κ l u n ∈ Set.Icc l u := by
  classical rw [pbaApprox_def]
  by_cases hinit : ψ l ≤ 0 ∨ u ≤ l
  · simp only [hinit, ↓reduceIte]; exact ⟨le_rfl, hlu⟩
  · simp only [hinit, ↓reduceIte]; push Not at hinit
    have hinv := pbaBracket_invariants hκ hl hinit.2 hinit.1
    by_cases hright : 0 ≤ ψ (pbaBracket ψ κ l u).2
    · simp only [hright, ↓reduceIte]; exact ⟨hinv.1.trans hinv.2.1.le, hinv.2.2.1⟩
    · simp only [hright, ↓reduceIte]
      have hle := Optimization.derivSignBisectIter_le ψ n hinv.2.1.le
      have hsub := Optimization.derivSignBisectIter_subset ψ n hinv.2.1.le
      exact Set.Icc_subset_Icc hinv.1 hinv.2.2.1 (hsub ⟨by linarith, by linarith⟩)

/-- **General PBA Error Bound**: if `ψ` is strictly antitone on `[0, ∞)` with unique root
`xstar > 0`, `0 < l ≤ u`, and `κ > 1`, then the `n`-th PBA iterate approximates
`min u (max l xstar)` within `(u - l) / 2 ^ (n + 1)`. -/
theorem pbaApprox_sub_le {ψ : ℝ → ℝ} {xstar κ l u : ℝ} (hxstar : 0 < xstar)
    (hzero : ψ xstar = 0) (hanti : StrictAntiOn ψ (Set.Ici 0)) (hl : 0 < l) (hlu : l ≤ u)
    (hκ : 1 < κ) (n : ℕ) :
    |pbaApprox ψ κ l u n - min u (max l xstar)| ≤ (u - l) / 2 ^ (n + 1) := by
  classical
  have hxopt_nonneg : 0 ≤ (u - l) / 2 ^ (n + 1) := div_nonneg (sub_nonneg.mpr hlu) (by positivity)
  rw [pbaApprox_def]
  by_cases hinit : ψ l ≤ 0 ∨ u ≤ l
  · simp only [hinit, ↓reduceIte]
    have hopt : min u (max l xstar) = l := by
      rcases hinit with hψl | hul
      · have hxl : xstar ≤ l := le_of_not_gt fun hlt ↦ by linarith [hanti hl.le hxstar.le hlt]
        rw [max_eq_left hxl, min_eq_right hlu]
      · rw [le_antisymm hlu hul, min_eq_left (le_max_left _ _)]
    rw [hopt, sub_self, abs_zero]; exact hxopt_nonneg
  · simp only [hinit, ↓reduceIte]; push Not at hinit
    have hinv := pbaBracket_invariants hκ hl hinit.2 hinit.1; dsimp only at hinv
    by_cases hright : 0 ≤ ψ (pbaBracket ψ κ l u).2
    · simp only [hright, ↓reduceIte]
      have hopt : (pbaBracket ψ κ l u).2 = min u (max l xstar) := by
        rcases hinv.2.2.2.2 with hψ2 | h2u
        · have hp2_pos : 0 ≤ (pbaBracket ψ κ l u).2 := (hl.trans_le hinv.1).le.trans hinv.2.1.le
          have hpeq : (pbaBracket ψ κ l u).2 = xstar := by
            rcases lt_trichotomy (pbaBracket ψ κ l u).2 xstar with hlt | heq | hgt
            · linarith [hanti hp2_pos hxstar.le hlt]
            · exact heq
            · linarith [hanti hxstar.le hp2_pos hgt]
          rw [hpeq, max_eq_right (hpeq ▸ (hinv.1.trans_lt hinv.2.1).le),
            min_eq_right (hpeq ▸ hinv.2.2.1)]
        · have hux : u ≤ xstar := le_of_not_gt fun hlt ↦ by
            linarith [hanti hxstar.le (hl.le.trans hlu) hlt, h2u ▸ hright]
          rw [h2u, max_eq_right (hlu.trans hux), min_eq_left hux]
      rw [hopt, sub_self, abs_zero]; exact hxopt_nonneg
    · simp only [hright, ↓reduceIte]; push Not at hright
      have hp1_nonneg : 0 ≤ (pbaBracket ψ κ l u).1 := (hl.trans_le hinv.1).le
      have hp2_nonneg : 0 ≤ (pbaBracket ψ κ l u).2 := hp1_nonneg.trans hinv.2.1.le
      have hp1_lt : (pbaBracket ψ κ l u).1 < xstar := lt_of_not_ge fun hge ↦ by
        rcases hge.eq_or_lt with heq | hgt
        · linarith [hinv.2.2.2.1, heq ▸ hzero]
        · linarith [hinv.2.2.2.1, hanti hxstar.le hp1_nonneg hgt]
      have hlt_p2 : xstar < (pbaBracket ψ κ l u).2 := lt_of_not_ge fun hge ↦ by
        rcases hge.eq_or_lt with heq | hgt
        · linarith [hright, heq ▸ hzero]
        · linarith [hright, hanti hp2_nonneg hxstar.le hgt]
      rw [show min u (max l xstar) = xstar by
        rw [max_eq_right (hinv.1.trans_lt hp1_lt).le,
          min_eq_right (hlt_p2.trans_le hinv.2.2.1).le]]
      exact (Optimization.abs_midpoint_derivSignBisectIter_sub_le hp1_lt.le hlt_p2.le
        (fun x hx hlt ↦ hzero ▸ hanti (hp1_nonneg.trans hx.1) hxstar.le hlt)
        (fun x hx hgt ↦ hzero ▸ hanti hxstar.le (hp1_nonneg.trans hx.1) hgt) n).trans
        (div_le_div_of_nonneg_right (sub_le_sub hinv.2.2.1 hinv.1) (by positivity))

/-- **General PBA Convergence**: `pbaApprox ψ κ l u n → min u (max l xstar)` as `n → ∞`. -/
theorem tendsto_pbaApprox {ψ : ℝ → ℝ} {xstar κ l u : ℝ} (hxstar : 0 < xstar)
    (hzero : ψ xstar = 0) (hanti : StrictAntiOn ψ (Set.Ici 0)) (hl : 0 < l) (hlu : l ≤ u)
    (hκ : 1 < κ) : Tendsto (pbaApprox ψ κ l u) atTop (𝓝 (min u (max l xstar))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero_lim : Tendsto (fun n : ℕ ↦ ((u - l) / 2) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((u - l) / 2)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero_lim
  rw [Real.norm_eq_abs]
  calc |pbaApprox ψ κ l u n - min u (max l xstar)| ≤ (u - l) / 2 ^ (n + 1) :=
        pbaApprox_sub_le hxstar hzero hanti hl hlu hκ n
    _ = ((u - l) / 2) * (1 / 2 : ℝ) ^ n := by rw [one_div, inv_pow, pow_succ']; ring

section PaperInstantiations
variable {K N_r N_b : ℕ} (ch : RelayChannel K N_r N_b)

/-- Algorithm 1 (PBA) iterate for the relay-power subproblem at fixed `P_b`. -/
noncomputable def RelayChannel.pbaRelayApprox (pm : PowerModel) (spec : OptimizationSpec K)
    (P_b κ : ℝ) (n : ℕ) : ℝ :=
  pbaApprox (fun x ↦ ch.relayEeDerivNum pm P_b x) κ (ch.relayMinPower P_b spec.minUserRate)
    spec.maxRelayPower n

theorem RelayChannel.pbaRelayApprox_def (pm : PowerModel) (spec : OptimizationSpec K)
    (P_b κ : ℝ) (n : ℕ) : ch.pbaRelayApprox pm spec P_b κ n =
      pbaApprox (fun x ↦ ch.relayEeDerivNum pm P_b x) κ (ch.relayMinPower P_b spec.minUserRate)
        spec.maxRelayPower n := by rfl

theorem RelayChannel.pbaRelayApprox_mem_slice (pm : PowerModel) (spec : OptimizationSpec K)
    {P_b κ : ℝ} (hPb : 0 < P_b) (hθ : 0 < ch.maxSinrThreshold spec.minUserRate)
    (hpole : ch.maxSinrThreshold spec.minUserRate * ch.relayNoiseVar < ch.bsPowerNorm P_b ^ 2)
    (hfeas : ch.relayMinPower P_b spec.minUserRate ≤ spec.maxRelayPower) (hκ : 1 < κ) (n : ℕ) :
    ch.pbaRelayApprox pm spec P_b κ n ∈
      {P_r ∈ Set.Icc 0 spec.maxRelayPower | ∀ k, spec.minUserRate k ≤ ch.userRate P_b P_r} := by
  rw [ch.qos_relaySet_eq_Icc hPb spec.maxRelayPower spec.minUserRate_nonneg hpole,
    RelayChannel.pbaRelayApprox_def]
  exact pbaApprox_mem_Icc _ (ch.relayMinPower_pos hθ hpole) hfeas hκ n

theorem RelayChannel.abs_pbaRelayApprox_sub_le (pm : PowerModel) (spec : OptimizationSpec K)
    {P_b κ : ℝ} (hPb : 0 < P_b) (hθ : 0 < ch.maxSinrThreshold spec.minUserRate)
    (hpole : ch.maxSinrThreshold spec.minUserRate * ch.relayNoiseVar < ch.bsPowerNorm P_b ^ 2)
    (hfeas : ch.relayMinPower P_b spec.minUserRate ≤ spec.maxRelayPower) (hκ : 1 < κ) (n : ℕ) :
    |ch.pbaRelayApprox pm spec P_b κ n - ch.relayBestResponse pm spec P_b| ≤
      (spec.maxRelayPower - ch.relayMinPower P_b spec.minUserRate) / 2 ^ (n + 1) := by
  rw [RelayChannel.pbaRelayApprox_def, RelayChannel.relayBestResponse_def]
  exact pbaApprox_sub_le (ch.unconstrainedRelayMax_pos pm hPb)
    (ch.relayEeDerivNum_unconstrainedRelayMax pm hPb) (ch.strictAntiOn_relayEeDerivNum pm hPb)
    (ch.relayMinPower_pos hθ hpole) hfeas hκ n

theorem RelayChannel.tendsto_pbaRelayApprox (pm : PowerModel) (spec : OptimizationSpec K)
    {P_b κ : ℝ} (hPb : 0 < P_b) (hθ : 0 < ch.maxSinrThreshold spec.minUserRate)
    (hpole : ch.maxSinrThreshold spec.minUserRate * ch.relayNoiseVar < ch.bsPowerNorm P_b ^ 2)
    (hfeas : ch.relayMinPower P_b spec.minUserRate ≤ spec.maxRelayPower) (hκ : 1 < κ) :
    Tendsto (ch.pbaRelayApprox pm spec P_b κ) atTop (𝓝 (ch.relayBestResponse pm spec P_b)) ∧
      Tendsto (fun n ↦ ch.energyEfficiency pm P_b (ch.pbaRelayApprox pm spec P_b κ n)) atTop
        (𝓝 (ch.energyEfficiency pm P_b (ch.relayBestResponse pm spec P_b))) := by
  have ht : Tendsto (ch.pbaRelayApprox pm spec P_b κ) atTop
      (𝓝 (ch.relayBestResponse pm spec P_b)) := by
    rw [funext (ch.pbaRelayApprox_def pm spec P_b κ), RelayChannel.relayBestResponse_def]
    exact tendsto_pbaApprox (ch.unconstrainedRelayMax_pos pm hPb)
      (ch.relayEeDerivNum_unconstrainedRelayMax pm hPb) (ch.strictAntiOn_relayEeDerivNum pm hPb)
      (ch.relayMinPower_pos hθ hpole) hfeas hκ
  have hcont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ ch.energyEfficiency pm p.1 p.2)
      (Ici 0 ×ˢ Ici 0) (P_b, ch.relayBestResponse pm spec P_b) :=
    (ch.continuousOn_energyEfficiency pm).continuousWithinAt
      ⟨hPb.le, (ch.relayBestResponse_mem_slice pm spec hPb hpole hfeas).1.1⟩
  have hpair : Tendsto (fun n ↦ (P_b, ch.pbaRelayApprox pm spec P_b κ n)) atTop
      (𝓝[Ici 0 ×ˢ Ici 0] (P_b, ch.relayBestResponse pm spec P_b)) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [nhds_prod_eq] using tendsto_const_nhds.prodMk ht, Eventually.of_forall fun n ↦
      ⟨hPb.le, (ch.pbaRelayApprox_mem_slice pm spec hPb hθ hpole hfeas hκ n).1.1⟩⟩
  exact ⟨ht, hcont.tendsto.comp hpair⟩

/-- Algorithm 1 (PBA) iterate for the BS-power subproblem at fixed `P_r`. -/
noncomputable def RelayChannel.pbaBsApprox (pm : PowerModel) (spec : OptimizationSpec K)
    (P_r κ : ℝ) (n : ℕ) : ℝ :=
  pbaApprox (fun x ↦ ch.bsEeDerivNum pm x P_r) κ (ch.bsMinPower P_r spec.minUserRate)
    spec.maxBsPower n

theorem RelayChannel.pbaBsApprox_def (pm : PowerModel) (spec : OptimizationSpec K)
    (P_r κ : ℝ) (n : ℕ) : ch.pbaBsApprox pm spec P_r κ n =
      pbaApprox (fun x ↦ ch.bsEeDerivNum pm x P_r) κ (ch.bsMinPower P_r spec.minUserRate)
        spec.maxBsPower n := by rfl

theorem RelayChannel.pbaBsApprox_mem_slice (pm : PowerModel) (spec : OptimizationSpec K)
    {P_r κ : ℝ} (hPr : 0 < P_r) (hθ : 0 < ch.maxSinrThreshold spec.minUserRate)
    (hpole : ch.maxSinrThreshold spec.minUserRate * ch.relayTraceConst * ch.userNoiseVar < P_r)
    (hfeas : ch.bsMinPower P_r spec.minUserRate ≤ spec.maxBsPower) (hκ : 1 < κ) (n : ℕ) :
    ch.pbaBsApprox pm spec P_r κ n ∈
      {P_b ∈ Set.Icc 0 spec.maxBsPower | ∀ k, spec.minUserRate k ≤ ch.userRate P_b P_r} := by
  rw [ch.qos_bsSet_eq_Icc hPr spec.maxBsPower spec.minUserRate_nonneg hpole,
    RelayChannel.pbaBsApprox_def]
  exact pbaApprox_mem_Icc _ (ch.bsMinPower_pos hθ hpole) hfeas hκ n

theorem RelayChannel.abs_pbaBsApprox_sub_le (pm : PowerModel) (spec : OptimizationSpec K)
    {P_r κ : ℝ} (hPr : 0 < P_r) (hθ : 0 < ch.maxSinrThreshold spec.minUserRate)
    (hpole : ch.maxSinrThreshold spec.minUserRate * ch.relayTraceConst * ch.userNoiseVar < P_r)
    (hfeas : ch.bsMinPower P_r spec.minUserRate ≤ spec.maxBsPower) (hκ : 1 < κ) (n : ℕ) :
    |ch.pbaBsApprox pm spec P_r κ n - ch.bsBestResponse pm spec P_r| ≤
      (spec.maxBsPower - ch.bsMinPower P_r spec.minUserRate) / 2 ^ (n + 1) := by
  rw [RelayChannel.pbaBsApprox_def, RelayChannel.bsBestResponse_def]
  exact pbaApprox_sub_le (ch.unconstrainedBsMax_pos pm hPr)
    (ch.bsEeDerivNum_unconstrainedBsMax pm (P_r := P_r) hPr)
    (ch.strictAntiOn_bsEeDerivNum pm hPr) (ch.bsMinPower_pos hθ hpole) hfeas hκ n

theorem RelayChannel.tendsto_pbaBsApprox (pm : PowerModel) (spec : OptimizationSpec K)
    {P_r κ : ℝ} (hPr : 0 < P_r) (hθ : 0 < ch.maxSinrThreshold spec.minUserRate)
    (hpole : ch.maxSinrThreshold spec.minUserRate * ch.relayTraceConst * ch.userNoiseVar < P_r)
    (hfeas : ch.bsMinPower P_r spec.minUserRate ≤ spec.maxBsPower) (hκ : 1 < κ) :
    Tendsto (ch.pbaBsApprox pm spec P_r κ) atTop (𝓝 (ch.bsBestResponse pm spec P_r)) ∧
      Tendsto (fun n ↦ ch.energyEfficiency pm (ch.pbaBsApprox pm spec P_r κ n) P_r) atTop
        (𝓝 (ch.energyEfficiency pm (ch.bsBestResponse pm spec P_r) P_r)) := by
  have ht : Tendsto (ch.pbaBsApprox pm spec P_r κ) atTop
      (𝓝 (ch.bsBestResponse pm spec P_r)) := by
    rw [funext (ch.pbaBsApprox_def pm spec P_r κ), RelayChannel.bsBestResponse_def]
    exact tendsto_pbaApprox (ch.unconstrainedBsMax_pos pm hPr)
      (ch.bsEeDerivNum_unconstrainedBsMax pm (P_r := P_r) hPr)
      (ch.strictAntiOn_bsEeDerivNum pm hPr) (ch.bsMinPower_pos hθ hpole) hfeas hκ
  have hcont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ ch.energyEfficiency pm p.1 p.2)
      (Ici 0 ×ˢ Ici 0) (ch.bsBestResponse pm spec P_r, P_r) :=
    (ch.continuousOn_energyEfficiency pm).continuousWithinAt
      ⟨(ch.bsBestResponse_mem_slice pm spec hPr hpole hfeas).1.1, hPr.le⟩
  have hpair : Tendsto (fun n ↦ (ch.pbaBsApprox pm spec P_r κ n, P_r)) atTop
      (𝓝[Ici 0 ×ˢ Ici 0] (ch.bsBestResponse pm spec P_r, P_r)) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [nhds_prod_eq] using ht.prodMk tendsto_const_nhds, Eventually.of_forall fun n ↦
      ⟨(ch.pbaBsApprox_mem_slice pm spec hPr hθ hpole hfeas hκ n).1.1, hPr.le⟩⟩
  exact ⟨ht, hcont.tendsto.comp hpair⟩
end PaperInstantiations
end PowerBisectionAlgorithm

section Algorithm1StopErratum
/-- Compiled Algorithm 1 bracket-EE stopping test `|η_EE(P_b, l) - η_EE(P_b, r)| ≤ ε` from
`bare_conf.tex` line 319. -/
def pbaPaperStopCond {K N_r N_b : ℕ} (ch : RelayChannel K N_r N_b) (pm : PowerModel)
    (P_b l r ε : ℝ) : Prop :=
  |ch.energyEfficiency pm P_b l - ch.energyEfficiency pm P_b r| ≤ ε
theorem pbaPaperStopCond_def {K N_r N_b : ℕ} (ch : RelayChannel K N_r N_b) (pm : PowerModel)
    (P_b l r ε : ℝ) : pbaPaperStopCond ch pm P_b l r ε ↔
      |ch.energyEfficiency pm P_b l - ch.energyEfficiency pm P_b r| ≤ ε := Iff.rfl
@[simp, grind =] theorem pbaPaperStopCond_iff {K N_r N_b : ℕ} (ch : RelayChannel K N_r N_b)
    (pm : PowerModel) (P_b l r ε : ℝ) : pbaPaperStopCond ch pm P_b l r ε ↔
      |ch.energyEfficiency pm P_b l - ch.energyEfficiency pm P_b r| ≤ ε := Iff.rfl

private lemma sample_ee_lt_of_bound {A₁ A₂ P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hlog2 : 0 < Real.log 2) (hcmp : P₂ * Real.log A₁ < P₁ * Real.log A₂) :
    (1 / Real.log 2 * Real.log A₁) / P₁ < (1 / Real.log 2 * Real.log A₂) / P₂ := by
  rw [show (1 / Real.log 2 * Real.log A₁) / P₁ = (Real.log A₁ / P₁) / Real.log 2 by ring,
    show (1 / Real.log 2 * Real.log A₂) / P₂ = (Real.log A₂ / P₂) / Real.log 2 by ring]
  exact div_lt_div_of_pos_right ((div_lt_div_iff₀ hP₁ hP₂).mpr (by linarith)) hlog2

/-- Erratum 5 counterexample (parametric on channel/power constants): on a genuine channel with
`sampleRelayChannel` and `samplePowerModel` parameters at `P_b = 1`, there exists `r ∈ (6, 26)`
with opposite-sign derivative numerator endpoints `l = 1/5`, `r` straddling `P_r^* < 3`, zero
bracket-EE gap (satisfying `pbaPaperStopCond` for all `ε ≥ 0`), and strictly suboptimal midpoint
`(1/5 + r) / 2`. -/
theorem paperPbaStop_premature_termination_of_params (ch : RelayChannel 2 3 6) (pm : PowerModel)
    (hcb : ch.bsTraceConst = 8 / 3) (hcr : ch.relayTraceConst = 5 / 3)
    (hsr : ch.relayNoiseVar = 1 / 10) (hsu : ch.userNoiseVar = 1 / 20) (hW : ch.bandwidth = 1)
    (hzb : pm.ampEffBS = 3 / 10) (hzr : pm.ampEffRelay = 3 / 10)
    (hsys : pm.systemPower 2 3 6 = 7171 / 1000) :
    ∃ r : ℝ, 6 < r ∧ r < 26 ∧ 0 < ch.relayEeDerivNum pm 1 (1 / 5) ∧
      ch.relayEeDerivNum pm 1 r < 0 ∧
      (∀ ε : ℝ, 0 ≤ ε → pbaPaperStopCond ch pm 1 (1 / 5) r ε) ∧
      ch.unconstrainedRelayMax pm 1 < 3 ∧ 3 < ((1 / 5 : ℝ) + r) / 2 ∧
      ch.energyEfficiency pm 1 (((1 / 5 : ℝ) + r) / 2) < ch.energyEfficiency pm 1 3 ∧
      ch.energyEfficiency pm 1 3 < ch.energyEfficiency pm 1 (ch.unconstrainedRelayMax pm 1) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpref : (2 : ℝ) * ch.bandwidth / (2 * Real.log 2) = 1 / Real.log 2 := by
    rw [hW]; field_simp [hlog2_pos.ne']
  have htot_eval : ∀ P_r : ℝ, pm.totalPower 2 3 6 1 P_r = 3 / 10 + 3 / 10 * P_r + 7171 / 1000 :=
    fun P_r ↦ by rw [PowerModel.totalPower_def, hzb, hzr, hsys]; ring
  have hrate_frac : ∀ P_r : ℝ, 0 ≤ P_r → ch.sumRate 1 P_r =
      (1 / Real.log 2) * Real.log ((1 + 8 / 3 * (1 / 10)) * (P_r + 5 / 3 * (1 / 20)) /
        (5 / 3 * (1 / 20) * 1 + 8 / 3 * (1 / 10) * P_r +
          8 / 3 * (5 / 3) * (1 / 10) * (1 / 20))) := fun P_r hPr ↦ by
    rw [ch.sumRate_eq_mul_log zero_le_one hPr]; simp only [Nat.cast_ofNat]
    rw [hpref, hcb, hcr, hsr, hsu]
  have hlog323_pos : 0 < Real.log (323 / 143) := Real.log_pos (by norm_num)
  have hEE_15_lt_6 : ch.energyEfficiency pm 1 (1 / 5) < ch.energyEfficiency pm 1 6 := by
    rw [ch.energyEfficiency_def, ch.energyEfficiency_def, hrate_frac (1 / 5) (by norm_num),
      hrate_frac 6 (by norm_num), htot_eval (1 / 5), htot_eval 6]; norm_num only
    have hlog_pow : 3 * Real.log (323 / 143) < 2 * Real.log (1387 / 307) := by
      rw [show (3 : ℝ) * Real.log (323 / 143) = Real.log ((323 / 143 : ℝ) ^ (3 : ℕ)) by
          rw [Real.log_pow]; norm_num,
        show (2 : ℝ) * Real.log (1387 / 307) = Real.log ((1387 / 307 : ℝ) ^ (2 : ℕ)) by
          rw [Real.log_pow]; norm_num]
      exact Real.log_lt_log (by positivity) (by norm_num)
    have hmul : (9271 / 1000 : ℝ) * Real.log (323 / 143) <
        (3 / 2 : ℝ) * (7531 / 1000) * Real.log (323 / 143) :=
      mul_lt_mul_of_pos_right (by norm_num) hlog323_pos
    exact sample_ee_lt_of_bound (by norm_num) (by norm_num) hlog2_pos (by linarith)
  have hEE_26_lt_15 : ch.energyEfficiency pm 1 26 < ch.energyEfficiency pm 1 (1 / 5) := by
    rw [ch.energyEfficiency_def, ch.energyEfficiency_def, hrate_frac 26 (by norm_num),
      hrate_frac (1 / 5) (by norm_num), htot_eval 26, htot_eval (1 / 5)]; norm_num only
    have hlog_pow : Real.log (5947 / 1267) < 2 * Real.log (323 / 143) := by
      rw [show (2 : ℝ) * Real.log (323 / 143) = Real.log ((323 / 143 : ℝ) ^ (2 : ℕ)) by
        rw [Real.log_pow]; norm_num]
      exact Real.log_lt_log (by positivity) (by norm_num)
    have hmul : 2 * (7531 / 1000 : ℝ) * Real.log (323 / 143) <
        (15271 / 1000 : ℝ) * Real.log (323 / 143) :=
      mul_lt_mul_of_pos_right (by norm_num) hlog323_pos
    exact sample_ee_lt_of_bound (by norm_num) (by norm_num) hlog2_pos (by linarith)
  have hcont626 : ContinuousOn (fun x : ℝ ↦ ch.energyEfficiency pm 1 x) (Set.Icc 6 26) :=
    (ch.continuousOn_energyEfficiency pm).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨zero_le_one, (by norm_num : (0 : ℝ) ≤ 6).trans hx.1⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' (by norm_num : (6 : ℝ) ≤ 26) hcont626
    ⟨hEE_26_lt_15.le, hEE_15_lt_6.le⟩
  dsimp only at hr_eq
  have hr6 : 6 < r := lt_of_le_of_ne hr_mem.1 fun h6 ↦ hEE_15_lt_6.ne (hr_eq ▸ h6 ▸ rfl)
  have hr26 : r < 26 := lt_of_le_of_ne hr_mem.2 fun h26 ↦ hEE_26_lt_15.ne (h26 ▸ hr_eq)
  have hderiv2 : 0 < ch.relayEeDerivNum pm 1 2 := by
    rw [ch.relayEeDerivNum_eq, ch.relaySumRateDeriv_def, hrate_frac 2 (by norm_num), htot_eval 2]
    simp only [Nat.cast_ofNat]; rw [hpref, hcb, hcr, hsr, hsu, hzr]; norm_num only
    have hlog95 : Real.log (95 / 23) < 3 / 2 := by
      have hexp3 : (95 / 23 : ℝ) ^ (2 : ℕ) < Real.exp 1 ^ (3 : ℕ) := by
        have h1 : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2718 / 1000) h1.le 2,
          pow_lt_pow_left₀ h1 (by norm_num : (0 : ℝ) ≤ 2718 / 1000) (by decide : 3 ≠ 0)]
      have h2log : ((2 : ℕ) : ℝ) * Real.log (95 / 23) < 3 := by
        rw [← Real.log_pow, show (3 : ℝ) = Real.log (Real.exp 1 ^ (3 : ℕ)) by
          rw [Real.log_pow, Real.log_exp]; norm_num]
        exact Real.log_lt_log (by positivity) hexp3
      linarith
    have hfac : 0 < (1 / Real.log 2) *
        ((36 / 575 : ℝ) * (8071 / 1000) - 3 / 10 * Real.log (95 / 23)) :=
      mul_pos (one_div_pos.mpr hlog2_pos) (by linarith)
    linarith
  have hderiv3 : ch.relayEeDerivNum pm 1 3 < 0 := by
    rw [ch.relayEeDerivNum_eq, ch.relaySumRateDeriv_def, hrate_frac 3 (by norm_num), htot_eval 3]
    simp only [Nat.cast_ofNat]; rw [hpref, hcb, hcr, hsr, hsu, hzr]; norm_num only
    have hlog703 : 1 < Real.log (703 / 163) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have hfac : (1 / Real.log 2) *
        ((180 / 6031 : ℝ) * (8371 / 1000) - 3 / 10 * Real.log (703 / 163)) < 0 :=
      mul_neg_of_pos_of_neg (one_div_pos.mpr hlog2_pos) (by linarith)
    linarith
  have hanti_num := ch.strictAntiOn_relayEeDerivNum pm zero_lt_one
  have hderiv15 : 0 < ch.relayEeDerivNum pm 1 (1 / 5) :=
    lt_trans hderiv2 (hanti_num (a := 1 / 5) (b := 2) (by norm_num) (by norm_num) (by norm_num))
  have hderiv_r : ch.relayEeDerivNum pm 1 r < 0 :=
    lt_trans (hanti_num (a := 3) (b := r) (by norm_num) (mem_Ici.mpr (by linarith)) (by linarith))
      hderiv3
  have hxstar_lt_3 : ch.unconstrainedRelayMax pm 1 < 3 := by
    by_contra hge; push Not at hge
    have h0 := ch.relayEeDerivNum_unconstrainedRelayMax pm zero_lt_one
    rcases hge.eq_or_lt with h3 | hlt
    · linarith [h3 ▸ h0]
    · linarith [hanti_num (a := 3) (b := ch.unconstrainedRelayMax pm 1) (by norm_num)
        (ch.unconstrainedRelayMax_pos pm zero_lt_one).le hlt]
  have hmid_gt_3 : 3 < ((1 / 5 : ℝ) + r) / 2 := by linarith
  refine ⟨r, hr6, hr26, hderiv15, hderiv_r, fun ε hε ↦ ?_, hxstar_lt_3, hmid_gt_3,
    ch.strictAntiOn_energyEfficiency_relay_Ici pm zero_lt_one hxstar_lt_3.le
      (hxstar_lt_3.trans hmid_gt_3).le hmid_gt_3,
    (ch.isMaxOn_energyEfficiency_relay_Ici pm zero_lt_one
      (ch.unconstrainedRelayMax_pos pm zero_lt_one)
      (ch.relayEeDerivNum_unconstrainedRelayMax pm zero_lt_one)).2 3 (by norm_num)
      hxstar_lt_3.ne'⟩
  rw [pbaPaperStopCond_iff, hr_eq, sub_self, abs_zero]; exact hε

/-- Erratum 5 concrete counterexample on `sampleRelayChannel` and `samplePowerModel` at
`P_b = 1`: the bracket `[1/5, r]` straddles the maximizer `P_r^* < 3` with zero bracket-EE gap
while the midpoint `(1/5 + r) / 2` lies strictly above `3` and achieves strictly lower EE. -/
theorem paperPbaStop_premature_termination :
    ∃ r : ℝ, 6 < r ∧ r < 26 ∧ 0 < sampleRelayChannel.relayEeDerivNum samplePowerModel 1 (1 / 5) ∧
      sampleRelayChannel.relayEeDerivNum samplePowerModel 1 r < 0 ∧
      (∀ ε : ℝ, 0 ≤ ε → pbaPaperStopCond sampleRelayChannel samplePowerModel 1 (1 / 5) r ε) ∧
      sampleRelayChannel.unconstrainedRelayMax samplePowerModel 1 < 3 ∧
      3 < ((1 / 5 : ℝ) + r) / 2 ∧
      sampleRelayChannel.energyEfficiency samplePowerModel 1 (((1 / 5 : ℝ) + r) / 2) <
        sampleRelayChannel.energyEfficiency samplePowerModel 1 3 ∧
      sampleRelayChannel.energyEfficiency samplePowerModel 1 3 <
        sampleRelayChannel.energyEfficiency samplePowerModel 1
          (sampleRelayChannel.unconstrainedRelayMax samplePowerModel 1) :=
  paperPbaStop_premature_termination_of_params sampleRelayChannel samplePowerModel
    sampleRelayChannel_bsTraceConst sampleRelayChannel_relayTraceConst
    sampleRelayChannel_relayNoiseVar sampleRelayChannel_userNoiseVar
    sampleRelayChannel_bandwidth samplePowerModel_ampEffBS samplePowerModel_ampEffRelay
    samplePowerModel_systemPower
end Algorithm1StopErratum

end Papers.arxiv_2112_10496
