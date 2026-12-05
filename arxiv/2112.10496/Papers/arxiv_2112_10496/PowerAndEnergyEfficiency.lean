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
public import PaperLib.Optimization.Fractional.AffineRatioBisection
public import Papers.arxiv_2112_10496.SignalAndRates
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
/-!
# Power Consumption Model, Energy Efficiency Optimization, and Joint Quasiconcavity
Massive MIMO AF relay power model, energy efficiency objective, compact feasible set, univariate
strict unimodality, box clamping, max-power suboptimality, joint non-concavity, and joint
quasiconcavity in Sections II-B, III, IV, and V of Koolivand, Bahonar, and Fazel
(`arXiv:2112.10496v1`), proved under standard Lean axioms.

## Main declarations
- `PowerModel`, `PowerModel.{systemPower,totalPower}`, `samplePowerModel`, `OptimizationSpec`,
  `RelayChannel.{energyEfficiency,feasibleSet,exists_globalMax_energyEfficiency}`.
- `RelayChannel.{quasiconcaveOn_energyEfficiency_relay,quasiconcaveOn_energyEfficiency_bs,
  existsUnique_unconstrainedMax_relay,isMaxOn_energyEfficiency_relay_Icc_clamp,
  existsUnique_unconstrainedMax_bs,isMaxOn_energyEfficiency_bs_Icc_clamp,
  maxRelayPower_suboptimal,maxBsPower_suboptimal,not_concaveOn_sumRate,
  not_concaveOn_energyEfficiency,quasiconcaveOn_energyEfficiency}`.

## Source correspondence
Anchored to `bare_conf.tex` (`arXiv:2112.10496v1`): Section II-B
(–), Section III (–), and
Sections IV–V ().

## Formalization Notes
- In `bare_conf.tex` line 334, `η_EE(P_b, P_r)` is stated not to be jointly quasiconcave. While
  neither `sumRate` nor `energyEfficiency` is jointly concave on `[0, ∞) × [0, ∞)`
  (`not_concaveOn_sumRate`, `not_concaveOn_energyEfficiency`), `energyEfficiency` is jointly
  quasiconcave on `[0, ∞) × [0, ∞)` (`quasiconcaveOn_energyEfficiency`).
-/
public section
namespace Papers.arxiv_2112_10496
open Filter Set
open scoped Topology
/-- Hardware and signal-processing power consumption parameters of a massive MIMO AF relay. -/
structure PowerModel where
  /-- Base-station power-amplifier reciprocal efficiency `ζ_b > 0`. -/
  ampEffBS : ℝ
  ampEffBS_pos : 0 < ampEffBS
  /-- Relay power-amplifier reciprocal efficiency `ζ_r > 0`. -/
  ampEffRelay : ℝ
  ampEffRelay_pos : 0 < ampEffRelay
  /-- Per-antenna transmitter RF chain power `P_{tx} ≥ 0`. -/
  rfTx : ℝ
  rfTx_nonneg : 0 ≤ rfTx
  /-- Per-antenna receiver RF chain power `P_{rx} ≥ 0`. -/
  rfRx : ℝ
  rfRx_nonneg : 0 ≤ rfRx
  /-- Per-user channel coding power `P_{cod} ≥ 0`. -/
  codingPower : ℝ
  codingPower_nonneg : 0 ≤ codingPower
  /-- Per-user channel decoding power `P_{dec} ≥ 0`. -/
  decodingPower : ℝ
  decodingPower_nonneg : 0 ≤ decodingPower
  /-- Channel coherence time `T > 0`. -/
  coherenceTime : ℝ
  coherenceTime_pos : 0 < coherenceTime
  /-- Computational efficiency `L > 0` (operations per joule). -/
  opCapability : ℝ
  opCapability_pos : 0 < opCapability
  /-- Constant backhaul and cooling power `P_0 > 0`. -/
  staticPower : ℝ
  staticPower_pos : 0 < staticPower
namespace PowerModel
variable (pm : PowerModel)
/-- First-hop BS-to-relay RF circuit power `P_{c1} = N_b P_{tx} + N_r P_{rx}`. -/
def rfCircuitPower1 (N_r N_b : ℕ) : ℝ := (N_b : ℝ) * pm.rfTx + (N_r : ℝ) * pm.rfRx
theorem rfCircuitPower1_def (N_r N_b : ℕ) :
    pm.rfCircuitPower1 N_r N_b = (N_b : ℝ) * pm.rfTx + (N_r : ℝ) * pm.rfRx := by rfl
/-- Second-hop relay-to-user RF circuit power `P_{c2} = N_r P_{tx} + K P_{rx}`. -/
def rfCircuitPower2 (K N_r : ℕ) : ℝ := (N_r : ℝ) * pm.rfTx + (K : ℝ) * pm.rfRx
theorem rfCircuitPower2_def (K N_r : ℕ) :
    pm.rfCircuitPower2 K N_r = (N_r : ℝ) * pm.rfTx + (K : ℝ) * pm.rfRx := by rfl
/-- Half-duplex average RF circuit power `P_c = (P_{c1} + P_{c2}) / 2`. -/
noncomputable def rfCircuitPower (K N_r N_b : ℕ) : ℝ :=
  (pm.rfCircuitPower1 N_r N_b + pm.rfCircuitPower2 K N_r) / 2
theorem rfCircuitPower_def (K N_r N_b : ℕ) : pm.rfCircuitPower K N_r N_b =
    (pm.rfCircuitPower1 N_r N_b + pm.rfCircuitPower2 K N_r) / 2 := by rfl
/-- Half-duplex coding and decoding power `P_{cd} = (K / 2) * (P_{cod} + P_{dec})`. -/
noncomputable def codingDecodingPower (K : ℕ) : ℝ :=
  ((K : ℝ) / 2) * (pm.codingPower + pm.decodingPower)
theorem codingDecodingPower_def (K : ℕ) :
    pm.codingDecodingPower K = ((K : ℝ) / 2) * (pm.codingPower + pm.decodingPower) := by rfl
/-- BS ZF precoding power `P_{pc,BS} = (3 N_b^2 N_r + 2 N_b N_r) / (2 L T) + N_r^3 / (3 L T)`. -/
noncomputable def precodingPowerBS (N_r N_b : ℕ) : ℝ :=
  (3 * (N_b : ℝ) ^ 2 * (N_r : ℝ) + 2 * (N_b : ℝ) * (N_r : ℝ)) /
    (2 * pm.opCapability * pm.coherenceTime) +
    (N_r : ℝ) ^ 3 / (3 * pm.opCapability * pm.coherenceTime)
theorem precodingPowerBS_def (N_r N_b : ℕ) : pm.precodingPowerBS N_r N_b =
    (3 * (N_b : ℝ) ^ 2 * (N_r : ℝ) + 2 * (N_b : ℝ) * (N_r : ℝ)) /
      (2 * pm.opCapability * pm.coherenceTime) +
      (N_r : ℝ) ^ 3 / (3 * pm.opCapability * pm.coherenceTime) := by rfl
/-- Relay ZF precoding power `P_{pc,R} = (3 N_r^2 K + 2 N_r K) / (2 L T) + N_r^3 / (3 L T)`. -/
noncomputable def precodingPowerRelay (K N_r : ℕ) : ℝ :=
  (3 * (N_r : ℝ) ^ 2 * (K : ℝ) + 2 * (N_r : ℝ) * (K : ℝ)) /
    (2 * pm.opCapability * pm.coherenceTime) +
    (N_r : ℝ) ^ 3 / (3 * pm.opCapability * pm.coherenceTime)
theorem precodingPowerRelay_def (K N_r : ℕ) : pm.precodingPowerRelay K N_r =
    (3 * (N_r : ℝ) ^ 2 * (K : ℝ) + 2 * (N_r : ℝ) * (K : ℝ)) /
      (2 * pm.opCapability * pm.coherenceTime) +
      (N_r : ℝ) ^ 3 / (3 * pm.opCapability * pm.coherenceTime) := by rfl
/-- Half-duplex total precoding power `P_{pc} = (P_{pc,BS} + P_{pc,R}) / 2`. -/
noncomputable def precodingPower (K N_r N_b : ℕ) : ℝ :=
  (pm.precodingPowerBS N_r N_b + pm.precodingPowerRelay K N_r) / 2
theorem precodingPower_def (K N_r N_b : ℕ) : pm.precodingPower K N_r N_b =
    (pm.precodingPowerBS N_r N_b + pm.precodingPowerRelay K N_r) / 2 := by rfl
/-- Load-independent system overhead power `P_{sys} = P_c + P_{cd} + P_{pc} + P_0`. -/
noncomputable def systemPower (K N_r N_b : ℕ) : ℝ := pm.rfCircuitPower K N_r N_b +
  pm.codingDecodingPower K + pm.precodingPower K N_r N_b + pm.staticPower
theorem systemPower_def (K N_r N_b : ℕ) : pm.systemPower K N_r N_b = pm.rfCircuitPower K N_r N_b +
    pm.codingDecodingPower K + pm.precodingPower K N_r N_b + pm.staticPower := by rfl
/-- Total downlink power consumption `P_{total}(P_b, P_r) = ζ_b P_b + ζ_r P_r + P_{sys}`. -/
noncomputable def totalPower (K N_r N_b : ℕ) (P_b P_r : ℝ) : ℝ :=
  pm.ampEffBS * P_b + pm.ampEffRelay * P_r + pm.systemPower K N_r N_b
theorem totalPower_def (K N_r N_b : ℕ) (P_b P_r : ℝ) : pm.totalPower K N_r N_b P_b P_r =
    pm.ampEffBS * P_b + pm.ampEffRelay * P_r + pm.systemPower K N_r N_b := by rfl
theorem totalPower_eq_relay_affine (K N_r N_b : ℕ) (P_b P_r : ℝ) :
    pm.totalPower K N_r N_b P_b P_r =
      pm.ampEffRelay * P_r + (pm.ampEffBS * P_b + pm.systemPower K N_r N_b) := by
  rw [totalPower_def]; ring
theorem totalPower_eq_bs_affine (K N_r N_b : ℕ) (P_b P_r : ℝ) :
    pm.totalPower K N_r N_b P_b P_r =
      pm.ampEffBS * P_b + (pm.ampEffRelay * P_r + pm.systemPower K N_r N_b) := by
  rw [totalPower_def]; ring
theorem systemPower_pos (K N_r N_b : ℕ) : 0 < pm.systemPower K N_r N_b := by
  have := pm.rfTx_nonneg; have := pm.rfRx_nonneg; have := pm.codingPower_nonneg
  have := pm.decodingPower_nonneg; have := pm.opCapability_pos
  have := pm.coherenceTime_pos; have := pm.staticPower_pos
  rw [systemPower_def, rfCircuitPower_def, rfCircuitPower1_def, rfCircuitPower2_def,
    codingDecodingPower_def, precodingPower_def, precodingPowerBS_def, precodingPowerRelay_def]
  positivity
theorem totalPower_pos (K N_r N_b : ℕ) {P_b P_r : ℝ} (hPb : 0 ≤ P_b) (hPr : 0 ≤ P_r) :
    0 < pm.totalPower K N_r N_b P_b P_r := by
  have := pm.ampEffBS_pos; have := pm.ampEffRelay_pos; have := pm.systemPower_pos K N_r N_b
  rw [totalPower_def]; positivity
end PowerModel
/-- Concrete non-degenerate `PowerModel` witness with positive hardware parameters. -/
noncomputable def samplePowerModel : PowerModel :=
  { ampEffBS := 3 / 10, ampEffRelay := 3 / 10, rfTx := 1 / 4, rfRx := 1 / 10,
    codingPower := 4 / 5, decodingPower := 4 / 5, coherenceTime := 1 / 32,
    opCapability := 1000, staticPower := 1 / 2, ampEffBS_pos := by norm_num,
    ampEffRelay_pos := by norm_num, rfTx_nonneg := by norm_num, rfRx_nonneg := by norm_num,
    codingPower_nonneg := by norm_num, decodingPower_nonneg := by norm_num,
    coherenceTime_pos := by norm_num, opCapability_pos := by norm_num,
    staticPower_pos := by norm_num }

@[simp] theorem samplePowerModel_ampEffBS : samplePowerModel.ampEffBS = 3 / 10 := by rfl

@[simp] theorem samplePowerModel_ampEffRelay : samplePowerModel.ampEffRelay = 3 / 10 := by rfl

@[simp] theorem samplePowerModel_systemPower :
    samplePowerModel.systemPower 2 3 6 = 7171 / 1000 := by
  rw [PowerModel.systemPower_def, PowerModel.rfCircuitPower_def, PowerModel.rfCircuitPower1_def,
    PowerModel.rfCircuitPower2_def, PowerModel.codingDecodingPower_def,
    PowerModel.precodingPower_def, PowerModel.precodingPowerBS_def,
    PowerModel.precodingPowerRelay_def]
  change ((6 : ℝ) * (1 / 4) + 3 * (1 / 10) + (3 * (1 / 4) + 2 * (1 / 10))) / 2 +
    (2 / 2) * (4 / 5 + 4 / 5) + ((3 * 6 ^ 2 * 3 + 2 * 6 * 3) / (2 * 1000 * (1 / 32)) +
      3 ^ 3 / (3 * 1000 * (1 / 32)) + ((3 * 3 ^ 2 * 2 + 2 * 3 * 2) / (2 * 1000 * (1 / 32)) +
        3 ^ 3 / (3 * 1000 * (1 / 32)))) / 2 + 1 / 2 = 7171 / 1000
  norm_num

/-- Transmit-power budgets and per-user minimum QoS rate thresholds. -/
structure OptimizationSpec (K : ℕ) where
  /-- Maximum base-station transmit power `P_{b,max} ≥ 0`. -/
  maxBsPower : ℝ
  maxBsPower_nonneg : 0 ≤ maxBsPower
  /-- Maximum relay transmit power `P_{r,max} ≥ 0`. -/
  maxRelayPower : ℝ
  maxRelayPower_nonneg : 0 ≤ maxRelayPower
  /-- Per-user minimum achievable QoS rate `R_{min,k} ≥ 0`. -/
  minUserRate : Fin K → ℝ
  minUserRate_nonneg : ∀ k, 0 ≤ minUserRate k
namespace RelayChannel
variable {K N_r N_b : ℕ} (ch : RelayChannel K N_r N_b)
/-- Downlink energy efficiency `η_{EE}(P_b, P_r) = R_{sum}(P_b, P_r) / P_{total}(P_b, P_r)`. -/
noncomputable def energyEfficiency (pm : PowerModel) (P_b P_r : ℝ) : ℝ :=
  ch.sumRate P_b P_r / pm.totalPower K N_r N_b P_b P_r
theorem energyEfficiency_def (pm : PowerModel) (P_b P_r : ℝ) : ch.energyEfficiency pm P_b P_r =
    ch.sumRate P_b P_r / pm.totalPower K N_r N_b P_b P_r := by rfl
@[simp] theorem energyEfficiency_zero_left (pm : PowerModel) (P_r : ℝ) :
    ch.energyEfficiency pm 0 P_r = 0 := by simp [energyEfficiency_def]
@[simp] theorem energyEfficiency_zero_right (pm : PowerModel) (P_b : ℝ) :
    ch.energyEfficiency pm P_b 0 = 0 := by simp [energyEfficiency_def]
theorem energyEfficiency_nonneg (pm : PowerModel) {P_b P_r : ℝ} (hPb : 0 ≤ P_b) (hPr : 0 ≤ P_r) :
    0 ≤ ch.energyEfficiency pm P_b P_r :=
  div_nonneg (ch.sumRate_nonneg hPb hPr) (pm.totalPower_pos K N_r N_b hPb hPr).le
theorem energyEfficiency_pos (pm : PowerModel) {P_b P_r : ℝ} (hPb : 0 < P_b) (hPr : 0 < P_r) :
    0 < ch.energyEfficiency pm P_b P_r :=
  div_pos (ch.sumRate_pos hPb hPr) (pm.totalPower_pos K N_r N_b hPb.le hPr.le)
theorem continuousOn_energyEfficiency (pm : PowerModel) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ch.energyEfficiency pm p.1 p.2) (Ici 0 ×ˢ Ici 0) := by
  refine ch.continuousOn_sumRate.div ?_ fun _ ⟨hx, hy⟩ ↦ (pm.totalPower_pos K N_r N_b hx hy).ne'
  simp_rw [PowerModel.totalPower_def]; exact (((continuous_const.mul continuous_fst).add
    (continuous_const.mul continuous_snd)).add continuous_const).continuousOn
/-- Jointly feasible transmit-power set satisfying BS/relay power budgets and QoS constraints. -/
def feasibleSet (spec : OptimizationSpec K) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ spec.maxBsPower ∧ 0 ≤ p.2 ∧ p.2 ≤ spec.maxRelayPower ∧
    ∀ k : Fin K, spec.minUserRate k ≤ ch.userRate p.1 p.2}
theorem feasibleSet_def (spec : OptimizationSpec K) : ch.feasibleSet spec =
    {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ spec.maxBsPower ∧ 0 ≤ p.2 ∧ p.2 ≤ spec.maxRelayPower ∧
      ∀ k : Fin K, spec.minUserRate k ≤ ch.userRate p.1 p.2} := by rfl
@[simp, grind =] theorem mem_feasibleSet_iff (spec : OptimizationSpec K) (p : ℝ × ℝ) :
    p ∈ ch.feasibleSet spec ↔ 0 ≤ p.1 ∧ p.1 ≤ spec.maxBsPower ∧ 0 ≤ p.2 ∧
      p.2 ≤ spec.maxRelayPower ∧ ∀ k : Fin K, spec.minUserRate k ≤ ch.userRate p.1 p.2 := Iff.rfl
theorem continuousOn_userRate :
    ContinuousOn (fun p : ℝ × ℝ ↦ ch.userRate p.1 p.2) (Ici 0 ×ˢ Ici 0) :=
  ((continuousOn_const (c := (K : ℝ)⁻¹)).mul ch.continuousOn_sumRate).congr fun _ _ ↦ by
    rw [Pi.mul_apply, ch.sumRate_eq_mul_userRate,
      inv_mul_cancel_left₀ (Nat.cast_pos.mpr ch.users_pos).ne']
theorem isCompact_feasibleSet (spec : OptimizationSpec K) : IsCompact (ch.feasibleSet spec) := by
  let cl : ℝ × ℝ → ℝ × ℝ := fun p ↦ (max 0 p.1, max 0 p.2)
  have hu : Continuous (fun p : ℝ × ℝ ↦ ch.userRate (cl p).1 (cl p).2) :=
    ch.continuousOn_userRate.comp_continuous ((continuous_const.max continuous_fst).prodMk
      (continuous_const.max continuous_snd)) fun p ↦ ⟨le_max_left 0 p.1, le_max_left 0 p.2⟩
  have heq : ch.feasibleSet spec = (Icc 0 spec.maxBsPower ×ˢ Icc 0 spec.maxRelayPower) ∩
      ⋂ k : Fin K, {p : ℝ × ℝ | spec.minUserRate k ≤ ch.userRate (cl p).1 (cl p).2} := by
    ext p; simp only [mem_feasibleSet_iff, mem_inter_iff, mem_prod, mem_Icc, mem_iInter,
      mem_ofPred_eq, cl]; exact ⟨fun ⟨h1, h2, h3, h4, hk⟩ ↦ ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩,
        fun k ↦ by simpa [max_eq_right h1, max_eq_right h3] using hk k⟩,
      fun ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hk⟩ ↦ ⟨h1, h2, h3, h4,
        fun k ↦ by simpa [max_eq_right h1, max_eq_right h3] using hk k⟩⟩
  rw [heq]; exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_iInter fun _ ↦ isClosed_le continuous_const hu)
/-- **Existence of a Global Energy-Efficiency Maximizer** over a nonempty `feasibleSet`. -/
theorem exists_globalMax_energyEfficiency (pm : PowerModel) (spec : OptimizationSpec K)
    (hne : (ch.feasibleSet spec).Nonempty) : ∃ p_star ∈ ch.feasibleSet spec,
      IsMaxOn (fun p ↦ ch.energyEfficiency pm p.1 p.2) (ch.feasibleSet spec) p_star :=
  (ch.isCompact_feasibleSet spec).exists_isMaxOn hne
    ((ch.continuousOn_energyEfficiency pm).mono fun _ hp ↦ ⟨hp.1, hp.2.2.1⟩)
theorem concaveOn_sumRate_relay {P_b : ℝ} (hPb : 0 ≤ P_b) :
    ConcaveOn ℝ (Ici 0) (fun P_r ↦ ch.sumRate P_b P_r) := by
  rcases hPb.eq_or_lt with rfl | h; · simpa using concaveOn_const (0 : ℝ) (convex_Ici 0)
  · exact (ch.strictConcaveOn_sumRate_relay h).concaveOn
theorem concaveOn_sumRate_bs {P_r : ℝ} (hPr : 0 ≤ P_r) :
    ConcaveOn ℝ (Ici 0) (fun P_b ↦ ch.sumRate P_b P_r) := by
  rcases hPr.eq_or_lt with rfl | h; · simpa using concaveOn_const (0 : ℝ) (convex_Ici 0)
  · exact (ch.strictConcaveOn_sumRate_bs h).concaveOn
private lemma relay_const_pos (pm : PowerModel) {P_b : ℝ} (hPb : 0 ≤ P_b) :
    0 < pm.ampEffBS * P_b + pm.systemPower K N_r N_b :=
  add_pos_of_nonneg_of_pos (mul_nonneg pm.ampEffBS_pos.le hPb) (pm.systemPower_pos K N_r N_b)
private lemma bs_const_pos (pm : PowerModel) {P_r : ℝ} (hPr : 0 ≤ P_r) :
    0 < pm.ampEffRelay * P_r + pm.systemPower K N_r N_b :=
  add_pos_of_nonneg_of_pos (mul_nonneg pm.ampEffRelay_pos.le hPr) (pm.systemPower_pos K N_r N_b)
private lemma ratePrefactor_pos : 0 < (K : ℝ) * ch.bandwidth / (2 * Real.log 2) :=
  div_pos (mul_pos (Nat.cast_pos.mpr ch.users_pos) ch.bandwidth_pos)
    (mul_pos two_pos (Real.log_pos one_lt_two))
theorem quasiconcaveOn_energyEfficiency_relay (pm : PowerModel) {P_b : ℝ} (hPb : 0 ≤ P_b) :
    QuasiconcaveOn ℝ (Ici 0) (fun P_r ↦ ch.energyEfficiency pm P_b P_r) := by
  simpa only [energyEfficiency_def, PowerModel.totalPower_eq_relay_affine] using
    (ch.concaveOn_sumRate_relay hPb).quasiconcaveOn_div_affine
      (fun _ hx ↦ ch.sumRate_nonneg hPb hx) pm.ampEffRelay_pos.le (relay_const_pos pm hPb)
theorem quasiconcaveOn_energyEfficiency_bs (pm : PowerModel) {P_r : ℝ} (hPr : 0 ≤ P_r) :
    QuasiconcaveOn ℝ (Ici 0) (fun P_b ↦ ch.energyEfficiency pm P_b P_r) := by
  simpa only [energyEfficiency_def, PowerModel.totalPower_eq_bs_affine] using
    (ch.concaveOn_sumRate_bs hPr).quasiconcaveOn_div_affine
      (fun _ hx ↦ ch.sumRate_nonneg hx hPr) pm.ampEffBS_pos.le (bs_const_pos pm hPr)
/-- Closed-form partial derivative `∂R_{sum}/∂P_r(P_b, P_r)` with respect to relay power. -/
noncomputable def relaySumRateDeriv (P_b P_r : ℝ) : ℝ :=
  ((K : ℝ) * ch.bandwidth / (2 * Real.log 2)) * ((ch.relayTraceConst * ch.userNoiseVar * P_b) /
    ((P_r + ch.relayTraceConst * ch.userNoiseVar) * (ch.relayTraceConst * ch.userNoiseVar * P_b +
      ch.bsTraceConst * ch.relayNoiseVar * P_r +
      ch.bsTraceConst * ch.relayTraceConst * ch.relayNoiseVar * ch.userNoiseVar)))
theorem relaySumRateDeriv_def (P_b P_r : ℝ) : ch.relaySumRateDeriv P_b P_r =
    ((K : ℝ) * ch.bandwidth / (2 * Real.log 2)) * ((ch.relayTraceConst * ch.userNoiseVar * P_b) /
      ((P_r + ch.relayTraceConst * ch.userNoiseVar) *
        (ch.relayTraceConst * ch.userNoiseVar * P_b + ch.bsTraceConst * ch.relayNoiseVar * P_r +
          ch.bsTraceConst * ch.relayTraceConst * ch.relayNoiseVar * ch.userNoiseVar))) := by rfl
/-- Numerator `(∂R_{sum}/∂P_r) · P_{total} - ζ_r · R_{sum}` of `∂η_{EE}/∂P_r`. -/
noncomputable def relayEeDerivNum (pm : PowerModel) (P_b P_r : ℝ) : ℝ :=
  Optimization.fractionalDerivNum (fun x ↦ ch.sumRate P_b x) (fun x ↦ ch.relaySumRateDeriv P_b x)
    pm.ampEffRelay (pm.ampEffBS * P_b + pm.systemPower K N_r N_b) P_r
theorem relayEeDerivNum_def (pm : PowerModel) (P_b P_r : ℝ) :
    ch.relayEeDerivNum pm P_b P_r = Optimization.fractionalDerivNum (fun x ↦ ch.sumRate P_b x)
      (fun x ↦ ch.relaySumRateDeriv P_b x) pm.ampEffRelay
      (pm.ampEffBS * P_b + pm.systemPower K N_r N_b) P_r := by rfl
theorem relayEeDerivNum_eq (pm : PowerModel) (P_b P_r : ℝ) : ch.relayEeDerivNum pm P_b P_r =
    ch.relaySumRateDeriv P_b P_r * pm.totalPower K N_r N_b P_b P_r -
      pm.ampEffRelay * ch.sumRate P_b P_r := by
  rw [relayEeDerivNum_def, Optimization.fractionalDerivNum_apply,
    PowerModel.totalPower_eq_relay_affine]
/-- Closed-form partial derivative `∂R_{sum}/∂P_b(P_b, P_r)` with respect to BS power. -/
noncomputable def bsSumRateDeriv (P_b P_r : ℝ) : ℝ :=
  ((K : ℝ) * ch.bandwidth / (2 * Real.log 2)) * ((ch.bsTraceConst * ch.relayNoiseVar * P_r) /
    ((P_b + ch.bsTraceConst * ch.relayNoiseVar) * (ch.relayTraceConst * ch.userNoiseVar * P_b +
      ch.bsTraceConst * ch.relayNoiseVar * P_r +
      ch.bsTraceConst * ch.relayTraceConst * ch.relayNoiseVar * ch.userNoiseVar)))
theorem bsSumRateDeriv_def (P_b P_r : ℝ) : ch.bsSumRateDeriv P_b P_r =
    ((K : ℝ) * ch.bandwidth / (2 * Real.log 2)) * ((ch.bsTraceConst * ch.relayNoiseVar * P_r) /
      ((P_b + ch.bsTraceConst * ch.relayNoiseVar) * (ch.relayTraceConst * ch.userNoiseVar * P_b +
        ch.bsTraceConst * ch.relayNoiseVar * P_r +
        ch.bsTraceConst * ch.relayTraceConst * ch.relayNoiseVar * ch.userNoiseVar))) := by rfl
/-- Numerator `(∂R_{sum}/∂P_b) · P_{total} - ζ_b · R_{sum}` of `∂η_{EE}/∂P_b`. -/
noncomputable def bsEeDerivNum (pm : PowerModel) (P_b P_r : ℝ) : ℝ :=
  Optimization.fractionalDerivNum (fun x ↦ ch.sumRate x P_r) (fun x ↦ ch.bsSumRateDeriv x P_r)
    pm.ampEffBS (pm.ampEffRelay * P_r + pm.systemPower K N_r N_b) P_b
theorem bsEeDerivNum_def (pm : PowerModel) (P_b P_r : ℝ) : ch.bsEeDerivNum pm P_b P_r =
    Optimization.fractionalDerivNum (fun x ↦ ch.sumRate x P_r) (fun x ↦ ch.bsSumRateDeriv x P_r)
      pm.ampEffBS (pm.ampEffRelay * P_r + pm.systemPower K N_r N_b) P_b := by rfl
theorem bsEeDerivNum_eq (pm : PowerModel) (P_b P_r : ℝ) : ch.bsEeDerivNum pm P_b P_r =
    ch.bsSumRateDeriv P_b P_r * pm.totalPower K N_r N_b P_b P_r -
      pm.ampEffBS * ch.sumRate P_b P_r := by
  rw [bsEeDerivNum_def, Optimization.fractionalDerivNum_apply, PowerModel.totalPower_eq_bs_affine]
private lemma relay_sumRate_deriv {P_b : ℝ} (hPb : 0 < P_b) : ∀ x ∈ Ici (0 : ℝ),
    HasDerivWithinAt (fun t ↦ ch.sumRate P_b t) (ch.relaySumRateDeriv P_b x) (Ici 0) x :=
  fun _ hx ↦ by rw [relaySumRateDeriv_def]; exact ch.hasDerivWithinAt_sumRate_relay hPb hx
private lemma bs_sumRate_deriv {P_r : ℝ} (hPr : 0 < P_r) : ∀ x ∈ Ici (0 : ℝ),
    HasDerivWithinAt (fun t ↦ ch.sumRate t P_r) (ch.bsSumRateDeriv x P_r) (Ici 0) x :=
  fun _ hx ↦ by rw [bsSumRateDeriv_def]; exact ch.hasDerivWithinAt_sumRate_bs hPr hx
private lemma rational_rate_deriv_props {f f' : ℝ → ℝ} {C0 A B P a b : ℝ}
    (hC0 : 0 < C0) (hA : 0 < A) (hB : 0 < B) (hP : 0 < P) (ha : 0 < a) (hb : 0 < b)
    (hf0 : f 0 = 0) (hf1 : 0 < f 1) (hmono : StrictMonoOn f (Ici 0))
    (hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' x) (Ici 0) x)
    (hf'_eq : ∀ x, f' x = (C0 * (A * P)) / ((x + A) * (B * x + A * (P + B)))) :
    StrictAntiOn f' (Ici 0) ∧
      (∃! xstar : ℝ, 0 < xstar ∧ Optimization.fractionalDerivNum f f' a b xstar = 0) := by
  set Cnum := C0 * (A * P); set D := A * (P + B)
  obtain ⟨hCnum, hD⟩ : 0 < Cnum ∧ 0 < D := ⟨by positivity, by positivity⟩
  have hanti : StrictAntiOn f' (Ici 0) := fun x (hx : 0 ≤ x) y (_ : 0 ≤ y) hxy ↦ by
    rw [hf'_eq x, hf'_eq y]; have hd1 : 0 < x + A := by linarith
    have hd2 : 0 < B * x + D := by positivity
    exact div_lt_div_of_pos_left hCnum (mul_pos hd1 hd2)
      (mul_lt_mul'' (by linarith) (by linarith [mul_lt_mul_of_pos_left hxy hB]) hd1.le hd2.le)
  have hcont : ContinuousOn f' (Ici 0) := by
    rw [funext hf'_eq]; exact continuousOn_const.div (((continuous_id.add continuous_const).mul
      ((continuous_const.mul continuous_id).add continuous_const)).continuousOn)
      fun x (hx : 0 ≤ x) ↦ (mul_pos (by linarith) (by positivity)).ne'
  have hpos0 : 0 < Optimization.fractionalDerivNum f f' a b 0 := by
    simp only [Optimization.fractionalDerivNum_apply, hf0, mul_zero, sub_zero, zero_add,
      hf'_eq 0]; positivity
  set M := max 1 (Cnum * (a + b) / (B * (a * f 1)))
  have hM1 : 1 ≤ M := le_max_left _ _; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hfM : a * f 1 ≤ a * f M := mul_le_mul_of_nonneg_left (by
    rcases hM1.eq_or_lt with h | hlt; · rw [← h]
    · exact (hmono zero_le_one hM_pos.le hlt).le) ha.le
  have hleM : Cnum * (a + b) / (B * (a * f 1)) ≤ M := le_max_right _ _
  have hM_mul := (div_le_iff₀ (show 0 < B * (a * f 1) by positivity)).mp hleM
  have hltM : f' M * (a * M + b) < a * f M := by
    rw [hf'_eq M, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left (show a * M + b ≤ (a + b) * M by nlinarith) hCnum.le
    have h2 := mul_le_mul_of_nonneg_right hM_mul hM_pos.le
    have h3a := mul_lt_mul_of_pos_left (show B * M ^ 2 < (M + A) * (B * M + D) by
      nlinarith [mul_pos hA hD, mul_pos hB hM_pos]) (show 0 < a * f 1 by positivity)
    have h3b := mul_le_mul_of_nonneg_right hfM (show 0 ≤ (M + A) * (B * M + D) by positivity)
    linarith [show Cnum * ((a + b) * M) = Cnum * (a + b) * M by ring,
      show M * (B * (a * f 1)) * M = (a * f 1) * (B * M ^ 2) by ring]
  exact ⟨hanti, Optimization.existsUnique_unconstrainedMax_div_affine ha hb hderiv hcont hanti
    hpos0 ⟨M, hM_pos.le, by rw [Optimization.fractionalDerivNum_apply, sub_lt_zero]; exact hltM⟩⟩
private lemma relay_deriv_bundle (pm : PowerModel) {P_b : ℝ} (hPb : 0 < P_b) :
    StrictAntiOn (fun x ↦ ch.relaySumRateDeriv P_b x) (Ici 0) ∧
      (∃! P_r_star : ℝ, 0 < P_r_star ∧ ch.relayEeDerivNum pm P_b P_r_star = 0) := by
  simpa only [relayEeDerivNum_def] using rational_rate_deriv_props
    (f := fun x ↦ ch.sumRate P_b x) (f' := fun x ↦ ch.relaySumRateDeriv P_b x)
    (ratePrefactor_pos ch) (mul_pos ch.relayTraceConst_pos ch.userNoiseVar_pos)
    (mul_pos ch.bsTraceConst_pos ch.relayNoiseVar_pos) hPb pm.ampEffRelay_pos
    (relay_const_pos pm hPb.le) (ch.sumRate_zero_right P_b) (ch.sumRate_pos hPb zero_lt_one)
    (ch.strictMono_sumRate_relay hPb) (relay_sumRate_deriv ch hPb)
    fun _ ↦ by rw [relaySumRateDeriv_def, ← mul_div_assoc]; congr 2; ring
private lemma bs_deriv_bundle (pm : PowerModel) {P_r : ℝ} (hPr : 0 < P_r) :
    StrictAntiOn (fun x ↦ ch.bsSumRateDeriv x P_r) (Ici 0) ∧
      (∃! P_b_star : ℝ, 0 < P_b_star ∧ ch.bsEeDerivNum pm P_b_star P_r = 0) := by
  simpa only [bsEeDerivNum_def] using rational_rate_deriv_props
    (f := fun x ↦ ch.sumRate x P_r) (f' := fun x ↦ ch.bsSumRateDeriv x P_r)
    (ratePrefactor_pos ch) (mul_pos ch.bsTraceConst_pos ch.relayNoiseVar_pos)
    (mul_pos ch.relayTraceConst_pos ch.userNoiseVar_pos) hPr pm.ampEffBS_pos
    (bs_const_pos pm hPr.le) (ch.sumRate_zero_left P_r) (ch.sumRate_pos zero_lt_one hPr)
    (ch.strictMono_sumRate_bs hPr) (bs_sumRate_deriv ch hPr)
    fun _ ↦ by rw [bsSumRateDeriv_def, ← mul_div_assoc]; congr 2; ring
theorem hasDerivWithinAt_energyEfficiency_relay (pm : PowerModel) {P_b P_r : ℝ} (hPb : 0 < P_b)
    (hPr : 0 ≤ P_r) : HasDerivWithinAt (fun x ↦ ch.energyEfficiency pm P_b x)
      (ch.relayEeDerivNum pm P_b P_r / pm.totalPower K N_r N_b P_b P_r ^ 2) (Ici 0) P_r := by
  simpa only [energyEfficiency_def, PowerModel.totalPower_eq_relay_affine, relayEeDerivNum_def]
    using Optimization.hasDerivWithinAt_div_affine (f' := fun x ↦ ch.relaySumRateDeriv P_b x)
      pm.ampEffRelay_pos (relay_const_pos pm hPb.le) hPr (relay_sumRate_deriv ch hPb P_r hPr)
theorem hasDerivAt_energyEfficiency_relay (pm : PowerModel) {P_b P_r : ℝ} (hPb : 0 < P_b)
    (hPr : 0 < P_r) : HasDerivAt (fun x ↦ ch.energyEfficiency pm P_b x)
      (ch.relayEeDerivNum pm P_b P_r / pm.totalPower K N_r N_b P_b P_r ^ 2) P_r :=
  (ch.hasDerivWithinAt_energyEfficiency_relay pm hPb hPr.le).hasDerivAt (Ici_mem_nhds hPr)
theorem strictAntiOn_relayEeDerivNum (pm : PowerModel) {P_b : ℝ} (hPb : 0 < P_b) :
    StrictAntiOn (fun x ↦ ch.relayEeDerivNum pm P_b x) (Ici 0) := by
  simpa only [relayEeDerivNum_def] using Optimization.strictAntiOn_fractionalDerivNum
    pm.ampEffRelay_pos (relay_const_pos pm hPb.le) (relay_sumRate_deriv ch hPb)
    (relay_deriv_bundle ch pm hPb).1
theorem existsUnique_unconstrainedMax_relay (pm : PowerModel) {P_b : ℝ} (hPb : 0 < P_b) :
    ∃! P_r_star : ℝ, 0 < P_r_star ∧ ch.relayEeDerivNum pm P_b P_r_star = 0 :=
  (relay_deriv_bundle ch pm hPb).2
theorem isMaxOn_energyEfficiency_relay_Ici (pm : PowerModel) {P_b P_r_star : ℝ} (hPb : 0 < P_b)
    (hpos : 0 < P_r_star) (hzero : ch.relayEeDerivNum pm P_b P_r_star = 0) :
    IsMaxOn (fun P_r ↦ ch.energyEfficiency pm P_b P_r) (Ici 0) P_r_star ∧ ∀ P_r ∈ Ici (0 : ℝ),
      P_r ≠ P_r_star → ch.energyEfficiency pm P_b P_r < ch.energyEfficiency pm P_b P_r_star := by
  simpa only [energyEfficiency_def, PowerModel.totalPower_eq_relay_affine] using
    Optimization.isMaxOn_div_affine_Ici (f := fun x ↦ ch.sumRate P_b x) pm.ampEffRelay_pos
      (relay_const_pos pm hPb.le) (relay_sumRate_deriv ch hPb) (relay_deriv_bundle ch pm hPb).1
      hpos (by rwa [← relayEeDerivNum_def])
theorem isMaxOn_energyEfficiency_relay_Icc_clamp (pm : PowerModel) {P_b P_r_star l u : ℝ}
    (hPb : 0 < P_b) (hpos : 0 < P_r_star) (hzero : ch.relayEeDerivNum pm P_b P_r_star = 0)
    (hl0 : 0 ≤ l) (hlu : l ≤ u) : let P_r_opt := min u (max l P_r_star)
    P_r_opt ∈ Icc l u ∧ IsMaxOn (fun P_r ↦ ch.energyEfficiency pm P_b P_r) (Icc l u) P_r_opt ∧
      (∀ P_r ∈ Icc l u, P_r ≠ P_r_opt →
        ch.energyEfficiency pm P_b P_r < ch.energyEfficiency pm P_b P_r_opt) ∧
      (ch.relayEeDerivNum pm P_b l ≤ 0 → P_r_opt = l) ∧
      (0 ≤ ch.relayEeDerivNum pm P_b u → P_r_opt = u) ∧
      (0 < ch.relayEeDerivNum pm P_b l → ch.relayEeDerivNum pm P_b u < 0 →
        P_r_star ∈ Ioo l u ∧ P_r_opt = P_r_star) := by
  dsimp only; simp only [energyEfficiency_def, PowerModel.totalPower_eq_relay_affine,
    relayEeDerivNum_def] at hzero ⊢; exact Optimization.isMaxOn_div_affine_Icc_clamp
    (f := fun x ↦ ch.sumRate P_b x) pm.ampEffRelay_pos (relay_const_pos pm hPb.le)
    (relay_sumRate_deriv ch hPb) (relay_deriv_bundle ch pm hPb).1 hpos hzero hl0 hlu
theorem hasDerivWithinAt_energyEfficiency_bs (pm : PowerModel) {P_r P_b : ℝ} (hPr : 0 < P_r)
    (hPb : 0 ≤ P_b) : HasDerivWithinAt (fun x ↦ ch.energyEfficiency pm x P_r)
      (ch.bsEeDerivNum pm P_b P_r / pm.totalPower K N_r N_b P_b P_r ^ 2) (Ici 0) P_b := by
  simpa only [energyEfficiency_def, PowerModel.totalPower_eq_bs_affine, bsEeDerivNum_def] using
    Optimization.hasDerivWithinAt_div_affine (f' := fun x ↦ ch.bsSumRateDeriv x P_r)
      pm.ampEffBS_pos (bs_const_pos pm hPr.le) hPb (bs_sumRate_deriv ch hPr P_b hPb)
theorem hasDerivAt_energyEfficiency_bs (pm : PowerModel) {P_b P_r : ℝ} (hPb : 0 < P_b)
    (hPr : 0 < P_r) : HasDerivAt (fun x ↦ ch.energyEfficiency pm x P_r)
      (ch.bsEeDerivNum pm P_b P_r / pm.totalPower K N_r N_b P_b P_r ^ 2) P_b :=
  (ch.hasDerivWithinAt_energyEfficiency_bs pm hPr hPb.le).hasDerivAt (Ici_mem_nhds hPb)
theorem strictAntiOn_bsEeDerivNum (pm : PowerModel) {P_r : ℝ} (hPr : 0 < P_r) :
    StrictAntiOn (fun x ↦ ch.bsEeDerivNum pm x P_r) (Ici 0) := by
  simpa only [bsEeDerivNum_def] using Optimization.strictAntiOn_fractionalDerivNum
    pm.ampEffBS_pos (bs_const_pos pm hPr.le) (bs_sumRate_deriv ch hPr)
    (bs_deriv_bundle ch pm hPr).1
theorem existsUnique_unconstrainedMax_bs (pm : PowerModel) {P_r : ℝ} (hPr : 0 < P_r) :
    ∃! P_b_star : ℝ, 0 < P_b_star ∧ ch.bsEeDerivNum pm P_b_star P_r = 0 :=
  (bs_deriv_bundle ch pm hPr).2
theorem isMaxOn_energyEfficiency_bs_Ici (pm : PowerModel) {P_b_star P_r : ℝ} (hPr : 0 < P_r)
    (hpos : 0 < P_b_star) (hzero : ch.bsEeDerivNum pm P_b_star P_r = 0) :
    IsMaxOn (fun P_b ↦ ch.energyEfficiency pm P_b P_r) (Ici 0) P_b_star ∧ ∀ P_b ∈ Ici (0 : ℝ),
      P_b ≠ P_b_star → ch.energyEfficiency pm P_b P_r < ch.energyEfficiency pm P_b_star P_r := by
  simpa only [energyEfficiency_def, PowerModel.totalPower_eq_bs_affine] using
    Optimization.isMaxOn_div_affine_Ici (f := fun x ↦ ch.sumRate x P_r) pm.ampEffBS_pos
      (bs_const_pos pm hPr.le) (bs_sumRate_deriv ch hPr) (bs_deriv_bundle ch pm hPr).1 hpos
      (by rwa [← bsEeDerivNum_def])
theorem isMaxOn_energyEfficiency_bs_Icc_clamp (pm : PowerModel) {P_b_star P_r l u : ℝ}
    (hPr : 0 < P_r) (hpos : 0 < P_b_star) (hzero : ch.bsEeDerivNum pm P_b_star P_r = 0)
    (hl0 : 0 ≤ l) (hlu : l ≤ u) : let P_b_opt := min u (max l P_b_star)
    P_b_opt ∈ Icc l u ∧ IsMaxOn (fun P_b ↦ ch.energyEfficiency pm P_b P_r) (Icc l u) P_b_opt ∧
      (∀ P_b ∈ Icc l u, P_b ≠ P_b_opt →
        ch.energyEfficiency pm P_b P_r < ch.energyEfficiency pm P_b_opt P_r) ∧
      (ch.bsEeDerivNum pm l P_r ≤ 0 → P_b_opt = l) ∧
      (0 ≤ ch.bsEeDerivNum pm u P_r → P_b_opt = u) ∧
      (0 < ch.bsEeDerivNum pm l P_r → ch.bsEeDerivNum pm u P_r < 0 →
        P_b_star ∈ Ioo l u ∧ P_b_opt = P_b_star) := by
  dsimp only; simp only [energyEfficiency_def, PowerModel.totalPower_eq_bs_affine,
    bsEeDerivNum_def] at hzero ⊢; exact Optimization.isMaxOn_div_affine_Icc_clamp
    (f := fun x ↦ ch.sumRate x P_r) pm.ampEffBS_pos (bs_const_pos pm hPr.le)
    (bs_sumRate_deriv ch hPr) (bs_deriv_bundle ch pm hPr).1 hpos hzero hl0 hlu
theorem maxRelayPower_suboptimal (pm : PowerModel) {P_b P_r_star P_r_max : ℝ} (hPb : 0 < P_b)
    (hpos : 0 < P_r_star) (hzero : ch.relayEeDerivNum pm P_b P_r_star = 0)
    (hlt : P_r_star < P_r_max) :
    ch.energyEfficiency pm P_b P_r_max < ch.energyEfficiency pm P_b P_r_star :=
  (ch.isMaxOn_energyEfficiency_relay_Ici pm hPb hpos hzero).2 P_r_max
    (lt_trans hpos hlt).le hlt.ne'
theorem maxBsPower_suboptimal (pm : PowerModel) {P_b_star P_r P_b_max : ℝ} (hPr : 0 < P_r)
    (hpos : 0 < P_b_star) (hzero : ch.bsEeDerivNum pm P_b_star P_r = 0)
    (hlt : P_b_star < P_b_max) :
    ch.energyEfficiency pm P_b_max P_r < ch.energyEfficiency pm P_b_star P_r :=
  (ch.isMaxOn_energyEfficiency_bs_Ici pm hPr hpos hzero).2 P_b_max (lt_trans hpos hlt).le hlt.ne'
private lemma not_concaveOn_of_quad_bound {F : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 < M) (h0 : F (0, 0) = 0)
    (h1 : 0 < F (1, 1)) (hq : ∀ t : ℝ, 0 < t → F (t, t) ≤ M * t ^ 2) :
    ¬ ConcaveOn ℝ (Ici 0 ×ˢ Ici 0) F := by
  intro hc; set t := min (1 / 2 : ℝ) (F (1, 1) / (2 * M))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 / 2 := min_le_left _ _; have hle : t ≤ F (1, 1) / (2 * M) := min_le_right _ _
  have htM := (le_div_iff₀ (show 0 < 2 * M by positivity)).mp hle
  have hmid := hc.2 (⟨le_rfl, le_rfl⟩ : ((0 : ℝ), (0 : ℝ)) ∈ Ici 0 ×ˢ Ici 0)
    (⟨zero_le_one, zero_le_one⟩ : ((1 : ℝ), (1 : ℝ)) ∈ Ici 0 ×ˢ Ici 0)
    (by linarith : 0 ≤ 1 - t) ht.le (sub_add_cancel 1 t)
  rw [show (1 - t) • ((0 : ℝ), (0 : ℝ)) + t • ((1 : ℝ), (1 : ℝ)) = (t, t) by ext <;> simp,
    h0, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hmid; nlinarith [hq t ht]
private lemma sumRate_diag_le_sq {t : ℝ} (ht : 0 < t) :
    ch.sumRate t t ≤ ((K : ℝ) * ch.bandwidth / (2 * Real.log 2) /
      (ch.bsTraceConst * ch.relayTraceConst * ch.relayNoiseVar * ch.userNoiseVar)) * t ^ 2 := by
  set P := ch.bsTraceConst * ch.relayTraceConst * ch.relayNoiseVar * ch.userNoiseVar
  set C0 := (K : ℝ) * ch.bandwidth / (2 * Real.log 2)
  have := ch.bsTraceConst_pos; have := ch.relayTraceConst_pos
  have := ch.relayNoiseVar_pos; have := ch.userNoiseVar_pos
  have hlog : Real.log (1 + ch.userSinr t t) ≤ ch.userSinr t t := by
    linarith [Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg one_pos
      (ch.userSinr_nonneg ht.le ht.le))]
  have hsinr : ch.userSinr t t ≤ t ^ 2 / P := by
    rw [ch.userSinr_eq_rational ht.le ht.le, ← sq]; exact div_le_div_of_nonneg_left (sq_nonneg t)
      (by positivity) (by linarith [show 0 ≤ ch.relayTraceConst * ch.userNoiseVar * t +
        ch.bsTraceConst * ch.relayNoiseVar * t by positivity])
  rw [ch.sumRate_eq_mul_userRate, userRate_def, Real.logb,
    show (K : ℝ) * (ch.bandwidth / 2 * (Real.log (1 + ch.userSinr t t) / Real.log 2)) =
      C0 * Real.log (1 + ch.userSinr t t) by dsimp only [C0]; ring,
    show (C0 / P) * t ^ 2 = C0 * (t ^ 2 / P) by ring]
  exact mul_le_mul_of_nonneg_left (hlog.trans hsinr) (ratePrefactor_pos ch).le
theorem not_concaveOn_sumRate :
    ¬ ConcaveOn ℝ (Ici 0 ×ˢ Ici 0) (fun p : ℝ × ℝ ↦ ch.sumRate p.1 p.2) := by
  have := ch.bsTraceConst_pos; have := ch.relayTraceConst_pos
  have := ch.relayNoiseVar_pos; have := ch.userNoiseVar_pos; have := ratePrefactor_pos ch
  exact not_concaveOn_of_quad_bound (by positivity) (ch.sumRate_zero_left 0)
    (ch.sumRate_pos one_pos one_pos) fun _ ht ↦ sumRate_diag_le_sq ch ht
theorem not_concaveOn_energyEfficiency (pm : PowerModel) :
    ¬ ConcaveOn ℝ (Ici 0 ×ˢ Ici 0) (fun p : ℝ × ℝ ↦ ch.energyEfficiency pm p.1 p.2) := by
  have := ch.bsTraceConst_pos; have := ch.relayTraceConst_pos
  have := ch.relayNoiseVar_pos; have := ch.userNoiseVar_pos; have := ratePrefactor_pos ch
  have hPsys := pm.systemPower_pos K N_r N_b; have := pm.ampEffBS_pos; have := pm.ampEffRelay_pos
  refine not_concaveOn_of_quad_bound (M := ((K : ℝ) * ch.bandwidth / (2 * Real.log 2) /
      (ch.bsTraceConst * ch.relayTraceConst * ch.relayNoiseVar * ch.userNoiseVar)) /
      pm.systemPower K N_r N_b) (by positivity) (ch.energyEfficiency_zero_left pm 0)
    (ch.energyEfficiency_pos pm one_pos one_pos) fun t ht ↦ ?_
  rw [energyEfficiency_def, div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_left (ch.sumRate_nonneg ht.le ht.le) hPsys
    (by rw [PowerModel.totalPower_def]; linarith [mul_pos pm.ampEffBS_pos ht,
      mul_pos pm.ampEffRelay_pos ht])).trans
    (div_le_div_of_nonneg_right (sumRate_diag_le_sq ch ht) hPsys.le)
private lemma localMin_second_deriv_nonneg {H H' : ℝ → ℝ} {a d2 δ : ℝ} (hδ : 0 < δ)
    (hmin : IsLocalMin H a) (hd1 : ∀ x ∈ Ioo (a - δ) (a + δ), HasDerivAt H (H' x) x)
    (hd2 : HasDerivAt H' d2 a) : H' a = 0 ∧ 0 ≤ d2 := by
  have ha0 : H' a = 0 := hmin.hasDerivAt_eq_zero (hd1 a ⟨by linarith, by linarith⟩)
  refine ⟨ha0, ?_⟩; by_contra hneg; push Not at hneg
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.mem_nhdsWithin_iff.mp
    (hd2.tendsto_slope_zero_right.eventually (Iio_mem_nhds hneg))
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.eventually_nhds_iff.mp hmin
  let r := min δ (min ε₁ ε₂); have hr : 0 < r := lt_min hδ (lt_min hε₁ hε₂)
  have hhr_δ := lt_of_lt_of_le (half_lt_self hr) (min_le_left _ _)
  have hab : a < a + r / 2 := by linarith [half_pos hr]
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope H H' hab
    (fun x hx ↦ (hd1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
    (fun x hx ↦ hd1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hct : 0 < c - a := sub_pos.mpr hc.1
  have hc_neg : (c - a)⁻¹ * (H' c - 0) < 0 := by
    simpa only [mem_ofPred_eq, smul_eq_mul, add_sub_cancel, ha0] using h1 ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hct]; linarith [hc.2,
        lt_of_lt_of_le (half_lt_self hr) ((min_le_right _ _).trans (min_le_left _ _))], hct⟩
  have hH'c := mul_lt_mul_of_pos_left hc_neg hct
  rw [← mul_assoc, mul_inv_cancel₀ hct.ne', one_mul, mul_zero, sub_zero, hc_eq,
    div_lt_iff₀ (sub_pos.mpr hab), zero_mul, sub_lt_zero] at hH'c
  have h2' : H a ≤ H (a + r / 2) := h2 (by
    rw [Real.dist_eq, show a + r / 2 - a = r / 2 by ring, abs_of_pos (half_pos hr)]
    exact lt_of_lt_of_le (half_lt_self hr) ((min_le_right _ _).trans (min_le_right _ _)))
  linarith
private lemma hasDerivAt_lin (c d s : ℝ) : HasDerivAt (fun t : ℝ ↦ c + t * d) d s := by
  simpa using ((hasDerivAt_id s).mul_const d).const_add c
private lemma hasDerivAt_div_lin {c d s : ℝ} (hpos : 0 < c + s * d) :
    HasDerivAt (fun t : ℝ ↦ d / (c + t * d)) (-(d / (c + s * d)) ^ 2) s := by
  convert ((hasDerivAt_lin c d s).inv hpos.ne').const_mul d using 1
  · ext; simp only [Pi.inv_apply, div_eq_mul_inv]
  · rw [div_pow, div_eq_mul_inv]; ring
private lemma log_one_add_le_quad_div {z : ℝ} (hz : 0 ≤ z) :
    Real.log (1 + z) ≤ z * (z + 2) / (2 * (z + 1)) := by
  let φ : ℝ → ℝ := fun t ↦ (t + 1) / 2 - (2 * (t + 1))⁻¹ - Real.log (1 + t)
  have hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt φ (t ^ 2 / (2 * (t + 1) ^ 2)) t := fun t ht ↦ by
    have ht1 : 0 < t + 1 := by linarith
    have hd2 : HasDerivAt (fun x ↦ (2 * (x + 1))⁻¹) (-2 / (2 * (t + 1)) ^ 2) t := by
      convert (hasDerivAt_lin 2 2 t).inv (by positivity : 2 + t * 2 ≠ 0) using 1 <;>
        [ext x; skip] <;> (congr 1; ring)
    convert (((by simpa using ((hasDerivAt_id t).add_const 1).div_const 2 :
        HasDerivAt (fun x ↦ (x + 1) / 2) (1 / 2) t).sub hd2).sub
      (by simpa only [mul_one, one_div] using (hasDerivAt_lin 1 1 t).log (by linarith))) using 1
    field_simp [ht1.ne']; ring
  have h0 : φ 0 ≤ φ z := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hderiv t (interior_subset ht)).deriv]; positivity)
    (le_rfl : (0 : ℝ) ∈ Ici 0) hz hz
  have hφz : φ z = z * (z + 2) / (2 * (z + 1)) - Real.log (1 + z) := by
    dsimp only [φ]; field_simp [(by linarith : z + 1 ≠ 0)]; ring
  linarith [show φ 0 = 0 by simp [φ]]
private lemma second_deriv_neg_xpos {u v x y p q_c : ℝ} (hu : 0 < u) (hv : 0 < v) (hx : 0 < x)
    (_hp : 0 < p) (hq : 0 < q_c) (hord : u * y ≤ v * x)
    (hsub : p * u + q_c * v < Real.log ((u + 1) * (v + 1) / (u + v + 1)))
    (hcrit : x / (u + 1) + y / (v + 1) - (x + y) / (u + v + 1) = p * x + q_c * y) :
    ((x + y) / (u + v + 1)) ^ 2 - (x / (u + 1)) ^ 2 - (y / (v + 1)) ^ 2 < 0 := by
  by_cases hbound : 2 * (u + 1) * y ≤ v * (v + 2) * x
  · have hid : (u + 1) ^ 2 * (v + 1) ^ 2 * (u + v + 1) ^ 2 *
        (-(((x + y) / (u + v + 1)) ^ 2 - (x / (u + 1)) ^ 2 - (y / (v + 1)) ^ 2)) =
        u * (v + 1) * (v * x - (u + 1) * y) ^ 2 + u * (u + v + 1) * (u + 1) ^ 2 * y ^ 2 +
        (u + v + 1) * (v + 1) * x * (v * (v + 2) * x - 2 * (u + 1) * y) := by
      field_simp [(by positivity : u + 1 ≠ 0), (by positivity : v + 1 ≠ 0),
        (by positivity : u + v + 1 ≠ 0)]; ring
    have h3 : 0 ≤ (u + v + 1) * (v + 1) * x * (v * (v + 2) * x - 2 * (u + 1) * y) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hbound)
    have hpos_rhs : 0 < (u + 1) ^ 2 * (v + 1) ^ 2 * (u + v + 1) ^ 2 *
        (-(((x + y) / (u + v + 1)) ^ 2 - (x / (u + 1)) ^ 2 - (y / (v + 1)) ^ 2)) := by
      rw [hid]; by_cases hy0 : y = 0; · simp only [hy0, mul_zero, sub_zero]; positivity
      · linarith [mul_pos (show 0 < u * (u + v + 1) * (u + 1) ^ 2 by positivity)
          (sq_pos_of_ne_zero hy0), show 0 ≤ u * (v + 1) * (v * x - (u + 1) * y) ^ 2 by positivity]
    linarith [pos_of_mul_pos_right hpos_rhs (by positivity)]
  · push Not at hbound; exfalso; set z := u * v / (u + v + 1)
    have hlog_eq : (u + 1) * (v + 1) / (u + v + 1) = 1 + z := by
      dsimp only [z]; field_simp [(by positivity : u + v + 1 ≠ 0)]; ring
    have hpq_eq : p * x + q_c * y =
        (v / ((u + 1) * (u + v + 1))) * x + (u / ((v + 1) * (u + v + 1))) * y := by
      rw [← hcrit]; field_simp [(by positivity : u + 1 ≠ 0), (by positivity : v + 1 ≠ 0),
        (by positivity : u + v + 1 ≠ 0)]; ring
    have hdiff : (u / x) * (p * x + q_c * y) - z * (z + 2) / (2 * (z + 1)) = u ^ 2 *
        (2 * (u + 1) * y - v * (v + 2) * x) / (2 * x * (u + 1) * (v + 1) * (u + v + 1)) := by
      rw [hpq_eq, show z + 1 = (u + 1) * (v + 1) / (u + v + 1) by linarith [hlog_eq]]
      dsimp only [z]; field_simp [hx.ne', (by positivity : u + 1 ≠ 0),
        (by positivity : v + 1 ≠ 0), (by positivity : u + v + 1 ≠ 0)]; ring
    linarith [hlog_eq ▸ log_one_add_le_quad_div (show 0 ≤ z by positivity),
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hx).mpr hord) hq.le,
      show (u / x) * (p * x + q_c * y) = p * u + q_c * (u * y / x) by field_simp [hx.ne'],
      show 0 < (u / x) * (p * x + q_c * y) - z * (z + 2) / (2 * (z + 1)) from
        hdiff ▸ div_pos (mul_pos (sq_pos_of_pos hu) (sub_pos.mpr hbound)) (by positivity)]
private lemma second_deriv_neg_at_critical {u v x y p q_c : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hxy : x ≠ 0 ∨ y ≠ 0) (hp : 0 < p) (hq : 0 < q_c)
    (hsub : p * u + q_c * v < Real.log ((u + 1) * (v + 1) / (u + v + 1)))
    (hcrit : x / (u + 1) + y / (v + 1) - (x + y) / (u + v + 1) = p * x + q_c * y) :
    ((x + y) / (u + v + 1)) ^ 2 - (x / (u + 1)) ^ 2 - (y / (v + 1)) ^ 2 < 0 := by
  have hpos_case : ∀ x' y' : ℝ, (0 < x' ∨ 0 < y') →
      x' / (u + 1) + y' / (v + 1) - (x' + y') / (u + v + 1) = p * x' + q_c * y' →
      ((x' + y') / (u + v + 1)) ^ 2 - (x' / (u + 1)) ^ 2 - (y' / (v + 1)) ^ 2 < 0 := by
    intro x' y' hor hc'; rcases le_total (u * y') (v * x') with hle | hge
    · have hx' : 0 < x' := hor.elim id fun hy' ↦
        pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hu hy') hle) hv.le
      exact second_deriv_neg_xpos hu hv hx' hp hq hle hsub hc'
    · have hy' : 0 < y' := hor.elim (fun hx' ↦
        pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hv hx') hge) hu.le) id
      convert second_deriv_neg_xpos hv hu hy' hq hp hge
        (by rw [add_comm (q_c * v), mul_comm (v + 1), add_comm v u]; exact hsub)
        (by rw [add_comm v u, add_comm y' x']; linarith) using 1; ring
  by_cases hpos : 0 < x ∨ 0 < y; · exact hpos_case x y hpos hcrit
  · push Not at hpos; have hneg : 0 < -x ∨ 0 < -y := hxy.imp
      (fun hx0 ↦ neg_pos.mpr (lt_of_le_of_ne hpos.1 hx0))
      (fun hy0 ↦ neg_pos.mpr (lt_of_le_of_ne hpos.2 hy0))
    convert hpos_case (-x) (-y) hneg
      (by linarith [hcrit, show (-x) / (u + 1) + (-y) / (v + 1) - (-x + -y) / (u + v + 1) +
        (x / (u + 1) + y / (v + 1) - (x + y) / (u + v + 1)) = 0 by ring]) using 1; ring
private lemma quasiconcaveOn_normalized_ee {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    QuasiconcaveOn ℝ (Ici 0 ×ˢ Ici 0) (fun p : ℝ × ℝ ↦
      Real.log ((p.1 + 1) * (p.2 + 1) / (p.1 + p.2 + 1)) / (α * p.1 + β * p.2 + γ)) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ Real.log (p.1 + 1) + Real.log (p.2 + 1) - Real.log (p.1 + p.2 + 1)
  let g : ℝ × ℝ → ℝ := fun p ↦ α * p.1 + β * p.2 + γ; let q : ℝ × ℝ → ℝ := fun p ↦ f p / g p
  have hf_eq (p : ℝ × ℝ) (h1 : 0 ≤ p.1) (h2 : 0 ≤ p.2) :
      Real.log ((p.1 + 1) * (p.2 + 1) / (p.1 + p.2 + 1)) = f p := by
    dsimp only [f]; rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have hg_pos (p : ℝ × ℝ) (h1 : 0 ≤ p.1) (h2 : 0 ≤ p.2) : 0 < g p := by dsimp only [g]; positivity
  rw [quasiconcaveOn_iff_min_le]
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), fun p₀ hp₀ p₁ hp₁ a b ha hb hab ↦ ?_⟩
  obtain ⟨hPb1, hPb2⟩ : 0 ≤ (a • p₀ + b • p₁).1 ∧ 0 ≤ (a • p₀ + b • p₁).2 :=
    ((convex_Ici 0).prod (convex_Ici 0)) hp₀ hp₁ ha hb hab
  rw [hf_eq p₀ hp₀.1 hp₀.2, hf_eq p₁ hp₁.1 hp₁.2, hf_eq _ hPb1 hPb2]
  change min (q p₀) (q p₁) ≤ q (a • p₀ + b • p₁); by_contra hlt; push Not at hlt
  set dx := p₁.1 - p₀.1; set dy := p₁.2 - p₀.2
  let P : ℝ → ℝ × ℝ := fun s ↦ (p₀.1 + s * dx, p₀.2 + s * dy)
  have hP_eq (s : ℝ) : P s = ((1 - s) * p₀.1 + s * p₁.1, (1 - s) * p₀.2 + s * p₁.2) := by
    ext <;> dsimp only [P, dx, dy] <;> ring
  have hseg : a • p₀ + b • p₁ = P b := by rw [hP_eq, show a = 1 - b by linarith]; ext <;> simp
  have hP1 (t : ℝ) : (P t).1 + 1 = (p₀.1 + 1) + t * dx := by dsimp only [P]; ring
  have hP2 (t : ℝ) : (P t).2 + 1 = (p₀.2 + 1) + t * dy := by dsimp only [P]; ring
  have hsum (t) : (P t).1 + (P t).2 + 1 = (p₀.1 + p₀.2 + 1) + t * (dx + dy) := by simp [P]; ring
  have hmin_pos : 0 < min (q p₀) (q p₁) := lt_of_le_of_lt (div_nonneg (by
    rw [← hf_eq _ hPb1 hPb2]
    exact Real.log_nonneg ((one_le_div (by positivity)).mpr (by nlinarith)))
    (hg_pos _ hPb1 hPb2).le) hlt
  have hp_pos (p : ℝ × ℝ) (h1 : 0 ≤ p.1) (h2 : 0 ≤ p.2) (hqp : 0 < q p) : 0 < p.1 ∧ 0 < p.2 :=
    ⟨lt_of_le_of_ne h1 fun h0 ↦ by simp [q, f, ← h0] at hqp,
      lt_of_le_of_ne h2 fun h0 ↦ by simp [q, f, ← h0] at hqp⟩
  have hp₀_pos := hp_pos p₀ hp₀.1 hp₀.2 (lt_of_lt_of_le hmin_pos (min_le_left _ _))
  have hp₁_pos := hp_pos p₁ hp₁.1 hp₁.2 (lt_of_lt_of_le hmin_pos (min_le_right _ _))
  have hP_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (P s).1 ∧ 0 < (P s).2 := fun s hs ↦ by
    rw [hP_eq]; dsimp only; rcases hs.1.eq_or_lt with rfl | hs_pos; · simpa using hp₀_pos
    · exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) hp₀.1)
          (mul_pos hs_pos hp₁_pos.1), add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr hs.2) hp₀.2) (mul_pos hs_pos hp₁_pos.2)⟩
  have hfP_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ f (P t))
      (dx / ((p₀.1 + 1) + s * dx) + dy / ((p₀.2 + 1) + s * dy) -
        (dx + dy) / ((p₀.1 + p₀.2 + 1) + s * (dx + dy))) s := fun s hs ↦ by
    obtain ⟨hu_s, hv_s⟩ := hP_pos s hs
    rw [show (fun t ↦ f (P t)) = fun t ↦ Real.log ((p₀.1 + 1) + t * dx) +
        Real.log ((p₀.2 + 1) + t * dy) - Real.log ((p₀.1 + p₀.2 + 1) + t * (dx + dy)) by
      ext t; dsimp only [f]; rw [hP1, hP2, hsum]]
    exact (((hasDerivAt_lin (p₀.1 + 1) dx s).log (by linarith [hP1 s])).add
      ((hasDerivAt_lin (p₀.2 + 1) dy s).log (by linarith [hP2 s]))).sub
      ((hasDerivAt_lin (p₀.1 + p₀.2 + 1) (dx + dy) s).log (by linarith [hsum s]))
  have hgP_deriv (s : ℝ) : HasDerivAt (fun t ↦ g (P t)) (α * dx + β * dy) s := by
    rw [show (fun t ↦ g (P t)) = fun t ↦ (α * p₀.1 + β * p₀.2 + γ) + t * (α * dx + β * dy) by
      ext t; dsimp only [g, P]; ring]; exact hasDerivAt_lin _ _ s
  have hqP_cont : ContinuousOn (fun s ↦ q (P s)) (Icc 0 1) := fun s hs ↦
    ((hfP_deriv s hs).continuousAt.div (hgP_deriv s).continuousAt
      (hg_pos (P s) (hP_pos s hs).1.le (hP_pos s hs).2.le).ne').continuousWithinAt
  obtain ⟨s_star, hs_mem, hs_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, by norm_num⟩ hqP_cont
  have hs_lt_min : q (P s_star) < min (q p₀) (q p₁) :=
    lt_of_le_of_lt (hs_min ⟨hb, by linarith⟩) (by dsimp only; rwa [← hseg])
  have hs_Ioo : s_star ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs_mem.1 fun h0 ↦ by
      subst h0; have hP0 : P 0 = p₀ := by ext <;> simp [P]
      linarith [min_le_left (q p₀) (q p₁), show q (P 0) = q p₀ by rw [hP0]],
    lt_of_le_of_ne hs_mem.2 fun h1 ↦ by
      subst h1; have hP1' : P 1 = p₁ := by ext <;> simp [P, dx, dy]
      linarith [min_le_right (q p₀) (q p₁), show q (P 1) = q p₁ by rw [hP1']]⟩
  set u_star := (P s_star).1; set v_star := (P s_star).2
  obtain ⟨hu_pos, hv_pos⟩ := hP_pos s_star hs_mem
  have hdxy : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra h0; push Not at h0
    have hp : p₁ = p₀ := Prod.ext (sub_eq_zero.mp h0.1) (sub_eq_zero.mp h0.2)
    rw [hseg, show P b = p₀ by ext <;> simp [P, dx, dy, hp], hp, min_self] at hlt
    exact lt_irrefl _ hlt
  set r₀ := q (P s_star); let H₀ : ℝ → ℝ := fun s ↦ f (P s) - r₀ * g (P s)
  have hr₀_pos : 0 < r₀ := div_pos (by
      rw [← hf_eq (P s_star) hu_pos.le hv_pos.le]
      exact Real.log_pos ((one_lt_div (by positivity)).mpr (by nlinarith)))
    (hg_pos (P s_star) hu_pos.le hv_pos.le)
  have hH₀_star : H₀ s_star = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ (hg_pos (P s_star) hu_pos.le hv_pos.le).ne').symm
  have hH₀_min : IsLocalMin H₀ s_star := by
    rw [IsLocalMin, IsMinFilter]; filter_upwards [Icc_mem_nhds hs_Ioo.1 hs_Ioo.2] with s hs
    rw [hH₀_star]; dsimp only [H₀]; linarith [(le_div_iff₀
      (hg_pos (P s) (hP_pos s hs).1.le (hP_pos s hs).2.le)).mp (hs_min hs)]
  set δ := min s_star (1 - s_star); have hδ : 0 < δ := lt_min hs_Ioo.1 (sub_pos.mpr hs_Ioo.2)
  let H₀' : ℝ → ℝ := fun s ↦ dx / ((p₀.1 + 1) + s * dx) + dy / ((p₀.2 + 1) + s * dy) -
    (dx + dy) / ((p₀.1 + p₀.2 + 1) + s * (dx + dy)) - r₀ * (α * dx + β * dy)
  have hd1 : ∀ s ∈ Ioo (s_star - δ) (s_star + δ), HasDerivAt H₀ (H₀' s) s := fun s hs ↦
    (hfP_deriv s ⟨by linarith [hs.1, min_le_left s_star (1 - s_star)],
      by linarith [hs.2, min_le_right s_star (1 - s_star)]⟩).sub ((hgP_deriv s).const_mul r₀)
  have hd2 : HasDerivAt H₀' (((dx + dy) / (u_star + v_star + 1)) ^ 2 -
      (dx / (u_star + 1)) ^ 2 - (dy / (v_star + 1)) ^ 2) s_star := by
    convert ((((hasDerivAt_div_lin (c := p₀.1 + 1) (d := dx) (s := s_star)
        (by linarith [hP1 s_star, hu_pos])).add
      (hasDerivAt_div_lin (c := p₀.2 + 1) (d := dy) (s := s_star)
        (by linarith [hP2 s_star, hv_pos]))).sub
      (hasDerivAt_div_lin (c := p₀.1 + p₀.2 + 1) (d := dx + dy) (s := s_star)
        (by linarith [hsum s_star, hu_pos, hv_pos]))).sub_const
      (r₀ * (α * dx + β * dy))) using 1
    dsimp only [u_star, v_star]; rw [hP1 s_star, hP2 s_star, hsum s_star]; ring
  obtain ⟨hcrit0, hd2_nonneg⟩ := localMin_second_deriv_nonneg hδ hH₀_min hd1 hd2
  have hcrit : dx / (u_star + 1) + dy / (v_star + 1) - (dx + dy) / (u_star + v_star + 1) =
      (r₀ * α) * dx + (r₀ * β) * dy := by
    dsimp only [H₀'] at hcrit0; rw [← hP1 s_star, ← hP2 s_star, ← hsum s_star] at hcrit0
    dsimp only [u_star, v_star] at hcrit0 ⊢; linarith
  have hsub : (r₀ * α) * u_star + (r₀ * β) * v_star <
      Real.log ((u_star + 1) * (v_star + 1) / (u_star + v_star + 1)) := by
    rw [hf_eq (P s_star) hu_pos.le hv_pos.le]
    dsimp only [H₀, g, u_star, v_star] at hH₀_star ⊢; linarith [mul_pos hr₀_pos hγ]
  linarith [second_deriv_neg_at_critical hu_pos hv_pos hdxy
    (mul_pos hr₀_pos hα) (mul_pos hr₀_pos hβ) hsub hcrit]
/-- **Joint Quasiconcavity of Energy Efficiency** on `[0, ∞) × [0, ∞)`. -/
theorem quasiconcaveOn_energyEfficiency (pm : PowerModel) :
    QuasiconcaveOn ℝ (Ici 0 ×ˢ Ici 0) (fun p : ℝ × ℝ ↦ ch.energyEfficiency pm p.1 p.2) := by
  set B := ch.bsTraceConst * ch.relayNoiseVar; set A := ch.relayTraceConst * ch.userNoiseVar
  set C0 := (K : ℝ) * ch.bandwidth / (2 * Real.log 2); have hC0 : 0 < C0 := ratePrefactor_pos ch
  have hB : 0 < B := mul_pos ch.bsTraceConst_pos ch.relayNoiseVar_pos
  have hA : 0 < A := mul_pos ch.relayTraceConst_pos ch.userNoiseVar_pos
  have := pm.ampEffBS_pos; have := pm.ampEffRelay_pos; set γ := pm.systemPower K N_r N_b / C0
  set α := pm.ampEffBS * B / C0; set β := pm.ampEffRelay * A / C0
  have hqc := quasiconcaveOn_normalized_ee (α := α) (β := β) (γ := γ) (by positivity)
    (by positivity) (div_pos (pm.systemPower_pos K N_r N_b) hC0)
  have heq : ∀ p : ℝ × ℝ, p ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) → ch.energyEfficiency pm p.1 p.2 =
      Real.log ((p.1 / B + 1) * (p.2 / A + 1) / (p.1 / B + p.2 / A + 1)) /
        (α * (p.1 / B) + β * (p.2 / A) + γ) := by
    rintro ⟨Pb, Pr⟩ ⟨(hPb : 0 ≤ Pb), (hPr : 0 ≤ Pr)⟩; dsimp only
    rw [energyEfficiency_def, ch.sumRate_eq_mul_log hPb hPr, PowerModel.totalPower_def]
    have hrat_arg : (Pb + ch.bsTraceConst * ch.relayNoiseVar) *
        (Pr + ch.relayTraceConst * ch.userNoiseVar) /
        (ch.relayTraceConst * ch.userNoiseVar * Pb + ch.bsTraceConst * ch.relayNoiseVar * Pr +
          ch.bsTraceConst * ch.relayTraceConst * ch.relayNoiseVar * ch.userNoiseVar) =
        (Pb + B) * (Pr + A) / (A * Pb + B * Pr + B * A) := by dsimp only [A, B]; ring
    have hrat_norm : (Pb + B) * (Pr + A) / (A * Pb + B * Pr + B * A) =
        (Pb / B + 1) * (Pr / A + 1) / (Pb / B + Pr / A + 1) := by
      field_simp [hB.ne', hA.ne', (by positivity : A * Pb + B * Pr + B * A ≠ 0),
        (by positivity : Pb / B + Pr / A + 1 ≠ 0)]
    rw [hrat_arg, hrat_norm, show α * (Pb / B) + β * (Pr / A) + γ =
        (pm.ampEffBS * Pb + pm.ampEffRelay * Pr + pm.systemPower K N_r N_b) / C0 by
      dsimp only [α, β, γ]; field_simp [hB.ne', hA.ne', hC0.ne']]
    have htot_ne : pm.ampEffBS * Pb + pm.ampEffRelay * Pr + pm.systemPower K N_r N_b ≠ 0 := by
      have := pm.systemPower_pos K N_r N_b; positivity
    dsimp only [C0] at hC0 ⊢; field_simp [hC0.ne', htot_ne]
  rw [quasiconcaveOn_iff_min_le] at hqc ⊢
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy := ((convex_Ici 0).prod (convex_Ici 0)) hx hy ha hb hab
  rw [heq x hx, heq y hy, heq (a • x + b • y) hxy]
  have hstep := hqc.2 (⟨div_nonneg hx.1 hB.le, div_nonneg hx.2 hA.le⟩ : (x.1 / B, x.2 / A) ∈
      Ici 0 ×ˢ Ici 0) (⟨div_nonneg hy.1 hB.le, div_nonneg hy.2 hA.le⟩ : (y.1 / B, y.2 / A) ∈
      Ici 0 ×ˢ Ici 0) ha hb hab
  rwa [show a • (x.1 / B, x.2 / A) + b • (y.1 / B, y.2 / A) =
    ((a • x + b • y).1 / B, (a • x + b • y).2 / A) by ext <;> simp <;> ring] at hstep
end RelayChannel
/-- Concrete `OptimizationSpec 2` on `sampleRelayChannel` with positive unequal QoS bounds. -/
noncomputable def sampleOptimizationSpec : OptimizationSpec 2 where
  maxBsPower := 10; maxBsPower_nonneg := by norm_num
  maxRelayPower := 8; maxRelayPower_nonneg := by norm_num
  minUserRate := fun k ↦
    if k = 0 then sampleRelayChannel.userRate 5 4 / 2 else sampleRelayChannel.userRate 5 4 / 3
  minUserRate_nonneg := fun k ↦ by
    have := sampleRelayChannel.userRate_pos (P_b := 5) (P_r := 4) (by norm_num) (by norm_num)
    by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte] <;> positivity
theorem nonempty_feasibleSet_sample :
    ((5 : ℝ), (4 : ℝ)) ∈ sampleRelayChannel.feasibleSet sampleOptimizationSpec ∧
      ((0 : ℝ), (0 : ℝ)) ∉ sampleRelayChannel.feasibleSet sampleOptimizationSpec := by
  have := sampleRelayChannel.userRate_pos (P_b := 5) (P_r := 4) (by norm_num) (by norm_num)
  refine ⟨⟨by norm_num, by norm_num [sampleOptimizationSpec], by norm_num,
    by norm_num [sampleOptimizationSpec], fun k ↦ ?_⟩, fun h0 ↦ ?_⟩
  · by_cases hk : k = 0 <;> simp only [sampleOptimizationSpec, hk, ↓reduceIte] <;> linarith
  · have hk0 := h0.2.2.2.2 0
    simp only [sampleOptimizationSpec, ↓reduceIte, RelayChannel.userRate_zero_left] at hk0
    linarith

@[simp] theorem sampleOptimizationSpec_maxBsPower :
    sampleOptimizationSpec.maxBsPower = 10 := by rfl

@[simp] theorem sampleOptimizationSpec_maxRelayPower :
    sampleOptimizationSpec.maxRelayPower = 8 := by rfl

theorem sampleOptimizationSpec_minUserRate (k : Fin 2) :
    sampleOptimizationSpec.minUserRate k =
      if k = 0 then sampleRelayChannel.userRate 5 4 / 2
      else sampleRelayChannel.userRate 5 4 / 3 := by rfl

end Papers.arxiv_2112_10496
