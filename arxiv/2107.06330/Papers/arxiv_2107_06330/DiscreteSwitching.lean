module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Lin, Yating Wang, Zecheng Zhang,
   "Multi-variance replica exchange stochastic gradient MCMC for inverse and forward Bayesian
   physics-informed neural network", arXiv:2107.06330v1, https://arxiv.org/abs/2107.06330v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06330.Defs
public import Papers.arxiv_2107_06330.ReLDSpace
public import PaperLib.Probability.LinearQuadraticGaussian.Picard
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import TauCeti.Probability.Renewal.Restart.Exponential
public import TauCeti.Probability.Renewal.Exponential.Independence

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.MeasurableSpace.Sup
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Finance.SimpleStrategy.Basic
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Discrete Euler Grid and Semi-Discrete Switching Scheme (Subsection 4.1)

Constructive formalization on `ReLDSpace d` with `reLDGridFiltration d r η` of the discrete
Euler grid process (eq. (16)) and its continuous-time semi-discrete interpolation (eq. (17))
for Subsection 4.1 of Lin–Wang–Zhang (`arXiv:2107.06330`), proved under standard Lean axioms.

## Main declarations

* **Grid timing & indices**: `gridTime`, `gridFloorIdx`, `gridPrevIdx`.
* **Causal Poisson count**: `causalCount`, `measurable_causalCount`, `measurable_causalCount_grid`,
  `causalCount_ae_eq_renewalCountNat`, `monotone_causalCount`.
* **Discrete grid Euler process**: `discResRatio`, `discFlipCond`, `discGridPair`, `discGridBeta`,
  `discGridState`, `discStepFlip`, `measurable_discGridPair`, `measurable_discGridBeta`,
  `measurable_discGridState`, `discGridState_noResJump`.

## Source correspondence

* `main26.tex`:
  Subsection 4.1, eq. (16) (lines 356–363).
-/

namespace Papers.arxiv_2107_06330

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 1. Grid Timing and Indices -/

section GridTiming

/-- `k`-th discrete grid time `k * η` in `ℝ≥0`. -/
def gridTime (η : ℝ) (k : ℕ) : ℝ≥0 := ((k : ℝ) * η).toNNReal

/-- Definitional unfolding of `gridTime`. -/
theorem gridTime_def (η : ℝ) (k : ℕ) : gridTime η k = ((k : ℝ) * η).toNNReal := by rfl

/-- At `k = 0`, `gridTime η 0 = 0`. -/
@[simp]
theorem gridTime_zero (η : ℝ) : gridTime η 0 = 0 := by simp [gridTime_def]

/-- Real coercion of `gridTime η k` when `0 ≤ η`. -/
theorem gridTime_coe_of_nonneg {η : ℝ} (hη : 0 ≤ η) (k : ℕ) :
    (gridTime η k : ℝ) = (k : ℝ) * η := by
  rw [gridTime_def, Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg k) hη)]

/-- `gridTime η` is strictly monotone when `0 < η`. -/
theorem strictMono_gridTime {η : ℝ} (hη : 0 < η) : StrictMono (gridTime η) := by
  intro a b hab
  rw [← NNReal.coe_lt_coe, gridTime_coe_of_nonneg hη.le a, gridTime_coe_of_nonneg hη.le b]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) hη

/-- `gridTime η` is monotone when `0 ≤ η`. -/
theorem monotone_gridTime {η : ℝ} (hη : 0 ≤ η) : Monotone (gridTime η) := by
  intro a b hab
  rw [← NNReal.coe_le_coe, gridTime_coe_of_nonneg hη a, gridTime_coe_of_nonneg hη b]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hη

/-- Real step identity `(gridTime η (k + 1) : ℝ) = (gridTime η k : ℝ) + η` when `0 ≤ η`. -/
theorem gridTime_succ {η : ℝ} (hη : 0 ≤ η) (k : ℕ) :
    (gridTime η (k + 1) : ℝ) = (gridTime η k : ℝ) + η := by
  rw [gridTime_coe_of_nonneg hη, gridTime_coe_of_nonneg hη, Nat.cast_add, Nat.cast_one]
  ring

/-- Floor grid index `⌊t / η⌋₊`. -/
def gridFloorIdx (η : ℝ) (t : ℝ≥0) : ℕ := Nat.floor ((t : ℝ) / η)

/-- Definitional unfolding of `gridFloorIdx`. -/
theorem gridFloorIdx_def (η : ℝ) (t : ℝ≥0) :
    gridFloorIdx η t = Nat.floor ((t : ℝ) / η) := by rfl

/-- `gridTime η (gridFloorIdx η t) ≤ t` when `0 < η`. -/
theorem gridTime_gridFloorIdx_le {η : ℝ} (hη : 0 < η) (t : ℝ≥0) :
    gridTime η (gridFloorIdx η t) ≤ t := by
  rw [← NNReal.coe_le_coe, gridTime_coe_of_nonneg hη.le, gridFloorIdx_def]
  exact (le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg t.coe_nonneg hη.le))

/-- `t < gridTime η (gridFloorIdx η t + 1)` when `0 < η`. -/
theorem lt_gridTime_gridFloorIdx_succ {η : ℝ} (hη : 0 < η) (t : ℝ≥0) :
    t < gridTime η (gridFloorIdx η t + 1) := by
  rw [← NNReal.coe_lt_coe, gridTime_coe_of_nonneg hη.le, gridFloorIdx_def, Nat.cast_add,
    Nat.cast_one]
  exact (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)

/-- Previous grid index `⌈t / η⌉₊ - 1` indexing left-continuous semi-discrete intervals
`(kη, (k + 1)η]`. -/
def gridPrevIdx (η : ℝ) (t : ℝ≥0) : ℕ := Nat.ceil ((t : ℝ) / η) - 1

/-- Definitional unfolding of `gridPrevIdx`. -/
theorem gridPrevIdx_def (η : ℝ) (t : ℝ≥0) :
    gridPrevIdx η t = Nat.ceil ((t : ℝ) / η) - 1 := by rfl

/-- At `t = 0`, `gridPrevIdx η 0 = 0`. -/
@[simp]
theorem gridPrevIdx_zero (η : ℝ) : gridPrevIdx η 0 = 0 := by simp [gridPrevIdx_def]

/-- On `(gridTime η k, gridTime η (k + 1)]`, `gridPrevIdx η t = k` when `0 < η`. -/
theorem gridPrevIdx_eq_of_mem_Ioc {η : ℝ} (hη : 0 < η) {k : ℕ} {t : ℝ≥0}
    (h1 : gridTime η k < t) (h2 : t ≤ gridTime η (k + 1)) : gridPrevIdx η t = k := by
  rw [gridPrevIdx_def]
  rw [← NNReal.coe_lt_coe, gridTime_coe_of_nonneg hη.le k] at h1
  rw [← NNReal.coe_le_coe, gridTime_coe_of_nonneg hη.le (k + 1)] at h2
  have hc : Nat.ceil ((t : ℝ) / η) = k + 1 :=
    (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mpr
      ⟨(lt_div_iff₀ hη).mpr (by exact_mod_cast h1),
       (div_le_iff₀ hη).mpr (by exact_mod_cast h2)⟩
  rw [hc, Nat.add_sub_cancel]

/-- For `0 < η` and `0 < t`, `gridTime η (gridPrevIdx η t) < t`. -/
theorem gridTime_gridPrevIdx_lt {η : ℝ} (hη : 0 < η) {t : ℝ≥0} (ht : 0 < t) :
    gridTime η (gridPrevIdx η t) < t := by
  have hpos : 0 < (t : ℝ) / η := div_pos (NNReal.coe_pos.mpr ht) hη
  have hceil_pos : 0 < Nat.ceil ((t : ℝ) / η) := Nat.ceil_pos.mpr hpos
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one.mpr hceil_pos
  have hlt : (k : ℝ) < (t : ℝ) / η := by
    have := (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mp hk
    exact_mod_cast this.1
  rw [gridPrevIdx_def, hk, Nat.add_sub_cancel, ← NNReal.coe_lt_coe,
    gridTime_coe_of_nonneg hη.le]
  exact (lt_div_iff₀ hη).mp hlt

/-- For `0 < η` and `0 < t`, `t ≤ gridTime η (gridPrevIdx η t + 1)`. -/
theorem le_gridTime_gridPrevIdx_succ {η : ℝ} (hη : 0 < η) {t : ℝ≥0} (ht : 0 < t) :
    t ≤ gridTime η (gridPrevIdx η t + 1) := by
  have hpos : 0 < (t : ℝ) / η := div_pos (NNReal.coe_pos.mpr ht) hη
  have hceil_pos : 0 < Nat.ceil ((t : ℝ) / η) := Nat.ceil_pos.mpr hpos
  rw [gridPrevIdx_def, Nat.sub_add_cancel hceil_pos, ← NNReal.coe_le_coe,
    gridTime_coe_of_nonneg hη.le]
  exact (div_le_iff₀ hη).mp (Nat.le_ceil _)

/-- `gridPrevIdx` is monotone on `ℝ≥0` when `0 < η`. -/
theorem monotone_gridPrevIdx {η : ℝ} (hη : 0 < η) : Monotone (gridPrevIdx η) := by
  intro s t hst
  rw [gridPrevIdx_def, gridPrevIdx_def]
  exact Nat.sub_le_sub_right
    (Nat.ceil_mono (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr hst) hη.le)) 1

end GridTiming

/-! ### 2. Causal Poisson Count `causalCount` -/

section CausalCount

/-- Non-peeking causal Poisson arrival count up to time `t`, reading only `reLDArrival r m ω ≤ t`
without checking asymptotic nonexplosion at infinity. -/
def causalCount {d : ℕ} (r : ℝ) (t : ℝ≥0) (ω : ReLDSpace d) : ℕ :=
  by classical exact if h : ∃ n : ℕ, t < reLDArrival r (n + 1) ω then Nat.find h else 0

/-- Definitional unfolding of `causalCount`. -/
theorem causalCount_def {d : ℕ} (r : ℝ) (t : ℝ≥0) (ω : ReLDSpace d) :
    causalCount r t ω =
      by classical exact if h : ∃ n : ℕ, t < reLDArrival r (n + 1) ω then Nat.find h else 0 := by
  rfl

private lemma reLDArrival_le_iff_of_pos {d : ℕ} {r : ℝ} (hr : 0 < r) (m : ℕ) (t : ℝ≥0)
    (ω : ReLDSpace d) :
    reLDArrival r m ω ≤ t ↔
      (arrival (fun k (x : ClockMarkSpace) ↦ x.1 k) m ω.2 : ℝ) ≤ r * (t : ℝ) := by
  rw [reLDArrival_of_pos hr]
  have hcoe : (arrival (fun k (x : ReLDSpace d) ↦ x.2.1 k) m ω : ℝ) =
      (arrival (fun k (x : ClockMarkSpace) ↦ x.1 k) m ω.2 : ℝ) := by
    rw [arrival_def, arrival_def]
  rw [← NNReal.coe_le_coe, NNReal.coe_div, Real.coe_toNNReal r hr.le, div_le_iff₀ hr, mul_comm,
    hcoe]

private lemma measurable_clockObs_reLD {d : ℕ} {r : ℝ} (hr : 0 < r) (k : ℕ) {s t : ℝ≥0}
    (hst : s ≤ t) :
    Measurable[reLDFiltration d r t] (fun ω : ReLDSpace d ↦
      (decide (reLDArrival r (k + 1) ω ≤ s),
        if reLDArrival r (k + 1) ω ≤ s then reLDMark k ω else 0)) := by
  let g : ClockMarkSpace → Bool × ℝ := fun tv ↦
    (decide ((arrival (fun j (x : ClockMarkSpace) ↦ x.1 j) (k + 1) tv : ℝ) ≤ r * (s : ℝ)),
      if (arrival (fun j (x : ClockMarkSpace) ↦ x.1 j) (k + 1) tv : ℝ) ≤ r * (s : ℝ) then
        tv.2.1 k
      else 0)
  have hg : Measurable[clockFiltration r t] g := (comap_measurable g).mono (by
    rw [clockFiltration_apply]; exact le_iSup_of_le k (le_iSup_of_le ⟨s, hst⟩ le_rfl)) le_rfl
  have hobs : Measurable[reLDFiltration d r t] (fun ω : ReLDSpace d ↦ g ω.2) :=
    (hg.comp (comap_measurable Prod.snd)).mono (by rw [reLDFiltration_apply]; exact le_sup_right)
      le_rfl
  rw [show (fun ω : ReLDSpace d ↦ (decide (reLDArrival r (k + 1) ω ≤ s),
      if reLDArrival r (k + 1) ω ≤ s then reLDMark k ω else 0)) = fun ω ↦ g ω.2 by
    ext ω <;> simp [g, reLDArrival_le_iff_of_pos hr]]
  exact hobs

private lemma measurableSet_reLDArrival_le {d : ℕ} {r : ℝ} (hr : 0 < r) (m : ℕ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    MeasurableSet[reLDFiltration d r t] {ω : ReLDSpace d | reLDArrival r m ω ≤ s} := by
  cases m with
  | zero => simp [reLDArrival_zero]
  | succ k =>
    have hpre : {ω : ReLDSpace d | reLDArrival r (k + 1) ω ≤ s} =
        (fun ω ↦ (decide (reLDArrival r (k + 1) ω ≤ s),
          if reLDArrival r (k + 1) ω ≤ s then reLDMark k ω else 0).1) ⁻¹' {true} := by
      ext ω; simp
    rw [hpre]
    exact (measurable_fst.comp (measurable_clockObs_reLD hr k hst)) (measurableSet_singleton true)

private lemma measurable_reLDMark_ite_le {d : ℕ} {r : ℝ} (hr : 0 < r) (k : ℕ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[reLDFiltration d r t]
      (fun ω : ReLDSpace d ↦ if reLDArrival r (k + 1) ω ≤ s then reLDMark k ω else 0) :=
  measurable_snd.comp (measurable_clockObs_reLD hr k hst)

/-- For every `m < causalCount r t ω`, `reLDArrival r (m + 1) ω ≤ t`. -/
theorem reLDArrival_succ_le_of_lt_causalCount {d : ℕ} {r : ℝ} {t : ℝ≥0} {ω : ReLDSpace d} {m : ℕ}
    (hm : m < causalCount r t ω) : reLDArrival r (m + 1) ω ≤ t := by
  classical
  rw [causalCount_def] at hm
  split_ifs at hm with h
  · exact not_lt.mp (Nat.find_min h hm)
  · omega

/-- If `n ≥ 1`, `causalCount r t ω = n` iff `reLDArrival r n ω ≤ t ∧ t < reLDArrival r (n + 1) ω`.
-/
theorem causalCount_eq_succ_iff {d : ℕ} (r : ℝ) (t : ℝ≥0) (ω : ReLDSpace d) (n : ℕ) :
    causalCount r t ω = n + 1 ↔
      reLDArrival r (n + 1) ω ≤ t ∧ t < reLDArrival r (n + 2) ω := by
  classical
  rw [causalCount_def]
  constructor
  · intro h
    split_ifs at h with hex
    refine ⟨not_lt.mp (Nat.find_min hex (by omega)), ?_⟩
    simpa only [h] using Nat.find_spec hex
  · rintro ⟨h1, h2⟩
    have hex : ∃ m : ℕ, t < reLDArrival r (m + 1) ω := ⟨n + 1, h2⟩
    rw [dite_eq_left hex]
    refine le_antisymm (Nat.find_min' hex h2) ?_
    by_contra! hlt
    have hm : Nat.find hex ≤ n := Nat.lt_succ_iff.mp hlt
    have hle := monotone_reLDArrival r ω (Nat.add_le_add_right hm 1)
    exact (Nat.find_spec hex).not_ge (hle.trans h1)

/-- At `n = 0`, `causalCount r t ω = 0` iff `t < reLDArrival r 1 ω` or every positive-index
arrival is at most `t`. -/
theorem causalCount_eq_zero_iff {d : ℕ} (r : ℝ) (t : ℝ≥0) (ω : ReLDSpace d) :
    causalCount r t ω = 0 ↔
      t < reLDArrival r 1 ω ∨ ∀ m : ℕ, reLDArrival r (m + 1) ω ≤ t := by
  classical
  rw [causalCount_def]
  by_cases hex : ∃ m : ℕ, t < reLDArrival r (m + 1) ω
  · rw [dite_eq_left hex]
    constructor
    · intro h0; left; simpa only [h0] using Nat.find_spec hex
    · rintro (h1 | hall)
      · exact Nat.eq_zero_of_le_zero (Nat.find_min' hex h1)
      · obtain ⟨m, hm⟩ := hex; exact absurd (hall m) hm.not_ge
  · rw [dite_eq_right hex]
    exact ⟨fun _ ↦ Or.inr fun m ↦ not_lt.mp fun h ↦ hex ⟨m, h⟩, fun _ ↦ rfl⟩

/-- `causalCount r t` is `reLDFiltration d r t`-measurable when `0 < r`. -/
theorem measurable_causalCount {d : ℕ} {r : ℝ} (hr : 0 < r) (t : ℝ≥0) :
    Measurable[reLDFiltration d r t] (causalCount r t) := by
  let _ : MeasurableSpace (ReLDSpace d) := reLDFiltration d r t
  intro s _
  rw [show causalCount r t ⁻¹' s = ⋃ n ∈ s, causalCount r t ⁻¹' {n} by ext ω; simp]
  refine MeasurableSet.biUnion (Set.to_countable s) fun n _ ↦ ?_
  cases n with
  | zero =>
    have heq : causalCount r t ⁻¹' {0} =
        {ω : ReLDSpace d | reLDArrival r 1 ω ≤ t}ᶜ ∪
          ⋂ m : ℕ, {ω : ReLDSpace d | reLDArrival r (m + 1) ω ≤ t} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff,
        Set.mem_ofPred_eq, Set.mem_iInter, not_le]
      exact causalCount_eq_zero_iff r t ω
    rw [heq]
    exact (measurableSet_reLDArrival_le hr 1 le_rfl).compl.union
      (MeasurableSet.iInter fun m ↦ measurableSet_reLDArrival_le hr (m + 1) le_rfl)
  | succ n =>
    have heq : causalCount r t ⁻¹' {n + 1} =
        {ω : ReLDSpace d | reLDArrival r (n + 1) ω ≤ t} ∩
          {ω : ReLDSpace d | reLDArrival r (n + 2) ω ≤ t}ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq, not_le]
      exact causalCount_eq_succ_iff r t ω n
    rw [heq]
    exact (measurableSet_reLDArrival_le hr (n + 1) le_rfl).inter
      (measurableSet_reLDArrival_le hr (n + 2) le_rfl).compl

/-- `causalCount r t` is `reLDGridFiltration d r η t`-measurable when `0 < r`. -/
theorem measurable_causalCount_grid {d : ℕ} {r : ℝ} (hr : 0 < r) (η : ℝ) (t : ℝ≥0) :
    Measurable[reLDGridFiltration d r η t] (causalCount r t) :=
  (measurable_causalCount hr t).mono (reLDFiltration_le_reLDGridFiltration d r η t) le_rfl

/-- On any nonexplosive path, `causalCount r t ω = n` iff
`reLDArrival r n ω ≤ t ∧ t < reLDArrival r (n + 1) ω`. -/
theorem causalCount_eq_iff_of_tendsto {d : ℕ} {r : ℝ} (hr : 0 < r) (t : ℝ≥0) {ω : ReLDSpace d}
    (htend : Tendsto (fun m ↦ arrival (fun k (x : ReLDSpace d) ↦ reLDExp k x) m ω) atTop atTop)
    (n : ℕ) :
    causalCount r t ω = n ↔ reLDArrival r n ω ≤ t ∧ t < reLDArrival r (n + 1) ω := by
  have hrpos : (0 : ℝ≥0) < r.toNNReal := NNReal.coe_pos.mp (by
    rw [Real.coe_toNNReal r hr.le]; exact hr)
  have hex : ∃ m : ℕ, t < reLDArrival r (m + 1) ω := by
    obtain ⟨m, hm⟩ := (tendsto_atTop.mp (htend.comp (tendsto_add_atTop_nat 1))
      (r.toNNReal * t + 1)).exists
    refine ⟨m, ?_⟩
    rw [reLDArrival_of_pos hr, lt_div_iff₀ hrpos, mul_comm]
    have hm' : r.toNNReal * t + 1 ≤ arrival (fun k (x : ReLDSpace d) ↦ reLDExp k x) (m + 1) ω :=
      hm
    simpa only [reLDExp_apply] using (lt_add_one (r.toNNReal * t)).trans_le hm'
  cases n with
  | zero =>
    rw [causalCount_eq_zero_iff, reLDArrival_zero]
    constructor
    · rintro (h | hall)
      · exact ⟨zero_le, h⟩
      · obtain ⟨m, hm⟩ := hex; exact absurd (hall m) hm.not_ge
    · rintro ⟨_, h⟩; exact Or.inl h
  | succ n =>
    exact causalCount_eq_succ_iff r t ω n

/-- On any nonexplosive path, `causalCount r t ω` equals `renewalCountNat` at time `r.toNNReal * t`
when `0 < r`. -/
theorem causalCount_eq_renewalCountNat_of_tendsto {d : ℕ} {r : ℝ} (hr : 0 < r) (t : ℝ≥0)
    {ω : ReLDSpace d}
    (htend : Tendsto (fun m ↦ arrival (fun k (x : ReLDSpace d) ↦ reLDExp k x) m ω) atTop atTop) :
    causalCount r t ω = renewalCountNat (fun m ω' ↦ reLDExp m ω') (r.toNNReal * t) ω := by
  symm
  rw [renewalCountNat_eq_iff htend]
  have hspec := (causalCount_eq_iff_of_tendsto hr t htend (causalCount r t ω)).mp rfl
  have hrpos : (0 : ℝ≥0) < r.toNNReal := NNReal.coe_pos.mp (by
    rw [Real.coe_toNNReal r hr.le]; exact hr)
  constructor
  · have h1 := hspec.1
    rw [reLDArrival_of_pos hr, div_le_iff₀ hrpos, mul_comm] at h1
    simpa only [reLDExp_apply] using h1
  · have h2 := hspec.2
    rw [reLDArrival_of_pos hr, lt_div_iff₀ hrpos, mul_comm] at h2
    simpa only [reLDExp_apply] using h2

/-- Almost surely under `reLDMeasure d`, `causalCount r t` agrees with
`renewalCountNat (fun m ω' ↦ reLDExp m ω') (r.toNNReal * t)` when `0 < r`. -/
theorem causalCount_ae_eq_renewalCountNat {d : ℕ} {r : ℝ} (hr : 0 < r) (t : ℝ≥0) :
    causalCount (d := d) r t =ᵐ[reLDMeasure d]
      renewalCountNat (fun m ω' ↦ reLDExp m ω') (r.toNNReal * t) := by
  filter_upwards [ae_pos_reLDExp_and_tendsto_arrival d] with ω ⟨_, htend⟩
  exact causalCount_eq_renewalCountNat_of_tendsto hr t htend

/-- Almost surely under `reLDMeasure d`, `t ↦ causalCount r t ω` is monotone when `0 < r`. -/
theorem monotone_causalCount {d : ℕ} {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂reLDMeasure d, Monotone (fun t ↦ causalCount r t ω) := by
  filter_upwards [ae_pos_reLDExp_and_tendsto_arrival d] with ω ⟨_, htend⟩ s t hst
  dsimp only
  rw [causalCount_eq_renewalCountNat_of_tendsto hr s htend,
    causalCount_eq_renewalCountNat_of_tendsto hr t htend]
  exact monotone_renewalCountNat _ ω (mul_le_mul_of_nonneg_left hst bot_le)

end CausalCount

/-! ### 3. Coupled Discrete Grid State and Euler Iterate (`eq. (12)`) -/

section DiscreteGrid

/-- Residual mark acceptance threshold `q = (rη - (1 - e^{-rη})) / e^{-rη}` when `0 < r * η`
(and `0` otherwise), matching the exact Poisson-to-Bernoulli probability `r * p * η` in eq. (12). -/
def discResRatio (r η : ℝ) : ℝ :=
  if 0 < r * η then (r * η - (1 - Real.exp (-(r * η)))) / Real.exp (-(r * η)) else 0

/-- Definitional unfolding of `discResRatio`. -/
theorem discResRatio_def (r η : ℝ) :
    discResRatio r η =
      if 0 < r * η then (r * η - (1 - Real.exp (-(r * η)))) / Real.exp (-(r * η)) else 0 := by
  rfl

/-- `discResRatio r η` is always nonnegative. -/
theorem discResRatio_nonneg (r η : ℝ) : 0 ≤ discResRatio r η := by
  rw [discResRatio_def]
  split_ifs with h
  · refine div_nonneg ?_ (Real.exp_pos _).le
    have hle := Real.add_one_le_exp (-(r * η))
    linarith
  · exact le_rfl

/-- When `r * η ≤ 1`, `discResRatio r η ≤ 1`. -/
theorem discResRatio_le_one {r η : ℝ} (h : r * η ≤ 1) : discResRatio r η ≤ 1 := by
  rw [discResRatio_def]
  split_ifs with hp
  · rw [div_le_one (Real.exp_pos _)]
    linarith
  · exact zero_le_one

/-- Auxiliary flip predicate at grid step `k` given current state `β`. -/
def discFlipCond {d : ℕ} (η τ₁ τ₂ r : ℝ) (k : ℕ) (β : EuclideanSpace ℝ (Fin 2 × Fin d))
    (ω : ReLDSpace d) : Prop :=
  let t₀ := gridTime η k
  let t₁ := gridTime η (k + 1)
  let n₀ := causalCount r t₀ ω
  let n₁ := causalCount r t₁ ω
  let p := clippedSwapRate (harmonicEnergy d) τ₁ τ₂ (twoChainSplit₀ β) (twoChainSplit₁ β)
  let q := discResRatio r η
  0 < η ∧ 0 < r ∧ ((n₀ < n₁ ∧ reLDMark n₀ ω ≤ p) ∨ (n₀ = n₁ ∧ reLDResMark k ω ≤ q * p))

/-- Definitional unfolding of `discFlipCond`. -/
theorem discFlipCond_def {d : ℕ} (η τ₁ τ₂ r : ℝ) (k : ℕ) (β : EuclideanSpace ℝ (Fin 2 × Fin d))
    (ω : ReLDSpace d) :
    discFlipCond η τ₁ τ₂ r k β ω =
      (0 < η ∧ 0 < r ∧
        ((causalCount r (gridTime η k) ω < causalCount r (gridTime η (k + 1)) ω ∧
            reLDMark (causalCount r (gridTime η k) ω) ω ≤
              clippedSwapRate (harmonicEnergy d) τ₁ τ₂
                (twoChainSplit₀ β) (twoChainSplit₁ β)) ∨
          (causalCount r (gridTime η k) ω = causalCount r (gridTime η (k + 1)) ω ∧
            reLDResMark k ω ≤
              discResRatio r η *
                clippedSwapRate (harmonicEnergy d) τ₁ τ₂
                  (twoChainSplit₀ β) (twoChainSplit₁ β)))) := by
  rfl

/-- Coupled discrete grid iterate `(β_k, z_k)` (`eq. (12)`, `main26.tex:358`) using
`twoChainDrift (harmonicEnergy d) β_k = -∇G(β_k) = -β_k`. -/
def discGridPair {d : ℕ} (η τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) :
    ℕ → ReLDSpace d → EuclideanSpace ℝ (Fin 2 × Fin d) × Fin 2
  | 0, _ => (β₀, 0)
  | k + 1, ω =>
    let pair := discGridPair η τ₁ τ₂ r β₀ k ω
    let βk := pair.1
    let zk := pair.2
    let t₀ := gridTime η k
    let t₁ := gridTime η (k + 1)
    let βNext := βk + ((t₁ : ℝ) - (t₀ : ℝ)) • twoChainDrift (harmonicEnergy d) βk +
      ∑ j : Fin 2 × Fin d,
        (reLDBrownian d j t₁ ω - reLDBrownian d j t₀ ω) • twoChainDiffCol d τ₁ τ₂ zk j
    let zNext := by classical exact if discFlipCond η τ₁ τ₂ r k βk ω then 1 - zk else zk
    (βNext, zNext)

/-- Discrete Euler grid vector state `β^η(k)` (`eq. (12)`). -/
def discGridBeta {d : ℕ} (η τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (k : ℕ) (ω : ReLDSpace d) : EuclideanSpace ℝ (Fin 2 × Fin d) :=
  (discGridPair η τ₁ τ₂ r β₀ k ω).1

/-- Discrete Euler grid switching state `z_k ∈ Fin 2` (`eq. (12)`). -/
def discGridState {d : ℕ} (η τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (k : ℕ) (ω : ReLDSpace d) : Fin 2 :=
  (discGridPair η τ₁ τ₂ r β₀ k ω).2

/-- Flip predicate of the discrete grid switching state at step `k`. -/
def discStepFlip {d : ℕ} (η τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (k : ℕ) (ω : ReLDSpace d) : Prop :=
  discFlipCond η τ₁ τ₂ r k (discGridBeta η τ₁ τ₂ r β₀ k ω) ω

/-- Definitional unfolding of `discGridBeta`. -/
theorem discGridBeta_def {d : ℕ} (η τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (k : ℕ) (ω : ReLDSpace d) :
    discGridBeta η τ₁ τ₂ r β₀ k ω = (discGridPair η τ₁ τ₂ r β₀ k ω).1 := by rfl

/-- Definitional unfolding of `discGridState`. -/
theorem discGridState_def {d : ℕ} (η τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (k : ℕ) (ω : ReLDSpace d) :
    discGridState η τ₁ τ₂ r β₀ k ω = (discGridPair η τ₁ τ₂ r β₀ k ω).2 := by rfl

/-- Definitional unfolding of `discStepFlip`. -/
theorem discStepFlip_def {d : ℕ} (η τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (k : ℕ) (ω : ReLDSpace d) :
    discStepFlip η τ₁ τ₂ r β₀ k ω =
      discFlipCond η τ₁ τ₂ r k (discGridBeta η τ₁ τ₂ r β₀ k ω) ω := by rfl

/-- At `k = 0`, `discGridBeta` equals `β₀`. -/
@[simp]
theorem discGridBeta_zero {d : ℕ} (η τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (ω : ReLDSpace d) :
    discGridBeta η τ₁ τ₂ r β₀ 0 ω = β₀ := by rfl

/-- At `k = 0`, `discGridState` equals `0`. -/
@[simp]
theorem discGridState_zero {d : ℕ} (η τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (ω : ReLDSpace d) :
    discGridState η τ₁ τ₂ r β₀ 0 ω = 0 := by rfl

/-- Euler update identity for `discGridBeta` at step `k + 1`. -/
theorem discGridBeta_succ {d : ℕ} (η τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (k : ℕ) (ω : ReLDSpace d) :
    discGridBeta η τ₁ τ₂ r β₀ (k + 1) ω =
      discGridBeta η τ₁ τ₂ r β₀ k ω +
        ((gridTime η (k + 1) : ℝ) - (gridTime η k : ℝ)) •
          twoChainDrift (harmonicEnergy d) (discGridBeta η τ₁ τ₂ r β₀ k ω) +
        ∑ j : Fin 2 × Fin d,
          (reLDBrownian d j (gridTime η (k + 1)) ω - reLDBrownian d j (gridTime η k) ω) •
            twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ k ω) j := by
  rfl

/-- Update identity for `discGridState` at step `k + 1`. -/
theorem discGridState_succ {d : ℕ} (η τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (k : ℕ) (ω : ReLDSpace d) :
    discGridState η τ₁ τ₂ r β₀ (k + 1) ω =
      by classical
         exact if discStepFlip η τ₁ τ₂ r β₀ k ω then 1 - discGridState η τ₁ τ₂ r β₀ k ω
           else discGridState η τ₁ τ₂ r β₀ k ω := by
  rfl

/-- `discGridState` flips at step `k` iff `discStepFlip` holds. -/
theorem discGridState_succ_ne_iff {d : ℕ} (η τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (k : ℕ) (ω : ReLDSpace d) :
    discGridState η τ₁ τ₂ r β₀ (k + 1) ω ≠ discGridState η τ₁ τ₂ r β₀ k ω ↔
      discStepFlip η τ₁ τ₂ r β₀ k ω := by
  classical
  rw [discGridState_succ]
  split_ifs with h
  · refine ⟨fun _ ↦ h, fun _ ↦ ?_⟩
    generalize discGridState η τ₁ τ₂ r β₀ k ω = z
    fin_cases z <;> decide
  · simp [h]

private lemma continuous_clippedSwapRate_twoChain {d : ℕ} (τ₁ τ₂ : ℝ) :
    Continuous (fun β : EuclideanSpace ℝ (Fin 2 × Fin d) ↦
      clippedSwapRate (harmonicEnergy d) τ₁ τ₂ (twoChainSplit₀ β) (twoChainSplit₁ β)) := by
  have hsplit₀ : Continuous (twoChainSplit₀ (d := d)) := by
    rw [show (twoChainSplit₀ (d := d)) =
        fun β ↦ WithLp.toLp 2 fun j ↦ β.ofLp (0, j) from funext twoChainSplit₀_def]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      (continuous_apply (0, j)).comp (PiLp.continuous_ofLp 2 _))
  have hsplit₁ : Continuous (twoChainSplit₁ (d := d)) := by
    rw [show (twoChainSplit₁ (d := d)) =
        fun β ↦ WithLp.toLp 2 fun j ↦ β.ofLp (1, j) from funext twoChainSplit₁_def]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      (continuous_apply (1, j)).comp (PiLp.continuous_ofLp 2 _))
  have hU : Continuous (harmonicEnergy d) := by
    rw [show harmonicEnergy d = fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 from funext (harmonicEnergy_def d)]
    fun_prop
  simp_rw [clippedSwapRate_def, swapRate_def]
  exact continuous_const.min (Real.continuous_exp.comp (continuous_const.mul
    ((hU.comp hsplit₀).sub (hU.comp hsplit₁))))

private lemma measurable_reLDResMark_of_lt {d : ℕ} {r η : ℝ} (hη : 0 < η) {j k : ℕ}
    (hjk : j < k) :
    Measurable[reLDGridFiltration d r η (gridTime η k)] (reLDResMark (d := d) j) := by
  let g : ClockMarkSpace → ℝ := fun tv ↦ tv.2.2 j
  have hg : Measurable[resMarkFiltration η (gridTime η k)] g := by
    rw [resMarkFiltration_apply]
    refine (comap_measurable g).mono (le_iSup_of_le j (le_iSup_of_le ?_ le_rfl)) le_rfl
    rw [gridTime_coe_of_nonneg hη.le]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) hη.le
  have hle : (resMarkFiltration η (gridTime η k)).comap Prod.snd ≤
      reLDGridFiltration d r η (gridTime η k) := by
    rw [reLDGridFiltration_apply]
    exact (MeasurableSpace.comap_mono le_sup_right).trans le_sup_right
  rw [show reLDResMark (d := d) j = fun ω ↦ g ω.2 from funext (reLDResMark_apply j)]
  exact (hg.comp (comap_measurable Prod.snd)).mono hle le_rfl

/-- For `0 < η` and `0 < r`, the discrete Euler grid pair `discGridPair ... k` is
`reLDGridFiltration d r η (gridTime η k)`-measurable. -/
theorem measurable_discGridPair {d : ℕ} {η : ℝ} (hη : 0 < η) (τ₁ τ₂ : ℝ) {r : ℝ} (hr : 0 < r)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (k : ℕ) :
    Measurable[reLDGridFiltration d r η (gridTime η k)] (discGridPair η τ₁ τ₂ r β₀ k) := by
  classical
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    let ℱ := reLDGridFiltration d r η
    let t₀ := gridTime η k
    let t₁ := gridTime η (k + 1)
    let _ : MeasurableSpace (ReLDSpace d) := ℱ t₁
    have hmono : t₀ ≤ t₁ := monotone_gridTime hη.le (Nat.le_succ k)
    have hpair_m : Measurable[ℱ t₁] (discGridPair η τ₁ τ₂ r β₀ k) :=
      ih.mono (ℱ.mono hmono) le_rfl
    have hβk_m : Measurable[ℱ t₁] (discGridBeta η τ₁ τ₂ r β₀ k) := measurable_fst.comp hpair_m
    have hzk_m : Measurable[ℱ t₁] (discGridState η τ₁ τ₂ r β₀ k) := measurable_snd.comp hpair_m
    have hW_m (j : Fin 2 × Fin d) (s : ℝ≥0) (hs : s ≤ t₁) :
        Measurable[ℱ t₁] (reLDBrownian d j s) :=
      ((isFilteredIndepPreBrownian_reLDGrid d r η).2.2.1 j s).mono (ℱ.mono hs) le_rfl
    have hβNext_m : Measurable[ℱ t₁] (discGridBeta η τ₁ τ₂ r β₀ (k + 1)) := by
      have hdr_m : Measurable[ℱ t₁]
          (fun ω ↦ ((t₁ : ℝ) - (t₀ : ℝ)) • twoChainDrift (harmonicEnergy d)
            (discGridBeta η τ₁ τ₂ r β₀ k ω)) := by
        simp_rw [twoChainDrift_harmonicEnergy]
        exact (measurable_const (a := (t₁ : ℝ) - (t₀ : ℝ))).smul hβk_m.neg
      have hdiff_m (j : Fin 2 × Fin d) : Measurable[ℱ t₁]
          (fun ω ↦ (reLDBrownian d j t₁ ω - reLDBrownian d j t₀ ω) •
            twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ k ω) j) :=
        ((hW_m j t₁ le_rfl).sub (hW_m j t₀ hmono)).smul
          ((measurable_of_countable (f := fun z : Fin 2 ↦ twoChainDiffCol d τ₁ τ₂ z j)).comp
            hzk_m)
      rw [show discGridBeta η τ₁ τ₂ r β₀ (k + 1) = fun ω ↦
          discGridBeta η τ₁ τ₂ r β₀ k ω +
            ((t₁ : ℝ) - (t₀ : ℝ)) • twoChainDrift (harmonicEnergy d)
              (discGridBeta η τ₁ τ₂ r β₀ k ω) +
            ∑ j : Fin 2 × Fin d,
              (reLDBrownian d j t₁ ω - reLDBrownian d j t₀ ω) •
                twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ k ω) j from
          funext (discGridBeta_succ η τ₁ τ₂ r β₀ k)]
      exact (hβk_m.add hdr_m).add (Finset.measurable_fun_sum Finset.univ fun j _ ↦ hdiff_m j)
    have hflip_set : MeasurableSet[ℱ t₁] {ω | discStepFlip η τ₁ τ₂ r β₀ k ω} := by
      let n₀ := causalCount (d := d) r t₀
      let n₁ := causalCount (d := d) r t₁
      let p : ReLDSpace d → ℝ := fun ω ↦ clippedSwapRate (harmonicEnergy d) τ₁ τ₂
        (twoChainSplit₀ (discGridBeta η τ₁ τ₂ r β₀ k ω))
        (twoChainSplit₁ (discGridBeta η τ₁ τ₂ r β₀ k ω))
      have hn₀_m : Measurable[ℱ t₁] n₀ :=
        (measurable_causalCount_grid hr η t₀).mono (ℱ.mono hmono) le_rfl
      have hn₁_m : Measurable[ℱ t₁] n₁ := measurable_causalCount_grid hr η t₁
      have hp_m : Measurable[ℱ t₁] p :=
        (continuous_clippedSwapRate_twoChain τ₁ τ₂).measurable.comp hβk_m
      have hpart1 : MeasurableSet[ℱ t₁] {ω | n₀ ω < n₁ ω ∧ reLDMark (n₀ ω) ω ≤ p ω} := by
        have heq : {ω | n₀ ω < n₁ ω ∧ reLDMark (n₀ ω) ω ≤ p ω} =
            ⋃ m : ℕ, {ω | n₀ ω = m} ∩ {ω | m < n₁ ω} ∩
              {ω | (if reLDArrival r (m + 1) ω ≤ t₁ then reLDMark m ω else 0) ≤ p ω} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
          constructor
          · rintro ⟨hlt, hle⟩
            refine ⟨n₀ ω, ⟨rfl, hlt⟩, ?_⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd (reLDArrival_succ_le_of_lt_causalCount hlt) h]
            exact hle
          · rintro ⟨m, ⟨rfl, hm⟩, hle⟩
            rw [ite_eq_left_iff.mpr fun h ↦
              absurd (reLDArrival_succ_le_of_lt_causalCount hm) h] at hle
            exact ⟨hm, hle⟩
        rw [heq]
        refine MeasurableSet.iUnion fun m ↦ ((hn₀_m (measurableSet_singleton m)).inter
          (hn₁_m (measurableSet_Ioi (a := m)))).inter ?_
        have hmark_m : Measurable[ℱ t₁]
            (fun ω ↦ if reLDArrival r (m + 1) ω ≤ t₁ then reLDMark m ω else 0) :=
          (measurable_reLDMark_ite_le hr m le_rfl).mono
            (reLDFiltration_le_reLDGridFiltration d r η t₁) le_rfl
        exact measurableSet_le hmark_m hp_m
      have hpart2 : MeasurableSet[ℱ t₁]
          {ω | n₀ ω = n₁ ω ∧ reLDResMark k ω ≤ discResRatio r η * p ω} := by
        have heq_m : MeasurableSet[ℱ t₁] {ω | n₀ ω = n₁ ω} :=
          measurableSet_eq_fun hn₀_m hn₁_m
        have hres_m : Measurable[ℱ t₁] (reLDResMark (d := d) k) :=
          measurable_reLDResMark_of_lt hη (Nat.lt_succ_self k)
        exact heq_m.inter (measurableSet_le hres_m (hp_m.const_mul _))
      have heq_s : {ω | discStepFlip η τ₁ τ₂ r β₀ k ω} =
          {ω | n₀ ω < n₁ ω ∧ reLDMark (n₀ ω) ω ≤ p ω} ∪
            {ω | n₀ ω = n₁ ω ∧ reLDResMark k ω ≤ discResRatio r η * p ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_union, discStepFlip_def, discFlipCond_def]
        exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hη, hr, h⟩⟩
      rw [heq_s]
      exact hpart1.union hpart2
    have hzNext_m : Measurable[ℱ t₁] (discGridState η τ₁ τ₂ r β₀ (k + 1)) := by
      rw [show discGridState η τ₁ τ₂ r β₀ (k + 1) =
          fun ω ↦ if discStepFlip η τ₁ τ₂ r β₀ k ω then 1 - discGridState η τ₁ τ₂ r β₀ k ω
            else discGridState η τ₁ τ₂ r β₀ k ω from funext (discGridState_succ η τ₁ τ₂ r β₀ k)]
      exact Measurable.ite hflip_set (measurable_const.sub hzk_m) hzk_m
    rw [show discGridPair η τ₁ τ₂ r β₀ (k + 1) =
        fun ω ↦ (discGridBeta η τ₁ τ₂ r β₀ (k + 1) ω, discGridState η τ₁ τ₂ r β₀ (k + 1) ω) from
        funext fun ω ↦ Prod.ext rfl rfl]
    exact hβNext_m.prodMk hzNext_m

/-- For `0 < η` and `0 < r`, `discGridBeta ... k` is `reLDGridFiltration d r η (gridTime η k)`-
measurable. -/
theorem measurable_discGridBeta {d : ℕ} {η : ℝ} (hη : 0 < η) (τ₁ τ₂ : ℝ) {r : ℝ} (hr : 0 < r)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (k : ℕ) :
    Measurable[reLDGridFiltration d r η (gridTime η k)] (discGridBeta η τ₁ τ₂ r β₀ k) :=
  measurable_fst.comp (measurable_discGridPair hη τ₁ τ₂ hr β₀ k)

/-- For `0 < η` and `0 < r`, `discGridState ... k` is `reLDGridFiltration d r η (gridTime η k)`-
measurable. -/
theorem measurable_discGridState {d : ℕ} {η : ℝ} (hη : 0 < η) (τ₁ τ₂ : ℝ) {r : ℝ} (hr : 0 < r)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (k : ℕ) :
    Measurable[reLDGridFiltration d r η (gridTime η k)] (discGridState η τ₁ τ₂ r β₀ k) :=
  measurable_snd.comp (measurable_discGridPair hη τ₁ τ₂ hr β₀ k)

/-- Characterization of `discGridState` on the 1-jump event with no residual flips before step
`K`. -/
theorem discGridState_noResJump {d : ℕ} {η : ℝ} (hη : 0 < η) (τ₁ τ₂ : ℝ) {r : ℝ} (hr : 0 < r)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) {K k₁ : ℕ} {ω : ReLDSpace d}
    (hres : ∀ j < K, discResRatio r η < reLDResMark j ω)
    (harr1 : gridTime η k₁ < reLDArrival r 1 ω ∧ reLDArrival r 1 ω ≤ gridTime η (k₁ + 1))
    (harr2 : gridTime η K < reLDArrival r 2 ω) :
    (∀ k ≤ K, k ≤ k₁ → discGridState η τ₁ τ₂ r β₀ k ω = 0) ∧
      (∀ k ≤ K, k₁ < k →
        discGridState η τ₁ τ₂ r β₀ k ω =
          by classical
             exact if reLDMark 0 ω ≤
                 clippedSwapRate (harmonicEnergy d) τ₁ τ₂
                   (twoChainSplit₀ (discGridBeta η τ₁ τ₂ r β₀ k₁ ω))
                   (twoChainSplit₁ (discGridBeta η τ₁ τ₂ r β₀ k₁ ω))
               then 1 else 0) := by
  classical
  have hcount_le (j : ℕ) (hj : j ≤ k₁) : causalCount r (gridTime η j) ω = 0 := by
    rw [causalCount_eq_zero_iff]
    left
    exact (monotone_gridTime hη.le hj).trans_lt harr1.1
  have hcount_gt (j : ℕ) (hj1 : k₁ < j) (hj2 : j ≤ K) :
      causalCount r (gridTime η j) ω = 1 := by
    rw [causalCount_eq_succ_iff]
    exact ⟨harr1.2.trans (monotone_gridTime hη.le hj1),
      (monotone_gridTime hη.le hj2).trans_lt harr2⟩
  have hno_res (j : ℕ) (hj : j < K) (β : EuclideanSpace ℝ (Fin 2 × Fin d)) :
      ¬ (reLDResMark j ω ≤ discResRatio r η *
          clippedSwapRate (harmonicEnergy d) τ₁ τ₂ (twoChainSplit₀ β) (twoChainSplit₁ β)) := by
    have hq_nn := discResRatio_nonneg r η
    have hp_le := clippedSwapRate_le_one (harmonicEnergy d) τ₁ τ₂
      (twoChainSplit₀ β) (twoChainSplit₁ β)
    have hqp : discResRatio r η *
        clippedSwapRate (harmonicEnergy d) τ₁ τ₂ (twoChainSplit₀ β) (twoChainSplit₁ β) ≤
        discResRatio r η := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hp_le hq_nn
    exact not_le.mpr (hqp.trans_lt (hres j hj))
  have hpart1 : ∀ k ≤ K, k ≤ k₁ → discGridState η τ₁ τ₂ r β₀ k ω = 0 := by
    intro k hkK hkk₁
    induction k with
    | zero => exact discGridState_zero η τ₁ τ₂ r β₀ ω
    | succ k ih =>
      have hk1 : k ≤ k₁ := Nat.le_of_lt hkk₁
      have hkK' : k < K := hkK
      have hflip : ¬ discStepFlip η τ₁ τ₂ r β₀ k ω := by
        rw [discStepFlip_def, discFlipCond_def, hcount_le k hk1, hcount_le (k + 1) hkk₁]
        rintro ⟨_, _, ⟨hlt, _⟩ | ⟨_, hres_le⟩⟩
        · exact lt_irrefl 0 hlt
        · exact hno_res k hkK' _ hres_le
      rw [discGridState_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hflip]
      exact ih hkK'.le hk1
  refine ⟨hpart1, fun k hkK hk₁ ↦ ?_⟩
  induction k with
  | zero => exact absurd hk₁ (Nat.not_lt_zero k₁)
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk₁ with hk_gt | hk_eq
    · have hno_flip : ¬ discStepFlip η τ₁ τ₂ r β₀ k ω := by
        rw [discStepFlip_def, discFlipCond_def, hcount_gt k hk_gt (Nat.le_of_lt hkK),
          hcount_gt (k + 1) hk₁ hkK]
        rintro ⟨_, _, ⟨hlt, _⟩ | ⟨_, hres_le⟩⟩
        · exact lt_irrefl 1 hlt
        · exact hno_res k hkK _ hres_le
      rw [discGridState_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hno_flip]
      exact ih (Nat.le_of_lt hkK) hk_gt
    · subst hk_eq
      have hkK_le : k₁ ≤ K := Nat.le_of_lt hkK
      have hz_zero : discGridState η τ₁ τ₂ r β₀ k₁ ω = 0 := hpart1 k₁ hkK_le le_rfl
      have hflip_iff : discStepFlip η τ₁ τ₂ r β₀ k₁ ω ↔
          reLDMark 0 ω ≤ clippedSwapRate (harmonicEnergy d) τ₁ τ₂
            (twoChainSplit₀ (discGridBeta η τ₁ τ₂ r β₀ k₁ ω))
            (twoChainSplit₁ (discGridBeta η τ₁ τ₂ r β₀ k₁ ω)) := by
        rw [discStepFlip_def, discFlipCond_def, hcount_le k₁ le_rfl,
          hcount_gt (k₁ + 1) (Nat.lt_succ_self k₁) hkK]
        constructor
        · rintro ⟨_, _, ⟨_, hle⟩ | ⟨heq, _⟩⟩
          · exact hle
          · exact absurd heq Nat.zero_ne_one
        · intro hle
          exact ⟨hη, hr, Or.inl ⟨Nat.zero_lt_one, hle⟩⟩
      rw [discGridState_succ, hz_zero, sub_zero]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hflip_iff.mp h1) h2
      · exact absurd (hflip_iff.mpr h2) h1
      · rfl

end DiscreteGrid

end

end

end Papers.arxiv_2107_06330
