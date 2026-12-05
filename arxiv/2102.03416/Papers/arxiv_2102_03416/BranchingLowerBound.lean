module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. M. B. Nascimento, "Multiple Phase
   Transitions for an Infinite System of Spiking Neurons", arXiv:2102.03416,
   https://arxiv.org/abs/2102.03416, DOI: https://doi.org/10.1007/s10955-022-02931-5. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03416.BinaryCoupling
public import Papers.arxiv_2102_03416.UpperBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Excess.Memoryless

/-!
# Branching Lower Bound Process `ζ_t`, Proposition 3, and Remark 3.3 Lower Bound

Constructs the embedded Galton–Watson branching process `ζ_t` on `regularHalfTreeGraph (d - 1)`
coupled beneath `η_t`, proves Proposition 3 (`\label{Prop3}`: `γ_2 ≥ d - 2`, `γ_g ≥ d - 2`),
computes `𝔼[|ζ_t|] = exp((d - 2 - γ) t)`, and establishes `\eqref{E1}` on `regularTreeGraph d`
(`d ≥ 2`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.03416».firstArrivalAfter`, `zetaBirthTime`, `zetaActive`: branching `ζ_t`.
* `Papers.«arxiv-2102.03416».ae_zetaActive_le_etaProcess`,
  `probEtaGlobalSurvival_le_of_embedding`: domination `ζ_t ≤ η_t` and subgraph monotonicity.
* `Papers.«arxiv-2102.03416».SurvivesToDepth`, `probEtaGlobalSurvival_pos_of_lt`,
  `gammaEtaGlobal_ge`, `proposition3_gammaGlobal_ge`: Proposition 3 (`γ_2 ≥ d - 2`, `γ_g ≥ d - 2`).
* `Papers.«arxiv-2102.03416».prob_zetaActive_eq`, `exp_le_integral_totalPotential_etaProcess`,
  `exp_le_integral_totalPotential_neuronProcess`, `remark_expectation_bounds`: `\eqref{E1}` bounds.

## Source correspondence

* `main.tex`: Section `\label{SEC3}`, Proposition `\label{Prop3}`
  and Remark 3.3 (`\eqref{E1}`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_03416

/-! ### Part 1: First arrival times and recursive branching process `ζ_t` -/

/-- First arrival time of a rate-`rate` Poisson clock stream strictly after time `b`. -/
def firstArrivalAfter (rate b : ℝ) (w : ℕ → ℝ) : ℝ :=
  streamArrival rate (renewalCountNat streamCoord (rate * b).toNNReal w) w

/-- Definitional expansion of `firstArrivalAfter`. -/
theorem firstArrivalAfter_def (rate b : ℝ) (w : ℕ → ℝ) :
    firstArrivalAfter rate b w =
      streamArrival rate (renewalCountNat streamCoord (rate * b).toNNReal w) w := by
  unfold firstArrivalAfter; rfl

private lemma firstArrivalAfter_gt {rate b : ℝ} (hr : 0 < rate) (hb : 0 ≤ b) {w : ℕ → ℝ}
    (hlim : Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop) :
    b < firstArrivalAfter rate b w := by
  have hadd := congrArg NNReal.toReal (add_renewalExcess hlim (rate * b).toNNReal)
  simp only [NNReal.coe_add, Real.coe_toNNReal _ (mul_nonneg hr.le hb),
    coe_arrival_streamCoord] at hadd
  have hex : (0 : ℝ) < (renewalExcess streamCoord (rate * b).toNNReal w : ℝ) := by
    exact_mod_cast renewalExcess_pos hlim (rate * b).toNNReal
  rw [firstArrivalAfter_def, streamArrival_def, ite_eq_left hr, ← hadd, lt_div_iff₀ hr]; linarith

private lemma firstArrivalAfter_le_streamArrival_of_gt {rate b : ℝ} (hr : 0 < rate) (hb : 0 ≤ b)
    {w : ℕ → ℝ} (hlim : Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop) {n : ℕ}
    (hgt : b < streamArrival rate n w) : firstArrivalAfter rate b w ≤ streamArrival rate n w := by
  refine monotone_streamArrival rate w (by_contra fun hlt ↦ ?_)
  have h1 : arrival streamCoord (n + 1) w ≤ (rate * b).toNNReal :=
    (monotone_arrival streamCoord w (Nat.succ_le_of_lt (not_le.mp hlt))).trans
      (arrival_renewalCountNat_le hlim (rate * b).toNNReal)
  have h2 : (arrival streamCoord (n + 1) w : ℝ) ≤ rate * b := by
    rw [← Real.coe_toNNReal (rate * b) (mul_nonneg hr.le hb)]; exact_mod_cast h1
  rw [streamArrival_def, ite_eq_left hr, lt_div_iff₀ hr, ← coe_arrival_streamCoord] at hgt
  linarith

private lemma arrival_streamCoord_streamRestart (a : ℝ≥0) (n : ℕ) (w : ℕ → ℝ) :
    arrival streamCoord n (streamRestart a w) = arrival (renewalRestart streamCoord a) n w := by
  simp only [arrival_def, streamCoord_apply, streamRestart_apply, Real.toNNReal_coe]

private lemma add_firstArrivalAfter_streamRestart {rate s b : ℝ} (hr : 0 < rate)
    (hs : 0 ≤ s) (hb : 0 ≤ b) {w : ℕ → ℝ}
    (hlim : Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop) :
    s + firstArrivalAfter rate b (streamRestart (rate * s).toNNReal w) =
      firstArrivalAfter rate (s + b) w := by
  let a : ℝ≥0 := (rate * s).toNNReal; let t : ℝ≥0 := (rate * b).toNNReal
  have hat : a + t = (rate * (s + b)).toNNReal := by
    ext; simp [a, t, mul_nonneg hr.le hs, mul_nonneg hr.le hb, mul_nonneg hr.le (add_nonneg hs hb)]
    ring
  have hrc : renewalCountNat streamCoord t (streamRestart a w) =
      renewalCountNat streamCoord (a + t) w - renewalCountNat streamCoord a w := by
    have hlim' : Tendsto (fun n ↦ arrival streamCoord n (streamRestart a w)) atTop atTop := by
      simpa only [arrival_streamCoord_streamRestart] using tendsto_arrival_renewalRestart hlim a
    refine ((renewalCountNat_eq_iff hlim').mpr ?_).trans (renewalCountNat_renewalRestart hlim a t)
    rw [arrival_streamCoord_streamRestart, arrival_streamCoord_streamRestart]
    exact (renewalCountNat_eq_iff (tendsto_arrival_renewalRestart hlim a)).mp rfl
  let n := renewalCountNat streamCoord t (streamRestart a w)
  have hsum_idx : renewalCountNat streamCoord a w + n = renewalCountNat streamCoord (a + t) w := by
    dsimp only [n]; rw [hrc]
    exact Nat.add_sub_of_le ((le_renewalCountNat_iff hlim).mpr
      ((arrival_renewalCountNat_le hlim a).trans (le_add_right le_rfl)))
  have hadd := congrArg NNReal.toReal (add_arrival_renewalRestart hlim a n)
  simp only [NNReal.coe_add, a, Real.coe_toNNReal _ (mul_nonneg hr.le hs),
    coe_arrival_streamCoord] at hadd
  rw [firstArrivalAfter_def, firstArrivalAfter_def, ← hat, streamArrival_def, ite_eq_left hr,
    streamArrival_def, ite_eq_left hr]
  change s + streamPartialSum (n + 1) (streamRestart a w) / rate =
    streamPartialSum (renewalCountNat streamCoord (a + t) w + 1) w / rate
  rw [← coe_arrival_streamCoord, arrival_streamCoord_streamRestart,
    show s + (arrival (renewalRestart streamCoord a) (n + 1) w : ℝ) / rate =
      (rate * s + (arrival (renewalRestart streamCoord a) (n + 1) w : ℝ)) / rate by
        field_simp [hr.ne'], hadd, hsum_idx]

private lemma measurableSet_tendsto_arrival :
    MeasurableSet {w : ℕ → ℝ | Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop} := by
  rw [show {w : ℕ → ℝ | Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop} =
      ⋂ M : ℕ, ⋃ N : ℕ, {w : ℕ → ℝ | (M : ℝ≥0) ≤ arrival streamCoord N w} from by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    refine ⟨fun h M ↦ ?_, fun h ↦ tendsto_atTop.mpr fun B ↦ ?_⟩
    · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp h (M : ℝ≥0))
      exact ⟨N, hN N le_rfl⟩
    · obtain ⟨M, hM⟩ := exists_nat_ge B; obtain ⟨N, hN⟩ := h M
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦
        hM.trans (hN.trans (monotone_arrival streamCoord w hn))⟩]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun N ↦
    measurableSet_le measurable_const (measurable_arrival measurable_streamCoord N)

private lemma measurable_firstArrivalAfter {α : Type*} [MeasurableSpace α] (rate : ℝ)
    {b : α → ℝ} {w : α → ℕ → ℝ} (hb : Measurable b) (hw : Measurable w) :
    Measurable fun a ↦ firstArrivalAfter rate (b a) (w a) := by
  have hrc (n : ℕ) :
      MeasurableSet {a : α | renewalCountNat streamCoord (rate * b a).toNNReal (w a) = n} := by
    let H : Set α := {a | Tendsto (fun m ↦ arrival streamCoord m (w a)) atTop atTop}
    have hH : MeasurableSet H := hw measurableSet_tendsto_arrival
    have ht : Measurable fun a ↦ (rate * b a).toNNReal :=
      measurable_real_toNNReal.comp (measurable_const.mul hb)
    have ha (m : ℕ) := (measurable_arrival measurable_streamCoord m).comp hw
    rw [show {a : α | renewalCountNat streamCoord (rate * b a).toNNReal (w a) = n} =
        (H ∩ {a | arrival streamCoord n (w a) ≤ (rate * b a).toNNReal} ∩
          {a | (rate * b a).toNNReal < arrival streamCoord (n + 1) (w a)}) ∪
        (Hᶜ ∩ {a | (0 : ℕ) = n}) from by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      by_cases hp : a ∈ H
      · simpa only [hp, true_and, not_true_eq_false, false_and, or_false] using
          renewalCountNat_eq_iff hp
      · simp only [hp, false_and, not_false_eq_true, true_and, false_or,
          renewalCountNat_eq_zero_of_not_tendsto (T := streamCoord) hp]]
    exact ((hH.inter (measurableSet_le (ha n) ht)).inter (measurableSet_lt ht (ha (n + 1)))).union
      (hH.compl.inter (MeasurableSet.const ((0 : ℕ) = n)))
  intro s hs
  rw [show (fun a ↦ firstArrivalAfter rate (b a) (w a)) ⁻¹' s =
      ⋃ n : ℕ, ({a : α | renewalCountNat streamCoord (rate * b a).toNNReal (w a) = n} ∩
        {a : α | streamArrival rate n (w a) ∈ s}) from by
    ext a; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      firstArrivalAfter_def]; exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨n, hn, h⟩ ↦ hn ▸ h⟩]
  exact MeasurableSet.iUnion fun n ↦ (hrc n).inter (((measurable_streamArrival rate n).comp hw) hs)

private def zetaBirthTimeFrom (k : ℕ) (γ t₀ : ℝ) (ω : NeuronClockSample (List (Fin k))) :
    List (Fin k) → Option ℝ
  | [] => some t₀
  | _ :: u => match zetaBirthTimeFrom k γ t₀ ω u with
    | none => none
    | some b =>
      let tS := firstArrivalAfter 1 b (ω (.inl u))
      if γ ≤ 0 ∨ tS < firstArrivalAfter γ b (ω (.inr (u, 0))) then some tS else none

/-- Birth time of vertex `u : List (Fin k)` in the embedded branching process `ζ_t` (`none` if the
lineage dies before reaching `u`). -/
def zetaBirthTime (k : ℕ) (γ : ℝ) (ω : NeuronClockSample (List (Fin k))) :
    List (Fin k) → Option ℝ := zetaBirthTimeFrom k γ 0 ω

/-- The root `[]` is born at time `0` in `ζ_t`. -/
@[simp]
theorem zetaBirthTime_nil (k : ℕ) (γ : ℝ) (ω : NeuronClockSample (List (Fin k))) :
    zetaBirthTime k γ ω [] = some 0 := by unfold zetaBirthTime zetaBirthTimeFrom; rfl

/-- Recursive birth-time step for a child `c :: u` in `ζ_t`. -/
@[simp]
theorem zetaBirthTime_cons (k : ℕ) (γ : ℝ) (ω : NeuronClockSample (List (Fin k)))
    (c : Fin k) (u : List (Fin k)) :
    zetaBirthTime k γ ω (c :: u) = match zetaBirthTime k γ ω u with
      | none => none
      | some b =>
        let tS := firstArrivalAfter 1 b (ω (.inl u))
        if γ ≤ 0 ∨ tS < firstArrivalAfter γ b (ω (.inr (u, 0))) then some tS else none := by
  conv_lhs => unfold zetaBirthTime zetaBirthTimeFrom
  rfl

private def zetaActiveFrom (k : ℕ) (γ t₀ t : ℝ) (ω : NeuronClockSample (List (Fin k)))
    (u : List (Fin k)) : Prop :=
  ∃ b : ℝ, zetaBirthTimeFrom k γ t₀ ω u = some b ∧ b ≤ t ∧
    t < firstArrivalAfter 1 b (ω (.inl u)) ∧
    (0 < γ → t < firstArrivalAfter γ b (ω (.inr (u, 0))))

/-- Activity predicate `ζ_t(u) = 1`: vertex `u` is born at some `b ≤ t` and neither spikes nor
leaks during `(b, t]`. -/
def zetaActive (k : ℕ) (γ : ℝ) (ω : NeuronClockSample (List (Fin k))) (t : ℝ)
    (u : List (Fin k)) : Prop := zetaActiveFrom k γ 0 t ω u

/-- Definitional expansion of `zetaActive`. -/
theorem zetaActive_def (k : ℕ) (γ : ℝ) (ω : NeuronClockSample (List (Fin k))) (t : ℝ)
    (u : List (Fin k)) :
    zetaActive k γ ω t u ↔
      ∃ b : ℝ, zetaBirthTime k γ ω u = some b ∧ b ≤ t ∧
        t < firstArrivalAfter 1 b (ω (.inl u)) ∧
        (0 < γ → t < firstArrivalAfter γ b (ω (.inr (u, 0)))) := Iff.rfl

private lemma zetaBirthTimeFrom_ge {k : ℕ} {γ t₀ : ℝ} {ω : NeuronClockSample (List (Fin k))}
    (hlim : ∀ c, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop) (ht₀ : 0 ≤ t₀) :
    ∀ {u : List (Fin k)} {b : ℝ}, zetaBirthTimeFrom k γ t₀ ω u = some b → t₀ ≤ b
  | [], _, h => (Option.some.inj h).le
  | _ :: u, b, h => by
    simp only [zetaBirthTimeFrom] at h
    cases hu : zetaBirthTimeFrom k γ t₀ ω u with
    | none => rw [hu] at h; cases h
    | some b₀ =>
      rw [hu] at h; dsimp only at h
      have hb₀ := zetaBirthTimeFrom_ge hlim ht₀ hu
      split_ifs at h; cases h
      exact hb₀.trans (firstArrivalAfter_gt one_pos (ht₀.trans hb₀) (hlim (.inl u))).le

private lemma zetaBirthTimeFrom_append_singleton {k : ℕ} (γ t₀ : ℝ)
    (ω : NeuronClockSample (List (Fin k))) (c : Fin k) (v : List (Fin k)) :
    zetaBirthTimeFrom k γ t₀ ω (v ++ [c]) =
      if γ ≤ 0 ∨ firstArrivalAfter 1 t₀ (ω (.inl [])) <
          firstArrivalAfter γ t₀ (ω (.inr ([], 0))) then
        zetaBirthTimeFrom k γ (firstArrivalAfter 1 t₀ (ω (.inl [])))
          (comapNeuronSample (halfTreeSubtreeEmb k [c]) ω) v else none := by
  induction v with
  | nil => rfl
  | cons a v ih => simp only [List.cons_append, zetaBirthTimeFrom, ih]; split_ifs <;> rfl

private lemma tendsto_arrival_neuronRestart {V : Type*} (γ s : ℝ) {ω : NeuronClockSample V}
    (hlim : ∀ c, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop) (c) :
    Tendsto (fun n ↦ arrival streamCoord n (neuronRestart γ s ω c)) atTop atTop := by
  rcases c with v | ⟨v, m⟩
  · simpa only [neuronRestart_inl, arrival_streamCoord_streamRestart] using
      tendsto_arrival_renewalRestart (hlim (.inl v)) _
  · simpa only [neuronRestart_inr, arrival_streamCoord_streamRestart] using
      tendsto_arrival_renewalRestart (hlim (.inr (v, m))) _

private lemma add_firstArrivalAfter_neuronRestart_inl {V : Type*} (γ : ℝ) {s b : ℝ}
    (hs : 0 ≤ s) (hb : 0 ≤ b) {ω : NeuronClockSample V}
    (hlim : ∀ c, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop) (u : V) :
    s + firstArrivalAfter 1 b (neuronRestart γ s ω (.inl u)) =
      firstArrivalAfter 1 (s + b) (ω (.inl u)) := by
  simpa [one_mul, neuronRestart_inl] using
    add_firstArrivalAfter_streamRestart one_pos hs hb (hlim (.inl u))

private lemma spike_lt_leak_neuronRestart {V : Type*} {γ s b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b)
    {ω : NeuronClockSample V}
    (hlim : ∀ c, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop) (u : V) :
    (γ ≤ 0 ∨ firstArrivalAfter 1 (s + b) (ω (.inl u)) <
      firstArrivalAfter γ (s + b) (ω (.inr (u, 0)))) ↔
    (γ ≤ 0 ∨ firstArrivalAfter 1 b (neuronRestart γ s ω (.inl u)) <
      firstArrivalAfter γ b (neuronRestart γ s ω (.inr (u, 0)))) := by
  by_cases hγp : 0 < γ
  · have hL : s + firstArrivalAfter γ b (neuronRestart γ s ω (.inr (u, 0))) =
        firstArrivalAfter γ (s + b) (ω (.inr (u, 0))) := by
      simpa [neuronRestart_inr] using
        add_firstArrivalAfter_streamRestart hγp hs hb (hlim (.inr (u, 0)))
    simp only [not_le.mpr hγp, false_or, ← add_firstArrivalAfter_neuronRestart_inl γ hs hb hlim u,
      ← hL, add_lt_add_iff_left]
  · simp [not_lt.mp hγp]

private lemma zetaBirthTimeFrom_neuronRestart {k : ℕ} {γ s t₀ : ℝ} (hs : 0 ≤ s) (ht₀ : 0 ≤ t₀)
    {ω : NeuronClockSample (List (Fin k))}
    (hlim : ∀ c, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop) (u : List (Fin k)) :
    zetaBirthTimeFrom k γ (s + t₀) ω u =
      (zetaBirthTimeFrom k γ t₀ (neuronRestart γ s ω) u).map (s + ·) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp only [zetaBirthTimeFrom, ih]
    cases hu : zetaBirthTimeFrom k γ t₀ (neuronRestart γ s ω) u with
    | none => rfl
    | some b =>
      have hb0 := ht₀.trans (zetaBirthTimeFrom_ge (tendsto_arrival_neuronRestart γ s hlim) ht₀ hu)
      simp only [Option.map_some, spike_lt_leak_neuronRestart hs hb0 hlim u]
      split_ifs
      · exact congrArg some (add_firstArrivalAfter_neuronRestart_inl γ hs hb0 hlim u).symm
      · rfl

private lemma zetaActiveFrom_neuronRestart {k : ℕ} {γ s t : ℝ} (hs : 0 ≤ s)
    {ω : NeuronClockSample (List (Fin k))}
    (hlim : ∀ c, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop) (u : List (Fin k)) :
    zetaActiveFrom k γ s t ω u ↔ zetaActiveFrom k γ 0 (t - s) (neuronRestart γ s ω) u := by
  have hbt := zetaBirthTimeFrom_neuronRestart (k := k) (γ := γ) hs le_rfl hlim u
  rw [add_zero] at hbt; simp only [zetaActiveFrom, hbt]
  cases hu : zetaBirthTimeFrom k γ 0 (neuronRestart γ s ω) u with
  | none => simp
  | some b' =>
    have hb'0 := zetaBirthTimeFrom_ge (tendsto_arrival_neuronRestart γ s hlim) le_rfl hu
    simp only [Option.map_some, Option.some.injEq, exists_eq_left']
    refine and_congr (by constructor <;> intro h <;> linarith)
      (and_congr (by rw [← add_firstArrivalAfter_neuronRestart_inl γ hs hb'0 hlim u]
                     constructor <;> intro h <;> linarith) (forall_congr' fun hγp ↦ ?_))
    have hL : s + firstArrivalAfter γ b' (neuronRestart γ s ω (.inr (u, 0))) =
        firstArrivalAfter γ (s + b') (ω (.inr (u, 0))) := by
      simpa [neuronRestart_inr] using
        add_firstArrivalAfter_streamRestart hγp hs hb'0 (hlim (.inr (u, 0)))
    rw [← hL]; constructor <;> intro h <;> linarith

private lemma measurable_zetaBirthTimeFrom {α : Type*} [MeasurableSpace α] (k : ℕ) (γ : ℝ)
    {t₀ : α → ℝ} {ωf : α → NeuronClockSample (List (Fin k))}
    (ht₀ : Measurable t₀) (hωf : Measurable ωf) (u : List (Fin k)) :
    MeasurableSet {a : α | (zetaBirthTimeFrom k γ (t₀ a) (ωf a) u).isSome} ∧
    Measurable fun a : α ↦ (zetaBirthTimeFrom k γ (t₀ a) (ωf a) u).getD 0 := by
  classical
  induction u with
  | nil => exact ⟨by simp [zetaBirthTimeFrom], by simpa [zetaBirthTimeFrom] using ht₀⟩
  | cons a u ih =>
    rcases ih with ⟨hS_meas, hval_meas⟩
    let f (x : α) := zetaBirthTimeFrom k γ (t₀ x) (ωf x) u
    have htS := measurable_firstArrivalAfter 1 hval_meas ((measurable_pi_apply (.inl u)).comp hωf)
    have htL := measurable_firstArrivalAfter γ hval_meas
      ((measurable_pi_apply (.inr (u, 0))).comp hωf)
    let W : Set α := {x | (f x).isSome} ∩ ({x | γ ≤ 0} ∪
      {x | firstArrivalAfter 1 ((f x).getD 0) (ωf x (.inl u)) <
        firstArrivalAfter γ ((f x).getD 0) (ωf x (.inr (u, 0)))})
    have hW : MeasurableSet W :=
      hS_meas.inter ((MeasurableSet.const (γ ≤ 0)).union (measurableSet_lt htS htL))
    have hisSome : {x | (zetaBirthTimeFrom k γ (t₀ x) (ωf x) (a :: u)).isSome} = W := by
      ext x; simp only [Set.mem_ofPred_eq, zetaBirthTimeFrom, W, Set.mem_inter_iff, Set.mem_union]
      cases h : f x <;> simp [f, h]
    have hgetD : (fun x ↦ (zetaBirthTimeFrom k γ (t₀ x) (ωf x) (a :: u)).getD 0) = fun x ↦
        if x ∈ W then firstArrivalAfter 1 ((f x).getD 0) (ωf x (.inl u)) else 0 := by
      funext x
      simp only [zetaBirthTimeFrom, W, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
      cases h : f x <;> simp [f, h]
      split_ifs <;> rfl
    exact ⟨hisSome ▸ hW, hgetD ▸ Measurable.ite hW htS measurable_const⟩

private lemma measurableSet_zetaActiveFrom {α : Type*} [MeasurableSpace α] (k : ℕ) (γ t : ℝ)
    {t₀ : α → ℝ} {ωf : α → NeuronClockSample (List (Fin k))}
    (ht₀ : Measurable t₀) (hωf : Measurable ωf) (u : List (Fin k)) :
    MeasurableSet {a : α | zetaActiveFrom k γ (t₀ a) t (ωf a) u} := by
  obtain ⟨hS_meas, hval_meas⟩ := measurable_zetaBirthTimeFrom k γ ht₀ hωf u
  let f (a : α) := zetaBirthTimeFrom k γ (t₀ a) (ωf a) u
  have htS := measurable_firstArrivalAfter 1 hval_meas ((measurable_pi_apply (.inl u)).comp hωf)
  have htL := measurable_firstArrivalAfter γ hval_meas
    ((measurable_pi_apply (.inr (u, 0))).comp hωf)
  rw [show {a : α | zetaActiveFrom k γ (t₀ a) t (ωf a) u} =
      {a | (f a).isSome} ∩ {a | (f a).getD 0 ≤ t} ∩
        {a | t < firstArrivalAfter 1 ((f a).getD 0) (ωf a (.inl u))} ∩
        ({a | ¬ (0 < γ)} ∪ {a | t < firstArrivalAfter γ ((f a).getD 0) (ωf a (.inr (u, 0)))})
      from by
    ext a; simp only [Set.mem_ofPred_eq, zetaActiveFrom, Set.mem_inter_iff, Set.mem_union]
    cases h : f a
    · simp [f, h]
    · simp only [f] at h; simp only [h, Option.some.injEq, exists_eq_left', Option.isSome_some,
        Option.getD_some, true_and]; tauto]
  exact ((hS_meas.inter (measurableSet_le hval_meas measurable_const)).inter
    (measurableSet_lt measurable_const htS)).inter
    ((MeasurableSet.const (¬ (0 < γ))).union (measurableSet_lt measurable_const htL))

/-- For fixed `t` and `u`, `{ω | zetaActive k γ ω t u}` is measurable. -/
theorem measurableSet_zetaActive (k : ℕ) (γ t : ℝ) (u : List (Fin k)) :
    MeasurableSet {ω : NeuronClockSample (List (Fin k)) | zetaActive k γ ω t u} :=
  measurableSet_zetaActiveFrom k γ t measurable_const measurable_id u

/-! ### Part 2: Almost-sure coupling `ζ_t ≤ η_t` on `regularHalfTreeGraph k` -/

private def suffixFinset {α : Type*} [DecidableEq α] : List α → Finset (List α)
  | [] => {[]}
  | c :: u => insert (c :: u) (suffixFinset u)

private lemma self_mem_suffixFinset {α : Type*} [DecidableEq α] (u : List α) :
    u ∈ suffixFinset u := by cases u <;> simp [suffixFinset]

private lemma finset_sort_split_filter_zeta {α : Type*} (lo : LinearOrder α)
    (E : Finset α) (p : α → Prop) [DecidablePred p]
    (hlt : ∀ a ∈ E, ∀ b ∈ E, p a → ¬ p b → lo.lt a b) :
    E.sort (· ≤ ·) = (E.filter p).sort (· ≤ ·) ++ (E.filter fun a ↦ ¬ p a).sort (· ≤ ·) := by
  classical
  let L := (E.filter p).sort (· ≤ ·) ++ (E.filter fun a ↦ ¬ p a).sort (· ≤ ·)
  have hnd : L.Nodup := List.nodup_append.mpr ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _,
    fun a ha b hb hab ↦ by
      subst hab
      exact (Finset.mem_filter.mp (((E.filter fun x ↦ ¬ p x).mem_sort (· ≤ ·)).mp hb)).2
        (Finset.mem_filter.mp (((E.filter p).mem_sort (· ≤ ·)).mp ha)).2⟩
  have hpair : L.Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _, fun a ha b hb ↦
      (hlt a (Finset.mem_filter.mp (((E.filter p).mem_sort (· ≤ ·)).mp ha)).1
        b (Finset.mem_filter.mp (((E.filter fun x ↦ ¬ p x).mem_sort (· ≤ ·)).mp hb)).1
        (Finset.mem_filter.mp (((E.filter p).mem_sort (· ≤ ·)).mp ha)).2
        (Finset.mem_filter.mp (((E.filter fun x ↦ ¬ p x).mem_sort (· ≤ ·)).mp hb)).2).le⟩
  have hto : L.toFinset = E := by
    ext x; simp only [L, List.mem_toFinset, List.mem_append, Finset.mem_sort, Finset.mem_filter]
    tauto
  conv_lhs => rw [← hto]
  exact (List.toFinset_sort (· ≤ ·) hnd).mpr hpair

private lemma neuronEvent_lt_of_arrival_lt {V : Type*} (γ : ℝ) (ω : NeuronClockSample V)
    {a b : NeuronClockIndex V × ℕ} (hlt : clockArrivalTime γ ω a < clockArrivalTime γ ω b) :
    (neuronEventLinearOrder γ ω).lt a b := by
  let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
  have hlt_key : neuronEventKey γ ω a < neuronEventKey γ ω b := by
    rcases a with ⟨_ | ⟨_, _⟩, _⟩ <;> rcases b with ⟨_ | ⟨_, _⟩, _⟩ <;>
      exact Prod.Lex.lt_iff.mpr (Or.inl hlt)
  refine lt_of_le_of_ne hlt_key.le fun h ↦ ?_
  have hab := injective_neuronEventKey γ ω h; subst hab; linarith

private lemma one_le_foldl_applyEtaBoxEvent_of_no_vertex {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (W : Finset V) (v : V) :
    ∀ (l : List (NeuronClockIndex V × ℕ)) (ξ : NeuronConfig V),
      1 ≤ ξ v → (∀ p ∈ l, p.1 ≠ .inl v ∧ ∀ m, p.1 ≠ .inr (v, m)) →
      1 ≤ (l.foldl (applyEtaBoxEvent G W) ξ) v
  | [], _, hv, _ => hv
  | p :: l, ξ, hv, hno => by
    rw [List.foldl_cons]
    refine one_le_foldl_applyEtaBoxEvent_of_no_vertex G W v l _ ?_
      fun q hq ↦ hno q (List.mem_cons_of_mem _ hq)
    have hp := hno p List.mem_cons_self
    rcases p with ⟨i | ⟨i, m⟩, n⟩
    · have hne : v ≠ i := fun h ↦ hp.1 (congrArg Sum.inl h.symm)
      rw [applyEtaBoxEvent_inl, etaSpikeJumpOn_apply]; split_ifs <;> first | exact le_rfl | exact hv
    · rw [applyEtaBoxEvent_inr, leakJump_apply]
      split_ifs with hc; exacts [absurd hc.2 fun h ↦ hp.2 m (h ▸ rfl), hv]

private lemma clockArrivalTime_le_of_mem_etaBoxEvents {V : Type*} [DecidableEq V] {γ s : ℝ}
    (W : Finset V) {ω : NeuronClockSample V}
    (hlim : ∀ c, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop)
    {p : NeuronClockIndex V × ℕ}
    (hp : p ∈ boxSpikeEvents W ω s ∪ etaBoxLeakEvents γ W ω s) :
    clockArrivalTime γ ω p ≤ s := by
  rcases Finset.mem_union.mp hp with hpS | hpL
  · obtain ⟨_, _, _, rfl, _, hle⟩ := (mem_boxSpikeEvents_le_iff hlim).mp hpS; exact hle
  · obtain ⟨_, _, _, rfl, _, hle⟩ := (mem_etaBoxLeakEvents_le_iff hlim).mp hpL; exact hle

private lemma etaBoxEvents_filter_le {V : Type*} [DecidableEq V] {γ a s : ℝ} (has : a ≤ s)
    (W : Finset V) {ω : NeuronClockSample V}
    (hlim : ∀ c, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop) :
    (boxSpikeEvents W ω s ∪ etaBoxLeakEvents γ W ω s).filter
      (fun p ↦ clockArrivalTime γ ω p ≤ a) = boxSpikeEvents W ω a ∪ etaBoxLeakEvents γ W ω a := by
  ext p; simp only [Finset.mem_filter, Finset.mem_union]
  refine ⟨fun ⟨h, hle⟩ ↦ h.imp (fun hS ↦ ?_) (fun hL ↦ ?_),
    fun h ↦ h.elim (fun hS ↦ ?_) (fun hL ↦ ?_)⟩
  · obtain ⟨i, hi, n, rfl, h0, _⟩ := (mem_boxSpikeEvents_le_iff hlim).mp hS
    exact (mem_boxSpikeEvents_le_iff hlim).mpr ⟨i, hi, n, rfl, h0, hle⟩
  · obtain ⟨i, hi, n, rfl, h0, _⟩ := (mem_etaBoxLeakEvents_le_iff hlim).mp hL
    exact (mem_etaBoxLeakEvents_le_iff hlim).mpr ⟨i, hi, n, rfl, h0, hle⟩
  · obtain ⟨i, hi, n, rfl, h0, hle⟩ := (mem_boxSpikeEvents_le_iff hlim).mp hS
    exact ⟨Or.inl ((mem_boxSpikeEvents_le_iff hlim).mpr ⟨i, hi, n, rfl, h0, hle.trans has⟩), hle⟩
  · obtain ⟨i, hi, n, rfl, h0, hle⟩ := (mem_etaBoxLeakEvents_le_iff hlim).mp hL
    exact ⟨Or.inr ((mem_etaBoxLeakEvents_le_iff hlim).mpr ⟨i, hi, n, rfl, h0, hle.trans has⟩), hle⟩

private lemma no_vertex_in_interval {V : Type*} [DecidableEq V] {γ b s : ℝ} (hb : 0 ≤ b)
    (W : Finset V) {ω : NeuronClockSample V}
    (hlim : ∀ c, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop)
    {v : V} {p : NeuronClockIndex V × ℕ}
    (hp : p ∈ boxSpikeEvents W ω s ∪ etaBoxLeakEvents γ W ω s)
    (hgt : b < clockArrivalTime γ ω p)
    (hS : clockArrivalTime γ ω p < firstArrivalAfter 1 b (ω (.inl v)))
    (hL : 0 < γ → clockArrivalTime γ ω p < firstArrivalAfter γ b (ω (.inr (v, 0)))) :
    p.1 ≠ .inl v ∧ ∀ m, p.1 ≠ .inr (v, m) := by
  rcases Finset.mem_union.mp hp with hpS | hpL
  · obtain ⟨i, _, n, rfl, _, _⟩ := (mem_boxSpikeEvents_le_iff hlim).mp hpS
    refine ⟨fun hEq ↦ ?_, fun _ hEq ↦ Sum.inl_ne_inr hEq⟩
    cases Sum.inl.inj hEq; simp only [clockArrivalTime_inl] at hgt hS
    linarith [firstArrivalAfter_le_streamArrival_of_gt one_pos hb (hlim (.inl v)) hgt]
  · obtain ⟨i, _, n, rfl, h0, _⟩ := (mem_etaBoxLeakEvents_le_iff hlim).mp hpL
    refine ⟨fun hEq ↦ Sum.inr_ne_inl hEq, fun _ hEq ↦ ?_⟩
    cases (Prod.mk.inj (Sum.inr.inj hEq)).1
    have hγp : 0 < γ := by_contra fun hnp ↦ by
      rw [streamArrival_def, ite_eq_right hnp] at h0; linarith
    simp only [clockArrivalTime_inr] at hgt hL
    linarith [firstArrivalAfter_le_streamArrival_of_gt hγp hb (hlim (.inr (v, 0))) hgt, hL hγp]

private lemma one_le_etaBoxProcess_persist {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] {γ b s : ℝ} (hb : 0 ≤ b) (hbs : b ≤ s) (W : Finset V) (η : NeuronConfig V)
    {ω : NeuronClockSample V}
    (hlim : ∀ c, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop)
    {v : V} (hv : 1 ≤ etaBoxProcess G γ W η ω b v)
    (hS : s < firstArrivalAfter 1 b (ω (.inl v)))
    (hL : 0 < γ → s < firstArrivalAfter γ b (ω (.inr (v, 0)))) :
    1 ≤ etaBoxProcess G γ W η ω s v := by
  classical
  let E_s := boxSpikeEvents W ω s ∪ etaBoxLeakEvents γ W ω s
  have hsplit := finset_sort_split_filter_zeta (neuronEventLinearOrder γ ω) E_s
    (fun p ↦ clockArrivalTime γ ω p ≤ b) fun _ _ _ _ hx hy ↦
      neuronEvent_lt_of_arrival_lt γ ω (lt_of_le_of_lt hx (not_le.mp hy))
  rw [etaBoxEvents_filter_le hbs W hlim] at hsplit; rw [etaBoxProcess_def]
  change 1 ≤ ((let _ := neuronEventLinearOrder γ ω; E_s.sort (· ≤ ·)).foldl
    (applyEtaBoxEvent G W) η) v
  rw [hsplit, List.foldl_append, ← etaBoxProcess_def]
  refine one_le_foldl_applyEtaBoxEvent_of_no_vertex G W v _ _ hv fun p hp ↦ ?_
  have hp_mem := Finset.mem_filter.mp ((Finset.mem_sort _).mp hp)
  have hle := clockArrivalTime_le_of_mem_etaBoxEvents W hlim hp_mem.1
  exact no_vertex_in_interval hb W hlim hp_mem.1 (not_le.mp hp_mem.2)
    (hle.trans_lt hS) (fun hγp ↦ hle.trans_lt (hL hγp))

private lemma one_le_etaBoxProcess_step_spike {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] {γ b tS : ℝ} (hb : 0 ≤ b) (W : Finset V) (η : NeuronConfig V)
    {ω : NeuronClockSample V}
    (hlim : ∀ c, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop)
    (hdist : ∀ p ∈ boxSpikeEvents W ω tS ∪ etaBoxLeakEvents γ W ω tS,
      ∀ q ∈ boxSpikeEvents W ω tS ∪ etaBoxLeakEvents γ W ω tS,
      p ≠ q → clockArrivalTime γ ω p ≠ clockArrivalTime γ ω q)
    {u w : V} (huW : u ∈ W) (hwW : w ∈ W) (hadj : G.Adj u w)
    (htS : tS = firstArrivalAfter 1 b (ω (.inl u)))
    (hL : 0 < γ → tS < firstArrivalAfter γ b (ω (.inr (u, 0))))
    (hu : 1 ≤ etaBoxProcess G γ W η ω b u) :
    1 ≤ etaBoxProcess G γ W η ω tS w := by
  classical
  have hbtS : b < tS := htS ▸ firstArrivalAfter_gt one_pos hb (hlim (.inl u))
  let nS := renewalCountNat streamCoord (1 * b).toNNReal (ω (.inl u))
  let pS : NeuronClockIndex V × ℕ := (.inl u, nS)
  have hnS_eq : streamArrival 1 nS (ω (.inl u)) = tS := htS.symm
  let E_tS := boxSpikeEvents W ω tS ∪ etaBoxLeakEvents γ W ω tS
  let E_lt := E_tS.filter fun p ↦ clockArrivalTime γ ω p < tS
  have hpS_mem : pS ∈ E_tS := Finset.mem_union_left _ ((mem_boxSpikeEvents_le_iff hlim).mpr
    ⟨u, huW, nS, rfl, hnS_eq ▸ lt_of_le_of_lt hb hbtS, hnS_eq.le⟩)
  have hE_ge : E_tS.filter (fun p ↦ ¬ clockArrivalTime γ ω p < tS) = {pS} := by
    ext p; simp only [Finset.mem_filter, Finset.mem_singleton, not_lt]
    exact ⟨fun ⟨hpE, hge⟩ ↦ by_contra fun hne ↦ hdist p hpE pS hpS_mem hne
      ((le_antisymm (clockArrivalTime_le_of_mem_etaBoxEvents W hlim hpE) hge).trans hnS_eq.symm),
      fun h ↦ h ▸ ⟨hpS_mem, hnS_eq.ge⟩⟩
  have hsplit1 := finset_sort_split_filter_zeta (neuronEventLinearOrder γ ω) E_tS
    (fun p ↦ clockArrivalTime γ ω p < tS) fun _ _ _ _ hx hy ↦
      neuronEvent_lt_of_arrival_lt γ ω (lt_of_lt_of_le hx (not_lt.mp hy))
  have hsplit2 := finset_sort_split_filter_zeta (neuronEventLinearOrder γ ω) E_lt
    (fun p ↦ clockArrivalTime γ ω p ≤ b) fun _ _ _ _ hx hy ↦
      neuronEvent_lt_of_arrival_lt γ ω (lt_of_le_of_lt hx (not_le.mp hy))
  rw [show E_lt.filter (fun p ↦ clockArrivalTime γ ω p ≤ b) =
      boxSpikeEvents W ω b ∪ etaBoxLeakEvents γ W ω b from by
    rw [← etaBoxEvents_filter_le hbtS.le W hlim]; ext p; simp only [E_lt, Finset.mem_filter]
    exact ⟨fun ⟨⟨hp, _⟩, hle⟩ ↦ ⟨hp, hle⟩, fun ⟨hp, hle⟩ ↦ ⟨⟨hp, lt_of_le_of_lt hle hbtS⟩, hle⟩⟩]
    at hsplit2
  let ξ_pre := (let _ := neuronEventLinearOrder γ ω; E_lt.sort (· ≤ ·)).foldl
    (applyEtaBoxEvent G W) η
  have hpre_u : 1 ≤ ξ_pre u := by
    dsimp only [ξ_pre]; rw [hsplit2, List.foldl_append, ← etaBoxProcess_def]
    refine one_le_foldl_applyEtaBoxEvent_of_no_vertex G W u _ _ hu fun p hp ↦ ?_
    have hp_mem := Finset.mem_filter.mp ((Finset.mem_sort _).mp hp)
    have hp_lt := Finset.mem_filter.mp hp_mem.1
    exact no_vertex_in_interval hb W hlim hp_lt.1 (not_le.mp hp_mem.2)
      (htS ▸ hp_lt.2) (fun hγp ↦ hp_lt.2.trans (hL hγp))
  rw [show etaBoxProcess G γ W η ω tS = applyEtaBoxEvent G W ξ_pre pS from by
    rw [etaBoxProcess_def]; change (let _ := neuronEventLinearOrder γ ω; E_tS.sort (· ≤ ·)).foldl
      (applyEtaBoxEvent G W) η = _
    rw [hsplit1, hE_ge, Finset.sort_singleton, List.foldl_append]; rfl,
    applyEtaBoxEvent_inl, etaSpikeJumpOn_apply]
  simp [huW, hpre_u, hadj.ne', Finset.mem_inter.mpr ⟨hwW, (G.mem_neighborFinset u w).mpr hadj⟩]

private lemma one_le_etaBoxProcess_of_zetaBirthTime {k : ℕ} {γ T : ℝ}
    (W : Finset (List (Fin k))) {ω : NeuronClockSample (List (Fin k))}
    (hlim : ∀ c, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop)
    (hdist : ∀ t ≤ T, ∀ p ∈ boxSpikeEvents W ω t ∪ etaBoxLeakEvents γ W ω t,
      ∀ q ∈ boxSpikeEvents W ω t ∪ etaBoxLeakEvents γ W ω t,
      p ≠ q → clockArrivalTime γ ω p ≠ clockArrivalTime γ ω q) :
    ∀ {u : List (Fin k)} {b : ℝ}, suffixFinset u ⊆ W →
      zetaBirthTime k γ ω u = some b → b ≤ T →
      1 ≤ etaBoxProcess (regularHalfTreeGraph k) γ W (unitConfig []) ω b u
  | [], b, _, hb, _ => by simp only [zetaBirthTime_nil, Option.some.injEq] at hb; subst hb; simp
  | c :: u, tS, hW, htS, htS_le => by
    rw [zetaBirthTime_cons] at htS
    cases hu : zetaBirthTime k γ ω u with
    | none => rw [hu] at htS; cases htS
    | some b =>
      rw [hu] at htS; dsimp only at htS
      have hb0 : 0 ≤ b := zetaBirthTimeFrom_ge hlim le_rfl hu
      split_ifs at htS with hwin; simp only [Option.some.injEq] at htS
      have hbtS : b < tS := htS ▸ firstArrivalAfter_gt one_pos hb0 (hlim (.inl u))
      have hu_sub : suffixFinset u ⊆ W := (Finset.subset_insert (c :: u) _).trans hW
      exact one_le_etaBoxProcess_step_spike (regularHalfTreeGraph k) hb0 W (unitConfig [])
        hlim (hdist tS htS_le) (hu_sub (self_mem_suffixFinset u))
        (hW (self_mem_suffixFinset (c :: u))) (regularHalfTreeGraph_adj.mpr (Or.inl rfl))
        htS.symm (fun hγp ↦ htS ▸ hwin.resolve_left (not_le.mpr hγp))
        (one_le_etaBoxProcess_of_zetaBirthTime (γ := γ) W hlim hdist hu_sub hu
          (hbtS.le.trans htS_le))

private lemma ae_pairwiseDistinct_etaBox' {V : Type*} [DecidableEq V] [Countable V] (γ : ℝ) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∀ (W : Finset V) (t : ℝ)
      (p q : NeuronClockIndex V × ℕ),
      p ∈ boxSpikeEvents W ω t ∪ etaBoxLeakEvents γ W ω t →
      q ∈ boxSpikeEvents W ω t ∪ etaBoxLeakEvents γ W ω t →
      p ≠ q → clockArrivalTime γ ω p ≠ clockArrivalTime γ ω q := by
  by_cases hγ : 0 < γ
  · filter_upwards [ae_pairwiseDistinct_clockArrivalTime hγ] with ω hdist _ _ p q _ _ hpq
    exact hdist p q hpq
  · filter_upwards [ae_mem_goodNeuronSample] with ω hgood W t p q hp hq hpq
    rw [etaBoxLeakEvents_eq_empty_of_nonpos_rate (not_lt.mp hγ), Finset.union_empty] at hp hq
    obtain ⟨i₁, _, n₁, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hp
    obtain ⟨i₂, _, n₂, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hq
    by_cases hi : i₁ = i₂
    · subst hi
      refine (strictMono_nat_of_lt_succ (f := fun n ↦ streamArrival 1 n (ω (.inl i₁)))
        fun n ↦ ?_).injective.ne fun h ↦ hpq (congrArg (Prod.mk (Sum.inl i₁)) h)
      rw [streamArrival_def, ite_eq_left one_pos, streamArrival_def, ite_eq_left one_pos,
        div_one, div_one, streamPartialSum_succ (n + 1)]
      exact lt_add_of_pos_right _ (lt_max_of_lt_left
        ((mem_goodNeuronSample_iff.mp hgood).1 (.inl i₁) (n + 1)))
    · exact (mem_goodNeuronSample_iff.mp hgood).2.2 i₁ i₂ n₁ n₂ hi

/-- **Almost-sure coupling `ζ_t ≤ η_t` on `regularHalfTreeGraph k`:** whenever vertex `u` is active
at time `t ≥ 0` in the branching process `ζ_t`, we have `1 ≤ η_t^{e_[]}(u)`. -/
theorem ae_zetaActive_le_etaProcess {k : ℕ} {γ : ℝ} :
    ∀ᵐ ω ∂(neuronGraphicalMeasure (List (Fin k))), ∀ t : ℝ, 0 ≤ t → ∀ u : List (Fin k),
      zetaActive k γ ω t u →
        1 ≤ etaProcess (regularHalfTreeGraph k) γ (unitConfig []) ω t u := by
  filter_upwards [ae_mem_goodNeuronSample, ae_pairwiseDistinct_etaBox' γ,
    ae_forall_eventually_etaBoxProcess_eq_etaProcess (regularHalfTreeGraph k)
      (degree_regularHalfTreeGraph_le k) γ] with ω hgood hdist hstab t _ u ⟨b, hb, hbt, hS, hL⟩
  have hlim := (mem_goodNeuronSample_iff.mp hgood).2.1
  obtain ⟨N₁, hN₁⟩ := hstab (unitConfig []) t
  obtain ⟨N₂, hN₂⟩ := exists_subset_canonExhaustion (suffixFinset u)
  let W := canonExhaustion (List (Fin k)) (max N₁ N₂) ∪ (unitConfig ([] : List (Fin k))).support
  rw [← hN₁ (max N₁ N₂) (le_max_left _ _) t le_rfl]
  exact one_le_etaBoxProcess_persist (regularHalfTreeGraph k) (zetaBirthTimeFrom_ge hlim le_rfl hb)
    hbt W (unitConfig []) hlim (one_le_etaBoxProcess_of_zetaBirthTime (γ := γ) W hlim
      (fun s _ p hp q hq hpq ↦ hdist W s p q hp hq hpq)
      (hN₂.trans ((canonExhaustion_mono _ (le_max_right _ _)).trans Finset.subset_union_left))
      hb hbt) hS hL

/-- Subgraph embedding monotonicity for global survival probability of `etaProcess`. -/
theorem probEtaGlobalSurvival_le_of_embedding {W V : Type*} [DecidableEq W] [Countable W]
    [DecidableEq V] [Countable V] {H : SimpleGraph W} {G : SimpleGraph V}
    [H.LocallyFinite] [G.LocallyFinite] (ι : H ↪g G) {Δ : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) (u₀ : W) :
    probEtaGlobalSurvival H γ u₀ ≤ probEtaGlobalSurvival G γ (ι u₀) := by
  have hdegH : ∀ u : W, H.degree u ≤ Δ := fun u ↦ by
    rw [← H.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ ι.injective]
    refine (Finset.card_le_card fun v hv ↦ ?_).trans
      ((G.card_neighborFinset_eq_degree _).le.trans (hdeg (ι u)))
    rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
    exact (G.mem_neighborFinset _ _).mpr (ι.map_rel_iff.mpr ((H.mem_neighborFinset _ _).mp hw))
  rw [probEtaGlobalSurvival_def, probEtaGlobalSurvival_def, measureReal_def,
    ← (measurePreserving_comapNeuronSample ι.injective).measure_preimage
      (nullMeasurableSet_etaGlobalSurvivalEvent H hdegH γ (unitConfig u₀)), ← measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_etaProcess_comap_le ι hdeg γ u₀] with ω hω hsurv
  simp only [Set.mem_preimage, mem_etaGlobalSurvivalEvent_iff] at hsurv ⊢
  intro t ht; obtain ⟨u, hu⟩ := exists_pos_of_totalPotential_pos (hsurv t ht)
  exact (hu.trans (hω t ht u)).trans (apply_le_totalPotential _ (ι u))

/-! ### Part 3: Root clock splitting and exponential arrival laws -/

private def splitRoot (k : ℕ) (ω : NeuronClockSample (List (Fin k))) :
    ((ℕ → ℝ) × (ℕ → ℝ)) × (Fin k → NeuronClockSample (List (Fin k))) :=
  ((ω (.inl []), ω (.inr ([], 0))), fun c ↦ comapNeuronSample (halfTreeSubtreeEmb k [c]) ω)

private lemma measurePreserving_splitRoot (k : ℕ) :
    MeasurePreserving (splitRoot k) (neuronGraphicalMeasure (List (Fin k)))
      ((poissonStreamMeasure.prod poissonStreamMeasure).prod
        (Measure.pi fun _ : Fin k ↦ neuronGraphicalMeasure (List (Fin k)))) := by
  let I := NeuronClockIndex (List (Fin k)); let μ₁ := poissonStreamMeasure
  let e : Bool → I := fun b ↦ if b then .inr ([], 0) else .inl []
  let g : Fin k × I → I := fun p ↦ match p.2 with
    | .inl v => .inl (v ++ [p.1])
    | .inr (v, m) => .inr (v ++ [p.1], m)
  have he_inj : Function.Injective e := fun a b h ↦ by cases a <;> cases b <;> simp [e] at h ⊢
  have hg_inj : Function.Injective g := by
    rintro ⟨c₁, v₁ | ⟨v₁, m₁⟩⟩ ⟨c₂, v₂ | ⟨v₂, m₂⟩⟩ h <;> try cases h
    · have ⟨hv, hc⟩ := List.append_inj (Sum.inl.inj h)
        (by have := congrArg List.length (Sum.inl.inj h); simp at this; omega)
      cases hc; subst hv; rfl
    · have h' := Prod.mk.inj (Sum.inr.inj h)
      have ⟨hv, hc⟩ := List.append_inj h'.1
        (by have := congrArg List.length h'.1; simp at this; omega)
      cases hc; subst hv; rw [h'.2]
  have hdisj : Disjoint (Set.range e) (Set.range g) := by
    rw [Set.disjoint_left]; rintro _ ⟨b, rfl⟩ ⟨⟨c, i⟩, h⟩
    cases b <;> rcases i with v | ⟨v, m⟩ <;> dsimp only [e, g] at h <;> try cases h
    · exact List.append_ne_nil_of_right_ne_nil v (List.cons_ne_nil c []) (Sum.inl.inj h)
    · exact List.append_ne_nil_of_right_ne_nil v (List.cons_ne_nil c [])
        (Prod.mk.inj (Sum.inr.inj h)).1
  have hpair := TauCeti.Probability.infinitePi_map_pair_comp (P := fun _ : I ↦ μ₁) hg_inj hdisj
  rw [Measure.map_infinitePi_infinitePi_of_inj he_inj] at hpair
  let f₁ : (Bool → ℕ → ℝ) → (ℕ → ℝ) × (ℕ → ℝ) := fun x ↦ (x false, x true)
  let f₂ : (Fin k × I → ℕ → ℝ) → (Fin k → NeuronClockSample (List (Fin k))) := fun y c i ↦ y (c, i)
  have hf₁ : Measurable f₁ := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  have hf₂ : Measurable f₂ :=
    measurable_pi_iff.mpr fun c ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (c, i)
  have hf₂_map : (Measure.infinitePi fun _ : Fin k × I ↦ μ₁).map f₂ =
      Measure.pi fun _ : Fin k ↦ neuronGraphicalMeasure (List (Fin k)) :=
    (Measure.infinitePi_map_curry (X := ℕ → ℝ) (fun (_ : Fin k) (_ : I) ↦ μ₁)).trans (by
      rw [Measure.infinitePi_eq_pi (fun _ : Fin k ↦ Measure.infinitePi fun _ : I ↦ μ₁)]
      simp_rw [neuronGraphicalMeasure_def]; rfl)
  constructor
  · unfold splitRoot
    exact ((measurable_pi_apply (.inl [])).prodMk (measurable_pi_apply (.inr ([], 0)))).prodMk
      (measurable_pi_iff.mpr fun c ↦ measurable_comapNeuronSample (halfTreeSubtreeEmb k [c]))
  · rw [show splitRoot k = Prod.map f₁ f₂ ∘ fun ω ↦ (fun b ↦ ω (e b), fun p ↦ ω (g p)) from by
          funext ω; ext <;> try rfl
          rename_i c i _; rcases i with v | ⟨v, m⟩ <;> rfl,
      neuronGraphicalMeasure_def, ← Measure.map_map (hf₁.prodMap hf₂)
        ((measurable_pi_iff.mpr fun b ↦ measurable_pi_apply (e b)).prodMk
          (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (g p))),
      hpair, ← Measure.map_prod_map _ _ hf₁ hf₂,
      Measure.infinitePi_map_eval_prod (by decide : false ≠ true), hf₂_map]
    simp only [μ₁, neuronGraphicalMeasure_def]

private lemma hasLaw_eval_zero_poissonStream :
    HasLaw (fun w : ℕ → ℝ ↦ w 0) (expMeasure 1) poissonStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  exact ⟨(measurable_pi_apply 0).aemeasurable, by
    rw [poissonStreamMeasure_def, Measure.infinitePi_map_eval]⟩

private lemma ae_firstArrivalAfter_zero_eq {rate : ℝ} (hr : 0 < rate) :
    ∀ᵐ w ∂poissonStreamMeasure, firstArrivalAfter rate 0 w = w 0 / rate := by
  filter_upwards [ae_pos_of_hasLaw_expMeasure hasLaw_eval_zero_poissonStream,
    ae_tendsto_arrival_streamCoord_atTop] with w hw hlim
  have hrc0 : renewalCountNat streamCoord (rate * 0).toNNReal w = 0 := by
    rw [mul_zero, Real.toNNReal_zero]
    exact (renewalCountNat_eq_iff hlim).mpr ⟨by simp [arrival_def],
      by simpa [arrival_def, streamCoord_apply] using Real.toNNReal_pos.mpr hw⟩
  rw [firstArrivalAfter_def, hrc0, streamArrival_def, ite_eq_left hr, streamPartialSum_succ,
    streamPartialSum_zero, zero_add, max_eq_left hw.le]

private lemma ae_firstArrivalAfter_one_zero :
    ∀ᵐ w ∂poissonStreamMeasure, firstArrivalAfter 1 0 w = w 0 ∧ 0 < w 0 := by
  filter_upwards [ae_firstArrivalAfter_zero_eq one_pos,
    ae_pos_of_hasLaw_expMeasure hasLaw_eval_zero_poissonStream] with w hw hw0
  exact ⟨by rw [hw, div_one], hw0⟩

private lemma poissonStreamMeasure_lt_firstArrivalAfter_zero {rate t : ℝ}
    (hr : 0 < rate) (ht : 0 ≤ t) :
    poissonStreamMeasure {w | t < firstArrivalAfter rate 0 w} =
      ENNReal.ofReal (Real.exp (-(rate * t))) := by
  have hae : {w | t < firstArrivalAfter rate 0 w} =ᵐ[poissonStreamMeasure]
      {w | rate * t < w 0} := by
    filter_upwards [ae_firstArrivalAfter_zero_eq hr] with w hw
    rw [hw, lt_div_iff₀ hr, mul_comm]
  rw [measure_congr hae,
    show {w : ℕ → ℝ | rate * t < w 0} = (fun w : ℕ → ℝ ↦ w 0) ⁻¹' Set.Ioi (rate * t) from rfl,
    ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi,
    hasLaw_eval_zero_poissonStream.map_eq,
    TauCeti.Probability.measure_Ioi_expMeasure one_pos (rate * t),
    ite_eq_left (mul_nonneg hr.le ht), one_mul]

private lemma poissonStreamMeasure_no_leak_before {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    poissonStreamMeasure {w | γ ≤ 0 ∨ t < firstArrivalAfter γ 0 w} =
      ENNReal.ofReal (Real.exp (-(γ * t))) := by
  rcases hγ.eq_or_lt with rfl | hγp
  · rw [show {w : ℕ → ℝ | (0 : ℝ) ≤ 0 ∨ t < firstArrivalAfter 0 0 w} = Set.univ from by ext; simp,
      measure_univ]; norm_num
  · rw [show {w : ℕ → ℝ | γ ≤ 0 ∨ t < firstArrivalAfter γ 0 w} =
      {w | t < firstArrivalAfter γ 0 w} from by ext; simp [not_le.mpr hγp]]
    exact poissonStreamMeasure_lt_firstArrivalAfter_zero hγp ht

private lemma poissonStreamMeasure_prod_spike_lt_leak {γ : ℝ} (hγ : 0 < γ) :
    (poissonStreamMeasure.prod poissonStreamMeasure)
      {p | firstArrivalAfter 1 0 p.1 < firstArrivalAfter γ 0 p.2} =
      ENNReal.ofReal (1 / (1 + γ)) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let S : Set ((ℕ → ℝ) × (ℕ → ℝ)) := {p | firstArrivalAfter 1 0 p.1 < firstArrivalAfter γ 0 p.2}
  have hS : MeasurableSet S := measurableSet_lt
    (measurable_firstArrivalAfter 1 measurable_const measurable_fst)
    (measurable_firstArrivalAfter γ measurable_const measurable_snd)
  rw [Measure.prod_apply hS]
  have hae : (fun wS : ℕ → ℝ ↦ poissonStreamMeasure (Prod.mk wS ⁻¹' S)) =ᵐ[poissonStreamMeasure]
      fun wS ↦ ENNReal.ofReal (Real.exp ((-γ) * wS 0)) := by
    filter_upwards [ae_firstArrivalAfter_one_zero] with wS ⟨hwS, hw0⟩
    rw [show Prod.mk wS ⁻¹' S = {wL | wS 0 < firstArrivalAfter γ 0 wL} from by ext; simp [S, hwS],
      poissonStreamMeasure_lt_firstArrivalAfter_zero hγ hw0.le, neg_mul]
  rw [lintegral_congr_ae hae, hasLaw_eval_zero_poissonStream.lintegral_comp
      (f := fun x : ℝ ↦ ENNReal.ofReal (Real.exp ((-γ) * x)))
      (ENNReal.measurable_ofReal.comp ((measurable_const.mul measurable_id).exp)).aemeasurable,
    ← ofReal_integral_eq_lintegral_ofReal
      ((TauCeti.Probability.integrable_exp_mul_expMeasure_iff one_pos).mpr (by linarith))
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  congr 1
  simpa [mgf, id, sub_neg_eq_add] using
    TauCeti.Probability.mgf_id_expMeasure (r := 1) (t := -γ) one_pos (by linarith)

/-! ### Part 4: Proposition 3 (`γ_2 ≥ d - 2` and `γ_g ≥ d - 2`) -/

/-- Finite-depth survival predicate for the Galton–Watson lineage of `ζ_t` starting from vertex
`u` at birth time `t₀`. -/
def SurvivesToDepth {k : ℕ} (γ : ℝ) :
    ℕ → List (Fin k) → ℝ → NeuronClockSample (List (Fin k)) → Prop
  | 0, _, _, _ => True
  | n + 1, u, t₀, ω =>
    let tS := firstArrivalAfter 1 t₀ (ω (.inl u))
    (γ ≤ 0 ∨ tS < firstArrivalAfter γ t₀ (ω (.inr (u, 0)))) ∧
      ∃ c : Fin k, SurvivesToDepth γ n (c :: u) tS ω

/-- At depth `0`, `SurvivesToDepth` always holds. -/
@[simp]
theorem survivesToDepth_zero {k : ℕ} (γ : ℝ) (u : List (Fin k)) (t₀ : ℝ)
    (ω : NeuronClockSample (List (Fin k))) :
    SurvivesToDepth γ 0 u t₀ ω ↔ True := Iff.rfl

/-- Depth-`n + 1` survival unfolds into root spiking before leaking and some child surviving to
depth `n`. -/
@[simp]
theorem survivesToDepth_succ {k : ℕ} (γ : ℝ) (n : ℕ) (u : List (Fin k)) (t₀ : ℝ)
    (ω : NeuronClockSample (List (Fin k))) :
    SurvivesToDepth γ (n + 1) u t₀ ω ↔
      let tS := firstArrivalAfter 1 t₀ (ω (.inl u))
      (γ ≤ 0 ∨ tS < firstArrivalAfter γ t₀ (ω (.inr (u, 0)))) ∧
        ∃ c : Fin k, SurvivesToDepth γ n (c :: u) tS ω := Iff.rfl

private lemma survivesToDepth_anti {k : ℕ} (γ : ℝ) :
    ∀ {m n : ℕ}, m ≤ n → ∀ (u : List (Fin k)) (t₀ : ℝ) (ω : NeuronClockSample (List (Fin k))),
      SurvivesToDepth γ n u t₀ ω → SurvivesToDepth γ m u t₀ ω
  | 0, _, _, _, _, _, _ => trivial
  | m + 1, 0, h, _, _, _, _ => absurd h (by omega)
  | m + 1, n + 1, h, u, t₀, ω, ⟨hwin, c, hc⟩ =>
    ⟨hwin, c, survivesToDepth_anti γ (Nat.le_of_succ_le_succ h) (c :: u) _ ω hc⟩

private lemma measurableSet_survivesToDepth_comp {α : Type*} [MeasurableSpace α] {k : ℕ} (γ : ℝ) :
    ∀ (n : ℕ) (u : List (Fin k)) {t₀ : α → ℝ} {ωf : α → NeuronClockSample (List (Fin k))},
      Measurable t₀ → Measurable ωf →
      MeasurableSet {a : α | SurvivesToDepth γ n u (t₀ a) (ωf a)}
  | 0, _, _, _, _, _ => by simp
  | n + 1, u, t₀, ωf, ht₀, hωf => by
    have htS := measurable_firstArrivalAfter 1 ht₀ ((measurable_pi_apply (.inl u)).comp hωf)
    have htL := measurable_firstArrivalAfter γ ht₀ ((measurable_pi_apply (.inr (u, 0))).comp hωf)
    convert ((MeasurableSet.const (γ ≤ 0)).union (measurableSet_lt htS htL)).inter
      (MeasurableSet.iUnion fun c ↦
        measurableSet_survivesToDepth_comp γ n (c :: u) htS hωf) using 1
    ext a; simp [survivesToDepth_succ]

private lemma survivesToDepth_comap_subtree {k : ℕ} (γ : ℝ) (w : List (Fin k)) :
    ∀ (n : ℕ) (u : List (Fin k)) (t₀ : ℝ) (ω : NeuronClockSample (List (Fin k))),
      SurvivesToDepth γ n u t₀ (comapNeuronSample (halfTreeSubtreeEmb k w) ω) ↔
        SurvivesToDepth γ n (u ++ w) t₀ ω
  | 0, _, _, _ => Iff.rfl
  | n + 1, u, t₀, ω => by
    simp only [survivesToDepth_succ, comapNeuronSample_inl, comapNeuronSample_inr,
      halfTreeSubtreeEmb_apply]
    exact and_congr Iff.rfl (exists_congr fun c ↦ survivesToDepth_comap_subtree γ w n (c :: u) _ ω)

private lemma survivesToDepth_neuronRestart {k : ℕ} {γ s : ℝ} (hs : 0 ≤ s)
    {ω : NeuronClockSample (List (Fin k))}
    (hlim : ∀ c, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop) :
    ∀ (n : ℕ) (u : List (Fin k)) {t₀ : ℝ}, 0 ≤ t₀ →
      (SurvivesToDepth γ n u t₀ (neuronRestart γ s ω) ↔ SurvivesToDepth γ n u (s + t₀) ω)
  | 0, _, _, _ => Iff.rfl
  | n + 1, u, t₀, ht₀ => by
    have htS0 := ht₀.trans (firstArrivalAfter_gt one_pos ht₀
      (tendsto_arrival_neuronRestart γ s hlim (.inl u))).le
    simp only [survivesToDepth_succ]
    refine and_congr (spike_lt_leak_neuronRestart hs ht₀ hlim u).symm (exists_congr fun c ↦ ?_)
    rw [survivesToDepth_neuronRestart hs hlim n (c :: u) htS0,
      add_firstArrivalAfter_neuronRestart_inl γ hs ht₀ hlim u]

private lemma measure_survivesToDepth_eq {k : ℕ} {γ t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (n : ℕ) (u : List (Fin k)) :
    (neuronGraphicalMeasure (List (Fin k))) {ω | SurvivesToDepth γ n u t₀ ω} =
      (neuronGraphicalMeasure (List (Fin k))) {ω | SurvivesToDepth γ n [] 0 ω} := by
  let P := neuronGraphicalMeasure (List (Fin k))
  have hm (s : ℝ) : MeasurableSet {ω | SurvivesToDepth γ n [] s ω} :=
    measurableSet_survivesToDepth_comp (k := k) γ n []
      (t₀ := fun _ ↦ s) measurable_const measurable_id
  calc P {ω | SurvivesToDepth γ n u t₀ ω}
      = P (comapNeuronSample (halfTreeSubtreeEmb k u) ⁻¹' {ω | SurvivesToDepth γ n [] t₀ ω}) := by
        congr 1; ext ω; simpa using (survivesToDepth_comap_subtree γ u n [] t₀ ω).symm
    _ = P {ω | SurvivesToDepth γ n [] t₀ ω} :=
        (measurePreserving_comapNeuronSample (halfTreeSubtreeEmb k u).injective).measure_preimage
          (hm t₀).nullMeasurableSet
    _ = P (neuronRestart γ t₀ ⁻¹' {ω | SurvivesToDepth γ n [] 0 ω}) := measure_congr (by
        filter_upwards [ae_nonexplosive_neuronGraphicalMeasure] with ω hlim
        simpa [add_zero] using (survivesToDepth_neuronRestart ht₀ hlim n [] le_rfl).symm)
    _ = P {ω | SurvivesToDepth γ n [] 0 ω} :=
        (measurePreserving_neuronRestart γ t₀).measure_preimage (hm 0).nullMeasurableSet

private lemma prob_survivesToDepth_succ {k : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) :
    let P := neuronGraphicalMeasure (List (Fin k))
    P.real {ω | SurvivesToDepth γ (n + 1) [] 0 ω} =
      (1 / (1 + γ)) * (1 - (1 - P.real {ω | SurvivesToDepth γ n [] 0 ω}) ^ k) := by
  intro P
  let Ω := ((ℕ → ℝ) × (ℕ → ℝ)) × (Fin k → NeuronClockSample (List (Fin k)))
  let μRoot := poissonStreamMeasure.prod poissonStreamMeasure
  let μSub := Measure.pi fun _ : Fin k ↦ P
  let E : Set Ω := {x | (γ ≤ 0 ∨ firstArrivalAfter 1 0 x.1.1 < firstArrivalAfter γ 0 x.1.2) ∧
      ∃ c : Fin k, SurvivesToDepth γ n [] (firstArrivalAfter 1 0 x.1.1) (x.2 c)}
  have hE : MeasurableSet E := by
    have htS : Measurable fun x : Ω ↦ firstArrivalAfter 1 0 x.1.1 :=
      measurable_firstArrivalAfter 1 measurable_const (measurable_fst.comp measurable_fst)
    have htL : Measurable fun x : Ω ↦ firstArrivalAfter γ 0 x.1.2 :=
      measurable_firstArrivalAfter γ measurable_const (measurable_snd.comp measurable_fst)
    convert ((MeasurableSet.const (γ ≤ 0)).union (measurableSet_lt htS htL)).inter
      (MeasurableSet.iUnion fun c ↦ measurableSet_survivesToDepth_comp γ n [] htS
        ((measurable_pi_apply c).comp measurable_snd)) using 1; ext; simp [E]
  let cVal : ℝ≥0∞ := 1 - (1 - P {ω | SurvivesToDepth γ n [] 0 ω}) ^ k
  let W : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
    {r | γ ≤ 0 ∨ firstArrivalAfter 1 0 r.1 < firstArrivalAfter γ 0 r.2}
  have hW_meas : MeasurableSet W := (MeasurableSet.const (γ ≤ 0)).union (measurableSet_lt
    (measurable_firstArrivalAfter 1 measurable_const measurable_fst)
    (measurable_firstArrivalAfter γ measurable_const measurable_snd))
  have hslice : (fun r ↦ μSub (Prod.mk r ⁻¹' E)) =ᵐ[μRoot] W.indicator (fun _ ↦ cVal) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_firstArrivalAfter_one_zero]
      with r ⟨hrEq, hr0⟩
    by_cases hmem : r ∈ W
    · rw [Set.indicator_of_mem hmem]
      let A : Set (NeuronClockSample (List (Fin k))) :=
        {ω | SurvivesToDepth γ n [] (firstArrivalAfter 1 0 r.1) ω}
      have hA : MeasurableSet A := measurableSet_survivesToDepth_comp (k := k) γ n []
        (t₀ := fun _ ↦ firstArrivalAfter 1 0 r.1) measurable_const measurable_id
      rw [show Prod.mk r ⁻¹' E = (Set.univ.pi fun _ : Fin k ↦ Aᶜ)ᶜ from by
            ext sub; simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, Set.mem_compl_iff,
              Set.mem_pi, Set.mem_univ, true_implies, A, not_forall, not_not]
            exact and_iff_right hmem,
        prob_compl_eq_one_sub (MeasurableSet.univ_pi fun _ ↦ hA.compl), Measure.pi_pi]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        prob_compl_eq_one_sub hA, cVal, A]
      rw [measure_survivesToDepth_eq (hrEq ▸ hr0.le) n []]
    · rw [Set.indicator_of_notMem hmem, show Prod.mk r ⁻¹' E = ∅ from by
          ext sub; exact ⟨fun h ↦ hmem h.1, False.elim⟩, measure_empty]
  have hW_val : μRoot W = ENNReal.ofReal (1 / (1 + γ)) := by
    rcases hγ.eq_or_lt with rfl | hγp
    · rw [show W = Set.univ from by ext; simp [W], measure_univ]; norm_num
    · rw [show W = {r | firstArrivalAfter 1 0 r.1 < firstArrivalAfter γ 0 r.2} from by
        ext; simp [W, not_le.mpr hγp]]; exact poissonStreamMeasure_prod_spike_lt_leak hγp
  rw [Measure.real_def,
    show {ω : NeuronClockSample (List (Fin k)) | SurvivesToDepth γ (n + 1) [] 0 ω} =
        splitRoot k ⁻¹' E from by
      ext ω; simp only [Set.mem_ofPred_eq, survivesToDepth_succ, Set.mem_preimage, E, splitRoot]
      exact and_congr Iff.rfl (exists_congr fun c ↦
        (survivesToDepth_comap_subtree γ [c] n [] _ ω).symm),
    (measurePreserving_splitRoot k).measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply hE, lintegral_congr_ae hslice, lintegral_indicator_const hW_meas, hW_val,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_sub_of_le (pow_le_one₀ zero_le tsub_le_self) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  change (1 - (1 - P.real {ω | SurvivesToDepth γ n [] 0 ω}) ^ k) * (1 / (1 + γ)) = _; ring

private lemma exists_fixed_point_bound {k : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < (k : ℝ) - 1) :
    ∃ qStar : ℝ, qStar ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ n : ℕ, 1 - (neuronGraphicalMeasure (List (Fin k))).real
        {ω | SurvivesToDepth γ n [] 0 ω} ≤ qStar := by
  let g : ℝ → ℝ := fun q ↦ ∑ j ∈ Finset.range k, q ^ j
  have hg1 : 1 + γ < g 1 := by
    simp only [g, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    ((show Continuous g by fun_prop).continuousAt.eventually (Ioi_mem_nhds hg1))
  let qStar : ℝ := max (1 / 2) (1 - δ / 2)
  have hq0 : 0 < qStar := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hq1 : qStar < 1 := max_lt (by norm_num) (by linarith)
  have hgq : 1 + γ < g qStar := hball (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hq1), neg_sub]
    linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)])
  have hf_le : γ / (1 + γ) + (1 / (1 + γ)) * qStar ^ k ≤ qStar := by
    have h1g : 0 < 1 + γ := by linarith
    have hgeom : (1 - qStar) * g qStar = 1 - qStar ^ k := by
      have := geom_sum_mul qStar k; dsimp only [g]; linarith
    have hrew : (1 + γ) * (qStar - (γ / (1 + γ) + (1 / (1 + γ)) * qStar ^ k)) =
        (1 - qStar) * (g qStar - (1 + γ)) := by
      have h1 : (1 + γ) * (qStar - (γ / (1 + γ) + (1 / (1 + γ)) * qStar ^ k)) =
          (1 - qStar ^ k) - (1 - qStar) * (1 + γ) := by field_simp [h1g.ne']; ring
      linarith
    linarith [pos_of_mul_pos_right
      (hrew.symm ▸ mul_pos (sub_pos.mpr hq1) (sub_pos.mpr hgq)) h1g.le]
  refine ⟨qStar, ⟨hq0, hq1⟩, fun n ↦ ?_⟩
  induction n with
  | zero => simp [Measure.real_def, hq0.le]
  | succ n ih =>
    let P := neuronGraphicalMeasure (List (Fin k))
    have hqn0 : 0 ≤ 1 - P.real {ω | SurvivesToDepth γ n [] 0 ω} :=
      sub_nonneg.mpr (by simpa [Measure.real_def] using
        ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P)))
    rw [show 1 - P.real {ω | SurvivesToDepth γ (n + 1) [] 0 ω} =
        γ / (1 + γ) + (1 / (1 + γ)) * (1 - P.real {ω | SurvivesToDepth γ n [] 0 ω}) ^ k from by
      rw [prob_survivesToDepth_succ (k := k) hγ0.le n]; have h1g : 1 + γ ≠ 0 := by linarith
      field_simp [h1g]; ring]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hqn0 ih k)
      (show 0 ≤ 1 / (1 + γ) by positivity)]

private lemma exists_zetaActive_or_spikePath_of_survivesToDepth {k : ℕ} {γ t : ℝ}
    {ω : NeuronClockSample (List (Fin k))}
    (hlim : ∀ c, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop) :
    ∀ (n : ℕ) (u : List (Fin k)) (b : ℝ),
      0 ≤ b → b ≤ t → zetaBirthTime k γ ω u = some b →
      HasSpikePath (regularHalfTreeGraph k) ω 0 [] b u →
      SurvivesToDepth γ n u b ω →
      (∃ v : List (Fin k), zetaActive k γ ω t v) ∨
        ∃ w : List (Fin k), w.length = u.length + n ∧
          ∃ b' : ℝ, b' ≤ t ∧ HasSpikePath (regularHalfTreeGraph k) ω 0 [] b' w
  | 0, u, b, _, hbt, _, hp, _ => Or.inr ⟨u, by simp, b, hbt, hp⟩
  | n + 1, u, b, hb0, hbt, hbu, hp, ⟨hwin, c, hc⟩ => by
    let tS := firstArrivalAfter 1 b (ω (.inl u))
    have hbtS : b < tS := firstArrivalAfter_gt one_pos hb0 (hlim (.inl u))
    by_cases htS : t < tS
    · exact Or.inl ⟨u, b, hbu, hbt, htS, fun hγp ↦ htS.trans (hwin.resolve_left (not_le.mpr hγp))⟩
    · rcases exists_zetaActive_or_spikePath_of_survivesToDepth hlim n (c :: u) tS
          (hb0.trans hbtS.le) (not_lt.mp htS)
          (by rw [zetaBirthTime_cons, hbu]; simp [tS, hwin])
          (hp.trans (.step (renewalCountNat streamCoord (1 * b).toNNReal (ω (.inl u)))
            (lt_of_le_of_lt hb0 hbtS) hbtS.le le_rfl
            (regularHalfTreeGraph_adj.mpr (Or.inl rfl)) rfl (.refl _ le_rfl))) hc with
        hact | ⟨w, hlen, b', hb', hpw⟩
      · exact Or.inl hact
      · exact Or.inr ⟨w, by simp [hlen]; omega, b', hb', hpw⟩

private lemma probEtaGlobalSurvival_halfTree_pos_of_lt {k : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ : γ < (k : ℝ) - 1) :
    0 < probEtaGlobalSurvival (regularHalfTreeGraph k) γ [] := by
  let P := neuronGraphicalMeasure (List (Fin k))
  let S (n : ℕ) : Set (NeuronClockSample (List (Fin k))) := {ω | SurvivesToDepth γ n [] 0 ω}
  have hlim_S : Tendsto (fun n ↦ P.real (S n)) atTop (𝓝 (P.real (⋂ n, S n))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
      (tendsto_measure_iInter_atTop
        (fun n ↦ (measurableSet_survivesToDepth_comp (k := k) γ n []
          (t₀ := fun _ ↦ (0 : ℝ)) measurable_const measurable_id).nullMeasurableSet)
        (fun _ _ hmn ω hω ↦ survivesToDepth_anti γ hmn [] 0 ω hω) ⟨0, measure_ne_top P _⟩)
  have hpos_inter : 0 < P.real (⋂ n, S n) := by
    rcases hγ0.eq_or_lt with rfl | hγp
    · have hk1 : 1 ≤ k := by
        by_contra hlt; have hk0 : k = 0 := (by omega); subst hk0; norm_num at hγ
      have hall1 : ∀ n : ℕ, P.real (S n) = 1 := fun n ↦ by
        induction n with
        | zero => simp [S, Measure.real_def]
        | succ n ih =>
          have hrec := prob_survivesToDepth_succ (k := k) le_rfl n
          change P.real (S (n + 1)) = (1 / (1 + 0)) * (1 - (1 - P.real (S n)) ^ k) at hrec
          rw [hrec, ih, sub_self, zero_pow (by omega)]; norm_num
      linarith [tendsto_nhds_unique hlim_S (by simpa only [hall1] using tendsto_const_nhds)]
    · obtain ⟨qStar, ⟨_, hq1⟩, hq_le⟩ := exists_fixed_point_bound hγp hγ
      exact lt_of_lt_of_le (sub_pos.mpr hq1)
        (ge_of_tendsto hlim_S (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ by linarith [hq_le n]⟩))
  rw [probEtaGlobalSurvival_def]
  refine hpos_inter.trans_le (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_))
  filter_upwards [ae_mem_goodNeuronSample,
    ae_all_iff.mpr fun m : ℕ ↦ ae_finite_spikeReach (regularHalfTreeGraph k)
      (degree_regularHalfTreeGraph_le k) (unitConfig []).support (m : ℝ),
    ae_zetaActive_le_etaProcess (k := k) (γ := γ)] with ω hgood hfin hzeta hinter
  rw [mem_etaGlobalSurvivalEvent_iff]; intro t ht
  obtain ⟨m, hm⟩ := exists_nat_ge t
  let F := (hfin m).toFinset
  rcases exists_zetaActive_or_spikePath_of_survivesToDepth (mem_goodNeuronSample_iff.mp hgood).2.1
      (F.sup List.length + 1) [] 0 le_rfl ht rfl (.refl [] le_rfl)
      (Set.mem_iInter.mp hinter (F.sup List.length + 1)) with
    ⟨v, hv⟩ | ⟨w, hlen, b', hb', hpw⟩
  · exact (hzeta t ht v hv).trans (apply_le_totalPotential _ v)
  · have hle : w.length ≤ F.sup List.length := Finset.le_sup (f := List.length)
      ((hfin m).mem_toFinset.mpr ⟨[], by simp, hpw.mono_right (hb'.trans hm)⟩)
    simp only [List.length_nil, zero_add] at hlen; omega

/-- For `d ≥ 2` and `0 ≤ γ < d - 2`, the auxiliary binary process `η_t` survives globally with
strictly positive probability on `regularTreeGraph d`. -/
theorem probEtaGlobalSurvival_pos_of_lt {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : γ < (d : ℝ) - 2) :
    0 < probEtaGlobalSurvival (regularTreeGraph d) γ (regularTreeRoot d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact (probEtaGlobalSurvival_halfTree_pos_of_lt (k := k) hγ0
      (by push_cast at hγ; linarith)).trans_le
    (probEtaGlobalSurvival_le_of_embedding (halfTreeCompEmb k)
      (fun v ↦ (degree_regularTreeGraph (k + 1) v).le) γ [])

private lemma bddAbove_probGlobalSurvival_regularTree (d : ℕ)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] :
    BddAbove {γ : ℝ | 0 ≤ γ ∧
      0 < probGlobalSurvival (regularTreeGraph d) w γ (regularTreeRoot d)} :=
  ⟨(lambdaSup (regularTreeGraph d) w : ℝ) - 1, fun γ ⟨hγ0, hpos⟩ ↦ by_contra fun hgt ↦ by
    linarith [probGlobalSurvival_eq_zero_of_gt_lambdaSup_sub_one (regularTreeGraph d) w
      (fun v ↦ (degree_regularTreeGraph d v).le) hγ0 (not_le.mp hgt) (regularTreeRoot d)]⟩

/-- **Proposition 3 (`\label{Prop3}`)** lower bound for the binary critical value:
`d - 2 ≤ γ_2` on `regularTreeGraph d` (`d ≥ 2`). -/
theorem gammaEtaGlobal_ge {d : ℕ} (hd : 2 ≤ d) :
    (d : ℝ) - 2 ≤ gammaEtaGlobal (regularTreeGraph d) (regularTreeRoot d) := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · rw [gammaEtaGlobal_def, show ((2 : ℕ) : ℝ) - 2 = 0 by norm_num]
    exact Real.sSup_nonneg fun _ h ↦ h.1
  · have hd_pos : 0 < (d : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast hd3)
    have hbdd : BddAbove {γ : ℝ | 0 ≤ γ ∧
        0 < probEtaGlobalSurvival (regularTreeGraph d) γ (regularTreeRoot d)} := by
      refine (bddAbove_probGlobalSurvival_regularTree d (unitWeight (regularTreeGraph d))).mono ?_
      exact fun γ h ↦ ⟨h.1, h.2.trans_le (probEtaGlobalSurvival_le_probGlobalSurvival
        (regularTreeGraph d) (unitWeight (regularTreeGraph d)) γ (regularTreeRoot d))⟩
    by_contra hlt
    let γ := max 0 ((gammaEtaGlobal (regularTreeGraph d) (regularTreeRoot d) + ((d : ℝ) - 2)) / 2)
    have hle : γ ≤ gammaEtaGlobal (regularTreeGraph d) (regularTreeRoot d) :=
      (gammaEtaGlobal_def (regularTreeGraph d) (regularTreeRoot d)).symm ▸ le_csSup hbdd
        ⟨le_max_left _ _,
          probEtaGlobalSurvival_pos_of_lt hd (le_max_left _ _) (max_lt hd_pos (by linarith))⟩
    linarith [le_max_right (0 : ℝ)
      ((gammaEtaGlobal (regularTreeGraph d) (regularTreeRoot d) + ((d : ℝ) - 2)) / 2)]

/-- **Proposition 3 (`\label{Prop3}`):** For every valid interaction weight matrix `w` on the
homogeneous tree `regularTreeGraph d` (`d ≥ 2`), `d - 2 ≤ γ_g`. -/
theorem proposition3_gammaGlobal_ge {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] :
    (d : ℝ) - 2 ≤ gammaGlobal (regularTreeGraph d) w (regularTreeRoot d) := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · rw [gammaGlobal_def, show ((2 : ℕ) : ℝ) - 2 = 0 by norm_num]
    exact Real.sSup_nonneg fun _ h ↦ h.1
  · exact (gammaEtaGlobal_ge hd).trans (gammaEtaGlobal_le_gammaGlobal (regularTreeGraph d) w
      (regularTreeRoot d) ⟨0, le_rfl, probEtaGlobalSurvival_pos_of_lt hd le_rfl
        (sub_pos.mpr (by exact_mod_cast hd3))⟩ (bddAbove_probGlobalSurvival_regularTree d w))

/-! ### Part 5: Exact branching occupancy and Remark 3.3 (`\eqref{E1}`) lower bound -/

private lemma measure_zetaActive_eq {k : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → ∀ u : List (Fin k), u.length = n →
      (neuronGraphicalMeasure (List (Fin k))) {ω | zetaActive k γ ω t u} =
        ENNReal.ofReal (Real.exp (-(1 + γ) * t) * t ^ n / (n.factorial : ℝ)) := by
  intro n; induction n with
  | zero =>
    intro t ht u hlen; obtain rfl : u = [] := List.eq_nil_of_length_eq_zero hlen
    let A : Set (ℕ → ℝ) := {w | t < firstArrivalAfter 1 0 w}
    let B : Set (ℕ → ℝ) := {w | γ ≤ 0 ∨ t < firstArrivalAfter γ 0 w}
    have hAB : MeasurableSet ((A ×ˢ B) ×ˢ
        (Set.univ : Set (Fin k → NeuronClockSample (List (Fin k))))) :=
      ((measurableSet_lt measurable_const (measurable_firstArrivalAfter 1 measurable_const
          measurable_id)).prod ((MeasurableSet.const (γ ≤ 0)).union (measurableSet_lt
        measurable_const (measurable_firstArrivalAfter γ measurable_const measurable_id)))).prod
        MeasurableSet.univ
    rw [show {ω : NeuronClockSample (List (Fin k)) | zetaActive k γ ω t []} =
          splitRoot k ⁻¹' ((A ×ˢ B) ×ˢ Set.univ) from by
        ext ω; simp only [Set.mem_ofPred_eq, zetaActive_def, zetaBirthTime_nil, Option.some.injEq,
          exists_eq_left', ht, true_and, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true,
          splitRoot, A, B]
        exact and_congr Iff.rfl
          ⟨fun h ↦ (le_or_gt γ 0).imp_right h, fun h hγp ↦ h.resolve_left (not_le.mpr hγp)⟩,
      (measurePreserving_splitRoot k).measure_preimage hAB.nullMeasurableSet,
      Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
      poissonStreamMeasure_lt_firstArrivalAfter_zero one_pos ht, one_mul,
      poissonStreamMeasure_no_leak_before hγ ht,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 1; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    congr 1; ring
  | succ n ih =>
    intro t ht u hlen; rcases List.eq_nil_or_concat' u with rfl | ⟨v, c, rfl⟩; · simp at hlen
    have hv_len : v.length = n := by simp at hlen; omega
    let Ω := ((ℕ → ℝ) × (ℕ → ℝ)) × (Fin k → NeuronClockSample (List (Fin k)))
    let P := neuronGraphicalMeasure (List (Fin k)); let μSub := Measure.pi fun _ : Fin k ↦ P
    let E : Set Ω := {x | (γ ≤ 0 ∨ firstArrivalAfter 1 0 x.1.1 < firstArrivalAfter γ 0 x.1.2) ∧
      zetaActiveFrom k γ (firstArrivalAfter 1 0 x.1.1) t (x.2 c) v}
    have hE : MeasurableSet E := by
      have htS : Measurable fun x : Ω ↦ firstArrivalAfter 1 0 x.1.1 :=
        measurable_firstArrivalAfter 1 measurable_const (measurable_fst.comp measurable_fst)
      have htL : Measurable fun x : Ω ↦ firstArrivalAfter γ 0 x.1.2 :=
        measurable_firstArrivalAfter γ measurable_const (measurable_snd.comp measurable_fst)
      convert ((MeasurableSet.const (γ ≤ 0)).union (measurableSet_lt htS htL)).inter
        (measurableSet_zetaActiveFrom k γ t htS ((measurable_pi_apply c).comp measurable_snd) v)
        using 1; ext; simp [E]
    let g : ℝ → ℝ≥0∞ := Set.indicator (Set.Ioc 0 t) fun x ↦
      ENNReal.ofReal (Real.exp (-(γ * x))) *
        ENNReal.ofReal (Real.exp (-(1 + γ) * (t - x)) * (t - x) ^ n / (n.factorial : ℝ))
    have hinner : ∫⁻ r, μSub (Prod.mk r ⁻¹' E) ∂(poissonStreamMeasure.prod poissonStreamMeasure) =
        ∫⁻ wS, g (wS 0) ∂poissonStreamMeasure := by
      rw [lintegral_prod _ (measurable_measure_prodMk_left hE).aemeasurable]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_firstArrivalAfter_one_zero] with wS ⟨hx, hw0⟩
      let B : Set (ℕ → ℝ) := {wL | γ ≤ 0 ∨ wS 0 < firstArrivalAfter γ 0 wL}
      let F : Set (NeuronClockSample (List (Fin k))) := {ω' | zetaActiveFrom k γ (wS 0) t ω' v}
      have hF : MeasurableSet F :=
        measurableSet_zetaActiveFrom k γ t (t₀ := fun _ ↦ wS 0) measurable_const measurable_id v
      have hsub_val (wL : ℕ → ℝ) :
          μSub (Prod.mk (wS, wL) ⁻¹' E) = B.indicator (fun _ ↦ P F) wL := by
        by_cases hmem : wL ∈ B
        · rw [Set.indicator_of_mem hmem,
            show Prod.mk (wS, wL) ⁻¹' E = (fun sub : Fin k → _ ↦ sub c) ⁻¹' F from by
              ext sub; change ((γ ≤ 0 ∨ firstArrivalAfter 1 0 wS < firstArrivalAfter γ 0 wL) ∧
                zetaActiveFrom k γ (firstArrivalAfter 1 0 wS) t (sub c) v) ↔ _
              rw [hx]; exact and_iff_right hmem,
            ← Measure.map_apply (measurable_pi_apply c) hF,
            (measurePreserving_eval (fun _ : Fin k ↦ P) c).map_eq]
        · rw [Set.indicator_of_notMem hmem, show Prod.mk (wS, wL) ⁻¹' E = ∅ from by
              ext sub; simp only [Set.mem_empty_iff_false, iff_false]
              change ¬ ((γ ≤ 0 ∨ firstArrivalAfter 1 0 wS < firstArrivalAfter γ 0 wL) ∧ _)
              rw [hx]; exact fun h ↦ hmem h.1, measure_empty]
      simp_rw [hsub_val]
      rw [lintegral_indicator_const (show MeasurableSet B from (MeasurableSet.const (γ ≤ 0)).union
          (measurableSet_lt measurable_const
            (measurable_firstArrivalAfter γ measurable_const measurable_id))),
        poissonStreamMeasure_no_leak_before hγ hw0.le, mul_comm]
      by_cases hxt : wS 0 ≤ t
      · dsimp only [g]; rw [Set.indicator_of_mem (show wS 0 ∈ Set.Ioc 0 t from ⟨hw0, hxt⟩)]
        congr 1
        rw [measure_congr (by
              filter_upwards [ae_nonexplosive_neuronGraphicalMeasure] with ω' hlim
              exact zetaActiveFrom_neuronRestart hw0.le hlim v :
              F =ᵐ[P] neuronRestart γ (wS 0) ⁻¹' {ω' | zetaActive k γ ω' (t - wS 0) v}),
          (measurePreserving_neuronRestart γ (wS 0)).measure_preimage
            (measurableSet_zetaActive k γ (t - wS 0) v).nullMeasurableSet]
        exact ih (sub_nonneg.mpr hxt) v hv_len
      · dsimp only [g]; rw [Set.indicator_of_notMem (show wS 0 ∉ Set.Ioc 0 t from fun h ↦ hxt h.2)]
        have hae0 : ∀ᵐ ω' ∂P, ω' ∉ F := by
          filter_upwards [ae_nonexplosive_neuronGraphicalMeasure] with ω' hlim ⟨b, hb, hbt, _⟩
          linarith [zetaBirthTimeFrom_ge hlim hw0.le hb]
        rw [ae_iff] at hae0; rw [show P F = 0 by simpa using hae0, mul_zero]
    let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
    have hg_meas : Measurable g :=
      ((ENNReal.measurable_ofReal.comp ((measurable_const.mul measurable_id).neg.exp)).mul
        (ENNReal.measurable_ofReal.comp
          ((((measurable_const.mul (measurable_const.sub measurable_id)).exp).mul
            ((measurable_const.sub measurable_id).pow_const n)).div_const _))).indicator
        measurableSet_Ioc
    have hpdf_m : Measurable (exponentialPDF 1) := by
      simp_rw [funext (exponentialPDF_eq 1)]
      exact ENNReal.measurable_ofReal.comp (Measurable.ite measurableSet_Ici
        (measurable_const.mul (measurable_const.mul measurable_id).neg.exp) measurable_const)
    rw [show {ω : NeuronClockSample (List (Fin k)) | zetaActive k γ ω t (v ++ [c])} =
          splitRoot k ⁻¹' E from by
        ext ω; change zetaActiveFrom k γ 0 t ω (v ++ [c]) ↔
          (γ ≤ 0 ∨ firstArrivalAfter 1 0 (ω (.inl [])) <
              firstArrivalAfter γ 0 (ω (.inr ([], 0)))) ∧
            zetaActiveFrom k γ (firstArrivalAfter 1 0 (ω (.inl []))) t
              (comapNeuronSample (halfTreeSubtreeEmb k [c]) ω) v
        simp only [zetaActiveFrom, zetaBirthTimeFrom_append_singleton,
          comapNeuronSample_inl, comapNeuronSample_inr, halfTreeSubtreeEmb_apply]
        split_ifs with hwin <;> simp [hwin],
      (measurePreserving_splitRoot k).measure_preimage hE.nullMeasurableSet,
      Measure.prod_apply hE, hinner,
      hasLaw_eval_zero_poissonStream.lintegral_comp hg_meas.aemeasurable,
      TauCeti.Probability.expMeasure_eq_withDensity,
      lintegral_withDensity_eq_lintegral_mul volume hpdf_m hg_meas,
      show (fun x : ℝ ↦ (exponentialPDF 1 * g) x) = Set.indicator (Set.Ioc 0 t) fun x ↦
          ENNReal.ofReal (Real.exp (-(1 + γ) * t) * ((t - x) ^ n / (n.factorial : ℝ))) from by
        funext x; simp only [Pi.mul_apply]
        by_cases hx : x ∈ Set.Ioc 0 t
        · dsimp only [g]
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, exponentialPDF_of_nonneg hx.1.le,
            one_mul, one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          have hexp : Real.exp (-x) * Real.exp (-(γ * x)) * Real.exp (-(1 + γ) * (t - x)) =
              Real.exp (-(1 + γ) * t) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [← hexp]; ring
        · simp [g, hx],
      lintegral_indicator measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal
        ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (ae_restrict_mem measurableSet_Ioc |>.mono fun x hx ↦ mul_nonneg (Real.exp_pos _).le
          (div_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) n) (Nat.cast_nonneg _)))]
    congr 1; have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun y : ℝ ↦ y ^ n) t,
      sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
      Nat.factorial_succ, Nat.cast_mul, div_div, ← hcast]; ring

/-- Exact occupancy probability of vertex `u : List (Fin k)` in the branching process `ζ_t` at time
`t ≥ 0`: `ℙ(ζ_t(u) = 1) = exp(-(1 + γ) t) * t ^ u.length / u.length!`. -/
theorem prob_zetaActive_eq {k : ℕ} {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) (u : List (Fin k)) :
    (neuronGraphicalMeasure (List (Fin k))).real {ω | zetaActive k γ ω t u} =
      Real.exp (-(1 + γ) * t) * t ^ u.length / (u.length.factorial : ℝ) := by
  rw [Measure.real_def, measure_zetaActive_eq hγ u.length ht u rfl,
    ENNReal.toReal_ofReal (by positivity)]

/-- Integrability of `totalPotential (etaProcess ...)` on `regularTreeGraph d`. -/
theorem integrable_totalPotential_etaProcess {d : ℕ} {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    Integrable
      (fun ω ↦ (totalPotential (etaProcess (regularTreeGraph d) γ
        (unitConfig (regularTreeRoot d)) ω t) : ℝ))
      (neuronGraphicalMeasure (RegularTreeVertex d)) := by
  refine (integrable_totalPotential_neuronProcess (regularTreeGraph d)
    (unitWeight (regularTreeGraph d)) (fun v ↦ (degree_regularTreeGraph d v).le) hγ
    (unitConfig (regularTreeRoot d)) ht).mono'
    ((measurable_from_top.comp (measurable_totalPotential_etaProcess
      (regularTreeGraph d) γ (unitConfig (regularTreeRoot d)) t)).aestronglyMeasurable) ?_
  filter_upwards [ae_etaProcess_le_neuronProcess (regularTreeGraph d)
    (unitWeight (regularTreeGraph d)) γ] with ω hω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast totalPotential_le_of_le
    (hω (fun i ↦ by rw [unitConfig_apply]; split_ifs <;> omega) le_rfl t ht)

/-- Lower bound on the expected total potential of the binary process `η_t` on `regularTreeGraph d`
(`d ≥ 2`): `exp((d - 2 - γ) t) ≤ 𝔼(|η_t^{e_o}|)`. -/
theorem exp_le_integral_totalPotential_etaProcess {d : ℕ} (hd : 2 ≤ d) {γ t : ℝ}
    (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    Real.exp (((d : ℝ) - 2 - γ) * t) ≤
      ∫ ω, (totalPotential (etaProcess (regularTreeGraph d) γ
        (unitConfig (regularTreeRoot d)) ω t) : ℝ)
        ∂(neuronGraphicalMeasure (RegularTreeVertex d)) := by
  cases d with
  | zero => omega
  | succ k =>
    let P_tree := neuronGraphicalMeasure (RegularTreeBranch k)
    let P_half := neuronGraphicalMeasure (List (Fin k)); let ι := halfTreeCompEmb k
    let L (n : ℕ) : Finset (List (Fin k)) := (Finset.univ : Finset (Fin n → Fin k)).image List.ofFn
    have hlen_L (n : ℕ) {u : List (Fin k)} (hu : u ∈ L n) : u.length = n := by
      rcases Finset.mem_image.mp hu with ⟨f, _, rfl⟩; exact List.length_ofFn
    have hmp := measurePreserving_comapNeuronSample ι.injective
    have hint_eta : Integrable (fun ω ↦ (totalPotential (etaProcess (regularTreeBranchGraph k) γ
        (unitConfig RegularTreeBranch.base) ω t) : ℝ)) P_tree :=
      integrable_totalPotential_etaProcess (d := k + 1) hγ ht
    have hpartial (M : ℕ) :
        Real.exp (-(1 + γ) * t) *
          ∑ n ∈ Finset.range (M + 1), ((k : ℝ) * t) ^ n / (n.factorial : ℝ) ≤
        ∫ ω, (totalPotential (etaProcess (regularTreeBranchGraph k) γ
          (unitConfig RegularTreeBranch.base) ω t) : ℝ) ∂P_tree := by
      let F_M : Finset (List (Fin k)) := (Finset.range (M + 1)).biUnion L
      let g (u : List (Fin k)) (ω : NeuronClockSample (RegularTreeBranch k)) : ℝ≥0∞ :=
        (comapNeuronSample ι ⁻¹' {ω' | zetaActive k γ ω' t u}).indicator 1 ω
      refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ Nat.cast_nonneg _)).mp ?_
      rw [ofReal_integral_eq_lintegral_ofReal hint_eta (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
      calc ENNReal.ofReal (Real.exp (-(1 + γ) * t) *
              ∑ n ∈ Finset.range (M + 1), ((k : ℝ) * t) ^ n / (n.factorial : ℝ))
          = ∑ u ∈ F_M, P_half {ω | zetaActive k γ ω t u} := by
            rw [Finset.sum_biUnion]
            · rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [Finset.sum_congr rfl fun u hu ↦ measure_zetaActive_eq hγ n ht u (hlen_L n hu),
                Finset.sum_const, Finset.card_image_of_injective _ List.ofFn_injective,
                Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
                nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              congr 1; push_cast; rw [mul_pow]; ring
            · intro n₁ _ n₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
              intro u hu₁ hu₂; exact hne ((hlen_L n₁ hu₁).symm.trans (hlen_L n₂ hu₂))
        _ = ∫⁻ ω, (∑ u ∈ F_M, g u ω) ∂P_tree := by
            have hsum (s : Finset (List (Fin k))) :
                ∫⁻ ω, (∑ u ∈ s, g u ω) ∂P_tree = ∑ u ∈ s, ∫⁻ ω, g u ω ∂P_tree := by
              induction s using Finset.induction_on with
              | empty => simp
              | @insert a s ha ih =>
                simp_rw [Finset.sum_insert ha]; rw [lintegral_add_left (f := g a)
                  (measurable_const.indicator ((measurable_comapNeuronSample ι)
                    (measurableSet_zetaActive k γ t a))), ih]
            rw [hsum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [lintegral_indicator_one
              ((measurable_comapNeuronSample ι) (measurableSet_zetaActive k γ t u)),
              hmp.measure_preimage (measurableSet_zetaActive k γ t u).nullMeasurableSet]
        _ ≤ ∫⁻ ω, ENNReal.ofReal (totalPotential (etaProcess (regularTreeBranchGraph k) γ
              (unitConfig RegularTreeBranch.base) ω t) : ℝ) ∂P_tree := by
            refine lintegral_mono_ae ?_
            filter_upwards [hmp.quasiMeasurePreserving.ae
                (ae_zetaActive_le_etaProcess (k := k) (γ := γ)),
              ae_etaProcess_comap_le ι (fun v ↦ (degree_regularTreeGraph (k + 1) v).le) γ []]
              with ω hzeta hcomap
            let ξ := etaProcess (regularTreeBranchGraph k) γ
              (unitConfig RegularTreeBranch.base) ω t
            calc ∑ u ∈ F_M, g u ω
                ≤ ∑ u ∈ F_M, ((ξ (ι u) : ℕ) : ℝ≥0∞) := Finset.sum_le_sum fun u _ ↦ by
                  dsimp only [g]
                  by_cases hact : zetaActive k γ (comapNeuronSample ι ω) t u
                  · rw [Set.indicator_of_mem hact, Pi.one_apply]
                    exact_mod_cast (hzeta t ht u hact).trans (hcomap t ht u)
                  · rw [Set.indicator_of_notMem hact]; exact zero_le
              _ = ∑ v ∈ F_M.image ι, ((ξ v : ℕ) : ℝ≥0∞) := (Finset.sum_image
                  (f := fun v ↦ ((ξ v : ℕ) : ℝ≥0∞)) fun _ _ _ _ h ↦ ι.injective h).symm
              _ ≤ ∑ v ∈ F_M.image ι ∪ ξ.support, ((ξ v : ℕ) : ℝ≥0∞) :=
                  Finset.sum_le_sum_of_subset Finset.subset_union_left
              _ = ENNReal.ofReal (totalPotential ξ : ℝ) := by
                  rw [totalPotential_def, Finsupp.sum, ENNReal.ofReal_natCast, Nat.cast_sum,
                    ← Finset.sum_subset Finset.subset_union_right fun v _ hv ↦ by
                      simp [Finsupp.notMem_support_iff.mp hv]]
    have hbound := le_of_tendsto (((Real.exp_eq_exp_ℝ ▸ (NormedSpace.expSeries_div_hasSum_exp
        ((k : ℝ) * t)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul
        (Real.exp (-(1 + γ) * t)))) (Filter.eventually_atTop.mpr ⟨0, fun M _ ↦ hpartial M⟩)
    rw [← Real.exp_add] at hbound
    change Real.exp ((((k + 1 : ℕ) : ℝ) - 2 - γ) * t) ≤
      ∫ ω, (totalPotential (etaProcess (regularTreeBranchGraph k) γ
        (unitConfig RegularTreeBranch.base) ω t) : ℝ) ∂P_tree
    convert hbound using 2; push_cast; ring

/-- **Remark 3.3 (`\eqref{E1}`) lower bound:** For every valid weight matrix `w` on
`regularTreeGraph d` (`d ≥ 2`), `γ ≥ 0`, and `t ≥ 0`,
`exp((d - 2 - γ) t) ≤ 𝔼_w(|ξ_t^{e_o}|)`. -/
theorem exp_le_integral_totalPotential_neuronProcess {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    Real.exp (((d : ℝ) - 2 - γ) * t) ≤
      ∫ ω, (totalPotential (neuronProcess (regularTreeGraph d) w γ
        (unitConfig (regularTreeRoot d)) ω t) : ℝ)
        ∂(neuronGraphicalMeasure (RegularTreeVertex d)) := by
  refine (exp_le_integral_totalPotential_etaProcess hd hγ ht).trans ?_
  refine integral_mono_ae (integrable_totalPotential_etaProcess hγ ht)
    (integrable_totalPotential_neuronProcess (regularTreeGraph d) w
      (fun v ↦ (degree_regularTreeGraph d v).le) hγ (unitConfig (regularTreeRoot d)) ht) ?_
  filter_upwards [ae_etaProcess_le_neuronProcess (regularTreeGraph d) w γ] with ω hω
  exact_mod_cast totalPotential_le_of_le
    (hω (fun i ↦ by rw [unitConfig_apply]; split_ifs <;> omega) le_rfl t ht)

/-- **Remark 3.3 (`\eqref{E1}`):** Two-sided exponential bounds on `𝔼_w(|ξ_t^{e_o}|)` on
`regularTreeGraph d` (`d ≥ 2`):
`exp((d - 2 - γ) t) ≤ 𝔼_w(|ξ_t^{e_o}|) ≤ exp((λ - 1 - γ) t)`. -/
theorem remark_expectation_bounds {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    Real.exp (((d : ℝ) - 2 - γ) * t) ≤
      ∫ ω, (totalPotential (neuronProcess (regularTreeGraph d) w γ
        (unitConfig (regularTreeRoot d)) ω t) : ℝ)
        ∂(neuronGraphicalMeasure (RegularTreeVertex d)) ∧
    ∫ ω, (totalPotential (neuronProcess (regularTreeGraph d) w γ
      (unitConfig (regularTreeRoot d)) ω t) : ℝ)
      ∂(neuronGraphicalMeasure (RegularTreeVertex d)) ≤
      Real.exp (((lambdaSup (regularTreeGraph d) w : ℝ) - 1 - γ) * t) :=
  ⟨exp_le_integral_totalPotential_neuronProcess hd w hγ ht,
    proposition2_expectation_le (regularTreeGraph d) w
      (fun v ↦ (degree_regularTreeGraph d v).le) hγ (regularTreeRoot d) ht⟩

end Papers.arxiv_2102_03416
