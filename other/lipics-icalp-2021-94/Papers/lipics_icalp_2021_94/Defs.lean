module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenjian Lu and Igor C. Oliveira, "An
   Efficient Coding Theorem via Probabilistic Representations and Its Applications",
   lipics-icalp-2021-94, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.94. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2021_94.FramedPTM
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
public import CslibFrontier.Computability.Probabilistic.Time
public import CslibFrontier.Computability.Probabilistic.Sampling
public import CslibFrontier.Probability.BitString
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.FrameMachines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Time-Bounded Kolmogorov Complexity (`rKt`), `Kt`, and Universal Samplers

This module defines universal deterministic and randomized Turing machine execution on top of
`Turing.MultiTapeTM.Universal`, formalizes Definition 7 (`rKt_δ`, `rKt`, and `Kt`) from Lu and
Oliveira (ICALP 2021), proves exact probability preservation under `ptmToFramedTM`, and constructs
the universal time-bounded sampler `U(1^m)` together with Claims 19 and 20.

## Main definitions

* `Papers.lipics_icalp_2021_94.universalTMRunFor`: deterministic universal execution.
* `Papers.lipics_icalp_2021_94.universalRTMRunFor`, `universalRTMProb`: randomized universal
  execution and acceptance probability.
* `Papers.lipics_icalp_2021_94.erKtWith`, `rKt`, `kt`: Definition 7 (`rKt_δ`, `rKt`, `Kt`).
* `Papers.lipics_icalp_2021_94.IsRKtRepr`, `IsKtRepr`: valid `rKt` and `Kt` representations.
* `Papers.lipics_icalp_2021_94.universalSampler`: the universal time-bounded sampler `U(1^m)`.

## Main results

* `Papers.lipics_icalp_2021_94.universalRTMProb_mono`: monotonicity in the time bound `t`.
* `Papers.lipics_icalp_2021_94.clog_length_le_rKt`, `exists_linear_bound_rKt`: fundamental lower
  and linear upper bounds on `rKt` (and `kt`).
* `Papers.lipics_icalp_2021_94.universalRTMProb_ptmToFramed`: exact probability preservation.
* `Papers.lipics_icalp_2021_94.claim_19_universalSampler_time`: Claim 19 (`2^{O(m)}` time).
* `Papers.lipics_icalp_2021_94.claim_20_universalSampler_prob`: Claim 20 (`Pr[U(1^k) = x] ≥
  (1 / k) · 2^{-k} · (2 / 3)` whenever `rKt(x) ≤ k`).
-/

public section

namespace Papers.lipics_icalp_2021_94

open Cslib Cslib.BitString Cslib.Probability
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open scoped ENNReal

/-! ### Universal Simulation Properties -/

/-- A halted configuration is fixed by `Universal.stepOut`. -/
theorem stepOut_of_halted (d : Desc) (inp : List ℕ) {c : SCfg × List ℕ} (h : c.1.state = none) :
    stepOut d inp c = c := by
  rcases c with ⟨⟨st, ip, wt⟩, out⟩
  simp only at h
  subst h
  simp [stepOut, Universal.step]

/-- Iterated `stepOut` preserves any halted configuration. -/
theorem stepOut_iterate_of_halted (d : Desc) (inp : List ℕ) {c : SCfg × List ℕ}
    (h : c.1.state = none) (k : ℕ) : (stepOut d inp)^[k] c = c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, stepOut_of_halted d inp h]

/-- Once `Universal.simulate` halts at step `t`, all later steps yield the exact same output and
halted flag. -/
theorem simulate_eq_of_halted {d : Desc} {inp : List ℕ} {t t' : ℕ} (hle : t ≤ t')
    (h : (simulate d inp t).2 = true) : simulate d inp t' = simulate d inp t := by
  have hnone : ((stepOut d inp)^[t] (init d, [])).1.state = none := by
    simpa [simulate] using h
  have heq : (stepOut d inp)^[t'] (init d, []) = (stepOut d inp)^[t] (init d, []) := by
    rw [show t' = (t' - t) + t by omega, Function.iterate_add_apply,
      stepOut_iterate_of_halted d inp hnone]
  simp only [simulate, heq]

/-- Each step of `stepOut` emits at most one symbol. -/
theorem length_simulate_le (d : Desc) (inp : List ℕ) (t : ℕ) :
    (simulate d inp t).1.length ≤ t := by
  have hgen : ∀ k (c : SCfg × List ℕ), ((stepOut d inp)^[k] c).2.length ≤ c.2.length + k := by
    intro k
    induction k with
    | zero => intro c; simp
    | succ k ih =>
      intro c
      rw [Function.iterate_succ_apply']
      have hstep : (stepOut d inp ((stepOut d inp)^[k] c)).2.length ≤
          ((stepOut d inp)^[k] c).2.length + 1 := by
        simp only [stepOut, List.length_append]
        cases (Universal.step d inp ((stepOut d inp)^[k] c).1).2 <;> simp
      have := ih c
      omega
  simpa [simulate] using hgen t (init d, [])

/-- After `k` steps of `stepOut`, the input head position is at most `k + 1`. -/
private theorem inputPos_stepOut_le (d : Desc) (inp : List ℕ) (k : ℕ) :
    ((stepOut d inp)^[k] (init d, [])).1.inputPos ≤ k + 1 := by
  induction k with
  | zero => simp [init]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set c := (stepOut d inp)^[k] (init d, [])
    simp only [stepOut]
    cases hst : c.1.state with
    | none => simp [Universal.step, hst]; omega
    | some q =>
      simp only [Universal.step, hst]
      cases hfind : d.table.find? (·.1 = c.1.key inp q) with
      | none => simp; omega
      | some e =>
        simp only [Act.apply]
        cases e.2.inputTape with
        | zero => simp only [moveInput]; omega
        | neg => simp only [moveInput]; omega
        | pos => simp only [moveInput]; split_ifs <;> omega

/-- `inputSymbol` at position `p ≤ N` depends only on `inp.take N`. -/
private theorem inputSymbol_eq_of_take_eq {inp₁ inp₂ : List ℕ} {N p : ℕ}
    (htake : inp₁.take N = inp₂.take N) (hp : p ≤ N) :
    inputSymbol inp₁ p = inputSymbol inp₂ p := by
  unfold inputSymbol
  split_ifs with hp0
  · rfl
  · have hlt : p - 1 < N := by omega
    rw [List.head?_drop, List.head?_drop]
    have h1 : (inp₁.take N)[p - 1]? = inp₁[p - 1]? := List.getElem?_take_of_lt hlt
    have h2 : (inp₂.take N)[p - 1]? = inp₂[p - 1]? := List.getElem?_take_of_lt hlt
    rw [← h1, ← h2, htake]

/-- `t` steps of `Universal.simulate` depend only on the first `t + 1` input symbols. -/
theorem simulate_eq_of_take_eq (d : Desc) {inp₁ inp₂ : List ℕ} {t : ℕ}
    (htake : inp₁.take (t + 1) = inp₂.take (t + 1)) :
    simulate d inp₁ t = simulate d inp₂ t := by
  have hstep_eq : ∀ k ≤ t,
      (stepOut d inp₁)^[k] (init d, []) = (stepOut d inp₂)^[k] (init d, []) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      set c := (stepOut d inp₂)^[k] (init d, [])
      have hpos : c.1.inputPos ≤ t + 1 := (inputPos_stepOut_le d inp₂ k).trans (by omega)
      have hsym : inputSymbol inp₁ c.1.inputPos = inputSymbol inp₂ c.1.inputPos :=
        inputSymbol_eq_of_take_eq htake hpos
      have hs : Universal.step d inp₁ c.1 = Universal.step d inp₂ c.1 := by
        rw [step_eq_stepWith, step_eq_stepWith, hsym]
      simp only [stepOut, hs]
  simp only [simulate, hstep_eq t le_rfl]

/-! ### Universal Deterministic and Randomized Program Execution -/

/-- Run deterministic program `p` (`frame (eDesc d) ++ w`) for `t` steps on the universal
machine; returns `some out` iff it halts within `t` steps with binary output `out`. -/
def universalTMRunFor (p : List Bool) (t : ℕ) : Option (List Bool) :=
  let res := simulate (decodeDesc (unframe p)) ((dropFrame p).map eBit) t
  if res.2 then some (res.1.map (· != 0)) else none

/-- Run randomized program `p` (`frame (eDesc d) ++ w`) for `t` steps with coin tape `r`;
the universal simulator receives `encPair encBits encBits (w, r) = frame w ++ r`. -/
def universalRTMRunFor (p : List Bool) (t : ℕ) (r : List Bool) : Option (List Bool) :=
  let res := simulate (decodeDesc (unframe p))
    ((encPair encBits encBits (dropFrame p, r)).map eBit) t
  if res.2 then some (res.1.map (· != 0)) else none

/-- Probability that randomized program `p` halts within `t` steps and outputs `x` over `t`
independent uniform random bits. -/
noncomputable def universalRTMProb (p : List Bool) (t : ℕ) (x : List Bool) : ℝ :=
  ((BitString.uniformList t).map (fun r => universalRTMRunFor p t r) (some x)).toReal

theorem universalRTMProb_eq (p : List Bool) (t : ℕ) (x : List Bool) :
    universalRTMProb p t x =
      ((BitString.uniformList t).map (fun r => universalRTMRunFor p t r) (some x)).toReal := by
  rfl

/-- Because `frame w` has length `≥ 1`, `universalRTMRunFor p t r` depends only on `r.take t`. -/
theorem universalRTMRunFor_eq_take (p : List Bool) (t : ℕ) (r : List Bool) :
    universalRTMRunFor p t r = universalRTMRunFor p t (r.take t) := by
  unfold universalRTMRunFor
  have htake : ((encPair encBits encBits (dropFrame p, r)).map eBit).take (t + 1) =
      ((encPair encBits encBits (dropFrame p, r.take t)).map eBit).take (t + 1) := by
    rw [← List.map_take, ← List.map_take]
    congr 1
    simp only [encPair_apply, encBits_apply, List.take_append]
    have hfl : 1 ≤ (frame (dropFrame p)).length := by rw [length_frame]; omega
    have hsub : t + 1 - (frame (dropFrame p)).length ≤ t := by omega
    rw [List.take_take, Nat.min_eq_left hsub]
  rw [simulate_eq_of_take_eq _ htake]

/-- Characterization of `universalTMRunFor p t = some x` via `Universal.simulate`. -/
theorem universalTMRunFor_eq_some_iff (p x : List Bool) (t : ℕ) :
    universalTMRunFor p t = some x ↔
      (simulate (decodeDesc (unframe p)) ((dropFrame p).map eBit) t).2 = true ∧
      (simulate (decodeDesc (unframe p)) ((dropFrame p).map eBit) t).1.map (· != 0) = x := by
  unfold universalTMRunFor
  dsimp only
  split_ifs with h2
  · simp only [Option.some.injEq, h2, true_and]
  · simp only [reduceCtorEq, h2, false_and]

/-- Monotonicity of deterministic halting execution in the step budget. -/
theorem universalTMRunFor_mono {p x : List Bool} {t t' : ℕ} (hle : t ≤ t')
    (h : universalTMRunFor p t = some x) : universalTMRunFor p t' = some x := by
  rw [universalTMRunFor_eq_some_iff] at h ⊢
  rw [simulate_eq_of_halted hle h.1]
  exact h

/-- Characterization of `universalRTMRunFor p t r = some x` via `Universal.simulate`. -/
theorem universalRTMRunFor_eq_some_iff (p x r : List Bool) (t : ℕ) :
    universalRTMRunFor p t r = some x ↔
      (simulate (decodeDesc (unframe p))
        ((encPair encBits encBits (dropFrame p, r)).map eBit) t).2 = true ∧
      (simulate (decodeDesc (unframe p))
        ((encPair encBits encBits (dropFrame p, r)).map eBit) t).1.map (· != 0) = x := by
  unfold universalRTMRunFor
  dsimp only
  split_ifs with h2
  · simp only [Option.some.injEq, h2, true_and]
  · simp only [reduceCtorEq, h2, false_and]

/-- Monotonicity of halting execution: if `p` halts with `x` in `t` steps on `r.take t`, then
it halts with `x` in any `t' ≥ t` steps on `r`. -/
theorem universalRTMRunFor_mono {p x : List Bool} {t t' : ℕ} (hle : t ≤ t') {r : List Bool}
    (h : universalRTMRunFor p t (r.take t) = some x) :
    universalRTMRunFor p t' r = some x := by
  rw [← universalRTMRunFor_eq_take] at h
  unfold universalRTMRunFor at h ⊢
  dsimp only at h ⊢
  split_ifs at h with h2
  · rw [simulate_eq_of_halted hle h2, ite_eq_left h2]
    exact h

/-- Monotonicity of `universalRTMProb` in the time bound `t`. -/
theorem universalRTMProb_mono (p x : List Bool) {t t' : ℕ} (hle : t ≤ t') :
    universalRTMProb p t x ≤ universalRTMProb p t' x := by
  unfold universalRTMProb
  have h1 : ((BitString.uniformList t).map (fun r => universalRTMRunFor p t r)) (some x) =
      ((BitString.uniformList t').map (fun r => universalRTMRunFor p t (r.take t))) (some x) := by
    rw [← BitString.uniformList_take hle, PMF.map_comp]
    rfl
  rw [h1]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum (fun r => ?_)
  split_ifs with hA hB
  · exact le_rfl
  · exact absurd (universalRTMRunFor_mono hle hA.symm).symm hB
  · exact bot_le
  · exact le_rfl

theorem universalRTMProb_nonneg (p : List Bool) (t : ℕ) (x : List Bool) :
    0 ≤ universalRTMProb p t x := ENNReal.toReal_nonneg

theorem universalRTMProb_le_one (p : List Bool) (t : ℕ) (x : List Bool) :
    universalRTMProb p t x ≤ 1 := by
  unfold universalRTMProb
  have hle : ((BitString.uniformList t).map (fun r => universalRTMRunFor p t r) (some x)) ≤ 1 :=
    PMF.coe_le_one _ _
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hle)

/-- Summing `universalRTMProb p t y` over any finite set of strings is at most `1`. -/
theorem sum_universalRTMProb_le_one (p : List Bool) (t : ℕ) (S : Finset (List Bool)) :
    ∑ y ∈ S, universalRTMProb p t y ≤ 1 := by
  let μ := (BitString.uniformList t).map (fun r => universalRTMRunFor p t r)
  have hsum : ∑ y ∈ S, μ (some y) ≤ 1 := by
    have hinj : Function.Injective (some : List Bool → Option (List Bool)) :=
      Option.some_injective _
    rw [← Finset.sum_image (f := fun o => μ o) (fun a _ b _ h => hinj h)]
    calc ∑ o ∈ S.image some, μ o
        ≤ ∑' o, μ o := sum_le_tsum _
      _ = 1 := μ.tsum_coe
  have htoReal : ∑ y ∈ S, (μ (some y)).toReal = (∑ y ∈ S, μ (some y)).toReal :=
    (ENNReal.toReal_sum fun y _ => PMF.apply_ne_top μ (some y)).symm
  unfold universalRTMProb
  change ∑ y ∈ S, (μ (some y)).toReal ≤ 1
  rw [htoReal]
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hsum)

/-- Any string output by `universalTMRunFor p t` has length at most `t`. -/
theorem length_le_of_universalTMRunFor_eq_some {p x : List Bool} {t : ℕ}
    (h : universalTMRunFor p t = some x) : x.length ≤ t := by
  unfold universalTMRunFor at h
  dsimp only at h
  split_ifs at h with h2
  cases h
  simpa only [List.length_map] using length_simulate_le _ _ t

/-- Any string output by `universalRTMRunFor p t r` has length at most `t`. -/
theorem length_le_of_universalRTMRunFor_eq_some {p x r : List Bool} {t : ℕ}
    (h : universalRTMRunFor p t r = some x) : x.length ≤ t := by
  unfold universalRTMRunFor at h
  dsimp only at h
  split_ifs at h with h2
  cases h
  simpa only [List.length_map] using length_simulate_le _ _ t

/-- Any string with positive `universalRTMProb p t x` has length at most `t`. -/
theorem length_le_of_universalRTMProb_pos {p x : List Bool} {t : ℕ}
    (h : 0 < universalRTMProb p t x) : x.length ≤ t := by
  unfold universalRTMProb at h
  have hne : ((BitString.uniformList t).map (fun r => universalRTMRunFor p t r)) (some x) ≠ 0 := by
    intro h0; simp [h0] at h
  have hmem :
      some x ∈ ((BitString.uniformList t).map (fun r => universalRTMRunFor p t r)).support :=
    (PMF.mem_support_iff _ _).mpr hne
  obtain ⟨r, _, hr⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
  exact length_le_of_universalRTMRunFor_eq_some hr

/-- At step `0`, no program has halted. -/
theorem universalRTMProb_zero (p x : List Bool) : universalRTMProb p 0 x = 0 := by
  have hnone : ∀ r, universalRTMRunFor p 0 r = none := fun r => by
    simp [universalRTMRunFor, simulate, init]
  simp [universalRTMProb, hnone]

/-- `Universal.eBit` decoded by `(· != 0)` recovers the original bit. -/
theorem map_ne_zero_map_eBit (w : List Bool) : (w.map eBit).map (· != 0) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.map_cons, List.map_cons, ih]
    cases b <;> rfl

/-- Universal deterministic execution of a described `MultiTapeTM`. -/
theorem universalTMRunFor_desc {k : ℕ} {State : Type} [Fintype State]
    (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State) (w : List Bool) (t : ℕ) :
    universalTMRunFor (frame (eDesc (desc eS eBit tm)) ++ w) t =
      if (tm.runFrom (tm.initCfg w) t).state.isNone then
        some (tm.runFrom (tm.initCfg w) t).output
      else none := by
  simp only [universalTMRunFor, unframe_frame_append, dropFrame_frame_append, decodeDesc_eDesc,
    simulate_desc, map_ne_zero_map_eBit]

/-- Universal randomized execution of a described `MultiTapeTM` receiving `frame w ++ r`. -/
theorem universalRTMRunFor_desc {k : ℕ} {State : Type} [Fintype State]
    (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State) (w r : List Bool) (t : ℕ) :
    universalRTMRunFor (frame (eDesc (desc eS eBit tm)) ++ w) t r =
      if (tm.runFrom (tm.initCfg (frame w ++ r)) t).state.isNone then
        some (tm.runFrom (tm.initCfg (frame w ++ r)) t).output
      else none := by
  simp only [universalRTMRunFor, unframe_frame_append, dropFrame_frame_append, decodeDesc_eDesc,
    encPair_apply, encBits_apply, simulate_desc, map_ne_zero_map_eBit]

/-- Exact probability preservation: running `frame (ptmToFramedCode M) ++ w` for
`3 * |w| + 4 + T` steps on the universal RTM reproduces `M.runClosed T w` exactly whenever `M`
halts on all supported runs within `T` steps. -/
theorem universalRTMProb_ptmToFramed {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (w x : List Bool) (T : ℕ)
    (hhalt : ∀ final ∈ (ProbComp.eval
      (M.runClosedConfigFrom T (M.initialConfig w))).support, final.tapes.state = none) :
    universalRTMProb (frame (ptmToFramedCode M) ++ w) (3 * w.length + 4 + T) x =
      (ProbComp.eval (M.runClosed T w) x).toReal := by
  let t := 3 * w.length + 4 + T
  have hrun : ∀ r : List Bool, r.length = t →
      universalRTMRunFor (frame (ptmToFramedCode M) ++ w) t r =
        some (M.runClosedCoins (r.take T) w) := by
    intro r hr
    rw [ptmToFramedCode_eq_eDesc]
    simp only [universalRTMRunFor, unframe_frame_append, dropFrame_frame_append, decodeDesc_eDesc,
      encPair_apply, encBits_apply, simulate_ptmToFramedDesc, map_ne_zero_map_eBit]
    have hTle : T ≤ r.length := by omega
    obtain ⟨hout, hst⟩ := runFrom_ptmToFramedTM M w r hTle
    have hptm_halt : (M.runClosedConfigFromCoins (r.take T) (M.initialConfig w)).tapes.state =
        none := by
      have hmem := M.runClosedConfigFromCoins_mem_support (r.take T) (M.initialConfig w)
      rw [List.length_take, Nat.min_eq_left hTle] at hmem
      exact hhalt _ hmem
    rw [show t = 3 * w.length + 4 + T from rfl, hst, hptm_halt, Option.isNone_none, hout]
    rfl
  unfold universalRTMProb
  have hmap_eq : (BitString.uniformList t).map
      (fun r => universalRTMRunFor (frame (ptmToFramedCode M) ++ w) t r) =
      (BitString.uniformList t).map (fun r => some (M.runClosedCoins (r.take T) w)) := by
    ext y
    simp only [PMF.map_apply]
    refine tsum_congr fun r => ?_
    by_cases hr : r ∈ (BitString.uniformList t).support
    · rw [hrun r (BitString.length_of_mem_support_uniformList hr)]
    · have h0 : BitString.uniformList t r = 0 := not_not.mp ((PMF.mem_support_iff _ _).not.mp hr)
      simp [h0]
  rw [hmap_eq]
  have htake_eq : (BitString.uniformList t).map (fun r => some (M.runClosedCoins (r.take T) w)) =
      ((BitString.uniformList T).map (fun c => M.runClosedCoins c w)).map some := by
    rw [← BitString.uniformList_take (show T ≤ t by omega), PMF.map_comp, PMF.map_comp]
    rfl
  rw [htake_eq, ← M.eval_runClosed_eq_map_coins T w]
  congr 1
  rw [PMF.map_apply]
  rw [tsum_eq_single x]
  · simp
  · intro y hy
    simp [Ne.symm hy]

/-! ### Definition 7: `rKt_δ`, `rKt`, and `Kt` Complexity -/

/-- Cost `|p| + ⌈log₂ t⌉` of a program `p` with step budget `t`. -/
@[expose] def rKtCost (p : List Bool) (t : ℕ) : ℕ := p.length + Nat.clog 2 t

/-- Formula for `rKtCost p t` as description length plus `⌈log₂ t⌉`. -/
theorem rKtCost_eq_add_clog (p : List Bool) (t : ℕ) :
    rKtCost p t = p.length + Nat.clog 2 t := rfl

/-- Program length is bounded by `rKtCost p t`. -/
theorem length_le_of_rKtCost_le {p : List Bool} {t k : ℕ} (h : rKtCost p t ≤ k) :
    p.length ≤ k := by
  unfold rKtCost at h; omega

/-- Log step budget is bounded by `rKtCost p t`. -/
theorem clog_le_of_rKtCost_le {p : List Bool} {t k : ℕ} (h : rKtCost p t ≤ k) :
    Nat.clog 2 t ≤ k := by
  unfold rKtCost at h; omega

/-- Valid `rKt_δ` representation of `x`: program `p` outputs `x` within `t` steps w.p. `≥ δ`. -/
@[expose] def IsRKtReprWith (δ : ℝ) (x p : List Bool) (t : ℕ) : Prop :=
  δ ≤ universalRTMProb p t x

/-- Characterization of `IsRKtReprWith`. -/
theorem isRKtReprWith_iff {δ : ℝ} {x p : List Bool} {t : ℕ} :
    IsRKtReprWith δ x p t ↔ δ ≤ universalRTMProb p t x := Iff.rfl

/-- Valid `rKt` representation of `x` (`δ = 2 / 3`). -/
@[expose] def IsRKtRepr (x p : List Bool) (t : ℕ) : Prop :=
  IsRKtReprWith (2 / 3) x p t

/-- Characterization of `IsRKtRepr`. -/
theorem isRKtRepr_iff {x p : List Bool} {t : ℕ} :
    IsRKtRepr x p t ↔ (2 / 3 : ℝ) ≤ universalRTMProb p t x := Iff.rfl

/-- Valid deterministic `Kt` representation of `x`. -/
@[expose] def IsKtRepr (x p : List Bool) (t : ℕ) : Prop :=
  universalTMRunFor p t = some x

/-- Characterization of `IsKtRepr`. -/
theorem isKtRepr_iff {x p : List Bool} {t : ℕ} :
    IsKtRepr x p t ↔ universalTMRunFor p t = some x := Iff.rfl

/-- Definition 7: randomized time-bounded Kolmogorov complexity `rKt_δ(x)`. -/
noncomputable def erKtWith (δ : ℝ) (x : List Bool) : ℕ :=
  sInf { k : ℕ | ∃ p t, rKtCost p t = k ∧ IsRKtReprWith δ x p t }

/-- Definition 7: randomized time-bounded Kolmogorov complexity `rKt(x) = rKt_{2/3}(x)`. -/
noncomputable def rKt (x : List Bool) : ℕ := erKtWith (2 / 3) x

/-- Definition 7: deterministic Levin time-bounded Kolmogorov complexity `Kt(x)`. -/
noncomputable def kt (x : List Bool) : ℕ :=
  sInf { k : ℕ | ∃ p t, rKtCost p t = k ∧ IsKtRepr x p t }

/-- Trivial 0-work-tape machine that copies its input word `w` to output in `|w| + 1` steps. -/
private def echoTM : MultiTapeTM 0 Bool Unit :=
  MultiTapeTM.ofTr () fun _ inp _ =>
    match inp with
    | some b => { inputTape := 1, workTapes := Fin.elim0, output := some b, state := some () }
    | none => { inputTape := 0, workTapes := Fin.elim0, output := none, state := none }

private theorem runFrom_echoTM (w : List Bool) :
    (echoTM.runFrom (echoTM.initCfg w) (w.length + 1)).output = w ∧
    (echoTM.runFrom (echoTM.initCfg w) (w.length + 1)).state = none := by
  have hgen : ∀ (i : ℕ) (hi : i ≤ w.length),
      echoTM.runFrom (echoTM.initCfg w) i =
        { state := some ()
          inputPos := ⟨i + 1, by omega⟩
          workTapes := fun j => Fin.elim0 j
          workTapePos := fun j => Fin.elim0 j
          output := w.take i } := by
    intro i hi
    induction i with
    | zero =>
      change Cfg.init echoTM.q₀ w = _
      dsimp only [Cfg.init]
      congr 1
      · funext j; exact Fin.elim0 j
      · funext j; exact Fin.elim0 j
    | succ i ih =>
      rw [MultiTapeTM.runFrom_add, ih (by omega), MultiTapeTM.runFrom_one]
      have hsym : Cfg.inputSymbol
          { state := some ()
            inputPos := ⟨i + 1, by omega⟩
            workTapes := fun j => Fin.elim0 j
            workTapePos := fun j => Fin.elim0 j
            output := w.take i : Cfg 0 Bool Unit w } = some w[i] :=
        inputSymbolInner i (by dsimp; omega) (by omega)
      rw [MultiTapeTM.step_of_state rfl, echoTM, MultiTapeTM.tr_ofTr, hsym]
      dsimp only [Action.apply]
      congr 1
      · apply Fin.ext
        change (moveInputPos (⟨i + 1, by omega⟩ : Fin (w.length + 2)) .pos).val = i + 1 + 1
        rw [moveInputPos_pos_of_ne_right _ (by dsimp only; omega)]
      · funext j; exact Fin.elim0 j
      · funext j; exact Fin.elim0 j
      · rw [Option.toList_some, List.take_succ_eq_append_getElem (by omega : i < w.length)]
  rw [MultiTapeTM.runFrom_add, hgen w.length le_rfl, MultiTapeTM.runFrom_one]
  have hsym : Cfg.inputSymbol
      { state := some ()
        inputPos := ⟨w.length + 1, by omega⟩
        workTapes := fun j => Fin.elim0 j
        workTapePos := fun j => Fin.elim0 j
        output := w.take w.length : Cfg 0 Bool Unit w } = none :=
    inputSymbol_eq_none_of_boundary (.inr rfl)
  rw [MultiTapeTM.step_of_state rfl, echoTM, MultiTapeTM.tr_ofTr, hsym]
  simp [Action.apply]

/-- Canonical deterministic program code of `echoTM`. -/
noncomputable def echoCode : List Bool :=
  eDesc (desc ⟨fun _ => 0, fun _ _ _ => rfl⟩ eBit echoTM)

/-- Canonical randomized program code of `ptmToFramedTM (ofDeterministic echoTM)`. -/
noncomputable def echoRCode : List Bool :=
  ptmToFramedCode (MultiTapePTM.ofDeterministic echoTM)

theorem exists_isKtRepr (x : List Bool) :
    IsKtRepr x (frame echoCode ++ x) (x.length + 1) := by
  unfold IsKtRepr echoCode
  rw [universalTMRunFor_desc]
  obtain ⟨hout, hst⟩ := runFrom_echoTM x
  rw [hst, Option.isNone_none, hout]
  rfl

theorem exists_isRKtReprWith {δ : ℝ} (hδ : δ ≤ 1) (x : List Bool) :
    IsRKtReprWith δ x (frame echoRCode ++ x) (4 * x.length + 5) := by
  unfold IsRKtReprWith echoRCode
  have hhalt : ∀ final ∈ (ProbComp.eval
      ((MultiTapePTM.ofDeterministic echoTM).runClosedConfigFrom (x.length + 1)
        ((MultiTapePTM.ofDeterministic echoTM).initialConfig x))).support,
      final.tapes.state = none := by
    intro final hfinal
    rw [MultiTapePTM.eval_runClosedConfigFrom_ofDeterministic, PMF.mem_support_pure_iff] at hfinal
    rw [hfinal]
    exact (runFrom_echoTM x).2
  have hprob := universalRTMProb_ptmToFramed (MultiTapePTM.ofDeterministic echoTM) x x
    (x.length + 1) hhalt
  rw [show 3 * x.length + 4 + (x.length + 1) = 4 * x.length + 5 by omega] at hprob
  rw [hprob, MultiTapePTM.eval_runClosed_ofDeterministic, (runFrom_echoTM x).1]
  simpa using hδ

theorem exists_isRKtRepr (x : List Bool) :
    IsRKtRepr x (frame echoRCode ++ x) (4 * x.length + 5) :=
  exists_isRKtReprWith (by norm_num) x

theorem erKtWith_le_of_isRKtReprWith {δ : ℝ} {x p : List Bool} {t : ℕ}
    (h : IsRKtReprWith δ x p t) : erKtWith δ x ≤ rKtCost p t :=
  Nat.sInf_le ⟨p, t, rfl, h⟩

theorem rKt_le_of_isRKtRepr {x p : List Bool} {t : ℕ} (h : IsRKtRepr x p t) :
    rKt x ≤ rKtCost p t :=
  erKtWith_le_of_isRKtReprWith h

theorem kt_le_of_isKtRepr {x p : List Bool} {t : ℕ} (h : IsKtRepr x p t) :
    kt x ≤ rKtCost p t :=
  Nat.sInf_le ⟨p, t, rfl, h⟩

theorem erKtWith_spec {δ : ℝ} (hδ : δ ≤ 1) (x : List Bool) :
    ∃ p t, rKtCost p t = erKtWith δ x ∧ IsRKtReprWith δ x p t := by
  have hne : { k : ℕ | ∃ p t, rKtCost p t = k ∧ IsRKtReprWith δ x p t }.Nonempty :=
    ⟨_, _, _, rfl, exists_isRKtReprWith hδ x⟩
  exact Nat.sInf_mem hne

theorem rKt_spec (x : List Bool) :
    ∃ p t, rKtCost p t = rKt x ∧ IsRKtRepr x p t :=
  erKtWith_spec (by norm_num) x

theorem kt_spec (x : List Bool) :
    ∃ p t, rKtCost p t = kt x ∧ IsKtRepr x p t := by
  have hne : { k : ℕ | ∃ p t, rKtCost p t = k ∧ IsKtRepr x p t }.Nonempty :=
    ⟨_, _, _, rfl, exists_isKtRepr x⟩
  exact Nat.sInf_mem hne

theorem erKtWith_antitone {δ₁ δ₂ : ℝ} (h12 : δ₁ ≤ δ₂) (h2 : δ₂ ≤ 1) (x : List Bool) :
    erKtWith δ₁ x ≤ erKtWith δ₂ x := by
  obtain ⟨p, t, hcost, hrepr⟩ := erKtWith_spec h2 x
  rw [← hcost]
  exact erKtWith_le_of_isRKtReprWith (h12.trans hrepr)

/-- Printing `x` takes at least `|x|` steps, so `⌈log₂ |x|⌉ ≤ rKt(x)`. -/
theorem clog_length_le_rKt (x : List Bool) : Nat.clog 2 x.length ≤ rKt x := by
  obtain ⟨p, t, hcost, hrepr⟩ := rKt_spec x
  have hpos : 0 < universalRTMProb p t x := lt_of_lt_of_le (by norm_num) hrepr
  have hlen := length_le_of_universalRTMProb_pos hpos
  have hclog := Nat.clog_mono_right 2 hlen
  unfold rKtCost at hcost
  omega

/-- Printing `x` deterministically takes at least `|x|` steps, so `⌈log₂ |x|⌉ ≤ Kt(x)`. -/
theorem clog_length_le_kt (x : List Bool) : Nat.clog 2 x.length ≤ kt x := by
  obtain ⟨p, t, hcost, hrepr⟩ := kt_spec x
  have hlen := length_le_of_universalTMRunFor_eq_some hrepr
  have hclog := Nat.clog_mono_right 2 hlen
  unfold rKtCost at hcost
  omega

/-- Universal linear upper bound on `rKt(x)`: `rKt(x) ≤ γ * (|x| + 1)`. -/
theorem exists_linear_bound_rKt : ∃ γ : ℕ, 1 ≤ γ ∧ ∀ x : List Bool, rKt x ≤ γ * (x.length + 1) := by
  refine ⟨2 * echoRCode.length + 10, by omega, fun x => ?_⟩
  have h1 := rKt_le_of_isRKtRepr (exists_isRKtRepr x)
  unfold rKtCost at h1
  rw [List.length_append, length_frame] at h1
  have hclog : Nat.clog 2 (4 * x.length + 5) ≤ 4 * x.length + 5 :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  nlinarith

/-- Universal linear upper bound on `Kt(x)`: `Kt(x) ≤ γ * (|x| + 1)`. -/
theorem exists_linear_bound_kt : ∃ γ : ℕ, 1 ≤ γ ∧ ∀ x : List Bool, kt x ≤ γ * (x.length + 1) := by
  refine ⟨2 * echoCode.length + 10, by omega, fun x => ?_⟩
  have h1 := kt_le_of_isKtRepr (exists_isKtRepr x)
  unfold rKtCost at h1
  rw [List.length_append, length_frame] at h1
  have hclog : Nat.clog 2 (x.length + 1) ≤ x.length + 1 :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  nlinarith

/-- For any distribution `μ : PMF α` and `δ > 0`, any finite set of elements with weight `≥ δ`
has cardinality at most `1 / δ`. -/
theorem card_heavy_pmf_le {α : Type*} (μ : PMF α) {δ : ℝ} (hδ : 0 < δ)
    (S : Finset α) (hS : ∀ y ∈ S, δ ≤ (μ y).toReal) : (S.card : ℝ) ≤ 1 / δ := by
  have hsum_le : ∑ y ∈ S, (μ y).toReal ≤ 1 := by
    rw [← ENNReal.toReal_sum fun y _ => PMF.apply_ne_top μ y]
    refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_
    calc ∑ y ∈ S, μ y ≤ ∑' y, μ y := sum_le_tsum _
      _ = 1 := μ.tsum_coe
      _ = ENNReal.ofReal 1 := by simp
  have hlow : (S.card : ℝ) * δ ≤ ∑ y ∈ S, (μ y).toReal := by
    calc (S.card : ℝ) * δ = ∑ _y ∈ S, δ := by simp
      _ ≤ ∑ y ∈ S, (μ y).toReal := Finset.sum_le_sum hS
  rw [le_div_iff₀ hδ]
  linarith

/-! ### Universal Time-Bounded Sampler `U(1^m)` (Claims 19 and 20) -/

/-- Prefix-code word decoder: drops leading `false` bits and the first `true` bit. Maps
`{0, 1}^{m + 1}` onto `{0, 1}^{≤ m}` with every word `p` of length `≤ m` having at least one
preimage (`0^{m - |p|} ++ 1 :: p`). -/
def decodePrefixWord : List Bool → List Bool
  | [] => []
  | true :: rest => rest
  | false :: rest => decodePrefixWord rest

theorem decodePrefixWord_replicate_false (k : ℕ) (p : List Bool) :
    decodePrefixWord (List.replicate k false ++ true :: p) = p := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, decodePrefixWord] using ih

theorem length_decodePrefixWord_le (s : List Bool) :
    (decodePrefixWord s).length ≤ s.length := by
  induction s with
  | nil => simp [decodePrefixWord]
  | cons b s ih =>
    cases b <;> simp only [decodePrefixWord, List.length_cons] <;> omega

/-- Transducer implementing `decodePrefixWord` in linear time and space. -/
private def decodePrefixWordT : Transducer Bool Bool where
  q₀ := false
  step
    | false, false => (false, [])
    | false, true => (true, [])
    | true, b => (true, [b])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private theorem decodePrefixWordT_run_true (s : List Bool) :
    decodePrefixWordT.run true s = s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [Transducer.run_cons]
    exact congrArg (b :: ·) ih

private theorem decodePrefixWordT_run_false (s : List Bool) :
    decodePrefixWordT.run false s = decodePrefixWord s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [Transducer.run_cons]
    cases b
    · change decodePrefixWordT.run false s = decodePrefixWord s
      exact ih
    · change decodePrefixWordT.run true s = s
      exact decodePrefixWordT_run_true s

theorem computableInPolyTime_decodePrefixWord :
    ComputableInPolyTime decodePrefixWord encBits encBits :=
  (ComputableInDegree.of_transducer decodePrefixWordT fun s =>
    (decodePrefixWordT_run_false s).symm).computableInPolyTime

theorem computableInPolyTime_unframe : ComputableInPolyTime unframe encBits encBits :=
  (ComputableInDegree.of_transducer (Internal.FrameMachines.readFrameT true) fun s =>
    (Internal.FrameMachines.readFrameT_run_true s).symm).computableInPolyTime

theorem computableInPolyTime_dropFrame : ComputableInPolyTime dropFrame encBits encBits :=
  (ComputableInDegree.of_transducer (Internal.FrameMachines.readFrameT false) fun s =>
    (Internal.FrameMachines.readFrameT_run_false s).symm).computableInPolyTime

theorem computableInPolyTime_frame : ComputableInPolyTime frame encBits encBits :=
  (ComputableInDegree.of_transducer Encodings.frameT fun s =>
    (Encodings.frameT_run s).symm).computableInPolyTime

/-- Deterministic core of `U(1^m)` given step count `N` (equal to `2 ^ m`) and coin tape `coins`:
decodes `p = decodePrefixWord (coins.take (m + 1))`, takes `r = (coins.drop (m + 1)).take N`,
simulates `p` for `N` steps, and returns the output tape decoded to bits. -/
def universalSamplerStep (m N : ℕ) (coins : List Bool) : List Bool :=
  let p := decodePrefixWord (coins.take (m + 1))
  let r := (coins.drop (m + 1)).take N
  (simulate (decodeDesc (unframe p))
    ((encPair encBits encBits (dropFrame p, r)).map eBit) N).1.map (· != 0)

/-- The universal time-bounded sampler `U(1^m)` as a fair-coin `ProbComp (List Bool)`. -/
noncomputable def universalSampler (m : ℕ) : ProbComp (List Bool) :=
  (fun coins => universalSamplerStep m (2 ^ m) coins) <$> BitString.sampleList (m + 1 + 2 ^ m)

/-- Core parameterized sampler taking `(m, N)` in unary, used to certify `ComputesInTimeOn`. -/
private noncomputable def universalSamplerCore (p : ℕ × ℕ) : ProbComp (List Bool) :=
  (fun coins => universalSamplerStep p.1 p.2 coins) <$> BitString.sampleList (p.1 + 1 + p.2)

private theorem computableInPolyTime_universalSamplerStep :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × List Bool => universalSamplerStep q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encBits) encBits := by
  let encP := encPair encUnary encUnary
  let encIn := encPair encP encBits
  have hq1 := ComputableInPolyTime.fst encP encBits
  have hcoins := ComputableInPolyTime.snd encP encBits
  have hm := (ComputableInPolyTime.fst encUnary encUnary).comp hq1
  have hN := (ComputableInPolyTime.snd encUnary encUnary).comp hq1
  have hm1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × List Bool => q.1.1 + 1) encIn encUnary :=
    ComputableInPolyTime.unary_add.comp (hm.prod (ComputableInPolyTime.const 1))
  have hp : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool => decodePrefixWord (q.2.take (q.1.1 + 1))) encIn encBits :=
    computableInPolyTime_decodePrefixWord.comp
      (ComputableInPolyTime.bitsTakeWithInput hcoins hm1)
  have hr : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool => (q.2.drop (q.1.1 + 1)).take q.1.2) encIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hcoins hm1) hN
  have hd : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool =>
        decodeDesc (unframe (decodePrefixWord (q.2.take (q.1.1 + 1))))) encIn eDesc :=
    computableInPolyTime_decodeDesc.comp (computableInPolyTime_unframe.comp hp)
  have hdrop : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool =>
        dropFrame (decodePrefixWord (q.2.take (q.1.1 + 1)))) encIn encBits :=
    computableInPolyTime_dropFrame.comp hp
  have hinp_bits : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool =>
        encPair encBits encBits
          (dropFrame (decodePrefixWord (q.2.take (q.1.1 + 1))),
            (q.2.drop (q.1.1 + 1)).take q.1.2)) encIn encBits :=
    ComputableInPolyTime.encoding_comp (hdrop.prod hr)
  have hinp : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool =>
        (encPair encBits encBits
          (dropFrame (decodePrefixWord (q.2.take (q.1.1 + 1))),
            (q.2.drop (q.1.1 + 1)).take q.1.2)).map eBit) encIn (encList encUnary) :=
    computableInPolyTime_map_eBit.comp hinp_bits
  have hsim := computableInPolyTime_universal.comp (hd.prod (hinp.prod hN))
  have hout := (ComputableInPolyTime.fst (encList encUnary) encBool).comp hsim
  exact (computableInPolyTime_map_ne_zero.comp hout).of_enc_eq fun _ => rfl

/-- **Claim 19**: On every input `1^m` and every choice of randomness, `U(1^m)` halts in time at
most `2^{O(m)}` (explicitly, `ComputesInTimeOn encUnary encBits (fun m => C * 2 ^ (D * m))`). -/
theorem claim_19_universalSampler_time :
    ∃ C D : ℕ, 1 ≤ C ∧ 1 ≤ D ∧
      ComputesInTimeOn encUnary encBits (fun m => C * 2 ^ (D * m)) universalSampler := by
  have hcount : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + 1 + p.2)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.fst encUnary encUnary).prod (ComputableInPolyTime.const 1))).prod
        (ComputableInPolyTime.snd encUnary encUnary))
  have hppt : IsPPTOn (encPair encUnary encUnary) encBits universalSamplerCore :=
    IsPPTOn.of_seeded hcount computableInPolyTime_universalSamplerStep
  obtain ⟨t_core, hpoly, hcomp_core⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hppt
  obtain ⟨c₁, d₁, ht_core⟩ := hpoly.exists_le
  have hpadO : ComputableInO (fun m : ℕ => (m, 2 ^ m)) encUnary (encPair encUnary encUnary)
      (fun m => (m + 1) * 2 ^ m) (fun m => 2 ^ m) := by
    have h1 : ComputableInO (fun m : ℕ => m) encUnary encUnary
        (fun m => (m + 1) * 2 ^ m) (fun m => 2 ^ m) :=
      (ComputableInDegree.id' (enc := encUnary)).inO_one.mono_le
        (fun m => by
          have : m < 2 ^ m := Nat.lt_two_pow_self
          have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          simp only [encUnary_apply, List.length_replicate]; nlinarith)
        (fun m => by
          have : m < 2 ^ m := Nat.lt_two_pow_self
          simp only [encUnary_apply, List.length_replicate]; omega)
    exact (h1.prod ComputableInO.unary_two_pow).mono 2
      (fun m => by omega) (fun m => by omega)
  obtain ⟨k_pad, hpad, -⟩ := hpadO
  have hcomp := hcomp_core.preprocess hpad
  let D : ℕ := max 1 (2 * (d₁ + 1))
  let C : ℕ := 4 * k_pad + c₁ * 4 ^ d₁ + 10
  refine ⟨C, D, by dsimp only [C]; omega, by dsimp only [D]; omega, ?_⟩
  refine (hcomp.congr fun m => rfl).mono fun m => ?_
  have hm_lt : m < 2 ^ m := Nat.lt_two_pow_self
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hpad_t : k_pad * ((m + 1) * 2 ^ m + 1) ≤ 2 * k_pad * (2 ^ m) ^ 2 := by
    have hle : (m + 1) * 2 ^ m + 1 ≤ 2 * (2 ^ m) ^ 2 := by
      rw [sq]; nlinarith
    have := Nat.mul_le_mul_left k_pad hle
    linarith
  have hlen_pair : (encPair encUnary encUnary (m, 2 ^ m)).length + 1 ≤ 4 * 2 ^ m := by
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega
  have hcore_t : t_core (m, 2 ^ m) ≤ c₁ * 4 ^ d₁ * (2 ^ m) ^ d₁ := by
    have h1 := ht_core (m, 2 ^ m)
    have h2 := Nat.pow_le_pow_left hlen_pair d₁
    rw [mul_pow] at h2
    calc t_core (m, 2 ^ m) ≤ c₁ * ((encPair encUnary encUnary (m, 2 ^ m)).length + 1) ^ d₁ := h1
      _ ≤ c₁ * (4 ^ d₁ * (2 ^ m) ^ d₁) := Nat.mul_le_mul_left c₁ h2
      _ = c₁ * 4 ^ d₁ * (2 ^ m) ^ d₁ := by ring
  have hpow2 : (2 ^ m) ^ 2 ≤ 2 ^ (D * m) := by
    rw [← pow_mul, mul_comm m 2]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right m (by dsimp only [D]; omega))
  have hpowd : (2 ^ m) ^ d₁ ≤ 2 ^ (D * m) := by
    rw [← pow_mul, mul_comm m d₁]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right m (by dsimp only [D]; omega))
  have h2Dm : 1 ≤ 2 ^ (D * m) := Nat.one_le_two_pow
  have h1 : 2 * (k_pad * ((m + 1) * 2 ^ m + 1)) ≤ 4 * k_pad * 2 ^ (D * m) := by
    calc 2 * (k_pad * ((m + 1) * 2 ^ m + 1))
        ≤ 2 * (2 * k_pad * (2 ^ m) ^ 2) := Nat.mul_le_mul_left 2 hpad_t
      _ = 4 * k_pad * (2 ^ m) ^ 2 := by ring
      _ ≤ 4 * k_pad * 2 ^ (D * m) := Nat.mul_le_mul_left (4 * k_pad) hpow2
  have h2 : t_core (m, 2 ^ m) ≤ c₁ * 4 ^ d₁ * 2 ^ (D * m) :=
    hcore_t.trans (Nat.mul_le_mul_left (c₁ * 4 ^ d₁) hpowd)
  dsimp only [C]
  nlinarith

/-- Exact probability formula for `universalSampler`. -/
theorem eval_universalSampler (m : ℕ) :
    ProbComp.eval (universalSampler m) =
      (BitString.uniformList (m + 1 + 2 ^ m)).map (universalSamplerStep m (2 ^ m)) := by
  rw [universalSampler, ProbComp.eval_map, BitString.eval_sampleList]

/-- Generalized **Claim 20** for any success threshold `δ ∈ [0, 1]`: if `rKt_δ(x) ≤ k`, then
`U(1^k)` outputs `x` with probability at least `(1 / k) · 2^{-k} · δ`. -/
theorem claim_20_universalSampler_prob_with {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {x : List Bool} {k : ℕ} (hk : erKtWith δ x ≤ k) :
    (1 / (k : ℝ)) * (2 : ℝ) ^ (-(k : ℤ)) * δ ≤
      (ProbComp.eval (universalSampler k) x).toReal := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [ENNReal.toReal_nonneg]
  obtain ⟨p, t, hcost, hrepr⟩ := erKtWith_spec hδ1 x
  have hplen : p.length ≤ k := by unfold rKtCost at hcost; omega
  have htle : t ≤ 2 ^ k := by
    have hclog : Nat.clog 2 t ≤ k := by unfold rKtCost at hcost; omega
    exact (Nat.le_pow_clog (by omega) t).trans (Nat.pow_le_pow_right (by omega) hclog)
  have hprob_2k : δ ≤ universalRTMProb p (2 ^ k) x :=
    hrepr.trans (universalRTMProb_mono p x htle)
  have hsim_eq : ∀ r : List Bool, universalRTMRunFor p (2 ^ k) r = some x →
      (simulate (decodeDesc (unframe p))
        ((encPair encBits encBits (dropFrame p, r)).map eBit) (2 ^ k)).1.map (· != 0) = x := by
    intro r hr
    unfold universalRTMRunFor at hr
    dsimp only at hr
    split_ifs at hr with h2
    exact Option.some.inj hr
  have hbind : ProbComp.eval (universalSampler k) =
      (BitString.uniformList (k + 1)).bind fun s =>
        (BitString.uniformList (2 ^ k)).map fun r =>
          (simulate (decodeDesc (unframe (decodePrefixWord s)))
            ((encPair encBits encBits (dropFrame (decodePrefixWord s), r)).map eBit)
            (2 ^ k)).1.map (· != 0) := by
    rw [eval_universalSampler]
    have h1 : (BitString.uniformList (k + 1 + 2 ^ k)).map (universalSamplerStep k (2 ^ k)) =
        (BitString.uniformList (k + 1 + 2 ^ k)).bind fun coins =>
          PMF.pure (universalSamplerStep k (2 ^ k) coins) := rfl
    rw [h1]
    have h2 : (BitString.uniformList (k + 1 + 2 ^ k)).bind
        (fun coins => PMF.pure (universalSamplerStep k (2 ^ k) coins)) =
        (BitString.uniformList (k + 1 + 2 ^ k)).bind fun coins =>
          PMF.pure (let q := decodePrefixWord (coins.take (k + 1))
            (simulate (decodeDesc (unframe q))
              ((encPair encBits encBits (dropFrame q, (coins.drop (k + 1)).take (2 ^ k))).map eBit)
              (2 ^ k)).1.map (· != 0)) := rfl
    rw [h2, BitString.uniformList_bind_split (k + 1) (2 ^ k) fun s r =>
      PMF.pure (let q := decodePrefixWord s
        (simulate (decodeDesc (unframe q))
          ((encPair encBits encBits (dropFrame q, r.take (2 ^ k))).map eBit)
          (2 ^ k)).1.map (· != 0))]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun s _ => ?_
    ext y
    simp only [PMF.bind_apply, PMF.map_apply, PMF.pure_apply]
    refine tsum_congr fun r => ?_
    by_cases hr : r ∈ (BitString.uniformList (2 ^ k)).support
    · rw [← BitString.length_of_mem_support_uniformList hr, List.take_length]
      split_ifs <;> simp
    · have h0 : BitString.uniformList (2 ^ k) r = 0 :=
        not_not.mp ((PMF.mem_support_iff _ _).not.mp hr)
      simp [h0]
  have hmass_p : ((BitString.uniformList (2 ^ k)).map fun r =>
      (simulate (decodeDesc (unframe p))
        ((encPair encBits encBits (dropFrame p, r)).map eBit) (2 ^ k)).1.map (· != 0)) x ≥
      ((BitString.uniformList (2 ^ k)).map (fun r => universalRTMRunFor p (2 ^ k) r)) (some x) := by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_le_tsum (fun r => ?_)
    split_ifs with hA hB
    · exact le_rfl
    · exact absurd (hsim_eq r hA.symm).symm hB
    · exact bot_le
    · exact le_rfl
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkpos) with rfl | hk2
  · have hshort : ∀ q : List Bool, q.length ≤ 1 → unframe q = [] ∧ dropFrame q = [] := by
      intro q hq
      rcases q with _ | ⟨b, _ | ⟨c, rest⟩⟩
      · exact ⟨rfl, rfl⟩
      · cases b <;> exact ⟨rfl, rfl⟩
      · simp at hq
    obtain ⟨hup, hdp⟩ := hshort p hplen
    have hge_all : ((BitString.uniformList 2).map (fun r => universalRTMRunFor p 2 r)) (some x) ≤
        ProbComp.eval (universalSampler 1) x := by
      rw [hbind, PMF.bind_apply]
      have hconst : ∀ s ∈ (BitString.uniformList 2).support,
          ((BitString.uniformList 2).map fun r =>
            (simulate (decodeDesc (unframe (decodePrefixWord s)))
              ((encPair encBits encBits (dropFrame (decodePrefixWord s), r)).map eBit)
              2).1.map (· != 0)) x =
          ((BitString.uniformList 2).map fun r =>
            (simulate (decodeDesc (unframe p))
              ((encPair encBits encBits (dropFrame p, r)).map eBit) 2).1.map (· != 0)) x := by
        intro s hs
        have hslen := BitString.length_of_mem_support_uniformList hs
        have hlen_dec : (decodePrefixWord s).length ≤ 1 := by
          rcases s with _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩
          · simp at hslen
          · simp at hslen
          · cases b1 <;> cases b2 <;> simp [decodePrefixWord]
          · simp at hslen
        obtain ⟨huq, hdq⟩ := hshort _ hlen_dec
        rw [huq, hdq, hup, hdp]
      calc ((BitString.uniformList 2).map (fun r => universalRTMRunFor p 2 r)) (some x)
          ≤ ((BitString.uniformList 2).map fun r =>
              (simulate (decodeDesc (unframe p))
                ((encPair encBits encBits (dropFrame p, r)).map eBit) 2).1.map (· != 0)) x :=
            hmass_p
        _ = ∑' s, (BitString.uniformList 2 s) *
              ((BitString.uniformList 2).map fun r =>
                (simulate (decodeDesc (unframe p))
                  ((encPair encBits encBits (dropFrame p, r)).map eBit) 2).1.map (· != 0)) x := by
            rw [ENNReal.tsum_mul_right, (BitString.uniformList 2).tsum_coe, one_mul]
        _ = ∑' s, (BitString.uniformList 2 s) *
              ((BitString.uniformList 2).map fun r =>
                (simulate (decodeDesc (unframe (decodePrefixWord s)))
                  ((encPair encBits encBits (dropFrame (decodePrefixWord s), r)).map eBit)
                  2).1.map (· != 0)) x := by
            refine tsum_congr fun s => ?_
            by_cases hs : s ∈ (BitString.uniformList 2).support
            · rw [hconst s hs]
            · have h0 : BitString.uniformList 2 s = 0 :=
                not_not.mp ((PMF.mem_support_iff _ _).not.mp hs)
              simp [h0]
    have hreal : universalRTMProb p 2 x ≤ (ProbComp.eval (universalSampler 1) x).toReal :=
      ENNReal.toReal_mono (PMF.apply_ne_top _ _) hge_all
    have h23 : δ ≤ universalRTMProb p 2 x := by simpa using hprob_2k
    have hbound : (1 / ((1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-(1 : ℤ)) * δ ≤ δ := by
      have : (1 / ((1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-(1 : ℤ)) = 1 / 2 := by norm_num
      rw [this]; linarith
    linarith
  · let s0 : List Bool := List.replicate (k - p.length) false ++ true :: p
    have hs0_len : s0.length = k + 1 := by simp [s0]; omega
    have hs0_dec : decodePrefixWord s0 = p := decodePrefixWord_replicate_false (k - p.length) p
    have hs0_prob : BitString.uniformList (k + 1) s0 = ((2 : ENNReal) ^ (k + 1))⁻¹ := by
      have h := BitString.uniformList_map_apply (id : List Bool → List Bool) (k + 1) s0
      simp only [PMF.map_id, id_eq] at h
      rw [h]
      have hcard :
          (Finset.univ.filter fun r : Fin (k + 1) → Bool => List.ofFn r = s0).card = 1 := by
        have huniq : Finset.univ.filter (fun r : Fin (k + 1) → Bool => List.ofFn r = s0) =
            {fun i : Fin (k + 1) => s0[i.val]'(by omega)} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hr
            funext i
            have := congrArg (fun l => l[i.val]?) hr
            rw [List.getElem?_ofFn, dite_eq_left i.isLt,
              List.getElem?_eq_getElem (by omega : i.val < s0.length)] at this
            exact Option.some.inj this
          · intro hr
            subst hr
            refine List.ext_getElem (by simp [hs0_len]) fun i hi _ => by rw [List.getElem_ofFn]
        rw [huniq, Finset.card_singleton]
      rw [hcard, Nat.cast_one, one_div]
    have hle_enn : ((2 : ENNReal) ^ (k + 1))⁻¹ *
        ((BitString.uniformList (2 ^ k)).map (fun r => universalRTMRunFor p (2 ^ k) r)) (some x) ≤
        ProbComp.eval (universalSampler k) x := by
      rw [hbind, PMF.bind_apply]
      calc ((2 : ENNReal) ^ (k + 1))⁻¹ *
            ((BitString.uniformList (2 ^ k)).map (fun r => universalRTMRunFor p (2 ^ k) r))
              (some x)
          ≤ BitString.uniformList (k + 1) s0 *
              ((BitString.uniformList (2 ^ k)).map fun r =>
                (simulate (decodeDesc (unframe (decodePrefixWord s0)))
                  ((encPair encBits encBits (dropFrame (decodePrefixWord s0), r)).map eBit)
                  (2 ^ k)).1.map (· != 0)) x := by
            rw [hs0_prob, hs0_dec]
            exact mul_le_mul_right hmass_p _
        _ ≤ ∑' s, BitString.uniformList (k + 1) s *
              ((BitString.uniformList (2 ^ k)).map fun r =>
                (simulate (decodeDesc (unframe (decodePrefixWord s)))
                  ((encPair encBits encBits (dropFrame (decodePrefixWord s), r)).map eBit)
                  (2 ^ k)).1.map (· != 0)) x :=
            le_tsum (f := fun s => BitString.uniformList (k + 1) s *
              ((BitString.uniformList (2 ^ k)).map fun r =>
                (simulate (decodeDesc (unframe (decodePrefixWord s)))
                  ((encPair encBits encBits (dropFrame (decodePrefixWord s), r)).map eBit)
                  (2 ^ k)).1.map (· != 0)) x) s0
    have hle_real := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat] at hle_real
    change ((2 : ℝ) ^ (k + 1))⁻¹ * universalRTMProb p (2 ^ k) x ≤ _ at hle_real
    have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hinv : (1 / (k : ℝ)) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by linarith) (by norm_num)]; exact hk_ge
    have hpow_eq : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ) ^ (k + 1))⁻¹ := by
      rw [zpow_neg, zpow_natCast, pow_succ, mul_inv, one_div, mul_comm]
    calc (1 / (k : ℝ)) * (2 : ℝ) ^ (-(k : ℤ)) * δ
        ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) * δ := by
          gcongr
      _ = ((2 : ℝ) ^ (k + 1))⁻¹ * δ := by rw [hpow_eq]
      _ ≤ ((2 : ℝ) ^ (k + 1))⁻¹ * universalRTMProb p (2 ^ k) x := by
          gcongr
      _ ≤ (ProbComp.eval (universalSampler k) x).toReal := hle_real

/-- **Claim 20**: If `rKt(x) ≤ k`, then `U(1^k)` outputs `x` with probability at least
`(1 / k) * 2^{-k} * (2 / 3)`. -/
theorem claim_20_universalSampler_prob {x : List Bool} {k : ℕ} (hk : rKt x ≤ k) :
    (1 / (k : ℝ)) * (2 : ℝ) ^ (-(k : ℤ)) * (2 / 3) ≤
      (ProbComp.eval (universalSampler k) x).toReal :=
  claim_20_universalSampler_prob_with (by norm_num) (by norm_num) hk

end Papers.lipics_icalp_2021_94
