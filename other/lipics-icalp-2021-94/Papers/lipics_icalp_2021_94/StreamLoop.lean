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

public import Papers.lipics_icalp_2021_94.Defs
public import CslibFrontier.Probability.BitString
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RepeatUntilBlank
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.IterateWhileLayout
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelIterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Cursor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.InputFromTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ReadInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Sequential
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Streaming While-Loop Machine and Strong Markov Stopping-Time Lemma

This module provides two reusable building blocks for the universal decoder of the Efficient
Coding Theorem (Theorem 16):

1. `exists_streamUntilBlank_desc`: given any two polynomial-time functions `stepFn` and `finFn`
   on bit strings, compiles ONE fixed universal machine description `d` that unframes its input
   `w` from `frame w ++ r`, repeatedly reads one fresh coin bit `b` from `r` and updates its
   state via `stepFn (state ++ [b])` until `stepFn` returns `[]`, and finally outputs
   `finFn (lastState ++ [lastCoin])` — all in time polynomial in `(rounds, maxStateLen)` with a
   universal degree completely independent of `|r|`.
2. `uniformList_bind_stopping` and `iterateStopping_dist`: exact Strong Markov theorem showing
   that `t` sequential prefix-determined stopping-time trials (such as doubling search on a
   halting sampler) on a single uniform coin tape produce `t` exact independent identically
   distributed outputs.

## Main results

* `Papers.lipics_icalp_2021_94.exists_streamUntilBlank_desc`: fixed-machine streaming
  while-loop compilation with runtime independent of the unread suffix of `r`.
* `Papers.lipics_icalp_2021_94.uniformList_bind_stopping`: one-step Strong Markov lemma on
  `BitString.uniformList`.
* `Papers.lipics_icalp_2021_94.iterateStopping_dist`: `t` sequential prefix-determined
  stopping-time trials yield the exact `t`-fold i.i.d. product distribution.
-/

public section

namespace Papers.lipics_icalp_2021_94

open Cslib Cslib.BitString Cslib.Probability
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Turing.MultiTapeTM.IterateWhile
open scoped ENNReal

/-! ### Input Readers for Framed Prefix and Single Coins -/

/-- Finite-state reader that consumes `frame w` from the input tape and emits `w`. -/
private def frameInputReader : InputReader Bool Bool where
  q₀ := false
  step
    | false, true => (some true, none)
    | false, false => (none, none)
    | true, b => (some false, some b)

private theorem frameInputReader_read (w r : List Bool) :
    frameInputReader.read false (frame w ++ r) = (w, 2 * w.length + 1) := by
  induction w with
  | nil =>
    simp [frame, frameInputReader, InputReader.read]
  | cons b u ih =>
    simp only [frame_cons, List.cons_append]
    rw [InputReader.read_cons_of_some _ _ (q' := true) rfl,
      InputReader.read_cons_of_some _ _ (q' := false) rfl, ih]
    simp [frameInputReader]
    omega

/-- Finite-state reader that consumes one bit `b` from the input tape and emits `[b]`. -/
private def oneBitReader : InputReader Bool Unit where
  q₀ := ()
  step _ b := (none, some b)

private theorem oneBitReader_read (b : Bool) (rest : List Bool) :
    oneBitReader.read () (b :: rest) = ([b], 1) := by
  rw [InputReader.read_cons_of_none _ _ rfl]
  rfl

/-! ### Lightweight Reachability at an Arbitrary Input Cursor -/

/-- `tm` halts within `t` steps starting from `(p, ws, out)` and reaches `(p', ws', out ++ em)`. -/
private def ReachesAt {k : ℕ} {State : Type*} (tm : MultiTapeTM k Bool State)
    (input : List Bool) (p : Fin (input.length + 2)) (ws : Fin k → List Bool) (out : List Bool)
    (p' : Fin (input.length + 2)) (ws' : Fin k → List Bool) (em : List Bool) (t : ℕ) : Prop :=
  tm.runFrom (wordsCfgAt input p (some tm.q₀) ws out) t =
    wordsCfgAt input p' none ws' (out ++ em)

private theorem ReachesAt.mono {k : ℕ} {State : Type*} {tm : MultiTapeTM k Bool State}
    {input : List Bool} {p p' : Fin (input.length + 2)} {ws ws' : Fin k → List Bool}
    {out em : List Bool} {t t' : ℕ}
    (h : ReachesAt tm input p ws out p' ws' em t) (hle : t ≤ t') :
    ReachesAt tm input p ws out p' ws' em t' := by
  unfold ReachesAt at h ⊢
  have hhalt : (tm.runFrom (wordsCfgAt input p (some tm.q₀) ws out) t).state = none := by
    rw [h]; rfl
  rw [tm.runFrom_eq_of_halt _ hle hhalt, h]

private theorem ReachesAt.seq {k : ℕ} {S₀ S₁ : Type*}
    {tm₀ : MultiTapeTM k Bool S₀} {tm₁ : MultiTapeTM k Bool S₁}
    {input : List Bool} {p₀ p₁ p₂ : Fin (input.length + 2)}
    {ws₀ ws₁ ws₂ : Fin k → List Bool} {out em₀ em₁ : List Bool} {t₀ t₁ : ℕ}
    (h₀ : ReachesAt tm₀ input p₀ ws₀ out p₁ ws₁ em₀ t₀)
    (h₁ : ReachesAt tm₁ input p₁ ws₁ (out ++ em₀) p₂ ws₂ em₁ t₁) :
    ReachesAt (tm₀.seq tm₁) input p₀ ws₀ out p₂ ws₂ (em₀ ++ em₁) (t₀ + t₁) := by
  unfold ReachesAt at h₀ h₁ ⊢
  have hseq := MultiTapeTM.runFrom_seq (tm₀ := tm₀) (tm₁ := tm₁)
    (cfg := wordsCfgAt input p₀ (some tm₀.q₀) ws₀ out)
    (mid := wordsCfgAt input p₁ none ws₁ (out ++ em₀))
    (fin := wordsCfgAt input p₂ none ws₂ ((out ++ em₀) ++ em₁))
    h₀ rfl (by simpa [withState_wordsCfgAt] using h₁) rfl
  simpa [MultiTapeTM.seq, MultiTapeTM.combine, Cfg.mapState, wordsCfgAt,
    handOver, List.append_assoc] using hseq

private theorem reachesAt_of_transformsTapesAt {k : ℕ} {State : Type*}
    {tm : MultiTapeTM k Bool State}
    {P : (inp : List Bool) → Fin (inp.length + 2) → (Fin k → List Bool) → Prop}
    {Q : (inp : List Bool) → Fin (inp.length + 2) → (Fin k → List Bool) →
      Fin (inp.length + 2) → (Fin k → List Bool) → List Bool → Prop}
    {t s : ℕ} (h : TransformsTapesAt tm P Q t s)
    (input : List Bool) (p : Fin (input.length + 2)) (ws : Fin k → List Bool) (out : List Bool)
    (hP : P input p ws) :
    ∃ p' ws' em, ReachesAt tm input p ws out p' ws' em t ∧ Q input p ws p' ws' em := by
  obtain ⟨p', ws', em, hrun, hQ, _⟩ := h input p ws out hP
  exact ⟨p', ws', em, hrun, hQ⟩

/-- Single-step blank test on work tape `i` (transparent copy of `RepeatUntilBlank.blankTest`). -/
private def blankTestAt {k : ℕ} (i : Fin k) : MultiTapeTM k Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ work =>
    { inputTape := 0
      workTapes := fun _ => (none, 0)
      output := none
      state := (work i).map fun _ => () }

/-- Transparent repeat-until-blank combinator on work tape `i`. -/
private noncomputable def repeatUntilBlankAt {k : ℕ} {State : Type*}
    (i : Fin k) (tm : MultiTapeTM k Bool State) : MultiTapeTM k Bool (State ⊕ Unit) :=
  MultiTapeTM.combine tm (blankTestAt i) (MultiTapeTM.handOver ())
    (Option.map fun _ => .inl tm.q₀) (.inl tm.q₀)

/-- Cursor-preserving step of `repeatUntilBlankAt`'s blank test. -/
private lemma step_check_at {k : ℕ} {State : Type*} (i : Fin k) (tm : MultiTapeTM k Bool State)
    (input : List Bool) (p : Fin (input.length + 2)) (ws : Fin k → List Bool) (out : List Bool) :
    (repeatUntilBlankAt i tm).step (wordsCfgAt input p (some (.inr ())) ws out) =
      wordsCfgAt input p (if ws i = [] then none else some (.inl tm.q₀)) ws out := by
  let cfg : Cfg k Bool (State ⊕ Unit) input := wordsCfgAt input p (some (.inr ())) ws out
  have htr : (repeatUntilBlankAt i tm).tr (.inr ()) cfg.inputSymbol cfg.workTapeSymbols =
      { inputTape := 0
        workTapes := fun _ => (none, 0)
        output := none
        state := if ws i = [] then none else some (.inl tm.q₀) } := by
    cases h : ws i <;>
      simp [cfg, repeatUntilBlankAt, combine, blankTestAt, MultiTapeTM.tr_ofTr,
        MultiTapeTM.adaptedTr, MultiTapeNTM.Adapter.mapState, Cfg.workTapeSymbols,
        tapeOfList_zero, wordsCfgAt, h]
  change (repeatUntilBlankAt i tm).step cfg = _
  rw [MultiTapeTM.step_of_state rfl, htr]
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_ <;>
    simp [cfg, wordsCfgAt, Action.apply, SignType.cast]

/-- One round of `repeatUntilBlankAt` at an arbitrary cursor position `p`. -/
private lemma reachesAt_repeatUntilBlank_one {k : ℕ} {State : Type*}
    (i : Fin k) (tm : MultiTapeTM k Bool State)
    {input : List Bool} {p p' : Fin (input.length + 2)}
    {ws ws' : Fin k → List Bool} {out em : List Bool} {t : ℕ}
    (h : ReachesAt tm input p ws out p' ws' em t) :
    ∃ τ ≤ t,
      (repeatUntilBlankAt i tm).runFrom (wordsCfgAt input p (some (.inl tm.q₀)) ws out) (τ + 1) =
        wordsCfgAt input p' (if ws' i = [] then none else some (.inl tm.q₀)) ws' (out ++ em) := by
  classical
  have hhalt : (tm.runFrom (wordsCfgAt input p (some tm.q₀) ws out) t).Halted := by
    rw [h]; rfl
  let S : Set ℕ := { s | (tm.runFrom (wordsCfgAt input p (some tm.q₀) ws out) s).Halted }
  have hSne : S.Nonempty := ⟨t, hhalt⟩
  let τ := Nat.find hSne
  have hτ_halt : (tm.runFrom (wordsCfgAt input p (some tm.q₀) ws out) τ).Halted :=
    Nat.find_spec hSne
  have hτ_le : τ ≤ t := Nat.find_min' hSne hhalt
  have hτ_min : ∀ s < τ, ¬ (tm.runFrom (wordsCfgAt input p (some tm.q₀) ws out) s).Halted :=
    fun s hs => Nat.find_min hSne hs
  have hτ_eq : tm.runFrom (wordsCfgAt input p (some tm.q₀) ws out) τ =
      wordsCfgAt input p' none ws' (out ++ em) := by
    rw [← h]
    exact (tm.runFrom_eq_of_halt _ hτ_le hτ_halt).symm
  refine ⟨τ, hτ_le, ?_⟩
  rw [MultiTapeTM.runFrom_add, MultiTapeTM.runFrom_one]
  have hcomb := MultiTapeTM.runFrom_combine_left (tm₀ := tm)
    (tm₁ := blankTestAt i)
    (next₀ := handOver ()) (next₁ := Option.map fun _ => .inl tm.q₀) (q₀ := .inl tm.q₀)
    (fun q => rfl) (wordsCfgAt input p (some tm.q₀) ws out) hτ_min
  have hstart : (wordsCfgAt input p (some tm.q₀) ws out).mapState (handOver ()) =
      wordsCfgAt input p (some (.inl tm.q₀)) ws out := rfl
  dsimp only [repeatUntilBlankAt]
  rw [← hstart, hcomb, hτ_eq]
  change (repeatUntilBlankAt i tm).step (wordsCfgAt input p' (some (.inr ())) ws' (out ++ em)) = _
  exact step_check_at i tm input p' ws' (out ++ em)

/-- Cursor-preserving loop induction for `repeatUntilBlankAt` with per-round time bounds. -/
private theorem reachesAt_repeatUntilBlank {k : ℕ} {State : Type*}
    (i : Fin k) (tm : MultiTapeTM k Bool State) (input : List Bool) (R : ℕ)
    (ps : ℕ → Fin (input.length + 2)) (wss : ℕ → Fin k → List Bool)
    (ts : ℕ → ℕ) (out : List Bool)
    (hstep : ∀ j ≤ R, ReachesAt tm input (ps j) (wss j) out (ps (j + 1)) (wss (j + 1)) [] (ts j))
    (hnonempty : ∀ j < R, wss (j + 1) i ≠ [])
    (hempty : wss (R + 1) i = []) :
    ReachesAt (repeatUntilBlankAt i tm) input (ps 0) (wss 0) out (ps (R + 1)) (wss (R + 1)) []
      (∑ j ∈ Finset.range (R + 1), (ts j + 1)) := by
  have hrec : ∀ m ≤ R, ∃ T ≤ ∑ j ∈ Finset.range m, (ts j + 1),
      (repeatUntilBlankAt i tm).runFrom
          (wordsCfgAt input (ps 0) (some (.inl tm.q₀)) (wss 0) out) T =
        wordsCfgAt input (ps m) (some (.inl tm.q₀)) (wss m) out := by
    intro m hm
    induction m with
    | zero => exact ⟨0, le_rfl, rfl⟩
    | succ m ih =>
      obtain ⟨T, hTle, hTrun⟩ := ih (by omega)
      obtain ⟨τ, hτle, hτrun⟩ := reachesAt_repeatUntilBlank_one i tm (hstep m (by omega))
      rw [ite_eq_right (hnonempty m (by omega)), List.append_nil] at hτrun
      refine ⟨T + (τ + 1), ?_, ?_⟩
      · rw [Finset.sum_range_succ]; omega
      · rw [MultiTapeTM.runFrom_add, hTrun, hτrun]
  obtain ⟨T, hTle, hTrun⟩ := hrec R le_rfl
  obtain ⟨τ, hτle, hτrun⟩ := reachesAt_repeatUntilBlank_one i tm (hstep R le_rfl)
  rw [ite_eq_left hempty, List.append_nil] at hτrun
  have hreach : ReachesAt (repeatUntilBlankAt i tm) input (ps 0) (wss 0) out
      (ps (R + 1)) (wss (R + 1)) [] (T + (τ + 1)) := by
    unfold ReachesAt
    change (repeatUntilBlankAt i tm).runFrom
      (wordsCfgAt input (ps 0) (some (.inl tm.q₀)) (wss 0) out) (T + (τ + 1)) = _
    rw [MultiTapeTM.runFrom_add, hTrun, hτrun, List.append_nil]
  exact hreach.mono (by rw [Finset.sum_range_succ]; omega)

/-! ### Universal Streaming While-Loop Machine `streamUntilBlankTM` -/

/-- Embedding `Fin (k₂ + 2) ↪ Fin (k₁ + k₂ + 1 + 2)` placing `finTM`'s work tapes at
`k₁ .. k₁ + k₂ - 1`, its virtual input tape at `curTape (k₁ + k₂)`, and its flag tape at
`flagTape (k₁ + k₂)`. -/
private def streamFinEmb (k₁ k₂ : ℕ) : Fin (k₂ + 2) ↪ Fin (k₁ + k₂ + 1 + 2) where
  toFun idx :=
    if h : idx.val < k₂ then ⟨k₁ + idx.val, by omega⟩
    else if idx.val = k₂ then curTape (k₁ + k₂)
    else flagTape (k₁ + k₂)
  inj' a b hab := by
    apply Fin.ext
    dsimp only at hab
    split_ifs at hab with ha hb hb1 ha1 hb2 ha2 <;>
      simp only [Fin.ext_iff, Fin.val_natAdd, Fin.val_zero, Fin.val_one] at hab <;> omega

private lemma streamFinEmb_vip (k₁ k₂ : ℕ) :
    streamFinEmb k₁ k₂ (Fin.natAdd k₂ 0) = curTape (k₁ + k₂) := by
  have h1 : ¬ (Fin.natAdd k₂ (0 : Fin 2)).val < k₂ := by simp
  have h2 : (Fin.natAdd k₂ (0 : Fin 2)).val = k₂ := by simp
  change (if h : (Fin.natAdd k₂ (0 : Fin 2)).val < k₂ then _
    else if (Fin.natAdd k₂ (0 : Fin 2)).val = k₂ then curTape (k₁ + k₂) else _) = _
  rw [dite_eq_right h1, ite_eq_left h2]

/-- Every `PolynomiallyBounded` function is bounded everywhere by `c * (n + 1) ^ d`. -/
private theorem polynomiallyBounded_exists_le {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ c d : ℕ, ∀ n, f n ≤ c * (n + 1) ^ d := by
  obtain ⟨d, hfd⟩ := hf
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hfd
  refine ⟨(Finset.range (N + 1)).sup f + 1, d, fun n => ?_⟩
  by_cases hn : n ≤ N
  · have hle : f n ≤ (Finset.range (N + 1)).sup f :=
      Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))
    have hpow : 1 ≤ (n + 1) ^ d := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · have h1 : f n ≤ n ^ d := hN n (by omega)
    have h2 : n ^ d ≤ (n + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    have h3 : 1 ≤ (Finset.range (N + 1)).sup f + 1 := by omega
    nlinarith

/-- Encode any deterministic multi-tape TM with a `Finite` state type as a universal `Desc`. -/
private noncomputable def descOfFinite {k : ℕ} {State : Type} [Finite State]
    (M : MultiTapeTM k Bool State) : Desc :=
  let _ : Fintype State := Fintype.ofFinite State
  desc ((Fintype.equivFin State).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩) eBit M

private lemma universalRTMRunFor_descOfFinite {k : ℕ} {State : Type} [Finite State]
    (M : MultiTapeTM k Bool State) (w r : List Bool) (T : ℕ) :
    universalRTMRunFor (frame (eDesc (descOfFinite M)) ++ w) T r =
      if (M.runFrom (Cfg.init M.q₀ (frame w ++ r)) T).state.isNone then
        some (M.runFrom (Cfg.init M.q₀ (frame w ++ r)) T).output
      else none := by
  let _ : Fintype State := Fintype.ofFinite State
  exact universalRTMRunFor_desc
    ((Fintype.equivFin State).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩) M w r T

/-- Pure-arithmetic assembly of the total time budget in `exists_streamUntilBlank_desc`. -/
private lemma stream_total_time_le {A_step A_fin R M D wl T : ℕ}
    (hD : 1 ≤ D) (hwM : wl ≤ M)
    (hT : (10 * A_step + 10 * A_fin + 100) * (R + 1) * (M + 1) ^ D ≤ T) :
    3 * wl + 5 +
      (∑ _j ∈ Finset.range (R + 1), (2 * A_step * (M + 1) ^ D + 30 * (M + 1) + 40 + 1) +
        (A_fin * (M + 1) ^ D + 4)) ≤ T := by
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hMD : M + 1 ≤ (M + 1) ^ D := Nat.le_self_pow (by omega) (M + 1)
  have hMD1 : 1 ≤ (M + 1) ^ D := Nat.one_le_pow _ _ (by omega)
  have hR1 : 1 ≤ R + 1 := by omega
  have htR : 2 * A_step * (M + 1) ^ D + 30 * (M + 1) + 40 + 1 ≤
      (2 * A_step + 71) * (M + 1) ^ D := by
    nlinarith
  have hloop : (R + 1) * (2 * A_step * (M + 1) ^ D + 30 * (M + 1) + 40 + 1) ≤
      (2 * A_step + 71) * (R + 1) * (M + 1) ^ D := by
    calc (R + 1) * (2 * A_step * (M + 1) ^ D + 30 * (M + 1) + 40 + 1)
        ≤ (R + 1) * ((2 * A_step + 71) * (M + 1) ^ D) := Nat.mul_le_mul_left _ htR
      _ = (2 * A_step + 71) * (R + 1) * (M + 1) ^ D := by ring
  have hinit : 3 * wl + 5 ≤ 10 * (R + 1) * (M + 1) ^ D := by
    have h1 : 3 * wl + 5 ≤ 10 * (M + 1) ^ D := by omega
    calc 3 * wl + 5 ≤ 10 * (M + 1) ^ D := h1
      _ ≤ 10 * ((R + 1) * (M + 1) ^ D) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hR1)
      _ = 10 * (R + 1) * (M + 1) ^ D := by ring
  have hfin : A_fin * (M + 1) ^ D + 4 ≤ (A_fin + 4) * (R + 1) * (M + 1) ^ D := by
    have h1 : A_fin * (M + 1) ^ D + 4 ≤ (A_fin + 4) * (M + 1) ^ D := by nlinarith
    calc A_fin * (M + 1) ^ D + 4 ≤ (A_fin + 4) * (M + 1) ^ D := h1
      _ ≤ (A_fin + 4) * ((R + 1) * (M + 1) ^ D) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hR1)
      _ = (A_fin + 4) * (R + 1) * (M + 1) ^ D := by ring
  have hsum : (2 * A_step + 71) * (R + 1) * (M + 1) ^ D +
      10 * (R + 1) * (M + 1) ^ D + (A_fin + 4) * (R + 1) * (M + 1) ^ D ≤
      (10 * A_step + 10 * A_fin + 100) * (R + 1) * (M + 1) ^ D := by
    calc (2 * A_step + 71) * (R + 1) * (M + 1) ^ D +
          10 * (R + 1) * (M + 1) ^ D + (A_fin + 4) * (R + 1) * (M + 1) ^ D
        = (2 * A_step + A_fin + 85) * ((R + 1) * (M + 1) ^ D) := by ring
      _ ≤ (10 * A_step + 10 * A_fin + 100) * ((R + 1) * (M + 1) ^ D) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (10 * A_step + 10 * A_fin + 100) * (R + 1) * (M + 1) ^ D := by ring
  omega

/-- **Universal streaming while-loop compilation**: for any two polynomial-time functions
`stepFn, finFn : List Bool → List Bool`, there exist ONE fixed universal description `d` and
universal constants `C, D ≥ 1` such that for every input `w`, coin tape `r`, and halting round
trace `st 0 = w`, `st (j + 1) = stepFn (st j ++ [r[j]]) ≠ []` (`j < R`),
`stepFn (st R ++ [r[R]]) = []` (`R < r.length`), running `d` on `frame w ++ r` for any
`T ≥ C * (R + 1) * (M + 1) ^ D` (where `M ≥ max |w| (max_{j ≤ R} |st j|)`) halts and outputs
`finFn (st R ++ [r[R]])` — completely independent of `r.length`! -/
theorem exists_streamUntilBlank_desc {stepFn finFn : List Bool → List Bool}
    (hstep : ComputableInPolyTime stepFn encBits encBits)
    (hfin : ComputableInPolyTime finFn encBits encBits) :
    ∃ (d : Desc) (C D : ℕ), 1 ≤ C ∧ 1 ≤ D ∧
      ∀ (w r : List Bool) (R M : ℕ) (st : ℕ → List Bool),
        st 0 = w →
        ∀ (hR_lt : R < r.length),
        (∀ j (hj : j < R),
          st (j + 1) = stepFn (st j ++ [r[j]'(by omega)]) ∧ st (j + 1) ≠ []) →
        stepFn (st R ++ [r[R]'hR_lt]) = [] →
        (∀ j ≤ R, (st j).length ≤ M) →
        ∀ T : ℕ, C * (R + 1) * (M + 1) ^ D ≤ T →
          universalRTMRunFor (frame (eDesc d) ++ w) T r =
            some (finFn (st R ++ [r[R]'hR_lt])) := by
  obtain ⟨ts₁, ss₁, hts₁_poly, hss₁_poly, hcomp₁⟩ := hstep
  obtain ⟨ts₂, ss₂, hts₂_poly, hss₂_poly, hcomp₂⟩ := hfin
  obtain ⟨c₁, k₁, S₁, hfinS₁, stepTM, hstepTM⟩ := hcomp₁.exists_computableTidilyInTimeAndSpace
  obtain ⟨c₂, k₂, S₂, hfinS₂, finTM, hfinTM⟩ := hcomp₂.exists_computableTidilyInTimeAndSpace
  obtain ⟨a₁, d₁, ha₁⟩ := polynomiallyBounded_exists_le hts₁_poly
  obtain ⟨b₁, e₁, hb₁⟩ := polynomiallyBounded_exists_le hss₁_poly
  obtain ⟨a₂, d₂, ha₂⟩ := polynomiallyBounded_exists_le hts₂_poly
  obtain ⟨b₂, e₂, hb₂⟩ := polynomiallyBounded_exists_le hss₂_poly
  have : Finite S₁ := hfinS₁
  have : Finite S₂ := hfinS₂
  let K := k₁ + k₂
  let stepPad := stepTM.extendTapes (Fin.castAddEmb k₂ : Fin k₁ ↪ Fin K)
  let roundTM :=
    ((IterateWhile.prepareRound (k := K) true).freezeInput).seq
      ((appendRead oneBitReader (curTape K)).seq
        ((stepPad.onWords true).freezeInput))
  let M_tm :=
    (appendRead frameInputReader (nextTape K)).seq
      ((repeatUntilBlankAt (nextTape K) roundTM).seq
        (((finTM.inputFromWord true).extendTapes (streamFinEmb k₁ k₂)).freezeInput))
  let d : Desc := descOfFinite M_tm
  let D : ℕ := max 1 (max d₁ (max e₁ (max d₂ e₂)))
  let A_step : ℕ := 2 * a₁ * 2 ^ d₁ + 3 * b₁ * 2 ^ e₁ + c₁ + 20
  let A_fin : ℕ := 2 * a₂ * 2 ^ d₂ + 3 * b₂ * 2 ^ e₂ + c₂ + 20
  let C : ℕ := 10 * A_step + 10 * A_fin + 100
  refine ⟨d, C, D, by dsimp only [C]; omega, by dsimp only [D]; omega, ?_⟩
  intro w r R M st hst0 hR_lt hstep_ok hstep_stop hM_len T hT_ge
  let inp := frame w ++ r
  have hfl : (frame w).length = 2 * w.length + 1 := length_frame w
  have hlen_inp : inp.length = 2 * w.length + 1 + r.length := by
    simp [inp, List.length_append, hfl]
  have hwM : w.length ≤ M := by simpa [hst0] using hM_len 0 (Nat.zero_le R)
  -- Phase 1: `appendRead frameInputReader (nextTape K)` loads `w` onto `nextTape K`.
  have hinit_read :
      frameInputReader.read frameInputReader.q₀ (inp.drop 0) = (w, 2 * w.length + 1) := by
    simpa [inp, frameInputReader] using frameInputReader_read w r
  have hinit_spec := transformsTapesAt_appendRead frameInputReader (nextTape K) inp
    (1 : Fin (inp.length + 2)) (by simp) []
  obtain ⟨p_init, ws_init, em_init, hinit_reach, hp_init, hws_init, hem_init⟩ :=
    reachesAt_of_transformsTapesAt hinit_spec inp 1 (fun _ => []) [] ⟨rfl, rfl, rfl⟩
  rw [show (1 : Fin (inp.length + 2)).val - 1 = 0 by simp, hinit_read] at hp_init hws_init
  simp only [List.nil_append] at hws_init
  have hws_init_eq : ws_init = words (k := K) [] w := by
    rw [hws_init, words_nil_cur]
  have hp_init_val : p_init.val = 2 * w.length + 2 := by
    simp only [Fin.val_one] at hp_init; omega
  -- Define cursor positions `ps j` and tape words `wss j` across rounds `0 .. R + 1`.
  let ps : ℕ → Fin (inp.length + 2) := fun j =>
    ⟨min (2 * w.length + 2 + j) (inp.length + 1), by omega⟩
  have hps_val : ∀ j ≤ R + 1, (ps j).val = 2 * w.length + 2 + j := by
    intro j hj; dsimp only [ps]; omega
  let stLast : List Bool := st R ++ [r[R]'(by omega)]
  let wss : ℕ → Fin (K + 1 + 2) → List Bool := fun j =>
    if j = 0 then words (k := K) [] w
    else if h : j ≤ R then words (k := K) (st (j - 1) ++ [r[j - 1]'(by omega)]) (st j)
    else words (k := K) stLast []
  let tRound : ℕ := 2 * A_step * (M + 1) ^ D + 30 * (M + 1) + 40
  have hstep_tidy_bound : ∀ u : List Bool, u.length ≤ M + 1 →
      stepPad.ComputesTidilyInTimeAndSpace u (stepFn u) (A_step * (M + 1) ^ D)
        (c₁ * (ss₁ u.length + 1) + k₂) := by
    intro u hu
    have h1 := (hstepTM u).extendTapes (Fin.castAddEmb k₂ : Fin k₁ ↪ Fin K)
    have ht1 : 2 * ts₁ u.length + 3 * ss₁ u.length + c₁ ≤ A_step * (M + 1) ^ D := by
      have hu2 : u.length + 1 ≤ 2 * (M + 1) := by omega
      have hts : ts₁ u.length ≤ a₁ * 2 ^ d₁ * (M + 1) ^ D := by
        calc ts₁ u.length ≤ a₁ * (u.length + 1) ^ d₁ := ha₁ u.length
          _ ≤ a₁ * (2 * (M + 1)) ^ d₁ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu2 d₁)
          _ = a₁ * 2 ^ d₁ * (M + 1) ^ d₁ := by rw [mul_pow]; ring
          _ ≤ a₁ * 2 ^ d₁ * (M + 1) ^ D := Nat.mul_le_mul_left _
                (Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega))
      have hss : ss₁ u.length ≤ b₁ * 2 ^ e₁ * (M + 1) ^ D := by
        calc ss₁ u.length ≤ b₁ * (u.length + 1) ^ e₁ := hb₁ u.length
          _ ≤ b₁ * (2 * (M + 1)) ^ e₁ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu2 e₁)
          _ = b₁ * 2 ^ e₁ * (M + 1) ^ e₁ := by rw [mul_pow]; ring
          _ ≤ b₁ * 2 ^ e₁ * (M + 1) ^ D := Nat.mul_le_mul_left _
                (Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega))
      have hMD : 1 ≤ (M + 1) ^ D := Nat.one_le_pow _ _ (by omega)
      have hc1 : c₁ ≤ c₁ * (M + 1) ^ D := Nat.le_mul_of_pos_right c₁ hMD
      have hA : A_step * (M + 1) ^ D =
          2 * (a₁ * 2 ^ d₁ * (M + 1) ^ D) + 3 * (b₁ * 2 ^ e₁ * (M + 1) ^ D) +
          c₁ * (M + 1) ^ D + 20 * (M + 1) ^ D := by dsimp only [A_step]; ring
      omega
    exact h1.mono ht1 (by simp)
  have hround_reach : ∀ j ≤ R,
      ReachesAt roundTM inp (ps j) (wss j) [] (ps (j + 1)) (wss (j + 1)) [] tRound := by
    intro j hj
    have hj_lt : j < r.length := by omega
    let vp : List Bool := if j = 0 then [] else st (j - 1) ++ [r[j - 1]'(by omega)]
    have hwss_j : wss j = words (k := K) vp (st j) := by
      dsimp only [wss, vp]
      by_cases hj0 : j = 0
      · subst hj0; simp [hst0]
      · simp [hj0, hj]
    have hvp_len : vp.length ≤ M + 1 := by
      dsimp only [vp]
      split_ifs with hj0
      · simp
      · have := hM_len (j - 1) (by omega); simp; omega
    have hstj_len : (st j).length ≤ M := hM_len j hj
    -- Step A: `prepareRound` moves `st j` to `curTape` and clears `nextTape`.
    have hprep := (IterateWhile.transformsTapes_prepareRound (k := K) true vp (st j)).freezeInput
    obtain ⟨pA, wsA, emA, hA_reach, hpA, hwsA, hemA⟩ :=
      reachesAt_of_transformsTapesAt hprep inp (ps j) (wss j) [] hwss_j
    -- Step B: `appendRead oneBitReader (curTape K)` appends `r[j]` to `curTape K`.
    have hdrop_j : inp.drop ((ps j).val - 1) = r[j] :: r.drop (j + 1) := by
      rw [hps_val j (by omega)]
      have hsub : 2 * w.length + 2 + j - 1 = (frame w).length + j := by omega
      rw [hsub]
      simp only [inp, List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.nil_append]
      exact List.drop_eq_getElem_cons hj_lt
    have hread_j : oneBitReader.read oneBitReader.q₀ (inp.drop (pA.val - 1)) = ([r[j]], 1) := by
      rw [hpA, hdrop_j]; exact oneBitReader_read _ _
    have hread_spec := transformsTapesAt_appendRead oneBitReader (curTape K) inp pA
      (by rw [hpA, hps_val j (by omega)]; omega) (st j)
    obtain ⟨pB, wsB, emB, hB_reach, hpB, hwsB, hemB⟩ :=
      reachesAt_of_transformsTapesAt hread_spec inp pA wsA ([] ++ emA)
        ⟨rfl, rfl, by rw [hwsA, words_cur]⟩
    rw [hread_j] at hpB hwsB
    have hpB_eq : pB = ps (j + 1) := by
      apply Fin.ext
      rw [hpB, hpA, hps_val j (by omega), hps_val (j + 1) (by omega)]
      omega
    have hwsB_eq : wsB = words (k := K) (st j ++ [r[j]]) [] := by
      rw [hwsB, hwsA, update_words_cur]
    -- Step C: `(stepPad.onWords true).freezeInput` writes `stepFn (st j ++ [r[j]])` to `nextTape`.
    let u := st j ++ [r[j]]
    have hu_len : u.length ≤ M + 1 := by simp [u]; omega
    have hC_tidy := hstep_tidy_bound u hu_len
    have hC_trans := ((hC_tidy.onWords true).imp
      (P' := fun _ ws => ws = words (k := K) u [])
      (Q' := fun _ _ ws' em => ws' = words (k := K) u (stepFn u) ∧ em = [])
      (fun _ _ hws => hws.trans (words_nil_next u))
      (fun _ _ _ _ hws ⟨h', he⟩ => ⟨by rw [h', hws, update_words_next], he⟩)
      le_rfl le_rfl).freezeInput
    obtain ⟨pC, wsC, emC, hC_reach, hpC, hwsC, hemC⟩ :=
      reachesAt_of_transformsTapesAt hC_trans inp pB wsB (([] ++ emA) ++ emB) hwsB_eq
    have hpC_eq : pC = ps (j + 1) := hpC.trans hpB_eq
    have hwsC_eq : wsC = wss (j + 1) := by
      rw [hwsC]
      by_cases hjR : j < R
      · have hne0 : j + 1 ≠ 0 := by omega
        have hleR : j + 1 ≤ R := by omega
        have hstep_j := (hstep_ok j hjR).1
        dsimp only [wss]
        simp only [hne0, ite_false, hleR, dite_true, Nat.add_sub_cancel]
        rw [← hstep_j]
      · have hjeq : j = R := by omega
        subst j
        dsimp only [wss]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
          show ¬ R + 1 ≤ R by omega, dite_false]
        rw [hstep_stop]
    have hout_len : (stepFn u).length ≤ A_step * (M + 1) ^ D := hC_tidy.length_output_le
    have hcomb := hA_reach.seq (hB_reach.seq hC_reach)
    rw [hpC_eq, hwsC_eq, hemA, hemB, hemC] at hcomb
    simp only [List.append_nil] at hcomb
    refine hcomb.mono ?_
    have hlen_rd : (oneBitReader.read oneBitReader.q₀ (inp.drop (pA.val - 1))).2 = 1 := by
      rw [hread_j]
    have hlen_rd1 : (oneBitReader.read oneBitReader.q₀ (inp.drop (pA.val - 1))).1.length = 1 := by
      rw [hread_j]; rfl
    simp only [List.length_append, hlen_rd, hlen_rd1]
    have h2A : 2 * A_step * (M + 1) ^ D = A_step * (M + 1) ^ D + A_step * (M + 1) ^ D := by ring
    dsimp only [tRound]
    omega
  have hloop_reach := reachesAt_repeatUntilBlank (nextTape K) roundTM inp R ps wss
    (fun _ => tRound) [] hround_reach
    (fun j hj => by
      dsimp only [wss]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        show j + 1 ≤ R by omega, dite_true, words_next]
      exact (hstep_ok j hj).2)
    (by
      dsimp only [wss]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        show ¬ R + 1 ≤ R by omega, dite_false, words_next])
  -- Phase 3: `((finTM.inputFromWord true).extendTapes (streamFinEmb k₁ k₂)).freezeInput`
  have hstLast_len : stLast.length ≤ M + 1 := by
    have := hM_len R le_rfl; simp [stLast]; omega
  have hfin_t : 2 * ts₂ stLast.length + 3 * ss₂ stLast.length + c₂ ≤ A_fin * (M + 1) ^ D := by
    have hu2 : stLast.length + 1 ≤ 2 * (M + 1) := by omega
    have hts : ts₂ stLast.length ≤ a₂ * 2 ^ d₂ * (M + 1) ^ D := by
      calc ts₂ stLast.length ≤ a₂ * (stLast.length + 1) ^ d₂ := ha₂ stLast.length
        _ ≤ a₂ * (2 * (M + 1)) ^ d₂ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu2 d₂)
        _ = a₂ * 2 ^ d₂ * (M + 1) ^ d₂ := by rw [mul_pow]; ring
        _ ≤ a₂ * 2 ^ d₂ * (M + 1) ^ D := Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega))
    have hss : ss₂ stLast.length ≤ b₂ * 2 ^ e₂ * (M + 1) ^ D := by
      calc ss₂ stLast.length ≤ b₂ * (stLast.length + 1) ^ e₂ := hb₂ stLast.length
        _ ≤ b₂ * (2 * (M + 1)) ^ e₂ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu2 e₂)
        _ = b₂ * 2 ^ e₂ * (M + 1) ^ e₂ := by rw [mul_pow]; ring
        _ ≤ b₂ * 2 ^ e₂ * (M + 1) ^ D := Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega))
    have hMD : 1 ≤ (M + 1) ^ D := Nat.one_le_pow _ _ (by omega)
    have hc2 : c₂ ≤ c₂ * (M + 1) ^ D := Nat.le_mul_of_pos_right c₂ hMD
    have hA : A_fin * (M + 1) ^ D =
        2 * (a₂ * 2 ^ d₂ * (M + 1) ^ D) + 3 * (b₂ * 2 ^ e₂ * (M + 1) ^ D) +
        c₂ * (M + 1) ^ D + 20 * (M + 1) ^ D := by dsimp only [A_fin]; ring
    omega
  have hfin_spec := ((hfinTM stLast).mono hfin_t le_rfl).inputFromWord_extendTapes
    true (streamFinEmb_vip k₁ k₂) |>.freezeInput
  have hwss_last : wss (R + 1) = Function.update (fun _ => []) (curTape K) stLast := by
    dsimp only [wss]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      show ¬ R + 1 ≤ R by omega, dite_false, words_nil_next]
  obtain ⟨pF, wsF, emF, hfin_reach, _, _, hemF⟩ :=
    reachesAt_of_transformsTapesAt hfin_spec inp (ps (R + 1)) (wss (R + 1)) ([] ++ []) hwss_last
  -- Assemble all 3 phases!
  have hp_init_eq : p_init = ps 0 := by
    apply Fin.ext; rw [hp_init_val, hps_val 0 (Nat.zero_le _)]
  have hwss0_eq : ws_init = wss 0 := by rw [hws_init_eq]; simp [wss]
  have hinit_t : ([] : List Bool).length + 1 +
      ((frameInputReader.read frameInputReader.q₀
          (inp.drop ((1 : Fin (inp.length + 2)).val - 1))).2 + 1 +
        (([] ++ (frameInputReader.read frameInputReader.q₀
          (inp.drop ((1 : Fin (inp.length + 2)).val - 1))).1).length + 2)) =
      3 * w.length + 5 := by
    rw [show (1 : Fin (inp.length + 2)).val - 1 = 0 by simp, hinit_read]
    simp; omega
  rw [hp_init_eq, hwss0_eq, hem_init, hinit_t] at hinit_reach
  have hall := hinit_reach.seq (hloop_reach.seq hfin_reach)
  rw [hemF] at hall
  simp only [List.nil_append] at hall
  have htotal_le :
      3 * w.length + 5 +
        (∑ _j ∈ Finset.range (R + 1), (tRound + 1) + (A_fin * (M + 1) ^ D + 4)) ≤ T :=
    stream_total_time_le (by dsimp only [D]; omega) hwM hT_ge
  have hallT : ReachesAt M_tm inp 1 (fun _ => []) [] pF wsF (encBits (finFn stLast)) T :=
    hall.mono htotal_le
  have hinit_cfg : Cfg.init (k := K + 1 + 2) M_tm.q₀ (frame w ++ r) =
      wordsCfgAt inp 1 (some M_tm.q₀) (fun _ => []) [] := by
    refine Cfg.ext rfl rfl ?_ rfl rfl
    funext l; simp [Cfg.init, wordsCfgAt]
  have hrun : M_tm.runFrom (Cfg.init M_tm.q₀ (frame w ++ r)) T =
      wordsCfgAt inp pF none wsF (encBits (finFn stLast)) := by
    rw [hinit_cfg]
    exact hallT
  dsimp only [d]
  rw [universalRTMRunFor_descOfFinite, hrun]
  rfl

/-! ### Strong Markov Lemma for Prefix-Determined Stopping Times on `BitString.uniformList` -/

/-- One-step Strong Markov lemma on `BitString.uniformList`: if `stopOut, stopTime` on length-`S`
coin prefixes are prefix-determined (i.e. `stopTime c ≤ S` and both depend only on
`c.take (stopTime c)`), and `cont y rest` depends only on `rest.take M`, then running `stop` on
`r.take S` and continuing with `r.drop (stopTime (r.take S))` gives the exact independent product
distribution of `stopOut` on `uniformList S` and `cont` on `uniformList M`. -/
theorem uniformList_bind_stopping {α : Type*} (S M : ℕ)
    (stopOut : List Bool → List Bool) (stopTime : List Bool → ℕ)
    (htime_le : ∀ c : List Bool, c.length = S → stopTime c ≤ S)
    (hprefix : ∀ c c' : List Bool, c.length = S → c'.length = S →
      c'.take (stopTime c) = c.take (stopTime c) →
      stopTime c' = stopTime c ∧ stopOut c' = stopOut c)
    (cont : List Bool → List Bool → PMF α)
    (hcont : ∀ y r₁ r₂ : List Bool, r₁.take M = r₂.take M → cont y r₁ = cont y r₂) :
    (BitString.uniformList (S + M)).bind (fun r =>
      cont (stopOut (r.take S)) (r.drop (stopTime (r.take S)))) =
    ((BitString.uniformList S).map stopOut).bind (fun y =>
      (BitString.uniformList M).bind (fun rest => cont y rest)) := by
  classical
  ext a
  rw [PMF.bind_apply, PMF.bind_apply]
  -- Rewrite LHS as a finite sum over `(k, u, v)` using `r = u ++ v` via `Fin (S + M) → Bool`.
  let eSM (f : Fin (S + M) → Bool) : List Bool := List.ofFn f
  have hLHS : (∑' r, BitString.uniformList (S + M) r *
      cont (stopOut (r.take S)) (r.drop (stopTime (r.take S))) a) =
      (∑ f : Fin (S + M) → Bool,
        cont (stopOut ((List.ofFn f).take S))
          ((List.ofFn f).drop (stopTime ((List.ofFn f).take S))) a) / 2 ^ (S + M) := by
    have h1 : (BitString.uniformList (S + M)).bind (fun r =>
        cont (stopOut (r.take S)) (r.drop (stopTime (r.take S)))) a =
        ((PMF.uniformOfFintype (Fin (S + M) → Bool)).bind fun f =>
          cont (stopOut ((List.ofFn f).take S))
            ((List.ofFn f).drop (stopTime ((List.ofFn f).take S)))) a := by
      rw [BitString.uniformList, PMF.bind_map]; rfl
    rw [← PMF.bind_apply, h1, PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]
    push_cast; rfl
  have hRHS : (∑' y, ((BitString.uniformList S).map stopOut) y *
      ((BitString.uniformList M).bind (fun rest => cont y rest)) a) =
      (∑ c : Fin S → Bool, ∑ v : Fin M → Bool,
        cont (stopOut (List.ofFn c)) (List.ofFn v) a) / 2 ^ (S + M) := by
    have h1 : (((BitString.uniformList S).map stopOut).bind fun y =>
        (BitString.uniformList M).bind fun rest => cont y rest) a =
        ((PMF.uniformOfFintype (Fin S → Bool)).bind fun c =>
          (PMF.uniformOfFintype (Fin M → Bool)).bind fun v =>
            cont (stopOut (List.ofFn c)) (List.ofFn v)) a := by
      simp only [BitString.uniformList, PMF.bind_map, Function.comp_def]
    rw [← PMF.bind_apply, h1, PMF.bind_apply, tsum_fintype]
    simp only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, ← Finset.mul_sum]
    rw [div_eq_mul_inv, pow_add, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
    push_cast; ring
  rw [hLHS, hRHS]
  congr 1
  -- Partition both sums by `k = stopTime (r.take S) ∈ Finset.range (S + 1)`.
  have hpartL : (∑ f : Fin (S + M) → Bool,
      cont (stopOut ((List.ofFn f).take S))
        ((List.ofFn f).drop (stopTime ((List.ofFn f).take S))) a) =
      ∑ k ∈ Finset.range (S + 1),
        ∑ f ∈ Finset.univ.filter (fun f : Fin (S + M) → Bool =>
            stopTime ((List.ofFn f).take S) = k),
          cont (stopOut ((List.ofFn f).take S)) ((List.ofFn f).drop k) a := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin (S + M) → Bool =>
      stopTime ((List.ofFn f).take S)) (t := Finset.range (S + 1))
      (fun f _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (htime_le _ (by simp))))]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun f hf => ?_
    rw [(Finset.mem_filter.mp hf).2]
  have hpartR : (∑ c : Fin S → Bool, ∑ v : Fin M → Bool,
      cont (stopOut (List.ofFn c)) (List.ofFn v) a) =
      ∑ k ∈ Finset.range (S + 1),
        ∑ c ∈ Finset.univ.filter (fun c : Fin S → Bool => stopTime (List.ofFn c) = k),
          ∑ v : Fin M → Bool, cont (stopOut (List.ofFn c)) (List.ofFn v) a := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun c : Fin S → Bool => stopTime (List.ofFn c))
      (t := Finset.range (S + 1))
      (fun c _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (htime_le _ (by simp))))]
  rw [hpartL, hpartR]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkS : k ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  -- For fixed `k ≤ S`, re-index `Fin (S + M) → Bool` via `(Fin k → Bool) × (Fin M → Bool) ×
  -- (Fin (S - k) → Bool)`: prefix `u` of length `k`, next `M` bits `v`, trailing `S - k` bits `w`.
  let splitL : ((Fin k → Bool) × (Fin M → Bool) × (Fin (S - k) → Bool)) ≃
      (Fin (S + M) → Bool) :=
    { toFun := fun ⟨u, v, w⟩ i =>
        if h1 : i.val < k then u ⟨i.val, h1⟩
        else if h2 : i.val < k + M then v ⟨i.val - k, by omega⟩
        else w ⟨i.val - (k + M), by omega⟩
      invFun := fun f =>
        (fun i => f ⟨i.val, by omega⟩,
         fun i => f ⟨k + i.val, by omega⟩,
         fun i => f ⟨k + M + i.val, by omega⟩)
      left_inv := fun ⟨u, v, w⟩ => by
        refine Prod.ext (funext fun i => by simp [i.isLt])
          (Prod.ext (funext fun i => by
              have h1 : ¬ k + i.val < k := by omega
              have h2 : k + i.val < k + M := by omega
              simp [h1, h2])
            (funext fun i => by
              have h1 : ¬ k + M + i.val < k := by omega
              have h2 : ¬ k + M + i.val < k + M := by omega
              simp [h1, h2]))
      right_inv := fun f => by
        funext i
        dsimp only
        split_ifs with h1 h2
        · rfl
        · congr 1; apply Fin.ext; dsimp only; omega
        · congr 1; apply Fin.ext; dsimp only; omega }
  let splitR : ((Fin k → Bool) × (Fin (S - k) → Bool)) ≃ (Fin S → Bool) :=
    { toFun := fun ⟨u, w⟩ i =>
        if h1 : i.val < k then u ⟨i.val, h1⟩ else w ⟨i.val - k, by omega⟩
      invFun := fun c =>
        (fun i => c ⟨i.val, by omega⟩, fun i => c ⟨k + i.val, by omega⟩)
      left_inv := fun ⟨u, w⟩ => by
        refine Prod.ext (funext fun i => by simp [i.isLt]) (funext fun i => by
          have h1 : ¬ k + i.val < k := by omega
          simp [h1])
      right_inv := fun c => by
        funext i
        dsimp only
        split_ifs with h1
        · rfl
        · congr 1; apply Fin.ext; dsimp only; omega }
  let padZero (u : Fin k → Bool) : List Bool := List.ofFn u ++ List.replicate (S - k) false
  have hpad_len (u : Fin k → Bool) : (padZero u).length = S := by simp [padZero]; omega
  have htake_splitL (u : Fin k → Bool) (v : Fin M → Bool) (w : Fin (S - k) → Bool) :
      ((List.ofFn (splitL (u, v, w))).take S).take k = List.ofFn u := by
    refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    have hik : i < k := by simpa [hkS] using hi
    simp [splitL, hik]
  have hdrop_splitL (u : Fin k → Bool) (v : Fin M → Bool) (w : Fin (S - k) → Bool) :
      ((List.ofFn (splitL (u, v, w))).drop k).take M = List.ofFn v := by
    refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    have hiM : i < M := (by simpa [hkS] using hi : i < M ∧ _).1
    have h1 : ¬ k + i < k := by omega
    have h2 : k + i < k + M := by omega
    simp [splitL, h1, h2]
  have htake_splitR (u : Fin k → Bool) (w : Fin (S - k) → Bool) :
      (List.ofFn (splitR (u, w))).take k = List.ofFn u := by
    refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    have hik : i < k := by simpa [hkS] using hi
    simp [splitR, hik]
  have htake_pad (u : Fin k → Bool) : (padZero u).take k = List.ofFn u := by
    simp [padZero]
  have hlen_splitL (u : Fin k → Bool) (v : Fin M → Bool) (w : Fin (S - k) → Bool) :
      ((List.ofFn (splitL (u, v, w))).take S).length = S := by
    rw [List.length_take, List.length_ofFn, Nat.min_eq_left (by omega)]
  have hiffL (u : Fin k → Bool) (v : Fin M → Bool) (w : Fin (S - k) → Bool) :
      stopTime ((List.ofFn (splitL (u, v, w))).take S) = k ↔ stopTime (padZero u) = k := by
    constructor
    · intro ht
      have hpr := hprefix _ (padZero u) (hlen_splitL u v w) (hpad_len u)
        (by rw [ht, htake_pad, htake_splitL])
      exact hpr.1.trans ht
    · intro ht
      have hpr := hprefix (padZero u) _ (hpad_len u) (hlen_splitL u v w)
        (by rw [ht, htake_splitL, htake_pad])
      exact hpr.1.trans ht
  have hiffR (u : Fin k → Bool) (w : Fin (S - k) → Bool) :
      stopTime (List.ofFn (splitR (u, w))) = k ↔ stopTime (padZero u) = k := by
    constructor
    · intro ht
      have hpr := hprefix (List.ofFn (splitR (u, w))) (padZero u) (by simp) (hpad_len u)
        (by rw [ht, htake_pad, htake_splitR])
      exact hpr.1.trans ht
    · intro ht
      have hpr := hprefix (padZero u) (List.ofFn (splitR (u, w))) (hpad_len u) (by simp)
        (by rw [ht, htake_splitR, htake_pad])
      exact hpr.1.trans ht
  -- Reindex LHS through `splitL` and RHS through `splitR`.
  have hsumL : (∑ f ∈ Finset.univ.filter (fun f : Fin (S + M) → Bool =>
        stopTime ((List.ofFn f).take S) = k),
      cont (stopOut ((List.ofFn f).take S)) ((List.ofFn f).drop k) a) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool => stopTime (padZero u) = k),
        ∑ v : Fin M → Bool, ∑ _w : Fin (S - k) → Bool,
          cont (stopOut (padZero u)) (List.ofFn v) a := by
    rw [Finset.sum_filter,
      ← Equiv.sum_comp splitL (fun f : Fin (S + M) → Bool =>
        if stopTime ((List.ofFn f).take S) = k then
          cont (stopOut ((List.ofFn f).take S)) ((List.ofFn f).drop k) a else 0)]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : stopTime (padZero u) = k
    · simp only [hu, ite_true]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      have hst : stopTime ((List.ofFn (splitL (u, v, w))).take S) = k := (hiffL u v w).mpr hu
      simp only [hst, ite_true]
      have hout := (hprefix (padZero u) _ (hpad_len u) (hlen_splitL u v w)
        (by rw [hu, htake_splitL, htake_pad])).2
      rw [hout]
      exact congrArg (· a) (hcont (stopOut (padZero u)) ((List.ofFn (splitL (u, v, w))).drop k)
        (List.ofFn v) (by rw [hdrop_splitL, List.take_of_length_le (by simp)]))
    · simp only [hu, ite_false]
      refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => ?_
      simp [(hiffL u v w).not.mpr hu]
  have hsumR : (∑ c ∈ Finset.univ.filter (fun c : Fin S → Bool => stopTime (List.ofFn c) = k),
      ∑ v : Fin M → Bool, cont (stopOut (List.ofFn c)) (List.ofFn v) a) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool => stopTime (padZero u) = k),
        ∑ v : Fin M → Bool, ∑ _w : Fin (S - k) → Bool,
          cont (stopOut (padZero u)) (List.ofFn v) a := by
    rw [Finset.sum_filter,
      ← Equiv.sum_comp splitR (fun c : Fin S → Bool =>
        if stopTime (List.ofFn c) = k then
          ∑ v : Fin M → Bool, cont (stopOut (List.ofFn c)) (List.ofFn v) a else 0)]
    rw [Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : stopTime (padZero u) = k
    · simp only [hu, ite_true]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hst : stopTime (List.ofFn (splitR (u, w))) = k := (hiffR u w).mpr hu
      simp only [hst, ite_true]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hout := (hprefix (padZero u) (List.ofFn (splitR (u, w))) (hpad_len u) (by simp)
        (by rw [hu, htake_splitR, htake_pad])).2
      rw [hout]
    · simp only [hu, ite_false]
      refine Finset.sum_eq_zero fun w _ => ?_
      simp [(hiffR u w).not.mpr hu]
  rw [hsumL, hsumR]

/-- Iterated stopping-time sampler collecting `t` sequential outputs from a single coin tape `r`. -/
def iterateStopping (S : ℕ) (stopOut : List Bool → List Bool) (stopTime : List Bool → ℕ) :
    ℕ → List Bool → List (List Bool)
  | 0, _ => []
  | t + 1, r =>
    let y := stopOut (r.take S)
    let k := stopTime (r.take S)
    y :: iterateStopping S stopOut stopTime t (r.drop k)

@[simp] theorem iterateStopping_zero (S : ℕ) (stopOut : List Bool → List Bool)
    (stopTime : List Bool → ℕ) (r : List Bool) :
    iterateStopping S stopOut stopTime 0 r = [] := by rfl

@[simp] theorem iterateStopping_succ (S : ℕ) (stopOut : List Bool → List Bool)
    (stopTime : List Bool → ℕ) (t : ℕ) (r : List Bool) :
    iterateStopping S stopOut stopTime (t + 1) r =
      stopOut (r.take S) ::
        iterateStopping S stopOut stopTime t (r.drop (stopTime (r.take S))) := by
  rfl

private theorem iterateStopping_eq_take (S : ℕ)
    (stopOut : List Bool → List Bool) (stopTime : List Bool → ℕ)
    (htime_le : ∀ c : List Bool, c.length = S → stopTime c ≤ S) :
    ∀ (t : ℕ) (r₁ r₂ : List Bool), r₁.take (t * S) = r₂.take (t * S) →
      t * S ≤ r₁.length → t * S ≤ r₂.length →
      iterateStopping S stopOut stopTime t r₁ = iterateStopping S stopOut stopTime t r₂ := by
  intro t
  induction t with
  | zero => intro _ _ _ _ _; rfl
  | succ t ih =>
    intro r₁ r₂ htake hlen₁ hlen₂
    have hS_le : S ≤ (t + 1) * S := by nlinarith
    have htakeS : r₁.take S = r₂.take S := by
      have := congrArg (List.take S) htake
      rwa [List.take_take, List.take_take, Nat.min_eq_left hS_le] at this
    simp only [iterateStopping, htakeS]
    congr 1
    set k := stopTime (r₂.take S)
    have hkS : k ≤ S := htime_le _ (by rw [List.length_take, Nat.min_eq_left (by omega)])
    have hmul : (t + 1) * S = t * S + S := by ring
    refine ih (r₁.drop k) (r₂.drop k) ?_ (by simp; omega) (by simp; omega)
    have h1 : (r₁.drop k).take (t * S) = ((r₁.take ((t + 1) * S)).drop k).take (t * S) := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    have h2 : (r₂.drop k).take (t * S) = ((r₂.take ((t + 1) * S)).drop k).take (t * S) := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rw [h1, h2, htake]

/-- `t`-fold i.i.d. list distribution of a `PMF α`. -/
noncomputable def iidListPMF {α : Type*} (μ : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | t + 1 => μ.bind fun y => (iidListPMF μ t).map (y :: ·)

@[simp] theorem iidListPMF_zero {α : Type*} (μ : PMF α) :
    iidListPMF μ 0 = PMF.pure [] := by rfl

@[simp] theorem iidListPMF_succ {α : Type*} (μ : PMF α) (t : ℕ) :
    iidListPMF μ (t + 1) = μ.bind fun y => (iidListPMF μ t).map (y :: ·) := by rfl

/-- **Exact i.i.d. distribution of `t` sequential stopping-time trials**: running `iterateStopping`
for `t` trials on `BitString.uniformList (t * S + extra)` produces the exact `t`-fold i.i.d.
distribution `iidListPMF ((BitString.uniformList S).map stopOut) t`. -/
theorem iterateStopping_dist (S extra : ℕ)
    (stopOut : List Bool → List Bool) (stopTime : List Bool → ℕ)
    (htime_le : ∀ c : List Bool, c.length = S → stopTime c ≤ S)
    (hprefix : ∀ c c' : List Bool, c.length = S → c'.length = S →
      c'.take (stopTime c) = c.take (stopTime c) →
      stopTime c' = stopTime c ∧ stopOut c' = stopOut c)
    (t : ℕ) :
    (BitString.uniformList (t * S + extra)).map (iterateStopping S stopOut stopTime t) =
      iidListPMF ((BitString.uniformList S).map stopOut) t := by
  have haux : ∀ m : ℕ,
      (BitString.uniformList (m * S)).map (iterateStopping S stopOut stopTime m) =
        iidListPMF ((BitString.uniformList S).map stopOut) m := by
    intro m
    induction m with
    | zero => simp [iterateStopping, iidListPMF]
    | succ m ih =>
      rw [show (m + 1) * S = S + m * S by ring]
      change (BitString.uniformList (S + m * S)).bind (fun r =>
        PMF.pure (stopOut (r.take S) ::
          iterateStopping S stopOut stopTime m (r.drop (stopTime (r.take S))))) = _
      have hstep := uniformList_bind_stopping S (m * S) stopOut stopTime htime_le hprefix
        (fun y rest => PMF.pure (y :: iterateStopping S stopOut stopTime m (rest.take (m * S))))
        (fun y r₁ r₂ h => by rw [h])
      have hLHS_eq :
          (BitString.uniformList (S + m * S)).bind (fun r =>
            PMF.pure (stopOut (r.take S) ::
              iterateStopping S stopOut stopTime m (r.drop (stopTime (r.take S))))) =
          (BitString.uniformList (S + m * S)).bind (fun r =>
            PMF.pure (stopOut (r.take S) ::
              iterateStopping S stopOut stopTime m
                ((r.drop (stopTime (r.take S))).take (m * S)))) := by
        refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
        have hlen := BitString.length_of_mem_support_uniformList hr
        have hk : stopTime (r.take S) ≤ S :=
          htime_le _ (by rw [List.length_take, Nat.min_eq_left (by omega)])
        have hdrop_len : m * S ≤ (r.drop (stopTime (r.take S))).length := by simp [hlen]; omega
        congr 2
        exact iterateStopping_eq_take S stopOut stopTime htime_le m _ _
          (by rw [List.take_take, Nat.min_self]) hdrop_len
          (by rw [List.length_take, Nat.min_eq_left hdrop_len])
      rw [hLHS_eq, hstep]
      simp only [iidListPMF]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun y _ => ?_
      rw [← ih, PMF.map_comp]
      change (BitString.uniformList (m * S)).bind (fun rest =>
        PMF.pure (y :: iterateStopping S stopOut stopTime m (rest.take (m * S)))) =
        (BitString.uniformList (m * S)).bind fun rest =>
          PMF.pure (y :: iterateStopping S stopOut stopTime m rest)
      refine Probability.PMF.bind_congr_on_support _ _ _ fun rest hrest => ?_
      rw [← BitString.length_of_mem_support_uniformList hrest, List.take_length]
  rw [← haux t]
  have htake_eq : (BitString.uniformList (t * S + extra)).map
      (iterateStopping S stopOut stopTime t) =
      (BitString.uniformList (t * S + extra)).map
        (fun r => iterateStopping S stopOut stopTime t (r.take (t * S))) := by
    ext y
    simp only [PMF.map_apply]
    refine tsum_congr fun r => ?_
    by_cases hr : r ∈ (BitString.uniformList (t * S + extra)).support
    · have hlen := BitString.length_of_mem_support_uniformList hr
      have heq := iterateStopping_eq_take S stopOut stopTime htime_le t r (r.take (t * S))
        (by rw [List.take_take, Nat.min_self]) (by omega)
        (by rw [List.length_take, Nat.min_eq_left (by omega)])
      rw [heq]
    · have h0 : BitString.uniformList (t * S + extra) r = 0 :=
        not_not.mp ((PMF.mem_support_iff _ _).not.mp hr)
      simp [h0]
  rw [htake_eq, ← BitString.uniformList_take (show t * S ≤ t * S + extra by omega), PMF.map_comp]
  rfl

end Papers.lipics_icalp_2021_94
