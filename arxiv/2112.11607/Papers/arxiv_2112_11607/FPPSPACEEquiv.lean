module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11607.ComplexityClasses
import Papers.arxiv_2112_11607.BennettPebble
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SpaceInTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Equivalence of Iterated Bijections and `FP/PSPACE` (Section 4)

This module proves **Theorem 13 (`thm:FPPS`)** of Eppstein (arXiv:2112.11607):

$$ \mathrm{IB} = \mathrm{FP}_{\mathrm{PSPACE}}. $$

The inclusion `IB_canon ⊆ FP_PSPACE` is already proved in `ComplexityClasses.lean`
(`obs_fp_pspace`). For the reverse inclusion `FP_PSPACE ⊆ IB_canon`, given any
`f ∈ FP_PSPACE` we extract a deterministic space-bounded multi-tape Turing machine `tm`
computing `f` within polynomial space `s(|x|)` and time `≤ 2 ^ d(|x|)` (via
`ComputableInTimeAndSpace.exists_time_two_pow`), encode its finite configurations in fixed width
`M = 2 * W + 1`, and simulate `2 ^ d` steps of `tm` reversibly using Bennett's self-inverse
pebble game (`bennettStep`, backed by `BennettPebble.lean`) on `d` base-3 counter trits and `d + 2`
registers of `M` bits in `3 ^ d` iterations of a single polynomial-time invertible bijection.

## Main results

* `Papers.arxiv_2112_11607.thm_FPPS`: **Theorem 13 (`thm:FPPS`)** — `IB_canon = FP_PSPACE`.
-/

namespace Papers.arxiv_2112_11607

open Turing Turing.MultiTapeTM Cslib

/-! ### Deterministic `MultiTapeTM` finite step and bounded padded code -/

section DeterministicTM

variable {k : ℕ} {State : Type} [Finite State] (tm : MultiTapeTM k Bool State)

/-- Deterministic step function on `FiniteCfg`, keeping halted configurations fixed. -/
private noncomputable def finiteStep (c : FiniteCfg k Bool State) : FiniteCfg k Bool State :=
  match c.state with
  | none => c
  | some q => c.step (tm.tr q c.inputSymbol c.workTapeSymbols)

omit [Finite State] in
private theorem finiteStep_input (c : FiniteCfg k Bool State) :
    (finiteStep tm c).input = c.input := by
  unfold finiteStep
  cases c.state <;> rfl

omit [Finite State] in
private theorem finiteStep_represents {c : FiniteCfg k Bool State}
    {cfg : Cfg k Bool State c.input} (h : c.Represents cfg) :
    (finiteStep tm c).Represents
      (cast (congrArg (Cfg k Bool State) (finiteStep_input tm c).symm) (tm.step cfg)) := by
  cases hst : c.state with
  | none =>
    have hfin : finiteStep tm c = c := by unfold finiteStep; rw [hst]
    have hcfg : cfg.state = none := h.state.symm.trans hst
    have hstep_eq : tm.step cfg = cfg := MultiTapeTM.step_of_halt hcfg
    have htr : ∀ {c' : FiniteCfg k Bool State} (heq : c' = c) (hi : c'.input = c.input),
        c'.Represents (cast (congrArg (Cfg k Bool State) hi.symm) cfg) := by
      intro c' heq hi; subst heq; exact h
    rw [hstep_eq]
    exact htr hfin (finiteStep_input tm c)
  | some q =>
    have hfin : finiteStep tm c = c.step (tm.tr q c.inputSymbol c.workTapeSymbols) := by
      unfold finiteStep; rw [hst]
    have hcfg : cfg.state = some q := h.state.symm.trans hst
    have hst_eq : tm.step cfg = (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg :=
      MultiTapeTM.step_of_state hcfg
    rw [hst_eq, ← h.inputSymbol, ← h.workTapeSymbols]
    have hres := h.step (tm.tr q c.inputSymbol c.workTapeSymbols)
    have htr : ∀ {c' : FiniteCfg k Bool State}
        (heq : c' = c.step (tm.tr q c.inputSymbol c.workTapeSymbols)) (hi : c'.input = c.input),
        c'.Represents (cast (congrArg (Cfg k Bool State) hi.symm)
          ((tm.tr q c.inputSymbol c.workTapeSymbols).apply cfg)) := by
      intro c' heq hi; subst heq; exact hres
    exact htr hfin (finiteStep_input tm c)

omit [Finite State] in
private theorem finiteStep_iterate_input (x : List Bool) (t : ℕ) :
    ((finiteStep tm)^[t] (FiniteCfg.init tm.q₀ x)).input = x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', finiteStep_input]
    exact ih

omit [Finite State] in
private theorem finiteStep_iterate_represents (x : List Bool) (t : ℕ) :
    ((finiteStep tm)^[t] (FiniteCfg.init tm.q₀ x)).Represents
      (cast (by rw [finiteStep_iterate_input tm x t]) (tm.runFrom (tm.initCfg x) t)) := by
  induction t with
  | zero => exact FiniteCfg.represents_init tm.q₀ x
  | succ t ih =>
    have hcast : ∀ {a b : List Bool} (hab : a = b) (cfg : Cfg k Bool State b),
        tm.step (cast (congrArg (Cfg k Bool State) hab.symm) cfg) =
          cast (congrArg (Cfg k Bool State) hab.symm) (tm.step cfg) := by
      intro a b hab cfg; subst hab; rfl
    have hcast2 : ∀ {a b c : List Bool} (h1 : a = b) (h2 : b = c) (cfg : Cfg k Bool State c),
        cast (congrArg (Cfg k Bool State) h1.symm)
          (cast (congrArg (Cfg k Bool State) h2.symm) cfg) =
          cast (congrArg (Cfg k Bool State) (h1.trans h2).symm) cfg := by
      intro a b c h1 h2 cfg; subst h1; subst h2; rfl
    have hstep := finiteStep_represents tm ih
    rw [hcast (finiteStep_iterate_input tm x t),
      hcast2 (finiteStep_input tm _) (finiteStep_iterate_input tm x t)] at hstep
    have hrun : tm.step (tm.runFrom (tm.initCfg x) t) = tm.runFrom (tm.initCfg x) (t + 1) :=
      (Function.iterate_succ_apply' tm.step t (tm.initCfg x)).symm
    have hfin : finiteStep tm ((finiteStep tm)^[t] (FiniteCfg.init tm.q₀ x)) =
        (finiteStep tm)^[t + 1] (FiniteCfg.init tm.q₀ x) :=
      (Function.iterate_succ_apply' (finiteStep tm) t (FiniteCfg.init tm.q₀ x)).symm
    have htransfer : ∀ {c₁ c₂ : FiniteCfg k Bool State} (hc : c₁ = c₂)
        {g₁ g₂ : Cfg k Bool State x} (hg : g₁ = g₂)
        (h1 : c₁.input = x) (h2 : c₂.input = x),
        c₁.Represents (cast (congrArg (Cfg k Bool State) h1.symm) g₁) →
        c₂.Represents (cast (congrArg (Cfg k Bool State) h2.symm) g₂) := by
      intro c₁ c₂ hc g₁ g₂ hg h1 h2 h; subst hc; subst hg; exact h
    exact htransfer hfin hrun
      ((finiteStep_input tm _).trans (finiteStep_iterate_input tm x t))
      (finiteStep_iterate_input tm x (t + 1)) hstep

omit [Finite State] in
private theorem finiteStep_iterate_output (x : List Bool) (t : ℕ) :
    ((finiteStep tm)^[t] (FiniteCfg.init tm.q₀ x)).output =
      (tm.runFrom (tm.initCfg x) t).output := by
  have hrep := finiteStep_iterate_represents tm x t
  have hout := hrep.output
  have hcast_out : ∀ {a b : List Bool} (hab : a = b) (cfg : Cfg k Bool State b),
      (cast (congrArg (Cfg k Bool State) hab.symm) cfg).output = cfg.output := by
    intro a b hab cfg; subst hab; rfl
  exact hout.trans (hcast_out (finiteStep_iterate_input tm x t) _)

omit [Finite State] in
private theorem output_length_mono (x : List Bool) {t1 t2 : ℕ} (h : t1 ≤ t2) :
    (tm.runFrom (tm.initCfg x) t1).output.length ≤
      (tm.runFrom (tm.initCfg x) t2).output.length := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => simp
  | succ d ih =>
    refine ih.trans ?_
    have hrun : tm.runFrom (tm.initCfg x) (t1 + (d + 1)) =
        tm.step (tm.runFrom (tm.initCfg x) (t1 + d)) := by
      rw [show t1 + (d + 1) = (t1 + d) + 1 by omega]
      exact Function.iterate_succ_apply' tm.step (t1 + d) (tm.initCfg x)
    rw [hrun]
    set cfg := tm.runFrom (tm.initCfg x) (t1 + d)
    cases hq : cfg.state with
    | none => rw [MultiTapeTM.step_of_halt hq]
    | some q =>
      rw [MultiTapeTM.step_of_state hq]
      simp [Action.apply]

/-- Linear upper bound on `encFiniteCfg` length along any space-`s`, output-`s` run of `tm`. -/
private noncomputable def cfgLengthBound (k : ℕ) (State : Type*) (n s : ℕ) : ℕ :=
  (12 + 2 * Nat.card (Option State) + 200 * k) * (n + s + 1)

private theorem length_encFiniteCfg_finiteStep_le {x y : List Bool} {T s : ℕ}
    (hcomp : tm.ComputesInTimeAndSpace x y T s) (hy : y.length ≤ s) (t : ℕ) :
    (encFiniteCfg ((finiteStep tm)^[t] (FiniteCfg.init tm.q₀ x))).length ≤
      cfgLengthBound k State x.length s := by
  set fin := (finiteStep tm)^[t] (FiniteCfg.init tm.q₀ x)
  have hrep := finiteStep_iterate_represents tm x t
  have hin : fin.input = x := finiteStep_iterate_input tm x t
  have hout : fin.output.length ≤ s := by
    rw [finiteStep_iterate_output tm x t]
    obtain ⟨u, hu, huy⟩ := hcomp.1
    rcases le_or_gt t u with htu | htu
    · exact (output_length_mono tm x htu).trans (by rw [huy]; exact hy)
    · rw [MultiTapeTM.runFrom_eq_of_halt tm _ htu.le hu, huy]; exact hy
  let p := MultiTapeNTM.ComputationPath.ofDeterministic tm x t
  have hspace : MultiTapeNTM.RunPath.space p.toRunPath ≤ s := hcomp.2.2 p
  have htape (tape : Fin k) : (fin.workTapes tape).spaceUsed ≤ 4 * s + 1 := by
    have hle : MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath tape ≤ s :=
      (Finset.single_le_sum (f := fun i => MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ tape)).trans hspace
    obtain ⟨hhead, hcells⟩ := MultiTapeNTM.RunPath.natAbs_lt_spaceUsedByTape p.toRunPath
      (fun i z => by rw [p.head_eq]; rfl) (fun i => by rw [p.head_eq]; rfl) tape
    have hlast : p.toRunPath.last = tm.runFrom (tm.initCfg x) t := by
      change (MultiTapeNTM.ComputationPath.ofDeterministic tm x t).last = _
      exact MultiTapeTM.computationPath_last_eq_runFrom _
    have hwt : (fin.workTapes tape).Represents ((tm.runFrom (tm.initCfg x) t).workTapes tape)
        ((tm.runFrom (tm.initCfg x) t).workTapePos tape) := by
      have h := hrep.workTapes tape
      have hcast_wt : ∀ {a b : List Bool} (hab : a = b) (cfg : Cfg k Bool State b),
          (cast (congrArg (Cfg k Bool State) hab.symm) cfg).workTapes tape = cfg.workTapes tape ∧
          (cast (congrArg (Cfg k Bool State) hab.symm) cfg).workTapePos tape =
            cfg.workTapePos tape := by
        intro a b hab cfg; subst hab; exact ⟨rfl, rfl⟩
      obtain ⟨hw1, hw2⟩ := hcast_wt hin (tm.runFrom (tm.initCfg x) t)
      rwa [hw1, hw2] at h
    rw [hlast] at hhead hcells
    exact hwt.spaceUsed_le (hhead.trans_le hle) fun z hz => (hcells z hz).trans_le hle
  have hwork : (encPi (encBiTape encBool) fin.workTapes).length ≤
      k * (2 * (12 * (4 * s + 1)) + 1) := by
    simpa using length_encPi_le (encBiTape encBool) fin.workTapes fun tape =>
      (length_encBiTape_le encBool _ (bound := 1) (by simp)).trans
        (by have := htape tape; nlinarith)
  have hcontrol := length_encFinite_lt fin.state
  have hpos : fin.inputPos.val ≤ x.length + 1 := by
    have hlen : fin.input.length = x.length := congrArg List.length hin
    have := fin.inputPos.isLt
    omega
  have hw : 2 * (encPi (encBiTape encBool) fin.workTapes).length ≤
      200 * k * (x.length + s + 1) := by nlinarith
  have hc : 2 * (encFinite (Option State) fin.state).length + 2 ≤
      2 * Nat.card (Option State) * (x.length + s + 1) := by nlinarith
  unfold cfgLengthBound
  simp only [encFiniteCfg_apply, length_encPair, encBits, Function.Embedding.refl_apply,
    encUnary_apply, List.length_replicate, hin]
  nlinarith

/-- Polynomial-time computability of `finiteStep tm`. -/
private theorem computableInPolyTime_finiteStep :
    ComputableInPolyTime (finiteStep tm) encFiniteCfg encFiniteCfg := by
  classical
  let key (c : FiniteCfg k Bool State) :
      Option State × Option Bool × (Fin k → Option Bool) :=
    (c.state, c.inputSymbol, c.workTapeSymbols)
  let branch (tag : Option State × Option Bool × (Fin k → Option Bool))
      (c : FiniteCfg k Bool State) : FiniteCfg k Bool State :=
    match tag.1 with
    | none => c
    | some q => c.step (tm.tr q tag.2.1 tag.2.2)
  have heq : finiteStep tm = fun c => branch (key c) c := by funext c; rfl
  rw [heq]
  refine ComputableInPolyTime.finite_cases
    (tagEncoding := encPair (encFinite _) (encPair (encFinEnum _) (encFinEnum _))) ?_ fun tag => ?_
  · exact ComputableInPolyTime.finiteCfg_state.prod
      (ComputableInPolyTime.finiteCfg_inputSymbol.prod
        ComputableInPolyTime.finiteCfg_workTapeSymbols)
  · rcases tag with ⟨_ | q, sym, work⟩
    · exact ComputableInPolyTime.id'
    · exact ComputableInPolyTime.finiteCfg_step (tm.tr q sym work)

/-- Fixed-width padded one-step map on `2 * W + 1`-bit configuration codes. -/
private noncomputable def stepCode (W : ℕ) (word : List Bool) : List Bool :=
  let c : FiniteCfg k Bool State := MultiTapeTM.decodeFiniteCfg (unframe word)
  let next := encFiniteCfg (finiteStep tm c)
  if next.length ≤ W then Cslib.BitString.padWord W next else List.replicate (2 * W + 1) false

private theorem length_stepCode (W : ℕ) (word : List Bool) :
    (stepCode tm W word).length = 2 * W + 1 := by
  unfold stepCode
  dsimp only
  split_ifs with h
  · exact Cslib.BitString.length_padWord h
  · exact List.length_replicate

private theorem stepCode_padWord {W : ℕ} {c : FiniteCfg k Bool State}
    (hnext : (encFiniteCfg (finiteStep tm c)).length ≤ W) :
    stepCode tm W (Cslib.BitString.padWord W (encFiniteCfg c)) =
      Cslib.BitString.padWord W (encFiniteCfg (finiteStep tm c)) := by
  unfold stepCode
  simp only [Cslib.BitString.padWord, unframe_frame_append,
    MultiTapeTM.decodeFiniteCfg_encFiniteCfg, hnext, ↓reduceIte]

private theorem stepCode_iterate_padWord {x y : List Bool} {T s W : ℕ}
    (hcomp : tm.ComputesInTimeAndSpace x y T s) (hy : y.length ≤ s)
    (hW : cfgLengthBound k State x.length s ≤ W) (t : ℕ) :
    (stepCode tm W)^[t]
        (Cslib.BitString.padWord W (encFiniteCfg (FiniteCfg.init (k := k) tm.q₀ x))) =
      Cslib.BitString.padWord W
        (encFiniteCfg ((finiteStep tm)^[t] (FiniteCfg.init (k := k) tm.q₀ x))) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    have hlen := (length_encFiniteCfg_finiteStep_le tm hcomp hy (t + 1)).trans hW
    rw [Function.iterate_succ_apply'] at hlen
    exact stepCode_padWord tm hlen

private theorem computableInPolyTime_stepCode :
    ComputableInPolyTime (fun p : ℕ × List Bool => stepCode tm p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have hW := ComputableInPolyTime.fst encUnary encBits
  have hw := ComputableInPolyTime.snd encUnary encBits
  have hc : ComputableInPolyTime (fun p : ℕ × List Bool =>
      MultiTapeTM.decodeFiniteCfg (k := k) (State := State) (unframe p.2))
      (encPair encUnary encBits) encFiniteCfg :=
    ComputableInPolyTime.decodeFiniteCfg.comp (ComputableInPolyTime.unframe.comp hw)
  have hnext_cfg := (computableInPolyTime_finiteStep tm).comp hc
  have hnext : ComputableInPolyTime (fun p : ℕ × List Bool =>
      encFiniteCfg (finiteStep tm (MultiTapeTM.decodeFiniteCfg (unframe p.2))))
      (encPair encUnary encBits) encBits :=
    hnext_cfg.of_enc_eq fun _ => rfl
  have hle := ComputableInPolyTime.unary_le.comp
    ((ComputableInPolyTime.length_bits.comp hnext).prod hW)
  have hpad := ComputableInPolyTime.bitsPadWord hW hnext
  have hzero := (ComputableInPolyTime.bitsReplicate false).comp
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (.const 2) hW) (.const 1))
  refine (ComputableInPolyTime.ite hle hpad hzero).of_enc_eq fun p => ?_
  unfold stepCode
  dsimp only [Function.comp_def]
  simp only [decide_eq_true_eq]

/-! ### Global poly-time invertible bijection `bennettStep` -/

/-- State encoding of Bennett's pebble game:
`encPair (encPair encUnary encUnary) encBits ((W, d), trits ++ flatRegs)` where `trits` has length
`2 * d` (valid base-3 digits) and `flatRegs` has length `(d + 2) * (2 * W + 1)`. -/
private noncomputable def bennettStep (s : List Bool) : List Bool :=
  let D := Decoder.pair (Decoder.pair Decoder.unary Decoder.unary) Decoder.bits
  let p := D.decode s
  let W := p.1.1
  let d := p.1.2
  let body := p.2
  let M := 2 * W + 1
  if decide (encPair (encPair encUnary encUnary) encBits ((W, d), body) = s) &&
      decide (body.length = 2 * d + (d + 2) * M) &&
      isValidTrits (body.take (2 * d)) then
    let trits := body.take (2 * d)
    let regs := body.drop (2 * d)
    let slot := decodeSlot trits 0 1 2
    let regs' := xorReg (stepCode tm W) M slot.1 slot.2 regs
    encPair (encPair encUnary encUnary) encBits ((W, d), incTrits trits ++ regs')
  else s

/-- Explicit two-sided inverse of `bennettStep tm`. -/
private noncomputable def bennettStepInv (s : List Bool) : List Bool :=
  let D := Decoder.pair (Decoder.pair Decoder.unary Decoder.unary) Decoder.bits
  let p := D.decode s
  let W := p.1.1
  let d := p.1.2
  let body := p.2
  let M := 2 * W + 1
  if decide (encPair (encPair encUnary encUnary) encBits ((W, d), body) = s) &&
      decide (body.length = 2 * d + (d + 2) * M) &&
      isValidTrits (body.take (2 * d)) then
    let trits := body.take (2 * d)
    let regs := body.drop (2 * d)
    let trits' := decTrits trits
    let slot := decodeSlot trits' 0 1 2
    let regs' := xorReg (stepCode tm W) M slot.1 slot.2 regs
    encPair (encPair encUnary encUnary) encBits ((W, d), trits' ++ regs')
  else s

private theorem bennettStep_encPair (W d : ℕ) (trits regs : List Bool)
    (htlen : trits.length = 2 * d) (hval : isValidTrits trits = true)
    (hrlen : regs.length = (d + 2) * (2 * W + 1)) :
    bennettStep tm (encPair (encPair encUnary encUnary) encBits ((W, d), trits ++ regs)) =
      encPair (encPair encUnary encUnary) encBits
        ((W, d), (bennettCore (stepCode tm W) (2 * W + 1) 0 1 2 (trits, regs)).1 ++
          (bennettCore (stepCode tm W) (2 * W + 1) 0 1 2 (trits, regs)).2) := by
  unfold bennettStep; rw [bennettCore_def]
  have hdec := (Decoder.pair (Decoder.pair Decoder.unary Decoder.unary) Decoder.bits).decode_enc
    ((W, d), trits ++ regs)
  have hlen : (trits ++ regs).length = 2 * d + (d + 2) * (2 * W + 1) := by
    rw [List.length_append, htlen, hrlen]
  have ht : (trits ++ regs).take (2 * d) = trits := List.take_left' htlen
  have hr : (trits ++ regs).drop (2 * d) = regs := List.drop_left' htlen
  simp only [hdec, decide_true, hlen, Bool.and_self, ht, hval, ↓reduceIte, hr]

private theorem bennettStepInv_encPair (W d : ℕ) (trits regs : List Bool)
    (htlen : trits.length = 2 * d) (hval : isValidTrits trits = true)
    (hrlen : regs.length = (d + 2) * (2 * W + 1)) :
    bennettStepInv tm (encPair (encPair encUnary encUnary) encBits ((W, d), trits ++ regs)) =
      let trits' := decTrits trits
      let slot := decodeSlot trits' 0 1 2
      encPair (encPair encUnary encUnary) encBits
        ((W, d), trits' ++ xorReg (stepCode tm W) (2 * W + 1) slot.1 slot.2 regs) := by
  unfold bennettStepInv
  have hdec := (Decoder.pair (Decoder.pair Decoder.unary Decoder.unary) Decoder.bits).decode_enc
    ((W, d), trits ++ regs)
  have hlen : (trits ++ regs).length = 2 * d + (d + 2) * (2 * W + 1) := by
    rw [List.length_append, htlen, hrlen]
  have ht : (trits ++ regs).take (2 * d) = trits := List.take_left' htlen
  have hr : (trits ++ regs).drop (2 * d) = regs := List.drop_left' htlen
  simp only [hdec, decide_true, hlen, Bool.and_self, ht, hval, ↓reduceIte, hr]

private theorem length_bennettStep (s : List Bool) :
    (bennettStep tm s).length = s.length := by
  unfold bennettStep; dsimp only
  split_ifs with hc
  · have hc1 := ((Bool.and_eq_true _ _).mp hc).1
    have hpair := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc1).1
    have hblen := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc1).2
    set D := Decoder.pair (Decoder.pair Decoder.unary Decoder.unary) Decoder.bits
    set W := (D.decode s).1.1
    set d := (D.decode s).1.2
    set body := (D.decode s).2
    have htlen : (body.take (2 * d)).length = 2 * d := by simp [hblen]
    have hrlen : (body.drop (2 * d)).length = (d + 2) * (2 * W + 1) := by simp [hblen]
    have hslot := decodeSlot_bounds (body.take (2 * d)) 0 1 2 (by decide) (by decide) (by decide)
    rw [htlen, show 2 * d / 2 = d by omega] at hslot
    have hr'len : (xorReg (stepCode tm W) (2 * W + 1) (decodeSlot (body.take (2 * d)) 0 1 2).1
        (decodeSlot (body.take (2 * d)) 0 1 2).2 (body.drop (2 * d))).length =
        (d + 2) * (2 * W + 1) :=
      length_xorReg (length_stepCode tm W) hrlen (by omega)
    conv_rhs => rw [← hpair]
    simp only [length_encPair, encBits_apply, List.length_append, length_incTrits, htlen, hr'len,
      hblen]
  · rfl

private theorem bennettStepInv_bennettStep (s : List Bool) :
    bennettStepInv tm (bennettStep tm s) = s := by
  unfold bennettStep; dsimp only
  set D := Decoder.pair (Decoder.pair Decoder.unary Decoder.unary) Decoder.bits
  by_cases hc :
      (decide (encPair (encPair encUnary encUnary) encBits (((D.decode s).1.1, (D.decode s).1.2),
        (D.decode s).2) = s) &&
       decide ((D.decode s).2.length = 2 * (D.decode s).1.2 +
        ((D.decode s).1.2 + 2) * (2 * (D.decode s).1.1 + 1)) &&
       isValidTrits ((D.decode s).2.take (2 * (D.decode s).1.2))) = true
  · simp only [hc, ↓reduceIte]
    have hc1 := ((Bool.and_eq_true _ _).mp hc).1
    have hval := ((Bool.and_eq_true _ _).mp hc).2
    have hpair := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc1).1
    have hblen := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc1).2
    set W := (D.decode s).1.1
    set d := (D.decode s).1.2
    set body := (D.decode s).2
    set trits := body.take (2 * d)
    set regs := body.drop (2 * d)
    have htlen : trits.length = 2 * d := by simp [trits, hblen]
    have hrlen : regs.length = (d + 2) * (2 * W + 1) := by simp [regs, hblen]
    have hslot := decodeSlot_bounds trits 0 1 2 (by decide) (by decide) (by decide)
    rw [htlen, show 2 * d / 2 = d by omega] at hslot
    have hr'len : (xorReg (stepCode tm W) (2 * W + 1) (decodeSlot trits 0 1 2).1
        (decodeSlot trits 0 1 2).2 regs).length = (d + 2) * (2 * W + 1) :=
      length_xorReg (length_stepCode tm W) hrlen (by omega)
    rw [bennettStepInv_encPair tm W d (incTrits trits) _ (by rw [length_incTrits, htlen])
      (isValidTrits_incTrits hval) hr'len]
    dsimp only
    rw [decTrits_incTrits hval, xorReg_invol (length_stepCode tm W) hrlen (by omega) (by omega)
      hslot.2.2, List.take_append_drop]
    exact hpair
  · have hcf := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    dsimp only [D] at hcf
    unfold bennettStepInv; dsimp only
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]

private theorem bennettStep_bennettStepInv (s : List Bool) :
    bennettStep tm (bennettStepInv tm s) = s := by
  unfold bennettStepInv; dsimp only
  set D := Decoder.pair (Decoder.pair Decoder.unary Decoder.unary) Decoder.bits
  by_cases hc :
      (decide (encPair (encPair encUnary encUnary) encBits (((D.decode s).1.1, (D.decode s).1.2),
        (D.decode s).2) = s) &&
       decide ((D.decode s).2.length = 2 * (D.decode s).1.2 +
        ((D.decode s).1.2 + 2) * (2 * (D.decode s).1.1 + 1)) &&
       isValidTrits ((D.decode s).2.take (2 * (D.decode s).1.2))) = true
  · simp only [hc, ↓reduceIte]
    have hc1 := ((Bool.and_eq_true _ _).mp hc).1
    have hval := ((Bool.and_eq_true _ _).mp hc).2
    have hpair := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc1).1
    have hblen := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc1).2
    set W := (D.decode s).1.1
    set d := (D.decode s).1.2
    set body := (D.decode s).2
    set trits := body.take (2 * d)
    set regs := body.drop (2 * d)
    have htlen : trits.length = 2 * d := by simp [trits, hblen]
    have hrlen : regs.length = (d + 2) * (2 * W + 1) := by simp [regs, hblen]
    have htr'len : (decTrits trits).length = 2 * d := by rw [length_decTrits, htlen]
    have hslot := decodeSlot_bounds (decTrits trits) 0 1 2 (by decide) (by decide) (by decide)
    rw [htr'len, show 2 * d / 2 = d by omega] at hslot
    have hr'len : (xorReg (stepCode tm W) (2 * W + 1) (decodeSlot (decTrits trits) 0 1 2).1
        (decodeSlot (decTrits trits) 0 1 2).2 regs).length = (d + 2) * (2 * W + 1) :=
      length_xorReg (length_stepCode tm W) hrlen (by omega)
    rw [bennettStep_encPair tm W d (decTrits trits) _ htr'len (isValidTrits_decTrits hval) hr'len]
    rw [bennettCore_def]; dsimp only
    rw [incTrits_decTrits hval, xorReg_invol (length_stepCode tm W) hrlen (by omega) (by omega)
      hslot.2.2, List.take_append_drop]
    exact hpair
  · have hcf := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    dsimp only [D] at hcf
    unfold bennettStep; dsimp only
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]

private theorem computableInPolyTime_bennettLift (isInv : Bool) :
    ComputableInPolyTime (if isInv then bennettStepInv tm else bennettStep tm) encBits encBits := by
  let D := Decoder.pair (Decoder.pair Decoder.unary Decoder.unary) Decoder.bits
  have hD : ComputableInPolyTime D.decode encBits
      (encPair (encPair encUnary encUnary) encBits) := D.computableInPolyTime
  have hWd := (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits).comp hD
  have hW := (ComputableInPolyTime.fst encUnary encUnary).comp hWd
  have hd := (ComputableInPolyTime.snd encUnary encUnary).comp hWd
  have hbody := (ComputableInPolyTime.snd (encPair encUnary encUnary) encBits).comp hD
  have hre : ComputableInPolyTime
      (fun s => encPair (encPair encUnary encUnary) encBits
        (((D.decode s).1.1, (D.decode s).1.2), (D.decode s).2)) encBits encBits :=
    (ComputableInPolyTime.of_eq
      (f := encPair (encPair encUnary encUnary) encBits) (encOut := encBits) fun _ => rfl).comp
      ((hW.prod hd).prod hbody)
  have heq := ComputableInPolyTime.decide_eq' hre .id'
  have hM := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (.const 2) hW) (.const 1)
  have h2d := ComputableInPolyTime.unary_mul' (.const 2) hd
  have hexpLen := ComputableInPolyTime.unary_add' h2d
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add' hd (.const 2)) hM)
  have hlenOk := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_bits.comp hbody) hexpLen
  have htrits := ComputableInPolyTime.bitsTakeWithInput hbody h2d
  have hregs := ComputableInPolyTime.bitsDropWithInput hbody h2d
  have hval := computableInPolyTime_isValidTrits_of_len.comp (hd.prod htrits)
  have hcond := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (heq.prod hlenOk)).prod hval)
  cases isInv with
  | true =>
    have htrits_slot := computableInPolyTime_decTrits.comp htrits
    have hslot := computableInPolyTime_decodeSlot.comp htrits_slot
    have hsrc := (ComputableInPolyTime.fst encUnary encUnary).comp hslot
    have hdst := (ComputableInPolyTime.snd encUnary encUnary).comp hslot
    have hsrcOff := ComputableInPolyTime.unary_mul' hsrc hM
    have hdstOff := ComputableInPolyTime.unary_mul' hdst hM
    have hdstOff1 := ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add' hdst (.const 1)) hM
    have hregSrc := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hregs hsrcOff) hM
    have hregDst := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hregs hdstOff) hM
    have hstepSrc := (computableInPolyTime_stepCode tm).comp (hW.prod hregSrc)
    have hxor := ComputableInPolyTime.bitsZipWithInput xor hregDst hstepSrc
    have hregs' := ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsTakeWithInput hregs hdstOff) hxor)
      (ComputableInPolyTime.bitsDropWithInput hregs hdstOff1)
    have hres : ComputableInPolyTime _ encBits encBits :=
      (ComputableInPolyTime.of_eq
        (f := encPair (encPair encUnary encUnary) encBits) (encOut := encBits) fun _ => rfl).comp
        ((hW.prod hd).prod (ComputableInPolyTime.bitsAppend htrits_slot hregs'))
    refine (ComputableInPolyTime.ite hcond hres .id').of_enc_eq fun s => ?_
    simp only [↓reduceIte]; unfold bennettStepInv
    simp only [xorReg_def, setReg_def, getReg_def, xorBits_def]; rfl
  | false =>
    have hslot := computableInPolyTime_decodeSlot.comp htrits
    have hsrc := (ComputableInPolyTime.fst encUnary encUnary).comp hslot
    have hdst := (ComputableInPolyTime.snd encUnary encUnary).comp hslot
    have hsrcOff := ComputableInPolyTime.unary_mul' hsrc hM
    have hdstOff := ComputableInPolyTime.unary_mul' hdst hM
    have hdstOff1 := ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add' hdst (.const 1)) hM
    have hregSrc := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hregs hsrcOff) hM
    have hregDst := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hregs hdstOff) hM
    have hstepSrc := (computableInPolyTime_stepCode tm).comp (hW.prod hregSrc)
    have hxor := ComputableInPolyTime.bitsZipWithInput xor hregDst hstepSrc
    have hregs' := ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsTakeWithInput hregs hdstOff) hxor)
      (ComputableInPolyTime.bitsDropWithInput hregs hdstOff1)
    have hres : ComputableInPolyTime _ encBits encBits :=
      (ComputableInPolyTime.of_eq
        (f := encPair (encPair encUnary encUnary) encBits) (encOut := encBits) fun _ => rfl).comp
        ((hW.prod hd).prod
          (ComputableInPolyTime.bitsAppend (computableInPolyTime_incTrits.comp htrits) hregs'))
    refine (ComputableInPolyTime.ite hcond hres .id').of_enc_eq fun s => ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold bennettStep; simp only [xorReg_def, setReg_def, getReg_def, xorBits_def]; rfl

private theorem bennettStep_isInvertible :
    IsPolyTimeInvertibleBijection (bennettStep tm) := by
  have hpt : ComputableInPolyTime (bennettStep tm) encBits encBits :=
    computableInPolyTime_bennettLift tm false
  have hptInv : ComputableInPolyTime (bennettStepInv tm) encBits encBits :=
    computableInPolyTime_bennettLift tm true
  refine ⟨⟨⟨length_bennettStep tm, Function.bijective_iff_has_inverse.mpr
    ⟨bennettStepInv tm, bennettStepInv_bennettStep tm, bennettStep_bennettStepInv tm⟩⟩, hpt⟩,
    bennettStepInv tm, bennettStepInv_bennettStep tm, bennettStep_bennettStepInv tm, hptInv⟩

private theorem bennettStep_iterate_encPair (W d : ℕ) (regs : List Bool)
    (hrlen : regs.length = (d + 2) * (2 * W + 1)) (t : ℕ) :
    (bennettStep tm)^[t]
      (encPair (encPair encUnary encUnary) encBits ((W, d), natToTrits d 0 ++ regs)) =
      let res := (bennettCore (stepCode tm W) (2 * W + 1) 0 1 2)^[t] (natToTrits d 0, regs)
      encPair (encPair encUnary encUnary) encBits ((W, d), res.1 ++ res.2) := by
  have hinv : ∀ k,
      let res := (bennettCore (stepCode tm W) (2 * W + 1) 0 1 2)^[k] (natToTrits d 0, regs)
      res.1.length = 2 * d ∧ isValidTrits res.1 = true ∧ res.2.length = (d + 2) * (2 * W + 1) := by
    intro k
    induction k with
    | zero => exact ⟨length_natToTrits d 0, isValidTrits_natToTrits d 0, hrlen⟩
    | succ k ihk =>
      dsimp only at ihk ⊢
      rw [Function.iterate_succ_apply']
      set prev := (bennettCore (stepCode tm W) (2 * W + 1) 0 1 2)^[k] (natToTrits d 0, regs)
      have hslot := decodeSlot_bounds prev.1 0 1 2 (by decide) (by decide) (by decide)
      rw [ihk.1, show 2 * d / 2 = d by omega] at hslot
      exact ⟨(length_incTrits _).trans ihk.1, isValidTrits_incTrits ihk.2.1,
        length_xorReg (length_stepCode tm W) ihk.2.2 (by omega)⟩
  induction t with
  | zero => rfl
  | succ t iht =>
    rw [Function.iterate_succ_apply', iht]
    have hi := hinv t
    dsimp only at hi ⊢
    rw [bennettStep_encPair tm W d _ _ hi.1 hi.2.1 hi.2.2, Function.iterate_succ_apply']

end DeterministicTM

/-! ### Theorem 13 (`thm:FPPS`): `IB_canon = FP_PSPACE` -/

/-- **Theorem 13 (`thm:FPPS`)**: The canonical iterated-bijection complexity class equals
`FP_PSPACE`: `IB_canon = FP_PSPACE`. -/
public theorem thm_FPPS : IB_canon = FP_PSPACE := by
  ext f
  constructor
  · exact fun hf => obs_fp_pspace hf
  · intro hf
    rw [← computableInPolySpace_iff_mem_FP_PSPACE] at hf
    obtain ⟨t, s, hs_poly, hts, hout_le⟩ := hf
    obtain ⟨c_time, k, State, hfin, tm, htm⟩ := hts.exists_time_two_pow
    obtain ⟨cs, deg, hs_le⟩ := Cslib.polynomiallyBounded_iff_le.mp hs_poly
    let deg' := deg + 1
    let C_cfg := 12 + 2 * Nat.card (Option State) + 200 * k
    let C_W := C_cfg * (cs + 2)
    let C_d := (c_time + 1) * (cs + 1) + c_time + 4
    let Wfn (n : ℕ) : ℕ := C_W * (n + 1) ^ deg'
    let dfn (n : ℕ) : ℕ := C_d * (n + 1) ^ deg'
    have hpow_ge_n1 : ∀ n, n + 1 ≤ (n + 1) ^ deg' := fun n => by
      calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + 1) ^ deg' :=
          Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.succ_le_succ (Nat.zero_le _))
    have hpow_ge_deg : ∀ n, (n + 1) ^ deg ≤ (n + 1) ^ deg' := fun n =>
      Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ deg)
    have hW_ge : ∀ n, cfgLengthBound k State n (s n) ≤ Wfn n := by
      intro n
      have h1 : s n ≤ cs * (n + 1) ^ deg' :=
        (hs_le n).trans (Nat.mul_le_mul_left cs (hpow_ge_deg n))
      have h2 : n + 1 ≤ (n + 1) ^ deg' := hpow_ge_n1 n
      unfold cfgLengthBound
      change C_cfg * (n + s n + 1) ≤ C_cfg * (cs + 2) * (n + 1) ^ deg'
      rw [mul_assoc]
      exact Nat.mul_le_mul_left C_cfg (by nlinarith)
    have htime_le : ∀ n, (n + 2) * c_time * 2 ^ (c_time * s n) ≤ 2 ^ (dfn n) := by
      intro n
      have hlt_pow : ∀ m, m ≤ 2 ^ m := fun m => Nat.le_of_lt (Nat.lt_two_pow_self)
      have h1 : n + 2 ≤ 2 ^ (n + 2) := hlt_pow (n + 2)
      have h2 : c_time ≤ 2 ^ c_time := hlt_pow c_time
      have hprod : (n + 2) * c_time * 2 ^ (c_time * s n) ≤
          2 ^ ((n + 2) + c_time + c_time * s n) := by
        calc (n + 2) * c_time * 2 ^ (c_time * s n)
            ≤ 2 ^ (n + 2) * 2 ^ c_time * 2 ^ (c_time * s n) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
          _ = 2 ^ ((n + 2) + c_time + c_time * s n) := by rw [← pow_add, ← pow_add]
      refine hprod.trans (Nat.pow_le_pow_right (by decide) ?_)
      have hs' : s n ≤ cs * (n + 1) ^ deg' :=
        (hs_le n).trans (Nat.mul_le_mul_left cs (hpow_ge_deg n))
      have hn1 : n + 1 ≤ (n + 1) ^ deg' := hpow_ge_n1 n
      have hpos : 1 ≤ (n + 1) ^ deg' := Nat.one_le_pow _ _ (Nat.succ_pos n)
      dsimp only [dfn, C_d]
      nlinarith
    rw [← thm_6way .manyOne (by decide) .invertible]
    let D := Decoder.pair (Decoder.pair Decoder.unary Decoder.unary) Decoder.bits
    let r₂ (x : List Bool) : List Bool :=
      let W := Wfn x.length
      let d := dfn x.length
      let M := 2 * W + 1
      let initWord := Cslib.BitString.padWord W (encFiniteCfg (FiniteCfg.init (k := k) tm.q₀ x))
      let trits0 := List.replicate (2 * d) false
      let regs0 := initWord ++ List.replicate ((d + 1) * M) false
      encPair encNat encBits
        (3 ^ d, encPair (encPair encUnary encUnary) encBits ((W, d), trits0 ++ regs0))
    let r₁ (u : List Bool) : List Bool :=
      let p := D.decode u
      let W := p.1.1
      let d := p.1.2
      let body := p.2
      let M := 2 * W + 1
      let regs := body.drop (2 * d)
      let reg1 := (regs.drop M).take M
      (MultiTapeTM.decodeFiniteCfg (k := k) (State := State) (unframe reg1)).output
    have hr₂ : ComputableInPolyTime r₂ encBits encBits := by
      have hlen := ComputableInPolyTime.length_bits
      have hW : ComputableInPolyTime (fun x : List Bool => Wfn x.length) encBits encUnary :=
        (computableInPolyTime_polyUnary C_W deg').comp hlen
      have hd : ComputableInPolyTime (fun x : List Bool => dfn x.length) encBits encUnary :=
        (computableInPolyTime_polyUnary C_d deg').comp hlen
      have hM := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (.const 2) hW) (.const 1)
      have hinit_cfg := ComputableInPolyTime.finiteCfg_init (k := k) ComputableInPolyTime.id' tm.q₀
      have hinit_word := ComputableInPolyTime.bitsPadWord hW (hinit_cfg.of_enc_eq fun _ => rfl)
      have htrits0 := (ComputableInPolyTime.bitsReplicate false).comp
        (ComputableInPolyTime.unary_mul' (.const 2) hd)
      have htail0 := (ComputableInPolyTime.bitsReplicate false).comp
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add' hd (.const 1)) hM)
      have hbody := ComputableInPolyTime.bitsAppend htrits0
        (ComputableInPolyTime.bitsAppend hinit_word htail0)
      have hst := (ComputableInPolyTime.of_eq
        (f := encPair (encPair encUnary encUnary) encBits) (encOut := encBits) fun _ => rfl).comp
        ((hW.prod hd).prod hbody)
      have h3d := computableInPolyTime_threePow.comp hd
      exact ((ComputableInPolyTime.of_eq (f := encPair encNat encBits) (encOut := encBits)
        fun _ => rfl).comp (h3d.prod hst)).of_enc_eq fun _ => rfl
    have hr₁ : ComputableInPolyTime r₁ encBits encBits := by
      have hD : ComputableInPolyTime D.decode encBits
          (encPair (encPair encUnary encUnary) encBits) := D.computableInPolyTime
      have hWd := (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits).comp hD
      have hW := (ComputableInPolyTime.fst encUnary encUnary).comp hWd
      have hd := (ComputableInPolyTime.snd encUnary encUnary).comp hWd
      have hbody := (ComputableInPolyTime.snd (encPair encUnary encUnary) encBits).comp hD
      have hM := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (.const 2) hW) (.const 1)
      have h2d := ComputableInPolyTime.unary_mul' (.const 2) hd
      have hregs := ComputableInPolyTime.bitsDropWithInput hbody h2d
      have hreg1 := ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hregs hM) hM
      have hcfg := (ComputableInPolyTime.decodeFiniteCfg (k := k) (State := State)).comp
        (ComputableInPolyTime.unframe.comp hreg1)
      exact (ComputableInPolyTime.finiteCfg_output.comp hcfg).of_enc_eq fun _ => rfl
    refine ⟨iterFunc (bennettStep tm), ⟨bennettStep tm, bennettStep_isInvertible tm, rfl⟩,
      r₁, r₂, hr₁, hr₂, fun x => ?_⟩
    set W := Wfn x.length
    set d := dfn x.length
    set M := 2 * W + 1
    set initCfg := FiniteCfg.init (k := k) tm.q₀ x
    set initWord := Cslib.BitString.padWord W (encFiniteCfg initCfg)
    set regs0 := initWord ++ List.replicate ((d + 1) * M) false
    have hcomp_x : tm.ComputesInTimeAndSpace x (f x)
        ((x.length + 2) * c_time * 2 ^ (c_time * s x.length)) (s x.length) := htm x
    have hout_x : (f x).length ≤ s x.length := hout_le x
    have hinit_len : (encFiniteCfg initCfg).length ≤ W :=
      (length_encFiniteCfg_finiteStep_le tm hcomp_x hout_x 0).trans (hW_ge x.length)
    have hinitWord_len : initWord.length = M := Cslib.BitString.length_padWord hinit_len
    have hregs0_len : regs0.length = (d + 2) * M := by
      simp only [regs0, List.length_append, hinitWord_len, List.length_replicate]
      ring
    have hget0 : getReg regs0 M 0 = initWord := by
      unfold regs0; rw [getReg_def]
      simp only [Nat.zero_mul, List.drop_zero]
      exact List.take_left' hinitWord_len
    have hget_pos : ∀ j, 1 ≤ j → j < d + 2 → getReg regs0 M j = List.replicate M false := by
      intro j hj1 hj2
      unfold regs0; rw [getReg_def]
      rw [List.drop_append,
        List.drop_eq_nil_of_le (by rw [hinitWord_len]; exact Nat.le_mul_of_pos_left M hj1),
        List.nil_append, hinitWord_len, List.drop_replicate, List.take_replicate]
      have hle : M ≤ (d + 1) * M - (j * M - M) := by
        have h1 : (j - 1 + 1) * M ≤ (d + 1) * M := Nat.mul_le_mul_right M (by omega)
        have h2 : j * M - M = (j - 1) * M := by rw [Nat.sub_mul, Nat.one_mul]
        rw [h2]
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      rw [Nat.min_eq_left hle]
    dsimp only [r₁, r₂]
    rw [iterFunc_encPair, ← natToTrits_zero d,
      bennettStep_iterate_encPair tm W d regs0 hregs0_len (3 ^ d)]
    dsimp only
    rw [bennettCore_iterate_three_pow (stepCode tm W) M (d + 2) (length_stepCode tm W)
      d 0 1 2 regs0 hregs0_len (by decide) (by decide) (by decide) (by omega)
      (fun j hj1 hj2 => hget_pos j (by omega) (by omega))]
    dsimp only
    rw [D.decode_enc]
    dsimp only
    rw [List.drop_left' (length_natToTrits d 0)]
    have hstep_len : ((stepCode tm W)^[2 ^ d] initWord).length = M := by
      have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
      rw [show 2 ^ d = (2 ^ d - 1) + 1 by omega, Function.iterate_succ_apply']
      exact length_stepCode tm W _
    have hreg1_eq : (getReg regs0 M 1) = List.replicate M false := hget_pos 1 le_rfl (by omega)
    have hxor_eq : xorBits (getReg regs0 M 1) ((stepCode tm W)^[2 ^ d] (getReg regs0 M 0)) =
        (stepCode tm W)^[2 ^ d] initWord := by
      rw [hget0, hreg1_eq, ← hstep_len, xorBits_zero_left]
    change f x = (MultiTapeTM.decodeFiniteCfg (k := k) (State := State) (unframe
      (((setReg regs0 M 1
        (xorBits (getReg regs0 M 1) ((stepCode tm W)^[2 ^ d] (getReg regs0 M 0)))).drop M).take
        M))).output
    rw [hxor_eq]
    have hg1 : ((setReg regs0 M 1 ((stepCode tm W)^[2 ^ d] initWord)).drop M).take M =
        (stepCode tm W)^[2 ^ d] initWord := by
      simpa [getReg_def, Nat.one_mul] using getReg_setReg_eq hregs0_len (by omega : 1 < d +
        2) hstep_len
    rw [hg1, stepCode_iterate_padWord tm hcomp_x hout_x (hW_ge x.length) (2 ^ d)]
    simp only [Cslib.BitString.padWord, unframe_frame_append,
      MultiTapeTM.decodeFiniteCfg_encFiniteCfg]
    rw [finiteStep_iterate_output tm x (2 ^ d)]
    obtain ⟨u, hu_halt, hu_out⟩ := hcomp_x.1
    have hT_halt : (tm.runFrom (tm.initCfg x)
        ((x.length + 2) * c_time * 2 ^ (c_time * s x.length))).Halted := by
      have hp := hcomp_x.2.1 (MultiTapeNTM.ComputationPath.ofDeterministic tm x _) le_rfl
      rw [MultiTapeTM.computationPath_last_eq_runFrom] at hp
      exact hp
    have h2d_eq_T : tm.runFrom (tm.initCfg x) (2 ^ d) =
        tm.runFrom (tm.initCfg x) ((x.length + 2) * c_time * 2 ^ (c_time * s x.length)) :=
      MultiTapeTM.runFrom_eq_of_halt tm _ (htime_le x.length) hT_halt
    have hu_eq_T : tm.runFrom (tm.initCfg x) u =
        tm.runFrom (tm.initCfg x) ((x.length + 2) * c_time * 2 ^ (c_time * s x.length)) := by
      rcases le_or_gt u ((x.length + 2) * c_time * 2 ^ (c_time * s x.length)) with h | h
      · exact (MultiTapeTM.runFrom_eq_of_halt tm _ h hu_halt).symm
      · exact MultiTapeTM.runFrom_eq_of_halt tm _ h.le hT_halt
    rw [h2d_eq_T, ← hu_eq_T, hu_out]

end Papers.arxiv_2112_11607
