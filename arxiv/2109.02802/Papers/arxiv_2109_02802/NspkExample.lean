module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannick Chevalier, Michaël Rusinowitch,
   "Implementing Security Protocol Monitors", arXiv:2109.02802,
   https://arxiv.org/abs/2109.02802, DOI: https://doi.org/10.4204/EPTCS.342.3. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02802.Compilation

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Needham–Schroeder Public-Key (NSPK) Active Frame Example (Examples 5 & 6)

This module formalizes Examples 5 and 6 (`ex:active:frame`, `ex:frame:application`,
`main.tex:540-615`) and the Section 2.4 prudence analysis (`main.tex:671-700`) of Chevalier and
Rusinowitch, *Implementing Security Protocol Monitors* (`arXiv:2109.02802`).

## Main definitions

- `nspkSystem`: the NSPK deduction system (`enc`, `dec`, `inv`, `pair`, `fst`, `snd`, `msg`,
  `payload`) with private `inv` and the four standard projection/decryption equations.
- `nspkTraceA`: the initiator role trace `Λ_A` of NSPK.
- `nspkActiveFrameA`: the unprudent active frame `φ_A` of Example 5 (`ex:active:frame`).
- `nspkCheckedActiveFrameA`: the active frame adding the nonce-check test
  `π₁(dec(payload(x_r), x_{K_A⁻¹})) =? x_{N_A}` (`main.tex:698`).

## Main results

- `nspkActiveFrameA_implements_nspkTraceA`: Example 6 (`ex:frame:application`), proving
  `nspkActiveFrameA.IsImplementation nspkTraceA`.
- `nspkActiveFrameA_not_prudent`: `nspkActiveFrameA` is NOT a prudent implementation of
  `nspkTraceA`, witnessed by `nspkTamperedInput`.
- `nspkCheckedActiveFrameA_implements_and_rejects`: adding the nonce-check test preserves
  implementation of `nspkTraceA` while rejecting `nspkTamperedInput`.
-/

public section

namespace Papers.arxiv_2109_02802

open FirstOrder FirstOrder.Language

/-- Function symbols for the NSPK deduction system (`enc`, `dec`, `inv`, `pair`, `fst`, `snd`,
`msg`, `payload`). -/
inductive NspkFunc : ℕ → Type
  | enc : NspkFunc 2
  | dec : NspkFunc 2
  | inv : NspkFunc 1
  | pair : NspkFunc 2
  | fst : NspkFunc 1
  | snd : NspkFunc 1
  | msg : NspkFunc 2
  | payload : NspkFunc 1
  deriving DecidableEq

/-- First-order signature of the NSPK deduction system. -/
abbrev nspkLang : FirstOrder.Language.{0, 0} where
  Functions := NspkFunc
  Relations _ := PEmpty

/-- Encryption term `enc(t₁, t₂)`. -/
def nspkEnc {α : Type*} (t₁ t₂ : nspkLang.Term α) : nspkLang.Term α :=
  Term.func NspkFunc.enc ![t₁, t₂]

/-- Decryption term `dec(t₁, t₂)`. -/
def nspkDec {α : Type*} (t₁ t₂ : nspkLang.Term α) : nspkLang.Term α :=
  Term.func NspkFunc.dec ![t₁, t₂]

/-- Key-inverse term `t⁻¹`. -/
def nspkInv {α : Type*} (t : nspkLang.Term α) : nspkLang.Term α :=
  Term.func NspkFunc.inv ![t]

/-- Pairing term `⟨t₁, t₂⟩`. -/
def nspkPair {α : Type*} (t₁ t₂ : nspkLang.Term α) : nspkLang.Term α :=
  Term.func NspkFunc.pair ![t₁, t₂]

/-- First projection `π₁(t)`. -/
def nspkFst {α : Type*} (t : nspkLang.Term α) : nspkLang.Term α :=
  Term.func NspkFunc.fst ![t]

/-- Second projection `π₂(t)`. -/
def nspkSnd {α : Type*} (t : nspkLang.Term α) : nspkLang.Term α :=
  Term.func NspkFunc.snd ![t]

/-- Routed message term `msg(dest, body)`. -/
def nspkMsg {α : Type*} (dest body : nspkLang.Term α) : nspkLang.Term α :=
  Term.func NspkFunc.msg ![dest, body]

/-- Payload extraction `payload(m)`. -/
def nspkPayload {α : Type*} (m : nspkLang.Term α) : nspkLang.Term α :=
  Term.func NspkFunc.payload ![m]

/-- The NSPK deduction system extending Example 1 with pairing and routed messages. -/
abbrev nspkSystem : DeductionSystem.{0} where
  lang := nspkLang
  publicFuncs n :=
    { f | match n, f with
          | _, NspkFunc.inv => False
          | _, _ => True }
  equations :=
    { (nspkDec (nspkEnc (Term.var 0) (Term.var 1)) (nspkInv (Term.var 1)), Term.var 0),
      (nspkFst (nspkPair (Term.var 0) (Term.var 1)), Term.var 0),
      (nspkSnd (nspkPair (Term.var 0) (Term.var 1)), Term.var 1),
      (nspkPayload (nspkMsg (Term.var 0) (Term.var 1)), Term.var 1) }

/-- Atoms for the NSPK initiator trace (`N_A`, `N_B`, `A`, `B`, `K_A`, `K_B`, and a tampered
nonce `N_bad`). -/
inductive NspkAtom : Type
  | nA | nB | a | b | kA | kB | nBad
  deriving DecidableEq

/-- Public context constructors for `nspkSystem`. -/
private def nspkCtxEnc {n : ℕ} (c₁ c₂ : nspkSystem.Context n) : nspkSystem.Context n :=
  Term.func ⟨NspkFunc.enc, trivial⟩ ![c₁, c₂]

private def nspkCtxDec {n : ℕ} (c₁ c₂ : nspkSystem.Context n) : nspkSystem.Context n :=
  Term.func ⟨NspkFunc.dec, trivial⟩ ![c₁, c₂]

private def nspkCtxPair {n : ℕ} (c₁ c₂ : nspkSystem.Context n) : nspkSystem.Context n :=
  Term.func ⟨NspkFunc.pair, trivial⟩ ![c₁, c₂]

private def nspkCtxFst {n : ℕ} (c : nspkSystem.Context n) : nspkSystem.Context n :=
  Term.func ⟨NspkFunc.fst, trivial⟩ ![c]

private def nspkCtxSnd {n : ℕ} (c : nspkSystem.Context n) : nspkSystem.Context n :=
  Term.func ⟨NspkFunc.snd, trivial⟩ ![c]

private def nspkCtxMsg {n : ℕ} (c₁ c₂ : nspkSystem.Context n) : nspkSystem.Context n :=
  Term.func ⟨NspkFunc.msg, trivial⟩ ![c₁, c₂]

private def nspkCtxPayload {n : ℕ} (c : nspkSystem.Context n) : nspkSystem.Context n :=
  Term.func ⟨NspkFunc.payload, trivial⟩ ![c]

/-- Expected received message `M = msg(B, enc(⟨N_A, N_B⟩, K_A))` in Example 6. -/
def nspkMsgM : nspkLang.Term NspkAtom :=
  nspkMsg (Term.var .b) (nspkEnc (nspkPair (Term.var .nA) (Term.var .nB)) (Term.var .kA))

/-- Initiator trace `Λ_A` of NSPK (Example 6, `main.tex:590-614`). -/
def nspkTraceA : Trace (nspkLang.Term NspkAtom) :=
  [ ⟨.recv, Term.var .nA⟩,
    ⟨.recv, Term.var .a⟩,
    ⟨.recv, Term.var .b⟩,
    ⟨.recv, Term.var .kA⟩,
    ⟨.recv, Term.var .kB⟩,
    ⟨.recv, nspkInv (Term.var .kA)⟩,
    ⟨.send, nspkMsg (Term.var .b)
      (nspkEnc (nspkPair (Term.var .a) (Term.var .nA)) (Term.var .kB))⟩,
    ⟨.recv, nspkMsgM⟩,
    ⟨.send, nspkMsg (Term.var .b) (nspkEnc (Term.var .nB) (Term.var .kB))⟩ ]

/-- Helper prefix of 6 initial-knowledge receives for `nspkActiveFrameA`. -/
private abbrev nspkInitFrame : ActiveFrame nspkSystem 6 :=
  ActiveFrame.recv
    (ActiveFrame.recv
      (ActiveFrame.recv
        (ActiveFrame.recv
          (ActiveFrame.recv
            (ActiveFrame.recv ActiveFrame.nil []) []) []) []) []) []

/-- Helper 7-step prefix after the first sent message of NSPK initiator `A`. -/
private abbrev nspkStep7Frame : ActiveFrame nspkSystem 7 :=
  ActiveFrame.send nspkInitFrame
    (nspkCtxMsg (Term.var 2)
      (nspkCtxEnc (nspkCtxPair (Term.var 1) (Term.var 0)) (Term.var 4)))

/-- Nonce-check test `π₁(dec(payload(x_r), x_{K_A⁻¹})) =? x_{N_A}` (`main.tex:698`). -/
private abbrev nspkNonceTest : nspkSystem.Context 8 × nspkSystem.Context 8 :=
  (nspkCtxFst (nspkCtxDec (nspkCtxPayload (Term.var 7)) (Term.var 5)), Term.var 0)

/-- Active frame `φ_A` of NSPK initiator `A` with no tests on `x_r` (Example 5,
`ex:active:frame`, `main.tex:540-555`). -/
def nspkActiveFrameA : ActiveFrame nspkSystem 9 :=
  ActiveFrame.send (ActiveFrame.recv nspkStep7Frame [])
    (nspkCtxMsg (Term.var 2)
      (nspkCtxEnc (nspkCtxSnd (nspkCtxDec (nspkCtxPayload (Term.var 7)) (Term.var 5)))
        (Term.var 4)))

/-- Active frame `φ_A'` adding the nonce-check test `π₁(dec(payload(x_r), x_{K_A⁻¹})) =? x_{N_A}`
(`main.tex:694-699`). -/
def nspkCheckedActiveFrameA : ActiveFrame nspkSystem 9 :=
  ActiveFrame.send (ActiveFrame.recv nspkStep7Frame [nspkNonceTest])
    (nspkCtxMsg (Term.var 2)
      (nspkCtxEnc (nspkCtxSnd (nspkCtxDec (nspkCtxPayload (Term.var 7)) (Term.var 5)))
        (Term.var 4)))

/-- Helper: substituting into a 1-ary `![t₀]` term vector equals `![t₀.subst σ]`. -/
private theorem subst_vec1 {L : FirstOrder.Language.{0, 0}} {α β : Type*}
    (t₀ : L.Term α) (σ : α → L.Term β) :
    (fun i : Fin 1 => (![t₀] i).subst σ) = ![t₀.subst σ] := by
  funext i; fin_cases i; rfl

/-- Helper: substituting into a 2-ary `![t₀, t₁]` term vector equals
`![t₀.subst σ, t₁.subst σ]`. -/
private theorem subst_vec2 {L : FirstOrder.Language.{0, 0}} {α β : Type*}
    (t₀ t₁ : L.Term α) (σ : α → L.Term β) :
    (fun i : Fin 2 => (![t₀, t₁] i).subst σ) = ![t₀.subst σ, t₁.subst σ] := by
  funext i; fin_cases i <;> rfl

/-- Equational reduction step for `nspkSystem`: `payload(msg(x, y)) =_{E} y`. -/
private theorem nspk_payload_msg {α : Type*} (x y : nspkLang.Term α) :
    nspkSystem.EqRel (nspkPayload (nspkMsg x y)) y := by
  have hmem : (nspkPayload (nspkMsg (Term.var 0) (Term.var 1)), Term.var 1) ∈
      nspkSystem.equations := by
    right; right; right; rfl
  let σ : ℕ → nspkLang.Term α := fun k => match k with | 0 => x | _ => y
  have h := DeductionSystem.EqRel.axiom_inst (D := nspkSystem) hmem σ
  have hlhs : (nspkPayload (nspkMsg (Term.var 0) (Term.var 1))).subst σ =
      nspkPayload (nspkMsg x y) := by
    simp only [nspkPayload, nspkMsg, Term.subst]
    rw [subst_vec1]
    simp only [Term.subst]
    rw [subst_vec2]
    rfl
  rwa [hlhs] at h

/-- Equational reduction step for `nspkSystem`: `dec(enc(x, y), y⁻¹) =_{E} x`. -/
private theorem nspk_dec_enc {α : Type*} (x y : nspkLang.Term α) :
    nspkSystem.EqRel (nspkDec (nspkEnc x y) (nspkInv y)) x := by
  have hmem : (nspkDec (nspkEnc (Term.var 0) (Term.var 1)) (nspkInv (Term.var 1)), Term.var 0) ∈
      nspkSystem.equations := by
    left; rfl
  let σ : ℕ → nspkLang.Term α := fun k => match k with | 0 => x | _ => y
  have h := DeductionSystem.EqRel.axiom_inst (D := nspkSystem) hmem σ
  have hlhs : (nspkDec (nspkEnc (Term.var 0) (Term.var 1)) (nspkInv (Term.var 1))).subst σ =
      nspkDec (nspkEnc x y) (nspkInv y) := by
    simp only [nspkDec, nspkEnc, nspkInv, Term.subst]
    rw [subst_vec2]
    simp only [Term.subst]
    rw [subst_vec2, subst_vec1]
    rfl
  rwa [hlhs] at h

/-- Equational reduction step for `nspkSystem`: `π₁(⟨x, y⟩) =_{E} x`. -/
private theorem nspk_fst_pair {α : Type*} (x y : nspkLang.Term α) :
    nspkSystem.EqRel (nspkFst (nspkPair x y)) x := by
  have hmem : (nspkFst (nspkPair (Term.var 0) (Term.var 1)), Term.var 0) ∈
      nspkSystem.equations := by
    right; left; rfl
  let σ : ℕ → nspkLang.Term α := fun k => match k with | 0 => x | _ => y
  have h := DeductionSystem.EqRel.axiom_inst (D := nspkSystem) hmem σ
  have hlhs : (nspkFst (nspkPair (Term.var 0) (Term.var 1))).subst σ = nspkFst (nspkPair x y) := by
    simp only [nspkFst, nspkPair, Term.subst]
    rw [subst_vec1]
    simp only [Term.subst]
    rw [subst_vec2]
    rfl
  rwa [hlhs] at h

/-- Equational reduction step for `nspkSystem`: `π₂(⟨x, y⟩) =_{E} y`. -/
private theorem nspk_snd_pair {α : Type*} (x y : nspkLang.Term α) :
    nspkSystem.EqRel (nspkSnd (nspkPair x y)) y := by
  have hmem : (nspkSnd (nspkPair (Term.var 0) (Term.var 1)), Term.var 1) ∈
      nspkSystem.equations := by
    right; right; left; rfl
  let σ : ℕ → nspkLang.Term α := fun k => match k with | 0 => x | _ => y
  have h := DeductionSystem.EqRel.axiom_inst (D := nspkSystem) hmem σ
  have hlhs : (nspkSnd (nspkPair (Term.var 0) (Term.var 1))).subst σ = nspkSnd (nspkPair x y) := by
    simp only [nspkSnd, nspkPair, Term.subst]
    rw [subst_vec1]
    simp only [Term.subst]
    rw [subst_vec2]
    rfl
  rwa [hlhs] at h

/-- Sound normal-form semantic algebra for `nspkSystem` used to prove non-equivalence of distinct
atoms modulo `nspkSystem.EqRel`. -/
private inductive NspkVal : Type
  | atom : NspkAtom → NspkVal
  | enc : NspkVal → NspkVal → NspkVal
  | dec : NspkVal → NspkVal → NspkVal
  | inv : NspkVal → NspkVal
  | pair : NspkVal → NspkVal → NspkVal
  | fst : NspkVal → NspkVal
  | snd : NspkVal → NspkVal
  | msg : NspkVal → NspkVal → NspkVal
  | payload : NspkVal → NspkVal
  deriving DecidableEq

/-- Reducing semantic evaluator on `NspkVal` satisfying all four equations of `nspkSystem`. -/
private def nspkEval : nspkLang.Term NspkAtom → NspkVal
  | Term.var u => NspkVal.atom u
  | Term.func NspkFunc.enc ts => NspkVal.enc (nspkEval (ts 0)) (nspkEval (ts 1))
  | Term.func NspkFunc.dec ts =>
      match nspkEval (ts 0), nspkEval (ts 1) with
      | NspkVal.enc x y, NspkVal.inv y' =>
          if y = y' then x else NspkVal.dec (NspkVal.enc x y) (NspkVal.inv y')
      | u, v => NspkVal.dec u v
  | Term.func NspkFunc.inv ts => NspkVal.inv (nspkEval (ts 0))
  | Term.func NspkFunc.pair ts => NspkVal.pair (nspkEval (ts 0)) (nspkEval (ts 1))
  | Term.func NspkFunc.fst ts =>
      match nspkEval (ts 0) with
      | NspkVal.pair x _ => x
      | u => NspkVal.fst u
  | Term.func NspkFunc.snd ts =>
      match nspkEval (ts 0) with
      | NspkVal.pair _ y => y
      | u => NspkVal.snd u
  | Term.func NspkFunc.msg ts => NspkVal.msg (nspkEval (ts 0)) (nspkEval (ts 1))
  | Term.func NspkFunc.payload ts =>
      match nspkEval (ts 0) with
      | NspkVal.msg _ y => y
      | u => NspkVal.payload u

/-- Soundness of `nspkEval`: `nspkSystem.EqRel s t` implies `nspkEval s = nspkEval t`. -/
private theorem nspkEval_sound {s t : nspkLang.Term NspkAtom}
    (h : nspkSystem.EqRel s t) : nspkEval s = nspkEval t := by
  refine nspkSystem.eqRel_min (fun u v => nspkEval u = nspkEval v) ?_ (fun _ => rfl)
    (fun h => h.symm) (fun h₁ h₂ => h₁.trans h₂) ?_ h
  · intro u v huv σ
    rcases huv with huv | huv | huv | huv
    · cases huv
      simp only [nspkDec, nspkEnc, nspkInv, Term.subst, nspkEval,
        Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
    · cases huv
      simp only [nspkFst, nspkPair, Term.subst, nspkEval,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    · cases huv
      simp only [nspkSnd, nspkPair, Term.subst, nspkEval,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    · cases huv
      simp only [nspkPayload, nspkMsg, Term.subst, nspkEval,
        Matrix.cons_val_zero, Matrix.cons_val_one]
  · intro n f ts₁ ts₂ ih
    cases f <;> simp only [nspkEval, ih]

/-- Explicit input trace `input(nspkTraceA)` of length 7. -/
private theorem nspkTraceA_input_eq :
    Trace.input nspkTraceA =
      Trace.ofSent
        [ Term.var .nA, Term.var .a, Term.var .b, Term.var .kA, Term.var .kB,
          nspkInv (Term.var .kA), nspkMsgM ] := by
  simp only [nspkTraceA, Trace.input_cons_recv, Trace.input_cons_send, Trace.input_nil,
    Trace.ofSent_cons, Trace.ofSent_nil]

/-- Helper computing `stepContext` of `nspkInitFrame` on positions `0, 1, 2, 4`. -/
private theorem nspkInit_stepContext_values :
    nspkInitFrame.stepContext 0 = Term.var ⟨0, by simp [nspkInitFrame]⟩ ∧
      nspkInitFrame.stepContext 1 = Term.var ⟨1, by simp [nspkInitFrame]⟩ ∧
      nspkInitFrame.stepContext 2 = Term.var ⟨2, by simp [nspkInitFrame]⟩ ∧
      nspkInitFrame.stepContext 4 = Term.var ⟨4, by simp [nspkInitFrame]⟩ := by
  have h0 : nspkInitFrame.stepContext 0 = Term.var ⟨0, by simp [nspkInitFrame]⟩ := by
    change nspkInitFrame.stepContext (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc
      (Fin.castSucc (Fin.last 0)))))) = _
    simp only [ActiveFrame.stepContext_recv_castSucc, ActiveFrame.stepContext_recv_last,
      Term.relabel]
    congr 1
  have h1 : nspkInitFrame.stepContext 1 = Term.var ⟨1, by simp [nspkInitFrame]⟩ := by
    change nspkInitFrame.stepContext (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc
      (Fin.last 1))))) = _
    simp only [ActiveFrame.stepContext_recv_castSucc, ActiveFrame.stepContext_recv_last,
      Term.relabel]
    congr 1
  have h2 : nspkInitFrame.stepContext 2 = Term.var ⟨2, by simp [nspkInitFrame]⟩ := by
    change nspkInitFrame.stepContext (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last 2)))) = _
    simp only [ActiveFrame.stepContext_recv_castSucc, ActiveFrame.stepContext_recv_last,
      Term.relabel]
    congr 1
  have h4 : nspkInitFrame.stepContext 4 = Term.var ⟨4, by simp [nspkInitFrame]⟩ := by
    change nspkInitFrame.stepContext (Fin.castSucc (Fin.last 4)) = _
    simp only [ActiveFrame.stepContext_recv_castSucc, ActiveFrame.stepContext_recv_last,
      Term.relabel]
    congr 1
  exact ⟨h0, h1, h2, h4⟩

/-- Helper computing `stepContext` of `ActiveFrame.recv nspkStep7Frame tests` on input indices. -/
private theorem nspkStep8_stepContext_values (tests : nspkSystem.TestSystem 8) :
    (ActiveFrame.recv nspkStep7Frame tests).stepContext 0 =
        Term.var ⟨0, by simp [nspkStep7Frame, nspkInitFrame]⟩ ∧
      (ActiveFrame.recv nspkStep7Frame tests).stepContext 2 =
        Term.var ⟨2, by simp [nspkStep7Frame, nspkInitFrame]⟩ ∧
      (ActiveFrame.recv nspkStep7Frame tests).stepContext 4 =
        Term.var ⟨4, by simp [nspkStep7Frame, nspkInitFrame]⟩ ∧
      (ActiveFrame.recv nspkStep7Frame tests).stepContext 5 =
        Term.var ⟨5, by simp [nspkStep7Frame, nspkInitFrame]⟩ ∧
      (ActiveFrame.recv nspkStep7Frame tests).stepContext 7 =
        Term.var ⟨6, by simp [nspkStep7Frame, nspkInitFrame]⟩ := by
  have h0 : (ActiveFrame.recv nspkStep7Frame tests).stepContext 0 =
      Term.var ⟨0, by simp [nspkStep7Frame, nspkInitFrame]⟩ := by
    change (ActiveFrame.recv nspkStep7Frame tests).stepContext (Fin.castSucc (Fin.castSucc
      (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last 0)))))))) = _
    simp only [ActiveFrame.stepContext_recv_castSucc, ActiveFrame.stepContext_send_castSucc,
      ActiveFrame.stepContext_recv_last, Term.relabel]
    congr 1
  have h2 : (ActiveFrame.recv nspkStep7Frame tests).stepContext 2 =
      Term.var ⟨2, by simp [nspkStep7Frame, nspkInitFrame]⟩ := by
    change (ActiveFrame.recv nspkStep7Frame tests).stepContext (Fin.castSucc (Fin.castSucc
      (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last 2)))))) = _
    simp only [ActiveFrame.stepContext_recv_castSucc, ActiveFrame.stepContext_send_castSucc,
      ActiveFrame.stepContext_recv_last, Term.relabel]
    congr 1
  have h4 : (ActiveFrame.recv nspkStep7Frame tests).stepContext 4 =
      Term.var ⟨4, by simp [nspkStep7Frame, nspkInitFrame]⟩ := by
    change (ActiveFrame.recv nspkStep7Frame tests).stepContext (Fin.castSucc (Fin.castSucc
      (Fin.castSucc (Fin.last 4)))) = _
    simp only [ActiveFrame.stepContext_recv_castSucc, ActiveFrame.stepContext_send_castSucc,
      ActiveFrame.stepContext_recv_last, Term.relabel]
    congr 1
  have h5 : (ActiveFrame.recv nspkStep7Frame tests).stepContext 5 =
      Term.var ⟨5, by simp [nspkStep7Frame, nspkInitFrame]⟩ := by
    change (ActiveFrame.recv nspkStep7Frame tests).stepContext (Fin.castSucc (Fin.castSucc
      (Fin.last 5))) = _
    simp only [ActiveFrame.stepContext_recv_castSucc, ActiveFrame.stepContext_send_castSucc,
      ActiveFrame.stepContext_recv_last, Term.relabel]
    congr 1
  have h7 : (ActiveFrame.recv nspkStep7Frame tests).stepContext 7 =
      Term.var ⟨6, by simp [nspkStep7Frame, nspkInitFrame]⟩ := by
    change (ActiveFrame.recv nspkStep7Frame tests).stepContext (Fin.last 7) = _
    simp only [ActiveFrame.stepContext_recv_last]
    congr 1
  exact ⟨h0, h2, h4, h5, h7⟩

private theorem evalContext_nspkCtxEnc {n : ℕ} {α : Type*}
    (c₁ c₂ : nspkSystem.Context n) (ms : Fin n → nspkLang.Term α) :
    nspkSystem.evalContext (nspkCtxEnc c₁ c₂) ms =
      nspkEnc (nspkSystem.evalContext c₁ ms) (nspkSystem.evalContext c₂ ms) := by
  simp only [nspkCtxEnc, nspkEnc, DeductionSystem.evalContext_func]
  congr 1; funext k; fin_cases k <;> rfl

private theorem evalContext_nspkCtxDec {n : ℕ} {α : Type*}
    (c₁ c₂ : nspkSystem.Context n) (ms : Fin n → nspkLang.Term α) :
    nspkSystem.evalContext (nspkCtxDec c₁ c₂) ms =
      nspkDec (nspkSystem.evalContext c₁ ms) (nspkSystem.evalContext c₂ ms) := by
  simp only [nspkCtxDec, nspkDec, DeductionSystem.evalContext_func]
  congr 1; funext k; fin_cases k <;> rfl

private theorem evalContext_nspkCtxPair {n : ℕ} {α : Type*}
    (c₁ c₂ : nspkSystem.Context n) (ms : Fin n → nspkLang.Term α) :
    nspkSystem.evalContext (nspkCtxPair c₁ c₂) ms =
      nspkPair (nspkSystem.evalContext c₁ ms) (nspkSystem.evalContext c₂ ms) := by
  simp only [nspkCtxPair, nspkPair, DeductionSystem.evalContext_func]
  congr 1; funext k; fin_cases k <;> rfl

private theorem evalContext_nspkCtxFst {n : ℕ} {α : Type*}
    (c : nspkSystem.Context n) (ms : Fin n → nspkLang.Term α) :
    nspkSystem.evalContext (nspkCtxFst c) ms = nspkFst (nspkSystem.evalContext c ms) := by
  simp only [nspkCtxFst, nspkFst, DeductionSystem.evalContext_func]
  congr 1; funext k; fin_cases k; rfl

private theorem evalContext_nspkCtxSnd {n : ℕ} {α : Type*}
    (c : nspkSystem.Context n) (ms : Fin n → nspkLang.Term α) :
    nspkSystem.evalContext (nspkCtxSnd c) ms = nspkSnd (nspkSystem.evalContext c ms) := by
  simp only [nspkCtxSnd, nspkSnd, DeductionSystem.evalContext_func]
  congr 1; funext k; fin_cases k; rfl

private theorem evalContext_nspkCtxMsg {n : ℕ} {α : Type*}
    (c₁ c₂ : nspkSystem.Context n) (ms : Fin n → nspkLang.Term α) :
    nspkSystem.evalContext (nspkCtxMsg c₁ c₂) ms =
      nspkMsg (nspkSystem.evalContext c₁ ms) (nspkSystem.evalContext c₂ ms) := by
  simp only [nspkCtxMsg, nspkMsg, DeductionSystem.evalContext_func]
  congr 1; funext k; fin_cases k <;> rfl

private theorem evalContext_nspkCtxPayload {n : ℕ} {α : Type*}
    (c : nspkSystem.Context n) (ms : Fin n → nspkLang.Term α) :
    nspkSystem.evalContext (nspkCtxPayload c) ms =
      nspkPayload (nspkSystem.evalContext c ms) := by
  simp only [nspkCtxPayload, nspkPayload, DeductionSystem.evalContext_func]
  congr 1; funext k; fin_cases k; rfl

private theorem nspkMsgM_dec_eq :
    nspkSystem.EqRel
      (nspkDec (nspkPayload nspkMsgM) (nspkInv (Term.var .kA)))
      (nspkPair (Term.var .nA) (Term.var .nB)) := by
  have h1 := nspk_payload_msg (Term.var NspkAtom.b)
    (nspkEnc (nspkPair (Term.var .nA) (Term.var .nB)) (Term.var .kA))
  exact DeductionSystem.EqRel.trans
    (DeductionSystem.EqRel.congr (D := nspkSystem) NspkFunc.dec fun k => by
      fin_cases k
      · exact h1
      · exact DeductionSystem.EqRel.refl _)
    (nspk_dec_enc _ _)

private theorem nspkMsgM_fst_eq :
    nspkSystem.EqRel
      (nspkFst (nspkDec (nspkPayload nspkMsgM) (nspkInv (Term.var .kA))))
      (Term.var .nA) :=
  DeductionSystem.EqRel.trans
    (DeductionSystem.EqRel.congr (D := nspkSystem) NspkFunc.fst fun k => by
      fin_cases k; exact nspkMsgM_dec_eq)
    (nspk_fst_pair _ _)

/-- **Example 6 (`ex:frame:application`, `main.tex:589-615`)**: `nspkActiveFrameA` implements the
NSPK initiator trace `nspkTraceA`. -/
theorem nspkActiveFrameA_implements_nspkTraceA :
    nspkActiveFrameA.IsImplementation nspkTraceA := by
  have hLen : (Trace.input nspkTraceA).length = nspkActiveFrameA.numInputs := by
    rw [nspkTraceA_input_eq, Trace.ofSent_length]
    rfl
  have hAcc : nspkActiveFrameA.Accepts (Trace.input nspkTraceA) := by
    refine ⟨Trace.isPositive_input _, hLen, ?_⟩
    have htests : nspkActiveFrameA.allInputTests = [] := by
      simp only [nspkActiveFrameA, ActiveFrame.allInputTests_send, ActiveFrame.allInputTests_recv,
        ActiveFrame.allInputTests_nil, List.map_nil, List.append_nil]
      rfl
    rw [htests]
    exact nspkSystem.satisfiesTestSystem_nil _
  rw [ActiveFrame.isImplementation_iff]
  refine ⟨hAcc, ?_⟩
  have hstep8_eq : nspkSystem.EqRel
      (nspkMsg (Term.var .b)
        (nspkEnc (nspkSnd (nspkDec (nspkPayload nspkMsgM) (nspkInv (Term.var .kA))))
          (Term.var .kB)))
      (nspkMsg (Term.var .b) (nspkEnc (Term.var .nB) (Term.var .kB))) := by
    simp only [nspkMsg, nspkEnc]
    apply DeductionSystem.EqRel.congr (D := nspkSystem) NspkFunc.msg
    intro i; fin_cases i
    · exact DeductionSystem.EqRel.refl _
    · apply DeductionSystem.EqRel.congr (D := nspkSystem) NspkFunc.enc
      intro j; fin_cases j
      · exact DeductionSystem.EqRel.trans
          (DeductionSystem.EqRel.congr (D := nspkSystem) NspkFunc.snd fun k => by
            fin_cases k; exact nspkMsgM_dec_eq)
          (nspk_snd_pair _ _)
      · exact DeductionSystem.EqRel.refl _
  obtain ⟨hi0, hi1, hi2, hi4⟩ := nspkInit_stepContext_values
  obtain ⟨_, hf2, hf4, hf5, hf7⟩ := nspkStep8_stepContext_values []
  have hLen7 : (Trace.input nspkTraceA).length = 7 := by
    rw [nspkTraceA_input_eq, Trace.ofSent_length]; rfl
  have hget : ∀ (k : Fin (Trace.input nspkTraceA).length),
      ((Trace.input nspkTraceA).get k).msg =
        ([Term.var .nA, Term.var .a, Term.var .b, Term.var .kA, Term.var .kB,
          nspkInv (Term.var .kA), nspkMsgM] : List (nspkLang.Term NspkAtom))[k.val]'(by
            have hk := k.isLt; simp only [List.length_cons, List.length_nil]; omega) := by
    intro k; rw [List.get_eq_getElem]; simp only [nspkTraceA_input_eq, Trace.ofSent_getElem]
  unfold nspkActiveFrameA at hAcc ⊢
  rw [ActiveFrame.eval_eq_evalRaw]
  simp only [ActiveFrame.evalRaw_send_eq, ActiveFrame.evalRaw_recv_eq, ActiveFrame.evalRaw_nil_eq,
    List.nil_append, List.cons_append]
  refine Trace.Equiv.cons rfl (by rw [hget]; exact DeductionSystem.EqRel.refl _)
    (Trace.Equiv.cons rfl (by rw [hget]; exact DeductionSystem.EqRel.refl _)
      (Trace.Equiv.cons rfl (by rw [hget]; exact DeductionSystem.EqRel.refl _)
        (Trace.Equiv.cons rfl (by rw [hget]; exact DeductionSystem.EqRel.refl _)
          (Trace.Equiv.cons rfl (by rw [hget]; exact DeductionSystem.EqRel.refl _)
            (Trace.Equiv.cons rfl (by rw [hget]; exact DeductionSystem.EqRel.refl _)
              (Trace.Equiv.cons rfl ?_
                (Trace.Equiv.cons rfl (by rw [hget]; exact DeductionSystem.EqRel.refl _)
                  (Trace.Equiv.cons rfl ?_ (Trace.Equiv.nil nspkSystem)))))))))
  · dsimp only
    rw [nspkSystem.evalContext_subst, evalContext_nspkCtxMsg, evalContext_nspkCtxEnc,
      evalContext_nspkCtxPair, DeductionSystem.evalContext_var, DeductionSystem.evalContext_var,
      DeductionSystem.evalContext_var, DeductionSystem.evalContext_var,
      hi2, hi1, hi0, hi4, DeductionSystem.evalContext_var, DeductionSystem.evalContext_var,
      DeductionSystem.evalContext_var, DeductionSystem.evalContext_var]
    simp only [hget]
    exact DeductionSystem.EqRel.refl _
  · dsimp only
    rw [nspkSystem.evalContext_subst, evalContext_nspkCtxMsg, evalContext_nspkCtxEnc,
      evalContext_nspkCtxSnd, evalContext_nspkCtxDec, evalContext_nspkCtxPayload,
      DeductionSystem.evalContext_var, DeductionSystem.evalContext_var,
      DeductionSystem.evalContext_var, DeductionSystem.evalContext_var,
      hf2, hf7, hf5, hf4, DeductionSystem.evalContext_var, DeductionSystem.evalContext_var,
      DeductionSystem.evalContext_var, DeductionSystem.evalContext_var]
    simp only [hget]
    exact hstep8_eq

/-- Tampered input trace where the intruder replaces `N_A` with `N_bad` inside message `M`. -/
def nspkTamperedInput : Trace (nspkLang.Term NspkAtom) :=
  Trace.ofSent
    [ Term.var .nA, Term.var .a, Term.var .b, Term.var .kA, Term.var .kB,
      nspkInv (Term.var .kA),
      nspkMsg (Term.var .b) (nspkEnc (nspkPair (Term.var .nBad) (Term.var .nB)) (Term.var .kA)) ]

/-- **Section 2.4 (`main.tex:671-699`)**: `nspkActiveFrameA` is NOT a prudent implementation of
`nspkTraceA` because it accepts `nspkTamperedInput`, which violates the nonce check
`π₁(dec(payload(x_r), x_{K_A⁻¹})) =? x_{N_A}`. -/
theorem nspkActiveFrameA_not_prudent :
    ¬ nspkActiveFrameA.IsPrudentImplementation nspkTraceA := by
  intro hPrud
  have hLenBad : nspkTamperedInput.length = nspkActiveFrameA.numInputs := by
    simp only [nspkTamperedInput, Trace.ofSent_length]; rfl
  have hAccBad : nspkActiveFrameA.Accepts nspkTamperedInput := by
    refine ⟨Trace.isPositive_ofSent _, hLenBad, ?_⟩
    have htests : nspkActiveFrameA.allInputTests = [] := by
      simp only [nspkActiveFrameA, ActiveFrame.allInputTests_send, ActiveFrame.allInputTests_recv,
        ActiveFrame.allInputTests_nil, List.map_nil, List.append_nil]
      rfl
    rw [htests]
    exact nspkSystem.satisfiesTestSystem_nil _
  have hRef : nspkSystem.Refines nspkTamperedInput (Trace.input nspkTraceA) :=
    ((ActiveFrame.isPrudentImplementation_iff _ _).mp hPrud).2
      nspkTamperedInput (Trace.isPositive_ofSent _) hAccBad
  have hLenIn : (Trace.input nspkTraceA).length = 7 := by
    rw [nspkTraceA_input_eq, Trace.ofSent_length]; rfl
  let c₁ : nspkSystem.Context (Trace.input nspkTraceA).length :=
    nspkCtxFst (nspkCtxDec (nspkCtxPayload (Term.var ⟨6, by omega⟩)) (Term.var ⟨5, by omega⟩))
  let c₂ : nspkSystem.Context (Trace.input nspkTraceA).length := Term.var ⟨0, by omega⟩
  have hSatNorm : Trace.SatisfiesEq nspkSystem (Trace.input nspkTraceA) c₁ c₂ := by
    rw [Trace.satisfiesEq_iff, Trace.evalContext_eq, Trace.evalContext_eq]
    have hEq1 : nspkSystem.evalContext c₁ (fun i => ((Trace.input nspkTraceA).get i).msg) =
        nspkFst (nspkDec (nspkPayload nspkMsgM) (nspkInv (Term.var .kA))) := by
      simp only [c₁, evalContext_nspkCtxFst, evalContext_nspkCtxDec, evalContext_nspkCtxPayload,
        DeductionSystem.evalContext_var, List.get_eq_getElem, nspkTraceA_input_eq,
        Trace.ofSent_getElem]
      rfl
    have hEq2 : nspkSystem.evalContext c₂ (fun i => ((Trace.input nspkTraceA).get i).msg) =
        Term.var .nA := by
      simp only [c₂, DeductionSystem.evalContext_var, List.get_eq_getElem, nspkTraceA_input_eq,
        Trace.ofSent_getElem]; rfl
    rw [hEq1, hEq2]
    exact nspkMsgM_fst_eq
  have hSatBad := hRef.preserves_eq c₁ c₂ hSatNorm
  rw [Trace.satisfiesEq_iff, Trace.evalContext_eq, Trace.evalContext_eq,
    nspkSystem.evalContext_relabel, nspkSystem.evalContext_relabel] at hSatBad
  have hEval := nspkEval_sound hSatBad
  simp only [c₁, c₂, evalContext_nspkCtxFst, evalContext_nspkCtxDec, evalContext_nspkCtxPayload,
    DeductionSystem.evalContext_var, Function.comp_apply, List.get_eq_getElem, nspkTamperedInput,
    Trace.ofSent_getElem] at hEval
  change NspkVal.atom .nBad = NspkVal.atom .nA at hEval
  cases hEval

/-- Semantic characterization of `nspkCheckedActiveFrameA.allInputTests`: it tests the single
nonce-check equation `π₁(dec(payload(x_6), x_5)) =? x_0`. -/
private theorem nspkCheckedActiveFrameA_satisfiesTests_iff {α : Type*}
    (ms : Fin nspkCheckedActiveFrameA.numInputs → nspkLang.Term α) :
    nspkSystem.SatisfiesTestSystem nspkCheckedActiveFrameA.allInputTests ms ↔
      nspkSystem.EqRel
        (nspkFst (nspkDec (nspkPayload (ms ⟨6, by simp [nspkCheckedActiveFrameA]⟩))
          (ms ⟨5, by simp [nspkCheckedActiveFrameA]⟩)))
        (ms ⟨0, by simp [nspkCheckedActiveFrameA]⟩) := by
  obtain ⟨hf0, _, _, hf5, hf7⟩ := nspkStep8_stepContext_values [nspkNonceTest]
  have hall : (nspkCheckedActiveFrameA.allInputTests :
      nspkSystem.TestSystem (ActiveFrame.recv nspkStep7Frame [nspkNonceTest]).numInputs) =
      [(nspkNonceTest.1.subst (ActiveFrame.recv nspkStep7Frame [nspkNonceTest]).stepContext,
        nspkNonceTest.2.subst (ActiveFrame.recv nspkStep7Frame [nspkNonceTest]).stepContext)] := by
    unfold nspkCheckedActiveFrameA
    rw [ActiveFrame.allInputTests_send, ActiveFrame.allInputTests_recv]
    have hnil : (nspkStep7Frame.allInputTests.map fun p =>
        (p.1.relabel Fin.castSucc, p.2.relabel Fin.castSucc)) = [] := by
      simp only [ActiveFrame.allInputTests_send, ActiveFrame.allInputTests_recv,
        ActiveFrame.allInputTests_nil, List.map_nil, List.append_nil]
      rfl
    rw [hnil, List.nil_append, List.map_singleton]
    rfl
  let ms' : Fin (ActiveFrame.recv nspkStep7Frame [nspkNonceTest]).numInputs → nspkLang.Term α := ms
  have heval1 : nspkSystem.evalContext
      (nspkNonceTest.1.subst (ActiveFrame.recv nspkStep7Frame [nspkNonceTest]).stepContext) ms' =
      nspkFst (nspkDec (nspkPayload (ms ⟨6, by simp [nspkCheckedActiveFrameA]⟩))
        (ms ⟨5, by simp [nspkCheckedActiveFrameA]⟩)) := by
    rw [nspkSystem.evalContext_subst, evalContext_nspkCtxFst, evalContext_nspkCtxDec,
      evalContext_nspkCtxPayload, DeductionSystem.evalContext_var, DeductionSystem.evalContext_var,
      hf7, hf5, DeductionSystem.evalContext_var, DeductionSystem.evalContext_var]
    rfl
  have heval2 : nspkSystem.evalContext
      (nspkNonceTest.2.subst (ActiveFrame.recv nspkStep7Frame [nspkNonceTest]).stepContext) ms' =
      ms ⟨0, by simp [nspkCheckedActiveFrameA]⟩ := by
    rw [nspkSystem.evalContext_subst, DeductionSystem.evalContext_var, hf0,
      DeductionSystem.evalContext_var]
    rfl
  change nspkSystem.SatisfiesTestSystem
    (n := (ActiveFrame.recv nspkStep7Frame [nspkNonceTest]).numInputs)
    nspkCheckedActiveFrameA.allInputTests ms' ↔ _
  rw [hall, nspkSystem.satisfiesTestSystem_iff]
  simp only [List.mem_singleton, forall_eq, heval1, heval2]

/-- Adding the nonce-check test `π₁(dec(payload(x_r), x_{K_A⁻¹})) =? x_{N_A}` (`main.tex:698`)
yields an implementation `nspkCheckedActiveFrameA` that still implements `nspkTraceA` and rejects
the tampered input `nspkTamperedInput`. -/
theorem nspkCheckedActiveFrameA_implements_and_rejects :
    nspkCheckedActiveFrameA.IsImplementation nspkTraceA ∧
      ¬ nspkCheckedActiveFrameA.Accepts nspkTamperedInput := by
  constructor
  · have hLen : (Trace.input nspkTraceA).length = nspkCheckedActiveFrameA.numInputs := by
      rw [nspkTraceA_input_eq, Trace.ofSent_length]; rfl
    have hAcc : nspkCheckedActiveFrameA.Accepts (Trace.input nspkTraceA) := by
      refine ⟨Trace.isPositive_input _, hLen, ?_⟩
      rw [nspkCheckedActiveFrameA_satisfiesTests_iff]
      simp only [List.get_eq_getElem, nspkTraceA_input_eq, Trace.ofSent_getElem]
      dsimp only [Fin.cast]
      exact nspkMsgM_fst_eq
    rw [ActiveFrame.isImplementation_iff]
    refine ⟨hAcc, ?_⟩
    obtain ⟨hAcc0, hEq0⟩ :=
      (ActiveFrame.isImplementation_iff _ _).mp nspkActiveFrameA_implements_nspkTraceA
    have hSame : nspkCheckedActiveFrameA.eval (Trace.input nspkTraceA) hAcc =
        nspkActiveFrameA.eval (Trace.input nspkTraceA) hAcc0 := by
      unfold nspkCheckedActiveFrameA at hAcc ⊢
      unfold nspkActiveFrameA at hAcc0 ⊢
      rw [ActiveFrame.eval_eq_evalRaw, ActiveFrame.eval_eq_evalRaw,
        ActiveFrame.evalRaw_send_eq, ActiveFrame.evalRaw_send_eq,
        ActiveFrame.evalRaw_recv_eq, ActiveFrame.evalRaw_recv_eq,
        ActiveFrame.stepContext_recv_indep nspkStep7Frame [nspkNonceTest] ([])]
      rfl
    rwa [hSame]
  · intro hAccBad
    have hEq := (nspkCheckedActiveFrameA_satisfiesTests_iff _).mp hAccBad.satisfiesTests
    have hEval := nspkEval_sound hEq
    simp only [List.get_eq_getElem, nspkTamperedInput, Trace.ofSent_getElem] at hEval
    change NspkVal.atom .nBad = NspkVal.atom .nA at hEval
    cases hEval

end Papers.arxiv_2109_02802
