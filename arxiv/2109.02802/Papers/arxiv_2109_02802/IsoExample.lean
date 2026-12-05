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

public import Papers.arxiv_2109_02802.StaticEquivalence

import Mathlib.Data.Fin.VecNotation

/-!
# ISO/IEC 9797-1 Manual Authentication Mechanism 7a and Joint Witnesses (Section 4)

This module formalizes Section 4 ("Distributed implementation of a monitor", `main.tex:1203-1262`)
of Chevalier and Rusinowitch, *Implementing Security Protocol Monitors* (`arXiv:2109.02802`),
together with constructive `ReachabilityAlgorithm` and `FiniteBasisProperty` instances on the
4-ary hash deduction system `isoHashSystem`.

## Main definitions

- `isoHashSystem`: the free 4-ary hash deduction system (`h` public, `equations = ∅`).
- `isoHashReachability`, `isoHashFiniteBasis`: exact constructive reachability and finite-basis
  algorithms for `isoHashSystem`.
- `isoProtocol`, `isoProtocolImpl`, `isoMonitor`, `isoMonitorImpl`, `isoAttackDef`: the Section 4
  ISO/IEC 9797-1 protocol, its Theorem 2 prudent implementation, its monitor and monitor
  implementation, and the reflection attack.
- `isoAttackLog`, `isoNormalLog`: the attack and normal execution logs (`main.tex:1250-1255`).

## Main results

- `isoTraceA_computeImplementation_isSome`, `isoProtocolImpl_isPrudent`: joint non-vacuity
  witnesses for Theorems 1 and 2.
- `isoAttackPresentation_eq`: exact computation of the attack presentation `(isoAttackLog,
  isoNormalLog)`, witnessing Propositions 1 and 2.
- `isoAttack_detectable`, `isoAttack_monitor_synthesis_witness`: proof that `x_1 =? x_2`
  distinguishes the attack log from the normal log, witnessing Monitor Synthesis (Section 3.2).
- `isoAttack_not_staticallyEquivalent_and_withNonces_detectable`: joint non-vacuity witness for
  Theorem 3 (`theo:decidability`) on the Section 4 logs.
-/

public section

namespace Papers.arxiv_2109_02802

open FirstOrder FirstOrder.Language

/-! ### Free 4-ary hash deduction system with constructive Reachability and Finite Basis -/

/-- Single 4-ary hash function symbol `h` for the ISO/IEC 9797-1 protocol (Section 4,
`main.tex:1203-1262`). -/
inductive IsoHashFunc : ℕ → Type
  | h : IsoHashFunc 4
  deriving DecidableEq

/-- First-order signature with a single 4-ary hash symbol `h`. -/
abbrev isoHashLang : FirstOrder.Language.{0, 0} where
  Functions := IsoHashFunc
  Relations _ := PEmpty

/-- The free 4-ary hash deduction system (`equations = ∅`, `h` public) of Section 4. -/
abbrev isoHashSystem : DeductionSystem.{0} where
  lang := isoHashLang
  publicFuncs _ := Set.univ
  equations := ∅

/-- Applies the 4-ary hash `h(t₀, t₁, t₂, t₃)`. -/
def isoHash {α : Type*} (t₀ t₁ t₂ t₃ : isoHashLang.Term α) : isoHashLang.Term α :=
  Term.func IsoHashFunc.h ![t₀, t₁, t₂, t₃]

/-- Public context constructor `h(c₀, c₁, c₂, c₃)` in `isoHashSystem`. -/
def isoHashCtx {n : ℕ} (c₀ c₁ c₂ c₃ : isoHashSystem.Context n) : isoHashSystem.Context n :=
  Term.func ⟨IsoHashFunc.h, trivial⟩ ![c₀, c₁, c₂, c₃]

/-- In `isoHashSystem` (`equations = ∅`), `EqRel s t` coincides with syntactic equality `s = t`. -/
theorem isoHashSystem_eqRel_iff {α : Type*} {s t : isoHashLang.Term α} :
    isoHashSystem.EqRel s t ↔ s = t := by
  constructor
  · intro h
    refine isoHashSystem.eqRel_min (fun u v => u = v) ?_ (fun _ => rfl) (fun h => h.symm)
      (fun h₁ h₂ => h₁.trans h₂) (fun f _ _ ih => congrArg (Term.func f) (funext ih)) h
    intro u v huv
    exact False.elim huv
  · rintro rfl
    exact DeductionSystem.EqRel.refl _

/-- Enumerates all `isoHashSystem`-contexts `c` over `Λ` satisfying `c · Λ = t`. -/
def isoHashAllContexts {α : Type*} [DecidableEq α] (Λ : Trace (isoHashLang.Term α)) :
    isoHashLang.Term α → List (isoHashSystem.Context Λ.length)
  | t@(Term.var _) =>
      (List.finRange Λ.length).filterMap fun i =>
        if (Λ.get i).msg = t then some (Term.var i) else none
  | t@(Term.func IsoHashFunc.h ts) =>
      let vars := (List.finRange Λ.length).filterMap fun i =>
        if (Λ.get i).msg = t then some (Term.var i) else none
      let apps :=
        (isoHashAllContexts Λ (ts 0)).flatMap fun c0 =>
          (isoHashAllContexts Λ (ts 1)).flatMap fun c1 =>
            (isoHashAllContexts Λ (ts 2)).flatMap fun c2 =>
              (isoHashAllContexts Λ (ts 3)).map fun c3 =>
                isoHashCtx c0 c1 c2 c3
      vars ++ apps

/-- Exact characterization: `c ∈ isoHashAllContexts Λ t` iff
`Trace.evalContext isoHashSystem Λ c = t`. -/
theorem mem_isoHashAllContexts_iff {α : Type*} [DecidableEq α]
    (Λ : Trace (isoHashLang.Term α)) (t : isoHashLang.Term α)
    (c : isoHashSystem.Context Λ.length) :
    c ∈ isoHashAllContexts Λ t ↔ Trace.evalContext isoHashSystem Λ c = t := by
  induction t generalizing c with
  | var u =>
    simp only [isoHashAllContexts, List.mem_filterMap, List.mem_finRange, true_and,
      Trace.evalContext_eq]
    constructor
    · rintro ⟨i, hi⟩
      by_cases heq : (Λ.get i).msg = Term.var u
      · simp only [heq, ↓reduceIte, Option.some.injEq] at hi
        subst hi
        simpa only [DeductionSystem.evalContext_var] using heq
      · simp only [heq, ↓reduceIte, reduceCtorEq] at hi
    · intro h
      cases c with
      | var i =>
        refine ⟨i, ?_⟩
        simp only [DeductionSystem.evalContext_var] at h
        simp only [h, ↓reduceIte]
      | func f ts =>
        simp only [DeductionSystem.evalContext_func, reduceCtorEq] at h
  | @func n f ts ih =>
    cases f
    simp only [isoHashAllContexts, List.mem_append, List.mem_filterMap, List.mem_finRange,
      true_and, List.mem_flatMap, List.mem_map, Trace.evalContext_eq]
    constructor
    · rintro (⟨i, hi⟩ | ⟨c0, hc0, c1, hc1, c2, hc2, c3, hc3, rfl⟩)
      · by_cases heq : (Λ.get i).msg = Term.func IsoHashFunc.h ts
        · simp only [heq, ↓reduceIte, Option.some.injEq] at hi
          subst hi
          simpa only [DeductionSystem.evalContext_var] using heq
        · simp only [heq, ↓reduceIte, reduceCtorEq] at hi
      · simp only [isoHashCtx, DeductionSystem.evalContext_func]
        congr 1
        funext k
        fin_cases k
        · rw [← Trace.evalContext_eq]; exact (ih 0 c0).mp hc0
        · rw [← Trace.evalContext_eq]; exact (ih 1 c1).mp hc1
        · rw [← Trace.evalContext_eq]; exact (ih 2 c2).mp hc2
        · rw [← Trace.evalContext_eq]; exact (ih 3 c3).mp hc3
    · intro h
      cases c with
      | var i =>
        left
        refine ⟨i, ?_⟩
        simp only [DeductionSystem.evalContext_var] at h
        simp only [h, ↓reduceIte]
      | @func m g cs =>
        cases g with
        | mk fn _ =>
          cases fn
          right
          simp only [DeductionSystem.evalContext_func, Term.func.injEq, heq_eq_eq, true_and] at h
          refine ⟨cs 0, (ih 0 (cs 0)).mpr (by rw [Trace.evalContext_eq]; exact congrFun h 0),
            cs 1, (ih 1 (cs 1)).mpr (by rw [Trace.evalContext_eq]; exact congrFun h 1),
            cs 2, (ih 2 (cs 2)).mpr (by rw [Trace.evalContext_eq]; exact congrFun h 2),
            cs 3, (ih 3 (cs 3)).mpr (by rw [Trace.evalContext_eq]; exact congrFun h 3), ?_⟩
          simp only [isoHashCtx]
          congr 1
          funext k
          fin_cases k <;> rfl

/-- Constructive `ReachabilityAlgorithm` for `isoHashSystem` (witnessing Theorem 1). -/
def isoHashReachability (α : Type) [DecidableEq α] : isoHashSystem.ReachabilityAlgorithm α where
  find Λ t := (isoHashAllContexts Λ t).head?
  spec_some {Λ t c} _ h := by
    have hmem : c ∈ isoHashAllContexts Λ t := List.mem_of_head? h
    exact isoHashSystem_eqRel_iff.mpr ((mem_isoHashAllContexts_iff Λ t c).mp hmem)
  spec_none {Λ t} _ h c hEq := by
    have hmem : c ∈ isoHashAllContexts Λ t :=
      (mem_isoHashAllContexts_iff Λ t c).mpr (isoHashSystem_eqRel_iff.mp hEq)
    have hnil : isoHashAllContexts Λ t = [] := List.head?_eq_none_iff.mp h
    rw [hnil] at hmem
    exact List.not_mem_nil hmem

/-- Constructive `FiniteBasisProperty` for `isoHashSystem` (witnessing Theorem 2 and Monitor
Synthesis): for any positive trace `Λ`, `P_Λ^f` collects all pairs `(c, x_j)` where
`c · Λ = m_j`. -/
def isoHashFiniteBasis (α : Type) [DecidableEq α] : isoHashSystem.FiniteBasisProperty α where
  basis Λ :=
    (List.finRange Λ.length).flatMap fun j =>
      (isoHashAllContexts Λ (Λ.get j).msg).map fun c => (c, Term.var j)
  basis_iff {Λ Λ'} hpos hpos' hlen := by
    rw [isoHashSystem.refines_iff_of_isPositive hpos' hpos hlen,
      isoHashSystem.satisfiesTestSystem_iff]
    constructor
    · intro hRef eq heq
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at heq
      obtain ⟨j, c, hc, rfl⟩ := heq
      have hSat : Trace.SatisfiesEq isoHashSystem Λ c (Term.var j) := by
        rw [Trace.satisfiesEq_iff, isoHashSystem_eqRel_iff,
          (mem_isoHashAllContexts_iff Λ _ c).mp hc,
          Trace.evalContext_eq, DeductionSystem.evalContext_var]
      have hSat' := hRef c (Term.var j) hSat
      rw [Trace.satisfiesEq_iff, Trace.evalContext_eq, Trace.evalContext_eq,
        isoHashSystem.evalContext_relabel, isoHashSystem.evalContext_relabel] at hSat'
      exact hSat'
    · intro hBasis c₁ c₂ hSat
      rw [Trace.satisfiesEq_iff, isoHashSystem_eqRel_iff] at hSat ⊢
      have hBasis' : ∀ (j : Fin Λ.length) (c : isoHashSystem.Context Λ.length),
          Trace.evalContext isoHashSystem Λ c = (Λ.get j).msg →
          Trace.evalContext isoHashSystem Λ' (c.relabel (Fin.cast hlen.symm)) =
            (Λ'.get (j.cast hlen.symm)).msg := by
        intro j c hc
        have hmem : (c, (Term.var j : isoHashSystem.Context Λ.length)) ∈
            (List.finRange Λ.length).flatMap fun j =>
              (isoHashAllContexts Λ (Λ.get j).msg).map fun c =>
                (c, (Term.var j : isoHashSystem.Context Λ.length)) := by
          rw [List.mem_flatMap]
          exact ⟨j, List.mem_finRange j,
            List.mem_map_of_mem ((mem_isoHashAllContexts_iff Λ _ c).mpr hc)⟩
        have hEq := isoHashSystem_eqRel_iff.mp (hBasis (c, Term.var j) hmem)
        simp only [DeductionSystem.evalContext_var] at hEq
        rw [Trace.evalContext_eq, isoHashSystem.evalContext_relabel]
        exact hEq
      -- Structural induction on `c₁` (and `c₂`) using injectivity of `h`.
      induction c₁ generalizing c₂ with
      | var i =>
        rw [Trace.evalContext_eq, DeductionSystem.evalContext_var] at hSat
        have h2 := hBasis' i c₂ hSat.symm
        rw [h2, Trace.evalContext_eq, isoHashSystem.evalContext_relabel,
          DeductionSystem.evalContext_var]
        rfl
      | @func n₁ f₁ ts₁ ih =>
        cases f₁ with
        | mk fn₁ _ =>
          cases fn₁
          cases c₂ with
          | var j =>
            rw [Trace.evalContext_eq isoHashSystem Λ (Term.var j),
              DeductionSystem.evalContext_var] at hSat
            have h1 := hBasis' j (Term.func ⟨IsoHashFunc.h, trivial⟩ ts₁) hSat
            rw [h1, Trace.evalContext_eq, isoHashSystem.evalContext_relabel,
              DeductionSystem.evalContext_var]
            rfl
          | @func n₂ f₂ ts₂ =>
            cases f₂ with
            | mk fn₂ _ =>
              cases fn₂
              simp only [Trace.evalContext_eq, DeductionSystem.evalContext_func,
                Term.func.injEq, heq_eq_eq, true_and] at hSat
              simp only [Trace.evalContext_eq, Term.relabel, DeductionSystem.evalContext_func]
              congr 1
              funext k
              have hk := ih k (ts₂ k) (by
                rw [Trace.evalContext_eq, Trace.evalContext_eq]
                exact congrFun hSat k)
              simpa only [Trace.evalContext_eq] using hk

/-! ### Section 4: ISO/IEC 9797-1 Manual Authentication Mechanism 7a (`main.tex:1203-1262`) -/

/-- Strands for the Section 4 ISO/IEC 9797-1 protocol and attack execution (`roleA`, `roleB`,
honest participant `partA`, dishonest intruder `partI`). -/
inductive IsoStrand : Type
  | roleA | roleB | partA | partI
  deriving DecidableEq, Ord

/-- Linear order on `IsoStrand`. -/
instance : LinearOrder IsoStrand :=
  LinearOrder.lift'
    (fun s : IsoStrand =>
      match s with | .roleA => (0 : ℕ) | .roleB => 1 | .partA => 2 | .partI => 3)
    (fun x y h => by cases x <;> cases y <;> cases h <;> rfl)

/-- Free constants in `ℕ ⊕ PEmpty` for ISO/IEC 9797-1 (`A`, `B`, `D`, `R`, `k_A`, `k_B`),
using `C = ℕ` so `[Infinite ℕ]` directly instantiates Theorem 3. -/
abbrev IsoTerm : Type := isoHashLang.Term (ℕ ⊕ PEmpty)

/-- Constant `A`. -/
def isoA : IsoTerm := Term.var (Sum.inl 0)
/-- Constant `B`. -/
def isoB : IsoTerm := Term.var (Sum.inl 1)
/-- Constant `D`. -/
def isoD : IsoTerm := Term.var (Sum.inl 2)
/-- Constant `R`. -/
def isoR : IsoTerm := Term.var (Sum.inl 3)
/-- Key `k_A`. -/
def isoKA : IsoTerm := Term.var (Sum.inl 4)
/-- Key `k_B`. -/
def isoKB : IsoTerm := Term.var (Sum.inl 5)

/-- Role `A` trace in ISO/IEC 9797-1 (`main.tex:1210-1215`, `1236`):
`?A, ?B, ?D, ?R, ?k_A, !h(A,D,k_A,R), ?h(A,D,k_B,R), !k_A, ?k_B`. -/
def isoTraceA : Trace IsoTerm :=
  [ ⟨.recv, isoA⟩, ⟨.recv, isoB⟩, ⟨.recv, isoD⟩, ⟨.recv, isoR⟩, ⟨.recv, isoKA⟩,
    ⟨.send, isoHash isoA isoD isoKA isoR⟩,
    ⟨.recv, isoHash isoA isoD isoKB isoR⟩,
    ⟨.send, isoKA⟩,
    ⟨.recv, isoKB⟩ ]

/-- Role `B` trace in ISO/IEC 9797-1:
`?A, ?B, ?D, ?R, ?k_B, ?h(A,D,k_A,R), !h(A,D,k_B,R), ?k_A, !k_B`. -/
def isoTraceB : Trace IsoTerm :=
  [ ⟨.recv, isoA⟩, ⟨.recv, isoB⟩, ⟨.recv, isoD⟩, ⟨.recv, isoR⟩, ⟨.recv, isoKB⟩,
    ⟨.recv, isoHash isoA isoD isoKA isoR⟩,
    ⟨.send, isoHash isoA isoD isoKB isoR⟩,
    ⟨.recv, isoKA⟩,
    ⟨.send, isoKB⟩ ]

/-- Protocol `P = ({A, B}, tr_P)` for ISO/IEC 9797-1 (`main.tex:1229`). -/
def isoProtocol : Protocol isoHashSystem IsoStrand (ℕ ⊕ PEmpty) where
  strands := {.roleA, .roleB}
  trace s := match s with | .roleA => isoTraceA | .roleB => isoTraceB | _ => []

/-- Monitor role `A` trace `tr_M(A)` (`main.tex:1236`):
`?A, ?B, ?D, ?R, ?k_A, !h(A,D,k_A,R), ?h(A,D,k_B,R), !h(A,D,k_B,R), ?k_B`. -/
def isoMonitorTraceA : Trace IsoTerm :=
  [ ⟨.recv, isoA⟩, ⟨.recv, isoB⟩, ⟨.recv, isoD⟩, ⟨.recv, isoR⟩, ⟨.recv, isoKA⟩,
    ⟨.send, isoHash isoA isoD isoKA isoR⟩,
    ⟨.recv, isoHash isoA isoD isoKB isoR⟩,
    ⟨.send, isoHash isoA isoD isoKB isoR⟩,
    ⟨.recv, isoKB⟩ ]

/-- Monitor role `B` trace `tr_M(B) = ?(input(tr_P(B)))`, sending nothing to the log
(`main.tex:1237`). -/
def isoMonitorTraceB : Trace IsoTerm :=
  Trace.ofRecv ((Trace.input isoTraceB).map LabeledMsg.msg)

/-- Monitor `M = ({A, B}, tr_M)` for `isoProtocol` (`main.tex:1232-1239`). -/
def isoMonitor : Protocol isoHashSystem IsoStrand (ℕ ⊕ PEmpty) where
  strands := {.roleA, .roleB}
  trace s := match s with | .roleA => isoMonitorTraceA | .roleB => isoMonitorTraceB | _ => []

/-- Helper 5-receive prefix for ISO/IEC 9797-1 active frames. -/
private abbrev isoRecv5 : ActiveFrame isoHashSystem 5 :=
  ActiveFrame.recv (ActiveFrame.recv (ActiveFrame.recv (ActiveFrame.recv
    (ActiveFrame.recv ActiveFrame.nil []) []) []) []) []

/-- Explicit active frame implementing `isoTraceA`. -/
private abbrev isoFrameA : ActiveFrame isoHashSystem 9 :=
  ActiveFrame.recv
    (ActiveFrame.send
      (ActiveFrame.recv
        (ActiveFrame.send isoRecv5
          (isoHashCtx (Term.var 0) (Term.var 2) (Term.var 4) (Term.var 3))) [])
      (Term.var 4)) []

/-- Explicit active frame implementing `isoTraceB`. -/
private abbrev isoFrameB : ActiveFrame isoHashSystem 9 :=
  ActiveFrame.send
    (ActiveFrame.recv
      (ActiveFrame.send
        (ActiveFrame.recv isoRecv5 [])
        (isoHashCtx (Term.var 0) (Term.var 2) (Term.var 4) (Term.var 3))) [])
    (Term.var 4)

/-- Explicit monitor active frame `Φ_M(A)` from Section 4 (`main.tex:1244`). -/
def isoMonitorFrameA : ActiveFrame isoHashSystem 9 :=
  ActiveFrame.recv
    (ActiveFrame.send
      (ActiveFrame.recv
        (ActiveFrame.send isoRecv5
          (isoHashCtx (Term.var 0) (Term.var 2) (Term.var 4) (Term.var 3))) [])
      (Term.var 6)) []

/-- Explicit monitor active frame `Φ_M(B)` (7 receive steps, no sends). -/
def isoMonitorFrameB : ActiveFrame isoHashSystem 7 :=
  ActiveFrame.recv (ActiveFrame.recv isoRecv5 []) []

/-- Helper computing `stepContext` values of `isoRecv5`. -/
private theorem isoRecv5_stepContext :
    isoRecv5.stepContext 0 = Term.var ⟨0, by simp [isoRecv5]⟩ ∧
      isoRecv5.stepContext 2 = Term.var ⟨2, by simp [isoRecv5]⟩ ∧
      isoRecv5.stepContext 3 = Term.var ⟨3, by simp [isoRecv5]⟩ ∧
      isoRecv5.stepContext 4 = Term.var ⟨4, by simp [isoRecv5]⟩ := by
  have h0 : isoRecv5.stepContext 0 = Term.var ⟨0, by simp [isoRecv5]⟩ := by
    change isoRecv5.stepContext (Fin.castSucc (Fin.castSucc (Fin.castSucc
      (Fin.castSucc (Fin.last 0))))) = _
    simp only [ActiveFrame.stepContext_recv_castSucc, ActiveFrame.stepContext_recv_last,
      Term.relabel]
    congr 1
  have h2 : isoRecv5.stepContext 2 = Term.var ⟨2, by simp [isoRecv5]⟩ := by
    change isoRecv5.stepContext (Fin.castSucc (Fin.castSucc (Fin.last 2))) = _
    simp only [ActiveFrame.stepContext_recv_castSucc, ActiveFrame.stepContext_recv_last,
      Term.relabel]
    congr 1
  have h3 : isoRecv5.stepContext 3 = Term.var ⟨3, by simp [isoRecv5]⟩ := by
    change isoRecv5.stepContext (Fin.castSucc (Fin.last 3)) = _
    simp only [ActiveFrame.stepContext_recv_castSucc, ActiveFrame.stepContext_recv_last,
      Term.relabel]
    congr 1
  have h4 : isoRecv5.stepContext 4 = Term.var ⟨4, by simp [isoRecv5]⟩ := by
    change isoRecv5.stepContext (Fin.last 4) = _
    simp only [ActiveFrame.stepContext_recv_last]
    congr 1
  exact ⟨h0, h2, h3, h4⟩

/-- Helper: substituting into a 4-ary `![t₀, t₁, t₂, t₃]` vector. -/
private theorem subst_vec4 {L : FirstOrder.Language.{0, 0}} {α β : Type*}
    (t₀ t₁ t₂ t₃ : L.Term α) (σ : α → L.Term β) :
    (fun i : Fin 4 => (![t₀, t₁, t₂, t₃] i).subst σ) =
      ![t₀.subst σ, t₁.subst σ, t₂.subst σ, t₃.subst σ] := by
  funext i; fin_cases i <;> rfl

/-- Helper: evaluating `isoHashCtx` on a tuple yields `isoHash`. -/
private theorem evalContext_isoHashCtx {n : ℕ} {α : Type*}
    (c₀ c₁ c₂ c₃ : isoHashSystem.Context n) (ms : Fin n → isoHashLang.Term α) :
    isoHashSystem.evalContext (isoHashCtx c₀ c₁ c₂ c₃) ms =
      isoHash (isoHashSystem.evalContext c₀ ms) (isoHashSystem.evalContext c₁ ms)
        (isoHashSystem.evalContext c₂ ms) (isoHashSystem.evalContext c₃ ms) := by
  simp only [isoHashCtx, isoHash, DeductionSystem.evalContext_func]
  congr 1; funext k; fin_cases k <;> rfl

/-- Equal traces are `isoHashSystem`-equivalent. -/
private theorem iso_traceEquiv_of_eq {Λ₁ Λ₂ : Trace IsoTerm} (h : Λ₁ = Λ₂) :
    Trace.Equiv isoHashSystem Λ₁ Λ₂ := by
  subst h
  induction Λ₁ with
  | nil => exact Trace.Equiv.nil isoHashSystem
  | cons _ _ ih => exact Trace.Equiv.cons rfl (DeductionSystem.EqRel.refl _) ih

/-- Any frame with empty `allInputTests` accepts `Trace.input Λ` when lengths match. -/
private theorem iso_accepts_of_allInputTests_nil {n : ℕ} {φ : ActiveFrame isoHashSystem n}
    {Λ : Trace IsoTerm} (hlen : (Trace.input Λ).length = φ.numInputs)
    (ht : φ.allInputTests = []) : φ.Accepts (Trace.input Λ) :=
  ⟨Trace.isPositive_input _, hlen, ht ▸ isoHashSystem.satisfiesTestSystem_nil _⟩

/-- Indexed message lookup when `Trace.input Λ = Trace.ofSent ms`. -/
private theorem iso_input_get_msg {Λ : Trace IsoTerm} {ms : List IsoTerm}
    (hIn : Trace.input Λ = Trace.ofSent ms) (k : Fin (Trace.input Λ).length) :
    ((Trace.input Λ).get k).msg = ms[k.val]'(by
      have hlen : (Trace.input Λ).length = ms.length := by rw [hIn, Trace.ofSent_length]
      exact hlen ▸ k.isLt) := by
  rw [List.get_eq_getElem]; simp only [hIn, Trace.ofSent_getElem]

/-- An active frame implements `Λ` once it accepts `Trace.input Λ` and `evalRaw` equals `Λ`. -/
private theorem iso_impl_of_evalRaw_eq {n : ℕ} {φ : ActiveFrame isoHashSystem n}
    {Λ : Trace IsoTerm} (hAcc : φ.Accepts (Trace.input Λ))
    (hEq : φ.evalRaw (fun i => ((Trace.input Λ).get (Fin.cast hAcc.length_eq.symm i)).msg) = Λ) :
    φ.IsImplementation Λ :=
  (ActiveFrame.isImplementation_iff φ Λ).mpr ⟨hAcc, by
    rw [ActiveFrame.eval_eq_evalRaw]
    exact iso_traceEquiv_of_eq hEq⟩

/-- `isoTraceA` is executable (witnessed by `isoFrameA`). -/
theorem isoTraceA_executable : isoHashSystem.IsExecutable isoTraceA := by
  rw [isoHashSystem.isExecutable_iff]
  refine ⟨9, isoFrameA, ?_⟩
  have hIn : Trace.input isoTraceA = Trace.ofSent
      [isoA, isoB, isoD, isoR, isoKA, isoHash isoA isoD isoKB isoR, isoKB] := by
    simp only [isoTraceA, Trace.input_cons_recv, Trace.input_cons_send, Trace.input_nil,
      Trace.ofSent_cons, Trace.ofSent_nil]
  have hLen : (Trace.input isoTraceA).length = isoFrameA.numInputs := by
    rw [hIn, Trace.ofSent_length]; rfl
  have hAcc : isoFrameA.Accepts (Trace.input isoTraceA) :=
    iso_accepts_of_allInputTests_nil hLen (by
      simp only [ActiveFrame.allInputTests_recv, ActiveFrame.allInputTests_send,
        ActiveFrame.allInputTests_nil, List.map_nil, List.append_nil]; rfl)
  obtain ⟨h0, h2, h3, h4⟩ := isoRecv5_stepContext
  have hstep8 : (ActiveFrame.recv (ActiveFrame.send isoRecv5
      (isoHashCtx (Term.var 0) (Term.var 2) (Term.var 4) (Term.var 3))) []).stepContext 4 =
      Term.var ⟨4, by simp [isoRecv5]⟩ := by
    change (ActiveFrame.recv (ActiveFrame.send isoRecv5 _) []).stepContext
      (Fin.castSucc (Fin.castSucc (Fin.last 4))) = _
    simp only [ActiveFrame.stepContext_recv_castSucc, ActiveFrame.stepContext_send_castSucc,
      show (Fin.last 4 : Fin 5) = 4 from rfl, h4, Term.relabel]
    congr 1
  refine iso_impl_of_evalRaw_eq hAcc ?_
  simp only [ActiveFrame.evalRaw_recv_eq, ActiveFrame.evalRaw_send_eq, ActiveFrame.evalRaw_nil_eq,
    List.nil_append, List.cons_append, isoHashSystem.evalContext_subst, evalContext_isoHashCtx,
    DeductionSystem.evalContext_var, h0, h2, h4, h3, hstep8, iso_input_get_msg hIn]
  rfl

/-- `isoTraceB` is executable (witnessed by `isoFrameB`). -/
theorem isoTraceB_executable : isoHashSystem.IsExecutable isoTraceB := by
  rw [isoHashSystem.isExecutable_iff]
  refine ⟨9, isoFrameB, ?_⟩
  have hIn : Trace.input isoTraceB = Trace.ofSent
      [isoA, isoB, isoD, isoR, isoKB, isoHash isoA isoD isoKA isoR, isoKA] := by
    simp only [isoTraceB, Trace.input_cons_recv, Trace.input_cons_send, Trace.input_nil,
      Trace.ofSent_cons, Trace.ofSent_nil]
  have hLen : (Trace.input isoTraceB).length = isoFrameB.numInputs := by
    rw [hIn, Trace.ofSent_length]; rfl
  have hAcc : isoFrameB.Accepts (Trace.input isoTraceB) :=
    iso_accepts_of_allInputTests_nil hLen (by
      simp only [ActiveFrame.allInputTests_recv, ActiveFrame.allInputTests_send,
        ActiveFrame.allInputTests_nil, List.map_nil, List.append_nil]; rfl)
  obtain ⟨h0, h2, h3, h4⟩ := isoRecv5_stepContext
  have h6_0 : (ActiveFrame.recv isoRecv5 []).stepContext 0 =
      Term.var ⟨0, by simp [isoRecv5]⟩ := by
    change (ActiveFrame.recv isoRecv5 []).stepContext (Fin.castSucc 0) = _
    rw [ActiveFrame.stepContext_recv_castSucc, h0]; simp only [Term.relabel]
    congr 1
  have h6_2 : (ActiveFrame.recv isoRecv5 []).stepContext 2 =
      Term.var ⟨2, by simp [isoRecv5]⟩ := by
    change (ActiveFrame.recv isoRecv5 []).stepContext (Fin.castSucc 2) = _
    rw [ActiveFrame.stepContext_recv_castSucc, h2]; simp only [Term.relabel]
    congr 1
  have h6_3 : (ActiveFrame.recv isoRecv5 []).stepContext 3 =
      Term.var ⟨3, by simp [isoRecv5]⟩ := by
    change (ActiveFrame.recv isoRecv5 []).stepContext (Fin.castSucc 3) = _
    rw [ActiveFrame.stepContext_recv_castSucc, h3]; simp only [Term.relabel]
    congr 1
  have h6_4 : (ActiveFrame.recv isoRecv5 []).stepContext 4 =
      Term.var ⟨4, by simp [isoRecv5]⟩ := by
    change (ActiveFrame.recv isoRecv5 []).stepContext (Fin.castSucc 4) = _
    rw [ActiveFrame.stepContext_recv_castSucc, h4]; simp only [Term.relabel]
    congr 1
  have hstep9 : (ActiveFrame.recv (ActiveFrame.send (ActiveFrame.recv isoRecv5 [])
      (isoHashCtx (Term.var 0) (Term.var 2) (Term.var 4) (Term.var 3))) []).stepContext 4 =
      Term.var ⟨4, by simp [isoRecv5]⟩ := by
    change (ActiveFrame.recv (ActiveFrame.send (ActiveFrame.recv isoRecv5 []) _) []).stepContext
      (Fin.castSucc (Fin.castSucc 4)) = _
    rw [ActiveFrame.stepContext_recv_castSucc, ActiveFrame.stepContext_send_castSucc, h6_4]
    simp only [Term.relabel]; congr 1
  refine iso_impl_of_evalRaw_eq hAcc ?_
  simp only [ActiveFrame.evalRaw_recv_eq, ActiveFrame.evalRaw_send_eq, ActiveFrame.evalRaw_nil_eq,
    List.nil_append, List.cons_append, isoHashSystem.evalContext_subst, evalContext_isoHashCtx,
    DeductionSystem.evalContext_var, h6_0, h6_2, h6_4, h6_3, hstep9, iso_input_get_msg hIn]
  rfl

/-- `isoMonitorFrameA` implements `isoMonitorTraceA`. -/
theorem isoMonitorFrameA_implements : isoMonitorFrameA.IsImplementation isoMonitorTraceA := by
  have hIn : Trace.input isoMonitorTraceA = Trace.ofSent
      [isoA, isoB, isoD, isoR, isoKA, isoHash isoA isoD isoKB isoR, isoKB] := by
    simp only [isoMonitorTraceA, Trace.input_cons_recv, Trace.input_cons_send, Trace.input_nil,
      Trace.ofSent_cons, Trace.ofSent_nil]
  have hLen : (Trace.input isoMonitorTraceA).length = isoMonitorFrameA.numInputs := by
    rw [hIn, Trace.ofSent_length]; rfl
  have hAcc : isoMonitorFrameA.Accepts (Trace.input isoMonitorTraceA) :=
    iso_accepts_of_allInputTests_nil hLen (by
      simp only [isoMonitorFrameA, ActiveFrame.allInputTests_recv, ActiveFrame.allInputTests_send,
        ActiveFrame.allInputTests_nil, List.map_nil, List.append_nil]; rfl)
  obtain ⟨h0, h2, h3, h4⟩ := isoRecv5_stepContext
  have hstep8 : (ActiveFrame.recv (ActiveFrame.send isoRecv5
      (isoHashCtx (Term.var 0) (Term.var 2) (Term.var 4) (Term.var 3))) []).stepContext 6 =
      Term.var ⟨5, by simp [isoRecv5]⟩ := by
    change (ActiveFrame.recv (ActiveFrame.send isoRecv5 _) []).stepContext (Fin.last 6) = _
    rw [ActiveFrame.stepContext_recv_last]; congr 1
  unfold isoMonitorFrameA at hAcc ⊢
  refine iso_impl_of_evalRaw_eq hAcc ?_
  simp only [ActiveFrame.evalRaw_recv_eq, ActiveFrame.evalRaw_send_eq, ActiveFrame.evalRaw_nil_eq,
    List.nil_append, List.cons_append, isoHashSystem.evalContext_subst, evalContext_isoHashCtx,
    DeductionSystem.evalContext_var, h0, h2, h4, h3, hstep8, iso_input_get_msg hIn]
  rfl

/-- `isoMonitorFrameB` implements `isoMonitorTraceB`. -/
theorem isoMonitorFrameB_implements : isoMonitorFrameB.IsImplementation isoMonitorTraceB := by
  have hB : isoMonitorTraceB = Trace.ofRecv
      [isoA, isoB, isoD, isoR, isoKB, isoHash isoA isoD isoKA isoR, isoKA] := by
    simp only [isoMonitorTraceB, isoTraceB, Trace.input_cons_recv, Trace.input_cons_send,
      Trace.input_nil, List.map_cons, List.map_nil]
  have hIn : Trace.input isoMonitorTraceB = Trace.ofSent
      [isoA, isoB, isoD, isoR, isoKB, isoHash isoA isoD isoKA isoR, isoKA] := by
    rw [hB, Trace.input_ofRecv]
  have hLen : (Trace.input isoMonitorTraceB).length = isoMonitorFrameB.numInputs := by
    rw [hIn, Trace.ofSent_length]; rfl
  have hAcc : isoMonitorFrameB.Accepts (Trace.input isoMonitorTraceB) :=
    iso_accepts_of_allInputTests_nil hLen (by
      simp only [isoMonitorFrameB, ActiveFrame.allInputTests_recv, ActiveFrame.allInputTests_nil,
        List.map_nil, List.append_nil]; rfl)
  unfold isoMonitorFrameB at hAcc ⊢
  refine iso_impl_of_evalRaw_eq hAcc ?_
  simp only [ActiveFrame.evalRaw_recv_eq, ActiveFrame.evalRaw_nil_eq, List.nil_append,
    List.cons_append, iso_input_get_msg hIn]
  conv_rhs => rw [hB]
  simp only [Trace.ofRecv_cons, Trace.ofRecv_nil]
  rfl

/-- `isoMonitor` is a valid protocol monitor for `isoProtocol` (Definition 13). -/
theorem isoMonitor_isMonitorFor : isoMonitor.IsMonitorFor isoProtocol := by
  rw [Protocol.isMonitorFor_iff, Protocol.isExecutable_iff]
  refine ⟨rfl, ?_, ?_⟩
  · intro ξ hξ
    simp only [isoMonitor, Finset.mem_insert, Finset.mem_singleton] at hξ
    rcases hξ with rfl | rfl
    · exact (isoHashSystem.isExecutable_iff _).mpr
        ⟨9, isoMonitorFrameA, isoMonitorFrameA_implements⟩
    · exact (isoHashSystem.isExecutable_iff _).mpr
        ⟨7, isoMonitorFrameB, isoMonitorFrameB_implements⟩
  · intro ξ hξ
    simp only [isoMonitor, isoProtocol, Finset.mem_insert, Finset.mem_singleton] at hξ ⊢
    rcases hξ with rfl | rfl
    · simp only [isoMonitorTraceA, isoTraceA, Trace.input_cons_recv, Trace.input_cons_send,
        Trace.input_nil]
    · simp only [isoMonitorTraceB, isoTraceB, Trace.input_cons_recv, Trace.input_cons_send,
        Trace.input_nil, List.map_cons, List.map_nil, Trace.input_ofRecv, Trace.ofSent_cons,
        Trace.ofSent_nil]

/-- Joint non-vacuity witness for **Theorem 1**: `computeImplementation` succeeds on `isoTraceA`. -/
theorem isoTraceA_computeImplementation_isSome :
    (isoHashSystem.computeImplementation (isoHashReachability _) isoTraceA).isSome :=
  (isoHashSystem.computeImplementation_isSome_iff _ _).mpr isoTraceA_executable

/-- Prudent protocol implementation `I_P` of `isoProtocol`, synthesized constructively via
**Theorem 2 (`prudentImplementationOfExecutable`)**! -/
def isoProtocolImpl : ProtocolImplementation isoHashSystem IsoStrand where
  strands := {.roleA, .roleB}
  frameLen s := (isoProtocol.trace s).length
  frame s :=
    match s with
    | .roleA =>
        (isoHashSystem.prudentImplementationOfExecutable
          (isoHashReachability _) (isoHashFiniteBasis _) isoTraceA isoTraceA_executable).val
    | .roleB =>
        (isoHashSystem.prudentImplementationOfExecutable
          (isoHashReachability _) (isoHashFiniteBasis _) isoTraceB isoTraceB_executable).val
    | .partA => ActiveFrame.nil
    | .partI => ActiveFrame.nil

/-- `isoProtocolImpl` is a prudent implementation of `isoProtocol` (via Theorem 2). -/
theorem isoProtocolImpl_isPrudent : isoProtocolImpl.IsPrudentImplOf isoProtocol := by
  rw [ProtocolImplementation.isPrudentImplOf_iff]
  refine ⟨rfl, fun ξ hξ => ?_⟩
  simp only [isoProtocol, Finset.mem_insert, Finset.mem_singleton] at hξ
  rcases hξ with rfl | rfl
  · exact (isoHashSystem.prudentImplementationOfExecutable
      (isoHashReachability _) (isoHashFiniteBasis _) isoTraceA isoTraceA_executable).property
  · exact (isoHashSystem.prudentImplementationOfExecutable
      (isoHashReachability _) (isoHashFiniteBasis _) isoTraceB isoTraceB_executable).property

/-- Monitor implementation `I_M` of `isoMonitor`, using the explicit monitor frames `Φ_M(A)` and
`Φ_M(B)` (`main.tex:1244`). -/
def isoMonitorImpl : ProtocolImplementation isoHashSystem IsoStrand where
  strands := {.roleA, .roleB}
  frameLen s := match s with | .roleA => 9 | .roleB => 7 | _ => 0
  frame s :=
    match s with
    | .roleA => isoMonitorFrameA
    | .roleB => isoMonitorFrameB
    | .partA => ActiveFrame.nil
    | .partI => ActiveFrame.nil

/-- `isoMonitorImpl` implements `isoMonitor`. -/
theorem isoMonitorImpl_isImpl : isoMonitorImpl.IsImplOf isoMonitor := by
  rw [ProtocolImplementation.isImplOf_iff]
  refine ⟨rfl, fun ξ hξ => ?_⟩
  simp only [isoMonitor, Finset.mem_insert, Finset.mem_singleton] at hξ
  rcases hξ with rfl | rfl
  · exact isoMonitorFrameA_implements
  · exact isoMonitorFrameB_implements

/-- Reflection-attack trace of honest participant `a` (`main.tex:1222-1227`), where intruder `i`
replays `h(A, D, k_A, R)` and `k_A` back to `a`. -/
def isoAttackTraceA : Trace IsoTerm :=
  [ ⟨.recv, isoA⟩, ⟨.recv, isoB⟩, ⟨.recv, isoD⟩, ⟨.recv, isoR⟩, ⟨.recv, isoKA⟩,
    ⟨.send, isoHash isoA isoD isoKA isoR⟩,
    ⟨.recv, isoHash isoA isoD isoKA isoR⟩,
    ⟨.send, isoKA⟩,
    ⟨.recv, isoKA⟩ ]

/-- Attack definition `A = ({a, i}, tr_A, tr_N, {a ↦ A, i ↦ I})` on `isoProtocolImpl`
(`main.tex:1229-1231`). -/
def isoAttackDef : AttackDefinition isoHashSystem IsoStrand (ℕ ⊕ PEmpty) where
  participants := {.partA, .partI}
  attackTrace s := match s with | .partA => isoAttackTraceA | _ => []
  normalTrace s := match s with | .partA => isoTraceA | _ => []
  role s := match s with | .partA => some .roleA | _ => none

/-- Substituting `k_B ↦ k_A` maps `isoTraceA` to `isoAttackTraceA`, so `isoAttackTraceA` is an
execution of the Theorem 2 prudent implementation `isoProtocolImpl.frame .roleA`. -/
theorem isoAttackTraceA_isExecution :
    (isoProtocolImpl.frame .roleA).IsExecution isoAttackTraceA := by
  let φ := isoProtocolImpl.frame .roleA
  have hImpl : φ.IsImplementation isoTraceA :=
    ((ActiveFrame.isPrudentImplementation_iff _ _).mp
      (((ProtocolImplementation.isPrudentImplOf_iff _ _).mp isoProtocolImpl_isPrudent).2
        .roleA (by simp [isoProtocol]))).1
  obtain ⟨hAccN, hEqN⟩ := (ActiveFrame.isImplementation_iff _ _).mp hImpl
  let σ : ℕ ⊕ PEmpty → IsoTerm := fun v =>
    match v with
    | Sum.inl 5 => isoKA
    | _ => Term.var v
  have hSubHash : (isoHash isoA isoD isoKB isoR).subst σ = isoHash isoA isoD isoKA isoR := by
    simp only [isoHash, isoA, isoD, isoKB, isoKA, isoR, Term.subst]
    rw [subst_vec4]; rfl
  have hSubHashA : (isoHash isoA isoD isoKA isoR).subst σ = isoHash isoA isoD isoKA isoR := by
    simp only [isoHash, isoA, isoD, isoKA, isoR, Term.subst]
    rw [subst_vec4]; rfl
  have hSubTrace : isoAttackTraceA = isoTraceA.map (fun e => ⟨e.polarity, e.msg.subst σ⟩) := by
    simp only [isoAttackTraceA, isoTraceA, List.map_cons, List.map_nil, hSubHash, hSubHashA]
    rfl
  have hSubInput : Trace.input isoAttackTraceA =
      (Trace.input isoTraceA).map (fun e => ⟨e.polarity, e.msg.subst σ⟩) := by
    simp only [isoAttackTraceA, isoTraceA, Trace.input_cons_recv, Trace.input_cons_send,
      Trace.input_nil, List.map_cons, List.map_nil, hSubHash]
    rfl
  have hLenA : (Trace.input isoAttackTraceA).length = φ.numInputs := by
    rw [hSubInput, List.length_map, hAccN.length_eq]
  have hAccA : φ.Accepts (Trace.input isoAttackTraceA) := by
    refine ⟨Trace.isPositive_input _, hLenA, ?_⟩
    rw [isoHashSystem.satisfiesTestSystem_iff]
    intro eq heq
    have hN := isoHashSystem_eqRel_iff.mp
      ((isoHashSystem.satisfiesTestSystem_iff _ _).mp hAccN.satisfiesTests eq heq)
    rw [isoHashSystem_eqRel_iff]
    have hFun : (fun j : Fin φ.numInputs =>
          ((Trace.input isoAttackTraceA).get (j.cast hLenA.symm)).msg) =
        fun j => (((Trace.input isoTraceA).get (j.cast hAccN.length_eq.symm)).msg).subst σ := by
      funext j
      rw [List.get_eq_getElem, List.get_eq_getElem]
      simp only [hSubInput, List.getElem_map]
      rfl
    rw [hFun, isoHashSystem.evalContext_eq_evalContextOver,
      isoHashSystem.evalContext_eq_evalContextOver,
      ← isoHashSystem.subst_evalContextOver, ← isoHashSystem.subst_evalContextOver,
      ← isoHashSystem.evalContext_eq_evalContextOver,
      ← isoHashSystem.evalContext_eq_evalContextOver, hN]
  change φ.IsExecution isoAttackTraceA
  refine (ActiveFrame.isImplementation_iff _ _).mpr ⟨hAccA, ?_⟩
  apply Trace.Equiv.of_getElem (by rw [ActiveFrame.eval_length, hSubTrace, List.length_map,
    ← hImpl.length_eq])
  intro i hi₁ hi₂
  have hiN : i < (φ.eval (Trace.input isoTraceA) hAccN).length := by
    rw [ActiveFrame.eval_length] at hi₁ ⊢
    exact hi₁
  have hpol : (φ.eval (Trace.input isoAttackTraceA) hAccA)[i].polarity =
      isoAttackTraceA[i].polarity := by
    rw [ActiveFrame.eval_getElem]
    have hpolN := hEqN.polarities_eq
    have hgi : ((φ.eval (Trace.input isoTraceA) hAccN).map LabeledMsg.polarity)[i]'(by
        simpa only [List.length_map] using hiN) =
        (isoTraceA.map LabeledMsg.polarity)[i]'(by
          simpa only [List.length_map, hSubTrace] using hi₂) := by
      simp only [hpolN]
    rw [List.getElem_map, List.getElem_map, ActiveFrame.eval_getElem] at hgi
    rw [hgi]
    simp only [hSubTrace, List.getElem_map]
  refine ⟨hpol, ?_⟩
  rw [ActiveFrame.eval_getElem, isoHashSystem_eqRel_iff]
  dsimp only
  have hmN := isoHashSystem_eqRel_iff.mp (hEqN.msg_get ⟨i, hiN⟩)
  simp only [List.get_eq_getElem, Fin.val_cast] at hmN
  rw [ActiveFrame.eval_getElem] at hmN
  dsimp only at hmN
  have hFun : (fun j : Fin φ.numInputs =>
        ((Trace.input isoAttackTraceA).get (j.cast hAccA.length_eq.symm)).msg) =
      fun j => (((Trace.input isoTraceA).get (j.cast hAccN.length_eq.symm)).msg).subst σ := by
    funext j
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp only [hSubInput, List.getElem_map]
    rfl
  rw [hFun, isoHashSystem.evalContext_eq_evalContextOver,
    ← isoHashSystem.subst_evalContextOver,
    ← isoHashSystem.evalContext_eq_evalContextOver, hmN]
  simp only [hSubTrace, List.getElem_map]

/-- `isoAttackDef` is a valid attack definition on the prudent implementation `isoProtocolImpl`
(Definition 15). -/
theorem isoAttackDef_isAttackOn : isoAttackDef.IsAttackOn isoProtocolImpl := by
  rw [AttackDefinition.isAttackOn_iff, ProtocolExecution.isExecutionOf_iff,
    ProtocolExecution.isExecutionOf_iff, ProtocolExecution.isHonest_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [Finset.disjoint_left]
    intro ξ hξ₁ hξ₂
    simp only [AttackDefinition.attackExecution_participants, isoAttackDef, isoProtocolImpl,
      Finset.mem_insert, Finset.mem_singleton] at hξ₁ hξ₂
    rcases hξ₁ with rfl | rfl <;> rcases hξ₂ with h | h <;> cases h
  · intro ξ hξ r hr
    simp only [AttackDefinition.attackExecution_participants,
      AttackDefinition.attackExecution_role, AttackDefinition.attackExecution_trace,
      isoAttackDef, Finset.mem_insert, Finset.mem_singleton] at hξ hr ⊢
    rcases hξ with rfl | rfl
    · cases hr
      exact ⟨by simp [isoProtocolImpl], isoAttackTraceA_isExecution⟩
    · cases hr
  · rw [Finset.disjoint_left]
    intro ξ hξ₁ hξ₂
    rw [AttackDefinition.normalExecution_participants,
      ProtocolExecution.mem_honestParticipants_iff] at hξ₁
    have hmem := hξ₁.1
    simp only [AttackDefinition.attackExecution_participants, isoAttackDef, isoProtocolImpl,
      Finset.mem_insert, Finset.mem_singleton] at hmem hξ₂
    rcases hmem with rfl | rfl <;> rcases hξ₂ with h | h <;> cases h
  · intro ξ hξ r hr
    rw [AttackDefinition.normalExecution_participants,
      ProtocolExecution.mem_honestParticipants_iff] at hξ
    have hmem := hξ.1
    simp only [AttackDefinition.attackExecution_participants, AttackDefinition.normalExecution_role,
      AttackDefinition.normalExecution_trace, isoAttackDef, Finset.mem_insert,
      Finset.mem_singleton] at hmem hr ⊢
    rcases hmem with rfl | rfl
    · cases hr
      exact ⟨by simp [isoProtocolImpl],
        ((ActiveFrame.isPrudentImplementation_iff _ _).mp
          (((ProtocolImplementation.isPrudentImplOf_iff _ _).mp isoProtocolImpl_isPrudent).2
            .roleA (by simp [isoProtocol]))).1⟩
    · cases hr
  · intro ξ hξ
    rw [AttackDefinition.normalExecution_participants,
      ProtocolExecution.mem_honestParticipants_iff] at hξ
    rw [AttackDefinition.normalExecution_role, ← AttackDefinition.attackExecution_role]
    exact hξ.2

/-- Expected attack log `[!h(A,D,k_A,R), !h(A,D,k_A,R)]` (`main.tex:1253`). -/
def isoAttackLog : Trace IsoTerm :=
  Trace.ofSent [isoHash isoA isoD isoKA isoR, isoHash isoA isoD isoKA isoR]

/-- Expected normal log `[!h(A,D,k_A,R), !h(A,D,k_B,R)]` (`main.tex:1252`). -/
def isoNormalLog : Trace IsoTerm :=
  Trace.ofSent [isoHash isoA isoD isoKA isoR, isoHash isoA isoD isoKB isoR]

/-- Length of `isoAttackLog` is `2`. -/
theorem isoAttackLog_length : isoAttackLog.length = 2 := by
  simp only [isoAttackLog, Trace.ofSent_length]; rfl

/-- Length of `isoNormalLog` is `2`. -/
theorem isoNormalLog_length : isoNormalLog.length = 2 := by
  simp only [isoNormalLog, Trace.ofSent_length]; rfl

/-- `isoAttackLog` and `isoNormalLog` have equal length. -/
theorem isoAttackLog_length_eq_normal : isoAttackLog.length = isoNormalLog.length := by
  rw [isoAttackLog_length, isoNormalLog_length]

private theorem isoAttackLog_isPositive : Trace.IsPositive isoAttackLog :=
  Trace.isPositive_ofSent _

private theorem isoNormalLog_isPositive : Trace.IsPositive isoNormalLog :=
  Trace.isPositive_ofSent _

/-- Helper computing `Trace.output (isoMonitorFrameA.eval Λ hAcc)` on any 7-element input trace. -/
private theorem isoMonitorFrameA_output_eval {Λ : Trace IsoTerm}
    (hAcc : isoMonitorFrameA.Accepts Λ) :
    Trace.output (isoMonitorFrameA.eval Λ hAcc) =
      Trace.ofSent
        [ isoHash ((Λ.get (Fin.cast hAcc.length_eq.symm (0 : Fin 7))).msg)
            ((Λ.get (Fin.cast hAcc.length_eq.symm (2 : Fin 7))).msg)
            ((Λ.get (Fin.cast hAcc.length_eq.symm (4 : Fin 7))).msg)
            ((Λ.get (Fin.cast hAcc.length_eq.symm (3 : Fin 7))).msg),
          (Λ.get (Fin.cast hAcc.length_eq.symm (5 : Fin 7))).msg ] := by
  obtain ⟨h0, h2, h3, h4⟩ := isoRecv5_stepContext
  have hstep8 : (ActiveFrame.recv (ActiveFrame.send isoRecv5
      (isoHashCtx (Term.var 0) (Term.var 2) (Term.var 4) (Term.var 3))) []).stepContext 6 =
      Term.var ⟨5, by simp [isoRecv5]⟩ := by
    change (ActiveFrame.recv (ActiveFrame.send isoRecv5 _) []).stepContext (Fin.last 6) = _
    rw [ActiveFrame.stepContext_recv_last]; congr 1
  unfold isoMonitorFrameA at hAcc ⊢
  rw [ActiveFrame.eval_eq_evalRaw]
  simp only [ActiveFrame.evalRaw_recv_eq, ActiveFrame.evalRaw_send_eq,
    ActiveFrame.evalRaw_nil_eq, List.nil_append, List.cons_append, Trace.output_cons_recv,
    Trace.output_cons_send, Trace.output_nil, Trace.ofSent_cons, Trace.ofSent_nil]
  congr 1
  · congr 1
    rw [isoHashSystem.evalContext_subst, evalContext_isoHashCtx, DeductionSystem.evalContext_var,
      DeductionSystem.evalContext_var, DeductionSystem.evalContext_var,
      DeductionSystem.evalContext_var, h0, h2, h4, h3, DeductionSystem.evalContext_var,
      DeductionSystem.evalContext_var, DeductionSystem.evalContext_var,
      DeductionSystem.evalContext_var]
    rfl
  · congr 1
    congr 1
    rw [isoHashSystem.evalContext_subst, DeductionSystem.evalContext_var, hstep8,
      DeductionSystem.evalContext_var]
    rfl

/-- The attack presentation of `isoAttackDef` on `isoProtocolImpl` to `isoMonitorImpl` equals
`(isoAttackLog, isoNormalLog)` (`main.tex:1250-1255`), witnessing Propositions 1 and 2. -/
theorem isoAttackPresentation_eq :
    attackPresentation isoMonitor_isMonitorFor isoProtocolImpl_isPrudent
      isoMonitorImpl_isImpl isoAttackDef_isAttackOn = (isoAttackLog, isoNormalLog) := by
  have hInAtt : Trace.input isoAttackTraceA = Trace.ofSent
      [isoA, isoB, isoD, isoR, isoKA, isoHash isoA isoD isoKA isoR, isoKA] := by
    simp only [isoAttackTraceA, Trace.input_cons_recv, Trace.input_cons_send, Trace.input_nil,
      Trace.ofSent_cons, Trace.ofSent_nil]
  have hInNorm : Trace.input isoTraceA = Trace.ofSent
      [isoA, isoB, isoD, isoR, isoKA, isoHash isoA isoD isoKB isoR, isoKB] := by
    simp only [isoTraceA, Trace.input_cons_recv, Trace.input_cons_send, Trace.input_nil,
      Trace.ofSent_cons, Trace.ofSent_nil]
  have hHonAtt : isoAttackDef.attackExecution.toHonest.honestParticipants = {.partA} := by
    ext ξ
    simp only [ProtocolExecution.mem_honestParticipants_iff,
      ProtocolExecution.toHonest_participants, ProtocolExecution.toHonest_role,
      AttackDefinition.attackExecution_participants, AttackDefinition.attackExecution_role,
      isoAttackDef, Finset.mem_insert, Finset.mem_singleton]
    cases ξ <;> simp
  have hHonNorm : isoAttackDef.normalExecution.honestParticipants = {.partA} := by
    ext ξ
    simp only [ProtocolExecution.mem_honestParticipants_iff,
      AttackDefinition.normalExecution_participants, AttackDefinition.normalExecution_role,
      AttackDefinition.attackExecution_participants, AttackDefinition.attackExecution_role,
      isoAttackDef, Finset.mem_insert, Finset.mem_singleton]
    cases ξ <;> simp
  have h1 : executionLog isoMonitor_isMonitorFor isoProtocolImpl_isPrudent
      isoMonitorImpl_isImpl isoAttackDef_isAttackOn.attackExec.toHonest = isoAttackLog := by
    have hlog := (isExecutionLog_iff _ _ _).mp
      (isExecutionLog_executionLog isoMonitor_isMonitorFor isoProtocolImpl_isPrudent
        isoMonitorImpl_isImpl isoAttackDef_isAttackOn.attackExec.toHonest)
    obtain ⟨f, hf, heq⟩ := hlog
    rw [heq, hHonAtt, Finset.sort_singleton, List.flatMap_singleton]
    have hmemA : IsoStrand.partA ∈ isoAttackDef.attackExecution.toHonest.honestParticipants := by
      rw [hHonAtt]; exact Finset.mem_singleton_self _
    obtain ⟨hAcc, hfA⟩ := hf .partA hmemA .roleA (by simp [isoAttackDef])
    rw [hfA]
    simp only [isoMonitorImpl, ProtocolExecution.toHonest_trace,
      AttackDefinition.attackExecution_trace, isoAttackDef] at hAcc ⊢
    rw [isoMonitorFrameA_output_eval hAcc]
    simp only [List.get_eq_getElem, hInAtt, Trace.ofSent_getElem]
    rfl
  have h2 : executionLog isoMonitor_isMonitorFor isoProtocolImpl_isPrudent
      isoMonitorImpl_isImpl isoAttackDef_isAttackOn.normalExec = isoNormalLog := by
    have hlog := (isExecutionLog_iff _ _ _).mp
      (isExecutionLog_executionLog isoMonitor_isMonitorFor isoProtocolImpl_isPrudent
        isoMonitorImpl_isImpl isoAttackDef_isAttackOn.normalExec)
    obtain ⟨f, hf, heq⟩ := hlog
    rw [heq, hHonNorm, Finset.sort_singleton, List.flatMap_singleton]
    have hmemA : IsoStrand.partA ∈ isoAttackDef.normalExecution.honestParticipants := by
      rw [hHonNorm]; exact Finset.mem_singleton_self _
    obtain ⟨hAcc, hfA⟩ := hf .partA hmemA .roleA (by simp [isoAttackDef])
    rw [hfA]
    simp only [isoMonitorImpl, AttackDefinition.normalExecution_trace, isoAttackDef] at hAcc ⊢
    rw [isoMonitorFrameA_output_eval hAcc]
    simp only [List.get_eq_getElem, hInNorm, Trace.ofSent_getElem]
    rfl
  rw [attackPresentation_eq, h1, h2]

/-- **Section 4 (`main.tex:1257-1259`)**: The distinguishing test `x_1 =? x_2` holds on
`isoAttackLog` and fails on `isoNormalLog`, proving the reflection attack is detectable. -/
theorem isoAttack_detectable : isoHashSystem.IsDetectable isoAttackLog isoNormalLog := by
  rw [DeductionSystem.isDetectable_iff, DeductionSystem.refinementEquiv_iff]
  rintro ⟨_, hNormRefAtt⟩
  have hlen : isoAttackLog.length = 2 := isoAttackLog_length
  have hSatAtt : Trace.SatisfiesEq isoHashSystem isoAttackLog
      (Term.var ⟨0, by omega⟩) (Term.var ⟨1, by omega⟩) := by
    rw [Trace.satisfiesEq_iff, isoHashSystem_eqRel_iff, Trace.evalContext_eq,
      Trace.evalContext_eq, DeductionSystem.evalContext_var, DeductionSystem.evalContext_var,
      List.get_eq_getElem, List.get_eq_getElem]
    simp only [isoAttackLog, Trace.ofSent_getElem]
    rfl
  have hSatNorm := hNormRefAtt.preserves_eq
    (Term.var ⟨0, by omega⟩) (Term.var ⟨1, by omega⟩) hSatAtt
  rw [Trace.satisfiesEq_iff, isoHashSystem_eqRel_iff, Trace.evalContext_eq,
    Trace.evalContext_eq, isoHashSystem.evalContext_relabel, isoHashSystem.evalContext_relabel,
    DeductionSystem.evalContext_var, DeductionSystem.evalContext_var] at hSatNorm
  simp only [Function.comp_apply, List.get_eq_getElem, isoNormalLog,
    Trace.ofSent_getElem] at hSatNorm
  dsimp only [Fin.cast] at hSatNorm
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, isoHash, isoKA, isoKB,
    Term.func.injEq, heq_eq_eq, true_and] at hSatNorm
  have h2 := congrFun hSatNorm 2
  change (Term.var (Sum.inl 4) : IsoTerm) = Term.var (Sum.inl 5) at h2
  cases h2

/-- Joint non-vacuity witness for **Monitor Synthesis (Section 3.2)** on Section 4:
`monitor_synthesis_distinguishing_test` produces a distinguishing equation in
`P_{attack}^f ∪ P_{normal}^f`. -/
theorem isoAttack_monitor_synthesis_witness :
    (∃ eq ∈ (isoHashFiniteBasis (ℕ ⊕ PEmpty)).basis isoAttackLog,
      Trace.SatisfiesEq isoHashSystem isoAttackLog eq.1 eq.2 ∧
      ¬ Trace.SatisfiesEq isoHashSystem isoNormalLog
          (eq.1.relabel (Fin.cast isoAttackLog_length_eq_normal))
          (eq.2.relabel (Fin.cast isoAttackLog_length_eq_normal))) ∨
    (∃ eq ∈ (isoHashFiniteBasis (ℕ ⊕ PEmpty)).basis isoNormalLog,
      Trace.SatisfiesEq isoHashSystem isoNormalLog eq.1 eq.2 ∧
      ¬ Trace.SatisfiesEq isoHashSystem isoAttackLog
          (eq.1.relabel (Fin.cast isoAttackLog_length_eq_normal.symm))
          (eq.2.relabel (Fin.cast isoAttackLog_length_eq_normal.symm))) :=
  monitor_synthesis_distinguishing_test (isoHashFiniteBasis (ℕ ⊕ PEmpty))
    isoAttackLog_isPositive isoNormalLog_isPositive isoAttackLog_length_eq_normal
    isoAttack_detectable

/-- Joint non-vacuity witness for **Theorem 3** on Section 4: the frames `φ_{attack}` and
`φ_{normal}` are not statically equivalent wrt `isoHashSystem`, and the lifted strands are
detectable wrt `isoHashSystem ∪ N`. -/
theorem isoAttack_not_staticallyEquivalent_and_withNonces_detectable :
    ¬ isoHashSystem.StaticallyEquivalent
        (traceToFrame (D := isoHashSystem) isoAttackLog)
        (traceToFrame (D := isoHashSystem) isoNormalLog) ∧
      (isoHashSystem.withNonces ℕ).IsDetectable
        (embedNoNonceTrace (D := isoHashSystem) ℕ isoAttackLog)
        (embedNoNonceTrace (D := isoHashSystem) ℕ isoNormalLog) := by
  have hNotSE : ¬ isoHashSystem.StaticallyEquivalent
      (traceToFrame (D := isoHashSystem) isoAttackLog)
      (traceToFrame (D := isoHashSystem) isoNormalLog) := by
    intro hSE
    have hlenF : 2 = (traceToFrame (D := isoHashSystem) isoAttackLog).msgs.length := by
      rw [traceToFrame_msgs_length, isoAttackLog_length]
    let θ : Fin 2 → Fin (traceToFrame (D := isoHashSystem) isoAttackLog).msgs.length ⊕ ℕ :=
      fun j => Sum.inl (j.cast hlenF)
    have hiff := hSE.equiv_iff 2 (Term.var 0) (Term.var 1) θ (fun j a h => by cases h)
    have hAttEq : isoHashSystem.EqRel
        ((traceToFrame (D := isoHashSystem) isoAttackLog).evalWithSub (Term.var 0) θ)
        ((traceToFrame (D := isoHashSystem) isoAttackLog).evalWithSub (Term.var 1) θ) := by
      rw [Frame.evalWithSub_eq, Frame.evalWithSub_eq, DeductionSystem.evalContextOver_var,
        DeductionSystem.evalContextOver_var, isoHashSystem_eqRel_iff]
      dsimp only [θ]
      rw [traceToFrame_msgs_get, traceToFrame_msgs_get]
      simp only [List.get_eq_getElem, isoAttackLog, Trace.ofSent_getElem]
      rfl
    have hNormEq := isoHashSystem_eqRel_iff.mp (hiff.mp hAttEq)
    rw [Frame.evalWithSub_eq, Frame.evalWithSub_eq, DeductionSystem.evalContextOver_var,
      DeductionSystem.evalContextOver_var] at hNormEq
    dsimp only [Function.comp_apply, θ, Sum.map, Sum.elim] at hNormEq
    rw [traceToFrame_msgs_get, traceToFrame_msgs_get] at hNormEq
    simp only [List.get_eq_getElem, isoNormalLog, Trace.ofSent_getElem] at hNormEq
    change Term.func IsoHashFunc.h ![isoA, isoD, isoKA, isoR] =
      Term.func IsoHashFunc.h ![isoA, isoD, isoKB, isoR] at hNormEq
    simp only [Term.func.injEq, heq_eq_eq, true_and] at hNormEq
    have h2 := congrFun hNormEq 2
    change (Term.var (Sum.inl 4) : IsoTerm) = Term.var (Sum.inl 5) at h2
    cases h2
  refine ⟨hNotSE, ?_⟩
  rw [DeductionSystem.isDetectable_iff]
  have hpol : isoAttackLog.map LabeledMsg.polarity = isoNormalLog.map LabeledMsg.polarity :=
    Trace.map_polarity_eq_of_isPositive isoAttackLog_isPositive isoNormalLog_isPositive
      isoAttackLog_length_eq_normal
  exact mt (refinementEquiv_withNonces_iff_staticallyEquivalent isoHashSystem ℕ hpol).mp hNotSE

end Papers.arxiv_2109_02802
