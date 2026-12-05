module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Crawford, Sogol Jahanbekam,
   "3-colorability of graphs with minimum degree at least 6", arXiv:2104.06547,
   https://arxiv.org/abs/2104.06547. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06547.SolverBitsMachine
public import Papers.arxiv_2104_06547.TM2Splicing

import Mathlib.Tactic.FinCases

/-!
# Multi-Stack `FinTM2` Bounded Bit-State While-Loop Combinator `whileBitsAux`

This module constructs the explicit multi-stack Turing machine (`Turing.FinTM2`) loop combinator
`whileBitsAux`, splicing an initializer `Minit` with a transition `Mstep` until `stateDone st`
becomes `true`, strictly inside `Papers.arxiv_2104_06547`.

## Main declarations

- **`whileBitsAux` and `whileBitsAux_outputsInTime`**: splices `Minit : TM2ComputableInPolyTime ea
  id fInit` with `Mstep : TM2ComputableInPolyTime id id fStep`, iterating `fStep` until
  `stateDone st = true` and outputting `encodeBool (stateAns st)` within explicit polynomial step
  overhead per iteration.

## Source correspondence

Supports the uniform `Turing.FinTM2` runtime realizations for Theorem 1, Corollary 2, and
Theorem 3 in `main.tex` (`arXiv:2104.06547v1`, `main.tex:178--534`).
-/

public section

namespace Papers.arxiv_2104_06547

open Computability Turing StateTransition

/-! ### Bounded Bit-State While-Loop Machine `whileBitsAux` -/

section WhileBitsTM2

private abbrev WhileK (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Fin 3
private abbrev WhileΛ (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Fin 8

private abbrev whileΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) :
    WhileK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k
  | .inl (.inr k) => Γ₂ k
  | .inr _ => Bool

private abbrev WhileScratch (Γ₂₀ : Type) := Bool × Option Bool × Option Γ₂₀

private noncomputable def whileProg {α αΓ : Type} {ea : α → List αΓ}
    {fInit : α → List Bool} {fStep : List Bool → List Bool}
    (Minit : TM2ComputableInPolyTime ea id fInit)
    (Mstep : TM2ComputableInPolyTime (id : List Bool → List Bool) id fStep) :
    WhileΛ Minit.tm.Λ Mstep.tm.Λ →
      TM2.Stmt (whileΓ Minit.tm.Γ Mstep.tm.Γ) (WhileΛ Minit.tm.Λ Mstep.tm.Λ)
        (Minit.tm.σ × Mstep.tm.σ × WhileScratch (Mstep.tm.Γ Mstep.tm.k₀)) :=
  let σ' := Minit.tm.σ × Mstep.tm.σ × WhileScratch (Mstep.tm.Γ Mstep.tm.k₀)
  let v₀ : σ' := (Minit.tm.initialState, Mstep.tm.initialState, (false, none, none))
  let injK₁ : Minit.tm.K → WhileK Minit.tm.K Mstep.tm.K := Sum.inl ∘ Sum.inl
  let injK₂ : Mstep.tm.K → WhileK Minit.tm.K Mstep.tm.K := Sum.inl ∘ Sum.inr
  let injΛ₁ : Minit.tm.Λ → WhileΛ Minit.tm.Λ Mstep.tm.Λ := Sum.inl ∘ Sum.inl
  let injΛ₂ : Mstep.tm.Λ → WhileΛ Minit.tm.Λ Mstep.tm.Λ := Sum.inl ∘ Sum.inr
  let mkBoolOpt : Option Bool → σ' := fun o ↦
    (Minit.tm.initialState, Mstep.tm.initialState, (false, o, none))
  let mkIn₂Opt : Option (Mstep.tm.Γ Mstep.tm.k₀) → σ' := fun o ↦
    (Minit.tm.initialState, Mstep.tm.initialState, (false, none, o))
  let mkFlag : Bool → σ' := fun b ↦
    (Minit.tm.initialState, Mstep.tm.initialState, (b, none, none))
  fun
    | .inl (.inl l) =>
      liftStmt injK₁ injΛ₁ (some (.inr 0)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (Minit.tm.m l)
    | .inr 0 =>
      transferStmt (injK₁ Minit.tm.k₁) (.inr 0) Minit.outputAlphabet
        (fun s ↦ s.2.2.2.1) mkBoolOpt v₀ (.inr 0) (some (.inr 1)) (sampleOpt Bool)
    | .inr 1 =>
      transferStmt (.inr 0) (.inr 1) id
        (fun s ↦ s.2.2.2.1) mkBoolOpt v₀ (.inr 1) (some (.inr 2)) (sampleOpt Bool)
    | .inr 2 =>
      .peek (.inr 1) (fun _ o ↦ mkFlag (o.getD false))
        (.branch (fun s ↦ s.2.2.1)
          (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 3))
          (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 4)))
    | .inr 3 =>
      .pop (.inr 1) (fun _ _ ↦ v₀)
        (.pop (.inr 1) (fun _ o ↦ mkFlag (o.getD false))
          (.push (.inr 2) (fun s ↦ s.2.2.1)
            (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 5))))
    | .inr 4 =>
      transferStmt (.inr 1) (.inr 0) id
        (fun s ↦ s.2.2.2.1) mkBoolOpt v₀ (.inr 4) (some (.inr 6)) (sampleOpt Bool)
    | .inr 5 =>
      drainStmt (.inr 1) (fun s ↦ s.2.2.2.1.isSome) mkBoolOpt v₀ (.inr 5) none
    | .inr 6 =>
      transferStmt (.inr 0) (injK₂ Mstep.tm.k₀) Mstep.inputAlphabet.symm
        (fun s ↦ s.2.2.2.2) mkIn₂Opt v₀ (.inr 6) (some (injΛ₂ Mstep.tm.main))
        (sampleOpt (Mstep.tm.Γ Mstep.tm.k₀))
    | .inl (.inr l) =>
      liftStmt injK₂ injΛ₂ (some (.inr 7))
        (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (Mstep.tm.m l)
    | .inr 7 =>
      transferStmt (injK₂ Mstep.tm.k₁) (.inr 0) Mstep.outputAlphabet
        (fun s ↦ s.2.2.2.1) mkBoolOpt v₀ (.inr 7) (some (.inr 1)) (sampleOpt Bool)

/-- Splices an initializer `Minit` and a state endofunction `Mstep` into a single `TM2ComputableAux`
machine that iterates `Mstep` until `stateDone st = true` and outputs `encodeBool (stateAns st)`.
-/
noncomputable def whileBitsAux {α αΓ : Type} {ea : α → List αΓ}
    {fInit : α → List Bool} {fStep : List Bool → List Bool}
    (Minit : TM2ComputableInPolyTime ea id fInit)
    (Mstep : TM2ComputableInPolyTime (id : List Bool → List Bool) id fStep) :
    TM2ComputableAux αΓ Bool :=
  let _ := Minit.tm.kDecidableEq; let _ := Mstep.tm.kDecidableEq
  let _ := Minit.tm.kFin; let _ := Mstep.tm.kFin
  let _ := Minit.tm.ΛFin; let _ := Mstep.tm.ΛFin
  let _ := Minit.tm.σFin; let _ := Mstep.tm.σFin
  let _ := Minit.tm.Γk₀Fin; let _ := Mstep.tm.Γk₀Fin
  { tm :=
      { K := WhileK Minit.tm.K Mstep.tm.K
        k₀ := Sum.inl (Sum.inl Minit.tm.k₀)
        k₁ := .inr 2
        Γ := whileΓ Minit.tm.Γ Mstep.tm.Γ
        Λ := WhileΛ Minit.tm.Λ Mstep.tm.Λ
        main := Sum.inl (Sum.inl Minit.tm.main)
        σ := Minit.tm.σ × Mstep.tm.σ × WhileScratch (Mstep.tm.Γ Mstep.tm.k₀)
        initialState := (Minit.tm.initialState, Mstep.tm.initialState, (false, none, none))
        Γk₀Fin := Minit.tm.Γk₀Fin
        m := whileProg Minit Mstep }
    inputAlphabet := Minit.inputAlphabet
    outputAlphabet := Equiv.refl Bool }

private lemma headD_eq_stateDone (st : List Bool) : st.head?.getD false = stateDone st := by
  rw [stateDone_def]; cases st <;> rfl

private lemma tail_headD_of_stateDone {st : List Bool} (hd : stateDone st = true) :
    st.tail.head?.getD false = stateAns st := by
  rw [stateDone_def] at hd; rw [stateAns_def]
  rcases st with _ | ⟨b0, tl⟩
  · simp at hd
  · cases tl <;> rfl

private lemma iterate_fix_of_done {fStep : List Bool → List Bool}
    (hfix : ∀ st, stateDone st = true → fStep st = st) {st : List Bool}
    (hd : stateDone st = true) (m : ℕ) : fStep^[m] st = st := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, hfix st hd, ih]

/-- Explicit per-instance execution guarantee for `whileBitsAux`: when `fStep^[T] (fInit a)` has
`stateDone = true`, all intermediate states have length at most `B`, and done states are fixed
points of `fStep`, `whileBitsAux Minit Mstep` halts outputting `[stateAns (fStep^[T] (fInit a))]`
within `Minit.time.eval |ea a| + 2 * B + 2 + T * (Mstep.time.eval B + 4 * B + 5) + B + 3` steps.
-/
noncomputable def whileBitsAux_outputsInTime {α αΓ : Type} {ea : α → List αΓ}
    {fInit : α → List Bool} {fStep : List Bool → List Bool}
    (Minit : TM2ComputableInPolyTime ea id fInit)
    (Mstep : TM2ComputableInPolyTime (id : List Bool → List Bool) id fStep)
    (hfix : ∀ st, stateDone st = true → fStep st = st) (a : α) {T B : ℕ}
    (hdone : stateDone (fStep^[T] (fInit a)) = true)
    (hB : ∀ t ≤ T, (fStep^[t] (fInit a)).length ≤ B) :
    TM2OutputsInTime (whileBitsAux Minit Mstep).tm
      ((ea a).map (whileBitsAux Minit Mstep).inputAlphabet.invFun)
      (some ((encodeBool (stateAns (fStep^[T] (fInit a)))).map
        (whileBitsAux Minit Mstep).outputAlphabet.invFun))
      (Minit.time.eval (ea a).length + (2 * B + 2) +
        T * (Mstep.time.eval B + 4 * B + 5) + (B + 3)) := by
  let _ := Minit.tm.kDecidableEq; let _ := Mstep.tm.kDecidableEq
  let _ := Minit.tm.kFin; let _ := Mstep.tm.kFin
  let _ := Minit.tm.ΛFin; let _ := Mstep.tm.ΛFin
  let _ := Minit.tm.σFin; let _ := Mstep.tm.σFin
  let _ := Minit.tm.Γk₀Fin; let _ := Mstep.tm.Γk₀Fin
  let K' := WhileK Minit.tm.K Mstep.tm.K
  let Γ' := whileΓ Minit.tm.Γ Mstep.tm.Γ
  let Λ' := WhileΛ Minit.tm.Λ Mstep.tm.Λ
  let σ' := Minit.tm.σ × Mstep.tm.σ × WhileScratch (Mstep.tm.Γ Mstep.tm.k₀)
  let v₀ : σ' := (Minit.tm.initialState, Mstep.tm.initialState, (false, none, none))
  let injK₁ : Minit.tm.K → K' := Sum.inl ∘ Sum.inl
  let injK₂ : Mstep.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : Minit.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : Mstep.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let mkBoolOpt : Option Bool → σ' := fun o ↦
    (Minit.tm.initialState, Mstep.tm.initialState, (false, o, none))
  let mkIn₂Opt : Option (Mstep.tm.Γ Mstep.tm.k₀) → σ' := fun o ↦
    (Minit.tm.initialState, Mstep.tm.initialState, (false, none, o))
  let prog := whileProg Minit Mstep
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let in₁ := (ea a).map Minit.inputAlphabet.invFun
  let st₀ := fInit a
  let out₁ := st₀.map Minit.outputAlphabet.invFun
  let mkStk₁ : (∀ k, List (Minit.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inl k) => S k | .inl (.inr _) | .inr _ => []
  let mkStk₂ : (∀ k, List (Mstep.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inr k) => S k | .inl (.inl _) | .inr _ => []
  let init₁ : TM2.Cfg Minit.tm.Γ Minit.tm.Λ Minit.tm.σ := initList Minit.tm in₁
  let halt₁ : TM2.Cfg Minit.tm.Γ Minit.tm.Λ Minit.tm.σ := haltList Minit.tm out₁
  have hMain : ∃ s ≤ Minit.time.eval (ea a).length + (2 * B + 2) +
        T * (Mstep.time.eval B + 4 * B + 5) + (B + 3),
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr 0))
          (fun v ↦ (v, Mstep.tm.initialState, (false, none, none))) mkStk₁ init₁)) =
        some ⟨none, v₀,
          Function.update emptyStk (.inr 2) [stateAns (fStep^[T] st₀)]⟩ := by
    have hout₁ := Minit.outputsFun a
    have hpInit : ∃ s ≤ Minit.time.eval (ea a).length,
        (flip bind (TM2.step prog))^[s]
          (some (liftCfg injK₁ injΛ₁ (some (.inr 0))
            (fun v ↦ (v, Mstep.tm.initialState, (false, none, none))) mkStk₁ init₁)) =
          some (liftCfg injK₁ injΛ₁ (some (.inr 0))
            (fun v ↦ (v, Mstep.tm.initialState, (false, none, none))) mkStk₁ halt₁) :=
      ⟨hout₁.steps, hout₁.steps_le_m, iterate_liftStmt injK₁ injΛ₁ (some (.inr 0))
        (fun s ↦ s.1) (fun s v ↦ (v, s.2))
        (fun v ↦ (v, Mstep.tm.initialState, (false, none, none))) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
        mkStk₁ (fun _ _ ↦ rfl)
        (fun S k u ↦ by
          funext j; rcases j with ((k' | _) | j)
          · by_cases hk : k' = k
            · subst hk; simp [mkStk₁, injK₁]
            · rw [Function.update_of_ne (a := Sum.inl (Sum.inl k')) (a' := injK₁ k)
                (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [mkStk₁, hk]
          · rfl
          · rfl)
        (Minit.tm.m : Minit.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) Minit.tm.Λ Minit.tm.σ)
        prog (fun _ ↦ rfl) hout₁.steps (by exact hout₁.evals_in_steps)⟩
    have hcfg₁_end : liftCfg injK₁ injΛ₁ (some (.inr 0))
        (fun v ↦ (v, Mstep.tm.initialState, (false, none, none))) mkStk₁ halt₁ =
        ⟨some (.inr 0), v₀,
          Function.update (Function.update emptyStk (injK₁ Minit.tm.k₁) out₁) (.inr 0) []⟩ := by
      rw [liftCfg_def]
      refine cfg_ext rfl rfl fun
        | .inl (.inl k) => by
          dsimp only [mkStk₁, halt₁, haltList, emptyStk]
          rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = (.inr 0 : K') ↦ nomatch h)]
          by_cases hk : k = Minit.tm.k₁
          · subst hk; simp [injK₁]
          · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₁ Minit.tm.k₁ ↦
              hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [hk]
        | .inl (.inr _) => rfl
        | .inr j => by fin_cases j <;> rfl
    rw [hcfg₁_end] at hpInit
    have hpT0 := exists_iterate_transferStmt prog (injK₁ Minit.tm.k₁) (.inr 0) (fun h ↦ nomatch h)
      Minit.outputAlphabet (fun s ↦ s.2.2.2.1) mkBoolOpt v₀ (fun _ ↦ rfl) rfl
      (.inr 0) (some (.inr 1)) (sampleOpt Bool) sampleOpt_isSome rfl
      emptyStk (out₁ : List (Γ' (injK₁ Minit.tm.k₁))) ([] : List (Γ' (.inr 0)))
    have hout₁_map : out₁.reverse.map Minit.outputAlphabet ++ [] = st₀.reverse := by
      simp [out₁, st₀, ← List.map_reverse]
    rw [hout₁_map] at hpT0
    have hpT0_eq :
        Function.update (Function.update emptyStk (injK₁ Minit.tm.k₁) []) (.inr 0) st₀.reverse =
        Function.update (Function.update emptyStk (.inr 0) (st₀.reverse : List (Γ' (.inr 0))))
          (.inr 1) [] := by
      funext j; rcases j with ((k | _) | j)
      · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = (.inr 0 : K') ↦ nomatch h),
          Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = (.inr 1 : K') ↦ nomatch h),
          Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = (.inr 0 : K') ↦ nomatch h)]
        by_cases hk : k = Minit.tm.k₁ <;> [subst hk; skip] <;> simp [emptyStk, injK₁, *]
      · rfl
      · fin_cases j <;> rfl
    rw [hpT0_eq] at hpT0
    have hpT1 := exists_iterate_transferStmt prog (.inr 0) (.inr 1) (by simp) id
      (fun s ↦ s.2.2.2.1) mkBoolOpt v₀ (fun _ ↦ rfl) rfl (.inr 1) (some (.inr 2))
      (sampleOpt Bool) sampleOpt_isSome rfl emptyStk (st₀.reverse : List (Γ' (.inr 0)))
      ([] : List (Γ' (.inr 1)))
    rw [List.reverse_reverse, List.map_id, List.append_nil, List.length_reverse] at hpT1
    have hst₀_eq :
        Function.update (Function.update emptyStk (.inr 0) []) (.inr 1) (st₀ : List (Γ' (.inr 1))) =
        Function.update emptyStk (.inr 1) (st₀ : List (Γ' (.inr 1))) := by
      funext j; rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
    rw [hst₀_eq] at hpT1
    have hStartLoop : ∃ s ≤ Minit.time.eval (ea a).length + (2 * B + 2),
        (flip bind (TM2.step prog))^[s]
          (some (liftCfg injK₁ injΛ₁ (some (.inr 0))
            (fun v ↦ (v, Mstep.tm.initialState, (false, none, none))) mkStk₁ init₁)) =
          some ⟨some (.inr 2), v₀, Function.update emptyStk (.inr 1) st₀⟩ := by
      rcases exists_iterate_trans (exists_iterate_trans hpInit hpT0) hpT1 with ⟨s, hs, h⟩
      have hlen_st₀ : st₀.length ≤ B := hB 0 (Nat.zero_le T)
      have hout₁_len : out₁.length = st₀.length := by simp [out₁]
      exact ⟨s, hs.trans (by omega), h⟩
    have hHaltFrom : ∀ st : List Bool, stateDone st = true → st.length ≤ B →
        ∃ s ≤ B + 3,
          (flip bind (TM2.step prog))^[s] (some ⟨some (.inr 2), v₀,
            Function.update emptyStk (.inr 1) st⟩) =
            some ⟨none, v₀, Function.update emptyStk (.inr 2) [stateAns st]⟩ := by
      intro st hd hstB
      rcases st with _ | ⟨b0, tl⟩
      · rw [stateDone_def] at hd; simp at hd
      · have hpeek : TM2.step prog ⟨some (.inr 2), v₀,
            Function.update emptyStk (.inr 1) (b0 :: tl)⟩ =
            some ⟨some (.inr 3), v₀, Function.update emptyStk (.inr 1) (b0 :: tl)⟩ := by
          change some (TM2.stepAux (prog (.inr 2)) v₀ _) = _
          have hb0 : b0 = true := by simpa [stateDone_def] using hd
          subst hb0; dsimp only [prog, whileProg, TM2.stepAux]
          rw [Function.update_self]; rfl
        have hread : TM2.step prog ⟨some (.inr 3), v₀,
            Function.update emptyStk (.inr 1) (b0 :: tl)⟩ =
            some ⟨some (.inr 5), v₀, Function.update
              (Function.update emptyStk (.inr 2) [stateAns (b0 :: tl)]) (.inr 1) tl.tail⟩ := by
          change some (TM2.stepAux (prog (.inr 3)) v₀ _) = _
          dsimp only [prog, whileProg, TM2.stepAux]
          rw [Function.update_self, List.tail_cons, Function.update_idem, Function.update_self]
          have hans : tl.head?.getD false = stateAns (b0 :: tl) :=
            tail_headD_of_stateDone hd
          refine congrArg some (cfg_ext rfl rfl fun j ↦ ?_)
          rcases j with ((_ | _) | j)
          · rfl
          · rfl
          · fin_cases j <;> simp [hans, emptyStk]
        have hdrain := exists_iterate_drainStmt prog (.inr 1) (fun s ↦ s.2.2.2.1.isSome)
          mkBoolOpt v₀ (fun _ ↦ rfl) rfl (.inr 5) none rfl
          (Function.update emptyStk (.inr 2) [stateAns (b0 :: tl)]) tl.tail
        have hfin_stk : Function.update (Function.update emptyStk (.inr 2) [stateAns (b0 :: tl)])
            (.inr 1) [] = Function.update emptyStk (.inr 2) [stateAns (b0 :: tl)] := by
          funext j; rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
        rw [hfin_stk] at hdrain
        rcases exists_iterate_step hpeek (exists_iterate_step hread hdrain) with ⟨s, hs, h⟩
        have htl_len : tl.tail.length ≤ B := by
          simp only [List.length_tail]
          have hlen_cons : tl.length + 1 ≤ B := by simpa using hstB
          omega
        exact ⟨s, hs.trans (by omega), h⟩
    have hStepOne : ∀ st : List Bool, stateDone st = false → st.length ≤ B →
        (fStep st).length ≤ B →
        ∃ s ≤ Mstep.time.eval B + 4 * B + 5,
          (flip bind (TM2.step prog))^[s]
            (some ⟨some (.inr 2), v₀, Function.update emptyStk (.inr 1) st⟩) =
            some ⟨some (.inr 2), v₀, Function.update emptyStk (.inr 1) (fStep st)⟩ := by
      intro st hnd hstB hfB
      have hpeek : TM2.step prog ⟨some (.inr 2), v₀, Function.update emptyStk (.inr 1) st⟩ =
          some ⟨some (.inr 4), v₀, Function.update emptyStk (.inr 1) st⟩ := by
        change some (TM2.stepAux (prog (.inr 2)) v₀ _) = _
        dsimp only [prog, whileProg, TM2.stepAux]
        rw [Function.update_self, headD_eq_stateDone, hnd]; rfl
      have hpeek_eq :
          Function.update emptyStk (.inr 1) st =
          Function.update (Function.update emptyStk (.inr 1) (st : List (Γ' (.inr 1))))
            (.inr 0) [] := by
        funext j; rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
      have h4 := exists_iterate_transferStmt prog (.inr 1) (.inr 0) (by simp) id
        (fun s ↦ s.2.2.2.1) mkBoolOpt v₀ (fun _ ↦ rfl) rfl (.inr 4) (some (.inr 6))
        (sampleOpt Bool) sampleOpt_isSome rfl emptyStk (st : List (Γ' (.inr 1)))
        ([] : List (Γ' (.inr 0)))
      rw [← hpeek_eq, List.map_id, List.append_nil] at h4
      have h4_eq :
          Function.update (Function.update emptyStk (.inr 1) []) (.inr 0) st.reverse =
          Function.update (Function.update emptyStk (.inr 0) (st.reverse : List (Γ' (.inr 0))))
            (injK₂ Mstep.tm.k₀) [] := by
        funext j; rcases j with ((_ | k) | j)
        · rfl
        · dsimp only [injK₂]
          by_cases hk : k = Mstep.tm.k₀ <;> [subst hk; skip] <;> simp [emptyStk, *]
        · fin_cases j <;> rfl
      rw [h4_eq] at h4
      let in₂ := st.map Mstep.inputAlphabet.invFun
      let out₂ := (fStep st).map Mstep.outputAlphabet.invFun
      let init₂ : TM2.Cfg Mstep.tm.Γ Mstep.tm.Λ Mstep.tm.σ := initList Mstep.tm in₂
      let halt₂ : TM2.Cfg Mstep.tm.Γ Mstep.tm.Λ Mstep.tm.σ := haltList Mstep.tm out₂
      have h6 := exists_iterate_transferStmt prog (.inr 0) (injK₂ Mstep.tm.k₀) (fun h ↦ nomatch h)
        Mstep.inputAlphabet.symm (fun s ↦ s.2.2.2.2) mkIn₂Opt v₀ (fun _ ↦ rfl) rfl
        (.inr 6) (some (injΛ₂ Mstep.tm.main)) (sampleOpt (Mstep.tm.Γ Mstep.tm.k₀))
        sampleOpt_isSome rfl emptyStk (st.reverse : List (Γ' (.inr 0)))
        ([] : List (Γ' (injK₂ Mstep.tm.k₀)))
      have hin₂_eq : st.reverse.reverse.map Mstep.inputAlphabet.symm ++ [] = in₂ := by simp [in₂]
      rw [hin₂_eq, List.length_reverse] at h6
      have h6_end :
          (⟨some (injΛ₂ Mstep.tm.main), v₀,
            Function.update (Function.update emptyStk (.inr 0) []) (injK₂ Mstep.tm.k₀) in₂⟩ :
            TM2.Cfg Γ' Λ' σ') =
          liftCfg injK₂ injΛ₂ (some (.inr 7))
            (fun v ↦ (Minit.tm.initialState, v, (false, none, none))) mkStk₂ init₂ := by
        rw [liftCfg_def]
        refine cfg_ext rfl rfl fun
          | .inl (.inl _) => rfl
          | .inl (.inr k) => by
            dsimp only [mkStk₂, init₂, initList, emptyStk]
            by_cases hk : k = Mstep.tm.k₀
            · subst hk; simp [injK₂]
            · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₂ Mstep.tm.k₀ ↦
                hk (Sum.inr.inj (Sum.inl.inj h))),
                Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = (.inr 0 : K') ↦ nomatch h)]
              simp [hk]
          | .inr j => by fin_cases j <;> rfl
      rw [h6_end] at h6
      have hout₂ := Mstep.outputsFun st
      have hmstep : ∃ s ≤ Mstep.time.eval st.length,
          (flip bind (TM2.step prog))^[s]
            (some (liftCfg injK₂ injΛ₂ (some (.inr 7))
              (fun v ↦ (Minit.tm.initialState, v, (false, none, none))) mkStk₂ init₂)) =
            some (liftCfg injK₂ injΛ₂ (some (.inr 7))
              (fun v ↦ (Minit.tm.initialState, v, (false, none, none))) mkStk₂ halt₂) :=
        ⟨hout₂.steps, hout₂.steps_le_m, iterate_liftStmt injK₂ injΛ₂ (some (.inr 7))
          (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2))
          (fun v ↦ (Minit.tm.initialState, v, (false, none, none))) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
          mkStk₂ (fun _ _ ↦ rfl)
          (fun S k u ↦ by
            funext j; rcases j with ((_ | k') | j)
            · rfl
            · by_cases hk : k' = k
              · subst hk; simp [mkStk₂, injK₂]
              · rw [Function.update_of_ne (a := Sum.inl (Sum.inr k')) (a' := injK₂ k)
                  (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]; simp [mkStk₂, hk]
            · rfl)
          (Mstep.tm.m : Mstep.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) Mstep.tm.Λ Mstep.tm.σ)
          prog (fun _ ↦ rfl) hout₂.steps (by exact hout₂.evals_in_steps)⟩
      have hmstep_end : liftCfg injK₂ injΛ₂ (some (.inr 7))
          (fun v ↦ (Minit.tm.initialState, v, (false, none, none))) mkStk₂ halt₂ =
          ⟨some (.inr 7), v₀,
            Function.update (Function.update emptyStk (injK₂ Mstep.tm.k₁) out₂) (.inr 0) []⟩ := by
        rw [liftCfg_def]
        refine cfg_ext rfl rfl fun
          | .inl (.inl _) => rfl
          | .inl (.inr k) => by
            dsimp only [mkStk₂, halt₂, haltList, emptyStk]
            rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = (.inr 0 : K') ↦ nomatch h)]
            by_cases hk : k = Mstep.tm.k₁
            · subst hk; simp [injK₂]
            · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₂ Mstep.tm.k₁ ↦
                hk (Sum.inr.inj (Sum.inl.inj h)))]; simp [hk]
          | .inr j => by fin_cases j <;> rfl
      rw [hmstep_end] at hmstep
      have h7 := exists_iterate_transferStmt prog (injK₂ Mstep.tm.k₁) (.inr 0) (fun h ↦ nomatch h)
        Mstep.outputAlphabet (fun s ↦ s.2.2.2.1) mkBoolOpt v₀ (fun _ ↦ rfl) rfl
        (.inr 7) (some (.inr 1)) (sampleOpt Bool) sampleOpt_isSome rfl
        emptyStk (out₂ : List (Γ' (injK₂ Mstep.tm.k₁))) ([] : List (Γ' (.inr 0)))
      have hout₂_map : out₂.reverse.map Mstep.outputAlphabet ++ [] = (fStep st).reverse := by
        simp [out₂, ← List.map_reverse]
      rw [hout₂_map] at h7
      have h7_eq :
          Function.update (Function.update emptyStk (injK₂ Mstep.tm.k₁) []) (.inr 0)
            (fStep st).reverse =
          Function.update (Function.update emptyStk (.inr 0)
            ((fStep st).reverse : List (Γ' (.inr 0)))) (.inr 1) [] := by
        funext j; rcases j with ((_ | k) | j)
        · rfl
        · dsimp only [injK₂]
          by_cases hk : k = Mstep.tm.k₁ <;> [subst hk; skip] <;> simp [emptyStk, *]
        · fin_cases j <;> rfl
      rw [h7_eq] at h7
      have h1 := exists_iterate_transferStmt prog (.inr 0) (.inr 1) (by simp) id
        (fun s ↦ s.2.2.2.1) mkBoolOpt v₀ (fun _ ↦ rfl) rfl (.inr 1) (some (.inr 2))
        (sampleOpt Bool) sampleOpt_isSome rfl emptyStk ((fStep st).reverse : List (Γ' (.inr 0)))
        ([] : List (Γ' (.inr 1)))
      rw [List.reverse_reverse, List.map_id, List.append_nil, List.length_reverse] at h1
      have h1_end :
          Function.update (Function.update emptyStk (.inr 0) []) (.inr 1)
            (fStep st : List (Γ' (.inr 1))) =
          Function.update emptyStk (.inr 1) (fStep st : List (Γ' (.inr 1))) := by
        funext j; rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
      rw [h1_end] at h1
      rcases exists_iterate_step hpeek
        (exists_iterate_trans
          (exists_iterate_trans (exists_iterate_trans (exists_iterate_trans h4 h6) hmstep) h7) h1)
        with ⟨s, hs, h⟩
      have hmtime : Mstep.time.eval st.length ≤ Mstep.time.eval B :=
        Mstep.time.monotone_eval_nat hstB
      have hout₂_len : out₂.length = (fStep st).length := by simp [out₂]
      exact ⟨s, hs.trans (by omega), h⟩
    have hLoop : ∀ (m k : ℕ), k + m = T →
        ∃ s ≤ m * (Mstep.time.eval B + 4 * B + 5) + (B + 3),
          (flip bind (TM2.step prog))^[s]
            (some ⟨some (.inr 2), v₀, Function.update emptyStk (.inr 1) (fStep^[k] st₀)⟩) =
            some ⟨none, v₀,
              Function.update emptyStk (.inr 2) [stateAns (fStep^[T] st₀)]⟩ := by
      intro m; induction m with
      | zero =>
        intro k hkm; obtain rfl : k = T := by omega
        rw [Nat.zero_mul, Nat.zero_add]
        exact hHaltFrom (fStep^[k] st₀) hdone (hB k le_rfl)
      | succ m ih =>
        intro k hkm
        by_cases hdk : stateDone (fStep^[k] st₀) = true
        · have hfixT : fStep^[T] st₀ = fStep^[k] st₀ := by
            rw [show T = m + 1 + k by omega, Function.iterate_add_apply,
              iterate_fix_of_done hfix hdk (m + 1)]
          rw [hfixT]
          rcases hHaltFrom (fStep^[k] st₀) hdk (hB k (by omega)) with ⟨s, hs, h⟩
          exact ⟨s, hs.trans (Nat.le_add_left _ _), h⟩
        · have hnd : stateDone (fStep^[k] st₀) = false := Bool.eq_false_iff.mpr hdk
          have hBk1 : (fStep (fStep^[k] st₀)).length ≤ B := by
            simpa only [Function.iterate_succ_apply'] using hB (k + 1) (by omega)
          have hs1 := hStepOne (fStep^[k] st₀) hnd (hB k (by omega)) hBk1
          have hs2 := ih (k + 1) (by omega)
          rw [Function.iterate_succ_apply'] at hs2
          rcases exists_iterate_trans hs1 hs2 with ⟨s, hs, h⟩
          have hmul : (m + 1) * (Mstep.time.eval B + 4 * B + 5) =
              m * (Mstep.time.eval B + 4 * B + 5) + (Mstep.time.eval B + 4 * B + 5) :=
            Nat.succ_mul _ _
          exact ⟨s, hs.trans (by rw [hmul]; omega), h⟩
    rcases exists_iterate_trans hStartLoop (hLoop T 0 (Nat.zero_add T)) with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by omega), hev⟩
  have hmap_out :
      ((encodeBool (stateAns (fStep^[T] (fInit a)))).map
        (whileBitsAux Minit Mstep).outputAlphabet.invFun) =
        [stateAns (fStep^[T] st₀)] := rfl
  change TM2OutputsInTime (whileBitsAux Minit Mstep).tm in₁
    (some ((encodeBool _).map (whileBitsAux Minit Mstep).outputAlphabet.invFun)) _
  rw [hmap_out]
  exact @outputsInTimeOfExists K' _ _ (injK₁ Minit.tm.k₀) (.inr 2) Γ' Minit.tm.Γk₀Fin Λ' _
    (injΛ₁ Minit.tm.main) σ' _ v₀ prog (in₁ : List (Γ' (injK₁ Minit.tm.k₀)))
    ([stateAns (fStep^[T] st₀)] : List (Γ' (.inr 2)))
    (Minit.time.eval (ea a).length + (2 * B + 2) +
      T * (Mstep.time.eval B + 4 * B + 5) + (B + 3))
    (liftCfg injK₁ injΛ₁ (some (.inr 0))
      (fun v ↦ (v, Mstep.tm.initialState, (false, none, none))) mkStk₁ init₁)
    ⟨none, v₀, Function.update emptyStk (.inr 2) [stateAns (fStep^[T] st₀)]⟩
    ⟨by rw [liftCfg_l]; rfl, by rw [liftCfg_var]; rfl,
      by rw [liftCfg_stk]; dsimp only [mkStk₁, injK₁, init₁, initList]; simp,
      fun j hj ↦ by
        rw [liftCfg_stk]
        rcases j with ((k | _) | j)
        · have hk : k ≠ Minit.tm.k₀ := fun h ↦ hj (h ▸ rfl)
          dsimp only [mkStk₁, init₁, initList]; simp [hk]
        · rfl
        · rfl⟩
    ⟨rfl, rfl, rfl, fun j hj ↦ by
      rcases j with ((_ | _) | j)
      · rfl
      · rfl
      · fin_cases j <;> first | rfl | exact (hj rfl).elim⟩
    hMain

end WhileBitsTM2

end Papers.arxiv_2104_06547
