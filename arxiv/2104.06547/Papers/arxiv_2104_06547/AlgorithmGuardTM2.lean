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

public import Papers.arxiv_2104_06547.TM2Splicing

import Mathlib.Tactic.FinCases

/-!
# Multi-Stack `FinTM2` Guarded Execution Combinator `guardedBoolAux`

This module constructs the lazy Boolean-guarded multi-stack Turing machine combinator
`guardedBoolAux` that runs a polynomial-time guard `Mcond`, executes a fast polynomial-time
fallback `Mfast` when `cond a = false`, and runs the exponential worker `Mwork` only when
`cond a = true`, strictly inside `Papers.arxiv_2104_06547`.

## Main declarations

- **`guardedBoolAux`**: spliced `TM2ComputableAux αΓ Bool` testing `Mcond` before dispatching to
  either `Mwork` (`cond a = true`) or `Mfast` (`cond a = false`).
- **`guardedBoolAux_outputsInTime_true`**: explicit linear overhead plus `Mcond` and `Mwork` time.
- **`guardedBoolAux_outputsInTime_false`**: pure polynomial time bound when `cond a = false`.

## Source correspondence

Supports the uniform `Turing.FinTM2` runtime realizations for Theorem 1, Corollary 2, and
Theorem 3 in `main.tex` (`arXiv:2104.06547v1`, `main.tex:178--534`).
-/

public section

namespace Papers.arxiv_2104_06547

open Computability Turing StateTransition

/-! ### Lazy Boolean-Guarded Combinator `guardedBoolAux` -/

section GuardTM2

private abbrev GuardK (K₁ K₂ K₃ : Type) := (K₁ ⊕ (K₂ ⊕ K₃)) ⊕ Fin 4
private abbrev GuardΛ (Λ₁ Λ₂ Λ₃ : Type) := (Λ₁ ⊕ (Λ₂ ⊕ Λ₃)) ⊕ Fin 7

private abbrev guardΓ {K₁ K₂ K₃ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) (Γ₃ : K₃ → Type)
    (αΓ : Type) : GuardK K₁ K₂ K₃ → Type
  | .inl (.inl k) => Γ₁ k
  | .inl (.inr (.inl k)) => Γ₂ k
  | .inl (.inr (.inr k)) => Γ₃ k
  | .inr 0 | .inr 1 | .inr 2 => αΓ
  | .inr 3 => Bool

private abbrev GuardScratch (αΓ Γ₁₀ Γ₂₀ Γ₃₀ : Type) :=
  Option (Bool ⊕ αΓ ⊕ Γ₁₀ ⊕ Γ₂₀ ⊕ Γ₃₀)

private noncomputable def guardProg {α αΓ : Type} {ea : α → List αΓ}
    {cond fastAns : α → Bool}
    (Mcond : TM2ComputableInPolyTime ea encodeBool cond)
    (Mfast : TM2ComputableInPolyTime ea encodeBool fastAns)
    (Mwork : TM2ComputableAux αΓ Bool) :
    GuardΛ Mcond.tm.Λ Mfast.tm.Λ Mwork.tm.Λ →
      TM2.Stmt (guardΓ Mcond.tm.Γ Mfast.tm.Γ Mwork.tm.Γ αΓ)
        (GuardΛ Mcond.tm.Λ Mfast.tm.Λ Mwork.tm.Λ)
        (Mcond.tm.σ × Mfast.tm.σ × Mwork.tm.σ ×
          GuardScratch αΓ (Mcond.tm.Γ Mcond.tm.k₀) (Mfast.tm.Γ Mfast.tm.k₀)
            (Mwork.tm.Γ Mwork.tm.k₀)) :=
  let Scratch := GuardScratch αΓ (Mcond.tm.Γ Mcond.tm.k₀)
    (Mfast.tm.Γ Mfast.tm.k₀) (Mwork.tm.Γ Mwork.tm.k₀)
  let σ' := Mcond.tm.σ × Mfast.tm.σ × Mwork.tm.σ × Scratch
  let v₀ : σ' := (Mcond.tm.initialState, Mfast.tm.initialState, Mwork.tm.initialState, none)
  let mkScr : Scratch → σ' := fun x ↦
    (Mcond.tm.initialState, Mfast.tm.initialState, Mwork.tm.initialState, x)
  let injK₁ : Mcond.tm.K → GuardK Mcond.tm.K Mfast.tm.K Mwork.tm.K := Sum.inl ∘ Sum.inl
  let injK₂ : Mfast.tm.K → GuardK Mcond.tm.K Mfast.tm.K Mwork.tm.K := Sum.inl ∘ Sum.inr ∘ Sum.inl
  let injK₃ : Mwork.tm.K → GuardK Mcond.tm.K Mfast.tm.K Mwork.tm.K := Sum.inl ∘ Sum.inr ∘ Sum.inr
  let injΛ₁ : Mcond.tm.Λ → GuardΛ Mcond.tm.Λ Mfast.tm.Λ Mwork.tm.Λ := Sum.inl ∘ Sum.inl
  let injΛ₂ : Mfast.tm.Λ → GuardΛ Mcond.tm.Λ Mfast.tm.Λ Mwork.tm.Λ := Sum.inl ∘ Sum.inr ∘ Sum.inl
  let injΛ₃ : Mwork.tm.Λ → GuardΛ Mcond.tm.Λ Mfast.tm.Λ Mwork.tm.Λ := Sum.inl ∘ Sum.inr ∘ Sum.inr
  fun
    | .inr 0 =>
      match sampleOpt αΓ with
      | none => .goto (fun _ ↦ .inr 1)
      | some d =>
        .pop (.inr 0) (fun _ o ↦ mkScr (o.map (.inr ∘ .inl)))
          (.branch (fun s ↦ match s.2.2.2 with | some (.inr (.inl _)) => true | _ => false)
            (.push (.inr 1)
              (fun s ↦ match s.2.2.2 with | some (.inr (.inl x)) => x | _ => d)
              (.push (.inr 2)
                (fun s ↦ match s.2.2.2 with | some (.inr (.inl x)) => x | _ => d)
                (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 0))))
            (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 1)))
    | .inr 1 =>
      transferStmt (.inr 2) (injK₁ Mcond.tm.k₀) Mcond.inputAlphabet.symm
        (fun s ↦ match s.2.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
        (fun o ↦ mkScr (o.map (.inr ∘ .inr ∘ .inl))) v₀
        (.inr 1) (some (injΛ₁ Mcond.tm.main)) (sampleOpt (Mcond.tm.Γ Mcond.tm.k₀))
    | .inl (.inl l) =>
      liftStmt injK₁ injΛ₁ (some (.inr 2)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (Mcond.tm.m l)
    | .inr 2 =>
      .pop (injK₁ Mcond.tm.k₁)
        (fun _ o ↦ mkScr (o.map fun x ↦ .inl (Mcond.outputAlphabet x)))
        (.branch (fun s ↦ match s.2.2.2 with | some (.inl b) => b | _ => false)
          (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 3))
          (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 4)))
    | .inr 3 =>
      transferStmt (.inr 1) (injK₃ Mwork.tm.k₀) Mwork.inputAlphabet.symm
        (fun s ↦ match s.2.2.2 with
          | some (.inr (.inr (.inr (.inr x)))) => some x | _ => none)
        (fun o ↦ mkScr (o.map (.inr ∘ .inr ∘ .inr ∘ .inr))) v₀
        (.inr 3) (some (injΛ₃ Mwork.tm.main)) (sampleOpt (Mwork.tm.Γ Mwork.tm.k₀))
    | .inl (.inr (.inr l)) =>
      liftStmt injK₃ injΛ₃ (some (.inr 5))
        (fun s ↦ s.2.2.1) (fun s v ↦ (s.1, s.2.1, v, s.2.2.2)) (Mwork.tm.m l)
    | .inr 5 =>
      transferStmt (injK₃ Mwork.tm.k₁) (.inr 3) Mwork.outputAlphabet
        (fun s ↦ match s.2.2.2 with | some (.inl b) => some b | _ => none)
        (fun o ↦ mkScr (o.map .inl)) v₀ (.inr 5) none (sampleOpt Bool)
    | .inr 4 =>
      transferStmt (.inr 1) (injK₂ Mfast.tm.k₀) Mfast.inputAlphabet.symm
        (fun s ↦ match s.2.2.2 with
          | some (.inr (.inr (.inr (.inl x)))) => some x | _ => none)
        (fun o ↦ mkScr (o.map (.inr ∘ .inr ∘ .inr ∘ .inl))) v₀
        (.inr 4) (some (injΛ₂ Mfast.tm.main)) (sampleOpt (Mfast.tm.Γ Mfast.tm.k₀))
    | .inl (.inr (.inl l)) =>
      liftStmt injK₂ injΛ₂ (some (.inr 6))
        (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (Mfast.tm.m l)
    | .inr 6 =>
      transferStmt (injK₂ Mfast.tm.k₁) (.inr 3) Mfast.outputAlphabet
        (fun s ↦ match s.2.2.2 with | some (.inl b) => some b | _ => none)
        (fun o ↦ mkScr (o.map .inl)) v₀ (.inr 6) none (sampleOpt Bool)

/-- Lazy guarded machine: evaluates `Mcond`; if `false` runs `Mfast` in polynomial time; if `true`
runs `Mwork` on the saved input. -/
noncomputable def guardedBoolAux {α αΓ : Type} [Fintype αΓ] {ea : α → List αΓ}
    {cond fastAns : α → Bool}
    (Mcond : TM2ComputableInPolyTime ea encodeBool cond)
    (Mfast : TM2ComputableInPolyTime ea encodeBool fastAns)
    (Mwork : TM2ComputableAux αΓ Bool) : TM2ComputableAux αΓ Bool :=
  let _ := Mcond.tm.kDecidableEq; let _ := Mfast.tm.kDecidableEq; let _ := Mwork.tm.kDecidableEq
  let _ := Mcond.tm.kFin; let _ := Mfast.tm.kFin; let _ := Mwork.tm.kFin
  let _ := Mcond.tm.ΛFin; let _ := Mfast.tm.ΛFin; let _ := Mwork.tm.ΛFin
  let _ := Mcond.tm.σFin; let _ := Mfast.tm.σFin; let _ := Mwork.tm.σFin
  let _ := Mcond.tm.Γk₀Fin; let _ := Mfast.tm.Γk₀Fin; let _ := Mwork.tm.Γk₀Fin
  { tm :=
      { K := GuardK Mcond.tm.K Mfast.tm.K Mwork.tm.K
        k₀ := .inr 0
        k₁ := .inr 3
        Γ := guardΓ Mcond.tm.Γ Mfast.tm.Γ Mwork.tm.Γ αΓ
        Λ := GuardΛ Mcond.tm.Λ Mfast.tm.Λ Mwork.tm.Λ
        main := .inr 0
        σ := Mcond.tm.σ × Mfast.tm.σ × Mwork.tm.σ ×
          GuardScratch αΓ (Mcond.tm.Γ Mcond.tm.k₀)
            (Mfast.tm.Γ Mfast.tm.k₀) (Mwork.tm.Γ Mwork.tm.k₀)
        initialState := (Mcond.tm.initialState, Mfast.tm.initialState, Mwork.tm.initialState, none)
        Γk₀Fin := inferInstanceAs (Fintype αΓ)
        m := guardProg Mcond Mfast Mwork }
    inputAlphabet := Equiv.refl αΓ
    outputAlphabet := Equiv.refl Bool }

private lemma guardedBoolAux_evals {α αΓ : Type} {ea : α → List αΓ}
    {cond fastAns : α → Bool}
    (Mcond : TM2ComputableInPolyTime ea encodeBool cond)
    (Mfast : TM2ComputableInPolyTime ea encodeBool fastAns)
    (Mwork : TM2ComputableAux αΓ Bool) (a : α) :
    let _ := Mcond.tm.kDecidableEq; let _ := Mfast.tm.kDecidableEq; let _ := Mwork.tm.kDecidableEq
    let _ := Mcond.tm.kFin; let _ := Mfast.tm.kFin; let _ := Mwork.tm.kFin
    let _ := Mcond.tm.ΛFin; let _ := Mfast.tm.ΛFin; let _ := Mwork.tm.ΛFin
    let _ := Mcond.tm.σFin; let _ := Mfast.tm.σFin; let _ := Mwork.tm.σFin
    let _ := Mcond.tm.Γk₀Fin; let _ := Mfast.tm.Γk₀Fin; let _ := Mwork.tm.Γk₀Fin
    let K' := GuardK Mcond.tm.K Mfast.tm.K Mwork.tm.K
    let Γ' := guardΓ Mcond.tm.Γ Mfast.tm.Γ Mwork.tm.Γ αΓ
    let Λ' := GuardΛ Mcond.tm.Λ Mfast.tm.Λ Mwork.tm.Λ
    let σ' := Mcond.tm.σ × Mfast.tm.σ × Mwork.tm.σ ×
      GuardScratch αΓ (Mcond.tm.Γ Mcond.tm.k₀) (Mfast.tm.Γ Mfast.tm.k₀) (Mwork.tm.Γ Mwork.tm.k₀)
    let v₀ : σ' := (Mcond.tm.initialState, Mfast.tm.initialState, Mwork.tm.initialState, none)
    let emptyStk : ∀ k' : K', List (Γ' k') := fun _ ↦ []
    let nextLbl : Λ' := if cond a then .inr 3 else .inr 4
    ∃ s ≤ 2 * (ea a).length + Mcond.time.eval (ea a).length + 3,
      (flip bind (TM2.step (guardProg Mcond Mfast Mwork)))^[s]
        (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) (ea a)⟩) =
        some ⟨some nextLbl, v₀, Function.update emptyStk (.inr 1) (ea a).reverse⟩ := by
  let _ := Mcond.tm.kDecidableEq; let _ := Mfast.tm.kDecidableEq; let _ := Mwork.tm.kDecidableEq
  let _ := Mcond.tm.kFin; let _ := Mfast.tm.kFin; let _ := Mwork.tm.kFin
  let _ := Mcond.tm.ΛFin; let _ := Mfast.tm.ΛFin; let _ := Mwork.tm.ΛFin
  let _ := Mcond.tm.σFin; let _ := Mfast.tm.σFin; let _ := Mwork.tm.σFin
  let _ := Mcond.tm.Γk₀Fin; let _ := Mfast.tm.Γk₀Fin; let _ := Mwork.tm.Γk₀Fin
  let K' := GuardK Mcond.tm.K Mfast.tm.K Mwork.tm.K
  let Γ' := guardΓ Mcond.tm.Γ Mfast.tm.Γ Mwork.tm.Γ αΓ
  let Λ' := GuardΛ Mcond.tm.Λ Mfast.tm.Λ Mwork.tm.Λ
  let Scratch := GuardScratch αΓ (Mcond.tm.Γ Mcond.tm.k₀)
    (Mfast.tm.Γ Mfast.tm.k₀) (Mwork.tm.Γ Mwork.tm.k₀)
  let σ' := Mcond.tm.σ × Mfast.tm.σ × Mwork.tm.σ × Scratch
  let v₀ : σ' := (Mcond.tm.initialState, Mfast.tm.initialState, Mwork.tm.initialState, none)
  let mkScr : Scratch → σ' := fun x ↦
    (Mcond.tm.initialState, Mfast.tm.initialState, Mwork.tm.initialState, x)
  let injK₁ : Mcond.tm.K → K' := Sum.inl ∘ Sum.inl
  let injΛ₁ : Mcond.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
  let prog := guardProg Mcond Mfast Mwork
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let L := ea a
  have hp0 : ∃ s ≤ L.length + 1,
      (flip bind (TM2.step prog))^[s]
        (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) (L : List (Γ' (.inr 0)))⟩) =
        some ⟨some (.inr 1), v₀,
          Function.update (Function.update emptyStk (.inr 2) (L.reverse : List (Γ' (.inr 2))))
            (.inr 1) (L.reverse : List (Γ' (.inr 1)))⟩ := by
    rcases ha : sampleOpt αΓ with _ | d
    · cases hL : L with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
        simp only [prog, guardProg, ha, TM2.stepAux]
        exact congrArg some (cfg_ext rfl rfl fun j ↦ by
          rcases j with ((_ | (_ | _)) | j) <;> [rfl; rfl; rfl; (fin_cases j <;> rfl)])
      | cons x _ => have h := sampleOpt_isSome x; rw [ha] at h; cases h
    · have hdup : ∀ (u r₁ r₂ : List αΓ), ∃ s ≤ u.length + 1,
          (flip bind (TM2.step prog))^[s]
            (some ⟨some (.inr 0), v₀,
              Function.update (Function.update (Function.update emptyStk (.inr 0) u) (.inr 2) r₂)
                (.inr 1) r₁⟩) =
            some ⟨some (.inr 1), v₀,
              Function.update (Function.update emptyStk (.inr 2) (u.reverse ++ r₂))
                (.inr 1) (u.reverse ++ r₁)⟩ := by
        intro u; induction u with
        | nil =>
          intro r₁ r₂; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
          change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
          simp only [prog, guardProg, ha, TM2.stepAux, v₀]
          exact congrArg some (cfg_ext rfl rfl fun j ↦ by
            rcases j with ((_ | (_ | _)) | j) <;> [rfl; rfl; rfl; (fin_cases j <;> rfl)])
        | cons x xs ih =>
          intro r₁ r₂
          rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
            List.singleton_append, List.append_assoc, List.singleton_append]
          refine exists_iterate_step ?_ (ih (x :: r₁) (x :: r₂))
          change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
          simp only [prog, guardProg, ha, TM2.stepAux, v₀]
          exact congrArg some (cfg_ext rfl rfl fun j ↦ by
            rcases j with ((_ | (_ | _)) | j) <;> [rfl; rfl; rfl; (fin_cases j <;> rfl)])
      have h0eq : Function.update emptyStk (.inr 0) (L : List (Γ' (.inr 0))) =
          Function.update (Function.update (Function.update emptyStk (.inr 0) L) (.inr 2) [])
            (.inr 1) [] :=
        funext fun j ↦ by
          rcases j with ((_ | (_ | _)) | j) <;> [rfl; rfl; rfl; (fin_cases j <;> rfl)]
      rw [h0eq]; simpa only [List.append_nil] using hdup L [] []
  let baseSaved := Function.update emptyStk (.inr 1) (L.reverse : List (Γ' (.inr 1)))
  have hp0_eq :
      Function.update (Function.update emptyStk (.inr 2) (L.reverse : List (Γ' (.inr 2))))
        (.inr 1) (L.reverse : List (Γ' (.inr 1))) =
      Function.update (Function.update baseSaved (.inr 2) (L.reverse : List (Γ' (.inr 2))))
        (injK₁ Mcond.tm.k₀) [] := by
    funext j; rcases j with ((k | (_ | _)) | j)
    · by_cases hk : k = Mcond.tm.k₀ <;> [subst hk; skip] <;> simp [baseSaved, emptyStk, injK₁, *]
    · rfl
    · rfl
    · fin_cases j <;> rfl
  rw [hp0_eq] at hp0
  have hp1 := exists_iterate_transferStmt prog (.inr 2) (injK₁ Mcond.tm.k₀) (fun h ↦ nomatch h)
    Mcond.inputAlphabet.symm
    (fun s ↦ match s.2.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
    (fun o ↦ mkScr (o.map (.inr ∘ .inr ∘ .inl))) v₀ (fun _ ↦ rfl) rfl
    (.inr 1) (some (injΛ₁ Mcond.tm.main)) (sampleOpt (Mcond.tm.Γ Mcond.tm.k₀)) sampleOpt_isSome
    rfl baseSaved (L.reverse : List (Γ' (.inr 2))) ([] : List (Γ' (injK₁ Mcond.tm.k₀)))
  let in₁ := L.map Mcond.inputAlphabet.invFun
  let out₁ := (encodeBool (cond a)).map Mcond.outputAlphabet.invFun
  have hin₁_eq : L.reverse.reverse.map Mcond.inputAlphabet.symm ++ [] = in₁ := by simp [in₁]
  rw [hin₁_eq, List.length_reverse] at hp1
  let mkStk₁ : (∀ k, List (Mcond.tm.Γ k)) → ∀ k', List (Γ' k') := fun S ↦ fun
    | .inl (.inl k) => S k
    | .inr 1 => L.reverse
    | .inl (.inr _) | .inr 0 | .inr 2 | .inr 3 => []
  let init₁ : TM2.Cfg Mcond.tm.Γ Mcond.tm.Λ Mcond.tm.σ := initList Mcond.tm in₁
  let halt₁ : TM2.Cfg Mcond.tm.Γ Mcond.tm.Λ Mcond.tm.σ := haltList Mcond.tm out₁
  have hcfg₁_in :
      (⟨some (injΛ₁ Mcond.tm.main), v₀,
        Function.update (Function.update baseSaved (.inr 2) []) (injK₁ Mcond.tm.k₀) in₁⟩ :
        TM2.Cfg Γ' Λ' σ') =
      liftCfg injK₁ injΛ₁ (some (.inr 2))
        (fun v ↦ (v, Mfast.tm.initialState, Mwork.tm.initialState, none)) mkStk₁ init₁ := by
    rw [liftCfg_def]
    refine cfg_ext rfl rfl fun j ↦ ?_
    rcases j with ((k | (_ | _)) | j)
    · dsimp only [mkStk₁, init₁, initList, baseSaved, emptyStk, injK₁]
      by_cases hk : k = Mcond.tm.k₀ <;> [subst hk; skip] <;> simp [*]
    · rfl
    · rfl
    · fin_cases j <;> rfl
  rw [hcfg₁_in] at hp1
  have hout₁ := Mcond.outputsFun a
  have hp2 : ∃ s ≤ Mcond.time.eval L.length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, Mfast.tm.initialState, Mwork.tm.initialState, none)) mkStk₁ init₁)) =
        some (liftCfg injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, Mfast.tm.initialState, Mwork.tm.initialState, none)) mkStk₁ halt₁) :=
    ⟨hout₁.steps, hout₁.steps_le_m, iterate_liftStmt injK₁ injΛ₁ (some (.inr 2))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2))
      (fun v ↦ (v, Mfast.tm.initialState, Mwork.tm.initialState, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((k' | (_ | _)) | j)
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₁, injK₁]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inl k')) (a' := injK₁ k)
              (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [mkStk₁, hk]
        · rfl
        · rfl
        · fin_cases j <;> rfl)
      (Mcond.tm.m : Mcond.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) Mcond.tm.Λ Mcond.tm.σ)
      prog (fun _ ↦ rfl) hout₁.steps (by exact hout₁.evals_in_steps)⟩
  have hcfg₁_out : liftCfg injK₁ injΛ₁ (some (.inr 2))
      (fun v ↦ (v, Mfast.tm.initialState, Mwork.tm.initialState, none)) mkStk₁ halt₁ =
      ⟨some (.inr 2), v₀,
        Function.update baseSaved (injK₁ Mcond.tm.k₁) out₁⟩ := by
    rw [liftCfg_def]
    refine cfg_ext rfl rfl fun j ↦ ?_
    rcases j with ((k | (_ | _)) | j)
    · dsimp only [mkStk₁, halt₁, haltList, baseSaved, emptyStk]
      by_cases hk : k = Mcond.tm.k₁
      · subst hk; simp [injK₁]
      · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₁ Mcond.tm.k₁ ↦
          hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [hk]
    · rfl
    · rfl
    · fin_cases j <;> rfl
  rw [hcfg₁_out] at hp2
  have hp3 : TM2.step prog ⟨some (.inr 2), v₀,
      Function.update baseSaved (injK₁ Mcond.tm.k₁) out₁⟩ =
      some ⟨some (if cond a then .inr 3 else .inr 4), v₀, baseSaved⟩ := by
    change some (TM2.stepAux (prog (.inr 2)) v₀ _) = _
    have hout₁_eq : out₁ = [Mcond.outputAlphabet.invFun (cond a)] := rfl
    have hinv : Mcond.outputAlphabet (Mcond.outputAlphabet.invFun (cond a)) = cond a :=
      Mcond.outputAlphabet.right_inv (cond a)
    dsimp only [prog, guardProg, TM2.stepAux]
    rw [Function.update_self, hout₁_eq, List.head?_cons, List.tail_cons, Function.update_idem]
    dsimp only [Option.map, mkScr]
    rw [hinv]
    refine congrArg some (cfg_ext ?_ ?_ fun j ↦ ?_)
    · cases cond a <;> rfl
    · cases cond a <;> rfl
    · cases cond a
      all_goals
        simp only [Bool.cond_false, Bool.cond_true]
        rcases j with ((k | (_ | _)) | j)
        · by_cases hk : k = Mcond.tm.k₁
          · subst hk; simp [baseSaved, emptyStk, injK₁]
          · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₁ Mcond.tm.k₁ ↦
              hk (Sum.inl.inj (Sum.inl.inj h)))]
        · rfl
        · rfl
        · fin_cases j <;> rfl
  rcases exists_iterate_trans (exists_iterate_trans hp0 hp1)
    (exists_iterate_trans hp2 (exists_iterate_step hp3 ⟨0, Nat.zero_le 0, rfl⟩)) with ⟨s, hs, hev⟩
  dsimp only [L] at *
  exact ⟨s, hs.trans (by omega), hev⟩

/-- Step-count theorem for `guardedBoolAux` on inputs where `cond a = true`. -/
noncomputable def guardedBoolAux_outputsInTime_true {α αΓ : Type} [Fintype αΓ] {ea : α → List αΓ}
    {cond fastAns : α → Bool}
    (Mcond : TM2ComputableInPolyTime ea encodeBool cond)
    (Mfast : TM2ComputableInPolyTime ea encodeBool fastAns)
    (Mwork : TM2ComputableAux αΓ Bool) (a : α) (hcond : cond a = true) {ans : Bool} {tWork : ℕ}
    (hWork : TM2OutputsInTime Mwork.tm ((ea a).map Mwork.inputAlphabet.invFun)
      (some ((encodeBool ans).map Mwork.outputAlphabet.invFun)) tWork) :
    TM2OutputsInTime (guardedBoolAux Mcond Mfast Mwork).tm
      ((ea a).map (guardedBoolAux Mcond Mfast Mwork).inputAlphabet.invFun)
      (some ((encodeBool ans).map (guardedBoolAux Mcond Mfast Mwork).outputAlphabet.invFun))
      (3 * (ea a).length + Mcond.time.eval (ea a).length + 6 + tWork) := by
  let _ := Mcond.tm.kDecidableEq; let _ := Mfast.tm.kDecidableEq; let _ := Mwork.tm.kDecidableEq
  let _ := Mcond.tm.kFin; let _ := Mfast.tm.kFin; let _ := Mwork.tm.kFin
  let _ := Mcond.tm.ΛFin; let _ := Mfast.tm.ΛFin; let _ := Mwork.tm.ΛFin
  let _ := Mcond.tm.σFin; let _ := Mfast.tm.σFin; let _ := Mwork.tm.σFin
  let _ := Mcond.tm.Γk₀Fin; let _ := Mfast.tm.Γk₀Fin; let _ := Mwork.tm.Γk₀Fin
  let K' := GuardK Mcond.tm.K Mfast.tm.K Mwork.tm.K
  let Γ' := guardΓ Mcond.tm.Γ Mfast.tm.Γ Mwork.tm.Γ αΓ
  let Λ' := GuardΛ Mcond.tm.Λ Mfast.tm.Λ Mwork.tm.Λ
  let Scratch := GuardScratch αΓ (Mcond.tm.Γ Mcond.tm.k₀)
    (Mfast.tm.Γ Mfast.tm.k₀) (Mwork.tm.Γ Mwork.tm.k₀)
  let σ' := Mcond.tm.σ × Mfast.tm.σ × Mwork.tm.σ × Scratch
  let v₀ : σ' := (Mcond.tm.initialState, Mfast.tm.initialState, Mwork.tm.initialState, none)
  let mkScr : Scratch → σ' := fun x ↦
    (Mcond.tm.initialState, Mfast.tm.initialState, Mwork.tm.initialState, x)
  let injK₃ : Mwork.tm.K → K' := Sum.inl ∘ Sum.inr ∘ Sum.inr
  let injΛ₃ : Mwork.tm.Λ → Λ' := Sum.inl ∘ Sum.inr ∘ Sum.inr
  let prog := guardProg Mcond Mfast Mwork
  let emptyStk : ∀ k' : K', List (Γ' k') := fun _ ↦ []
  let L := ea a
  have hMain : ∃ s ≤ 3 * L.length + Mcond.time.eval L.length + 6 + tWork,
      (flip bind (TM2.step prog))^[s]
        (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩) =
        some ⟨none, v₀, Function.update emptyStk (.inr 3) [ans]⟩ := by
    have hpre := guardedBoolAux_evals Mcond Mfast Mwork a
    dsimp only at hpre; simp only [hcond, ↓reduceIte] at hpre
    have hpre_eq : Function.update emptyStk (.inr 1) (L.reverse : List (Γ' (.inr 1))) =
        Function.update (Function.update emptyStk (.inr 1) (L.reverse : List (Γ' (.inr 1))))
          (injK₃ Mwork.tm.k₀) [] := by
      funext j; rcases j with ((_ | (_ | k)) | j)
      · rfl
      · rfl
      · by_cases hk : k = Mwork.tm.k₀
        · subst hk; simp [emptyStk, injK₃]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr (Sum.inr k)) = injK₃ Mwork.tm.k₀ ↦
            hk (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h))))]
      · fin_cases j <;> rfl
    rw [hpre_eq] at hpre
    let in₃ := L.map Mwork.inputAlphabet.invFun
    let out₃ := (encodeBool ans).map Mwork.outputAlphabet.invFun
    have hp3 := exists_iterate_transferStmt prog (.inr 1) (injK₃ Mwork.tm.k₀) (fun h ↦ nomatch h)
      Mwork.inputAlphabet.symm
      (fun s ↦ match s.2.2.2 with | some (.inr (.inr (.inr (.inr x)))) => some x | _ => none)
      (fun o ↦ mkScr (o.map (.inr ∘ .inr ∘ .inr ∘ .inr))) v₀ (fun _ ↦ rfl) rfl
      (.inr 3) (some (injΛ₃ Mwork.tm.main)) (sampleOpt (Mwork.tm.Γ Mwork.tm.k₀)) sampleOpt_isSome
      rfl emptyStk (L.reverse : List (Γ' (.inr 1))) ([] : List (Γ' (injK₃ Mwork.tm.k₀)))
    have hin₃_eq : L.reverse.reverse.map Mwork.inputAlphabet.symm ++ [] = in₃ := by simp [in₃]
    rw [hin₃_eq, List.length_reverse] at hp3
    let mkStk₃ : (∀ k, List (Mwork.tm.Γ k)) → ∀ k', List (Γ' k') := fun S ↦ fun
      | .inl (.inr (.inr k)) => S k
      | .inl (.inl _) | .inl (.inr (.inl _)) | .inr _ => []
    let init₃ : TM2.Cfg Mwork.tm.Γ Mwork.tm.Λ Mwork.tm.σ := initList Mwork.tm in₃
    let halt₃ : TM2.Cfg Mwork.tm.Γ Mwork.tm.Λ Mwork.tm.σ := haltList Mwork.tm out₃
    have hcfg₃_in :
        (⟨some (injΛ₃ Mwork.tm.main), v₀,
          Function.update (Function.update emptyStk (.inr 1) []) (injK₃ Mwork.tm.k₀) in₃⟩ :
          TM2.Cfg Γ' Λ' σ') =
        liftCfg injK₃ injΛ₃ (some (.inr 5))
          (fun v ↦ (Mcond.tm.initialState, Mfast.tm.initialState, v, none)) mkStk₃ init₃ := by
      rw [liftCfg_def]
      refine cfg_ext rfl rfl fun j ↦ ?_
      rcases j with ((_ | (_ | k)) | j)
      · rfl
      · rfl
      · dsimp only [mkStk₃, init₃, initList, emptyStk]
        by_cases hk : k = Mwork.tm.k₀ <;> [subst hk; skip] <;> simp [injK₃, *]
      · fin_cases j <;> rfl
    rw [hcfg₃_in] at hp3
    have hpWork : ∃ s ≤ tWork,
        (flip bind (TM2.step prog))^[s]
          (some (liftCfg injK₃ injΛ₃ (some (.inr 5))
            (fun v ↦ (Mcond.tm.initialState, Mfast.tm.initialState, v, none)) mkStk₃ init₃)) =
          some (liftCfg injK₃ injΛ₃ (some (.inr 5))
            (fun v ↦ (Mcond.tm.initialState, Mfast.tm.initialState, v, none)) mkStk₃ halt₃) :=
      ⟨hWork.steps, hWork.steps_le_m, iterate_liftStmt injK₃ injΛ₃ (some (.inr 5))
        (fun s ↦ s.2.2.1) (fun s v ↦ (s.1, s.2.1, v, s.2.2.2))
        (fun v ↦ (Mcond.tm.initialState, Mfast.tm.initialState, v, none))
        (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₃ (fun _ _ ↦ rfl)
        (fun S k u ↦ by
          funext j; rcases j with ((_ | (_ | k')) | j)
          · rfl
          · rfl
          · by_cases hk : k' = k
            · subst hk; simp [mkStk₃, injK₃]
            · rw [Function.update_of_ne (a := Sum.inl (Sum.inr (Sum.inr k'))) (a' := injK₃ k)
                (fun h ↦ hk (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h))))]; simp [mkStk₃, hk]
          · rfl)
        (Mwork.tm.m : Mwork.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₃ k)) Mwork.tm.Λ Mwork.tm.σ)
        prog (fun _ ↦ rfl) hWork.steps (by exact hWork.evals_in_steps)⟩
    have hcfg₃_out : liftCfg injK₃ injΛ₃ (some (.inr 5))
        (fun v ↦ (Mcond.tm.initialState, Mfast.tm.initialState, v, none)) mkStk₃ halt₃ =
        ⟨some (.inr 5), v₀,
          Function.update (Function.update emptyStk (injK₃ Mwork.tm.k₁) out₃) (.inr 3) []⟩ := by
      rw [liftCfg_def]
      refine cfg_ext rfl rfl fun j ↦ ?_
      rcases j with ((_ | (_ | k)) | j)
      · rfl
      · rfl
      · dsimp only [mkStk₃, halt₃, haltList, emptyStk]
        rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr (Sum.inr k)) = (.inr 3 : K') ↦
          nomatch h)]
        by_cases hk : k = Mwork.tm.k₁
        · subst hk; simp [injK₃]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr (Sum.inr k)) = injK₃ Mwork.tm.k₁ ↦
            hk (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h))))]; simp [hk]
      · fin_cases j <;> rfl
    rw [hcfg₃_out] at hpWork
    have hp5 := exists_iterate_transferStmt prog (injK₃ Mwork.tm.k₁) (.inr 3) (fun h ↦ nomatch h)
      Mwork.outputAlphabet (fun s ↦ match s.2.2.2 with | some (.inl b) => some b | _ => none)
      (fun o ↦ mkScr (o.map .inl)) v₀ (fun _ ↦ rfl) rfl (.inr 5) none (sampleOpt Bool)
      sampleOpt_isSome rfl emptyStk (out₃ : List (Γ' (injK₃ Mwork.tm.k₁))) ([] : List (Γ' (.inr 3)))
    have hout₃_map : out₃.reverse.map Mwork.outputAlphabet ++ [] = [ans] := by
      simp [out₃, encodeBool]
    have hout₃_len : out₃.length = 1 := by simp [out₃, encodeBool]
    rw [hout₃_map, hout₃_len] at hp5
    have hfin_eq : Function.update (Function.update emptyStk (injK₃ Mwork.tm.k₁) []) (.inr 3)
        [ans] = Function.update emptyStk (.inr 3) [ans] := by
      funext j; rcases j with ((_ | (_ | k)) | j)
      · rfl
      · rfl
      · rw [Function.update_of_ne (f := Function.update emptyStk (injK₃ Mwork.tm.k₁) [])
            (fun h : Sum.inl (Sum.inr (Sum.inr k)) = (.inr 3 : K') ↦ nomatch h),
          Function.update_of_ne (f := emptyStk)
            (fun h : Sum.inl (Sum.inr (Sum.inr k)) = (.inr 3 : K') ↦ nomatch h)]
        by_cases hk : k = Mwork.tm.k₁
        · subst hk; simp [emptyStk, injK₃]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr (Sum.inr k)) = injK₃ Mwork.tm.k₁ ↦
            hk (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h))))]
      · fin_cases j <;> rfl
    rw [hfin_eq] at hp5
    rcases exists_iterate_trans (exists_iterate_trans (exists_iterate_trans hpre hp3) hpWork) hp5
      with ⟨s, hs, hev⟩
    dsimp only [L] at *
    exact ⟨s, hs.trans (by omega), hev⟩
  have hmap_in : L.map (guardedBoolAux Mcond Mfast Mwork).inputAlphabet.invFun = L := List.map_id L
  have hmap_out :
      (encodeBool ans).map (guardedBoolAux Mcond Mfast Mwork).outputAlphabet.invFun = [ans] := rfl
  change TM2OutputsInTime (guardedBoolAux Mcond Mfast Mwork).tm _ _ _
  rw [hmap_in, hmap_out]
  exact @outputsInTimeOfExists K' _ _ (.inr 0) (.inr 3) Γ'
    (inferInstanceAs (Fintype αΓ)) Λ' _ (.inr 0) σ' _ v₀ prog L [ans]
    (3 * L.length + Mcond.time.eval L.length + 6 + tWork)
    ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩
    ⟨none, v₀, Function.update emptyStk (.inr 3) [ans]⟩
    ⟨rfl, rfl, rfl, fun j hj ↦ by rcases j with ((_ | (_ | _)) | j) <;> [rfl; rfl; rfl;
      (fin_cases j <;> first | exact (hj rfl).elim | rfl)]⟩
    ⟨rfl, rfl, rfl, fun j hj ↦ by rcases j with ((_ | (_ | _)) | j) <;> [rfl; rfl; rfl;
      (fin_cases j <;> first | exact (hj rfl).elim | rfl)]⟩
    hMain

/-- Step-count theorem for `guardedBoolAux` on inputs where `cond a = false`. -/
noncomputable def guardedBoolAux_outputsInTime_false {α αΓ : Type} [Fintype αΓ] {ea : α → List αΓ}
    {cond fastAns : α → Bool}
    (Mcond : TM2ComputableInPolyTime ea encodeBool cond)
    (Mfast : TM2ComputableInPolyTime ea encodeBool fastAns)
    (Mwork : TM2ComputableAux αΓ Bool) (a : α) (hcond : cond a = false) :
    TM2OutputsInTime (guardedBoolAux Mcond Mfast Mwork).tm
      ((ea a).map (guardedBoolAux Mcond Mfast Mwork).inputAlphabet.invFun)
      (some ((encodeBool (fastAns a)).map
        (guardedBoolAux Mcond Mfast Mwork).outputAlphabet.invFun))
      (3 * (ea a).length + Mcond.time.eval (ea a).length + Mfast.time.eval (ea a).length + 6) := by
  let _ := Mcond.tm.kDecidableEq; let _ := Mfast.tm.kDecidableEq; let _ := Mwork.tm.kDecidableEq
  let _ := Mcond.tm.kFin; let _ := Mfast.tm.kFin; let _ := Mwork.tm.kFin
  let _ := Mcond.tm.ΛFin; let _ := Mfast.tm.ΛFin; let _ := Mwork.tm.ΛFin
  let _ := Mcond.tm.σFin; let _ := Mfast.tm.σFin; let _ := Mwork.tm.σFin
  let _ := Mcond.tm.Γk₀Fin; let _ := Mfast.tm.Γk₀Fin; let _ := Mwork.tm.Γk₀Fin
  let K' := GuardK Mcond.tm.K Mfast.tm.K Mwork.tm.K
  let Γ' := guardΓ Mcond.tm.Γ Mfast.tm.Γ Mwork.tm.Γ αΓ
  let Λ' := GuardΛ Mcond.tm.Λ Mfast.tm.Λ Mwork.tm.Λ
  let Scratch := GuardScratch αΓ (Mcond.tm.Γ Mcond.tm.k₀)
    (Mfast.tm.Γ Mfast.tm.k₀) (Mwork.tm.Γ Mwork.tm.k₀)
  let σ' := Mcond.tm.σ × Mfast.tm.σ × Mwork.tm.σ × Scratch
  let v₀ : σ' := (Mcond.tm.initialState, Mfast.tm.initialState, Mwork.tm.initialState, none)
  let mkScr : Scratch → σ' := fun x ↦
    (Mcond.tm.initialState, Mfast.tm.initialState, Mwork.tm.initialState, x)
  let injK₂ : Mfast.tm.K → K' := Sum.inl ∘ Sum.inr ∘ Sum.inl
  let injΛ₂ : Mfast.tm.Λ → Λ' := Sum.inl ∘ Sum.inr ∘ Sum.inl
  let prog := guardProg Mcond Mfast Mwork
  let emptyStk : ∀ k' : K', List (Γ' k') := fun _ ↦ []
  let L := ea a
  have hMain : ∃ s ≤ 3 * L.length + Mcond.time.eval L.length + Mfast.time.eval L.length + 6,
      (flip bind (TM2.step prog))^[s]
        (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩) =
        some ⟨none, v₀, Function.update emptyStk (.inr 3) [fastAns a]⟩ := by
    have hpre := guardedBoolAux_evals Mcond Mfast Mwork a
    dsimp only at hpre; simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hpre
    have hpre_eq : Function.update emptyStk (.inr 1) (L.reverse : List (Γ' (.inr 1))) =
        Function.update (Function.update emptyStk (.inr 1) (L.reverse : List (Γ' (.inr 1))))
          (injK₂ Mfast.tm.k₀) [] := by
      funext j; rcases j with ((_ | (k | _)) | j)
      · rfl
      · by_cases hk : k = Mfast.tm.k₀
        · subst hk; simp [emptyStk, injK₂]
        · rw [Function.update_of_ne (a := Sum.inl (Sum.inr (Sum.inl k)))
              (a' := injK₂ Mfast.tm.k₀)
              (fun h ↦ hk (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h))))]
      · rfl
      · fin_cases j <;> rfl
    rw [hpre_eq] at hpre
    let in₂ := L.map Mfast.inputAlphabet.invFun
    let out₂ := (encodeBool (fastAns a)).map Mfast.outputAlphabet.invFun
    have hp4 := exists_iterate_transferStmt prog (.inr 1) (injK₂ Mfast.tm.k₀) (fun h ↦ nomatch h)
      Mfast.inputAlphabet.symm
      (fun s ↦ match s.2.2.2 with | some (.inr (.inr (.inr (.inl x)))) => some x | _ => none)
      (fun o ↦ mkScr (o.map (.inr ∘ .inr ∘ .inr ∘ .inl))) v₀ (fun _ ↦ rfl) rfl
      (.inr 4) (some (injΛ₂ Mfast.tm.main)) (sampleOpt (Mfast.tm.Γ Mfast.tm.k₀)) sampleOpt_isSome
      rfl emptyStk (L.reverse : List (Γ' (.inr 1))) ([] : List (Γ' (injK₂ Mfast.tm.k₀)))
    have hin₂_eq : L.reverse.reverse.map Mfast.inputAlphabet.symm ++ [] = in₂ := by simp [in₂]
    rw [hin₂_eq, List.length_reverse] at hp4
    let mkStk₂ : (∀ k, List (Mfast.tm.Γ k)) → ∀ k', List (Γ' k') := fun S ↦ fun
      | .inl (.inr (.inl k)) => S k
      | .inl (.inl _) | .inl (.inr (.inr _)) | .inr _ => []
    let init₂ : TM2.Cfg Mfast.tm.Γ Mfast.tm.Λ Mfast.tm.σ := initList Mfast.tm in₂
    let halt₂ : TM2.Cfg Mfast.tm.Γ Mfast.tm.Λ Mfast.tm.σ := haltList Mfast.tm out₂
    have hcfg₂_in :
        (⟨some (injΛ₂ Mfast.tm.main), v₀,
          Function.update (Function.update emptyStk (.inr 1) []) (injK₂ Mfast.tm.k₀) in₂⟩ :
          TM2.Cfg Γ' Λ' σ') =
        liftCfg injK₂ injΛ₂ (some (.inr 6))
          (fun v ↦ (Mcond.tm.initialState, v, Mwork.tm.initialState, none)) mkStk₂ init₂ := by
      rw [liftCfg_def]
      refine cfg_ext rfl rfl fun j ↦ ?_
      rcases j with ((_ | (k | _)) | j)
      · rfl
      · dsimp only [mkStk₂, init₂, initList, emptyStk]
        by_cases hk : k = Mfast.tm.k₀ <;> [subst hk; skip] <;> simp [injK₂, *]
      · rfl
      · fin_cases j <;> rfl
    rw [hcfg₂_in] at hp4
    have hout₂ := Mfast.outputsFun a
    have hpFast : ∃ s ≤ Mfast.time.eval L.length,
        (flip bind (TM2.step prog))^[s]
          (some (liftCfg injK₂ injΛ₂ (some (.inr 6))
            (fun v ↦ (Mcond.tm.initialState, v, Mwork.tm.initialState, none)) mkStk₂ init₂)) =
          some (liftCfg injK₂ injΛ₂ (some (.inr 6))
            (fun v ↦ (Mcond.tm.initialState, v, Mwork.tm.initialState, none)) mkStk₂ halt₂) :=
      ⟨hout₂.steps, hout₂.steps_le_m, iterate_liftStmt injK₂ injΛ₂ (some (.inr 6))
        (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2))
        (fun v ↦ (Mcond.tm.initialState, v, Mwork.tm.initialState, none))
        (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
        (fun S k u ↦ by
          funext j; rcases j with ((_ | (k' | _)) | j)
          · rfl
          · by_cases hk : k' = k
            · subst hk; simp [mkStk₂, injK₂]
            · rw [Function.update_of_ne (a := Sum.inl (Sum.inr (Sum.inl k'))) (a' := injK₂ k)
                (fun h ↦ hk (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h))))]; simp [mkStk₂, hk]
          · rfl
          · rfl)
        (Mfast.tm.m : Mfast.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) Mfast.tm.Λ Mfast.tm.σ)
        prog (fun _ ↦ rfl) hout₂.steps (by exact hout₂.evals_in_steps)⟩
    have hcfg₂_out : liftCfg injK₂ injΛ₂ (some (.inr 6))
        (fun v ↦ (Mcond.tm.initialState, v, Mwork.tm.initialState, none)) mkStk₂ halt₂ =
        ⟨some (.inr 6), v₀,
          Function.update (Function.update emptyStk (injK₂ Mfast.tm.k₁) out₂) (.inr 3) []⟩ := by
      rw [liftCfg_def]
      refine cfg_ext rfl rfl fun j ↦ ?_
      rcases j with ((_ | (k | _)) | j)
      · rfl
      · dsimp only [mkStk₂, halt₂, haltList, emptyStk]
        rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr (Sum.inl k)) = (.inr 3 : K') ↦
          nomatch h)]
        by_cases hk : k = Mfast.tm.k₁
        · subst hk; simp [injK₂]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr (Sum.inl k)) = injK₂ Mfast.tm.k₁ ↦
            hk (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h))))]; simp [hk]
      · rfl
      · fin_cases j <;> rfl
    rw [hcfg₂_out] at hpFast
    have hp6 := exists_iterate_transferStmt prog (injK₂ Mfast.tm.k₁) (.inr 3) (fun h ↦ nomatch h)
      Mfast.outputAlphabet (fun s ↦ match s.2.2.2 with | some (.inl b) => some b | _ => none)
      (fun o ↦ mkScr (o.map .inl)) v₀ (fun _ ↦ rfl) rfl (.inr 6) none (sampleOpt Bool)
      sampleOpt_isSome rfl emptyStk (out₂ : List (Γ' (injK₂ Mfast.tm.k₁))) ([] : List (Γ' (.inr 3)))
    have hout₂_map : out₂.reverse.map Mfast.outputAlphabet ++ [] = [fastAns a] := by
      simp [out₂, encodeBool]
    have hout₂_len : out₂.length = 1 := by simp [out₂, encodeBool]
    rw [hout₂_map, hout₂_len] at hp6
    have hfin_eq : Function.update (Function.update emptyStk (injK₂ Mfast.tm.k₁) []) (.inr 3)
        [fastAns a] = Function.update emptyStk (.inr 3) [fastAns a] := by
      funext j; rcases j with ((_ | (k | _)) | j)
      · rfl
      · rw [Function.update_of_ne (f := Function.update emptyStk (injK₂ Mfast.tm.k₁) [])
            (fun h : Sum.inl (Sum.inr (Sum.inl k)) = (.inr 3 : K') ↦ nomatch h),
          Function.update_of_ne (f := emptyStk)
            (fun h : Sum.inl (Sum.inr (Sum.inl k)) = (.inr 3 : K') ↦ nomatch h)]
        by_cases hk : k = Mfast.tm.k₁
        · subst hk; simp [emptyStk, injK₂]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr (Sum.inl k)) = injK₂ Mfast.tm.k₁ ↦
            hk (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h))))]
      · rfl
      · fin_cases j <;> rfl
    rw [hfin_eq] at hp6
    rcases exists_iterate_trans (exists_iterate_trans (exists_iterate_trans hpre hp4) hpFast) hp6
      with ⟨s, hs, hev⟩
    dsimp only [L] at *
    exact ⟨s, hs.trans (by omega), hev⟩
  have hmap_in : L.map (guardedBoolAux Mcond Mfast Mwork).inputAlphabet.invFun = L := List.map_id L
  have hmap_out : (encodeBool (fastAns a)).map
      (guardedBoolAux Mcond Mfast Mwork).outputAlphabet.invFun = [fastAns a] := rfl
  change TM2OutputsInTime (guardedBoolAux Mcond Mfast Mwork).tm _ _ _
  rw [hmap_in, hmap_out]
  exact @outputsInTimeOfExists K' _ _ (.inr 0) (.inr 3) Γ'
    (inferInstanceAs (Fintype αΓ)) Λ' _ (.inr 0) σ' _ v₀ prog L [fastAns a]
    (3 * L.length + Mcond.time.eval L.length + Mfast.time.eval L.length + 6)
    ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩
    ⟨none, v₀, Function.update emptyStk (.inr 3) [fastAns a]⟩
    ⟨rfl, rfl, rfl, fun j hj ↦ by rcases j with ((_ | (_ | _)) | j) <;> [rfl; rfl; rfl;
      (fin_cases j <;> first | exact (hj rfl).elim | rfl)]⟩
    ⟨rfl, rfl, rfl, fun j hj ↦ by rcases j with ((_ | (_ | _)) | j) <;> [rfl; rfl; rfl;
      (fin_cases j <;> first | exact (hj rfl).elim | rfl)]⟩
    hMain

end GuardTM2

end Papers.arxiv_2104_06547
