module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sravanthi Chede, Anil Shukla, "Extending
   Merge Resolution to a Family of Proof Systems", arXiv:2112.11044,
   https://arxiv.org/abs/2112.11044. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11044.EFregeBarrier
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.3 Expansion-Projection Theorem (`eFrege+∀red` on `Φ_ψ` → `eFrege` on `ψ`)

This module proves the Expansion-Projection Theorem (`efregeAllRed_barrierQBF_to_efrege`): any
`EFregeAllRed` refutation of the linear-size barrier QBF `barrierQBF n ψ` projects with at most
a factor-of-2 blowup plus `O(n^2 · |ψ|)` matrix overhead to a propositional `EFrege` refutation
of `ψ`. It also defines the polynomial-size simulation predicates `EFregeAllRedPolySimulatesMResT`
and `EFregeAllRedPolySimulatesMResR` corresponding to Section 5.3 (`samplepaper.tex:804-913`).

## Main definitions

- `Papers.arxiv_2112_11044.barrierProj0`, `Papers.arxiv_2112_11044.barrierProj1`: the two
  projection substitutions (`u ↦ ⊥, y ↦ ⊤` and `u ↦ ⊤, y ↦ ⊥`) mapping QBF formulas to
  propositional formulas on `Fin n ⊕ ℕ`.
- `Papers.arxiv_2112_11044.EFregeAllRedPolySimulatesMResT`,
  `Papers.arxiv_2112_11044.EFregeAllRedPolySimulatesMResR`: polynomial-size simulation
  predicates for Section 5.3.

## Main results

- `Papers.arxiv_2112_11044.efregeAllRed_barrierQBF_to_efrege`: Expansion-Projection Theorem.
-/

public section

namespace Papers.arxiv_2112_11044

open Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula

section ExpansionProjection

variable {n : ℕ}

/-- Look up whether an extension index `k` in `exts` is placed left of `u` (`level ≤ n`). -/
@[expose] def isLeftExt {m : ℕ} (n : ℕ)
    (exts : List (EFregeAllRed.QExtDef (BarrierVar n m))) (k : ℕ) : Bool :=
  exts.any fun d ↦ decide (d.idx = k ∧ d.level ≤ n)

/-- Left (`u = ⊥, y = ⊤`) substitution projecting `Formula (BarrierVar n m ⊕ ℕ)` to
`Formula (Fin n ⊕ ℕ)`. -/
@[expose] def barrierProj0 (n m : ℕ) :
    BarrierVar n m ⊕ ℕ → Formula (Fin n ⊕ ℕ)
  | .inl (.x i) => .atom (.inl i)
  | .inl .u => ⊥
  | .inl (.y _) => ⊤
  | .inr k => .atom (.inr (2 * k))

/-- Right (`u = ⊤, y = ⊥`) substitution projecting `Formula (BarrierVar n m ⊕ ℕ)` to
`Formula (Fin n ⊕ ℕ)`, keeping left-of-`u` extensions shared at `2 * k` and duplicating
right-of-`u` extensions at `2 * k + 1`. -/
@[expose] def barrierProj1 (n m : ℕ)
    (exts : List (EFregeAllRed.QExtDef (BarrierVar n m))) :
    BarrierVar n m ⊕ ℕ → Formula (Fin n ⊕ ℕ)
  | .inl (.x i) => .atom (.inl i)
  | .inl .u => ⊤
  | .inl (.y _) => ⊥
  | .inr k => if isLeftExt n exts k then .atom (.inr (2 * k)) else .atom (.inr (2 * k + 1))

/-- Translate a QBF extension list `exts` for `barrierQBF n ψ` into a propositional `EFrege`
extension list (newest first) of length at most `2 * exts.length`. -/
private def projQExts (n m : ℕ) (allExts : List (EFregeAllRed.QExtDef (BarrierVar n m))) :
    List (EFregeAllRed.QExtDef (BarrierVar n m)) → List (EFrege.ExtDef (Fin n))
  | [] => []
  | d :: ds =>
    if d.level ≤ n then
      ⟨2 * d.idx, d.rhs.subst (barrierProj0 n m)⟩ :: projQExts n m allExts ds
    else
      ⟨2 * d.idx + 1, d.rhs.subst (barrierProj1 n m allExts)⟩ ::
      ⟨2 * d.idx, d.rhs.subst (barrierProj0 n m)⟩ :: projQExts n m allExts ds

private theorem projQExts_length_le (n m : ℕ)
    (allExts : List (EFregeAllRed.QExtDef (BarrierVar n m)))
    (ds : List (EFregeAllRed.QExtDef (BarrierVar n m))) :
    (projQExts n m allExts ds).length ≤ 2 * ds.length := by
  induction ds with
  | nil => simp [projQExts]
  | cons d ds ih =>
    simp only [projQExts]
    split_ifs <;> simp only [List.length_cons] <;> omega

/-- Helper: if `⊥ ∈ Δ` or `Proposition.neg ⊤ ∈ Δ`, then `imps Δ ⊥` is derivable from `Γ` in
`10 * (Δ.length + 1) * 7` lines. -/
private theorem deriv_imps_bot_of_false_ant {W : Type*} (Γ Δ : List (Formula W))
    (h : (⊥ : Formula W) ∈ Δ ∨ Proposition.neg (⊤ : Formula W) ∈ Δ) :
    DerivableInSize Γ (imps Δ ⊥) (10 * (Δ.length + 1) * 7) := by
  have hBot : DerivableInSize (Γ ++ Δ) ⊥ 7 := by
    rcases h with hbot | hntop
    · exact (.hyp (List.mem_append_right _ hbot) : DerivableInSize _ ⊥ 1).mono (by omega)
    · exact ((DerivableInSize.hyp (List.mem_append_right _ hntop)).mp (derivTop _)).mono
        (by omega)
  exact derivDeductList hBot

/-- **Expansion-Projection Theorem (`efregeAllRed_barrierQBF_to_efrege`)**: every `EFregeAllRed`
refutation of `barrierQBF n ψ` of size `s` projects to a propositional `EFrege` refutation of `ψ`
of size at most `2 * s + 700 * (2 * n + 3) ^ 2 * cnfSize ψ`. -/
theorem efregeAllRed_barrierQBF_to_efrege {ψ : CNF (Fin n)} {s : ℕ}
    (h : EFregeAllRed.RefutableInSize (barrierQBF n ψ) s) :
    EFrege.RefutableInSize ψ (2 * s + 700 * (2 * n + 3) ^ 2 * cnfSize ψ) := by
  obtain ⟨exts, L, hValid, hProof, hBot, hSize⟩ := h
  let Φ := barrierQBF n ψ
  let p0 := barrierProj0 n ψ.length
  let p1 := barrierProj1 n ψ.length exts
  let pExts := projQExts n ψ.length exts exts
  -- Helper: uniqueness of `idx` in `ValidQExts`
  have hUniq : ∀ {ds : List (EFregeAllRed.QExtDef (BarrierVar n ψ.length))},
      EFregeAllRed.ValidQExts Φ ds →
      ∀ d₁ ∈ ds, ∀ d₂ ∈ ds, d₁.idx = d₂.idx → d₁ = d₂ := by
    intro ds hds
    induction hds with
    | nil => intro _ h; cases h
    | @cons d ds _ _ hfresh _ _ ih =>
      intro d₁ h1 d₂ h2 heq
      rcases List.mem_cons.1 h1 with rfl | h1' <;> rcases List.mem_cons.1 h2 with rfl | h2'
      · rfl
      · exact absurd heq (hfresh d₂ h2')
      · exact absurd heq.symm (hfresh d₁ h1')
      · exact ih d₁ h1' d₂ h2' heq
  have hIsLeft : ∀ d ∈ exts, isLeftExt n exts d.idx = decide (d.level ≤ n) := by
    intro d hd
    apply Bool.eq_iff_iff.2
    simp only [isLeftExt, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨d', hd', hidx, hle⟩
      have heq := hUniq hValid d' hd' d hd hidx
      exact heq ▸ hle
    · intro hle
      exact ⟨d, hd, rfl, hle⟩
  -- Helper: variables in `φ.subst p` come from variables in `φ`
  have hVarsSubst :
      ∀ (f : BarrierVar n ψ.length ⊕ ℕ → Formula (Fin n ⊕ ℕ))
        (φ : Formula (BarrierVar n ψ.length ⊕ ℕ)) (y : Fin n ⊕ ℕ),
        y ∈ propVars (φ.subst f) → ∃ x ∈ propVars φ, y ∈ propVars (f x) := by
    intro f φ
    induction φ with
    | atom x => intro y hy; exact ⟨x, Finset.mem_singleton_self x, hy⟩
    | falsum => intro y hy; simp at hy
    | and a b iha ihb =>
      intro y hy
      simp only [subst_and, propVars_and, Finset.mem_union] at hy
      rcases hy with ha | hb
      · obtain ⟨x, hx, hyx⟩ := iha y ha; exact ⟨x, Finset.mem_union_left _ hx, hyx⟩
      · obtain ⟨x, hx, hyx⟩ := ihb y hb; exact ⟨x, Finset.mem_union_right _ hx, hyx⟩
    | or a b iha ihb =>
      intro y hy
      simp only [subst_or, propVars_or, Finset.mem_union] at hy
      rcases hy with ha | hb
      · obtain ⟨x, hx, hyx⟩ := iha y ha; exact ⟨x, Finset.mem_union_left _ hx, hyx⟩
      · obtain ⟨x, hx, hyx⟩ := ihb y hb; exact ⟨x, Finset.mem_union_right _ hx, hyx⟩
    | imp a b iha ihb =>
      intro y hy
      simp only [subst_imp, propVars_imp, Finset.mem_union] at hy
      rcases hy with ha | hb
      · obtain ⟨x, hx, hyx⟩ := iha y ha; exact ⟨x, Finset.mem_union_left _ hx, hyx⟩
      · obtain ⟨x, hx, hyx⟩ := ihb y hb; exact ⟨x, Finset.mem_union_right _ hx, hyx⟩
  -- Helper: `p0` and `p1` agree on any formula mentioning only `x_i` and left-of-`u` extensions
  have hAgreeLeft : ∀ (φ : Formula (BarrierVar n ψ.length ⊕ ℕ)),
      (∀ v, Sum.inl v ∈ propVars φ → ∃ i, v = .x i) →
      (∀ k, Sum.inr k ∈ propVars φ → ∃ d ∈ exts, d.idx = k ∧ d.level ≤ n) →
      φ.subst p0 = φ.subst p1 := by
    intro φ
    induction φ with
    | atom w =>
      intro hOrig hExt
      cases w with
      | inl v =>
        obtain ⟨i, rfl⟩ := hOrig v (Finset.mem_singleton_self _)
        rfl
      | inr k =>
        obtain ⟨d, hd, rfl, hle⟩ := hExt k (Finset.mem_singleton_self _)
        simp [p0, p1, barrierProj0, barrierProj1, hIsLeft d hd, hle]
    | falsum => intro _ _; rfl
    | and a b iha ihb =>
      intro hO hE
      simp only [subst_and]
      congr 1
      · exact iha (fun v hv ↦ hO v (Finset.mem_union_left _ hv))
          (fun k hk ↦ hE k (Finset.mem_union_left _ hk))
      · exact ihb (fun v hv ↦ hO v (Finset.mem_union_right _ hv))
          (fun k hk ↦ hE k (Finset.mem_union_right _ hk))
    | or a b iha ihb =>
      intro hO hE
      simp only [subst_or]
      congr 1
      · exact iha (fun v hv ↦ hO v (Finset.mem_union_left _ hv))
          (fun k hk ↦ hE k (Finset.mem_union_left _ hk))
      · exact ihb (fun v hv ↦ hO v (Finset.mem_union_right _ hv))
          (fun k hk ↦ hE k (Finset.mem_union_right _ hk))
    | imp a b iha ihb =>
      intro hO hE
      simp only [subst_imp]
      congr 1
      · exact iha (fun v hv ↦ hO v (Finset.mem_union_left _ hv))
          (fun k hk ↦ hE k (Finset.mem_union_left _ hk))
      · exact ihb (fun v hv ↦ hO v (Finset.mem_union_right _ hv))
          (fun k hk ↦ hE k (Finset.mem_union_right _ hk))
  -- 1. Prove `EFrege.ValidExts pExts`
  have hProjValid : ∀ {ds : List (EFregeAllRed.QExtDef (BarrierVar n ψ.length))},
      EFregeAllRed.ValidQExts Φ ds → (∀ d ∈ ds, d ∈ exts) →
      EFrege.ValidExts (projQExts n ψ.length exts ds) ∧
      (∀ e ∈ projQExts n ψ.length exts ds,
        ∃ d ∈ ds, e.idx = 2 * d.idx ∨ e.idx = 2 * d.idx + 1) ∧
      (∀ d ∈ ds, (∃ e ∈ projQExts n ψ.length exts ds, e.idx = 2 * d.idx) ∧
        (¬ d.level ≤ n → ∃ e ∈ projQExts n ψ.length exts ds, e.idx = 2 * d.idx + 1)) := by
    intro ds hds
    induction hds with
    | nil =>
      intro _
      exact ⟨.nil, fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
    | @cons d ds hds _ hfresh hOrig hExt ih =>
      intro hsub
      obtain ⟨hVds, hIdDs, hCovDs⟩ := ih fun d' hd' ↦ hsub d' (List.mem_cons_of_mem _ hd')
      have hFresh0 : ∀ e ∈ projQExts n ψ.length exts ds, 2 * d.idx ≠ e.idx := by
        intro e he
        obtain ⟨d', hd', hEq | hEq⟩ := hIdDs e he <;>
          · have hne := hfresh d' hd'; omega
      have hFresh1 : ∀ e ∈ projQExts n ψ.length exts ds, 2 * d.idx + 1 ≠ e.idx := by
        intro e he
        obtain ⟨d', hd', hEq | hEq⟩ := hIdDs e he <;>
          · have hne := hfresh d' hd'; omega
      have hClosed0 : ∀ k, Sum.inr k ∈ propVars (d.rhs.subst p0) →
          ∃ e ∈ projQExts n ψ.length exts ds, e.idx = k := by
        intro k hk
        obtain ⟨w, hw, hkw⟩ := hVarsSubst p0 d.rhs (Sum.inr k) hk
        cases w with
        | inl v => cases v <;> simp [p0, barrierProj0] at hkw
        | inr m =>
          simp only [p0, barrierProj0, propVars_atom, Finset.mem_singleton, Sum.inr.injEq] at hkw
          subst hkw
          obtain ⟨d', hd', rfl, -⟩ := hExt m hw
          exact (hCovDs d' hd').1
      have hClosed1 : ∀ k, Sum.inr k ∈ propVars (d.rhs.subst p1) →
          ∃ e ∈ projQExts n ψ.length exts ds, e.idx = k := by
        intro k hk
        obtain ⟨w, hw, hkw⟩ := hVarsSubst p1 d.rhs (Sum.inr k) hk
        cases w with
        | inl v => cases v <;> simp [p1, barrierProj1] at hkw
        | inr m =>
          obtain ⟨d', hd', rfl, -⟩ := hExt m hw
          have hd'Mem : d' ∈ exts := hsub d' (List.mem_cons_of_mem _ hd')
          simp only [p1, barrierProj1, hIsLeft d' hd'Mem] at hkw
          by_cases hle : d'.level ≤ n
          · simp only [hle, decide_true, ↓reduceIte, propVars_atom, Finset.mem_singleton,
              Sum.inr.injEq] at hkw
            subst hkw
            exact (hCovDs d' hd').1
          · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, propVars_atom,
              Finset.mem_singleton, Sum.inr.injEq] at hkw
            subst hkw
            exact (hCovDs d' hd').2 hle
      simp only [projQExts]
      by_cases hle : d.level ≤ n
      · simp only [hle, ↓reduceIte]
        refine ⟨.cons hVds hFresh0 hClosed0, fun e he ↦ ?_, fun d₀ hd₀ ↦ ?_⟩
        · rcases List.mem_cons.1 he with rfl | he'
          · exact ⟨d, List.mem_cons_self, Or.inl rfl⟩
          · obtain ⟨d', hd', hEq⟩ := hIdDs e he'
            exact ⟨d', List.mem_cons_of_mem _ hd', hEq⟩
        · rcases List.mem_cons.1 hd₀ with rfl | hd'
          · exact ⟨⟨_, List.mem_cons_self, rfl⟩, fun h ↦ absurd hle h⟩
          · obtain ⟨⟨e0, he0, he0Eq⟩, h1⟩ := hCovDs d₀ hd'
            exact ⟨⟨e0, List.mem_cons_of_mem _ he0, he0Eq⟩, fun h ↦
              let ⟨e1, he1, heq⟩ := h1 h; ⟨e1, List.mem_cons_of_mem _ he1, heq⟩⟩
      · simp only [hle, ↓reduceIte]
        have hV0 : EFrege.ValidExts (⟨2 * d.idx, d.rhs.subst p0⟩ ::
            projQExts n ψ.length exts ds) := .cons hVds hFresh0 hClosed0
        refine ⟨.cons hV0 (fun e he ↦ by
            rcases List.mem_cons.1 he with rfl | he'
            · simp
            · exact hFresh1 e he')
          (fun k hk ↦
            let ⟨e, he, heq⟩ := hClosed1 k hk; ⟨e, List.mem_cons_of_mem _ he, heq⟩),
          fun e he ↦ ?_, fun d₀ hd₀ ↦ ?_⟩
        · rcases List.mem_cons.1 he with rfl | he1
          · exact ⟨d, List.mem_cons_self, Or.inr rfl⟩
          · rcases List.mem_cons.1 he1 with rfl | he'
            · exact ⟨d, List.mem_cons_self, Or.inl rfl⟩
            · obtain ⟨d', hd', hEq⟩ := hIdDs e he'
              exact ⟨d', List.mem_cons_of_mem _ hd', hEq⟩
        · rcases List.mem_cons.1 hd₀ with rfl | hd'
          · exact ⟨⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩,
              fun _ ↦ ⟨_, List.mem_cons_self, rfl⟩⟩
          · obtain ⟨⟨e0, he0, he0Eq⟩, h1⟩ := hCovDs d₀ hd'
            exact ⟨⟨e0, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he0), he0Eq⟩, fun h ↦
              let ⟨e1, he1, heq⟩ := h1 h
              ⟨e1, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he1), heq⟩⟩
  have hPExtsValid : EFrege.ValidExts pExts := (hProjValid hValid fun _ h ↦ h).1
  -- Helper: projected extension axioms belong to `pExts.map EFrege.ExtDef.formula`
  have hExtMem0 : ∀ d ∈ exts, (d.formula.subst p0) ∈ pExts.map EFrege.ExtDef.formula := by
    intro d hd
    have hrec : ∀ ds, d ∈ ds →
        ⟨2 * d.idx, d.rhs.subst p0⟩ ∈ projQExts n ψ.length exts ds := by
      intro ds hmem
      induction ds with
      | nil => cases hmem
      | cons d' ds ih =>
        simp only [projQExts]
        rcases List.mem_cons.1 hmem with rfl | hmem'
        · split_ifs <;> simp [p0]
        · split_ifs <;> simp [ih hmem']
    exact List.mem_map.2 ⟨⟨2 * d.idx, d.rhs.subst p0⟩, hrec exts hd, rfl⟩
  have hExtMem1 : ∀ d ∈ exts, (d.formula.subst p1) ∈ pExts.map EFrege.ExtDef.formula := by
    intro d hd
    by_cases hle : d.level ≤ n
    · have hEqRhs : d.rhs.subst p0 = d.rhs.subst p1 := by
        apply hAgreeLeft
        · intro v hv
          obtain ⟨_, hlt⟩ := (hValid.closed d hd).1 v hv
          cases v with
          | x i => exact ⟨i, rfl⟩
          | u => rw [barrierQBF_varIndex_u] at hlt; omega
          | y j => rw [barrierQBF_varIndex_y] at hlt; omega
        · intro k hk
          obtain ⟨d', hd', rfl, hle'⟩ := (hValid.closed d hd).2 k hk
          exact ⟨d', hd', rfl, le_trans hle' hle⟩
      have hEqF : d.formula.subst p1 = d.formula.subst p0 := by
        simp [p0, p1, barrierProj0, barrierProj1, hIsLeft d hd, hle, hEqRhs]
      rw [hEqF]
      exact hExtMem0 d hd
    · have hrec : ∀ ds, d ∈ ds →
          ⟨2 * d.idx + 1, d.rhs.subst p1⟩ ∈ projQExts n ψ.length exts ds := by
        intro ds hmem
        induction ds with
        | nil => cases hmem
        | cons d' ds ih =>
          simp only [projQExts]
          rcases List.mem_cons.1 hmem with rfl | hmem'
          · simp [hle, p1]
          · split_ifs <;> simp [ih hmem']
      have hEqF : d.formula.subst p1 =
          (⟨2 * d.idx + 1, d.rhs.subst p1⟩ : EFrege.ExtDef (Fin n)).formula := by
        simp [EFrege.ExtDef.formula_eq_propIff, p1, barrierProj1, hIsLeft d hd, hle]
      rw [hEqF]
      exact List.mem_map.2 ⟨_, hrec exts hd, rfl⟩
  -- 2. Pre-derive `(liftClauseFormula c).subst p0` and `(liftClauseFormula c).subst p1`
  --    for every `c ∈ Φ.matrix` from `Γ_ψ`
  let Γψ := ψ.map liftClauseFormula ++ pExts.map EFrege.ExtDef.formula
  have hMatDeriv : ∀ c ∈ Φ.matrix,
      DerivableInSize Γψ ((liftClauseFormula c).subst p0) (50 * (2 * n + 3) ^ 2) ∧
      DerivableInSize Γψ ((liftClauseFormula c).subst p1) (50 * (2 * n + 3) ^ 2) := by
    intro c hc
    have hsubImps : ∀ (f : BarrierVar n ψ.length ⊕ ℕ → Formula (Fin n ⊕ ℕ)),
        (liftClauseFormula c).subst f =
          imps (c.dedup.map fun l ↦
            (l.negFormula.subst fun x ↦ .atom (Sum.inl x)).subst f) ⊥ := by
      intro f
      rw [liftClauseFormula_eq_subst, Clause.toFormula, subst_imps, subst_imps, List.map_map,
        List.map_map]
      rfl
    have hclW : c.dedup.length ≤ 2 * n + 3 := by
      rcases mem_barrierQBF_matrix_iff.1 hc with rfl | ⟨j, rfl⟩ | ⟨j, l, -, rfl⟩ | rfl
      · calc (barrierCBase n ψ.length).dedup.length
            ≤ (barrierCBase n ψ.length).length := (List.dedup_sublist _).length_le
          _ = 2 := rfl
          _ ≤ 2 * n + 3 := by omega
      · have hsub : (ψ[j.1]'j.2).toFinset ⊆
            (Finset.univ : Finset (Fin n)) ×ˢ ({false, true} : Finset Bool) := by
          intro ⟨i, b⟩ _
          exact Finset.mem_product.2 ⟨Finset.mem_univ _, by cases b <;> simp⟩
        have hlenD : (ψ[j.1]'j.2).dedup.length ≤ 2 * n := by
          calc (ψ[j.1]'j.2).dedup.length = (ψ[j.1]'j.2).toFinset.card :=
                (List.card_toFinset _).symm
            _ ≤ ((Finset.univ : Finset (Fin n)) ×ˢ ({false, true} : Finset Bool)).card :=
                Finset.card_le_card hsub
            _ = n * 2 := by rw [Finset.card_product]; simp
            _ = 2 * n := by ring
        have hlenQ := barrierQ_dedup_length_le n ψ j
        omega
      · calc (barrierP n ψ j l).dedup.length
            ≤ (barrierP n ψ j l).length := (List.dedup_sublist _).length_le
          _ = 3 := rfl
          _ ≤ 2 * n + 3 := by omega
      · calc (barrierFFin n ψ.length).dedup.length
            ≤ (barrierFFin n ψ.length).length := (List.dedup_sublist _).length_le
          _ = 2 := rfl
          _ ≤ 2 * n + 3 := by omega
    rcases mem_barrierQBF_matrix_iff.1 hc with rfl | ⟨j, rfl⟩ | ⟨j, l, -, rfl⟩ | rfl
    · -- `C_base = [(.y k, true), (.u, true)]`
      constructor
      · rw [hsubImps p0]
        refine (deriv_imps_bot_of_false_ant Γψ _ (Or.inr ?_)).mono (by simp; nlinarith)
        exact List.mem_map.2 ⟨(.y ⟨ψ.length, Nat.lt_succ_self _⟩, true),
          List.mem_dedup.2 (mem_barrierCBase_y n ψ.length), rfl⟩
      · rw [hsubImps p1]
        refine (deriv_imps_bot_of_false_ant Γψ _ (Or.inr ?_)).mono (by simp; nlinarith)
        exact List.mem_map.2 ⟨(.u, true), List.mem_dedup.2 (mem_barrierCBase_u n ψ.length), rfl⟩
    · -- `Q_j = (.y j, true) :: D_j`
      constructor
      · rw [hsubImps p0]
        refine (deriv_imps_bot_of_false_ant Γψ _ (Or.inr ?_)).mono (by simp; nlinarith)
        exact List.mem_map.2 ⟨(.y ⟨j.1, Nat.lt_succ_of_lt j.2⟩, true),
          List.mem_dedup.2 (mem_barrierQ_y n ψ j), rfl⟩
      · rw [hsubImps p1]
        set Δ := (barrierQ n ψ j).dedup.map fun l ↦
          (l.negFormula.subst fun x ↦ .atom (Sum.inl x)).subst p1
        have hDjHyp : DerivableInSize (Γψ ++ Δ)
            (imps ((ψ[j.1]'j.2).dedup.map fun l ↦
              l.negFormula.subst fun x ↦ (.atom (Sum.inl x) : Formula (Fin n ⊕ ℕ))) ⊥) 1 := by
          have h1 : DerivableInSize (Γψ ++ Δ) (liftClauseFormula (ψ[j.1]'j.2)) 1 :=
            .hyp (List.mem_append_left _ (List.mem_append_left _
              (List.mem_map_of_mem (List.getElem_mem j.2))))
          rw [liftClauseFormula_eq_subst, Clause.toFormula, subst_imps, List.map_map] at h1
          exact h1
        have hDjW : ((ψ[j.1]'j.2).dedup.map fun l ↦
            l.negFormula.subst fun x ↦ (.atom (Sum.inl x) : Formula (Fin n ⊕ ℕ))).length ≤
              2 * n := by
          have hsub : (ψ[j.1]'j.2).toFinset ⊆
              (Finset.univ : Finset (Fin n)) ×ˢ ({false, true} : Finset Bool) := by
            intro ⟨i, b⟩ _
            exact Finset.mem_product.2 ⟨Finset.mem_univ _, by cases b <;> simp⟩
          calc ((ψ[j.1]'j.2).dedup.map fun l ↦
                l.negFormula.subst fun x ↦ (.atom (Sum.inl x) : Formula (Fin n ⊕ ℕ))).length
              = (ψ[j.1]'j.2).toFinset.card := by simp [List.card_toFinset]
            _ ≤ ((Finset.univ : Finset (Fin n)) ×ˢ ({false, true} : Finset Bool)).card :=
                Finset.card_le_card hsub
            _ = 2 * n := by rw [Finset.card_product]; simp; ring
        have hBot : DerivableInSize (Γψ ++ Δ) ⊥ (1 + 2 * (2 * n)) := by
          have hEl := derivImpsElim hDjHyp (k := 1) fun δ hδ ↦ by
            obtain ⟨l, hlDed, rfl⟩ := List.mem_map.1 hδ
            have hlMem : (.x l.1, l.2) ∈ (barrierQ n ψ j).dedup :=
              List.mem_dedup.2 (List.mem_cons_of_mem _ (List.mem_map_of_mem
                (List.mem_dedup.1 hlDed)))
            have hEqLit :
                (l.negFormula.subst fun x ↦ (.atom (Sum.inl x) : Formula (Fin n ⊕ ℕ))) =
                ((Literal.negFormula (.x l.1, l.2)).subst
                  fun x ↦ .atom (Sum.inl x)).subst p1 := by
              rcases l with ⟨i, pol⟩; cases pol <;> rfl
            rw [hEqLit]
            exact .hyp (List.mem_append_right _ (List.mem_map.2 ⟨(.x l.1, l.2), hlMem, rfl⟩))
          exact hEl.mono (by omega)
        have hΔlen : Δ.length ≤ 2 * n + 3 := by simpa [Δ] using hclW
        exact (derivDeductList hBot).mono (by nlinarith)
    · -- `P_{j, l} = [(.y (j+1), false), (.y j, true), (.x l.1, !l.2)]`
      constructor
      · rw [hsubImps p0]
        refine (deriv_imps_bot_of_false_ant Γψ _ (Or.inr ?_)).mono (by simp; nlinarith)
        exact List.mem_map.2 ⟨(.y ⟨j.1, Nat.lt_succ_of_lt j.2⟩, true),
          List.mem_dedup.2 (mem_barrierP_y n ψ j l), rfl⟩
      · rw [hsubImps p1]
        refine (deriv_imps_bot_of_false_ant Γψ _ (Or.inl ?_)).mono (by simp; nlinarith)
        exact List.mem_map.2 ⟨(.y ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, false),
          List.mem_dedup.2 (mem_barrierP_y_succ n ψ j l), rfl⟩
    · -- `F_fin = [(.y 0, false), (.u, false)]`
      constructor
      · rw [hsubImps p0]
        refine (deriv_imps_bot_of_false_ant Γψ _ (Or.inl ?_)).mono (by simp; nlinarith)
        exact List.mem_map.2 ⟨(.u, false), List.mem_dedup.2 (mem_barrierFFin_u n ψ.length), rfl⟩
      · rw [hsubImps p1]
        refine (deriv_imps_bot_of_false_ant Γψ _ (Or.inl ?_)).mono (by simp; nlinarith)
        exact List.mem_map.2 ⟨(.y ⟨0, Nat.zero_lt_succ _⟩, false),
          List.mem_dedup.2 (mem_barrierFFin_y n ψ.length), rfl⟩
  -- Build upfront Frege proof `Lmat` containing both projections of every matrix clause
  have hBuildMat :
      ∀ cs : List (Clause (BarrierVar n ψ.length)), (∀ c ∈ cs, c ∈ Φ.matrix) →
      ∃ Lmat : List (Formula (Fin n ⊕ ℕ)),
        Frege.IsProof Γψ Lmat ∧
        (∀ c ∈ cs,
          (liftClauseFormula c).subst p0 ∈ Lmat ∧ (liftClauseFormula c).subst p1 ∈ Lmat) ∧
        Lmat.length ≤ 100 * (2 * n + 3) ^ 2 * cs.length := by
    intro cs
    induction cs with
    | nil => intro _; exact ⟨[], .nil, fun _ h ↦ (by cases h), by simp⟩
    | cons c cs ih =>
      intro hsub
      obtain ⟨Lrest, hLrest, hmemR, hlenR⟩ :=
        ih fun c' hc' ↦ hsub c' (List.mem_cons_of_mem _ hc')
      obtain ⟨⟨L0, hL0, hm0, hl0⟩, ⟨L1, hL1, hm1, hl1⟩⟩ :=
        hMatDeriv c (hsub c List.mem_cons_self)
      refine ⟨L0 ++ (L1 ++ Lrest), (hLrest.append hL1).append hL0, fun c' hc' ↦ ?_, ?_⟩
      · rcases List.mem_cons.1 hc' with rfl | hc''
        · exact ⟨List.mem_append_left _ hm0,
            List.mem_append_right _ (List.mem_append_left _ hm1)⟩
        · exact ⟨List.mem_append_right _ (List.mem_append_right _ (hmemR c' hc'').1),
            List.mem_append_right _ (List.mem_append_right _ (hmemR c' hc'').2)⟩
      · simp only [List.length_append, List.length_cons]
        nlinarith
  obtain ⟨Lmat, hLmat, hMatMem, hLmatLen⟩ := hBuildMat Φ.matrix fun _ h ↦ h
  -- 3. Replay every line of `L` in `EFregeAllRed` into BOTH `φ.subst p0` and `φ.subst p1`
  --    with at most `2` new lines per step (`∀red` costs 0 new lines!)
  have hReplay : ∀ L', EFregeAllRed.IsProof Φ exts L' →
      ∃ M : List (Formula (Fin n ⊕ ℕ)),
        Frege.IsProof Γψ (M ++ Lmat) ∧
        (∀ φ ∈ L', φ.subst p0 ∈ M ++ Lmat ∧ φ.subst p1 ∈ M ++ Lmat) ∧
        M.length ≤ 2 * L'.length := by
    intro L' hL'
    induction hL' with
    | nil => exact ⟨[], hLmat, fun _ h ↦ (by cases h), by simp⟩
    | mat _ hc ih =>
      obtain ⟨M, hM, hmem, hlen⟩ := ih
      refine ⟨M, hM, fun φ hφ ↦ ?_, by simp; omega⟩
      rcases List.mem_cons.1 hφ with rfl | hφ'
      · exact ⟨List.mem_append_right _ (hMatMem _ hc).1,
          List.mem_append_right _ (hMatMem _ hc).2⟩
      · exact hmem φ hφ'
    | @ext _ d _ hd ih =>
      obtain ⟨M, hM, hmem, hlen⟩ := ih
      have h0 : (d.formula.subst p0) ∈ Γψ := List.mem_append_right _ (hExtMem0 _ hd)
      have h1 : (d.formula.subst p1) ∈ Γψ := List.mem_append_right _ (hExtMem1 _ hd)
      refine ⟨(d.formula.subst p1) :: (d.formula.subst p0) :: M, (hM.hyp h0).hyp h1,
        fun φ hφ ↦ ?_, by simp; omega⟩
      rcases List.mem_cons.1 hφ with rfl | hφ'
      · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
      · exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem φ hφ').1),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem φ hφ').2)⟩
    | @ax _ ψ₀ _ hax ih =>
      obtain ⟨M, hM, hmem, hlen⟩ := ih
      refine ⟨(ψ₀.subst p1) :: (ψ₀.subst p0) :: M,
        (hM.ax (isAxiom_subst hax p0)).ax (isAxiom_subst hax p1),
        fun φ hφ ↦ ?_, by simp; omega⟩
      rcases List.mem_cons.1 hφ with rfl | hφ'
      · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
      · exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem φ hφ').1),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem φ hφ').2)⟩
    | @mp _ φ₁ ψ₀ _ h1 h2 ih =>
      obtain ⟨M, hM, hmem, hlen⟩ := ih
      have hM0 : Frege.IsProof Γψ (ψ₀.subst p0 :: (M ++ Lmat)) :=
        hM.mp (hmem φ₁ h1).1 (by simpa [subst_imp] using (hmem (.imp φ₁ ψ₀) h2).1)
      have hM1 : Frege.IsProof Γψ (ψ₀.subst p1 :: ψ₀.subst p0 :: (M ++ Lmat)) :=
        hM0.mp (List.mem_cons_of_mem _ (hmem φ₁ h1).2)
          (List.mem_cons_of_mem _ (by simpa [subst_imp] using (hmem (.imp φ₁ ψ₀) h2).2))
      refine ⟨(ψ₀.subst p1) :: (ψ₀.subst p0) :: M, hM1, fun φ hφ ↦ ?_, by simp; omega⟩
      rcases List.mem_cons.1 hφ with rfl | hφ'
      · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
      · exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem φ hφ').1),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem φ hφ').2)⟩
    | @allRed _ ψ₀ w b _ hψ hside ih =>
      obtain ⟨M, hM, hmem, hlen⟩ := ih
      have hwu : w = .u := barrierQBF_isUniversal_iff.1 hside.1
      subst hwu
      have hSubstProj : ∀ (f : BarrierVar n ψ.length ⊕ ℕ → Formula (Fin n ⊕ ℕ)),
          (f = p0 ∨ f = p1) →
          (substVar (.inl .u) (if b then ⊤ else ⊥) ψ₀).subst f =
            if b then ψ₀.subst p1 else ψ₀.subst p0 := by
        intro f hf
        have hrec : ∀ χ : Formula (BarrierVar n ψ.length ⊕ ℕ),
            (∀ v, Sum.inl v ∈ propVars χ → Φ.varIndex v ≤ n) →
            (∀ k, Sum.inr k ∈ propVars χ → ∃ d ∈ exts, d.idx = k ∧ d.level ≤ n) →
            (substVar (.inl .u) (if b then ⊤ else ⊥) χ).subst f =
              if b then χ.subst p1 else χ.subst p0 := by
          intro χ
          induction χ with
          | atom z =>
            intro hO hE
            cases z with
            | inl v =>
              cases v with
              | x i =>
                rcases hf with rfl | rfl <;> cases b <;>
                  simp [p0, p1, barrierProj0, barrierProj1]
              | u =>
                cases b <;> simp [p0, p1, barrierProj0, barrierProj1] <;> rfl
              | y j =>
                have hle := hO (.y j) (Finset.mem_singleton_self _)
                rw [barrierQBF_varIndex_y] at hle; omega
            | inr k =>
              obtain ⟨d, hd, rfl, hle⟩ := hE k (Finset.mem_singleton_self _)
              rcases hf with rfl | rfl <;> cases b <;>
                simp [p0, p1, barrierProj0, barrierProj1, hIsLeft d hd, hle]
          | falsum => intro _ _; cases b <;> rfl
          | and a c iha ihc =>
            intro hO hE
            have ha := iha (fun v hv ↦ hO v (Finset.mem_union_left _ hv))
              (fun k hk ↦ hE k (Finset.mem_union_left _ hk))
            have hc := ihc (fun v hv ↦ hO v (Finset.mem_union_right _ hv))
              (fun k hk ↦ hE k (Finset.mem_union_right _ hk))
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, substVar_and, subst_and] at ha hc ⊢
              exact congrArg₂ Proposition.and ha hc
            · simp only [↓reduceIte, substVar_and, subst_and] at ha hc ⊢
              exact congrArg₂ Proposition.and ha hc
          | or a c iha ihc =>
            intro hO hE
            have ha := iha (fun v hv ↦ hO v (Finset.mem_union_left _ hv))
              (fun k hk ↦ hE k (Finset.mem_union_left _ hk))
            have hc := ihc (fun v hv ↦ hO v (Finset.mem_union_right _ hv))
              (fun k hk ↦ hE k (Finset.mem_union_right _ hk))
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, substVar_or, subst_or] at ha hc ⊢
              exact congrArg₂ Proposition.or ha hc
            · simp only [↓reduceIte, substVar_or, subst_or] at ha hc ⊢
              exact congrArg₂ Proposition.or ha hc
          | imp a c iha ihc =>
            intro hO hE
            have ha := iha (fun v hv ↦ hO v (Finset.mem_union_left _ hv))
              (fun k hk ↦ hE k (Finset.mem_union_left _ hk))
            have hc := ihc (fun v hv ↦ hO v (Finset.mem_union_right _ hv))
              (fun k hk ↦ hE k (Finset.mem_union_right _ hk))
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, substVar_imp, subst_imp] at ha hc ⊢
              exact congrArg₂ Proposition.imp ha hc
            · simp only [↓reduceIte, substVar_imp, subst_imp] at ha hc ⊢
              exact congrArg₂ Proposition.imp ha hc
        exact hrec ψ₀ (fun v hv ↦ by
            have := (hside.2.1 v hv).2; rwa [barrierQBF_varIndex_u] at this)
          (fun k hk ↦ by
            obtain ⟨d, hd, rfl, hle⟩ := hside.2.2 k hk
            rw [barrierQBF_varIndex_u] at hle; exact ⟨d, hd, rfl, hle⟩)
      refine ⟨M, hM, fun φ hφ ↦ ?_, by simp; omega⟩
      rcases List.mem_cons.1 hφ with rfl | hφ'
      · rw [hSubstProj p0 (Or.inl rfl), hSubstProj p1 (Or.inr rfl)]
        cases b
        · exact ⟨(hmem ψ₀ hψ).1, (hmem ψ₀ hψ).1⟩
        · exact ⟨(hmem ψ₀ hψ).2, (hmem ψ₀ hψ).2⟩
      · exact hmem φ hφ'
  obtain ⟨M, hM, hMmem, hMlen⟩ := hReplay L hProof
  have hBotIn : (⊥ : Formula (Fin n ⊕ ℕ)) ∈ M ++ Lmat := (hMmem ⊥ hBot).1
  have hMatLen : Φ.matrix.length ≤ 7 * cnfSize ψ := by
    have h1 : cnfSize Φ.matrix ≤ 7 * cnfSize ψ := cnfSize_barrierQBF_le
    have h2 := length_lt_cnfSize Φ.matrix
    omega
  refine ⟨pExts, M ++ Lmat, hPExtsValid, hM, hBotIn, ?_⟩
  have hpeLen : pExts.length ≤ 2 * exts.length := projQExts_length_le _ _ _ _
  simp only [List.length_append]
  have hLmatBound : Lmat.length ≤ 700 * (2 * n + 3) ^ 2 * cnfSize ψ := by
    calc Lmat.length ≤ 100 * (2 * n + 3) ^ 2 * Φ.matrix.length := hLmatLen
      _ ≤ 100 * (2 * n + 3) ^ 2 * (7 * cnfSize ψ) := Nat.mul_le_mul_left _ hMatLen
      _ = 700 * (2 * n + 3) ^ 2 * cnfSize ψ := by ring
  omega

/-- Polynomial-size simulation of `MRes-T` by `eFrege+∀red` (Section 5.3, Theorem 9). -/
@[expose] def EFregeAllRedPolySimulatesMResT : Prop :=
  ∃ c k : ℕ, ∀ (n : ℕ) (Φ : PCNF (Fin n)), Φ.WellFormed →
    ∀ (lines : List (MResRLine (Fin n) (tGraphRepr (Fin n)))),
      MResTRefutation Φ lines →
      EFregeAllRed.RefutableInSize Φ
        (c * (n + cnfSize Φ.matrix + lines.length) ^ k)

/-- Polynomial-size simulation of `MRes-R` by `eFrege+∀red` (Section 5.3, Theorem 10). -/
@[expose] def EFregeAllRedPolySimulatesMResR : Prop :=
  ∀ (R : ∀ n, StrategyRepr.{0, 0} (Fin n)),
    ∃ c k : ℕ, ∀ (n : ℕ) (Φ : PCNF (Fin n)), Φ.WellFormed →
      ∀ (lines : List (MResRLine (Fin n) (R n))),
        MResRRefutation Φ (R n) lines →
        EFregeAllRed.RefutableInSize Φ
          (c * (n + cnfSize Φ.matrix + lines.length) ^ k)

end ExpansionProjection

end Papers.arxiv_2112_11044
