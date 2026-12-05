module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mantovani, Alberto Momigliano,
   "Towards Substructural Property-Based Testing", arXiv:2108.01610,
   https://arxiv.org/abs/2108.01610. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01610.Imp

import Mathlib.Data.Int.Basic
import Mathlib.Logic.Relation

/-!
# IMP Mutation Analysis Properties

This module formalizes the mathematical mutation-analysis claims from Section 3.2 and
Appendix A (`main.tex`, lines 1441–1576, 1667–1677) of
*Towards Substructural Property-Based Testing* (`arXiv:2108.01610`).

## Main definitions

- `Papers.arxiv_2108_01610.EvalM3`, `Papers.arxiv_2108_01610.BigStepM3`,
  `Papers.arxiv_2108_01610.SmallStepM3`, `Papers.arxiv_2108_01610.SmallStepStarM3`:
  mutation **M3** substituting `-` for `*` in arithmetic evaluation (`main.tex:1444–1447, 1670`).
- `Papers.arxiv_2108_01610.BigStepM7`: mutation **M7** deleting the `while`-false rule in
  big-step execution (`main.tex:1525, 1674`).
- `Papers.arxiv_2108_01610.ExprHasTypeM8`, `Papers.arxiv_2108_01610.CmdHasTypeM8`,
  `Papers.arxiv_2108_01610.ExprHasTypeM9`, `Papers.arxiv_2108_01610.CmdHasTypeM9`:
  typing mutations **M8** (wrong output type for `+`, `main.tex:1675`) and **M9** (wrong input
  type for `∨`, `main.tex:1676`).

## Main results

- `Papers.arxiv_2108_01610.m3_srv`, `Papers.arxiv_2108_01610.m3_dtx`,
  `Papers.arxiv_2108_01610.m3_srx`, `Papers.arxiv_2108_01610.m3_pr`, and
  `Papers.arxiv_2108_01610.m3_eq`: proves the paper's claim (`main.tex:1444–1447`) that
  type-preserving operation swap **M3** preserves all five meta-theoretic properties.
- `Papers.arxiv_2108_01610.m3_mbt_killed`: proves model-based testing kills **M3** in both
  directions (`C → L` and `L → C`) on `w := 0 * 1` (`main.tex:1488–1493`).
- `Papers.arxiv_2108_01610.m7_l_to_c` and `Papers.arxiv_2108_01610.m7_c_to_l_killed`:
  proves **M7** preserves `L → C` (and hence `dtx`, `srx`, `eq`) while failing `C → L` on
  `while (y == y ∧ y == w) do y := true` (`main.tex:1520–1526`).
- `Papers.arxiv_2108_01610.m8_type_c_to_l_killed` and
  `Papers.arxiv_2108_01610.m9_type_c_to_l_killed`: proves model-based typing tests kill **M8**
  on `w := 0 + 0` (`main.tex:1547`) and **M9** on `y := true ∨ true` (`main.tex:1562`).
-/

public section

namespace Papers.arxiv_2108_01610

universe u

/-- Mutation **M3** (`main.tex:1444–1447, 1670`): expression evaluation with `-` substituted
for `*` in multiplication. -/
inductive EvalM3 {Var : Type u} [DecidableEq Var] (σ : State Var) :
    Expr Var → Val → Prop where
  /-- Variable lookup. -/
  | var {x v} : σ.lookup x = some v → EvalM3 σ (.var x) v
  /-- Integer literal. -/
  | intLit (i : ℤ) : EvalM3 σ (.intLit i) (.vi i)
  /-- Boolean literal. -/
  | boolLit (b : Bool) : EvalM3 σ (.boolLit b) (.vb b)
  /-- Addition. -/
  | add {e₁ e₂ n₁ n₂} :
      EvalM3 σ e₁ (.vi n₁) → EvalM3 σ e₂ (.vi n₂) → EvalM3 σ (.add e₁ e₂) (.vi (n₁ + n₂))
  /-- Subtraction. -/
  | sub {e₁ e₂ n₁ n₂} :
      EvalM3 σ e₁ (.vi n₁) → EvalM3 σ e₂ (.vi n₂) → EvalM3 σ (.sub e₁ e₂) (.vi (n₁ - n₂))
  /-- Mutated multiplication: computes `n₁ - n₂` instead of `n₁ * n₂` (`main.tex:1670`). -/
  | mul {e₁ e₂ n₁ n₂} :
      EvalM3 σ e₁ (.vi n₁) → EvalM3 σ e₂ (.vi n₂) → EvalM3 σ (.mul e₁ e₂) (.vi (n₁ - n₂))
  /-- Conjunction. -/
  | and {e₁ e₂ b₁ b₂} :
      EvalM3 σ e₁ (.vb b₁) → EvalM3 σ e₂ (.vb b₂) → EvalM3 σ (.and e₁ e₂) (.vb (b₁ && b₂))
  /-- Disjunction. -/
  | or {e₁ e₂ b₁ b₂} :
      EvalM3 σ e₁ (.vb b₁) → EvalM3 σ e₂ (.vb b₂) → EvalM3 σ (.or e₁ e₂) (.vb (b₁ || b₂))
  /-- Negation. -/
  | not {e b} : EvalM3 σ e (.vb b) → EvalM3 σ (.not e) (.vb (!b))
  /-- Equality. -/
  | eq {e₁ e₂ v₁ v₂} :
      EvalM3 σ e₁ v₁ → EvalM3 σ e₂ v₂ → EvalM3 σ (.eq e₁ e₂) (.vb (decide (v₁ = v₂)))

/-- Big-step command execution under mutation **M3**. -/
inductive BigStepM3 {Var : Type u} [DecidableEq Var] :
    Cmd Var → State Var → State Var → Prop where
  /-- `skip`. -/
  | skip {σ} : BigStepM3 .skip σ σ
  /-- Sequence. -/
  | seq {c₁ c₂ σ σ' σ''} :
      BigStepM3 c₁ σ σ' → BigStepM3 c₂ σ' σ'' → BigStepM3 (.seq c₁ c₂) σ σ''
  /-- Conditional (true). -/
  | iteTrue {e c₁ c₂ σ σ'} :
      EvalM3 σ e (.vb true) → BigStepM3 c₁ σ σ' → BigStepM3 (.ite e c₁ c₂) σ σ'
  /-- Conditional (false). -/
  | iteFalse {e c₁ c₂ σ σ'} :
      EvalM3 σ e (.vb false) → BigStepM3 c₂ σ σ' → BigStepM3 (.ite e c₁ c₂) σ σ'
  /-- Loop (true). -/
  | whileTrue {e c σ σ' σ''} :
      EvalM3 σ e (.vb true) → BigStepM3 c σ σ' → BigStepM3 (.whileDo e c) σ' σ'' →
      BigStepM3 (.whileDo e c) σ σ''
  /-- Loop (false). -/
  | whileFalse {e c σ} :
      EvalM3 σ e (.vb false) → BigStepM3 (.whileDo e c) σ σ
  /-- Assignment. -/
  | assign {x e σ v} :
      x ∈ σ → EvalM3 σ e v → BigStepM3 (.assign x e) σ (σ.insert x v)

/-- Small-step command execution under mutation **M3**. -/
inductive SmallStepM3 {Var : Type u} [DecidableEq Var] :
    Cmd Var → State Var → Cmd Var → State Var → Prop where
  /-- Sequence step. -/
  | seqStep {c₁ c₁' c₂ σ σ'} :
      SmallStepM3 c₁ σ c₁' σ' → SmallStepM3 (.seq c₁ c₂) σ (.seq c₁' c₂) σ'
  /-- Sequence `skip`. -/
  | seqSkip {c₂ σ} : SmallStepM3 (.seq .skip c₂) σ c₂ σ
  /-- Conditional (true). -/
  | iteTrue {e c₁ c₂ σ} :
      EvalM3 σ e (.vb true) → SmallStepM3 (.ite e c₁ c₂) σ c₁ σ
  /-- Conditional (false). -/
  | iteFalse {e c₁ c₂ σ} :
      EvalM3 σ e (.vb false) → SmallStepM3 (.ite e c₁ c₂) σ c₂ σ
  /-- Loop (true). -/
  | whileTrue {e c σ} :
      EvalM3 σ e (.vb true) → SmallStepM3 (.whileDo e c) σ (.seq c (.whileDo e c)) σ
  /-- Loop (false). -/
  | whileFalse {e c σ} :
      EvalM3 σ e (.vb false) → SmallStepM3 (.whileDo e c) σ .skip σ
  /-- Assignment. -/
  | assign {x e σ v} :
      x ∈ σ → EvalM3 σ e v → SmallStepM3 (.assign x e) σ .skip (σ.insert x v)

/-- Kleene closure of `SmallStepM3`. -/
def SmallStepStarM3 {Var : Type u} [DecidableEq Var]
    (c : Cmd Var) (σ : State Var) (c' : Cmd Var) (σ' : State Var) : Prop :=
  Relation.ReflTransGen (fun p q : Cmd Var × State Var => SmallStepM3 p.1 p.2 q.1 q.2)
    (c, σ) (c', σ')

/-- Reflexivity of `SmallStepStarM3`. -/
theorem SmallStepStarM3.refl {Var : Type u} [DecidableEq Var] {c : Cmd Var} {σ : State Var} :
    SmallStepStarM3 c σ c σ :=
  Relation.ReflTransGen.refl

/-- Appending a single mutated small step to `SmallStepStarM3`. -/
theorem SmallStepStarM3.tail {Var : Type u} [DecidableEq Var]
    {c c₁ c₂ : Cmd Var} {σ σ₁ σ₂ : State Var}
    (h : SmallStepStarM3 c σ c₁ σ₁) (hs : SmallStepM3 c₁ σ₁ c₂ σ₂) :
    SmallStepStarM3 c σ c₂ σ₂ :=
  Relation.ReflTransGen.tail h hs

private theorem smallStepStarM3_seq {Var : Type u} [DecidableEq Var]
    {c₁ c₁' c₂ : Cmd Var} {σ σ' : State Var}
    (h : SmallStepStarM3 c₁ σ c₁' σ') :
    SmallStepStarM3 (.seq c₁ c₂) σ (.seq c₁' c₂) σ' := by
  unfold SmallStepStarM3 at h ⊢
  generalize hp : (c₁, σ) = p at h
  generalize hq : (c₁', σ') = q at h
  induction h generalizing c₁ σ c₁' σ' with
  | refl =>
    subst hp
    rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
    exact Relation.ReflTransGen.refl
  | @tail b d _ hstep ih =>
    subst hp
    rcases b with ⟨cb, σb⟩
    rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
    exact Relation.ReflTransGen.tail (ih rfl rfl) (.seqStep hstep)

/-- Mutated big-step derivations compile to mutated small-step traces. -/
theorem bigStepM3_to_smallStepStarM3 {Var : Type u} [DecidableEq Var]
    {c : Cmd Var} {σ σ' : State Var} (h : BigStepM3 c σ σ') :
    SmallStepStarM3 c σ .skip σ' := by
  induction h with
  | skip => exact SmallStepStarM3.refl
  | seq _ _ ih₁ ih₂ =>
    exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.tail (smallStepStarM3_seq ih₁) .seqSkip) ih₂
  | iteTrue he _ ih =>
    exact Relation.ReflTransGen.head (.iteTrue he) ih
  | iteFalse he _ ih =>
    exact Relation.ReflTransGen.head (.iteFalse he) ih
  | whileTrue he _ _ ih₁ ih₂ =>
    exact Relation.ReflTransGen.head (.whileTrue he)
      (Relation.ReflTransGen.trans
        (Relation.ReflTransGen.tail (smallStepStarM3_seq ih₁) .seqSkip) ih₂)
  | whileFalse he =>
    exact Relation.ReflTransGen.single (.whileFalse he)
  | assign hx he =>
    exact Relation.ReflTransGen.single (.assign hx he)

/-- Syntactic rewrite replacing `mul` by `sub`, reducing **M3** semantics to standard IMP. -/
def rewriteM3Expr {Var : Type u} : Expr Var → Expr Var
  | .var x => .var x
  | .intLit i => .intLit i
  | .boolLit b => .boolLit b
  | .add e₁ e₂ => .add (rewriteM3Expr e₁) (rewriteM3Expr e₂)
  | .sub e₁ e₂ => .sub (rewriteM3Expr e₁) (rewriteM3Expr e₂)
  | .mul e₁ e₂ => .sub (rewriteM3Expr e₁) (rewriteM3Expr e₂)
  | .and e₁ e₂ => .and (rewriteM3Expr e₁) (rewriteM3Expr e₂)
  | .or e₁ e₂ => .or (rewriteM3Expr e₁) (rewriteM3Expr e₂)
  | .not e => .not (rewriteM3Expr e)
  | .eq e₁ e₂ => .eq (rewriteM3Expr e₁) (rewriteM3Expr e₂)

/-- Command-level lift of `rewriteM3Expr`. -/
def rewriteM3Cmd {Var : Type u} : Cmd Var → Cmd Var
  | .skip => .skip
  | .seq c₁ c₂ => .seq (rewriteM3Cmd c₁) (rewriteM3Cmd c₂)
  | .ite e c₁ c₂ => .ite (rewriteM3Expr e) (rewriteM3Cmd c₁) (rewriteM3Cmd c₂)
  | .whileDo e c => .whileDo (rewriteM3Expr e) (rewriteM3Cmd c)
  | .assign x e => .assign x (rewriteM3Expr e)

private theorem exprHasType_rewriteM3 {Var : Type u} [DecidableEq Var]
    {Γ : TyEnv Var} {e : Expr Var} {τ : Ty} (h : ExprHasType Γ e τ) :
    ExprHasType Γ (rewriteM3Expr e) τ := by
  induction h with
  | var hl => exact .var hl
  | intLit i => exact .intLit i
  | boolLit b => exact .boolLit b
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
  | sub _ _ ih₁ ih₂ => exact .sub ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact .sub ih₁ ih₂
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | not _ ih => exact .not ih
  | eq _ _ ih₁ ih₂ => exact .eq ih₁ ih₂

private theorem cmdHasType_rewriteM3 {Var : Type u} [DecidableEq Var]
    {Γ : TyEnv Var} {c : Cmd Var} (h : CmdHasType Γ c) :
    CmdHasType Γ (rewriteM3Cmd c) := by
  induction h with
  | skip => exact .skip
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | ite he _ _ ih₁ ih₂ => exact .ite (exprHasType_rewriteM3 he) ih₁ ih₂
  | whileDo he _ ih => exact .whileDo (exprHasType_rewriteM3 he) ih
  | assign hl he => exact .assign hl (exprHasType_rewriteM3 he)

private theorem evalM3_iff_eval_rewrite {Var : Type u} [DecidableEq Var]
    {σ : State Var} {e : Expr Var} {v : Val} :
    EvalM3 σ e v ↔ Eval σ (rewriteM3Expr e) v := by
  constructor
  · intro h
    induction h with
    | var hl => exact .var hl
    | intLit i => exact .intLit i
    | boolLit b => exact .boolLit b
    | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
    | sub _ _ ih₁ ih₂ => exact .sub ih₁ ih₂
    | mul _ _ ih₁ ih₂ => exact .sub ih₁ ih₂
    | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
    | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
    | not _ ih => exact .not ih
    | eq _ _ ih₁ ih₂ => exact .eq ih₁ ih₂
  · intro h
    induction e generalizing v with
    | var x => cases h with | var hl => exact .var hl
    | intLit i => cases h; exact .intLit i
    | boolLit b => cases h; exact .boolLit b
    | add e₁ e₂ ih₁ ih₂ => cases h with | add h₁ h₂ => exact .add (ih₁ h₁) (ih₂ h₂)
    | sub e₁ e₂ ih₁ ih₂ => cases h with | sub h₁ h₂ => exact .sub (ih₁ h₁) (ih₂ h₂)
    | mul e₁ e₂ ih₁ ih₂ => cases h with | sub h₁ h₂ => exact .mul (ih₁ h₁) (ih₂ h₂)
    | and e₁ e₂ ih₁ ih₂ => cases h with | and h₁ h₂ => exact .and (ih₁ h₁) (ih₂ h₂)
    | or e₁ e₂ ih₁ ih₂ => cases h with | or h₁ h₂ => exact .or (ih₁ h₁) (ih₂ h₂)
    | not e ih => cases h with | not h₁ => exact .not (ih h₁)
    | eq e₁ e₂ ih₁ ih₂ => cases h with | eq h₁ h₂ => exact .eq (ih₁ h₁) (ih₂ h₂)

private theorem bigStepM3_to_bigStep_rewrite {Var : Type u} [DecidableEq Var]
    {c : Cmd Var} {σ σ' : State Var} (h : BigStepM3 c σ σ') :
    BigStep (rewriteM3Cmd c) σ σ' := by
  induction h with
  | skip => exact .skip
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | iteTrue he _ ih => exact .iteTrue (evalM3_iff_eval_rewrite.mp he) ih
  | iteFalse he _ ih => exact .iteFalse (evalM3_iff_eval_rewrite.mp he) ih
  | whileTrue he _ _ ih₁ ih₂ => exact .whileTrue (evalM3_iff_eval_rewrite.mp he) ih₁ ih₂
  | whileFalse he => exact .whileFalse (evalM3_iff_eval_rewrite.mp he)
  | assign hx he => exact .assign hx (evalM3_iff_eval_rewrite.mp he)

private theorem smallStepM3_to_smallStep_rewrite {Var : Type u} [DecidableEq Var]
    {c c' : Cmd Var} {σ σ' : State Var} (h : SmallStepM3 c σ c' σ') :
    SmallStep (rewriteM3Cmd c) σ (rewriteM3Cmd c') σ' := by
  induction h with
  | seqStep _ ih => exact .seqStep ih
  | seqSkip => exact .seqSkip
  | iteTrue he => exact .iteTrue (evalM3_iff_eval_rewrite.mp he)
  | iteFalse he => exact .iteFalse (evalM3_iff_eval_rewrite.mp he)
  | whileTrue he => exact .whileTrue (evalM3_iff_eval_rewrite.mp he)
  | whileFalse he => exact .whileFalse (evalM3_iff_eval_rewrite.mp he)
  | assign hx he => exact .assign hx (evalM3_iff_eval_rewrite.mp he)

private theorem smallStepStarM3_to_smallStepStar_rewrite {Var : Type u} [DecidableEq Var]
    {c c' : Cmd Var} {σ σ' : State Var} (h : SmallStepStarM3 c σ c' σ') :
    SmallStepStar (rewriteM3Cmd c) σ (rewriteM3Cmd c') σ' := by
  unfold SmallStepStarM3 at h
  generalize hp : (c, σ) = p at h
  generalize hq : (c', σ') = q at h
  induction h generalizing c σ c' σ' with
  | refl =>
    subst hp
    rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
    exact SmallStepStar.refl
  | @tail b d _ hstep ih =>
    subst hp
    rcases b with ⟨cb, σb⟩
    rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
    exact SmallStepStar.tail (ih rfl rfl) (smallStepM3_to_smallStep_rewrite hstep)

/-- Mutation **M3** preserves **srv** (`main.tex:1444–1447`). -/
theorem m3_srv {Var : Type u} [DecidableEq Var]
    {Γ : TyEnv Var} {σ : State Var} {m : Expr Var} {τ : Ty} {v : Val}
    (ht : ExprHasType Γ m τ) (he : EvalM3 σ m v) (hσ : StateHasType Γ σ) :
    ValHasType v τ :=
  subject_reduction_eval (exprHasType_rewriteM3 ht) (evalM3_iff_eval_rewrite.mp he) hσ

/-- Mutation **M3** preserves **dtx** (`main.tex:1444–1447`). -/
theorem m3_dtx {Var : Type u} [DecidableEq Var]
    {c : Cmd Var} {σ σ₁ σ₂ : State Var}
    (h₁ : BigStepM3 c σ σ₁) (h₂ : BigStepM3 c σ σ₂) : StateEquiv σ₁ σ₂ :=
  bigStep_det (bigStepM3_to_bigStep_rewrite h₁) (bigStepM3_to_bigStep_rewrite h₂)

/-- Mutation **M3** preserves **srx** (`main.tex:1444–1447`). -/
theorem m3_srx {Var : Type u} [DecidableEq Var]
    {Γ : TyEnv Var} {c : Cmd Var} {σ σ' : State Var}
    (hc : CmdHasType Γ c) (hσ : StateHasType Γ σ) (he : BigStepM3 c σ σ') :
    StateHasType Γ σ' :=
  state_preservation_bigStep (cmdHasType_rewriteM3 hc) hσ (bigStepM3_to_bigStep_rewrite he)

/-- Mutation **M3** preserves **pr** (`main.tex:1444–1447`). -/
theorem m3_pr {Var : Type u} [DecidableEq Var]
    {Γ : TyEnv Var} {c : Cmd Var} {σ : State Var}
    (hc : CmdHasType Γ c) (hσ : StateHasType Γ σ) :
    c = .skip ∨ ∃ c' σ', SmallStepM3 c σ c' σ' := by
  induction hc with
  | skip => exact Or.inl rfl
  | @seq c₁ c₂ _ _ ih₁ _ =>
    right
    rcases ih₁ with rfl | ⟨c₁', σ', hs⟩
    · exact ⟨c₂, σ, .seqSkip⟩
    · exact ⟨.seq c₁' c₂, σ', .seqStep hs⟩
  | @ite e c₁ c₂ hte _ _ _ _ =>
    right
    rcases expr_progress (exprHasType_rewriteM3 hte) hσ with ⟨v, he, hvt⟩
    cases hvt with
    | vb b =>
      cases b with
      | true => exact ⟨c₁, σ, .iteTrue (evalM3_iff_eval_rewrite.mpr he)⟩
      | false => exact ⟨c₂, σ, .iteFalse (evalM3_iff_eval_rewrite.mpr he)⟩
  | @whileDo e c hte _ _ =>
    right
    rcases expr_progress (exprHasType_rewriteM3 hte) hσ with ⟨v, he, hvt⟩
    cases hvt with
    | vb b =>
      cases b with
      | true => exact ⟨.seq c (.whileDo e c), σ, .whileTrue (evalM3_iff_eval_rewrite.mpr he)⟩
      | false => exact ⟨.skip, σ, .whileFalse (evalM3_iff_eval_rewrite.mpr he)⟩
  | @assign x e τ hΓx hte =>
    right
    rcases hσ.lookup hΓx with ⟨v₀, hv₀, _⟩
    have hxmem : x ∈ σ := Finmap.lookup_isSome.mp (by rw [hv₀]; rfl)
    rcases expr_progress (exprHasType_rewriteM3 hte) hσ with ⟨v, he, _⟩
    exact ⟨.skip, σ.insert x v, .assign hxmem (evalM3_iff_eval_rewrite.mpr he)⟩

/-- Mutation **M3** preserves **eq** (`main.tex:1444–1447`). -/
theorem m3_eq {Var : Type u} [DecidableEq Var]
    {c : Cmd Var} {σ σ₁ σ₂ : State Var}
    (hb : BigStepM3 c σ σ₁) (hs : SmallStepStarM3 c σ .skip σ₂) :
    StateEquiv σ₁ σ₂ :=
  bigStep_smallStep_eq (bigStepM3_to_bigStep_rewrite hb)
    (smallStepStarM3_to_smallStepStar_rewrite hs)

/-- Model-based testing kills **M3** in both directions (`C → L` and `L → C`) on the paper's
exact counterexample `w := 0 * 1` (`main.tex:1488–1493`). -/
theorem m3_mbt_killed :
    let c : Cmd ℕ := .assign 0 (.mul (.intLit 0) (.intLit 1))
    let σ : State ℕ := Finmap.singleton 0 (.vi 0)
    let σC : State ℕ := σ.insert 0 (.vi 0)
    let σL : State ℕ := σ.insert 0 (.vi (-1))
    (BigStep c σ σC ∧ ¬ BigStepM3 c σ σC) ∧ (BigStepM3 c σ σL ∧ ¬ BigStep c σ σL) := by
  dsimp only
  have hmem : (0 : ℕ) ∈ (Finmap.singleton 0 (Val.vi 0) : State ℕ) := by simp
  have hBigC :
      BigStep (.assign (0 : ℕ) (.mul (.intLit 0) (.intLit 1)))
        (Finmap.singleton 0 (.vi 0) : State ℕ)
        ((Finmap.singleton 0 (.vi 0) : State ℕ).insert 0 (.vi 0)) :=
    .assign hmem (.mul (.intLit 0) (.intLit 1))
  have hBigL :
      BigStepM3 (.assign (0 : ℕ) (.mul (.intLit 0) (.intLit 1)))
        (Finmap.singleton 0 (.vi 0) : State ℕ)
        ((Finmap.singleton 0 (.vi 0) : State ℕ).insert 0 (.vi (-1))) :=
    .assign hmem (.mul (.intLit 0) (.intLit 1))
  have hNe :
      ((Finmap.singleton 0 (Val.vi 0) : State ℕ).insert 0 (.vi 0)) ≠
        ((Finmap.singleton 0 (Val.vi 0) : State ℕ).insert 0 (.vi (-1))) := by
    intro hEq
    have h0 := congrArg (Finmap.lookup (0 : ℕ)) hEq
    rw [Finmap.lookup_insert, Finmap.lookup_insert] at h0
    cases h0
  refine ⟨⟨hBigC, fun hM3 => hNe (stateEquiv_iff_eq.mp (m3_dtx hM3 hBigL))⟩,
    ⟨hBigL, fun hC => hNe (stateEquiv_iff_eq.mp (bigStep_det hBigC hC))⟩⟩

/-- Mutation **M7** (`main.tex:1520–1526, 1674`): deletion of the `while`-false rule in
big-step command execution. -/
inductive BigStepM7 {Var : Type u} [DecidableEq Var] :
    Cmd Var → State Var → State Var → Prop where
  /-- `skip`. -/
  | skip {σ} : BigStepM7 .skip σ σ
  /-- Sequence. -/
  | seq {c₁ c₂ σ σ' σ''} :
      BigStepM7 c₁ σ σ' → BigStepM7 c₂ σ' σ'' → BigStepM7 (.seq c₁ c₂) σ σ''
  /-- Conditional (true). -/
  | iteTrue {e c₁ c₂ σ σ'} :
      Eval σ e (.vb true) → BigStepM7 c₁ σ σ' → BigStepM7 (.ite e c₁ c₂) σ σ'
  /-- Conditional (false). -/
  | iteFalse {e c₁ c₂ σ σ'} :
      Eval σ e (.vb false) → BigStepM7 c₂ σ σ' → BigStepM7 (.ite e c₁ c₂) σ σ'
  /-- Loop (true) only; `while`-false is deleted (`main.tex:1674`). -/
  | whileTrue {e c σ σ' σ''} :
      Eval σ e (.vb true) → BigStepM7 c σ σ' → BigStepM7 (.whileDo e c) σ' σ'' →
      BigStepM7 (.whileDo e c) σ σ''
  /-- Assignment. -/
  | assign {x e σ v} :
      x ∈ σ → Eval σ e v → BigStepM7 (.assign x e) σ (σ.insert x v)

/-- Every **M7** execution is a valid standard big-step execution (`L → C` passes in Figure 5,
`main.tex:1524`, so **dtx**, **srx**, and **eq** all continue to hold for **M7**). -/
theorem m7_l_to_c {Var : Type u} [DecidableEq Var]
    {c : Cmd Var} {σ σ' : State Var} (h : BigStepM7 c σ σ') : BigStep c σ σ' := by
  induction h with
  | skip => exact .skip
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | iteTrue he _ ih => exact .iteTrue he ih
  | iteFalse he _ ih => exact .iteFalse he ih
  | whileTrue he _ _ ih₁ ih₂ => exact .whileTrue he ih₁ ih₂
  | assign hx he => exact .assign hx he

/-- Model-based testing kills **M7** in direction `C → L` on the paper's counterexample
`while (y == y ∧ y == w) do y := true` (`main.tex:1525`). -/
theorem m7_c_to_l_killed :
    let σ : State ℕ := (Finmap.singleton 0 (.vb true)).insert 1 (.vb false)
    let c : Cmd ℕ :=
      .whileDo (.and (.eq (.var 0) (.var 0)) (.eq (.var 0) (.var 1))) (.assign 0 (.boolLit true))
    BigStep c σ σ ∧ ¬ BigStepM7 c σ σ := by
  dsimp only
  let σ : State ℕ := (Finmap.singleton 0 (.vb true)).insert 1 (.vb false)
  have h0 : σ.lookup 0 = some (.vb true) := by
    dsimp only [σ]
    rw [Finmap.lookup_insert_of_ne _ (by decide : (0 : ℕ) ≠ 1), Finmap.lookup_singleton_eq]
  have h1 : σ.lookup 1 = some (.vb false) := Finmap.lookup_insert _
  have hGuardFalse :
      Eval σ (.and (.eq (.var 0) (.var 0)) (.eq (.var 0) (.var 1))) (.vb false) := by
    simpa using Eval.and (.eq (.var h0) (.var h0)) (.eq (.var h0) (.var h1))
  refine ⟨.whileFalse hGuardFalse, ?_⟩
  intro hM7
  cases hM7 with
  | whileTrue hGuardTrue _ _ =>
    have := eval_det hGuardTrue hGuardFalse
    simp at this

/-- Mutation **M8** (`main.tex:1541–1547, 1675`): wrong output type (`tbool` instead of `tint`)
in the typing rule for addition. -/
inductive ExprHasTypeM8 {Var : Type u} [DecidableEq Var] (Γ : TyEnv Var) :
    Expr Var → Ty → Prop where
  /-- Variable lookup. -/
  | var {x τ} : Γ.lookup x = some τ → ExprHasTypeM8 Γ (.var x) τ
  /-- Integer literal. -/
  | intLit (i : ℤ) : ExprHasTypeM8 Γ (.intLit i) .tint
  /-- Boolean literal. -/
  | boolLit (b : Bool) : ExprHasTypeM8 Γ (.boolLit b) .tbool
  /-- Mutated addition rule: outputs `tbool` instead of `tint` (`main.tex:1675`). -/
  | add {e₁ e₂} :
      ExprHasTypeM8 Γ e₁ .tint → ExprHasTypeM8 Γ e₂ .tint → ExprHasTypeM8 Γ (.add e₁ e₂) .tbool
  /-- Subtraction. -/
  | sub {e₁ e₂} :
      ExprHasTypeM8 Γ e₁ .tint → ExprHasTypeM8 Γ e₂ .tint → ExprHasTypeM8 Γ (.sub e₁ e₂) .tint
  /-- Multiplication. -/
  | mul {e₁ e₂} :
      ExprHasTypeM8 Γ e₁ .tint → ExprHasTypeM8 Γ e₂ .tint → ExprHasTypeM8 Γ (.mul e₁ e₂) .tint
  /-- Conjunction. -/
  | and {e₁ e₂} :
      ExprHasTypeM8 Γ e₁ .tbool → ExprHasTypeM8 Γ e₂ .tbool → ExprHasTypeM8 Γ (.and e₁ e₂) .tbool
  /-- Disjunction. -/
  | or {e₁ e₂} :
      ExprHasTypeM8 Γ e₁ .tbool → ExprHasTypeM8 Γ e₂ .tbool → ExprHasTypeM8 Γ (.or e₁ e₂) .tbool
  /-- Negation. -/
  | not {e} : ExprHasTypeM8 Γ e .tbool → ExprHasTypeM8 Γ (.not e) .tbool
  /-- Equality. -/
  | eq {e₁ e₂ τ} :
      ExprHasTypeM8 Γ e₁ τ → ExprHasTypeM8 Γ e₂ τ → ExprHasTypeM8 Γ (.eq e₁ e₂) .tbool

/-- Command typing under mutation **M8**. -/
inductive CmdHasTypeM8 {Var : Type u} [DecidableEq Var] (Γ : TyEnv Var) : Cmd Var → Prop where
  /-- `skip`. -/
  | skip : CmdHasTypeM8 Γ .skip
  /-- Sequence. -/
  | seq {c₁ c₂} : CmdHasTypeM8 Γ c₁ → CmdHasTypeM8 Γ c₂ → CmdHasTypeM8 Γ (.seq c₁ c₂)
  /-- Conditional. -/
  | ite {e c₁ c₂} :
      ExprHasTypeM8 Γ e .tbool → CmdHasTypeM8 Γ c₁ → CmdHasTypeM8 Γ c₂ →
      CmdHasTypeM8 Γ (.ite e c₁ c₂)
  /-- Loop. -/
  | whileDo {e c} :
      ExprHasTypeM8 Γ e .tbool → CmdHasTypeM8 Γ c → CmdHasTypeM8 Γ (.whileDo e c)
  /-- Assignment. -/
  | assign {x e τ} :
      Γ.lookup x = some τ → ExprHasTypeM8 Γ e τ → CmdHasTypeM8 Γ (.assign x e)

/-- Model-based typing test (`type: C → L`) kills **M8** on the paper's counterexample
`w := 0 + 0` (`main.tex:1547`). -/
theorem m8_type_c_to_l_killed :
    let Γ : TyEnv ℕ := Finmap.singleton 0 .tint
    let c : Cmd ℕ := .assign 0 (.add (.intLit 0) (.intLit 0))
    CmdHasType Γ c ∧ ¬ CmdHasTypeM8 Γ c := by
  dsimp only
  have h0 : (Finmap.singleton 0 Ty.tint : TyEnv ℕ).lookup 0 = some Ty.tint :=
    Finmap.lookup_singleton_eq
  refine ⟨.assign h0 (.add (.intLit 0) (.intLit 0)), ?_⟩
  intro hM8
  cases hM8 with
  | assign hlookup he =>
    rw [h0] at hlookup
    cases Option.some.inj hlookup
    cases he

/-- Mutation **M9** (`main.tex:1556–1562, 1676`): wrong input type (`tint` instead of `tbool`)
in the typing rule for disjunction. -/
inductive ExprHasTypeM9 {Var : Type u} [DecidableEq Var] (Γ : TyEnv Var) :
    Expr Var → Ty → Prop where
  /-- Variable lookup. -/
  | var {x τ} : Γ.lookup x = some τ → ExprHasTypeM9 Γ (.var x) τ
  /-- Integer literal. -/
  | intLit (i : ℤ) : ExprHasTypeM9 Γ (.intLit i) .tint
  /-- Boolean literal. -/
  | boolLit (b : Bool) : ExprHasTypeM9 Γ (.boolLit b) .tbool
  /-- Addition. -/
  | add {e₁ e₂} :
      ExprHasTypeM9 Γ e₁ .tint → ExprHasTypeM9 Γ e₂ .tint → ExprHasTypeM9 Γ (.add e₁ e₂) .tint
  /-- Subtraction. -/
  | sub {e₁ e₂} :
      ExprHasTypeM9 Γ e₁ .tint → ExprHasTypeM9 Γ e₂ .tint → ExprHasTypeM9 Γ (.sub e₁ e₂) .tint
  /-- Multiplication. -/
  | mul {e₁ e₂} :
      ExprHasTypeM9 Γ e₁ .tint → ExprHasTypeM9 Γ e₂ .tint → ExprHasTypeM9 Γ (.mul e₁ e₂) .tint
  /-- Conjunction. -/
  | and {e₁ e₂} :
      ExprHasTypeM9 Γ e₁ .tbool → ExprHasTypeM9 Γ e₂ .tbool → ExprHasTypeM9 Γ (.and e₁ e₂) .tbool
  /-- Mutated disjunction rule: expects `tint` operands instead of `tbool` (`main.tex:1676`). -/
  | or {e₁ e₂} :
      ExprHasTypeM9 Γ e₁ .tint → ExprHasTypeM9 Γ e₂ .tint → ExprHasTypeM9 Γ (.or e₁ e₂) .tbool
  /-- Negation. -/
  | not {e} : ExprHasTypeM9 Γ e .tbool → ExprHasTypeM9 Γ (.not e) .tbool
  /-- Equality. -/
  | eq {e₁ e₂ τ} :
      ExprHasTypeM9 Γ e₁ τ → ExprHasTypeM9 Γ e₂ τ → ExprHasTypeM9 Γ (.eq e₁ e₂) .tbool

/-- Command typing under mutation **M9**. -/
inductive CmdHasTypeM9 {Var : Type u} [DecidableEq Var] (Γ : TyEnv Var) : Cmd Var → Prop where
  /-- `skip`. -/
  | skip : CmdHasTypeM9 Γ .skip
  /-- Sequence. -/
  | seq {c₁ c₂} : CmdHasTypeM9 Γ c₁ → CmdHasTypeM9 Γ c₂ → CmdHasTypeM9 Γ (.seq c₁ c₂)
  /-- Conditional. -/
  | ite {e c₁ c₂} :
      ExprHasTypeM9 Γ e .tbool → CmdHasTypeM9 Γ c₁ → CmdHasTypeM9 Γ c₂ →
      CmdHasTypeM9 Γ (.ite e c₁ c₂)
  /-- Loop. -/
  | whileDo {e c} :
      ExprHasTypeM9 Γ e .tbool → CmdHasTypeM9 Γ c → CmdHasTypeM9 Γ (.whileDo e c)
  /-- Assignment. -/
  | assign {x e τ} :
      Γ.lookup x = some τ → ExprHasTypeM9 Γ e τ → CmdHasTypeM9 Γ (.assign x e)

/-- Model-based typing test (`type: C → L`) kills **M9** on the paper's counterexample
`y := true ∨ true` (`main.tex:1562`). -/
theorem m9_type_c_to_l_killed :
    let Γ : TyEnv ℕ := Finmap.singleton 0 .tbool
    let c : Cmd ℕ := .assign 0 (.or (.boolLit true) (.boolLit true))
    CmdHasType Γ c ∧ ¬ CmdHasTypeM9 Γ c := by
  dsimp only
  have h0 : (Finmap.singleton 0 Ty.tbool : TyEnv ℕ).lookup 0 = some Ty.tbool :=
    Finmap.lookup_singleton_eq
  refine ⟨.assign h0 (.or (.boolLit true) (.boolLit true)), ?_⟩
  intro hM9
  cases hM9 with
  | assign hlookup he =>
    rw [h0] at hlookup
    cases Option.some.inj hlookup
    cases he with
    | or h1 _ => cases h1

end Papers.arxiv_2108_01610
