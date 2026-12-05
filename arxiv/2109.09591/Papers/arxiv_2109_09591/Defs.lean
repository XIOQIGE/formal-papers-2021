module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, Shuya Matsumoto, Shin
   Quawai, "Hypersequent Calculi for Intermediate Predicate Logics", arXiv:2109.09591v1,
   https://arxiv.org/abs/2109.09591. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Intuitionistic.Predicate.Syntax
public import PaperLib.Logic.Intuitionistic.Predicate.Hilbert

/-!
# First-Order Hypersequent Calculi (`∀HLK`, `∀HLJ`, `∀HLJ'`, Communication, and Splitting Rules)

Definitions, formula interpretations, subsystem ordering, and structural combinators for
first-order classical, intuitionistic, and intermediate hypersequent calculi over an arbitrary
language `L : Language.{u, v}` and free-variable carrier `α : Type u'` (`arXiv:2109.09591v1`).

## Main declarations

- `Papers.arxiv_2109_09591.FOSequent`, `Papers.arxiv_2109_09591.FOHypersequent`,
  `Papers.arxiv_2109_09591.foBigAndList`, `Papers.arxiv_2109_09591.foBigOrList`,
  `Papers.arxiv_2109_09591.FOSequent.toFormula`,
  `Papers.arxiv_2109_09591.FOHypersequent.toFormula`: first-order sequents, hypersequents, and
  their formula interpretations $\bigwedge \Gamma \to \bigvee \Delta$ and
  $\bigvee_{i=1}^n (\bigwedge \Gamma_i \to \bigvee \Delta_i)$.
- `Papers.arxiv_2109_09591.FOHyperRules`, `Papers.arxiv_2109_09591.forallHlkBaseRules`,
  `Papers.arxiv_2109_09591.forallHlkRules`, `Papers.arxiv_2109_09591.forallHljRules`,
  `Papers.arxiv_2109_09591.forallHlj'Rules`, `Papers.arxiv_2109_09591.forallHljComRules`,
  `Papers.arxiv_2109_09591.forallHlj'ComRules`,
  `Papers.arxiv_2109_09591.forallHljAllRMsComRules`,
  `Papers.arxiv_2109_09591.forallHlj'AllRMsComRules`,
  `Papers.arxiv_2109_09591.forallHlj'RsRules`,
  `Papers.arxiv_2109_09591.forallHlj'LsRules`,
  `Papers.arxiv_2109_09591.forallHlj'AllRMsRsRules`,
  `Papers.arxiv_2109_09591.forallHlj'AllRMsLsRules`,
  `Papers.arxiv_2109_09591.forallHljAllRMsExLMRules`,
  `Papers.arxiv_2109_09591.forallHlj'AllRMsExLMRules`,
  `Papers.arxiv_2109_09591.forallHlj'AllRSmRules`,
  `Papers.arxiv_2109_09591.forallHlj'AllRMmExLMRules`,
  `Papers.arxiv_2109_09591.forallHlj'AllRMmExLMComRules`: rule configurations and named
  first-order hypersequent systems.
- `Papers.arxiv_2109_09591.FOHyperDeriv`, `Papers.arxiv_2109_09591.FOHyperProves`,
  `Papers.arxiv_2109_09591.FOHyperDerivFrom`,
  `Papers.arxiv_2109_09591.FOHyperDerivFrom.plug`,
  `Papers.arxiv_2109_09591.FOHyperDeriv.singleConclusion_length_le_one`,
  `Papers.arxiv_2109_09591.FOHyperDeriv.mono`, `Papers.arxiv_2109_09591.FOHyperDeriv.mp`:
  first-order hypersequent derivations, assumption-based rule derivations, structural combinators,
  and subsystem monotonicity.

## Source correspondence

- `proc.tex` (`arXiv:2109.09591v1`):
  - ``, ``, ``:
    `FOSequent`, `FOHypersequent`, `FOHyperRules`, `FOHyperDeriv`, `forallHlkBaseRules`,
    `forallHlkRules`, `forallHljRules`, `forallHlj'Rules`, `forallHljComRules`,
    `forallHlj'ComRules`, `forallHljAllRMsComRules`, `forallHlj'AllRMsComRules`,
    `forallHljAllRMsExLMRules`, `forallHlj'AllRMsExLMRules`.
  - ``: `forallHlj'RsRules`, `forallHlj'LsRules`,
    `forallHlj'AllRMsRsRules`, `forallHlj'AllRMsLsRules`.
  - ``: `FOHyperDerivFrom`, `FOHyperDerivFrom.plug`, `forallHlkBaseRules`,
    `forallHlkRules` (Remark 3.5).
  - ``: `forallHlj'AllRMmExLMRules`, `forallHlj'AllRSmRules`,
    `forallHlj'AllRMmExLMComRules`.

## Formalization Notes

Table 1 (`proc.tex` lines 184 and 196, `arXiv:2109.09591v1`) contains minor typographical slips in
`(ie-L)` (`ψ, ψ` instead of `ψ, φ`) and `(∧ᵢ-L)` (omitted side context `Γ`), and the displayed
figures for `(∃-L_m)` (`proc.tex` line 337) and `(∀-R_mm)`/`(∀-R_sm)` (`proc.tex` lines 625 and
629) omit repeating the standard eigenvariable freshness side conditions (`FOHyperDeriv.ieL`,
`FOHyperDeriv.andL₁`/`andL₂`, `FOHyperDeriv.exLM`, `FOHyperDeriv.allRMm`, `FOHyperDeriv.allRSm`);
see `README.md#formalization-notes` and the counterexamples in `Propositional.lean` and
`StrongSoundness.lean`.
-/

@[expose] public section

universe u u' v

namespace Papers.arxiv_2109_09591

open FirstOrder FirstOrder.Language

/-! ### 1. First-Order Sequents, Hypersequents, and Formula Interpretations -/

section Sequents

/-- Two-sided first-order sequent `Γ ⇒ Δ` over language `L` and free-variable carrier `α`. -/
abbrev FOSequent (L : Language.{u, v}) (α : Type u') : Type max u v u' :=
  List (L.IntFormula α) × List (L.IntFormula α)

/-- First-order hypersequent `S₁ | ⋯ | Sₙ` represented as a finite list of component sequents. -/
abbrev FOHypersequent (L : Language.{u, v}) (α : Type u') : Type max u v u' :=
  List (FOSequent L α)

variable {L : Language.{u, v}} {α : Type u'}

/-- Conjunction of a list of first-order formulas (`[] ↦ ⊤`, `[φ] ↦ φ`,
`φ :: ψ :: Γ ↦ φ ∧ ⋀ (ψ :: Γ)`). -/
def foBigAndList : List (L.IntFormula α) → L.IntFormula α
  | [] => IntBoundedFormula.top
  | [φ] => φ
  | φ :: ψ :: Γ => φ.and (foBigAndList (ψ :: Γ))

@[simp, grind =] lemma foBigAndList_nil :
    foBigAndList ([] : List (L.IntFormula α)) = IntBoundedFormula.top := rfl

@[simp, grind =] lemma foBigAndList_singleton (φ : L.IntFormula α) :
    foBigAndList [φ] = φ := rfl

@[simp, grind =] lemma foBigAndList_cons_cons (φ ψ : L.IntFormula α) (Γ : List (L.IntFormula α)) :
    foBigAndList (φ :: ψ :: Γ) = φ.and (foBigAndList (ψ :: Γ)) := rfl

/-- Disjunction of a list of first-order formulas (`[] ↦ ⊥`, `[φ] ↦ φ`,
`φ :: ψ :: Δ ↦ φ ∨ ⋁ (ψ :: Δ)`). -/
def foBigOrList : List (L.IntFormula α) → L.IntFormula α
  | [] => IntBoundedFormula.falsum
  | [φ] => φ
  | φ :: ψ :: Δ => φ.or (foBigOrList (ψ :: Δ))

@[simp, grind =] lemma foBigOrList_nil :
    foBigOrList ([] : List (L.IntFormula α)) = IntBoundedFormula.falsum := rfl

@[simp, grind =] lemma foBigOrList_singleton (φ : L.IntFormula α) :
    foBigOrList [φ] = φ := rfl

@[simp, grind =] lemma foBigOrList_cons_cons (φ ψ : L.IntFormula α) (Δ : List (L.IntFormula α)) :
    foBigOrList (φ :: ψ :: Δ) = φ.or (foBigOrList (ψ :: Δ)) := rfl

/-- Formula interpretation `(⋀ Γ) → (⋁ Δ)` of a first-order sequent `S = (Γ, Δ)`. -/
def FOSequent.toFormula (S : FOSequent L α) : L.IntFormula α :=
  (foBigAndList S.1).imp (foBigOrList S.2)

/-- Definitional unfolding of `FOSequent.toFormula`. -/
lemma FOSequent.toFormula_def (S : FOSequent L α) :
    S.toFormula = (foBigAndList S.1).imp (foBigOrList S.2) := rfl

@[simp, grind =] lemma FOSequent.toFormula_mk (Γ Δ : List (L.IntFormula α)) :
    FOSequent.toFormula (Γ, Δ) = (foBigAndList Γ).imp (foBigOrList Δ) := rfl

/-- Formula interpretation `⋁_{i=1}^n (⋀ Γᵢ → ⋁ Δᵢ)` of a first-order hypersequent `G`. -/
def FOHypersequent.toFormula (G : FOHypersequent L α) : L.IntFormula α :=
  foBigOrList (G.map FOSequent.toFormula)

/-- Definitional unfolding of `FOHypersequent.toFormula`. -/
lemma FOHypersequent.toFormula_def (G : FOHypersequent L α) :
    G.toFormula = foBigOrList (G.map FOSequent.toFormula) := rfl

@[simp, grind =] lemma FOHypersequent.toFormula_nil :
    FOHypersequent.toFormula ([] : FOHypersequent L α) = IntBoundedFormula.falsum := rfl

@[simp, grind =] lemma FOHypersequent.toFormula_singleton (S : FOSequent L α) :
    FOHypersequent.toFormula [S] = S.toFormula := rfl

@[simp, grind =] lemma FOHypersequent.toFormula_cons_cons (S T : FOSequent L α)
    (G : FOHypersequent L α) :
    FOHypersequent.toFormula (S :: T :: G) =
      S.toFormula.or (FOHypersequent.toFormula (T :: G)) := rfl

/-- Free variables occurring in `foBigAndList Γ` are bounded by the member formulas of `Γ`. -/
theorem mem_freeVarFinset_foBigAndList_imp [DecidableEq α] {Γ : List (L.IntFormula α)} {x : α}
    (hx : x ∈ (foBigAndList Γ).freeVarFinset) : ∃ φ ∈ Γ, x ∈ φ.freeVarFinset := by
  match Γ with
  | [] => simp [IntBoundedFormula.top_def] at hx
  | [φ] => exact ⟨φ, List.mem_cons_self, hx⟩
  | φ :: ψ :: Γ =>
    simp only [foBigAndList_cons_cons, IntBoundedFormula.freeVarFinset_and,
      Finset.mem_union] at hx
    rcases hx with hφ | hrest
    · exact ⟨φ, List.mem_cons_self, hφ⟩
    · rcases mem_freeVarFinset_foBigAndList_imp hrest with ⟨θ, hθ, hxθ⟩
      exact ⟨θ, List.mem_cons_of_mem φ hθ, hxθ⟩

/-- Free variables occurring in `foBigOrList Δ` are bounded by the member formulas of `Δ`. -/
theorem mem_freeVarFinset_foBigOrList_imp [DecidableEq α] {Δ : List (L.IntFormula α)} {x : α}
    (hx : x ∈ (foBigOrList Δ).freeVarFinset) : ∃ φ ∈ Δ, x ∈ φ.freeVarFinset := by
  match Δ with
  | [] => simp at hx
  | [φ] => exact ⟨φ, List.mem_cons_self, hx⟩
  | φ :: ψ :: Δ =>
    simp only [foBigOrList_cons_cons, IntBoundedFormula.freeVarFinset_or,
      Finset.mem_union] at hx
    rcases hx with hφ | hrest
    · exact ⟨φ, List.mem_cons_self, hφ⟩
    · rcases mem_freeVarFinset_foBigOrList_imp hrest with ⟨θ, hθ, hxθ⟩
      exact ⟨θ, List.mem_cons_of_mem φ hθ, hxθ⟩

/-- Freshness of `x` across `Γ` implies `x ∉ (foBigAndList Γ).freeVarFinset`. -/
theorem notMem_freeVarFinset_foBigAndList [DecidableEq α] {Γ : List (L.IntFormula α)} {x : α}
    (h : ∀ φ ∈ Γ, x ∉ φ.freeVarFinset) : x ∉ (foBigAndList Γ).freeVarFinset := by
  intro hx
  rcases mem_freeVarFinset_foBigAndList_imp hx with ⟨φ, hφ, hxφ⟩
  exact h φ hφ hxφ

/-- Freshness of `x` across `Δ` implies `x ∉ (foBigOrList Δ).freeVarFinset`. -/
theorem notMem_freeVarFinset_foBigOrList [DecidableEq α] {Δ : List (L.IntFormula α)} {x : α}
    (h : ∀ φ ∈ Δ, x ∉ φ.freeVarFinset) : x ∉ (foBigOrList Δ).freeVarFinset := by
  intro hx
  rcases mem_freeVarFinset_foBigOrList_imp hx with ⟨φ, hφ, hxφ⟩
  exact h φ hφ hxφ

/-- Freshness of `x` across `G` implies `x ∉ G.toFormula.freeVarFinset`. -/
theorem notMem_freeVarFinset_toFormula [DecidableEq α] {G : FOHypersequent L α} {x : α}
    (h : ∀ S ∈ G, (∀ φ ∈ S.1, x ∉ φ.freeVarFinset) ∧ (∀ ψ ∈ S.2, x ∉ ψ.freeVarFinset)) :
    x ∉ G.toFormula.freeVarFinset := by
  intro hx
  rcases mem_freeVarFinset_foBigOrList_imp hx with ⟨θ, hθ, hxθ⟩
  rcases List.mem_map.mp hθ with ⟨S, hSG, rfl⟩
  simp only [FOSequent.toFormula_def, IntBoundedFormula.freeVarFinset_imp,
    Finset.mem_union] at hxθ
  rcases hxθ with hx1 | hx2
  · exact notMem_freeVarFinset_foBigAndList (h S hSG).1 hx1
  · exact notMem_freeVarFinset_foBigOrList (h S hSG).2 hx2

end Sequents

/-! ### 2. Rule Configurations and Named First-Order Hypersequent Calculi -/

section RuleConfigs

/-- Configuration flags selecting a first-order hypersequent calculus subsystem. -/
@[ext]
structure FOHyperRules where
  /-- Restrict sequents to single-conclusion (`Δ.length ≤ 1`). -/
  singleConclusion : Bool
  /-- Restrict `(→-R)` to empty side succedent (`Δ = []`). -/
  restrictedImpR : Bool
  /-- Enable Avron's communication rule `(com)`. -/
  allowCom : Bool := false
  /-- Enable the right split rule `(rs)`. -/
  allowRs : Bool := false
  /-- Enable the left split rule `(ls)`. -/
  allowLs : Bool := false
  /-- Enable the multi-component single-conclusioned `∀`-right rule `(∀-R_ms)`. -/
  allowAllRMs : Bool := false
  /-- Enable the multi-component `∃`-left rule `(∃-L_m)`. -/
  allowExLM : Bool := false
  /-- Enable the multi-component multi-conclusioned `∀`-right rule `(∀-R_mm)`. -/
  allowAllRMm : Bool := false
  /-- Enable the single-component multi-conclusioned `∀`-right rule `(∀-R_sm)`. -/
  allowAllRSm : Bool := false
  deriving DecidableEq

namespace FOHyperRules

/-- Subsystem ordering `r₁ ≤ r₂`: every rule available in `r₁` is available in `r₂`. -/
instance instLE : LE FOHyperRules where
  le r₁ r₂ :=
    (r₂.singleConclusion = true → r₁.singleConclusion = true) ∧
    (r₂.restrictedImpR = true → r₁.restrictedImpR = true) ∧
    (r₁.allowCom = true → r₂.allowCom = true) ∧
    (r₁.allowRs = true → r₂.allowRs = true) ∧
    (r₁.allowLs = true → r₂.allowLs = true) ∧
    (r₁.allowAllRMs = true → r₂.allowAllRMs = true) ∧
    (r₁.allowExLM = true → r₂.allowExLM = true) ∧
    (r₁.allowAllRMm = true → r₂.allowAllRMm = true) ∧
    (r₁.allowAllRSm = true → r₂.allowAllRSm = true)

@[simp, grind =] lemma le_iff {r₁ r₂ : FOHyperRules} :
    r₁ ≤ r₂ ↔
      (r₂.singleConclusion = true → r₁.singleConclusion = true) ∧
      (r₂.restrictedImpR = true → r₁.restrictedImpR = true) ∧
      (r₁.allowCom = true → r₂.allowCom = true) ∧
      (r₁.allowRs = true → r₂.allowRs = true) ∧
      (r₁.allowLs = true → r₂.allowLs = true) ∧
      (r₁.allowAllRMs = true → r₂.allowAllRMs = true) ∧
      (r₁.allowExLM = true → r₂.allowExLM = true) ∧
      (r₁.allowAllRMm = true → r₂.allowAllRMm = true) ∧
      (r₁.allowAllRSm = true → r₂.allowAllRSm = true) := Iff.rfl

/-- Partial order instance on `FOHyperRules`. -/
instance instPartialOrder : PartialOrder FOHyperRules where
  le_refl _ := ⟨id, id, id, id, id, id, id, id, id⟩
  le_trans _ _ _ h₁₂ h₂₃ :=
    ⟨fun h ↦ h₁₂.1 (h₂₃.1 h), fun h ↦ h₁₂.2.1 (h₂₃.2.1 h),
     fun h ↦ h₂₃.2.2.1 (h₁₂.2.2.1 h), fun h ↦ h₂₃.2.2.2.1 (h₁₂.2.2.2.1 h),
     fun h ↦ h₂₃.2.2.2.2.1 (h₁₂.2.2.2.2.1 h), fun h ↦ h₂₃.2.2.2.2.2.1 (h₁₂.2.2.2.2.2.1 h),
     fun h ↦ h₂₃.2.2.2.2.2.2.1 (h₁₂.2.2.2.2.2.2.1 h),
     fun h ↦ h₂₃.2.2.2.2.2.2.2.1 (h₁₂.2.2.2.2.2.2.2.1 h),
     fun h ↦ h₂₃.2.2.2.2.2.2.2.2 (h₁₂.2.2.2.2.2.2.2.2 h)⟩
  le_antisymm _ _ h₁₂ h₂₁ := by
    ext <;> apply Bool.eq_iff_iff.mpr
    exacts [⟨h₂₁.1, h₁₂.1⟩, ⟨h₂₁.2.1, h₁₂.2.1⟩, ⟨h₁₂.2.2.1, h₂₁.2.2.1⟩,
      ⟨h₁₂.2.2.2.1, h₂₁.2.2.2.1⟩, ⟨h₁₂.2.2.2.2.1, h₂₁.2.2.2.2.1⟩,
      ⟨h₁₂.2.2.2.2.2.1, h₂₁.2.2.2.2.2.1⟩, ⟨h₁₂.2.2.2.2.2.2.1, h₂₁.2.2.2.2.2.2.1⟩,
      ⟨h₁₂.2.2.2.2.2.2.2.1, h₂₁.2.2.2.2.2.2.2.1⟩,
      ⟨h₁₂.2.2.2.2.2.2.2.2, h₂₁.2.2.2.2.2.2.2.2⟩]

end FOHyperRules

/-- Single-conclusion first-order intuitionistic hypersequent calculus `∀HLJ`. -/
def forallHljRules : FOHyperRules := ⟨true, true, false, false, false, false, false, false, false⟩

/-- Multi-conclusion first-order intuitionistic hypersequent calculus `∀HLJ'`. -/
def forallHlj'Rules : FOHyperRules := ⟨false, true, false, false, false, false, false, false, false⟩

/-- `∀HLJ + (com)` for `∀INT + LIN`. -/
def forallHljComRules : FOHyperRules :=
  ⟨true, true, true, false, false, false, false, false, false⟩

/-- `∀HLJ' + (com)` for `∀INT + LIN`. -/
def forallHlj'ComRules : FOHyperRules :=
  ⟨false, true, true, false, false, false, false, false, false⟩

/-- `∀HLJ + (∀-R_ms) + (com)` for Gödel–Dummett predicate logic `∀GD`. -/
def forallHljAllRMsComRules : FOHyperRules :=
  ⟨true, true, true, false, false, true, false, false, false⟩

/-- `∀HLJ' + (∀-R_ms) + (com)` for Gödel–Dummett predicate logic `∀GD`. -/
def forallHlj'AllRMsComRules : FOHyperRules :=
  ⟨false, true, true, false, false, true, false, false, false⟩

/-- `∀HLJ' + (∀-R_ms) + (rs)` for Gödel–Dummett predicate logic `∀GD`. -/
def forallHlj'AllRMsRsRules : FOHyperRules :=
  ⟨false, true, false, true, false, true, false, false, false⟩

/-- `∀HLJ' + (∀-R_ms) + (ls)` intermediate between `∀INT + LIN` and `∀GD`. -/
def forallHlj'AllRMsLsRules : FOHyperRules :=
  ⟨false, true, false, false, true, true, false, false, false⟩

/-- `∀HLJ + (∀-R_ms) + (∃-L_m)` strongly sound and complete for `∀INT`. -/
def forallHljAllRMsExLMRules : FOHyperRules :=
  ⟨true, true, false, false, false, true, true, false, false⟩

/-- `∀HLJ' + (∀-R_ms) + (∃-L_m)` strongly sound and complete for `∀INT`. -/
def forallHlj'AllRMsExLMRules : FOHyperRules :=
  ⟨false, true, false, false, false, true, true, false, false⟩

/-- `∀HLJ' + (∀-R_mm) + (∃-L_m)` for `∀INT + CD`. -/
def forallHlj'AllRMmExLMRules : FOHyperRules :=
  ⟨false, true, false, false, false, false, true, true, false⟩

/-- `∀HLJ' + (∃-L_m) + (com)` (Problem 1.6). -/
def forallHlj'ExLMComRules : FOHyperRules :=
  ⟨false, true, true, false, false, false, true, false, false⟩

/-- `∀HLJ + (∃-L_m) + (com)` (Remark 1.7). -/
def forallHljExLMComRules : FOHyperRules :=
  ⟨true, true, true, false, false, false, true, false, false⟩

/-- `∀HLJ' + (rs)` for Gödel–Dummett propositional extension. -/
def forallHlj'RsRules : FOHyperRules :=
  ⟨false, true, false, true, false, false, false, false, false⟩

/-- `∀HLJ' + (ls)` for generalized De Morgan splitting. -/
def forallHlj'LsRules : FOHyperRules :=
  ⟨false, true, false, false, true, false, false, false, false⟩

/-- `∀HLJ' + (∀-R_sm)` with single-component multi-conclusioned `∀`-right rule. -/
def forallHlj'AllRSmRules : FOHyperRules :=
  ⟨false, true, false, false, false, false, false, false, true⟩

/-- `∀HLJ' + (∀-R_mm) + (∃-L_m) + (com)` for `∀GD`. -/
def forallHlj'AllRMmExLMComRules : FOHyperRules :=
  ⟨false, true, true, false, false, false, true, true, false⟩

/-- Subsystem inclusion `∀HLJ ≤ ∀HLJ'`. -/
theorem forallHljRules_le_forallHlj'Rules : forallHljRules ≤ forallHlj'Rules := by
  simp [forallHljRules, forallHlj'Rules]

/-- Subsystem inclusion `∀HLJ ≤ ∀HLJ + (com)`. -/
theorem forallHljRules_le_forallHljComRules : forallHljRules ≤ forallHljComRules := by
  simp [forallHljRules, forallHljComRules]

/-- Subsystem inclusion `∀HLJ + (com) ≤ ∀HLJ' + (com)`. -/
theorem forallHljComRules_le_forallHlj'ComRules : forallHljComRules ≤ forallHlj'ComRules := by
  simp [forallHljComRules, forallHlj'ComRules]

/-- Subsystem inclusion `∀HLJ' ≤ ∀HLJ' + (com)`. -/
theorem forallHlj'Rules_le_forallHlj'ComRules : forallHlj'Rules ≤ forallHlj'ComRules := by
  simp [forallHlj'Rules, forallHlj'ComRules]

/-- Subsystem inclusion `∀HLJ + (com) ≤ ∀HLJ + (∀-R_ms) + (com)`. -/
theorem forallHljComRules_le_forallHljAllRMsComRules :
    forallHljComRules ≤ forallHljAllRMsComRules := by
  simp [forallHljComRules, forallHljAllRMsComRules]

/-- Subsystem inclusion `∀HLJ + (∀-R_ms) + (com) ≤ ∀HLJ' + (∀-R_ms) + (com)`. -/
theorem forallHljAllRMsComRules_le_forallHlj'AllRMsComRules :
    forallHljAllRMsComRules ≤ forallHlj'AllRMsComRules := by
  simp [forallHljAllRMsComRules, forallHlj'AllRMsComRules]

/-- Subsystem inclusion `∀HLJ' ≤ ∀HLJ' + (∀-R_ms) + (rs)`. -/
theorem forallHlj'Rules_le_forallHlj'AllRMsRsRules :
    forallHlj'Rules ≤ forallHlj'AllRMsRsRules := by
  simp [forallHlj'Rules, forallHlj'AllRMsRsRules]

/-- Subsystem inclusion `∀HLJ' ≤ ∀HLJ' + (∀-R_ms) + (ls)`. -/
theorem forallHlj'Rules_le_forallHlj'AllRMsLsRules :
    forallHlj'Rules ≤ forallHlj'AllRMsLsRules := by
  simp [forallHlj'Rules, forallHlj'AllRMsLsRules]

/-- Subsystem inclusion `∀HLJ' + (rs) ≤ ∀HLJ' + (∀-R_ms) + (rs)`. -/
theorem forallHlj'RsRules_le_forallHlj'AllRMsRsRules :
    forallHlj'RsRules ≤ forallHlj'AllRMsRsRules := by
  simp [forallHlj'RsRules, forallHlj'AllRMsRsRules]

/-- Subsystem inclusion `∀HLJ' + (ls) ≤ ∀HLJ' + (∀-R_ms) + (ls)`. -/
theorem forallHlj'LsRules_le_forallHlj'AllRMsLsRules :
    forallHlj'LsRules ≤ forallHlj'AllRMsLsRules := by
  simp [forallHlj'LsRules, forallHlj'AllRMsLsRules]

/-- Subsystem inclusion `∀HLJ ≤ ∀HLJ + (∀-R_ms) + (∃-L_m)`. -/
theorem forallHljRules_le_forallHljAllRMsExLMRules :
    forallHljRules ≤ forallHljAllRMsExLMRules := by
  simp [forallHljRules, forallHljAllRMsExLMRules]

/-- Subsystem inclusion `∀HLJ' ≤ ∀HLJ' + (∀-R_ms) + (∃-L_m)`. -/
theorem forallHlj'Rules_le_forallHlj'AllRMsExLMRules :
    forallHlj'Rules ≤ forallHlj'AllRMsExLMRules := by
  simp [forallHlj'Rules, forallHlj'AllRMsExLMRules]

/-- Subsystem inclusion `∀HLJ ≤ ∀HLJ' + (∀-R_sm)`. -/
theorem forallHljRules_le_forallHlj'AllRSmRules :
    forallHljRules ≤ forallHlj'AllRSmRules := by
  simp [forallHljRules, forallHlj'AllRSmRules]

/-- Subsystem inclusion `∀HLJ ≤ ∀HLJ' + (∀-R_mm) + (∃-L_m)`. -/
theorem forallHljRules_le_forallHlj'AllRMmExLMRules :
    forallHljRules ≤ forallHlj'AllRMmExLMRules := by
  simp [forallHljRules, forallHlj'AllRMmExLMRules]

/-- Classical first-order hypersequent calculus `HLK + Table 2` (`∀HLK` with Table 2 quantifier
rules). -/
def forallHlkBaseRules : FOHyperRules :=
  ⟨false, false, false, false, false, false, false, false, false⟩

/-- Full classical first-order hypersequent calculus `∀HLK` (`HLK` with classical multi-component
and multi-conclusion quantifier rules `(∀-R_ms)`, `(∃-L_m)`, `(∀-R_mm)`, `(∀-R_sm)`). -/
def forallHlkRules : FOHyperRules :=
  ⟨false, false, false, false, false, true, true, true, true⟩

/-- Subsystem inclusion `HLK + Table 2 ≤ ∀HLK`. -/
theorem forallHlkBaseRules_le_forallHlkRules : forallHlkBaseRules ≤ forallHlkRules := by
  simp [forallHlkBaseRules, forallHlkRules]

/-- Subsystem inclusion `∀HLJ' ≤ HLK + Table 2`. -/
theorem forallHlj'Rules_le_forallHlkBaseRules : forallHlj'Rules ≤ forallHlkBaseRules := by
  simp [forallHlj'Rules, forallHlkBaseRules]

/-- Subsystem inclusion `∀HLJ ≤ HLK + Table 2`. -/
theorem forallHljRules_le_forallHlkBaseRules : forallHljRules ≤ forallHlkBaseRules := by
  simp [forallHljRules, forallHlkBaseRules]

/-- Subsystem inclusion `∀HLJ' ≤ ∀HLK`. -/
theorem forallHlj'Rules_le_forallHlkRules : forallHlj'Rules ≤ forallHlkRules :=
  forallHlj'Rules_le_forallHlkBaseRules.trans forallHlkBaseRules_le_forallHlkRules

/-- Subsystem inclusion `∀HLJ ≤ ∀HLK`. -/
theorem forallHljRules_le_forallHlkRules : forallHljRules ≤ forallHlkRules :=
  forallHljRules_le_forallHlkBaseRules.trans forallHlkBaseRules_le_forallHlkRules

/-- Subsystem inclusion `∀HLJ' + (∀-R_mm) + (∃-L_m) ≤ ∀HLK`. -/
theorem forallHlj'AllRMmExLMRules_le_forallHlkRules :
    forallHlj'AllRMmExLMRules ≤ forallHlkRules := by
  simp [forallHlj'AllRMmExLMRules, forallHlkRules]

/-- Subsystem inclusion `∀HLJ' + (∀-R_mm) + (∃-L_m) ≤ ∀HLJ' + (∀-R_mm) + (∃-L_m) + (com)`. -/
theorem forallHlj'AllRMmExLMRules_le_forallHlj'AllRMmExLMComRules :
    forallHlj'AllRMmExLMRules ≤ forallHlj'AllRMmExLMComRules := by
  simp [forallHlj'AllRMmExLMRules, forallHlj'AllRMmExLMComRules]

/-- Subsystem inclusion `∀HLJ ≤ ∀HLJ' + (∀-R_mm) + (∃-L_m) + (com)`. -/
theorem forallHljRules_le_forallHlj'AllRMmExLMComRules :
    forallHljRules ≤ forallHlj'AllRMmExLMComRules :=
  forallHljRules_le_forallHlj'AllRMmExLMRules.trans
    forallHlj'AllRMmExLMRules_le_forallHlj'AllRMmExLMComRules

end RuleConfigs

/-! ### 3. First-Order Hypersequent Derivations and Structural Combinators -/

section Derivations

/-- Derivation trees in the first-order hypersequent calculus parameterized by
`r : FOHyperRules`. -/
inductive FOHyperDeriv {L : Language.{u, v}} {α : Type u'} (r : FOHyperRules) :
    FOHypersequent L α → Type max u v u' where
  /-- Identity axiom `φ ⇒ φ`. -/
  | id (φ : L.IntFormula α) : FOHyperDeriv r [([φ], [φ])]
  /-- Falsum axiom `⊥ ⇒ φ`. -/
  | bot (φ : L.IntFormula α) : FOHyperDeriv r [([.falsum], [φ])]
  /-- External weakening `(ew)`. -/
  | ew (S : FOSequent L α) {G : FOHypersequent L α} :
      (r.singleConclusion = true → S.2.length ≤ 1) →
      FOHyperDeriv r G → FOHyperDeriv r (S :: G)
  /-- External contraction `(ec)`. -/
  | ec {S : FOSequent L α} {G : FOHypersequent L α} :
      FOHyperDeriv r (S :: S :: G) → FOHyperDeriv r (S :: G)
  /-- External exchange `(ee)`. -/
  | ee (G₁ : FOHypersequent L α) (S T : FOSequent L α) (G₂ : FOHypersequent L α) :
      FOHyperDeriv r (G₁ ++ S :: T :: G₂) → FOHyperDeriv r (G₁ ++ T :: S :: G₂)
  /-- Internal left weakening `(iw-L)`. -/
  | iwL (φ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      FOHyperDeriv r ((Γ, Δ) :: G) → FOHyperDeriv r ((φ :: Γ, Δ) :: G)
  /-- Internal right weakening `(iw-R)`. -/
  | iwR (ψ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      (r.singleConclusion = true → Δ = []) → FOHyperDeriv r ((Γ, Δ) :: G) →
      FOHyperDeriv r ((Γ, Δ ++ [ψ]) :: G)
  /-- Internal left contraction `(ic-L)`. -/
  | icL (φ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      FOHyperDeriv r ((φ :: φ :: Γ, Δ) :: G) → FOHyperDeriv r ((φ :: Γ, Δ) :: G)
  /-- Internal right contraction `(ic-R)`. -/
  | icR (ψ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      r.singleConclusion = false → FOHyperDeriv r ((Γ, Δ ++ [ψ, ψ]) :: G) →
      FOHyperDeriv r ((Γ, Δ ++ [ψ]) :: G)
  /-- Internal left exchange `(ie-L)`. -/
  | ieL (Γ₁ Γ₂ : List (L.IntFormula α)) (φ ψ : L.IntFormula α) {Δ : List (L.IntFormula α)}
      {G : FOHypersequent L α} : FOHyperDeriv r ((Γ₁ ++ φ :: ψ :: Γ₂, Δ) :: G) →
      FOHyperDeriv r ((Γ₁ ++ ψ :: φ :: Γ₂, Δ) :: G)
  /-- Internal right exchange `(ie-R)`. -/
  | ieR {Γ : List (L.IntFormula α)} (Δ₁ Δ₂ : List (L.IntFormula α)) (φ ψ : L.IntFormula α)
      {G : FOHypersequent L α} : r.singleConclusion = false →
      FOHyperDeriv r ((Γ, Δ₁ ++ φ :: ψ :: Δ₂) :: G) →
      FOHyperDeriv r ((Γ, Δ₁ ++ ψ :: φ :: Δ₂) :: G)
  /-- Cut rule `(cut)`. -/
  | cut (δ : L.IntFormula α) {Γ₀ Γ₁ Δ₀ Δ₁ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      (r.singleConclusion = true → Δ₀ = []) → FOHyperDeriv r ((Γ₀, Δ₀ ++ [δ]) :: G) →
      FOHyperDeriv r ((δ :: Γ₁, Δ₁) :: G) → FOHyperDeriv r ((Γ₀ ++ Γ₁, Δ₀ ++ Δ₁) :: G)
  /-- Left conjunction rule `(∧₁-L)`. -/
  | andL₁ (φ₁ φ₂ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      FOHyperDeriv r ((φ₁ :: Γ, Δ) :: G) → FOHyperDeriv r ((φ₁.and φ₂ :: Γ, Δ) :: G)
  /-- Left conjunction rule `(∧₂-L)`. -/
  | andL₂ (φ₁ φ₂ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      FOHyperDeriv r ((φ₂ :: Γ, Δ) :: G) → FOHyperDeriv r ((φ₁.and φ₂ :: Γ, Δ) :: G)
  /-- Right conjunction rule `(∧-R)`. -/
  | andR (φ₁ φ₂ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      (r.singleConclusion = true → Δ = []) → FOHyperDeriv r ((Γ, Δ ++ [φ₁]) :: G) →
      FOHyperDeriv r ((Γ, Δ ++ [φ₂]) :: G) → FOHyperDeriv r ((Γ, Δ ++ [φ₁.and φ₂]) :: G)
  /-- Left disjunction rule `(∨-L)`. -/
  | orL (φ₁ φ₂ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      FOHyperDeriv r ((φ₁ :: Γ, Δ) :: G) → FOHyperDeriv r ((φ₂ :: Γ, Δ) :: G) →
      FOHyperDeriv r ((φ₁.or φ₂ :: Γ, Δ) :: G)
  /-- Right disjunction rule `(∨₁-R)`. -/
  | orR₁ (φ₁ φ₂ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      (r.singleConclusion = true → Δ = []) → FOHyperDeriv r ((Γ, Δ ++ [φ₁]) :: G) →
      FOHyperDeriv r ((Γ, Δ ++ [φ₁.or φ₂]) :: G)
  /-- Right disjunction rule `(∨₂-R)`. -/
  | orR₂ (φ₁ φ₂ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      (r.singleConclusion = true → Δ = []) → FOHyperDeriv r ((Γ, Δ ++ [φ₂]) :: G) →
      FOHyperDeriv r ((Γ, Δ ++ [φ₁.or φ₂]) :: G)
  /-- Left implication rule `(→-L)`. -/
  | impL (φ ψ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      FOHyperDeriv r ((Γ, (if r.singleConclusion then [] else Δ) ++ [φ]) :: G) →
      FOHyperDeriv r ((ψ :: Γ, Δ) :: G) → FOHyperDeriv r ((φ.imp ψ :: Γ, Δ) :: G)
  /-- Right implication rule `(→-R)`. -/
  | impR (φ ψ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      (r.restrictedImpR = true ∨ r.singleConclusion = true → Δ = []) →
      FOHyperDeriv r ((φ :: Γ, Δ ++ [ψ]) :: G) → FOHyperDeriv r ((Γ, Δ ++ [φ.imp ψ]) :: G)
  /-- Universal left rule `(∀-L)`. -/
  | allL (φ : L.IntBoundedFormula α 1) (t : L.Term (α ⊕ Fin 0)) {Γ Δ : List (L.IntFormula α)}
      {G : FOHypersequent L α} :
      FOHyperDeriv r ((φ.substLast t :: Γ, Δ) :: G) → FOHyperDeriv r ((φ.all :: Γ, Δ) :: G)
  /-- Single-component single-conclusioned `∀`-right rule `(∀-R_ss)`. -/
  | allRSs [DecidableEq α] (x : α) (φ : L.IntFormula α) {Γ : List (L.IntFormula α)} :
      (∀ γ ∈ Γ, x ∉ γ.freeVarFinset) → FOHyperDeriv r [(Γ, [φ])] →
      FOHyperDeriv r [(Γ, [(φ.abstractVar x).all])]
  /-- Single-component `∃`-left rule `(∃-L_s)`. -/
  | exLs [DecidableEq α] (x : α) (φ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} :
      (∀ γ ∈ Γ, x ∉ γ.freeVarFinset) → (∀ δ ∈ Δ, x ∉ δ.freeVarFinset) →
      FOHyperDeriv r [(φ :: Γ, Δ)] → FOHyperDeriv r [((φ.abstractVar x).ex :: Γ, Δ)]
  /-- Existential right rule `(∃-R)`. -/
  | exR (φ : L.IntBoundedFormula α 1) (t : L.Term (α ⊕ Fin 0)) {Γ Δ : List (L.IntFormula α)}
      {G : FOHypersequent L α} :
      (r.singleConclusion = true → Δ = []) →
      FOHyperDeriv r ((Γ, Δ ++ [φ.substLast t]) :: G) → FOHyperDeriv r ((Γ, Δ ++ [φ.ex]) :: G)
  /-- Multi-component single-conclusioned `∀`-right rule `(∀-R_ms)`. -/
  | allRMs [DecidableEq α] (x : α) (φ : L.IntFormula α) {Γ : List (L.IntFormula α)}
      {G : FOHypersequent L α} :
      r.allowAllRMs = true → (∀ γ ∈ Γ, x ∉ γ.freeVarFinset) →
      (∀ S ∈ G, (∀ θ ∈ S.1, x ∉ θ.freeVarFinset) ∧ (∀ θ ∈ S.2, x ∉ θ.freeVarFinset)) →
      FOHyperDeriv r ((Γ, [φ]) :: G) → FOHyperDeriv r ((Γ, [(φ.abstractVar x).all]) :: G)
  /-- Multi-component `∃`-left rule `(∃-L_m)`. -/
  | exLM [DecidableEq α] (x : α) (φ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)}
      {G : FOHypersequent L α} :
      r.allowExLM = true → (∀ γ ∈ Γ, x ∉ γ.freeVarFinset) →
      (∀ δ ∈ Δ, x ∉ δ.freeVarFinset) →
      (∀ S ∈ G, (∀ θ ∈ S.1, x ∉ θ.freeVarFinset) ∧ (∀ θ ∈ S.2, x ∉ θ.freeVarFinset)) →
      FOHyperDeriv r ((φ :: Γ, Δ) :: G) → FOHyperDeriv r (((φ.abstractVar x).ex :: Γ, Δ) :: G)
  /-- Multi-component multi-conclusioned `∀`-right rule `(∀-R_mm)`. -/
  | allRMm [DecidableEq α] (x : α) (φ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)}
      {G : FOHypersequent L α} :
      r.allowAllRMm = true → r.singleConclusion = false →
      (∀ γ ∈ Γ, x ∉ γ.freeVarFinset) → (∀ δ ∈ Δ, x ∉ δ.freeVarFinset) →
      (∀ S ∈ G, (∀ θ ∈ S.1, x ∉ θ.freeVarFinset) ∧ (∀ θ ∈ S.2, x ∉ θ.freeVarFinset)) →
      FOHyperDeriv r ((Γ, Δ ++ [φ]) :: G) →
      FOHyperDeriv r ((Γ, Δ ++ [(φ.abstractVar x).all]) :: G)
  /-- Single-component multi-conclusioned `∀`-right rule `(∀-R_sm)`. -/
  | allRSm [DecidableEq α] (x : α) (φ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} :
      r.allowAllRSm = true → r.singleConclusion = false →
      (∀ γ ∈ Γ, x ∉ γ.freeVarFinset) → (∀ δ ∈ Δ, x ∉ δ.freeVarFinset) →
      FOHyperDeriv r [(Γ, Δ ++ [φ])] → FOHyperDeriv r [(Γ, Δ ++ [(φ.abstractVar x).all])]
  /-- Avron's communication rule `(com)`. -/
  | com (Γ Δ Γ' Δ' Θ Θ' : List (L.IntFormula α)) {G : FOHypersequent L α} :
      r.allowCom = true → FOHyperDeriv r ((Γ ++ Δ, Θ) :: G) →
      FOHyperDeriv r ((Γ' ++ Δ', Θ') :: G) →
      FOHyperDeriv r ((Γ ++ Δ', Θ) :: (Γ' ++ Δ, Θ') :: G)
  /-- Right split rule `(rs)`. -/
  | rs (Γ Δ₁ Δ₂ : List (L.IntFormula α)) {G : FOHypersequent L α} :
      r.allowRs = true → FOHyperDeriv r ((Γ, Δ₁ ++ Δ₂) :: G) →
      FOHyperDeriv r ((Γ, Δ₁) :: (Γ, Δ₂) :: G)
  /-- Left split rule `(ls)`. -/
  | ls (Γ₁ Γ₂ Δ : List (L.IntFormula α)) {G : FOHypersequent L α} :
      r.allowLs = true → FOHyperDeriv r ((Γ₁ ++ Γ₂, Δ) :: G) →
      FOHyperDeriv r ((Γ₁, Δ) :: (Γ₂, Δ) :: G)

/-- Provability of a first-order hypersequent `G` in rule configuration `r`. -/
def FOHyperProves {L : Language.{u, v}} {α : Type u'} (r : FOHyperRules)
    (G : FOHypersequent L α) : Prop :=
  Nonempty (FOHyperDeriv r G)

/-- Definitional unfolding of `FOHyperProves`. -/
lemma foHyperProves_def {L : Language.{u, v}} {α : Type u'} (r : FOHyperRules)
    (G : FOHypersequent L α) :
    FOHyperProves r G = Nonempty (FOHyperDeriv r G) := rfl

@[simp, grind =] theorem foHyperProves_iff {L : Language.{u, v}} {α : Type u'}
    {r : FOHyperRules} {G : FOHypersequent L α} :
    FOHyperProves r G ↔ Nonempty (FOHyperDeriv r G) := Iff.rfl

namespace FOHyperDeriv

variable {L : Language.{u, v}} {α : Type u'}

/-- Single-conclusion invariant: whenever `r.singleConclusion = true`, every component sequent
of a derivable hypersequent has succedent length at most `1`. -/
theorem singleConclusion_length_le_one {r : FOHyperRules} (hr : r.singleConclusion = true)
    {G : FOHypersequent L α} (d : FOHyperDeriv r G) : ∀ S ∈ G, S.2.length ≤ 1 := by
  induction d with
  | id _ | bot _ => simp
  | ew _ h _ ih =>
    intro T hT; rcases List.mem_cons.mp hT with rfl | hT'; exacts [h hr, ih T hT']
  | ec _ ih =>
    intro T hT; rcases List.mem_cons.mp hT with rfl | hT'
    exacts [ih _ List.mem_cons_self, ih T (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hT'))]
  | ee _ _ _ _ _ ih =>
    intro U hU; exact ih U (by simpa [List.mem_append, List.mem_cons, or_left_comm, or_assoc]
      using hU)
  | iwL _ _ ih | icL _ _ ih | ieL _ _ _ _ _ ih | andL₁ _ _ _ ih | andL₂ _ _ _ ih
  | allL _ _ _ ih =>
    intro T hT; have hhd := ih _ List.mem_cons_self
    rcases List.mem_cons.mp hT with rfl | hT'; exacts [hhd, ih T (List.mem_cons_of_mem _ hT')]
  | iwR _ h _ ih | andR _ _ h _ _ ih | orR₁ _ _ h _ ih | orR₂ _ _ h _ ih | exR _ _ h _ ih =>
    intro T hT; rcases List.mem_cons.mp hT with rfl | hT'
    exacts [by simp [h hr], ih T (List.mem_cons_of_mem _ hT')]
  | icR _ h _ _ | ieR _ _ _ _ h _ _ | allRMm _ _ _ h _ _ _ _
  | allRSm _ _ _ h _ _ _ => exact False.elim (Bool.false_ne_true (h.symm.trans hr))
  | cut _ h _ _ _ ih₂ =>
    intro T hT; have hhd := ih₂ _ List.mem_cons_self
    rcases List.mem_cons.mp hT with rfl | hT'
    exacts [by simpa [h hr] using hhd, ih₂ T (List.mem_cons_of_mem _ hT')]
  | orL _ _ _ _ ih₁ _ | impL _ _ _ _ _ ih₁ =>
    intro T hT; have hhd := ih₁ _ List.mem_cons_self
    rcases List.mem_cons.mp hT with rfl | hT'; exacts [hhd, ih₁ T (List.mem_cons_of_mem _ hT')]
  | impR _ _ h _ ih =>
    intro T hT; rcases List.mem_cons.mp hT with rfl | hT'
    exacts [by simp [h (Or.inr hr)], ih T (List.mem_cons_of_mem _ hT')]
  | allRSs _ _ _ _ =>
    intro T hT; rcases List.mem_cons.mp hT with rfl | hT'; exacts [by simp, by cases hT']
  | exLs _ _ _ _ _ ih =>
    intro T hT; have hhd := ih _ List.mem_cons_self
    rcases List.mem_cons.mp hT with rfl | hT'
    exacts [hhd, by cases hT']
  | allRMs _ _ _ _ _ _ ih =>
    intro T hT; rcases List.mem_cons.mp hT with rfl | hT'
    exacts [by simp, ih T (List.mem_cons_of_mem _ hT')]
  | exLM _ _ _ _ _ _ _ ih =>
    intro T hT; have hhd := ih _ List.mem_cons_self
    rcases List.mem_cons.mp hT with rfl | hT'; exacts [hhd, ih T (List.mem_cons_of_mem _ hT')]
  | com _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro T hT; have h₁ := ih₁ _ List.mem_cons_self; have h₂ := ih₂ _ List.mem_cons_self
    rcases List.mem_cons.mp hT with rfl | hT'
    · exact h₁
    · rcases List.mem_cons.mp hT' with rfl | hT''
      exacts [h₂, ih₁ T (List.mem_cons_of_mem _ hT'')]
  | rs _ _ _ _ _ ih =>
    intro T hT; have hlen := ih _ List.mem_cons_self; simp only [List.length_append] at hlen
    rcases List.mem_cons.mp hT with rfl | hT'
    · exact le_trans (Nat.le_add_right _ _) hlen
    · rcases List.mem_cons.mp hT' with rfl | hT''
      exacts [le_trans (Nat.le_add_left _ _) hlen, ih T (List.mem_cons_of_mem _ hT'')]
  | ls _ _ _ _ _ ih =>
    intro T hT; have hhd := ih _ List.mem_cons_self
    rcases List.mem_cons.mp hT with rfl | hT'
    · exact hhd
    · rcases List.mem_cons.mp hT' with rfl | hT''
      exacts [hhd, ih T (List.mem_cons_of_mem _ hT'')]

/-- Equality transport on `FOHyperDeriv`. -/
def cast {r : FOHyperRules} {G₁ G₂ : FOHypersequent L α} (h : G₁ = G₂)
    (d : FOHyperDeriv r G₁) : FOHyperDeriv r G₂ := h ▸ d

/-- Antecedent equality transport on the head sequent of `FOHyperDeriv`. -/
def castHeadL {r : FOHyperRules} {Γ₁ Γ₂ Δ : List (L.IntFormula α)} {G : FOHypersequent L α}
    (h : Γ₁ = Γ₂) (d : FOHyperDeriv r ((Γ₁, Δ) :: G)) :
    FOHyperDeriv r ((Γ₂, Δ) :: G) := h ▸ d

/-- Succedent equality transport on the head sequent of `FOHyperDeriv`. -/
def castHeadR {r : FOHyperRules} {Γ Δ₁ Δ₂ : List (L.IntFormula α)} {G : FOHypersequent L α}
    (h : Δ₁ = Δ₂) (d : FOHyperDeriv r ((Γ, Δ₁) :: G)) :
    FOHyperDeriv r ((Γ, Δ₂) :: G) := h ▸ d

/-- Splits a list `l` at a witness `x ∈ l` in `Type _` using classical decidability. -/
noncomputable def splitAtMem {β : Type _} : ∀ (l : List β) {x : β}, x ∈ l →
    Σ' (a b : List β), l = a ++ x :: b
  | [], _, h => nomatch h
  | y :: l, x, h => by
    classical
    exact if hxy : x = y then ⟨[], l, congrArg (· :: l) hxy.symm⟩
    else let ⟨a, b, heq⟩ := splitAtMem l (List.mem_of_ne_of_mem hxy h)
         ⟨y :: a, b, congrArg (y :: ·) heq⟩

/-- Moves an element `x` leftward across a sublist `a` via adjacent swaps. -/
def moveLeftGen {β : Type _} {F : List β → Type _}
    (swap : ∀ pre post y x, F (pre ++ y :: x :: post) → F (pre ++ x :: y :: post))
    (pre : List β) : ∀ (a b : List β) (x : β), F (pre ++ (a ++ x :: b)) → F (pre ++ x :: (a ++ b))
  | [], _, _, d => d
  | y :: a, b, x, d =>
    have d1 : F ((pre ++ [y]) ++ x :: (a ++ b)) :=
      moveLeftGen swap (pre ++ [y]) a b x (by simpa [List.append_assoc] using d)
    swap pre (a ++ b) y x (by simpa [List.append_assoc] using d1)

/-- Transports `F (pre ++ l₁)` to `F (pre ++ l₂)` along any `List.Perm l₁ l₂`. -/
noncomputable def permTransport {β : Type _} {F : List β → Type _}
    (swap : ∀ pre post y x, F (pre ++ y :: x :: post) → F (pre ++ x :: y :: post)) :
    ∀ (pre : List β) {l₁ l₂ : List β}, l₁.Perm l₂ → F (pre ++ l₁) → F (pre ++ l₂)
  | _, _, [], h, d => (List.perm_nil.mp h) ▸ d
  | pre, l₁, x :: l₂, h, d => by
    obtain ⟨a, b, ha⟩ := splitAtMem l₁ (h.symm.subset List.mem_cons_self)
    have d1 : F (pre ++ x :: (a ++ b)) := moveLeftGen swap pre a b x (ha ▸ d)
    have hperm : (a ++ b).Perm l₂ := (List.perm_cons x).mp (List.perm_middle.symm.trans (ha ▸ h))
    simpa [List.append_assoc] using
      permTransport swap (pre ++ [x]) hperm (by simpa [List.append_assoc] using d1)

/-- Permutes the components of a derivable first-order hypersequent. -/
noncomputable def permHyper {r : FOHyperRules} {G₁ G₂ : FOHypersequent L α} (h : G₁.Perm G₂)
    (d : FOHyperDeriv r G₁) : FOHyperDeriv r G₂ :=
  permTransport (F := FOHyperDeriv r) (fun pre post y x d' ↦ .ee pre y x post d') [] h d

/-- Permutes the antecedent of the head sequent. -/
noncomputable def permL {r : FOHyperRules} {Γ₁ Γ₂ Δ : List (L.IntFormula α)}
    {G : FOHypersequent L α} (h : Γ₁.Perm Γ₂) (d : FOHyperDeriv r ((Γ₁, Δ) :: G)) :
    FOHyperDeriv r ((Γ₂, Δ) :: G) :=
  permTransport (F := fun Γ ↦ FOHyperDeriv r ((Γ, Δ) :: G))
    (fun pre post y x d' ↦ .ieL pre post y x d') [] h d

/-- Permutes the succedent of the head sequent when `r.singleConclusion = false`. -/
noncomputable def permR {r : FOHyperRules} (hr : r.singleConclusion = false)
    {Γ Δ₁ Δ₂ : List (L.IntFormula α)} {G : FOHypersequent L α} (h : Δ₁.Perm Δ₂)
    (d : FOHyperDeriv r ((Γ, Δ₁) :: G)) : FOHyperDeriv r ((Γ, Δ₂) :: G) :=
  permTransport (F := fun Δ ↦ FOHyperDeriv r ((Γ, Δ) :: G))
    (fun pre post y x d' ↦ .ieR pre post y x hr d') [] h d

/-- Prepends a list of formulas `Γ₁` to the head antecedent via `iwL`. -/
def weakLList {r : FOHyperRules} (Γ₁ : List (L.IntFormula α)) {Γ₂ Δ : List (L.IntFormula α)}
    {G : FOHypersequent L α} (d : FOHyperDeriv r ((Γ₂, Δ) :: G)) :
    FOHyperDeriv r ((Γ₁ ++ Γ₂, Δ) :: G) :=
  match Γ₁ with | [] => d | φ :: Γ₁ => .iwL φ (weakLList Γ₁ d)

/-- Appends a list of formulas `Γ₂` to the head antecedent via `weakLList` and `permL`. -/
noncomputable def weakLSuffix {r : FOHyperRules} (Γ₂ : List (L.IntFormula α))
    {Γ₁ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} (d : FOHyperDeriv r ((Γ₁, Δ) :: G)) :
    FOHyperDeriv r ((Γ₁ ++ Γ₂, Δ) :: G) := permL List.perm_append_comm (weakLList Γ₂ d)

/-- Appends a list of formulas `Δ₂` to the head succedent when `r.singleConclusion = false`. -/
def weakRSuffix {r : FOHyperRules} (hr : r.singleConclusion = false) {Γ : List (L.IntFormula α)} :
    ∀ {Δ₁ : List (L.IntFormula α)} (Δ₂ : List (L.IntFormula α)) {G : FOHypersequent L α},
    FOHyperDeriv r ((Γ, Δ₁) :: G) → FOHyperDeriv r ((Γ, Δ₁ ++ Δ₂) :: G)
  | _, [], _, d => castHeadR (by simp) d
  | _, ψ :: Δ₂, _, d => castHeadR (by simp) (weakRSuffix hr Δ₂ (.iwR ψ (by simp [hr]) d))

/-- Prepends a list of formulas `Δ₁` to the head succedent when `r.singleConclusion = false`. -/
noncomputable def weakRList {r : FOHyperRules} (hr : r.singleConclusion = false)
    (Δ₁ : List (L.IntFormula α)) {Γ Δ₂ : List (L.IntFormula α)} {G : FOHypersequent L α}
    (d : FOHyperDeriv r ((Γ, Δ₂) :: G)) : FOHyperDeriv r ((Γ, Δ₁ ++ Δ₂) :: G) :=
  permR hr List.perm_append_comm (weakRSuffix hr Δ₁ d)

/-- External weakening prepending a list of component sequents `H`. -/
def ewList {r : FOHyperRules} (H : FOHypersequent L α) {G : FOHypersequent L α}
    (hH : r.singleConclusion = true → ∀ S ∈ H, S.2.length ≤ 1)
    (d : FOHyperDeriv r G) : FOHyperDeriv r (H ++ G) :=
  match H with
  | [] => d
  | S :: H => .ew S (fun hr ↦ hH hr S List.mem_cons_self)
      (ewList H (fun hr T hT ↦ hH hr T (List.mem_cons_of_mem S hT)) d)

/-- External weakening appending a side hypersequent `G` after a singleton `[S]`. -/
noncomputable def ewSingleton {r : FOHyperRules} {S : FOSequent L α} (G : FOHypersequent L α)
    (hG : r.singleConclusion = true → ∀ T ∈ G, T.2.length ≤ 1)
    (d : FOHyperDeriv r [S]) : FOHyperDeriv r (S :: G) :=
  permHyper List.perm_append_comm (ewList G hG d)

/-- Subsystem monotonicity: any derivation in `r₁` yields a derivation in `r₂` when `r₁ ≤ r₂`. -/
noncomputable def mono {r₁ r₂ : FOHyperRules} (hle : r₁ ≤ r₂) {G : FOHypersequent L α} :
    FOHyperDeriv r₁ G → FOHyperDeriv r₂ G
  | .id φ => .id φ
  | .bot φ => .bot φ
  | .ew S h d => .ew S (fun h₂ ↦ h (hle.1 h₂)) (d.mono hle)
  | .ec d => .ec (d.mono hle)
  | .ee G₁ S T G₂ d => .ee G₁ S T G₂ (d.mono hle)
  | .iwL φ d => .iwL φ (d.mono hle)
  | .iwR ψ h d => .iwR ψ (fun h₂ ↦ h (hle.1 h₂)) (d.mono hle)
  | .icL φ d => .icL φ (d.mono hle)
  | .icR ψ h d => .icR ψ (by cases hr₂ : r₂.singleConclusion with
      | false => rfl | true => exact False.elim (Bool.false_ne_true (h.symm.trans (hle.1 hr₂))))
      (d.mono hle)
  | .ieL Γ₁ Γ₂ φ ψ d => .ieL Γ₁ Γ₂ φ ψ (d.mono hle)
  | .ieR Δ₁ Δ₂ φ ψ h d => .ieR Δ₁ Δ₂ φ ψ (by cases hr₂ : r₂.singleConclusion with
      | false => rfl | true => exact False.elim (Bool.false_ne_true (h.symm.trans (hle.1 hr₂))))
      (d.mono hle)
  | .cut δ h d₁ d₂ => .cut δ (fun h₂ ↦ h (hle.1 h₂)) (d₁.mono hle) (d₂.mono hle)
  | .andL₁ φ₁ φ₂ d => .andL₁ φ₁ φ₂ (d.mono hle)
  | .andL₂ φ₁ φ₂ d => .andL₂ φ₁ φ₂ (d.mono hle)
  | .andR φ₁ φ₂ h d₁ d₂ => .andR φ₁ φ₂ (fun h₂ ↦ h (hle.1 h₂)) (d₁.mono hle) (d₂.mono hle)
  | .orL φ₁ φ₂ d₁ d₂ => .orL φ₁ φ₂ (d₁.mono hle) (d₂.mono hle)
  | .orR₁ φ₁ φ₂ h d => .orR₁ φ₁ φ₂ (fun h₂ ↦ h (hle.1 h₂)) (d.mono hle)
  | .orR₂ φ₁ φ₂ h d => .orR₂ φ₁ φ₂ (fun h₂ ↦ h (hle.1 h₂)) (d.mono hle)
  | .impL φ ψ (Δ := Δ) d₁ d₂ => by
    have d₁' := d₁.mono hle; have d₂' := d₂.mono hle
    cases hr₁ : r₁.singleConclusion <;> cases hr₂ : r₂.singleConclusion
    · simp only [hr₁, Bool.false_eq_true, ↓reduceIte] at d₁'
      exact .impL φ ψ (by simpa [hr₂] using d₁') d₂'
    · exact False.elim (Bool.false_ne_true (hr₁.symm.trans (hle.1 hr₂)))
    · simp only [hr₁, ↓reduceIte, List.nil_append] at d₁'
      exact .impL φ ψ (by simpa [hr₂] using weakRList hr₂ Δ d₁') d₂'
    · simp only [hr₁, ↓reduceIte] at d₁'; exact .impL φ ψ (by simpa [hr₂] using d₁') d₂'
  | .impR φ ψ h d => .impR φ ψ (fun h₂ ↦ h (h₂.elim (fun hr ↦ Or.inl (hle.2.1 hr))
      (fun hs ↦ Or.inr (hle.1 hs)))) (d.mono hle)
  | .allL φ t d => .allL φ t (d.mono hle)
  | @FOHyperDeriv.allRSs _ _ _ inst x φ _ hΓ d =>
    @FOHyperDeriv.allRSs _ _ _ inst x φ _ hΓ (d.mono hle)
  | @FOHyperDeriv.exLs _ _ _ inst x φ _ _ hΓ hΔ d =>
    @FOHyperDeriv.exLs _ _ _ inst x φ _ _ hΓ hΔ (d.mono hle)
  | .exR φ t h d => .exR φ t (fun h₂ ↦ h (hle.1 h₂)) (d.mono hle)
  | @FOHyperDeriv.allRMs _ _ _ inst x φ _ _ hr hΓ hG d =>
    @FOHyperDeriv.allRMs _ _ _ inst x φ _ _ (hle.2.2.2.2.2.1 hr) hΓ hG (d.mono hle)
  | @FOHyperDeriv.exLM _ _ _ inst x φ _ _ _ hr hΓ hΔ hG d =>
    @FOHyperDeriv.exLM _ _ _ inst x φ _ _ _ (hle.2.2.2.2.2.2.1 hr) hΓ hΔ hG (d.mono hle)
  | @FOHyperDeriv.allRMm _ _ _ inst x φ _ _ _ hr hsc hΓ hΔ hG d =>
    @FOHyperDeriv.allRMm _ _ _ inst x φ _ _ _ (hle.2.2.2.2.2.2.2.1 hr)
      (by cases hr₂ : r₂.singleConclusion with
        | false => rfl | true => exact False.elim (Bool.false_ne_true (hsc.symm.trans (hle.1 hr₂))))
      hΓ hΔ hG (d.mono hle)
  | @FOHyperDeriv.allRSm _ _ _ inst x φ _ _ hr hsc hΓ hΔ d =>
    @FOHyperDeriv.allRSm _ _ _ inst x φ _ _ (hle.2.2.2.2.2.2.2.2 hr)
      (by cases hr₂ : r₂.singleConclusion with
        | false => rfl | true => exact False.elim (Bool.false_ne_true (hsc.symm.trans (hle.1 hr₂))))
      hΓ hΔ (d.mono hle)
  | .com Γ Δ Γ' Δ' Θ Θ' h d₁ d₂ =>
    .com Γ Δ Γ' Δ' Θ Θ' (hle.2.2.1 h) (d₁.mono hle) (d₂.mono hle)
  | .rs Γ Δ₁ Δ₂ h d => .rs Γ Δ₁ Δ₂ (hle.2.2.2.1 h) (d.mono hle)
  | .ls Γ₁ Γ₂ Δ h d => .ls Γ₁ Γ₂ Δ (hle.2.2.2.2.1 h) (d.mono hle)

/-- Implication inversion via cut: `[] ⇒ [φ → ψ]` yields `[φ] ⇒ [ψ]` in any calculus `r`. -/
noncomputable def cutImp {r : FOHyperRules} {φ ψ : L.IntFormula α}
    (d : FOHyperDeriv r [([], [φ.imp ψ])]) : FOHyperDeriv r [([φ], [ψ])] := by
  have dL : FOHyperDeriv r [([φ], (if r.singleConclusion then [] else [ψ]) ++ [φ])] := by
    cases hr : r.singleConclusion; exacts [weakRList hr [ψ] (.id φ), .id φ]
  exact castHeadL (by simp) (.cut (φ.imp ψ) (Γ₀ := []) (Γ₁ := [φ]) (Δ₀ := []) (Δ₁ := [ψ])
    (fun _ ↦ rfl) d (.impL φ ψ dL (.ieL [] [] φ ψ (.iwL φ (.id ψ)))))

/-- Admissibility of modus ponens in any first-order hypersequent calculus `r`. -/
noncomputable def mp {r : FOHyperRules} {φ ψ : L.IntFormula α}
    (d₁ : FOHyperDeriv r [([], [φ.imp ψ])]) (d₂ : FOHyperDeriv r [([], [φ])]) :
    FOHyperDeriv r [([], [ψ])] := by
  have d₂' : FOHyperDeriv r [([], (if r.singleConclusion then [] else [ψ]) ++ [φ])] := by
    cases hr : r.singleConclusion; exacts [weakRList hr [ψ] d₂, d₂]
  exact .cut (φ.imp ψ) (Γ₀ := []) (Γ₁ := []) (Δ₀ := []) (Δ₁ := [ψ]) (fun _ ↦ rfl) d₁
    (.impL φ ψ d₂' (.id ψ))

/-- Derived identity `Γ ⇒ [φ]` whenever `φ ∈ Γ`. -/
noncomputable def idMemL {r : FOHyperRules} {φ : L.IntFormula α} :
    ∀ {Γ : List (L.IntFormula α)}, φ ∈ Γ → FOHyperDeriv r [(Γ, [φ])]
  | [], h => nomatch h
  | ψ :: Γ, h => by
    classical
    exact if hEq : φ = ψ then castHeadL (congrArg (· :: Γ) hEq) (weakLSuffix Γ (.id φ))
      else .iwL ψ (idMemL (List.mem_of_ne_of_mem hEq h))

/-- `openVar` convenience constructor for `(∀-R_ss)`. -/
def allRSsOpenVar [DecidableEq α] {r : FOHyperRules} (x : α) (φ : L.IntBoundedFormula α 1)
    {Γ : List (L.IntFormula α)} (hφ : x ∉ φ.freeVarFinset)
    (hΓ : ∀ γ ∈ Γ, x ∉ γ.freeVarFinset)
    (d : FOHyperDeriv r [(Γ, [φ.openVar x])]) : FOHyperDeriv r [(Γ, [φ.all])] :=
  IntBoundedFormula.abstractVar_openVar x φ hφ ▸ .allRSs x (φ.openVar x) hΓ d

/-- `openVar` convenience constructor for `(∃-L_s)`. -/
def exLsOpenVar [DecidableEq α] {r : FOHyperRules} (x : α) (φ : L.IntBoundedFormula α 1)
    {Γ Δ : List (L.IntFormula α)} (hφ : x ∉ φ.freeVarFinset)
    (hΓ : ∀ γ ∈ Γ, x ∉ γ.freeVarFinset) (hΔ : ∀ δ ∈ Δ, x ∉ δ.freeVarFinset)
    (d : FOHyperDeriv r [(φ.openVar x :: Γ, Δ)]) : FOHyperDeriv r [(φ.ex :: Γ, Δ)] :=
  IntBoundedFormula.abstractVar_openVar x φ hφ ▸ .exLs x (φ.openVar x) hΓ hΔ d

/-- `openVar` convenience constructor for `(∀-R_ms)`. -/
def allRMsOpenVar [DecidableEq α] {r : FOHyperRules} (x : α) (φ : L.IntBoundedFormula α 1)
    {Γ : List (L.IntFormula α)} {G : FOHypersequent L α} (hr : r.allowAllRMs = true)
    (hφ : x ∉ φ.freeVarFinset) (hΓ : ∀ γ ∈ Γ, x ∉ γ.freeVarFinset)
    (hG : ∀ S ∈ G, (∀ θ ∈ S.1, x ∉ θ.freeVarFinset) ∧ (∀ θ ∈ S.2, x ∉ θ.freeVarFinset))
    (d : FOHyperDeriv r ((Γ, [φ.openVar x]) :: G)) : FOHyperDeriv r ((Γ, [φ.all]) :: G) :=
  IntBoundedFormula.abstractVar_openVar x φ hφ ▸ .allRMs x (φ.openVar x) hr hΓ hG d

/-- `openVar` convenience constructor for `(∃-L_m)`. -/
def exLMOpenVar [DecidableEq α] {r : FOHyperRules} (x : α) (φ : L.IntBoundedFormula α 1)
    {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} (hr : r.allowExLM = true)
    (hφ : x ∉ φ.freeVarFinset) (hΓ : ∀ γ ∈ Γ, x ∉ γ.freeVarFinset)
    (hΔ : ∀ δ ∈ Δ, x ∉ δ.freeVarFinset)
    (hG : ∀ S ∈ G, (∀ θ ∈ S.1, x ∉ θ.freeVarFinset) ∧ (∀ θ ∈ S.2, x ∉ θ.freeVarFinset))
    (d : FOHyperDeriv r ((φ.openVar x :: Γ, Δ) :: G)) : FOHyperDeriv r ((φ.ex :: Γ, Δ) :: G) :=
  IntBoundedFormula.abstractVar_openVar x φ hφ ▸ .exLM x (φ.openVar x) hr hΓ hΔ hG d

end FOHyperDeriv

/-- Monotonicity of `FOHyperProves` under `r₁ ≤ r₂`. -/
theorem FOHyperProves.mono {L : Language.{u, v}} {α : Type u'} {r₁ r₂ : FOHyperRules}
    (hle : r₁ ≤ r₂) {G : FOHypersequent L α} (h : FOHyperProves r₁ G) : FOHyperProves r₂ G :=
  h.elim fun d ↦ ⟨d.mono hle⟩

/-- First-order hypersequent derivations in `r` from a single hypersequent assumption leaf `H`. -/
inductive FOHyperDerivFrom {L : Language.{u, v}} {α : Type u'} (r : FOHyperRules)
    (H : FOHypersequent L α) : FOHypersequent L α → Type max u v u' where
  /-- Assumption leaf `H`. -/
  | assm : FOHyperDerivFrom r H H
  /-- Identity axiom `φ ⇒ φ`. -/
  | id (φ : L.IntFormula α) : FOHyperDerivFrom r H [([φ], [φ])]
  /-- Falsum axiom `⊥ ⇒ φ`. -/
  | bot (φ : L.IntFormula α) : FOHyperDerivFrom r H [([.falsum], [φ])]
  /-- External weakening `(ew)`. -/
  | ew (S : FOSequent L α) {G : FOHypersequent L α} :
      (r.singleConclusion = true → S.2.length ≤ 1) →
      FOHyperDerivFrom r H G → FOHyperDerivFrom r H (S :: G)
  /-- External contraction `(ec)`. -/
  | ec {S : FOSequent L α} {G : FOHypersequent L α} :
      FOHyperDerivFrom r H (S :: S :: G) → FOHyperDerivFrom r H (S :: G)
  /-- External exchange `(ee)`. -/
  | ee (G₁ : FOHypersequent L α) (S T : FOSequent L α) (G₂ : FOHypersequent L α) :
      FOHyperDerivFrom r H (G₁ ++ S :: T :: G₂) → FOHyperDerivFrom r H (G₁ ++ T :: S :: G₂)
  /-- Internal left weakening `(iw-L)`. -/
  | iwL (φ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      FOHyperDerivFrom r H ((Γ, Δ) :: G) → FOHyperDerivFrom r H ((φ :: Γ, Δ) :: G)
  /-- Internal right weakening `(iw-R)`. -/
  | iwR (ψ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      (r.singleConclusion = true → Δ = []) → FOHyperDerivFrom r H ((Γ, Δ) :: G) →
      FOHyperDerivFrom r H ((Γ, Δ ++ [ψ]) :: G)
  /-- Internal left contraction `(ic-L)`. -/
  | icL (φ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      FOHyperDerivFrom r H ((φ :: φ :: Γ, Δ) :: G) → FOHyperDerivFrom r H ((φ :: Γ, Δ) :: G)
  /-- Internal right contraction `(ic-R)`. -/
  | icR (ψ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      r.singleConclusion = false → FOHyperDerivFrom r H ((Γ, Δ ++ [ψ, ψ]) :: G) →
      FOHyperDerivFrom r H ((Γ, Δ ++ [ψ]) :: G)
  /-- Internal left exchange `(ie-L)`. -/
  | ieL (Γ₁ Γ₂ : List (L.IntFormula α)) (φ ψ : L.IntFormula α) {Δ : List (L.IntFormula α)}
      {G : FOHypersequent L α} : FOHyperDerivFrom r H ((Γ₁ ++ φ :: ψ :: Γ₂, Δ) :: G) →
      FOHyperDerivFrom r H ((Γ₁ ++ ψ :: φ :: Γ₂, Δ) :: G)
  /-- Internal right exchange `(ie-R)`. -/
  | ieR {Γ : List (L.IntFormula α)} (Δ₁ Δ₂ : List (L.IntFormula α)) (φ ψ : L.IntFormula α)
      {G : FOHypersequent L α} : r.singleConclusion = false →
      FOHyperDerivFrom r H ((Γ, Δ₁ ++ φ :: ψ :: Δ₂) :: G) →
      FOHyperDerivFrom r H ((Γ, Δ₁ ++ ψ :: φ :: Δ₂) :: G)
  /-- Cut rule `(cut)`. -/
  | cut (δ : L.IntFormula α) {Γ₀ Γ₁ Δ₀ Δ₁ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      (r.singleConclusion = true → Δ₀ = []) → FOHyperDerivFrom r H ((Γ₀, Δ₀ ++ [δ]) :: G) →
      FOHyperDerivFrom r H ((δ :: Γ₁, Δ₁) :: G) →
      FOHyperDerivFrom r H ((Γ₀ ++ Γ₁, Δ₀ ++ Δ₁) :: G)
  /-- Left conjunction rule `(∧₁-L)`. -/
  | andL₁ (φ₁ φ₂ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      FOHyperDerivFrom r H ((φ₁ :: Γ, Δ) :: G) → FOHyperDerivFrom r H ((φ₁.and φ₂ :: Γ, Δ) :: G)
  /-- Left conjunction rule `(∧₂-L)`. -/
  | andL₂ (φ₁ φ₂ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      FOHyperDerivFrom r H ((φ₂ :: Γ, Δ) :: G) → FOHyperDerivFrom r H ((φ₁.and φ₂ :: Γ, Δ) :: G)
  /-- Right conjunction rule `(∧-R)`. -/
  | andR (φ₁ φ₂ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      (r.singleConclusion = true → Δ = []) → FOHyperDerivFrom r H ((Γ, Δ ++ [φ₁]) :: G) →
      FOHyperDerivFrom r H ((Γ, Δ ++ [φ₂]) :: G) →
      FOHyperDerivFrom r H ((Γ, Δ ++ [φ₁.and φ₂]) :: G)
  /-- Left disjunction rule `(∨-L)`. -/
  | orL (φ₁ φ₂ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      FOHyperDerivFrom r H ((φ₁ :: Γ, Δ) :: G) → FOHyperDerivFrom r H ((φ₂ :: Γ, Δ) :: G) →
      FOHyperDerivFrom r H ((φ₁.or φ₂ :: Γ, Δ) :: G)
  /-- Right disjunction rule `(∨₁-R)`. -/
  | orR₁ (φ₁ φ₂ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      (r.singleConclusion = true → Δ = []) → FOHyperDerivFrom r H ((Γ, Δ ++ [φ₁]) :: G) →
      FOHyperDerivFrom r H ((Γ, Δ ++ [φ₁.or φ₂]) :: G)
  /-- Right disjunction rule `(∨₂-R)`. -/
  | orR₂ (φ₁ φ₂ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      (r.singleConclusion = true → Δ = []) → FOHyperDerivFrom r H ((Γ, Δ ++ [φ₂]) :: G) →
      FOHyperDerivFrom r H ((Γ, Δ ++ [φ₁.or φ₂]) :: G)
  /-- Left implication rule `(→-L)`. -/
  | impL (φ ψ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      FOHyperDerivFrom r H ((Γ, (if r.singleConclusion then [] else Δ) ++ [φ]) :: G) →
      FOHyperDerivFrom r H ((ψ :: Γ, Δ) :: G) → FOHyperDerivFrom r H ((φ.imp ψ :: Γ, Δ) :: G)
  /-- Right implication rule `(→-R)`. -/
  | impR (φ ψ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} {G : FOHypersequent L α} :
      (r.restrictedImpR = true ∨ r.singleConclusion = true → Δ = []) →
      FOHyperDerivFrom r H ((φ :: Γ, Δ ++ [ψ]) :: G) →
      FOHyperDerivFrom r H ((Γ, Δ ++ [φ.imp ψ]) :: G)
  /-- Universal left rule `(∀-L)`. -/
  | allL (φ : L.IntBoundedFormula α 1) (t : L.Term (α ⊕ Fin 0)) {Γ Δ : List (L.IntFormula α)}
      {G : FOHypersequent L α} :
      FOHyperDerivFrom r H ((φ.substLast t :: Γ, Δ) :: G) →
      FOHyperDerivFrom r H ((φ.all :: Γ, Δ) :: G)
  /-- Single-component single-conclusioned `∀`-right rule `(∀-R_ss)`. -/
  | allRSs [DecidableEq α] (x : α) (φ : L.IntFormula α) {Γ : List (L.IntFormula α)} :
      (∀ γ ∈ Γ, x ∉ γ.freeVarFinset) → FOHyperDerivFrom r H [(Γ, [φ])] →
      FOHyperDerivFrom r H [(Γ, [(φ.abstractVar x).all])]
  /-- Single-component `∃`-left rule `(∃-L_s)`. -/
  | exLs [DecidableEq α] (x : α) (φ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} :
      (∀ γ ∈ Γ, x ∉ γ.freeVarFinset) → (∀ δ ∈ Δ, x ∉ δ.freeVarFinset) →
      FOHyperDerivFrom r H [(φ :: Γ, Δ)] → FOHyperDerivFrom r H [((φ.abstractVar x).ex :: Γ, Δ)]
  /-- Existential right rule `(∃-R)`. -/
  | exR (φ : L.IntBoundedFormula α 1) (t : L.Term (α ⊕ Fin 0)) {Γ Δ : List (L.IntFormula α)}
      {G : FOHypersequent L α} :
      (r.singleConclusion = true → Δ = []) →
      FOHyperDerivFrom r H ((Γ, Δ ++ [φ.substLast t]) :: G) →
      FOHyperDerivFrom r H ((Γ, Δ ++ [φ.ex]) :: G)
  /-- Multi-component single-conclusioned `∀`-right rule `(∀-R_ms)`. -/
  | allRMs [DecidableEq α] (x : α) (φ : L.IntFormula α) {Γ : List (L.IntFormula α)}
      {G : FOHypersequent L α} :
      r.allowAllRMs = true → (∀ γ ∈ Γ, x ∉ γ.freeVarFinset) →
      (∀ S ∈ G, (∀ θ ∈ S.1, x ∉ θ.freeVarFinset) ∧ (∀ θ ∈ S.2, x ∉ θ.freeVarFinset)) →
      FOHyperDerivFrom r H ((Γ, [φ]) :: G) →
      FOHyperDerivFrom r H ((Γ, [(φ.abstractVar x).all]) :: G)
  /-- Multi-component `∃`-left rule `(∃-L_m)`. -/
  | exLM [DecidableEq α] (x : α) (φ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)}
      {G : FOHypersequent L α} :
      r.allowExLM = true → (∀ γ ∈ Γ, x ∉ γ.freeVarFinset) →
      (∀ δ ∈ Δ, x ∉ δ.freeVarFinset) →
      (∀ S ∈ G, (∀ θ ∈ S.1, x ∉ θ.freeVarFinset) ∧ (∀ θ ∈ S.2, x ∉ θ.freeVarFinset)) →
      FOHyperDerivFrom r H ((φ :: Γ, Δ) :: G) →
      FOHyperDerivFrom r H (((φ.abstractVar x).ex :: Γ, Δ) :: G)
  /-- Multi-component multi-conclusioned `∀`-right rule `(∀-R_mm)`. -/
  | allRMm [DecidableEq α] (x : α) (φ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)}
      {G : FOHypersequent L α} :
      r.allowAllRMm = true → r.singleConclusion = false →
      (∀ γ ∈ Γ, x ∉ γ.freeVarFinset) → (∀ δ ∈ Δ, x ∉ δ.freeVarFinset) →
      (∀ S ∈ G, (∀ θ ∈ S.1, x ∉ θ.freeVarFinset) ∧ (∀ θ ∈ S.2, x ∉ θ.freeVarFinset)) →
      FOHyperDerivFrom r H ((Γ, Δ ++ [φ]) :: G) →
      FOHyperDerivFrom r H ((Γ, Δ ++ [(φ.abstractVar x).all]) :: G)
  /-- Single-component multi-conclusioned `∀`-right rule `(∀-R_sm)`. -/
  | allRSm [DecidableEq α] (x : α) (φ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} :
      r.allowAllRSm = true → r.singleConclusion = false →
      (∀ γ ∈ Γ, x ∉ γ.freeVarFinset) → (∀ δ ∈ Δ, x ∉ δ.freeVarFinset) →
      FOHyperDerivFrom r H [(Γ, Δ ++ [φ])] →
      FOHyperDerivFrom r H [(Γ, Δ ++ [(φ.abstractVar x).all])]
  /-- Avron's communication rule `(com)`. -/
  | com (Γ Δ Γ' Δ' Θ Θ' : List (L.IntFormula α)) {G : FOHypersequent L α} :
      r.allowCom = true → FOHyperDerivFrom r H ((Γ ++ Δ, Θ) :: G) →
      FOHyperDerivFrom r H ((Γ' ++ Δ', Θ') :: G) →
      FOHyperDerivFrom r H ((Γ ++ Δ', Θ) :: (Γ' ++ Δ, Θ') :: G)
  /-- Right split rule `(rs)`. -/
  | rs (Γ Δ₁ Δ₂ : List (L.IntFormula α)) {G : FOHypersequent L α} :
      r.allowRs = true → FOHyperDerivFrom r H ((Γ, Δ₁ ++ Δ₂) :: G) →
      FOHyperDerivFrom r H ((Γ, Δ₁) :: (Γ, Δ₂) :: G)
  /-- Left split rule `(ls)`. -/
  | ls (Γ₁ Γ₂ Δ : List (L.IntFormula α)) {G : FOHypersequent L α} :
      r.allowLs = true → FOHyperDerivFrom r H ((Γ₁ ++ Γ₂, Δ) :: G) →
      FOHyperDerivFrom r H ((Γ₁, Δ) :: (Γ₂, Δ) :: G)

namespace FOHyperDerivFrom

variable {L : Language.{u, v}} {α : Type u'}

/-- Succedent equality transport on the head sequent of `FOHyperDerivFrom`. -/
def castHeadR {r : FOHyperRules} {H : FOHypersequent L α} {Γ Δ₁ Δ₂ : List (L.IntFormula α)}
    {G : FOHypersequent L α} (h : Δ₁ = Δ₂) (d : FOHyperDerivFrom r H ((Γ, Δ₁) :: G)) :
    FOHyperDerivFrom r H ((Γ, Δ₂) :: G) := h ▸ d

/-- Permutes the succedent of the head sequent in `FOHyperDerivFrom` when
`r.singleConclusion = false`. -/
noncomputable def permR {r : FOHyperRules} (hr : r.singleConclusion = false)
    {H : FOHypersequent L α} {Γ Δ₁ Δ₂ : List (L.IntFormula α)} {G : FOHypersequent L α}
    (h : Δ₁.Perm Δ₂) (d : FOHyperDerivFrom r H ((Γ, Δ₁) :: G)) :
    FOHyperDerivFrom r H ((Γ, Δ₂) :: G) :=
  FOHyperDeriv.permTransport (F := fun Δ ↦ FOHyperDerivFrom r H ((Γ, Δ) :: G))
    (fun pre post y x d' ↦ .ieR pre post y x hr d') [] h d

/-- Appends a list of formulas `Δ₂` to the head succedent in `FOHyperDerivFrom` when
`r.singleConclusion = false`. -/
def weakRSuffix {r : FOHyperRules} (hr : r.singleConclusion = false) {H : FOHypersequent L α}
    {Γ : List (L.IntFormula α)} : ∀ {Δ₁ : List (L.IntFormula α)} (Δ₂ : List (L.IntFormula α))
    {G : FOHypersequent L α},
    FOHyperDerivFrom r H ((Γ, Δ₁) :: G) → FOHyperDerivFrom r H ((Γ, Δ₁ ++ Δ₂) :: G)
  | _, [], _, d => castHeadR (by simp) d
  | _, ψ :: Δ₂, _, d => castHeadR (by simp) (weakRSuffix hr Δ₂ (.iwR ψ (by simp [hr]) d))

/-- Prepends a list of formulas `Δ₁` to the head succedent in `FOHyperDerivFrom` when
`r.singleConclusion = false`. -/
noncomputable def weakRList {r : FOHyperRules} (hr : r.singleConclusion = false)
    {H : FOHypersequent L α} (Δ₁ : List (L.IntFormula α)) {Γ Δ₂ : List (L.IntFormula α)}
    {G : FOHypersequent L α} (d : FOHyperDerivFrom r H ((Γ, Δ₂) :: G)) :
    FOHyperDerivFrom r H ((Γ, Δ₁ ++ Δ₂) :: G) :=
  permR hr List.perm_append_comm (weakRSuffix hr Δ₁ d)

/-- Subsystem monotonicity for derivations from an assumption `H`. -/
noncomputable def mono {r₁ r₂ : FOHyperRules} (hle : r₁ ≤ r₂) {H G : FOHypersequent L α} :
    FOHyperDerivFrom r₁ H G → FOHyperDerivFrom r₂ H G
  | .assm => .assm
  | .id φ => .id φ
  | .bot φ => .bot φ
  | .ew S h d => .ew S (fun h₂ ↦ h (hle.1 h₂)) (d.mono hle)
  | .ec d => .ec (d.mono hle)
  | .ee G₁ S T G₂ d => .ee G₁ S T G₂ (d.mono hle)
  | .iwL φ d => .iwL φ (d.mono hle)
  | .iwR ψ h d => .iwR ψ (fun h₂ ↦ h (hle.1 h₂)) (d.mono hle)
  | .icL φ d => .icL φ (d.mono hle)
  | .icR ψ h d => .icR ψ (by cases hr₂ : r₂.singleConclusion with
      | false => rfl | true => exact False.elim (Bool.false_ne_true (h.symm.trans (hle.1 hr₂))))
      (d.mono hle)
  | .ieL Γ₁ Γ₂ φ ψ d => .ieL Γ₁ Γ₂ φ ψ (d.mono hle)
  | .ieR Δ₁ Δ₂ φ ψ h d => .ieR Δ₁ Δ₂ φ ψ (by cases hr₂ : r₂.singleConclusion with
      | false => rfl | true => exact False.elim (Bool.false_ne_true (h.symm.trans (hle.1 hr₂))))
      (d.mono hle)
  | .cut δ h d₁ d₂ => .cut δ (fun h₂ ↦ h (hle.1 h₂)) (d₁.mono hle) (d₂.mono hle)
  | .andL₁ φ₁ φ₂ d => .andL₁ φ₁ φ₂ (d.mono hle)
  | .andL₂ φ₁ φ₂ d => .andL₂ φ₁ φ₂ (d.mono hle)
  | .andR φ₁ φ₂ h d₁ d₂ => .andR φ₁ φ₂ (fun h₂ ↦ h (hle.1 h₂)) (d₁.mono hle) (d₂.mono hle)
  | .orL φ₁ φ₂ d₁ d₂ => .orL φ₁ φ₂ (d₁.mono hle) (d₂.mono hle)
  | .orR₁ φ₁ φ₂ h d => .orR₁ φ₁ φ₂ (fun h₂ ↦ h (hle.1 h₂)) (d.mono hle)
  | .orR₂ φ₁ φ₂ h d => .orR₂ φ₁ φ₂ (fun h₂ ↦ h (hle.1 h₂)) (d.mono hle)
  | .impL φ ψ (Δ := Δ) d₁ d₂ => by
    have d₁' := d₁.mono hle; have d₂' := d₂.mono hle
    cases hr₁ : r₁.singleConclusion <;> cases hr₂ : r₂.singleConclusion
    · simp only [hr₁, Bool.false_eq_true, ↓reduceIte] at d₁'
      exact .impL φ ψ (by simpa [hr₂] using d₁') d₂'
    · exact False.elim (Bool.false_ne_true (hr₁.symm.trans (hle.1 hr₂)))
    · simp only [hr₁, ↓reduceIte, List.nil_append] at d₁'
      exact .impL φ ψ (by simpa [hr₂] using weakRList hr₂ Δ d₁') d₂'
    · simp only [hr₁, ↓reduceIte] at d₁'; exact .impL φ ψ (by simpa [hr₂] using d₁') d₂'
  | .impR φ ψ h d => .impR φ ψ (fun h₂ ↦ h (h₂.elim (fun hr ↦ Or.inl (hle.2.1 hr))
      (fun hs ↦ Or.inr (hle.1 hs)))) (d.mono hle)
  | .allL φ t d => .allL φ t (d.mono hle)
  | @FOHyperDerivFrom.allRSs _ _ _ _ inst x φ _ hΓ d =>
    @FOHyperDerivFrom.allRSs _ _ _ _ inst x φ _ hΓ (d.mono hle)
  | @FOHyperDerivFrom.exLs _ _ _ _ inst x φ _ _ hΓ hΔ d =>
    @FOHyperDerivFrom.exLs _ _ _ _ inst x φ _ _ hΓ hΔ (d.mono hle)
  | .exR φ t h d => .exR φ t (fun h₂ ↦ h (hle.1 h₂)) (d.mono hle)
  | @FOHyperDerivFrom.allRMs _ _ _ _ inst x φ _ _ hr hΓ hG d =>
    @FOHyperDerivFrom.allRMs _ _ _ _ inst x φ _ _ (hle.2.2.2.2.2.1 hr) hΓ hG (d.mono hle)
  | @FOHyperDerivFrom.exLM _ _ _ _ inst x φ _ _ _ hr hΓ hΔ hG d =>
    @FOHyperDerivFrom.exLM _ _ _ _ inst x φ _ _ _ (hle.2.2.2.2.2.2.1 hr) hΓ hΔ hG (d.mono hle)
  | @FOHyperDerivFrom.allRMm _ _ _ _ inst x φ _ _ _ hr hsc hΓ hΔ hG d =>
    @FOHyperDerivFrom.allRMm _ _ _ _ inst x φ _ _ _ (hle.2.2.2.2.2.2.2.1 hr)
      (by cases hr₂ : r₂.singleConclusion with
        | false => rfl | true => exact False.elim (Bool.false_ne_true (hsc.symm.trans (hle.1 hr₂))))
      hΓ hΔ hG (d.mono hle)
  | @FOHyperDerivFrom.allRSm _ _ _ _ inst x φ _ _ hr hsc hΓ hΔ d =>
    @FOHyperDerivFrom.allRSm _ _ _ _ inst x φ _ _ (hle.2.2.2.2.2.2.2.2 hr)
      (by cases hr₂ : r₂.singleConclusion with
        | false => rfl | true => exact False.elim (Bool.false_ne_true (hsc.symm.trans (hle.1 hr₂))))
      hΓ hΔ (d.mono hle)
  | .com Γ Δ Γ' Δ' Θ Θ' h d₁ d₂ =>
    .com Γ Δ Γ' Δ' Θ Θ' (hle.2.2.1 h) (d₁.mono hle) (d₂.mono hle)
  | .rs Γ Δ₁ Δ₂ h d => .rs Γ Δ₁ Δ₂ (hle.2.2.2.1 h) (d.mono hle)
  | .ls Γ₁ Γ₂ Δ h d => .ls Γ₁ Γ₂ Δ (hle.2.2.2.2.1 h) (d.mono hle)

/-- Plugs a closed derivation `dh : FOHyperDeriv r H` into every assumption leaf of
`d : FOHyperDerivFrom r H G` to obtain a closed derivation `FOHyperDeriv r G`. -/
def plug {r : FOHyperRules} {H : FOHypersequent L α} (dh : FOHyperDeriv r H) :
    ∀ {G : FOHypersequent L α}, FOHyperDerivFrom r H G → FOHyperDeriv r G
  | _, .assm => dh
  | _, .id φ => .id φ
  | _, .bot φ => .bot φ
  | _, .ew S h d => .ew S h (plug dh d)
  | _, .ec d => .ec (plug dh d)
  | _, .ee G₁ S T G₂ d => .ee G₁ S T G₂ (plug dh d)
  | _, .iwL φ d => .iwL φ (plug dh d)
  | _, .iwR ψ h d => .iwR ψ h (plug dh d)
  | _, .icL φ d => .icL φ (plug dh d)
  | _, .icR ψ h d => .icR ψ h (plug dh d)
  | _, .ieL Γ₁ Γ₂ φ ψ d => .ieL Γ₁ Γ₂ φ ψ (plug dh d)
  | _, .ieR Δ₁ Δ₂ φ ψ h d => .ieR Δ₁ Δ₂ φ ψ h (plug dh d)
  | _, .cut δ h d₁ d₂ => .cut δ h (plug dh d₁) (plug dh d₂)
  | _, .andL₁ φ₁ φ₂ d => .andL₁ φ₁ φ₂ (plug dh d)
  | _, .andL₂ φ₁ φ₂ d => .andL₂ φ₁ φ₂ (plug dh d)
  | _, .andR φ₁ φ₂ h d₁ d₂ => .andR φ₁ φ₂ h (plug dh d₁) (plug dh d₂)
  | _, .orL φ₁ φ₂ d₁ d₂ => .orL φ₁ φ₂ (plug dh d₁) (plug dh d₂)
  | _, .orR₁ φ₁ φ₂ h d => .orR₁ φ₁ φ₂ h (plug dh d)
  | _, .orR₂ φ₁ φ₂ h d => .orR₂ φ₁ φ₂ h (plug dh d)
  | _, .impL φ ψ d₁ d₂ => .impL φ ψ (plug dh d₁) (plug dh d₂)
  | _, .impR φ ψ h d => .impR φ ψ h (plug dh d)
  | _, .allL φ t d => .allL φ t (plug dh d)
  | _, @FOHyperDerivFrom.allRSs _ _ _ _ inst x φ _ hΓ d =>
    @FOHyperDeriv.allRSs _ _ _ inst x φ _ hΓ (plug dh d)
  | _, @FOHyperDerivFrom.exLs _ _ _ _ inst x φ _ _ hΓ hΔ d =>
    @FOHyperDeriv.exLs _ _ _ inst x φ _ _ hΓ hΔ (plug dh d)
  | _, .exR φ t h d => .exR φ t h (plug dh d)
  | _, @FOHyperDerivFrom.allRMs _ _ _ _ inst x φ _ _ hr hΓ hG d =>
    @FOHyperDeriv.allRMs _ _ _ inst x φ _ _ hr hΓ hG (plug dh d)
  | _, @FOHyperDerivFrom.exLM _ _ _ _ inst x φ _ _ _ hr hΓ hΔ hG d =>
    @FOHyperDeriv.exLM _ _ _ inst x φ _ _ _ hr hΓ hΔ hG (plug dh d)
  | _, @FOHyperDerivFrom.allRMm _ _ _ _ inst x φ _ _ _ hr hsc hΓ hΔ hG d =>
    @FOHyperDeriv.allRMm _ _ _ inst x φ _ _ _ hr hsc hΓ hΔ hG (plug dh d)
  | _, @FOHyperDerivFrom.allRSm _ _ _ _ inst x φ _ _ hr hsc hΓ hΔ d =>
    @FOHyperDeriv.allRSm _ _ _ inst x φ _ _ hr hsc hΓ hΔ (plug dh d)
  | _, .com Γ Δ Γ' Δ' Θ Θ' h d₁ d₂ => .com Γ Δ Γ' Δ' Θ Θ' h (plug dh d₁) (plug dh d₂)
  | _, .rs Γ Δ₁ Δ₂ h d => .rs Γ Δ₁ Δ₂ h (plug dh d)
  | _, .ls Γ₁ Γ₂ Δ h d => .ls Γ₁ Γ₂ Δ h (plug dh d)

end FOHyperDerivFrom

end Derivations

end Papers.arxiv_2109_09591
