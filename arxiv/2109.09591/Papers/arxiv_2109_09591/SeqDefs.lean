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

public import Papers.arxiv_2109_09591.Defs

/-!
# First-Order Sequent Calculi (`∀LJ`, `∀LJ'`, `∀LJ' + (∀-R_sm)`) and Complexity Measures

First-order Gentzen/Maehara sequent calculus configurations (`FOSeqRules`), derivation trees
(`FOSeqDeriv`), subsystem ordering, proof-complexity measures (`steps`, `weight`, `formulaCount`,
`symSize`), structural combinators, and embeddings into first-order hypersequent calculi from
Sections 3 and 4 of *Hypersequent Calculi for Intermediate Predicate Logics* (`arXiv:2109.09591v1`).

## Main declarations

- `Papers.arxiv_2109_09591.FOSeqRules`, `Papers.arxiv_2109_09591.forallLjRules`,
  `Papers.arxiv_2109_09591.forallLj'Rules`,
  `Papers.arxiv_2109_09591.forallLj'AllRSmRules`: first-order sequent calculus configurations
  and subsystem orderings.
- `Papers.arxiv_2109_09591.FOSeqDeriv`, `Papers.arxiv_2109_09591.FOSeqProves`,
  `Papers.arxiv_2109_09591.FOSeqDeriv.castR`, `Papers.arxiv_2109_09591.FOSeqDeriv.permR`,
  `Papers.arxiv_2109_09591.FOSeqDeriv.weakRSuffix`,
  `Papers.arxiv_2109_09591.FOSeqDeriv.weakRList`, `Papers.arxiv_2109_09591.FOSeqDeriv.mono`,
  `Papers.arxiv_2109_09591.FOSeqProves.mono`,
  `Papers.arxiv_2109_09591.FOSeqDeriv.toFOHyperDeriv`: first-order sequent derivations,
  structural combinators, subsystem monotonicity, and embeddings into `FOHyperDeriv`.
- `Papers.arxiv_2109_09591.foTermSymSize`, `Papers.arxiv_2109_09591.foFormulaSymSize`,
  `Papers.arxiv_2109_09591.FOSequent.formulaCount`, `Papers.arxiv_2109_09591.FOSequent.symSize`,
  `Papers.arxiv_2109_09591.FOSeqDeriv.steps`, `Papers.arxiv_2109_09591.FOSeqDeriv.weight`,
  `Papers.arxiv_2109_09591.FOSeqDeriv.formulaCount`,
  `Papers.arxiv_2109_09591.FOSeqDeriv.symSize`,
  `Papers.arxiv_2109_09591.FOHyperDeriv.steps`,
  `Papers.arxiv_2109_09591.FOHyperDeriv.weight`,
  `Papers.arxiv_2109_09591.FOHyperDeriv.formulaCount`,
  `Papers.arxiv_2109_09591.FOHyperDeriv.symSize`: proof-complexity measures for Theorem 3.4 and
  Section 4 proof extraction.

## Source correspondence

- `proc.tex` (`arXiv:2109.09591v1`):
  - Section 3 (``): `∀LJ`, `∀LJ'`, and complexity measures in Theorem 3.4
    (``).
  - Section 4 (``): `∀LJ' + (∀-R_sm)` (`forallLj'AllRSmRules`) and its
    hypersequent embedding (`FOSeqDeriv.toFOHyperDeriv`).

## Formalization Notes

`FOSeqDeriv.ieL`, `FOSeqDeriv.andL₁`/`andL₂`, and `FOSeqDeriv.allRSm` incorporate the standard
exchange, side-context, and eigenvariable freshness rules noted in
`README.md#formalization-notes`.
-/

@[expose] public section

universe u u' v

namespace Papers.arxiv_2109_09591

open FirstOrder FirstOrder.Language

/-! ### 1. First-Order Sequent Rule Configurations -/

section SeqRuleConfigs

/-- Configuration flags selecting a first-order Gentzen/Maehara sequent calculus subsystem. -/
@[ext]
structure FOSeqRules where
  /-- Restrict sequents to single-conclusion (`Δ.length ≤ 1`). -/
  singleConclusion : Bool
  /-- Restrict `(→-R)` to empty side succedent (`Δ = []`). -/
  restrictedImpR : Bool
  /-- Enable the single-component multi-conclusioned `∀`-right rule `(∀-R_sm)`. -/
  allowAllRSm : Bool := false
  deriving DecidableEq

namespace FOSeqRules

/-- Subsystem ordering `r₁ ≤ r₂`: every rule available in `r₁` is available in `r₂`. -/
instance instLE : LE FOSeqRules where
  le r₁ r₂ :=
    (r₂.singleConclusion = true → r₁.singleConclusion = true) ∧
    (r₂.restrictedImpR = true → r₁.restrictedImpR = true) ∧
    (r₁.allowAllRSm = true → r₂.allowAllRSm = true)

@[simp, grind =] lemma le_iff {r₁ r₂ : FOSeqRules} :
    r₁ ≤ r₂ ↔
      (r₂.singleConclusion = true → r₁.singleConclusion = true) ∧
      (r₂.restrictedImpR = true → r₁.restrictedImpR = true) ∧
      (r₁.allowAllRSm = true → r₂.allowAllRSm = true) := Iff.rfl

/-- Partial order instance on `FOSeqRules`. -/
instance instPartialOrder : PartialOrder FOSeqRules where
  le_refl _ := ⟨id, id, id⟩
  le_trans _ _ _ h₁₂ h₂₃ :=
    ⟨fun h ↦ h₁₂.1 (h₂₃.1 h), fun h ↦ h₁₂.2.1 (h₂₃.2.1 h), fun h ↦ h₂₃.2.2 (h₁₂.2.2 h)⟩
  le_antisymm _ _ h₁₂ h₂₁ := by
    ext <;> apply Bool.eq_iff_iff.mpr
    exacts [⟨h₂₁.1, h₁₂.1⟩, ⟨h₂₁.2.1, h₁₂.2.1⟩, ⟨h₁₂.2.2, h₂₁.2.2⟩]

end FOSeqRules

/-- Gentzen's single-conclusion intuitionistic sequent calculus `∀LJ`. -/
def forallLjRules : FOSeqRules := ⟨true, true, false⟩

/-- Maehara's multi-conclusion intuitionistic sequent calculus `∀LJ'`. -/
def forallLj'Rules : FOSeqRules := ⟨false, true, false⟩

/-- Maehara's `∀LJ' + (∀-R_sm)` for `∀INT + CD`. -/
def forallLj'AllRSmRules : FOSeqRules := ⟨false, true, true⟩

/-- Classical sequent calculus `LK + Table 2` (`∀LK` with single-conclusion `(∀-R_ss)`). -/
def forallLkBaseRules : FOSeqRules := ⟨false, false, false⟩

/-- Gentzen's classical multi-conclusion sequent calculus `∀LK` (with `(∀-R_sm)`). -/
def forallLkRules : FOSeqRules := ⟨false, false, true⟩

/-- Subsystem inclusion `∀LJ ≤ ∀LJ'`. -/
theorem forallLjRules_le_forallLj'Rules : forallLjRules ≤ forallLj'Rules := by
  simp [forallLjRules, forallLj'Rules]

/-- Subsystem inclusion `∀LJ' ≤ ∀LJ' + (∀-R_sm)`. -/
theorem forallLj'Rules_le_forallLj'AllRSmRules : forallLj'Rules ≤ forallLj'AllRSmRules := by
  simp [forallLj'Rules, forallLj'AllRSmRules]

/-- Subsystem inclusion `∀LJ ≤ ∀LJ' + (∀-R_sm)`. -/
theorem forallLjRules_le_forallLj'AllRSmRules : forallLjRules ≤ forallLj'AllRSmRules :=
  forallLjRules_le_forallLj'Rules.trans forallLj'Rules_le_forallLj'AllRSmRules

/-- Subsystem inclusion `∀LJ' ≤ LK + Table 2`. -/
theorem forallLj'Rules_le_forallLkBaseRules : forallLj'Rules ≤ forallLkBaseRules := by
  simp [forallLj'Rules, forallLkBaseRules]

/-- Subsystem inclusion `LK + Table 2 ≤ ∀LK`. -/
theorem forallLkBaseRules_le_forallLkRules : forallLkBaseRules ≤ forallLkRules := by
  simp [forallLkBaseRules, forallLkRules]

/-- Subsystem inclusion `∀LJ' + (∀-R_sm) ≤ ∀LK`. -/
theorem forallLj'AllRSmRules_le_forallLkRules : forallLj'AllRSmRules ≤ forallLkRules := by
  simp [forallLj'AllRSmRules, forallLkRules]

/-- Subsystem inclusion `∀LJ ≤ ∀LK`. -/
theorem forallLjRules_le_forallLkRules : forallLjRules ≤ forallLkRules :=
  forallLjRules_le_forallLj'AllRSmRules.trans forallLj'AllRSmRules_le_forallLkRules

end SeqRuleConfigs

/-! ### 2. First-Order Sequent Derivations, Complexity, and Hypersequent Embeddings -/

section SeqDerivations

/-- Derivation trees in the first-order Gentzen/Maehara sequent calculus parameterized by
`r : FOSeqRules`. -/
inductive FOSeqDeriv {L : Language.{u, v}} {α : Type u'} (r : FOSeqRules) :
    FOSequent L α → Type max u v u' where
  /-- Identity axiom `φ ⇒ φ`. -/
  | id (φ : L.IntFormula α) : FOSeqDeriv r ([φ], [φ])
  /-- Falsum axiom `⊥ ⇒ φ`. -/
  | bot (φ : L.IntFormula α) : FOSeqDeriv r ([.falsum], [φ])
  /-- Internal left weakening `(iw-L)`. -/
  | iwL (φ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} :
      FOSeqDeriv r (Γ, Δ) → FOSeqDeriv r (φ :: Γ, Δ)
  /-- Internal right weakening `(iw-R)`. -/
  | iwR (ψ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} :
      (r.singleConclusion = true → Δ = []) → FOSeqDeriv r (Γ, Δ) →
      FOSeqDeriv r (Γ, Δ ++ [ψ])
  /-- Internal left contraction `(ic-L)`. -/
  | icL (φ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} :
      FOSeqDeriv r (φ :: φ :: Γ, Δ) → FOSeqDeriv r (φ :: Γ, Δ)
  /-- Internal right contraction `(ic-R)`. -/
  | icR (ψ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} :
      r.singleConclusion = false → FOSeqDeriv r (Γ, Δ ++ [ψ, ψ]) →
      FOSeqDeriv r (Γ, Δ ++ [ψ])
  /-- Internal left exchange `(ie-L)`. -/
  | ieL (Γ₁ Γ₂ : List (L.IntFormula α)) (φ ψ : L.IntFormula α) {Δ : List (L.IntFormula α)} :
      FOSeqDeriv r (Γ₁ ++ φ :: ψ :: Γ₂, Δ) → FOSeqDeriv r (Γ₁ ++ ψ :: φ :: Γ₂, Δ)
  /-- Internal right exchange `(ie-R)`. -/
  | ieR {Γ : List (L.IntFormula α)} (Δ₁ Δ₂ : List (L.IntFormula α)) (φ ψ : L.IntFormula α) :
      r.singleConclusion = false → FOSeqDeriv r (Γ, Δ₁ ++ φ :: ψ :: Δ₂) →
      FOSeqDeriv r (Γ, Δ₁ ++ ψ :: φ :: Δ₂)
  /-- Cut rule `(cut)`. -/
  | cut (δ : L.IntFormula α) {Γ₀ Γ₁ Δ₀ Δ₁ : List (L.IntFormula α)} :
      (r.singleConclusion = true → Δ₀ = []) → FOSeqDeriv r (Γ₀, Δ₀ ++ [δ]) →
      FOSeqDeriv r (δ :: Γ₁, Δ₁) → FOSeqDeriv r (Γ₀ ++ Γ₁, Δ₀ ++ Δ₁)
  /-- Left conjunction rule `(∧₁-L)`. -/
  | andL₁ (φ₁ φ₂ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} :
      FOSeqDeriv r (φ₁ :: Γ, Δ) → FOSeqDeriv r (φ₁.and φ₂ :: Γ, Δ)
  /-- Left conjunction rule `(∧₂-L)`. -/
  | andL₂ (φ₁ φ₂ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} :
      FOSeqDeriv r (φ₂ :: Γ, Δ) → FOSeqDeriv r (φ₁.and φ₂ :: Γ, Δ)
  /-- Right conjunction rule `(∧-R)`. -/
  | andR (φ₁ φ₂ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} :
      (r.singleConclusion = true → Δ = []) → FOSeqDeriv r (Γ, Δ ++ [φ₁]) →
      FOSeqDeriv r (Γ, Δ ++ [φ₂]) → FOSeqDeriv r (Γ, Δ ++ [φ₁.and φ₂])
  /-- Left disjunction rule `(∨-L)`. -/
  | orL (φ₁ φ₂ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} :
      FOSeqDeriv r (φ₁ :: Γ, Δ) → FOSeqDeriv r (φ₂ :: Γ, Δ) →
      FOSeqDeriv r (φ₁.or φ₂ :: Γ, Δ)
  /-- Right disjunction rule `(∨₁-R)`. -/
  | orR₁ (φ₁ φ₂ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} :
      (r.singleConclusion = true → Δ = []) → FOSeqDeriv r (Γ, Δ ++ [φ₁]) →
      FOSeqDeriv r (Γ, Δ ++ [φ₁.or φ₂])
  /-- Right disjunction rule `(∨₂-R)`. -/
  | orR₂ (φ₁ φ₂ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} :
      (r.singleConclusion = true → Δ = []) → FOSeqDeriv r (Γ, Δ ++ [φ₂]) →
      FOSeqDeriv r (Γ, Δ ++ [φ₁.or φ₂])
  /-- Left implication rule `(→-L)`. -/
  | impL (φ ψ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} :
      FOSeqDeriv r (Γ, (if r.singleConclusion then [] else Δ) ++ [φ]) →
      FOSeqDeriv r (ψ :: Γ, Δ) → FOSeqDeriv r (φ.imp ψ :: Γ, Δ)
  /-- Right implication rule `(→-R)`. -/
  | impR (φ ψ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} :
      (r.restrictedImpR = true ∨ r.singleConclusion = true → Δ = []) →
      FOSeqDeriv r (φ :: Γ, Δ ++ [ψ]) → FOSeqDeriv r (Γ, Δ ++ [φ.imp ψ])
  /-- Universal left rule `(∀-L)`. -/
  | allL (φ : L.IntBoundedFormula α 1) (t : L.Term (α ⊕ Fin 0)) {Γ Δ : List (L.IntFormula α)} :
      FOSeqDeriv r (φ.substLast t :: Γ, Δ) → FOSeqDeriv r (φ.all :: Γ, Δ)
  /-- Single-conclusioned `∀`-right rule `(∀-R_ss)`. -/
  | allRSs [DecidableEq α] (x : α) (φ : L.IntFormula α) {Γ : List (L.IntFormula α)} :
      (∀ γ ∈ Γ, x ∉ γ.freeVarFinset) → FOSeqDeriv r (Γ, [φ]) →
      FOSeqDeriv r (Γ, [(φ.abstractVar x).all])
  /-- Intuitionistic `∃`-left rule `(∃-L_s)`. -/
  | exLs [DecidableEq α] (x : α) (φ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} :
      (∀ γ ∈ Γ, x ∉ γ.freeVarFinset) → (∀ δ ∈ Δ, x ∉ δ.freeVarFinset) →
      FOSeqDeriv r (φ :: Γ, Δ) → FOSeqDeriv r ((φ.abstractVar x).ex :: Γ, Δ)
  /-- Existential right rule `(∃-R)`. -/
  | exR (φ : L.IntBoundedFormula α 1) (t : L.Term (α ⊕ Fin 0)) {Γ Δ : List (L.IntFormula α)} :
      (r.singleConclusion = true → Δ = []) → FOSeqDeriv r (Γ, Δ ++ [φ.substLast t]) →
      FOSeqDeriv r (Γ, Δ ++ [φ.ex])
  /-- Multi-conclusioned `∀`-right rule `(∀-R_sm)`. -/
  | allRSm [DecidableEq α] (x : α) (φ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)} :
      r.allowAllRSm = true → r.singleConclusion = false →
      (∀ γ ∈ Γ, x ∉ γ.freeVarFinset) → (∀ δ ∈ Δ, x ∉ δ.freeVarFinset) →
      FOSeqDeriv r (Γ, Δ ++ [φ]) → FOSeqDeriv r (Γ, Δ ++ [(φ.abstractVar x).all])

/-- Provability of a first-order sequent `S` in sequent rule configuration `r`. -/
def FOSeqProves {L : Language.{u, v}} {α : Type u'} (r : FOSeqRules)
    (S : FOSequent L α) : Prop :=
  Nonempty (FOSeqDeriv r S)

/-- Definitional unfolding of `FOSeqProves`. -/
lemma foSeqProves_def {L : Language.{u, v}} {α : Type u'} (r : FOSeqRules)
    (S : FOSequent L α) :
    FOSeqProves r S = Nonempty (FOSeqDeriv r S) := rfl

@[simp, grind =] theorem foSeqProves_iff {L : Language.{u, v}} {α : Type u'}
    {r : FOSeqRules} {S : FOSequent L α} :
    FOSeqProves r S ↔ Nonempty (FOSeqDeriv r S) := Iff.rfl

section ComplexityAndEmbedding

variable {L : Language.{u, v}} {α : Type u'}

/-- Symbol count of a first-order term `t`. -/
def foTermSymSize {γ : Type*} : L.Term γ → ℕ
  | .var _ => 1
  | .func _ ts => 1 + (List.ofFn fun i ↦ foTermSymSize (ts i)).sum

/-- Symbol count of an intuitionistic bounded formula `φ`. -/
def foFormulaSymSize : ∀ {n : ℕ}, L.IntBoundedFormula α n → ℕ
  | _, .falsum => 1
  | _, .rel _ ts => 1 + (List.ofFn fun i ↦ foTermSymSize (ts i)).sum
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ => foFormulaSymSize φ + foFormulaSymSize ψ + 1
  | _, .all φ | _, .ex φ => foFormulaSymSize φ + 1

/-- Number of formula occurrences in a first-order sequent `S = (Γ, Δ)`. -/
def FOSequent.formulaCount (S : FOSequent L α) : ℕ :=
  S.1.length + S.2.length

lemma FOSequent.formulaCount_def (S : FOSequent L α) :
    S.formulaCount = S.1.length + S.2.length := rfl

/-- Total symbol count of a first-order sequent `S = (Γ, Δ)`. -/
def FOSequent.symSize (S : FOSequent L α) : ℕ :=
  (S.1.map foFormulaSymSize).sum + (S.2.map foFormulaSymSize).sum

lemma FOSequent.symSize_def (S : FOSequent L α) :
    S.symSize = (S.1.map foFormulaSymSize).sum + (S.2.map foFormulaSymSize).sum := rfl

/-- Conclusion sequent of a derivation `d : FOSeqDeriv r S`. -/
@[simp] def FOSeqDeriv.concl {r : FOSeqRules} {S : FOSequent L α}
    (_ : FOSeqDeriv r S) : FOSequent L α := S

/-- Conclusion hypersequent of a derivation `d : FOHyperDeriv r G`. -/
@[simp] def FOHyperDeriv.concl {r : FOHyperRules} {G : FOHypersequent L α}
    (_ : FOHyperDeriv r G) : FOHypersequent L α := G

/-- Number of inference rule applications in a first-order sequent derivation (`0` for axioms). -/
@[simp] def FOSeqDeriv.steps : ∀ {r : FOSeqRules} {S : FOSequent L α}, FOSeqDeriv r S → ℕ
  | _, _, .id _ => 0
  | _, _, .bot _ => 0
  | _, _, .iwL _ d => d.steps + 1
  | _, _, .iwR _ _ d => d.steps + 1
  | _, _, .icL _ d => d.steps + 1
  | _, _, .icR _ _ d => d.steps + 1
  | _, _, .ieL _ _ _ _ d => d.steps + 1
  | _, _, .ieR _ _ _ _ _ d => d.steps + 1
  | _, _, .cut _ _ d₁ d₂ => d₁.steps + d₂.steps + 1
  | _, _, .andL₁ _ _ d => d.steps + 1
  | _, _, .andL₂ _ _ d => d.steps + 1
  | _, _, .andR _ _ _ d₁ d₂ => d₁.steps + d₂.steps + 1
  | _, _, .orL _ _ d₁ d₂ => d₁.steps + d₂.steps + 1
  | _, _, .orR₁ _ _ _ d => d.steps + 1
  | _, _, .orR₂ _ _ _ d => d.steps + 1
  | _, _, .impL _ _ d₁ d₂ => d₁.steps + d₂.steps + 1
  | _, _, .impR _ _ _ d => d.steps + 1
  | _, _, .allL _ _ d => d.steps + 1
  | _, _, @FOSeqDeriv.allRSs _ _ _ _ _ _ _ _ d => d.steps + 1
  | _, _, @FOSeqDeriv.exLs _ _ _ _ _ _ _ _ _ _ d => d.steps + 1
  | _, _, .exR _ _ _ d => d.steps + 1
  | _, _, @FOSeqDeriv.allRSm _ _ _ _ _ _ _ _ _ _ _ _ d => d.steps + 1

@[grind =] lemma FOSeqDeriv.steps_impL {r : FOSeqRules} (φ ψ : L.IntFormula α)
    {Γ Δ : List (L.IntFormula α)}
    (d₁ : FOSeqDeriv r (Γ, (if r.singleConclusion then [] else Δ) ++ [φ]))
    (d₂ : FOSeqDeriv r (ψ :: Γ, Δ)) :
    (FOSeqDeriv.impL φ ψ d₁ d₂).steps = d₁.steps + d₂.steps + 1 := by
  simp [FOSeqDeriv.steps]

/-- Additive sequent-weight complexity of a first-order sequent derivation. -/
@[simp] def FOSeqDeriv.weight (w : FOSequent L α → ℕ) :
    ∀ {r : FOSeqRules} {S : FOSequent L α}, FOSeqDeriv r S → ℕ
  | _, _, d@(.id _) => w d.concl
  | _, _, d@(.bot _) => w d.concl
  | _, _, d@(.iwL _ d₁) => w d.concl + d₁.weight w
  | _, _, d@(.iwR _ _ d₁) => w d.concl + d₁.weight w
  | _, _, d@(.icL _ d₁) => w d.concl + d₁.weight w
  | _, _, d@(.icR _ _ d₁) => w d.concl + d₁.weight w
  | _, _, d@(.ieL _ _ _ _ d₁) => w d.concl + d₁.weight w
  | _, _, d@(.ieR _ _ _ _ _ d₁) => w d.concl + d₁.weight w
  | _, _, d@(.cut _ _ d₁ d₂) => w d.concl + d₁.weight w + d₂.weight w
  | _, _, d@(.andL₁ _ _ d₁) => w d.concl + d₁.weight w
  | _, _, d@(.andL₂ _ _ d₁) => w d.concl + d₁.weight w
  | _, _, d@(.andR _ _ _ d₁ d₂) => w d.concl + d₁.weight w + d₂.weight w
  | _, _, d@(.orL _ _ d₁ d₂) => w d.concl + d₁.weight w + d₂.weight w
  | _, _, d@(.orR₁ _ _ _ d₁) => w d.concl + d₁.weight w
  | _, _, d@(.orR₂ _ _ _ d₁) => w d.concl + d₁.weight w
  | _, _, d@(.impL _ _ d₁ d₂) => w d.concl + d₁.weight w + d₂.weight w
  | _, _, d@(.impR _ _ _ d₁) => w d.concl + d₁.weight w
  | _, _, d@(.allL _ _ d₁) => w d.concl + d₁.weight w
  | _, _, d@(@FOSeqDeriv.allRSs _ _ _ _ _ _ _ _ d₁) => w d.concl + d₁.weight w
  | _, _, d@(@FOSeqDeriv.exLs _ _ _ _ _ _ _ _ _ _ d₁) => w d.concl + d₁.weight w
  | _, _, d@(.exR _ _ _ d₁) => w d.concl + d₁.weight w
  | _, _, d@(@FOSeqDeriv.allRSm _ _ _ _ _ _ _ _ _ _ _ _ d₁) => w d.concl + d₁.weight w

@[grind =] lemma FOSeqDeriv.weight_id (w : FOSequent L α → ℕ) {r : FOSeqRules}
    (φ : L.IntFormula α) : (FOSeqDeriv.id (r := r) φ).weight w = w ([φ], [φ]) := by
  simp [FOSeqDeriv.weight]

@[grind =] lemma FOSeqDeriv.weight_bot (w : FOSequent L α → ℕ) {r : FOSeqRules}
    (φ : L.IntFormula α) : (FOSeqDeriv.bot (r := r) φ).weight w = w ([.falsum], [φ]) := by
  simp [FOSeqDeriv.weight]

@[grind =] lemma FOSeqDeriv.weight_impL (w : FOSequent L α → ℕ) {r : FOSeqRules}
    (φ ψ : L.IntFormula α) {Γ Δ : List (L.IntFormula α)}
    (d₁ : FOSeqDeriv r (Γ, (if r.singleConclusion then [] else Δ) ++ [φ]))
    (d₂ : FOSeqDeriv r (ψ :: Γ, Δ)) :
    (FOSeqDeriv.impL φ ψ d₁ d₂).weight w = w (φ.imp ψ :: Γ, Δ) + d₁.weight w + d₂.weight w := by
  simp [FOSeqDeriv.weight]

/-- Total number of formula occurrences across all sequents in `d : FOSeqDeriv r S`. -/
def FOSeqDeriv.formulaCount {r : FOSeqRules} {S : FOSequent L α} (d : FOSeqDeriv r S) : ℕ :=
  d.weight FOSequent.formulaCount

lemma FOSeqDeriv.formulaCount_def {r : FOSeqRules} {S : FOSequent L α} (d : FOSeqDeriv r S) :
    d.formulaCount = d.weight FOSequent.formulaCount := rfl

/-- Total symbol count across all sequents in `d : FOSeqDeriv r S`. -/
def FOSeqDeriv.symSize {r : FOSeqRules} {S : FOSequent L α} (d : FOSeqDeriv r S) : ℕ :=
  d.weight FOSequent.symSize

lemma FOSeqDeriv.symSize_def {r : FOSeqRules} {S : FOSequent L α} (d : FOSeqDeriv r S) :
    d.symSize = d.weight FOSequent.symSize := rfl

/-- Number of inference rule applications in a first-order hypersequent derivation (`0` for
axioms). -/
@[simp] def FOHyperDeriv.steps : ∀ {r : FOHyperRules} {G : FOHypersequent L α}, FOHyperDeriv r G → ℕ
  | _, _, .id _ => 0
  | _, _, .bot _ => 0
  | _, _, .ew _ _ d => d.steps + 1
  | _, _, .ec d => d.steps + 1
  | _, _, .ee _ _ _ _ d => d.steps + 1
  | _, _, .iwL _ d => d.steps + 1
  | _, _, .iwR _ _ d => d.steps + 1
  | _, _, .icL _ d => d.steps + 1
  | _, _, .icR _ _ d => d.steps + 1
  | _, _, .ieL _ _ _ _ d => d.steps + 1
  | _, _, .ieR _ _ _ _ _ d => d.steps + 1
  | _, _, .cut _ _ d₁ d₂ => d₁.steps + d₂.steps + 1
  | _, _, .andL₁ _ _ d => d.steps + 1
  | _, _, .andL₂ _ _ d => d.steps + 1
  | _, _, .andR _ _ _ d₁ d₂ => d₁.steps + d₂.steps + 1
  | _, _, .orL _ _ d₁ d₂ => d₁.steps + d₂.steps + 1
  | _, _, .orR₁ _ _ _ d => d.steps + 1
  | _, _, .orR₂ _ _ _ d => d.steps + 1
  | _, _, .impL _ _ d₁ d₂ => d₁.steps + d₂.steps + 1
  | _, _, .impR _ _ _ d => d.steps + 1
  | _, _, .allL _ _ d => d.steps + 1
  | _, _, @FOHyperDeriv.allRSs _ _ _ _ _ _ _ _ d => d.steps + 1
  | _, _, @FOHyperDeriv.exLs _ _ _ _ _ _ _ _ _ _ d => d.steps + 1
  | _, _, .exR _ _ _ d => d.steps + 1
  | _, _, @FOHyperDeriv.allRMs _ _ _ _ _ _ _ _ _ _ _ d => d.steps + 1
  | _, _, @FOHyperDeriv.exLM _ _ _ _ _ _ _ _ _ _ _ _ _ d => d.steps + 1
  | _, _, @FOHyperDeriv.allRMm _ _ _ _ _ _ _ _ _ _ _ _ _ _ d => d.steps + 1
  | _, _, @FOHyperDeriv.allRSm _ _ _ _ _ _ _ _ _ _ _ _ d => d.steps + 1
  | _, _, .rs _ _ _ _ d => d.steps + 1
  | _, _, .ls _ _ _ _ d => d.steps + 1
  | _, _, .com _ _ _ _ _ _ _ d₁ d₂ => d₁.steps + d₂.steps + 1

/-- Additive sequent-weight complexity of a first-order hypersequent derivation. -/
@[simp] def FOHyperDeriv.weight (w : FOSequent L α → ℕ) :
    ∀ {r : FOHyperRules} {G : FOHypersequent L α}, FOHyperDeriv r G → ℕ
  | _, _, d@(.id _) => (d.concl.map w).sum
  | _, _, d@(.bot _) => (d.concl.map w).sum
  | _, _, d@(.ew _ _ d₁) => (d.concl.map w).sum + d₁.weight w
  | _, _, d@(.ec d₁) => (d.concl.map w).sum + d₁.weight w
  | _, _, d@(.ee _ _ _ _ d₁) => (d.concl.map w).sum + d₁.weight w
  | _, _, d@(.iwL _ d₁) => (d.concl.map w).sum + d₁.weight w
  | _, _, d@(.iwR _ _ d₁) => (d.concl.map w).sum + d₁.weight w
  | _, _, d@(.icL _ d₁) => (d.concl.map w).sum + d₁.weight w
  | _, _, d@(.icR _ _ d₁) => (d.concl.map w).sum + d₁.weight w
  | _, _, d@(.ieL _ _ _ _ d₁) => (d.concl.map w).sum + d₁.weight w
  | _, _, d@(.ieR _ _ _ _ _ d₁) => (d.concl.map w).sum + d₁.weight w
  | _, _, d@(.cut _ _ d₁ d₂) => (d.concl.map w).sum + d₁.weight w + d₂.weight w
  | _, _, d@(.andL₁ _ _ d₁) => (d.concl.map w).sum + d₁.weight w
  | _, _, d@(.andL₂ _ _ d₁) => (d.concl.map w).sum + d₁.weight w
  | _, _, d@(.andR _ _ _ d₁ d₂) => (d.concl.map w).sum + d₁.weight w + d₂.weight w
  | _, _, d@(.orL _ _ d₁ d₂) => (d.concl.map w).sum + d₁.weight w + d₂.weight w
  | _, _, d@(.orR₁ _ _ _ d₁) => (d.concl.map w).sum + d₁.weight w
  | _, _, d@(.orR₂ _ _ _ d₁) => (d.concl.map w).sum + d₁.weight w
  | _, _, d@(.impL _ _ d₁ d₂) => (d.concl.map w).sum + d₁.weight w + d₂.weight w
  | _, _, d@(.impR _ _ _ d₁) => (d.concl.map w).sum + d₁.weight w
  | _, _, d@(.allL _ _ d₁) => (d.concl.map w).sum + d₁.weight w
  | _, _, d@(@FOHyperDeriv.allRSs _ _ _ _ _ _ _ _ d₁) => (d.concl.map w).sum + d₁.weight w
  | _, _, d@(@FOHyperDeriv.exLs _ _ _ _ _ _ _ _ _ _ d₁) => (d.concl.map w).sum + d₁.weight w
  | _, _, d@(.exR _ _ _ d₁) => (d.concl.map w).sum + d₁.weight w
  | _, _, d@(@FOHyperDeriv.allRMs _ _ _ _ _ _ _ _ _ _ _ d₁) => (d.concl.map w).sum + d₁.weight w
  | _, _, d@(@FOHyperDeriv.exLM _ _ _ _ _ _ _ _ _ _ _ _ _ d₁) => (d.concl.map w).sum + d₁.weight w
  | _, _, d@(@FOHyperDeriv.allRMm _ _ _ _ _ _ _ _ _ _ _ _ _ _ d₁) =>
      (d.concl.map w).sum + d₁.weight w
  | _, _, d@(@FOHyperDeriv.allRSm _ _ _ _ _ _ _ _ _ _ _ _ d₁) => (d.concl.map w).sum + d₁.weight w
  | _, _, d@(.rs _ _ _ _ d₁) => (d.concl.map w).sum + d₁.weight w
  | _, _, d@(.ls _ _ _ _ d₁) => (d.concl.map w).sum + d₁.weight w
  | _, _, d@(.com _ _ _ _ _ _ _ d₁ d₂) => (d.concl.map w).sum + d₁.weight w + d₂.weight w

@[grind =] lemma FOHyperDeriv.weight_id (w : FOSequent L α → ℕ) {r : FOHyperRules}
    (φ : L.IntFormula α) : (FOHyperDeriv.id (r := r) φ).weight w = w ([φ], [φ]) := by
  simp [FOHyperDeriv.weight]

@[grind =] lemma FOHyperDeriv.weight_bot (w : FOSequent L α → ℕ) {r : FOHyperRules}
    (φ : L.IntFormula α) : (FOHyperDeriv.bot (r := r) φ).weight w = w ([.falsum], [φ]) := by
  simp [FOHyperDeriv.weight]

/-- Total number of formula occurrences across all hypersequents in `d : FOHyperDeriv r G`. -/
def FOHyperDeriv.formulaCount {r : FOHyperRules} {G : FOHypersequent L α}
    (d : FOHyperDeriv r G) : ℕ :=
  d.weight FOSequent.formulaCount

lemma FOHyperDeriv.formulaCount_def {r : FOHyperRules} {G : FOHypersequent L α}
    (d : FOHyperDeriv r G) :
    d.formulaCount = d.weight FOSequent.formulaCount := rfl

/-- Total symbol count across all hypersequents in `d : FOHyperDeriv r G`. -/
def FOHyperDeriv.symSize {r : FOHyperRules} {G : FOHypersequent L α} (d : FOHyperDeriv r G) : ℕ :=
  d.weight FOSequent.symSize

lemma FOHyperDeriv.symSize_def {r : FOHyperRules} {G : FOHypersequent L α} (d : FOHyperDeriv r G) :
    d.symSize = d.weight FOSequent.symSize := rfl

/-- Succedent equality transport on `FOSeqDeriv`. -/
def FOSeqDeriv.castR {r : FOSeqRules} {Γ Δ₁ Δ₂ : List (L.IntFormula α)}
    (h : Δ₁ = Δ₂) (d : FOSeqDeriv r (Γ, Δ₁)) : FOSeqDeriv r (Γ, Δ₂) := h ▸ d

@[simp, grind =] lemma FOSeqDeriv.castR_steps {r : FOSeqRules} {Γ Δ₁ Δ₂ : List (L.IntFormula α)}
    (h : Δ₁ = Δ₂) (d : FOSeqDeriv r (Γ, Δ₁)) : (d.castR h).steps = d.steps := by
  subst h; rfl

@[simp, grind =] lemma FOSeqDeriv.castR_weight (w : FOSequent L α → ℕ) {r : FOSeqRules}
    {Γ Δ₁ Δ₂ : List (L.IntFormula α)} (h : Δ₁ = Δ₂) (d : FOSeqDeriv r (Γ, Δ₁)) :
    (d.castR h).weight w = d.weight w := by
  subst h; rfl

/-- Permutes the succedent of a sequent derivation when `r.singleConclusion = false`. -/
noncomputable def FOSeqDeriv.permR {r : FOSeqRules} (hr : r.singleConclusion = false)
    {Γ Δ₁ Δ₂ : List (L.IntFormula α)} (h : Δ₁.Perm Δ₂)
    (d : FOSeqDeriv r (Γ, Δ₁)) : FOSeqDeriv r (Γ, Δ₂) :=
  FOHyperDeriv.permTransport (F := fun Δ ↦ FOSeqDeriv r (Γ, Δ))
    (fun pre post y x d' ↦ .ieR pre post y x hr d') [] h d

/-- Appends a list of formulas `Δ₂` to the succedent when `r.singleConclusion = false`. -/
def FOSeqDeriv.weakRSuffix {r : FOSeqRules} (hr : r.singleConclusion = false)
    {Γ : List (L.IntFormula α)} :
    ∀ {Δ₁ : List (L.IntFormula α)} (Δ₂ : List (L.IntFormula α)),
    FOSeqDeriv r (Γ, Δ₁) → FOSeqDeriv r (Γ, Δ₁ ++ Δ₂)
  | _, [], d => d.castR (by simp)
  | _, ψ :: Δ₂, d => (FOSeqDeriv.weakRSuffix hr Δ₂ (.iwR ψ (by simp [hr]) d)).castR (by simp)

/-- Prepends a list of formulas `Δ₁` to the succedent when `r.singleConclusion = false`. -/
noncomputable def FOSeqDeriv.weakRList {r : FOSeqRules} (hr : r.singleConclusion = false)
    (Δ₁ : List (L.IntFormula α)) {Γ Δ₂ : List (L.IntFormula α)}
    (d : FOSeqDeriv r (Γ, Δ₂)) : FOSeqDeriv r (Γ, Δ₁ ++ Δ₂) :=
  FOSeqDeriv.permR hr List.perm_append_comm (FOSeqDeriv.weakRSuffix hr Δ₁ d)

/-- Subsystem monotonicity for `FOSeqDeriv`: `r₁ ≤ r₂` lifts derivations from `r₁` to `r₂`. -/
noncomputable def FOSeqDeriv.mono {r₁ r₂ : FOSeqRules} (hle : r₁ ≤ r₂) {S : FOSequent L α} :
    FOSeqDeriv r₁ S → FOSeqDeriv r₂ S
  | .id φ => .id φ
  | .bot φ => .bot φ
  | .iwL φ d => .iwL φ (d.mono hle)
  | .iwR ψ h d => .iwR ψ (fun h₂ ↦ h (hle.1 h₂)) (d.mono hle)
  | .icL φ d => .icL φ (d.mono hle)
  | .icR ψ h d => .icR ψ (by cases hr₂ : r₂.singleConclusion with
      | false => rfl | true => exact absurd (h.symm.trans (hle.1 hr₂)) Bool.false_ne_true)
      (d.mono hle)
  | .ieL Γ₁ Γ₂ φ ψ d => .ieL Γ₁ Γ₂ φ ψ (d.mono hle)
  | .ieR Δ₁ Δ₂ φ ψ h d => .ieR Δ₁ Δ₂ φ ψ (by cases hr₂ : r₂.singleConclusion with
      | false => rfl | true => exact absurd (h.symm.trans (hle.1 hr₂)) Bool.false_ne_true)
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
    · exact absurd (hr₁.symm.trans (hle.1 hr₂)) Bool.false_ne_true
    · simp only [hr₁, ↓reduceIte, List.nil_append] at d₁'
      exact .impL φ ψ (by simpa [hr₂] using FOSeqDeriv.weakRList hr₂ Δ d₁') d₂'
    · simp only [hr₁, ↓reduceIte] at d₁'; exact .impL φ ψ (by simpa [hr₂] using d₁') d₂'
  | .impR φ ψ h d => .impR φ ψ (fun h₂ ↦ h (h₂.elim (fun hr ↦ Or.inl (hle.2.1 hr))
      (fun hs ↦ Or.inr (hle.1 hs)))) (d.mono hle)
  | .allL φ t d => .allL φ t (d.mono hle)
  | @FOSeqDeriv.allRSs _ _ _ inst x φ _ hΓ d =>
    @FOSeqDeriv.allRSs _ _ _ inst x φ _ hΓ (d.mono hle)
  | @FOSeqDeriv.exLs _ _ _ inst x φ _ _ hΓ hΔ d =>
    @FOSeqDeriv.exLs _ _ _ inst x φ _ _ hΓ hΔ (d.mono hle)
  | .exR φ t h d => .exR φ t (fun h₂ ↦ h (hle.1 h₂)) (d.mono hle)
  | @FOSeqDeriv.allRSm _ _ _ inst x φ _ _ hsm hsc hΓ hΔ d =>
    @FOSeqDeriv.allRSm _ _ _ inst x φ _ _ (hle.2.2 hsm)
      (by cases hr₂ : r₂.singleConclusion with
        | false => rfl | true => exact absurd (hsc.symm.trans (hle.1 hr₂)) Bool.false_ne_true)
      hΓ hΔ (d.mono hle)

/-- Monotonicity of `FOSeqProves` under `r₁ ≤ r₂`. -/
theorem FOSeqProves.mono {r₁ r₂ : FOSeqRules} (hle : r₁ ≤ r₂) {S : FOSequent L α}
    (h : FOSeqProves r₁ S) : FOSeqProves r₂ S :=
  h.elim fun d ↦ ⟨d.mono hle⟩

/-- Embeds any first-order sequent derivation into a matching first-order hypersequent calculus
(`∀LJ ↦ ∀HLJ`, `∀LJ' ↦ ∀HLJ'`, and `∀LJ' + (∀-R_sm) ↦ ∀HLJ' + (∀-R_mm) + (∃-L_m)`). -/
def FOSeqDeriv.toFOHyperDeriv {rs : FOSeqRules} {rh : FOHyperRules}
    (hsc_eq : rs.singleConclusion = rh.singleConclusion)
    (hrimp : rh.restrictedImpR = true → rs.restrictedImpR = true)
    (hall : rs.allowAllRSm = true → rh.allowAllRSm = true ∨ rh.allowAllRMm = true)
    {S : FOSequent L α} : FOSeqDeriv rs S → FOHyperDeriv rh [S]
  | .id φ => .id φ
  | .bot φ => .bot φ
  | .iwL φ d => .iwL φ (d.toFOHyperDeriv hsc_eq hrimp hall)
  | .iwR ψ h d => .iwR ψ (fun hr ↦ h (hsc_eq.trans hr)) (d.toFOHyperDeriv hsc_eq hrimp hall)
  | .icL φ d => .icL φ (d.toFOHyperDeriv hsc_eq hrimp hall)
  | .icR ψ h d => .icR ψ (hsc_eq.symm.trans h) (d.toFOHyperDeriv hsc_eq hrimp hall)
  | .ieL Γ₁ Γ₂ φ ψ d => .ieL Γ₁ Γ₂ φ ψ (d.toFOHyperDeriv hsc_eq hrimp hall)
  | .ieR Δ₁ Δ₂ φ ψ h d => .ieR Δ₁ Δ₂ φ ψ (hsc_eq.symm.trans h)
      (d.toFOHyperDeriv hsc_eq hrimp hall)
  | .cut δ h d₁ d₂ => .cut δ (fun hr ↦ h (hsc_eq.trans hr))
      (d₁.toFOHyperDeriv hsc_eq hrimp hall) (d₂.toFOHyperDeriv hsc_eq hrimp hall)
  | .andL₁ φ₁ φ₂ d => .andL₁ φ₁ φ₂ (d.toFOHyperDeriv hsc_eq hrimp hall)
  | .andL₂ φ₁ φ₂ d => .andL₂ φ₁ φ₂ (d.toFOHyperDeriv hsc_eq hrimp hall)
  | .andR φ₁ φ₂ h d₁ d₂ => .andR φ₁ φ₂ (fun hr ↦ h (hsc_eq.trans hr))
      (d₁.toFOHyperDeriv hsc_eq hrimp hall) (d₂.toFOHyperDeriv hsc_eq hrimp hall)
  | .orL φ₁ φ₂ d₁ d₂ => .orL φ₁ φ₂ (d₁.toFOHyperDeriv hsc_eq hrimp hall)
      (d₂.toFOHyperDeriv hsc_eq hrimp hall)
  | .orR₁ φ₁ φ₂ h d => .orR₁ φ₁ φ₂ (fun hr ↦ h (hsc_eq.trans hr))
      (d.toFOHyperDeriv hsc_eq hrimp hall)
  | .orR₂ φ₁ φ₂ h d => .orR₂ φ₁ φ₂ (fun hr ↦ h (hsc_eq.trans hr))
      (d.toFOHyperDeriv hsc_eq hrimp hall)
  | .impL φ ψ d₁ d₂ =>
    .impL φ ψ (hsc_eq ▸ d₁.toFOHyperDeriv hsc_eq hrimp hall) (d₂.toFOHyperDeriv hsc_eq hrimp hall)
  | .impR φ ψ h d => .impR φ ψ (fun hr ↦ h (hr.elim (fun h1 ↦ Or.inl (hrimp h1))
      (fun h2 ↦ Or.inr (hsc_eq.trans h2)))) (d.toFOHyperDeriv hsc_eq hrimp hall)
  | .allL φ t d => .allL φ t (d.toFOHyperDeriv hsc_eq hrimp hall)
  | @FOSeqDeriv.allRSs _ _ _ inst x φ _ hΓ d =>
    @FOHyperDeriv.allRSs _ _ _ inst x φ _ hΓ (d.toFOHyperDeriv hsc_eq hrimp hall)
  | @FOSeqDeriv.exLs _ _ _ inst x φ _ _ hΓ hΔ d =>
    @FOHyperDeriv.exLs _ _ _ inst x φ _ _ hΓ hΔ (d.toFOHyperDeriv hsc_eq hrimp hall)
  | .exR φ t h d => .exR φ t (fun hr ↦ h (hsc_eq.trans hr))
      (d.toFOHyperDeriv hsc_eq hrimp hall)
  | @FOSeqDeriv.allRSm _ _ _ inst x φ _ _ hsm hsc hΓ hΔ d => by
    cases hmm : rh.allowAllRMm with
    | true =>
      exact @FOHyperDeriv.allRMm _ _ _ inst x φ _ _ [] hmm (hsc_eq.symm.trans hsc) hΓ hΔ
        (fun _ hm ↦ nomatch hm) (d.toFOHyperDeriv hsc_eq hrimp hall)
    | false =>
      have hsm' : rh.allowAllRSm = true := by
        rcases hall hsm with h | h
        · exact h
        · exact absurd h (by simp [hmm])
      exact @FOHyperDeriv.allRSm _ _ _ inst x φ _ _ hsm' (hsc_eq.symm.trans hsc) hΓ hΔ
        (d.toFOHyperDeriv hsc_eq hrimp hall)

end ComplexityAndEmbedding

end SeqDerivations

end Papers.arxiv_2109_09591
