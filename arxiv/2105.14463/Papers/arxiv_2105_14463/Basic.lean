module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batya Kenig, "Approximate Implication with
   d-Separation", arXiv:2105.14463 (v1), https://arxiv.org/abs/2105.14463. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.IMeasure

/-!
# Basic Definitions for Approximate Implication with d-Separation

Core syntactic and semantic definitions from Sections 2 and 3 of Batya Kenig, *"Approximate
Implication with d-Separation"* (`arXiv:2105.14463v1`), formulated over canonical polymatroids
`InformationTheory.IsPolymatroidRank`, positive polymatroids
`InformationTheory.IsPositivePolymatroid`, and Yeung's $I$-measure `InformationTheory.iMeasureSet`
over finite variable index types `I`.

## Main declarations

- `Papers.arxiv_2105_14463.CITriple`: conditional independence triple `(lhs, rhs, cond)`
  over `Finset I`, with `vars`, `isElemental`, `isMarginal`, `isSaturated`.
- `Papers.arxiv_2105_14463.CITriple.eval`, `Papers.arxiv_2105_14463.ciSetEval`:
  polymatroid conditional mutual information of a triple and sum over a `Finset (CITriple I)`.
- `Papers.arxiv_2105_14463.CITriple.atomSet`, `Papers.arxiv_2105_14463.ciSetAtomSet`:
  information-field atom subsets associated with a triple and a finite set of triples.
- `Papers.arxiv_2105_14463.ModelsEI`, `Papers.arxiv_2105_14463.ModelsApprox`,
  `Papers.arxiv_2105_14463.ModelsAI`, `Papers.arxiv_2105_14463.AdmitsRelaxation`:
  exact implication (`K ⊨_{EI} Σ ⇒ τ`), `λ`-approximate implication (`K ⊨ λ · h(Σ) ≥ h(τ)`),
  approximate implication (`K ⊨_{AI} Σ ⇒ τ`), and class `λ`-relaxation.
- `Papers.arxiv_2105_14463.modelsApprox_imp_modelsEI`: `λ`-approximate implication over
  `IsPolymatroidRank` implies exact implication.
- `Papers.arxiv_2105_14463.example_chainRule_oneAI`: Example 3.3 (chain-rule 1-approximation
  for `{(A; B | ∅), (A; C | B)} ⇒ (A; C | ∅)`).

## Source correspondence

In `mainNoFDs.tex` (`arXiv:2105.14463v1`):
- Section 2 (``): `CITriple`, `CITriple.vars`, `CITriple.isElemental`,
  `CITriple.isMarginal`, `CITriple.isSaturated`, `CITriple.eval`, `ciSetEval`, `CITriple.atomSet`,
  `ciSetAtomSet`.
- Section 3 (``, ``, Example 3.3): `ModelsEI`,
  `ModelsApprox`, `ModelsAI`, `AdmitsRelaxation`, `modelsEI_antitone`, `modelsApprox_antitone`,
  `modelsAI_antitone`, `modelsApprox_imp_modelsEI`, `example_chainRule_oneAI`.

## Formalization notes

None for this module. See `Papers/arxiv_2105_14463/README.md` (`## Formalization Notes`) for
notes on later sections.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory

namespace Papers.arxiv_2105_14463

/-- A conditional independence triple `(A; B | C)` over a finite index type `I`, where `lhs = A`,
`rhs = B`, and `cond = C` are subsets of `I`. -/
@[ext] structure CITriple (I : Type*) where
  /-- Left-hand variable subset `A`. -/
  lhs : Finset I
  /-- Right-hand variable subset `B`. -/
  rhs : Finset I
  /-- Conditioning variable subset `C`. -/
  cond : Finset I
  deriving DecidableEq

section BasicDefs

variable {I : Type*}

/-- The set of all variables mentioned in `σ = (A; B | C)`, namely `A ∪ B ∪ C`. -/
def CITriple.vars [DecidableEq I] (σ : CITriple I) : Finset I :=
  σ.lhs ∪ σ.rhs ∪ σ.cond

/-- Definitional unfolding of `CITriple.vars`. -/
lemma CITriple.vars_def [DecidableEq I] (σ : CITriple I) :
    σ.vars = σ.lhs ∪ σ.rhs ∪ σ.cond := rfl

/-- Evaluation of `CITriple.vars` on an explicit triple. -/
@[simp, grind =] lemma CITriple.vars_mk [DecidableEq I] (A B C : Finset I) :
    (⟨A, B, C⟩ : CITriple I).vars = A ∪ B ∪ C := rfl

/-- A triple `(A; B | C)` is *elemental* if `|A| = 1` and `|B| = 1`. -/
def CITriple.isElemental (σ : CITriple I) : Prop :=
  σ.lhs.card = 1 ∧ σ.rhs.card = 1

/-- Definitional unfolding of `CITriple.isElemental`. -/
lemma CITriple.isElemental_def (σ : CITriple I) :
    σ.isElemental = (σ.lhs.card = 1 ∧ σ.rhs.card = 1) := rfl

/-- Equivalence characterization of `CITriple.isElemental`. -/
@[simp, grind =] lemma CITriple.isElemental_iff (σ : CITriple I) :
    σ.isElemental ↔ σ.lhs.card = 1 ∧ σ.rhs.card = 1 := Iff.rfl

/-- A triple `(A; B | C)` is *marginal* if `C = ∅`. -/
def CITriple.isMarginal (σ : CITriple I) : Prop :=
  σ.cond = ∅

/-- Definitional unfolding of `CITriple.isMarginal`. -/
lemma CITriple.isMarginal_def (σ : CITriple I) :
    σ.isMarginal = (σ.cond = ∅) := rfl

/-- Equivalence characterization of `CITriple.isMarginal`. -/
@[simp, grind =] lemma CITriple.isMarginal_iff (σ : CITriple I) :
    σ.isMarginal ↔ σ.cond = ∅ := Iff.rfl

/-- A triple `(A; B | C)` is *saturated* over `I` if `vars σ = Finset.univ`. -/
def CITriple.isSaturated [Fintype I] [DecidableEq I] (σ : CITriple I) : Prop :=
  σ.vars = Finset.univ

/-- Definitional unfolding of `CITriple.isSaturated`. -/
lemma CITriple.isSaturated_def [Fintype I] [DecidableEq I] (σ : CITriple I) :
    σ.isSaturated = (σ.vars = Finset.univ) := rfl

/-- Equivalence characterization of `CITriple.isSaturated`. -/
@[simp, grind =] lemma CITriple.isSaturated_iff [Fintype I] [DecidableEq I] (σ : CITriple I) :
    σ.isSaturated ↔ σ.vars = Finset.univ := Iff.rfl

/-- Conditional mutual information `h(σ) = I_h(σ.lhs; σ.rhs | σ.cond)` of a triple `σ`. -/
def CITriple.eval [DecidableEq I] (h : Finset I → ℝ) (σ : CITriple I) : ℝ :=
  condMutualInfo h σ.lhs σ.rhs σ.cond

/-- Definitional unfolding of `CITriple.eval`. -/
lemma CITriple.eval_def [DecidableEq I] (h : Finset I → ℝ) (σ : CITriple I) :
    σ.eval h = condMutualInfo h σ.lhs σ.rhs σ.cond := rfl

/-- Evaluation of `CITriple.eval` on an explicit triple. -/
@[simp, grind =] lemma CITriple.eval_mk [DecidableEq I] (h : Finset I → ℝ) (A B C : Finset I) :
    (⟨A, B, C⟩ : CITriple I).eval h = condMutualInfo h A B C := rfl

/-- Nonnegativity of `σ.eval h` for any polymatroid rank function `h`. -/
theorem CITriple.eval_nonneg [DecidableEq I] {h : Finset I → ℝ} (hh : IsPolymatroidRank h)
    (σ : CITriple I) : 0 ≤ σ.eval h :=
  condMutualInfo_nonneg hh σ.lhs σ.rhs σ.cond

/-- Total conditional mutual information `h(Σ) = ∑ σ ∈ Σ, h(σ)` of a finite set of triples `Σ`. -/
def ciSetEval [DecidableEq I] (h : Finset I → ℝ) (S : Finset (CITriple I)) : ℝ :=
  ∑ σ ∈ S, σ.eval h

/-- Definitional unfolding of `ciSetEval`. -/
lemma ciSetEval_def [DecidableEq I] (h : Finset I → ℝ) (S : Finset (CITriple I)) :
    ciSetEval h S = ∑ σ ∈ S, σ.eval h := rfl

/-- Evaluation of `ciSetEval` on the empty set. -/
@[simp, grind =] lemma ciSetEval_empty [DecidableEq I] (h : Finset I → ℝ) :
    ciSetEval h ∅ = 0 := by
  simp [ciSetEval_def]

/-- Evaluation of `ciSetEval` on a singleton set. -/
@[simp, grind =] lemma ciSetEval_singleton [DecidableEq I] (h : Finset I → ℝ) (σ : CITriple I) :
    ciSetEval h {σ} = σ.eval h := by
  simp [ciSetEval_def]

/-- Evaluation of `ciSetEval` after inserting a triple not yet in `S`. -/
lemma ciSetEval_insert [DecidableEq I] (h : Finset I → ℝ) {σ : CITriple I}
    {S : Finset (CITriple I)} (hσ : σ ∉ S) :
    ciSetEval h (insert σ S) = σ.eval h + ciSetEval h S := by
  simp [ciSetEval_def, Finset.sum_insert hσ]

/-- Removing a member `σ ∈ S` decomposes `ciSetEval h S` as `σ.eval h + ciSetEval h (S.erase σ)`. -/
lemma ciSetEval_eq_add_erase [DecidableEq I] (h : Finset I → ℝ) {σ : CITriple I}
    {S : Finset (CITriple I)} (hσ : σ ∈ S) :
    ciSetEval h S = σ.eval h + ciSetEval h (S.erase σ) := by
  rw [ciSetEval_def, ciSetEval_def, ← Finset.add_sum_erase S (fun x ↦ x.eval h) hσ]

/-- Nonnegativity of `ciSetEval h S` for any polymatroid rank function `h`. -/
theorem ciSetEval_nonneg [DecidableEq I] {h : Finset I → ℝ} (hh : IsPolymatroidRank h)
    (S : Finset (CITriple I)) : 0 ≤ ciSetEval h S :=
  Finset.sum_nonneg fun σ _ ↦ σ.eval_nonneg hh

/-- Monotonicity of `ciSetEval h` under subset inclusion of antecedent sets for polymatroids. -/
theorem ciSetEval_mono [DecidableEq I] {h : Finset I → ℝ} (hh : IsPolymatroidRank h)
    {S₁ S₂ : Finset (CITriple I)} (hsub : S₁ ⊆ S₂) :
    ciSetEval h S₁ ≤ ciSetEval h S₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun σ _ _ ↦ σ.eval_nonneg hh

/-- Nonempty $I$-measure atoms `m(σ) = iMeasureSet σ.lhs σ.rhs σ.cond` associated with `σ`. -/
def CITriple.atomSet [Fintype I] [DecidableEq I] (σ : CITriple I) : Finset (Finset I) :=
  iMeasureSet σ.lhs σ.rhs σ.cond

/-- Definitional unfolding of `CITriple.atomSet`. -/
lemma CITriple.atomSet_def [Fintype I] [DecidableEq I] (σ : CITriple I) :
    σ.atomSet = iMeasureSet σ.lhs σ.rhs σ.cond := rfl

/-- Evaluation of `CITriple.atomSet` on an explicit triple. -/
@[simp, grind =] lemma CITriple.atomSet_mk [Fintype I] [DecidableEq I] (A B C : Finset I) :
    (⟨A, B, C⟩ : CITriple I).atomSet = iMeasureSet A B C := rfl

/-- Membership characterization for `CITriple.atomSet`. -/
lemma CITriple.mem_atomSet_iff [Fintype I] [DecidableEq I] {σ : CITriple I} {S : Finset I} :
    S ∈ σ.atomSet ↔ (S ∩ σ.lhs).Nonempty ∧ (S ∩ σ.rhs).Nonempty ∧ Disjoint S σ.cond := by
  simp [CITriple.atomSet_def]

/-- Every atom belonging to `σ.atomSet` is nonempty. -/
lemma CITriple.nonempty_of_mem_atomSet [Fintype I] [DecidableEq I] {σ : CITriple I}
    {S : Finset I} (hS : S ∈ σ.atomSet) : S.Nonempty := by
  obtain ⟨x, hx⟩ := (σ.mem_atomSet_iff.mp hS).1
  exact ⟨x, (Finset.mem_inter.mp hx).1⟩

/-- Union of atom sets `m(S) = ⋃_{σ ∈ S} m(σ)` associated with a finite set of triples `S`. -/
def ciSetAtomSet [Fintype I] [DecidableEq I] (S : Finset (CITriple I)) :
    Finset (Finset I) :=
  S.biUnion CITriple.atomSet

/-- Definitional unfolding of `ciSetAtomSet`. -/
lemma ciSetAtomSet_def [Fintype I] [DecidableEq I] (S : Finset (CITriple I)) :
    ciSetAtomSet S = S.biUnion CITriple.atomSet := rfl

/-- Membership characterization for `ciSetAtomSet`. -/
@[simp, grind =] lemma mem_ciSetAtomSet_iff [Fintype I] [DecidableEq I]
    {S : Finset (CITriple I)} {a : Finset I} :
    a ∈ ciSetAtomSet S ↔ ∃ σ ∈ S, a ∈ σ.atomSet := by
  simp [ciSetAtomSet_def]

/-- Every atom belonging to `ciSetAtomSet S` is nonempty. -/
lemma nonempty_of_mem_ciSetAtomSet [Fintype I] [DecidableEq I] {S : Finset (CITriple I)}
    {a : Finset I} (ha : a ∈ ciSetAtomSet S) : a.Nonempty := by
  obtain ⟨σ, _, haσ⟩ := mem_ciSetAtomSet_iff.mp ha
  exact σ.nonempty_of_mem_atomSet haσ

/-- Atom set of `∅` is empty. -/
@[simp, grind =] lemma ciSetAtomSet_empty [Fintype I] [DecidableEq I] :
    ciSetAtomSet (∅ : Finset (CITriple I)) = ∅ := by
  simp [ciSetAtomSet_def]

/-- Atom set of a singleton equals the triple's atom set. -/
@[simp, grind =] lemma ciSetAtomSet_singleton [Fintype I] [DecidableEq I] (σ : CITriple I) :
    ciSetAtomSet ({σ} : Finset (CITriple I)) = σ.atomSet := by
  simp [ciSetAtomSet_def]

/-- Atom set of inserting `σ` into `S`. -/
lemma ciSetAtomSet_insert [Fintype I] [DecidableEq I] (σ : CITriple I) (S : Finset (CITriple I)) :
    ciSetAtomSet (insert σ S) = σ.atomSet ∪ ciSetAtomSet S := by
  simp [ciSetAtomSet_def]

/-- Monotonicity of `ciSetAtomSet` under subset inclusion. -/
@[gcongr, mono] lemma ciSetAtomSet_mono [Fintype I] [DecidableEq I]
    {S₁ S₂ : Finset (CITriple I)} (hsub : S₁ ⊆ S₂) :
    ciSetAtomSet S₁ ⊆ ciSetAtomSet S₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left CITriple.atomSet hsub

/-- Removing `σ` gives `ciSetAtomSet S = σ.atomSet ∪ ciSetAtomSet (S.erase σ)`. -/
lemma ciSetAtomSet_eq_union_erase [Fintype I] [DecidableEq I] {σ : CITriple I}
    {S : Finset (CITriple I)} (hσ : σ ∈ S) :
    ciSetAtomSet S = σ.atomSet ∪ ciSetAtomSet (S.erase σ) := by
  rw [← ciSetAtomSet_insert, Finset.insert_erase hσ]

/-- Exact implication `K ⊨_{EI} S ⇒ τ`: for every set function `h ∈ K`,
`h(S) = 0 → h(τ) = 0`. -/
def ModelsEI [DecidableEq I] (K : Set (Finset I → ℝ))
    (S : Finset (CITriple I)) (τ : CITriple I) : Prop :=
  ∀ h ∈ K, ciSetEval h S = 0 → τ.eval h = 0

/-- Definitional unfolding of `ModelsEI`. -/
lemma modelsEI_def [DecidableEq I] (K : Set (Finset I → ℝ))
    (S : Finset (CITriple I)) (τ : CITriple I) :
    ModelsEI K S τ = (∀ h ∈ K, ciSetEval h S = 0 → τ.eval h = 0) := rfl

/-- Equivalence characterization of `ModelsEI`. -/
@[simp, grind =] lemma modelsEI_iff [DecidableEq I] {K : Set (Finset I → ℝ)}
    {S : Finset (CITriple I)} {τ : CITriple I} :
    ModelsEI K S τ ↔ ∀ h ∈ K, ciSetEval h S = 0 → τ.eval h = 0 := Iff.rfl

/-- `λ`-approximate implication `K ⊨ λ · h(S) ≥ h(τ)`: `0 ≤ lam` and for every `h ∈ K`,
`τ.eval h ≤ lam * ciSetEval h S`. -/
def ModelsApprox [DecidableEq I] (K : Set (Finset I → ℝ))
    (lam : ℝ) (S : Finset (CITriple I)) (τ : CITriple I) : Prop :=
  0 ≤ lam ∧ ∀ h ∈ K, τ.eval h ≤ lam * ciSetEval h S

/-- Definitional unfolding of `ModelsApprox`. -/
lemma modelsApprox_def [DecidableEq I] (K : Set (Finset I → ℝ))
    (lam : ℝ) (S : Finset (CITriple I)) (τ : CITriple I) :
    ModelsApprox K lam S τ = (0 ≤ lam ∧ ∀ h ∈ K, τ.eval h ≤ lam * ciSetEval h S) := rfl

/-- Equivalence characterization of `ModelsApprox`. -/
@[simp, grind =] lemma modelsApprox_iff [DecidableEq I] {K : Set (Finset I → ℝ)}
    {lam : ℝ} {S : Finset (CITriple I)} {τ : CITriple I} :
    ModelsApprox K lam S τ ↔ 0 ≤ lam ∧ ∀ h ∈ K, τ.eval h ≤ lam * ciSetEval h S := Iff.rfl

/-- Approximate implication `K ⊨_{AI} S ⇒ τ`: existence of a finite `λ ≥ 0` with `λ`-AI. -/
def ModelsAI [DecidableEq I] (K : Set (Finset I → ℝ))
    (S : Finset (CITriple I)) (τ : CITriple I) : Prop :=
  ∃ lam : ℝ, ModelsApprox K lam S τ

/-- Definitional unfolding of `ModelsAI`. -/
lemma modelsAI_def [DecidableEq I] (K : Set (Finset I → ℝ))
    (S : Finset (CITriple I)) (τ : CITriple I) :
    ModelsAI K S τ = (∃ lam : ℝ, ModelsApprox K lam S τ) := rfl

/-- Equivalence characterization of `ModelsAI`. -/
@[simp, grind =] lemma modelsAI_iff [DecidableEq I] {K : Set (Finset I → ℝ)}
    {S : Finset (CITriple I)} {τ : CITriple I} :
    ModelsAI K S τ ↔ ∃ lam : ℝ, ModelsApprox K lam S τ := Iff.rfl

/-- A class of implications `L` admits a `λ`-relaxation in `K` if every exact implication in `L`
admits a `λ`-approximate implication in `K` (the converse holding automatically on polymatroids). -/
def AdmitsRelaxation [DecidableEq I] (L : Finset (CITriple I) → CITriple I → Prop)
    (K : Set (Finset I → ℝ)) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ ∀ S τ, L S τ → (ModelsEI K S τ ↔ ModelsApprox K lam S τ)

/-- Definitional unfolding of `AdmitsRelaxation`. -/
lemma admitsRelaxation_def [DecidableEq I] (L : Finset (CITriple I) → CITriple I → Prop)
    (K : Set (Finset I → ℝ)) (lam : ℝ) :
    AdmitsRelaxation L K lam =
      (0 ≤ lam ∧ ∀ S τ, L S τ → (ModelsEI K S τ ↔ ModelsApprox K lam S τ)) := rfl

/-- Equivalence characterization of `AdmitsRelaxation`. -/
@[simp, grind =] lemma admitsRelaxation_iff [DecidableEq I]
    {L : Finset (CITriple I) → CITriple I → Prop} {K : Set (Finset I → ℝ)} {lam : ℝ} :
    AdmitsRelaxation L K lam ↔
      0 ≤ lam ∧ ∀ S τ, L S τ → (ModelsEI K S τ ↔ ModelsApprox K lam S τ) := Iff.rfl

/-- Exact implication is preserved under passing to a smaller set of set functions `K₁ ⊆ K₂`. -/
theorem modelsEI_antitone [DecidableEq I] {K₁ K₂ : Set (Finset I → ℝ)} (hK : K₁ ⊆ K₂)
    {S : Finset (CITriple I)} {τ : CITriple I} (h : ModelsEI K₂ S τ) :
    ModelsEI K₁ S τ := fun f hfK₁ hS ↦
  h f (hK hfK₁) hS

/-- `λ`-approximate implication is preserved under passing to a smaller set of set functions
`K₁ ⊆ K₂`. -/
theorem modelsApprox_antitone [DecidableEq I] {K₁ K₂ : Set (Finset I → ℝ)} (hK : K₁ ⊆ K₂)
    {lam : ℝ} {S : Finset (CITriple I)} {τ : CITriple I} (h : ModelsApprox K₂ lam S τ) :
    ModelsApprox K₁ lam S τ :=
  ⟨h.1, fun f hfK₁ ↦ h.2 f (hK hfK₁)⟩

/-- Approximate implication (`ModelsAI`) is preserved under passing to a smaller set of set
functions `K₁ ⊆ K₂`. -/
theorem modelsAI_antitone [DecidableEq I] {K₁ K₂ : Set (Finset I → ℝ)} (hK : K₁ ⊆ K₂)
    {S : Finset (CITriple I)} {τ : CITriple I} :
    ModelsAI K₂ S τ → ModelsAI K₁ S τ
  | ⟨lam, h⟩ => ⟨lam, modelsApprox_antitone hK h⟩

/-- For any class `K` of polymatroid rank functions, a `λ`-approximate implication immediately
entails the corresponding exact implication by nonnegativity of `I_h`. -/
theorem modelsApprox_imp_modelsEI [DecidableEq I] {K : Set (Finset I → ℝ)}
    (hK : ∀ h ∈ K, IsPolymatroidRank h) {lam : ℝ} {S : Finset (CITriple I)} {τ : CITriple I}
    (happrox : ModelsApprox K lam S τ) : ModelsEI K S τ := by
  intro h hhK hS0
  have hle := happrox.2 h hhK
  rw [hS0, mul_zero] at hle
  exact le_antisymm hle (τ.eval_nonneg (hK h hhK))

/-- Chain-rule `1`-approximation: for any `A, B, C : Finset I`,
`Σ = {(A; B | ∅), (A; C | B)}` implies `τ = (A; C | ∅)` with approximation factor `λ = 1`
over all polymatroid rank functions `IsPolymatroidRank`. -/
theorem example_chainRule_oneAI [DecidableEq I] (A B C : Finset I) :
    ModelsApprox {h : Finset I → ℝ | IsPolymatroidRank h} 1
      ({⟨A, B, ∅⟩, ⟨A, C, B⟩} : Finset (CITriple I)) ⟨A, C, ∅⟩ := by
  refine ⟨zero_le_one, fun h hh ↦ ?_⟩
  rw [one_mul]
  by_cases heq : (⟨A, B, ∅⟩ : CITriple I) = ⟨A, C, B⟩
  · have hBC : B = C := congrArg CITriple.rhs heq
    have hB0 : B = ∅ := (congrArg CITriple.cond heq).symm
    subst hBC
    subst hB0
    simp [ciSetEval_def]
  · rw [ciSetEval_def, Finset.sum_pair heq, CITriple.eval_mk, CITriple.eval_mk, CITriple.eval_mk]
    calc
      condMutualInfo h A C ∅
          ≤ condMutualInfo h A (C ∪ B) ∅ := by
            rw [condMutualInfo_union_right, Finset.union_empty]
            exact le_add_of_nonneg_right (condMutualInfo_nonneg hh A B C)
      _ = condMutualInfo h A (B ∪ C) ∅ := by
            rw [Finset.union_comm C B]
      _ = condMutualInfo h A B ∅ + condMutualInfo h A C B := by
            rw [condMutualInfo_union_right, Finset.union_empty]

end BasicDefs

end Papers.arxiv_2105_14463
