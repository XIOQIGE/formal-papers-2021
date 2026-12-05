module
/- Source paper attribution (adapted work):
   Authors: Chase Ford, Stefan Milius, and Lutz Schröder.
   Title: "Monads on Categories of Relational Structures", arXiv:2107.03880 (v1),
   https://arxiv.org/abs/2107.03880.
   Copyright © Matthew C. Ford and Stefan Milius and Lutz Schröder (2021),
   retained under CC BY 4.0.
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 disclaimer of warranties).
   Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: this adapted work does not imply endorsement by the authors or licensor. -/

public import Papers.arxiv_2107_03880.CompactExamples

import Mathlib.CategoryTheory.Limits.Types.CardinalFiltered
import Mathlib.SetTheory.Cardinal.HasCardinalLT
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Reflexive and `α`-Extended `L`-Valued Relations and Their Filtered Colimits

General Horn theories and filtered-colimit characterization for `L`-valued relations with optional
reflexivity `(Refl)` (`⇒ α_⊥(x, x)`) and an auxiliary binary relation `α` constrained by
`α(x, y) ∧ α(x', y') ⇒ α_{l₀}(x, x')` and `α(x, y) ∧ α(x', y') ⇒ α_{l₀}(y, y')`.

## Main declarations

All declarations below lie in `namespace Papers.arxiv_2107_03880`:
- `ReflLatticeAxiom`, `reflLatticeHornTheory`, `isModel_reflLValuedRel`: reflexive `L`-valued
  relations over `L₀ ⊆ L`.
- `latticeAlphaRelSignature`, `latticeAlphaEdge`, `latticeAlphaNoneEdge`, `LatticeAlphaAxiom`,
  `latticeAlphaHornTheory`, `ReflLatticeAlphaAxiom`, `reflLatticeAlphaHornTheory`,
  `isModel_latticeAlphaRel`, `isModel_reflLatticeAlphaRel`: `L`-valued relations extended with an
  auxiliary binary relation `α` (without and with `(Refl)`).
- `alphaTheoryChoice`, `isModel_alphaTheoryChoice`, `alphaTheoryChoice_mem_base`,
  `alphaModelLVal`, `alphaModelLVal_le_iff`, `alphaModelLVal_map_le`, `alphaModelLVal_alphaL`,
  `alphaModelLVal_alphaR`, `alphaModelLVal_refl`, `filteredAlphaRel`, `filteredAlphaPred`,
  `filteredLVal`, `filteredColimit_eq_iff`, `filteredColimit_alpha_iff`, `filteredColimit_lVal_eq`,
  `alphaModel_filteredLVal_diag`: explicit filtered-colimit characterization in
  `HornModel (alphaTheoryChoice hcard l₀ withRefl)`.

## Source correspondence

Corresponds to the general theory setup underlying `arXiv:2107.03880`
`monad-presentations.tex` (`arXiv:2107.03880v1`), Subsection 3.1 (`expl:internal-fp`, item 3
`item:non-distrib-fp`, lines 1122–1133) and Appendix B (`sec:app-compact`, lines 2330–2332);
concrete instantiations over `NonDistribCompleteLattice` reside in `NonDistribAlphaExamples.lean`.

## Formalization Notes

See `NonDistribAlphaExamples.lean` and `README.md#formalization-notes` for the `(Refl)` omission in
`item:non-distrib-fp`.
-/

public section

namespace Papers.arxiv_2107_03880

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

universe u v

/-! ### 1. Reflexive `L`-Valued Relations (`ReflLatticeHornTheory`) -/

section ReflLatticeHornTheory
variable {L : Type u} [CompleteLattice L] {lam : Cardinal.{u}} [Fact lam.IsRegular]

/-- Axiom scheme of reflexive `L`-valued relations over `L₀ ⊆ L` (`⊥ ∈ L₀`): `(Arch)`, `(Up)`,
and `(Refl)` (`⇒ α_⊥(x, x)`). -/
inductive ReflLatticeAxiom (L₀ : Set L) (hbot : (⊥ : L) ∈ L₀) (hcard : Cardinal.mk L₀ < lam) :
    HornFormula (latticeRelSignature L₀) lam → Prop
  /-- Any base `L`-valued relation axiom `(Arch)` or `(Up)`. -/
  | base {φ : HornFormula (latticeRelSignature L₀) lam} (hφ : LatticeAxiom L₀ hcard φ) :
      ReflLatticeAxiom L₀ hbot hcard φ
  /-- `(Refl)`: `⇒ α_⊥(x, x)`. -/
  | refl : ReflLatticeAxiom L₀ hbot hcard
      ⟨∅, card_lt_of_finite_set _ lam,
        .rel (latticeEdge ⟨⊥, hbot⟩ (hornVar lam 0) (hornVar lam 0))⟩

/-- The `lam`-ary Horn theory of reflexive `L`-valued relations over `L₀ ⊆ L`. -/
@[expose] def reflLatticeHornTheory (L₀ : Set L) (hbot : (⊥ : L) ∈ L₀)
    (hcard : Cardinal.mk L₀ < lam) : HornTheory (latticeRelSignature L₀) lam :=
  ⟨{φ | ReflLatticeAxiom L₀ hbot hcard φ}⟩

/-- Every reflexive `L`-valued relation `R` (`∀ x, R.rel x x ≤ ⊥`) yields a model of
`reflLatticeHornTheory L₀ hbot hcard`. -/
lemma isModel_reflLValuedRel (L₀ : Set L) (hbot : (⊥ : L) ∈ L₀) (hcard : Cardinal.mk L₀ < lam)
    (R : LValuedRel L) (hrefl : ∀ x : R, R.rel x x ≤ ⊥) :
    (reflLatticeHornTheory L₀ hbot hcard).IsModel
      ⟨R.carrier, binRelEdges fun (p : L₀) x y ↦ R.rel x y ≤ p.1⟩ := by
  rw [HornTheory.isModel_def]
  rintro _ (⟨hφ⟩ | ⟨_⟩)
  · exact (HornTheory.isModel_def _ _).1 (isModel_lValuedRel L₀ hcard R) _ hφ
  · rw [RelStr.satisfiesFormula_def]; intro κ _
    rw [HornConcl.map_rel, RelStr.satisfiesConcl_rel, RelStr.models_iff, binRelEdge_map,
      mem_binRelEdges]
    exact hrefl (κ (hornVar lam 0))

end ReflLatticeHornTheory

/-! ### 2. `L`-Valued Relations Extended with `α` -/

section LatticeAlphaTheory

/-- Relational signature of `L`-valued predicates `α_p` (`some p`, `p : L₀`) together with an
extra binary relation symbol `α` (`none`). -/
abbrev latticeAlphaRelSignature {L : Type u} (L₀ : Set L) : RelSignature.{u} :=
  binRelSignature (Option L₀)

/-- Binary `L`-value edge `α_p(x, y)` over `latticeAlphaRelSignature L₀`. -/
abbrev latticeAlphaEdge {L : Type u} {L₀ : Set L} {S : Type v} (p : L₀) (x y : S) :
    RelEdge (latticeAlphaRelSignature L₀) S :=
  binRelEdge (some p) x y

/-- Binary edge `α(x, y)` over `latticeAlphaRelSignature L₀`. -/
abbrev latticeAlphaNoneEdge {L : Type u} {L₀ : Set L} {S : Type v} (x y : S) :
    RelEdge (latticeAlphaRelSignature L₀) S :=
  binRelEdge (none : Option L₀) x y

lemma card_latticeAlphaArch_lt {L : Type u} {lam : Cardinal.{u}} {L₀ : Set L}
    (hcard : Cardinal.mk L₀ < lam) {P : Set L} (hP : P ⊆ L₀) (v₀ v₁ : lam.ord.ToType) :
    Cardinal.mk (Set.range fun p : P ↦ latticeAlphaEdge ⟨p.1, hP p.2⟩ v₀ v₁) < lam :=
  Cardinal.mk_range_le.trans_lt
    ((Cardinal.mk_le_of_injective (Set.inclusion_injective hP)).trans_lt hcard)

variable {L : Type u} [CompleteLattice L] {lam : Cardinal.{u}} [Fact lam.IsRegular]

/-- Axiom scheme of `latticeAlphaHornTheory`: `(Arch)`, `(Up)`,
`α(x, y) ∧ α(x', y') ⇒ α_l(x, x')`, and `α(x, y) ∧ α(x', y') ⇒ α_l(y, y')`. -/
inductive LatticeAlphaAxiom (L₀ : Set L) (hcard : Cardinal.mk L₀ < lam) (l₀ : L₀) :
    HornFormula (latticeAlphaRelSignature L₀) lam → Prop
  /-- `(Arch)`: `{α_p(x, y) | p ∈ P} ⇒ α_{sInf P}(x, y)` for `P ⊆ L₀`, `sInf P ∈ L₀`. -/
  | arch (P : Set L) (hP : P ⊆ L₀) (hq : sInf P ∈ L₀) :
      LatticeAlphaAxiom L₀ hcard l₀
        ⟨Set.range fun p : P ↦
            latticeAlphaEdge ⟨p.1, hP p.2⟩ (hornVar lam 0) (hornVar lam 1),
          card_latticeAlphaArch_lt hcard hP (hornVar lam 0) (hornVar lam 1),
          .rel (latticeAlphaEdge ⟨sInf P, hq⟩ (hornVar lam 0) (hornVar lam 1))⟩
  /-- `(Up)`: `α_p(x, y) ⇒ α_q(x, y)` whenever `p ≤ q` in `L₀`. -/
  | up (p q : L₀) (hpq : p.1 ≤ q.1) :
      LatticeAlphaAxiom L₀ hcard l₀
        ⟨{latticeAlphaEdge p (hornVar lam 0) (hornVar lam 1)},
          card_lt_of_finite_set _ lam,
          .rel (latticeAlphaEdge q (hornVar lam 0) (hornVar lam 1))⟩
  /-- Left projection bound: `α(x, y) ∧ α(x', y') ⇒ α_{l₀}(x, x')`. -/
  | alphaL :
      LatticeAlphaAxiom L₀ hcard l₀
        ⟨{latticeAlphaNoneEdge (hornVar lam 0) (hornVar lam 1),
            latticeAlphaNoneEdge (hornVar lam 2) (hornVar lam 3)},
          card_lt_of_finite_set _ lam,
          .rel (latticeAlphaEdge l₀ (hornVar lam 0) (hornVar lam 2))⟩
  /-- Right projection bound: `α(x, y) ∧ α(x', y') ⇒ α_{l₀}(y, y')`. -/
  | alphaR :
      LatticeAlphaAxiom L₀ hcard l₀
        ⟨{latticeAlphaNoneEdge (hornVar lam 0) (hornVar lam 1),
            latticeAlphaNoneEdge (hornVar lam 2) (hornVar lam 3)},
          card_lt_of_finite_set _ lam,
          .rel (latticeAlphaEdge l₀ (hornVar lam 1) (hornVar lam 3))⟩

/-- `lam`-ary Horn theory of `L`-valued relations with auxiliary binary relation `α` and
projection bounds at `l₀ ∈ L₀` (without `(Refl)`). -/
@[expose] def latticeAlphaHornTheory (L₀ : Set L) (hcard : Cardinal.mk L₀ < lam) (l₀ : L₀) :
    HornTheory (latticeAlphaRelSignature L₀) lam :=
  ⟨{φ | LatticeAlphaAxiom L₀ hcard l₀ φ}⟩

/-- Axiom scheme of `reflLatticeAlphaHornTheory`: `LatticeAlphaAxiom` plus `(Refl)`
(`⇒ α_⊥(x, x)`). -/
inductive ReflLatticeAlphaAxiom (L₀ : Set L) (hbot : (⊥ : L) ∈ L₀)
    (hcard : Cardinal.mk L₀ < lam) (l₀ : L₀) :
    HornFormula (latticeAlphaRelSignature L₀) lam → Prop
  /-- Any axiom of `latticeAlphaHornTheory`. -/
  | base {φ : HornFormula (latticeAlphaRelSignature L₀) lam}
      (hφ : LatticeAlphaAxiom L₀ hcard l₀ φ) : ReflLatticeAlphaAxiom L₀ hbot hcard l₀ φ
  /-- `(Refl)`: `⇒ α_⊥(x, x)`. -/
  | refl : ReflLatticeAlphaAxiom L₀ hbot hcard l₀
      ⟨∅, card_lt_of_finite_set _ lam,
        .rel (latticeAlphaEdge ⟨⊥, hbot⟩ (hornVar lam 0) (hornVar lam 0))⟩

/-- `lam`-ary Horn theory of reflexive `L`-valued relations with auxiliary binary relation `α`
and projection bounds at `l₀ ∈ L₀`. -/
@[expose] def reflLatticeAlphaHornTheory (L₀ : Set L) (hbot : (⊥ : L) ∈ L₀)
    (hcard : Cardinal.mk L₀ < lam) (l₀ : L₀) :
    HornTheory (latticeAlphaRelSignature L₀) lam :=
  ⟨{φ | ReflLatticeAlphaAxiom L₀ hbot hcard l₀ φ}⟩

/-- Every `L`-valued relation `P` with binary relation `R` satisfying both projection bounds at
`l₀` yields a model of `latticeAlphaHornTheory L₀ hcard l₀`. -/
lemma isModel_latticeAlphaRel (L₀ : Set L) (hcard : Cardinal.mk L₀ < lam) (l₀ : L₀)
    {X : Type u} (P : X → X → L) (R : X → X → Prop)
    (hL : ∀ x y x' y', R x y → R x' y' → P x x' ≤ l₀.1)
    (hR : ∀ x y x' y', R x y → R x' y' → P y y' ≤ l₀.1) :
    (latticeAlphaHornTheory L₀ hcard l₀).IsModel
      ⟨X, binRelEdges (X := X) fun s x y ↦ Option.elim s (R x y) (fun p ↦ P x y ≤ p.1)⟩ := by
  rw [HornTheory.isModel_def]
  rintro _ (⟨P₀, hP₀, hq⟩ | ⟨p, q, hpq⟩ | ⟨_⟩ | ⟨_⟩)
  · rw [RelStr.satisfiesFormula_def]; intro κ hp
    refine (RelStr.models_iff ⟨X, binRelEdges _⟩ _).2 ?_
    rw [binRelEdge_map, mem_binRelEdges]
    exact le_sInf fun r hr ↦ by simpa [RelStr.models_iff] using hp _ ⟨⟨r, hr⟩, rfl⟩
  · rw [RelStr.satisfiesFormula_def]; intro κ hp
    have hle : P (κ (hornVar lam 0)) (κ (hornVar lam 1)) ≤ p.1 := by
      simpa [RelStr.models_iff] using hp _ (Set.mem_singleton _)
    exact (RelStr.models_iff ⟨X, binRelEdges _⟩ _).2 (by simpa using hle.trans hpq)
  · rw [RelStr.satisfiesFormula_def]; intro κ hp
    have h1 : R (κ (hornVar lam 0)) (κ (hornVar lam 1)) := by
      simpa [RelStr.models_iff] using hp _ (Or.inl rfl)
    have h2 : R (κ (hornVar lam 2)) (κ (hornVar lam 3)) := by
      simpa [RelStr.models_iff] using hp _ (Or.inr rfl)
    exact (RelStr.models_iff ⟨X, binRelEdges _⟩ _).2 (by simpa using hL _ _ _ _ h1 h2)
  · rw [RelStr.satisfiesFormula_def]; intro κ hp
    have h1 : R (κ (hornVar lam 0)) (κ (hornVar lam 1)) := by
      simpa [RelStr.models_iff] using hp _ (Or.inl rfl)
    have h2 : R (κ (hornVar lam 2)) (κ (hornVar lam 3)) := by
      simpa [RelStr.models_iff] using hp _ (Or.inr rfl)
    exact (RelStr.models_iff ⟨X, binRelEdges _⟩ _).2 (by simpa using hR _ _ _ _ h1 h2)

/-- Every reflexive `L`-valued relation `P` with binary relation `R` satisfying both projection
bounds at `l₀` yields a model of `reflLatticeAlphaHornTheory L₀ hbot hcard l₀`. -/
lemma isModel_reflLatticeAlphaRel (L₀ : Set L) (hbot : (⊥ : L) ∈ L₀)
    (hcard : Cardinal.mk L₀ < lam) (l₀ : L₀) {X : Type u} (P : X → X → L) (R : X → X → Prop)
    (hrefl : ∀ x, P x x ≤ ⊥)
    (hL : ∀ x y x' y', R x y → R x' y' → P x x' ≤ l₀.1)
    (hR : ∀ x y x' y', R x y → R x' y' → P y y' ≤ l₀.1) :
    (reflLatticeAlphaHornTheory L₀ hbot hcard l₀).IsModel
      ⟨X, binRelEdges (X := X) fun s x y ↦ Option.elim s (R x y) (fun p ↦ P x y ≤ p.1)⟩ := by
  rw [HornTheory.isModel_def]
  rintro _ (⟨hφ⟩ | ⟨_⟩)
  · exact (HornTheory.isModel_def _ _).1 (isModel_latticeAlphaRel L₀ hcard l₀ P R hL hR) _ hφ
  · rw [RelStr.satisfiesFormula_def]; intro κ _
    rw [HornConcl.map_rel, RelStr.satisfiesConcl_rel, RelStr.models_iff, binRelEdge_map,
      mem_binRelEdges]
    exact hrefl (κ (hornVar lam 0))

end LatticeAlphaTheory

/-! ### 3. Filtered Colimits in `latticeAlphaHornTheory` and `reflLatticeAlphaHornTheory` -/

section FilteredAlphaColimits
variable {L : Type u} [CompleteLattice L] {lam : Cardinal.{u}} [Fact lam.IsRegular]
  (hcard : Cardinal.mk (Set.univ : Set L) < lam) (l₀ : (Set.univ : Set L)) (withRefl : Bool)

/-- Unified Horn theory selecting `latticeAlphaHornTheory` (`withRefl = false`) or
`reflLatticeAlphaHornTheory` (`withRefl = true`). -/
@[expose] def alphaTheoryChoice : HornTheory (latticeAlphaRelSignature (Set.univ : Set L)) lam :=
  if withRefl then
    reflLatticeAlphaHornTheory (Set.univ : Set L) (Set.mem_univ ⊥) hcard l₀
  else
    latticeAlphaHornTheory (Set.univ : Set L) hcard l₀

/-- Model constructor for `alphaTheoryChoice hcard l₀ withRefl`. -/
lemma isModel_alphaTheoryChoice {X : Type u} (P : X → X → L) (R : X → X → Prop)
    (hrefl : withRefl = true → ∀ x, P x x ≤ ⊥)
    (hL : ∀ x y x' y', R x y → R x' y' → P x x' ≤ l₀.1)
    (hR : ∀ x y x' y', R x y → R x' y' → P y y' ≤ l₀.1) :
    (alphaTheoryChoice hcard l₀ withRefl).IsModel
      ⟨X, binRelEdges (X := X) fun s x y ↦ Option.elim s (R x y) (fun p ↦ P x y ≤ p.1)⟩ := by
  cases withRefl
  · simp only [alphaTheoryChoice, Bool.false_eq_true, ↓reduceIte]
    exact isModel_latticeAlphaRel (Set.univ : Set L) hcard l₀ P R hL hR
  · simp only [alphaTheoryChoice, ↓reduceIte]
    exact isModel_reflLatticeAlphaRel (Set.univ : Set L) (Set.mem_univ ⊥) hcard l₀ P R
      (hrefl rfl) hL hR

/-- Every base `LatticeAlphaAxiom` belongs to `alphaTheoryChoice hcard l₀ withRefl`. -/
lemma alphaTheoryChoice_mem_base
    {φ : HornFormula (latticeAlphaRelSignature (Set.univ : Set L)) lam}
    (hφ : LatticeAlphaAxiom (Set.univ : Set L) hcard l₀ φ) :
    φ ∈ (alphaTheoryChoice hcard l₀ withRefl).axioms := by
  dsimp only [alphaTheoryChoice]; cases withRefl
  · exact hφ
  · exact .base hφ

/-- Canonical `L`-value `sInf {p ∈ univ | α_p(x, y) ∈ M.edges}` of `(x, y)` in a model `M` of
`alphaTheoryChoice`. -/
def alphaModelLVal (M : HornModel (alphaTheoryChoice hcard l₀ withRefl)) (x y : M) : L :=
  sInf (Subtype.val '' {p : (Set.univ : Set L) | latticeAlphaEdge p x y ∈ M.obj.edges})

lemma alphaModelLVal_le_iff (M : HornModel (alphaTheoryChoice hcard l₀ withRefl))
    (q : (Set.univ : Set L)) (x y : M) :
    alphaModelLVal hcard l₀ withRefl M x y ≤ q.1 ↔ latticeAlphaEdge q x y ∈ M.obj.edges := by
  let P : Set L :=
    Subtype.val '' {p : (Set.univ : Set L) | latticeAlphaEdge p x y ∈ M.obj.edges}
  have hP : P ⊆ Set.univ := Set.subset_univ P
  refine ⟨fun hle ↦ ?_, fun hq ↦ sInf_le ⟨q, hq, rfl⟩⟩
  let κ := evalHornVar lam x fun | 0 => x | _ => y
  have harch : latticeAlphaEdge ⟨sInf P, Set.mem_univ _⟩ x y ∈ M.obj.edges := by
    simpa [RelStr.models_iff, κ] using M.satisfiesConcl_of_mem
      (alphaTheoryChoice_mem_base hcard l₀ withRefl
        (LatticeAlphaAxiom.arch P hP (Set.mem_univ _)))
      κ (by rintro _ ⟨⟨_, p, hp, rfl⟩, rfl⟩; simpa [κ] using hp)
  simpa [RelStr.models_iff, κ] using M.satisfiesConcl_of_mem
    (alphaTheoryChoice_mem_base hcard l₀ withRefl
      (LatticeAlphaAxiom.up ⟨sInf P, Set.mem_univ _⟩ q hle))
    κ (by rintro _ rfl; simpa [κ] using harch)

lemma alphaModelLVal_map_le {M N : HornModel (alphaTheoryChoice hcard l₀ withRefl)}
    (f : M ⟶ N) (x y : M) :
    alphaModelLVal hcard l₀ withRefl N (f.hom x) (f.hom y) ≤
      alphaModelLVal hcard l₀ withRefl M x y := by
  refine sInf_le_sInf ?_
  rintro _ ⟨p, hp, rfl⟩
  have hf := f.hom.map_edges hp
  rw [binRelEdge_map] at hf
  exact ⟨p, hf, rfl⟩

lemma alphaModelLVal_alphaL (M : HornModel (alphaTheoryChoice hcard l₀ withRefl))
    {x y x' y' : M} (h1 : latticeAlphaNoneEdge x y ∈ M.obj.edges)
    (h2 : latticeAlphaNoneEdge x' y' ∈ M.obj.edges) :
    alphaModelLVal hcard l₀ withRefl M x x' ≤ l₀.1 := by
  refine (alphaModelLVal_le_iff hcard l₀ withRefl M l₀ x x').2 ?_
  let κ := evalHornVar lam x fun | 0 => x | 1 => y | 2 => x' | _ => y'
  simpa [RelStr.models_iff, κ] using M.satisfiesConcl_of_mem
    (alphaTheoryChoice_mem_base hcard l₀ withRefl LatticeAlphaAxiom.alphaL) κ
    (by rintro _ (rfl | rfl) <;> simpa [κ] using ‹_›)

lemma alphaModelLVal_alphaR (M : HornModel (alphaTheoryChoice hcard l₀ withRefl))
    {x y x' y' : M} (h1 : latticeAlphaNoneEdge x y ∈ M.obj.edges)
    (h2 : latticeAlphaNoneEdge x' y' ∈ M.obj.edges) :
    alphaModelLVal hcard l₀ withRefl M y y' ≤ l₀.1 := by
  refine (alphaModelLVal_le_iff hcard l₀ withRefl M l₀ y y').2 ?_
  let κ := evalHornVar lam x fun | 0 => x | 1 => y | 2 => x' | _ => y'
  simpa [RelStr.models_iff, κ] using M.satisfiesConcl_of_mem
    (alphaTheoryChoice_mem_base hcard l₀ withRefl LatticeAlphaAxiom.alphaR) κ
    (by rintro _ (rfl | rfl) <;> simpa [κ] using ‹_›)

lemma alphaModelLVal_refl (M : HornModel (alphaTheoryChoice hcard l₀ true)) (x : M) :
    alphaModelLVal hcard l₀ true M x x ≤ ⊥ := by
  refine (alphaModelLVal_le_iff hcard l₀ true M ⟨⊥, Set.mem_univ _⟩ x x).2 ?_
  let κ := evalHornVar lam x fun _ ↦ x
  simpa [RelStr.models_iff, κ] using M.satisfiesConcl_of_mem
    (ReflLatticeAlphaAxiom.refl : ReflLatticeAlphaAxiom _ _ _ _ _) κ (by rintro _ ⟨⟩)

/-- Eventual equality relation across a filtered diagram
`D : J ⥤ HornModel (alphaTheoryChoice hcard l₀ withRefl)`. -/
@[expose] def filteredAlphaRel {J : Type u} [SmallCategory J]
    (D : J ⥤ HornModel (alphaTheoryChoice hcard l₀ withRefl))
    (p q : Σ j : J, (D.obj j).obj.carrier) : Prop :=
  ∃ (k : J) (u : p.1 ⟶ k) (v : q.1 ⟶ k), (D.map u).hom p.2 = (D.map v).hom q.2

private lemma filteredAlphaRel_equivalence {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel (alphaTheoryChoice hcard l₀ withRefl)) :
    Equivalence (filteredAlphaRel hcard l₀ withRefl D) where
  refl p := ⟨p.1, 𝟙 p.1, 𝟙 p.1, rfl⟩
  symm := fun ⟨k, u, v, h⟩ ↦ ⟨k, v, u, h.symm⟩
  trans := by
    rintro p q s ⟨k₁, u₁, v₁, h₁⟩ ⟨k₂, u₂, v₂, h₂⟩
    let a₁ := IsFiltered.leftToMax k₁ k₂; let a₂ := IsFiltered.rightToMax k₁ k₂
    let k := IsFiltered.coeq (v₁ ≫ a₁) (u₂ ≫ a₂)
    let w := IsFiltered.coeqHom (v₁ ≫ a₁) (u₂ ≫ a₂)
    have hc : v₁ ≫ a₁ ≫ w = u₂ ≫ a₂ ≫ w := by
      simpa [Category.assoc] using IsFiltered.coeq_condition (v₁ ≫ a₁) (u₂ ≫ a₂)
    have hcomp {j₁ j₂ j₃ : J} (f₁ : j₁ ⟶ j₂) (f₂ : j₂ ⟶ j₃) (x : D.obj j₁) :
        (D.map (f₁ ≫ f₂)).hom x = (D.map f₂).hom ((D.map f₁).hom x) :=
      DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (D.map_comp f₁ f₂)) x
    refine ⟨k, u₁ ≫ a₁ ≫ w, v₂ ≫ a₂ ≫ w, ?_⟩
    rw [hcomp u₁ (a₁ ≫ w), h₁, ← hcomp v₁ (a₁ ≫ w), hc, hcomp u₂ (a₂ ≫ w), h₂,
      ← hcomp v₂ (a₂ ≫ w)]

private def filteredAlphaSetoid {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel (alphaTheoryChoice hcard l₀ withRefl)) :
    Setoid (Σ j : J, (D.obj j).obj.carrier) :=
  ⟨filteredAlphaRel hcard l₀ withRefl D, filteredAlphaRel_equivalence hcard l₀ withRefl D⟩

/-- Eventual holding of `α` across a filtered diagram
`D : J ⥤ HornModel (alphaTheoryChoice hcard l₀ withRefl)`. -/
@[expose] def filteredAlphaPred {J : Type u} [SmallCategory J]
    (D : J ⥤ HornModel (alphaTheoryChoice hcard l₀ withRefl))
    (p q : Σ j : J, (D.obj j).obj.carrier) : Prop :=
  ∃ (k : J) (u : p.1 ⟶ k) (v : q.1 ⟶ k),
    latticeAlphaNoneEdge ((D.map u).hom p.2) ((D.map v).hom q.2) ∈ (D.obj k).obj.edges

private lemma filteredAlphaPred_congr {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel (alphaTheoryChoice hcard l₀ withRefl))
    {p₁ p₂ q₁ q₂ : Σ j : J, (D.obj j).obj.carrier}
    (hp : filteredAlphaRel hcard l₀ withRefl D p₁ p₂)
    (hq : filteredAlphaRel hcard l₀ withRefl D q₁ q₂) :
    filteredAlphaPred hcard l₀ withRefl D p₁ q₁ ↔
      filteredAlphaPred hcard l₀ withRefl D p₂ q₂ := by
  have hcomp {j₁ j₂ j₃ : J} (f₁ : j₁ ⟶ j₂) (f₂ : j₂ ⟶ j₃) (x : D.obj j₁) :
      (D.map (f₁ ≫ f₂)).hom x = (D.map f₂).hom ((D.map f₁).hom x) :=
    DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (D.map_comp f₁ f₂)) x
  have stepL {a₁ a₂ c : Σ j : J, (D.obj j).obj.carrier}
      (ha : filteredAlphaRel hcard l₀ withRefl D a₁ a₂)
      (hpred : filteredAlphaPred hcard l₀ withRefl D a₁ c) :
      filteredAlphaPred hcard l₀ withRefl D a₂ c := by
    obtain ⟨k₁, u₁, u₂, ha_eq⟩ := ha; obtain ⟨k₂, w₁, w₂, hα⟩ := hpred
    let a₁m := IsFiltered.leftToMax k₁ k₂; let a₂m := IsFiltered.rightToMax k₁ k₂
    let w := IsFiltered.coeqHom (u₁ ≫ a₁m) (w₁ ≫ a₂m)
    have hc : u₁ ≫ a₁m ≫ w = w₁ ≫ a₂m ≫ w := by
      simpa [Category.assoc] using IsFiltered.coeq_condition (u₁ ≫ a₁m) (w₁ ≫ a₂m)
    have hm := (D.map (a₂m ≫ w)).hom.map_edges hα
    rw [binRelEdge_map, ← hcomp w₁ (a₂m ≫ w), ← hcomp w₂ (a₂m ≫ w), ← hc,
      hcomp u₁ (a₁m ≫ w), ha_eq, ← hcomp u₂ (a₁m ≫ w)] at hm
    exact ⟨IsFiltered.coeq (u₁ ≫ a₁m) (w₁ ≫ a₂m), u₂ ≫ a₁m ≫ w, w₂ ≫ a₂m ≫ w, hm⟩
  have stepR {a c₁ c₂ : Σ j : J, (D.obj j).obj.carrier}
      (hc0 : filteredAlphaRel hcard l₀ withRefl D c₁ c₂)
      (hpred : filteredAlphaPred hcard l₀ withRefl D a c₁) :
      filteredAlphaPred hcard l₀ withRefl D a c₂ := by
    obtain ⟨k₁, u₁, u₂, hc_eq⟩ := hc0; obtain ⟨k₂, w₁, w₂, hα⟩ := hpred
    let a₁m := IsFiltered.leftToMax k₁ k₂; let a₂m := IsFiltered.rightToMax k₁ k₂
    let w := IsFiltered.coeqHom (u₁ ≫ a₁m) (w₂ ≫ a₂m)
    have hc : u₁ ≫ a₁m ≫ w = w₂ ≫ a₂m ≫ w := by
      simpa [Category.assoc] using IsFiltered.coeq_condition (u₁ ≫ a₁m) (w₂ ≫ a₂m)
    have hm := (D.map (a₂m ≫ w)).hom.map_edges hα
    rw [binRelEdge_map, ← hcomp w₁ (a₂m ≫ w), ← hcomp w₂ (a₂m ≫ w), ← hc,
      hcomp u₁ (a₁m ≫ w), hc_eq, ← hcomp u₂ (a₁m ≫ w)] at hm
    exact ⟨IsFiltered.coeq (u₁ ≫ a₁m) (w₂ ≫ a₂m), w₁ ≫ a₂m ≫ w, u₂ ≫ a₁m ≫ w, hm⟩
  exact ⟨fun h ↦ stepR hq (stepL hp h), fun h ↦
    stepR ((filteredAlphaRel_equivalence hcard l₀ withRefl D).symm hq)
      (stepL ((filteredAlphaRel_equivalence hcard l₀ withRefl D).symm hp) h)⟩

/-- Infimum `L`-value `⨅ (k, u, v), P_k(u p, v q)` across a filtered diagram
`D : J ⥤ HornModel (alphaTheoryChoice hcard l₀ withRefl)`. -/
noncomputable def filteredLVal {J : Type u} [SmallCategory J]
    (D : J ⥤ HornModel (alphaTheoryChoice hcard l₀ withRefl))
    (p q : Σ j : J, (D.obj j).obj.carrier) : L :=
  ⨅ (t : Σ k : J, (p.1 ⟶ k) × (q.1 ⟶ k)),
    alphaModelLVal hcard l₀ withRefl (D.obj t.1) ((D.map t.2.1).hom p.2) ((D.map t.2.2).hom q.2)

private lemma filteredLVal_congr {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel (alphaTheoryChoice hcard l₀ withRefl))
    {p₁ p₂ q₁ q₂ : Σ j : J, (D.obj j).obj.carrier}
    (hp : filteredAlphaRel hcard l₀ withRefl D p₁ p₂)
    (hq : filteredAlphaRel hcard l₀ withRefl D q₁ q₂) :
    filteredLVal hcard l₀ withRefl D p₁ q₁ = filteredLVal hcard l₀ withRefl D p₂ q₂ := by
  have hcomp {j₁ j₂ j₃ : J} (f₁ : j₁ ⟶ j₂) (f₂ : j₂ ⟶ j₃) (x : D.obj j₁) :
      (D.map (f₁ ≫ f₂)).hom x = (D.map f₂).hom ((D.map f₁).hom x) :=
    DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (D.map_comp f₁ f₂)) x
  have stepL {a₁ a₂ c : Σ j : J, (D.obj j).obj.carrier}
      (ha : filteredAlphaRel hcard l₀ withRefl D a₁ a₂) :
      filteredLVal hcard l₀ withRefl D a₂ c ≤ filteredLVal hcard l₀ withRefl D a₁ c := by
    obtain ⟨k₁, u₁, u₂, ha_eq⟩ := ha
    refine le_iInf fun ⟨k₂, v₁, v₂⟩ ↦ ?_
    let a₁m := IsFiltered.leftToMax k₁ k₂; let a₂m := IsFiltered.rightToMax k₁ k₂
    let w := IsFiltered.coeqHom (u₁ ≫ a₁m) (v₁ ≫ a₂m)
    have hc : u₁ ≫ a₁m ≫ w = v₁ ≫ a₂m ≫ w := by
      simpa [Category.assoc] using IsFiltered.coeq_condition (u₁ ≫ a₁m) (v₁ ≫ a₂m)
    refine (iInf_le _ ⟨IsFiltered.coeq (u₁ ≫ a₁m) (v₁ ≫ a₂m), u₂ ≫ a₁m ≫ w, v₂ ≫ a₂m ≫ w⟩).trans
      ?_
    have hle := alphaModelLVal_map_le hcard l₀ withRefl (D.map (a₂m ≫ w))
      ((D.map v₁).hom a₁.2) ((D.map v₂).hom c.2)
    rwa [← hcomp v₁ (a₂m ≫ w), ← hcomp v₂ (a₂m ≫ w), ← hc, hcomp u₁ (a₁m ≫ w), ha_eq,
      ← hcomp u₂ (a₁m ≫ w)] at hle
  have stepR {a c₁ c₂ : Σ j : J, (D.obj j).obj.carrier}
      (hc0 : filteredAlphaRel hcard l₀ withRefl D c₁ c₂) :
      filteredLVal hcard l₀ withRefl D a c₂ ≤ filteredLVal hcard l₀ withRefl D a c₁ := by
    obtain ⟨k₁, u₁, u₂, hc_eq⟩ := hc0
    refine le_iInf fun ⟨k₂, v₁, v₂⟩ ↦ ?_
    let a₁m := IsFiltered.leftToMax k₁ k₂; let a₂m := IsFiltered.rightToMax k₁ k₂
    let w := IsFiltered.coeqHom (u₁ ≫ a₁m) (v₂ ≫ a₂m)
    have hc : u₁ ≫ a₁m ≫ w = v₂ ≫ a₂m ≫ w := by
      simpa [Category.assoc] using IsFiltered.coeq_condition (u₁ ≫ a₁m) (v₂ ≫ a₂m)
    refine (iInf_le _ ⟨IsFiltered.coeq (u₁ ≫ a₁m) (v₂ ≫ a₂m), v₁ ≫ a₂m ≫ w, u₂ ≫ a₁m ≫ w⟩).trans
      ?_
    have hle := alphaModelLVal_map_le hcard l₀ withRefl (D.map (a₂m ≫ w))
      ((D.map v₁).hom a.2) ((D.map v₂).hom c₁.2)
    rwa [← hcomp v₁ (a₂m ≫ w), ← hcomp v₂ (a₂m ≫ w), ← hc, hcomp u₁ (a₁m ≫ w), hc_eq,
      ← hcomp u₂ (a₁m ≫ w)] at hle
  exact le_antisymm
    ((stepR ((filteredAlphaRel_equivalence hcard l₀ withRefl D).symm hq)).trans
      (stepL ((filteredAlphaRel_equivalence hcard l₀ withRefl D).symm hp)))
    ((stepR hq).trans (stepL hp))

private noncomputable abbrev filteredAlphaQ {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel (alphaTheoryChoice hcard l₀ withRefl)) : Type u :=
  Quotient (filteredAlphaSetoid hcard l₀ withRefl D)

private def filteredAlphaPredQ {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel (alphaTheoryChoice hcard l₀ withRefl)) :
    filteredAlphaQ hcard l₀ withRefl D → filteredAlphaQ hcard l₀ withRefl D → Prop :=
  Quotient.lift₂ (filteredAlphaPred hcard l₀ withRefl D)
    (fun _ _ _ _ hp hq ↦ propext (filteredAlphaPred_congr hcard l₀ withRefl D hp hq))

private noncomputable def filteredLValQ {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel (alphaTheoryChoice hcard l₀ withRefl)) :
    filteredAlphaQ hcard l₀ withRefl D → filteredAlphaQ hcard l₀ withRefl D → L :=
  Quotient.lift₂ (filteredLVal hcard l₀ withRefl D)
    (fun _ _ _ _ hp hq ↦ filteredLVal_congr hcard l₀ withRefl D hp hq)

private noncomputable def filteredAlphaColimitPt {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel (alphaTheoryChoice hcard l₀ withRefl)) :
    HornModel (alphaTheoryChoice hcard l₀ withRefl) :=
  ⟨⟨filteredAlphaQ hcard l₀ withRefl D,
      binRelEdges (X := filteredAlphaQ hcard l₀ withRefl D) fun s x y ↦
        Option.elim s (filteredAlphaPredQ hcard l₀ withRefl D x y)
          (fun p ↦ filteredLValQ hcard l₀ withRefl D x y ≤ p.1)⟩,
    isModel_alphaTheoryChoice hcard l₀ withRefl
      (filteredLValQ hcard l₀ withRefl D) (filteredAlphaPredQ hcard l₀ withRefl D)
      (fun hwf x ↦ Quotient.inductionOn x fun p ↦ by
        subst hwf
        exact (iInf_le _ ⟨p.1, 𝟙 p.1, 𝟙 p.1⟩).trans
          (by rw [D.map_id]; exact alphaModelLVal_refl hcard l₀ (D.obj p.1) p.2))
      (fun x y x' y' ↦ Quotient.inductionOn x fun p ↦ Quotient.inductionOn y fun q ↦
        Quotient.inductionOn x' fun p' ↦ Quotient.inductionOn y' fun q' h1 h2 ↦ by
          obtain ⟨k₁, u₁, v₁, hα₁⟩ := h1; obtain ⟨k₂, u₂, v₂, hα₂⟩ := h2
          let k := IsFiltered.max k₁ k₂; let a₁ := IsFiltered.leftToMax k₁ k₂
          let a₂ := IsFiltered.rightToMax k₁ k₂
          have hcomp {j₁ j₂ j₃ : J} (f₁ : j₁ ⟶ j₂) (f₂ : j₂ ⟶ j₃) (z : D.obj j₁) :
              (D.map (f₁ ≫ f₂)).hom z = (D.map f₂).hom ((D.map f₁).hom z) :=
            DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (D.map_comp f₁ f₂)) z
          have hm₁ := (D.map a₁).hom.map_edges hα₁
          have hm₂ := (D.map a₂).hom.map_edges hα₂
          rw [binRelEdge_map, ← hcomp u₁ a₁, ← hcomp v₁ a₁] at hm₁
          rw [binRelEdge_map, ← hcomp u₂ a₂, ← hcomp v₂ a₂] at hm₂
          exact (iInf_le _ ⟨k, u₁ ≫ a₁, u₂ ≫ a₂⟩).trans
            (alphaModelLVal_alphaL hcard l₀ withRefl (D.obj k) hm₁ hm₂))
      (fun x y x' y' ↦ Quotient.inductionOn x fun p ↦ Quotient.inductionOn y fun q ↦
        Quotient.inductionOn x' fun p' ↦ Quotient.inductionOn y' fun q' h1 h2 ↦ by
          obtain ⟨k₁, u₁, v₁, hα₁⟩ := h1; obtain ⟨k₂, u₂, v₂, hα₂⟩ := h2
          let k := IsFiltered.max k₁ k₂; let a₁ := IsFiltered.leftToMax k₁ k₂
          let a₂ := IsFiltered.rightToMax k₁ k₂
          have hcomp {j₁ j₂ j₃ : J} (f₁ : j₁ ⟶ j₂) (f₂ : j₂ ⟶ j₃) (z : D.obj j₁) :
              (D.map (f₁ ≫ f₂)).hom z = (D.map f₂).hom ((D.map f₁).hom z) :=
            DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (D.map_comp f₁ f₂)) z
          have hm₁ := (D.map a₁).hom.map_edges hα₁
          have hm₂ := (D.map a₂).hom.map_edges hα₂
          rw [binRelEdge_map, ← hcomp u₁ a₁, ← hcomp v₁ a₁] at hm₁
          rw [binRelEdge_map, ← hcomp u₂ a₂, ← hcomp v₂ a₂] at hm₂
          exact (iInf_le _ ⟨k, v₁ ≫ a₁, v₂ ≫ a₂⟩).trans
            (alphaModelLVal_alphaR hcard l₀ withRefl (D.obj k) hm₁ hm₂))⟩

private noncomputable def filteredAlphaColimitCocone {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel (alphaTheoryChoice hcard l₀ withRefl)) : Cocone D where
  pt := filteredAlphaColimitPt hcard l₀ withRefl D
  ι :=
    { app j :=
        let fn : (D.obj j).obj.carrier → filteredAlphaQ hcard l₀ withRefl D :=
          fun a ↦ Quotient.mk (filteredAlphaSetoid hcard l₀ withRefl D) ⟨j, a⟩
        ObjectProperty.homMk
          ⟨fn, fun e he ↦ by
            obtain ⟨sym, x, y, rfl⟩ := exists_binRelEdge e
            change (binRelEdge sym x y).map fn ∈
              binRelEdges (X := filteredAlphaQ hcard l₀ withRefl D) _
            rw [binRelEdge_map fn, mem_binRelEdges]
            cases sym with
            | none => exact ⟨j, 𝟙 j, 𝟙 j, by rw [D.map_id]; exact he⟩
            | some p =>
              refine (iInf_le _ ⟨j, 𝟙 j, 𝟙 j⟩).trans ?_
              rw [D.map_id]
              exact (alphaModelLVal_le_iff hcard l₀ withRefl (D.obj j) p x y).2 he⟩
      naturality {j₁ j₂} u := by
        refine ObjectProperty.hom_ext _ (RelStr.hom_ext fun a ↦ Quotient.sound ?_)
        exact ⟨j₂, 𝟙 j₂, u, by rw [D.map_id]; rfl⟩ }

private noncomputable def isColimitFilteredAlphaColimitCocone {J : Type u} [SmallCategory J]
    [IsFiltered J] (D : J ⥤ HornModel (alphaTheoryChoice hcard l₀ withRefl)) :
    IsColimit (filteredAlphaColimitCocone hcard l₀ withRefl D) where
  desc s :=
    let fQ : filteredAlphaQ hcard l₀ withRefl D → s.pt.obj.carrier :=
      Quotient.lift (fun p ↦ (s.ι.app p.1).hom p.2) fun p q ⟨k, u, v, h⟩ ↦ by
        have h1 : (s.ι.app p.1).hom p.2 = (s.ι.app k).hom ((D.map u).hom p.2) :=
          (DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (s.w u)) p.2).symm
        have h2 : (s.ι.app q.1).hom q.2 = (s.ι.app k).hom ((D.map v).hom q.2) :=
          (DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (s.w v)) q.2).symm
        rw [h1, h2, h]
    ObjectProperty.homMk ⟨(fQ : (filteredAlphaColimitCocone hcard l₀ withRefl D).pt.obj.carrier →
        s.pt.obj.carrier), fun e he ↦ by
      obtain ⟨sym, x, y, rfl⟩ := exists_binRelEdge e
      let x' : filteredAlphaQ hcard l₀ withRefl D := x
      let y' : filteredAlphaQ hcard l₀ withRefl D := y
      change (binRelEdge sym x' y').map fQ ∈ s.pt.obj.edges
      rw [binRelEdge_map fQ]
      obtain ⟨p, rfl⟩ := Quotient.exists_rep x'
      obtain ⟨q, rfl⟩ := Quotient.exists_rep y'
      have he' : binRelEdge sym (Quotient.mk (filteredAlphaSetoid hcard l₀ withRefl D) p)
          (Quotient.mk (filteredAlphaSetoid hcard l₀ withRefl D) q) ∈
          binRelEdges (X := filteredAlphaQ hcard l₀ withRefl D) _ := he
      rw [mem_binRelEdges] at he'
      cases sym with
      | none =>
        obtain ⟨k, u, v, hα⟩ := he'
        have hm := (s.ι.app k).hom.map_edges hα
        have hu : (s.ι.app k).hom ((D.map u).hom p.2) = fQ x' :=
          DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (s.w u)) p.2
        have hv : (s.ι.app k).hom ((D.map v).hom q.2) = fQ y' :=
          DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (s.w v)) q.2
        rw [binRelEdge_map, hu, hv] at hm
        exact hm
      | some r =>
        refine (alphaModelLVal_le_iff hcard l₀ withRefl s.pt r _ _).1 (le_trans ?_ he')
        refine le_iInf fun ⟨k, u, v⟩ ↦ ?_
        have h1 : fQ (Quotient.mk _ p) = (s.ι.app k).hom ((D.map u).hom p.2) :=
          (DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (s.w u)) p.2).symm
        have h2 : fQ (Quotient.mk _ q) = (s.ι.app k).hom ((D.map v).hom q.2) :=
          (DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (s.w v)) q.2).symm
        rw [h1, h2]
        exact alphaModelLVal_map_le hcard l₀ withRefl (s.ι.app k) _ _⟩
  fac _ _ := by ext1; exact RelStr.hom_ext fun _ ↦ rfl
  uniq s m hm := by
    ext1; refine RelStr.hom_ext fun x ↦ ?_
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    exact DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (hm p.1)) p.2

private noncomputable def filteredAlphaColimitIso {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel (alphaTheoryChoice hcard l₀ withRefl))
    {c : Cocone D} (hc : IsColimit c) :
    (filteredAlphaColimitCocone hcard l₀ withRefl D).pt ≅ c.pt :=
  (isColimitFilteredAlphaColimitCocone hcard l₀ withRefl D).coconePointUniqueUpToIso hc

private lemma filteredAlphaColimitIso_hom_ι {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel (alphaTheoryChoice hcard l₀ withRefl))
    {c : Cocone D} (hc : IsColimit c) (j : J) (x : D.obj j) :
    (filteredAlphaColimitIso hcard l₀ withRefl D hc).hom.hom
      (((filteredAlphaColimitCocone hcard l₀ withRefl D).ι.app j).hom x) = (c.ι.app j).hom x :=
  DFunLike.congr_fun (congrArg InducedCategory.Hom.hom
    ((isColimitFilteredAlphaColimitCocone hcard l₀ withRefl D).comp_coconePointUniqueUpToIso_hom
      hc j)) x

private lemma filteredAlphaColimitIso_inv_ι {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel (alphaTheoryChoice hcard l₀ withRefl))
    {c : Cocone D} (hc : IsColimit c) (j : J) (x : D.obj j) :
    (filteredAlphaColimitIso hcard l₀ withRefl D hc).inv.hom ((c.ι.app j).hom x) =
      ((filteredAlphaColimitCocone hcard l₀ withRefl D).ι.app j).hom x :=
  DFunLike.congr_fun (congrArg InducedCategory.Hom.hom
    ((isColimitFilteredAlphaColimitCocone hcard l₀ withRefl D).comp_coconePointUniqueUpToIso_inv
      hc j)) x

/-- Equality criterion in any filtered colimit `c` of models of `alphaTheoryChoice`. -/
lemma filteredColimit_eq_iff {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel (alphaTheoryChoice hcard l₀ withRefl))
    {c : Cocone D} (hc : IsColimit c) (j₁ j₂ : J) (x : D.obj j₁) (y : D.obj j₂) :
    (c.ι.app j₁).hom x = (c.ι.app j₂).hom y ↔
      filteredAlphaRel hcard l₀ withRefl D ⟨j₁, x⟩ ⟨j₂, y⟩ := by
  let eColim := filteredAlphaColimitIso hcard l₀ withRefl D hc
  have hinj : Function.Injective eColim.hom.hom :=
    ((isIso_relStr_iff _).1 ((ObjectProperty.isIso_hom_iff _).2 inferInstance)).2.1
  rw [← filteredAlphaColimitIso_hom_ι hcard l₀ withRefl D hc j₁ x,
    ← filteredAlphaColimitIso_hom_ι hcard l₀ withRefl D hc j₂ y, hinj.eq_iff]
  exact Quotient.eq (r := filteredAlphaSetoid hcard l₀ withRefl D)

/-- Edge criterion for `α` in any filtered colimit `c` of models of `alphaTheoryChoice`. -/
lemma filteredColimit_alpha_iff {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel (alphaTheoryChoice hcard l₀ withRefl))
    {c : Cocone D} (hc : IsColimit c) (j₁ j₂ : J) (x : D.obj j₁) (y : D.obj j₂) :
    latticeAlphaNoneEdge ((c.ι.app j₁).hom x) ((c.ι.app j₂).hom y) ∈ c.pt.obj.edges ↔
      filteredAlphaPred hcard l₀ withRefl D ⟨j₁, x⟩ ⟨j₂, y⟩ := by
  let cQ := filteredAlphaColimitCocone hcard l₀ withRefl D
  let eColim := filteredAlphaColimitIso hcard l₀ withRefl D hc
  have hemb : eColim.hom.hom.IsEmbedding :=
    ((isIso_relStr_iff _).1 ((ObjectProperty.isIso_hom_iff _).2 inferInstance)).2
  rw [← filteredAlphaColimitIso_hom_ι hcard l₀ withRefl D hc j₁ x,
    ← filteredAlphaColimitIso_hom_ι hcard l₀ withRefl D hc j₂ y]
  change binRelEdge (none : Option (Set.univ : Set L))
      (eColim.hom.hom ((cQ.ι.app j₁).hom x)) (eColim.hom.hom ((cQ.ι.app j₂).hom y)) ∈
      c.pt.obj.edges ↔ _
  rw [← binRelEdge_map eColim.hom.hom none ((cQ.ι.app j₁).hom x) ((cQ.ι.app j₂).hom y),
    hemb.map_edges_iff]
  let xQ : filteredAlphaQ hcard l₀ withRefl D := (cQ.ι.app j₁).hom x
  let yQ : filteredAlphaQ hcard l₀ withRefl D := (cQ.ι.app j₂).hom y
  change binRelEdge (none : Option (Set.univ : Set L)) xQ yQ ∈
    binRelEdges (X := filteredAlphaQ hcard l₀ withRefl D) _ ↔ _
  exact mem_binRelEdges (X := filteredAlphaQ hcard l₀ withRefl D) _ none xQ yQ

/-- Exact `L`-value formula in any filtered colimit `c` of models of `alphaTheoryChoice`. -/
lemma filteredColimit_lVal_eq {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel (alphaTheoryChoice hcard l₀ withRefl))
    {c : Cocone D} (hc : IsColimit c) (j₁ j₂ : J) (x : D.obj j₁) (y : D.obj j₂) :
    alphaModelLVal hcard l₀ withRefl c.pt ((c.ι.app j₁).hom x) ((c.ι.app j₂).hom y) =
      filteredLVal hcard l₀ withRefl D ⟨j₁, x⟩ ⟨j₂, y⟩ := by
  let cQ := filteredAlphaColimitCocone hcard l₀ withRefl D
  let eColim := filteredAlphaColimitIso hcard l₀ withRefl D hc
  have hq : alphaModelLVal hcard l₀ withRefl cQ.pt ((cQ.ι.app j₁).hom x) ((cQ.ι.app j₂).hom y) =
      filteredLVal hcard l₀ withRefl D ⟨j₁, x⟩ ⟨j₂, y⟩ := by
    refine le_antisymm ?_ (le_sInf ?_)
    · exact sInf_le ⟨⟨filteredLVal hcard l₀ withRefl D ⟨j₁, x⟩ ⟨j₂, y⟩, Set.mem_univ _⟩,
        (mem_binRelEdges (X := filteredAlphaQ hcard l₀ withRefl D) _ _ _ _).2 le_rfl, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (mem_binRelEdges (X := filteredAlphaQ hcard l₀ withRefl D) _ (some p) _ _).1 hp
  refine le_antisymm ?_ ?_
  · have hm := alphaModelLVal_map_le hcard l₀ withRefl eColim.hom
      ((cQ.ι.app j₁).hom x) ((cQ.ι.app j₂).hom y)
    rwa [filteredAlphaColimitIso_hom_ι, filteredAlphaColimitIso_hom_ι, hq] at hm
  · have hm := alphaModelLVal_map_le hcard l₀ withRefl eColim.inv
      ((c.ι.app j₁).hom x) ((c.ι.app j₂).hom y)
    rwa [filteredAlphaColimitIso_inv_ι, filteredAlphaColimitIso_inv_ι, hq] at hm

/-- Diagonal infimum identity for `filteredLVal` indexed by single-leg morphisms `j ⟶ k`. -/
lemma alphaModel_filteredLVal_diag {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ HornModel (alphaTheoryChoice hcard l₀ withRefl))
    (j : J) (x y : D.obj j) :
    (⨅ (t : Σ k : J, (j ⟶ k)),
        alphaModelLVal hcard l₀ withRefl (D.obj t.1) ((D.map t.2).hom x) ((D.map t.2).hom y)) =
      filteredLVal hcard l₀ withRefl D ⟨j, x⟩ ⟨j, y⟩ := by
  refine le_antisymm ?_ (le_iInf fun t ↦
    iInf_le (fun s : Σ k : J, (j ⟶ k) × (j ⟶ k) ↦ alphaModelLVal hcard l₀ withRefl
      (D.obj s.1) ((D.map s.2.1).hom x) ((D.map s.2.2).hom y)) ⟨t.1, t.2, t.2⟩)
  refine le_iInf fun ⟨k, a, b₀⟩ ↦ ?_
  let e := IsFiltered.coeqHom a b₀
  have hc : a ≫ e = b₀ ≫ e := IsFiltered.coeq_condition a b₀
  have hcomp (u : j ⟶ k) (z : D.obj j) :
      (D.map (u ≫ e)).hom z = (D.map e).hom ((D.map u).hom z) :=
    DFunLike.congr_fun (congrArg InducedCategory.Hom.hom (D.map_comp u e)) z
  refine (iInf_le _ ⟨IsFiltered.coeq a b₀, a ≫ e⟩).trans ?_
  have hle := alphaModelLVal_map_le hcard l₀ withRefl (D.map e) ((D.map a).hom x) ((D.map b₀).hom y)
  have h1 : (D.map (a ≫ e)).hom x = (D.map e).hom ((D.map a).hom x) := hcomp a x
  have h2 : (D.map (a ≫ e)).hom y = (D.map e).hom ((D.map b₀).hom y) := by
    rw [hc]; exact hcomp b₀ y
  rwa [h1, h2]

end FilteredAlphaColimits

end Papers.arxiv_2107_03880
end
