module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, Valia Mitsou, "Fine-grained
   Meta-Theorems for Vertex Integrity", arXiv:2109.10333, https://arxiv.org/abs/2109.10333, DOI:
   https://doi.org/10.46298/lmcs-20(4:18)2024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10333.Prenex

/-!
# Universal Prenex Normal Form Conversion (`toPrenexFresh`)

This module defines a universal prenex normal form converter `PrenexMSO.toPrenexFresh` mapping any
`MSOFormula` to a `PrenexMSO` sentence with the exact same FO and MSO quantifier counts and
identical semantics on every nonempty graph whenever all constants and binders lie below `fresh`
and no binder captures a free constant of the same index.

## Main definitions

* `PrenexMSO.prenexNeg`, `PrenexMSO.prenexOr`, `PrenexMSO.prenexAnd`, `PrenexMSO.prenexExistsV`,
  `PrenexMSO.prenexForallV`, `PrenexMSO.prenexExistsS`: prenex combinators.
* `PrenexMSO.toPrenexFresh`: universal prenex normal form converter with fresh-index allocation.
* `PrenexMSO.HasVConst`, `PrenexMSO.HasSConst`, `PrenexMSO.HasBinder`,
  `PrenexMSO.NoConstCapture`, `PrenexMSO.ConstsBelow`, `PrenexMSO.BindersBelow`: scoping predicates.

## Main results

* `PrenexMSO.foCount_toPrenexFresh`, `PrenexMSO.msoCount_toPrenexFresh`,
  `PrenexMSO.isFO_toPrenexFresh`: exact quantifier-count preservation.
* `PrenexMSO.models_toPrenexFresh_iff`: semantic equivalence on all nonempty graphs.
-/

public section

namespace Papers.arxiv_2109_10333

open Triplet MSOFormula

namespace PrenexMSO

/-- Negate a `PrenexMSO` sentence by flipping every quantifier's polarity and appending `neg`. -/
@[expose] def prenexNeg (φ : PrenexMSO) : PrenexMSO :=
  ⟨φ.quantifiers.map fun q => ⟨q.isSet, !q.isUniversal, q.idx⟩,
    φ.matrix ++ [⟨4, 0, 0⟩]⟩

/-- Disjunction of two `PrenexMSO` sentences (sound on all nonempty graphs when bound indices
are disjoint). -/
@[expose] def prenexOr (φ ψ : PrenexMSO) : PrenexMSO :=
  ⟨φ.quantifiers ++ ψ.quantifiers, φ.matrix ++ ψ.matrix ++ [⟨3, 0, 0⟩]⟩

/-- Conjunction of two `PrenexMSO` sentences (sound on all nonempty graphs when bound indices
are disjoint). -/
@[expose] def prenexAnd (φ ψ : PrenexMSO) : PrenexMSO :=
  prenexNeg (prenexOr (prenexNeg φ) (prenexNeg ψ))

/-- Prepend an existential vertex quantifier. -/
@[expose] def prenexExistsV (i : ℕ) (φ : PrenexMSO) : PrenexMSO :=
  ⟨⟨false, false, i⟩ :: φ.quantifiers, φ.matrix⟩

/-- Prepend a universal vertex quantifier. -/
@[expose] def prenexForallV (i : ℕ) (φ : PrenexMSO) : PrenexMSO :=
  ⟨⟨false, true, i⟩ :: φ.quantifiers, φ.matrix⟩

/-- Prepend an existential set quantifier. -/
@[expose] def prenexExistsS (i : ℕ) (φ : PrenexMSO) : PrenexMSO :=
  ⟨⟨true, false, i⟩ :: φ.quantifiers, φ.matrix⟩

/-- Universal prenex normal form conversion (`MSOFormula → PrenexMSO`) allocating fresh indices
starting at `fresh`. -/
@[expose] def toPrenexFresh : (φ : MSOFormula) → ℕ → PrenexMSO × ℕ
  | .mem (.const i) (.const j), fresh => (⟨[], [⟨0, i, j⟩]⟩, fresh)
  | .mem _ _, fresh => (⟨[], [⟨5, 0, 0⟩]⟩, fresh)
  | .eq (.const i) (.const j), fresh => (⟨[], [⟨1, i, j⟩]⟩, fresh)
  | .eq _ _, fresh => (⟨[], [⟨5, 0, 0⟩]⟩, fresh)
  | .adj (.const i) (.const j), fresh => (⟨[], [⟨2, i, j⟩]⟩, fresh)
  | .adj _ _, fresh => (⟨[], [⟨5, 0, 0⟩]⟩, fresh)
  | .or φ ψ, fresh =>
    let r₁ := toPrenexFresh φ fresh
    let r₂ := toPrenexFresh ψ r₁.2
    (prenexOr r₁.1 r₂.1, r₂.2)
  | .neg φ, fresh =>
    let r := toPrenexFresh φ fresh
    (prenexNeg r.1, r.2)
  | .existsV i φ, fresh =>
    let r := toPrenexFresh (φ.substV i fresh) (fresh + 1)
    (prenexExistsV fresh r.1, r.2)
  | .existsS i φ, fresh =>
    let r := toPrenexFresh (φ.substS i fresh) (fresh + 1)
    (prenexExistsS fresh r.1, r.2)
termination_by φ => φ.depth
decreasing_by
  all_goals simp

/-- Whether vertex constant `.const c` occurs in `φ`. -/
@[expose] def HasVConst (c : ℕ) : MSOFormula → Prop
  | .mem y _ => y = .const c
  | .eq y₁ y₂ => y₁ = .const c ∨ y₂ = .const c
  | .adj y₁ y₂ => y₁ = .const c ∨ y₂ = .const c
  | .or φ ψ => HasVConst c φ ∨ HasVConst c ψ
  | .neg φ => HasVConst c φ
  | .existsV _ φ => HasVConst c φ
  | .existsS _ φ => HasVConst c φ

/-- Whether set constant `.const c` occurs in `φ`. -/
@[expose] def HasSConst (c : ℕ) : MSOFormula → Prop
  | .mem _ Y => Y = .const c
  | .eq _ _ => False
  | .adj _ _ => False
  | .or φ ψ => HasSConst c φ ∨ HasSConst c ψ
  | .neg φ => HasSConst c φ
  | .existsV _ φ => HasSConst c φ
  | .existsS _ φ => HasSConst c φ

/-- Whether `existsV j` occurs in `φ`. -/
@[expose] def HasVBinder (j : ℕ) : MSOFormula → Prop
  | .mem _ _ | .eq _ _ | .adj _ _ => False
  | .or φ ψ => HasVBinder j φ ∨ HasVBinder j ψ
  | .neg φ => HasVBinder j φ
  | .existsV i φ => i = j ∨ HasVBinder j φ
  | .existsS _ φ => HasVBinder j φ

/-- Whether `existsS j` occurs in `φ`. -/
@[expose] def HasSBinder (j : ℕ) : MSOFormula → Prop
  | .mem _ _ | .eq _ _ | .adj _ _ => False
  | .or φ ψ => HasSBinder j φ ∨ HasSBinder j ψ
  | .neg φ => HasSBinder j φ
  | .existsV _ φ => HasSBinder j φ
  | .existsS i φ => i = j ∨ HasSBinder j φ

/-- Every `.const c` appearing in `φ` satisfies `c < bound`. -/
@[expose] def ConstsBelow (bound : ℕ) (φ : MSOFormula) : Prop :=
  (∀ c, HasVConst c φ → c < bound) ∧ (∀ c, HasSConst c φ → c < bound)

/-- Every binder `existsV j` or `existsS j` appearing in `φ` satisfies `j < bound`. -/
@[expose] def BindersBelow (bound : ℕ) (φ : MSOFormula) : Prop :=
  (∀ j, HasVBinder j φ → j < bound) ∧ (∀ j, HasSBinder j φ → j < bound)

/-- No binder `existsV i` (resp. `existsS i`) in `φ` shadows a pre-existing vertex (resp. set)
constant `.const i` inside its body. Holds trivially for every closed sentence without constants. -/
@[expose] def NoConstCapture : MSOFormula → Prop
  | .mem _ _ | .eq _ _ | .adj _ _ => True
  | .or φ ψ => NoConstCapture φ ∧ NoConstCapture ψ
  | .neg φ => NoConstCapture φ
  | .existsV i φ => ¬ HasVConst i φ ∧ NoConstCapture φ
  | .existsS i φ => ¬ HasSConst i φ ∧ NoConstCapture φ

private theorem hasVConst_substV_iff (c i k : ℕ) (φ : MSOFormula) :
    HasVConst c (φ.substV i k) → HasVConst c φ ∨ c = k := by induction φ with
  | mem y Y =>
    simp only [substV_mem,       HasVConst]
    split_ifs <;> intro h
    · right; exact (AtomTerm.const.inj h).symm
    · left; exact h
  | eq y₁ y₂ | adj y₁ y₂ =>
    simp only [substV_eq, substV_adj,       HasVConst]
    intro h; rcases h with h | h
    · split_ifs at h
      · exact Or.inr (AtomTerm.const.inj h).symm
      · exact Or.inl (Or.inl h)
    · split_ifs at h
      · exact Or.inr (AtomTerm.const.inj h).symm
      · exact Or.inl (Or.inr h)
  | or a b iha ihb =>
    simp only [substV_or,       HasVConst]
    rintro (h | h)
    · rcases iha h with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr h'
    · rcases ihb h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
  | neg a ih => exact ih
  | existsV j a ih =>
    simp only [substV_existsV]; split_ifs
    · exact Or.inl
    · exact ih
  | existsS _ a ih => exact ih

private theorem hasSConst_substV (c i k : ℕ) (φ : MSOFormula) :
    HasSConst c (φ.substV i k) ↔ HasSConst c φ := by induction φ with
  | mem _ _ | eq _ _ | adj _ _ => rfl
  | or a b iha ihb => simp [ HasSConst, iha, ihb]
  | neg a ih => exact ih
  | existsV j a ih => simp only [substV_existsV]; split_ifs <;> [rfl; exact ih]
  | existsS _ a ih => exact ih

private theorem hasVConst_substS (c i k : ℕ) (φ : MSOFormula) :
    HasVConst c (φ.substS i k) ↔ HasVConst c φ := by induction φ with
  | mem _ _ | eq _ _ | adj _ _ => rfl
  | or a b iha ihb => simp [ HasVConst, iha, ihb]
  | neg a ih => exact ih
  | existsV _ a ih => exact ih
  | existsS j a ih => simp only [      substS_existsS]; split_ifs <;> [rfl; exact ih]

private theorem hasSConst_substS_iff (c i k : ℕ) (φ : MSOFormula) :
    HasSConst c (φ.substS i k) → HasSConst c φ ∨ c = k := by induction φ with
  | mem y Y =>
    simp only [substS_mem,       HasSConst]
    split_ifs <;> intro h
    · right; exact (AtomTerm.const.inj h).symm
    · left; exact h
  | eq _ _ | adj _ _ => simp [ HasSConst]
  | or a b iha ihb =>
    simp only [substS_or,       HasSConst]
    rintro (h | h)
    · rcases iha h with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr h'
    · rcases ihb h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
  | neg a ih => exact ih
  | existsV _ a ih => exact ih
  | existsS j a ih =>
    simp only [      substS_existsS]; split_ifs
    · exact Or.inl
    · exact ih

private theorem hasVBinder_substV (c i k : ℕ) (φ : MSOFormula) :
    HasVBinder c (φ.substV i k) ↔ HasVBinder c φ := by induction φ with
  | mem _ _ | eq _ _ | adj _ _ => rfl
  | or a b iha ihb => simp [ HasVBinder, iha, ihb]
  | neg a ih => exact ih
  | existsV j a ih => simp only [substV_existsV]; split_ifs <;> [rfl; simp [HasVBinder, ih]]
  | existsS _ a ih => exact ih

private theorem hasSBinder_substV (c i k : ℕ) (φ : MSOFormula) :
    HasSBinder c (φ.substV i k) ↔ HasSBinder c φ := by induction φ with
  | mem _ _ | eq _ _ | adj _ _ => rfl
  | or a b iha ihb => simp [ HasSBinder, iha, ihb]
  | neg a ih => exact ih
  | existsV j a ih => simp only [substV_existsV]; split_ifs <;> [rfl; exact ih]
  | existsS j a ih => simp [ HasSBinder, ih]

private theorem hasVBinder_substS (c i k : ℕ) (φ : MSOFormula) :
    HasVBinder c (φ.substS i k) ↔ HasVBinder c φ := by induction φ with
  | mem _ _ | eq _ _ | adj _ _ => rfl
  | or a b iha ihb => simp [ HasVBinder, iha, ihb]
  | neg a ih => exact ih
  | existsV j a ih => simp [ HasVBinder, ih]
  | existsS j a ih => simp only [      substS_existsS]; split_ifs <;> [rfl; exact ih]

private theorem hasSBinder_substS (c i k : ℕ) (φ : MSOFormula) :
    HasSBinder c (φ.substS i k) ↔ HasSBinder c φ := by induction φ with
  | mem _ _ | eq _ _ | adj _ _ => rfl
  | or a b iha ihb => simp [ HasSBinder, iha, ihb]
  | neg a ih => exact ih
  | existsV _ a ih => exact ih
  | existsS j a ih =>
    simp only [      substS_existsS]; split_ifs <;> [rfl; simp [HasSBinder, ih]]

private theorem substV_comm (i k j m : ℕ) (hji : j ≠ i) (hjk : j ≠ k) (him : i ≠ m)
    (φ : MSOFormula) : (φ.substV i k).substV j m = (φ.substV j m).substV i k := by
  induction φ with
  | mem y Y =>
    simp only [substV_mem]; congr 1
    cases y with
    | const c => simp
    | var v =>
      by_cases h1 : v = i <;> by_cases h2 : v = j <;> simp_all
  | eq y₁ y₂ | adj y₁ y₂ =>
    simp only [substV_eq, substV_adj]; congr 1
    · cases y₁ with
      | const c => simp
      | var v => by_cases h1 : v = i <;> by_cases h2 : v = j <;> simp_all
    · cases y₂ with
      | const c => simp
      | var v => by_cases h1 : v = i <;> by_cases h2 : v = j <;> simp_all
  | or a b iha ihb => simp [ iha, ihb]
  | neg a ih => simp [ ih]
  | existsV r a ih =>
    simp only [substV_existsV]
    by_cases h1 : r = i
    · subst h1; simp [ hji.symm]
    · by_cases h2 : r = j
      · subst h2; simp [ hji]
      · simp [ h1, h2, ih]
  | existsS _ a ih => simp [ ih]

private theorem substV_substS_comm (i k j m : ℕ) (φ : MSOFormula) :
    (φ.substV i k).substS j m = (φ.substS j m).substV i k := by induction φ with
  | mem _ _ | eq _ _ | adj _ _ => rfl
  | or a b iha ihb => simp [ iha, ihb]
  | neg a ih => simp [ ih]
  | existsV r a ih =>
    simp only [substV_existsV, substS_existsV]
    split_ifs <;> simp [ ih]
  | existsS r a ih =>
    simp only [      substV_existsS,         substS_existsS]
    split_ifs <;> simp [ ih]

private theorem substS_comm (i k j m : ℕ) (hji : j ≠ i) (hjk : j ≠ k) (him : i ≠ m)
    (φ : MSOFormula) : (φ.substS i k).substS j m = (φ.substS j m).substS i k := by
  induction φ with
  | mem y Y =>
    simp only [substS_mem]; congr 1
    cases Y with
    | const c => simp
    | var v => by_cases h1 : v = i <;> by_cases h2 : v = j <;> simp_all
  | eq _ _ | adj _ _ => rfl
  | or a b iha ihb => simp [ iha, ihb]
  | neg a ih => simp [ ih]
  | existsV _ a ih => simp [ ih]
  | existsS r a ih =>
    simp only [      substS_existsS]
    by_cases h1 : r = i
    · subst h1; simp [ hji.symm]
    · by_cases h2 : r = j
      · subst h2; simp [ hji]
      · simp [ h1, h2, ih]

private theorem noConstCapture_substV {φ : MSOFormula} (hnc : NoConstCapture φ)
    {i k : ℕ} (hkb : ¬ HasVBinder k φ) : NoConstCapture (φ.substV i k) := by induction φ with
  | mem _ _ | eq _ _ | adj _ _ => trivial
  | or a b iha ihb =>
    exact ⟨iha hnc.1 (fun h => hkb (Or.inl h)), ihb hnc.2 (fun h => hkb (Or.inr h))⟩
  | neg a ih => exact ih hnc hkb
  | existsV j a ih =>
    simp only [substV_existsV]; split_ifs
    · exact hnc
    · refine ⟨fun hc => ?_, ih hnc.2 (fun h => hkb (Or.inr h))⟩
      rcases hasVConst_substV_iff j i k a hc with h | rfl
      · exact hnc.1 h
      · exact hkb (Or.inl rfl)
  | existsS j a ih => exact ⟨by rw [hasSConst_substV]; exact hnc.1, ih hnc.2 hkb⟩

private theorem noConstCapture_substS {φ : MSOFormula} (hnc : NoConstCapture φ)
    {i k : ℕ} (hkb : ¬ HasSBinder k φ) : NoConstCapture (φ.substS i k) := by induction φ with
  | mem _ _ | eq _ _ | adj _ _ => trivial
  | or a b iha ihb =>
    exact ⟨iha hnc.1 (fun h => hkb (Or.inl h)), ihb hnc.2 (fun h => hkb (Or.inr h))⟩
  | neg a ih => exact ih hnc hkb
  | existsV j a ih => exact ⟨by rw [hasVConst_substS]; exact hnc.1, ih hnc.2 hkb⟩
  | existsS j a ih =>
    simp only [      substS_existsS]; split_ifs
    · exact hnc
    · refine ⟨fun hc => ?_, ih hnc.2 (fun h => hkb (Or.inr h))⟩
      rcases hasSConst_substS_iff j i k a hc with h | rfl
      · exact hnc.1 h
      · exact hkb (Or.inl rfl)

theorem foCount_toPrenexFresh (φ : MSOFormula) (fresh : ℕ) :
    (toPrenexFresh φ fresh).1.foCount = φ.foQuantifiers := by
  suffices ∀ (n : ℕ) (φ : MSOFormula), φ.depth ≤ n →
      ∀ fresh, (toPrenexFresh φ fresh).1.foCount = φ.foQuantifiers from
    this φ.depth φ le_rfl fresh
  intro n
  induction n with
  | zero =>
    intro φ hdepth fresh
    cases φ with
    | mem y Y =>
      cases y <;> cases Y <;> (unfold toPrenexFresh; simp [foCount_eq_countP,
      foQuantifiers])
    | eq y₁ y₂ =>
      cases y₁ <;> cases y₂ <;> (unfold toPrenexFresh; simp [foCount_eq_countP,
      foQuantifiers])
    | adj y₁ y₂ =>
      cases y₁ <;> cases y₂ <;> (unfold toPrenexFresh; simp [foCount_eq_countP,
      foQuantifiers])
    | or _ _ | neg _ | existsV _ _ | existsS _ _ => simp at hdepth
  | succ n ih =>
    intro φ hdepth fresh
    cases φ with
    | mem y Y =>
      cases y <;> cases Y <;> (unfold toPrenexFresh; simp [foCount_eq_countP,
      foQuantifiers])
    | eq y₁ y₂ =>
      cases y₁ <;> cases y₂ <;> (unfold toPrenexFresh; simp [foCount_eq_countP,
      foQuantifiers])
    | adj y₁ y₂ =>
      cases y₁ <;> cases y₂ <;> (unfold toPrenexFresh; simp [foCount_eq_countP,
      foQuantifiers])
    | or a b =>
      simp only [depth_or] at hdepth
      have h1 := ih a (by omega) fresh
      have h2 := ih b (by omega) (toPrenexFresh a fresh).2
      unfold toPrenexFresh
      simp only [prenexOr, foCount_eq_countP, foQuantifiers, List.countP_append] at h1 h2 ⊢
      omega
    | neg a =>
      simp only [depth_neg] at hdepth
      have h1 := ih a (by omega) fresh
      unfold toPrenexFresh
      simp only [prenexNeg, foCount_eq_countP, foQuantifiers, List.countP_map,
        Function.comp_def] at h1 ⊢
      exact h1
    | existsV i a =>
      simp only [depth_existsV] at hdepth
      unfold toPrenexFresh
      simp only [prenexExistsV, foCount_eq_countP, List.countP_cons, Bool.not_false,
        ↓reduceIte, foQuantifiers]
      have := ih (a.substV i fresh) (by simp; omega) (fresh + 1)
      simp only [foCount_eq_countP, MSOFormula.foQuantifiers_substV] at this
      omega
    | existsS i a =>
      simp only [        depth_existsS] at hdepth
      unfold toPrenexFresh
      simp only [prenexExistsS, foCount_eq_countP, List.countP_cons, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, foQuantifiers]
      have := ih (a.substS i fresh) (by simp; omega) (fresh + 1)
      simp only [foCount_eq_countP, MSOFormula.foQuantifiers_substS] at this
      omega

theorem msoCount_toPrenexFresh (φ : MSOFormula) (fresh : ℕ) :
    (toPrenexFresh φ fresh).1.msoCount = φ.msoQuantifiers := by
  suffices ∀ (n : ℕ) (φ : MSOFormula), φ.depth ≤ n →
      ∀ fresh, (toPrenexFresh φ fresh).1.msoCount = φ.msoQuantifiers from
    this φ.depth φ le_rfl fresh
  intro n
  induction n with
  | zero =>
    intro φ hdepth fresh
    cases φ with
    | mem y Y =>
      cases y <;> cases Y <;> (unfold toPrenexFresh; simp [msoCount_eq_countP,
      msoQuantifiers])
    | eq y₁ y₂ =>
      cases y₁ <;> cases y₂ <;> (unfold toPrenexFresh; simp [msoCount_eq_countP,
      msoQuantifiers])
    | adj y₁ y₂ =>
      cases y₁ <;> cases y₂ <;> (unfold toPrenexFresh; simp [msoCount_eq_countP,
      msoQuantifiers])
    | or _ _ | neg _ | existsV _ _ | existsS _ _ => simp at hdepth
  | succ n ih =>
    intro φ hdepth fresh
    cases φ with
    | mem y Y =>
      cases y <;> cases Y <;> (unfold toPrenexFresh; simp [msoCount_eq_countP,
      msoQuantifiers])
    | eq y₁ y₂ =>
      cases y₁ <;> cases y₂ <;> (unfold toPrenexFresh; simp [msoCount_eq_countP,
      msoQuantifiers])
    | adj y₁ y₂ =>
      cases y₁ <;> cases y₂ <;> (unfold toPrenexFresh; simp [msoCount_eq_countP,
      msoQuantifiers])
    | or a b =>
      simp only [depth_or] at hdepth
      have h1 := ih a (by omega) fresh
      have h2 := ih b (by omega) (toPrenexFresh a fresh).2
      unfold toPrenexFresh
      simp only [prenexOr, msoCount_eq_countP, msoQuantifiers, List.countP_append] at h1 h2 ⊢
      omega
    | neg a =>
      simp only [depth_neg] at hdepth
      have h1 := ih a (by omega) fresh
      unfold toPrenexFresh
      simp only [prenexNeg, msoCount_eq_countP, msoQuantifiers, List.countP_map,
        Function.comp_def] at h1 ⊢
      exact h1
    | existsV i a =>
      simp only [depth_existsV] at hdepth
      unfold toPrenexFresh
      simp only [prenexExistsV, msoCount_eq_countP, List.countP_cons,
        Bool.false_eq_true, ↓reduceIte, msoQuantifiers]
      have := ih (a.substV i fresh) (by simp; omega) (fresh + 1)
      simp only [msoCount_eq_countP, MSOFormula.msoQuantifiers_substV] at this
      omega
    | existsS i a =>
      simp only [        depth_existsS] at hdepth
      unfold toPrenexFresh
      simp only [prenexExistsS, msoCount_eq_countP, List.countP_cons, ↓reduceIte, msoQuantifiers]
      have := ih (a.substS i fresh) (by simp; omega) (fresh + 1)
      simp only [msoCount_eq_countP, MSOFormula.msoQuantifiers_substS] at this
      omega

theorem isFO_toPrenexFresh {φ : MSOFormula} (hfo : φ.IsFO) (fresh : ℕ) :
    (toPrenexFresh φ fresh).1.isFO = true := by
  have h := msoCount_toPrenexFresh φ fresh
  rw [hfo.msoQuantifiers_eq_zero] at h
  simp only [isFO_eq_all]
  rw [List.all_eq_true]
  intro q hq
  by_contra hset
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hset
  have hpos : 0 < (toPrenexFresh φ fresh).1.msoCount :=
    List.countP_pos_iff.mpr ⟨q, hq, hset⟩
  omega

/-- Semantic congruence: `Models T φ` depends only on `T.graph`, `T.label` on `HasVConst`, and
`T.color` on `HasSConst`. -/
private theorem models_congr_const {V : Type*} (n : ℕ) (φ : MSOFormula) (hd : φ.depth ≤ n)
    {T₁ T₂ : Triplet V} (hG : T₁.graph = T₂.graph)
    (hL : ∀ c, HasVConst c φ → T₁.label c = T₂.label c)
    (hC : ∀ c, HasSConst c φ → T₁.color c = T₂.color c) :
    Models T₁ φ ↔ Models T₂ φ := by induction n generalizing φ T₁ T₂ with
  | zero =>
    cases φ with
    | mem y Y =>
      cases y <;> cases Y <;> simp only [Models]
      · rw [hL _ rfl, hC _ rfl]
    | eq y₁ y₂ =>
      cases y₁ <;> cases y₂ <;> simp only [Models]
      · rw [hL _ (Or.inl rfl), hL _ (Or.inr rfl)]
    | adj y₁ y₂ =>
      cases y₁ <;> cases y₂ <;> simp only [Models]
      · rw [hG, hL _ (Or.inl rfl), hL _ (Or.inr rfl)]
    | or _ _ | neg _ | existsV _ _ | existsS _ _ => simp at hd
  | succ n ih =>
    cases φ with
    | mem y Y =>
      cases y <;> cases Y <;> simp only [Models]
      · rw [hL _ rfl, hC _ rfl]
    | eq y₁ y₂ =>
      cases y₁ <;> cases y₂ <;> simp only [Models]
      · rw [hL _ (Or.inl rfl), hL _ (Or.inr rfl)]
    | adj y₁ y₂ =>
      cases y₁ <;> cases y₂ <;> simp only [Models]
      · rw [hG, hL _ (Or.inl rfl), hL _ (Or.inr rfl)]
    | or a b =>
      simp only [depth_or] at hd
      simp only [models_or,
        ih a (by omega) hG (fun c hc => hL c (Or.inl hc)) (fun c hc => hC c (Or.inl hc)),
        ih b (by omega) hG (fun c hc => hL c (Or.inr hc)) (fun c hc => hC c (Or.inr hc))]
    | neg a =>
      simp only [depth_neg] at hd
      simp only [models_neg, ih a (by omega) hG hL hC]
    | existsV i a =>
      simp only [depth_existsV] at hd
      simp only [models_existsV]
      refine exists_congr fun v => ih (a.substV i i) (by simp; omega) hG ?_ ?_
      · intro c hc
        rcases hasVConst_substV_iff c i i a hc with hca | rfl
        · by_cases hci : c = i
          · subst hci; simp
          · simp [ hci, hL c hca]
        · simp
      · intro c hc
        exact hC c ((hasSConst_substV c i i a).mp hc)
    | existsS i a =>
      simp only [        depth_existsS] at hd
      simp only [models_existsS]
      refine exists_congr fun S => ih (a.substS i i) (by simp; omega) hG ?_ ?_
      · intro c hc
        exact hL c ((hasVConst_substS c i i a).mp hc)
      · intro c hc
        rcases hasSConst_substS_iff c i i a hc with hca | rfl
        · by_cases hci : c = i
          · subst hci; simp
          · simp [ hci, hC c hca]
        · simp

/-- Renaming a fresh vertex constant `k` in `a.substV i k` matches `a.substV i i`. -/
private theorem models_substV_rename_aux {V : Type*} (n : ℕ) (a : MSOFormula) (hd : a.depth ≤ n)
    (i k : ℕ) (hia : ¬ HasVConst i a) (hka : ¬ HasVConst k a) (hkb : ¬ HasVBinder k a)
    {T₁ T₂ : Triplet V} (hG : T₁.graph = T₂.graph)
    (hL : ∀ c, HasVConst c a → T₁.label c = T₂.label c)
    (hLk : T₁.label k = T₂.label i)
    (hC : ∀ c, HasSConst c a → T₁.color c = T₂.color c) :
    Models T₁ (a.substV i k) ↔ Models T₂ (a.substV i i) := by
  induction n generalizing a T₁ T₂ with
  | zero =>
    cases a with
    | mem y Y =>
      cases Y with
      | var _ => simp [ Models]
      | const d =>
        cases y with
        | const c =>
          have hci : c ≠ i := fun h => hia (by simp [HasVConst, h])
          simp [ Models, hL c rfl, hC d rfl]
        | var v =>
          by_cases hvi : v = i
          · subst hvi; simp [ Models, hLk, hC d rfl]
          · simp [ hvi, Models]
    | eq y₁ y₂ =>
      simp only [substV_eq]
      cases y₁ <;> cases y₂
      · rename_i v₁ v₂
        split_ifs with h1 h2
        · have h1' := AtomTerm.var.inj h1; have h2' := AtomTerm.var.inj h2
          subst h1'; subst h2'; simp only [Models]; rw [hLk]
        · simp only [Models]
        · simp only [Models]
        · simp only [Models]
      · rename_i v₁ c₂
        simp only [show (AtomTerm.const c₂ = .var i) ↔ False by simp, ite_false]
        split_ifs with h1
        · have h1' := AtomTerm.var.inj h1; subst h1'
          simp only [Models]; rw [hLk, hL c₂ (Or.inr rfl)]
        · simp only [Models]
      · rename_i c₁ v₂
        simp only [show (AtomTerm.const c₁ = .var i) ↔ False by simp, ite_false]
        split_ifs with h2
        · have h2' := AtomTerm.var.inj h2; subst h2'
          simp only [Models]; rw [hL c₁ (Or.inl rfl), hLk]
        · simp only [Models]
      · rename_i c₁ c₂
        simp only [show (AtomTerm.const c₁ = .var i) ↔ False by simp,
          show (AtomTerm.const c₂ = .var i) ↔ False by simp, ite_false, Models]
        rw [hL c₁ (Or.inl rfl), hL c₂ (Or.inr rfl)]
    | adj y₁ y₂ =>
      simp only [substV_adj]
      cases y₁ <;> cases y₂
      · rename_i v₁ v₂
        split_ifs with h1 h2
        · have h1' := AtomTerm.var.inj h1; have h2' := AtomTerm.var.inj h2
          subst h1'; subst h2'; simp only [Models]; rw [hG, hLk]
        · simp only [Models]
        · simp only [Models]
        · simp only [Models]
      · rename_i v₁ c₂
        simp only [show (AtomTerm.const c₂ = .var i) ↔ False by simp, ite_false]
        split_ifs with h1
        · have h1' := AtomTerm.var.inj h1; subst h1'
          simp only [Models]; rw [hG, hLk, hL c₂ (Or.inr rfl)]
        · simp only [Models]
      · rename_i c₁ v₂
        simp only [show (AtomTerm.const c₁ = .var i) ↔ False by simp, ite_false]
        split_ifs with h2
        · have h2' := AtomTerm.var.inj h2; subst h2'
          simp only [Models]; rw [hG, hL c₁ (Or.inl rfl), hLk]
        · simp only [Models]
      · rename_i c₁ c₂
        simp only [show (AtomTerm.const c₁ = .var i) ↔ False by simp,
          show (AtomTerm.const c₂ = .var i) ↔ False by simp, ite_false, Models]
        rw [hG, hL c₁ (Or.inl rfl), hL c₂ (Or.inr rfl)]
    | or _ _ | neg _ | existsV _ _ | existsS _ _ => simp at hd
  | succ n ih =>
    cases a with
    | mem _ _ | eq _ _ | adj _ _ => exact ih _ (by simp) hia hka hkb hG hL hLk hC
    | or b₁ b₂ =>
      simp only [depth_or] at hd
      simp only [substV_or,         models_or,
        ih b₁ (by omega) (fun h => hia (Or.inl h)) (fun h => hka (Or.inl h))
          (fun h => hkb (Or.inl h)) hG (fun c hc => hL c (Or.inl hc)) hLk
          (fun c hc => hC c (Or.inl hc)),
        ih b₂ (by omega) (fun h => hia (Or.inr h)) (fun h => hka (Or.inr h))
          (fun h => hkb (Or.inr h)) hG (fun c hc => hL c (Or.inr hc)) hLk
          (fun c hc => hC c (Or.inr hc))]
    | neg b =>
      simp only [depth_neg] at hd
      simp only [substV_neg,         models_neg, ih b (by omega) hia hka hkb hG hL hLk hC]
    | existsV j b =>
      simp only [depth_existsV] at hd
      by_cases hji : j = i
      · subst hji
        simp only [substV_existsV, ↓reduceIte, models_existsV]
        refine exists_congr fun v => models_congr_const _ _ le_rfl hG ?_ ?_
        · intro c hc
          rcases hasVConst_substV_iff c j j b hc with hcb | rfl
          · by_cases hcj : c = j
            · subst hcj; simp
            · simp [ hcj, hL c hcb]
          · simp
        · intro c hc; exact hC c ((hasSConst_substV c j j b).mp hc)
      · have hjk : j ≠ k := fun h => hkb (Or.inl h)
        simp only [substV_existsV, hji, ↓reduceIte, models_existsV]
        refine exists_congr fun w => ?_
        rw [substV_comm i k j j hji hjk (Ne.symm hji), substV_comm i i j j hji hji (Ne.symm hji)]
        refine ih (b.substV j j) (by simp; omega) ?_ ?_ ?_ hG ?_ ?_ ?_
        · intro h; rcases hasVConst_substV_iff i j j b h with h' | h'
          · exact hia h'
          · exact hji h'.symm
        · intro h; rcases hasVConst_substV_iff k j j b h with h' | h'
          · exact hka h'
          · exact hjk h'.symm
        · rw [hasVBinder_substV]; exact fun h => hkb (Or.inr h)
        · intro c hc
          rcases hasVConst_substV_iff c j j b hc with hcb | rfl
          · by_cases hcj : c = j
            · subst hcj; simp
            · simp [ hcj, hL c hcb]
          · simp
        · simp [ hjk.symm, Ne.symm hji, hLk]
        · intro c hc; exact hC c ((hasSConst_substV c j j b).mp hc)
    | existsS j b =>
      simp only [        depth_existsS] at hd
      simp only [        substV_existsS, models_existsS]
      refine exists_congr fun S => ?_
      rw [substV_substS_comm i k j j, substV_substS_comm i i j j]
      refine ih (b.substS j j) (by simp; omega) ?_ ?_ ?_ hG ?_ hLk ?_
      · rwa [hasVConst_substS]
      · rwa [hasVConst_substS]
      · rwa [hasVBinder_substS]
      · intro c hc; exact hL c ((hasVConst_substS c j j b).mp hc)
      · intro c hc
        rcases hasSConst_substS_iff c j j b hc with hcb | rfl
        · by_cases hcj : c = j
          · subst hcj; simp
          · simp [ hcj, hC c hcb]
        · simp

/-- Renaming a fresh set constant `k` in `a.substS i k` matches `a.substS i i`. -/
private theorem models_substS_rename_aux {V : Type*} (n : ℕ) (a : MSOFormula) (hd : a.depth ≤ n)
    (i k : ℕ) (hia : ¬ HasSConst i a) (hka : ¬ HasSConst k a) (hkb : ¬ HasSBinder k a)
    {T₁ T₂ : Triplet V} (hG : T₁.graph = T₂.graph)
    (hL : ∀ c, HasVConst c a → T₁.label c = T₂.label c)
    (hC : ∀ c, HasSConst c a → T₁.color c = T₂.color c)
    (hCk : T₁.color k = T₂.color i) :
    Models T₁ (a.substS i k) ↔ Models T₂ (a.substS i i) := by
  induction n generalizing a T₁ T₂ with
  | zero =>
    cases a with
    | mem y Y =>
      cases y with
      | var _ => simp [ Models]
      | const d =>
        cases Y with
        | const c => simp [ Models, hL d rfl, hC c rfl]
        | var v =>
          by_cases hvi : v = i
          · subst hvi; simp [ Models, hL d rfl, hCk]
          · simp [ hvi, Models]
    | eq y₁ y₂ =>
      cases y₁ <;> cases y₂ <;> simp only [substS_eq,         Models]
      · rw [hL _ (Or.inl rfl), hL _ (Or.inr rfl)]
    | adj y₁ y₂ =>
      cases y₁ <;> cases y₂ <;> simp only [substS_adj,         Models]
      · rw [hG, hL _ (Or.inl rfl), hL _ (Or.inr rfl)]
    | or _ _ | neg _ | existsV _ _ | existsS _ _ => simp at hd
  | succ n ih =>
    cases a with
    | mem _ _ | eq _ _ | adj _ _ => exact ih _ (by simp) hia hka hkb hG hL hC hCk
    | or b₁ b₂ =>
      simp only [depth_or] at hd
      simp only [substS_or,         models_or,
        ih b₁ (by omega) (fun h => hia (Or.inl h)) (fun h => hka (Or.inl h))
          (fun h => hkb (Or.inl h)) hG (fun c hc => hL c (Or.inl hc))
          (fun c hc => hC c (Or.inl hc)) hCk,
        ih b₂ (by omega) (fun h => hia (Or.inr h)) (fun h => hka (Or.inr h))
          (fun h => hkb (Or.inr h)) hG (fun c hc => hL c (Or.inr hc))
          (fun c hc => hC c (Or.inr hc)) hCk]
    | neg b =>
      simp only [depth_neg] at hd
      simp only [substS_neg,         models_neg, ih b (by omega) hia hka hkb hG hL hC hCk]
    | existsV j b =>
      simp only [depth_existsV] at hd
      simp only [substS_existsV, models_existsV]
      refine exists_congr fun v => ?_
      rw [← substV_substS_comm j j i k, ← substV_substS_comm j j i i]
      refine ih (b.substV j j) (by simp; omega) ?_ ?_ ?_ hG ?_ ?_ hCk
      · rwa [hasSConst_substV]
      · rwa [hasSConst_substV]
      · rwa [hasSBinder_substV]
      · intro c hc
        rcases hasVConst_substV_iff c j j b hc with hcb | rfl
        · by_cases hcj : c = j
          · subst hcj; simp
          · simp [ hcj, hL c hcb]
        · simp
      · intro c hc; exact hC c ((hasSConst_substV c j j b).mp hc)
    | existsS j b =>
      simp only [        depth_existsS] at hd
      by_cases hji : j = i
      · subst hji
        simp only [          substS_existsS, ↓reduceIte, models_existsS]
        refine exists_congr fun S => models_congr_const _ _ le_rfl hG ?_ ?_
        · intro c hc; exact hL c ((hasVConst_substS c j j b).mp hc)
        · intro c hc
          rcases hasSConst_substS_iff c j j b hc with hcb | rfl
          · by_cases hcj : c = j
            · subst hcj; simp
            · simp [ hcj, hC c hcb]
          · simp
      · have hjk : j ≠ k := fun h => hkb (Or.inl h)
        simp only [          substS_existsS, hji, ↓reduceIte, models_existsS]
        refine exists_congr fun S => ?_
        rw [substS_comm i k j j hji hjk (Ne.symm hji), substS_comm i i j j hji hji (Ne.symm hji)]
        refine ih (b.substS j j) (by simp; omega) ?_ ?_ ?_ hG ?_ ?_ ?_
        · intro h; rcases hasSConst_substS_iff i j j b h with h' | h'
          · exact hia h'
          · exact hji h'.symm
        · intro h; rcases hasSConst_substS_iff k j j b h with h' | h'
          · exact hka h'
          · exact hjk h'.symm
        · rw [hasSBinder_substS]; exact fun h => hkb (Or.inr h)
        · intro c hc; exact hL c ((hasVConst_substS c j j b).mp hc)
        · intro c hc
          rcases hasSConst_substS_iff c j j b hc with hcb | rfl
          · by_cases hcj : c = j
            · subst hcj; simp
            · simp [ hcj, hC c hcb]
          · simp
        · simp [ hjk.symm, Ne.symm hji, hCk]

/-- Whether `φ` contains no `.var` terms anywhere (true for every `PrenexMSO.toMSO`). -/
@[expose] def NoVars : MSOFormula → Prop
  | .mem (.const _) (.const _) => True
  | .mem _ _ => False
  | .eq (.const _) (.const _) => True
  | .eq _ _ => False
  | .adj (.const _) (.const _) => True
  | .adj _ _ => False
  | .or a b => NoVars a ∧ NoVars b
  | .neg a => NoVars a
  | .existsV _ a => NoVars a
  | .existsS _ a => NoVars a

private theorem substV_of_noVars {φ : MSOFormula} (h : NoVars φ) (i k : ℕ) :
    φ.substV i k = φ := by induction φ with
  | mem y Y => cases y <;> cases Y <;> simp [NoVars] at h; simp
  | eq y₁ y₂ => cases y₁ <;> cases y₂ <;> simp [NoVars] at h; simp
  | adj y₁ y₂ => cases y₁ <;> cases y₂ <;> simp [NoVars] at h; simp
  | or a b iha ihb => simp [ iha h.1, ihb h.2]
  | neg a ih => simp [ ih h]
  | existsV j a ih => simp only [substV_existsV]; split_ifs <;> [rfl; exact congrArg _ (ih h)]
  | existsS _ a ih => exact congrArg _ (ih h)

private theorem substS_of_noVars {φ : MSOFormula} (h : NoVars φ) (i k : ℕ) :
    φ.substS i k = φ := by induction φ with
  | mem y Y => cases y <;> cases Y <;> simp [NoVars] at h; simp
  | eq _ _ | adj _ _ => rfl
  | or a b iha ihb => simp [ iha h.1, ihb h.2]
  | neg a ih => simp [ ih h]
  | existsV _ a ih => exact congrArg _ (ih h)
  | existsS j a ih =>
    simp only [      substS_existsS]; split_ifs <;> [rfl; exact congrArg _ (ih h)]

private theorem noVars_applyQuant_foldr (qs : List PrenexQuant) {ψ : MSOFormula} (h : NoVars ψ) :
    NoVars (qs.foldr applyQuant ψ) := by induction qs with
  | nil => exact h
  | cons q qs ih =>
    cases h1 : q.isSet <;> cases h2 : q.isUniversal <;>
      simp [applyQuant_eq_match, h1, h2, forallV_eq, forallS_eq, NoVars, ih]

private theorem hasVConst_applyQuant_foldr (c : ℕ) (qs : List PrenexQuant) (ψ : MSOFormula) :
    HasVConst c (qs.foldr applyQuant ψ) ↔ HasVConst c ψ := by induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases h1 : q.isSet <;> cases h2 : q.isUniversal <;>
      simp [applyQuant_eq_match, h1, h2, forallV_eq, forallS_eq, HasVConst, ih]

private theorem hasSConst_applyQuant_foldr (c : ℕ) (qs : List PrenexQuant) (ψ : MSOFormula) :
    HasSConst c (qs.foldr applyQuant ψ) ↔ HasSConst c ψ := by induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases h1 : q.isSet <;> cases h2 : q.isUniversal <;>
      simp [applyQuant_eq_match, h1, h2, forallV_eq, forallS_eq, HasSConst, ih]

/-- Inductive well-formedness of a reverse-Polish token list denoting `ψ`. -/
inductive RpnWF : List QFreeToken → MSOFormula → Prop
  | mem (i j : ℕ) : RpnWF [⟨0, i, j⟩] (MSOFormula.mem (.const i) (.const j))
  | eq (i j : ℕ) : RpnWF [⟨1, i, j⟩] (MSOFormula.eq (.const i) (.const j))
  | adj (i j : ℕ) : RpnWF [⟨2, i, j⟩] (MSOFormula.adj (.const i) (.const j))
  | bot : RpnWF [⟨5, 0, 0⟩] MSOFormula.bot
  | or {t₁ t₂ ψ₁ ψ₂} : RpnWF t₁ ψ₁ → RpnWF t₂ ψ₂ →
      RpnWF (t₁ ++ t₂ ++ [⟨3, 0, 0⟩]) (MSOFormula.or ψ₁ ψ₂)
  | neg {t ψ} : RpnWF t ψ → RpnWF (t ++ [⟨4, 0, 0⟩]) (MSOFormula.neg ψ)

/-- Stack-polymorphic well-formedness of a postfix matrix produced by `toPrenexFresh`. -/
abbrev MatrixWF (toks : List QFreeToken) (ψ : MSOFormula) : Prop := RpnWF toks ψ

private theorem tokensToMSOAux_append (t₁ t₂ : List QFreeToken) (stk : List MSOFormula) :
    tokensToMSOAux (t₁ ++ t₂) stk = tokensToMSOAux t₂ (tokensToMSOAux t₁ stk) := by
  induction t₁ generalizing stk with
  | nil => rfl
  | cons t ts ih => simp only [List.cons_append, tokensToMSOAux_cons, ih]

theorem RpnWF.tokensToMSOAux_eq {toks : List QFreeToken} {ψ : MSOFormula} (h : RpnWF toks ψ)
    (stk : List MSOFormula) : tokensToMSOAux toks stk = ψ :: stk := by
  induction h generalizing stk with
  | mem _ _ | eq _ _ | adj _ _ | bot => rfl
  | or _ _ ih₁ ih₂ => rw [tokensToMSOAux_append, tokensToMSOAux_append, ih₁, ih₂]; rfl
  | neg _ ih => rw [tokensToMSOAux_append, ih]; rfl

theorem RpnWF.noVars {toks : List QFreeToken} {ψ : MSOFormula} (h : RpnWF toks ψ) : NoVars ψ := by
  induction h with
  | mem _ _ | eq _ _ | adj _ _ => trivial
  | bot => simp [bot_eq, top_eq, NoVars]
  | or _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | neg _ ih => exact ih

theorem RpnWF.isQuantifierFree {toks : List QFreeToken} {ψ : MSOFormula} (h : RpnWF toks ψ) :
    ψ.IsQuantifierFree := by induction h with
  | mem _ _ | eq _ _ | adj _ _ => trivial
  | bot => simp [bot_eq, top_eq, isQuantifierFree_or]
  | or _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | neg _ ih => exact ih

theorem RpnWF.tokensToMSO_eq {toks : List QFreeToken} {ψ : MSOFormula} (h : RpnWF toks ψ) :
    tokensToMSO toks = ψ := by simp [tokensToMSO_eq_headD, h.tokensToMSOAux_eq []]

private theorem tokensToMSO_of_matrixWF {toks : List QFreeToken} {ψ : MSOFormula}
    (hwf : MatrixWF toks ψ) : tokensToMSO toks = ψ := hwf.tokensToMSO_eq

private theorem matrixWF_neg {toks : List QFreeToken} {ψ : MSOFormula} (hwf : MatrixWF toks ψ) :
    MatrixWF (toks ++ [⟨4, 0, 0⟩]) (MSOFormula.neg ψ) := RpnWF.neg hwf

private theorem matrixWF_or {t₁ t₂ : List QFreeToken} {ψ₁ ψ₂ : MSOFormula}
    (h₁ : MatrixWF t₁ ψ₁) (h₂ : MatrixWF t₂ ψ₂) :
    MatrixWF (t₁ ++ t₂ ++ [⟨3, 0, 0⟩]) (MSOFormula.or ψ₁ ψ₂) := RpnWF.or h₁ h₂

/-- Applying a quantifier list commutes with negation. -/
theorem models_foldr_applyQuant_neg {V : Type*} (qs : List PrenexQuant) (ψ : MSOFormula)
    (hψ : NoVars ψ) (T : Triplet V) :
    Models T
        ((qs.map fun q => ⟨q.isSet, !q.isUniversal, q.idx⟩).foldr applyQuant (MSOFormula.neg ψ)) ↔
      ¬ Models T (qs.foldr applyQuant ψ) := by
  induction qs generalizing T with
  | nil => simp [models_neg]
  | cons q qs ih =>
    have hnv : NoVars (qs.foldr applyQuant ψ) := noVars_applyQuant_foldr qs hψ
    have hnv' : NoVars ((qs.map fun r => ⟨r.isSet, !r.isUniversal, r.idx⟩).foldr applyQuant
        (MSOFormula.neg ψ)) := noVars_applyQuant_foldr _ hψ
    cases hset : q.isSet <;> cases huni : q.isUniversal <;>
      simp only [List.map_cons, List.foldr_cons, applyQuant_eq_match, hset, huni, Bool.not_false,
        Bool.not_true, models_existsV, models_forallV, models_existsS, models_forallS,
        substV_of_noVars hnv, substV_of_noVars hnv', substS_of_noVars hnv, substS_of_noVars hnv']
    · simp only [not_exists, ih]
    · simp only [not_forall, ih]
    · simp only [not_exists, ih]
    · simp only [not_forall, ih]

/-- Every quantifier in a `PrenexMSO` prefix whose index does not appear in `ψ₂` distributes
over `or _ ψ₂`. -/
theorem models_foldr_applyQuant_or_left {V : Type*} [Nonempty V] (qs : List PrenexQuant)
    (ψ₁ ψ₂ : MSOFormula) (hnv₁ : NoVars ψ₁) (hnv₂ : NoVars ψ₂)
    (hdisjV : ∀ q ∈ qs, q.isSet = false → ¬ HasVConst q.idx ψ₂)
    (hdisjS : ∀ q ∈ qs, q.isSet = true → ¬ HasSConst q.idx ψ₂)
    (T : Triplet V) :
    Models T (qs.foldr applyQuant (MSOFormula.or ψ₁ ψ₂)) ↔
      Models T (qs.foldr applyQuant ψ₁) ∨ Models T ψ₂ := by
  induction qs generalizing T with
  | nil => simp [models_or]
  | cons q qs ih =>
    have hV' : ∀ r ∈ qs, r.isSet = false → ¬ HasVConst r.idx ψ₂ :=
      fun r hr => hdisjV r (List.mem_cons_of_mem _ hr)
    have hS' : ∀ r ∈ qs, r.isSet = true → ¬ HasSConst r.idx ψ₂ :=
      fun r hr => hdisjS r (List.mem_cons_of_mem _ hr)
    have hnv_l : NoVars (qs.foldr applyQuant (MSOFormula.or ψ₁ ψ₂)) :=
      noVars_applyQuant_foldr qs ⟨hnv₁, hnv₂⟩
    have hnv_r : NoVars (qs.foldr applyQuant ψ₁) := noVars_applyQuant_foldr qs hnv₁
    cases hset : q.isSet <;> cases huni : q.isUniversal <;>
      simp only [List.foldr_cons, applyQuant_eq_match, hset, huni, models_existsV, models_forallV,
        models_existsS, models_forallS, substV_of_noVars hnv_l, substV_of_noVars hnv_r,
        substS_of_noVars hnv_l, substS_of_noVars hnv_r]
    · have hnc := hdisjV q (by simp) hset
      have hconst : ∀ v : V, Models (T.updateLabel q.idx v) ψ₂ ↔ Models T ψ₂ := fun v =>
        models_congr_const _ _ le_rfl rfl
          (fun c hc => by simp [ show c ≠ q.idx from fun h => hnc (h ▸ hc)])
          (fun _ _ => rfl)
      simp only [ih hV' hS', hconst, exists_or, exists_const]
    · have hnc := hdisjV q (by simp) hset
      have hconst : ∀ v : V, Models (T.updateLabel q.idx v) ψ₂ ↔ Models T ψ₂ := fun v =>
        models_congr_const _ _ le_rfl rfl
          (fun c hc => by simp [ show c ≠ q.idx from fun h => hnc (h ▸ hc)])
          (fun _ _ => rfl)
      simp only [ih hV' hS', hconst]
      exact ⟨fun h => Classical.byCases Or.inr fun h2 => Or.inl fun v => (h v).resolve_right h2,
        fun h v => h.elim (fun h1 => Or.inl (h1 v)) Or.inr⟩
    · have hnc := hdisjS q (by simp) hset
      have hconst : ∀ S : Set V, Models (T.updateColor q.idx S) ψ₂ ↔ Models T ψ₂ := fun S =>
        models_congr_const _ _ le_rfl rfl (fun _ _ => rfl)
          (fun c hc => by simp [ show c ≠ q.idx from fun h => hnc (h ▸ hc)])
      simp only [ih hV' hS', hconst, exists_or, exists_const]
    · have hnc := hdisjS q (by simp) hset
      have hconst : ∀ S : Set V, Models (T.updateColor q.idx S) ψ₂ ↔ Models T ψ₂ := fun S =>
        models_congr_const _ _ le_rfl rfl (fun _ _ => rfl)
          (fun c hc => by simp [ show c ≠ q.idx from fun h => hnc (h ▸ hc)])
      simp only [ih hV' hS', hconst]
      exact ⟨fun h => Classical.byCases Or.inr fun h2 => Or.inl fun S => (h S).resolve_right h2,
        fun h S => h.elim (fun h1 => Or.inl (h1 S)) Or.inr⟩

/-- Every quantifier in a `PrenexMSO` prefix whose index does not appear in `ψ₁` distributes
over `or ψ₁ _`. -/
theorem models_foldr_applyQuant_or_right {V : Type*} [Nonempty V] (qs : List PrenexQuant)
    (ψ₁ ψ₂ : MSOFormula) (hnv₁ : NoVars ψ₁) (hnv₂ : NoVars ψ₂)
    (hdisjV : ∀ q ∈ qs, q.isSet = false → ¬ HasVConst q.idx ψ₁)
    (hdisjS : ∀ q ∈ qs, q.isSet = true → ¬ HasSConst q.idx ψ₁)
    (T : Triplet V) :
    Models T (qs.foldr applyQuant (MSOFormula.or ψ₁ ψ₂)) ↔
      Models T ψ₁ ∨ Models T (qs.foldr applyQuant ψ₂) := by
  have hcomm : ∀ (A B : MSOFormula), NoVars A → NoVars B →
      ∀ T' : Triplet V,
        Models T' (qs.foldr applyQuant (MSOFormula.or A B)) ↔
          Models T' (qs.foldr applyQuant (MSOFormula.or B A)) := by
    intro A B hA hB
    clear hdisjV hdisjS
    induction qs with
    | nil => intro T'; simp [models_or, or_comm]
    | cons q qs ihq =>
      intro T'
      have h1 := noVars_applyQuant_foldr qs (show NoVars (MSOFormula.or A B) from ⟨hA, hB⟩)
      have h2 := noVars_applyQuant_foldr qs (show NoVars (MSOFormula.or B A) from ⟨hB, hA⟩)
      cases hset : q.isSet <;> cases huni : q.isUniversal <;>
        simp only [List.foldr_cons, applyQuant_eq_match, hset, huni, models_existsV, models_forallV,
          models_existsS, models_forallS, substV_of_noVars h1, substV_of_noVars h2,
          substS_of_noVars h1, substS_of_noVars h2]
      · exact exists_congr fun _ => ihq _
      · exact forall_congr' fun _ => ihq _
      · exact exists_congr fun _ => ihq _
      · exact forall_congr' fun _ => ihq _
  rw [hcomm ψ₁ ψ₂ hnv₁ hnv₂ T,
    models_foldr_applyQuant_or_left qs ψ₂ ψ₁ hnv₂ hnv₁ hdisjV hdisjS T, or_comm]

/-- Combined structural + semantic invariant of `toPrenexFresh`:
1. `fresh ≤ r.2`,
2. every quantifier index in `r.1` lies in `[fresh, r.2)`,
3. `r.1.matrix` is stack-well-formed for some `ψ` whose constants all lie `< r.2`,
   and any nonzero constant `< fresh` occurring in `ψ` already occurs in `φ`,
4. `Models T r.1.toMSO ↔ Models T φ`. -/
theorem toPrenexFresh_spec {V : Type*} [Nonempty V] (n : ℕ) (φ : MSOFormula)
    (hd : φ.depth ≤ n) (fresh : ℕ) (hfresh : 1 ≤ fresh) (hcb : ConstsBelow fresh φ)
    (hbb : BindersBelow fresh φ) (hnc : NoConstCapture φ) :
    let r := toPrenexFresh φ fresh
    fresh ≤ r.2 ∧
    (∀ q ∈ r.1.quantifiers, fresh ≤ q.idx ∧ q.idx < r.2) ∧
    (∃ ψ, MatrixWF r.1.matrix ψ ∧
      (∀ c, HasVConst c ψ → c < r.2 ∧ (c ≠ 0 → c < fresh → HasVConst c φ)) ∧
      (∀ c, HasSConst c ψ → c < r.2 ∧ (c < fresh → HasSConst c φ))) ∧
    (∀ T : Triplet V, Models T r.1.toMSO ↔ Models T φ) := by
  have hbot : ∀ {fr : ℕ} (hfr : 1 ≤ fr) {φ₀ : MSOFormula},
      (∀ T : Triplet V, Models T MSOFormula.bot ↔ Models T φ₀) →
      (∃ ψ, MatrixWF [⟨5, 0, 0⟩] ψ ∧
        (∀ c, HasVConst c ψ → c < fr ∧ (c ≠ 0 → c < fr → HasVConst c φ₀)) ∧
        (∀ c, HasSConst c ψ → c < fr ∧ (c < fr → HasSConst c φ₀))) ∧
      (∀ T : Triplet V, Models T (tokensToMSO [⟨5, 0, 0⟩]) ↔ Models T φ₀) := by
    intro fr hfr φ₀ hmod
    refine ⟨⟨MSOFormula.bot, RpnWF.bot,
      fun c hc => by
        simp only [bot_eq, top_eq, HasVConst, or_self] at hc
        have hc' := (AtomTerm.const.inj hc).symm; subst hc'
        exact ⟨by omega, fun h => (h rfl).elim⟩,
      fun c hc => by simp [bot_eq, top_eq, HasSConst] at hc⟩,
      fun T => by simpa [tokensToMSO_eq_headD] using hmod T⟩
  induction n generalizing φ fresh with
  | zero =>
    cases φ with
    | mem y Y =>
      cases y <;> cases Y <;>
        simp only [toPrenexFresh, toMSO_eq_foldr, List.foldr_nil, List.not_mem_nil, false_implies,
          implies_true, le_refl, true_and]
      · exact hbot hfresh fun T => by simp [Models]
      · exact hbot hfresh fun T => by simp [Models]
      · exact hbot hfresh fun T => by simp [Models]
      · rename_i i j
        exact ⟨⟨_, RpnWF.mem i j, fun c hc => ⟨hcb.1 c hc, fun _ _ => hc⟩,
          fun c hc => ⟨hcb.2 c hc, fun _ => hc⟩⟩, fun T => by simp [tokensToMSO_eq_headD]⟩
    | eq y₁ y₂ =>
      cases y₁ <;> cases y₂ <;>
        simp only [toPrenexFresh, toMSO_eq_foldr, List.foldr_nil, List.not_mem_nil, false_implies,
          implies_true, le_refl, true_and]
      · exact hbot hfresh fun T => by simp [Models]
      · exact hbot hfresh fun T => by simp [Models]
      · exact hbot hfresh fun T => by simp [Models]
      · rename_i i j
        exact ⟨⟨_, RpnWF.eq i j, fun c hc => ⟨hcb.1 c hc, fun _ _ => hc⟩, fun c hc => hc.elim⟩,
          fun T => by simp [tokensToMSO_eq_headD]⟩
    | adj y₁ y₂ =>
      cases y₁ <;> cases y₂ <;>
        simp only [toPrenexFresh, toMSO_eq_foldr, List.foldr_nil, List.not_mem_nil, false_implies,
          implies_true, le_refl, true_and]
      · exact hbot hfresh fun T => by simp [Models]
      · exact hbot hfresh fun T => by simp [Models]
      · exact hbot hfresh fun T => by simp [Models]
      · rename_i i j
        exact ⟨⟨_, RpnWF.adj i j, fun c hc => ⟨hcb.1 c hc, fun _ _ => hc⟩, fun c hc => hc.elim⟩,
          fun T => by simp [tokensToMSO_eq_headD]⟩
    | or _ _ | neg _ | existsV _ _ | existsS _ _ => simp at hd
  | succ n ih =>
    cases φ with
    | mem _ _ | eq _ _ | adj _ _ => exact ih _ (by simp) fresh hfresh hcb hbb hnc
    | or a b =>
      simp only [depth_or] at hd
      obtain ⟨hfr1, hq1, ⟨ψ₁, hwf1, hV1, hS1⟩, hmod1⟩ :=
        ih a (by omega) fresh hfresh
          ⟨fun c hc => hcb.1 c (Or.inl hc), fun c hc => hcb.2 c (Or.inl hc)⟩
          ⟨fun j hj => hbb.1 j (Or.inl hj), fun j hj => hbb.2 j (Or.inl hj)⟩ hnc.1
      set r₁ := toPrenexFresh a fresh
      obtain ⟨hfr2, hq2, ⟨ψ₂, hwf2, hV2, hS2⟩, hmod2⟩ :=
        ih b (by omega) r₁.2 (by omega)
          ⟨fun c hc => (hcb.1 c (Or.inr hc)).trans_le hfr1,
           fun c hc => (hcb.2 c (Or.inr hc)).trans_le hfr1⟩
          ⟨fun j hj => (hbb.1 j (Or.inr hj)).trans_le hfr1,
           fun j hj => (hbb.2 j (Or.inr hj)).trans_le hfr1⟩ hnc.2
      set r₂ := toPrenexFresh b r₁.2
      have hwf_or := matrixWF_or hwf1 hwf2
      have hdef : toPrenexFresh (a.or b) fresh = (prenexOr r₁.1 r₂.1, r₂.2) := by
        unfold toPrenexFresh; rfl
      rw [hdef]
      refine ⟨hfr1.trans hfr2, ?_, ⟨MSOFormula.or ψ₁ ψ₂, hwf_or, ?_, ?_⟩, fun T => ?_⟩
      · intro q hq
        simp only [prenexOr, List.mem_append] at hq
        rcases hq with hq | hq
        · have := hq1 q hq; omega
        · have := hq2 q hq; omega
      · intro c hc; rcases hc with hc | hc
        · exact ⟨(hV1 c hc).1.trans_le hfr2, fun hne hlt => Or.inl ((hV1 c hc).2 hne hlt)⟩
        · exact ⟨(hV2 c hc).1, fun hne hlt => Or.inr ((hV2 c hc).2 hne (hlt.trans_le hfr1))⟩
      · intro c hc; rcases hc with hc | hc
        · exact ⟨(hS1 c hc).1.trans_le hfr2, fun hlt => Or.inl ((hS1 c hc).2 hlt)⟩
        · exact ⟨(hS2 c hc).1, fun hlt => Or.inr ((hS2 c hc).2 (hlt.trans_le hfr1))⟩
      · simp only [prenexOr, toMSO_eq_foldr, tokensToMSO_of_matrixWF hwf_or, List.foldr_append]
        have hstep1 : Models T (r₁.1.quantifiers.foldr applyQuant
              (r₂.1.quantifiers.foldr applyQuant (MSOFormula.or ψ₁ ψ₂))) ↔
            Models T (r₁.1.quantifiers.foldr applyQuant
              (MSOFormula.or ψ₁ (r₂.1.quantifiers.foldr applyQuant ψ₂))) := by
          have hright : ∀ T' : Triplet V,
              Models T' (r₂.1.quantifiers.foldr applyQuant (MSOFormula.or ψ₁ ψ₂)) ↔
                Models T' (MSOFormula.or ψ₁ (r₂.1.quantifiers.foldr applyQuant ψ₂)) := by
            intro T'
            rw [models_foldr_applyQuant_or_right _ _ _ hwf1.noVars hwf2.noVars
              (fun q hq _ hc => by have := (hq2 q hq).1; have := (hV1 q.idx hc).1; omega)
              (fun q hq _ hc => by have := (hq2 q hq).1; have := (hS1 q.idx hc).1; omega),
              models_or]
          suffices ∀ (qs : List PrenexQuant) (A B : MSOFormula),
              NoVars A → NoVars B → (∀ T', Models T' A ↔ Models T' B) →
              ∀ T', Models T' (qs.foldr applyQuant A) ↔ Models T' (qs.foldr applyQuant B) from
            this r₁.1.quantifiers _ _
              (noVars_applyQuant_foldr _
                (show NoVars (MSOFormula.or ψ₁ ψ₂) from ⟨hwf1.noVars, hwf2.noVars⟩))
              (show NoVars (MSOFormula.or ψ₁ _) from
                ⟨hwf1.noVars, noVars_applyQuant_foldr _ hwf2.noVars⟩)
              hright T
          intro qs
          induction qs with
          | nil => intro A B _ _ h T'; exact h T'
          | cons q qs ihq =>
            intro A B hA hB h T'
            have hA' := noVars_applyQuant_foldr qs hA
            have hB' := noVars_applyQuant_foldr qs hB
            cases h1 : q.isSet <;> cases h2 : q.isUniversal <;>
              simp only [List.foldr_cons, applyQuant_eq_match, h1, h2, models_existsV,
                models_forallV,
                models_existsS, models_forallS, substV_of_noVars hA', substV_of_noVars hB',
                substS_of_noVars hA', substS_of_noVars hB']
            · exact exists_congr fun v => ihq A B hA hB h _
            · exact forall_congr' fun v => ihq A B hA hB h _
            · exact exists_congr fun S => ihq A B hA hB h _
            · exact forall_congr' fun S => ihq A B hA hB h _
        rw [hstep1, models_foldr_applyQuant_or_left _ _ _ hwf1.noVars
          (noVars_applyQuant_foldr _ hwf2.noVars)
          (fun q hq _ hc => by
            rw [hasVConst_applyQuant_foldr] at hc
            have hq_lt := (hq1 q hq).2
            have hq_ge := (hq1 q hq).1
            have hc_lt := hcb.1 q.idx (Or.inr ((hV2 q.idx hc).2 (by omega) hq_lt))
            omega)
          (fun q hq _ hc => by
            rw [hasSConst_applyQuant_foldr] at hc
            have hq_lt := (hq1 q hq).2
            have hq_ge := (hq1 q hq).1
            have hc_lt := hcb.2 q.idx (Or.inr ((hS2 q.idx hc).2 hq_lt))
            omega)]
        have hm1 := hmod1 T
        have hm2 := hmod2 T
        simp only [toMSO_eq_foldr, tokensToMSO_of_matrixWF hwf1] at hm1
        simp only [toMSO_eq_foldr, tokensToMSO_of_matrixWF hwf2] at hm2
        rw [hm1, hm2, models_or]
    | neg a =>
      simp only [depth_neg] at hd
      obtain ⟨hfr, hq, ⟨ψ, hwf, hV, hS⟩, hmod⟩ := ih a (by omega) fresh hfresh hcb hbb hnc
      have hwf_n := matrixWF_neg hwf
      have hdef : toPrenexFresh a.neg fresh = (prenexNeg (toPrenexFresh a fresh).1,
          (toPrenexFresh a fresh).2) := by rw [toPrenexFresh]
      rw [hdef]
      refine ⟨hfr, ?_, ⟨MSOFormula.neg ψ, hwf_n, hV, hS⟩, fun T => ?_⟩
      · intro q hq'
        simp only [prenexNeg, List.mem_map] at hq'
        obtain ⟨q₀, hq₀, rfl⟩ := hq'
        exact hq q₀ hq₀
      · simp only [prenexNeg, toMSO_eq_foldr, tokensToMSO_of_matrixWF hwf_n]
        rw [models_foldr_applyQuant_neg _ _ hwf.noVars]
        have hm := hmod T
        simp only [toMSO_eq_foldr, tokensToMSO_of_matrixWF hwf] at hm
        rw [hm, models_neg]
    | existsV i a =>
      simp only [depth_existsV] at hd
      have hcb' : ConstsBelow (fresh + 1) (a.substV i fresh) :=
        ⟨fun c hc => by rcases hasVConst_substV_iff c i fresh a hc with h | rfl
                        · exact (hcb.1 c h).trans (Nat.lt_succ_self _)
                        · omega,
         fun c hc => (hcb.2 c ((hasSConst_substV c i fresh a).mp hc)).trans (Nat.lt_succ_self _)⟩
      have hbb' : BindersBelow (fresh + 1) (a.substV i fresh) :=
        ⟨fun j hj => (hbb.1 j (Or.inr ((hasVBinder_substV j i fresh a).mp hj))).trans
          (Nat.lt_succ_self _),
         fun j hj => (hbb.2 j ((hasSBinder_substV j i fresh a).mp hj)).trans (Nat.lt_succ_self _)⟩
      have hnc' : NoConstCapture (a.substV i fresh) :=
        noConstCapture_substV hnc.2 (fun h => by have := hbb.1 fresh (Or.inr h); omega)
      obtain ⟨hfr, hq, ⟨ψ, hwf, hV, hS⟩, hmod⟩ :=
        ih (a.substV i fresh) (by simp; omega) (fresh + 1) (by omega) hcb' hbb' hnc'
      have hdef : toPrenexFresh (existsV i a) fresh =
          (prenexExistsV fresh (toPrenexFresh (a.substV i fresh) (fresh + 1)).1,
           (toPrenexFresh (a.substV i fresh) (fresh + 1)).2) := by
        rw [toPrenexFresh]
      rw [hdef]
      refine ⟨by omega, ?_, ⟨ψ, hwf, ?_, ?_⟩, fun T => ?_⟩
      · intro q hq'
        simp only [prenexExistsV, List.mem_cons] at hq'
        rcases hq' with rfl | hq'
        · exact ⟨le_rfl, by dsimp; omega⟩
        · have := hq q hq'; omega
      · intro c hc
        refine ⟨(hV c hc).1, fun hne hlt => ?_⟩
        rcases hasVConst_substV_iff c i fresh a ((hV c hc).2 hne (by omega)) with h | rfl
        · exact h
        · omega
      · intro c hc
        exact ⟨(hS c hc).1, fun hlt => (hasSConst_substV c i fresh a).mp ((hS c hc).2 (by omega))⟩
      · simp only [prenexExistsV, toMSO_eq_foldr, List.foldr_cons, applyQuant_eq_match,
        models_existsV]
        have hnv : NoVars ((toPrenexFresh (a.substV i fresh) (fresh + 1)).1.quantifiers.foldr
            applyQuant (tokensToMSO (toPrenexFresh (a.substV i fresh) (fresh + 1)).1.matrix)) :=
          noVars_applyQuant_foldr _ (by rw [tokensToMSO_of_matrixWF hwf]; exact hwf.noVars)
        refine exists_congr fun v => ?_
        rw [substV_of_noVars hnv]
        refine (hmod (T.updateLabel fresh v)).trans ?_
        exact models_substV_rename_aux _ a le_rfl i fresh hnc.1
          (fun h => by have := hcb.1 fresh h; omega)
          (fun h => by have := hbb.1 fresh (Or.inr h); omega) rfl
          (fun c hc => by
            have hne1 : c ≠ fresh := fun h => by have := hcb.1 c hc; omega
            have hne2 : c ≠ i := fun h => hnc.1 (h ▸ hc)
            simp [ hne1, hne2])
          (by simp) (fun _ _ => rfl)
    | existsS i a =>
      simp only [        depth_existsS] at hd
      have hcb' : ConstsBelow (fresh + 1) (a.substS i fresh) :=
        ⟨fun c hc => (hcb.1 c ((hasVConst_substS c i fresh a).mp hc)).trans (Nat.lt_succ_self _),
         fun c hc => by rcases hasSConst_substS_iff c i fresh a hc with h | rfl
                        · exact (hcb.2 c h).trans (Nat.lt_succ_self _)
                        · omega⟩
      have hbb' : BindersBelow (fresh + 1) (a.substS i fresh) :=
        ⟨fun j hj => (hbb.1 j ((hasVBinder_substS j i fresh a).mp hj)).trans (Nat.lt_succ_self _),
         fun j hj => (hbb.2 j (Or.inr ((hasSBinder_substS j i fresh a).mp hj))).trans
          (Nat.lt_succ_self _)⟩
      have hnc' : NoConstCapture (a.substS i fresh) :=
        noConstCapture_substS hnc.2 (fun h => by have := hbb.2 fresh (Or.inr h); omega)
      obtain ⟨hfr, hq, ⟨ψ, hwf, hV, hS⟩, hmod⟩ :=
        ih (a.substS i fresh) (by simp; omega) (fresh + 1) (by omega) hcb' hbb' hnc'
      have hdef : toPrenexFresh (existsS i a) fresh =
          (prenexExistsS fresh (toPrenexFresh (a.substS i fresh) (fresh + 1)).1,
           (toPrenexFresh (a.substS i fresh) (fresh + 1)).2) := by
        rw [toPrenexFresh]
      rw [hdef]
      refine ⟨by omega, ?_, ⟨ψ, hwf, ?_, ?_⟩, fun T => ?_⟩
      · intro q hq'
        simp only [prenexExistsS, List.mem_cons] at hq'
        rcases hq' with rfl | hq'
        · exact ⟨le_rfl, by dsimp; omega⟩
        · have := hq q hq'; omega
      · intro c hc
        exact ⟨(hV c hc).1,
          fun hne hlt => (hasVConst_substS c i fresh a).mp ((hV c hc).2 hne (by omega))⟩
      · intro c hc
        refine ⟨(hS c hc).1, fun hlt => ?_⟩
        rcases hasSConst_substS_iff c i fresh a ((hS c hc).2 (by omega)) with h | rfl
        · exact h
        · omega
      · simp only [prenexExistsS, toMSO_eq_foldr, List.foldr_cons, applyQuant_eq_match,
        models_existsS]
        have hnv : NoVars ((toPrenexFresh (a.substS i fresh) (fresh + 1)).1.quantifiers.foldr
            applyQuant (tokensToMSO (toPrenexFresh (a.substS i fresh) (fresh + 1)).1.matrix)) :=
          noVars_applyQuant_foldr _ (by rw [tokensToMSO_of_matrixWF hwf]; exact hwf.noVars)
        refine exists_congr fun S => ?_
        rw [substS_of_noVars hnv]
        refine (hmod (T.updateColor fresh S)).trans ?_
        exact models_substS_rename_aux _ a le_rfl i fresh hnc.1
          (fun h => by have := hcb.2 fresh h; omega)
          (fun h => by have := hbb.2 fresh (Or.inr h); omega) rfl
          (fun _ _ => rfl)
          (fun c hc => by
            have hne1 : c ≠ fresh := fun h => by have := hcb.2 c hc; omega
            have hne2 : c ≠ i := fun h => hnc.1 (h ▸ hc)
            simp [ hne1, hne2])
          (by simp)

/-- Exact semantic equivalence of `toPrenexFresh` on every nonempty graph:
if `fresh ≥ 1`, all constants and binders in `φ` lie below `fresh`, and no binder captures a free
constant of the same index, then `Models T (toPrenexFresh φ fresh).1.toMSO ↔ Models T φ`. -/
theorem models_toPrenexFresh_iff {V : Type*} [Nonempty V] (φ : MSOFormula) (fresh : ℕ)
    (hfresh : 1 ≤ fresh) (hcb : ConstsBelow fresh φ) (hbb : BindersBelow fresh φ)
    (hnc : NoConstCapture φ) (T : Triplet V) :
    Models T (toPrenexFresh φ fresh).1.toMSO ↔ Models T φ :=
  (toPrenexFresh_spec φ.depth φ le_rfl fresh hfresh hcb hbb hnc).2.2.2 T

/-! ### Renaming FO `PrenexMSO` Formulas and Combining Prenex Templates -/

/-- Rename all vertex indices (both quantifier binders and matrix constant arguments) of an FO
`PrenexMSO` formula by `σ : ℕ → ℕ`. -/
@[expose] def renamePrenexFO (σ : ℕ → ℕ) (φ : PrenexMSO) : PrenexMSO :=
  ⟨φ.quantifiers.map fun q => ⟨q.isSet, q.isUniversal, σ q.idx⟩,
   φ.matrix.map fun t => if t.tag ≤ 2 then ⟨t.tag, σ t.arg1, σ t.arg2⟩ else t⟩

/-- Rename all vertex constants in an `MSOFormula` by `σ : ℕ → ℕ`. -/
@[expose] def renameVConst (σ : ℕ → ℕ) : MSOFormula → MSOFormula
  | .mem (.const i) Y => .mem (.const (σ i)) Y
  | .mem y Y => .mem y Y
  | .eq y₁ y₂ =>
    .eq (match y₁ with | .const i => .const (σ i) | y => y)
        (match y₂ with | .const i => .const (σ i) | y => y)
  | .adj y₁ y₂ =>
    .adj (match y₁ with | .const i => .const (σ i) | y => y)
         (match y₂ with | .const i => .const (σ i) | y => y)
  | .or a b => .or (renameVConst σ a) (renameVConst σ b)
  | .neg a => .neg (renameVConst σ a)
  | .existsV i a => .existsV i (renameVConst σ a)
  | .existsS i a => .existsS i (renameVConst σ a)

theorem hasVConst_renameVConst (σ : ℕ → ℕ) (c : ℕ) (ψ : MSOFormula) :
    HasVConst c (renameVConst σ ψ) → ∃ d, HasVConst d ψ ∧ σ d = c := by
  induction ψ with
  | mem y Y =>
    cases y with
    | var _ => simp [renameVConst, HasVConst]
    | const i => intro h; exact ⟨i, rfl, AtomTerm.const.inj h⟩
  | eq y₁ y₂ | adj y₁ y₂ =>
    intro h; rcases h with h | h
    · cases y₁ with
      | var _ => simp at h
      | const i => exact ⟨i, Or.inl rfl, AtomTerm.const.inj h⟩
    · cases y₂ with
      | var _ => simp at h
      | const i => exact ⟨i, Or.inr rfl, AtomTerm.const.inj h⟩
  | or a b iha ihb =>
    rintro (h | h)
    · obtain ⟨d, hd, rfl⟩ := iha h; exact ⟨d, Or.inl hd, rfl⟩
    · obtain ⟨d, hd, rfl⟩ := ihb h; exact ⟨d, Or.inr hd, rfl⟩
  | neg a ih | existsV _ a ih | existsS _ a ih => exact ih

theorem rpnWF_renamePrenexFO {σ : ℕ → ℕ} {toks : List QFreeToken} {ψ : MSOFormula}
    (hwf : RpnWF toks ψ) (hno0 : ∀ t ∈ toks, t.tag ≠ 0) (hσ0 : σ 0 = 0) :
    RpnWF (toks.map fun t => if t.tag ≤ 2 then ⟨t.tag, σ t.arg1, σ t.arg2⟩ else t)
      (renameVConst σ ψ) := by
  induction hwf with
  | mem i j => exact (hno0 ⟨0, i, j⟩ (by simp) rfl).elim
  | eq i j => simpa [renameVConst] using RpnWF.eq (σ i) (σ j)
  | adj i j => simpa [renameVConst] using RpnWF.adj (σ i) (σ j)
  | bot =>
    have hbot : renameVConst σ MSOFormula.bot = MSOFormula.bot := by
      simp [bot_eq, top_eq, renameVConst, hσ0]
    simpa [hbot] using RpnWF.bot
  | or h₁ h₂ ih₁ ih₂ =>
    have hno1 : ∀ t : QFreeToken, t ∈ _ → t.tag ≠ 0 := fun t ht =>
      hno0 t (List.mem_append_left _ (List.mem_append_left _ ht))
    have hno2 : ∀ t : QFreeToken, t ∈ _ → t.tag ≠ 0 := fun t ht =>
      hno0 t (List.mem_append_left _ (List.mem_append_right _ ht))
    simpa [List.map_append, renameVConst] using RpnWF.or (ih₁ hno1) (ih₂ hno2)
  | neg h ih =>
      simpa [List.map_append, renameVConst] using
      RpnWF.neg (ih fun t ht => hno0 t (List.mem_append_left _ ht))

/-- Semantic preservation of `renamePrenexFO`. -/
theorem models_renamePrenexFO {V : Type*} (σ : ℕ → ℕ) (φ : PrenexMSO) (ψ : MSOFormula)
    (hwf : RpnWF φ.matrix ψ) (hfo : ∀ q ∈ φ.quantifiers, q.isSet = false)
    (hno0 : ∀ t ∈ φ.matrix, t.tag ≠ 0) (hσ0 : σ 0 = 0)
    (hinj : ∀ q ∈ φ.quantifiers, ∀ c, HasVConst c ψ → σ c = σ q.idx → c = q.idx)
    (T : Triplet V) :
    Models T (renamePrenexFO σ φ).toMSO ↔
      Models ⟨T.graph, T.label ∘ σ, T.color⟩ φ.toMSO := by
  have hwf' := rpnWF_renamePrenexFO hwf hno0 hσ0
  simp only [toMSO_eq_foldr, renamePrenexFO, hwf.tokensToMSO_eq, hwf'.tokensToMSO_eq]
  suffices ∀ (qs : List PrenexQuant),
      (∀ q ∈ qs, q.isSet = false) →
      (∀ q ∈ qs, ∀ c, HasVConst c ψ → σ c = σ q.idx → c = q.idx) →
      ∀ (T : Triplet V),
        Models T ((qs.map fun q => ⟨q.isSet, q.isUniversal, σ q.idx⟩).foldr applyQuant
          (renameVConst σ ψ)) ↔
        Models ⟨T.graph, T.label ∘ σ, T.color⟩ (qs.foldr applyQuant ψ) from
    this φ.quantifiers hfo hinj T
  intro qs
  induction qs with
  | nil =>
    intro _h1 _h2 T'
    simp only [List.map_nil, List.foldr_nil]
    have hnv : NoVars ψ := hwf.noVars
    have hqf : ψ.IsQuantifierFree := hwf.isQuantifierFree
    clear _h1 _h2 hwf hwf' hno0 hfo hinj
    induction ψ with
    | mem y Y => cases y <;> cases Y <;> simp [NoVars] at hnv; simp [renameVConst, Models]
    | eq y₁ y₂ => cases y₁ <;> cases y₂ <;> simp [NoVars] at hnv; simp [renameVConst, Models]
    | adj y₁ y₂ => cases y₁ <;> cases y₂ <;> simp [NoVars] at hnv; simp [renameVConst, Models]
    | or a b iha ihb => simp [renameVConst, models_or, iha hnv.1 hqf.1, ihb hnv.2 hqf.2]
    | neg a ih => simp [renameVConst, models_neg, ih hnv hqf]
    | existsV _ _ _ | existsS _ _ _ => simp [] at hqf
  | cons q qs ih =>
    intro hfo' hinj' T'
    have hq0 : q.isSet = false := hfo' q (by simp)
    have hqs0 : ∀ r ∈ qs, r.isSet = false := fun r hr => hfo' r (by simp [hr])
    have hinj_qs : ∀ r ∈ qs, ∀ c, HasVConst c ψ → σ c = σ r.idx → c = r.idx :=
      fun r hr => hinj' r (by simp [hr])
    have hnv1 := noVars_applyQuant_foldr (qs.map fun r => ⟨r.isSet, r.isUniversal, σ r.idx⟩)
      hwf'.noVars
    have hnv2 := noVars_applyQuant_foldr qs hwf.noVars
    have hstep : ∀ v : V,
        Models ⟨T'.graph, (T'.updateLabel (σ q.idx) v).label ∘ σ, T'.color⟩
          (qs.foldr applyQuant ψ) ↔
        Models ((Triplet.mk T'.graph (T'.label ∘ σ) T'.color).updateLabel q.idx v)
          (qs.foldr applyQuant ψ) := by
      intro v
      refine models_congr_const _ _ le_rfl rfl (fun c hc => ?_) (fun _ _ => rfl)
      rw [hasVConst_applyQuant_foldr] at hc
      by_cases hcq : c = q.idx
      · subst hcq; simp
      · have hne : σ c ≠ σ q.idx := fun h => hcq (hinj' q (by simp) c hc h)
        simp [ hcq, hne]
    cases huni : q.isUniversal <;>
      simp only [List.map_cons, List.foldr_cons, applyQuant_eq_match, hq0, huni, models_existsV,
        models_forallV, substV_of_noVars hnv1, substV_of_noVars hnv2]
    · exact exists_congr fun v => (ih hqs0 hinj_qs _).trans (hstep v)
    · exact forall_congr' fun v => (ih hqs0 hinj_qs _).trans (hstep v)

/-- Soundness of `prenexOr` on nonempty graphs when bound indices are disjoint. -/
theorem models_prenexOr_iff {V : Type*} [Nonempty V] {φ₁ φ₂ : PrenexMSO} {ψ₁ ψ₂ : MSOFormula}
    (hwf₁ : RpnWF φ₁.matrix ψ₁) (hwf₂ : RpnWF φ₂.matrix ψ₂)
    (hdisjV₁ : ∀ q ∈ φ₁.quantifiers, q.isSet = false → ¬ HasVConst q.idx ψ₂)
    (hdisjS₁ : ∀ q ∈ φ₁.quantifiers, q.isSet = true → ¬ HasSConst q.idx ψ₂)
    (hdisjV₂ : ∀ q ∈ φ₂.quantifiers, q.isSet = false → ¬ HasVConst q.idx ψ₁)
    (hdisjS₂ : ∀ q ∈ φ₂.quantifiers, q.isSet = true → ¬ HasSConst q.idx ψ₁)
    (T : Triplet V) :
    Models T (prenexOr φ₁ φ₂).toMSO ↔ Models T φ₁.toMSO ∨ Models T φ₂.toMSO := by
  have hwf_or := RpnWF.or hwf₁ hwf₂
  simp only [prenexOr, toMSO_eq_foldr, hwf₁.tokensToMSO_eq, hwf₂.tokensToMSO_eq,
    hwf_or.tokensToMSO_eq,
    List.foldr_append]
  have hstep : Models T (φ₁.quantifiers.foldr applyQuant
        (φ₂.quantifiers.foldr applyQuant (MSOFormula.or ψ₁ ψ₂))) ↔
      Models T (φ₁.quantifiers.foldr applyQuant
        (MSOFormula.or ψ₁ (φ₂.quantifiers.foldr applyQuant ψ₂))) := by
    have hright : ∀ T' : Triplet V,
        Models T' (φ₂.quantifiers.foldr applyQuant (MSOFormula.or ψ₁ ψ₂)) ↔
          Models T' (MSOFormula.or ψ₁ (φ₂.quantifiers.foldr applyQuant ψ₂)) := fun T' => by
      rw [models_foldr_applyQuant_or_right _ _ _ hwf₁.noVars hwf₂.noVars hdisjV₂ hdisjS₂,
        models_or]
    suffices ∀ (qs : List PrenexQuant) (A B : MSOFormula),
        NoVars A → NoVars B → (∀ T', Models T' A ↔ Models T' B) →
        ∀ T', Models T' (qs.foldr applyQuant A) ↔ Models T' (qs.foldr applyQuant B) from
      this φ₁.quantifiers _ _
        (noVars_applyQuant_foldr _
          (show NoVars (MSOFormula.or ψ₁ ψ₂) from ⟨hwf₁.noVars, hwf₂.noVars⟩))
        (show NoVars (MSOFormula.or ψ₁ _) from
          ⟨hwf₁.noVars, noVars_applyQuant_foldr _ hwf₂.noVars⟩)
        hright T
    intro qs
    induction qs with
    | nil => intro A B _ _ h T'; exact h T'
    | cons q qs ihq =>
      intro A B hA hB h T'
      have hA' := noVars_applyQuant_foldr qs hA
      have hB' := noVars_applyQuant_foldr qs hB
      cases h1 : q.isSet <;> cases h2 : q.isUniversal <;>
        simp only [List.foldr_cons, applyQuant_eq_match, h1, h2, models_existsV, models_forallV,
          models_existsS, models_forallS, substV_of_noVars hA', substV_of_noVars hB',
          substS_of_noVars hA', substS_of_noVars hB']
      · exact exists_congr fun _ => ihq A B hA hB h _
      · exact forall_congr' fun _ => ihq A B hA hB h _
      · exact exists_congr fun _ => ihq A B hA hB h _
      · exact forall_congr' fun _ => ihq A B hA hB h _
  rw [hstep, models_foldr_applyQuant_or_left _ _ _ hwf₁.noVars
    (noVars_applyQuant_foldr _ hwf₂.noVars)
    (fun q hq hset hc => hdisjV₁ q hq hset ((hasVConst_applyQuant_foldr _ _ _).mp hc))
    (fun q hq hset hc => hdisjS₁ q hq hset ((hasSConst_applyQuant_foldr _ _ _).mp hc))]

/-- Soundness of `prenexNeg`. -/
theorem models_prenexNeg_iff {V : Type*} {φ : PrenexMSO} {ψ : MSOFormula}
    (hwf : RpnWF φ.matrix ψ) (T : Triplet V) :
    Models T (prenexNeg φ).toMSO ↔ ¬ Models T φ.toMSO := by
  have hwf' := RpnWF.neg hwf
  simp only [prenexNeg, toMSO_eq_foldr, hwf.tokensToMSO_eq, hwf'.tokensToMSO_eq]
  exact models_foldr_applyQuant_neg _ _ hwf.noVars T

/-- Soundness of `prenexAnd` on nonempty graphs when bound indices are disjoint. -/
theorem models_prenexAnd_iff {V : Type*} [Nonempty V] {φ₁ φ₂ : PrenexMSO} {ψ₁ ψ₂ : MSOFormula}
    (hwf₁ : RpnWF φ₁.matrix ψ₁) (hwf₂ : RpnWF φ₂.matrix ψ₂)
    (hdisjV₁ : ∀ q ∈ φ₁.quantifiers, q.isSet = false → ¬ HasVConst q.idx ψ₂)
    (hdisjS₁ : ∀ q ∈ φ₁.quantifiers, q.isSet = true → ¬ HasSConst q.idx ψ₂)
    (hdisjV₂ : ∀ q ∈ φ₂.quantifiers, q.isSet = false → ¬ HasVConst q.idx ψ₁)
    (hdisjS₂ : ∀ q ∈ φ₂.quantifiers, q.isSet = true → ¬ HasSConst q.idx ψ₁)
    (T : Triplet V) :
    Models T (prenexAnd φ₁ φ₂).toMSO ↔ Models T φ₁.toMSO ∧ Models T φ₂.toMSO := by
  unfold prenexAnd
  rw [models_prenexNeg_iff (RpnWF.or (RpnWF.neg hwf₁) (RpnWF.neg hwf₂)),
    models_prenexOr_iff (RpnWF.neg hwf₁) (RpnWF.neg hwf₂)
      (fun q hq hset => by
        simp only [prenexNeg, List.mem_map] at hq
        obtain ⟨q₀, hq₀, rfl⟩ := hq; exact hdisjV₁ q₀ hq₀ hset)
      (fun q hq hset => by
        simp only [prenexNeg, List.mem_map] at hq
        obtain ⟨q₀, hq₀, rfl⟩ := hq; exact hdisjS₁ q₀ hq₀ hset)
      (fun q hq hset => by
        simp only [prenexNeg, List.mem_map] at hq
        obtain ⟨q₀, hq₀, rfl⟩ := hq; exact hdisjV₂ q₀ hq₀ hset)
      (fun q hq hset => by
        simp only [prenexNeg, List.mem_map] at hq
        obtain ⟨q₀, hq₀, rfl⟩ := hq; exact hdisjS₂ q₀ hq₀ hset),
    models_prenexNeg_iff hwf₁, models_prenexNeg_iff hwf₂]
  tauto

end PrenexMSO

end Papers.arxiv_2109_10333
