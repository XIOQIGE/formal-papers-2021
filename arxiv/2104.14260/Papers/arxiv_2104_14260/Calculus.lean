module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Paulson, "A Machine-Assisted
   Proof of G\"odel's Incompleteness Theorems for the Theory of Hereditarily Finite Sets",
   arXiv:2104.14260, https://arxiv.org/abs/2104.14260, DOI:
   https://doi.org/10.1017/S1755020314000112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14260.ModelSetTheory

/-!
# Hilbert-Style Proof Calculus and Soundness for HF Set Theory

Formalization of Lawrence C. Paulson's 9-rule Hilbert-style proof system `hfthm`
(`H ⊢ A`) for the first-order theory of hereditarily finite sets (`HF`), parameterized by an
arbitrary extra axiom `extraAxiom : HFFormula`, together with the Deduction Theorem, first-order
quantifier and substitution rules, and soundness (`HFThm.sound`).

## Main declarations

* `Papers.arxiv_2104_14260.booleanAxioms`, `Papers.arxiv_2104_14260.equalityAxioms`,
  `Papers.arxiv_2104_14260.specialAxioms`, `Papers.arxiv_2104_14260.hf1Axiom`,
  `Papers.arxiv_2104_14260.hf2Axiom`, `Papers.arxiv_2104_14260.hfAxioms`,
  `Papers.arxiv_2104_14260.inductionAxioms`: Świerczkowski's axiom sets for `HF`.
* `Papers.arxiv_2104_14260.HFThm`: Paulson's 9-rule inductive derivability relation (`Hyp`,
  `Extra`, `Bool`, `Eq`, `Spec`, `HF`, `Ind`, `MP`, `Exists`), together with `HFThm.of_tru`.
* `Papers.arxiv_2104_14260.LinearHFThm`, `Papers.arxiv_2104_14260.HFThm.empty_iff_linear`:
  Świerczkowski's hypothesis-free Hilbert calculus and its equivalence with `HFThm extraAxiom ∅`.
* `Papers.arxiv_2104_14260.HFThm.mono`, `Papers.arxiv_2104_14260.HFThm.deduction`,
  `Papers.arxiv_2104_14260.HFThm.undeduction`, `Papers.arxiv_2104_14260.HFThm.deduction_iff`,
  `Papers.arxiv_2104_14260.HFThm.exists_finset_subset`,
  `Papers.arxiv_2104_14260.HFThm.all_intro`, `Papers.arxiv_2104_14260.HFThm.all_elim`,
  `Papers.arxiv_2104_14260.HFThm.subst`: structural, propositional, and first-order derived rules.
* `Papers.arxiv_2104_14260.HFThm.sound`: soundness of `HFThm` with respect to every `IsHFModel M`
  validating `extraAxiom` (`hfthm_sound` in Paulson).
* `Papers.arxiv_2104_14260.HFSet.instHFStructure`,
  `Papers.arxiv_2104_14260.HFSet.instIsHFModel`, `Papers.arxiv_2104_14260.defaultEnv`:
  standard `HFSet` interpretation, `IsHFModel HFSet` instance, and default assignment `e0`.

## Source correspondence

* `logic-paper.tex`:
  - Section 3 (``, lines 311–348, 404): `booleanAxioms`, `equalityAxioms`,
    `specialAxioms`, `hfAxioms`, `inductionAxioms`, `HFThm`, `LinearHFThm`,
    `HFThm.empty_iff_linear`, `HFThm.deduction`, `HFSet.instHFStructure`, `HFSet.instIsHFModel`,
    `defaultEnv`.
  - Section 5 (``, lines 538, 549): `HFThm.sound` (`hfthm_sound`).
  - Section 6 (``, lines 597–601): `HFThm.subst`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14260

/-! ### Part I: Świerczkowski's Axiom Sets for HF -/

/-- Classical propositional Hilbert axiom schemas (`boolean_axioms` in Paulson). -/
def booleanAxioms : Set HFFormula :=
  {F | ∃ A B C : HFFormula,
    F = A.imp (B.imp A) ∨
    F = (A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)) ∨
    F = (B.neg.imp A.neg).imp (A.imp B) ∨
    F = A.imp (A.disj B) ∨
    F = B.imp (A.disj B) ∨
    F = (A.imp C).imp ((B.imp C).imp ((A.disj B).imp C))}

theorem mem_booleanAxioms_iff {F : HFFormula} :
    F ∈ booleanAxioms ↔ ∃ A B C : HFFormula,
      F = A.imp (B.imp A) ∨
      F = (A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)) ∨
      F = (B.neg.imp A.neg).imp (A.imp B) ∨
      F = A.imp (A.disj B) ∨
      F = B.imp (A.disj B) ∨
      F = (A.imp C).imp ((B.imp C).imp ((A.disj B).imp C)) := Iff.rfl

/-- First-order equality axioms for `0`, `◁`, and `∈` (`equality_axioms` in Paulson). -/
def equalityAxioms : Set HFFormula :=
  {F | ∃ x y z : HFName,
    F = HFFormula.eq (.var x) (.var x) ∨
    F = (HFFormula.eq (.var x) (.var y)).imp (HFFormula.eq (.var y) (.var x)) ∨
    F = (HFFormula.eq (.var x) (.var y)).imp
      ((HFFormula.eq (.var y) (.var z)).imp (HFFormula.eq (.var x) (.var z))) ∨
    F = (HFFormula.eq (.var x) (.var y)).imp
      (HFFormula.eq (.eats (.var x) (.var z)) (.eats (.var y) (.var z))) ∨
    F = (HFFormula.eq (.var x) (.var y)).imp
      (HFFormula.eq (.eats (.var z) (.var x)) (.eats (.var z) (.var y))) ∨
    F = (HFFormula.eq (.var x) (.var y)).imp
      ((HFFormula.mem (.var x) (.var z)).imp (HFFormula.mem (.var y) (.var z))) ∨
    F = (HFFormula.eq (.var x) (.var y)).imp
      ((HFFormula.mem (.var z) (.var x)).imp (HFFormula.mem (.var z) (.var y)))}

theorem mem_equalityAxioms_iff {F : HFFormula} :
    F ∈ equalityAxioms ↔ ∃ x y z : HFName,
      F = HFFormula.eq (.var x) (.var x) ∨
      F = (HFFormula.eq (.var x) (.var y)).imp (HFFormula.eq (.var y) (.var x)) ∨
      F = (HFFormula.eq (.var x) (.var y)).imp
        ((HFFormula.eq (.var y) (.var z)).imp (HFFormula.eq (.var x) (.var z))) ∨
      F = (HFFormula.eq (.var x) (.var y)).imp
        (HFFormula.eq (.eats (.var x) (.var z)) (.eats (.var y) (.var z))) ∨
      F = (HFFormula.eq (.var x) (.var y)).imp
        (HFFormula.eq (.eats (.var z) (.var x)) (.eats (.var z) (.var y))) ∨
      F = (HFFormula.eq (.var x) (.var y)).imp
        ((HFFormula.mem (.var x) (.var z)).imp (HFFormula.mem (.var y) (.var z))) ∨
      F = (HFFormula.eq (.var x) (.var y)).imp
        ((HFFormula.mem (.var z) (.var x)).imp (HFFormula.mem (.var z) (.var y))) :=
  Iff.rfl

/-- Quantifier introduction axioms `A[i := t] → ∃ i, A` (`special_axioms` in Paulson). -/
def specialAxioms : Set HFFormula :=
  {F | ∃ (A : HFFormula) (i : HFName) (t : HFTerm), F = (A.subst i t).imp (.ex i A)}

theorem mem_specialAxioms_iff {F : HFFormula} :
    F ∈ specialAxioms ↔ ∃ (A : HFFormula) (i : HFName) (t : HFTerm),
      F = (A.subst i t).imp (.ex i A) := Iff.rfl

/-- Sentence formalizing Świerczkowski's axiom `(HF1)`: `∀ z, z = 0 ↔ ∀ x, ¬ (x ∈ z)`. -/
def hf1Axiom : HFFormula :=
  let vz := HFName.ofNat 0; let vx := HFName.ofNat 1
  .all vz ((HFFormula.eq (.var vz) .zero).iff (.all vx (HFFormula.mem (.var vx) (.var vz)).neg))

theorem hf1Axiom_def :
    hf1Axiom =
      .all (HFName.ofNat 0) ((HFFormula.eq (.var (HFName.ofNat 0)) .zero).iff
        (.all (HFName.ofNat 1) (HFFormula.mem (.var (HFName.ofNat 1)) (.var (HFName.ofNat 0))).neg))
    := by rfl

/-- Sentence formalizing Świerczkowski's axiom `(HF2)`:
`∀ x y z, z = x ◁ y ↔ ∀ u, u ∈ z ↔ u ∈ x ∨ u = y`. -/
def hf2Axiom : HFFormula :=
  let vx := HFName.ofNat 0; let vy := HFName.ofNat 1
  let vz := HFName.ofNat 2; let vu := HFName.ofNat 3
  .all vx (.all vy (.all vz ((HFFormula.eq (.var vz) (.eats (.var vx) (.var vy))).iff
    (.all vu ((HFFormula.mem (.var vu) (.var vz)).iff
      ((HFFormula.mem (.var vu) (.var vx)).disj (.eq (.var vu) (.var vy))))))))

theorem hf2Axiom_def :
    hf2Axiom =
      .all (HFName.ofNat 0) (.all (HFName.ofNat 1) (.all (HFName.ofNat 2)
        ((HFFormula.eq (.var (HFName.ofNat 2))
            (.eats (.var (HFName.ofNat 0)) (.var (HFName.ofNat 1)))).iff
          (.all (HFName.ofNat 3)
            ((HFFormula.mem (.var (HFName.ofNat 3)) (.var (HFName.ofNat 2))).iff
              ((HFFormula.mem (.var (HFName.ofNat 3)) (.var (HFName.ofNat 0))).disj
                (.eq (.var (HFName.ofNat 3)) (.var (HFName.ofNat 1))))))))) := by rfl

/-- Świerczkowski's non-logical axioms `(HF1)` and `(HF2)` (`HF_axioms` in Paulson). -/
def hfAxioms : Set HFFormula := {hf1Axiom, hf2Axiom}

theorem mem_hfAxioms_iff {F : HFFormula} : F ∈ hfAxioms ↔ F = hf1Axiom ∨ F = hf2Axiom :=
  Iff.rfl

/-- First-order induction schema `(HF3)` over `0` and `◁` (`induction_axioms` in Paulson). -/
def inductionAxioms : Set HFFormula :=
  {F | ∃ (A : HFFormula) (i vx vy : HFName),
    vx ∉ A.supp ∧ vx ≠ i ∧ vy ∉ A.supp ∧ vy ≠ i ∧ vy ≠ vx ∧
    F = ((A.subst i .zero).conj (.all vx (.all vy ((A.subst i (.var vx)).imp
      ((A.subst i (.var vy)).imp (A.subst i (.eats (.var vx) (.var vy)))))))).imp (.all i A)}

theorem mem_inductionAxioms_iff {F : HFFormula} :
    F ∈ inductionAxioms ↔ ∃ (A : HFFormula) (i vx vy : HFName),
      vx ∉ A.supp ∧ vx ≠ i ∧ vy ∉ A.supp ∧ vy ≠ i ∧ vy ≠ vx ∧
      F = ((A.subst i .zero).conj (.all vx (.all vy ((A.subst i (.var vx)).imp
        ((A.subst i (.var vy)).imp (A.subst i (.eats (.var vx) (.var vy)))))))).imp (.all i A) :=
  Iff.rfl

/-! ### Part II: Variable Renaming and Paulson's 9-Rule Proof System (`HFThm`) -/

/-- Renaming of free variables in an `HFTerm`. -/
def renameTerm (ρ : HFName → HFName) : HFTerm → HFTerm
  | .zero => .zero
  | .var k => .var (ρ k)
  | .eats t₁ t₂ => .eats (renameTerm ρ t₁) (renameTerm ρ t₂)

private def renameDBTerm (ρ : HFName → HFName) : DBTerm → DBTerm
  | .zero => .zero
  | .fvar k => .fvar (ρ k)
  | .bvar n => .bvar n
  | .eats t₁ t₂ => .eats (renameDBTerm ρ t₁) (renameDBTerm ρ t₂)

private def renameDBFormula (ρ : HFName → HFName) : DBFormula → DBFormula
  | .mem t₁ t₂ => .mem (renameDBTerm ρ t₁) (renameDBTerm ρ t₂)
  | .eq t₁ t₂ => .eq (renameDBTerm ρ t₁) (renameDBTerm ρ t₂)
  | .disj φ ψ => .disj (renameDBFormula ρ φ) (renameDBFormula ρ ψ)
  | .neg φ => .neg (renameDBFormula ρ φ)
  | .ex φ => .ex (renameDBFormula ρ φ)

private lemma renameDBTerm_lcAt (ρ : HFName → HFName) (t : DBTerm) (d : ℕ) :
    (renameDBTerm ρ t).lcAt d ↔ t.lcAt d := by
  induction t <;> simp_all [renameDBTerm]

private lemma renameDBFormula_lcAt (ρ : HFName → HFName) (φ : DBFormula) (d : ℕ) :
    (renameDBFormula ρ φ).lcAt d ↔ φ.lcAt d := by
  induction φ generalizing d <;> simp_all [renameDBFormula, renameDBTerm_lcAt]

private lemma renameDBTerm_evalIn {M : Type*} [HFStructure M] (ρ : HFName → HFName)
    (e : HFName → M) (t : DBTerm) (b : List M) :
    (renameDBTerm ρ t).evalIn M e b = t.evalIn M (e ∘ ρ) b := by
  induction t <;> simp_all [renameDBTerm]

private lemma renameDBFormula_evalIn {M : Type*} [HFStructure M] (ρ : HFName → HFName)
    (e : HFName → M) (φ : DBFormula) (b : List M) :
    (renameDBFormula ρ φ).evalIn M e b ↔ φ.evalIn M (e ∘ ρ) b := by
  induction φ generalizing b <;> simp_all [renameDBFormula, renameDBTerm_evalIn]

/-- Capture-avoiding renaming of free variables in an `HFFormula`. -/
def renameFormula (ρ : HFName → HFName) (A : HFFormula) : HFFormula :=
  HFFormula.equivLocallyClosedDB.symm
    ⟨renameDBFormula ρ A.toDB, (renameDBFormula_lcAt ρ A.toDB 0).2 A.toDB_lcAt⟩

theorem renameFormula_evalIn {M : Type*} [HFStructure M] (ρ : HFName → HFName)
    (e : HFName → M) (A : HFFormula) :
    (renameFormula ρ A).evalIn M e ↔ A.evalIn M (e ∘ ρ) := by
  dsimp only [renameFormula]
  rw [HFFormula.evalIn_def, HFFormula.toDB_equivLocallyClosedDB_symm,
    renameDBFormula_evalIn, ← HFFormula.evalIn_def]

theorem renameFormula_supp_subset (ρ : HFName → HFName) (A : HFFormula) :
    (renameFormula ρ A).supp ⊆ A.supp.image ρ := by
  have ht : ∀ t : DBTerm, (renameDBTerm ρ t).fvars ⊆ t.fvars.image ρ := by
    intro t; induction t with
    | zero | bvar _ => simp [renameDBTerm]
    | fvar k => simp [renameDBTerm]
    | eats t₁ t₂ ih₁ ih₂ =>
      simpa [renameDBTerm, Finset.image_union] using Finset.union_subset_union ih₁ ih₂
  have hf : ∀ φ : DBFormula, (renameDBFormula ρ φ).fvars ⊆ φ.fvars.image ρ := by
    intro φ; induction φ with
    | mem t₁ t₂ | eq t₁ t₂ =>
      simpa [renameDBFormula, Finset.image_union] using Finset.union_subset_union (ht t₁) (ht t₂)
    | disj φ ψ ih₁ ih₂ =>
      simpa [renameDBFormula, Finset.image_union] using Finset.union_subset_union ih₁ ih₂
    | neg φ ih | ex φ ih =>
      simpa [renameDBFormula] using ih
  dsimp only [renameFormula]
  rw [HFFormula.supp_def, HFFormula.toDB_equivLocallyClosedDB_symm, HFFormula.supp_def]
  exact hf A.toDB

private lemma renameDBTerm_ofHFTerm (ρ : HFName → HFName) (t : HFTerm) :
    renameDBTerm ρ (DBTerm.ofHFTerm t) = DBTerm.ofHFTerm (renameTerm ρ t) := by
  induction t <;> simp_all [renameDBTerm, renameTerm]

private lemma renameDBTerm_abst (ρ : HFName → HFName) (hρ : Function.Injective ρ)
    (t : DBTerm) (i : HFName) (d : ℕ) :
    (renameDBTerm ρ t).abst (ρ i) d = renameDBTerm ρ (t.abst i d) := by
  induction t with
  | zero | bvar _ => rfl
  | fvar k =>
    by_cases hik : i = k
    · subst hik; simp [renameDBTerm]
    · have hne : ρ i ≠ ρ k := fun h ↦ hik (hρ h)
      simp [renameDBTerm, hik, hne]
  | eats t₁ t₂ ih₁ ih₂ => simp [renameDBTerm, ih₁, ih₂]

private lemma renameDBFormula_abst (ρ : HFName → HFName) (hρ : Function.Injective ρ)
    (φ : DBFormula) (i : HFName) (d : ℕ) :
    (renameDBFormula ρ φ).abst (ρ i) d = renameDBFormula ρ (φ.abst i d) := by
  induction φ generalizing d with
  | mem t₁ t₂ | eq t₁ t₂ => simp [renameDBFormula, renameDBTerm_abst ρ hρ]
  | disj φ ψ ih₁ ih₂ => simp [renameDBFormula, ih₁, ih₂]
  | neg φ ih => simp [renameDBFormula, ih]
  | ex φ ih => simp [renameDBFormula, ih]

private lemma renameDBTerm_substFVar (ρ : HFName → HFName) (hρ : Function.Injective ρ)
    (t : DBTerm) (i : HFName) (x : HFTerm) :
    (renameDBTerm ρ t).substFVar (ρ i) (renameTerm ρ x) =
      renameDBTerm ρ (t.substFVar i x) := by
  induction t with
  | zero | bvar _ => rfl
  | fvar k =>
    by_cases hik : i = k
    · subst hik; simp [renameDBTerm, renameDBTerm_ofHFTerm]
    · have hne : ρ i ≠ ρ k := fun h ↦ hik (hρ h)
      simp [renameDBTerm, hik, hne]
  | eats t₁ t₂ ih₁ ih₂ => simp [renameDBTerm, ih₁, ih₂]

private lemma renameDBFormula_substFVar (ρ : HFName → HFName) (hρ : Function.Injective ρ)
    (φ : DBFormula) (i : HFName) (x : HFTerm) :
    (renameDBFormula ρ φ).substFVar (ρ i) (renameTerm ρ x) =
      renameDBFormula ρ (φ.substFVar i x) := by
  induction φ with
  | mem t₁ t₂ | eq t₁ t₂ => simp [renameDBFormula, renameDBTerm_substFVar ρ hρ]
  | disj φ ψ ih₁ ih₂ => simp [renameDBFormula, ih₁, ih₂]
  | neg φ ih => simp [renameDBFormula, ih]
  | ex φ ih => simp [renameDBFormula, ih]

@[simp] theorem renameFormula_mem (ρ : HFName → HFName) (t₁ t₂ : HFTerm) :
    renameFormula ρ (.mem t₁ t₂) = .mem (renameTerm ρ t₁) (renameTerm ρ t₂) := by
  ext; simp [renameFormula, renameDBFormula, renameDBTerm_ofHFTerm]

@[simp] theorem renameFormula_eq (ρ : HFName → HFName) (t₁ t₂ : HFTerm) :
    renameFormula ρ (.eq t₁ t₂) = .eq (renameTerm ρ t₁) (renameTerm ρ t₂) := by
  ext; simp [renameFormula, renameDBFormula, renameDBTerm_ofHFTerm]

@[simp] theorem renameFormula_disj (ρ : HFName → HFName) (A B : HFFormula) :
    renameFormula ρ (A.disj B) = (renameFormula ρ A).disj (renameFormula ρ B) := by
  ext; simp [renameFormula, renameDBFormula]

@[simp] theorem renameFormula_neg (ρ : HFName → HFName) (A : HFFormula) :
    renameFormula ρ A.neg = (renameFormula ρ A).neg := by
  ext; simp [renameFormula, renameDBFormula]

@[simp] theorem renameFormula_tru (ρ : HFName → HFName) :
    renameFormula ρ .tru = .tru := by
  simp [HFFormula.tru_def, renameTerm]

@[simp] theorem renameFormula_fls (ρ : HFName → HFName) :
    renameFormula ρ .fls = .fls := by
  simp [HFFormula.fls_def]

@[simp] theorem renameFormula_imp (ρ : HFName → HFName) (A B : HFFormula) :
    renameFormula ρ (A.imp B) = (renameFormula ρ A).imp (renameFormula ρ B) := by
  simp [HFFormula.imp_def]

@[simp] theorem renameFormula_conj (ρ : HFName → HFName) (A B : HFFormula) :
    renameFormula ρ (A.conj B) = (renameFormula ρ A).conj (renameFormula ρ B) := by
  simp [HFFormula.conj_def]

@[simp] theorem renameFormula_iff (ρ : HFName → HFName) (A B : HFFormula) :
    renameFormula ρ (A.iff B) = (renameFormula ρ A).iff (renameFormula ρ B) := by
  simp [HFFormula.iff_def]

theorem renameFormula_comp (ρ₁ ρ₂ : HFName → HFName) (A : HFFormula) :
    renameFormula ρ₁ (renameFormula ρ₂ A) = renameFormula (ρ₁ ∘ ρ₂) A := by
  have ht : ∀ t : DBTerm, renameDBTerm ρ₁ (renameDBTerm ρ₂ t) = renameDBTerm (ρ₁ ∘ ρ₂) t := by
    intro t; induction t <;> simp_all [renameDBTerm]
  have hf : ∀ φ : DBFormula,
      renameDBFormula ρ₁ (renameDBFormula ρ₂ φ) = renameDBFormula (ρ₁ ∘ ρ₂) φ := by
    intro φ; induction φ <;> simp_all [renameDBFormula]
  ext; simp [renameFormula, hf]

theorem renameFormula_ex (ρ : HFName → HFName) (hρ : Function.Injective ρ)
    (i : HFName) (A : HFFormula) :
    renameFormula ρ (.ex i A) = .ex (ρ i) (renameFormula ρ A) := by
  ext; simp [renameFormula, renameDBFormula, renameDBFormula_abst ρ hρ]

theorem renameFormula_all (ρ : HFName → HFName) (hρ : Function.Injective ρ)
    (i : HFName) (A : HFFormula) :
    renameFormula ρ (.all i A) = .all (ρ i) (renameFormula ρ A) := by
  simp [HFFormula.all_def, renameFormula_ex ρ hρ]

theorem renameFormula_subst (ρ : HFName → HFName) (hρ : Function.Injective ρ)
    (A : HFFormula) (i : HFName) (x : HFTerm) :
    renameFormula ρ (A.subst i x) = (renameFormula ρ A).subst (ρ i) (renameTerm ρ x) := by
  ext; simp [renameFormula, renameDBFormula_substFVar ρ hρ]

theorem renameFormula_hf1Axiom (ρ : HFName → HFName) (hρ : Function.Injective ρ) :
    renameFormula ρ hf1Axiom = hf1Axiom := by
  rw [hf1Axiom_def]
  simp only [renameFormula_all ρ hρ, renameFormula_iff, renameFormula_eq, renameFormula_neg,
    renameFormula_mem, renameTerm]
  ext; simp [HFFormula.all_def, HFFormula.iff_def, HFFormula.conj_def, HFFormula.imp_def,
    hρ.eq_iff]

theorem renameFormula_hf2Axiom (ρ : HFName → HFName) (hρ : Function.Injective ρ) :
    renameFormula ρ hf2Axiom = hf2Axiom := by
  rw [hf2Axiom_def]
  simp only [renameFormula_all ρ hρ, renameFormula_iff, renameFormula_eq, renameFormula_disj,
    renameFormula_mem, renameTerm]
  ext; simp [HFFormula.all_def, HFFormula.iff_def, HFFormula.conj_def, HFFormula.imp_def,
    hρ.eq_iff]

/-- If `ρ` fixes every free variable of `A`, then `renameFormula ρ A = A`. -/
theorem renameFormula_eq_self_of_fixed {ρ : HFName → HFName} {A : HFFormula}
    (hfix : ∀ k ∈ A.supp, ρ k = k) : renameFormula ρ A = A := by
  have ht : ∀ t : DBTerm, (∀ k ∈ t.fvars, ρ k = k) → renameDBTerm ρ t = t := by
    intro t ht; induction t with
    | zero | bvar _ => rfl
    | fvar k => simp [renameDBTerm, ht k (by simp)]
    | eats t₁ t₂ ih₁ ih₂ =>
      simp [renameDBTerm, ih₁ fun k hk ↦ ht k (by simp [hk]),
        ih₂ fun k hk ↦ ht k (by simp [hk])]
  have hf : ∀ φ : DBFormula, (∀ k ∈ φ.fvars, ρ k = k) → renameDBFormula ρ φ = φ := by
    intro φ hφ; induction φ with
    | mem t₁ t₂ | eq t₁ t₂ =>
      simp [renameDBFormula, ht t₁ fun k hk ↦ hφ k (by simp [hk]),
        ht t₂ fun k hk ↦ hφ k (by simp [hk])]
    | disj φ ψ ih₁ ih₂ =>
      simp [renameDBFormula, ih₁ fun k hk ↦ hφ k (by simp [hk]),
        ih₂ fun k hk ↦ hφ k (by simp [hk])]
    | neg φ ih | ex φ ih =>
      simp [renameDBFormula, ih fun k hk ↦ hφ k (by simp [hk])]
  ext
  simp only [renameFormula, HFFormula.toDB_equivLocallyClosedDB_symm]
  rw [HFFormula.supp_def] at hfix
  exact hf A.toDB hfix

/-- `renameFormula` depends only on the values of the renaming on `A.supp`. -/
theorem renameFormula_congr {ρ₁ ρ₂ : HFName → HFName} {A : HFFormula}
    (h : ∀ k ∈ A.supp, ρ₁ k = ρ₂ k) : renameFormula ρ₁ A = renameFormula ρ₂ A := by
  have ht : ∀ t : DBTerm, (∀ k ∈ t.fvars, ρ₁ k = ρ₂ k) →
      renameDBTerm ρ₁ t = renameDBTerm ρ₂ t := fun t ht ↦ by
    induction t with
    | zero | bvar _ => rfl
    | fvar k => simp [renameDBTerm, ht k (by simp)]
    | eats _ _ ih₁ ih₂ =>
      simp [renameDBTerm, ih₁ fun k hk ↦ ht k (by simp [hk]), ih₂ fun k hk ↦ ht k (by simp [hk])]
  have hf : ∀ φ : DBFormula, (∀ k ∈ φ.fvars, ρ₁ k = ρ₂ k) →
      renameDBFormula ρ₁ φ = renameDBFormula ρ₂ φ := fun φ hφ ↦ by
    induction φ with
    | mem t₁ t₂ | eq t₁ t₂ =>
      simp [renameDBFormula, ht t₁ fun k hk ↦ hφ k (by simp [hk]),
        ht t₂ fun k hk ↦ hφ k (by simp [hk])]
    | disj _ _ ih₁ ih₂ =>
      simp [renameDBFormula, ih₁ fun k hk ↦ hφ k (by simp [hk]),
        ih₂ fun k hk ↦ hφ k (by simp [hk])]
    | neg _ ih | ex _ ih => simp [renameDBFormula, ih hφ]
  ext; rw [HFFormula.supp_def] at h
  simp [renameFormula, hf A.toDB h]

/-- Capture-avoiding variable substitution `A.subst i (.var j)` coincides with
`renameFormula (Function.update id i j) A`. -/
theorem subst_var_eq_renameFormula (A : HFFormula) (i j : HFName) :
    A.subst i (.var j) = renameFormula (Function.update id i j) A := by
  have ht : ∀ t : DBTerm, t.substFVar i (.var j) = renameDBTerm (Function.update id i j) t := by
    intro t; induction t with
    | zero | bvar _ => rfl
    | fvar k => by_cases hik : i = k <;> [subst hik; skip] <;> simp [renameDBTerm, Ne.symm, *]
    | eats _ _ ih₁ ih₂ => simp [renameDBTerm, ih₁, ih₂]
  have hf : ∀ φ : DBFormula,
      φ.substFVar i (.var j) = renameDBFormula (Function.update id i j) φ := by
    intro φ; induction φ <;> simp_all [renameDBFormula]
  ext; simp [renameFormula, hf]

private inductive FinHFThm (extraAxiom : HFFormula) : Finset HFFormula → HFFormula → Prop where
  | hyp {Γ : Finset HFFormula} {A : HFFormula} (hA : A ∈ Γ) : FinHFThm extraAxiom Γ A
  | extra (Γ : Finset HFFormula) : FinHFThm extraAxiom Γ extraAxiom
  | bool (Γ : Finset HFFormula) {A : HFFormula} (hA : A ∈ booleanAxioms) : FinHFThm extraAxiom Γ A
  | eq (Γ : Finset HFFormula) {A : HFFormula} (hA : A ∈ equalityAxioms) : FinHFThm extraAxiom Γ A
  | spec (Γ : Finset HFFormula) {A : HFFormula} (hA : A ∈ specialAxioms) : FinHFThm extraAxiom Γ A
  | hf (Γ : Finset HFFormula) {A : HFFormula} (hA : A ∈ hfAxioms) : FinHFThm extraAxiom Γ A
  | ind (Γ : Finset HFFormula) {A : HFFormula} (hA : A ∈ inductionAxioms) : FinHFThm extraAxiom Γ A
  | mp {Γ Γ' : Finset HFFormula} {A B : HFFormula} :
      FinHFThm extraAxiom Γ (A.imp B) → FinHFThm extraAxiom Γ' A → FinHFThm extraAxiom (Γ ∪ Γ') B
  | exists_intro {Γ : Finset HFFormula} {A B : HFFormula} (i : HFName) :
      FinHFThm extraAxiom Γ (A.imp B) → i ∉ B.supp → (∀ C ∈ Γ, i ∉ C.supp) →
      FinHFThm extraAxiom Γ ((HFFormula.ex i A).imp B)

/-- Paulson's 9-rule inductive provability relation `H ⊢ A` (`hfthm` in `logic-paper.tex`
lines 314–333), parameterized by `extraAxiom`. -/
inductive HFThm (extraAxiom : HFFormula) : Set HFFormula → HFFormula → Prop where
  /-- Hypothesis rule (`Hyp`): `A ∈ H → H ⊢ A`. -/
  | hyp {H : Set HFFormula} {A : HFFormula} (hA : A ∈ H) : HFThm extraAxiom H A
  /-- Extra axiom rule (`Extra`): `H ⊢ extraAxiom`. -/
  | extra (H : Set HFFormula) : HFThm extraAxiom H extraAxiom
  /-- Boolean axiom rule (`Bool`): `A ∈ booleanAxioms → H ⊢ A`. -/
  | bool (H : Set HFFormula) {A : HFFormula} (hA : A ∈ booleanAxioms) : HFThm extraAxiom H A
  /-- Equality axiom rule (`Eq`): `A ∈ equalityAxioms → H ⊢ A`. -/
  | eq (H : Set HFFormula) {A : HFFormula} (hA : A ∈ equalityAxioms) : HFThm extraAxiom H A
  /-- Special quantifier axiom rule (`Spec`): `A ∈ specialAxioms → H ⊢ A`. -/
  | spec (H : Set HFFormula) {A : HFFormula} (hA : A ∈ specialAxioms) : HFThm extraAxiom H A
  /-- HF set axiom rule (`HF`): `A ∈ hfAxioms → H ⊢ A`. -/
  | hf (H : Set HFFormula) {A : HFFormula} (hA : A ∈ hfAxioms) : HFThm extraAxiom H A
  /-- HF induction axiom rule (`Ind`): `A ∈ inductionAxioms → H ⊢ A`. -/
  | ind (H : Set HFFormula) {A : HFFormula} (hA : A ∈ inductionAxioms) : HFThm extraAxiom H A
  /-- Modus ponens rule (`MP`): `H ⊢ A → B → H' ⊢ A → H ∪ H' ⊢ B`. -/
  | mp {H H' : Set HFFormula} {A B : HFFormula} :
      HFThm extraAxiom H (A.imp B) → HFThm extraAxiom H' A → HFThm extraAxiom (H ∪ H') B
  /-- Existential introduction rule (`Exists`):
  `H ⊢ A → B → i ∉ B.supp → (∀ C ∈ H, i ∉ C.supp) → H ⊢ (∃ i, A) → B`. -/
  | exists_intro {H : Set HFFormula} {A B : HFFormula} (i : HFName) :
      HFThm extraAxiom H (A.imp B) → i ∉ B.supp → (∀ C ∈ H, i ∉ C.supp) →
      HFThm extraAxiom H ((HFFormula.ex i A).imp B)

namespace HFThm

variable {extraAxiom : HFFormula}

private theorem of_finHFThm {Γ : Finset HFFormula} {A : HFFormula}
    (d : FinHFThm extraAxiom Γ A) : HFThm extraAxiom (↑Γ : Set HFFormula) A := by
  induction d with
  | hyp hA => exact .hyp (Finset.mem_coe.2 hA)
  | extra _ => exact .extra _
  | bool _ hA => exact .bool _ hA
  | eq _ hA => exact .eq _ hA
  | spec _ hA => exact .spec _ hA
  | hf _ hA => exact .hf _ hA
  | ind _ hA => exact .ind _ hA
  | mp _ _ ih₁ ih₂ =>
    rw [Finset.coe_union]
    exact .mp ih₁ ih₂
  | exists_intro i _ hiB hiΓ ih =>
    exact .exists_intro i ih hiB fun C hC ↦ hiΓ C (Finset.mem_coe.1 hC)

private theorem weaken_subset {S H : Set HFFormula} {A : HFFormula}
    (hsub : S ⊆ H) (hS : HFThm extraAxiom S A) : HFThm extraAxiom H A := by
  by_cases hH : H = ∅
  · subst hH
    rw [Set.subset_empty_iff.1 hsub] at hS
    exact hS
  · obtain ⟨C₀, hC₀⟩ := Set.nonempty_iff_ne_empty.2 hH
    have hK : HFThm extraAxiom ∅ (A.imp (C₀.imp A)) := .bool ∅ ⟨A, C₀, A, Or.inl rfl⟩
    have h1 : HFThm extraAxiom S (C₀.imp A) := by
      simpa only [Set.empty_union] using HFThm.mp hK hS
    have h2 : HFThm extraAxiom (S ∪ H) A := HFThm.mp h1 (.hyp hC₀)
    rwa [Set.union_eq_self_of_subset_left hsub] at h2

private theorem hfthm_iff_finHFThm {H : Set HFFormula} {A : HFFormula} :
    HFThm extraAxiom H A ↔
      ∃ Γ : Finset HFFormula, (↑Γ : Set HFFormula) ⊆ H ∧ FinHFThm extraAxiom Γ A := by
  refine ⟨fun h ↦ ?_, fun ⟨Γ, hΓ, d⟩ ↦ weaken_subset hΓ (of_finHFThm d)⟩
  induction h with
  | @hyp H₀ A₀ hA =>
    exact ⟨{A₀}, Finset.singleton_subset_set_iff.2 hA, .hyp (Finset.mem_singleton_self A₀)⟩
  | extra _ => exact ⟨∅, by simp, .extra ∅⟩
  | bool _ hA => exact ⟨∅, by simp, .bool ∅ hA⟩
  | eq _ hA => exact ⟨∅, by simp, .eq ∅ hA⟩
  | spec _ hA => exact ⟨∅, by simp, .spec ∅ hA⟩
  | hf _ hA => exact ⟨∅, by simp, .hf ∅ hA⟩
  | ind _ hA => exact ⟨∅, by simp, .ind ∅ hA⟩
  | mp _ _ ih₁ ih₂ =>
    obtain ⟨Γ₁, hΓ₁, d₁⟩ := ih₁
    obtain ⟨Γ₂, hΓ₂, d₂⟩ := ih₂
    refine ⟨Γ₁ ∪ Γ₂, ?_, .mp d₁ d₂⟩
    rw [Finset.coe_union]
    exact Set.union_subset (hΓ₁.trans Set.subset_union_left) (hΓ₂.trans Set.subset_union_right)
  | exists_intro i _ hiB hiH ih =>
    obtain ⟨Γ, hΓ, d⟩ := ih
    exact ⟨Γ, hΓ, .exists_intro i d hiB fun C hC ↦ hiH C (hΓ hC)⟩

/-- Weakening (monotonicity) of `HFThm` in the hypothesis set `H`. -/
theorem mono {H H' : Set HFFormula} {A : HFFormula} (hsub : H ⊆ H')
    (h : HFThm extraAxiom H A) : HFThm extraAxiom H' A :=
  weaken_subset hsub h

/-- Equivariance of `HFThm` under injective free-variable renamings. -/
theorem rename (ρ : HFName → HFName) (hρ : Function.Injective ρ)
    {H : Set HFFormula} {B : HFFormula} (h : HFThm extraAxiom H B) :
    HFThm (renameFormula ρ extraAxiom) (renameFormula ρ '' H) (renameFormula ρ B) := by
  induction h with
  | hyp hA => exact .hyp (Set.mem_image_of_mem _ hA)
  | extra _ => exact .extra _
  | bool _ hA =>
    obtain ⟨A, B, C, rfl | rfl | rfl | rfl | rfl | rfl⟩ := hA
    · simp only [renameFormula_imp]
      exact .bool _ ⟨_, _, renameFormula ρ C, Or.inl rfl⟩
    · simp only [renameFormula_imp]
      exact .bool _ ⟨_, _, _, Or.inr (Or.inl rfl)⟩
    · simp only [renameFormula_imp, renameFormula_neg]
      exact .bool _ ⟨_, _, renameFormula ρ C, Or.inr (Or.inr (Or.inl rfl))⟩
    · simp only [renameFormula_imp, renameFormula_disj]
      exact .bool _ ⟨_, _, renameFormula ρ C, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    · simp only [renameFormula_imp, renameFormula_disj]
      exact .bool _ ⟨_, _, renameFormula ρ C, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    · simp only [renameFormula_imp, renameFormula_disj]
      exact .bool _ ⟨_, _, _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
  | eq _ hA =>
    obtain ⟨x, y, z, rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ := hA
    · simp only [renameFormula_eq, renameTerm]
      exact .eq _ ⟨ρ x, ρ y, ρ z, Or.inl rfl⟩
    · simp only [renameFormula_imp, renameFormula_eq, renameTerm]
      exact .eq _ ⟨ρ x, ρ y, ρ z, Or.inr (Or.inl rfl)⟩
    · simp only [renameFormula_imp, renameFormula_eq, renameTerm]
      exact .eq _ ⟨ρ x, ρ y, ρ z, Or.inr (Or.inr (Or.inl rfl))⟩
    · simp only [renameFormula_imp, renameFormula_eq, renameTerm]
      exact .eq _ ⟨ρ x, ρ y, ρ z, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    · simp only [renameFormula_imp, renameFormula_eq, renameTerm]
      exact .eq _ ⟨ρ x, ρ y, ρ z, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    · simp only [renameFormula_imp, renameFormula_eq, renameFormula_mem, renameTerm]
      exact .eq _ ⟨ρ x, ρ y, ρ z, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
    · simp only [renameFormula_imp, renameFormula_eq, renameFormula_mem, renameTerm]
      exact .eq _ ⟨ρ x, ρ y, ρ z, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩
  | spec _ hA =>
    obtain ⟨A, i, t, rfl⟩ := hA
    rw [renameFormula_imp, renameFormula_subst ρ hρ, renameFormula_ex ρ hρ]
    exact .spec _ ⟨_, _, _, rfl⟩
  | hf _ hA =>
    rcases hA with rfl | rfl
    · rw [renameFormula_hf1Axiom ρ hρ]; exact .hf _ (Or.inl rfl)
    · rw [renameFormula_hf2Axiom ρ hρ]; exact .hf _ (Or.inr rfl)
  | ind _ hA =>
    obtain ⟨A, i, vx, vy, hvx, hvxi, hvy, hvyi, hvyx, rfl⟩ := hA
    simp only [renameFormula_imp, renameFormula_conj, renameFormula_subst ρ hρ,
      renameFormula_all ρ hρ, renameTerm]
    refine .ind _ ⟨renameFormula ρ A, ρ i, ρ vx, ρ vy, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · intro h; obtain ⟨u, hu, heq⟩ := Finset.mem_image.1 (renameFormula_supp_subset ρ A h)
      exact hvx (hρ heq ▸ hu)
    · exact fun h ↦ hvxi (hρ h)
    · intro h; obtain ⟨u, hu, heq⟩ := Finset.mem_image.1 (renameFormula_supp_subset ρ A h)
      exact hvy (hρ heq ▸ hu)
    · exact fun h ↦ hvyi (hρ h)
    · exact fun h ↦ hvyx (hρ h)
  | mp _ _ ih₁ ih₂ =>
    rw [renameFormula_imp] at ih₁
    rw [Set.image_union]; exact .mp ih₁ ih₂
  | exists_intro i _ hiB hiH ih =>
    rw [renameFormula_imp] at ih
    rw [renameFormula_imp, renameFormula_ex ρ hρ]
    refine .exists_intro (ρ i) ih ?_ ?_
    · intro h; obtain ⟨u, hu, heq⟩ := Finset.mem_image.1 (renameFormula_supp_subset ρ _ h)
      exact hiB (hρ heq ▸ hu)
    · rintro _ ⟨C, hC, rfl⟩ h
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.1 (renameFormula_supp_subset ρ C h)
      exact hiH C hC (hρ heq ▸ hu)

private theorem fin_mp' {Γ : Finset HFFormula} {A B : HFFormula}
    (hab : FinHFThm extraAxiom Γ (A.imp B)) (ha : FinHFThm extraAxiom Γ A) :
    FinHFThm extraAxiom Γ B := by
  have hm := FinHFThm.mp hab ha
  rwa [Finset.union_self] at hm

private theorem fin_axK (extraAxiom : HFFormula) (Γ : Finset HFFormula) (A B : HFFormula) :
    FinHFThm extraAxiom Γ (A.imp (B.imp A)) :=
  FinHFThm.bool Γ ⟨A, B, A, Or.inl rfl⟩

private theorem fin_axS (extraAxiom : HFFormula) (Γ : Finset HFFormula) (A B C : HFFormula) :
    FinHFThm extraAxiom Γ ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))) :=
  FinHFThm.bool Γ ⟨A, B, C, Or.inr (Or.inl rfl)⟩

private theorem fin_imp_self (extraAxiom : HFFormula) (Γ : Finset HFFormula) (A : HFFormula) :
    FinHFThm extraAxiom Γ (A.imp A) :=
  fin_mp' (fin_mp' (fin_axS extraAxiom Γ A (A.imp A) A)
    (fin_axK extraAxiom Γ A (A.imp A))) (fin_axK extraAxiom Γ A A)

private theorem fin_imp_of_right (A : HFFormula) {Γ : Finset HFFormula} {B : HFFormula}
    (hb : FinHFThm extraAxiom Γ B) : FinHFThm extraAxiom Γ (A.imp B) :=
  fin_mp' (fin_axK extraAxiom Γ B A) hb

private theorem fin_imp_trans {Γ : Finset HFFormula} {A B C : HFFormula}
    (hbc : FinHFThm extraAxiom Γ (B.imp C)) (hab : FinHFThm extraAxiom Γ (A.imp B)) :
    FinHFThm extraAxiom Γ (A.imp C) :=
  fin_mp' (fin_mp' (fin_axS extraAxiom Γ A B C) (fin_imp_of_right A hbc)) hab

private theorem fin_imp_swap (extraAxiom : HFFormula) (Γ : Finset HFFormula) (A B C : HFFormula) :
    FinHFThm extraAxiom Γ ((A.imp (B.imp C)).imp (B.imp (A.imp C))) := by
  let P := (A.imp B).imp (A.imp C)
  let Q := B.imp P
  let R := (B.imp (A.imp B)).imp (B.imp (A.imp C))
  have h1 : FinHFThm extraAxiom Γ ((A.imp (B.imp C)).imp P) := fin_axS extraAxiom Γ A B C
  have h2 : FinHFThm extraAxiom Γ (P.imp (B.imp (A.imp B))) :=
    fin_imp_of_right P (fin_axK extraAxiom Γ B A)
  have hQ : FinHFThm extraAxiom Γ (P.imp Q) := fin_axK extraAxiom Γ P B
  have hR : FinHFThm extraAxiom Γ (P.imp R) :=
    fin_imp_trans (fin_axS extraAxiom Γ B (A.imp B) (A.imp C)) hQ
  have h4 : FinHFThm extraAxiom Γ (P.imp (B.imp (A.imp C))) :=
    fin_mp' (fin_mp' (fin_axS extraAxiom Γ P (B.imp (A.imp B)) (B.imp (A.imp C))) hR) h2
  exact fin_imp_trans h4 h1

private theorem fin_mono {Γ Γ' : Finset HFFormula} {A : HFFormula} (hsub : Γ ⊆ Γ')
    (h : FinHFThm extraAxiom Γ A) : FinHFThm extraAxiom Γ' A := by
  classical
  by_cases hΓ' : Γ' = ∅
  · subst hΓ'
    rw [Finset.subset_empty.1 hsub] at h
    exact h
  · obtain ⟨C₀, hC₀⟩ := Finset.nonempty_iff_ne_empty.2 hΓ'
    have hK : FinHFThm extraAxiom ∅ (A.imp (C₀.imp A)) := .bool ∅ ⟨A, C₀, A, Or.inl rfl⟩
    have h1 : FinHFThm extraAxiom Γ (C₀.imp A) := by
      simpa only [Finset.empty_union] using FinHFThm.mp hK h
    have h2 : FinHFThm extraAxiom (Γ ∪ Γ') A := .mp h1 (.hyp hC₀)
    rwa [Finset.union_eq_right.2 hsub] at h2

/-- Same-context Modus Ponens in `HFThm`. -/
theorem mp' {H : Set HFFormula} {A B : HFFormula}
    (hab : HFThm extraAxiom H (A.imp B)) (ha : HFThm extraAxiom H A) : HFThm extraAxiom H B := by
  have hm := HFThm.mp hab ha
  rwa [Set.union_self] at hm

/-- Propositional axiom `K`: `H ⊢ A → (B → A)`. -/
theorem axK (extraAxiom : HFFormula) (H : Set HFFormula) (A B : HFFormula) :
    HFThm extraAxiom H (A.imp (B.imp A)) :=
  HFThm.bool H ⟨A, B, A, Or.inl rfl⟩

/-- Propositional axiom `S`: `H ⊢ (A → (B → C)) → ((A → B) → (A → C))`. -/
theorem axS (extraAxiom : HFFormula) (H : Set HFFormula) (A B C : HFFormula) :
    HFThm extraAxiom H ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))) :=
  HFThm.bool H ⟨A, B, C, Or.inr (Or.inl rfl)⟩

/-- Contraposition axiom: `H ⊢ (¬B → ¬A) → (A → B)`. -/
theorem axContra (extraAxiom : HFFormula) (H : Set HFFormula) (A B : HFFormula) :
    HFThm extraAxiom H ((B.neg.imp A.neg).imp (A.imp B)) :=
  HFThm.bool H ⟨A, B, A, Or.inr (Or.inr (Or.inl rfl))⟩

/-- Identity implication `H ⊢ A → A`. -/
theorem imp_self (extraAxiom : HFFormula) (H : Set HFFormula) (A : HFFormula) :
    HFThm extraAxiom H (A.imp A) :=
  ((axS extraAxiom H A (A.imp A) A).mp' (axK extraAxiom H A (A.imp A))).mp' (axK extraAxiom H A A)

/-- Prefixing with a hypothesis: `H ⊢ B → (A → B)`. -/
theorem imp_of_right (A : HFFormula) {H : Set HFFormula} {B : HFFormula}
    (hb : HFThm extraAxiom H B) : HFThm extraAxiom H (A.imp B) :=
  (axK extraAxiom H B A).mp' hb

/-- Implication transitivity: `H ⊢ B → C → H ⊢ A → B → H ⊢ A → C`. -/
theorem imp_trans_rule {H : Set HFFormula} {A B C : HFFormula}
    (hbc : HFThm extraAxiom H (B.imp C)) (hab : HFThm extraAxiom H (A.imp B)) :
    HFThm extraAxiom H (A.imp C) :=
  ((axS extraAxiom H A B C).mp' (imp_of_right A hbc)).mp' hab

/-- Antecedent permutation: `H ⊢ (A → (B → C)) → (B → (A → C))`. -/
theorem imp_swap_rule (extraAxiom : HFFormula) (H : Set HFFormula) (A B C : HFFormula) :
    HFThm extraAxiom H ((A.imp (B.imp C)).imp (B.imp (A.imp C))) := by
  let P := (A.imp B).imp (A.imp C)
  let Q := B.imp P
  let R := (B.imp (A.imp B)).imp (B.imp (A.imp C))
  have h1 : HFThm extraAxiom H ((A.imp (B.imp C)).imp P) := axS extraAxiom H A B C
  have h2 : HFThm extraAxiom H (P.imp (B.imp (A.imp B))) :=
    imp_of_right P (axK extraAxiom H B A)
  have hQ : HFThm extraAxiom H (P.imp Q) := axK extraAxiom H P B
  have hR : HFThm extraAxiom H (P.imp R) :=
    imp_trans_rule (axS extraAxiom H B (A.imp B) (A.imp C)) hQ
  have h4 : HFThm extraAxiom H (P.imp (B.imp (A.imp C))) :=
    ((axS extraAxiom H P (B.imp (A.imp B)) (B.imp (A.imp C))).mp' hR).mp' h2
  exact imp_trans_rule h4 h1

private theorem fin_deduction_diff (A : HFFormula) {Γ : Finset HFFormula} {B : HFFormula}
    (h : FinHFThm extraAxiom Γ B) : FinHFThm extraAxiom (Γ \ {A}) (A.imp B) := by
  classical
  induction h with
  | @hyp Γ₀ B₀ hB =>
    by_cases hBA : B₀ = A
    · subst hBA; exact fin_imp_self extraAxiom _ B₀
    · exact fin_imp_of_right A (.hyp (Finset.mem_sdiff.2 ⟨hB, by simp [hBA]⟩))
  | extra _ => exact fin_imp_of_right A (.extra _)
  | bool _ hB => exact fin_imp_of_right A (.bool _ hB)
  | eq _ hB => exact fin_imp_of_right A (.eq _ hB)
  | spec _ hB => exact fin_imp_of_right A (.spec _ hB)
  | hf _ hB => exact fin_imp_of_right A (.hf _ hB)
  | ind _ hB => exact fin_imp_of_right A (.ind _ hB)
  | @mp Γ₁ Γ₂ C D _ _ ih₁ ih₂ =>
    rw [Finset.union_sdiff_distrib]
    exact fin_mp' (fin_mp' (fin_axS extraAxiom _ A C D)
      (fin_mono Finset.subset_union_left ih₁))
      (fin_mono Finset.subset_union_right ih₂)
  | @exists_intro Γ₀ C D i hCD hiD hiΓ₀ ih =>
    by_cases hA : A ∈ Γ₀
    · have hiA : i ∉ A.supp := hiΓ₀ A hA
      have hiAD : i ∉ (A.imp D).supp := by
        simp only [HFFormula.imp_def, HFFormula.supp_disj, HFFormula.supp_neg,
          Finset.mem_union, not_or]
        exact ⟨hiA, hiD⟩
      have h1 : FinHFThm extraAxiom (Γ₀ \ {A}) (C.imp (A.imp D)) :=
        fin_mp' (fin_imp_swap extraAxiom (Γ₀ \ {A}) A C D) ih
      have h2 : FinHFThm extraAxiom (Γ₀ \ {A}) ((HFFormula.ex i C).imp (A.imp D)) :=
        .exists_intro i h1 hiAD fun E hE ↦ hiΓ₀ E (Finset.mem_sdiff.1 hE).1
      exact fin_mp' (fin_imp_swap extraAxiom (Γ₀ \ {A}) (HFFormula.ex i C) A D) h2
    · have heq : Γ₀ \ {A} = Γ₀ :=
        Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.2 hA)
      rw [heq]
      exact fin_imp_of_right A (.exists_intro i hCD hiD hiΓ₀)

/-- The Deduction Theorem for Paulson's `HFThm` calculus: `insert A H ⊢ B → H ⊢ A → B`. -/
theorem deduction {H : Set HFFormula} {A B : HFFormula}
    (h : HFThm extraAxiom (insert A H) B) : HFThm extraAxiom H (A.imp B) := by
  classical
  obtain ⟨Γ, hΓ, d⟩ := hfthm_iff_finHFThm.1 h
  refine hfthm_iff_finHFThm.2 ⟨Γ \ {A}, ?_, fin_deduction_diff A d⟩
  intro x hx
  simp only [Finset.coe_sdiff, Finset.coe_singleton, Set.mem_sdiff, Set.mem_singleton_iff] at hx
  exact (Set.mem_insert_iff.1 (hΓ hx.1)).resolve_left hx.2

/-- Converse of the Deduction Theorem: `H ⊢ A → B → insert A H ⊢ B`. -/
theorem undeduction {H : Set HFFormula} {A B : HFFormula}
    (h : HFThm extraAxiom H (A.imp B)) : HFThm extraAxiom (insert A H) B :=
  (h.mono (Set.subset_insert A H)).mp' (HFThm.hyp (Set.mem_insert A H))

/-- Equivalence form of the Deduction Theorem: `insert A H ⊢ B ↔ H ⊢ A → B`. -/
theorem deduction_iff {H : Set HFFormula} {A B : HFFormula} :
    HFThm extraAxiom (insert A H) B ↔ HFThm extraAxiom H (A.imp B) :=
  ⟨deduction, undeduction⟩

/-- Finiteness (compactness) of derivations in `HFThm`. -/
theorem exists_finset_subset {H : Set HFFormula} {A : HFFormula}
    (h : HFThm extraAxiom H A) : ∃ Γ : Finset HFFormula, (↑Γ : Set HFFormula) ⊆ H ∧
      HFThm extraAxiom (↑Γ : Set HFFormula) A := by
  obtain ⟨Γ, hΓ, d⟩ := hfthm_iff_finHFThm.1 h
  exact ⟨Γ, hΓ, of_finHFThm d⟩

/-! ### Part III: Propositional, Equality, and Quantifier Derived Rules -/

/-- Truth formula `0 = 0` is provable: `H ⊢ ⊤`. -/
theorem tru_intro (extraAxiom : HFFormula) (H : Set HFFormula) :
    HFThm extraAxiom H HFFormula.tru := by
  rw [HFFormula.tru_def]
  let vx := HFName.ofNat 0
  let T₀ : HFFormula := HFFormula.eq (.var vx) (.var vx)
  let B : HFFormula := HFFormula.eq .zero .zero
  have h0 : HFThm extraAxiom ∅ T₀ := HFThm.eq ∅ ⟨vx, vx, vx, Or.inl rfl⟩
  have contra0 : ∀ {Γ : Set HFFormula} {E G : HFFormula},
      HFThm extraAxiom Γ E.neg → HFThm extraAxiom Γ E → HFThm extraAxiom Γ G := fun hnE hE ↦
    ((axContra extraAxiom _ _ _).mp' (imp_of_right _ hnE)).mp' hE
  have h1 : HFThm extraAxiom ∅ (T₀.neg.imp B) :=
    deduction (contra0 (G := B) (HFThm.hyp (Set.mem_insert T₀.neg ∅))
      (h0.mono (Set.empty_subset _)))
  have h2 : HFThm extraAxiom ∅ ((HFFormula.ex vx T₀.neg).imp B) :=
    HFThm.exists_intro vx h1 (by simp [B]) (fun C hC ↦ False.elim (Set.notMem_empty C hC))
  have hspec : HFThm extraAxiom (insert B.neg ∅)
      ((T₀.neg.subst vx .zero).imp (HFFormula.ex vx T₀.neg)) :=
    HFThm.spec _ ⟨T₀.neg, vx, .zero, rfl⟩
  have hsub0 : T₀.neg.subst vx .zero = B.neg := by simp [T₀, B]
  rw [hsub0] at hspec
  have hex : HFThm extraAxiom (insert B.neg ∅) (HFFormula.ex vx T₀.neg) :=
    hspec.mp' (HFThm.hyp (Set.mem_insert B.neg ∅))
  have hB_in : HFThm extraAxiom (insert B.neg ∅) B :=
    (h2.mono (Set.empty_subset _)).mp' hex
  have hnb_nt : HFThm extraAxiom ∅ (B.neg.imp T₀.neg) :=
    deduction (contra0 (G := T₀.neg) (HFThm.hyp (Set.mem_insert B.neg ∅)) hB_in)
  have heq0 : HFThm extraAxiom ∅ B :=
    ((axContra extraAxiom ∅ T₀ B).mp' hnb_nt).mp' h0
  exact heq0.mono (Set.empty_subset H)

/-- Negation elimination: `H ⊢ ¬A → H ⊢ A → H ⊢ ⊥`. -/
theorem neg_elim {H : Set HFFormula} {A : HFFormula}
    (hna : HFThm extraAxiom H A.neg) (ha : HFThm extraAxiom H A) : HFThm extraAxiom H .fls :=
  ((axContra extraAxiom H A HFFormula.fls).mp' (imp_of_right HFFormula.fls.neg hna)).mp' ha

/-- Ex falso quodlibet: `H ⊢ ⊥ → A`. -/
theorem efq (extraAxiom : HFFormula) (H : Set HFFormula) (A : HFFormula) :
    HFThm extraAxiom H (HFFormula.fls.imp A) := by
  rw [HFFormula.fls_def]
  have h1 : HFThm extraAxiom (insert HFFormula.tru.neg H) (A.neg.imp HFFormula.tru.neg) :=
    imp_of_right A.neg (HFThm.hyp (Set.mem_insert HFFormula.tru.neg H))
  exact deduction (((axContra extraAxiom _ HFFormula.tru A).mp' h1).mp' (tru_intro extraAxiom _))

/-- Double negation elimination: `H ⊢ ¬¬A → A`. -/
theorem dne (extraAxiom : HFFormula) (H : Set HFFormula) (A : HFFormula) :
    HFThm extraAxiom H (A.neg.neg.imp A) := by
  have h1 : HFThm extraAxiom (insert A.neg.neg H) (A.neg.neg.neg.neg.imp A.neg.neg) :=
    imp_of_right A.neg.neg.neg.neg (HFThm.hyp (Set.mem_insert A.neg.neg H))
  have h2 : HFThm extraAxiom (insert A.neg.neg H) (A.neg.imp A.neg.neg.neg) :=
    (axContra extraAxiom _ A.neg A.neg.neg.neg).mp' h1
  have h3 : HFThm extraAxiom (insert A.neg.neg H) (A.neg.neg.imp A) :=
    (axContra extraAxiom _ A.neg.neg A).mp' h2
  exact deduction (h3.mp' (HFThm.hyp (Set.mem_insert A.neg.neg H)))

/-- Negation introduction: `insert A H ⊢ ⊥ → H ⊢ ¬A`. -/
theorem neg_intro {H : Set HFFormula} {A : HFFormula}
    (h : HFThm extraAxiom (insert A H) .fls) : HFThm extraAxiom H A.neg := by
  have h1 : HFThm extraAxiom H (A.neg.neg.imp HFFormula.fls) :=
    imp_trans_rule (deduction h) (dne extraAxiom H A)
  rw [HFFormula.fls_def] at h1
  exact ((axContra extraAxiom H HFFormula.tru A.neg).mp' h1).mp' (tru_intro extraAxiom H)

/-- Double negation introduction: `H ⊢ A → ¬¬A`. -/
theorem dni (extraAxiom : HFFormula) (H : Set HFFormula) (A : HFFormula) :
    HFThm extraAxiom H (A.imp A.neg.neg) :=
  deduction (neg_intro (neg_elim (HFThm.hyp (Set.mem_insert _ _))
    (HFThm.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))

/-- Proof by contradiction: `insert A.neg H ⊢ ⊥ → H ⊢ A`. -/
theorem by_contra {H : Set HFFormula} {A : HFFormula}
    (h : HFThm extraAxiom (insert A.neg H) .fls) : HFThm extraAxiom H A :=
  (dne extraAxiom H A).mp' (neg_intro h)

/-- Left disjunction introduction: `H ⊢ A → H ⊢ A ∨ B`. -/
theorem disj_inl {H : Set HFFormula} {A B : HFFormula}
    (ha : HFThm extraAxiom H A) : HFThm extraAxiom H (A.disj B) :=
  (HFThm.bool H ⟨A, B, A, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩).mp' ha

/-- Right disjunction introduction: `H ⊢ B → H ⊢ A ∨ B`. -/
theorem disj_inr {H : Set HFFormula} {A B : HFFormula}
    (hb : HFThm extraAxiom H B) : HFThm extraAxiom H (A.disj B) :=
  (HFThm.bool H ⟨A, B, A, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩).mp' hb

/-- Disjunction elimination: `H ⊢ A ∨ B → H ⊢ A → C → H ⊢ B → C → H ⊢ C`. -/
theorem disj_elim {H : Set HFFormula} {A B C : HFFormula}
    (hab : HFThm extraAxiom H (A.disj B)) (hac : HFThm extraAxiom H (A.imp C))
    (hbc : HFThm extraAxiom H (B.imp C)) : HFThm extraAxiom H C :=
  (((HFThm.bool H ⟨A, B, C, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩).mp'
    hac).mp' hbc).mp' hab

/-- Conjunction introduction: `H ⊢ A → H ⊢ B → H ⊢ A ∧ B`. -/
theorem conj_intro {H : Set HFFormula} {A B : HFFormula}
    (ha : HFThm extraAxiom H A) (hb : HFThm extraAxiom H B) : HFThm extraAxiom H (A.conj B) := by
  rw [HFFormula.conj_def]
  refine neg_intro ?_
  have hdisj : HFThm extraAxiom (insert (A.neg.disj B.neg) H) (A.neg.disj B.neg) :=
    HFThm.hyp (Set.mem_insert _ _)
  have hac : HFThm extraAxiom (insert (A.neg.disj B.neg) H) (A.neg.imp HFFormula.fls) :=
    deduction (neg_elim (HFThm.hyp (Set.mem_insert _ _))
      ((ha.mono (Set.subset_insert _ _)).mono (Set.subset_insert _ _)))
  have hbc : HFThm extraAxiom (insert (A.neg.disj B.neg) H) (B.neg.imp HFFormula.fls) :=
    deduction (neg_elim (HFThm.hyp (Set.mem_insert _ _))
      ((hb.mono (Set.subset_insert _ _)).mono (Set.subset_insert _ _)))
  exact disj_elim hdisj hac hbc

/-- Left conjunction projection: `H ⊢ A ∧ B → H ⊢ A`. -/
theorem conj_left {H : Set HFFormula} {A B : HFFormula}
    (hab : HFThm extraAxiom H (A.conj B)) : HFThm extraAxiom H A := by
  rw [HFFormula.conj_def] at hab
  refine by_contra ?_
  exact neg_elim (hab.mono (Set.subset_insert _ _))
    (disj_inl (HFThm.hyp (Set.mem_insert _ _)))

/-- Right conjunction projection: `H ⊢ A ∧ B → H ⊢ B`. -/
theorem conj_right {H : Set HFFormula} {A B : HFFormula}
    (hab : HFThm extraAxiom H (A.conj B)) : HFThm extraAxiom H B := by
  rw [HFFormula.conj_def] at hab
  refine by_contra ?_
  exact neg_elim (hab.mono (Set.subset_insert _ _))
    (disj_inr (HFThm.hyp (Set.mem_insert _ _)))

/-- Biconditional introduction: `H ⊢ A → B → H ⊢ B → A → H ⊢ A ↔ B`. -/
theorem iff_intro {H : Set HFFormula} {A B : HFFormula}
    (hab : HFThm extraAxiom H (A.imp B)) (hba : HFThm extraAxiom H (B.imp A)) :
    HFThm extraAxiom H (A.iff B) := by
  rw [HFFormula.iff_def]; exact conj_intro hab hba

/-- Forward direction of biconditional: `H ⊢ A ↔ B → H ⊢ A → B`. -/
theorem iff_mp {H : Set HFFormula} {A B : HFFormula}
    (hab : HFThm extraAxiom H (A.iff B)) : HFThm extraAxiom H (A.imp B) := by
  rw [HFFormula.iff_def] at hab; exact conj_left hab

/-- Backward direction of biconditional: `H ⊢ A ↔ B → H ⊢ B → A`. -/
theorem iff_mpr {H : Set HFFormula} {A B : HFFormula}
    (hab : HFThm extraAxiom H (A.iff B)) : HFThm extraAxiom H (B.imp A) := by
  rw [HFFormula.iff_def] at hab; exact conj_right hab

/-- Universal generalization: `H ⊢ A → (∀ C ∈ H, i ∉ C.supp) → H ⊢ ∀ i, A`. -/
theorem all_intro {H : Set HFFormula} {A : HFFormula} (i : HFName)
    (h : HFThm extraAxiom H A) (hiH : ∀ C ∈ H, i ∉ C.supp) :
    HFThm extraAxiom H (.all i A) := by
  rw [HFFormula.all_def]
  refine neg_intro ?_
  have h1 : HFThm extraAxiom (insert (HFFormula.ex i A.neg) H)
      ((HFFormula.ex i A.neg).imp .fls) := by
    refine HFThm.exists_intro i ?_ (by simp) ?_
    · refine deduction ?_
      exact neg_elim (HFThm.hyp (Set.mem_insert _ _))
        ((h.mono (Set.subset_insert _ _)).mono (Set.subset_insert _ _))
    · intro C hC
      rcases Set.mem_insert_iff.1 hC with rfl | hCH
      · simp
      · exact hiH C hCH
  exact h1.mp' (HFThm.hyp (Set.mem_insert _ _))

/-- Universal instantiation: `H ⊢ ∀ i, A → H ⊢ A[i := t]`. -/
theorem all_elim {H : Set HFFormula} {A : HFFormula} {i : HFName}
    (h : HFThm extraAxiom H (.all i A)) (t : HFTerm) :
    HFThm extraAxiom H (A.subst i t) := by
  rw [HFFormula.all_def] at h
  refine by_contra ?_
  have hspec : HFThm extraAxiom (insert (A.subst i t).neg H)
      ((A.neg.subst i t).imp (HFFormula.ex i A.neg)) :=
    HFThm.spec _ ⟨A.neg, i, t, rfl⟩
  rw [HFFormula.subst_neg] at hspec
  exact neg_elim (h.mono (Set.subset_insert _ _))
    (hspec.mp' (HFThm.hyp (Set.mem_insert _ _)))

/-- First-order substitution rule (`logic-paper.tex` line 601):
if `H ⊢ φ` and `i` is not free in `H`, then `H ⊢ φ[i := t]`. -/
theorem subst {H : Set HFFormula} {φ : HFFormula} (i : HFName) (t : HFTerm)
    (h : HFThm extraAxiom H φ) (hiH : ∀ C ∈ H, i ∉ C.supp) :
    HFThm extraAxiom H (φ.subst i t) :=
  all_elim (all_intro i h hiH) t

/-- Reflexivity of equality for arbitrary terms: `H ⊢ t = t`. -/
theorem eq_refl (extraAxiom : HFFormula) (H : Set HFFormula) (t : HFTerm) :
    HFThm extraAxiom H (.eq t t) := by
  let vx := HFName.ofNat 0
  have h0 : HFThm extraAxiom ∅ (HFFormula.eq (.var vx) (.var vx)) :=
    HFThm.eq ∅ ⟨vx, vx, vx, Or.inl rfl⟩
  have h1 := subst vx t h0 (fun _ h ↦ False.elim (Set.notMem_empty _ h))
  simp only [HFFormula.subst_eq, HFTerm.subst_var_self] at h1
  exact h1.mono (Set.empty_subset H)

/-- Symmetry of equality for arbitrary terms: `H ⊢ t₁ = t₂ → H ⊢ t₂ = t₁`. -/
theorem eq_symm {H : Set HFFormula} {t₁ t₂ : HFTerm}
    (h : HFThm extraAxiom H (.eq t₁ t₂)) : HFThm extraAxiom H (.eq t₂ t₁) := by
  let vx := HFName.freshN t₁.supp 1; let vy := HFName.freshN t₁.supp 2
  have hvy : vy ∉ t₁.supp := HFName.freshN_notMem t₁.supp 2
  have h0 : HFThm extraAxiom ∅
      ((HFFormula.eq (.var vx) (.var vy)).imp (HFFormula.eq (.var vy) (.var vx))) :=
    .eq ∅ ⟨vx, vy, vx, Or.inr (Or.inl rfl)⟩
  have h1 := subst vx t₁ h0 (fun _ h ↦ False.elim (Set.notMem_empty _ h))
  simp only [HFFormula.subst_imp, HFFormula.subst_eq, HFTerm.subst_var_self,
    HFTerm.subst_var_of_ne (by simp [vy, vx] : vy ≠ vx)] at h1
  have h2 := subst vy t₂ h1 (fun _ h ↦ False.elim (Set.notMem_empty _ h))
  simp only [HFFormula.subst_imp, HFFormula.subst_eq, HFTerm.subst_var_self,
    HFTerm.subst_eq_self_of_notMem_supp hvy t₂] at h2
  exact (h2.mono (Set.empty_subset H)).mp' h

private theorem subst3_fresh (extraAxiom : HFFormula)
    {F : HFName → HFName → HFName → HFFormula}
    (h0 : ∀ x y z : HFName, HFThm extraAxiom ∅ (F x y z)) (a b c : HFTerm) :
    let s := a.supp ∪ b.supp
    HFThm extraAxiom ∅
      ((((F (HFName.freshN s 1) (HFName.freshN s 2) (HFName.freshN s 3)).subst
          (HFName.freshN s 1) a).subst (HFName.freshN s 2) b).subst (HFName.freshN s 3) c) := by
  dsimp only
  let s := a.supp ∪ b.supp
  have h1 := subst (HFName.freshN s 1) a
    (h0 (HFName.freshN s 1) (HFName.freshN s 2) (HFName.freshN s 3))
    (fun _ h ↦ False.elim (Set.notMem_empty _ h))
  have h2 := subst (HFName.freshN s 2) b h1 (fun _ h ↦ False.elim (Set.notMem_empty _ h))
  exact subst (HFName.freshN s 3) c h2 (fun _ h ↦ False.elim (Set.notMem_empty _ h))

private lemma freshN_notMem_left (a b : HFTerm) (n : ℕ) :
    HFName.freshN (a.supp ∪ b.supp) n ∉ a.supp :=
  fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_left _ h)

private lemma freshN_notMem_right (a b : HFTerm) (n : ℕ) :
    HFName.freshN (a.supp ∪ b.supp) n ∉ b.supp :=
  fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_right _ h)

private lemma freshN_ne (s : Finset HFName) {m n : ℕ} (h : m ≠ n) :
    HFName.freshN s m ≠ HFName.freshN s n := by simp [h]

/-- Transitivity of equality for arbitrary terms: `H ⊢ t₁ = t₂ → H ⊢ t₂ = t₃ → H ⊢ t₁ = t₃`. -/
theorem eq_trans {H : Set HFFormula} {t₁ t₂ t₃ : HFTerm}
    (h₁₂ : HFThm extraAxiom H (.eq t₁ t₂)) (h₂₃ : HFThm extraAxiom H (.eq t₂ t₃)) :
    HFThm extraAxiom H (.eq t₁ t₃) := by
  have h3 := subst3_fresh extraAxiom
    (fun x y z ↦ .eq ∅ ⟨x, y, z, Or.inr (Or.inr (Or.inl rfl))⟩) t₁ t₂ t₃
  dsimp only at h3
  simp only [HFFormula.subst_imp, HFFormula.subst_eq, HFTerm.subst_var_self,
    HFTerm.subst_var_of_ne (freshN_ne _ (by decide : 2 ≠ 1)),
    HFTerm.subst_var_of_ne (freshN_ne _ (by decide : 3 ≠ 1)),
    HFTerm.subst_var_of_ne (freshN_ne _ (by decide : 3 ≠ 2)),
    HFTerm.subst_eq_self_of_notMem_supp (freshN_notMem_left t₁ t₂ 2) t₂,
    HFTerm.subst_eq_self_of_notMem_supp (freshN_notMem_left t₁ t₂ 3) t₃,
    HFTerm.subst_eq_self_of_notMem_supp (freshN_notMem_right t₁ t₂ 3) t₃] at h3
  exact ((h3.mono (Set.empty_subset H)).mp' h₁₂).mp' h₂₃

/-- Congruence of `◁` in both arguments: `H ⊢ t₁ = t₂ → H ⊢ u₁ = u₂ → H ⊢ t₁ ◁ u₁ = t₂ ◁ u₂`. -/
theorem eq_eats_congr {H : Set HFFormula} {t₁ t₂ u₁ u₂ : HFTerm}
    (ht : HFThm extraAxiom H (.eq t₁ t₂)) (hu : HFThm extraAxiom H (.eq u₁ u₂)) :
    HFThm extraAxiom H (.eq (t₁.eats u₁) (t₂.eats u₂)) := by
  have hl3 := subst3_fresh extraAxiom
    (fun x y z ↦ .eq ∅ ⟨x, y, z, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩) t₁ t₂ u₁
  have hr3 := subst3_fresh extraAxiom
    (fun x y z ↦ .eq ∅ ⟨x, y, z, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩) u₁ u₂ t₂
  dsimp only at hl3 hr3
  simp only [HFFormula.subst_imp, HFFormula.subst_eq, HFTerm.subst_eats, HFTerm.subst_var_self,
    HFTerm.subst_var_of_ne (freshN_ne _ (by decide : 2 ≠ 1)),
    HFTerm.subst_var_of_ne (freshN_ne _ (by decide : 3 ≠ 1)),
    HFTerm.subst_var_of_ne (freshN_ne _ (by decide : 3 ≠ 2)),
    HFTerm.subst_eq_self_of_notMem_supp (freshN_notMem_left t₁ t₂ 2) t₂,
    HFTerm.subst_eq_self_of_notMem_supp (freshN_notMem_left t₁ t₂ 3) u₁,
    HFTerm.subst_eq_self_of_notMem_supp (freshN_notMem_right t₁ t₂ 3) u₁] at hl3
  simp only [HFFormula.subst_imp, HFFormula.subst_eq, HFTerm.subst_eats, HFTerm.subst_var_self,
    HFTerm.subst_var_of_ne (freshN_ne _ (by decide : 2 ≠ 1)),
    HFTerm.subst_var_of_ne (freshN_ne _ (by decide : 3 ≠ 1)),
    HFTerm.subst_var_of_ne (freshN_ne _ (by decide : 3 ≠ 2)),
    HFTerm.subst_eq_self_of_notMem_supp (freshN_notMem_left u₁ u₂ 2) u₂,
    HFTerm.subst_eq_self_of_notMem_supp (freshN_notMem_left u₁ u₂ 3) t₂,
    HFTerm.subst_eq_self_of_notMem_supp (freshN_notMem_right u₁ u₂ 3) t₂] at hr3
  exact eq_trans ((hl3.mono (Set.empty_subset H)).mp' ht) ((hr3.mono (Set.empty_subset H)).mp' hu)

/-- Congruence of `∈` in both arguments: `H ⊢ t₁ = t₂ → H ⊢ u₁ = u₂ → H ⊢ t₁ ∈ u₁ → H ⊢ t₂ ∈ u₂`. -/
theorem eq_mem_congr {H : Set HFFormula} {t₁ t₂ u₁ u₂ : HFTerm}
    (ht : HFThm extraAxiom H (.eq t₁ t₂)) (hu : HFThm extraAxiom H (.eq u₁ u₂))
    (hmem : HFThm extraAxiom H (.mem t₁ u₁)) : HFThm extraAxiom H (.mem t₂ u₂) := by
  have hl3 := subst3_fresh extraAxiom
    (fun x y z ↦ .eq ∅ ⟨x, y, z, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩) t₁ t₂ u₁
  have hr3 := subst3_fresh extraAxiom
    (fun x y z ↦ .eq ∅ ⟨x, y, z, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩) u₁ u₂ t₂
  dsimp only at hl3 hr3
  simp only [HFFormula.subst_imp, HFFormula.subst_eq, HFFormula.subst_mem, HFTerm.subst_var_self,
    HFTerm.subst_var_of_ne (freshN_ne _ (by decide : 2 ≠ 1)),
    HFTerm.subst_var_of_ne (freshN_ne _ (by decide : 3 ≠ 1)),
    HFTerm.subst_var_of_ne (freshN_ne _ (by decide : 3 ≠ 2)),
    HFTerm.subst_eq_self_of_notMem_supp (freshN_notMem_left t₁ t₂ 2) t₂,
    HFTerm.subst_eq_self_of_notMem_supp (freshN_notMem_left t₁ t₂ 3) u₁,
    HFTerm.subst_eq_self_of_notMem_supp (freshN_notMem_right t₁ t₂ 3) u₁] at hl3
  simp only [HFFormula.subst_imp, HFFormula.subst_eq, HFFormula.subst_mem, HFTerm.subst_var_self,
    HFTerm.subst_var_of_ne (freshN_ne _ (by decide : 2 ≠ 1)),
    HFTerm.subst_var_of_ne (freshN_ne _ (by decide : 3 ≠ 1)),
    HFTerm.subst_var_of_ne (freshN_ne _ (by decide : 3 ≠ 2)),
    HFTerm.subst_eq_self_of_notMem_supp (freshN_notMem_left u₁ u₂ 2) u₂,
    HFTerm.subst_eq_self_of_notMem_supp (freshN_notMem_left u₁ u₂ 3) t₂,
    HFTerm.subst_eq_self_of_notMem_supp (freshN_notMem_right u₁ u₂ 3) t₂] at hr3
  exact ((hr3.mono (Set.empty_subset H)).mp' hu).mp'
    (((hl3.mono (Set.empty_subset H)).mp' ht).mp' hmem)

/-- Any pure-HF theorem proved with trivial extra axiom `.tru` holds for arbitrary `extraAxiom`. -/
theorem of_tru {H : Set HFFormula} {A : HFFormula} (h : HFThm .tru H A) :
    HFThm extraAxiom H A := by
  induction h with
  | hyp hA => exact .hyp hA
  | extra H₀ => exact tru_intro extraAxiom H₀
  | bool H₀ hA => exact .bool H₀ hA
  | eq H₀ hA => exact .eq H₀ hA
  | spec H₀ hA => exact .spec H₀ hA
  | hf H₀ hA => exact .hf H₀ hA
  | ind H₀ hA => exact .ind H₀ hA
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | exists_intro i _ hiB hiH ih => exact .exists_intro i ih hiB hiH

private def compUpdates : List (HFName × HFName) → HFName → HFName
  | [] => id
  | (i, j) :: ps => compUpdates ps ∘ Function.update id i j

private lemma compUpdates_map_apply {m : List HFName} (hm : m.Nodup)
    (τ σ : HFName → HFName) (hτ : Function.Injective τ)
    (hdisj : ∀ x ∈ m, ∀ y ∈ m, σ x ≠ τ y) {u : HFName} (hu : u ∈ m) :
    compUpdates (m.map fun v ↦ (τ v, σ v)) (τ u) = σ u := by
  induction m with
  | nil => exact False.elim (List.not_mem_nil hu)
  | cons a m ihm =>
    obtain ⟨ha, hm'⟩ := List.nodup_cons.1 hm
    rcases List.mem_cons.1 hu with rfl | hum
    · simp only [List.map_cons, compUpdates, Function.comp_apply, Function.update_self]
      have hfix : ∀ (ps : List (HFName × HFName)) (w : HFName),
          (∀ p ∈ ps, w ≠ p.1) → compUpdates ps w = w := fun ps w hw ↦ by
        induction ps with
        | nil => rfl
        | cons p ps ihp =>
          simp [compUpdates, Function.update_of_ne (hw p List.mem_cons_self),
            ihp fun q hq ↦ hw q (List.mem_cons_of_mem _ hq)]
      refine hfix _ (σ u) fun p hp ↦ ?_
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
      exact hdisj u List.mem_cons_self v (List.mem_cons_of_mem _ hv)
    · have hne : τ u ≠ τ a := fun h ↦ ha (hτ h ▸ hum)
      simp only [List.map_cons, compUpdates, Function.comp_apply, Function.update_of_ne hne, id]
      exact ihm hm' (fun x hx y hy ↦ hdisj x (List.mem_cons_of_mem _ hx)
        y (List.mem_cons_of_mem _ hy)) hum

/-- Provability from `∅` is closed under arbitrary free-variable renamings `ρ` (preserving
`extraAxiom`). -/
theorem empty_rename (ρ : HFName → HFName) {A : HFFormula}
    (h : HFThm extraAxiom ∅ A) : HFThm extraAxiom ∅ (renameFormula ρ A) := by
  have hcomp : ∀ (ps : List (HFName × HFName)) (B : HFFormula),
      HFThm extraAxiom ∅ B → HFThm extraAxiom ∅ (renameFormula (compUpdates ps) B) := by
    intro ps; induction ps with
    | nil =>
      intro B hB; rwa [compUpdates, renameFormula_eq_self_of_fixed (ρ := id) fun _ _ ↦ rfl]
    | cons p ps ih =>
      intro B hB
      have h1 := subst p.1 (.var p.2) hB fun _ hC ↦ False.elim (Set.notMem_empty _ hC)
      rw [subst_var_eq_renameFormula] at h1
      have h2 := ih _ h1
      rwa [renameFormula_comp] at h2
  have happ : ∀ (ps₁ ps₂ : List (HFName × HFName)),
      compUpdates (ps₁ ++ ps₂) = compUpdates ps₂ ∘ compUpdates ps₁ := fun ps₁ ps₂ ↦ by
    induction ps₁ with
    | nil => rfl
    | cons p ps₁ ih => simp [compUpdates, ih, Function.comp_assoc]
  let l := A.supp.toList
  have hl : l.Nodup := A.supp.nodup_toList
  let K := A.supp.sup HFName.idx + (A.supp.image ρ).sup HFName.idx + 1
  let fw : HFName → HFName := fun u ↦ HFName.ofNat (K + u.idx)
  have hfw_inj : Function.Injective fw := fun a b hab ↦ by
    have hi := congrArg HFName.idx hab; simp only [fw, HFName.idx_ofNat] at hi; ext; omega
  let ps₁ := l.map fun u ↦ (u, fw u)
  let ps₂ := l.map fun u ↦ (fw u, ρ u)
  have hps := hcomp (ps₁ ++ ps₂) A h
  refine (renameFormula_congr fun k hk ↦ ?_) ▸ hps
  have hkl : k ∈ l := Finset.mem_toList.2 hk
  rw [happ, Function.comp_apply]
  have h1 : compUpdates ps₁ k = fw k :=
    compUpdates_map_apply hl id fw Function.injective_id
      (fun _ _ y hy hEq ↦ by
        have hle : y.idx ≤ A.supp.sup HFName.idx := Finset.le_sup (Finset.mem_toList.1 hy)
        have hi := congrArg HFName.idx hEq
        simp only [fw, id, HFName.idx_ofNat, K] at hi; omega) hkl
  rw [h1]
  exact compUpdates_map_apply hl fw ρ hfw_inj
    (fun x hx _ _ hEq ↦ by
      have hle : (ρ x).idx ≤ (A.supp.image ρ).sup HFName.idx :=
        Finset.le_sup (Finset.mem_image_of_mem ρ (Finset.mem_toList.1 hx))
      have hi := congrArg HFName.idx hEq; simp only [fw, HFName.idx_ofNat, K] at hi; omega) hkl

/-! ### Part IV: Soundness (`hfthm_sound`) -/

section Soundness

variable {M : Type*} [HFStructure M] [IsHFModel M]

omit [IsHFModel M] in
private theorem evalIn_booleanAxioms {F : HFFormula} (hF : F ∈ booleanAxioms) (e : HFName → M) :
    F.evalIn M e := by
  obtain ⟨A, B, C, h⟩ := hF
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [HFFormula.evalIn_imp, HFFormula.evalIn_neg, HFFormula.evalIn_disj] <;> tauto

omit [IsHFModel M] in
private theorem evalIn_equalityAxioms {F : HFFormula} (hF : F ∈ equalityAxioms) (e : HFName → M) :
    F.evalIn M e := by
  obtain ⟨x, y, z, h⟩ := hF
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [HFFormula.evalIn_eq]
  · simp only [HFFormula.evalIn_imp, HFFormula.evalIn_eq]; exact Eq.symm
  · simp only [HFFormula.evalIn_imp, HFFormula.evalIn_eq]; exact Eq.trans
  · simp only [HFFormula.evalIn_imp, HFFormula.evalIn_eq, HFTerm.evalIn_var, HFTerm.evalIn_eats]
    intro h; rw [h]
  · simp only [HFFormula.evalIn_imp, HFFormula.evalIn_eq, HFTerm.evalIn_var, HFTerm.evalIn_eats]
    intro h; rw [h]
  · simp only [HFFormula.evalIn_imp, HFFormula.evalIn_eq, HFFormula.evalIn_mem, HFTerm.evalIn_var]
    intro h; rw [h]; exact id
  · simp only [HFFormula.evalIn_imp, HFFormula.evalIn_eq, HFFormula.evalIn_mem, HFTerm.evalIn_var]
    intro h; rw [h]; exact id

omit [IsHFModel M] in
private theorem evalIn_specialAxioms {F : HFFormula} (hF : F ∈ specialAxioms) (e : HFName → M) :
    F.evalIn M e := by
  obtain ⟨A, i, t, rfl⟩ := hF
  simp only [HFFormula.evalIn_imp, HFFormula.evalIn_subst, HFFormula.evalIn_ex]
  exact fun h ↦ ⟨t.evalIn M e, h⟩

private theorem evalIn_hfAxioms {F : HFFormula} (hF : F ∈ hfAxioms) (e : HFName → M) :
    F.evalIn M e := by
  rcases hF with rfl | rfl
  · dsimp only [hf1Axiom]
    simp only [HFFormula.evalIn_all, HFFormula.evalIn_iff, HFFormula.evalIn_eq,
      HFTerm.evalIn_var, HFTerm.evalIn_zero, HFFormula.evalIn_neg, HFFormula.evalIn_mem,
      Function.update_apply, HFName.ofNat_inj, Nat.reduceEqDiff, ↓reduceIte]
    intro z; exact IsHFModel.hf1 z
  · dsimp only [hf2Axiom]
    simp only [HFFormula.evalIn_all, HFFormula.evalIn_iff, HFFormula.evalIn_eq,
      HFTerm.evalIn_var, HFTerm.evalIn_eats, HFFormula.evalIn_disj, HFFormula.evalIn_mem,
      Function.update_apply, HFName.ofNat_inj, Nat.reduceEqDiff, ↓reduceIte]
    intro x y z; exact IsHFModel.hf2 x y z

private theorem evalIn_inductionAxioms {F : HFFormula} (hF : F ∈ inductionAxioms)
    (e : HFName → M) : F.evalIn M e := by
  obtain ⟨A, i, vx, vy, hvx, hvxi, hvy, hvyi, hvyx, rfl⟩ := hF
  simp only [HFFormula.evalIn_imp, HFFormula.evalIn_conj, HFFormula.evalIn_subst,
    HFTerm.evalIn_zero, HFFormula.evalIn_all, HFTerm.evalIn_var, HFTerm.evalIn_eats]
  rintro ⟨h0, hstep⟩ x
  refine IsHFModel.hf3 A i e h0 (fun a b ha hb ↦ ?_) x
  have hstep_ab := hstep a b
  have hcongr (z : M) :
      A.evalIn M (Function.update (Function.update (Function.update e vx a) vy b) i z) ↔
        A.evalIn M (Function.update e i z) :=
    HFFormula.evalIn_congr M fun k hk ↦ by
      by_cases hki : k = i
      · subst hki; simp
      · simp [Function.update_of_ne hki,
          Function.update_of_ne (show k ≠ vx from fun h ↦ hvx (h ▸ hk)),
          Function.update_of_ne (show k ≠ vy from fun h ↦ hvy (h ▸ hk))]
  simp only [Function.update_self, Function.update_of_ne (Ne.symm hvyx)] at hstep_ab
  exact (hcongr _).1 (hstep_ab ((hcongr a).2 ha) ((hcongr b).2 hb))

/-- Soundness of Paulson's `HFThm` calculus (`hfthm_sound` in `logic-paper.tex` line 549):
if `extraAxiom` is valid in an `IsHFModel M` and `H ⊢ A`, then `A` holds under every assignment
satisfying `H`. -/
theorem sound (hextra : ∀ e' : HFName → M, extraAxiom.evalIn M e')
    {H : Set HFFormula} {A : HFFormula} (h : HFThm extraAxiom H A)
    {e : HFName → M} (hH : ∀ C ∈ H, C.evalIn M e) : A.evalIn M e := by
  obtain ⟨Γ, hΓ, d⟩ := hfthm_iff_finHFThm.1 h
  suffices ∀ e' : HFName → M, (∀ C ∈ Γ, C.evalIn M e') → A.evalIn M e' from
    this e fun C hC ↦ hH C (hΓ hC)
  clear h hΓ hH e
  induction d with
  | hyp hA => exact fun _ hΓe ↦ hΓe _ hA
  | extra _ => exact fun e' _ ↦ hextra e'
  | bool _ hA => exact fun e' _ ↦ evalIn_booleanAxioms hA e'
  | eq _ hA => exact fun e' _ ↦ evalIn_equalityAxioms hA e'
  | spec _ hA => exact fun e' _ ↦ evalIn_specialAxioms hA e'
  | hf _ hA => exact fun e' _ ↦ evalIn_hfAxioms hA e'
  | ind _ hA => exact fun e' _ ↦ evalIn_inductionAxioms hA e'
  | @mp Γ₁ Γ₂ _ _ _ _ ih₁ ih₂ =>
    intro e' hΓe
    exact (HFFormula.evalIn_imp M e' _ _).1
      (ih₁ e' fun C hC ↦ hΓe C (Finset.mem_union_left Γ₂ hC))
      (ih₂ e' fun C hC ↦ hΓe C (Finset.mem_union_right Γ₁ hC))
  | exists_intro i _ hiB hiΓ ih =>
    intro e' hΓe
    simp only [HFFormula.evalIn_imp, HFFormula.evalIn_ex]
    rintro ⟨a, ha⟩
    have hB := (HFFormula.evalIn_imp M (Function.update e' i a) _ _).1
      (ih (Function.update e' i a) fun C hC ↦ (HFFormula.evalIn_congr M fun k hk ↦
        Function.update_of_ne (fun hki : k = i ↦ hiΓ C hC (hki ▸ hk)) a e').2 (hΓe C hC)) ha
    exact (HFFormula.evalIn_congr M fun k hk ↦
      Function.update_of_ne (fun hki : k = i ↦ hiB (hki ▸ hk)) a e').1 hB

end Soundness

end HFThm

/-! ### Part V: Standard Model `HFSet` and Hypothesis-Free Linear Calculus -/

/-- Canonical interpretation of the first-order HF signature `(0, ◁, ∈)` on `HFSet`. -/
instance HFSet.instHFStructure : HFStructure HFSet where
  zero := 0
  eats := HFSet.eats
  mem x y := x ∈ y

@[simp] theorem hfStructure_zero_hfSet : (HFStructure.zero : HFSet) = 0 := rfl

@[simp] theorem hfStructure_eats_hfSet (x y : HFSet) : HFStructure.eats x y = x ◁ y := rfl

@[simp] theorem hfStructure_mem_hfSet (x y : HFSet) : HFStructure.mem x y ↔ x ∈ y := Iff.rfl

@[simp] theorem succIn_hfSet (x : HFSet) : succIn x = x.succ := by
  rw [succIn_def, hfStructure_eats_hfSet, HFSet.succ_def]

@[simp] theorem singletonIn_hfSet (x : HFSet) : singletonIn x = x.singleton := by
  rw [singletonIn_def, hfStructure_zero_hfSet, hfStructure_eats_hfSet, HFSet.singleton_def]

@[simp] theorem upairIn_hfSet (x y : HFSet) : upairIn x y = x.upair y := by
  rw [upairIn_def, singletonIn_hfSet, hfStructure_eats_hfSet, HFSet.upair_def,
    HFSet.singleton_def]

@[simp] theorem pairIn_hfSet (x y : HFSet) : pairIn x y = x.pair y := by
  rw [pairIn_def, singletonIn_hfSet, upairIn_hfSet, upairIn_hfSet, HFSet.pair_def]

@[simp] theorem tuple3In_hfSet (x y z : HFSet) : tuple3In x y z = x.tuple3 y z := by
  rw [tuple3In_def, pairIn_hfSet, pairIn_hfSet, HFSet.tuple3_def]

@[simp] theorem ofNatIn_hfSet (n : ℕ) : ofNatIn HFSet n = HFSet.ofNat n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

@[simp] theorem subsetIn_hfSet (x y : HFSet) : subsetIn HFSet x y ↔ x ⊆ y := by
  simp [subsetIn_def, HFSet.subset_def]

@[simp] theorem isTransIn_hfSet (x : HFSet) : IsTransIn HFSet x ↔ x.IsTrans := by
  simp [isTransIn_def, HFSet.isTrans_def]

@[simp] theorem isOrdIn_hfSet (k : HFSet) : IsOrdIn HFSet k ↔ k.IsOrd := by
  simp [isOrdIn_def, HFSet.isOrd_def]

/-- The canonical hereditarily finite set hierarchy `HFSet` is a model of Świerczkowski's `HF`. -/
instance HFSet.instIsHFModel : IsHFModel HFSet where
  hf1 z := by simpa using HFSet.hf1 z
  hf2 x y z := by simpa using HFSet.hf2 x y z
  hf3 A i e h0 hstep x :=
    HFSet.induction_on_eats (P := fun z ↦ A.evalIn HFSet (Function.update e i z)) h0 hstep x

/-- Default variable assignment sending every variable name to `0 : HFSet` (`e0` in Paulson). -/
def defaultEnv : HFName → HFSet := fun _ ↦ 0

/-- Explicit function equation for `defaultEnv`. -/
theorem defaultEnv_def : defaultEnv = fun _ ↦ (0 : HFSet) := by rfl

@[simp] theorem defaultEnv_apply (i : HFName) : defaultEnv i = 0 := by rfl

/-- Świerczkowski's hypothesis-free linear Hilbert calculus `⊢ A` over `HF`, parameterized by
`extraAxiom`. -/
inductive LinearHFThm (extraAxiom : HFFormula) : HFFormula → Prop where
  /-- Extra axiom rule: `⊢ extraAxiom`. -/
  | extra : LinearHFThm extraAxiom extraAxiom
  /-- Boolean axiom rule: `A ∈ booleanAxioms → ⊢ A`. -/
  | bool {A : HFFormula} (hA : A ∈ booleanAxioms) : LinearHFThm extraAxiom A
  /-- Equality axiom rule: `A ∈ equalityAxioms → ⊢ A`. -/
  | eq {A : HFFormula} (hA : A ∈ equalityAxioms) : LinearHFThm extraAxiom A
  /-- Special quantifier axiom rule: `A ∈ specialAxioms → ⊢ A`. -/
  | spec {A : HFFormula} (hA : A ∈ specialAxioms) : LinearHFThm extraAxiom A
  /-- HF set axiom rule: `A ∈ hfAxioms → ⊢ A`. -/
  | hf {A : HFFormula} (hA : A ∈ hfAxioms) : LinearHFThm extraAxiom A
  /-- HF induction axiom rule: `A ∈ inductionAxioms → ⊢ A`. -/
  | ind {A : HFFormula} (hA : A ∈ inductionAxioms) : LinearHFThm extraAxiom A
  /-- Modus ponens rule: `⊢ A → B → ⊢ A → ⊢ B`. -/
  | mp {A B : HFFormula} :
      LinearHFThm extraAxiom (A.imp B) → LinearHFThm extraAxiom A → LinearHFThm extraAxiom B
  /-- Existential introduction rule: `⊢ A → B → i ∉ B.supp → ⊢ (∃ i, A) → B`. -/
  | exists_intro {A B : HFFormula} (i : HFName) :
      LinearHFThm extraAxiom (A.imp B) → i ∉ B.supp →
      LinearHFThm extraAxiom ((HFFormula.ex i A).imp B)

/-- Provability from the empty hypothesis set in Paulson's `HFThm` calculus is equivalent to
provability in Świerczkowski's hypothesis-free Hilbert calculus `LinearHFThm`. -/
theorem HFThm.empty_iff_linear {extraAxiom A : HFFormula} :
    HFThm extraAxiom ∅ A ↔ LinearHFThm extraAxiom A := by
  refine ⟨?_, fun h ↦ ?_⟩
  · suffices ∀ (H : Set HFFormula) (B : HFFormula),
        HFThm extraAxiom H B → H = ∅ → LinearHFThm extraAxiom B from
      fun h ↦ this ∅ A h rfl
    intro H B h
    induction h with
    | hyp hA => rintro rfl; exact False.elim (Set.notMem_empty _ hA)
    | extra _ => exact fun _ ↦ .extra
    | bool _ hA => exact fun _ ↦ .bool hA
    | eq _ hA => exact fun _ ↦ .eq hA
    | spec _ hA => exact fun _ ↦ .spec hA
    | hf _ hA => exact fun _ ↦ .hf hA
    | ind _ hA => exact fun _ ↦ .ind hA
    | mp _ _ ih₁ ih₂ =>
      intro hU
      obtain ⟨hH, hH'⟩ := Set.union_empty_iff.1 hU
      exact .mp (ih₁ hH) (ih₂ hH')
    | exists_intro i _ hiB _ ih =>
      exact fun hH ↦ .exists_intro i (ih hH) hiB
  · induction h with
    | extra => exact .extra ∅
    | bool hA => exact .bool ∅ hA
    | eq hA => exact .eq ∅ hA
    | spec hA => exact .spec ∅ hA
    | hf hA => exact .hf ∅ hA
    | ind hA => exact .ind ∅ hA
    | mp _ _ ih₁ ih₂ => exact ih₁.mp' ih₂
    | exists_intro i _ hiB ih =>
      exact .exists_intro i ih hiB fun _ hC ↦ False.elim (Set.notMem_empty _ hC)

end Papers.arxiv_2104_14260
