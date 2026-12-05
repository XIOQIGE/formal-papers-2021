module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Jubin, "On the independence of
   Robinson's set of axioms for propositional calculus", arXiv:2109.14745,
   https://arxiv.org/abs/2109.14745. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_14745.Calculus

/-!
# Addendum: Three-Valued Independence of `B'` from `{W, pon, X}`

Formalization of the Addendum in Benoît Jubin's note
*"On the independence of Robinson's set of axioms for propositional calculus"*
(`arXiv:2109.14745`):

- **Normal three-valued implication table (`mpThreeImp`, `meyerParksThreeMatrix`)**:
  3-valued logical matrix on `Fin 3` with designated truth values `{0, 1}`.
- **Normality and validation of `{W, pon, X}`**:
  proof that `meyerParksThreeMatrix` is normal (`meyerParksThreeMatrix_isNormal`), validates modus
  ponens (`meyerParksThreeMatrix_mp_sound`), and validates the three Meyer–Parks axioms `W`,
  `pon`, and `X` (`meyerParksThreeMatrix_valid_W`, `meyerParksThreeMatrix_valid_pon`,
  `meyerParksThreeMatrix_valid_X`).
- **Countermodel and independence of `B'`**:
  explicit countermodel evaluation of `B'` at `[p ← 1, q ← 0, r ← 1]` yielding `2 ∉ {0, 1}`
  (`meyerParksBPrime_three_counterexample_eval`), syntactic unprovability of `B'` from
  `{W, pon, X}` and modus ponens (`not_provable_meyerParksBPrime_from_W_pon_X`,
  `not_provable_meyerParksBPrime_without_BPrime`), and existence of a normal 3-valued implicational
  logic validating modus ponens and `{W, pon, X}` while falsifying `B'`
  (`exists_normal_threeValued_logic_without_BPrime`).

## Main declarations

- `Papers.arxiv_2109_14745.mpThreeImp`, `Papers.arxiv_2109_14745.meyerParksThreeMatrix`,
  `Papers.arxiv_2109_14745.meyerParksThreeMatrix_isNormal`,
  `Papers.arxiv_2109_14745.meyerParksThreeMatrix_valid_W`,
  `Papers.arxiv_2109_14745.meyerParksThreeMatrix_valid_pon`,
  `Papers.arxiv_2109_14745.meyerParksThreeMatrix_valid_X`,
  `Papers.arxiv_2109_14745.meyerParksBPrime_three_counterexample_eval`,
  `Papers.arxiv_2109_14745.not_provable_meyerParksBPrime_from_W_pon_X`,
  `Papers.arxiv_2109_14745.not_provable_meyerParksBPrime_without_BPrime`,
  `Papers.arxiv_2109_14745.exists_normal_threeValued_logic_without_BPrime`.

## Source correspondence

- `main.tex` (Section `Addendum: another truth table`, lines
  172–198, Equations `(16)`–`(20)`): normal three-valued table validating modus ponens and
  `{W, pon, X}` while falsifying `B'` with `[p ← 1, q ← 0, r ← 1]`.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language MatrixLogic

namespace Papers.arxiv_2109_14745

section ThreeValuedIndependenceOfBPrime

/-- Three-valued implication table on `Fin 3` for the independence of `B'` from `{W, pon, X}`. -/
def mpThreeImp (x y : Fin 3) : Fin 3 :=
  match x, y with
  | 0, 2 => 2
  | 0, _ => 0
  | 1, 0 => 0
  | 1, _ => 2
  | 2, _ => 0

/-- Three-valued `implicationalLanguage` algebra structure on `Fin 3`. -/
instance instMPThreeStructure : implicationalLanguage.Structure (Fin 3) :=
  mkImplicationalStructure (Fin 3) mpThreeImp

@[simp]
theorem mpThree_impEval (x y : Fin 3) : impEval x y = mpThreeImp x y := rfl

/-- Jubin's normal three-valued logical matrix on `Fin 3` with designated values `{0, 1}`. -/
def meyerParksThreeMatrix : LogicalMatrix implicationalLanguage (Fin 3) where
  designated := {0, 1}

/-- Definitional expansion of `meyerParksThreeMatrix`. -/
theorem meyerParksThreeMatrix_def :
    meyerParksThreeMatrix = (⟨{0, 1}⟩ : LogicalMatrix implicationalLanguage (Fin 3)) :=
  rfl

/-- Membership characterization for `meyerParksThreeMatrix.designated`: `{0, 1}` is the complement
of `2`. -/
@[simp, grind =]
theorem mem_meyerParksThreeMatrix_designated_iff (x : Fin 3) :
    x ∈ meyerParksThreeMatrix.designated ↔ x ≠ 2 := by
  simp only [meyerParksThreeMatrix, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases x <;> decide

/-- Jubin's three-valued implication table is normal. -/
theorem meyerParksThreeMatrix_isNormal :
    IsNormalMatrix impBinarySchema meyerParksThreeMatrix := by
  simp only [isNormalMatrix_iff, mem_meyerParksThreeMatrix_designated_iff,
    evalBinOp_impBinarySchema, mpThree_impEval]
  decide

/-- Modus ponens is sound in `meyerParksThreeMatrix` for all implicational formulas. -/
theorem meyerParksThreeMatrix_mp_sound {P : Type*} [Nontrivial P] :
    ∀ φ ψ : implicationalLanguage.Term P,
      meyerParksThreeMatrix.setFmlaRel P {φ, impBinarySchema.applyBin φ ψ} ψ :=
  (isNormalMatrix_iff_forall_mp impBinarySchema meyerParksThreeMatrix).mp
    meyerParksThreeMatrix_isNormal

private theorem mpThree_axioms_valid :
    (∀ a b : Fin 3, mpThreeImp (mpThreeImp a (mpThreeImp a b)) (mpThreeImp a b) ≠ 2) ∧
    (∀ a b : Fin 3, mpThreeImp a (mpThreeImp (mpThreeImp a b) b) ≠ 2) ∧
    (∀ a b c : Fin 3,
      mpThreeImp
        (mpThreeImp (mpThreeImp (mpThreeImp (mpThreeImp a b) b) a) c)
        (mpThreeImp (mpThreeImp (mpThreeImp (mpThreeImp (mpThreeImp b a) a) b) c) c) ≠ 2) := by
  decide

/-- Meyer–Parks axiom `W` is valid in `meyerParksThreeMatrix`. -/
theorem meyerParksThreeMatrix_valid_W {P : Type*} (p q : P) :
    meyerParksThreeMatrix.setFmlaRel P ∅ (meyerParksW p q) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_meyerParksThreeMatrix_designated_iff, realize_meyerParksW, mpThree_impEval]
  exact mpThree_axioms_valid.1 (v p) (v q)

/-- Meyer–Parks axiom `pon` is valid in `meyerParksThreeMatrix`. -/
theorem meyerParksThreeMatrix_valid_pon {P : Type*} (p q : P) :
    meyerParksThreeMatrix.setFmlaRel P ∅ (meyerParksPon p q) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_meyerParksThreeMatrix_designated_iff, realize_meyerParksPon, mpThree_impEval]
  exact mpThree_axioms_valid.2.1 (v p) (v q)

/-- Meyer–Parks axiom `X` is valid in `meyerParksThreeMatrix`. -/
theorem meyerParksThreeMatrix_valid_X {P : Type*} (p q r : P) :
    meyerParksThreeMatrix.setFmlaRel P ∅ (meyerParksX p q r) := by
  rw [LogicalMatrix.setFmlaRel_iff]
  intro v _
  simp only [mem_meyerParksThreeMatrix_designated_iff, realize_meyerParksX, mpThree_impEval]
  exact mpThree_axioms_valid.2.2 (v p) (v q) (v r)

/-- Counterexample valuation `[p ← 1, q ← 0, r ← 1]` falsifying `B'` in `meyerParksThreeMatrix`.
-/
def meyerParksThreeCounterVal : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 1

/-- Under `[p ← 1, q ← 0, r ← 1]`, `B'` evaluates to `2 : Fin 3`. -/
theorem meyerParksBPrime_three_counterexample_eval :
    (meyerParksBPrime (0 : Fin 3) 1 2).realize meyerParksThreeCounterVal = 2 := by
  simp only [realize_meyerParksBPrime, mpThree_impEval]
  decide

/-- Under `[p ← 1, q ← 0, r ← 1]`, `B'` does not take a designated value in
`meyerParksThreeMatrix`. -/
theorem meyerParksBPrime_three_counterexample_not_designated :
    (meyerParksBPrime (0 : Fin 3) 1 2).realize meyerParksThreeCounterVal ∉
      meyerParksThreeMatrix.designated := by
  rw [meyerParksBPrime_three_counterexample_eval, mem_meyerParksThreeMatrix_designated_iff]
  decide

/-- For any three pairwise distinct variables `p, q, r`, `B'` is not valid in
`meyerParksThreeMatrix`. -/
theorem meyerParksBPrime_not_valid_meyerParksThreeMatrix {P : Type*} {p q r : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ meyerParksThreeMatrix.setFmlaRel P ∅ (meyerParksBPrime p q r) := by
  classical
  intro hrel
  rw [LogicalMatrix.setFmlaRel_iff] at hrel
  let v : P → Fin 3 := fun x ↦ if x = p then 1 else if x = q then 0 else if x = r then 1 else 0
  have hvp : v p = 1 := by simp only [v, ↓reduceIte]
  have hvq : v q = 0 := by simp only [v, hpq.symm, ↓reduceIte]
  have hvr : v r = 1 := by simp only [v, hpr.symm, hqr.symm, ↓reduceIte]
  have hv := hrel v fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem)
  simp only [mem_meyerParksThreeMatrix_designated_iff, realize_meyerParksBPrime,
    mpThree_impEval, hvp, hvq, hvr] at hv
  exact hv rfl

/-- The calculus `{W, pon, X, mp}` without `B'` is sound for `meyerParksThreeMatrix`. -/
theorem meyerParksWithoutBPrimeCalculus_soundFor_three {P : Type*} {p q r : P} (hpq : p ≠ q) :
    (meyerParksWithoutBPrimeCalculus p q r).SoundForMatrix meyerParksThreeMatrix := by
  refine meyerParksWithoutBPrimeCalculus_soundForMatrix meyerParksThreeMatrix
    meyerParksThreeMatrix_isNormal hpq ?_ ?_ ?_
  · intro v
    have h := meyerParksThreeMatrix_valid_W p q
    rw [LogicalMatrix.setFmlaRel_iff] at h
    exact h v fun _ hm ↦ False.elim (Set.notMem_empty _ hm)
  · intro v
    have h := meyerParksThreeMatrix_valid_pon p q
    rw [LogicalMatrix.setFmlaRel_iff] at h
    exact h v fun _ hm ↦ False.elim (Set.notMem_empty _ hm)
  · intro v
    have h := meyerParksThreeMatrix_valid_X p q r
    rw [LogicalMatrix.setFmlaRel_iff] at h
    exact h v fun _ hm ↦ False.elim (Set.notMem_empty _ hm)

/-- Independence of `B'`: `B'` is not provable from `{W, pon, X}` and modus ponens. -/
theorem not_provable_meyerParksBPrime_from_W_pon_X {P : Type*} {p q r : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ SetFmlaProvable
        (meyerParksWithoutBPrimeCalculus p q r)
        ∅
        (meyerParksBPrime p q r) := by
  intro hprov
  have hrel := SetFmlaCalculus.sound (meyerParksWithoutBPrimeCalculus_soundFor_three hpq) hprov
  exact meyerParksBPrime_not_valid_meyerParksThreeMatrix hpq hpr hqr hrel

/-- Independence of `B'` via `SetFmlaCalculus.erase` from the full Meyer–Parks calculus
`{B', W, pon, X, mp}`. -/
theorem not_provable_meyerParksBPrime_without_BPrime {P : Type*} {p q r : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ SetFmlaProvable
        ((meyerParksCalculus p q r).erase (axiomRule (meyerParksBPrime p q r)))
        ∅
        (meyerParksBPrime p q r) := by
  intro hprov
  have hsub : ((meyerParksCalculus p q r).erase (axiomRule (meyerParksBPrime p q r))).schemas ⊆
      (meyerParksWithoutBPrimeCalculus p q r).schemas := by
    intro rule hrule
    rw [meyerParksCalculus_def] at hrule
    rw [meyerParksWithoutBPrimeCalculus_def]
    rcases hrule with ⟨hmem, hne⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact False.elim (hne rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  exact not_provable_meyerParksBPrime_from_W_pon_X hpq hpr hqr
    (SetFmlaDeriv.mono_calculus hsub hprov)

/-- Existence of a normal three-valued implicational logic (Tarskian `SetFmlaRelation` over `Fin 3`
with designated truth values `{0, 1}`) validating modus ponens and `{W, pon, X}` while falsifying
`B'`. -/
theorem exists_normal_threeValued_logic_without_BPrime {P : Type*} [Nontrivial P] :
    ∃ (S : implicationalLanguage.Structure (Fin 3))
      (M : @LogicalMatrix implicationalLanguage (Fin 3) S _),
      @IsNormalMatrix implicationalLanguage impBinarySchema (Fin 3) S _ M ∧
      M.designated = {0, 1} ∧
      @IsSetFmlaLogic implicationalLanguage P
        (@LogicalMatrix.setFmlaRel implicationalLanguage (Fin 3) S _ M P) ∧
      (∀ φ ψ : implicationalLanguage.Term P,
        @LogicalMatrix.setFmlaRel implicationalLanguage (Fin 3) S _ M P
          {φ, impArrow φ ψ} ψ) ∧
      (∀ p q r : P,
        @LogicalMatrix.setFmlaRel implicationalLanguage (Fin 3) S _ M P ∅ (meyerParksW p q) ∧
        @LogicalMatrix.setFmlaRel implicationalLanguage (Fin 3) S _ M P ∅ (meyerParksPon p q) ∧
        @LogicalMatrix.setFmlaRel implicationalLanguage (Fin 3) S _ M P ∅ (meyerParksX p q r)) ∧
      (∀ p q r : P, p ≠ q → p ≠ r → q ≠ r →
        ¬ @LogicalMatrix.setFmlaRel implicationalLanguage (Fin 3) S _ M P ∅
          (meyerParksBPrime p q r)) := by
  refine ⟨instMPThreeStructure, meyerParksThreeMatrix, meyerParksThreeMatrix_isNormal, rfl,
    LogicalMatrix.isSetFmlaLogic_setFmlaRel meyerParksThreeMatrix, ?_, ?_, ?_⟩
  · intro φ ψ
    simpa only [impBinarySchema_applyBin] using meyerParksThreeMatrix_mp_sound φ ψ
  · intro p q r
    exact ⟨meyerParksThreeMatrix_valid_W p q, meyerParksThreeMatrix_valid_pon p q,
      meyerParksThreeMatrix_valid_X p q r⟩
  · intro p q r hpq hpr hqr
    exact meyerParksBPrime_not_valid_meyerParksThreeMatrix hpq hpr hqr

end ThreeValuedIndependenceOfBPrime

end Papers.arxiv_2109_14745
