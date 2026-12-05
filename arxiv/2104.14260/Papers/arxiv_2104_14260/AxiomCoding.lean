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

public import Papers.arxiv_2104_14260.SubstFormCoding
public import Papers.arxiv_2104_14260.WellFormedCoding

/-!
# Coded Axiom Predicates (`IsAxiomIn`, `isAxiomForm`) and Standard-Model Equivalence

Formalizes the semantic and first-order coding predicates for every axiom schema of Paulson's
`HFThm` / `LinearHFThm` calculus: propositional tautology schemas (`IsBoolAxIn` / `isBoolAxForm`),
first-order equality axioms (`IsEqAxIn` / `isEqAxForm`), quantifier introduction axioms
(`IsSpecAxIn` / `isSpecAxForm`), Świerczkowski's `(HF1)` and `(HF2)` axioms (`IsHFAxIn` /
`isHFAxForm`), the induction schema `(HF3)` (`IsIndAxIn` / `isIndAxForm`), the parameterized
`extraAxiom` (`IsExtraAxIn` / `isExtraAxForm`), and the combined axiom predicate
(`IsAxiomIn` / `isAxiomForm`).

## Main declarations

* `Papers.arxiv_2104_14260.isVarCodeIn_hfSet_iff`:
  exact classification of `IsVarCodeIn HFSet` as Gödel codes of variables.
* `Papers.arxiv_2104_14260.IsBoolAxIn`, `Papers.arxiv_2104_14260.isBoolAxForm`:
  coded propositional Hilbert axioms.
* `Papers.arxiv_2104_14260.IsEqAxIn`, `Papers.arxiv_2104_14260.isEqAxForm`:
  coded first-order equality axioms.
* `Papers.arxiv_2104_14260.IsSpecAxIn`, `Papers.arxiv_2104_14260.isSpecAxForm`:
  coded quantifier introduction axioms (`specialAxioms`).
* `Papers.arxiv_2104_14260.IsHFAxIn`, `Papers.arxiv_2104_14260.isHFAxForm`:
  coded Świerczkowski axioms `(HF1)` and `(HF2)`.
* `Papers.arxiv_2104_14260.IsIndAxIn`, `Papers.arxiv_2104_14260.isIndAxForm`:
  coded first-order induction schema `(HF3)`.
* `Papers.arxiv_2104_14260.IsExtraAxIn`, `Papers.arxiv_2104_14260.isExtraAxForm`:
  coded extra axiom `extraAxiom`.
* `Papers.arxiv_2104_14260.IsAxiomIn`, `Papers.arxiv_2104_14260.isAxiomForm`,
  `Papers.arxiv_2104_14260.isSigma_isAxiomForm`,
  `Papers.arxiv_2104_14260.IsAxiomIn.isFormIn`,
  `Papers.arxiv_2104_14260.isAxiomIn_hfSet_iff`:
  combined axiom predicate, $\Sigma$-status, formula well-formedness, and exact agreement with
  `HFThm` axioms in `HFSet`.

## Source correspondence

* `logic-paper.tex`:
  - Section 3 (``, lines 311–333): `booleanAxioms`, `equalityAxioms`,
    `specialAxioms`, `hfAxioms`, `inductionAxioms`, and `extraAxiom`.
  - Section 4 (``, lines 411–474): coded axiom predicates and their
    first-order $\Sigma$-formulas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14260

/-! ### Internal Schema Substitution and Quoting Helpers -/

section InternalHelpers

private lemma dbTerm_substFVar_substFVar_of_subset {dt : DBTerm} {j : HFName}
    (h : dt.fvars ⊆ {j}) (t : HFTerm) (i : HFName) (x : HFTerm) :
    (dt.substFVar j t).substFVar i x = dt.substFVar j (t.subst i x) := by
  induction dt with
  | zero | bvar _ => rfl
  | fvar k =>
    have hkj : k = j := Finset.mem_singleton.1 (h (by simp))
    subst hkj
    simp [DBTerm.substFVar_ofHFTerm]
  | eats t₁ t₂ ih₁ ih₂ =>
    change t₁.fvars ∪ t₂.fvars ⊆ {j} at h
    rw [Finset.union_subset_iff] at h
    simp [ih₁ h.1, ih₂ h.2]

private lemma dbFormula_substFVar_substFVar_of_subset {φ : DBFormula} {j : HFName}
    (h : φ.fvars ⊆ {j}) (t : HFTerm) (i : HFName) (x : HFTerm) :
    (φ.substFVar j t).substFVar i x = φ.substFVar j (t.subst i x) := by
  induction φ with
  | mem t₁ t₂ | eq t₁ t₂ =>
    change t₁.fvars ∪ t₂.fvars ⊆ {j} at h
    rw [Finset.union_subset_iff] at h
    simp [dbTerm_substFVar_substFVar_of_subset h.1,
      dbTerm_substFVar_substFVar_of_subset h.2]
  | disj φ₁ φ₂ ih₁ ih₂ =>
    change φ₁.fvars ∪ φ₂.fvars ⊆ {j} at h
    rw [Finset.union_subset_iff] at h
    simp [ih₁ h.1, ih₂ h.2]
  | neg φ₁ ih | ex φ₁ ih =>
    simp [ih h]

private lemma subst_subst_of_supp_subset {A : HFFormula} {j : HFName} (h : A.supp ⊆ {j})
    (t : HFTerm) (i : HFName) (x : HFTerm) :
    (A.subst j t).subst i x = A.subst j (t.subst i x) := by
  ext
  simp only [HFFormula.toDB_subst]
  rw [HFFormula.supp_def] at h
  exact dbFormula_substFVar_substFVar_of_subset h t i x

private lemma supp_subst_of_supp_eq {A : HFFormula} {j : HFName} (h : A.supp = {j})
    (t : HFTerm) : (A.subst j t).supp = t.supp := by
  rw [HFFormula.supp_subst, h]
  simp

private lemma quotFm_all (k : HFName) (C : HFFormula) :
    quotFm (.all k C) = qAll (vquotDBFormula ∅ (C.toDB.abst k 0)) := by
  rw [HFFormula.all_def, quotFm_neg, quotFm_ex, HFFormula.toDB_neg]
  simp [vquotDBFormula_neg, qAll_def]

end InternalHelpers

/-- In the standard model `HFSet`, `IsVarCodeIn HFSet v` holds iff `v` is the Gödel code of
some variable `HFName`. -/
theorem isVarCodeIn_hfSet_iff {v : HFSet} :
    IsVarCodeIn HFSet v ↔ ∃ i : HFName, v = (quotTerm (.var i)).evalIn HFSet defaultEnv := by
  refine ⟨fun hv ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ isVarCodeIn_evalIn_quotTerm_var defaultEnv i⟩
  rw [isVarCodeIn_def] at hv
  obtain ⟨j, hj, rfl⟩ := hv
  obtain ⟨n, rfl⟩ := HFSet.isOrd_iff_exists_ofNat.1 ((isOrdIn_hfSet j).1 hj)
  refine ⟨HFName.ofNat n, ?_⟩
  simp [succIn_hfSet, HFSet.succ_def, ofNatIn_hfSet]

/-! ### Part 1: Coded Boolean Axioms (`IsBoolAxIn`, `isBoolAxForm`) -/

/-- Semantic predicate asserting that `p` is the Gödel code of an instance of `booleanAxioms`
in `M`. -/
def IsBoolAxIn (M : Type*) [HFStructure M] (p : M) : Prop :=
  ∃ a b c : M, IsFormIn M a ∧ IsFormIn M b ∧ IsFormIn M c ∧ (
    p = qImpIn a (qImpIn b a) ∨
    p = qImpIn (qImpIn a (qImpIn b c)) (qImpIn (qImpIn a b) (qImpIn a c)) ∨
    p = qImpIn (qImpIn (qNegIn b) (qNegIn a)) (qImpIn a b) ∨
    p = qImpIn a (qDisjIn a b) ∨
    p = qImpIn b (qDisjIn a b) ∨
    p = qImpIn (qImpIn a c) (qImpIn (qImpIn b c) (qImpIn (qDisjIn a b) c)))

theorem isBoolAxIn_def (M : Type*) [HFStructure M] (p : M) :
    IsBoolAxIn M p ↔
      ∃ a b c : M, IsFormIn M a ∧ IsFormIn M b ∧ IsFormIn M c ∧ (
        p = qImpIn a (qImpIn b a) ∨
        p = qImpIn (qImpIn a (qImpIn b c)) (qImpIn (qImpIn a b) (qImpIn a c)) ∨
        p = qImpIn (qImpIn (qNegIn b) (qNegIn a)) (qImpIn a b) ∨
        p = qImpIn a (qDisjIn a b) ∨
        p = qImpIn b (qDisjIn a b) ∨
        p = qImpIn (qImpIn a c) (qImpIn (qImpIn b c) (qImpIn (qDisjIn a b) c))) :=
  Iff.rfl

/-- Every coded Boolean axiom satisfies `IsFormIn M p`. -/
theorem IsBoolAxIn.isFormIn {M : Type*} [HFStructure M] [IsHFModel M] {p : M}
    (hp : IsBoolAxIn M p) : IsFormIn M p := by
  obtain ⟨a, b, c, ha, hb, hc, hdisj⟩ := hp
  rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ha.qImp (hb.qImp ha)
  · exact (ha.qImp (hb.qImp hc)).qImp ((ha.qImp hb).qImp (ha.qImp hc))
  · exact (hb.qNeg.qImp ha.qNeg).qImp (ha.qImp hb)
  · exact ha.qImp (ha.qDisj hb)
  · exact hb.qImp (ha.qDisj hb)
  · exact (ha.qImp hc).qImp ((hb.qImp hc).qImp ((ha.qDisj hb).qImp hc))

/-- In `HFSet`, `IsBoolAxIn HFSet p` holds iff `p` is the Gödel code of a formula in
`booleanAxioms`. -/
theorem isBoolAxIn_hfSet_iff {p : HFSet} :
    IsBoolAxIn HFSet p ↔ ∃ F ∈ booleanAxioms, p = (quotFm F).evalIn HFSet defaultEnv := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hdisj⟩
    obtain ⟨A, rfl⟩ := isFormIn_hfSet_iff.1 ha
    obtain ⟨B, rfl⟩ := isFormIn_hfSet_iff.1 hb
    obtain ⟨C, rfl⟩ := isFormIn_hfSet_iff.1 hc
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨A.imp (B.imp A), mem_booleanAxioms_iff.2 ⟨A, B, C, Or.inl rfl⟩,
        by simp [quotFm_imp, evalIn_qImp]⟩
    · exact ⟨(A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)),
        mem_booleanAxioms_iff.2 ⟨A, B, C, Or.inr (Or.inl rfl)⟩,
        by simp [quotFm_imp, evalIn_qImp]⟩
    · exact ⟨(B.neg.imp A.neg).imp (A.imp B),
        mem_booleanAxioms_iff.2 ⟨A, B, C, Or.inr (Or.inr (Or.inl rfl))⟩,
        by simp [quotFm_imp, quotFm_neg, evalIn_qImp, evalIn_qNeg]⟩
    · exact ⟨A.imp (A.disj B),
        mem_booleanAxioms_iff.2 ⟨A, B, C, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩,
        by simp [quotFm_imp, quotFm_disj, evalIn_qImp, evalIn_qDisj]⟩
    · exact ⟨B.imp (A.disj B),
        mem_booleanAxioms_iff.2 ⟨A, B, C, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩,
        by simp [quotFm_imp, quotFm_disj, evalIn_qImp, evalIn_qDisj]⟩
    · exact ⟨(A.imp C).imp ((B.imp C).imp ((A.disj B).imp C)),
        mem_booleanAxioms_iff.2 ⟨A, B, C, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩,
        by simp [quotFm_imp, quotFm_disj, evalIn_qImp, evalIn_qDisj]⟩
  · rintro ⟨F, hF, rfl⟩
    rw [mem_booleanAxioms_iff] at hF
    obtain ⟨A, B, C, hdisj⟩ := hF
    refine ⟨(quotFm A).evalIn HFSet defaultEnv, (quotFm B).evalIn HFSet defaultEnv,
      (quotFm C).evalIn HFSet defaultEnv, isFormIn_quotFm defaultEnv A,
      isFormIn_quotFm defaultEnv B, isFormIn_quotFm defaultEnv C, ?_⟩
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [quotFm_imp, quotFm_neg, quotFm_disj, evalIn_qImp, evalIn_qNeg, evalIn_qDisj]

/-- Open schema formula in free variable `HFName.ofNat 0` expressing `IsBoolAxIn`. -/
def boolAxSchema : HFFormula :=
  let vp := HFTerm.var (.ofNat 0)
  let va := HFTerm.var (.ofNat 1); let vb := HFTerm.var (.ofNat 2); let vc := HFTerm.var (.ofNat 3)
  .ex (.ofNat 1) (.ex (.ofNat 2) (.ex (.ofNat 3)
    (.conj (isFormForm va) (.conj (isFormForm vb) (.conj (isFormForm vc)
      (.disj (.eq vp (qImp va (qImp vb va)))
        (.disj (.eq vp (qImp (qImp va (qImp vb vc)) (qImp (qImp va vb) (qImp va vc))))
          (.disj (.eq vp (qImp (qImp (qNeg vb) (qNeg va)) (qImp va vb)))
            (.disj (.eq vp (qImp va (qDisj va vb)))
              (.disj (.eq vp (qImp vb (qDisj va vb)))
                (.eq vp (qImp (qImp va vc) (qImp (qImp vb vc) (qImp (qDisj va vb) vc))))))))))))))

theorem boolAxSchema_def :
    boolAxSchema =
      let vp := HFTerm.var (.ofNat 0)
      let va := HFTerm.var (.ofNat 1)
      let vb := HFTerm.var (.ofNat 2)
      let vc := HFTerm.var (.ofNat 3)
      .ex (.ofNat 1) (.ex (.ofNat 2) (.ex (.ofNat 3)
        (.conj (isFormForm va) (.conj (isFormForm vb) (.conj (isFormForm vc)
          (.disj (.eq vp (qImp va (qImp vb va)))
            (.disj (.eq vp (qImp (qImp va (qImp vb vc)) (qImp (qImp va vb) (qImp va vc))))
              (.disj (.eq vp (qImp (qImp (qNeg vb) (qNeg va)) (qImp va vb)))
                (.disj (.eq vp (qImp va (qDisj va vb)))
                  (.disj (.eq vp (qImp vb (qDisj va vb)))
                    (.eq vp (qImp (qImp va vc)
                      (qImp (qImp vb vc) (qImp (qDisj va vb) vc)))))))))))))) :=
  by rfl

/-- First-order $\Sigma$-formula expressing `IsBoolAxIn` on `t`. -/
def isBoolAxForm (t : HFTerm) : HFFormula := boolAxSchema.subst (.ofNat 0) t

theorem isBoolAxForm_def (t : HFTerm) :
    isBoolAxForm t = boolAxSchema.subst (.ofNat 0) t := by rfl

private lemma supp_boolAxSchema : boolAxSchema.supp = {HFName.ofNat 0} := by
  ext a
  simp only [boolAxSchema, HFFormula.supp_ex, HFFormula.supp_conj, supp_isFormForm,
    HFFormula.supp_disj, HFFormula.supp_eq, supp_qImp, supp_qNeg, supp_qDisj,
    HFTerm.supp_var, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
  constructor
  · intro h
    by_contra h0
    rcases h with ⟨⟨⟨h, h3⟩, h2⟩, h1⟩
    simp [h0, h1, h2, h3] at h
  · rintro rfl
    simp [HFName.ofNat_inj]

@[simp, grind =] theorem supp_isBoolAxForm (t : HFTerm) : (isBoolAxForm t).supp = t.supp :=
  supp_subst_of_supp_eq supp_boolAxSchema t

@[simp, grind =] theorem subst_isBoolAxForm (t : HFTerm) (i : HFName) (x : HFTerm) :
    (isBoolAxForm t).subst i x = isBoolAxForm (t.subst i x) :=
  subst_subst_of_supp_subset supp_boolAxSchema.subset t i x

private lemma evalIn_boolAxSchema {M : Type*} [HFStructure M] [IsHFModel M] (e : HFName → M) :
    boolAxSchema.evalIn M e ↔ IsBoolAxIn M (e (.ofNat 0)) := by
  rw [boolAxSchema_def, isBoolAxIn_def]
  simp only [HFFormula.evalIn_ex, HFFormula.evalIn_conj, evalIn_isFormForm, HFFormula.evalIn_disj,
    HFFormula.evalIn_eq, evalIn_qImp, evalIn_qNeg, evalIn_qDisj, HFTerm.evalIn_var,
    Function.update_apply, HFName.ofNat_inj, Nat.reduceEqDiff, ↓reduceIte]

@[simp, grind =] theorem evalIn_isBoolAxForm {M : Type*} [HFStructure M] [IsHFModel M]
    (e : HFName → M) (t : HFTerm) :
    (isBoolAxForm t).evalIn M e ↔ IsBoolAxIn M (t.evalIn M e) := by
  rw [isBoolAxForm_def, HFFormula.evalIn_subst, evalIn_boolAxSchema, Function.update_self]

private lemma isSigma_boolAxSchema (extraAxiom : HFFormula) : IsSigma extraAxiom boolAxSchema := by
  rw [boolAxSchema_def]
  repeat' first
    | exact isSigma_isFormForm _ _ | exact isSigma_eq _ _ _
    | refine IsSigma.conj ?_ ?_ | refine IsSigma.disj ?_ ?_ | refine IsSigma.ex _ ?_

/-- `isBoolAxForm t` is a $\Sigma$-formula. -/
theorem isSigma_isBoolAxForm (extraAxiom : HFFormula) (t : HFTerm) :
    IsSigma extraAxiom (isBoolAxForm t) :=
  (isSigma_boolAxSchema extraAxiom).subst (.ofNat 0) t

/-! ### Part 2: Coded Equality Axioms (`IsEqAxIn`, `isEqAxForm`) -/

/-- Semantic predicate asserting that `p` is the Gödel code of an instance of `equalityAxioms`
in `M`. -/
def IsEqAxIn (M : Type*) [HFStructure M] (p : M) : Prop :=
  ∃ x y z : M, IsVarCodeIn M x ∧ IsVarCodeIn M y ∧ IsVarCodeIn M z ∧ (
    p = qEqIn x x ∨
    p = qImpIn (qEqIn x y) (qEqIn y x) ∨
    p = qImpIn (qEqIn x y) (qImpIn (qEqIn y z) (qEqIn x z)) ∨
    p = qImpIn (qEqIn x y) (qEqIn (qEatsIn x z) (qEatsIn y z)) ∨
    p = qImpIn (qEqIn x y) (qEqIn (qEatsIn z x) (qEatsIn z y)) ∨
    p = qImpIn (qEqIn x y) (qImpIn (qMemIn x z) (qMemIn y z)) ∨
    p = qImpIn (qEqIn x y) (qImpIn (qMemIn z x) (qMemIn z y)))

theorem isEqAxIn_def (M : Type*) [HFStructure M] (p : M) :
    IsEqAxIn M p ↔
      ∃ x y z : M, IsVarCodeIn M x ∧ IsVarCodeIn M y ∧ IsVarCodeIn M z ∧ (
        p = qEqIn x x ∨
        p = qImpIn (qEqIn x y) (qEqIn y x) ∨
        p = qImpIn (qEqIn x y) (qImpIn (qEqIn y z) (qEqIn x z)) ∨
        p = qImpIn (qEqIn x y) (qEqIn (qEatsIn x z) (qEatsIn y z)) ∨
        p = qImpIn (qEqIn x y) (qEqIn (qEatsIn z x) (qEatsIn z y)) ∨
        p = qImpIn (qEqIn x y) (qImpIn (qMemIn x z) (qMemIn y z)) ∨
        p = qImpIn (qEqIn x y) (qImpIn (qMemIn z x) (qMemIn z y))) :=
  Iff.rfl

/-- Every coded equality axiom satisfies `IsFormIn M p`. -/
theorem IsEqAxIn.isFormIn {M : Type*} [HFStructure M] [IsHFModel M] {p : M}
    (hp : IsEqAxIn M p) : IsFormIn M p := by
  obtain ⟨x, y, z, hx, hy, hz, hdisj⟩ := hp
  have tx := hx.isTermIn; have ty := hy.isTermIn; have tz := hz.isTermIn
  rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact IsFormIn.qEq tx tx
  · exact (IsFormIn.qEq tx ty).qImp (IsFormIn.qEq ty tx)
  · exact (IsFormIn.qEq tx ty).qImp ((IsFormIn.qEq ty tz).qImp (IsFormIn.qEq tx tz))
  · exact (IsFormIn.qEq tx ty).qImp (IsFormIn.qEq (tx.qEatsIn tz) (ty.qEatsIn tz))
  · exact (IsFormIn.qEq tx ty).qImp (IsFormIn.qEq (tz.qEatsIn tx) (tz.qEatsIn ty))
  · exact (IsFormIn.qEq tx ty).qImp ((IsFormIn.qMem tx tz).qImp (IsFormIn.qMem ty tz))
  · exact (IsFormIn.qEq tx ty).qImp ((IsFormIn.qMem tz tx).qImp (IsFormIn.qMem tz ty))

/-- In `HFSet`, `IsEqAxIn HFSet p` holds iff `p` is the Gödel code of a formula in
`equalityAxioms`. -/
theorem isEqAxIn_hfSet_iff {p : HFSet} :
    IsEqAxIn HFSet p ↔ ∃ F ∈ equalityAxioms, p = (quotFm F).evalIn HFSet defaultEnv := by
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, hdisj⟩
    obtain ⟨x', rfl⟩ := isVarCodeIn_hfSet_iff.1 hx
    obtain ⟨y', rfl⟩ := isVarCodeIn_hfSet_iff.1 hy
    obtain ⟨z', rfl⟩ := isVarCodeIn_hfSet_iff.1 hz
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨HFFormula.eq (.var x') (.var x'), mem_equalityAxioms_iff.2 ⟨x', y', z', Or.inl rfl⟩,
        by simp [quotFm_eq, evalIn_qEq]⟩
    · exact ⟨(HFFormula.eq (.var x') (.var y')).imp (HFFormula.eq (.var y') (.var x')),
        mem_equalityAxioms_iff.2 ⟨x', y', z', Or.inr (Or.inl rfl)⟩,
        by simp [quotFm_imp, quotFm_eq, evalIn_qImp, evalIn_qEq]⟩
    · exact ⟨(HFFormula.eq (.var x') (.var y')).imp
          ((HFFormula.eq (.var y') (.var z')).imp (HFFormula.eq (.var x') (.var z'))),
        mem_equalityAxioms_iff.2 ⟨x', y', z', Or.inr (Or.inr (Or.inl rfl))⟩,
        by simp [quotFm_imp, quotFm_eq, evalIn_qImp, evalIn_qEq]⟩
    · exact ⟨(HFFormula.eq (.var x') (.var y')).imp
          (HFFormula.eq (.eats (.var x') (.var z')) (.eats (.var y') (.var z'))),
        mem_equalityAxioms_iff.2 ⟨x', y', z', Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩,
        by simp [quotFm_imp, quotFm_eq, quotTerm_eats, evalIn_qImp, evalIn_qEq, evalIn_qEats]⟩
    · exact ⟨(HFFormula.eq (.var x') (.var y')).imp
          (HFFormula.eq (.eats (.var z') (.var x')) (.eats (.var z') (.var y'))),
        mem_equalityAxioms_iff.2 ⟨x', y', z', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩,
        by simp [quotFm_imp, quotFm_eq, quotTerm_eats, evalIn_qImp, evalIn_qEq, evalIn_qEats]⟩
    · exact ⟨(HFFormula.eq (.var x') (.var y')).imp
          ((HFFormula.mem (.var x') (.var z')).imp (HFFormula.mem (.var y') (.var z'))),
        mem_equalityAxioms_iff.2
          ⟨x', y', z', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩,
        by simp [quotFm_imp, quotFm_eq, quotFm_mem, evalIn_qImp, evalIn_qEq, evalIn_qMem]⟩
    · exact ⟨(HFFormula.eq (.var x') (.var y')).imp
          ((HFFormula.mem (.var z') (.var x')).imp (HFFormula.mem (.var z') (.var y'))),
        mem_equalityAxioms_iff.2
          ⟨x', y', z', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩,
        by simp [quotFm_imp, quotFm_eq, quotFm_mem, evalIn_qImp, evalIn_qEq, evalIn_qMem]⟩
  · rintro ⟨F, hF, rfl⟩
    rw [mem_equalityAxioms_iff] at hF
    obtain ⟨x', y', z', hdisj⟩ := hF
    refine ⟨(quotTerm (.var x')).evalIn HFSet defaultEnv,
      (quotTerm (.var y')).evalIn HFSet defaultEnv,
      (quotTerm (.var z')).evalIn HFSet defaultEnv,
      isVarCodeIn_evalIn_quotTerm_var defaultEnv x',
      isVarCodeIn_evalIn_quotTerm_var defaultEnv y',
      isVarCodeIn_evalIn_quotTerm_var defaultEnv z', ?_⟩
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [quotFm_imp, quotFm_eq, quotFm_mem, quotTerm_eats, evalIn_qImp, evalIn_qEq, evalIn_qMem,
        evalIn_qEats]

/-- Open schema formula in free variable `HFName.ofNat 0` expressing `IsEqAxIn`. -/
def eqAxSchema : HFFormula :=
  let vp := HFTerm.var (.ofNat 0)
  let vx := HFTerm.var (.ofNat 1); let vy := HFTerm.var (.ofNat 2); let vz := HFTerm.var (.ofNat 3)
  .ex (.ofNat 1) (.ex (.ofNat 2) (.ex (.ofNat 3)
    (.conj (isVarCodeForm vx) (.conj (isVarCodeForm vy) (.conj (isVarCodeForm vz)
      (.disj (.eq vp (qEq vx vx))
        (.disj (.eq vp (qImp (qEq vx vy) (qEq vy vx)))
          (.disj (.eq vp (qImp (qEq vx vy) (qImp (qEq vy vz) (qEq vx vz))))
            (.disj (.eq vp (qImp (qEq vx vy) (qEq (qEats vx vz) (qEats vy vz))))
              (.disj (.eq vp (qImp (qEq vx vy) (qEq (qEats vz vx) (qEats vz vy))))
                (.disj (.eq vp (qImp (qEq vx vy) (qImp (qMem vx vz) (qMem vy vz))))
                  (.eq vp (qImp (qEq vx vy) (qImp (qMem vz vx) (qMem vz vy)))))))))))))))

theorem eqAxSchema_def :
    eqAxSchema =
      let vp := HFTerm.var (.ofNat 0)
      let vx := HFTerm.var (.ofNat 1)
      let vy := HFTerm.var (.ofNat 2)
      let vz := HFTerm.var (.ofNat 3)
      .ex (.ofNat 1) (.ex (.ofNat 2) (.ex (.ofNat 3)
        (.conj (isVarCodeForm vx) (.conj (isVarCodeForm vy) (.conj (isVarCodeForm vz)
          (.disj (.eq vp (qEq vx vx))
            (.disj (.eq vp (qImp (qEq vx vy) (qEq vy vx)))
              (.disj (.eq vp (qImp (qEq vx vy) (qImp (qEq vy vz) (qEq vx vz))))
                (.disj (.eq vp (qImp (qEq vx vy) (qEq (qEats vx vz) (qEats vy vz))))
                  (.disj (.eq vp (qImp (qEq vx vy) (qEq (qEats vz vx) (qEats vz vy))))
                    (.disj (.eq vp (qImp (qEq vx vy) (qImp (qMem vx vz) (qMem vy vz))))
                      (.eq vp (qImp (qEq vx vy) (qImp (qMem vz vx) (qMem vz vy))))))))))))))) :=
  by rfl

/-- First-order $\Sigma$-formula expressing `IsEqAxIn` on `t`. -/
def isEqAxForm (t : HFTerm) : HFFormula := eqAxSchema.subst (.ofNat 0) t

theorem isEqAxForm_def (t : HFTerm) : isEqAxForm t = eqAxSchema.subst (.ofNat 0) t := by rfl

private lemma supp_eqAxSchema : eqAxSchema.supp = {HFName.ofNat 0} := by
  ext a
  simp only [eqAxSchema, HFFormula.supp_ex, HFFormula.supp_conj, supp_isVarCodeForm,
    HFFormula.supp_disj, HFFormula.supp_eq, supp_qImp, supp_qEq, supp_qEats, supp_qMem,
    HFTerm.supp_var, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
  constructor
  · intro h
    by_contra h0
    rcases h with ⟨⟨⟨h, h3⟩, h2⟩, h1⟩
    simp [h0, h1, h2, h3] at h
  · rintro rfl
    simp [HFName.ofNat_inj]

@[simp, grind =] theorem supp_isEqAxForm (t : HFTerm) : (isEqAxForm t).supp = t.supp :=
  supp_subst_of_supp_eq supp_eqAxSchema t

@[simp, grind =] theorem subst_isEqAxForm (t : HFTerm) (i : HFName) (x : HFTerm) :
    (isEqAxForm t).subst i x = isEqAxForm (t.subst i x) :=
  subst_subst_of_supp_subset supp_eqAxSchema.subset t i x

private lemma evalIn_eqAxSchema {M : Type*} [HFStructure M] (e : HFName → M) :
    eqAxSchema.evalIn M e ↔ IsEqAxIn M (e (.ofNat 0)) := by
  rw [eqAxSchema_def, isEqAxIn_def]
  simp only [HFFormula.evalIn_ex, HFFormula.evalIn_conj, evalIn_isVarCodeForm,
    HFFormula.evalIn_disj, HFFormula.evalIn_eq, evalIn_qImp, evalIn_qEq, evalIn_qEats,
    evalIn_qMem, HFTerm.evalIn_var, Function.update_apply, HFName.ofNat_inj,
    Nat.reduceEqDiff, ↓reduceIte]

@[simp, grind =] theorem evalIn_isEqAxForm {M : Type*} [HFStructure M] (e : HFName → M)
    (t : HFTerm) :
    (isEqAxForm t).evalIn M e ↔ IsEqAxIn M (t.evalIn M e) := by
  rw [isEqAxForm_def, HFFormula.evalIn_subst, evalIn_eqAxSchema, Function.update_self]

private lemma isSigma_eqAxSchema (extraAxiom : HFFormula) : IsSigma extraAxiom eqAxSchema := by
  rw [eqAxSchema_def]
  repeat' first
    | exact isSigma_isVarCodeForm _ _ | exact isSigma_eq _ _ _
    | refine IsSigma.conj ?_ ?_ | refine IsSigma.disj ?_ ?_ | refine IsSigma.ex _ ?_

/-- `isEqAxForm t` is a $\Sigma$-formula. -/
theorem isSigma_isEqAxForm (extraAxiom : HFFormula) (t : HFTerm) :
    IsSigma extraAxiom (isEqAxForm t) :=
  (isSigma_eqAxSchema extraAxiom).subst (.ofNat 0) t

/-! ### Part 3: Coded Special Quantifier Axioms (`IsSpecAxIn`, `isSpecAxForm`) -/

/-- Semantic predicate asserting that `p` is the Gödel code of an instance of `specialAxioms`
in `M`. -/
def IsSpecAxIn (M : Type*) [HFStructure M] (p : M) : Prop :=
  ∃ a i t s e : M, IsFormIn M a ∧ IsFormIn M s ∧ IsVarCodeIn M i ∧ IsTermIn M t ∧
    SubstFormIn M i t a s ∧ AbstFormIn M i HFStructure.zero a e ∧ p = qImpIn s (qExIn e)

theorem isSpecAxIn_def (M : Type*) [HFStructure M] (p : M) :
    IsSpecAxIn M p ↔
      ∃ a i t s e : M, IsFormIn M a ∧ IsFormIn M s ∧ IsVarCodeIn M i ∧ IsTermIn M t ∧
        SubstFormIn M i t a s ∧ AbstFormIn M i HFStructure.zero a e ∧ p = qImpIn s (qExIn e) :=
  Iff.rfl

/-- Every coded special quantifier axiom satisfies `IsFormIn M p`. -/
theorem IsSpecAxIn.isFormIn {M : Type*} [HFStructure M] [IsHFModel M] {p : M}
    (hp : IsSpecAxIn M p) : IsFormIn M p := by
  obtain ⟨a, i, _, _, _, ha, hs, _, _, _, hae, rfl⟩ := hp
  exact hs.qImp (ha.qEx i hae)

/-- In `HFSet`, `IsSpecAxIn HFSet p` holds iff `p` is the Gödel code of a formula in
`specialAxioms`. -/
theorem isSpecAxIn_hfSet_iff {p : HFSet} :
    IsSpecAxIn HFSet p ↔ ∃ F ∈ specialAxioms, p = (quotFm F).evalIn HFSet defaultEnv := by
  constructor
  · rintro ⟨a, i, t, s, e, ha, _, hi, ht, hsub, hab, rfl⟩
    obtain ⟨A, rfl⟩ := isFormIn_hfSet_iff.1 ha
    obtain ⟨i', rfl⟩ := isVarCodeIn_hfSet_iff.1 hi
    obtain ⟨T, rfl⟩ := isTermIn_hfSet_iff.1 ht
    obtain rfl : s = (quotFm (A.subst i' T)).evalIn HFSet defaultEnv :=
      hsub.unique (substFormIn_quotFm defaultEnv A i' T)
    obtain rfl : e = (vquotDBFormula ∅ (A.toDB.abst i' 0)).evalIn HFSet defaultEnv :=
      hab.unique (by simpa [quotFm_def, vquotFm_def] using
        abstFormIn_dbFormula defaultEnv A.toDB i' 0)
    exact ⟨(A.subst i' T).imp (.ex i' A), mem_specialAxioms_iff.2 ⟨A, i', T, rfl⟩,
      by simp [quotFm_imp, quotFm_ex, evalIn_qImp, evalIn_qEx]⟩
  · rintro ⟨F, hF, rfl⟩
    rw [mem_specialAxioms_iff] at hF
    obtain ⟨A, i, T, rfl⟩ := hF
    refine ⟨(quotFm A).evalIn HFSet defaultEnv, (quotTerm (.var i)).evalIn HFSet defaultEnv,
      (quotTerm T).evalIn HFSet defaultEnv, (quotFm (A.subst i T)).evalIn HFSet defaultEnv,
      (vquotDBFormula ∅ (A.toDB.abst i 0)).evalIn HFSet defaultEnv,
      isFormIn_quotFm defaultEnv A, isFormIn_quotFm defaultEnv (A.subst i T),
      isVarCodeIn_evalIn_quotTerm_var defaultEnv i, isTermIn_quotTerm defaultEnv T,
      substFormIn_quotFm defaultEnv A i T,
      by simpa [quotFm_def, vquotFm_def] using abstFormIn_dbFormula defaultEnv A.toDB i 0,
      by simp [quotFm_imp, quotFm_ex, evalIn_qImp, evalIn_qEx]⟩

/-- Open schema formula in free variable `HFName.ofNat 0` expressing `IsSpecAxIn`. -/
def specAxSchema : HFFormula :=
  let vp := HFTerm.var (.ofNat 0); let va := HFTerm.var (.ofNat 1)
  let vi := HFTerm.var (.ofNat 2); let vt := HFTerm.var (.ofNat 3)
  let vs := HFTerm.var (.ofNat 4); let ve := HFTerm.var (.ofNat 5)
  .ex (.ofNat 1) (.ex (.ofNat 2) (.ex (.ofNat 3) (.ex (.ofNat 4) (.ex (.ofNat 5)
    (.conj (isFormForm va) (.conj (isFormForm vs) (.conj (isVarCodeForm vi)
      (.conj (isTermForm vt) (.conj (substFormForm vi vt va vs)
        (.conj (abstFormForm vi .zero va ve) (.eq vp (qImp vs (qEx ve)))))))))))))

theorem specAxSchema_def :
    specAxSchema =
      let vp := HFTerm.var (.ofNat 0); let va := HFTerm.var (.ofNat 1)
      let vi := HFTerm.var (.ofNat 2); let vt := HFTerm.var (.ofNat 3)
      let vs := HFTerm.var (.ofNat 4); let ve := HFTerm.var (.ofNat 5)
      .ex (.ofNat 1) (.ex (.ofNat 2) (.ex (.ofNat 3) (.ex (.ofNat 4) (.ex (.ofNat 5)
        (.conj (isFormForm va) (.conj (isFormForm vs) (.conj (isVarCodeForm vi)
          (.conj (isTermForm vt) (.conj (substFormForm vi vt va vs)
            (.conj (abstFormForm vi .zero va ve) (.eq vp (qImp vs (qEx ve))))))))))))) :=
  by rfl

/-- First-order $\Sigma$-formula expressing `IsSpecAxIn` on `t`. -/
def isSpecAxForm (t : HFTerm) : HFFormula := specAxSchema.subst (.ofNat 0) t

theorem isSpecAxForm_def (t : HFTerm) :
    isSpecAxForm t = specAxSchema.subst (.ofNat 0) t := by rfl

private lemma supp_specAxSchema : specAxSchema.supp = {HFName.ofNat 0} := by
  ext a
  simp only [specAxSchema, HFFormula.supp_ex, HFFormula.supp_conj, supp_isFormForm,
    supp_isVarCodeForm, supp_isTermForm, supp_substFormForm, supp_abstFormForm, HFFormula.supp_eq,
    supp_qImp, supp_qEx, HFTerm.supp_var, HFTerm.supp_zero, Finset.mem_sdiff, Finset.mem_union,
    Finset.mem_singleton, Finset.notMem_empty, or_false]
  constructor
  · intro h
    by_contra h0
    rcases h with ⟨⟨⟨⟨⟨h, h5⟩, h4⟩, h3⟩, h2⟩, h1⟩
    simp [h0, h1, h2, h3, h4, h5] at h
  · rintro rfl
    simp [HFName.ofNat_inj]

@[simp, grind =] theorem supp_isSpecAxForm (t : HFTerm) : (isSpecAxForm t).supp = t.supp :=
  supp_subst_of_supp_eq supp_specAxSchema t

@[simp, grind =] theorem subst_isSpecAxForm (t : HFTerm) (i : HFName) (x : HFTerm) :
    (isSpecAxForm t).subst i x = isSpecAxForm (t.subst i x) :=
  subst_subst_of_supp_subset supp_specAxSchema.subset t i x

private lemma evalIn_specAxSchema {M : Type*} [HFStructure M] [IsHFModel M] (e : HFName → M) :
    specAxSchema.evalIn M e ↔ IsSpecAxIn M (e (.ofNat 0)) := by
  rw [specAxSchema_def, isSpecAxIn_def]
  simp only [HFFormula.evalIn_ex, HFFormula.evalIn_conj, evalIn_isFormForm, evalIn_isVarCodeForm,
    evalIn_isTermForm, evalIn_substFormForm, evalIn_abstFormForm, HFFormula.evalIn_eq,
    evalIn_qImp, evalIn_qEx, HFTerm.evalIn_var, HFTerm.evalIn_zero,
    Function.update_apply, HFName.ofNat_inj, Nat.reduceEqDiff, ↓reduceIte]

@[simp, grind =] theorem evalIn_isSpecAxForm {M : Type*} [HFStructure M] [IsHFModel M]
    (e : HFName → M) (t : HFTerm) :
    (isSpecAxForm t).evalIn M e ↔ IsSpecAxIn M (t.evalIn M e) := by
  rw [isSpecAxForm_def, HFFormula.evalIn_subst, evalIn_specAxSchema, Function.update_self]

private lemma isSigma_specAxSchema (extraAxiom : HFFormula) : IsSigma extraAxiom specAxSchema := by
  rw [specAxSchema_def]
  repeat' first
    | exact isSigma_isFormForm _ _ | exact isSigma_isVarCodeForm _ _
    | exact isSigma_isTermForm _ _ | exact isSigma_substFormForm _ _ _ _ _
    | exact isSigma_abstFormForm _ _ _ _ _ | exact isSigma_eq _ _ _
    | refine IsSigma.conj ?_ ?_ | refine IsSigma.ex _ ?_

/-- `isSpecAxForm t` is a $\Sigma$-formula. -/
theorem isSigma_isSpecAxForm (extraAxiom : HFFormula) (t : HFTerm) :
    IsSigma extraAxiom (isSpecAxForm t) :=
  (isSigma_specAxSchema extraAxiom).subst (.ofNat 0) t

/-! ### Part 4: Coded HF Axioms (`IsHFAxIn`, `isHFAxForm`) -/

/-- Semantic predicate asserting that `p` is the Gödel code of `(HF1)` or `(HF2)` in `M`. -/
def IsHFAxIn (M : Type*) [HFStructure M] (p : M) : Prop :=
  p = (quotFm hf1Axiom).evalIn M (fun _ ↦ HFStructure.zero) ∨
    p = (quotFm hf2Axiom).evalIn M (fun _ ↦ HFStructure.zero)

theorem isHFAxIn_def (M : Type*) [HFStructure M] (p : M) :
    IsHFAxIn M p ↔
      p = (quotFm hf1Axiom).evalIn M (fun _ ↦ HFStructure.zero) ∨
        p = (quotFm hf2Axiom).evalIn M (fun _ ↦ HFStructure.zero) := Iff.rfl

/-- Every coded HF axiom satisfies `IsFormIn M p`. -/
theorem IsHFAxIn.isFormIn {M : Type*} [HFStructure M] [IsHFModel M] {p : M}
    (hp : IsHFAxIn M p) : IsFormIn M p :=
  hp.elim (fun h ↦ h ▸ isFormIn_quotFm (fun _ ↦ HFStructure.zero) hf1Axiom)
    (fun h ↦ h ▸ isFormIn_quotFm (fun _ ↦ HFStructure.zero) hf2Axiom)

/-- In `HFSet`, `IsHFAxIn HFSet p` holds iff `p` is the Gödel code of a formula in `hfAxioms`. -/
theorem isHFAxIn_hfSet_iff {p : HFSet} :
    IsHFAxIn HFSet p ↔ ∃ F ∈ hfAxioms, p = (quotFm F).evalIn HFSet defaultEnv := by
  rw [isHFAxIn_def]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨hf1Axiom, mem_hfAxioms_iff.2 (Or.inl rfl),
        HFTerm.evalIn_eq_of_isClosed HFSet (isClosed_quotFm hf1Axiom) _ defaultEnv⟩
    · exact ⟨hf2Axiom, mem_hfAxioms_iff.2 (Or.inr rfl),
        HFTerm.evalIn_eq_of_isClosed HFSet (isClosed_quotFm hf2Axiom) _ defaultEnv⟩
  · rintro ⟨F, hF, rfl⟩
    rw [mem_hfAxioms_iff] at hF
    rcases hF with rfl | rfl
    · exact Or.inl (HFTerm.evalIn_eq_of_isClosed HFSet (isClosed_quotFm hf1Axiom) defaultEnv _)
    · exact Or.inr (HFTerm.evalIn_eq_of_isClosed HFSet (isClosed_quotFm hf2Axiom) defaultEnv _)

/-- First-order $\Sigma$-formula expressing `IsHFAxIn` on `t`. -/
def isHFAxForm (t : HFTerm) : HFFormula :=
  (HFFormula.eq t (quotFm hf1Axiom)).disj (HFFormula.eq t (quotFm hf2Axiom))

theorem isHFAxForm_def (t : HFTerm) :
    isHFAxForm t = (HFFormula.eq t (quotFm hf1Axiom)).disj (HFFormula.eq t (quotFm hf2Axiom)) :=
  by rfl

@[simp, grind =] theorem supp_isHFAxForm (t : HFTerm) : (isHFAxForm t).supp = t.supp := by
  simp [isHFAxForm_def]

@[simp, grind =] theorem subst_isHFAxForm (t : HFTerm) (i : HFName) (x : HFTerm) :
    (isHFAxForm t).subst i x = isHFAxForm (t.subst i x) := by
  simp [isHFAxForm_def,
    HFTerm.subst_eq_self_of_notMem_supp (t := quotFm hf1Axiom) (by simp) x,
    HFTerm.subst_eq_self_of_notMem_supp (t := quotFm hf2Axiom) (by simp) x]

@[simp, grind =] theorem evalIn_isHFAxForm {M : Type*} [HFStructure M] (e : HFName → M)
    (t : HFTerm) :
    (isHFAxForm t).evalIn M e ↔ IsHFAxIn M (t.evalIn M e) := by
  rw [isHFAxForm_def, isHFAxIn_def]
  simp only [HFFormula.evalIn_disj, HFFormula.evalIn_eq]
  rw [HFTerm.evalIn_eq_of_isClosed M (isClosed_quotFm hf1Axiom) e (fun _ ↦ HFStructure.zero),
    HFTerm.evalIn_eq_of_isClosed M (isClosed_quotFm hf2Axiom) e (fun _ ↦ HFStructure.zero)]

/-- `isHFAxForm t` is a $\Sigma$-formula. -/
theorem isSigma_isHFAxForm (extraAxiom : HFFormula) (t : HFTerm) :
    IsSigma extraAxiom (isHFAxForm t) :=
  (isSigma_eq extraAxiom t (quotFm hf1Axiom)).disj (isSigma_eq extraAxiom t (quotFm hf2Axiom))

/-! ### Part 5: Coded Induction Axioms (`IsIndAxIn`, `isIndAxForm`) -/

/-- Semantic predicate asserting that `p` is the Gödel code of an instance of `inductionAxioms`
in `M`. -/
def IsIndAxIn (M : Type*) [HFStructure M] (p : M) : Prop :=
  ∃ a i vx vy a0 ax ay axy b₁ b₂ ai : M,
    IsFormIn M a ∧ IsFormIn M a0 ∧ IsFormIn M ax ∧ IsFormIn M ay ∧ IsFormIn M axy ∧
    IsVarCodeIn M i ∧ IsVarCodeIn M vx ∧ IsVarCodeIn M vy ∧
    vx ≠ i ∧ vy ≠ i ∧ vy ≠ vx ∧
    AbstFormIn M vx HFStructure.zero a a ∧ AbstFormIn M vy HFStructure.zero a a ∧
    SubstFormIn M i HFStructure.zero a a0 ∧
    SubstFormIn M i vx a ax ∧ SubstFormIn M i vy a ay ∧
    SubstFormIn M i (qEatsIn vx vy) a axy ∧
    AbstFormIn M vy HFStructure.zero (qImpIn ax (qImpIn ay axy)) b₁ ∧
    AbstFormIn M vx HFStructure.zero (qAllIn b₁) b₂ ∧
    AbstFormIn M i HFStructure.zero a ai ∧
    p = qImpIn (qConjIn a0 (qAllIn b₂)) (qAllIn ai)

theorem isIndAxIn_def (M : Type*) [HFStructure M] (p : M) :
    IsIndAxIn M p ↔
      ∃ a i vx vy a0 ax ay axy b₁ b₂ ai : M,
        IsFormIn M a ∧ IsFormIn M a0 ∧ IsFormIn M ax ∧ IsFormIn M ay ∧ IsFormIn M axy ∧
        IsVarCodeIn M i ∧ IsVarCodeIn M vx ∧ IsVarCodeIn M vy ∧
        vx ≠ i ∧ vy ≠ i ∧ vy ≠ vx ∧
        AbstFormIn M vx HFStructure.zero a a ∧ AbstFormIn M vy HFStructure.zero a a ∧
        SubstFormIn M i HFStructure.zero a a0 ∧
        SubstFormIn M i vx a ax ∧ SubstFormIn M i vy a ay ∧
        SubstFormIn M i (qEatsIn vx vy) a axy ∧
        AbstFormIn M vy HFStructure.zero (qImpIn ax (qImpIn ay axy)) b₁ ∧
        AbstFormIn M vx HFStructure.zero (qAllIn b₁) b₂ ∧
        AbstFormIn M i HFStructure.zero a ai ∧
        p = qImpIn (qConjIn a0 (qAllIn b₂)) (qAllIn ai) := Iff.rfl

/-- Every coded induction axiom satisfies `IsFormIn M p`. -/
theorem IsIndAxIn.isFormIn {M : Type*} [HFStructure M] [IsHFModel M] {p : M}
    (hp : IsIndAxIn M p) : IsFormIn M p := by
  obtain ⟨_, i, vx, vy, _, _, _, _, _, _, _, ha, ha0, hax, hay, haxy,
    _, _, _, _, _, _, _, _, _, _, _, _, hb₁, hb₂, hai, rfl⟩ := hp
  exact (ha0.qConj (((hax.qImp (hay.qImp haxy)).qAll vy hb₁).qAll vx hb₂)).qImp (ha.qAll i hai)

/-- In `HFSet`, `IsIndAxIn HFSet p` holds iff `p` is the Gödel code of a formula in
`inductionAxioms`. -/
theorem isIndAxIn_hfSet_iff {p : HFSet} :
    IsIndAxIn HFSet p ↔ ∃ F ∈ inductionAxioms, p = (quotFm F).evalIn HFSet defaultEnv := by
  constructor
  · rintro ⟨a, i, vx, vy, a0, ax, ay, axy, b₁, b₂, ai, ha, _, _, _, _, hi, hvx, hvy,
      hvxi, hvyi, hvyx, habvx, habvy, ha0, hax, hay, haxy, hb₁, hb₂, hai, rfl⟩
    obtain ⟨A, rfl⟩ := isFormIn_hfSet_iff.1 ha
    obtain ⟨i', rfl⟩ := isVarCodeIn_hfSet_iff.1 hi
    obtain ⟨vx', rfl⟩ := isVarCodeIn_hfSet_iff.1 hvx
    obtain ⟨vy', rfl⟩ := isVarCodeIn_hfSet_iff.1 hvy
    have hvxi' : vx' ≠ i' := fun h ↦ hvxi (by rw [h])
    have hvyi' : vy' ≠ i' := fun h ↦ hvyi (by rw [h])
    have hvyx' : vy' ≠ vx' := fun h ↦ hvyx (by rw [h])
    have hvxA : vx' ∉ A.supp :=
      (abstFormIn_notMem_supp_iff defaultEnv vx' A).2 (by simpa using habvx)
    have hvyA : vy' ∉ A.supp :=
      (abstFormIn_notMem_supp_iff defaultEnv vy' A).2 (by simpa using habvy)
    obtain rfl : a0 = (quotFm (A.subst i' .zero)).evalIn HFSet defaultEnv :=
      ha0.unique (by simpa using substFormIn_quotFm defaultEnv A i' .zero)
    obtain rfl : ax = (quotFm (A.subst i' (.var vx'))).evalIn HFSet defaultEnv :=
      hax.unique (substFormIn_quotFm defaultEnv A i' (.var vx'))
    obtain rfl : ay = (quotFm (A.subst i' (.var vy'))).evalIn HFSet defaultEnv :=
      hay.unique (substFormIn_quotFm defaultEnv A i' (.var vy'))
    obtain rfl :
        axy = (quotFm (A.subst i' (.eats (.var vx') (.var vy')))).evalIn HFSet defaultEnv :=
      haxy.unique (by simpa [quotTerm_eats, evalIn_qEats] using
        substFormIn_quotFm defaultEnv A i' (.eats (.var vx') (.var vy')))
    let B : HFFormula :=
      (A.subst i' (.var vx')).imp
        ((A.subst i' (.var vy')).imp (A.subst i' (.eats (.var vx') (.var vy'))))
    obtain rfl : b₁ = (vquotDBFormula ∅ (B.toDB.abst vy' 0)).evalIn HFSet defaultEnv :=
      hb₁.unique (by
        have h := abstFormIn_dbFormula defaultEnv B.toDB vy' 0
        rw [← vquotFm_def, ← quotFm_def] at h
        simpa [B, quotFm_imp, evalIn_qImp] using h)
    obtain rfl :
        b₂ = (vquotDBFormula ∅ ((HFFormula.all vy' B).toDB.abst vx' 0)).evalIn HFSet defaultEnv :=
      hb₂.unique (by
        have h := abstFormIn_dbFormula defaultEnv (HFFormula.all vy' B).toDB vx' 0
        rw [← vquotFm_def, ← quotFm_def] at h
        simpa [quotFm_all, evalIn_qAll] using h)
    obtain rfl : ai = (vquotDBFormula ∅ (A.toDB.abst i' 0)).evalIn HFSet defaultEnv :=
      hai.unique (by simpa [quotFm_def, vquotFm_def] using
        abstFormIn_dbFormula defaultEnv A.toDB i' 0)
    refine ⟨((A.subst i' .zero).conj (.all vx' (.all vy' B))).imp (.all i' A),
      mem_inductionAxioms_iff.2 ⟨A, i', vx', vy', hvxA, hvxi', hvyA, hvyi', hvyx', rfl⟩,
      by simp [quotFm_imp, quotFm_conj, quotFm_all, evalIn_qImp, evalIn_qConj, evalIn_qAll]⟩
  · rintro ⟨F, hF, rfl⟩
    rw [mem_inductionAxioms_iff] at hF
    obtain ⟨A, i', vx', vy', hvx, hvxi, hvy, hvyi, hvyx, rfl⟩ := hF
    let B : HFFormula :=
      (A.subst i' (.var vx')).imp
        ((A.subst i' (.var vy')).imp (A.subst i' (.eats (.var vx') (.var vy'))))
    refine ⟨(quotFm A).evalIn HFSet defaultEnv,
      (quotTerm (.var i')).evalIn HFSet defaultEnv,
      (quotTerm (.var vx')).evalIn HFSet defaultEnv,
      (quotTerm (.var vy')).evalIn HFSet defaultEnv,
      (quotFm (A.subst i' .zero)).evalIn HFSet defaultEnv,
      (quotFm (A.subst i' (.var vx'))).evalIn HFSet defaultEnv,
      (quotFm (A.subst i' (.var vy'))).evalIn HFSet defaultEnv,
      (quotFm (A.subst i' (.eats (.var vx') (.var vy')))).evalIn HFSet defaultEnv,
      (vquotDBFormula ∅ (B.toDB.abst vy' 0)).evalIn HFSet defaultEnv,
      (vquotDBFormula ∅ ((HFFormula.all vy' B).toDB.abst vx' 0)).evalIn HFSet defaultEnv,
      (vquotDBFormula ∅ (A.toDB.abst i' 0)).evalIn HFSet defaultEnv,
      isFormIn_quotFm defaultEnv A, isFormIn_quotFm defaultEnv _,
      isFormIn_quotFm defaultEnv _, isFormIn_quotFm defaultEnv _,
      isFormIn_quotFm defaultEnv _,
      isVarCodeIn_evalIn_quotTerm_var defaultEnv i',
      isVarCodeIn_evalIn_quotTerm_var defaultEnv vx',
      isVarCodeIn_evalIn_quotTerm_var defaultEnv vy',
      fun h ↦ hvxi (by simpa using (evalIn_quotTerm_inj HFSet defaultEnv).1 h),
      fun h ↦ hvyi (by simpa using (evalIn_quotTerm_inj HFSet defaultEnv).1 h),
      fun h ↦ hvyx (by simpa using (evalIn_quotTerm_inj HFSet defaultEnv).1 h),
      by simpa using (abstFormIn_notMem_supp_iff defaultEnv vx' A).1 hvx,
      by simpa using (abstFormIn_notMem_supp_iff defaultEnv vy' A).1 hvy,
      by simpa using substFormIn_quotFm defaultEnv A i' .zero,
      substFormIn_quotFm defaultEnv A i' (.var vx'),
      substFormIn_quotFm defaultEnv A i' (.var vy'),
      by simpa [quotTerm_eats, evalIn_qEats] using
        substFormIn_quotFm defaultEnv A i' (.eats (.var vx') (.var vy')),
      by
        have h := abstFormIn_dbFormula defaultEnv B.toDB vy' 0
        rw [← vquotFm_def, ← quotFm_def] at h
        simpa [B, quotFm_imp, evalIn_qImp] using h,
      by
        have h := abstFormIn_dbFormula defaultEnv (HFFormula.all vy' B).toDB vx' 0
        rw [← vquotFm_def, ← quotFm_def] at h
        simpa [quotFm_all, evalIn_qAll] using h,
      by simpa [quotFm_def, vquotFm_def] using abstFormIn_dbFormula defaultEnv A.toDB i' 0,
      by simp [B, quotFm_imp, quotFm_conj, quotFm_all, evalIn_qImp, evalIn_qConj, evalIn_qAll]⟩

/-- Open schema formula in free variable `HFName.ofNat 0` expressing `IsIndAxIn`. -/
def indAxSchema : HFFormula :=
  let vp := HFTerm.var (.ofNat 0); let va := HFTerm.var (.ofNat 1)
  let vi := HFTerm.var (.ofNat 2); let vx := HFTerm.var (.ofNat 3)
  let vy := HFTerm.var (.ofNat 4); let va0 := HFTerm.var (.ofNat 5)
  let vax := HFTerm.var (.ofNat 6); let vay := HFTerm.var (.ofNat 7)
  let vaxy := HFTerm.var (.ofNat 8); let vb1 := HFTerm.var (.ofNat 9)
  let vb2 := HFTerm.var (.ofNat 10); let vai := HFTerm.var (.ofNat 11)
  .ex (.ofNat 1) (.ex (.ofNat 2) (.ex (.ofNat 3) (.ex (.ofNat 4) (.ex (.ofNat 5)
    (.ex (.ofNat 6) (.ex (.ofNat 7) (.ex (.ofNat 8) (.ex (.ofNat 9) (.ex (.ofNat 10)
      (.ex (.ofNat 11)
        (.conj (isFormForm va) (.conj (isFormForm va0) (.conj (isFormForm vax)
          (.conj (isFormForm vay) (.conj (isFormForm vaxy) (.conj (isVarCodeForm vi)
            (.conj (isVarCodeForm vx) (.conj (isVarCodeForm vy) (.conj (neqForm vx vi)
              (.conj (neqForm vy vi) (.conj (neqForm vy vx)
                (.conj (abstFormForm vx .zero va va) (.conj (abstFormForm vy .zero va va)
                  (.conj (substFormForm vi .zero va va0)
                    (.conj (substFormForm vi vx va vax) (.conj (substFormForm vi vy va vay)
                      (.conj (substFormForm vi (qEats vx vy) va vaxy)
                        (.conj (abstFormForm vy .zero (qImp vax (qImp vay vaxy)) vb1)
                          (.conj (abstFormForm vx .zero (qAll vb1) vb2)
                            (.conj (abstFormForm vi .zero va vai)
                              (.eq vp
                                (qImp (qConj va0 (qAll vb2))
                                  (qAll vai)))))))))))))))))))))))))))))))))

theorem indAxSchema_def :
    indAxSchema =
      let vp := HFTerm.var (.ofNat 0); let va := HFTerm.var (.ofNat 1)
      let vi := HFTerm.var (.ofNat 2); let vx := HFTerm.var (.ofNat 3)
      let vy := HFTerm.var (.ofNat 4); let va0 := HFTerm.var (.ofNat 5)
      let vax := HFTerm.var (.ofNat 6); let vay := HFTerm.var (.ofNat 7)
      let vaxy := HFTerm.var (.ofNat 8); let vb1 := HFTerm.var (.ofNat 9)
      let vb2 := HFTerm.var (.ofNat 10); let vai := HFTerm.var (.ofNat 11)
      .ex (.ofNat 1) (.ex (.ofNat 2) (.ex (.ofNat 3) (.ex (.ofNat 4) (.ex (.ofNat 5)
        (.ex (.ofNat 6) (.ex (.ofNat 7) (.ex (.ofNat 8) (.ex (.ofNat 9) (.ex (.ofNat 10)
          (.ex (.ofNat 11)
            (.conj (isFormForm va) (.conj (isFormForm va0) (.conj (isFormForm vax)
              (.conj (isFormForm vay) (.conj (isFormForm vaxy) (.conj (isVarCodeForm vi)
                (.conj (isVarCodeForm vx) (.conj (isVarCodeForm vy) (.conj (neqForm vx vi)
                  (.conj (neqForm vy vi) (.conj (neqForm vy vx)
                    (.conj (abstFormForm vx .zero va va) (.conj (abstFormForm vy .zero va va)
                      (.conj (substFormForm vi .zero va va0)
                        (.conj (substFormForm vi vx va vax) (.conj (substFormForm vi vy va vay)
                          (.conj (substFormForm vi (qEats vx vy) va vaxy)
                            (.conj (abstFormForm vy .zero (qImp vax (qImp vay vaxy)) vb1)
                              (.conj (abstFormForm vx .zero (qAll vb1) vb2)
                                (.conj (abstFormForm vi .zero va vai)
                                  (.eq vp
                                    (qImp (qConj va0 (qAll vb2))
                                      (qAll vai))))))))))))))))))))))))))))))))) :=
  by rfl

/-- First-order $\Sigma$-formula expressing `IsIndAxIn` on `t`. -/
def isIndAxForm (t : HFTerm) : HFFormula := indAxSchema.subst (.ofNat 0) t

theorem isIndAxForm_def (t : HFTerm) : isIndAxForm t = indAxSchema.subst (.ofNat 0) t := by rfl

private lemma supp_indAxSchema : indAxSchema.supp = {HFName.ofNat 0} := by
  ext a
  simp only [indAxSchema, HFFormula.supp_ex, HFFormula.supp_conj, supp_isFormForm,
    supp_isVarCodeForm, supp_neqForm, supp_abstFormForm, supp_substFormForm, supp_qEats,
    supp_qImp, supp_qAll, supp_qConj, HFFormula.supp_eq, HFTerm.supp_var, HFTerm.supp_zero,
    Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false]
  constructor
  · intro h
    by_contra h0
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h, h11⟩, h10⟩, h9⟩, h8⟩, h7⟩, h6⟩, h5⟩, h4⟩, h3⟩, h2⟩, h1⟩
    simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] at h
  · rintro rfl
    simp [HFName.ofNat_inj]

@[simp, grind =] theorem supp_isIndAxForm (t : HFTerm) : (isIndAxForm t).supp = t.supp :=
  supp_subst_of_supp_eq supp_indAxSchema t

@[simp, grind =] theorem subst_isIndAxForm (t : HFTerm) (i : HFName) (x : HFTerm) :
    (isIndAxForm t).subst i x = isIndAxForm (t.subst i x) :=
  subst_subst_of_supp_subset supp_indAxSchema.subset t i x

private lemma evalIn_indAxSchema {M : Type*} [HFStructure M] [IsHFModel M] (e : HFName → M) :
    indAxSchema.evalIn M e ↔ IsIndAxIn M (e (.ofNat 0)) := by
  rw [indAxSchema_def, isIndAxIn_def]
  simp only [HFFormula.evalIn_ex, HFFormula.evalIn_conj, evalIn_isFormForm,
    evalIn_isVarCodeForm, evalIn_neqForm, evalIn_abstFormForm, evalIn_substFormForm,
    HFFormula.evalIn_eq, evalIn_qImp, evalIn_qConj, evalIn_qAll, evalIn_qEats,
    HFTerm.evalIn_var, HFTerm.evalIn_zero,
    Function.update_apply, HFName.ofNat_inj, Nat.reduceEqDiff, ↓reduceIte]

@[simp, grind =] theorem evalIn_isIndAxForm {M : Type*} [HFStructure M] [IsHFModel M]
    (e : HFName → M) (t : HFTerm) :
    (isIndAxForm t).evalIn M e ↔ IsIndAxIn M (t.evalIn M e) := by
  rw [isIndAxForm_def, HFFormula.evalIn_subst, evalIn_indAxSchema, Function.update_self]

private lemma isSigma_indAxSchema (extraAxiom : HFFormula) : IsSigma extraAxiom indAxSchema := by
  rw [indAxSchema_def]
  repeat' first
    | exact isSigma_isFormForm _ _ | exact isSigma_isVarCodeForm _ _
    | exact isSigma_neqForm _ _ _ | exact isSigma_abstFormForm _ _ _ _ _
    | exact isSigma_substFormForm _ _ _ _ _ | exact isSigma_eq _ _ _
    | refine IsSigma.conj ?_ ?_ | refine IsSigma.ex _ ?_

/-- `isIndAxForm t` is a $\Sigma$-formula. -/
theorem isSigma_isIndAxForm (extraAxiom : HFFormula) (t : HFTerm) :
    IsSigma extraAxiom (isIndAxForm t) :=
  (isSigma_indAxSchema extraAxiom).subst (.ofNat 0) t

/-! ### Part 6: Coded Extra Axiom (`IsExtraAxIn`, `isExtraAxForm`) -/

/-- Semantic predicate asserting that `p` is the Gödel code of `extraAxiom` in `M`. -/
def IsExtraAxIn (extraAxiom : HFFormula) (M : Type*) [HFStructure M] (p : M) : Prop :=
  p = (quotFm extraAxiom).evalIn M (fun _ ↦ HFStructure.zero)

theorem isExtraAxIn_def (extraAxiom : HFFormula) (M : Type*) [HFStructure M] (p : M) :
    IsExtraAxIn extraAxiom M p ↔ p = (quotFm extraAxiom).evalIn M (fun _ ↦ HFStructure.zero) :=
  Iff.rfl

/-- Every coded extra axiom satisfies `IsFormIn M p`. -/
theorem IsExtraAxIn.isFormIn {M : Type*} [HFStructure M] [IsHFModel M] {extraAxiom : HFFormula}
    {p : M} (hp : IsExtraAxIn extraAxiom M p) : IsFormIn M p :=
  hp ▸ isFormIn_quotFm (fun _ ↦ HFStructure.zero) extraAxiom

/-- In `HFSet`, `IsExtraAxIn extraAxiom HFSet p` holds iff `p` is the Gödel code of
`extraAxiom`. -/
theorem isExtraAxIn_hfSet_iff {extraAxiom : HFFormula} {p : HFSet} :
    IsExtraAxIn extraAxiom HFSet p ↔ p = (quotFm extraAxiom).evalIn HFSet defaultEnv := by
  rw [isExtraAxIn_def,
    HFTerm.evalIn_eq_of_isClosed HFSet (isClosed_quotFm extraAxiom) _ defaultEnv]

/-- First-order $\Sigma$-formula expressing `IsExtraAxIn extraAxiom` on `t`. -/
def isExtraAxForm (extraAxiom : HFFormula) (t : HFTerm) : HFFormula :=
  .eq t (quotFm extraAxiom)

theorem isExtraAxForm_def (extraAxiom : HFFormula) (t : HFTerm) :
    isExtraAxForm extraAxiom t = .eq t (quotFm extraAxiom) := by rfl

@[simp, grind =] theorem supp_isExtraAxForm (extraAxiom : HFFormula) (t : HFTerm) :
    (isExtraAxForm extraAxiom t).supp = t.supp := by
  simp [isExtraAxForm_def]

@[simp, grind =] theorem subst_isExtraAxForm (extraAxiom : HFFormula) (t : HFTerm)
    (i : HFName) (x : HFTerm) :
    (isExtraAxForm extraAxiom t).subst i x = isExtraAxForm extraAxiom (t.subst i x) := by
  simp [isExtraAxForm_def,
    HFTerm.subst_eq_self_of_notMem_supp (t := quotFm extraAxiom) (by simp) x]

@[simp, grind =] theorem evalIn_isExtraAxForm {M : Type*} [HFStructure M] (e : HFName → M)
    (extraAxiom : HFFormula) (t : HFTerm) :
    (isExtraAxForm extraAxiom t).evalIn M e ↔ IsExtraAxIn extraAxiom M (t.evalIn M e) := by
  rw [isExtraAxForm_def, isExtraAxIn_def, HFFormula.evalIn_eq,
    HFTerm.evalIn_eq_of_isClosed M (isClosed_quotFm extraAxiom) e (fun _ ↦ HFStructure.zero)]

/-- `isExtraAxForm extraAxiom t` is a $\Sigma$-formula relative to any `outerExtra`. -/
theorem isSigma_isExtraAxForm (outerExtra extraAxiom : HFFormula) (t : HFTerm) :
    IsSigma outerExtra (isExtraAxForm extraAxiom t) :=
  isSigma_eq outerExtra t (quotFm extraAxiom)

/-! ### Part 7: Combined Coded Axiom Predicate (`IsAxiomIn`, `isAxiomForm`) -/

/-- Semantic predicate asserting that `p` is the Gödel code of any axiom of `HFThm extraAxiom`
in `M`. -/
def IsAxiomIn (extraAxiom : HFFormula) (M : Type*) [HFStructure M] (p : M) : Prop :=
  IsExtraAxIn extraAxiom M p ∨ IsBoolAxIn M p ∨ IsEqAxIn M p ∨
    IsSpecAxIn M p ∨ IsHFAxIn M p ∨ IsIndAxIn M p

theorem isAxiomIn_def (extraAxiom : HFFormula) (M : Type*) [HFStructure M] (p : M) :
    IsAxiomIn extraAxiom M p ↔
      IsExtraAxIn extraAxiom M p ∨ IsBoolAxIn M p ∨ IsEqAxIn M p ∨
        IsSpecAxIn M p ∨ IsHFAxIn M p ∨ IsIndAxIn M p := Iff.rfl

/-- Every coded axiom satisfies `IsFormIn M p`. -/
theorem IsAxiomIn.isFormIn {M : Type*} [HFStructure M] [IsHFModel M] {extraAxiom : HFFormula}
    {p : M} (hp : IsAxiomIn extraAxiom M p) : IsFormIn M p := by
  rcases hp with h | h | h | h | h | h
  · exact h.isFormIn
  · exact h.isFormIn
  · exact h.isFormIn
  · exact h.isFormIn
  · exact h.isFormIn
  · exact h.isFormIn

/-- In `HFSet`, `IsAxiomIn extraAxiom HFSet p` holds iff `p` is the Gödel code of an axiom of
`HFThm extraAxiom`. -/
theorem isAxiomIn_hfSet_iff {extraAxiom : HFFormula} {p : HFSet} :
    IsAxiomIn extraAxiom HFSet p ↔
      ∃ F : HFFormula,
        (F = extraAxiom ∨ F ∈ booleanAxioms ∨ F ∈ equalityAxioms ∨
          F ∈ specialAxioms ∨ F ∈ hfAxioms ∨ F ∈ inductionAxioms) ∧
        p = (quotFm F).evalIn HFSet defaultEnv := by
  rw [isAxiomIn_def, isExtraAxIn_hfSet_iff, isBoolAxIn_hfSet_iff, isEqAxIn_hfSet_iff,
    isSpecAxIn_hfSet_iff, isHFAxIn_hfSet_iff, isIndAxIn_hfSet_iff]
  constructor
  · rintro (rfl | ⟨F, hF, rfl⟩ | ⟨F, hF, rfl⟩ | ⟨F, hF, rfl⟩ | ⟨F, hF, rfl⟩ | ⟨F, hF, rfl⟩)
    · exact ⟨extraAxiom, Or.inl rfl, rfl⟩
    · exact ⟨F, Or.inr (Or.inl hF), rfl⟩
    · exact ⟨F, Or.inr (Or.inr (Or.inl hF)), rfl⟩
    · exact ⟨F, Or.inr (Or.inr (Or.inr (Or.inl hF))), rfl⟩
    · exact ⟨F, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hF)))), rfl⟩
    · exact ⟨F, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hF)))), rfl⟩
  · rintro ⟨F, rfl | hF | hF | hF | hF | hF, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨F, hF, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨F, hF, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨F, hF, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨F, hF, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨F, hF, rfl⟩))))

/-- First-order $\Sigma$-formula expressing `IsAxiomIn extraAxiom` on `t`. -/
def isAxiomForm (extraAxiom : HFFormula) (t : HFTerm) : HFFormula :=
  (isExtraAxForm extraAxiom t).disj ((isBoolAxForm t).disj ((isEqAxForm t).disj
    ((isSpecAxForm t).disj ((isHFAxForm t).disj (isIndAxForm t)))))

theorem isAxiomForm_def (extraAxiom : HFFormula) (t : HFTerm) :
    isAxiomForm extraAxiom t =
      (isExtraAxForm extraAxiom t).disj ((isBoolAxForm t).disj ((isEqAxForm t).disj
        ((isSpecAxForm t).disj ((isHFAxForm t).disj (isIndAxForm t))))) := by rfl

@[simp, grind =] theorem supp_isAxiomForm (extraAxiom : HFFormula) (t : HFTerm) :
    (isAxiomForm extraAxiom t).supp = t.supp := by
  ext a
  simp [isAxiomForm_def]

@[simp, grind =] theorem subst_isAxiomForm (extraAxiom : HFFormula) (t : HFTerm)
    (i : HFName) (x : HFTerm) :
    (isAxiomForm extraAxiom t).subst i x = isAxiomForm extraAxiom (t.subst i x) := by
  simp [isAxiomForm_def]

@[simp, grind =] theorem evalIn_isAxiomForm {M : Type*} [HFStructure M] [IsHFModel M]
    (e : HFName → M) (extraAxiom : HFFormula) (t : HFTerm) :
    (isAxiomForm extraAxiom t).evalIn M e ↔ IsAxiomIn extraAxiom M (t.evalIn M e) := by
  simp [isAxiomForm_def, isAxiomIn_def]

/-- `isAxiomForm extraAxiom t` is a $\Sigma$-formula relative to any `outerExtra`. -/
theorem isSigma_isAxiomForm (outerExtra extraAxiom : HFFormula) (t : HFTerm) :
    IsSigma outerExtra (isAxiomForm extraAxiom t) := by
  rw [isAxiomForm_def]
  exact (isSigma_isExtraAxForm outerExtra extraAxiom t).disj
    ((isSigma_isBoolAxForm outerExtra t).disj ((isSigma_isEqAxForm outerExtra t).disj
      ((isSigma_isSpecAxForm outerExtra t).disj ((isSigma_isHFAxForm outerExtra t).disj
        (isSigma_isIndAxForm outerExtra t)))))

end Papers.arxiv_2104_14260
