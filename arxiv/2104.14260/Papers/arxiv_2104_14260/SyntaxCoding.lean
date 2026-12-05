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
# Gödel Coding, Pseudo-Coding, and Syntactic Predicates for HF Syntax

This module formalizes Gödel coding (`quotTerm`, `quotFm`), Świerczkowski's variable-preserving
pseudo-coding (`vquotTerm`, `vquotFm`), and the dual semantic/first-order syntactic predicates
(`IsVarCodeIn` / `isVarCodeForm`, `IsConstTermIn` / `isConstTermForm`, `AbstTermIn` /
`abstTermForm`, `AbstFormIn` / `abstFormForm`, `MakeFormIn` / `makeFormForm`, `IsTermIn` /
`isTermForm`, and `IsFormIn` / `isFormForm`) for Lawrence C. Paulson's formalization of Gödel's
incompleteness theorems over hereditarily finite sets (`arXiv:2104.14260v1`).

## Main declarations

* `Papers.arxiv_2104_14260.qBVar`, `Papers.arxiv_2104_14260.qEats`,
  `Papers.arxiv_2104_14260.qMem`, `Papers.arxiv_2104_14260.qEq`,
  `Papers.arxiv_2104_14260.qDisj`, `Papers.arxiv_2104_14260.qNeg`,
  `Papers.arxiv_2104_14260.qEx` (and `*In` counterparts): coded syntax constructors.
* `Papers.arxiv_2104_14260.vquotTerm`, `Papers.arxiv_2104_14260.quotTerm`,
  `Papers.arxiv_2104_14260.vquotFm`, `Papers.arxiv_2104_14260.quotFm`: pseudo-coding and
  Gödel quoting with support, groundness, and model-evaluation injectivity laws.
* `Papers.arxiv_2104_14260.IsVarCodeIn`, `Papers.arxiv_2104_14260.isVarCodeForm`,
  `Papers.arxiv_2104_14260.IsConstTermIn`, `Papers.arxiv_2104_14260.isConstTermForm`:
  variable codes and constant-term codes.
* `Papers.arxiv_2104_14260.AbstTermIn`, `Papers.arxiv_2104_14260.abstTermForm`,
  `Papers.arxiv_2104_14260.AbstFormIn`, `Papers.arxiv_2104_14260.abstFormForm`:
  internal de Bruijn abstraction predicates (`AbstForm` / `AbstFormP`), uniqueness, and exact
  agreement with `DBTerm.abst` and `DBFormula.abst`.
* `Papers.arxiv_2104_14260.MakeFormIn`, `Papers.arxiv_2104_14260.makeFormForm`,
  `Papers.arxiv_2104_14260.IsTermIn`, `Papers.arxiv_2104_14260.isTermForm`,
  `Papers.arxiv_2104_14260.IsFormIn`, `Papers.arxiv_2104_14260.isFormForm`:
  formula-step construction (`MakeForm` / `MakeFormP`) and well-formed term/formula codes.

## Source correspondence

* `logic-paper.tex`: Section 2 (lines 208--218), Section 4
  (lines 430--474), Section 6 (lines 578--625), and Section 7 (lines 723--750).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14260

/-! ### Part 1: Coded Syntax Constructors (`q*` on `HFTerm` and `q*In` in `[HFStructure M]`) -/

/-- Coded de Bruijn bound-variable constructor `⟨0, n⟩` on `HFTerm`. -/
def qBVar (n : HFTerm) : HFTerm := HFTerm.pair .zero n
theorem qBVar_def (n : HFTerm) : qBVar n = HFTerm.pair .zero n := by rfl

/-- Coded augmentation constructor `⟨1, t₁, t₂⟩` on `HFTerm`. -/
def qEats (t₁ t₂ : HFTerm) : HFTerm := HFTerm.tuple3 (.ofNat 1) t₁ t₂
theorem qEats_def (t₁ t₂ : HFTerm) : qEats t₁ t₂ = HFTerm.tuple3 (.ofNat 1) t₁ t₂ := by rfl

/-- Coded membership constructor `⟨2, t₁, t₂⟩` on `HFTerm`. -/
def qMem (t₁ t₂ : HFTerm) : HFTerm := HFTerm.tuple3 (.ofNat 2) t₁ t₂
theorem qMem_def (t₁ t₂ : HFTerm) : qMem t₁ t₂ = HFTerm.tuple3 (.ofNat 2) t₁ t₂ := by rfl

/-- Coded equality constructor `⟨3, t₁, t₂⟩` on `HFTerm`. -/
def qEq (t₁ t₂ : HFTerm) : HFTerm := HFTerm.tuple3 (.ofNat 3) t₁ t₂
theorem qEq_def (t₁ t₂ : HFTerm) : qEq t₁ t₂ = HFTerm.tuple3 (.ofNat 3) t₁ t₂ := by rfl

/-- Coded disjunction constructor `⟨4, u, w⟩` on `HFTerm`. -/
def qDisj (u w : HFTerm) : HFTerm := HFTerm.tuple3 (.ofNat 4) u w
theorem qDisj_def (u w : HFTerm) : qDisj u w = HFTerm.tuple3 (.ofNat 4) u w := by rfl

/-- Coded negation constructor `⟨5, u⟩` on `HFTerm`. -/
def qNeg (u : HFTerm) : HFTerm := HFTerm.pair (.ofNat 5) u
theorem qNeg_def (u : HFTerm) : qNeg u = HFTerm.pair (.ofNat 5) u := by rfl

/-- Coded existential constructor `⟨6, u'⟩` on `HFTerm`. -/
def qEx (u' : HFTerm) : HFTerm := HFTerm.pair (.ofNat 6) u'
theorem qEx_def (u' : HFTerm) : qEx u' = HFTerm.pair (.ofNat 6) u' := by rfl

/-- Coded successor term constructor `qEats t t`. -/
def qSucc (t : HFTerm) : HFTerm := qEats t t
theorem qSucc_def (t : HFTerm) : qSucc t = qEats t t := by rfl

/-- Coded singleton term constructor `qEats 0 t`. -/
def qSingleton (t : HFTerm) : HFTerm := qEats .zero t
theorem qSingleton_def (t : HFTerm) : qSingleton t = qEats .zero t := by rfl

/-- Coded unordered-pair term constructor `qEats (qSingleton t) u`. -/
def qUpair (t u : HFTerm) : HFTerm := qEats (qSingleton t) u
theorem qUpair_def (t u : HFTerm) : qUpair t u = qEats (qSingleton t) u := by rfl

/-- Coded Kuratowski ordered-pair term constructor. -/
def qPair (t u : HFTerm) : HFTerm := qUpair (qSingleton t) (qUpair t u)
theorem qPair_def (t u : HFTerm) : qPair t u = qUpair (qSingleton t) (qUpair t u) := by rfl

/-- Coded Kuratowski ordered-triple term constructor. -/
def qTuple3 (t u v : HFTerm) : HFTerm := qPair t (qPair u v)
theorem qTuple3_def (t u v : HFTerm) : qTuple3 t u v = qPair t (qPair u v) := by rfl

/-- Coded truth constant `qEq 0 0`. -/
def qTru : HFTerm := qEq .zero .zero
theorem qTru_def : qTru = qEq .zero .zero := by rfl

/-- Coded falsity constant `qNeg qTru`. -/
def qFls : HFTerm := qNeg qTru
theorem qFls_def : qFls = qNeg qTru := by rfl

/-- Coded implication constructor `qDisj (qNeg u) w`. -/
def qImp (u w : HFTerm) : HFTerm := qDisj (qNeg u) w
theorem qImp_def (u w : HFTerm) : qImp u w = qDisj (qNeg u) w := by rfl

/-- Coded conjunction constructor `qNeg (qDisj (qNeg u) (qNeg w))`. -/
def qConj (u w : HFTerm) : HFTerm := qNeg (qDisj (qNeg u) (qNeg w))
theorem qConj_def (u w : HFTerm) : qConj u w = qNeg (qDisj (qNeg u) (qNeg w)) := by rfl

/-- Coded biconditional constructor `qConj (qImp u w) (qImp w u)`. -/
def qIff (u w : HFTerm) : HFTerm := qConj (qImp u w) (qImp w u)
theorem qIff_def (u w : HFTerm) : qIff u w = qConj (qImp u w) (qImp w u) := by rfl

/-- Coded universal-quantifier constructor `qNeg (qEx (qNeg u'))`. -/
def qAll (u' : HFTerm) : HFTerm := qNeg (qEx (qNeg u'))
theorem qAll_def (u' : HFTerm) : qAll u' = qNeg (qEx (qNeg u')) := by rfl

/-- Coded subset formula constructor `qAll (qImp (qMem (qBVar 0) t) (qMem (qBVar 0) u))`. -/
def qSubset (t u : HFTerm) : HFTerm := qAll (qImp (qMem (qBVar .zero) t) (qMem (qBVar .zero) u))
theorem qSubset_def (t u : HFTerm) :
    qSubset t u = qAll (qImp (qMem (qBVar .zero) t) (qMem (qBVar .zero) u)) := by rfl

@[simp, grind =] theorem supp_qBVar (n : HFTerm) : (qBVar n).supp = n.supp := by simp [qBVar]
@[simp, grind =] theorem supp_qEats (t₁ t₂ : HFTerm) : (qEats t₁ t₂).supp = t₁.supp ∪ t₂.supp := by
  simp [qEats]
@[simp, grind =] theorem supp_qMem (t₁ t₂ : HFTerm) : (qMem t₁ t₂).supp = t₁.supp ∪ t₂.supp := by
  simp [qMem]
@[simp, grind =] theorem supp_qEq (t₁ t₂ : HFTerm) : (qEq t₁ t₂).supp = t₁.supp ∪ t₂.supp := by
  simp [qEq]
@[simp, grind =] theorem supp_qDisj (u w : HFTerm) : (qDisj u w).supp = u.supp ∪ w.supp := by
  simp [qDisj]
@[simp, grind =] theorem supp_qNeg (u : HFTerm) : (qNeg u).supp = u.supp := by simp [qNeg]
@[simp, grind =] theorem supp_qEx (u' : HFTerm) : (qEx u').supp = u'.supp := by simp [qEx]
@[simp, grind =] theorem supp_qSucc (t : HFTerm) : (qSucc t).supp = t.supp := by simp [qSucc]
@[simp, grind =] theorem supp_qSingleton (t : HFTerm) : (qSingleton t).supp = t.supp := by
  simp [qSingleton]
@[simp, grind =] theorem supp_qUpair (t u : HFTerm) : (qUpair t u).supp = t.supp ∪ u.supp := by
  simp [qUpair]
@[simp, grind =] theorem supp_qPair (t u : HFTerm) : (qPair t u).supp = t.supp ∪ u.supp := by
  ext; simp [qPair]
@[simp, grind =] theorem supp_qTuple3 (t u v : HFTerm) :
    (qTuple3 t u v).supp = t.supp ∪ u.supp ∪ v.supp := by simp [qTuple3, Finset.union_assoc]
@[simp, grind =] theorem supp_qTru : qTru.supp = ∅ := by simp [qTru]
@[simp, grind =] theorem supp_qFls : qFls.supp = ∅ := by simp [qFls]
@[simp, grind =] theorem supp_qImp (u w : HFTerm) : (qImp u w).supp = u.supp ∪ w.supp := by
  simp [qImp]
@[simp, grind =] theorem supp_qConj (u w : HFTerm) : (qConj u w).supp = u.supp ∪ w.supp := by
  simp [qConj]
@[simp, grind =] theorem supp_qIff (u w : HFTerm) : (qIff u w).supp = u.supp ∪ w.supp := by
  ext; simp [qIff]
@[simp, grind =] theorem supp_qAll (u' : HFTerm) : (qAll u').supp = u'.supp := by simp [qAll]
@[simp, grind =] theorem supp_qSubset (t u : HFTerm) : (qSubset t u).supp = t.supp ∪ u.supp := by
  simp [qSubset]

@[simp, grind =] theorem subst_qBVar (n : HFTerm) (i : HFName) (x : HFTerm) :
    (qBVar n).subst i x = qBVar (n.subst i x) := by simp [qBVar]
@[simp, grind =] theorem subst_qEats (t₁ t₂ : HFTerm) (i : HFName) (x : HFTerm) :
    (qEats t₁ t₂).subst i x = qEats (t₁.subst i x) (t₂.subst i x) := by simp [qEats]
@[simp, grind =] theorem subst_qMem (t₁ t₂ : HFTerm) (i : HFName) (x : HFTerm) :
    (qMem t₁ t₂).subst i x = qMem (t₁.subst i x) (t₂.subst i x) := by simp [qMem]
@[simp, grind =] theorem subst_qEq (t₁ t₂ : HFTerm) (i : HFName) (x : HFTerm) :
    (qEq t₁ t₂).subst i x = qEq (t₁.subst i x) (t₂.subst i x) := by simp [qEq]
@[simp, grind =] theorem subst_qDisj (u w : HFTerm) (i : HFName) (x : HFTerm) :
    (qDisj u w).subst i x = qDisj (u.subst i x) (w.subst i x) := by simp [qDisj]
@[simp, grind =] theorem subst_qNeg (u : HFTerm) (i : HFName) (x : HFTerm) :
    (qNeg u).subst i x = qNeg (u.subst i x) := by simp [qNeg]
@[simp, grind =] theorem subst_qEx (u' : HFTerm) (i : HFName) (x : HFTerm) :
    (qEx u').subst i x = qEx (u'.subst i x) := by simp [qEx]
@[simp, grind =] theorem subst_qSucc (t : HFTerm) (i : HFName) (x : HFTerm) :
    (qSucc t).subst i x = qSucc (t.subst i x) := by simp [qSucc]
@[simp, grind =] theorem subst_qSingleton (t : HFTerm) (i : HFName) (x : HFTerm) :
    (qSingleton t).subst i x = qSingleton (t.subst i x) := by simp [qSingleton]
@[simp, grind =] theorem subst_qUpair (t u : HFTerm) (i : HFName) (x : HFTerm) :
    (qUpair t u).subst i x = qUpair (t.subst i x) (u.subst i x) := by simp [qUpair]
@[simp, grind =] theorem subst_qPair (t u : HFTerm) (i : HFName) (x : HFTerm) :
    (qPair t u).subst i x = qPair (t.subst i x) (u.subst i x) := by simp [qPair]
@[simp, grind =] theorem subst_qTuple3 (t u v : HFTerm) (i : HFName) (x : HFTerm) :
    (qTuple3 t u v).subst i x = qTuple3 (t.subst i x) (u.subst i x) (v.subst i x) := by
  simp [qTuple3]
@[simp, grind =] theorem subst_qTru (i : HFName) (x : HFTerm) : qTru.subst i x = qTru := by
  simp [qTru]
@[simp, grind =] theorem subst_qFls (i : HFName) (x : HFTerm) : qFls.subst i x = qFls := by
  simp [qFls]
@[simp, grind =] theorem subst_qImp (u w : HFTerm) (i : HFName) (x : HFTerm) :
    (qImp u w).subst i x = qImp (u.subst i x) (w.subst i x) := by simp [qImp]
@[simp, grind =] theorem subst_qConj (u w : HFTerm) (i : HFName) (x : HFTerm) :
    (qConj u w).subst i x = qConj (u.subst i x) (w.subst i x) := by simp [qConj]
@[simp, grind =] theorem subst_qIff (u w : HFTerm) (i : HFName) (x : HFTerm) :
    (qIff u w).subst i x = qIff (u.subst i x) (w.subst i x) := by simp [qIff]
@[simp, grind =] theorem subst_qAll (u' : HFTerm) (i : HFName) (x : HFTerm) :
    (qAll u').subst i x = qAll (u'.subst i x) := by simp [qAll]
@[simp, grind =] theorem subst_qSubset (t u : HFTerm) (i : HFName) (x : HFTerm) :
    (qSubset t u).subst i x = qSubset (t.subst i x) (u.subst i x) := by simp [qSubset]

/-- Model-level coded bound-variable constructor `⟨0, n⟩` in `M`. -/
def qBVarIn {M : Type*} [HFStructure M] (n : M) : M := pairIn HFStructure.zero n
theorem qBVarIn_def {M : Type*} [HFStructure M] (n : M) :
    qBVarIn n = pairIn HFStructure.zero n := by rfl

/-- Model-level coded augmentation constructor `⟨1, t₁, t₂⟩` in `M`. -/
def qEatsIn {M : Type*} [HFStructure M] (t₁ t₂ : M) : M := tuple3In (ofNatIn M 1) t₁ t₂
theorem qEatsIn_def {M : Type*} [HFStructure M] (t₁ t₂ : M) :
    qEatsIn t₁ t₂ = tuple3In (ofNatIn M 1) t₁ t₂ := by rfl

/-- Model-level coded membership constructor `⟨2, t₁, t₂⟩` in `M`. -/
def qMemIn {M : Type*} [HFStructure M] (t₁ t₂ : M) : M := tuple3In (ofNatIn M 2) t₁ t₂
theorem qMemIn_def {M : Type*} [HFStructure M] (t₁ t₂ : M) :
    qMemIn t₁ t₂ = tuple3In (ofNatIn M 2) t₁ t₂ := by rfl

/-- Model-level coded equality constructor `⟨3, t₁, t₂⟩` in `M`. -/
def qEqIn {M : Type*} [HFStructure M] (t₁ t₂ : M) : M := tuple3In (ofNatIn M 3) t₁ t₂
theorem qEqIn_def {M : Type*} [HFStructure M] (t₁ t₂ : M) :
    qEqIn t₁ t₂ = tuple3In (ofNatIn M 3) t₁ t₂ := by rfl

/-- Model-level coded disjunction constructor `⟨4, u, w⟩` in `M`. -/
def qDisjIn {M : Type*} [HFStructure M] (u w : M) : M := tuple3In (ofNatIn M 4) u w
theorem qDisjIn_def {M : Type*} [HFStructure M] (u w : M) :
    qDisjIn u w = tuple3In (ofNatIn M 4) u w := by rfl

/-- Model-level coded negation constructor `⟨5, u⟩` in `M`. -/
def qNegIn {M : Type*} [HFStructure M] (u : M) : M := pairIn (ofNatIn M 5) u
theorem qNegIn_def {M : Type*} [HFStructure M] (u : M) :
    qNegIn u = pairIn (ofNatIn M 5) u := by rfl

/-- Model-level coded existential constructor `⟨6, u'⟩` in `M`. -/
def qExIn {M : Type*} [HFStructure M] (u' : M) : M := pairIn (ofNatIn M 6) u'
theorem qExIn_def {M : Type*} [HFStructure M] (u' : M) :
    qExIn u' = pairIn (ofNatIn M 6) u' := by rfl

/-- Model-level coded successor constructor in `M`. -/
def qSuccIn {M : Type*} [HFStructure M] (t : M) : M := qEatsIn t t
theorem qSuccIn_def {M : Type*} [HFStructure M] (t : M) : qSuccIn t = qEatsIn t t := by rfl

/-- Model-level coded singleton constructor in `M`. -/
def qSingletonIn {M : Type*} [HFStructure M] (t : M) : M := qEatsIn HFStructure.zero t
theorem qSingletonIn_def {M : Type*} [HFStructure M] (t : M) :
    qSingletonIn t = qEatsIn HFStructure.zero t := by rfl

/-- Model-level coded unordered-pair constructor in `M`. -/
def qUpairIn {M : Type*} [HFStructure M] (t u : M) : M := qEatsIn (qSingletonIn t) u
theorem qUpairIn_def {M : Type*} [HFStructure M] (t u : M) :
    qUpairIn t u = qEatsIn (qSingletonIn t) u := by rfl

/-- Model-level coded Kuratowski pair constructor in `M`. -/
def qPairIn {M : Type*} [HFStructure M] (t u : M) : M := qUpairIn (qSingletonIn t) (qUpairIn t u)
theorem qPairIn_def {M : Type*} [HFStructure M] (t u : M) :
    qPairIn t u = qUpairIn (qSingletonIn t) (qUpairIn t u) := by rfl

/-- Model-level coded Kuratowski triple constructor in `M`. -/
def qTuple3In {M : Type*} [HFStructure M] (t u v : M) : M := qPairIn t (qPairIn u v)
theorem qTuple3In_def {M : Type*} [HFStructure M] (t u v : M) :
    qTuple3In t u v = qPairIn t (qPairIn u v) := by rfl

/-- Model-level coded truth constant in `M`. -/
def qTruIn (M : Type*) [HFStructure M] : M := qEqIn HFStructure.zero HFStructure.zero
theorem qTruIn_def (M : Type*) [HFStructure M] :
    qTruIn M = qEqIn HFStructure.zero HFStructure.zero := by rfl

/-- Model-level coded falsity constant in `M`. -/
def qFlsIn (M : Type*) [HFStructure M] : M := qNegIn (qTruIn M)
theorem qFlsIn_def (M : Type*) [HFStructure M] : qFlsIn M = qNegIn (qTruIn M) := by rfl

/-- Model-level coded implication constructor in `M`. -/
def qImpIn {M : Type*} [HFStructure M] (u w : M) : M := qDisjIn (qNegIn u) w
theorem qImpIn_def {M : Type*} [HFStructure M] (u w : M) : qImpIn u w = qDisjIn (qNegIn u) w := by
  rfl

/-- Model-level coded conjunction constructor in `M`. -/
def qConjIn {M : Type*} [HFStructure M] (u w : M) : M := qNegIn (qDisjIn (qNegIn u) (qNegIn w))
theorem qConjIn_def {M : Type*} [HFStructure M] (u w : M) :
    qConjIn u w = qNegIn (qDisjIn (qNegIn u) (qNegIn w)) := by rfl

/-- Model-level coded biconditional constructor in `M`. -/
def qIffIn {M : Type*} [HFStructure M] (u w : M) : M := qConjIn (qImpIn u w) (qImpIn w u)
theorem qIffIn_def {M : Type*} [HFStructure M] (u w : M) :
    qIffIn u w = qConjIn (qImpIn u w) (qImpIn w u) := by rfl

/-- Model-level coded universal-quantifier constructor in `M`. -/
def qAllIn {M : Type*} [HFStructure M] (u' : M) : M := qNegIn (qExIn (qNegIn u'))
theorem qAllIn_def {M : Type*} [HFStructure M] (u' : M) :
    qAllIn u' = qNegIn (qExIn (qNegIn u')) := by rfl

/-- Model-level coded subset constructor in `M`. -/
def qSubsetIn {M : Type*} [HFStructure M] (t u : M) : M :=
  qAllIn (qImpIn (qMemIn (qBVarIn HFStructure.zero) t) (qMemIn (qBVarIn HFStructure.zero) u))
theorem qSubsetIn_def {M : Type*} [HFStructure M] (t u : M) :
    qSubsetIn t u = qAllIn
      (qImpIn (qMemIn (qBVarIn HFStructure.zero) t) (qMemIn (qBVarIn HFStructure.zero) u)) := by
  rfl

section EvalCodedBridges
variable (M : Type*) [HFStructure M] (e : HFName → M)

@[simp, grind =] theorem evalIn_qBVar (n : HFTerm) :
    (qBVar n).evalIn M e = qBVarIn (n.evalIn M e) := by simp [qBVar, qBVarIn]
@[simp, grind =] theorem evalIn_qEats (t₁ t₂ : HFTerm) :
    (qEats t₁ t₂).evalIn M e = qEatsIn (t₁.evalIn M e) (t₂.evalIn M e) := by
  rw [qEats_def, HFTerm.evalIn_tuple3, HFTerm.evalIn_ofNat, qEatsIn_def]
@[simp, grind =] theorem evalIn_qMem (t₁ t₂ : HFTerm) :
    (qMem t₁ t₂).evalIn M e = qMemIn (t₁.evalIn M e) (t₂.evalIn M e) := by
  rw [qMem_def, HFTerm.evalIn_tuple3, HFTerm.evalIn_ofNat, qMemIn_def]
@[simp, grind =] theorem evalIn_qEq (t₁ t₂ : HFTerm) :
    (qEq t₁ t₂).evalIn M e = qEqIn (t₁.evalIn M e) (t₂.evalIn M e) := by
  rw [qEq_def, HFTerm.evalIn_tuple3, HFTerm.evalIn_ofNat, qEqIn_def]
@[simp, grind =] theorem evalIn_qDisj (u w : HFTerm) :
    (qDisj u w).evalIn M e = qDisjIn (u.evalIn M e) (w.evalIn M e) := by
  rw [qDisj_def, HFTerm.evalIn_tuple3, HFTerm.evalIn_ofNat, qDisjIn_def]
@[simp, grind =] theorem evalIn_qNeg (u : HFTerm) :
    (qNeg u).evalIn M e = qNegIn (u.evalIn M e) := by
  rw [qNeg_def, HFTerm.evalIn_pair, HFTerm.evalIn_ofNat, qNegIn_def]
@[simp, grind =] theorem evalIn_qEx (u' : HFTerm) :
    (qEx u').evalIn M e = qExIn (u'.evalIn M e) := by
  rw [qEx_def, HFTerm.evalIn_pair, HFTerm.evalIn_ofNat, qExIn_def]
@[simp, grind =] theorem evalIn_qSucc (t : HFTerm) :
    (qSucc t).evalIn M e = qSuccIn (t.evalIn M e) := by simp [qSucc, qSuccIn]
@[simp, grind =] theorem evalIn_qSingleton (t : HFTerm) :
    (qSingleton t).evalIn M e = qSingletonIn (t.evalIn M e) := by simp [qSingleton, qSingletonIn]
@[simp, grind =] theorem evalIn_qUpair (t u : HFTerm) :
    (qUpair t u).evalIn M e = qUpairIn (t.evalIn M e) (u.evalIn M e) := by simp [qUpair, qUpairIn]
@[simp, grind =] theorem evalIn_qPair (t u : HFTerm) :
    (qPair t u).evalIn M e = qPairIn (t.evalIn M e) (u.evalIn M e) := by simp [qPair, qPairIn]
@[simp, grind =] theorem evalIn_qTuple3 (t u v : HFTerm) :
    (qTuple3 t u v).evalIn M e = qTuple3In (t.evalIn M e) (u.evalIn M e) (v.evalIn M e) := by
  simp [qTuple3, qTuple3In]
@[simp, grind =] theorem evalIn_qTru : qTru.evalIn M e = qTruIn M := by simp [qTru, qTruIn]
@[simp, grind =] theorem evalIn_qFls : qFls.evalIn M e = qFlsIn M := by simp [qFls, qFlsIn]
@[simp, grind =] theorem evalIn_qImp (u w : HFTerm) :
    (qImp u w).evalIn M e = qImpIn (u.evalIn M e) (w.evalIn M e) := by simp [qImp, qImpIn]
@[simp, grind =] theorem evalIn_qConj (u w : HFTerm) :
    (qConj u w).evalIn M e = qConjIn (u.evalIn M e) (w.evalIn M e) := by simp [qConj, qConjIn]
@[simp, grind =] theorem evalIn_qIff (u w : HFTerm) :
    (qIff u w).evalIn M e = qIffIn (u.evalIn M e) (w.evalIn M e) := by simp [qIff, qIffIn]
@[simp, grind =] theorem evalIn_qAll (u' : HFTerm) :
    (qAll u').evalIn M e = qAllIn (u'.evalIn M e) := by simp [qAll, qAllIn]
@[simp, grind =] theorem evalIn_qSubset (t u : HFTerm) :
    (qSubset t u).evalIn M e = qSubsetIn (t.evalIn M e) (u.evalIn M e) := by
  simp [qSubset, qSubsetIn]
end EvalCodedBridges

section CodedInjectivityInModel
variable {M : Type*} [HFStructure M] [IsHFModel M]

@[simp] theorem qBVarIn_inj {n₁ n₂ : M} : qBVarIn n₁ = qBVarIn n₂ ↔ n₁ = n₂ := by simp [qBVarIn]
@[simp] theorem qEatsIn_inj {t₁ t₂ u₁ u₂ : M} :
    qEatsIn t₁ t₂ = qEatsIn u₁ u₂ ↔ t₁ = u₁ ∧ t₂ = u₂ := by simp [qEatsIn]
@[simp] theorem qMemIn_inj {t₁ t₂ u₁ u₂ : M} :
    qMemIn t₁ t₂ = qMemIn u₁ u₂ ↔ t₁ = u₁ ∧ t₂ = u₂ := by simp [qMemIn]
@[simp] theorem qEqIn_inj {t₁ t₂ u₁ u₂ : M} :
    qEqIn t₁ t₂ = qEqIn u₁ u₂ ↔ t₁ = u₁ ∧ t₂ = u₂ := by simp [qEqIn]
@[simp] theorem qDisjIn_inj {u₁ w₁ u₂ w₂ : M} :
    qDisjIn u₁ w₁ = qDisjIn u₂ w₂ ↔ u₁ = u₂ ∧ w₁ = w₂ := by simp [qDisjIn]
@[simp] theorem qNegIn_inj {u₁ u₂ : M} : qNegIn u₁ = qNegIn u₂ ↔ u₁ = u₂ := by simp [qNegIn]
@[simp] theorem qExIn_inj {u₁ u₂ : M} : qExIn u₁ = qExIn u₂ ↔ u₁ = u₂ := by simp [qExIn]

@[simp] theorem not_isOrdIn_qBVarIn (n : M) : ¬ IsOrdIn M (qBVarIn n) := not_isOrdIn_pairIn _ _
@[simp] theorem not_isOrdIn_qEatsIn (t₁ t₂ : M) : ¬ IsOrdIn M (qEatsIn t₁ t₂) := by
  rw [qEatsIn_def, tuple3In_def]; exact not_isOrdIn_pairIn _ _
@[simp] theorem not_isOrdIn_qMemIn (t₁ t₂ : M) : ¬ IsOrdIn M (qMemIn t₁ t₂) := by
  rw [qMemIn_def, tuple3In_def]; exact not_isOrdIn_pairIn _ _
@[simp] theorem not_isOrdIn_qEqIn (t₁ t₂ : M) : ¬ IsOrdIn M (qEqIn t₁ t₂) := by
  rw [qEqIn_def, tuple3In_def]; exact not_isOrdIn_pairIn _ _
@[simp] theorem not_isOrdIn_qDisjIn (u w : M) : ¬ IsOrdIn M (qDisjIn u w) := by
  rw [qDisjIn_def, tuple3In_def]; exact not_isOrdIn_pairIn _ _
@[simp] theorem not_isOrdIn_qNegIn (u : M) : ¬ IsOrdIn M (qNegIn u) := not_isOrdIn_pairIn _ _
@[simp] theorem not_isOrdIn_qExIn (u' : M) : ¬ IsOrdIn M (qExIn u') := not_isOrdIn_pairIn _ _

@[simp] theorem qBVarIn_ne_zero (n : M) : qBVarIn n ≠ HFStructure.zero := pairIn_ne_zero _ _
@[simp] theorem qEatsIn_ne_zero (t₁ t₂ : M) : qEatsIn t₁ t₂ ≠ HFStructure.zero :=
  tuple3In_ne_zero _ _ _
@[simp] theorem qMemIn_ne_zero (t₁ t₂ : M) : qMemIn t₁ t₂ ≠ HFStructure.zero :=
  tuple3In_ne_zero _ _ _
@[simp] theorem qEqIn_ne_zero (t₁ t₂ : M) : qEqIn t₁ t₂ ≠ HFStructure.zero :=
  tuple3In_ne_zero _ _ _
@[simp] theorem qDisjIn_ne_zero (u w : M) : qDisjIn u w ≠ HFStructure.zero :=
  tuple3In_ne_zero _ _ _
@[simp] theorem qNegIn_ne_zero (u : M) : qNegIn u ≠ HFStructure.zero := pairIn_ne_zero _ _
@[simp] theorem qExIn_ne_zero (u' : M) : qExIn u' ≠ HFStructure.zero := pairIn_ne_zero _ _

@[simp] theorem qBVarIn_ne_qEatsIn (n t₁ t₂ : M) : qBVarIn n ≠ qEatsIn t₁ t₂ := by
  intro h; rw [qBVarIn_def, ← ofNatIn_zero M, qEatsIn_def, tuple3In_def] at h
  exact absurd (ofNatIn_inj.1 (pairIn_inj.1 h).1) (by decide)

@[simp] theorem qMemIn_ne_qEqIn (t₁ t₂ u₁ u₂ : M) : qMemIn t₁ t₂ ≠ qEqIn u₁ u₂ := by
  intro h; exact absurd (ofNatIn_inj.1 (tuple3In_inj.1 h).1) (by decide)
@[simp] theorem qMemIn_ne_qDisjIn (t₁ t₂ u w : M) : qMemIn t₁ t₂ ≠ qDisjIn u w := by
  intro h; exact absurd (ofNatIn_inj.1 (tuple3In_inj.1 h).1) (by decide)
@[simp] theorem qMemIn_ne_qNegIn (t₁ t₂ u : M) : qMemIn t₁ t₂ ≠ qNegIn u := by
  intro h; rw [qMemIn_def, tuple3In_def, qNegIn_def] at h
  exact absurd (ofNatIn_inj.1 (pairIn_inj.1 h).1) (by decide)
@[simp] theorem qMemIn_ne_qExIn (t₁ t₂ u' : M) : qMemIn t₁ t₂ ≠ qExIn u' := by
  intro h; rw [qMemIn_def, tuple3In_def, qExIn_def] at h
  exact absurd (ofNatIn_inj.1 (pairIn_inj.1 h).1) (by decide)
@[simp] theorem qEqIn_ne_qDisjIn (t₁ t₂ u w : M) : qEqIn t₁ t₂ ≠ qDisjIn u w := by
  intro h; exact absurd (ofNatIn_inj.1 (tuple3In_inj.1 h).1) (by decide)
@[simp] theorem qEqIn_ne_qNegIn (t₁ t₂ u : M) : qEqIn t₁ t₂ ≠ qNegIn u := by
  intro h; rw [qEqIn_def, tuple3In_def, qNegIn_def] at h
  exact absurd (ofNatIn_inj.1 (pairIn_inj.1 h).1) (by decide)
@[simp] theorem qEqIn_ne_qExIn (t₁ t₂ u' : M) : qEqIn t₁ t₂ ≠ qExIn u' := by
  intro h; rw [qEqIn_def, tuple3In_def, qExIn_def] at h
  exact absurd (ofNatIn_inj.1 (pairIn_inj.1 h).1) (by decide)
@[simp] theorem qDisjIn_ne_qNegIn (u w v : M) : qDisjIn u w ≠ qNegIn v := by
  intro h; rw [qDisjIn_def, tuple3In_def, qNegIn_def] at h
  exact absurd (ofNatIn_inj.1 (pairIn_inj.1 h).1) (by decide)
@[simp] theorem qDisjIn_ne_qExIn (u w u' : M) : qDisjIn u w ≠ qExIn u' := by
  intro h; rw [qDisjIn_def, tuple3In_def, qExIn_def] at h
  exact absurd (ofNatIn_inj.1 (pairIn_inj.1 h).1) (by decide)
@[simp] theorem qNegIn_ne_qExIn (u u' : M) : qNegIn u ≠ qExIn u' := by
  intro h; exact absurd (ofNatIn_inj.1 (pairIn_inj.1 h).1) (by decide)

end CodedInjectivityInModel

/-! ### Part 2: Pseudo-Coding (`vquotTerm`, `vquotFm`) and Gödel Quoting (`quotTerm`, `quotFm`) -/

/-- Variable-preserving pseudo-coding of locally-nameless `DBTerm`s relative to `V`. -/
def vquotDBTerm (V : Finset HFName) : DBTerm → HFTerm
  | .zero => .zero
  | .fvar i => if i ∈ V then .var i else .ofNat (i.idx + 1)
  | .bvar n => qBVar (.ofNat n)
  | .eats t₁ t₂ => qEats (vquotDBTerm V t₁) (vquotDBTerm V t₂)

@[simp, grind =] theorem vquotDBTerm_zero (V : Finset HFName) : vquotDBTerm V .zero = .zero := by
  rfl
@[simp, grind =] theorem vquotDBTerm_fvar (V : Finset HFName) (i : HFName) :
    vquotDBTerm V (.fvar i) = if i ∈ V then .var i else .ofNat (i.idx + 1) := by rfl
@[simp, grind =] theorem vquotDBTerm_bvar (V : Finset HFName) (n : ℕ) :
    vquotDBTerm V (.bvar n) = qBVar (.ofNat n) := by rfl
@[simp, grind =] theorem vquotDBTerm_eats (V : Finset HFName) (t₁ t₂ : DBTerm) :
    vquotDBTerm V (.eats t₁ t₂) = qEats (vquotDBTerm V t₁) (vquotDBTerm V t₂) := by rfl

/-- Variable-preserving pseudo-coding `⌊t⌋_V` of nominal `HFTerm`s. -/
def vquotTerm (V : Finset HFName) (t : HFTerm) : HFTerm := vquotDBTerm V (.ofHFTerm t)
theorem vquotTerm_def (V : Finset HFName) (t : HFTerm) :
    vquotTerm V t = vquotDBTerm V (.ofHFTerm t) := by rfl

/-- Gödel quoting `⌜t⌝` of nominal `HFTerm`s (`vquotTerm ∅ t`). -/
def quotTerm (t : HFTerm) : HFTerm := vquotTerm ∅ t
theorem quotTerm_def (t : HFTerm) : quotTerm t = vquotTerm ∅ t := by rfl

/-- Variable-preserving pseudo-coding of locally-nameless `DBFormula`s relative to `V`. -/
def vquotDBFormula (V : Finset HFName) : DBFormula → HFTerm
  | .mem t₁ t₂ => qMem (vquotDBTerm V t₁) (vquotDBTerm V t₂)
  | .eq t₁ t₂ => qEq (vquotDBTerm V t₁) (vquotDBTerm V t₂)
  | .disj φ ψ => qDisj (vquotDBFormula V φ) (vquotDBFormula V ψ)
  | .neg φ => qNeg (vquotDBFormula V φ)
  | .ex φ => qEx (vquotDBFormula V φ)

@[simp, grind =] theorem vquotDBFormula_mem (V : Finset HFName) (t₁ t₂ : DBTerm) :
    vquotDBFormula V (.mem t₁ t₂) = qMem (vquotDBTerm V t₁) (vquotDBTerm V t₂) := by rfl
@[simp, grind =] theorem vquotDBFormula_eq (V : Finset HFName) (t₁ t₂ : DBTerm) :
    vquotDBFormula V (.eq t₁ t₂) = qEq (vquotDBTerm V t₁) (vquotDBTerm V t₂) := by rfl
@[simp, grind =] theorem vquotDBFormula_disj (V : Finset HFName) (φ ψ : DBFormula) :
    vquotDBFormula V (.disj φ ψ) = qDisj (vquotDBFormula V φ) (vquotDBFormula V ψ) := by rfl
@[simp, grind =] theorem vquotDBFormula_neg (V : Finset HFName) (φ : DBFormula) :
    vquotDBFormula V (.neg φ) = qNeg (vquotDBFormula V φ) := by rfl
@[simp, grind =] theorem vquotDBFormula_ex (V : Finset HFName) (φ : DBFormula) :
    vquotDBFormula V (.ex φ) = qEx (vquotDBFormula V φ) := by rfl

/-- Variable-preserving pseudo-coding `⌊A⌋_V` of nominal `HFFormula`s. -/
def vquotFm (V : Finset HFName) (A : HFFormula) : HFTerm := vquotDBFormula V A.toDB
theorem vquotFm_def (V : Finset HFName) (A : HFFormula) :
    vquotFm V A = vquotDBFormula V A.toDB := by rfl

/-- Gödel quoting `⌜A⌝` of nominal `HFFormula`s (`vquotFm ∅ A`). -/
def quotFm (A : HFFormula) : HFTerm := vquotFm ∅ A
theorem quotFm_def (A : HFFormula) : quotFm A = vquotFm ∅ A := by rfl

@[simp, grind =] theorem vquotTerm_zero (V : Finset HFName) : vquotTerm V .zero = .zero := by rfl
@[simp, grind =] theorem vquotTerm_var (V : Finset HFName) (i : HFName) :
    vquotTerm V (.var i) = if i ∈ V then .var i else .ofNat (i.idx + 1) := by rfl
@[simp, grind =] theorem vquotTerm_eats (V : Finset HFName) (t₁ t₂ : HFTerm) :
    vquotTerm V (t₁.eats t₂) = qEats (vquotTerm V t₁) (vquotTerm V t₂) := by rfl
@[simp, grind =] theorem vquotTerm_succ (V : Finset HFName) (t : HFTerm) :
    vquotTerm V t.succ = qSucc (vquotTerm V t) := by rw [HFTerm.succ_def, vquotTerm_eats, qSucc_def]
@[simp, grind =] theorem vquotTerm_singleton (V : Finset HFName) (t : HFTerm) :
    vquotTerm V t.singleton = qSingleton (vquotTerm V t) := by
  rw [HFTerm.singleton_def, vquotTerm_eats, vquotTerm_zero, qSingleton_def]
@[simp, grind =] theorem vquotTerm_upair (V : Finset HFName) (t u : HFTerm) :
    vquotTerm V (t.upair u) = qUpair (vquotTerm V t) (vquotTerm V u) := by
  rw [HFTerm.upair_def, vquotTerm_eats, vquotTerm_eats, vquotTerm_zero, qUpair_def, qSingleton_def]
@[simp, grind =] theorem vquotTerm_pair (V : Finset HFName) (t u : HFTerm) :
    vquotTerm V (t.pair u) = qPair (vquotTerm V t) (vquotTerm V u) := by
  rw [HFTerm.pair_def, vquotTerm_upair, vquotTerm_singleton, vquotTerm_upair, qPair_def]
@[simp, grind =] theorem vquotTerm_tuple3 (V : Finset HFName) (t u v : HFTerm) :
    vquotTerm V (t.tuple3 u v) = qTuple3 (vquotTerm V t) (vquotTerm V u) (vquotTerm V v) := by
  rw [HFTerm.tuple3_def, vquotTerm_pair, vquotTerm_pair, qTuple3_def]

@[simp, grind =] theorem quotTerm_zero : quotTerm .zero = .zero := by rfl
@[simp, grind =] theorem quotTerm_var (i : HFName) : quotTerm (.var i) = .ofNat (i.idx + 1) := by
  simp [quotTerm]
@[simp, grind =] theorem quotTerm_eats (t₁ t₂ : HFTerm) :
    quotTerm (t₁.eats t₂) = qEats (quotTerm t₁) (quotTerm t₂) := by rfl
@[simp, grind =] theorem quotTerm_succ (t : HFTerm) : quotTerm t.succ = qSucc (quotTerm t) := by
  simp [quotTerm]
@[simp, grind =] theorem quotTerm_singleton (t : HFTerm) :
    quotTerm t.singleton = qSingleton (quotTerm t) := by simp [quotTerm]
@[simp, grind =] theorem quotTerm_upair (t u : HFTerm) :
    quotTerm (t.upair u) = qUpair (quotTerm t) (quotTerm u) := by simp [quotTerm]
@[simp, grind =] theorem quotTerm_pair (t u : HFTerm) :
    quotTerm (t.pair u) = qPair (quotTerm t) (quotTerm u) := by simp [quotTerm]
@[simp, grind =] theorem quotTerm_tuple3 (t u v : HFTerm) :
    quotTerm (t.tuple3 u v) = qTuple3 (quotTerm t) (quotTerm u) (quotTerm v) := by simp [quotTerm]

/-- Recursive characterization of `quotTerm` on canonical numerals `HFTerm.ofNat`. -/
theorem quotTerm_ofNat : ∀ n : ℕ,
    quotTerm (.ofNat n) = match n with | 0 => .zero | m + 1 => qSucc (quotTerm (.ofNat m))
  | 0 => by simp
  | _ + 1 => by simp

private lemma dbTerm_abst_ofHFTerm_of_notMem {t : HFTerm} {z : HFName} (hz : z ∉ t.supp) (d : ℕ) :
    (DBTerm.ofHFTerm t).abst z d = DBTerm.ofHFTerm t := by induction t <;> simp_all

@[simp, grind =] theorem vquotFm_mem (V : Finset HFName) (t₁ t₂ : HFTerm) :
    vquotFm V (.mem t₁ t₂) = qMem (vquotTerm V t₁) (vquotTerm V t₂) := by
  simp [vquotFm, vquotTerm]
@[simp, grind =] theorem vquotFm_eq (V : Finset HFName) (t₁ t₂ : HFTerm) :
    vquotFm V (.eq t₁ t₂) = qEq (vquotTerm V t₁) (vquotTerm V t₂) := by
  simp [vquotFm, vquotTerm]
@[simp, grind =] theorem vquotFm_disj (V : Finset HFName) (A B : HFFormula) :
    vquotFm V (A.disj B) = qDisj (vquotFm V A) (vquotFm V B) := by simp [vquotFm]
@[simp, grind =] theorem vquotFm_neg (V : Finset HFName) (A : HFFormula) :
    vquotFm V A.neg = qNeg (vquotFm V A) := by simp [vquotFm]
@[simp, grind =] theorem vquotFm_tru (V : Finset HFName) : vquotFm V .tru = qTru := by
  simp [HFFormula.tru_def, qTru]
@[simp, grind =] theorem vquotFm_fls (V : Finset HFName) : vquotFm V .fls = qFls := by
  simp [HFFormula.fls_def, qFls]
@[simp, grind =] theorem vquotFm_imp (V : Finset HFName) (A B : HFFormula) :
    vquotFm V (A.imp B) = qImp (vquotFm V A) (vquotFm V B) := by simp [HFFormula.imp_def, qImp]
@[simp, grind =] theorem vquotFm_conj (V : Finset HFName) (A B : HFFormula) :
    vquotFm V (A.conj B) = qConj (vquotFm V A) (vquotFm V B) := by simp [HFFormula.conj_def, qConj]
@[simp, grind =] theorem vquotFm_iff (V : Finset HFName) (A B : HFFormula) :
    vquotFm V (A.iff B) = qIff (vquotFm V A) (vquotFm V B) := by simp [HFFormula.iff_def, qIff]

@[simp, grind =] theorem vquotFm_subset (V : Finset HFName) (t u : HFTerm) :
    vquotFm V (.subset t u) = qSubset (vquotTerm V t) (vquotTerm V u) := by
  have hz : HFName.fresh (t.supp ∪ u.supp) ∉ t.supp ∪ u.supp := HFName.fresh_notMem _
  simp only [Finset.mem_union, not_or] at hz
  rw [vquotFm_def, HFFormula.subset_def, HFFormula.all2_def, HFFormula.all_def, HFFormula.imp_def]
  simp [dbTerm_abst_ofHFTerm_of_notMem hz.1, dbTerm_abst_ofHFTerm_of_notMem hz.2, qSubset, qAll,
    qImp, vquotTerm_def]

@[simp, grind =] theorem quotFm_mem (t₁ t₂ : HFTerm) :
    quotFm (.mem t₁ t₂) = qMem (quotTerm t₁) (quotTerm t₂) := by simp [quotFm, quotTerm]
@[simp, grind =] theorem quotFm_eq (t₁ t₂ : HFTerm) :
    quotFm (.eq t₁ t₂) = qEq (quotTerm t₁) (quotTerm t₂) := by simp [quotFm, quotTerm]
@[simp, grind =] theorem quotFm_disj (A B : HFFormula) :
    quotFm (A.disj B) = qDisj (quotFm A) (quotFm B) := by simp [quotFm]
@[simp, grind =] theorem quotFm_neg (A : HFFormula) : quotFm A.neg = qNeg (quotFm A) := by
  simp [quotFm]
/-- Quoting `∃ i, A` applies `qEx` to `vquotDBFormula ∅ (A.toDB.abst i 0)`. -/
@[simp, grind =] theorem quotFm_ex (i : HFName) (A : HFFormula) :
    quotFm (.ex i A) = qEx (vquotDBFormula ∅ (A.toDB.abst i 0)) := by simp [quotFm, vquotFm_def]
@[simp, grind =] theorem quotFm_tru : quotFm .tru = qTru := by simp [quotFm]
@[simp, grind =] theorem quotFm_fls : quotFm .fls = qFls := by simp [quotFm]
@[simp, grind =] theorem quotFm_imp (A B : HFFormula) :
    quotFm (A.imp B) = qImp (quotFm A) (quotFm B) := by simp [quotFm]
@[simp, grind =] theorem quotFm_conj (A B : HFFormula) :
    quotFm (A.conj B) = qConj (quotFm A) (quotFm B) := by simp [quotFm]
@[simp, grind =] theorem quotFm_iff (A B : HFFormula) :
    quotFm (A.iff B) = qIff (quotFm A) (quotFm B) := by simp [quotFm]
@[simp, grind =] theorem quotFm_subset (t u : HFTerm) :
    quotFm (.subset t u) = qSubset (quotTerm t) (quotTerm u) := by simp [quotFm, quotTerm]

@[simp, grind =] theorem supp_vquotDBTerm (V : Finset HFName) (dt : DBTerm) :
    (vquotDBTerm V dt).supp = dt.fvars ∩ V := by
  induction dt with
  | fvar i => by_cases hi : i ∈ V <;> simp [hi]
  | _ => simp_all [Finset.union_inter_distrib_right]

@[simp, grind =] theorem supp_vquotTerm (V : Finset HFName) (t : HFTerm) :
    (vquotTerm V t).supp = t.supp ∩ V := by simp [vquotTerm_def]

@[simp, grind =] theorem supp_quotTerm (t : HFTerm) : (quotTerm t).supp = ∅ := by simp [quotTerm]

/-- Every quoted term `⌜t⌝` is closed. -/
theorem isClosed_quotTerm (t : HFTerm) : (quotTerm t).IsClosed :=
  (HFTerm.isClosed_iff _).2 (supp_quotTerm t)

@[simp, grind =] theorem supp_vquotDBFormula (V : Finset HFName) (φ : DBFormula) :
    (vquotDBFormula V φ).supp = φ.fvars ∩ V := by
  induction φ <;> simp_all [Finset.union_inter_distrib_right]

@[simp, grind =] theorem supp_vquotFm (V : Finset HFName) (A : HFFormula) :
    (vquotFm V A).supp = A.supp ∩ V := by rw [vquotFm_def, supp_vquotDBFormula, HFFormula.supp_def]

@[simp, grind =] theorem supp_quotFm (A : HFFormula) : (quotFm A).supp = ∅ := by simp [quotFm]

/-- Every quoted formula `⌜A⌝` is a closed term. -/
theorem isClosed_quotFm (A : HFFormula) : (quotFm A).IsClosed :=
  (HFTerm.isClosed_iff _).2 (supp_quotFm A)

private lemma vquotDBTerm_eq_empty_of_disjoint {V : Finset HFName} {dt : DBTerm}
    (h : Disjoint dt.fvars V) : vquotDBTerm V dt = vquotDBTerm ∅ dt := by
  induction dt with
  | fvar i =>
    have hi : i ∉ V := Finset.disjoint_left.1 h (by simp)
    simp [hi]
  | eats t₁ t₂ ih₁ ih₂ =>
    have h' : Disjoint t₁.fvars V ∧ Disjoint t₂.fvars V := by simpa using h
    simp [ih₁ h'.1, ih₂ h'.2]
  | _ => rfl

/-- When `t.supp` is disjoint from `V`, `vquotTerm V t` coincides with `quotTerm t`. -/
theorem vquotTerm_eq_quotTerm_of_disjoint {V : Finset HFName} {t : HFTerm}
    (h : Disjoint t.supp V) : vquotTerm V t = quotTerm t :=
  vquotDBTerm_eq_empty_of_disjoint (by simpa using h)

/-- On closed terms, `vquotTerm V t = quotTerm t`. -/
theorem vquotTerm_eq_quotTerm_of_isClosed (V : Finset HFName) {t : HFTerm} (ht : t.IsClosed) :
    vquotTerm V t = quotTerm t :=
  vquotTerm_eq_quotTerm_of_disjoint (by simp [(HFTerm.isClosed_iff t).1 ht])

private lemma vquotDBFormula_eq_empty_of_disjoint {V : Finset HFName} {φ : DBFormula}
    (h : Disjoint φ.fvars V) : vquotDBFormula V φ = vquotDBFormula ∅ φ := by
  induction φ with
  | mem t₁ t₂ | eq t₁ t₂ =>
    have h' : Disjoint t₁.fvars V ∧ Disjoint t₂.fvars V := by simpa using h
    simp [vquotDBTerm_eq_empty_of_disjoint h'.1, vquotDBTerm_eq_empty_of_disjoint h'.2]
  | disj φ₁ φ₂ ih₁ ih₂ =>
    have h' : Disjoint φ₁.fvars V ∧ Disjoint φ₂.fvars V := by simpa using h
    simp [ih₁ h'.1, ih₂ h'.2]
  | neg _ ih | ex _ ih => simp [ih h]

/-- When `A.supp` is disjoint from `V`, `vquotFm V A` coincides with `quotFm A`. -/
theorem vquotFm_eq_quotFm_of_disjoint {V : Finset HFName} {A : HFFormula}
    (h : Disjoint A.supp V) : vquotFm V A = quotFm A :=
  vquotDBFormula_eq_empty_of_disjoint (by rwa [← HFFormula.supp_def])

/-- On sentences (`A.IsGround`), `vquotFm V A = quotFm A` for every `V`. -/
theorem vquotFm_eq_quotFm_of_isGround (V : Finset HFName) {A : HFFormula} (hA : A.IsGround) :
    vquotFm V A = quotFm A :=
  vquotFm_eq_quotFm_of_disjoint (by simp [(HFFormula.isGround_iff A).1 hA])

section EvalInjectivity

private lemma evalIn_vquotDBTerm_empty_injective (M : Type*) [HFStructure M] [IsHFModel M]
    (e : HFName → M) : Function.Injective fun dt : DBTerm ↦ (vquotDBTerm ∅ dt).evalIn M e := by
  intro t₁
  induction t₁ with
  | zero =>
    rintro (_ | i | n | ⟨u₁, u₂⟩) h
    · rfl
    · simp only [vquotDBTerm, Finset.notMem_empty, ↓reduceIte, HFTerm.evalIn_zero,
        HFTerm.evalIn_ofNat, ofNatIn_succ] at h
      exact absurd h.symm (succIn_ne_zero _)
    · simp only [vquotDBTerm, HFTerm.evalIn_zero, evalIn_qBVar] at h
      exact absurd h.symm (qBVarIn_ne_zero _)
    · simp only [vquotDBTerm, HFTerm.evalIn_zero, evalIn_qEats] at h
      exact absurd h.symm (qEatsIn_ne_zero _ _)
  | fvar i =>
    rintro (_ | j | n | ⟨u₁, u₂⟩) h
    · simp only [vquotDBTerm, Finset.notMem_empty, ↓reduceIte, HFTerm.evalIn_zero,
        HFTerm.evalIn_ofNat, ofNatIn_succ] at h
      exact absurd h (succIn_ne_zero _)
    · simp only [vquotDBTerm, Finset.notMem_empty, ↓reduceIte, HFTerm.evalIn_ofNat,
        ofNatIn_inj, Nat.add_right_cancel_iff] at h
      exact congrArg DBTerm.fvar (HFName.ext h)
    · simp only [vquotDBTerm, Finset.notMem_empty, ↓reduceIte, HFTerm.evalIn_ofNat,
        evalIn_qBVar] at h
      exact absurd (h ▸ isOrdIn_ofNatIn (M := M) (i.idx + 1)) (not_isOrdIn_qBVarIn _)
    · simp only [vquotDBTerm, Finset.notMem_empty, ↓reduceIte, HFTerm.evalIn_ofNat,
        evalIn_qEats] at h
      exact absurd (h ▸ isOrdIn_ofNatIn (M := M) (i.idx + 1)) (not_isOrdIn_qEatsIn _ _)
  | bvar n =>
    rintro (_ | j | m | ⟨u₁, u₂⟩) h
    · simp only [vquotDBTerm, evalIn_qBVar, HFTerm.evalIn_zero] at h
      exact absurd h (qBVarIn_ne_zero _)
    · simp only [vquotDBTerm, Finset.notMem_empty, ↓reduceIte, evalIn_qBVar,
        HFTerm.evalIn_ofNat] at h
      exact absurd (h.symm ▸ isOrdIn_ofNatIn (M := M) (j.idx + 1)) (not_isOrdIn_qBVarIn _)
    · simp only [vquotDBTerm, evalIn_qBVar, HFTerm.evalIn_ofNat, qBVarIn_inj, ofNatIn_inj] at h
      exact congrArg DBTerm.bvar h
    · simp only [vquotDBTerm, evalIn_qBVar, evalIn_qEats] at h
      exact absurd h (qBVarIn_ne_qEatsIn _ _ _)
  | eats s₁ s₂ ih₁ ih₂ =>
    rintro (_ | j | m | ⟨u₁, u₂⟩) h
    · simp only [vquotDBTerm, evalIn_qEats, HFTerm.evalIn_zero] at h
      exact absurd h (qEatsIn_ne_zero _ _)
    · simp only [vquotDBTerm, Finset.notMem_empty, ↓reduceIte, evalIn_qEats,
        HFTerm.evalIn_ofNat] at h
      exact absurd (h.symm ▸ isOrdIn_ofNatIn (M := M) (j.idx + 1)) (not_isOrdIn_qEatsIn _ _)
    · simp only [vquotDBTerm, evalIn_qBVar, evalIn_qEats] at h
      exact absurd h.symm (qBVarIn_ne_qEatsIn _ _ _)
    · simp only [vquotDBTerm, evalIn_qEats, qEatsIn_inj] at h
      rw [ih₁ h.1, ih₂ h.2]

private lemma evalIn_vquotDBFormula_empty_injective (M : Type*) [HFStructure M] [IsHFModel M]
    (e : HFName → M) : Function.Injective fun φ : DBFormula ↦ (vquotDBFormula ∅ φ).evalIn M e := by
  have htm : ∀ {t u : DBTerm}, (vquotDBTerm ∅ t).evalIn M e = (vquotDBTerm ∅ u).evalIn M e →
      t = u := fun h ↦ evalIn_vquotDBTerm_empty_injective M e h
  intro φ₁
  induction φ₁ with
  | mem t₁ t₂ =>
    rintro (⟨u₁, u₂⟩ | ⟨u₁, u₂⟩ | ⟨ψ₁, ψ₂⟩ | ⟨ψ⟩ | ⟨ψ⟩) h
    · simp only [vquotDBFormula_mem, evalIn_qMem, qMemIn_inj] at h; rw [htm h.1, htm h.2]
    · simp only [vquotDBFormula_mem, vquotDBFormula_eq, evalIn_qMem, evalIn_qEq] at h
      exact absurd h (qMemIn_ne_qEqIn _ _ _ _)
    · simp only [vquotDBFormula_mem, vquotDBFormula_disj, evalIn_qMem, evalIn_qDisj] at h
      exact absurd h (qMemIn_ne_qDisjIn _ _ _ _)
    · simp only [vquotDBFormula_mem, vquotDBFormula_neg, evalIn_qMem, evalIn_qNeg] at h
      exact absurd h (qMemIn_ne_qNegIn _ _ _)
    · simp only [vquotDBFormula_mem, vquotDBFormula_ex, evalIn_qMem, evalIn_qEx] at h
      exact absurd h (qMemIn_ne_qExIn _ _ _)
  | eq t₁ t₂ =>
    rintro (⟨u₁, u₂⟩ | ⟨u₁, u₂⟩ | ⟨ψ₁, ψ₂⟩ | ⟨ψ⟩ | ⟨ψ⟩) h
    · simp only [vquotDBFormula_eq, vquotDBFormula_mem, evalIn_qEq, evalIn_qMem] at h
      exact absurd h.symm (qMemIn_ne_qEqIn _ _ _ _)
    · simp only [vquotDBFormula_eq, evalIn_qEq, qEqIn_inj] at h; rw [htm h.1, htm h.2]
    · simp only [vquotDBFormula_eq, vquotDBFormula_disj, evalIn_qEq, evalIn_qDisj] at h
      exact absurd h (qEqIn_ne_qDisjIn _ _ _ _)
    · simp only [vquotDBFormula_eq, vquotDBFormula_neg, evalIn_qEq, evalIn_qNeg] at h
      exact absurd h (qEqIn_ne_qNegIn _ _ _)
    · simp only [vquotDBFormula_eq, vquotDBFormula_ex, evalIn_qEq, evalIn_qEx] at h
      exact absurd h (qEqIn_ne_qExIn _ _ _)
  | disj φ₁ φ₂ ih₁ ih₂ =>
    rintro (⟨u₁, u₂⟩ | ⟨u₁, u₂⟩ | ⟨ψ₁, ψ₂⟩ | ⟨ψ⟩ | ⟨ψ⟩) h
    · simp only [vquotDBFormula_disj, vquotDBFormula_mem, evalIn_qDisj, evalIn_qMem] at h
      exact absurd h.symm (qMemIn_ne_qDisjIn _ _ _ _)
    · simp only [vquotDBFormula_disj, vquotDBFormula_eq, evalIn_qDisj, evalIn_qEq] at h
      exact absurd h.symm (qEqIn_ne_qDisjIn _ _ _ _)
    · simp only [vquotDBFormula_disj, evalIn_qDisj, qDisjIn_inj] at h; rw [ih₁ h.1, ih₂ h.2]
    · simp only [vquotDBFormula_disj, vquotDBFormula_neg, evalIn_qDisj, evalIn_qNeg] at h
      exact absurd h (qDisjIn_ne_qNegIn _ _ _)
    · simp only [vquotDBFormula_disj, vquotDBFormula_ex, evalIn_qDisj, evalIn_qEx] at h
      exact absurd h (qDisjIn_ne_qExIn _ _ _)
  | neg φ₁ ih =>
    rintro (⟨u₁, u₂⟩ | ⟨u₁, u₂⟩ | ⟨ψ₁, ψ₂⟩ | ⟨ψ⟩ | ⟨ψ⟩) h
    · simp only [vquotDBFormula_neg, vquotDBFormula_mem, evalIn_qNeg, evalIn_qMem] at h
      exact absurd h.symm (qMemIn_ne_qNegIn _ _ _)
    · simp only [vquotDBFormula_neg, vquotDBFormula_eq, evalIn_qNeg, evalIn_qEq] at h
      exact absurd h.symm (qEqIn_ne_qNegIn _ _ _)
    · simp only [vquotDBFormula_neg, vquotDBFormula_disj, evalIn_qNeg, evalIn_qDisj] at h
      exact absurd h.symm (qDisjIn_ne_qNegIn _ _ _)
    · simp only [vquotDBFormula_neg, evalIn_qNeg, qNegIn_inj] at h; rw [ih h]
    · simp only [vquotDBFormula_neg, vquotDBFormula_ex, evalIn_qNeg, evalIn_qEx] at h
      exact absurd h (qNegIn_ne_qExIn _ _)
  | ex φ₁ ih =>
    rintro (⟨u₁, u₂⟩ | ⟨u₁, u₂⟩ | ⟨ψ₁, ψ₂⟩ | ⟨ψ⟩ | ⟨ψ⟩) h
    · simp only [vquotDBFormula_ex, vquotDBFormula_mem, evalIn_qEx, evalIn_qMem] at h
      exact absurd h.symm (qMemIn_ne_qExIn _ _ _)
    · simp only [vquotDBFormula_ex, vquotDBFormula_eq, evalIn_qEx, evalIn_qEq] at h
      exact absurd h.symm (qEqIn_ne_qExIn _ _ _)
    · simp only [vquotDBFormula_ex, vquotDBFormula_disj, evalIn_qEx, evalIn_qDisj] at h
      exact absurd h.symm (qDisjIn_ne_qExIn _ _ _)
    · simp only [vquotDBFormula_ex, vquotDBFormula_neg, evalIn_qEx, evalIn_qNeg] at h
      exact absurd h.symm (qNegIn_ne_qExIn _ _)
    · simp only [vquotDBFormula_ex, evalIn_qEx, qExIn_inj] at h; rw [ih h]

/-- Evaluating quoted terms in any `IsHFModel M` is injective. -/
@[simp] theorem evalIn_quotTerm_inj (M : Type*) [HFStructure M] [IsHFModel M] (e : HFName → M)
    {t₁ t₂ : HFTerm} : (quotTerm t₁).evalIn M e = (quotTerm t₂).evalIn M e ↔ t₁ = t₂ :=
  ⟨fun h ↦ DBTerm.ofHFTerm_injective (evalIn_vquotDBTerm_empty_injective M e h),
    fun h ↦ h ▸ rfl⟩

/-- Evaluating quoted formulas in any `IsHFModel M` is injective on `HFFormula`. -/
@[simp] theorem evalIn_quotFm_inj (M : Type*) [HFStructure M] [IsHFModel M] (e : HFName → M)
    {A₁ A₂ : HFFormula} : (quotFm A₁).evalIn M e = (quotFm A₂).evalIn M e ↔ A₁ = A₂ :=
  ⟨fun h ↦ HFFormula.toDB_injective (evalIn_vquotDBFormula_empty_injective M e h),
    fun h ↦ h ▸ rfl⟩

private lemma standard_isHFModel :
    let _ : HFStructure HFSet := ⟨0, HFSet.eats, (· ∈ ·)⟩
    IsHFModel HFSet := by
  let _ : HFStructure HFSet := ⟨0, HFSet.eats, (· ∈ ·)⟩
  exact ⟨HFSet.hf1, HFSet.hf2, fun A i e h0 heats x ↦
    HFSet.induction_on_eats (P := fun z ↦ A.evalIn HFSet (Function.update e i z)) h0 heats x⟩

/-- `quotTerm` is injective on `HFTerm`. -/
theorem quotTerm_injective : Function.Injective quotTerm := by
  let _ : HFStructure HFSet := ⟨0, HFSet.eats, (· ∈ ·)⟩
  have _ : IsHFModel HFSet := standard_isHFModel
  exact fun _ _ h ↦ (evalIn_quotTerm_inj HFSet (fun _ ↦ 0)).1 (congrArg (HFTerm.evalIn HFSet _) h)

@[simp, grind =] theorem quotTerm_inj {t₁ t₂ : HFTerm} : quotTerm t₁ = quotTerm t₂ ↔ t₁ = t₂ :=
  quotTerm_injective.eq_iff

/-- `quotFm` is injective on α-quotiented `HFFormula`s. -/
theorem quotFm_injective : Function.Injective quotFm := by
  let _ : HFStructure HFSet := ⟨0, HFSet.eats, (· ∈ ·)⟩
  have _ : IsHFModel HFSet := standard_isHFModel
  exact fun _ _ h ↦ (evalIn_quotFm_inj HFSet (fun _ ↦ 0)).1 (congrArg (HFTerm.evalIn HFSet _) h)

@[simp, grind =] theorem quotFm_inj {A₁ A₂ : HFFormula} : quotFm A₁ = quotFm A₂ ↔ A₁ = A₂ :=
  quotFm_injective.eq_iff

end EvalInjectivity

/-! ### Part 3: Internal Syntactic Predicates (`*In M`) and First-Order Formulas (`*Form`) -/

section CodingHelpers

private lemma ex_congr_fresh {x y : HFName} {A B : HFFormula} (z : HFName)
    (hzA : z ∉ A.supp) (hzB : z ∉ B.supp) (h : A.subst x (.var z) = B.subst y (.var z)) :
    HFFormula.ex x A = HFFormula.ex y B := by
  rw [HFFormula.ex_eq_ex_of_notMem hzA, h, ← HFFormula.ex_eq_ex_of_notMem hzB]

private lemma all_congr_fresh {x y : HFName} {A B : HFFormula} (z : HFName)
    (hzA : z ∉ A.supp) (hzB : z ∉ B.supp) (h : A.subst x (.var z) = B.subst y (.var z)) :
    HFFormula.all x A = HFFormula.all y B := by
  rw [HFFormula.all_eq_all_of_notMem hzA, h, ← HFFormula.all_eq_all_of_notMem hzB]

private lemma ex2_congr_fresh {x y : HFName} {t : HFTerm} {A B : HFFormula} (z : HFName)
    (hxt : x ∉ t.supp) (hyt : y ∉ t.supp) (hzt : z ∉ t.supp)
    (hzx : z ≠ x) (hzy : z ≠ y) (hzA : z ∉ A.supp) (hzB : z ∉ B.supp)
    (h : A.subst x (.var z) = B.subst y (.var z)) :
    HFFormula.ex2 x t A = HFFormula.ex2 y t B := by
  rw [HFFormula.ex2_def, HFFormula.ex2_def]
  refine ex_congr_fresh z (by simp [hzx, hzt, hzA]) (by simp [hzy, hzt, hzB]) ?_
  simp [HFTerm.subst_eq_self_of_notMem_supp hxt, HFTerm.subst_eq_self_of_notMem_supp hyt, h]

private lemma all2_congr_fresh {x y : HFName} {t : HFTerm} {A B : HFFormula} (z : HFName)
    (hxt : x ∉ t.supp) (hyt : y ∉ t.supp) (hzt : z ∉ t.supp)
    (hzx : z ≠ x) (hzy : z ≠ y) (hzA : z ∉ A.supp) (hzB : z ∉ B.supp)
    (h : A.subst x (.var z) = B.subst y (.var z)) :
    HFFormula.all2 x t A = HFFormula.all2 y t B := by
  rw [HFFormula.all2_def, HFFormula.all2_def]
  refine all_congr_fresh z (by simp [hzx, hzt, hzA]) (by simp [hzy, hzt, hzB]) ?_
  simp [HFTerm.subst_eq_self_of_notMem_supp hxt, HFTerm.subst_eq_self_of_notMem_supp hyt, h]

private def seqOfFin (M : Type*) [HFStructure M] : ℕ → (ℕ → M) → M
  | 0, _ => HFStructure.zero
  | n + 1, f => HFStructure.eats (seqOfFin M n f) (pairIn (ofNatIn M n) (f n))

private lemma isSeqIn_seqOfFin {M : Type*} [HFStructure M] [IsHFModel M] (n : ℕ) (f : ℕ → M) :
    IsSeqIn M (seqOfFin M n f) (ofNatIn M n) := by
  induction n with
  | zero => simp only [seqOfFin, ofNatIn_zero]; exact isSeqIn_zero
  | succ m ih => simpa [seqOfFin] using ih.snoc (f m)

private lemma mem_pairIn_seqOfFin_iff {M : Type*} [HFStructure M] [IsHFModel M]
    (n : ℕ) (f : ℕ → M) (a b : M) :
    HFStructure.mem (pairIn a b) (seqOfFin M n f) ↔
      ∃ idx < n, a = ofNatIn M idx ∧ b = f idx := by
  induction n with
  | zero => simp [seqOfFin]
  | succ m ih =>
    simp only [seqOfFin, mem_eats_iff, ih, pairIn_inj]
    refine ⟨?_, ?_⟩
    · rintro (⟨idx, hlt, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨idx, Nat.lt_succ_of_lt hlt, rfl, rfl⟩
      · exact ⟨m, Nat.lt_succ_self m, rfl, rfl⟩
    · rintro ⟨idx, hlt, rfl, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt' | rfl
      · exact Or.inl ⟨idx, hlt', rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩

private lemma mem_ofNatIn_iff {M : Type*} [HFStructure M] [IsHFModel M] {i j : ℕ} :
    HFStructure.mem (ofNatIn M i) (ofNatIn M j) ↔ i < j := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [ofNatIn_succ, mem_succIn_iff, ih, ofNatIn_inj, Nat.lt_succ_iff_lt_or_eq]

private lemma mem_succIn_ofNatIn_iff {M : Type*} [HFStructure M] [IsHFModel M] {a : M} {n : ℕ} :
    HFStructure.mem a (succIn (ofNatIn M n)) ↔ ∃ idx < n + 1, a = ofNatIn M idx := by
  induction n generalizing a with
  | zero =>
    rw [ofNatIn_zero, mem_succIn_iff]; simp
  | succ m ih =>
    rw [mem_succIn_iff, ofNatIn_succ, ih]
    refine ⟨?_, ?_⟩
    · rintro (⟨idx, hlt, rfl⟩ | rfl)
      · exact ⟨idx, Nat.lt_succ_of_lt hlt, rfl⟩
      · exact ⟨m + 1, Nat.lt_succ_self _, (ofNatIn_succ M m).symm⟩
    · rintro ⟨idx, hlt, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt' | rfl
      · exact Or.inl ⟨idx, hlt', rfl⟩
      · exact Or.inr (ofNatIn_succ M m)

private def hfTermSubterms : HFTerm → List HFTerm
  | .zero => [.zero]
  | .var i => [.var i]
  | .eats t₁ t₂ => hfTermSubterms t₁ ++ hfTermSubterms t₂ ++ [.eats t₁ t₂]

private lemma hfTermSubterms_length_pos (t : HFTerm) : 0 < (hfTermSubterms t).length := by
  cases t <;> simp [hfTermSubterms]

private lemma hfTermSubterms_last (t : HFTerm) :
    (hfTermSubterms t)[(hfTermSubterms t).length - 1]?.getD .zero = t := by
  cases t with
  | zero | var _ => rfl
  | eats t₁ t₂ => simp [hfTermSubterms]

private lemma hfTermSubterms_supp_subset (t : HFTerm) :
    ∀ {u : HFTerm}, u ∈ hfTermSubterms t → u.supp ⊆ t.supp := by
  induction t with
  | zero | var _ => simp [hfTermSubterms]
  | eats t₁ t₂ ih₁ ih₂ =>
    intro u hu
    simp only [hfTermSubterms, List.mem_append, List.mem_singleton] at hu
    rcases hu with (hu₁ | hu₂) | rfl
    · exact (ih₁ hu₁).trans (by rw [HFTerm.supp_eats]; exact Finset.subset_union_left)
    · exact (ih₂ hu₂).trans (by rw [HFTerm.supp_eats]; exact Finset.subset_union_right)
    · exact Finset.Subset.refl _

private lemma hfTermSubterms_step (t : HFTerm) :
    ∀ idx < (hfTermSubterms t).length,
      let u := (hfTermSubterms t)[idx]?.getD .zero
      u = .zero ∨ (∃ i : HFName, u = .var i) ∨
        ∃ idx₁ < idx, ∃ idx₂ < idx,
          u = .eats ((hfTermSubterms t)[idx₁]?.getD .zero)
            ((hfTermSubterms t)[idx₂]?.getD .zero) := by
  induction t with
  | zero =>
    intro idx hlt
    have hidx : idx = 0 := by simp only [hfTermSubterms, List.length_singleton] at hlt; omega
    subst hidx; exact Or.inl rfl
  | var i =>
    intro idx hlt
    have hidx : idx = 0 := by simp only [hfTermSubterms, List.length_singleton] at hlt; omega
    subst hidx; exact Or.inr (Or.inl ⟨i, rfl⟩)
  | eats t₁ t₂ ih₁ ih₂ =>
    intro idx hlt
    have hp₁ := hfTermSubterms_length_pos t₁; have hp₂ := hfTermSubterms_length_pos t₂
    have hlast₁ := hfTermSubterms_last t₁; have hlast₂ := hfTermSubterms_last t₂
    change idx < (hfTermSubterms t₁ ++ hfTermSubterms t₂ ++ [t₁.eats t₂]).length at hlt
    change (let u := (hfTermSubterms t₁ ++ hfTermSubterms t₂ ++ [t₁.eats t₂])[idx]?.getD .zero; _)
    set l₁ := hfTermSubterms t₁; set l₂ := hfTermSubterms t₂
    simp only [List.length_append, List.length_singleton] at hlt
    have hgetL : ∀ k < l₁.length, (l₁ ++ l₂ ++ [t₁.eats t₂])[k]? = l₁[k]? := fun k hk ↦ by
      rw [List.append_assoc, List.getElem?_append_left hk]
    have hgetM : ∀ k, l₁.length ≤ k → k < l₁.length + l₂.length →
        (l₁ ++ l₂ ++ [t₁.eats t₂])[k]? = l₂[k - l₁.length]? := fun k hk₁ hk₂ ↦ by
      rw [List.getElem?_append_left (by simp [hk₂]), List.getElem?_append_right hk₁]
    by_cases h₁ : idx < l₁.length
    · dsimp only
      rw [show (hfTermSubterms (t₁.eats t₂))[idx]? =
            (l₁ ++ l₂ ++ [t₁.eats t₂])[idx]? from rfl, hgetL idx h₁]
      rcases ih₁ idx h₁ with h0 | hv | ⟨i₁, hi₁, i₂, hi₂, heq⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl hv)
      · refine Or.inr (Or.inr ⟨i₁, hi₁, i₂, hi₂, ?_⟩)
        rw [show (hfTermSubterms (t₁.eats t₂))[i₁]? = (l₁ ++ l₂ ++ [t₁.eats t₂])[i₁]? from rfl,
          show (hfTermSubterms (t₁.eats t₂))[i₂]? = (l₁ ++ l₂ ++ [t₁.eats t₂])[i₂]? from rfl,
          hgetL i₁ (hi₁.trans h₁), hgetL i₂ (hi₂.trans h₁)]
        exact heq
    · by_cases h₂ : idx < l₁.length + l₂.length
      · dsimp only
        rw [show (hfTermSubterms (t₁.eats t₂))[idx]? =
              (l₁ ++ l₂ ++ [t₁.eats t₂])[idx]? from rfl,
          hgetM idx (Nat.le_of_not_lt h₁) h₂]
        rcases ih₂ (idx - l₁.length) (by omega) with h0 | hv | ⟨i₁, hi₁, i₂, hi₂, heq⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl hv)
        · refine Or.inr (Or.inr ⟨l₁.length + i₁, by omega, l₁.length + i₂, by omega, ?_⟩)
          rw [show (hfTermSubterms (t₁.eats t₂))[l₁.length + i₁]? =
              (l₁ ++ l₂ ++ [t₁.eats t₂])[l₁.length + i₁]? from rfl,
            show (hfTermSubterms (t₁.eats t₂))[l₁.length + i₂]? =
              (l₁ ++ l₂ ++ [t₁.eats t₂])[l₁.length + i₂]? from rfl,
            hgetM (l₁.length + i₁) (by omega) (by omega),
            hgetM (l₁.length + i₂) (by omega) (by omega)]
          simpa using heq
      · have hidx : idx = l₁.length + l₂.length := by omega
        subst idx; dsimp only
        have hend : (l₁ ++ l₂ ++ [t₁.eats t₂])[l₁.length + l₂.length]? = some (t₁.eats t₂) := by
          have heq : l₁.length + l₂.length = (l₁ ++ l₂).length := by simp
          rw [heq, List.getElem?_append_right (Nat.le_refl _)]; simp
        rw [show (hfTermSubterms (t₁.eats t₂))[l₁.length + l₂.length]? =
            (l₁ ++ l₂ ++ [t₁.eats t₂])[l₁.length + l₂.length]? from rfl,
          hend, Option.getD_some]
        refine Or.inr (Or.inr ⟨l₁.length - 1, by omega, l₁.length + (l₂.length - 1), by omega, ?_⟩)
        rw [show (hfTermSubterms (t₁.eats t₂))[l₁.length - 1]? =
            (l₁ ++ l₂ ++ [t₁.eats t₂])[l₁.length - 1]? from rfl,
          show (hfTermSubterms (t₁.eats t₂))[l₁.length + (l₂.length - 1)]? =
            (l₁ ++ l₂ ++ [t₁.eats t₂])[l₁.length + (l₂.length - 1)]? from rfl,
          hgetL (l₁.length - 1) (by omega), hlast₁,
          hgetM (l₁.length + (l₂.length - 1)) (by omega) (by omega)]
        have hsub : l₁.length + (l₂.length - 1) - l₁.length = l₂.length - 1 := by omega
        rw [hsub, hlast₂]

private lemma ex_ex_congr_fresh {x₁ x₂ y₁ y₂ : HFName} {A B : HFFormula} (z₁ z₂ : HFName)
    (hx₁₂ : x₁ ≠ x₂) (hy₁₂ : y₁ ≠ y₂)
    (hz₁A : z₁ ∉ (HFFormula.ex x₂ A).supp) (hz₁B : z₁ ∉ (HFFormula.ex y₂ B).supp)
    (hz₂A : z₂ ∉ A.supp) (hz₂B : z₂ ∉ B.supp)
    (hx₂z₁ : x₂ ≠ z₁) (hy₂z₁ : y₂ ≠ z₁) (hz₁₂ : z₁ ≠ z₂)
    (h : (A.subst x₁ (.var z₁)).subst x₂ (.var z₂) =
      (B.subst y₁ (.var z₁)).subst y₂ (.var z₂)) :
    HFFormula.ex x₁ (.ex x₂ A) = HFFormula.ex y₁ (.ex y₂ B) := by
  refine ex_congr_fresh z₁ hz₁A hz₁B ?_
  rw [HFFormula.subst_ex_of_fresh hx₁₂ (by simp [hx₂z₁]),
    HFFormula.subst_ex_of_fresh hy₁₂ (by simp [hy₂z₁])]
  refine ex_congr_fresh z₂ ?_ ?_ h
  · intro hm; exact (HFFormula.supp_subst_subset A x₁ (.var z₁) hm |> Finset.mem_union.1).elim
      (fun hd ↦ hz₂A (Finset.mem_sdiff.1 hd).1)
      (fun hv ↦ hz₁₂ (Finset.mem_singleton.1 (by simpa using hv)).symm)
  · intro hm; exact (HFFormula.supp_subst_subset B y₁ (.var z₁) hm |> Finset.mem_union.1).elim
      (fun hd ↦ hz₂B (Finset.mem_sdiff.1 hd).1)
      (fun hv ↦ hz₁₂ (Finset.mem_singleton.1 (by simpa using hv)).symm)

private def fixedBndSet : Finset HFName :=
  ({0, 1, 2, 3, 4, 5, 6, 7} : Finset ℕ).image HFName.ofNat

private lemma mem_fixedBndSet (n : ℕ) (hn : n < 8) : HFName.ofNat n ∈ fixedBndSet := by
  simp only [fixedBndSet, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨n, by omega, rfl⟩

end CodingHelpers

/-! #### 3.1 Variable codes (`IsVarCodeIn`, `isVarCodeForm`) -/

/-- `v` is the code of a free variable in `M` iff `v` is the successor of an internal ordinal. -/
def IsVarCodeIn (M : Type*) [HFStructure M] (v : M) : Prop :=
  ∃ j : M, IsOrdIn M j ∧ v = succIn j
theorem isVarCodeIn_def (M : Type*) [HFStructure M] (v : M) :
    IsVarCodeIn M v ↔ ∃ j : M, IsOrdIn M j ∧ v = succIn j := Iff.rfl

/-- Concrete Σ-formula expressing `IsVarCodeIn` on `t`. -/
def isVarCodeForm (t : HFTerm) : HFFormula :=
  let vj := HFName.fresh t.supp
  .ex vj (.conj (isOrdForm (.var vj)) (.eq t (HFTerm.var vj).succ))
theorem isVarCodeForm_def (t : HFTerm) :
    isVarCodeForm t =
      let vj := HFName.fresh t.supp
      .ex vj (.conj (isOrdForm (.var vj)) (.eq t (HFTerm.var vj).succ)) := by rfl

private lemma isVarCodeForm_eq_of_fresh {t : HFTerm} {vj : HFName} (ht : vj ∉ t.supp) :
    isVarCodeForm t = .ex vj (.conj (isOrdForm (.var vj)) (.eq t (HFTerm.var vj).succ)) := by
  let v₀ := HFName.fresh t.supp
  have hv₀ : v₀ ∉ t.supp := HFName.fresh_notMem t.supp
  let z := HFName.fresh (t.supp ∪ {v₀, vj})
  have hz : z ∉ t.supp ∪ {v₀, vj} := HFName.fresh_notMem _
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  rw [isVarCodeForm_def]
  change HFFormula.ex v₀ (.conj (isOrdForm (.var v₀)) (.eq t (HFTerm.var v₀).succ)) =
    HFFormula.ex vj (.conj (isOrdForm (.var vj)) (.eq t (HFTerm.var vj).succ))
  refine ex_congr_fresh z ?_ ?_ ?_
  · simp [hz.1, hz.2.1]
  · simp [hz.1, hz.2.2]
  · simp [HFTerm.subst_eq_self_of_notMem_supp hv₀, HFTerm.subst_eq_self_of_notMem_supp ht]

@[simp, grind =] theorem supp_isVarCodeForm (t : HFTerm) : (isVarCodeForm t).supp = t.supp := by
  have hvj : HFName.fresh t.supp ∉ t.supp := HFName.fresh_notMem t.supp
  rw [isVarCodeForm_def]; ext a; simp; grind

@[simp, grind =] theorem subst_isVarCodeForm (t : HFTerm) (i : HFName) (x : HFTerm) :
    (isVarCodeForm t).subst i x = isVarCodeForm (t.subst i x) := by
  let av := t.supp ∪ (t.subst i x).supp ∪ {i} ∪ x.supp
  let z := HFName.fresh av
  have hz : z ∉ av := HFName.fresh_notMem av
  simp only [av, Finset.mem_union, Finset.mem_singleton, not_or] at hz
  rcases hz with ⟨⟨⟨hzt, hzts⟩, hzi⟩, hzx⟩
  rw [isVarCodeForm_eq_of_fresh hzt, isVarCodeForm_eq_of_fresh hzts,
    HFFormula.subst_ex_of_fresh (Ne.symm hzi) hzx]
  simp [hzi]

@[simp, grind =] theorem evalIn_isVarCodeForm (M : Type*) [HFStructure M] (e : HFName → M)
    (t : HFTerm) : (isVarCodeForm t).evalIn M e ↔ IsVarCodeIn M (t.evalIn M e) := by
  have hvj : HFName.fresh t.supp ∉ t.supp := HFName.fresh_notMem t.supp
  rw [isVarCodeForm_def, HFFormula.evalIn_ex, isVarCodeIn_def]
  refine exists_congr fun j ↦ ?_
  rw [HFFormula.evalIn_conj, evalIn_isOrdForm, HFFormula.evalIn_eq, HFTerm.evalIn_succ_eq_succIn]
  simp only [HFTerm.evalIn_var, Function.update_self]
  rw [HFTerm.evalIn_congr M fun k hk ↦
    Function.update_of_ne (fun h : k = HFName.fresh t.supp ↦ hvj (h ▸ hk)) j e]

section VarCodeInModel
variable {M : Type*} [HFStructure M] [IsHFModel M]

/-- Every variable code in an `IsHFModel` is a non-zero internal ordinal. -/
theorem IsVarCodeIn.isOrdIn {v : M} (hv : IsVarCodeIn M v) : IsOrdIn M v := by
  obtain ⟨j, hj, rfl⟩ := hv; exact hj.succIn

/-- Variable codes are non-zero in any `IsHFModel`. -/
theorem IsVarCodeIn.ne_zero {v : M} (hv : IsVarCodeIn M v) : v ≠ HFStructure.zero := by
  obtain ⟨j, _, rfl⟩ := hv; exact succIn_ne_zero j

@[simp] theorem not_isVarCodeIn_zero : ¬ IsVarCodeIn M HFStructure.zero :=
  fun h ↦ h.ne_zero rfl

/-- Every positive numeral `ofNatIn M (n + 1)` is a variable code. -/
theorem isVarCodeIn_ofNatIn_succ (n : ℕ) : IsVarCodeIn M (ofNatIn M (n + 1)) :=
  ⟨ofNatIn M n, isOrdIn_ofNatIn n, ofNatIn_succ M n⟩

/-- Evaluating `quotTerm (.var i)` in any `IsHFModel M` yields a valid variable code. -/
theorem isVarCodeIn_evalIn_quotTerm_var (e : HFName → M) (i : HFName) :
    IsVarCodeIn M ((quotTerm (.var i)).evalIn M e) := by
  rw [quotTerm_var, HFTerm.evalIn_ofNat]; exact isVarCodeIn_ofNatIn_succ i.idx

end VarCodeInModel

/-! #### 3.2 Constant-term codes (`IsConstTermIn`, `isConstTermForm`) -/

/-- `x` is the code of a closed (`ground`) term in `M` when it is built from `0` and `qEatsIn`
via a finite internal sequence. -/
def IsConstTermIn (M : Type*) [HFStructure M] (x : M) : Prop :=
  ∃ k s : M, IsSeqIn M s (succIn k) ∧ HFStructure.mem (pairIn k x) s ∧
    ∀ m u : M, HFStructure.mem m (succIn k) → HFStructure.mem (pairIn m u) s →
      u = HFStructure.zero ∨
        ∃ m₁ m₂ u₁ u₂ : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
          HFStructure.mem (pairIn m₁ u₁) s ∧ HFStructure.mem (pairIn m₂ u₂) s ∧
          u = qEatsIn u₁ u₂
theorem isConstTermIn_def (M : Type*) [HFStructure M] (x : M) :
    IsConstTermIn M x ↔
      ∃ k s : M, IsSeqIn M s (succIn k) ∧ HFStructure.mem (pairIn k x) s ∧
        ∀ m u : M, HFStructure.mem m (succIn k) → HFStructure.mem (pairIn m u) s →
          u = HFStructure.zero ∨
            ∃ m₁ m₂ u₁ u₂ : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
              HFStructure.mem (pairIn m₁ u₁) s ∧ HFStructure.mem (pairIn m₂ u₂) s ∧
              u = qEatsIn u₁ u₂ := Iff.rfl

private def constTermStepForm (vk vs : HFName) : HFFormula :=
  let vm := HFName.ofNat 0; let vu := HFName.ofNat 1
  let vm₁ := HFName.ofNat 2; let vm₂ := HFName.ofNat 3
  let vu₁ := HFName.ofNat 4; let vu₂ := HFName.ofNat 5
  .all2 vm (HFTerm.var vk).succ (.ex vu (.conj
    (.mem ((HFTerm.var vm).pair (.var vu)) (.var vs))
    (.disj (.eq (.var vu) .zero)
      (.ex2 vm₁ (.var vm) (.ex2 vm₂ (.var vm) (.ex vu₁ (.ex vu₂
        (.conj (.mem ((HFTerm.var vm₁).pair (.var vu₁)) (.var vs))
          (.conj (.mem ((HFTerm.var vm₂).pair (.var vu₂)) (.var vs))
            (.eq (.var vu) (qEats (.var vu₁) (.var vu₂))))))))))))

private lemma supp_constTermStepForm {vk vs : HFName}
    (hvk : vk ∉ fixedBndSet) (hvs : vs ∉ fixedBndSet) :
    (constTermStepForm vk vs).supp = {vk, vs} := by
  have hb : ∀ n < 8, vk ≠ HFName.ofNat n ∧ vs ≠ HFName.ofNat n := fun n hn ↦
    ⟨fun h ↦ hvk (h ▸ mem_fixedBndSet n hn), fun h ↦ hvs (h ▸ mem_fixedBndSet n hn)⟩
  ext a; simp [constTermStepForm]; grind

private lemma subst_constTermStepForm {vk vs i z : HFName}
    (hi : i ∉ fixedBndSet) (hz : z ∉ fixedBndSet) :
    (constTermStepForm vk vs).subst i (.var z) =
      constTermStepForm (if i = vk then z else vk) (if i = vs then z else vs) := by
  have hb : ∀ n < 8, i ≠ HFName.ofNat n ∧ HFName.ofNat n ∉ (HFTerm.var z).supp := fun n hn ↦
    ⟨fun h ↦ hi (h ▸ mem_fixedBndSet n hn),
      by simp [show HFName.ofNat n ≠ z from fun h ↦ hz (h ▸ mem_fixedBndSet n hn)]⟩
  simp only [constTermStepForm,
    HFFormula.subst_all2_of_fresh (hb 0 (by omega)).1 (hb 0 (by omega)).2,
    HFFormula.subst_ex_of_fresh (hb 1 (by omega)).1 (hb 1 (by omega)).2,
    HFFormula.subst_ex2_of_fresh (hb 2 (by omega)).1 (hb 2 (by omega)).2,
    HFFormula.subst_ex2_of_fresh (hb 3 (by omega)).1 (hb 3 (by omega)).2,
    HFFormula.subst_ex_of_fresh (hb 4 (by omega)).1 (hb 4 (by omega)).2,
    HFFormula.subst_ex_of_fresh (hb 5 (by omega)).1 (hb 5 (by omega)).2,
    HFFormula.subst_conj, HFFormula.subst_disj, HFFormula.subst_mem, HFFormula.subst_eq,
    HFTerm.subst_succ, HFTerm.subst_pair, HFTerm.subst_zero, subst_qEats,
    HFTerm.subst_var_of_ne (hb 0 (by omega)).1.symm,
    HFTerm.subst_var_of_ne (hb 1 (by omega)).1.symm,
    HFTerm.subst_var_of_ne (hb 2 (by omega)).1.symm,
    HFTerm.subst_var_of_ne (hb 3 (by omega)).1.symm,
    HFTerm.subst_var_of_ne (hb 4 (by omega)).1.symm,
    HFTerm.subst_var_of_ne (hb 5 (by omega)).1.symm,
    HFTerm.subst_var]
  by_cases h1 : i = vk <;> by_cases h2 : i = vs <;> [subst h1 h2; subst h1; subst h2; skip] <;>
    simp [*]

/-- Concrete Σ-formula expressing `IsConstTermIn` on `t` with zero negations or implications
outside `isSeqForm`. -/
def isConstTermForm (t : HFTerm) : HFFormula :=
  let av := t.supp ∪ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset ℕ).image HFName.ofNat
  let vk := HFName.freshN av 1; let vs := HFName.freshN av 2
  .ex vk (.ex vs (.conj (isSeqForm (.var vs) (HFTerm.var vk).succ)
    (.conj (.mem ((HFTerm.var vk).pair t) (.var vs)) (constTermStepForm vk vs))))
theorem isConstTermForm_def (t : HFTerm) :
    isConstTermForm t =
      let av := t.supp ∪ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset ℕ).image HFName.ofNat
      let vk := HFName.freshN av 1; let vs := HFName.freshN av 2
      .ex vk (.ex vs (.conj (isSeqForm (.var vs) (HFTerm.var vk).succ)
        (.conj (.mem ((HFTerm.var vk).pair t) (.var vs))
          (.all2 (.ofNat 0) (HFTerm.var vk).succ (.ex (.ofNat 1) (.conj
            (.mem ((HFTerm.var (.ofNat 0)).pair (.var (.ofNat 1))) (.var vs))
            (.disj (.eq (.var (.ofNat 1)) .zero)
              (.ex2 (.ofNat 2) (.var (.ofNat 0)) (.ex2 (.ofNat 3) (.var (.ofNat 0))
                (.ex (.ofNat 4) (.ex (.ofNat 5)
                  (.conj (.mem ((HFTerm.var (.ofNat 2)).pair (.var (.ofNat 4))) (.var vs))
                    (.conj (.mem ((HFTerm.var (.ofNat 3)).pair (.var (.ofNat 5))) (.var vs))
                      (.eq (.var (.ofNat 1))
                        (qEats (.var (.ofNat 4)) (.var (.ofNat 5))))))))))))))))) := by rfl

private lemma isConstTermForm_eq_of_fresh {t : HFTerm} {vk vs : HFName}
    (hvkt : vk ∉ t.supp) (hvst : vs ∉ t.supp)
    (hvkf : vk ∉ fixedBndSet) (hvsf : vs ∉ fixedBndSet) (hne : vk ≠ vs) :
    isConstTermForm t = .ex vk (.ex vs (.conj (isSeqForm (.var vs) (HFTerm.var vk).succ)
      (.conj (.mem ((HFTerm.var vk).pair t) (.var vs)) (constTermStepForm vk vs)))) := by
  let av₀ := t.supp ∪ fixedBndSet
  let vk₀ := HFName.freshN av₀ 1; let vs₀ := HFName.freshN av₀ 2
  have hk₀ : vk₀ ∉ t.supp ∧ vk₀ ∉ fixedBndSet :=
    by simpa [vk₀, av₀] using HFName.freshN_notMem av₀ 1
  have hs₀ : vs₀ ∉ t.supp ∧ vs₀ ∉ fixedBndSet :=
    by simpa [vs₀, av₀] using HFName.freshN_notMem av₀ 2
  have hne₀ : vk₀ ≠ vs₀ := (HFName.freshN_injective av₀).ne (by decide)
  let av := av₀ ∪ {vk₀, vs₀, vk, vs}
  let z₁ := HFName.freshN av 1; let z₂ := HFName.freshN av 2
  have hz₁ : z₁ ∉ av := HFName.freshN_notMem av 1
  have hz₂ : z₂ ∉ av := HFName.freshN_notMem av 2
  have hz₁₂ : z₁ ≠ z₂ := (HFName.freshN_injective av).ne (by decide)
  simp only [av, av₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz₁ hz₂
  change HFFormula.ex vk₀ (.ex vs₀ (.conj (isSeqForm (.var vs₀) (HFTerm.var vk₀).succ)
    (.conj (.mem ((HFTerm.var vk₀).pair t) (.var vs₀)) (constTermStepForm vk₀ vs₀)))) =
    HFFormula.ex vk (.ex vs (.conj (isSeqForm (.var vs) (HFTerm.var vk).succ)
      (.conj (.mem ((HFTerm.var vk).pair t) (.var vs)) (constTermStepForm vk vs))))
  have hnot₂ : ∀ {a b c : HFName},
      a ∉ t.supp → a ≠ b → a ≠ c → b ∉ fixedBndSet → c ∉ fixedBndSet →
      a ∉ (HFFormula.conj (isSeqForm (.var c) (HFTerm.var b).succ)
        (.conj (.mem ((HFTerm.var b).pair t) (.var c)) (constTermStepForm b c))).supp := by
    intro a b c hat hab hac hb hc hmem
    simp only [HFFormula.supp_conj, supp_isSeqForm, HFTerm.supp_var, HFTerm.supp_succ,
      HFFormula.supp_mem, HFTerm.supp_pair, supp_constTermStepForm hb hc,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
    tauto
  refine ex_ex_congr_fresh z₁ z₂ hne₀ hne ?_ ?_
    (hnot₂ hz₂.1.1 hz₂.2.1 hz₂.2.2.1 hk₀.2 hs₀.2)
    (hnot₂ hz₂.1.1 hz₂.2.2.2.1 hz₂.2.2.2.2 hvkf hvsf)
    (Ne.symm hz₁.2.2.1) (Ne.symm hz₁.2.2.2.2) hz₁₂ ?_
  · rw [HFFormula.supp_ex, Finset.mem_sdiff]; rintro ⟨hm, _⟩
    exact hnot₂ hz₁.1.1 hz₁.2.1 hz₁.2.2.1 hk₀.2 hs₀.2 hm
  · rw [HFFormula.supp_ex, Finset.mem_sdiff]; rintro ⟨hm, _⟩
    exact hnot₂ hz₁.1.1 hz₁.2.2.2.1 hz₁.2.2.2.2 hvkf hvsf hm
  · simp only [HFFormula.subst_conj, subst_isSeqForm, HFFormula.subst_mem, HFTerm.subst_pair,
      HFTerm.subst_succ, HFTerm.subst_var_self,
      HFTerm.subst_var_of_ne (Ne.symm hne₀), HFTerm.subst_var_of_ne (Ne.symm hne),
      HFTerm.subst_eq_self_of_notMem_supp hk₀.1, HFTerm.subst_eq_self_of_notMem_supp hs₀.1,
      HFTerm.subst_eq_self_of_notMem_supp hvkt, HFTerm.subst_eq_self_of_notMem_supp hvst,
      subst_constTermStepForm hk₀.2 hz₁.1.2, subst_constTermStepForm hvkf hz₁.1.2,
      ↓reduceIte, hne₀, hne]
    rw [HFTerm.subst_var_of_ne hz₁.2.2.1, HFTerm.subst_var_of_ne hz₁.2.2.2.2,
      subst_constTermStepForm hs₀.2 hz₂.1.2, subst_constTermStepForm hvsf hz₂.1.2]
    simp [Ne.symm hz₁.2.2.1, Ne.symm hz₁.2.2.2.2]

@[simp, grind =] theorem supp_isConstTermForm (t : HFTerm) :
    (isConstTermForm t).supp = t.supp := by
  let av := t.supp ∪ fixedBndSet
  let vk := HFName.freshN av 1; let vs := HFName.freshN av 2
  have hk : vk ∉ t.supp ∧ vk ∉ fixedBndSet := by simpa [vk, av] using HFName.freshN_notMem av 1
  have hs : vs ∉ t.supp ∧ vs ∉ fixedBndSet := by simpa [vs, av] using HFName.freshN_notMem av 2
  have hne : vk ≠ vs := (HFName.freshN_injective av).ne (by decide)
  rw [isConstTermForm_eq_of_fresh hk.1 hs.1 hk.2 hs.2 hne]
  ext a
  simp only [HFFormula.supp_ex, HFFormula.supp_conj, supp_isSeqForm, HFTerm.supp_var,
    HFTerm.supp_succ, HFFormula.supp_mem, HFTerm.supp_pair, supp_constTermStepForm hk.2 hs.2,
    Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  have h1 : a ∈ t.supp → a ≠ vk := fun h heq ↦ hk.1 (heq ▸ h)
  have h2 : a ∈ t.supp → a ≠ vs := fun h heq ↦ hs.1 (heq ▸ h)
  tauto

@[simp, grind =] theorem subst_isConstTermForm (t : HFTerm) (i : HFName) (x : HFTerm) :
    (isConstTermForm t).subst i x = isConstTermForm (t.subst i x) := by
  let av := t.supp ∪ (t.subst i x).supp ∪ {i} ∪ x.supp ∪ fixedBndSet
  let vk := HFName.freshN av 1; let vs := HFName.freshN av 2
  have hvk : vk ∉ av := HFName.freshN_notMem av 1
  have hvs : vs ∉ av := HFName.freshN_notMem av 2
  have hne : vk ≠ vs := (HFName.freshN_injective av).ne (by decide)
  simp only [av, Finset.mem_union, Finset.mem_singleton, not_or] at hvk hvs
  rw [isConstTermForm_eq_of_fresh hvk.1.1.1.1 hvs.1.1.1.1 hvk.2 hvs.2 hne,
    isConstTermForm_eq_of_fresh hvk.1.1.1.2 hvs.1.1.1.2 hvk.2 hvs.2 hne,
    HFFormula.subst_ex_of_fresh (Ne.symm hvk.1.1.2) hvk.1.2,
    HFFormula.subst_ex_of_fresh (Ne.symm hvs.1.1.2) hvs.1.2]
  have hstep : (constTermStepForm vk vs).subst i x = constTermStepForm vk vs :=
    HFFormula.subst_eq_self_of_notMem_supp
      (by simp [supp_constTermStepForm hvk.2 hvs.2, Ne.symm hvk.1.1.2, Ne.symm hvs.1.1.2]) x
  simp [hvk.1.1.2, hvs.1.1.2, hstep]

section ConstTermInModel
variable {M : Type*} [HFStructure M] [IsHFModel M]

omit [IsHFModel M] in
private lemma evalIn_constTermStepForm (e : HFName → M) {vk vs : HFName}
    (hvk : vk ∉ fixedBndSet) (hvs : vs ∉ fixedBndSet) (hne : vk ≠ vs) (k s : M) :
    (constTermStepForm vk vs).evalIn M (Function.update (Function.update e vk k) vs s) ↔
      ∀ m : M, HFStructure.mem m (succIn k) →
        ∃ u : M, HFStructure.mem (pairIn m u) s ∧
          (u = HFStructure.zero ∨
            ∃ m₁ m₂ u₁ u₂ : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
              HFStructure.mem (pairIn m₁ u₁) s ∧ HFStructure.mem (pairIn m₂ u₂) s ∧
              u = qEatsIn u₁ u₂) := by
  have hb : ∀ n < 8, vk ≠ HFName.ofNat n ∧ vs ≠ HFName.ofNat n := fun n hn ↦
    ⟨fun h ↦ hvk (h ▸ mem_fixedBndSet n hn), fun h ↦ hvs (h ▸ mem_fixedBndSet n hn)⟩
  let env0 := Function.update (Function.update e vk k) vs s
  rw [constTermStepForm, HFFormula.evalIn_all2_of_notMem_supp M env0
    (by simp [(hb 0 (by omega)).1.symm])]
  simp only [env0, HFTerm.evalIn_succ_eq_succIn, HFTerm.evalIn_var,
    Function.update_of_ne hne, Function.update_self]
  refine forall_congr' fun m ↦ imp_congr_right fun _ ↦ ?_
  simp only [HFFormula.evalIn_ex, HFFormula.evalIn_conj, HFFormula.evalIn_disj,
    HFFormula.evalIn_mem, HFFormula.evalIn_eq, HFTerm.evalIn_pair, HFTerm.evalIn_zero]
  refine exists_congr fun u ↦ ?_
  have hvu_m : HFName.ofNat 2 ∉ (HFTerm.var (.ofNat 0)).supp := by simp
  have hvu_m2 : HFName.ofNat 3 ∉ (HFTerm.var (.ofNat 0)).supp := by simp
  have h01 : HFName.ofNat 0 ≠ .ofNat 1 := by simp
  rw [HFFormula.evalIn_ex2_of_notMem_supp M _ hvu_m]
  simp only [HFTerm.evalIn_var, Function.update_self,
    Function.update_of_ne h01, Function.update_of_ne (hb 1 (by omega)).2,
    Function.update_of_ne (hb 0 (by omega)).2]
  refine and_congr_right' (or_congr_right ?_)
  have hex2 : (∃ m₁ : M, HFStructure.mem m₁ m ∧
      (HFFormula.ex2 (.ofNat 3) (.var (.ofNat 0)) (.ex (.ofNat 4) (.ex (.ofNat 5)
        (.conj (.mem ((HFTerm.var (.ofNat 2)).pair (.var (.ofNat 4))) (.var vs))
          (.conj (.mem ((HFTerm.var (.ofNat 3)).pair (.var (.ofNat 5))) (.var vs))
            (.eq (.var (.ofNat 1)) (qEats (.var (.ofNat 4)) (.var (.ofNat 5))))))))).evalIn M
        (Function.update (Function.update (Function.update env0 (.ofNat 0) m) (.ofNat 1) u)
          (.ofNat 2) m₁)) ↔
      ∃ m₁ m₂ u₁ u₂ : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
        HFStructure.mem (pairIn m₁ u₁) s ∧ HFStructure.mem (pairIn m₂ u₂) s ∧
        u = qEatsIn u₁ u₂ := by
    constructor
    · rintro ⟨m₁, hm₁, hrest⟩
      rw [HFFormula.evalIn_ex2_of_notMem_supp M _ hvu_m2] at hrest
      obtain ⟨m₂, hm₂, u₁, u₂, hbody⟩ := by
        simpa [HFFormula.evalIn_ex] using hrest
      have hbody' : HFStructure.mem (pairIn m₁ u₁) s ∧ HFStructure.mem (pairIn m₂ u₂) s ∧
          u = qEatsIn u₁ u₂ := by
        simpa [env0, (hb 5 (by omega)).2, (hb 4 (by omega)).2, (hb 3 (by omega)).2,
          (hb 2 (by omega)).2, (hb 1 (by omega)).2, (hb 0 (by omega)).2] using hbody
      have hm₂' : HFStructure.mem m₂ m := by simpa using hm₂
      exact ⟨m₁, m₂, u₁, u₂, hm₁, hm₂', hbody'.1, hbody'.2.1, hbody'.2.2⟩
    · rintro ⟨m₁, m₂, u₁, u₂, hm₁, hm₂, h1, h2, h3⟩
      refine ⟨m₁, hm₁, ?_⟩
      rw [HFFormula.evalIn_ex2_of_notMem_supp M _ hvu_m2]
      refine ⟨m₂, by simpa using hm₂, ?_⟩
      rw [HFFormula.evalIn_ex]; refine ⟨u₁, ?_⟩
      rw [HFFormula.evalIn_ex]; refine ⟨u₂, ?_⟩
      simp [env0, (hb 5 (by omega)).2, (hb 4 (by omega)).2, (hb 3 (by omega)).2,
        (hb 2 (by omega)).2, (hb 1 (by omega)).2, (hb 0 (by omega)).2, h1, h2, h3]
  exact hex2

@[simp, grind =] theorem evalIn_isConstTermForm (e : HFName → M) (t : HFTerm) :
    (isConstTermForm t).evalIn M e ↔ IsConstTermIn M (t.evalIn M e) := by
  let av := t.supp ∪ fixedBndSet
  let vk := HFName.freshN av 1; let vs := HFName.freshN av 2
  have hvk : vk ∉ t.supp ∧ vk ∉ fixedBndSet := by simpa [vk, av] using HFName.freshN_notMem av 1
  have hvs : vs ∉ t.supp ∧ vs ∉ fixedBndSet := by simpa [vs, av] using HFName.freshN_notMem av 2
  have hne : vk ≠ vs := (HFName.freshN_injective av).ne (by decide)
  rw [isConstTermForm_eq_of_fresh hvk.1 hvs.1 hvk.2 hvs.2 hne, HFFormula.evalIn_ex,
    isConstTermIn_def]
  refine exists_congr fun k ↦ ?_
  rw [HFFormula.evalIn_ex]
  refine exists_congr fun s ↦ ?_
  rw [HFFormula.evalIn_conj, HFFormula.evalIn_conj, evalIn_isSeqForm,
    evalIn_constTermStepForm e hvk.2 hvs.2 hne k s]
  have ht_eq : t.evalIn M (Function.update (Function.update e vk k) vs s) = t.evalIn M e :=
    HFTerm.evalIn_congr M fun a ha ↦ by
      rw [Function.update_of_ne (fun h : a = vs ↦ hvs.1 (h ▸ ha)),
        Function.update_of_ne (fun h : a = vk ↦ hvk.1 (h ▸ ha))]
  simp only [HFFormula.evalIn_mem, HFTerm.evalIn_pair, HFTerm.evalIn_succ_eq_succIn,
    HFTerm.evalIn_var, Function.update_of_ne hne, Function.update_self, ht_eq]
  refine and_congr_right fun hs ↦ and_congr_right fun _ ↦ ⟨fun h m u hm hu ↦ ?_, fun h m hm ↦ ?_⟩
  · obtain ⟨u', hu', hstep⟩ := h m hm; exact (hs.unique_val hu hu') ▸ hstep
  · obtain ⟨u, hu⟩ := ((isSeqIn_def M s (succIn k)).1 hs).2.2.1 m hm
    exact ⟨u, hu, h m u hm hu⟩

/-- In any `IsHFModel M`, the evaluated Gödel code `⌜t⌝` of every closed term `t` satisfies
`IsConstTermIn M`. -/
theorem isConstTermIn_quotTerm (e : HFName → M) {t : HFTerm} (ht : t.IsClosed) :
    IsConstTermIn M ((quotTerm t).evalIn M e) := by
  let l := hfTermSubterms t
  have hpos : 0 < l.length := hfTermSubterms_length_pos t
  let n := l.length - 1
  have hn : n + 1 = l.length := Nat.sub_add_cancel hpos
  let f : ℕ → M := fun idx ↦ (quotTerm (l[idx]?.getD .zero)).evalIn M e
  refine ⟨ofNatIn M n, seqOfFin M (n + 1) f, ?_, ?_, ?_⟩
  · simpa [ofNatIn_succ] using isSeqIn_seqOfFin (n + 1) f
  · rw [mem_pairIn_seqOfFin_iff]
    refine ⟨n, Nat.lt_succ_self n, rfl, ?_⟩
    dsimp only [f]
    have hlast : l[n]?.getD .zero = t := hfTermSubterms_last t
    rw [hlast]
  · intro m u hm hu
    obtain ⟨idx, hlt, rfl⟩ := mem_succIn_ofNatIn_iff.1 hm
    obtain ⟨idx', hlt', heq_m, rfl⟩ := (mem_pairIn_seqOfFin_iff (n + 1) f _ _).1 hu
    obtain rfl : idx = idx' := ofNatIn_inj.1 heq_m
    have hlt_l : idx < l.length := by omega
    rcases hfTermSubterms_step t idx hlt_l with h0 | ⟨i, hvar⟩ | ⟨i₁, hi₁, i₂, hi₂, heats⟩
    · left; dsimp only [f, l]; rw [h0, quotTerm_zero, HFTerm.evalIn_zero]
    · exfalso
      have hmem : l[idx]?.getD .zero ∈ l := by
        rw [List.getElem?_eq_getElem hlt_l, Option.getD_some]
        exact List.getElem_mem hlt_l
      have hsub := hfTermSubterms_supp_subset t hmem
      rw [hvar, (HFTerm.isClosed_iff t).1 ht] at hsub
      exact Finset.notMem_empty i (hsub (by simp))
    · right
      refine ⟨ofNatIn M i₁, ofNatIn M i₂, f i₁, f i₂, mem_ofNatIn_iff.2 hi₁,
        mem_ofNatIn_iff.2 hi₂, ?_, ?_, ?_⟩
      · exact (mem_pairIn_seqOfFin_iff (n + 1) f _ _).2 ⟨i₁, by omega, rfl, rfl⟩
      · exact (mem_pairIn_seqOfFin_iff (n + 1) f _ _).2 ⟨i₂, by omega, rfl, rfl⟩
      · dsimp only [f, l]; rw [heats, quotTerm_eats, evalIn_qEats]

end ConstTermInModel

end Papers.arxiv_2104_14260
