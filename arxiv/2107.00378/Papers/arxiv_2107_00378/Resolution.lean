module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Wörz, Jan-Hendrik Lorenz, "Evidence
   for Long-Tails in SLS Algorithms", arXiv:2107.00378, https://arxiv.org/abs/2107.00378.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.ClauseSet.Basic
public import CslibFrontier.Logics.Propositional.Resolution
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Width-Bounded Resolution Closure and Logical Equivalence for `Alfa`

This module formalizes Section 2 (`main.tex:301`) and Section 3 (``,
``, ``, Definition ``, `main.tex:363-421`)
of Florian Wörz and Jan-Hendrik Lorenz, *Evidence for Long-Tails in SLS Algorithms*
(`arXiv:2107.00378`), directly on top of `Cslib.Logic.PL.ClauseSet` and
`Cslib.Logic.PL.Clause.resolvent`, under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2107_00378.FinClause`, `Papers.arxiv_2107_00378.FinClause.Sat`,
  `Papers.arxiv_2107_00378.ClauseFamilySat`,
  `Papers.arxiv_2107_00378.ClauseFamilyImpliesClause`,
  `Papers.arxiv_2107_00378.ClauseFamilyImplies`, `Papers.arxiv_2107_00378.LogicallyEquiv`
  (`main.tex:301`): set-based propositional clauses, satisfaction, logical implication `F ⊨ C`
  and `F ⊨ L`, and logical equivalence.
* `Papers.arxiv_2107_00378.IsFinResolvent`, `Papers.arxiv_2107_00378.resStep`,
  `Papers.arxiv_2107_00378.resIter`, `Papers.arxiv_2107_00378.resClosure`
  (Definition ``, `main.tex:407-421`): the width-`w` resolution operators
  `Res_w(F)`, `Res_w^n(F)`, and `Res_w^*(F)`.
* `Papers.arxiv_2107_00378.resClosureFinset`, `Papers.arxiv_2107_00378.resSamplePMF`
  (Algorithms `` and ``, `main.tex:372-404`): the finite
  width-`w` resolution closure of a finite `ClauseSet V` and independent inclusion sampling of
  resolvents `L ⊆ Res_w^*(F) \ F` with probability `p ∈ [0, 1]`.

## Main results

* `Papers.arxiv_2107_00378.isFinResolvent_sound`: soundness of resolution on finite clauses.
* `Papers.arxiv_2107_00378.resClosure_sound`: every clause in `Res_w^*(F)` is logically
  implied by `F` (`F ⊨ Res_w^*(F)`).
* `Papers.arxiv_2107_00378.logicallyEquiv_union_of_subset_resClosure`: for any subset
  `L ⊆ Res_w^*(F)`, the augmented formula `F ∪ L` is logically equivalent to `F`.
* `Papers.arxiv_2107_00378.resClosure_finite_of_clauseSet`: for a finite `ClauseSet V`,
  `Res_w^*(F)` is finite and stabilizes in finitely many iterations.
* `Papers.arxiv_2107_00378.resSamplePMF_support_logicallyEquiv`: every resolvent set `L` in
  the support of Algorithm `` satisfies `F ⊨ L` and `F ∪ L` is logically
  equivalent to `F`.
-/

public section

noncomputable section

open Cslib.Logic.PL Finset Set
open scoped ENNReal

namespace Papers.arxiv_2107_00378

variable {V : Type*}

/-! ### Clauses, Satisfaction, and Logical Implication -/

/-- A propositional clause represented as a finite set of literals, matching
`Cslib.Logic.PL.ClauseSet V = Finset (Finset (Literal V))`. -/
abbrev FinClause (V : Type*) := Finset (Literal V)

/-- Complete truth assignment `σ` satisfies finite clause `C` if some literal of `C` holds. -/
def FinClause.Sat (C : FinClause V) (σ : V → Bool) : Prop :=
  ∃ l ∈ C, σ l.1 = l.2

/-- Characterization of `FinClause.Sat`. -/
theorem finClause_sat_iff {C : FinClause V} {σ : V → Bool} :
    C.Sat σ ↔ ∃ l ∈ C, σ l.1 = l.2 := by
  rfl

/-- Bridge between `FinClause.Sat` and `Cslib.Logic.PL.Clause.eval`. -/
theorem finClause_sat_toFinset_iff [DecidableEq V] (c : Clause V) (σ : V → Bool) :
    FinClause.Sat c.toFinset σ ↔ c.eval σ = true := by
  simp [FinClause.Sat, Clause.eval_eq_true_iff]

/-- Complete truth assignment `σ` satisfies a family of clauses `F` if it satisfies every
clause in `F`. -/
def ClauseFamilySat (F : Set (FinClause V)) (σ : V → Bool) : Prop :=
  ∀ C ∈ F, C.Sat σ

/-- Membership characterization of `ClauseFamilySat`. -/
theorem clauseFamilySat_iff {F : Set (FinClause V)} {σ : V → Bool} :
    ClauseFamilySat F σ ↔ ∀ C ∈ F, C.Sat σ := by
  rfl

/-- Bridge between `ClauseFamilySat` on a coerced `ClauseSet V` and `ClauseSet.Sat`. -/
theorem clauseFamilySat_coe_iff (F : ClauseSet V) (σ : V → Bool) :
    ClauseFamilySat (F : Set (FinClause V)) σ ↔ F.Sat σ := by
  rfl

/-- Formula `F` *logically implies* clause `C` (`F ⊨ C`, `main.tex:301`) if every complete
truth assignment satisfying `F` also satisfies `C`. -/
def ClauseFamilyImpliesClause (F : Set (FinClause V)) (C : FinClause V) : Prop :=
  ∀ σ : V → Bool, ClauseFamilySat F σ → C.Sat σ

/-- Semantic characterization of `ClauseFamilyImpliesClause`. -/
theorem clauseFamilyImpliesClause_iff {F : Set (FinClause V)} {C : FinClause V} :
    ClauseFamilyImpliesClause F C ↔ ∀ σ : V → Bool, ClauseFamilySat F σ → C.Sat σ := by
  rfl

/-- Formula `F` *logically implies* clause set `L` (`F ⊨ L`, `main.tex:301`) if `F ⊨ C` for
every `C ∈ L`. -/
def ClauseFamilyImplies (F L : Set (FinClause V)) : Prop :=
  ∀ C ∈ L, ClauseFamilyImpliesClause F C

/-- Semantic characterization of `ClauseFamilyImplies`. -/
theorem clauseFamilyImplies_iff {F L : Set (FinClause V)} :
    ClauseFamilyImplies F L ↔ ∀ C ∈ L, ClauseFamilyImpliesClause F C := by
  rfl

/-- Two clause families are *logically equivalent* if they have the same satisfying assignments. -/
def LogicallyEquiv (F G : Set (FinClause V)) : Prop :=
  ∀ σ : V → Bool, ClauseFamilySat F σ ↔ ClauseFamilySat G σ

/-- Semantic characterization of `LogicallyEquiv`. -/
theorem logicallyEquiv_iff {F G : Set (FinClause V)} :
    LogicallyEquiv F G ↔ ∀ σ : V → Bool, ClauseFamilySat F σ ↔ ClauseFamilySat G σ := by
  rfl

/-- Adding any clause set `L` logically implied by `F` yields a formula `F ∪ L` logically
equivalent to `F` (`main.tex:194, 301, 368`). -/
theorem logicallyEquiv_union_of_implies {F L : Set (FinClause V)} (h : ClauseFamilyImplies F L) :
    LogicallyEquiv F (F ∪ L) := by
  intro σ
  constructor
  · intro hσ C hC
    rcases hC with hCF | hCL
    · exact hσ C hCF
    · exact h C hCL σ hσ
  · intro hσ C hCF
    exact hσ C (Or.inl hCF)

/-! ### Width-`w` Resolution Closure (Definition ``) -/

section Resolution

variable [DecidableEq V]

/-- `R` is a resolvent of finite clauses `C₁` and `C₂` on variable `v` if `(v, true) ∈ C₁`,
`(v, false) ∈ C₂`, and `R = (C₁.erase (v, true)) ∪ (C₂.erase (v, false))`. -/
def IsFinResolvent (C₁ C₂ R : FinClause V) : Prop :=
  ∃ v : V, (v, true) ∈ C₁ ∧ (v, false) ∈ C₂ ∧
    R = (C₁.erase (v, true)) ∪ (C₂.erase (v, false))

/-- Characterization of `IsFinResolvent`. -/
theorem isFinResolvent_iff {C₁ C₂ R : FinClause V} :
    IsFinResolvent C₁ C₂ R ↔
      ∃ v : V, (v, true) ∈ C₁ ∧ (v, false) ∈ C₂ ∧
        R = (C₁.erase (v, true)) ∪ (C₂.erase (v, false)) := by
  rfl

/-- Bridge to `Cslib.Logic.PL.Clause.resolvent`: taking `List.toFinset` of a list resolvent
produces a `FinClause` resolvent. -/
theorem isFinResolvent_toFinset_resolvent {c₁ c₂ : Clause V} {v : V}
    (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
    IsFinResolvent c₁.toFinset c₂.toFinset (c₁.resolvent c₂ v).toFinset := by
  refine ⟨v, List.mem_toFinset.mpr hv₁, List.mem_toFinset.mpr hv₂, ?_⟩
  ext l
  simp only [List.mem_toFinset, Clause.mem_resolvent, Finset.mem_union, Finset.mem_erase]
  tauto

/-- **Soundness of a resolution step**: any assignment satisfying both parent clauses satisfies
their resolvent. -/
theorem isFinResolvent_sound {C₁ C₂ R : FinClause V} (hR : IsFinResolvent C₁ C₂ R)
    {σ : V → Bool} (h₁ : C₁.Sat σ) (h₂ : C₂.Sat σ) : R.Sat σ := by
  rcases hR with ⟨v, _, _, rfl⟩
  rcases h₁ with ⟨l₁, hl₁, he₁⟩
  rcases h₂ with ⟨l₂, hl₂, he₂⟩
  cases hv : σ v
  · refine ⟨l₁, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, hl₁⟩), he₁⟩
    rintro rfl
    simp [hv] at he₁
  · refine ⟨l₂, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, hl₂⟩), he₂⟩
    rintro rfl
    simp [hv] at he₂

/-- The one-step width-`w` resolution operator
`Res_w(F) := F ∪ { R | R is a resolvent of two clauses in F and |R| ≤ w }`
(Definition ``, `main.tex:411`). -/
def resStep (w : ℕ) (F : Set (FinClause V)) : Set (FinClause V) :=
  F ∪ {R | (∃ C₁ ∈ F, ∃ C₂ ∈ F, IsFinResolvent C₁ C₂ R) ∧ R.card ≤ w}

/-- Membership characterization of `resStep`. -/
theorem mem_resStep_iff {w : ℕ} {F : Set (FinClause V)} {R : FinClause V} :
    R ∈ resStep w F ↔
      R ∈ F ∨ (∃ C₁ ∈ F, ∃ C₂ ∈ F, IsFinResolvent C₁ C₂ R) ∧ R.card ≤ w := by
  rfl

/-- The `n`-fold iterate `Res_w^n(F)` (Definition ``, `main.tex:413-415`). -/
def resIter (w : ℕ) : ℕ → Set (FinClause V) → Set (FinClause V)
  | 0, F => F
  | n + 1, F => resStep w (resIter w n F)

/-- Base step `Res_w^0(F) = F`. -/
@[simp]
theorem resIter_zero (w : ℕ) (F : Set (FinClause V)) : resIter w 0 F = F := by
  rfl

/-- Inductive step `Res_w^{n+1}(F) = Res_w(Res_w^n(F))`. -/
@[simp]
theorem resIter_succ (w n : ℕ) (F : Set (FinClause V)) :
    resIter w (n + 1) F = resStep w (resIter w n F) := by
  rfl

/-- The width-`w` resolution closure `Res_w^*(F) := ⋃_{n ≥ 0} Res_w^n(F)`
(Definition ``, `main.tex:419`). -/
def resClosure (w : ℕ) (F : Set (FinClause V)) : Set (FinClause V) :=
  ⋃ n : ℕ, resIter w n F

/-- Membership characterization of `resClosure`. -/
theorem mem_resClosure_iff {w : ℕ} {F : Set (FinClause V)} {R : FinClause V} :
    R ∈ resClosure w F ↔ ∃ n : ℕ, R ∈ resIter w n F := by
  exact mem_iUnion

/-- `F` is contained in `Res_w(F)`. -/
theorem subset_resStep (w : ℕ) (F : Set (FinClause V)) : F ⊆ resStep w F :=
  subset_union_left

/-- `Res_w` is monotone in the clause family. -/
theorem resStep_mono (w : ℕ) {F G : Set (FinClause V)} (h : F ⊆ G) :
    resStep w F ⊆ resStep w G := by
  rintro R (hRF | ⟨⟨C₁, hC₁, C₂, hC₂, hR⟩, hcard⟩)
  · exact Or.inl (h hRF)
  · exact Or.inr ⟨⟨C₁, h hC₁, C₂, h hC₂, hR⟩, hcard⟩

/-- The sequence `n ↦ Res_w^n(F)` is monotone. -/
theorem monotone_resIter (w : ℕ) (F : Set (FinClause V)) : Monotone (fun n ↦ resIter w n F) :=
  monotone_nat_of_le_succ fun n ↦ subset_resStep w (resIter w n F)

/-- `F ⊆ Res_w^*(F)`. -/
theorem subset_resClosure (w : ℕ) (F : Set (FinClause V)) : F ⊆ resClosure w F :=
  subset_iUnion_of_subset 0 subset_rfl

/-- `Res_w^*(F)` is a fixed point of `Res_w`. -/
theorem resStep_resClosure (w : ℕ) (F : Set (FinClause V)) :
    resStep w (resClosure w F) = resClosure w F := by
  refine subset_antisymm ?_ (subset_resStep w _)
  rintro R (hR | ⟨⟨C₁, hC₁, C₂, hC₂, hres⟩, hcard⟩)
  · exact hR
  · obtain ⟨n₁, hn₁⟩ := mem_iUnion.mp hC₁
    obtain ⟨n₂, hn₂⟩ := mem_iUnion.mp hC₂
    let n := max n₁ n₂
    have h₁ : C₁ ∈ resIter w n F := monotone_resIter w F (le_max_left n₁ n₂) hn₁
    have h₂ : C₂ ∈ resIter w n F := monotone_resIter w F (le_max_right n₁ n₂) hn₂
    exact mem_iUnion.mpr ⟨n + 1, Or.inr ⟨⟨C₁, h₁, C₂, h₂, hres⟩, hcard⟩⟩

/-- Every clause in `Res_w(F)` is logically implied by `F`. -/
theorem resStep_sound (w : ℕ) (F : Set (FinClause V)) :
    ClauseFamilyImplies F (resStep w F) := by
  rintro R (hRF | ⟨⟨C₁, hC₁, C₂, hC₂, hres⟩, _⟩) σ hσ
  · exact hσ R hRF
  · exact isFinResolvent_sound hres (hσ C₁ hC₁) (hσ C₂ hC₂)

/-- Every clause in `Res_w^n(F)` is logically implied by `F`. -/
theorem resIter_sound (w : ℕ) (n : ℕ) (F : Set (FinClause V)) :
    ClauseFamilyImplies F (resIter w n F) := by
  induction n with
  | zero => exact fun C hC σ hσ ↦ hσ C hC
  | succ k ih =>
    intro R hR σ hσ
    exact resStep_sound w (resIter w k F) R hR σ (fun C hC ↦ ih C hC σ hσ)

/-- **Soundness of width-`w` resolution closure**: `F ⊨ Res_w^*(F)`. -/
theorem resClosure_sound (w : ℕ) (F : Set (FinClause V)) :
    ClauseFamilyImplies F (resClosure w F) := by
  intro R hR
  obtain ⟨n, hn⟩ := mem_iUnion.mp hR
  exact resIter_sound w n F R hn

/-- **Correctness of `Alfa`'s clause augmentation** (``, ``,
`main.tex:372-404`): adding any subset `L ⊆ Res_w^*(F)` produces a logically equivalent formula. -/
theorem logicallyEquiv_union_of_subset_resClosure {w : ℕ} {F L : Set (FinClause V)}
    (hL : L ⊆ resClosure w F) : LogicallyEquiv F (F ∪ L) :=
  logicallyEquiv_union_of_implies fun C hC ↦ resClosure_sound w F C (hL hC)

/-- Every clause in `Res_w^*(F)` uses only literals already occurring in `F`. -/
theorem resClosure_subset_powerset_biUnion (w : ℕ) (F : ClauseSet V) :
    resClosure w (F : Set (FinClause V)) ⊆ ((F.biUnion id).powerset : Set (FinClause V)) := by
  have hiter : ∀ n : ℕ,
      resIter w n (F : Set (FinClause V)) ⊆ ((F.biUnion id).powerset : Set (FinClause V)) := by
    intro n
    induction n with
    | zero =>
      intro C hC
      simp only [Finset.mem_coe, Finset.mem_powerset]
      intro l hl
      exact Finset.mem_biUnion.mpr ⟨C, hC, hl⟩
    | succ k ih =>
      rintro R (hRk | ⟨⟨C₁, hC₁, C₂, hC₂, ⟨v, _, _, rfl⟩⟩, _⟩)
      · exact ih hRk
      · have h₁ : C₁ ⊆ F.biUnion id := Finset.mem_powerset.mp (ih hC₁)
        have h₂ : C₂ ⊆ F.biUnion id := Finset.mem_powerset.mp (ih hC₂)
        simp only [Finset.mem_coe, Finset.mem_powerset]
        exact Finset.union_subset ((Finset.erase_subset _ _).trans h₁)
          ((Finset.erase_subset _ _).trans h₂)
  exact iUnion_subset hiter

/-- For any finite `ClauseSet V`, `Res_w^*(F)` is finite. -/
theorem resClosure_finite_of_clauseSet (w : ℕ) (F : ClauseSet V) :
    (resClosure w (F : Set (FinClause V))).Finite :=
  ((F.biUnion id).powerset.finite_toSet).subset (resClosure_subset_powerset_biUnion w F)

/-- Finite-set representation of `Res_w^*(F)` for a finite `ClauseSet V`. -/
def resClosureFinset (w : ℕ) (F : ClauseSet V) : ClauseSet V :=
  (resClosure_finite_of_clauseSet w F).toFinset

/-- Membership in `resClosureFinset` matches `resClosure`. -/
theorem mem_resClosureFinset_iff (w : ℕ) (F : ClauseSet V) (C : FinClause V) :
    C ∈ resClosureFinset w F ↔ C ∈ resClosure w (F : Set (FinClause V)) :=
  Set.Finite.mem_toFinset _

/-- For a finite `ClauseSet V`, `Res_w^n(F)` stabilizes to `Res_w^*(F)` in finitely many steps. -/
theorem exists_resIter_eq_resClosure (w : ℕ) (F : ClauseSet V) :
    ∃ N : ℕ, ∀ n ≥ N,
      resIter w n (F : Set (FinClause V)) = resClosure w (F : Set (FinClause V)) := by
  have hsub : ∀ C ∈ resClosureFinset w F, ∃ k : ℕ, C ∈ resIter w k (F : Set (FinClause V)) := by
    intro C hC
    exact mem_iUnion.mp ((mem_resClosureFinset_iff w F C).mp hC)
  choose idx hidx using hsub
  refine ⟨(resClosureFinset w F).attach.sup (fun C ↦ idx C.1 C.2), fun n hn ↦ ?_⟩
  refine subset_antisymm (subset_iUnion (fun k ↦ resIter w k (F : Set (FinClause V))) n) ?_
  intro C hC
  have hC' : C ∈ resClosureFinset w F := (mem_resClosureFinset_iff w F C).mpr hC
  have hle : idx C hC' ≤ n :=
    (Finset.le_sup (f := fun D : {D // D ∈ resClosureFinset w F} ↦ idx D.1 D.2)
      (Finset.mem_attach _ ⟨C, hC'⟩)).trans hn
  exact monotone_resIter w (F : Set (FinClause V)) hle (hidx C hC')

/-! ### Independent Resolvent Sampling (Algorithm ``) -/

/-- Bernoulli product weight for independently including each element of finite set `S` with
probability `p ∈ [0, 1]` and excluding it with probability `1 - p`. -/
private def bernoulliSubsetWeight {α : Type*} [DecidableEq α] (S : Finset α) (p : ℝ)
    (L : Finset α) : ℝ≥0∞ :=
  if L ⊆ S then
    ENNReal.ofReal p ^ L.card * ENNReal.ofReal (1 - p) ^ (S \ L).card
  else 0

private lemma sum_bernoulliSubsetWeight {α : Type*} [DecidableEq α] (S : Finset α) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ L ∈ S.powerset, bernoulliSubsetWeight S p L = 1 := by
  induction S using Finset.induction with
  | empty =>
    simp [bernoulliSubsetWeight]
  | @insert a S ha ih =>
    have hsplit : (insert a S).powerset =
        S.powerset ∪ S.powerset.image (insert a) := Finset.powerset_insert S a
    have hdisj : Disjoint S.powerset (S.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro L hL hLimg
      rw [Finset.mem_powerset] at hL
      rcases Finset.mem_image.mp hLimg with ⟨L', _, rfl⟩
      exact ha (hL (Finset.mem_insert_self a L'))
    have hinj : Set.InjOn (insert a) (S.powerset : Set (Finset α)) := by
      intro L₁ hL₁ L₂ hL₂ heq
      have h₁ : a ∉ L₁ := fun h ↦ ha (Finset.mem_powerset.mp hL₁ h)
      have h₂ : a ∉ L₂ := fun h ↦ ha (Finset.mem_powerset.mp hL₂ h)
      ext x
      by_cases hx : x = a
      · subst hx; simp [h₁, h₂]
      · have := Finset.ext_iff.mp heq x
        simpa [Finset.mem_insert, hx] using this
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hsum1 : ∑ L ∈ S.powerset, bernoulliSubsetWeight (insert a S) p L =
        ENNReal.ofReal (1 - p) * ∑ L ∈ S.powerset, bernoulliSubsetWeight S p L := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun L hL ↦ ?_
      have hsub : L ⊆ S := Finset.mem_powerset.mp hL
      have haL : a ∉ L := fun h ↦ ha (hsub h)
      have hsdiff : insert a S \ L = insert a (S \ L) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxS, hxL⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxS, hxL⟩
        · rintro (rfl | ⟨hxS, hxL⟩)
          · exact ⟨Or.inl rfl, haL⟩
          · exact ⟨Or.inr hxS, hxL⟩
      have haSL : a ∉ S \ L := fun h ↦ ha (Finset.mem_sdiff.mp h).1
      simp only [bernoulliSubsetWeight, hsub.trans (Finset.subset_insert a S), hsub, ↓reduceIte,
        hsdiff, Finset.card_insert_of_notMem haSL, pow_succ]
      ring
    have hsum2 : ∑ L ∈ S.powerset, bernoulliSubsetWeight (insert a S) p (insert a L) =
        ENNReal.ofReal p * ∑ L ∈ S.powerset, bernoulliSubsetWeight S p L := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun L hL ↦ ?_
      have hsub : L ⊆ S := Finset.mem_powerset.mp hL
      have haL : a ∉ L := fun h ↦ ha (hsub h)
      have hsdiff : insert a S \ insert a L = S \ L := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxS, hnot⟩
          · exact absurd (Or.inl rfl) hnot
          · exact ⟨hxS, fun hxL ↦ hnot (Or.inr hxL)⟩
        · rintro ⟨hxS, hxL⟩
          refine ⟨Or.inr hxS, ?_⟩
          rintro (rfl | hxL')
          · exact ha hxS
          · exact hxL hxL'
      simp only [bernoulliSubsetWeight, Finset.insert_subset_insert a hsub, hsub, ↓reduceIte,
        hsdiff, Finset.card_insert_of_notMem haL, pow_succ]
      ring
    rw [hsum1, hsum2, ih, mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0,
      sub_add_cancel, ENNReal.ofReal_one]

/-- The PMF of the random resolvent set `L ⊆ Res_w^*(F) \ F` generated by Algorithm
`` (`main.tex:385-404`), where each candidate clause in `Res_w^*(F) \ F` is
included independently with probability `p ∈ [0, 1]`. -/
def resSamplePMF (w : ℕ) (F : ClauseSet V) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (ClauseSet V) :=
  ⟨bernoulliSubsetWeight (resClosureFinset w F \ F) p, by
    rw [← sum_bernoulliSubsetWeight (resClosureFinset w F \ F) hp0 hp1]
    refine hasSum_sum_of_ne_finset_zero fun L hL ↦ ?_
    have hnsub : ¬ L ⊆ resClosureFinset w F \ F := by
      simpa [Finset.mem_powerset] using hL
    simp [bernoulliSubsetWeight, hnsub]⟩

/-- Probability mass of any subset `L ⊆ Res_w^*(F) \ F` under Algorithm ``:
independent Bernoulli-`p` selection over `Res_w^*(F) \ F`. -/
theorem resSamplePMF_apply_of_subset (w : ℕ) (F : ClauseSet V) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {L : ClauseSet V} (hL : L ⊆ resClosureFinset w F \ F) :
    resSamplePMF w F p hp0 hp1 L =
      ENNReal.ofReal p ^ L.card *
        ENNReal.ofReal (1 - p) ^ ((resClosureFinset w F \ F) \ L).card := by
  change bernoulliSubsetWeight (resClosureFinset w F \ F) p L = _
  simp [bernoulliSubsetWeight, hL]

/-- Any clause set `L` not contained in `Res_w^*(F) \ F` has probability `0` under Algorithm
``. -/
theorem resSamplePMF_apply_of_not_subset (w : ℕ) (F : ClauseSet V) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {L : ClauseSet V} (hL : ¬ L ⊆ resClosureFinset w F \ F) :
    resSamplePMF w F p hp0 hp1 L = 0 := by
  change bernoulliSubsetWeight (resClosureFinset w F \ F) p L = 0
  simp [bernoulliSubsetWeight, hL]

/-- Every resolvent set `L` in the support of Algorithm `` is contained in
`Res_w^*(F) \ F`, is logically implied by `F`, and makes `F ∪ L` logically equivalent to `F`. -/
theorem resSamplePMF_support_logicallyEquiv (w : ℕ) (F : ClauseSet V) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {L : ClauseSet V}
    (hL : L ∈ (resSamplePMF w F p hp0 hp1).support) :
    L ⊆ resClosureFinset w F \ F ∧
      ClauseFamilyImplies (F : Set (FinClause V)) (L : Set (FinClause V)) ∧
      LogicallyEquiv (F : Set (FinClause V)) ((F ∪ L : ClauseSet V) : Set (FinClause V)) := by
  have hsub : L ⊆ resClosureFinset w F \ F := by
    by_contra hnot
    have hzero : resSamplePMF w F p hp0 hp1 L = 0 := by
      change bernoulliSubsetWeight (resClosureFinset w F \ F) p L = 0
      simp [bernoulliSubsetWeight, hnot]
    exact Function.mem_support.mp hL hzero
  have hsubRes : (L : Set (FinClause V)) ⊆ resClosure w (F : Set (FinClause V)) := by
    intro C hC
    exact (mem_resClosureFinset_iff w F C).mp (Finset.mem_sdiff.mp (hsub hC)).1
  refine ⟨hsub, fun C hC ↦ resClosure_sound w (F : Set (FinClause V)) C (hsubRes hC), ?_⟩
  rw [Finset.coe_union]
  exact logicallyEquiv_union_of_subset_resClosure hsubRes

end Resolution

end Papers.arxiv_2107_00378
