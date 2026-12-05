module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Neal Broodryk, "Characterization of
   coextensive varieties of universal algebras II", arXiv:2104.12188,
   https://arxiv.org/abs/2104.12188. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12188.Defs
public import Papers.arxiv_2104_12188.CoextensiveCategory
public import Papers.arxiv_2104_12188.DiagonalisingTerms
public import Papers.arxiv_2104_12188.ProductCongruences
public import Papers.arxiv_2104_12188.FreeAlgebraQuotient

import TauCeti.ModelTheory.Term.Substitution

/-!
# Syntactic Characterization of Coextensive Varieties of Universal Algebras

Formalization of Theorem 2.7 (``, `coextensive.tex:489–558`) of D. N. Broodryk,
*Characterization of coextensive varieties of universal algebras II* (`arXiv:2104.12188`, `v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_12188.VarietySatisfiesEq`, `Papers.arxiv_2104_12188.diagStepTerm`,
  `Papers.arxiv_2104_12188.TermChainRel`,
  `Papers.arxiv_2104_12188.propSixCongruence_iff_termChainRel`: syntactic Mal'cev-style chain
  relation `≃_t` and its equivalence with `propSixCongruence`.
* `Papers.arxiv_2104_12188.isCoextensive_iff_syntactic_characterization`,
  `Papers.arxiv_2104_12188.isCoextensive_iff_syntactic_characterization_terms`: Theorem 2.7
  (``), characterizing coextensive varieties via `≃_t` both on primitive operation
  symbols and across all derived `p`-ary terms and generator tuples.
* `Papers.arxiv_2104_12188.syntacticCharacterization_commSemiringVariety`: non-vacuity witness for
  Theorem 2.7 instantiated on `commSemiringVariety`.

## Source correspondence

* `coextensive.tex` (`arXiv:2104.12188`, `v1`):
  - Theorem 2.7 (`coextensive.tex:489–525`, ``):
    `VarietySatisfiesEq`, `diagStepTerm`, `TermChainRel`, `propSixCongruence_iff_termChainRel`,
    `isCoextensive_iff_syntactic_characterization`,
    `isCoextensive_iff_syntactic_characterization_terms`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2104_12188

open CategoryTheory CategoryTheory.Limits FirstOrder FirstOrder.Language

universe u v w w'

/-! ### Theorem 2.7: Syntactic Characterization via `≃_t` -/

section SyntacticTheorem

/-- Equational validity in a variety `V`: every `V`-model in `Type u` satisfies `t₁ ≈ t₂`
(which transfers to all carrier universes `Type w'` via `VarietySatisfiesEq.holdsIn`). -/
def VarietySatisfiesEq {L : Language.{u, v}} (V : L.Variety) {α : Type w}
    (t₁ t₂ : L.Term α) : Prop :=
  ∀ (M : Type u) [L.Structure M], V.Models M → SatisfiesEquation (L := L) M t₁ t₂

/-- Definitional unfolding of `VarietySatisfiesEq`. -/
theorem varietySatisfiesEq_def {L : Language.{u, v}} (V : L.Variety) {α : Type w}
    (t₁ t₂ : L.Term α) :
    VarietySatisfiesEq V t₁ t₂ =
      ∀ (M : Type u) [L.Structure M], V.Models M → SatisfiesEquation (L := L) M t₁ t₂ := by
  rfl

/-- Characterization of `VarietySatisfiesEq V t₁ t₂`. -/
@[simp, grind =]
theorem varietySatisfiesEq_iff {L : Language.{u, v}} {V : L.Variety} {α : Type w}
    {t₁ t₂ : L.Term α} :
    VarietySatisfiesEq V t₁ t₂ ↔
      ∀ (M : Type u) [L.Structure M], V.Models M → SatisfiesEquation (L := L) M t₁ t₂ := by
  rfl

private theorem realize_eq_of_mem_varFinset {L : Language.{u, v}} {α M : Type*} [L.Structure M]
    [DecidableEq α] (t : L.Term α) {v₁ v₂ : α → M} (hv : ∀ a ∈ t.varFinset, v₁ a = v₂ a) :
    t.realize v₁ = t.realize v₂ := by
  induction t with
  | var a => exact hv a (by simp [Term.varFinset])
  | func f _ ih =>
    simp only [Term.realize_func]
    congr 1
    funext i
    refine ih i fun a ha ↦ hv a ?_
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, ha⟩

/-- Universe-polymorphic transfer of `VarietySatisfiesEq` to any carrier universe `w'`. -/
theorem VarietySatisfiesEq.holdsIn {L : Language.{u, v}} {V : L.Variety} {α : Type w}
    {t₁ t₂ : L.Term α} (h : VarietySatisfiesEq V t₁ t₂)
    (M : Type w') [L.Structure M] (hM : V.Models M) :
    SatisfiesEquation (L := L) M t₁ t₂ := by
  classical
  intro v
  let S : Finset α := t₁.varFinset ∪ t₂.varFinset
  let n : ℕ := S.card
  let e : S ≃ Fin n := S.equivFin
  let F : Variety.ModelCat.{u, v, u} V := V.toQuasivariety.freeObj (Fin (n + 1))
  let B : Quasivariety.ModelCat.{u, v, w'} V.toQuasivariety :=
    ⟨M, (V.toQuasivariety_models_iff M).mpr hM⟩
  let valF : α → F.carrier := fun a ↦
    if ha : a ∈ S then V.toQuasivariety.freeVar (Fin (n + 1)) (e ⟨a, ha⟩).castSucc
    else V.toQuasivariety.freeVar (Fin (n + 1)) 0
  let valM : Fin (n + 1) → M := Fin.snoc (fun i : Fin n ↦ v (e.symm i).1) (t₁.realize v)
  let φ : F.carrier →[L] B.carrier := Quasivariety.freeLift (B := B) valM
  have hφ : ∀ a ∈ S, φ (valF a) = v a := fun a ha ↦ by
    dsimp only [valF]
    split_ifs
    rw [Quasivariety.freeLift_freeVar]
    simp [valM]
  have heqF : t₁.realize valF = t₂.realize valF := h F.carrier F.models_variety valF
  have heqM : t₁.realize (φ ∘ valF) = t₂.realize (φ ∘ valF) := by
    rw [HomClass.realize_term φ, HomClass.realize_term φ, heqF]
  rw [← realize_eq_of_mem_varFinset t₁ fun a ha ↦ hφ a (Finset.mem_union_left _ ha),
    ← realize_eq_of_mem_varFinset t₂ fun a ha ↦ hφ a (Finset.mem_union_right _ ha)]
  exact heqM

/-- Reflexivity of `VarietySatisfiesEq`. -/
theorem VarietySatisfiesEq.refl {L : Language.{u, v}} (V : L.Variety) {α : Type w}
    (t : L.Term α) : VarietySatisfiesEq V t t := fun _ _ _ _ ↦ rfl

/-- Symmetry of `VarietySatisfiesEq`. -/
theorem VarietySatisfiesEq.symm {L : Language.{u, v}} {V : L.Variety} {α : Type w}
    {t₁ t₂ : L.Term α} (h : VarietySatisfiesEq V t₁ t₂) : VarietySatisfiesEq V t₂ t₁ :=
  fun _ _ hM v ↦ (h _ hM v).symm

/-- Transitivity of `VarietySatisfiesEq`. -/
theorem VarietySatisfiesEq.trans {L : Language.{u, v}} {V : L.Variety} {α : Type w}
    {t₁ t₂ t₃ : L.Term α} (h₁ : VarietySatisfiesEq V t₁ t₂)
    (h₂ : VarietySatisfiesEq V t₂ t₃) : VarietySatisfiesEq V t₁ t₃ :=
  fun _ _ hM v ↦ (h₁ _ hM v).trans (h₂ _ hM v)

/-- The `k`-ary term `t(w(e₁, …, eₖ), w(e₁', …, eₖ'), c₁, …, cₖ)` appearing in the generator
step condition of Theorem 2.7 (`coextensive.tex:497–498`). -/
def diagStepTerm {L : Language.{u, v}} (dt : DiagonalisingTerm L) (w : L.Term (Fin dt.k)) :
    L.Term (Fin dt.k) :=
  dt.term.subst (Sum.elim
    ![w.subst (fun i ↦ (dt.leftConst i).relabel Empty.elim),
      w.subst (fun i ↦ (dt.rightConst i).relabel Empty.elim)]
    Term.var)

/-- Definitional unfolding of `diagStepTerm`. -/
theorem diagStepTerm_def {L : Language.{u, v}} (dt : DiagonalisingTerm L)
    (w : L.Term (Fin dt.k)) :
    diagStepTerm dt w = dt.term.subst (Sum.elim
      ![w.subst (fun i ↦ (dt.leftConst i).relabel Empty.elim),
        w.subst (fun i ↦ (dt.rightConst i).relabel Empty.elim)]
      Term.var) := by
  rfl

/-- Realizing `diagStepTerm dt w` in an `L`-structure `M` evaluates
`dt.eval (w.realize (dt.leftVal M)) (w.realize (dt.rightVal M))`. -/
@[simp, grind =]
theorem realize_diagStepTerm {L : Language.{u, v}} (dt : DiagonalisingTerm L)
    {M : Type*} [L.Structure M] (w : L.Term (Fin dt.k)) (z : Fin dt.k → M) :
    (diagStepTerm dt w).realize z =
      dt.eval (w.realize (dt.leftVal M)) (w.realize (dt.rightVal M)) z := by
  have hL : (fun i ↦ ((dt.leftConst i).relabel Empty.elim).realize z) = dt.leftVal M :=
    funext fun i ↦ by
      rw [Term.realize_relabel, dt.leftVal_def]
      exact congrArg (fun u ↦ (dt.leftConst i).realize u) (funext fun e ↦ e.elim)
  have hR : (fun i ↦ ((dt.rightConst i).relabel Empty.elim).realize z) = dt.rightVal M :=
    funext fun i ↦ by
      rw [Term.realize_relabel, dt.rightVal_def]
      exact congrArg (fun u ↦ (dt.rightConst i).realize u) (funext fun e ↦ e.elim)
  rw [diagStepTerm_def, Term.realize_subst, dt.eval_def]
  congr 1; funext s
  cases s with
  | inl j =>
    fin_cases j
    · change (w.subst (fun i ↦ (dt.leftConst i).relabel Empty.elim)).realize z =
          w.realize (dt.leftVal M)
      rw [Term.realize_subst, hL]
    · change (w.subst (fun i ↦ (dt.rightConst i).relabel Empty.elim)).realize z =
          w.realize (dt.rightVal M)
      rw [Term.realize_subst, hR]
  | inr i => rfl

/-- The syntactic chain equivalence relation `α ≃_t β` (`coextensive.tex:489–499`) on
`L.Term (X ⊕ Fin dt.k)` relative to a variety `V` and a diagonalising term `dt`. -/
def TermChainRel {L : Language.{u, v}} (V : L.Variety) (dt : DiagonalisingTerm L)
    {X : Type w} (α β : L.Term (X ⊕ Fin dt.k)) : Prop :=
  ∃ (n : ℕ) (hn : 1 ≤ n) (m m' : ℕ) (xs : Fin m → X)
    (u : Fin n → L.Term (Fin m ⊕ Fin m'))
    (v w : Fin m' → L.Term (Fin dt.k)),
    VarietySatisfiesEq V
      ((u ⟨0, hn⟩).subst
        (Sum.elim (fun l ↦ Term.var (Sum.inl (xs l))) (fun j ↦ (w j).relabel Sum.inr)))
      α ∧
    (∀ (i : ℕ) (hi : i + 1 < n),
      VarietySatisfiesEq V
        ((u ⟨i, Nat.lt_of_succ_lt hi⟩).subst
          (Sum.elim (fun l ↦ Term.var (Sum.inl (xs l))) (fun j ↦ (v j).relabel Sum.inr)))
        ((u ⟨i + 1, hi⟩).subst
          (Sum.elim (fun l ↦ Term.var (Sum.inl (xs l))) (fun j ↦ (w j).relabel Sum.inr)))) ∧
    VarietySatisfiesEq V
      ((u ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).subst
        (Sum.elim (fun l ↦ Term.var (Sum.inl (xs l))) (fun j ↦ (v j).relabel Sum.inr)))
      β ∧
    (∀ j : Fin m',
      VarietySatisfiesEq V (v j) (diagStepTerm dt (w j)) ∨
      VarietySatisfiesEq V (w j) (diagStepTerm dt (v j)))

/-- Definitional unfolding of `TermChainRel`. -/
theorem termChainRel_def {L : Language.{u, v}} (V : L.Variety) (dt : DiagonalisingTerm L)
    {X : Type w} (α β : L.Term (X ⊕ Fin dt.k)) :
    TermChainRel V dt α β =
      (∃ (n : ℕ) (hn : 1 ≤ n) (m m' : ℕ) (xs : Fin m → X)
        (u : Fin n → L.Term (Fin m ⊕ Fin m'))
        (v w : Fin m' → L.Term (Fin dt.k)),
        VarietySatisfiesEq V
          ((u ⟨0, hn⟩).subst
            (Sum.elim (fun l ↦ Term.var (Sum.inl (xs l))) (fun j ↦ (w j).relabel Sum.inr)))
          α ∧
        (∀ (i : ℕ) (hi : i + 1 < n),
          VarietySatisfiesEq V
            ((u ⟨i, Nat.lt_of_succ_lt hi⟩).subst
              (Sum.elim (fun l ↦ Term.var (Sum.inl (xs l))) (fun j ↦ (v j).relabel Sum.inr)))
            ((u ⟨i + 1, hi⟩).subst
              (Sum.elim (fun l ↦ Term.var (Sum.inl (xs l))) (fun j ↦ (w j).relabel Sum.inr)))) ∧
        VarietySatisfiesEq V
          ((u ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).subst
            (Sum.elim (fun l ↦ Term.var (Sum.inl (xs l))) (fun j ↦ (v j).relabel Sum.inr)))
          β ∧
        (∀ j : Fin m',
          VarietySatisfiesEq V (v j) (diagStepTerm dt (w j)) ∨
          VarietySatisfiesEq V (w j) (diagStepTerm dt (v j)))) := by
  rfl

/-- Characterization of `TermChainRel V dt α β`. -/
theorem termChainRel_iff {L : Language.{u, v}} {V : L.Variety} {dt : DiagonalisingTerm L}
    {X : Type w} {α β : L.Term (X ⊕ Fin dt.k)} :
    TermChainRel V dt α β ↔
      ∃ (n : ℕ) (hn : 1 ≤ n) (m m' : ℕ) (xs : Fin m → X)
        (u : Fin n → L.Term (Fin m ⊕ Fin m'))
        (v w : Fin m' → L.Term (Fin dt.k)),
        VarietySatisfiesEq V
          ((u ⟨0, hn⟩).subst
            (Sum.elim (fun l ↦ Term.var (Sum.inl (xs l))) (fun j ↦ (w j).relabel Sum.inr)))
          α ∧
        (∀ (i : ℕ) (hi : i + 1 < n),
          VarietySatisfiesEq V
            ((u ⟨i, Nat.lt_of_succ_lt hi⟩).subst
              (Sum.elim (fun l ↦ Term.var (Sum.inl (xs l))) (fun j ↦ (v j).relabel Sum.inr)))
            ((u ⟨i + 1, hi⟩).subst
              (Sum.elim (fun l ↦ Term.var (Sum.inl (xs l))) (fun j ↦ (w j).relabel Sum.inr)))) ∧
        VarietySatisfiesEq V
          ((u ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).subst
            (Sum.elim (fun l ↦ Term.var (Sum.inl (xs l))) (fun j ↦ (v j).relabel Sum.inr)))
          β ∧
        (∀ j : Fin m',
          VarietySatisfiesEq V (v j) (diagStepTerm dt (w j)) ∨
          VarietySatisfiesEq V (w j) (diagStepTerm dt (v j))) := by
  rfl

/-! #### Congruence Equivalence: `propSixCongruence` iff `TermChainRel` -/

private theorem realize_varietyFreeVar_eq_iff {L : Language.{u, v}} (V : L.Variety)
    {Y : Type (max u w)} {α β : L.Term Y} :
    α.realize (varietyFreeVar V Y) = β.realize (varietyFreeVar V Y) ↔
      VarietySatisfiesEq V α β := by
  refine ⟨fun h M _ hM val ↦ ?_, fun h ↦
    (h.holdsIn (varietyFree V Y).carrier (varietyFree V Y).models_variety) (varietyFreeVar V Y)⟩
  let B : Quasivariety.ModelCat.{u, v, u} V.toQuasivariety :=
    ⟨M, (V.toQuasivariety_models_iff M).mpr hM⟩
  let φ : (varietyFree V Y).carrier →[L] B.carrier := Quasivariety.freeLift (B := B) val
  have hφ : φ ∘ varietyFreeVar V Y = val := funext fun y ↦ by
    rw [Function.comp_apply, varietyFreeVar_def, Quasivariety.freeLift_freeVar]
  rw [← hφ, HomClass.realize_term φ, HomClass.realize_term φ, h]

private theorem exists_term_varietyFree {L : Language.{u, v}} (V : L.Variety)
    {Y : Type (max u w)} (a : (varietyFree V Y).carrier) :
    ∃ t : L.Term Y, t.realize (varietyFreeVar V Y) = a := by
  let c := Quasivariety.qCong V.toQuasivariety (⊥ : L.Congruence (L.Term Y))
  change c.Quotient at a
  induction a using Congruence.induction_on with
  | h t =>
    refine ⟨t, (congrArg (fun f ↦ t.realize f) (funext (varietyFreeVar_def V Y))).trans ?_⟩
    exact (Congruence.realize_term_quotMk c t Term.var).trans (congrArg c.quotMk t.realize_var_id)

private theorem VarietySatisfiesEq.relabel {L : Language.{u, v}} {V : L.Variety}
    {α : Type w} {β : Type w'} {t₁ t₂ : L.Term α} (h : VarietySatisfiesEq V t₁ t₂) (g : α → β) :
    VarietySatisfiesEq V (t₁.relabel g) (t₂.relabel g) := fun M _ hM ↦ (h M hM).relabel g

private theorem VarietySatisfiesEq.func {L : Language.{u, v}} {V : L.Variety} {α : Type w}
    {p : ℕ} (f : L.Functions p) {s₁ s₂ : Fin p → L.Term α}
    (h : ∀ j, VarietySatisfiesEq V (s₁ j) (s₂ j)) :
    VarietySatisfiesEq V (Term.func f s₁) (Term.func f s₂) := fun M _ hM val ↦ by
  simp only [Term.realize_func]; exact congrArg (Structure.funMap f) (funext fun j ↦ h j M hM val)

private theorem subst_restrictVarLeft_eq {L : Language.{u, v}} {α β γ : Type*} {k : ℕ}
    [DecidableEq α] {t : L.Term (α ⊕ Fin k)} {f : t.varFinsetLeft → β}
    {σ : β ⊕ Fin k → L.Term γ} {σ' : α → L.Term γ}
    (h : ∀ a (ha : a ∈ t.varFinsetLeft), σ (Sum.inl (f ⟨a, ha⟩)) = σ' a) :
    (t.restrictVarLeft f).subst σ = t.subst (Sum.elim σ' (σ ∘ Sum.inr)) := by
  rw [← Term.realize_term_eq_subst, ← Term.realize_term_eq_subst]
  exact Term.realize_restrictVarLeft σ' fun a ↦ h a.1 a.2

private def diagSubstTerm {L : Language.{u, v}} (dt : DiagonalisingTerm L)
    {X : Type w} (α : L.Term (X ⊕ Fin dt.k)) : L.Term (X ⊕ Fin dt.k) :=
  α.subst (Sum.elim (fun x ↦ Term.var (Sum.inl x))
    (fun i ↦ (diagStepTerm dt (Term.var i)).relabel Sum.inr))

private theorem varietySatisfiesEq_diagStepTerm_diagStepTerm {L : Language.{u, v}}
    {V : L.Variety} {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt)
    (w : L.Term (Fin dt.k)) :
    VarietySatisfiesEq V (diagStepTerm dt (diagStepTerm dt w)) (diagStepTerm dt w) := by
  intro M _ hM z; have hh := hsat.holdsIn M hM
  rw [realize_diagStepTerm, realize_diagStepTerm, realize_diagStepTerm,
    hh.eval_left, hh.eval_right, ← realize_diagStepTerm]

private theorem termChainRel_selfDiag {L : Language.{u, v}} (V : L.Variety)
    (dt : DiagonalisingTerm L) {X : Type w} (α : L.Term (X ⊕ Fin dt.k)) :
    TermChainRel V dt α (diagSubstTerm dt α) := by
  classical
  let eX := α.varFinsetLeft.equivFin
  let xs : Fin α.varFinsetLeft.card → X := fun l ↦ (eX.symm l).1
  refine ⟨1, le_rfl, α.varFinsetLeft.card, dt.k, xs, fun _ ↦ α.restrictVarLeft eX,
    fun i ↦ diagStepTerm dt (Term.var i), Term.var, ?_, fun _ hi ↦ by omega,
    ?_, fun _ ↦ Or.inl (VarietySatisfiesEq.refl V _)⟩
  · rw [subst_restrictVarLeft_eq (σ' := fun x ↦ Term.var (Sum.inl x)) (fun a ha ↦ by simp [xs]),
      show Sum.elim (fun x : X ↦ (Term.var (Sum.inl x) : L.Term (X ⊕ Fin dt.k)))
        ((Sum.elim (fun l ↦ (Term.var (Sum.inl (xs l)) : L.Term (X ⊕ Fin dt.k)))
          (fun j ↦ (Term.var j).relabel Sum.inr)) ∘ Sum.inr) = Term.var from
        funext fun s ↦ by cases s <;> rfl, Term.subst_var]
    exact VarietySatisfiesEq.refl V α
  · rw [subst_restrictVarLeft_eq (σ' := fun x ↦ Term.var (Sum.inl x)) (fun a ha ↦ by simp [xs])]
    exact VarietySatisfiesEq.refl V _

private theorem termChainRel_symm {L : Language.{u, v}} {V : L.Variety} {dt : DiagonalisingTerm L}
    {X : Type w} {α β : L.Term (X ⊕ Fin dt.k)} (h : TermChainRel V dt α β) :
    TermChainRel V dt β α := by
  rcases h with ⟨n, hn, m, m', xs, u, v, w, hα, hstep, hβ, hvw⟩
  refine ⟨n, hn, m, m', xs, fun k ↦ u k.rev, w, v, ?_, fun i hi ↦ ?_, ?_, fun j ↦ (hvw j).symm⟩
  · dsimp only
    rwa [show (⟨0, hn⟩ : Fin n).rev = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ from Fin.ext (by simp)]
  · have h1 : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n).rev = ⟨(n - 2 - i) + 1, by omega⟩ :=
      Fin.ext (by simp [Fin.rev]; omega)
    have h2 : (⟨i + 1, hi⟩ : Fin n).rev = ⟨n - 2 - i, by omega⟩ :=
      Fin.ext (by simp [Fin.rev]; omega)
    dsimp only; rw [h1, h2]; exact (hstep (n - 2 - i) (by omega)).symm
  · dsimp only; rwa [show (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).rev = ⟨0, hn⟩ from
      Fin.ext (by simp [Fin.rev]; omega)]

private theorem termChainRel_trans {L : Language.{u, v}} {V : L.Variety}
    {dt : DiagonalisingTerm L} {X : Type w} {α β γ : L.Term (X ⊕ Fin dt.k)}
    (h₁ : TermChainRel V dt α β) (h₂ : TermChainRel V dt β γ) : TermChainRel V dt α γ := by
  rcases h₁ with ⟨n₁, hn₁, m₁, m₁', xs₁, u₁, v₁, w₁, hα₁, hstep₁, hβ₁, hvw₁⟩
  rcases h₂ with ⟨n₂, hn₂, m₂, m₂', xs₂, u₂, v₂, w₂, hα₂, hstep₂, hβ₂, hvw₂⟩
  let xs : Fin (m₁ + m₂) → X := Fin.addCases xs₁ xs₂
  let v : Fin (m₁' + m₂') → L.Term (Fin dt.k) := Fin.addCases v₁ v₂
  let w : Fin (m₁' + m₂') → L.Term (Fin dt.k) := Fin.addCases w₁ w₂
  let u : Fin (n₁ + n₂) → L.Term (Fin (m₁ + m₂) ⊕ Fin (m₁' + m₂')) := fun k ↦
    if hk : k.1 < n₁ then (u₁ ⟨k.1, hk⟩).relabel (Sum.map (Fin.castAdd m₂) (Fin.castAdd m₂'))
    else (u₂ ⟨k.1 - n₁, by omega⟩).relabel (Sum.map (Fin.natAdd m₁) (Fin.natAdd m₁'))
  have hSub {m₀ m₀' : ℕ} (e₁ : Fin m₀ → Fin (m₁ + m₂)) (e₂ : Fin m₀' → Fin (m₁' + m₂'))
      (xs₀ : Fin m₀ → X) (hxs : ∀ l, xs (e₁ l) = xs₀ l)
      (f₀ : Fin m₀' → L.Term (Fin dt.k)) (h : Fin (m₁' + m₂') → L.Term (Fin dt.k))
      (hh : ∀ j, h (e₂ j) = f₀ j) (t : L.Term (Fin m₀ ⊕ Fin m₀')) :
      (t.relabel (Sum.map e₁ e₂)).subst
        (Sum.elim (fun l ↦ Term.var (Sum.inl (xs l))) (fun j ↦ (h j).relabel Sum.inr)) =
      t.subst (Sum.elim (fun l ↦ Term.var (Sum.inl (xs₀ l)))
        (fun j ↦ (f₀ j).relabel Sum.inr)) := by
    rw [Term.subst_relabel]; congr 1; funext s; cases s <;> simp [hxs, hh]
  refine ⟨n₁ + n₂, Nat.le_add_right_of_le hn₁, m₁ + m₂, m₁' + m₂', xs, u, v, w, ?_, ?_, ?_,
    fun j ↦ Fin.addCases (fun j₁ ↦ by simpa [v, w] using hvw₁ j₁)
      (fun j₂ ↦ by simpa [v, w] using hvw₂ j₂) j⟩
  · dsimp only [u]; split_ifs
    · rw [hSub _ _ xs₁ Fin.addCases_left w₁ w Fin.addCases_left _]; exact hα₁
    · omega
  · intro i hi; dsimp only [u]; split_ifs with hi2 hi1
    · rw [hSub _ _ xs₁ Fin.addCases_left v₁ v Fin.addCases_left,
        hSub _ _ xs₁ Fin.addCases_left w₁ w Fin.addCases_left]; exact hstep₁ i hi1
    · rw [hSub _ _ xs₁ Fin.addCases_left v₁ v Fin.addCases_left,
        hSub _ _ xs₂ Fin.addCases_right w₂ w Fin.addCases_right,
        show (⟨i, hi2⟩ : Fin n₁) = ⟨n₁ - 1, Nat.sub_lt hn₁ Nat.one_pos⟩ from
          Fin.ext (by simp; omega),
        show (⟨i + 1 - n₁, by omega⟩ : Fin n₂) = ⟨0, hn₂⟩ from Fin.ext (by simp; omega)]
      exact hβ₁.trans hα₂.symm
    · omega
    · rw [hSub _ _ xs₂ Fin.addCases_right v₂ v Fin.addCases_right,
        hSub _ _ xs₂ Fin.addCases_right w₂ w Fin.addCases_right,
        show (⟨i + 1 - n₁, by omega⟩ : Fin n₂) = ⟨(i - n₁) + 1, by omega⟩ from
          Fin.ext (by simp; omega)]
      exact hstep₂ (i - n₁) (by omega)
  · dsimp only [u]; split_ifs
    · omega
    · rw [hSub _ _ xs₂ Fin.addCases_right v₂ v Fin.addCases_right,
        show (⟨n₁ + n₂ - 1 - n₁, by omega⟩ : Fin n₂) = ⟨n₂ - 1, Nat.sub_lt hn₂ Nat.one_pos⟩ from
          Fin.ext (by simp; omega)]
      exact hβ₂

private theorem termChainRel_congr {L : Language.{u, v}} {V : L.Variety} {dt : DiagonalisingTerm L}
    {X : Type w} {α α' β β' : L.Term (X ⊕ Fin dt.k)}
    (h : TermChainRel V dt α β) (hα : VarietySatisfiesEq V α α')
    (hβ : VarietySatisfiesEq V β β') : TermChainRel V dt α' β' := by
  rcases h with ⟨n, hn, m, m', xs, u, v, w, hα₀, hstep, hβ₀, hvw⟩
  exact ⟨n, hn, m, m', xs, u, v, w, hα₀.trans hα, hstep, hβ₀.trans hβ, hvw⟩

private theorem termChainRel_refl {L : Language.{u, v}} (V : L.Variety)
    (dt : DiagonalisingTerm L) {X : Type w} (α : L.Term (X ⊕ Fin dt.k)) :
    TermChainRel V dt α α :=
  termChainRel_trans (termChainRel_selfDiag V dt α)
    (termChainRel_symm (termChainRel_selfDiag V dt α))

private theorem termChainRel_of_varietySatisfiesEq {L : Language.{u, v}} {V : L.Variety}
    (dt : DiagonalisingTerm L) {X : Type w} {α β : L.Term (X ⊕ Fin dt.k)}
    (h : VarietySatisfiesEq V α β) : TermChainRel V dt α β :=
  termChainRel_congr (termChainRel_refl V dt α) (VarietySatisfiesEq.refl V α) h

private theorem termChainRel_func_diag_arg {L : Language.{u, v}} {V : L.Variety}
    {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt)
    {X : Type w} {p : ℕ} (f : L.Functions p) (γ : Fin p → L.Term (X ⊕ Fin dt.k))
    (i₀ : Fin p) {α β : L.Term (X ⊕ Fin dt.k)} (h : TermChainRel V dt α β) :
    TermChainRel V dt (Term.func f fun j ↦ if j = i₀ then α else diagSubstTerm dt (γ j))
      (Term.func f fun j ↦ if j = i₀ then β else diagSubstTerm dt (γ j)) := by
  classical
  rcases h with ⟨n, hn, m, m', xs, u, v, w, hα, hstep, hβ, hvw⟩
  let S := Finset.univ.biUnion fun j : Fin p ↦ (γ j).varFinsetLeft
  let eS := S.equivFin
  let xs' : Fin (m + S.card) → X := Fin.addCases xs fun l ↦ (eS.symm l).1
  let v' : Fin (m' + dt.k) → L.Term (Fin dt.k) :=
    Fin.addCases v fun i ↦ diagStepTerm dt (Term.var i)
  let w' : Fin (m' + dt.k) → L.Term (Fin dt.k) :=
    Fin.addCases w fun i ↦ diagStepTerm dt (Term.var i)
  let u' : Fin n → L.Term (Fin (m + S.card) ⊕ Fin (m' + dt.k)) := fun k ↦ Term.func f fun j ↦
    if j = i₀ then (u k).relabel (Sum.map (Fin.castAdd S.card) (Fin.castAdd dt.k))
    else ((γ j).restrictVarLeft fun x ↦ Fin.natAdd m
      (eS ⟨x.1, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, x.2⟩⟩)).relabel
        (Sum.map id (Fin.natAdd m'))
  have hMain (g : Fin m' → L.Term (Fin dt.k)) (g' : Fin (m' + dt.k) → L.Term (Fin dt.k))
      (hg1 : ∀ j, g' (Fin.castAdd dt.k j) = g j)
      (hg2 : ∀ i, g' (Fin.natAdd m' i) = diagStepTerm dt (Term.var i)) (k : Fin n) :
      (u' k).subst (Sum.elim (fun l ↦ Term.var (Sum.inl (xs' l)))
        (fun j ↦ (g' j).relabel Sum.inr)) = Term.func f (fun j ↦ if j = i₀ then
        (u k).subst (Sum.elim (fun l ↦ Term.var (Sum.inl (xs l))) (fun j ↦ (g j).relabel Sum.inr))
      else diagSubstTerm dt (γ j)) := by
    change Term.func f _ = Term.func f _; congr 1; funext j; dsimp only; split_ifs
    · rw [Term.subst_relabel]; congr 1; funext s; cases s <;> simp [xs', hg1]
    · rw [Term.subst_relabel, subst_restrictVarLeft_eq (σ' := fun x ↦ Term.var (Sum.inl x))
        (fun a ha ↦ by simp [xs'])]
      congr 1; funext s; cases s with | inl _ => rfl | inr i => simp [hg2 i]
  refine ⟨n, hn, m + S.card, m' + dt.k, xs', u', v', w', ?_, ?_, ?_,
    fun j ↦ Fin.addCases
      (fun j₁ ↦ by dsimp only [v', w']; rw [Fin.addCases_left, Fin.addCases_left]; exact hvw j₁)
      (fun i ↦ by
        dsimp only [v', w']; rw [Fin.addCases_right, Fin.addCases_right]
        exact Or.inl (varietySatisfiesEq_diagStepTerm_diagStepTerm hsat (.var i)).symm) j⟩
  · rw [hMain w w' Fin.addCases_left Fin.addCases_right ⟨0, hn⟩]
    exact VarietySatisfiesEq.func f fun j ↦ by split_ifs; exacts [hα, VarietySatisfiesEq.refl V _]
  · intro i hi; rw [hMain v v' Fin.addCases_left Fin.addCases_right ⟨i, Nat.lt_of_succ_lt hi⟩,
      hMain w w' Fin.addCases_left Fin.addCases_right ⟨i + 1, hi⟩]
    exact VarietySatisfiesEq.func f fun j ↦ by
      split_ifs; exacts [hstep i hi, VarietySatisfiesEq.refl V _]
  · rw [hMain v v' Fin.addCases_left Fin.addCases_right ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩]
    exact VarietySatisfiesEq.func f fun j ↦ by split_ifs; exacts [hβ, VarietySatisfiesEq.refl V _]

private theorem termChainRel_func {L : Language.{u, v}} {V : L.Variety}
    {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt)
    {X : Type w} {p : ℕ} (f : L.Functions p) {αs βs : Fin p → L.Term (X ⊕ Fin dt.k)}
    (h : ∀ i, TermChainRel V dt (αs i) (βs i)) :
    TermChainRel V dt (Term.func f αs) (Term.func f βs) := by
  have aux : ∀ r ≤ p, TermChainRel V dt (Term.func f fun i ↦ diagSubstTerm dt (αs i))
      (Term.func f fun i : Fin p ↦
        if i.1 < r then diagSubstTerm dt (βs i) else diagSubstTerm dt (αs i)) := by
    intro r; induction r with
    | zero =>
      intro _
      rw [show (fun i : Fin p ↦ if i.1 < 0 then diagSubstTerm dt (βs i)
          else diagSubstTerm dt (αs i)) = fun i ↦ diagSubstTerm dt (αs i) from
        funext fun i ↦ ite_eq_right_iff.mpr fun h0 ↦ (Nat.not_lt_zero _ h0).elim]
      exact termChainRel_refl V dt _
    | succ r ih =>
      intro hr
      let i₀ : Fin p := ⟨r, hr⟩
      let γ : Fin p → L.Term (X ⊕ Fin dt.k) := fun i ↦ if i.1 < r then βs i else αs i
      have hmid := termChainRel_trans (termChainRel_symm (termChainRel_selfDiag V dt (αs i₀)))
        (termChainRel_trans (h i₀) (termChainRel_selfDiag V dt (βs i₀)))
      have hstep := termChainRel_func_diag_arg hsat f γ i₀ hmid
      rw [show (fun j : Fin p ↦ if j = i₀ then diagSubstTerm dt (αs i₀)
            else diagSubstTerm dt (γ j)) = fun i : Fin p ↦ if i.1 < r then
            diagSubstTerm dt (βs i) else diagSubstTerm dt (αs i) from funext fun j ↦ by
          by_cases hj : j = i₀ <;> simp [hj, γ, i₀, apply_ite (diagSubstTerm dt)],
        show (fun j : Fin p ↦ if j = i₀ then diagSubstTerm dt (βs i₀)
            else diagSubstTerm dt (γ j)) = fun i : Fin p ↦ if i.1 < r + 1 then
            diagSubstTerm dt (βs i) else diagSubstTerm dt (αs i) from funext fun j ↦ by
          by_cases hj : j = i₀
          · simp [hj, i₀]
          · have : j.1 ≠ r := fun h1 ↦ hj (Fin.ext h1)
            simp only [hj, ↓reduceIte, γ]; split_ifs <;> first | rfl | omega] at hstep
      exact termChainRel_trans (ih (Nat.le_of_lt hr)) hstep
  have h2 := aux p le_rfl
  rw [show (fun i : Fin p ↦ if i.1 < p then diagSubstTerm dt (βs i)
      else diagSubstTerm dt (αs i)) = fun i ↦ diagSubstTerm dt (βs i) from
    funext fun i ↦ ite_eq_left_iff.mpr fun h0 ↦ (h0 i.2).elim] at h2
  exact termChainRel_trans (termChainRel_selfDiag V dt (Term.func f αs))
    (termChainRel_trans h2 (termChainRel_symm (termChainRel_selfDiag V dt (Term.func f βs))))

private theorem termChainRel_of_propSixRel {L : Language.{u, v}} {V : L.Variety}
    {dt : DiagonalisingTerm L} {X : Type (max u w)} {α β : L.Term (X ⊕ Fin dt.k)}
    (h : propSixRel V dt X (α.realize (varietyFreeVar V (X ⊕ Fin dt.k)))
      (β.realize (varietyFreeVar V (X ⊕ Fin dt.k)))) :
    TermChainRel V dt α β := by
  rcases (propSixRel_iff V dt X _ _).mp h with ⟨q, hα, hβ⟩
  have h1 : VarietySatisfiesEq V (q.relabel Sum.inr) α :=
    (realize_varietyFreeVar_eq_iff.{u, v, w} V).mp <| by rw [Term.realize_relabel]; exact hα.symm
  have h2 : VarietySatisfiesEq V ((diagStepTerm dt q).relabel Sum.inr) β :=
    (realize_varietyFreeVar_eq_iff.{u, v, w} V).mp <| by
      rw [Term.realize_relabel, realize_diagStepTerm]; exact hβ.symm
  refine ⟨1, le_rfl, 0, 1, Fin.elim0, fun _ ↦ Term.var (Sum.inr 0),
    fun _ ↦ diagStepTerm dt q, fun _ ↦ q, by simpa using h1, fun _ hi ↦ by omega,
    by simpa using h2, fun _ ↦ Or.inl (VarietySatisfiesEq.refl V _)⟩

/-- Characterization of `propSixCongruence V dt X` on free-algebra elements realized by terms:
`α ≈_E β` if and only if `TermChainRel V dt α β` (`coextensive.tex:519–525`). -/
theorem propSixCongruence_iff_termChainRel {L : Language.{u, v}}
    {V : L.Variety} {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt)
    (X : Type (max u w)) (α β : L.Term (X ⊕ Fin dt.k)) :
    propSixCongruence V dt X
        (α.realize (varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k)))
        (β.realize (varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k))) ↔
      TermChainRel V dt α β := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [propSixCongruence_def] at h
    have hgen := (Congruence.conGen_rel_iff_genRel (R := propSixRel V dt X)).mp h
    have aux : ∀ a b, Congruence.GenRel L (propSixRel V dt X) a b →
        ∀ (α' β' : L.Term (X ⊕ Fin dt.k)),
          α'.realize (varietyFreeVar V (X ⊕ Fin dt.k)) = a →
          β'.realize (varietyFreeVar V (X ⊕ Fin dt.k)) = b → TermChainRel V dt α' β' := by
      intro a b hab
      induction hab with
      | of hr => rintro α' β' rfl rfl; exact termChainRel_of_propSixRel hr
      | refl _ =>
        rintro α' β' rfl h2
        exact termChainRel_of_varietySatisfiesEq dt
          ((realize_varietyFreeVar_eq_iff.{u, v, w} V).mp h2.symm)
      | symm _ ih => exact fun α' β' h1 h2 ↦ termChainRel_symm (ih β' α' h2 h1)
      | trans _ _ ih₁ ih₂ =>
        intro α' β' h1 h2; rename_i y _ _ _
        obtain ⟨γ, hγ⟩ := exists_term_varietyFree V y
        exact termChainRel_trans (ih₁ α' γ h1 hγ) (ih₂ γ β' hγ h2)
      | fun_equiv f hxy ih =>
        intro α' β' h1 h2; rename_i x y
        choose sx hsx using fun i ↦ exists_term_varietyFree V (x i)
        choose sy hsy using fun i ↦ exists_term_varietyFree V (y i)
        have heq {z : Fin _ → _} {s : Fin _ → L.Term (X ⊕ Fin dt.k)} {γ' : L.Term (X ⊕ Fin dt.k)}
            (hs : ∀ i, (s i).realize (varietyFreeVar V (X ⊕ Fin dt.k)) = z i)
            (hγ' : γ'.realize (varietyFreeVar V (X ⊕ Fin dt.k)) = Structure.funMap f z) :
            VarietySatisfiesEq V (Term.func f s) γ' :=
          (realize_varietyFreeVar_eq_iff.{u, v, w} V).mp <| by
            rw [Term.realize_func]; exact (congrArg (Structure.funMap f) (funext hs)).trans hγ'.symm
        exact termChainRel_congr
          (termChainRel_func hsat f fun i ↦ ih i (sx i) (sy i) (hsx i) (hsy i))
          (heq hsx h1) (heq hsy h2)
    exact aux _ _ hgen α β rfl rfl
  · rcases h with ⟨n, hn, m, m', xs, u, v, w, hα, hstep, hβ, hvw⟩
    let E := propSixCongruence V dt X
    let FXC := varietyFree.{u, v, w} V (X ⊕ Fin dt.k)
    let g := varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k)
    let val (q : Fin m' → L.Term (Fin dt.k)) : Fin m ⊕ Fin m' → FXC.carrier :=
      Sum.elim (fun l ↦ g (Sum.inl (xs l))) (fun j ↦ (q j).realize (g ∘ Sum.inr))
    have hval (q : Fin m' → L.Term (Fin dt.k)) (t : L.Term (Fin m ⊕ Fin m')) :
        t.realize (val q) = (t.subst (Sum.elim (fun l ↦ Term.var (Sum.inl (xs l)))
          (fun j ↦ (q j).relabel Sum.inr))).realize g := by
      rw [Term.realize_subst]; congr 1; funext s; cases s with
      | inl l => rfl | inr j => exact (Term.realize_relabel).symm
    have hrel_step (a b : L.Term (Fin dt.k)) (hab : VarietySatisfiesEq V b (diagStepTerm dt a)) :
        E (a.realize (g ∘ Sum.inr)) (b.realize (g ∘ Sum.inr)) := by
      have hbeq : b.realize (g ∘ Sum.inr) = dt.eval (a.realize (dt.leftVal FXC.carrier))
          (a.realize (dt.rightVal FXC.carrier)) (g ∘ Sum.inr) := by
        rw [← realize_diagStepTerm]
        exact (hab.holdsIn FXC.carrier FXC.models_variety) (g ∘ Sum.inr)
      dsimp only [E]
      rw [hbeq, propSixCongruence_def]
      exact Congruence.le_conGen_of_rel (L := L) (R := propSixRel V dt X)
        ((propSixRel_iff V dt X _ _).mpr ⟨a, rfl, rfl⟩)
    have hrelVW : ∀ s, E (val w s) (val v s) := fun s ↦ by
      cases s with
      | inl l => exact E.refl _
      | inr j => exact (hvw j).elim (hrel_step _ _) fun h2 ↦ E.symm (hrel_step _ _ h2)
    have hchain : ∀ (k : ℕ) (hk : k < n),
        E ((u ⟨0, hn⟩).realize (val w)) ((u ⟨k, hk⟩).realize (val v)) := by
      intro k; induction k with
      | zero => intro hk; exact E.realize_term_equiv (u ⟨0, hk⟩) hrelVW
      | succ k ih =>
        intro hk
        have hstepk : (u ⟨k, Nat.lt_of_succ_lt hk⟩).realize (val v) =
            (u ⟨k + 1, hk⟩).realize (val w) := by
          rw [hval v, hval w]; exact ((hstep k hk).holdsIn FXC.carrier FXC.models_variety) g
        exact E.trans (ih (Nat.lt_of_succ_lt hk))
          (hstepk ▸ E.realize_term_equiv (u ⟨k + 1, hk⟩) hrelVW)
    rw [show α.realize g = (u ⟨0, hn⟩).realize (val w) by
        rw [hval w]; exact (hα.symm.holdsIn FXC.carrier FXC.models_variety) g,
      show β.realize g = (u ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).realize (val v) by
        rw [hval v]; exact ((hβ.symm).holdsIn FXC.carrier FXC.models_variety) g]
    exact hchain (n - 1) (Nat.sub_lt hn Nat.one_pos)

/-! #### Theorem 2.7: Syntactic Characterization of Coextensive Varieties -/

private theorem TermChainRel.relabel_left {L : Language.{u, v}} {V : L.Variety}
    {dt : DiagonalisingTerm L} {X₁ : Type w} {X₂ : Type w'} (f : X₁ → X₂)
    {α β : L.Term (X₁ ⊕ Fin dt.k)} (h : TermChainRel V dt α β) :
    TermChainRel V dt (α.relabel (Sum.map f id)) (β.relabel (Sum.map f id)) := by
  rcases h with ⟨n, hn, m, m', xs, u, v, w, hα, hstep, hβ, hvw⟩
  have hsub (q : Fin m' → L.Term (Fin dt.k)) (t : L.Term (Fin m ⊕ Fin m')) :
      (t.subst (Sum.elim (fun l ↦ Term.var (Sum.inl (xs l)))
        (fun j ↦ (q j).relabel Sum.inr))).relabel (Sum.map f id) =
      t.subst (Sum.elim (fun l ↦ Term.var (Sum.inl (f (xs l))))
        (fun j ↦ (q j).relabel Sum.inr)) := by
    rw [Term.relabel_subst]; congr 1; funext s; cases s with
    | inl _ => rfl
    | inr j => simp only [Sum.elim_inr, Term.relabel_relabel]; rfl
  refine ⟨n, hn, m, m', fun l ↦ f (xs l), u, v, w, ?_, fun i hi ↦ ?_, ?_, hvw⟩
  · rw [← hsub w (u ⟨0, hn⟩)]; exact hα.relabel _
  · rw [← hsub v, ← hsub w]; exact (hstep i hi).relabel _
  · rw [← hsub v (u ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)]; exact hβ.relabel _

private def propSixQuotHom {L : Language.{u, v}} (V : L.Variety) (dt : DiagonalisingTerm L)
    (X : Type (max u w)) :
    (varietyFree.{u, v, w} V (X ⊕ Fin dt.k)).carrier →[L] (propSixQuotient V dt X).carrier :=
  (propSixCongruence V dt X).quotMk

private theorem propSixQuotHom_eq_iff {L : Language.{u, v}} (V : L.Variety)
    (dt : DiagonalisingTerm L) (X : Type (max u w))
    (a b : (varietyFree.{u, v, w} V (X ⊕ Fin dt.k)).carrier) :
    propSixQuotHom V dt X a = propSixQuotHom V dt X b ↔ propSixCongruence V dt X a b :=
  (propSixCongruence V dt X).toQuotient_eq_iff

private theorem diagramSixIsoPropSix_hom_inl_realize {L : Language.{u, v}} [L.IsAlgebraic]
    {V : L.Variety} {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt)
    (X : Type (max u w)) (t : L.Term X) :
    (diagramSixIsoPropSix hsat X).hom.hom
        ((coprod.inl : varietyFree V X ⟶ diagramSixObj V X).hom
          (t.realize (varietyFreeVar V X))) =
      propSixQuotHom V dt X
        ((t.relabel Sum.inl).realize (varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k))) := by
  rw [← HomClass.realize_term (coprod.inl : varietyFree V X ⟶ diagramSixObj V X).hom,
    ← HomClass.realize_term (diagramSixIsoPropSix hsat X).hom.hom, Term.realize_relabel,
    ← HomClass.realize_term (propSixQuotHom V dt X)]
  congr 1; funext x; exact diagramSixIsoPropSix_hom_inl_var hsat X x

private theorem diagramSixIsoPropSix_hom_deltaMap {L : Language.{u, v}} [L.IsAlgebraic]
    {V : L.Variety} {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt)
    (X : Type (max u w)) (t₁ t₂ : L.Term X) :
    (diagramSixIsoPropSix hsat X).hom.hom
        (deltaMap V dt X (t₁.realize (varietyFreeVar V X), t₂.realize (varietyFreeVar V X))) =
      propSixQuotHom V dt X
        ((dt.term.subst (Sum.elim ![t₁.relabel Sum.inl, t₂.relabel Sum.inl]
          (fun i ↦ Term.var (Sum.inr i)))).realize
            (varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k))) := by
  rw [deltaMap_def, dt.map_eval, diagramSixIsoPropSix_hom_inl_realize hsat X t₁,
    diagramSixIsoPropSix_hom_inl_realize hsat X t₂]
  have hconst : (diagramSixIsoPropSix hsat X).hom.hom ∘
      (fun i ↦ (coprod.inr : varietyInitialSq.{u, v, w} V ⟶ diagramSixObj V X).hom
        (initialConstPair.{u, v, w} V dt i)) =
      fun i ↦ propSixQuotHom V dt X
        ((Term.var (Sum.inr i) : L.Term (X ⊕ Fin dt.k)).realize
          (varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k))) :=
    funext fun i ↦ diagramSixIsoPropSix_hom_inr_initialConstPair hsat X i
  rw [hconst, dt.eval_def]
  symm
  rw [Term.realize_subst, ← HomClass.realize_term (propSixQuotHom V dt X)]
  congr 1; funext s; cases s with | inl j => fin_cases j <;> rfl | inr i => rfl

private theorem relabel_diagTerm {L : Language.{u, v}} (dt : DiagonalisingTerm L)
    {X Y : Type*} (f : X → Y) (t₁ t₂ : L.Term X) :
    (dt.term.subst (Sum.elim ![t₁.relabel Sum.inl, t₂.relabel Sum.inl]
      (fun i ↦ Term.var (Sum.inr i)))).relabel (Sum.map f id) =
    dt.term.subst (Sum.elim ![(t₁.relabel f).relabel Sum.inl, (t₂.relabel f).relabel Sum.inl]
      (fun i ↦ Term.var (Sum.inr i))) := by
  rw [Term.relabel_subst]; congr 1; funext s; cases s with
  | inl j => fin_cases j <;> simp [Term.relabel_relabel, Function.comp_def]
  | inr _ => simp [Term.relabel]

private theorem termChainRel_func_iff_deltaMap_comm {L : Language.{u, v}} [L.IsAlgebraic]
    {V : L.Variety} {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt)
    (p : ℕ) (s : L.Functions p) :
    TermChainRel V dt
      (Term.func s (fun j : Fin p ↦ dt.term.subst (Sum.elim
        ![Term.var (Sum.inl (Sum.inl j)), Term.var (Sum.inl (Sum.inr j))]
        (fun i ↦ Term.var (Sum.inr i)))))
      (dt.term.subst (Sum.elim
        ![Term.func s (fun j ↦ Term.var (Sum.inl (Sum.inl j))),
          Term.func s (fun j ↦ Term.var (Sum.inl (Sum.inr j)))]
        (fun i ↦ Term.var (Sum.inr i)))) ↔
    let Y := ULift.{max u w} (Fin p ⊕ Fin p)
    Structure.funMap s (fun j ↦ deltaMap V dt Y
      (varietyFreeVar V Y ⟨Sum.inl j⟩, varietyFreeVar V Y ⟨Sum.inr j⟩)) =
    deltaMap V dt Y
      (Structure.funMap s (fun j ↦ varietyFreeVar V Y ⟨Sum.inl j⟩),
        Structure.funMap s (fun j ↦ varietyFreeVar V Y ⟨Sum.inr j⟩)) := by
  let Y := ULift.{max u w} (Fin p ⊕ Fin p)
  dsimp only
  have hL : (Term.func s (fun j ↦ dt.term.subst (Sum.elim ![Term.var (Sum.inl (Sum.inl j)),
        Term.var (Sum.inl (Sum.inr j))] (fun i ↦ Term.var (Sum.inr i))))).relabel
        (Sum.map (ULift.up : Fin p ⊕ Fin p → Y) id) =
      Term.func s (fun j ↦ dt.term.subst (Sum.elim
        ![(Term.var (⟨Sum.inl j⟩ : Y)).relabel Sum.inl,
          (Term.var (⟨Sum.inr j⟩ : Y)).relabel Sum.inl]
        (fun i ↦ Term.var (Sum.inr i)))) := by
    rw [Term.relabel]; congr 1; funext j
    have h := relabel_diagTerm dt (ULift.up : Fin p ⊕ Fin p → Y)
      (Term.var (Sum.inl j)) (Term.var (Sum.inr j))
    simpa only [Term.relabel] using h
  have hR : (dt.term.subst (Sum.elim ![Term.func s (fun j ↦ Term.var (Sum.inl (Sum.inl j))),
        Term.func s (fun j ↦ Term.var (Sum.inl (Sum.inr j)))]
        (fun i ↦ Term.var (Sum.inr i)))).relabel
        (Sum.map (ULift.up : Fin p ⊕ Fin p → Y) id) =
      dt.term.subst (Sum.elim
        ![(Term.func s (fun j ↦ Term.var (⟨Sum.inl j⟩ : Y))).relabel Sum.inl,
          (Term.func s (fun j ↦ Term.var (⟨Sum.inr j⟩ : Y))).relabel Sum.inl]
        (fun i ↦ Term.var (Sum.inr i))) := by
    have h := relabel_diagTerm dt (ULift.up : Fin p ⊕ Fin p → Y)
      (Term.func s fun j ↦ Term.var (Sum.inl j))
      (Term.func s fun j ↦ Term.var (Sum.inr j))
    simpa only [Term.relabel] using h
  have hlift : TermChainRel V dt _ _ ↔ TermChainRel V dt
      ((Term.func s (fun j ↦ dt.term.subst (Sum.elim ![Term.var (Sum.inl (Sum.inl j)),
        Term.var (Sum.inl (Sum.inr j))] (fun i ↦ Term.var (Sum.inr i))))).relabel
          (Sum.map (ULift.up : Fin p ⊕ Fin p → Y) id))
      ((dt.term.subst (Sum.elim ![Term.func s (fun j ↦ Term.var (Sum.inl (Sum.inl j))),
        Term.func s (fun j ↦ Term.var (Sum.inl (Sum.inr j)))]
        (fun i ↦ Term.var (Sum.inr i)))).relabel
          (Sum.map (ULift.up : Fin p ⊕ Fin p → Y) id)) :=
    ⟨fun h ↦ h.relabel_left (ULift.up : Fin p ⊕ Fin p → Y), fun h ↦ by
      have h' := h.relabel_left (ULift.down : Y → Fin p ⊕ Fin p)
      have hid : Sum.map (ULift.down : Y → Fin p ⊕ Fin p) (id : Fin dt.k → Fin dt.k) ∘
          Sum.map (ULift.up : Fin p ⊕ Fin p → Y) (id : Fin dt.k → Fin dt.k) = id :=
        funext fun x ↦ by cases x <;> rfl
      rwa [Term.relabel_relabel, Term.relabel_relabel, hid, Term.relabel_id,
        Term.relabel_id] at h'⟩
  rw [hlift, hL, hR, ← propSixCongruence_iff_termChainRel hsat Y, ← propSixQuotHom_eq_iff,
    Term.realize_func, (propSixQuotHom V dt Y).map_fun,
    show (propSixQuotHom V dt Y ∘ fun j ↦ ((dt.term.subst (Sum.elim
      ![(Term.var (⟨Sum.inl j⟩ : Y)).relabel Sum.inl,
        (Term.var (⟨Sum.inr j⟩ : Y)).relabel Sum.inl]
      (fun i ↦ Term.var (Sum.inr i)))).realize _)) =
      (diagramSixIsoPropSix hsat Y).hom.hom ∘ fun j ↦ deltaMap V dt Y
        (varietyFreeVar V Y ⟨Sum.inl j⟩, varietyFreeVar V Y ⟨Sum.inr j⟩) from
      funext fun j ↦ (diagramSixIsoPropSix_hom_deltaMap hsat Y
        (Term.var ⟨Sum.inl j⟩) (Term.var ⟨Sum.inr j⟩)).symm,
    ← (diagramSixIsoPropSix hsat Y).hom.hom.map_fun,
    ← diagramSixIsoPropSix_hom_deltaMap hsat Y (Term.func s fun j ↦ Term.var ⟨Sum.inl j⟩)
      (Term.func s fun j ↦ Term.var ⟨Sum.inr j⟩)]
  simp only [Term.realize_func, Term.realize_var]
  exact (Quasivariety.ModelCat.equivOfIso (diagramSixIsoPropSix hsat Y)).injective.eq_iff

/-- **Theorem 2.7 (``, `coextensive.tex:489–525`)**: a variety `V` over an
algebraic language `L` is coextensive in `Variety.ModelCat.{u, v, max u w} V` if and only if
`V` satisfies a diagonalising term `dt` fulfilling the syntactic diagonal identity (2) and
operation compatibility identities (3) modulo `TermChainRel V dt` (`≃_t`). -/
theorem isCoextensive_iff_syntactic_characterization {L : Language.{u, v}} [L.IsAlgebraic]
    (V : L.Variety) :
    IsCoextensive (Variety.ModelCat.{u, v, max u w} V) ↔
      ∃ dt : DiagonalisingTerm L, SatisfiesDiagonalisingTerm V dt ∧
        TermChainRel V dt
          (dt.term.subst (Sum.elim ![Term.var (Sum.inl ()), Term.var (Sum.inl ())]
            (fun i ↦ Term.var (Sum.inr i))))
          (Term.var (Sum.inl ())) ∧
        ∀ (p : ℕ) (s : L.Functions p),
          TermChainRel V dt
            (Term.func s (fun j : Fin p ↦
              dt.term.subst (Sum.elim
                ![Term.var (Sum.inl (Sum.inl j)), Term.var (Sum.inl (Sum.inr j))]
                (fun i ↦ Term.var (Sum.inr i)))))
            (dt.term.subst (Sum.elim
              ![Term.func s (fun j ↦ Term.var (Sum.inl (Sum.inl j))),
                Term.func s (fun j ↦ Term.var (Sum.inl (Sum.inr j)))]
              (fun i ↦ Term.var (Sum.inr i)))) := by
  rw [isCoextensive_iff_deltaMap_hom_and_diag]
  refine ⟨fun ⟨dt, hsat, hX⟩ ↦ ⟨dt, hsat, ?_, fun p s ↦ ?_⟩,
      fun ⟨dt, hsat, hdiag, hhom⟩ ↦ ⟨dt, hsat, fun X ↦ ?_⟩⟩
  · let U := ULift.{max u w} Unit
    have hd := congrArg (diagramSixIsoPropSix hsat U).hom.hom ((hX U).1 ⟨()⟩)
    rw [show varietyFreeVar V U ⟨()⟩ = (Term.var ⟨()⟩ : L.Term U).realize (varietyFreeVar V U)
        from rfl,
      diagramSixIsoPropSix_hom_deltaMap hsat U, diagramSixIsoPropSix_hom_inl_realize hsat U,
      propSixQuotHom_eq_iff, propSixCongruence_iff_termChainRel hsat] at hd
    have hd' := hd.relabel_left (ULift.down : U → Unit)
    have hdL : (dt.term.subst (Sum.elim
          ![(Term.var (⟨()⟩ : U)).relabel Sum.inl, (Term.var (⟨()⟩ : U)).relabel Sum.inl]
          (fun i ↦ Term.var (Sum.inr i)))).relabel (Sum.map (ULift.down : U → Unit) id) =
        dt.term.subst (Sum.elim ![Term.var (Sum.inl ()), Term.var (Sum.inl ())]
          (fun i ↦ Term.var (Sum.inr i))) := by
      have hr := relabel_diagTerm dt (ULift.down : U → Unit) (Term.var ⟨()⟩) (Term.var ⟨()⟩)
      simpa only [Term.relabel] using hr
    have hdR : ((Term.var (⟨()⟩ : U)).relabel Sum.inl : L.Term (U ⊕ Fin dt.k)).relabel
        (Sum.map (ULift.down : U → Unit) id) = Term.var (Sum.inl ()) := by
      simp [Term.relabel]
    rwa [hdL, hdR] at hd'
  · rw [termChainRel_func_iff_deltaMap_comm hsat p s]
    obtain ⟨_, φ, hφ⟩ := hX (ULift.{max u w} (Fin p ⊕ Fin p))
    dsimp only
    rw [← hφ]
    exact (φ.map_fun s fun j ↦
      (varietyFreeVar V _ ⟨Sum.inl j⟩, varietyFreeVar V _ ⟨Sum.inr j⟩)).symm
  · refine ⟨fun x ↦ ?_, ?_⟩
    · have h1 : TermChainRel V dt
          (dt.term.subst (Sum.elim ![(Term.var x).relabel Sum.inl, (Term.var x).relabel Sum.inl]
            (fun i ↦ Term.var (Sum.inr i))))
          ((Term.var x).relabel Sum.inl) := by
        have h0 := hdiag.relabel_left (fun _ : Unit ↦ x)
        have h0L : (dt.term.subst (Sum.elim ![Term.var (Sum.inl ()), Term.var (Sum.inl ())]
              (fun i ↦ Term.var (Sum.inr i)))).relabel (Sum.map (fun _ : Unit ↦ x) id) =
            dt.term.subst (Sum.elim ![(Term.var x).relabel Sum.inl, (Term.var x).relabel Sum.inl]
              (fun i ↦ Term.var (Sum.inr i))) := by
          have hr := relabel_diagTerm dt (fun _ : Unit ↦ x) (Term.var ()) (Term.var ())
          simpa only [Term.relabel] using hr
        have h0R : (Term.var (Sum.inl ()) : L.Term (Unit ⊕ Fin dt.k)).relabel
            (Sum.map (fun _ : Unit ↦ x) id) = (Term.var x).relabel Sum.inl := by
          simp [Term.relabel]
        rwa [h0L, h0R] at h0
      have h2 := (propSixQuotHom_eq_iff V dt X _ _).mpr
        ((propSixCongruence_iff_termChainRel hsat X _ _).mpr h1)
      rw [← diagramSixIsoPropSix_hom_deltaMap hsat X (Term.var x) (Term.var x),
        ← diagramSixIsoPropSix_hom_inl_realize hsat X (Term.var x)] at h2
      exact (Quasivariety.ModelCat.equivOfIso (diagramSixIsoPropSix hsat X)).injective h2
    · refine ⟨
        { toFun := deltaMap V dt X
          map_fun' := ?_
          map_rel' := fun r _ _ ↦ isEmptyElim r }, rfl⟩
      intro p s ps
      let Y := ULift.{max u w} (Fin p ⊕ Fin p)
      have hY_eq := (termChainRel_func_iff_deltaMap_comm hsat p s).mp (hhom p s)
      let φ : varietyFree V Y ⟶ varietyFree V X := Quasivariety.ModelCat.ofHom
        (Quasivariety.freeLift (B := varietyFree V X)
          (fun y ↦ Sum.elim (fun j ↦ (ps j).1) (fun j ↦ (ps j).2) y.down))
      let Φ : diagramSixObj V Y ⟶ diagramSixObj V X :=
        coprod.map φ (𝟙 (varietyInitialSq.{u, v, w} V))
      have hΦ (a b : (varietyFree V Y).carrier) :
          Φ.hom (deltaMap V dt Y (a, b)) = deltaMap V dt X (φ.hom a, φ.hom b) := by
        rw [deltaMap_def, deltaMap_def, dt.map_eval]; congr 1
        · exact Quasivariety.ModelCat.congr_hom (coprod.inl_map φ _) a
        · exact Quasivariety.ModelCat.congr_hom (coprod.inl_map φ _) b
        · funext i
          exact Quasivariety.ModelCat.congr_hom
            (coprod.inr_map φ (𝟙 (varietyInitialSq.{u, v, w} V)))
            (initialConstPair.{u, v, w} V dt i)
      have hpush := congrArg Φ.hom hY_eq.symm
      have hφl : φ.hom ∘ (fun j : Fin p ↦ varietyFreeVar V Y ⟨Sum.inl j⟩) = Prod.fst ∘ ps :=
        funext fun j ↦ by
          rw [Function.comp_apply, Function.comp_apply, varietyFreeVar_def]
          exact Quasivariety.freeLift_freeVar (B := varietyFree V X) _ (⟨Sum.inl j⟩ : Y)
      have hφr : φ.hom ∘ (fun j : Fin p ↦ varietyFreeVar V Y ⟨Sum.inr j⟩) = Prod.snd ∘ ps :=
        funext fun j ↦ by
          rw [Function.comp_apply, Function.comp_apply, varietyFreeVar_def]
          exact Quasivariety.freeLift_freeVar (B := varietyFree V X) _ (⟨Sum.inr j⟩ : Y)
      have hΦvec : Φ.hom ∘ (fun j : Fin p ↦ deltaMap V dt Y
          (varietyFreeVar V Y ⟨Sum.inl j⟩, varietyFreeVar V Y ⟨Sum.inr j⟩)) =
          deltaMap V dt X ∘ ps :=
        funext fun j ↦ (hΦ _ _).trans <| by
          have hl := congrFun hφl j
          have hr := congrFun hφr j
          exact congrArg (deltaMap V dt X) (Prod.ext hl hr)
      rw [hΦ, Φ.hom.map_fun, φ.hom.map_fun, φ.hom.map_fun, hφl, hφr, hΦvec] at hpush
      exact hpush

private theorem termChainRel_term_of_deltaMap_hom {L : Language.{u, v}} [L.IsAlgebraic]
    {V : L.Variety} {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt)
    (Y : Type (max u w))
    (φ : (varietyFree V Y).carrier × (varietyFree V Y).carrier →[L] (diagramSixObj V Y).carrier)
    (hφ : ⇑φ = deltaMap V dt Y)
    {p : ℕ} (s : L.Term (Fin p)) (xs ys : Fin p → Y) :
    TermChainRel V dt
      (s.subst (fun j : Fin p ↦
        dt.term.subst (Sum.elim
          ![Term.var (Sum.inl (xs j)), Term.var (Sum.inl (ys j))]
          (fun i ↦ Term.var (Sum.inr i)))))
      (dt.term.subst (Sum.elim
        ![(s.relabel xs).relabel Sum.inl, (s.relabel ys).relabel Sum.inl]
        (fun i ↦ Term.var (Sum.inr i)))) := by
  have hcomm : s.realize (φ ∘ fun j ↦ (varietyFreeVar V Y (xs j), varietyFreeVar V Y (ys j))) =
      φ (s.realize (fun j ↦ (varietyFreeVar V Y (xs j), varietyFreeVar V Y (ys j)))) :=
    HomClass.realize_term φ
  have hcomm_iso := congrArg (diagramSixIsoPropSix hsat Y).hom.hom hcomm
  rw [← HomClass.realize_term (diagramSixIsoPropSix hsat Y).hom.hom, Term.realize_prod, hφ]
    at hcomm_iso
  have hlhs : s.realize (⇑(diagramSixIsoPropSix hsat Y).hom.hom ∘
        deltaMap V dt Y ∘ fun j ↦ (varietyFreeVar V Y (xs j), varietyFreeVar V Y (ys j))) =
      propSixQuotHom V dt Y ((s.subst (fun j : Fin p ↦ dt.term.subst (Sum.elim
        ![Term.var (Sum.inl (xs j)), Term.var (Sum.inl (ys j))]
        (fun i ↦ Term.var (Sum.inr i))))).realize
          (varietyFreeVar.{u, v, w} V (Y ⊕ Fin dt.k))) := by
    rw [Term.realize_subst, ← HomClass.realize_term (propSixQuotHom V dt Y)]
    congr 1; funext j
    simp only [Function.comp_apply]
    have hj := diagramSixIsoPropSix_hom_deltaMap hsat Y (Term.var (xs j)) (Term.var (ys j))
    simpa only [Term.relabel, Term.realize_var] using hj
  have hrhs : (diagramSixIsoPropSix hsat Y).hom.hom (deltaMap V dt Y
      (s.realize (Prod.fst ∘ fun j ↦ (varietyFreeVar V Y (xs j), varietyFreeVar V Y (ys j))),
       s.realize (Prod.snd ∘ fun j ↦ (varietyFreeVar V Y (xs j), varietyFreeVar V Y (ys j))))) =
      propSixQuotHom V dt Y ((dt.term.subst (Sum.elim
        ![(s.relabel xs).relabel Sum.inl, (s.relabel ys).relabel Sum.inl]
        (fun i ↦ Term.var (Sum.inr i)))).realize
          (varietyFreeVar.{u, v, w} V (Y ⊕ Fin dt.k))) := by
    have hxs : s.realize
        (Prod.fst ∘ fun j ↦ (varietyFreeVar V Y (xs j), varietyFreeVar V Y (ys j))) =
        (s.relabel xs).realize (varietyFreeVar V Y) := by
      change s.realize (varietyFreeVar V Y ∘ xs) = _
      exact (Term.realize_relabel).symm
    have hys : s.realize
        (Prod.snd ∘ fun j ↦ (varietyFreeVar V Y (xs j), varietyFreeVar V Y (ys j))) =
        (s.relabel ys).realize (varietyFreeVar V Y) := by
      change s.realize (varietyFreeVar V Y ∘ ys) = _
      exact (Term.realize_relabel).symm
    rw [hxs, hys, diagramSixIsoPropSix_hom_deltaMap]
  rw [hlhs, hrhs, propSixQuotHom_eq_iff, propSixCongruence_iff_termChainRel hsat] at hcomm_iso
  exact hcomm_iso

/-- Derived-term and arbitrary-generator formulation of Theorem 2.7 (``,
`coextensive.tex:489–525`): a variety `V` over an algebraic language `L` is coextensive in
`Variety.ModelCat.{u, v, max u w} V` if and only if `V` satisfies a diagonalising term `dt` such
that in every generator type `X : Type w`, (2) `t(x, x, c₁, …, cₖ) ≃_t x` holds for all `x : X`,
and (3) `s(t(x₁, y₁, c), …, t(xₚ, yₚ, c)) ≃_t t(s(x₁, …, xₚ), s(y₁, …, yₚ), c)` holds for all
`p : ℕ`, all `p`-ary derived terms `s : L.Term (Fin p)`, and all `xs ys : Fin p → X`. -/
theorem isCoextensive_iff_syntactic_characterization_terms {L : Language.{u, v}} [L.IsAlgebraic]
    (V : L.Variety) :
    IsCoextensive (Variety.ModelCat.{u, v, max u w} V) ↔
      ∃ dt : DiagonalisingTerm L, SatisfiesDiagonalisingTerm V dt ∧
        (∀ (X : Type w) (x : X),
          TermChainRel V dt
            (dt.term.subst (Sum.elim ![Term.var (Sum.inl x), Term.var (Sum.inl x)]
              (fun i ↦ Term.var (Sum.inr i))))
            (Term.var (Sum.inl x))) ∧
        ∀ (X : Type w) (p : ℕ) (s : L.Term (Fin p)) (xs ys : Fin p → X),
          TermChainRel V dt
            (s.subst (fun j : Fin p ↦
              dt.term.subst (Sum.elim
                ![Term.var (Sum.inl (xs j)), Term.var (Sum.inl (ys j))]
                (fun i ↦ Term.var (Sum.inr i)))))
            (dt.term.subst (Sum.elim
              ![(s.relabel xs).relabel Sum.inl, (s.relabel ys).relabel Sum.inl]
              (fun i ↦ Term.var (Sum.inr i)))) := by
  refine ⟨fun hCoex ↦ ?_, fun ⟨dt, hsat, hdiagAll, htermAll⟩ ↦ ?_⟩
  · obtain ⟨dt, hsat, hdiag, _⟩ := (isCoextensive_iff_syntactic_characterization V).mp hCoex
    refine ⟨dt, hsat, fun X x ↦ ?_, fun X p s xs ys ↦ ?_⟩
    · have h0 := hdiag.relabel_left (fun _ : Unit ↦ x)
      have h0L : (dt.term.subst (Sum.elim ![Term.var (Sum.inl ()), Term.var (Sum.inl ())]
            (fun i ↦ Term.var (Sum.inr i)))).relabel (Sum.map (fun _ : Unit ↦ x) id) =
          dt.term.subst (Sum.elim ![Term.var (Sum.inl x), Term.var (Sum.inl x)]
            (fun i ↦ Term.var (Sum.inr i))) := by
        have hr := relabel_diagTerm dt (fun _ : Unit ↦ x) (Term.var ()) (Term.var ())
        simpa only [Term.relabel] using hr
      have h0R : (Term.var (Sum.inl ()) : L.Term (Unit ⊕ Fin dt.k)).relabel
          (Sum.map (fun _ : Unit ↦ x) id) = Term.var (Sum.inl x) := by
        simp [Term.relabel]
      rwa [h0L, h0R] at h0
    · let Y := ULift.{max u w} X
      have hIso := (isCoextensive_iff_forall_isIso_etaHom (hasDiagonalisingTerm_iff.mpr ⟨dt, hsat⟩)
        |>.mp hCoex) Y
      let φ : (varietyFree V Y).carrier × (varietyFree V Y).carrier →[L]
          (diagramSixObj V Y).carrier :=
        (inv (etaHom V Y)).hom.comp
          (varietyProdEquiv (varietyFree V Y) (varietyFree V Y)).symm.toHom
      have hInj : Function.Injective (etaHom V Y).hom :=
        ((Quasivariety.ModelCat.isIso_iff_bijective (etaHom V Y)).mp hIso).1
      have hφ : ⇑φ = deltaMap V dt Y := funext fun q ↦ hInj <|
        (Quasivariety.ModelCat.congr_hom (IsIso.inv_hom_id (etaHom V Y)) _).trans
          (etaHom_deltaMap_eq_symm hsat Y q).symm
      have hY := termChainRel_term_of_deltaMap_hom hsat Y φ hφ s
        (fun j ↦ ⟨xs j⟩) (fun j ↦ ⟨ys j⟩)
      have hdown := hY.relabel_left (ULift.down : Y → X)
      have hlhs : (s.subst (fun j : Fin p ↦ dt.term.subst (Sum.elim
            ![Term.var (Sum.inl (⟨xs j⟩ : Y)), Term.var (Sum.inl (⟨ys j⟩ : Y))]
            (fun i ↦ Term.var (Sum.inr i))))).relabel (Sum.map ULift.down id) =
          s.subst (fun j : Fin p ↦ dt.term.subst (Sum.elim
            ![Term.var (Sum.inl (xs j)), Term.var (Sum.inl (ys j))]
            (fun i ↦ Term.var (Sum.inr i)))) := by
        rw [Term.relabel_subst]; congr 1; funext j
        have hr := relabel_diagTerm dt ULift.down (Term.var ⟨xs j⟩) (Term.var ⟨ys j⟩)
        simpa only [Term.relabel] using hr
      have hrhs : (dt.term.subst (Sum.elim
            ![(s.relabel fun j ↦ (⟨xs j⟩ : Y)).relabel Sum.inl,
              (s.relabel fun j ↦ (⟨ys j⟩ : Y)).relabel Sum.inl]
            (fun i ↦ Term.var (Sum.inr i)))).relabel (Sum.map ULift.down id) =
          dt.term.subst (Sum.elim
            ![(s.relabel xs).relabel Sum.inl, (s.relabel ys).relabel Sum.inl]
            (fun i ↦ Term.var (Sum.inr i))) := by
        rw [relabel_diagTerm dt ULift.down]
        simp only [Term.relabel_relabel, Function.comp_def]
      rwa [hlhs, hrhs] at hdown
  · rw [isCoextensive_iff_syntactic_characterization]
    refine ⟨dt, hsat, ?_, fun p f ↦ ?_⟩
    · have h0 := (hdiagAll (ULift.{w} Unit) ⟨()⟩).relabel_left ULift.down
      have h0L : (dt.term.subst (Sum.elim
            ![Term.var (Sum.inl (⟨()⟩ : ULift.{w} Unit)),
              Term.var (Sum.inl (⟨()⟩ : ULift.{w} Unit))]
            (fun i ↦ Term.var (Sum.inr i)))).relabel (Sum.map ULift.down id) =
          dt.term.subst (Sum.elim ![Term.var (Sum.inl ()), Term.var (Sum.inl ())]
            (fun i ↦ Term.var (Sum.inr i))) := by
        have hr := relabel_diagTerm dt ULift.down
          (Term.var (⟨()⟩ : ULift.{w} Unit)) (Term.var (⟨()⟩ : ULift.{w} Unit))
        simpa only [Term.relabel] using hr
      have h0R : (Term.var (Sum.inl (⟨()⟩ : ULift.{w} Unit)) :
          L.Term (ULift.{w} Unit ⊕ Fin dt.k)).relabel (Sum.map ULift.down id) =
          Term.var (Sum.inl ()) := by
        simp [Term.relabel]
      rwa [h0L, h0R] at h0
    · have hf := (htermAll (ULift.{w} (Fin p ⊕ Fin p)) p (Term.func f Term.var)
        (fun j ↦ ⟨Sum.inl j⟩) (fun j ↦ ⟨Sum.inr j⟩)).relabel_left ULift.down
      have hlhs : ((Term.func f Term.var).subst (fun j : Fin p ↦ dt.term.subst (Sum.elim
            ![Term.var (Sum.inl (⟨Sum.inl j⟩ : ULift.{w} (Fin p ⊕ Fin p))),
              Term.var (Sum.inl (⟨Sum.inr j⟩ : ULift.{w} (Fin p ⊕ Fin p)))]
            (fun i ↦ Term.var (Sum.inr i))))).relabel (Sum.map ULift.down id) =
          Term.func f (fun j : Fin p ↦ dt.term.subst (Sum.elim
            ![Term.var (Sum.inl (Sum.inl j)), Term.var (Sum.inl (Sum.inr j))]
            (fun i ↦ Term.var (Sum.inr i)))) := by
        rw [Term.subst, Term.relabel]; congr 1; funext j
        rw [Term.subst]
        have hr := relabel_diagTerm dt ULift.down
          (Term.var (⟨Sum.inl j⟩ : ULift.{w} (Fin p ⊕ Fin p)))
          (Term.var (⟨Sum.inr j⟩ : ULift.{w} (Fin p ⊕ Fin p)))
        simpa only [Term.relabel] using hr
      have hrhs : (dt.term.subst (Sum.elim
            ![((Term.func f Term.var).relabel
                (fun j : Fin p ↦ (⟨Sum.inl j⟩ : ULift.{w} (Fin p ⊕ Fin p)))).relabel Sum.inl,
              ((Term.func f Term.var).relabel
                (fun j : Fin p ↦ (⟨Sum.inr j⟩ : ULift.{w} (Fin p ⊕ Fin p)))).relabel Sum.inl]
            (fun i ↦ Term.var (Sum.inr i)))).relabel (Sum.map ULift.down id) =
          dt.term.subst (Sum.elim
            ![Term.func f (fun j ↦ Term.var (Sum.inl (Sum.inl j))),
              Term.func f (fun j ↦ Term.var (Sum.inl (Sum.inr j)))]
            (fun i ↦ Term.var (Sum.inr i))) := by
        rw [relabel_diagTerm dt ULift.down]
        simp only [Term.relabel]
      rwa [hlhs, hrhs] at hf

/-! ### Non-Vacuity Witness on Commutative Semirings -/

/-- Explicit diagonalising term `t(a, b, c₁, c₂) = a * c₁ + b * c₂` for `commSemiringVariety`,
with constant pairs `(e₁, e₂) = (1, 0)` and `(e₁', e₂') = (0, 1)`. -/
@[expose] def commSemiringDiagonalisingTerm : DiagonalisingTerm semiringLanguage where
  k := 2
  k_pos := by omega
  term := semiringAddTerm (semiringMulTerm (.var (.inl 0)) (.var (.inr 0)))
    (semiringMulTerm (.var (.inl 1)) (.var (.inr 1)))
  leftConst := ![semiringOneTerm, semiringZeroTerm]
  rightConst := ![semiringZeroTerm, semiringOneTerm]

/-- `commSemiringVariety` satisfies `commSemiringDiagonalisingTerm`. -/
theorem satisfiesDiagonalisingTerm_commSemiringVariety :
    SatisfiesDiagonalisingTerm commSemiringVariety commSemiringDiagonalisingTerm := by
  rw [satisfiesDiagonalisingTerm_iff]; intro M _ hM
  obtain ⟨inst, rfl⟩ := models_commSemiringVariety_iff.mp hM
  rw [DiagonalisingTerm.holdsIn_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;>
    simp [commSemiringDiagonalisingTerm, DiagonalisingTerm.eval_def,
      DiagonalisingTerm.leftVal_def, DiagonalisingTerm.rightVal_def]

/-- Non-vacuity witness for Theorem 2.7 (`isCoextensive_iff_syntactic_characterization`):
`commSemiringVariety` satisfies the syntactic characterization of coextensive varieties. -/
theorem syntacticCharacterization_commSemiringVariety :
    ∃ dt : DiagonalisingTerm semiringLanguage,
      SatisfiesDiagonalisingTerm commSemiringVariety dt ∧
      TermChainRel commSemiringVariety dt
        (dt.term.subst (Sum.elim ![Term.var (Sum.inl ()), Term.var (Sum.inl ())]
          (fun i ↦ Term.var (Sum.inr i))))
        (Term.var (Sum.inl ())) ∧
      ∀ (p : ℕ) (s : semiringLanguage.Functions p),
        TermChainRel commSemiringVariety dt
          (Term.func s (fun j : Fin p ↦
            dt.term.subst (Sum.elim
              ![Term.var (Sum.inl (Sum.inl j)), Term.var (Sum.inl (Sum.inr j))]
              (fun i ↦ Term.var (Sum.inr i)))))
          (dt.term.subst (Sum.elim
            ![Term.func s (fun j ↦ Term.var (Sum.inl (Sum.inl j))),
              Term.func s (fun j ↦ Term.var (Sum.inl (Sum.inr j)))]
            (fun i ↦ Term.var (Sum.inr i)))) :=
  (isCoextensive_iff_syntactic_characterization.{0, 0, 0} commSemiringVariety).mp
    isCoextensive_commSemiringVariety

end SyntacticTheorem

end Papers.arxiv_2104_12188
