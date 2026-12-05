module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valdigleis S. Costa, Benjamín C. Bedregal,
   Regivan H. N. Santiago, "On Typical Hesitant Fuzzy Languages and Automata", arXiv:2102.09347,
   https://arxiv.org/abs/2102.09347. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2102_09347.Automata

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Positivity

/-!
# Characterization of Languages Computed by NTHFAs

Formalization of Section 3 (*A Characterization of the Languages Computed by NTHFA*,
`main.tex:318-496`) of *On Typical Hesitant Fuzzy Languages and Automata* (`arXiv:2102.09347`).

## Main definitions

* `Papers.arxiv_2102_09347.thflUnion`, `Papers.arxiv_2102_09347.thflFinUnion`:
  binary and finite-family `\mathbb{H}`-union of THFLs (`eq:Uniao`, `main.tex:322-328`).
* `Papers.arxiv_2102_09347.NTHFA.union`: disjoint-union NTHFA construction (`main.tex:335-346`).
* `Papers.arxiv_2102_09347.NTHFA.toCDTHFA`: finite-state deterministic value-space CDTHFA
  equivalent to an arbitrary finite-state NTHFA over a finite alphabet.
* `Papers.arxiv_2102_09347.nonRegularTHFL`: explicit THFL outside `\mathbb{T}_{\mathcal{R}}`
  (`main.tex:454-457`).

## Main results

* `union_mem_regularTHFL` (`teo:Uniao`, `main.tex:330`): closure of `\mathbb{T}_{\mathcal{R}}`
  under binary `\mathbb{H}`-union.
* `finUnion_mem_regularTHFL` (`col:Uniao`, `main.tex:380`): closure of
  `\mathbb{T}_{\mathcal{R}}` under finite `\mathbb{H}`-union.
* `mem_regularTHFL_iff` (`teo:Finitude`, `main.tex:390`): `f ∈ \mathbb{T}_{\mathcal{R}}` iff
  `R_f` is finite and `S_f^k` is a regular language for every `k ∈ R_f`.
* `exists_not_mem_regularTHFL` (`col:LimitacaoH-Regular`, `main.tex:449`) and
  `regularTHFL_ssubset_univ` (`Ima:hierarquiaH`, `main.tex:463-480`).
* `not_countable_regularTHFL` (`teo:CardinalidadeTHFL`, `main.tex:482`): uncountability of
  `\mathbb{T}_{\mathcal{R}}`.
-/

public section

namespace Papers.arxiv_2102_09347

open scoped THFE

/-! ### `\mathbb{H}`-Union of THFLs and Closure of `\mathbb{T}_{\mathcal{R}}` -/

/-- Binary `\mathbb{H}`-union `(f₁ ⨄ f₂)(w) = f₁(w) ⊔ f₂(w)` (`main.tex:322-328`). -/
noncomputable def thflUnion {α : Type*} (f₁ f₂ : THFL α) : THFL α :=
  fun w ↦ f₁ w ⊔ f₂ w

/-- Finite-family `\mathbb{H}`-union `\biguplus_{i ∈ s} f_i` (`main.tex:381`). -/
noncomputable def thflFinUnion {α ι : Type*} (s : Finset ι) (f : ι → THFL α) : THFL α :=
  fun w ↦ s.sup fun i ↦ f i w

theorem thflUnion_eq {α : Type*} (f₁ f₂ : THFL α) (w : List α) :
    thflUnion f₁ f₂ w = f₁ w ⊔ f₂ w := by
  rfl

theorem thflFinUnion_eq {α ι : Type*} (s : Finset ι) (f : ι → THFL α) (w : List α) :
    thflFinUnion s f w = s.sup fun i ↦ f i w := by
  rfl

@[simp]
theorem thflFinUnion_empty {α ι : Type*} (f : ι → THFL α) :
    thflFinUnion (∅ : Finset ι) f = fun _ ↦ ⊥ := by
  funext w
  simp [thflFinUnion]

theorem thflFinUnion_insert {α ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι}
    (f : ι → THFL α) :
    thflFinUnion (insert i s) f = thflUnion (f i) (thflFinUnion s f) := by
  funext w
  simp [thflFinUnion, thflUnion]

/-- Constant-output 1-state NTHFA computing the constant THFL `w ↦ X`. -/
def NTHFA.const (α : Type*) (X : THFE) : NTHFA α Unit where
  trans _ _ _ := THFE.one
  start := ()
  final _ := X

@[simp]
theorem NTHFA.language_const (α : Type*) (X : THFE) :
    (NTHFA.const α X).language = fun _ ↦ X := by
  funext w
  have heval : (NTHFA.const α X).evalTrans () w () = ⊤ := by
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton w a ih =>
      rw [NTHFA.evalTrans_append_singleton]
      have htr : (NTHFA.const α X).trans () a () = THFE.one := rfl
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sup_singleton, ih, htr,
        THFE.top_eq_one, THFE.infComb_one]
  rw [NTHFA.language_eq]
  have hstart : (NTHFA.const α X).start = () := rfl
  have hfin : (NTHFA.const α X).final () = X := rfl
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sup_singleton, hstart, heval, hfin,
    THFE.top_eq_one, THFE.one_infComb]

/-- Disjoint-union NTHFA construction (`main.tex:335-346`) on state space `Option (Q₁ ⊕ Q₂)`
with fresh initial state `none`. -/
noncomputable def NTHFA.union {α Q₁ Q₂ : Type*} (M₁ : NTHFA α Q₁) (M₂ : NTHFA α Q₂) :
    NTHFA α (Option (Q₁ ⊕ Q₂)) where
  start := none
  final
    | none => M₁.final M₁.start ⊔ M₂.final M₂.start
    | some (Sum.inl s) => M₁.final s
    | some (Sum.inr p) => M₂.final p
  trans
    | some (Sum.inl s), a, some (Sum.inl s') => M₁.trans s a s'
    | none, a, some (Sum.inl s') => M₁.trans M₁.start a s'
    | some (Sum.inr p), a, some (Sum.inr p') => M₂.trans p a p'
    | none, a, some (Sum.inr p') => M₂.trans M₂.start a p'
    | _, _, _ => ⊥

private theorem NTHFA.evalTrans_union_none {α Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (M₁ : NTHFA α Q₁) (M₂ : NTHFA α Q₂) {w : List α} (hw : w ≠ []) :
    (M₁.union M₂).evalTrans none w none = ⊥ := by
  cases w using List.reverseRecOn with
  | nil => exact absurd rfl hw
  | append_singleton u a =>
    rw [NTHFA.evalTrans_append_singleton]
    apply le_antisymm _ bot_le
    refine Finset.sup_le fun q _ ↦ ?_
    have htr : (M₁.union M₂).trans q a none = ⊥ := by
      cases q with
      | none => rfl
      | some x => cases x <;> rfl
    rw [htr, THFE.bot_eq_zero, THFE.infComb_zero]

private theorem NTHFA.evalTrans_union_inl {α Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (M₁ : NTHFA α Q₁) (M₂ : NTHFA α Q₂) {w : List α} (hw : w ≠ []) (s : Q₁) :
    (M₁.union M₂).evalTrans none w (some (Sum.inl s)) = M₁.evalTrans M₁.start w s := by
  induction w using List.reverseRecOn generalizing s with
  | nil => exact absurd rfl hw
  | append_singleton u a ih =>
    by_cases hu : u = []
    · subst hu
      simp [NTHFA.union]
    · rw [NTHFA.evalTrans_append_singleton, NTHFA.evalTrans_append_singleton]
      apply le_antisymm
      · refine Finset.sup_le fun q _ ↦ ?_
        cases q with
        | none =>
          rw [NTHFA.evalTrans_union_none M₁ M₂ hu, THFE.bot_eq_zero, THFE.zero_infComb]
          exact bot_le
        | some x =>
          cases x with
          | inl s' =>
            rw [ih hu s']
            exact Finset.le_sup (f := fun r ↦ M₁.evalTrans M₁.start u r ⊗ M₁.trans r a s)
              (Finset.mem_univ s')
          | inr p' =>
            have htr : (M₁.union M₂).trans (some (Sum.inr p')) a (some (Sum.inl s)) = ⊥ := rfl
            rw [htr, THFE.bot_eq_zero, THFE.infComb_zero]
            exact bot_le
      · refine Finset.sup_le fun s' _ ↦ ?_
        rw [← ih hu s']
        exact Finset.le_sup
          (f := fun q ↦ (M₁.union M₂).evalTrans none u q ⊗
            (M₁.union M₂).trans q a (some (Sum.inl s)))
          (Finset.mem_univ (some (Sum.inl s')))

private theorem NTHFA.evalTrans_union_inr {α Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (M₁ : NTHFA α Q₁) (M₂ : NTHFA α Q₂) {w : List α} (hw : w ≠ []) (p : Q₂) :
    (M₁.union M₂).evalTrans none w (some (Sum.inr p)) = M₂.evalTrans M₂.start w p := by
  induction w using List.reverseRecOn generalizing p with
  | nil => exact absurd rfl hw
  | append_singleton u a ih =>
    by_cases hu : u = []
    · subst hu
      simp [NTHFA.union]
    · rw [NTHFA.evalTrans_append_singleton, NTHFA.evalTrans_append_singleton]
      apply le_antisymm
      · refine Finset.sup_le fun q _ ↦ ?_
        cases q with
        | none =>
          rw [NTHFA.evalTrans_union_none M₁ M₂ hu, THFE.bot_eq_zero, THFE.zero_infComb]
          exact bot_le
        | some x =>
          cases x with
          | inl s' =>
            have htr : (M₁.union M₂).trans (some (Sum.inl s')) a (some (Sum.inr p)) = ⊥ := rfl
            rw [htr, THFE.bot_eq_zero, THFE.infComb_zero]
            exact bot_le
          | inr p' =>
            rw [ih hu p']
            exact Finset.le_sup (f := fun r ↦ M₂.evalTrans M₂.start u r ⊗ M₂.trans r a p)
              (Finset.mem_univ p')
      · refine Finset.sup_le fun p' _ ↦ ?_
        rw [← ih hu p']
        exact Finset.le_sup
          (f := fun q ↦ (M₁.union M₂).evalTrans none u q ⊗
            (M₁.union M₂).trans q a (some (Sum.inr p)))
          (Finset.mem_univ (some (Sum.inr p')))

/-- Correctness of the disjoint-union NTHFA construction (`main.tex:347-375`). -/
@[simp]
theorem NTHFA.language_union {α Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (M₁ : NTHFA α Q₁) (M₂ : NTHFA α Q₂) :
    (M₁.union M₂).language = thflUnion M₁.language M₂.language := by
  funext w
  by_cases hw : w = []
  · subst hw
    simp [NTHFA.union, thflUnion]
  · rw [NTHFA.language_eq, thflUnion_eq, NTHFA.language_eq, NTHFA.language_eq]
    apply le_antisymm
    · refine Finset.sup_le fun q _ ↦ ?_
      cases q with
      | none =>
        change (M₁.union M₂).evalTrans none w none ⊗ (M₁.union M₂).final none ≤ _
        rw [NTHFA.evalTrans_union_none M₁ M₂ hw, THFE.bot_eq_zero, THFE.zero_infComb]
        exact bot_le
      | some x =>
        cases x with
        | inl s =>
          change (M₁.union M₂).evalTrans none w (some (Sum.inl s)) ⊗ M₁.final s ≤ _
          rw [NTHFA.evalTrans_union_inl M₁ M₂ hw s]
          exact le_trans
            (Finset.le_sup (f := fun r ↦ M₁.evalTrans M₁.start w r ⊗ M₁.final r)
              (Finset.mem_univ s))
            le_sup_left
        | inr p =>
          change (M₁.union M₂).evalTrans none w (some (Sum.inr p)) ⊗ M₂.final p ≤ _
          rw [NTHFA.evalTrans_union_inr M₁ M₂ hw p]
          exact le_trans
            (Finset.le_sup (f := fun r ↦ M₂.evalTrans M₂.start w r ⊗ M₂.final r)
              (Finset.mem_univ p))
            le_sup_right
    · refine sup_le (Finset.sup_le fun s _ ↦ ?_) (Finset.sup_le fun p _ ↦ ?_)
      · rw [← NTHFA.evalTrans_union_inl M₁ M₂ hw s]
        exact Finset.le_sup
          (f := fun q ↦ (M₁.union M₂).evalTrans (M₁.union M₂).start w q ⊗ (M₁.union M₂).final q)
          (Finset.mem_univ (some (Sum.inl s)))
      · rw [← NTHFA.evalTrans_union_inr M₁ M₂ hw p]
        exact Finset.le_sup
          (f := fun q ↦ (M₁.union M₂).evalTrans (M₁.union M₂).start w q ⊗ (M₁.union M₂).final q)
          (Finset.mem_univ (some (Sum.inr p)))

/-- Theorem `\label{teo:Uniao}` (`main.tex:330-332`): if `f₁, f₂ ∈ \mathbb{T}_{\mathcal{R}}`,
then `f₁ ⨄ f₂ ∈ \mathbb{T}_{\mathcal{R}}`. -/
theorem union_mem_regularTHFL {α : Type*} {f₁ f₂ : THFL α}
    (h₁ : f₁ ∈ RegularTHFL α) (h₂ : f₂ ∈ RegularTHFL α) :
    thflUnion f₁ f₂ ∈ RegularTHFL α := by
  rcases mem_regularTHFL.mp h₁ with ⟨Q₁, hQ₁, M₁, rfl⟩
  rcases mem_regularTHFL.mp h₂ with ⟨Q₂, hQ₂, M₂, rfl⟩
  let _ := hQ₁
  let _ := hQ₂
  rw [← NTHFA.language_union M₁ M₂]
  exact (M₁.union M₂).language_mem_regularTHFL

/-- Corollary `\label{col:Uniao}` (`main.tex:380-386`): any finite `\mathbb{H}`-union of
languages in `\mathbb{T}_{\mathcal{R}}` is computed by an NTHFA (belongs to
`\mathbb{T}_{\mathcal{R}}`). -/
theorem finUnion_mem_regularTHFL {α ι : Type*} (s : Finset ι) {f : ι → THFL α}
    (hf : ∀ i ∈ s, f i ∈ RegularTHFL α) :
    thflFinUnion s f ∈ RegularTHFL α := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [thflFinUnion_empty, ← NTHFA.language_const α ⊥]
    exact (NTHFA.const α ⊥).language_mem_regularTHFL
  | insert i s hi ih =>
    rw [thflFinUnion_insert]
    exact union_mem_regularTHFL (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### Finite Value-Space Determinization of an NTHFA -/

private theorem finset_sup_subset_of_subset {ι : Type*} {S : Finset unitInterval}
    (h0 : (0 : unitInterval) ∈ S) (s : Finset ι) (g : ι → THFE)
    (hg : ∀ i ∈ s, (g i).toFinset ⊆ S) :
    (s.sup g).toFinset ⊆ S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, THFE.bot_eq_zero, THFE.toFinset_zero]
    exact Finset.singleton_subset_iff.mpr h0
  | insert i s _ ih =>
    rw [Finset.sup_insert]
    exact THFE.supComb_subset_of_subset (hg i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- The finite pool of `[0, 1]` membership degrees occurring in `{0, 1}` and all transitions of
an NTHFA `M` over a finite alphabet and finite state set. -/
noncomputable def NTHFA.valuePool {α Q : Type*} [Fintype α] [Fintype Q] (M : NTHFA α Q) :
    Finset unitInterval :=
  ({0, 1} : Finset unitInterval) ∪
    ((Finset.univ : Finset (Q × α × Q)).biUnion fun p ↦ (M.trans p.1 p.2.1 p.2.2).toFinset)

private theorem NTHFA.zero_mem_valuePool {α Q : Type*} [Fintype α] [Fintype Q] (M : NTHFA α Q) :
    (0 : unitInterval) ∈ M.valuePool := by
  simp [NTHFA.valuePool]

private theorem NTHFA.one_mem_valuePool {α Q : Type*} [Fintype α] [Fintype Q] (M : NTHFA α Q) :
    (1 : unitInterval) ∈ M.valuePool := by
  simp [NTHFA.valuePool]

private theorem NTHFA.trans_subset_valuePool {α Q : Type*} [Fintype α] [Fintype Q]
    (M : NTHFA α Q) (q : Q) (a : α) (q' : Q) :
    (M.trans q a q').toFinset ⊆ M.valuePool := by
  intro x hx
  simp only [NTHFA.valuePool, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact Or.inr ⟨(q, a, q'), hx⟩

/-- Type of THFEs whose membership degrees lie in `M.valuePool`. -/
abbrev NTHFA.PoolTHFE {α Q : Type*} [Fintype α] [Fintype Q] (M : NTHFA α Q) :=
  {X : THFE // X.toFinset ⊆ M.valuePool}

theorem NTHFA.finite_poolTHFE {α Q : Type*} [Fintype α] [Fintype Q] (M : NTHFA α Q) :
    Finite M.PoolTHFE :=
  (THFE.finite_subset_finset M.valuePool).to_subtype

/-- Finite-state CDTHFA obtained from an NTHFA `M` by tracking the state vector
`q ↦ \widehat{ψ}(q₀, w, q)` inside the finite value pool `M.PoolTHFE`. -/
noncomputable def NTHFA.toCDTHFA {α Q : Type*} [Fintype α] [Fintype Q] (M : NTHFA α Q) :
    CDTHFA α (Q → M.PoolTHFE) where
  start q := ⟨NTHFA.initVec M.start q, by
    by_cases h : M.start = q
    · rw [h, NTHFA.initVec_self, THFE.top_eq_one, THFE.toFinset_one]
      exact Finset.singleton_subset_iff.mpr M.one_mem_valuePool
    · rw [NTHFA.initVec_of_ne h, THFE.bot_eq_zero, THFE.toFinset_zero]
      exact Finset.singleton_subset_iff.mpr M.zero_mem_valuePool⟩
  step v a q' := ⟨M.stepVec (fun q ↦ (v q).1) a q', by
    rw [NTHFA.stepVec_apply]
    refine finset_sup_subset_of_subset M.zero_mem_valuePool Finset.univ _ fun q _ ↦ ?_
    exact THFE.infComb_subset_of_subset (v q).2 (M.trans_subset_valuePool q a q')⟩
  output v := Finset.univ.sup fun q ↦ (v q).1 ⊗ M.final q

theorem NTHFA.toCDTHFA_eval_val {α Q : Type*} [Fintype α] [Fintype Q] (M : NTHFA α Q)
    (w : List α) (q : Q) :
    (M.toCDTHFA.eval w q).1 = M.evalTrans M.start w q := by
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    rw [TauCeti.DFAO.eval_nil, NTHFA.evalTrans_eq_evalVec, NTHFA.evalVec_nil]
    rfl
  | append_singleton u a ih =>
    rw [TauCeti.DFAO.eval_append_singleton, NTHFA.evalTrans_append_singleton]
    change M.stepVec (fun r ↦ (M.toCDTHFA.eval u r).1) a q = _
    rw [NTHFA.stepVec_apply]
    simp only [ih]

/-- Correctness of the finite value-space CDTHFA construction: `M.toCDTHFA` computes the exact
same THFL as `M`. -/
@[simp]
theorem NTHFA.toCDTHFA_language {α Q : Type*} [Fintype α] [Fintype Q] (M : NTHFA α Q) :
    M.toCDTHFA.language = M.language := by
  funext w
  rw [CDTHFA.language_eq, NTHFA.language_eq]
  change (Finset.univ.sup fun q ↦ (M.toCDTHFA.eval w q).1 ⊗ M.final q) = _
  simp only [NTHFA.toCDTHFA_eval_val]

/-! ### Theorem `\label{teo:Finitude}`: Characterization of `\mathbb{T}_{\mathcal{R}}` -/

/-- Crisp-transition NTHFA `M_k` associated with a DFA `A` and a THFE `k` (`main.tex:425-431`). -/
noncomputable def NTHFA.ofDFACut {α Q : Type*} (A : DFA α Q) (k : THFE) : NTHFA α Q where
  trans q a q' := by classical exact if A.step q a = q' then ⊤ else ⊥
  start := A.start
  final q := by classical exact if q ∈ A.accept then k else ⊥

private theorem NTHFA.evalTrans_ofDFACut {α Q : Type*} [Fintype Q] (A : DFA α Q) (k : THFE)
    (w : List α) (q : Q) :
    (NTHFA.ofDFACut A k).evalTrans A.start w q =
      by classical exact if A.eval w = q then ⊤ else ⊥ := by
  classical
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    rw [DFA.eval_nil]
    by_cases h : A.start = q
    · subst h; simp
    · simp [NTHFA.evalTrans_nil_of_ne _ h, h]
  | append_singleton u a ih =>
    rw [NTHFA.evalTrans_append_singleton, DFA.eval_append_singleton]
    apply le_antisymm
    · refine Finset.sup_le fun q'' _ ↦ ?_
      rw [ih q'']
      by_cases hu : A.eval u = q''
      · subst hu
        simp only [ite_true, THFE.top_eq_one, THFE.one_infComb]
        change (if A.step (A.eval u) a = q then ⊤ else ⊥) ≤ _
        exact le_rfl
      · simp only [hu, ite_false, THFE.bot_eq_zero, THFE.zero_infComb]
        exact bot_le
    · by_cases hstep : A.step (A.eval u) a = q
      · simp only [hstep, ite_true]
        refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (A.eval u)))
        rw [ih (A.eval u)]
        have htr : (NTHFA.ofDFACut A k).trans (A.eval u) a q = ⊤ := by
          simp [NTHFA.ofDFACut, hstep]
        simp [htr]
      · simp only [hstep, ite_false]
        exact bot_le

theorem NTHFA.language_ofDFACut {α Q : Type*} [Fintype Q] (A : DFA α Q) (k : THFE) (w : List α) :
    (NTHFA.ofDFACut A k).language w =
      by classical exact if w ∈ A.accepts then k else ⊥ := by
  classical
  rw [NTHFA.language_eq]
  have hstart : (NTHFA.ofDFACut A k).start = A.start := rfl
  rw [hstart]
  apply le_antisymm
  · refine Finset.sup_le fun q _ ↦ ?_
    rw [NTHFA.evalTrans_ofDFACut A k w q]
    by_cases hq : A.eval w = q
    · subst hq
      simp only [ite_true, THFE.top_eq_one, THFE.one_infComb]
      change (if A.eval w ∈ A.accept then k else ⊥) ≤ _
      simp [DFA.mem_accepts]
    · simp only [hq, ite_false, THFE.bot_eq_zero, THFE.zero_infComb]
      exact bot_le
  · by_cases hw : w ∈ A.accepts
    · simp only [hw, ite_true]
      refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (A.eval w)))
      rw [NTHFA.evalTrans_ofDFACut A k w (A.eval w)]
      have hacc : A.eval w ∈ A.accept := A.mem_accepts.mp hw
      have hfin : (NTHFA.ofDFACut A k).final (A.eval w) = k := by
        simp [NTHFA.ofDFACut, hacc]
      simp [hfin]
    · simp only [hw, ite_false]
      exact bot_le

/-- Theorem `\label{teo:Finitude}` (`main.tex:390-396`): a THFL `f` over a finite alphabet belongs
to `\mathbb{T}_{\mathcal{R}}` if and only if its range `R_f` is finite and every upper cut
`S_f^k` (`k ∈ R_f`) is a regular language. -/
theorem mem_regularTHFL_iff {α : Type*} [Finite α] {f : THFL α} :
    f ∈ RegularTHFL α ↔
      (rangeTHFS f).Finite ∧ ∀ k ∈ rangeTHFS f, (cutLanguage f k).IsRegular := by
  let _ : Fintype α := Fintype.ofFinite α
  constructor
  · intro hf
    rcases mem_regularTHFL.mp hf with ⟨Q, hQ, M, rfl⟩
    let _ := hQ
    have hfinState : Finite (Q → M.PoolTHFE) := by
      have _ := M.finite_poolTHFE
      infer_instance
    let _ : Fintype (Q → M.PoolTHFE) := Fintype.ofFinite _
    refine ⟨?_, ?_⟩
    · have hsub : rangeTHFS M.language ⊆ Set.range M.toCDTHFA.output := by
        intro X hX
        rcases mem_rangeTHFS.mp hX with ⟨w, rfl⟩
        rw [← M.toCDTHFA_language]
        exact ⟨M.toCDTHFA.eval w, (M.toCDTHFA.language_eq w).symm⟩
      exact (Set.finite_range M.toCDTHFA.output).subset hsub
    · intro k _
      rw [Language.isRegular_iff]
      let e : (Q → M.PoolTHFE) ≃ Fin (Fintype.card (Q → M.PoolTHFE)) := Fintype.equivFin _
      refine ⟨Fin (Fintype.card (Q → M.PoolTHFE)), inferInstance,
        (M.toCDTHFA.toDFA {X : THFE | k ≤ X}).reindex e, ?_⟩
      rw [DFA.accepts_reindex]
      ext w
      rw [TauCeti.DFAO.mem_accepts_toDFA, mem_cutLanguage]
      change k ≤ M.toCDTHFA.output (M.toCDTHFA.eval w) ↔ k ≤ M.language w
      rw [← M.toCDTHFA.language_eq w, M.toCDTHFA_language]
  · rintro ⟨hfin, hreg⟩
    classical
    let s : Finset THFE := hfin.toFinset
    have hmem : ∀ k ∈ s, ∃ (Q : Type) (_ : Fintype Q) (A : DFA α Q),
        A.accepts = cutLanguage f k := by
      intro k hk
      exact Language.isRegular_iff.mp (hreg k (hfin.mem_toFinset.mp hk))
    let g : THFE → THFL α := fun k ↦ fun w ↦ if k ≤ f w then k else ⊥
    have hg : ∀ k ∈ s, g k ∈ RegularTHFL α := by
      intro k hk
      rcases hmem k hk with ⟨Q, hQ, A, hA⟩
      let _ := hQ
      have hlang : (NTHFA.ofDFACut A k).language = g k := by
        funext w
        rw [NTHFA.language_ofDFACut, hA]
        by_cases hkw : k ≤ f w
        · simp [g, hkw]
        · simp [g, hkw]
      rw [← hlang]
      exact (NTHFA.ofDFACut A k).language_mem_regularTHFL
    have hunion : thflFinUnion s g ∈ RegularTHFL α := finUnion_mem_regularTHFL s hg
    have heq : thflFinUnion s g = f := by
      funext w
      rw [thflFinUnion_eq]
      apply le_antisymm
      · refine Finset.sup_le fun k _ ↦ ?_
        dsimp only [g]
        split_ifs with hk
        · exact hk
        · exact bot_le
      · have hfw : f w ∈ s := hfin.mem_toFinset.mpr (mem_rangeTHFS.mpr ⟨w, rfl⟩)
        refine le_trans ?_ (Finset.le_sup (f := fun k ↦ g k w) hfw)
        simp [g]
    rwa [heq] at hunion

/-! ### Non-Regular THFL (`col:LimitacaoH-Regular`) and Strict Inclusion (`Ima:hierarquiaH`) -/

private noncomputable def dyadicDegree (i : ℕ) : unitInterval :=
  ⟨1 / ((2 : ℝ) ^ i + 1), by positivity, by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ i + 1 := by
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ i := by positivity
      linarith
    exact (div_le_one (by positivity)).mpr h1⟩

private theorem dyadicDegree_strictAnti : StrictAnti dyadicDegree := by
  intro i j hij
  change (1 : ℝ) / ((2 : ℝ) ^ j + 1) < 1 / ((2 : ℝ) ^ i + 1)
  have hpow : (2 : ℝ) ^ i < (2 : ℝ) ^ j := by
    exact_mod_cast Nat.pow_lt_pow_right (by omega : 1 < 2) hij
  have hden : (2 : ℝ) ^ i + 1 < (2 : ℝ) ^ j + 1 := by linarith
  exact one_div_lt_one_div_of_lt (by positivity) hden

/-- Explicit THFL `f(w) = ⋃_{i=0}^{|w|} {1 / (2^i + 1)}` (`main.tex:454-457`). -/
noncomputable def nonRegularTHFL (α : Type*) : THFL α :=
  fun w ↦
    ⟨(Finset.range (w.length + 1)).image dyadicDegree,
      Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ _⟩

theorem nonRegularTHFL_card (α : Type*) (w : List α) :
    (nonRegularTHFL α w).toFinset.card = w.length + 1 := by
  change ((Finset.range (w.length + 1)).image dyadicDegree).card = w.length + 1
  rw [Finset.card_image_of_injective _ dyadicDegree_strictAnti.injective, Finset.card_range]

/-- Corollary `\label{col:LimitacaoH-Regular}` (`main.tex:449-459`): over any finite non-empty
alphabet, there exists a THFL not computed by any NTHFA. -/
theorem exists_not_mem_regularTHFL (α : Type*) [Finite α] [Nonempty α] :
    ∃ f : THFL α, f ∉ RegularTHFL α := by
  refine ⟨nonRegularTHFL α, fun hmem ↦ ?_⟩
  have hfin : (rangeTHFS (nonRegularTHFL α)).Finite := (mem_regularTHFL_iff.mp hmem).1
  obtain ⟨a⟩ := ‹Nonempty α›
  have hinj : Function.Injective (fun n : ℕ ↦ nonRegularTHFL α (List.replicate n a)) := by
    intro m n hmn
    have hcard := congrArg (fun X : THFE ↦ X.toFinset.card) hmn
    simp only [nonRegularTHFL_card, List.length_replicate] at hcard
    exact Nat.succ.inj hcard
  have hrange_inf : (Set.range (fun n : ℕ ↦ nonRegularTHFL α (List.replicate n a))).Infinite :=
    Set.infinite_range_of_injective hinj
  have hsub : Set.range (fun n : ℕ ↦ nonRegularTHFL α (List.replicate n a)) ⊆
      rangeTHFS (nonRegularTHFL α) := by
    rintro _ ⟨n, rfl⟩
    exact mem_rangeTHFS.mpr ⟨List.replicate n a, rfl⟩
  exact hrange_inf (hfin.subset hsub)

/-- Figure 1 (`main.tex:463-480`): `\mathbb{T}_{\mathcal{R}}` is a
strict subset of `\mathbb{T}` over any finite non-empty alphabet. -/
theorem regularTHFL_ssubset_univ (α : Type*) [Finite α] [Nonempty α] :
    RegularTHFL α ⊂ Set.univ := by
  refine ⟨Set.subset_univ _, fun h ↦ ?_⟩
  obtain ⟨f, hf⟩ := exists_not_mem_regularTHFL α
  exact hf (h (Set.mem_univ f))

/-! ### Theorem `\label{teo:CardinalidadeTHFL}`: Uncountability of `\mathbb{T}_{\mathcal{R}}` -/

/-- Two-state constant-singleton NTHFA `M_x` (`main.tex:487-494`) computing `w ↦ {x}`. -/
def NTHFA.constSingleton (α : Type*) (x : unitInterval) : NTHFA α (Fin 2) where
  trans _ _ _ := THFE.singleton x
  start := 0
  final _ := THFE.singleton x

theorem NTHFA.language_constSingleton (α : Type*) (x : unitInterval) :
    (NTHFA.constSingleton α x).language = fun _ ↦ THFE.singleton x := by
  funext w
  cases w using List.reverseRecOn with
  | nil => simp [NTHFA.constSingleton]
  | append_singleton u a =>
    have heval : ∀ (v : List α) (b : α) (q : Fin 2),
        (NTHFA.constSingleton α x).evalTrans 0 (v ++ [b]) q = THFE.singleton x := by
      intro v b
      induction v using List.reverseRecOn generalizing b with
      | nil =>
        intro q
        simp [NTHFA.constSingleton]
      | append_singleton v' c ih =>
        intro q
        rw [NTHFA.evalTrans_append_singleton]
        apply le_antisymm
        · refine Finset.sup_le fun r _ ↦ ?_
          rw [ih c r]
          simp [NTHFA.constSingleton]
        · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (0 : Fin 2)))
          rw [ih c 0]
          simp [NTHFA.constSingleton]
    rw [NTHFA.language_eq]
    apply le_antisymm
    · refine Finset.sup_le fun q _ ↦ ?_
      change (NTHFA.constSingleton α x).evalTrans 0 (u ++ [a]) q ⊗ THFE.singleton x ≤ _
      rw [heval u a q, THFE.infComb_idem]
    · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (0 : Fin 2)))
      change THFE.singleton x ≤
        (NTHFA.constSingleton α x).evalTrans 0 (u ++ [a]) 0 ⊗ THFE.singleton x
      rw [heval u a 0, THFE.infComb_idem]

/-- Theorem `\label{teo:CardinalidadeTHFL}` (`main.tex:482-496`): the set
`\mathbb{T}_{\mathcal{R}}` is uncountable (nondenumerable). -/
theorem not_countable_regularTHFL (α : Type*) : ¬ (RegularTHFL α).Countable := by
  intro hcount
  let emb : unitInterval → THFL α := fun x _ ↦ THFE.singleton x
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    have h0 := congrFun hxy []
    exact THFE.singleton_injective h0
  have hsub : Set.range emb ⊆ RegularTHFL α := by
    rintro _ ⟨x, rfl⟩
    have hlang : (NTHFA.constSingleton α x).language = emb x :=
      NTHFA.language_constSingleton α x
    rw [← hlang]
    exact (NTHFA.constSingleton α x).language_mem_regularTHFL
  have hrange_count : (Set.range emb).Countable := hcount.mono hsub
  have _ : Countable unitInterval :=
    (Equiv.ofInjective emb hemb_inj).countable_iff.mpr hrange_count.to_subtype
  have hle : Cardinal.mk unitInterval ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hcard : Cardinal.mk unitInterval = Cardinal.continuum :=
    Cardinal.mk_Icc_real (by norm_num : (0 : ℝ) < 1)
  rw [hcard] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle

end Papers.arxiv_2102_09347
