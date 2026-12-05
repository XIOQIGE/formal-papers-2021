module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sravanthi Chede, Anil Shukla, "Extending
   Merge Resolution to a Family of Proof Systems", arXiv:2112.11044,
   https://arxiv.org/abs/2112.11044. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11044.EFregeProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variable-Relabeling Transport and Forward Direction of the Section 5.3 Barrier

This module develops variable-relabeling transport along any bijection `e : V ≃ W` for prenex QBFs,
`MRes-T` refutations, and `eFrege+∀red` refutations, and uses it to prove the forward direction of
the Section 5.3 proof-complexity equivalence: if `eFrege+∀red` polynomially simulates `MRes-T`, then
propositional Extended Frege is polynomially bounded on all unsatisfiable CNFs.

## Main definitions

- `Papers.arxiv_2112_11044.Clause.relabel`, `Papers.arxiv_2112_11044.CNF.relabel`,
  `Papers.arxiv_2112_11044.PCNF.relabel`: transport of clauses, CNFs, and prenex QBFs along a
  bijection `e : V ≃ W`.

## Main results

- `Papers.arxiv_2112_11044.PCNF.relabel_wellFormed`: relabeling preserves `PCNF.WellFormed`.
- `Papers.arxiv_2112_11044.mresTRefutation_relabel`: exact length-preserving transport of
  `MRes-T` refutations.
- `Papers.arxiv_2112_11044.efregeAllRed_refutableInSize_relabel`: exact size-preserving transport
  of `eFrege+∀red` refutations.
- `Papers.arxiv_2112_11044.efrege_polyBounded_of_efregeAllRed_polySimulates_mresT`: polynomial
  simulation of `MRes-T` by `eFrege+∀red` implies polynomial boundedness of propositional `eFrege`.
-/

public section

namespace Papers.arxiv_2112_11044

open Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula

universe u v

/-! ### Part 1: Variable-Relabeling Transport Along `e : V ≃ W` -/

section Relabel

variable {V W : Type*}

/-- Relabel all variables in a clause along `e : V ≃ W`. -/
@[expose] def Clause.relabel (e : V ≃ W) (c : Clause V) : Clause W :=
  c.map fun l ↦ (e l.1, l.2)

/-- Relabel all variables in a CNF along `e : V ≃ W`. -/
@[expose] def CNF.relabel (e : V ≃ W) (φ : CNF V) : CNF W :=
  φ.map (Clause.relabel e)

/-- Relabel all variables in a prenex QBF along `e : V ≃ W`. -/
@[expose] def PCNF.relabel (e : V ≃ W) (Φ : PCNF V) : PCNF W where
  prefixList := Φ.prefixList.map fun p ↦ (e p.1, p.2)
  matrix := CNF.relabel e Φ.matrix

/-- Relabeling preserves `cnfSize`. -/
@[simp] theorem cnfSize_relabel (e : V ≃ W) (φ : CNF V) :
    cnfSize (CNF.relabel e φ) = cnfSize φ :=
  cnfSize_map_map φ _

/-- Round-trip relabeling recovers the original clause. -/
@[simp] theorem Clause.relabel_symm_relabel (e : V ≃ W) (c : Clause V) :
    Clause.relabel e.symm (Clause.relabel e c) = c := by
  simp [Clause.relabel, Function.comp_def]

/-- Round-trip relabeling recovers the original PCNF. -/
@[simp] theorem PCNF.relabel_symm_relabel (e : V ≃ W) (Φ : PCNF V) :
    (Φ.relabel e).relabel e.symm = Φ := by
  cases Φ with
  | mk p m =>
    simp [PCNF.relabel, CNF.relabel, Function.comp_def]

/-- `List.dedup` commutes with mapping an injective function. -/
private theorem list_dedup_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) :
    (l.map f).dedup = l.dedup.map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons]
    by_cases ha : a ∈ l
    · have hfa : f a ∈ l.map f := List.mem_map_of_mem ha
      simp [List.dedup_cons_of_mem ha, List.dedup_cons_of_mem hfa, ih]
    · have hfa : f a ∉ l.map f := fun h ↦ by
        obtain ⟨b, hb, heq⟩ := List.mem_map.1 h
        exact ha (hf heq ▸ hb)
      simp [List.dedup_cons_of_notMem ha, List.dedup_cons_of_notMem hfa, ih]

private theorem relabel_prefixVars (e : V ≃ W) (Φ : PCNF V) :
    (Φ.relabel e).prefixVars = Φ.prefixVars.map e := by
  simp [PCNF.prefixVars_eq_map, PCNF.relabel, List.map_map, Function.comp_def]

private theorem relabel_isExistential_iff (e : V ≃ W) (Φ : PCNF V) (w : W) :
    (Φ.relabel e).isExistential w ↔ Φ.isExistential (e.symm w) := by
  simp only [PCNF.isExistential_iff_mem, PCNF.relabel, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨v, b⟩, hv, hvw, rfl⟩; simpa [← hvw] using hv
  · intro hv; exact ⟨(e.symm w, true), hv, by simp, rfl⟩

private theorem relabel_isUniversal_iff (e : V ≃ W) (Φ : PCNF V) (w : W) :
    (Φ.relabel e).isUniversal w ↔ Φ.isUniversal (e.symm w) := by
  simp only [PCNF.isUniversal_iff_mem, PCNF.relabel, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨v, b⟩, hv, hvw, rfl⟩; simpa [← hvw] using hv
  · intro hv; exact ⟨(e.symm w, false), hv, by simp, rfl⟩

private theorem relabel_varIndex [DecidableEq V] [DecidableEq W] (e : V ≃ W) (Φ : PCNF V) (v : V) :
    (Φ.relabel e).varIndex (e v) = Φ.varIndex v := by
  simp only [PCNF.varIndex_eq_idxOf, relabel_prefixVars]
  have hrec : ∀ (l : List V), (l.map e).idxOf (e v) = l.idxOf v := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases hav : a = v
      · subst hav; simp
      · have hne : e a ≠ e v := fun h ↦ hav (e.injective h)
        simp [List.idxOf_cons_ne _ hav, List.idxOf_cons_ne _ hne, ih]
  exact hrec Φ.prefixVars

private theorem relabel_ltQ_iff [DecidableEq V] [DecidableEq W] (e : V ≃ W) (Φ : PCNF V) (x y : V) :
    (Φ.relabel e).ltQ (e x) (e y) ↔ Φ.ltQ x y := by
  simp [PCNF.ltQ_iff_varIndex, relabel_varIndex]

/-- Relabeling preserves `PCNF.WellFormed`. -/
theorem PCNF.relabel_wellFormed (e : V ≃ W) {Φ : PCNF V} (hΦ : Φ.WellFormed) :
    (Φ.relabel e).WellFormed where
  nodup_prefix := by
    rw [relabel_prefixVars]
    exact hΦ.nodup_prefix.map e.injective
  closed_matrix := by
    intro c hc l hl
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
    rw [relabel_prefixVars]
    exact List.mem_map_of_mem (hΦ.closed_matrix c₀ hc₀ l₀ hl₀)
  nonTaut_matrix := by
    intro c hc w ⟨ht, hf⟩
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    obtain ⟨⟨x₁, b₁⟩, h₁, heq₁⟩ := List.mem_map.1 ht
    obtain ⟨⟨x₂, b₂⟩, h₂, heq₂⟩ := List.mem_map.1 hf
    obtain ⟨hx₁, rfl⟩ := Prod.mk.inj heq₁
    obtain ⟨hx₂, rfl⟩ := Prod.mk.inj heq₂
    have hx : x₁ = x₂ := e.injective (hx₁.trans hx₂.symm)
    subst hx
    exact hΦ.nonTaut_matrix c₀ hc₀ x₁ ⟨h₁, h₂⟩

private theorem clauseNonTaut_relabel (e : V ≃ W) {c : Clause V} (h : ClauseNonTautological c) :
    ClauseNonTautological (Clause.relabel e c) := by
  intro w ⟨ht, hf⟩
  obtain ⟨⟨x₁, b₁⟩, h₁, heq₁⟩ := List.mem_map.1 ht
  obtain ⟨⟨x₂, b₂⟩, h₂, heq₂⟩ := List.mem_map.1 hf
  obtain ⟨hx₁, rfl⟩ := Prod.mk.inj heq₁
  obtain ⟨hx₂, rfl⟩ := Prod.mk.inj heq₂
  have hx : x₁ = x₂ := e.injective (hx₁.trans hx₂.symm)
  subst hx
  exact h x₁ ⟨h₁, h₂⟩

private theorem relabel_existentialSubclause [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (Φ : PCNF V) (c : Clause V) :
    (Φ.relabel e).existentialSubclause (Clause.relabel e c) =
      Clause.relabel e (Φ.existentialSubclause c) := by
  simp only [PCNF.existentialSubclause_eq_filter, Clause.relabel, List.filter_map]
  congr 1
  apply List.filter_congr
  intro l _
  simp [relabel_isExistential_iff]

private theorem relabel_falsifyingLit [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (c : Clause V) (u : V) :
    PCNF.falsifyingLit (Clause.relabel e c) (e u) = PCNF.falsifyingLit c u := by
  have hmem : ∀ b : Bool, (e u, b) ∈ Clause.relabel e c ↔ (u, b) ∈ c := by
    intro b
    simp only [Clause.relabel, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨x, b'⟩, hx, hxu, rfl⟩; exact e.injective hxu ▸ hx
    · intro h; exact ⟨(u, b), h, rfl, rfl⟩
  simp [PCNF.falsifyingLit_eq_ite, hmem]

private theorem relabel_resolvent [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (c₁ c₂ : Clause V) (x : V) :
    (Clause.relabel e c₁).resolvent (Clause.relabel e c₂) (e x) =
      Clause.relabel e (c₁.resolvent c₂ x) := by
  simp only [Clause.resolvent, Clause.relabel, List.map_append, List.filter_map]
  congr 1 <;>
    · congr 1; apply List.filter_congr; rintro ⟨y, b⟩ _
      cases b <;> by_cases hy : y = x <;> simp [hy, e.injective.eq_iff]

/-- Relabel a derivation step along `e : V ≃ W`. -/
private def MResStep.relabel (e : V ≃ W) : MResStep V → MResStep W
  | .axiomStep c => .axiomStep (Clause.relabel e c)
  | .resStep a b x => .resStep a b (e x)

/-- Relabel a `TNode` along `e : V ≃ W`. -/
private def TNode.relabel (e : V ≃ W) : TNode V → TNode W
  | .leaf c => .leaf c
  | .ite x a b => .ite (e x) a b
  | .union a b => .union a b

/-- Relabel a `TGraph` along `e : V ≃ W`. -/
private def TGraph.relabel (e : V ≃ W) (T : TGraph V) : TGraph W where
  nodes := T.nodes.map (TNode.relabel e)
  acyclic := by
    intro i hi
    have hi' : i < T.nodes.length := by simpa using hi
    rw [List.getElem_map]
    have hac := T.acyclic i hi'
    cases hnd : T.nodes[i]'hi' with
    | leaf _ => simp [TNode.relabel]
    | ite x a b => rw [hnd] at hac; simpa [TNode.relabel] using hac
    | union a b => rw [hnd] at hac; simpa [TNode.relabel] using hac
  root := T.root
  root_lt := by simpa using T.root_lt

private theorem TGraph.eval_relabel (e : V ≃ W) (T : TGraph V) (α : W → Bool) :
    (T.relabel e).eval α = T.eval (α ∘ e) := by
  have hNode : ∀ i (hi : i < T.nodes.length),
      (T.relabel e).evalNode i (by simpa [TGraph.relabel] using hi) α =
        T.evalNode i hi (α ∘ e) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      have hget : (T.relabel e).nodes[i]'(by simpa [TGraph.relabel] using hi) =
          TNode.relabel e (T.nodes[i]'hi) := by simp [TGraph.relabel]
      have hac := T.acyclic i hi
      cases hnd : T.nodes[i]'hi with
      | leaf c =>
        rw [TGraph.evalNode_leaf (by rw [hget, hnd]; rfl), TGraph.evalNode_leaf hnd]
      | ite x a b =>
        rw [hnd] at hac
        have ha : a < T.nodes.length := Nat.lt_trans hac.1 hi
        have hb : b < T.nodes.length := Nat.lt_trans hac.2 hi
        rw [TGraph.evalNode_ite (by rw [hget, hnd]; rfl) (by simpa [TGraph.relabel] using ha)
            (by simpa [TGraph.relabel] using hb),
          TGraph.evalNode_ite hnd ha hb, ih a hac.1 ha, ih b hac.2 hb]
        rfl
      | union a b =>
        rw [hnd] at hac
        have ha : a < T.nodes.length := Nat.lt_trans hac.1 hi
        have hb : b < T.nodes.length := Nat.lt_trans hac.2 hi
        rw [TGraph.evalNode_union (by rw [hget, hnd]; rfl) (by simpa [TGraph.relabel] using ha)
            (by simpa [TGraph.relabel] using hb),
          TGraph.evalNode_union hnd ha hb, ih a hac.1 ha, ih b hac.2 hb]
  exact hNode T.root T.root_lt

/-- Relabel an `MRes-T` line along `e : V ≃ W`. -/
private def MResRLine.relabelTGraph (e : V ≃ W) (L : MResRLine V (tGraphRepr V)) :
    MResRLine W (tGraphRepr W) where
  clause := Clause.relabel e L.clause
  strategy := fun w ↦ (L.strategy (e.symm w)).relabel e
  step := MResStep.relabel e L.step

/-- Transport an `MRes-T` refutation along a variable bijection `e : V ≃ W`, preserving exact
length. -/
theorem mresTRefutation_relabel [DecidableEq V] [DecidableEq W] (e : V ≃ W) {Φ : PCNF V}
    {lines : List (MResRLine V (tGraphRepr V))} (hπ : MResTRefutation Φ lines) :
    ∃ lines' : List (MResRLine W (tGraphRepr W)),
      MResTRefutation (Φ.relabel e) lines' ∧ lines'.length = lines.length := by
  let lines' := lines.map (MResRLine.relabelTGraph e)
  have hEvalRel : ∀ (T : (tGraphRepr V).Code) (α : W → Bool),
      (tGraphRepr W).eval (TGraph.relabel e T) α = (tGraphRepr V).eval T (α ∘ e) :=
    fun T α ↦ TGraph.eval_relabel e T α
  refine ⟨lines', ⟨?_, ?_, ?_⟩, by simp [lines']⟩
  · intro i hi
    have hi₀ : i < lines.length := by simpa [lines'] using hi
    have hv := hπ.1 i hi₀
    have hget : lines'[i]'hi = (lines[i]'hi₀).relabelTGraph e := by simp [lines']
    have hnt' : ClauseNonTautological (lines'[i]'hi).clause := by
      rw [hget]; exact clauseNonTaut_relabel e hv.1
    have hex' : ∀ l ∈ (lines'[i]'hi).clause, (Φ.relabel e).isExistential l.1 := by
      rw [hget]
      intro l hl
      obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
      exact (relabel_isExistential_iff e Φ (e l₀.1)).2 (by simpa using hv.2.1 l₀ hl₀)
    rcases hst : (lines[i]'hi₀).step with c | ⟨a, b, x⟩
    · have hst' : (lines'[i]'hi).step = .axiomStep (Clause.relabel e c) := by
        rw [hget]; simp [MResRLine.relabelTGraph, hst, MResStep.relabel]
      rw [mresRLineValid_axiomStep_iff hst] at hv
      rw [mresRLineValid_axiomStep_iff hst']
      refine ⟨hnt', hex', List.mem_map_of_mem hv.2.2.1,
        by rw [hget]; simp only [MResRLine.relabelTGraph]; rw [relabel_existentialSubclause,
          hv.2.2.2.1], fun w hw ↦ ?_⟩
      have hw₀ : Φ.isUniversal (e.symm w) := (relabel_isUniversal_iff e Φ w).1 hw
      funext α
      rw [hget]; simp only [MResRLine.relabelTGraph]; rw [hEvalRel]
      have h1 := congrFun (hv.2.2.2.2 (e.symm w) hw₀) (α ∘ e)
      rw [h1, ← relabel_falsifyingLit e c (e.symm w), e.apply_symm_apply]
    · have hst' : (lines'[i]'hi).step = .resStep a b (e x) := by
        rw [hget]; simp [MResRLine.relabelTGraph, hst, MResStep.relabel]
      rw [mresRLineValid_resStep_iff hst] at hv
      rw [mresRLineValid_resStep_iff hst']
      obtain ⟨ha, hb, hxEx, hxA, hxB, hCeq, hStrat⟩ := hv.2.2
      refine ⟨hnt', hex', ha, hb, (relabel_isExistential_iff e Φ (e x)).2 (by simpa using hxEx),
        by simp only [lines', List.getElem_map, MResRLine.relabelTGraph, Clause.relabel]
           exact List.mem_map.2 ⟨(x, true), hxA, rfl⟩,
        by simp only [lines', List.getElem_map, MResRLine.relabelTGraph, Clause.relabel]
           exact List.mem_map.2 ⟨(x, false), hxB, rfl⟩,
        by simp only [lines', List.getElem_map, MResRLine.relabelTGraph]
           rw [relabel_resolvent, hCeq],
        fun w hw ↦ ?_⟩
      have hw₀ : Φ.isUniversal (e.symm w) := (relabel_isUniversal_iff e Φ w).1 hw
      have hSu := hStrat (e.symm w) hw₀
      have hltIff1 : (Φ.relabel e).ltQ (e x) w ↔ Φ.ltQ x (e.symm w) := by
        simpa using relabel_ltQ_iff e Φ x (e.symm w)
      have hltIff2 : (Φ.relabel e).ltQ w (e x) ↔ Φ.ltQ (e.symm w) x := by
        simpa using relabel_ltQ_iff e Φ (e.symm w) x
      constructor
      · intro hlt
        funext α
        simp only [lines', List.getElem_map, MResRLine.relabelTGraph, Strategy.ite_apply,
          hEvalRel]
        have h1 := congrFun (hSu.1 (hltIff1.1 hlt)) (α ∘ e)
        simpa [Strategy.ite_apply] using h1
      · intro hgt
        obtain ⟨hcons, hunion⟩ := hSu.2 (hltIff2.1 hgt)
        constructor
        · intro α
          simp only [lines', List.getElem_map, MResRLine.relabelTGraph, hEvalRel]
          exact hcons (α ∘ e)
        · funext α
          simp only [lines', List.getElem_map, MResRLine.relabelTGraph, Strategy.union_apply,
            hEvalRel]
          have h1 := congrFun hunion (α ∘ e)
          simpa [Strategy.union_apply] using h1
  · obtain ⟨hne, -⟩ := hπ.2; simp [lines', hne]
  · obtain ⟨hne, hlast⟩ := hπ.2
    rw [List.getLast_eq_getElem]
    simp only [lines', List.length_map, List.getElem_map, MResRLine.relabelTGraph]
    rw [← List.getLast_eq_getElem hne, hlast]; rfl

/-- Atom-relabeling substitution `V ⊕ ℕ → Formula (W ⊕ ℕ)`. -/
private def mapAtom (e : V ≃ W) : V ⊕ ℕ → Formula (W ⊕ ℕ)
  | .inl v => .atom (.inl (e v))
  | .inr k => .atom (.inr k)

private theorem propVars_mapAtom_inl [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (φ : Formula (V ⊕ ℕ)) (w : W) :
    Sum.inl w ∈ propVars (φ.subst (mapAtom e)) ↔ Sum.inl (e.symm w) ∈ propVars φ := by
  induction φ with
  | atom z =>
    cases z with
    | inl v =>
      simp only [subst_atom, mapAtom, propVars_atom, Finset.mem_singleton, Sum.inl.injEq]
      exact ⟨fun h ↦ by rw [h, e.symm_apply_apply], fun h ↦ by rw [← h, e.apply_symm_apply]⟩
    | inr k => simp [mapAtom]
  | falsum => simp
  | and a b iha ihb => simp [iha, ihb]
  | or a b iha ihb => simp [iha, ihb]
  | imp a b iha ihb => simp [iha, ihb]

private theorem propVars_mapAtom_inr [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (φ : Formula (V ⊕ ℕ)) (k : ℕ) :
    Sum.inr k ∈ propVars (φ.subst (mapAtom e)) ↔ Sum.inr k ∈ propVars φ := by
  induction φ with
  | atom z => cases z <;> simp [mapAtom]
  | falsum => simp
  | and a b iha ihb => simp [iha, ihb]
  | or a b iha ihb => simp [iha, ihb]
  | imp a b iha ihb => simp [iha, ihb]

private theorem liftClauseFormula_relabel [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (c : Clause V) :
    (liftClauseFormula c).subst (mapAtom e) = liftClauseFormula (Clause.relabel e c) := by
  have hinj : Function.Injective (fun l : Literal V ↦ (e l.1, l.2)) := by
    rintro ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ h
    obtain ⟨hv, rfl⟩ := Prod.mk.inj h
    exact congrArg (·, b₁) (e.injective hv)
  simp only [liftClauseFormula_eq_subst, Clause.toFormula, Clause.relabel,
    list_dedup_map_of_injective hinj, subst_imps, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨v, b⟩ _
  cases b <;> rfl

private theorem substVar_mapAtom [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (u : V) (b : Bool) (φ : Formula (V ⊕ ℕ)) :
    (substVar (Sum.inl u) (if b then ⊤ else ⊥) φ).subst (mapAtom e) =
      substVar (Sum.inl (e u)) (if b then ⊤ else ⊥) (φ.subst (mapAtom e)) := by
  induction φ with
  | atom z =>
    cases z with
    | inl v =>
      by_cases hvu : v = u
      · subst hvu; cases b <;> simp [mapAtom] <;> rfl
      · have hne : e v ≠ e u := fun h ↦ hvu (e.injective h)
        simp [mapAtom, hvu, hne]
    | inr k => simp [mapAtom]
  | falsum => rfl
  | and a c iha ihc =>
    simp only [substVar_and, subst_and] at iha ihc ⊢; exact congrArg₂ _ iha ihc
  | or a c iha ihc =>
    simp only [substVar_or, subst_or] at iha ihc ⊢; exact congrArg₂ _ iha ihc
  | imp a c iha ihc =>
    simp only [substVar_imp, subst_imp] at iha ihc ⊢; exact congrArg₂ _ iha ihc

/-- Transport an `EFregeAllRed` refutation along a variable bijection `e : V ≃ W`, preserving
exact refutation size. -/
theorem efregeAllRed_refutableInSize_relabel [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) {Φ : PCNF V} {s : ℕ}
    (h : EFregeAllRed.RefutableInSize Φ s) :
    EFregeAllRed.RefutableInSize (Φ.relabel e) s := by
  obtain ⟨exts, L, hValid, hProof, hBot, hSize⟩ := h
  let relExt : EFregeAllRed.QExtDef V → EFregeAllRed.QExtDef W :=
    fun d ↦ ⟨d.idx, d.level, d.rhs.subst (mapAtom e)⟩
  let exts' := exts.map relExt
  have hValidRec : ∀ {ds : List (EFregeAllRed.QExtDef V)},
      EFregeAllRed.ValidQExts Φ ds → EFregeAllRed.ValidQExts (Φ.relabel e) (ds.map relExt) := by
    intro ds hds
    induction hds with
    | nil => exact .nil
    | @cons d ds _ hlev hfresh hOrig hExt ih =>
      refine .cons ih (by simpa [PCNF.relabel] using hlev) ?_ ?_ ?_
      · intro d' hd'
        obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hd'
        exact hfresh d₀ hd₀
      · intro w hw
        obtain ⟨hvMem, hvLt⟩ := hOrig (e.symm w) ((propVars_mapAtom_inl e d.rhs w).1 hw)
        refine ⟨by rw [relabel_prefixVars]; exact List.mem_map.2 ⟨e.symm w, hvMem, by simp⟩, ?_⟩
        have hidx := relabel_varIndex e Φ (e.symm w)
        rw [e.apply_symm_apply] at hidx
        simpa [relExt, hidx] using hvLt
      · intro k hk
        obtain ⟨d', hd', rfl, hle⟩ := hExt k ((propVars_mapAtom_inr e d.rhs k).1 hk)
        exact ⟨relExt d', List.mem_map_of_mem hd', rfl, hle⟩
  have hValid' : EFregeAllRed.ValidQExts (Φ.relabel e) exts' := hValidRec hValid
  have hProofRec : ∀ {M : List (Formula (V ⊕ ℕ))},
      EFregeAllRed.IsProof Φ exts M →
      EFregeAllRed.IsProof (Φ.relabel e) exts' (M.map (·.subst (mapAtom e))) := by
    intro M hM
    induction hM with
    | nil => exact .nil
    | mat _ hc ih =>
      rw [List.map_cons, liftClauseFormula_relabel]
      exact ih.mat (List.mem_map_of_mem hc)
    | @ext _ d _ hd ih =>
      rw [List.map_cons]
      have hEq : (d.formula.subst (mapAtom e)) = (relExt d).formula := rfl
      rw [hEq]
      exact ih.ext (List.mem_map_of_mem hd)
    | ax _ hax ih =>
      rw [List.map_cons]
      exact ih.ax (isAxiom_subst hax (mapAtom e))
    | mp _ h1 h2 ih =>
      rw [List.map_cons]
      exact ih.mp (List.mem_map_of_mem h1) (List.mem_map.2 ⟨_, h2, rfl⟩)
    | @allRed L₀ ψ u b _ hψ hside ih =>
      rw [List.map_cons, substVar_mapAtom]
      refine ih.allRed b (List.mem_map_of_mem hψ) ⟨?_, ?_, ?_⟩
      · exact (relabel_isUniversal_iff e Φ (e u)).2 (by simpa using hside.1)
      · intro w hw
        obtain ⟨hvMem, hvLe⟩ := hside.2.1 (e.symm w) ((propVars_mapAtom_inl e ψ w).1 hw)
        refine ⟨by rw [relabel_prefixVars]; exact List.mem_map.2 ⟨e.symm w, hvMem, by simp⟩, ?_⟩
        have h1 := relabel_varIndex e Φ (e.symm w)
        rw [e.apply_symm_apply] at h1
        have h2 := relabel_varIndex e Φ u
        rw [h1, h2]
        exact hvLe
      · intro k hk
        obtain ⟨d, hd, rfl, hle⟩ := hside.2.2 k ((propVars_mapAtom_inr e ψ k).1 hk)
        exact ⟨relExt d, List.mem_map_of_mem hd, rfl, by simpa [relabel_varIndex] using hle⟩
  refine ⟨exts', L.map (·.subst (mapAtom e)), hValid', hProofRec hProof, ?_,
    by simpa [exts'] using hSize⟩
  exact List.mem_map.2 ⟨⊥, hBot, rfl⟩

end Relabel

/-! ### Part 2: Forward Direction (`MRes-T` Simulation Implies `eFrege` Poly-Bounded) -/

section ForwardDirection

/-- **Forward Direction of Section 5.3 Equivalence**: If `eFrege+∀red` polynomially simulates
`MRes-T`, then propositional Extended Frege is polynomially bounded on all unsatisfiable CNFs. -/
theorem efrege_polyBounded_of_efregeAllRed_polySimulates_mresT
    (hSim : EFregeAllRedPolySimulatesMResT) :
    PropositionalEFregePolyBounded := by
  obtain ⟨c, k, hSim⟩ := hSim
  refine ⟨2 * c * 13 ^ k + 6300, max k 3, fun n ψ hunsat ↦ ?_⟩
  let ψ' := cleanCNF n ψ
  have hnt : ∀ cl ∈ ψ', ClauseNonTautological cl := fun _ h ↦ cleanCNF_nonTaut h
  have hnd : ∀ cl ∈ ψ', cl.Nodup := fun _ h ↦ cleanCNF_nodup h
  have hunsat' : ¬ ψ'.Satisfiable := fun h ↦ hunsat ((cleanCNF_satisfiable_iff ψ).1 h)
  have hsz' : cnfSize ψ' ≤ cnfSize ψ := cnfSize_cleanCNF_le ψ
  have hlen' : ψ'.length ≤ cnfSize ψ := by
    have h1 := length_lt_cnfSize ψ'
    omega
  obtain ⟨hRef, hLinesLen⟩ := barrierQBF_mresT_refutation hnt hnd hunsat'
  let e := barrierVarEquiv n ψ'.length
  obtain ⟨lines', hRef', hLenEq⟩ := mresTRefutation_relabel e hRef
  have hWF' : ((barrierQBF n ψ').relabel e).WellFormed :=
    PCNF.relabel_wellFormed e (barrierQBF_wellFormed hnt)
  have hEFQ' := hSim (n + ψ'.length + 2) ((barrierQBF n ψ').relabel e) hWF' lines' hRef'
  have hEFQ : EFregeAllRed.RefutableInSize (barrierQBF n ψ')
      (c * ((n + ψ'.length + 2) + cnfSize ((barrierQBF n ψ').relabel e).matrix +
        lines'.length) ^ k) := by
    have hback := efregeAllRed_refutableInSize_relabel e.symm hEFQ'
    simpa only [PCNF.relabel_symm_relabel] using hback
  have hEFψ' := efregeAllRed_barrierQBF_to_efrege hEFQ
  have hEFψ : EFrege.RefutableInSize ψ
      (2 * (c * ((n + ψ'.length + 2) + cnfSize ((barrierQBF n ψ').relabel e).matrix +
        lines'.length) ^ k) + 700 * (2 * n + 3) ^ 2 * cnfSize ψ') := by
    obtain ⟨exts, L, hV, hP, hB, hSz⟩ := hEFψ'
    have hSub : ψ'.map liftClauseFormula ++ exts.map EFrege.ExtDef.formula ⊆
        ψ.map liftClauseFormula ++ exts.map EFrege.ExtDef.formula := by
      intro φ hφ
      rcases List.mem_append.1 hφ with h1 | h2
      · obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 h1
        exact List.mem_append_left _ (mem_cleanCNF_toFormula_mem hcl)
      · exact List.mem_append_right _ h2
    exact ⟨exts, L, hV, hP.mono hSub, hB, hSz⟩
  set M := n + cnfSize ψ
  have hCnfPos : 1 ≤ cnfSize ψ := cnfSize_pos ψ
  have hMPos : 1 ≤ M := by omega
  have hArgLe : (n + ψ'.length + 2) + cnfSize ((barrierQBF n ψ').relabel e).matrix +
      lines'.length ≤ 13 * M := by
    have hMat : cnfSize ((barrierQBF n ψ').relabel e).matrix ≤ 7 * cnfSize ψ' := by
      change cnfSize (CNF.relabel e (barrierQBF n ψ').matrix) ≤ 7 * cnfSize ψ'
      rw [cnfSize_relabel]
      exact cnfSize_barrierQBF_le
    omega
  have hPow1 : ((n + ψ'.length + 2) + cnfSize ((barrierQBF n ψ').relabel e).matrix +
      lines'.length) ^ k ≤ 13 ^ k * M ^ (max k 3) := by
    calc ((n + ψ'.length + 2) + cnfSize ((barrierQBF n ψ').relabel e).matrix +
            lines'.length) ^ k
        ≤ (13 * M) ^ k := Nat.pow_le_pow_left hArgLe k
      _ = 13 ^ k * M ^ k := Nat.mul_pow 13 M k
      _ ≤ 13 ^ k * M ^ (max k 3) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hMPos (le_max_left k 3))
  have hTerm2 : 700 * (2 * n + 3) ^ 2 * cnfSize ψ' ≤ 6300 * M ^ (max k 3) := by
    have h2n3 : 2 * n + 3 ≤ 3 * M := by omega
    have hsq : (2 * n + 3) ^ 2 ≤ 9 * M ^ 2 := by
      calc (2 * n + 3) ^ 2 ≤ (3 * M) ^ 2 := Nat.pow_le_pow_left h2n3 2
        _ = 9 * M ^ 2 := by ring
    have hcub : 700 * (2 * n + 3) ^ 2 * cnfSize ψ' ≤ 6300 * M ^ 3 := by
      calc 700 * (2 * n + 3) ^ 2 * cnfSize ψ'
          ≤ 700 * (9 * M ^ 2) * M :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 700 hsq) (by omega)
        _ = 6300 * M ^ 3 := by ring
    exact hcub.trans (Nat.mul_le_mul_left 6300 (Nat.pow_le_pow_right hMPos (le_max_right k 3)))
  refine hEFψ.mono ?_
  calc 2 * (c * ((n + ψ'.length + 2) + cnfSize ((barrierQBF n ψ').relabel e).matrix +
          lines'.length) ^ k) + 700 * (2 * n + 3) ^ 2 * cnfSize ψ'
      ≤ 2 * (c * (13 ^ k * M ^ (max k 3))) + 6300 * M ^ (max k 3) :=
        Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left c hPow1)) hTerm2
    _ = (2 * c * 13 ^ k + 6300) * M ^ (max k 3) := by ring

end ForwardDirection

end Papers.arxiv_2112_11044
