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

public import Papers.arxiv_2112_11044.Defs
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.List.Basic

/-!
# Soundness of `MRes-R`, Merge Maps, and Simulation of `MRes`

This module formalizes Section 4.1 and the simulation part of Section 4.2 of `arXiv:2112.11044`
(`samplepaper.tex:468-620`):

- Soundness of every proof system in `MRes-R` (`lemma_sound`, ), including
  the per-line inductive partial-countermodel invariant (`mresR_line_sound`).
- Deterministic branching-program Merge Maps (`MergeMap`), graph isomorphism (`MergeMap.Iso`),
  and Remark 1 (`remark_same_function`, ).
- Original Merge Resolution (`MResProof`, `MResRefutation`).
- Simulation of `MRes` by `MRes-M` (`theorem_3`, ) and translation from
  `MRes-M` to arbitrary complete representations `R` (`claim_4`, ).
- Concrete verified Examples 1 and 2 (`eg_completeness`, `eg_motivation`), demonstrating
  non-vacuity and a consistent resolution step allowed in `MRes-R` but forbidden in `MRes`.

## Main definitions

- `Papers.arxiv_2112_11044.MergeMap`: deterministic branching DAG representation of strategies.
- `Papers.arxiv_2112_11044.MergeMap.Iso`: graph isomorphism between merge maps.
- `Papers.arxiv_2112_11044.mergeMapRepr`: complete `StrategyRepr` backed by `MergeMap`.
- `Papers.arxiv_2112_11044.MResProof`, `Papers.arxiv_2112_11044.MResRefutation`: original
  Merge Resolution derivations and refutations.

## Main results

- `Papers.arxiv_2112_11044.lemma_sound`: soundness and strategy extraction for `MRes-R`.
- `Papers.arxiv_2112_11044.remark_same_function`: isomorphic merge maps compute the same
  function.
- `Papers.arxiv_2112_11044.theorem_3`: line-preserving simulation of `MRes` by `MRes-M`.
- `Papers.arxiv_2112_11044.claim_4`: transformation of `MRes-M` proofs into any `MRes-R`.
- `Papers.arxiv_2112_11044.eg_motivation`, `Papers.arxiv_2112_11044.eg_completeness`:
  verified concrete examples from Section 4.2.
-/

public section

namespace Papers.arxiv_2112_11044

open Cslib.Logic.PL

universe u v

/-! ### Section 4.1: Soundness of `MRes-R` -/

section Soundness

variable {V : Type v} [DecidableEq V] {R : StrategyRepr.{u, v} V}

/-- Inductive soundness invariant (`samplepaper.tex:487-503`): at every line `i` of a valid
`MRes-R` derivation, any complete assignment `β` matching an existential assignment `α` that
falsifies `C_i` and agreeing with `H^u_i(α)` on defined universal variables falsifies some
clause of `Φ.matrix`. -/
theorem mresR_line_sound {Φ : PCNF V} (hΦ : Φ.WellFormed) {lines : List (MResRLine V R)}
    (hπ : MResRProof Φ R lines) :
    ∀ i (hi : i < lines.length) (α β : V → Bool),
      (lines[i]'hi).clause.eval α = false →
      (∀ x, Φ.isExistential x → β x = α x) →
      (∀ u, Φ.isUniversal u → ∀ b, R.eval ((lines[i]'hi).strategy u) α = some b → β u = b) →
      Φ.matrix.eval β = false := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi α β hCα hβEx hβUn
    have hval := hπ i hi
    rcases hstep : (lines[i]'hi).step with c | ⟨a, b, x⟩
    · rw [mresRLineValid_axiomStep_iff hstep] at hval
      obtain ⟨hcMem, hCeq, hStrat⟩ := hval.2.2
      have hsub : (Φ.existentialSubclause c).eval β = false := by
        rw [Bool.eq_false_iff]
        intro hev
        obtain ⟨⟨w, pol⟩, hmem, hvalβ⟩ := (Clause.eval_eq_true_iff _ _).1 hev
        have hwEx : Φ.isExistential w := (PCNF.mem_existentialSubclause_iff.1 hmem).2
        have hvalα : α w = pol := (hβEx w hwEx).symm.trans hvalβ
        have : (lines[i]'hi).clause.eval α = true :=
          (Clause.eval_eq_true_iff _ _).2 ⟨(w, pol), hCeq ▸ hmem, hvalα⟩
        rw [hCα] at this
        cases this
      have hcFalse : c.eval β = false :=
        PCNF.eval_clause_false_of_falsifyingLit hΦ hcMem hsub fun u hu val hlit ↦ by
          apply hβUn u hu val
          rw [hStrat u hu]
          exact hlit
      rw [Bool.eq_false_iff]
      intro hmat
      have := (CNF.eval_eq_true_iff β Φ.matrix).1 hmat c hcMem
      rw [hcFalse] at this
      cases this
    · rw [mresRLineValid_resStep_iff hstep] at hval
      obtain ⟨ha, hb, hxEx, hxA, hxB, hCeq, hStrat⟩ := hval.2.2
      cases hαx : α x with
      | false =>
        have hCaFalse : (lines[a]'(Nat.lt_trans ha hi)).clause.eval α = false := by
          rw [Bool.eq_false_iff]
          intro hev
          obtain ⟨l, hlA, hval⟩ := (Clause.eval_eq_true_iff _ _).1 hev
          have hne : l ≠ (x, true) := by
            rintro rfl
            simp [hαx] at hval
          have hlRes : l ∈ (lines[i]'hi).clause :=
            hCeq ▸ Clause.mem_resolvent.2 (Or.inl ⟨hlA, hne⟩)
          have : (lines[i]'hi).clause.eval α = true :=
            (Clause.eval_eq_true_iff _ _).2 ⟨l, hlRes, hval⟩
          rw [hCα] at this
          cases this
        refine ih a ha (Nat.lt_trans ha hi) α β hCaFalse hβEx fun u hu val haval ↦ ?_
        apply hβUn u hu val
        rcases hΦ.ltQ_or_gtQ_of_ex_univ hxEx hu with hlt | hgt
        · rw [(hStrat u hu).1 hlt, Strategy.ite_apply, hαx]
          simpa using haval
        · rw [((hStrat u hu).2 hgt).2, Strategy.union_apply]
          exact optUnion_eq_some_of_left haval
      | true =>
        have hCbFalse : (lines[b]'(Nat.lt_trans hb hi)).clause.eval α = false := by
          rw [Bool.eq_false_iff]
          intro hev
          obtain ⟨l, hlB, hval⟩ := (Clause.eval_eq_true_iff _ _).1 hev
          have hne : l ≠ (x, false) := by
            rintro rfl
            simp [hαx] at hval
          have hlRes : l ∈ (lines[i]'hi).clause :=
            hCeq ▸ Clause.mem_resolvent.2 (Or.inr ⟨hlB, hne⟩)
          have : (lines[i]'hi).clause.eval α = true :=
            (Clause.eval_eq_true_iff _ _).2 ⟨l, hlRes, hval⟩
          rw [hCα] at this
          cases this
        refine ih b hb (Nat.lt_trans hb hi) α β hCbFalse hβEx fun u hu val hbval ↦ ?_
        apply hβUn u hu val
        rcases hΦ.ltQ_or_gtQ_of_ex_univ hxEx hu with hlt | hgt
        · rw [(hStrat u hu).1 hlt, Strategy.ite_apply, hαx]
          simpa using hbval
        · obtain ⟨hcons, hunion⟩ := (hStrat u hu).2 hgt
          rw [hunion, Strategy.union_apply]
          exact optUnion_eq_some_of_right (hcons α) hbval

/-- **Lemma 1 (`samplepaper.tex:472-476`)**: For any proof system in
`MRes-R` and any valid refutation `π` of a well-formed QBF `Φ`, the universal strategy family at
the conclusion line forms a countermodel for `Φ`. -/
theorem lemma_sound {Φ : PCNF V} (hΦ : Φ.WellFormed) {lines : List (MResRLine V R)}
    (hπ : MResRRefutation Φ R lines) :
    ∃ (hne : lines ≠ []),
      Φ.IsCountermodel (fun u ↦ R.eval ((lines.getLast hne).strategy u)) := by
  obtain ⟨hproof, hne, hlast⟩ := hπ
  refine ⟨hne, ?_, ?_⟩
  · intro u hu
    have hlt : lines.length - 1 < lines.length := Nat.sub_lt (List.length_pos_of_ne_nil hne)
      Nat.one_pos
    have hget : lines[lines.length - 1]'hlt = lines.getLast hne :=
      (List.getLast_eq_getElem hne).symm
    simpa [hget] using hproof.dependsOnlyOn hΦ (lines.length - 1) hlt u hu
  · intro α β hex huniv
    have hlt : lines.length - 1 < lines.length := Nat.sub_lt (List.length_pos_of_ne_nil hne)
      Nat.one_pos
    have hget : lines[lines.length - 1]'hlt = lines.getLast hne :=
      (List.getLast_eq_getElem hne).symm
    refine mresR_line_sound hΦ hproof (lines.length - 1) hlt α β ?_ hex ?_
    · rw [hget, hlast]; rfl
    · intro u hu val hval
      rw [hget] at hval
      exact huniv u hu val hval

/-- Soundness corollary: any well-formed QBF admitting an `MRes-R` refutation is false. -/
theorem mresR_sound {Φ : PCNF V} (hΦ : Φ.WellFormed) {lines : List (MResRLine V R)}
    (hπ : MResRRefutation Φ R lines) : Φ.IsFalse := by
  obtain ⟨_, hcm⟩ := lemma_sound hΦ hπ
  exact hcm.isFalse hΦ

end Soundness

/-! ### Merge Maps, Graph Isomorphism, and Original `MRes` -/

/-- A node of a deterministic branching DAG (merge map): either a constant leaf in `{0, 1, *}`
or an internal decision node branching on an existential variable `var`. -/
inductive MergeMapNode (V : Type v) where
  /-- Leaf node outputting `none` (`*`), `some false` (`0`), or `some true` (`1`). -/
  | leaf (val : Option Bool)
  /-- Branching node: goes to `lo` when `var = false` (`¬x`) and `hi` when `var = true` (`x`). -/
  | branch (var : V) (lo hi : ℕ)
  deriving DecidableEq

/-- A **Merge Map** (`samplepaper.tex:277-290`): a finite acyclic deterministic branching program
with leaves in `{0, 1, *}` and internal nodes branching on variables in `V`. -/
@[ext]
structure MergeMap (V : Type v) where
  /-- Topologically ordered array of DAG nodes (children have strictly smaller indices). -/
  nodes : List (MergeMapNode V)
  /-- Acyclicity: every branch child index is strictly smaller than its parent index. -/
  acyclic : ∀ i (hi : i < nodes.length), match nodes[i]'hi with
    | .leaf _ => True
    | .branch _ lo hi' => lo < i ∧ hi' < i
  /-- Root node index. -/
  root : ℕ
  /-- Root index lies in bounds. -/
  root_lt : root < nodes.length

namespace MergeMap

variable {V : Type v}

/-- Evaluate node `i` of a merge map `M` under complete assignment `α`. -/
def evalNode (M : MergeMap V) (i : ℕ) (hi : i < M.nodes.length) (α : V → Bool) : Option Bool :=
  match h : M.nodes[i]'hi with
  | .leaf c => c
  | .branch x lo hi' =>
    have hbounds : lo < i ∧ hi' < i := by
      have hac := M.acyclic i hi
      rw [h] at hac
      exact hac
    if α x then
      evalNode M hi' (Nat.lt_trans hbounds.2 hi) α
    else
      evalNode M lo (Nat.lt_trans hbounds.1 hi) α
termination_by i

/-- Evaluate a merge map `M` at its root under complete assignment `α`. -/
@[expose] def eval (M : MergeMap V) (α : V → Bool) : Option Bool :=
  M.evalNode M.root M.root_lt α

/-- Evaluating a leaf node returns its label. -/
theorem evalNode_leaf {M : MergeMap V} {i : ℕ} {hi : i < M.nodes.length} {c : Option Bool}
    (h : M.nodes[i]'hi = .leaf c) (α : V → Bool) : M.evalNode i hi α = c := by
  rw [evalNode]
  split
  · rename_i c' h'; rw [h] at h'; cases h'; rfl
  · rename_i _ _ _ h'; rw [h] at h'; cases h'

/-- Evaluating a branch node dispatches on `α x`. -/
theorem evalNode_branch {M : MergeMap V} {i : ℕ} {hi : i < M.nodes.length} {x : V} {lo hi' : ℕ}
    (h : M.nodes[i]'hi = .branch x lo hi') (hlo : lo < M.nodes.length)
    (hhi : hi' < M.nodes.length) (α : V → Bool) :
    M.evalNode i hi α = if α x then M.evalNode hi' hhi α else M.evalNode lo hlo α := by
  rw [evalNode]
  split
  · rename_i _ h'; rw [h] at h'; cases h'
  · rename_i x₂ lo₂ hi₂ h'; rw [h] at h'; cases h'; rfl

/-- Constant leaf merge map outputting `c`. -/
@[expose] def leaf (c : Option Bool) : MergeMap V where
  nodes := [.leaf c]
  acyclic := fun i hi ↦ by
    have : i = 0 := by simpa using hi
    subst this; trivial
  root := 0
  root_lt := Nat.zero_lt_one

/-- Evaluating a constant leaf merge map returns its label. -/
@[simp] theorem eval_leaf (c : Option Bool) (α : V → Bool) :
    (MergeMap.leaf c).eval α = c :=
  evalNode_leaf rfl α

/-- A merge map is trivial (`*`) when its root is the `*` leaf node. -/
@[expose] def IsTrivial (M : MergeMap V) : Prop :=
  M.nodes[M.root]'M.root_lt = .leaf none

/-- The `*` leaf merge map is trivial. -/
theorem isTrivial_leaf_none : (MergeMap.leaf (V := V) none).IsTrivial := rfl

/-- Characterization of `MergeMap.IsTrivial`. -/
theorem isTrivial_iff_root_eq {M : MergeMap V} :
    M.IsTrivial ↔ M.nodes[M.root]'M.root_lt = .leaf none := Iff.rfl

/-- A trivial merge map evaluates to `none` (`*`) on every assignment. -/
theorem eval_of_isTrivial {M : MergeMap V} (h : M.IsTrivial) (α : V → Bool) :
    M.eval α = none :=
  evalNode_leaf h α

/-- **Graph isomorphism** between merge maps (`samplepaper.tex:283`): a bijection between node
indices preserving the root, leaf labels, branch variables, and `lo`/`hi` children. -/
structure Iso (M₁ M₂ : MergeMap V) where
  /-- Bijection between the node sets of `M₁` and `M₂`. -/
  equiv : Fin M₁.nodes.length ≃ Fin M₂.nodes.length
  /-- Preserves the root node. -/
  map_root : equiv ⟨M₁.root, M₁.root_lt⟩ = ⟨M₂.root, M₂.root_lt⟩
  /-- Preserves leaf nodes and their labels. -/
  map_leaf : ∀ (i : Fin M₁.nodes.length) (c : Option Bool),
    M₁.nodes[i.1]'i.2 = .leaf c → M₂.nodes[(equiv i).1]'(equiv i).2 = .leaf c
  /-- Preserves branch nodes, branching variables, and children. -/
  map_branch : ∀ (i : Fin M₁.nodes.length) (x : V) (lo hi' : ℕ),
    M₁.nodes[i.1]'i.2 = .branch x lo hi' →
    ∃ (hlo : lo < M₁.nodes.length) (hhi : hi' < M₁.nodes.length),
      M₂.nodes[(equiv i).1]'(equiv i).2 =
        .branch x (equiv ⟨lo, hlo⟩).1 (equiv ⟨hi', hhi⟩).1

/-- Reflexivity of merge-map isomorphism. -/
def Iso.refl (M : MergeMap V) : Iso M M where
  equiv := Equiv.refl _
  map_root := rfl
  map_leaf := fun _ _ h ↦ h
  map_branch := fun i _ _ _ h ↦ by
    have hac := M.acyclic i.1 i.2
    rw [h] at hac
    exact ⟨Nat.lt_trans hac.1 i.2, Nat.lt_trans hac.2 i.2, h⟩

/-- Helper for Remark 1: isomorphic nodes compute the same value. -/
private theorem evalNode_eq_of_iso {M₁ M₂ : MergeMap V} (iso : Iso M₁ M₂) (α : V → Bool) :
    ∀ i (hi : i < M₁.nodes.length),
      M₁.evalNode i hi α = M₂.evalNode (iso.equiv ⟨i, hi⟩).1 (iso.equiv ⟨i, hi⟩).2 α := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    cases h₁ : M₁.nodes[i]'hi with
    | leaf c =>
      rw [evalNode_leaf h₁, evalNode_leaf (iso.map_leaf ⟨i, hi⟩ c h₁)]
    | branch x lo hi' =>
      obtain ⟨hlo, hhi, h₂⟩ := iso.map_branch ⟨i, hi⟩ x lo hi' h₁
      have hac := M₁.acyclic i hi
      rw [h₁] at hac
      rw [evalNode_branch h₁ hlo hhi,
        evalNode_branch h₂ (iso.equiv ⟨lo, hlo⟩).2 (iso.equiv ⟨hi', hhi⟩).2,
        ih lo hac.1 hlo, ih hi' hac.2 hhi]

/-- **Remark 1 (`samplepaper.tex:513-516`)**: Any two isomorphic
merge maps compute the same strategy function. -/
theorem remark_same_function {M₁ M₂ : MergeMap V} (iso : Iso M₁ M₂) :
    M₁.eval = M₂.eval := by
  funext α
  have h := evalNode_eq_of_iso iso α M₁.root M₁.root_lt
  simpa [eval, iso.map_root] using h

/-- Shift branch child indices of a `MergeMapNode` by an offset `k`. -/
private def shiftNode (k : ℕ) : MergeMapNode V → MergeMapNode V
  | .leaf c => .leaf c
  | .branch x lo hi' => .branch x (k + lo) (k + hi')

/-- Branching merge map `branchOn x M_lo M_hi` computing `Strategy.ite x M_hi.eval M_lo.eval`
(i.e. `M_hi ⋈_x M_lo`). -/
def branchOn (x : V) (M₁ M₂ : MergeMap V) : MergeMap V where
  nodes := M₁.nodes ++ M₂.nodes.map (shiftNode M₁.nodes.length) ++
    [MergeMapNode.branch x M₁.root (M₁.nodes.length + M₂.root)]
  acyclic := by
    intro i hi
    set n₁ := M₁.nodes.length
    set n₂ := M₂.nodes.length
    have hlen : (M₁.nodes ++ M₂.nodes.map (shiftNode n₁) ++
        [MergeMapNode.branch x M₁.root (n₁ + M₂.root)]).length = n₁ + n₂ + 1 := by
      simp only [List.length_append, List.length_map, List.length_singleton, n₁, n₂]
    by_cases h1 : i < n₁
    · have hget : (M₁.nodes ++ M₂.nodes.map (shiftNode n₁) ++
          [MergeMapNode.branch x M₁.root (n₁ + M₂.root)])[i]'hi = M₁.nodes[i]'h1 := by
        rw [List.getElem_append_left (by simp [n₁]; omega), List.getElem_append_left h1]
      rw [hget]
      exact M₁.acyclic i h1
    · by_cases h2 : i < n₁ + n₂
      · have hj : i - n₁ < n₂ := by omega
        have hget : (M₁.nodes ++ M₂.nodes.map (shiftNode n₁) ++
            [MergeMapNode.branch x M₁.root (n₁ + M₂.root)])[i]'hi =
            shiftNode n₁ (M₂.nodes[i - n₁]'hj) := by
          rw [List.getElem_append_left (by simp [n₁]; omega),
            List.getElem_append_right (by omega)]
          simp [n₁]
        rw [hget]
        have hac := M₂.acyclic (i - n₁) hj
        cases hnd : M₂.nodes[i - n₁]'hj with
        | leaf _ => simp [shiftNode]
        | branch y lo hi' =>
          rw [hnd] at hac
          simp only [shiftNode]
          omega
      · have hiEq : i = n₁ + n₂ := by omega
        have hget : (M₁.nodes ++ M₂.nodes.map (shiftNode n₁) ++
            [MergeMapNode.branch x M₁.root (n₁ + M₂.root)])[i]'hi =
            MergeMapNode.branch x M₁.root (n₁ + M₂.root) := by
          rw [List.getElem_append_right (by simp [n₁]; omega)]
          simp [n₁, n₂, hiEq]
        rw [hget]
        have hr1 := M₁.root_lt
        have hr2 := M₂.root_lt
        omega
  root := M₁.nodes.length + M₂.nodes.length
  root_lt := by simp

/-- Evaluating a prefix node of `branchOn` matches `M₁.evalNode`. -/
private theorem evalNode_branchOn_left (x : V) (M₁ M₂ : MergeMap V) (α : V → Bool) :
    ∀ i (hi : i < M₁.nodes.length),
      (branchOn x M₁ M₂).evalNode i (by simp [branchOn]; omega) α = M₁.evalNode i hi α := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hget : (branchOn x M₁ M₂).nodes[i]'(by simp [branchOn]; omega) = M₁.nodes[i]'hi := by
      simp only [branchOn]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi]
    cases h1 : M₁.nodes[i]'hi with
    | leaf c =>
      rw [evalNode_leaf (hget.trans h1), evalNode_leaf h1]
    | branch y lo hi' =>
      have hac := M₁.acyclic i hi
      rw [h1] at hac
      have hlo : lo < M₁.nodes.length := Nat.lt_trans hac.1 hi
      have hhi : hi' < M₁.nodes.length := Nat.lt_trans hac.2 hi
      rw [evalNode_branch (hget.trans h1) (by simp [branchOn]; omega) (by simp [branchOn]; omega),
        evalNode_branch h1 hlo hhi, ih lo hac.1 hlo, ih hi' hac.2 hhi]

/-- Evaluating a shifted second-component node of `branchOn` matches `M₂.evalNode`. -/
private theorem evalNode_branchOn_right (x : V) (M₁ M₂ : MergeMap V) (α : V → Bool) :
    ∀ j (hj : j < M₂.nodes.length),
      (branchOn x M₁ M₂).evalNode (M₁.nodes.length + j) (by simp [branchOn]; omega) α =
        M₂.evalNode j hj α := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    have hget : (branchOn x M₁ M₂).nodes[M₁.nodes.length + j]'(by simp [branchOn]; omega) =
        shiftNode M₁.nodes.length (M₂.nodes[j]'hj) := by
      simp only [branchOn]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      simp
    cases h2 : M₂.nodes[j]'hj with
    | leaf c =>
      rw [evalNode_leaf (by rw [hget, h2]; rfl), evalNode_leaf h2]
    | branch y lo hi' =>
      have hac := M₂.acyclic j hj
      rw [h2] at hac
      have hlo : lo < M₂.nodes.length := Nat.lt_trans hac.1 hj
      have hhi : hi' < M₂.nodes.length := Nat.lt_trans hac.2 hj
      rw [evalNode_branch (by rw [hget, h2]; rfl) (by simp [branchOn]; omega)
          (by simp [branchOn]; omega),
        evalNode_branch h2 hlo hhi, ih lo hac.1 hlo, ih hi' hac.2 hhi]

/-- Evaluation of `branchOn x M_lo M_hi` equals `Strategy.ite x M_hi.eval M_lo.eval`. -/
theorem eval_branchOn (x : V) (M₁ M₂ : MergeMap V) (α : V → Bool) :
    (branchOn x M₁ M₂).eval α = Strategy.ite x M₂.eval M₁.eval α := by
  have hget : (branchOn x M₁ M₂).nodes[(branchOn x M₁ M₂).root]'(branchOn x M₁ M₂).root_lt =
      MergeMapNode.branch x M₁.root (M₁.nodes.length + M₂.root) := by
    simp only [branchOn]
    rw [List.getElem_append_right (by simp)]
    simp
  rw [eval, evalNode_branch hget (by simp [branchOn]; have := M₁.root_lt; omega)
      (by simp [branchOn]; have := M₂.root_lt; omega),
    evalNode_branchOn_left x M₁ M₂ α M₁.root M₁.root_lt,
    evalNode_branchOn_right x M₁ M₂ α M₂.root M₂.root_lt]
  rfl

/-- Replace `*`-leaves of `M₁` with `M₂`'s root node to compute `Strategy.union M₁.eval M₂.eval`. -/
def composeUnion (M₁ M₂ : MergeMap V) : MergeMap V where
  nodes := M₂.nodes ++ M₁.nodes.map fun nd ↦
    match nd with
    | .leaf none => M₂.nodes[M₂.root]'M₂.root_lt
    | .leaf (some b) => .leaf (some b)
    | .branch x lo hi' => .branch x (M₂.nodes.length + lo) (M₂.nodes.length + hi')
  acyclic := by
    intro i hi
    set k := M₂.nodes.length
    by_cases h2 : i < k
    · rw [List.getElem_append_left h2]
      exact M₂.acyclic i h2
    · have hj : i - k < M₁.nodes.length := by
        simp only [List.length_append, List.length_map] at hi
        omega
      rw [List.getElem_append_right (by omega), List.getElem_map]
      cases hnd : M₁.nodes[i - k]'hj with
      | leaf val =>
        cases val with
        | some b => trivial
        | none =>
          have hac := M₂.acyclic M₂.root M₂.root_lt
          cases hroot : M₂.nodes[M₂.root]'M₂.root_lt with
          | leaf _ => trivial
          | branch y lo hi' =>
            rw [hroot] at hac
            have hr := M₂.root_lt
            omega
      | branch y lo hi' =>
        have hac := M₁.acyclic (i - k) hj
        rw [hnd] at hac
        omega
  root := M₂.nodes.length + M₁.root
  root_lt := by
    simp only [List.length_append, List.length_map]
    have hr := M₁.root_lt
    omega

/-- Evaluating a prefix node (`< M₂.nodes.length`) of `composeUnion` matches `M₂.evalNode`. -/
private theorem evalNode_composeUnion_prefix (M₁ M₂ : MergeMap V) (α : V → Bool) :
    ∀ j (hj : j < M₂.nodes.length),
      (composeUnion M₁ M₂).evalNode j (by simp [composeUnion]; omega) α = M₂.evalNode j hj α := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    have hget : (composeUnion M₁ M₂).nodes[j]'(by simp [composeUnion]; omega) = M₂.nodes[j]'hj := by
      simp only [composeUnion]
      rw [List.getElem_append_left hj]
    cases h2 : M₂.nodes[j]'hj with
    | leaf c =>
      rw [evalNode_leaf (hget.trans h2), evalNode_leaf h2]
    | branch y lo hi' =>
      have hac := M₂.acyclic j hj
      rw [h2] at hac
      have hlo : lo < M₂.nodes.length := Nat.lt_trans hac.1 hj
      have hhi : hi' < M₂.nodes.length := Nat.lt_trans hac.2 hj
      rw [evalNode_branch (hget.trans h2) (by simp [composeUnion]; omega)
          (by simp [composeUnion]; omega),
        evalNode_branch h2 hlo hhi, ih lo hac.1 hlo, ih hi' hac.2 hhi]

/-- Evaluating a shifted node of `composeUnion` computes
`optUnion (M₁.evalNode i α) (M₂.eval α)`. -/
private theorem evalNode_composeUnion_main (M₁ M₂ : MergeMap V) (α : V → Bool) :
    ∀ i (hi : i < M₁.nodes.length),
      (composeUnion M₁ M₂).evalNode (M₂.nodes.length + i) (by simp [composeUnion]; omega) α =
        optUnion (M₁.evalNode i hi α) (M₂.eval α) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hget : (composeUnion M₁ M₂).nodes[M₂.nodes.length + i]'(by simp [composeUnion]; omega) =
        match M₁.nodes[i]'hi with
        | .leaf none => M₂.nodes[M₂.root]'M₂.root_lt
        | .leaf (some b) => .leaf (some b)
        | .branch x lo hi' => .branch x (M₂.nodes.length + lo) (M₂.nodes.length + hi') := by
      simp only [composeUnion]
      rw [List.getElem_append_right (by omega)]
      simp
    cases h1 : M₁.nodes[i]'hi with
    | leaf val =>
      rw [evalNode_leaf h1]
      cases val with
      | some b =>
        rw [evalNode_leaf (by rw [hget, h1])]
        rfl
      | none =>
        rw [optUnion_none_left]
        have hget' :
            (composeUnion M₁ M₂).nodes[M₂.nodes.length + i]'(by simp [composeUnion]; omega) =
              M₂.nodes[M₂.root]'M₂.root_lt := by
          rw [hget, h1]
        have hrootCases :
            (∃ c, M₂.nodes[M₂.root]'M₂.root_lt = .leaf c) ∨
            (∃ y lo hi', M₂.nodes[M₂.root]'M₂.root_lt = .branch y lo hi') := by
          cases M₂.nodes[M₂.root]'M₂.root_lt with
          | leaf c => exact Or.inl ⟨c, rfl⟩
          | branch y lo hi' => exact Or.inr ⟨y, lo, hi', rfl⟩
        rcases hrootCases with ⟨c, hroot⟩ | ⟨y, lo, hi', hroot⟩
        · rw [evalNode_leaf (hget'.trans hroot), eval, evalNode_leaf hroot]
        · have hac := M₂.acyclic M₂.root M₂.root_lt
          rw [hroot] at hac
          have hlo : lo < M₂.nodes.length := Nat.lt_trans hac.1 M₂.root_lt
          have hhi : hi' < M₂.nodes.length := Nat.lt_trans hac.2 M₂.root_lt
          rw [evalNode_branch (hget'.trans hroot) (by simp [composeUnion]; omega)
              (by simp [composeUnion]; omega),
            eval, evalNode_branch hroot hlo hhi,
            evalNode_composeUnion_prefix M₁ M₂ α lo hlo,
            evalNode_composeUnion_prefix M₁ M₂ α hi' hhi]
    | branch x lo hi' =>
      have hac := M₁.acyclic i hi
      rw [h1] at hac
      have hlo : lo < M₁.nodes.length := Nat.lt_trans hac.1 hi
      have hhi : hi' < M₁.nodes.length := Nat.lt_trans hac.2 hi
      rw [evalNode_branch (by rw [hget, h1]) (by simp [composeUnion]; omega)
          (by simp [composeUnion]; omega),
        evalNode_branch h1 hlo hhi, ih lo hac.1 hlo, ih hi' hac.2 hhi]
      split_ifs <;> rfl

/-- Evaluation of `composeUnion M₁ M₂` equals `Strategy.union M₁.eval M₂.eval`. -/
theorem eval_composeUnion (M₁ M₂ : MergeMap V) (α : V → Bool) :
    (composeUnion M₁ M₂).eval α = Strategy.union M₁.eval M₂.eval α :=
  evalNode_composeUnion_main M₁ M₂ α M₁.root M₁.root_lt

/-- Completeness of merge maps: every strategy function depending on a finite set `S` is computed
by some `MergeMap V`. -/
theorem exists_of_dependsOnlyOn (S : Finset V) (f : (V → Bool) → Option Bool)
    (hf : Strategy.DependsOnlyOn f S) : ∃ M : MergeMap V, M.eval = f := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨MergeMap.leaf (f (fun _ ↦ false)), ?_⟩
    funext α
    rw [eval_leaf]
    exact hf (fun _ ↦ false) α fun _ h ↦ absurd h (Finset.notMem_empty _)
  | @insert x S hx ih =>
    have hf₀ : Strategy.DependsOnlyOn (fun α ↦ f (Function.update α x false)) S := by
      intro α β hαβ
      apply hf
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hyS
      · simp
      · have hne : y ≠ x := fun h ↦ hx (h ▸ hyS)
        simp [Function.update_of_ne hne, hαβ y hyS]
    have hf₁ : Strategy.DependsOnlyOn (fun α ↦ f (Function.update α x true)) S := by
      intro α β hαβ
      apply hf
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hyS
      · simp
      · have hne : y ≠ x := fun h ↦ hx (h ▸ hyS)
        simp [Function.update_of_ne hne, hαβ y hyS]
    obtain ⟨M₀, hM₀⟩ := ih _ hf₀
    obtain ⟨M₁, hM₁⟩ := ih _ hf₁
    refine ⟨MergeMap.branchOn x M₀ M₁, ?_⟩
    funext α
    rw [eval_branchOn, Strategy.ite_apply, hM₁, hM₀]
    cases hαx : α x <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact congrArg f (by funext y; by_cases h : y = x <;> simp [h, hαx])
    · exact congrArg f (by funext y; by_cases h : y = x <;> simp [h, hαx])

end MergeMap

/-- Complete strategy representation `M` backed by deterministic branching DAGs (`MergeMap`). -/
@[expose] def mergeMapRepr (V : Type v) : StrategyRepr.{v, v} V where
  Code := MergeMap V
  eval := MergeMap.eval
  complete := MergeMap.exists_of_dependsOnlyOn

/-- Evaluation of `mergeMapRepr` agrees with `MergeMap.eval`. -/
@[simp] theorem mergeMapRepr_eval {V : Type v} (M : MergeMap V) :
    (mergeMapRepr V).eval M = M.eval := rfl

/-! ### Original Merge Resolution (`MRes`, Section 2.1) -/

/-- A single line `(C_i, {M^u_i})` of an `MRes` derivation. -/
@[ext]
structure MResLine (V : Type v) where
  /-- Existential clause `C_i`. -/
  clause : Clause V
  /-- Merge map `M^u_i` for each universal variable `u`. -/
  strategy : V → MergeMap V
  /-- Rule (axiom or resolution) that derived this line. -/
  step : MResStep V

/-- The `select` operation of `MRes` (`samplepaper.tex:287`): outputs one of two isomorphic merge
maps, or the non-trivial one when the other is trivial (`*`). -/
@[expose] def MResSelect {V : Type v} (M₁ M₂ M : MergeMap V) : Prop :=
  (Nonempty (MergeMap.Iso M₁ M₂) ∧ (M = M₁ ∨ M = M₂)) ∨
  (M₁.IsTrivial ∧ M = M₂) ∨
  (M₂.IsTrivial ∧ M = M₁)

/-- Both operands of `MResSelect` refine the selected merge map. -/
theorem MResSelect.refines {V : Type v} {M₁ M₂ M : MergeMap V} (h : MResSelect M₁ M₂ M) :
    Strategy.Refines M₁.eval M.eval ∧ Strategy.Refines M₂.eval M.eval := by
  rcases h with ⟨⟨iso⟩, rfl | rfl⟩ | ⟨htr, rfl⟩ | ⟨htr, rfl⟩
  · have heq := MergeMap.remark_same_function iso
    exact ⟨Strategy.refines_refl _, by rw [heq]; exact Strategy.refines_refl _⟩
  · have heq := MergeMap.remark_same_function iso
    exact ⟨by rw [heq]; exact Strategy.refines_refl _, Strategy.refines_refl _⟩
  · refine ⟨fun α ↦ Or.inl (MergeMap.eval_of_isTrivial htr α), Strategy.refines_refl _⟩
  · refine ⟨Strategy.refines_refl _, fun α ↦ Or.inl (MergeMap.eval_of_isTrivial htr α)⟩

section MRes

variable {V : Type v} [DecidableEq V]

/-- Validity of line `i` in an `MRes` derivation (`samplepaper.tex:292-294`). -/
@[expose] def MResLineValid (Φ : PCNF V) (lines : List (MResLine V)) (i : ℕ)
    (hi : i < lines.length) : Prop :=
  let L := lines[i]'hi
  ClauseNonTautological L.clause ∧
  (∀ l ∈ L.clause, Φ.isExistential l.1) ∧
  match L.step with
  | .axiomStep c =>
      c ∈ Φ.matrix ∧
      L.clause = Φ.existentialSubclause c ∧
      ∀ u, Φ.isUniversal u → L.strategy u = MergeMap.leaf (PCNF.falsifyingLit c u)
  | .resStep a b x =>
      ∃ (ha : a < i) (hb : b < i),
        let La := lines[a]'(Nat.lt_trans ha hi)
        let Lb := lines[b]'(Nat.lt_trans hb hi)
        Φ.isExistential x ∧
        (x, true) ∈ La.clause ∧
        (x, false) ∈ Lb.clause ∧
        L.clause = La.clause.resolvent Lb.clause x ∧
        ∀ u, Φ.isUniversal u →
          MResSelect (La.strategy u) (Lb.strategy u) (L.strategy u) ∨
          (Φ.ltQ x u ∧
            (L.strategy u).eval = Strategy.ite x (Lb.strategy u).eval (La.strategy u).eval)

/-- Characterization of `MResLineValid` at an axiom step. -/
theorem mresLineValid_axiomStep_iff {Φ : PCNF V} {lines : List (MResLine V)} {i : ℕ}
    {hi : i < lines.length} {c : Clause V} (hstep : (lines[i]'hi).step = .axiomStep c) :
    MResLineValid Φ lines i hi ↔
      ClauseNonTautological (lines[i]'hi).clause ∧
      (∀ l ∈ (lines[i]'hi).clause, Φ.isExistential l.1) ∧
      c ∈ Φ.matrix ∧
      (lines[i]'hi).clause = Φ.existentialSubclause c ∧
      ∀ u, Φ.isUniversal u →
        (lines[i]'hi).strategy u = MergeMap.leaf (PCNF.falsifyingLit c u) :=
  by simp [MResLineValid, hstep]

/-- Characterization of `MResLineValid` at a resolution step. -/
theorem mresLineValid_resStep_iff {Φ : PCNF V} {lines : List (MResLine V)} {i : ℕ}
    {hi : i < lines.length} {a b : ℕ} {x : V} (hstep : (lines[i]'hi).step = .resStep a b x) :
    MResLineValid Φ lines i hi ↔
      ClauseNonTautological (lines[i]'hi).clause ∧
      (∀ l ∈ (lines[i]'hi).clause, Φ.isExistential l.1) ∧
      ∃ (ha : a < i) (hb : b < i),
        let La := lines[a]'(Nat.lt_trans ha hi)
        let Lb := lines[b]'(Nat.lt_trans hb hi)
        Φ.isExistential x ∧
        (x, true) ∈ La.clause ∧
        (x, false) ∈ Lb.clause ∧
        (lines[i]'hi).clause = La.clause.resolvent Lb.clause x ∧
        ∀ u, Φ.isUniversal u →
          MResSelect (La.strategy u) (Lb.strategy u) ((lines[i]'hi).strategy u) ∨
          (Φ.ltQ x u ∧
            ((lines[i]'hi).strategy u).eval =
              Strategy.ite x (Lb.strategy u).eval (La.strategy u).eval) :=
  by simp [MResLineValid, hstep]

/-- An `MRes` derivation from `Φ`. -/
@[expose] def MResProof (Φ : PCNF V) (lines : List (MResLine V)) : Prop :=
  ∀ i (hi : i < lines.length), MResLineValid Φ lines i hi

/-- An `MRes` refutation of `Φ`. -/
@[expose] def MResRefutation (Φ : PCNF V) (lines : List (MResLine V)) : Prop :=
  MResProof Φ lines ∧ ∃ h : lines ≠ [], (lines.getLast h).clause = []

/-! ### Section 4.2: Simulation of `MRes` by `MRes-M` and `MRes-R` -/

/-- Recursive builder constructing the `MRes-M` strategy family for lines `0 .. k-1` from an
`MRes` proof, following the deterministic `MRes-R` rules (`samplepaper.tex:523`). -/
private def translateMResToMResM (Φ : PCNF V) (lines : List (MResLine V)) :
    (k : ℕ) → k ≤ lines.length → List (MResRLine V (mergeMapRepr V))
  | 0, _ => []
  | k + 1, hk =>
    let prev := translateMResToMResM Φ lines k (Nat.le_of_succ_le hk)
    let L := lines[k]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)
    let strat : V → MergeMap V := fun u ↦
      match L.step with
      | .axiomStep _ => L.strategy u
      | .resStep a b x =>
        if ha : a < prev.length then
          if hb : b < prev.length then
            if Φ.ltQ x u then
              MergeMap.branchOn x ((prev[a]'ha).strategy u) ((prev[b]'hb).strategy u)
            else
              MergeMap.composeUnion ((prev[a]'ha).strategy u) ((prev[b]'hb).strategy u)
          else MergeMap.leaf none
        else MergeMap.leaf none
    prev ++ [⟨L.clause, strat, L.step⟩]

private theorem translateMResToMResM_length (Φ : PCNF V) (lines : List (MResLine V)) :
    ∀ k (hk : k ≤ lines.length), (translateMResToMResM Φ lines k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [translateMResToMResM, List.length_append, List.length_singleton]
    rw [translateMResToMResM_length Φ lines k (Nat.le_of_succ_le hk)]

private theorem translateMResToMResM_getElem_lt (Φ : PCNF V) (lines : List (MResLine V)) :
    ∀ k (hk : k ≤ lines.length) i (hi : i < k),
      (translateMResToMResM Φ lines k hk)[i]'(by rw [translateMResToMResM_length]; exact hi) =
        (translateMResToMResM Φ lines (i + 1) (by omega))[i]'(by
          rw [translateMResToMResM_length]; exact Nat.lt_succ_self i)
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hk, i, hi => by
    by_cases hik : i = k
    · subst hik; rfl
    · have hik' : i < k := by omega
      have hlen : (translateMResToMResM Φ lines k (Nat.le_of_succ_le hk)).length = k :=
        translateMResToMResM_length Φ lines k (Nat.le_of_succ_le hk)
      simp only [translateMResToMResM]
      rw [List.getElem_append_left (by omega)]
      exact translateMResToMResM_getElem_lt Φ lines k (Nat.le_of_succ_le hk) i hik'

private theorem translateMResToMResM_clause_step (Φ : PCNF V) (lines : List (MResLine V))
    (k : ℕ) (hk : k ≤ lines.length) (i : ℕ) (hi : i < k) :
    let hi' : i < (translateMResToMResM Φ lines k hk).length := by
      rw [translateMResToMResM_length]; exact hi
    ((translateMResToMResM Φ lines k hk)[i]'hi').clause =
        (lines[i]'(Nat.lt_of_lt_of_le hi hk)).clause ∧
    ((translateMResToMResM Φ lines k hk)[i]'hi').step =
        (lines[i]'(Nat.lt_of_lt_of_le hi hk)).step := by
  have hst := translateMResToMResM_getElem_lt Φ lines k hk i hi
  simp only [hst, translateMResToMResM]
  have hlen : (translateMResToMResM Φ lines i (by omega)).length = i :=
    translateMResToMResM_length Φ lines i (by omega)
  rw [List.getElem_append_right (by omega)]
  simp [hlen]

/-- Explicit translation of an `MRes` derivation into an `MRes-M` derivation of identical length. -/
def mresToMResM (Φ : PCNF V) (lines : List (MResLine V)) :
    List (MResRLine V (mergeMapRepr V)) :=
  translateMResToMResM Φ lines lines.length le_rfl

/-- `mresToMResM` preserves the number of lines. -/
@[simp] theorem mresToMResM_length (Φ : PCNF V) (lines : List (MResLine V)) :
    (mresToMResM Φ lines).length = lines.length :=
  translateMResToMResM_length Φ lines lines.length le_rfl

/-- `mresToMResM` preserves every clause and derivation step. -/
theorem mresToMResM_clause_step (Φ : PCNF V) (lines : List (MResLine V))
    {i : ℕ} (hi : i < lines.length) :
    ((mresToMResM Φ lines)[i]'(by rw [mresToMResM_length]; exact hi)).clause =
        (lines[i]'hi).clause ∧
    ((mresToMResM Φ lines)[i]'(by rw [mresToMResM_length]; exact hi)).step =
        (lines[i]'hi).step :=
  translateMResToMResM_clause_step Φ lines lines.length le_rfl i hi

/-- Validity and dilution invariant for `mresToMResM`: every translated strategy refines the
original `MRes` merge map (`H^u_i ⊑ M^u_i`), guaranteeing consistency at all union steps. -/
theorem mresToMResM_valid_and_refines {Φ : PCNF V} (hΦ : Φ.WellFormed)
    {lines : List (MResLine V)} (hπ : MResProof Φ lines) :
    MResRProof Φ (mergeMapRepr V) (mresToMResM Φ lines) ∧
    ∀ i (hi : i < lines.length) u, Φ.isUniversal u →
      Strategy.Refines
        (((mresToMResM Φ lines)[i]'(by rw [mresToMResM_length]; exact hi)).strategy u).eval
        ((lines[i]'hi).strategy u).eval := by
  suffices hmain : ∀ i (hi : i < lines.length),
      MResRLineValid Φ (mergeMapRepr V) (mresToMResM Φ lines) i
        (by rw [mresToMResM_length]; exact hi) ∧
      ∀ u, Φ.isUniversal u →
        Strategy.Refines
          (((mresToMResM Φ lines)[i]'(by rw [mresToMResM_length]; exact hi)).strategy u).eval
          ((lines[i]'hi).strategy u).eval by
    exact ⟨fun i hi ↦ (hmain i (by simpa [mresToMResM_length] using hi)).1,
      fun i hi ↦ (hmain i hi).2⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hval := hπ i hi
    have hcs := mresToMResM_clause_step Φ lines hi
    have hstratEq : ∀ u,
        ((mresToMResM Φ lines)[i]'(by rw [mresToMResM_length]; exact hi)).strategy u =
          match (lines[i]'hi).step with
          | .axiomStep _ => (lines[i]'hi).strategy u
          | .resStep a b x =>
            if ha : a < i then
              if hb : b < i then
                if Φ.ltQ x u then
                  MergeMap.branchOn x
                    (((mresToMResM Φ lines)[a]'(by rw [mresToMResM_length]; omega)).strategy u)
                    (((mresToMResM Φ lines)[b]'(by rw [mresToMResM_length]; omega)).strategy u)
                else
                  MergeMap.composeUnion
                    (((mresToMResM Φ lines)[a]'(by rw [mresToMResM_length]; omega)).strategy u)
                    (((mresToMResM Φ lines)[b]'(by rw [mresToMResM_length]; omega)).strategy u)
              else MergeMap.leaf none
            else MergeMap.leaf none := by
      intro u
      have hst := translateMResToMResM_getElem_lt Φ lines lines.length le_rfl i hi
      simp only [mresToMResM, hst, translateMResToMResM]
      have hlen : (translateMResToMResM Φ lines i (by omega)).length = i :=
        translateMResToMResM_length Φ lines i (by omega)
      rw [List.getElem_append_right (by omega)]
      simp only [hlen, Nat.sub_self, List.getElem_cons_zero]
      cases hstep : (lines[i]'hi).step with
      | axiomStep c => rfl
      | resStep a b x =>
        dsimp only
        by_cases ha : a < i
        · simp only [ha, ↓reduceDIte]
          by_cases hb : b < i
          · simp only [hb, ↓reduceDIte]
            have haEq := (translateMResToMResM_getElem_lt Φ lines i (by omega) a ha).trans
              (translateMResToMResM_getElem_lt Φ lines lines.length le_rfl a (by omega)).symm
            have hbEq := (translateMResToMResM_getElem_lt Φ lines i (by omega) b hb).trans
              (translateMResToMResM_getElem_lt Φ lines lines.length le_rfl b (by omega)).symm
            rw [haEq, hbEq]
            rfl
          · simp only [hb, ↓reduceDIte]
            rfl
        · simp only [ha, ↓reduceDIte]
          rfl
    rcases hstep : (lines[i]'hi).step with c | ⟨a, b, x⟩
    · simp only [MResLineValid, hstep] at hval
      obtain ⟨hnt, hex, hcMem, hCeq, hMstrat⟩ := hval
      refine ⟨?_, ?_⟩
      · refine ⟨hcs.1 ▸ hnt, fun l hl ↦ hex l (hcs.1 ▸ hl), ?_⟩
        rw [hcs.2, hstep]
        refine ⟨hcMem, hcs.1.trans hCeq, fun u hu ↦ ?_⟩
        change (((mresToMResM Φ lines)[i]'(by rw [mresToMResM_length]; exact hi)).strategy u).eval =
          _
        rw [hstratEq u]
        simp only [hstep, hMstrat u hu]
        funext α; exact MergeMap.eval_leaf _ α
      · intro u _
        rw [hstratEq u]
        simp only [hstep]
        exact Strategy.refines_refl _
    · simp only [MResLineValid, hstep] at hval
      obtain ⟨hnt, hex, ha, hb, hxEx, hxA, hxB, hCeq, hMrule⟩ := hval
      have iha := ih a ha (Nat.lt_trans ha hi)
      have ihb := ih b hb (Nat.lt_trans hb hi)
      have hcsA := mresToMResM_clause_step Φ lines (Nat.lt_trans ha hi)
      have hcsB := mresToMResM_clause_step Φ lines (Nat.lt_trans hb hi)
      have hEval : ∀ u, Φ.isUniversal u →
          (Φ.ltQ x u →
            (((mresToMResM Φ lines)[i]'(by rw [mresToMResM_length]; exact hi)).strategy u).eval =
              Strategy.ite x
                (((mresToMResM Φ lines)[b]'(by rw [mresToMResM_length]; omega)).strategy u).eval
                (((mresToMResM Φ lines)[a]'(by rw [mresToMResM_length]; omega)).strategy u).eval) ∧
          (Φ.ltQ u x →
            (((mresToMResM Φ lines)[i]'(by rw [mresToMResM_length]; exact hi)).strategy u).eval =
              Strategy.union
                (((mresToMResM Φ lines)[a]'(by rw [mresToMResM_length]; omega)).strategy u).eval
                (((mresToMResM Φ lines)[b]'(by rw [mresToMResM_length]; omega)).strategy u).eval) :=
        by
        intro u hu
        constructor
        · intro hlt
          rw [hstratEq u]
          simp only [hstep, ha, hb, hlt, ↓reduceDIte, ↓reduceIte]
          funext α; exact MergeMap.eval_branchOn x _ _ α
        · intro hgt
          have hnotlt : ¬ Φ.ltQ x u := Nat.not_lt_of_gt hgt
          rw [hstratEq u]
          simp only [hstep, ha, hb, hnotlt, ↓reduceDIte, ↓reduceIte]
          funext α; exact MergeMap.eval_composeUnion _ _ α
      refine ⟨?_, ?_⟩
      · refine ⟨hcs.1 ▸ hnt, fun l hl ↦ hex l (hcs.1 ▸ hl), ?_⟩
        rw [hcs.2, hstep]
        refine ⟨ha, hb, hxEx, hcsA.1 ▸ hxA, hcsB.1 ▸ hxB,
          (by rw [hcs.1, hcsA.1, hcsB.1]; exact hCeq), fun u hu ↦ ?_⟩
        constructor
        · intro hlt
          exact (hEval u hu).1 hlt
        · intro hgt
          refine ⟨?_, (hEval u hu).2 hgt⟩
          rcases hMrule u hu with hsel | ⟨hlt, _⟩
          · obtain ⟨hr1, hr2⟩ := hsel.refines
            exact Strategy.consistent_of_refines ((iha.2 u hu).trans hr1) ((ihb.2 u hu).trans hr2)
          · exact absurd hlt (Nat.not_lt_of_gt hgt)
      · intro u hu
        rcases hΦ.ltQ_or_gtQ_of_ex_univ hxEx hu with hlt | hgt
        · rw [(hEval u hu).1 hlt]
          rcases hMrule u hu with hsel | ⟨_, hite⟩
          · obtain ⟨hr1, hr2⟩ := hsel.refines
            exact Strategy.Refines.ite_same x ((ihb.2 u hu).trans hr2) ((iha.2 u hu).trans hr1)
          · rw [hite]
            exact Strategy.Refines.ite x (ihb.2 u hu) (iha.2 u hu)
        · rw [(hEval u hu).2 hgt]
          rcases hMrule u hu with hsel | ⟨hlt, _⟩
          · obtain ⟨hr1, hr2⟩ := hsel.refines
            exact Strategy.Refines.union ((iha.2 u hu).trans hr1) ((ihb.2 u hu).trans hr2)
          · exact absurd hlt (Nat.not_lt_of_gt hgt)

/-- **Theorem 1 (`samplepaper.tex:517-535`)**: `MRes-M` simulates `MRes`
line-for-line with identical proof length (number of lines) and identical clauses. -/
theorem theorem_3 {Φ : PCNF V} (hΦ : Φ.WellFormed) {lines : List (MResLine V)}
    (hπ : MResRefutation Φ lines) :
    MResRRefutation Φ (mergeMapRepr V) (mresToMResM Φ lines) ∧
      (mresToMResM Φ lines).length = lines.length := by
  obtain ⟨hproof, hne, hlast⟩ := hπ
  refine ⟨⟨(mresToMResM_valid_and_refines hΦ hproof).1, ?_⟩, mresToMResM_length Φ lines⟩
  have hne' : mresToMResM Φ lines ≠ [] := by
    intro hnil
    have := mresToMResM_length Φ lines
    rw [hnil, List.length_nil] at this
    exact hne (List.eq_nil_of_length_eq_zero this.symm)
  refine ⟨hne', ?_⟩
  have hlt : lines.length - 1 < lines.length := Nat.sub_lt (List.length_pos_of_ne_nil hne)
    Nat.one_pos
  have hget1 : (mresToMResM Φ lines).getLast hne' =
      (mresToMResM Φ lines)[lines.length - 1]'(by rw [mresToMResM_length]; exact hlt) := by
    rw [List.getLast_eq_getElem hne']
    congr 1
    simp [mresToMResM_length]
  have hget2 : lines.getLast hne = lines[lines.length - 1]'hlt := List.getLast_eq_getElem hne
  rw [hget1, (mresToMResM_clause_step Φ lines hlt).1, ← hget2, hlast]

/-- **Claim 1 (`samplepaper.tex:537-547`)**: Any valid `MRes-R₁` derivation
(in particular any `MRes-M` derivation) transforms line-for-line into a valid `MRes-R₂` derivation
of identical length for any complete strategy representation `R₂`. -/
theorem claim_4 {Φ : PCNF V} (hΦ : Φ.WellFormed) {R₁ : StrategyRepr.{u, v} V}
    (R₂ : StrategyRepr.{u, v} V) {lines : List (MResRLine V R₁)}
    (hπ : MResRRefutation Φ R₁ lines) :
    ∃ (lines' : List (MResRLine V R₂)) (hlen : lines'.length = lines.length),
      MResRRefutation Φ R₂ lines' ∧
      ∀ i (hi : i < lines.length),
        (lines'[i]'(hlen.symm ▸ hi)).clause = (lines[i]'hi).clause ∧
        (lines'[i]'(hlen.symm ▸ hi)).step = (lines[i]'hi).step := by
  classical
  obtain ⟨hproof, hne, hlast⟩ := hπ
  have hdep := hproof.dependsOnlyOn hΦ
  have hrep : ∀ (i : ℕ) (hi : i < lines.length) (u : V),
      ∃ r : R₂.Code, Φ.isUniversal u → R₂.eval r = R₁.eval ((lines[i]'hi).strategy u) := by
    intro i hi u
    by_cases hu : Φ.isUniversal u
    · obtain ⟨r, hr⟩ := R₂.complete (Φ.leftExistentials u)
        (R₁.eval ((lines[i]'hi).strategy u)) (hdep i hi u hu)
      exact ⟨r, fun _ ↦ hr⟩
    · obtain ⟨r, _⟩ := R₂.complete ∅ (fun _ ↦ none) (Strategy.dependsOnlyOn_const _ _)
      exact ⟨r, fun h ↦ absurd h hu⟩
  let lines' : List (MResRLine V R₂) :=
    (List.finRange lines.length).map fun i ↦
      ⟨(lines[i.1]'i.2).clause, fun u ↦ (hrep i.1 i.2 u).choose, (lines[i.1]'i.2).step⟩
  have hlen : lines'.length = lines.length := by simp [lines']
  have hget : ∀ i (hi : i < lines.length),
      lines'[i]'(hlen.symm ▸ hi) =
        ⟨(lines[i]'hi).clause, fun u ↦ (hrep i hi u).choose, (lines[i]'hi).step⟩ := by
    intro i hi
    simp [lines']
  have hevalEq : ∀ i (hi : i < lines.length) u, Φ.isUniversal u →
      R₂.eval ((lines'[i]'(hlen.symm ▸ hi)).strategy u) = R₁.eval ((lines[i]'hi).strategy u) := by
    intro i hi u hu
    rw [hget i hi]
    exact (hrep i hi u).choose_spec hu
  refine ⟨lines', hlen, ⟨?_, ?_⟩, fun i hi ↦ by rw [hget i hi]; exact ⟨rfl, rfl⟩⟩
  · intro i hi
    have hi₀ : i < lines.length := by omega
    have hv := hproof i hi₀
    rcases hstep : (lines[i]'hi₀).step with c | ⟨a, b, x⟩
    · have hstep' : (lines'[i]'hi).step = .axiomStep c := by rw [hget i hi₀]; exact hstep
      rw [mresRLineValid_axiomStep_iff hstep] at hv
      rw [mresRLineValid_axiomStep_iff hstep']
      rw [hget i hi₀]
      obtain ⟨hcMem, hCeq, hStrat⟩ := hv.2.2
      refine ⟨hv.1, hv.2.1, hcMem, hCeq, fun u hu ↦ ?_⟩
      have he := hevalEq i hi₀ u hu
      rw [hget i hi₀] at he
      exact he.trans (hStrat u hu)
    · have hstep' : (lines'[i]'hi).step = .resStep a b x := by rw [hget i hi₀]; exact hstep
      rw [mresRLineValid_resStep_iff hstep] at hv
      rw [mresRLineValid_resStep_iff hstep']
      rw [hget i hi₀]
      obtain ⟨ha, hb, hxEx, hxA, hxB, hCeq, hStrat⟩ := hv.2.2
      have ha₀ : a < lines.length := Nat.lt_trans ha hi₀
      have hb₀ : b < lines.length := Nat.lt_trans hb hi₀
      refine ⟨hv.1, hv.2.1, ha, hb, hxEx, ?_, ?_, ?_, fun u hu ↦ ?_⟩
      · rw [hget a ha₀]; exact hxA
      · rw [hget b hb₀]; exact hxB
      · rw [hget a ha₀, hget b hb₀]; exact hCeq
      · have heI := hevalEq i hi₀ u hu
        rw [hget i hi₀] at heI
        have heA := hevalEq a ha₀ u hu
        have heB := hevalEq b hb₀ u hu
        rw [heI, heA, heB]
        exact hStrat u hu
  · have hne' : lines' ≠ [] := by
      intro hnil
      rw [hnil, List.length_nil] at hlen
      exact hne (List.eq_nil_of_length_eq_zero hlen.symm)
    refine ⟨hne', ?_⟩
    have hlt : lines.length - 1 < lines.length := Nat.sub_lt (List.length_pos_of_ne_nil hne)
      Nat.one_pos
    rw [List.getLast_eq_getElem hne']
    have hidx : lines'.length - 1 = lines.length - 1 := by omega
    simp only [hidx]
    rw [hget (lines.length - 1) hlt]
    simpa [List.getLast_eq_getElem hne] using hlast

end MRes

/-! ### Verified Examples () -/

section Examples

/-- Variables for Example 2 (`samplepaper.tex:578`): `∃ x ∀ u ∃ y`. -/
inductive Eg2Var where
  /-- Outer existential variable `x`. -/
  | x
  /-- Universal variable `u`. -/
  | u
  /-- Inner existential variable `y`. -/
  | y
  deriving DecidableEq

/-- The false QBF of Example 2 (`samplepaper.tex:578`):
`∃ x ∀ u ∃ y, (y ∨ x ∨ u) ∧ (y ∨ ¬x) ∧ (¬y ∨ x) ∧ (¬y ∨ ¬x ∨ ¬u)`. -/
@[expose] def eg2QBF : PCNF Eg2Var where
  prefixList := [(.x, true), (.u, false), (.y, true)]
  matrix := [
    [(.y, true), (.x, true), (.u, true)],
    [(.y, true), (.x, false)],
    [(.y, false), (.x, true)],
    [(.y, false), (.x, false), (.u, false)]
  ]

/-- `eg2QBF` is well-formed. -/
theorem eg2QBF_wellFormed : eg2QBF.WellFormed := by
  refine ⟨by decide, ?_, ?_⟩
  · intro c hc l hl
    simp only [eg2QBF, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> decide
  · intro c hc w ⟨ht, hf⟩
    simp only [eg2QBF, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> cases w <;> simp at ht hf

/-- Concrete 7-line `MRes-M` refutation of `eg2QBF` (Table 1, `samplepaper.tex:579-602`). -/
@[expose] def eg2Refutation : List (MResRLine Eg2Var (mergeMapRepr Eg2Var)) :=
  let m0 := MergeMap.leaf (V := Eg2Var) (some false)
  let m1 := MergeMap.leaf (V := Eg2Var) (some true)
  let mStar := MergeMap.leaf (V := Eg2Var) none
  let m3 := MergeMap.branchOn .x m0 mStar
  let m6 := MergeMap.branchOn .x mStar m1
  let m7 := MergeMap.composeUnion m3 m6
  [ ⟨[(.y, true), (.x, true)], fun _ ↦ m0, .axiomStep [(.y, true), (.x, true), (.u, true)]⟩,
    ⟨[(.y, true), (.x, false)], fun _ ↦ mStar, .axiomStep [(.y, true), (.x, false)]⟩,
    ⟨[(.y, true), (.y, true)], fun _ ↦ m3, .resStep 0 1 .x⟩,
    ⟨[(.y, false), (.x, true)], fun _ ↦ mStar, .axiomStep [(.y, false), (.x, true)]⟩,
    ⟨[(.y, false), (.x, false)], fun _ ↦ m1, .axiomStep [(.y, false), (.x, false), (.u, false)]⟩,
    ⟨[(.y, false), (.y, false)], fun _ ↦ m6, .resStep 3 4 .x⟩,
    ⟨[], fun _ ↦ m7, .resStep 2 5 .y⟩ ]

/-- **Example 2 (`samplepaper.tex:577-620`)**: `eg2Refutation` is a valid
`MRes-M` refutation of `eg2QBF`, and the merge maps `M^u_3` and `M^u_6` at lines 3 and 6 are
consistent yet not isomorphic (so the final resolution on `y` is allowed in `MRes-R` but blocked
in `MRes`). -/
theorem eg_motivation :
    MResRRefutation eg2QBF (mergeMapRepr Eg2Var) eg2Refutation ∧
    Strategy.Consistent (eg2Refutation[2].strategy .u).eval (eg2Refutation[5].strategy .u).eval ∧
    IsEmpty (MergeMap.Iso (eg2Refutation[2].strategy .u) (eg2Refutation[5].strategy .u)) := by
  refine ⟨⟨?_, List.cons_ne_nil _ _, rfl⟩, ?_, ?_⟩
  · intro i hi
    rcases i with _ | _ | _ | _ | _ | _ | _ | i
    · refine ⟨by intro w ⟨ht, hf⟩; cases w <;> simp [eg2Refutation] at ht hf,
        fun l hl ↦ by
          simp only [eg2Refutation, List.getElem_cons_zero, List.mem_cons,
            List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> decide,
        by simp [eg2QBF], by simp [eg2Refutation, eg2QBF, PCNF.existentialSubclause_eq_filter,
          PCNF.isExistential_iff_mem], fun w hw ↦ ?_⟩
      cases w <;> simp [eg2QBF, PCNF.isUniversal_iff_mem] at hw
      funext α; simp [eg2Refutation, PCNF.falsifyingLit_eq_ite]
    · refine ⟨by intro w ⟨ht, hf⟩; cases w <;> simp [eg2Refutation] at ht hf,
        fun l hl ↦ by
          simp only [eg2Refutation, List.getElem_cons_succ, List.getElem_cons_zero,
            List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> decide,
        by simp [eg2QBF], by simp [eg2Refutation, eg2QBF, PCNF.existentialSubclause_eq_filter,
          PCNF.isExistential_iff_mem], fun w hw ↦ ?_⟩
      cases w <;> simp [eg2QBF, PCNF.isUniversal_iff_mem] at hw
      funext α; simp [eg2Refutation, PCNF.falsifyingLit_eq_ite]
    · refine ⟨by intro w ⟨ht, hf⟩; cases w <;> simp [eg2Refutation] at ht hf,
        fun l hl ↦ by
          simp only [eg2Refutation, List.getElem_cons_succ, List.getElem_cons_zero,
            List.mem_cons, List.not_mem_nil, or_false, or_self] at hl
          subst hl; decide,
        by omega, by omega, by decide, by simp [eg2Refutation], by simp [eg2Refutation],
        by simp [eg2Refutation, Clause.resolvent], fun w hw ↦ ?_⟩
      cases w <;> simp [eg2QBF, PCNF.isUniversal_iff_mem] at hw
      refine ⟨fun _ ↦ ?_, fun hgt ↦ absurd hgt (by decide)⟩
      funext α; exact MergeMap.eval_branchOn .x _ _ α
    · refine ⟨by intro w ⟨ht, hf⟩; cases w <;> simp [eg2Refutation] at ht hf,
        fun l hl ↦ by
          simp only [eg2Refutation, List.getElem_cons_succ, List.getElem_cons_zero,
            List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> decide,
        by simp [eg2QBF], by simp [eg2Refutation, eg2QBF, PCNF.existentialSubclause_eq_filter,
          PCNF.isExistential_iff_mem], fun w hw ↦ ?_⟩
      cases w <;> simp [eg2QBF, PCNF.isUniversal_iff_mem] at hw
      funext α; simp [eg2Refutation, PCNF.falsifyingLit_eq_ite]
    · refine ⟨by intro w ⟨ht, hf⟩; cases w <;> simp [eg2Refutation] at ht hf,
        fun l hl ↦ by
          simp only [eg2Refutation, List.getElem_cons_succ, List.getElem_cons_zero,
            List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> decide,
        by simp [eg2QBF], by simp [eg2Refutation, eg2QBF, PCNF.existentialSubclause_eq_filter,
          PCNF.isExistential_iff_mem], fun w hw ↦ ?_⟩
      cases w <;> simp [eg2QBF, PCNF.isUniversal_iff_mem] at hw
      funext α; simp [eg2Refutation, PCNF.falsifyingLit_eq_ite]
    · refine ⟨by intro w ⟨ht, hf⟩; cases w <;> simp [eg2Refutation] at ht hf,
        fun l hl ↦ by
          simp only [eg2Refutation, List.getElem_cons_succ, List.getElem_cons_zero,
            List.mem_cons, List.not_mem_nil, or_false, or_self] at hl
          subst hl; decide,
        by omega, by omega, by decide, by simp [eg2Refutation], by simp [eg2Refutation],
        by simp [eg2Refutation, Clause.resolvent], fun w hw ↦ ?_⟩
      cases w <;> simp [eg2QBF, PCNF.isUniversal_iff_mem] at hw
      refine ⟨fun _ ↦ ?_, fun hgt ↦ absurd hgt (by decide)⟩
      funext α; exact MergeMap.eval_branchOn .x _ _ α
    · refine ⟨clauseNonTautological_nil, fun _ h ↦ absurd h List.not_mem_nil,
        by omega, by omega, by decide, by simp [eg2Refutation], by simp [eg2Refutation],
        by simp [eg2Refutation, Clause.resolvent], fun w hw ↦ ?_⟩
      cases w <;> simp [eg2QBF, PCNF.isUniversal_iff_mem] at hw
      refine ⟨fun hlt ↦ absurd hlt (by decide), fun _ ↦ ⟨?_, ?_⟩⟩
      · intro α
        simp only [eg2Refutation, List.getElem_cons_succ, List.getElem_cons_zero,
          mergeMapRepr_eval, MergeMap.eval_branchOn, Strategy.ite_apply, MergeMap.eval_leaf]
        cases α .x <;> simp
      · funext α; exact MergeMap.eval_composeUnion _ _ α
    · simp only [eg2Refutation, List.length_cons, List.length_nil] at hi; omega
  · intro α
    simp only [eg2Refutation, List.getElem_cons_succ, List.getElem_cons_zero,
      MergeMap.eval_branchOn, Strategy.ite_apply, MergeMap.eval_leaf]
    cases α .x <;> simp
  · refine ⟨fun iso ↦ ?_⟩
    have heq := congrFun (MergeMap.remark_same_function iso) (fun _ ↦ false)
    simp only [eg2Refutation, List.getElem_cons_succ, List.getElem_cons_zero,
      MergeMap.eval_branchOn, Strategy.ite_apply, MergeMap.eval_leaf] at heq
    cases heq

/-- **Example 1 (`samplepaper.tex:550-573`)**: Diluting constant `1`
with itself or with `*` via `⋈_x` produces strategies that remain consistent with constant `1`. -/
theorem eg_completeness :
    Strategy.Consistent
      (Strategy.ite Eg2Var.x (fun _ ↦ some true) (fun _ ↦ some true))
      (fun _ ↦ some true) ∧
    Strategy.Consistent
      (Strategy.ite Eg2Var.x (fun _ ↦ some true) (fun _ ↦ none))
      (fun _ ↦ some true) := by
  constructor <;> intro α <;> cases h : α .x <;> simp [Strategy.ite_apply, h]

end Examples

end Papers.arxiv_2112_11044
