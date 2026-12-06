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

public import Papers.arxiv_2109_10333.Pumping
public import Papers.arxiv_2109_10333.PrenexTime
public import CslibFrontier.Computability.Complexity.FineGrained
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Section 3 Kernelizations and FPT Algorithms (`lem:FOkernel`, `lem:MSOkernel`)

This module formalizes the polynomial-time kernelizations and FPT model-checking algorithms of
Section 3 of Lampis and Mitsou, *Fine-grained Meta-Theorems for Vertex Integrity*
(`arXiv:2109.10333`, LMCS 2024, `vimeta.tex:469-647`):

## Main definitions

* `ModelCheckInstance`, `encModelCheckInstance`: input `(G, S, φ)` consisting of a graph, a
  vertex-integrity separator `S` (per Section 2, `vimeta.tex:286-288`), and a prenex sentence `φ`.
* `components`, `compSig`, `keepPerSig`: polynomial-time connected-component decomposition of
  `G - S`, neighborhood signature computation, and per-signature cap filtering.
* `foKernel`, `msoKernel`: polynomial-time FO and MSO kernels (with vertex relabeling to
  `0 .. N' - 1` so the kernel encoding size depends only on `N'`).
* `FOModelChecking`, `MSOModelChecking`: the FO and MSO model-checking decision problems.

## Main results

* `foKernel_size_le`, `foKernel_models_iff`, `computableInPolyTime_foKernel` (**`lem:FOkernel`**):
  polynomial-time FO kernel of size `≤ k + 2 ^ (k ^ 2) * q * k` preserving FO satisfaction.
* `msoKernel_size_le`, `msoKernel_models_iff`, `computableInPolyTime_msoKernel`
  (**Lemma `lem:MSOkernel`**): polynomial-time MSO kernel of size
  `≤ k + 2 ^ (k ^ 2 + k * q₂) * q₁ * k` preserving MSO satisfaction.
* `thmFOalg`: FO model checking in time
  `O((2 ^ (C * k ^ 2) * (q + 1)) ^ q * (|φ| + 1) ^ D + |(G, S, φ)| ^ E)` (and
  `O((2 ^ (C * k ^ 2) * (q + 1)) ^ q + poly(|(G, S, φ)|))` whenever `|φ| ≤ 2 ^ (C₀ * q)`).
* `thmMSOalg`: MSO model checking in time
  `O((2 ^ (2 ^ (C * (k ^ 2 + k * q₂))) * (q₁ + 1)) ^ q₁ * (|φ| + 1) ^ D + |(G, S, φ)| ^ E)`.
-/

public section

namespace Papers.arxiv_2109_10333

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PaperLib.SimpleGraph Triplet MSOFormula PrenexMSO

/-! ### Input Instance and Separator Validity -/

/-- A model-checking input `(graph, sep, formula)` with separator `sep` given in the input
(per Section 2, `vimeta.tex:286-288`). -/
@[ext]
structure ModelCheckInstance where
  /-- The input graph `G`. -/
  graph : Graph
  /-- The vertex-integrity separator `S ⊆ V(G)`. -/
  sep : List ℕ
  /-- The prenex FO or MSO sentence `φ`. -/
  formula : PrenexMSO
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence for binary encoding of `ModelCheckInstance`. -/
@[expose] def modelCheckInstanceEquiv : ModelCheckInstance ≃ Graph × (List ℕ × PrenexMSO) where
  toFun x := (x.graph, (x.sep, x.formula))
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary encoding of `ModelCheckInstance`. -/
@[expose] def encModelCheckInstance : ModelCheckInstance ↪ List Bool :=
  modelCheckInstanceEquiv.toEmbedding.trans
    (encPair encGraph (encPair (encList encNat) encPrenexMSO))

/-- The FO model-checking decision problem on `(G, S, φ)`. -/
@[expose] def FOModelChecking : Set ModelCheckInstance :=
  {x | x.formula.isFO = true ∧ ModelsGraph x.graph.induced x.formula.toMSO}

/-- The MSO model-checking decision problem on `(G, S, φ)`. -/
@[expose] def MSOModelChecking : Set ModelCheckInstance :=
  {x | ModelsGraph x.graph.induced x.formula.toMSO}

/-- Validity of `S` as a `k`-vertex-integrity separator of `G.induced`. -/
@[expose] def ValidSeparator (G : Graph) (S : List ℕ) (k : ℕ) : Prop :=
  IsVertexIntegritySeparator G.induced {v : {u // u ∈ G.vertices} | v.1 ∈ S} k

/-! ### Polynomial-Time Connected Components and Signatures of `G - S` -/

/-- Distinct declared vertices of `G` outside `S`. -/
@[expose] def remVerts (G : Graph) (S : List ℕ) : List ℕ :=
  G.distinctVertices.filter fun v => !(v ∈ S)

/-- Distinct declared vertices of `G` inside `S`. -/
@[expose] def sepVerts (G : Graph) (S : List ℕ) : List ℕ :=
  G.distinctVertices.filter fun v => decide (v ∈ S)

/-- One BFS-closure step inside `R`. -/
@[expose] def reachStep (G : Graph) (R C : List ℕ) : List ℕ :=
  R.filter fun v => decide (v ∈ C) || C.any fun w => G.adjBool w v

/-- Vertices in `R` reachable from `u` in `G[R]` (iterating `reachStep` `R.length` times). -/
@[expose] def reachFrom (G : Graph) (R : List ℕ) (u : ℕ) : List ℕ :=
  (List.range R.length).foldl (fun C _ => reachStep G R C) (R.filter fun v => v == u)

/-- Canonical list of connected components of `G - S`, each represented by its `R`-ordered
vertex list. -/
@[expose] def components (G : Graph) (S : List ℕ) : List (List ℕ) :=
  let R := remVerts G S
  (R.filter fun u => (reachFrom G R u).head? == some u).map (reachFrom G R)

/-- Executable vertex-integrity budget achieved by separator `S` on `G`:
`|S ∩ V(G)| + max_{C ∈ comp(G - S)} |C|`. -/
@[expose] def sepBudget (G : Graph) (S : List ℕ) : ℕ :=
  (sepVerts G S).length + (components G S).foldl (fun m C => max m C.length) 0

/-- Neighborhood signature of a component `C` relative to `S'` and `C` itself. -/
@[expose] def compSig (G : Graph) (S' C : List ℕ) : List (List Bool × List Bool) :=
  C.map fun u => (S'.map (G.adjBool u), C.map (G.adjBool u))

/-- Keep at most `cap` components from `comps` per `compSig G S'` equivalence class. -/
@[expose] def keepPerSig (G : Graph) (S' : List ℕ) (comps : List (List ℕ)) (cap : ℕ) :
    List (List ℕ) :=
  (comps.zipIdx.filter fun p =>
    decide (((comps.take p.2).countP fun C' => compSig G S' C' == compSig G S' p.1) < cap)).map
    Prod.fst

/-- Relabel a vertex list `V'` and its induced subgraph of `G` canonically to `0 .. V'.length - 1`
so that the encoded graph size depends only on `V'.length`. -/
@[expose] def relabelInduced (G : Graph) (V' : List ℕ) : Graph :=
  ⟨List.range V'.length,
    (List.range V'.length).flatMap fun i =>
      ((List.range V'.length).filter fun j =>
        G.adjBool (V'.getD i 0) (V'.getD j 0)).map fun j => (i, j)⟩

/-- **FO Kernel** (`lem:FOkernel`): keep `S'` and at most `q` components per signature, then
relabel canonically to `0 .. N' - 1`. -/
@[expose] def foKernel (G : Graph) (S : List ℕ) (q : ℕ) : Graph :=
  let S' := sepVerts G S
  let V' := S' ++ (keepPerSig G S' (components G S) q).flatten
  relabelInduced G V'

/-- **MSO Kernel** (`lem:MSOkernel`): keep `S'` and at most `min (2^(k*q₂)*q₁) |V|` components
per signature, then relabel canonically to `0 .. N' - 1`. -/
@[expose] def msoKernel (G : Graph) (S : List ℕ) (k q₁ q₂ : ℕ) : Graph :=
  let S' := sepVerts G S
  let cap := min (2 ^ (k * q₂) * q₁) G.distinctVertices.length
  let V' := S' ++ (keepPerSig G S' (components G S) cap).flatten
  relabelInduced G V'

theorem mem_foModelChecking_iff (x : ModelCheckInstance) :
    x ∈ FOModelChecking ↔ x.formula.isFO = true ∧ ModelsGraph x.graph.induced x.formula.toMSO :=
  Iff.rfl
theorem mem_msoModelChecking_iff (x : ModelCheckInstance) :
    x ∈ MSOModelChecking ↔ ModelsGraph x.graph.induced x.formula.toMSO := Iff.rfl
theorem encModelCheckInstance_apply (x : ModelCheckInstance) :
    encModelCheckInstance x =
      encPair encGraph (encPair (encList encNat) encPrenexMSO) (x.graph, (x.sep, x.formula)) := rfl
theorem remVerts_eq (G : Graph) (S : List ℕ) :
    remVerts G S = G.distinctVertices.filter (fun v => !(v ∈ S)) := rfl
theorem sepVerts_eq (G : Graph) (S : List ℕ) :
    sepVerts G S = G.distinctVertices.filter (fun v => decide (v ∈ S)) := rfl
theorem reachStep_eq (G : Graph) (R C : List ℕ) :
    reachStep G R C = R.filter (fun v => decide (v ∈ C) || C.any fun w => G.adjBool w v) := rfl
theorem reachFrom_eq (G : Graph) (R : List ℕ) (u : ℕ) :
    reachFrom G R u =
      (List.range R.length).foldl (fun C _ => reachStep G R C) (R.filter fun v => v == u) := rfl
theorem components_eq (G : Graph) (S : List ℕ) :
    components G S = let R := remVerts G S
      (R.filter fun u => (reachFrom G R u).head? == some u).map (reachFrom G R) := rfl
theorem sepBudget_eq (G : Graph) (S : List ℕ) :
    sepBudget G S =
      (sepVerts G S).length + (components G S).foldl (fun m C => max m C.length) 0 := rfl
theorem compSig_eq (G : Graph) (S' C : List ℕ) :
    compSig G S' C = C.map fun u => (S'.map (G.adjBool u), C.map (G.adjBool u)) := rfl
theorem keepPerSig_eq (G : Graph) (S' : List ℕ) (comps : List (List ℕ)) (cap : ℕ) :
    keepPerSig G S' comps cap = (comps.zipIdx.filter fun p =>
      decide (((comps.take p.2).countP fun C' => compSig G S' C' == compSig G S' p.1) < cap)).map
      Prod.fst := rfl
theorem relabelInduced_eq (G : Graph) (V' : List ℕ) :
    relabelInduced G V' = ⟨List.range V'.length,
      (List.range V'.length).flatMap fun i =>
        ((List.range V'.length).filter fun j =>
          G.adjBool (V'.getD i 0) (V'.getD j 0)).map fun j => (i, j)⟩ := rfl
theorem foKernel_eq (G : Graph) (S : List ℕ) (q : ℕ) :
    foKernel G S q =
      let S' := sepVerts G S
      relabelInduced G (S' ++ (keepPerSig G S' (components G S) q).flatten) := rfl
theorem msoKernel_eq (G : Graph) (S : List ℕ) (k q₁ q₂ : ℕ) :
    msoKernel G S k q₁ q₂ =
      let S' := sepVerts G S
      let cap := min (2 ^ (k * q₂) * q₁) G.distinctVertices.length
      relabelInduced G (S' ++ (keepPerSig G S' (components G S) cap).flatten) := rfl

/-! ### Structural Properties of `components` and `relabelInduced` -/

/-- `relabelInduced G V'` is isomorphic to `G.induced` restricted to `V'` whenever `V'` is
`Nodup` and a subset of `G.vertices`. -/
theorem relabelInduced_iso (G : Graph) (V' : List ℕ) (hnd : V'.Nodup)
    (_hsub : ∀ v ∈ V', v ∈ G.vertices) :
    Nonempty ((relabelInduced G V').induced ≃g G.toSimpleGraph.induce {v | v ∈ V'}) := by
  classical
  have hmem_range : ∀ x : ℕ, x ∈ (relabelInduced G V').vertices ↔ x < V'.length := by
    intro x; simp [relabelInduced, List.mem_range]
  let toF : {x // x ∈ (relabelInduced G V').vertices} → {v // v ∈ V'} :=
    fun x => ⟨V'[x.1]'((hmem_range x.1).mp x.2), List.getElem_mem _⟩
  let invF : {v // v ∈ V'} → {x // x ∈ (relabelInduced G V').vertices} :=
    fun v => ⟨V'.idxOf v.1, (hmem_range _).mpr (List.idxOf_lt_length_iff.mpr v.2)⟩
  have hleft : Function.LeftInverse invF toF := by
    intro ⟨i, hi⟩
    have hilt : i < V'.length := (hmem_range i).mp hi
    apply Subtype.ext
    simp only [invF, toF, List.Nodup.idxOf_getElem hnd i hilt]
  have hright : Function.RightInverse invF toF := by
    intro ⟨v, hv⟩
    apply Subtype.ext
    simp only [toF, invF, List.getElem_idxOf]
  have hmap : ∀ (a b : {x // x ∈ (relabelInduced G V').vertices}),
      (relabelInduced G V').induced.Adj a b ↔
        (G.toSimpleGraph.induce {v | v ∈ V'}).Adj (toF a) (toF b) := by
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hilt : i < V'.length := (hmem_range i).mp hi
    have hjlt : j < V'.length := (hmem_range j).mp hj
    simp only [Graph.induced_adj, Graph.toSimpleGraph_adj, SimpleGraph.induce_adj, toF]
    have hmem_edge : ∀ u w, (u, w) ∈ (relabelInduced G V').edges ↔
        u < V'.length ∧ w < V'.length ∧ G.toSimpleGraph.Adj (V'.getD u 0) (V'.getD w 0) := by
      intro u w
      simp only [relabelInduced, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
        Prod.mk.injEq, Graph.adjBool_eq_true_iff]
      constructor
      · rintro ⟨u', hu', w', ⟨hw', hadj⟩, rfl, rfl⟩
        exact ⟨hu', hw', hadj⟩
      · rintro ⟨hu', hw', hadj⟩
        exact ⟨u, hu', w, ⟨hw', hadj⟩, rfl, rfl⟩
    rw [hmem_edge, hmem_edge]
    have hgetD : ∀ (i : ℕ) (hi : i < V'.length), V'.getD i 0 = V'[i]'hi := fun i hi => by
      simp [List.getD, hi]
    constructor
    · rintro ⟨hne, ⟨_, _, hadj⟩ | ⟨_, _, hadj⟩⟩
      · rwa [hgetD i hilt, hgetD j hjlt] at hadj
      · rw [hgetD j hjlt, hgetD i hilt] at hadj
        exact hadj.symm
    · intro hadj
      have hne : i ≠ j := by
        intro heq; subst heq; exact G.toSimpleGraph.loopless.irrefl _ hadj
      refine ⟨hne, Or.inl ⟨hilt, hjlt, ?_⟩⟩
      rwa [hgetD i hilt, hgetD j hjlt]
  exact ⟨RelIso.mk ⟨toF, invF, hleft, hright⟩ (fun {a b} => (hmap a b).symm)⟩

private def graphIsoToTripletIso {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) : Triplet.Iso (Triplet.ofGraph G₁) (Triplet.ofGraph G₂) :=
  ⟨e, fun _ => rfl, fun _ => rfl⟩

private theorem mem_zipIdx_iff_local {α : Type*} {l : List α} {p : α × ℕ} :
    p ∈ l.zipIdx ↔ ∃ h : p.2 < l.length, l[p.2]'h = p.1 := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, heq⟩
    have hlt : i < l.length := by simpa using hi
    have hgi : l.zipIdx[i]'hi = (l[i]'hlt, i) := by simp
    rw [hgi] at heq
    have h2 : i = p.2 := congrArg Prod.snd heq
    subst h2
    exact ⟨hlt, congrArg Prod.fst heq⟩
  · rintro ⟨hlt, h1⟩
    exact ⟨p.2, by simpa using hlt, by simp [h1]⟩

private theorem mem_of_mem_zipIdx_local {α : Type*} {l : List α} {p : α × ℕ}
    (hp : p ∈ l.zipIdx) : p.1 ∈ l := by
  obtain ⟨hlt, h1⟩ := mem_zipIdx_iff_local.mp hp
  exact h1 ▸ List.getElem_mem hlt

private theorem nodup_zipIdx_local {α : Type*} (l : List α) : l.zipIdx.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  have hi' : i < l.length := by simpa using hi
  have hj' : j < l.length := by simpa using hj
  have h1 : l.zipIdx[i]'hi = (l[i]'hi', i) := by simp
  have h2 : l.zipIdx[j]'hj = (l[j]'hj', j) := by simp
  dsimp only at heq
  rw [h1, h2] at heq
  exact Fin.ext (congrArg Prod.snd heq)

private theorem filter_sublist_of_imp {α : Type*} {p q : α → Bool}
    (h : ∀ x, p x = true → q x = true) (l : List α) :
    (l.filter p).Sublist (l.filter q) := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.filter_cons]
    cases hp : p a
    · cases hq : q a
      · exact ih
      · exact List.Sublist.cons a ih
    · rw [h a hp]
      exact List.Sublist.cons_cons a ih

private theorem countP_le_of_sublist {α : Type*} {l₁ l₂ : List α} (h : l₁.Sublist l₂)
    (p : α → Bool) : l₁.countP p ≤ l₂.countP p := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  exact (h.filter p).length_le

private theorem sepVerts_length_eq_card (G : Graph) (S : List ℕ) :
    (sepVerts G S).length = Nat.card ({v : {u // u ∈ G.vertices} | v.1 ∈ S}) := by
  classical
  have hS_nd : (sepVerts G S).Nodup := G.nodup_distinctVertices.filter _
  have h1 : (sepVerts G S).toFinset.card = (sepVerts G S).length :=
    List.toFinset_card_of_nodup hS_nd
  rw [← h1, Nat.card_eq_fintype_card]
  symm
  let f : ({v : {u // u ∈ G.vertices} | v.1 ∈ S}) → (sepVerts G S).toFinset :=
    fun x => ⟨x.1.1, by
      have hx : x.1.1 ∈ S := x.2
      simp [sepVerts, G.mem_distinctVertices.mpr x.1.2, hx]⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      have hab' : a.1.1 = b.1.1 := by
        have := congrArg Subtype.val hab; simpa [f] using this
      exact Subtype.ext (Subtype.ext hab')
    · rintro ⟨v, hv⟩
      simp only [List.mem_toFinset, sepVerts, List.mem_filter, decide_eq_true_eq] at hv
      exact ⟨⟨⟨v, G.mem_distinctVertices.mp hv.1⟩, hv.2⟩, rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective f hbij)).trans (Fintype.card_coe _)

/-- Helper: `reachStep G R C` is always a sublist of `R`. -/
private theorem reachStep_sublist (G : Graph) (R C : List ℕ) : (reachStep G R C).Sublist R :=
  List.filter_sublist

/-- Helper: `reachFrom G R u` is a sublist of `R`. -/
private theorem reachFrom_sublist (G : Graph) (R : List ℕ) (u : ℕ) :
    (reachFrom G R u).Sublist R := by
  unfold reachFrom
  suffices ∀ (k : ℕ) (C : List ℕ), C.Sublist R →
      ((List.range k).foldl (fun acc _ => reachStep G R acc) C).Sublist R from
    this R.length _ List.filter_sublist
  intro k
  induction k with
  | zero => intro C hC; exact hC
  | succ k ih =>
    intro C _
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact reachStep_sublist G R _

/-- Helper: reachability in `G[R]` in at most `k` steps characterizes the `k`-th iterate of
`reachStep`. -/
private theorem mem_reachStep_iter_iff (G : Graph) (R : List ℕ) (u : ℕ) (hu : u ∈ R) :
    ∀ (k : ℕ) (v : ℕ),
      v ∈ (List.range k).foldl (fun acc _ => reachStep G R acc) (R.filter fun w => w == u) ↔
        ∃ (hv : v ∈ R) (p : (G.toSimpleGraph.induce {w | w ∈ R}).Walk ⟨u, hu⟩ ⟨v, hv⟩),
          p.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro v
    simp only [List.range_zero, List.foldl_nil, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨hv, rfl⟩
      exact ⟨hv, SimpleGraph.Walk.nil, le_rfl⟩
    · rintro ⟨hv, p, hp⟩
      have hlen : p.length = 0 := Nat.eq_zero_of_le_zero hp
      have heq : (⟨u, hu⟩ : {w // w ∈ R}) = ⟨v, hv⟩ := SimpleGraph.Walk.eq_of_length_eq_zero hlen
      exact ⟨hv, (Subtype.mk.inj heq).symm⟩
  | succ k ih =>
    intro v
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [reachStep, List.mem_filter, Bool.or_eq_true, List.any_eq_true,
      Graph.adjBool_eq_true_iff]
    constructor
    · rintro ⟨hv, hmem | ⟨w, hw, hadj⟩⟩
      · obtain ⟨_, p, hp⟩ := (ih v).mp (of_decide_eq_true hmem)
        exact ⟨hv, p, hp.trans (Nat.le_succ k)⟩
      · obtain ⟨hwR, p, hp⟩ := (ih w).mp hw
        refine ⟨hv, p.concat (show (G.toSimpleGraph.induce {x | x ∈ R}).Adj ⟨w, hwR⟩ ⟨v, hv⟩
          from hadj), ?_⟩
        rw [SimpleGraph.Walk.length_concat]
        omega
    · rintro ⟨hv, p, hp⟩
      refine ⟨hv, ?_⟩
      cases hlen : p.length with
      | zero =>
        left
        have heq : (⟨u, hu⟩ : {w // w ∈ R}) = ⟨v, hv⟩ :=
          SimpleGraph.Walk.eq_of_length_eq_zero hlen
        have hvu : v = u := (Subtype.mk.inj heq).symm
        rw [hvu]
        exact decide_eq_true ((ih u).mpr ⟨hu, SimpleGraph.Walk.nil, Nat.zero_le k⟩)
      | succ m =>
        have hm : m ≤ k := by omega
        -- Split off the last edge of `p` via `p.reverse`:
        cases hrev : p.reverse with
        | nil =>
          have := congrArg SimpleGraph.Walk.length hrev
          simp [hlen] at this
        | @cons _ w _ hadj_rev q =>
          right
          have hq_len : q.length = m := by
            have := congrArg SimpleGraph.Walk.length hrev
            simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
            omega
          refine ⟨w.1, (ih w.1).mpr ⟨w.2, q.reverse, by simpa [hq_len] using hm⟩, hadj_rev.symm⟩

/-- Exact reachability characterization of `reachFrom G R u` for `u ∈ R`:
`v ∈ reachFrom G R u` iff `v ∈ R` and `u, v` are in the same connected component of `G[R]`. -/
theorem mem_reachFrom_iff (G : Graph) (R : List ℕ) (hR : R.Nodup) {u : ℕ} (hu : u ∈ R)
    {v : ℕ} :
    v ∈ reachFrom G R u ↔
      ∃ hv : v ∈ R, (G.toSimpleGraph.induce {w | w ∈ R}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  unfold reachFrom
  rw [mem_reachStep_iter_iff G R u hu R.length v]
  constructor
  · rintro ⟨hv, p, -⟩
    exact ⟨hv, ⟨p⟩⟩
  · rintro ⟨hv, ⟨p⟩⟩
    classical
    have hpath := p.toPath
    have hnd := hpath.2.support_nodup
    have hnd_val : (hpath.1.support.map Subtype.val).Nodup := hnd.map Subtype.val_injective
    have hsub_fin : (hpath.1.support.map Subtype.val).toFinset ⊆ R.toFinset := by
      intro w hw
      simp only [List.mem_toFinset, List.mem_map] at hw ⊢
      obtain ⟨x, _, rfl⟩ := hw
      exact x.2
    have hle : (hpath.1.support.map Subtype.val).length ≤ R.length := by
      rw [← List.toFinset_card_of_nodup hnd_val, ← List.toFinset_card_of_nodup hR]
      exact Finset.card_le_card hsub_fin
    simp only [List.length_map, SimpleGraph.Walk.length_support] at hle
    exact ⟨hv, hpath.1, by omega⟩

/-- `u ∈ reachFrom G R u` whenever `u ∈ R`. -/
theorem self_mem_reachFrom (G : Graph) (R : List ℕ) (hR : R.Nodup) {u : ℕ} (hu : u ∈ R) :
    u ∈ reachFrom G R u :=
  (mem_reachFrom_iff G R hR hu).mpr ⟨hu, SimpleGraph.Reachable.refl _⟩

/-- Helper: two sublists of a `Nodup` list with identical membership are equal. -/
private theorem eq_of_sublist_of_mem_iff {α : Type*} {R l₁ l₂ : List α} (hR : R.Nodup)
    (h1 : l₁.Sublist R) (h2 : l₂.Sublist R) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction R generalizing l₁ l₂ with
  | nil =>
    rw [List.sublist_nil.mp h1, List.sublist_nil.mp h2]
  | cons a rs ih =>
    have hrs : rs.Nodup := (List.nodup_cons.mp hR).2
    have ha_not : a ∉ rs := (List.nodup_cons.mp hR).1
    cases h1 with
    | cons _ h1' =>
      cases h2 with
      | cons _ h2' =>
        exact ih hrs h1' h2' hmem
      | cons_cons _ h2' =>
        exfalso
        have : a ∈ l₁ := (hmem a).mpr (by simp)
        exact ha_not (h1'.subset this)
    | cons_cons _ h1' =>
      cases h2 with
      | cons _ h2' =>
        exfalso
        have : a ∈ l₂ := (hmem a).mp (by simp)
        exact ha_not (h2'.subset this)
      | cons_cons _ h2' =>
        congr 1
        refine ih hrs h1' h2' fun x => ?_
        by_cases hxa : x = a
        · subst hxa
          exact ⟨fun hx => (ha_not (h1'.subset hx)).elim, fun hx => (ha_not (h2'.subset hx)).elim⟩
        · have := hmem x
          simpa [List.mem_cons, hxa] using this

/-- `reachFrom G R u = reachFrom G R v` whenever `v ∈ reachFrom G R u`. -/
theorem reachFrom_eq_of_mem (G : Graph) (R : List ℕ) (hR : R.Nodup) {u v : ℕ} (hu : u ∈ R)
    (hvu : v ∈ reachFrom G R u) : reachFrom G R u = reachFrom G R v := by
  obtain ⟨hv, hreach⟩ := (mem_reachFrom_iff G R hR hu).mp hvu
  refine eq_of_sublist_of_mem_iff hR (reachFrom_sublist G R u) (reachFrom_sublist G R v) fun x => ?_
  rw [mem_reachFrom_iff G R hR hu, mem_reachFrom_iff G R hR hv]
  exact ⟨fun ⟨hx, hr⟩ => ⟨hx, hreach.symm.trans hr⟩, fun ⟨hx, hr⟩ => ⟨hx, hreach.trans hr⟩⟩

/-- Every element of `components G S` is a nonempty `Nodup` sublist of `remVerts G S`. -/
theorem components_mem_props (G : Graph) (S : List ℕ) {C : List ℕ} (hC : C ∈ components G S) :
    C.Sublist (remVerts G S) ∧ C.Nodup ∧ C ≠ [] ∧
      (∀ u ∈ C, ∀ v ∈ remVerts G S, G.toSimpleGraph.Adj u v → v ∈ C) ∧
      (∀ u ∈ C, C = reachFrom G (remVerts G S) u) := by
  have hR_nd : (remVerts G S).Nodup := G.nodup_distinctVertices.filter _
  simp only [components, List.mem_map, List.mem_filter, beq_iff_eq] at hC
  obtain ⟨r, ⟨hrR, hrHead⟩, rfl⟩ := hC
  have hsub := reachFrom_sublist G (remVerts G S) r
  have hnd : (reachFrom G (remVerts G S) r).Nodup := hR_nd.sublist hsub
  have hr_in : r ∈ reachFrom G (remVerts G S) r := self_mem_reachFrom G _ hR_nd hrR
  have hne : reachFrom G (remVerts G S) r ≠ [] := List.ne_nil_of_mem hr_in
  have hclosed : ∀ u ∈ reachFrom G (remVerts G S) r, ∀ v ∈ remVerts G S,
      G.toSimpleGraph.Adj u v → v ∈ reachFrom G (remVerts G S) r := by
    intro u hu v hv hadj
    obtain ⟨huR, hru⟩ := (mem_reachFrom_iff G _ hR_nd hrR).mp hu
    exact (mem_reachFrom_iff G _ hR_nd hrR).mpr
      ⟨hv, hru.trans (SimpleGraph.Adj.reachable hadj)⟩
  have hrep : ∀ u ∈ reachFrom G (remVerts G S) r,
      reachFrom G (remVerts G S) r = reachFrom G (remVerts G S) u := by
    intro u hu
    obtain ⟨huR, hru⟩ := (mem_reachFrom_iff G _ hR_nd hrR).mp hu
    refine eq_of_sublist_of_mem_iff hR_nd hsub (reachFrom_sublist G _ u) fun x => ?_
    rw [mem_reachFrom_iff G _ hR_nd hrR, mem_reachFrom_iff G _ hR_nd huR]
    exact ⟨fun ⟨hx, hr⟩ => ⟨hx, hru.symm.trans hr⟩, fun ⟨hx, hr⟩ => ⟨hx, hru.trans hr⟩⟩
  exact ⟨hsub, hnd, hne, hclosed, hrep⟩

/-- `components G S` is `Nodup` and its elements are pairwise disjoint and cover `remVerts G S`. -/
theorem components_partition (G : Graph) (S : List ℕ) :
    (components G S).Nodup ∧
    (components G S).Pairwise (fun C₁ C₂ => ∀ x, x ∈ C₁ → x ∉ C₂) ∧
    (∀ u ∈ remVerts G S, ∃ C ∈ components G S, u ∈ C) := by
  have hR_nd : (remVerts G S).Nodup := G.nodup_distinctVertices.filter _
  have hrep_eq : ∀ u ∈ remVerts G S, ∀ v ∈ reachFrom G (remVerts G S) u,
      reachFrom G (remVerts G S) u = reachFrom G (remVerts G S) v := by
    intro u hu v hv
    obtain ⟨hvR, huv⟩ := (mem_reachFrom_iff G _ hR_nd hu).mp hv
    refine eq_of_sublist_of_mem_iff hR_nd (reachFrom_sublist G _ u) (reachFrom_sublist G _ v)
      fun x => ?_
    rw [mem_reachFrom_iff G _ hR_nd hu, mem_reachFrom_iff G _ hR_nd hvR]
    exact ⟨fun ⟨hx, hr⟩ => ⟨hx, huv.symm.trans hr⟩, fun ⟨hx, hr⟩ => ⟨hx, huv.trans hr⟩⟩
  have hhead_uniq : ∀ u ∈ remVerts G S, ∃ r ∈ remVerts G S,
      (reachFrom G (remVerts G S) r).head? = some r ∧ u ∈ reachFrom G (remVerts G S) r := by
    intro u hu
    have hne : reachFrom G (remVerts G S) u ≠ [] :=
      List.ne_nil_of_mem (self_mem_reachFrom G _ hR_nd hu)
    cases hh : (reachFrom G (remVerts G S) u).head? with
    | none => simp only [List.head?_eq_none_iff] at hh; exact (hne hh).elim
    | some r =>
      have hr_mem : r ∈ reachFrom G (remVerts G S) u := List.mem_of_head? hh
      have hrR : r ∈ remVerts G S := (reachFrom_sublist G _ u).subset hr_mem
      have heq := hrep_eq u hu r hr_mem
      exact ⟨r, hrR, by rw [← heq]; exact hh, by rw [← heq]; exact self_mem_reachFrom G _ hR_nd hu⟩
  have hnodup_reps :
      ((remVerts G S).filter fun u => (reachFrom G (remVerts G S) u).head? == some u).Nodup :=
    hR_nd.filter _
  have hinj : Set.InjOn (reachFrom G (remVerts G S))
      {u | u ∈ (remVerts G S).filter fun u => (reachFrom G (remVerts G S) u).head? == some u} := by
    intro a ha b hb hab
    simp only [Set.mem_ofPred_eq, List.mem_filter, beq_iff_eq] at ha hb
    have h1 := ha.2
    rw [hab, hb.2] at h1
    exact (Option.some.inj h1).symm
  have hnd : (components G S).Nodup := by
    unfold components
    exact List.Nodup.map_on (fun a ha b hb hab => hinj ha hb hab) hnodup_reps
  have hpw : (components G S).Pairwise (fun C₁ C₂ => ∀ x, x ∈ C₁ → x ∉ C₂) := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    intro x hx1 hx2
    have h1 := components_mem_props G S (List.getElem_mem hi)
    have h2 := components_mem_props G S (List.getElem_mem hj)
    have heq : (components G S)[i]'hi = (components G S)[j]'hj :=
      (h1.2.2.2.2 x hx1).trans (h2.2.2.2.2 x hx2).symm
    exact absurd ((List.Nodup.getElem_inj_iff hnd).mp heq) (Nat.ne_of_lt hij)
  have hcov : ∀ u ∈ remVerts G S, ∃ C ∈ components G S, u ∈ C := by
    intro u hu
    obtain ⟨r, hrR, hrh, hur⟩ := hhead_uniq u hu
    refine ⟨reachFrom G (remVerts G S) r, ?_, hur⟩
    simp only [components, List.mem_map, List.mem_filter, beq_iff_eq]
    exact ⟨r, ⟨hrR, hrh⟩, rfl⟩
  exact ⟨hnd, hpw, hcov⟩

/-- If `ValidSeparator G S k`, then `(sepVerts G S).length + C.length ≤ k` for every
`C ∈ components G S`. -/
theorem components_size_le_of_validSeparator {G : Graph} {S : List ℕ} {k : ℕ}
    (hvalid : ValidSeparator G S k) {C : List ℕ} (hC : C ∈ components G S) :
    (sepVerts G S).length + C.length ≤ k := by
  classical
  obtain ⟨hsub, hnd, hne, hclosed, hrep⟩ := components_mem_props G S hC
  have hS_nd : (sepVerts G S).Nodup := G.nodup_distinctVertices.filter _
  -- Lift `sepVerts` and `C` to subsets of `{v // v ∈ G.vertices}`.
  let Sset : Set {v // v ∈ G.vertices} := {v | v.1 ∈ S}
  have hScard : (sepVerts G S).length = Nat.card Sset := sepVerts_length_eq_card G S
  -- Pick a representative `r ∈ C`, show `C` embeds into the connected component of `r` in `G - S`!
  obtain ⟨r, hrC⟩ := List.exists_mem_of_ne_nil C hne
  have hrR : r ∈ remVerts G S := hsub.subset hrC
  have hrV : r ∈ G.vertices := G.mem_distinctVertices.mp (List.mem_filter.mp hrR).1
  have hrNotS : (⟨r, hrV⟩ : {v // v ∈ G.vertices}) ∉ Sset := by
    have := (List.mem_filter.mp hrR).2
    simpa [Sset] using this
  let compR := (G.induced.induce Ssetᶜ).connectedComponentMk ⟨⟨r, hrV⟩, hrNotS⟩
  have hCcard : C.length ≤ compR.supp.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have h1 : C.toFinset.card = C.length := List.toFinset_card_of_nodup hnd
    rw [← h1, ← Fintype.card_coe]
    refine Fintype.card_le_of_injective
      (fun (x : C.toFinset) =>
        let hxR : x.1 ∈ remVerts G S := hsub.subset (List.mem_toFinset.mp x.2)
        let hxV : x.1 ∈ G.vertices := G.mem_distinctVertices.mp (List.mem_filter.mp hxR).1
        let hxNotS : (⟨x.1, hxV⟩ : {v // v ∈ G.vertices}) ∉ Sset := by
          have := (List.mem_filter.mp hxR).2; simpa [Sset] using this
        (⟨⟨⟨x.1, hxV⟩, hxNotS⟩, by
          have hmem : x.1 ∈ reachFrom G (remVerts G S) r := by
            rw [← hrep r hrC]; exact List.mem_toFinset.mp x.2
          obtain ⟨_, ⟨p⟩⟩ := (mem_reachFrom_iff G _ (G.nodup_distinctVertices.filter _) hrR).mp hmem
          -- Lift walk `p` in `G[R]` to walk in `G.induced.induce Ssetᶜ`!
          have hreach : (G.induced.induce Ssetᶜ).Reachable
              ⟨⟨r, hrV⟩, hrNotS⟩ ⟨⟨x.1, hxV⟩, hxNotS⟩ := by
            let hom : (G.toSimpleGraph.induce {w | w ∈ remVerts G S}).Hom
                (G.induced.induce Ssetᶜ) :=
              { toFun := fun w => ⟨⟨w.1, G.mem_distinctVertices.mp (List.mem_filter.mp w.2).1⟩,
                  by have := (List.mem_filter.mp w.2).2; simpa [Sset] using this⟩,
                map_rel' := fun {a b} hab => hab }
            exact ⟨p.map hom⟩
          exact SimpleGraph.ConnectedComponent.eq.mpr hreach.symm⟩ : compR.supp))
      (fun a b hab => by
        apply Subtype.ext
        exact congrArg (fun z => z.1.1.1) hab)
  have hbound : Sset.ncard + compR.supp.ncard ≤ k := (hvalid.2.2 compR).2
  rw [← Nat.card_coe_set_eq] at hbound
  omega

/-- **Lemma `lem:FOkernel` (Size bound)**: for any `ValidSeparator G S k` and `q : ℕ`,
`(foKernel G S q).vertices.length ≤ k + 2 ^ (k ^ 2) * q * k`
(and in fact `≤ k + 2 ^ (k ^ 2) * q * (k - (sepVerts G S).length)`). -/
theorem foKernel_size_le {G : Graph} {S : List ℕ} {k : ℕ} (hvalid : ValidSeparator G S k)
    (q : ℕ) :
    (foKernel G S q).vertices.length ≤ k + 2 ^ (k ^ 2) * q * k := by
  classical
  let S' := sepVerts G S
  let comps := components G S
  let kept := keepPerSig G S' comps q
  have hlen : (foKernel G S q).vertices.length = S'.length + kept.flatten.length := by
    simp [foKernel, relabelInduced, S', comps, kept]
  rw [hlen]
  have hS'_le : S'.length ≤ k := by
    have hScard := sepVerts_length_eq_card G S
    rw [Nat.card_coe_set_eq] at hScard
    exact hScard ▸ hvalid.2.1
  -- Each kept component has `length ≤ k`, and each signature occurs at most `q` times in `kept`,
  -- while there are at most `2 ^ (k ^ 2)` distinct signatures (`card_componentSig_le`)!
  have hkept_sub : ∀ C ∈ kept, C ∈ comps := by
    intro C hC
    simp only [kept, keepPerSig, List.mem_map, List.mem_filter, Prod.exists] at hC
    obtain ⟨C', idx, ⟨hmem, -⟩, rfl⟩ := hC
    exact mem_of_mem_zipIdx_local hmem
  have hkept_flat : kept.flatten.length ≤ kept.length * k := by
    rw [List.length_flatten]
    calc (kept.map List.length).sum
        ≤ (kept.map fun _ => k).sum := by
          refine List.sum_le_sum fun C hC => ?_
          have := components_size_le_of_validSeparator hvalid (hkept_sub C hC)
          omega
      _ = kept.length * k := by simp [List.sum_replicate, smul_eq_mul]
  -- Count `kept.length` by grouping over `sigs := kept.toFinset.image (compSig G S')`!
  let sigOf := compSig G S'
  have hkept_nd : kept.Nodup := by
    have hcomp_nd := (components_partition G S).1
    have hzip_nd : comps.zipIdx.Nodup := nodup_zipIdx_local comps
    -- `map Prod.fst` on a filtered `zipIdx` of a `Nodup` list is `Nodup`!
    refine List.Nodup.map_on ?_ (hzip_nd.filter _)
    intro a ha b hb hab
    simp only [List.mem_filter] at ha hb
    obtain ⟨ha_lt, ha_eq⟩ := mem_zipIdx_iff_local.mp ha.1
    obtain ⟨hb_lt, hb_eq⟩ := mem_zipIdx_iff_local.mp hb.1
    have heq : comps[a.2]'ha_lt = comps[b.2]'hb_lt := by
      rw [ha_eq, hb_eq, hab]
    have hidx := (List.Nodup.getElem_inj_iff hcomp_nd).mp heq
    exact Prod.ext hab hidx
  have hper_sig : ∀ sig, (kept.filter fun C => sigOf C == sig).length ≤ q := by
    intro sig
    by_cases h0 : (kept.filter fun C => sigOf C == sig).length = 0
    · omega
    let filt := (comps.zipIdx.filter fun p =>
      decide (((comps.take p.2).countP fun C' => sigOf C' == sigOf p.1) < q) &&
        (sigOf p.1 == sig))
    have hfilt_len : filt.length = (kept.filter fun C => sigOf C == sig).length := by
      simp [filt, kept, keepPerSig, sigOf, List.filter_map, Function.comp_def, List.length_map,
        List.filter_filter, Bool.and_comm]
    rw [← hfilt_len]
    -- Prove by reverse induction on `l` that filtered same-sig entries have length `≤ q`.
    have hgen : ∀ (l : List (List ℕ)),
        (l.zipIdx.filter fun p =>
          decide (((l.take p.2).countP fun C' => sigOf C' == sigOf p.1) < q) &&
            (sigOf p.1 == sig)).length ≤ q := by
      intro l
      induction l using List.reverseRecOn with
      | nil => simp
      | append_singleton xs x ih =>
        have hzip : (xs ++ [x]).zipIdx = xs.zipIdx ++ [(x, xs.length)] := by
          simp [List.zipIdx_append]
        rw [hzip, List.filter_append, List.length_append]
        have hpre : ∀ p ∈ xs.zipIdx,
            ((xs ++ [x]).take p.2) = xs.take p.2 := by
          intro p hp
          have hlt : p.2 < xs.length := (mem_zipIdx_iff_local.mp hp).1
          exact List.take_append_of_le_length hlt.le
        have hxs_eq : (xs.zipIdx.filter fun p =>
            decide ((((xs ++ [x]).take p.2).countP fun C' => sigOf C' == sigOf p.1) < q) &&
              (sigOf p.1 == sig)) =
            (xs.zipIdx.filter fun p =>
              decide (((xs.take p.2).countP fun C' => sigOf C' == sigOf p.1) < q) &&
                (sigOf p.1 == sig)) := by
          refine List.filter_congr fun p hp => ?_
          rw [hpre p hp]
        rw [hxs_eq]
        simp only [List.filter_cons, List.filter_nil]
        split_ifs with hlast
        · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hlast
          have htake_all : (xs ++ [x]).take xs.length = xs := by simp
          rw [htake_all, hlast.2] at hlast
          have hle_count : (xs.zipIdx.filter fun p =>
              decide (((xs.take p.2).countP fun C' => sigOf C' == sigOf p.1) < q) &&
                (sigOf p.1 == sig)).length ≤ xs.countP (fun C' => sigOf C' == sig) := by
            have h1 : (xs.zipIdx.filter fun p =>
                decide (((xs.take p.2).countP fun C' => sigOf C' == sigOf p.1) < q) &&
                  (sigOf p.1 == sig)).length ≤
                (xs.zipIdx.filter fun p => sigOf p.1 == sig).length :=
              (filter_sublist_of_imp (fun p hp => (Bool.and_eq_true _ _).mp hp |>.2) _).length_le
            have h2 : (xs.zipIdx.filter fun p => sigOf p.1 == sig).length =
                xs.countP (fun C' => sigOf C' == sig) := by
              rw [List.countP_eq_length_filter]
              have hmap : xs.zipIdx.map Prod.fst = xs := by simp
              conv_rhs => rw [← hmap]
              rw [List.filter_map, List.length_map]
              rfl
            omega
          simp only [List.length_singleton]
          omega
        · simp only [List.length_nil, add_zero]; exact ih
    exact hgen comps
  -- Bound distinct signatures by `2 ^ (k ^ 2)` using `card_componentSig_le`!
  have hsigs_le : (kept.toFinset.image sigOf).card ≤ 2 ^ (k ^ 2) := by
    have hsig_eq : ∀ C, compSig G S' C = componentSig G.toSimpleGraph S' C := by
      intro C
      simp only [compSig, componentSig_eq_map, List.map_inj_left]
      intro u _
      refine Prod.ext ?_ ?_ <;>
        (simp only [List.map_inj_left]; intro w _
         by_cases h : G.adjBool u w = true
         · simp [h, (Graph.adjBool_eq_true_iff G u w).mp h]
         · have hna : ¬ G.toSimpleGraph.Adj u w := by
             rw [← Graph.adjBool_eq_true_iff]; exact h
           have hbf : G.adjBool u w = false := Bool.eq_false_iff.mpr h
           simp [hbf, hna])
    have hcomp_cond : ∀ C ∈ kept.toFinset, 1 ≤ C.length ∧ S'.length + C.length ≤ k := by
      intro C hC
      have hCm := hkept_sub C (List.mem_toFinset.mp hC)
      have hne := (components_mem_props G S hCm).2.2.1
      have hsz := components_size_le_of_validSeparator hvalid hCm
      exact ⟨List.length_pos_of_ne_nil hne, hsz⟩
    have hcard := card_componentSig_le (G := G.toSimpleGraph) S' k kept.toFinset hcomp_cond
    have himg : kept.toFinset.image sigOf =
        kept.toFinset.image (componentSig G.toSimpleGraph S') := by
      ext sig; simp [sigOf, hsig_eq]
    rw [himg]; exact hcard
  have hkept_le : kept.length ≤ 2 ^ (k ^ 2) * q := by
    have h1 : kept.length = kept.toFinset.card := (List.toFinset_card_of_nodup hkept_nd).symm
    rw [h1]
    calc kept.toFinset.card
        = ∑ sig ∈ kept.toFinset.image sigOf,
            (kept.toFinset.filter fun C => sigOf C = sig).card := by
          rw [Finset.card_eq_sum_card_fiberwise (fun C hC => Finset.mem_image_of_mem sigOf hC)]
      _ ≤ ∑ _sig ∈ kept.toFinset.image sigOf, q := by
          refine Finset.sum_le_sum fun sig _ => ?_
          have hfeq : (kept.toFinset.filter fun C => sigOf C = sig).card =
              (kept.filter fun C => sigOf C == sig).length := by
            rw [← List.toFinset_card_of_nodup (hkept_nd.filter _)]
            congr 1; ext C; simp
          rw [hfeq]; exact hper_sig sig
      _ = (kept.toFinset.image sigOf).card * q := by simp
      _ ≤ 2 ^ (k ^ 2) * q := Nat.mul_le_mul_right q hsigs_le
  have hflat_le : kept.flatten.length ≤ 2 ^ (k ^ 2) * q * k :=
    hkept_flat.trans (Nat.mul_le_mul_right k hkept_le)
  omega

/-- **Lemma `lem:MSOkernel` (Size bound)**: for any `ValidSeparator G S k` and `q₁, q₂ : ℕ`,
`(msoKernel G S k q₁ q₂).vertices.length ≤ k + 2 ^ (k ^ 2 + k * q₂) * q₁ * k`. -/
theorem msoKernel_size_le {G : Graph} {S : List ℕ} {k : ℕ} (hvalid : ValidSeparator G S k)
    (q₁ q₂ : ℕ) :
    (msoKernel G S k q₁ q₂).vertices.length ≤ k + 2 ^ (k ^ 2 + k * q₂) * q₁ * k := by
  have hfo := foKernel_size_le hvalid (min (2 ^ (k * q₂) * q₁) G.distinctVertices.length)
  have hmin : min (2 ^ (k * q₂) * q₁) G.distinctVertices.length ≤ 2 ^ (k * q₂) * q₁ :=
    Nat.min_le_left _ _
  have h1 : (msoKernel G S k q₁ q₂).vertices.length =
      (foKernel G S (min (2 ^ (k * q₂) * q₁) G.distinctVertices.length)).vertices.length := rfl
  rw [h1]
  calc (foKernel G S (min (2 ^ (k * q₂) * q₁) G.distinctVertices.length)).vertices.length
      ≤ k + 2 ^ (k ^ 2) * min (2 ^ (k * q₂) * q₁) G.distinctVertices.length * k := hfo
    _ ≤ k + 2 ^ (k ^ 2) * (2 ^ (k * q₂) * q₁) * k := by gcongr
    _ = k + 2 ^ (k ^ 2 + k * q₂) * q₁ * k := by rw [pow_add]; ring

/-! ### Semantic Preservation of `foKernel` and `msoKernel` -/

/-- General component-deletion induction: if every component in `comps` not kept in `kept`
has at least `cap` distinct components in `kept` with the same `compSig`, and deleting any
single component from `cap + 1` same-type components of size `≤ k` preserves `φ`, then
`ModelsGraph (G.toSimpleGraph.induce (S' ++ kept.flatten)) φ ↔ ModelsGraph G.induced φ`. -/
private theorem kernel_models_iff_of_pumping {G : Graph} {S : List ℕ} {k cap : ℕ}
    (_hvalid : ValidSeparator G S k) (φ : MSOFormula)
    (hpump : ∀ (W : List ℕ), W.Nodup → (∀ v ∈ W, v ∈ G.vertices) →
      ∀ (C : Fin (cap + 1) → List ℕ),
        (∀ a, C a ∈ components G S) →
        (∀ a, ∀ x ∈ C a, x ∈ W) →
        (Pairwise fun a b => ∀ x, x ∈ C a → x ∉ C b) →
        (∀ a b, compSig G (sepVerts G S) (C a) = compSig G (sepVerts G S) (C b)) →
        (∀ s ∈ sepVerts G S, s ∈ W) →
        (ModelsGraph (G.toSimpleGraph.induce {v | v ∈ W}) φ ↔
          ModelsGraph (G.toSimpleGraph.induce {v | v ∈ W ∧ v ∉ C 0}) φ)) :
    ModelsGraph (foKernel G S cap).induced φ ↔ ModelsGraph G.induced φ := by
  classical
  let S' := sepVerts G S
  let comps := components G S
  let kept := keepPerSig G S' comps cap
  let dropped := (comps.zipIdx.filter fun p =>
    !decide (((comps.take p.2).countP fun C' => compSig G S' C' == compSig G S' p.1) < cap)).map
    Prod.fst
  have hpart := components_partition G S
  -- Every dropped component has `≥ cap` kept components of the same signature!
  have hdropped_cap : ∀ C ∈ dropped,
      cap ≤ (kept.filter fun C' => compSig G S' C' == compSig G S' C).length := by
    intro C hC
    simp only [dropped, List.mem_map, List.mem_filter, Prod.exists, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt] at hC
    obtain ⟨C₀, idx, ⟨hzip, hge⟩, rfl⟩ := hC
    -- Every dropped component has `≥ cap` kept components of the same signature!
    have hcount_keep : ∀ (l : List (List ℕ)) (sig : List (List Bool × List Bool)),
        (keepPerSig G S' l cap).countP (fun X => compSig G S' X == sig) =
          min cap (l.countP (fun X => compSig G S' X == sig)) := by
      intro l sig
      induction l using List.reverseRecOn with
      | nil => simp [keepPerSig]
      | append_singleton xs x ih =>
        have hzip' : (xs ++ [x]).zipIdx = xs.zipIdx ++ [(x, xs.length)] := by
          simp [List.zipIdx_append]
        have hkeep_app : keepPerSig G S' (xs ++ [x]) cap =
            keepPerSig G S' xs cap ++
              if (xs.countP fun X => compSig G S' X == compSig G S' x) < cap then [x] else [] := by
          unfold keepPerSig
          rw [hzip', List.filter_append, List.map_append]
          congr 1
          · congr 1
            refine List.filter_congr fun p hp => ?_
            have hlt : p.2 < xs.length := (mem_zipIdx_iff_local.mp hp).1
            rw [List.take_append_of_le_length hlt.le]
          · simp only [List.filter_cons, List.filter_nil]
            split_ifs with h <;> simp_all
        rw [hkeep_app, List.countP_append, ih, List.countP_append]
        by_cases hsig : (compSig G S' x == sig) = true
        · have heq : compSig G S' x = sig := beq_iff_eq.mp hsig
          rw [heq]
          simp only [List.countP_cons, List.countP_nil, zero_add]
          split_ifs with hlt
          · simp only [List.countP_cons, List.countP_nil, zero_add]
            rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
            simp [heq]
          · simp only [List.countP_nil, add_zero]
            rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
        · have hfalse : (compSig G S' x == sig) = false := Bool.eq_false_iff.mpr hsig
          simp only [List.countP_cons, List.countP_nil, hfalse, Bool.false_eq_true, ↓reduceIte,
            add_zero]
          split_ifs <;> simp [hfalse]
    have htot := hcount_keep comps (compSig G S' C₀)
    rw [List.countP_eq_length_filter] at htot
    have hle_comps : cap ≤ comps.countP (fun X => compSig G S' X == compSig G S' C₀) := by
      have hsub_take := countP_le_of_sublist (List.take_sublist idx comps)
        (fun X => compSig G S' X == compSig G S' C₀)
      omega
    dsimp only [kept]
    omega
  -- Induct on `L ⊆ dropped` (`Nodup`, disjoint from `kept`) to remove dropped components.
  have hind : ∀ (L : List (List ℕ)),
      (∀ C ∈ L, C ∈ dropped) → L.Nodup →
      (∀ C ∈ L, C ∉ kept) →
      (ModelsGraph (G.toSimpleGraph.induce {v | v ∈ S' ++ (kept ++ L).flatten}) φ ↔
        ModelsGraph (G.toSimpleGraph.induce {v | v ∈ S' ++ kept.flatten}) φ) := by
    intro L
    induction L with
    | nil => intro _ _ _; rw [List.append_nil]
    | cons C₀ L' ih =>
      intro hL_sub hL_nd hL_disj
      have hC₀_drop : C₀ ∈ dropped := hL_sub C₀ (by simp)
      have hC₀_comp : C₀ ∈ comps := by
        simp only [dropped, List.mem_map, List.mem_filter, Prod.exists] at hC₀_drop
        obtain ⟨_, idx, ⟨hzip, -⟩, rfl⟩ := hC₀_drop
        exact mem_of_mem_zipIdx_local hzip
      have hcap := hdropped_cap C₀ hC₀_drop
      let matches_list := kept.filter fun C' => compSig G S' C' == compSig G S' C₀
      have hmlen : cap ≤ matches_list.length := hcap
      -- Build `C : Fin (cap + 1) → List ℕ` with `C 0 = C₀` and `C (i+1) = matches_list[i]`!
      let Cfun : Fin (cap + 1) → List ℕ := fun a =>
        if h : a.1 = 0 then C₀ else matches_list[a.1 - 1]'(by omega)
      have hC_in : ∀ a, Cfun a ∈ comps := by
        intro a; simp only [Cfun]
        split_ifs
        · exact hC₀_comp
        · have hm : matches_list[a.1 - 1]'(by omega) ∈ matches_list := List.getElem_mem _
          have hk := (List.mem_filter.mp hm).1
          simp only [kept, keepPerSig, List.mem_map, List.mem_filter, Prod.exists] at hk
          obtain ⟨_, _, ⟨hz, -⟩, rfl⟩ := hk
          exact mem_of_mem_zipIdx_local hz
      have hW_sub : ∀ v ∈ S' ++ (kept ++ C₀ :: L').flatten, v ∈ G.vertices := by
        intro v hv
        simp only [List.mem_append, List.mem_flatten, List.mem_cons] at hv
        rcases hv with hvS | ⟨X, hX, hvX⟩
        · exact G.mem_distinctVertices.mp (List.mem_filter.mp hvS).1
        · have hX_comp : X ∈ comps := by
            rcases hX with hXk | rfl | hXL'
            · simp only [kept, keepPerSig, List.mem_map, List.mem_filter, Prod.exists] at hXk
              obtain ⟨_, _, ⟨hz, -⟩, rfl⟩ := hXk; exact mem_of_mem_zipIdx_local hz
            · exact hC₀_comp
            · have hd := hL_sub X (by simp [hXL'])
              simp only [dropped, List.mem_map, List.mem_filter, Prod.exists] at hd
              obtain ⟨_, _, ⟨hz, -⟩, rfl⟩ := hd; exact mem_of_mem_zipIdx_local hz
          have hR := (components_mem_props G S hX_comp).1.subset hvX
          exact G.mem_distinctVertices.mp (List.mem_filter.mp hR).1
      -- Show `W := S' ++ (kept ++ C₀ :: L').flatten` is `Nodup` and deleting `C₀` leaves
      -- `S' ++ (kept ++ L').flatten`!
      have hkept_in_comps : ∀ X ∈ kept, X ∈ comps := by
        intro X hX
        simp only [kept, keepPerSig, List.mem_map, List.mem_filter, Prod.exists] at hX
        obtain ⟨_, _, ⟨hz, -⟩, rfl⟩ := hX; exact mem_of_mem_zipIdx_local hz
      have hlist_nd : (kept ++ C₀ :: L').Nodup := by
        have hkept_nd : kept.Nodup := by
          refine List.Nodup.map_on ?_ ((nodup_zipIdx_local comps).filter _)
          intro a ha b hb hab
          simp only [List.mem_filter] at ha hb
          obtain ⟨ha_lt, ha_eq⟩ := mem_zipIdx_iff_local.mp ha.1
          obtain ⟨hb_lt, hb_eq⟩ := mem_zipIdx_iff_local.mp hb.1
          exact Prod.ext hab
            ((List.Nodup.getElem_inj_iff hpart.1).mp (by rw [ha_eq, hb_eq, hab]))
        exact List.nodup_append.mpr
          ⟨hkept_nd, hL_nd, fun X hXk Y hYL hXY => hL_disj X (hXY ▸ hYL) hXk⟩
      have hW_nd : (S' ++ (kept ++ C₀ :: L').flatten).Nodup := by
        have hflat_nd : (kept ++ C₀ :: L').flatten.Nodup := by
          refine List.nodup_flatten.mpr ⟨fun X hX => ?_, ?_⟩
          · have hXc : X ∈ comps := by
              simp only [List.mem_append, List.mem_cons] at hX
              rcases hX with hXk | rfl | hXL'
              · exact hkept_in_comps X hXk
              · exact hC₀_comp
              · have hd := hL_sub X (by simp [hXL'])
                simp only [dropped, List.mem_map, List.mem_filter, Prod.exists] at hd
                obtain ⟨_, _, ⟨hz, -⟩, rfl⟩ := hd; exact mem_of_mem_zipIdx_local hz
            exact (components_mem_props G S hXc).2.1
          · refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
            intro x hx1 hx2
            have hne_ij : (kept ++ C₀ :: L')[i]'hi ≠ (kept ++ C₀ :: L')[j]'hj :=
              fun h => (Nat.ne_of_lt hij) ((List.Nodup.getElem_inj_iff hlist_nd).mp h)
            have hi_c : (kept ++ C₀ :: L')[i]'hi ∈ comps := by
              have h := List.getElem_mem hi
              simp only [List.mem_append, List.mem_cons] at h
              rcases h with h1 | h1 | h1
              · exact hkept_in_comps _ h1
              · rw [h1]; exact hC₀_comp
              · have hd := hL_sub _ (List.mem_cons_of_mem _ h1)
                simp only [dropped, List.mem_map, List.mem_filter, Prod.exists] at hd
                obtain ⟨_, _, ⟨hz, -⟩, rfl⟩ := hd; exact mem_of_mem_zipIdx_local hz
            have hj_c : (kept ++ C₀ :: L')[j]'hj ∈ comps := by
              have h := List.getElem_mem hj
              simp only [List.mem_append, List.mem_cons] at h
              rcases h with h1 | h1 | h1
              · exact hkept_in_comps _ h1
              · rw [h1]; exact hC₀_comp
              · have hd := hL_sub _ (List.mem_cons_of_mem _ h1)
                simp only [dropped, List.mem_map, List.mem_filter, Prod.exists] at hd
                obtain ⟨_, _, ⟨hz, -⟩, rfl⟩ := hd; exact mem_of_mem_zipIdx_local hz
            have heq := (components_mem_props G S hi_c).2.2.2.2 x hx1 |>.trans
              ((components_mem_props G S hj_c).2.2.2.2 x hx2).symm
            exact hne_ij heq
        refine List.nodup_append.mpr
          ⟨G.nodup_distinctVertices.filter _, hflat_nd, fun v hvS w hwF hvw => ?_⟩
        subst hvw
        simp only [List.mem_flatten] at hwF
        obtain ⟨X, hX, hvX⟩ := hwF
        have hXc : X ∈ comps := by
          simp only [List.mem_append, List.mem_cons] at hX
          rcases hX with h1 | rfl | h1
          · exact hkept_in_comps X h1
          · exact hC₀_comp
          · have hd := hL_sub X (List.mem_cons_of_mem _ h1)
            simp only [dropped, List.mem_map, List.mem_filter, Prod.exists] at hd
            obtain ⟨_, _, ⟨hz, -⟩, rfl⟩ := hd; exact mem_of_mem_zipIdx_local hz
        have hvR := (components_mem_props G S hXc).1.subset hvX
        have hnotS := (List.mem_filter.mp hvR).2
        have hinS := (List.mem_filter.mp hvS).2
        have hv_in : v ∈ S := of_decide_eq_true hinS
        have hv_not : v ∉ S := by simpa using hnotS
        exact hv_not hv_in
      -- Apply `hpump`!
      have hstep := hpump (S' ++ (kept ++ C₀ :: L').flatten) hW_nd hW_sub Cfun hC_in
        (fun a x hx => by
          simp only [List.mem_append, List.mem_flatten, List.mem_cons]
          right
          refine ⟨Cfun a, ?_, hx⟩
          simp only [Cfun]
          split_ifs
          · exact Or.inr (Or.inl rfl)
          · have hm : matches_list[a.1 - 1]'(by omega) ∈ matches_list := List.getElem_mem _
            exact Or.inl (List.mem_filter.mp hm).1)
        (fun a b hab x hxa hxb => by
          -- Distinct `a, b` map to distinct components in `comps`, hence disjoint!
          have hne_ab : Cfun a ≠ Cfun b := by
            simp only [Cfun]
            split_ifs with ha hb
            · exact absurd (Fin.ext (ha.trans hb.symm)) hab
            · intro heq
              have hm : matches_list[b.1 - 1]'(by omega) ∈ matches_list := List.getElem_mem _
              exact hL_disj C₀ (by simp) (heq ▸ (List.mem_filter.mp hm).1)
            · intro heq
              have hm : matches_list[a.1 - 1]'(by omega) ∈ matches_list := List.getElem_mem _
              exact hL_disj C₀ (by simp) (heq.symm ▸ (List.mem_filter.mp hm).1)
            · intro heq
              have hkept_nd : kept.Nodup := by
                refine List.Nodup.map_on ?_ ((nodup_zipIdx_local comps).filter _)
                intro u hu v hv huv
                simp only [List.mem_filter] at hu hv
                obtain ⟨hu_lt, hu_eq⟩ := mem_zipIdx_iff_local.mp hu.1
                obtain ⟨hv_lt, hv_eq⟩ := mem_zipIdx_iff_local.mp hv.1
                exact Prod.ext huv
                  ((List.Nodup.getElem_inj_iff hpart.1).mp (by rw [hu_eq, hv_eq, huv]))
              have hidx := (List.Nodup.getElem_inj_iff (hkept_nd.filter _)).mp heq
              exact hab (Fin.ext (by omega))
          have ha_c := hC_in a
          have hb_c := hC_in b
          exact hne_ab (((components_mem_props G S ha_c).2.2.2.2 x hxa).trans
            ((components_mem_props G S hb_c).2.2.2.2 x hxb).symm))
        (fun a b => by
          have hsig_a : compSig G S' (Cfun a) = compSig G S' C₀ := by
            simp only [Cfun]; split_ifs
            · rfl
            · have hm : matches_list[a.1 - 1]'(by omega) ∈ matches_list := List.getElem_mem _
              exact beq_iff_eq.mp (List.mem_filter.mp hm).2
          have hsig_b : compSig G S' (Cfun b) = compSig G S' C₀ := by
            simp only [Cfun]; split_ifs
            · rfl
            · have hm : matches_list[b.1 - 1]'(by omega) ∈ matches_list := List.getElem_mem _
              exact beq_iff_eq.mp (List.mem_filter.mp hm).2
          exact hsig_a.trans hsig_b.symm)
        (fun s hs => List.mem_append_left _ hs)
      -- Deleting `C₀` from `S' ++ (kept ++ C₀ :: L').flatten` yields `S' ++ (kept ++ L').flatten`.
      have hset_eq : {v | v ∈ S' ++ (kept ++ C₀ :: L').flatten ∧ v ∉ C₀} =
          {v | v ∈ S' ++ (kept ++ L').flatten} := by
        ext v
        simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_flatten, List.mem_cons]
        constructor
        · rintro ⟨hvS | ⟨X, hXk | rfl | hXL', hvX⟩, hvNot⟩
          · exact Or.inl hvS
          · exact Or.inr ⟨X, Or.inl hXk, hvX⟩
          · exact (hvNot hvX).elim
          · exact Or.inr ⟨X, Or.inr hXL', hvX⟩
        · rintro (hvS | ⟨X, hXk | hXL', hvX⟩)
          · refine ⟨Or.inl hvS, fun hvC₀ => ?_⟩
            have hvR := (components_mem_props G S hC₀_comp).1.subset hvC₀
            have hnotS := (List.mem_filter.mp hvR).2
            have hinS := (List.mem_filter.mp hvS).2
            simp_all
          · refine ⟨Or.inr ⟨X, Or.inl hXk, hvX⟩, fun hvC₀ => ?_⟩
            have hXc := hkept_in_comps X hXk
            have heq := ((components_mem_props G S hXc).2.2.2.2 v hvX).trans
              ((components_mem_props G S hC₀_comp).2.2.2.2 v hvC₀).symm
            exact hL_disj C₀ (by simp) (heq ▸ hXk)
          · refine ⟨Or.inr ⟨X, Or.inr (Or.inr hXL'), hvX⟩, fun hvC₀ => ?_⟩
            have hXd := hL_sub X (by simp [hXL'])
            have hXc : X ∈ comps := by
              simp only [dropped, List.mem_map, List.mem_filter, Prod.exists] at hXd
              obtain ⟨_, _, ⟨hz, -⟩, rfl⟩ := hXd; exact mem_of_mem_zipIdx_local hz
            have heq := ((components_mem_props G S hXc).2.2.2.2 v hvX).trans
              ((components_mem_props G S hC₀_comp).2.2.2.2 v hvC₀).symm
            exact (List.nodup_cons.mp hL_nd).1 (heq ▸ hXL')
      have hC0 : Cfun 0 = C₀ := by simp [Cfun]
      rw [hC0, hset_eq] at hstep
      rw [hstep]
      exact ih (fun X hX => hL_sub X (by simp [hX])) (List.nodup_cons.mp hL_nd).2
        (fun X hX => hL_disj X (by simp [hX]))
  -- Apply `hind dropped` and compose with `relabelInduced_iso`!
  have hdrop_nd : dropped.Nodup := by
    refine List.Nodup.map_on ?_ ((nodup_zipIdx_local comps).filter _)
    intro a ha b hb hab
    simp only [List.mem_filter] at ha hb
    obtain ⟨ha_lt, ha_eq⟩ := mem_zipIdx_iff_local.mp ha.1
    obtain ⟨hb_lt, hb_eq⟩ := mem_zipIdx_iff_local.mp hb.1
    exact Prod.ext hab ((List.Nodup.getElem_inj_iff hpart.1).mp (by rw [ha_eq, hb_eq, hab]))
  have hdrop_disj : ∀ C ∈ dropped, C ∉ kept := by
    intro C hCd hCk
    simp only [dropped, List.mem_map, List.mem_filter, Prod.exists] at hCd
    simp only [kept, keepPerSig, List.mem_map, List.mem_filter, Prod.exists] at hCk
    obtain ⟨_, i, ⟨hzi, hfi⟩, rfl⟩ := hCd
    obtain ⟨_, j, ⟨hzj, hfj⟩, heq⟩ := hCk
    obtain ⟨hi_lt, hi_eq⟩ := mem_zipIdx_iff_local.mp hzi
    obtain ⟨hj_lt, hj_eq⟩ := mem_zipIdx_iff_local.mp hzj
    have hij : i = j :=
      (List.Nodup.getElem_inj_iff hpart.1).mp (by rw [hi_eq, hj_eq, heq])
    subst hij
    rw [← heq] at hfi
    rw [hfj] at hfi
    simp at hfi
  have hfull_eq : {v | v ∈ S' ++ (kept ++ dropped).flatten} = {v | v ∈ G.vertices} := by
    ext v
    simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_flatten]
    constructor
    · rintro (hvS | ⟨X, hX, hvX⟩)
      · exact G.mem_distinctVertices.mp (List.mem_filter.mp hvS).1
      · have hXc : X ∈ comps := by
          rcases hX with hXk | hXd
          · simp only [kept, keepPerSig, List.mem_map, List.mem_filter, Prod.exists] at hXk
            obtain ⟨_, _, ⟨hz, -⟩, rfl⟩ := hXk; exact mem_of_mem_zipIdx_local hz
          · simp only [dropped, List.mem_map, List.mem_filter, Prod.exists] at hXd
            obtain ⟨_, _, ⟨hz, -⟩, rfl⟩ := hXd; exact mem_of_mem_zipIdx_local hz
        have hR := (components_mem_props G S hXc).1.subset hvX
        exact G.mem_distinctVertices.mp (List.mem_filter.mp hR).1
    · intro hv
      have hvD : v ∈ G.distinctVertices := G.mem_distinctVertices.mpr hv
      by_cases hvS : v ∈ S
      · left; exact List.mem_filter.mpr ⟨hvD, decide_eq_true hvS⟩
      · right
        have hvR : v ∈ remVerts G S := List.mem_filter.mpr ⟨hvD, by simp [hvS]⟩
        obtain ⟨X, hXc, hvX⟩ := hpart.2.2 v hvR
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hXc
        refine ⟨comps[idx]'hidx, ?_, hvX⟩
        by_cases hlt : ((comps.take idx).countP fun C' =>
            compSig G S' C' == compSig G S' (comps[idx]'hidx)) < cap
        · left
          simp only [kept, keepPerSig, List.mem_map, List.mem_filter, Prod.exists]
          exact ⟨comps[idx]'hidx, idx,
            ⟨mem_zipIdx_iff_local.mpr ⟨hidx, rfl⟩, decide_eq_true hlt⟩, rfl⟩
        · right
          simp only [dropped, List.mem_map, List.mem_filter, Prod.exists]
          exact ⟨comps[idx]'hidx, idx,
            ⟨mem_zipIdx_iff_local.mpr ⟨hidx, rfl⟩, by simp [hlt]⟩, rfl⟩
  have hiso_rel := relabelInduced_iso G (S' ++ kept.flatten)
    (by
      have hkept_nd : kept.Nodup := by
        refine List.Nodup.map_on ?_ ((nodup_zipIdx_local comps).filter _)
        intro a ha b hb hab
        simp only [List.mem_filter] at ha hb
        obtain ⟨ha_lt, ha_eq⟩ := mem_zipIdx_iff_local.mp ha.1
        obtain ⟨hb_lt, hb_eq⟩ := mem_zipIdx_iff_local.mp hb.1
        exact Prod.ext hab ((List.Nodup.getElem_inj_iff hpart.1).mp (by rw [ha_eq, hb_eq, hab]))
      have hkept_in : ∀ X ∈ kept, X ∈ comps := by
        intro X hX
        simp only [kept, keepPerSig, List.mem_map, List.mem_filter, Prod.exists] at hX
        obtain ⟨_, _, ⟨hz, -⟩, rfl⟩ := hX; exact mem_of_mem_zipIdx_local hz
      refine List.nodup_append.mpr
        ⟨G.nodup_distinctVertices.filter _, ?_, fun v hvS w hwF hvw => ?_⟩
      · refine List.nodup_flatten.mpr
          ⟨fun X hX => (components_mem_props G S (hkept_in X hX)).2.1, ?_⟩
        refine List.pairwise_iff_getElem.mpr fun i j hi hj hij x hx1 hx2 => ?_
        have h1 := (components_mem_props G S (hkept_in _ (List.getElem_mem hi))).2.2.2.2 x hx1
        have h2 := (components_mem_props G S (hkept_in _ (List.getElem_mem hj))).2.2.2.2 x hx2
        exact (Nat.ne_of_lt hij) ((List.Nodup.getElem_inj_iff hkept_nd).mp (h1.trans h2.symm))
      · subst hvw
        simp only [List.mem_flatten] at hwF
        obtain ⟨X, hX, hvX⟩ := hwF
        have hvR := (components_mem_props G S (hkept_in X hX)).1.subset hvX
        have h1 := (List.mem_filter.mp hvR).2
        have h2 := (List.mem_filter.mp hvS).2
        have hv_in : v ∈ S := of_decide_eq_true h2
        have hv_not : v ∉ S := by simpa using h1
        exact hv_not hv_in)
    (fun v hv => by
      have hmem : v ∈ S' ++ (kept ++ dropped).flatten := by
        simp only [List.mem_append, List.mem_flatten] at hv ⊢
        rcases hv with h | ⟨X, hX, hvX⟩
        · exact Or.inl h
        · exact Or.inr ⟨X, Or.inl hX, hvX⟩
      exact (Set.ext_iff.mp hfull_eq v).mp hmem)
  obtain ⟨eRel⟩ := hiso_rel
  have h1 := iso_models_iff (graphIsoToTripletIso eRel) φ
  have h2 := hind dropped (fun _ h => h) hdrop_nd hdrop_disj
  have hfull_iso :
      (G.toSimpleGraph.induce {v | v ∈ S' ++ (kept ++ dropped).flatten}) ≃g G.induced :=
    show (G.toSimpleGraph.induce {v | v ∈ S' ++ (kept ++ dropped).flatten}) ≃g
        (G.toSimpleGraph.induce {v | v ∈ G.vertices}) from
      RelIso.mk ⟨fun x => ⟨x.1, (Set.ext_iff.mp hfull_eq x.1).mp x.2⟩,
        fun x => ⟨x.1, (Set.ext_iff.mp hfull_eq x.1).mpr x.2⟩,
        fun _ => rfl, fun _ => rfl⟩ Iff.rfl
  have h3 := iso_models_iff (graphIsoToTripletIso hfull_iso) φ
  exact h1.trans (h2.symm.trans h3)

/-- Helper connecting `compSig` equality on two components of `G[W]` to `Triplet.SameType`. -/
private theorem sameType_of_compSig_eq_in_induce {G : Graph} {S W : List ℕ}
    (hW_sub : ∀ v ∈ W, v ∈ G.vertices)
    (hS_sub : ∀ s ∈ sepVerts G S, s ∈ W)
    {C₁ C₂ : List ℕ} (hC₁ : C₁ ∈ components G S) (hC₂ : C₂ ∈ components G S)
    (hC₁_sub : ∀ x ∈ C₁, x ∈ W) (hC₂_sub : ∀ x ∈ C₂, x ∈ W)
    (hdisj : ∀ x, x ∈ C₁ → x ∉ C₂)
    (hsig : compSig G (sepVerts G S) C₁ = compSig G (sepVerts G S) C₂) :
    (Triplet.ofGraph (G.toSimpleGraph.induce {v | v ∈ W})).SameType
      {v | v.1 ∈ C₁} {v | v.1 ∈ C₂} := by
  classical
  let G_W := G.toSimpleGraph.induce {v | v ∈ W}
  let sL : List {v // v ∈ W} := (sepVerts G S).pmap (fun x hx => ⟨x, hx⟩) (fun x hx => hS_sub x hx)
  let c1L : List {v // v ∈ W} := C₁.pmap (fun x hx => ⟨x, hx⟩) (fun x hx => hC₁_sub x hx)
  let c2L : List {v // v ∈ W} := C₂.pmap (fun x hx => ⟨x, hx⟩) (fun x hx => hC₂_sub x hx)
  have hp1 := components_mem_props G S hC₁
  have hp2 := components_mem_props G S hC₂
  have hnd1 : c1L.Nodup := List.Nodup.pmap (fun _ _ _ _ h => Subtype.mk.inj h) hp1.2.1
  have hnd2 : c2L.Nodup := List.Nodup.pmap (fun _ _ _ _ h => Subtype.mk.inj h) hp2.2.1
  have hdisj_L : ∀ x, x ∈ c1L → x ∉ c2L := by
    intro x hx1 hx2
    simp only [c1L, c2L, List.mem_pmap] at hx1 hx2
    obtain ⟨a, ha, rfl⟩ := hx1
    obtain ⟨b, hb, heq⟩ := hx2
    exact hdisj a ha (Subtype.mk.inj heq ▸ hb)
  have hclosed1 : ∀ u ∈ c1L, ∀ v, G_W.Adj u v → v ∈ sL ∨ v ∈ c1L := by
    intro ⟨u, huW⟩ hu ⟨v, hvW⟩ huv
    simp only [c1L, List.mem_pmap] at hu
    obtain ⟨u', hu', hu_eq⟩ := hu
    have hu_eq' : u' = u := Subtype.mk.inj hu_eq
    subst hu_eq'
    have hvD : v ∈ G.distinctVertices := G.mem_distinctVertices.mpr (hW_sub v hvW)
    by_cases hvS : v ∈ S
    · left
      simp only [sL, List.mem_pmap]
      exact ⟨v, List.mem_filter.mpr ⟨hvD, decide_eq_true hvS⟩, rfl⟩
    · right
      simp only [c1L, List.mem_pmap]
      have hvR : v ∈ remVerts G S := List.mem_filter.mpr ⟨hvD, by simp [hvS]⟩
      exact ⟨v, hp1.2.2.2.1 u' hu' v hvR huv, rfl⟩
  have hclosed2 : ∀ u ∈ c2L, ∀ v, G_W.Adj u v → v ∈ sL ∨ v ∈ c2L := by
    intro ⟨u, huW⟩ hu ⟨v, hvW⟩ huv
    simp only [c2L, List.mem_pmap] at hu
    obtain ⟨u', hu', hu_eq⟩ := hu
    have hu_eq' : u' = u := Subtype.mk.inj hu_eq
    subst hu_eq'
    have hvD : v ∈ G.distinctVertices := G.mem_distinctVertices.mpr (hW_sub v hvW)
    by_cases hvS : v ∈ S
    · left
      simp only [sL, List.mem_pmap]
      exact ⟨v, List.mem_filter.mpr ⟨hvD, decide_eq_true hvS⟩, rfl⟩
    · right
      simp only [c2L, List.mem_pmap]
      have hvR : v ∈ remVerts G S := List.mem_filter.mpr ⟨hvD, by simp [hvS]⟩
      exact ⟨v, hp2.2.2.2.1 u' hu' v hvR huv, rfl⟩
  have hdisjS1 : ∀ x ∈ c1L, x ∉ sL := by
    intro ⟨x, hxW⟩ hx1 hxS
    simp only [c1L, sL, List.mem_pmap] at hx1 hxS
    obtain ⟨a, ha, hae⟩ := hx1
    obtain ⟨b, hb, hbe⟩ := hxS
    have hab : a = b := (Subtype.mk.inj hae).trans (Subtype.mk.inj hbe).symm
    subst hab
    have h1 := (List.mem_filter.mp (hp1.1.subset ha)).2
    have h2 := (List.mem_filter.mp hb).2
    simp_all
  have hdisjS2 : ∀ x ∈ c2L, x ∉ sL := by
    intro ⟨x, hxW⟩ hx2 hxS
    simp only [c2L, sL, List.mem_pmap] at hx2 hxS
    obtain ⟨a, ha, hae⟩ := hx2
    obtain ⟨b, hb, hbe⟩ := hxS
    have hab : a = b := (Subtype.mk.inj hae).trans (Subtype.mk.inj hbe).symm
    subst hab
    have h1 := (List.mem_filter.mp (hp2.1.subset ha)).2
    have h2 := (List.mem_filter.mp hb).2
    simp_all
  have hsig_eq : componentSig G_W sL c1L = componentSig G_W sL c2L := by
    have hlen_c : c1L.length = c2L.length := by
      have := congrArg List.length hsig
      simpa [c1L, c2L, compSig] using this
    refine List.ext_getElem (by simpa [componentSig_eq_map] using hlen_c) fun i hi₁ hi₂ => ?_
    have hi1 : i < C₁.length := by simpa [componentSig_eq_map, c1L] using hi₁
    have hi2 : i < C₂.length := by simpa [componentSig_eq_map, c2L] using hi₂
    have hrow := congrArg (fun l => l[i]?) hsig
    simp only [compSig, List.getElem?_map, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem hi2, Option.map_some, Option.some.injEq] at hrow
    simp only [componentSig_eq_map, List.getElem_map, c1L, c2L, sL, List.getElem_pmap]
    refine Prod.ext ?_ ?_
    · have hr1 := congrArg Prod.fst hrow
      refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
      have hjs : j < (sepVerts G S).length := by simpa using hj₁
      have hj := congrArg (fun l => l[j]?) hr1
      simp only [List.getElem?_map, List.getElem?_eq_getElem hjs, Option.map_some,
        Option.some.injEq] at hj
      simp only [List.getElem_map, List.getElem_pmap, G_W, SimpleGraph.induce_adj]
      exact decide_eq_decide.mpr (by
        rw [← Graph.adjBool_eq_true_iff, ← Graph.adjBool_eq_true_iff, hj])
    · have hr2 := congrArg Prod.snd hrow
      refine List.ext_getElem (by simpa [c1L, c2L] using hlen_c) fun j hj₁ hj₂ => ?_
      have hj1 : j < C₁.length := by simpa using hj₁
      have hj2 : j < C₂.length := by simpa using hj₂
      have hj := congrArg (fun l => l[j]?) hr2
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2,
        Option.map_some, Option.some.injEq] at hj
      simp only [List.getElem_map, List.getElem_pmap, G_W, SimpleGraph.induce_adj]
      exact decide_eq_decide.mpr (by
        rw [← Graph.adjBool_eq_true_iff, ← Graph.adjBool_eq_true_iff, hj])
  have hst := sameType_of_componentSig_eq hnd1 hnd2 hdisj_L hclosed1 hclosed2 hdisjS1 hdisjS2
    hsig_eq
  have heq1 : {v : {x // x ∈ W} | v ∈ c1L} = {v : {x // x ∈ W} | v.1 ∈ C₁} := by
    ext ⟨v, hv⟩; simp [c1L]
  have heq2 : {v : {x // x ∈ W} | v ∈ c2L} = {v : {x // x ∈ W} | v.1 ∈ C₂} := by
    ext ⟨v, hv⟩; simp [c2L]
  rwa [heq1, heq2] at hst

/-- **Lemma `lem:FOkernel` (Semantic preservation)**: for any `ValidSeparator G S k` and any FO
formula `φ` with `φ.foQuantifiers ≤ q`,
`ModelsGraph (foKernel G S q).induced φ ↔ ModelsGraph G.induced φ`. -/
theorem foKernel_models_iff {G : Graph} {S : List ℕ} {k q : ℕ} (hvalid : ValidSeparator G S k)
    {φ : MSOFormula} (hfo : φ.IsFO) (hq : φ.foQuantifiers ≤ q) :
    ModelsGraph (foKernel G S q).induced φ ↔ ModelsGraph G.induced φ := by
  refine kernel_models_iff_of_pumping hvalid φ
    fun W hW_nd hW_sub C hC_in hC_sub hC_pw hC_sig hS_sub => ?_
  have hsame : ∀ a b : Fin (q + 1),
      (Triplet.ofGraph (G.toSimpleGraph.induce {v | v ∈ W})).SameType
        {v | v.1 ∈ C a} {v | v.1 ∈ C b} := by
    intro a b
    by_cases hab : a = b
    · subst hab; exact SameType.refl _ _
    · exact sameType_of_compSig_eq_in_induce hW_sub hS_sub (hC_in a) (hC_in b)
        (hC_sub a) (hC_sub b) (hC_pw hab) (hC_sig a b)
  have hdisj : Pairwise fun a b : Fin (q + 1) =>
      Disjoint ({v : {x // x ∈ W} | v.1 ∈ C a}) ({v : {x // x ∈ W} | v.1 ∈ C b}) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro v hva hvb
    exact hC_pw hab v.1 hva hvb
  have hunlab : (Triplet.ofGraph (G.toSimpleGraph.induce {v | v ∈ W})).IsUnlabeled
      {v | v.1 ∈ C 0} := fun _ _ _ h => by simp [] at h
  have hstep := fo_many_components_aux hdisj hsame hunlab hfo hq
  -- `deleteSet` on `{v | v.1 ∈ C 0}` is isomorphic to `G[W \ C 0]`.
  have hiso :
      ((Triplet.ofGraph (G.toSimpleGraph.induce {v | v ∈ W})).deleteSet {v | v.1 ∈ C 0}).graph ≃g
      (G.toSimpleGraph.induce {v | v ∈ W ∧ v ∉ C 0}) :=
    RelIso.mk ⟨fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩, fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩ Iff.rfl
  have h3 := iso_models_iff (graphIsoToTripletIso hiso) φ
  exact hstep.trans h3

/-- **Lemma `lem:MSOkernel` (Semantic preservation)**: for any `ValidSeparator G S k` and any MSO
formula `φ` with `φ.foQuantifiers ≤ q₁` and `φ.msoQuantifiers ≤ q₂`,
`ModelsGraph (msoKernel G S k q₁ q₂).induced φ ↔ ModelsGraph G.induced φ`. -/
theorem msoKernel_models_iff {G : Graph} {S : List ℕ} {k q₁ q₂ : ℕ}
    (hvalid : ValidSeparator G S k) {φ : MSOFormula} (hq₁ : φ.foQuantifiers ≤ q₁)
    (hq₂ : φ.msoQuantifiers ≤ q₂) :
    ModelsGraph (msoKernel G S k q₁ q₂).induced φ ↔ ModelsGraph G.induced φ := by
  by_cases hcap : 2 ^ (k * q₂) * q₁ ≤ G.distinctVertices.length
  · have hmin : min (2 ^ (k * q₂) * q₁) G.distinctVertices.length = 2 ^ (k * q₂) * q₁ :=
      Nat.min_eq_left hcap
    change ModelsGraph (foKernel G S
      (min (2 ^ (k * q₂) * q₁) G.distinctVertices.length)).induced φ ↔ _
    rw [hmin]
    refine kernel_models_iff_of_pumping hvalid φ
      fun W hW_nd hW_sub C hC_in hC_sub hC_pw hC_sig hS_sub => ?_
    have hsame : ∀ a b : Fin (2 ^ (k * q₂) * q₁ + 1),
        (Triplet.ofGraph (G.toSimpleGraph.induce {v | v ∈ W})).SameType
          {v | v.1 ∈ C a} {v | v.1 ∈ C b} := by
      intro a b
      by_cases hab : a = b
      · subst hab; exact SameType.refl _ _
      · exact sameType_of_compSig_eq_in_induce hW_sub hS_sub (hC_in a) (hC_in b)
          (hC_sub a) (hC_sub b) (hC_pw hab) (hC_sig a b)
    have hdisj : Pairwise fun a b : Fin (2 ^ (k * q₂) * q₁ + 1) =>
        Disjoint ({v : {x // x ∈ W} | v.1 ∈ C a}) ({v : {x // x ∈ W} | v.1 ∈ C b}) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro v hva hvb; exact hC_pw hab v.1 hva hvb
    have hsize : ∀ a : Fin (2 ^ (k * q₂) * q₁ + 1),
        ({v : {x // x ∈ W} | v.1 ∈ C a}).Finite ∧
        ({v : {x // x ∈ W} | v.1 ∈ C a}).ncard ≤ k := by
      intro a
      refine ⟨Set.toFinite _, ?_⟩
      have hsz := components_size_le_of_validSeparator hvalid (hC_in a)
      have hnd := (components_mem_props G S (hC_in a)).2.1
      have hcard : Nat.card ({v : {x // x ∈ W} | v.1 ∈ C a}) ≤ (C a).length := by
        rw [Nat.card_eq_fintype_card, ← List.toFinset_card_of_nodup hnd, ← Fintype.card_coe]
        exact Fintype.card_le_of_injective
          (fun (x : {v : {x // x ∈ W} | v.1 ∈ C a}) =>
            (⟨x.1.1, List.mem_toFinset.mpr x.2⟩ : (C a).toFinset))
          (fun x y h => by
            have h' : x.1.1 = y.1.1 := by simpa using congrArg Subtype.val h
            exact Subtype.ext (Subtype.ext h'))
      rw [← Nat.card_coe_set_eq]; omega
    have hunlab : (Triplet.ofGraph (G.toSimpleGraph.induce {v | v ∈ W})).IsUnlabeled
        {v | v.1 ∈ C 0} := fun _ _ _ h => by simp [] at h
    have hstep := mso_many_components_aux hdisj hsame hsize hunlab hq₁ hq₂
    have hiso :
        ((Triplet.ofGraph (G.toSimpleGraph.induce {v | v ∈ W})).deleteSet {v | v.1 ∈ C 0}).graph
          ≃g (G.toSimpleGraph.induce {v | v ∈ W ∧ v ∉ C 0}) :=
      RelIso.mk ⟨fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩, fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩,
        fun _ => rfl, fun _ => rfl⟩ Iff.rfl
    exact hstep.trans (iso_models_iff (graphIsoToTripletIso hiso) φ)
  · have hmin : min (2 ^ (k * q₂) * q₁) G.distinctVertices.length = G.distinctVertices.length :=
      Nat.min_eq_right (le_of_not_ge hcap)
    change ModelsGraph (foKernel G S
      (min (2 ^ (k * q₂) * q₁) G.distinctVertices.length)).induced φ ↔ _
    rw [hmin]
    refine kernel_models_iff_of_pumping hvalid φ
      fun W hW_nd hW_sub C hC_in hC_sub hC_pw _ _ => ?_
    -- Vacuous: there cannot be `|V| + 1` pairwise disjoint nonempty components.
    exfalso
    have hcard_le : G.distinctVertices.length + 1 ≤ G.distinctVertices.length := by
      have h1 : G.distinctVertices.length = G.distinctVertices.toFinset.card :=
        (List.toFinset_card_of_nodup G.nodup_distinctVertices).symm
      rw [h1]
      have hpick : ∀ a : Fin (G.distinctVertices.length + 1),
          ∃ x ∈ C a, x ∈ G.distinctVertices.toFinset := by
        intro a
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil (C a)
          (components_mem_props G S (hC_in a)).2.2.1
        have hxR := (components_mem_props G S (hC_in a)).1.subset hx
        exact ⟨x, hx, List.mem_toFinset.mpr (List.mem_filter.mp hxR).1⟩
      choose f hfC hfD using hpick
      have hfinj : Function.Injective fun a => (⟨f a, hfD a⟩ : G.distinctVertices.toFinset) := by
        intro a b hab
        by_contra hne
        have hfab : f a = f b := by simpa using congrArg Subtype.val hab
        exact hC_pw hne (f a) (hfC a) (hfab.symm ▸ hfC b)
      have hle := Fintype.card_le_of_injective _ hfinj
      rw [Fintype.card_fin, Fintype.card_coe] at hle
      omega
    omega

/-- `sepBudget G S` is always a valid vertex-integrity separator budget for `S` on `G`,
and `sepBudget G S ≤ k` whenever `ValidSeparator G S k`. -/
theorem validSeparator_sepBudget (G : Graph) (S : List ℕ) :
    ValidSeparator G S (sepBudget G S) := by
  classical
  let Sset : Set {u // u ∈ G.vertices} := {v | v.1 ∈ S}
  have hScard : (sepVerts G S).length = Nat.card Sset := sepVerts_length_eq_card G S
  have hmax : ∀ C ∈ components G S,
      C.length ≤ (components G S).foldl (fun m X => max m X.length) 0 := by
    intro C hC
    suffices ∀ (l : List (List ℕ)) (m : ℕ),
        (∀ X ∈ l, X.length ≤ l.foldl (fun a b => max a b.length) m) ∧
        m ≤ l.foldl (fun a b => max a b.length) m from (this (components G S) 0).1 C hC
    intro l
    induction l with
    | nil => intro m; exact ⟨by simp, le_rfl⟩
    | cons X xs ih =>
      intro m
      simp only [List.foldl_cons]
      obtain ⟨hxs, hmx⟩ := ih (max m X.length)
      refine ⟨fun Y hY => ?_, (le_max_left m X.length).trans hmx⟩
      rcases List.mem_cons.mp hY with rfl | hYxs
      · exact (le_max_right m Y.length).trans hmx
      · exact hxs Y hYxs
  refine ⟨Set.toFinite _, by rw [← Nat.card_coe_set_eq, ← hScard]; exact Nat.le_add_right _ _,
    fun comp => ⟨Set.toFinite _, ?_⟩⟩
  obtain ⟨⟨⟨v, hv⟩, hvNotS⟩, hxv⟩ := comp.nonempty_supp
  have hvR : v ∈ remVerts G S :=
    List.mem_filter.mpr ⟨G.mem_distinctVertices.mpr hv, by simpa [Sset] using hvNotS⟩
  obtain ⟨C, hC, hvC⟩ := (components_partition G S).2.2 v hvR
  have hC_props := components_mem_props G S hC
  have hcomp_le : comp.supp.ncard ≤ C.length := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← List.toFinset_card_of_nodup hC_props.2.1,
      ← Fintype.card_coe]
    refine Fintype.card_le_of_injective
      (fun (y : comp.supp) => (⟨y.1.1.1, by
        have hreach : (G.induced.induce Ssetᶜ).Reachable ⟨⟨v, hv⟩, hvNotS⟩ y.1 :=
          SimpleGraph.ConnectedComponent.eq.mp (hxv.trans y.2.symm)
        obtain ⟨p⟩ := hreach
        have hyR : y.1.1.1 ∈ remVerts G S := by
          have hyNotS : y.1.1.1 ∉ S := y.1.2
          exact List.mem_filter.mpr ⟨G.mem_distinctVertices.mpr y.1.1.2, by simp [hyNotS]⟩
        have hreachR : (G.toSimpleGraph.induce {w | w ∈ remVerts G S}).Reachable
            ⟨v, hvR⟩ ⟨y.1.1.1, hyR⟩ := by
          let hom : (G.induced.induce Ssetᶜ).Hom
              (G.toSimpleGraph.induce {w | w ∈ remVerts G S}) :=
            { toFun := fun z => ⟨z.1.1, List.mem_filter.mpr
                ⟨G.mem_distinctVertices.mpr z.1.2, by
                  have hzNotS : z.1.1 ∉ S := z.2; simp [hzNotS]⟩⟩,
              map_rel' := fun {a b} hab => hab }
          exact ⟨p.map hom⟩
        have hmem : y.1.1.1 ∈ reachFrom G (remVerts G S) v :=
          (mem_reachFrom_iff G _ (G.nodup_distinctVertices.filter _) hvR).mpr ⟨hyR, hreachR⟩
        rw [← hC_props.2.2.2.2 v hvC] at hmem
        exact List.mem_toFinset.mpr hmem⟩ : C.toFinset))
      (fun a b hab => by
        have h' : a.1.1.1 = b.1.1.1 := by simpa using congrArg Subtype.val hab
        exact Subtype.ext (Subtype.ext (Subtype.ext h')))
  have h1 := hmax C hC
  rw [← Nat.card_coe_set_eq, ← hScard]
  unfold sepBudget
  omega

/-- `sepBudget G S ≤ k` whenever `ValidSeparator G S k`. -/
theorem sepBudget_le_of_validSeparator {G : Graph} {S : List ℕ} {k : ℕ}
    (hvalid : ValidSeparator G S k) : sepBudget G S ≤ k := by
  have hScard := sepVerts_length_eq_card G S
  have hS_le : (sepVerts G S).length ≤ k := by
    rw [Nat.card_coe_set_eq] at hScard; exact hScard ▸ hvalid.2.1
  suffices ∀ (l : List (List ℕ)) (m : ℕ),
      (∀ C ∈ l, (sepVerts G S).length + C.length ≤ k) →
      (sepVerts G S).length + m ≤ k →
      (sepVerts G S).length + l.foldl (fun a b => max a b.length) m ≤ k from
    this (components G S) 0 (fun C hC => components_size_le_of_validSeparator hvalid hC) (by omega)
  intro l
  induction l with
  | nil => intro m _ hm; simpa using hm
  | cons C cs ih =>
    intro m hall hm
    simp only [List.foldl_cons]
    refine ih (max m C.length) (fun X hX => hall X (by simp [hX])) ?_
    have hC := hall C (by simp)
    rcases max_cases m C.length with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega

end Papers.arxiv_2109_10333
