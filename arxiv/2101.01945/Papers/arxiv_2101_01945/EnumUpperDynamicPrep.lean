module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Casel, Markus L. Schmid,
   "Fine-Grained Complexity of Regular Path Queries", arXiv:2101.01945,
   https://arxiv.org/abs/2101.01945, DOI: https://doi.org/10.46298/lmcs-19(4:15)2023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01945.CSRHelpers
public import Papers.arxiv_2101_01945.DynGraphDB
public import Papers.arxiv_2101_01945.GraphTraversal
public import Papers.arxiv_2101_01945.ProductGraphRAMSpec
public import Papers.arxiv_2101_01945.RAMCompose

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6 (Theorem 6.1 Initialization Phase: `dynEnumInit`)

Constructs and verifies the `O(|D'| |q|)` initialization routine `dynEnumInit` for
**Theorem 6.1** (`crossProductEnumTheorem`):

1. `RAMProg.onlyStoresLitLt`: syntactic check proving `dynEnumPrep` and `dynEnumUpdate` never
   modify any memory bank `b ≥ 6`.
2. `compactDB`: canonical `AdjGraphDB Sym` isomorphic to `D' : DynGraphDB Sym` in active edge
   array order.
3. `dynEnumInit`: walks the vertex DLL, builds the compressed CSR of `compactDB`, runs
   `buildProductCSRProg` via `RAMProg.embedSub`, reverses the product graph via `reverseCSRProg`,
   runs backward `bfsTagProg` from all `(j, 1)` targets, and compacts the active source rows
   `activeRows` in strictly increasing `D'.vList` order.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Bank-Write Localization for `dynEnumPrep` and `dynEnumUpdate` -/

/-- Decidable check that every `store` instruction in `p` writes to a literal bank `< B`. -/
@[expose] def RAMProg.onlyStoresLitLt (B : ℕ) : RAMProg → Bool
  | .skip => true
  | .assign _ _ => true
  | .readIn _ _ _ => true
  | .load _ _ _ => true
  | .store (.lit k) _ _ => decide (k < B)
  | .store _ _ _ => false
  | .seq p₁ p₂ => p₁.onlyStoresLitLt B && p₂.onlyStoresLitLt B
  | .ite _ p₁ p₂ => p₁.onlyStoresLitLt B && p₂.onlyStoresLitLt B
  | .forRange _ _ body => body.onlyStoresLitLt B
  | .whileFuel _ _ body => body.onlyStoresLitLt B

theorem RAMProg.exec_mem_of_onlyStoresLitLt (p : RAMProg) (B : ℕ)
    (hp : p.onlyStoresLitLt B = true) (inp : RAMInput) (st : RAMState) :
    ∀ b ≥ B, ∀ a, (p.exec inp st).1.mem b a = st.mem b a := by
  induction p generalizing st with
  | skip | assign _ _ | readIn _ _ _ | load _ _ _ => intro _ _ _; rfl
  | store bank addr val =>
    cases bank with
    | lit k =>
      simp only [onlyStoresLitLt, decide_eq_true_eq] at hp
      intro b hb a
      have hne : b ≠ k := by omega
      simp [exec, RAMState.setMem_eq, hne]
    | reg _ | inLen _ | binOp _ _ _ => simp [onlyStoresLitLt] at hp
  | seq p₁ p₂ ih₁ ih₂ =>
    simp only [onlyStoresLitLt, Bool.and_eq_true] at hp
    intro b hb a
    exact (ih₂ hp.2 (p₁.exec inp st).1 b hb a).trans (ih₁ hp.1 st b hb a)
  | ite cond p₁ p₂ ih₁ ih₂ =>
    simp only [onlyStoresLitLt, Bool.and_eq_true] at hp
    intro b hb a
    dsimp only [exec]
    split_ifs
    · exact ih₁ hp.1 st b hb a
    · exact ih₂ hp.2 st b hb a
  | forRange rIdx bound body ih =>
    simp only [onlyStoresLitLt] at hp
    suffices hfor : ∀ rem i s, ∀ b ≥ B, ∀ a,
        (RAMProg.execFor rIdx (body.exec inp) rem i s).1.mem b a = s.mem b a by
      exact hfor (bound.eval inp st.regs) 0 st
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _; rfl
    | succ rem ihr =>
      intro i s b hb a
      dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
      exact (ihr (i + 1) _ b hb a).trans (ih hp (s.setReg rIdx i) b hb a)
  | whileFuel fuel cond body ih =>
    simp only [onlyStoresLitLt] at hp
    suffices hwh : ∀ f s, ∀ b ≥ B, ∀ a,
        (RAMProg.execWhile cond inp (body.exec inp) f s).1.mem b a = s.mem b a by
      exact hwh (fuel.eval inp st.regs) st
    intro f
    induction f with
    | zero => intro _ _ _ _; rfl
    | succ f ihf =>
      intro s b hb a
      dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ]
      split_ifs
      · rfl
      · exact (ihf _ b hb a).trans (ih hp s b hb a)

theorem dynEnumPrep_mem_ge6 (inp : RAMInput) (b : ℕ) (hb : 6 ≤ b) (a : ℕ) :
    (dynEnumPrep.exec inp .init).1.mem b a = 0 := by
  exact RAMProg.exec_mem_of_onlyStoresLitLt dynEnumPrep 6 rfl inp .init b hb a

theorem dynEnumUpdate_mem_ge6 (inp : RAMInput) (st : RAMState) (b : ℕ) (hb : 6 ≤ b) (a : ℕ) :
    (dynEnumUpdate.exec inp st).1.mem b a = st.mem b a :=
  RAMProg.exec_mem_of_onlyStoresLitLt dynEnumUpdate 6 rfl inp st b hb a

/-! ### 2. Compact Isomorphic `AdjGraphDB` from Persistent `DynStateInv` -/

/-- The active edge list `eList` of length `D.edges.card` stored in banks `2, 3, 4` under
`DynStateInv D st`. -/
@[expose] noncomputable def activeEdgeList {Sym : Type*} [Fintype Sym]
    (D : DynGraphDB Sym) (st : RAMState) (hinv : DynStateInv D st) :
    List (ℕ × Sym × ℕ) :=
  (List.finRange D.edges.card).map fun k ↦
    let h := hinv.2.2.2.2.2.1 k.val k.isLt
    (st.mem 2 k.val, (Fintype.equivFin Sym).symm ⟨h.choose, h.choose_spec.choose⟩, st.mem 4 k.val)

theorem activeEdgeList_length {Sym : Type*} [Fintype Sym]
    (D : DynGraphDB Sym) (st : RAMState) (hinv : DynStateInv D st) :
    (activeEdgeList D st hinv).length = D.edges.card := by
  simp [activeEdgeList]

theorem activeEdgeList_mem_iff {Sym : Type*} [Fintype Sym]
    (D : DynGraphDB Sym) (st : RAMState) (hinv : DynStateInv D st) (e : ℕ × Sym × ℕ) :
    e ∈ activeEdgeList D st hinv ↔ e ∈ D.edges := by
  rcases e with ⟨u, a, v⟩
  simp only [activeEdgeList, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨k, hk⟩
    have h := hinv.2.2.2.2.2.1 k.val k.isLt
    rw [← hk]
    exact h.choose_spec.choose_spec.2.1
  · intro he
    set l := (Fintype.equivFin Sym a).val
    have hl : l < Fintype.card Sym := (Fintype.equivFin Sym a).isLt
    have ha : (Fintype.equivFin Sym).symm ⟨l, hl⟩ = a := by simp [l]
    obtain ⟨k, hk, _, h2, h3, h4⟩ := hinv.2.2.2.2.2.2.1 u l v ⟨hl, by rwa [ha]⟩
    refine ⟨⟨k, hk⟩, Prod.ext h2 (Prod.ext ?_ h4)⟩
    rw [← ha]
    apply congrArg (Fintype.equivFin Sym).symm
    apply Fin.ext
    dsimp only
    have h3eq : l + 1 = (hinv.2.2.2.2.2.1 k hk).choose + 1 :=
      h3.symm.trans (hinv.2.2.2.2.2.1 k hk).choose_spec.choose_spec.1
    exact (Nat.add_right_cancel h3eq).symm

theorem activeEdgeList_nodup {Sym : Type*} [Fintype Sym]
    (D : DynGraphDB Sym) (st : RAMState) (hinv : DynStateInv D st) :
    (activeEdgeList D st hinv).Nodup := by
  rw [activeEdgeList, List.nodup_map_iff_inj_on (List.nodup_finRange _)]
  intro k₁ _ k₂ _ heq
  have h1 := hinv.2.2.2.2.2.1 k₁.val k₁.isLt
  have h2 := hinv.2.2.2.2.2.1 k₂.val k₂.isLt
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at heq
  rcases heq with ⟨hu, hl, hv⟩
  have hp1 := h1.choose_spec.choose_spec.2.2
  have hp2 := h2.choose_spec.choose_spec.2.2
  have hpeq : Nat.pair (st.mem 2 k₁.val) (Nat.pair h1.choose (st.mem 4 k₁.val)) =
      Nat.pair (st.mem 2 k₂.val) (Nat.pair h2.choose (st.mem 4 k₂.val)) :=
    congrArg₂ Nat.pair hu (congrArg₂ Nat.pair hl hv)
  rw [hpeq, hp2] at hp1
  exact Fin.ext (by omega)

/-- Compact `AdjGraphDB Sym` on `Fin D.vList.length` isomorphic to `D : DynGraphDB Sym` with
adjacency lists ordered identically to `activeEdgeList D st hinv`. -/
@[expose] noncomputable def compactDB {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (st : RAMState) (hinv : DynStateInv D st) : AdjGraphDB Sym where
  numVerts := D.vList.length
  adj u x :=
    match x with
    | none => []
    | some a =>
      ((activeEdgeList D st hinv).filter (fun e ↦ e.1 = D.vList[u.val] ∧ e.2.1 = a)).pmap
        (fun e he ↦
          let he' : e ∈ D.edges :=
            (activeEdgeList_mem_iff D st hinv e).mp (List.mem_of_mem_filter he)
          ⟨D.vList.idxOf e.2.2, List.idxOf_lt_length_of_mem (D.edges_wf e he').2⟩)
        (fun _ h ↦ h)
  adj_nodup u x := by
    cases x with
    | none => exact List.nodup_nil
    | some a =>
      apply List.Nodup.pmap
      · intro e₁ h₁ e₂ h₂ heq
        have h1m : e₁ ∈ activeEdgeList D st hinv := List.mem_of_mem_filter h₁
        have h2m : e₂ ∈ activeEdgeList D st hinv := List.mem_of_mem_filter h₂
        have h1p : e₁.1 = D.vList[u.val] ∧ e₁.2.1 = a := by
          simpa using (List.mem_filter.mp h₁).2
        have h2p : e₂.1 = D.vList[u.val] ∧ e₂.2.1 = a := by
          simpa using (List.mem_filter.mp h₂).2
        have h1v : e₁.2.2 ∈ D.vList :=
          (D.edges_wf e₁ ((activeEdgeList_mem_iff D st hinv e₁).mp h1m)).2
        have h2v : e₂.2.2 ∈ D.vList :=
          (D.edges_wf e₂ ((activeEdgeList_mem_iff D st hinv e₂).mp h2m)).2
        have hidx : D.vList.idxOf e₁.2.2 = D.vList.idxOf e₂.2.2 := congrArg Fin.val heq
        have hv_eq : e₁.2.2 = e₂.2.2 := by
          have g1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem h1v)
          have g2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem h2v)
          rw [← g1, ← g2]; simp [hidx]
        rcases e₁ with ⟨u₁, a₁, v₁⟩; rcases e₂ with ⟨u₂, a₂, v₂⟩
        dsimp only at h1p h2p hv_eq
        exact Prod.ext (h1p.1.trans h2p.1.symm) (Prod.ext (h1p.2.trans h2p.2.symm) hv_eq)
      · exact (activeEdgeList_nodup D st hinv).filter _
  adj_none_empty _ := rfl

theorem compactDB_edge_iff {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (st : RAMState) (hinv : DynStateInv D st)
    (u v : Fin D.vList.length) (x : Option Sym) :
    (u, x, v) ∈ (compactDB D st hinv).toGraphDB.edges ↔
      (D.vList[u.val], x, D.vList[v.val]) ∈ D.toGraphDB.edges := by
  cases x with
  | none =>
    constructor
    · intro h; exact absurd h ((compactDB D st hinv).toGraphDB.no_eps u v)
    · intro h; exact absurd h (D.toGraphDB.no_eps _ _)
  | some a =>
    have h1 := AdjSigmaGraph.mem_toSigmaGraph_edges (compactDB D st hinv).toAdjSigmaGraph u
      (some a) v
    refine h1.trans ?_
    change v ∈ ((activeEdgeList D st hinv).filter
        (fun e ↦ e.1 = D.vList[u.val] ∧ e.2.1 = a)).pmap _ _ ↔
      (D.vList[u.val], some a, D.vList[v.val]) ∈ D.edges.image (fun e ↦ (e.1, some e.2.1, e.2.2))
    rw [List.mem_pmap]
    simp only [List.mem_filter, decide_eq_true_eq, Finset.mem_image, Prod.mk.injEq,
      Option.some.injEq]
    constructor
    · rintro ⟨⟨eu, ea, ev⟩, ⟨he_mem, heu, hea⟩, hv_eq⟩
      dsimp only at heu hea
      have heD : (eu, ea, ev) ∈ D.edges :=
        (activeEdgeList_mem_iff D st hinv _).mp he_mem
      have hev_mem : ev ∈ D.vList := (D.edges_wf _ heD).2
      have hidx : D.vList.idxOf ev = v.val := congrArg Fin.val hv_eq
      have hev_eq : ev = D.vList[v.val] := by
        calc ev = D.vList[D.vList.idxOf ev]'(List.idxOf_lt_length_of_mem hev_mem) :=
              (List.getElem_idxOf (List.idxOf_lt_length_of_mem hev_mem)).symm
          _ = D.vList[v.val] := by simp [hidx]
      exact ⟨(eu, ea, ev), heD, heu, hea, hev_eq⟩
    · rintro ⟨⟨eu, ea, ev⟩, heD, rfl, rfl, rfl⟩
      refine ⟨(D.vList[u.val], ea, D.vList[v.val]),
        ⟨(activeEdgeList_mem_iff D st hinv _).mpr heD, rfl, rfl⟩, ?_⟩
      exact Fin.ext (List.Nodup.idxOf_getElem D.vList_nodup v.val v.isLt)

theorem compactDB_edges_card {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (st : RAMState) (hinv : DynStateInv D st) :
    (compactDB D st hinv).toGraphDB.edges.card = D.edges.card := by
  have h1 : D.toGraphDB.edges.card = D.edges.card := by
    have hinj : Function.Injective (fun e : ℕ × Sym × ℕ ↦ (e.1, some e.2.1, e.2.2)) := by
      intro ⟨u₁, a₁, v₁⟩ ⟨u₂, a₂, v₂⟩ h
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
    exact Finset.card_image_of_injective _ hinj
  rw [← h1]
  refine Finset.card_bij (fun e _ ↦ (D.vList[e.1.val], e.2.1, D.vList[e.2.2.val])) ?_ ?_ ?_
  · intro ⟨u, x, v⟩ he; exact (compactDB_edge_iff D st hinv u v x).mp he
  · intro ⟨u₁, x₁, v₁⟩ _ ⟨u₂, x₂, v₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hu, hx, hv⟩
    have hu' := (List.nodup_iff_injective_getElem.mp D.vList_nodup) hu
    have hv' := (List.nodup_iff_injective_getElem.mp D.vList_nodup) hv
    rw [hu', hx, hv']
  · intro ⟨eu, x, ev⟩ he
    have ⟨huV, hvV⟩ := D.toGraphDB.graph.edges_wf _ he
    have huL : eu ∈ D.vList := List.mem_toFinset.mp huV
    have hvL : ev ∈ D.vList := List.mem_toFinset.mp hvV
    let u : Fin D.vList.length := ⟨D.vList.idxOf eu, List.idxOf_lt_length_of_mem huL⟩
    let v : Fin D.vList.length := ⟨D.vList.idxOf ev, List.idxOf_lt_length_of_mem hvL⟩
    have hgu : D.vList[u.val] = eu := List.getElem_idxOf u.isLt
    have hgv : D.vList[v.val] = ev := List.getElem_idxOf v.isLt
    refine ⟨(u, x, v), (compactDB_edge_iff D st hinv u v x).mpr (by rwa [hgu, hgv]), ?_⟩
    simp [hgu, hgv]

theorem compactDB_rpqEval_iff {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (st : RAMState) (hinv : DynStateInv D st) (q : RE Sym)
    (u v : Fin D.vList.length) :
    (u, v) ∈ rpqEval (compactDB D st hinv).toGraphDB q ↔
      (D.vList[u.val], D.vList[v.val]) ∈ rpqEval D.toGraphDB q := by
  have hfwd : ∀ {x y : Fin D.vList.length} (p : (compactDB D st hinv).toGraphDB.graph.Path x y),
      ∃ p' : D.toGraphDB.graph.Path D.vList[x.val] D.vList[y.val], p'.word = p.word := by
    intro x y p
    induction p with
    | nil _ =>
      exact ⟨SigmaGraph.Path.nil (List.mem_toFinset.mpr (List.getElem_mem _)), rfl⟩
    | cons he hrest ih =>
      rcases ih with ⟨p', hp'⟩
      exact ⟨SigmaGraph.Path.cons ((compactDB_edge_iff D st hinv _ _ _).mp he) p',
        congrArg (_ ++ ·) hp'⟩
  have hbwd : ∀ {ex ey : ℕ} (p : D.toGraphDB.graph.Path ex ey),
      ∀ (x y : Fin D.vList.length), D.vList[x.val] = ex → D.vList[y.val] = ey →
        ∃ p' : (compactDB D st hinv).toGraphDB.graph.Path x y, p'.word = p.word := by
    intro ex ey p
    induction p with
    | nil _ =>
      intro x y hx hy
      have hxy : x = y := (List.nodup_iff_injective_getElem.mp D.vList_nodup) (hx.trans hy.symm)
      subst hxy
      exact ⟨SigmaGraph.Path.nil (Finset.mem_univ _), rfl⟩
    | @cons a_u a_m a_z a_l he hrest ih =>
      intro x y hx hy
      have hzV : a_m ∈ D.vList := List.mem_toFinset.mp (D.toGraphDB.graph.edges_wf _ he).2
      let z : Fin D.vList.length := ⟨D.vList.idxOf a_m, List.idxOf_lt_length_of_mem hzV⟩
      have hgz : D.vList[z.val] = a_m := List.getElem_idxOf z.isLt
      rcases ih z y hgz hy with ⟨p', hp'⟩
      have he' : (x, a_l, z) ∈ (compactDB D st hinv).toGraphDB.edges :=
        (compactDB_edge_iff D st hinv x z a_l).mpr (by rwa [hx, hgz])
      exact ⟨SigmaGraph.Path.cons he' p', congrArg (_ ++ ·) hp'⟩
  simp only [rpqEval_eq, Set.mem_ofPred_eq, GraphDB.verts_eq, AdjGraphDB.toGraphDB_eq,
    AdjSigmaGraph.toSigmaGraph_eq, Finset.mem_univ, true_and,
    DynGraphDB.toGraphDB_graph_verts,
    List.mem_toFinset, List.getElem_mem]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨p', hp'⟩ := hfwd p
    exact ⟨p', hp'.symm ▸ hp⟩
  · rintro ⟨p, hp⟩
    obtain ⟨p', hp'⟩ := hbwd p u v rfl rfl
    exact ⟨p', hp'.symm ▸ hp⟩


/-! ### 3. Compressed CSR Construction Program (`dynCSRBuildProg`) -/

/-- Phases 1–2 of `dynEnumInit`: walks the vertex DLL to populate `idx2id` (`bank 10`) and
`id2idx` (`bank 11`), builds the compressed CSR of `compactDB D' st hinv` in banks `21..23`, and
copies the query prefix tokens from input bank `3` into `bank 24`. -/
@[expose] def dynCSRBuildProg : RAMProg :=
  RAMProg.seqList
    [ .assign 16 (.reg 3)
    , .assign 31 (.reg 1)
    , .forRange 30 (.reg 16)
        (RAMProg.seqList
          [ .assign 32 (.binOp .sub (.reg 31) (.lit 1))
          , .store (.lit 10) (.reg 30) (.reg 32)
          , .store (.lit 11) (.reg 32) (.reg 30)
          , .load 31 (.lit 1) (.reg 32)
          ])
    , .store (.lit 21) (.lit 0) (.reg 16)
    , .store (.lit 21) (.lit 1) (.reg 0)
    , .store (.lit 21) (.lit 2) (.reg 4)
    , .forRange 30 (.reg 4)
        (RAMProg.seqList
          [ .load 31 (.lit 2) (.reg 30)
          , .load 32 (.lit 3) (.reg 30)
          , .load 33 (.lit 11) (.reg 31)
          , .assign 34 (.binOp .add (.binOp .mul (.reg 33) (.reg 0)) (.reg 32))
          , .load 35 (.lit 20) (.reg 34)
          , .store (.lit 20) (.reg 34) (.binOp .add (.reg 35) (.lit 1))
          ])
    , .assign 31 (.binOp .mul (.reg 16) (.reg 0))
    , .assign 32 (.lit 0)
    , .forRange 30 (.reg 31)
        (RAMProg.seqList
          [ .store (.lit 22) (.reg 30) (.reg 32)
          , .store (.lit 25) (.reg 30) (.reg 32)
          , .load 33 (.lit 20) (.reg 30)
          , .assign 32 (.binOp .add (.reg 32) (.reg 33))
          ])
    , .store (.lit 22) (.reg 31) (.reg 32)
    , .forRange 30 (.reg 4)
        (RAMProg.seqList
          [ .load 31 (.lit 2) (.reg 30)
          , .load 32 (.lit 3) (.reg 30)
          , .load 33 (.lit 4) (.reg 30)
          , .load 34 (.lit 11) (.reg 31)
          , .load 35 (.lit 11) (.reg 33)
          , .assign 36 (.binOp .add (.binOp .mul (.reg 34) (.reg 0)) (.reg 32))
          , .load 37 (.lit 25) (.reg 36)
          , .store (.lit 23) (.reg 37) (.reg 35)
          , .store (.lit 25) (.reg 36) (.binOp .add (.reg 37) (.lit 1))
          ])
    , .assign 38 (.inLen 3)
    , .forRange 30 (.reg 38)
        (RAMProg.seqList
          [ .readIn 37 3 (.reg 30)
          , .store (.lit 24) (.reg 30) (.reg 37)
          ])
    ]

theorem filter_range_prefix_step (P : ℕ → Bool) (k : ℕ) :
    ((List.range (k + 1)).filter P) =
      if P k then (List.range k).filter P ++ [k] else (List.range k).filter P := by
  rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  by_cases h : P k = true <;> simp [h]

private def csrWalkBody : RAMProg := RAMProg.seqList
  [ .assign 32 (.binOp .sub (.reg 31) (.lit 1))
  , .store (.lit 10) (.reg 30) (.reg 32)
  , .store (.lit 11) (.reg 32) (.reg 30)
  , .load 31 (.lit 1) (.reg 32) ]

private def csrCntBody : RAMProg := RAMProg.seqList
  [ .load 31 (.lit 2) (.reg 30)
  , .load 32 (.lit 3) (.reg 30)
  , .load 33 (.lit 11) (.reg 31)
  , .assign 34 (.binOp .add (.binOp .mul (.reg 33) (.reg 0)) (.reg 32))
  , .load 35 (.lit 20) (.reg 34)
  , .store (.lit 20) (.reg 34) (.binOp .add (.reg 35) (.lit 1)) ]

private def csrPfxBody : RAMProg := RAMProg.seqList
  [ .store (.lit 22) (.reg 30) (.reg 32)
  , .store (.lit 25) (.reg 30) (.reg 32)
  , .load 33 (.lit 20) (.reg 30)
  , .assign 32 (.binOp .add (.reg 32) (.reg 33)) ]

private def csrScatBody : RAMProg := RAMProg.seqList
  [ .load 31 (.lit 2) (.reg 30)
  , .load 32 (.lit 3) (.reg 30)
  , .load 33 (.lit 4) (.reg 30)
  , .load 34 (.lit 11) (.reg 31)
  , .load 35 (.lit 11) (.reg 33)
  , .assign 36 (.binOp .add (.binOp .mul (.reg 34) (.reg 0)) (.reg 32))
  , .load 37 (.lit 25) (.reg 36)
  , .store (.lit 23) (.reg 37) (.reg 35)
  , .store (.lit 25) (.reg 36) (.binOp .add (.reg 37) (.lit 1)) ]

private def csrQBody : RAMProg := RAMProg.seqList
  [ .readIn 37 3 (.reg 30)
  , .store (.lit 24) (.reg 30) (.reg 37) ]

private noncomputable def csrSlotOf {Sym : Type*} [Fintype Sym]
    (D' : DynGraphDB Sym) (st : RAMState) (k : ℕ) : ℕ :=
  D'.vList.idxOf (st.mem 2 k) * (Fintype.card Sym + 1) + st.mem 3 k

private theorem csr_activeEdge_filter_raw {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D' : DynGraphDB Sym) (st : RAMState) (hinv : DynStateInv D' st)
    (u : Fin D'.vList.length) {l : ℕ} (hl : l < Fintype.card Sym) :
    (activeEdgeList D' st hinv).filter
        (fun e ↦ e.1 = D'.vList[u.val] ∧ e.2.1 = (Fintype.equivFin Sym).symm ⟨l, hl⟩) =
      ((List.finRange D'.edges.card).filter fun k ↦
        decide (csrSlotOf D' st k.val = u.val * (Fintype.card Sym + 1) + (l + 1))).map fun k ↦
        let h := hinv.2.2.2.2.2.1 k.val k.isLt
        (st.mem 2 k.val, (Fintype.equivFin Sym).symm ⟨h.choose, h.choose_spec.choose⟩,
          st.mem 4 k.val) := by
  let K := Fintype.card Sym + 1
  rw [activeEdgeList, List.filter_map]
  congr 1
  refine List.filter_congr fun k _ ↦ ?_
  have h := hinv.2.2.2.2.2.1 k.val k.isLt
  have huV : st.mem 2 k.val ∈ D'.vList := (D'.edges_wf _ h.choose_spec.choose_spec.2.1).1
  have h3k := h.choose_spec.choose_spec.1
  dsimp only [Function.comp_apply]
  rw [decide_eq_decide]
  dsimp only [csrSlotOf]
  conv_rhs => rw [h3k]
  constructor
  · rintro ⟨hu_eq, ha_eq⟩
    have hl_eq : h.choose = l := by
      have := congrArg (Fintype.equivFin Sym) ha_eq
      simp only [Equiv.apply_symm_apply] at this
      exact congrArg Fin.val this
    have hidx_eq : D'.vList.idxOf (st.mem 2 k.val) = u.val := by
      rw [hu_eq]; exact List.Nodup.idxOf_getElem D'.vList_nodup u.val u.isLt
    rw [hidx_eq, hl_eq]
  · intro heq
    have hmod := congrArg (· % K) heq
    have hdiv := congrArg (· / K) heq
    rw [Nat.mul_comm _ K, Nat.mul_add_mod, Nat.mul_comm u.val K, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by have := h.choose_spec.choose; dsimp [K]; omega),
      Nat.mod_eq_of_lt (by dsimp [K]; omega : l + 1 < K)] at hmod
    rw [Nat.mul_comm _ K, Nat.mul_add_div (by dsimp [K]; omega),
      Nat.mul_comm u.val K, Nat.mul_add_div (by dsimp [K]; omega),
      Nat.div_eq_of_lt (by have := h.choose_spec.choose; dsimp [K]; omega),
      Nat.div_eq_of_lt (by dsimp [K]; omega : l + 1 < K)] at hdiv
    have hl_eq : h.choose = l := by omega
    have hidx_eq : D'.vList.idxOf (st.mem 2 k.val) = u.val := by omega
    have hu_eq : st.mem 2 k.val = D'.vList[u.val] := by
      have g : D'.vList[u.val]? = some (st.mem 2 k.val) := by
        rw [← hidx_eq, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem huV)]
        exact congrArg some (List.getElem_idxOf (List.idxOf_lt_length_of_mem huV))
      rw [List.getElem?_eq_getElem u.isLt] at g
      exact (Option.some.inj g).symm
    exact ⟨hu_eq, congrArg (Fintype.equivFin Sym).symm (Fin.ext hl_eq)⟩

private theorem csr_walk_phase {Sym : Type*} [Fintype Sym]
    (D' : DynGraphDB Sym) (inp : RAMInput) (st : RAMState) (hinv : DynStateInv D' st)
    (hzero6 : ∀ b ≥ 6, ∀ a, st.mem b a = 0)
    (Z : ℕ) (h100_Z : 100 ≤ Z) (hN_Z : D'.vList.length ≤ Z)
    (hV_Z : ∀ u ∈ D'.vList, u + 1 ≤ Z) :
    let (stW, sW, mW) :=
      RAMProg.execFor 30 (csrWalkBody.exec inp) D'.vList.length 0
        ((st.setReg 16 D'.vList.length).setReg 31 (st.regs 1))
    stW.regs 0 = Fintype.card Sym + 1 ∧ stW.regs 4 = D'.edges.card ∧
    stW.regs 16 = D'.vList.length ∧
    (∀ b < 6, ∀ a, stW.mem b a = st.mem b a) ∧
    (∀ b ≥ 12, ∀ a, stW.mem b a = 0) ∧
    (∀ (i : ℕ) (hi : i < D'.vList.length), stW.mem 10 i = D'.vList[i]'hi ∧
      stW.mem 11 (D'.vList[i]'hi) = i) ∧
    (∀ u ∈ D'.vList, stW.mem 11 u = D'.vList.idxOf u) ∧
    sW ≤ D'.vList.length + D'.vList.length * 8 ∧ mW ≤ max D'.vList.length Z := by
  set N := D'.vList.length
  set K := Fintype.card Sym + 1
  set M := D'.edges.card
  set st1a := (st.setReg 16 N).setReg 31 (st.regs 1)
  have hWalk := RAMProg.execFor_inv 30 (csrWalkBody.exec inp) N
    (fun k s ↦
      k ≤ N ∧ s.regs 0 = K ∧ s.regs 4 = M ∧ s.regs 16 = N ∧
      s.regs 31 = (if hk : k < N then D'.vList[k]'hk + 1 else 0) ∧
      (∀ b < 6, ∀ a, s.mem b a = st.mem b a) ∧
      (∀ b ≥ 12, ∀ a, s.mem b a = 0) ∧
      (∀ (i : ℕ) (_hi : i < k) (hiN : i < N), s.mem 10 i = D'.vList[i]'hiN ∧
        s.mem 11 (D'.vList[i]'hiN) = i))
    (fun _ ↦ 8) Z
    (fun i hi s ⟨_, h0, h4, h16, h31, hlo, hhi, hmap⟩ ↦ by
      set u := D'.vList[i]'hi
      have hu_Z : u + 1 ≤ Z := hV_Z u (List.getElem_mem hi)
      have h31_eq : s.regs 31 = u + 1 := by simpa [hi, u] using h31
      have hnext : s.mem 1 u = if hlt : i + 1 < N then D'.vList[i + 1]'hlt + 1 else 0 := by
        rw [hlo 1 (by omega)]; exact (hinv.2.2.2.2.1 i hi).2
      have hnext_Z : s.mem 1 u ≤ Z := by
        rw [hnext]; split_ifs with hlt
        · exact hV_Z _ (List.getElem_mem hlt)
        · exact Nat.zero_le _
      dsimp [-ne_eq, csrWalkBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 30),
        RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 32),
        h31_eq, Nat.add_sub_cancel]
      refine ⟨⟨by omega, by simp [h0], by simp [h4], by simp [h16], ?_, fun b hb a ↦ ?_,
        fun b hb a ↦ ?_, fun j hj hjN ↦ ?_⟩, by omega, ?_⟩
      · simp only [RAMState.setMem_eq, show (1 : ℕ) ≠ 11 by decide, show (1 : ℕ) ≠ 10 by decide,
          false_and, ↓reduceIte, RAMState.setReg_mem]
        exact hnext
      · simp [RAMState.setMem_eq, show b ≠ 11 by omega, show b ≠ 10 by omega, hlo b hb a]
      · simp [RAMState.setMem_eq, show b ≠ 11 by omega, show b ≠ 10 by omega, hhi b hb a]
      · by_cases hji : j = i
        · subst hji; simp [RAMState.setMem_eq, u]
        · have hne_u : D'.vList[j]'hjN ≠ u := by
            dsimp only [u]; intro heq
            exact hji ((List.Nodup.getElem_inj_iff D'.vList_nodup).mp heq)
          obtain ⟨hm10, hm11⟩ := hmap j (by omega) hjN
          exact ⟨by simp [RAMState.setMem_eq, hji, hm10], by simp [RAMState.setMem_eq, hne_u, hm11]⟩
      · have hmem1_eq : ((((s.setReg 30 i).setReg 32 u).setMem 10 i u).setMem 11 u i).mem 1 u =
            s.mem 1 u := by
          simp [RAMState.setMem_eq]
        rw [hmem1_eq]
        simp only [max_le_iff]
        repeat' apply And.intro
        all_goals omega)
    st1a
    ⟨Nat.zero_le _, by simp [st1a, K, hinv.1], by simp [st1a, M, hinv.2.2.1], by simp [st1a],
     by
       simp only [st1a, RAMState.setReg_regs_self]
       by_cases hN0 : N = 0
       · have hnil : D'.vList = [] := List.eq_nil_of_length_eq_zero hN0
         have := hinv.2.2.2.1
         simp only [hnil, ↓reduceDIte] at this
         simp only [hN0, Nat.not_lt_zero, ↓reduceDIte]
         exact this.1
       · have hne : D'.vList ≠ [] := fun h ↦ hN0 (by simp [N, h])
         have hpos : 0 < N := Nat.pos_of_ne_zero hN0
         have := hinv.2.2.2.1; simp only [hne, ↓reduceDIte] at this
         simp only [hpos, ↓reduceDIte, this.1, List.head_eq_getElem_zero]
     , fun _ _ _ ↦ rfl, fun b hb a ↦ hzero6 b (by omega) a, fun _ hi _ ↦ by omega⟩
  rcases hpWalk : RAMProg.execFor 30 (csrWalkBody.exec inp) N 0 st1a with ⟨stW, sW, mW⟩
  rw [hpWalk] at hWalk; dsimp only at hWalk
  rcases hWalk with ⟨⟨_, hW0, hW4, hW16, _, hWlo, hWhi, hWmap⟩, hsW, hmW⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsW
  have hW_idxOf : ∀ u ∈ D'.vList, stW.mem 11 u = D'.vList.idxOf u := fun u hu ↦ by
    have hlt := List.idxOf_lt_length_of_mem hu
    have hg := List.getElem_idxOf hlt
    have hm := (hWmap (D'.vList.idxOf u) hlt hlt).2
    rwa [hg] at hm
  dsimp only [N, st1a]
  exact ⟨hW0, hW4, hW16, hWlo, hWhi, fun i hi ↦ hWmap i hi hi, hW_idxOf, hsW, hmW⟩

private theorem csr_cnt_phase {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D' : DynGraphDB Sym) (inp : RAMInput) (st stW : RAMState) (hinv : DynStateInv D' st)
    (hW0 : stW.regs 0 = Fintype.card Sym + 1) (hW4 : stW.regs 4 = D'.edges.card)
    (hW16 : stW.regs 16 = D'.vList.length)
    (hWlo : ∀ b < 6, ∀ a, stW.mem b a = st.mem b a)
    (hWhi : ∀ b ≥ 12, ∀ a, stW.mem b a = 0)
    (hW_idxOf : ∀ u ∈ D'.vList, stW.mem 11 u = D'.vList.idxOf u)
    (Z : ℕ) (h100_Z : 100 ≤ Z) (hK_Z : Fintype.card Sym + 1 ≤ Z) (hM1_Z : D'.edges.card + 1 ≤ Z)
    (hNK_Z : D'.vList.length * (Fintype.card Sym + 1) ≤ Z) (hV_Z : ∀ u ∈ D'.vList, u ≤ Z) :
    let st2a := ((stW.setMem 21 0 D'.vList.length).setMem 21 1 (Fintype.card Sym + 1)).setMem
      21 2 D'.edges.card
    let (stC, sC, mC) := RAMProg.execFor 30 (csrCntBody.exec inp) D'.edges.card 0 st2a
    stC.regs 0 = Fintype.card Sym + 1 ∧ stC.regs 4 = D'.edges.card ∧
    stC.regs 16 = D'.vList.length ∧
    (∀ b, b ≠ 20 → ∀ a, stC.mem b a = st2a.mem b a) ∧
    (∀ slot, stC.mem 20 slot =
      ((List.range D'.edges.card).filter (fun k ↦ decide (csrSlotOf D' st k = slot))).length) ∧
    (∀ (u : Fin D'.vList.length) (c : Fin (Fintype.card Sym + 1)),
      stC.mem 20 (u.val * (Fintype.card Sym + 1) + c.val) =
        ((compactDB D' st hinv).adj u (optionCode.symm c)).length) ∧
    (∀ s ≤ D'.vList.length * (Fintype.card Sym + 1),
      (∑ i ∈ Finset.range s, stC.mem 20 i) ≤ D'.edges.card) ∧
    sC ≤ D'.edges.card + D'.edges.card * 12 ∧ mC ≤ max D'.edges.card Z := by
  intro st2a
  set N := D'.vList.length
  set K := Fintype.card Sym + 1
  set M := D'.edges.card
  set Dc := compactDB D' st hinv
  have hCnt := RAMProg.execFor_inv 30 (csrCntBody.exec inp) M
    (fun m s ↦
      s.regs 0 = K ∧ s.regs 4 = M ∧ s.regs 16 = N ∧
      (∀ b, b ≠ 20 → ∀ a, s.mem b a = st2a.mem b a) ∧
      (∀ slot, s.mem 20 slot =
        ((List.range m).filter (fun k ↦ decide (csrSlotOf D' st k = slot))).length))
    (fun _ ↦ 12) Z
    (fun k hk s ⟨h0, h4, h16, hoth, hdeg⟩ ↦ by
      obtain ⟨lk, hlk, h3k, hek, _⟩ := hinv.2.2.2.2.2.1 k hk
      have huV : st.mem 2 k ∈ D'.vList := (D'.edges_wf _ hek).1
      have hu_Z : st.mem 2 k ≤ Z := hV_Z _ huV
      have hidx_lt : D'.vList.idxOf (st.mem 2 k) < N := List.idxOf_lt_length_of_mem huV
      have hmem2 : s.mem 2 k = st.mem 2 k := by
        rw [hoth 2 (by decide)]; simp [st2a, RAMState.setMem_eq, hWlo 2 (by omega)]
      have hmem3 : s.mem 3 k = st.mem 3 k := by
        rw [hoth 3 (by decide)]; simp [st2a, RAMState.setMem_eq, hWlo 3 (by omega)]
      have hmem11 : s.mem 11 (st.mem 2 k) = D'.vList.idxOf (st.mem 2 k) := by
        rw [hoth 11 (by decide)]; simp [st2a, RAMState.setMem_eq, hW_idxOf _ huV]
      have hslot_lt : csrSlotOf D' st k < N * K := by
        dsimp only [csrSlotOf, N, K]; rw [h3k]
        calc D'.vList.idxOf (st.mem 2 k) * (Fintype.card Sym + 1) + (lk + 1)
            < D'.vList.idxOf (st.mem 2 k) * (Fintype.card Sym + 1) + (Fintype.card Sym + 1) := by
              omega
          _ = (D'.vList.idxOf (st.mem 2 k) + 1) * (Fintype.card Sym + 1) := by ring
          _ ≤ D'.vList.length * (Fintype.card Sym + 1) := Nat.mul_le_mul_right _ hidx_lt
      have hdeg_le : s.mem 20 (csrSlotOf D' st k) ≤ k := by
        rw [hdeg]; exact (List.length_filter_le _ _).trans (by simp)
      dsimp [-ne_eq, csrCntBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 31),
        RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 32),
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 33),
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 32),
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 31),
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 30),
        RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 33),
        RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 35),
        h0, hmem2, hmem3, hmem11]
      refine ⟨⟨by simp [h0], by simp [h4], by simp [h16],
        fun b hb a ↦ by simp [RAMState.setMem_eq, hb, hoth b hb a], fun slot ↦ ?_⟩, by omega, ?_⟩
      · rw [filter_range_prefix_step]
        have haddr : D'.vList.idxOf (st.mem 2 k) * K + st.mem 3 k = csrSlotOf D' st k := rfl
        rw [haddr]
        by_cases hs : slot = csrSlotOf D' st k
        · subst hs; simp [RAMState.setMem_eq, hdeg]
        · have hne : csrSlotOf D' st k ≠ slot := Ne.symm hs
          simp [RAMState.setMem_eq, hs, hne, hdeg]
      · have hslot_Z : D'.vList.idxOf (st.mem 2 k) * K + st.mem 3 k ≤ Z := by
          have : D'.vList.idxOf (st.mem 2 k) * K + st.mem 3 k = csrSlotOf D' st k := rfl
          have hNK : N * K ≤ Z := hNK_Z
          omega
        have hkZ : k ≤ Z := by dsimp only [M] at hk; omega
        have h3kZ : st.mem 3 k ≤ Z := by rw [h3k]; omega
        have hidxZ : D'.vList.idxOf (st.mem 2 k) ≤ Z := by
          have := Nat.le_mul_of_pos_right (D'.vList.idxOf (st.mem 2 k))
            (by dsimp [K]; omega : 0 < K)
          dsimp only [N, K] at hidx_lt ⊢; omega
        have hprodZ : D'.vList.idxOf (st.mem 2 k) * K ≤ Z := by
          have : D'.vList.idxOf (st.mem 2 k) * K ≤ csrSlotOf D' st k := Nat.le_add_right _ _
          omega
        have hdeg_eq : s.mem 20 (D'.vList.idxOf (st.mem 2 k) * K + st.mem 3 k) ≤ k := hdeg_le
        have h20v : s.mem 20 (D'.vList.idxOf (st.mem 2 k) * K + st.mem 3 k) ≤ Z := by omega
        have h20v1 : s.mem 20 (D'.vList.idxOf (st.mem 2 k) * K + st.mem 3 k) + 1 ≤ Z := by omega
        simp only [max_le_iff]
        repeat' apply And.intro
        all_goals omega)
    st2a
    ⟨hW0, hW4, hW16, fun _ _ _ ↦ rfl, fun slot ↦ by simp [st2a, RAMState.setMem_eq,
      hWhi 20 (by omega)]⟩
  rcases hpCnt : RAMProg.execFor 30 (csrCntBody.exec inp) M 0 st2a with ⟨stC, sC, mC⟩
  rw [hpCnt] at hCnt; dsimp only at hCnt
  rcases hCnt with ⟨⟨hC0, hC4, hC16, hCoth, hCdeg⟩, hsC, hmC⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsC
  have hfinRange_val : (List.finRange M).map Fin.val = List.range M := by
    apply List.ext_getElem (by simp); intro i hi _; simp
  have hDeg_eq_adj : ∀ (u : Fin N) (c : Fin K),
      stC.mem 20 (u.val * K + c.val) = (Dc.adj u (optionCode.symm c)).length := by
    intro u c
    rw [hCdeg]
    cases hc : c.val with
    | zero =>
      have hoc : optionCode.symm c = none :=
        optionCode.symm_apply_eq.mpr (Fin.ext (by simp [hc]))
      rw [hoc]
      have hempty : (List.range M).filter (fun k ↦ decide (csrSlotOf D' st k = u.val * K + 0)) =
          [] := by
        rw [List.filter_eq_nil_iff]
        intro k hk
        rw [List.mem_range] at hk
        obtain ⟨lk, hlk, h3k, _, _⟩ := hinv.2.2.2.2.2.1 k hk
        simp only [decide_eq_true_eq, csrSlotOf, h3k, Nat.add_zero]
        intro heq
        have hmod := congrArg (· % K) heq
        rw [Nat.mul_comm _ K, Nat.mul_add_mod, Nat.mul_mod_left,
          Nat.mod_eq_of_lt (by dsimp [K]; omega : lk + 1 < K)] at hmod
        omega
      rw [hempty]; rfl
    | succ l =>
      have hl : l < Fintype.card Sym := by have := c.isLt; omega
      have hoc : optionCode.symm c = some ((Fintype.equivFin Sym).symm ⟨l, hl⟩) :=
        optionCode.symm_apply_eq.mpr (Fin.ext (by simp [hc]))
      rw [hoc]
      dsimp only [Dc, compactDB]
      rw [List.length_pmap, csr_activeEdge_filter_raw D' st hinv u hl, List.length_map]
      have h2 : ((List.finRange M).filter fun k ↦ decide (csrSlotOf D' st k.val =
            u.val * K + (l + 1))).length =
          ((List.range M).filter fun k ↦ decide (csrSlotOf D' st k =
            u.val * K + (l + 1))).length := by
        rw [← hfinRange_val, List.filter_map, List.length_map]; rfl
      exact h2.symm
  have hSum_le : ∀ s ≤ N * K, (∑ i ∈ Finset.range s, stC.mem 20 i) ≤ M := by
    intro s hs
    have htot : ∑ i ∈ Finset.range (N * K), stC.mem 20 i = M := by
      have hsum : ∑ i ∈ Finset.range (N * K),
          ((List.range M).filter fun k ↦ decide (csrSlotOf D' st k = i)).length =
          ((List.range M).filter fun k ↦ decide (csrSlotOf D' st k < N * K)).length := by
        clear * -
        induction (N * K) with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          have hdisj : ∀ xs : List ℕ,
              (xs.filter fun k ↦ decide (csrSlotOf D' st k < n)).length +
              (xs.filter fun k ↦ decide (csrSlotOf D' st k = n)).length =
              (xs.filter fun k ↦ decide (csrSlotOf D' st k < n + 1)).length := by
            intro xs; induction xs with
            | nil => simp
            | cons x xs ihx =>
              simp only [List.filter_cons]
              by_cases h1 : csrSlotOf D' st x < n
              · have h2 : ¬ csrSlotOf D' st x = n := by omega
                have h3 : csrSlotOf D' st x < n + 1 := by omega
                simp only [h1, h2, h3, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
                  List.length_cons]; omega
              · by_cases h2 : csrSlotOf D' st x = n
                · have h1' : decide (csrSlotOf D' st x < n) = false := decide_eq_false h1
                  have h2' : decide (csrSlotOf D' st x = n) = true := decide_eq_true h2
                  have h3' : decide (csrSlotOf D' st x < n + 1) = true := decide_eq_true (by omega)
                  simp only [h1', h2', h3', Bool.false_eq_true, ↓reduceIte, List.length_cons]
                  omega
                · have h3 : ¬ csrSlotOf D' st x < n + 1 := by omega
                  simp only [h1, h2, h3, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
          exact hdisj _
      have hall : (List.range M).filter (fun k ↦ decide (csrSlotOf D' st k < N * K)) =
          List.range M := by
        rw [List.filter_eq_self]
        intro k hk
        rw [List.mem_range] at hk
        obtain ⟨lk, hlk, h3k, hek, _⟩ := hinv.2.2.2.2.2.1 k hk
        have hidx := List.idxOf_lt_length_of_mem (D'.edges_wf _ hek).1
        simp only [decide_eq_true_eq, csrSlotOf, h3k]
        calc D'.vList.idxOf (st.mem 2 k) * K + (lk + 1)
            < D'.vList.idxOf (st.mem 2 k) * K + K := by dsimp [K]; omega
          _ = (D'.vList.idxOf (st.mem 2 k) + 1) * K := by ring
          _ ≤ N * K := Nat.mul_le_mul_right K hidx
      have : ∑ i ∈ Finset.range (N * K), stC.mem 20 i =
          ∑ i ∈ Finset.range (N * K), ((List.range M).filter fun k ↦ decide (csrSlotOf D' st k =
            i)).length :=
        Finset.sum_congr rfl fun i _ ↦ hCdeg i
      rw [this, hsum, hall, List.length_range]
    calc ∑ i ∈ Finset.range s, stC.mem 20 i
        ≤ ∑ i ∈ Finset.range (N * K), stC.mem 20 i :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hs)
      _ = M := htot
  dsimp only [N, K, M]
  exact ⟨hC0, hC4, hC16, hCoth, hCdeg, hDeg_eq_adj, hSum_le, hsC, hmC⟩

private theorem csr_pfx_phase (N K M : ℕ) (inp : RAMInput) (stC : RAMState)
    (hC0 : stC.regs 0 = K) (hC4 : stC.regs 4 = M) (hC16 : stC.regs 16 = N)
    (hC22 : ∀ i, stC.mem 22 i = 0) (hC25 : ∀ i, stC.mem 25 i = 0)
    (hSum_le : ∀ s ≤ N * K, (∑ i ∈ Finset.range s, stC.mem 20 i) ≤ M)
    (Z : ℕ) (h100_Z : 100 ≤ Z) (hNK_Z : N * K ≤ Z) (hM_Z : M ≤ Z) :
    let stP0 := (stC.setReg 31 (N * K)).setReg 32 0
    let (stP, sP, mP) := RAMProg.execFor 30 (csrPfxBody.exec inp) (N * K) 0 stP0
    stP.regs 0 = K ∧ stP.regs 4 = M ∧ stP.regs 16 = N ∧ stP.regs 31 = N * K ∧
    stP.regs 32 = ∑ i ∈ Finset.range (N * K), stC.mem 20 i ∧
    (∀ b, b ≠ 22 → b ≠ 25 → ∀ a, stP.mem b a = stC.mem b a) ∧
    (∀ i < N * K, stP.mem 22 i = ∑ j ∈ Finset.range i, stC.mem 20 j ∧
      stP.mem 25 i = ∑ j ∈ Finset.range i, stC.mem 20 j) ∧
    (∀ i ≥ N * K, stP.mem 22 i = 0 ∧ stP.mem 25 i = 0) ∧
    sP ≤ N * K + N * K * 7 ∧ mP ≤ max (N * K) Z := by
  intro stP0
  have hPfx := RAMProg.execFor_inv 30 (csrPfxBody.exec inp) (N * K)
    (fun idx s ↦
      s.regs 0 = K ∧ s.regs 4 = M ∧ s.regs 16 = N ∧ s.regs 31 = N * K ∧
      s.regs 32 = ∑ i ∈ Finset.range idx, stC.mem 20 i ∧
      (∀ b, b ≠ 22 → b ≠ 25 → ∀ a, s.mem b a = stC.mem b a) ∧
      (∀ i < idx, s.mem 22 i = ∑ j ∈ Finset.range i, stC.mem 20 j ∧
        s.mem 25 i = ∑ j ∈ Finset.range i, stC.mem 20 j) ∧
      (∀ i ≥ idx, s.mem 22 i = 0 ∧ s.mem 25 i = 0))
    (fun _ ↦ 7) Z
    (fun idx hidx s ⟨h0, h4, h16, h31, h32, hoth, hdone, hrest⟩ ↦ by
      have hacc_le : ∑ j ∈ Finset.range idx, stC.mem 20 j ≤ M := hSum_le idx hidx.le
      have hnext_le : ∑ j ∈ Finset.range (idx + 1), stC.mem 20 j ≤ M := hSum_le (idx + 1) hidx
      have hsum_step : (∑ i ∈ Finset.range idx, stC.mem 20 i) + stC.mem 20 idx ≤ M := by
        rwa [← Finset.sum_range_succ]
      have hdeg_le : stC.mem 20 idx ≤ M := by omega
      have hm20 : s.mem 20 idx = stC.mem 20 idx := hoth 20 (by decide) (by decide) idx
      dsimp [-ne_eq, csrPfxBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self, RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 30),
        RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 33), RAMState.setMem_eq,
        show (20 : ℕ) ≠ 25 by decide, show (20 : ℕ) ≠ 22 by decide, false_and, ↓reduceIte,
        RAMState.setReg_mem, h32, hm20]
      refine ⟨⟨by simp [h0], by simp [h4], by simp [h16], by simp [h31],
        by simp [Finset.sum_range_succ],
        fun b hb1 hb2 a ↦ by simp [hb1, hb2, hoth b hb1 hb2 a],
        fun i hi ↦ ?_, fun i hi ↦ ?_⟩, by omega, ?_⟩
      · by_cases hii : i = idx
        · subst hii; simp
        · obtain ⟨h22, h25⟩ := hdone i (by omega)
          exact ⟨by simp [hii, h22], by simp [hii, h25]⟩
      · have hne : i ≠ idx := by omega
        obtain ⟨h22, h25⟩ := hrest i (by omega)
        exact ⟨by simp [hne, h22], by simp [hne, h25]⟩
      · have hidxZ : idx ≤ Z := by omega
        have hsumZ : ∑ i ∈ Finset.range idx, stC.mem 20 i ≤ Z := by omega
        have hdegZ : stC.mem 20 idx ≤ Z := by omega
        have hstepZ : (∑ i ∈ Finset.range idx, stC.mem 20 i) + stC.mem 20 idx ≤ Z := by omega
        simp only [max_le_iff]
        repeat' apply And.intro
        all_goals omega)
    stP0
    ⟨by simp [stP0, hC0], by simp [stP0, hC4], by simp [stP0, hC16], by simp [stP0],
     by simp [stP0], fun _ _ _ _ ↦ rfl, fun _ hi ↦ by omega,
     fun i _ ↦ ⟨by simp [stP0, hC22], by simp [stP0, hC25]⟩⟩
  rcases hpPfx : RAMProg.execFor 30 (csrPfxBody.exec inp) (N * K) 0 stP0 with ⟨stP, sP, mP⟩
  rw [hpPfx] at hPfx; dsimp only at hPfx
  rcases hPfx with ⟨⟨hP0, hP4, hP16, hP31, hP32, hPoth, hPdone, hPrest⟩, hsP, hmP⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsP
  dsimp only
  exact ⟨hP0, hP4, hP16, hP31, hP32, hPoth, hPdone, hPrest, hsP, hmP⟩

private theorem csr_scat_phase {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D' : DynGraphDB Sym) (inp : RAMInput) (st stC stP : RAMState) (hinv : DynStateInv D' st)
    (hlo : ∀ b < 6, ∀ a, stC.mem b a = st.mem b a)
    (hC_idxOf : ∀ u ∈ D'.vList, stC.mem 11 u = D'.vList.idxOf u)
    (hCdeg : ∀ slot, stC.mem 20 slot =
      ((List.range D'.edges.card).filter (fun k ↦ decide (csrSlotOf D' st k = slot))).length)
    (hDeg_eq_adj : ∀ (u : Fin D'.vList.length) (c : Fin (Fintype.card Sym + 1)),
      stC.mem 20 (u.val * (Fintype.card Sym + 1) + c.val) =
        ((compactDB D' st hinv).adj u (optionCode.symm c)).length)
    (hSum_le : ∀ s ≤ D'.vList.length * (Fintype.card Sym + 1),
      (∑ i ∈ Finset.range s, stC.mem 20 i) ≤ D'.edges.card)
    (hP0 : stP.regs 0 = Fintype.card Sym + 1) (hP4 : stP.regs 4 = D'.edges.card)
    (hP16 : stP.regs 16 = D'.vList.length)
    (hP32 : stP.regs 32 = ∑ i ∈ Finset.range (D'.vList.length * (Fintype.card Sym + 1)),
      stC.mem 20 i)
    (hPoth : ∀ b, b ≠ 22 → b ≠ 25 → ∀ a, stP.mem b a = stC.mem b a)
    (hPdone : ∀ i < D'.vList.length * (Fintype.card Sym + 1),
      stP.mem 22 i = ∑ j ∈ Finset.range i, stC.mem 20 j ∧
      stP.mem 25 i = ∑ j ∈ Finset.range i, stC.mem 20 j)
    (hC23_zero : ∀ p, stC.mem 23 p = 0)
    (Z : ℕ) (h100_Z : 100 ≤ Z) (hK_Z : Fintype.card Sym + 1 ≤ Z) (hM1_Z : D'.edges.card + 1 ≤ Z)
    (hNK_Z : D'.vList.length * (Fintype.card Sym + 1) ≤ Z) (hV_Z : ∀ u ∈ D'.vList, u ≤ Z) :
    let stP1 := stP.setMem 22 (D'.vList.length * (Fintype.card Sym + 1)) (stP.regs 32)
    let (stSc, sSc, mSc) := RAMProg.execFor 30 (csrScatBody.exec inp) D'.edges.card 0 stP1
    stSc.regs 0 = Fintype.card Sym + 1 ∧ stSc.regs 4 = D'.edges.card ∧
    stSc.regs 16 = D'.vList.length ∧
    (∀ b, b ≠ 23 → b ≠ 25 → ∀ a, stSc.mem b a = stP1.mem b a) ∧
    (∀ p ≥ D'.edges.card, stSc.mem 23 p = 0) ∧
    (∀ i ≤ D'.vList.length * (Fintype.card Sym + 1),
      stSc.mem 22 i = (encodeAdjGraph (compactDB D' st hinv).toAdjSigmaGraph).read 1 i) ∧
    (∀ p < D'.edges.card,
      stSc.mem 23 p = (encodeAdjGraph (compactDB D' st hinv).toAdjSigmaGraph).read 2 p) ∧
    sSc ≤ D'.edges.card + D'.edges.card * 17 ∧ mSc ≤ max D'.edges.card Z := by
  intro stP1
  set N := D'.vList.length
  set K := Fintype.card Sym + 1
  set M := D'.edges.card
  set Dc := compactDB D' st hinv
  have hP1_off : ∀ i ≤ N * K, stP1.mem 22 i = ∑ j ∈ Finset.range i, stC.mem 20 j := fun i hi ↦ by
    by_cases heq : i = D'.vList.length * (Fintype.card Sym + 1)
    · subst heq; simp [stP1, RAMState.setMem_eq, hP32, N, K]
    · have hlt : i < N * K := by dsimp only [N, K] at hi ⊢; omega
      simp [stP1, RAMState.setMem_eq, heq, (hPdone i hlt).1]
  have hScat := RAMProg.execFor_inv 30 (csrScatBody.exec inp) M
    (fun m s ↦
      s.regs 0 = K ∧ s.regs 4 = M ∧ s.regs 16 = N ∧
      (∀ b, b ≠ 23 → b ≠ 25 → ∀ a, s.mem b a = stP1.mem b a) ∧
      (∀ slot < N * K,
        let pref := ((List.range m).filter (fun k ↦ decide (csrSlotOf D' st k = slot)))
        s.mem 25 slot = stP1.mem 22 slot + pref.length ∧
        ∀ (j : ℕ) (hj : j < pref.length),
          s.mem 23 (stP1.mem 22 slot + j) = D'.vList.idxOf (st.mem 4 (pref[j]'hj))) ∧
      (∀ p ≥ M, s.mem 23 p = 0))
    (fun _ ↦ 17) Z
    (fun k hk s ⟨h0, h4, h16, hoth, hsc, hhi23⟩ ↦ by
      obtain ⟨lk, hlk, h3k, hek, _⟩ := hinv.2.2.2.2.2.1 k hk
      have ⟨huV, hvV⟩ := D'.edges_wf _ hek
      have hu_Z : st.mem 2 k ≤ Z := hV_Z _ huV
      have hv_Z : st.mem 4 k ≤ Z := hV_Z _ hvV
      have hu_lt : D'.vList.idxOf (st.mem 2 k) < N := List.idxOf_lt_length_of_mem huV
      have hv_lt : D'.vList.idxOf (st.mem 4 k) < N := List.idxOf_lt_length_of_mem hvV
      have hslot_lt : csrSlotOf D' st k < N * K := by
        dsimp only [csrSlotOf, N, K]; rw [h3k]
        calc D'.vList.idxOf (st.mem 2 k) * (Fintype.card Sym + 1) + (lk + 1)
            < D'.vList.idxOf (st.mem 2 k) * (Fintype.card Sym + 1) + (Fintype.card Sym + 1) := by
              omega
          _ = (D'.vList.idxOf (st.mem 2 k) + 1) * (Fintype.card Sym + 1) := by ring
          _ ≤ D'.vList.length * (Fintype.card Sym + 1) := Nat.mul_le_mul_right _ hu_lt
      have hm2 : s.mem 2 k = st.mem 2 k := by
        rw [hoth 2 (by decide) (by decide)]
        simp [stP1, RAMState.setMem_eq, hPoth 2 (by decide) (by decide), hlo 2 (by omega)]
      have hm3 : s.mem 3 k = st.mem 3 k := by
        rw [hoth 3 (by decide) (by decide)]
        simp [stP1, RAMState.setMem_eq, hPoth 3 (by decide) (by decide), hlo 3 (by omega)]
      have hm4 : s.mem 4 k = st.mem 4 k := by
        rw [hoth 4 (by decide) (by decide)]
        simp [stP1, RAMState.setMem_eq, hPoth 4 (by decide) (by decide), hlo 4 (by omega)]
      have hm11u : s.mem 11 (st.mem 2 k) = D'.vList.idxOf (st.mem 2 k) := by
        rw [hoth 11 (by decide) (by decide)]
        simp [stP1, RAMState.setMem_eq, hPoth 11 (by decide) (by decide), hC_idxOf _ huV]
      have hm11v : s.mem 11 (st.mem 4 k) = D'.vList.idxOf (st.mem 4 k) := by
        rw [hoth 11 (by decide) (by decide)]
        simp [stP1, RAMState.setMem_eq, hPoth 11 (by decide) (by decide), hC_idxOf _ hvV]
      obtain ⟨hcur_eq, hbuf_eq⟩ := hsc (csrSlotOf D' st k) hslot_lt
      set prefk := (List.range k).filter (fun j ↦ decide (csrSlotOf D' st j = csrSlotOf D' st k))
      have hprefk_lt : prefk.length < stC.mem 20 (csrSlotOf D' st k) := by
        rw [hCdeg]
        have hsub : (List.range (k + 1)).filter
            (fun j ↦ decide (csrSlotOf D' st j = csrSlotOf D' st k)) = prefk ++ [k] := by
          rw [filter_range_prefix_step]; simp [prefk]
        have hle : ((List.range (k + 1)).filter
            (fun j ↦ decide (csrSlotOf D' st j = csrSlotOf D' st k))).length ≤
            ((List.range M).filter
              (fun j ↦ decide (csrSlotOf D' st j = csrSlotOf D' st k))).length := by
          have : List.range M = List.range (k + 1) ++
              (List.range (M - (k + 1))).map (fun x ↦ (k + 1) + x) := by
            conv_lhs => rw [show M = (k + 1) + (M - (k + 1)) by omega]
            exact List.range_add
          dsimp only [M] at this ⊢
          rw [this, List.filter_append, List.length_append]; omega
        rw [hsub, List.length_append, List.length_singleton] at hle; omega
      have hp_lt_M : stP1.mem 22 (csrSlotOf D' st k) + prefk.length < M := by
        dsimp only [N, K, M] at hslot_lt hSum_le hP1_off ⊢
        have h1 := hP1_off (csrSlotOf D' st k) hslot_lt.le
        have h2 := hSum_le (csrSlotOf D' st k + 1) hslot_lt
        rw [Finset.sum_range_succ] at h2
        omega
      dsimp [-ne_eq, csrScatBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 31),
        RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 32),
        RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 33),
        RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 32),
        RAMState.setReg_regs_ne _ (by decide : (33 : ℕ) ≠ 34),
        RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 35),
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 35),
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 34),
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 33),
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 32),
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 31),
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 30),
        RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 35),
        RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 34),
        RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 33),
        RAMState.setReg_regs_ne _ (by decide : (35 : ℕ) ≠ 37),
        RAMState.setReg_regs_ne _ (by decide : (35 : ℕ) ≠ 36),
        RAMState.setReg_regs_ne _ (by decide : (36 : ℕ) ≠ 37),
        h0, hm2, hm3, hm4, hm11u, hm11v]
      have hslot_eq : D'.vList.idxOf (st.mem 2 k) * (Fintype.card Sym + 1) + st.mem 3 k =
          csrSlotOf D' st k := rfl
      have h37_eq : s.mem 25 (csrSlotOf D' st k) = stP1.mem 22 (csrSlotOf D' st k) + prefk.length :=
        hcur_eq
      refine ⟨⟨by simp [h0], by simp [h4], by simp [h16],
        fun b hb1 hb2 a ↦ by simp [RAMState.setMem_eq, hb1, hb2, hoth b hb1 hb2 a],
        fun slot hslot ↦ ?_, fun p hp ↦ ?_⟩, by omega, ?_⟩
      · rw [filter_range_prefix_step, hslot_eq]
        by_cases hs : slot = csrSlotOf D' st k
        · subst hs
          simp only [decide_true, ↓reduceIte, List.length_append, List.length_singleton]
          refine ⟨by simp only [RAMState.setMem_eq, true_and, ↓reduceIte]; rw [h37_eq]; rfl,
            fun j hj ↦ ?_⟩
          by_cases hjl : j < prefk.length
          · rw [List.getElem_append_left hjl]
            have hne : stP1.mem 22 (csrSlotOf D' st k) + j ≠ s.mem 25 (csrSlotOf D' st k) := by
              rw [h37_eq]; omega
            simp only [RAMState.setMem_eq, show (23 : ℕ) ≠ 25 by decide, false_and, ↓reduceIte,
              hne]
            exact hbuf_eq j hjl
          · have hj' : j < prefk.length + 1 := hj
            have hjeq : j = prefk.length := by omega
            subst hjeq
            rw [List.getElem_append_right le_rfl]
            simp [RAMState.setMem_eq, h37_eq]
        · have hne : csrSlotOf D' st k ≠ slot := Ne.symm hs
          simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hcs, hbs⟩ := hsc slot hslot
          refine ⟨by simp [RAMState.setMem_eq, hs, hcs], fun j hj ↦ ?_⟩
          have hne_addr : stP1.mem 22 slot + j ≠ s.mem 25 (csrSlotOf D' st k) := by
            rw [h37_eq]
            have hj_lt : j < stC.mem 20 slot := by
              have hlen_le : ((List.range k).filter
                  (fun x ↦ decide (csrSlotOf D' st x = slot))).length ≤
                  ((List.range M).filter
                    (fun x ↦ decide (csrSlotOf D' st x = slot))).length := by
                have : List.range M = List.range k ++
                    (List.range (M - k)).map (fun x ↦ k + x) := by
                  conv_lhs => rw [show M = k + (M - k) by omega]; exact List.range_add
                rw [this, List.filter_append, List.length_append]; omega
              dsimp only [M] at hlen_le
              rw [hCdeg]
              exact hj.trans_le hlen_le
            have hslot_lt' : csrSlotOf D' st k ≤ D'.vList.length * (Fintype.card Sym + 1) := by
              have := hslot_lt.le; dsimp only [N, K] at this; exact this
            have hslot' : slot ≤ D'.vList.length * (Fintype.card Sym + 1) := by
              have := hslot.le; dsimp only [N, K] at this; exact this
            rcases Nat.lt_or_gt_of_ne hs with hlt | hgt
            · have h1 := hP1_off slot hslot'
              have h2 := hP1_off (csrSlotOf D' st k) hslot_lt'
              have hle : ∑ i ∈ Finset.range (slot + 1), stC.mem 20 i ≤
                  ∑ i ∈ Finset.range (csrSlotOf D' st k), stC.mem 20 i :=
                Finset.sum_le_sum_of_subset (Finset.range_mono hlt)
              rw [Finset.sum_range_succ] at hle; omega
            · have h1 := hP1_off slot hslot'
              have h2 := hP1_off (csrSlotOf D' st k) hslot_lt'
              have hle : ∑ i ∈ Finset.range (csrSlotOf D' st k + 1), stC.mem 20 i ≤
                  ∑ i ∈ Finset.range slot, stC.mem 20 i :=
                Finset.sum_le_sum_of_subset (Finset.range_mono hgt)
              rw [Finset.sum_range_succ] at hle; omega
          simp [RAMState.setMem_eq, hne_addr, hbs j hj]
      · rw [hslot_eq]
        have hne : p ≠ s.mem 25 (csrSlotOf D' st k) := by
          rw [h37_eq]; dsimp only [M] at hp; omega
        simp [RAMState.setMem_eq, hne, hhi23 p hp]
      · have hslot_Z : csrSlotOf D' st k ≤ Z := by
          have : N * K ≤ Z := hNK_Z
          omega
        have hkZ : k ≤ Z := by dsimp only [M] at hk; omega
        have h3kZ : st.mem 3 k ≤ Z := by rw [h3k]; omega
        have huIdx_Z : D'.vList.idxOf (st.mem 2 k) ≤ Z :=
          (Nat.le_mul_of_pos_right _ (by dsimp [K]; omega : 0 < K)).trans
            ((Nat.mul_le_mul_right K hu_lt.le).trans hNK_Z)
        have hvIdx_Z : D'.vList.idxOf (st.mem 4 k) ≤ Z :=
          (Nat.le_mul_of_pos_right _ (by dsimp [K]; omega : 0 < K)).trans
            ((Nat.mul_le_mul_right K hv_lt.le).trans hNK_Z)
        have hprod_Z : D'.vList.idxOf (st.mem 2 k) * (Fintype.card Sym + 1) ≤ Z := by
          have : D'.vList.idxOf (st.mem 2 k) * (Fintype.card Sym + 1) ≤ csrSlotOf D' st k :=
            Nat.le_add_right _ _
          omega
        have h37_le : s.mem 25 (csrSlotOf D' st k) ≤ M := by rw [h37_eq]; omega
        have h37_Z : s.mem 25 (csrSlotOf D' st k) ≤ Z := h37_le.trans (by dsimp only [M]; omega)
        have h37_1_Z : s.mem 25 (csrSlotOf D' st k) + 1 ≤ Z :=
          (Nat.add_le_add_right h37_le 1).trans hM1_Z
        rw [hslot_eq]; dsimp only [K]; simp only [max_le_iff]
        repeat' apply And.intro
        all_goals omega)
    stP1
    ⟨hP0, hP4, hP16, fun _ _ _ _ ↦ rfl,
     fun slot hslot ↦ ⟨by
        have hne : slot ≠ D'.vList.length * (Fintype.card Sym + 1) := by
          dsimp only [N, K] at hslot; omega
        dsimp only [N, K] at hslot
        simp [stP1, RAMState.setMem_eq, hne, (hPdone slot hslot).1, (hPdone slot hslot).2],
       fun _ hj ↦ by simp at hj⟩,
     fun p _ ↦ by
       simp only [stP1, RAMState.setMem_eq, show (23 : ℕ) ≠ 22 by decide, false_and, ↓reduceIte]
       rw [hPoth 23 (by decide) (by decide), hC23_zero]⟩
  rcases hpScat : RAMProg.execFor 30 (csrScatBody.exec inp) M 0 stP1 with ⟨stSc, sSc, mSc⟩
  rw [hpScat] at hScat; dsimp only at hScat
  rcases hScat with ⟨⟨hSc0, hSc4, hSc16, hScOth, hScBuf, hScHi23⟩, hsSc, hmSc⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsSc
  have hDc_M : Dc.toAdjSigmaGraph.toSigmaGraph.edges.card = M := compactDB_edges_card D' st hinv
  have hfinRange_val : (List.finRange M).map Fin.val = List.range M := by
    apply List.ext_getElem (by simp); intro i hi _; simp
  have hblk := csrLists_eq_of_blocks Dc.toAdjSigmaGraph (stSc.mem 22) (stSc.mem 23)
    (by rw [hScOth 22 (by decide) (by decide), hP1_off 0 (Nat.zero_le _)]; simp)
    (fun u c ↦ by
      have hslot_lt : u.val * K + c.val < N * K := by
        calc u.val * K + c.val < u.val * K + K := by omega
          _ = (u.val + 1) * K := by ring
          _ ≤ N * K := Nat.mul_le_mul_right K u.isLt
      have hm22_a : stSc.mem 22 (u.val * K + c.val) = stP1.mem 22 (u.val * K + c.val) :=
        hScOth 22 (by decide) (by decide) _
      have hm22_b : stSc.mem 22 (u.val * K + c.val + 1) =
          stP1.mem 22 (u.val * K + c.val + 1) := hScOth 22 (by decide) (by decide) _
      have hlen_eq : stC.mem 20 (u.val * K + c.val) =
          ((Dc.adj u (optionCode.symm c)).map Fin.val).length := by
        rw [List.length_map]; exact hDeg_eq_adj u c
      refine ⟨by rw [hm22_a, hm22_b, hP1_off _ hslot_lt, hP1_off _ hslot_lt.le,
        Finset.sum_range_succ, hlen_eq], fun j hj ↦ ?_⟩
      rw [hm22_a]
      obtain ⟨_, hbuf⟩ := hScBuf (u.val * K + c.val) hslot_lt
      have hpref_len : ((List.range M).filter (fun k ↦ decide (csrSlotOf D' st k =
        u.val * K + c.val))).length =
          ((Dc.adj u (optionCode.symm c)).map Fin.val).length := by
        rw [← hCdeg, hlen_eq]
      have hj' : j < ((List.range M).filter (fun k ↦ decide (csrSlotOf D' st k =
        u.val * K + c.val))).length := by omega
      rw [hbuf j hj']
      rcases c with ⟨cv, hcv⟩
      cases cv with
      | zero =>
        have hoc : optionCode.symm (⟨0, hcv⟩ : Fin K) = none :=
          optionCode.symm_apply_eq.mpr (Fin.ext (by simp))
        rw [hoc] at hj; simp [Dc, compactDB] at hj
      | succ l =>
        have hl : l < Fintype.card Sym := by omega
        have hoc : optionCode.symm (⟨l + 1, hcv⟩ : Fin K) =
            some ((Fintype.equivFin Sym).symm ⟨l, hl⟩) :=
          optionCode.symm_apply_eq.mpr (Fin.ext (by simp))
        simp only [hoc, Dc, compactDB, List.getElem_map, List.getElem_pmap]
        have hmap_eq : ((activeEdgeList D' st hinv).filter
              (fun e ↦ e.1 = D'.vList[u.val] ∧ e.2.1 = (Fintype.equivFin Sym).symm ⟨l, hl⟩)).map
              (fun e ↦ D'.vList.idxOf e.2.2) =
            ((List.range M).filter (fun k ↦ decide (csrSlotOf D' st k = u.val * K + (l + 1)))).map
              (fun k ↦ D'.vList.idxOf (st.mem 4 k)) := by
          rw [csr_activeEdge_filter_raw D' st hinv u hl, List.map_map,
            ← hfinRange_val, List.filter_map, List.map_map]
          rfl
        have hget := congrArg (fun xs ↦ xs[j]?) hmap_eq
        have hj_lhs : j < (((activeEdgeList D' st hinv).filter
            (fun e ↦ e.1 = D'.vList[u.val]'u.isLt ∧
              e.2.1 = (Fintype.equivFin Sym).symm ⟨l, hl⟩)).map
            (fun e ↦ D'.vList.idxOf e.2.2)).length := by
          rw [List.length_map]
          have hcard_eq : (Dc.adj u (some ((Fintype.equivFin Sym).symm ⟨l, hl⟩))).length =
              ((activeEdgeList D' st hinv).filter
                (fun e ↦ e.1 = D'.vList[u.val]'u.isLt ∧
                  e.2.1 = (Fintype.equivFin Sym).symm ⟨l, hl⟩)).length := by
            change (List.pmap _ _ _).length = _; exact List.length_pmap
          rw [← hcard_eq, ← hoc]; simpa only [List.length_map] using hj
        have hj_rhs : j < (((List.range M).filter
            (fun k ↦ decide (csrSlotOf D' st k = u.val * K + (l + 1)))).map
            (fun k ↦ D'.vList.idxOf (st.mem 4 k))).length := by
          rw [List.length_map]; exact hj'
        have hget' : (List.map (fun e ↦ D'.vList.idxOf e.2.2)
            (List.filter (fun e ↦ decide (e.1 = D'.vList[u.val]'u.isLt ∧
              e.2.1 = (Fintype.equivFin Sym).symm ⟨l, hl⟩))
              (activeEdgeList D' st hinv)))[j]? =
            (List.map (fun k ↦ D'.vList.idxOf (st.mem 4 k))
              (List.filter (fun k ↦ decide (csrSlotOf D' st k = u.val * K + (l + 1)))
                (List.range M)))[j]? := by
          convert hget using 2
        rw [List.getElem?_eq_getElem hj_lhs, List.getElem?_eq_getElem hj_rhs,
          List.getElem_map, List.getElem_map] at hget'
        exact Option.some.inj hget'.symm)
  dsimp only [N, K, M]
  exact ⟨hSc0, hSc4, hSc16, hScOth, hScHi23, hblk.1,
    fun p hp ↦ hblk.2 p (by rw [hDc_M]; exact hp), hsSc, hmSc⟩

private theorem csr_qcp_phase (N K M L : ℕ) (inp : RAMInput) (stSc : RAMState)
    (hSc0 : stSc.regs 0 = K) (hSc4 : stSc.regs 4 = M) (hSc16 : stSc.regs 16 = N)
    (hSc24 : ∀ i, stSc.mem 24 i = 0)
    (Z : ℕ) (h100_Z : 100 ≤ Z) (hL_Z : L ≤ Z) (htok_Z : ∀ i, inp.read 3 i ≤ Z) :
    let stQ0 := stSc.setReg 38 L
    let (stQ, sQ, mQ) := RAMProg.execFor 30 (csrQBody.exec inp) L 0 stQ0
    stQ.regs 0 = K ∧ stQ.regs 4 = M ∧ stQ.regs 16 = N ∧ stQ.regs 38 = L ∧
    (∀ b, b ≠ 24 → ∀ a, stQ.mem b a = stSc.mem b a) ∧
    (∀ i < L, stQ.mem 24 i = inp.read 3 i) ∧
    (∀ i ≥ L, stQ.mem 24 i = 0) ∧
    sQ ≤ L + L * 4 ∧ mQ ≤ max L Z := by
  intro stQ0
  have hQcp := RAMProg.execFor_inv 30 (csrQBody.exec inp) L
    (fun j s ↦
      s.regs 0 = K ∧ s.regs 4 = M ∧ s.regs 16 = N ∧ s.regs 38 = L ∧
      (∀ b, b ≠ 24 → ∀ a, s.mem b a = stSc.mem b a) ∧
      (∀ i < j, s.mem 24 i = inp.read 3 i) ∧
      (∀ i ≥ j, s.mem 24 i = 0))
    (fun _ ↦ 4) Z
    (fun i hi s ⟨h0, h4, h16, h38, hoth, hdone, hrest⟩ ↦ by
      have hti : inp.read 3 i ≤ Z := htok_Z i
      dsimp [-ne_eq, csrQBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 37)]
      refine ⟨⟨by simp [h0], by simp [h4], by simp [h16], by simp [h38],
        fun b hb a ↦ by simp [RAMState.setMem_eq, hb, hoth b hb a],
        fun k hk ↦ ?_, fun k hk ↦ ?_⟩, by omega, ?_⟩
      · by_cases hki : k = i
        · subst hki; simp [RAMState.setMem_eq]
        · simp [RAMState.setMem_eq, hki, hdone k (by omega)]
      · simp [RAMState.setMem_eq, show k ≠ i by omega, hrest k (by omega)]
      · simp only [max_le_iff]
        repeat apply And.intro
        all_goals (first | exact hti | omega))
    stQ0
    ⟨by simp [stQ0, hSc0], by simp [stQ0, hSc4], by simp [stQ0, hSc16], by simp [stQ0],
     fun _ _ _ ↦ rfl, fun _ hi ↦ by omega, fun i _ ↦ by simp [stQ0, hSc24]⟩
  rcases hpQcp : RAMProg.execFor 30 (csrQBody.exec inp) L 0 stQ0 with ⟨stQ, sQ, mQ⟩
  rw [hpQcp] at hQcp; dsimp only at hQcp
  rcases hQcp with ⟨⟨hQ0, hQ4, hQ16, hQ38, hQoth, hQdone, hQrest⟩, hsQ, hmQ⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsQ
  dsimp only
  exact ⟨hQ0, hQ4, hQ16, hQ38, hQoth, hQdone, hQrest, hsQ, hmQ⟩

/-- Exact specification of `dynCSRBuildProg`: populates `bank 10` (`idx2id`), prepares
`encodeDBQuery (compactDB D' st hinv, q)` verbatim in memory banks `21..24`, leaves all banks
`≥ 26` untouched (`= 0`), and runs in `O(|D'| + |q|)` steps. -/
theorem dynCSRBuildProg_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D₀ : AdjGraphDB Sym) (D' : DynGraphDB Sym) (q : RE Sym) (st : RAMState)
    (hinv : DynStateInv D' st) (hzero6 : ∀ b ≥ 6, ∀ a, st.mem b a = 0) :
    let inp := encodeDBQuery (D₀, q)
    let Dc := compactDB D' st hinv
    let inpC := encodeDBQuery (Dc, q)
    let N := D'.vList.length
    let M := D'.edges.card
    let K := Fintype.card Sym + 1
    let L := q.nodeCount
    let Q := 2 * L
    let B := max inp.baseBound (max (D'.vList.foldr max 0) (max (N + M) K))
    let (st', steps, maxW) := dynCSRBuildProg.exec inp st
    st'.regs 0 = K ∧
    st'.regs 4 = M ∧
    st'.regs 16 = N ∧
    st'.regs 38 = L ∧
    (∀ (i : ℕ) (hi : i < N), st'.mem 10 i = D'.vList[i]'hi) ∧
    (∀ a, st'.mem 21 a = inpC.read 0 a) ∧
    (∀ a, st'.mem 22 a = inpC.read 1 a) ∧
    (∀ a, st'.mem 23 a = inpC.read 2 a) ∧
    (∀ a, st'.mem 24 a = inpC.read 3 a) ∧
    (∀ b ≥ 26, ∀ a, st'.mem b a = 0) ∧
    steps ≤ 20 * (N * K) + 32 * M + 6 * L + 30 ∧
    maxW ≤ (B + Q + 200) ^ 4 := by
  set inp := encodeDBQuery (D₀, q)
  set N := D'.vList.length
  set M := D'.edges.card
  set K := Fintype.card Sym + 1
  set L := q.nodeCount
  set Q := 2 * L
  set B := max inp.baseBound (max (D'.vList.foldr max 0) (max (N + M) K))
  set Z := (B + Q + 200) ^ 4
  have hQ_pos : 2 ≤ Q := by have := q.one_le_nodeCount; omega
  have hK_pos : 1 ≤ K := by omega
  have hL_bd : L ≤ inp.baseBound := by
    have hbl3 : inp.bankLen 3 = L := by
      simp [inp, encodeDBQuery_eq, RE.length_toPrefixTokens, L]
    rw [← hbl3]; exact inp.bankLen_le_baseBound 3
  have htok_le : ∀ i, inp.read 3 i ≤ B := fun i ↦
    (inp.read_le_baseBound 3 i).trans (le_max_left _ _)
  have hV_le_B : ∀ u ∈ D'.vList, u ≤ B := fun u hu ↦ by
    have hfold : ∀ (xs : List ℕ), u ∈ xs → u ≤ xs.foldr max 0 := by
      intro xs; induction xs with
      | nil => intro h; simp at h
      | cons hd tl ih =>
        intro h; rcases List.mem_cons.mp h with rfl | htl
        · exact le_max_left _ _
        · exact (ih htl).trans (le_max_right _ _)
    exact (hfold D'.vList hu).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hN_B : N ≤ B := (by omega : N ≤ N + M).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hM_B : M ≤ B := (by omega : M ≤ N + M).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hK_B : K ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hlin_Z : ∀ x, x ≤ B + Q + 200 → x ≤ Z := fun x hx ↦
    hx.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  have h100_Z : 100 ≤ Z := hlin_Z 100 (by omega)
  have hNK1_Z : N * K + 1 ≤ Z := by
    have : N * K ≤ (B + Q + 200) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (B + Q + 200) ^ 2 + 1 ≤ Z := by
      have hge : 200 ≤ B + Q + 200 := by omega
      have h3 : (B + Q + 200) ^ 2 * 2 ≤ (B + Q + 200) ^ 4 := by
        calc (B + Q + 200) ^ 2 * 2 ≤ (B + Q + 200) ^ 2 * (B + Q + 200) ^ 2 :=
              Nat.mul_le_mul_left _ (by nlinarith)
          _ = (B + Q + 200) ^ 4 := by ring
      have : 1 ≤ (B + Q + 200) ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    omega
  have hV_Z : ∀ u ∈ D'.vList, u + 1 ≤ Z := fun u hu ↦ hlin_Z _ (by have := hV_le_B u hu; omega)
  have hV0_Z : ∀ u ∈ D'.vList, u ≤ Z := fun u hu ↦ by have := hV_Z u hu; omega
  have hN_Z : N ≤ Z := hlin_Z N (by omega)
  have hK_Z : K ≤ Z := hlin_Z K (by omega)
  have hM1_Z : M + 1 ≤ Z := hlin_Z (M + 1) (by omega)
  have hM_Z : M ≤ Z := by omega
  have hNK_Z : N * K ≤ Z := by omega
  have hL_Z : L ≤ Z := hlin_Z L (by have : L ≤ B := hL_bd.trans (le_max_left _ _); omega)
  have htok_Z : ∀ i, inp.read 3 i ≤ Z := fun i ↦ hlin_Z _ (by have := htok_le i; omega)
  set Dc := compactDB D' st hinv
  have hDc_N : Dc.numVerts = N := rfl
  have hDc_M : Dc.toGraphDB.edges.card = M := compactDB_edges_card D' st hinv
  -- Phase 1: Walk DLL
  set st1a := (st.setReg 16 N).setReg 31 (st.regs 1)
  have hWalk := csr_walk_phase D' inp st hinv hzero6 Z h100_Z hN_Z hV_Z
  rcases hpWalk : RAMProg.execFor 30 (csrWalkBody.exec inp) N 0 st1a with ⟨stW, sW, mW⟩
  dsimp only [N, st1a] at hpWalk
  rw [hpWalk] at hWalk; dsimp only at hWalk
  rcases hWalk with ⟨hW0, hW4, hW16, hWlo, hWhi, hWmap, hW_idxOf, hsW, hmW⟩
  -- Phase 2a: Count slot degrees
  set st2a := ((stW.setMem 21 0 N).setMem 21 1 K).setMem 21 2 M
  have hCnt := csr_cnt_phase D' inp st stW hinv hW0 hW4 hW16 hWlo hWhi hW_idxOf
    Z h100_Z hK_Z hM1_Z hNK_Z hV0_Z
  dsimp only at hCnt
  rcases hpCnt : RAMProg.execFor 30 (csrCntBody.exec inp) M 0 st2a with ⟨stC, sC, mC⟩
  dsimp only [M, st2a, N, K] at hpCnt
  rw [hpCnt] at hCnt; dsimp only at hCnt
  rcases hCnt with ⟨hC0, hC4, hC16, hCoth, hCdeg, hDeg_eq_adj, hSum_le, hsC, hmC⟩
  -- Phase 2b: Prefix sum
  have hC22 : ∀ i, stC.mem 22 i = 0 := fun i ↦ by
    rw [hCoth 22 (by decide)]; simp [RAMState.setMem_eq, hWhi 22 (by omega)]
  have hC25 : ∀ i, stC.mem 25 i = 0 := fun i ↦ by
    rw [hCoth 25 (by decide)]; simp [RAMState.setMem_eq, hWhi 25 (by omega)]
  set stP0 := (stC.setReg 31 (N * K)).setReg 32 0
  have hPfx := csr_pfx_phase N K M inp stC hC0 hC4 hC16 hC22 hC25 hSum_le Z h100_Z hNK_Z hM_Z
  dsimp only at hPfx
  rcases hpPfx : RAMProg.execFor 30 (csrPfxBody.exec inp) (N * K) 0 stP0 with ⟨stP, sP, mP⟩
  dsimp only [stP0] at hpPfx
  rw [hpPfx] at hPfx; dsimp only at hPfx
  rcases hPfx with ⟨hP0, hP4, hP16, hP31, hP32, hPoth, hPdone, hPrest, hsP, hmP⟩
  -- Phase 2c: Scatter compressed targets
  have hClo : ∀ b < 6, ∀ a, stC.mem b a = st.mem b a := fun b hb a ↦ by
    rw [hCoth b (by omega)]; simp [RAMState.setMem_eq, show b ≠ 21 by omega, hWlo b hb a]
  have hC_idxOf : ∀ u ∈ D'.vList, stC.mem 11 u = D'.vList.idxOf u := fun u hu ↦ by
    rw [hCoth 11 (by decide)]; simp [RAMState.setMem_eq, hW_idxOf u hu]
  have hC23_zero : ∀ p, stC.mem 23 p = 0 := fun p ↦ by
    rw [hCoth 23 (by decide)]; simp [RAMState.setMem_eq, hWhi 23 (by omega)]
  set stP1 := stP.setMem 22 (N * K) (stP.regs 32)
  have hScat := csr_scat_phase D' inp st stC stP hinv hClo hC_idxOf hCdeg hDeg_eq_adj hSum_le
    hP0 hP4 hP16 hP32 hPoth hPdone hC23_zero Z h100_Z hK_Z hM1_Z hNK_Z hV0_Z
  dsimp only at hScat
  rcases hpScat : RAMProg.execFor 30 (csrScatBody.exec inp) M 0 stP1 with ⟨stSc, sSc, mSc⟩
  dsimp only [M, stP1, N, K] at hpScat
  rw [hpScat] at hScat; dsimp only at hScat
  rcases hScat with ⟨hSc0, hSc4, hSc16, hScOth, hScHi23, hCSR1, hCSR2, hsSc, hmSc⟩
  -- Phase 2d: Copy query bank 3 into bank 24
  have hlen3 : inp.bankLen 3 = L := by
    simp [inp, encodeDBQuery_eq, RE.length_toPrefixTokens, L]
  have hSc24 : ∀ i, stSc.mem 24 i = 0 := fun i ↦ by
    rw [hScOth 24 (by decide) (by decide)]
    simp only [RAMState.setMem_eq, show (24 : ℕ) ≠ 22 by decide, false_and, ↓reduceIte]
    rw [hPoth 24 (by decide) (by decide), hCoth 24 (by decide)]
    simp [RAMState.setMem_eq, hWhi 24 (by omega)]
  set stQ0 := stSc.setReg 38 L
  have hQcp := csr_qcp_phase N K M L inp stSc hSc0 hSc4 hSc16 hSc24 Z h100_Z hL_Z htok_Z
  dsimp only at hQcp
  rcases hpQcp : RAMProg.execFor 30 (csrQBody.exec inp) L 0 stQ0 with ⟨stQ, sQ, mQ⟩
  dsimp only [stQ0] at hpQcp
  rw [hpQcp] at hQcp; dsimp only at hQcp
  rcases hQcp with ⟨hQ0, hQ4, hQ16, hQ38, hQoth, hQdone, hQrest, hsQ, hmQ⟩
  -- Assemble full `dynCSRBuildProg.exec inp st`
  have hrun : dynCSRBuildProg.exec inp st =
      (stQ,
       2 + (1 + sW) + 3 + (1 + sC) + 3 + (1 + sP) + 1 + (1 + sSc) + 1 + (1 + sQ),
       max N (max (st.regs 1) (max (max N mW)
         (max (max 21 (max 0 N)) (max (max 21 (max 1 K)) (max (max 21 (max 2 M))
           (max (max M mC) (max (max (N * K) (max N K)) (max 0
             (max (max (N * K) mP) (max (max 22 (max (N * K) (stP.regs 32)))
               (max (max M mSc) (max L (max L mQ)))))))))))))) := by
    change (RAMProg.seq (.assign 16 (.reg 3))
      (RAMProg.seq (.assign 31 (.reg 1))
        (RAMProg.seq (.forRange 30 (.reg 16) csrWalkBody)
          (RAMProg.seq (.store (.lit 21) (.lit 0) (.reg 16))
            (RAMProg.seq (.store (.lit 21) (.lit 1) (.reg 0))
              (RAMProg.seq (.store (.lit 21) (.lit 2) (.reg 4))
                (RAMProg.seq (.forRange 30 (.reg 4) csrCntBody)
                  (RAMProg.seq (.assign 31 (.binOp .mul (.reg 16) (.reg 0)))
                    (RAMProg.seq (.assign 32 (.lit 0))
                      (RAMProg.seq (.forRange 30 (.reg 31) csrPfxBody)
                        (RAMProg.seq (.store (.lit 22) (.reg 31) (.reg 32))
                          (RAMProg.seq (.forRange 30 (.reg 4) csrScatBody)
                            (RAMProg.seq (.assign 38 (.inLen 3))
                              (.forRange 30 (.reg 38) csrQBody)))))))))))))).exec inp st = _
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 16),
      RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 31),
      hinv.2.1]
    dsimp only [N, K, M] at hpWalk hpCnt hpPfx hpScat hpQcp ⊢
    rw [hpWalk]; dsimp only
    simp only [hW16, hW0, hW4]
    rw [hpCnt]; dsimp only
    simp only [RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 32), hC16, hC0]
    rw [hpPfx]; dsimp only
    simp only [hP31, hP4]
    rw [hpScat]; dsimp only
    rw [hlen3]; simp only [hpQcp]
    refine Prod.ext rfl (Prod.ext (by dsimp only; omega) ?_)
    dsimp only [N, K, M]
  dsimp only; rw [hrun]; dsimp only
  set inpC := encodeDBQuery (Dc, q)
  have hAdjC := encodeAdjGraph_spec Dc.toAdjSigmaGraph
  have hDc_M' : Dc.toAdjSigmaGraph.toSigmaGraph.edges.card = M := hDc_M
  have hreadC_lt3 : ∀ b < 3, ∀ i, inpC.read b i = (encodeAdjGraph Dc.toAdjSigmaGraph).read b i := by
    intro b hb i
    simp [inpC, encodeDBQuery_eq, RAMInput.read_eq, encodeAdjGraph_eq, hb, show b < 4 by omega]
  have hQmem_lt26 : ∀ b, b ≠ 20 → b ≠ 21 → b ≠ 22 → b ≠ 23 → b ≠ 24 → b ≠ 25 → b ≥ 12 →
      ∀ a, stQ.mem b a = 0 := by
    intro b h20 h21 h22 h23 h24 h25 hb12 a
    rw [hQoth b h24, hScOth b h23 h25]
    simp only [RAMState.setMem_eq, h22, false_and, ↓reduceIte]
    rw [hPoth b h22 h25, hCoth b h20]
    simp [RAMState.setMem_eq, h21, hWhi b hb12 a]
  refine ⟨hQ0, hQ4, hQ16, hQ38, ?_, ?_, ?_, ?_, ?_, fun b hb a ↦
      hQmem_lt26 b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) a,
    ?_, ?_⟩
  · intro i hi
    rw [hQoth 10 (by decide), hScOth 10 (by decide) (by decide)]
    simp only [RAMState.setMem_eq, show (10 : ℕ) ≠ 22 by decide, false_and, ↓reduceIte]
    rw [hPoth 10 (by decide) (by decide), hCoth 10 (by decide)]
    simp [RAMState.setMem_eq, (hWmap i hi).1]
  · intro a
    rw [hQoth 21 (by decide), hScOth 21 (by decide) (by decide)]
    simp only [RAMState.setMem_eq, show (21 : ℕ) ≠ 22 by decide, false_and, ↓reduceIte]
    rw [hPoth 21 (by decide) (by decide), hCoth 21 (by decide), hreadC_lt3 0 (by omega)]
    by_cases ha0 : a = 0
    · subst ha0; simp [RAMState.setMem_eq, hAdjC.2.2.2.1, hDc_N, N]
    · by_cases ha1 : a = 1
      · subst ha1; simp [RAMState.setMem_eq, hAdjC.2.2.2.2.1]
      · by_cases ha2 : a = 2
        · subst ha2; simp [RAMState.setMem_eq, hAdjC.2.2.2.2.2.1, hDc_M', M]
        · have hge3 : ¬ a < (encodeAdjGraph Dc.toAdjSigmaGraph).bankLen 0 := by
            rw [hAdjC.1]; omega
          simp [RAMState.setMem_eq, ha0, ha1, ha2, hWhi 21 (by omega),
            RAMInput.read_eq,
            show ¬ a < (encodeAdjGraph Dc.toAdjSigmaGraph).len 0 by
              simpa [RAMInput.bankLen_eq, encodeAdjGraph_eq] using hge3]
  · intro a
    rw [hQoth 22 (by decide), hreadC_lt3 1 (by omega)]
    by_cases ha : a ≤ N * K
    · exact hCSR1 a ha
    · have hge : ¬ a < (encodeAdjGraph Dc.toAdjSigmaGraph).bankLen 1 := by
        rw [hAdjC.2.1, hDc_N]; dsimp only [K] at ha; omega
      rw [hScOth 22 (by decide) (by decide)]
      have hne_nk : a ≠ D'.vList.length * (Fintype.card Sym + 1) := by
        dsimp only [N, K] at ha; omega
      simp only [RAMState.setMem_eq, hne_nk, (hPrest a (by omega)).1]
      simp [RAMInput.read_eq,
        show ¬ a < (encodeAdjGraph Dc.toAdjSigmaGraph).len 1 by
        simpa [RAMInput.bankLen_eq, encodeAdjGraph_eq] using hge]
  · intro a
    rw [hQoth 23 (by decide), hreadC_lt3 2 (by omega)]
    by_cases ha : a < M
    · exact hCSR2 a ha
    · have hge : ¬ a < (encodeAdjGraph Dc.toAdjSigmaGraph).bankLen 2 := by
        rw [hAdjC.2.2.1, hDc_M']; omega
      rw [hScHi23 a (by omega)]
      simp [RAMInput.read_eq,
        show ¬ a < (encodeAdjGraph Dc.toAdjSigmaGraph).len 2 by
        simpa [RAMInput.bankLen_eq, encodeAdjGraph_eq] using hge]
  · intro a
    have hread3 : inpC.read 3 a = inp.read 3 a := by
      simp [inpC, inp, encodeDBQuery_eq, RAMInput.read_eq]
    rw [hread3]
    by_cases ha : a < L
    · exact hQdone a ha
    · rw [hQrest a (by omega)]
      have hge : ¬ a < inp.bankLen 3 := by rw [hlen3]; omega
      simp [RAMInput.read_eq,
        show ¬ a < inp.len 3 by simpa [RAMInput.bankLen_eq, inp, encodeDBQuery_eq] using hge]
  · have hN_le_NK : N ≤ N * K := Nat.le_mul_of_pos_right N hK_pos
    dsimp only [K, N, M] at hsW hsC hsP hsSc hsQ hN_le_NK ⊢
    omega
  · have hr1_Z : st.regs 1 ≤ Z := by
      have hHT := hinv.2.2.2.1
      by_cases hnil : D'.vList = []
      · simp [hnil] at hHT; omega
      · simp only [hnil, ↓reduceDIte] at hHT
        have := hV_Z _ (List.head_mem hnil); omega
    have hP32_Z : stP.regs 32 ≤ Z := by
      rw [hP32]; exact (hSum_le (N * K) le_rfl).trans hM_Z
    have hmW_Z : mW ≤ Z := hmW.trans (max_le hN_Z le_rfl)
    have hmC_Z : mC ≤ Z := hmC.trans (max_le hM_Z le_rfl)
    have hmP_Z : mP ≤ Z := hmP.trans (max_le hNK_Z le_rfl)
    have hmSc_Z : mSc ≤ Z := hmSc.trans (max_le hM_Z le_rfl)
    have hmQ_Z : mQ ≤ Z := hmQ.trans (max_le hL_Z le_rfl)
    have h0_Z : 0 ≤ Z := Nat.zero_le _
    have h1_Z : 1 ≤ Z := (by decide : 1 ≤ 100).trans h100_Z
    have h2_Z : 2 ≤ Z := (by decide : 2 ≤ 100).trans h100_Z
    have h21_Z : 21 ≤ Z := (by decide : 21 ≤ 100).trans h100_Z
    have h22_Z : 22 ≤ Z := (by decide : 22 ≤ 100).trans h100_Z
    change _ ≤ Z
    exact max_le hN_Z (max_le hr1_Z (max_le (max_le hN_Z hmW_Z)
      (max_le (max_le h21_Z (max_le h0_Z hN_Z))
        (max_le (max_le h21_Z (max_le h1_Z hK_Z))
          (max_le (max_le h21_Z (max_le h2_Z hM_Z))
            (max_le (max_le hM_Z hmC_Z)
              (max_le (max_le hNK_Z (max_le hN_Z hK_Z))
                (max_le h0_Z
                  (max_le (max_le hNK_Z hmP_Z)
                    (max_le (max_le h22_Z (max_le hNK_Z hP32_Z))
                      (max_le (max_le hM_Z hmSc_Z)
                        (max_le hL_Z (max_le hL_Z hmQ_Z)))))))))))))

end

end Papers.arxiv_2101_01945
