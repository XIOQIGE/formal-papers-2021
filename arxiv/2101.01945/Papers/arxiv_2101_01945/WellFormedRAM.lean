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

public import Papers.arxiv_2101_01945.GraphTraversal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Well-Formedness Normalization (Lemma 2.5)

This module formalizes **Lemma 2.5 (`makeWellFormedLemma`)**: transforming any labeled graph
database `D : LabeledGraphDB Σ` with `n = |V_D|` into an isomorphic well-formed graph database
`D.toWellFormed : AdjGraphDB Σ` on `Fin n` together with the isomorphism table `π : [n] → V_D` in
Word-RAM time `O(|D|)`.
-/

public section

namespace Papers.arxiv_2101_01945

/-! ### Lemma 2.5: Linear-Time Well-Formedness Normalization (`makeWellFormedLemma`) -/

/-- Flatten adjacency lists of `D : LabeledGraphDB Σ` in `(vertList[i], optionCode x)` order into
CSR offsets and raw vertex-ID target array. -/
@[expose] noncomputable def labeledCSRLists {Sym : Type*} [Fintype Sym]
    (D : LabeledGraphDB Sym) : List ℕ × List ℕ :=
  let K := Fintype.card Sym + 1
  let lists : List (List ℕ) :=
    D.vertList.flatMap fun u ↦
      (List.finRange K).map fun c ↦
        match optionCode.symm c with
        | none => []
        | some a => D.adj u a
  let offs := lists.scanl (fun acc l ↦ acc + l.length) 0
  (offs, lists.flatten)

/-- Encode a labeled graph database `D : LabeledGraphDB Σ` as a 4-bank `RAMInput`:
- Bank `0`: `[|V_D|, |Σ| + 1, |E_D|]`
- Bank `1`: vertex ID list `D.vertList` (length `|V_D|`, defining `⪯_D`)
- Bank `2`: CSR offsets (length `|V_D| * (|Σ| + 1) + 1`)
- Bank `3`: CSR destination vertex IDs (length `|E_D|`). -/
@[expose] noncomputable def encodeLabeledDB {Sym : Type*} [Fintype Sym]
    (D : LabeledGraphDB Sym) : RAMInput :=
  let K := Fintype.card Sym + 1
  let (offs, dsts) := labeledCSRLists D
  { numBanks := 4
    len := fun b ↦
      if b = 0 then 3
      else if b = 1 then D.vertList.length
      else if b = 2 then offs.length
      else if b = 3 then dsts.length
      else 0
    data := fun b i ↦
      if b = 0 then
        if i = 0 then D.vertList.length else if i = 1 then K else dsts.length
      else if b = 1 then D.vertList.getD i 0
      else if b = 2 then offs.getD i 0
      else if b = 3 then dsts.getD i 0
      else 0 }

/-- Well-formed `AdjGraphDB Σ` canonically isomorphic to `D : LabeledGraphDB Σ` via
`i ↦ D.vertList[i]`. -/
@[expose] noncomputable def LabeledGraphDB.toWellFormed {Sym : Type*}
    (D : LabeledGraphDB Sym) : AdjGraphDB Sym where
  numVerts := D.vertList.length
  adj u x :=
    match x with
    | none => []
    | some a =>
      (D.adj (D.vertList[u.val]'u.isLt) a).attach.map fun ⟨v, hv⟩ ↦
        let hv' := D.adj_mem _ (List.getElem_mem u.isLt) a v hv
        ⟨D.vertList.idxOf v, List.idxOf_lt_length_iff.mpr hv'⟩
  adj_nodup u x := by
    cases x with
    | none => simp
    | some a =>
      refine List.Nodup.map ?_ (List.nodup_attach.mpr (D.adj_nodup _ a))
      rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
      have hidx : D.vertList.idxOf v₁ = D.vertList.idxOf v₂ := congrArg Fin.val h
      have hm₁ := D.adj_mem _ (List.getElem_mem u.isLt) a v₁ hv₁
      have hm₂ := D.adj_mem _ (List.getElem_mem u.isLt) a v₂ hv₂
      have hget : D.vertList[D.vertList.idxOf v₁]'(List.idxOf_lt_length_iff.mpr hm₁) =
          D.vertList[D.vertList.idxOf v₂]'(List.idxOf_lt_length_iff.mpr hm₂) := by
        simp [hidx]
      simp only [List.getElem_idxOf] at hget
      exact Subtype.ext hget
  adj_none_empty _ := rfl

/-- Output predicate for Lemma 2.5: `out` contains the exact CSR of `D.toWellFormed` (banks `0..2`)
together with the bijection table `π : Fin |V_D| → ℕ` in bank `3` (`π(i) = D.vertList[i]`) which is
a `Σ`-graph isomorphism from `D.toWellFormed.toGraphDB` onto `D.toGraphDB`. -/
@[expose] def IsWellFormedDBOutput {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : LabeledGraphDB Sym) (out : RAMInput) : Prop :=
  let D' := D.toWellFormed
  let enc' := encodeAdjGraph D'.toAdjSigmaGraph
  out.bankLen 0 = 3 ∧ out.bankLen 1 = enc'.bankLen 1 ∧ out.bankLen 2 = enc'.bankLen 2 ∧
  out.bankLen 3 = D.vertList.length ∧
  (∀ b < 3, ∀ i < enc'.bankLen b, out.read b i = enc'.read b i) ∧
  (∀ i (hi : i < D.vertList.length), out.read 3 i = D.vertList[i]) ∧
  (∀ (u v : Fin D'.numVerts) (x : Option Sym),
    (u, x, v) ∈ D'.toGraphDB.edges ↔
      (D.vertList[u.val]'u.isLt, x, D.vertList[v.val]'v.isLt) ∈ D.toGraphDB.edges)

/-- Word-RAM machine for Lemma 2.5 (`makeWellFormedLemma`): builds lookup array `A[u] = i` and
inverse table `B[i] = u`, copies CSR metadata/offsets, and remaps every edge target `v ↦ A[v]`. -/
@[expose] def makeWellFormedRAM : WordRAM where
  wExp := 3
  hwExp := by omega
  outBanks := 4
  outLenReg := fun b ↦ if b = 0 then 3 else if b = 1 then 4 else if b = 2 then 2 else 0
  outBank := fun b ↦ b
  prog := RAMProg.seqList
    [ .readIn 0 0 (.lit 0)
    , .readIn 1 0 (.lit 1)
    , .readIn 2 0 (.lit 2)
    , .assign 3 (.lit 3)
    , .assign 4 (.binOp .add (.binOp .mul (.reg 0) (.reg 1)) (.lit 1))
    , .store (.lit 0) (.lit 0) (.reg 0)
    , .store (.lit 0) (.lit 1) (.reg 1)
    , .store (.lit 0) (.lit 2) (.reg 2)
    , .forRange 5 (.reg 0)
        (RAMProg.seqList
          [ .readIn 6 1 (.reg 5)
          , .store (.lit 3) (.reg 5) (.reg 6)
          , .store (.lit 4) (.reg 6) (.reg 5)
          ])
    , .forRange 5 (.reg 4)
        (RAMProg.seqList
          [ .readIn 6 2 (.reg 5)
          , .store (.lit 1) (.reg 5) (.reg 6)
          ])
    , .forRange 5 (.reg 2)
        (RAMProg.seqList
          [ .readIn 6 3 (.reg 5)
          , .load 7 (.lit 4) (.reg 6)
          , .store (.lit 2) (.reg 5) (.reg 7)
          ])
    ]

private theorem toWellFormed_mem_edges {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : LabeledGraphDB Sym) (u v : Fin D.toWellFormed.numVerts) (x : Option Sym) :
    (u, x, v) ∈ D.toWellFormed.toGraphDB.edges ↔
      (D.vertList[u.val]'u.isLt, x, D.vertList[v.val]'v.isLt) ∈ D.toGraphDB.edges := by
  have h1 : (u, x, v) ∈ D.toWellFormed.toGraphDB.edges ↔
      v ∈ D.toWellFormed.toAdjSigmaGraph.adj u x := AdjSigmaGraph.mem_toSigmaGraph_edges ..
  rw [h1]
  cases x with
  | none =>
    have hnil : D.toWellFormed.toAdjSigmaGraph.adj u none = [] := rfl
    rw [hnil]
    simp only [List.not_mem_nil, false_iff]
    exact D.toGraphDB.no_eps _ _
  | some a =>
    have hadj : D.toWellFormed.toAdjSigmaGraph.adj u (some a) =
        (D.adj D.vertList[u.val] a).attach.map
          (fun w ↦ ⟨D.vertList.idxOf w.val,
            List.idxOf_lt_length_iff.mpr
              (D.adj_mem _ (List.getElem_mem u.isLt) a w.val w.2)⟩) := rfl
    rw [hadj]
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
    have hmem_D : ∀ y z, (y, some a, z) ∈ D.toGraphDB.edges ↔
        y ∈ D.vertList ∧ z ∈ D.adj y a := by
      intro y z
      simp only [LabeledGraphDB.toGraphDB_edges,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨u₀, hu₀, a₀, v₀, hv₀, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, heq'⟩
        rcases Prod.mk.inj heq' with ⟨ha, rfl⟩
        have ha' : a₀ = a := Option.some.inj ha
        subst ha'
        exact ⟨hu₀, hv₀⟩
      · rintro ⟨hy, hz⟩
        exact ⟨y, hy, a, z, hz, rfl⟩
    rw [hmem_D]
    constructor
    · rintro ⟨w, hw, hw_eq⟩
      have hvw : D.vertList[v.val]'v.isLt = w := by
        have : v.val = D.vertList.idxOf w := congrArg Fin.val hw_eq.symm
        simp only [this, List.getElem_idxOf]
      exact ⟨List.getElem_mem u.isLt, hvw.symm ▸ hw⟩
    · rintro ⟨_, hv⟩
      refine ⟨D.vertList[v.val]'v.isLt, hv, ?_⟩
      ext
      dsimp only
      have hlt : D.vertList.idxOf (D.vertList[v.val]'v.isLt) < D.vertList.length :=
        List.idxOf_lt_length_iff.mpr (List.getElem_mem v.isLt)
      have heq : D.vertList[D.vertList.idxOf (D.vertList[v.val]'v.isLt)]'hlt =
          D.vertList[v.val]'v.isLt := List.getElem_idxOf hlt
      have hinj := List.nodup_iff_injective_getElem.mp D.vertList_nodup
      exact congrArg Fin.val (hinj (a₁ := ⟨_, hlt⟩) (a₂ := ⟨v.val, v.isLt⟩) heq)

private theorem labeledCSRLists_eq_wellFormed {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : LabeledGraphDB Sym) :
    let (offsL, dstsL) := labeledCSRLists D
    let (offsW, dstsW) := csrLists D.toWellFormed.toAdjSigmaGraph
    offsL = offsW ∧ dstsW = dstsL.map (fun v ↦ D.vertList.idxOf v) ∧
    (∀ v ∈ dstsL, v ∈ D.vertList) ∧
    dstsL.length = D.toGraphDB.edges.card := by
  set K := Fintype.card Sym + 1
  let listsL : List (List ℕ) :=
    D.vertList.flatMap fun u ↦
      (List.finRange K).map fun c ↦
        match optionCode.symm c with
        | none => []
        | some a => D.adj u a
  let listsW : List (List ℕ) :=
    (List.finRange D.vertList.length).flatMap fun u ↦
      (List.finRange K).map fun c ↦
        (D.toWellFormed.adj u (optionCode.symm c)).map Fin.val
  have hmap_eq : listsW = listsL.map (fun l ↦ l.map (fun v ↦ D.vertList.idxOf v)) := by
    have hv_eq : D.vertList = (List.finRange D.vertList.length).map
        (fun u : Fin D.vertList.length ↦ D.vertList[u.val]'u.isLt) := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
    dsimp only [listsW, listsL]
    conv_rhs => enter [2, 2]; rw [hv_eq]
    rw [List.flatMap_map, List.map_flatMap]
    congr 1; funext u
    rw [List.map_map]
    congr 1; funext c
    dsimp only [Function.comp, LabeledGraphDB.toWellFormed]
    cases hopt : optionCode.symm c with
    | none => simp
    | some a =>
      refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
  have hoffs : listsL.scanl (fun acc l ↦ acc + l.length) 0 =
      listsW.scanl (fun acc l ↦ acc + l.length) 0 := by
    rw [hmap_eq]
    have hgen : ∀ (ls : List (List ℕ)) (a : ℕ),
        (ls.map (fun l ↦ l.map (fun v ↦ D.vertList.idxOf v))).scanl
          (fun acc l ↦ acc + l.length) a =
        ls.scanl (fun acc l ↦ acc + l.length) a := by
      intro ls
      induction ls with
      | nil => intro _; rfl
      | cons l ls ih =>
        intro a; simp only [List.map_cons, List.scanl_cons, List.length_map, ih]
    exact (hgen listsL 0).symm
  have hdsts : listsW.flatten = listsL.flatten.map (fun v ↦ D.vertList.idxOf v) := by
    rw [hmap_eq, List.map_flatten]
  have hmem : ∀ v ∈ listsL.flatten, v ∈ D.vertList := by
    intro v hv
    obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp hv
    obtain ⟨u, hu, hl'⟩ := List.mem_flatMap.mp hl
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hl'
    cases hopt : optionCode.symm c with
    | none => simp [hopt] at hvl
    | some a =>
      simp only [hopt] at hvl
      exact D.adj_mem u hu a v hvl
  have hcard : listsL.flatten.length = D.toGraphDB.edges.card := by
    have hwf_card : listsW.flatten.length = D.toWellFormed.toSigmaGraph.edges.card := by
      have hspec := encodeAdjGraph_spec D.toWellFormed.toAdjSigmaGraph
      have hlen2 : (encodeAdjGraph D.toWellFormed.toAdjSigmaGraph).bankLen 2 =
          D.toWellFormed.toSigmaGraph.edges.card := hspec.2.2.1
      simpa [encodeAdjGraph_eq, RAMInput.bankLen_eq, csrLists_eq, listsW,
        LabeledGraphDB.toWellFormed]
        using hlen2
    have hlen_eq : listsL.flatten.length = listsW.flatten.length := by
      rw [hdsts, List.length_map]
    rw [hlen_eq, hwf_card]
    refine Finset.card_bij
      (fun e _ ↦ (D.vertList[e.1.val]'e.1.isLt, e.2.1, D.vertList[e.2.2.val]'e.2.2.isLt))
      ?_ ?_ ?_
    · intro ⟨u, x, v⟩ he
      exact (toWellFormed_mem_edges D u v x).mp he
    · intro ⟨u₁, x₁, v₁⟩ _ ⟨u₂, x₂, v₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨hu, heq'⟩
      rcases Prod.mk.inj heq' with ⟨rfl, hv⟩
      have hinj := List.nodup_iff_injective_getElem.mp D.vertList_nodup
      have hu' : u₁ = u₂ := Fin.ext (congrArg Fin.val (hinj (a₁ := ⟨u₁.val, u₁.isLt⟩)
        (a₂ := ⟨u₂.val, u₂.isLt⟩) hu))
      have hv' : v₁ = v₂ := Fin.ext (congrArg Fin.val (hinj (a₁ := ⟨v₁.val, v₁.isLt⟩)
        (a₂ := ⟨v₂.val, v₂.isLt⟩) hv))
      subst hu'; subst hv'; rfl
    · intro ⟨u, x, v⟩ he
      have hu : u ∈ D.vertList := List.mem_toFinset.mp (D.toGraphDB.graph.fst_mem_verts he)
      have hv : v ∈ D.vertList := List.mem_toFinset.mp (D.toGraphDB.graph.snd_mem_verts he)
      let iu : Fin D.toWellFormed.numVerts := ⟨D.vertList.idxOf u, List.idxOf_lt_length_iff.mpr hu⟩
      let iv : Fin D.toWellFormed.numVerts := ⟨D.vertList.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩
      have hiu : D.vertList[iu.val]'iu.isLt = u := List.getElem_idxOf iu.isLt
      have hiv : D.vertList[iv.val]'iv.isLt = v := List.getElem_idxOf iv.isLt
      refine ⟨(iu, x, iv), (toWellFormed_mem_edges D iu iv x).mpr (by rwa [hiu, hiv]), ?_⟩
      simp [hiu, hiv]
  exact ⟨hoffs, hdsts, hmem, hcard⟩

/-- **Lemma 2.5 (`makeWellFormedLemma`)**: Any labeled graph database `D` with `n = |V_D|` can be
converted in Word-RAM time `O(|D|)` into an isomorphic well-formed graph database `D'` on `Fin n`
together with the isomorphism table `π : [n] → V_D`. -/
theorem makeWellFormedLemma (Sym : Type*) [Fintype Sym] [DecidableEq Sym] :
    ∃ M : WordRAM,
      M.Computes (encodeLabeledDB (Sym := Sym)) IsWellFormedDBOutput ∧
      M.RunsInTime (encodeLabeledDB (Sym := Sym)) (fun D ↦ (D.toGraphDB.graph.size : ℝ)) := by
  set K := Fintype.card Sym + 1
  have hmain : ∀ D : LabeledGraphDB Sym,
      makeWellFormedRAM.WordBounded (encodeLabeledDB D) ∧
      IsWellFormedDBOutput D (makeWellFormedRAM.evalRaw (encodeLabeledDB D)) ∧
      makeWellFormedRAM.time (encodeLabeledDB D) ≤
        10 * (D.vertList.length * K) + 10 * D.toGraphDB.edges.card + 30 := by
    intro D
    set inp := encodeLabeledDB D
    set N := D.vertList.length
    set E := D.toGraphDB.edges.card
    have hL := labeledCSRLists_eq_wellFormed D
    rcases hL with ⟨hoffs_eq, hdsts_eq, hdsts_mem, hE_eq⟩
    have hwf_spec := encodeAdjGraph_spec D.toWellFormed.toAdjSigmaGraph
    have hoffs_len : (labeledCSRLists D).1.length = N * K + 1 := by
      rw [show (labeledCSRLists D).1 = (csrLists D.toWellFormed.toAdjSigmaGraph).1 from hoffs_eq]
      have := hwf_spec.2.1
      simpa [encodeAdjGraph_eq, RAMInput.bankLen_eq, LabeledGraphDB.toWellFormed, N, K] using this
    have hN_rd : inp.read 0 0 = N := by simp [inp, encodeLabeledDB, N]
    have hK_rd : inp.read 0 1 = K := by simp [inp, encodeLabeledDB, K]
    have hE_rd : inp.read 0 2 = E := by
      have h1 : inp.read 0 2 = (labeledCSRLists D).2.length := by
        simp [inp, encodeLabeledDB]
      exact h1.trans hE_eq
    have hV_rd : ∀ i < N, inp.read 1 i = D.vertList.getD i 0 := fun i hi ↦ by
      simp [inp, encodeLabeledDB, hi, N]
    have hO_rd : ∀ i < N * K + 1, inp.read 2 i = (labeledCSRLists D).1.getD i 0 := fun i hi ↦ by
      simp [inp, encodeLabeledDB, hoffs_len, hi]
    have hD_rd : ∀ p < E, inp.read 3 p = (labeledCSRLists D).2.getD p 0 := fun p hp ↦ by
      have hp' : p < (labeledCSRLists D).2.length := hE_eq.symm ▸ hp
      simp [inp, encodeLabeledDB, hp']
    set B := max (inp.baseBound) (max (N * K + 1) (max E (max K 10)))
    have hbase_B : inp.baseBound ≤ B := le_max_left _ _
    have hNK1_B : N * K + 1 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    have hE_B : E ≤ B :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hK_B : K ≤ B :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
        (le_max_right _ _)
    have h10_B : 10 ≤ B :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
        (le_max_right _ _)
    have hN_B : N ≤ B := by
      have hK1 : 1 ≤ K := Nat.succ_pos _
      calc N = N * 1 := (Nat.mul_one N).symm
        _ ≤ N * K := Nat.mul_le_mul_left N hK1
        _ ≤ B := (Nat.le_succ _).trans hNK1_B
    have hrd_B : ∀ b i, inp.read b i ≤ B := fun b i ↦
      (inp.read_le_baseBound b i).trans hbase_B
    set stA := ((((((((RAMState.init.setReg 0 N).setReg 1 K).setReg 2 E).setReg 3 3).setReg
      4 (N * K + 1)).setMem 0 0 N).setMem 0 1 K).setMem 0 2 E)
    -- Loop 1: build B[i] = vertList[i] (bank 3) and A[vertList[i]] = i (bank 4)
    let body1 := RAMProg.seqList
      [ .readIn 6 1 (.reg 5)
      , .store (.lit 3) (.reg 5) (.reg 6)
      , .store (.lit 4) (.reg 6) (.reg 5)
      ]
    have hL1 := RAMProg.execFor_inv 5 (body1.exec inp) N
      (fun k s ↦
        (∀ i < k, s.mem 3 i = D.vertList.getD i 0) ∧
        (∀ i (hi : i < k), s.mem 4 (D.vertList.getD i 0) = i) ∧
        (∀ b, b ≠ 3 → b ≠ 4 → ∀ a, s.mem b a = stA.mem b a) ∧
        (∀ r < 5, s.regs r = stA.regs r))
      (fun _ ↦ 3) B
      (fun i hi s ⟨h3, h4, ho, hr⟩ ↦ by
        dsimp [-ne_eq, body1, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by omega : (5 : ℕ) ≠ 6), hV_rd i hi]
        refine ⟨⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun b hb3 hb4 a ↦ ?_, fun r hrr ↦ ?_⟩,
          by omega, ?_⟩
        · by_cases hji : j = i
          · subst hji; simp [RAMState.setMem_eq]
          · simp [RAMState.setMem_eq, hji, h3 j (by omega)]
        · by_cases hji : j = i
          · subst hji; simp [RAMState.setMem_eq]
          · have hne_v : D.vertList.getD j 0 ≠ D.vertList.getD i 0 := by
              have hjN : j < D.vertList.length := by omega
              have hiN : i < D.vertList.length := hi
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjN,
                List.getElem?_eq_getElem hiN, Option.getD_some]
              intro heq
              have hinj := List.nodup_iff_injective_getElem.mp D.vertList_nodup
              exact hji (congrArg Fin.val (hinj (a₁ := ⟨j, hjN⟩) (a₂ := ⟨i, hiN⟩) heq))
            simp only [RAMState.setMem_eq, true_and, hne_v, ↓reduceIte,
              show (4 : ℕ) ≠ 3 by decide, false_and, RAMState.setReg_mem, h4 j (by omega)]
        · simp [RAMState.setMem_eq, hb3, hb4, ho b hb3 hb4 a]
        · simp [RAMState.setReg_regs_ne _ (by omega : r ≠ 6),
            RAMState.setReg_regs_ne _ (by omega : r ≠ 5), hr r hrr]
        · have hi_B : i ≤ B := (by omega : i ≤ N).trans hN_B
          have hv_B : D.vertList.getD i 0 ≤ B := by rw [← hV_rd i hi]; exact hrd_B 1 i
          repeat first
            | apply max_le | exact hi_B | exact hv_B | exact (by decide : 3 ≤ 10).trans h10_B
            | exact (by decide : 4 ≤ 10).trans h10_B)
      stA ⟨fun _ h ↦ by omega, fun _ h ↦ by omega, fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    rcases hp1 : RAMProg.execFor 5 (body1.exec inp) N 0 stA with ⟨stB, sB, mB⟩
    rw [hp1] at hL1; dsimp only at hL1
    rcases hL1 with ⟨⟨hB3, hB4, hBoth, hBreg⟩, hsB, hmB⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsB
    have hmB' : mB ≤ B := hmB.trans (max_le hN_B le_rfl)
    -- Loop 2: copy off[0..N*K] from bank 2 to bank 1
    let body2 := RAMProg.seqList
      [ .readIn 6 2 (.reg 5)
      , .store (.lit 1) (.reg 5) (.reg 6)
      ]
    have hL2 := RAMProg.execFor_inv 5 (body2.exec inp) (N * K + 1)
      (fun k s ↦
        (∀ i < k, s.mem 1 i = (labeledCSRLists D).1.getD i 0) ∧
        (∀ b, b ≠ 1 → ∀ a, s.mem b a = stB.mem b a) ∧
        (∀ r < 5, s.regs r = stA.regs r))
      (fun _ ↦ 2) B
      (fun i hi s ⟨h1, ho, hr⟩ ↦ by
        dsimp [-ne_eq, body2, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by omega : (5 : ℕ) ≠ 6), hO_rd i hi]
        refine ⟨⟨fun j hj ↦ ?_, fun b hb1 a ↦ ?_, fun r hrr ↦ ?_⟩, by omega, ?_⟩
        · by_cases hji : j = i
          · subst hji; simp [RAMState.setMem_eq]
          · simp [RAMState.setMem_eq, hji, h1 j (by omega)]
        · simp [RAMState.setMem_eq, hb1, ho b hb1 a]
        · simp [RAMState.setReg_regs_ne _ (by omega : r ≠ 6),
            RAMState.setReg_regs_ne _ (by omega : r ≠ 5), hr r hrr]
        · have hi_B : i ≤ B := (by omega : i ≤ N * K + 1).trans hNK1_B
          have ho_B : (labeledCSRLists D).1.getD i 0 ≤ B := by
            rw [← hO_rd i hi]; exact hrd_B 2 i
          repeat first
            | apply max_le | exact hi_B | exact ho_B | exact (by decide : 1 ≤ 10).trans h10_B)
      stB ⟨fun _ h ↦ by omega, fun _ _ _ ↦ rfl, hBreg⟩
    rcases hp2 : RAMProg.execFor 5 (body2.exec inp) (N * K + 1) 0 stB with ⟨stC, sC, mC⟩
    rw [hp2] at hL2; dsimp only at hL2
    rcases hL2 with ⟨⟨hC1, hCoth, hCreg⟩, hsC, hmC⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsC
    have hmC' : mC ≤ B := hmC.trans (max_le hNK1_B le_rfl)
    -- Loop 3: remap dst[p] ↦ A[dst[p]] from input bank 3 to bank 2
    let body3 := RAMProg.seqList
      [ .readIn 6 3 (.reg 5)
      , .load 7 (.lit 4) (.reg 6)
      , .store (.lit 2) (.reg 5) (.reg 7)
      ]
    have hL3 := RAMProg.execFor_inv 5 (body3.exec inp) E
      (fun k s ↦
        (∀ p < k, s.mem 2 p = D.vertList.idxOf ((labeledCSRLists D).2.getD p 0)) ∧
        (∀ b, b ≠ 2 → ∀ a, s.mem b a = stC.mem b a) ∧
        (∀ r < 5, s.regs r = stA.regs r))
      (fun _ ↦ 3) B
      (fun p hp s ⟨h2, ho, hr⟩ ↦ by
        dsimp [-ne_eq, body3, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by omega : (5 : ℕ) ≠ 6),
          RAMState.setReg_regs_ne _ (by omega : (5 : ℕ) ≠ 7),
          hD_rd p hp]
        have hv_mem : (labeledCSRLists D).2.getD p 0 ∈ D.vertList := by
          have hp' : p < (labeledCSRLists D).2.length := hE_eq.symm ▸ hp
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp', Option.getD_some]
          exact hdsts_mem _ (List.getElem_mem hp')
        have hidx_lt : D.vertList.idxOf ((labeledCSRLists D).2.getD p 0) < D.vertList.length :=
          List.idxOf_lt_length_iff.mpr hv_mem
        have hlookup : s.mem 4 ((labeledCSRLists D).2.getD p 0) =
            D.vertList.idxOf ((labeledCSRLists D).2.getD p 0) := by
          rw [ho 4 (by omega), hCoth 4 (by omega)]
          have hget : D.vertList.getD (D.vertList.idxOf ((labeledCSRLists D).2.getD p 0)) 0 =
              (labeledCSRLists D).2.getD p 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt,
              Option.getD_some, List.getElem_idxOf]
          have := hB4 (D.vertList.idxOf ((labeledCSRLists D).2.getD p 0)) hidx_lt
          rwa [hget] at this
        rw [hlookup]
        refine ⟨⟨fun j hj ↦ ?_, fun b hb2 a ↦ ?_, fun r hrr ↦ ?_⟩, by omega, ?_⟩
        · by_cases hjp : j = p
          · subst hjp; simp [RAMState.setMem_eq]
          · simp [RAMState.setMem_eq, hjp, h2 j (by omega)]
        · simp [RAMState.setMem_eq, hb2, ho b hb2 a]
        · simp [RAMState.setReg_regs_ne _ (by omega : r ≠ 7),
            RAMState.setReg_regs_ne _ (by omega : r ≠ 6),
            RAMState.setReg_regs_ne _ (by omega : r ≠ 5), hr r hrr]
        · have hp_B : p ≤ B := (by omega : p ≤ E).trans hE_B
          have hv_B : (labeledCSRLists D).2.getD p 0 ≤ B := by rw [← hD_rd p hp]; exact hrd_B 3 p
          have hidx_B : D.vertList.idxOf ((labeledCSRLists D).2.getD p 0) ≤ B :=
            (by omega : D.vertList.idxOf _ ≤ N).trans hN_B
          repeat first
            | apply max_le | exact hp_B | exact hv_B | exact hidx_B
            | exact (by decide : 2 ≤ 10).trans h10_B | exact (by decide : 4 ≤ 10).trans h10_B)
      stC ⟨fun _ h ↦ by omega, fun _ _ _ ↦ rfl, hCreg⟩
    rcases hp3 : RAMProg.execFor 5 (body3.exec inp) E 0 stC with ⟨stD, sD, mD⟩
    rw [hp3] at hL3; dsimp only at hL3
    rcases hL3 with ⟨⟨hD2, hDoth, hDreg⟩, hsD, hmD⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsD
    have hmD' : mD ≤ B := hmD.trans (max_le hE_B le_rfl)
    have hrun : makeWellFormedRAM.runInit inp =
        (stD, 13 + (sB + (sC + sD)),
          max N (max (max 1 K) (max (max 2 E) (max 3 (max (max (N * K + 1)
            (max (max (N * K) (max N K)) 1))
            (max N (max (max 1 K) (max (max 2 E)
              (max (max N mB) (max (max (N * K + 1) mC) (max E mD))))))))))) := by
      change (RAMProg.seq (.readIn 0 0 (.lit 0))
        (RAMProg.seq (.readIn 1 0 (.lit 1))
          (RAMProg.seq (.readIn 2 0 (.lit 2))
            (RAMProg.seq (.assign 3 (.lit 3))
              (RAMProg.seq (.assign 4 (.binOp .add (.binOp .mul (.reg 0) (.reg 1)) (.lit 1)))
                (RAMProg.seq (.store (.lit 0) (.lit 0) (.reg 0))
                  (RAMProg.seq (.store (.lit 0) (.lit 1) (.reg 1))
                    (RAMProg.seq (.store (.lit 0) (.lit 2) (.reg 2))
                      (RAMProg.seq (.forRange 5 (.reg 0) body1)
                        (RAMProg.seq (.forRange 5 (.reg 4) body2)
                          (.forRange 5 (.reg 2) body3))))))))))).exec inp .init = _
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by omega : (0 : ℕ) ≠ 1),
        RAMState.setReg_regs_ne _ (by omega : (0 : ℕ) ≠ 2),
        RAMState.setReg_regs_ne _ (by omega : (0 : ℕ) ≠ 3),
        RAMState.setReg_regs_ne _ (by omega : (0 : ℕ) ≠ 4),
        RAMState.setReg_regs_ne _ (by omega : (1 : ℕ) ≠ 2),
        RAMState.setReg_regs_ne _ (by omega : (1 : ℕ) ≠ 3),
        RAMState.setReg_regs_ne _ (by omega : (1 : ℕ) ≠ 4),
        RAMState.setReg_regs_ne _ (by omega : (2 : ℕ) ≠ 3),
        RAMState.setReg_regs_ne _ (by omega : (2 : ℕ) ≠ 4),
        hN_rd, hK_rd, hE_rd, Nat.zero_max]
      rw [show ((((((((RAMState.init.setReg 0 N).setReg 1 K).setReg 2 E).setReg 3 3).setReg
        4 (N * K + 1)).setMem 0 0 N).setMem 0 1 K).setMem 0 2 E) = stA from rfl]
      rw [hp1]; dsimp only
      rw [show stB.regs 4 = N * K + 1 by rw [hBreg 4 (by omega)]; rfl, hp2]; dsimp only
      rw [show stC.regs 2 = E by rw [hCreg 2 (by omega)]; rfl, hp3]; dsimp only
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      dsimp only; omega
    have htime_le : makeWellFormedRAM.time inp ≤ 10 * (N * K) + 10 * E + 30 := by
      rw [WordRAM.time_eq, hrun]; dsimp only
      have hN_le_NK : N ≤ N * K := by
        calc N = N * 1 := (Nat.mul_one N).symm
          _ ≤ N * K := Nat.mul_le_mul_left N (Nat.succ_pos _)
      omega
    refine ⟨?_, ?_, htime_le⟩
    · -- WordBounded
      set Z := inp.baseBound + makeWellFormedRAM.time inp + 2
      have hZ_ge3 : 3 ≤ Z := by have := makeWellFormedRAM.one_le_time inp; omega
      have hNK1_base : N * K + 1 ≤ inp.baseBound := by
        have hlen2 : inp.bankLen 2 = N * K + 1 := by
          simp [inp, encodeLabeledDB, hoffs_len]
        rw [← hlen2]; exact inp.bankLen_le_baseBound 2
      have hE_base : E ≤ inp.baseBound := by rw [← hE_rd]; exact inp.read_le_baseBound 0 2
      have hK_base : K ≤ inp.baseBound := by rw [← hK_rd]; exact inp.read_le_baseBound 0 1
      have h10_Z : 10 ≤ Z ^ 3 := (by decide : 10 ≤ 3 ^ 3).trans (Nat.pow_le_pow_left hZ_ge3 3)
      have hB_Z : B ≤ Z ^ 3 := max_le
        ((by omega : inp.baseBound ≤ Z).trans (Nat.le_self_pow (by decide) _))
        (max_le ((by omega : N * K + 1 ≤ Z).trans (Nat.le_self_pow (by decide) _))
          (max_le ((by omega : E ≤ Z).trans (Nat.le_self_pow (by decide) _))
            (max_le ((by omega : K ≤ Z).trans (Nat.le_self_pow (by decide) _)) h10_Z)))
      have hmw : makeWellFormedRAM.maxWord inp ≤ B := by
        rw [WordRAM.maxWord_eq, hrun]; dsimp only
        repeat first
          | apply max_le | exact hmB' | exact hmC' | exact hmD' | exact hN_B | exact hK_B
          | exact hE_B | exact hNK1_B | exact (Nat.le_succ _).trans hNK1_B
          | exact (by decide : 1 ≤ 10).trans h10_B | exact (by decide : 2 ≤ 10).trans h10_B
          | exact (by decide : 3 ≤ 10).trans h10_B
      exact hmw.trans hB_Z
    · -- IsWellFormedDBOutput
      have hrun_st : (makeWellFormedRAM.runInit inp).1 = stD := by rw [hrun]
      have hr0 : stD.regs 0 = N := by rw [hDreg 0 (by omega)]; rfl
      have hr2 : stD.regs 2 = E := by rw [hDreg 2 (by omega)]; rfl
      have hr3 : stD.regs 3 = 3 := by rw [hDreg 3 (by omega)]; rfl
      have hr4 : stD.regs 4 = N * K + 1 := by rw [hDreg 4 (by omega)]; rfl
      have heval_eq : makeWellFormedRAM.evalRaw inp =
          { numBanks := 4
            len := fun b ↦ if b = 0 then 3 else if b = 1 then N * K + 1
              else if b = 2 then E else N
            data := fun b i ↦ stD.mem b i } := by
        rw [WordRAM.evalRaw_eq, hrun_st]
        refine congrArg₂ (RAMInput.mk 4) ?_ rfl
        funext b; dsimp only [makeWellFormedRAM]
        split_ifs <;> simp only [hr0, hr2, hr3, hr4]
      have hm0 : ∀ a, stD.mem 0 a = stA.mem 0 a := fun a ↦ by
        rw [hDoth 0 (by omega), hCoth 0 (by omega), hBoth 0 (by omega) (by omega)]
      have hm1 : ∀ i < N * K + 1, stD.mem 1 i = (labeledCSRLists D).1.getD i 0 := fun i hi ↦ by
        rw [hDoth 1 (by omega)]; exact hC1 i hi
      have hm3 : ∀ i < N, stD.mem 3 i = D.vertList.getD i 0 := fun i hi ↦ by
        rw [hDoth 3 (by omega), hCoth 3 (by omega)]; exact hB3 i hi
      have hE_wf : D.toWellFormed.toSigmaGraph.edges.card = E := by
        have h1 : (csrLists D.toWellFormed.toAdjSigmaGraph).2.length = E := by
          have hdsts_len : (csrLists D.toWellFormed.toAdjSigmaGraph).2.length =
              ((labeledCSRLists D).2.map fun v ↦ D.vertList.idxOf v).length :=
            congrArg List.length hdsts_eq
          rw [hdsts_len, List.length_map]
          exact hE_eq
        have h2 := hwf_spec.2.2.1
        simpa [encodeAdjGraph_eq, RAMInput.bankLen_eq, h1] using h2.symm
      dsimp only [IsWellFormedDBOutput]
      rw [heval_eq]
      have hlen1_wf : (encodeAdjGraph D.toWellFormed.toAdjSigmaGraph).bankLen 1 = N * K + 1 := by
        have := hwf_spec.2.1
        simpa [LabeledGraphDB.toWellFormed, N, K] using this
      have hlen2_wf : (encodeAdjGraph D.toWellFormed.toAdjSigmaGraph).bankLen 2 = E := by
        rw [hwf_spec.2.2.1, hE_wf]
      refine ⟨rfl, hlen1_wf.symm, hlen2_wf.symm, rfl, ?_, ?_, ?_⟩
      · intro b hb i hi
        match b with
        | 0 =>
          have hi3 : i < 3 := by simpa [encodeAdjGraph_eq, RAMInput.bankLen_eq] using hi
          have h00 := hwf_spec.2.2.2.1
          have h01 := hwf_spec.2.2.2.2.1
          have h02 := hwf_spec.2.2.2.2.2.1
          match i with
          | 0 =>
            rw [h00]
            simp [hm0, stA, RAMState.setMem_eq, LabeledGraphDB.toWellFormed, N]
          | 1 =>
            rw [h01]
            simp [hm0, stA, RAMState.setMem_eq, K]
          | 2 =>
            rw [h02, hE_wf]
            simp [hm0, stA, RAMState.setMem_eq, E]
        | 1 =>
          rw [hlen1_wf] at hi
          have h1_rhs : (encodeAdjGraph D.toWellFormed.toAdjSigmaGraph).read 1 i =
              (csrLists D.toWellFormed.toAdjSigmaGraph).1.getD i 0 := by
            have hlen : (csrLists D.toWellFormed.toAdjSigmaGraph).1.length = N * K + 1 := by
              simpa [encodeAdjGraph_eq, RAMInput.bankLen_eq] using hlen1_wf
            simp [encodeAdjGraph_eq, hlen, hi]
          rw [h1_rhs, ← show (labeledCSRLists D).1 =
            (csrLists D.toWellFormed.toAdjSigmaGraph).1 from hoffs_eq]
          simp only [RAMInput.read_eq, show (1 : ℕ) < 4 by omega, hi, true_and, ↓reduceIte,
            one_ne_zero, hm1 i hi]
        | 2 =>
          rw [hlen2_wf] at hi
          have hiL : i < (labeledCSRLists D).2.length := hE_eq.symm ▸ hi
          have h2_rhs : (encodeAdjGraph D.toWellFormed.toAdjSigmaGraph).read 2 i =
              (csrLists D.toWellFormed.toAdjSigmaGraph).2.getD i 0 := by
            have hlen : (csrLists D.toWellFormed.toAdjSigmaGraph).2.length = E := by
              simpa [encodeAdjGraph_eq, RAMInput.bankLen_eq] using hlen2_wf
            simp [encodeAdjGraph_eq, hlen, hi]
          rw [h2_rhs]
          have hmap_get : (csrLists D.toWellFormed.toAdjSigmaGraph).2.getD i 0 =
              D.vertList.idxOf ((labeledCSRLists D).2.getD i 0) := by
            rw [show (csrLists D.toWellFormed.toAdjSigmaGraph).2 =
              (labeledCSRLists D).2.map (fun v ↦ D.vertList.idxOf v) from hdsts_eq]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem hiL, Option.map_some, Option.getD_some]
          rw [hmap_get]
          simp only [RAMInput.read_eq, show (2 : ℕ) < 4 by omega, hi, true_and, ↓reduceIte,
            OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, hD2 i hi]
      · intro i hi
        simp only [RAMInput.read_eq, show (3 : ℕ) < 4 by omega, show i < N from hi, true_and,
          ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, show (3 : ℕ) ≠ 2 by omega,
          hm3 i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      · exact toWellFormed_mem_edges D
  refine ⟨makeWellFormedRAM, fun D ↦ ⟨(hmain D).1, (hmain D).2.1⟩, (20 * (K : ℝ) + 30 : ℝ),
    by positivity, fun D ↦ ?_⟩
  have hN_sz : D.vertList.length ≤ D.toGraphDB.graph.size := by
    have hv : D.toGraphDB.graph.verts.card = D.vertList.length := by
      rw [← GraphDB.verts_eq, LabeledGraphDB.toGraphDB_verts,
        List.toFinset_card_of_nodup D.vertList_nodup]
    have hle := le_max_left D.toGraphDB.graph.verts.card D.toGraphDB.graph.edges.card
    rw [SigmaGraph.size_eq, ← hv]
    exact hle
  have hE_sz : D.toGraphDB.edges.card ≤ D.toGraphDB.graph.size := le_max_right _ _
  set S : ℝ := max 1 (D.toGraphDB.graph.size : ℝ)
  have h1_S : (1 : ℝ) ≤ S := le_max_left _ _
  have hsz_S : (D.toGraphDB.graph.size : ℝ) ≤ S := le_max_right _ _
  have hNr : (D.vertList.length : ℝ) ≤ S := (Nat.cast_le.mpr hN_sz).trans hsz_S
  have hEr : (D.toGraphDB.edges.card : ℝ) ≤ S := (Nat.cast_le.mpr hE_sz).trans hsz_S
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_pos (Fintype.card Sym)
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have hmul1 : 10 * (K : ℝ) * (D.vertList.length : ℝ) ≤ 10 * (K : ℝ) * S :=
    mul_le_mul_of_nonneg_left hNr (by positivity)
  have hmul2 : 10 * S ≤ 10 * (K : ℝ) * S :=
    mul_le_mul_of_nonneg_right (by linarith) hS0
  calc (makeWellFormedRAM.time (encodeLabeledDB D) : ℝ)
      ≤ (10 * (D.vertList.length * K) + 10 * D.toGraphDB.edges.card + 30 : ℕ) :=
        Nat.cast_le.mpr (hmain D).2.2
    _ = 10 * (K : ℝ) * (D.vertList.length : ℝ) +
        10 * (D.toGraphDB.edges.card : ℝ) + 30 := by push_cast; ring
    _ ≤ 10 * (K : ℝ) * S + 10 * S + 30 * S := by linarith
    _ ≤ (20 * (K : ℝ) + 30) * S := by linarith


end Papers.arxiv_2101_01945
