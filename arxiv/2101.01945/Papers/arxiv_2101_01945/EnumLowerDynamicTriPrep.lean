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

public import Papers.arxiv_2101_01945.EnumLowerDynamicOMvBase

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6 & 7.2 (Triangle Base Database & `O(n²)` Word-RAM Prep — Thms 6.3(2) & 7.6(2))

Constructs the constant five-letter query `qFiveA = a·a·a·a·a`, the four-layer base graph database
`triBaseDB G` (`4n + 2` vertices, `≤ 3n²` edges), the structural characterization `IsTriGraphDB`
for the `u`-augmented database `D_{G, u}`, and the `O(n²)` Word-RAM builder `triBasePrep` that
materializes `encodeDBQuery (triBaseDB G, qFiveA)` in banks `0..3` ready for `DynHostInv`.
-/

namespace Papers.arxiv_2101_01945

public section

/-- Peel off the final iteration of `RAMProg.execFor` starting at `0`. -/
theorem RAMProg.execFor_succ_zero (rIdx : ℕ) (run : RAMState → RAMState × ℕ × ℕ)
    (k : ℕ) (st : RAMState) :
    RAMProg.execFor rIdx run (k + 1) 0 st =
      let (st₁, s₁, m₁) := RAMProg.execFor rIdx run k 0 st
      let (st₂, s₂, m₂) := run (st₁.setReg rIdx k)
      (st₂, s₁ + (1 + s₂), max m₁ (max k m₂)) := by
  have hstep1 : ∀ st', RAMProg.execFor rIdx run 1 k st' =
      let r := run (st'.setReg rIdx k)
      (r.1, 1 + r.2.1, max k r.2.2) := fun st' ↦ by
    simp only [RAMProg.execFor_zero, RAMProg.execFor_succ, Nat.add_zero, Nat.max_zero]
  have h := RAMProg.execFor_add rIdx run k 1 0 st
  rcases h1 : RAMProg.execFor rIdx run k 0 st with ⟨st₁, s₁, m₁⟩
  rw [h1] at h; dsimp only at h
  rw [Nat.zero_add, hstep1] at h; dsimp only at h
  rcases h2 : run (st₁.setReg rIdx k) with ⟨st₂, s₂, m₂⟩
  rw [h2] at h; dsimp only at h
  dsimp only; rw [h2]; exact h

/-! ### 1. Constant Five-Letter Query `qFiveA` and Base Database `triBaseDB` -/

/-- Constant five-step regular path query `q = a · a · a · a · a` over unary alphabet `Fin 1`. -/
@[expose] def qFiveA : RE (Fin 1) :=
  .concat (.atom (some 0))
    (.concat (.atom (some 0))
      (.concat (.atom (some 0))
        (.concat (.atom (some 0)) (.atom (some 0)))))

theorem qFiveA_size : qFiveA.size = 17 := rfl

theorem qFiveA_toPrefixTokens : qFiveA.toPrefixTokens = [3, 1, 3, 1, 3, 1, 3, 1, 1] := by
  have heq : (Fintype.equivFin (Fin 1) 0).val = 0 := by
    have := (Fintype.equivFin (Fin 1) 0).isLt
    simp only [Fintype.card_fin] at this
    omega
  simp [qFiveA, heq]

theorem mem_qFiveA_lang (w : List (Fin 1)) : w ∈ qFiveA.lang ↔ w = [0, 0, 0, 0, 0] := by
  simp only [qFiveA, RE.lang_atom_some, RE.lang_concat,
    Language.mem_mul]
  constructor
  · rintro ⟨w1, rfl, w2, ⟨w3, rfl, w4, ⟨w5, rfl, w6, ⟨w7, rfl, w8, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rfl
  · rintro rfl
    exact ⟨[0], rfl, [0, 0, 0, 0], ⟨[0], rfl, [0, 0, 0],
      ⟨[0], rfl, [0, 0], ⟨[0], rfl, [0], rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-- Four-layer base graph database `triBaseDB G` on `4n + 2` vertices over `Fin 1`:
vertices `l * n + i` (`l ∈ {0, 1, 2, 3}, i < n`), plus isolated source `4n` and sink `4n + 1`;
edges `(l * n + i, 0, (l + 1) * n + j)` for `l ∈ {0, 1, 2}` whenever `G.adj i j = true`. -/
@[expose] def triBaseDB (G : TriangleInst) : AdjGraphDB (Fin 1) where
  numVerts := 4 * G.n + 2
  adj := fun u x ↦ match x with
    | none => []
    | some _ =>
      if h0 : u.val < G.n then
        ((List.finRange G.n).filter (fun j ↦ G.adj ⟨u.val, h0⟩ j)).map
          (fun j ↦ ⟨G.n + j.val, by omega⟩)
      else if h1 : u.val < 2 * G.n then
        ((List.finRange G.n).filter (fun j ↦ G.adj ⟨u.val - G.n, by omega⟩ j)).map
          (fun j ↦ ⟨2 * G.n + j.val, by omega⟩)
      else if h2 : u.val < 3 * G.n then
        ((List.finRange G.n).filter (fun j ↦ G.adj ⟨u.val - 2 * G.n, by omega⟩ j)).map
          (fun j ↦ ⟨3 * G.n + j.val, by omega⟩)
      else []
  adj_nodup := fun u x ↦ by
    cases x with
    | none => simp
    | some _ =>
      split_ifs
      · exact ((List.nodup_finRange G.n).filter _).map
          (fun a b hab ↦ Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega))
      · exact ((List.nodup_finRange G.n).filter _).map
          (fun a b hab ↦ Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega))
      · exact ((List.nodup_finRange G.n).filter _).map
          (fun a b hab ↦ Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega))
      · simp
  adj_none_empty := fun _ ↦ rfl

theorem triBaseDB_card_edges_le (G : TriangleInst) :
    (triBaseDB G).toGraphDB.edges.card ≤ 3 * G.n * G.n := by
  change (triBaseDB G).toAdjSigmaGraph.toSigmaGraph.edges.card ≤ 3 * G.n * G.n
  rw [AdjSigmaGraph.card_toSigmaGraph_edges]
  have hsum : ∀ u : Fin (4 * G.n + 2),
      ∑ x : Option (Fin 1), ((triBaseDB G).adj u x).length ≤
        if u.val < 3 * G.n then G.n else 0 := by
    intro u
    rw [Fintype.sum_option, (triBaseDB G).adj_none_empty u, List.length_nil,
      Nat.zero_add, Fintype.sum_unique]
    dsimp only [triBaseDB]
    by_cases h0 : u.val < G.n
    · simp only [h0, ↓reduceDIte, show u.val < 3 * G.n by omega, ↓reduceIte, List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    · by_cases h1 : u.val < 2 * G.n
      · simp only [h0, h1, ↓reduceDIte, show u.val < 3 * G.n by omega, ↓reduceIte, List.length_map]
        exact (List.length_filter_le _ _).trans (by simp)
      · by_cases h2 : u.val < 3 * G.n
        · simp only [h0, h1, h2, ↓reduceDIte, ↓reduceIte, List.length_map]
          exact (List.length_filter_le _ _).trans (by simp)
        · simp only [h0, h1, h2, ↓reduceDIte, ↓reduceIte, List.length_nil, le_rfl]
  calc ∑ u : Fin (4 * G.n + 2), ∑ x : Option (Fin 1), ((triBaseDB G).adj u x).length
      ≤ ∑ u : Fin (4 * G.n + 2), (if u.val < 3 * G.n then G.n else 0) :=
        Finset.sum_le_sum fun u _ ↦ hsum u
    _ = ∑ u ∈ Finset.range (4 * G.n + 2), (if u < 3 * G.n then G.n else 0) :=
        Fin.sum_univ_eq_sum_range (fun u ↦ if u < 3 * G.n then G.n else 0) (4 * G.n + 2)
    _ = (∑ _u ∈ Finset.range (3 * G.n), G.n) + (∑ _u ∈ Finset.range (G.n + 2), 0) := by
        rw [show 4 * G.n + 2 = 3 * G.n + (G.n + 2) by omega, Finset.sum_range_add]
        congr 1
        · refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [Finset.mem_range] at hu; simp [hu]
        · refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp [show ¬ 3 * G.n + u < 3 * G.n by omega]
    _ = 3 * G.n * G.n := by simp

theorem encodeDBQuery_triBase_qFiveA_baseBound_le (G : TriangleInst) :
    (encodeDBQuery (triBaseDB G, qFiveA)).baseBound ≤ 6 * G.n * G.n + 12 * G.n + 30 := by
  set D := triBaseDB G
  set inp := encodeDBQuery (D, qFiveA)
  set N := 4 * G.n + 2
  set E := D.toGraphDB.edges.card
  have hspec := encodeAdjGraph_spec D.toAdjSigmaGraph
  have hE_def : D.toAdjSigmaGraph.toSigmaGraph.edges.card = E := rfl
  have hE_le : E ≤ 3 * G.n * G.n := triBaseDB_card_edges_le G
  have hK : Fintype.card (Fin 1) + 1 = 2 := by decide
  have hr_lt3 : ∀ b < 3, ∀ i, inp.read b i = (encodeAdjGraph D.toAdjSigmaGraph).read b i :=
    fun b hb i ↦ by
      dsimp only [RAMInput.read_eq]
      simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq, hb, show b < 4 by omega]
  have hlen0 : inp.len 0 = 3 := by simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq]
  have hlen1 : inp.len 1 = 2 * N + 1 := by
    have h1 := hspec.2.1
    have h1' : inp.len 1 = N * 2 + 1 := by
      simpa [inp, encodeDBQuery_eq, RAMInput.bankLen_eq, encodeAdjGraph_eq, hK, D, triBaseDB,
        N] using h1
    omega
  have hlen2 : inp.len 2 = E := by
    have h2 : (encodeAdjGraph D.toAdjSigmaGraph).bankLen 2 = E := by
      rw [← hE_def]; exact hspec.2.2.1
    simpa [inp, encodeDBQuery_eq, RAMInput.bankLen_eq, encodeAdjGraph_eq] using h2
  have hlen3 : inp.len 3 = 9 := by
    simp [inp, encodeDBQuery_eq, qFiveA_toPrefixTokens]
  have htw : inp.totalWords = 2 * N + E + 13 := by
    have h4 : inp.numBanks = 4 := rfl
    rw [RAMInput.totalWords_eq, h4, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hlen0, hlen1, hlen2, hlen3]
    omega
  have hmw : inp.maxWord ≤ max N (max E 3) := by
    rw [RAMInput.maxWord_eq]
    refine Finset.sup_le fun b hb ↦ ?_
    have hb4 : b < 4 := Finset.mem_range.mp hb
    refine Finset.sup_le fun i hi ↦ ?_
    have hil : i < inp.len b := Finset.mem_range.mp hi
    have hread : inp.data b i = inp.read b i := by
      simp [show b < inp.numBanks from hb4, hil]
    rw [hread]
    interval_cases b
    · rw [hlen0] at hil; rw [hr_lt3 0 (by omega)]
      interval_cases i
      · rw [hspec.2.2.2.1]; exact le_max_left _ _
      · rw [hspec.2.2.2.2.1, hK]
        exact (by omega : 2 ≤ 3).trans ((le_max_right _ _).trans (le_max_right _ _))
      · rw [hspec.2.2.2.2.2.1, hE_def]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [hlen1] at hil; rw [hr_lt3 1 (by omega)]
      have hmono : ∀ a b, a ≤ b → b ≤ N * 2 →
          (encodeAdjGraph D.toAdjSigmaGraph).read 1 a ≤
          (encodeAdjGraph D.toAdjSigmaGraph).read 1 b := by
        intro a b hab hb
        induction b with
        | zero =>
          have : a = 0 := by omega
          subst this; exact le_rfl
        | succ b ih =>
          rcases Nat.eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · have hprev := ih (by omega) (by omega)
            have hstep : (encodeAdjGraph D.toAdjSigmaGraph).read 1 b ≤
                (encodeAdjGraph D.toAdjSigmaGraph).read 1 (b + 1) :=
              hspec.2.2.2.2.2.2.2.2.1 b
                (by change b < N * (Fintype.card (Fin 1) + 1); rw [hK]; omega)
            exact hprev.trans hstep
      have hleE := (hmono i (N * 2) (by omega) le_rfl).trans
        (le_of_eq (by simpa [hK, hE_def, D, triBaseDB, N] using hspec.2.2.2.2.2.2.2.1))
      exact hleE.trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [hlen2] at hil; rw [hr_lt3 2 (by omega)]
      have hltN : (encodeAdjGraph D.toAdjSigmaGraph).read 2 i < N :=
        hspec.2.2.2.2.2.2.2.2.2.1 i (by simpa [hE_def] using hil)
      exact (Nat.le_of_lt hltN).trans (le_max_left _ _)
    · rw [hlen3] at hil
      have h3 : inp.read 3 i = qFiveA.toPrefixTokens.getD i 0 := by
        simp [inp, encodeDBQuery_eq, hil, qFiveA_toPrefixTokens]
      rw [h3, qFiveA_toPrefixTokens]
      interval_cases i <;>
        exact (by decide : _ ≤ 3).trans ((le_max_right _ _).trans (le_max_right _ _))
  change max 2 (inp.totalWords + inp.maxWord) ≤ _
  rw [htw]
  have hmw' : inp.maxWord ≤ 3 * G.n * G.n + 4 * G.n + 5 :=
    hmw.trans (max_le (by dsimp only [N]; nlinarith) (max_le (by nlinarith) (by nlinarith)))
  dsimp only [N]
  exact max_le (by omega) (by nlinarith)

/-! ### 2. Structural Characterization `IsTriGraphDB` & Semantics of `D_{G, u}` -/

/-- Structural predicate for the dynamic database `D_{G, u}` obtained from `triBaseDB G` by
adding `(4n, 0, u)` and `(3n + u, 0, 4n + 1)` (or base `triBaseDB G` when `aug = none`). -/
@[expose] def IsTriGraphDB (G : TriangleInst) (aug : Option (Fin G.n))
    (D : DynGraphDB (Fin 1)) : Prop :=
  D.vList = List.range (4 * G.n + 2) ∧
  ∀ e : ℕ × Fin 1 × ℕ, e ∈ D.edges ↔
    (∃ (l : Fin 3) (i j : Fin G.n),
      e = (l.val * G.n + i.val, 0, (l.val + 1) * G.n + j.val) ∧ G.adj i j = true) ∨
    (∃ u : Fin G.n, aug = some u ∧
      (e = (4 * G.n, 0, u.val) ∨ e = (3 * G.n + u.val, 0, 4 * G.n + 1)))

theorem triBaseDB_isTriGraphDB (G : TriangleInst) :
    IsTriGraphDB G none (triBaseDB G).toDynGraphDB := by
  refine ⟨rfl, fun ⟨u, a, v⟩ ↦ ?_⟩
  have ha : a = 0 := Subsingleton.elim a 0
  subst ha
  rw [AdjGraphDB.mem_toDynGraphDB_edges]
  simp only [AdjGraphDB.toGraphDB_eq, GraphDB.edges_eq, AdjSigmaGraph.mem_toSigmaGraph_edges,
    reduceCtorEq, false_and, exists_false, or_false]
  constructor
  · rintro ⟨hu, hv, hmem⟩
    have hmem' : (⟨v, hv⟩ : Fin (4 * G.n + 2)) ∈
        (if h0 : u < G.n then
          ((List.finRange G.n).filter (fun j ↦ G.adj ⟨u, h0⟩ j)).map
            (fun j ↦ (⟨G.n + j.val, by omega⟩ : Fin (4 * G.n + 2)))
        else if h1 : u < 2 * G.n then
          ((List.finRange G.n).filter (fun j ↦ G.adj ⟨u - G.n, by omega⟩ j)).map
            (fun j ↦ (⟨2 * G.n + j.val, by omega⟩ : Fin (4 * G.n + 2)))
        else if h2 : u < 3 * G.n then
          ((List.finRange G.n).filter (fun j ↦ G.adj ⟨u - 2 * G.n, by omega⟩ j)).map
            (fun j ↦ (⟨3 * G.n + j.val, by omega⟩ : Fin (4 * G.n + 2)))
        else []) := hmem
    split_ifs at hmem' with h0 h1 h2
    · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hmem'
      rcases hmem' with ⟨j, hj, hv'⟩
      exact ⟨⟨0, by decide⟩, ⟨u, h0⟩, j, by
        have := congrArg Fin.val hv'; dsimp at this; ext <;> simp [this], hj⟩
    · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hmem'
      rcases hmem' with ⟨j, hj, hv'⟩
      exact ⟨⟨1, by decide⟩, ⟨u - G.n, by omega⟩, j, by
        have := congrArg Fin.val hv'; dsimp at this
        refine Prod.ext (by dsimp; omega) (Prod.ext rfl (by dsimp; omega)), hj⟩
    · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hmem'
      rcases hmem' with ⟨j, hj, hv'⟩
      exact ⟨⟨2, by decide⟩, ⟨u - 2 * G.n, by omega⟩, j, by
        have := congrArg Fin.val hv'; dsimp at this
        refine Prod.ext (by dsimp; omega) (Prod.ext rfl (by dsimp; omega)), hj⟩
    · simp at hmem'
  · rintro ⟨l, i, j, heq, hadj⟩
    rcases Prod.mk.inj heq with ⟨hu, h2⟩
    rcases Prod.mk.inj h2 with ⟨_, hv⟩
    have hl_lt := l.isLt; have hi_lt := i.isLt; have hj_lt := j.isLt
    have hu_lt : u < 4 * G.n + 2 := by nlinarith
    have hv_lt : v < 4 * G.n + 2 := by nlinarith
    refine ⟨hu_lt, hv_lt, ?_⟩
    suffices (⟨v, hv_lt⟩ : Fin (4 * G.n + 2)) ∈
        (if h0 : u < G.n then
          ((List.finRange G.n).filter (fun j ↦ G.adj ⟨u, h0⟩ j)).map
            (fun j ↦ (⟨G.n + j.val, by omega⟩ : Fin (4 * G.n + 2)))
        else if h1 : u < 2 * G.n then
          ((List.finRange G.n).filter (fun j ↦ G.adj ⟨u - G.n, by omega⟩ j)).map
            (fun j ↦ (⟨2 * G.n + j.val, by omega⟩ : Fin (4 * G.n + 2)))
        else if h2 : u < 3 * G.n then
          ((List.finRange G.n).filter (fun j ↦ G.adj ⟨u - 2 * G.n, by omega⟩ j)).map
            (fun j ↦ (⟨3 * G.n + j.val, by omega⟩ : Fin (4 * G.n + 2)))
        else []) from this
    rcases l with ⟨lval, hl⟩
    interval_cases lval
    · dsimp only at hu hv
      simp only [show u < G.n by omega, ↓reduceDIte, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and]
      have hi_eq : (⟨u, by omega⟩ : Fin G.n) = i := Fin.ext (by dsimp only; omega)
      exact ⟨j, by rw [hi_eq]; exact hadj, Fin.ext (by dsimp at hv ⊢; omega)⟩
    · dsimp only at hu hv
      simp only [show ¬ u < G.n by omega, show u < 2 * G.n by omega, ↓reduceDIte, List.mem_map,
        List.mem_filter, List.mem_finRange, true_and]
      have hi_eq : (⟨u - G.n, by omega⟩ : Fin G.n) = i := Fin.ext (by dsimp only; omega)
      exact ⟨j, by rw [hi_eq]; exact hadj, Fin.ext (by dsimp at hv ⊢; omega)⟩
    · dsimp only at hu hv
      simp only [show ¬ u < G.n by omega, show ¬ u < 2 * G.n by omega, show u < 3 * G.n by omega,
        ↓reduceDIte, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      have hi_eq : (⟨u - 2 * G.n, by omega⟩ : Fin G.n) = i := Fin.ext (by dsimp only; omega)
      exact ⟨j, by rw [hi_eq]; exact hadj, Fin.ext (by dsimp at hv ⊢; omega)⟩

theorem IsTriGraphDB.vList_length {G : TriangleInst} {aug : Option (Fin G.n)}
    {D : DynGraphDB (Fin 1)} (h : IsTriGraphDB G aug D) :
    D.vList.length = 4 * G.n + 2 := by
  rw [h.1, List.length_range]

theorem IsTriGraphDB.mem_rpqEval {G : TriangleInst} {u : Fin G.n}
    {D : DynGraphDB (Fin 1)} (h : IsTriGraphDB G (some u) D) (x y : ℕ) :
    (x, y) ∈ rpqEval D.toGraphDB qFiveA ↔
      x = 4 * G.n ∧ y = 4 * G.n + 1 ∧
      ∃ j k : Fin G.n, G.adj u j = true ∧ G.adj j k = true ∧ G.adj u k = true := by
  have hedge : ∀ (a b : ℕ) (c : Option (Fin 1)),
      (a, c, b) ∈ D.toGraphDB.graph.edges ↔
        c = some 0 ∧
        ((∃ (l : Fin 3) (i j : Fin G.n),
            a = l.val * G.n + i.val ∧ b = (l.val + 1) * G.n + j.val ∧ G.adj i j = true) ∨
         (a = 4 * G.n ∧ b = u.val) ∨ (a = 3 * G.n + u.val ∧ b = 4 * G.n + 1)) := by
    intro a b c
    simp only [
      DynGraphDB.toGraphDB_graph_edges, Finset.mem_image, h.2]
    constructor
    · rintro ⟨⟨a', d, b'⟩, hmem, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      have hd : d = 0 := Subsingleton.elim d 0
      subst hd
      refine ⟨rfl, ?_⟩
      rcases hmem with ⟨l, i, j, he, hadj⟩ | ⟨u', hu', h1 | h2⟩
      · simp only [Prod.mk.injEq] at he
        exact Or.inl ⟨l, i, j, he.1, he.2.2, hadj⟩
      · cases hu'; simp only [Prod.mk.injEq] at h1
        exact Or.inr (Or.inl ⟨h1.1, h1.2.2⟩)
      · cases hu'; simp only [Prod.mk.injEq] at h2
        exact Or.inr (Or.inr ⟨h2.1, h2.2.2⟩)
    · rintro ⟨rfl, hcases⟩
      refine ⟨(a, 0, b), ?_, rfl⟩
      rcases hcases with ⟨l, i, j, rfl, rfl, hadj⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨l, i, j, rfl, hadj⟩
      · exact Or.inr ⟨u, rfl, Or.inl rfl⟩
      · exact Or.inr ⟨u, rfl, Or.inr rfl⟩
  constructor
  · rintro ⟨_, _, p, hp⟩
    rw [mem_qFiveA_lang] at hp
    cases p with
    | nil _ => simp at hp
    | cons he1 p1 =>
      rename_i v1 c1; rcases (hedge _ _ _).mp he1 with ⟨rfl, hd1⟩
      cases p1 with
      | nil _ => simp at hp
      | cons he2 p2 =>
        rename_i v2 c2; rcases (hedge _ _ _).mp he2 with ⟨rfl, hd2⟩
        cases p2 with
        | nil _ => simp at hp
        | cons he3 p3 =>
          rename_i v3 c3; rcases (hedge _ _ _).mp he3 with ⟨rfl, hd3⟩
          cases p3 with
          | nil _ => simp at hp
          | cons he4 p4 =>
            rename_i v4 c4; rcases (hedge _ _ _).mp he4 with ⟨rfl, hd4⟩
            cases p4 with
            | nil _ => simp at hp
            | cons he5 p5 =>
              rename_i v5 c5; rcases (hedge _ _ _).mp he5 with ⟨rfl, hd5⟩
              cases p5 with
              | cons he6 _ =>
                rename_i v6 c6; rcases (hedge _ _ _).mp he6 with ⟨rfl, _⟩
                simp at hp
              | nil _ =>
                have hlay : ∀ a b,
                    ((∃ (l : Fin 3) (i j : Fin G.n),
                        a = l.val * G.n + i.val ∧ b = (l.val + 1) * G.n + j.val ∧
                        G.adj i j = true) ∨
                     (a = 4 * G.n ∧ b = u.val) ∨
                     (a = 3 * G.n + u.val ∧ b = 4 * G.n + 1)) →
                    (a = 4 * G.n ∧ b < G.n) ∨
                    (a < G.n ∧ G.n ≤ b ∧ b < 2 * G.n) ∨
                    (G.n ≤ a ∧ a < 2 * G.n ∧ 2 * G.n ≤ b ∧ b < 3 * G.n) ∨
                    (2 * G.n ≤ a ∧ a < 3 * G.n ∧ 3 * G.n ≤ b ∧ b < 4 * G.n) ∨
                    (3 * G.n ≤ a ∧ a < 4 * G.n ∧ b = 4 * G.n + 1) := by
                  rintro a b (⟨⟨l, hl⟩, i, j, rfl, rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · have hi := i.isLt; have hj := j.isLt
                    interval_cases l
                    · dsimp only; right; left; exact ⟨by omega, by omega, by omega⟩
                    · dsimp only; right; right; left
                      exact ⟨by omega, by omega, by omega, by omega⟩
                    · dsimp only; right; right; right; left
                      exact ⟨by omega, by omega, by omega, by omega⟩
                  · left; exact ⟨rfl, u.isLt⟩
                  · have hu := u.isLt
                    right; right; right; right; exact ⟨by omega, by omega, rfl⟩
                have hl1 := hlay _ _ hd1; have hl2 := hlay _ _ hd2
                have hl3 := hlay _ _ hd3; have hl4 := hlay _ _ hd4
                have hl5 := hlay _ _ hd5
                have hv1_lt : x = 4 * G.n ∧ v1 < G.n := by omega
                have hv2_lt : G.n ≤ v2 ∧ v2 < 2 * G.n := by omega
                have hv3_lt : 2 * G.n ≤ v3 ∧ v3 < 3 * G.n := by omega
                have hv4_lt : 3 * G.n ≤ v4 ∧ v4 < 4 * G.n := by omega
                have hv5_eq : y = 4 * G.n + 1 := by omega
                have hu1 : v1 = u.val := by
                  rcases hd1 with ⟨⟨l, hl⟩, i, _, hx, _, _⟩ | ⟨_, hv⟩ | ⟨hx, _⟩
                  · have hi := i.isLt; interval_cases l <;> (dsimp only at hx; omega)
                  · exact hv
                  · have hu := u.isLt; omega
                rcases hd2 with ⟨⟨l2, hl2'⟩, i2, j2, hv1_e, hv2_e, hadj2⟩ | ⟨h4, _⟩ | ⟨h3, _⟩
                · have hi2_lt := i2.isLt; have hj2_lt := j2.isLt
                  have hl2z : l2 = 0 := by interval_cases l2 <;> (dsimp only at hv1_e; omega)
                  subst hl2z
                  have hi2 : i2 = u := Fin.ext (by dsimp only at hv1_e; omega)
                  subst i2
                  rcases hd3 with ⟨⟨l3, hl3'⟩, i3, j3, hv2_e', hv3_e, hadj3⟩ | ⟨h4, _⟩ | ⟨h3, _⟩
                  · have hi3_lt := i3.isLt; have hj3_lt := j3.isLt
                    have hl3o : l3 = 1 := by interval_cases l3 <;> (dsimp only at hv2_e'; omega)
                    subst hl3o
                    have hi3 : i3 = j2 := Fin.ext (by dsimp only at hv2_e hv2_e'; omega)
                    subst i3
                    rcases hd4 with
                        ⟨⟨l4, hl4'⟩, i4, j4, hv3_e', hv4_e, hadj4⟩ | ⟨h4, _⟩ | ⟨h3, _⟩
                    · have hi4_lt := i4.isLt; have hj4_lt := j4.isLt
                      have hl4t : l4 = 2 := by interval_cases l4 <;> (dsimp only at hv3_e'; omega)
                      subst hl4t
                      have hi4 : i4 = j3 := Fin.ext (by dsimp only at hv3_e hv3_e'; omega)
                      subst i4
                      rcases hd5 with ⟨⟨l5, hl5'⟩, _, j5, _, hy5, _⟩ | ⟨h4, _⟩ | ⟨hv4_u, _⟩
                      · have hj5_lt := j5.isLt
                        interval_cases l5 <;> (dsimp only at hy5; omega)
                      · omega
                      · have hj4 : j4 = u := Fin.ext (by dsimp only at hv4_e; omega)
                        subst j4
                        refine ⟨hv1_lt.1, hv5_eq, j2, j3, hadj2, hadj3, ?_⟩
                        rw [G.symm]; exact hadj4
                    · omega
                    · omega
                  · omega
                  · omega
                · omega
                · omega
  · rintro ⟨rfl, rfl, j, k, huj, hjk, huk⟩
    have hV : ∀ z < 4 * G.n + 2, z ∈ D.toGraphDB.graph.verts := fun z hz ↦ by
      simp [
        DynGraphDB.toGraphDB_graph_verts, h.1, hz]
    have he1 : (4 * G.n, some (0 : Fin 1), u.val) ∈ D.toGraphDB.graph.edges :=
      (hedge _ _ _).mpr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    have he2 : (u.val, some (0 : Fin 1), G.n + j.val) ∈ D.toGraphDB.graph.edges :=
      (hedge _ _ _).mpr ⟨rfl, Or.inl ⟨⟨0, by decide⟩, u, j, by simp, by simp, huj⟩⟩
    have he3 : (G.n + j.val, some (0 : Fin 1), 2 * G.n + k.val) ∈ D.toGraphDB.graph.edges :=
      (hedge _ _ _).mpr ⟨rfl, Or.inl ⟨⟨1, by decide⟩, j, k, by simp, by simp, hjk⟩⟩
    have he4 : (2 * G.n + k.val, some (0 : Fin 1), 3 * G.n + u.val) ∈ D.toGraphDB.graph.edges :=
      (hedge _ _ _).mpr ⟨rfl, Or.inl ⟨⟨2, by decide⟩, k, u, by simp, by simp, by
        rw [G.symm]; exact huk⟩⟩
    have he5 : (3 * G.n + u.val, some (0 : Fin 1), 4 * G.n + 1) ∈ D.toGraphDB.graph.edges :=
      (hedge _ _ _).mpr ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    refine ⟨hV _ (by omega), hV _ (by omega),
      .cons he1 (.cons he2 (.cons he3 (.cons he4 (.cons he5 (.nil (hV _ (by omega))))))), ?_⟩
    rw [mem_qFiveA_lang]; rfl

theorem IsTriGraphDB.card_rpqEvalFinset_le {G : TriangleInst} {u : Fin G.n}
    {D : DynGraphDB (Fin 1)} (h : IsTriGraphDB G (some u) D) :
    (rpqEvalFinset D.toGraphDB qFiveA).card ≤ 1 := by
  have hsub : rpqEvalFinset D.toGraphDB qFiveA ⊆ {(4 * G.n, 4 * G.n + 1)} := by
    intro ⟨x, y⟩ hmem
    rw [mem_rpqEvalFinset_iff, h.mem_rpqEval] at hmem
    simp [hmem.1, hmem.2.1]
  exact (Finset.card_le_card hsub).trans (by simp)

theorem IsTriGraphDB.approx_nonempty_iff {G : TriangleInst} {u : Fin G.n}
    {D : DynGraphDB (Fin 1)} (h : IsTriGraphDB G (some u) D) {A : Finset (ℕ × ℕ)}
    (hA : IsRPQApprox D.toGraphDB qFiveA A) :
    A.Nonempty ↔ ∃ j k : Fin G.n, G.adj u j = true ∧ G.adj j k = true ∧ G.adj u k = true := by
  constructor
  · rintro ⟨⟨x, y⟩, hxy⟩
    exact ((h.mem_rpqEval x y).mp (hA.1 (x, y) hxy)).2.2
  · rintro ⟨j, k, huj, hjk, huk⟩
    have hev : (4 * G.n, 4 * G.n + 1) ∈ rpqEval D.toGraphDB qFiveA :=
      (h.mem_rpqEval (4 * G.n) (4 * G.n + 1)).mpr ⟨rfl, rfl, j, k, huj, hjk, huk⟩
    obtain ⟨w, hw⟩ := (hA.2 _ _ hev).1
    exact ⟨(4 * G.n, w), hw⟩

/-! ### 3. `O(n²)` Word-RAM Builder `triBasePrep` -/

/-- `O(n²)` Word-RAM program constructing `encodeDBQuery (triBaseDB G, qFiveA)` in banks `0..3`
and setting all `DynHostInv` interface registers (`10..18, 28, 29`) plus `0 := n`, `30 := 0`,
`31 := 4n`, `32 := 4n + 1`. Leaves all registers `≥ 40` and all banks `≥ 4` zero. -/
@[expose] def triBasePrep : RAMProg :=
  RAMProg.seqList
    [ .readIn 0 0 (.lit 0)
    , .assign 1 (.binOp .add (.binOp .mul (.lit 4) (.reg 0)) (.lit 2))
    , .assign 2 (.lit 0)
    -- Layers 0, 1, 2: vertices l * n + i -> (l + 1) * n + j for G.adj i j = true
    , .forRange 3 (.lit 3)
        (RAMProg.seqList
          [ .assign 8 (.binOp .mul (.binOp .add (.reg 3) (.lit 1)) (.reg 0))
          , .forRange 4 (.reg 0)
              (RAMProg.seqList
                [ .assign 7 (.binOp .add (.binOp .mul (.reg 3) (.reg 0)) (.reg 4))
                , .store (.lit 1) (.binOp .mul (.lit 2) (.reg 7)) (.reg 2)
                , .store (.lit 1) (.binOp .add (.binOp .mul (.lit 2) (.reg 7)) (.lit 1)) (.reg 2)
                , .forRange 5 (.reg 0)
                    (RAMProg.seqList
                      [ .readIn 6 1 (.binOp .add (.binOp .mul (.reg 4) (.reg 0)) (.reg 5))
                      , .ite (.reg 6)
                          (RAMProg.seqList
                            [ .store (.lit 2) (.reg 2) (.binOp .add (.reg 8) (.reg 5))
                            , .assign 2 (.binOp .add (.reg 2) (.lit 1)) ])
                          .skip ]) ]) ])
    -- Layer 3 + s + t: vertices 3n .. 4n + 1 (empty adjacency lists)
    , .forRange 4 (.binOp .add (.reg 0) (.lit 2))
        (RAMProg.seqList
          [ .assign 7 (.binOp .add (.binOp .mul (.lit 3) (.reg 0)) (.reg 4))
          , .store (.lit 1) (.binOp .mul (.lit 2) (.reg 7)) (.reg 2)
          , .store (.lit 1) (.binOp .add (.binOp .mul (.lit 2) (.reg 7)) (.lit 1)) (.reg 2) ])
    -- Sentinel, metadata bank 0, query bank 3, and DynHostInv interface registers
    , .store (.lit 1) (.binOp .mul (.lit 2) (.reg 1)) (.reg 2)
    , .store (.lit 0) (.lit 0) (.reg 1)
    , .store (.lit 0) (.lit 1) (.lit 2)
    , .store (.lit 0) (.lit 2) (.reg 2)
    , .store (.lit 3) (.lit 0) (.lit 3)
    , .store (.lit 3) (.lit 1) (.lit 1)
    , .store (.lit 3) (.lit 2) (.lit 3)
    , .store (.lit 3) (.lit 3) (.lit 1)
    , .store (.lit 3) (.lit 4) (.lit 3)
    , .store (.lit 3) (.lit 5) (.lit 1)
    , .store (.lit 3) (.lit 6) (.lit 3)
    , .store (.lit 3) (.lit 7) (.lit 1)
    , .store (.lit 3) (.lit 8) (.lit 1)
    , .assign 10 (.lit 3)
    , .assign 11 (.binOp .add (.binOp .mul (.lit 2) (.reg 1)) (.lit 1))
    , .assign 12 (.reg 2)
    , .assign 13 (.lit 9)
    , .assign 14 (.lit 0)
    , .assign 15 (.lit 1)
    , .assign 16 (.lit 2)
    , .assign 17 (.lit 3)
    , .assign 18 (.lit 15)
    , .assign 28 (.lit 0)
    , .assign 29 (.lit 14)
    , .assign 30 (.lit 0)
    , .assign 31 (.binOp .mul (.lit 4) (.reg 0))
    , .assign 32 (.binOp .add (.binOp .mul (.lit 4) (.reg 0)) (.lit 1)) ]

theorem triBasePrep_eq :
    triBasePrep =
      RAMProg.seqList
        [ .readIn 0 0 (.lit 0)
        , .assign 1 (.binOp .add (.binOp .mul (.lit 4) (.reg 0)) (.lit 2))
        , .assign 2 (.lit 0)
        -- Layers 0, 1, 2: vertices l * n + i -> (l + 1) * n + j for G.adj i j = true
        , .forRange 3 (.lit 3)
            (RAMProg.seqList
              [ .assign 8 (.binOp .mul (.binOp .add (.reg 3) (.lit 1)) (.reg 0))
              , .forRange 4 (.reg 0)
                  (RAMProg.seqList
                    [ .assign 7 (.binOp .add (.binOp .mul (.reg 3) (.reg 0)) (.reg 4))
                    , .store (.lit 1) (.binOp .mul (.lit 2) (.reg 7)) (.reg 2)
                    , .store (.lit 1) (.binOp .add (.binOp .mul (.lit 2) (.reg 7)) (.lit 1))
                      (.reg 2)
                    , .forRange 5 (.reg 0)
                        (RAMProg.seqList
                          [ .readIn 6 1 (.binOp .add (.binOp .mul (.reg 4) (.reg 0)) (.reg 5))
                          , .ite (.reg 6)
                              (RAMProg.seqList
                                [ .store (.lit 2) (.reg 2) (.binOp .add (.reg 8) (.reg 5))
                                , .assign 2 (.binOp .add (.reg 2) (.lit 1)) ])
                              .skip ]) ]) ])
        -- Layer 3 + s + t: vertices 3n .. 4n + 1 (empty adjacency lists)
        , .forRange 4 (.binOp .add (.reg 0) (.lit 2))
            (RAMProg.seqList
              [ .assign 7 (.binOp .add (.binOp .mul (.lit 3) (.reg 0)) (.reg 4))
              , .store (.lit 1) (.binOp .mul (.lit 2) (.reg 7)) (.reg 2)
              , .store (.lit 1) (.binOp .add (.binOp .mul (.lit 2) (.reg 7)) (.lit 1)) (.reg 2) ])
        -- Sentinel, metadata bank 0, query bank 3, and DynHostInv interface registers
        , .store (.lit 1) (.binOp .mul (.lit 2) (.reg 1)) (.reg 2)
        , .store (.lit 0) (.lit 0) (.reg 1)
        , .store (.lit 0) (.lit 1) (.lit 2)
        , .store (.lit 0) (.lit 2) (.reg 2)
        , .store (.lit 3) (.lit 0) (.lit 3)
        , .store (.lit 3) (.lit 1) (.lit 1)
        , .store (.lit 3) (.lit 2) (.lit 3)
        , .store (.lit 3) (.lit 3) (.lit 1)
        , .store (.lit 3) (.lit 4) (.lit 3)
        , .store (.lit 3) (.lit 5) (.lit 1)
        , .store (.lit 3) (.lit 6) (.lit 3)
        , .store (.lit 3) (.lit 7) (.lit 1)
        , .store (.lit 3) (.lit 8) (.lit 1)
        , .assign 10 (.lit 3)
        , .assign 11 (.binOp .add (.binOp .mul (.lit 2) (.reg 1)) (.lit 1))
        , .assign 12 (.reg 2)
        , .assign 13 (.lit 9)
        , .assign 14 (.lit 0)
        , .assign 15 (.lit 1)
        , .assign 16 (.lit 2)
        , .assign 17 (.lit 3)
        , .assign 18 (.lit 15)
        , .assign 28 (.lit 0)
        , .assign 29 (.lit 14)
        , .assign 30 (.lit 0)
        , .assign 31 (.binOp .mul (.lit 4) (.reg 0))
        , .assign 32 (.binOp .add (.binOp .mul (.lit 4) (.reg 0)) (.lit 1)) ] := rfl

private theorem take_succ_finRange_tri {m c : ℕ} (hc : c < m) :
    (List.finRange m).take (c + 1) = (List.finRange m).take c ++ [⟨c, hc⟩] := by
  rw [List.take_succ_eq_append_getElem (by simp [hc])]; simp

private def triBodyJ : RAMProg := RAMProg.seqList
  [ .readIn 6 1 (.binOp .add (.binOp .mul (.reg 4) (.reg 0)) (.reg 5))
  , .ite (.reg 6)
      (RAMProg.seqList
        [ .store (.lit 2) (.reg 2) (.binOp .add (.reg 8) (.reg 5))
        , .assign 2 (.binOp .add (.reg 2) (.lit 1)) ])
      .skip ]

private theorem triBasePrep_innerJ_spec (G : TriangleInst) (l : ℕ) (hl : l < 3)
    (i : Fin G.n) (st : RAMState) (cur₀ : ℕ)
    (h0 : st.regs 0 = G.n) (h1 : st.regs 1 = 4 * G.n + 2) (h2 : st.regs 2 = cur₀)
    (h3 : st.regs 3 = l) (h4 : st.regs 4 = i.val) (h8 : st.regs 8 = (l + 1) * G.n)
    (hcur : cur₀ ≤ 3 * G.n * G.n)
    (hreg30 : ∀ r ≥ 30, st.regs r = 0)
    (hmo : ∀ b, b ≠ 1 → b ≠ 2 → ∀ a, st.mem b a = 0) :
    let inp := encodeTriangle G
    let lst := ((List.finRange G.n).filter (fun j ↦ G.adj i j)).map (fun j ↦ (l + 1) * G.n + j.val)
    let r := RAMProg.execFor 5 (triBodyJ.exec inp) G.n 0 st
    r.1.regs 0 = G.n ∧ r.1.regs 1 = 4 * G.n + 2 ∧ r.1.regs 2 = cur₀ + lst.length ∧
    r.1.regs 3 = l ∧ r.1.regs 4 = i.val ∧ r.1.regs 8 = (l + 1) * G.n ∧
    (∀ r' ≥ 30, r.1.regs r' = 0) ∧
    (∀ a, r.1.mem 1 a = st.mem 1 a) ∧
    (∀ a < cur₀, r.1.mem 2 a = st.mem 2 a) ∧
    (∀ p (hp : p < lst.length), r.1.mem 2 (cur₀ + p) = lst[p]) ∧
    (∀ a ≥ cur₀ + lst.length, r.1.mem 2 a = st.mem 2 a) ∧
    (∀ b, b ≠ 1 → b ≠ 2 → ∀ a, r.1.mem b a = 0) ∧
    r.2.1 ≤ 12 * G.n ∧
    r.2.2 ≤ 3 * G.n * G.n + 4 * G.n + 4 := by
  set inp := encodeTriangle G
  set pref : ℕ → List ℕ := fun k ↦
    (((List.finRange G.n).take k).filter (fun j ↦ G.adj i j)).map (fun j ↦ (l + 1) * G.n + j.val)
  set Inv : ℕ → RAMState → Prop := fun k s ↦
    s.regs 0 = G.n ∧ s.regs 1 = 4 * G.n + 2 ∧ s.regs 2 = cur₀ + (pref k).length ∧
    s.regs 3 = l ∧ s.regs 4 = i.val ∧ s.regs 8 = (l + 1) * G.n ∧
    (∀ r' ≥ 30, s.regs r' = 0) ∧
    (∀ a, s.mem 1 a = st.mem 1 a) ∧
    (∀ a < cur₀, s.mem 2 a = st.mem 2 a) ∧
    (∀ p (hp : p < (pref k).length), s.mem 2 (cur₀ + p) = (pref k)[p]) ∧
    (∀ a ≥ cur₀ + (pref k).length, s.mem 2 a = st.mem 2 a) ∧
    (∀ b, b ≠ 1 → b ≠ 2 → ∀ a, s.mem b a = 0)
  have hInv : ∀ k ≤ G.n,
      let r := RAMProg.execFor 5 (triBodyJ.exec inp) k 0 st
      Inv k r.1 ∧ r.2.1 ≤ 12 * k ∧ r.2.2 ≤ 3 * G.n * G.n + 4 * G.n + 4 := by
    intro k hk
    have hloop := RAMProg.execFor_inv 5 (triBodyJ.exec inp) k Inv
      (fun _ ↦ 11) (3 * G.n * G.n + 4 * G.n + 4)
      (fun j hj s hs ↦ by
        rcases hs with ⟨hs0, hs1, hs2, hs3, hs4, hs8, hsr30, hsm1, hsm2p, hsm2k, hsm2hi, hsmo⟩
        have hj_lt : j < G.n := by omega
        have hlen_le : (pref j).length ≤ j := by
          dsimp only [pref]; rw [List.length_map]
          exact (List.length_filter_le _ _).trans (by simp)
        have hcur_le : cur₀ + (pref j).length ≤ 3 * G.n * G.n + G.n := by omega
        have hidx_le : i.val * G.n + j ≤ G.n * G.n := by
          have : (i.val + 1) * G.n ≤ G.n * G.n := Nat.mul_le_mul_right G.n i.isLt
          have : (i.val + 1) * G.n = i.val * G.n + G.n := by ring
          omega
        have hgn2 : G.n * G.n ≤ 3 * G.n * G.n := Nat.mul_le_mul_right G.n (by omega)
        have hread : inp.read 1 (i.val * G.n + j) = if G.adj i ⟨j, hj_lt⟩ then 1 else 0 :=
          encodeTriangle_read_adj G i ⟨j, hj_lt⟩
        have hpref_succ : pref (j + 1) =
            if G.adj i ⟨j, hj_lt⟩ then pref j ++ [(l + 1) * G.n + j] else pref j := by
          dsimp only [pref]
          rw [take_succ_finRange_tri hj_lt, List.filter_append, List.filter_cons, List.filter_nil]
          cases G.adj i ⟨j, hj_lt⟩ <;> simp
        have hl1_le : (l + 1) * G.n + j ≤ 4 * G.n := by
          have : (l + 1) * G.n ≤ 3 * G.n := Nat.mul_le_mul_right G.n (by omega)
          omega
        dsimp [-ne_eq, triBodyJ, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 5),
          RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 5), hs4, hs0, hread]
        cases hadj : G.adj i ⟨j, hj_lt⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
          refine ⟨⟨by simp [hs0], by simp [hs1], by simp [hs2, hpref_succ, hadj], by simp [hs3],
            by simp [hs4], by simp [hs8], fun r' hr' ↦ by
              simp [show r' ≠ 6 by omega, show r' ≠ 5 by omega, hsr30 r' hr'],
            hsm1, hsm2p, fun p hp ↦ by
              simp only [hpref_succ, hadj, Bool.false_eq_true, ↓reduceIte] at hp ⊢
              exact hsm2k p hp,
            fun a ha ↦ by
              simp only [hpref_succ, hadj, Bool.false_eq_true, ↓reduceIte] at ha
              exact hsm2hi a ha, hsmo⟩, by omega, ?_⟩
          repeat' first | apply max_le | omega
        · simp only [↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true,
            RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 6),
            RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 5),
            RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 6),
            RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 5),
            RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 6),
            RAMState.setReg_regs_self, hs2, hs8]
          have hcur1 : cur₀ + (pref j).length + 1 ≤ 3 * G.n * G.n + 4 * G.n + 4 := by
            have : G.n ≤ 4 * G.n := by omega
            omega
          refine ⟨⟨by simp [hs0], by simp [hs1], by
              simp [hpref_succ, hadj]; omega,
            by simp [hs3], by simp [hs4], by simp [hs8],
            fun r' hr' ↦ by
              simp [show r' ≠ 2 by omega, show r' ≠ 6 by omega, show r' ≠ 5 by omega,
                hsr30 r' hr'],
            fun a ↦ by simp [RAMState.setMem_eq, hsm1 a],
            fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ cur₀ + (pref j).length by omega,
              hsm2p a ha],
            fun p hp ↦ by
              simp only [hpref_succ, hadj, ↓reduceIte] at hp ⊢
              simp only [List.length_append, List.length_singleton] at hp
              by_cases hlt : p < (pref j).length
              · rw [List.getElem_append_left hlt]
                simp [RAMState.setMem_eq, show p ≠ (pref j).length by omega, hsm2k p hlt]
              · have hp_eq : p = (pref j).length := by omega
                subst hp_eq
                simp [RAMState.setMem_eq],
            fun a ha ↦ by
              simp only [hpref_succ, hadj, ↓reduceIte, List.length_append,
                List.length_singleton] at ha
              simp [RAMState.setMem_eq, show a ≠ cur₀ + (pref j).length by omega,
                hsm2hi a (by omega)],
            fun b hb1 hb2 a ↦ by simp [RAMState.setMem_eq, hb2, hsmo b hb1 hb2 a]⟩,
            by omega, ?_⟩
          repeat' first | apply max_le | omega)
      st ⟨h0, h1, by simp [pref, h2], h3, h4, h8, hreg30, fun _ ↦ rfl, fun _ _ ↦ rfl,
        fun _ hp ↦ by simp [pref] at hp, fun _ _ ↦ rfl, hmo⟩
    refine ⟨hloop.1, ?_, hloop.2.2.trans (max_le (by omega) le_rfl)⟩
    have hst := hloop.2.1; simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hst
    nlinarith
  have hres := hInv G.n le_rfl
  have hprefN : pref G.n =
      ((List.finRange G.n).filter (fun j ↦ G.adj i j)).map (fun j ↦ (l + 1) * G.n + j.val) := by
    dsimp only [pref]; rw [List.take_of_length_le (by simp)]
  rcases hres with ⟨⟨a0, a1, a2, a3, a4, a8, ar30, am1, am2p, am2k, am2hi, amo⟩, hs, hm⟩
  rw [hprefN] at a2 am2k am2hi
  exact ⟨a0, a1, a2, a3, a4, a8, ar30, am1, am2p, am2k, am2hi, amo, hs, hm⟩

private def triAdjList (G : TriangleInst) (u : ℕ) : List ℕ :=
  if h0 : u < G.n then
    ((List.finRange G.n).filter (fun j ↦ G.adj ⟨u, h0⟩ j)).map (fun j ↦ G.n + j.val)
  else if h1 : u < 2 * G.n then
    ((List.finRange G.n).filter (fun j ↦ G.adj ⟨u - G.n, by omega⟩ j)).map
      (fun j ↦ 2 * G.n + j.val)
  else if h2 : u < 3 * G.n then
    ((List.finRange G.n).filter (fun j ↦ G.adj ⟨u - 2 * G.n, by omega⟩ j)).map
      (fun j ↦ 3 * G.n + j.val)
  else []

private def triBlksOk (G : TriangleInst) (m : ℕ) (s : RAMState) : Prop :=
  s.regs 0 = G.n ∧ s.regs 1 = 4 * G.n + 2 ∧ s.regs 2 ≤ m * G.n ∧
  (∀ r' ≥ 30, s.regs r' = 0) ∧
  (∀ b, b ≠ 1 → b ≠ 2 → ∀ a, s.mem b a = 0) ∧
  (0 < m → s.mem 1 0 = 0) ∧
  (∀ u < m,
    s.mem 1 (2 * u + 1) = s.mem 1 (2 * u) ∧
    (if u + 1 < m then s.mem 1 (2 * (u + 1)) else s.regs 2) =
      s.mem 1 (2 * u + 1) + (triAdjList G u).length ∧
    ∀ p (hp : p < (triAdjList G u).length),
      s.mem 2 (s.mem 1 (2 * u + 1) + p) = (triAdjList G u)[p]) ∧
  (∀ a < 2 * m, s.mem 1 a ≤ s.regs 2) ∧
  (∀ a ≥ 2 * m, s.mem 1 a = 0) ∧
  (∀ a, s.mem 2 a ≤ 4 * G.n) ∧
  (∀ a ≥ s.regs 2, s.mem 2 a = 0)

private def triBodyI : RAMProg := RAMProg.seqList
  [ .assign 7 (.binOp .add (.binOp .mul (.reg 3) (.reg 0)) (.reg 4))
  , .store (.lit 1) (.binOp .mul (.lit 2) (.reg 7)) (.reg 2)
  , .store (.lit 1) (.binOp .add (.binOp .mul (.lit 2) (.reg 7)) (.lit 1)) (.reg 2)
  , .forRange 5 (.reg 0) triBodyJ ]

private def triBodyL : RAMProg := RAMProg.seqList
  [ .assign 8 (.binOp .mul (.binOp .add (.reg 3) (.lit 1)) (.reg 0))
  , .forRange 4 (.reg 0) triBodyI ]

private def triBodyTail : RAMProg := RAMProg.seqList
  [ .assign 7 (.binOp .add (.binOp .mul (.lit 3) (.reg 0)) (.reg 4))
  , .store (.lit 1) (.binOp .mul (.lit 2) (.reg 7)) (.reg 2)
  , .store (.lit 1) (.binOp .add (.binOp .mul (.lit 2) (.reg 7)) (.lit 1)) (.reg 2) ]

private def triTailProg : RAMProg := RAMProg.seqList
  [ .store (.lit 1) (.binOp .mul (.lit 2) (.reg 1)) (.reg 2)
  , .store (.lit 0) (.lit 0) (.reg 1), .store (.lit 0) (.lit 1) (.lit 2)
  , .store (.lit 0) (.lit 2) (.reg 2)
  , .store (.lit 3) (.lit 0) (.lit 3), .store (.lit 3) (.lit 1) (.lit 1)
  , .store (.lit 3) (.lit 2) (.lit 3), .store (.lit 3) (.lit 3) (.lit 1)
  , .store (.lit 3) (.lit 4) (.lit 3), .store (.lit 3) (.lit 5) (.lit 1)
  , .store (.lit 3) (.lit 6) (.lit 3), .store (.lit 3) (.lit 7) (.lit 1)
  , .store (.lit 3) (.lit 8) (.lit 1)
  , .assign 10 (.lit 3)
  , .assign 11 (.binOp .add (.binOp .mul (.lit 2) (.reg 1)) (.lit 1))
  , .assign 12 (.reg 2), .assign 13 (.lit 9)
  , .assign 14 (.lit 0), .assign 15 (.lit 1), .assign 16 (.lit 2), .assign 17 (.lit 3)
  , .assign 18 (.lit 15), .assign 28 (.lit 0), .assign 29 (.lit 14)
  , .assign 30 (.lit 0), .assign 31 (.binOp .mul (.lit 4) (.reg 0))
  , .assign 32 (.binOp .add (.binOp .mul (.lit 4) (.reg 0)) (.lit 1)) ]

private def triFinalMem (G : TriangleInst) (st4 : RAMState) (curF : ℕ) : RAMState :=
  ((((((((((((st4.setMem 1 (2 * (4 * G.n + 2)) curF).setMem 0 0 (4 * G.n + 2)).setMem
    0 1 2).setMem 0 2 curF).setMem 3 0 3).setMem 3 1 1).setMem 3 2 3).setMem
    3 3 1).setMem 3 4 3).setMem 3 5 1).setMem 3 6 3).setMem 3 7 1).setMem 3 8 1

private def triFinalState (G : TriangleInst) (st4 : RAMState) (curF : ℕ) : RAMState :=
  ((((((((((((((triFinalMem G st4 curF).setReg 10 3).setReg 11
    (2 * (4 * G.n + 2) + 1)).setReg 12 curF).setReg 13 9).setReg 14 0).setReg 15 1).setReg
    16 2).setReg 17 3).setReg 18 15).setReg 28 0).setReg 29 14).setReg 30 0).setReg
    31 (4 * G.n)).setReg 32 (4 * G.n + 1)

private theorem triBasePrep_layer_spec (G : TriangleInst) (l : ℕ) (hl : l < 3) (s : RAMState)
    (hs : triBlksOk G (l * G.n) s) :
    let r := triBodyL.exec (encodeTriangle G) (s.setReg 3 l)
    triBlksOk G ((l + 1) * G.n) r.1 ∧
    r.2.1 ≤ 12 * G.n * G.n + 10 * G.n + 5 ∧
    r.2.2 ≤ 3 * G.n * G.n + 8 * G.n + 20 := by
  set inp := encodeTriangle G
  set N := 4 * G.n + 2
  set sL := (s.setReg 3 l).setReg 8 ((l + 1) * G.n)
  have hseq : ∀ p q s', (RAMProg.seq p q).exec inp s' =
      let r1 := p.exec inp s'; let r2 := q.exec inp r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
  have hInvI := RAMProg.execFor_inv 4 (triBodyI.exec inp) G.n
    (fun k s' ↦ triBlksOk G (l * G.n + k) s' ∧ s'.regs 3 = l ∧ s'.regs 8 = (l + 1) * G.n)
    (fun _ ↦ 12 * G.n + 9) (3 * G.n * G.n + 8 * G.n + 20)
    (fun i hi s' ⟨hB', h3', h8'⟩ ↦ by
      rcases hB' with ⟨hs0, hs1, hs2, hsr30, hsmo, h0z, hblks, hm1le, hm1z, hm2le, hm2z⟩
      set u := l * G.n + i
      set cur0 := s'.regs 2
      have hu_lt3n : u < 3 * G.n := by
        have : (l + 1) * G.n ≤ 3 * G.n := Nat.mul_le_mul_right G.n (by omega)
        have : (l + 1) * G.n = l * G.n + G.n := by ring
        omega
      have hcur0_le : cur0 ≤ 3 * G.n * G.n := by
        have : u * G.n ≤ 3 * G.n * G.n := Nat.mul_le_mul_right G.n (by omega)
        omega
      set s1 := (((s'.setReg 4 i).setReg 7 u).setMem 1 (2 * u) cur0).setMem 1 (2 * u + 1) cur0
      have hJ := triBasePrep_innerJ_spec G l hl ⟨i, hi⟩ s1 cur0
        (by simp [s1, hs0]) (by simp [s1, hs1])
        (by simp only [s1, RAMState.setMem_regs,
          RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 7),
          RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 4), cur0])
        (by simp [s1, h3']) (by simp [s1]) (by simp [s1, h8'])
        hcur0_le
        (fun r' hr' ↦ by
          simp [s1, show r' ≠ 7 by omega, show r' ≠ 4 by omega, hsr30 r' hr'])
        (fun b hb1 hb2 a ↦ by simp [s1, RAMState.setMem_eq, hb1, hsmo b hb1 hb2 a])
      dsimp only at hJ
      rcases hrJ : RAMProg.execFor 5 (triBodyJ.exec (encodeTriangle G)) G.n 0 s1 with
        ⟨s2, sJ, mJ⟩
      rw [hrJ] at hJ; dsimp only at hJ
      rcases hJ with ⟨h2_0, h2_1, h2_2, h2_3, _, h2_8, h2_r30, h2_m1, h2_m2p, h2_m2k,
        h2_m2hi, h2_mo, hsJ, hmJ⟩
      have hadj_u : triAdjList G u =
          ((List.finRange G.n).filter (fun j ↦ G.adj ⟨i, hi⟩ j)).map
            (fun j ↦ (l + 1) * G.n + j.val) := by
        dsimp only [triAdjList]
        have hu_eq : u = l * G.n + i := rfl
        interval_cases l
        · simp only [show u < G.n by omega, ↓reduceDIte]
          apply congrArg₂ List.map (funext fun j ↦ by omega)
          apply List.filter_congr; intro j _
          simp only [Nat.zero_mul, Nat.zero_add] at hu_eq
          have : (⟨u, by omega⟩ : Fin G.n) = ⟨i, hi⟩ := Fin.ext (by omega)
          rw [this]
        · simp only [show ¬ u < G.n by omega, show u < 2 * G.n by omega, ↓reduceDIte]
          apply congrArg₂ List.map (funext fun j ↦ by omega)
          apply List.filter_congr; intro j _
          simp only [Nat.one_mul] at hu_eq
          have : (⟨u - G.n, by omega⟩ : Fin G.n) = ⟨i, hi⟩ := Fin.ext (by dsimp only; omega)
          rw [this]
        · simp only [show ¬ u < G.n by omega, show ¬ u < 2 * G.n by omega,
            show u < 3 * G.n by omega, ↓reduceDIte]
          apply congrArg₂ List.map (funext fun j ↦ by omega)
          apply List.filter_congr; intro j _
          have : (⟨u - 2 * G.n, by omega⟩ : Fin G.n) = ⟨i, hi⟩ := Fin.ext (by dsimp only; omega)
          rw [this]
      have hlen_le : (triAdjList G u).length ≤ G.n := by
        rw [hadj_u, List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
      have hm1_eq : ∀ a, s2.mem 1 a =
          if a = 2 * u + 1 then cur0 else if a = 2 * u then cur0 else s'.mem 1 a := fun a ↦ by
        rw [h2_m1 a]; simp [s1, RAMState.setMem_eq]
      have hpeelI : ∃ mI, triBodyI.exec inp (s'.setReg 4 i) = (s2, 9 + sJ, mI) ∧
          mI ≤ 3 * G.n * G.n + 8 * G.n + 20 := by
        change ∃ mI, (RAMProg.seq
          (.assign 7 (.binOp .add (.binOp .mul (.reg 3) (.reg 0)) (.reg 4)))
          (RAMProg.seq (.store (.lit 1) (.binOp .mul (.lit 2) (.reg 7)) (.reg 2))
          (RAMProg.seq (.store (.lit 1) (.binOp .add (.binOp .mul (.lit 2) (.reg 7)) (.lit 1))
            (.reg 2))
            (.forRange 5 (.reg 0) triBodyJ)))).exec inp (s'.setReg 4 i) = (s2, 9 + sJ, mI) ∧ _
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 4),
          RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 4),
          RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 7),
          RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 4),
          RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 7), h3', hs0]
        rw [show (((s'.setReg 4 i).setReg 7 (l * G.n + i)).setMem 1 (2 * (l * G.n + i))
          (s'.regs 2)).setMem 1 (2 * (l * G.n + i) + 1) (s'.regs 2) = s1 from rfl, hrJ]
        dsimp only
        refine ⟨_, Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl), ?_⟩
        have hln : l * G.n ≤ 2 * G.n := Nat.mul_le_mul_right G.n (by omega)
        have h2u : 2 * u + 1 ≤ 6 * G.n + 1 := by omega
        have hu_eq : u = l * G.n + i := rfl
        have hcur_eq : cur0 = s'.regs 2 := rfl
        repeat' first | apply max_le | omega
      rcases hpeelI with ⟨mI, hpeelI, hmI_le⟩
      rw [hpeelI]; dsimp only
      have hInv_next : triBlksOk G (l * G.n + (i + 1)) s2 ∧ s2.regs 3 = l ∧
          s2.regs 8 = (l + 1) * G.n := by
        refine ⟨⟨h2_0, h2_1, ?_, h2_r30, h2_mo, ?_, ?_, ?_, ?_, ?_, ?_⟩, h2_3, h2_8⟩
        · rw [h2_2, ← hadj_u]
          have : (l * G.n + (i + 1)) * G.n = (l * G.n + i) * G.n + G.n := by ring
          have hu_eq : u = l * G.n + i := rfl
          have hcur_eq : cur0 = s'.regs 2 := rfl
          rw [hu_eq] at hs2
          omega
        · intro _
          by_cases hu0 : u = 0
          · rw [hm1_eq 0, hu0]; simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
            have : cur0 ≤ (l * G.n + i) * G.n := hs2
            rw [show l * G.n + i = 0 from hu0] at this; omega
          · rw [hm1_eq 0]; simp only [show (0 : ℕ) ≠ 2 * u + 1 by omega,
              show (0 : ℕ) ≠ 2 * u by omega, ↓reduceIte]; exact h0z (by omega)
        · intro v hv
          by_cases hvu : v < u
          · have hv1 : v + 1 < l * G.n + (i + 1) := by omega
            have hbv := hblks v hvu
            have h1v : s2.mem 1 (2 * v + 1) = s'.mem 1 (2 * v + 1) := by
              rw [hm1_eq]; simp only [show 2 * v + 1 ≠ 2 * u + 1 by omega,
                show 2 * v + 1 ≠ 2 * u by omega, ↓reduceIte]
            have h0v : s2.mem 1 (2 * v) = s'.mem 1 (2 * v) := by
              rw [hm1_eq]; simp only [show 2 * v ≠ 2 * u + 1 by omega,
                show 2 * v ≠ 2 * u by omega, ↓reduceIte]
            have hnext : s2.mem 1 (2 * (v + 1)) =
                if v + 1 < u then s'.mem 1 (2 * (v + 1)) else cur0 := by
              by_cases hlt' : v + 1 < u
              · rw [hm1_eq]; simp only [hlt', show 2 * (v + 1) ≠ 2 * u + 1 by omega,
                  show 2 * (v + 1) ≠ 2 * u by omega, ↓reduceIte]
              · rw [hm1_eq]; simp only [hlt',
                  show 2 * (v + 1) = 2 * u by omega, ↓reduceIte, ite_self]
            refine ⟨by rw [h1v, h0v]; exact hbv.1, ?_, fun p hp ↦ ?_⟩
            · simp only [hv1, ↓reduceIte, hnext, h1v]; exact hbv.2.1
            · have hlt_cur : s'.mem 1 (2 * v + 1) + p < cur0 := by
                have hle2 : s'.mem 1 (2 * v + 1) + (triAdjList G v).length ≤ cur0 := by
                  rw [← hbv.2.1]
                  split_ifs with hlt'
                  · exact hm1le (2 * (v + 1)) (by omega)
                  · exact le_rfl
                omega
              rw [h1v, h2_m2p _ hlt_cur]; exact hbv.2.2 p hp
          · have hveq : v = u := by omega
            subst hveq
            refine ⟨by simp only [hm1_eq, ↓reduceIte, show 2 * u ≠ 2 * u + 1 by omega], ?_,
              fun p hp ↦ ?_⟩
            · simp only [show ¬ u + 1 < l * G.n + (i + 1) by omega, ↓reduceIte, hm1_eq, h2_2,
                ← hadj_u]
            · simp only [hm1_eq, ↓reduceIte]
              have hp' : p < (((List.finRange G.n).filter (fun j ↦ G.adj ⟨i, hi⟩ j)).map
                  (fun j ↦ (l + 1) * G.n + j.val)).length := by rwa [← hadj_u]
              simpa only [← hadj_u] using h2_m2k p hp'
        · intro a ha
          rw [hm1_eq a]; split_ifs
          · rw [h2_2]; omega
          · rw [h2_2]; omega
          · have := hm1le a (by omega); rw [h2_2]; omega
        · intro a ha
          rw [hm1_eq a]
          simp only [show a ≠ 2 * u + 1 by omega, show a ≠ 2 * u by omega, ↓reduceIte]
          exact hm1z a (by omega)
        · intro a
          by_cases ha1 : a < cur0
          · rw [h2_m2p a ha1]; exact hm2le a
          · by_cases ha2 : a < cur0 + (triAdjList G u).length
            · have hsub : a = cur0 + (a - cur0) := by omega
              have hp' : a - cur0 < (((List.finRange G.n).filter (fun j ↦ G.adj ⟨i, hi⟩ j)).map
                  (fun j ↦ (l + 1) * G.n + j.val)).length := by rw [← hadj_u]; omega
              rw [hsub, h2_m2k (a - cur0) hp']
              have hmem : (((List.finRange G.n).filter (fun j ↦ G.adj ⟨i, hi⟩ j)).map
                  (fun j ↦ (l + 1) * G.n + j.val))[a - cur0] ∈
                  ((List.finRange G.n).filter (fun j ↦ G.adj ⟨i, hi⟩ j)).map
                    (fun j ↦ (l + 1) * G.n + j.val) := List.getElem_mem hp'
              simp only [List.mem_map] at hmem
              rcases hmem with ⟨j, _, hjeq⟩
              have : (l + 1) * G.n ≤ 3 * G.n := Nat.mul_le_mul_right G.n (by omega)
              omega
            · have hge : a ≥ cur0 + (((List.finRange G.n).filter (fun j ↦ G.adj ⟨i, hi⟩ j)).map
                  (fun j ↦ (l + 1) * G.n + j.val)).length := by rw [← hadj_u]; omega
              rw [h2_m2hi a hge]
              simp only [s1, RAMState.setMem_eq, show ¬ (2 : ℕ) = 1 by decide, false_and,
                ↓reduceIte]
              exact hm2le a
        · intro a ha
          rw [h2_2] at ha
          rw [h2_m2hi a ha]
          simp only [s1, RAMState.setMem_eq, show ¬ (2 : ℕ) = 1 by decide, false_and, ↓reduceIte]
          exact hm2z a (by omega)
      exact ⟨hInv_next, by omega, hmI_le⟩)
    sL ⟨by
        rw [Nat.add_zero]
        rcases hs with ⟨a0, a1, a2, ar30, amo, a0z, ablks, am1le, am1z, am2le, am2z⟩
        exact ⟨by simp [sL, a0], by simp [sL, a1], by simp [sL, a2],
          fun r' hr' ↦ by simp [sL, show r' ≠ 8 by omega, show r' ≠ 3 by omega, ar30 r' hr'],
          amo, a0z, ablks, am1le, am1z, am2le, am2z⟩,
      by simp [sL], by simp [sL]⟩
  dsimp only [triBodyL, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
  rw [hseq]; dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  simp only [RAMState.setReg_regs_self,
    RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 3), hs.1]
  simp only [RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 8),
    RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 3), hs.1]
  rw [show (s.setReg 3 l).setReg 8 ((l + 1) * G.n) = sL from rfl]
  rcases hrI : RAMProg.execFor 4 (triBodyI.exec inp) G.n 0 sL with ⟨sI, sIc, mIc⟩
  rw [hrI] at hInvI; dsimp only at hInvI
  have hsIc := hInvI.2.1
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsIc
  have hl1_le : (l + 1) * G.n ≤ 3 * G.n := Nat.mul_le_mul_right G.n (by omega)
  refine ⟨by rw [show (l + 1) * G.n = l * G.n + G.n by ring]; exact hInvI.1.1, by nlinarith, ?_⟩
  have hmI_le : mIc ≤ 3 * G.n * G.n + 8 * G.n + 20 :=
    hInvI.2.2.trans (max_le (by omega) le_rfl)
  exact max_le (by omega) (max_le (by omega) hmI_le)

private theorem triBasePrep_tail_spec (G : TriangleInst) (st3 : RAMState)
    (hst3 : triBlksOk G (3 * G.n) st3) :
    let r := RAMProg.execFor 4 (triBodyTail.exec (encodeTriangle G)) (G.n + 2) 0 st3
    triBlksOk G (4 * G.n + 2) r.1 ∧ r.1.regs 2 = st3.regs 2 ∧
    r.2.1 ≤ 10 * G.n + 20 ∧ r.2.2 ≤ 3 * G.n * G.n + 8 * G.n + 20 := by
  set inp := encodeTriangle G
  have hTail := RAMProg.execFor_inv 4 (triBodyTail.exec inp) (G.n + 2)
    (fun k s ↦ triBlksOk G (3 * G.n + k) s ∧ s.regs 2 = st3.regs 2)
    (fun _ ↦ 9) (3 * G.n * G.n + 8 * G.n + 20)
    (fun k hk s ⟨hB, h2eq⟩ ↦ by
      rcases hB with ⟨hs0, hs1, hs2, hsr30, hsmo, h0z, hblks, hm1le, hm1z, hm2le, hm2z⟩
      set u := 3 * G.n + k
      set cur := st3.regs 2
      have hcur_le : cur ≤ 3 * G.n * G.n := by simpa [cur] using hst3.2.2.1
      have hadj_nil : triAdjList G u = [] := by
        dsimp only [triAdjList]
        simp only [show ¬ u < G.n by omega, show ¬ u < 2 * G.n by omega,
          show ¬ u < 3 * G.n by omega, ↓reduceDIte]
      dsimp [-ne_eq, triBodyTail, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 4),
        RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 7),
        RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 4), hs0, h2eq]
      set s' := (((s.setReg 4 k).setReg 7 u).setMem 1 (2 * u) cur).setMem 1 (2 * u + 1) cur
      have hm1_eq : ∀ a, s'.mem 1 a =
          if a = 2 * u + 1 then cur else if a = 2 * u then cur else s.mem 1 a := fun a ↦ by
        simp [s', RAMState.setMem_eq]
      have hs'2 : s'.regs 2 = cur := by simp [s', h2eq, cur]
      refine ⟨⟨⟨by simp [s', hs0], by simp [s', hs1], ?_,
        fun r' hr' ↦ by simp [s', show r' ≠ 7 by omega, show r' ≠ 4 by omega, hsr30 r' hr'],
        fun b hb1 hb2 a ↦ by simp [s', RAMState.setMem_eq, hb1, hsmo b hb1 hb2 a],
        ?_, ?_, ?_, ?_, fun a ↦ by simp [s', RAMState.setMem_eq, hm2le a],
        fun a ha ↦ by
          rw [hs'2] at ha
          have hm2 : s'.mem 2 a = s.mem 2 a := by simp [s', RAMState.setMem_eq]
          rw [hm2]; exact hm2z a (by rw [h2eq]; exact ha)⟩, trivial⟩,
        by omega, ?_⟩
      · have : (3 * G.n + (k + 1)) * G.n = (3 * G.n + k) * G.n + G.n := by ring
        have hu_eq : u = 3 * G.n + k := rfl
        rw [hu_eq] at hs2
        rw [hs'2]; omega
      · intro _
        by_cases hu0 : u = 0
        · rw [hm1_eq 0, hu0]; simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
          have : cur ≤ 0 := by
            have : G.n = 0 := by omega
            rw [this] at hcur_le; omega
          omega
        · rw [hm1_eq 0]; simp only [show (0 : ℕ) ≠ 2 * u + 1 by omega,
            show (0 : ℕ) ≠ 2 * u by omega, ↓reduceIte]; exact h0z (by omega)
      · intro v hv
        by_cases hvu : v < u
        · have hv1 : v + 1 < 3 * G.n + (k + 1) := by omega
          have hbv := hblks v hvu
          have h1v : s'.mem 1 (2 * v + 1) = s.mem 1 (2 * v + 1) := by
            rw [hm1_eq]; simp only [show 2 * v + 1 ≠ 2 * u + 1 by omega,
              show 2 * v + 1 ≠ 2 * u by omega, ↓reduceIte]
          have h0v : s'.mem 1 (2 * v) = s.mem 1 (2 * v) := by
            rw [hm1_eq]; simp only [show 2 * v ≠ 2 * u + 1 by omega,
              show 2 * v ≠ 2 * u by omega, ↓reduceIte]
          have hnext : s'.mem 1 (2 * (v + 1)) =
              if v + 1 < u then s.mem 1 (2 * (v + 1)) else cur := by
            by_cases hlt' : v + 1 < u
            · simp only [hlt', ↓reduceIte, hm1_eq, show 2 * (v + 1) ≠ 2 * u + 1 by omega,
                show 2 * (v + 1) ≠ 2 * u by omega]
            · simp only [hlt', ↓reduceIte]
              rw [hm1_eq, show 2 * (v + 1) = 2 * u by omega]
              simp only [show 2 * u ≠ 2 * u + 1 by omega, ↓reduceIte]
          refine ⟨by rw [h1v, h0v]; exact hbv.1, ?_, fun p hp ↦ ?_⟩
          · simp only [hv1, ↓reduceIte, hnext, h1v]
            simpa only [h2eq] using hbv.2.1
          · rw [h1v]
            have hm2 : s'.mem 2 (s.mem 1 (2 * v + 1) + p) = s.mem 2 (s.mem 1 (2 * v + 1) + p) := by
              simp [s', RAMState.setMem_eq]
            rw [hm2]; exact hbv.2.2 p hp
        · have hveq : v = u := by omega
          subst hveq
          refine ⟨by simp only [hm1_eq, ↓reduceIte, show 2 * u ≠ 2 * u + 1 by omega], ?_,
            fun p hp ↦ by rw [hadj_nil] at hp; simp at hp⟩
          simp only [show ¬ u + 1 < 3 * G.n + (k + 1) by omega, ↓reduceIte, hm1_eq, hadj_nil,
            List.length_nil, Nat.add_zero, hs'2]
      · intro a ha
        rw [hs'2, hm1_eq a]; split_ifs
        · exact le_rfl
        · exact le_rfl
        · have := hm1le a (by omega); omega
      · intro a ha
        rw [hm1_eq a]
        simp only [show a ≠ 2 * u + 1 by omega, show a ≠ 2 * u by omega, ↓reduceIte]
        exact hm1z a (by omega)
      · have h2u : 2 * u + 1 ≤ 8 * G.n + 3 := by omega
        repeat' first | apply max_le | omega)
    st3 ⟨hst3, rfl⟩
  have h4N : 3 * G.n + (G.n + 2) = 4 * G.n + 2 := by omega
  rw [h4N] at hTail
  rcases hrTail : RAMProg.execFor 4 (triBodyTail.exec inp) (G.n + 2) 0 st3 with ⟨st4, sT, mT⟩
  rw [hrTail] at hTail; dsimp only at hTail
  refine ⟨hTail.1.1, hTail.1.2, ?_, hTail.2.2.trans (max_le (by omega) le_rfl)⟩
  have hsT := hTail.2.1
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsT
  nlinarith

private theorem triBasePrep_csr_spec (G : TriangleInst) (st4 : RAMState) (curF : ℕ)
    (h4B : triBlksOk G (4 * G.n + 2) st4) (h4_2 : st4.regs 2 = curF) :
    let D := triBaseDB G
    let N := 4 * G.n + 2
    let E := D.toGraphDB.edges.card
    let stF := triFinalState G st4 curF
    (∀ i ≤ 2 * N, stF.mem 1 i = (encodeAdjGraph D.toAdjSigmaGraph).read 1 i) ∧
    (∀ p < E, stF.mem 2 p = (encodeAdjGraph D.toAdjSigmaGraph).read 2 p) ∧
    curF = E := by
  set D := triBaseDB G
  set N := 4 * G.n + 2
  set E := D.toGraphDB.edges.card
  set stF := triFinalState G st4 curF
  have hspecD := encodeAdjGraph_spec D.toAdjSigmaGraph
  have hK : Fintype.card (Fin 1) + 1 = 2 := by decide
  rcases h4B with ⟨_, _, _, _, _, h4_0z, h4_blks, _⟩
  have h1eq : ∀ i, stF.mem 1 i = if i = 2 * N then curF else st4.mem 1 i := fun i ↦ by
    simp [stF, triFinalState, triFinalMem, RAMState.setMem_eq, N]
  have h2eq : ∀ p, stF.mem 2 p = st4.mem 2 p := fun p ↦ by
    simp [stF, triFinalState, triFinalMem, RAMState.setMem_eq]
  have h0' : stF.mem 1 0 = 0 := by
    rw [h1eq 0]; simp only [show (0 : ℕ) ≠ 2 * N by omega, ↓reduceIte]; exact h4_0z (by omega)
  have hstep' : ∀ (u : Fin D.numVerts) (c : Fin (Fintype.card (Fin 1) + 1)),
      let lst := (D.adj u (optionCode.symm c)).map Fin.val
      stF.mem 1 (u.val * (Fintype.card (Fin 1) + 1) + c.val + 1) =
        stF.mem 1 (u.val * (Fintype.card (Fin 1) + 1) + c.val) + lst.length ∧
      ∀ p (hp : p < lst.length),
        stF.mem 2 (stF.mem 1 (u.val * (Fintype.card (Fin 1) + 1) + c.val) + p) = lst[p] := by
    intro u c
    have hu_lt : u.val < N := u.isLt
    have hbu := h4_blks u.val hu_lt
    have hc_lt : c.val < 2 := by rw [← hK]; exact c.isLt
    rcases c with ⟨cval, hcv⟩
    interval_cases cval
    · have hoc : optionCode.symm (⟨0, hcv⟩ : Fin (Fintype.card (Fin 1) + 1)) = none :=
        optionCode_symm_fin1_0
      rw [hoc, D.adj_none_empty u, List.map_nil]
      simp only [hK, List.length_nil, Nat.add_zero, h1eq,
        show u.val * 2 + 1 ≠ 2 * N by omega, show u.val * 2 ≠ 2 * N by omega, ↓reduceIte]
      refine ⟨by rw [show u.val * 2 + 1 = 2 * u.val + 1 by omega,
          show u.val * 2 = 2 * u.val by omega]; exact hbu.1, fun _ hp ↦ by omega⟩
    · have hoc : optionCode.symm (⟨1, hcv⟩ : Fin (Fintype.card (Fin 1) + 1)) = some (0 : Fin 1) :=
        optionCode_symm_fin1_1
      have hlst_eq : (D.adj u (some (0 : Fin 1))).map Fin.val = triAdjList G u.val := by
        dsimp only [D, triBaseDB, triAdjList]
        split_ifs <;> simp [List.map_map, Function.comp_def]
      rw [hoc, hlst_eq]
      simp only [hK]
      have hidx1 : u.val * 2 + 1 = 2 * u.val + 1 := by omega
      have hidx2 : u.val * 2 + 1 + 1 = 2 * (u.val + 1) := by omega
      rw [hidx2, hidx1, h1eq (2 * (u.val + 1)), h1eq (2 * u.val + 1)]
      simp only [show 2 * u.val + 1 ≠ 2 * N by omega, ↓reduceIte]
      refine ⟨?_, fun p hp ↦ by rw [h2eq]; exact hbu.2.2 p hp⟩
      by_cases hu1 : u.val + 1 < N
      · simp only [show 2 * (u.val + 1) ≠ 2 * N by omega, ↓reduceIte]
        have h := hbu.2.1; simp only [hu1, ↓reduceIte] at h; exact h
      · simp only [show 2 * (u.val + 1) = 2 * N by omega, ↓reduceIte]
        have h := hbu.2.1; simp only [hu1, ↓reduceIte, h4_2] at h; exact h
  have hres := csrLists_eq_of_blocks D.toAdjSigmaGraph (stF.mem 1) (stF.mem 2) h0' hstep'
  have hcur_eq : curF = E := by
    have h1 := hres.1 (D.numVerts * (Fintype.card (Fin 1) + 1)) le_rfl
    have h2 := hspecD.2.2.2.2.2.2.2.1
    rw [show D.numVerts * (Fintype.card (Fin 1) + 1) = 2 * N by
      change N * (Fintype.card (Fin 1) + 1) = 2 * N; rw [hK]; omega] at h1 h2
    rw [h1eq (2 * N)] at h1; simp only [↓reduceIte] at h1
    exact h1.trans h2
  refine ⟨fun i hi ↦ hres.1 i (by change i ≤ N * (Fintype.card (Fin 1) + 1); rw [hK]; omega),
    hres.2, hcur_eq⟩

private theorem triBasePrep_peel_spec (G : TriangleInst) (st0 st3 st4 : RAMState)
    (sL3 mL3 sT mT : ℕ)
    (hst0 : st0 = ((RAMState.init.setReg 0 G.n).setReg 1 (4 * G.n + 2)).setReg 2 0)
    (hrL3 : RAMProg.execFor 3 (triBodyL.exec (encodeTriangle G)) 3 0 st0 = (st3, sL3, mL3))
    (h3_0 : st3.regs 0 = G.n) (h3_2 : st3.regs 2 ≤ 3 * G.n * G.n)
    (h4_0 : st4.regs 0 = G.n) (h4_1 : st4.regs 1 = 4 * G.n + 2)
    (h4_2 : st4.regs 2 = st3.regs 2)
    (hrTail : RAMProg.execFor 4 (triBodyTail.exec (encodeTriangle G)) (G.n + 2) 0 st3 =
      (st4, sT, mT))
    (hsL3 : sL3 ≤ 36 * G.n * G.n + 30 * G.n + 18) (hmL3 : mL3 ≤ 3 * G.n * G.n + 8 * G.n + 20)
    (hsT : sT ≤ 10 * G.n + 20) (hmT : mT ≤ 3 * G.n * G.n + 8 * G.n + 20) :
    ∃ s m, triBasePrep.exec (encodeTriangle G) .init = (triFinalState G st4 (st3.regs 2), s, m) ∧
      s ≤ 45 * G.n * G.n + 40 * G.n + 90 ∧ m ≤ 3 * G.n * G.n + 8 * G.n + 20 := by
  set inp := encodeTriangle G
  have hTailExec : ∃ sTail mTail, triTailProg.exec inp st4 =
      (triFinalState G st4 (st3.regs 2), sTail, mTail) ∧
      sTail ≤ 40 ∧ mTail ≤ 3 * G.n * G.n + 8 * G.n + 20 := by
    dsimp [-ne_eq, triTailProg, triFinalState, triFinalMem, RAMProg.exec_ite,
      RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 10),
      RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 11),
      RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 10),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 31),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 30),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 29),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 28),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 18),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 17),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 16),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 15),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 14),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 13),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 12),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 11),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 10),
      h4_0, h4_1, h4_2]
    refine ⟨_, _, rfl, by omega, ?_⟩
    repeat' first | apply max_le | omega
  rcases hTailExec with ⟨sTail, mTail, hTailEq, hsTail_le, hmTail_le⟩
  change ∃ s m, (RAMProg.seq (.readIn 0 0 (.lit 0))
    (RAMProg.seq (.assign 1 (.binOp .add (.binOp .mul (.lit 4) (.reg 0)) (.lit 2)))
    (RAMProg.seq (.assign 2 (.lit 0))
    (RAMProg.seq (.forRange 3 (.lit 3) triBodyL)
    (RAMProg.seq (.forRange 4 (.binOp .add (.reg 0) (.lit 2)) triBodyTail)
      triTailProg))))).exec inp .init = (triFinalState G st4 (st3.regs 2), s, m) ∧ _
  dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  rw [encodeTriangle_read_0 G]
  simp only [RAMState.setReg_regs_self]
  rw [← hst0, hrL3]; dsimp only
  rw [h3_0, hrTail]; dsimp only
  rw [hTailEq]; dsimp only
  refine ⟨_, _, rfl, by nlinarith, ?_⟩
  repeat' first | apply max_le | exact hmL3 | exact hmT | exact hmTail_le | omega

theorem triBasePrep_spec (G : TriangleInst) :
    let inp := encodeTriangle G
    let inpDB := encodeDBQuery (triBaseDB G, qFiveA)
    let r := triBasePrep.exec inp .init
    DynHostInv inpDB .init r.1 ∧
    r.1.regs 0 = G.n ∧ r.1.regs 30 = 0 ∧
    r.1.regs 31 = 4 * G.n ∧ r.1.regs 32 = 4 * G.n + 1 ∧
    (∀ b ≥ 4, ∀ a, r.1.mem b a = 0) ∧
    (∀ b a, r.1.mem b a ≤ 3 * G.n * G.n + 4 * G.n + 4) ∧
    r.2.1 ≤ 45 * G.n * G.n + 40 * G.n + 90 ∧
    r.2.2 ≤ 3 * G.n * G.n + 8 * G.n + 20 := by
  set D := triBaseDB G
  set inpDB := encodeDBQuery (D, qFiveA)
  set N := 4 * G.n + 2
  set E := D.toGraphDB.edges.card
  have hspecD := encodeAdjGraph_spec D.toAdjSigmaGraph
  have hK : Fintype.card (Fin 1) + 1 = 2 := by decide
  set st0 := ((RAMState.init.setReg 0 G.n).setReg 1 N).setReg 2 0
  have hst0_blk : triBlksOk G 0 st0 :=
    ⟨by simp [st0], by simp [st0, N], by simp [st0],
     fun r' hr' ↦ by simp [st0, show r' ≠ 2 by omega, show r' ≠ 1 by omega, show r' ≠ 0 by omega],
     fun _ _ _ _ ↦ rfl, fun h ↦ by omega, fun _ hu ↦ by omega, fun _ ha ↦ by omega,
     fun _ _ ↦ rfl, fun _ ↦ Nat.zero_le _, fun _ _ ↦ rfl⟩
  have hL3 := RAMProg.execFor_inv 3 (triBodyL.exec (encodeTriangle G)) 3
    (fun k s ↦ triBlksOk G (k * G.n) s)
    (fun _ ↦ 12 * G.n * G.n + 10 * G.n + 5) (3 * G.n * G.n + 8 * G.n + 20)
    (fun l hl s hs ↦ triBasePrep_layer_spec G l hl s hs) st0 (by simpa using hst0_blk)
  rcases hrL3 : RAMProg.execFor 3 (triBodyL.exec (encodeTriangle G)) 3 0 st0 with ⟨st3, sL3, mL3⟩
  rw [hrL3] at hL3; dsimp only at hL3
  have hsL3_le : sL3 ≤ 36 * G.n * G.n + 30 * G.n + 18 := by
    have h := hL3.2.1; simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h; nlinarith
  have hmL3_le : mL3 ≤ 3 * G.n * G.n + 8 * G.n + 20 := hL3.2.2.trans (max_le (by omega) le_rfl)
  have hTail := triBasePrep_tail_spec G st3 hL3.1
  rcases hrTail : RAMProg.execFor 4 (triBodyTail.exec (encodeTriangle G)) (G.n + 2) 0 st3 with
    ⟨st4, sT, mT⟩
  rw [hrTail] at hTail; dsimp only at hTail
  rcases hTail with ⟨h4B, h4_2, hsT_le, hmT_le⟩
  set curF := st3.regs 2
  have hcurF_le : curF ≤ 3 * G.n * G.n := hL3.1.2.2.1
  have hCSR := triBasePrep_csr_spec G st4 curF h4B h4_2
  rcases triBasePrep_peel_spec G st0 st3 st4 sL3 mL3 sT mT rfl hrL3 hL3.1.1 hcurF_le h4B.1
      h4B.2.1 h4_2 hrTail hsL3_le hmL3_le hsT_le hmT_le with ⟨sF, mF, hpeel_eq, hsF_le, hmF_le⟩
  dsimp only; rw [hpeel_eq]; dsimp only
  set stF := triFinalState G st4 curF
  rcases h4B with ⟨h4_0, _, _, h4_r30, h4_mo, _, _, h4_m1le, h4_m1z, h4_m2le, h4_m2z⟩
  have hbl0 : inpDB.bankLen 0 = 3 := by simp [inpDB, encodeDBQuery_eq, encodeAdjGraph_eq]
  have hbl1 : inpDB.bankLen 1 = 2 * N + 1 := by
    have h1 := hspecD.2.1
    have h1' : inpDB.bankLen 1 = N * 2 + 1 := by
      simpa [inpDB, RAMInput.bankLen_eq, encodeDBQuery_eq, encodeAdjGraph_eq, hK, D, triBaseDB,
        N] using h1
    omega
  have hbl2 : inpDB.bankLen 2 = E := by
    have h2 : (encodeAdjGraph D.toAdjSigmaGraph).bankLen 2 = E := hspecD.2.2.1
    simpa [inpDB, RAMInput.bankLen_eq, encodeDBQuery_eq, encodeAdjGraph_eq] using h2
  have hbl3 : inpDB.bankLen 3 = 9 := by simp [inpDB, encodeDBQuery_eq, qFiveA_toPrefixTokens]
  have hbl4 : ∀ b ≥ 4, inpDB.bankLen b = 0 := fun b hb ↦ by
    simp [inpDB, RAMInput.bankLen_eq, encodeDBQuery_eq, show ¬ b < 4 by omega]
  have hlt3 : ∀ b < 3, ∀ a, inpDB.read b a = (encodeAdjGraph D.toAdjSigmaGraph).read b a :=
    fun b hb a ↦ by
      dsimp only [RAMInput.read_eq]
      simp [inpDB, encodeDBQuery_eq, encodeAdjGraph_eq, hb, show b < 4 by omega]
  have hl0 : (encodeAdjGraph D.toAdjSigmaGraph).len 0 = 3 := by simp [encodeAdjGraph_eq]
  have hl1 : (encodeAdjGraph D.toAdjSigmaGraph).len 1 = 2 * N + 1 := by
    have h1 := hspecD.2.1
    change (encodeAdjGraph D.toAdjSigmaGraph).len 1 =
      (4 * G.n + 2) * (Fintype.card (Fin 1) + 1) + 1 at h1
    rw [hK] at h1; dsimp only [N]; omega
  have hl2 : (encodeAdjGraph D.toAdjSigmaGraph).len 2 = E := by
    have h2 : (encodeAdjGraph D.toAdjSigmaGraph).bankLen 2 = E := hspecD.2.2.1
    rw [RAMInput.bankLen_eq, encodeAdjGraph_eq] at h2
    simp only [show (2 : ℕ) < 3 by decide, ↓reduceIte] at h2
    exact h2
  have hInv : DynHostInv inpDB .init stF := by
    refine ⟨by simp [stF, triFinalState], fun b ↦ ?_, fun b hb ↦ ?_,
      by simp [stF, triFinalState], fun b a ↦ ?_,
      fun r ↦ by
        simp [stF, triFinalState, triFinalMem, RAMState.init_eq,
          show 40 + r ≠ 32 by omega, show 40 + r ≠ 31 by omega, show 40 + r ≠ 30 by omega,
          show 40 + r ≠ 29 by omega, show 40 + r ≠ 28 by omega, show 40 + r ≠ 18 by omega,
          show 40 + r ≠ 17 by omega, show 40 + r ≠ 16 by omega, show 40 + r ≠ 15 by omega,
          show 40 + r ≠ 14 by omega, show 40 + r ≠ 13 by omega, show 40 + r ≠ 12 by omega,
          show 40 + r ≠ 11 by omega, show 40 + r ≠ 10 by omega, h4_r30 (40 + r) (by omega)],
      fun b a ↦ by
        have hge : 15 * 15 ≤ Nat.pair 15 b := nat_pair_ge_sq_left 15 b
        simp [stF, triFinalState, triFinalMem, RAMState.setMem_eq, show Nat.pair 15 b ≠ 3 by omega,
          show Nat.pair 15 b ≠ 0 by omega, show Nat.pair 15 b ≠ 1 by omega,
          h4_mo (Nat.pair 15 b) (by omega) (by omega) a]⟩
    · dsimp only [dbLenReg_eq]
      by_cases hb4 : b < 4
      · simp only [hb4, ↓reduceIte]
        interval_cases b
        · simp [stF, triFinalState, hbl0]
        · simp [stF, triFinalState, hbl1, N]
        · simp [stF, triFinalState, hbl2, hCSR.2.2, E, D]
        · simp [stF, triFinalState, hbl3]
      · simp [hb4, stF, triFinalState, hbl4 b (by omega)]
    · interval_cases b <;> simp [stF, triFinalState]
    · have hbank : stF.regs (dbInBankReg b) = if b < 4 then b else 14 := by
        dsimp only [dbInBankReg_eq]
        by_cases hb4 : b < 4
        · simp only [hb4, ↓reduceIte]
          interval_cases b <;> simp [stF, triFinalState]
        · simp [hb4, stF, triFinalState]
      rw [hbank]
      split_ifs with hb4
      · interval_cases b
        · rw [hlt3 0 (by omega) a]
          simp only [stF, triFinalState, triFinalMem, RAMState.setReg_mem, RAMState.setMem_eq,
            show ¬ (0 : ℕ) = 3 by decide, show ¬ (0 : ℕ) = 1 by decide, false_and, ↓reduceIte]
          rcases a with _ | _ | _ | a'
          · rw [hspecD.2.2.2.1]; rfl
          · rw [hspecD.2.2.2.2.1, hK]; rfl
          · rw [hspecD.2.2.2.2.2.1]; dsimp only [E, D]; exact hCSR.2.2
          · have hge : ¬ a' + 3 < (encodeAdjGraph D.toAdjSigmaGraph).len 0 := by omega
            simp only [RAMInput.read_eq, hge,
              show a' + 3 ≠ 2 by omega, show a' + 3 ≠ 1 by omega, show a' + 3 ≠ 0 by omega]
            exact h4_mo 0 (by decide) (by decide) (a' + 3)
        · rw [hlt3 1 (by omega) a]
          by_cases ha : a ≤ 2 * N
          · exact hCSR.1 a ha
          · have hge : ¬ a < (encodeAdjGraph D.toAdjSigmaGraph).len 1 := by omega
            have h1 : stF.mem 1 a = if a = 2 * N then curF else st4.mem 1 a := by
              dsimp only [N]; simp [stF, triFinalState, triFinalMem, RAMState.setMem_eq]
            have hmem0 : stF.mem 1 a = 0 := by
              rw [h1]; split_ifs
              · omega
              · exact h4_m1z a (by omega)
            rw [hmem0]; simp [RAMInput.read_eq, hge]
        · rw [hlt3 2 (by omega) a]
          by_cases ha : a < E
          · exact hCSR.2.1 a ha
          · have hge : ¬ a < (encodeAdjGraph D.toAdjSigmaGraph).len 2 := by omega
            have hmem0 : stF.mem 2 a = 0 := by
              simp only [stF, triFinalState, triFinalMem, RAMState.setReg_mem, RAMState.setMem_eq,
                show ¬ (2 : ℕ) = 3 by decide, show ¬ (2 : ℕ) = 0 by decide,
                show ¬ (2 : ℕ) = 1 by decide, false_and, ↓reduceIte]
              have ha' : E ≤ a := by omega
              exact h4_m2z a (by rw [h4_2, hCSR.2.2]; exact ha')
            rw [hmem0]; simp [RAMInput.read_eq, hge]
        · simp only [stF, triFinalState, triFinalMem, RAMState.setReg_mem, RAMState.setMem_eq]
          dsimp only [RAMInput.read_eq]
          simp only [inpDB, encodeDBQuery_eq, show (3 : ℕ) < 4 by omega,
            show ¬ (3 : ℕ) < 3 by omega, ↓reduceIte, qFiveA_toPrefixTokens, List.length_cons,
            List.length_nil]
          rcases a with _ | _ | _ | _ | _ | _ | _ | _ | _ | a' <;>
            first | rfl | simp [h4_mo 3 (by decide) (by decide) (a' + 9)]
      · have hr4 : inpDB.read b a = 0 := by
          simp [inpDB, RAMInput.read_eq, encodeDBQuery_eq, hb4]
        rw [hr4]
        simp [stF, triFinalState, triFinalMem, RAMState.setMem_eq,
          h4_mo 14 (by decide) (by decide) a]
  refine ⟨hInv, by simp [stF, triFinalState, triFinalMem, h4_0], by simp [stF, triFinalState],
    by simp [stF, triFinalState],
    by dsimp only [stF, triFinalState]; exact RAMState.setReg_regs_self _ _ _,
    fun b hb a ↦ by
      simp [stF, triFinalState, triFinalMem, RAMState.setMem_eq, show b ≠ 3 by omega,
        show b ≠ 0 by omega, show b ≠ 1 by omega, h4_mo b (by omega) (by omega) a],
    fun b a ↦ ?_, hsF_le, hmF_le⟩
  by_cases hb4 : b < 4
  · interval_cases b
    · rcases a with _ | _ | _ | a'
      · have h0 : stF.mem 0 0 = N := by
          dsimp only [N]; simp [stF, triFinalState, triFinalMem, RAMState.setMem_eq]
        rw [h0]; dsimp only [N]; nlinarith
      · simp [stF, triFinalState, triFinalMem, RAMState.setMem_eq]
      · have h2 : stF.mem 0 2 = curF := by
          simp [stF, triFinalState, triFinalMem, RAMState.setMem_eq]
        rw [h2]; nlinarith
      · simp only [stF, triFinalState, triFinalMem, RAMState.setReg_mem, RAMState.setMem_eq,
          show ¬ (0 : ℕ) = 3 by decide, show ¬ (0 : ℕ) = 1 by decide, show a' + 3 ≠ 2 by omega,
          show a' + 3 ≠ 1 by omega, show a' + 3 ≠ 0 by omega, false_and, and_false, ↓reduceIte,
          h4_mo 0 (by decide) (by decide) (a' + 3)]
        exact Nat.zero_le _
    · by_cases ha : a ≤ 2 * N
      · have h1 : stF.mem 1 a = if a = 2 * N then curF else st4.mem 1 a := by
          dsimp only [N]; simp [stF, triFinalState, triFinalMem, RAMState.setMem_eq]
        rw [h1]; split_ifs
        · omega
        · have := h4_m1le a (by omega); omega
      · have := hInv.2.2.2.2.1 1 a
        simp only [dbInBankReg_eq, show (1 : ℕ) < 4 by decide, ↓reduceIte] at this
        have hr : stF.regs 15 = 1 := by simp [stF, triFinalState]
        rw [hr] at this; rw [this, hlt3 1 (by omega) a]
        simp [RAMInput.read_eq, show ¬ a < (encodeAdjGraph D.toAdjSigmaGraph).len 1 by omega]
    · simp only [stF, triFinalState, triFinalMem, RAMState.setReg_mem, RAMState.setMem_eq,
        show ¬ (2 : ℕ) = 3 by decide, show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide,
        false_and, ↓reduceIte]
      exact (h4_m2le a).trans (by omega)
    · simp only [stF, triFinalState, triFinalMem, RAMState.setReg_mem, RAMState.setMem_eq]
      rcases a with _ | _ | _ | _ | _ | _ | _ | _ | _ | a' <;>
        solve | simp | exact (by
          have h9 : a' + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = a' + 9 := by omega
          rw [h9]
          simp only [show a' + 9 ≠ 8 by omega, show a' + 9 ≠ 7 by omega, show a' + 9 ≠ 6 by omega,
            show a' + 9 ≠ 5 by omega, show a' + 9 ≠ 4 by omega, show a' + 9 ≠ 3 by omega,
            show a' + 9 ≠ 2 by omega, show a' + 9 ≠ 1 by omega, show a' + 9 ≠ 0 by omega,
            h4_mo 3 (by decide) (by decide) (a' + 9)]
          exact Nat.zero_le _)
  · simp [stF, triFinalState, triFinalMem, RAMState.setMem_eq, show b ≠ 3 by omega,
      show b ≠ 0 by omega, show b ≠ 1 by omega, h4_mo b (by omega) (by omega) a]

end

end Papers.arxiv_2101_01945
