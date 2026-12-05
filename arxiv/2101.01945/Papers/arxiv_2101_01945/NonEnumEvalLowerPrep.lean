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
public import Papers.arxiv_2101_01945.FineGrained
public import Papers.arxiv_2101_01945.NonEnumEvalUpper

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2 (Shared Three-Layer Graph Database & Word-RAM Prep for BMM / OV Reductions)

Formalizes the constant-query (`q = a · a`) three-layer reductions for full evaluation and counting:
- `qTwoA`, `threeLayerDB`, and `encodeDBQuery_qTwoA_baseBound_le`.
- `threeLayerPrep` & `threeLayerPrep_spec`: unified linear-size Word-RAM construction of
  `encodeDBQuery (threeLayerDB n k A B, qTwoA)` for both `BMM` and `OV`.
- `bmmOfRPQEval` & `bmmOfRPQEval_spec`: `BMM → RPQ-Eval` reduction.
- **Lemma 5.9 (`bmmLowerBoundEvalLemma`)**: `O(|V_D|^ω f(|q|))` for `RPQ-Eval` (`ω ≥ 2`) implies
  `O(n^ω)` for `BMM`.
- **Theorem 5.10 (`bmmLowerBoundEvalTheorem`)**: combinatorial `O((|V_D||D|)^{1-ε} f(|q|))` for
  `RPQ-Eval` refutes `ComBMMHypothesis`.
- `ovOfRPQCount` & `ovOfRPQCount_spec` & **Theorem 5.13 (`ovLowerBoundCountTheorem`)**:
  `O(|D|^{2-ε} f(|q|))` for `RPQ-Count` refutes `OVHypothesis`.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Constant Two-Letter Query `q = a · a` and Three-Layer Graph Database -/

/-- Constant two-step regular path query `q = a · a` over unary alphabet `Fin 1`. -/
@[expose] def qTwoA : RE (Fin 1) :=
  .concat (.atom (some 0)) (.atom (some 0))

theorem qTwoA_size : qTwoA.size = 5 := rfl

theorem qTwoA_nodeCount : qTwoA.nodeCount = 3 := rfl

theorem qTwoA_toPrefixTokens : qTwoA.toPrefixTokens = [3, 1, 1] := by
  have heq : (Fintype.equivFin (Fin 1) 0).val = 0 := by
    have := (Fintype.equivFin (Fin 1) 0).isLt
    simp only [Fintype.card_fin] at this
    omega
  simp [qTwoA, heq]

theorem mem_qTwoA_lang (w : List (Fin 1)) : w ∈ qTwoA.lang ↔ w = [0, 0] := by
  simp only [qTwoA, RE.lang_atom_some, RE.lang_concat,
    Language.mem_mul]
  constructor
  · rintro ⟨w₁, rfl, w₂, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨[0], rfl, [0], rfl, rfl⟩

/-- Universal `baseBound` upper bound for `encodeDBQuery (D, qTwoA)` on any `Fin 1` database. -/
theorem encodeDBQuery_qTwoA_baseBound_le (D : AdjGraphDB (Fin 1)) :
    (encodeDBQuery (D, qTwoA)).baseBound ≤ 3 * D.numVerts + 2 * D.toGraphDB.edges.card + 12 := by
  set inp := encodeDBQuery (D, qTwoA)
  set N := D.numVerts
  set E := D.toGraphDB.edges.card
  have hspec := encodeAdjGraph_spec D.toAdjSigmaGraph
  have hE_def : D.toAdjSigmaGraph.toSigmaGraph.edges.card = E := rfl
  have hK : Fintype.card (Fin 1) + 1 = 2 := by decide
  have hr_lt3 : ∀ b < 3, ∀ i, inp.read b i = (encodeAdjGraph D.toAdjSigmaGraph).read b i :=
    fun b hb i ↦ by
      dsimp only [RAMInput.read_eq]
      simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq, hb, show b < 4 by omega]
  have hlen0 : inp.len 0 = 3 := by
    simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq]
  have hlen1 : inp.len 1 = 2 * N + 1 := by
    have h1 := hspec.2.1
    have h1' : inp.len 1 = N * 2 + 1 := by
      simpa [inp, encodeDBQuery_eq, RAMInput.bankLen_eq, encodeAdjGraph_eq, hK, N] using h1
    omega
  have hlen2 : inp.len 2 = E := by
    have h2 : (encodeAdjGraph D.toAdjSigmaGraph).bankLen 2 = E := by
      rw [← hE_def]; exact hspec.2.2.1
    simpa [inp, encodeDBQuery_eq, RAMInput.bankLen_eq, encodeAdjGraph_eq] using h2
  have hlen3 : inp.len 3 = 3 := by
    simp [inp, encodeDBQuery_eq, qTwoA_toPrefixTokens]
  have htw : inp.totalWords = 2 * N + E + 7 := by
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
    · rw [hlen0] at hil
      rw [hr_lt3 0 (by omega)]
      interval_cases i
      · rw [hspec.2.2.2.1]; exact le_max_left _ _
      · rw [hspec.2.2.2.2.1, hK]; exact (by omega : 2 ≤ 3).trans ((le_max_right _ _).trans
          (le_max_right _ _))
      · rw [hspec.2.2.2.2.2.1, hE_def]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [hlen1] at hil
      rw [hr_lt3 1 (by omega)]
      have hmono : ∀ a b, a ≤ b → b ≤ N * 2 →
          (encodeAdjGraph D.toAdjSigmaGraph).read 1 a ≤
          (encodeAdjGraph D.toAdjSigmaGraph).read 1 b := by
        intro a b hab hb
        induction hab with
        | refl => exact le_rfl
        | step _ ih => exact (ih (by omega)).trans (hspec.2.2.2.2.2.2.2.2.1 _ (by rw [hK]; omega))
      have hleE : (encodeAdjGraph D.toAdjSigmaGraph).read 1 i ≤ E := by
        calc (encodeAdjGraph D.toAdjSigmaGraph).read 1 i
            ≤ (encodeAdjGraph D.toAdjSigmaGraph).read 1 (N * 2) := hmono i (N * 2) (by omega) le_rfl
          _ = E := by rw [← hE_def]; simpa [hK, N] using hspec.2.2.2.2.2.2.2.1
      exact hleE.trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [hlen2] at hil
      rw [hr_lt3 2 (by omega)]
      have hltN : (encodeAdjGraph D.toAdjSigmaGraph).read 2 i < N :=
        hspec.2.2.2.2.2.2.2.2.2.1 i (by rw [hE_def]; exact hil)
      exact hltN.le.trans (le_max_left _ _)
    · rw [hlen3] at hil
      simp only [inp, encodeDBQuery_eq, RAMInput.read_eq, show (3 : ℕ) < 4 by omega,
        show ¬ (3 : ℕ) < 3 by omega, ↓reduceIte, qTwoA_toPrefixTokens, List.length_cons,
        List.length_nil, Nat.reduceAdd, hil, and_self]
      interval_cases i <;>
        exact (by decide : _ ≤ 3).trans ((le_max_right _ _).trans (le_max_right _ _))
  rw [RAMInput.baseBound_eq, htw]
  have : max N (max E 3) ≤ N + E + 3 := by repeat' first | apply max_le | omega
  exact max_le (by omega) (by omega)

/-- Three-layer `Fin 1`-graph database `D_{A, B}` with `2n + k` vertices:
layer 0 (`0 .. n-1`) connects to layer 1 (`n .. n+k-1`) via `A : Fin n → Fin k → Bool`,
and layer 1 connects to layer 2 (`n+k .. 2n+k-1`) via `B : Fin k → Fin n → Bool`. -/
@[expose] def threeLayerDB (n k : ℕ) (A : Fin n → Fin k → Bool)
    (B : Fin k → Fin n → Bool) : AdjGraphDB (Fin 1) where
  numVerts := 2 * n + k
  adj u x :=
    match x with
    | none => []
    | some _ =>
      if h0 : u.val < n then
        ((List.finRange k).filter (fun c ↦ A ⟨u.val, h0⟩ c)).map (fun c ↦ ⟨n + c.val, by omega⟩)
      else if h1 : u.val < n + k then
        ((List.finRange n).filter (fun j ↦ B ⟨u.val - n, by omega⟩ j)).map
          (fun j ↦ ⟨n + k + j.val, by omega⟩)
      else []
  adj_nodup u x := by
    cases x with
    | none => exact List.nodup_nil
    | some _ =>
      dsimp only
      split_ifs with h0 h1
      · refine ((List.nodup_finRange k).filter _).map ?_
        intro c₁ c₂ h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
      · refine ((List.nodup_finRange n).filter _).map ?_
        intro j₁ j₂ h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
      · exact List.nodup_nil
  adj_none_empty _ := rfl

theorem threeLayerDB_numVerts (n k : ℕ) (A : Fin n → Fin k → Bool) (B : Fin k → Fin n → Bool) :
    (threeLayerDB n k A B).numVerts = 2 * n + k := rfl

theorem optionCode_symm_fin1_0 :
    optionCode.symm (⟨0, by decide⟩ : Fin (Fintype.card (Fin 1) + 1)) = none := by
  apply optionCode.injective
  apply Fin.ext
  simp [optionCode_none]

theorem optionCode_symm_fin1_1 :
    optionCode.symm (⟨1, by decide⟩ : Fin (Fintype.card (Fin 1) + 1)) = some (0 : Fin 1) := by
  apply optionCode.injective
  apply Fin.ext
  have h0 : (Fintype.equivFin (Fin 1) 0).val = 0 := by
    have := (Fintype.equivFin (Fin 1) 0).isLt
    simp only [Fintype.card_fin] at this
    omega
  simp [optionCode_some, h0]

theorem threeLayerDB_mem_edges (n k : ℕ) (A : Fin n → Fin k → Bool) (B : Fin k → Fin n → Bool)
    (u v : Fin (2 * n + k)) (x : Option (Fin 1)) :
    (u, x, v) ∈ (threeLayerDB n k A B).toGraphDB.graph.edges ↔
      x = some 0 ∧
      ((∃ (hu : u.val < n) (c : Fin k), v.val = n + c.val ∧ A ⟨u.val, hu⟩ c = true) ∨
       (∃ (h0 : ¬ u.val < n) (h1 : u.val < n + k) (j : Fin n),
         v.val = n + k + j.val ∧ B ⟨u.val - n, by omega⟩ j = true)) := by
  refine (AdjSigmaGraph.mem_toSigmaGraph_edges
    (threeLayerDB n k A B).toAdjSigmaGraph u x v).trans ?_
  cases x with
  | none =>
    change v ∈ ([] : List (Fin (2 * n + k))) ↔ _
    simp
  | some a =>
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    change v ∈ (if h0 : u.val < n then
        ((List.finRange k).filter (fun t ↦ A ⟨u.val, h0⟩ t)).map (fun t ↦ ⟨n + t.val, by omega⟩)
      else if h1 : u.val < n + k then
        ((List.finRange n).filter (fun t ↦ B ⟨u.val - n, by omega⟩ t)).map
          (fun t ↦ ⟨n + k + t.val, by omega⟩)
      else ([] : List (Fin (2 * n + k)))) ↔ _
    simp only [true_and]
    split_ifs with h0 h1
    · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      constructor
      · rintro ⟨c, hc, hcv⟩
        exact Or.inl ⟨h0, c, by simpa using congrArg Fin.val hcv.symm, hc⟩
      · rintro (⟨_, c, hv, hc⟩ | ⟨h0', _⟩)
        · exact ⟨c, hc, Fin.ext (by dsimp; omega)⟩
        · exact absurd h0 h0'
    · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      constructor
      · rintro ⟨j, hj, hjv⟩
        exact Or.inr ⟨h0, h1, j, by simpa using congrArg Fin.val hjv.symm, hj⟩
      · rintro (⟨hu, _⟩ | ⟨_, _, j, hv, hj⟩)
        · exact absurd hu h0
        · exact ⟨j, hj, Fin.ext (by dsimp; omega)⟩
    · simp only [List.not_mem_nil, false_iff, not_or]
      exact ⟨fun ⟨hu, _⟩ ↦ h0 hu, fun ⟨_, hu1, _⟩ ↦ h1 hu1⟩

theorem threeLayerDB_rpqEvalNat (n k : ℕ) (A : Fin n → Fin k → Bool) (B : Fin k → Fin n → Bool)
    (u v : ℕ) :
    (u, v) ∈ (threeLayerDB n k A B).rpqEvalNat qTwoA ↔
      ∃ (i j : Fin n), u = i.val ∧ v = n + k + j.val ∧
        ∃ c : Fin k, A i c = true ∧ B c j = true := by
  rw [AdjGraphDB.mem_rpqEvalNat_iff]
  constructor
  · rintro ⟨hu, hv, _, _, p, hp⟩
    rw [mem_qTwoA_lang] at hp
    cases p with
    | nil _ => simp at hp
    | cons he1 p1 =>
      rename_i w1 x1
      have he1' := (threeLayerDB_mem_edges n k A B _ _ _).mp he1
      rcases he1' with ⟨rfl, he1d⟩
      cases p1 with
      | nil _ => simp at hp
      | cons he2 p2 =>
        rename_i w2 x2
        have he2' := (threeLayerDB_mem_edges n k A B _ _ _).mp he2
        rcases he2' with ⟨rfl, he2d⟩
        cases p2 with
        | nil _ =>
          rcases he1d with ⟨hu0, c, hw1, hAc⟩ | ⟨_, _, j, hw1, _⟩
          · rcases he2d with ⟨hw1_lt, _⟩ | ⟨_, _, j, hv_eq, hBj⟩
            · omega
            · refine ⟨⟨u, hu0⟩, j, rfl, hv_eq, c, hAc, ?_⟩
              have hc_eq : (⟨w1.val - n, by omega⟩ : Fin k) = c := Fin.ext (by dsimp; omega)
              rwa [hc_eq] at hBj
          · rcases he2d with ⟨hw1_lt, _⟩ | ⟨_, hw1_lt, _⟩ <;> omega
        | cons he3 p3 =>
          rename_i w3 x3
          have he3' := (threeLayerDB_mem_edges n k A B _ _ _).mp he3
          rcases he3' with ⟨rfl, _⟩
          simp at hp
  · rintro ⟨i, j, rfl, rfl, c, hAc, hBj⟩
    have hi : i.val < 2 * n + k := by omega
    have hc : n + c.val < 2 * n + k := by omega
    have hj : n + k + j.val < 2 * n + k := by omega
    refine ⟨hi, hj, Finset.mem_univ _, Finset.mem_univ _, ?_⟩
    have he1 : (⟨i.val, hi⟩, some (0 : Fin 1), ⟨n + c.val, hc⟩) ∈
        (threeLayerDB n k A B).toGraphDB.graph.edges :=
      (threeLayerDB_mem_edges n k A B ⟨i.val, hi⟩ ⟨n + c.val, hc⟩ (some 0)).mpr
        ⟨rfl, Or.inl ⟨i.isLt, c, rfl, hAc⟩⟩
    have he2 : (⟨n + c.val, hc⟩, some (0 : Fin 1), ⟨n + k + j.val, hj⟩) ∈
        (threeLayerDB n k A B).toGraphDB.graph.edges := by
      refine (threeLayerDB_mem_edges n k A B ⟨n + c.val, hc⟩ ⟨n + k + j.val, hj⟩ (some 0)).mpr
        ⟨rfl, Or.inr ⟨by dsimp; omega, by dsimp; omega, j, rfl, ?_⟩⟩
      have : (⟨n + c.val - n, by omega⟩ : Fin k) = c := Fin.ext (by dsimp; omega)
      rwa [this]
    refine ⟨SigmaGraph.Path.cons he1 (SigmaGraph.Path.cons he2
      (SigmaGraph.Path.nil (Finset.mem_univ _))), ?_⟩
    rw [mem_qTwoA_lang]; rfl

theorem threeLayerDB_card_edges_le (n k : ℕ) (A : Fin n → Fin k → Bool)
    (B : Fin k → Fin n → Bool) :
    (threeLayerDB n k A B).toGraphDB.edges.card ≤ 2 * n * k := by
  change (threeLayerDB n k A B).toAdjSigmaGraph.toSigmaGraph.edges.card ≤ 2 * n * k
  rw [AdjSigmaGraph.card_toSigmaGraph_edges]
  have hsum : ∀ u : Fin (2 * n + k),
      ∑ x : Option (Fin 1), ((threeLayerDB n k A B).adj u x).length ≤
        if u.val < n then k else if u.val < n + k then n else 0 := by
    intro u
    rw [Fintype.sum_option, (threeLayerDB n k A B).adj_none_empty u, List.length_nil,
      Nat.zero_add, Fintype.sum_unique]
    dsimp only [threeLayerDB]
    split_ifs with h0 h1
    · rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    · rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    · simp
  calc ∑ u : Fin (2 * n + k), ∑ x : Option (Fin 1), ((threeLayerDB n k A B).adj u x).length
      ≤ ∑ u : Fin (2 * n + k), (if u.val < n then k else if u.val < n + k then n else 0) :=
        Finset.sum_le_sum fun u _ ↦ hsum u
    _ = ∑ u ∈ Finset.range (2 * n + k),
          (if u < n then k else if u < n + k then n else 0) := by
        exact Fin.sum_univ_eq_sum_range (fun u ↦ if u < n then k else if u < n + k then n else 0)
          (2 * n + k)
    _ = (∑ u ∈ Finset.range n, k) + (∑ u ∈ Finset.range k, n) + (∑ u ∈ Finset.range n, 0) := by
        rw [show 2 * n + k = (n + k) + n by omega, Finset.sum_range_add, Finset.sum_range_add]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun u hu ↦ ?_
            rw [Finset.mem_range] at hu; simp [hu]
          · refine Finset.sum_congr rfl fun u hu ↦ ?_
            rw [Finset.mem_range] at hu
            simp [show ¬ n + u < n by omega, show n + u < n + k by omega]
        · refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [Finset.mem_range] at hu
          simp [show ¬ n + k + u < n by omega, show ¬ n + k + u < n + k by omega]
    _ = 2 * n * k := by simp; ring

theorem threeLayerDB_size_le (n k : ℕ) (A : Fin n → Fin k → Bool) (B : Fin k → Fin n → Bool) :
    (threeLayerDB n k A B).toGraphDB.graph.size ≤ 2 * n + k + 2 * n * k := by
  have he : (threeLayerDB n k A B).toGraphDB.graph.edges.card ≤ 2 * n * k :=
    threeLayerDB_card_edges_le n k A B
  have hv : (threeLayerDB n k A B).toGraphDB.graph.verts.card = 2 * n + k := by
    change (Finset.univ : Finset (Fin (2 * n + k))).card = 2 * n + k
    simp
  exact max_le (by omega) (by omega)

/-! ### 2. Unified Word-RAM Preprocessing Kernel `threeLayerPrep` -/

/-- Length-register map for `encodeDBQuery` (4 banks) used by `threeLayerPrep`. -/
@[expose] def tlLenReg (b : ℕ) : ℕ :=
  if b = 0 then 30 else if b = 1 then 31 else if b = 2 then 32 else if b = 3 then 33 else 38

theorem tlLenReg_eq (b : ℕ) :
    tlLenReg b =
      if b = 0 then 30 else if b = 1 then 31 else if b = 2 then 32 else if b = 3 then 33 else 38 :=
        rfl

/-- Memory-bank-register map for `encodeDBQuery` (4 banks) used by `threeLayerPrep`. -/
@[expose] def tlBankReg (b : ℕ) : ℕ :=
  if b = 0 then 34 else if b = 1 then 35 else if b = 2 then 36 else if b = 3 then 37 else 39

theorem tlBankReg_eq (b : ℕ) :
    tlBankReg b =
      if b = 0 then 34 else if b = 1 then 35 else if b = 2 then 36 else if b = 3 then 37 else 39 :=
        rfl

/-- Unified linear-size Word-RAM preprocessing program constructing `encodeDBQuery (D, qTwoA)`
in banks `10..13` (leaving bank `0` and banks `≥ 400` zero, registers `≥ 40` zero).
- `isOV = false`: reads `encodeBMM I` (`k = n`, `B` in row-major order).
- `isOV = true`: reads `encodeOV I` (`k = d`, `B` transposed from `I.B`). -/
@[expose] def threeLayerPrep (isOV : Bool) : RAMProg :=
  RAMProg.seqList
    [ .readIn 0 0 (.lit 0)
    , if isOV then .readIn 1 0 (.lit 1) else .assign 1 (.reg 0)
    , .assign 2 (.binOp .add (.binOp .mul (.lit 2) (.reg 0)) (.reg 1))
    , .assign 3 (.lit 0)
    -- Layer 0: vertices u = 0 .. n - 1
    , .forRange 4 (.reg 0)
        (RAMProg.seqList
          [ .store (.lit 11) (.binOp .mul (.lit 2) (.reg 4)) (.reg 3)
          , .store (.lit 11) (.binOp .add (.binOp .mul (.lit 2) (.reg 4)) (.lit 1)) (.reg 3)
          , .forRange 5 (.reg 1)
              (RAMProg.seqList
                [ .readIn 6 1 (.binOp .add (.binOp .mul (.reg 4) (.reg 1)) (.reg 5))
                , .ite (.reg 6)
                    (RAMProg.seqList
                      [ .store (.lit 12) (.reg 3) (.binOp .add (.reg 0) (.reg 5))
                      , .assign 3 (.binOp .add (.reg 3) (.lit 1))
                      ])
                    .skip
                ])
          ])
    -- Layer 1: vertices n + c (c = 0 .. k - 1)
    , .forRange 4 (.reg 1)
        (RAMProg.seqList
          [ .assign 7 (.binOp .add (.reg 0) (.reg 4))
          , .store (.lit 11) (.binOp .mul (.lit 2) (.reg 7)) (.reg 3)
          , .store (.lit 11) (.binOp .add (.binOp .mul (.lit 2) (.reg 7)) (.lit 1)) (.reg 3)
          , .forRange 5 (.reg 0)
              (RAMProg.seqList
                [ .readIn 6 2 (if isOV then
                    .binOp .add (.binOp .mul (.reg 5) (.reg 1)) (.reg 4)
                  else
                    .binOp .add (.binOp .mul (.reg 4) (.reg 0)) (.reg 5))
                , .ite (.reg 6)
                    (RAMProg.seqList
                      [ .store (.lit 12) (.reg 3)
                          (.binOp .add (.binOp .add (.reg 0) (.reg 1)) (.reg 5))
                      , .assign 3 (.binOp .add (.reg 3) (.lit 1))
                      ])
                    .skip
                ])
          ])
    -- Layer 2: vertices n + k + j (j = 0 .. n - 1), no outgoing edges
    , .forRange 4 (.reg 0)
        (RAMProg.seqList
          [ .assign 7 (.binOp .add (.binOp .add (.reg 0) (.reg 1)) (.reg 4))
          , .store (.lit 11) (.binOp .mul (.lit 2) (.reg 7)) (.reg 3)
          , .store (.lit 11) (.binOp .add (.binOp .mul (.lit 2) (.reg 7)) (.lit 1)) (.reg 3)
          ])
    -- Final CSR offset, metadata bank 10, query bank 13, and interface registers
    , .store (.lit 11) (.binOp .mul (.lit 2) (.reg 2)) (.reg 3)
    , .store (.lit 10) (.lit 0) (.reg 2)
    , .store (.lit 10) (.lit 1) (.lit 2)
    , .store (.lit 10) (.lit 2) (.reg 3)
    , .store (.lit 13) (.lit 0) (.lit 3)
    , .store (.lit 13) (.lit 1) (.lit 1)
    , .store (.lit 13) (.lit 2) (.lit 1)
    , .assign 30 (.lit 3)
    , .assign 31 (.binOp .add (.binOp .mul (.lit 2) (.reg 2)) (.lit 1))
    , .assign 32 (.reg 3)
    , .assign 33 (.lit 3)
    , .assign 38 (.lit 0)
    , .assign 34 (.lit 10)
    , .assign 35 (.lit 11)
    , .assign 36 (.lit 12)
    , .assign 37 (.lit 13)
    , .assign 39 (.lit 14)
    ]

private theorem take_succ_finRange {m c : ℕ} (hc : c < m) :
    (List.finRange m).take (c + 1) = (List.finRange m).take c ++ [⟨c, hc⟩] := by
  rw [List.take_succ_eq_append_getElem (by simp [hc])]
  simp

private theorem threeLayer_csr_step_aux {n k : ℕ} (A : Fin n → Fin k → Bool)
    (B : Fin k → Fin n → Bool) (u : Fin (2 * n + k)) (c : Fin (Fintype.card (Fin 1) + 1)) :
    let D := threeLayerDB n k A B
    (D.toAdjSigmaGraph.adj u (optionCode.symm c)).map Fin.val =
      if c.val = 0 then []
      else if h0 : u.val < n then
        ((List.finRange k).filter (fun t ↦ A ⟨u.val, h0⟩ t)).map (fun t ↦ n + t.val)
      else if h1 : u.val < n + k then
        ((List.finRange n).filter (fun t ↦ B ⟨u.val - n, by omega⟩ t)).map (fun t ↦ n + k + t.val)
      else [] := by
  have hc_lt : c.val < 2 := by simpa using c.isLt
  rcases (by omega : c.val = 0 ∨ c.val = 1) with hc0 | hc1
  · have hce : c = ⟨0, by decide⟩ := Fin.ext hc0
    rw [hce, optionCode_symm_fin1_0]
    simp [threeLayerDB]
  · have hce : c = ⟨1, by decide⟩ := Fin.ext hc1
    rw [hce, optionCode_symm_fin1_1]
    simp only [one_ne_zero, ↓reduceIte, threeLayerDB]
    split_ifs <;> simp [List.map_map, Function.comp_def]

private def tlAdjList {n k : ℕ} (A : Fin n → Fin k → Bool) (B : Fin k → Fin n → Bool)
    (u : ℕ) : List ℕ :=
  if h0 : u < n then
    ((List.finRange k).filter (fun t ↦ A ⟨u, h0⟩ t)).map (fun t ↦ n + t.val)
  else if h1 : u < n + k then
    ((List.finRange n).filter (fun t ↦ B ⟨u - n, by omega⟩ t)).map (fun t ↦ n + k + t.val)
  else []

private def tlBlkOk {n k : ℕ} (A : Fin n → Fin k → Bool) (B : Fin k → Fin n → Bool)
    (uLim : ℕ) (s : RAMState) : Prop :=
  let N := 2 * n + k
  let adjList := tlAdjList A B
  s.regs 0 = n ∧ s.regs 1 = k ∧ s.regs 2 = N ∧
  s.regs 3 = ∑ v ∈ Finset.range uLim, (adjList v).length ∧
  (∀ r ≥ 20, s.regs r = 0) ∧
  (∀ b, b ≠ 11 → b ≠ 12 → ∀ a, s.mem b a = 0) ∧
  (∀ a ≥ 2 * uLim, s.mem 11 a = 0) ∧
  (∀ a ≥ s.regs 3, s.mem 12 a = 0) ∧
  (0 < uLim → s.mem 11 0 = 0) ∧
  (∀ v < uLim,
    let off0 := s.mem 11 (2 * v)
    let off1 := s.mem 11 (2 * v + 1)
    let off2 := if v + 1 < uLim then s.mem 11 (2 * (v + 1)) else s.regs 3
    off1 = off0 ∧
    off2 = off1 + (adjList v).length ∧
    ∀ idx (hidx : idx < (adjList v).length), s.mem 12 (off1 + idx) = (adjList v)[idx])

private theorem tlSum_all_eq {n k : ℕ} (A : Fin n → Fin k → Bool) (B : Fin k → Fin n → Bool) :
    ∑ v ∈ Finset.range (2 * n + k), (tlAdjList A B v).length =
      (threeLayerDB n k A B).toGraphDB.edges.card := by
  set D := threeLayerDB n k A B
  set N := 2 * n + k
  set E := D.toGraphDB.edges.card
  have hE_eq : E = ∑ u : Fin N, ∑ x : Option (Fin 1), (D.adj u x).length := by
    change (D.toAdjSigmaGraph.toSigmaGraph).edges.card = _
    rw [AdjSigmaGraph.card_toSigmaGraph_edges]; rfl
  have hsum_fin : (∑ u : Fin N, ∑ x : Option (Fin 1), (D.adj u x).length) =
      ∑ u : Fin N,
        (if h : u.val < N then ∑ x : Option (Fin 1), (D.adj ⟨u.val, h⟩ x).length else 0) :=
    Finset.sum_congr rfl fun u _ ↦ by rw [dite_eq_left_of_eq_true (eq_true u.isLt)]; rfl
  rw [hE_eq, hsum_fin, Fin.sum_univ_eq_sum_range (fun u ↦
    if h : u < N then ∑ x : Option (Fin 1), (D.adj ⟨u, h⟩ x).length else 0) N]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hvN : v < N := Finset.mem_range.mp hv
  simp only [hvN, ↓reduceDIte, Fintype.sum_option, D.adj_none_empty, List.length_nil,
    Nat.zero_add, Fintype.sum_unique]
  dsimp only [D, threeLayerDB, tlAdjList]
  split_ifs <;> simp

private theorem tlOff_le_cur {n k : ℕ} (A : Fin n → Fin k → Bool) (B : Fin k → Fin n → Bool)
    (uLim : ℕ) (s : RAMState) (hok : tlBlkOk A B uLim s) :
    ∀ v < uLim, s.mem 11 (2 * v + 1) + (tlAdjList A B v).length ≤ s.regs 3 := by
  intro v hv
  have hval : ∀ w ≤ uLim,
      (if w < uLim then s.mem 11 (2 * w) else s.regs 3) =
        ∑ t ∈ Finset.range w, (tlAdjList A B t).length := by
    intro w hw
    induction w with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.mul_zero]
      by_cases h0 : 0 < uLim
      · simp only [h0, ↓reduceIte]; exact hok.2.2.2.2.2.2.2.2.1 h0
      · have hu0 : uLim = 0 := by omega
        subst hu0; simp [hok.2.2.2.1]
    | succ w ih =>
      have hstep := hok.2.2.2.2.2.2.2.2.2 w (by omega)
      dsimp only at hstep
      rw [Finset.sum_range_succ, ← ih (by omega)]; simp only [show w < uLim by omega, ↓reduceIte]
      rw [hstep.2.1, hstep.1]
  have hstep := hok.2.2.2.2.2.2.2.2.2 v hv
  dsimp only at hstep
  rw [← hstep.2.1, hval (v + 1) (by omega), hok.2.2.2.1]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

private theorem tlBlk_step {n k : ℕ} (A : Fin n → Fin k → Bool) (B : Fin k → Fin n → Bool)
    (u : ℕ) (s₀ s₁ : RAMState) (hok : tlBlkOk A B u s₀)
    (hr0 : s₁.regs 0 = n) (hr1 : s₁.regs 1 = k) (hr2 : s₁.regs 2 = 2 * n + k)
    (hr3 : s₁.regs 3 = s₀.regs 3 + (tlAdjList A B u).length)
    (hr20 : ∀ r ≥ 20, s₁.regs r = 0)
    (hoth : ∀ b, b ≠ 11 → b ≠ 12 → ∀ a, s₁.mem b a = 0)
    (hm11p : ∀ a < 2 * u, s₁.mem 11 a = s₀.mem 11 a)
    (hm11_0 : s₁.mem 11 (2 * u) = s₀.regs 3)
    (hm11_1 : s₁.mem 11 (2 * u + 1) = s₀.regs 3)
    (hm11z : ∀ a ≥ 2 * (u + 1), s₁.mem 11 a = 0)
    (hm12p : ∀ a < s₀.regs 3, s₁.mem 12 a = s₀.mem 12 a)
    (hm12u : ∀ idx (hidx : idx < (tlAdjList A B u).length),
      s₁.mem 12 (s₀.regs 3 + idx) = (tlAdjList A B u)[idx])
    (hm12z : ∀ a ≥ s₁.regs 3, s₁.mem 12 a = 0) :
    tlBlkOk A B (u + 1) s₁ := by
  refine ⟨hr0, hr1, hr2, ?_, hr20, hoth, hm11z, hm12z, ?_, ?_⟩
  · rw [hr3, hok.2.2.2.1, Finset.sum_range_succ]
  · intro _
    by_cases hu0 : u = 0
    · subst hu0; rw [hm11_0, hok.2.2.2.1]; simp
    · rw [hm11p 0 (by omega)]; exact hok.2.2.2.2.2.2.2.2.1 (by omega)
  · intro v hv
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
    · have hprev := hok.2.2.2.2.2.2.2.2.2 v hlt
      dsimp only at hprev ⊢
      have hle := tlOff_le_cur A B u s₀ hok v hlt
      rw [hm11p (2 * v) (by omega), hm11p (2 * v + 1) (by omega)]
      simp only [show v + 1 < u + 1 by omega, ↓reduceIte]
      by_cases hlast : v + 1 < u
      · simp only [hlast, ↓reduceIte] at hprev
        rw [hm11p (2 * (v + 1)) (by omega)]
        refine ⟨hprev.1, hprev.2.1, fun idx hidx ↦ ?_⟩
        rw [hm12p _ (by omega)]; exact hprev.2.2 idx hidx
      · simp only [hlast, ↓reduceIte] at hprev
        have hvu : v + 1 = u := by omega
        rw [hvu, hm11_0]
        refine ⟨hprev.1, hprev.2.1, fun idx hidx ↦ ?_⟩
        rw [hm12p _ (by omega)]; exact hprev.2.2 idx hidx
    · dsimp only
      simp only [show ¬ v + 1 < v + 1 by omega, ↓reduceIte]; rw [hm11_0, hm11_1]
      exact ⟨rfl, hr3, hm12u⟩

private def tlOuter0 : RAMProg := RAMProg.seqList
  [ .store (.lit 11) (.binOp .mul (.lit 2) (.reg 4)) (.reg 3)
  , .store (.lit 11) (.binOp .add (.binOp .mul (.lit 2) (.reg 4)) (.lit 1)) (.reg 3)
  , .forRange 5 (.reg 1)
      (RAMProg.seqList
        [ .readIn 6 1 (.binOp .add (.binOp .mul (.reg 4) (.reg 1)) (.reg 5))
        , .ite (.reg 6)
            (RAMProg.seqList
              [ .store (.lit 12) (.reg 3) (.binOp .add (.reg 0) (.reg 5))
              , .assign 3 (.binOp .add (.reg 3) (.lit 1))
              ])
            .skip
        ])
  ]

private def tlOuter1 (isOV : Bool) : RAMProg := RAMProg.seqList
  [ .assign 7 (.binOp .add (.reg 0) (.reg 4))
  , .store (.lit 11) (.binOp .mul (.lit 2) (.reg 7)) (.reg 3)
  , .store (.lit 11) (.binOp .add (.binOp .mul (.lit 2) (.reg 7)) (.lit 1)) (.reg 3)
  , .forRange 5 (.reg 0)
      (RAMProg.seqList
        [ .readIn 6 2 (if isOV then
            .binOp .add (.binOp .mul (.reg 5) (.reg 1)) (.reg 4)
          else
            .binOp .add (.binOp .mul (.reg 4) (.reg 0)) (.reg 5))
        , .ite (.reg 6)
            (RAMProg.seqList
              [ .store (.lit 12) (.reg 3)
                  (.binOp .add (.binOp .add (.reg 0) (.reg 1)) (.reg 5))
              , .assign 3 (.binOp .add (.reg 3) (.lit 1))
              ])
            .skip
        ])
  ]

private def tlOuter2 : RAMProg := RAMProg.seqList
  [ .assign 7 (.binOp .add (.binOp .add (.reg 0) (.reg 1)) (.reg 4))
  , .store (.lit 11) (.binOp .mul (.lit 2) (.reg 7)) (.reg 3)
  , .store (.lit 11) (.binOp .add (.binOp .mul (.lit 2) (.reg 7)) (.lit 1)) (.reg 3)
  ]

private theorem tlSum_prefix_le {n k : ℕ} (A : Fin n → Fin k → Bool) (B : Fin k → Fin n → Bool)
    {m : ℕ} (hm : m ≤ 2 * n + k) :
    ∑ v ∈ Finset.range m, (tlAdjList A B v).length ≤ 2 * n * k :=
  (tlSum_all_eq A B ▸ Finset.sum_le_sum_of_subset (Finset.range_mono hm)).trans
    (threeLayerDB_card_edges_le n k A B)

private theorem tlPhase1_spec (n k : ℕ) (A : Fin n → Fin k → Bool) (B : Fin k → Fin n → Bool)
    (inp₁ : RAMInput)
    (hA : ∀ (i : Fin n) (c : Fin k), inp₁.read 1 (i.val * k + c.val) = if A i c then 1 else 0)
    (st0 : RAMState) (hst0_ok : tlBlkOk A B 0 st0) :
    let WB := max (2 * n * k + 20) (2 * (2 * n + k) + 20)
    let (st1, s1, m1) := RAMProg.execFor 4 (tlOuter0.exec inp₁) n 0 st0
    tlBlkOk A B n st1 ∧ s1 ≤ n * (13 * k + 15) ∧ m1 ≤ WB := by
  set N := 2 * n + k
  set WB := max (2 * n * k + 20) (2 * N + 20)
  have h2nk_B : 2 * n * k + 20 ≤ WB := le_max_left _ _
  have h2N_B : 2 * N + 20 ≤ WB := le_max_right _ _
  have h2nk : 2 * n * k = 2 * (n * k) := by ring
  have hnk_B : n * k ≤ WB := by omega
  have hn_B : n ≤ WB := by omega
  have hk_B : k ≤ WB := by omega
  let inner0 : RAMProg := RAMProg.seqList
    [ .readIn 6 1 (.binOp .add (.binOp .mul (.reg 4) (.reg 1)) (.reg 5))
    , .ite (.reg 6)
        (RAMProg.seqList
          [ .store (.lit 12) (.reg 3) (.binOp .add (.reg 0) (.reg 5))
          , .assign 3 (.binOp .add (.reg 3) (.lit 1))
          ])
        .skip
    ]
  have hL0 := RAMProg.execFor_inv 4 (tlOuter0.exec inp₁) n (tlBlkOk A B) (fun _ ↦ 13 * k + 14) WB
    (fun u hu s hs ↦ by
      have hcur_bd : s.regs 3 + (tlAdjList A B u).length ≤ 2 * n * k := by
        rw [hs.2.2.2.1, ← Finset.sum_range_succ]
        exact tlSum_prefix_le A B (by omega)
      set cur0 := s.regs 3
      set sA := ((s.setReg 4 u).setMem 11 (2 * u) cur0).setMem 11 (2 * u + 1) cur0
      let pref : ℕ → List ℕ := fun c ↦
        (((List.finRange k).take c).filter (fun t ↦ A ⟨u, hu⟩ t)).map (fun t ↦ n + t.val)
      have hpref_len : ∀ c ≤ k, (pref c).length ≤ (tlAdjList A B u).length := by
        intro c hc
        rcases List.take_prefix c (List.finRange k) with ⟨rest, hrest⟩
        have hadj : tlAdjList A B u =
            ((List.finRange k).filter (fun t ↦ A ⟨u, hu⟩ t)).map (fun t ↦ n + t.val) := by
          dsimp only [tlAdjList]; rw [dite_eq_left_of_eq_true (eq_true hu)]
        rw [hadj, ← hrest, List.filter_append, List.map_append, List.length_append]
        exact Nat.le_add_right _ _
      let InvI : ℕ → RAMState → Prop := fun c st ↦
        st.regs 0 = n ∧ st.regs 1 = k ∧ st.regs 2 = N ∧ st.regs 4 = u ∧
        (∀ r ≥ 20, st.regs r = 0) ∧
        (∀ b, b ≠ 12 → ∀ a, st.mem b a = sA.mem b a) ∧
        (∀ a < cur0, st.mem 12 a = s.mem 12 a) ∧
        st.regs 3 = cur0 + (pref c).length ∧
        (∀ idx (hidx : idx < (pref c).length), st.mem 12 (cur0 + idx) = (pref c)[idx]) ∧
        (∀ a ≥ st.regs 3, st.mem 12 a = 0)
      have hIn := RAMProg.execFor_inv 5 (inner0.exec inp₁) k InvI (fun _ ↦ 12) WB
        (fun c hc st hst ↦ by
          rcases hst with ⟨i0, i1, i2, i4, i20, ioth, im12p, i3, im12c, im12z⟩
          have hreadA : inp₁.read 1 (u * k + c) = if A ⟨u, hu⟩ ⟨c, hc⟩ then 1 else 0 :=
            hA ⟨u, hu⟩ ⟨c, hc⟩
          have huk_lt : u * k + c < n * k := by
            calc u * k + c < u * k + k := by omega
              _ = (u + 1) * k := by ring
              _ ≤ n * k := Nat.mul_le_mul_right k hu
          have huk_le : u * k ≤ n * k := Nat.mul_le_mul_right k hu.le
          have hcur_le : cur0 + (pref c).length ≤ 2 * n * k := by
            have := hpref_len c hc.le; omega
          have hpref_succ : pref (c + 1) =
              if A ⟨u, hu⟩ ⟨c, hc⟩ = true then pref c ++ [n + c] else pref c := by
            dsimp only [pref]
            rw [take_succ_finRange hc, List.filter_append, List.filter_cons, List.filter_nil]
            cases hAc : A ⟨u, hu⟩ ⟨c, hc⟩ <;> simp
          dsimp [-ne_eq, inner0, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 5),
            RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 5),
            i4, i1, hreadA]
          cases hAc : A ⟨u, hu⟩ ⟨c, hc⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
            dsimp only [InvI]
            rw [hpref_succ]; simp only [hAc, Bool.false_eq_true, ↓reduceIte]
            refine ⟨⟨by simp [i0], by simp [i1], by simp [i2], by simp [i4],
              fun r hr ↦ by simp [RAMState.setReg_eq, show r ≠ 6 by omega, show r ≠ 5 by omega,
                i20 r hr],
              fun b hb a ↦ by simp [ioth b hb a], fun a ha ↦ by simp [im12p a ha],
              by simp [i3], fun idx hidx ↦ by simpa using im12c idx hidx,
              fun a ha ↦ by simp [im12z a (by simpa using ha)]⟩,
              by omega, ?_⟩
            clear * - huk_lt huk_le hu hc hnk_B hn_B hk_B h2nk_B
            repeat' first | apply max_le | omega
          · simp only [↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, RAMState.setReg_regs_self,
              RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 6),
              RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 5),
              RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 6),
              RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 5),
              RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 6),
              i0, i3]
            dsimp only [InvI]
            rw [hpref_succ]; simp only [hAc, ↓reduceIte]
            refine ⟨⟨by simp [i0], by simp [i1], by simp [i2], by simp [i4],
              fun r hr ↦ by simp [RAMState.setReg_eq, show r ≠ 3 by omega, show r ≠ 6 by omega,
                show r ≠ 5 by omega, i20 r hr],
              fun b hb a ↦ by simp [RAMState.setMem_eq, hb, ioth b hb a],
              fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ cur0 + (pref c).length by omega,
                im12p a ha],
              by simp [List.length_append]; omega, ?_,
              fun a ha ↦ by
                simp only [RAMState.setReg_regs_self] at ha
                simp [RAMState.setMem_eq, show a ≠ cur0 + (pref c).length by omega,
                  im12z a (by omega)]⟩,
              by omega, ?_⟩
            · intro idx hidx
              rw [List.length_append, List.length_singleton] at hidx
              rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
              · rw [List.getElem_append_left hlt]
                simp [RAMState.setMem_eq, show idx ≠ (pref c).length by omega, im12c idx hlt]
              · simp [RAMState.setMem_eq]
            · clear * - huk_lt huk_le hcur_le hu hc hnk_B hn_B hk_B h2nk_B
              repeat' first | apply max_le | omega)
        sA ⟨by simp [sA, hs.1], by simp [sA, hs.2.1], by simp [sA, hs.2.2.1, N], by simp [sA],
          fun r hr ↦ by simp [sA, RAMState.setReg_eq, show r ≠ 4 by omega, hs.2.2.2.2.1 r hr],
          fun _ _ _ ↦ rfl, fun a _ ↦ by simp [sA, RAMState.setMem_eq],
          by simp [sA, pref, cur0], fun _ h ↦ by simp [pref] at h,
          fun a ha ↦ by simp [sA, RAMState.setMem_eq,
            hs.2.2.2.2.2.2.2.1 a (by simpa [sA] using ha)]⟩
      rcases hpI : RAMProg.execFor 5 (inner0.exec inp₁) k 0 sA with ⟨sB, sI, mI⟩
      rw [hpI] at hIn; dsimp only at hIn
      rcases hIn with ⟨⟨b0, b1, b2, _, b20, both, bm12p, b3, bm12c, bm12z⟩, hsI, hmI⟩
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsI
      have hpref_k : pref k = tlAdjList A B u := by
        dsimp only [pref, tlAdjList]
        rw [dite_eq_left_of_eq_true (eq_true hu), List.take_of_length_le (by simp)]
      rw [hpref_k] at b3 bm12c
      dsimp [-ne_eq, tlOuter0, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 4),
        RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 4), hs.2.1]
      dsimp only [inner0, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton] at hpI
      rw [show ((s.setReg 4 u).setMem 11 (2 * u) cur0).setMem 11 (2 * u + 1) cur0 = sA from rfl,
        hpI]
      dsimp only
      refine ⟨tlBlk_step A B u s sB hs b0 b1 b2 b3 b20
        (fun b hb1 hb2 a ↦ by
          rw [both b hb2 a]; simp [sA, RAMState.setMem_eq, hb1, hs.2.2.2.2.2.1 b hb1 hb2 a])
        (fun a _ ↦ by
          rw [both 11 (by decide) a]
          simp [sA, RAMState.setMem_eq, show a ≠ 2 * u + 1 by omega, show a ≠ 2 * u by omega])
        (by rw [both 11 (by decide) (2 * u)]; simp [sA, RAMState.setMem_eq, cur0])
        (by rw [both 11 (by decide) (2 * u + 1)]; simp [sA, RAMState.setMem_eq, cur0])
        (fun a ha ↦ by
          rw [both 11 (by decide) a]
          simp [sA, RAMState.setMem_eq, show a ≠ 2 * u + 1 by omega, show a ≠ 2 * u by omega,
            hs.2.2.2.2.2.2.1 a (by omega)])
        bm12p bm12c bm12z, by omega, ?_⟩
      have hcur0_le : cur0 ≤ 2 * n * k := by omega
      have h2N_B : 2 * N + 20 ≤ WB := le_max_right _ _
      clear * - hmI hcur0_le hu h2N_B hk_B h2nk_B
      repeat' first | apply max_le | omega)
    st0 hst0_ok
  rcases hp1 : RAMProg.execFor 4 (tlOuter0.exec inp₁) n 0 st0 with ⟨st1, s1, m1⟩
  rw [hp1] at hL0; dsimp only at hL0
  rcases hL0 with ⟨hst1_ok, hs1, hm1⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs1
  have hs1_bd : n + n * (13 * k + 14) = n * (13 * k + 15) := by ring
  refine ⟨hst1_ok, by omega, hm1.trans (max_le hn_B le_rfl)⟩

private theorem tlPhase2_spec (isOV : Bool) (n k : ℕ) (A : Fin n → Fin k → Bool)
    (B : Fin k → Fin n → Bool) (inp₁ : RAMInput)
    (hB : ∀ (c : Fin k) (j : Fin n),
      inp₁.read 2 (if isOV then j.val * k + c.val else c.val * n + j.val) = if B c j then 1 else 0)
    (st1 : RAMState) (hst1_ok : tlBlkOk A B n st1) :
    let WB := max (2 * n * k + 20) (2 * (2 * n + k) + 20)
    let (st2, s2, m2) := RAMProg.execFor 4 ((tlOuter1 isOV).exec inp₁) k 0 st1
    tlBlkOk A B (n + k) st2 ∧ s2 ≤ k * (13 * n + 17) ∧ m2 ≤ WB := by
  set N := 2 * n + k
  set WB := max (2 * n * k + 20) (2 * N + 20)
  have h2nk_B : 2 * n * k + 20 ≤ WB := le_max_left _ _
  have h2N_B : 2 * N + 20 ≤ WB := le_max_right _ _
  have h2nk : 2 * n * k = 2 * (n * k) := by ring
  have hnk_B : n * k ≤ WB := by omega
  have hn_B : n ≤ WB := by omega
  have hk_B : k ≤ WB := by omega
  let inner1 : RAMProg := RAMProg.seqList
    [ .readIn 6 2 (if isOV then
        .binOp .add (.binOp .mul (.reg 5) (.reg 1)) (.reg 4)
      else
        .binOp .add (.binOp .mul (.reg 4) (.reg 0)) (.reg 5))
    , .ite (.reg 6)
        (RAMProg.seqList
          [ .store (.lit 12) (.reg 3) (.binOp .add (.binOp .add (.reg 0) (.reg 1)) (.reg 5))
          , .assign 3 (.binOp .add (.reg 3) (.lit 1))
          ])
        .skip
    ]
  have hL1 := RAMProg.execFor_inv 4 ((tlOuter1 isOV).exec inp₁) k
    (fun c s ↦ tlBlkOk A B (n + c) s) (fun _ ↦ 13 * n + 16) WB
    (fun c hc s hs ↦ by
      have hcur_bd : s.regs 3 + (tlAdjList A B (n + c)).length ≤ 2 * n * k := by
        rw [hs.2.2.2.1, ← Finset.sum_range_succ]
        exact tlSum_prefix_le A B (by omega)
      set cur0 := s.regs 3
      set sA := (((s.setReg 4 c).setReg 7 (n + c)).setMem 11 (2 * (n + c)) cur0).setMem
        11 (2 * (n + c) + 1) cur0
      let pref : ℕ → List ℕ := fun j ↦
        (((List.finRange n).take j).filter (fun t ↦ B ⟨c, hc⟩ t)).map (fun t ↦ n + k + t.val)
      have hpref_len : ∀ j ≤ n, (pref j).length ≤ (tlAdjList A B (n + c)).length := by
        intro j hj
        rcases List.take_prefix j (List.finRange n) with ⟨rest, hrest⟩
        have hadj : tlAdjList A B (n + c) =
            ((List.finRange n).filter (fun t ↦ B ⟨c, hc⟩ t)).map (fun t ↦ n + k + t.val) := by
          dsimp only [tlAdjList]
          rw [dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_left_of_eq_true (eq_true (by omega))]
          simp
        rw [hadj, ← hrest, List.filter_append, List.map_append, List.length_append]
        exact Nat.le_add_right _ _
      let InvI : ℕ → RAMState → Prop := fun j st ↦
        st.regs 0 = n ∧ st.regs 1 = k ∧ st.regs 2 = N ∧ st.regs 4 = c ∧
        (∀ r ≥ 20, st.regs r = 0) ∧
        (∀ b, b ≠ 12 → ∀ a, st.mem b a = sA.mem b a) ∧
        (∀ a < cur0, st.mem 12 a = s.mem 12 a) ∧
        st.regs 3 = cur0 + (pref j).length ∧
        (∀ idx (hidx : idx < (pref j).length), st.mem 12 (cur0 + idx) = (pref j)[idx]) ∧
        (∀ a ≥ st.regs 3, st.mem 12 a = 0)
      have hIn := RAMProg.execFor_inv 5 (inner1.exec inp₁) n InvI (fun _ ↦ 12) WB
        (fun j hj st hst ↦ by
          rcases hst with ⟨i0, i1, i2, i4, i20, ioth, im12p, i3, im12c, im12z⟩
          have hreadB : inp₁.read 2 (if isOV then j * k + c else c * n + j) =
              if B ⟨c, hc⟩ ⟨j, hj⟩ then 1 else 0 := hB ⟨c, hc⟩ ⟨j, hj⟩
          have hidx_le : (if isOV then j * k + c else c * n + j) ≤ n * k := by
            cases isOV
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have h1 : c * n + j < k * n := by
                calc c * n + j < c * n + n := by omega
                  _ = (c + 1) * n := by ring
                  _ ≤ k * n := Nat.mul_le_mul_right n hc
              rw [Nat.mul_comm k n] at h1; omega
            · simp only [↓reduceIte]
              have h1 : j * k + c < n * k := by
                calc j * k + c < j * k + k := by omega
                  _ = (j + 1) * k := by ring
                  _ ≤ n * k := Nat.mul_le_mul_right k hj
              omega
          have hmul_le : (if isOV then j * k else c * n) ≤ n * k := by
            cases isOV
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Nat.mul_comm n k]; exact Nat.mul_le_mul_right n hc.le
            · simp only [↓reduceIte]; exact Nat.mul_le_mul_right k hj.le
          have hcur_le : cur0 + (pref j).length ≤ 2 * n * k := by
            have := hpref_len j hj.le; omega
          have hpref_succ : pref (j + 1) =
              if B ⟨c, hc⟩ ⟨j, hj⟩ = true then pref j ++ [n + k + j] else pref j := by
            dsimp only [pref]
            rw [take_succ_finRange hj, List.filter_append, List.filter_cons, List.filter_nil]
            cases hBj : B ⟨c, hc⟩ ⟨j, hj⟩ <;> simp
          have haddr_ev :
              (if isOV then RAMExpr.binOp .add (.binOp .mul (.reg 5) (.reg 1)) (.reg 4)
               else RAMExpr.binOp .add (.binOp .mul (.reg 4) (.reg 0)) (.reg 5)).eval inp₁
                (st.setReg 5 j).regs = (if isOV then j * k + c else c * n + j) := by
            cases isOV
            · simp [i0, i4]
            · simp [i1, i4]
          have haddr_ops :
              (if isOV then RAMExpr.binOp .add (.binOp .mul (.reg 5) (.reg 1)) (.reg 4)
               else RAMExpr.binOp .add (.binOp .mul (.reg 4) (.reg 0)) (.reg 5)).ops = 2 := by
            cases isOV <;> rfl
          have haddr_mv :
              (if isOV then RAMExpr.binOp .add (.binOp .mul (.reg 5) (.reg 1)) (.reg 4)
               else RAMExpr.binOp .add (.binOp .mul (.reg 4) (.reg 0)) (.reg 5)).maxVal inp₁
                (st.setReg 5 j).regs ≤ WB := by
            cases isOV
            · simp only [Bool.false_eq_true, ↓reduceIte] at hidx_le hmul_le ⊢
              simp only [RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp, RAMExpr.eval_reg,
                RAMExpr.eval_binOp, RAMBinOp.eval_def, RAMState.setReg_regs_self,
                RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 5),
                RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 5), i0, i4]
              clear * - hidx_le hmul_le hj hc hnk_B hn_B hk_B
              repeat' first | apply max_le | omega
            · simp only [↓reduceIte] at hidx_le hmul_le ⊢
              simp only [RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp, RAMExpr.eval_reg,
                RAMExpr.eval_binOp, RAMBinOp.eval_def, RAMState.setReg_regs_self,
                RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 5),
                RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 5), i1, i4]
              clear * - hidx_le hmul_le hj hc hnk_B hn_B hk_B
              repeat' first | apply max_le | omega
          dsimp [-ne_eq, inner1, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          rw [haddr_ev, haddr_ops, hreadB]
          cases hBj : B ⟨c, hc⟩ ⟨j, hj⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, RAMState.setReg_regs_self, ne_eq,
              not_true_eq_false]
            dsimp only [InvI]
            rw [hpref_succ]; simp only [hBj, Bool.false_eq_true, ↓reduceIte]
            refine ⟨⟨by simp [i0], by simp [i1], by simp [i2], by simp [i4],
              fun r hr ↦ by simp [RAMState.setReg_eq, show r ≠ 6 by omega, show r ≠ 5 by omega,
                i20 r hr],
              fun b hb a ↦ by simp [ioth b hb a], fun a ha ↦ by simp [im12p a ha],
              by simp [i3], fun idx hidx ↦ by simpa using im12c idx hidx,
              fun a ha ↦ by simp [im12z a (by simpa using ha)]⟩,
              by omega, max_le (max_le haddr_mv (Nat.zero_le _)) (by omega)⟩
          · simp only [↓reduceIte, RAMState.setReg_regs_self, ne_eq, one_ne_zero,
              not_false_eq_true,
              RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 6),
              RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 5),
              RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 6),
              RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 5),
              RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 6),
              RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 5),
              RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 6), i0, i1, i3]
            dsimp only [InvI]
            rw [hpref_succ]; simp only [hBj, ↓reduceIte]
            refine ⟨⟨by simp [i0], by simp [i1], by simp [i2], by simp [i4],
              fun r hr ↦ by simp [RAMState.setReg_eq, show r ≠ 3 by omega, show r ≠ 6 by omega,
                show r ≠ 5 by omega, i20 r hr],
              fun b hb a ↦ by simp [RAMState.setMem_eq, hb, ioth b hb a],
              fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ cur0 + (pref j).length by omega,
                im12p a ha],
              by simp [List.length_append]; omega, ?_,
              fun a ha ↦ by
                simp only [RAMState.setReg_regs_self] at ha
                simp [RAMState.setMem_eq, show a ≠ cur0 + (pref j).length by omega,
                  im12z a (by omega)]⟩,
              by omega, ?_⟩
            · intro idx hidx
              rw [List.length_append, List.length_singleton] at hidx
              rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
              · rw [List.getElem_append_left hlt]
                simp [RAMState.setMem_eq, show idx ≠ (pref j).length by omega, im12c idx hlt]
              · simp [RAMState.setMem_eq]
            · clear * - haddr_mv hcur_le hj hn_B hk_B h2N_B h2nk_B
              repeat' first | apply max_le | exact haddr_mv | omega)
        sA ⟨by simp [sA, hs.1], by simp [sA, hs.2.1], by simp [sA, hs.2.2.1, N], by simp [sA],
          fun r hr ↦ by simp [sA, RAMState.setReg_eq, show r ≠ 7 by omega, show r ≠ 4 by omega,
            hs.2.2.2.2.1 r hr],
          fun _ _ _ ↦ rfl, fun a _ ↦ by simp [sA, RAMState.setMem_eq],
          by simp [sA, pref, cur0], fun _ h ↦ by simp [pref] at h,
          fun a ha ↦ by simp [sA, RAMState.setMem_eq,
            hs.2.2.2.2.2.2.2.1 a (by simpa [sA] using ha)]⟩
      rcases hpI : RAMProg.execFor 5 (inner1.exec inp₁) n 0 sA with ⟨sB, sI, mI⟩
      rw [hpI] at hIn; dsimp only at hIn
      rcases hIn with ⟨⟨b0, b1, b2, _, b20, both, bm12p, b3, bm12c, bm12z⟩, hsI, hmI⟩
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsI
      have hpref_n : pref n = tlAdjList A B (n + c) := by
        dsimp only [pref, tlAdjList]
        rw [dite_eq_right_of_eq_false (eq_false (by omega)),
          dite_eq_left_of_eq_true (eq_true (by omega)), List.take_of_length_le (by simp)]
        simp
      rw [hpref_n] at b3 bm12c
      dsimp [-ne_eq, tlOuter1, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 4),
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 7),
        RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 4),
        RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 7), hs.1]
      dsimp only [inner1, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton] at hpI
      rw [show (((s.setReg 4 c).setReg 7 (n + c)).setMem 11 (2 * (n + c)) cur0).setMem 11
          (2 * (n + c) + 1) cur0 = sA from rfl, hpI]
      dsimp only
      have hadd : n + (c + 1) = (n + c) + 1 := by omega
      rw [hadd]
      refine ⟨tlBlk_step A B (n + c) s sB hs b0 b1 b2 b3 b20
        (fun b hb1 hb2 a ↦ by
          rw [both b hb2 a]; simp [sA, RAMState.setMem_eq, hb1, hs.2.2.2.2.2.1 b hb1 hb2 a])
        (fun a _ ↦ by
          rw [both 11 (by decide) a]
          simp [sA, RAMState.setMem_eq, show a ≠ 2 * (n + c) + 1 by omega,
            show a ≠ 2 * (n + c) by omega])
        (by rw [both 11 (by decide) (2 * (n + c))]; simp [sA, RAMState.setMem_eq, cur0])
        (by rw [both 11 (by decide) (2 * (n + c) + 1)]; simp [sA, RAMState.setMem_eq, cur0])
        (fun a ha ↦ by
          rw [both 11 (by decide) a]
          simp [sA, RAMState.setMem_eq, show a ≠ 2 * (n + c) + 1 by omega,
            show a ≠ 2 * (n + c) by omega, hs.2.2.2.2.2.2.1 a (by omega)])
        bm12p bm12c bm12z, by omega, ?_⟩
      have hcur0_le : cur0 ≤ 2 * n * k := by omega
      clear * - hmI hcur0_le hc h2N_B hn_B h2nk_B
      repeat' first | apply max_le | omega)
    st1 hst1_ok
  rcases hp2 : RAMProg.execFor 4 ((tlOuter1 isOV).exec inp₁) k 0 st1 with ⟨st2, s2, m2⟩
  rw [hp2] at hL1; dsimp only at hL1
  rcases hL1 with ⟨hst2_ok, hs2, hm2⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs2
  have hs2_bd : k + k * (13 * n + 16) = k * (13 * n + 17) := by ring
  refine ⟨hst2_ok, by omega, hm2.trans (max_le hk_B le_rfl)⟩

private theorem tlPhase3_spec (n k : ℕ) (A : Fin n → Fin k → Bool) (B : Fin k → Fin n → Bool)
    (inp₁ : RAMInput) (st2 : RAMState) (hst2_ok : tlBlkOk A B (n + k) st2) :
    let WB := max (2 * n * k + 20) (2 * (2 * n + k) + 20)
    let (st3, s3, m3) := RAMProg.execFor 4 (tlOuter2.exec inp₁) n 0 st2
    tlBlkOk A B (2 * n + k) st3 ∧ s3 ≤ 15 * n ∧ m3 ≤ WB := by
  set N := 2 * n + k
  set WB := max (2 * n * k + 20) (2 * N + 20)
  have h2nk_B : 2 * n * k + 20 ≤ WB := le_max_left _ _
  have h2N_B : 2 * N + 20 ≤ WB := le_max_right _ _
  have hn_B : n ≤ WB := by omega
  have hL2 := RAMProg.execFor_inv 4 (tlOuter2.exec inp₁) n (fun j s ↦ tlBlkOk A B (n + k + j) s)
    (fun _ ↦ 14) WB
    (fun j hj s hs ↦ by
      have hadj_nil : tlAdjList A B (n + k + j) = [] := by
        dsimp only [tlAdjList]
        rw [dite_eq_right_of_eq_false (eq_false (by omega)),
          dite_eq_right_of_eq_false (eq_false (by omega))]
      have hcur_le : s.regs 3 ≤ 2 * n * k := by
        rw [hs.2.2.2.1]; exact tlSum_prefix_le A B (by omega)
      dsimp [-ne_eq, tlOuter2, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 4),
        RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 4),
        RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 4),
        RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 7), hs.1, hs.2.1]
      have hadd : n + k + (j + 1) = (n + k + j) + 1 := by omega
      rw [hadd]
      refine ⟨tlBlk_step A B (n + k + j) s _ hs
        (by simp [hs.1]) (by simp [hs.2.1]) (by simp [hs.2.2.1])
        (by simp [hadj_nil])
        (fun r hr ↦ by simp [RAMState.setReg_eq, show r ≠ 7 by omega, show r ≠ 4 by omega,
          hs.2.2.2.2.1 r hr])
        (fun b hb1 hb2 a ↦ by simp [RAMState.setMem_eq, hb1, hs.2.2.2.2.2.1 b hb1 hb2 a])
        (fun a _ ↦ by simp [RAMState.setMem_eq, show a ≠ 2 * (n + k + j) + 1 by omega,
          show a ≠ 2 * (n + k + j) by omega])
        (by simp [RAMState.setMem_eq])
        (by simp [RAMState.setMem_eq])
        (fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ 2 * (n + k + j) + 1 by omega,
          show a ≠ 2 * (n + k + j) by omega, hs.2.2.2.2.2.2.1 a (by omega)])
        (fun a _ ↦ by simp [RAMState.setMem_eq])
        (fun _ h ↦ by simp [hadj_nil] at h)
        (fun a ha ↦ by simp [RAMState.setMem_eq, hs.2.2.2.2.2.2.2.1 a (by simpa using ha)]),
        by omega, ?_⟩
      clear * - hcur_le hj h2N_B h2nk_B
      repeat' first | apply max_le | omega)
    st2 hst2_ok
  rcases hp3 : RAMProg.execFor 4 (tlOuter2.exec inp₁) n 0 st2 with ⟨st3, s3, m3⟩
  rw [hp3] at hL2; dsimp only at hL2
  rcases hL2 with ⟨hst3_ok, hs3, hm3⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs3
  have hN_eq : n + k + n = N := by omega
  rw [hN_eq] at hst3_ok
  exact ⟨hst3_ok, by omega, hm3.trans (max_le hn_B le_rfl)⟩

theorem threeLayerPrep_spec (isOV : Bool) (n k : ℕ) (A : Fin n → Fin k → Bool)
    (B : Fin k → Fin n → Bool) (inp₁ : RAMInput)
    (hn : inp₁.read 0 0 = n)
    (hk : isOV = true → inp₁.read 0 1 = k)
    (hkn : isOV = false → k = n)
    (hA : ∀ (i : Fin n) (c : Fin k), inp₁.read 1 (i.val * k + c.val) = if A i c then 1 else 0)
    (hB : ∀ (c : Fin k) (j : Fin n),
      inp₁.read 2 (if isOV then j.val * k + c.val else c.val * n + j.val) = if B c j then 1 else 0)
    (hn_bd : n ≤ inp₁.baseBound) (hk_bd : k ≤ inp₁.baseBound)
    (hnk_bd : n * k ≤ inp₁.baseBound) :
    let D := threeLayerDB n k A B
    let inp₂ := encodeDBQuery (D, qTwoA)
    let (stP, sP, mP) := (threeLayerPrep isOV).exec inp₁ .init
    stP.regs 0 = n ∧ stP.regs 1 = k ∧ stP.regs 2 = 2 * n + k ∧
    (∀ r, stP.regs (40 + r) = 0) ∧
    (∀ a, stP.mem 0 a = 0) ∧
    (∀ b a, 400 ≤ b → stP.mem b a = 0) ∧
    (∀ b, stP.regs (tlLenReg b) = inp₂.bankLen b) ∧
    (∀ b a, stP.mem (stP.regs (tlBankReg b)) a = inp₂.read b a) ∧
    (∀ b, stP.regs (tlBankReg b) < 400) ∧
    (∀ b, stP.regs (tlBankReg b) ≤ 20 + inp₂.baseBound) ∧
    sP ≤ 30 * n * k + 35 * n + 20 * k + 60 ∧
    mP ≤ (inp₁.baseBound + sP + 2) ^ 2 ∧
    inp₂.baseBound + 2 ≤ (inp₁.baseBound + sP + 2) ^ 2 := by
  set D := threeLayerDB n k A B
  set inp₂ := encodeDBQuery (D, qTwoA)
  set N := 2 * n + k
  set E := D.toGraphDB.edges.card
  set WB := max (2 * n * k + 20) (2 * N + 20)
  have h2nk : 2 * n * k = 2 * (n * k) := by ring
  have hsum_all_eq : ∑ v ∈ Finset.range N, (tlAdjList A B v).length = E := tlSum_all_eq A B
  have hE_le : E ≤ 2 * n * k := threeLayerDB_card_edges_le n k A B
  -- Phase 0: initialization
  set st0 : RAMState := (((RAMState.init.setReg 0 n).setReg 1 k).setReg 2 N).setReg 3 0
  let initProg : RAMProg := RAMProg.seqList
    [ .readIn 0 0 (.lit 0)
    , if isOV then .readIn 1 0 (.lit 1) else .assign 1 (.reg 0)
    , .assign 2 (.binOp .add (.binOp .mul (.lit 2) (.reg 0)) (.reg 1))
    , .assign 3 (.lit 0)
    ]
  have hinit : ∃ s0 m0, initProg.exec inp₁ .init = (st0, s0, m0) ∧ s0 ≤ 8 ∧ m0 ≤ WB := by
    cases isOV with
    | false =>
      have hkn' : k = n := hkn rfl
      dsimp [-ne_eq, initProg, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [hn, RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 1)]
      refine ⟨_, _, Prod.ext ?_ (Prod.ext rfl rfl), by omega, ?_⟩
      · simp [st0, N, hkn']
      · have h2N_B : 2 * N + 20 ≤ WB := le_max_right _ _
        clear * - h2N_B; repeat' first | apply max_le | omega
    | true =>
      have hk' : inp₁.read 0 1 = k := hk rfl
      dsimp [-ne_eq, initProg, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [hn, hk', RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 1)]
      refine ⟨_, _, Prod.ext rfl (Prod.ext rfl rfl), by omega, ?_⟩
      have h2N_B : 2 * N + 20 ≤ WB := le_max_right _ _
      clear * - h2N_B; repeat' first | apply max_le | omega
  rcases hinit with ⟨s0, m0, hp0, hs0, hm0⟩
  have hst0_ok : tlBlkOk A B 0 st0 := by
    refine ⟨by simp [st0], by simp [st0], by simp [st0, N], by simp [st0],
      fun r hr ↦ by simp [st0, RAMState.setReg_eq, show r ≠ 3 by omega, show r ≠ 2 by omega,
        show r ≠ 1 by omega, show r ≠ 0 by omega, RAMState.init_eq],
      fun _ _ _ _ ↦ by simp [st0, RAMState.init_eq],
      fun _ _ ↦ by simp [st0, RAMState.init_eq],
      fun _ _ ↦ by simp [st0, RAMState.init_eq],
      fun h ↦ by omega, fun _ h ↦ by omega⟩
  have hP1 := tlPhase1_spec n k A B inp₁ hA st0 hst0_ok
  rcases hp1 : RAMProg.execFor 4 (tlOuter0.exec inp₁) n 0 st0 with ⟨st1, s1, m1⟩
  rw [hp1] at hP1; dsimp only at hP1
  rcases hP1 with ⟨hst1_ok, hs1, hm1⟩
  have hP2 := tlPhase2_spec isOV n k A B inp₁ hB st1 hst1_ok
  rcases hp2 : RAMProg.execFor 4 ((tlOuter1 isOV).exec inp₁) k 0 st1 with ⟨st2, s2, m2⟩
  rw [hp2] at hP2; dsimp only at hP2
  rcases hP2 with ⟨hst2_ok, hs2, hm2⟩
  have hP3 := tlPhase3_spec n k A B inp₁ st2 hst2_ok
  rcases hp3 : RAMProg.execFor 4 (tlOuter2.exec inp₁) n 0 st2 with ⟨st3, s3, m3⟩
  rw [hp3] at hP3; dsimp only at hP3
  rcases hP3 with ⟨hst3_ok, hs3, hm3⟩
  have hst3_r3 : st3.regs 3 = E := by rw [hst3_ok.2.2.2.1, hsum_all_eq]
  -- Phase 4: finalize offsets, metadata, query tokens, and interface registers
  let finProg : RAMProg := RAMProg.seqList
    [ .store (.lit 11) (.binOp .mul (.lit 2) (.reg 2)) (.reg 3)
    , .store (.lit 10) (.lit 0) (.reg 2)
    , .store (.lit 10) (.lit 1) (.lit 2)
    , .store (.lit 10) (.lit 2) (.reg 3)
    , .store (.lit 13) (.lit 0) (.lit 3)
    , .store (.lit 13) (.lit 1) (.lit 1)
    , .store (.lit 13) (.lit 2) (.lit 1)
    , .assign 30 (.lit 3)
    , .assign 31 (.binOp .add (.binOp .mul (.lit 2) (.reg 2)) (.lit 1))
    , .assign 32 (.reg 3)
    , .assign 33 (.lit 3)
    , .assign 38 (.lit 0)
    , .assign 34 (.lit 10)
    , .assign 35 (.lit 11)
    , .assign 36 (.lit 12)
    , .assign 37 (.lit 13)
    , .assign 39 (.lit 14)
    ]
  set stF : RAMState :=
    ((((((((((((((((st3.setMem 11 (2 * N) E).setMem 10 0 N).setMem 10 1 2).setMem 10 2 E).setMem
      13 0 3).setMem 13 1 1).setMem 13 2 1).setReg 30 3).setReg 31 (2 * N + 1)).setReg
      32 E).setReg 33 3).setReg 38 0).setReg 34 10).setReg 35 11).setReg 36 12).setReg
      37 13).setReg 39 14
  have hfin : ∃ sF mF, finProg.exec inp₁ st3 = (stF, sF, mF) ∧ sF ≤ 25 ∧ mF ≤ WB := by
    dsimp [-ne_eq, finProg, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setMem_regs,
      RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 30),
      RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 31),
      RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 30),
      hst3_ok.2.2.1, hst3_r3]
    refine ⟨_, _, Prod.ext rfl (Prod.ext rfl rfl), by omega, ?_⟩
    have h2N_B : 2 * N + 20 ≤ WB := le_max_right _ _
    have h2nk_B : 2 * n * k + 20 ≤ WB := le_max_left _ _
    clear * - h2N_B h2nk_B hE_le
    repeat' first | apply max_le | omega
  rcases hfin with ⟨sF, mF, hpF, hsF, hmF⟩
  have hrun : (threeLayerPrep isOV).exec inp₁ .init =
      (stF, s0 + (1 + s1) + (1 + s2) + (1 + s3) + sF,
        max m0 (max (max n m1) (max (max k m2) (max (max n m3) mF)))) := by
    have hseq_assoc : ∀ p₁ p₂ p₃ st,
        ((RAMProg.seq p₁ p₂).seq p₃).exec inp₁ st =
          (RAMProg.seq p₁ (RAMProg.seq p₂ p₃)).exec inp₁ st := fun p₁ p₂ p₃ st ↦ by
      simp [Nat.add_assoc, max_assoc]
    have hseq_r : ∀ p₁ p₂ q₂ st, (∀ s, p₂.exec inp₁ s = q₂.exec inp₁ s) →
        (RAMProg.seq p₁ p₂).exec inp₁ st = (RAMProg.seq p₁ q₂).exec inp₁ st := by
      intro p₁ p₂ q₂ st h; simp [h]
    have hsplit_exec : (threeLayerPrep isOV).exec inp₁ .init =
        (RAMProg.seq initProg
          (RAMProg.seq (.forRange 4 (.reg 0) tlOuter0)
            (RAMProg.seq (.forRange 4 (.reg 1) (tlOuter1 isOV))
              (RAMProg.seq (.forRange 4 (.reg 0) tlOuter2) finProg)))).exec inp₁ .init := by
      cases isOV <;>
      · symm
        dsimp only [threeLayerPrep, initProg, tlOuter0, tlOuter1, tlOuter2,
          RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
        rw [hseq_assoc]
        exact hseq_r _ _ _ _ fun s₁ ↦ by
          rw [hseq_assoc]
          exact hseq_r _ _ _ _ fun s₂ ↦ hseq_assoc _ _ _ s₂
    rw [hsplit_exec]
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hp0]; dsimp only
    rw [show st0.regs 0 = n from by simp [st0], hp1]; dsimp only
    rw [hst1_ok.2.1, hp2]; dsimp only
    rw [hst2_ok.1, hp3]; dsimp only
    rw [hpF]; dsimp only
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp only; omega
    · simp only [max_assoc]
  rw [hrun]; dsimp only
  have hK : Fintype.card (Fin 1) + 1 = 2 := by decide
  have hspecD := encodeAdjGraph_spec D.toAdjSigmaGraph
  have hE_def : D.toAdjSigmaGraph.toSigmaGraph.edges.card = E := rfl
  have hr_lt3 : ∀ b < 3, ∀ a, inp₂.read b a = (encodeAdjGraph D.toAdjSigmaGraph).read b a :=
    fun b hb a ↦ by
      dsimp only [RAMInput.read_eq]
      simp [inp₂, encodeDBQuery_eq, encodeAdjGraph_eq, hb, show b < 4 by omega]
  have hcsr : (∀ i ≤ 2 * N, stF.mem 11 i = (encodeAdjGraph D.toAdjSigmaGraph).read 1 i) ∧
      (∀ p < E, stF.mem 12 p = (encodeAdjGraph D.toAdjSigmaGraph).read 2 p) := by
    have h11_eq : ∀ i, stF.mem 11 i = if i = 2 * N then E else st3.mem 11 i := fun i ↦ by
      simp [stF, RAMState.setMem_eq]
    have h12_eq : ∀ p, stF.mem 12 p = st3.mem 12 p := fun p ↦ by simp [stF, RAMState.setMem_eq]
    have hres := csrLists_eq_of_blocks D.toAdjSigmaGraph (stF.mem 11) (stF.mem 12)
      (by
        rw [h11_eq 0]
        by_cases hN0 : N = 0
        · simp only [hN0, Nat.mul_zero, ↓reduceIte]
          have : E = 0 := by rw [← hsum_all_eq, hN0]; simp
          exact this
        · simp only [show (0 : ℕ) ≠ 2 * N by omega, ↓reduceIte]
          exact hst3_ok.2.2.2.2.2.2.2.2.1 (by omega))
      (fun u c ↦ by
        dsimp only
        rw [threeLayer_csr_step_aux A B u c]
        have huN : u.val < N := u.isLt
        have hstep := hst3_ok.2.2.2.2.2.2.2.2.2 u.val huN
        dsimp only at hstep
        have hc_lt : c.val < 2 := by simpa [hK] using c.isLt
        rcases (by omega : c.val = 0 ∨ c.val = 1) with hc0 | hc1
        · simp only [hK, hc0, Nat.add_zero, ↓reduceIte, List.length_nil]
          rw [h11_eq (u.val * 2 + 1), h11_eq (u.val * 2), show u.val * 2 = 2 * u.val by ring]
          simp only [show 2 * u.val + 1 ≠ 2 * N by omega, show 2 * u.val ≠ 2 * N by omega,
            ↓reduceIte]
          exact ⟨hstep.1, fun _ h ↦ by omega⟩
        · simp only [hK, hc1, one_ne_zero, ↓reduceIte]
          have hadj_eq : tlAdjList A B u.val =
              (if h0 : u.val < n then
                ((List.finRange k).filter (fun t ↦ A ⟨u.val, h0⟩ t)).map (fun t ↦ n + t.val)
              else if h1 : u.val < n + k then
                ((List.finRange n).filter (fun t ↦ B ⟨u.val - n, by omega⟩ t)).map
                  (fun t ↦ n + k + t.val)
              else []) := rfl
          rw [← hadj_eq, h11_eq (u.val * 2 + 1), h11_eq (u.val * 2 + 1 + 1)]
          simp only [show u.val * 2 + 1 = 2 * u.val + 1 by ring,
            show ¬(2 * u.val + 1 = 2 * N) by omega, ↓reduceIte]
          by_cases hlast : u.val + 1 < N
          · have hlast' : u.val + 1 < 2 * n + k := hlast
            rw [show 2 * u.val + 1 + 1 = 2 * (u.val + 1) by ring]
            simp only [show 2 * (u.val + 1) ≠ 2 * N by omega, ↓reduceIte]
            simp only [hlast', ↓reduceIte] at hstep
            exact ⟨hstep.2.1, fun idx hidx ↦ by rw [h12_eq]; exact hstep.2.2 idx hidx⟩
          · have hlast' : ¬ (u.val + 1 < 2 * n + k) := hlast
            simp only [show 2 * u.val + 1 + 1 = 2 * N by omega, ↓reduceIte]
            simp only [hlast', ↓reduceIte] at hstep
            rw [hst3_r3] at hstep
            exact ⟨hstep.2.1, fun idx hidx ↦ by rw [h12_eq]; exact hstep.2.2 idx hidx⟩)
    exact ⟨fun i hi ↦ hres.1 i (by simpa [D, threeLayerDB, hK, N, Nat.mul_comm] using hi),
      fun p hp ↦ hres.2 p hp⟩
  have hsteps_le :
      s0 + (1 + s1) + (1 + s2) + (1 + s3) + sF ≤ 30 * n * k + 35 * n + 20 * k + 60 := by
    have h1 : n * (13 * k + 15) = 13 * (n * k) + 15 * n := by ring
    have h2 : k * (13 * n + 17) = 13 * (n * k) + 17 * k := by ring
    have h3 : 30 * n * k = 30 * (n * k) := by ring
    omega
  set sTot := s0 + (1 + s1) + (1 + s2) + (1 + s3) + sF
  have hsTot_ge : 2 ≤ sTot := by omega
  have hbase_ge : 2 ≤ inp₁.baseBound := inp₁.two_le_baseBound
  set Z := inp₁.baseBound + sTot + 2
  have hZ6 : 6 ≤ Z := by omega
  have hZ2_ge : 6 * Z ≤ Z ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right Z hZ6
  have hZ2_ge36 : 36 ≤ Z ^ 2 := by nlinarith
  have hWB_Z2 : WB ≤ Z ^ 2 := by
    have hnk_Z : n * k ≤ Z := by omega
    have hN_Z : N ≤ 3 * Z := by omega
    repeat' first | apply max_le | omega
  refine ⟨by simp [stF, hst3_ok.1], by simp [stF, hst3_ok.2.1], by simp [stF, hst3_ok.2.2.1, N],
    fun r ↦ by
      simp [stF, RAMState.setReg_eq, show 40 + r ≠ 39 by omega, show 40 + r ≠ 37 by omega,
        show 40 + r ≠ 36 by omega, show 40 + r ≠ 35 by omega, show 40 + r ≠ 34 by omega,
        show 40 + r ≠ 38 by omega, show 40 + r ≠ 33 by omega, show 40 + r ≠ 32 by omega,
        show 40 + r ≠ 31 by omega, show 40 + r ≠ 30 by omega,
        hst3_ok.2.2.2.2.1 (40 + r) (by omega)],
    fun a ↦ by simp [stF, RAMState.setMem_eq, hst3_ok.2.2.2.2.2.1 0 (by decide) (by decide) a],
    fun b a hb ↦ by
      simp [stF, RAMState.setMem_eq, show b ≠ 13 by omega, show b ≠ 10 by omega,
        show b ≠ 11 by omega, hst3_ok.2.2.2.2.2.1 b (by omega) (by omega) a],
    fun b ↦ ?_, fun b a ↦ ?_, fun b ↦ ?_, fun b ↦ ?_, hsteps_le, ?_, ?_⟩
  · dsimp only [tlLenReg]
    by_cases hb0 : b = 0
    · subst hb0; simp [stF, encodeDBQuery_eq, encodeAdjGraph_eq]
    · by_cases hb1 : b = 1
      · subst hb1
        have hlen1 : inp₂.bankLen 1 = 2 * N + 1 := by
          have : inp₂.bankLen 1 = (encodeAdjGraph D.toAdjSigmaGraph).bankLen 1 := by
            simp [inp₂, encodeDBQuery_eq, encodeAdjGraph_eq]
          rw [this, hspecD.2.1, hK]
          change N * 2 + 1 = 2 * N + 1; omega
        change stF.regs (if (1 : ℕ) = 0 then 30 else 31) = inp₂.bankLen 1
        rw [hlen1]; simp [stF]
      · by_cases hb2 : b = 2
        · subst hb2
          have hlen2 : inp₂.bankLen 2 = E := by
            have : inp₂.bankLen 2 = (encodeAdjGraph D.toAdjSigmaGraph).bankLen 2 := by
              simp [inp₂, encodeDBQuery_eq, encodeAdjGraph_eq]
            rw [this, hspecD.2.2.1, hE_def]
          change stF.regs (if (2 : ℕ) = 0 then 30 else if (2 : ℕ) = 1 then 31 else 32) =
            inp₂.bankLen 2
          rw [hlen2]; simp [stF]
        · by_cases hb3 : b = 3
          · subst hb3; simp [stF, encodeDBQuery_eq, qTwoA_toPrefixTokens]
          · simp [stF, encodeDBQuery_eq, RAMInput.bankLen_eq, hb0, hb1, hb2, hb3,
              show ¬ b < 4 by omega]
  · dsimp only [tlBankReg]
    by_cases hb0 : b = 0
    · subst hb0
      simp only [↓reduceIte, show stF.regs 34 = 10 from by simp [stF]]
      rw [hr_lt3 0 (by omega) a]
      by_cases ha0 : a = 0
      · subst ha0
        rw [hspecD.2.2.2.1]; simp [stF, RAMState.setMem_eq, N, D, threeLayerDB]
      · by_cases ha1 : a = 1
        · subst ha1; simp [stF, RAMState.setMem_eq, hspecD.2.2.2.2.1]
        · by_cases ha2 : a = 2
          · subst ha2; simp [stF, RAMState.setMem_eq, hspecD.2.2.2.2.2.1, hE_def]
          · have hge3 : ¬ a < (encodeAdjGraph D.toAdjSigmaGraph).len 0 := by
              have h0 : (encodeAdjGraph D.toAdjSigmaGraph).bankLen 0 = 3 := hspecD.1
              simp only [RAMInput.bankLen_eq,
                show (encodeAdjGraph D.toAdjSigmaGraph).numBanks = 3 from rfl,
                show (0 : ℕ) < 3 by decide, ↓reduceIte] at h0
              omega
            simp [stF, RAMState.setMem_eq, ha0, ha1, ha2,
              hst3_ok.2.2.2.2.2.1 10 (by decide) (by decide) a, RAMInput.read_eq, hge3]
    · by_cases hb1 : b = 1
      · subst hb1
        simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, show stF.regs 35 = 11 from by simp [stF]]
        rw [hr_lt3 1 (by omega) a]
        by_cases ha : a ≤ 2 * N
        · exact hcsr.1 a ha
        · have hge : ¬ a < (encodeAdjGraph D.toAdjSigmaGraph).len 1 := by
            have h1 : (encodeAdjGraph D.toAdjSigmaGraph).bankLen 1 = N * 2 + 1 := by
              rw [hspecD.2.1, hK]; rfl
            simp only [RAMInput.bankLen_eq,
              show (encodeAdjGraph D.toAdjSigmaGraph).numBanks = 3 from rfl,
              show (1 : ℕ) < 3 by decide, ↓reduceIte] at h1
            omega
          simp [stF, RAMState.setMem_eq, show a ≠ 2 * N by omega,
            hst3_ok.2.2.2.2.2.2.1 a (by omega), RAMInput.read_eq, hge]
      · by_cases hb2 : b = 2
        · subst hb2
          simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte,
            show stF.regs 36 = 12 from by simp [stF]]
          rw [hr_lt3 2 (by omega) a]
          by_cases ha : a < E
          · exact hcsr.2 a ha
          · have hge : ¬ a < (encodeAdjGraph D.toAdjSigmaGraph).len 2 := by
              have h2 : (encodeAdjGraph D.toAdjSigmaGraph).bankLen 2 = E := by
                rw [← hE_def]; exact hspecD.2.2.1
              simp only [RAMInput.bankLen_eq,
                show (encodeAdjGraph D.toAdjSigmaGraph).numBanks = 3 from rfl,
                show (2 : ℕ) < 3 by decide, ↓reduceIte] at h2
              omega
            simp [stF, RAMState.setMem_eq, hst3_ok.2.2.2.2.2.2.2.1 a (by omega),
              RAMInput.read_eq, hge]
        · by_cases hb3 : b = 3
          · subst hb3
            simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
              show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, show stF.regs 37 = 13 from by simp [stF]]
            by_cases ha0 : a = 0
            · subst ha0; simp [stF, RAMState.setMem_eq, encodeDBQuery_eq, qTwoA_toPrefixTokens]
            · by_cases ha1 : a = 1
              · subst ha1; simp [stF, RAMState.setMem_eq, encodeDBQuery_eq, qTwoA_toPrefixTokens]
              · by_cases ha2 : a = 2
                · subst ha2; simp [stF, RAMState.setMem_eq, encodeDBQuery_eq, qTwoA_toPrefixTokens]
                · simp [stF, RAMState.setMem_eq, ha0, ha1, ha2,
                    hst3_ok.2.2.2.2.2.1 13 (by decide) (by decide) a, encodeDBQuery_eq,
                    RAMInput.read_eq, qTwoA_toPrefixTokens, show ¬ a < 3 by omega]
          · simp only [hb0, hb1, hb2, hb3, ↓reduceIte, show stF.regs 39 = 14 from by simp [stF]]
            simp [stF, RAMState.setMem_eq, hst3_ok.2.2.2.2.2.1 14 (by decide) (by decide) a,
              encodeDBQuery_eq, RAMInput.read_eq, show ¬ b < 4 by omega]
  · dsimp only [tlBankReg]; split_ifs <;> simp [stF]
  · dsimp only [tlBankReg]; split_ifs <;> (simp [stF]; have := inp₂.two_le_baseBound; omega)
  · repeat' first
      | apply max_le | exact hm0.trans hWB_Z2 | exact hm1.trans hWB_Z2
      | exact hm2.trans hWB_Z2 | exact hm3.trans hWB_Z2
      | exact hmF.trans hWB_Z2 | omega
  · have hbd2 : inp₂.baseBound ≤ 3 * N + 2 * E + 12 := encodeDBQuery_qTwoA_baseBound_le D
    have h1 : 3 * N + 2 * E + 12 ≤ 4 * (n * k) + 6 * n + 3 * k + 12 := by omega
    have h2 : 4 * (n * k) + 6 * n + 3 * k + 14 ≤ 13 * inp₁.baseBound + 14 := by omega
    have hZ_big : 13 * inp₁.baseBound + 14 ≤ Z ^ 2 := by
      have hsF_ge : 17 ≤ sF := by
        dsimp [-ne_eq, finProg, RAMProg.exec_ite, RAMProg.exec_forRange,
          RAMProg.exec_whileFuel] at hpF
        have hEq := congrArg (fun x ↦ x.2.1) hpF
        dsimp only at hEq; omega
      have hZ20 : 20 ≤ Z := by omega
      have : 20 * Z ≤ Z ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right Z hZ20
      omega
    exact (by omega : inp₂.baseBound + 2 ≤ Z ^ 2)


theorem nat_pair_20_le_pow (b Z : ℕ) (hZ : 4 ≤ Z) :
    Nat.pair 20 b ≤ Z ^ (2 * b + 46) := by
  have hp : Nat.pair 20 b ≤ (20 + b + 1) * (20 + b + 1) := by
    rw [Nat.pair]
    split_ifs <;> nlinarith
  have h1 : ∀ m : ℕ, m ≤ 4 ^ m := fun m ↦ by
    induction m with
    | zero => omega
    | succ m ih =>
      have : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by omega)
      rw [pow_succ]; omega
  have hsq : (20 + b + 1) * (20 + b + 1) ≤ 4 ^ (2 * (20 + b + 1)) := by
    calc (20 + b + 1) * (20 + b + 1)
        ≤ 4 ^ (20 + b + 1) * 4 ^ (20 + b + 1) := Nat.mul_le_mul (h1 _) (h1 _)
      _ = 4 ^ (2 * (20 + b + 1)) := by rw [← pow_add]; congr 1; ring
  calc Nat.pair 20 b ≤ 4 ^ (2 * (20 + b + 1)) := hp.trans hsq
    _ ≤ Z ^ (2 * (20 + b + 1)) := Nat.pow_le_pow_left hZ _
    _ ≤ Z ^ (2 * b + 46) := Nat.pow_le_pow_right (by omega) (by omega)


end

end Papers.arxiv_2101_01945
