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

public import Papers.arxiv_2101_01945.EnumLowerDynamicTriPrep

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6 & Section 7.2 (Triangle Reduction from Dynamic Approximate RPQ Enumeration)

Constructs `triangleOfDynEnum E : WordRAM` reducing `Triangle` to any dynamic approximate RPQ
enumerator `E` over the unary alphabet `Fin 1` using `triBasePrep` and `dynEnumUndoCollect`:
1. Materializes `(triBaseDB G, qFiveA)` in `O(n²)` time and runs `E.prep`.
2. Loops `u = 0, ..., n - 1`: adds edges `(4n, 0, u)` and `(3n + u, 0, 4n + 1)`, runs
   `dynEnumUndoCollect E` with fuel `2` (restoring `E`'s persistent state bit-for-bit), sets
   `r30 := 1` whenever `r20 ≠ 0` (i.e., the emitted `q(D_{G,u})`-approximation is nonempty),
   and deletes `(3n + u, 0, 4n + 1)` and `(4n, 0, u)`.
3. Emits `r30` in output bank `0`, cell `0` (`len = 1`).
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Word-RAM Reduction `triangleOfDynEnum` -/

/-- Per-vertex loop body of `triangleOfDynEnum`: tests whether vertex `u = r33` belongs to a
triangle in `G` by inserting `(4n, 0, u)` and `(3n + u, 0, 4n + 1)`, probing `E` with undo log,
and deleting the two temporary edges. -/
@[expose] def triStepBody (E : RAMDynamicEnumerator) : RAMProg :=
  RAMProg.seqList
    [ dynEmbedUpdate E (.lit 0) (.reg 31) (.lit 0) (.reg 33)
    , .assign 35 (.binOp .add (.binOp .mul (.lit 3) (.reg 0)) (.reg 33))
    , dynEmbedUpdate E (.lit 0) (.reg 35) (.lit 0) (.reg 32)
    , .assign 19 (.lit 2)
    , dynEnumUndoCollect E
    , .ite (.reg 20) (.assign 30 (.lit 1)) .skip
    , dynEmbedUpdate E (.lit 1) (.reg 35) (.lit 0) (.reg 32)
    , dynEmbedUpdate E (.lit 1) (.reg 31) (.lit 0) (.reg 33) ]

/-- Word-RAM reduction from `Triangle` to a dynamic approximate RPQ enumerator `E`
(Theorems 6.3(2) & 7.6(2)). -/
@[expose] def triangleOfDynEnum (E : RAMDynamicEnumerator) : WordRAM where
  wExp := 6 * E.wExp + 4
  hwExp := by have := E.hwExp; omega
  outBanks := 1
  outLenReg := fun _ ↦ 34
  outBank := fun _ ↦ 12
  prog := RAMProg.seqList
    [ triBasePrep
    , dynEmbedProg E.prep
    , .forRange 33 (.reg 0) (triStepBody E)
    , .store (.lit 12) (.lit 0) (.reg 30)
    , .assign 34 (.lit 1) ]

/-! ### 2. `encodeTriangle` Base-Bound & Word-Bound Helpers -/

theorem encodeTriangle_baseBound_ge (G : TriangleInst) :
    G.n * G.n + 1 ≤ (encodeTriangle G).baseBound ∧ G.n ≤ (encodeTriangle G).baseBound := by
  have htw : (encodeTriangle G).totalWords = 1 + G.n * G.n := by
    simp [RAMInput.totalWords_eq, encodeTriangle_eq, Finset.sum_range_succ]
  have h1 : G.n * G.n + 1 ≤ (encodeTriangle G).baseBound := by
    have : (encodeTriangle G).totalWords ≤ (encodeTriangle G).baseBound :=
      (Nat.le_add_right _ _).trans (le_max_right 2 _)
    omega
  have h2 : G.n ≤ (encodeTriangle G).baseBound := by
    have h0 := encodeTriangle_read_0 G
    have := (encodeTriangle G).read_le_baseBound 0 0
    omega
  exact ⟨h1, h2⟩

private theorem tri_wordBound_helper (wE B_in T_tot itemsLen dMax B_ops t0 : ℕ)
    (hwE : 1 ≤ wE) (h28 : 28 ≤ T_tot)
    (hB : B_ops ≤ 18 * B_in + 30) (ht0 : t0 ≤ T_tot)
    (hi : itemsLen ≤ 1) (hd : dMax ≤ T_tot) :
    (max (max 15 (max B_ops ((B_ops + (t0 + (itemsLen + 2) * dMax) + 2) ^ wE)))
      (B_ops + 1) + 2) ^ 2 ≤
      (B_in + T_tot + 2) ^ (6 * wE + 4) := by
  set Z := B_in + T_tot + 2
  have hZ30 : 30 ≤ Z := by omega
  have hB_le : B_ops + 1 ≤ 20 * Z := by omega
  have hdZ : dMax ≤ Z := by omega
  have hmul : (itemsLen + 2) * dMax ≤ 3 * Z := by nlinarith
  have hinner : B_ops + (t0 + (itemsLen + 2) * dMax) + 2 ≤ Z ^ 3 := by
    have hsum : B_ops + (t0 + (itemsLen + 2) * dMax) + 2 ≤ 25 * Z := by omega
    have hZ2 : 25 * Z ≤ Z * Z := by nlinarith
    have hZ3 : Z * Z ≤ Z ^ 3 := by
      have : Z ^ 3 = Z * Z * Z := by ring
      nlinarith
    omega
  have hpow : (B_ops + (t0 + (itemsLen + 2) * dMax) + 2) ^ wE ≤ Z ^ (3 * wE) := by
    calc (B_ops + (t0 + (itemsLen + 2) * dMax) + 2) ^ wE
        ≤ (Z ^ 3) ^ wE := Nat.pow_le_pow_left hinner wE
      _ = Z ^ (3 * wE) := by rw [← Nat.pow_mul]
  have hZ2_pow : Z ^ 2 ≤ Z ^ (3 * wE) := Nat.pow_le_pow_right (by omega) (by omega)
  have hB1_pow : B_ops + 1 ≤ Z ^ (3 * wE) := by
    have : 20 * Z ≤ Z * Z := by nlinarith
    exact (hB_le.trans this).trans (by simpa [sq] using hZ2_pow)
  have h15_p : 15 ≤ Z ^ (3 * wE) :=
    (by nlinarith : 15 ≤ Z ^ 2).trans hZ2_pow
  have hmax_le : max (max 15 (max B_ops ((B_ops + (t0 + (itemsLen + 2) * dMax) + 2) ^ wE)))
      (B_ops + 1) + 2 ≤ Z ^ (3 * wE + 1) := by
    have hm : max (max 15 (max B_ops ((B_ops + (t0 + (itemsLen + 2) * dMax) + 2) ^ wE)))
        (B_ops + 1) ≤ Z ^ (3 * wE) :=
      max_le (max_le h15_p (max_le (by omega) hpow)) hB1_pow
    have hpos : 1 ≤ Z ^ (3 * wE) := Nat.one_le_pow _ _ (by omega)
    have hstep : Z ^ (3 * wE) + 2 ≤ Z ^ (3 * wE) * Z := by nlinarith
    have : Z ^ (3 * wE + 1) = Z ^ (3 * wE) * Z := Nat.pow_succ _ _
    omega
  calc (max (max 15 (max B_ops ((B_ops + (t0 + (itemsLen + 2) * dMax) + 2) ^ wE)))
          (B_ops + 1) + 2) ^ 2
      ≤ (Z ^ (3 * wE + 1)) ^ 2 := Nat.pow_le_pow_left hmax_le 2
    _ = Z ^ (6 * wE + 2) := by rw [← Nat.pow_mul]; congr 1; omega
    _ ≤ Z ^ (6 * wE + 4) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem triBasePrep_steps_ge (G : TriangleInst) :
    27 ≤ (triBasePrep.exec (encodeTriangle G) .init).2.1 := by
  dsimp [-ne_eq, triBasePrep_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  omega

/-! ### 3. Dynamic Update Transitions for `IsTriGraphDB` -/

private theorem tri_four_updates_valid (G : TriangleInst) (u : Fin G.n)
    {D : DynGraphDB (Fin 1)} (hD : IsTriGraphDB G none D) :
    let op1 := DBUpdateOp.addEdge (4 * G.n) 0 u.val
    let op2 := DBUpdateOp.addEdge (3 * G.n + u.val) 0 (4 * G.n + 1)
    let op3 := DBUpdateOp.delEdge (3 * G.n + u.val) 0 (4 * G.n + 1)
    let op4 := DBUpdateOp.delEdge (4 * G.n) 0 u.val
    let D1 := op1.apply D
    let D2 := op2.apply D1
    let D3 := op3.apply D2
    let D4 := op4.apply D3
    op1.Valid D ∧ op2.Valid D1 ∧ IsTriGraphDB G (some u) D2 ∧
    op3.Valid D2 ∧ op4.Valid D3 ∧ IsTriGraphDB G none D4 ∧
    D1.vList.length = 4 * G.n + 2 ∧ D2.vList.length = 4 * G.n + 2 ∧
    D3.vList.length = 4 * G.n + 2 ∧ D4.vList.length = 4 * G.n + 2 := by
  set op1 := DBUpdateOp.addEdge (4 * G.n) 0 u.val
  set op2 := DBUpdateOp.addEdge (3 * G.n + u.val) 0 (4 * G.n + 1)
  set op3 := DBUpdateOp.delEdge (3 * G.n + u.val) 0 (4 * G.n + 1)
  set op4 := DBUpdateOp.delEdge (4 * G.n) 0 u.val
  set D1 := op1.apply D
  set D2 := op2.apply D1
  set D3 := op3.apply D2
  set D4 := op4.apply D3
  have hv1 : D1.vList = List.range (4 * G.n + 2) := by
    dsimp only [D1, op1, DBUpdateOp.apply_addEdge, DBUpdateOp.apply_delEdge,
      DBUpdateOp.apply_addVert, DBUpdateOp.apply_delVert]; split_ifs <;> exact hD.1
  have hv2 : D2.vList = List.range (4 * G.n + 2) := by
    dsimp only [D2, op2, DBUpdateOp.apply_addEdge, DBUpdateOp.apply_delEdge,
      DBUpdateOp.apply_addVert, DBUpdateOp.apply_delVert]; split_ifs <;> exact hv1
  have hv3 : D3.vList = List.range (4 * G.n + 2) := by
    dsimp only [D3, op3, DBUpdateOp.apply_addEdge, DBUpdateOp.apply_delEdge,
      DBUpdateOp.apply_addVert, DBUpdateOp.apply_delVert]; split_ifs <;> exact hv2
  have hv4 : D4.vList = List.range (4 * G.n + 2) := by
    dsimp only [D4, op4, DBUpdateOp.apply_addEdge, DBUpdateOp.apply_delEdge,
      DBUpdateOp.apply_addVert, DBUpdateOp.apply_delVert]; split_ifs <;> exact hv3
  have hcode0 : (Fintype.equivFin (Fin 1)).symm ⟨0, by decide⟩ = (0 : Fin 1) :=
    Subsingleton.elim _ _
  have hmem_s : 4 * G.n ∈ D.vList := by rw [hD.1, List.mem_range]; omega
  have hmem_u : u.val ∈ D.vList := by rw [hD.1, List.mem_range]; omega
  have hmem_3u : 3 * G.n + u.val ∈ D1.vList := by rw [hv1, List.mem_range]; omega
  have hmem_t : 4 * G.n + 1 ∈ D1.vList := by rw [hv1, List.mem_range]; omega
  have hD1_e : D1.edges = insert (4 * G.n, (0 : Fin 1), u.val) D.edges := by
    dsimp only [D1, op1, DBUpdateOp.apply_addEdge, DBUpdateOp.apply_delEdge,
      DBUpdateOp.apply_addVert, DBUpdateOp.apply_delVert]
    split_ifs with hcond
    · simp only [hcode0]
    · exact absurd ⟨hmem_s, hmem_u, by decide⟩ hcond
  have hD2_e : D2.edges = insert (3 * G.n + u.val, (0 : Fin 1), 4 * G.n + 1) D1.edges := by
    dsimp only [D2, op2, DBUpdateOp.apply_addEdge, DBUpdateOp.apply_delEdge,
      DBUpdateOp.apply_addVert, DBUpdateOp.apply_delVert]
    split_ifs with hcond
    · simp only [hcode0]
    · exact absurd ⟨hmem_3u, hmem_t, by decide⟩ hcond
  have hD3_e : D3.edges = D2.edges.erase (3 * G.n + u.val, (0 : Fin 1), 4 * G.n + 1) := by
    simp only [D3, op3, DBUpdateOp.apply_delEdge,
      show (0 : ℕ) < Fintype.card (Fin 1) by decide, ↓reduceDIte, hcode0]
  have hD4_e : D4.edges = D3.edges.erase (4 * G.n, (0 : Fin 1), u.val) := by
    simp only [D4, op4, DBUpdateOp.apply_delEdge,
      show (0 : ℕ) < Fintype.card (Fin 1) by decide, ↓reduceDIte, hcode0]
  have hno1 : (4 * G.n, (0 : Fin 1), u.val) ∉ D.edges := by
    intro hmem
    rw [hD.2] at hmem
    rcases hmem with ⟨l, i, _, heq, _⟩ | ⟨_, h, _⟩
    · have h1 := (Prod.mk.inj heq).1
      have : l.val * G.n + i.val < 3 * G.n := by
        have := l.isLt; have := i.isLt; nlinarith
      omega
    · cases h
  have hno2 : (3 * G.n + u.val, (0 : Fin 1), 4 * G.n + 1) ∉ D.edges := by
    intro hmem
    rw [hD.2] at hmem
    rcases hmem with ⟨l, i, _, heq, _⟩ | ⟨_, h, _⟩
    · have h1 := (Prod.mk.inj heq).1
      have : l.val * G.n + i.val < 3 * G.n := by
        have := l.isLt; have := i.isLt; nlinarith
      omega
    · cases h
  have hval1 : op1.Valid D := by
    refine ⟨hmem_s, hmem_u, by decide, fun h0 ↦ ?_⟩
    rw [hcode0] at h0; exact hno1 h0
  have hval2 : op2.Valid D1 := by
    refine ⟨hmem_3u, hmem_t, by decide, fun h0 ↦ ?_⟩
    rw [hcode0, hD1_e, Finset.mem_insert] at h0
    rcases h0 with heq | hm
    · have := (Prod.mk.inj heq).1; omega
    · exact hno2 hm
  have hD2 : IsTriGraphDB G (some u) D2 := by
    refine ⟨hv2, fun e ↦ ?_⟩
    rw [hD2_e, hD1_e, Finset.mem_insert, Finset.mem_insert, hD.2]
    simp only [reduceCtorEq, false_and, exists_false, or_false]
    constructor
    · rintro (rfl | rfl | hbase)
      · exact Or.inr ⟨u, rfl, Or.inr rfl⟩
      · exact Or.inr ⟨u, rfl, Or.inl rfl⟩
      · exact Or.inl hbase
    · rintro (hbase | ⟨u', hu', rfl | rfl⟩)
      · exact Or.inr (Or.inr hbase)
      · cases hu'; exact Or.inr (Or.inl rfl)
      · cases hu'; exact Or.inl rfl
  have hval3 : op3.Valid D2 := by
    refine ⟨by decide, ?_⟩
    rw [hcode0, hD2.2]; exact Or.inr ⟨u, rfl, Or.inr rfl⟩
  have hval4 : op4.Valid D3 := by
    refine ⟨by decide, ?_⟩
    rw [hcode0, hD3_e, Finset.mem_erase]
    refine ⟨fun h ↦ by have := (Prod.mk.inj h).1; omega, ?_⟩
    rw [hD2.2]; exact Or.inr ⟨u, rfl, Or.inl rfl⟩
  have hD4 : IsTriGraphDB G none D4 := by
    refine ⟨hv4, fun e ↦ ?_⟩
    rw [hD4_e, hD3_e, hD2_e, hD1_e, Finset.mem_erase, Finset.mem_erase,
      Finset.mem_insert, Finset.mem_insert]
    simp only [reduceCtorEq, false_and, exists_false, or_false]
    constructor
    · rintro ⟨hne1, hne2, rfl | rfl | hbase⟩
      · exact (hne2 rfl).elim
      · exact (hne1 rfl).elim
      · exact (hD.2 e).mp hbase |>.resolve_right (by rintro ⟨_, h, _⟩; cases h)
    · intro hbase
      have hmem : e ∈ D.edges := (hD.2 e).mpr (Or.inl hbase)
      exact ⟨fun h ↦ hno1 (h ▸ hmem), fun h ↦ hno2 (h ▸ hmem), Or.inr (Or.inr hmem)⟩
  exact ⟨hval1, hval2, hD2, hval3, hval4, hD4,
    by rw [hv1, List.length_range], by rw [hv2, List.length_range],
    by rw [hv3, List.length_range], by rw [hv4, List.length_range]⟩

/-! ### 4. Master Specification of `triangleOfDynEnum` -/

/-- Master specification of `triangleOfDynEnum`: for any dynamic approximate RPQ enumerator `E`
with per-instance update and delay bounds `Umax, Dmax : ℕ → ℕ` on databases with `≤ 4n + 2`
vertices starting from `(triBaseDB G, qFiveA)`:
1. `(triangleOfDynEnum E).Decides encodeTriangle TriangleInst.HasTriangle`, and
2. For every `G : TriangleInst`, `(triangleOfDynEnum E).time (encodeTriangle G)` is bounded by
   `3 * sp0 + 45 * n² + 30 * n + 100 + n * (12 * Umax n + 360 * Dmax n + 2 * R + 100)`. -/
theorem triangleOfDynEnum_spec (E : RAMDynamicEnumerator)
    (hApprox : E.EnumeratesApproxDynamic (Sym := Fin 1))
    (Umax Dmax : ℕ → ℕ)
    (hU : ∀ (G : TriangleInst) (ops : List DBUpdateOp) (op : DBUpdateOp),
      ValidUpdateSeq (triBaseDB G).toDynGraphDB (ops ++ [op]) →
      (applyUpdateSeq (triBaseDB G).toDynGraphDB ops).vList.length ≤ 4 * G.n + 2 →
      let inpDB := encodeDBQuery (triBaseDB G, qFiveA)
      let st0 := (E.prep.exec inpDB .init).1
      (E.applyUpdateStep inpDB (E.applyUpdates inpDB ops st0).1 op).2.1 ≤ Umax G.n)
    (hD : ∀ (G : TriangleInst) (ops : List DBUpdateOp),
      ValidUpdateSeq (triBaseDB G).toDynGraphDB ops →
      (applyUpdateSeq (triBaseDB G).toDynGraphDB ops).vList.length ≤ 4 * G.n + 2 →
      let inpDB := encodeDBQuery (triBaseDB G, qFiveA)
      let st0 := (E.prep.exec inpDB .init).1
      let D' := applyUpdateSeq (triBaseDB G).toDynGraphDB ops
      (E.runEnumFrom inpDB ((rpqEvalFinset D'.toGraphDB qFiveA).card + 1)
        (E.applyUpdates inpDB ops st0).1).2.1 ≤ Dmax G.n) :
    (triangleOfDynEnum E).Decides encodeTriangle TriangleInst.HasTriangle ∧
    ∀ G : TriangleInst,
      let sp0 := (E.prep.exec (encodeDBQuery (triBaseDB G, qFiveA)) .init).2.1
      let R := dynEnumSaveCount E
      (triangleOfDynEnum E).time (encodeTriangle G) ≤
        3 * sp0 + 45 * G.n * G.n + 40 * G.n + 130 +
          G.n * (12 * Umax G.n + 360 * Dmax G.n + 2 * R + 100) := by
  have hMain : ∀ G : TriangleInst,
      let sp0 := (E.prep.exec (encodeDBQuery (triBaseDB G, qFiveA)) .init).2.1
      let R := dynEnumSaveCount E
      (triangleOfDynEnum E).WordBounded (encodeTriangle G) ∧
      ((triangleOfDynEnum E).evalRaw (encodeTriangle G)).bankLen 0 = 1 ∧
      (((triangleOfDynEnum E).evalRaw (encodeTriangle G)).read 0 0 = 1 ↔ G.HasTriangle) ∧
      (triangleOfDynEnum E).time (encodeTriangle G) ≤
        3 * sp0 + 45 * G.n * G.n + 40 * G.n + 130 +
          G.n * (12 * Umax G.n + 360 * Dmax G.n + 2 * R + 100) := by
    intro G
    let n := G.n
    set inp := encodeTriangle G
    set D0 := triBaseDB G
    set inpDB := encodeDBQuery (D0, qFiveA)
    set B_in := inp.baseBound
    set T_tot := (triangleOfDynEnum E).time inp
    set W := (B_in + T_tot + 2) ^ (6 * E.wExp + 4)
    set R := dynEnumSaveCount E
    set UmaxN := Umax n
    set DmaxN := Dmax n
    have hB_ge := encodeTriangle_baseBound_ge G
    have hB_DB : inpDB.baseBound ≤ 6 * n * n + 12 * n + 30 :=
      encodeDBQuery_triBase_qFiveA_baseBound_le G
    have hB_DB_in : inpDB.baseBound ≤ 18 * B_in + 30 := by
      have h1 : 12 * n ≤ 12 * (n * n + 1) := by
        cases h : n with
        | zero => omega
        | succ m => nlinarith
      have h2 : n * n + 1 ≤ B_in := hB_ge.1
      nlinarith
    have hn_Bin : n ≤ B_in := by
      have h2 : n * n + 1 ≤ B_in := hB_ge.1
      cases h : n with
      | zero => omega
      | succ m => nlinarith
    have h4n1_Bin : 4 * n + 1 ≤ 18 * B_in + 30 := by
      have h2 : n * n + 1 ≤ B_in := hB_ge.1
      have hsq : n ≤ n * n := by
        simpa [sq] using Nat.le_self_pow (by decide : 2 ≠ 0) n
      omega
    have hseq : ∀ p q s, (RAMProg.seq p q).exec inp s =
        let r1 := p.exec inp s; let r2 := q.exec inp r1.1
        (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
    -- Step 1: `triBasePrep`
    have hPrep0 := triBasePrep_spec G
    have hPrep0_ge := triBasePrep_steps_ge G
    dsimp only at hPrep0 hPrep0_ge
    rcases hr0 : triBasePrep.exec inp .init with ⟨st0, s0, m0⟩
    rw [hr0] at hPrep0 hPrep0_ge; dsimp only at hPrep0 hPrep0_ge
    obtain ⟨hInv0, hr0_0, hr0_30, hr0_31, hr0_32, hmo0, hmb0, hs0_le, hm0_le⟩ := hPrep0
    -- Step 2: `dynEmbedProg E.prep`
    rcases hPrepE : E.prep.exec inpDB .init with ⟨stE0, sp0, mp0⟩
    have hEmP := exec_dynEmbedProg E.prep inpDB inp .init st0 hInv0
    have hEmP_ge := exec_dynEmbedProg_steps_ge E.prep inpDB inp .init st0 hInv0
    rcases hr1 : (dynEmbedProg E.prep).exec inp st0 with ⟨st1, s1, m1⟩
    rw [hPrepE, hr1] at hEmP hEmP_ge; dsimp only at hEmP hEmP_ge
    obtain ⟨hInv1, hfr1, hfm1, hs1_le, hm1_le⟩ := hEmP
    have hmp0_wb : mp0 ≤ (inpDB.baseBound + (1 + sp0) + 2) ^ E.wExp := by
      have h0 := hApprox D0 qFiveA [] (by simp)
      dsimp only at h0
      rw [show encodeDBQuery (D0, qFiveA) = inpDB from rfl, hPrepE] at h0
      dsimp [-ne_eq] at h0
      simpa using h0.2.2.2.1
    -- Peel the full execution of `triangleOfDynEnum E` to get step lower bounds into `T_tot`
    rcases hrLoop : RAMProg.execFor 33 ((triStepBody E).exec inp) n 0 st1 with ⟨stL, sL, mL⟩
    have hFullExec : (triangleOfDynEnum E).prog.exec inp .init =
        ((stL.setMem 12 0 (stL.regs 30)).setReg 34 1,
         s0 + (s1 + ((1 + sL) + 2)),
         max m0 (max m1 (max (max n mL) (max (max 12 (max 0 (stL.regs 30))) 1)))) := by
      change (RAMProg.seq triBasePrep
        (RAMProg.seq (dynEmbedProg E.prep)
          (RAMProg.seq (.forRange 33 (.reg 0) (triStepBody E))
            (RAMProg.seq (.store (.lit 12) (.lit 0) (.reg 30)) (.assign 34 (.lit 1)))))).exec
        inp .init = _
      rw [hseq, hr0]; dsimp only
      rw [hseq, hr1]; dsimp only
      rw [hseq]; dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [hfr1 0 (by omega), hr0_0, hrLoop]
    have hT_eq : T_tot = 1 + (s0 + (s1 + ((1 + sL) + 2))) := by
      dsimp only [T_tot, WordRAM.time_eq, WordRAM.runInit_eq]; rw [hFullExec]
    have h28_T : 28 ≤ T_tot := by omega
    have hsp0_T : 1 + sp0 ≤ T_tot := by omega
    have hSmall_W : ∀ x ≤ 18 * B_in + 30 + 12 * T_tot, x ≤ W := fun x hx ↦ by
      set Z := B_in + T_tot + 2
      have hZ30 : 30 ≤ Z := by omega
      have h1 : x ≤ 20 * Z := by omega
      have h2 : 20 * Z ≤ Z * Z := by nlinarith
      have h3 : Z ^ 2 ≤ Z ^ (6 * E.wExp + 4) := Nat.pow_le_pow_right (by omega) (by omega)
      exact (h1.trans h2).trans (by simpa [sq] using h3)
    have hSmall_Bin : ∀ x ≤ 4 * n + 1, x ≤ W := fun x hx ↦
      hSmall_W x ((hx.trans h4n1_Bin).trans (Nat.le_add_right _ _))
    have h0_W : 0 ≤ W := hSmall_Bin 0 (Nat.zero_le _)
    have h1_W : 1 ≤ W := hSmall_Bin 1 (by apply Nat.le_add_left)
    have h2_W : 2 ≤ W := hSmall_W 2 (by omega)
    have h3_W : 3 ≤ W := hSmall_W 3 (by omega)
    have h12_W : 12 ≤ W := hSmall_W 12 (by omega)
    have h27_W : 27 ≤ W := hSmall_W 27 (by omega)
    have hn_W : n ≤ W := hSmall_Bin n (by omega)
    have h3n_W : 3 * n ≤ W := hSmall_Bin (3 * n) (by omega)
    have h4n_W : 4 * n ≤ W := hSmall_Bin (4 * n) (by omega)
    have h4n1_W : 4 * n + 1 ≤ W := hSmall_Bin (4 * n + 1) le_rfl
    have hm0_W : m0 ≤ W := hSmall_W m0 (by
      have hnn : G.n * G.n + 1 ≤ B_in := hB_ge.1
      have : 3 * G.n * G.n ≤ 3 * B_in := by nlinarith only [hnn]
      omega)
    have hm1_W : m1 ≤ W := by
      have hwb := tri_wordBound_helper E.wExp B_in T_tot 0 0 inpDB.baseBound (1 + sp0)
        E.hwExp h28_T hB_DB_in hsp0_T (by omega) (by omega)
      have hmp0' : mp0 ≤ (inpDB.baseBound + ((1 + sp0) + (0 + 2) * 0) + 2) ^ E.wExp := by
        simpa using hmp0_wb
      have hinner : max (max 15 mp0) (inpDB.baseBound + 1) ≤
          max (max 15 (max inpDB.baseBound
            ((inpDB.baseBound + ((1 + sp0) + (0 + 2) * 0) + 2) ^ E.wExp)))
            (inpDB.baseBound + 1) :=
        max_le (max_le ((le_max_left _ _).trans (le_max_left _ _))
          (hmp0'.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))))
          (le_max_right _ _)
      exact hm1_le.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right hinner 2) 2).trans hwb)
    have hst1_bd : (∀ r, st1.regs r ≤ max m0 m1) ∧ (∀ b a, st1.mem b a ≤ max m0 m1) := by
      have h0bd := RAMProg.state_le_max_exec triBasePrep inp .init 0
        (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
      rw [hr0] at h0bd; dsimp only at h0bd
      have h1bd := RAMProg.state_le_max_exec (dynEmbedProg E.prep) inp st0 (max 0 m0) h0bd.1 h0bd.2
      rw [hr1] at h1bd; dsimp only at h1bd
      simpa using h1bd
    have hExecFor_mono : ∀ k ≤ n,
        (RAMProg.execFor 33 ((triStepBody E).exec inp) k 0 st1).2.1 ≤ sL := by
      have hstep_m : ∀ k,
          (RAMProg.execFor 33 ((triStepBody E).exec inp) k 0 st1).2.1 ≤
          (RAMProg.execFor 33 ((triStepBody E).exec inp) (k + 1) 0 st1).2.1 := fun k ↦ by
        rw [RAMProg.execFor_succ_zero]
        rcases RAMProg.execFor 33 ((triStepBody E).exec inp) k 0 st1 with ⟨sa, ta, ma⟩
        dsimp only
        rcases (triStepBody E).exec inp (sa.setReg 33 k) with ⟨sb, tb, mb⟩
        dsimp only; omega
      intro k hk
      have : ∀ d, (RAMProg.execFor 33 ((triStepBody E).exec inp) k 0 st1).2.1 ≤
          (RAMProg.execFor 33 ((triStepBody E).exec inp) (k + d) 0 st1).2.1 := fun d ↦ by
        induction d with
        | zero => exact le_rfl
        | succ d ih => exact ih.trans (hstep_m (k + d))
      have h := this (n - k)
      rw [show k + (n - k) = n by omega, hrLoop] at h
      exact h
    -- Main loop induction for `k = 0 .. n`
    have hLoop : ∀ k ≤ n,
        let r := RAMProg.execFor 33 ((triStepBody E).exec inp) k 0 st1
        ∃ ops : List DBUpdateOp,
          ValidUpdateSeq D0.toDynGraphDB ops ∧
          IsTriGraphDB G none (applyUpdateSeq D0.toDynGraphDB ops) ∧
          opsMaxArg ops ≤ 4 * n + 1 ∧
          DynHostInv inpDB (E.applyUpdates inpDB ops stE0).1 r.1 ∧
          r.1.regs 0 = n ∧ r.1.regs 31 = 4 * n ∧ r.1.regs 32 = 4 * n + 1 ∧
          (r.1.regs 30 = 0 ∨ r.1.regs 30 = 1) ∧
          (r.1.regs 30 = 1 ↔ ∃ u : Fin G.n, u.val < k ∧
            ∃ j w : Fin G.n, G.adj u j = true ∧ G.adj j w = true ∧ G.adj u w = true) ∧
          E.updatesTotalTime inpDB ops stE0 ≤ r.2.1 ∧
          r.2.1 ≤ k * (12 * UmaxN + 360 * DmaxN + 2 * R + 100) ∧
          r.2.2 ≤ W := by
      intro k hk
      induction k with
      | zero =>
        dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
        refine ⟨[], by simp, triBaseDB_isTriGraphDB G, by simp,
          by simpa [RAMDynamicEnumerator.applyUpdates_nil,
            RAMDynamicEnumerator.applyUpdates_cons] using hInv1,
          by rw [hfr1 0 (by omega), hr0_0], by rw [hfr1 31 (by omega), hr0_31],
          by rw [hfr1 32 (by omega), hr0_32],
          Or.inl (by rw [hfr1 30 (by omega), hr0_30]),
          by rw [hfr1 30 (by omega), hr0_30]; simp,
          by simp [RAMDynamicEnumerator.updatesTotalTime_nil], by simp, Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨ops, hval, hTri, hmaxA, hInvK, hrK0, hrK31, hrK32, hrK30_01, hrK30_iff,
          huttK, hsK_le, hmK_le⟩ := ih (by omega)
        rcases hrK : RAMProg.execFor 33 ((triStepBody E).exec inp) k 0 st1 with ⟨stK, sK, mK⟩
        rw [hrK] at hInvK hrK0 hrK31 hrK32 hrK30_01 hrK30_iff huttK hsK_le hmK_le
        dsimp only at hInvK hrK0 hrK31 hrK32 hrK30_01 hrK30_iff huttK hsK_le hmK_le
        have hstK_bd : (∀ r, stK.regs r ≤ max (max (max m0 m1) mK) n) ∧
            (∀ b a, stK.mem b a ≤ max (max (max m0 m1) mK) n) := by
          have hfor := RAMProg.state_le_max_exec (.forRange 33 (.lit k) (triStepBody E))
            inp st1 (max m0 m1) hst1_bd.1 hst1_bd.2
          dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel] at hfor
          rw [hrK] at hfor; dsimp only at hfor
          have hbd_le : max (max m0 m1) (max k mK) ≤ max (max (max m0 m1) mK) n :=
            max_le ((le_max_left _ _).trans (le_max_left _ _))
              (max_le ((by omega : k ≤ n).trans (le_max_right _ _))
                ((le_max_right _ _).trans (le_max_left _ _)))
          exact ⟨fun r ↦ (hfor.1 r).trans hbd_le, fun b a ↦ (hfor.2 b a).trans hbd_le⟩
        let u : Fin G.n := ⟨k, hk⟩
        set op1 := DBUpdateOp.addEdge (4 * n) 0 k
        set op2 := DBUpdateOp.addEdge (3 * n + k) 0 (4 * n + 1)
        set op3 := DBUpdateOp.delEdge (3 * n + k) 0 (4 * n + 1)
        set op4 := DBUpdateOp.delEdge (4 * n) 0 k
        set ops1 := ops ++ [op1]
        set ops2 := ops1 ++ [op2]
        set ops3 := ops2 ++ [op3]
        set ops4 := ops3 ++ [op4]
        have htr := tri_four_updates_valid G u hTri
        dsimp only at htr
        obtain ⟨hv1, hv2, hTri2, hv3, hv4, hTri4, hl1, hl2, hl3, hl4⟩ := htr
        have hval1 : ValidUpdateSeq D0.toDynGraphDB ops1 :=
          validUpdateSeq_append_singleton.mpr ⟨hval, hv1⟩
        have hval2 : ValidUpdateSeq D0.toDynGraphDB ops2 :=
          validUpdateSeq_append_singleton.mpr
            ⟨hval1, by rwa [applyUpdateSeq_append_singleton]⟩
        have hval3 : ValidUpdateSeq D0.toDynGraphDB ops3 :=
          validUpdateSeq_append_singleton.mpr
            ⟨hval2, by rwa [applyUpdateSeq_append_singleton, applyUpdateSeq_append_singleton]⟩
        have hval4 : ValidUpdateSeq D0.toDynGraphDB ops4 :=
          validUpdateSeq_append_singleton.mpr
            ⟨hval3, by rwa [applyUpdateSeq_append_singleton, applyUpdateSeq_append_singleton,
              applyUpdateSeq_append_singleton]⟩
        have hmaxA1 : opsMaxArg ops1 ≤ 4 * n + 1 := by
          rw [opsMaxArg_append_singleton]; simp [op1]; omega
        have hmaxA2 : opsMaxArg ops2 ≤ 4 * n + 1 := by
          rw [opsMaxArg_append_singleton]; simp [op2]; omega
        have hmaxA3 : opsMaxArg ops3 ≤ 4 * n + 1 := by
          rw [opsMaxArg_append_singleton]; simp [op3]; omega
        have hmaxA4 : opsMaxArg ops4 ≤ 4 * n + 1 := by
          rw [opsMaxArg_append_singleton]; simp [op4]; omega
        have hBops_le : ∀ {os : List DBUpdateOp}, opsMaxArg os ≤ 4 * n + 1 →
            max inpDB.baseBound (opsMaxArg os) ≤ 18 * B_in + 30 := fun h ↦
          max_le hB_DB_in (h.trans h4n1_Bin)
        -- Helper: `stK0 := stK.setReg 33 k` preserves `DynHostInv`
        set stK0 := stK.setReg 33 k
        have hInvK0 : DynHostInv inpDB (E.applyUpdates inpDB ops stE0).1 stK0 := by
          refine ⟨by simp [stK0, hInvK.1],
            fun b ↦ by
              have hne : dbLenReg b ≠ 33 := by dsimp only [dbLenReg_eq]; split_ifs <;> omega
              simp [stK0, hne, hInvK.2.1 b],
            fun b hb ↦ by simp [stK0, show 14 + b ≠ 33 by omega, hInvK.2.2.1 b hb],
            by simp [stK0, hInvK.2.2.2.1],
            fun b a ↦ by
              have hne : dbInBankReg b ≠ 33 := by dsimp only [dbInBankReg_eq]; split_ifs <;> omega
              simp [stK0, hne, hInvK.2.2.2.2.1 b a],
            fun r ↦ by simp [stK0, show 40 + r ≠ 33 by omega, hInvK.2.2.2.2.2.1 r],
            fun b a ↦ hInvK.2.2.2.2.2.2 b a⟩
        -- Sub-step 1: addEdge (4n, 0, k)
        set stE_k := (E.applyUpdates inpDB ops stE0).1
        have hU1 := exec_dynEmbedUpdate E inpDB inp stE_k stK0 op1
          (.lit 0) (.reg 31) (.lit 0) (.reg 33) hInvK0
          (by simp) (by simp)
          (by simp)
          (by simp [stK0, hrK31, op1])
        have hU1_ge := exec_dynEmbedUpdate_steps_ge E inpDB inp stE_k stK0 op1
          (.lit 0) (.reg 31) (.lit 0) (.reg 33) hInvK0
          (by simp) (by simp)
          (by simp)
          (by simp [stK0, hrK31, op1])
        rcases hpU1 : (dynEmbedUpdate E (.lit 0) (.reg 31) (.lit 0) (.reg 33)).exec inp stK0
          with ⟨stU1, sU1, mU1⟩
        rcases hEU1 : E.applyUpdateStep inpDB stE_k op1 with ⟨stE1, tu1, mEU1⟩
        rw [hpU1, hEU1] at hU1 hU1_ge; dsimp only at hU1 hU1_ge
        obtain ⟨hInvU1, hfrU1, hfmU1, hsU1_le, hmU1_le⟩ := hU1
        have hstE1_eq : (E.applyUpdates inpDB ops1 stE0).1 = stE1 := by
          rw [RAMDynamicEnumerator.applyUpdates_append_singleton]; dsimp only
          change (E.applyUpdateStep inpDB stE_k op1).1 = stE1; rw [hEU1]
        have htu1_le : tu1 ≤ UmaxN := by
          have := hU G ops op1 hval1 (by rw [hTri.vList_length])
          dsimp only at this; rw [hPrepE] at this; dsimp only at this
          change (E.applyUpdateStep inpDB stE_k op1).2.1 ≤ UmaxN at this
          rw [hEU1] at this; exact this
        -- Sub-step 2: assign r35 := 3*n + k, then addEdge (3n+k, 0, 4n+1)
        set stA2 := stU1.setReg 35 (3 * n + k)
        have hInvA2 : DynHostInv inpDB stE1 stA2 := by
          refine ⟨by simp [stA2, hInvU1.1],
            fun b ↦ by
              have hne : dbLenReg b ≠ 35 := by dsimp only [dbLenReg_eq]; split_ifs <;> omega
              simp [stA2, hne, hInvU1.2.1 b],
            fun b hb ↦ by simp [stA2, show 14 + b ≠ 35 by omega, hInvU1.2.2.1 b hb],
            by simp [stA2, hInvU1.2.2.2.1],
            fun b a ↦ by
              have hne : dbInBankReg b ≠ 35 := by dsimp only [dbInBankReg_eq]; split_ifs <;> omega
              simp [stA2, hne, hInvU1.2.2.2.2.1 b a],
            fun r ↦ by simp [stA2, show 40 + r ≠ 35 by omega, hInvU1.2.2.2.2.2.1 r],
            fun b a ↦ hInvU1.2.2.2.2.2.2 b a⟩
        have hU2 := exec_dynEmbedUpdate E inpDB inp stE1 stA2 op2
          (.lit 0) (.reg 35) (.lit 0) (.reg 32) hInvA2
          (by simp) (by simp)
          (by simp)
          (by simp [stA2, hfrU1 32 (by omega), stK0, hrK32, op2])
        have hU2_ge := exec_dynEmbedUpdate_steps_ge E inpDB inp stE1 stA2 op2
          (.lit 0) (.reg 35) (.lit 0) (.reg 32) hInvA2
          (by simp) (by simp)
          (by simp)
          (by simp [stA2, hfrU1 32 (by omega), stK0, hrK32, op2])
        rcases hpU2 : (dynEmbedUpdate E (.lit 0) (.reg 35) (.lit 0) (.reg 32)).exec inp stA2
          with ⟨stU2, sU2, mU2⟩
        rcases hEU2 : E.applyUpdateStep inpDB stE1 op2 with ⟨stE2, tu2, mEU2⟩
        rw [hpU2, hEU2] at hU2 hU2_ge; dsimp only at hU2 hU2_ge
        obtain ⟨hInvU2, hfrU2, hfmU2, hsU2_le, hmU2_le⟩ := hU2
        have hstE2_eq : (E.applyUpdates inpDB ops2 stE0).1 = stE2 := by
          rw [RAMDynamicEnumerator.applyUpdates_append_singleton]; dsimp only
          rw [hstE1_eq, hEU2]
        have htu2_le : tu2 ≤ UmaxN := by
          have := hU G ops1 op2 hval2 (by rw [applyUpdateSeq_append_singleton]; exact hl1.le)
          dsimp only at this; rw [hPrepE] at this; dsimp only at this
          rw [hstE1_eq, hEU2] at this; exact this
        -- Sub-step 3: assign r19 := 2, then `dynEnumUndoCollect E`
        set stFuel := stU2.setReg 19 2
        have hInvFuel : DynHostInv inpDB stE2 stFuel := by
          refine ⟨by simp [stFuel, hInvU2.1],
            fun b ↦ by
              have hne : dbLenReg b ≠ 19 := by dsimp only [dbLenReg_eq]; split_ifs <;> omega
              simp [stFuel, hne, hInvU2.2.1 b],
            fun b hb ↦ by simp [stFuel, show 14 + b ≠ 19 by omega, hInvU2.2.2.1 b hb],
            by simp [stFuel, hInvU2.2.2.2.1],
            fun b a ↦ by
              have hne : dbInBankReg b ≠ 19 := by dsimp only [dbInBankReg_eq]; split_ifs <;> omega
              simp [stFuel, hne, hInvU2.2.2.2.2.1 b a],
            fun r ↦ by simp [stFuel, show 40 + r ≠ 19 by omega, hInvU2.2.2.2.2.2.1 r],
            fun b a ↦ hInvU2.2.2.2.2.2.2 b a⟩
        set D2 := applyUpdateSeq D0.toDynGraphDB ops2
        have hD2_is : IsTriGraphDB G (some u) D2 := by
          simpa [D2, ops2, ops1, applyUpdateSeq_append_singleton] using hTri2
        set card2 := (rpqEvalFinset D2.toGraphDB qFiveA).card
        have hcard2_le : card2 ≤ 1 := hD2_is.card_rpqEvalFinset_le
        have hAp2 := hApprox D0 qFiveA ops2 hval2
        dsimp only at hAp2
        rw [show encodeDBQuery (D0, qFiveA) = inpDB from rfl, hPrepE] at hAp2; dsimp only at hAp2
        rw [hstE2_eq] at hAp2
        rcases hRun2 : E.runEnumFrom inpDB (card2 + 1) stE2 with ⟨items, dMax, mTrace, done⟩
        rw [hRun2] at hAp2; dsimp only at hAp2
        obtain ⟨hdone, hnd, hIsAp, _, _, hmi_wb, htwb⟩ := hAp2
        have hRunEq : E.runEnumFrom inpDB 2 stE2 = (items, dMax, mTrace, true) := by
          rcases hIE : E.enumInit.exec inpDB stE2 with ⟨stI, si, mi⟩
          rcases hGE : RAMDynamicEnumerator.runEnumFrom.go E inpDB (card2 + 1) stI with
            ⟨it', dt', mt', dn'⟩
          dsimp only [RAMDynamicEnumerator.runEnumFrom_eq] at hRun2 ⊢
          rw [hIE] at hRun2 ⊢; dsimp only at hRun2 ⊢
          rw [hGE] at hRun2; dsimp only at hRun2
          rcases Prod.mk.inj hRun2 with ⟨rfl, hrest⟩
          rcases Prod.mk.inj hrest with ⟨rfl, hrest2⟩
          rcases Prod.mk.inj hrest2 with ⟨rfl, rfl⟩
          rw [runEnumFrom_go_eq_of_le E inpDB (by omega : card2 + 1 ≤ 2)
            (by rw [hGE]; exact hdone), hGE, hdone]
        have htwb_2 : E.EnumTraceWordBounded inpDB (max inpDB.baseBound (opsMaxArg ops2)) 2
            (((1 + sp0) + E.updatesTotalTime inpDB ops2 stE0) + (E.enumInit.exec inpDB stE2).2.1)
            (E.enumInit.exec inpDB stE2).1 := by
          rcases hIE : E.enumInit.exec inpDB stE2 with ⟨stI, si, mi⟩
          rw [hIE] at htwb; dsimp only at htwb ⊢
          have hdn' : (RAMDynamicEnumerator.runEnumFrom.go E inpDB (card2 + 1) stI).2.2.2 =
              true := by
            dsimp only [RAMDynamicEnumerator.runEnumFrom_eq] at hRun2
            rw [hIE] at hRun2; dsimp only at hRun2
            rcases hGE : RAMDynamicEnumerator.runEnumFrom.go E inpDB (card2 + 1) stI with
              ⟨_, _, _, dn⟩
            rw [hGE] at hRun2
            exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hRun2).2).2).2.trans hdone
          exact enumTraceWordBounded_of_le E inpDB _ (by omega : card2 + 1 ≤ 2) hdn' htwb
        have hlen_items : items.length ≤ 1 := by
          have hsub : items.toFinset ⊆ rpqEvalFinset D2.toGraphDB qFiveA := by
            intro x hx; rw [mem_rpqEvalFinset_iff]; exact hIsAp.1 x hx
          have hcard := Finset.card_le_card hsub
          rw [List.toFinset_card_of_nodup hnd] at hcard
          exact hcard.trans hcard2_le
        have hdMax_le : dMax ≤ DmaxN := by
          have := hD G ops2 hval2 (by rw [hD2_is.vList_length])
          dsimp only at this; rw [hPrepE] at this; dsimp only at this
          rw [hstE2_eq, hRun2] at this; exact this
        -- State bound on `stU2` for `exec_dynEnumUndoCollect`
        set M_pre := max (max (max m0 m1) mK) (max n (max mU1 (max (3 * n + k) mU2)))
        have hstU2_bd : (∀ r, stU2.regs r ≤ M_pre) ∧ (∀ b a, stU2.mem b a ≤ M_pre) := by
          have hK0_bd : (∀ r, stK0.regs r ≤ max (max (max m0 m1) mK) n) ∧
              (∀ b a, stK0.mem b a ≤ max (max (max m0 m1) mK) n) := by
            refine ⟨fun r ↦ ?_, fun b a ↦ hstK_bd.2 b a⟩
            by_cases h33 : r = 33
            · subst h33; simp only [stK0, RAMState.setReg_regs_self]
              exact (by omega : k ≤ n).trans (le_max_right _ _)
            · simp only [stK0, RAMState.setReg_regs_ne _ h33]
              exact hstK_bd.1 r
          have hU1_bd := RAMProg.state_le_max_exec
            (dynEmbedUpdate E (.lit 0) (.reg 31) (.lit 0) (.reg 33)) inp stK0 _ hK0_bd.1 hK0_bd.2
          rw [hpU1] at hU1_bd; dsimp only at hU1_bd
          have hA2_bd : (∀ r, stA2.regs r ≤
            max (max (max (max m0 m1) mK) n) (max mU1 (3 * n + k))) ∧
              (∀ b a, stA2.mem b a ≤ max (max (max (max m0 m1) mK) n) (max mU1 (3 * n + k))) := by
            refine ⟨fun r ↦ ?_, fun b a ↦ (hU1_bd.2 b a).trans
              (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))⟩
            by_cases h35 : r = 35
            · subst h35; simp only [stA2, RAMState.setReg_regs_self]
              exact (le_max_right _ _).trans (le_max_right _ _)
            · simp only [stA2, RAMState.setReg_regs_ne _ h35]
              exact (hU1_bd.1 r).trans
                (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
          have hU2_bd := RAMProg.state_le_max_exec
            (dynEmbedUpdate E (.lit 0) (.reg 35) (.lit 0) (.reg 32)) inp stA2 _ hA2_bd.1 hA2_bd.2
          rw [hpU2] at hU2_bd; dsimp only at hU2_bd
          have hM_le_pre :
              max (max (max (max (max m0 m1) mK) n) (max mU1 (3 * n + k))) mU2 ≤ M_pre :=
            max_le
              (max_le
                (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
                (max_le ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
                  ((le_max_left _ _).trans ((le_max_right _ _).trans
                    ((le_max_right _ _).trans (le_max_right _ _))))))
              ((le_max_right _ _).trans ((le_max_right _ _).trans
                ((le_max_right _ _).trans (le_max_right _ _))))
          exact ⟨fun r ↦ (hU2_bd.1 r).trans hM_le_pre, fun b a ↦ (hU2_bd.2 b a).trans hM_le_pre⟩
        have hUC := exec_dynEnumUndoCollect E inpDB inp stE2 stFuel
          (max inpDB.baseBound (opsMaxArg ops2))
          ((1 + sp0) + E.updatesTotalTime inpDB ops2 stE0) 2 M_pre
          hInvFuel (by simp [stFuel]) (le_max_left _ _)
          (fun b _ _ _ a ↦ hstU2_bd.2 b a)
          (fun r ↦ by rw [← hInvU2.2.2.2.2.2.1 r]; exact hstU2_bd.1 (40 + r))
          (fun b a ↦ by rw [← hInvU2.2.2.2.2.2.2 b a]; exact hstU2_bd.2 (Nat.pair 15 b) a)
          hmi_wb htwb_2 (by rw [hRunEq])
        have hUC_ge := dynEnumUndoCollect_steps_ge E inpDB inp stE2 stFuel 2 M_pre
          hInvFuel (by simp [stFuel]) (fun b _ _ _ a ↦ hstU2_bd.2 b a)
          (fun r ↦ by rw [← hInvU2.2.2.2.2.2.1 r]; exact hstU2_bd.1 (40 + r))
        rcases hpUC : (dynEnumUndoCollect E).exec inp stFuel with ⟨stUC, sUC, mUC⟩
        rw [hRunEq] at hUC hUC_ge
        rw [hpUC] at hUC hUC_ge
        dsimp only at hUC hUC_ge
        obtain ⟨hInvUC, hfrUC, hfmUC, hr20UC, _, hsUC_le, hmUC_le⟩ := hUC
        -- Sub-step 4: conditional `r30 := 1` if `r20 ≠ 0`
        set stIf := if items.length ≠ 0 then stUC.setReg 30 1 else stUC
        have hInvIf : DynHostInv inpDB stE2 stIf := by
          dsimp only [stIf]; split_ifs
          · refine ⟨by simp [hInvUC.1],
              fun b ↦ by
                have hne : dbLenReg b ≠ 30 := by dsimp only [dbLenReg_eq]; split_ifs <;> omega
                simp [hne, hInvUC.2.1 b],
              fun b hb ↦ by simp [show 14 + b ≠ 30 by omega, hInvUC.2.2.1 b hb],
              by simp [hInvUC.2.2.2.1],
              fun b a ↦ by
                have hne : dbInBankReg b ≠ 30 := by dsimp only [dbInBankReg_eq]; split_ifs <;> omega
                simp [hne, hInvUC.2.2.2.2.1 b a],
              fun r ↦ by simp [show 40 + r ≠ 30 by omega, hInvUC.2.2.2.2.2.1 r],
              fun b a ↦ hInvUC.2.2.2.2.2.2 b a⟩
          · exact hInvUC
        have hfrIf : ∀ r < 40, r ≠ 30 → stIf.regs r = stUC.regs r := fun r _ hr30 ↦ by
          dsimp only [stIf]; split_ifs
          · exact RAMState.setReg_regs_ne _ hr30 _
          · rfl
        have hrIf35 : stIf.regs 35 = 3 * n + k := by
          rw [hfrIf 35 (by omega) (by omega),
            hfrUC 35 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega)]
          simp [stFuel, hfrU2 35 (by omega), stA2]
        have hrIf32 : stIf.regs 32 = 4 * n + 1 := by
          rw [hfrIf 32 (by omega) (by omega),
            hfrUC 32 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega)]
          simp [stFuel, hfrU2 32 (by omega), stA2, hfrU1 32 (by omega), stK0, hrK32]
        have hrIf31 : stIf.regs 31 = 4 * n := by
          rw [hfrIf 31 (by omega) (by omega),
            hfrUC 31 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega)]
          simp [stFuel, hfrU2 31 (by omega), stA2, hfrU1 31 (by omega), stK0, hrK31]
        have hrIf33 : stIf.regs 33 = k := by
          rw [hfrIf 33 (by omega) (by omega),
            hfrUC 33 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega)]
          simp [stFuel, hfrU2 33 (by omega), stA2, hfrU1 33 (by omega), stK0]
        -- Sub-step 5: delEdge (3n+k, 0, 4n+1)
        have hU3 := exec_dynEmbedUpdate E inpDB inp stE2 stIf op3
          (.lit 1) (.reg 35) (.lit 0) (.reg 32) hInvIf
          (by simp) (by simp)
          (by simp)
          (by simp [hrIf35, hrIf32, op3])
        have hU3_ge := exec_dynEmbedUpdate_steps_ge E inpDB inp stE2 stIf op3
          (.lit 1) (.reg 35) (.lit 0) (.reg 32) hInvIf
          (by simp) (by simp)
          (by simp)
          (by simp [hrIf35, hrIf32, op3])
        rcases hpU3 : (dynEmbedUpdate E (.lit 1) (.reg 35) (.lit 0) (.reg 32)).exec inp stIf
          with ⟨stU3, sU3, mU3⟩
        rcases hEU3 : E.applyUpdateStep inpDB stE2 op3 with ⟨stE3, tu3, mEU3⟩
        rw [hpU3, hEU3] at hU3 hU3_ge; dsimp only at hU3 hU3_ge
        obtain ⟨hInvU3, hfrU3, _, hsU3_le, hmU3_le⟩ := hU3
        have hstE3_eq : (E.applyUpdates inpDB ops3 stE0).1 = stE3 := by
          rw [RAMDynamicEnumerator.applyUpdates_append_singleton]; dsimp only
          rw [hstE2_eq, hEU3]
        have htu3_le : tu3 ≤ UmaxN := by
          have := hU G ops2 op3 hval3 (by rw [hD2_is.vList_length])
          dsimp only at this; rw [hPrepE] at this; dsimp only at this
          rw [hstE2_eq, hEU3] at this; exact this
        -- Sub-step 6: delEdge (4n, 0, k)
        have hU4 := exec_dynEmbedUpdate E inpDB inp stE3 stU3 op4
          (.lit 1) (.reg 31) (.lit 0) (.reg 33) hInvU3
          (by simp) (by simp)
          (by simp)
          (by simp [hfrU3 31 (by omega), hfrU3 33 (by omega), hrIf31, hrIf33, op4])
        have hU4_ge := exec_dynEmbedUpdate_steps_ge E inpDB inp stE3 stU3 op4
          (.lit 1) (.reg 31) (.lit 0) (.reg 33) hInvU3
          (by simp) (by simp)
          (by simp)
          (by simp [hfrU3 31 (by omega), hfrU3 33 (by omega), hrIf31, hrIf33, op4])
        rcases hpU4 : (dynEmbedUpdate E (.lit 1) (.reg 31) (.lit 0) (.reg 33)).exec inp stU3
          with ⟨stU4, sU4, mU4⟩
        rcases hEU4 : E.applyUpdateStep inpDB stE3 op4 with ⟨stE4, tu4, mEU4⟩
        rw [hpU4, hEU4] at hU4 hU4_ge; dsimp only at hU4 hU4_ge
        obtain ⟨hInvU4, hfrU4, _, hsU4_le, hmU4_le⟩ := hU4
        have hstE4_eq : (E.applyUpdates inpDB ops4 stE0).1 = stE4 := by
          rw [RAMDynamicEnumerator.applyUpdates_append_singleton]; dsimp only
          rw [hstE3_eq, hEU4]
        have htu4_le : tu4 ≤ UmaxN := by
          have := hU G ops3 op4 hval4
            (by rw [applyUpdateSeq_append_singleton, applyUpdateSeq_append_singleton,
              applyUpdateSeq_append_singleton]; exact hl3.le)
          dsimp only at this; rw [hPrepE] at this; dsimp only at this
          rw [hstE3_eq, hEU4] at this; exact this
        -- Peel `triStepBody E` execution
        have hBodyExec : (triStepBody E).exec inp stK0 =
            (stU4, sU1 + (3 + (sU2 + (1 + (sUC + ((if items.length ≠ 0 then 2 else 1) +
              (sU3 + sU4)))))),
             max mU1 (max (max (3 * n + k) (max (max (3 * n) (max 3 n)) k))
               (max mU2 (max 2 (max mUC (max (max items.length (if items.length ≠ 0 then 1 else 0))
                 (max mU3 mU4))))))) := by
          have hassign : ∀ r e s, (RAMProg.assign r e).exec inp s =
              (s.setReg r (e.eval inp s.regs), 1 + e.ops, e.maxVal inp s.regs) := fun _ _ _ ↦ rfl
          have hite : ∀ c p q s, (RAMProg.ite c p q).exec inp s =
              let r := if c.eval inp s.regs ≠ 0 then p.exec inp s else q.exec inp s
              (r.1, 1 + c.ops + r.2.1, max (c.maxVal inp s.regs) r.2.2) := fun _ _ _ _ ↦ rfl
          dsimp only [triStepBody, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
          rw [hseq, hpU1]; dsimp only
          rw [hseq, hassign]; dsimp [-ne_eq, -RAMProg.exec_seq]
          rw [hfrU1 0 (by omega), hfrU1 33 (by omega)]
          simp only [stK0, RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 33), hrK0]
          rw [show stU1.setReg 35 (3 * n + k) = stA2 from rfl, hseq, hpU2]; dsimp only
          rw [hseq, hassign]; dsimp [-ne_eq, -RAMProg.exec_seq]
          rw [show stU2.setReg 19 2 = stFuel from rfl, hseq, hpUC]; dsimp only
          rw [hseq, hite]
          simp only [RAMExpr.eval_reg,
            RAMExpr.ops_reg,
            RAMExpr.maxVal_reg,
            hr20UC]
          split_ifs with hne
          · dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
            have hIfEq : stUC.setReg 30 1 = stIf := by simp [stIf, hne]
            rw [hIfEq, hpU3]; dsimp only; rw [hpU4]
          · dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
            have hIfEq : stUC = stIf := by simp only [stIf, hne, ↓reduceIte]
            rw [hIfEq, hpU3]; dsimp only; rw [hpU4]
        have hSuccExec : RAMProg.execFor 33 ((triStepBody E).exec inp) (k + 1) 0 st1 =
            (stU4, sK + (1 + (sU1 + (3 + (sU2 + (1 + (sUC + ((if items.length ≠ 0 then 2 else 1) +
              (sU3 + sU4)))))))),
             max mK (max k (max mU1 (max (max (3 * n + k) (max (max (3 * n) (max 3 n)) k))
               (max mU2 (max 2 (max mUC (max (max items.length (if items.length ≠ 0 then 1 else 0))
                 (max mU3 mU4))))))))) := by
          rw [RAMProg.execFor_succ_zero, hrK]; dsimp only
          rw [show stK.setReg 33 k = stK0 from rfl, hBodyExec]
        -- Step budget into `T_tot`
        have hsSucc_T : sK + (1 + (sU1 + (3 + (sU2 + (1 + (sUC +
            ((if items.length ≠ 0 then 2 else 1) + (sU3 + sU4)))))))) ≤ sL := by
          have := hExecFor_mono (k + 1) hk
          rw [hSuccExec] at this; exact this
        have hutt4 : E.updatesTotalTime inpDB ops4 stE0 =
            E.updatesTotalTime inpDB ops stE0 + tu1 + tu2 + tu3 + tu4 := by
          simp only [ops4, ops3, ops2, ops1, RAMDynamicEnumerator.updatesTotalTime_append_singleton,
            hstE3_eq, hstE2_eq, hstE1_eq]
          change E.updatesTotalTime inpDB ops stE0 + (E.applyUpdateStep inpDB stE_k op1).2.1 +
            (E.applyUpdateStep inpDB stE1 op2).2.1 + (E.applyUpdateStep inpDB stE2 op3).2.1 +
            (E.applyUpdateStep inpDB stE3 op4).2.1 = _
          rw [hEU1, hEU2, hEU3, hEU4]
        have hutt1_T : (1 + sp0) + E.updatesTotalTime inpDB ops1 stE0 ≤ T_tot := by
          rw [RAMDynamicEnumerator.updatesTotalTime_append_singleton]
          change (1 + sp0) + (E.updatesTotalTime inpDB ops stE0 +
            (E.applyUpdateStep inpDB stE_k op1).2.1) ≤ T_tot
          rw [hEU1]; dsimp only; omega
        have hutt2_T : (1 + sp0) + E.updatesTotalTime inpDB ops2 stE0 ≤ T_tot := by
          rw [RAMDynamicEnumerator.updatesTotalTime_append_singleton,
            RAMDynamicEnumerator.updatesTotalTime_append_singleton, hstE1_eq]
          change (1 + sp0) + (E.updatesTotalTime inpDB ops stE0 +
            (E.applyUpdateStep inpDB stE_k op1).2.1 + (E.applyUpdateStep inpDB stE1 op2).2.1) ≤
              T_tot
          rw [hEU1, hEU2]; dsimp only; omega
        have hutt3_T : (1 + sp0) + E.updatesTotalTime inpDB ops3 stE0 ≤ T_tot := by
          rw [RAMDynamicEnumerator.updatesTotalTime_append_singleton,
            RAMDynamicEnumerator.updatesTotalTime_append_singleton,
            RAMDynamicEnumerator.updatesTotalTime_append_singleton, hstE2_eq, hstE1_eq]
          change (1 + sp0) + (E.updatesTotalTime inpDB ops stE0 +
            (E.applyUpdateStep inpDB stE_k op1).2.1 + (E.applyUpdateStep inpDB stE1 op2).2.1 +
            (E.applyUpdateStep inpDB stE2 op3).2.1) ≤ T_tot
          rw [hEU1, hEU2, hEU3]; dsimp only; omega
        have hutt4_T : (1 + sp0) + E.updatesTotalTime inpDB ops4 stE0 ≤ T_tot := by omega
        -- Word bounds for `mU1, mU2, mUC, mU3, mU4`
        have hmEU_W : ∀ (os : List DBUpdateOp) (op : DBUpdateOp) (stE' : RAMState)
            (hvo : ValidUpdateSeq D0.toDynGraphDB (os ++ [op]))
            (hma : opsMaxArg (os ++ [op]) ≤ 4 * n + 1)
            (hstE' : (E.applyUpdates inpDB os stE0).1 = stE')
            (ht : (1 + sp0) + E.updatesTotalTime inpDB (os ++ [op]) stE0 ≤ T_tot),
            ((max (max 15 (E.applyUpdateStep inpDB stE' op).2.2) (inpDB.baseBound + 1) + 2) ^ 2)
              ≤ W := by
          intro os op stE' hvo hma hstE' ht
          set B_o := max inpDB.baseBound (opsMaxArg (os ++ [op]))
          set t_o := (1 + sp0) + E.updatesTotalTime inpDB (os ++ [op]) stE0
          have hApO := hApprox D0 qFiveA (os ++ [op]) hvo
          dsimp only at hApO; rw [hPrepE] at hApO; dsimp only at hApO
          have hlast := E.updatesWordBounded_last inpDB inpDB.baseBound (1 + sp0) os op stE0
            hApO.2.2.2.2.1
          dsimp only at hlast; rw [hstE'] at hlast
          have htot_eq : (1 + sp0) + E.updatesTotalTime inpDB os stE0 +
              (E.applyUpdateStep inpDB stE' op).2.1 = t_o := by
            dsimp only [t_o]
            rw [RAMDynamicEnumerator.updatesTotalTime_append_singleton, hstE']; omega
          rw [htot_eq] at hlast
          have hwb := tri_wordBound_helper E.wExp B_in T_tot 0 0 B_o t_o
            E.hwExp h28_T (hBops_le hma) ht (Nat.zero_le _) (Nat.zero_le _)
          have hlast' : (E.applyUpdateStep inpDB stE' op).2.2 ≤ (B_o + (t_o + (0 + 2) * 0) + 2) ^
              E.wExp := by
            rw [Nat.mul_zero, Nat.add_zero]; exact hlast
          have hstep : max (max 15 (E.applyUpdateStep inpDB stE' op).2.2) (inpDB.baseBound + 1) ≤
              max (max 15 (max B_o ((B_o + (t_o + (0 + 2) * 0) + 2) ^ E.wExp))) (B_o + 1) :=
            max_le_max (max_le_max le_rfl (hlast'.trans (le_max_right _ _)))
              (Nat.add_le_add_right (le_max_left _ _) 1)
          exact (Nat.pow_le_pow_left (Nat.add_le_add_right hstep 2) 2).trans hwb
        have hk_W : k ≤ W := hSmall_Bin k (by
          have hkn : k ≤ 4 * n := (by omega : k ≤ 4 * n)
          exact hkn.trans (Nat.le_add_right _ _))
        have h3nk_W : 3 * n + k ≤ W := hSmall_Bin (3 * n + k) (by omega)
        have hitems_W : items.length ≤ W := hSmall_Bin items.length (by
          have : items.length ≤ 1 := hlen_items
          exact this.trans (Nat.le_add_left _ _))
        have hitems1_W : items.length + 1 ≤ W := hSmall_W (items.length + 1) (by
          have : items.length + 1 ≤ 30 := by
            have := hlen_items; omega
          exact this.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
        have hmU1_W : mU1 ≤ W := by
          refine hmU1_le.trans (max_le ?_ ?_)
          · simp only [RAMExpr.maxVal_lit, RAMExpr.maxVal_reg,
              stK0, hrK31, RAMState.setReg_regs_self,
              RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 33)]
            exact max_le h0_W (max_le h4n_W (max_le h0_W hk_W))
          · have h := hmEU_W ops op1 stE_k hval1 hmaxA1 rfl hutt1_T
            rwa [hEU1] at h
        have hmU2_W : mU2 ≤ W := by
          refine hmU2_le.trans (max_le ?_ ?_)
          · simp only [RAMExpr.maxVal_lit, RAMExpr.maxVal_reg,
              stA2, RAMState.setReg_regs_self,
              RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 35), hfrU1 32 (by omega), stK0,
              RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 33), hrK32]
            exact max_le h0_W (max_le h3nk_W (max_le h0_W h4n1_W))
          · have h := hmEU_W ops1 op2 stE1 hval2 hmaxA2 hstE1_eq hutt2_T
            rwa [hEU2] at h
        have hmU3_W : mU3 ≤ W := by
          refine hmU3_le.trans (max_le ?_ ?_)
          · simp only [RAMExpr.maxVal_lit, RAMExpr.maxVal_reg,
              hrIf35, hrIf32]
            exact max_le h1_W (max_le h3nk_W (max_le h0_W h4n1_W))
          · have h := hmEU_W ops2 op3 stE2 hval3 hmaxA3 hstE2_eq hutt3_T
            rwa [hEU3] at h
        have hmU4_W : mU4 ≤ W := by
          refine hmU4_le.trans (max_le ?_ ?_)
          · simp only [RAMExpr.maxVal_lit, RAMExpr.maxVal_reg,
              hfrU3 31 (by omega), hfrU3 33 (by omega), hrIf31, hrIf33]
            exact max_le h1_W (max_le h4n_W (max_le h0_W hk_W))
          · have h := hmEU_W ops3 op4 stE3 hval4 hmaxA4 hstE3_eq hutt4_T
            rwa [hEU4] at h
        have hmUC_W : mUC ≤ W := by
          have hMpre_W : M_pre ≤ W :=
            max_le (max_le (max_le hm0_W hm1_W) hmK_le)
              (max_le hn_W (max_le hmU1_W (max_le h3nk_W hmU2_W)))
          have hwb := tri_wordBound_helper E.wExp B_in T_tot items.length dMax
            (max inpDB.baseBound (opsMaxArg ops2))
            ((1 + sp0) + E.updatesTotalTime inpDB ops2 stE0)
            E.hwExp h28_T (hBops_le hmaxA2) hutt2_T hlen_items (by omega)
          have hsq_W : (max (max 15 (max (max inpDB.baseBound (opsMaxArg ops2))
              ((max inpDB.baseBound (opsMaxArg ops2) +
                (((1 + sp0) + E.updatesTotalTime inpDB ops2 stE0) + (items.length + 2) * dMax) +
                  2) ^
                E.wExp))) (inpDB.baseBound + 1) + 2) ^ 2 ≤ W :=
            (Nat.pow_le_pow_left (Nat.add_le_add_right
              (max_le (le_max_left _ _)
                ((Nat.add_le_add_right (le_max_left _ _) 1).trans (le_max_right _ _))) 2) 2).trans
              hwb
          have hR_W : R ≤ W := hSmall_W R (by
            have h1 : R + dMax ≤ sUC := hUC_ge
            have h2 : sUC ≤ sL := by omega
            have h3 : sL ≤ T_tot := by rw [hT_eq]; omega
            omega)
          have h3d_W : 3 * (items.length + 2) * dMax + 10 ≤ W := hSmall_W _ (by
            have h3d : 3 * (items.length + 2) * dMax + 10 ≤ 12 * dMax + 10 := by
              nlinarith only [hlen_items]
            have hd_sUC : dMax ≤ sUC := by omega
            have hs_sL : sUC ≤ sL := by omega
            have hs_T : sL ≤ T_tot := by rw [hT_eq]; omega
            omega)
          refine hmUC_le.trans (max_le h27_W (max_le ?_ h3d_W))
          exact max_le hMpre_W (max_le hR_W (max_le h2_W (max_le hitems1_W hsq_W)))
        -- Correctness of `r30`
        have hrU4_30 : stU4.regs 30 = if items.length ≠ 0 then 1 else stK.regs 30 := by
          rw [hfrU4 30 (by omega), hfrU3 30 (by omega)]
          dsimp only [stIf]; split_ifs
          · simp
          · rw [hfrUC 30 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega)]
            simp [stFuel, hfrU2 30 (by omega), stA2, hfrU1 30 (by omega), stK0]
        have hItems_iff : items.length ≠ 0 ↔
            ∃ j w : Fin G.n, G.adj u j = true ∧ G.adj j w = true ∧ G.adj u w = true := by
          rw [← hD2_is.approx_nonempty_iff hIsAp]
          constructor
          · intro hne
            have : items ≠ [] := List.length_pos_iff.mp (Nat.pos_of_ne_zero hne)
            rcases List.exists_mem_of_ne_nil items this with ⟨x, hx⟩
            exact ⟨x, List.mem_toFinset.mpr hx⟩
          · rintro ⟨x, hx⟩
            have hmem := List.mem_toFinset.mp hx
            exact Nat.ne_of_gt (List.length_pos_of_mem hmem)
        have hrU4_30_01 : stU4.regs 30 = 0 ∨ stU4.regs 30 = 1 := by
          rw [hrU4_30]; split_ifs
          · exact Or.inr rfl
          · exact hrK30_01
        have hrU4_30_iff : stU4.regs 30 = 1 ↔ ∃ u' : Fin G.n, u'.val < k + 1 ∧
            ∃ j w : Fin G.n, G.adj u' j = true ∧ G.adj j w = true ∧ G.adj u' w = true := by
          rw [hrU4_30]
          by_cases hne : items.length ≠ 0
          · simp only [eq_true hne, ↓reduceIte]
            exact ⟨fun _ ↦ ⟨u, by dsimp [u]; omega, hItems_iff.mp hne⟩, fun _ ↦ trivial⟩
          · simp only [eq_false hne, ↓reduceIte, hrK30_iff]
            constructor
            · rintro ⟨u', hu', htri⟩; exact ⟨u', by omega, htri⟩
            · rintro ⟨u', hu', htri⟩
              by_cases heq : u'.val = k
              · rw [show u' = u from Fin.ext heq] at htri
                exact (hne (hItems_iff.mpr htri)).elim
              · exact ⟨u', by omega, htri⟩
        -- Step count bound for iteration `k`
        have hsBody_le : 1 + (sU1 + (3 + (sU2 + (1 + (sUC + ((if items.length ≠ 0 then 2 else 1) +
            (sU3 + sU4))))))) ≤ 12 * UmaxN + 360 * DmaxN + 2 * R + 100 := by
          simp only [RAMExpr.ops_lit, RAMExpr.ops_reg] at hsU1_le hsU2_le hsU3_le hsU4_le
          have h120 : 120 * (items.length + 2) * dMax ≤ 360 * DmaxN := by
            calc 120 * (items.length + 2) * dMax
                ≤ 120 * 3 * DmaxN := Nat.mul_le_mul (Nat.mul_le_mul_left 120 (by omega)) hdMax_le
              _ = 360 * DmaxN := by ring
          split_ifs <;> omega
        have hsStep_k : (k + 1) * (12 * UmaxN + 360 * DmaxN + 2 * R + 100) =
            k * (12 * UmaxN + 360 * DmaxN + 2 * R + 100) +
              (12 * UmaxN + 360 * DmaxN + 2 * R + 100) := by ring
        -- Assemble induction step
        rw [hSuccExec]; dsimp only
        have hif_W : (if items.length ≠ 0 then 1 else 0) ≤ W := by
          split_ifs <;> [exact h1_W; exact h0_W]
        refine ⟨ops4, hval4,
          by simp only [ops4, ops3, ops2, ops1, applyUpdateSeq_append_singleton]; exact hTri4,
          hmaxA4, by rwa [hstE4_eq],
          by rw [hfrU4 0 (by omega), hfrU3 0 (by omega), hfrIf 0 (by omega) (by omega),
            hfrUC 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega)]; simp [stFuel, hfrU2 0 (by omega), stA2, hfrU1 0 (by omega),
              stK0, hrK0],
          by rw [hfrU4 31 (by omega), hfrU3 31 (by omega), hrIf31],
          by rw [hfrU4 32 (by omega), hfrU3 32 (by omega), hrIf32],
          hrU4_30_01, hrU4_30_iff,
          by
            rw [hutt4]
            have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
              huttK hU1_ge) hU2_ge) hU3_ge) hU4_ge
            have hrearr :
                sK + sU1 + sU2 + sU3 + sU4 ≤
                  sK + (1 + (sU1 + (3 + (sU2 + (1 + (sUC +
                    ((if items.length ≠ 0 then 2 else 1) + (sU3 + sU4)))))))) := by
              have hle : sU3 + sU4 ≤ (if items.length ≠ 0 then 2 else 1) + (sU3 + sU4) :=
                Nat.le_add_left _ _
              have hle1 : sU3 + sU4 ≤ sUC + ((if items.length ≠ 0 then 2 else 1) + (sU3 + sU4)) :=
                hle.trans (Nat.le_add_left _ _)
              have hle2 : sU2 + (sU3 + sU4) ≤ sU2 + (1 + (sUC +
                  ((if items.length ≠ 0 then 2 else 1) + (sU3 + sU4)))) :=
                Nat.add_le_add_left (hle1.trans (Nat.le_add_left _ _)) _
              have hle3 : sU1 + (sU2 + (sU3 + sU4)) ≤ sU1 + (3 + (sU2 + (1 + (sUC +
                  ((if items.length ≠ 0 then 2 else 1) + (sU3 + sU4)))))) :=
                Nat.add_le_add_left (hle2.trans (Nat.le_add_left _ _)) _
              have hle4 : sK + (sU1 + (sU2 + (sU3 + sU4))) ≤ sK + (1 + (sU1 + (3 + (sU2 + (1 +
                  (sUC + ((if items.length ≠ 0 then 2 else 1) + (sU3 + sU4)))))))) :=
                Nat.add_le_add_left (hle3.trans (Nat.le_add_left _ _)) _
              simpa [Nat.add_assoc] using hle4
            exact hsum.trans hrearr,
          (Nat.add_le_add hsK_le hsBody_le).trans_eq hsStep_k.symm, ?_⟩
        exact max_le hmK_le (max_le hk_W (max_le hmU1_W (max_le
          (max_le h3nk_W (max_le (max_le h3n_W (max_le h3_W hn_W)) hk_W))
          (max_le hmU2_W (max_le h2_W (max_le hmUC_W (max_le
            (max_le hitems_W hif_W) (max_le hmU3_W hmU4_W))))))))
    -- Extract result at `k = n`
    have hLoopN := hLoop n le_rfl
    clear hLoop
    rw [hrLoop] at hLoopN; dsimp only at hLoopN
    obtain ⟨_, _, _, _, _, _, _, _, hrL30_01, hrL30_iff, _, hsL_le, hmL_le⟩ := hLoopN
    have hWB : (triangleOfDynEnum E).WordBounded inp := by
      rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.runInit_eq]
      rw [hFullExec]; dsimp only [triangleOfDynEnum]
      change max m0 (max m1 (max (max n mL) (max (max 12 (max 0 (stL.regs 30))) 1))) ≤ W
      have hr30_le : stL.regs 30 ≤ 1 := by
        rcases hrL30_01 with h | h <;> simp [h]
      have h30_W : stL.regs 30 ≤ W := hSmall_Bin _ (hr30_le.trans (by apply Nat.le_add_left))
      exact max_le hm0_W (max_le hm1_W (max_le (max_le hn_W hmL_le)
        (max_le (max_le h12_W (max_le h0_W h30_W)) h1_W)))
    have hOutLen : ((triangleOfDynEnum E).evalRaw inp).bankLen 0 = 1 := by
      rw [WordRAM.evalRaw_eq, RAMInput.bankLen_eq, WordRAM.runInit_eq]
      rw [hFullExec]; simp [triangleOfDynEnum]
    have hOutRead : ((triangleOfDynEnum E).evalRaw inp).read 0 0 = stL.regs 30 := by
      rw [WordRAM.evalRaw_eq, RAMInput.read_eq, WordRAM.runInit_eq]
      rw [hFullExec]; simp [triangleOfDynEnum, RAMState.setMem_eq]
    have hDec : ((triangleOfDynEnum E).evalRaw inp).read 0 0 = 1 ↔ G.HasTriangle := by
      rw [hOutRead, hrL30_iff]
      constructor
      · rintro ⟨u, _, j, w, huj, hjw, huw⟩
        exact ⟨u, j, w, huj, hjw, huw⟩
      · rintro ⟨u, j, w, huj, hjw, huw⟩
        exact ⟨u, u.isLt, j, w, huj, hjw, huw⟩
    refine ⟨hWB, hOutLen, hDec, ?_⟩
    rw [hT_eq]
    dsimp only [UmaxN, DmaxN, n, R] at hsL_le ⊢
    omega
  exact ⟨fun G ↦ ⟨(hMain G).1, (hMain G).2.1, (hMain G).2.2.1⟩, fun G ↦ (hMain G).2.2.2⟩

end

end Papers.arxiv_2101_01945
