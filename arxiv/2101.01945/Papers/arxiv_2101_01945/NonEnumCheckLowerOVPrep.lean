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

public import Papers.arxiv_2101_01945.NonEnumCheckLowerOVGadget

import Papers.arxiv_2101_01945.CSRHelpers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.1 (Theorem 5.5 Word-RAM Instance Builder `ovBuildInstProg`)

Constructs and verifies the linear-time Word-RAM builder `ovBuildInstProg dbBank qBank` that,
given registers `r 0 = d`, `r 1 = dbOff`, `r 2 = dbM`, `r 3 = qOff`, `r 4 = qN`, `r 5 = baseB`
(with banks `baseB .. baseB + 4` freshly zeroed), populates `baseB .. baseB + 4` with the exact
5-bank Word-RAM encoding `encodeTestInst (ovDB X hX hd, ovQuery Y hY hd, 0, 1)` in
`O((dbM + qN) * d)` steps.

Using `(dbBank, qBank) = (1, 2)` builds `(ovDB A_c, ovQuery B, 0, 1)` for the
`O(|D|^2 + |q|^{2 - ε})` branch, while `(dbBank, qBank) = (2, 1)` builds
`(ovDB B, ovQuery A_c, 0, 1)` for the `O(|D|^{2 - ε} + |q|^2)` branch.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Sliced Vector Families and CSR Block Helpers -/

/-- Slice `m` consecutive vectors starting at row `off` from an `n × d` Boolean table. -/
@[expose] def ovSlice {n d : ℕ} (A : Fin n → Fin d → Bool) (off m : ℕ) (h : off + m ≤ n) :
    Fin m → Fin d → Bool :=
  fun i k ↦ A ⟨off + i.val, by omega⟩ k

theorem ovSlice_eq {n d : ℕ} (A : Fin n → Fin d → Bool) (off m : ℕ) (h : off + m ≤ n) :
    ovSlice A off m h = fun i k ↦ A ⟨off + i.val, by omega⟩ k := rfl

/-- Block-level CSR invariant for `ovDB X hm hd` written into offset bank `bOff` and target bank
`bEdg` with edge cursor `curReg = 18`. -/
@[expose] def ovBlocksOk {m d : ℕ} (X : Fin m → Fin d → Bool) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (bOff bEdg uptoV : ℕ) (s : RAMState) : Prop :=
  (0 < uptoV → s.mem bOff 0 = 0) ∧
  (∀ u < uptoV, ∀ c < 4,
    let idx := 4 * u + c
    let nextOff := if idx + 1 = 4 * uptoV then s.regs 18 else s.mem bOff (idx + 1)
    let lst := ovBlkList X hm hd u c
    nextOff = s.mem bOff idx + lst.length ∧
    ∀ k (hk : k < lst.length), s.mem bEdg (s.mem bOff idx + k) = lst[k]) ∧
  (∀ a ≥ 4 * uptoV, s.mem bOff a = 0) ∧
  (∀ a ≥ s.regs 18, s.mem bEdg a = 0)

theorem ovBlocksOk_off_le {m d : ℕ} (X : Fin m → Fin d → Bool) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (bOff bEdg uptoV : ℕ) (s : RAMState) (h : ovBlocksOk X hm hd bOff bEdg uptoV s) :
    ∀ idx < 4 * uptoV, s.mem bOff idx ≤ s.regs 18 := by
  have hwalk : ∀ step idx, idx + step ≤ 4 * uptoV →
      s.mem bOff idx ≤ (if idx + step = 4 * uptoV then s.regs 18 else s.mem bOff (idx + step)) := by
    intro step
    induction step with
    | zero =>
      intro idx hs
      by_cases he : idx = 4 * uptoV
      · simp [he, h.2.2.1 _ le_rfl]
      · simp [he]
    | succ step ih =>
      intro idx hs
      have hidx_lt : idx < 4 * uptoV := by omega
      have h1 := h.2.1 (idx / 4) (by omega) (idx % 4) (Nat.mod_lt _ (by omega))
      have hidx_eq : 4 * (idx / 4) + idx % 4 = idx := Nat.div_add_mod idx 4
      rw [hidx_eq] at h1
      have hstep : s.mem bOff idx ≤
          (if idx + 1 = 4 * uptoV then s.regs 18 else s.mem bOff (idx + 1)) := by omega
      by_cases h1eq : idx + 1 = 4 * uptoV
      · have hs0 : step = 0 := by omega
        subst hs0; simpa [h1eq] using hstep
      · simp only [h1eq, ↓reduceIte] at hstep
        have h2 := ih (idx + 1) (by omega)
        rw [show idx + 1 + step = idx + (step + 1) by omega] at h2
        exact hstep.trans h2
  intro idx hidx
  have h1 := hwalk (4 * uptoV - idx) idx (by omega)
  rw [show idx + (4 * uptoV - idx) = 4 * uptoV by omega] at h1
  simpa using h1

theorem seqList_append_exec_ov (inp : RAMInput) (l₁ l₂ : List RAMProg) (s : RAMState) :
    (RAMProg.seqList (l₁ ++ l₂)).exec inp s =
      let r1 := (RAMProg.seqList l₁).exec inp s
      let r2 := (RAMProg.seqList l₂).exec inp r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := by
  induction l₁ generalizing s with
  | nil => simp
  | cons hd tl ih =>
    cases tl with
    | nil =>
      cases l₂ with
      | nil => simp
      | cons b bs => simp only [List.singleton_append,
                     RAMProg.seqList_singleton, RAMProg.seqList_cons_cons,
                     RAMProg.exec_seq]
    | cons a as =>
      simp only [List.cons_append,
        RAMProg.seqList_cons_cons,
        RAMProg.exec_seq]
      rw [← List.cons_append, ih]
      dsimp only
      refine Prod.ext rfl
        (Prod.ext (by dsimp only; simp only [Nat.add_assoc])
          (by dsimp only; simp only [max_assoc]))

/-! ### 2. Word-RAM Program `ovBuildDBProg` and Its Exact Specification -/

/-- Word-RAM program building the 3 CSR banks of `ovDB X hm hd` into banks `baseB`, `baseB + 1`,
`baseB + 2` (`baseB = r 5`), reading rows `r 1 .. r 1 + r 2 - 1` of dimension `r 0` from input
bank `dbBank`. Sets length registers `r 6..8` and bank registers `r 11..13`, using only scratch
registers `17..25`. -/
@[expose] def ovBuildDBProg (dbBank : ℕ) : RAMProg :=
  RAMProg.seqList
    [ -- N = 2 + dbM * (d + 1), bOff = baseB + 1, bEdg = baseB + 2
      .assign 17 (.binOp .add (.lit 2) (.binOp .mul (.reg 2) (.binOp .add (.reg 0) (.lit 1))))
    , .assign 11 (.reg 5)
    , .assign 12 (.binOp .add (.reg 5) (.lit 1))
    , .assign 13 (.binOp .add (.reg 5) (.lit 2))
    , .assign 18 (.lit 0)
    -- Vertex 0 (s): off[0..3] = 0; edge[0..dbM-1] = 2 + i * (d + 1)
    , .store (.reg 12) (.lit 0) (.lit 0)
    , .store (.reg 12) (.lit 1) (.lit 0)
    , .store (.reg 12) (.lit 2) (.lit 0)
    , .store (.reg 12) (.lit 3) (.lit 0)
    , .forRange 19 (.reg 2)
        (.store (.reg 13) (.reg 19)
          (.binOp .add (.lit 2) (.binOp .mul (.reg 19) (.binOp .add (.reg 0) (.lit 1)))))
    , .assign 18 (.reg 2)
    -- Vertex 1 (t): off[4..7] = cur
    , .store (.reg 12) (.lit 4) (.reg 18)
    , .store (.reg 12) (.lit 5) (.reg 18)
    , .store (.reg 12) (.lit 6) (.reg 18)
    , .store (.reg 12) (.lit 7) (.reg 18)
    -- Vertices 2 + i * (d + 1) + j for i = 0 .. dbM - 1
    , .forRange 19 (.reg 2)
        (RAMProg.seqList
          [ .forRange 20 (.reg 0)
              (RAMProg.seqList
                [ .assign 21 (.binOp .add (.binOp .add (.lit 2)
                    (.binOp .mul (.reg 19) (.binOp .add (.reg 0) (.lit 1)))) (.reg 20))
                , .assign 22 (.binOp .mul (.lit 4) (.reg 21))
                , .store (.reg 12) (.reg 22) (.reg 18)
                , .store (.reg 12) (.binOp .add (.reg 22) (.lit 1)) (.reg 18)
                , .store (.reg 13) (.reg 18) (.binOp .add (.reg 21) (.lit 1))
                , .assign 18 (.binOp .add (.reg 18) (.lit 1))
                , .store (.reg 12) (.binOp .add (.reg 22) (.lit 2)) (.reg 18)
                , .readIn 23 dbBank
                    (.binOp .add (.binOp .mul (.binOp .add (.reg 1) (.reg 19)) (.reg 0)) (.reg 20))
                , .ite (.binOp .eq (.reg 23) (.lit 0))
                    (RAMProg.seqList
                      [ .store (.reg 13) (.reg 18) (.binOp .add (.reg 21) (.lit 1))
                      , .assign 18 (.binOp .add (.reg 18) (.lit 1))
                      ])
                    .skip
                , .store (.reg 12) (.binOp .add (.reg 22) (.lit 3)) (.reg 18)
                ])
          -- Vertex j = d: 2 + i * (d + 1) + d has single #-edge to 1
          , .assign 21 (.binOp .add (.binOp .add (.lit 2)
              (.binOp .mul (.reg 19) (.binOp .add (.reg 0) (.lit 1)))) (.reg 0))
          , .assign 22 (.binOp .mul (.lit 4) (.reg 21))
          , .store (.reg 12) (.reg 22) (.reg 18)
          , .store (.reg 12) (.binOp .add (.reg 22) (.lit 1)) (.reg 18)
          , .store (.reg 12) (.binOp .add (.reg 22) (.lit 2)) (.reg 18)
          , .store (.reg 12) (.binOp .add (.reg 22) (.lit 3)) (.reg 18)
          , .store (.reg 13) (.reg 18) (.lit 1)
          , .assign 18 (.binOp .add (.reg 18) (.lit 1))
          ])
    -- Final offset, Bank 0 metadata, and length registers
    , .store (.reg 12) (.binOp .mul (.lit 4) (.reg 17)) (.reg 18)
    , .store (.reg 11) (.lit 0) (.reg 17)
    , .store (.reg 11) (.lit 1) (.lit 4)
    , .store (.reg 11) (.lit 2) (.reg 18)
    , .assign 6 (.lit 3)
    , .assign 7 (.binOp .add (.binOp .mul (.lit 4) (.reg 17)) (.lit 1))
    , .assign 8 (.reg 18)
    ]

/-- Helper connecting `ovBlocksOk` at `uptoV = N` to exact `encodeAdjGraph` reads. -/
private theorem ovBlocksOk_to_csr {m d : ℕ} (X : Fin m → Fin d → Bool) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (bOff bEdg : ℕ) (s : RAMState)
    (h : ovBlocksOk X hm hd bOff bEdg (2 + m * (d + 1)) s) :
    let D := ovDB X hm hd
    let N := 2 + m * (d + 1)
    (∀ i < 4 * N, s.mem bOff i = (encodeAdjGraph D.toAdjSigmaGraph).read 1 i) ∧
    (∀ p < D.toGraphDB.edges.card, s.mem bEdg p = (encodeAdjGraph D.toAdjSigmaGraph).read 2 p) ∧
    s.regs 18 = D.toGraphDB.edges.card := by
  intro D N
  have hspec := encodeAdjGraph_spec D.toAdjSigmaGraph
  dsimp only at hspec
  have hD_N : D.toAdjSigmaGraph.numVerts = N := rfl
  have hD_K : Fintype.card (Fin 3) + 1 = 4 := by decide
  let offV : ℕ → ℕ := fun i ↦ if i = 4 * N then s.regs 18 else s.mem bOff i
  have hblk : ∀ u < N, ∀ c < 4,
      let idx := 4 * u + c
      let lst := ovBlkList X hm hd u c
      offV (idx + 1) = offV idx + lst.length ∧
      ∀ k (hk : k < lst.length), s.mem bEdg (offV idx + k) = lst[k] := by
    intro u hu c hc
    have hb := h.2.1 u hu c hc
    have hne : 4 * u + c ≠ 4 * N := by omega
    simpa [offV, hne] using hb
  have hlst_eq : ∀ u (hu : u < N) c (hc : c < 4),
      ovBlkList X hm hd u c =
        (D.adj ⟨u, hu⟩ ((optionCode (Sym := Fin 3)).symm ⟨c, by simp [hc]⟩)).map Fin.val :=
    fun u hu c hc ↦ ovBlkList_of_lt X hm hd u c hu hc
  have hoff_eq : ∀ i ≤ 4 * N, offV i = (encodeAdjGraph D.toAdjSigmaGraph).read 1 i := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [offV, show (0 : ℕ) ≠ 4 * N by omega, ↓reduceIte]
      rw [h.1 (by omega : 0 < N), hspec.2.2.2.2.2.2.1]
    | succ i ih =>
      intro hi
      have hi_lt : i < 4 * N := by omega
      have hu : i / 4 < N := by omega
      have hc : i % 4 < 4 := Nat.mod_lt _ (by omega)
      have heq : 4 * (i / 4) + i % 4 = i := Nat.div_add_mod i 4
      have hstep := (hblk (i / 4) hu (i % 4) hc).1
      rw [heq] at hstep
      have hadj := encodeAdjGraph_read_block D.toAdjSigmaGraph ⟨i / 4, hu⟩
        ⟨i % 4, by simp [hc]⟩
      dsimp only at hadj
      have hidx : (⟨i / 4, hu⟩ : Fin N).val * (Fintype.card (Fin 3) + 1) +
          (⟨i % 4, by simp [hc]⟩ : Fin (Fintype.card (Fin 3) + 1)).val = i := by
        dsimp only; rw [hD_K]; omega
      rw [hidx] at hadj
      rw [hstep, ih (by omega), hlst_eq (i / 4) hu (i % 4) hc]
      exact hadj.1.symm
  have hcur_eq : s.regs 18 = D.toGraphDB.edges.card := by
    have h4N_eq : s.regs 18 = offV (4 * N) := by simp [offV]
    rw [h4N_eq, hoff_eq (4 * N) le_rfl]
    have h4N : 4 * N = D.toAdjSigmaGraph.numVerts * (Fintype.card (Fin 3) + 1) := by
      rw [hD_N, hD_K]; ring
    rw [h4N, hspec.2.2.2.2.2.2.2.1]
    rfl
  refine ⟨fun i hi ↦ by simpa [offV, show i ≠ 4 * N by omega] using hoff_eq i (by omega),
    ?_, hcur_eq⟩
  intro p hp
  have hp_lt : p < (encodeAdjGraph D.toAdjSigmaGraph).read 1 (4 * N) := by
    rw [← hoff_eq (4 * N) le_rfl]; simp only [offV, ↓reduceIte]; rw [hcur_eq]; exact hp
  have hfind : ∀ t ≤ 4 * N, p < (encodeAdjGraph D.toAdjSigmaGraph).read 1 t →
      ∃ idx < t, (encodeAdjGraph D.toAdjSigmaGraph).read 1 idx ≤ p ∧
        p < (encodeAdjGraph D.toAdjSigmaGraph).read 1 (idx + 1) := by
    intro t
    induction t with
    | zero => intro _ h0; rw [hspec.2.2.2.2.2.2.1] at h0; omega
    | succ t ih =>
      intro ht hp1
      by_cases hle : (encodeAdjGraph D.toAdjSigmaGraph).read 1 t ≤ p
      · exact ⟨t, Nat.lt_succ_self t, hle, hp1⟩
      · obtain ⟨idx, hidx, h1, h2⟩ := ih (by omega) (by omega)
        exact ⟨idx, by omega, h1, h2⟩
  obtain ⟨idx, hidx_lt, hp_lo, hp_hi⟩ := hfind (4 * N) le_rfl hp_lt
  have hu : idx / 4 < N := by omega
  have hc : idx % 4 < 4 := Nat.mod_lt _ (by omega)
  have heq : 4 * (idx / 4) + idx % 4 = idx := Nat.div_add_mod idx 4
  have hadj := encodeAdjGraph_read_block D.toAdjSigmaGraph ⟨idx / 4, hu⟩
    ⟨idx % 4, by simp [hc]⟩
  dsimp only at hadj
  have hidx_eq : (⟨idx / 4, hu⟩ : Fin N).val * (Fintype.card (Fin 3) + 1) +
      (⟨idx % 4, by simp [hc]⟩ : Fin (Fintype.card (Fin 3) + 1)).val = idx := by
    dsimp only; rw [hD_K]; omega
  rw [hidx_eq] at hadj
  set k := p - (encodeAdjGraph D.toAdjSigmaGraph).read 1 idx
  have hk_lt : k < ((D.adj ⟨idx / 4, hu⟩
      ((optionCode (Sym := Fin 3)).symm ⟨idx % 4, by simp [hc]⟩)).map Fin.val).length := by
    omega
  have hp_eq : offV idx + k = p := by rw [hoff_eq idx (by omega)]; omega
  have hmem := (hblk (idx / 4) hu (idx % 4) hc).2
  rw [heq, hlst_eq (idx / 4) hu (idx % 4) hc] at hmem
  rw [← hp_eq, hmem k hk_lt]
  rw [← hoff_eq idx (by omega)] at hadj
  exact (hadj.2 k hk_lt).symm

private def ovBuildBaseInv (st : RAMState) (baseB N : ℕ) (s : RAMState) : Prop :=
  (∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 11 → r ≠ 12 → r ≠ 13 → (r < 17 ∨ 26 ≤ r) →
    s.regs r = st.regs r) ∧
  (∀ b, b ≠ baseB → b ≠ baseB + 1 → b ≠ baseB + 2 → ∀ a, s.mem b a = st.mem b a) ∧
  (∀ a, s.mem baseB a = 0) ∧
  s.regs 11 = baseB ∧ s.regs 12 = baseB + 1 ∧ s.regs 13 = baseB + 2 ∧ s.regs 17 = N

private def ovBuildInnerBody (dbBank : ℕ) : RAMProg := RAMProg.seqList
  [ .assign 21 (.binOp .add (.binOp .add (.lit 2)
      (.binOp .mul (.reg 19) (.binOp .add (.reg 0) (.lit 1)))) (.reg 20))
  , .assign 22 (.binOp .mul (.lit 4) (.reg 21))
  , .store (.reg 12) (.reg 22) (.reg 18)
  , .store (.reg 12) (.binOp .add (.reg 22) (.lit 1)) (.reg 18)
  , .store (.reg 13) (.reg 18) (.binOp .add (.reg 21) (.lit 1))
  , .assign 18 (.binOp .add (.reg 18) (.lit 1))
  , .store (.reg 12) (.binOp .add (.reg 22) (.lit 2)) (.reg 18)
  , .readIn 23 dbBank
      (.binOp .add (.binOp .mul (.binOp .add (.reg 1) (.reg 19)) (.reg 0)) (.reg 20))
  , .ite (.binOp .eq (.reg 23) (.lit 0))
      (RAMProg.seqList
        [ .store (.reg 13) (.reg 18) (.binOp .add (.reg 21) (.lit 1))
        , .assign 18 (.binOp .add (.reg 18) (.lit 1))
        ])
      .skip
  , .store (.reg 12) (.binOp .add (.reg 22) (.lit 3)) (.reg 18)
  ]

private lemma ovBuild_bound_facts {baseB dbOff m d : ℕ} (hm : 1 ≤ m) :
    let B := max (baseB + 2) (max ((dbOff + m) * d + 10) (10 * m * (d + 1) + 20))
    baseB + 2 ≤ B ∧ (dbOff + m) * d + 10 ≤ B ∧ 10 * m * (d + 1) + 20 ≤ B ∧
      10 * m * (d + 1) = 10 * (m * (d + 1)) ∧ m ≤ m * (d + 1) ∧ d + 1 ≤ m * (d + 1) ∧
      4 * (2 + m * (d + 1)) + 1 ≤ B := by
  intro B
  have h1 : baseB + 2 ≤ B := le_max_left _ _
  have h2 : (dbOff + m) * d + 10 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : 10 * m * (d + 1) + 20 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have h4 : 10 * m * (d + 1) = 10 * (m * (d + 1)) := by ring
  have h5 : m ≤ m * (d + 1) := Nat.le_mul_of_pos_right m (by omega)
  have h6 : d + 1 ≤ m * (d + 1) := Nat.le_mul_of_pos_left (d + 1) hm
  exact ⟨h1, h2, h3, h4, h5, h6, by omega⟩

private theorem ovBuildInner_step (dbBank : ℕ) (inp : RAMInput) (st : RAMState)
    {m d : ℕ} (X : Fin m → Fin d → Bool) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (dbOff baseB : ℕ)
    (hr0 : st.regs 0 = d) (hr1 : st.regs 1 = dbOff)
    (hdb : ∀ (i : Fin m) (j : Fin d),
      inp.read dbBank ((dbOff + i.val) * d + j.val) = if X i j then 1 else 0)
    (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < d) (s : RAMState)
    (hIB : ovBuildBaseInv st baseB (2 + m * (d + 1)) s)
    (h19 : s.regs 19 = i)
    (hcur : s.regs 18 ≤ m + 2 * i * (d + 1) + 2 * j)
    (hblk : ovBlocksOk X hm hd (baseB + 1) (baseB + 2) (2 + i * (d + 1) + j) s) :
    let B := max (baseB + 2) (max ((dbOff + m) * d + 10) (10 * m * (d + 1) + 20))
    let (s', stp, mw) := (ovBuildInnerBody dbBank).exec inp (s.setReg 20 j)
    (ovBuildBaseInv st baseB (2 + m * (d + 1)) s' ∧ s'.regs 19 = i ∧
      s'.regs 18 ≤ m + 2 * i * (d + 1) + 2 * (j + 1) ∧
      ovBlocksOk X hm hd (baseB + 1) (baseB + 2) (2 + i * (d + 1) + (j + 1)) s') ∧
    stp ≤ 32 ∧ mw ≤ B := by
  intro B
  set N := 2 + m * (d + 1)
  obtain ⟨hB_b, hB_in, hB_sz, h10md, hm_le_md, hd1_le_md, hN_le⟩ :=
    ovBuild_bound_facts (baseB := baseB) (dbOff := dbOff) (d := d) hm
  have hdbOff_le : dbOff + m ≤ (dbOff + m) * d := by
    calc dbOff + m = (dbOff + m) * 1 := (Nat.mul_one _).symm
      _ ≤ (dbOff + m) * d := Nat.mul_le_mul_left _ hd
  have hmd1 : m * (d + 1) = m * d + m := by ring
  set cur := s.regs 18
  set u := 2 + i * (d + 1) + j
  set bit := inp.read dbBank ((dbOff + i) * d + j)
  have hbit_eq : bit = if X ⟨i, hi⟩ ⟨j, hj⟩ then 1 else 0 := hdb ⟨i, hi⟩ ⟨j, hj⟩
  have hd' : s.regs 0 = d := (hIB.1 0 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)).trans hr0
  have hoff' : s.regs 1 = dbOff := (hIB.1 1 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)).trans hr1
  have hid1 : i * (d + 1) + (d + 1) ≤ m * (d + 1) := by
    have := Nat.mul_le_mul_right (d + 1) hi
    linarith
  have hu_lt : u < N := by omega
  have hcur_le : cur + 2 ≤ B := by
    have h2i : 2 * i * (d + 1) = 2 * (i * (d + 1)) := by ring
    omega
  have haddr_le : (dbOff + i) * d + j ≤ B := by
    have : (dbOff + i + 1) * d ≤ (dbOff + m) * d := Nat.mul_le_mul_right d (by omega)
    have : (dbOff + i + 1) * d = (dbOff + i) * d + d := by ring
    omega
  have hmod_u : (u - 2) % (d + 1) = j := by
    rw [show u - 2 = j + i * (d + 1) by omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]
  have hdiv_u : (u - 2) / (d + 1) = i := by
    rw [show u - 2 = j + i * (d + 1) by omega,
      Nat.add_mul_div_right _ _ (by omega : 0 < d + 1),
      Nat.div_eq_of_lt (by omega), Nat.zero_add]
  let sPre := ((((((((s.setReg 20 j).setReg 21 u).setReg 22 (4 * u)).setMem (baseB + 1)
    (4 * u) cur).setMem (baseB + 1) (4 * u + 1) cur).setMem (baseB + 2) cur
    (u + 1)).setReg 18 (cur + 1)).setMem (baseB + 1) (4 * u + 2) (cur + 1)).setReg 23 bit
  have hpre_eq : (RAMProg.seqList
      [ .assign 21 (.binOp .add (.binOp .add (.lit 2)
          (.binOp .mul (.reg 19) (.binOp .add (.reg 0) (.lit 1)))) (.reg 20))
      , .assign 22 (.binOp .mul (.lit 4) (.reg 21))
      , .store (.reg 12) (.reg 22) (.reg 18)
      , .store (.reg 12) (.binOp .add (.reg 22) (.lit 1)) (.reg 18)
      , .store (.reg 13) (.reg 18) (.binOp .add (.reg 21) (.lit 1))
      , .assign 18 (.binOp .add (.reg 18) (.lit 1))
      , .store (.reg 12) (.binOp .add (.reg 22) (.lit 2)) (.reg 18)
      , .readIn 23 dbBank
          (.binOp .add (.binOp .mul (.binOp .add (.reg 1) (.reg 19)) (.reg 0)) (.reg 20))
      ]).exec inp (s.setReg 20 j) =
      (sPre, 20,
        max (max u (max (max (2 + i * (d + 1)) (max 2 (max (i * (d + 1))
            (max i (max (d + 1) (max d 1)))))) j))
          (max (max (4 * u) (max 4 u))
            (max (max (baseB + 1) (max (4 * u) cur))
              (max (max (baseB + 1) (max (max (4 * u + 1) (max (4 * u) 1)) cur))
                (max (max (baseB + 2) (max cur (max (u + 1) (max u 1))))
                  (max (max (cur + 1) (max cur 1))
                    (max (max (baseB + 1)
                      (max (max (4 * u + 2) (max (4 * u) 2)) (cur + 1)))
                      (max (max ((dbOff + i) * d + j)
                        (max (max ((dbOff + i) * d)
                          (max (max (dbOff + i) (max dbOff i)) d)) j)) bit)))))))) := by
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setReg_regs_self, RAMState.setMem_regs,
      RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 20),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 20),
      RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 22),
      RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 21),
      RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 20),
      RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 18),
      RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 22),
      RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 21),
      RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 20),
      RAMState.setReg_regs_ne _ (by decide : (18 : ℕ) ≠ 22),
      RAMState.setReg_regs_ne _ (by decide : (18 : ℕ) ≠ 21),
      RAMState.setReg_regs_ne _ (by decide : (18 : ℕ) ≠ 20),
      RAMState.setReg_regs_ne _ (by decide : (21 : ℕ) ≠ 22),
      RAMState.setReg_regs_ne _ (by decide : (22 : ℕ) ≠ 18),
      RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 18),
      RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 22),
      RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 21),
      RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 20),
      RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 18),
      RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 22),
      RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 21),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 18),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 22),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 21),
      RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 18),
      RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 22),
      RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 21),
      h19, hd', hoff', hIB.2.2.2.2.1, hIB.2.2.2.2.2.1, cur, u, bit, sPre]
  let tail2 : List RAMProg :=
    [ .ite (.binOp .eq (.reg 23) (.lit 0))
        (RAMProg.seqList
          [ .store (.reg 13) (.reg 18) (.binOp .add (.reg 21) (.lit 1))
          , .assign 18 (.binOp .add (.reg 18) (.lit 1))
          ])
        .skip
    , .store (.reg 12) (.binOp .add (.reg 22) (.lit 3)) (.reg 18)
    ]
  have hspIn : ovBuildInnerBody dbBank = RAMProg.seqList
      ([ .assign 21 (.binOp .add (.binOp .add (.lit 2)
          (.binOp .mul (.reg 19) (.binOp .add (.reg 0) (.lit 1)))) (.reg 20))
      , .assign 22 (.binOp .mul (.lit 4) (.reg 21))
      , .store (.reg 12) (.reg 22) (.reg 18)
      , .store (.reg 12) (.binOp .add (.reg 22) (.lit 1)) (.reg 18)
      , .store (.reg 13) (.reg 18) (.binOp .add (.reg 21) (.lit 1))
      , .assign 18 (.binOp .add (.reg 18) (.lit 1))
      , .store (.reg 12) (.binOp .add (.reg 22) (.lit 2)) (.reg 18)
      , .readIn 23 dbBank
          (.binOp .add (.binOp .mul (.binOp .add (.reg 1) (.reg 19)) (.reg 0)) (.reg 20))
      ] ++ tail2) := rfl
  rw [hspIn, seqList_append_exec_ov, hpre_eq]; dsimp only
  have hsPre_regs : sPre.regs 12 = baseB + 1 ∧ sPre.regs 13 = baseB + 2 ∧
      sPre.regs 18 = cur + 1 ∧ sPre.regs 21 = u ∧ sPre.regs 22 = 4 * u ∧
      sPre.regs 23 = bit := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [sPre, RAMState.setMem_regs, hIB.2.2.2.2.1, hIB.2.2.2.2.2.1]
  have htail2 : (RAMProg.seqList tail2).exec inp sPre =
      let sAfter :=
        if X ⟨i, hi⟩ ⟨j, hj⟩ = false then
          ((sPre.setMem (baseB + 2) (cur + 1) (u + 1)).setReg 18 (cur + 2)).setMem
            (baseB + 1) (4 * u + 3) (cur + 2)
        else
          sPre.setMem (baseB + 1) (4 * u + 3) (cur + 1)
      (sAfter, if X ⟨i, hi⟩ ⟨j, hj⟩ = false then 8 else 4,
        max (max (max (if bit = 0 then 1 else 0) (max bit 0))
          (if X ⟨i, hi⟩ ⟨j, hj⟩ = false then
            max (max (baseB + 2) (max (cur + 1) (max (u + 1) (max u 1))))
              (max (cur + 2) (max (cur + 1) 1))
          else 0))
          (max (baseB + 1) (max (max (4 * u + 3) (max (4 * u) 3))
            (if X ⟨i, hi⟩ ⟨j, hj⟩ = false then cur + 2 else cur + 1)))) := by
    dsimp [-ne_eq, tail2, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [hsPre_regs.2.1, hsPre_regs.2.2.1, hsPre_regs.2.2.2.1,
      hsPre_regs.2.2.2.2.2]
    cases hX : X ⟨i, hi⟩ ⟨j, hj⟩
    · have hb0 : bit = 0 := by simp [hbit_eq, hX]
      simp [hb0, RAMState.setMem_regs, hsPre_regs.1, hsPre_regs.2.2.2.2.1]
    · have hb1 : bit = 1 := by simp [hbit_eq, hX]
      simp [hb1, hsPre_regs.1, hsPre_regs.2.2.1, hsPre_regs.2.2.2.2.1]
  rw [htail2]; dsimp only
  have hbit1 : bit ≤ 1 := by rw [hbit_eq]; split_ifs <;> omega
  have hmPre_le : max (max u (max (max (2 + i * (d + 1)) (max 2 (max (i * (d + 1))
      (max i (max (d + 1) (max d 1)))))) j))
    (max (max (4 * u) (max 4 u))
      (max (max (baseB + 1) (max (4 * u) cur))
        (max (max (baseB + 1) (max (max (4 * u + 1) (max (4 * u) 1)) cur))
          (max (max (baseB + 2) (max cur (max (u + 1) (max u 1))))
            (max (max (cur + 1) (max cur 1))
              (max (max (baseB + 1)
                (max (max (4 * u + 2) (max (4 * u) 2)) (cur + 1)))
                (max (max ((dbOff + i) * d + j)
                  (max (max ((dbOff + i) * d)
                    (max (max (dbOff + i) (max dbOff i)) d)) j)) bit))))))) ≤ B := by
    repeat first | apply max_le | omega
  have hsPre_base : ovBuildBaseInv st baseB N sPre :=
    ⟨fun r h6 h7 h8 h11 h12 h13 h17 ↦ by
      simp [sPre, RAMState.setMem_regs,
        RAMState.setReg_regs_ne _ (by omega : r ≠ 18),
        RAMState.setReg_regs_ne _ (by omega : r ≠ 23),
        RAMState.setReg_regs_ne _ (by omega : r ≠ 22),
        RAMState.setReg_regs_ne _ (by omega : r ≠ 21),
        RAMState.setReg_regs_ne _ (by omega : r ≠ 20),
        hIB.1 r h6 h7 h8 h11 h12 h13 h17],
     fun b hb0 hb1 hb2 a ↦ by simp [sPre, RAMState.setMem_eq, hb1, hb2, hIB.2.1 b hb0 hb1 hb2 a],
     fun a ↦ by simp [sPre, RAMState.setMem_eq, hIB.2.2.1 a],
     by simp [sPre, RAMState.setMem_regs, hIB.2.2.2.1],
     by simp [sPre, RAMState.setMem_regs, hIB.2.2.2.2.1],
     by simp [sPre, RAMState.setMem_regs, hIB.2.2.2.2.2.1],
     by simp [sPre, RAMState.setMem_regs, hIB.2.2.2.2.2.2]⟩
  have hsPre_19 : sPre.regs 19 = i := by simp [sPre, RAMState.setMem_regs, h19]
  have hsPre_m1 : ∀ x, sPre.mem (baseB + 1) x =
      if x = 4 * u + 2 then cur + 1
      else if x = 4 * u + 1 then cur
      else if x = 4 * u then cur
      else s.mem (baseB + 1) x := fun x ↦ by
    simp [sPre, RAMState.setMem_eq]
  have hsPre_m2 : ∀ x, sPre.mem (baseB + 2) x =
      if x = cur then u + 1 else s.mem (baseB + 2) x := fun x ↦ by
    simp [sPre, RAMState.setMem_eq]
  have hblk_off_le := ovBlocksOk_off_le X hm hd (baseB + 1) (baseB + 2) u s hblk
  cases hX : X ⟨i, hi⟩ ⟨j, hj⟩
  · simp only [↓reduceIte]
    refine ⟨⟨⟨fun r h6 h7 h8 h11 h12 h13 h17 ↦ by
        simp [RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by omega : r ≠ 18),
          hsPre_base.1 r h6 h7 h8 h11 h12 h13 h17],
      fun b hb0 hb1 hb2 a ↦ by
        simp [RAMState.setMem_eq, hb1, hb2, hsPre_base.2.1 b hb0 hb1 hb2 a],
      fun a ↦ by simp [RAMState.setMem_eq, hsPre_base.2.2.1 a],
      by simp [RAMState.setMem_regs, hsPre_base.2.2.2.1],
      by simp [RAMState.setMem_regs, hsPre_base.2.2.2.2.1],
      by simp [RAMState.setMem_regs, hsPre_base.2.2.2.2.2.1],
      by simp [RAMState.setMem_regs, hsPre_base.2.2.2.2.2.2]⟩,
      by simp [RAMState.setMem_regs, hsPre_19],
      by simp [RAMState.setMem_regs]; omega, ?_⟩,
      by omega, max_le hmPre_le (by repeat first | apply max_le | split_ifs <;> omega | omega)⟩
    refine ⟨fun _ ↦ by
        simp [RAMState.setMem_eq, hsPre_m1, show (0 : ℕ) ≠ 4 * u by omega, hblk.1 (by omega)],
      fun u' hu' c hc ↦ ?_,
      fun a ha ↦ by
        simp [RAMState.setMem_eq, hsPre_m1, show a ≠ 4 * u + 3 by omega,
          show a ≠ 4 * u + 2 by omega, show a ≠ 4 * u + 1 by omega, show a ≠ 4 * u by omega,
          hblk.2.2.1 a (by omega)],
      fun a ha ↦ by
        simp only [RAMState.setMem_regs, RAMState.setReg_regs_self] at ha
        simp [RAMState.setMem_eq, hsPre_m2, show a ≠ cur + 1 by omega, show a ≠ cur by omega,
          hblk.2.2.2 a (by omega)]⟩
    by_cases huu : u' < u
    · have hb := hblk.2.1 u' huu c hc
      have hidx_lt : 4 * u' + c < 4 * u := by omega
      have hne_m1 : ∀ x < 4 * u,
          ((((sPre.setMem (baseB + 2) (cur + 1) (u + 1)).setReg 18 (cur + 2)).setMem
            (baseB + 1) (4 * u + 3) (cur + 2)).mem (baseB + 1) x) =
            s.mem (baseB + 1) x := fun x hx ↦ by
        simp [RAMState.setMem_eq, hsPre_m1, show x ≠ 4 * u + 3 by omega,
          show x ≠ 4 * u + 2 by omega, show x ≠ 4 * u + 1 by omega, show x ≠ 4 * u by omega]
      have hnxt_eq : (if 4 * u' + c + 1 = 4 * (2 + i * (d + 1) + (j + 1)) then
          ((((sPre.setMem (baseB + 2) (cur + 1) (u + 1)).setReg 18 (cur + 2)).setMem
            (baseB + 1) (4 * u + 3) (cur + 2)).regs 18)
        else ((((sPre.setMem (baseB + 2) (cur + 1) (u + 1)).setReg 18 (cur + 2)).setMem
            (baseB + 1) (4 * u + 3) (cur + 2)).mem (baseB + 1) (4 * u' + c + 1))) =
        (if 4 * u' + c + 1 = 4 * u then cur else s.mem (baseB + 1) (4 * u' + c + 1)) := by
        have hne_end : 4 * u' + c + 1 ≠ 4 * (2 + i * (d + 1) + (j + 1)) := by omega
        simp only [hne_end, ↓reduceIte]
        by_cases he : 4 * u' + c + 1 = 4 * u
        · simp [he, RAMState.setMem_eq, hsPre_m1]
        · simp only [he, ↓reduceIte]; exact hne_m1 _ (by omega)
      refine ⟨by rw [hnxt_eq, hne_m1 _ hidx_lt]; exact hb.1, fun k hk ↦ ?_⟩
      rw [hne_m1 _ hidx_lt]
      have hlt_cur : s.mem (baseB + 1) (4 * u' + c) + k < cur := by
        have hlen := hb.1
        have h1 : (if 4 * u' + c + 1 = 4 * u then cur
            else s.mem (baseB + 1) (4 * u' + c + 1)) ≤ cur := by
          split_ifs with he
          · exact le_rfl
          · exact hblk_off_le _ (by omega)
        dsimp only [cur] at h1 ⊢; omega
      simp [RAMState.setMem_eq, hsPre_m2,
        show s.mem (baseB + 1) (4 * u' + c) + k ≠ cur + 1 by omega,
        show s.mem (baseB + 1) (4 * u' + c) + k ≠ cur by omega, hb.2 k hk]
    · have hu'eq : u' = u := by omega
      subst hu'eq
      have hlst := ovDB_adj_map_val X hm hd u c hu_lt hc
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl
      · dsimp only; rw [hlst]
        simp [RAMState.setMem_eq, hsPre_m1,
          show 4 * u + 1 ≠ 4 * (2 + i * (d + 1) + (j + 1)) by omega]
      · dsimp only; rw [hlst]
        simp [RAMState.setMem_eq, hsPre_m1, hsPre_m2, show 2 ≤ u by omega, hmod_u, hj,
          show 4 * u + 2 ≠ 4 * (2 + i * (d + 1) + (j + 1)) by omega]
      · dsimp only; rw [hlst]
        simp [RAMState.setMem_eq, hsPre_m1, show 2 ≤ u by omega, hdiv_u, hmod_u, hj, hX,
          show 4 * u + 3 ≠ 4 * (2 + i * (d + 1) + (j + 1)) by omega]
      · dsimp only; rw [hlst]
        simp [RAMState.setMem_eq, hmod_u, show j ≠ d by omega,
          show 4 * u + 3 + 1 = 4 * (2 + i * (d + 1) + (j + 1)) by omega, show u ≠ 0 by omega]
  · simp only [Bool.true_eq_false, ↓reduceIte]
    refine ⟨⟨⟨fun r h6 h7 h8 h11 h12 h13 h17 ↦ by
        simp [RAMState.setMem_regs, hsPre_base.1 r h6 h7 h8 h11 h12 h13 h17],
      fun b hb0 hb1 hb2 a ↦ by
        simp [RAMState.setMem_eq, hb1, hsPre_base.2.1 b hb0 hb1 hb2 a],
      fun a ↦ by simp [RAMState.setMem_eq, hsPre_base.2.2.1 a],
      by simp [RAMState.setMem_regs, hsPre_base.2.2.2.1],
      by simp [RAMState.setMem_regs, hsPre_base.2.2.2.2.1],
      by simp [RAMState.setMem_regs, hsPre_base.2.2.2.2.2.1],
      by simp [RAMState.setMem_regs, hsPre_base.2.2.2.2.2.2]⟩,
      by simp [RAMState.setMem_regs, hsPre_19],
      by simp [RAMState.setMem_regs, hsPre_regs.2.2.1]; omega, ?_⟩,
      by omega, max_le hmPre_le (by repeat first | apply max_le | split_ifs <;> omega | omega)⟩
    refine ⟨fun _ ↦ by
        simp [RAMState.setMem_eq, hsPre_m1, show (0 : ℕ) ≠ 4 * u by omega, hblk.1 (by omega)],
      fun u' hu' c hc ↦ ?_,
      fun a ha ↦ by
        simp [RAMState.setMem_eq, hsPre_m1, show a ≠ 4 * u + 3 by omega,
          show a ≠ 4 * u + 2 by omega, show a ≠ 4 * u + 1 by omega, show a ≠ 4 * u by omega,
          hblk.2.2.1 a (by omega)],
      fun a ha ↦ by
        simp only [RAMState.setMem_regs, hsPre_regs.2.2.1] at ha
        simp [RAMState.setMem_eq, hsPre_m2, show a ≠ cur by omega, hblk.2.2.2 a (by omega)]⟩
    by_cases huu : u' < u
    · have hb := hblk.2.1 u' huu c hc
      have hidx_lt : 4 * u' + c < 4 * u := by omega
      have hne_m1 : ∀ x < 4 * u,
          (sPre.setMem (baseB + 1) (4 * u + 3) (cur + 1)).mem (baseB + 1) x =
            s.mem (baseB + 1) x := fun x hx ↦ by
        simp [RAMState.setMem_eq, hsPre_m1, show x ≠ 4 * u + 3 by omega,
          show x ≠ 4 * u + 2 by omega, show x ≠ 4 * u + 1 by omega, show x ≠ 4 * u by omega]
      have hnxt_eq : (if 4 * u' + c + 1 = 4 * (2 + i * (d + 1) + (j + 1)) then
          (sPre.setMem (baseB + 1) (4 * u + 3) (cur + 1)).regs 18
        else (sPre.setMem (baseB + 1) (4 * u + 3) (cur + 1)).mem (baseB + 1)
          (4 * u' + c + 1)) =
        (if 4 * u' + c + 1 = 4 * u then cur else s.mem (baseB + 1) (4 * u' + c + 1)) := by
        have hne_end : 4 * u' + c + 1 ≠ 4 * (2 + i * (d + 1) + (j + 1)) := by omega
        simp only [hne_end, ↓reduceIte]
        by_cases he : 4 * u' + c + 1 = 4 * u
        · simp [he, RAMState.setMem_eq, hsPre_m1]
        · simp only [he, ↓reduceIte]; exact hne_m1 _ (by omega)
      refine ⟨by rw [hnxt_eq, hne_m1 _ hidx_lt]; exact hb.1, fun k hk ↦ ?_⟩
      rw [hne_m1 _ hidx_lt]
      have hlt_cur : s.mem (baseB + 1) (4 * u' + c) + k < cur := by
        have hlen := hb.1
        have h1 : (if 4 * u' + c + 1 = 4 * u then cur
            else s.mem (baseB + 1) (4 * u' + c + 1)) ≤ cur := by
          split_ifs with he
          · exact le_rfl
          · exact hblk_off_le _ (by omega)
        dsimp only [cur] at h1 ⊢; omega
      simp [RAMState.setMem_eq, hsPre_m2, show s.mem (baseB + 1) (4 * u' + c) + k ≠ cur by omega,
        hb.2 k hk]
    · have hu'eq : u' = u := by omega
      subst hu'eq
      have hlst := ovDB_adj_map_val X hm hd u c hu_lt hc
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl
      · dsimp only; rw [hlst]
        simp [RAMState.setMem_eq, hsPre_m1,
          show 4 * u + 1 ≠ 4 * (2 + i * (d + 1) + (j + 1)) by omega]
      · dsimp only; rw [hlst]
        simp [RAMState.setMem_eq, hsPre_m1, hsPre_m2, show 2 ≤ u by omega, hmod_u, hj,
          show 4 * u + 2 ≠ 4 * (2 + i * (d + 1) + (j + 1)) by omega]
      · dsimp only; rw [hlst]
        simp [RAMState.setMem_eq, hsPre_m1, show 2 ≤ u by omega, hdiv_u, hmod_u, hj, hX,
          show 4 * u + 3 ≠ 4 * (2 + i * (d + 1) + (j + 1)) by omega]
      · dsimp only; rw [hlst]
        simp [RAMState.setMem_eq, hsPre_regs.2.2.1, hmod_u, show j ≠ d by omega,
          show 4 * u + 3 + 1 = 4 * (2 + i * (d + 1) + (j + 1)) by omega, show u ≠ 0 by omega]

private def ovBuildTailBody : List RAMProg :=
  [ .assign 21 (.binOp .add (.binOp .add (.lit 2)
      (.binOp .mul (.reg 19) (.binOp .add (.reg 0) (.lit 1)))) (.reg 0))
  , .assign 22 (.binOp .mul (.lit 4) (.reg 21))
  , .store (.reg 12) (.reg 22) (.reg 18)
  , .store (.reg 12) (.binOp .add (.reg 22) (.lit 1)) (.reg 18)
  , .store (.reg 12) (.binOp .add (.reg 22) (.lit 2)) (.reg 18)
  , .store (.reg 12) (.binOp .add (.reg 22) (.lit 3)) (.reg 18)
  , .store (.reg 13) (.reg 18) (.lit 1)
  , .assign 18 (.binOp .add (.reg 18) (.lit 1))
  ]

private def ovBuildOuterBody (dbBank : ℕ) : RAMProg :=
  RAMProg.seqList ([.forRange 20 (.reg 0) (ovBuildInnerBody dbBank)] ++ ovBuildTailBody)

private theorem ovBuildOuter_step (dbBank : ℕ) (inp : RAMInput) (st : RAMState)
    {m d : ℕ} (X : Fin m → Fin d → Bool) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (dbOff baseB : ℕ)
    (hr0 : st.regs 0 = d) (hr1 : st.regs 1 = dbOff)
    (hdb : ∀ (i : Fin m) (j : Fin d),
      inp.read dbBank ((dbOff + i.val) * d + j.val) = if X i j then 1 else 0)
    (i : ℕ) (hi : i < m) (sOut : RAMState)
    (hOB : ovBuildBaseInv st baseB (2 + m * (d + 1)) sOut)
    (hOcur : sOut.regs 18 ≤ m + 2 * i * (d + 1))
    (hOblk : ovBlocksOk X hm hd (baseB + 1) (baseB + 2) (2 + i * (d + 1)) sOut) :
    let B := max (baseB + 2) (max ((dbOff + m) * d + 10) (10 * m * (d + 1) + 20))
    let (s', stp, mw) := (ovBuildOuterBody dbBank).exec inp (sOut.setReg 19 i)
    (ovBuildBaseInv st baseB (2 + m * (d + 1)) s' ∧
      s'.regs 18 ≤ m + 2 * (i + 1) * (d + 1) ∧
      ovBlocksOk X hm hd (baseB + 1) (baseB + 2) (2 + (i + 1) * (d + 1)) s') ∧
    stp ≤ 33 * (d + 1) ∧ mw ≤ B := by
  intro B
  set N := 2 + m * (d + 1)
  obtain ⟨hB_b, hB_in, hB_sz, h10md, hm_le_md, hd1_le_md, hN_le⟩ :=
    ovBuild_bound_facts (baseB := baseB) (dbOff := dbOff) (d := d) hm
  have hsOut_19 : (sOut.setReg 19 i).regs 19 = i := by simp
  have hOB' : ovBuildBaseInv st baseB N (sOut.setReg 19 i) :=
    ⟨fun r h6 h7 h8 h11 h12 h13 h17 ↦ by
      rw [RAMState.setReg_regs_ne _ (by omega)]; exact hOB.1 r h6 h7 h8 h11 h12 h13 h17,
     hOB.2.1, hOB.2.2.1,
     by simp [hOB.2.2.2.1], by simp [hOB.2.2.2.2.1],
     by simp [hOB.2.2.2.2.2.1], by simp [hOB.2.2.2.2.2.2]⟩
  have hOblk' : ovBlocksOk X hm hd (baseB + 1) (baseB + 2) (2 + i * (d + 1))
      (sOut.setReg 19 i) := by
    simpa [ovBlocksOk] using hOblk
  let InvIn : ℕ → RAMState → Prop := fun j s ↦
    ovBuildBaseInv st baseB N s ∧ s.regs 19 = i ∧
    s.regs 18 ≤ m + 2 * i * (d + 1) + 2 * j ∧
    ovBlocksOk X hm hd (baseB + 1) (baseB + 2) (2 + i * (d + 1) + j) s
  have hIn := RAMProg.execFor_inv 20 ((ovBuildInnerBody dbBank).exec inp) d InvIn (fun _ ↦ 32) B
    (fun j hj s hs ↦
      ovBuildInner_step dbBank inp st X hm hd dbOff baseB hr0 hr1 hdb i hi j hj s
        hs.1 hs.2.1 hs.2.2.1 hs.2.2.2)
    (sOut.setReg 19 i) ⟨hOB', hsOut_19, by simp; omega, by simpa using hOblk'⟩
  rcases hrIn : RAMProg.execFor 20 ((ovBuildInnerBody dbBank).exec inp) d 0 (sOut.setReg 19 i) with
    ⟨sIn, sInS, mIn⟩
  rw [hrIn] at hIn; dsimp only at hIn
  rcases hIn with ⟨⟨hInB, hIn19, hInCur, hInBlk⟩, hsIn, hmIn⟩
  set uD := 2 + i * (d + 1) + d
  set curD := sIn.regs 18
  have huD_lt : uD < N := by
    have : (i + 1) * (d + 1) ≤ m * (d + 1) := Nat.mul_le_mul_right _ hi
    have : (i + 1) * (d + 1) = i * (d + 1) + (d + 1) := by ring
    omega
  have hcurD_le : curD + 1 ≤ B := by
    have : (i + 1) * (d + 1) ≤ m * (d + 1) := Nat.mul_le_mul_right _ hi
    have : (i + 1) * (d + 1) = i * (d + 1) + (d + 1) := by ring
    have h2i : 2 * i * (d + 1) = 2 * (i * (d + 1)) := by ring
    omega
  have hd_In : sIn.regs 0 = d := (hInB.1 0 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)).trans hr0
  have hd_Out : (sOut.setReg 19 i).regs 0 = d := by
    rw [RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 19)]
    exact (hOB.1 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans hr0
  let sEnd := (((((((sIn.setReg 21 uD).setReg 22 (4 * uD)).setMem (baseB + 1) (4 * uD)
    curD).setMem (baseB + 1) (4 * uD + 1) curD).setMem (baseB + 1) (4 * uD + 2) curD).setMem
    (baseB + 1) (4 * uD + 3) curD).setMem (baseB + 2) curD 1).setReg 18 (curD + 1)
  have htail_eq : (RAMProg.seqList ovBuildTailBody).exec inp sIn =
      (sEnd, 17,
        max (max uD (max (max (2 + i * (d + 1)) (max 2 (max (i * (d + 1))
            (max i (max (d + 1) (max d 1)))))) d))
          (max (max (4 * uD) (max 4 uD))
            (max (max (baseB + 1) (max (4 * uD) curD))
              (max (max (baseB + 1) (max (max (4 * uD + 1) (max (4 * uD) 1)) curD))
                (max (max (baseB + 1) (max (max (4 * uD + 2) (max (4 * uD) 2)) curD))
                  (max (max (baseB + 1) (max (max (4 * uD + 3) (max (4 * uD) 3)) curD))
                    (max (max (baseB + 2) (max curD 1))
                      (max (curD + 1) (max curD 1))))))))) := by
    dsimp [-ne_eq, ovBuildTailBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 22),
      RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 21),
      RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 22),
      RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 21),
      RAMState.setReg_regs_ne _ (by decide : (18 : ℕ) ≠ 22),
      RAMState.setReg_regs_ne _ (by decide : (18 : ℕ) ≠ 21),
      hIn19, hd_In, hInB.2.2.2.2.1, hInB.2.2.2.2.2.1, curD, uD, sEnd]
  have houter_run : (ovBuildOuterBody dbBank).exec inp (sOut.setReg 19 i) =
      (sEnd, 1 + sInS + 17, max (max d mIn)
        (max (max uD (max (max (2 + i * (d + 1)) (max 2 (max (i * (d + 1))
            (max i (max (d + 1) (max d 1)))))) d))
          (max (max (4 * uD) (max 4 uD))
            (max (max (baseB + 1) (max (4 * uD) curD))
              (max (max (baseB + 1) (max (max (4 * uD + 1) (max (4 * uD) 1)) curD))
                (max (max (baseB + 1) (max (max (4 * uD + 2) (max (4 * uD) 2)) curD))
                  (max (max (baseB + 1) (max (max (4 * uD + 3) (max (4 * uD) 3)) curD))
                    (max (max (baseB + 2) (max curD 1))
                      (max (curD + 1) (max curD 1)))))))))) := by
    dsimp only [ovBuildOuterBody]
    rw [seqList_append_exec_ov]
    have hf : (RAMProg.seqList [.forRange 20 (.reg 0) (ovBuildInnerBody dbBank)]).exec inp
        (sOut.setReg 19 i) = (sIn, 1 + sInS, max d mIn) := by
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [hd_Out, hrIn]
    rw [hf]; dsimp only; rw [htail_eq]
  rw [houter_run]; dsimp only
  have hsIn_le : sInS ≤ 33 * d := by
    have : (Finset.range d).sum (fun _ ↦ 32) = 32 * d := by simp; ring
    omega
  have hmod_uD : (uD - 2) % (d + 1) = d := by
    rw [show uD - 2 = d + i * (d + 1) by omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]
  have hblk_off_le := ovBlocksOk_off_le X hm hd (baseB + 1) (baseB + 2) uD sIn hInBlk
  have hnext_upto : 2 + (i + 1) * (d + 1) = uD + 1 := by
    have : (i + 1) * (d + 1) = i * (d + 1) + (d + 1) := by ring
    omega
  refine ⟨⟨⟨fun r h6 h7 h8 h11 h12 h13 h17 ↦ by
      simp [sEnd, RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by omega : r ≠ 18),
        RAMState.setReg_regs_ne _ (by omega : r ≠ 22),
        RAMState.setReg_regs_ne _ (by omega : r ≠ 21), hInB.1 r h6 h7 h8 h11 h12 h13 h17],
    fun b hb0 hb1 hb2 a ↦ by
      simp [sEnd, RAMState.setMem_eq, hb1, hb2, hInB.2.1 b hb0 hb1 hb2 a],
    fun a ↦ by simp [sEnd, RAMState.setMem_eq, hInB.2.2.1 a],
    by simp [sEnd, RAMState.setMem_regs, hInB.2.2.2.1],
    by simp [sEnd, RAMState.setMem_regs, hInB.2.2.2.2.1],
    by simp [sEnd, RAMState.setMem_regs, hInB.2.2.2.2.2.1],
    by simp [sEnd, RAMState.setMem_regs, hInB.2.2.2.2.2.2]⟩,
    by
      have : 2 * (i + 1) * (d + 1) = 2 * i * (d + 1) + 2 * d + 2 := by ring
      simp [sEnd, curD]; omega, ?_⟩,
    by omega, ?_⟩
  · rw [hnext_upto]
    refine ⟨fun _ ↦ by
        simp [sEnd, RAMState.setMem_eq, show (0 : ℕ) ≠ 4 * uD by omega, hInBlk.1 (by omega)],
      fun u' hu' c hc ↦ ?_,
      fun a ha ↦ by
        simp [sEnd, RAMState.setMem_eq, show a ≠ 4 * uD + 3 by omega,
          show a ≠ 4 * uD + 2 by omega, show a ≠ 4 * uD + 1 by omega, show a ≠ 4 * uD by omega,
          hInBlk.2.2.1 a (by omega)],
      fun a ha ↦ by
        simp only [sEnd, RAMState.setReg_regs_self] at ha
        simp [sEnd, RAMState.setMem_eq, show a ≠ curD by omega, hInBlk.2.2.2 a (by omega)]⟩
    by_cases huu : u' < uD
    · have hb := hInBlk.2.1 u' huu c hc
      have hidx_lt : 4 * u' + c < 4 * uD := by omega
      have hne_m1 : ∀ x < 4 * uD, sEnd.mem (baseB + 1) x = sIn.mem (baseB + 1) x :=
        fun x hx ↦ by
        simp [sEnd, RAMState.setMem_eq, show x ≠ 4 * uD + 3 by omega,
          show x ≠ 4 * uD + 2 by omega, show x ≠ 4 * uD + 1 by omega, show x ≠ 4 * uD by omega]
      have hnxt_eq : (if 4 * u' + c + 1 = 4 * (uD + 1) then sEnd.regs 18
          else sEnd.mem (baseB + 1) (4 * u' + c + 1)) =
          (if 4 * u' + c + 1 = 4 * uD then curD else sIn.mem (baseB + 1) (4 * u' + c + 1)) := by
        have hne_end : 4 * u' + c + 1 ≠ 4 * (uD + 1) := by omega
        simp only [hne_end, ↓reduceIte]
        by_cases he : 4 * u' + c + 1 = 4 * uD
        · simp [he, sEnd, RAMState.setMem_eq]
        · simp only [he, ↓reduceIte]; exact hne_m1 _ (by omega)
      refine ⟨by rw [hnxt_eq, hne_m1 _ hidx_lt]; exact hb.1, fun k hk ↦ ?_⟩
      rw [hne_m1 _ hidx_lt]
      have hlt_cur : sIn.mem (baseB + 1) (4 * u' + c) + k < curD := by
        have hlen := hb.1
        have h1 : (if 4 * u' + c + 1 = 4 * uD then curD
            else sIn.mem (baseB + 1) (4 * u' + c + 1)) ≤ curD := by
          split_ifs with he
          · exact le_rfl
          · exact hblk_off_le _ (by omega)
        dsimp only [curD] at h1 ⊢
        omega
      simp [sEnd, RAMState.setMem_eq, show sIn.mem (baseB + 1) (4 * u' + c) + k ≠ curD by omega,
        hb.2 k hk]
    · have hu'eq : u' = uD := by omega
      subst hu'eq
      have hlst := ovDB_adj_map_val X hm hd uD c huD_lt hc
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl
      · dsimp only; rw [hlst]
        simp [sEnd, RAMState.setMem_eq, show 4 * uD + 1 ≠ 4 * (uD + 1) by omega]
      · dsimp only; rw [hlst]
        simp [sEnd, RAMState.setMem_eq, hmod_uD, show 4 * uD + 2 ≠ 4 * (uD + 1) by omega]
      · dsimp only; rw [hlst]
        simp [sEnd, RAMState.setMem_eq, hmod_uD, show 4 * uD + 3 ≠ 4 * (uD + 1) by omega]
      · dsimp only; rw [hlst]
        simp [sEnd, RAMState.setMem_eq, hmod_uD, show 2 ≤ uD by omega, show uD ≠ 0 by omega,
          show 4 * uD + 3 + 1 = 4 * (uD + 1) by omega]
  · have hmIn_B : mIn ≤ B := hmIn.trans (max_le (by omega) le_rfl)
    repeat first | exact hmIn_B | apply max_le | omega

-- `ovBuildDBProg_spec` tracks the two `forRange` loops constructing the CSR of `ovDB X hm hd`.
/-- Exact specification of `ovBuildDBProg dbBank`: populates banks `baseB .. baseB + 2` with the
CSR of `ovDB X hm hd` in `O(m d)` steps while preserving all other banks and registers outside
`{6, 7, 8, 11, 12, 13} ∪ [17, 25]`. -/
theorem ovBuildDBProg_spec (dbBank : ℕ) (inp : RAMInput) (st : RAMState)
    {m d : ℕ} (X : Fin m → Fin d → Bool) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (dbOff baseB : ℕ)
    (hr0 : st.regs 0 = d) (hr1 : st.regs 1 = dbOff) (hr2 : st.regs 2 = m)
    (hr5 : st.regs 5 = baseB)
    (hdb : ∀ (i : Fin m) (j : Fin d),
      inp.read dbBank ((dbOff + i.val) * d + j.val) = if X i j then 1 else 0)
    (hfresh : ∀ k < 3, ∀ a, st.mem (baseB + k) a = 0) :
    let D := ovDB X hm hd
    let res := (ovBuildDBProg dbBank).exec inp st
    (∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 11 → r ≠ 12 → r ≠ 13 → (r < 17 ∨ 26 ≤ r) →
      res.1.regs r = st.regs r) ∧
    (∀ b, b ≠ baseB → b ≠ baseB + 1 → b ≠ baseB + 2 → ∀ a, res.1.mem b a = st.mem b a) ∧
    res.1.regs 6 = 3 ∧
    res.1.regs 7 = 4 * (2 + m * (d + 1)) + 1 ∧
    res.1.regs 8 = D.toGraphDB.edges.card ∧
    res.1.regs 11 = baseB ∧
    res.1.regs 12 = baseB + 1 ∧
    res.1.regs 13 = baseB + 2 ∧
    (∀ k < 3, ∀ a, res.1.mem (baseB + k) a = (encodeAdjGraph D.toAdjSigmaGraph).read k a) ∧
    res.2.1 ≤ 45 * m * (d + 1) + 45 ∧
    res.2.2 ≤ max (baseB + 2) (max ((dbOff + m) * d + 10) (10 * m * (d + 1) + 20)) := by
  intro D
  set N := 2 + m * (d + 1)
  set B := max (baseB + 2) (max ((dbOff + m) * d + 10) (10 * m * (d + 1) + 20))
  obtain ⟨hB_b, hB_in, hB_sz, h10md, hm_le_md, hd1_le_md, hN_le⟩ :=
    ovBuild_bound_facts (baseB := baseB) (dbOff := dbOff) (d := d) hm
  let BaseInv : RAMState → Prop := ovBuildBaseInv st baseB N
  -- Chunk 0: setup registers and vertex 0 offsets
  let c0 : List RAMProg :=
    [ .assign 17 (.binOp .add (.lit 2) (.binOp .mul (.reg 2) (.binOp .add (.reg 0) (.lit 1))))
    , .assign 11 (.reg 5)
    , .assign 12 (.binOp .add (.reg 5) (.lit 1))
    , .assign 13 (.binOp .add (.reg 5) (.lit 2))
    , .assign 18 (.lit 0)
    , .store (.reg 12) (.lit 0) (.lit 0)
    , .store (.reg 12) (.lit 1) (.lit 0)
    , .store (.reg 12) (.lit 2) (.lit 0)
    , .store (.reg 12) (.lit 3) (.lit 0)
    ]
  let v0Body : RAMProg := .store (.reg 13) (.reg 19)
    (.binOp .add (.lit 2) (.binOp .mul (.reg 19) (.binOp .add (.reg 0) (.lit 1))))
  let c1 : List RAMProg := [.forRange 19 (.reg 2) v0Body]
  let c2 : List RAMProg :=
    [ .assign 18 (.reg 2)
    , .store (.reg 12) (.lit 4) (.reg 18)
    , .store (.reg 12) (.lit 5) (.reg 18)
    , .store (.reg 12) (.lit 6) (.reg 18)
    , .store (.reg 12) (.lit 7) (.reg 18)
    ]
  let c3 : List RAMProg := [.forRange 19 (.reg 2) (ovBuildOuterBody dbBank)]
  let c4 : List RAMProg :=
    [ .store (.reg 12) (.binOp .mul (.lit 4) (.reg 17)) (.reg 18)
    , .store (.reg 11) (.lit 0) (.reg 17)
    , .store (.reg 11) (.lit 1) (.lit 4)
    , .store (.reg 11) (.lit 2) (.reg 18)
    , .assign 6 (.lit 3)
    , .assign 7 (.binOp .add (.binOp .mul (.lit 4) (.reg 17)) (.lit 1))
    , .assign 8 (.reg 18)
    ]
  have hsplit : ovBuildDBProg dbBank = RAMProg.seqList (c0 ++ (c1 ++ (c2 ++ (c3 ++ c4)))) := rfl
  -- Evaluate Chunk 0
  rcases hr0e : (RAMProg.seqList c0).exec inp st with ⟨st0, s0, m0⟩
  have hc0 : BaseInv st0 ∧ (∀ a, st0.mem (baseB + 1) a = 0) ∧ (∀ a, st0.mem (baseB + 2) a = 0) ∧
      s0 ≤ 18 ∧ m0 ≤ B := by
    have h0e : (RAMProg.seqList c0).exec inp st =
        (((((((((st.setReg 17 N).setReg 11 baseB).setReg 12 (baseB + 1)).setReg 13
          (baseB + 2)).setReg 18 0).setMem (baseB + 1) 0 0).setMem (baseB + 1) 1 0).setMem
          (baseB + 1) 2 0).setMem (baseB + 1) 3 0, 14,
        max (max N (max 2 (max (m * (d + 1)) (max m (max (d + 1) (max d 1))))))
          (max baseB (max (max (baseB + 1) (max baseB 1))
            (max (max (baseB + 2) (max baseB 2))
              (max 0 (max (max (baseB + 1) (max 0 0)) (max (max (baseB + 1) (max 1 0))
                (max (max (baseB + 1) (max 2 0)) (max (baseB + 1) (max 3 0)))))))))) := by
      dsimp [-ne_eq, c0, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 17),
        RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 11),
        RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 12),
        RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 13),
        RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 18),
        hr0, hr2, hr5, N]
    rw [h0e] at hr0e; cases hr0e
    refine ⟨⟨fun r h6 h7 h8 h11 h12 h13 h17 ↦ by
        simp [RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by omega : r ≠ 18),
          RAMState.setReg_regs_ne _ h13, RAMState.setReg_regs_ne _ h12,
          RAMState.setReg_regs_ne _ h11, RAMState.setReg_regs_ne _ (by omega : r ≠ 17)],
      fun b hb0 hb1 hb2 a ↦ by simp [RAMState.setMem_eq, hb1],
      fun a ↦ by
        simp only [RAMState.setMem_eq, RAMState.setReg_mem, show baseB ≠ baseB + 1 by omega,
          false_and, ↓reduceIte]
        exact hfresh 0 (by omega) a,
      by simp [RAMState.setMem_regs], by simp [RAMState.setMem_regs],
      by simp [RAMState.setMem_regs], by simp [RAMState.setMem_regs]⟩,
      fun a ↦ by simp [RAMState.setMem_eq, hfresh 1 (by omega)],
      fun a ↦ by simp [RAMState.setMem_eq, hfresh 2 (by omega)], by omega, ?_⟩
    repeat first | apply max_le | omega
  rcases hc0 with ⟨h0B, h0m1, h0m2, hs0, hm0⟩
  -- Chunk 1: loop writing vertex 0's m #-edges
  let Inv1 : ℕ → RAMState → Prop := fun i s ↦
    BaseInv s ∧ (∀ a, s.mem (baseB + 1) a = 0) ∧
    (∀ a < i, s.mem (baseB + 2) a = 2 + a * (d + 1)) ∧
    (∀ a ≥ i, s.mem (baseB + 2) a = 0)
  have hL1 := RAMProg.execFor_inv 19 (v0Body.exec inp) m Inv1 (fun _ ↦ 6) B
    (fun i hi s hs ↦ by
      rcases hs with ⟨hB, hm1, hlt, hge⟩
      have hd' : s.regs 0 = d := (hB.1 0 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)).trans hr0
      dsimp [-ne_eq, v0Body, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 19),
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 19), hB.2.2.2.2.2.1, hd']
      have hid : i * (d + 1) ≤ m * (d + 1) := Nat.mul_le_mul_right _ hi.le
      refine ⟨⟨⟨fun r h6 h7 h8 h11 h12 h13 h17 ↦ by
            rw [RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by omega)]
            exact hB.1 r h6 h7 h8 h11 h12 h13 h17,
          fun b hb0 hb1 hb2 a ↦ by simp [RAMState.setMem_eq, hb2, hB.2.1 b hb0 hb1 hb2 a],
          fun a ↦ by simp [RAMState.setMem_eq, hB.2.2.1 a],
          by simp [RAMState.setMem_regs, hB.2.2.2.1],
          by simp [RAMState.setMem_regs, hB.2.2.2.2.1],
          by simp [RAMState.setMem_regs, hB.2.2.2.2.2.1],
          by simp [RAMState.setMem_regs, hB.2.2.2.2.2.2]⟩,
        fun a ↦ by simp [RAMState.setMem_eq, hm1 a],
        fun a ha ↦ by
          by_cases hai : a = i
          · subst hai; simp [RAMState.setMem_eq]
          · simp [RAMState.setMem_eq, hai, hlt a (by omega)],
        fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ i by omega, hge a (by omega)]⟩,
        by omega, by repeat first | apply max_le | omega⟩)
    st0 ⟨h0B, h0m1, fun _ h ↦ by omega, fun a _ ↦ h0m2 a⟩
  rcases hr1e : RAMProg.execFor 19 (v0Body.exec inp) m 0 st0 with ⟨st1, s1, m1⟩
  rw [hr1e] at hL1; dsimp only at hL1
  rcases hL1 with ⟨⟨h1B, h1m1, h1m2lt, h1m2ge⟩, hs1, hm1⟩
  have h1c : (RAMProg.seqList c1).exec inp st0 = (st1, 1 + s1, max m m1) := by
    change (RAMProg.forRange 19 (.reg 2) v0Body).exec inp st0 = _
    rw [RAMProg.exec_forRange]
    dsimp [-ne_eq]
    have hr2' : st0.regs 2 = m := (h0B.1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)).trans hr2
    rw [hr2', hr1e]
  -- Chunk 2: cur := m and vertex 1 offsets
  rcases hr2e : (RAMProg.seqList c2).exec inp st1 with ⟨st2, s2, m2⟩
  have hc2 : BaseInv st2 ∧ st2.regs 18 = m ∧ ovBlocksOk X hm hd (baseB + 1) (baseB + 2) 2 st2 ∧
      s2 ≤ 12 ∧ m2 ≤ B := by
    have hr2' : st1.regs 2 = m := (h1B.1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)).trans hr2
    have h2e : (RAMProg.seqList c2).exec inp st1 =
        (((((st1.setReg 18 m).setMem (baseB + 1) 4 m).setMem (baseB + 1) 5 m).setMem
          (baseB + 1) 6 m).setMem (baseB + 1) 7 m, 5,
        max m (max (max (baseB + 1) (max 4 m)) (max (max (baseB + 1) (max 5 m))
          (max (max (baseB + 1) (max 6 m)) (max (baseB + 1) (max 7 m)))))) := by
      dsimp [-ne_eq, c2, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 18), hr2', h1B.2.2.2.2.1]
    rw [h2e] at hr2e; cases hr2e
    refine ⟨⟨fun r h6 h7 h8 h11 h12 h13 h17 ↦ by
        simp [RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by omega : r ≠ 18),
          h1B.1 r h6 h7 h8 h11 h12 h13 h17],
      fun b hb0 hb1 hb2 a ↦ by simp [RAMState.setMem_eq, hb1, h1B.2.1 b hb0 hb1 hb2 a],
      fun a ↦ by simp [RAMState.setMem_eq, h1B.2.2.1 a],
      by simp [RAMState.setMem_regs, h1B.2.2.2.1],
      by simp [RAMState.setMem_regs, h1B.2.2.2.2.1],
      by simp [RAMState.setMem_regs, h1B.2.2.2.2.2.1],
      by simp [RAMState.setMem_regs, h1B.2.2.2.2.2.2]⟩,
      by simp [RAMState.setMem_regs], ?_, by omega, by repeat first | apply max_le | omega⟩
    refine ⟨fun _ ↦ by simp [RAMState.setMem_eq, h1m1], fun u hu c hc ↦ ?_,
      fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ 4 by omega, show a ≠ 5 by omega,
        show a ≠ 6 by omega, show a ≠ 7 by omega, h1m1],
      fun a ha ↦ by
        simp only [RAMState.setMem_regs, RAMState.setReg_regs_self] at ha
        simp [RAMState.setMem_eq, h1m2ge a ha]⟩
    have hlst := ovDB_adj_map_val X hm hd u c (by omega) hc
    rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;>
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl
    · dsimp only; rw [hlst]; simp [RAMState.setMem_eq, h1m1]
    · dsimp only; rw [hlst]; simp [RAMState.setMem_eq, h1m1]
    · dsimp only; rw [hlst]; simp [RAMState.setMem_eq, h1m1]
    · dsimp only; rw [hlst]; simpa [RAMState.setMem_eq, h1m1] using h1m2lt
    · dsimp only; rw [hlst]; simp [RAMState.setMem_eq]
    · dsimp only; rw [hlst]; simp [RAMState.setMem_eq]
    · dsimp only; rw [hlst]; simp [RAMState.setMem_eq]
    · dsimp only; rw [hlst]; simp [RAMState.setMem_eq]
  rcases hc2 with ⟨h2B, h2cur, h2blk, hs2, hm2⟩
  -- Chunk 3: outer loop over i = 0 .. m - 1
  let InvOut : ℕ → RAMState → Prop := fun i s ↦
    BaseInv s ∧
    s.regs 18 ≤ m + 2 * i * (d + 1) ∧
    ovBlocksOk X hm hd (baseB + 1) (baseB + 2) (2 + i * (d + 1)) s
  have hL3 := RAMProg.execFor_inv 19 ((ovBuildOuterBody dbBank).exec inp) m InvOut
    (fun _ ↦ 33 * (d + 1)) B
    (fun i hi sOut hOut ↦
      ovBuildOuter_step dbBank inp st X hm hd dbOff baseB hr0 hr1 hdb i hi sOut
        hOut.1 hOut.2.1 hOut.2.2)
    st2 ⟨h2B, by omega, by simpa using h2blk⟩
  rcases hr3e : RAMProg.execFor 19 ((ovBuildOuterBody dbBank).exec inp) m 0 st2 with ⟨st3, s3, m3⟩
  rw [hr3e] at hL3; dsimp only at hL3
  rcases hL3 with ⟨⟨h3B, h3cur, h3blk⟩, hs3, hm3⟩
  have h3c : (RAMProg.seqList c3).exec inp st2 = (st3, 1 + s3, max m m3) := by
    change (RAMProg.forRange 19 (.reg 2) (ovBuildOuterBody dbBank)).exec inp st2 = _
    rw [RAMProg.exec_forRange]
    dsimp [-ne_eq]
    have hr2' : st2.regs 2 = m := (h2B.1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)).trans hr2
    rw [hr2', hr3e]
  -- Chunk 4: final offset + Bank 0 header + length registers
  set curF := st3.regs 18
  have hcurF_le : curF ≤ B := by
    have h2m : 2 * m * (d + 1) = 2 * (m * (d + 1)) := by ring
    omega
  let stF := (((((((st3.setMem (baseB + 1) (4 * N) curF).setMem baseB 0 N).setMem baseB 1 4).setMem
    baseB 2 curF).setReg 6 3).setReg 7 (4 * N + 1)).setReg 8 curF)
  have h4c : (RAMProg.seqList c4).exec inp st3 =
      (stF, 10,
        max (max (baseB + 1) (max (max (4 * N) (max 4 N)) curF))
          (max (max baseB (max 0 N))
            (max (max baseB (max 1 4))
              (max (max baseB (max 2 curF))
                (max 3 (max (max (4 * N + 1) (max (max (4 * N) (max 4 N)) 1)) curF)))))) := by
    dsimp [-ne_eq, c4, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 6),
      RAMState.setReg_regs_ne _ (by decide : (18 : ℕ) ≠ 7),
      RAMState.setReg_regs_ne _ (by decide : (18 : ℕ) ≠ 6),
      h3B.2.2.2.1, h3B.2.2.2.2.1, h3B.2.2.2.2.2.2, curF, stF]
  -- Stitch chunks 0..4
  have hrun : (ovBuildDBProg dbBank).exec inp st =
      (stF, s0 + ((1 + s1) + (s2 + ((1 + s3) + 10))),
        max m0 (max (max m m1) (max m2 (max (max m m3)
          (max (max (baseB + 1) (max (max (4 * N) (max 4 N)) curF))
            (max (max baseB (max 0 N))
              (max (max baseB (max 1 4))
                (max (max baseB (max 2 curF))
                  (max 3 (max (max (4 * N + 1) (max (max (4 * N) (max 4 N)) 1)) curF)))))))))) := by
    rw [hsplit]
    rw [seqList_append_exec_ov, hr0e]; dsimp only
    rw [seqList_append_exec_ov, h1c]; dsimp only
    rw [seqList_append_exec_ov, hr2e]; dsimp only
    rw [seqList_append_exec_ov, h3c]; dsimp only
    rw [h4c]
  rw [hrun]; dsimp only
  have hCSR := ovBlocksOk_to_csr X hm hd (baseB + 1) (baseB + 2) st3 h3blk
  dsimp only at hCSR
  have hspecD := encodeAdjGraph_spec D.toAdjSigmaGraph
  dsimp only at hspecD
  have hD_N : D.numVerts = N := rfl
  have hs1_le : s1 ≤ 7 * m := by
    have : (Finset.range m).sum (fun _ ↦ 6) = 6 * m := by simp; ring
    omega
  have hs3_le : s3 ≤ m * (33 * (d + 1) + 1) := by
    have hsum : (Finset.range m).sum (fun _ ↦ 33 * (d + 1)) = m * (33 * (d + 1)) := by
      simp
    have hmul1 : m * (33 * (d + 1)) + m = m * (33 * (d + 1) + 1) := by ring
    omega
  have hm1_B : m1 ≤ B := hm1.trans (max_le (by omega) le_rfl)
  have hm3_B : m3 ≤ B := hm3.trans (max_le (by omega) le_rfl)
  refine ⟨fun r h6 h7 h8 h11 h12 h13 h17 ↦ by
      simp [stF, RAMState.setMem_regs, RAMState.setReg_regs_ne _ h8,
        RAMState.setReg_regs_ne _ h7, RAMState.setReg_regs_ne _ h6,
        h3B.1 r h6 h7 h8 h11 h12 h13 h17],
    fun b hb0 hb1 hb2 a ↦ by simp [stF, RAMState.setMem_eq, hb0, hb1, h3B.2.1 b hb0 hb1 hb2 a],
    by simp [stF],
    by simp [stF, N],
    by dsimp only [D]; simpa [stF, curF] using hCSR.2.2,
    by simp [stF, RAMState.setMem_regs, h3B.2.2.2.1],
    by simp [stF, RAMState.setMem_regs, h3B.2.2.2.2.1],
    by simp [stF, RAMState.setMem_regs, h3B.2.2.2.2.2.1],
    fun k hk a ↦ ?_,
    by
      have hmul : m * (33 * (d + 1) + 1) = 33 * (m * (d + 1)) + m := by ring
      have h45 : 45 * m * (d + 1) = 45 * (m * (d + 1)) := by ring
      omega,
    by repeat first | exact hm0 | exact hm1_B | exact hm2 | exact hm3_B | apply max_le | omega⟩
  have hread_ge : ∀ (inp' : RAMInput) (b i : ℕ), inp'.bankLen b ≤ i → inp'.read b i = 0 := by
    intro inp' b i h
    simp only [RAMInput.read_eq, RAMInput.bankLen_eq] at h ⊢
    split_ifs at h ⊢ <;> omega
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · -- Bank 0: [N, 4, curF]
    simp only [Nat.add_zero]
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a) with rfl | rfl | rfl | ha3
    · simp [stF, RAMState.setMem_eq, hspecD.2.2.2.1, hD_N]
    · simp [stF, RAMState.setMem_eq, hspecD.2.2.2.2.1]
    · rw [hspecD.2.2.2.2.2.1]
      dsimp only [D]
      simp [stF, RAMState.setMem_eq, curF, hCSR.2.2, AdjGraphDB.toGraphDB_eq, GraphDB.edges_eq]
    · simp only [stF, RAMState.setReg_mem, RAMState.setMem_eq, show a ≠ 0 by omega,
        show a ≠ 1 by omega, show a ≠ 2 by omega, show ¬ (baseB = baseB + 1) by omega,
        and_false, false_and, ↓reduceIte, h3B.2.2.1 a]
      rw [hread_ge _ _ _ (by rw [hspecD.1]; omega)]
  · -- Bank 1: CSR offsets of length 4 * N + 1
    have hlen1 : (encodeAdjGraph D.toAdjSigmaGraph).bankLen 1 = 4 * N + 1 := by
      rw [hspecD.2.1, hD_N]; simp; ring
    by_cases ha : a < 4 * N
    · dsimp only [D]
      simp [stF, RAMState.setMem_eq, show a ≠ 4 * N by omega, hCSR.1 a ha]
    · by_cases haeq : a = 4 * N
      · subst haeq
        have h4N : 4 * N = D.numVerts * (Fintype.card (Fin 3) + 1) := by
          rw [hD_N]; simp; ring
        have hread := hspecD.2.2.2.2.2.2.2.1
        rw [← h4N] at hread
        rw [hread]
        dsimp only [D]
        simp [stF, RAMState.setMem_eq, curF, hCSR.2.2, AdjGraphDB.toGraphDB_eq, GraphDB.edges_eq]
      · simp only [stF, RAMState.setReg_mem, RAMState.setMem_eq,
          show ¬ (baseB + 1 = baseB) by omega, false_and, ↓reduceIte, haeq, and_false,
          h3blk.2.2.1 a (by omega)]
        rw [hread_ge _ _ _ (by rw [hlen1]; omega)]
  · -- Bank 2: CSR targets of length curF
    have hlen2 : (encodeAdjGraph D.toAdjSigmaGraph).bankLen 2 = curF := by
      rw [hspecD.2.2.1]; dsimp only [D, curF]; rw [hCSR.2.2]; rfl
    by_cases ha : a < curF
    · have ha' : a < (ovDB X hm hd).toGraphDB.edges.card := by rw [← hCSR.2.2]; exact ha
      dsimp only [D]
      simp [stF, RAMState.setMem_eq, hCSR.2.1 a ha']
    · simp only [stF, RAMState.setReg_mem, RAMState.setMem_eq,
        show ¬ (baseB + 2 = baseB) by omega, show ¬ (baseB + 2 = baseB + 1) by omega, false_and,
        ↓reduceIte, h3blk.2.2.2 a (by omega)]
      rw [hread_ge _ _ _ (by rw [hlen2]; omega)]

end

end Papers.arxiv_2101_01945
