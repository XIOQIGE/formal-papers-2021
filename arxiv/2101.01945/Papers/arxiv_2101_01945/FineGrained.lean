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

public import Papers.arxiv_2101_01945.GraphKernels
public import Papers.arxiv_2101_01945.RAMCompose
public import Papers.arxiv_2101_01945.RAMEnum

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Fine-Grained Complexity Problems, Hypotheses, and `BMM → Triangle`

Formalizes the five base computational problems and conditional lower-bound hypotheses from
Section 4 of Casel & Schmid:
- `OVInst`, `encodeOV`, `OVHypothesis`, and `ov_naive_upper_bound` (`O(n² d)`).
- `BMMInst`, `encodeBMM`, `IsBMMOutput`, `ComBMMHypothesis`, and `bmm_naive_upper_bound` (`O(n³)`).
- `SBMMInst`, `encodeSBMM`, `IsSBMMOutput`, and `SBMMHypothesis`.
- `OMvInst`, `RAMOnlineOMv`, `OMvHypothesis`, and `omv_naive_upper_bound` (`O(n³)`).
- `TriangleInst`, `encodeTriangle`, `TriangleHypothesis`, and `triangleOfBMM` (`BMM → Triangle`).
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Orthogonal Vectors (`OV`) -/

/-- An instance of Orthogonal Vectors: two families `A, B` of `n` Boolean vectors in `{0, 1}^d`. -/
structure OVInst where
  /-- Number of vectors in each set `A` and `B`. -/
  n : ℕ
  /-- Dimension of each Boolean vector. -/
  d : ℕ
  /-- First family of `n` Boolean vectors of dimension `d`. -/
  A : Fin n → Fin d → Bool
  /-- Second family of `n` Boolean vectors of dimension `d`. -/
  B : Fin n → Fin d → Bool

/-- `I` is a positive `OV` instance iff some `a ∈ A` and `b ∈ B` have zero inner product. -/
@[expose] def OVInst.HasOrthogonalPair (I : OVInst) : Prop :=
  ∃ i j : Fin I.n, ∀ k : Fin I.d, !(I.A i k && I.B j k)

theorem OVInst.HasOrthogonalPair_iff (I : OVInst) :
    OVInst.HasOrthogonalPair I ↔ ∃ i j : Fin I.n, ∀ k : Fin I.d, !(I.A i k && I.B j k) := Iff.rfl

/-- Word-RAM encoding of an `OVInst`:
- bank `0` (len `2`): `[n, d]`,
- bank `1` (len `n * d`): flattened matrix `A` (`A i k` at `i * d + k`),
- bank `2` (len `n * d`): flattened matrix `B` (`B j k` at `j * d + k`). -/
@[expose] def encodeOV (I : OVInst) : RAMInput where
  numBanks := 3
  len := fun b ↦ if b = 0 then 2 else if b = 1 then I.n * I.d else I.n * I.d
  data := fun b idx ↦
    if b = 0 then if idx = 0 then I.n else I.d
    else if h : I.d ≠ 0 ∧ idx < I.n * I.d then
      have hd : 0 < I.d := Nat.pos_of_ne_zero h.1
      let row : Fin I.n := ⟨idx / I.d, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h.2)⟩
      let col : Fin I.d := ⟨idx % I.d, Nat.mod_lt idx hd⟩
      if b = 1 then if I.A row col then 1 else 0
      else if I.B row col then 1 else 0
    else 0

theorem encodeOV_eq (I : OVInst) :
    encodeOV I =
      { numBanks := 3
        len := fun b ↦ if b = 0 then 2 else if b = 1 then I.n * I.d else I.n * I.d
        data := fun b idx ↦
          if b = 0 then if idx = 0 then I.n else I.d
          else if h : I.d ≠ 0 ∧ idx < I.n * I.d then
            have hd : 0 < I.d := Nat.pos_of_ne_zero h.1
            let row : Fin I.n := ⟨idx / I.d, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h.2)⟩
            let col : Fin I.d := ⟨idx % I.d, Nat.mod_lt idx hd⟩
            if b = 1 then if I.A row col then 1 else 0
            else if I.B row col then 1 else 0
          else 0 } := rfl

theorem encodeOV_read_0_0 (I : OVInst) : (encodeOV I).read 0 0 = I.n := by
  simp [encodeOV]

theorem encodeOV_read_0_1 (I : OVInst) : (encodeOV I).read 0 1 = I.d := by
  simp [encodeOV]

theorem encodeOV_read_A (I : OVInst) (i : Fin I.n) (k : Fin I.d) :
    (encodeOV I).read 1 (i.val * I.d + k.val) = if I.A i k then 1 else 0 := by
  have hd : 0 < I.d := Nat.zero_lt_of_lt k.isLt
  have hlt : i.val * I.d + k.val < I.n * I.d := by
    calc i.val * I.d + k.val < i.val * I.d + I.d := by omega
      _ = (i.val + 1) * I.d := by ring
      _ ≤ I.n * I.d := Nat.mul_le_mul_right I.d i.isLt
  have hdiv : (i.val * I.d + k.val) / I.d = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt k.isLt, Nat.zero_add]
  have hmod : (i.val * I.d + k.val) % I.d = k.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
  simp only [RAMInput.read_eq, encodeOV, show (1 : ℕ) < 3 by omega, show (1 : ℕ) ≠ 0 by omega,
    ↓reduceIte, hlt, and_true]
  rw [dite_eq_left_of_eq_true (eq_true (Nat.ne_of_gt hd))]
  have hi : (⟨(i.val * I.d + k.val) / I.d,
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm I.d I.n]; exact hlt)⟩ : Fin I.n) = i :=
    Fin.ext hdiv
  have hk : (⟨(i.val * I.d + k.val) % I.d, Nat.mod_lt _ hd⟩ : Fin I.d) = k := Fin.ext hmod
  rw [hi, hk]

theorem encodeOV_read_B (I : OVInst) (j : Fin I.n) (k : Fin I.d) :
    (encodeOV I).read 2 (j.val * I.d + k.val) = if I.B j k then 1 else 0 := by
  have hd : 0 < I.d := Nat.zero_lt_of_lt k.isLt
  have hlt : j.val * I.d + k.val < I.n * I.d := by
    calc j.val * I.d + k.val < j.val * I.d + I.d := by omega
      _ = (j.val + 1) * I.d := by ring
      _ ≤ I.n * I.d := Nat.mul_le_mul_right I.d j.isLt
  have hdiv : (j.val * I.d + k.val) / I.d = j.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt k.isLt, Nat.zero_add]
  have hmod : (j.val * I.d + k.val) % I.d = k.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
  simp only [RAMInput.read_eq, encodeOV, show (2 : ℕ) < 3 by omega, show (2 : ℕ) ≠ 0 by omega,
    show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, hlt, and_true]
  rw [dite_eq_left_of_eq_true (eq_true (Nat.ne_of_gt hd))]
  have hj : (⟨(j.val * I.d + k.val) / I.d,
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm I.d I.n]; exact hlt)⟩ : Fin I.n) = j :=
    Fin.ext hdiv
  have hk : (⟨(j.val * I.d + k.val) % I.d, Nat.mod_lt _ hd⟩ : Fin I.d) = k := Fin.ext hmod
  rw [hj, hk]

/-- **OV-Hypothesis**: For every `ε > 0` and polynomial exponent `k : ℕ`, no Word-RAM algorithm
decides `OV` in time `O(n^{2 - ε} · (max 1 d)^k)`. -/
@[expose] def OVHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ k : ℕ,
    ¬ ∃ M : WordRAM,
      M.Decides encodeOV OVInst.HasOrthogonalPair ∧
      M.RunsInTime encodeOV (fun I ↦ (max 1 (I.n : ℝ)) ^ (2 - ε) * (max 1 (I.d : ℝ)) ^ k)

/-- Brute-force `O(n² d)` Word-RAM algorithm for Orthogonal Vectors. -/
@[expose] def ovNaiveRAM : WordRAM where
  wExp := 2
  hwExp := by omega
  outBanks := 1
  outLenReg := fun _ ↦ 7
  outBank := fun _ ↦ 0
  prog := RAMProg.seqList
    [ .readIn 0 0 (.lit 0)
    , .readIn 1 0 (.lit 1)
    , .assign 6 (.lit 0)
    , .forRange 2 (.reg 0)
        (.forRange 3 (.reg 0)
          (RAMProg.seqList
            [ .assign 5 (.lit 1)
            , .forRange 4 (.reg 1)
                (RAMProg.seqList
                  [ .readIn 8 1 (.binOp .add (.binOp .mul (.reg 2) (.reg 1)) (.reg 4))
                  , .readIn 9 2 (.binOp .add (.binOp .mul (.reg 3) (.reg 1)) (.reg 4))
                  , .ite (.binOp .mul (.reg 8) (.reg 9)) (.assign 5 (.lit 0)) .skip
                  ])
            , .ite (.reg 5) (.assign 6 (.lit 1)) .skip
            ]))
    , .store (.lit 0) (.lit 0) (.reg 6)
    , .assign 7 (.lit 1)
    ]

/-- Brute-force upper bound confirming `OV` is solvable in `O(n² · max 1 d)` time on a Word-RAM. -/
theorem ov_naive_upper_bound :
    ovNaiveRAM.Decides encodeOV OVInst.HasOrthogonalPair ∧
    ovNaiveRAM.RunsInTime encodeOV (fun I ↦ (I.n : ℝ) ^ 2 * max 1 (I.d : ℝ)) := by
  have hmain : ∀ I : OVInst,
      ovNaiveRAM.WordBounded (encodeOV I) ∧
      (ovNaiveRAM.evalRaw (encodeOV I)).bankLen 0 = 1 ∧
      ((ovNaiveRAM.evalRaw (encodeOV I)).read 0 0 = 1 ↔ I.HasOrthogonalPair) ∧
      ovNaiveRAM.time (encodeOV I) ≤ 16 * I.n * I.n * (I.d + 1) + 20 := by
    intro I
    set inp := encodeOV I
    set n := I.n
    set d := I.d
    set B := max (n * d + 2) (max n (max d 2))
    have hB2 : 2 ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hBn : n ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    have hBd : d ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hBnd : n * d + 2 ≤ B := le_max_left _ _
    let innerBody : RAMProg := RAMProg.seqList
      [ .readIn 8 1 (.binOp .add (.binOp .mul (.reg 2) (.reg 1)) (.reg 4))
      , .readIn 9 2 (.binOp .add (.binOp .mul (.reg 3) (.reg 1)) (.reg 4))
      , .ite (.binOp .mul (.reg 8) (.reg 9)) (.assign 5 (.lit 0)) .skip
      ]
    let jBody : RAMProg := RAMProg.seqList
      [ .assign 5 (.lit 1)
      , .forRange 4 (.reg 1) innerBody
      , .ite (.reg 5) (.assign 6 (.lit 1)) .skip
      ]
    -- Inner loop invariant over k < d
    have hinner : ∀ (i : Fin n) (j : Fin n) (st : RAMState),
        st.regs 0 = n → st.regs 1 = d → st.regs 2 = i.val → st.regs 3 = j.val →
        st.regs 5 = 1 →
        let r := RAMProg.execFor 4 (innerBody.exec inp) d 0 st
        r.1.regs 0 = n ∧ r.1.regs 1 = d ∧ r.1.regs 2 = i.val ∧ r.1.regs 3 = j.val ∧
        r.1.regs 6 = st.regs 6 ∧
        (r.1.regs 5 = 1 ↔ ∀ k : Fin d, !(I.A i k && I.B j k)) ∧
        (r.1.regs 5 = 0 ∨ r.1.regs 5 = 1) ∧
        r.2.1 ≤ 13 * d ∧ r.2.2 ≤ B := by
      intro i j st h0 h1 h2 h3 h5
      let Inv : ℕ → RAMState → Prop := fun k s ↦
        s.regs 0 = n ∧ s.regs 1 = d ∧ s.regs 2 = i.val ∧ s.regs 3 = j.val ∧
        s.regs 6 = st.regs 6 ∧
        (s.regs 5 = 1 ↔ ∀ c : Fin d, c.val < k → !(I.A i c && I.B j c)) ∧
        (s.regs 5 = 0 ∨ s.regs 5 = 1)
      have hres := RAMProg.execFor_inv 4 (innerBody.exec inp) d Inv (fun _ ↦ 12) B
        (fun k hk s hs ↦ by
          rcases hs with ⟨hs0, hs1, hs2, hs3, hs6, hs5, hs5b⟩
          let kf : Fin d := ⟨k, hk⟩
          have ha : inp.read 1 (i.val * d + k) = if I.A i kf then 1 else 0 :=
            encodeOV_read_A I i kf
          have hb : inp.read 2 (j.val * d + k) = if I.B j kf then 1 else 0 :=
            encodeOV_read_B I j kf
          have hik_lt : i.val * d + k < n * d := by
            calc i.val * d + k < i.val * d + d := by omega
              _ = (i.val + 1) * d := by ring
              _ ≤ n * d := Nat.mul_le_mul_right d i.isLt
          have hjk_lt : j.val * d + k < n * d := by
            calc j.val * d + k < j.val * d + d := by omega
              _ = (j.val + 1) * d := by ring
              _ ≤ n * d := Nat.mul_le_mul_right d j.isLt
          have hi_d : i.val * d ≤ n * d := Nat.mul_le_mul_right d i.isLt.le
          have hj_d : j.val * d ≤ n * d := Nat.mul_le_mul_right d j.isLt.le
          dsimp [innerBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 4),
            RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 4),
            RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 4),
            RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 8),
            RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 8),
            RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 8),
            RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 9),
            hs1, hs2, hs3, ha, hb]
          cases hAi : I.A i kf <;> cases hBj : I.B j kf <;> simp only [Bool.false_eq_true,
            ↓reduceIte, Nat.mul_zero, Nat.mul_one, one_ne_zero,
            not_false_eq_true, not_true_eq_false]
          all_goals
            refine ⟨⟨by simp [hs0], by simp [hs1], by simp [hs2], by simp [hs3], by simp [hs6],
              ?_, by simp [hs5b]⟩, by omega, by repeat first | apply max_le | omega⟩
            constructor
            · intro h c hc
              first
              | (simp at h; done)
              | (rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | heq
                 · exact hs5.mp h c hlt
                 · have hck : c = kf := Fin.ext heq
                   subst hck; simp [hAi, hBj])
            · intro hall
              have hk' := hall kf (by simp [kf])
              first
              | (simp [hAi, hBj] at hk'; done)
              | exact hs5.mpr (fun c hlt ↦ hall c (by omega)))
        st ⟨h0, h1, h2, h3, rfl, ⟨fun _ c hc ↦ by omega, fun _ ↦ h5⟩, Or.inr h5⟩
      rcases hres with ⟨⟨r0, r1, r2, r3, r6, r5, r5b⟩, hrs, hrm⟩
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hrs
      exact ⟨r0, r1, r2, r3, r6, by simpa using r5, r5b, hrs.trans (by omega),
        hrm.trans (max_le hBd le_rfl)⟩
    -- Middle loop over j < n
    have hmid : ∀ (i : Fin n) (st : RAMState),
        st.regs 0 = n → st.regs 1 = d → st.regs 2 = i.val →
        (st.regs 6 = 0 ∨ st.regs 6 = 1) →
        let r := RAMProg.execFor 3 (jBody.exec inp) n 0 st
        r.1.regs 0 = n ∧ r.1.regs 1 = d ∧ r.1.regs 2 = i.val ∧
        (r.1.regs 6 = 1 ↔ st.regs 6 = 1 ∨ ∃ j : Fin n, ∀ k : Fin d, !(I.A i k && I.B j k)) ∧
        (r.1.regs 6 = 0 ∨ r.1.regs 6 = 1) ∧
        r.2.1 ≤ n * (13 * d + 7) ∧ r.2.2 ≤ B := by
      intro i st h0 h1 h2 h6b
      let Inv : ℕ → RAMState → Prop := fun j s ↦
        s.regs 0 = n ∧ s.regs 1 = d ∧ s.regs 2 = i.val ∧
        (s.regs 6 = 1 ↔ st.regs 6 = 1 ∨ ∃ j' : Fin n, j'.val < j ∧
          ∀ k : Fin d, !(I.A i k && I.B j' k)) ∧
        (s.regs 6 = 0 ∨ s.regs 6 = 1)
      have hres := RAMProg.execFor_inv 3 (jBody.exec inp) n Inv (fun _ ↦ 13 * d + 6) B
        (fun j hj s hs ↦ by
          rcases hs with ⟨hs0, hs1, hs2, hs6, hs6b⟩
          set s1 := (s.setReg 3 j).setReg 5 1
          have hin := hinner i ⟨j, hj⟩ s1
            (by simp [s1, hs0]) (by simp [s1, hs1]) (by simp [s1, hs2])
            (by simp [s1]) (by simp [s1])
          rcases hrin : RAMProg.execFor 4 (innerBody.exec inp) d 0 s1 with ⟨s2, si, mi⟩
          rw [hrin] at hin; dsimp only at hin
          rcases hin with ⟨h20, h21, h22, _, h26, h25, h25b, hsi, hmi⟩
          have hs26 : s2.regs 6 = s.regs 6 := by simpa [s1] using h26
          dsimp [-ne_eq, jBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 5),
            RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 3), hs1]
          rw [show (s.setReg 3 j).setReg 5 1 = s1 from rfl, hrin]
          dsimp only
          split_ifs with hc
          · have h51 : s2.regs 5 = 1 := by omega
            have horth := h25.mp h51
            refine ⟨⟨by simp [h20], by simp [h21], by simp [h22], ?_, Or.inr (by simp)⟩,
              by omega, by repeat first | apply max_le | exact hmi | omega⟩
            simp only [RAMState.setReg_regs_self, true_iff]
            exact Or.inr ⟨⟨j, hj⟩, by simp, horth⟩
          · have h50 : s2.regs 5 = 0 := by omega
            have hnorth : ¬ ∀ k : Fin d, !(I.A i k && I.B ⟨j, hj⟩ k) := fun h ↦ by
              have := h25.mpr h; omega
            refine ⟨⟨h20, h21, h22, ?_, by rw [hs26]; exact hs6b⟩,
              by omega, by repeat first | apply max_le | exact hmi | omega⟩
            rw [hs26, hs6]
            constructor
            · rintro (h | ⟨j', hj', ho⟩)
              · exact Or.inl h
              · exact Or.inr ⟨j', by omega, ho⟩
            · rintro (h | ⟨j', hj', ho⟩)
              · exact Or.inl h
              · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | heq
                · exact Or.inr ⟨j', hlt, ho⟩
                · exact absurd (by simpa [show j' = ⟨j, hj⟩ from Fin.ext heq] using ho) hnorth)
        st ⟨h0, h1, h2, by simp, h6b⟩
      rcases hres with ⟨⟨r0, r1, r2, r6, r6b⟩, hrs, hrm⟩
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hrs
      exact ⟨r0, r1, r2, by simpa using r6, r6b, hrs.trans (by nlinarith),
        hrm.trans (max_le hBn le_rfl)⟩
    -- Outer loop over i < n
    let outerBody : RAMProg := .forRange 3 (.reg 0) jBody
    let InvO : ℕ → RAMState → Prop := fun i s ↦
      s.regs 0 = n ∧ s.regs 1 = d ∧
      (s.regs 6 = 1 ↔ ∃ i' : Fin n, i'.val < i ∧
        ∃ j : Fin n, ∀ k : Fin d, !(I.A i' k && I.B j k)) ∧
      (s.regs 6 = 0 ∨ s.regs 6 = 1)
    set st0 : RAMState := ((RAMState.init.setReg 0 n).setReg 1 d).setReg 6 0
    have hout := RAMProg.execFor_inv 2 (outerBody.exec inp) n InvO
      (fun _ ↦ n * (13 * d + 7) + 2) B
      (fun i hi s hs ↦ by
        rcases hs with ⟨hs0, hs1, hs6, hs6b⟩
        have hm := hmid ⟨i, hi⟩ (s.setReg 2 i)
          (by simp [hs0]) (by simp [hs1]) (by simp) (by simpa using hs6b)
        rcases hrmid : RAMProg.execFor 3 (jBody.exec inp) n 0 (s.setReg 2 i) with ⟨s1, sm, mm⟩
        rw [hrmid] at hm; dsimp only at hm
        rcases hm with ⟨h10, h11, _, h16, h16b, hsm, hmm⟩
        dsimp [outerBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 2), hs0]
        rw [hrmid]; dsimp only
        refine ⟨⟨h10, h11, ?_, h16b⟩, by omega, by repeat first | apply max_le | exact hmm | omega⟩
        rw [h16]
        simp only [RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 2), hs6]
        constructor
        · rintro (⟨i', hi', h⟩ | h)
          · exact ⟨i', by omega, h⟩
          · exact ⟨⟨i, hi⟩, by simp, h⟩
        · rintro ⟨i', hi', h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
          · exact Or.inl ⟨i', hlt, h⟩
          · exact Or.inr (by simpa [show i' = ⟨i, hi⟩ from Fin.ext heq] using h))
      st0 ⟨by simp [st0], by simp [st0], by simp [st0], Or.inl (by simp [st0])⟩
    rcases hro : RAMProg.execFor 2 (outerBody.exec inp) n 0 st0 with ⟨stO, sO, mO⟩
    rw [hro] at hout; dsimp only at hout
    rcases hout with ⟨⟨_, _, hO6, hO6b⟩, hsO, hmO⟩
    have hmO' : mO ≤ B := hmO.trans (max_le hBn le_rfl)
    set stF := (stO.setMem 0 0 (stO.regs 6)).setReg 7 1
    have hrun : ovNaiveRAM.runInit inp =
        (stF, 6 + sO, max (max 0 n) (max (max 1 d) (max 0 (max (max n mO)
          (max (max 0 (max 0 (stO.regs 6))) 1))))) := by
      have hr00 : inp.read 0 0 = n := encodeOV_read_0_0 I
      have hr01 : inp.read 0 1 = d := encodeOV_read_0_1 I
      change (RAMProg.seq (.readIn 0 0 (.lit 0))
        (RAMProg.seq (.readIn 1 0 (.lit 1))
          (RAMProg.seq (.assign 6 (.lit 0))
            (RAMProg.seq (.forRange 2 (.reg 0) outerBody)
              (RAMProg.seq (.store (.lit 0) (.lit 0) (.reg 6)) (.assign 7 (.lit 1))))))).exec
        inp .init = _
      dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [hr00, hr01, RAMState.setReg_regs_ne _
        (by decide : (0 : ℕ) ≠ 1), RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 6),
        RAMState.setReg_regs_self]
      rw [show ((RAMState.init.setReg 0 n).setReg 1 d).setReg 6 0 = st0 from rfl, hro]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · dsimp only; omega
      · simp only [max_assoc]
    have hsO_le : sO ≤ n + n * (n * (13 * d + 7) + 2) := by
      simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using hsO
    have htime_le : ovNaiveRAM.time inp ≤ 16 * n * n * (d + 1) + 20 := by
      rw [WordRAM.time_eq, hrun]; dsimp only
      have h3n : 3 * n ≤ 3 * (n * n) := by
        rcases eq_or_ne n 0 with hn0 | _
        · simp [hn0]
        · exact Nat.mul_le_mul_left 3 (Nat.le_mul_self n)
      have : n + n * (n * (13 * d + 7) + 2) ≤ 16 * n * n * (d + 1) := by nlinarith
      omega
    refine ⟨?_, ?_, ?_, htime_le⟩
    · -- WordBounded
      set Z := inp.baseBound + ovNaiveRAM.time inp + 2
      have hnd_b : n * d ≤ inp.baseBound := by
        have hlen1 : inp.bankLen 1 = n * d := by simp [inp, encodeOV, n, d]
        rw [← hlen1]; exact inp.bankLen_le_baseBound 1
      have hn_b : n ≤ inp.baseBound := by
        have hr00 : inp.read 0 0 = n := encodeOV_read_0_0 I
        rw [← hr00]; exact inp.read_le_baseBound 0 0
      have hd_b : d ≤ inp.baseBound := by
        have hr01 : inp.read 0 1 = d := encodeOV_read_0_1 I
        rw [← hr01]; exact inp.read_le_baseBound 0 1
      have hB_le : B ≤ Z ^ 2 := by
        have h1 : B ≤ Z := by repeat first | apply max_le | omega
        nlinarith
      have hO6_le : stO.regs 6 ≤ B := by omega
      rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, hrun]
      refine (?_ : _ ≤ B).trans hB_le
      repeat first | apply max_le | exact hmO' | exact hO6_le | omega
    · rw [WordRAM.evalRaw_eq, hrun]; simp [ovNaiveRAM, stF]
    · rw [WordRAM.evalRaw_eq, hrun]
      simp only [ovNaiveRAM, RAMInput.read_eq, stF, RAMState.setReg_regs_self,
        RAMState.setReg_mem, RAMState.setMem_eq, Nat.zero_lt_one, ↓reduceIte, and_self]
      simpa [OVInst.HasOrthogonalPair] using hO6
  refine ⟨fun I ↦ ⟨(hmain I).1, (hmain I).2.1, (hmain I).2.2.1⟩, 52, by positivity, fun I ↦ ?_⟩
  have ht : (ovNaiveRAM.time (encodeOV I) : ℝ) ≤
      16 * (I.n : ℝ) * (I.n : ℝ) * ((I.d : ℝ) + 1) + 20 := by
    exact_mod_cast (hmain I).2.2.2
  have hd1 : (I.d : ℝ) + 1 ≤ 2 * max 1 (I.d : ℝ) := by
    have h1 : (1 : ℝ) ≤ max 1 (I.d : ℝ) := le_max_left _ _
    have h2 : (I.d : ℝ) ≤ max 1 (I.d : ℝ) := le_max_right _ _
    linarith
  have hsq : (I.n : ℝ) * (I.n : ℝ) * ((I.d : ℝ) + 1) ≤ 2 * ((I.n : ℝ) ^ 2 * max 1 (I.d : ℝ)) := by
    have hn0 : (0 : ℝ) ≤ (I.n : ℝ) * (I.n : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc (I.n : ℝ) * (I.n : ℝ) * ((I.d : ℝ) + 1)
        ≤ (I.n : ℝ) * (I.n : ℝ) * (2 * max 1 (I.d : ℝ)) := mul_le_mul_of_nonneg_left hd1 hn0
      _ = 2 * ((I.n : ℝ) ^ 2 * max 1 (I.d : ℝ)) := by ring
  set S := max 1 ((I.n : ℝ) ^ 2 * max 1 (I.d : ℝ))
  have h1S : (1 : ℝ) ≤ S := le_max_left _ _
  have h2S : (I.n : ℝ) ^ 2 * max 1 (I.d : ℝ) ≤ S := le_max_right _ _
  linarith

/-! ### 2. Boolean Matrix Multiplication (`BMM`) & Combinatorial BMM Hypothesis -/

/-- An instance of `n × n` Boolean Matrix Multiplication. -/
structure BMMInst where
  /-- Matrix dimension `n`. -/
  n : ℕ
  /-- Left `n × n` Boolean matrix. -/
  A : Fin n → Fin n → Bool
  /-- Right `n × n` Boolean matrix. -/
  B : Fin n → Fin n → Bool

/-- Entry `(i, j)` of the Boolean matrix product `A × B`. -/
@[expose] def BMMInst.prodProp (I : BMMInst) (i j : Fin I.n) : Prop :=
  ∃ k : Fin I.n, I.A i k = true ∧ I.B k j = true

/-- Word-RAM encoding of a `BMMInst`:
- bank `0` (len `1`): `[n]`,
- bank `1` (len `n * n`): flattened matrix `A` (`A i k` at `i * n + k`),
- bank `2` (len `n * n`): flattened matrix `B` (`B k j` at `k * n + j`). -/
@[expose] def encodeBMM (I : BMMInst) : RAMInput where
  numBanks := 3
  len := fun b ↦ if b = 0 then 1 else I.n * I.n
  data := fun b idx ↦
    if b = 0 then I.n
    else if h : I.n ≠ 0 ∧ idx < I.n * I.n then
      have hn : 0 < I.n := Nat.pos_of_ne_zero h.1
      let row : Fin I.n := ⟨idx / I.n, Nat.div_lt_of_lt_mul h.2⟩
      let col : Fin I.n := ⟨idx % I.n, Nat.mod_lt idx hn⟩
      if b = 1 then if I.A row col then 1 else 0
      else if I.B row col then 1 else 0
    else 0

theorem encodeBMM_eq (I : BMMInst) :
    encodeBMM I =
      { numBanks := 3
        len := fun b ↦ if b = 0 then 1 else I.n * I.n
        data := fun b idx ↦
          if b = 0 then I.n
          else if h : I.n ≠ 0 ∧ idx < I.n * I.n then
            have hn : 0 < I.n := Nat.pos_of_ne_zero h.1
            let row : Fin I.n := ⟨idx / I.n, Nat.div_lt_of_lt_mul h.2⟩
            let col : Fin I.n := ⟨idx % I.n, Nat.mod_lt idx hn⟩
            if b = 1 then if I.A row col then 1 else 0
            else if I.B row col then 1 else 0
          else 0 } := rfl

theorem encodeBMM_read_0 (I : BMMInst) : (encodeBMM I).read 0 0 = I.n := by
  simp [encodeBMM]

theorem encodeBMM_read_A (I : BMMInst) (i k : Fin I.n) :
    (encodeBMM I).read 1 (i.val * I.n + k.val) = if I.A i k then 1 else 0 := by
  have hn : 0 < I.n := Nat.zero_lt_of_lt k.isLt
  have hlt : i.val * I.n + k.val < I.n * I.n := by
    calc i.val * I.n + k.val < i.val * I.n + I.n := by omega
      _ = (i.val + 1) * I.n := by ring
      _ ≤ I.n * I.n := Nat.mul_le_mul_right I.n i.isLt
  have hdiv : (i.val * I.n + k.val) / I.n = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt k.isLt, Nat.zero_add]
  have hmod : (i.val * I.n + k.val) % I.n = k.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
  simp only [RAMInput.read_eq, encodeBMM, show (1 : ℕ) < 3 by omega, show (1 : ℕ) ≠ 0 by omega,
    ↓reduceIte, hlt, and_true]
  rw [dite_eq_left_of_eq_true (eq_true (Nat.ne_of_gt hn))]
  have hi : (⟨(i.val * I.n + k.val) / I.n, Nat.div_lt_of_lt_mul hlt⟩ : Fin I.n) = i := Fin.ext hdiv
  have hk : (⟨(i.val * I.n + k.val) % I.n, Nat.mod_lt _ hn⟩ : Fin I.n) = k := Fin.ext hmod
  rw [hi, hk]

theorem encodeBMM_read_B (I : BMMInst) (k j : Fin I.n) :
    (encodeBMM I).read 2 (k.val * I.n + j.val) = if I.B k j then 1 else 0 := by
  have hn : 0 < I.n := Nat.zero_lt_of_lt j.isLt
  have hlt : k.val * I.n + j.val < I.n * I.n := by
    calc k.val * I.n + j.val < k.val * I.n + I.n := by omega
      _ = (k.val + 1) * I.n := by ring
      _ ≤ I.n * I.n := Nat.mul_le_mul_right I.n k.isLt
  have hdiv : (k.val * I.n + j.val) / I.n = k.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hmod : (k.val * I.n + j.val) % I.n = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  simp only [RAMInput.read_eq, encodeBMM, show (2 : ℕ) < 3 by omega, show (2 : ℕ) ≠ 0 by omega,
    show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, hlt, and_true]
  rw [dite_eq_left_of_eq_true (eq_true (Nat.ne_of_gt hn))]
  have hk : (⟨(k.val * I.n + j.val) / I.n, Nat.div_lt_of_lt_mul hlt⟩ : Fin I.n) = k := Fin.ext hdiv
  have hj : (⟨(k.val * I.n + j.val) % I.n, Nat.mod_lt _ hn⟩ : Fin I.n) = j := Fin.ext hmod
  rw [hk, hj]

/-- Output predicate for `BMM`: bank `0` has length `n²` and cell `i * n + j` is nonzero iff
`(A × B)[i, j] = 1`. -/
@[expose] def IsBMMOutput (I : BMMInst) (out : RAMInput) : Prop :=
  out.bankLen 0 = I.n * I.n ∧
  ∀ i j : Fin I.n, (out.read 0 (i.val * I.n + j.val) ≠ 0) ↔ I.prodProp i j

theorem IsBMMOutput_iff (I : BMMInst) (out : RAMInput) :
    IsBMMOutput I out ↔
      out.bankLen 0 = I.n * I.n ∧
        ∀ i j : Fin I.n, (out.read 0 (i.val * I.n + j.val) ≠ 0) ↔ I.prodProp i j := Iff.rfl

/-- **Combinatorial BMM Hypothesis** parameterized over a class `𝒞 : Set WordRAM` of combinatorial
Word-RAM algorithms (matching Section 4's note that "combinatorial algorithm" is an informal class
closed under combinatorial reductions; `Set.univ` is a concrete witness). -/
@[expose] def ComBMMHypothesis (𝒞 : Set WordRAM) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ M ∈ 𝒞, M.Computes encodeBMM IsBMMOutput ∧
      M.RunsInTime encodeBMM (fun I ↦ (I.n : ℝ) ^ (3 - ε))

/-- Straightforward `O(n³)` combinatorial Word-RAM algorithm for `BMM`. -/
@[expose] def bmmNaiveRAM : WordRAM where
  wExp := 2
  hwExp := by omega
  outBanks := 1
  outLenReg := fun _ ↦ 6
  outBank := fun _ ↦ 0
  prog := RAMProg.seqList
    [ .readIn 0 0 (.lit 0)
    , .assign 6 (.binOp .mul (.reg 0) (.reg 0))
    , .forRange 1 (.reg 0)
        (.forRange 2 (.reg 0)
          (RAMProg.seqList
            [ .assign 4 (.lit 0)
            , .forRange 3 (.reg 0)
                (RAMProg.seqList
                  [ .readIn 7 1 (.binOp .add (.binOp .mul (.reg 1) (.reg 0)) (.reg 3))
                  , .readIn 8 2 (.binOp .add (.binOp .mul (.reg 3) (.reg 0)) (.reg 2))
                  , .ite (.binOp .mul (.reg 7) (.reg 8)) (.assign 4 (.lit 1)) .skip
                  ])
            , .store (.lit 0) (.binOp .add (.binOp .mul (.reg 1) (.reg 0)) (.reg 2)) (.reg 4)
            ]))
    ]

/-- Straightforward `O(n³)` upper bound for `BMM` on a Word-RAM. -/
theorem bmm_naive_upper_bound :
    bmmNaiveRAM.Computes encodeBMM IsBMMOutput ∧
    bmmNaiveRAM.RunsInTime encodeBMM (fun I ↦ (I.n : ℝ) ^ 3) := by
  have hmain : ∀ I : BMMInst,
      bmmNaiveRAM.WordBounded (encodeBMM I) ∧
      IsBMMOutput I (bmmNaiveRAM.evalRaw (encodeBMM I)) ∧
      bmmNaiveRAM.time (encodeBMM I) ≤ 25 * I.n ^ 3 + 10 := by
    intro I
    set inp := encodeBMM I
    set n := I.n
    set B := max (n * n + 2) (max n 2)
    have hB2 : 2 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    have hBn : n ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    have hBnn : n * n + 2 ≤ B := le_max_left _ _
    let innerBody : RAMProg := RAMProg.seqList
      [ .readIn 7 1 (.binOp .add (.binOp .mul (.reg 1) (.reg 0)) (.reg 3))
      , .readIn 8 2 (.binOp .add (.binOp .mul (.reg 3) (.reg 0)) (.reg 2))
      , .ite (.binOp .mul (.reg 7) (.reg 8)) (.assign 4 (.lit 1)) .skip
      ]
    let jBody : RAMProg := RAMProg.seqList
      [ .assign 4 (.lit 0)
      , .forRange 3 (.reg 0) innerBody
      , .store (.lit 0) (.binOp .add (.binOp .mul (.reg 1) (.reg 0)) (.reg 2)) (.reg 4)
      ]
    have hinner : ∀ (i j : Fin n) (st : RAMState),
        st.regs 0 = n → st.regs 1 = i.val → st.regs 2 = j.val → st.regs 4 = 0 →
        st.regs 6 = n * n →
        let r := RAMProg.execFor 3 (innerBody.exec inp) n 0 st
        r.1.regs 0 = n ∧ r.1.regs 1 = i.val ∧ r.1.regs 2 = j.val ∧ r.1.regs 6 = n * n ∧
        r.1.mem = st.mem ∧
        (r.1.regs 4 ≠ 0 ↔ I.prodProp i j) ∧ r.1.regs 4 ≤ 1 ∧
        r.2.1 ≤ 13 * n ∧ r.2.2 ≤ B := by
      intro i j st h0 h1 h2 h4 h6
      let Inv : ℕ → RAMState → Prop := fun k s ↦
        s.regs 0 = n ∧ s.regs 1 = i.val ∧ s.regs 2 = j.val ∧ s.regs 6 = n * n ∧
        s.mem = st.mem ∧
        (s.regs 4 ≠ 0 ↔ ∃ c : Fin n, c.val < k ∧ I.A i c = true ∧ I.B c j = true) ∧
        s.regs 4 ≤ 1
      have hres := RAMProg.execFor_inv 3 (innerBody.exec inp) n Inv (fun _ ↦ 12) B
        (fun k hk s hs ↦ by
          rcases hs with ⟨hs0, hs1, hs2, hs6, hsm, hs4, hs4b⟩
          let kf : Fin n := ⟨k, hk⟩
          have ha : inp.read 1 (i.val * n + k) = if I.A i kf then 1 else 0 :=
            encodeBMM_read_A I i kf
          have hb : inp.read 2 (k * n + j.val) = if I.B kf j then 1 else 0 :=
            encodeBMM_read_B I kf j
          have hik_lt : i.val * n + k < n * n := by
            calc i.val * n + k < i.val * n + n := by omega
              _ = (i.val + 1) * n := by ring
              _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
          have hkj_lt : k * n + j.val < n * n := by
            calc k * n + j.val < k * n + n := by omega
              _ = (k + 1) * n := by ring
              _ ≤ n * n := Nat.mul_le_mul_right n hk
          have hi_n : i.val * n ≤ n * n := Nat.mul_le_mul_right n i.isLt.le
          have hk_n : k * n ≤ n * n := Nat.mul_le_mul_right n hk.le
          dsimp [innerBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 3),
            RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 3),
            RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 3),
            RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 7),
            RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 7),
            RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 7),
            RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 8),
            hs0, hs1, hs2, ha, hb]
          cases hAi : I.A i kf <;> cases hBj : I.B kf j <;> simp only [Bool.false_eq_true,
            ↓reduceIte, Nat.mul_zero, Nat.mul_one, one_ne_zero,
            not_false_eq_true, not_true_eq_false]
          all_goals
            refine ⟨⟨by simp [hs0], by simp [hs1], by simp [hs2], by simp [hs6],
              by simp [hsm], ?_, by simp [hs4b]⟩, by omega, by repeat first | apply max_le | omega⟩
            constructor
            · intro h
              first
              | exact ⟨kf, by simp [kf], hAi, hBj⟩
              | (have ⟨c, hc, ha', hb'⟩ := hs4.mp h; exact ⟨c, by omega, ha', hb'⟩)
            · rintro ⟨c, hc, ha', hb'⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | heq
              · first
                | exact one_ne_zero
                | exact hs4.mpr ⟨c, hlt, ha', hb'⟩
              · have hck : c = kf := Fin.ext heq
                subst hck; simp [hAi, hBj] at ha' hb' ⊢)
        st ⟨h0, h1, h2, h6, rfl, by simp [h4], by omega⟩
      rcases hres with ⟨⟨r0, r1, r2, r6, rm, r4, r4b⟩, hrs, hrm⟩
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hrs
      exact ⟨r0, r1, r2, r6, rm, by simpa [BMMInst.prodProp] using r4, r4b,
        hrs.trans (by omega), hrm.trans (max_le hBn le_rfl)⟩
    -- Middle loop over j < n
    have hmid : ∀ (i : Fin n) (st : RAMState),
        st.regs 0 = n → st.regs 1 = i.val → st.regs 6 = n * n →
        let r := RAMProg.execFor 2 (jBody.exec inp) n 0 st
        r.1.regs 0 = n ∧ r.1.regs 1 = i.val ∧ r.1.regs 6 = n * n ∧
        (∀ j : Fin n, (r.1.mem 0 (i.val * n + j.val) ≠ 0) ↔ I.prodProp i j) ∧
        (∀ a, (a < i.val * n ∨ (i.val + 1) * n ≤ a) → r.1.mem 0 a = st.mem 0 a) ∧
        r.2.1 ≤ n * (13 * n + 7) ∧ r.2.2 ≤ B := by
      intro i st h0 h1 h6
      let Inv : ℕ → RAMState → Prop := fun j s ↦
        s.regs 0 = n ∧ s.regs 1 = i.val ∧ s.regs 6 = n * n ∧
        (∀ j' : Fin n, j'.val < j → (s.mem 0 (i.val * n + j'.val) ≠ 0 ↔ I.prodProp i j')) ∧
        (∀ a, (a < i.val * n ∨ i.val * n + j ≤ a) → s.mem 0 a = st.mem 0 a)
      have hres := RAMProg.execFor_inv 2 (jBody.exec inp) n Inv (fun _ ↦ 13 * n + 6) B
        (fun j hj s hs ↦ by
          rcases hs with ⟨hs0, hs1, hs6, hmemDone, hmemOth⟩
          set s1 := (s.setReg 2 j).setReg 4 0
          have hin := hinner i ⟨j, hj⟩ s1
            (by simp [s1, hs0]) (by simp [s1, hs1]) (by simp [s1]) (by simp [s1])
            (by simp [s1, hs6])
          rcases hrin : RAMProg.execFor 3 (innerBody.exec inp) n 0 s1 with ⟨s2, si, mi⟩
          rw [hrin] at hin; dsimp only at hin
          rcases hin with ⟨h20, h21, h22, h26, h2m, h24, h24b, hsi, hmi⟩
          have hs2m : ∀ a, s2.mem 0 a = s.mem 0 a := fun a ↦ by simp [h2m, s1]
          have hij_lt : i.val * n + j < n * n := by
            calc i.val * n + j < i.val * n + n := by omega
              _ = (i.val + 1) * n := by ring
              _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
          have hi_n : i.val * n ≤ n * n := Nat.mul_le_mul_right n i.isLt.le
          dsimp [jBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 4),
            RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 2), hs0]
          rw [show (s.setReg 2 j).setReg 4 0 = s1 from rfl, hrin]
          dsimp only
          rw [h21, h20, h22]
          refine ⟨⟨by simp [h20], by simp [h21], by simp [h26], ?_, ?_⟩, by omega,
            by repeat first | apply max_le | exact hmi | omega⟩
          · intro j' hj'
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | heq
            · simp only [RAMState.setMem_eq, show i.val * n + j'.val ≠ i.val * n + j by omega,
              and_false, ↓reduceIte, hs2m]
              exact hmemDone j' hlt
            · have hjj : j' = ⟨j, hj⟩ := Fin.ext heq
              subst hjj
              simp only [RAMState.setMem_eq, true_and, ↓reduceIte]
              exact h24
          · intro a ha
            simp only [RAMState.setMem_eq, show a ≠ i.val * n + j by omega, and_false,
              ↓reduceIte, hs2m]
            exact hmemOth a (by omega))
        st ⟨h0, h1, h6, fun _ h ↦ by omega, fun _ _ ↦ rfl⟩
      rcases hres with ⟨⟨r0, r1, r6, rmDone, rmOth⟩, hrs, hrm⟩
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hrs
      refine ⟨r0, r1, r6, fun j ↦ rmDone j j.isLt, fun a ha ↦ rmOth a ?_,
        hrs.trans (by nlinarith), hrm.trans (max_le hBn le_rfl)⟩
      rcases ha with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    -- Outer loop over i < n
    let outerBody : RAMProg := .forRange 2 (.reg 0) jBody
    let InvO : ℕ → RAMState → Prop := fun i s ↦
      s.regs 0 = n ∧ s.regs 6 = n * n ∧
      (∀ (i' j : Fin n), i'.val < i → (s.mem 0 (i'.val * n + j.val) ≠ 0 ↔ I.prodProp i' j))
    set st0 : RAMState := (RAMState.init.setReg 0 n).setReg 6 (n * n)
    have hout := RAMProg.execFor_inv 1 (outerBody.exec inp) n InvO
      (fun _ ↦ n * (13 * n + 7) + 2) B
      (fun i hi s hs ↦ by
        rcases hs with ⟨hs0, hs6, hdone⟩
        have hm := hmid ⟨i, hi⟩ (s.setReg 1 i) (by simp [hs0]) (by simp) (by simp [hs6])
        rcases hrmid : RAMProg.execFor 2 (jBody.exec inp) n 0 (s.setReg 1 i) with ⟨s1, sm, mm⟩
        rw [hrmid] at hm; dsimp only at hm
        rcases hm with ⟨h10, _, h16, h1row, h1oth, hsm, hmm⟩
        dsimp [outerBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 1), hs0]
        rw [hrmid]; dsimp only
        refine ⟨⟨h10, h16, ?_⟩, by omega, by repeat first | apply max_le | exact hmm | omega⟩
        intro i' j hi'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
        · have hlt_idx : i'.val * n + j.val < i * n := by
            calc i'.val * n + j.val < i'.val * n + n := by omega
              _ = (i'.val + 1) * n := by ring
              _ ≤ i * n := Nat.mul_le_mul_right n hlt
          rw [h1oth _ (Or.inl hlt_idx)]
          simpa using hdone i' j hlt
        · have hii : i' = ⟨i, hi⟩ := Fin.ext heq
          subst hii; exact h1row j)
      st0 ⟨by simp [st0], by simp [st0], fun _ _ h ↦ by omega⟩
    rcases hro : RAMProg.execFor 1 (outerBody.exec inp) n 0 st0 with ⟨stO, sO, mO⟩
    rw [hro] at hout; dsimp only at hout
    rcases hout with ⟨⟨_, hO6, hOdone⟩, hsO, hmO⟩
    have hmO' : mO ≤ B := hmO.trans (max_le hBn le_rfl)
    have hrun : bmmNaiveRAM.runInit inp =
        (stO, 4 + sO, max (max 0 n) (max (max (n * n) (max n n)) (max n mO))) := by
      have hr0 : inp.read 0 0 = n := encodeBMM_read_0 I
      change (RAMProg.seq (.readIn 0 0 (.lit 0))
        (RAMProg.seq (.assign 6 (.binOp .mul (.reg 0) (.reg 0)))
          (.forRange 1 (.reg 0) outerBody))).exec inp .init = _
      dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [hr0, RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 6)]
      rw [show (RAMState.init.setReg 0 n).setReg 6 (n * n) = st0 from rfl, hro]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · dsimp only; omega
      · simp only [max_assoc]
    have hsO_le : sO ≤ n + n * (n * (13 * n + 7) + 2) := by
      simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using hsO
    have htime_le : bmmNaiveRAM.time inp ≤ 25 * n ^ 3 + 10 := by
      rw [WordRAM.time_eq, hrun]; dsimp only
      have : n + n * (n * (13 * n + 7) + 2) ≤ 25 * n ^ 3 := by
        rcases eq_or_ne n 0 with hn0 | hnp
        · simp [hn0]
        · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hnp
          have h1 : n ^ 2 ≤ n ^ 3 := by nlinarith
          have h2 : n ≤ n ^ 3 := by nlinarith
          nlinarith
      omega
    refine ⟨?_, ?_, htime_le⟩
    · set Z := inp.baseBound + bmmNaiveRAM.time inp + 2
      have hnn_b : n * n ≤ inp.baseBound := by
        have hlen1 : inp.bankLen 1 = n * n := by simp [inp, encodeBMM, n]
        rw [← hlen1]; exact inp.bankLen_le_baseBound 1
      have hn_b : n ≤ inp.baseBound := by
        have hr0 : inp.read 0 0 = n := encodeBMM_read_0 I
        rw [← hr0]; exact inp.read_le_baseBound 0 0
      have hB_le : B ≤ Z ^ 2 := by
        have h1 : B ≤ Z := by repeat first | apply max_le | omega
        nlinarith
      rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, hrun]
      refine (?_ : _ ≤ B).trans hB_le
      repeat first | apply max_le | exact hmO' | omega
    · rw [WordRAM.evalRaw_eq, hrun]
      refine ⟨by simp [bmmNaiveRAM, hO6, n], fun i j ↦ ?_⟩
      have hij : i.val * I.n + j.val < n * n := by
        calc i.val * I.n + j.val < i.val * I.n + I.n := by omega
          _ = (i.val + 1) * I.n := by ring
          _ ≤ I.n * I.n := Nat.mul_le_mul_right I.n i.isLt
      simp only [bmmNaiveRAM, RAMInput.read_eq, hO6, Nat.zero_lt_one, hij, ↓reduceIte, and_self]
      exact hOdone i j i.isLt
  refine ⟨fun I ↦ ⟨(hmain I).1, (hmain I).2.1⟩, 35, by positivity, fun I ↦ ?_⟩
  have ht : (bmmNaiveRAM.time (encodeBMM I) : ℝ) ≤ 25 * (I.n : ℝ) ^ 3 + 10 := by
    exact_mod_cast (hmain I).2.2
  have h1 : (1 : ℝ) ≤ max 1 ((I.n : ℝ) ^ 3) := le_max_left _ _
  have h2 : (I.n : ℝ) ^ 3 ≤ max 1 ((I.n : ℝ) ^ 3) := le_max_right _ _
  linarith

/-! ### 3. Sparse Boolean Matrix Multiplication (`SBMM`) -/

/-- An instance of Sparse Boolean Matrix Multiplication: matrices `A, B` represented explicitly by
duplicate-free lists of their `1`-entries. -/
structure SBMMInst where
  /-- Matrix dimension `n`. -/
  n : ℕ
  /-- Left `n × n` Boolean matrix. -/
  A : Fin n → Fin n → Bool
  /-- Right `n × n` Boolean matrix. -/
  B : Fin n → Fin n → Bool
  /-- Duplicate-free list of `1`-entries of `A`. -/
  listA : List (Fin n × Fin n)
  /-- Duplicate-free list of `1`-entries of `B`. -/
  listB : List (Fin n × Fin n)
  /-- `listA` is duplicate-free and exact for `A`. -/
  hA : listA.Nodup ∧ ∀ p : Fin n × Fin n, p ∈ listA ↔ A p.1 p.2 = true
  /-- `listB` is duplicate-free and exact for `B`. -/
  hB : listB.Nodup ∧ ∀ p : Fin n × Fin n, p ∈ listB ↔ B p.1 p.2 = true

/-- Product relation `(A × B)[i, j] = 1` for an `SBMMInst`. -/
@[expose] def SBMMInst.prodSet (I : SBMMInst) : Finset (Fin I.n × Fin I.n) :=
  Finset.univ.filter fun p ↦ ∃ k : Fin I.n, I.A p.1 k = true ∧ I.B k p.2 = true

theorem SBMMInst.prodSet_eq (I : SBMMInst) :
    SBMMInst.prodSet I =
      Finset.univ.filter fun p ↦ ∃ k : Fin I.n, I.A p.1 k = true ∧ I.B k p.2 = true := rfl

/-- Total number of `1`-entries `m = |A| + |B| + |A × B|`. -/
@[expose] def SBMMInst.totalEntries (I : SBMMInst) : ℕ :=
  I.listA.length + I.listB.length + I.prodSet.card

/-- Word-RAM encoding of an `SBMMInst`:
- bank `0` (len `3`): `[n, |listA|, |listB|]`,
- banks `1, 2` (len `|listA|`): `(row, col)` arrays of `listA`,
- banks `3, 4` (len `|listB|`): `(row, col)` arrays of `listB`. -/
@[expose] def encodeSBMM (I : SBMMInst) : RAMInput where
  numBanks := 5
  len := fun b ↦
    if b = 0 then 3
    else if b = 1 ∨ b = 2 then I.listA.length
    else I.listB.length
  data := fun b idx ↦
    if b = 0 then if idx = 0 then I.n else if idx = 1 then I.listA.length else I.listB.length
    else if b = 1 then match I.listA[idx]? with | some p => p.1.val | none => 0
    else if b = 2 then match I.listA[idx]? with | some p => p.2.val | none => 0
    else if b = 3 then match I.listB[idx]? with | some p => p.1.val | none => 0
    else match I.listB[idx]? with | some p => p.2.val | none => 0

theorem encodeSBMM_eq (I : SBMMInst) :
    encodeSBMM I =
      { numBanks := 5
        len := fun b ↦
          if b = 0 then 3
          else if b = 1 ∨ b = 2 then I.listA.length
          else I.listB.length
        data := fun b idx ↦
          if b = 0 then if idx = 0 then I.n else if idx = 1 then I.listA.length else I.listB.length
          else if b = 1 then match I.listA[idx]? with | some p => p.1.val | none => 0
          else if b = 2 then match I.listA[idx]? with | some p => p.2.val | none => 0
          else if b = 3 then match I.listB[idx]? with | some p => p.1.val | none => 0
          else match I.listB[idx]? with | some p => p.2.val | none => 0 } := rfl

/-- Output predicate for `SBMM`: duplicate-free list of `(i, j)` pairs in `A × B`. -/
@[expose] def IsSBMMOutput (I : SBMMInst) (out : RAMInput) : Prop :=
  RAMEnumerator.IsPairListOutput (I.prodSet.image fun p ↦ (p.1.val, p.2.val)) out

theorem IsSBMMOutput_iff (I : SBMMInst) (out : RAMInput) :
    IsSBMMOutput I out ↔
      RAMEnumerator.IsPairListOutput (I.prodSet.image fun p ↦ (p.1.val, p.2.val)) out := Iff.rfl

/-- **SBMM-Hypothesis**: No Word-RAM algorithm computes `SBMM` in time `O(m)` where `m` is the
total number of `1`-entries across `A`, `B`, and `A × B`. -/
@[expose] def SBMMHypothesis : Prop :=
  ¬ ∃ M : WordRAM,
    M.Computes encodeSBMM IsSBMMOutput ∧
    M.RunsInTime encodeSBMM (fun I ↦ (I.totalEntries : ℝ))

/-! ### 4. Online Matrix-Vector Multiplication (`OMv`) -/

/-- An instance of Online Matrix-Vector Multiplication (`OMv`): an `n × n` Boolean matrix `M` and
`n` online query vectors `v^0, …, v^{n-1} ∈ {0, 1}^n`. -/
structure OMvInst where
  /-- Dimension `n`. -/
  n : ℕ
  /-- Fixed `n × n` Boolean matrix. -/
  M : Fin n → Fin n → Bool
  /-- Sequence of `n` online Boolean vectors of length `n`. -/
  vs : Fin n → Fin n → Bool

/-- Encoding of the preprocessing matrix `(n, M)` for `OMv`:
bank `0` (len `1`): `[n]`; bank `1` (len `n * n`): flattened `M`. -/
@[expose] def encodeOMvMatrix (n : ℕ) (M : Fin n → Fin n → Bool) : RAMInput where
  numBanks := 2
  len := fun b ↦ if b = 0 then 1 else n * n
  data := fun b idx ↦
    if b = 0 then n
    else if h : n ≠ 0 ∧ idx < n * n then
      have hn : 0 < n := Nat.pos_of_ne_zero h.1
      if M ⟨idx / n, Nat.div_lt_of_lt_mul h.2⟩ ⟨idx % n, Nat.mod_lt idx hn⟩ then 1 else 0
    else 0

theorem encodeOMvMatrix_eq (n : ℕ) (M : Fin n → Fin n → Bool) :
    encodeOMvMatrix n M =
      { numBanks := 2
        len := fun b ↦ if b = 0 then 1 else n * n
        data := fun b idx ↦
          if b = 0 then n
          else if h : n ≠ 0 ∧ idx < n * n then
            have hn : 0 < n := Nat.pos_of_ne_zero h.1
            if M ⟨idx / n, Nat.div_lt_of_lt_mul h.2⟩ ⟨idx % n, Nat.mod_lt idx hn⟩ then 1 else 0
          else 0 } := rfl

/-- Encoding of a single online query vector `v : Fin n → Bool` for `OMv`:
bank `0` (len `n`): `v[0..n-1]`. -/
@[expose] def encodeOMvVec (n : ℕ) (v : Fin n → Bool) : RAMInput where
  numBanks := 1
  len := fun _ ↦ n
  data := fun _ idx ↦ if h : idx < n then if v ⟨idx, h⟩ then 1 else 0 else 0

theorem encodeOMvVec_eq (n : ℕ) (v : Fin n → Bool) :
    encodeOMvVec n v =
      { numBanks := 1
        len := fun _ ↦ n
        data := fun _ idx ↦ if h : idx < n then if v ⟨idx, h⟩ then 1 else 0 else 0 } := rfl

namespace RAMOnlineOMv

/-- State, cumulative steps, and max word value after preprocessing and `k` online queries. -/
@[expose] def runPrefix (A : RAMOnlineOMv) (I : OMvInst) : ℕ → RAMState × ℕ × ℕ
  | 0 => A.prep.exec (encodeOMvMatrix I.n I.M) .init
  | k + 1 =>
    let (st, s, m) := A.runPrefix I k
    if h : k < I.n then
      let (st', s', m') := A.query.exec (encodeOMvVec I.n (I.vs ⟨k, h⟩)) st
      (st', s + s', max m m')
    else (st, s, m)

theorem runPrefix_zero (A : RAMOnlineOMv) (I : OMvInst) :
    A.runPrefix I 0 = A.prep.exec (encodeOMvMatrix I.n I.M) .init := rfl

theorem runPrefix_succ (A : RAMOnlineOMv) (I : OMvInst) (k : ℕ) :
    A.runPrefix I (k + 1) =
      let (st, s, m) := A.runPrefix I k
      if h : k < I.n then
        let (st', s', m') := A.query.exec (encodeOMvVec I.n (I.vs ⟨k, h⟩)) st
        (st', s + s', max m m')
      else (st, s, m) := rfl

/-- Total running time of `A` on `I` (preprocessing plus all `n` online queries, at least `1`). -/
@[expose] def totalTime (A : RAMOnlineOMv) (I : OMvInst) : ℕ :=
  1 + (A.runPrefix I I.n).2.1

theorem totalTime_eq (A : RAMOnlineOMv) (I : OMvInst) :
    totalTime A I = 1 + (A.runPrefix I I.n).2.1 := rfl

/-- `A` solves `OMv` iff after every query `t < n`, `outBank` holds the exact Boolean product
`M · v^t`, and all words remain logarithmically bounded throughout. -/
@[expose] def Solves (A : RAMOnlineOMv) : Prop :=
  ∀ I : OMvInst,
    (A.runPrefix I I.n).2.2 ≤
      ((encodeOMvMatrix I.n I.M).baseBound + A.totalTime I + 2) ^ A.wExp ∧
    ∀ t : Fin I.n, ∀ i : Fin I.n,
      ((A.runPrefix I (t.val + 1)).1.mem A.outBank i.val ≠ 0) ↔
        ∃ j : Fin I.n, I.M i j = true ∧ I.vs t j = true

end RAMOnlineOMv

/-- **OMv-Hypothesis**: For every `ε > 0`, no online Word-RAM algorithm solves `OMv` in total time
`O(n^{3 - ε})`. -/
@[expose] def OMvHypothesis : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ A : RAMOnlineOMv, A.Solves ∧
      ∃ C : ℝ, 0 < C ∧ ∀ I : OMvInst, (A.totalTime I : ℝ) ≤ C * max 1 ((I.n : ℝ) ^ (3 - ε))

/-- Straightforward `O(n³)` online Word-RAM algorithm for `OMv`. -/
@[expose] def omvNaiveRAM : RAMOnlineOMv where
  wExp := 2
  hwExp := by omega
  outBank := 2
  prep := RAMProg.seqList
    [ .readIn 0 0 (.lit 0)
    , .forRange 1 (.binOp .mul (.reg 0) (.reg 0))
        (RAMProg.seqList
          [ .readIn 2 1 (.reg 1)
          , .store (.lit 1) (.reg 1) (.reg 2)
          ])
    ]
  query := RAMProg.seqList
    [ .forRange 1 (.reg 0)
        (RAMProg.seqList
          [ .assign 3 (.lit 0)
          , .forRange 2 (.reg 0)
              (RAMProg.seqList
                [ .load 4 (.lit 1) (.binOp .add (.binOp .mul (.reg 1) (.reg 0)) (.reg 2))
                , .readIn 5 0 (.reg 2)
                , .ite (.binOp .mul (.reg 4) (.reg 5)) (.assign 3 (.lit 1)) .skip
                ])
          , .store (.lit 2) (.reg 1) (.reg 3)
          ])
    ]

/-- Straightforward `O(n³)` upper bound confirming `RAMOnlineOMv.Solves` is non-vacuous. -/
theorem omv_naive_upper_bound :
    omvNaiveRAM.Solves ∧
    ∃ C : ℝ, 0 < C ∧ ∀ I : OMvInst, (omvNaiveRAM.totalTime I : ℝ) ≤ C * max 1 ((I.n : ℝ) ^ 3) := by
  have hmat_read : ∀ (I : OMvInst) (idx : ℕ) (h : idx < I.n * I.n),
      (encodeOMvMatrix I.n I.M).read 1 idx =
        if I.M ⟨idx / I.n, Nat.div_lt_of_lt_mul h⟩
               ⟨idx % I.n, Nat.mod_lt idx (Nat.pos_of_ne_zero (by intro h0; simp [h0] at h))⟩
        then 1 else 0 := by
    intro I idx h
    have hn : I.n ≠ 0 := by intro h0; simp [h0] at h
    simp [encodeOMvMatrix, hn, h]
  have hmain : ∀ I : OMvInst,
      (omvNaiveRAM.runPrefix I I.n).2.2 ≤
        ((encodeOMvMatrix I.n I.M).baseBound + omvNaiveRAM.totalTime I + 2) ^ 2 ∧
      (∀ t : Fin I.n, ∀ i : Fin I.n,
        ((omvNaiveRAM.runPrefix I (t.val + 1)).1.mem 2 i.val ≠ 0) ↔
          ∃ j : Fin I.n, I.M i j = true ∧ I.vs t j = true) ∧
      omvNaiveRAM.totalTime I ≤ 30 * I.n ^ 3 + 15 := by
    intro I
    set n := I.n
    set inpM := encodeOMvMatrix n I.M
    set B := max (n * n + 2) (max n 2)
    have hB2 : 2 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    have hBn : n ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    have hBnn : n * n + 2 ≤ B := le_max_left _ _
    -- Preprocessing correctness
    let pBody : RAMProg := RAMProg.seqList [.readIn 2 1 (.reg 1), .store (.lit 1) (.reg 1) (.reg 2)]
    let InvP : ℕ → RAMState → Prop := fun k s ↦
      s.regs 0 = n ∧ ∀ idx < k, s.mem 1 idx = inpM.read 1 idx
    have hpre_loop := RAMProg.execFor_inv 1 (pBody.exec inpM) (n * n) InvP (fun _ ↦ 4) B
      (fun idx hidx s hs ↦ by
        rcases hs with ⟨hs0, hsm⟩
        have hread_le : inpM.read 1 idx ≤ 1 := by
          rw [hmat_read I idx hidx]; split_ifs <;> omega
        dsimp [pBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 2)]
        refine ⟨⟨by simp [hs0], fun a ha ↦ ?_⟩, by omega, by repeat first | apply max_le | omega⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | heq
        · simp [RAMState.setMem_eq, show a ≠ idx by omega, hsm a hlt]
        · subst heq; simp [RAMState.setMem_eq])
      (RAMState.init.setReg 0 n) ⟨by simp, fun _ h ↦ by omega⟩
    rcases hrP : RAMProg.execFor 1 (pBody.exec inpM) (n * n) 0 (RAMState.init.setReg 0 n) with
      ⟨stP, sP, mP⟩
    rw [hrP] at hpre_loop; dsimp only at hpre_loop
    rcases hpre_loop with ⟨⟨hP0, hPm⟩, hsP, hmP⟩
    have hmP' : mP ≤ B := hmP.trans (max_le (by omega) le_rfl)
    have hsP' : sP ≤ 5 * n * n := by
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsP
      have : n * n + n * n * 4 = 5 * n * n := by ring
      omega
    have hrunP : omvNaiveRAM.runPrefix I 0 =
        (stP, 3 + sP, max (max 0 n) (max (max (n * n) (max n n)) mP)) := by
      change (RAMProg.seq (.readIn 0 0 (.lit 0))
        (.forRange 1 (.binOp .mul (.reg 0) (.reg 0)) pBody)).exec inpM .init = _
      dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      have hr00 : inpM.read 0 0 = n := by simp [inpM, encodeOMvMatrix]
      simp only [hr00, RAMState.setReg_regs_self]
      rw [hrP]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · dsimp only; omega
      · simp only [max_assoc]
    -- Query correctness for one vector v
    let qInner : RAMProg := RAMProg.seqList
      [ .load 4 (.lit 1) (.binOp .add (.binOp .mul (.reg 1) (.reg 0)) (.reg 2))
      , .readIn 5 0 (.reg 2)
      , .ite (.binOp .mul (.reg 4) (.reg 5)) (.assign 3 (.lit 1)) .skip
      ]
    let qOuter : RAMProg := RAMProg.seqList
      [ .assign 3 (.lit 0)
      , .forRange 2 (.reg 0) qInner
      , .store (.lit 2) (.reg 1) (.reg 3)
      ]
    have hquery : ∀ (v : Fin n → Bool) (st : RAMState),
        st.regs 0 = n → (∀ idx < n * n, st.mem 1 idx = inpM.read 1 idx) →
        let r := omvNaiveRAM.query.exec (encodeOMvVec n v) st
        r.1.regs 0 = n ∧ (∀ idx < n * n, r.1.mem 1 idx = inpM.read 1 idx) ∧
        (∀ i : Fin n, (r.1.mem 2 i.val ≠ 0) ↔ ∃ j : Fin n, I.M i j = true ∧ v j = true) ∧
        r.2.1 ≤ n * (15 * n + 7) + 2 ∧ r.2.2 ≤ B := by
      intro v st hs0 hsm
      set inpV := encodeOMvVec n v
      have hreadV : ∀ j : Fin n, inpV.read 0 j.val = if v j then 1 else 0 := fun j ↦ by
        simp [inpV, encodeOMvVec, j.isLt]
      have hreadM : ∀ i j : Fin n, st.mem 1 (i.val * n + j.val) = if I.M i j then 1 else 0 := by
        intro i j
        have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
        have hlt : i.val * n + j.val < n * n := by
          calc i.val * n + j.val < i.val * n + n := by omega
            _ = (i.val + 1) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
        rw [hsm _ hlt, hmat_read I _ hlt]
        have hdiv : (i.val * n + j.val) / n = i.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
        have hmod : (i.val * n + j.val) % n = j.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        rw [show (⟨(i.val * n + j.val) / n, Nat.div_lt_of_lt_mul hlt⟩ : Fin n) = i from
            Fin.ext hdiv,
          show (⟨(i.val * n + j.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = j from Fin.ext hmod]
      let InvO : ℕ → RAMState → Prop := fun i s ↦
        s.regs 0 = n ∧ (∀ idx < n * n, s.mem 1 idx = inpM.read 1 idx) ∧
        (∀ i' : Fin n, i'.val < i →
          (s.mem 2 i'.val ≠ 0 ↔ ∃ j : Fin n, I.M i' j = true ∧ v j = true))
      have ho := RAMProg.execFor_inv 1 (qOuter.exec inpV) n InvO (fun _ ↦ 15 * n + 6) B
        (fun i hi s hso ↦ by
          rcases hso with ⟨hso0, hso1, hso2⟩
          let ifin : Fin n := ⟨i, hi⟩
          have hreadM' : ∀ j : Fin n, s.mem 1 (i * n + j.val) = if I.M ifin j then 1 else 0 := by
            intro j
            have hlt : i * n + j.val < n * n := by
              calc i * n + j.val < i * n + n := by omega
                _ = (i + 1) * n := by ring
                _ ≤ n * n := Nat.mul_le_mul_right n hi
            rw [hso1 _ hlt, ← hsm _ hlt]; exact hreadM ifin j
          set s1 := (s.setReg 1 i).setReg 3 0
          let InvI : ℕ → RAMState → Prop := fun j s' ↦
            s'.regs 0 = n ∧ s'.regs 1 = i ∧ s'.mem = s.mem ∧
            (s'.regs 3 ≠ 0 ↔ ∃ c : Fin n, c.val < j ∧ I.M ifin c = true ∧ v c = true) ∧
            s'.regs 3 ≤ 1
          have hi_res := RAMProg.execFor_inv 2 (qInner.exec inpV) n InvI (fun _ ↦ 14) B
            (fun j hj s' hs' ↦ by
              rcases hs' with ⟨ha0, ha1, ham, ha3, ha3b⟩
              let jf : Fin n := ⟨j, hj⟩
              have hij_lt : i * n + j < n * n := by
                calc i * n + j < i * n + n := by omega
                  _ = (i + 1) * n := by ring
                  _ ≤ n * n := Nat.mul_le_mul_right n hi
              have hi_n : i * n ≤ n * n := Nat.mul_le_mul_right n hi.le
              have hrm_j : s.mem 1 (i * n + j) = if I.M ifin jf then 1 else 0 := hreadM' jf
              have hrv_j : inpV.read 0 j = if v jf then 1 else 0 := hreadV jf
              dsimp [qInner, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
              simp only [RAMState.setReg_regs_self,
                RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 2),
                RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 2),
                RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 4),
                RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 5),
                ha0, ha1, ham, hrm_j, hrv_j]
              cases hMi : I.M ifin jf <;> cases hvj : v jf <;> simp only [Bool.false_eq_true,
                ↓reduceIte, Nat.mul_zero, Nat.mul_one, one_ne_zero,
                not_false_eq_true, not_true_eq_false]
              all_goals
                refine ⟨⟨by simp [ha0], by simp [ha1], by simp [ham], ?_, by simp [ha3b]⟩,
                  by omega, by repeat first | apply max_le | omega⟩
                constructor
                · intro h
                  first
                  | exact ⟨jf, by simp [jf], hMi, hvj⟩
                  | (have ⟨c, hc, h1, h2⟩ := ha3.mp h; exact ⟨c, by omega, h1, h2⟩)
                · rintro ⟨c, hc, h1, h2⟩
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | heq
                  · first
                    | exact one_ne_zero
                    | exact ha3.mpr ⟨c, hlt, h1, h2⟩
                  · have hcj : c = jf := Fin.ext heq
                    subst hcj; simp [hMi, hvj] at h1 h2 ⊢)
            s1 ⟨by simp [s1, hso0], by simp [s1], by simp [s1], by simp [s1], by simp [s1]⟩
          rcases hri : RAMProg.execFor 2 (qInner.exec inpV) n 0 s1 with ⟨s2, si, mi⟩
          rw [hri] at hi_res; dsimp only at hi_res
          rcases hi_res with ⟨⟨h20, h21, h2m, h23, h23b⟩, hsi, hmi⟩
          simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsi
          have hmi' : mi ≤ B := hmi.trans (max_le hBn le_rfl)
          dsimp [qOuter, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 3),
            RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 1), hso0]
          rw [show (s.setReg 1 i).setReg 3 0 = s1 from rfl, hri]
          dsimp only
          rw [h21]
          refine ⟨⟨by simp [h20], fun idx hidx ↦ by simp [RAMState.setMem_eq, h2m, hso1 idx hidx],
            fun i' hi' ↦ ?_⟩, by omega, by repeat first | apply max_le | exact hmi' | omega⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
          · simp only [RAMState.setMem_eq, show i'.val ≠ i by omega, and_false, ↓reduceIte, h2m]
            exact hso2 i' hlt
          · have hii : i' = ifin := Fin.ext heq
            subst hii
            simp only [RAMState.setMem_eq, true_and]
            simpa [ifin] using h23)
        st ⟨hs0, hsm, fun _ h ↦ by omega⟩
      have hq_exec : omvNaiveRAM.query.exec inpV st =
          (RAMProg.forRange 1 (.reg 0) qOuter).exec inpV st := rfl
      rw [hq_exec]
      dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [hs0]
      rcases hro : RAMProg.execFor 1 (qOuter.exec inpV) n 0 st with ⟨stF, sF, mF⟩
      rw [hro] at ho; dsimp only at ho
      rcases ho with ⟨⟨hF0, hF1, hF2⟩, hsF, hmF⟩
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsF
      exact ⟨hF0, hF1, fun i ↦ hF2 i i.isLt, by nlinarith,
        max_le hBn (hmF.trans (max_le hBn le_rfl))⟩
    -- Induct on prefix k ≤ n
    have hpref : ∀ k ≤ n,
        let r := omvNaiveRAM.runPrefix I k
        r.1.regs 0 = n ∧ (∀ idx < n * n, r.1.mem 1 idx = inpM.read 1 idx) ∧
        (∀ t : Fin n, t.val < k → ∀ i : Fin n,
          ((omvNaiveRAM.runPrefix I (t.val + 1)).1.mem 2 i.val ≠ 0) ↔
            ∃ j : Fin n, I.M i j = true ∧ I.vs t j = true) ∧
        r.2.1 ≤ (3 + 5 * n * n) + k * (n * (15 * n + 7) + 2) ∧ r.2.2 ≤ B := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [hrunP]; dsimp only
        refine ⟨hP0, hPm, fun _ h ↦ by omega, by omega, ?_⟩
        repeat first | apply max_le | exact hmP' | omega
      | succ k ih =>
        intro hkn
        rcases ih (by omega) with ⟨h0, h1, h2, hs, hm⟩
        have hlt_n : k < I.n := hkn
        have hq := hquery (I.vs ⟨k, hlt_n⟩) (omvNaiveRAM.runPrefix I k).1 h0 h1
        have hstep : omvNaiveRAM.runPrefix I (k + 1) =
            let prev := omvNaiveRAM.runPrefix I k
            let q := omvNaiveRAM.query.exec (encodeOMvVec I.n (I.vs ⟨k, hlt_n⟩)) prev.1
            (q.1, prev.2.1 + q.2.1, max prev.2.2 q.2.2) := by
          simp only [RAMOnlineOMv.runPrefix, hlt_n, ↓reduceDIte]
        rw [hstep]; dsimp only
        refine ⟨hq.1, hq.2.1, fun t ht i ↦ ?_, by have := hq.2.2.2.1; nlinarith,
          max_le hm hq.2.2.2.2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
        · exact h2 t hlt i
        · have htk : t = ⟨k, hlt_n⟩ := Fin.ext heq
          subst htk
          rw [hstep]; dsimp only
          exact hq.2.2.1 i
    have hfull := hpref n le_rfl
    have htime_le : omvNaiveRAM.totalTime I ≤ 30 * n ^ 3 + 15 := by
      rw [RAMOnlineOMv.totalTime]
      have h1 : (omvNaiveRAM.runPrefix I I.n).2.1 ≤
          (3 + 5 * n * n) + n * (n * (15 * n + 7) + 2) := hfull.2.2.2.1
      rcases eq_or_ne n 0 with hn0 | hnp
      · simp [hn0] at h1 ⊢; omega
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hnp
        have hsq : n ^ 2 ≤ n ^ 3 := by nlinarith
        have hlin : n ≤ n ^ 3 := by nlinarith
        have : 5 * n * n + n * (n * (15 * n + 7) + 2) ≤ 30 * n ^ 3 := by nlinarith
        omega
    refine ⟨?_, fun t i ↦ hfull.2.2.1 t t.isLt i, htime_le⟩
    set Z := inpM.baseBound + omvNaiveRAM.totalTime I + 2
    have hnn_b : n * n ≤ inpM.baseBound := by
      have hlen1 : inpM.bankLen 1 = n * n := by simp [inpM, encodeOMvMatrix]
      rw [← hlen1]; exact inpM.bankLen_le_baseBound 1
    have hn_b : n ≤ inpM.baseBound := by
      have hr0 : inpM.read 0 0 = n := by simp [inpM, encodeOMvMatrix]
      rw [← hr0]; exact inpM.read_le_baseBound 0 0
    have hB_le : B ≤ Z ^ 2 := by
      have : B ≤ Z := by repeat first | apply max_le | omega
      nlinarith
    exact hfull.2.2.2.2.trans hB_le
  refine ⟨fun I ↦ ⟨(hmain I).1, (hmain I).2.1⟩, 45, by positivity, fun I ↦ ?_⟩
  have ht : (omvNaiveRAM.totalTime I : ℝ) ≤ 30 * (I.n : ℝ) ^ 3 + 15 := by
    exact_mod_cast (hmain I).2.2
  have h1 : (1 : ℝ) ≤ max 1 ((I.n : ℝ) ^ 3) := le_max_left _ _
  have h2 : (I.n : ℝ) ^ 3 ≤ max 1 ((I.n : ℝ) ^ 3) := le_max_right _ _
  linarith

/-! ### 5. Triangle Detection (`Triangle`) & `BMM → Triangle` Reduction -/

/-- An instance of undirected simple Triangle Detection on `n` vertices. -/
structure TriangleInst where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Adjacency matrix of the undirected simple graph. -/
  adj : Fin n → Fin n → Bool
  /-- Symmetry of `adj`. -/
  symm : ∀ i j, adj i j = adj j i
  /-- Irreflexivity of `adj`. -/
  irrefl : ∀ i, adj i i = false

/-- `G` contains a triangle `(i, j, k)`. -/
@[expose] def TriangleInst.HasTriangle (G : TriangleInst) : Prop :=
  ∃ i j k : Fin G.n, G.adj i j = true ∧ G.adj j k = true ∧ G.adj i k = true

/-- Word-RAM encoding of a `TriangleInst`:
bank `0` (len `1`): `[n]`; bank `1` (len `n * n`): flattened adjacency matrix. -/
@[expose] def encodeTriangle (G : TriangleInst) : RAMInput where
  numBanks := 2
  len := fun b ↦ if b = 0 then 1 else G.n * G.n
  data := fun b idx ↦
    if b = 0 then G.n
    else if h : G.n ≠ 0 ∧ idx < G.n * G.n then
      have hn : 0 < G.n := Nat.pos_of_ne_zero h.1
      if G.adj ⟨idx / G.n, Nat.div_lt_of_lt_mul h.2⟩ ⟨idx % G.n, Nat.mod_lt idx hn⟩ then 1 else 0
    else 0

theorem encodeTriangle_eq (G : TriangleInst) :
    encodeTriangle G =
      { numBanks := 2
        len := fun b ↦ if b = 0 then 1 else G.n * G.n
        data := fun b idx ↦
          if b = 0 then G.n
          else if h : G.n ≠ 0 ∧ idx < G.n * G.n then
            have hn : 0 < G.n := Nat.pos_of_ne_zero h.1
            if G.adj ⟨idx / G.n, Nat.div_lt_of_lt_mul h.2⟩
                ⟨idx % G.n, Nat.mod_lt idx hn⟩ then 1 else 0
          else 0 } := rfl

theorem encodeTriangle_read_0 (G : TriangleInst) : (encodeTriangle G).read 0 0 = G.n := by
  simp [encodeTriangle]

theorem encodeTriangle_read_adj (G : TriangleInst) (i j : Fin G.n) :
    (encodeTriangle G).read 1 (i.val * G.n + j.val) = if G.adj i j then 1 else 0 := by
  have hn : 0 < G.n := Nat.zero_lt_of_lt j.isLt
  have hlt : i.val * G.n + j.val < G.n * G.n := by
    calc i.val * G.n + j.val < i.val * G.n + G.n := by omega
      _ = (i.val + 1) * G.n := by ring
      _ ≤ G.n * G.n := Nat.mul_le_mul_right G.n i.isLt
  have hdiv : (i.val * G.n + j.val) / G.n = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hmod : (i.val * G.n + j.val) % G.n = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  simp only [RAMInput.read_eq, encodeTriangle, show (1 : ℕ) < 2 by omega,
    show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, hlt, and_true]
  rw [dite_eq_left_of_eq_true (eq_true (Nat.ne_of_gt hn))]
  have hi : (⟨(i.val * G.n + j.val) / G.n, Nat.div_lt_of_lt_mul hlt⟩ : Fin G.n) = i :=
    Fin.ext hdiv
  have hj : (⟨(i.val * G.n + j.val) % G.n, Nat.mod_lt _ hn⟩ : Fin G.n) = j := Fin.ext hmod
  rw [hi, hj]

/-- **Triangle Hypothesis** parameterized over a class `𝒞 : Set WordRAM`. -/
@[expose] def TriangleHypothesis (𝒞 : Set WordRAM) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ M ∈ 𝒞, M.Decides encodeTriangle TriangleInst.HasTriangle ∧
      M.RunsInTime encodeTriangle (fun G ↦ (G.n : ℝ) ^ (3 - ε))

end

end Papers.arxiv_2101_01945

