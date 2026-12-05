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

public import Papers.arxiv_2101_01945.SuperlinearPreprocPacedBFS

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 7.1 Support: Paced-BFS Enumeration Stages B–D & Complete Trace Specification
Completes the verification of `pacedBFSNext` (`pacedStageB_spec`, `pacedStageC_spec`,
`pacedStageD_spec`, `pacedBFSNext_spec`, and `pacedBFSNext_runTrace`), proving exact output
equivalence with `allPairsFrom 0` and worst-case `O(max 1 N)` delay.
-/
namespace Papers.arxiv_2101_01945
public section
private theorem pacedStageBBody_exec_eq (G : CSRGraph) (N Q K ℓ : ℕ) (sorted : Bool)
    (inp : RAMInput) (st0 z : RAMState)
    (hz : PacedEnumInv G N Q K ℓ sorted st0 z) :
    let u := z.regs 9
    let c := st0.mem 19 (u * Q)
    let zStart := st0.mem 26 c
    let zEnd := st0.mem 26 (c + 1)
    let zLen := zEnd - zStart
    let zPre := (((((z.setReg 30 (u * Q)).setReg 31 c).setReg 11 zStart).setReg
      32 zEnd).setReg 12 zLen)
    pacedStageBBody.exec inp z =
      if zLen = 0 then
        (zPre.setReg 9 (u + 1), 12,
         max (max (u * Q) (max u Q)) (max (max (max 19 (u * Q)) c)
           (max (max (max 26 c) zStart) (max (max (max 26 (max (c + 1) (max c 1))) zEnd)
             (max (max zLen (max zEnd zStart))
               (max (max (if zLen = 0 then 1 else 0) (max zLen 0))
                 (max (u + 1) (max u 1))))))))
      else if zLen < K then
        ((zPre.setReg 13 0).setReg 10 1, 14,
         max (max (u * Q) (max u Q)) (max (max (max 19 (u * Q)) c)
           (max (max (max 26 c) zStart) (max (max (max 26 (max (c + 1) (max c 1))) zEnd)
             (max (max zLen (max zEnd zStart))
               (max (max (if zLen = 0 then 1 else 0) (max zLen 0))
                 (max 0 (max (max (if zLen < K then 1 else 0) (max zLen K)) 1))))))))
      else
        ((((((((((zPre.setReg 13 0).setMem 28 (u * Q) (u + 1)).setMem 29 0 (u * Q)).setReg
          14 0).setReg 15 1).setReg 16 G.numVerts).setReg 17 0).setReg 18 0).setReg
          10 2), 22,
         max (max (u * Q) (max u Q)) (max (max (max 19 (u * Q)) c)
           (max (max (max 26 c) zStart) (max (max (max 26 (max (c + 1) (max c 1))) zEnd)
             (max (max zLen (max zEnd zStart))
               (max (max (if zLen = 0 then 1 else 0) (max zLen 0))
                 (max 0 (max (max (if zLen < K then 1 else 0) (max zLen K))
                   (max (max 28 (max (u * Q) (max (u + 1) (max u 1))))
                     (max (max 29 (max 0 (u * Q)))
                       (max 0 (max 1 (max G.numVerts (max 0 (max 0 2))))))))))))))) := by
  dsimp only
  set u := z.regs 9
  set c := st0.mem 19 (u * Q)
  set zStart := st0.mem 26 c
  set zEnd := st0.mem 26 (c + 1)
  set zLen := zEnd - zStart
  have hm19 : z.mem 19 (z.regs 9 * Q) = c :=
    hz.hRO 19 (by decide) (by decide) (by decide) (by decide) _
  have hm26c : z.mem 26 c = zStart :=
    hz.hRO 26 (by decide) (by decide) (by decide) (by decide) _
  have hm26c1 : z.mem 26 (c + 1) = zEnd :=
    hz.hRO 26 (by decide) (by decide) (by decide) (by decide) _
  simp only [pacedStageBBody_eq, RAMProg.seqList_singleton,
    RAMProg.seqList_cons_cons, RAMProg.exec_assign,
    RAMProg.exec_load, RAMProg.exec_store, RAMProg.exec_seq, RAMProg.exec_ite,
    RAMExpr.eval_lit, RAMExpr.eval_reg,
    RAMExpr.eval_binOp, RAMExpr.ops_lit, RAMExpr.ops_reg,
    RAMExpr.ops_binOp, RAMExpr.maxVal_lit, RAMExpr.maxVal_reg,
    RAMExpr.maxVal_binOp, RAMBinOp.eval_def, RAMState.setReg_regs_self,
    RAMState.setReg_mem, RAMState.setMem_regs,
    RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 11),
    RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 32),
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 12),
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 32),
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 11),
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 31),
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 30),
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 13),
    RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 13),
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 13),
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 12),
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 32),
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 11),
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 31),
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 30),
    RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 13),
    RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 12),
    RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 32),
    RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 11),
    RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 31),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 15),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 14),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 13),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 12),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 32),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 11),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 31),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 30), hz.hr3, hz.hr4, hz.hr6, hm19, hm26c,
    hm26c1]
  by_cases hz0 : zEnd - zStart = 0
  · simp only [hz0, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide, u, zLen]
  · by_cases hzk : zEnd - zStart < K
    · simp only [hz0, hzk, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide,
        show ((1 : ℕ) ≠ 0) = True by decide, u, zLen]
    · simp only [hz0, hzk, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide, u, zLen]
private lemma pacedData_zEnd_le {G : CSRGraph} {N Q K ℓ : ℕ} {sorted : Bool} {st0 : RAMState}
    (hD : ValidPacedData G N Q K ℓ sorted st0) {c : ℕ} (hc : c < ℓ) :
    st0.mem 26 (c + 1) ≤ G.numVerts * K := by
  have hmono : ∀ d, c + 1 + d ≤ ℓ → st0.mem 26 (c + 1) ≤ st0.mem 26 (c + 1 + d) := by
    intro d; induction d with
    | zero => intro _; exact le_rfl
    | succ d ihd => intro hd; exact (ihd (by omega)).trans (hD.hzOffMono (c + 1 + d) (by omega)).1
  have h1 := hmono (ℓ - (c + 1)) (by omega)
  rw [show c + 1 + (ℓ - (c + 1)) = ℓ by omega] at h1
  exact h1.trans (hD.hzOffL.trans (Nat.mul_le_mul_right K hD.hℓ))
private theorem pacedStageBBody_spec (G : CSRGraph) (N Q K ℓ : ℕ) (sorted : Bool)
    (inp : RAMInput) (st0 z : RAMState)
    (hz : PacedEnumInv G N Q K ℓ sorted st0 z)
    (hz20 : z.regs 20 = 0) (hz10 : z.regs 10 = 0) (hlt : z.regs 9 < N)
    (z1 : RAMState) (sb mb : ℕ) (hres : pacedStageBBody.exec inp z = (z1, sb, mb)) :
    PacedEnumInv G N Q K ℓ sorted st0 z1 ∧
    z1.regs 20 = 0 ∧
    remPairs G N Q st0 z1 = remPairs G N Q st0 z ∧
    ((z1.regs 10 = 0 ∧ z1.regs 9 = z.regs 9 + 1) ∨ z1.regs 10 = 1 ∨ z1.regs 10 = 2) ∧
    sb ≤ 22 ∧
    mb ≤ max (G.numVerts * K + 1)
      (max (G.numVerts + 1) (max (N + 1) (max Q (max K 35)))) := by
  have hD := hz.hData
  have hQ := hD.hQ
  have hK := hD.hK
  have hV := hD.hV
  have hℓ := hD.hℓ
  have hbody := pacedStageBBody_exec_eq G N Q K ℓ sorted inp st0 z hz
  dsimp only at hbody
  rw [hbody] at hres
  set u := z.regs 9
  have huQ : u * Q < G.numVerts := by
    rw [hV]; calc u * Q < (u + 1) * Q := by nlinarith
      _ ≤ N * Q := Nat.mul_le_mul_right Q hlt
  set c := st0.mem 19 (u * Q)
  have hc : c < ℓ := hD.hcomp_lt _ huQ
  set zStart := st0.mem 26 c
  set zEnd := st0.mem 26 (c + 1)
  set zLen := zEnd - zStart
  have hzEnd_le : zEnd ≤ G.numVerts * K := pacedData_zEnd_le hD hc
  have hzStart_le : zStart ≤ zEnd := (hD.hzOffMono c hc).1
  have hzLen_le : zLen ≤ K := (hD.hzOffMono c hc).2
  set zPre := (((((z.setReg 30 (u * Q)).setReg 31 c).setReg 11 zStart).setReg
    32 zEnd).setReg 12 zLen)
  have hall_step : allPairsFrom G N Q st0 u =
      rowEmitPairs G N Q st0 u ++ allPairsFrom G N Q st0 (u + 1) := by
    have hrg : List.range' u (N - u) = u :: List.range' (u + 1) (N - (u + 1)) := by
      have : N - u = (N - (u + 1)) + 1 := by omega
      rw [this, List.range'_succ]
    dsimp only [allPairsFrom_eq]; rw [hrg, List.flatMap_cons]
  by_cases hz0 : zLen = 0
  · simp only [hz0, ↓reduceIte] at hres; cases hres
    set z1 := zPre.setReg 9 (u + 1)
    have hInv1 : PacedEnumInv G N Q K ℓ sorted st0 z1 :=
      { hData := hD, hr0 := by simp [z1, zPre, hz.hr0], hr3 := by simp [z1, zPre, hz.hr3],
        hr4 := by simp [z1, zPre, hz.hr4], hr5 := by simp [z1, zPre, hz.hr5],
        hr6 := by simp [z1, zPre, hz.hr6], hr7 := by simp [z1, zPre, hz.hr7],
        hr8 := by simp [z1, zPre, hz.hr8],
        hRO := fun b h28 h29 h30 h31 a ↦ hz.hRO b h28 h29 h30 h31 a,
        hCurU := by simp [z1]; omega,
        hMode := by simp [z1, zPre, hz10],
        hStampsLe := fun v hv ↦ by
          simp only [z1, zPre, RAMState.setReg_mem, RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 9),
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 12),
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 32),
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 11),
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 31),
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 30),
            hz10, ↓reduceIte, add_zero]
          have := hz.hStampsLe v hv; simp only [hz10, ↓reduceIte, add_zero] at this; omega,
        hTLe := fun y hy ↦ by
          simp only [z1, zPre, RAMState.setReg_mem, RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 9),
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 12),
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 32),
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 11),
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 31),
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 30),
            hz10, ↓reduceIte, add_zero]
          have := hz.hTLe y hy; simp only [hz10, ↓reduceIte, add_zero] at this; omega,
        hInZLe := fun y hy ↦ by
          simp only [z1, zPre, RAMState.setReg_mem, RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 9),
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 12),
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 32),
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 11),
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 31),
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 30),
            hz10, ↓reduceIte, add_zero]
          have := hz.hInZLe y hy; simp only [hz10, ↓reduceIte, add_zero] at this; omega,
        hMode1 := fun h1 ↦ by simp [z1, zPre, hz10] at h1,
        hMode2 := fun h2 ↦ by simp [z1, zPre, hz10] at h2,
        hMode3 := fun h3 ↦ by simp [z1, zPre, hz10] at h3 }
    have hrow_nil : rowEmitPairs G N Q st0 u = [] :=
      (rowEmitPairs_eq_nil_iff hD hlt).mpr (by simp [rowZList_eq, zSlice_eq, zLen, c, zEnd,
        zStart, hz0])
    have hrem_z1 : remPairs G N Q st0 z1 = remPairs G N Q st0 z := by
      simp only [remPairs_eq, z1, zPre, hz10, ↓reduceIte, RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 9),
        RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 12),
        RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 32),
        RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 11),
        RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 31),
        RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 30)]
      rw [hall_step, hrow_nil, List.nil_append]
    exact ⟨hInv1, by simp [z1, zPre, hz20], hrem_z1,
      Or.inl ⟨by simp [z1, zPre, hz10], by simp [z1, u]⟩, by omega,
      by repeat' first | apply max_le | omega⟩
  · simp only [hz0, ↓reduceIte] at hres
    by_cases hzk : zLen < K
    · simp only [hzk, ↓reduceIte] at hres; cases hres
      set z1 := (zPre.setReg 13 0).setReg 10 1
      have hInv1 : PacedEnumInv G N Q K ℓ sorted st0 z1 :=
        { hData := hD, hr0 := by simp [z1, zPre, hz.hr0], hr3 := by simp [z1, zPre, hz.hr3],
          hr4 := by simp [z1, zPre, hz.hr4], hr5 := by simp [z1, zPre, hz.hr5],
          hr6 := by simp [z1, zPre, hz.hr6], hr7 := by simp [z1, zPre, hz.hr7],
          hr8 := by simp [z1, zPre, hz.hr8],
          hRO := fun b h28 h29 h30 h31 a ↦ hz.hRO b h28 h29 h30 h31 a,
          hCurU := by simp [z1, zPre]; omega,
          hMode := by simp [z1],
          hStampsLe := fun v hv ↦ by
            simp only [z1, zPre, RAMState.setReg_mem, RAMState.setReg_regs_self,
              show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 10),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 13),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 12),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 32),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 11),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 31),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 30)]
            have := hz.hStampsLe v hv; simp only [hz10, ↓reduceIte, add_zero] at this; omega,
          hTLe := fun y hy ↦ by
            simp only [z1, zPre, RAMState.setReg_mem, RAMState.setReg_regs_self,
              show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 10),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 13),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 12),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 32),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 11),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 31),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 30)]
            have := hz.hTLe y hy; simp only [hz10, ↓reduceIte, add_zero] at this; omega,
          hInZLe := fun y hy ↦ by
            simp only [z1, zPre, RAMState.setReg_mem, RAMState.setReg_regs_self,
              show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 10),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 13),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 12),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 32),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 11),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 31),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 30)]
            have := hz.hInZLe y hy; simp only [hz10, ↓reduceIte, add_zero] at this; omega,
          hMode1 := fun _ ↦ ⟨by simpa [z1, zPre] using hlt, by simp [z1, zPre, zStart, c, u],
            by simp [z1, zPre, zLen, zEnd, zStart, c, u],
            by simp [z1, zPre, hzk], by simp [z1, zPre]; omega⟩,
          hMode2 := fun h2 ↦ by simp [z1] at h2,
          hMode3 := fun h3 ↦ by simp [z1] at h3 }
      have hrem1 : remPairs G N Q st0 z1 = remPairs G N Q st0 z := by
        have ht : rowTailFrom G N Q st0 u 0 = [] :=
          rowTailFrom_eq_nil_of_lt_K hD hlt (by simpa [rowZList_eq, zSlice_eq] using hzk) 0
        simp only [remPairs_eq, z1, zPre, hz10, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
          RAMState.setReg_regs_self, RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 10),
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 13),
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 12),
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 32),
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 11),
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 31),
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 30),
          RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 10), List.drop_zero]
        rw [hall_step, rowEmitPairs_eq, ht, List.append_nil]
      exact ⟨hInv1, by simp [z1, zPre, hz20], hrem1, Or.inr (Or.inl (by simp [z1])),
        by omega, by repeat' first | apply max_le | omega⟩
    · have hzLenK : zLen = K := by omega
      simp only [hzk, ↓reduceIte] at hres; cases hres
      set z1 := (((((((((zPre.setReg 13 0).setMem 28 (u * Q) (u + 1)).setMem
        29 0 (u * Q)).setReg 14 0).setReg 15 1).setReg 16 G.numVerts).setReg
        17 0).setReg 18 0).setReg 10 2)
      have hBFS1 : BFSStateInv G N Q u z1 :=
        { hQ := hQ, hV := hV, hcurU := hlt,
          hr3 := by simp [z1, zPre, hz.hr3],
          hr4 := by simp [z1, zPre, hz.hr4],
          hr9 := by simp [z1, zPre, u],
          hGoff := fun i hi ↦ by
            simp only [z1, zPre, RAMState.setReg_mem, RAMState.setMem_eq,
              show (1 : ℕ) ≠ 29 by decide, show (1 : ℕ) ≠ 28 by decide, false_and, ↓reduceIte]
            exact (hz.hRO 1 (by decide) (by decide) (by decide) (by decide) i).trans
              (hD.hGoff i hi),
          hGdst := fun p hp ↦ by
            simp only [z1, zPre, RAMState.setReg_mem, RAMState.setMem_eq,
              show (2 : ℕ) ≠ 29 by decide, show (2 : ℕ) ≠ 28 by decide, false_and, ↓reduceIte]
            exact (hz.hRO 2 (by decide) (by decide) (by decide) (by decide) p).trans
              (hD.hGdst p hp),
          hHeadLe := by simp [z1],
          hTailPos := by simp [z1],
          hTailLe := by simp [z1]; omega,
          hq0 := by simp [z1, RAMState.setMem_eq],
          hqLt := fun i hi ↦ by
            simp only [z1, RAMState.setReg_regs_self,
              RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 10),
              RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 18),
              RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 17),
              RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 16)] at hi
            have hi0 : i = 0 := by omega
            subst hi0; simp [z1, RAMState.setMem_eq, huQ],
          hqInj := fun i j hi hj _ ↦ by
            simp only [z1, RAMState.setReg_regs_self,
              RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 10),
              RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 18),
              RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 17),
              RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 16)] at hi hj
            omega,
          hVisIff := fun v hv ↦ by
            simp only [z1, zPre, RAMState.setReg_mem, RAMState.setMem_eq,
              show (28 : ℕ) ≠ 29 by decide, false_and, true_and, ↓reduceIte,
              RAMState.setReg_regs_self, RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 10),
              RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 18),
              RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 17),
              RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 16)]
            by_cases hvu : v = u * Q
            · subst hvu; simp only [↓reduceIte, true_iff]
              exact ⟨0, by decide, by simp⟩
            · have hle := hz.hStampsLe v hv
              simp only [hz10, ↓reduceIte, add_zero] at hle
              simp only [hvu, ↓reduceIte, show z.mem 28 v ≠ u + 1 by omega, false_iff]
              rintro ⟨i, hi, heq⟩
              have hi0 : i = 0 := by omega
              subst hi0; simp [Ne.symm hvu] at heq,
          hVisLe := fun v hv ↦ by
            simp only [z1, zPre, RAMState.setReg_mem, RAMState.setMem_eq,
              show (28 : ℕ) ≠ 29 by decide, false_and, true_and, ↓reduceIte]
            split_ifs
            · exact le_rfl
            · have := hz.hStampsLe v hv; simp only [hz10, ↓reduceIte, add_zero] at this; omega,
          hReach := fun i hi ↦ by
            simp only [z1, RAMState.setReg_regs_self,
              RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 10),
              RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 18),
              RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 17),
              RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 16)] at hi
            have hi0 : i = 0 := by omega
            subst hi0; simp [z1, RAMState.setMem_eq, G.reaches_refl_of_lt huQ],
          hTIff := fun y hy ↦ by
            simp only [z1, zPre, RAMState.setReg_mem, RAMState.setMem_eq,
              show (30 : ℕ) ≠ 29 by decide, show (30 : ℕ) ≠ 28 by decide,
              show (28 : ℕ) ≠ 29 by decide, false_and, true_and, ↓reduceIte]
            have hne_mod : y * Q + 1 ≠ u * Q := by
              intro heq
              have hm := congrArg (· % Q) heq
              rw [Nat.mul_comm y Q, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
                Nat.mul_mod_left] at hm
              omega
            have hTle := hz.hTLe y hy
            have hyQ1 : y * Q + 1 < G.numVerts := by
              rw [hV]; calc y * Q + 1 < y * Q + Q := by omega
                _ = (y + 1) * Q := by ring
                _ ≤ N * Q := Nat.mul_le_mul_right Q hy
            have hVle := hz.hStampsLe (y * Q + 1) hyQ1
            simp only [hz10, ↓reduceIte, add_zero] at hTle hVle
            simp [hne_mod, show z.mem 30 y ≠ u + 1 by omega,
              show z.mem 28 (y * Q + 1) ≠ u + 1 by omega],
          hTLe := fun y hy ↦ by
            simp only [z1, zPre, RAMState.setReg_mem, RAMState.setMem_eq,
              show (30 : ℕ) ≠ 29 by decide, show (30 : ℕ) ≠ 28 by decide, false_and, ↓reduceIte]
            have := hz.hTLe y hy; simp only [hz10, ↓reduceIte, add_zero] at this; omega,
          hCurActive := Or.inl (by simp [z1]),
          hDoneEdges := fun i hi ↦ by simp [z1] at hi }
      have hInv1 : PacedEnumInv G N Q K ℓ sorted st0 z1 :=
        { hData := hD, hr0 := by simp [z1, zPre, hz.hr0], hr3 := by simp [z1, zPre, hz.hr3],
          hr4 := by simp [z1, zPre, hz.hr4], hr5 := by simp [z1, zPre, hz.hr5],
          hr6 := by simp [z1, zPre, hz.hr6], hr7 := by simp [z1, zPre, hz.hr7],
          hr8 := by simp [z1, zPre, hz.hr8],
          hRO := fun b h28 h29 h30 h31 a ↦ by
            simp only [z1, zPre, RAMState.setReg_mem, RAMState.setMem_eq, h28, h29,
              false_and, ↓reduceIte]
            exact hz.hRO b h28 h29 h30 h31 a,
          hCurU := by simp [z1, zPre]; omega,
          hMode := by simp [z1],
          hStampsLe := fun v hv ↦ by
            have := hBFS1.hVisLe v hv
            simpa [z1, zPre, show (2 : ℕ) ≠ 0 by decide] using this,
          hTLe := fun y hy ↦ by
            have := hBFS1.hTLe y hy
            simpa [z1, zPre, show (2 : ℕ) ≠ 0 by decide] using this,
          hInZLe := fun y hy ↦ by
            simp only [z1, zPre, RAMState.setReg_mem, RAMState.setMem_eq,
              show (31 : ℕ) ≠ 29 by decide, show (31 : ℕ) ≠ 28 by decide, false_and, ↓reduceIte,
              RAMState.setReg_regs_self, show (2 : ℕ) ≠ 0 by decide,
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 10),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 18),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 17),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 16),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 15),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 14),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 13),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 12),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 32),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 11),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 31),
              RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 30)]
            have := hz.hInZLe y hy; simp only [hz10, ↓reduceIte, add_zero] at this; omega,
          hMode1 := fun h1 ↦ by simp [z1] at h1,
          hMode2 := fun _ ↦ ⟨by simpa [z1, zPre] using hlt, by simp [z1, zPre, zStart, c, u],
            by simp [z1, zPre, hzLenK], by simpa [z1, zPre, zStart, c, u] using hzLenK,
            by simp [z1, zPre]; omega,
            by simpa [z1, zPre] using hBFS1, Or.inr (by simp [z1]),
            fun y hy ↦ by
              have hle := hz.hInZLe y hy
              simp only [hz10, ↓reduceIte, add_zero] at hle
              simp [z1, zPre, RAMState.setMem_eq]; omega⟩,
          hMode3 := fun h3 ↦ by simp [z1] at h3 }
      have hrem1 : remPairs G N Q st0 z1 = remPairs G N Q st0 z := by
        simp only [remPairs_eq, z1, zPre, hz10, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide,
          show (2 : ℕ) ≠ 1 by decide, RAMState.setReg_regs_self, RAMState.setMem_regs,
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 10),
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 18),
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 17),
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 16),
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 15),
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 14),
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 13),
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 12),
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 32),
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 11),
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 31),
          RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 30),
          RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 10),
          RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 18),
          RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 17),
          RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 16),
          RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 15),
          RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 14), List.drop_zero]
        rw [hall_step, rowEmitPairs_eq]
      exact ⟨hInv1, by simp [z1, zPre, hz20], hrem1, Or.inr (Or.inr (by simp [z1])),
        by omega, by repeat' first | apply max_le | omega⟩
private theorem pacedStageB_spec (G : CSRGraph) (N Q K ℓ : ℕ) (sorted : Bool)
    (inp : RAMInput) (st0 st : RAMState)
    (h : PacedEnumInv G N Q K ℓ sorted st0 st) (hr20_01 : st.regs 20 = 0 ∨ st.regs 20 = 1)
    (st' : RAMState) (s m : ℕ) (hres : pacedStageBProg.exec inp st = (st', s, m)) :
    PacedEnumInv G N Q K ℓ sorted st0 st' ∧
    st'.regs 20 = st.regs 20 ∧
    (¬ (st.regs 20 = 0 ∧ st.regs 10 = 0) → st' = st) ∧
    (st.regs 20 = 0 → st.regs 10 = 0 →
      remPairs G N Q st0 st' = remPairs G N Q st0 st ∧
      ((st'.regs 10 = 0 ∧ st'.regs 9 = N) ∨ st'.regs 10 = 1 ∨ st'.regs 10 = 2)) ∧
    s ≤ 30 * N + 20 ∧
    m ≤ max (G.numVerts * K + 1) (max (G.numVerts + 1) (max (N + 1) (max Q (max K 35)))) := by
  have hD := h.hData
  have hQ := hD.hQ
  have hK := hD.hK
  have hV := hD.hV
  have hℓ := hD.hℓ
  simp only [pacedStageBProg_eq, RAMProg.exec_skip,
    RAMProg.exec_ite,
    RAMProg.exec_whileFuel, RAMExpr.eval_lit, RAMExpr.eval_reg,
    RAMExpr.eval_binOp, RAMExpr.ops_lit, RAMExpr.ops_reg,
    RAMExpr.ops_binOp, RAMExpr.maxVal_lit, RAMExpr.maxVal_reg,
    RAMExpr.maxVal_binOp, RAMBinOp.eval_def] at hres
  by_cases hcond : st.regs 20 = 0 ∧ st.regs 10 = 0
  · obtain ⟨hr20, hr10⟩ := hcond
    simp only [hr20, hr10, and_self, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide, h.hr0] at hres
    have hwhile : ∀ (fuel : ℕ) (z : RAMState),
        PacedEnumInv G N Q K ℓ sorted st0 z →
        z.regs 20 = 0 → z.regs 10 = 0 → N - z.regs 9 ≤ fuel →
        ∀ z' sw mw,
          RAMProg.execWhile
            (.binOp .and (.binOp .eq (.reg 10) (.lit 0)) (.binOp .lt (.reg 9) (.reg 0)))
            inp (pacedStageBBody.exec inp) fuel z = (z', sw, mw) →
          PacedEnumInv G N Q K ℓ sorted st0 z' ∧
          z'.regs 20 = 0 ∧
          remPairs G N Q st0 z' = remPairs G N Q st0 z ∧
          ((z'.regs 10 = 0 ∧ z'.regs 9 = N) ∨ z'.regs 10 = 1 ∨ z'.regs 10 = 2) ∧
          sw ≤ 28 * (N - z.regs 9) + 6 ∧
          mw ≤ max (G.numVerts * K + 1)
            (max (G.numVerts + 1) (max (N + 1) (max Q (max K 35)))) := by
      intro fuel
      induction fuel with
      | zero =>
        intro z hz hz20 hz10 hrem z' sw mw hw
        have hz9N : z.regs 9 = N := by have := hz.hCurU; omega
        dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ] at hw; cases hw
        exact ⟨hz, hz20, rfl, Or.inl ⟨hz10, hz9N⟩, by omega, Nat.zero_le _⟩
      | succ fuel ih =>
        intro z hz hz20 hz10 hrem z' sw mw hw
        simp only [RAMProg.execWhile_succ, RAMExpr.eval_lit,
          RAMExpr.eval_reg, RAMExpr.eval_binOp, RAMExpr.ops_lit,
          RAMExpr.ops_reg, RAMExpr.ops_binOp, RAMExpr.maxVal_lit,
          RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp, RAMBinOp.eval_def,
          hz10, hz.hr0] at hw
        by_cases hlt : z.regs 9 < N
        · simp only [hlt, and_self, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide,
            show ((1 : ℕ) = 0) = False by decide] at hw
          rcases hbd : pacedStageBBody.exec inp z with ⟨z1, sb, mb⟩
          rw [hbd] at hw; dsimp only at hw
          obtain ⟨hInv1, hz1_20, hrem1, hstep1, hsb, hmb⟩ :=
            pacedStageBBody_spec G N Q K ℓ sorted inp st0 z hz hz20 hz10 hlt z1 sb mb hbd
          rcases hrw1 : RAMProg.execWhile
              (.binOp .and (.binOp .eq (.reg 10) (.lit 0)) (.binOp .lt (.reg 9) (.reg 0)))
              inp (pacedStageBBody.exec inp) fuel z1 with ⟨z2, sw2, mw2⟩
          rw [hrw1] at hw; dsimp only at hw; cases hw
          rcases hstep1 with ⟨h10, h9⟩ | h10 | h10
          · obtain ⟨hInv2, hz2_20, hrem2, hmode2, hsw2, hmw2⟩ :=
              ih z1 hInv1 hz1_20 h10 (by omega) z' sw2 mw2 hrw1
            refine ⟨hInv2, hz2_20, hrem2.trans hrem1, hmode2, by omega,
              by repeat' first | apply max_le | exact hmb | exact hmw2 | omega⟩
          · cases fuel with
            | zero =>
              dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ] at hrw1; cases hrw1
              refine ⟨hInv1, hz1_20, hrem1, Or.inr (Or.inl h10), by omega,
                by repeat' first | apply max_le | exact hmb | omega⟩
            | succ f' =>
              have hcur1 := hInv1.hCurU; have hr01 := hInv1.hr0
              by_cases hlt1 : z1.regs 9 < N
              · simp only [RAMProg.execWhile_succ, RAMExpr.eval_lit,
                  RAMExpr.eval_reg, RAMExpr.eval_binOp, RAMExpr.ops_lit,
                  RAMExpr.ops_reg, RAMExpr.ops_binOp, RAMExpr.maxVal_lit,
                  RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp,
                  RAMBinOp.eval_def, h10, hr01, hlt1, show (1 : ℕ) ≠ 0 by decide,
                  show ((0 : ℕ) ≠ 0) = False by decide, false_and, ↓reduceIte] at hrw1
                cases hrw1
                refine ⟨hInv1, hz1_20, hrem1, Or.inr (Or.inl h10), by omega,
                  by repeat' first | apply max_le | exact hmb | omega⟩
              · simp only [RAMProg.execWhile_succ, RAMExpr.eval_lit,
                  RAMExpr.eval_reg, RAMExpr.eval_binOp, RAMExpr.ops_lit,
                  RAMExpr.ops_reg, RAMExpr.ops_binOp, RAMExpr.maxVal_lit,
                  RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp,
                  RAMBinOp.eval_def, h10, hr01, hlt1, show (1 : ℕ) ≠ 0 by decide,
                  show ((0 : ℕ) ≠ 0) = False by decide, false_and, ↓reduceIte] at hrw1
                cases hrw1
                refine ⟨hInv1, hz1_20, hrem1, Or.inr (Or.inl h10), by omega,
                  by repeat' first | apply max_le | exact hmb | omega⟩
          · cases fuel with
            | zero =>
              dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ] at hrw1; cases hrw1
              refine ⟨hInv1, hz1_20, hrem1, Or.inr (Or.inr h10), by omega,
                by repeat' first | apply max_le | exact hmb | omega⟩
            | succ f' =>
              have hcur1 := hInv1.hCurU; have hr01 := hInv1.hr0
              by_cases hlt1 : z1.regs 9 < N
              · simp only [RAMProg.execWhile_succ, RAMExpr.eval_lit,
                  RAMExpr.eval_reg, RAMExpr.eval_binOp, RAMExpr.ops_lit,
                  RAMExpr.ops_reg, RAMExpr.ops_binOp, RAMExpr.maxVal_lit,
                  RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp,
                  RAMBinOp.eval_def, h10, hr01, hlt1, show (2 : ℕ) ≠ 0 by decide,
                  show ((0 : ℕ) ≠ 0) = False by decide, false_and, ↓reduceIte] at hrw1
                cases hrw1
                refine ⟨hInv1, hz1_20, hrem1, Or.inr (Or.inr h10), by omega,
                  by repeat' first | apply max_le | exact hmb | omega⟩
              · simp only [RAMProg.execWhile_succ, RAMExpr.eval_lit,
                  RAMExpr.eval_reg, RAMExpr.eval_binOp, RAMExpr.ops_lit,
                  RAMExpr.ops_reg, RAMExpr.ops_binOp, RAMExpr.maxVal_lit,
                  RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp,
                  RAMBinOp.eval_def, h10, hr01, hlt1, show (2 : ℕ) ≠ 0 by decide,
                  show ((0 : ℕ) ≠ 0) = False by decide, false_and, ↓reduceIte] at hrw1
                cases hrw1
                refine ⟨hInv1, hz1_20, hrem1, Or.inr (Or.inr h10), by omega,
                  by repeat' first | apply max_le | exact hmb | omega⟩
        · have hz9N : z.regs 9 = N := by have := hz.hCurU; omega
          simp only [hlt, and_false, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide] at hw
          cases hw
          exact ⟨hz, hz20, rfl, Or.inl ⟨hz10, hz9N⟩, by omega,
            by repeat' first | apply max_le | omega⟩
    rcases hrw : RAMProg.execWhile
        (.binOp .and (.binOp .eq (.reg 10) (.lit 0)) (.binOp .lt (.reg 9) (.reg 0)))
        inp (pacedStageBBody.exec inp) N st with ⟨st1, sw, mw⟩
    rw [hrw] at hres; dsimp only at hres; cases hres
    obtain ⟨hInv', hr20', hrem', hmode', hws', hmw'⟩ :=
      hwhile N st h hr20 hr10 (by omega) st' sw mw hrw
    refine ⟨hInv', by omega, fun hne ↦ absurd ⟨hr20, hr10⟩ hne,
      fun _ _ ↦ ⟨hrem', hmode'⟩, by omega,
      by repeat' first | apply max_le | exact hmw' | omega⟩
  · by_cases h20 : st.regs 20 = 0
    · have h10 : st.regs 10 ≠ 0 := fun h' ↦ hcond ⟨h20, h'⟩
      simp only [h20, h10, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide,
        show ((0 : ℕ) ≠ 0) = False by decide, and_false] at hres
      cases hres
      refine ⟨h, rfl, fun _ ↦ rfl, fun _ h10' ↦ absurd h10' h10, by omega,
        by have := h.hMode; repeat' first | apply max_le | omega⟩
    · have h20_1 : st.regs 20 = 1 := hr20_01.resolve_left h20
      by_cases h10 : st.regs 10 = 0
      · simp only [h20, h10, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide,
          show ((1 : ℕ) ≠ 0) = True by decide, false_and] at hres
        cases hres
        refine ⟨h, rfl, fun _ ↦ rfl, fun h20' _ ↦ absurd h20' h20, by omega,
          by have := h.hMode; repeat' first | apply max_le | omega⟩
      · simp only [h20, h10, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide, false_and] at hres
        cases hres
        refine ⟨h, rfl, fun _ ↦ rfl, fun h20' _ ↦ absurd h20' h20, by omega,
          by have := h.hMode; repeat' first | apply max_le | omega⟩
private theorem pacedStageC_spec (G : CSRGraph) (N Q K ℓ : ℕ) (sorted : Bool)
    (inp : RAMInput) (st0 st : RAMState)
    (h : PacedEnumInv G N Q K ℓ sorted st0 st) (hr20_01 : st.regs 20 = 0 ∨ st.regs 20 = 1)
    (st' : RAMState) (s m : ℕ) (hres : pacedStageCProg.exec inp st = (st', s, m)) :
    PacedEnumInv G N Q K ℓ sorted st0 st' ∧
    (st'.regs 20 = 0 ∨ st'.regs 20 = 1) ∧
    (¬ (st.regs 20 = 0 ∧ st.regs 10 = 1) → st' = st) ∧
    (st.regs 20 = 0 → st.regs 10 = 1 →
      st'.regs 20 = 1 ∧
      remPairs G N Q st0 st = (st'.regs 21, st'.regs 22) :: remPairs G N Q st0 st') ∧
    s ≤ 20 ∧
    m ≤ max (G.numVerts * K + 1) (max (N + 1) (max K 35)) := by
  have hD := h.hData
  simp only [pacedStageCProg_eq, RAMProg.exec_skip,
    RAMProg.exec_ite,
    RAMExpr.eval_lit, RAMExpr.eval_reg,
    RAMExpr.eval_binOp, RAMExpr.ops_lit, RAMExpr.ops_reg,
    RAMExpr.ops_binOp, RAMExpr.maxVal_lit, RAMExpr.maxVal_reg,
    RAMExpr.maxVal_binOp, RAMBinOp.eval_def] at hres
  by_cases hcond : st.regs 20 = 0 ∧ st.regs 10 = 1
  · obtain ⟨hr20, hr10⟩ := hcond
    obtain ⟨hu, hr11, hr12, hltK, hidx_lt⟩ := h.hMode1 hr10
    set u := st.regs 9
    set c := st0.mem 19 (u * Q)
    set zStart := st0.mem 26 c
    set zLen := st0.mem 26 (c + 1) - st0.mem 26 c
    set zIdx := st.regs 13
    have huQ : u * Q < G.numVerts := by
      rw [hD.hV]; calc u * Q < (u + 1) * Q := by have := hD.hQ; nlinarith
        _ ≤ N * Q := Nat.mul_le_mul_right Q hu
    have hc : c < ℓ := hD.hcomp_lt _ huQ
    have hzEnd_le : st0.mem 26 (c + 1) ≤ G.numVerts * K := pacedData_zEnd_le hD hc
    have hzStart_le : zStart ≤ st0.mem 26 (c + 1) := (hD.hzOffMono c hc).1
    have hmem27 : st.mem 27 (zStart + zIdx) = st0.mem 27 (zStart + zIdx) :=
      h.hRO 27 (by decide) (by decide) (by decide) (by decide) _
    set x := st0.mem 27 (zStart + zIdx)
    have hx_in : x ∈ rowZList Q st0 u := by
      simp only [rowZList_eq, zSlice_eq, List.mem_map, List.mem_range]
      exact ⟨zIdx, by change zIdx < zLen; rw [← hr12]; exact hidx_lt, rfl⟩
    have hx_lt : x < N := (mem_sccTargets_iff.mp ((hD.hZ c hc).2.1 x hx_in)).1
    have hdrop : (rowZList Q st0 u).drop zIdx = x :: (rowZList Q st0 u).drop (zIdx + 1) := by
      have hlen : (rowZList Q st0 u).length = zLen := by simp [rowZList_eq, zSlice_eq, zLen, c]
      have hget : (rowZList Q st0 u)[zIdx]'(by omega) = x := by
        simp [rowZList_eq, zSlice_eq, c, zStart, x]
      rw [← hget]; exact List.drop_eq_getElem_cons (by omega)
    have hmem27' : st.mem 27 (zStart + st.regs 13) = x := hmem27
    simp only [hr20, hr10, and_self, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide,
      RAMProg.seqList_singleton, RAMProg.seqList_cons_cons,
      RAMProg.exec_skip, RAMProg.exec_assign, RAMProg.exec_load,
      RAMProg.exec_seq, RAMProg.exec_ite,
      RAMExpr.eval_lit, RAMExpr.eval_reg,
      RAMExpr.eval_binOp, RAMExpr.ops_lit, RAMExpr.ops_reg,
      RAMExpr.ops_binOp, RAMExpr.maxVal_lit, RAMExpr.maxVal_reg,
      RAMExpr.maxVal_binOp, RAMBinOp.eval_def] at hres
    simp only [RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 20),
      RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 30),
      RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 21),
      RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 20),
      RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 22),
      RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 21),
      RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 20),
      RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 30),
      RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 13),
      RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 22),
      RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 21),
      RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 20),
      RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 30),
      RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 13),
      RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 22),
      RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 21),
      hr11, hr12, hmem27'] at hres
    let st1 := ((((st.setReg 30 x).setReg 20 1).setReg 21 u).setReg 22 x).setReg 13 (zIdx + 1)
    by_cases hlast : zIdx + 1 = zLen
    · have hlast' : (st.regs 13 + 1 = zLen) = True := eq_true hlast
      simp only [hlast', ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide] at hres
      cases hres
      let st2 := (st1.setReg 9 (u + 1)).setReg 10 0
      have hInv' : PacedEnumInv G N Q K ℓ sorted st0 st2 :=
        { hData := hD, hr0 := by simp [st2, st1, h.hr0], hr3 := by simp [st2, st1, h.hr3],
          hr4 := by simp [st2, st1, h.hr4], hr5 := by simp [st2, st1, h.hr5],
          hr6 := by simp [st2, st1, h.hr6], hr7 := by simp [st2, st1, h.hr7],
          hr8 := by simp [st2, st1, h.hr8],
          hRO := fun b h28 h29 h30 h31 a ↦ h.hRO b h28 h29 h30 h31 a,
          hCurU := by simp [st2]; omega, hMode := by simp [st2],
          hStampsLe := fun v hv ↦ by
            simp only [st2, st1, RAMState.setReg_mem, RAMState.setReg_regs_self, ↓reduceIte,
              add_zero, RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 10)]
            have := h.hStampsLe v hv; simp only [hr10, show (1 : ℕ) ≠
              0 by decide, ↓reduceIte] at this
            exact this,
          hTLe := fun y hy ↦ by
            simp only [st2, st1, RAMState.setReg_mem, RAMState.setReg_regs_self, ↓reduceIte,
              add_zero, RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 10)]
            have := h.hTLe y hy; simp only [hr10, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at this
            exact this,
          hInZLe := fun y hy ↦ by
            simp only [st2, st1, RAMState.setReg_mem, RAMState.setReg_regs_self, ↓reduceIte,
              add_zero, RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 10)]
            have := h.hInZLe y hy; simp only [hr10, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at this
            exact this,
          hMode1 := fun h1 ↦ by simp [st2] at h1,
          hMode2 := fun h2 ↦ by simp [st2] at h2,
          hMode3 := fun h3 ↦ by simp [st2] at h3 }
      have hdrop_nil : (rowZList Q st0 u).drop (zIdx + 1) = [] :=
        List.drop_eq_nil_of_le (by simp [rowZList_eq, zSlice_eq, zLen, c, hlast])
      refine ⟨hInv', Or.inr (by simp), fun hne ↦ absurd ⟨hr20, hr10⟩ hne,
        fun _ _ ↦ ⟨by simp, by
          simp only [remPairs_eq, hr10, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
            RAMState.setReg_regs_self, RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 10),
            RAMState.setReg_regs_ne _ (by decide : (21 : ℕ) ≠ 10),
            RAMState.setReg_regs_ne _ (by decide : (21 : ℕ) ≠ 9),
            RAMState.setReg_regs_ne _ (by decide : (21 : ℕ) ≠ 13),
            RAMState.setReg_regs_ne _ (by decide : (21 : ℕ) ≠ 22),
            RAMState.setReg_regs_ne _ (by decide : (22 : ℕ) ≠ 10),
            RAMState.setReg_regs_ne _ (by decide : (22 : ℕ) ≠ 9),
            RAMState.setReg_regs_ne _ (by decide : (22 : ℕ) ≠ 13)]
          rw [hdrop, hdrop_nil]; rfl⟩,
        by omega, by repeat' first | apply max_le | omega⟩
    · have hlast' : st.regs 13 + 1 ≠ zLen := hlast
      simp only [hlast', ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide] at hres
      cases hres
      have hInv' : PacedEnumInv G N Q K ℓ sorted st0 st1 :=
        { hData := hD, hr0 := by simp [st1, h.hr0], hr3 := by simp [st1, h.hr3],
          hr4 := by simp [st1, h.hr4], hr5 := by simp [st1, h.hr5],
          hr6 := by simp [st1, h.hr6], hr7 := by simp [st1, h.hr7],
          hr8 := by simp [st1, h.hr8],
          hRO := fun b h28 h29 h30 h31 a ↦ h.hRO b h28 h29 h30 h31 a,
          hCurU := by simp [st1, h.hCurU], hMode := by simp [st1, hr10],
          hStampsLe := fun v hv ↦ by simpa [st1] using h.hStampsLe v hv,
          hTLe := fun y hy ↦ by simpa [st1] using h.hTLe y hy,
          hInZLe := fun y hy ↦ by simpa [st1] using h.hInZLe y hy,
          hMode1 := fun _ ↦ ⟨by simpa [st1] using hu, by simp [st1, hr11, zStart, c, u],
            by simp [st1, hr12, zLen, c, u], by simp [st1, hltK], by simp [st1]; omega⟩,
          hMode2 := fun h2 ↦ by simp [st1, hr10] at h2,
          hMode3 := fun h3 ↦ by simp [st1, hr10] at h3 }
      refine ⟨hInv', Or.inr (by simp), fun hne ↦ absurd ⟨hr20, hr10⟩ hne,
        fun _ _ ↦ ⟨by simp, by
          simp only [remPairs_eq, hr10, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
            RAMState.setReg_regs_self, RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 13),
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 22),
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 21),
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 20),
            RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 30),
            RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 13),
            RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 22),
            RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 21),
            RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 20),
            RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 30),
            RAMState.setReg_regs_ne _ (by decide : (21 : ℕ) ≠ 13),
            RAMState.setReg_regs_ne _ (by decide : (21 : ℕ) ≠ 22),
            RAMState.setReg_regs_ne _ (by decide : (22 : ℕ) ≠ 13)]
          rw [hdrop]; rfl⟩,
        by omega, by repeat' first | apply max_le | omega⟩
  · by_cases h20 : st.regs 20 = 0
    · have h10 : st.regs 10 ≠ 1 := fun h' ↦ hcond ⟨h20, h'⟩
      simp only [h20, h10, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide,
        show ((0 : ℕ) ≠ 0) = False by decide, and_false] at hres
      cases hres
      refine ⟨h, hr20_01, fun _ ↦ rfl, fun _ h10' ↦ absurd h10' h10, by omega,
        by have := h.hMode; repeat' first | apply max_le | omega⟩
    · by_cases h10 : st.regs 10 = 1
      · simp only [h20, h10, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide,
          show ((1 : ℕ) ≠ 0) = True by decide, false_and] at hres
        cases hres
        refine ⟨h, hr20_01, fun _ ↦ rfl, fun h20' _ ↦ absurd h20' h20, by omega,
          by have := h.hMode; repeat' first | apply max_le | omega⟩
      · simp only [h20, h10, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide, false_and] at hres
        cases hres
        refine ⟨h, hr20_01, fun _ ↦ rfl, fun h20' _ ↦ absurd h20' h20, by omega,
          by have := h.hMode; repeat' first | apply max_le | omega⟩
private theorem bfsMicroStepProg_stay_done (G : CSRGraph) (N Q u : ℕ)
    (inp : RAMInput) (st1 : RAMState) (hBFS1 : BFSStateInv G N Q u st1)
    (h16 : st1.regs 16 = G.numVerts) (h14 : st1.regs 14 = st1.regs 15) :
    ∀ t, (RAMProg.execFor 35 (bfsMicroStepProg.exec inp) t 0 st1).1.regs 16 = G.numVerts ∧
      (RAMProg.execFor 35 (bfsMicroStepProg.exec inp) t 0 st1).1.regs 14 =
      (RAMProg.execFor 35 (bfsMicroStepProg.exec inp) t 0 st1).1.regs 15 := by
  intro t; induction t with
  | zero => exact ⟨h16, h14⟩
  | succ t iht =>
    have hadd := RAMProg.execFor_add 35 (bfsMicroStepProg.exec inp) t 1 0 st1
    rcases hrt : RAMProg.execFor 35 (bfsMicroStepProg.exec inp) t 0 st1 with ⟨sa, _, _⟩
    rw [hrt] at iht hadd; dsimp only at iht hadd
    rw [Nat.zero_add] at hadd; rw [hadd]; dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
    have h4 : sa.regs 4 = G.numVerts := by
      have hinv_t := (bfsMicroStepProg_forRange_spec G N Q u inp st1 hBFS1 t).1
      rw [hrt] at hinv_t; exact hinv_t.hr4
    have hnop : (bfsMicroStepProg.exec inp (sa.setReg 35 t)).1 = sa.setReg 35 t := by
      simp [bfsMicroStepProg_eq, RAMProg.exec_ite, h4, iht.1, iht.2]
    rw [hnop]; simp [iht.1, iht.2]
private theorem pacedStageD_peel (N K u zStart zIdx x : ℕ)
    (inp : RAMInput) (st st2 : RAMState) (sFor mFor : ℕ)
    (hu : u = st.regs 9) (hzIdx : zIdx = st.regs 13)
    (hr8 : st.regs 8 = max 1 N) (hr11 : st.regs 11 = zStart)
    (hmem27 : st.mem 27 (zStart + zIdx) = x)
    (hrFor : RAMProg.execFor 35 (bfsMicroStepProg.exec inp) (max 1 N) 0
      (((((st.setReg 30 x).setReg 20 1).setReg 21 u).setReg 22 x).setMem 31 x (u + 1)) =
      (st2, sFor, mFor))
    (h2r13 : st2.regs 13 = zIdx) (h2r6 : st2.regs 6 = K) :
    (RAMProg.seqList
      [ .load 30 (.lit 27) (.binOp .add (.reg 11) (.reg 13))
      , .assign 20 (.lit 1)
      , .assign 21 (.reg 9)
      , .assign 22 (.reg 30)
      , .store (.lit 31) (.reg 30) (.binOp .add (.reg 9) (.lit 1))
      , .forRange 35 (.reg 8) bfsMicroStepProg
      , .assign 13 (.binOp .add (.reg 13) (.lit 1))
      , .ite (.binOp .eq (.reg 13) (.reg 6))
          (RAMProg.seqList [ .assign 19 (.lit 0), .assign 10 (.lit 3) ])
          .skip ]).exec inp st =
      (if zIdx + 1 = K then ((st2.setReg 13 (zIdx + 1)).setReg 19 0).setReg 10 3
       else st2.setReg 13 (zIdx + 1),
       (if zIdx + 1 = K then 14 else 12) + sFor,
       max (max (max 27 (max (zStart + zIdx) (max zStart zIdx))) x)
         (max 1 (max u (max x (max (max 31 (max x (max (u + 1) (max u 1))))
           (max (max (max 1 N) mFor)
             (max (max (zIdx + 1) (max zIdx 1))
               (if zIdx + 1 = K then max (max 1 (max (zIdx + 1) K)) (max 0 3)
                else max (max 0 (max (zIdx + 1) K)) 0)))))))) := by
  subst hu; subst hzIdx
  have hseq : ∀ a b s, (RAMProg.seq a b).exec inp s =
      let r1 := a.exec inp s; let r2 := b.exec inp r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
  have hload : ∀ d b a s, (RAMProg.load d b a).exec inp s =
      let bv := b.eval inp s.regs; let av := a.eval inp s.regs; let v := s.mem bv av
      (s.setReg d v, 1 + b.ops + a.ops,
        max (max (b.maxVal inp s.regs) (a.maxVal inp s.regs)) v) := fun _ _ _ _ ↦ rfl
  have hassign : ∀ d e s, (RAMProg.assign d e).exec inp s =
      let v := e.eval inp s.regs
      (s.setReg d v, 1 + e.ops, e.maxVal inp s.regs) := fun _ _ _ ↦ rfl
  have hstore : ∀ b a v s, (RAMProg.store b a v).exec inp s =
      let bv := b.eval inp s.regs; let av := a.eval inp s.regs; let vv := v.eval inp s.regs
      (s.setMem bv av vv, 1 + b.ops + a.ops + v.ops,
        max (b.maxVal inp s.regs) (max (a.maxVal inp s.regs) (v.maxVal inp s.regs))) :=
    fun _ _ _ _ ↦ rfl
  have hforR : ∀ r n body s, (RAMProg.forRange r n body).exec inp s =
      let nv := n.eval inp s.regs
      let (s', stp, mv) := RAMProg.execFor r (body.exec inp) nv 0 s
      (s', 1 + n.ops + stp, max (n.maxVal inp s.regs) mv) := fun _ _ _ _ ↦ rfl
  dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
  rw [hseq, hload]; dsimp [-ne_eq, -RAMProg.exec_seq]
  rw [hr11, hmem27]
  rw [hseq, hassign]; dsimp [-ne_eq, -RAMProg.exec_seq]
  rw [hseq, hassign]; dsimp [-ne_eq, -RAMProg.exec_seq]
  rw [hseq, hassign]; dsimp [-ne_eq, -RAMProg.exec_seq]
  rw [hseq, hstore]; dsimp [-ne_eq, -RAMProg.exec_seq]
  simp only [RAMState.setReg_regs_self,
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 20),
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 30),
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 22),
    RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 21),
    RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 21),
    RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 20),
    RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 22)]
  rw [hseq, hforR]; dsimp [-ne_eq, -RAMProg.exec_seq]
  rw [show ((((st.setReg 30 x).setReg 20 1).setReg 21 (st.regs 9)).setReg 22 x).regs 8 =
      max 1 N from by simp [hr8], hrFor]; dsimp only
  rw [hseq, hassign]; dsimp [-ne_eq, -RAMProg.exec_seq]
  rw [h2r13]
  simp only [RAMProg.exec_skip, RAMProg.exec_assign,
    RAMProg.exec_seq, RAMProg.exec_ite,
    RAMExpr.eval_lit, RAMExpr.eval_reg,
    RAMExpr.eval_binOp, RAMExpr.ops_lit, RAMExpr.ops_reg, RAMExpr.ops_binOp,
    RAMExpr.maxVal_lit, RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp,
    RAMBinOp.eval_def, RAMState.setReg_regs_self,
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 13), h2r6]
  by_cases hlast : st.regs 13 + 1 = K
  · simp only [hlast, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide]
    exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
  · simp only [hlast, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide]
    exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
private lemma pacedStageD_max_le (V E N Q K u x zStart zIdx mFor c1 c2 : ℕ)
    (hu : u < N) (hx : x < N) (hz : zStart + zIdx ≤ V * K) (hzIdx : zIdx < K)
    (hc1 : c1 ≤ 35) (hc2 : c2 ≤ 35)
    (hmFor : mFor ≤ max (max 1 N + 1)
      (max (V + 1) (max (E + 1) (max (N + 1) (max Q 32))))) :
    let M := max (V * K + 1)
      (max (V + 1) (max (E + 1) (max (N + 1) (max Q (max K 35)))))
    (∀ a ≤ 35, a ≤ M) ∧
    (max (max (max 27 (max (zStart + zIdx) (max zStart zIdx))) x)
      (max 1 (max u (max x (max (max 31 (max x (max (u + 1) (max u 1))))
        (max (max (max 1 N) mFor)
          (max (max (zIdx + 1) (max zIdx 1))
            (max (max c1 (max (zIdx + 1) K)) c2)))))))) ≤ M := by
  intro M
  have hVK : ∀ a ≤ V * K + 1, a ≤ M := fun a ha ↦ ha.trans (le_max_left _ _)
  have hV : ∀ a ≤ V + 1, a ≤ M := fun a ha ↦
    ha.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hE : ∀ a ≤ E + 1, a ≤ M := fun a ha ↦
    ha.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hN : ∀ a ≤ N + 1, a ≤ M := fun a ha ↦
    ha.trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hQ : ∀ a ≤ Q, a ≤ M := fun a ha ↦
    ha.trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))
  have hK : ∀ a ≤ K, a ≤ M := fun a ha ↦
    ha.trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))
  have h35 : ∀ a ≤ 35, a ≤ M := fun a ha ↦
    ha.trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))
  have hmFor' : mFor ≤ M := hmFor.trans (max_le (by
      by_cases hN0 : N = 0
      · subst hN0; exact h35 _ (by decide)
      · exact hN _ (by omega))
    (max_le (hV _ le_rfl) (max_le (hE _ le_rfl)
      (max_le (hN _ le_rfl) (max_le (hQ _ le_rfl) (h35 _ (by decide)))))))
  refine ⟨h35, max_le (max_le (max_le (h35 _ (by decide))
      (max_le (hVK _ (by omega)) (max_le (hVK _ (by omega)) (hK _ (by omega)))))
      (hN _ (by omega)))
    (max_le (h35 _ (by decide)) (max_le (hN _ (by omega)) (max_le (hN _ (by omega))
      (max_le (max_le (h35 _ (by decide)) (max_le (hN _ (by omega))
        (max_le (hN _ (by omega)) (max_le (hN _ (by omega)) (h35 _ (by decide))))))
      (max_le (max_le (max_le (h35 _ (by decide)) (hN _ (by omega))) hmFor')
        (max_le (max_le (hK _ (by omega)) (max_le (hK _ (by omega)) (h35 _ (by decide))))
          (max_le (max_le (h35 _ hc1) (max_le (hK _ (by omega)) (hK _ le_rfl)))
            (h35 _ hc2))))))))⟩
private theorem pacedStageD_spec (G : CSRGraph) (N Q K ℓ : ℕ) (sorted : Bool)
    (inp : RAMInput) (st0 st : RAMState)
    (h : PacedEnumInv G N Q K ℓ sorted st0 st) (hr20_01 : st.regs 20 = 0 ∨ st.regs 20 = 1)
    (st' : RAMState) (s m : ℕ) (hres : pacedStageDProg.exec inp st = (st', s, m)) :
    PacedEnumInv G N Q K ℓ sorted st0 st' ∧
    (st'.regs 20 = 0 ∨ st'.regs 20 = 1) ∧
    (¬ (st.regs 20 = 0 ∧ st.regs 10 = 2) → st' = st) ∧
    (st.regs 20 = 0 → st.regs 10 = 2 →
      st'.regs 20 = 1 ∧
      remPairs G N Q st0 st = (st'.regs 21, st'.regs 22) :: remPairs G N Q st0 st') ∧
    s ≤ 26 * max 1 N + 30 ∧
    m ≤ max (G.numVerts * K + 1)
        (max (G.numVerts + 1) (max (G.numEdges + 1) (max (N + 1) (max Q (max K 35))))) := by
  have hD := h.hData
  simp only [pacedStageDProg_eq, RAMProg.exec_skip,
    RAMProg.exec_ite,
    RAMExpr.eval_lit, RAMExpr.eval_reg,
    RAMExpr.eval_binOp, RAMExpr.ops_lit, RAMExpr.ops_reg,
    RAMExpr.ops_binOp, RAMExpr.maxVal_lit, RAMExpr.maxVal_reg,
    RAMExpr.maxVal_binOp, RAMBinOp.eval_def] at hres
  by_cases hcond : st.regs 20 = 0 ∧ st.regs 10 = 2
  · obtain ⟨hr20, hr10⟩ := hcond
    obtain ⟨hu, hr11, hr12, hlenK, hidx_lt, hBFS, hWork, hInZ⟩ := h.hMode2 hr10
    set u := st.regs 9
    set c := st0.mem 19 (u * Q)
    set zStart := st0.mem 26 c
    set zIdx := st.regs 13
    have huQ : u * Q < G.numVerts := by
      rw [hD.hV]; calc u * Q < (u + 1) * Q := by have := hD.hQ; nlinarith
        _ ≤ N * Q := Nat.mul_le_mul_right Q hu
    have hc : c < ℓ := hD.hcomp_lt _ huQ
    have hzEnd_le : st0.mem 26 (c + 1) ≤ G.numVerts * K := pacedData_zEnd_le hD hc
    have hzStart_le : zStart ≤ st0.mem 26 (c + 1) := (hD.hzOffMono c hc).1
    have hmem27 : st.mem 27 (zStart + zIdx) = st0.mem 27 (zStart + zIdx) :=
      h.hRO 27 (by decide) (by decide) (by decide) (by decide) _
    set x := st0.mem 27 (zStart + zIdx)
    have hx_in : x ∈ rowZList Q st0 u := by
      simp only [rowZList_eq, zSlice_eq, List.mem_map, List.mem_range]
      exact ⟨zIdx, by rw [show st0.mem 26 (c + 1) - zStart = K from hlenK]; exact hidx_lt, rfl⟩
    have hx_lt : x < N := (mem_sccTargets_iff.mp ((hD.hZ c hc).2.1 x hx_in)).1
    have hdrop : (rowZList Q st0 u).drop zIdx = x :: (rowZList Q st0 u).drop (zIdx + 1) := by
      have hlen : (rowZList Q st0 u).length = K := by simp [rowZList_eq, zSlice_eq, c, zStart,
        hlenK]
      have hget : (rowZList Q st0 u)[zIdx]'(by omega) = x := by
        simp [rowZList_eq, zSlice_eq, c, zStart, x]
      rw [← hget]; exact List.drop_eq_getElem_cons (by omega)
    set st1 := ((((st.setReg 30 x).setReg 20 1).setReg 21 u).setReg 22 x).setMem 31 x (u + 1)
    have hBFS1 : BFSStateInv G N Q u st1 :=
      { hQ := hBFS.hQ, hV := hBFS.hV, hcurU := hBFS.hcurU,
        hr3 := by simp [st1, hBFS.hr3], hr4 := by simp [st1, hBFS.hr4],
        hr9 := by simp [st1, hBFS.hr9],
        hGoff := fun i hi ↦ by simp [st1, RAMState.setMem_eq, hBFS.hGoff i hi],
        hGdst := fun p hp ↦ by simp [st1, RAMState.setMem_eq, hBFS.hGdst p hp],
        hHeadLe := by simp [st1, hBFS.hHeadLe], hTailPos := by simp [st1, hBFS.hTailPos],
        hTailLe := by simp [st1, hBFS.hTailLe],
        hq0 := by simp [st1, RAMState.setMem_eq, hBFS.hq0],
        hqLt := fun i hi ↦ by
          simpa [st1, RAMState.setMem_eq] using hBFS.hqLt i (by simpa [st1,
            RAMState.setMem_eq] using hi),
        hqInj := fun i j hi hj heq ↦ hBFS.hqInj i j
          (by simpa [st1, RAMState.setMem_eq] using hi)
          (by simpa [st1, RAMState.setMem_eq] using hj)
          (by simpa [st1, RAMState.setMem_eq] using heq),
        hVisIff := fun v hv ↦ by simpa [st1, RAMState.setMem_eq] using hBFS.hVisIff v hv,
        hVisLe := fun v hv ↦ by simpa [st1, RAMState.setMem_eq] using hBFS.hVisLe v hv,
        hReach := fun i hi ↦ by
          simpa [st1, RAMState.setMem_eq] using
            hBFS.hReach i (by simpa [st1, RAMState.setMem_eq] using hi),
        hTIff := fun y hy ↦ by simpa [st1, RAMState.setMem_eq] using hBFS.hTIff y hy,
        hTLe := fun y hy ↦ by simpa [st1, RAMState.setMem_eq] using hBFS.hTLe y hy,
        hCurActive := by simpa [st1, RAMState.setMem_eq] using hBFS.hCurActive,
        hDoneEdges := fun i hi w hw ↦ by
          simp only [st1, RAMState.setReg_mem, RAMState.setMem_eq, show (28 : ℕ) ≠ 31 by decide,
            show (29 : ℕ) ≠ 31 by decide, false_and, ↓reduceIte,
            RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 22),
            RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 21),
            RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 20),
            RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 30),
            RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 22),
            RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 21),
            RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 20),
            RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 30)] at hi hw ⊢
          exact hBFS.hDoneEdges i hi w hw }
    have hwork1 : bfsWork G st1 = bfsWork G st := by
      simp [bfsWork_eq, st1, RAMState.setMem_eq]
    have hfor := bfsMicroStepProg_forRange_spec G N Q u inp st1 hBFS1 (max 1 N)
    rcases hrFor : RAMProg.execFor 35 (bfsMicroStepProg.exec inp) (max 1 N) 0 st1
      with ⟨st2, sFor, mFor⟩
    rw [hrFor] at hfor; dsimp only at hfor
    obtain ⟨hBFS2, h2r, h2m, h2prog, hsFor, hmFor⟩ := hfor
    have h2r_eq : ∀ r < 30, r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 → r ≠ 18 →
        st2.regs r = st1.regs r := h2r
    have h2r13 : st2.regs 13 = zIdx :=
      (h2r_eq 13 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (by simp [st1, zIdx])
    have h2r6 : st2.regs 6 = K :=
      (h2r_eq 6 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (by simp [st1, h.hr6])
    have h2m31 : ∀ y < N, st2.mem 31 y = u + 1 ↔
        ∃ j < zIdx + 1, st0.mem 27 (zStart + j) = y := by
      intro y hy
      rw [h2m 31 (by decide) (by decide) (by decide) y]
      simp only [st1, RAMState.setMem_eq, true_and]
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte, true_iff]
        exact ⟨zIdx, Nat.lt_succ_self _, rfl⟩
      · simp only [hyx, RAMState.setReg_mem, ↓reduceIte]
        rw [hInZ y hy, hr11]
        constructor
        · rintro ⟨j, hj, heq⟩; exact ⟨j, by omega, heq⟩
        · rintro ⟨j, hj, heq⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact ⟨j, hlt, heq⟩
          · exact absurd heq.symm hyx
    have h2m31_le : ∀ y < N, st2.mem 31 y ≤ u + 1 := fun y hy ↦ by
      rw [h2m 31 (by decide) (by decide) (by decide) y]
      simp only [st1, RAMState.setMem_eq, true_and]
      split_ifs
      · exact le_rfl
      · have := h.hInZLe y hy; simp only [hr10, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte] at this
        exact this
    have hpeel := pacedStageD_peel N K u zStart zIdx x inp st st2 sFor mFor
      rfl rfl h.hr8 hr11 hmem27 hrFor h2r13 h2r6
    simp only [hr20, hr10, and_self, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide] at hres
    rw [hpeel] at hres; dsimp only at hres
    by_cases hlast : zIdx + 1 = K
    · -- Last item of `Z[c]`: BFS MUST be complete now!
      have hBFS_fin : st2.regs 16 = G.numVerts ∧ st2.regs 14 = st2.regs 15 := by
        rcases h2prog with hfin | hw2
        · exact hfin
        · rcases hWork with hfin1 | hw1
          · have hst := bfsMicroStepProg_stay_done G N Q u inp st1 hBFS1
              (by simp [st1, hfin1.1]) (by simp [st1, hfin1.2]) (max 1 N)
            rw [hrFor] at hst; exact hst
          · exfalso
            have hle := hBFS2.work_le
            have hpace := hD.hPace
            have hmul : (zIdx + 1) * max 1 N = zIdx * max 1 N + max 1 N := by ring
            rw [hlast] at hmul; rw [hwork1] at hw2
            omega
      obtain ⟨_, hTcomplete⟩ := hBFS2.complete_iff hBFS_fin
      simp only [hlast, ↓reduceIte] at hres; cases hres
      set st3 := ((st2.setReg 13 K).setReg 19 0).setReg 10 3
      have hInv' : PacedEnumInv G N Q K ℓ sorted st0 st3 :=
        { hData := hD,
          hr0 := by simp [st3,
            h2r_eq 0 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide), st1,
              h.hr0],
          hr3 := by simp [st3, hBFS2.hr3], hr4 := by simp [st3, hBFS2.hr4],
          hr5 := by simp [st3,
            h2r_eq 5 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide), st1,
              h.hr5],
          hr6 := by simp [st3, h2r6],
          hr7 := by simp [st3,
            h2r_eq 7 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide), st1,
              h.hr7],
          hr8 := by simp [st3,
            h2r_eq 8 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide), st1,
              h.hr8],
          hRO := fun b h28 h29 h30 h31 a ↦ by
            simp only [st3, RAMState.setReg_mem]
            rw [h2m b h28 h29 h30 a]; simp [st1, RAMState.setMem_eq, h31,
              h.hRO b h28 h29 h30 h31 a],
          hCurU := by simp [st3, hBFS2.hr9]; omega,
          hMode := by simp [st3],
          hStampsLe := fun v hv ↦ by
            simpa [st3, hBFS2.hr9, show (3 : ℕ) ≠ 0 by decide] using hBFS2.hVisLe v hv,
          hTLe := fun y hy ↦ by
            simpa [st3, hBFS2.hr9, show (3 : ℕ) ≠ 0 by decide] using hBFS2.hTLe y hy,
          hInZLe := fun y hy ↦ by
            simpa [st3, hBFS2.hr9, show (3 : ℕ) ≠ 0 by decide] using h2m31_le y hy,
          hMode1 := fun h1 ↦ by simp [st3] at h1,
          hMode2 := fun h2 ↦ by simp [st3] at h2,
          hMode3 := fun _ ↦ ⟨by simp [st3, hBFS2.hr9, hu], by simp [st3],
            fun y hy ↦ by simpa [st3, hBFS2.hr9] using hTcomplete y hy,
            fun y hy ↦ by
              simp only [st3, RAMState.setReg_mem, RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠
                10),
                RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 19),
                RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 13), hBFS2.hr9]
              rw [h2m31 y hy, hlast]
              simp only [rowZList_eq, zSlice_eq, c, zStart, hlenK, List.mem_map, List.mem_range]⟩ }
      have hdrop_nil : (rowZList Q st0 u).drop (zIdx + 1) = [] :=
        List.drop_eq_nil_of_le (by simp [rowZList_eq, zSlice_eq, c, zStart, hlenK, hlast])
      refine ⟨hInv', Or.inr (by
          simp [st3, h2r_eq 20 (by omega) (by decide) (by decide) (by decide) (by decide)
            (by decide), st1]),
        fun hne ↦ absurd ⟨hr20, hr10⟩ hne,
        fun _ _ ↦ ⟨by
          simp [st3, h2r_eq 20 (by omega) (by decide) (by decide) (by decide) (by decide)
            (by decide), st1], by
          have hr21' : st3.regs 21 = u := by
            simp [st3, h2r_eq 21 (by omega) (by decide) (by decide) (by decide) (by decide)
              (by decide), st1]
          have hr22' : st3.regs 22 = x := by
            simp [st3, h2r_eq 22 (by omega) (by decide) (by decide) (by decide) (by decide)
              (by decide), st1]
          rw [hr21', hr22']
          simp only [remPairs_eq, st3, hr10, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide,
            show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide, RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 10),
            RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 19),
            RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 13),
            RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 10), hBFS2.hr9]
          rw [hdrop, hdrop_nil, List.cons_append, List.nil_append, List.map_cons,
            List.cons_append]⟩,
        by omega, ?_⟩
      obtain ⟨h35, hbody⟩ := pacedStageD_max_le G.numVerts G.numEdges N Q K u x zStart zIdx
        mFor 1 (max 0 3) hu hx_lt (by omega) hidx_lt (by decide) (by decide) hmFor
      rw [hlast] at hbody
      exact max_le (by repeat' first | apply max_le | exact h35 _ (by decide)) hbody
    · -- Still in `mode = 2` (`zIdx + 1 < K`)
      simp only [hlast, ↓reduceIte] at hres; cases hres
      set st3 := st2.setReg 13 (zIdx + 1)
      have hBFS' : BFSStateInv G N Q u st3 :=
        { hQ := hBFS2.hQ, hV := hBFS2.hV, hcurU := hBFS2.hcurU,
          hr3 := by simp [st3, hBFS2.hr3], hr4 := by simp [st3, hBFS2.hr4],
          hr9 := by simp [st3, hBFS2.hr9],
          hGoff := hBFS2.hGoff, hGdst := hBFS2.hGdst,
          hHeadLe := by simp [st3, hBFS2.hHeadLe], hTailPos := by simp [st3, hBFS2.hTailPos],
          hTailLe := by simp [st3, hBFS2.hTailLe], hq0 := hBFS2.hq0,
          hqLt := fun i hi ↦ hBFS2.hqLt i (by simpa [st3] using hi),
          hqInj := fun i j hi hj heq ↦ hBFS2.hqInj i j (by simpa [st3] using hi)
            (by simpa [st3] using hj) heq,
          hVisIff := fun v hv ↦ by simpa [st3] using hBFS2.hVisIff v hv,
          hVisLe := hBFS2.hVisLe, hReach := fun i hi ↦ hBFS2.hReach i (by simpa [st3] using hi),
          hTIff := hBFS2.hTIff, hTLe := hBFS2.hTLe,
          hCurActive := by simpa [st3] using hBFS2.hCurActive,
          hDoneEdges := fun i hi ↦ hBFS2.hDoneEdges i (by simpa [st3] using hi) }
      have h2r10 : st2.regs 10 = 2 :=
        (h2r_eq 10 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (by simp [st1, hr10])
      have h2r11 : st2.regs 11 = zStart :=
        (h2r_eq 11 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (by simp [st1, hr11])
      have h10' : st3.regs 10 = 2 := by simp [st3, h2r10]
      have hInv' : PacedEnumInv G N Q K ℓ sorted st0 st3 :=
        { hData := hD,
          hr0 := by simp [st3,
            h2r_eq 0 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide), st1,
              h.hr0],
          hr3 := by simp [st3, hBFS2.hr3], hr4 := by simp [st3, hBFS2.hr4],
          hr5 := by simp [st3,
            h2r_eq 5 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide), st1,
              h.hr5],
          hr6 := by simp [st3, h2r6],
          hr7 := by simp [st3,
            h2r_eq 7 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide), st1,
              h.hr7],
          hr8 := by simp [st3,
            h2r_eq 8 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide), st1,
              h.hr8],
          hRO := fun b h28 h29 h30 h31 a ↦ by
            simp only [st3, RAMState.setReg_mem]
            rw [h2m b h28 h29 h30 a]; simp [st1, RAMState.setMem_eq, h31,
              h.hRO b h28 h29 h30 h31 a],
          hCurU := by simp [st3, hBFS2.hr9]; omega,
          hMode := by omega,
          hStampsLe := fun v hv ↦ by
            simpa [st3, h2r10, hBFS2.hr9, show (2 : ℕ) ≠ 0 by decide] using hBFS2.hVisLe v hv,
          hTLe := fun y hy ↦ by
            simpa [st3, h2r10, hBFS2.hr9, show (2 : ℕ) ≠ 0 by decide] using hBFS2.hTLe y hy,
          hInZLe := fun y hy ↦ by
            simpa [st3, h2r10, hBFS2.hr9, show (2 : ℕ) ≠ 0 by decide] using h2m31_le y hy,
          hMode1 := fun h1 ↦ by omega,
          hMode2 := fun _ ↦ ⟨by simp [st3, hBFS2.hr9, hu],
            by simp [st3, h2r11, hBFS2.hr9]; rfl,
            by simp [st3,
              h2r_eq 12 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide), st1,
                hr12],
            by simpa [st3, hBFS2.hr9] using hlenK, by simp [st3]; omega,
            by simpa [st3, hBFS2.hr9] using hBFS',
            by
              rcases h2prog with hfin2 | hw2
              · exact Or.inl ⟨by simp [st3, hfin2.1], by simp [st3, hfin2.2]⟩
              · rcases hWork with hfin1 | hw1
                · have hst := bfsMicroStepProg_stay_done G N Q u inp st1 hBFS1
                    (by simp [st1, hfin1.1]) (by simp [st1, hfin1.2]) (max 1 N)
                  rw [hrFor] at hst; dsimp only at hst
                  exact Or.inl ⟨by simp [st3, hst.1], by simp [st3, hst.2]⟩
                · right
                  have hwork' : bfsWork G st3 = bfsWork G st2 := by simp [bfsWork_eq, st3]
                  rw [hwork', show st3.regs 13 = zIdx + 1 from by simp [st3]]
                  rw [hwork1] at hw2
                  have : (zIdx + 1) * max 1 N = zIdx * max 1 N + max 1 N := by ring
                  omega,
            fun y hy ↦ by
              simp only [st3, RAMState.setReg_mem, RAMState.setReg_regs_self,
                RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 13),
                RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 13), hBFS2.hr9, h2r11]
              exact h2m31 y hy⟩,
          hMode3 := fun h3 ↦ by omega }
      refine ⟨hInv', Or.inr (by
          simp [st3, h2r_eq 20 (by omega) (by decide) (by decide) (by decide) (by decide)
            (by decide), st1]),
        fun hne ↦ absurd ⟨hr20, hr10⟩ hne,
        fun _ _ ↦ ⟨by
          simp [st3, h2r_eq 20 (by omega) (by decide) (by decide) (by decide) (by decide)
            (by decide), st1], by
          have hr21' : st3.regs 21 = u := by
            simp [st3, h2r_eq 21 (by omega) (by decide) (by decide) (by decide) (by decide)
              (by decide), st1]
          have hr22' : st3.regs 22 = x := by
            simp [st3, h2r_eq 22 (by omega) (by decide) (by decide) (by decide) (by decide)
              (by decide), st1]
          rw [hr21', hr22']
          simp only [remPairs_eq, st3, hr10, h10', ↓reduceIte, show (2 : ℕ) ≠ 0 by decide,
            show (2 : ℕ) ≠ 1 by decide, RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 13), hBFS2.hr9]
          rw [hdrop, List.cons_append, List.map_cons, List.cons_append]⟩,
        by omega, ?_⟩
      obtain ⟨h35, hbody⟩ := pacedStageD_max_le G.numVerts G.numEdges N Q K u x zStart zIdx
        mFor 0 0 hu hx_lt (by omega) hidx_lt (by decide) (by decide) hmFor
      exact max_le (by repeat' first | apply max_le | exact h35 _ (by decide)) hbody
  · have h35 : ∀ a ≤ 35, a ≤ max (G.numVerts * K + 1)
        (max (G.numVerts + 1) (max (G.numEdges + 1) (max (N + 1) (max Q (max K 35))))) :=
      fun a ha ↦ ha.trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))
    by_cases h20 : st.regs 20 = 0
    · have h10 : st.regs 10 ≠ 2 := fun h' ↦ hcond ⟨h20, h'⟩
      simp only [h20, h10, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide,
        show ((0 : ℕ) ≠ 0) = False by decide, and_false] at hres
      cases hres
      refine ⟨h, hr20_01, fun _ ↦ rfl, fun _ h10' ↦ absurd h10' h10, by omega,
        by have := h.hMode; repeat' first | apply max_le | exact h35 _ (by omega)⟩
    · by_cases h10 : st.regs 10 = 2
      · simp only [h20, h10, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide,
          show ((1 : ℕ) ≠ 0) = True by decide, false_and] at hres
        cases hres
        refine ⟨h, hr20_01, fun _ ↦ rfl, fun h20' _ ↦ absurd h20' h20, by omega,
          by have := h.hMode; repeat' first | apply max_le | exact h35 _ (by omega)⟩
      · simp only [h20, h10, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide, false_and] at hres
        cases hres
        refine ⟨h, hr20_01, fun _ ↦ rfl, fun h20' _ ↦ absurd h20' h20, by omega,
          by have := h.hMode; repeat' first | apply max_le | exact h35 _ (by omega)⟩
/-- Complete one-step specification of `pacedBFSNext`: emits the exact head of `remPairs` (or sets
`hasItemReg = 0` iff `remPairs = []`), preserves `PacedEnumInv`, and runs in `O(max 1 N)` steps. -/
theorem pacedBFSNext_spec (G : CSRGraph) (N Q K ℓ : ℕ) (sorted : Bool)
    (inp : RAMInput) (st0 st : RAMState)
    (h : PacedEnumInv G N Q K ℓ sorted st0 st)
    (st' : RAMState) (s m : ℕ) (hres : pacedBFSNext.exec inp st = (st', s, m)) :
    PacedEnumInv G N Q K ℓ sorted st0 st' ∧
    (match remPairs G N Q st0 st with
     | [] => st'.regs 20 = 0
     | p :: rest =>
       st'.regs 20 = 1 ∧ (st'.regs 21, st'.regs 22) = p ∧
       remPairs G N Q st0 st' = rest) ∧
    s ≤ 85 * max 1 N + 100 ∧
    m ≤ max (G.numVerts * K + 1)
        (max (G.numVerts + 1) (max (G.numEdges + 1) (max (N + 1) (max Q (max K 35))))) := by
  have hseq : ∀ a b s, (RAMProg.seq a b).exec inp s =
      let r1 := a.exec inp s; let r2 := b.exec inp r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
  have hassign : ∀ d e s, (RAMProg.assign d e).exec inp s =
      let v := e.eval inp s.regs
      (s.setReg d v, 1 + e.ops, e.maxVal inp s.regs) := fun _ _ _ ↦ rfl
  let stA0 := st.setReg 20 0
  have hInv0 : PacedEnumInv G N Q K ℓ sorted st0 stA0 :=
    { hData := h.hData, hr0 := by simp [stA0, h.hr0], hr3 := by simp [stA0, h.hr3],
      hr4 := by simp [stA0, h.hr4], hr5 := by simp [stA0, h.hr5], hr6 := by simp [stA0, h.hr6],
      hr7 := by simp [stA0, h.hr7], hr8 := by simp [stA0, h.hr8],
      hRO := fun b h28 h29 h30 h31 a ↦ h.hRO b h28 h29 h30 h31 a,
      hCurU := by simp [stA0, h.hCurU], hMode := by simp [stA0, h.hMode],
      hStampsLe := fun v hv ↦ by simpa [stA0] using h.hStampsLe v hv,
      hTLe := fun y hy ↦ by simpa [stA0] using h.hTLe y hy,
      hInZLe := fun y hy ↦ by simpa [stA0] using h.hInZLe y hy,
      hMode1 := fun h1 ↦ by simpa [stA0] using h.hMode1 (by simpa [stA0] using h1),
      hMode2 := fun h2 ↦ by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.hMode2 (by simpa [stA0] using h2)
        refine ⟨by simpa [stA0] using a1, by simpa [stA0] using a2, by simpa [stA0] using a3,
          by simpa [stA0] using a4, by simpa [stA0] using a5,
          { hQ := a6.hQ, hV := a6.hV, hcurU := a6.hcurU,
            hr3 := by simp [stA0, a6.hr3], hr4 := by simp [stA0, a6.hr4],
            hr9 := by simp [stA0], hGoff := a6.hGoff, hGdst := a6.hGdst,
            hHeadLe := by simp [stA0, a6.hHeadLe], hTailPos := by simp [stA0, a6.hTailPos],
            hTailLe := by simp [stA0, a6.hTailLe], hq0 := a6.hq0,
            hqLt := fun i hi ↦ a6.hqLt i (by simpa [stA0] using hi),
            hqInj := fun i j hi hj heq ↦ a6.hqInj i j (by simpa [stA0] using hi)
              (by simpa [stA0] using hj) heq,
            hVisIff := fun v hv ↦ by simpa [stA0] using a6.hVisIff v hv,
            hVisLe := a6.hVisLe, hReach := fun i hi ↦ a6.hReach i (by simpa [stA0] using hi),
            hTIff := a6.hTIff, hTLe := a6.hTLe,
            hCurActive := by simpa [stA0] using a6.hCurActive,
            hDoneEdges := fun i hi ↦ a6.hDoneEdges i (by simpa [stA0] using hi) },
          by simpa [stA0, bfsWork_eq] using a7, by simpa [stA0] using a8⟩,
      hMode3 := fun h3 ↦ by simpa [stA0] using h.hMode3 (by simpa [stA0] using h3) }
  have hrem_A0 : remPairs G N Q st0 stA0 = remPairs G N Q st0 st := by simp [remPairs_eq, stA0]
  have hA := pacedStageA_spec G N Q K ℓ sorted inp st0 stA0 hInv0 (by simp [stA0])
  rcases hrA : pacedStageAProg.exec inp stA0 with ⟨st1, sA, mA⟩
  rw [hrA] at hA; dsimp only at hA
  obtain ⟨hInv1, h1_20, hA_nop, hA_m3, hsA, hmA⟩ := hA
  rcases hrB : pacedStageBProg.exec inp st1 with ⟨st2, sB, mB⟩
  obtain ⟨hInv2, h2_20, hB_nop, hB_m0, hsB, hmB⟩ :=
    pacedStageB_spec G N Q K ℓ sorted inp st0 st1 hInv1 h1_20 st2 sB mB hrB
  rcases hrC : pacedStageCProg.exec inp st2 with ⟨st3, sC, mC⟩
  obtain ⟨hInv3, h3_20, hC_nop, hC_m1, hsC, hmC⟩ :=
    pacedStageC_spec G N Q K ℓ sorted inp st0 st2 hInv2 (by rwa [h2_20]) st3 sC mC hrC
  rcases hrD : pacedStageDProg.exec inp st3 with ⟨st4, sD, mD⟩
  obtain ⟨hInv4, _, hD_nop, hD_m2, hsD, hmD⟩ :=
    pacedStageD_spec G N Q K ℓ sorted inp st0 st3 hInv3 h3_20 st4 sD mD hrD
  have hrun : pacedBFSNext.exec inp st =
      (st4, 1 + (sA + (sB + (sC + sD))), max 0 (max mA (max mB (max mC mD)))) := by
    dsimp only [pacedBFSNext_eq, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
    rw [hseq, hassign]; dsimp [-ne_eq, -RAMProg.exec_seq]
    rw [show st.setReg 20 0 = stA0 from rfl, hseq, hrA]; dsimp only
    rw [hseq, hrB]; dsimp only
    rw [hseq, hrC]; dsimp only
    rw [hrD]
  have hEq : (st', s, m) =
      (st4, 1 + (sA + (sB + (sC + sD))), max 0 (max mA (max mB (max mC mD)))) :=
    hres.symm.trans hrun
  obtain ⟨hst4, rfl, rfl⟩ : st' = st4 ∧ s = 1 + (sA + (sB + (sC + sD))) ∧
      m = max 0 (max mA (max mB (max mC mD))) :=
    ⟨congrArg Prod.fst hEq, congrArg (fun p ↦ p.2.1) hEq, congrArg (fun p ↦ p.2.2) hEq⟩
  rw [hst4]
  let M := max (G.numVerts * K + 1)
    (max (G.numVerts + 1) (max (G.numEdges + 1) (max (N + 1) (max Q (max K 35)))))
  have hVK : G.numVerts * K + 1 ≤ M := le_max_left _ _
  have hV : G.numVerts + 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hN : N + 1 ≤ M := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hQ : Q ≤ M := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have hK : K ≤ M := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have h35 : 35 ≤ M := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have hmA' : mA ≤ M := hmA.trans (max_le hN h35)
  have hmB' : mB ≤ M := hmB.trans (max_le hVK (max_le hV (max_le hN (max_le hQ (max_le hK h35)))))
  have hmC' : mC ≤ M := hmC.trans (max_le hVK (max_le hN (max_le hK h35)))
  refine ⟨hInv4, ?_, by have : N ≤ max 1 N := le_max_right 1 N; omega,
    max_le (Nat.zero_le _) (max_le hmA' (max_le hmB' (max_le hmC' hmD)))⟩
  -- Analyze the 4 modes cleanly!
  have hfinish_after_A : ∀ (heq : st1.regs 20 = 1), st4 = st1 := fun heq ↦ by
    have h2 : st2 = st1 := hB_nop (by omega)
    have h3 : st3 = st2 := hC_nop (by rw [h2]; omega)
    have h4 : st4 = st3 := hD_nop (by rw [h3, h2]; omega)
    rw [h4, h3, h2]
  have hfinish_from_B : st1.regs 20 = 0 → st1.regs 10 = 0 →
      remPairs G N Q st0 st1 = remPairs G N Q st0 st →
      match remPairs G N Q st0 st with
      | [] => st4.regs 20 = 0
      | p :: rest => st4.regs 20 = 1 ∧ (st4.regs 21, st4.regs 22) = p ∧
          remPairs G N Q st0 st4 = rest := by
    intro h120 h110 hrem1
    obtain ⟨hrem2, hmode2⟩ := hB_m0 h120 h110
    rcases hmode2 with ⟨h2m0, h2uN⟩ | h2m1 | h2m2
    · have h3 : st3 = st2 := hC_nop (by omega)
      have h4 : st4 = st3 := hD_nop (by rw [h3]; omega)
      have hnil : remPairs G N Q st0 st2 = [] := by
        simp [remPairs_eq, h2m0, h2uN, allPairsFrom_eq]
      rw [← hrem1, ← hrem2, hnil, h4, h3, h2_20, h120]
    · obtain ⟨h320, hrem3⟩ := hC_m1 (by omega) h2m1
      have h4 : st4 = st3 := hD_nop (by omega)
      rw [← hrem1, ← hrem2, hrem3, h4]
      exact ⟨h320, rfl, rfl⟩
    · have h3 : st3 = st2 := hC_nop (by omega)
      obtain ⟨h420, hrem4⟩ := hD_m2 (by rw [h3, h2_20, h120]) (by rw [h3, h2m2])
      rw [← hrem1, ← hrem2, ← h3, hrem4]
      exact ⟨h420, rfl, rfl⟩
  have hm := h.hMode
  by_cases hm3 : st.regs 10 = 3
  · have hA3 := hA_m3 (by simp [stA0, hm3])
    simp only [stA0, RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 20),
      RAMState.setReg_regs_ne _ (by decide : (19 : ℕ) ≠ 20)] at hA3
    cases htail : rowTailFrom G N Q st0 (st.regs 9) (st.regs 19) with
    | nil =>
      rw [htail] at hA3
      obtain ⟨h120, h110, h19⟩ := hA3
      have hrem1 : remPairs G N Q st0 st1 = remPairs G N Q st0 st := by
        simp only [remPairs_eq, hm3, h110, h19, show (3 : ℕ) ≠ 0 by decide,
          show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, htail,
          List.map_nil, List.nil_append]
      exact hfinish_from_B h120 h110 hrem1
    | cons y rest =>
      rw [htail] at hA3
      obtain ⟨h120, h121, h122, hrem1⟩ := hA3
      rw [hrem_A0] at hrem1
      have h4eq := hfinish_after_A h120
      rw [hrem1, h4eq, h120, h121, h122]
      exact ⟨rfl, rfl, rfl⟩
  · have h1eq : st1 = stA0 := hA_nop (by simp [stA0, hm3])
    by_cases hm0 : st.regs 10 = 0
    · exact hfinish_from_B (by simp [h1eq, stA0]) (by simp [h1eq, stA0, hm0])
        (by rw [h1eq, hrem_A0])
    · have h2eq : st2 = st1 := hB_nop (by simp [h1eq, stA0, hm0])
      by_cases hm1 : st.regs 10 = 1
      · obtain ⟨h320, hrem3⟩ := hC_m1 (by simp [h2eq, h1eq, stA0]) (by simp [h2eq, h1eq, stA0, hm1])
        have h4eq : st4 = st3 := hD_nop (by omega)
        rw [h2eq, h1eq, hrem_A0] at hrem3
        rw [hrem3, h4eq]
        exact ⟨h320, rfl, rfl⟩
      · have hm2 : st.regs 10 = 2 := by omega
        have h3eq : st3 = st2 := hC_nop (by simp [h2eq, h1eq, stA0, hm2])
        obtain ⟨h420, hrem4⟩ := hD_m2 (by simp [h3eq, h2eq, h1eq, stA0])
          (by simp [h3eq, h2eq, h1eq, stA0, hm2])
        rw [h3eq, h2eq, h1eq, hrem_A0] at hrem4
        rw [hrem4]
        exact ⟨h420, rfl, rfl⟩
/-- Complete trace theorem for `pacedBFSNext`: from any initial state satisfying `PacedEnumInv`,
running `runTrace` with `fuel = (remPairs st0 st).length + 1` outputs `remPairs st0 st` exactly,
terminates (`done = true`), has delay `≤ 85 * max 1 N + 101`, and respects the word bound. -/
theorem pacedBFSNext_runTrace (E : RAMEnumerator)
    (hnext : E.next = pacedBFSNext) (hhas : E.hasItemReg = 20)
    (hfst : E.outFstReg = 21) (hsnd : E.outSndReg = 22)
    (G : CSRGraph) (N Q K ℓ : ℕ) (sorted : Bool) (inp : RAMInput) (st0 : RAMState)
    (W_next : ℕ)
    (hW_next : max (G.numVerts * K + 1)
        (max (G.numVerts + 1) (max (G.numEdges + 1) (max (N + 1) (max Q (max K 35))))) ≤ W_next) :
    ∀ (fuel t0 : ℕ) (st : RAMState),
      PacedEnumInv G N Q K ℓ sorted st0 st →
      (remPairs G N Q st0 st).length < fuel →
      W_next ≤ (inp.baseBound + t0 + 2) ^ E.wExp →
      let (items, dMax, mTrace, done) := E.runTrace inp fuel st
      items = remPairs G N Q st0 st ∧
      done = true ∧
      dMax ≤ 85 * max 1 N + 101 ∧
      mTrace ≤ W_next ∧
      E.TraceWordBounded inp fuel t0 st := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hlt _; omega
  | succ fuel ih =>
    intro t0 st hInv hlt hW_t0
    rcases hr : pacedBFSNext.exec inp st with ⟨st1, s1, m1⟩
    have hstep := pacedBFSNext_spec G N Q K ℓ sorted inp st0 st hInv st1 s1 m1 hr
    obtain ⟨hInv1, hmatch, hs1, hm1⟩ := hstep
    simp only [RAMEnumerator.runTrace_succ,
      RAMEnumerator.TraceWordBounded_succ]
    rw [hnext, hr, hhas, hfst, hsnd]; dsimp only
    have hm1_W : m1 ≤ W_next := hm1.trans hW_next
    have hm1_wb : m1 ≤ (inp.baseBound + (t0 + 1 + s1) + 2) ^ E.wExp :=
      hm1_W.trans (hW_t0.trans (Nat.pow_le_pow_left (by omega) E.wExp))
    cases hrem : remPairs G N Q st0 st with
    | nil =>
      rw [hrem] at hmatch
      simp only [hmatch, ↓reduceIte]
      exact ⟨trivial, trivial, by omega, hm1_W, hm1_wb, Or.inl trivial⟩
    | cons p rest =>
      rw [hrem] at hmatch hlt
      obtain ⟨h20, hp, hrem1⟩ := hmatch
      simp only [h20, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      have hih := ih (t0 + 1 + s1) st1 hInv1 (by rw [hrem1]; simp at hlt; omega)
        (hW_t0.trans (Nat.pow_le_pow_left (by omega) E.wExp))
      rcases hrt : E.runTrace inp fuel st1 with ⟨it', d', m', dn'⟩
      rw [hrt] at hih; dsimp only at hih ⊢
      obtain ⟨hit', hdn', hd', hm', htwb'⟩ := hih
      exact ⟨by rw [hp, hit', hrem1], hdn', max_le (by omega) hd', max_le hm1_W hm',
        hm1_wb, Or.inr htwb'⟩
end
end Papers.arxiv_2101_01945
