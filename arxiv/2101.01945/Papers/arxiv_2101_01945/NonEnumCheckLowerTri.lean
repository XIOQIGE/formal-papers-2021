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


public import Papers.arxiv_2101_01945.NonEnumCheckLowerTriPrep

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Papers.arxiv_2101_01945

public section

/-! ### 4. Reduction Wrapper Specification & Theorem 5.6 -/

theorem triangleToBooleWrap_spec (M : WordRAM)
    (hM : M.Decides (encodeDBQuery (Sym := Fin 2)) rpqBoolePred) :
    (triangleToBooleWrap M).Decides encodeTriangle TriangleInst.HasTriangle ∧
    (∀ G : TriangleInst, G.n = 0 →
      (triangleToBooleWrap M).time (encodeTriangle G) = 4) ∧
    ∀ (G : TriangleInst) (hn : 1 ≤ G.n),
      (triangleToBooleWrap M).time (encodeTriangle G) ≤
        3 * M.time (encodeDBQuery (triDB G hn, triQuery G.n)) +
          80 * G.n * G.n + 150 * G.n + 130 := by
  set M0 := triangleToBooleCore M
  have hreset : ∀ N, (RAMState.init.setReg 0 N).setReg 0 0 = RAMState.init := fun N ↦ by
    dsimp only [RAMState.init_eq, RAMState.setReg_eq]
    congr 1; funext x; by_cases hx : x = 0 <;> simp [hx]
  have hreset0 : RAMState.init.setReg 0 0 = RAMState.init := by
    dsimp only [RAMState.init_eq, RAMState.setReg_eq]
    congr 1; funext x; by_cases hx : x = 0 <;> simp [hx]
  have hstep : ∀ (inp : RAMInput) (p : RAMProg),
      (RAMProg.seq (.readIn 0 0 (.lit 0))
        (.ite (.reg 0) (.seq (.assign 0 (.lit 0)) p)
          (.assign (M0.outLenReg 0) (.lit 1)))).exec inp .init =
      let n := inp.read 0 0
      let s1 := RAMState.init.setReg 0 n
      if n ≠ 0 then
        let r := p.exec inp (s1.setReg 0 0)
        (r.1, 3 + r.2.1, max (max 0 n) (max n (max 0 r.2.2)))
      else
        (s1.setReg (M0.outLenReg 0) 1, 3, max (max 0 n) (max n 1)) := by
    intro inp p
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setReg_regs_self, ne_eq]
    by_cases h : inp.read 0 0 = 0
    · simp only [h, not_true_eq_false, ↓reduceIte]
    · simp only [h, not_false_eq_true, ↓reduceIte]
      rcases p.exec inp ((RAMState.init.setReg 0 (inp.read 0 0)).setReg 0 0) with ⟨a, b, c⟩
      exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
  have hrun_pos : ∀ (G : TriangleInst), G.n ≠ 0 →
      let inp := encodeTriangle G
      (triangleToBooleWrap M).runInit inp =
        let r := M0.runInit inp
        (r.1, 3 + r.2.1, max (max 0 G.n) (max G.n (max 0 r.2.2))) := by
    intro G hn0
    set inp := encodeTriangle G
    dsimp only [WordRAM.runInit_eq, triangleToBooleWrap_wExp, triangleToBooleWrap_outBanks,
      triangleToBooleWrap_outLenReg, triangleToBooleWrap_outBank, triangleToBooleWrap_prog]
    rw [hstep, encodeTriangle_read_0 G]
    dsimp only
    simp only [ne_eq, hn0, not_false_eq_true, ↓reduceIte, hreset, M0]
  have hrun_zero : ∀ (G : TriangleInst), G.n = 0 →
      let inp := encodeTriangle G
      (triangleToBooleWrap M).runInit inp =
        (RAMState.init.setReg (M0.outLenReg 0) 1, 3, 1) := by
    intro G hn0
    set inp := encodeTriangle G
    dsimp only [WordRAM.runInit_eq, triangleToBooleWrap_wExp, triangleToBooleWrap_outBanks,
      triangleToBooleWrap_outLenReg, triangleToBooleWrap_outBank, triangleToBooleWrap_prog]
    rw [hstep, encodeTriangle_read_0 G, hn0]
    dsimp only
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, hreset0, Nat.max_zero, Nat.zero_max]
  have hcore : ∀ (G : TriangleInst) (hn : 1 ≤ G.n),
      M0.WordBounded (encodeTriangle G) ∧
      (M0.evalRaw (encodeTriangle G)).bankLen 0 = 1 ∧
      ((M0.evalRaw (encodeTriangle G)).read 0 0 = 1 ↔ G.HasTriangle) ∧
      M0.time (encodeTriangle G) ≤
        3 * M.time (encodeDBQuery (triDB G hn, triQuery G.n)) +
          80 * G.n * G.n + 150 * G.n + 122 := by
    intro G hn
    have hp := triDBPrep_spec G hn
    dsimp only at hp
    rcases hpexec : triDBPrep.exec (encodeTriangle G) .init with ⟨stP, sP, mP⟩
    rw [hpexec] at hp; dsimp only at hp
    rcases hp with ⟨hreg, hmem, hlen, hdat, hblt, hbbd, hsP, hmP, hbd2⟩
    have hMinst := hM (triDB G hn, triQuery G.n)
    have hcomp := WordRAM.composeReduce_spec triDBPrep 40 39 (by omega) triLenReg triBankReg
      (fun b ↦ by dsimp only [triLenReg_eq]; split_ifs <;> omega)
      (fun b ↦ by dsimp only [triBankReg_eq]; split_ifs <;> omega)
      (fun b ↦ by dsimp only [triLenReg_eq]; split_ifs <;> omega)
      (fun b ↦ by dsimp only [triBankReg_eq]; split_ifs <;> omega)
      3 M (encodeTriangle G) (encodeDBQuery (triDB G hn, triQuery G.n))
      (by rw [hpexec]; exact hreg) (by rw [hpexec]; exact hmem)
      (by rw [hpexec]; exact hlen) (by rw [hpexec]; exact hdat)
      (by rw [hpexec]; exact hblt) (by rw [hpexec]; exact hbbd)
      hMinst.1 (by rw [hpexec]; exact hmP) (by rw [hpexec]; exact hbd2)
    rcases hcomp with ⟨heval, htime, hwb⟩
    rw [hpexec] at htime; dsimp only at htime
    refine ⟨hwb, by dsimp only [M0, triangleToBooleCore_eq]; rw [heval]; exact hMinst.2.1,
      by dsimp only [M0, triangleToBooleCore_eq]; rw [heval, hMinst.2.2, triDB_boole_iff G hn], ?_⟩
    dsimp only [M0, triangleToBooleCore_eq] at htime ⊢; omega
  refine ⟨fun G ↦ ?_, fun G hn0 ↦ ?_, fun G hn ↦ ?_⟩
  · set inp := encodeTriangle G
    by_cases hn0 : G.n = 0
    · have hr := hrun_zero G hn0
      dsimp only at hr
      refine ⟨?_, ?_, ?_⟩
      · rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.time_eq, hr]; dsimp only
        exact Nat.one_le_pow _ _ (by omega)
      · rw [WordRAM.evalRaw_eq, hr]; simp [triangleToBooleWrap_outBanks,
          triangleToBooleWrap_outLenReg, triangleToBooleWrap_outBank,
          M0]
      · rw [WordRAM.evalRaw_eq, hr]
        simp only [triangleToBooleWrap_outBanks,
          triangleToBooleWrap_outLenReg, triangleToBooleWrap_outBank,
          M0, RAMInput.read_eq, RAMState.setReg_regs_self, RAMState.setReg_mem,
          RAMState.init_eq, Nat.zero_lt_one, and_self, ↓reduceIte, zero_ne_one, false_iff]
        rintro ⟨i, _⟩; have := i.isLt; omega
    · have hn : 1 ≤ G.n := by omega
      have hr := hrun_pos G hn0; dsimp only at hr
      rcases hm0 : M0.runInit inp with ⟨stM, sM, mM⟩
      rw [hm0] at hr; dsimp only at hr
      have hc := hcore G hn
      have hM0_out : 0 < M0.outBanks := by
        have hbl := hc.2.1
        by_contra h0
        simp only [WordRAM.evalRaw_eq, RAMInput.bankLen_eq, h0, ↓reduceIte] at hbl
        omega
      have hbl0 : ((triangleToBooleWrap M).evalRaw inp).bankLen 0 = (M0.evalRaw inp).bankLen 0 := by
        rw [WordRAM.evalRaw_eq, WordRAM.evalRaw_eq, hr, hm0]
        simp [triangleToBooleWrap_outBanks,
          triangleToBooleWrap_outLenReg, triangleToBooleWrap_outBank,
          M0, hM0_out]
      have hr00 : ((triangleToBooleWrap M).evalRaw inp).read 0 0 = (M0.evalRaw inp).read 0 0 := by
        rw [WordRAM.evalRaw_eq, WordRAM.evalRaw_eq, hr, hm0]
        simp [triangleToBooleWrap_outBanks,
          triangleToBooleWrap_outLenReg, triangleToBooleWrap_outBank,
          M0, RAMInput.read_eq, hM0_out]
      refine ⟨?_, by rw [hbl0]; exact hc.2.1, by rw [hr00]; exact hc.2.2.1⟩
      rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.time_eq, hr]; dsimp only
      have hwb0 := hc.1
      rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.time_eq, hm0] at hwb0
      dsimp only at hwb0
      have hn_bd : G.n ≤ inp.baseBound := by
        rw [← encodeTriangle_read_0 G]; exact inp.read_le_baseBound 0 0
      set Z' := inp.baseBound + (1 + (3 + sM)) + 2
      have hmono : (inp.baseBound + (1 + sM) + 2) ^ M0.wExp ≤
          Z' ^ (triangleToBooleWrap M).wExp := Nat.pow_le_pow_left (by omega) _
      have hwExp_pos : (triangleToBooleWrap M).wExp ≠ 0 := by
        have := (triangleToBooleWrap M).hwExp; omega
      have hn_pow : G.n ≤ Z' ^ (triangleToBooleWrap M).wExp :=
        (by omega : G.n ≤ Z').trans (Nat.le_self_pow hwExp_pos Z')
      exact max_le (max_le (Nat.zero_le _) hn_pow)
        (max_le hn_pow (max_le (Nat.zero_le _) (hwb0.trans hmono)))
  · have hr := hrun_zero G hn0; dsimp only at hr
    rw [WordRAM.time_eq, hr]; rfl
  · have hr := hrun_pos G (by omega); dsimp only at hr
    have hc := (hcore G hn).2.2.2
    rw [WordRAM.time_eq, hr]; dsimp only; rw [WordRAM.time_eq] at hc; omega

private theorem ccCheckLowerTriangle_boole (𝒞 : Set WordRAM)
    (hClosedBMM : ∀ T ∈ 𝒞, bmmOfTriangle T ∈ 𝒞)
    (hClosedTriOfBMM : ∀ M ∈ 𝒞, triangleOfBMM M ∈ 𝒞)
    (hClosedTri : ∀ M ∈ 𝒞, triangleToBooleWrap M ∈ 𝒞)
    (ε : ℝ) (hε : 0 < ε)
    (hAlg : ∃ M ∈ 𝒞, M.Decides (encodeDBQuery (Sym := Fin 2)) rpqBoolePred ∧
      M.RunsInTime (encodeDBQuery (Sym := Fin 2))
        (fun p ↦ (p.1.numVerts : ℝ) ^ (3 - ε) + (p.2.size : ℝ) ^ (3 - ε))) :
    ¬ ComBMMHypothesis 𝒞 := by
  rcases hAlg with ⟨M, hM_mem, hM_dec, C, hC_pos, hM_time⟩
  intro hBMM
  have hTri : TriangleHypothesis 𝒞 := (combBMM_iff_triangle 𝒞 hClosedTriOfBMM hClosedBMM).mp hBMM
  let δ : ℝ := min 1 ε
  have hδ_pos : 0 < δ := lt_min zero_lt_one hε
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_leε : δ ≤ ε := min_le_right _ _
  obtain ⟨hW_dec, hW_zero, hW_time⟩ := triangleToBooleWrap_spec M hM_dec
  apply hTri δ hδ_pos
  refine ⟨triangleToBooleWrap M, hClosedTri M hM_mem, hW_dec,
    3 * C * (8 ^ (3 : ℕ) + 25 ^ (3 : ℕ)) + 370, by positivity, fun G ↦ ?_⟩
  dsimp only
  by_cases hn0 : G.n = 0
  · rw [hW_zero G hn0]
    have h1 : (1 : ℝ) ≤ max 1 ((G.n : ℝ) ^ (3 - δ)) := le_max_left _ _
    have hc0 : (0 : ℝ) ≤ 3 * C * (8 ^ (3 : ℕ) + 25 ^ (3 : ℕ)) := by positivity
    push_cast; nlinarith
  · have hn : 1 ≤ G.n := by omega
    have hn_ge1 : (1 : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast hn
    have htR : ((triangleToBooleWrap M).time (encodeTriangle G) : ℝ) ≤
        3 * (M.time (encodeDBQuery (triDB G hn, triQuery G.n)) : ℝ) +
        80 * (G.n : ℝ) * (G.n : ℝ) + 150 * (G.n : ℝ) + 130 := by exact_mod_cast hW_time G hn
    have hMt := hM_time (triDB G hn, triQuery G.n)
    dsimp only at hMt
    have hN_le : ((triDB G hn).numVerts : ℝ) ≤ 8 * (G.n : ℝ) := by
      have : (triDB G hn).numVerts ≤ 8 * G.n := by simp [triDB_numVerts]; omega
      exact_mod_cast this
    have hq_le : ((triQuery G.n).size : ℝ) ≤ 25 * (G.n : ℝ) := by
      have : (triQuery G.n).size ≤ 25 * G.n := by rw [triQuery_size]; omega
      exact_mod_cast this
    have hexp_nn : (0 : ℝ) ≤ 3 - δ := by linarith
    have hexp_le : 3 - ε ≤ 3 - δ := by linarith
    have hN_pow : ((triDB G hn).numVerts : ℝ) ^ (3 - ε) ≤
        (8 : ℝ) ^ (3 : ℕ) * (G.n : ℝ) ^ (3 - δ) := by
      have hN_ge1 : (1 : ℝ) ≤ ((triDB G hn).numVerts : ℝ) := by
        have : 1 ≤ (triDB G hn).numVerts := by simp [triDB_numVerts]
        exact_mod_cast this
      calc ((triDB G hn).numVerts : ℝ) ^ (3 - ε)
          ≤ ((triDB G hn).numVerts : ℝ) ^ (3 - δ) :=
            Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp_le
        _ ≤ (8 * (G.n : ℝ)) ^ (3 - δ) := Real.rpow_le_rpow (by linarith) hN_le hexp_nn
        _ = (8 : ℝ) ^ (3 - δ) * (G.n : ℝ) ^ (3 - δ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (8 : ℝ) ^ (3 : ℕ) * (G.n : ℝ) ^ (3 - δ) := by
            have h8 : (8 : ℝ) ^ (3 - δ) ≤ (8 : ℝ) ^ (3 : ℕ) := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
            exact mul_le_mul_of_nonneg_right h8 (by positivity)
    have hq_pow : ((triQuery G.n).size : ℝ) ^ (3 - ε) ≤
        (25 : ℝ) ^ (3 : ℕ) * (G.n : ℝ) ^ (3 - δ) := by
      have hq_ge1 : (1 : ℝ) ≤ ((triQuery G.n).size : ℝ) := by
        have : 1 ≤ (triQuery G.n).size := by rw [triQuery_size]; omega
        exact_mod_cast this
      calc ((triQuery G.n).size : ℝ) ^ (3 - ε)
          ≤ ((triQuery G.n).size : ℝ) ^ (3 - δ) := Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp_le
        _ ≤ (25 * (G.n : ℝ)) ^ (3 - δ) := Real.rpow_le_rpow (by linarith) hq_le hexp_nn
        _ = (25 : ℝ) ^ (3 - δ) * (G.n : ℝ) ^ (3 - δ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (25 : ℝ) ^ (3 : ℕ) * (G.n : ℝ) ^ (3 - δ) := by
            have h25 : (25 : ℝ) ^ (3 - δ) ≤ (25 : ℝ) ^ (3 : ℕ) := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
            exact mul_le_mul_of_nonneg_right h25 (by positivity)
    have hpow_ge1 : (1 : ℝ) ≤ (G.n : ℝ) ^ (3 - δ) := Real.one_le_rpow hn_ge1 hexp_nn
    have hsq_le : (G.n : ℝ) * (G.n : ℝ) ≤ (G.n : ℝ) ^ (3 - δ) := by
      calc (G.n : ℝ) * (G.n : ℝ) = (G.n : ℝ) ^ (2 : ℝ) := by
            rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq]
        _ ≤ (G.n : ℝ) ^ (3 - δ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have hn_le_sq : (G.n : ℝ) ≤ (G.n : ℝ) ^ (3 - δ) := by nlinarith
    have hmax_M : max 1 (((triDB G hn).numVerts : ℝ) ^ (3 - ε) +
        ((triQuery G.n).size : ℝ) ^ (3 - ε)) ≤
        ((8 : ℝ) ^ (3 : ℕ) + (25 : ℝ) ^ (3 : ℕ)) * (G.n : ℝ) ^ (3 - δ) := by
      refine max_le ?_ (by linarith)
      have h1 : (1 : ℝ) ≤ (8 : ℝ) ^ (3 : ℕ) + (25 : ℝ) ^ (3 : ℕ) := by norm_num
      nlinarith
    have hmax_G : (G.n : ℝ) ^ (3 - δ) ≤ max 1 ((G.n : ℝ) ^ (3 - δ)) := le_max_right _ _
    nlinarith

private theorem tri_graph_size_le_sq (D : AdjGraphDB (Fin 2)) :
    D.toGraphDB.graph.size ≤ D.numVerts * D.numVerts * 2 + D.numVerts := by
  have hE_le : D.toGraphDB.edges.card ≤ D.numVerts * D.numVerts * 2 := by
    have hsub : D.toGraphDB.edges ⊆
        (Finset.univ : Finset (Fin D.numVerts)) ×ˢ
        ((Finset.univ : Finset (Fin 2)).image some ×ˢ (Finset.univ : Finset (Fin D.numVerts))) := by
      intro ⟨u, x, v⟩ hmem
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_image, true_and]
      refine ⟨?_, trivial⟩
      cases x with
      | none => exact False.elim (D.toGraphDB.no_eps u v hmem)
      | some a => exact ⟨a, rfl⟩
    calc D.toGraphDB.edges.card
        ≤ ((Finset.univ : Finset (Fin D.numVerts)) ×ˢ
            ((Finset.univ : Finset (Fin 2)).image some ×ˢ
              (Finset.univ : Finset (Fin D.numVerts)))).card := Finset.card_le_card hsub
      _ ≤ D.numVerts * (2 * D.numVerts) := by
          rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]
          have himg : ((Finset.univ : Finset (Fin 2)).image (some : Fin 2 →
            Option (Fin 2))).card ≤ 2 :=
            Finset.card_image_le.trans (by simp)
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ himg)
      _ = D.numVerts * D.numVerts * 2 := by ring
  have hv : D.toGraphDB.verts.card = D.numVerts := by
    simp [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq, GraphDB.verts_eq]
  simp only [SigmaGraph.size_eq, GraphDB.verts_eq, GraphDB.edges_eq] at hv hE_le ⊢
  exact max_le (by omega) (by omega)

private theorem booleToCheck_time_cube (M : WordRAM) (ε C : ℝ) (hε : 0 < ε) (hC_pos : 0 < C)
    (hM_dec : M.Decides (encodeTestInst (Sym := Option (Fin 2))) rpqTestPred)
    (hM_time : M.RunsInTime (encodeTestInst (Sym := Option (Fin 2)))
      (fun p ↦ (p.1.numVerts : ℝ) ^ (3 - ε) + (p.2.1.size : ℝ) ^ (3 - ε)))
    (hM_timeC : ∀ p, (M.time (encodeTestInst (Sym := Option (Fin 2)) p) : ℝ) ≤
      C * max 1 ((p.1.numVerts : ℝ) ^ (3 - ε) + (p.2.1.size : ℝ) ^ (3 - ε))) :
    let δ : ℝ := min 1 ε
    (booleToCheckWrap M).Decides (encodeDBQuery (Sym := Fin 2)) rpqBoolePred ∧
    (booleToCheckWrap M).RunsInTime (encodeDBQuery (Sym := Fin 2))
      (fun p ↦ (p.1.numVerts : ℝ) ^ (3 - δ) + (p.2.size : ℝ) ^ (3 - δ)) := by
  let _ := hM_time
  intro δ
  have hδ_pos : 0 < δ := lt_min zero_lt_one hε
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_leε : δ ≤ ε := min_le_right _ _
  obtain ⟨hB_dec, hB_red⟩ := booleToCheckReduction (Sym := Fin 2) M hM_dec
  refine ⟨hB_dec, 3 * C * (3 ^ (3 : ℕ) + 9 ^ (3 : ℕ)) + 700, by positivity, fun ⟨D, q⟩ ↦ ?_⟩
  dsimp only
  obtain ⟨_, hq', htime⟩ := hB_red D q
  have hMt := hM_timeC (booleToCheckDB D, wrapHashRE q, D.numVerts, D.numVerts + 1)
  have hD'_N : (booleToCheckDB D).numVerts = D.numVerts + 2 := rfl
  have hD_sz := tri_graph_size_le_sq D
  have hq_ge1 : 1 ≤ q.size := by cases q <;> simp <;> omega
  have hq_ge1R : (1 : ℝ) ≤ (q.size : ℝ) := by exact_mod_cast hq_ge1
  have hexp_nn : (0 : ℝ) ≤ 3 - δ := by linarith
  have hexp_le : 3 - ε ≤ 3 - δ := by linarith
  have hN_pow : ((booleToCheckDB D).numVerts : ℝ) ^ (3 - ε) ≤
      (3 : ℝ) ^ (3 : ℕ) * max 1 ((D.numVerts : ℝ) ^ (3 - δ)) := by
    by_cases hN0 : D.numVerts = 0
    · rw [hD'_N, hN0]; simp only [zero_add, Nat.cast_ofNat]
      have h1 : (2 : ℝ) ^ (3 - ε) ≤ (3 : ℝ) ^ (3 : ℕ) := by
        calc (2 : ℝ) ^ (3 - ε) ≤ (2 : ℝ) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ ≤ (3 : ℝ) ^ (3 : ℕ) := by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      exact h1.trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
    · have hN1 : (1 : ℝ) ≤ (D.numVerts : ℝ) := by exact_mod_cast (by omega : 1 ≤ D.numVerts)
      have hN'1 : (1 : ℝ) ≤ ((booleToCheckDB D).numVerts : ℝ) := by
        rw [hD'_N]; push_cast; linarith
      have hN'_le : ((booleToCheckDB D).numVerts : ℝ) ≤ 3 * (D.numVerts : ℝ) := by
        rw [hD'_N]; push_cast; linarith
      calc ((booleToCheckDB D).numVerts : ℝ) ^ (3 - ε)
          ≤ ((booleToCheckDB D).numVerts : ℝ) ^ (3 - δ) :=
            Real.rpow_le_rpow_of_exponent_le hN'1 hexp_le
        _ ≤ (3 * (D.numVerts : ℝ)) ^ (3 - δ) :=
            Real.rpow_le_rpow (by linarith) hN'_le hexp_nn
        _ = (3 : ℝ) ^ (3 - δ) * (D.numVerts : ℝ) ^ (3 - δ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (3 : ℝ) ^ (3 : ℕ) * max 1 ((D.numVerts : ℝ) ^ (3 - δ)) := by
            have h3 : (3 : ℝ) ^ (3 - δ) ≤ (3 : ℝ) ^ (3 : ℕ) := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
            exact mul_le_mul h3 (le_max_right _ _) (by positivity) (by positivity)
  have hq_pow : ((wrapHashRE q).size : ℝ) ^ (3 - ε) ≤
      (9 : ℝ) ^ (3 : ℕ) * (q.size : ℝ) ^ (3 - δ) := by
    have hq'1 : (1 : ℝ) ≤ ((wrapHashRE q).size : ℝ) := by rw [hq']; push_cast; linarith
    have hq'_le : ((wrapHashRE q).size : ℝ) ≤ 9 * (q.size : ℝ) := by
      rw [hq']; push_cast; linarith
    calc ((wrapHashRE q).size : ℝ) ^ (3 - ε)
        ≤ ((wrapHashRE q).size : ℝ) ^ (3 - δ) :=
          Real.rpow_le_rpow_of_exponent_le hq'1 hexp_le
      _ ≤ (9 * (q.size : ℝ)) ^ (3 - δ) := Real.rpow_le_rpow (by linarith) hq'_le hexp_nn
      _ = (9 : ℝ) ^ (3 - δ) * (q.size : ℝ) ^ (3 - δ) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (9 : ℝ) ^ (3 : ℕ) * (q.size : ℝ) ^ (3 - δ) := by
          have h9 : (9 : ℝ) ^ (3 - δ) ≤ (9 : ℝ) ^ (3 : ℕ) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
          exact mul_le_mul_of_nonneg_right h9 (by positivity)
  set S := max 1 ((D.numVerts : ℝ) ^ (3 - δ) + (q.size : ℝ) ^ (3 - δ))
  have h1S : (1 : ℝ) ≤ S := le_max_left _ _
  have hN_nn : (0 : ℝ) ≤ (D.numVerts : ℝ) ^ (3 - δ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hq_nn : (0 : ℝ) ≤ (q.size : ℝ) ^ (3 - δ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hN_S : max 1 ((D.numVerts : ℝ) ^ (3 - δ)) ≤ S :=
    max_le h1S ((le_add_of_nonneg_right hq_nn).trans (le_max_right _ _))
  have hq_S : (q.size : ℝ) ^ (3 - δ) ≤ S :=
    (le_add_of_nonneg_left hN_nn).trans (le_max_right _ _)
  have hmax_tot : max 1 (((booleToCheckDB D).numVerts : ℝ) ^ (3 - ε) +
      ((wrapHashRE q).size : ℝ) ^ (3 - ε)) ≤ ((3 : ℝ) ^ (3 : ℕ) + (9 : ℝ) ^ (3 : ℕ)) * S := by
    refine max_le ?_ ?_
    · have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (3 : ℕ) + (9 : ℝ) ^ (3 : ℕ) := by norm_num
      exact one_le_mul_of_one_le_of_one_le h1 h1S
    · have h3p : (0 : ℝ) ≤ (3 : ℝ) ^ (3 : ℕ) := by norm_num
      have h9p : (0 : ℝ) ≤ (9 : ℝ) ^ (3 : ℕ) := by norm_num
      have ha : ((booleToCheckDB D).numVerts : ℝ) ^ (3 - ε) ≤ (3 : ℝ) ^ (3 : ℕ) * S :=
        hN_pow.trans (mul_le_mul_of_nonneg_left hN_S h3p)
      have hb : ((wrapHashRE q).size : ℝ) ^ (3 - ε) ≤ (9 : ℝ) ^ (3 : ℕ) * S :=
        hq_pow.trans (mul_le_mul_of_nonneg_left hq_S h9p)
      linarith
  have hM_bound : (M.time (encodeTestInst (booleToCheckDB D, wrapHashRE q, D.numVerts,
      D.numVerts + 1)) : ℝ) ≤ C * ((3 : ℝ) ^ (3 : ℕ) + (9 : ℝ) ^ (3 : ℕ)) * S := by
    calc (M.time (encodeTestInst (booleToCheckDB D, wrapHashRE q, D.numVerts,
          D.numVerts + 1)) : ℝ)
        ≤ C * max 1 (((booleToCheckDB D).numVerts : ℝ) ^ (3 - ε) +
            ((wrapHashRE q).size : ℝ) ^ (3 - ε)) := hMt
      _ ≤ C * (((3 : ℝ) ^ (3 : ℕ) + (9 : ℝ) ^ (3 : ℕ)) * S) :=
          mul_le_mul_of_nonneg_left hmax_tot hC_pos.le
      _ = C * ((3 : ℝ) ^ (3 : ℕ) + (9 : ℝ) ^ (3 : ℕ)) * S := by ring
  have htimeR : ((booleToCheckWrap M).time (encodeDBQuery (D, q)) : ℝ) ≤
      3 * (M.time (encodeTestInst (booleToCheckDB D, wrapHashRE q, D.numVerts,
        D.numVerts + 1)) : ℝ) +
      162 * (D.toGraphDB.graph.size : ℝ) + 10 * (q.size : ℝ) + 202 := by
    have hcard : Fintype.card (Fin 2) = 2 := by simp
    rw [hcard] at htime
    exact_mod_cast htime
  have hD_szR : (D.toGraphDB.graph.size : ℝ) ≤ 3 * max 1 ((D.numVerts : ℝ) ^ (3 - δ)) := by
    by_cases hN0 : D.numVerts = 0
    · have h0 : D.numVerts * D.numVerts * 2 + D.numVerts = 0 := by rw [hN0]
      have hsz0 : D.toGraphDB.graph.size = 0 := by omega
      rw [hsz0]; simp only [Nat.cast_zero]; positivity
    · have hnat : (D.toGraphDB.graph.size : ℝ) ≤
          2 * ((D.numVerts : ℝ) * (D.numVerts : ℝ)) + (D.numVerts : ℝ) := by
        have : D.toGraphDB.graph.size ≤ 2 * (D.numVerts * D.numVerts) + D.numVerts := by omega
        exact_mod_cast this
      have hN1 : (1 : ℝ) ≤ (D.numVerts : ℝ) := by exact_mod_cast (by omega : 1 ≤ D.numVerts)
      have hsq : (D.numVerts : ℝ) * (D.numVerts : ℝ) ≤ (D.numVerts : ℝ) ^ (3 - δ) := by
        calc (D.numVerts : ℝ) * (D.numVerts : ℝ) = (D.numVerts : ℝ) ^ (2 : ℝ) := by
              rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq]
          _ ≤ (D.numVerts : ℝ) ^ (3 - δ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hN_le_sq : (D.numVerts : ℝ) ≤ (D.numVerts : ℝ) * (D.numVerts : ℝ) :=
        le_mul_of_one_le_right (by linarith) hN1
      have hle : (D.numVerts : ℝ) ^ (3 - δ) ≤ max 1 ((D.numVerts : ℝ) ^ (3 - δ)) :=
        le_max_right _ _
      linarith
  have hq_lin : (q.size : ℝ) ≤ (q.size : ℝ) ^ (3 - δ) := by
    calc (q.size : ℝ) = (q.size : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (q.size : ℝ) ^ (3 - δ) := Real.rpow_le_rpow_of_exponent_le hq_ge1R (by linarith)
  have h162 : 162 * (D.toGraphDB.graph.size : ℝ) ≤ 486 * S := by linarith [hD_szR, hN_S]
  have h10 : 10 * (q.size : ℝ) ≤ 10 * S := by linarith [hq_lin, hq_S]
  have h202 : (202 : ℝ) ≤ 202 * S := by linarith [h1S]
  have h3M : 3 * (M.time (encodeTestInst (booleToCheckDB D, wrapHashRE q, D.numVerts,
      D.numVerts + 1)) : ℝ) ≤ 3 * C * ((3 : ℝ) ^ (3 : ℕ) + (9 : ℝ) ^ (3 : ℕ)) * S := by
    linarith [hM_bound]
  have h700 : (486 + 10 + 202 : ℝ) * S ≤ 700 * S := by linarith [h1S]
  linarith [htimeR, h162, h10, h202, h3M, h700]

/-- **Theorem 5.6** (`CCCheckLowerTriangleBoundsTheorem`): If any of `RPQ-Boole`, `RPQ-Test`, or
`RPQ-Witness` can be solved in time `O(|V_D|^{3 - ε} + |q|^{3 - ε})` for some `ε > 0` by an
algorithm in a combinatorial class `𝒞` closed under our reductions and `bmmOfTriangle`, then
`ComBMMHypothesis 𝒞` fails. -/
theorem ccCheckLowerTriangleBoundsTheorem (𝒞 : Set WordRAM)
    (hClosedBMM : ∀ T ∈ 𝒞, bmmOfTriangle T ∈ 𝒞)
    (hClosedTriOfBMM : ∀ M ∈ 𝒞, triangleOfBMM M ∈ 𝒞)
    (hClosedTri : ∀ M ∈ 𝒞, triangleToBooleWrap M ∈ 𝒞)
    (hClosedBTC : ∀ M ∈ 𝒞, booleToCheckWrap M ∈ 𝒞)
    (hClosedWit : ∀ M ∈ 𝒞, booleOfWitnessWrap M ∈ 𝒞) :
    (∀ ε : ℝ, 0 < ε →
      (∃ M ∈ 𝒞, M.Decides (encodeDBQuery (Sym := Fin 2)) rpqBoolePred ∧
        M.RunsInTime (encodeDBQuery (Sym := Fin 2))
          (fun p ↦ (p.1.numVerts : ℝ) ^ (3 - ε) + (p.2.size : ℝ) ^ (3 - ε))) →
      ¬ ComBMMHypothesis 𝒞) ∧
    (∀ ε : ℝ, 0 < ε →
      (∃ M ∈ 𝒞, M.Decides (encodeTestInst (Sym := Option (Fin 2))) rpqTestPred ∧
        M.RunsInTime (encodeTestInst (Sym := Option (Fin 2)))
          (fun p ↦ (p.1.numVerts : ℝ) ^ (3 - ε) + (p.2.1.size : ℝ) ^ (3 - ε))) →
      ¬ ComBMMHypothesis 𝒞) ∧
    (∀ ε : ℝ, 0 < ε →
      (∃ M ∈ 𝒞, M.Computes (encodeDBQuery (Sym := Fin 2)) IsRPQWitnessOutput ∧
        M.RunsInTime (encodeDBQuery (Sym := Fin 2))
          (fun p ↦ (p.1.numVerts : ℝ) ^ (3 - ε) + (p.2.size : ℝ) ^ (3 - ε))) →
      ¬ ComBMMHypothesis 𝒞) := by
  refine ⟨fun ε hε hAlg ↦
      ccCheckLowerTriangle_boole 𝒞 hClosedBMM hClosedTriOfBMM hClosedTri ε hε hAlg, ?_, ?_⟩
  · intro ε hε ⟨M, hM_mem, hM_dec, C, hC_pos, hM_time⟩
    obtain ⟨hB_dec, hB_time⟩ :=
      booleToCheck_time_cube M ε C hε hC_pos hM_dec ⟨C, hC_pos, hM_time⟩ hM_time
    exact ccCheckLowerTriangle_boole 𝒞 hClosedBMM hClosedTriOfBMM hClosedTri
      (min 1 ε) (lt_min zero_lt_one hε) ⟨booleToCheckWrap M, hClosedBTC M hM_mem, hB_dec, hB_time⟩
  · intro ε hε ⟨M, hM_mem, hM_comp, C, hC_pos, hM_time⟩
    obtain ⟨hB_dec, hB_time⟩ := booleOfWitnessWrap_spec (Sym := Fin 2) M hM_comp
    apply ccCheckLowerTriangle_boole 𝒞 hClosedBMM hClosedTriOfBMM hClosedTri ε hε
    refine ⟨booleOfWitnessWrap M, hClosedWit M hM_mem, hB_dec, C + 1, by positivity, fun p ↦ ?_⟩
    have h1 : ((booleOfWitnessWrap M).time (encodeDBQuery p) : ℝ) ≤
        (M.time (encodeDBQuery p) : ℝ) + 1 := by exact_mod_cast hB_time p
    have h2 := hM_time p
    have hge1 : (1 : ℝ) ≤ max 1 ((p.1.numVerts : ℝ) ^ (3 - ε) + (p.2.size : ℝ) ^ (3 - ε)) :=
      le_max_left _ _
    linarith

end

end Papers.arxiv_2101_01945
