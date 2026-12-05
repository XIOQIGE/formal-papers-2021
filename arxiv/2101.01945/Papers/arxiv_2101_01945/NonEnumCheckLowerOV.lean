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


public import Papers.arxiv_2101_01945.NonEnumCheckLowerOVSpec

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.1 (Theorem 5.5: OV-Based Combined-Complexity Lower Bounds)

Completes **Theorem 5.5** (`ccCheckLowerOVBoundsTheorem`): even when restricted to sparse
graph databases (`|E| ≤ 2 |V|`), if any of `RPQ-Test`, `RPQ-Boole`, or `RPQ-Witness` can be
solved in time `O(|D|^{2 - ε} + |q|^2)` or `O(|D|^2 + |q|^{2 - ε})` for some `ε > 0`, then
`OVHypothesis` fails.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 4. Sparse-Preserving `checkToBoole` and `booleOfWitness` Helpers -/

theorem checkToBooleDB_sparse {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (u v : ℕ) (hsp : IsSparseDB D) :
    IsSparseDB (checkToBooleDB D u v) := by
  have hsz := (checkToBooleDB_size D u v).1
  have hV : (checkToBooleDB D u v).numVerts = D.numVerts + 2 := by
    dsimp only [checkToBooleDB_eq]; split_ifs <;> rfl
  rw [IsSparseDB_iff] at hsp ⊢
  rw [hsz, hV]
  split_ifs <;> omega

private theorem checkToBooleReduction_onSparse {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (M : WordRAM)
    (hM : ∀ (D : AdjGraphDB (Option Sym)) (q : RE (Option Sym)), IsSparseDB D →
      M.WordBounded (encodeDBQuery (D, q)) ∧
      (M.evalRaw (encodeDBQuery (D, q))).bankLen 0 = 1 ∧
      ((M.evalRaw (encodeDBQuery (D, q))).read 0 0 = 1 ↔ rpqBoolePred (D, q))) :
    (∀ (D : AdjGraphDB Sym) (q : RE Sym) (u v : ℕ), IsSparseDB D →
      (checkToBooleWrap M).WordBounded (encodeTestInst (D, q, u, v)) ∧
      ((checkToBooleWrap M).evalRaw (encodeTestInst (D, q, u, v))).bankLen 0 = 1 ∧
      (((checkToBooleWrap M).evalRaw (encodeTestInst (D, q, u, v))).read 0 0 = 1 ↔
        rpqTestPred (D, q, u, v))) ∧
    ∀ (D : AdjGraphDB Sym) (q : RE Sym) (u v : ℕ), IsSparseDB D →
      (checkToBooleDB D u v).toGraphDB.graph.size ≤ D.toGraphDB.graph.size + 2 ∧
      (wrapHashRE q).size = q.size + 8 ∧
      (checkToBooleWrap M).time (encodeTestInst (D, q, u, v)) ≤
        3 * M.time (encodeDBQuery (checkToBooleDB D u v, wrapHashRE q)) +
          (50 * (Fintype.card Sym + 1) + 12) * D.toGraphDB.graph.size + 10 * q.size +
          40 * (Fintype.card Sym + 1) + 82 := by
  have hmain : ∀ (D : AdjGraphDB Sym) (q : RE Sym) (u v : ℕ), IsSparseDB D →
      (checkToBooleWrap M).WordBounded (encodeTestInst (D, q, u, v)) ∧
      ((checkToBooleWrap M).evalRaw (encodeTestInst (D, q, u, v))).bankLen 0 = 1 ∧
      (((checkToBooleWrap M).evalRaw (encodeTestInst (D, q, u, v))).read 0 0 = 1 ↔
        rpqTestPred (D, q, u, v)) ∧
      (checkToBooleDB D u v).toGraphDB.graph.size ≤ D.toGraphDB.graph.size + 2 ∧
      (wrapHashRE q).size = q.size + 8 ∧
      (checkToBooleWrap M).time (encodeTestInst (D, q, u, v)) ≤
        3 * M.time (encodeDBQuery (checkToBooleDB D u v, wrapHashRE q)) +
          (50 * (Fintype.card Sym + 1) + 12) * D.toGraphDB.graph.size + 10 * q.size +
          40 * (Fintype.card Sym + 1) + 82 := by
    intro D q u v hsp
    have hp := wrapHashPrep_spec false D q u v
    simp only [wrapHashInput_eq, wrapHashTargetDB_eq, Bool.false_eq_true, ↓reduceIte] at hp
    rcases hp with ⟨hreg, hmem, hlen, hdat, hblt, hbbd, hsP, hmP, hbd2⟩
    have hMinst := hM (checkToBooleDB D u v) (wrapHashRE q) (checkToBooleDB_sparse D u v hsp)
    have hcomp := WordRAM.composeReduce_spec (wrapHashPrep false) 40 39 (by omega)
      (wrapHashLenReg false) (wrapHashBankReg false)
      (fun b ↦ by dsimp only [wrapHashLenReg_eq]; split_ifs <;> omega)
      (fun b ↦ by dsimp only [wrapHashBankReg_eq]; split_ifs <;> omega)
      (fun b ↦ by dsimp only [wrapHashLenReg_eq]; split_ifs <;> omega)
      (fun b ↦ by dsimp only [wrapHashBankReg_eq]; split_ifs <;> omega)
      3 M (encodeTestInst (D, q, u, v))
      (encodeDBQuery (checkToBooleDB D u v, wrapHashRE q))
      hreg hmem hlen hdat hblt hbbd hMinst.1 hmP hbd2
    rcases hcomp with ⟨heval, htime, hwb⟩
    have hv : D.numVerts ≤ D.toGraphDB.graph.size := by
      simpa [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq] using
        D.toGraphDB.graph.card_verts_le_size
    have he : D.toGraphDB.edges.card ≤ D.toGraphDB.graph.size :=
      D.toGraphDB.graph.card_edges_le_size
    have hnc : q.nodeCount ≤ q.size := RE.nodeCount_le_size q
    have hNK : 50 * D.numVerts * (Fintype.card Sym + 1) ≤
        50 * (Fintype.card Sym + 1) * D.toGraphDB.graph.size := by
      calc 50 * D.numVerts * (Fintype.card Sym + 1)
          = 50 * (Fintype.card Sym + 1) * D.numVerts := by ring
        _ ≤ 50 * (Fintype.card Sym + 1) * D.toGraphDB.graph.size := Nat.mul_le_mul_left _ hv
    have hlin : 50 * (Fintype.card Sym + 1) * D.toGraphDB.graph.size + 12 * D.toGraphDB.graph.size =
        (50 * (Fintype.card Sym + 1) + 12) * D.toGraphDB.graph.size := by ring
    refine ⟨hwb, by dsimp only [checkToBooleWrap_eq]; rw [heval]; exact hMinst.2.1,
      by dsimp only [checkToBooleWrap_eq]; rw [heval, hMinst.2.2, checkToBoole_semantic],
      (checkToBooleDB_size D u v).2, wrapHashRE_size q, ?_⟩
    dsimp only [checkToBooleWrap_eq] at htime ⊢; omega
  exact ⟨fun D q u v hsp ↦ ⟨(hmain D q u v hsp).1, (hmain D q u v hsp).2.1,
      (hmain D q u v hsp).2.2.1⟩,
    fun D q u v hsp ↦ ⟨(hmain D q u v hsp).2.2.2.1, (hmain D q u v hsp).2.2.2.2.1,
      (hmain D q u v hsp).2.2.2.2.2⟩⟩

/-! ### 5. Theorem 5.5 (`ccCheckLowerOVBoundsTheorem`) -/

private theorem ov_chunk_time_bound (swap : Bool) (ε δ C : ℝ) (M : WordRAM)
    (hC : 0 < C)
    (hM_time : ∀ (D : AdjGraphDB (Fin 3)) (q : RE (Fin 3)) (u v : ℕ), IsSparseDB D →
      (M.time (encodeTestInst (D, q, u, v)) : ℝ) ≤
        C * max 1 (if swap then
            (D.toGraphDB.graph.size : ℝ) ^ (2 - ε) + (q.size : ℝ) ^ (2 : ℕ)
          else
            (D.toGraphDB.graph.size : ℝ) ^ (2 : ℕ) + (q.size : ℝ) ^ (2 - ε)))
    (n d len : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) (hlen1 : 1 ≤ len)
    (X : Fin len → Fin d → Bool) (B : Fin n → Fin d → Bool)
    (hδ_pos : 0 < δ) (h2δ_le_ε : 2 * δ ≤ ε) (h2δ_le2 : 2 * δ ≤ 2)
    (hlen_le : (len : ℝ) ≤ 2 * (n : ℝ) ^ (1 - δ)) :
    (M.time (if swap then encodeTestInst (ovDB B hn hd, ovQuery X hlen1 hd, 0, 1)
      else encodeTestInst (ovDB X hlen1 hd, ovQuery B hn hd, 0, 1)) : ℝ) ≤
      C * ((24 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ)) *
        (n : ℝ) ^ (2 - 2 * δ) * (d : ℝ) ^ (2 : ℕ) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hexp_le : 2 - ε ≤ 2 - 2 * δ := by linarith
  have hexp_nn : (0 : ℝ) ≤ 2 - 2 * δ := by linarith
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 - 2 * δ) * (d : ℝ) ^ (2 : ℕ) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hnR hexp_nn) (one_le_pow₀ hdR)
  have hd_pow : (d : ℝ) ^ (2 - 2 * δ) ≤ (d : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hdR (by push_cast; linarith)
  have hdb_sz : ∀ {m : ℕ} (Y : Fin m → Fin d → Bool) (hm : 1 ≤ m),
      (ovDB Y hm hd).toGraphDB.graph.size ≤ 12 * m * d := by
    intro m Y hm
    have h2 := (ovDB_sparse Y hm hd).2
    have hmd : 1 ≤ m * d := Nat.mul_pos hm hd
    have h3 : 2 + m * (d + 1) ≤ 6 * m * d := by
      have hmul : m * (d + 1) = m * d + m := Nat.mul_succ m d
      have hm_le : m ≤ m * d := Nat.le_mul_of_pos_right m (by omega)
      have h6 : 6 * m * d = 6 * (m * d) := by ring
      omega
    calc (ovDB Y hm hd).toGraphDB.graph.size
        ≤ 2 * (2 + m * (d + 1)) := h2
      _ ≤ 2 * (6 * m * d) := Nat.mul_le_mul_left 2 h3
      _ = 12 * m * d := by ring
  have hq_sz : ∀ {m : ℕ} (Y : Fin m → Fin d → Bool) (hm : 1 ≤ m),
      (ovQuery Y hm hd).size ≤ 9 * m * d := by
    intro m Y hm
    rw [ovQuery_size]
    have hmd : 1 ≤ m * d := Nat.mul_pos hm hd
    have h9 : 9 * m * d = 9 * (m * d) := by ring
    have h4 : 4 * m * d = 4 * (m * d) := by ring
    have hm_le : m ≤ m * d := Nat.le_mul_of_pos_right m (by omega)
    omega
  cases hsw : swap
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hMt := hM_time (ovDB X hlen1 hd) (ovQuery B hn hd) 0 1 (ovDB_sparse X hlen1 hd).1
    simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hMt
    have hD_le : ((ovDB X hlen1 hd).toGraphDB.graph.size : ℝ) ≤
        24 * (n : ℝ) ^ (1 - δ) * (d : ℝ) := by
      have h1R : ((ovDB X hlen1 hd).toGraphDB.graph.size : ℝ) ≤ 12 * (len : ℝ) * (d : ℝ) := by
        exact_mod_cast hdb_sz X hlen1
      have h2R : 12 * (len : ℝ) ≤ 12 * (2 * (n : ℝ) ^ (1 - δ)) :=
        mul_le_mul_of_nonneg_left hlen_le (by norm_num)
      have h3R : 12 * (len : ℝ) * (d : ℝ) ≤ 12 * (2 * (n : ℝ) ^ (1 - δ)) * (d : ℝ) :=
        mul_le_mul_of_nonneg_right h2R (by positivity)
      linarith
    have hD_sq : ((ovDB X hlen1 hd).toGraphDB.graph.size : ℝ) ^ (2 : ℕ) ≤
        (24 : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (2 - 2 * δ) * (d : ℝ) ^ (2 : ℕ) := by
      have h1 : ((ovDB X hlen1 hd).toGraphDB.graph.size : ℝ) ^ (2 : ℕ) ≤
          (24 * (n : ℝ) ^ (1 - δ) * (d : ℝ)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hD_le 2
      have h2 : ((n : ℝ) ^ (1 - δ)) ^ (2 : ℕ) = (n : ℝ) ^ (2 - 2 * δ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
      calc ((ovDB X hlen1 hd).toGraphDB.graph.size : ℝ) ^ (2 : ℕ)
          ≤ (24 * (n : ℝ) ^ (1 - δ) * (d : ℝ)) ^ (2 : ℕ) := h1
        _ = (24 : ℝ) ^ (2 : ℕ) * ((n : ℝ) ^ (1 - δ)) ^ (2 : ℕ) * (d : ℝ) ^ (2 : ℕ) := by ring
        _ = (24 : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (2 - 2 * δ) * (d : ℝ) ^ (2 : ℕ) := by rw [h2]
    have hq_le : ((ovQuery B hn hd).size : ℝ) ≤ 9 * (n : ℝ) * (d : ℝ) := by
      exact_mod_cast hq_sz B hn
    have hq_ge1 : (1 : ℝ) ≤ ((ovQuery B hn hd).size : ℝ) := by
      have h1 : 1 ≤ (ovQuery B hn hd).size := by rw [ovQuery_size]; omega
      exact_mod_cast h1
    have hq_pow : ((ovQuery B hn hd).size : ℝ) ^ (2 - ε) ≤
        (9 : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (2 - 2 * δ) * (d : ℝ) ^ (2 : ℕ) := by
      calc ((ovQuery B hn hd).size : ℝ) ^ (2 - ε)
          ≤ ((ovQuery B hn hd).size : ℝ) ^ (2 - 2 * δ) :=
            Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp_le
        _ ≤ (9 * (n : ℝ) * (d : ℝ)) ^ (2 - 2 * δ) :=
            Real.rpow_le_rpow (by linarith) hq_le hexp_nn
        _ = (9 * (n : ℝ)) ^ (2 - 2 * δ) * (d : ℝ) ^ (2 - 2 * δ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (9 : ℝ) ^ (2 - 2 * δ) * (n : ℝ) ^ (2 - 2 * δ) * (d : ℝ) ^ (2 - 2 * δ) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
        _ ≤ (9 : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (2 - 2 * δ) * (d : ℝ) ^ (2 : ℕ) := by
            have h9 : (9 : ℝ) ^ (2 - 2 * δ) ≤ (9 : ℝ) ^ (2 : ℕ) := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
            have hmul := mul_le_mul h9 (le_refl ((n : ℝ) ^ (2 - 2 * δ)))
              (by positivity) (by positivity)
            exact mul_le_mul hmul hd_pow (by positivity) (by positivity)
    have hmax : max 1 (((ovDB X hlen1 hd).toGraphDB.graph.size : ℝ) ^ (2 : ℕ) +
        ((ovQuery B hn hd).size : ℝ) ^ (2 - ε)) ≤
        ((24 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ)) * (n : ℝ) ^ (2 - 2 * δ) * (d : ℝ) ^ (2 : ℕ) := by
      refine max_le ?_ (by linarith)
      have h1 : (1 : ℝ) ≤ (24 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ) := by norm_num
      have h2 := one_le_mul_of_one_le_of_one_le h1 hpow_ge1
      linarith
    calc (M.time _ : ℝ)
        ≤ C * max 1 _ := hMt
      _ ≤ C * (((24 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ)) *
            (n : ℝ) ^ (2 - 2 * δ) * (d : ℝ) ^ (2 : ℕ)) := mul_le_mul_of_nonneg_left hmax hC.le
      _ = _ := by ring
  · simp only [↓reduceIte]
    have hMt := hM_time (ovDB B hn hd) (ovQuery X hlen1 hd) 0 1 (ovDB_sparse B hn hd).1
    simp only [hsw, ↓reduceIte] at hMt
    have hD_le : ((ovDB B hn hd).toGraphDB.graph.size : ℝ) ≤ 12 * (n : ℝ) * (d : ℝ) := by
      exact_mod_cast hdb_sz B hn
    have hD_ge1 : (1 : ℝ) ≤ ((ovDB B hn hd).toGraphDB.graph.size : ℝ) := by
      have h1 : 1 ≤ (ovDB B hn hd).toGraphDB.graph.size := by
        have hv := (ovDB B hn hd).toGraphDB.graph.card_verts_le_size
        have hcard : (ovDB B hn hd).toGraphDB.graph.verts.card = 2 + n * (d + 1) := by
          change (Finset.univ : Finset (Fin (ovDB B hn hd).numVerts)).card = 2 + n * (d + 1)
          rw [Finset.card_univ, Fintype.card_fin]; rfl
        omega
      exact_mod_cast h1
    have hD_pow : ((ovDB B hn hd).toGraphDB.graph.size : ℝ) ^ (2 - ε) ≤
        (12 : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (2 - 2 * δ) * (d : ℝ) ^ (2 : ℕ) := by
      calc ((ovDB B hn hd).toGraphDB.graph.size : ℝ) ^ (2 - ε)
          ≤ ((ovDB B hn hd).toGraphDB.graph.size : ℝ) ^ (2 - 2 * δ) :=
            Real.rpow_le_rpow_of_exponent_le hD_ge1 hexp_le
        _ ≤ (12 * (n : ℝ) * (d : ℝ)) ^ (2 - 2 * δ) :=
            Real.rpow_le_rpow (by linarith) hD_le hexp_nn
        _ = (12 * (n : ℝ)) ^ (2 - 2 * δ) * (d : ℝ) ^ (2 - 2 * δ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (12 : ℝ) ^ (2 - 2 * δ) * (n : ℝ) ^ (2 - 2 * δ) * (d : ℝ) ^ (2 - 2 * δ) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
        _ ≤ (12 : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (2 - 2 * δ) * (d : ℝ) ^ (2 : ℕ) := by
            have h12 : (12 : ℝ) ^ (2 - 2 * δ) ≤ (12 : ℝ) ^ (2 : ℕ) := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
            have hmul := mul_le_mul h12 (le_refl ((n : ℝ) ^ (2 - 2 * δ)))
              (by positivity) (by positivity)
            exact mul_le_mul hmul hd_pow (by positivity) (by positivity)
    have hq_le : ((ovQuery X hlen1 hd).size : ℝ) ≤ 18 * (n : ℝ) ^ (1 - δ) * (d : ℝ) := by
      have h1R : ((ovQuery X hlen1 hd).size : ℝ) ≤ 9 * (len : ℝ) * (d : ℝ) := by
        exact_mod_cast hq_sz X hlen1
      have h2R : 9 * (len : ℝ) ≤ 9 * (2 * (n : ℝ) ^ (1 - δ)) :=
        mul_le_mul_of_nonneg_left hlen_le (by norm_num)
      have h3R : 9 * (len : ℝ) * (d : ℝ) ≤ 9 * (2 * (n : ℝ) ^ (1 - δ)) * (d : ℝ) :=
        mul_le_mul_of_nonneg_right h2R (by positivity)
      linarith
    have hq_sq : ((ovQuery X hlen1 hd).size : ℝ) ^ (2 : ℕ) ≤
        (18 : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (2 - 2 * δ) * (d : ℝ) ^ (2 : ℕ) := by
      have h1 : ((ovQuery X hlen1 hd).size : ℝ) ^ (2 : ℕ) ≤
          (18 * (n : ℝ) ^ (1 - δ) * (d : ℝ)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hq_le 2
      have h2 : ((n : ℝ) ^ (1 - δ)) ^ (2 : ℕ) = (n : ℝ) ^ (2 - 2 * δ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
      calc ((ovQuery X hlen1 hd).size : ℝ) ^ (2 : ℕ)
          ≤ (18 * (n : ℝ) ^ (1 - δ) * (d : ℝ)) ^ (2 : ℕ) := h1
        _ = (18 : ℝ) ^ (2 : ℕ) * ((n : ℝ) ^ (1 - δ)) ^ (2 : ℕ) * (d : ℝ) ^ (2 : ℕ) := by ring
        _ = (18 : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (2 - 2 * δ) * (d : ℝ) ^ (2 : ℕ) := by rw [h2]
    have hmax : max 1 (((ovDB B hn hd).toGraphDB.graph.size : ℝ) ^ (2 - ε) +
        ((ovQuery X hlen1 hd).size : ℝ) ^ (2 : ℕ)) ≤
        ((24 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ)) * (n : ℝ) ^ (2 - 2 * δ) * (d : ℝ) ^ (2 : ℕ) := by
      have h12_18 : (12 : ℝ) ^ (2 : ℕ) + (18 : ℝ) ^ (2 : ℕ) ≤
          (24 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ) := by norm_num
      have h1 : (1 : ℝ) ≤ (24 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ) := by norm_num
      refine max_le ?_ ?_
      · have h2 := one_le_mul_of_one_le_of_one_le h1 hpow_ge1; linarith
      · have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (2 - 2 * δ) * (d : ℝ) ^ (2 : ℕ) := by positivity
        have hmul := mul_le_mul_of_nonneg_right h12_18 hnn
        linarith
    calc (M.time _ : ℝ)
        ≤ C * max 1 _ := hMt
      _ ≤ C * (((24 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ)) *
            (n : ℝ) ^ (2 - 2 * δ) * (d : ℝ) ^ (2 : ℕ)) := mul_le_mul_of_nonneg_left hmax hC.le
      _ = _ := by ring

private theorem ov_lower_of_sparse_test (swap : Bool) (ε : ℝ) (hε : 0 < ε) (M : WordRAM)
    (hM_dec : ∀ (D : AdjGraphDB (Fin 3)) (q : RE (Fin 3)) (u v : ℕ), IsSparseDB D →
      M.WordBounded (encodeTestInst (D, q, u, v)) ∧
      (M.evalRaw (encodeTestInst (D, q, u, v))).bankLen 0 = 1 ∧
      ((M.evalRaw (encodeTestInst (D, q, u, v))).read 0 0 = 1 ↔ rpqTestPred (D, q, u, v)))
    (C : ℝ) (hC : 0 < C)
    (hM_time : ∀ (D : AdjGraphDB (Fin 3)) (q : RE (Fin 3)) (u v : ℕ), IsSparseDB D →
      (M.time (encodeTestInst (D, q, u, v)) : ℝ) ≤
        C * max 1 (if swap then
            (D.toGraphDB.graph.size : ℝ) ^ (2 - ε) + (q.size : ℝ) ^ (2 : ℕ)
          else
            (D.toGraphDB.graph.size : ℝ) ^ (2 : ℕ) + (q.size : ℝ) ^ (2 - ε))) :
    ¬ OVHypothesis := by
  intro hOV
  let ε' : ℝ := min 1 ε
  have hε'_pos : 0 < ε' := lt_min zero_lt_one hε
  have hε'_le1 : ε' ≤ 1 := min_le_left _ _
  have hε'_leε : ε' ≤ ε := min_le_right _ _
  let p : ℕ := Nat.ceil (2 / ε') + 2
  have hp_ge2 : 2 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hinv_lt : 1 / (p : ℝ) < ε' / 2 := by
    have h1 : 2 / ε' < (p : ℝ) := by
      have hceil : 2 / ε' ≤ (Nat.ceil (2 / ε') : ℝ) := Nat.le_ceil _
      have hp_cast : (p : ℝ) = (Nat.ceil (2 / ε') : ℝ) + 2 := by
        dsimp only [p]; push_cast; ring
      linarith
    rw [div_lt_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : 2 < ε' * (p : ℝ) := by
      have := (div_lt_iff₀ hε'_pos).mp h1
      linarith
    linarith
  let δ : ℝ := 1 / (p : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 2)]
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge2
    linarith
  obtain ⟨hDec, hTime0, hTimeD0, hTime⟩ := ovChunkRAM_spec swap p (by omega) M hM_dec
  apply hOV δ hδ_pos 2
  set K : ℕ := max M.prog.regBound (M.outLenReg 0 + 1)
  set C0 : ℝ := ((5 * p + 15 : ℕ) : ℝ) + 2 * ((170 + K + 125 : ℕ) : ℝ) + 30 +
    6 * C * ((24 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ))
  refine ⟨ovChunkRAM swap p M, hDec, C0, by positivity, fun I ↦ ?_⟩
  have hC0_ge30 : (30 : ℝ) ≤ C0 := by
    have hnn : (0 : ℝ) ≤ ((5 * p + 15 : ℕ) : ℝ) + 2 * ((170 + K + 125 : ℕ) : ℝ) +
        6 * C * ((24 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ)) := by positivity
    dsimp only [C0]; linarith
  by_cases hn0 : I.n = 0
  · rw [hTime0 I hn0]
    have h1 : (1 : ℝ) ≤ max 1 ((max 1 (I.n : ℝ)) ^ (2 - δ) * (max 1 (I.d : ℝ)) ^ (2 : ℕ)) :=
      le_max_left _ _
    have h7 : ((7 : ℕ) : ℝ) ≤ C0 := by norm_num; linarith
    exact h7.trans (le_mul_of_one_le_right (by linarith) h1)
  · by_cases hd0 : I.d = 0
    · rw [hTimeD0 I hn0 hd0]
      have h1 : (1 : ℝ) ≤ max 1 ((max 1 (I.n : ℝ)) ^ (2 - δ) * (max 1 (I.d : ℝ)) ^ (2 : ℕ)) :=
        le_max_left _ _
      have h9 : ((9 : ℕ) : ℝ) ≤ C0 := by norm_num; linarith
      exact h9.trans (le_mul_of_one_le_right (by linarith) h1)
    · have hn : 1 ≤ I.n := by omega
      have hd : 1 ≤ I.d := by omega
      have hnR : (1 : ℝ) ≤ (I.n : ℝ) := by exact_mod_cast hn
      have hdR : (1 : ℝ) ≤ (I.d : ℝ) := by exact_mod_cast hd
      obtain ⟨g, hg1, hgn, hngp, hgm1p, htb⟩ := hTime I hn hd
      set sz := (I.n + g - 1) / g
      have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
      have hn_pow_le_g : (I.n : ℝ) ^ δ ≤ (g : ℝ) := by
        have h1 : (I.n : ℝ) ≤ (g : ℝ) ^ (p : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast hngp
        calc (I.n : ℝ) ^ δ
            ≤ ((g : ℝ) ^ (p : ℝ)) ^ (1 / (p : ℝ)) :=
              Real.rpow_le_rpow (by linarith) h1 (by positivity)
          _ = (g : ℝ) ^ ((p : ℝ) * (1 / (p : ℝ))) := (Real.rpow_mul (by linarith) _ _).symm
          _ = (g : ℝ) := by rw [mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      have hg_le_pow : (g : ℝ) ≤ 2 * (I.n : ℝ) ^ δ := by
        have h1 : ((g - 1 : ℕ) : ℝ) ^ (p : ℝ) ≤ (I.n : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast hgm1p.le
        have h2 : ((g - 1 : ℕ) : ℝ) ≤ (I.n : ℝ) ^ δ := by
          calc ((g - 1 : ℕ) : ℝ)
              = (((g - 1 : ℕ) : ℝ) ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by
                rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
            _ ≤ (I.n : ℝ) ^ (1 / (p : ℝ)) :=
                Real.rpow_le_rpow (by positivity) h1 (by positivity)
        have h3 : (g : ℝ) = ((g - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub hg1]; push_cast; ring
        have h4 : (1 : ℝ) ≤ (I.n : ℝ) ^ δ := Real.one_le_rpow hnR hδ_pos.le
        linarith
      have hsz_le_pow : (sz : ℝ) ≤ 2 * (I.n : ℝ) ^ (1 - δ) := by
        have hmul : sz * g ≤ I.n + g := by
          have h1 := Nat.div_mul_le_self (I.n + g - 1) g
          dsimp only [sz]; omega
        have hmulR : (sz : ℝ) * (g : ℝ) ≤ (I.n : ℝ) + (g : ℝ) := by exact_mod_cast hmul
        have hdiv : (sz : ℝ) ≤ (I.n : ℝ) / (g : ℝ) + 1 := by
          have hgpos : (0 : ℝ) < (g : ℝ) := by linarith
          have h1 : (sz : ℝ) ≤ ((I.n : ℝ) + (g : ℝ)) / (g : ℝ) := (le_div_iff₀ hgpos).mpr hmulR
          rw [add_div, div_self hgpos.ne'] at h1; exact h1
        have hng : (I.n : ℝ) / (g : ℝ) ≤ (I.n : ℝ) ^ (1 - δ) := by
          have hpowpos : (0 : ℝ) < (I.n : ℝ) ^ δ := by positivity
          calc (I.n : ℝ) / (g : ℝ)
              ≤ (I.n : ℝ) / (I.n : ℝ) ^ δ :=
                div_le_div_of_nonneg_left (by linarith) hpowpos hn_pow_le_g
            _ = (I.n : ℝ) ^ (1 : ℝ) / (I.n : ℝ) ^ δ := by rw [Real.rpow_one]
            _ = (I.n : ℝ) ^ (1 - δ) := (Real.rpow_sub (by linarith) 1 δ).symm
        have h1le : (1 : ℝ) ≤ (I.n : ℝ) ^ (1 - δ) := Real.one_le_rpow hnR (by linarith)
        linarith
      have hchunk_bd : ∀ c ∈ Finset.range g,
          ((if h : c * sz < I.n then
              let len := min sz (I.n - c * sz)
              let hlen : 1 ≤ len := le_min (Nat.div_pos (by omega) (by omega)) (by omega)
              let hle : c * sz + len ≤ I.n := by omega
              let Xc := ovSlice I.A (c * sz) len hle
              let inst :=
                if swap then encodeTestInst (ovDB I.B hn hd, ovQuery Xc hlen hd, 0, 1)
                else encodeTestInst (ovDB Xc hlen hd, ovQuery I.B hn hd, 0, 1)
              M.time inst
            else 0 : ℕ) : ℝ) ≤
          C * ((24 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ)) *
            (I.n : ℝ) ^ (2 - 2 * δ) * (I.d : ℝ) ^ (2 : ℕ) := by
        intro c _
        by_cases hlt : c * sz < I.n
        · simp only [hlt, ↓reduceDIte]
          set len := min sz (I.n - c * sz)
          have hlen1 : 1 ≤ len := le_min (Nat.div_pos (by omega) (by omega)) (by omega)
          have hle_n : c * sz + len ≤ I.n := by omega
          have hlen_sz : (len : ℝ) ≤ (sz : ℝ) := by exact_mod_cast min_le_left sz (I.n - c * sz)
          exact ov_chunk_time_bound swap ε δ C M hC hM_time I.n I.d len hn hd hlen1
            (ovSlice I.A (c * sz) len hle_n) I.B hδ_pos (by linarith) (by linarith)
            (hlen_sz.trans hsz_le_pow)
        · simp only [hlt, ↓reduceDIte, Nat.cast_zero]; positivity
      have hsumR : ((∑ c ∈ Finset.range g,
          if h : c * sz < I.n then
            let len := min sz (I.n - c * sz)
            let hlen : 1 ≤ len := le_min (Nat.div_pos (by omega) (by omega)) (by omega)
            let hle : c * sz + len ≤ I.n := by omega
            let Xc := ovSlice I.A (c * sz) len hle
            let inst :=
              if swap then encodeTestInst (ovDB I.B hn hd, ovQuery Xc hlen hd, 0, 1)
              else encodeTestInst (ovDB Xc hlen hd, ovQuery I.B hn hd, 0, 1)
            M.time inst
          else 0 : ℕ) : ℝ) ≤
          2 * C * ((24 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ)) *
            (I.n : ℝ) ^ (2 - δ) * (I.d : ℝ) ^ (2 : ℕ) := by
        rw [Nat.cast_sum]
        have h1 := Finset.sum_le_sum hchunk_bd
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
        have hmul_pow : (I.n : ℝ) ^ δ * (I.n : ℝ) ^ (2 - 2 * δ) = (I.n : ℝ) ^ (2 - δ) := by
          rw [← Real.rpow_add (by linarith)]; congr 1; ring
        have hnn : (0 : ℝ) ≤ C * ((24 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ)) *
            (I.n : ℝ) ^ (2 - 2 * δ) * (I.d : ℝ) ^ (2 : ℕ) := by positivity
        calc _ ≤ (g : ℝ) * (C * ((24 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ)) *
                (I.n : ℝ) ^ (2 - 2 * δ) * (I.d : ℝ) ^ (2 : ℕ)) := h1
          _ ≤ (2 * (I.n : ℝ) ^ δ) * (C * ((24 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ)) *
                (I.n : ℝ) ^ (2 - 2 * δ) * (I.d : ℝ) ^ (2 : ℕ)) :=
              mul_le_mul_of_nonneg_right hg_le_pow hnn
          _ = 2 * C * ((24 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ)) *
                ((I.n : ℝ) ^ δ * (I.n : ℝ) ^ (2 - 2 * δ)) * (I.d : ℝ) ^ (2 : ℕ) := by ring
          _ = 2 * C * ((24 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ)) *
                (I.n : ℝ) ^ (2 - δ) * (I.d : ℝ) ^ (2 : ℕ) := by rw [hmul_pow]
      set T := (I.n : ℝ) ^ (2 - δ) * (I.d : ℝ) ^ (2 : ℕ)
      dsimp only
      rw [max_eq_right hnR, max_eq_right hdR]
      have hT_ge1 : (1 : ℝ) ≤ T :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hnR (by linarith)) (one_le_pow₀ hdR)
      rw [max_eq_right hT_ge1]
      have hn_le_T : (I.n : ℝ) ≤ T := by
        have h1 : (I.n : ℝ) ≤ (I.n : ℝ) ^ (2 - δ) := by
          calc (I.n : ℝ) = (I.n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (I.n : ℝ) ^ (2 - δ) := Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
        exact h1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hdR))
      have hgnd_le_T : (g : ℝ) * ((I.n : ℝ) * ((I.d : ℝ) + 1)) ≤ 4 * T := by
        have hd1 : (I.d : ℝ) + 1 ≤ 2 * (I.d : ℝ) ^ (2 : ℕ) := by
          have hd_sq : (I.d : ℝ) ≤ (I.d : ℝ) ^ (2 : ℕ) := by
            rw [sq]; exact le_mul_of_one_le_right (by linarith) hdR
          linarith
        have hgn_pow : (g : ℝ) * (I.n : ℝ) ≤ 2 * (I.n : ℝ) ^ (2 - δ) := by
          have h1 : (I.n : ℝ) ^ δ * (I.n : ℝ) = (I.n : ℝ) ^ (1 + δ) := by
            calc (I.n : ℝ) ^ δ * (I.n : ℝ)
                = (I.n : ℝ) ^ δ * (I.n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = (I.n : ℝ) ^ (δ + 1) := (Real.rpow_add (by linarith) δ 1).symm
              _ = (I.n : ℝ) ^ (1 + δ) := by ring_nf
          have h2 : (I.n : ℝ) ^ (1 + δ) ≤ (I.n : ℝ) ^ (2 - δ) :=
            Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
          have h3 : (g : ℝ) * (I.n : ℝ) ≤ 2 * (I.n : ℝ) ^ δ * (I.n : ℝ) :=
            mul_le_mul_of_nonneg_right hg_le_pow (by positivity)
          linarith
        have h4 : (g : ℝ) * (I.n : ℝ) * ((I.d : ℝ) + 1) ≤
            (2 * (I.n : ℝ) ^ (2 - δ)) * (2 * (I.d : ℝ) ^ (2 : ℕ)) :=
          mul_le_mul hgn_pow hd1 (by positivity) (by positivity)
        linarith
      have hg_le_2T : (g : ℝ) ≤ 2 * T := by
        have h1 : (I.n : ℝ) ^ δ ≤ (I.n : ℝ) ^ (2 - δ) :=
          Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
        have h2 : (I.n : ℝ) ^ δ ≤ T :=
          h1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hdR))
        linarith
      have htbR : ((ovChunkRAM swap p M).time (encodeOV I) : ℝ) ≤
          (I.n : ℝ) * ((5 * p + 15 : ℕ) : ℝ) +
          (g : ℝ) * (85 * (I.n : ℝ) * ((I.d : ℝ) + 1) + (K : ℝ) + 125) + 25 +
          3 * ((∑ c ∈ Finset.range g,
            if h : c * sz < I.n then
              let len := min sz (I.n - c * sz)
              let hlen : 1 ≤ len := le_min (Nat.div_pos (by omega) (by omega)) (by omega)
              let hle : c * sz + len ≤ I.n := by omega
              let Xc := ovSlice I.A (c * sz) len hle
              let inst :=
                if swap then encodeTestInst (ovDB I.B hn hd, ovQuery Xc hlen hd, 0, 1)
                else encodeTestInst (ovDB Xc hlen hd, ovQuery I.B hn hd, 0, 1)
              M.time inst
            else 0 : ℕ) : ℝ) := by
        exact_mod_cast htb
      have ht1 : (I.n : ℝ) * ((5 * p + 15 : ℕ) : ℝ) ≤ ((5 * p + 15 : ℕ) : ℝ) * T := by
        have := mul_le_mul_of_nonneg_right hn_le_T
          (by positivity : (0 : ℝ) ≤ ((5 * p + 15 : ℕ) : ℝ))
        linarith
      have ht2 : (g : ℝ) * ((K : ℝ) + 125) ≤ 2 * ((K : ℝ) + 125) * T := by
        have := mul_le_mul_of_nonneg_right hg_le_2T (by positivity : (0 : ℝ) ≤ (K : ℝ) + 125)
        linarith
      have ht3 : (g : ℝ) * (85 * (I.n : ℝ) * ((I.d : ℝ) + 1)) ≤ 340 * T := by
        have : (g : ℝ) * (85 * (I.n : ℝ) * ((I.d : ℝ) + 1)) =
            85 * ((g : ℝ) * ((I.n : ℝ) * ((I.d : ℝ) + 1))) := by ring
        linarith
      have hsumT : ((∑ c ∈ Finset.range g,
          if h : c * sz < I.n then
            let len := min sz (I.n - c * sz)
            let hlen : 1 ≤ len := le_min (Nat.div_pos (by omega) (by omega)) (by omega)
            let hle : c * sz + len ≤ I.n := by omega
            let Xc := ovSlice I.A (c * sz) len hle
            let inst :=
              if swap then encodeTestInst (ovDB I.B hn hd, ovQuery Xc hlen hd, 0, 1)
              else encodeTestInst (ovDB Xc hlen hd, ovQuery I.B hn hd, 0, 1)
            M.time inst
          else 0 : ℕ) : ℝ) ≤
          2 * C * ((24 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ)) * T := by
        dsimp only [T]; linarith [hsumR]
      dsimp only [C0]
      push_cast at hsumT htbR ht1 ht2 ht3 ⊢
      linarith

private theorem ov_lower_of_sparse_boole (swap : Bool) (ε : ℝ) (hε : 0 < ε) (M : WordRAM)
    (hM_dec : ∀ (D : AdjGraphDB (Option (Fin 3))) (q : RE (Option (Fin 3))), IsSparseDB D →
      M.WordBounded (encodeDBQuery (D, q)) ∧
      (M.evalRaw (encodeDBQuery (D, q))).bankLen 0 = 1 ∧
      ((M.evalRaw (encodeDBQuery (D, q))).read 0 0 = 1 ↔ rpqBoolePred (D, q)))
    (C : ℝ) (hC : 0 < C)
    (hM_time : ∀ (D : AdjGraphDB (Option (Fin 3))) (q : RE (Option (Fin 3))), IsSparseDB D →
      (M.time (encodeDBQuery (D, q)) : ℝ) ≤
        C * max 1 (if swap then
            (D.toGraphDB.graph.size : ℝ) ^ (2 - ε) + (q.size : ℝ) ^ (2 : ℕ)
          else
            (D.toGraphDB.graph.size : ℝ) ^ (2 : ℕ) + (q.size : ℝ) ^ (2 - ε))) :
    ¬ OVHypothesis := by
  let ε' : ℝ := min 1 ε
  have hε'_pos : 0 < ε' := lt_min zero_lt_one hε
  have hε'_le1 : ε' ≤ 1 := min_le_left _ _
  have hε'_leε : ε' ≤ ε := min_le_right _ _
  obtain ⟨hCTB_dec, hCTB_red⟩ := checkToBooleReduction_onSparse (Sym := Fin 3) M hM_dec
  apply ov_lower_of_sparse_test swap ε' hε'_pos (checkToBooleWrap M) hCTB_dec
    (3 * C * (3 ^ (2 : ℕ) + 9 ^ (2 : ℕ)) + 500) (by positivity)
  intro D q u v hsp
  obtain ⟨hD', hq', htime⟩ := hCTB_red D q u v hsp
  have hMt := hM_time (checkToBooleDB D u v) (wrapHashRE q) (checkToBooleDB_sparse D u v hsp)
  have hq_pos : 1 ≤ q.size := by induction q <;> simp <;> omega
  have hq1 : (1 : ℝ) ≤ (q.size : ℝ) := by exact_mod_cast hq_pos
  have hq'_le : ((wrapHashRE q).size : ℝ) ≤ 9 * (q.size : ℝ) := by
    rw [hq']; push_cast; linarith
  have hq'_ge1 : (1 : ℝ) ≤ ((wrapHashRE q).size : ℝ) := by rw [hq']; push_cast; linarith
  have hD'_le : ((checkToBooleDB D u v).toGraphDB.graph.size : ℝ) ≤
      3 * max 1 (D.toGraphDB.graph.size : ℝ) := by
    have h1 : ((checkToBooleDB D u v).toGraphDB.graph.size : ℝ) ≤
        (D.toGraphDB.graph.size : ℝ) + 2 := by exact_mod_cast hD'
    have h2 : (1 : ℝ) ≤ max 1 (D.toGraphDB.graph.size : ℝ) := le_max_left _ _
    have h3 : (D.toGraphDB.graph.size : ℝ) ≤ max 1 (D.toGraphDB.graph.size : ℝ) := le_max_right _ _
    linarith
  have htimeR : ((checkToBooleWrap M).time (encodeTestInst (D, q, u, v)) : ℝ) ≤
      3 * (M.time (encodeDBQuery (checkToBooleDB D u v, wrapHashRE q)) : ℝ) +
      212 * (D.toGraphDB.graph.size : ℝ) + 10 * (q.size : ℝ) + 242 := by
    have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
    rw [hcard] at htime
    exact_mod_cast htime
  have hexp_nn : (0 : ℝ) ≤ 2 - ε' := by linarith
  have hexp_le : 2 - ε ≤ 2 - ε' := by linarith
  cases hsw : swap
  · simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hMt ⊢
    set S := max 1 ((D.toGraphDB.graph.size : ℝ) ^ (2 : ℕ) + (q.size : ℝ) ^ (2 - ε'))
    have h1S : (1 : ℝ) ≤ S := le_max_left _ _
    have hD_le_S : (D.toGraphDB.graph.size : ℝ) ≤ S := by
      by_cases hD0 : D.toGraphDB.graph.size = 0
      · rw [hD0]; simp; linarith
      · have hD1 : (1 : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ D.toGraphDB.graph.size)
        have hsq : (D.toGraphDB.graph.size : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) ^ (2 : ℕ) := by
          rw [sq]; exact le_mul_of_one_le_right (by linarith) hD1
        have hqnn : (0 : ℝ) ≤ (q.size : ℝ) ^ (2 - ε') := by positivity
        exact (by linarith : (D.toGraphDB.graph.size : ℝ) ≤
          (D.toGraphDB.graph.size : ℝ) ^ (2 : ℕ) + (q.size : ℝ) ^ (2 - ε')).trans (le_max_right _ _)
    have hD'_sq : ((checkToBooleDB D u v).toGraphDB.graph.size : ℝ) ^ (2 : ℕ) ≤
        (3 : ℝ) ^ (2 : ℕ) * S := by
      have h1 : (max 1 (D.toGraphDB.graph.size : ℝ)) ^ (2 : ℕ) ≤ S := by
        by_cases hD0 : D.toGraphDB.graph.size = 0
        · rw [hD0]; simp; linarith
        · have hD1 : (1 : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ D.toGraphDB.graph.size)
          rw [max_eq_right hD1]
          have hqnn : (0 : ℝ) ≤ (q.size : ℝ) ^ (2 - ε') := by positivity
          exact le_trans (by linarith) (le_max_right _ _)
      calc ((checkToBooleDB D u v).toGraphDB.graph.size : ℝ) ^ (2 : ℕ)
          ≤ (3 * max 1 (D.toGraphDB.graph.size : ℝ)) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (by positivity) hD'_le 2
        _ = (3 : ℝ) ^ (2 : ℕ) * (max 1 (D.toGraphDB.graph.size : ℝ)) ^ (2 : ℕ) := by ring
        _ ≤ (3 : ℝ) ^ (2 : ℕ) * S := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hq_pow : ((wrapHashRE q).size : ℝ) ^ (2 - ε) ≤ (9 : ℝ) ^ (2 : ℕ) * S := by
      have h1 : (q.size : ℝ) ^ (2 - ε') ≤ S := by
        have : (0 : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) ^ (2 : ℕ) := by positivity
        exact le_trans (by linarith) (le_max_right _ _)
      calc ((wrapHashRE q).size : ℝ) ^ (2 - ε)
          ≤ ((wrapHashRE q).size : ℝ) ^ (2 - ε') :=
            Real.rpow_le_rpow_of_exponent_le hq'_ge1 hexp_le
        _ ≤ (9 * (q.size : ℝ)) ^ (2 - ε') := Real.rpow_le_rpow (by linarith) hq'_le hexp_nn
        _ = (9 : ℝ) ^ (2 - ε') * (q.size : ℝ) ^ (2 - ε') :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (9 : ℝ) ^ (2 : ℕ) * S := by
            have h9 : (9 : ℝ) ^ (2 - ε') ≤ (9 : ℝ) ^ (2 : ℕ) := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
            exact mul_le_mul h9 h1 (by positivity) (by positivity)
    have hq_le_S : (q.size : ℝ) ≤ S := by
      have h1 : (q.size : ℝ) ≤ (q.size : ℝ) ^ (2 - ε') := by
        calc (q.size : ℝ) = (q.size : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (q.size : ℝ) ^ (2 - ε') := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
      have hDnn : (0 : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) ^ (2 : ℕ) := by positivity
      exact le_trans (by linarith) (le_max_right _ _)
    have hmax : max 1 (((checkToBooleDB D u v).toGraphDB.graph.size : ℝ) ^ (2 : ℕ) +
        ((wrapHashRE q).size : ℝ) ^ (2 - ε)) ≤
        ((3 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ)) * S := by
      refine max_le ?_ (by linarith)
      have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ) := by norm_num
      exact one_le_mul_of_one_le_of_one_le h1 h1S
    have hMt' : (M.time (encodeDBQuery (checkToBooleDB D u v, wrapHashRE q)) : ℝ) ≤
        C * (((3 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ)) * S) :=
      hMt.trans (mul_le_mul_of_nonneg_left hmax hC.le)
    linarith
  · simp only [hsw, ↓reduceIte] at hMt ⊢
    set S := max 1 ((D.toGraphDB.graph.size : ℝ) ^ (2 - ε') + (q.size : ℝ) ^ (2 : ℕ))
    have h1S : (1 : ℝ) ≤ S := le_max_left _ _
    have hD_le_S : (D.toGraphDB.graph.size : ℝ) ≤ S := by
      by_cases hD0 : D.toGraphDB.graph.size = 0
      · rw [hD0]; simp; linarith
      · have hD1 : (1 : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ D.toGraphDB.graph.size)
        have hlin : (D.toGraphDB.graph.size : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) ^ (2 - ε') := by
          calc (D.toGraphDB.graph.size : ℝ) = (D.toGraphDB.graph.size : ℝ) ^ (1 : ℝ) :=
                (Real.rpow_one _).symm
            _ ≤ (D.toGraphDB.graph.size : ℝ) ^ (2 - ε') :=
                Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
        have hqnn : (0 : ℝ) ≤ (q.size : ℝ) ^ (2 : ℕ) := by positivity
        exact le_trans (by linarith) (le_max_right _ _)
    have hD'_pow : ((checkToBooleDB D u v).toGraphDB.graph.size : ℝ) ^ (2 - ε) ≤
        (3 : ℝ) ^ (2 : ℕ) * S := by
      have hD'_ge1 : (1 : ℝ) ≤ ((checkToBooleDB D u v).toGraphDB.graph.size : ℝ) := by
        have h1 : 1 ≤ (checkToBooleDB D u v).toGraphDB.graph.size := by
          have hv := (checkToBooleDB D u v).toGraphDB.graph.card_verts_le_size
          have hcard : (checkToBooleDB D u v).toGraphDB.graph.verts.card = D.numVerts + 2 := by
            have hV : (checkToBooleDB D u v).numVerts = D.numVerts + 2 := by
              dsimp only [checkToBooleDB_eq]; split_ifs <;> rfl
            simp [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq, hV]
          omega
        exact_mod_cast h1
      have hmaxD : (max 1 (D.toGraphDB.graph.size : ℝ)) ^ (2 - ε') ≤ S := by
        by_cases hD0 : D.toGraphDB.graph.size = 0
        · rw [hD0]; simp; linarith
        · have hD1 : (1 : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ D.toGraphDB.graph.size)
          rw [max_eq_right hD1]
          have hqnn : (0 : ℝ) ≤ (q.size : ℝ) ^ (2 : ℕ) := by positivity
          exact le_trans (by linarith) (le_max_right _ _)
      calc ((checkToBooleDB D u v).toGraphDB.graph.size : ℝ) ^ (2 - ε)
          ≤ ((checkToBooleDB D u v).toGraphDB.graph.size : ℝ) ^ (2 - ε') :=
            Real.rpow_le_rpow_of_exponent_le hD'_ge1 hexp_le
        _ ≤ (3 * max 1 (D.toGraphDB.graph.size : ℝ)) ^ (2 - ε') :=
            Real.rpow_le_rpow (by linarith) hD'_le hexp_nn
        _ = (3 : ℝ) ^ (2 - ε') * (max 1 (D.toGraphDB.graph.size : ℝ)) ^ (2 - ε') :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (3 : ℝ) ^ (2 : ℕ) * S := by
            have h3 : (3 : ℝ) ^ (2 - ε') ≤ (3 : ℝ) ^ (2 : ℕ) := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
            exact mul_le_mul h3 hmaxD (by positivity) (by positivity)
    have hq_sq : ((wrapHashRE q).size : ℝ) ^ (2 : ℕ) ≤ (9 : ℝ) ^ (2 : ℕ) * S := by
      have h1 : (q.size : ℝ) ^ (2 : ℕ) ≤ S := by
        have : (0 : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) ^ (2 - ε') := by positivity
        exact le_trans (by linarith) (le_max_right _ _)
      calc ((wrapHashRE q).size : ℝ) ^ (2 : ℕ)
          ≤ (9 * (q.size : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hq'_le 2
        _ = (9 : ℝ) ^ (2 : ℕ) * (q.size : ℝ) ^ (2 : ℕ) := by ring
        _ ≤ (9 : ℝ) ^ (2 : ℕ) * S := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hq_le_S : (q.size : ℝ) ≤ S := by
      have h1 : (q.size : ℝ) ≤ (q.size : ℝ) ^ (2 : ℕ) := by
        rw [sq]; exact le_mul_of_one_le_right (by linarith) hq1
      have hDnn : (0 : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) ^ (2 - ε') := by positivity
      exact le_trans (by linarith) (le_max_right _ _)
    have hmax : max 1 (((checkToBooleDB D u v).toGraphDB.graph.size : ℝ) ^ (2 - ε) +
        ((wrapHashRE q).size : ℝ) ^ (2 : ℕ)) ≤
        ((3 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ)) * S := by
      refine max_le ?_ (by linarith)
      have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ) := by norm_num
      exact one_le_mul_of_one_le_of_one_le h1 h1S
    have hMt' : (M.time (encodeDBQuery (checkToBooleDB D u v, wrapHashRE q)) : ℝ) ≤
        C * (((3 : ℝ) ^ (2 : ℕ) + (9 : ℝ) ^ (2 : ℕ)) * S) :=
      hMt.trans (mul_le_mul_of_nonneg_left hmax hC.le)
    linarith

/-- **Theorem 5.5** (`CCCheckLowerOVBoundsTheorem`): Even when restricted to sparse graph
databases (`|E| ≤ 2 |V|`), if any of `RPQ-Test`, `RPQ-Boole`, or `RPQ-Witness` can be solved in
time `O(|D|^{2 - ε} + |q|^2)` or `O(|D|^2 + |q|^{2 - ε})` for some `ε > 0`, then `OVHypothesis`
fails. -/
theorem ccCheckLowerOVBoundsTheorem :
    (∀ swap : Bool, ∀ ε : ℝ, 0 < ε →
      (∃ M : WordRAM,
        (∀ (D : AdjGraphDB (Fin 3)) (q : RE (Fin 3)) (u v : ℕ), IsSparseDB D →
          M.WordBounded (encodeTestInst (D, q, u, v)) ∧
          (M.evalRaw (encodeTestInst (D, q, u, v))).bankLen 0 = 1 ∧
          ((M.evalRaw (encodeTestInst (D, q, u, v))).read 0 0 = 1 ↔ rpqTestPred (D, q, u, v))) ∧
        (∃ C > 0, ∀ (D : AdjGraphDB (Fin 3)) (q : RE (Fin 3)) (u v : ℕ), IsSparseDB D →
          (M.time (encodeTestInst (D, q, u, v)) : ℝ) ≤
            C * max 1 (if swap then
                (D.toGraphDB.graph.size : ℝ) ^ (2 - ε) + (q.size : ℝ) ^ (2 : ℕ)
              else
                (D.toGraphDB.graph.size : ℝ) ^ (2 : ℕ) + (q.size : ℝ) ^ (2 - ε)))) →
      ¬ OVHypothesis) ∧
    (∀ swap : Bool, ∀ ε : ℝ, 0 < ε →
      (∃ M : WordRAM,
        (∀ (D : AdjGraphDB (Option (Fin 3))) (q : RE (Option (Fin 3))), IsSparseDB D →
          M.WordBounded (encodeDBQuery (D, q)) ∧
          (M.evalRaw (encodeDBQuery (D, q))).bankLen 0 = 1 ∧
          ((M.evalRaw (encodeDBQuery (D, q))).read 0 0 = 1 ↔ rpqBoolePred (D, q))) ∧
        (∃ C > 0, ∀ (D : AdjGraphDB (Option (Fin 3))) (q : RE (Option (Fin 3))), IsSparseDB D →
          (M.time (encodeDBQuery (D, q)) : ℝ) ≤
            C * max 1 (if swap then
                (D.toGraphDB.graph.size : ℝ) ^ (2 - ε) + (q.size : ℝ) ^ (2 : ℕ)
              else
                (D.toGraphDB.graph.size : ℝ) ^ (2 : ℕ) + (q.size : ℝ) ^ (2 - ε)))) →
      ¬ OVHypothesis) ∧
    (∀ swap : Bool, ∀ ε : ℝ, 0 < ε →
      (∃ M : WordRAM,
        (∀ (D : AdjGraphDB (Option (Fin 3))) (q : RE (Option (Fin 3))), IsSparseDB D →
          M.WordBounded (encodeDBQuery (D, q)) ∧
          IsRPQWitnessOutput (D, q) (M.evalRaw (encodeDBQuery (D, q)))) ∧
        (∃ C > 0, ∀ (D : AdjGraphDB (Option (Fin 3))) (q : RE (Option (Fin 3))), IsSparseDB D →
          (M.time (encodeDBQuery (D, q)) : ℝ) ≤
            C * max 1 (if swap then
                (D.toGraphDB.graph.size : ℝ) ^ (2 - ε) + (q.size : ℝ) ^ (2 : ℕ)
              else
                (D.toGraphDB.graph.size : ℝ) ^ (2 : ℕ) + (q.size : ℝ) ^ (2 - ε)))) →
      ¬ OVHypothesis) := by
  refine ⟨fun swap ε hε ⟨M, hdec, C, hC, htime⟩ ↦
      ov_lower_of_sparse_test swap ε hε M hdec C hC htime,
    fun swap ε hε ⟨M, hdec, C, hC, htime⟩ ↦
      ov_lower_of_sparse_boole swap ε hε M hdec C hC htime,
    fun swap ε hε ⟨M, hcomp, C, hC, htime⟩ ↦ ?_⟩
  apply ov_lower_of_sparse_boole swap ε hε (booleOfWitnessWrap M) _ (C + 1) (by positivity) _
  · intro D q hsp
    set inp := encodeDBQuery (D, q)
    obtain ⟨hwb, hlen, hiff, _⟩ := hcomp D q hsp
    rcases hpM : M.prog.exec inp .init with ⟨stM, sM, mM⟩
    have hrun : (booleOfWitnessWrap M).runInit inp =
        (stM.setReg M.prog.regBound 1, sM + 1, max mM 1) := by
      simp [WordRAM.runInit_eq,
        booleOfWitnessWrap_prog, hpM]
    have ht : (booleOfWitnessWrap M).time inp = M.time inp + 1 := by
      rw [WordRAM.time_eq, hrun, WordRAM.time_eq, WordRAM.runInit_eq, hpM]; dsimp only; omega
    have hwb' : (booleOfWitnessWrap M).WordBounded inp := by
      rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, hrun, ht]
      rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.runInit_eq, hpM] at hwb
      dsimp only at hwb ⊢
      have hmono : (inp.baseBound + M.time inp + 2) ^ M.wExp ≤
          (inp.baseBound + (M.time inp + 1) + 2) ^ M.wExp :=
        Nat.pow_le_pow_left (by omega) M.wExp
      exact max_le (hwb.trans hmono) (Nat.one_le_pow _ _ (by omega))
    have hread_eq : ((booleOfWitnessWrap M).evalRaw inp).read 0 0 = (M.evalRaw inp).read 0 0 := by
      change (M.evalRaw inp).bankLen 0 = 3 at hlen
      have h0 : 0 < M.outBanks := by
        by_contra hc
        simp [WordRAM.evalRaw_eq, WordRAM.runInit_eq, RAMInput.bankLen_eq, hc] at hlen
      rw [WordRAM.evalRaw_eq, WordRAM.evalRaw_eq, hrun, WordRAM.runInit_eq, hpM]
      have hlenM : stM.regs (M.outLenReg 0) = 3 := by
        simpa [WordRAM.evalRaw_eq, WordRAM.runInit_eq, hpM, RAMInput.bankLen_eq, h0] using hlen
      simp [booleOfWitnessWrap_outBanks, booleOfWitnessWrap_outLenReg,
        booleOfWitnessWrap_outBank, h0, hlenM]
    refine ⟨hwb', ?_, ?_⟩
    · rw [WordRAM.evalRaw_eq, hrun]; simp [booleOfWitnessWrap_outBanks,
        booleOfWitnessWrap_outLenReg, booleOfWitnessWrap_outBank]
    · rw [hread_eq]; exact hiff
  · intro D q hsp
    set inp := encodeDBQuery (D, q)
    rcases hpM : M.prog.exec inp .init with ⟨stM, sM, mM⟩
    have ht1 : (booleOfWitnessWrap M).time inp = M.time inp + 1 := by
      simp [WordRAM.time_eq, WordRAM.runInit_eq,
        booleOfWitnessWrap_prog, hpM]
      omega
    have htR : ((booleOfWitnessWrap M).time inp : ℝ) = (M.time inp : ℝ) + 1 := by exact_mod_cast ht1
    have h2 := htime D q hsp
    have hge1 : (1 : ℝ) ≤ max 1 (if swap then
        (D.toGraphDB.graph.size : ℝ) ^ (2 - ε) + (q.size : ℝ) ^ (2 : ℕ)
      else
        (D.toGraphDB.graph.size : ℝ) ^ (2 : ℕ) + (q.size : ℝ) ^ (2 - ε)) := le_max_left _ _
    linarith

end

end Papers.arxiv_2101_01945
