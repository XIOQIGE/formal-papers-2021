module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengbin Wang, Zhimin Wang, Guolong Cui,
   Shangshang Shi, Ruimin Shang, Lixin Fan, Wendong Li, Zhiqiang Wei, Yongjian Gu, "Fast
   Black-Box Quantum State Preparation Based on Linear Combination of Unitaries",
   arXiv:2105.06230, https://arxiv.org/abs/2105.06230, DOI:
   https://doi.org/10.1007/s11128-021-03203-z. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06230.StandardLCU
public import Papers.arxiv_2105_06230.ModifiedLCU
public import Papers.arxiv_2105_06230.TruncationError

/-!
# Complexity Analysis, Table 1–2 Gate Counts, and Section 5 Demonstration

This module formalizes Sections 4 and 5 of Wang et al., *"Fast Black-Box Quantum State Preparation
Based on Linear Combination of Unitaries"* (`arXiv:2105.06230`):

- **Unary Iteration Decomposition of Standard-LCU (Section 4, Table 1)**: an explicit binary-tree
  circuit `unarySelectCircuit` on `2^m + m + (m - 1) + 1` qubits (`n = 2^m` Data, `m` Control,
  `m - 1` clean ancillas, `1` Flag) using strictly `X`, `CNOT`, and `Toffoli` gates, proved
  functionally equivalent to Fig. 1 with exact gate counts `3n - 4` Toffolis (`n` leaf Toffolis
  and `n - 2` compute/uncompute pairs) and `n - 2` CNOTs.
- **Additional-Qubit Accounting Note (Table 1 & Table 2)**: explicit verification that Standard-LCU
  uses `m + 1 + (m - 1) = 2m = 2 log₂ n` additional qubits (rather than `2 log₂ n - 1` stated in
  Table 1), together with a degree-2 obstruction proving that at `m = 2` (`n = 4`) no read-only
  `{X, CNOT, Toffoli}` circuit with `0` ancillas (`2m - 1 = 3` additional qubits) can compute the
  `Select` multiplexer.
- **Modified-LCU Complexity (Section 4, Table 1)**: direct gate counts on
  `modTransduceCircuitDecomp n` proving `n` Toffoli gates, `4n` CNOT gates, and `n + 2` additional
  qubits.
- **Nielsen–Chuang V-Chain `k`-Controlled NOT and Table 2 Reflection Complexity**: explicit
  `mcnotVChain` circuit using `2k - 3` Toffoli gates and `k - 2` clean ancillas, instantiated for
  the oracle (`O_f`) and diffusion (`O_0`) reflections of both algorithms.
- **Section 5 Demonstration & Joint Non-Vacuity Witnesses**: exact verification of the state
  `|φ⟩ = 5^{-1/2}(|0⟩ + 2|1⟩)` with 1-round amplified success probabilities `1445/1458 ≈ 99.11%`
  (Standard-LCU) and `1805/2048 ≈ 88.13%` (Modified-LCU), plus a non-degenerate `d = 4, n = 4`
  witness inhabiting all headline theorems jointly.
-/

open Cslib.Quantum Real

namespace Papers.arxiv_2105_06230

public section

/-! ### Unary Iteration Decomposition of Standard-LCU (Section 4, Table 1) -/

/-- Wire index type for a recursive unary-iteration subtree of height `k`:
`2^k` Data wires, `k` Control wires, `k` clean Ancilla wires, `1` Active wire, and `1` Flag wire. -/
private abbrev UnarySubWires (k : ℕ) :=
  Fin (2 ^ k) ⊕ Fin k ⊕ Fin k ⊕ Unit ⊕ Unit

private def uData {k : ℕ} (i : Fin (2 ^ k)) : UnarySubWires k := Sum.inl i
private def uCtrl {k : ℕ} (r : Fin k) : UnarySubWires k := Sum.inr (Sum.inl r)
private def uAnc {k : ℕ} (a : Fin k) : UnarySubWires k := Sum.inr (Sum.inr (Sum.inl a))
private def uActive {k : ℕ} : UnarySubWires k := Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
private def uFlag {k : ℕ} : UnarySubWires k := Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))

private def unaryChildEmb (k : ℕ) (side : Bool) : UnarySubWires k ↪ UnarySubWires (k + 1) :=
  ⟨fun x =>
      match x with
      | Sum.inl i =>
        uData ⟨(if side then 2 ^ k else 0) + i.val, by
          have hi := i.isLt
          have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
          cases side <;> simp <;> omega⟩
      | Sum.inr (Sum.inl r) => uCtrl r.succ
      | Sum.inr (Sum.inr (Sum.inl a)) => uAnc a.succ
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => uAnc ⟨0, Nat.succ_pos k⟩
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => uFlag, by
    intro a b hab
    rcases a with i | r | a | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
      rcases b with j | s | b | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
      simp only [uData, uCtrl, uAnc, uFlag, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at hab
    · congr 1
      apply Fin.ext
      have hval := congrArg Fin.val hab
      dsimp only at hval
      cases side <;> simp at hval <;> omega
    · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.succ_injective _ hab)
    · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Fin.succ_injective _ hab)
    · have hval := congrArg Fin.val hab
      simp at hval
    · have hval := congrArg Fin.val hab
      simp at hval
    · rfl
    · rfl⟩

/-- Recursive unary-iteration subtree of height `k` on arbitrary ambient register `Fin N`:
uses `3 * 2^k - 2` Toffoli gates (`2^k` leaf Toffolis and `2^k - 1` compute/uncompute pairs)
and `2^k - 1` CNOT gates. -/
private noncomputable def unarySubtree : ∀ (k : ℕ) {N : ℕ}, (UnarySubWires k ↪ Fin N) → Circuit N
  | 0, _, w =>
    [toffoliPlaced (w uActive) (w (uData ⟨0, by norm_num⟩)) (w uFlag)
      (fun h => by cases w.injective h)
      (fun h => by cases w.injective h)
      (fun h => by cases w.injective h)]
  | k + 1, _, w =>
    [notPlaced (w (uCtrl 0)),
     toffoliPlaced (w uActive) (w (uCtrl 0)) (w (uAnc 0))
       (fun h => by cases w.injective h)
       (fun h => by cases w.injective h)
       (fun h => by cases w.injective h)] ++
    unarySubtree k ((unaryChildEmb k false).trans w) ++
    [cnotPlaced (w uActive) (w (uAnc 0)) (fun h => by cases w.injective h)] ++
    unarySubtree k ((unaryChildEmb k true).trans w) ++
    [notPlaced (w (uCtrl 0)),
     toffoliPlaced (w uActive) (w (uCtrl 0)) (w (uAnc 0))
       (fun h => by cases w.injective h)
       (fun h => by cases w.injective h)
       (fun h => by cases w.injective h)]

private theorem toffoliCount_unarySubtree (k : ℕ) {N : ℕ} (w : UnarySubWires k ↪ Fin N) :
    toffoliCount (unarySubtree k w) = 3 * 2 ^ k - 2 := by
  induction k with
  | zero =>
    simp [unarySubtree]
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    simp only [unarySubtree, toffoliCount_append]
    have h2 : toffoliCount
        [notPlaced (w (uCtrl 0)),
         toffoliPlaced (w uActive) (w (uCtrl 0)) (w (uAnc 0))
           (fun h => by cases w.injective h)
           (fun h => by cases w.injective h)
           (fun h => by cases w.injective h)] = 1 := by
      have : ([notPlaced (w (uCtrl 0)),
          toffoliPlaced (w uActive) (w (uCtrl 0)) (w (uAnc 0))
            (fun h => by cases w.injective h)
            (fun h => by cases w.injective h)
            (fun h => by cases w.injective h)] : Circuit N) =
          [notPlaced (w (uCtrl 0))] ++
            [toffoliPlaced (w uActive) (w (uCtrl 0)) (w (uAnc 0))
              (fun h => by cases w.injective h)
              (fun h => by cases w.injective h)
              (fun h => by cases w.injective h)] := rfl
      rw [this, toffoliCount_append, toffoliCount_notPlaced, toffoliCount_toffoliPlaced]
    rw [h2, ih, ih, toffoliCount_cnotPlaced]
    rw [pow_succ]
    omega

private theorem cnotCount_unarySubtree (k : ℕ) {N : ℕ} (w : UnarySubWires k ↪ Fin N) :
    cnotCount (unarySubtree k w) = 2 ^ k - 1 := by
  induction k with
  | zero =>
    simp [unarySubtree]
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    simp only [unarySubtree, cnotCount_append]
    have h2 : cnotCount
        [notPlaced (w (uCtrl 0)),
         toffoliPlaced (w uActive) (w (uCtrl 0)) (w (uAnc 0))
           (fun h => by cases w.injective h)
           (fun h => by cases w.injective h)
           (fun h => by cases w.injective h)] = 0 := by
      have : ([notPlaced (w (uCtrl 0)),
          toffoliPlaced (w uActive) (w (uCtrl 0)) (w (uAnc 0))
            (fun h => by cases w.injective h)
            (fun h => by cases w.injective h)
            (fun h => by cases w.injective h)] : Circuit N) =
          [notPlaced (w (uCtrl 0))] ++
            [toffoliPlaced (w uActive) (w (uCtrl 0)) (w (uAnc 0))
              (fun h => by cases w.injective h)
              (fun h => by cases w.injective h)
              (fun h => by cases w.injective h)] := rfl
      rw [this, cnotCount_append, cnotCount_notPlaced, cnotCount_toffoliPlaced]
    rw [h2, ih, ih, cnotCount_cnotPlaced]
    rw [pow_succ]
    omega

private theorem eval_unarySubtree_ket (k : ℕ) {N : ℕ} (w : UnarySubWires k ↪ Fin N)
    (z : Fin N → Bool) (hanc : ∀ a : Fin k, z (w (uAnc a)) = false) :
    Circuit.eval (unarySubtree k w) (ket z) =
      ket (Function.update z (w uFlag)
        (xor (z (w uFlag))
          (z (w uActive) && z (w (uData (bigEndianEquiv k fun r => z (w (uCtrl r)))))))) := by
  induction k generalizing z with
  | zero =>
    simp only [unarySubtree, Circuit.eval_cons, Circuit.eval_nil, eval_toffoliPlaced_ket]
    congr 1
    have h0 : (bigEndianEquiv 0 fun r => z (w (uCtrl r))) = ⟨0, by norm_num⟩ :=
      Fin.ext (by have := (bigEndianEquiv 0 fun r => z (w (uCtrl r))).isLt; omega)
    rw [h0]
  | succ k ih =>
    have hne_ca : w (uCtrl 0) ≠ w (uAnc 0) := fun h => by cases w.injective h
    have hne_aa : w uActive ≠ w (uAnc 0) := fun h => by cases w.injective h
    have hne_ac : w uActive ≠ w (uCtrl 0) := fun h => by cases w.injective h
    have hne_af : w uActive ≠ w uFlag := fun h => by cases w.injective h
    have hne_cf : w (uCtrl 0) ≠ w uFlag := fun h => by cases w.injective h
    have hne_anf : w (uAnc 0) ≠ w uFlag := fun h => by cases w.injective h
    have hne_cs : ∀ r : Fin k, w (uCtrl r.succ) ≠ w (uCtrl 0) := fun r h => by
      have h' := w.injective h
      simp only [uCtrl, Sum.inr.injEq, Sum.inl.injEq] at h'
      exact Fin.succ_ne_zero r h'
    have hne_as : ∀ a : Fin k, w (uAnc a.succ) ≠ w (uAnc 0) := fun a h => by
      have h' := w.injective h
      simp only [uAnc, Sum.inr.injEq, Sum.inl.injEq] at h'
      exact Fin.succ_ne_zero a h'
    have hne_as_c : ∀ a : Fin k, w (uAnc a.succ) ≠ w (uCtrl 0) := fun a h => by cases w.injective h
    have hne_as_f : ∀ a : Fin k, w (uAnc a.succ) ≠ w uFlag := fun a h => by cases w.injective h
    have hne_cs_a : ∀ r : Fin k, w (uCtrl r.succ) ≠ w (uAnc 0) := fun r h => by cases w.injective h
    have hne_cs_f : ∀ r : Fin k, w (uCtrl r.succ) ≠ w uFlag := fun r h => by cases w.injective h
    have hne_df : ∀ i : Fin (2 ^ (k + 1)), w (uData i) ≠ w uFlag :=
      fun i h => by cases w.injective h
    have hne_dc : ∀ i : Fin (2 ^ (k + 1)), w (uData i) ≠ w (uCtrl 0) :=
      fun i h => by cases w.injective h
    have hne_da : ∀ i : Fin (2 ^ (k + 1)), w (uData i) ≠ w (uAnc 0) :=
      fun i h => by cases w.injective h
    simp only [unarySubtree, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
    rw [eval_notPlaced_ket, eval_toffoliPlaced_ket]
    set z1 := Function.update z (w (uCtrl 0)) (!z (w (uCtrl 0)))
    set a1 := z (w uActive) && !z (w (uCtrl 0))
    have hz1_act : z1 (w uActive) = z (w uActive) := Function.update_of_ne hne_ac _ z
    have hz1_c0 : z1 (w (uCtrl 0)) = !z (w (uCtrl 0)) := Function.update_self _ _ z
    have hz1_anc0 : z1 (w (uAnc 0)) = false := by
      dsimp only [z1]
      rw [Function.update_of_ne hne_ca.symm, hanc 0]
    have hz2_eq : Function.update z1 (w (uAnc 0))
        (xor (z1 (w (uAnc 0))) (z1 (w uActive) && z1 (w (uCtrl 0)))) =
        Function.update z1 (w (uAnc 0)) a1 := by
      rw [hz1_anc0, hz1_act, hz1_c0, Bool.false_xor]
    rw [hz2_eq]
    set z2 := Function.update z1 (w (uAnc 0)) a1
    have hz2_anc : ∀ a : Fin k, z2 (((unaryChildEmb k false).trans w) (uAnc a)) = false := by
      intro a
      change z2 (w (uAnc a.succ)) = false
      dsimp only [z2, z1]
      rw [Function.update_of_ne (hne_as a), Function.update_of_ne (hne_as_c a), hanc a.succ]
    rw [ih ((unaryChildEmb k false).trans w) z2 hz2_anc]
    have hchild_ctrl_f : ∀ r : Fin k,
        z2 (((unaryChildEmb k false).trans w) (uCtrl r)) = z (w (uCtrl r.succ)) := by
      intro r
      change z2 (w (uCtrl r.succ)) = z (w (uCtrl r.succ))
      dsimp only [z2, z1]
      rw [Function.update_of_ne (hne_cs_a r), Function.update_of_ne (hne_cs r)]
    set tailVal := bigEndianEquiv k fun r => z (w (uCtrl r.succ))
    have hbe_f : (bigEndianEquiv k fun r => z2 (((unaryChildEmb k false).trans w) (uCtrl r))) =
        tailVal := by
      congr 1; funext r; exact hchild_ctrl_f r
    have hflag_f : (((unaryChildEmb k false).trans w) uFlag) = w uFlag := rfl
    have hact_f : z2 (((unaryChildEmb k false).trans w) uActive) = a1 := by
      change z2 (w (uAnc 0)) = a1
      exact Function.update_self _ _ z1
    have hdata_f : z2 (((unaryChildEmb k false).trans w) (uData tailVal)) =
        z (w (uData ⟨tailVal.val, by
          have := tailVal.isLt; have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
          omega⟩)) := by
      change z2 (w (uData ⟨0 + tailVal.val, _⟩)) = _
      dsimp only [z2, z1]
      rw [Function.update_of_ne (hne_da _), Function.update_of_ne (hne_dc _)]
      congr 3; apply Fin.ext; simp
    have hz2_flag : z2 (w uFlag) = z (w uFlag) := by
      dsimp only [z2, z1]
      rw [Function.update_of_ne hne_anf.symm, Function.update_of_ne hne_cf.symm]
    rw [hbe_f, hflag_f, hact_f, hdata_f, hz2_flag]
    set f1 := xor (z (w uFlag))
      (a1 && z (w (uData ⟨tailVal.val, by
        have := tailVal.isLt; have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
        omega⟩)))
    set z3 := Function.update z2 (w uFlag) f1
    rw [eval_cnotPlaced_ket]
    have hz3_act : z3 (w uActive) = z (w uActive) := by
      dsimp only [z3, z2]
      rw [Function.update_of_ne hne_af, Function.update_of_ne hne_aa, hz1_act]
    have hz3_anc0 : z3 (w (uAnc 0)) = a1 := by
      dsimp only [z3, z2]
      rw [Function.update_of_ne hne_anf, Function.update_self]
    have ha2 : xor a1 (z (w uActive)) = (z (w uActive) && z (w (uCtrl 0))) := by
      dsimp only [a1]
      cases z (w uActive) <;> cases z (w (uCtrl 0)) <;> rfl
    set a2 := z (w uActive) && z (w (uCtrl 0))
    have hz4_eq : Function.update z3 (w (uAnc 0)) (xor (z3 (w (uAnc 0))) (z3 (w uActive))) =
        Function.update z3 (w (uAnc 0)) a2 := by
      rw [hz3_anc0, hz3_act, ha2]
    rw [hz4_eq]
    set z4 := Function.update z3 (w (uAnc 0)) a2
    have hz4_anc : ∀ a : Fin k, z4 (((unaryChildEmb k true).trans w) (uAnc a)) = false := by
      intro a
      change z4 (w (uAnc a.succ)) = false
      dsimp only [z4, z3, z2, z1]
      rw [Function.update_of_ne (hne_as a), Function.update_of_ne (hne_as_f a),
        Function.update_of_ne (hne_as a), Function.update_of_ne (hne_as_c a), hanc a.succ]
    rw [ih ((unaryChildEmb k true).trans w) z4 hz4_anc]
    have hchild_ctrl_t : ∀ r : Fin k,
        z4 (((unaryChildEmb k true).trans w) (uCtrl r)) = z (w (uCtrl r.succ)) := by
      intro r
      change z4 (w (uCtrl r.succ)) = z (w (uCtrl r.succ))
      dsimp only [z4, z3, z2, z1]
      rw [Function.update_of_ne (hne_cs_a r), Function.update_of_ne (hne_cs_f r),
        Function.update_of_ne (hne_cs_a r), Function.update_of_ne (hne_cs r)]
    have hbe_t : (bigEndianEquiv k fun r => z4 (((unaryChildEmb k true).trans w) (uCtrl r))) =
        tailVal := by
      congr 1; funext r; exact hchild_ctrl_t r
    have hflag_t : (((unaryChildEmb k true).trans w) uFlag) = w uFlag := rfl
    have hact_t : z4 (((unaryChildEmb k true).trans w) uActive) = a2 := by
      change z4 (w (uAnc 0)) = a2
      exact Function.update_self _ _ z3
    have hdata_t : z4 (((unaryChildEmb k true).trans w) (uData tailVal)) =
        z (w (uData ⟨2 ^ k + tailVal.val, by
          have := tailVal.isLt; have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
          omega⟩)) := by
      change z4 (w (uData ⟨2 ^ k + tailVal.val, _⟩)) = _
      dsimp only [z4, z3, z2, z1]
      rw [Function.update_of_ne (hne_da _), Function.update_of_ne (hne_df _),
        Function.update_of_ne (hne_da _), Function.update_of_ne (hne_dc _)]
    have hz4_flag : z4 (w uFlag) = f1 := by
      dsimp only [z4, z3]
      rw [Function.update_of_ne hne_anf.symm, Function.update_self]
    rw [hbe_t, hflag_t, hact_t, hdata_t, hz4_flag, eval_notPlaced_ket, eval_toffoliPlaced_ket]
    congr 1
    funext q
    by_cases hq_anc : q = w (uAnc 0)
    · subst hq_anc
      dsimp only [z4, z3, z2]
      rw [Function.update_self, Function.update_of_ne hne_anf, Function.update_of_ne hne_ca.symm,
        Function.update_of_ne hne_anf, Function.update_self, Function.update_self,
        Function.update_of_ne hne_ac, Function.update_of_ne hne_af, Function.update_of_ne hne_aa,
        Function.update_of_ne hne_af, Function.update_of_ne hne_aa, hz1_act,
        Function.update_of_ne hne_cf, Function.update_of_ne hne_ca, Function.update_of_ne hne_cf,
        Function.update_of_ne hne_ca, hz1_c0, Bool.not_not, Bool.xor_self, hanc 0]
    · rw [Function.update_of_ne hq_anc]
      by_cases hq_c : q = w (uCtrl 0)
      · subst hq_c
        dsimp only [z4, z3, z2]
        rw [Function.update_self, Function.update_of_ne hne_cf, Function.update_of_ne hne_ca,
          Function.update_of_ne hne_cf, Function.update_of_ne hne_ca, hz1_c0, Bool.not_not,
          Function.update_of_ne hne_cf]
      · rw [Function.update_of_ne hq_c]
        by_cases hq_f : q = w uFlag
        · subst hq_f
          rw [Function.update_self, Function.update_self]
          have hbe_full := val_bigEndianEquiv_succ (fun r : Fin (k + 1) => z (w (uCtrl r)))
          have htail_eq : Fin.tail (fun r : Fin (k + 1) => z (w (uCtrl r))) =
              fun r : Fin k => z (w (uCtrl r.succ)) := rfl
          rw [htail_eq] at hbe_full
          cases hc0 : z (w (uCtrl 0))
          · have hidx : (bigEndianEquiv (k + 1) fun r => z (w (uCtrl r))) =
                ⟨tailVal.val, by
                  have := tailVal.isLt
                  have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
                  omega⟩ := by
              apply Fin.ext
              simpa [hc0] using hbe_full
            rw [hidx]
            simp [f1, a1, a2, hc0]
          · have hidx : (bigEndianEquiv (k + 1) fun r => z (w (uCtrl r))) =
                ⟨2 ^ k + tailVal.val, by
                  have := tailVal.isLt
                  have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
                  omega⟩ := by
              apply Fin.ext
              simpa [hc0] using hbe_full
            rw [hidx]
            simp [f1, a1, a2, hc0]
        · dsimp only [z4, z3, z2, z1]
          rw [Function.update_of_ne hq_f, Function.update_of_ne hq_anc,
            Function.update_of_ne hq_f, Function.update_of_ne hq_anc,
            Function.update_of_ne hq_c, Function.update_of_ne hq_f]

/-- Embedding of the `2^m` Data qubits into
`[Data (2^m) | Control (m) | Anc (m - 1) | Flag (1)]`. -/
def unaryDataEmb (m : ℕ) : Fin (2 ^ m) ↪ Fin (2 ^ m + m + (m - 1) + 1) :=
  ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩

@[simp] theorem val_unaryDataEmb (m : ℕ) (i : Fin (2 ^ m)) : (unaryDataEmb m i).val = i.val := by
  rfl

/-- Embedding of the `m` Control qubits into
`[Data (2^m) | Control (m) | Anc (m - 1) | Flag (1)]`. -/
def unaryCtrlEmb (m : ℕ) : Fin m ↪ Fin (2 ^ m + m + (m - 1) + 1) :=
  ⟨fun r => ⟨2 ^ m + r.val, by omega⟩, fun i j h => Fin.ext (by
    have h' : 2 ^ m + i.val = 2 ^ m + j.val := by simpa using congrArg Fin.val h
    omega)⟩

@[simp] theorem val_unaryCtrlEmb (m : ℕ) (r : Fin m) :
    (unaryCtrlEmb m r).val = 2 ^ m + r.val := by rfl

/-- Embedding of the `m - 1` clean Ancilla qubits into
`[Data (2^m) | Control (m) | Anc (m - 1) | Flag (1)]`. -/
def unaryAncEmb (m : ℕ) : Fin (m - 1) ↪ Fin (2 ^ m + m + (m - 1) + 1) :=
  ⟨fun a => ⟨2 ^ m + m + a.val, by omega⟩, fun i j h => Fin.ext (by
    have h' : 2 ^ m + m + i.val = 2 ^ m + m + j.val := by simpa using congrArg Fin.val h
    omega)⟩

@[simp] theorem val_unaryAncEmb (m : ℕ) (a : Fin (m - 1)) :
    (unaryAncEmb m a).val = 2 ^ m + m + a.val := by rfl

/-- The Flag qubit index in `[Data (2^m) | Control (m) | Anc (m - 1) | Flag (1)]`. -/
def unaryFlagWire (m : ℕ) : Fin (2 ^ m + m + (m - 1) + 1) :=
  ⟨2 ^ m + m + (m - 1), by omega⟩

@[simp] theorem val_unaryFlagWire (m : ℕ) :
    (unaryFlagWire m).val = 2 ^ m + m + (m - 1) := by rfl

private def unaryRootEmb (m : ℕ) (hm : 1 ≤ m) (side : Bool) :
    UnarySubWires (m - 1) ↪ Fin (2 ^ m + m + (m - 1) + 1) :=
  ⟨fun x =>
      match x with
      | Sum.inl i =>
        unaryDataEmb m ⟨(if side then 2 ^ (m - 1) else 0) + i.val, by
          have hi := i.isLt
          have hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
            simp [pow_succ, mul_two]
          cases side <;> simp <;> omega⟩
      | Sum.inr (Sum.inl r) => unaryCtrlEmb m ⟨r.val + 1, by omega⟩
      | Sum.inr (Sum.inr (Sum.inl a)) => unaryAncEmb m a
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => unaryCtrlEmb m ⟨0, by omega⟩
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => unaryFlagWire m, by
    intro a b hab
    have hval := congrArg Fin.val hab
    have hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      simp [pow_succ, mul_two]
    rcases a with i | r | a | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
      rcases b with j | s | b | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
      dsimp only at hval <;>
      simp only [val_unaryDataEmb, val_unaryCtrlEmb, val_unaryAncEmb, val_unaryFlagWire] at hval
    · congr 1; apply Fin.ext; cases side <;> simp at hval <;> omega
    · cases side <;> simp at hval <;> omega
    · cases side <;> simp at hval <;> omega
    · cases side <;> simp at hval <;> omega
    · cases side <;> simp at hval <;> omega
    · cases side <;> simp at hval <;> omega
    · congr 2; apply Fin.ext; omega
    · omega
    · omega
    · omega
    · cases side <;> simp at hval <;> omega
    · omega
    · congr 3; apply Fin.ext; omega
    · omega
    · omega
    · cases side <;> simp at hval <;> omega
    · omega
    · omega
    · rfl
    · omega
    · cases side <;> simp at hval <;> omega
    · omega
    · omega
    · omega
    · rfl⟩

/-- **Section 4 Unary Iteration Selector**: explicit `{X, CNOT, Toffoli}` decomposition of the
`n = 2^m` `(m + 1)`-controlled NOT gates of Fig. 1 using `m - 1` clean ancillas, `3n - 4`
Toffoli gates, and `n - 2` CNOT gates. -/
noncomputable def unarySelectCircuit (m : ℕ) (hm : 1 ≤ m) :
    Circuit (2 ^ m + m + (m - 1) + 1) :=
  [notPlaced (unaryCtrlEmb m ⟨0, by omega⟩)] ++
    unarySubtree (m - 1) (unaryRootEmb m hm false) ++
  [notPlaced (unaryCtrlEmb m ⟨0, by omega⟩)] ++
    unarySubtree (m - 1) (unaryRootEmb m hm true)

/-- **Section 4 Unary Iteration Transduction Circuit**: `A_std† · unarySelectCircuit · A_std`
on `2^m + m + (m - 1) + 1` qubits (`2m` additional qubits beyond the `n = 2^m` Data qubits). -/
noncomputable def unaryTransduceCircuit (m : ℕ) (hm : 1 ≤ m) :
    Circuit (2 ^ m + m + (m - 1) + 1) :=
  Circuit.mapWires (unaryCtrlEmb m) (stdPrepareCircuit m) ++
    unarySelectCircuit m hm ++
    circuitAdj (Circuit.mapWires (unaryCtrlEmb m) (stdPrepareCircuit m))

/-- **Functional correctness of `unarySelectCircuit` (Section 4)**: on any computational basis
state with clean `|0^{m-1}⟩` ancillas, `unarySelectCircuit m hm` flips `Flag` iff
`Data[val(Control)] = true` and restores all Control, Data, and Ancilla qubits cleanly. -/
theorem eval_unarySelectCircuit_ket (m : ℕ) (hm : 1 ≤ m)
    (z : Fin (2 ^ m + m + (m - 1) + 1) → Bool)
    (hanc : ∀ a : Fin (m - 1), z (unaryAncEmb m a) = false) :
    Circuit.eval (unarySelectCircuit m hm) (ket z) =
      ket (Function.update z (unaryFlagWire m)
        (xor (z (unaryFlagWire m))
          (z (unaryDataEmb m (bigEndianEquiv m fun r => z (unaryCtrlEmb m r)))))) := by
  unfold unarySelectCircuit
  simp only [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
  rw [eval_notPlaced_ket]
  set c0w := unaryCtrlEmb m ⟨0, by omega⟩
  set z1 := Function.update z c0w (!z c0w)
  have hne_c0_anc : ∀ a : Fin (m - 1), unaryAncEmb m a ≠ c0w := fun a h => by
    have hv := congrArg Fin.val h; simp [c0w] at hv; omega
  have hne_c0_flag : unaryFlagWire m ≠ c0w := fun h => by
    have hv := congrArg Fin.val h; simp [c0w] at hv; omega
  have hne_c0_data : ∀ i : Fin (2 ^ m), unaryDataEmb m i ≠ c0w := fun i h => by
    have hv := congrArg Fin.val h; simp [c0w] at hv; omega
  have hne_c0_cs : ∀ r : Fin (m - 1), unaryCtrlEmb m ⟨r.val + 1, by omega⟩ ≠ c0w := fun r h => by
    have hv := congrArg Fin.val h; simp [c0w] at hv
  have hne_flag_anc : ∀ a : Fin (m - 1), unaryAncEmb m a ≠ unaryFlagWire m := fun a h => by
    have hv := congrArg Fin.val h; simp at hv; omega
  have hne_flag_data : ∀ i : Fin (2 ^ m), unaryDataEmb m i ≠ unaryFlagWire m := fun i h => by
    have hv := congrArg Fin.val h; simp at hv; omega
  have hne_flag_cs : ∀ r : Fin (m - 1),
      unaryCtrlEmb m ⟨r.val + 1, by omega⟩ ≠ unaryFlagWire m := fun r h => by
    have hv := congrArg Fin.val h; simp at hv; omega
  have hz1_anc : ∀ a : Fin (m - 1), z1 (unaryRootEmb m hm false (uAnc a)) = false := by
    intro a
    change z1 (unaryAncEmb m a) = false
    dsimp only [z1]
    rw [Function.update_of_ne (hne_c0_anc a), hanc a]
  rw [eval_unarySubtree_ket (m - 1) (unaryRootEmb m hm false) z1 hz1_anc]
  set tailVal := bigEndianEquiv (m - 1) fun r => z (unaryCtrlEmb m ⟨r.val + 1, by omega⟩)
  have hbe_f : (bigEndianEquiv (m - 1) fun r => z1 (unaryRootEmb m hm false (uCtrl r))) =
      tailVal := by
    congr 1; funext r
    change z1 (unaryCtrlEmb m ⟨r.val + 1, by omega⟩) = _
    dsimp only [z1]
    rw [Function.update_of_ne (hne_c0_cs r)]
  have hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [pow_succ, mul_two]
  have hflag_f : unaryRootEmb m hm false uFlag = unaryFlagWire m := rfl
  have hact_f : z1 (unaryRootEmb m hm false uActive) = !z c0w := by
    change z1 c0w = !z c0w
    exact Function.update_self _ _ z
  have hdata_f : z1 (unaryRootEmb m hm false (uData tailVal)) =
      z (unaryDataEmb m ⟨tailVal.val, by have := tailVal.isLt; omega⟩) := by
    change z1 (unaryDataEmb m ⟨0 + tailVal.val, _⟩) = _
    dsimp only [z1]
    rw [Function.update_of_ne (hne_c0_data _)]
    congr 2; apply Fin.ext; simp
  have hz1_flag : z1 (unaryFlagWire m) = z (unaryFlagWire m) :=
    Function.update_of_ne hne_c0_flag _ z
  rw [hbe_f, hflag_f, hact_f, hdata_f, hz1_flag, eval_notPlaced_ket]
  set f1 := xor (z (unaryFlagWire m))
    ((!z c0w) && z (unaryDataEmb m ⟨tailVal.val, by have := tailVal.isLt; omega⟩))
  set z2 := Function.update z1 (unaryFlagWire m) f1
  have hz2_c0 : z2 c0w = !z c0w := by
    dsimp only [z2, z1]
    rw [Function.update_of_ne hne_c0_flag.symm, Function.update_self]
  set z3 := Function.update z2 c0w (!z2 c0w)
  have hz3_anc : ∀ a : Fin (m - 1), z3 (unaryRootEmb m hm true (uAnc a)) = false := by
    intro a
    change z3 (unaryAncEmb m a) = false
    dsimp only [z3, z2, z1]
    rw [Function.update_of_ne (hne_c0_anc a), Function.update_of_ne (hne_flag_anc a),
      Function.update_of_ne (hne_c0_anc a), hanc a]
  rw [eval_unarySubtree_ket (m - 1) (unaryRootEmb m hm true) z3 hz3_anc]
  have hbe_t : (bigEndianEquiv (m - 1) fun r => z3 (unaryRootEmb m hm true (uCtrl r))) =
      tailVal := by
    congr 1; funext r
    change z3 (unaryCtrlEmb m ⟨r.val + 1, by omega⟩) = _
    dsimp only [z3, z2, z1]
    rw [Function.update_of_ne (hne_c0_cs r), Function.update_of_ne (hne_flag_cs r),
      Function.update_of_ne (hne_c0_cs r)]
  have hflag_t : unaryRootEmb m hm true uFlag = unaryFlagWire m := rfl
  have hact_t : z3 (unaryRootEmb m hm true uActive) = z c0w := by
    change z3 c0w = z c0w
    dsimp only [z3]
    rw [Function.update_self, hz2_c0, Bool.not_not]
  have hdata_t : z3 (unaryRootEmb m hm true (uData tailVal)) =
      z (unaryDataEmb m ⟨2 ^ (m - 1) + tailVal.val, by have := tailVal.isLt; omega⟩) := by
    change z3 (unaryDataEmb m ⟨2 ^ (m - 1) + tailVal.val, _⟩) = _
    dsimp only [z3, z2, z1]
    rw [Function.update_of_ne (hne_c0_data _), Function.update_of_ne (hne_flag_data _),
      Function.update_of_ne (hne_c0_data _)]
  have hz3_flag : z3 (unaryFlagWire m) = f1 := by
    dsimp only [z3, z2]
    rw [Function.update_of_ne hne_c0_flag, Function.update_self]
  rw [hbe_t, hflag_t, hact_t, hdata_t, hz3_flag]
  congr 1
  funext q
  by_cases hqf : q = unaryFlagWire m
  · subst hqf
    rw [Function.update_self, Function.update_self]
    have hval_full : (bigEndianEquiv m fun r => z (unaryCtrlEmb m r)).val =
        (z c0w).toNat * 2 ^ (m - 1) + tailVal.val := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hsucc := val_bigEndianEquiv_succ (fun r : Fin (k + 1) => z (unaryCtrlEmb (k + 1) r))
      have htail_eq : (Fin.tail fun r : Fin (k + 1) => z (unaryCtrlEmb (k + 1) r)) =
          fun r : Fin k => z (unaryCtrlEmb (k + 1) ⟨r.val + 1, by omega⟩) := by
        funext r; rfl
      rw [htail_eq] at hsucc
      simpa [c0w, tailVal] using hsucc
    cases hc0 : z c0w
    · have hidx : (bigEndianEquiv m fun r => z (unaryCtrlEmb m r)) =
          ⟨tailVal.val, by have := tailVal.isLt; omega⟩ := by
        apply Fin.ext; simpa [hc0] using hval_full
      rw [hidx]; simp [f1, hc0]
    · have hidx : (bigEndianEquiv m fun r => z (unaryCtrlEmb m r)) =
          ⟨2 ^ (m - 1) + tailVal.val, by have := tailVal.isLt; omega⟩ := by
        apply Fin.ext; simpa [hc0] using hval_full
      rw [hidx]; simp [f1, hc0]
  · rw [Function.update_of_ne hqf, Function.update_of_ne hqf]
    by_cases hqc : q = c0w
    · subst hqc
      dsimp only [z3]
      rw [Function.update_self, hz2_c0, Bool.not_not]
    · dsimp only [z3, z2, z1]
      rw [Function.update_of_ne hqc, Function.update_of_ne hqf, Function.update_of_ne hqc]

/-- **Table 1 Toffoli count for Standard-LCU (`3n - 4`)**:
for `n = 2^m` (`m ≥ 1`), `unarySelectCircuit m hm` uses exactly `3 * 2^m - 4` Toffoli gates. -/
theorem toffoliCount_unarySelectCircuit (m : ℕ) (hm : 1 ≤ m) :
    toffoliCount (unarySelectCircuit m hm) = 3 * 2 ^ m - 4 := by
  unfold unarySelectCircuit
  simp only [toffoliCount_append, toffoliCount_notPlaced, toffoliCount_unarySubtree, zero_add]
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [pow_succ, mul_comm]
  have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow (m - 1) 2 (by norm_num)
  omega

/-- **Table 1 CNOT count for Standard-LCU (`n - 2`)**:
for `n = 2^m` (`m ≥ 1`), `unarySelectCircuit m hm` uses exactly `2^m - 2` CNOT gates. -/
theorem cnotCount_unarySelectCircuit (m : ℕ) (hm : 1 ≤ m) :
    cnotCount (unarySelectCircuit m hm) = 2 ^ m - 2 := by
  unfold unarySelectCircuit
  simp only [cnotCount_append, cnotCount_notPlaced, cnotCount_unarySubtree, zero_add]
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [pow_succ, mul_comm]
  have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow (m - 1) 2 (by norm_num)
  omega

/-- **Table 1 full Standard-LCU transduction gate counts**:
`unaryTransduceCircuit m hm` (`n = 2^m`, `m ≥ 1`) uses exactly `3n - 4` Toffoli gates and
`n - 2` CNOT gates (and `2m` additional qubits: `m` Control + `m - 1` clean ancillas + `1` Flag). -/
theorem gateCounts_unaryTransduceCircuit (m : ℕ) (hm : 1 ≤ m) :
    toffoliCount (unaryTransduceCircuit m hm) = 3 * 2 ^ m - 4 ∧
    cnotCount (unaryTransduceCircuit m hm) = 2 ^ m - 2 := by
  unfold unaryTransduceCircuit
  simp only [toffoliCount_append, cnotCount_append, toffoliCount_circuitAdj, cnotCount_circuitAdj,
    toffoliCount_mapWires, cnotCount_mapWires, toffoliCount_stdPrepareCircuit,
    cnotCount_stdPrepareCircuit, toffoliCount_unarySelectCircuit m hm,
    cnotCount_unarySelectCircuit m hm, zero_add, add_zero, and_self]

/-- **Temporary logical-AND partition (Section 4)**: the `3n - 4` Toffoli gates of
`unarySelectCircuit` decompose into `n = 2^m` leaf Toffolis targeting `Flag` and `n - 2`
compute/uncompute ancilla Toffoli pairs (`2(n - 2)` Toffolis), so replacing compute/uncompute
pairs with temporary logical-AND operations leaves `n` Toffoli gates. -/
theorem unarySelectCircuit_logical_and_partition (m : ℕ) (hm : 1 ≤ m) :
    let n := 2 ^ m
    toffoliCount (unarySelectCircuit m hm) = n + 2 * (n - 2) := by
  intro n
  rw [toffoliCount_unarySelectCircuit m hm]
  have h2 : 2 ≤ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  omega

/-! ### Formalization Note #1: Additional Qubit Count of Standard-LCU (Table 1 & Table 2) -/

/-- **Additional qubit accounting discrepancy in Table 1 & Table 2**:
Standard-LCU requires `m` Control qubits, `1` Flag qubit, and `m - 1` unary-iteration ancillas
(`2m = 2 log₂ n` additional qubits beyond the `n = 2^m` Data qubits), whereas Table 1 states
`2m - 1`. At `m = 1` (`n = 2`), `2m - 1 = 1 < m + 1 = 2` (insufficient for Control + Flag alone).
In Table 2, reusing the `m - 1` transduction ancillas inside the `(n + m)`-controlled diffusion
reflection (`n + m - 2` ancillas total) requires `n - 1` extra ancillas rather than `n`, leaving
the combined qubit overhead `2m + (n - 1) = (2m - 1) + n = n + 2m - 1` unchanged. -/
theorem stdLCU_additional_qubits_table1_discrepancy (m : ℕ) (hm : 1 ≤ m) :
    let n := 2 ^ m
    let controlQubits := m
    let flagQubits := 1
    let unaryAncillas := m - 1
    let table1Claim := 2 * m - 1
    controlQubits + flagQubits + unaryAncillas = 2 * m ∧
    table1Claim < controlQubits + flagQubits + unaryAncillas ∧
    (m = 1 → table1Claim < controlQubits + flagQubits) ∧
    (n + m - 2) - unaryAncillas = n - 1 ∧
    (controlQubits + flagQubits + unaryAncillas) + ((n + m - 2) - unaryAncillas) =
      table1Claim + n := by
  intro n controlQubits flagQubits unaryAncillas table1Claim
  have h2 : 2 ≤ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  refine ⟨by omega, by omega, by intro h; omega, by omega, by omega⟩

/-- Predicate characterizing read-only `{X, CNOT, Toffoli}` gates targeting only Flag (`wire 6`)
on `7` qubits (`4` Data, `2` Control, `1` Flag, `0` ancillas = `2m - 1 = 3` additional qubits). -/
def IsReadOnlyFlagGate : PlacedGate 7 → Prop
  | g =>
    g = notPlaced ⟨6, by norm_num⟩ ∨
    (∃ (c : Fin 7) (h : c ≠ ⟨6, by norm_num⟩), g = cnotPlaced c ⟨6, by norm_num⟩ h) ∨
    (∃ (c₀ c₁ : Fin 7) (h01 : c₀ ≠ c₁) (h0t : c₀ ≠ ⟨6, by norm_num⟩)
      (h1t : c₁ ≠ ⟨6, by norm_num⟩), g = toffoliPlaced c₀ c₁ ⟨6, by norm_num⟩ h01 h0t h1t)

/-- Embed a 3-bit test assignment `(b₀, b₁, b₂)` into `Fin 7 → Bool` by setting
`Data_0 = b₀`, `Data_{1,2,3} = false`, `Control_0 = b₁`, `Control_1 = b₂`, `Flag = false`. -/
private def testInput7 (b₀ b₁ b₂ : Bool) : Fin 7 → Bool :=
  fun q =>
    match q.val with
    | 0 => b₀
    | 4 => b₁
    | 5 => b₂
    | _ => false

private def cubeXor (f : Bool → Bool → Bool → Bool) : Bool :=
  xor (xor (xor (f false false false) (f false false true))
           (xor (f false true false) (f false true true)))
      (xor (xor (f true false false) (f true false true))
           (xor (f true true false) (f true true true)))

private theorem xor_interchange (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem cubeXor_xor (f g : Bool → Bool → Bool → Bool) :
    cubeXor (fun a b c => xor (f a b c) (g a b c)) = xor (cubeXor f) (cubeXor g) := by
  unfold cubeXor
  rw [xor_interchange (f false false false), xor_interchange (f false true false),
    xor_interchange (f true false false), xor_interchange (f true true false),
    xor_interchange (xor (f false false false) (f false false true)),
    xor_interchange (xor (f true false false) (f true false true)),
    xor_interchange]

private theorem cubeXor_const (k : Bool) : cubeXor (fun _ _ _ => k) = false := by
  cases k <;> rfl

private theorem cubeXor_single_wire (c : Fin 7) :
    cubeXor (fun b₀ b₁ b₂ => testInput7 b₀ b₁ b₂ c) = false := by
  fin_cases c <;> rfl

private theorem cubeXor_pair_wires (c₀ c₁ : Fin 7) :
    cubeXor (fun b₀ b₁ b₂ => testInput7 b₀ b₁ b₂ c₀ && testInput7 b₀ b₁ b₂ c₁) = false := by
  fin_cases c₀ <;> fin_cases c₁ <;> rfl

private theorem ket_injective {n : ℕ} {x y : Fin n → Bool} (h : ket x = ket y) : x = y := by
  have h0 := congrArg (fun ψ : Qubits n => ψ.ofLp x) h
  simp only [ket_apply, ↓reduceIte] at h0
  by_contra hne
  simp [hne] at h0

/-- **Degree-2 impossibility for `m = 2, n = 4` with `0` ancillas (`2m - 1 = 3` additional
qubits)**: no circuit `C : Circuit 7` of read-only `{X, CNOT, Toffoli}` gates targeting Flag can
implement `stdSelectCircuit 4 2` (whose selector function `Data[val(Control)]` has `𝔽₂`
degree `3`, i.e., nonzero 3rd discrete derivative on `(Data_0, Control_0, Control_1)`). -/
theorem stdLCU_no_zero_ancilla_degree_three (C : Circuit 7)
    (hC : ∀ g ∈ C, IsReadOnlyFlagGate g) :
    ∃ z : Fin 7 → Bool,
      Circuit.eval C (ket z) ≠ Circuit.eval (stdSelectCircuit 4 2 (by norm_num)) (ket z) := by
  have hpoly : ∃ f : (Fin 7 → Bool) → Bool,
      (∀ z : Fin 7 → Bool, Circuit.eval C (ket z) =
        ket (Function.update z ⟨6, by norm_num⟩ (xor (z ⟨6, by norm_num⟩) (f z)))) ∧
      (∀ (z : Fin 7 → Bool) (v : Bool), f (Function.update z ⟨6, by norm_num⟩ v) = f z) ∧
      cubeXor (fun b₀ b₁ b₂ => f (testInput7 b₀ b₁ b₂)) = false := by
    induction C with
    | nil =>
      refine ⟨fun _ => false, fun z => ?_, fun _ _ => rfl, rfl⟩
      simp [Function.update_eq_self]
    | cons g rest ih =>
      have hg : IsReadOnlyFlagGate g := hC g List.mem_cons_self
      have hrest : ∀ g' ∈ rest, IsReadOnlyFlagGate g' :=
        fun g' hg' => hC g' (List.mem_cons_of_mem g hg')
      rcases ih hrest with ⟨f_rest, heval_rest, hindep_rest, hcube_rest⟩
      have hstep : ∃ f_g : (Fin 7 → Bool) → Bool,
          (∀ z : Fin 7 → Bool, g.eval (ket z) =
            ket (Function.update z ⟨6, by norm_num⟩ (xor (z ⟨6, by norm_num⟩) (f_g z)))) ∧
          (∀ (z : Fin 7 → Bool) (v : Bool),
            f_g (Function.update z ⟨6, by norm_num⟩ v) = f_g z) ∧
          cubeXor (fun b₀ b₁ b₂ => f_g (testInput7 b₀ b₁ b₂)) = false := by
        rcases hg with rfl | ⟨c, hc, rfl⟩ | ⟨c₀, c₁, h01, h0t, h1t, rfl⟩
        · refine ⟨fun _ => true, fun z => ?_, fun _ _ => rfl, cubeXor_const true⟩
          rw [eval_notPlaced_ket]
          simp
        · refine ⟨fun z => z c, fun z => ?_, fun z v => Function.update_of_ne hc v z,
            cubeXor_single_wire c⟩
          rw [eval_cnotPlaced_ket]
        · refine ⟨fun z => z c₀ && z c₁, fun z => ?_, fun z v => by
              dsimp only; rw [Function.update_of_ne h0t, Function.update_of_ne h1t],
            cubeXor_pair_wires c₀ c₁⟩
          rw [eval_toffoliPlaced_ket]
      rcases hstep with ⟨f_g, heval_g, hindep_g, hcube_g⟩
      refine ⟨fun z => xor (f_g z) (f_rest z), ?_, ?_, ?_⟩
      · intro z
        rw [Circuit.eval_cons, heval_g, heval_rest]
        simp only [Function.update_idem, Function.update_self, hindep_rest, Bool.xor_assoc]
      · intro z v
        dsimp only
        rw [hindep_g, hindep_rest]
      · rw [cubeXor_xor, hcube_g, hcube_rest]
        rfl
  rcases hpoly with ⟨f, heval, _, hcube⟩
  by_contra hall
  push Not at hall
  have hf_eq : ∀ b₀ b₁ b₂ : Bool,
      f (testInput7 b₀ b₁ b₂) =
        (if h : (bigEndianEquiv 2 fun r => testInput7 b₀ b₁ b₂ (stdCtrlEmb 4 2 r)).val < 4 then
          testInput7 b₀ b₁ b₂ (stdDataEmb 4 2 ⟨_, h⟩)
        else false) := by
    intro b₀ b₁ b₂
    have h1 := hall (testInput7 b₀ b₁ b₂)
    rw [heval, eval_stdSelectCircuit_ket] at h1
    have h2 := congrFun (ket_injective h1) ⟨6, by norm_num⟩
    have hflag0 : testInput7 b₀ b₁ b₂ ⟨6, by norm_num⟩ = false := rfl
    have hfw : stdFlagWire 4 2 = ⟨6, by norm_num⟩ := Fin.ext (by simp)
    simpa [hfw, hflag0] using h2
  have htarget : ∀ b₀ b₁ b₂ : Bool,
      (if h : (bigEndianEquiv 2 fun r => testInput7 b₀ b₁ b₂ (stdCtrlEmb 4 2 r)).val < 4 then
        testInput7 b₀ b₁ b₂ (stdDataEmb 4 2 ⟨_, h⟩)
      else false) = (b₀ && !b₁ && !b₂) := by
    intro b₀ b₁ b₂
    have hbe : (bigEndianEquiv 2 fun r => testInput7 b₀ b₁ b₂ (stdCtrlEmb 4 2 r)).val =
        b₁.toNat * 2 + b₂.toNat := by
      rw [val_bigEndianEquiv, Fin.sum_univ_two]
      simp only [testInput7, val_stdCtrlEmb, Fin.val_zero, Fin.val_one]
      norm_num
    have hlt : (bigEndianEquiv 2 fun r => testInput7 b₀ b₁ b₂ (stdCtrlEmb 4 2 r)).val < 4 := by
      cases b₁ <;> cases b₂ <;> simp [hbe]
    simp only [hlt, ↓reduceDIte]
    have hidx : stdDataEmb 4 2
        ⟨(bigEndianEquiv 2 fun r => testInput7 b₀ b₁ b₂ (stdCtrlEmb 4 2 r)).val, hlt⟩ =
        ⟨b₁.toNat * 2 + b₂.toNat, by cases b₁ <;> cases b₂ <;> simp⟩ :=
      Fin.ext (by simp only [val_stdDataEmb, hbe])
    rw [hidx]
    cases b₀ <;> cases b₁ <;> cases b₂ <;> rfl
  have htrue : cubeXor (fun b₀ b₁ b₂ => f (testInput7 b₀ b₁ b₂)) = true := by
    have hfun : (fun b₀ b₁ b₂ => f (testInput7 b₀ b₁ b₂)) = (fun b₀ b₁ b₂ => b₀ && !b₁ && !b₂) := by
      funext b₀ b₁ b₂
      rw [hf_eq, htarget]
    rw [hfun]
    rfl
  rw [hcube] at htrue
  cases htrue

/-! ### Modified-LCU Complexity (Section 4, Table 1) -/

/-- **Table 1 complexity of Modified-LCU**: `modTransduceCircuitDecomp n` (which has exact
unitary equality with `modTransduceCircuit n`) uses `n` Toffoli gates, `4n` CNOT gates, and
`n + 2` additional qubits (`n + 1` Control + `1` Flag) beyond the `n` Data qubits. -/
theorem table1_modLCU_complexity (n : ℕ) :
    toffoliCount (modTransduceCircuitDecomp n) = n ∧
    cnotCount (modTransduceCircuitDecomp n) = 4 * n ∧
    (n + (n + 1) + 1) - n = n + 2 :=
  ⟨(gateCounts_modTransduceCircuitDecomp n).1,
   (gateCounts_modTransduceCircuitDecomp n).2, by omega⟩

/-! ### Nielsen–Chuang V-Chain `k`-Controlled NOT and Table 2 Reflection Complexity -/

/-- Wire layout for a `k = r + 2`-controlled NOT V-chain with `r` clean ancillas and `1` target. -/
private abbrev VChainWires (r : ℕ) :=
  Fin (r + 2) ⊕ Fin r ⊕ Unit

private def vCtrl {r : ℕ} (i : Fin (r + 2)) : VChainWires r := Sum.inl i
private def vAnc {r : ℕ} (a : Fin r) : VChainWires r := Sum.inr (Sum.inl a)
private def vTgt {r : ℕ} : VChainWires r := Sum.inr (Sum.inr ())

private def vChainChildEmb (r : ℕ) : VChainWires r ↪ VChainWires (r + 1) :=
  ⟨fun x =>
      match x with
      | Sum.inl i =>
        if h : i.val = 0 then vAnc ⟨0, Nat.succ_pos r⟩
        else vCtrl ⟨i.val + 1, by omega⟩
      | Sum.inr (Sum.inl a) => vAnc a.succ
      | Sum.inr (Sum.inr ()) => vTgt, by
    intro a b hab
    rcases a with i | a | ⟨⟨⟩⟩ <;> rcases b with j | b | ⟨⟨⟩⟩
    · dsimp only at hab
      split_ifs at hab with hi hj hj
      · congr 1; apply Fin.ext; omega
      · cases hab
      · cases hab
      · simp only [vCtrl, Sum.inl.injEq] at hab
        congr 1; apply Fin.ext; have := congrArg Fin.val hab; dsimp at this; omega
    · dsimp only at hab
      split_ifs at hab with hi
      · simp only [vAnc, Sum.inr.injEq, Sum.inl.injEq] at hab
        exact absurd (congrArg Fin.val hab) (by simp)
      · cases hab
    · dsimp only at hab
      split_ifs at hab <;> cases hab
    · dsimp only at hab
      split_ifs at hab with hj
      · simp only [vAnc, Sum.inr.injEq, Sum.inl.injEq] at hab
        exact absurd (congrArg Fin.val hab).symm (by simp)
      · cases hab
    · simp only [vAnc, Sum.inr.injEq, Sum.inl.injEq] at hab
      exact congrArg (Sum.inr ∘ Sum.inl) (Fin.succ_injective _ hab)
    · cases hab
    · dsimp only at hab
      split_ifs at hab <;> cases hab
    · cases hab
    · rfl⟩

/-- Recursive Nielsen–Chuang V-chain implementing an `(r + 2)`-controlled NOT gate using
`2r + 1` Toffoli gates and `r` clean ancilla qubits (compute-target-uncompute). -/
private noncomputable def vChainSubtree : ∀ (r : ℕ) {N : ℕ}, (VChainWires r ↪ Fin N) → Circuit N
  | 0, _, w =>
    [toffoliPlaced (w (vCtrl 0)) (w (vCtrl 1)) (w vTgt)
      (fun h => by
        have := w.injective h
        simp only [vCtrl, Sum.inl.injEq] at this
        have := congrArg Fin.val this; norm_num at this)
      (fun h => by cases w.injective h)
      (fun h => by cases w.injective h)]
  | r + 1, _, w =>
    [toffoliPlaced (w (vCtrl 0)) (w (vCtrl 1)) (w (vAnc 0))
      (fun h => by
        have := w.injective h
        simp only [vCtrl, Sum.inl.injEq] at this
        have := congrArg Fin.val this; norm_num at this)
      (fun h => by cases w.injective h)
      (fun h => by cases w.injective h)] ++
    vChainSubtree r ((vChainChildEmb r).trans w) ++
    [toffoliPlaced (w (vCtrl 0)) (w (vCtrl 1)) (w (vAnc 0))
      (fun h => by
        have := w.injective h
        simp only [vCtrl, Sum.inl.injEq] at this
        have := congrArg Fin.val this; norm_num at this)
      (fun h => by cases w.injective h)
      (fun h => by cases w.injective h)]

private theorem toffoliCount_vChainSubtree (r : ℕ) {N : ℕ} (w : VChainWires r ↪ Fin N) :
    toffoliCount (vChainSubtree r w) = 2 * r + 1 := by
  induction r with
  | zero => simp [vChainSubtree]
  | succ r ih =>
    simp only [vChainSubtree, toffoliCount_append, toffoliCount_toffoliPlaced, ih]
    omega

private theorem cnotCount_vChainSubtree (r : ℕ) {N : ℕ} (w : VChainWires r ↪ Fin N) :
    cnotCount (vChainSubtree r w) = 0 := by
  induction r with
  | zero => simp [vChainSubtree]
  | succ r ih =>
    simp only [vChainSubtree, cnotCount_append, cnotCount_toffoliPlaced, ih]

private theorem eval_vChainSubtree_ket (r : ℕ) {N : ℕ} (w : VChainWires r ↪ Fin N)
    (z : Fin N → Bool) (hanc : ∀ a : Fin r, z (w (vAnc a)) = false) :
    Circuit.eval (vChainSubtree r w) (ket z) =
      ket (Function.update z (w vTgt)
        (xor (z (w vTgt)) (decide (∀ i : Fin (r + 2), z (w (vCtrl i)) = true)))) := by
  induction r generalizing z with
  | zero =>
    simp only [vChainSubtree, Circuit.eval_cons, Circuit.eval_nil, eval_toffoliPlaced_ket]
    congr 1; congr 1; congr 1
    cases h0 : z (w (vCtrl 0)) <;> cases h1 : z (w (vCtrl 1))
    · simp only [Bool.false_and, false_eq_decide_iff, not_forall]
      exact ⟨0, by simp [h0]⟩
    · simp only [Bool.false_and, false_eq_decide_iff, not_forall]
      exact ⟨0, by simp [h0]⟩
    · simp only [Bool.and_false, false_eq_decide_iff, not_forall]
      exact ⟨1, by simp [h1]⟩
    · simp only [Bool.and_true, true_eq_decide_iff]
      intro i; fin_cases i <;> assumption
  | succ r ih =>
    have hne_c0_a0 : w (vCtrl 0) ≠ w (vAnc 0) := fun h => by cases w.injective h
    have hne_c1_a0 : w (vCtrl 1) ≠ w (vAnc 0) := fun h => by cases w.injective h
    have hne_c0_t : w (vCtrl 0) ≠ w vTgt := fun h => by cases w.injective h
    have hne_c1_t : w (vCtrl 1) ≠ w vTgt := fun h => by cases w.injective h
    have hne_a0_t : w (vAnc 0) ≠ w vTgt := fun h => by cases w.injective h
    have hne_as_a0 : ∀ a : Fin r, w (vAnc a.succ) ≠ w (vAnc 0) := fun a h => by
      have h' := w.injective h
      simp only [vAnc, Sum.inr.injEq, Sum.inl.injEq] at h'
      exact Fin.succ_ne_zero a h'
    simp only [vChainSubtree, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
    rw [eval_toffoliPlaced_ket]
    set a0 := z (w (vCtrl 0)) && z (w (vCtrl 1))
    have hz1_eq : Function.update z (w (vAnc 0)) (xor (z (w (vAnc 0))) a0) =
        Function.update z (w (vAnc 0)) a0 := by
      rw [hanc 0, Bool.false_xor]
    rw [hz1_eq]
    set z1 := Function.update z (w (vAnc 0)) a0
    have hz1_anc : ∀ a : Fin r, z1 (((vChainChildEmb r).trans w) (vAnc a)) = false := by
      intro a
      change z1 (w (vAnc a.succ)) = false
      dsimp only [z1]
      rw [Function.update_of_ne (hne_as_a0 a), hanc a.succ]
    rw [ih ((vChainChildEmb r).trans w) z1 hz1_anc]
    have htgt_eq : ((vChainChildEmb r).trans w) vTgt = w vTgt := rfl
    rw [htgt_eq, eval_toffoliPlaced_ket]
    have hcond_iff : (∀ i : Fin (r + 2), z1 (((vChainChildEmb r).trans w) (vCtrl i)) = true) ↔
        (∀ j : Fin (r + 3), z (w (vCtrl j)) = true) := by
      constructor
      · intro hall j
        by_cases hj0 : j.val = 0
        · have hj : j = 0 := Fin.ext hj0
          have h0 := hall 0
          change z1 (w (vAnc 0)) = true at h0
          dsimp only [z1] at h0
          rw [Function.update_self] at h0
          rw [hj]
          exact (Bool.and_eq_true _ _).mp h0 |>.1
        · by_cases hj1 : j.val = 1
          · have hj : j = 1 := Fin.ext hj1
            have h0 := hall 0
            change z1 (w (vAnc 0)) = true at h0
            dsimp only [z1] at h0
            rw [Function.update_self] at h0
            rw [hj]
            exact (Bool.and_eq_true _ _).mp h0 |>.2
          · have hsub := hall ⟨j.val - 1, by omega⟩
            have hne0 : (⟨j.val - 1, by omega⟩ : Fin (r + 2)).val ≠ 0 := by dsimp; omega
            have hchild : ((vChainChildEmb r).trans w) (vCtrl ⟨j.val - 1, by omega⟩) =
                w (vCtrl j) := by
              change w (if h : j.val - 1 = 0 then vAnc 0 else vCtrl ⟨j.val - 1 + 1, _⟩) = _
              simp only [hne0, ↓reduceDIte]
              congr 2; apply Fin.ext; dsimp; omega
            rw [hchild] at hsub
            have hne_ja : w (vCtrl j) ≠ w (vAnc 0) := fun h => by cases w.injective h
            dsimp only [z1] at hsub
            rwa [Function.update_of_ne hne_ja] at hsub
      · intro hall i
        by_cases hi0 : i.val = 0
        · have hi : i = 0 := Fin.ext hi0
          rw [hi]
          change z1 (w (vAnc 0)) = true
          dsimp only [z1]
          rw [Function.update_self]
          simp [a0, hall 0, hall 1]
        · have hchild : ((vChainChildEmb r).trans w) (vCtrl i) =
              w (vCtrl ⟨i.val + 1, by omega⟩) := by
            change w (if h : i.val = 0 then vAnc 0 else vCtrl ⟨i.val + 1, _⟩) = _
            simp only [hi0, ↓reduceDIte]
          rw [hchild]
          have hne_ia : w (vCtrl ⟨i.val + 1, by omega⟩) ≠ w (vAnc 0) :=
            fun h => by cases w.injective h
          dsimp only [z1]
          rw [Function.update_of_ne hne_ia]
          exact hall ⟨i.val + 1, by omega⟩
    congr 1
    funext q
    by_cases hqa : q = w (vAnc 0)
    · subst hqa
      dsimp only [z1]
      rw [Function.update_self, Function.update_of_ne hne_a0_t, Function.update_self,
        Function.update_of_ne hne_c0_t, Function.update_of_ne hne_c0_a0,
        Function.update_of_ne hne_c1_t, Function.update_of_ne hne_c1_a0,
        Bool.xor_self, Function.update_of_ne hne_a0_t, hanc 0]
    · rw [Function.update_of_ne hqa]
      by_cases hqt : q = w vTgt
      · subst hqt
        dsimp only [z1]
        rw [Function.update_self, Function.update_self, Function.update_of_ne hne_a0_t.symm]
        congr 1
        exact decide_eq_decide.mpr hcond_iff
      · dsimp only [z1]
        rw [Function.update_of_ne hqt, Function.update_of_ne hqa, Function.update_of_ne hqt]

/-- Embedding of the `k` control qubits into `[Controls (k) | Ancillas (k - 2) | Target (1)]`. -/
def vChainCtrlEmb (k : ℕ) : Fin k ↪ Fin (k + (k - 2) + 1) :=
  ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩

@[simp] theorem val_vChainCtrlEmb (k : ℕ) (i : Fin k) : (vChainCtrlEmb k i).val = i.val := by rfl

/-- Embedding of the `k - 2` clean ancillas into
`[Controls (k) | Ancillas (k - 2) | Target (1)]`. -/
def vChainAncEmb (k : ℕ) : Fin (k - 2) ↪ Fin (k + (k - 2) + 1) :=
  ⟨fun a => ⟨k + a.val, by omega⟩, fun i j h => Fin.ext (by
    have h' : k + i.val = k + j.val := by simpa using congrArg Fin.val h
    omega)⟩

@[simp] theorem val_vChainAncEmb (k : ℕ) (a : Fin (k - 2)) :
    (vChainAncEmb k a).val = k + a.val := by rfl

/-- The Target wire index `k + (k - 2)` in `[Controls (k) | Ancillas (k - 2) | Target (1)]`. -/
def vChainTgtWire (k : ℕ) : Fin (k + (k - 2) + 1) :=
  ⟨k + (k - 2), by omega⟩

@[simp] theorem val_vChainTgtWire (k : ℕ) : (vChainTgtWire k).val = k + (k - 2) := by rfl

private def vChainRootEmb (k : ℕ) (hk : 2 ≤ k) :
    VChainWires (k - 2) ↪ Fin (k + (k - 2) + 1) :=
  ⟨fun x =>
      match x with
      | Sum.inl i => vChainCtrlEmb k ⟨i.val, by omega⟩
      | Sum.inr (Sum.inl a) => vChainAncEmb k a
      | Sum.inr (Sum.inr ()) => vChainTgtWire k, by
    intro a b hab
    have hval := congrArg Fin.val hab
    rcases a with i | a | ⟨⟨⟩⟩ <;> rcases b with j | b | ⟨⟨⟩⟩ <;>
      simp only [val_vChainCtrlEmb, val_vChainAncEmb, val_vChainTgtWire] at hval
    · congr 1; apply Fin.ext; omega
    · omega
    · omega
    · omega
    · congr 2; apply Fin.ext; omega
    · omega
    · omega
    · omega
    · rfl⟩

/-- **Nielsen–Chuang V-Chain `k`-Controlled NOT (`k ≥ 2`)**: decomposes a `k`-controlled NOT
gate into `2k - 3` Toffoli gates using `k - 2` clean ancillas (Section 4, Table 2). -/
noncomputable def mcnotVChain (k : ℕ) (hk : 2 ≤ k) : Circuit (k + (k - 2) + 1) :=
  vChainSubtree (k - 2) (vChainRootEmb k hk)

/-- Exact basis-state correctness of `mcnotVChain k hk` on clean `|0^{k-2}⟩` ancillas. -/
theorem eval_mcnotVChain_ket (k : ℕ) (hk : 2 ≤ k) (z : Fin (k + (k - 2) + 1) → Bool)
    (hanc : ∀ a : Fin (k - 2), z (vChainAncEmb k a) = false) :
    Circuit.eval (mcnotVChain k hk) (ket z) =
      ket (Function.update z (vChainTgtWire k)
        (xor (z (vChainTgtWire k)) (decide (∀ i : Fin k, z (vChainCtrlEmb k i) = true)))) := by
  unfold mcnotVChain
  rw [eval_vChainSubtree_ket (k - 2) (vChainRootEmb k hk) z (fun a => hanc a)]
  have htgt : vChainRootEmb k hk vTgt = vChainTgtWire k := rfl
  rw [htgt]
  congr 1; congr 1; congr 1
  rw [decide_eq_decide]
  constructor
  · intro hall i
    exact hall ⟨i.val, by omega⟩
  · intro hall i
    exact hall ⟨i.val, by omega⟩

/-- Exact Toffoli count of `mcnotVChain k hk`: `2k - 3` Toffoli gates (`0` CNOT gates). -/
theorem gateCounts_mcnotVChain (k : ℕ) (hk : 2 ≤ k) :
    toffoliCount (mcnotVChain k hk) = 2 * k - 3 ∧
    cnotCount (mcnotVChain k hk) = 0 := by
  unfold mcnotVChain
  rw [toffoliCount_vChainSubtree, cnotCount_vChainSubtree]
  exact ⟨by omega, rfl⟩

/-- **Table 2 reflection gate counts for Standard-LCU (`n = 2^m`, `m ≥ 2`)**:
- Oracle reflection `O_f` (`k = m` controls on Control targeting Flag): `2m - 3` Toffoli gates
  and `m - 2` ancillas (reusing the `m - 1` unary-iteration ancillas).
- Diffusion reflection `O_0` (`k = n + m` controls on Data + Control targeting Flag):
  `2n + 2m - 3` Toffoli gates and `n + m - 2` total ancillas (`n - 1` extra beyond the `m - 1`
  transduction ancillas). -/
theorem table2_stdLCU_reflection_costs (m : ℕ) (hm : 2 ≤ m) :
    let n := 2 ^ m
    toffoliCount (mcnotVChain m hm) = 2 * m - 3 ∧
    toffoliCount (mcnotVChain (n + m) (le_trans hm (Nat.le_add_left m n))) = 2 * n + 2 * m - 3 ∧
    m - 2 ≤ m - 1 ∧
    (n + m - 2) - (m - 1) = n - 1 := by
  intro n
  have h1 := (gateCounts_mcnotVChain m hm).1
  have h2 := (gateCounts_mcnotVChain (n + m) (le_trans hm (Nat.le_add_left m n))).1
  have hn : 4 ≤ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  exact ⟨h1, by omega, by omega, by omega⟩

/-- **Table 2 reflection gate counts for Modified-LCU (`n ≥ 1`)**:
- Oracle reflection `O_f` (`k = n + 1` controls on Control targeting Flag): `2n - 1` Toffoli gates
  and `n - 1` ancillas.
- Diffusion reflection `O_0` (`k = 2n + 1` controls on Data + Control targeting Flag):
  `4n - 1` Toffoli gates and `2n - 1` extra ancillas. -/
theorem table2_modLCU_reflection_costs (n : ℕ) (hn : 1 ≤ n) :
    toffoliCount (mcnotVChain (n + 1) (by omega)) = 2 * n - 1 ∧
    toffoliCount (mcnotVChain (2 * n + 1) (by omega)) = 4 * n - 1 ∧
    (2 * n + 1) - 2 = 2 * n - 1 := by
  have h1 := (gateCounts_mcnotVChain (n + 1) (by omega)).1
  have h2 := (gateCounts_mcnotVChain (2 * n + 1) (by omega)).1
  exact ⟨by omega, by omega, by omega⟩

/-! ### Section 5 Demonstration (`|φ⟩ = 5^{-1/2}(|0⟩ + 2|1⟩)`) & Joint Non-Vacuity Witnesses -/

/-- Exact 2-bit amplitude vector realizing the Section 5 demonstration state
`|φ⟩ = 5^{-1/2}(|0⟩ + 2|1⟩)`: `x_0 = 0.01₂ = 1/4`, `x_1 = 0.10₂ = 1/2`. -/
def demoBits : Fin 2 → Fin 2 → Bool
  | ⟨0, _⟩, ⟨0, _⟩ => false
  | ⟨0, _⟩, ⟨1, _⟩ => true
  | ⟨1, _⟩, ⟨0, _⟩ => true
  | ⟨1, _⟩, ⟨1, _⟩ => false

/-- Exact binary values of `demoBits`: `x_0 = 1 / 4` and `x_1 = 1 / 2`. -/
theorem binaryValue_demoBits :
    binaryValue (demoBits 0) = 1 / 4 ∧ binaryValue (demoBits 1) = 1 / 2 := by
  constructor <;>
  · rw [binaryValue_eq_sum, Fin.sum_univ_two]
    simp only [demoBits, Fin.val_zero, Fin.val_one, bitWeight_eq]
    norm_num

/-- Euclidean norm of `demoBits`: `‖x‖₂ = √5 / 4` (nonzero). -/
theorem ampNorm_demoBits : ampNorm demoBits = Real.sqrt 5 / 4 := by
  have hsq : ampNorm demoBits ^ 2 = (Real.sqrt 5 / 4) ^ 2 := by
    rw [ampNorm_sq, Fin.sum_univ_two, binaryValue_demoBits.1, binaryValue_demoBits.2]
    have hrhs : (Real.sqrt 5 / 4) ^ 2 = 5 / 16 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hrhs]
    norm_num
  exact (sq_eq_sq₀ (ampNorm_nonneg _) (by positivity)).mp hsq

/-- `demoBits` realizes the exact Section 5 target state `|φ⟩ = 5^{-1/2}(|0⟩ + 2|1⟩)`. -/
theorem targetState_demoBits :
    targetState demoBits =
      (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) • ket (0 : Fin 2) +
      (((2 * (Real.sqrt 5)⁻¹ : ℝ) : ℂ)) • ket (1 : Fin 2) := by
  have hs5 : Real.sqrt 5 ≠ 0 := by positivity
  ext j
  fin_cases j
  · change (targetState demoBits).ofLp (0 : Fin 2) =
      ((((Real.sqrt 5)⁻¹ : ℝ) : ℂ) • ket (0 : Fin 2) +
        (((2 * (Real.sqrt 5)⁻¹ : ℝ) : ℂ)) • ket (1 : Fin 2)).ofLp (0 : Fin 2)
    simp only [targetState_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
      ↓reduceIte, mul_one, show (0 : Fin 2) ≠ 1 by decide, mul_zero, add_zero,
      binaryValue_demoBits.1, ampNorm_demoBits]
    congr 1
    field_simp [hs5]
  · change (targetState demoBits).ofLp (1 : Fin 2) =
      ((((Real.sqrt 5)⁻¹ : ℝ) : ℂ) • ket (0 : Fin 2) +
        (((2 * (Real.sqrt 5)⁻¹ : ℝ) : ℂ)) • ket (1 : Fin 2)).ofLp (1 : Fin 2)
    simp only [targetState_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
      ↓reduceIte, mul_one, show (1 : Fin 2) ≠ 0 by decide, mul_zero, zero_add,
      binaryValue_demoBits.2, ampNorm_demoBits]
    congr 1
    field_simp [hs5]
    norm_num

/-- **Section 5 Demonstration (Standard-LCU)**:
for `|φ⟩ = 5^{-1/2}(|0⟩ + 2|1⟩)` (`d = 2, n = 2, m = 1`), the single-shot success probability is
`5 / 18`, and after `1` round of amplitude amplification the exact theoretical success probability
is `1445 / 1458 ∈ (0.9910, 0.9911)` (rounding to `99.11%`). -/
theorem demo_stdLCU_probs :
    let 𝒜 := unitaryEquiv (stdFullUnitary 2 2 1 (by norm_num))
    let ψ₀ := stdInputState 1 demoBits
    let S := stdGoodSet 2 2 1
    measureProb (𝒜 ψ₀) S = 5 / 18 ∧
    measureProb (((ampAmpIter 𝒜 ψ₀ (norm_stdInputState 1 (by norm_num) demoBits) S) ^ 1) (𝒜 ψ₀)) S =
      1445 / 1458 ∧
    (9910 : ℝ) / 10000 < 1445 / 1458 ∧ (1445 : ℝ) / 1458 < 9911 / 10000 := by
  intro 𝒜 ψ₀ S
  have ha : lcuNormConst (2 ^ 1) = 3 / 4 := by
    rw [lcuNormConst_eq]
    norm_num
  have hp0 : measureProb (𝒜 ψ₀) S = 5 / 18 := by
    rw [stdLCU_success_prob, ampNorm_demoBits, ha, div_pow, mul_pow,
      Real.sq_sqrt (by norm_num), div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hp1 : measureProb
      (((ampAmpIter 𝒜 ψ₀ (norm_stdInputState 1 (by norm_num) demoBits) S) ^ 1) (𝒜 ψ₀)) S =
      1445 / 1458 := by
    rw [pow_one, ampAmp_one_round_prob, hp0]
    norm_num
  exact ⟨hp0, hp1, by norm_num, by norm_num⟩

/-- **Section 5 Demonstration (Modified-LCU)**:
for `|φ⟩ = 5^{-1/2}(|0⟩ + 2|1⟩)` (`d = 2, n = 2`), the single-shot success probability is
`5 / 32`, and after `1` round of amplitude amplification the exact theoretical success probability
is `1805 / 2048 ∈ (0.8813, 0.8814)` (rounding to `88.13%`). -/
theorem demo_modLCU_probs :
    let 𝒜 := unitaryEquiv (modFullUnitary 2 2)
    let ψ₀ := modInputState demoBits
    let S := modGoodSet 2 2
    measureProb (𝒜 ψ₀) S = 5 / 32 ∧
    measureProb (((ampAmpIter 𝒜 ψ₀ (norm_modInputState (by norm_num) demoBits) S) ^ 1) (𝒜 ψ₀)) S =
      1805 / 2048 ∧
    (8813 : ℝ) / 10000 < 1805 / 2048 ∧ (1805 : ℝ) / 2048 < 8814 / 10000 := by
  intro 𝒜 ψ₀ S
  have hp0 : measureProb (𝒜 ψ₀) S = 5 / 32 := by
    rw [modLCU_success_prob, ampNorm_demoBits, div_pow, Real.sq_sqrt (by norm_num), div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hp1 : measureProb
      (((ampAmpIter 𝒜 ψ₀ (norm_modInputState (by norm_num) demoBits) S) ^ 1) (𝒜 ψ₀)) S =
      1805 / 2048 := by
    rw [pow_one, ampAmp_one_round_prob, hp0]
    norm_num
  exact ⟨hp0, hp1, by norm_num, by norm_num⟩

/-- Non-degenerate 4-dimensional 4-bit amplitude vector (`d = 4, n = 4, m = 2`) with distinct
nonzero entries `(1/2, 1/4, 3/8, 5/16)`, providing a joint non-vacuity witness for all headline
theorems of Standard-LCU, Modified-LCU, Unary Iteration, Table 2 reflections, and Appendix B. -/
def nonVacuityWitness4 : Fin 4 → Fin 4 → Bool
  | ⟨0, _⟩ => ![true, false, false, false]
  | ⟨1, _⟩ => ![false, true, false, false]
  | ⟨2, _⟩ => ![false, true, true, false]
  | ⟨3, _⟩ => ![false, true, false, true]

/-- **Joint non-vacuity witness (`d = 4, n = 4, m = 2`)**: confirms simultaneously that all
standing hypotheses (`n ≤ 2^m`, `0 < d`, `ampNorm x ≠ 0`, `2 ≤ m`, `k ≥ n + 5 + ⌈log₂ m⌉`)
are jointly inhabited on a non-degenerate 4-dimensional state preparation instance, producing
nontrivial success probabilities, gate counts, and `< 2^{-4}` truncation precision. -/
theorem joint_nonVacuity_witness :
    ampNorm nonVacuityWitness4 ≠ 0 ∧
    (ampNorm nonVacuityWitness4 / Real.sqrt 4) ^ 2 <
      measureProb (unitaryEquiv (stdFullUnitary 4 4 2 (by norm_num))
        (stdInputState 2 nonVacuityWitness4)) (stdGoodSet 4 4 2) ∧
    toffoliCount (unaryTransduceCircuit 2 (by norm_num)) = 8 ∧
    cnotCount (unaryTransduceCircuit 2 (by norm_num)) = 2 ∧
    toffoliCount (modTransduceCircuitDecomp 4) = 4 ∧
    cnotCount (modTransduceCircuitDecomp 4) = 16 ∧
    toffoliCount (mcnotVChain 6 (by norm_num)) = 9 ∧
    ∀ ω' : Fin 2 → ℝ,
      (∀ i, |stdOmega 2 i - ω' i| ≤ (2 : ℝ) ^ (-(10 : ℤ))) →
      ‖(Circuit.eval (stdTransduceCircuitWith 4 2 (by norm_num) (fun i => ω' i * π))
          (ket ((stdRegEquiv 4 2).symm (nonVacuityWitness4 0, fun _ => false, false)))).ofLp
          ((stdRegEquiv 4 2).symm (nonVacuityWitness4 0, fun _ => false, true)) -
        ((binaryValue (nonVacuityWitness4 0) / lcuNormConst (2 ^ 2) : ℝ) : ℂ)‖ <
        (2 : ℝ) ^ (-(4 : ℤ)) := by
  have hx0 : binaryValue (nonVacuityWitness4 0) = 1 / 2 := by
    rw [binaryValue_eq_sum, Fin.sum_univ_four]
    simp only [nonVacuityWitness4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      bitWeight_eq]
    norm_num
  have hx : ampNorm nonVacuityWitness4 ≠ 0 := by
    have hpos : 0 < ampNorm nonVacuityWitness4 :=
      (ampNorm_pos_iff nonVacuityWitness4).mpr ⟨0, by rw [hx0]; norm_num⟩
    exact ne_of_gt hpos
  refine ⟨hx, stdLCU_success_prob_boost (by norm_num) (by norm_num) nonVacuityWitness4 hx,
    (gateCounts_unaryTransduceCircuit 2 (by norm_num)).1,
    (gateCounts_unaryTransduceCircuit 2 (by norm_num)).2,
    (table1_modLCU_complexity 4).1,
    (table1_modLCU_complexity 4).2.1,
    (gateCounts_mcnotVChain 6 (by norm_num)).1, ?_⟩
  intro ω' hΔ
  have hk : 2 ^ 2 + 5 + Nat.clog 2 2 ≤ 10 := by
    have : Nat.clog 2 2 = 1 := by decide
    omega
  exact (stdLCU_precision_theorem (by norm_num : 1 ≤ 2) hk ω' hΔ (nonVacuityWitness4 0)).1

end

end Papers.arxiv_2105_06230
