module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Haythorpe, Alex Newcombe, "The
   Secure Domination Number of Cartesian Products of Small Graphs with Paths and Cycles",
   arXiv:2103.01406, https://arxiv.org/abs/2103.01406. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01406.P3CycleSmall

/-!
# Gap-Pruning DFS and Soundness Specification for $P_3 \mathbin{\square} C_k$

Certified branch-and-bound DFS `checkGapDFS` / `runCheckGap` and soundness proof
`checkGapDFS_spec` over excess-`2` gaps `[0] ++ seq ++ [0] ++ T` between two empty columns in
$P_3 \mathbin{\square} C_k$, supporting small-cycle verification for $k \in \{10, 13, 16, 19\}$,
formalized in Lean with standard Lean axioms.

## Main declarations

- `checkGapDFS`, `checkGapDFS_succ`, `runCheckGap`.
- `checkGapDFS_spec`: soundness of `runCheckGap` across `m3ok ∈ {0, 1}`.

## Source correspondence

- Section 7 (`P_3 \Box C_n`): gap-enumeration verification supporting `\label{thm-P3Cn}` for
  $n \in \{10, 13, 16, 19\}$ (`sdresultsels.tex`, line 627).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_01406

open SimpleGraph

/-! ### 1. Excess-`2` Gap Search and Unfolding Lemma -/

section GapDFS

/-- Recursive DFS checking all gap patterns `[0] ++ seq ++ [0] ++ T` of length `d` in
$P_3 \mathbin{\square} C_k$ (`m3ok = 1` allows type `3`, `m3ok = 0` enforces $m_3 = 0$, no `011`,
and no `1^9` with `111111` period `3`). -/
@[expose] def checkGapDFS (T : List (Fin 8)) (d m3ok : ℕ) :
    ℕ → ℕ → ℕ → Fin 8 → Fin 8 → Fin 8 → Fin 8 → List (Fin 8) → Bool
  | 0, rem, _, _, w₂, w₁, w₀, revSeq =>
    if rem == 0 then
      let tHead2 := if 2 ≤ T.length then T.take 2 else T ++ [0]
      let th0 := tHead2.headD 0
      let th1 := tHead2.getLastD 0
      if !win5Bool w₂ w₁ w₀ 0 th0 then true
      else if !win5Bool w₁ w₀ 0 th0 th1 then true
      else !(fastCycleSecure2 ([0] ++ revSeq.reverse ++ [0] ++ T))
    else true
  | left + 1, rem, ones, w₃, w₂, w₁, w₀, revSeq =>
    let pos := d - (left + 1)
    if rem > 2 * (left + 1) then true
    else if m3ok = 0 ∧ rem > left + 1 then true
    else if m3ok = 0 ∧ pos = 2 ∧ rem = 2 then true
    else if m3ok = 0 ∧ left + 1 = 2 ∧ rem = 0 then true
    else
      let tLast := T.getLastD 0
      let tHead := T.headD 0
      let c3 : List (Fin 8 × ℕ) := if m3ok = 1 ∧ rem = 2 then [(7, 2)] else []
      let c2 : List (Fin 8 × ℕ) :=
        if (m3ok = 0 ∧ ((rem = 2 ∧ pos ≤ 1) ∨ (rem = 1 ∧ left ≤ 1))) ∨
           (m3ok ≠ 0 ∧ rem ≥ 1) then
          if m3ok = 0 ∧ pos = 0 ∧ maskWt tLast = 1 then [(⟨7 - tLast.val, by omega⟩, 1)]
          else if m3ok = 0 ∧ left = 0 ∧ maskWt tHead = 1 then
            [(⟨7 - tHead.val, by omega⟩, 1)]
          else [(3, 1), (5, 1), (6, 1)]
        else []
      let c1 : List (Fin 8 × ℕ) :=
        if (m3ok = 0 ∧ 8 ≤ ones) ∨
           (pos = 0 ∧ maskWt tLast = 1) ∨
           (m3ok = 0 ∧ pos = 1 ∧ rem = 2) ∨
           (m3ok = 0 ∧ left = 0 ∧ rem ≥ 1) ∨
           (left = 0 ∧ maskWt tHead = 1) then []
        else [(1, 0), (2, 0), (4, 0)]
      (c3 ++ c2 ++ c1).all fun (x, ex) ↦
        if x == w₀ then true
        else if pos = 0 ∧ !pairDomZero tLast x then true
        else if left = 0 ∧ !pairDomZero x tHead then true
        else if m3ok = 0 ∧ ex = 0 ∧ 5 ≤ ones ∧ x != revSeq.getD 2 0 then true
        else if 1 ≤ pos ∧ !win5Bool w₃ w₂ w₁ w₀ x then true
        else
          let newOnes := if ex = 0 then ones + 1 else 0
          checkGapDFS T d m3ok left (rem - ex) newOnes w₂ w₁ w₀ x (x :: revSeq)

lemma checkGapDFS_succ (T : List (Fin 8)) (d m3ok left rem ones : ℕ)
    (w₃ w₂ w₁ w₀ : Fin 8) (revSeq : List (Fin 8)) :
    checkGapDFS T d m3ok (left + 1) rem ones w₃ w₂ w₁ w₀ revSeq =
      let pos := d - (left + 1)
      if rem > 2 * (left + 1) then true
      else if m3ok = 0 ∧ rem > left + 1 then true
      else if m3ok = 0 ∧ pos = 2 ∧ rem = 2 then true
      else if m3ok = 0 ∧ left + 1 = 2 ∧ rem = 0 then true
      else
        let tLast := T.getLastD 0
        let tHead := T.headD 0
        let c3 : List (Fin 8 × ℕ) := if m3ok = 1 ∧ rem = 2 then [(7, 2)] else []
        let c2 : List (Fin 8 × ℕ) :=
          if (m3ok = 0 ∧ ((rem = 2 ∧ pos ≤ 1) ∨ (rem = 1 ∧ left ≤ 1))) ∨
             (m3ok ≠ 0 ∧ rem ≥ 1) then
            if m3ok = 0 ∧ pos = 0 ∧ maskWt tLast = 1 then [(⟨7 - tLast.val, by omega⟩, 1)]
            else if m3ok = 0 ∧ left = 0 ∧ maskWt tHead = 1 then
              [(⟨7 - tHead.val, by omega⟩, 1)]
            else [(3, 1), (5, 1), (6, 1)]
          else []
        let c1 : List (Fin 8 × ℕ) :=
          if (m3ok = 0 ∧ 8 ≤ ones) ∨
             (pos = 0 ∧ maskWt tLast = 1) ∨
             (m3ok = 0 ∧ pos = 1 ∧ rem = 2) ∨
             (m3ok = 0 ∧ left = 0 ∧ rem ≥ 1) ∨
             (left = 0 ∧ maskWt tHead = 1) then []
          else [(1, 0), (2, 0), (4, 0)]
        (c3 ++ c2 ++ c1).all fun (x, ex) ↦
          if x == w₀ then true
          else if pos = 0 ∧ !pairDomZero tLast x then true
          else if left = 0 ∧ !pairDomZero x tHead then true
          else if m3ok = 0 ∧ ex = 0 ∧ 5 ≤ ones ∧ x != revSeq.getD 2 0 then true
          else if 1 ≤ pos ∧ !win5Bool w₃ w₂ w₁ w₀ x then true
          else
            let newOnes := if ex = 0 then ones + 1 else 0
            checkGapDFS T d m3ok left (rem - ex) newOnes w₂ w₁ w₀ x (x :: revSeq) := rfl

private lemma checkGapDFS_zero (T : List (Fin 8)) (d m3ok ones : ℕ)
    (w₃ w₂ w₁ w₀ : Fin 8) (revSeq : List (Fin 8)) :
    checkGapDFS T d m3ok 0 0 ones w₃ w₂ w₁ w₀ revSeq =
      let tHead2 := if 2 ≤ T.length then T.take 2 else T ++ [0]
      let th0 := tHead2.headD 0
      let th1 := tHead2.getLastD 0
      if !win5Bool w₂ w₁ w₀ 0 th0 then true
      else if !win5Bool w₁ w₀ 0 th0 th1 then true
      else !(fastCycleSecure2 ([0] ++ revSeq.reverse ++ [0] ++ T)) := rfl

/-- Runs `checkGapDFS` from the initial empty gap prefix. -/
@[expose] def runCheckGap (T : List (Fin 8)) (d m3ok : ℕ) : Bool :=
  let tLast2 := if 2 ≤ T.length then T.drop (T.length - 2) else [0] ++ T
  checkGapDFS T d m3ok d 2 0 0 (tLast2.headD 0) (tLast2.getLastD 0) 0 []

end GapDFS

/-! ### 2. Soundness Proof of `runCheckGap` -/

section GapSoundness

private lemma maskWt_le_three (x : Fin 8) : maskWt x ≤ 3 := by
  revert x; decide

private lemma maskWt_eq_one_mem {x : Fin 8} (h : maskWt x = 1) :
    x ∈ ([1, 2, 4] : List (Fin 8)) := by
  revert x h; decide

private lemma maskWt_eq_two_mem {x : Fin 8} (h : maskWt x = 2) :
    x ∈ ([3, 5, 6] : List (Fin 8)) := by
  revert x h; decide

private lemma maskWt_eq_three_eq {x : Fin 8} (h : maskWt x = 3) : x = 7 := by
  revert x h; decide

private def checkSixWindowM36 (m₁ m₂ : Fin 8) : Bool :=
  ([1, 2, 4] : List (Fin 8)).all fun m₃ ↦ (m₂ == m₃) ||
    ([1, 2, 4] : List (Fin 8)).all fun m₄ ↦ (m₃ == m₄) ||
      ([1, 2, 4] : List (Fin 8)).all fun m₅ ↦ (m₄ == m₅) ||
        ([1, 2, 4] : List (Fin 8)).all fun m₆ ↦ (m₅ == m₆) || (m₃ == m₆) ||
          (List.finRange 8).all fun a ↦ (List.finRange 8).all fun b ↦
            !(fastWindowInterior [a, m₁, m₂, m₃, m₄, m₅, m₆, b])

private lemma checkSixWindowM36_12 : checkSixWindowM36 1 2 = true := by decide
private lemma checkSixWindowM36_14 : checkSixWindowM36 1 4 = true := by decide
private lemma checkSixWindowM36_21 : checkSixWindowM36 2 1 = true := by decide
private lemma checkSixWindowM36_24 : checkSixWindowM36 2 4 = true := by decide
private lemma checkSixWindowM36_41 : checkSixWindowM36 4 1 = true := by decide
private lemma checkSixWindowM36_42 : checkSixWindowM36 4 2 = true := by decide

private lemma six_window_m3_eq_m6 {m₁ m₂ m₃ m₄ m₅ m₆ a b : Fin 8}
    (h1 : m₁ ∈ ([1, 2, 4] : List (Fin 8))) (h2 : m₂ ∈ ([1, 2, 4] : List (Fin 8)))
    (h3 : m₃ ∈ ([1, 2, 4] : List (Fin 8))) (h4 : m₄ ∈ ([1, 2, 4] : List (Fin 8)))
    (h5 : m₅ ∈ ([1, 2, 4] : List (Fin 8))) (h6 : m₆ ∈ ([1, 2, 4] : List (Fin 8)))
    (h12 : m₁ ≠ m₂) (h23 : m₂ ≠ m₃) (h34 : m₃ ≠ m₄) (h45 : m₄ ≠ m₅) (h56 : m₅ ≠ m₆)
    (hwin : fastWindowInterior [a, m₁, m₂, m₃, m₄, m₅, m₆, b] = true) : m₃ = m₆ := by
  have hpair : checkSixWindowM36 m₁ m₂ = true := by
    rcases List.mem_cons.mp h1 with rfl | h1
    · rcases List.mem_cons.mp h2 with rfl | h2
      · exact absurd rfl h12
      · rcases List.mem_cons.mp h2 with rfl | h2
        · exact checkSixWindowM36_12
        · rcases List.mem_cons.mp h2 with rfl | h2
          · exact checkSixWindowM36_14
          · cases h2
    · rcases List.mem_cons.mp h1 with rfl | h1
      · rcases List.mem_cons.mp h2 with rfl | h2
        · exact checkSixWindowM36_21
        · rcases List.mem_cons.mp h2 with rfl | h2
          · exact absurd rfl h12
          · rcases List.mem_cons.mp h2 with rfl | h2
            · exact checkSixWindowM36_24
            · cases h2
      · rcases List.mem_cons.mp h1 with rfl | h1
        · rcases List.mem_cons.mp h2 with rfl | h2
          · exact checkSixWindowM36_41
          · rcases List.mem_cons.mp h2 with rfl | h2
            · exact checkSixWindowM36_42
            · rcases List.mem_cons.mp h2 with rfl | h2
              · exact absurd rfl h12
              · cases h2
        · cases h1
  have h3' := List.all_eq_true.mp hpair m₃ h3
  simp only [beq_eq_false_iff_ne.mpr h23, Bool.false_or] at h3'
  have h4' := List.all_eq_true.mp h3' m₄ h4
  simp only [beq_eq_false_iff_ne.mpr h34, Bool.false_or] at h4'
  have h5' := List.all_eq_true.mp h4' m₅ h5
  simp only [beq_eq_false_iff_ne.mpr h45, Bool.false_or] at h5'
  have h6' := List.all_eq_true.mp h5' m₆ h6
  simp only [beq_eq_false_iff_ne.mpr h56, Bool.false_or] at h6'
  rcases Bool.or_eq_true _ _ |>.mp h6' with h36 | hall
  · exact beq_iff_eq.mp h36
  · have hxy := List.all_eq_true.mp (List.all_eq_true.mp hall a (List.mem_finRange _)) b
      (List.mem_finRange _)
    rw [hwin] at hxy; exact Bool.noConfusion hxy

private lemma pairDomZero_symm (x y : Fin 8) : pairDomZero x y = pairDomZero y x := by
  revert x y; decide

private lemma pairDomZero_t1_t2_eq {t x : Fin 8} (ht : maskWt t = 1) (hx : maskWt x = 2)
    (hdom : pairDomZero t x = true) : x.val = 7 - t.val := by
  revert t x ht hx hdom; decide

private lemma pairDomZero_adj_empty {k i : ℕ} (hk : 3 ≤ k) (hi : i < k)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (h0 : colType S ⟨i, hi⟩ = 0) :
    pairDomZero (colMask S ⟨(i + k - 1) % k, Nat.mod_lt _ (by omega)⟩)
      (colMask S ⟨(i + 1) % k, Nat.mod_lt _ (by omega)⟩) = true := by
  rw [pairDomZero_iff]
  intro r
  rw [maskMem_colMask, maskMem_colMask, decide_eq_true_eq, decide_eq_true_eq]
  have hr0 : (r, ⟨i, hi⟩) ∉ S := (colType_eq_zero_iff S ⟨i, hi⟩).mp h0 r
  obtain ⟨⟨rw_, cw⟩, hwS, hadj⟩ := hS.isDominatingSet (r, ⟨i, hi⟩) hr0
  have hwS' : (rw_, cw) ∈ S := Finset.mem_coe.mp hwS
  rcases boxProd_adj.mp hadj with ⟨_, hcw⟩ | ⟨hcw, hrw⟩
  · dsimp only at hcw
    exact absurd ((hcw.symm : cw = ⟨i, hi⟩) ▸ hwS') ((colType_eq_zero_iff S ⟨i, hi⟩).mp h0 rw_)
  · dsimp only at hcw hrw
    rw [← hrw] at hwS'
    have := cw.isLt
    rw [cycleGraph_adj_val_iff hk] at hcw
    dsimp only at hcw
    rcases hcw with h1 | h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      have hcw_eq : cw = ⟨(i + 1) % k, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      exact hcw_eq ▸ hwS'
    · left
      have hcw_eq : cw = ⟨(i + k - 1) % k, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by
          dsimp only
          rw [show i + k - 1 = cw.val + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt this])
      exact hcw_eq ▸ hwS'
    · right
      have hcw_eq : cw = ⟨(i + 1) % k, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp only; rw [h1, show k - 1 + 1 = k by omega, Nat.mod_self]; exact h2)
      exact hcw_eq ▸ hwS'
    · left
      have hcw_eq : cw = ⟨(i + k - 1) % k, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp only; rw [h2, zero_add, Nat.mod_eq_of_lt (by omega)]; exact h1)
      exact hcw_eq ▸ hwS'

private lemma not_pattern_one_one_zero {k : ℕ} (hk : 3 ≤ k) (hmod : k % 3 = 1) (s : ℕ)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1)
    (hprev : secureDominationNumber (pathGraph 3 □ cycleGraph (k - 3)) = k - 1)
    (h0 : colType S ⟨s % k, Nat.mod_lt _ (by omega)⟩ = 1)
    (h1 : colType S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩ = 1)
    (h2 : colType S ⟨(s + 2) % k, Nat.mod_lt _ (by omega)⟩ = 0) : False := by
  let r := (s + 2) % k
  have hr : r < k := Nat.mod_lt _ (by omega)
  let S₁ := (S.map (cylColRev k).toEquiv.toEmbedding).map
    (cylColRot k (k - 1 - r)).toEquiv.toEmbedding
  have hS₁ := isSecure_map_cylColRot (s := k - 1 - r) (isSecure_map_cylColRev hS)
  have hcard₁ : S₁.card = k + 1 := (Finset.card_map _).trans ((Finset.card_map _).trans hcard)
  refine not_pattern_zero_one_one hk hmod 0 hS₁ hcard₁ hprev ?_ ?_ ?_
  · rw [colType_cylColRevRot (by omega) r hr]
    convert h2 using 2; ext; dsimp only
    rw [Nat.zero_mod, Nat.sub_zero, show r + k = (s + 2) % k + k by rfl, Nat.add_mod_right,
      Nat.mod_mod]
  · rw [colType_cylColRevRot (by omega) r hr]
    convert h1 using 2; ext; dsimp only
    rw [show (0 + 1) % k = 1 by rw [zero_add, Nat.mod_eq_of_lt (by omega)]]
    rw [Nat.add_mod r (k - 1) k, Nat.mod_mod, ← Nat.add_mod,
      show s + 2 + (k - 1) = (s + 1) + 1 * k by omega, Nat.add_mul_mod_self_right]
  · rw [colType_cylColRevRot (by omega) r hr]
    convert h0 using 2; ext; dsimp only
    rw [show (0 + 2) % k = 2 by rw [zero_add, Nat.mod_eq_of_lt (by omega)]]
    rw [Nat.add_mod r (k - 2) k, Nat.mod_mod, ← Nat.add_mod,
      show s + 2 + (k - 2) = s + 1 * k by omega, Nat.add_mul_mod_self_right]

private lemma win5Bool_of_cycle {k : ℕ} (hk : 5 ≤ k) (s : ℕ)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    {a b c d e : Fin 8}
    (ha : a = colMask S ⟨(s + 0) % k, Nat.mod_lt _ (by omega)⟩)
    (hb : b = colMask S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩)
    (hc : c = colMask S ⟨(s + 2) % k, Nat.mod_lt _ (by omega)⟩)
    (hd : d = colMask S ⟨(s + 3) % k, Nat.mod_lt _ (by omega)⟩)
    (he : e = colMask S ⟨(s + 4) % k, Nat.mod_lt _ (by omega)⟩) :
    win5Bool a b c d e = true := by
  have hwin := fastWindowInterior_of_isSecure (m := 5) (by omega) hk s hS
  have hlist : (List.ofFn fun i : Fin 5 ↦
      colMask S ⟨(s + i.val) % k, Nat.mod_lt _ (by omega)⟩) = [a, b, c, d, e] := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, ha, hb, hc, hd, he]
  rw [hlist] at hwin
  exact win5Bool_of_fastWindowInterior hwin

private lemma list_ofFn_take_succ {α : Type*} {n : ℕ} (f : Fin n → α) {p : ℕ} (hp : p < n) :
    (List.ofFn f).take p ++ [f ⟨p, hp⟩] = (List.ofFn f).take (p + 1) := by
  have hlt : p < (List.ofFn f).length := by simp [hp]
  have hget : (List.ofFn f)[p] = f ⟨p, hp⟩ := by simp
  rw [← List.take_concat_get' (List.ofFn f) p hlt, hget]

private lemma sum_split_add {d : ℕ} (g : Fin d → ℕ) {p q : ℕ} (hpq : p + q = d) :
    (∑ i : Fin p, g ⟨i.val, by omega⟩) + ∑ i : Fin q, g ⟨p + i.val, by omega⟩ =
      ∑ j : Fin d, g j := by
  let h : ℕ → ℕ := fun i ↦ if hi : i < d then g ⟨i, hi⟩ else 0
  have h1 : (∑ i : Fin p, g ⟨i.val, by omega⟩) = ∑ i ∈ Finset.range p, h i := by
    rw [← Fin.sum_univ_eq_sum_range h p]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [h, show i.val < d by omega]
  have h2 : (∑ i : Fin q, g ⟨p + i.val, by omega⟩) = ∑ j ∈ Finset.range q, h (p + j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ h (p + j)) q]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [h, show p + j.val < d by omega]
  have h3 : (∑ j : Fin d, g j) = ∑ i ∈ Finset.range d, h i := by
    rw [← Fin.sum_univ_eq_sum_range h d]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [h, i.isLt]
  rw [h1, h2, h3, ← Finset.sum_range_add h p q, hpq]

private lemma checkGapDFS_zero_step {k d m m3ok ones : ℕ} (hk : k = 8 ∨ 10 ≤ k)
    (hd1 : 1 ≤ d) (hm1 : 1 ≤ m) (hk_eq : k = d + m + 2)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (h0 : colType S ⟨0, by omega⟩ = 0)
    (hd0 : colType S ⟨d + 1, by omega⟩ = 0)
    {w₃ w₂ w₁ w₀ : Fin 8} {revSeq : List (Fin 8)}
    (hrev : revSeq.reverse =
      (List.ofFn fun j : Fin d ↦ colMask S ⟨j.val + 1, by omega⟩).take d)
    (hw0 : w₀ = colMask S ⟨d % k, Nat.mod_lt _ (by omega)⟩)
    (hw1 : w₁ = colMask S ⟨(d + k - 1) % k, Nat.mod_lt _ (by omega)⟩)
    (hw2 : w₂ = colMask S ⟨(d + k - 2) % k, Nat.mod_lt _ (by omega)⟩)
    (hchk : checkGapDFS
      (List.ofFn fun i : Fin m ↦ colMask S ⟨d + 2 + i.val, by omega⟩)
      d m3ok 0 0 ones w₃ w₂ w₁ w₀ revSeq = true) : False := by
  let T : List (Fin 8) := List.ofFn fun i : Fin m ↦ colMask S ⟨d + 2 + i.val, by omega⟩
  let f : Fin d → Fin 8 := fun j ↦ colMask S ⟨j.val + 1, by omega⟩
  have hm0 : 0 < m := by omega
  have hk5 : 5 ≤ k := by omega
  have hlenT : T.length = m := by simp [T]
  rw [checkGapDFS_zero] at hchk
  dsimp only at hchk
  let tHead2 := if 2 ≤ T.length then T.take 2 else T ++ [0]
  have hth0 : tHead2.headD 0 = colMask S ⟨(k - 2 + d + 4) % k, Nat.mod_lt _ (by omega)⟩ := by
    dsimp only [tHead2]
    have hidx : (k - 2 + d + 4) % k = d + 2 := by
      rw [show k - 2 + d + 4 = (d + 2) + 1 * k by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
    have heq_mask : colMask S ⟨(k - 2 + d + 4) % k, Nat.mod_lt _ (by omega)⟩ =
        colMask S ⟨d + 2, by omega⟩ := congrArg (colMask S) (Fin.ext hidx)
    rw [heq_mask]
    split_ifs with h2
    · rw [List.headD_eq_head?, List.head?_take]
      have : (if 2 = 0 then none else T.head?) = T.head? := by simp
      rw [this, List.head?_eq_getElem?]
      simp [T, hm0]
    · rw [List.headD_eq_head?, List.head?_append, List.head?_eq_getElem?]
      simp [T, hm0]
  have hth1 : tHead2.getLastD 0 =
      colMask S ⟨(k - 1 + d + 4) % k, Nat.mod_lt _ (by omega)⟩ := by
    dsimp only [tHead2]
    by_cases h2 : 2 ≤ T.length
    · rw [ite_eq_left h2]
      have hidx : (k - 1 + d + 4) % k = d + 3 := by
        rw [hlenT] at h2
        rw [show k - 1 + d + 4 = (d + 3) + 1 * k by omega, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega)]
      have heq_mask : colMask S ⟨(k - 1 + d + 4) % k, Nat.mod_lt _ (by omega)⟩ =
          colMask S ⟨d + 3, by omega⟩ := congrArg (colMask S) (Fin.ext hidx)
      rw [heq_mask, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
      rw [hlenT] at h2
      simp only [List.length_take, hlenT, min_eq_left h2, Nat.add_one_sub_one,
        List.getElem?_take, show 1 < 2 by omega, ↓reduceIte, T, List.getElem?_ofFn,
        dite_eq_left_of_eq_true (eq_true (by omega : 1 < m)), Option.getD_some]
    · rw [ite_eq_right h2]
      rw [hlenT] at h2
      have hm_eq1 : m = 1 := by omega
      have hidx : (k - 1 + d + 4) % k = 0 := by
        rw [show k - 1 + d + 4 = 0 + 2 * k by omega, Nat.add_mul_mod_self_right, Nat.zero_mod]
      have heq_mask : colMask S ⟨(k - 1 + d + 4) % k, Nat.mod_lt _ (by omega)⟩ = 0 :=
        (congrArg (colMask S) (Fin.ext hidx)).trans (colMask_eq_zero_iff.mpr h0)
      rw [heq_mask, List.getLastD_eq_getLast?,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rfl
  have hwin_a : win5Bool w₂ w₁ w₀ 0 (tHead2.headD 0) = true := by
    refine win5Bool_of_cycle hk5 (k - 2 + d) hS ?_ ?_ ?_ ?_ ?_
    · rw [hw2]; congr 1; exact Fin.ext (by dsimp only; congr 1; omega)
    · rw [hw1]; congr 1; exact Fin.ext (by dsimp only; congr 1; omega)
    · rw [hw0]; congr 1; exact Fin.ext (by
        dsimp only; rw [show k - 2 + d + 2 = d + 1 * k by omega, Nat.add_mul_mod_self_right])
    · rw [colMask_eq_zero_iff.mpr]
      convert hd0 using 2; exact Fin.ext (by
        dsimp only; rw [show k - 2 + d + 3 = (d + 1) + 1 * k by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)])
    · exact hth0
  have hwin_b : win5Bool w₁ w₀ 0 (tHead2.headD 0) (tHead2.getLastD 0) = true := by
    refine win5Bool_of_cycle hk5 (k - 1 + d) hS ?_ ?_ ?_ ?_ ?_
    · rw [hw1]; congr 1; exact Fin.ext (by dsimp only; congr 1; omega)
    · rw [hw0]; congr 1; exact Fin.ext (by
        dsimp only; rw [show k - 1 + d + 1 = d + 1 * k by omega, Nat.add_mul_mod_self_right])
    · rw [colMask_eq_zero_iff.mpr]
      convert hd0 using 2; exact Fin.ext (by
        dsimp only; rw [show k - 1 + d + 2 = (d + 1) + 1 * k by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)])
    · rw [hth0]; congr 1; exact Fin.ext (by
        dsimp only; rw [show k - 2 + d + 4 = (k - 1 + d + 3) by omega])
    · exact hth1
  have hfast : fastCycleSecure2 ([0] ++ revSeq.reverse ++ [0] ++ T) = false := by
    change (if !(win5Bool w₂ w₁ w₀ 0 (tHead2.headD 0)) then true
      else if !(win5Bool w₁ w₀ 0 (tHead2.headD 0) (tHead2.getLastD 0)) then true
      else !(fastCycleSecure2 ([0] ++ revSeq.reverse ++ [0] ++ T))) = true at hchk
    simp only [hwin_a, hwin_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.not_eq_true'] at hchk
    exact hchk
  have hrev_eq : revSeq.reverse = List.ofFn f := by
    rw [hrev, List.take_of_length_le (by simp)]
  have hfull : [0] ++ revSeq.reverse ++ [0] ++ T = List.ofFn (colMask S) := by
    rw [hrev_eq]
    apply List.ext_getElem?
    intro i
    by_cases hi0 : i = 0
    · subst hi0; simp [colMask_eq_zero_iff.mpr h0, show 0 < k by omega]
    · by_cases hid : i ≤ d
      · rw [List.append_assoc, List.append_assoc,
          List.getElem?_append_right (by simp; omega), List.length_singleton]
        have hi1 : i - 1 < (List.ofFn f).length := by simp; omega
        rw [List.getElem?_append_left hi1, List.getElem?_ofFn, List.getElem?_ofFn,
          dite_eq_left_of_eq_true (eq_true (by omega : i - 1 < d)),
          dite_eq_left_of_eq_true (eq_true (by omega : i < k))]
        congr 1; dsimp [f]; congr 1; ext; dsimp only; omega
      · by_cases hid1 : i = d + 1
        · subst hid1
          rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp),
            List.getElem?_append_right (by simp), List.getElem?_append_left (by simp)]
          simp only [List.length_singleton, List.length_ofFn, show d + 1 - 1 - d = 0 by omega,
            List.getElem?_cons_zero, List.getElem?_ofFn,
            dite_eq_left_of_eq_true (eq_true (by omega : d + 1 < k))]
          exact congrArg some (colMask_eq_zero_iff.mpr hd0).symm
        · by_cases hik : i < k
          · rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp; omega),
              List.getElem?_append_right (by simp; omega),
              List.getElem?_append_right (by simp; omega)]
            simp only [List.length_singleton, List.length_ofFn, T, List.getElem?_ofFn,
              dite_eq_left_of_eq_true (eq_true (by omega : i - 1 - d - 1 < m)),
              dite_eq_left_of_eq_true (eq_true hik)]
            congr 1; congr 1; ext; dsimp only; omega
          · rw [List.getElem?_eq_none (by simp [hlenT]; omega),
              List.getElem?_ofFn, dite_eq_right_of_eq_false (eq_false hik)]
  rw [hfull, fastCycleSecure2_eq_fastCycleSecure, fastCycleSecure_ofFn (by omega) hS] at hfast
  exact Bool.noConfusion hfast

private lemma checkGapDFS_cand_mem {m3ok left pos rem ones : ℕ} {tLast tHead x : Fin 8}
    (hx_ge1 : 1 ≤ maskWt x) (hx_le3 : maskWt x ≤ 3)
    (h3_rem : maskWt x = 3 → m3ok = 1 ∧ rem = 2)
    (hno_c1 : maskWt x = 1 →
      ¬ ((m3ok = 0 ∧ 8 ≤ ones) ∨ (pos = 0 ∧ maskWt tLast = 1) ∨
        (m3ok = 0 ∧ pos = 1 ∧ rem = 2) ∨ (m3ok = 0 ∧ left = 0 ∧ rem ≥ 1) ∨
        (left = 0 ∧ maskWt tHead = 1)))
    (hc2_cond : maskWt x = 2 →
      (m3ok = 0 ∧ ((rem = 2 ∧ pos ≤ 1) ∨ (rem = 1 ∧ left ≤ 1))) ∨ (m3ok ≠ 0 ∧ rem ≥ 1))
    (hc2_last : m3ok = 0 → pos = 0 → maskWt tLast = 1 → maskWt x = 2 →
      x.val = 7 - tLast.val)
    (hc2_head : m3ok = 0 → left = 0 → maskWt tHead = 1 → maskWt x = 2 →
      x.val = 7 - tHead.val) :
    (x, maskWt x - 1) ∈
      (if m3ok = 1 ∧ rem = 2 then ([(7, 2)] : List (Fin 8 × ℕ)) else []) ++
      (if (m3ok = 0 ∧ ((rem = 2 ∧ pos ≤ 1) ∨ (rem = 1 ∧ left ≤ 1))) ∨
          (m3ok ≠ 0 ∧ rem ≥ 1) then
        if m3ok = 0 ∧ pos = 0 ∧ maskWt tLast = 1 then [(⟨7 - tLast.val, by omega⟩, 1)]
        else if m3ok = 0 ∧ left = 0 ∧ maskWt tHead = 1 then
          [(⟨7 - tHead.val, by omega⟩, 1)]
        else [(3, 1), (5, 1), (6, 1)]
      else []) ++
      (if (m3ok = 0 ∧ 8 ≤ ones) ∨
          (pos = 0 ∧ maskWt tLast = 1) ∨
          (m3ok = 0 ∧ pos = 1 ∧ rem = 2) ∨
          (m3ok = 0 ∧ left = 0 ∧ rem ≥ 1) ∨
          (left = 0 ∧ maskWt tHead = 1) then []
      else [(1, 0), (2, 0), (4, 0)]) := by
  rcases (show maskWt x = 1 ∨ maskWt x = 2 ∨ maskWt x = 3 by omega) with hx1 | hx2 | hx3
  · rw [hx1, Nat.sub_self, List.mem_append, List.mem_append]
    right
    rw [ite_eq_right (hno_c1 hx1)]
    have hmem := maskWt_eq_one_mem hx1
    rcases List.mem_cons.mp hmem with h | h
    · simp [h]
    · rcases List.mem_cons.mp h with h | h
      · simp [h]
      · rcases List.mem_cons.mp h with h | h
        · simp [h]
        · cases h
  · rw [hx2, show 2 - 1 = 1 by rfl, List.mem_append, List.mem_append]
    left; right
    rw [ite_eq_left (hc2_cond hx2)]
    by_cases hb_last : m3ok = 0 ∧ pos = 0 ∧ maskWt tLast = 1
    · rw [ite_eq_left hb_last]
      simp only [List.mem_singleton, Prod.mk.injEq, Fin.ext_iff, and_true]
      exact hc2_last hb_last.1 hb_last.2.1 hb_last.2.2 hx2
    · rw [ite_eq_right hb_last]
      by_cases hb_head : m3ok = 0 ∧ left = 0 ∧ maskWt tHead = 1
      · rw [ite_eq_left hb_head]
        simp only [List.mem_singleton, Prod.mk.injEq, Fin.ext_iff, and_true]
        exact hc2_head hb_head.1 hb_head.2.1 hb_head.2.2 hx2
      · rw [ite_eq_right hb_head]
        have hmem := maskWt_eq_two_mem hx2
        rcases List.mem_cons.mp hmem with h | h
        · simp [h]
        · rcases List.mem_cons.mp h with h | h
          · simp [h]
          · rcases List.mem_cons.mp h with h | h
            · simp [h]
            · cases h
  · have hx7 : x = 7 := maskWt_eq_three_eq hx3
    obtain ⟨hm1', hr2⟩ := h3_rem hx3
    rw [hx3, show 3 - 1 = 2 by rfl, hx7, List.mem_append, List.mem_append]
    left; left
    have h12 : m3ok = 1 ∧ rem = 2 := ⟨hm1', hr2⟩
    rw [ite_eq_left h12]
    simp

private lemma gap_maskWt_eq {k : ℕ} (S : Finset (Fin 3 × Fin k)) {idx : ℕ} (hidx : idx < k) :
    maskWt (colMask S ⟨idx, hidx⟩) = colType S ⟨idx, hidx⟩ :=
  (maskWt_eq_maskCard _).trans (colType_eq_maskCard_colMask _ _).symm

private lemma gap_maskWt_sum_eq_two {k d : ℕ} (hdk : d + 1 ≤ k) {S : Finset (Fin 3 × Fin k)}
    (hex : (∑ j : Fin d, (colType S ⟨j.val + 1, by omega⟩ - 1)) = 2) :
    (∑ j : Fin d, (maskWt (colMask S ⟨j.val + 1, by omega⟩) - 1)) = 2 := by
  rw [← hex]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gap_maskWt_eq]

private lemma gap_rem_split {k d left rem : ℕ} (hdk : d + 1 ≤ k) (hle : left + 1 ≤ d)
    {S : Finset (Fin 3 × Fin k)} {x : Fin 8}
    (hx : x = colMask S ⟨d - (left + 1) + 1, by omega⟩)
    (hrem : rem = ∑ i : Fin (left + 1),
      (maskWt (colMask S ⟨(d - (left + 1) + i.val) + 1, by omega⟩) - 1)) :
    rem = (maskWt x - 1) + ∑ i : Fin left,
      (maskWt (colMask S ⟨((d - (left + 1) + 1) + i.val) + 1, by omega⟩) - 1) := by
  have h := hrem
  rw [Fin.sum_univ_succ] at h
  refine h.trans (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ ↦ ?_))
  · simp only [Fin.val_zero, add_zero]; rw [hx]
  · congr 3; exact Fin.ext (by simp only [Fin.val_succ]; omega)

private lemma gap_maskWt_ge_one {k d : ℕ} (hdk : d + 1 ≤ k) {S : Finset (Fin 3 × Fin k)}
    (hnz : ∀ j : Fin d, 1 ≤ colType S ⟨j.val + 1, by omega⟩) {t : ℕ} (ht : t < d) :
    1 ≤ maskWt (colMask S ⟨t + 1, by omega⟩) := by
  rw [gap_maskWt_eq]; exact hnz ⟨t, ht⟩

private lemma checkGapDFS_succ_bounds {k d m m3ok left rem : ℕ}
    (_hk : k = 8 ∨ 10 ≤ k) (hd1 : 1 ≤ d) (hm1 : 1 ≤ m) (hk_eq : k = d + m + 2)
    (hle : left + 1 ≤ d) {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1)
    (h0 : colType S ⟨0, by omega⟩ = 0)
    (hd0 : colType S ⟨d + 1, by omega⟩ = 0)
    (hnz : ∀ j : Fin d, 1 ≤ colType S ⟨j.val + 1, by omega⟩)
    (hex : (∑ j : Fin d, (colType S ⟨j.val + 1, by omega⟩ - 1)) = 2)
    (hmod : m3ok = 0 → k % 3 = 1)
    (hprev : m3ok = 0 → secureDominationNumber (pathGraph 3 □ cycleGraph (k - 3)) = k - 1)
    (hrem : rem = ∑ i : Fin (left + 1),
      (maskWt (colMask S ⟨(d - (left + 1) + i.val) + 1, by omega⟩) - 1)) :
    (¬ rem > 2 * (left + 1)) ∧
    (¬ (m3ok = 0 ∧ rem > left + 1)) ∧
    (¬ (m3ok = 0 ∧ d - (left + 1) = 2 ∧ rem = 2)) ∧
    (¬ (m3ok = 0 ∧ left + 1 = 2 ∧ rem = 0)) := by
  have hf_sum := gap_maskWt_sum_eq_two (by omega : d + 1 ≤ k) hex
  have hwt_idx (t : ℕ) (_ : t < d) := gap_maskWt_eq S (by omega : t + 1 < k)
  have hf_ge (t : ℕ) (ht : t < d) := gap_maskWt_ge_one (by omega : d + 1 ≤ k) hnz ht
  set pos := d - (left + 1)
  have hpos_lt : pos < d := by omega
  have hm3 : m3ok = 0 → typeCount S 3 = 0 := fun hz ↦
    typeCount_three_eq_zero_of_card_eq_succ (by omega) (hmod hz) hS hcard (hprev hz)
  have hno011 : m3ok = 0 → ∀ s : ℕ,
      ¬ (colType S ⟨s % k, Nat.mod_lt _ (by omega)⟩ = 0 ∧
         colType S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩ = 1 ∧
         colType S ⟨(s + 2) % k, Nat.mod_lt _ (by omega)⟩ = 1) := by
    rintro hz s ⟨hs0, hs1, hs2⟩
    exact not_pattern_zero_one_one (by omega) (hmod hz) s hS hcard (hprev hz) hs0 hs1 hs2
  have hno110 : m3ok = 0 → ∀ s : ℕ,
      ¬ (colType S ⟨s % k, Nat.mod_lt _ (by omega)⟩ = 1 ∧
         colType S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩ = 1 ∧
         colType S ⟨(s + 2) % k, Nat.mod_lt _ (by omega)⟩ = 0) := by
    rintro hz s ⟨hs0, hs1, hs2⟩
    exact not_pattern_one_one_zero (by omega) (hmod hz) s hS hcard (hprev hz) hs0 hs1 hs2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hle_sum : ∑ i : Fin (left + 1), (maskWt (colMask S ⟨(pos + i.val) + 1, by omega⟩) - 1) ≤
        2 * (left + 1) := by
      calc ∑ i : Fin (left + 1), (maskWt (colMask S ⟨(pos + i.val) + 1, by omega⟩) - 1)
          ≤ ∑ _i : Fin (left + 1), 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              have := maskWt_le_three (colMask S ⟨(pos + i.val) + 1, by omega⟩); omega
        _ = 2 * (left + 1) := by simp [mul_comm]
    rw [hrem]; exact Nat.not_lt.mpr hle_sum
  · rintro ⟨hm0, hgt⟩
    have hm3_0 := hm3 hm0
    have hle_sum : ∑ i : Fin (left + 1),
        (maskWt (colMask S ⟨(pos + i.val) + 1, by omega⟩) - 1) ≤ left + 1 := by
      calc ∑ i : Fin (left + 1), (maskWt (colMask S ⟨(pos + i.val) + 1, by omega⟩) - 1)
          ≤ ∑ _i : Fin (left + 1), 1 := Finset.sum_le_sum fun i _ ↦ by
            have hc_le : colType S ⟨(pos + i.val) + 1, by omega⟩ ≤ 3 := by
              simpa only [Fintype.card_fin] using colType_le_card S _
            have hc_ne3 : colType S ⟨(pos + i.val) + 1, by omega⟩ ≠ 3 := fun h3 ↦ by
              have := le_typeCount_of_mem h3; omega
            have hwi := hwt_idx (pos + i.val) (by omega)
            omega
        _ = left + 1 := by simp
    rw [← hrem] at hle_sum; omega
  · rintro ⟨hm0, hp2, hr2⟩
    have hpre0 : (∑ i : Fin 2, (maskWt (colMask S ⟨i.val + 1, by omega⟩) - 1)) = 0 := by
      have hs := sum_split_add (fun j : Fin d ↦ maskWt (colMask S ⟨j.val + 1, by omega⟩) - 1)
        (p := 2) (q := left + 1) (by omega)
      rw [hf_sum] at hs
      have hrem_eq : (∑ i : Fin (left + 1),
          (maskWt (colMask S ⟨(2 + i.val) + 1, by omega⟩) - 1)) = rem := by
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hrem.symm
        congr 3; exact Fin.ext (by dsimp only; omega)
      rw [hrem_eq] at hs
      have hcancel : ∀ a : ℕ, a + rem = 2 → a = 0 := fun a ha ↦ by omega
      exact (Finset.sum_congr rfl fun _ _ ↦ rfl).trans (hcancel _ hs)
    rw [Fin.sum_univ_two] at hpre0
    simp only [Fin.val_zero, Fin.val_one] at hpre0
    have hc1 : colType S ⟨1, by omega⟩ = 1 :=
      (hwt_idx 0 (by omega)).symm.trans (by have := hf_ge 0 (by omega); omega)
    have hc2 : colType S ⟨2, by omega⟩ = 1 :=
      (hwt_idx 1 (by omega)).symm.trans (by have := hf_ge 1 (by omega); omega)
    refine hno011 hm0 0 ⟨?_, ?_, ?_⟩
    · exact (congrArg (colType S) (Fin.ext (by simp))).trans h0
    · exact (congrArg (colType S) (Fin.ext (by
        dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by omega)]))).trans hc1
    · exact (congrArg (colType S) (Fin.ext (by
        dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by omega)]))).trans hc2
  · rintro ⟨hm0, hl2, hr0⟩
    have hl1 : left = 1 := by omega
    have hrem0 : (∑ i : Fin 2, (maskWt (colMask S ⟨(pos + i.val) + 1, by omega⟩) - 1)) = 0 := by
      have hrem' := hrem; subst hl1; rw [← hrem']; exact hr0
    rw [Fin.sum_univ_two] at hrem0
    simp only [Fin.val_zero, Fin.val_one, add_zero] at hrem0
    have hc1 : colType S ⟨(d - 1 + k) % k, Nat.mod_lt _ (by omega)⟩ = 1 := by
      have : (d - 1 + k) % k = pos + 1 := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      have h1 := hf_ge pos hpos_lt; have hw := hwt_idx pos hpos_lt
      have hc : colType S ⟨pos + 1, by omega⟩ = 1 := by omega
      exact (congrArg (colType S) (Fin.ext (by dsimp only; omega))).trans hc
    have hc2 : colType S ⟨(d - 1 + 1) % k, Nat.mod_lt _ (by omega)⟩ = 1 := by
      have : (d - 1 + 1) % k = pos + 1 + 1 := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h1 := hf_ge (pos + 1) (by omega); have hw := hwt_idx (pos + 1) (by omega)
      have hc : colType S ⟨pos + 1 + 1, by omega⟩ = 1 := by omega
      exact (congrArg (colType S) (Fin.ext (by dsimp only; omega))).trans hc
    refine hno110 hm0 (d - 1) ⟨?_, hc2, ?_⟩
    · exact (congrArg (colType S) (Fin.ext (by dsimp only; rw [Nat.add_mod_right]))).trans hc1
    · exact (congrArg (colType S) (Fin.ext (by
        dsimp only; rw [show d - 1 + 2 = d + 1 by omega, Nat.mod_eq_of_lt (by omega)]))).trans hd0

private lemma checkGapDFS_succ_no_c1 {k d m m3ok left rem ones : ℕ}
    (hk : k = 8 ∨ 10 ≤ k) (hd1 : 1 ≤ d) (hm1 : 1 ≤ m) (hk_eq : k = d + m + 2)
    (hle : left + 1 ≤ d) {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1)
    (h0 : colType S ⟨0, by omega⟩ = 0)
    (hd0 : colType S ⟨d + 1, by omega⟩ = 0)
    (hnz : ∀ j : Fin d, 1 ≤ colType S ⟨j.val + 1, by omega⟩)
    (hex : (∑ j : Fin d, (colType S ⟨j.val + 1, by omega⟩ - 1)) = 2)
    (hmod : m3ok = 0 → k % 3 = 1)
    (hprev : m3ok = 0 → secureDominationNumber (pathGraph 3 □ cycleGraph (k - 3)) = k - 1)
    {T : List (Fin 8)}
    (hThead : T.headD 0 = colMask S ⟨d + 2, by omega⟩)
    (hTlast : T.getLastD 0 = colMask S ⟨k - 1, by omega⟩)
    (hrem : rem = ∑ i : Fin (left + 1),
      (maskWt (colMask S ⟨(d - (left + 1) + i.val) + 1, by omega⟩) - 1))
    (hones1 : ones ≤ d - (left + 1))
    (hones2 : ∀ t < ones,
      maskWt (colMask S ⟨(d - (left + 1) - 1 - t) + 1, by omega⟩) = 1)
    {x : Fin 8} (hx : x = colMask S ⟨d - (left + 1) + 1, by omega⟩) :
    maskWt x = 1 →
      ¬ ((m3ok = 0 ∧ 8 ≤ ones) ∨ (d - (left + 1) = 0 ∧ maskWt (T.getLastD 0) = 1) ∨
        (m3ok = 0 ∧ d - (left + 1) = 1 ∧ rem = 2) ∨ (m3ok = 0 ∧ left = 0 ∧ rem ≥ 1) ∨
        (left = 0 ∧ maskWt (T.headD 0) = 1)) := by
  set pos := d - (left + 1)
  have hpos_lt : pos < d := by omega
  have hwt_idx (t : ℕ) (_ : t < d) := gap_maskWt_eq S (by omega : t + 1 < k)
  have hf_ge (t : ℕ) (ht : t < d) := gap_maskWt_ge_one (by omega : d + 1 ≤ k) hnz ht
  have hf_sum := gap_maskWt_sum_eq_two (by omega : d + 1 ≤ k) hex
  have hrem_split := gap_rem_split (by omega : d + 1 ≤ k) hle hx hrem
  intro hx1
  rintro (⟨hm0, ho8⟩ | ⟨hp0, htl⟩ | ⟨hm0, hp1, hr2⟩ | ⟨hm0, hl0, hr1⟩ | ⟨hl0, hth⟩)
  · have hpos8 : 8 ≤ pos := by omega
    refine not_pattern_nine_type_one (by omega) (hmod hm0) (pos - 7) hS hcard (hprev hm0)
      fun j ↦ ?_
    have hj9 := j.isLt
    have hlt_k : pos - 7 + j.val < k := by omega
    by_cases hj8 : j.val = 8
    · have hcx : colType S ⟨pos + 1, by omega⟩ = 1 := by
        rw [← hwt_idx pos hpos_lt, ← hx]; exact hx1
      exact (congrArg (colType S) (Fin.ext (by
        dsimp only; rw [Nat.mod_eq_of_lt hlt_k]; omega))).trans hcx
    · have ht := hones2 (7 - j.val) (by omega)
      rw [hwt_idx _ (by omega)] at ht
      exact (congrArg (colType S) (Fin.ext (by
        dsimp only; rw [Nat.mod_eq_of_lt hlt_k]; omega))).trans ht
  · have hcard0 := card_around_zero_ge_three (by omega) (k - 2) hS
      ((congrArg (colType S) (Fin.ext (by
        dsimp only
        rw [show k - 2 + 2 = 0 + 1 * k by omega, Nat.add_mul_mod_self_right, Nat.zero_mod]))).trans
        h0)
    have hcol_last : colType S ⟨(k - 2 + 1) % k, Nat.mod_lt _ (by omega)⟩ = 1 := by
      rw [hTlast, maskWt_eq_maskCard, ← colType_eq_maskCard_colMask] at htl
      refine (congrArg (colType S) (Fin.ext ?_)).trans htl
      dsimp only; rw [show k - 2 + 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    have hcol_first : colType S ⟨(k - 2 + 3) % k, Nat.mod_lt _ (by omega)⟩ = 1 := by
      have hc1 : colType S ⟨1, by omega⟩ = 1 := by
        rw [← hwt_idx 0 (by omega), show (⟨0 + 1, by omega⟩ : Fin k) = ⟨pos + 1, by omega⟩ from
          Fin.ext (by dsimp only; omega), ← hx]
        exact hx1
      exact (congrArg (colType S) (Fin.ext (by
        dsimp only
        rw [show k - 2 + 3 = 1 + 1 * k by omega, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega)]))).trans hc1
    omega
  · have hpre0 : (∑ i : Fin 1, (maskWt (colMask S ⟨i.val + 1, by omega⟩) - 1)) = 0 := by
      have hs := sum_split_add (fun j : Fin d ↦ maskWt (colMask S ⟨j.val + 1, by omega⟩) - 1)
        (p := 1) (q := left + 1) (by omega)
      rw [hf_sum] at hs
      have hrem_eq : (∑ i : Fin (left + 1),
          (maskWt (colMask S ⟨(1 + i.val) + 1, by omega⟩) - 1)) = rem := by
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hrem.symm
        congr 3; exact Fin.ext (by dsimp only; omega)
      rw [hrem_eq] at hs
      have hcancel : ∀ a : ℕ, a + rem = 2 → rem = 2 → a = 0 := fun a ha h2 ↦ by omega
      exact (Finset.sum_congr rfl fun _ _ ↦ rfl).trans (hcancel _ hs hr2)
    rw [Fin.sum_univ_one] at hpre0
    simp only [Fin.val_zero] at hpre0
    have hc1 : colType S ⟨1, by omega⟩ = 1 :=
      (hwt_idx 0 (by omega)).symm.trans (by have := hf_ge 0 (by omega); omega)
    have hc2 : colType S ⟨2, by omega⟩ = 1 := by
      rw [← hwt_idx 1 (by omega), show (⟨1 + 1, by omega⟩ : Fin k) = ⟨pos + 1, by omega⟩ from
        Fin.ext (by dsimp only; omega), ← hx]
      exact hx1
    refine not_pattern_zero_one_one (by omega) (hmod hm0) 0 hS hcard (hprev hm0) ?_ ?_ ?_
    · exact (congrArg (colType S) (Fin.ext (by simp))).trans h0
    · exact (congrArg (colType S) (Fin.ext (by
        dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by omega)]))).trans hc1
    · exact (congrArg (colType S) (Fin.ext (by
        dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by omega)]))).trans hc2
  · have hrem_zero : rem = 0 := by
      have h' := hrem_split
      subst hl0
      rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero, hx1] at h'
      omega
    omega
  · have hcard0 := card_around_zero_ge_three (by omega) (d - 1) hS
      ((congrArg (colType S) (Fin.ext (by
        dsimp only; rw [show d - 1 + 2 = d + 1 by omega, Nat.mod_eq_of_lt (by omega)]))).trans hd0)
    have hcol_d : colType S ⟨(d - 1 + 1) % k, Nat.mod_lt _ (by omega)⟩ = 1 := by
      have hcd : colType S ⟨d, by omega⟩ = 1 := by
        have hidx : (⟨d, by omega⟩ : Fin k) = ⟨pos + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx, ← hwt_idx pos hpos_lt, ← hx]; exact hx1
      exact (congrArg (colType S) (Fin.ext (by
        dsimp only; rw [show d - 1 + 1 = d by omega, Nat.mod_eq_of_lt (by omega)]))).trans hcd
    have hcol_head : colType S ⟨(d - 1 + 3) % k, Nat.mod_lt _ (by omega)⟩ = 1 := by
      rw [hThead, maskWt_eq_maskCard, ← colType_eq_maskCard_colMask] at hth
      refine (congrArg (colType S) (Fin.ext ?_)).trans hth
      dsimp only; rw [show d - 1 + 3 = d + 2 by omega, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma checkGapDFS_succ_c2 {k d m m3ok left rem : ℕ}
    (_hk : k = 8 ∨ 10 ≤ k) (hd1 : 1 ≤ d) (hm1 : 1 ≤ m) (hk_eq : k = d + m + 2)
    (hle : left + 1 ≤ d) {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1)
    (h0 : colType S ⟨0, by omega⟩ = 0)
    (hd0 : colType S ⟨d + 1, by omega⟩ = 0)
    (hnz : ∀ j : Fin d, 1 ≤ colType S ⟨j.val + 1, by omega⟩)
    (_hex : (∑ j : Fin d, (colType S ⟨j.val + 1, by omega⟩ - 1)) = 2)
    (hmod : m3ok = 0 → k % 3 = 1)
    (hprev : m3ok = 0 → secureDominationNumber (pathGraph 3 □ cycleGraph (k - 3)) = k - 1)
    (hrem : rem = ∑ i : Fin (left + 1),
      (maskWt (colMask S ⟨(d - (left + 1) + i.val) + 1, by omega⟩) - 1))
    (hsplit_all : (∑ i : Fin (d - (left + 1)),
      (maskWt (colMask S ⟨i.val + 1, by omega⟩) - 1)) + rem = 2)
    {x : Fin 8}
    (hrem_split : rem = (maskWt x - 1) + ∑ i : Fin left,
      (maskWt (colMask S ⟨((d - (left + 1) + 1) + i.val) + 1, by omega⟩) - 1))
    (hnot_b2 : ¬ (m3ok = 0 ∧ rem > left + 1)) :
    maskWt x = 2 →
      (m3ok = 0 ∧ ((rem = 2 ∧ d - (left + 1) ≤ 1) ∨ (rem = 1 ∧ left ≤ 1))) ∨
      (m3ok ≠ 0 ∧ rem ≥ 1) := by
  set pos := d - (left + 1)
  have hwt_idx : ∀ (t : ℕ) (ht : t < d),
      maskWt (colMask S ⟨t + 1, by omega⟩) = colType S ⟨t + 1, by omega⟩ := fun t ht ↦
    (maskWt_eq_maskCard _).trans (colType_eq_maskCard_colMask _ _).symm
  have hf_ge : ∀ (t : ℕ) (ht : t < d), 1 ≤ maskWt (colMask S ⟨t + 1, by omega⟩) := fun t ht ↦ by
    rw [hwt_idx t ht]; exact hnz ⟨t, ht⟩
  intro hx2
  have hex1 : maskWt x - 1 = 1 := by omega
  have hr_le2 : rem ≤ 2 := hsplit_all ▸ Nat.le_add_left rem _
  have hr_ge1 : 1 ≤ rem := by
    have h1 : 1 ≤ maskWt x - 1 := by omega
    exact h1.trans (hrem_split ▸ Nat.le_add_right _ _)
  by_cases hm0 : m3ok = 0
  · left; refine ⟨hm0, ?_⟩
    rcases (show rem = 1 ∨ rem = 2 by omega) with hr1 | hr2
    · right; refine ⟨hr1, ?_⟩
      by_contra hlt
      have hl2 : 2 ≤ left := by omega
      have htail0 : (∑ i : Fin left,
          (maskWt (colMask S ⟨((pos + 1) + i.val) + 1, by omega⟩) - 1)) = 0 := by
        have hcancel : ∀ a : ℕ, (maskWt x - 1) + a = rem → a = 0 := fun a ha ↦ by omega
        exact hcancel _ hrem_split.symm
      have hzero : ∀ i : Fin left,
          maskWt (colMask S ⟨((pos + 1) + i.val) + 1, by omega⟩) = 1 := fun i ↦ by
        have hi0 := Finset.sum_eq_zero_iff.mp htail0 i (Finset.mem_univ i)
        have hi1 := hf_ge ((pos + 1) + i.val) (by omega)
        omega
      have hlast1 := hzero ⟨left - 2, by omega⟩
      have hlast2 := hzero ⟨left - 1, by omega⟩
      rw [hwt_idx _ (by omega)] at hlast1 hlast2
      refine not_pattern_one_one_zero (by omega) (hmod hm0) (d - 1) hS hcard (hprev hm0)
        ?_ ?_ ?_
      · exact (congrArg (colType S) (Fin.ext (by
          dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega))).trans hlast1
      · exact (congrArg (colType S) (Fin.ext (by
          dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega))).trans hlast2
      · exact (congrArg (colType S) (Fin.ext (by
          dsimp only; rw [show d - 1 + 2 = d + 1 by omega, Nat.mod_eq_of_lt (by omega)]))).trans hd0
    · left; refine ⟨hr2, ?_⟩
      by_contra hp2
      have hp2' : 2 ≤ pos := by omega
      have hpre0 : (∑ i : Fin pos, (maskWt (colMask S ⟨i.val + 1, by omega⟩) - 1)) = 0 := by
        have hcancel : ∀ a : ℕ, a + rem = 2 → a = 0 := fun a ha ↦ by omega
        exact hcancel _ hsplit_all
      have hzero : ∀ i : Fin pos, maskWt (colMask S ⟨i.val + 1, by omega⟩) = 1 := fun i ↦ by
        have hi0 := Finset.sum_eq_zero_iff.mp hpre0 i (Finset.mem_univ i)
        have hi1 := hf_ge i.val (by omega)
        omega
      have hc1 := hzero ⟨0, by omega⟩
      have hc2 := hzero ⟨1, by omega⟩
      rw [hwt_idx 0 (by omega)] at hc1
      rw [hwt_idx 1 (by omega)] at hc2
      refine not_pattern_zero_one_one (by omega) (hmod hm0) 0 hS hcard (hprev hm0) ?_ ?_ ?_
      · exact (congrArg (colType S) (Fin.ext (by simp))).trans h0
      · exact (congrArg (colType S) (Fin.ext (by
          dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by omega)]))).trans hc1
      · exact (congrArg (colType S) (Fin.ext (by
          dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by omega)]))).trans hc2
  · right; exact ⟨hm0, hr_ge1⟩

private lemma checkGapDFS_succ_branches {k d m m3ok left rem ones : ℕ}
    (hk : k = 8 ∨ 10 ≤ k) (hd1 : 1 ≤ d) (hm1 : 1 ≤ m) (hk_eq : k = d + m + 2)
    (hm3ok : m3ok = 0 ∨ m3ok = 1) (hle : left + 1 ≤ d)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1)
    (h0 : colType S ⟨0, by omega⟩ = 0)
    (hd0 : colType S ⟨d + 1, by omega⟩ = 0)
    (hnz : ∀ j : Fin d, 1 ≤ colType S ⟨j.val + 1, by omega⟩)
    (hex : (∑ j : Fin d, (colType S ⟨j.val + 1, by omega⟩ - 1)) = 2)
    (hmod : m3ok = 0 → k % 3 = 1)
    (hprev : m3ok = 0 → secureDominationNumber (pathGraph 3 □ cycleGraph (k - 3)) = k - 1)
    {T : List (Fin 8)}
    (hThead : T.headD 0 = colMask S ⟨d + 2, by omega⟩)
    (hTlast : T.getLastD 0 = colMask S ⟨k - 1, by omega⟩)
    (hrem : rem = ∑ i : Fin (left + 1),
      (maskWt (colMask S ⟨(d - (left + 1) + i.val) + 1, by omega⟩) - 1))
    (hones1 : ones ≤ d - (left + 1))
    (hones2 : ∀ t < ones,
      maskWt (colMask S ⟨(d - (left + 1) - 1 - t) + 1, by omega⟩) = 1)
    {x : Fin 8} (hx : x = colMask S ⟨d - (left + 1) + 1, by omega⟩) :
    (¬ rem > 2 * (left + 1)) ∧
    (¬ (m3ok = 0 ∧ rem > left + 1)) ∧
    (¬ (m3ok = 0 ∧ d - (left + 1) = 2 ∧ rem = 2)) ∧
    (¬ (m3ok = 0 ∧ left + 1 = 2 ∧ rem = 0)) ∧
    ((x, maskWt x - 1) ∈
      (if m3ok = 1 ∧ rem = 2 then ([(7, 2)] : List (Fin 8 × ℕ)) else []) ++
      (if (m3ok = 0 ∧ ((rem = 2 ∧ d - (left + 1) ≤ 1) ∨ (rem = 1 ∧ left ≤ 1))) ∨
          (m3ok ≠ 0 ∧ rem ≥ 1) then
        if m3ok = 0 ∧ d - (left + 1) = 0 ∧ maskWt (T.getLastD 0) = 1 then
          [(⟨7 - (T.getLastD 0).val, by omega⟩, 1)]
        else if m3ok = 0 ∧ left = 0 ∧ maskWt (T.headD 0) = 1 then
          [(⟨7 - (T.headD 0).val, by omega⟩, 1)]
        else [(3, 1), (5, 1), (6, 1)]
      else []) ++
      (if (m3ok = 0 ∧ 8 ≤ ones) ∨
          (d - (left + 1) = 0 ∧ maskWt (T.getLastD 0) = 1) ∨
          (m3ok = 0 ∧ d - (left + 1) = 1 ∧ rem = 2) ∨
          (m3ok = 0 ∧ left = 0 ∧ rem ≥ 1) ∨
          (left = 0 ∧ maskWt (T.headD 0) = 1) then []
      else [(1, 0), (2, 0), (4, 0)])) := by
  have hf_sum := gap_maskWt_sum_eq_two (by omega : d + 1 ≤ k) hex
  set pos := d - (left + 1)
  have hpos_lt : pos < d := by omega
  have hwt_idx (t : ℕ) (_ : t < d) := gap_maskWt_eq S (by omega : t + 1 < k)
  have hsplit_all :
      (∑ i : Fin pos, (maskWt (colMask S ⟨i.val + 1, by omega⟩) - 1)) + rem = 2 := by
    have hs := sum_split_add (fun j : Fin d ↦ maskWt (colMask S ⟨j.val + 1, by omega⟩) - 1)
      (p := pos) (q := left + 1) (by omega)
    rw [hf_sum, ← hrem] at hs; exact hs
  have hrem_split := gap_rem_split (by omega : d + 1 ≤ k) hle hx hrem
  obtain ⟨hb1, hb2, hb3, hb4⟩ :=
    checkGapDFS_succ_bounds hk hd1 hm1 hk_eq hle hS hcard h0 hd0 hnz hex hmod hprev hrem
  have hx_ge1 : 1 ≤ maskWt x := by
    rw [hx, hwt_idx pos hpos_lt]; exact hnz ⟨pos, hpos_lt⟩
  have hx_le3 : maskWt x ≤ 3 := maskWt_le_three x
  have h3_rem : maskWt x = 3 → m3ok = 1 ∧ rem = 2 := fun hx3 ↦ by
    have hm0_ne : m3ok ≠ 0 := fun hm0 ↦ by
      have hm3_0 := typeCount_three_eq_zero_of_card_eq_succ (by omega) (hmod hm0) hS hcard
        (hprev hm0)
      have h3 : colType S ⟨pos + 1, by omega⟩ = 3 := by
        rw [← hwt_idx pos hpos_lt, ← hx]; exact hx3
      have := le_typeCount_of_mem h3; omega
    have hex2 : maskWt x - 1 = 2 := by omega
    have hr_le : rem ≤ 2 := hsplit_all ▸ Nat.le_add_left rem _
    have hr_ge : 2 ≤ rem := by rw [hrem_split, hex2]; exact Nat.le_add_right 2 _
    exact ⟨by omega, le_antisymm hr_le hr_ge⟩
  have hno_c1 := checkGapDFS_succ_no_c1 hk hd1 hm1 hk_eq hle hS hcard h0 hd0 hnz hex hmod hprev
    hThead hTlast hrem hones1 hones2 hx
  have hc2_cond := checkGapDFS_succ_c2 hk hd1 hm1 hk_eq hle hS hcard h0 hd0 hnz hex hmod hprev
    hrem hsplit_all hrem_split hb2
  have hc2_last : m3ok = 0 → d - (left + 1) = 0 → maskWt (T.getLastD 0) = 1 → maskWt x = 2 →
      x.val = 7 - (T.getLastD 0).val := by
    intro _ hp0 htl hx2
    have hdom := pairDomZero_adj_empty (by omega) (by omega) hS h0
    have heq_l : colMask S ⟨(0 + k - 1) % k, Nat.mod_lt _ (by omega)⟩ = T.getLastD 0 := by
      rw [hTlast]; congr 1
      exact Fin.ext (by dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by omega)])
    have heq_r : colMask S ⟨(0 + 1) % k, Nat.mod_lt _ (by omega)⟩ = x := by
      rw [hx]; congr 1; exact Fin.ext (by
        dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; have := hp0; omega)
    rw [heq_l, heq_r] at hdom
    exact pairDomZero_t1_t2_eq htl hx2 hdom
  have hc2_head : m3ok = 0 → left = 0 → maskWt (T.headD 0) = 1 → maskWt x = 2 →
      x.val = 7 - (T.headD 0).val := by
    intro _ hl0 hth hx2
    have hdom := pairDomZero_adj_empty (by omega) (by omega) hS hd0
    rw [pairDomZero_symm] at hdom
    have heq_l : colMask S ⟨(d + 1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩ = x := by
      rw [hx]; congr 1; exact Fin.ext (by
        dsimp only; rw [show d + 1 + k - 1 = d + 1 * k by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega)
    have heq_r : colMask S ⟨(d + 1 + 1) % k, Nat.mod_lt _ (by omega)⟩ = T.headD 0 := by
      rw [hThead]; congr 1; exact Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)])
    rw [heq_l, heq_r] at hdom
    exact pairDomZero_t1_t2_eq hth hx2 hdom
  exact ⟨hb1, hb2, hb3, hb4,
    checkGapDFS_cand_mem hx_ge1 hx_le3 h3_rem hno_c1 hc2_cond hc2_last hc2_head⟩

private lemma checkGapDFS_succ_filters {k d m left ones : ℕ}
    (hk : k = 8 ∨ 10 ≤ k) (hm1 : 1 ≤ m) (hk_eq : k = d + m + 2) (hle : left + 1 ≤ d)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1)
    (h0 : colType S ⟨0, by omega⟩ = 0)
    (hd0 : colType S ⟨d + 1, by omega⟩ = 0)
    (hnz : ∀ j : Fin d, 1 ≤ colType S ⟨j.val + 1, by omega⟩)
    {T : List (Fin 8)}
    (hThead : T.headD 0 = colMask S ⟨d + 2, by omega⟩)
    (hTlast : T.getLastD 0 = colMask S ⟨k - 1, by omega⟩)
    {w₃ w₂ w₁ w₀ : Fin 8} {revSeq : List (Fin 8)}
    (hones1 : ones ≤ d - (left + 1))
    (hones2 : ∀ t < ones,
      maskWt (colMask S ⟨(d - (left + 1) - 1 - t) + 1, by omega⟩) = 1)
    (hgetD : ∀ j < d - (left + 1),
      revSeq.getD j 0 = colMask S ⟨(d - (left + 1) - 1 - j) + 1, by omega⟩)
    (hw0 : w₀ = colMask S ⟨(d - (left + 1)) % k, Nat.mod_lt _ (by omega)⟩)
    (hw1 : w₁ = colMask S ⟨(d - (left + 1) + k - 1) % k, Nat.mod_lt _ (by omega)⟩)
    (hw2 : w₂ = colMask S ⟨(d - (left + 1) + k - 2) % k, Nat.mod_lt _ (by omega)⟩)
    (hw3 : 1 ≤ d - (left + 1) →
      w₃ = colMask S ⟨(d - (left + 1) + k - 3) % k, Nat.mod_lt _ (by omega)⟩)
    {x : Fin 8} (hx : x = colMask S ⟨d - (left + 1) + 1, by omega⟩) :
    (¬ (x == w₀) = true) ∧
    (¬ (d - (left + 1) = 0 ∧ (!pairDomZero (T.getLastD 0) x) = true)) ∧
    (¬ (left = 0 ∧ (!pairDomZero x (T.headD 0)) = true)) ∧
    (¬ (maskWt x - 1 = 0 ∧ 5 ≤ ones ∧ (x != revSeq.getD 2 0) = true)) ∧
    (¬ (1 ≤ d - (left + 1) ∧ (!win5Bool w₃ w₂ w₁ w₀ x) = true)) := by
  set pos := d - (left + 1)
  have hpos_lt : pos < d := by omega
  have hk5 : 5 ≤ k := by omega
  have hwt_idx : ∀ (t : ℕ) (ht : t < d),
      maskWt (colMask S ⟨t + 1, by omega⟩) = colType S ⟨t + 1, by omega⟩ := fun t ht ↦
    (maskWt_eq_maskCard _).trans (colType_eq_maskCard_colMask _ _).symm
  have hnot_f1 : ¬ (x == w₀) = true := by
    rw [beq_iff_eq]
    intro heq
    by_cases hp0 : pos = 0
    · have hw0' : w₀ = 0 := by
        rw [hw0, colMask_eq_zero_iff.mpr]
        exact (congrArg (colType S) (Fin.ext (by dsimp only; rw [hp0, Nat.zero_mod]))).trans h0
      have hx0 : maskWt x = 0 := by rw [heq, hw0', maskWt_zero]
      have hx1 : 1 ≤ maskWt x := by rw [hx, hwt_idx pos hpos_lt]; exact hnz ⟨pos, hpos_lt⟩
      omega
    · have hne := colFinset_ne_succ_of_card_eq_succ_p3 hk hS hcard ⟨pos, by omega⟩
      apply hne
      rw [colFinset_eq_finsetOfMask, colFinset_eq_finsetOfMask]
      congr 1
      have hw0' : w₀ = colMask S ⟨pos, by omega⟩ := by
        rw [hw0]; congr 1; exact Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)])
      have hx' : x = colMask S ⟨(pos + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
        rw [hx]; congr 1; exact Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)])
      exact hw0'.symm.trans (heq.symm.trans hx')
  have hnot_f2 : ¬ (pos = 0 ∧ (!pairDomZero (T.getLastD 0) x) = true) := by
    rintro ⟨hp0, hbad⟩
    have hdom := pairDomZero_adj_empty (by omega) (by omega) hS h0
    have heq_l : colMask S ⟨(0 + k - 1) % k, Nat.mod_lt _ (by omega)⟩ = T.getLastD 0 := by
      rw [hTlast]; congr 1
      exact Fin.ext (by dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by omega)])
    have heq_r : colMask S ⟨(0 + 1) % k, Nat.mod_lt _ (by omega)⟩ = x := by
      rw [hx]; congr 1; exact Fin.ext (by
        dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; have := hp0; omega)
    rw [heq_l, heq_r] at hdom
    rw [hdom] at hbad
    exact Bool.noConfusion hbad
  have hnot_f3 : ¬ (left = 0 ∧ (!pairDomZero x (T.headD 0)) = true) := by
    rintro ⟨hl0, hbad⟩
    have hdom := pairDomZero_adj_empty (by omega) (by omega) hS hd0
    have heq_l : colMask S ⟨(d + 1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩ = x := by
      rw [hx]; congr 1; exact Fin.ext (by
        dsimp only; rw [show d + 1 + k - 1 = d + 1 * k by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega)
    have heq_r : colMask S ⟨(d + 1 + 1) % k, Nat.mod_lt _ (by omega)⟩ = T.headD 0 := by
      rw [hThead]; congr 1; exact Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)])
    rw [heq_l, heq_r] at hdom
    rw [hdom] at hbad
    exact Bool.noConfusion hbad
  have hnot_f4 : ¬ (maskWt x - 1 = 0 ∧ 5 ≤ ones ∧ (x != revSeq.getD 2 0) = true) := by
    rintro ⟨hex0, ho5, hbad⟩
    have hpos5 : 5 ≤ pos := by omega
    have hwin := fastWindowInterior_of_isSecure (m := 8) (by omega) (by omega) (pos - 5) hS
    have hmod_lt : ∀ j : ℕ, j ≤ 7 → (pos - 5 + j) % k = pos - 5 + j := fun j hj ↦
      Nat.mod_eq_of_lt (by omega)
    have hlist : (List.ofFn fun i : Fin 8 ↦
        colMask S ⟨(pos - 5 + i.val) % k, Nat.mod_lt _ (by omega)⟩) =
        [colMask S ⟨pos - 5, by omega⟩, colMask S ⟨pos - 4, by omega⟩,
          colMask S ⟨pos - 3, by omega⟩, colMask S ⟨pos - 2, by omega⟩,
          colMask S ⟨pos - 1, by omega⟩, colMask S ⟨pos, by omega⟩,
          x, colMask S ⟨pos + 2, by omega⟩] := by
      simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, add_zero]
      refine congrArg₂ List.cons (congrArg (colMask S) (Fin.ext (hmod_lt 0 (by omega)))) ?_
      refine congrArg₂ List.cons (congrArg (colMask S) (Fin.ext (by
        dsimp only; rw [hmod_lt 1 (by omega)]; omega))) ?_
      refine congrArg₂ List.cons (congrArg (colMask S) (Fin.ext (by
        dsimp only; rw [hmod_lt 2 (by omega)]; omega))) ?_
      refine congrArg₂ List.cons (congrArg (colMask S) (Fin.ext (by
        dsimp only; rw [hmod_lt 3 (by omega)]; omega))) ?_
      refine congrArg₂ List.cons (congrArg (colMask S) (Fin.ext (by
        dsimp only; rw [hmod_lt 4 (by omega)]; omega))) ?_
      refine congrArg₂ List.cons (congrArg (colMask S) (Fin.ext (by
        dsimp only; rw [hmod_lt 5 (by omega)]; omega))) ?_
      refine congrArg₂ List.cons (hx.symm ▸ congrArg (colMask S) (Fin.ext (by
        dsimp only; rw [hmod_lt 6 (by omega)]; omega))) ?_
      exact congrArg (fun u ↦ [u]) (congrArg (colMask S) (Fin.ext (by
        dsimp only; rw [hmod_lt 7 (by omega)]; omega)))
    rw [hlist] at hwin
    have hm_one : ∀ (t idx : ℕ) (ht : t < ones) (hidx : idx < k)
        (heq : idx = (pos - 1 - t) + 1),
        colMask S ⟨idx, hidx⟩ ∈ ([1, 2, 4] : List (Fin 8)) := fun t idx ht hidx heq ↦ by
      refine maskWt_eq_one_mem ?_
      have hwt := hones2 t ht
      exact (congrArg (fun u ↦ maskWt (colMask S u)) (Fin.ext heq)).trans hwt
    have hx_mem : x ∈ ([1, 2, 4] : List (Fin 8)) := by
      have hx1 : 1 ≤ maskWt x := by rw [hx, hwt_idx pos hpos_lt]; exact hnz ⟨pos, hpos_lt⟩
      exact maskWt_eq_one_mem (by omega)
    have hne_succ : ∀ (t : ℕ) (ht : t + 1 < k),
        colMask S ⟨t, by omega⟩ ≠ colMask S ⟨t + 1, ht⟩ := fun t ht heq ↦ by
      refine colFinset_ne_succ_of_card_eq_succ_p3 hk hS hcard ⟨t, by omega⟩ ?_
      rw [colFinset_eq_finsetOfMask, colFinset_eq_finsetOfMask]
      congr 1
      exact heq.trans (congrArg (colMask S) (Fin.ext (by
        dsimp only; exact (Nat.mod_eq_of_lt ht).symm)))
    have hm3_eq := six_window_m3_eq_m6
      (hm_one 4 (pos - 4) (by omega) (by omega) (by omega))
      (hm_one 3 (pos - 3) (by omega) (by omega) (by omega))
      (hm_one 2 (pos - 2) (by omega) (by omega) (by omega))
      (hm_one 1 (pos - 1) (by omega) (by omega) (by omega))
      (hm_one 0 pos (by omega) (by omega) (by omega))
      hx_mem
      (fun h ↦ hne_succ (pos - 4) (by omega) (h.trans (congrArg (colMask S) (Fin.ext (by
        dsimp only; omega)))))
      (fun h ↦ hne_succ (pos - 3) (by omega) (h.trans (congrArg (colMask S) (Fin.ext (by
        dsimp only; omega)))))
      (fun h ↦ hne_succ (pos - 2) (by omega) (h.trans (congrArg (colMask S) (Fin.ext (by
        dsimp only; omega)))))
      (fun h ↦ hne_succ (pos - 1) (by omega) (h.trans (congrArg (colMask S) (Fin.ext (by
        dsimp only; omega)))))
      (fun h ↦ hne_succ pos (by omega) (h.trans hx))
      hwin
    have hrev2 : revSeq.getD 2 0 = colMask S ⟨pos - 2, by omega⟩ :=
      (hgetD 2 (by omega)).trans (congrArg (colMask S) (Fin.ext (by dsimp only; omega)))
    rw [hrev2, hm3_eq, bne_self_eq_false] at hbad
    exact Bool.noConfusion hbad
  have hnot_f5 : ¬ (1 ≤ pos ∧ (!win5Bool w₃ w₂ w₁ w₀ x) = true) := by
    rintro ⟨hp1, hbad⟩
    have hwin5 : win5Bool w₃ w₂ w₁ w₀ x = true := by
      refine win5Bool_of_cycle hk5 (k - 3 + pos) hS ?_ ?_ ?_ ?_ ?_
      · rw [hw3 hp1]; congr 1; exact Fin.ext (by dsimp only; congr 1; omega)
      · rw [hw2]; congr 1; exact Fin.ext (by dsimp only; congr 1; omega)
      · rw [hw1]; congr 1; exact Fin.ext (by dsimp only; congr 1; omega)
      · rw [hw0]; congr 1; exact Fin.ext (by
          dsimp only; rw [show k - 3 + pos + 3 = pos + 1 * k by omega,
            Nat.add_mul_mod_self_right])
      · rw [hx]; congr 1; exact Fin.ext (by
          dsimp only; rw [show k - 3 + pos + 4 = (pos + 1) + 1 * k by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)])
    rw [hwin5] at hbad
    exact Bool.noConfusion hbad
  exact ⟨hnot_f1, hnot_f2, hnot_f3, hnot_f4, hnot_f5⟩

private lemma checkGapDFS_succ_next {k d left rem ones : ℕ}
    (hk_eq_lt : d + 1 < k) (hle : left + 1 ≤ d) {S : Finset (Fin 3 × Fin k)}
    {w₂ w₁ w₀ : Fin 8} {revSeq : List (Fin 8)}
    (hrem : rem = ∑ i : Fin (left + 1),
      (maskWt (colMask S ⟨(d - (left + 1) + i.val) + 1, by omega⟩) - 1))
    (hones1 : ones ≤ d - (left + 1))
    (hones2 : ∀ t < ones,
      maskWt (colMask S ⟨(d - (left + 1) - 1 - t) + 1, by omega⟩) = 1)
    (hrev : revSeq.reverse =
      (List.ofFn fun j : Fin d ↦ colMask S ⟨j.val + 1, by omega⟩).take (d - (left + 1)))
    (hgetD : ∀ j < d - (left + 1),
      revSeq.getD j 0 = colMask S ⟨(d - (left + 1) - 1 - j) + 1, by omega⟩)
    (hw0 : w₀ = colMask S ⟨(d - (left + 1)) % k, Nat.mod_lt _ (by omega)⟩)
    (hw1 : w₁ = colMask S ⟨(d - (left + 1) + k - 1) % k, Nat.mod_lt _ (by omega)⟩)
    (hw2 : w₂ = colMask S ⟨(d - (left + 1) + k - 2) % k, Nat.mod_lt _ (by omega)⟩)
    {x : Fin 8} (hx1 : 1 ≤ maskWt x)
    (hx : x = colMask S ⟨d - (left + 1) + 1, by omega⟩) :
    (rem - (maskWt x - 1) =
      ∑ i : Fin left, (maskWt (colMask S ⟨(d - left + i.val) + 1, by omega⟩) - 1)) ∧
    ((if maskWt x - 1 = 0 then ones + 1 else 0) ≤ d - left) ∧
    (∀ t < (if maskWt x - 1 = 0 then ones + 1 else 0),
      maskWt (colMask S ⟨(d - left - 1 - t) + 1, by omega⟩) = 1) ∧
    ((x :: revSeq).reverse =
      (List.ofFn fun j : Fin d ↦ colMask S ⟨j.val + 1, by omega⟩).take (d - left)) ∧
    (∀ j < d - left, (x :: revSeq).getD j 0 = colMask S ⟨(d - left - 1 - j) + 1, by omega⟩) ∧
    (x = colMask S ⟨(d - left) % k, Nat.mod_lt _ (by omega)⟩) ∧
    (w₀ = colMask S ⟨(d - left + k - 1) % k, Nat.mod_lt _ (by omega)⟩) ∧
    (w₁ = colMask S ⟨(d - left + k - 2) % k, Nat.mod_lt _ (by omega)⟩) ∧
    (1 ≤ d - left → w₂ = colMask S ⟨(d - left + k - 3) % k, Nat.mod_lt _ (by omega)⟩) := by
  set pos := d - (left + 1)
  have hpos_lt : pos < d := by omega
  have hd_succ : d - left = pos + 1 := by omega
  have hrem_split : rem = (maskWt x - 1) +
      ∑ i : Fin left, (maskWt (colMask S ⟨((pos + 1) + i.val) + 1, by omega⟩) - 1) := by
    have h := hrem
    rw [Fin.sum_univ_succ] at h
    refine h.trans (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ ↦ ?_))
    · simp only [Fin.val_zero, add_zero]; rw [hx]
    · congr 3; exact Fin.ext (by simp only [Fin.val_succ]; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (congrArg (· - (maskWt x - 1)) hrem_split).trans ?_
    rw [Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 3; exact Fin.ext (by dsimp only; omega)
  · split_ifs <;> omega
  · intro t ht
    split_ifs at ht with hex0
    · have hex_eq1 : maskWt x = 1 := by omega
      cases t with
      | zero =>
        exact (congrArg (fun idx ↦ maskWt (colMask S idx))
          (Fin.ext (by dsimp only; omega))).trans (hx ▸ hex_eq1)
      | succ t' =>
        exact (congrArg (fun idx ↦ maskWt (colMask S idx))
          (Fin.ext (by dsimp only; omega))).trans (hones2 t' (by omega))
    · omega
  · rw [hd_succ, List.reverse_cons, hrev, hx]
    exact list_ofFn_take_succ (fun j : Fin d ↦ colMask S ⟨j.val + 1, by omega⟩) hpos_lt
  · intro j hj
    rw [hd_succ] at hj
    cases j with
    | zero =>
      simp only [List.getD_cons_zero]
      exact hx.trans (congrArg (colMask S) (Fin.ext (by dsimp only; omega)))
    | succ j' =>
      simp only [List.getD_cons_succ]
      rw [hgetD j' (by omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)
  · rw [hx]; congr 1; exact Fin.ext (by
      dsimp only; rw [hd_succ, Nat.mod_eq_of_lt (by omega)])
  · rw [hw0]; congr 1; exact Fin.ext (by
      dsimp only
      rw [hd_succ, show pos + 1 + k - 1 = pos + 1 * k by omega, Nat.add_mul_mod_self_right])
  · rw [hw1]; congr 1; exact Fin.ext (by
      dsimp only; have := hk_eq_lt; rw [hd_succ]; congr 1; omega)
  · intro _; rw [hw2]; congr 1; exact Fin.ext (by
      dsimp only; have := hpos_lt; have := hk_eq_lt; rw [hd_succ]; congr 1; omega)

private lemma checkGapDFS_step_extract {T : List (Fin 8)} {d m3ok left rem ones : ℕ}
    {w₃ w₂ w₁ w₀ x : Fin 8} {revSeq : List (Fin 8)}
    (hb1 : ¬ rem > 2 * (left + 1))
    (hb2 : ¬ (m3ok = 0 ∧ rem > left + 1))
    (hb3 : ¬ (m3ok = 0 ∧ d - (left + 1) = 2 ∧ rem = 2))
    (hb4 : ¬ (m3ok = 0 ∧ left + 1 = 2 ∧ rem = 0))
    (hmem : (x, maskWt x - 1) ∈
      (if m3ok = 1 ∧ rem = 2 then ([(7, 2)] : List (Fin 8 × ℕ)) else []) ++
      (if (m3ok = 0 ∧ ((rem = 2 ∧ d - (left + 1) ≤ 1) ∨ (rem = 1 ∧ left ≤ 1))) ∨
          (m3ok ≠ 0 ∧ rem ≥ 1) then
        if m3ok = 0 ∧ d - (left + 1) = 0 ∧ maskWt (T.getLastD 0) = 1 then
          [(⟨7 - (T.getLastD 0).val, by omega⟩, 1)]
        else if m3ok = 0 ∧ left = 0 ∧ maskWt (T.headD 0) = 1 then
          [(⟨7 - (T.headD 0).val, by omega⟩, 1)]
        else [(3, 1), (5, 1), (6, 1)]
      else []) ++
      (if (m3ok = 0 ∧ 8 ≤ ones) ∨
          (d - (left + 1) = 0 ∧ maskWt (T.getLastD 0) = 1) ∨
          (m3ok = 0 ∧ d - (left + 1) = 1 ∧ rem = 2) ∨
          (m3ok = 0 ∧ left = 0 ∧ rem ≥ 1) ∨
          (left = 0 ∧ maskWt (T.headD 0) = 1) then []
      else [(1, 0), (2, 0), (4, 0)]))
    (hf1 : ¬ (x == w₀) = true)
    (hf2 : ¬ (d - (left + 1) = 0 ∧ (!pairDomZero (T.getLastD 0) x) = true))
    (hf3 : ¬ (left = 0 ∧ (!pairDomZero x (T.headD 0)) = true))
    (hf4 : ¬ (m3ok = 0 ∧ maskWt x - 1 = 0 ∧ 5 ≤ ones ∧ (x != revSeq.getD 2 0) = true))
    (hf5 : ¬ (1 ≤ d - (left + 1) ∧ (!win5Bool w₃ w₂ w₁ w₀ x) = true))
    (hchk : checkGapDFS T d m3ok (left + 1) rem ones w₃ w₂ w₁ w₀ revSeq = true) :
    checkGapDFS T d m3ok left (rem - (maskWt x - 1))
      (if maskWt x - 1 = 0 then ones + 1 else 0) w₂ w₁ w₀ x (x :: revSeq) = true := by
  rw [checkGapDFS_succ] at hchk
  dsimp only at hchk
  rw [ite_eq_right hb1, ite_eq_right hb2, ite_eq_right hb3, ite_eq_right hb4] at hchk
  have hstep := List.all_eq_true.mp hchk (x, maskWt x - 1) hmem
  dsimp only at hstep
  rwa [ite_eq_right hf1, ite_eq_right hf2, ite_eq_right hf3, ite_eq_right hf4,
    ite_eq_right hf5] at hstep

private lemma checkGapDFS_aux {k d m m3ok : ℕ} (hk : k = 8 ∨ 10 ≤ k) (hd1 : 1 ≤ d)
    (hm1 : 1 ≤ m) (hk_eq : k = d + m + 2) (hm3ok : m3ok = 0 ∨ m3ok = 1)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1)
    (h0 : colType S ⟨0, by omega⟩ = 0)
    (hd0 : colType S ⟨d + 1, by omega⟩ = 0)
    (hnz : ∀ j : Fin d, 1 ≤ colType S ⟨j.val + 1, by omega⟩)
    (hex : (∑ j : Fin d, (colType S ⟨j.val + 1, by omega⟩ - 1)) = 2)
    (hmod : m3ok = 0 → k % 3 = 1)
    (hprev : m3ok = 0 → secureDominationNumber (pathGraph 3 □ cycleGraph (k - 3)) = k - 1)
    {T : List (Fin 8)}
    (hThead : T.headD 0 = colMask S ⟨d + 2, by omega⟩)
    (hTlast : T.getLastD 0 = colMask S ⟨k - 1, by omega⟩)
    (hT_eq : T = List.ofFn fun i : Fin m ↦ colMask S ⟨d + 2 + i.val, by omega⟩) :
    ∀ (left rem ones : ℕ) (w₃ w₂ w₁ w₀ : Fin 8) (revSeq : List (Fin 8)) (hle : left ≤ d),
      rem = (∑ i : Fin left, (maskWt (colMask S ⟨(d - left + i.val) + 1, by omega⟩) - 1)) →
      ones ≤ d - left →
      (∀ t < ones, maskWt (colMask S ⟨(d - left - 1 - t) + 1, by omega⟩) = 1) →
      revSeq.reverse =
        (List.ofFn fun j : Fin d ↦ colMask S ⟨j.val + 1, by omega⟩).take (d - left) →
      (∀ j < d - left, revSeq.getD j 0 = colMask S ⟨(d - left - 1 - j) + 1, by omega⟩) →
      w₀ = colMask S ⟨(d - left) % k, Nat.mod_lt _ (by omega)⟩ →
      w₁ = colMask S ⟨((d - left) + k - 1) % k, Nat.mod_lt _ (by omega)⟩ →
      w₂ = colMask S ⟨((d - left) + k - 2) % k, Nat.mod_lt _ (by omega)⟩ →
      (1 ≤ d - left → w₃ = colMask S ⟨((d - left) + k - 3) % k, Nat.mod_lt _ (by omega)⟩) →
      checkGapDFS T d m3ok left rem ones w₃ w₂ w₁ w₀ revSeq = true →
      False := by
  intro left
  induction left with
  | zero =>
    intro rem ones w₃ w₂ w₁ w₀ revSeq _ hrem _ _ hrev _ hw0 hw1 hw2 _ hchk
    have hr0 : rem = 0 := by simpa using hrem
    subst hr0
    rw [Nat.sub_zero] at hrev hw0 hw1 hw2
    rw [hT_eq] at hchk
    exact checkGapDFS_zero_step hk hd1 hm1 hk_eq hS h0 hd0 hrev hw0 hw1 hw2 hchk
  | succ left ih =>
    intro rem ones w₃ w₂ w₁ w₀ revSeq hle hrem hones1 hones2 hrev hgetD
      hw0 hw1 hw2 hw3 hchk
    obtain ⟨x, hx⟩ : ∃ x : Fin 8, x = colMask S ⟨d - (left + 1) + 1, by omega⟩ := ⟨_, rfl⟩
    have hx_ge1 : 1 ≤ maskWt x := by
      rw [hx, maskWt_eq_maskCard, ← colType_eq_maskCard_colMask]
      exact hnz ⟨d - (left + 1), by omega⟩
    obtain ⟨hb1, hb2, hb3, hb4, hmem⟩ := checkGapDFS_succ_branches hk hd1 hm1 hk_eq hm3ok hle
      hS hcard h0 hd0 hnz hex hmod hprev hThead hTlast hrem hones1 hones2 hx
    obtain ⟨hf1, hf2, hf3, hf4', hf5⟩ := checkGapDFS_succ_filters hk hm1 hk_eq hle hS hcard h0 hd0
      hnz hThead hTlast hones1 hones2 hgetD hw0 hw1 hw2 hw3 hx
    have hf4 : ¬ (m3ok = 0 ∧ maskWt x - 1 = 0 ∧
        5 ≤ ones ∧ (x != revSeq.getD 2 0) = true) :=
      fun h ↦ hf4' ⟨h.2.1, h.2.2⟩
    obtain ⟨hrem', ho1, ho2, hrev', hgetD', hw0', hw1', hw2', hw3'⟩ :=
      checkGapDFS_succ_next (by omega) hle hrem hones1 hones2 hrev hgetD hw0 hw1 hw2 hx_ge1 hx
    have hstep := checkGapDFS_step_extract hb1 hb2 hb3 hb4 hmem hf1 hf2 hf3 hf4 hf5 hchk
    exact ih (rem - (maskWt x - 1)) (if maskWt x - 1 = 0 then ones + 1 else 0)
      w₂ w₁ w₀ x (x :: revSeq) (by omega) hrem' ho1 ho2 hrev' hgetD' hw0' hw1' hw2' hw3' hstep

/-- Soundness of `runCheckGap`: if `S` is a size-`(k + 1)` secure dominating set of
$P_3 \mathbin{\square} C_k$ (`k = 8` or `10 ≤ k`) with empty columns at `0` and `d + 1`, positive
column cardinalities on `1..d` of total excess `2`, remainder `T` (`1 ≤ m`, `k = d + m + 2`), and
`runCheckGap T d m3ok = true` (where `m3ok = 1`, or `m3ok = 0` with `k % 3 = 1` and
$\gamma_s(P_3 \mathbin{\square} C_{k - 3}) = k - 1$), then a contradiction follows. -/
theorem checkGapDFS_spec {k d m m3ok : ℕ} (hk : k = 8 ∨ 10 ≤ k) (hd1 : 1 ≤ d) (hm1 : 1 ≤ m)
    (hk_eq : k = d + m + 2) (hm3ok : m3ok = 0 ∨ m3ok = 1)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1)
    (h0 : colType S ⟨0, by omega⟩ = 0)
    (hd0 : colType S ⟨d + 1, by omega⟩ = 0)
    (hnz : ∀ j : Fin d, 1 ≤ colType S ⟨j.val + 1, by omega⟩)
    (hex : (∑ j : Fin d, (colType S ⟨j.val + 1, by omega⟩ - 1)) = 2)
    (hmod : m3ok = 0 → k % 3 = 1)
    (hprev : m3ok = 0 → secureDominationNumber (pathGraph 3 □ cycleGraph (k - 3)) = k - 1)
    (hrun : runCheckGap (List.ofFn fun i : Fin m ↦ colMask S ⟨d + 2 + i.val, by omega⟩) d m3ok =
      true) : False := by
  let T : List (Fin 8) := List.ofFn fun i : Fin m ↦ colMask S ⟨d + 2 + i.val, by omega⟩
  let tLast2 := if 2 ≤ T.length then T.drop (T.length - 2) else [0] ++ T
  have hlenT : T.length = m := by simp [T]
  have hwt : ∀ j : Fin d, maskWt (colMask S ⟨j.val + 1, by omega⟩) =
      colType S ⟨j.val + 1, by omega⟩ := fun j ↦
    (maskWt_eq_maskCard _).trans (colType_eq_maskCard_colMask _ _).symm
  have hThead : T.headD 0 = colMask S ⟨d + 2, by omega⟩ := by
    rw [List.headD_eq_head?, List.head?_eq_getElem?]
    simp [T, show 0 < m by omega]
  have hTlast : T.getLastD 0 = colMask S ⟨k - 1, by omega⟩ := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
    simp only [T, List.length_ofFn, List.getElem?_ofFn,
      dite_eq_left_of_eq_true (eq_true (by omega : m - 1 < m)), Option.getD_some]
    congr 1; exact Fin.ext (by dsimp only; omega)
  have hw1 : tLast2.getLastD 0 = colMask S ⟨(d - d + k - 1) % k, Nat.mod_lt _ (by omega)⟩ := by
    dsimp only [tLast2]
    have hidx : (d - d + k - 1) % k = k - 1 := by
      rw [Nat.sub_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    have heq_mask : colMask S ⟨(d - d + k - 1) % k, Nat.mod_lt _ (by omega)⟩ =
        colMask S ⟨k - 1, by omega⟩ := congrArg (colMask S) (Fin.ext hidx)
    rw [heq_mask]
    by_cases h2 : 2 ≤ T.length
    · rw [ite_eq_left h2, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
      rw [hlenT] at h2
      rw [hlenT]
      simp only [List.length_drop, hlenT, show m - (m - 2) = 2 by omega, Nat.add_one_sub_one,
        List.getElem?_drop, T, List.getElem?_ofFn,
        dite_eq_left_of_eq_true (eq_true (by omega : m - 2 + 1 < m)), Option.getD_some]
      congr 1; exact Fin.ext (by dsimp only; omega)
    · rw [ite_eq_right h2]
      rw [hlenT] at h2
      have hm_eq1 : m = 1 := by omega
      have hT_eq : T = [colMask S ⟨d + 2, by omega⟩] := by
        dsimp only [T]
        have hfn : (fun i : Fin m ↦ colMask S ⟨d + 2 + i.val, by omega⟩) =
            fun _ : Fin m ↦ colMask S ⟨d + 2, by omega⟩ := funext fun i ↦ by
          congr 1; exact Fin.ext (by have := i.isLt; dsimp only; omega)
        rw [hfn]
        subst hm_eq1
        simp [List.ofFn_succ]
      rw [hT_eq]
      simp only [List.singleton_append, List.getLastD_cons, List.getLastD_nil]
      congr 1; exact Fin.ext (by dsimp only; omega)
  have hw2 : tLast2.headD 0 = colMask S ⟨(d - d + k - 2) % k, Nat.mod_lt _ (by omega)⟩ := by
    dsimp only [tLast2]
    have hidx : (d - d + k - 2) % k = k - 2 := by
      rw [Nat.sub_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    have heq_mask : colMask S ⟨(d - d + k - 2) % k, Nat.mod_lt _ (by omega)⟩ =
        colMask S ⟨k - 2, by omega⟩ := congrArg (colMask S) (Fin.ext hidx)
    rw [heq_mask]
    by_cases h2 : 2 ≤ T.length
    · rw [ite_eq_left h2, List.headD_eq_head?, List.head?_eq_getElem?,
        hlenT, List.getElem?_drop]
      rw [hlenT] at h2
      simp only [T, List.getElem?_ofFn,
        dite_eq_left_of_eq_true (eq_true (by omega : m - 2 + 0 < m)), Option.getD_some]
      congr 1; exact Fin.ext (by dsimp only; omega)
    · rw [ite_eq_right h2]
      rw [hlenT] at h2
      have hm_eq1 : m = 1 := by omega
      have hk_fin : (⟨k - 2, by omega⟩ : Fin k) = ⟨d + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [List.singleton_append, List.headD_cons, hk_fin, colMask_eq_zero_iff.mpr hd0]
  refine checkGapDFS_aux hk hd1 hm1 hk_eq hm3ok hS hcard h0 hd0 hnz hex hmod hprev
    hThead hTlast rfl d 2 0 0 (tLast2.headD 0) (tLast2.getLastD 0) 0 [] le_rfl ?_ (by omega)
    (fun _ ht ↦ by omega) (by simp) (fun _ hj ↦ by omega) ?_ hw1 hw2 (fun h ↦ by omega) hrun
  · rw [← hex]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hwt]
    congr 2; ext; simp
  · rw [colMask_eq_zero_iff.mpr]
    convert h0 using 2; exact Fin.ext (by dsimp only; simp)

end GapSoundness

end Papers.arxiv_2103_01406
