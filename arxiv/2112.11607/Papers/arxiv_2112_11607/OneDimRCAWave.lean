module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2112_11607.OneDimRCABase

/-!
# Section 5.3: Firing Squad Synchronization (Lemma 15 & Observation 16)

This module proves **Lemma 15 (`lem:firing-squad`)** and **Observation 16 (`obs:noq`)**
of David Eppstein, *The Complexity of Iterated Reversible Computation* (`arXiv:2112.11607`),
using the reversible partitioning firing-squad automaton defined in `OneDimRCABase`.
-/

public section

namespace Papers.arxiv_2112_11607

open Turing.MultiTapeTM

private theorem ite_true_eq {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

private theorem ite_false_eq {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := by simp [h]

private def ekLeftC (lk : EndKind) (t : ℕ) : CellNQ :=
  if t = 0 then match lk with | .singleL u => .GR1 u | .doubleB u => .GB1 u
  else if t = 1 then match lk with | .singleL u => .GR2 u | .doubleB u => .GB2 u
  else match lk with | .singleL u => .WR u | .doubleB u => .WB u

private def ekRightC (rk : EndKind) : CellNQ :=
  match rk with | .singleL u => .WL u | .doubleB u => .WB u

private def ekLeftL (lk : EndKind) (s0 : Sig5) (extL : ℕ → Sig5) (t : ℕ) : Sig5 :=
  match lk with
  | .singleL _ => if t = 0 then s0 else extL (t - 1)
  | .doubleB _ => if t = 0 then .fast else if t = 2 then .slow else .dot

private def ekRightR (rk : EndKind) (d : ℕ) (s0 : Sig5) (extR : ℕ → Sig5) (t : ℕ) : Sig5 :=
  match rk with
  | .singleL _ => if t = 0 then s0 else extR (t - 1)
  | .doubleB _ => if t = d then .fast else .dot

private def p1Tcut (d q : ℕ) : ℕ := if d % 2 = 0 then 3 * q else 3 * q + 2

private def p1InL (a : ℤ) (d q t : ℕ) (i : ℤ) : Sig5 :=
  if d % 2 = 0 ∧ t = 3 * q ∧ i = a + q then .fast
  else if d % 2 = 1 ∧ t = 3 * q + 2 ∧ i = a + q then .dot
  else if d % 2 = 1 ∧ t = 3 * q + 3 ∧ i = a + q then .fast
  else if d % 2 = 1 ∧ t = 3 * q + 3 ∧ i = a + q + 1 then .dot
  else if d ≤ t ∧ t < p1Tcut d q ∧ i = a + 2 * d - (t : ℤ) then .fast
  else .dot

private def p1InC (a : ℤ) (d q t : ℕ) (i : ℤ) : CellNQ :=
  if d % 2 = 0 ∧ t = 3 * q ∧ i = a + q then .GB1 .r
  else if d % 2 = 1 ∧ t = 3 * q + 2 ∧ i = a + q then .OSR
  else if d % 2 = 1 ∧ t = 3 * q + 3 ∧ i = a + q then .GL1 .o
  else if d % 2 = 1 ∧ t = 3 * q + 3 ∧ i = a + q + 1 then .GR1 .p
  else
    let dist := (i - a).toNat
    if t = 3 * dist ∧ 1 ≤ dist ∧ 3 * dist < p1Tcut d q then .SR1
    else if t = 3 * dist + 1 ∧ 1 ≤ dist ∧ 3 * dist + 1 < p1Tcut d q then .SR2
    else .S

private def p1InR (a : ℤ) (d q t : ℕ) (i : ℤ) : Sig5 :=
  if d % 2 = 0 ∧ t = 3 * q ∧ i = a + q then .fast
  else if d % 2 = 1 ∧ t = 3 * q + 2 ∧ i = a + q then .par
  else if d % 2 = 1 ∧ t = 3 * q + 3 ∧ i = a + q then .dot
  else if d % 2 = 1 ∧ t = 3 * q + 3 ∧ i = a + q + 1 then .fast
  else
    let dist := (i - a).toNat
    if t < d ∧ i = a + (t : ℤ) then .fast
    else if t = 3 * dist + 2 ∧ 1 ≤ dist ∧ 3 * dist + 2 < p1Tcut d q then .slow
    else .dot

private def p1ExpL (a : ℤ) (d q : ℕ) (lk : EndKind) (s0L : Sig5) (extL : ℕ → Sig5)
    (t : ℕ) (i : ℤ) : Sig5 :=
  if i = a then ekLeftL lk s0L extL t
  else if i = a + d then if t = d then .fast else .dot
  else p1InL a d q t i

private def p1ExpC (a : ℤ) (d q : ℕ) (lk rk : EndKind) (t : ℕ) (i : ℤ) : CellNQ :=
  if i = a then ekLeftC lk t
  else if i = a + d then ekRightC rk
  else p1InC a d q t i

private def p1ExpR (a : ℤ) (d q : ℕ) (rk : EndKind) (s0R : Sig5) (extR : ℕ → Sig5)
    (t : ℕ) (i : ℤ) : Sig5 :=
  if i = a then if t = 0 then .fast else if t = 2 then .slow else .dot
  else if i = a + d then ekRightR rk d s0R extR t
  else p1InR a d q t i

private theorem p1Tcut_cases {d q : ℕ} :
    (d % 2 = 0 ∧ p1Tcut d q = 3 * q) ∨ (d % 2 = 1 ∧ p1Tcut d q = 3 * q + 2) := by
  by_cases h : d % 2 = 0
  · left; exact ⟨h, by simp [p1Tcut, h]⟩
  · right; exact ⟨by omega, by simp [p1Tcut, h]⟩

private theorem p1InL_dot {a : ℤ} {d q t : ℕ} {i : ℤ}
    (n1 : ¬(d % 2 = 0 ∧ t = 3 * q ∧ i = a + q))
    (n3 : ¬(d % 2 = 1 ∧ t = 3 * q + 3 ∧ i = a + q))
    (n5 : ¬(d ≤ t ∧ t < p1Tcut d q ∧ i = a + 2 * d - (t : ℤ))) :
    Sig5.dot = p1InL a d q t i := by
  unfold p1InL; rw [ite_false_eq n1]
  by_cases c2 : d % 2 = 1 ∧ t = 3 * q + 2 ∧ i = a + q
  · rw [ite_true_eq c2]
  · rw [ite_false_eq c2, ite_false_eq n3]
    by_cases c4 : d % 2 = 1 ∧ t = 3 * q + 3 ∧ i = a + q + 1
    · rw [ite_true_eq c4]
    · rw [ite_false_eq c4, ite_false_eq n5]

private theorem p1InL_fast {a : ℤ} {d q t : ℕ} {i : ℤ}
    (h : (d % 2 = 0 ∧ t = 3 * q ∧ i = a + q) ∨
         (d % 2 = 1 ∧ t = 3 * q + 3 ∧ i = a + q) ∨
         (d ≤ t ∧ t < p1Tcut d q ∧ i = a + 2 * d - (t : ℤ))) :
    Sig5.fast = p1InL a d q t i := by
  have hTc := p1Tcut_cases (d := d) (q := q)
  unfold p1InL
  rcases h with c1 | c3 | c5
  · rw [ite_true_eq c1]
  · rw [ite_false_eq, ite_false_eq, ite_true_eq c3] <;> (intro h'; omega)
  · rw [ite_false_eq, ite_false_eq, ite_false_eq, ite_false_eq, ite_true_eq c5] <;>
      (intro h'; omega)

private theorem p1InC_S {a : ℤ} {d q t : ℕ} {i : ℤ}
    (n1 : ¬(d % 2 = 0 ∧ t = 3 * q ∧ i = a + q))
    (n2 : ¬(d % 2 = 1 ∧ t = 3 * q + 2 ∧ i = a + q))
    (n3 : ¬(d % 2 = 1 ∧ t = 3 * q + 3 ∧ i = a + q))
    (n4 : ¬(d % 2 = 1 ∧ t = 3 * q + 3 ∧ i = a + q + 1))
    (n5 : ¬(t = 3 * (i - a).toNat ∧ 1 ≤ (i - a).toNat ∧ 3 * (i - a).toNat < p1Tcut d q))
    (n6 : ¬(t = 3 * (i - a).toNat + 1 ∧ 1 ≤ (i - a).toNat ∧ 3 * (i - a).toNat + 1 < p1Tcut d q)) :
    CellNQ.S = p1InC a d q t i := by
  unfold p1InC; dsimp only
  rw [ite_false_eq n1, ite_false_eq n2, ite_false_eq n3, ite_false_eq n4,
    ite_false_eq n5, ite_false_eq n6]

private theorem p1InC_pos {a : ℤ} {d q t : ℕ} {i : ℤ} {c' : CellNQ}
    (h : ((d % 2 = 0 ∧ t = 3 * q ∧ i = a + q) ∧ c' = .GB1 .r) ∨
         ((d % 2 = 1 ∧ t = 3 * q + 2 ∧ i = a + q) ∧ c' = .OSR) ∨
         ((d % 2 = 1 ∧ t = 3 * q + 3 ∧ i = a + q) ∧ c' = .GL1 .o) ∨
         ((d % 2 = 1 ∧ t = 3 * q + 3 ∧ i = a + q + 1) ∧ c' = .GR1 .p) ∨
         ((t = 3 * (i - a).toNat ∧ 1 ≤ (i - a).toNat ∧
            3 * (i - a).toNat < p1Tcut d q) ∧ c' = .SR1) ∨
         ((t = 3 * (i - a).toNat + 1 ∧ 1 ≤ (i - a).toNat ∧
            3 * (i - a).toNat + 1 < p1Tcut d q) ∧ c' = .SR2)) :
    c' = p1InC a d q t i := by
  have hTc := p1Tcut_cases (d := d) (q := q)
  unfold p1InC; dsimp only
  rcases h with ⟨c1, rfl⟩ | ⟨c2, rfl⟩ | ⟨c3, rfl⟩ | ⟨c4, rfl⟩ | ⟨c5, rfl⟩ | ⟨c6, rfl⟩
  · rw [ite_true_eq c1]
  · rw [ite_false_eq, ite_true_eq c2]; intro h'; omega
  · rw [ite_false_eq, ite_false_eq, ite_true_eq c3] <;> (intro h'; omega)
  · rw [ite_false_eq, ite_false_eq, ite_false_eq, ite_true_eq c4] <;> (intro h'; omega)
  · rw [ite_false_eq, ite_false_eq, ite_false_eq, ite_false_eq, ite_true_eq c5] <;>
      (intro h'; omega)
  · rw [ite_false_eq, ite_false_eq, ite_false_eq, ite_false_eq, ite_false_eq, ite_true_eq c6] <;>
      (intro h'; omega)

private theorem p1InR_dot {a : ℤ} {d q t : ℕ} {i : ℤ}
    (n1 : ¬(d % 2 = 0 ∧ t = 3 * q ∧ i = a + q))
    (n2 : ¬(d % 2 = 1 ∧ t = 3 * q + 2 ∧ i = a + q))
    (n4 : ¬(d % 2 = 1 ∧ t = 3 * q + 3 ∧ i = a + q + 1))
    (n5 : ¬(t < d ∧ i = a + (t : ℤ)))
    (n6 : ¬(t = 3 * (i - a).toNat + 2 ∧ 1 ≤ (i - a).toNat ∧ 3 * (i - a).toNat + 2 < p1Tcut d q)) :
    Sig5.dot = p1InR a d q t i := by
  unfold p1InR; dsimp only
  rw [ite_false_eq n1, ite_false_eq n2]
  by_cases c3 : d % 2 = 1 ∧ t = 3 * q + 3 ∧ i = a + q
  · rw [ite_true_eq c3]
  · rw [ite_false_eq c3, ite_false_eq n4, ite_false_eq n5, ite_false_eq n6]

private theorem p1InR_pos {a : ℤ} {d q t : ℕ} {i : ℤ} (hq : q = d / 2)
    (hi : a < i) {r' : Sig5}
    (h : ((d % 2 = 0 ∧ t = 3 * q ∧ i = a + q) ∧ r' = .fast) ∨
         ((d % 2 = 1 ∧ t = 3 * q + 2 ∧ i = a + q) ∧ r' = .par) ∨
         ((d % 2 = 1 ∧ t = 3 * q + 3 ∧ i = a + q + 1) ∧ r' = .fast) ∨
         ((t < d ∧ i = a + (t : ℤ)) ∧ r' = .fast) ∨
         ((t = 3 * (i - a).toNat + 2 ∧ 1 ≤ (i - a).toNat ∧
            3 * (i - a).toNat + 2 < p1Tcut d q) ∧ r' = .slow)) :
    r' = p1InR a d q t i := by
  have hTc := p1Tcut_cases (d := d) (q := q)
  have hdist_eq : ((i - a).toNat : ℤ) = i - a := Int.toNat_of_nonneg (by omega)
  unfold p1InR; dsimp only
  rcases h with ⟨c1, rfl⟩ | ⟨c2, rfl⟩ | ⟨c4, rfl⟩ | ⟨c5, rfl⟩ | ⟨c6, rfl⟩
  · rw [ite_true_eq c1]
  · rw [ite_false_eq, ite_true_eq c2]; intro h'; omega
  · rw [ite_false_eq, ite_false_eq, ite_false_eq, ite_true_eq c4] <;> (intro h'; omega)
  · rw [ite_false_eq, ite_false_eq, ite_false_eq, ite_false_eq, ite_true_eq c5] <;>
      (intro h'; omega)
  · rw [ite_false_eq, ite_false_eq, ite_false_eq, ite_false_eq, ite_false_eq, ite_true_eq c6] <;>
      (intro h'; omega)

private theorem p1_inL_eq {a : ℤ} {d q t : ℕ} {i : ℤ} (hd : 2 ≤ d) (hq : q = d / 2)
    (ht : (d % 2 = 0 ∧ t < 3 * q) ∨ (d % 2 = 1 ∧ t < 3 * q + 3)) (hi1 : a < i) (hi2 : i < a + d)
    {rk : EndKind} {s0R : Sig5} {extR : ℕ → Sig5} :
    p1ExpR a d q rk s0R extR t (i - 1) =
      if t = (i - a).toNat - 1 then .fast
      else if t = 3 * (i - a).toNat - 1 ∧ 3 * (i - a).toNat - 1 < p1Tcut d q then .slow
      else if d % 2 = 1 ∧ t = 3 * q + 2 ∧ i = a + q + 1 then .par
      else .dot := by
  have hTc := p1Tcut_cases (d := d) (q := q)
  have hdist_eq : ((i - a).toNat : ℤ) = i - a := Int.toNat_of_nonneg (by omega)
  unfold p1ExpR
  by_cases hi1a : i - 1 = a
  · rw [ite_true_eq hi1a]
    have hdist1 : (i - a).toNat = 1 := by omega
    rw [hdist1]
    by_cases h0 : t = 0
    · rw [ite_true_eq h0, ite_true_eq h0]
    · rw [ite_false_eq h0, ite_false_eq h0]
      by_cases h2 : t = 2
      · rw [ite_true_eq h2, ite_true_eq (by omega)]
      · rw [ite_false_eq h2, ite_false_eq (by omega)]
        rw [ite_false_eq]; intro h'; omega
  · have hi1b : i - 1 ≠ a + d := by omega
    rw [ite_false_eq hi1a, ite_false_eq hi1b]
    have hdist' : (i - 1 - a).toNat = (i - a).toNat - 1 := by omega
    by_cases h1 : t = (i - a).toNat - 1
    · rw [ite_true_eq h1]
      exact (p1InR_pos hq (by omega) (Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨⟨by omega, by omega⟩, rfl⟩)).symm
    · rw [ite_false_eq h1]
      by_cases h2 : t = 3 * (i - a).toNat - 1 ∧ 3 * (i - a).toNat - 1 < p1Tcut d q
      · rw [ite_true_eq h2]
        exact (p1InR_pos hq (by omega) (Or.inr <| Or.inr <| Or.inr <| Or.inr
          ⟨⟨by omega, by omega, by omega⟩, rfl⟩)).symm
      · rw [ite_false_eq h2]
        by_cases h3 : d % 2 = 1 ∧ t = 3 * q + 2 ∧ i = a + q + 1
        · rw [ite_true_eq h3]
          exact (p1InR_pos hq (by omega) (Or.inr <| Or.inl
            ⟨⟨h3.1, h3.2.1, by omega⟩, rfl⟩)).symm
        · rw [ite_false_eq h3]
          refine (p1InR_dot (fun h' => by omega) (fun h' => h3 ⟨h'.1, h'.2.1, by omega⟩)
            (fun h' => by omega) (fun h' => h1 (by omega))
            (fun h' => h2 ⟨by omega, by omega⟩)).symm

private theorem p1_inR_eq {a : ℤ} {d q t : ℕ} {i : ℤ} (hd : 2 ≤ d) (hq : q = d / 2)
    (ht : (d % 2 = 0 ∧ t < 3 * q) ∨ (d % 2 = 1 ∧ t < 3 * q + 3)) (hi1 : a < i) (hi2 : i < a + d)
    {lk : EndKind} {s0L : Sig5} {extL : ℕ → Sig5} :
    p1ExpL a d q lk s0L extL t (i + 1) =
      if t = 2 * d - (i - a).toNat - 1 ∧ t < p1Tcut d q then .fast else .dot := by
  have hTc := p1Tcut_cases (d := d) (q := q)
  have hdist_eq : ((i - a).toNat : ℤ) = i - a := Int.toNat_of_nonneg (by omega)
  unfold p1ExpL
  have hi1a : i + 1 ≠ a := by omega
  rw [ite_false_eq hi1a]
  by_cases hi1b : i + 1 = a + d
  · rw [ite_true_eq hi1b]
    by_cases htd : t = d
    · rw [ite_true_eq htd, ite_true_eq (by omega)]
    · rw [ite_false_eq htd, ite_false_eq]; intro h'; omega
  · rw [ite_false_eq hi1b]
    by_cases hR : t = 2 * d - (i - a).toNat - 1 ∧ t < p1Tcut d q
    · rw [ite_true_eq hR]
      exact (p1InL_fast (Or.inr <| Or.inr ⟨by omega, hR.2, by omega⟩)).symm
    · rw [ite_false_eq hR]
      exact (p1InL_dot (fun h' => by omega) (fun h' => by omega)
        (fun h' => hR ⟨by omega, h'.2.1⟩)).symm

private theorem p1_cen_eq {a : ℤ} {d q t : ℕ} {i : ℤ}
    (ht : (d % 2 = 0 ∧ t < 3 * q) ∨ (d % 2 = 1 ∧ t < 3 * q + 3)) (hi1 : a < i) :
    p1InC a d q t i =
      if d % 2 = 1 ∧ t = 3 * q + 2 ∧ i = a + q then .OSR
      else if t = 3 * (i - a).toNat ∧ 3 * (i - a).toNat < p1Tcut d q then .SR1
      else if t = 3 * (i - a).toNat + 1 ∧ 3 * (i - a).toNat + 1 < p1Tcut d q then .SR2
      else .S := by
  have hdist : 1 ≤ (i - a).toNat := by omega
  unfold p1InC; dsimp only
  rw [ite_false_eq (fun h' => by omega)]
  by_cases h4 : d % 2 = 1 ∧ t = 3 * q + 2 ∧ i = a + q
  · rw [ite_true_eq h4, ite_true_eq h4]
  · rw [ite_false_eq h4, ite_false_eq h4, ite_false_eq (fun h' => by omega),
      ite_false_eq (fun h' => by omega)]
    simp only [hdist, true_and]

private theorem p1_step_interior {a : ℤ} {d q t : ℕ} {i : ℤ} (hd : 2 ≤ d) (hq : q = d / 2)
    (ht : (d % 2 = 0 ∧ t < 3 * q) ∨ (d % 2 = 1 ∧ t < 3 * q + 3)) (hi1 : a < i) (hi2 : i < a + d)
    {lk rk : EndKind} {s0L s0R : Sig5} {extL extR : ℕ → Sig5} :
    fsPartialNQ (p1ExpR a d q rk s0R extR t (i - 1),
                 p1InC a d q t i,
                 p1ExpL a d q lk s0L extL t (i + 1)) =
      some (p1InL a d q (t + 1) i, p1InC a d q (t + 1) i, p1InR a d q (t + 1) i) := by
  rw [p1_inL_eq hd hq ht hi1 hi2, p1_inR_eq hd hq ht hi1 hi2, p1_cen_eq ht hi1]
  have hTc := p1Tcut_cases (d := d) (q := q)
  set dist := (i - a).toNat
  have hdist_eq : (dist : ℤ) = i - a := Int.toNat_of_nonneg (by omega)
  have mk : ∀ l' c' r', l' = p1InL a d q (t + 1) i → c' = p1InC a d q (t + 1) i →
      r' = p1InR a d q (t + 1) i →
      some (l', c', r') = some (p1InL a d q (t + 1) i, p1InC a d q (t + 1) i,
        p1InR a d q (t + 1) i) := fun _ _ _ h1 h2 h3 => by rw [h1, h2, h3]
  by_cases h1 : t = dist - 1
  · have hc1 : ¬(d % 2 = 1 ∧ t = 3 * q + 2 ∧ i = a + q) := fun h => by clear_value dist; omega
    have hc2 : ¬(t = 3 * dist ∧ 3 * dist < p1Tcut d q) := fun h => by clear_value dist; omega
    have hc3 : ¬(t = 3 * dist + 1 ∧ 3 * dist + 1 < p1Tcut d q) := fun h => by
      clear_value dist; omega
    have hR : ¬(t = 2 * d - dist - 1 ∧ t < p1Tcut d q) := fun h => by clear_value dist; omega
    rw [ite_true_eq h1, ite_false_eq hc1, ite_false_eq hc2, ite_false_eq hc3, ite_false_eq hR]
    clear hc1 hc2 hc3 hR; rw [fsPartialNQ_fast_S_dot]; apply mk
    · exact p1InL_dot (fun h => by clear_value dist; omega) (fun h => by clear_value dist; omega)
        (fun h => by clear_value dist; omega)
    · exact p1InC_S (fun h => by clear_value dist; omega) (fun h => by clear_value dist; omega)
        (fun h => by clear_value dist; omega) (fun h => by clear_value dist; omega)
        (fun h => by omega) (fun h => by omega)
    · exact p1InR_pos hq hi1 (Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨⟨by clear_value dist; omega, by clear_value dist; omega⟩, rfl⟩)
  · by_cases h2 : t = 3 * dist - 1 ∧ 3 * dist - 1 < p1Tcut d q
    · have hc1 : ¬(d % 2 = 1 ∧ t = 3 * q + 2 ∧ i = a + q) := fun h => by clear_value dist; omega
      have hc2 : ¬(t = 3 * dist ∧ 3 * dist < p1Tcut d q) := fun h => by clear_value dist; omega
      have hc3 : ¬(t = 3 * dist + 1 ∧ 3 * dist + 1 < p1Tcut d q) := fun h => by
        clear_value dist; omega
      rw [ite_false_eq h1, ite_true_eq h2, ite_false_eq hc1, ite_false_eq hc2, ite_false_eq hc3]
      clear h1 hc1 hc2 hc3
      by_cases hR : t = 2 * d - dist - 1 ∧ t < p1Tcut d q
      · rw [ite_true_eq hR, fsPartialNQ_slow_S_fast]; apply mk
        · exact p1InL_fast (Or.inl ⟨by clear_value dist; omega,
            by clear_value dist; omega, by clear_value dist; omega⟩)
        · exact p1InC_pos (Or.inl ⟨⟨by clear_value dist; omega,
            by clear_value dist; omega, by clear_value dist; omega⟩, rfl⟩)
        · exact p1InR_pos hq hi1 (Or.inl ⟨⟨by clear_value dist; omega,
            by clear_value dist; omega, by clear_value dist; omega⟩, rfl⟩)
      · rw [ite_false_eq hR]
        have hlt : 3 * dist < p1Tcut d q := by
          by_contra hge
          exact hR ⟨by clear_value dist; omega, by clear_value dist; omega⟩
        clear hR; rw [fsPartialNQ_slow_S_dot]; apply mk
        · exact p1InL_dot (fun h => by clear_value dist; omega)
            (fun h => by clear_value dist; omega) (fun h => by clear_value dist; omega)
        · exact p1InC_pos (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
            ⟨⟨by omega, by omega, hlt⟩, rfl⟩)
        · exact p1InR_dot (fun h => by clear_value dist; omega)
            (fun h => by clear_value dist; omega) (fun h => by clear_value dist; omega)
            (fun h => by clear_value dist; omega) (fun h => by omega)
    · by_cases h3 : d % 2 = 1 ∧ t = 3 * q + 2 ∧ i = a + q + 1
      · have hR : ¬(t = 2 * d - dist - 1 ∧ t < p1Tcut d q) := fun h => by clear_value dist; omega
        have hc1 : ¬(d % 2 = 1 ∧ t = 3 * q + 2 ∧ i = a + q) := fun h => by omega
        have hc2 : ¬(t = 3 * dist ∧ 3 * dist < p1Tcut d q) := fun h => by clear_value dist; omega
        have hc3 : ¬(t = 3 * dist + 1 ∧ 3 * dist + 1 < p1Tcut d q) := fun h => by
          clear_value dist; omega
        rw [ite_false_eq h1, ite_false_eq h2, ite_true_eq h3, ite_false_eq hc1,
          ite_false_eq hc2, ite_false_eq hc3, ite_false_eq hR]
        clear h1 h2 hc1 hc2 hc3 hR; rw [fsPartialNQ_par_S_dot]; apply mk
        · exact p1InL_dot (fun h => by omega) (fun h => by omega) (fun h => by omega)
        · exact p1InC_pos (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨⟨h3.1, by omega, h3.2.2⟩, rfl⟩)
        · exact p1InR_pos hq hi1 (Or.inr <| Or.inr <| Or.inl ⟨⟨h3.1, by omega, h3.2.2⟩, rfl⟩)
      · rw [ite_false_eq h1, ite_false_eq h2, ite_false_eq h3]
        by_cases h4 : d % 2 = 1 ∧ t = 3 * q + 2 ∧ i = a + q
        · have hR : ¬(t = 2 * d - dist - 1 ∧ t < p1Tcut d q) := fun h => by
            clear_value dist; omega
          rw [ite_true_eq h4, ite_false_eq hR]
          clear h1 h2 h3 hR; rw [fsPartialNQ_dot_OSR_dot]; apply mk
          · exact p1InL_fast (Or.inr <| Or.inl ⟨h4.1, by omega, h4.2.2⟩)
          · exact p1InC_pos (Or.inr <| Or.inr <| Or.inl ⟨⟨h4.1, by omega, h4.2.2⟩, rfl⟩)
          · exact p1InR_dot (fun h => by omega) (fun h => by omega) (fun h => by omega)
              (fun h => by omega) (fun h => by omega)
        · by_cases h5 : t = 3 * dist ∧ 3 * dist < p1Tcut d q
          · have hR : ¬(t = 2 * d - dist - 1 ∧ t < p1Tcut d q) := fun h => by
              clear_value dist; omega
            rw [ite_false_eq h4, ite_true_eq h5, ite_false_eq hR]
            clear h1 h2 h3 h4 hR; rw [fsPartialNQ_dot_SR1_dot]; apply mk
            · exact p1InL_dot (fun h => by clear_value dist; omega)
                (fun h => by clear_value dist; omega) (fun h => by clear_value dist; omega)
            · exact p1InC_pos (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
                ⟨⟨by omega, by omega, by omega⟩, rfl⟩)
            · exact p1InR_dot (fun h => by clear_value dist; omega)
                (fun h => by clear_value dist; omega) (fun h => by clear_value dist; omega)
                (fun h => by clear_value dist; omega) (fun h => by omega)
          · by_cases h6 : t = 3 * dist + 1 ∧ 3 * dist + 1 < p1Tcut d q
            · rw [ite_false_eq h4, ite_false_eq h5, ite_true_eq h6]
              clear h1 h2 h3 h4 h5
              by_cases hR : t = 2 * d - dist - 1 ∧ t < p1Tcut d q
              · rw [ite_true_eq hR, fsPartialNQ_dot_SR2_fast]; apply mk
                · exact p1InL_dot (fun h => by clear_value dist; omega)
                    (fun h => by clear_value dist; omega) (fun h => by clear_value dist; omega)
                · exact p1InC_pos (Or.inr <| Or.inl ⟨⟨by clear_value dist; omega,
                    by clear_value dist; omega, by clear_value dist; omega⟩, rfl⟩)
                · exact p1InR_pos hq hi1 (Or.inr <| Or.inl ⟨⟨by clear_value dist; omega,
                    by clear_value dist; omega, by clear_value dist; omega⟩, rfl⟩)
              · rw [ite_false_eq hR]
                have hlt : 3 * dist + 2 < p1Tcut d q := by
                  by_contra hge
                  exact hR ⟨by clear_value dist; omega, by clear_value dist; omega⟩
                clear hR; rw [fsPartialNQ_dot_SR2_dot]; apply mk
                · exact p1InL_dot (fun h => by clear_value dist; omega)
                    (fun h => by clear_value dist; omega) (fun h => by clear_value dist; omega)
                · exact p1InC_S (fun h => by clear_value dist; omega)
                    (fun h => by clear_value dist; omega) (fun h => by clear_value dist; omega)
                    (fun h => by clear_value dist; omega) (fun h => by omega) (fun h => by omega)
                · exact p1InR_pos hq hi1 (Or.inr <| Or.inr <| Or.inr <| Or.inr
                    ⟨⟨by omega, by omega, hlt⟩, rfl⟩)
            · rw [ite_false_eq h4, ite_false_eq h5, ite_false_eq h6]
              by_cases hR : t = 2 * d - dist - 1 ∧ t < p1Tcut d q
              · rw [ite_true_eq hR]
                have hlt : t + 1 < p1Tcut d q := by
                  by_contra hge
                  rcases hTc with ⟨hde, hT⟩ | ⟨hdo, hT⟩
                  · exact h2 ⟨by clear_value dist; omega, by clear_value dist; omega⟩
                  · exact h6 ⟨by clear_value dist; omega, by clear_value dist; omega⟩
                rw [fsPartialNQ_dot_S_fast]; apply mk
                · exact p1InL_fast (Or.inr <| Or.inr
                    ⟨by clear_value dist; omega, hlt, by clear_value dist; omega⟩)
                · exact p1InC_S
                    (fun h => by clear h1 h2 h3 h4 h5 h6; clear_value dist; omega)
                    (fun h => by clear h1 h2 h3 h4 h5 h6; clear_value dist; omega)
                    (fun h => by clear h1 h2 h3 h4 h5 h6; clear_value dist; omega)
                    (fun h => by clear h1 h2 h3 h4 h5 h6; clear_value dist; omega)
                    (fun h => h2 ⟨by clear h1 h2 h3 h4 h5 h6; omega,
                      by clear h1 h2 h3 h4 h5 h6; omega⟩)
                    (fun h => h5 ⟨by clear h1 h2 h3 h4 h5 h6; omega,
                      by clear h1 h2 h3 h4 h5 h6; omega⟩)
                · exact p1InR_dot
                    (fun h => by clear h1 h2 h3 h4 h5 h6; clear_value dist; omega)
                    (fun h => by clear h1 h2 h3 h4 h5 h6; clear_value dist; omega)
                    (fun h => by clear h1 h2 h3 h4 h5 h6; clear_value dist; omega)
                    (fun h => h1 (by clear h1 h2 h3 h4 h5 h6; clear_value dist; omega))
                    (fun h => h6 ⟨by clear h1 h2 h3 h4 h5 h6; omega,
                      by clear h1 h2 h3 h4 h5 h6; omega⟩)
              · rw [ite_false_eq hR, fsPartialNQ_dot_S_dot]; apply mk
                · exact p1InL_dot
                    (fun h => h2 ⟨by clear h1 h2 h3 h4 h5 h6 hR; clear_value dist; omega,
                      by clear h1 h2 h3 h4 h5 h6 hR; clear_value dist; omega⟩)
                    (fun h => h4 ⟨h.1, by clear h1 h2 h3 h4 h5 h6 hR; omega, h.2.2⟩)
                    (fun h => hR ⟨by clear h1 h2 h3 h4 h5 h6 hR; clear_value dist; omega,
                      by clear h1 h2 h3 h4 h5 h6 hR; clear_value dist; omega⟩)
                · exact p1InC_S
                    (fun h => h2 ⟨by clear h1 h2 h3 h4 h5 h6 hR; clear_value dist; omega,
                      by clear h1 h2 h3 h4 h5 h6 hR; clear_value dist; omega⟩)
                    (fun h => h6 ⟨by clear h1 h2 h3 h4 h5 h6 hR; clear_value dist; omega,
                      by clear h1 h2 h3 h4 h5 h6 hR; clear_value dist; omega⟩)
                    (fun h => h4 ⟨h.1, by clear h1 h2 h3 h4 h5 h6 hR; omega, h.2.2⟩)
                    (fun h => h3 ⟨h.1, by clear h1 h2 h3 h4 h5 h6 hR; omega, h.2.2⟩)
                    (fun h => h2 ⟨by clear h1 h2 h3 h4 h5 h6 hR; omega,
                      by clear h1 h2 h3 h4 h5 h6 hR; omega⟩)
                    (fun h => h5 ⟨by clear h1 h2 h3 h4 h5 h6 hR; omega,
                      by clear h1 h2 h3 h4 h5 h6 hR; omega⟩)
                · exact p1InR_dot
                    (fun h => h2 ⟨by clear h1 h2 h3 h4 h5 h6 hR; clear_value dist; omega,
                      by clear h1 h2 h3 h4 h5 h6 hR; clear_value dist; omega⟩)
                    (fun h => h6 ⟨by clear h1 h2 h3 h4 h5 h6 hR; clear_value dist; omega,
                      by clear h1 h2 h3 h4 h5 h6 hR; clear_value dist; omega⟩)
                    (fun h => h3 ⟨h.1, by clear h1 h2 h3 h4 h5 h6 hR; omega, h.2.2⟩)
                    (fun h => h1 (by clear h1 h2 h3 h4 h5 h6 hR; clear_value dist; omega))
                    (fun h => h6 ⟨by clear h1 h2 h3 h4 h5 h6 hR; omega,
                      by clear h1 h2 h3 h4 h5 h6 hR; omega⟩)

private theorem p1ExpC_safe (a : ℤ) (d q : ℕ) (lk rk : EndKind) (t : ℕ) (i : ℤ) :
    let c := p1ExpC a d q lk rk t i
    c.isFiring = false ∧ c ≠ .Pre0 ∧ c ≠ .Pre1 ∧ c ≠ .Pre2 := by
  have ok : ∀ c : CellNQ,
      (c = .GB1 .r ∨ c = .OSR ∨ c = .GL1 .o ∨ c = .GR1 .p ∨ c = .SR1 ∨ c = .SR2 ∨ c = .S) →
      c.isFiring = false ∧ c ≠ .Pre0 ∧ c ≠ .Pre1 ∧ c ≠ .Pre2 := by
    rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> intro h <;> cases h
  dsimp only; unfold p1ExpC
  by_cases h1 : i = a
  · rw [ite_true_eq h1]; unfold ekLeftC
    split_ifs <;> cases lk <;> refine ⟨rfl, ?_, ?_, ?_⟩ <;> intro h <;> cases h
  · rw [ite_false_eq h1]
    by_cases h2 : i = a + d
    · rw [ite_true_eq h2]; unfold ekRightC
      cases rk <;> refine ⟨rfl, ?_, ?_, ?_⟩ <;> intro h <;> cases h
    · rw [ite_false_eq h2]; apply ok; unfold p1InC; dsimp only; split_ifs <;> simp

/-- Phase-1 evolution of a right-going wave on `[a, a + d]` (`d ≥ 2`) for prefix `T_lim ≤ T1`. -/
private theorem waveR_phase1 {a : ℤ} {d : ℕ} (hd : 2 ≤ d) {lk rk : EndKind}
    {extL extR : ℕ → Sig5} {c : ℤ → Sig5 × CellNQ × Sig5} (hinit : WaveRInit a d lk rk c)
    (q : ℕ) (hq : q = d / 2)
    (T_lim : ℕ) (hT_lim : T_lim ≤ if d % 2 = 0 then 3 * q else 3 * q + 3)
    (hext : ∀ t < T_lim,
      (lk.isDouble → extL t = .dot) ∧
      (rk.isDouble → extR t = if t = d - 1 then .fast else .dot)) :
    let T1 := if d % 2 = 0 then 3 * q else 3 * q + 3
    let S := segRun a (a + d) extL extR
    (∀ t ≤ T_lim, t < T1 →
      (S t c (a + 1)).1 = .dot ∧
      (S t c (a + d - 1)).2.2 = (if t = d - 1 then .fast else .dot)) ∧
    (∀ t < T_lim, ∀ i : ℤ, a ≤ i → i ≤ a + d →
      (S t c i).2.1.isFiring = false ∧
      (fsPartialNQ (if i = a then extL t else (S t c (i - 1)).2.2,
                    (S t c i).2.1,
                    if i = a + d then extR t else (S t c (i + 1)).1)).isSome ∧
      (S t c i).2.1 ≠ .Pre0 ∧ (S t c i).2.1 ≠ .Pre1 ∧ (S t c i).2.1 ≠ .Pre2) ∧
    (∀ t ≤ T_lim,
      (¬lk.isDouble → (S t c a).1 = if t = 0 then (c a).1 else extL (t - 1)) ∧
      (¬rk.isDouble → (S t c (a + d)).2.2 = if t = 0 then (c (a + d)).2.2 else extR (t - 1))) ∧
    (T_lim = T1 →
      if d % 2 = 0 then
        WaveLInit a q lk (.doubleB .r) (S T1 c) ∧
        WaveRInit (a + q) q (.doubleB .r) rk (S T1 c)
      else
        WaveLInit a q lk (.singleL .o) (S T1 c) ∧
        WaveRInit (a + q + 1) q (.singleL .p) rk (S T1 c) ∧
        (S T1 c (a + q)).2.2 = .dot ∧
        (S T1 c (a + q + 1)).1 = .dot) := by
  intro T1 S
  have hT_lim' : (d % 2 = 0 ∧ T_lim ≤ 3 * q) ∨ (d % 2 = 1 ∧ T_lim ≤ 3 * q + 3) := by
    by_cases h : d % 2 = 0 <;> simp [h] at hT_lim <;> omega
  have hTc := p1Tcut_cases (d := d) (q := q)
  let expL := p1ExpL a d q lk (c a).1 extL
  let expC := p1ExpC a d q lk rk
  let expR := p1ExpR a d q rk (c (a + d)).2.2 extR
  let expectedState (t : ℕ) (i : ℤ) : Sig5 × CellNQ × Sig5 := (expL t i, expC t i, expR t i)
  have hexpL_a1 : ∀ t, ((d % 2 = 0 ∧ t < 3 * q) ∨ (d % 2 = 1 ∧ t < 3 * q + 3)) →
      expL t (a + 1) = .dot := by
    intro t htlt
    unfold expL p1ExpL
    rw [ite_false_eq (by omega), ite_false_eq (by omega)]
    symm; exact p1InL_dot (fun h => by omega) (fun h => by omega) (fun h => by omega)
  have hexpR_adm1 : ∀ t, ((d % 2 = 0 ∧ t < 3 * q) ∨ (d % 2 = 1 ∧ t < 3 * q + 3)) →
      expR t (a + d - 1) = if t = d - 1 then .fast else .dot := by
    intro t htlt
    unfold expR p1ExpR
    rw [ite_false_eq (by omega), ite_false_eq (by omega)]
    by_cases htd : t = d - 1
    · rw [ite_true_eq htd]; symm
      exact p1InR_pos hq (by omega) (Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨⟨by omega, by omega⟩, rfl⟩)
    · rw [ite_false_eq htd]
      have hdist : (a + (d : ℤ) - 1 - a).toNat = d - 1 := by omega
      symm; exact p1InR_dot (fun h => by omega) (fun h => by omega) (fun h => by omega)
        (fun h => htd (by omega)) (fun h => by omega)
  have hS_quiet : ∀ t i, a < i → i < a + d →
      (t = 0 ∨ (d % 2 = 0 ∧ t = 3 * q ∧ i ≠ a + q) ∨
        (d % 2 = 1 ∧ t = 3 * q + 3 ∧ i ≠ a + q ∧ i ≠ a + q + 1)) →
      expectedState t i = (.dot, .S, .dot) := by
    intro t i hi1 hi2 hcase
    have hia : i ≠ a := by omega
    have hib : i ≠ a + d := by omega
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      (dsimp only [expectedState, expL, expC, expR, p1ExpL, p1ExpC, p1ExpR];
       rw [ite_false_eq hia, ite_false_eq hib]; symm)
    · exact p1InL_dot (fun h => by omega) (fun h => by omega) (fun h => by omega)
    · exact p1InC_S (fun h => by omega) (fun h => by omega) (fun h => by omega)
        (fun h => by omega) (fun h => by omega) (fun h => by omega)
    · exact p1InR_dot (fun h => by omega) (fun h => by omega) (fun h => by omega)
        (fun h => by omega) (fun h => by omega)
  have hstep_rule : ∀ t < T_lim, ∀ i : ℤ, a ≤ i → i ≤ a + d →
      fsPartialNQ (if i = a then extL t else expR t (i - 1),
                   expC t i,
                   if i = a + d then extR t else expL t (i + 1)) =
        some (expectedState (t + 1) i) := by
    intro t ht' i hi1 hi2
    have htlt : (d % 2 = 0 ∧ t < 3 * q) ∨ (d % 2 = 1 ∧ t < 3 * q + 3) := by omega
    by_cases hia : i = a
    · subst i
      have hne_ad : a ≠ a + (d : ℤ) := by omega
      rw [ite_true_eq rfl, ite_false_eq hne_ad, hexpL_a1 t htlt]
      dsimp only [expectedState, expL, expC, expR, p1ExpL, p1ExpC, p1ExpR, ekLeftL, ekLeftC]
      simp only [↓reduceIte]
      rcases lk with u | u
      · rcases t with _ | _ | t <;> rfl
      · rw [(hext t ht').1 rfl]; rcases t with _ | _ | t <;> rfl
    · by_cases hib : i = a + d
      · subst i
        have hne_a : a + (d : ℤ) ≠ a := by omega
        rw [ite_false_eq hne_a, ite_true_eq rfl, hexpR_adm1 t htlt]
        dsimp only [expectedState, expL, expC, expR, p1ExpL, p1ExpC, p1ExpR, ekRightC, ekRightR]
        simp only [hne_a, ↓reduceIte]
        rcases rk with u | u
        · by_cases htd : t = d - 1
          · simp only [htd, ↓reduceIte, show d - 1 + 1 = d by omega, show d ≠ 0 by omega]; rfl
          · simp only [htd, ↓reduceIte, show t + 1 ≠ d by omega]; rfl
        · rw [(hext t ht').2 rfl]
          by_cases htd : t = d - 1
          · simp only [htd, ↓reduceIte, show d - 1 + 1 = d by omega]; rfl
          · simp only [htd, ↓reduceIte, show t + 1 ≠ d by omega]; rfl
      · rw [ite_false_eq hia, ite_false_eq hib]
        dsimp only [expectedState, expL, expC, expR, p1ExpL, p1ExpC, p1ExpR]
        rw [ite_false_eq hia, ite_false_eq hib, ite_false_eq hia, ite_false_eq hib,
          ite_false_eq hia, ite_false_eq hib, ite_false_eq hia, ite_false_eq hib]
        exact p1_step_interior hd hq htlt (by omega) (by omega)
  have hst : ∀ t ≤ T_lim, ∀ i : ℤ, a ≤ i → i ≤ a + d → S t c i = expectedState t i := by
    intro t ht
    induction t with
    | zero =>
      intro i hi1 hi2
      simp only [S, segRun_zero]
      by_cases hia : i = a
      · subst i
        dsimp only [expectedState, expL, expC, expR, p1ExpL, p1ExpC, p1ExpR, ekLeftL, ekLeftC]
        simp only [↓reduceIte]
        rcases lk with u | u
        · rcases hinit.1 with ⟨h1, h2⟩; ext <;> simp [h1, h2]
        · exact hinit.1
      · by_cases hib : i = a + d
        · subst i
          have hne : a + (d : ℤ) ≠ a := by omega
          dsimp only [expectedState, expL, expC, expR, p1ExpL, p1ExpC, p1ExpR, ekRightC, ekRightR]
          simp only [hne, ↓reduceIte, show (0 : ℕ) ≠ d by omega]
          rcases rk with u | u
          · rcases hinit.2.2 with ⟨h1, h2⟩; ext <;> simp [h1, h2]
          · exact hinit.2.2
        · rw [hinit.2.1 i (by omega) (by omega), hS_quiet 0 i (by omega) (by omega) (Or.inl rfl)]
    | succ t ih =>
      intro i hi1 hi2
      have ht' : t < T_lim := by omega
      have hprev := ih (le_of_lt ht')
      simp only [S, segRun_succ, segStep_def, hi1, hi2, and_self, ↓reduceIte]
      have hstep_eq : fsPermNQ (if i = a then extL t else (S t c (i - 1)).2.2, (S t c i).2.1,
          if i = a + d then extR t else (S t c (i + 1)).1) =
          fsPermNQ (if i = a then extL t else expR t (i - 1),
            expC t i,
            if i = a + d then extR t else expL t (i + 1)) := by
        congr 1; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
        · split_ifs with h
          · rfl
          · rw [hprev (i - 1) (by omega) (by omega)]
        · rw [hprev i hi1 hi2]
        · split_ifs with h
          · rfl
          · rw [hprev (i + 1) (by omega) (by omega)]
      rw [hstep_eq, fsPermNQ_of_some (hstep_rule t ht' i hi1 hi2)]
  refine ⟨fun t ht hlt => ?_, fun t ht i hi1 hi2 => ?_, fun t ht => ?_, fun hTeq => ?_⟩
  · have htlt : (d % 2 = 0 ∧ t < 3 * q) ∨ (d % 2 = 1 ∧ t < 3 * q + 3) := by
      by_cases h : d % 2 = 0 <;> simp [T1, h] at hlt <;> omega
    exact ⟨by rw [hst t ht (a + 1) (by omega) (by omega)]; exact hexpL_a1 t htlt,
           by rw [hst t ht (a + d - 1) (by omega) (by omega)]; exact hexpR_adm1 t htlt⟩
  · have hm := hst t (le_of_lt ht) i hi1 hi2
    have hdom : (fsPartialNQ (if i = a then extL t else (S t c (i - 1)).2.2, (S t c i).2.1,
        if i = a + d then extR t else (S t c (i + 1)).1)).isSome := by
      have heq_inp : (if i = a then extL t else (S t c (i - 1)).2.2, (S t c i).2.1,
          if i = a + d then extR t else (S t c (i + 1)).1) =
          (if i = a then extL t else expR t (i - 1), expC t i,
          if i = a + d then extR t else expL t (i + 1)) := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
        · split_ifs with h
          · rfl
          · rw [hst t (le_of_lt ht) (i - 1) (by omega) (by omega)]
        · rw [hm]
        · split_ifs with h
          · rfl
          · rw [hst t (le_of_lt ht) (i + 1) (by omega) (by omega)]
      rw [heq_inp, hstep_rule t ht i hi1 hi2]; rfl
    have hsafe := p1ExpC_safe a d q lk rk t i
    refine ⟨?_, hdom, ?_, ?_, ?_⟩
    · rw [hm]; exact hsafe.1
    · rw [hm]; exact hsafe.2.1
    · rw [hm]; exact hsafe.2.2.1
    · rw [hm]; exact hsafe.2.2.2
  · constructor
    · intro hnd
      rw [hst t ht a (le_refl _) (by omega)]
      dsimp only [expectedState, expL, p1ExpL, ekLeftL]; simp only [↓reduceIte]
      rcases lk with u | u
      · rfl
      · exact False.elim (hnd rfl)
    · intro hnd
      rw [hst t ht (a + d) (by omega) (le_refl _)]
      dsimp only [expectedState, expR, p1ExpR, ekRightR]
      simp only [show a + (d : ℤ) ≠ a by omega, ↓reduceIte]
      rcases rk with u | u
      · rfl
      · exact False.elim (hnd rfl)
  · subst hTeq
    by_cases heven : d % 2 = 0
    · simp only [heven, ↓reduceIte]
      have hT : T1 = 3 * q := by simp [T1, heven]
      rw [hT]
      refine ⟨⟨?_, fun i hi1 hi2 => ?_, ?_⟩, ⟨?_, fun i hi1 hi2 => ?_, ?_⟩⟩
      · have h0 := hst (3 * q) (by omega) a (le_refl _) (by omega)
        dsimp only [expectedState, expL, expC, expR, p1ExpL, p1ExpC, p1ExpR,
          ekLeftL, ekLeftC] at h0
        simp only [↓reduceIte, show 3 * q ≠ 0 by omega, show 3 * q ≠ 1 by omega,
          show 3 * q ≠ 2 by omega] at h0
        rcases lk with u | u <;> simp [h0]
      · rw [hst (3 * q) (by omega) i (by omega) (by omega)]
        exact hS_quiet (3 * q) i (by omega) (by omega) (Or.inr <| Or.inl ⟨heven, rfl, by omega⟩)
      · rw [hst (3 * q) (by omega) (a + q) (by omega) (by omega)]
        dsimp only [expectedState, expL, expC, expR, p1ExpL, p1ExpC, p1ExpR, p1InL, p1InC, p1InR]
        simp only [heven, show a + (q : ℤ) ≠ a by omega, show a + (q : ℤ) ≠ a + d by omega,
          and_self, ↓reduceIte]
      · rw [hst (3 * q) (by omega) (a + q) (by omega) (by omega)]
        dsimp only [expectedState, expL, expC, expR, p1ExpL, p1ExpC, p1ExpR, p1InL, p1InC, p1InR]
        simp only [heven, show a + (q : ℤ) ≠ a by omega, show a + (q : ℤ) ≠ a + d by omega,
          and_self, ↓reduceIte]
      · rw [hst (3 * q) (by omega) i (by omega) (by omega)]
        exact hS_quiet (3 * q) i (by omega) (by omega) (Or.inr <| Or.inl ⟨heven, rfl, by omega⟩)
      · have h0 := hst (3 * q) (by omega) (a + q + q) (by omega) (by omega)
        have hqq : a + (q : ℤ) + q = a + d := by omega
        rw [hqq] at h0 ⊢
        dsimp only [expectedState, expL, expC, expR, p1ExpL, p1ExpC, p1ExpR,
          ekRightC, ekRightR] at h0
        simp only [show a + (d : ℤ) ≠ a by omega, show 3 * q ≠ d by omega, ↓reduceIte] at h0
        rcases rk with u | u <;> simp [h0]
    · simp only [heven, ↓reduceIte]
      have hodd : d % 2 = 1 := by omega
      have hT : T1 = 3 * q + 3 := by simp [T1, heven]
      rw [hT]
      have hq_state : S (3 * q + 3) c (a + q) = (.fast, .GL1 .o, .dot) := by
        rw [hst (3 * q + 3) (by omega) (a + q) (by omega) (by omega)]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          (dsimp only [expectedState, expL, expC, expR, p1ExpL, p1ExpC, p1ExpR];
           rw [ite_false_eq (by omega), ite_false_eq (by omega)]; symm)
        · exact p1InL_fast (Or.inr <| Or.inl ⟨hodd, rfl, rfl⟩)
        · exact p1InC_pos (Or.inr <| Or.inr <| Or.inl ⟨⟨hodd, rfl, rfl⟩, rfl⟩)
        · exact p1InR_dot (fun h => by omega) (fun h => by omega) (fun h => by omega)
            (fun h => by omega) (fun h => by omega)
      have hq1_state : S (3 * q + 3) c (a + q + 1) = (.dot, .GR1 .p, .fast) := by
        rw [hst (3 * q + 3) (by omega) (a + q + 1) (by omega) (by omega)]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          (dsimp only [expectedState, expL, expC, expR, p1ExpL, p1ExpC, p1ExpR];
           rw [ite_false_eq (by omega), ite_false_eq (by omega)]; symm)
        · exact p1InL_dot (fun h => by omega) (fun h => by omega) (fun h => by omega)
        · exact p1InC_pos (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨⟨hodd, rfl, rfl⟩, rfl⟩)
        · exact p1InR_pos hq (by omega) (Or.inr <| Or.inr <| Or.inl ⟨⟨hodd, rfl, rfl⟩, rfl⟩)
      refine ⟨⟨?_, fun i hi1 hi2 => ?_, ?_⟩, ⟨?_, fun i hi1 hi2 => ?_, ?_⟩, ?_, ?_⟩
      · have h0 := hst (3 * q + 3) (by omega) a (le_refl _) (by omega)
        dsimp only [expectedState, expL, expC, expR, p1ExpL, p1ExpC, p1ExpR,
          ekLeftL, ekLeftC] at h0
        simp only [↓reduceIte, show 3 * q + 3 ≠ 0 by omega, show 3 * q + 3 ≠ 1 by omega,
          show 3 * q + 3 ≠ 2 by omega] at h0
        rcases lk with u | u <;> simp [h0]
      · rw [hst (3 * q + 3) (by omega) i (by omega) (by omega)]
        exact hS_quiet (3 * q + 3) i (by omega) (by omega)
          (Or.inr <| Or.inr ⟨hodd, rfl, by omega, by omega⟩)
      · simp [hq_state]
      · simp [hq1_state]
      · rw [hst (3 * q + 3) (by omega) i (by omega) (by omega)]
        exact hS_quiet (3 * q + 3) i (by omega) (by omega)
          (Or.inr <| Or.inr ⟨hodd, rfl, by omega, by omega⟩)
      · have h0 := hst (3 * q + 3) (by omega) (a + q + 1 + q) (by omega) (by omega)
        have hqq : a + (q : ℤ) + 1 + q = a + d := by omega
        rw [hqq] at h0 ⊢
        dsimp only [expectedState, expL, expC, expR, p1ExpL, p1ExpC, p1ExpR,
          ekRightC, ekRightR] at h0
        simp only [show a + (d : ℤ) ≠ a by omega, show 3 * q + 3 ≠ d by omega, ↓reduceIte] at h0
        rcases rk with u | u <;> simp [h0]
      · simp [hq_state]
      · simp [hq1_state]

/-- Strong induction on wave length `d ≥ 1` proving `segRun` right-going synchronization,
and deriving left-going synchronization (`WaveLInit`) by 6-line mirror symmetry! -/
theorem segWaveR_spec : ∀ d : ℕ, 1 ≤ d →
    ∀ (a : ℤ) (lk rk : EndKind) (extL extR : ℕ → Sig5)
      (c : ℤ → Sig5 × CellNQ × Sig5) (T : ℕ), T ≤ 3 * d →
      WaveRInit a d lk rk c →
      (∀ t < T, (lk.isDouble → extL t = genIn d t) ∧
                 (rk.isDouble → extR t = wallIn d t)) →
      let S := segRun a (a + d) extL extR
      (∀ t ≤ T, t < 3 * d →
        (S t c (a + 1)).1 = genIn d t ∧
        (S t c (a + d - 1)).2.2 = wallIn d t) ∧
      (∀ t < T, ∀ i : ℤ, a ≤ i → i ≤ a + d →
        (S t c i).2.1.isFiring = false ∧
        (fsPartialNQ (if i = a then extL t else (S t c (i - 1)).2.2,
                      (S t c i).2.1,
                      if i = a + d then extR t else (S t c (i + 1)).1)).isSome ∧
        (S t c i).2.1 ≠ .Pre0 ∧ (S t c i).2.1 ≠ .Pre1 ∧ (S t c i).2.1 ≠ .Pre2) ∧
      (∀ t ≤ T,
        (¬lk.isDouble → (S t c a).1 = if t = 0 then (c a).1 else extL (t - 1)) ∧
        (¬rk.isDouble → (S t c (a + d)).2.2 = if t = 0 then (c (a + d)).2.2 else extR (t - 1))) ∧
      (T = 3 * d → ∀ i : ℤ, a ≤ i → i ≤ a + d →
        (S (3 * d) c i).2.1.isFiring = true ∧
        (a < i → (S (3 * d) c i).1 = .dot) ∧
        (i < a + d → (S (3 * d) c i).2.2 = .dot)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd a lk rk extL extR c T hT hinit hext
    -- Mirror helper for any `q < d`: immediately gives left-going wave spec from `ih q`!
    have ihL : ∀ q < d, 1 ≤ q →
        ∀ (a₀ : ℤ) (lk₀ rk₀ : EndKind) (eL eR : ℕ → Sig5)
          (c₀ : ℤ → Sig5 × CellNQ × Sig5) (T₀ : ℕ), T₀ ≤ 3 * q →
          WaveLInit a₀ q lk₀ rk₀ c₀ →
          (∀ t < T₀, (lk₀.isDouble → eL t = wallIn q t) ∧
                     (rk₀.isDouble → eR t = genIn q t)) →
          let SL := segRun a₀ (a₀ + q) eL eR
          (∀ t ≤ T₀, t < 3 * q →
            (SL t c₀ (a₀ + 1)).1 = wallIn q t ∧
            (SL t c₀ (a₀ + q - 1)).2.2 = genIn q t) ∧
          (∀ t < T₀, ∀ i : ℤ, a₀ ≤ i → i ≤ a₀ + q →
            (SL t c₀ i).2.1.isFiring = false ∧
            (fsPartialNQ (if i = a₀ then eL t else (SL t c₀ (i - 1)).2.2,
                          (SL t c₀ i).2.1,
                          if i = a₀ + q then eR t else (SL t c₀ (i + 1)).1)).isSome ∧
            (SL t c₀ i).2.1 ≠ .Pre0 ∧ (SL t c₀ i).2.1 ≠ .Pre1 ∧ (SL t c₀ i).2.1 ≠ .Pre2) ∧
          (∀ t ≤ T₀,
            (¬lk₀.isDouble → (SL t c₀ a₀).1 = if t = 0 then (c₀ a₀).1 else eL (t - 1)) ∧
            (¬rk₀.isDouble →
              (SL t c₀ (a₀ + q)).2.2 = if t = 0 then (c₀ (a₀ + q)).2.2 else eR (t - 1))) ∧
          (T₀ = 3 * q → ∀ i : ℤ, a₀ ≤ i → i ≤ a₀ + q →
            (SL (3 * q) c₀ i).2.1.isFiring = true ∧
            (a₀ < i → (SL (3 * q) c₀ i).1 = .dot) ∧
            (i < a₀ + q → (SL (3 * q) c₀ i).2.2 = .dot)) := by
      intro q hqd hq1 a₀ lk₀ rk₀ eL eR c₀ T₀ hT₀ hinitL hextL
      have hm_init := waveRInit_mirror_of_waveLInit hinitL
      have hm_ext : ∀ t < T₀, (rk₀.flip.isDouble → eR t = genIn q t) ∧
          (lk₀.flip.isDouble → eL t = wallIn q t) := fun t ht =>
        ⟨fun h => (hextL t ht).2 (by rwa [EndKind.isDouble_flip] at h),
         fun h => (hextL t ht).1 (by rwa [EndKind.isDouble_flip] at h)⟩
      have hR := ih q hqd hq1 a₀ rk₀.flip lk₀.flip eR eL
        (mirrorCfg a₀ (a₀ + q) c₀) T₀ hT₀ hm_init hm_ext
      have hdom : ∀ t < T₀, ∀ i, a₀ ≤ i → i ≤ a₀ + q →
          let s := segRun a₀ (a₀ + q) eR eL t (mirrorCfg a₀ (a₀ + q) c₀)
          let inp := (if i = a₀ then eR t else (s (i - 1)).2.2,
                      (s i).2.1,
                      if i = a₀ + q then eL t else (s (i + 1)).1)
          (fsPartialNQ inp).isSome ∧ (s i).2.1 ≠ .Pre0 ∧ (s i).2.1 ≠ .Pre1 ∧ (s i).2.1 ≠ .Pre2 :=
        fun t ht i hi1 hi2 => let h := hR.2.1 t ht i hi1 hi2; ⟨h.2.1, h.2.2⟩
      have hmir := segRun_mirror hdom
      have hc0_mir : ∀ i, a₀ ≤ i → i ≤ a₀ + q →
          mirrorCfg a₀ (a₀ + q) (mirrorCfg a₀ (a₀ + q) c₀) i = c₀ i := by
        intro i _ _; simp only [mirrorCfg_def]
        rw [show a₀ + (a₀ + q) - (a₀ + (a₀ + q) - i) = i by omega, flipState_involutive]
      have hback : ∀ t ≤ T₀, ∀ i, a₀ ≤ i → i ≤ a₀ + q →
          segRun a₀ (a₀ + q) eL eR t c₀ i =
            flipState (segRun a₀ (a₀ + q) eR eL t
              (mirrorCfg a₀ (a₀ + q) c₀) (a₀ + (a₀ + q) - i)) := by
        intro t ht i hi1 hi2
        rw [← hmir t ht i hi1 hi2]
        exact segRun_congr (fun j hj1 hj2 => (hc0_mir j hj1 hj2).symm) (fun _ _ => rfl)
          (fun _ _ => rfl) t ht i hi1 hi2
      refine ⟨fun t ht hlt => ?_, fun t ht i hi1 hi2 => ?_, fun t ht => ?_,
        fun hTeq i hi1 hi2 => ?_⟩
      · have h1 := hback t ht (a₀ + 1) (by omega) (by omega)
        have h2 := hback t ht (a₀ + q - 1) (by omega) (by omega)
        rw [show a₀ + (a₀ + (q : ℤ)) - (a₀ + 1) = a₀ + q - 1 by omega] at h1
        rw [show a₀ + (a₀ + (q : ℤ)) - (a₀ + q - 1) = a₀ + 1 by omega] at h2
        rw [h1, h2]; simp only [flipState_def]
        exact ⟨(hR.1 t ht hlt).2, (hR.1 t ht hlt).1⟩
      · set j := a₀ + (a₀ + q) - i
        have hbi := hback t (le_of_lt ht) i hi1 hi2
        have hRj := hR.2.1 t ht j (by omega) (by omega)
        have hflip_dom : (fsPartialNQ (if i = a₀ then eL t else
            (segRun a₀ (a₀ + q) eL eR t c₀ (i - 1)).2.2, (segRun a₀ (a₀ + q) eL eR t c₀ i).2.1,
            if i = a₀ + q then eR t else (segRun a₀ (a₀ + q) eL eR t c₀ (i + 1)).1)).isSome := by
          obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hRj.2.1
          have hf := fsPartialNQ_flip hy hRj.2.2
          have heq : (if i = a₀ then eL t else (segRun a₀ (a₀ + q) eL eR t c₀ (i - 1)).2.2,
              (segRun a₀ (a₀ + q) eL eR t c₀ i).2.1,
              if i = a₀ + q then eR t else (segRun a₀ (a₀ + q) eL eR t c₀ (i + 1)).1) =
              flipState (if j = a₀ then eR t else
                  (segRun a₀ (a₀ + q) eR eL t (mirrorCfg a₀ (a₀ + q) c₀) (j - 1)).2.2,
                (segRun a₀ (a₀ + q) eR eL t (mirrorCfg a₀ (a₀ + q) c₀) j).2.1,
                if j = a₀ + q then eL t else
                  (segRun a₀ (a₀ + q) eR eL t (mirrorCfg a₀ (a₀ + q) c₀) (j + 1)).1) := by
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · simp only [flipState_def]
              by_cases hia : i = a₀
              · have hjb : j = a₀ + q := by omega
                simp [hia, hjb]
              · have hjb : j ≠ a₀ + q := by omega
                simp only [hia, hjb, ↓reduceIte, flipState_def,
                  hback t (le_of_lt ht) (i - 1) (by omega) (by omega)]
                rw [show a₀ + (a₀ + (q : ℤ)) - (i - 1) = j + 1 by omega]
            · rw [hbi]; rfl
            · simp only [flipState_def]
              by_cases hib : i = a₀ + q
              · have hja : j = a₀ := by omega
                simp [hib, hja]
              · have hja : j ≠ a₀ := by omega
                simp only [hib, hja, ↓reduceIte, flipState_def,
                  hback t (le_of_lt ht) (i + 1) (by omega) (by omega)]
                rw [show a₀ + (a₀ + (q : ℤ)) - (i + 1) = j - 1 by omega]
          rw [heq, hf]; rfl
        refine ⟨by rw [hbi]; dsimp only [flipState_def]; rw [flipCell_isFiring]; exact hRj.1,
          hflip_dom, ?_, ?_, ?_⟩
        · rw [hbi]; dsimp only [flipState_def]; intro he; apply hRj.2.2.1
          have := congrArg flipCell he; rwa [flipCell_involutive] at this
        · rw [hbi]; dsimp only [flipState_def]; intro he; apply hRj.2.2.2.1
          have := congrArg flipCell he; rwa [flipCell_involutive] at this
        · rw [hbi]; dsimp only [flipState_def]; intro he; apply hRj.2.2.2.2
          have := congrArg flipCell he; rwa [flipCell_involutive] at this
      · constructor
        · intro hnd
          rw [hback t ht a₀ (le_refl _) (by omega)]
          have h1 := (hR.2.2.1 t ht).2 (by rwa [EndKind.isDouble_flip])
          have heq : a₀ + (a₀ + (q : ℤ)) - a₀ = a₀ + q := by omega
          rw [heq]; simp only [flipState_def]; rw [h1]
          split_ifs
          · simp only [mirrorCfg_def, flipState_def]
            simp [show a₀ + (a₀ + (q : ℤ)) - (a₀ + q) = a₀ by omega]
          · rfl
        · intro hnd
          rw [hback t ht (a₀ + q) (by omega) (le_refl _)]
          have h1 := (hR.2.2.1 t ht).1 (by rwa [EndKind.isDouble_flip])
          have heq : a₀ + (a₀ + (q : ℤ)) - (a₀ + q) = a₀ := by omega
          rw [heq]; simp only [flipState_def]; rw [h1]
          split_ifs
          · simp only [mirrorCfg_def, flipState_def]
            simp [show a₀ + (a₀ + (q : ℤ)) - a₀ = a₀ + q by omega]
          · rfl
      · subst hTeq
        rw [hback (3 * q) (le_refl _) i hi1 hi2]
        have hRj := hR.2.2.2 rfl (a₀ + (a₀ + q) - i) (by omega) (by omega)
        simp only [flipState_def]
        exact ⟨by rw [flipCell_isFiring]; exact hRj.1,
          fun h => hRj.2.2 (by omega), fun h => hRj.2.1 (by omega)⟩
    -- Now prove the right-going wave for `d`:
    by_cases hd1 : d = 1
    · -- Base case `d = 1`
      subst hd1
      rw [Nat.cast_one]
      let ekGR1 : EndKind → CellNQ | .singleL u => .GR1 u | .doubleB u => .GB1 u
      let ekGR2 : EndKind → CellNQ | .singleL u => .GR2 u | .doubleB u => .GB2 u
      let ekWL  : EndKind → CellNQ | .singleL u => .WL u  | .doubleB u => .WB u
      let ekPFR : EndKind → CellNQ | .singleL u => .PFR u | .doubleB u => .PFB u
      let ekFR  : EndKind → CellNQ | .singleL u => .FR u  | .doubleB u => .FB u
      let ekFWL : EndKind → CellNQ | .singleL u => .FWL u | .doubleB u => .FWB u
      set S := segRun a (a + 1) extL extR
      have h0a : (c a).2.2 = .fast ∧ (c a).2.1 = ekGR1 lk := by
        rcases lk with u | u
        · exact ⟨hinit.1.2, hinit.1.1⟩
        · rw [hinit.1]; exact ⟨rfl, rfl⟩
      have h0b : (c (a + 1)).1 = .dot ∧ (c (a + 1)).2.1 = ekWL rk := by
        have h22 := hinit.2.2
        rw [Nat.cast_one] at h22
        rcases rk with u | u
        · exact h22
        · rw [h22]; exact ⟨rfl, rfl⟩
      have h1a : 1 ≤ T → (S 1 c a).2.2 = .dot ∧ (S 1 c a).2.1 = ekGR2 lk ∧
          (¬lk.isDouble → (S 1 c a).1 = extL 0) := by
        intro h1
        simp only [S, segRun_zero, segRun_succ, segStep_def, le_refl, show a ≤
          a + 1 by omega, and_self,
          show a ≠ a + 1 by omega, ↓reduceIte, h0a.2, h0b.1]
        rcases lk with u | u
        · rw [fsPermNQ_of_some (by rfl)]; exact ⟨rfl, rfl, fun _ => rfl⟩
        · rw [(hext 0 (by omega)).1 rfl, genIn_one, fsPermNQ_of_some (by rfl)]
          exact ⟨rfl, rfl, fun h => False.elim (h rfl)⟩
      have h1b : 1 ≤ T → (S 1 c (a + 1)).1 = .fast ∧ (S 1 c (a + 1)).2.1 = ekWL rk ∧
          (¬rk.isDouble → (S 1 c (a + 1)).2.2 = extR 0) := by
        intro h1
        simp only [S, segRun_zero, segRun_succ, segStep_def, show a ≤
          a + 1 by omega, le_refl, and_self,
          show a + 1 ≠ a by omega, ↓reduceIte, show a + 1 - 1 = a by omega, h0a.1, h0b.2]
        rcases rk with u | u
        · rw [fsPermNQ_of_some (by rfl)]; exact ⟨rfl, rfl, fun _ => rfl⟩
        · rw [(hext 0 (by omega)).2 rfl, wallIn_one, fsPermNQ_of_some (by rfl)]
          exact ⟨rfl, rfl, fun h => False.elim (h rfl)⟩
      have h2a : 2 ≤ T → (S 2 c a).2.2 = .fire ∧ (S 2 c a).2.1 = ekPFR lk ∧
          (¬lk.isDouble → (S 2 c a).1 = extL 1) := by
        intro h2
        change (segStep a (a + 1) (extL 1) (extR 1) (S 1 c) a).2.2 = _ ∧
          (segStep a (a + 1) (extL 1) (extR 1) (S 1 c) a).2.1 = _ ∧
          (_ → (segStep a (a + 1) (extL 1) (extR 1) (S 1 c) a).1 = _)
        simp only [segStep_def, le_refl, show a ≤ a + 1 by omega, and_self,
          show a ≠ a + 1 by omega, ↓reduceIte, (h1a (by omega)).2.1, (h1b (by omega)).1]
        rcases lk with u | u
        · rw [fsPermNQ_of_some (by rfl)]; exact ⟨rfl, rfl, fun _ => rfl⟩
        · rw [(hext 1 (by omega)).1 rfl, genIn_one, fsPermNQ_of_some (by rfl)]
          exact ⟨rfl, rfl, fun h => False.elim (h rfl)⟩
      have h2b : 2 ≤ T → (S 2 c (a + 1)).1 = .dot ∧ (S 2 c (a + 1)).2.1 = ekWL rk ∧
          (¬rk.isDouble → (S 2 c (a + 1)).2.2 = extR 1) := by
        intro h2
        change (segStep a (a + 1) (extL 1) (extR 1) (S 1 c) (a + 1)).1 = _ ∧
          (segStep a (a + 1) (extL 1) (extR 1) (S 1 c) (a + 1)).2.1 = _ ∧
          (_ → (segStep a (a + 1) (extL 1) (extR 1) (S 1 c) (a + 1)).2.2 = _)
        simp only [segStep_def, show a ≤ a + 1 by omega, le_refl, and_self,
          show a + 1 ≠ a by omega, ↓reduceIte, show a + 1 - 1 = a by omega,
          (h1a (by omega)).1, (h1b (by omega)).2.1]
        rcases rk with u | u
        · rw [fsPermNQ_of_some (by rfl)]; exact ⟨rfl, rfl, fun _ => rfl⟩
        · rw [(hext 1 (by omega)).2 rfl, wallIn_one, fsPermNQ_of_some (by rfl)]
          exact ⟨rfl, rfl, fun h => False.elim (h rfl)⟩
      have h3a : 3 ≤ T → (S 3 c a).2.2 = .dot ∧ (S 3 c a).2.1 = ekFR lk ∧
          (¬lk.isDouble → (S 3 c a).1 = extL 2) := by
        intro h3
        change (segStep a (a + 1) (extL 2) (extR 2) (S 2 c) a).2.2 = _ ∧
          (segStep a (a + 1) (extL 2) (extR 2) (S 2 c) a).2.1 = _ ∧
          (_ → (segStep a (a + 1) (extL 2) (extR 2) (S 2 c) a).1 = _)
        simp only [segStep_def, le_refl, show a ≤ a + 1 by omega, and_self,
          show a ≠ a + 1 by omega, ↓reduceIte, (h2a (by omega)).2.1, (h2b (by omega)).1]
        rcases lk with u | u
        · rw [fsPermNQ_of_some (by rfl)]; exact ⟨rfl, rfl, fun _ => rfl⟩
        · rw [(hext 2 (by omega)).1 rfl, genIn_one, fsPermNQ_of_some (by rfl)]
          exact ⟨rfl, rfl, fun h => False.elim (h rfl)⟩
      have h3b : 3 ≤ T → (S 3 c (a + 1)).1 = .dot ∧ (S 3 c (a + 1)).2.1 = ekFWL rk ∧
          (¬rk.isDouble → (S 3 c (a + 1)).2.2 = extR 2) := by
        intro h3
        change (segStep a (a + 1) (extL 2) (extR 2) (S 2 c) (a + 1)).1 = _ ∧
          (segStep a (a + 1) (extL 2) (extR 2) (S 2 c) (a + 1)).2.1 = _ ∧
          (_ → (segStep a (a + 1) (extL 2) (extR 2) (S 2 c) (a + 1)).2.2 = _)
        simp only [segStep_def, show a ≤ a + 1 by omega, le_refl, and_self,
          show a + 1 ≠ a by omega, ↓reduceIte, show a + 1 - 1 = a by omega,
          (h2a (by omega)).1, (h2b (by omega)).2.1]
        rcases rk with u | u
        · rw [fsPermNQ_of_some (by rfl)]; exact ⟨rfl, rfl, fun _ => rfl⟩
        · rw [(hext 2 (by omega)).2 rfl, wallIn_one, fsPermNQ_of_some (by rfl)]
          exact ⟨rfl, rfl, fun h => False.elim (h rfl)⟩
      refine ⟨fun t ht hlt => ?_, fun t ht i hi1 hi2 => ?_, fun t ht => ?_,
        fun hTeq i hi1 hi2 => ?_⟩
      · rw [show a + 1 - 1 = a by omega]
        rcases t with _ | _ | _ | t
        · simp only [genIn_one, wallIn_one]; exact ⟨h0b.1, h0a.1⟩
        · simp only [genIn_one, wallIn_one]; exact ⟨(h1b (by omega)).1, (h1a (by omega)).1⟩
        · simp only [genIn_one, wallIn_one]; exact ⟨(h2b (by omega)).1, (h2a (by omega)).1⟩
        · omega
      · have hi_cases : i = a ∨ i = a + 1 := by omega
        rcases hi_cases with hia | hib
        · rw [hia]
          simp only [↓reduceIte, show a ≠ a + 1 by omega]
          rcases t with _ | _ | _ | t
          · change (c a).2.1.isFiring = false ∧
              (fsPartialNQ (extL 0, (c a).2.1, (c (a + 1)).1)).isSome = true ∧
              (c a).2.1 ≠ .Pre0 ∧ (c a).2.1 ≠ .Pre1 ∧ (c a).2.1 ≠ .Pre2
            rw [h0a.2, h0b.1]
            rcases lk with u | u
            · refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> intro h <;> cases h
            · rw [(hext 0 ht).1 rfl, genIn_one]
              refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> intro h <;> cases h
          · rw [(h1a (by omega)).2.1, (h1b (by omega)).1]
            rcases lk with u | u
            · refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> intro h <;> cases h
            · rw [(hext 1 ht).1 rfl, genIn_one]
              refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> intro h <;> cases h
          · rw [(h2a (by omega)).2.1, (h2b (by omega)).1]
            rcases lk with u | u
            · refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> intro h <;> cases h
            · rw [(hext 2 ht).1 rfl, genIn_one]
              refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> intro h <;> cases h
          · omega
        · rw [hib]
          simp only [show a + 1 ≠ a by omega, show a + 1 - 1 = a by omega, ↓reduceIte]
          rcases t with _ | _ | _ | t
          · change (c (a + 1)).2.1.isFiring = false ∧
              (fsPartialNQ ((c a).2.2, (c (a + 1)).2.1, extR 0)).isSome = true ∧
              (c (a + 1)).2.1 ≠ .Pre0 ∧ (c (a + 1)).2.1 ≠ .Pre1 ∧ (c (a + 1)).2.1 ≠ .Pre2
            rw [h0a.1, h0b.2]
            rcases rk with u | u
            · refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> intro h <;> cases h
            · rw [(hext 0 ht).2 rfl, wallIn_one]
              refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> intro h <;> cases h
          · rw [(h1a (by omega)).1, (h1b (by omega)).2.1]
            rcases rk with u | u
            · refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> intro h <;> cases h
            · rw [(hext 1 ht).2 rfl, wallIn_one]
              refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> intro h <;> cases h
          · rw [(h2a (by omega)).1, (h2b (by omega)).2.1]
            rcases rk with u | u
            · refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> intro h <;> cases h
            · rw [(hext 2 ht).2 rfl, wallIn_one]
              refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> intro h <;> cases h
          · omega
      · rcases t with _ | _ | _ | _ | t
        · exact ⟨fun _ => rfl, fun _ => rfl⟩
        · exact ⟨(h1a (by omega)).2.2, (h1b (by omega)).2.2⟩
        · exact ⟨(h2a (by omega)).2.2, (h2b (by omega)).2.2⟩
        · exact ⟨(h3a (by omega)).2.2, (h3b (by omega)).2.2⟩
        · omega
      · subst hTeq
        have hi_cases : i = a ∨ i = a + 1 := by omega
        rcases hi_cases with hia | hib
        · rw [hia]
          refine ⟨by rw [(h3a (le_refl _)).2.1]; cases lk <;> rfl,
            fun h => by omega, fun _ => (h3a (le_refl _)).1⟩
        · rw [hib]
          refine ⟨by rw [(h3b (le_refl _)).2.1]; cases rk <;> rfl,
            fun _ => (h3b (le_refl _)).1, fun h => by omega⟩
    · -- Recursive case `d ≥ 2`
      have hd2 : 2 ≤ d := by omega
      set q := d / 2
      have hq_pos : 1 ≤ q := by omega
      have hq_lt : q < d := by omega
      set T1 := if d % 2 = 0 then 3 * q else 3 * q + 3
      have hT1_3q : T1 + 3 * q = 3 * d := by dsimp only [T1, q]; split_ifs <;> omega
      have hgen_p1 : ∀ t < T1, genIn d t = .dot := by
        intro t ht
        rcases d with _ | _ | d'
        · omega
        · omega
        · rw [genIn_add_two]; dsimp only [T1, q] at ht ⊢; split_ifs at ht ⊢ <;> (try rfl) <;> omega
      have hwall_p1 : ∀ t < T1, wallIn d t = if t = d - 1 then .fast else .dot := by
        intro t ht
        rcases d with _ | _ | d'
        · omega
        · omega
        · rw [wallIn_add_two]; dsimp only [T1, q] at ht ⊢; split_ifs at ht ⊢ <;> (try rfl) <;> omega
      have hgen_p2 : ∀ r, genIn d (T1 + r) = wallIn q r := by
        intro r
        rcases d with _ | _ | d'
        · omega
        · omega
        · rw [genIn_add_two]; dsimp only [T1, q]
          by_cases he : (d' + 2) % 2 = 0
          · simp only [he, ↓reduceIte, show 3 * ((d' + 2) / 2) ≤ 3 * ((d' + 2) / 2) + r by omega,
              Nat.add_sub_cancel_left]
          · simp only [he, ↓reduceIte,
              show 3 * ((d' + 2) / 2) + 3 ≤ 3 * ((d' + 2) / 2) + 3 + r by omega,
              Nat.add_sub_cancel_left]
      have hwall_p2 : ∀ r, wallIn d (T1 + r) = wallIn q r := by
        intro r
        rcases d with _ | _ | d'
        · omega
        · omega
        · dsimp only [T1, q]; conv_lhs => rw [wallIn_add_two]
          by_cases he : (d' + 2) % 2 = 0
          · simp only [he, ↓reduceIte,
              show 3 * ((d' + 2) / 2) + r ≠ d' + 2 - 1 by omega,
              show 3 * ((d' + 2) / 2) ≤ 3 * ((d' + 2) / 2) + r by omega,
              Nat.add_sub_cancel_left]
          · simp only [he, ↓reduceIte,
              show 3 * ((d' + 2) / 2) + 3 + r ≠ d' + 2 - 1 by omega,
              show 3 * ((d' + 2) / 2) + 3 ≤ 3 * ((d' + 2) / 2) + 3 + r by omega,
              Nat.add_sub_cancel_left]
      by_cases hT_le : T ≤ T1
      · have hp1 := waveR_phase1 (extL := extL) (extR := extR) hd2 hinit q rfl T hT_le fun t ht =>
          ⟨fun h => by rw [(hext t ht).1 h, hgen_p1 t (lt_of_lt_of_le ht hT_le)],
           fun h => by rw [(hext t ht).2 h, hwall_p1 t (lt_of_lt_of_le ht hT_le)]⟩
        refine ⟨fun t ht hlt => ?_, hp1.2.1, hp1.2.2.1, fun hTeq => by omega⟩
        by_cases hlt1 : t < T1
        · rw [hgen_p1 t hlt1, hwall_p1 t hlt1]
          exact hp1.1 t ht hlt1
        · -- `t = T = T1`: read off `genIn d T1` and `wallIn d T1` directly from the split.
          have htT1 : t = T1 := by omega
          subst htT1
          have hT1_eq : T = T1 := by omega
          have hsp := hp1.2.2.2 hT1_eq
          have h0_gen : genIn d T1 = wallIn q 0 := by simpa using hgen_p2 0
          have h0_wall : wallIn d T1 = wallIn q 0 := by simpa using hwall_p2 0
          rw [h0_gen, h0_wall]
          by_cases he : d % 2 = 0
          · simp only [he, ↓reduceIte] at hsp
            have hT1e : T1 = 3 * q := by simp [T1, he]
            rw [← hT1e] at hsp
            constructor
            · by_cases hq1 : q = 1
              · have h1 := hsp.1.2.2; rw [hq1] at h1 ⊢; rw [Nat.cast_one] at h1
                rw [h1]; simp [wallIn_one]
              · have h1 := hsp.1.2.1 (a + 1) (by omega) (by omega); rw [h1]
                rcases q with _ | _ | q' <;> first | omega | simp [wallIn_add_two_zero]
            · by_cases hq1 : q = 1
              · have h1 := hsp.2.1
                have heq : a + (d : ℤ) - 1 = a + q := by omega
                rw [heq, h1, hq1]; simp [wallIn_one]
              · have h1 := hsp.2.2.1 (a + d - 1) (by omega) (by omega); rw [h1]
                rcases q with _ | _ | q' <;> first | omega | simp [wallIn_add_two_zero]
          · simp only [he, ↓reduceIte] at hsp
            have hT1o : T1 = 3 * q + 3 := by simp [T1, he]
            rw [← hT1o] at hsp
            constructor
            · by_cases hq1 : q = 1
              · have h1 := hsp.1.2.2.1; rw [hq1] at h1 ⊢; rw [Nat.cast_one] at h1
                rw [h1]; simp [wallIn_one]
              · have h1 := hsp.1.2.1 (a + 1) (by omega) (by omega); rw [h1]
                rcases q with _ | _ | q' <;> first | omega | simp [wallIn_add_two_zero]
            · by_cases hq1 : q = 1
              · have heq : a + (d : ℤ) - 1 = a + q + 1 := by omega
                have h1 := hsp.2.1.1.2
                rw [heq, h1, hq1]; simp [wallIn_one]
              · have h1 := hsp.2.1.2.1 (a + d - 1) (by omega) (by omega); rw [h1]
                rcases q with _ | _ | q' <;> first | omega | simp [wallIn_add_two_zero]
      · -- `T > T1`: run Phase 1 to `T1`, then Phase 2 (`T2 := T - T1 ≤ 3 * q`)!
        have hp1 := waveR_phase1 (extL := extL) (extR := extR) hd2 hinit q rfl T1 (le_refl _)
          fun t ht =>
            ⟨fun h => by rw [(hext t (by omega)).1 h, hgen_p1 t ht],
             fun h => by rw [(hext t (by omega)).2 h, hwall_p1 t ht]⟩
        set c1 := segRun a (a + d) extL extR T1 c
        set eL2 := fun r => extL (T1 + r)
        set eR2 := fun r => extR (T1 + r)
        set T2 := T - T1
        have hT2_le : T2 ≤ 3 * q := by omega
        have hext2 : ∀ r < T2, (lk.isDouble → eL2 r = wallIn q r) ∧
            (rk.isDouble → eR2 r = wallIn q r) := fun r hr =>
          ⟨fun h => by rw [show eL2 r =
            extL (T1 + r) from rfl, (hext (T1 + r) (by omega)).1 h, hgen_p2],
           fun h => by rw [show eR2 r =
             extR (T1 + r) from rfl, (hext (T1 + r) (by omega)).2 h, hwall_p2]⟩
        have hsp := hp1.2.2.2 rfl
        by_cases he : d % 2 = 0
        · -- Even split `d = 2 * q`: coupled halves `[a, a + q]` and `[a + q, a + d]` at `a + q`
          simp only [he, ↓reduceIte] at hsp
          have hT1e : T1 = 3 * q := by simp [T1, he]
          rw [← hT1e] at hsp
          have haqd : a + (q : ℤ) + q = a + d := by omega
          -- Causal induction on `r ≤ T2` showing the two halves agree with `segRun` on `[a, a + d]`
          -- and supply `genIn q r` to the shared midpoint `a + q` from BOTH sides!
          have hcoup : ∀ r ≤ T2,
              (∀ i, a ≤ i → i ≤ a + q →
                segRun a (a + d) eL2 eR2 r c1 i = segRun a (a + q) eL2 (genIn q) r c1 i) ∧
              (∀ i, a + q ≤ i → i ≤ a + d →
                segRun a (a + d) eL2 eR2 r c1 i = segRun (a + q) (a + d) (genIn q) eR2 r c1 i) ∧
              (r < 3 * q →
                (segRun a (a + q) eL2 (genIn q) r c1 (a + q - 1)).2.2 = genIn q r ∧
                (segRun (a + q) (a + d) (genIn q) eR2 r c1 (a + q + 1)).1 = genIn q r) := by
            intro r hr
            induction r with
            | zero =>
              have hL0 := ihL q hq_lt hq_pos a lk (.doubleB .r) eL2 (genIn q) c1 0 (Nat.zero_le _)
                hsp.1 (fun _ ht => by omega)
              have hR0 := ih q hq_lt hq_pos (a + q) (.doubleB .r) rk (genIn q) eR2 c1 0
                (Nat.zero_le _) hsp.2 (fun _ ht => by omega)
              rw [haqd] at hR0
              exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun hlt =>
                ⟨(hL0.1 0 (le_refl _) hlt).2, (hR0.1 0 (le_refl _) hlt).1⟩⟩
            | succ r ihr =>
              have hprev := ihr (by omega)
              have hL_r := ihL q hq_lt hq_pos a lk (.doubleB .r) eL2 (genIn q) c1 (r + 1) (by omega)
                hsp.1 (fun s hs => ⟨(hext2 s (by omega)).1, fun _ => rfl⟩)
              have hR_r := ih q hq_lt hq_pos (a + q) (.doubleB .r) rk (genIn q) eR2 c1 (r + 1)
                (by omega) hsp.2 (fun s hs => ⟨fun _ => rfl, (hext2 s (by omega)).2⟩)
              rw [haqd] at hR_r
              have hmid_sig := hprev.2.2 (by omega)
              refine ⟨fun i hi1 hi2 => ?_, fun i hi1 hi2 => ?_, fun hlt =>
                ⟨(hL_r.1 (r + 1) (le_refl _) hlt).2, (hR_r.1 (r + 1) (le_refl _) hlt).1⟩⟩
              · simp only [segRun_succ, segStep_def, hi1, hi2, show i ≤ a + d by omega, and_self,
                  ↓reduceIte]
                congr 1; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
                · split_ifs with h
                  · rfl
                  · rw [hprev.1 (i - 1) (by omega) (by omega)]
                · rw [hprev.1 i hi1 hi2]
                · by_cases hiq : i = a + q
                  · subst hiq
                    simp only [show a + (q : ℤ) ≠ a + d by omega, ↓reduceIte,
                      hprev.2.1 (a + q + 1) (by omega) (by omega), hmid_sig.2]
                  · simp only [hiq, show i ≠ a + d by omega, ↓reduceIte,
                      hprev.1 (i + 1) (by omega) (by omega)]
              · simp only [segRun_succ, segStep_def, hi1, hi2, show a ≤ i by omega, and_self,
                  ↓reduceIte]
                congr 1; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
                · by_cases hiq : i = a + q
                  · subst hiq
                    simp only [show a + (q : ℤ) ≠ a by omega, ↓reduceIte,
                      hprev.1 (a + q - 1) (by omega) (by omega), hmid_sig.1]
                  · simp only [hiq, show i ≠ a by omega, ↓reduceIte,
                      hprev.2.1 (i - 1) (by omega) (by omega)]
                · rw [hprev.2.1 i hi1 hi2]
                · split_ifs with h
                  · rfl
                  · rw [hprev.2.1 (i + 1) (by omega) (by omega)]
          have hL_all := ihL q hq_lt hq_pos a lk (.doubleB .r) eL2 (genIn q) c1 T2 hT2_le
            hsp.1 (fun s hs => ⟨(hext2 s hs).1, fun _ => rfl⟩)
          have hR_all := ih q hq_lt hq_pos (a + q) (.doubleB .r) rk (genIn q) eR2 c1 T2 hT2_le
            hsp.2 (fun s hs => ⟨fun _ => rfl, (hext2 s hs).2⟩)
          rw [haqd] at hR_all
          refine ⟨fun t ht hlt => ?_, fun t ht i hi1 hi2 => ?_, fun t ht => ?_,
            fun hTeq i hi1 hi2 => ?_⟩
          · by_cases ht1 : t < T1
            · rw [hgen_p1 t ht1, hwall_p1 t ht1]; exact hp1.1 t (le_of_lt ht1) ht1
            · have hrew : t = T1 + (t - T1) := by omega
              rw [hrew, segRun_add, hgen_p2, hwall_p2]
              have hc := hcoup (t - T1) (by omega)
              rw [hc.1 (a + 1) (by omega) (by omega), hc.2.1 (a + d - 1) (by omega) (by omega)]
              exact ⟨(hL_all.1 (t - T1) (by omega) (by omega)).1,
                (hR_all.1 (t - T1) (by omega) (by omega)).2⟩
          · by_cases ht1 : t < T1
            · exact hp1.2.1 t ht1 i hi1 hi2
            · have hrew : t = T1 + (t - T1) := by omega
              rw [hrew]
              simp only [segRun_add]
              have hc := hcoup (t - T1) (by omega)
              have hmid := hc.2.2 (by omega)
              by_cases hiq : i ≤ a + q
              · have hLi := hL_all.2.1 (t - T1) (by omega) i hi1 hiq
                have hinp : (if i =
                  a then extL (T1 + (t - T1)) else (segRun a (a +
                    d) eL2 eR2 (t - T1) c1 (i - 1)).2.2,
                    (segRun a (a + d) eL2 eR2 (t - T1) c1 i).2.1,
                    if i = a + d then extR (T1 + (t - T1)) else (segRun a (a +
                      d) eL2 eR2 (t - T1) c1 (i + 1)).1) =
                    (if i = a then eL2 (t - T1) else (segRun a (a +
                      q) eL2 (genIn q) (t - T1) c1 (i - 1)).2.2,
                    (segRun a (a + q) eL2 (genIn q) (t - T1) c1 i).2.1,
                    if i = a + q then genIn q (t - T1) else (segRun a (a +
                      q) eL2 (genIn q) (t - T1) c1 (i + 1)).1) := by
                  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
                  · split_ifs with h
                    · rfl
                    · rw [hc.1 (i - 1) (by omega) (by omega)]
                  · rw [hc.1 i hi1 hiq]
                  · by_cases hqeq : i = a + q
                    · subst hqeq
                      simp only [show a + (q : ℤ) ≠ a + d by omega, ↓reduceIte,
                        hc.2.1 (a + q + 1) (by omega) (by omega), hmid.2]
                    · simp only [hqeq, show i ≠
                      a + d by omega, ↓reduceIte, hc.1 (i + 1) (by omega) (by omega)]
                rw [hinp, hc.1 i hi1 hiq]; exact hLi
              · have hRi := hR_all.2.1 (t - T1) (by omega) i (by omega) hi2
                have hinp : (if i =
                  a then extL (T1 + (t - T1)) else (segRun a (a +
                    d) eL2 eR2 (t - T1) c1 (i - 1)).2.2,
                    (segRun a (a + d) eL2 eR2 (t - T1) c1 i).2.1,
                    if i = a + d then extR (T1 + (t - T1)) else (segRun a (a +
                      d) eL2 eR2 (t - T1) c1 (i + 1)).1) =
                    (if i = a + q then genIn q (t - T1) else (segRun (a + q) (a +
                      d) (genIn q) eR2 (t - T1) c1 (i - 1)).2.2,
                    (segRun (a + q) (a + d) (genIn q) eR2 (t - T1) c1 i).2.1,
                    if i = a + d then eR2 (t - T1) else (segRun (a + q) (a +
                      d) (genIn q) eR2 (t - T1) c1 (i + 1)).1) := by
                  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
                  · simp only [show i ≠ a by omega, show i ≠ a + q by omega, ↓reduceIte,
                      hc.2.1 (i - 1) (by omega) (by omega)]
                  · rw [hc.2.1 i (by omega) hi2]
                  · split_ifs with h
                    · rfl
                    · rw [hc.2.1 (i + 1) (by omega) (by omega)]
                rw [hinp, hc.2.1 i (by omega) hi2]; exact hRi
          · by_cases ht1 : t ≤ T1
            · exact hp1.2.2.1 t ht1
            · have hrew : t = T1 + (t - T1) := by omega
              rw [hrew, segRun_add]
              have hc := hcoup (t - T1) (by omega)
              refine ⟨fun hnd => ?_, fun hnd => ?_⟩
              · rw [hc.1 a (le_refl _) (by omega), (hL_all.2.2.1 (t - T1) (by omega)).1 hnd]
                simp only [show t - T1 ≠ 0 by omega, show T1 + (t - T1) ≠ 0 by omega, ↓reduceIte]
                dsimp only [eL2]; congr 1; omega
              · rw [hc.2.1 (a + d) (by omega) (le_refl _), (hR_all.2.2.1 (t - T1) (by omega)).2 hnd]
                simp only [show t - T1 ≠ 0 by omega, show T1 + (t - T1) ≠ 0 by omega, ↓reduceIte]
                dsimp only [eR2]; congr 1; omega
          · have hT2eq : T2 = 3 * q := by omega
            have h3d : 3 * d = T1 + T2 := by omega
            rw [h3d, segRun_add]
            have hc := hcoup T2 (le_refl _)
            by_cases hiq : i < a + q
            · rw [hc.1 i hi1 (le_of_lt hiq), hT2eq]
              have hLi := hL_all.2.2.2 hT2eq i hi1 (le_of_lt hiq)
              exact ⟨hLi.1, hLi.2.1, fun _ => hLi.2.2 hiq⟩
            · by_cases hiqe : i = a + q
              · subst hiqe
                have hLi := hL_all.2.2.2 hT2eq (a + q) (by omega) (le_refl _)
                have hRi := hR_all.2.2.2 hT2eq (a + q) (le_refl _) (by omega)
                refine ⟨by rw [hc.1 (a + q) (by omega) (le_refl _), hT2eq]; exact hLi.1,
                  fun _ => by
                    rw [hc.1 (a + q) (by omega) (le_refl _), hT2eq]; exact hLi.2.1 (by omega),
                  fun _ => by
                    rw [hc.2.1 (a + q) (le_refl _) (by omega), hT2eq]; exact hRi.2.2 (by omega)⟩
              · rw [hc.2.1 i (by omega) hi2, hT2eq]
                have hRi := hR_all.2.2.2 hT2eq i (by omega) hi2
                exact ⟨hRi.1, fun _ => hRi.2.1 (by omega), hRi.2.2⟩
        · -- Odd split `d = 2 * q + 1`: disjoint halves `[a, a + q]` and `[a + q + 1, a + d]`!
          simp only [he, ↓reduceIte] at hsp
          have hT1o : T1 = 3 * q + 3 := by simp [T1, he]
          rw [← hT1o] at hsp
          have haqd : a + (q : ℤ) + 1 + q = a + d := by omega
          set eR_mid := fun r => (segRun a (a + d) eL2 eR2 r c1 (a + q + 1)).1
          set eL_mid := fun r => (segRun a (a + d) eL2 eR2 r c1 (a + q)).2.2
          have hdecoup : ∀ r ≤ T2,
              (∀ i, a ≤ i → i ≤ a + q →
                segRun a (a + d) eL2 eR2 r c1 i = segRun a (a + q) eL2 eR_mid r c1 i) ∧
              (∀ i, a + q + 1 ≤ i → i ≤ a + d →
                segRun a (a + d) eL2 eR2 r c1 i =
                  segRun (a + q + 1) (a + d) eL_mid eR2 r c1 i) := by
            intro r hr
            induction r with
            | zero => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
            | succ r ihr =>
              have hprev := ihr (by omega)
              refine ⟨fun i hi1 hi2 => ?_, fun i hi1 hi2 => ?_⟩
              · simp only [segRun_succ, segStep_def, hi1, hi2, show i ≤ a + d by omega, and_self,
                  ↓reduceIte]
                congr 1; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
                · split_ifs with h
                  · rfl
                  · rw [hprev.1 (i - 1) (by omega) (by omega)]
                · rw [hprev.1 i hi1 hi2]
                · by_cases hiq : i = a + q
                  · subst hiq; simp only [show a + (q : ℤ) ≠ a + d by omega, ↓reduceIte]; rfl
                  · simp only [hiq, show i ≠ a + d by omega, ↓reduceIte,
                      hprev.1 (i + 1) (by omega) (by omega)]
              · simp only [segRun_succ, segStep_def, hi1, hi2, show a ≤ i by omega, and_self,
                  ↓reduceIte]
                congr 1; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
                · by_cases hiq : i = a + q + 1
                  · subst hiq
                    simp only [show a + (q : ℤ) + 1 ≠ a by omega, ↓reduceIte,
                      show a + (q : ℤ) + 1 - 1 = a + q by omega]; rfl
                  · simp only [hiq, show i ≠ a by omega, ↓reduceIte,
                      hprev.2 (i - 1) (by omega) (by omega)]
                · rw [hprev.2 i hi1 hi2]
                · split_ifs with h
                  · rfl
                  · rw [hprev.2 (i + 1) (by omega) (by omega)]
          have hL_all := ihL q hq_lt hq_pos a lk (.singleL .o) eL2 eR_mid c1 T2 hT2_le
            hsp.1 (fun s hs => ⟨(hext2 s hs).1, fun h => False.elim (Bool.false_ne_true h)⟩)
          have hR_all := ih q hq_lt hq_pos (a + q + 1) (.singleL .p) rk eL_mid eR2 c1 T2 hT2_le
            hsp.2.1 (fun s hs => ⟨fun h => False.elim (Bool.false_ne_true h), (hext2 s hs).2⟩)
          rw [haqd] at hR_all
          -- On the seam `(a + q, a + q + 1)` both endpoints pass `.dot` back and forth.
          have hseam : ∀ r ≤ T2, eL_mid r = .dot ∧ eR_mid r = .dot := by
            intro r hr
            induction r with
            | zero => exact ⟨hsp.2.2.1, hsp.2.2.2⟩
            | succ r ihr =>
              have hprev := ihr (by omega)
              have hd1 := hdecoup (r + 1) hr
              have hL_r := (hL_all.2.2.1 (r + 1) hr).2 (by decide)
              have hR_r := (hR_all.2.2.1 (r + 1) hr).1 (by decide)
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                Nat.add_sub_cancel] at hL_r hR_r
              constructor
              · change (segRun a (a + d) eL2 eR2 (r + 1) c1 (a + q)).2.2 = .dot
                rw [hd1.1 (a + q) (by omega) (le_refl _), hL_r, hprev.2]
              · change (segRun a (a + d) eL2 eR2 (r + 1) c1 (a + q + 1)).1 = .dot
                rw [hd1.2 (a + q + 1) (le_refl _) (by omega), hR_r, hprev.1]
          refine ⟨fun t ht hlt => ?_, fun t ht i hi1 hi2 => ?_, fun t ht => ?_,
            fun hTeq i hi1 hi2 => ?_⟩
          · by_cases ht1 : t < T1
            · rw [hgen_p1 t ht1, hwall_p1 t ht1]; exact hp1.1 t (le_of_lt ht1) ht1
            · have hrew : t = T1 + (t - T1) := by omega
              rw [hrew, segRun_add, hgen_p2, hwall_p2]
              have hd0 := hdecoup (t - T1) (by omega)
              rw [hd0.1 (a + 1) (by omega) (by omega), hd0.2 (a + d - 1) (by omega) (by omega)]
              exact ⟨(hL_all.1 (t - T1) (by omega) (by omega)).1,
                (hR_all.1 (t - T1) (by omega) (by omega)).2⟩
          · by_cases ht1 : t < T1
            · exact hp1.2.1 t ht1 i hi1 hi2
            · have hrew : t = T1 + (t - T1) := by omega
              rw [hrew]
              simp only [segRun_add]
              have hd0 := hdecoup (t - T1) (by omega)
              by_cases hiq : i ≤ a + q
              · have hLi := hL_all.2.1 (t - T1) (by omega) i hi1 hiq
                have hinp :
                    (if i = a then extL (T1 + (t - T1))
                      else (segRun a (a + d) eL2 eR2 (t - T1) c1 (i - 1)).2.2,
                     (segRun a (a + d) eL2 eR2 (t - T1) c1 i).2.1,
                     if i = a + d then extR (T1 + (t - T1))
                      else (segRun a (a + d) eL2 eR2 (t - T1) c1 (i + 1)).1) =
                    (if i = a then eL2 (t - T1)
                      else (segRun a (a + q) eL2 eR_mid (t - T1) c1 (i - 1)).2.2,
                     (segRun a (a + q) eL2 eR_mid (t - T1) c1 i).2.1,
                     if i = a + q then eR_mid (t - T1)
                      else (segRun a (a + q) eL2 eR_mid (t - T1) c1 (i + 1)).1) := by
                  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
                  · split_ifs with h
                    · rfl
                    · rw [hd0.1 (i - 1) (by omega) (by omega)]
                  · rw [hd0.1 i hi1 hiq]
                  · by_cases hqeq : i = a + q
                    · subst hqeq
                      simp only [show a + (q : ℤ) ≠ a + d by omega, ↓reduceIte]; rfl
                    · simp only [hqeq, show i ≠ a + d by omega, ↓reduceIte,
                        hd0.1 (i + 1) (by omega) (by omega)]
                rw [hinp, hd0.1 i hi1 hiq]; exact hLi
              · have hRi := hR_all.2.1 (t - T1) (by omega) i (by omega) hi2
                have hinp :
                    (if i = a then extL (T1 + (t - T1))
                      else (segRun a (a + d) eL2 eR2 (t - T1) c1 (i - 1)).2.2,
                     (segRun a (a + d) eL2 eR2 (t - T1) c1 i).2.1,
                     if i = a + d then extR (T1 + (t - T1))
                      else (segRun a (a + d) eL2 eR2 (t - T1) c1 (i + 1)).1) =
                    (if i = a + q + 1 then eL_mid (t - T1)
                      else (segRun (a + q + 1) (a + d) eL_mid eR2 (t - T1) c1 (i - 1)).2.2,
                     (segRun (a + q + 1) (a + d) eL_mid eR2 (t - T1) c1 i).2.1,
                     if i = a + d then eR2 (t - T1)
                      else (segRun (a + q + 1) (a + d) eL_mid eR2 (t - T1) c1 (i + 1)).1) := by
                  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
                  · by_cases hqeq : i = a + q + 1
                    · subst hqeq
                      simp only [show a + (q : ℤ) + 1 ≠ a by omega, ↓reduceIte,
                        show a + (q : ℤ) + 1 - 1 = a + q by omega]; rfl
                    · simp only [hqeq, show i ≠ a by omega, ↓reduceIte,
                        hd0.2 (i - 1) (by omega) (by omega)]
                  · rw [hd0.2 i (by omega) hi2]
                  · split_ifs with h
                    · rfl
                    · rw [hd0.2 (i + 1) (by omega) (by omega)]
                rw [hinp, hd0.2 i (by omega) hi2]; exact hRi
          · by_cases ht1 : t ≤ T1
            · exact hp1.2.2.1 t ht1
            · have hrew : t = T1 + (t - T1) := by omega
              rw [hrew, segRun_add]
              have hd0 := hdecoup (t - T1) (by omega)
              refine ⟨fun hnd => ?_, fun hnd => ?_⟩
              · rw [hd0.1 a (le_refl _) (by omega), (hL_all.2.2.1 (t - T1) (by omega)).1 hnd]
                simp only [show t - T1 ≠ 0 by omega, show T1 + (t - T1) ≠ 0 by omega, ↓reduceIte]
                dsimp only [eL2]; congr 1; omega
              · rw [hd0.2 (a + d) (by omega) (le_refl _), (hR_all.2.2.1 (t - T1) (by omega)).2 hnd]
                simp only [show t - T1 ≠ 0 by omega, show T1 + (t - T1) ≠ 0 by omega, ↓reduceIte]
                dsimp only [eR2]; congr 1; omega
          · have hT2eq : T2 = 3 * q := by omega
            have h3d : 3 * d = T1 + T2 := by omega
            rw [h3d, segRun_add]
            have hd0 := hdecoup T2 (le_refl _)
            have hsm := hseam T2 (le_refl _)
            by_cases hiq : i ≤ a + q
            · rw [hd0.1 i hi1 hiq]
              have hLi := hL_all.2.2.2 hT2eq i hi1 hiq
              rw [← hT2eq] at hLi
              refine ⟨hLi.1, hLi.2.1, fun _ => ?_⟩
              by_cases hlt : i < a + q
              · exact hLi.2.2 hlt
              · have hiqe : i = a + q := by omega
                subst hiqe
                rw [← hd0.1 (a + q) hi1 hiq]; exact hsm.1
            · rw [hd0.2 i (by omega) hi2]
              have hRi := hR_all.2.2.2 hT2eq i (by omega) hi2
              rw [← hT2eq] at hRi
              refine ⟨hRi.1, fun _ => ?_, hRi.2.2⟩
              by_cases hgt : a + q + 1 < i
              · exact hRi.2.1 hgt
              · have hiqe : i = a + q + 1 := by omega
                subst hiqe
                rw [← hd0.2 (a + q + 1) (by omega) hi2]; exact hsm.2

end Papers.arxiv_2112_11607
