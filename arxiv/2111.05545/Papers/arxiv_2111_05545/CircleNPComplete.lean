module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "Defensive
   Alliances in Graphs", arXiv:2111.05545, https://arxiv.org/abs/2111.05545, DOI:
   https://doi.org/10.1016/j.tcs.2022.06.021. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05545.CircleForbiddenDA

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Section 5 (Part 2): `NP`-Completeness of `Defensive Alliance` on Circle Graphs (Theorem 6)

Formalizes Section 5.1 (`October2021DA.tex`, L1226–1228 and L2212–2301, Figure 6
``) of Ajinkya Gaikwad and Soumen Maity, *"Defensive Alliances in
Graphs"* (`arXiv:2111.05545`), proving **Theorem 6** (``) under standard Lean
axioms: **the `Defensive Alliance` problem restricted to circle graphs is `NP`-complete**.

Given an explicit valid chord-diagram instance `(D, V_□, k)` of `Defensive Alliance^F` with
`1 ≤ k ≤ |D|`, we scale all endpoints of `D` (normalized onto `{1, …, 2 |D|}`) by `S = 4 k + 10`
and, for each forbidden chord `x ∈ V_□` with normalized left endpoint `l_x ≥ 1`, insert around
`S · l_x`:

* one companion chord `x' = (S · l_x - (2 k + 2), S · l_x - 1)` disjoint from all chords of `D`,
* `2 k` pairwise-nested parallel chords
  `V^x_□ = {(S · l_x - (2 k + 1 - t), S · l_x + (2 k - t)) : 0 ≤ t < 2 k}`
  crossing both `x` and `x'` and no other chord in the entire diagram,

and set `k' = k` (`L2218–2220`). Every `x ∈ V_□` and every `x'` has degree at least `2 k'`, so
neither can belong to any defensive alliance `D'` of size at most `k'`; every chord in `V^x_□` has
exact neighborhood `{x, x'}` and is therefore also excluded from `D'`; and restricting to the
remaining non-forbidden chords preserves all neighborhoods identically.
-/

public section

namespace Papers.arxiv_2111_05545

open PaperLib PaperLib.SimpleGraph PaperLib.Computability
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Forbidden-vertex elimination on chord diagrams (`Figure 6`, L2218–2301) -/

/-- Auxiliary chords `x'` followed by `V^x_□` (`2 k` nested parallel chords) inserted around the
scaled left endpoint `S * l` of a forbidden chord `x` (`S = 4 k + 10`, `l ≥ 1`). -/
private def forbidGadgetChords (S k l : ℕ) : List (ℕ × ℕ) :=
  (S * l - (2 * k + 2), S * l - 1) ::
    ((List.range (2 * k)).map fun t ↦ (S * l - (2 * k + 1 - t), S * l + (2 * k - t)))

/-- Chord diagram obtained from a `{1, …, 2 m}`-normalized diagram `N` by attaching
`forbidGadgetChords (4 k + 10) k l_i` to each forbidden chord index `i < |N|` with `i ∈ fb`. -/
def eliminateForbiddenDiagram (N : ChordDiagram) (fb : List ℕ) (k : ℕ) : ChordDiagram :=
  let S := 4 * k + 10
  let active := (List.range N.chords.length).filter fun i ↦ decide (i ∈ fb)
  ⟨(N.chords.map fun c ↦ (S * c.1, S * c.2)) ++
   (active.flatMap fun i ↦ forbidGadgetChords S k (N.chords.getD i (0, 0)).1)⟩

private lemma isValid_of_scaled_windows {D' : ChordDiagram} {m actLen k : ℕ} (hk : 1 ≤ k)
    {hm_le : m ≤ D'.chords.length}
    (baseC : Fin m → ℕ × ℕ) (lAct : Fin actLen → ℕ)
    (xpIdx : Fin actLen → Fin D'.chords.length)
    (vzIdx : Fin actLen → Fin (2 * k) → Fin D'.chords.length)
    (hltB : ∀ i, (baseC i).1 < (baseC i).2)
    (hllB : ∀ i j, (baseC i).1 = (baseC j).1 → i = j)
    (hrrB : ∀ i j, (baseC i).2 = (baseC j).2 → i = j)
    (hlrB : ∀ i j, (baseC i).1 ≠ (baseC j).2)
    (hlAct_pos : ∀ q, 1 ≤ lAct q)
    (hlAct_inj : ∀ q1 q2, lAct q1 = lAct q2 → q1 = q2)
    (hdecode : ∀ w : Fin D'.chords.length,
      (∃ i : Fin m, w = ⟨i.1, Nat.lt_of_lt_of_le i.2 hm_le⟩) ∨
      (∃ q : Fin actLen, w = xpIdx q) ∨
      (∃ (q : Fin actLen) (t : Fin (2 * k)), w = vzIdx q t))
    (hget_base : ∀ i : Fin m,
      D'.chords[i.1]'(Nat.lt_of_lt_of_le i.2 hm_le) =
        ((4 * k + 10) * (baseC i).1, (4 * k + 10) * (baseC i).2))
    (hget_xp : ∀ q : Fin actLen,
      D'.chords[(xpIdx q).1] =
        ((4 * k + 10) * lAct q - (2 * k + 2), (4 * k + 10) * lAct q - 1))
    (hget_vz : ∀ (q : Fin actLen) (t : Fin (2 * k)),
      D'.chords[(vzIdx q t).1] =
        ((4 * k + 10) * lAct q - (2 * k + 1 - t.1), (4 * k + 10) * lAct q + (2 * k - t.1))) :
    D'.WellFormed := by
  have hSl (q : Fin actLen) : 4 * k + 10 ≤ (4 * k + 10) * lAct q := by
    simpa using Nat.mul_le_mul_left (4 * k + 10) (hlAct_pos q)
  have hgap {a b : ℕ} (hab : a < b) :
      (4 * k + 10) * a + (2 * k + 3) < (4 * k + 10) * b - (2 * k + 3) := by
    have : (4 * k + 10) * (a + 1) ≤ (4 * k + 10) * b := Nat.mul_le_mul_left _ hab
    rw [Nat.mul_add, Nat.mul_one] at this; omega
  have hnot_mult {d l : ℕ} (hl : 1 ≤ l) (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * k + 2) (r : ℕ) :
      (4 * k + 10) * l - d ≠ (4 * k + 10) * r ∧ (4 * k + 10) * l + d ≠ (4 * k + 10) * r := by
    constructor <;> intro he
    · have hmod := congrArg (· % (4 * k + 10)) he
      have hrew : (4 * k + 10) * l - d = (4 * k + 10) * (l - 1) + ((4 * k + 10) - d) := by
        have : l = (l - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.mul_add, Nat.mul_one]
        omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), Nat.mul_mod_right] at hmod; omega
    · have hmod := congrArg (· % (4 * k + 10)) he
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), Nat.mul_mod_right] at hmod; omega
  have hsame_q {q1 q2 : Fin actLen} {e : ℕ}
      (h1a : (4 * k + 10) * lAct q1 - (2 * k + 2) ≤ e)
      (h1b : e ≤ (4 * k + 10) * lAct q1 + 2 * k)
      (h2a : (4 * k + 10) * lAct q2 - (2 * k + 2) ≤ e)
      (h2b : e ≤ (4 * k + 10) * lAct q2 + 2 * k) : q1 = q2 := by
    by_contra hne
    have hl : lAct q2 ≠ lAct q1 := fun h ↦ hne (hlAct_inj q2 q1 h).symm
    rcases lt_or_gt_of_ne hl with hlt | hgt
    · have := hgap hlt; omega
    · have := hgap hgt; omega
  refine ChordDiagram.isValid_of_inj
    (fun w ↦ by
      rcases hdecode w with ⟨i, rfl⟩ | ⟨q, rfl⟩ | ⟨q, t, rfl⟩
      · rw [hget_base i]; exact Nat.mul_lt_mul_of_pos_left (hltB i) (by omega)
      · rw [hget_xp q]; have := hSl q; omega
      · rw [hget_vz q t]; have := hSl q; have := t.2; omega)
    (fun a b he ↦ by
      rcases hdecode a with ⟨i, rfl⟩ | ⟨q1, rfl⟩ | ⟨q1, t1, rfl⟩ <;>
      rcases hdecode b with ⟨j, rfl⟩ | ⟨q2, rfl⟩ | ⟨q2, t2, rfl⟩
      · rw [hget_base i, hget_base j] at he
        cases hllB i j (Nat.eq_of_mul_eq_mul_left (by omega) he); rfl
      · rw [hget_base i, hget_xp q2] at he
        exact ((hnot_mult (hlAct_pos q2) (by omega) (by omega) _).1 he.symm).elim
      · rw [hget_base i, hget_vz q2 t2] at he; have := t2.2
        exact ((hnot_mult (hlAct_pos q2) (by omega) (by omega) _).1 he.symm).elim
      · rw [hget_xp q1, hget_base j] at he
        exact ((hnot_mult (hlAct_pos q1) (by omega) (by omega) _).1 he).elim
      · rw [hget_xp q1, hget_xp q2] at he; dsimp only at he
        have := hSl q1; have := hSl q2
        cases hsame_q (q1 := q1) (q2 := q2) (e := (4 * k + 10) * lAct q1 - (2 * k + 2))
          le_rfl (by omega) (by omega) (by omega); rfl
      · rw [hget_xp q1, hget_vz q2 t2] at he; dsimp only at he
        have := t2.2; have := hSl q1
        cases hsame_q (q1 := q1) (q2 := q2) (e := (4 * k + 10) * lAct q1 - (2 * k + 2))
          le_rfl (by omega) (by omega) (by omega); omega
      · rw [hget_vz q1 t1, hget_base j] at he; have := t1.2
        exact ((hnot_mult (hlAct_pos q1) (by omega) (by omega) _).1 he).elim
      · rw [hget_vz q1 t1, hget_xp q2] at he; dsimp only at he
        have := t1.2; have := hSl q2
        cases hsame_q (q1 := q1) (q2 := q2) (e := (4 * k + 10) * lAct q2 - (2 * k + 2))
          (by omega) (by omega) le_rfl (by omega); omega
      · rw [hget_vz q1 t1, hget_vz q2 t2] at he; dsimp only at he
        have := t1.2; have := t2.2; have := hSl q1
        cases hsame_q (q1 := q1) (q2 := q2) (e := (4 * k + 10) * lAct q1 - (2 * k + 1 - t1.1))
          (by omega) (by omega) (by omega) (by omega)
        cases Fin.ext (show t1.1 = t2.1 by omega); rfl)
    (fun a b he ↦ by
      rcases hdecode a with ⟨i, rfl⟩ | ⟨q1, rfl⟩ | ⟨q1, t1, rfl⟩ <;>
      rcases hdecode b with ⟨j, rfl⟩ | ⟨q2, rfl⟩ | ⟨q2, t2, rfl⟩
      · rw [hget_base i, hget_base j] at he
        cases hrrB i j (Nat.eq_of_mul_eq_mul_left (by omega) he); rfl
      · rw [hget_base i, hget_xp q2] at he
        exact ((hnot_mult (hlAct_pos q2) (by omega) (by omega) _).1 he.symm).elim
      · rw [hget_base i, hget_vz q2 t2] at he; have := t2.2
        exact ((hnot_mult (hlAct_pos q2) (by omega) (by omega) _).2 he.symm).elim
      · rw [hget_xp q1, hget_base j] at he
        exact ((hnot_mult (hlAct_pos q1) (by omega) (by omega) _).1 he).elim
      · rw [hget_xp q1, hget_xp q2] at he; dsimp only at he
        have := hSl q1
        cases hsame_q (q1 := q1) (q2 := q2) (e := (4 * k + 10) * lAct q1 - 1)
          (by omega) (by omega) (by omega) (by omega); rfl
      · rw [hget_xp q1, hget_vz q2 t2] at he; dsimp only at he
        have := t2.2; have := hSl q1
        cases hsame_q (q1 := q1) (q2 := q2) (e := (4 * k + 10) * lAct q1 - 1)
          (by omega) (by omega) (by omega) (by omega); omega
      · rw [hget_vz q1 t1, hget_base j] at he; have := t1.2
        exact ((hnot_mult (hlAct_pos q1) (by omega) (by omega) _).2 he).elim
      · rw [hget_vz q1 t1, hget_xp q2] at he; dsimp only at he
        have := t1.2; have := hSl q2
        cases hsame_q (q1 := q1) (q2 := q2) (e := (4 * k + 10) * lAct q2 - 1)
          (by omega) (by omega) (by omega) (by omega); omega
      · rw [hget_vz q1 t1, hget_vz q2 t2] at he; dsimp only at he
        have := t1.2; have := t2.2
        cases hsame_q (q1 := q1) (q2 := q2) (e := (4 * k + 10) * lAct q1 + (2 * k - t1.1))
          (by omega) (by omega) (by omega) (by omega)
        cases Fin.ext (show t1.1 = t2.1 by omega); rfl)
    (fun a b he ↦ by
      rcases hdecode a with ⟨i, rfl⟩ | ⟨q1, rfl⟩ | ⟨q1, t1, rfl⟩ <;>
      rcases hdecode b with ⟨j, rfl⟩ | ⟨q2, rfl⟩ | ⟨q2, t2, rfl⟩
      · rw [hget_base i, hget_base j] at he
        exact hlrB i j (Nat.eq_of_mul_eq_mul_left (by omega) he)
      · rw [hget_base i, hget_xp q2] at he
        exact (hnot_mult (hlAct_pos q2) (by omega) (by omega) _).1 he.symm
      · rw [hget_base i, hget_vz q2 t2] at he; have := t2.2
        exact (hnot_mult (hlAct_pos q2) (by omega) (by omega) _).2 he.symm
      · rw [hget_xp q1, hget_base j] at he
        exact (hnot_mult (hlAct_pos q1) (by omega) (by omega) _).1 he
      · rw [hget_xp q1, hget_xp q2] at he; dsimp only at he
        have := hSl q1
        cases hsame_q (q1 := q1) (q2 := q2) (e := (4 * k + 10) * lAct q1 - (2 * k + 2))
          le_rfl (by omega) (by omega) (by omega); omega
      · rw [hget_xp q1, hget_vz q2 t2] at he; dsimp only at he
        have := t2.2; have := hSl q1
        cases hsame_q (q1 := q1) (q2 := q2) (e := (4 * k + 10) * lAct q1 - (2 * k + 2))
          le_rfl (by omega) (by omega) (by omega); omega
      · rw [hget_vz q1 t1, hget_base j] at he; have := t1.2
        exact (hnot_mult (hlAct_pos q1) (by omega) (by omega) _).1 he
      · rw [hget_vz q1 t1, hget_xp q2] at he; dsimp only at he
        have := t1.2; have := hSl q2
        cases hsame_q (q1 := q1) (q2 := q2) (e := (4 * k + 10) * lAct q2 - 1)
          (by omega) (by omega) (by omega) (by omega); omega
      · rw [hget_vz q1 t1, hget_vz q2 t2] at he; dsimp only at he
        have := t1.2; have := t2.2; have := hSl q1
        cases hsame_q (q1 := q1) (q2 := q2) (e := (4 * k + 10) * lAct q1 - (2 * k + 1 - t1.1))
          (by omega) (by omega) (by omega) (by omega); omega)

private lemma adj_of_scaled_windows {D' : ChordDiagram} {m actLen k : ℕ} (hk : 1 ≤ k)
    (hm_le : m ≤ D'.chords.length)
    (baseC : Fin m → ℕ × ℕ) (lAct : Fin actLen → ℕ) (actFin : Fin actLen → Fin m)
    (xpIdx : Fin actLen → Fin D'.chords.length)
    (vzIdx : Fin actLen → Fin (2 * k) → Fin D'.chords.length)
    (hltB : ∀ i, (baseC i).1 < (baseC i).2)
    (hllB : ∀ i j, (baseC i).1 = (baseC j).1 → i = j)
    (hlrB : ∀ i j, (baseC i).1 ≠ (baseC j).2)
    (hlAct_eq : ∀ q, lAct q = (baseC (actFin q)).1)
    (hlAct_pos : ∀ q, 1 ≤ lAct q)
    (hlAct_inj : ∀ q1 q2, lAct q1 = lAct q2 → q1 = q2)
    (hxp_val : ∀ q, (xpIdx q).1 = m + q.1 * (2 * k + 1))
    (hvz_val : ∀ q t, (vzIdx q t).1 = m + (q.1 * (2 * k + 1) + (t.1 + 1)))
    (hdecode : ∀ w : Fin D'.chords.length,
      (∃ i : Fin m, w = ⟨i.1, Nat.lt_of_lt_of_le i.2 hm_le⟩) ∨
      (∃ q : Fin actLen, w = xpIdx q) ∨
      (∃ (q : Fin actLen) (t : Fin (2 * k)), w = vzIdx q t))
    (hget_base : ∀ i : Fin m,
      D'.chords[i.1]'(Nat.lt_of_lt_of_le i.2 hm_le) =
        ((4 * k + 10) * (baseC i).1, (4 * k + 10) * (baseC i).2))
    (hget_xp : ∀ q : Fin actLen,
      D'.chords[(xpIdx q).1] =
        ((4 * k + 10) * lAct q - (2 * k + 2), (4 * k + 10) * lAct q - 1))
    (hget_vz : ∀ (q : Fin actLen) (t : Fin (2 * k)),
      D'.chords[(vzIdx q t).1] =
        ((4 * k + 10) * lAct q - (2 * k + 1 - t.1), (4 * k + 10) * lAct q + (2 * k - t.1))) :
    (∀ (q : Fin actLen) (t : Fin (2 * k)) (w : Fin D'.chords.length),
      D'.toSimpleGraph.Adj (vzIdx q t) w ↔
        w = ⟨(actFin q).1, Nat.lt_of_lt_of_le (actFin q).2 hm_le⟩ ∨ w = xpIdx q) ∧
    (∀ (q : Fin actLen) (w : Fin D'.chords.length),
      D'.toSimpleGraph.Adj (xpIdx q) w ↔ ∃ t : Fin (2 * k), w = vzIdx q t) := by
  have hSl (q : Fin actLen) : 4 * k + 10 ≤ (4 * k + 10) * lAct q := by
    simpa using Nat.mul_le_mul_left (4 * k + 10) (hlAct_pos q)
  have hgap {a b : ℕ} (hab : a < b) :
      (4 * k + 10) * a + (2 * k + 3) < (4 * k + 10) * b - (2 * k + 3) := by
    have : (4 * k + 10) * (a + 1) ≤ (4 * k + 10) * b := Nat.mul_le_mul_left _ hab
    rw [Nat.mul_add, Nat.mul_one] at this; omega
  have hwin_no_cross {L a b c d : ℕ}
      (ha : (4 * k + 10) * L - (2 * k + 2) ≤ a) (hab : a < b)
      (hb : b ≤ (4 * k + 10) * L + 2 * k) (hcd : c < d)
      (hc : c < (4 * k + 10) * L - (2 * k + 2) ∨ (4 * k + 10) * L + 2 * k < c)
      (hd : d < (4 * k + 10) * L - (2 * k + 2) ∨ (4 * k + 10) * L + 2 * k < d) :
      chordsCross (a, b) (c, d) = false := by
    apply Bool.eq_false_iff.mpr; intro h; rw [chordsCross_eq_true_iff] at h; omega
  have hbase_outside {q : Fin actLen} {j : Fin m} (hij : actFin q ≠ j) :
      ((4 * k + 10) * (baseC j).1 < (4 * k + 10) * lAct q - (2 * k + 2) ∨
        (4 * k + 10) * lAct q + 2 * k < (4 * k + 10) * (baseC j).1) ∧
      ((4 * k + 10) * (baseC j).2 < (4 * k + 10) * lAct q - (2 * k + 2) ∨
        (4 * k + 10) * lAct q + 2 * k < (4 * k + 10) * (baseC j).2) := by
    have h1 : (baseC j).1 ≠ lAct q := fun h ↦ by
      rw [hlAct_eq q] at h; exact hij (hllB j (actFin q) h).symm
    have h2 : (baseC j).2 ≠ lAct q := fun h ↦ by
      rw [hlAct_eq q] at h; exact hlrB (actFin q) j h.symm
    exact ⟨(lt_or_gt_of_ne h1).imp (fun h ↦ by have := hgap h; omega)
        (fun h ↦ by have := hgap h; omega),
      (lt_or_gt_of_ne h2).imp (fun h ↦ by have := hgap h; omega)
        (fun h ↦ by have := hgap h; omega)⟩
  have haux_outside {q1 q2 : Fin actLen} (hne : q1 ≠ q2) {e : ℕ}
      (he1 : (4 * k + 10) * lAct q2 - (2 * k + 2) ≤ e)
      (he2 : e ≤ (4 * k + 10) * lAct q2 + 2 * k) :
      e < (4 * k + 10) * lAct q1 - (2 * k + 2) ∨ (4 * k + 10) * lAct q1 + 2 * k < e := by
    have hl : lAct q2 ≠ lAct q1 := fun h ↦ hne (hlAct_inj q2 q1 h).symm
    exact (lt_or_gt_of_ne hl).imp (fun h ↦ by have := hgap h; omega)
      (fun h ↦ by have := hgap h; omega)
  have hdiv_mod_ne (a b r : ℕ) (hr : r < 2 * k) :
      a * (2 * k + 1) + (r + 1) ≠ b * (2 * k + 1) := fun he ↦ by
    rcases lt_or_ge a b with hlt | hge
    · have := Nat.mul_le_mul_right (2 * k + 1) hlt
      rw [Nat.succ_mul] at this; omega
    · have := Nat.mul_le_mul_right (2 * k + 1) hge; omega
  have hadj_vz (q : Fin actLen) (t : Fin (2 * k)) (w : Fin D'.chords.length) :
      D'.toSimpleGraph.Adj (vzIdx q t) w ↔
        w = ⟨(actFin q).1, Nat.lt_of_lt_of_le (actFin q).2 hm_le⟩ ∨ w = xpIdx q := by
    change chordsCross D'.chords[(vzIdx q t).1] D'.chords[w.1] = true ↔ _
    rw [hget_vz q t]
    have hsl := hSl q; have ht := t.2
    rcases hdecode w with ⟨j, rfl⟩ | ⟨q2, rfl⟩ | ⟨q2, t2, rfl⟩
    · rw [hget_base j]
      by_cases hj : j = actFin q
      · subst hj
        simp only [true_or, iff_true, chordsCross_eq_true_iff]; left
        have hl_eq : (baseC (actFin q)).1 = lAct q := (hlAct_eq q).symm
        have hlr' : (4 * k + 10) * (lAct q + 1) ≤ (4 * k + 10) * (baseC (actFin q)).2 :=
          hl_eq ▸ Nat.mul_le_mul_left (4 * k + 10) (hltB (actFin q))
        rw [hl_eq]
        rw [Nat.mul_add, Nat.mul_one] at hlr'; omega
      · have hne1 : (⟨j.1, Nat.lt_of_lt_of_le j.2 hm_le⟩ : Fin _) ≠
            ⟨(actFin q).1, Nat.lt_of_lt_of_le (actFin q).2 hm_le⟩ :=
          Fin.ne_of_val_ne fun h ↦ hj (Fin.ext h)
        have hne2 : (⟨j.1, Nat.lt_of_lt_of_le j.2 hm_le⟩ : Fin _) ≠ xpIdx q :=
          Fin.ne_of_val_ne (by dsimp only; rw [hxp_val q]; have := j.2; omega)
        simp only [hne1, hne2, or_self, iff_false]
        obtain ⟨hc, hd⟩ := hbase_outside (Ne.symm hj)
        rw [hwin_no_cross (L := lAct q) (by omega) (by omega) (by omega)
          (Nat.mul_lt_mul_of_pos_left (hltB j) (by omega)) hc hd]
        exact Bool.false_ne_true
    · rw [hget_xp q2]
      by_cases hq : q2 = q
      · subst hq
        simp only [or_true, iff_true, chordsCross_eq_true_iff]; right; omega
      · have hne1 : xpIdx q2 ≠ ⟨(actFin q).1, Nat.lt_of_lt_of_le (actFin q).2 hm_le⟩ :=
          Fin.ne_of_val_ne (by dsimp only; rw [hxp_val q2]; have := (actFin q).2; omega)
        have hne2 : xpIdx q2 ≠ xpIdx q := fun h ↦ by
          have hv : (xpIdx q2).1 = (xpIdx q).1 := congrArg Fin.val h
          rw [hxp_val q2, hxp_val q] at hv
          exact hq (Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel hv)))
        simp only [hne1, hne2, or_self, iff_false]
        have hsl2 := hSl q2
        rw [hwin_no_cross (L := lAct q) (by omega) (by omega) (by omega) (by omega)
          (haux_outside (Ne.symm hq) le_rfl (by omega))
          (haux_outside (Ne.symm hq) (by omega) (by omega))]
        exact Bool.false_ne_true
    · rw [hget_vz q2 t2]
      have hne1 : vzIdx q2 t2 ≠ ⟨(actFin q).1, Nat.lt_of_lt_of_le (actFin q).2 hm_le⟩ :=
        Fin.ne_of_val_ne (by dsimp only; rw [hvz_val q2 t2]; have := (actFin q).2; omega)
      have hne2 : vzIdx q2 t2 ≠ xpIdx q := fun h ↦ by
        have hv : (vzIdx q2 t2).1 = (xpIdx q).1 := congrArg Fin.val h
        rw [hvz_val q2 t2, hxp_val q] at hv
        exact hdiv_mod_ne q2.1 q.1 t2.1 t2.2 (Nat.add_left_cancel hv)
      simp only [hne1, hne2, or_self, iff_false]
      by_cases hq : q2 = q
      · subst hq; rw [chordsCross_eq_true_iff]; have := t2.2; omega
      · have hsl2 := hSl q2; have := t2.2
        rw [hwin_no_cross (L := lAct q) (by omega) (by omega) (by omega) (by omega)
          (haux_outside (Ne.symm hq) (by omega) (by omega))
          (haux_outside (Ne.symm hq) (by omega) (by omega))]
        exact Bool.false_ne_true
  refine ⟨hadj_vz, fun q w ↦ ?_⟩
  have hsl := hSl q
  rcases hdecode w with ⟨j, rfl⟩ | ⟨q2, rfl⟩ | ⟨q2, t2, rfl⟩
  · have hno : ¬ ∃ t : Fin (2 * k),
        (⟨j.1, Nat.lt_of_lt_of_le j.2 hm_le⟩ : Fin _) = vzIdx q t := by
      rintro ⟨t, he⟩
      have hv : j.1 = (vzIdx q t).1 := congrArg Fin.val he
      rw [hvz_val q t] at hv; have := j.2; omega
    simp only [hno, iff_false]
    change ¬ (chordsCross D'.chords[(xpIdx q).1] D'.chords[j.1] = true)
    rw [hget_xp q, hget_base j]
    by_cases hj : j = actFin q
    · subst hj; rw [chordsCross_eq_true_iff]
      have hl_eq : (baseC (actFin q)).1 = lAct q := (hlAct_eq q).symm
      have := Nat.mul_lt_mul_of_pos_left (hltB (actFin q)) (show 0 < 4 * k + 10 by omega)
      rw [hl_eq] at this ⊢; omega
    · obtain ⟨hc, hd⟩ := hbase_outside (Ne.symm hj)
      rw [hwin_no_cross (L := lAct q) le_rfl (by omega) (by omega)
        (Nat.mul_lt_mul_of_pos_left (hltB j) (by omega)) hc hd]
      exact Bool.false_ne_true
  · have hno : ¬ ∃ t : Fin (2 * k), xpIdx q2 = vzIdx q t := by
      rintro ⟨t, he⟩
      have hv : (xpIdx q2).1 = (vzIdx q t).1 := congrArg Fin.val he
      rw [hxp_val q2, hvz_val q t] at hv
      exact hdiv_mod_ne q.1 q2.1 t.1 t.2 (Nat.add_left_cancel hv).symm
    simp only [hno, iff_false]
    change ¬ (chordsCross D'.chords[(xpIdx q).1] D'.chords[(xpIdx q2).1] = true)
    rw [hget_xp q, hget_xp q2]
    by_cases hq : q2 = q
    · subst hq; simp
    · have hsl2 := hSl q2
      rw [hwin_no_cross (L := lAct q) le_rfl (by omega) (by omega) (by omega)
        (haux_outside (Ne.symm hq) le_rfl (by omega))
        (haux_outside (Ne.symm hq) (by omega) (by omega))]
      exact Bool.false_ne_true
  · rw [SimpleGraph.adj_comm, hadj_vz q2 t2]
    have hne1 : xpIdx q ≠ ⟨(actFin q2).1, Nat.lt_of_lt_of_le (actFin q2).2 hm_le⟩ :=
      Fin.ne_of_val_ne (by dsimp only; rw [hxp_val q]; have := (actFin q2).2; omega)
    simp only [hne1, false_or]
    constructor
    · intro he
      have hv : (xpIdx q).1 = (xpIdx q2).1 := congrArg Fin.val he
      rw [hxp_val q, hxp_val q2] at hv
      have hq : q = q2 := Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel hv))
      subst hq; exact ⟨t2, rfl⟩
    · rintro ⟨t, he⟩
      have hv : (vzIdx q2 t2).1 = (vzIdx q t).1 := congrArg Fin.val he
      rw [hvz_val q2 t2, hvz_val q t] at hv
      have hq : q2 = q := Fin.ext (by
        have h1 := congrArg (· / (2 * k + 1)) (Nat.add_left_cancel hv)
        have hd (a b : ℕ) (hb : b < 2 * k + 1) :
            (a * (2 * k + 1) + b) / (2 * k + 1) = a := by
          rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_zero_iff.mpr (.inr hb), add_zero]
        rwa [hd q2.1 _ (by have := t2.2; omega), hd q.1 _ (by have := t.2; omega)] at h1)
      subst hq; rfl

private lemma eliminateForbiddenDiagram_spec {N : ChordDiagram} (hN : N.WellFormed)
    (hpos : ∀ i : Fin N.chords.length, 1 ≤ (N.chords[i.1]).1)
    (fb : List ℕ) {k : ℕ} (hk : 1 ≤ k) :
    let D' := eliminateForbiddenDiagram N fb k
    D'.WellFormed ∧
    ((∃ R' : Set (Fin D'.chords.length),
        IsDefensiveAlliance D'.toSimpleGraph R' ∧ R'.ncard ≤ k) ↔
     (∃ R : Set (Fin N.chords.length),
        IsDefensiveAlliance N.toSimpleGraph R ∧ R.ncard ≤ k ∧ ∀ i ∈ R, i.1 ∉ fb)) := by
  intro D'
  set m := N.chords.length
  let active := (List.range m).filter fun i ↦ decide (i ∈ fb)
  let baseL := N.chords.map fun c ↦ ((4 * k + 10) * c.1, (4 * k + 10) * c.2)
  let auxL := active.flatMap fun i ↦ forbidGadgetChords (4 * k + 10) k (N.chords.getD i (0, 0)).1
  have hD'_chords : D'.chords = baseL ++ auxL := rfl
  have hbase_len : baseL.length = m := List.length_map _
  have hm_le : m ≤ D'.chords.length := by
    rw [hD'_chords, List.length_append, hbase_len]; omega
  -- Distinctness of endpoints in `N`
  have hgetE (i : Fin m) :
      N.endpoints[2 * i.1]'(by rw [endpoints_length]; omega) = (N.chords[i.1]).1 ∧
      N.endpoints[2 * i.1 + 1]'(by rw [endpoints_length]; omega) = (N.chords[i.1]).2 := by
    suffices ∀ (L : List (ℕ × ℕ)) (k : ℕ) (hk : k < L.length)
        (h1 : 2 * k < (L.flatMap fun c ↦ [c.1, c.2]).length)
        (h2 : 2 * k + 1 < (L.flatMap fun c ↦ [c.1, c.2]).length),
        (L.flatMap fun c ↦ [c.1, c.2])[2 * k]'h1 = L[k].1 ∧
        (L.flatMap fun c ↦ [c.1, c.2])[2 * k + 1]'h2 = L[k].2 from this N.chords i.1 i.2 _ _
    intro L; induction L with
    | nil => intro k hk; exact absurd hk (Nat.not_lt_zero k)
    | cons hd tl ih =>
        intro k hk h1 h2; rcases k with _ | r
        · exact ⟨rfl, rfl⟩
        · have hk' : r < tl.length := Nat.lt_of_succ_lt_succ hk
          have h1' : 2 * r < (tl.flatMap fun c ↦ [c.1, c.2]).length := by
            rw [List.flatMap_cons, List.length_append] at h1
            simp only [List.length_cons, List.length_nil] at h1; omega
          have h2' : 2 * r + 1 < (tl.flatMap fun c ↦ [c.1, c.2]).length := by
            rw [List.flatMap_cons, List.length_append] at h2
            simp only [List.length_cons, List.length_nil] at h2; omega
          obtain ⟨ih1, ih2⟩ := ih r hk' h1' h2'
          refine ⟨?_, ?_⟩
          · change (hd.1 :: hd.2 :: tl.flatMap fun c ↦ [c.1, c.2])[2 * r + 1 + 1] = (tl[r]'hk').1
            simpa only [List.getElem_cons_succ] using ih1
          · change (hd.1 :: hd.2 :: tl.flatMap fun c ↦ [c.1, c.2])[2 * r + 1 + 1 + 1] =
              (tl[r]'hk').2
            simpa only [List.getElem_cons_succ] using ih2
  have hinjE := List.nodup_iff_injective_getElem.mp hN.2
  have hll (i j : Fin m) (h : (N.chords[i.1]).1 = (N.chords[j.1]).1) : i = j := by
    rw [← (hgetE i).1, ← (hgetE j).1] at h
    have he := @hinjE ⟨2 * i.1, by rw [endpoints_length]; omega⟩
      ⟨2 * j.1, by rw [endpoints_length]; omega⟩ h
    have := congrArg Fin.val he; dsimp only at this; exact Fin.ext (by omega)
  have hrr (i j : Fin m) (h : (N.chords[i.1]).2 = (N.chords[j.1]).2) : i = j := by
    rw [← (hgetE i).2, ← (hgetE j).2] at h
    have he := @hinjE ⟨2 * i.1 + 1, by rw [endpoints_length]; omega⟩
      ⟨2 * j.1 + 1, by rw [endpoints_length]; omega⟩ h
    have := congrArg Fin.val he; dsimp only at this; exact Fin.ext (by omega)
  have hlr (i j : Fin m) : (N.chords[i.1]).1 ≠ (N.chords[j.1]).2 := fun h ↦ by
    rw [← (hgetE i).1, ← (hgetE j).2] at h
    have he := @hinjE ⟨2 * i.1, by rw [endpoints_length]; omega⟩
      ⟨2 * j.1 + 1, by rw [endpoints_length]; omega⟩ h
    have := congrArg Fin.val he; dsimp only at this; omega
  have hltN (i : Fin m) : (N.chords[i.1]).1 < (N.chords[i.1]).2 :=
    hN.1 _ (List.getElem_mem i.2)
  have hgap {a b : ℕ} (hab : a < b) :
      (4 * k + 10) * a + (2 * k + 3) < (4 * k + 10) * b - (2 * k + 3) := by
    have : (4 * k + 10) * (a + 1) ≤ (4 * k + 10) * b := Nat.mul_le_mul_left _ hab
    rw [Nat.mul_add, Nat.mul_one] at this; omega
  have hget_base (i : Fin m) :
      D'.chords[i.1]'(Nat.lt_of_lt_of_le i.2 hm_le) =
        ((4 * k + 10) * (N.chords[i.1]).1, (4 * k + 10) * (N.chords[i.1]).2) := by
    simp only [hD'_chords]
    rw [List.getElem_append_left (by rw [hbase_len]; exact i.2)]; simp [baseL]
  have hlenD' : D'.chords.length = m + active.length * (2 * k + 1) := by
    rw [hD'_chords, List.length_append, hbase_len]
    dsimp only [auxL, forbidGadgetChords]; rw [List.length_flatMap]; simp
  have hget_flat (L : List ℕ) (f : ℕ → List (ℕ × ℕ)) (hf : ∀ i, (f i).length = 2 * k + 1)
      (q r : ℕ) (hq : q < L.length) (hr : r < 2 * k + 1) :
      (L.flatMap f)[q * (2 * k + 1) + r]'(by
        rw [List.length_flatMap]
        simp only [hf, List.map_const', List.sum_replicate, smul_eq_mul]
        have : (q + 1) * (2 * k + 1) ≤ L.length * (2 * k + 1) :=
          Nat.mul_le_mul_right _ hq
        rw [Nat.add_mul, Nat.one_mul] at this; omega) = (f L[q])[r]'(by rw [hf]; exact hr) := by
    induction L generalizing q with
    | nil => simp at hq
    | cons a tl ih =>
        rcases q with _ | q
        · simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
          rw [List.getElem_append_left (by rw [hf]; exact hr)]
        · simp only [List.flatMap_cons, List.getElem_cons_succ]
          have hrew : (q + 1) * (2 * k + 1) + r = (2 * k + 1) + (q * (2 * k + 1) + r) := by ring
          simp only [hrew]
          rw [List.getElem_append_right (by rw [hf]; omega)]
          simp only [hf, Nat.add_sub_cancel_left]
          exact ih q (Nat.lt_of_succ_lt_succ hq)
  have hact_mem (q : Fin active.length) : active[q.1] < m ∧ active[q.1] ∈ fb := by
    have hm : active[q.1] ∈ (List.range m).filter (fun i ↦ decide (i ∈ fb)) := List.getElem_mem q.2
    simpa only [List.mem_filter, List.mem_range, decide_eq_true_eq] using hm
  have hact_nd : active.Nodup := List.nodup_range.filter _
  obtain ⟨lAct, hlAct⟩ : ∃ f : Fin active.length → ℕ,
      ∀ q, f q = (N.chords[active[q.1]]'(hact_mem q).1).1 := ⟨_, fun _ ↦ rfl⟩
  have hlAct_pos (q : Fin active.length) : 1 ≤ lAct q := by
    rw [hlAct]; exact hpos ⟨active[q.1], (hact_mem q).1⟩
  have hlAct_Sl (q : Fin active.length) : 4 * k + 10 ≤ (4 * k + 10) * lAct q := by
    simpa using Nat.mul_le_mul_left (4 * k + 10) (hlAct_pos q)
  have hq_ne {q1 q2 : Fin active.length} (hne : q1 ≠ q2) :
      (⟨active[q1.1], (hact_mem q1).1⟩ : Fin m) ≠ ⟨active[q2.1], (hact_mem q2).1⟩ := fun h ↦
    hne (Fin.ext ((List.Nodup.getElem_inj_iff hact_nd).mp (congrArg Fin.val h)))
  have hlAct_inj (q1 q2 : Fin active.length) (h : lAct q1 = lAct q2) : q1 = q2 := by
    by_contra hne
    rw [hlAct, hlAct] at h
    exact hq_ne hne (hll _ _ h)
  -- Exact indexing of auxiliary chords `m + q * (2 k + 1) + r`:
  -- `r = 0` is `x'_i`, `r = t + 1` (`t < 2 k`) is `z_{i, t} ∈ V^{x_i}_□`!
  let xpIdx (q : Fin active.length) : Fin D'.chords.length :=
    ⟨m + (q.1 * (2 * k + 1) + 0), by
      have : (q.1 + 1) * (2 * k + 1) ≤ active.length * (2 * k + 1) :=
        Nat.mul_le_mul_right _ q.2
      rw [Nat.add_mul, Nat.one_mul] at this; omega⟩
  let vzIdx (q : Fin active.length) (t : Fin (2 * k)) : Fin D'.chords.length :=
    ⟨m + (q.1 * (2 * k + 1) + (t.1 + 1)), by
      have : (q.1 + 1) * (2 * k + 1) ≤ active.length * (2 * k + 1) :=
        Nat.mul_le_mul_right _ q.2
      rw [Nat.add_mul, Nat.one_mul] at this; omega⟩
  have hget_xp (q : Fin active.length) :
      D'.chords[(xpIdx q).1] =
        ((4 * k + 10) * lAct q - (2 * k + 2), (4 * k + 10) * lAct q - 1) := by
    rw [hlAct]
    simp only [hD'_chords, xpIdx]
    rw [List.getElem_append_right (by rw [hbase_len]; omega)]
    simp only [hbase_len, Nat.add_sub_cancel_left]
    rw [hget_flat active _ (fun _ ↦ by simp [forbidGadgetChords]) q.1 0 q.2 (by omega)]
    have hlt : active[q.1] < N.chords.length := (hact_mem q).1
    simp [forbidGadgetChords, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  have hget_vz (q : Fin active.length) (t : Fin (2 * k)) :
      D'.chords[(vzIdx q t).1] =
        ((4 * k + 10) * lAct q - (2 * k + 1 - t.1), (4 * k + 10) * lAct q + (2 * k - t.1)) := by
    rw [hlAct]
    simp only [hD'_chords, vzIdx]
    rw [List.getElem_append_right (by rw [hbase_len]; omega)]
    simp only [hbase_len, Nat.add_sub_cancel_left]
    rw [hget_flat active _ (fun _ ↦ by simp [forbidGadgetChords]) q.1 (t.1 + 1) q.2 (by omega)]
    have hlt : active[q.1] < N.chords.length := (hact_mem q).1
    simp [forbidGadgetChords, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  have hdecode (w : Fin D'.chords.length) :
      (∃ i : Fin m, w = ⟨i.1, Nat.lt_of_lt_of_le i.2 hm_le⟩) ∨
      (∃ q : Fin active.length, w = xpIdx q) ∨
      (∃ (q : Fin active.length) (t : Fin (2 * k)), w = vzIdx q t) := by
    by_cases hw : w.1 < m
    · exact .inl ⟨⟨w.1, hw⟩, rfl⟩
    · let d := w.1 - m
      let q : Fin active.length := ⟨d / (2 * k + 1),
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
      let r := d % (2 * k + 1)
      have hr : r < 2 * k + 1 := Nat.mod_lt d (by omega)
      have hdeq : d = q.1 * (2 * k + 1) + r := by
        dsimp only [q, r]
        have := Nat.div_add_mod d (2 * k + 1); rw [mul_comm] at this; exact this.symm
      rcases r with _ | t
      · exact .inr (.inl ⟨q, Fin.ext (by dsimp only [xpIdx]; omega)⟩)
      · exact .inr (.inr ⟨q, ⟨t, by omega⟩, Fin.ext (by dsimp only [vzIdx]; omega)⟩)
  have hval : D'.WellFormed :=
    isValid_of_scaled_windows (hm_le := hm_le) hk (fun i ↦ N.chords[i.1]) lAct xpIdx vzIdx
      hltN hll hrr hlr hlAct_pos hlAct_inj hdecode hget_base hget_xp hget_vz
  -- Exact crossing formulas in `D'`
  have hadj_bb (i j : Fin m) :
      D'.toSimpleGraph.Adj ⟨i.1, Nat.lt_of_lt_of_le i.2 hm_le⟩
        ⟨j.1, Nat.lt_of_lt_of_le j.2 hm_le⟩ ↔ N.toSimpleGraph.Adj i j := by
    change chordsCross D'.chords[i.1] D'.chords[j.1] = true ↔
      chordsCross N.chords[i.1] N.chords[j.1] = true
    rw [hget_base i, hget_base j, chordsCross_eq_true_iff, chordsCross_eq_true_iff]
    simp [Nat.mul_lt_mul_left (show 0 < 4 * k + 10 by omega)]
  obtain ⟨hadj_vz, hadj_xp⟩ :=
    adj_of_scaled_windows hk hm_le (fun i ↦ N.chords[i.1]) lAct
      (fun q ↦ ⟨active[q.1], (hact_mem q).1⟩) xpIdx vzIdx
      hltN hll hlr hlAct hlAct_pos hlAct_inj
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) hdecode hget_base hget_xp hget_vz
  -- Now prove the `Defensive Alliance` equivalence (`L2293–2301`)!
  refine ⟨hval, ?_⟩
  have hvz_inj (q : Fin active.length) : Function.Injective (vzIdx q) := fun a b h ↦ by
    have := congrArg Fin.val h; dsimp only [vzIdx] at this; exact Fin.ext (by omega)
  constructor
  · rintro ⟨R', hDA, hle⟩
    have hdeg_lt {w : Fin D'.chords.length} (hw : w ∈ R') :
        (D'.toSimpleGraph.neighborSet w).ncard < 2 * k :=
      lt_of_lt_of_le (hDA.neighborSet_ncard_lt_two_mul_ncard hw) (by omega)
    have hno_act (q : Fin active.length) :
        (⟨active[q.1], Nat.lt_of_lt_of_le (hact_mem q).1 hm_le⟩ : Fin _) ∉ R' := fun hw ↦ by
      let vq : Fin D'.chords.length := ⟨active[q.1], Nat.lt_of_lt_of_le (hact_mem q).1 hm_le⟩
      have hsub : Set.range (vzIdx q) ⊆ D'.toSimpleGraph.neighborSet vq := by
        rintro _ ⟨t, rfl⟩
        exact ((hadj_vz q t vq).mpr (.inl rfl)).symm
      have hc : (Set.range (vzIdx q)).ncard = 2 * k := by
        rw [Set.ncard_range_of_injective (hvz_inj q), Nat.card_fin]
      exact not_le_of_gt (hdeg_lt hw) (hc ▸ Set.ncard_le_ncard hsub (Set.toFinite _))
    have hno_xp (q : Fin active.length) : xpIdx q ∉ R' := fun hw ↦ by
      have hsub : Set.range (vzIdx q) ⊆ D'.toSimpleGraph.neighborSet (xpIdx q) := by
        rintro _ ⟨t, rfl⟩; exact (hadj_xp q _).mpr ⟨t, rfl⟩
      have hc : (Set.range (vzIdx q)).ncard = 2 * k := by
        rw [Set.ncard_range_of_injective (hvz_inj q), Nat.card_fin]
      exact not_le_of_gt (hdeg_lt hw) (hc ▸ Set.ncard_le_ncard hsub (Set.toFinite _))
    have hno_vz (q : Fin active.length) (t : Fin (2 * k)) : vzIdx q t ∉ R' := fun hw ↦ by
      let u1 : Fin D'.chords.length := ⟨active[q.1], Nat.lt_of_lt_of_le (hact_mem q).1 hm_le⟩
      let u2 : Fin D'.chords.length := xpIdx q
      have hN : D'.toSimpleGraph.neighborSet (vzIdx q t) = {u1, u2} := by
        ext w; exact hadj_vz q t w
      have hne : u1 ≠ u2 := Fin.ne_of_val_ne (by
        dsimp only [u1, u2, xpIdx]; have hlt := (hact_mem q).1; omega)
      have hin : D'.toSimpleGraph.neighborSet (vzIdx q t) ∩ R' = ∅ := by
        rw [hN]; ext w; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro (rfl | rfl)
        · exact hno_act q
        · exact hno_xp q
      have hout : D'.toSimpleGraph.neighborSet (vzIdx q t) \ R' = {u1, u2} := by
        rw [hN]; ext w; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
          and_iff_left_iff_imp]
        rintro (rfl | rfl)
        · exact hno_act q
        · exact hno_xp q
      have hp := ((PaperLib.SimpleGraph.isProtectedIn_iff_ncard _ _ _).mp
        (hDA.isProtectedIn hw)).2
      rw [hin, hout, Set.ncard_empty, Set.ncard_pair hne] at hp; omega
    have hR'_base : ∀ w ∈ R', w.1 < m ∧ w.1 ∉ fb := fun w hw ↦ by
      rcases hdecode w with ⟨i, rfl⟩ | ⟨q, rfl⟩ | ⟨q, t, rfl⟩
      · refine ⟨i.2, fun hfb ↦ ?_⟩
        have hmem : i.1 ∈ active := by simp [active, i.2, hfb]
        obtain ⟨q, hq, heq⟩ := List.getElem_of_mem hmem
        exact hno_act ⟨q, hq⟩ (by convert hw using 1; exact Fin.ext heq)
      · exact (hno_xp q hw).elim
      · exact (hno_vz q t hw).elim
    let emb (i : Fin m) : Fin D'.chords.length := ⟨i.1, Nat.lt_of_lt_of_le i.2 hm_le⟩
    have hemb_inj : Function.Injective emb :=
      fun a b h ↦ Fin.ext (congrArg (Fin.val (n := D'.chords.length)) h)
    let R : Set (Fin m) := {i | emb i ∈ R'}
    have himg : emb '' R = R' := by
      ext w; constructor
      · rintro ⟨_, hi, rfl⟩; exact hi
      · intro hw; exact ⟨⟨w.1, (hR'_base w hw).1⟩, hw, rfl⟩
    have hno_aux_adj {i : Fin m} (hfb : i.1 ∉ fb) (w : Fin D'.chords.length)
        (hadj : D'.toSimpleGraph.Adj (emb i) w) : w.1 < m := by
      rcases hdecode w with ⟨j, rfl⟩ | ⟨q, rfl⟩ | ⟨q, t, rfl⟩
      · exact j.2
      · obtain ⟨t, ht⟩ := (hadj_xp q (emb i)).mp hadj.symm
        have hv : (emb i).1 = (vzIdx q t).1 := congrArg Fin.val ht
        dsimp only [emb, vzIdx] at hv; have := i.2; omega
      · rcases (hadj_vz q t (emb i)).mp hadj.symm with he | he
        · have hv : (emb i).1 = active[q.1] := congrArg Fin.val he
          dsimp only [emb] at hv
          exact (hfb (hv ▸ (hact_mem q).2)).elim
        · have hv : (emb i).1 = (xpIdx q).1 := congrArg Fin.val he
          dsimp only [emb, xpIdx] at hv; have := i.2; omega
    obtain ⟨w0, hw0⟩ := hDA.nonempty
    refine ⟨R, (PaperLib.SimpleGraph.isDefensiveAlliance_iff_ncard _ _).mpr
      ⟨⟨⟨w0.1, (hR'_base w0 hw0).1⟩, hw0⟩, fun i hi ↦ ?_⟩,
      by rw [← Set.ncard_image_of_injective R hemb_inj, himg]; exact hle,
      fun i hi ↦ (hR'_base (emb i) hi).2⟩
    have hfb : i.1 ∉ fb := (hR'_base (emb i) hi).2
    have hp := ((PaperLib.SimpleGraph.isProtectedIn_iff_ncard _ _ _).mp
      (hDA.isProtectedIn hi)).2
    have hin : emb '' (N.toSimpleGraph.neighborSet i ∩ R) =
        D'.toSimpleGraph.neighborSet (emb i) ∩ R' := by
      ext w; simp only [Set.mem_image, Set.mem_inter_iff, SimpleGraph.mem_neighborSet]
      constructor
      · rintro ⟨j, ⟨ha, hj⟩, rfl⟩; exact ⟨(hadj_bb i j).mpr ha, hj⟩
      · rintro ⟨ha, hw⟩
        let j : Fin m := ⟨w.1, hno_aux_adj hfb w ha⟩
        exact ⟨j, ⟨(hadj_bb i j).mp ha, hw⟩, rfl⟩
    have hout : emb '' (N.toSimpleGraph.neighborSet i \ R) =
        D'.toSimpleGraph.neighborSet (emb i) \ R' := by
      ext w; simp only [Set.mem_image, Set.mem_sdiff, SimpleGraph.mem_neighborSet]
      constructor
      · rintro ⟨j, ⟨ha, hj⟩, rfl⟩; exact ⟨(hadj_bb i j).mpr ha, hj⟩
      · rintro ⟨ha, hw⟩
        let j : Fin m := ⟨w.1, hno_aux_adj hfb w ha⟩
        exact ⟨j, ⟨(hadj_bb i j).mp ha, hw⟩, rfl⟩
    rwa [← Set.ncard_image_of_injective _ hemb_inj, hout,
      ← Set.ncard_image_of_injective _ hemb_inj, hin]
  · rintro ⟨R, hDA, hle, hRfb⟩
    let emb (i : Fin m) : Fin D'.chords.length := ⟨i.1, Nat.lt_of_lt_of_le i.2 hm_le⟩
    have hemb_inj : Function.Injective emb :=
      fun a b h ↦ Fin.ext (congrArg (Fin.val (n := D'.chords.length)) h)
    have hno_aux_adj {i : Fin m} (hfb : i.1 ∉ fb) (w : Fin D'.chords.length)
        (hadj : D'.toSimpleGraph.Adj (emb i) w) : w.1 < m := by
      rcases hdecode w with ⟨j, rfl⟩ | ⟨q, rfl⟩ | ⟨q, t, rfl⟩
      · exact j.2
      · obtain ⟨t, ht⟩ := (hadj_xp q (emb i)).mp hadj.symm
        have hv : (emb i).1 = (vzIdx q t).1 := congrArg Fin.val ht
        dsimp only [emb, vzIdx] at hv; have := i.2; omega
      · rcases (hadj_vz q t (emb i)).mp hadj.symm with he | he
        · have hv : (emb i).1 = active[q.1] := congrArg Fin.val he
          dsimp only [emb] at hv
          exact (hfb (hv ▸ (hact_mem q).2)).elim
        · have hv : (emb i).1 = (xpIdx q).1 := congrArg Fin.val he
          dsimp only [emb, xpIdx] at hv; have := i.2; omega
    refine ⟨emb '' R, (PaperLib.SimpleGraph.isDefensiveAlliance_iff_ncard _ _).mpr
      ⟨hDA.nonempty.image emb, ?_⟩,
      by rwa [Set.ncard_image_of_injective R hemb_inj]⟩
    rintro _ ⟨i, hi, rfl⟩
    have hfb := hRfb i hi
    have hp := ((PaperLib.SimpleGraph.isProtectedIn_iff_ncard _ _ _).mp
      (hDA.isProtectedIn hi)).2
    have hin : emb '' (N.toSimpleGraph.neighborSet i ∩ R) =
        D'.toSimpleGraph.neighborSet (emb i) ∩ (emb '' R) := by
      ext w; simp only [Set.mem_image, Set.mem_inter_iff, SimpleGraph.mem_neighborSet]
      constructor
      · rintro ⟨j, ⟨ha, hj⟩, rfl⟩; exact ⟨(hadj_bb i j).mpr ha, j, hj, rfl⟩
      · rintro ⟨ha, j, hj, rfl⟩; exact ⟨j, ⟨(hadj_bb i j).mp ha, hj⟩, rfl⟩
    have hout : emb '' (N.toSimpleGraph.neighborSet i \ R) =
        D'.toSimpleGraph.neighborSet (emb i) \ (emb '' R) := by
      ext w; simp only [Set.mem_image, Set.mem_sdiff, SimpleGraph.mem_neighborSet]
      constructor
      · rintro ⟨j, ⟨ha, hj⟩, rfl⟩
        exact ⟨(hadj_bb i j).mpr ha, fun ⟨j', hj', he⟩ ↦ hj (hemb_inj he ▸ hj')⟩
      · rintro ⟨ha, hnw⟩
        let j : Fin m := ⟨w.1, hno_aux_adj hfb w ha⟩
        exact ⟨j, ⟨(hadj_bb i j).mp ha, fun hj ↦ hnw ⟨j, hj, rfl⟩⟩, rfl⟩
    rwa [← hout, Set.ncard_image_of_injective _ hemb_inj,
      ← hin, Set.ncard_image_of_injective _ hemb_inj]

/-! ### 2. Polynomial-time reduction and Theorem 6 (``) -/

/-- Raw `ChordDiagram` output paired with budget `k'` for the Section 5.1 reduction (`L2218–2220`).
Note that whenever `I.k ≥ |I.diagram|`, cap `k₀ := min I.k |I.diagram|` so that `2 k₀` is
polynomially bounded in unary while preserving all defensive alliances (since every alliance in `D`
has size `≤ |D|`). -/
def chordForbiddenDAToDABase (I : ChordForbiddenDAInstance) : DefensiveAllianceInstance :=
  if !I.diagram.isValidBool then daNoInstance
  else if I.k == 0 then daNoInstance
  else
    let m := I.diagram.chords.length
    let k0 := if decide (m ≤ I.k) then m else I.k
    let D' := eliminateForbiddenDiagram (normalizeChordDiagram I.diagram) I.forbidden k0
    ⟨D'.toGraph, k0⟩

private lemma chordForbiddenDAToDABase_cases (I : ChordForbiddenDAInstance) :
    chordForbiddenDAToDABase I = daNoInstance ∨
    (I.diagram.WellFormed ∧ 1 ≤ I.k ∧
     let m := I.diagram.chords.length
     let k0 := if decide (m ≤ I.k) then m else I.k
     let D' := eliminateForbiddenDiagram (normalizeChordDiagram I.diagram) I.forbidden k0
     chordForbiddenDAToDABase I = ⟨D'.toGraph, k0⟩) := by
  dsimp only [chordForbiddenDAToDABase]
  by_cases h1 : (!I.diagram.isValidBool) = true
  · simp only [h1, ↓reduceIte, true_or]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (I.k == 0) = true
    · simp only [h2, ↓reduceIte, true_or]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have hval : I.diagram.WellFormed :=
        (ChordDiagram.isValidBool_eq_true_iff _).mp (by simpa [Bool.not_eq_true'] using h1)
      have hk1 : 1 ≤ I.k := by
        have : I.k ≠ 0 := by simpa [beq_iff_eq] using h2
        omega
      exact .inr ⟨hval, hk1, trivial⟩

/-- `(chordForbiddenDAToDABase I).graph.induced` is always a circle graph (`Figure 6`, L2290). -/
theorem chordForbiddenDAToDABase_isCircle (I : ChordForbiddenDAInstance) :
    IsCircleGraph (chordForbiddenDAToDABase I).graph.induced := by
  rcases chordForbiddenDAToDABase_cases I with h | ⟨hval, hk1, h⟩
  · rw [h]; exact c4Graph_isCircle
  · rw [h]
    set m := I.diagram.chords.length
    by_cases hm0 : m = 0
    · have hNlen : (normalizeChordDiagram I.diagram).chords.length = m :=
        (normalizeChordDiagram_spec hval).1
      have hN0 : (normalizeChordDiagram I.diagram).chords = [] :=
        List.eq_nil_of_length_eq_zero (hNlen.trans hm0)
      set D' := eliminateForbiddenDiagram (normalizeChordDiagram I.diagram) I.forbidden
        (if decide (m ≤ I.k) then m else I.k)
      have hD'0 : D'.chords = [] := by simp [D', eliminateForbiddenDiagram, hN0]
      have hV0 : D'.toGraph.vertices = [] := by
        change List.range D'.chords.length = []; simp [hD'0]
      have hmem : ∀ x : ℕ, x ∈ D'.toGraph.vertices → False := by
        rw [hV0]; exact fun _ hx ↦ List.not_mem_nil hx
      have hbot : D'.toGraph.induced = ⊥ := by
        ext u v; exact False.elim (hmem u.1 u.2)
      rw [hbot]; exact isCircleGraph_bot
    · have hk0 : 1 ≤ (if decide (m ≤ I.k) then m else I.k) := by split_ifs <;> omega
      obtain ⟨_, hvalN, hbndN, _⟩ := normalizeChordDiagram_spec hval
      exact (eliminateForbiddenDiagram_spec hvalN (fun i ↦ (hbndN i).1) I.forbidden hk0).1
        |>.isCircleGraph_induced

/-- Verbatim Section 5.1 polynomial-time reduction from `ChordForbiddenDefensiveAlliance` to
`CircleDefensiveAlliance` (`October2021DA.tex`, L2218–2301). -/
def chordForbiddenDAToCircleDA (I : ChordForbiddenDAInstance) : CircleDAInstance :=
  ⟨chordForbiddenDAToDABase I, chordForbiddenDAToDABase_isCircle I⟩

/-- Exact correctness of `chordForbiddenDAToCircleDA` (`October2021DA.tex`, L2290–2301). -/
theorem chordForbiddenDAToCircleDA_mem_iff (I : ChordForbiddenDAInstance) :
    chordForbiddenDAToCircleDA I ∈ CircleDefensiveAlliance ↔
      I ∈ ChordForbiddenDefensiveAlliance := by
  change chordForbiddenDAToDABase I ∈ DefensiveAlliance ↔ I ∈ ChordForbiddenDefensiveAlliance
  rw [mem_chordForbiddenDA_iff]
  unfold chordForbiddenDAToDABase
  by_cases h1 : (!I.diagram.isValidBool) = true
  · simp only [h1, ↓reduceIte, iff_false_intro daNoInstance_not_mem, false_iff]
    have hnv : ¬ I.diagram.WellFormed := fun hv ↦ by
      have hok := (ChordDiagram.isValidBool_eq_true_iff _).mpr hv; simp [hok] at h1
    exact fun h ↦ hnv h.1
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have hval : I.diagram.WellFormed :=
      (ChordDiagram.isValidBool_eq_true_iff _).mp (by simpa [Bool.not_eq_true'] using h1)
    by_cases h2 : (I.k == 0) = true
    · have hk0 : I.k = 0 := beq_iff_eq.mp h2
      simp only [h2, ↓reduceIte, iff_false_intro daNoInstance_not_mem, false_iff, hval, true_and]
      rintro ⟨S, hDA, hle, _⟩
      have := (Set.ncard_pos (Set.toFinite S)).mpr hDA.nonempty; omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, hval, true_and]
      have hk1 : 1 ≤ I.k := by
        have : I.k ≠ 0 := by simpa [beq_iff_eq] using h2
        omega
      set m := I.diagram.chords.length
      set k0 := if decide (m ≤ I.k) then m else I.k
      by_cases hm0 : m = 0
      · have hNlen : (normalizeChordDiagram I.diagram).chords.length = m :=
          (normalizeChordDiagram_spec hval).1
        have hN0 : (normalizeChordDiagram I.diagram).chords = [] :=
          List.eq_nil_of_length_eq_zero (hNlen.trans hm0)
        set D' := eliminateForbiddenDiagram (normalizeChordDiagram I.diagram) I.forbidden k0
        have hD'0 : D'.chords = [] := by simp [D', eliminateForbiddenDiagram, hN0]
        have hV0 : D'.toGraph.vertices = [] := by
          change List.range D'.chords.length = []; simp [hD'0]
        have hmem : ∀ x : ℕ, x ∈ D'.toGraph.vertices → False := by
          rw [hV0]; exact fun _ hx ↦ List.not_mem_nil hx
        constructor
        · rintro ⟨S, hDA, _⟩
          obtain ⟨⟨v, hv⟩, _⟩ := hDA.nonempty
          exact False.elim (hmem v hv)
        · rintro ⟨S, hDA, _, _⟩
          obtain ⟨i, _⟩ := hDA.nonempty
          have := i.2; omega
      · have hk0_pos : 1 ≤ k0 := by dsimp [k0]; split_ifs <;> omega
        obtain ⟨hlenN, hvalN, hbndN, hcrossN⟩ := normalizeChordDiagram_spec hval
        set N := normalizeChordDiagram I.diagram
        set D' := eliminateForbiddenDiagram N I.forbidden k0
        rw [mem_defensiveAlliance_iff_of_iso D'.inducedIso.symm,
          (eliminateForbiddenDiagram_spec hvalN (fun i ↦ (hbndN i).1) I.forbidden hk0_pos).2]
        let iso : N.toSimpleGraph ≃g I.diagram.toSimpleGraph :=
          { toFun := fun i ↦ ⟨i.1, hlenN ▸ i.2⟩
            invFun := fun i ↦ ⟨i.1, hlenN.symm ▸ i.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := @fun i j ↦ by
              change chordsCross I.diagram.chords[i.1] I.diagram.chords[j.1] = true ↔
                chordsCross N.chords[i.1] N.chords[j.1] = true
              rw [hcrossN ⟨i.1, hlenN ▸ i.2⟩ ⟨j.1, hlenN ▸ j.2⟩] }
        constructor
        · rintro ⟨R, hDA, hle, hfb⟩
          have hk0_le : k0 ≤ I.k := by
            dsimp [k0]; split_ifs with h
            · exact of_decide_eq_true h
            · exact le_rfl
          refine ⟨iso '' R, (iso.isDefensiveAlliance_image_iff R).mpr hDA,
            (Set.ncard_image_of_injective R iso.injective).le.trans (hle.trans hk0_le), ?_⟩
          rintro _ ⟨i, hi, rfl⟩; exact hfb i hi
        · rintro ⟨S, hDA, hle, hfb⟩
          have hSk0 : S.ncard ≤ k0 := by
            have hSm : S.ncard ≤ m :=
              (Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)).trans (by simp [m])
            dsimp [k0]; split_ifs <;> omega
          refine ⟨iso.symm '' S, (iso.symm.isDefensiveAlliance_image_iff S).mpr hDA,
            (Set.ncard_image_of_injective S iso.symm.injective).le.trans hSk0, ?_⟩
          rintro _ ⟨i, hi, rfl⟩; exact hfb i hi

/-- `chordForbiddenDAToCircleDA` runs in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_chordForbiddenDAToCircleDA :
    ComputableInPolyTime chordForbiddenDAToCircleDA encChordForbiddenDA encCircleDA := by
  suffices hf : ComputableInPolyTime chordForbiddenDAToDABase
      encChordForbiddenDA encDefensiveAlliance by
    rcases hf with ⟨tm, time, poly, hout⟩; exact ⟨tm, time, poly, hout⟩
  have hD : ComputableInPolyTime ChordForbiddenDAInstance.diagram
      encChordForbiddenDA encChordDiagram := by fun_prop
  have hfb : ComputableInPolyTime ChordForbiddenDAInstance.forbidden
      encChordForbiddenDA (encList encNat) := by fun_prop
  have hkB : ComputableInPolyTime ChordForbiddenDAInstance.k encChordForbiddenDA encNat := by
    fun_prop
  have hmU : ComputableInPolyTime
      (fun I : ChordForbiddenDAInstance ↦ I.diagram.chords.length)
      encChordForbiddenDA encUnary :=
    (length_list (encPair encNat encNat)).comp computableInPolyTime_chordForbiddenDAChords
  -- Recover `k0 = min I.k m` in unary by filtering `List.range m`
  have hk0U : ComputableInPolyTime
      (fun I : ChordForbiddenDAInstance ↦
        let m := I.diagram.chords.length
        if decide (m ≤ I.k) then m else I.k)
      encChordForbiddenDA encUnary := by
    have hflt := (length_list encUnary).comp <| filterWithInput (range.comp hmU)
      (test := fun (I : ChordForbiddenDAInstance) (j : ℕ) ↦ decide (j < I.k)) <| by
      have hjB := unary_to_binary.comp (snd encChordForbiddenDA encUnary)
      have hk1 := hkB.comp (fst encChordForbiddenDA encUnary)
      fun_prop
    have hfeq : ((fun l : List ℕ ↦ l.length) ∘ fun I : ChordForbiddenDAInstance ↦
        List.filter (fun j ↦ decide (j < I.k)) ((List.range ∘ fun I ↦ I.diagram.chords.length) I)) =
        (fun I : ChordForbiddenDAInstance ↦
          let m := I.diagram.chords.length
          if decide (m ≤ I.k) then m else I.k) := by
      funext I
      have hgen (n : ℕ) : ((List.range n).filter fun j ↦ decide (j < I.k)).length = min I.k n := by
        induction n with
        | zero => simp
        | succ n ih =>
            rw [List.range_succ, List.filter_append, List.length_append, ih, List.filter_cons,
              List.filter_nil]
            by_cases h : n < I.k
            · simp only [decide_eq_true h, ↓reduceIte, List.length_singleton]; omega
            · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, List.length_nil,
                add_zero]; omega
      dsimp only [Function.comp_apply]; rw [hgen]
      by_cases h : I.diagram.chords.length ≤ I.k
      · simp only [decide_eq_true h, ↓reduceIte, Nat.min_eq_right h]
      · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte,
          Nat.min_eq_left (Nat.le_of_not_le h)]
    rwa [← hfeq]
  have hk0B := unary_to_binary.comp hk0U
  have hN : ComputableInPolyTime
      (fun I : ChordForbiddenDAInstance ↦ (normalizeChordDiagram I.diagram).chords)
      encChordForbiddenDA encChordList :=
    (encChordDiagram_chords_polyTime id').comp
      (computableInPolyTime_normalizeChordDiagram.comp hD)
  have hmNU := (length_list (encPair encNat encNat)).comp hN
  have hD' : ComputableInPolyTime
      (fun I : ChordForbiddenDAInstance ↦
        let m := I.diagram.chords.length
        let k0 := if decide (m ≤ I.k) then m else I.k
        eliminateForbiddenDiagram (normalizeChordDiagram I.diagram) I.forbidden k0)
      encChordForbiddenDA encChordDiagram := by
    dsimp only [eliminateForbiddenDiagram, forbidGadgetChords]
    have hbase := mapWithInput hN
      (f := fun (I : ChordForbiddenDAInstance) (c : ℕ × ℕ) ↦
        let m := I.diagram.chords.length
        let k0 := if decide (m ≤ I.k) then m else I.k
        let S := 4 * k0 + 10
        (S * c.1, S * c.2))
      (by
        have hk1 := hk0B.comp (fst encChordForbiddenDA (encPair encNat encNat))
        have hc := snd encChordForbiddenDA (encPair encNat encNat)
        have hS := binary_add' (binary_mul' (const 4) hk1) (const 10)
        exact (binary_mul' hS ((fst encNat encNat).comp hc)).prod
          (binary_mul' hS ((snd encNat encNat).comp hc)))
    have hact := filterWithInput (range.comp hmNU)
      (test := fun (I : ChordForbiddenDAInstance) (i : ℕ) ↦ decide (i ∈ I.forbidden)) <| by
      have hiB := unary_to_binary.comp (snd encChordForbiddenDA encUnary)
      have hfb1 := hfb.comp (fst encChordForbiddenDA encUnary)
      fun_prop
    have haux := flatMapWithInput hact
      (f := fun (I : ChordForbiddenDAInstance) (i : ℕ) ↦
        let m := I.diagram.chords.length
        let k0 := if decide (m ≤ I.k) then m else I.k
        let S := 4 * k0 + 10
        let l := ((normalizeChordDiagram I.diagram).chords.getD i (0, 0)).1
        (S * l - (2 * k0 + 2), S * l - 1) ::
          ((List.range (2 * k0)).map fun t ↦
            (S * l - (2 * k0 + 1 - t), S * l + (2 * k0 - t)))) <| by
      let encP := encPair encChordForbiddenDA encUnary
      have hI := fst encChordForbiddenDA encUnary
      have hi := snd encChordForbiddenDA encUnary
      have hk1U := hk0U.comp hI
      have hk1B := hk0B.comp hI
      have hlB := (fst encNat encNat).comp (listGetDWithInput (hN.comp hI) hi (0, 0))
      have hSB := binary_add' (binary_mul' (const 4) hk1B) (const 10)
      have hSl := binary_mul' hSB hlB
      have hxp := (binary_sub' hSl (binary_add' (binary_mul' (const 2) hk1B) (const 2))).prod
        (binary_sub' hSl (const 1))
      have hvz := mapWithInput
        (range.comp (unary_mul' (const 2) hk1U))
        (f := fun (p : ChordForbiddenDAInstance × ℕ) (t : ℕ) ↦
          let m := p.1.diagram.chords.length
          let k0 := if decide (m ≤ p.1.k) then m else p.1.k
          let S := 4 * k0 + 10
          let l := ((normalizeChordDiagram p.1.diagram).chords.getD p.2 (0, 0)).1
          (S * l - (2 * k0 + 1 - t), S * l + (2 * k0 - t)))
        (by
          have hk2 := hk1B.comp (fst encP encUnary)
          have hSl2 := hSl.comp (fst encP encUnary)
          have htB := unary_to_binary.comp (snd encP encUnary)
          exact (binary_sub' hSl2
              (binary_sub' (binary_add' (binary_mul' (const 2) hk2) (const 1)) htB)).prod
            (binary_add' hSl2 (binary_sub' (binary_mul' (const 2) hk2) htB)))
      exact cons' hxp hvz
    exact encChordDiagram_mk_polyTime (listAppend' hbase haux)
  have hmain : ComputableInPolyTime
      (fun I : ChordForbiddenDAInstance ↦
        let m := I.diagram.chords.length
        let k0 := if decide (m ≤ I.k) then m else I.k
        let D' := eliminateForbiddenDiagram (normalizeChordDiagram I.diagram) I.forbidden k0
        (⟨D'.toGraph, k0⟩ : DefensiveAllianceInstance))
      encChordForbiddenDA encDefensiveAlliance :=
    computableInPolyTime_defensiveAllianceMk
      (ChordDiagram.computableInPolyTime_toGraph.comp hD') hk0B
  unfold chordForbiddenDAToDABase
  have hc1 : ComputableInPolyTime (fun I : ChordForbiddenDAInstance ↦ !I.diagram.isValidBool)
      encChordForbiddenDA encBool := by fun_prop
  have hc2 : ComputableInPolyTime (fun I : ChordForbiddenDAInstance ↦ I.k == 0)
      encChordForbiddenDA encBool := by fun_prop
  exact ite' hc1 (const daNoInstance) <| ite' hc2 (const daNoInstance) hmain

/-- Polynomial-time many-one reduction from `ChordForbiddenDefensiveAlliance` to
`CircleDefensiveAlliance` (`October2021DA.tex`, Section 5.1, L2218–2301). -/
theorem polyTimeReducible_chordForbiddenDA_circleDA :
    PolyTimeReducible encChordForbiddenDA encCircleDA
      ChordForbiddenDefensiveAlliance CircleDefensiveAlliance :=
  ⟨chordForbiddenDAToCircleDA, computableInPolyTime_chordForbiddenDAToCircleDA,
   fun I ↦ (chordForbiddenDAToCircleDA_mem_iff I).symm⟩

/-- **Theorem 6 (`NP`-Hardness)** (`October2021DA.tex`, ``, L1226–1228):
`Defensive Alliance` restricted to circle graphs is `NP`-hard. -/
theorem theorem6_circleDefensiveAlliance_npHard :
    NPHard encCircleDA CircleDefensiveAlliance :=
  lemma1_chordForbiddenDA_npHard.trans polyTimeReducible_chordForbiddenDA_circleDA

/-- **Theorem 6** (`October2021DA.tex`, ``, L1226–1228):
**The `Defensive Alliance` problem on circle graphs is `NP`-complete.** -/
theorem theorem6_circleDefensiveAlliance_npComplete :
    NPComplete encCircleDA CircleDefensiveAlliance :=
  ⟨circleDA_mem_NP, theorem6_circleDefensiveAlliance_npHard⟩

end Papers.arxiv_2111_05545
