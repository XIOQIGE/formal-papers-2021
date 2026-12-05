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

public import Papers.arxiv_2111_05545.ChordPendants

/-!
# Section 5 (Part 2): Lemma 1 Steps 1–3 Chord-Diagram Construction and Crossing Characterization

Constructs the explicit Steps 1–3 chord diagram `lem1Step3Diagram` and Step-4 pendant-multiplicity
table `lem1Step4Counts` for Lemma 1 (``, `October2021DA.tex`, `L1252–2173`) of
Gaikwad and Maity (`arXiv:2111.05545`), and proves the exact chord-crossing characterization
`lem1CoreChord_cross_iff` and list-indexing validity theorem `lem1Step3_index`.
-/

public section

namespace Papers.arxiv_2111_05545

open PaperLib PaperLib.SimpleGraph PaperLib.Computability

/-! ### 3. Steps 1–3 exact chord diagram (`October2021DA.tex`, L1252–2173) -/

/-- Typed non-forbidden vertices of Steps 1–3 (`n` chords, `m = 2 n + 1` parallel chords per slot
`p : Fin (2 n)`): `2 n` twins `v₁, v₂`, `2 n m` parallel chords `z_{p, j}`, and `12 n m` clique
chords `c¹_{p, j, a}, c²_{p, j, a}` (`a : Fin 3`). -/
inductive Lem1Core (n : ℕ) : Type
  | g1 (v : Fin n)
  | g2 (v : Fin n)
  | z (p : Fin (2 * n)) (j : Fin (2 * n + 1))
  | c1 (p : Fin (2 * n)) (j : Fin (2 * n + 1)) (a : Fin 3)
  | c2 (p : Fin (2 * n)) (j : Fin (2 * n + 1)) (a : Fin 3)
  deriving DecidableEq

/-- Finite enumeration of `Lem1Core n`. -/
instance instFintypeLem1Core (n : ℕ) : Fintype (Lem1Core n) :=
  Fintype.ofEquiv
    (Fin n ⊕ Fin n ⊕ (Fin (2 * n) × Fin (2 * n + 1)) ⊕
     (Fin (2 * n) × Fin (2 * n + 1) × Fin 3) ⊕ (Fin (2 * n) × Fin (2 * n + 1) × Fin 3))
    { toFun := fun
        | .inl v => .g1 v
        | .inr (.inl v) => .g2 v
        | .inr (.inr (.inl pj)) => .z pj.1 pj.2
        | .inr (.inr (.inr (.inl pja))) => .c1 pja.1 pja.2.1 pja.2.2
        | .inr (.inr (.inr (.inr pja))) => .c2 pja.1 pja.2.1 pja.2.2
      invFun := fun
        | .g1 v => .inl v
        | .g2 v => .inr (.inl v)
        | .z p j => .inr (.inr (.inl (p, j)))
        | .c1 p j a => .inr (.inr (.inr (.inl (p, j, a))))
        | .c2 p j a => .inr (.inr (.inr (.inr (p, j, a))))
      left_inv := fun x ↦ by
        rcases x with v | v | ⟨p, j⟩ | ⟨p, j, a⟩ | ⟨p, j, a⟩ <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

/-- Slot coordinate helpers for slot `p ∈ {0, …, 2 n - 1}` with `m = 2 n + 1`:
each slot has width `W = 20 m + 60`, left zone `L_p = 100 + p * W`, center twin landings
`t1(p) = L_p + 10 m + 21` and `t2(p) = L_p + 10 m + 22`, and right zone `R_p = L_p + 10 m + 30`. -/
@[expose] def slotL (n p : ℕ) : ℕ := 100 + p * (20 * (2 * n + 1) + 60)

/-- First twin-chord coordinate in slot `p`. -/
@[expose] def slotT1 (n p : ℕ) : ℕ := slotL n p + 10 * (2 * n + 1) + 21

/-- Second twin-chord coordinate in slot `p`. -/
@[expose] def slotT2 (n p : ℕ) : ℕ := slotL n p + 10 * (2 * n + 1) + 22

/-- Right boundary coordinate of slot `p`. -/
@[expose] def slotR (n p : ℕ) : ℕ := slotL n p + 10 * (2 * n + 1) + 30

/-- Left nested `Z(p)` anchor `α_{p, j}` in slot `p`. -/
@[expose] def slotAlpha (n p j : ℕ) : ℕ := slotL n p + 10 * ((2 * n + 1) - j)

/-- Right nested `Z(p)` anchor `β_{p, j}` in slot `p`. -/
@[expose] def slotBeta (n p j : ℕ) : ℕ := slotR n p + 10 * (j + 1)

/-- Step-2 nested chord `z_{p, j}` in slot `p`. -/
@[expose] def zChord (n p j : ℕ) : ℕ × ℕ := (slotAlpha n p j + 4, slotBeta n p j - 4)

/-- Step-3 left `3`-clique chord `c¹_{p, j, a}` in slot `p`. -/
@[expose] def c1Chord (n p j a : ℕ) : ℕ × ℕ := (slotAlpha n p j - 5 + a, slotAlpha n p j + 8 + a)

/-- Step-3 right/wrap-around `3`-clique chord `c²_{p, j, a}` in slot `p`. -/
@[expose] def c2Chord (n p j a : ℕ) : ℕ × ℕ :=
  if j + 1 < 2 * n + 1 then (slotBeta n p j - 10 + a, slotBeta n p j + 3 + a)
  else if p + 1 < 2 * n then (slotBeta n p j - 10 + a, slotL n (p + 1) + 8 + a)
  else (slotL n 0 + 8 + a, slotBeta n p j - 10 + a)

/-- Explicit Steps 1–3 chord diagram built from a `{1, …, 2 n}`-normalized chord diagram `N`. -/
@[expose] def lem1Step3Diagram (N : ChordDiagram) : ChordDiagram :=
  let n := N.chords.length
  let m := 2 * n + 1
  let g1L := N.chords.map fun c ↦ (slotT1 n (c.1 - 1), slotT1 n (c.2 - 1))
  let g2L := N.chords.map fun c ↦ (slotT2 n (c.1 - 1), slotT2 n (c.2 - 1))
  let zL := (List.range (2 * n)).flatMap fun p ↦ (List.range m).map fun j ↦ zChord n p j
  let c1L := (List.range (2 * n)).flatMap fun p ↦
    (List.range m).flatMap fun j ↦ (List.range 3).map fun a ↦ c1Chord n p j a
  let c2L := (List.range (2 * n)).flatMap fun p ↦
    (List.range m).flatMap fun j ↦ (List.range 3).map fun a ↦ c2Chord n p j a
  ⟨g1L ++ g2L ++ zL ++ c1L ++ c2L⟩

/-- Step-4 forbidden pendant counts aligned 1-to-1 with `(lem1Step3Diagram N).chords`:
`4 n + 3` on `V(G₁) ∪ V(G₂)`, `6` on each `z_{p, j}`, and `6` (for `j = 0`) or `9` (for `j ≥ 1`)
on each clique chord `c¹_{p, j, a}, c²_{p, j, a}` (`October2021DA.tex`, L2176–2179). -/
@[expose] def lem1Step4Counts (n : ℕ) : List ℕ :=
  let m := 2 * n + 1
  let gC := List.replicate (2 * n) (4 * n + 3)
  let zC := List.replicate (2 * n * m) 6
  let cC := (List.range (2 * n)).flatMap fun _ ↦
    (List.range m).flatMap fun j ↦ List.replicate 3 (if j == 0 then 6 else 9)
  gC ++ zC ++ cC ++ cC

/-- Chord assigned to each typed Step 1–3 vertex `Lem1Core n` given normalized `0`-based endpoints
`lp, rp : Fin n → Fin (2 * n)`. -/
@[expose] def lem1CoreChord {n : ℕ} (lp rp : Fin n → Fin (2 * n)) : Lem1Core n → ℕ × ℕ
  | .g1 v => (slotT1 n (lp v).1, slotT1 n (rp v).1)
  | .g2 v => (slotT2 n (lp v).1, slotT2 n (rp v).1)
  | .z p j => zChord n p.1 j.1
  | .c1 p j a => c1Chord n p.1 j.1 a.1
  | .c2 p j a => c2Chord n p.1 j.1 a.1

/-- Endpoint positivity and pairwise distinctness of Steps 1–3 (`lem1CoreChord`). -/
private lemma lem1CoreChord_endpoints {n : ℕ} (hn : 2 ≤ n) (lp rp : Fin n → Fin (2 * n))
    (hlr : ∀ v : Fin n, (lp v).1 < (rp v).1)
    (hinj : Function.Injective (Sum.elim lp rp)) :
    let ch := lem1CoreChord lp rp
    (∀ x : Lem1Core n, 1 ≤ (ch x).1 ∧ (ch x).1 < (ch x).2) ∧
    (∀ x y : Lem1Core n, (ch x).1 = (ch y).1 → x = y) ∧
    (∀ x y : Lem1Core n, (ch x).2 = (ch y).2 → x = y) ∧
    (∀ x y : Lem1Core n, (ch x).1 ≠ (ch y).2) := by
  intro ch
  have hll (u v : Fin n) (h : lp u = lp v) : u = v := Sum.inl.inj (@hinj (.inl u) (.inl v) h)
  have hrr (u v : Fin n) (h : rp u = rp v) : u = v := Sum.inr.inj (@hinj (.inr u) (.inr v) h)
  have hlr_ne (u v : Fin n) : lp u ≠ rp v := fun h ↦ by cases @hinj (.inl u) (.inr v) h
  -- Arithmetic helper: `p1 * W + r1` order & equality when `r1, r2 < W`
  set W := 20 * (2 * n + 1) + 60
  have hW_pos : 60 ≤ W := by dsimp only [W]; omega
  have hslot_step (p q : ℕ) (hpq : p < q) : slotL n p + W ≤ slotL n q := by
    have hmul : (p + 1) * W ≤ q * W := Nat.mul_le_mul_right W hpq
    rw [Nat.add_mul, Nat.one_mul] at hmul
    unfold slotL; change 100 + p * W + W ≤ 100 + q * W; omega
  have hslot_eq {p q : ℕ} (h1 : slotL n p ≤ slotL n q + (W - 1))
      (h2 : slotL n q ≤ slotL n p + (W - 1)) : p = q := by
    rcases lt_trichotomy p q with h | rfl | h
    · have := hslot_step p q h; omega
    · rfl
    · have := hslot_step q p h; omega
  have hpos_lt (x : Lem1Core n) : 1 ≤ (ch x).1 ∧ (ch x).1 < (ch x).2 := by
    cases x with
    | g1 v =>
        have := hslot_step (lp v).1 (rp v).1 (hlr v)
        dsimp [ch, lem1CoreChord, slotT1, slotL] at *; omega
    | g2 v =>
        have := hslot_step (lp v).1 (rp v).1 (hlr v)
        dsimp [ch, lem1CoreChord, slotT2, slotL] at *; omega
    | z p j =>
        have := j.2
        dsimp [ch, lem1CoreChord, zChord, slotAlpha, slotBeta, slotR, slotL]; omega
    | c1 p j a =>
        have := j.2; have := a.2
        dsimp [ch, lem1CoreChord, c1Chord, slotAlpha, slotL]; omega
    | c2 p j a =>
        have := p.2; have := j.2; have := a.2
        dsimp [ch, lem1CoreChord, c2Chord]
        split_ifs with hj hp
        · dsimp [slotBeta, slotR, slotL]; omega
        · have := hslot_step p.1 (p.1 + 1) (by omega)
          dsimp [slotBeta, slotR, slotL] at *; omega
        · have := hslot_step 0 p.1 (by omega)
          dsimp [slotBeta, slotR, slotL] at *; omega
  -- Every endpoint `e` lies in `[slotL n s + 5, slotL n s + 20*(2n+1) + 45]` for a unique slot `s`
  -- with disjoint sub-ranges and mod-10 residues!
  have hpair10 {a1 a2 r1 r2 : ℕ} (hr1 : r1 < 10) (hr2 : r2 < 10)
      (h : 10 * a1 + r1 = 10 * a2 + r2) : a1 = a2 ∧ r1 = r2 := ⟨by omega, by omega⟩
  -- Tag every endpoint by `(slot, zone)` where zone 0 = `[L+5, L+10m+20]` (left),
  -- zone 1 = `{L+10m+21, L+10m+22}` (twin), zone 2 = `[L+10m+30, L+20m+45]` (right)
  have hsame_slot {s1 s2 e : ℕ}
      (h1a : slotL n s1 ≤ e) (h1b : e < slotL n s1 + W)
      (h2a : slotL n s2 ≤ e) (h2b : e < slotL n s2 + W) : s1 = s2 :=
    hslot_eq (by omega) (by omega)
  have hend_inj : Function.Injective (Sum.elim (fun x ↦ (ch x).1) (fun x ↦ (ch x).2)) := by
    -- Compute `(slot, offset)` with `offset < W` for every endpoint `Sum.elim ch.1 ch.2`
    let info : Lem1Core n ⊕ Lem1Core n → ℕ × ℕ
      | .inl (.g1 v) => ((lp v).1, 10 * (2 * n + 1) + 21)
      | .inr (.g1 v) => ((rp v).1, 10 * (2 * n + 1) + 21)
      | .inl (.g2 v) => ((lp v).1, 10 * (2 * n + 1) + 22)
      | .inr (.g2 v) => ((rp v).1, 10 * (2 * n + 1) + 22)
      | .inl (.z p j) => (p.1, 10 * ((2 * n + 1) - j.1) + 4)
      | .inr (.z p j) => (p.1, 10 * (2 * n + 1) + 30 + 10 * (j.1 + 1) - 4)
      | .inl (.c1 p j a) => (p.1, 10 * ((2 * n + 1) - j.1) - 5 + a.1)
      | .inr (.c1 p j a) => (p.1, 10 * ((2 * n + 1) - j.1) + 8 + a.1)
      | .inl (.c2 p j a) =>
          if j.1 + 1 < 2 * n + 1 ∨ p.1 + 1 < 2 * n then
            (p.1, 10 * (2 * n + 1) + 30 + 10 * (j.1 + 1) - 10 + a.1)
          else (0, 8 + a.1)
      | .inr (.c2 p j a) =>
          if j.1 + 1 < 2 * n + 1 then
            (p.1, 10 * (2 * n + 1) + 30 + 10 * (j.1 + 1) + 3 + a.1)
          else if p.1 + 1 < 2 * n then (p.1 + 1, 8 + a.1)
          else (p.1, 10 * (2 * n + 1) + 30 + 10 * (j.1 + 1) - 10 + a.1)
    have hval (u : Lem1Core n ⊕ Lem1Core n) :
        Sum.elim (fun x ↦ (ch x).1) (fun x ↦ (ch x).2) u =
          slotL n (info u).1 + (info u).2 ∧ (info u).2 < W := by
      rcases u with (v | v | ⟨p, j⟩ | ⟨p, j, a⟩ | ⟨p, j, a⟩) |
        (v | v | ⟨p, j⟩ | ⟨p, j, a⟩ | ⟨p, j, a⟩)
      all_goals try (have := p.2)
      all_goals try (have := j.2)
      all_goals try (have := a.2)
      all_goals dsimp [info, ch, lem1CoreChord, slotT1, slotT2, zChord, c1Chord, c2Chord,
        slotAlpha, slotBeta, slotR, W]
      all_goals try (split_ifs <;> dsimp <;> omega)
      all_goals omega
    intro u1 u2 he
    have ⟨hv1, hb1⟩ := hval u1
    have ⟨hv2, hb2⟩ := hval u2
    rw [hv1, hv2] at he
    have hs : (info u1).1 = (info u2).1 :=
      hslot_eq (by omega) (by omega)
    have ho : (info u1).2 = (info u2).2 := by rw [hs] at he; omega
    -- Case-split `u1` and `u2`; `omega` kills all mismatched zones/residues immediately!
    rcases u1 with (v1 | v1 | ⟨p1, j1⟩ | ⟨p1, j1, a1⟩ | ⟨p1, j1, a1⟩) |
      (v1 | v1 | ⟨p1, j1⟩ | ⟨p1, j1, a1⟩ | ⟨p1, j1, a1⟩) <;>
    rcases u2 with (v2 | v2 | ⟨p2, j2⟩ | ⟨p2, j2, a2⟩ | ⟨p2, j2, a2⟩) |
      (v2 | v2 | ⟨p2, j2⟩ | ⟨p2, j2, a2⟩ | ⟨p2, j2, a2⟩)
    all_goals dsimp [info] at hs ho
    all_goals try (split_ifs at hs ho)
    all_goals try (dsimp at hs ho)
    all_goals try (have := p1.2)
    all_goals try (have := p2.2)
    all_goals try (have := j1.2)
    all_goals try (have := j2.2)
    all_goals try (have := a1.2)
    all_goals try (have := a2.2)
    all_goals try omega
    · exact congrArg (Sum.inl ∘ Lem1Core.g1) (hll v1 v2 (Fin.ext hs))
    · exact (hlr_ne v1 v2 (Fin.ext hs)).elim
    · exact congrArg (Sum.inl ∘ Lem1Core.g2) (hll v1 v2 (Fin.ext hs))
    · exact (hlr_ne v1 v2 (Fin.ext hs)).elim
    · cases Fin.ext hs; cases Fin.ext (show j1.1 = j2.1 by omega); rfl
    · cases Fin.ext hs; cases Fin.ext (show j1.1 = j2.1 by omega)
      cases Fin.ext (show a1.1 = a2.1 by omega); rfl
    · cases Fin.ext (show p1.1 = p2.1 by omega)
      cases Fin.ext (show j1.1 = j2.1 by omega)
      cases Fin.ext (show a1.1 = a2.1 by omega); rfl
    · cases Fin.ext (show p1.1 = p2.1 by omega)
      cases Fin.ext (show j1.1 = j2.1 by omega)
      cases Fin.ext (show a1.1 = a2.1 by omega); rfl
    · exact (hlr_ne v2 v1 (Fin.ext hs.symm)).elim
    · exact congrArg (Sum.inr ∘ Lem1Core.g1) (hrr v1 v2 (Fin.ext hs))
    · exact (hlr_ne v2 v1 (Fin.ext hs.symm)).elim
    · exact congrArg (Sum.inr ∘ Lem1Core.g2) (hrr v1 v2 (Fin.ext hs))
    · cases Fin.ext hs; cases Fin.ext (show j1.1 = j2.1 by omega); rfl
    · cases Fin.ext hs; cases Fin.ext (show j1.1 = j2.1 by omega)
      cases Fin.ext (show a1.1 = a2.1 by omega); rfl
    · cases Fin.ext hs; cases Fin.ext (show j1.1 = j2.1 by omega)
      cases Fin.ext (show a1.1 = a2.1 by omega); rfl
    · cases Fin.ext (show p1.1 = p2.1 by omega)
      cases Fin.ext (show j1.1 = j2.1 by omega)
      cases Fin.ext (show a1.1 = a2.1 by omega); rfl
    · cases Fin.ext hs; cases Fin.ext (show j1.1 = j2.1 by omega)
      cases Fin.ext (show a1.1 = a2.1 by omega); rfl
  exact ⟨hpos_lt,
    fun x y h ↦ Sum.inl.inj (@hend_inj (.inl x) (.inl y) h),
    fun x y h ↦ Sum.inr.inj (@hend_inj (.inr x) (.inr y) h),
    fun x y h ↦ by cases @hend_inj (.inl x) (.inr y) h⟩

/-- Exact crossing characterization and validity of Steps 1–3 (`lem1CoreChord`). -/
lemma lem1CoreChord_cross_iff {n : ℕ} (hn : 2 ≤ n) (lp rp : Fin n → Fin (2 * n))
    (hlr : ∀ v : Fin n, (lp v).1 < (rp v).1)
    (hinj : Function.Injective (Sum.elim lp rp)) :
    let ch := lem1CoreChord lp rp
    let adjG (u v : Fin n) : Prop :=
      chordsCross ((lp u).1, (rp u).1) ((lp v).1, (rp v).1) = true
    let inc (v : Fin n) (p : Fin (2 * n)) : Prop := p = lp v ∨ p = rp v
    (∀ x : Lem1Core n, 1 ≤ (ch x).1 ∧ (ch x).1 < (ch x).2) ∧
    (∀ x y : Lem1Core n, (ch x).1 = (ch y).1 → x = y) ∧
    (∀ x y : Lem1Core n, (ch x).2 = (ch y).2 → x = y) ∧
    (∀ x y : Lem1Core n, (ch x).1 ≠ (ch y).2) ∧
    (∀ x y : Lem1Core n, chordsCross (ch x) (ch y) = true ↔
      match x, y with
      | .g1 u, .g1 v => adjG u v
      | .g2 u, .g2 v => adjG u v
      | .g1 u, .g2 v => u = v ∨ adjG u v
      | .g2 u, .g1 v => u = v ∨ adjG u v
      | .g1 v, .z p _ | .z p _, .g1 v | .g2 v, .z p _ | .z p _, .g2 v => inc v p
      | .z p j, .c1 p' j' _ | .c1 p' j' _, .z p j => p = p' ∧ j = j'
      | .z p j, .c2 p' j' _ | .c2 p' j' _, .z p j => p = p' ∧ j = j'
      | .c1 p j a, .c1 p' j' b =>
          p = p' ∧ ((j = j' ∧ a ≠ b) ∨ j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1)
      | .c2 p j a, .c2 p' j' b =>
          p = p' ∧ ((j = j' ∧ a ≠ b) ∨ j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1)
      | .c2 p j _, .c1 p' j' _ | .c1 p' j' _, .c2 p j _ =>
          j.1 = 2 * n ∧ j'.1 = 2 * n ∧ p'.1 = (p.1 + 1) % (2 * n)
      | _, _ => False) := by
  intro ch adjG inc
  obtain ⟨hpos_lt, hll_c, hrr_c, hlr_c⟩ := lem1CoreChord_endpoints hn lp rp hlr hinj
  refine ⟨hpos_lt, hll_c, hrr_c, hlr_c, ?_⟩
  have hll (u v : Fin n) (h : lp u = lp v) : u = v := Sum.inl.inj (@hinj (.inl u) (.inl v) h)
  have hrr (u v : Fin n) (h : rp u = rp v) : u = v := Sum.inr.inj (@hinj (.inr u) (.inr v) h)
  have hlr_ne (u v : Fin n) : lp u ≠ rp v := fun h ↦ by cases @hinj (.inl u) (.inr v) h
  set W := 20 * (2 * n + 1) + 60
  have hslot_step (p q : ℕ) (hpq : p < q) : slotL n p + W ≤ slotL n q := by
    have hmul : (p + 1) * W ≤ q * W := Nat.mul_le_mul_right W hpq
    rw [Nat.add_mul, Nat.one_mul] at hmul
    unfold slotL; change 100 + p * W + W ≤ 100 + q * W; omega
  -- Helper: order between `slotT_α(p)` and `slotT_β(q)` for `p ≠ q`
  have hslot_lt {p q o1 o2 : ℕ} (hpq : p < q) (ho1 : o1 < W) :
      slotL n p + o1 < slotL n q + o2 := by
    have := hslot_step p q hpq; omega
  have hT_lt {p q : ℕ} (hne : p ≠ q) (d1 d2 : ℕ) (hd1 : d1 ≤ 22) (hd2 : d2 ≤ 22) :
      slotL n p + 10 * (2 * n + 1) + d1 < slotL n q + 10 * (2 * n + 1) + d2 ↔ p < q := by
    refine ⟨fun h ↦ ?_, fun h ↦ by have := hslot_step p q h; omega⟩
    by_contra hge
    have hgt : q < p := by omega
    have := hslot_step q p hgt; omega
  -- Helper: no crossing when `b` is strictly inside or strictly outside `a`
  have hno_cross_disj {a b : ℕ × ℕ} (ha : a.1 < a.2) (hb : b.1 < b.2)
      (h : a.2 < b.1 ∨ b.2 < a.1 ∨ (a.1 < b.1 ∧ b.2 < a.2) ∨ (b.1 < a.1 ∧ a.2 < b.2)) :
      chordsCross a b = false := by
    apply Bool.eq_false_iff.mpr; rw [ne_eq, chordsCross_eq_true_iff]; omega
  have hslot_disj {p q : ℕ} {a b : ℕ × ℕ} (ha : a.1 < a.2) (hb : b.1 < b.2)
      (hpq : p ≠ q)
      (ha1 : slotL n p ≤ a.1) (ha2 : a.2 < slotL n p + W)
      (hb1 : slotL n q ≤ b.1) (hb2 : b.2 < slotL n q + W) :
      chordsCross a b = false := by
    refine hno_cross_disj ha hb ?_
    rcases lt_or_gt_of_ne hpq with h | h
    · exact .inl (by have := hslot_step p q h; omega)
    · exact .inr (.inl (by have := hslot_step q p h; omega))
  have htwin_vs_slot {l r p : ℕ} {b : ℕ × ℕ} (hb : b.1 < b.2)
      (hlr' : l < r) (hpl : p ≠ l) (hpr : p ≠ r) (d : ℕ) (hd : d ≤ 22)
      (hb1 : slotL n p ≤ b.1) (hb2 : b.2 < slotL n p + W) :
      chordsCross (slotL n l + 10 * (2 * n + 1) + d, slotL n r + 10 * (2 * n + 1) + d) b =
        false := by
    have ha : slotL n l + 10 * (2 * n + 1) + d < slotL n r + 10 * (2 * n + 1) + d := by
      have := hslot_step l r hlr'; omega
    refine hno_cross_disj ha hb ?_
    by_cases h1 : p < l
    · exact .inr (.inl (by have := hslot_step p l h1; omega))
    · by_cases h2 : p < r
      · exact .inr (.inr (.inl ⟨by have := hslot_step l p (by omega); omega,
          by have := hslot_step p r h2; omega⟩))
      · exact .inl (by have := hslot_step r p (by omega); omega)
  -- Wrap-around chord `w_a = (slotL n 0 + 8 + a, slotBeta n (2n-1) (2n) - 10 + a)` encloses
  -- every chord in `[slotL n 0 + 14, slotBeta n (2n-1) (2n) - 14]`
  have hwrap_encl (a : Fin 3) {b : ℕ × ℕ} (hb : b.1 < b.2)
      (h1 : slotL n 0 + 14 ≤ b.1) (h2 : b.2 ≤ slotBeta n (2 * n - 1) (2 * n) - 14) :
      chordsCross (slotL n 0 + 8 + a.1, slotBeta n (2 * n - 1) (2 * n) - 10 + a.1) b = false := by
    have := hslot_step 0 (2 * n - 1) (by omega)
    have := a.2
    refine hno_cross_disj (by dsimp [slotBeta, slotR] at *; omega) hb
      (.inr (.inr (.inl ⟨by omega, by omega⟩)))
  -- Bridge chord `br_{p, a} = (slotBeta n p (2n) - 10 + a, slotL n (p+1) + 8 + a)` (`p+1 < 2n`)
  have hbridge_vs_twin {l r p : ℕ} (hp : p + 1 < 2 * n) (hlr' : l < r) (a : Fin 3)
      (d : ℕ) (hd : d ≤ 22) :
      chordsCross (slotBeta n p (2 * n) - 10 + a.1, slotL n (p + 1) + 8 + a.1)
        (slotL n l + 10 * (2 * n + 1) + d, slotL n r + 10 * (2 * n + 1) + d) = false := by
    have hsp := hslot_step p (p + 1) (by omega)
    have ha := a.2
    refine hno_cross_disj (by dsimp [slotBeta, slotR] at *; omega)
      (by have := hslot_step l r hlr'; omega) ?_
    by_cases h1 : r ≤ p
    · have : slotL n r ≤ slotL n p := by
        rcases eq_or_lt_of_le h1 with rfl | h
        · exact le_rfl
        · have := hslot_step r p h; omega
      exact .inr (.inl (by dsimp [slotBeta, slotR]; omega))
    · by_cases h2 : p + 1 ≤ l
      · have : slotL n (p + 1) ≤ slotL n l := by
          rcases eq_or_lt_of_le h2 with rfl | h
          · exact le_rfl
          · have := hslot_step (p + 1) l h; omega
        exact .inl (by omega)
      · have hlp : slotL n l ≤ slotL n p := by
          rcases eq_or_lt_of_le (show l ≤ p by omega) with rfl | h
          · exact le_rfl
          · have := hslot_step l p h; omega
        have hrp : slotL n (p + 1) ≤ slotL n r := by
          rcases eq_or_lt_of_le (show p + 1 ≤ r by omega) with rfl | h
          · exact le_rfl
          · have := hslot_step (p + 1) r h; omega
        exact .inr (.inr (.inr ⟨by dsimp [slotBeta, slotR]; omega, by omega⟩))
  -- Symmetric reduction helper so we only check upper-triangular constructor pairs
  have hmain : ∀ x y : Lem1Core n,
      (match x with | .g1 _ => 0 | .g2 _ => 1 | .z _ _ => 2 | .c1 _ _ _ => 3 | .c2 _ _ _ => 4) ≤
      (match y with | .g1 _ => 0 | .g2 _ => 1 | .z _ _ => 2 | .c1 _ _ _ => 3 | .c2 _ _ _ => 4) →
      (chordsCross (ch x) (ch y) = true ↔
        match x, y with
        | .g1 u, .g1 v => adjG u v
        | .g2 u, .g2 v => adjG u v
        | .g1 u, .g2 v => u = v ∨ adjG u v
        | .g2 u, .g1 v => u = v ∨ adjG u v
        | .g1 v, .z p _ | .z p _, .g1 v | .g2 v, .z p _ | .z p _, .g2 v => inc v p
        | .z p j, .c1 p' j' _ | .c1 p' j' _, .z p j => p = p' ∧ j = j'
        | .z p j, .c2 p' j' _ | .c2 p' j' _, .z p j => p = p' ∧ j = j'
        | .c1 p j a, .c1 p' j' b =>
            p = p' ∧ ((j = j' ∧ a ≠ b) ∨ j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1)
        | .c2 p j a, .c2 p' j' b =>
            p = p' ∧ ((j = j' ∧ a ≠ b) ∨ j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1)
        | .c2 p j _, .c1 p' j' _ | .c1 p' j' _, .c2 p j _ =>
            j.1 = 2 * n ∧ j'.1 = 2 * n ∧ p'.1 = (p.1 + 1) % (2 * n)
        | _, _ => False) := by
    intro x y htag
    cases x <;> cases y <;> try (dsimp at htag; omega)
    · -- g1 u vs g1 v
      rename_i u v
      by_cases huv : u = v
      · subst huv; simp [adjG]
      · dsimp [ch, lem1CoreChord, adjG, slotT1]
        simp only [chordsCross_eq_true_iff]
        rw [hT_lt (fun h ↦ huv (hll u v (Fin.ext h))) 21 21 (by omega) (by omega),
            hT_lt (fun h ↦ hlr_ne v u (Fin.ext h)) 21 21 (by omega) (by omega),
            hT_lt (fun h ↦ huv (hrr u v (Fin.ext h))) 21 21 (by omega) (by omega),
            hT_lt (fun h ↦ huv (hll v u (Fin.ext h)).symm) 21 21 (by omega) (by omega),
            hT_lt (fun h ↦ hlr_ne u v (Fin.ext h)) 21 21 (by omega) (by omega),
            hT_lt (fun h ↦ huv (hrr v u (Fin.ext h)).symm) 21 21 (by omega) (by omega)]
    · -- g1 u vs g2 v
      rename_i u v
      by_cases huv : u = v
      · subst huv; simp only [true_or, iff_true]
        rw [chordsCross_eq_true_iff]; left
        have := hslot_step (lp u).1 (rp u).1 (hlr u)
        dsimp [ch, lem1CoreChord, slotT1, slotT2]; omega
      · simp only [huv, false_or, ch, lem1CoreChord, adjG, slotT1, slotT2, chordsCross_eq_true_iff]
        rw [hT_lt (fun h ↦ huv (hll u v (Fin.ext h))) 21 22 (by omega) (by omega),
            hT_lt (fun h ↦ hlr_ne v u (Fin.ext h)) 22 21 (by omega) (by omega),
            hT_lt (fun h ↦ huv (hrr u v (Fin.ext h))) 21 22 (by omega) (by omega),
            hT_lt (fun h ↦ huv (hll v u (Fin.ext h)).symm) 22 21 (by omega) (by omega),
            hT_lt (fun h ↦ hlr_ne u v (Fin.ext h)) 21 22 (by omega) (by omega),
            hT_lt (fun h ↦ huv (hrr v u (Fin.ext h)).symm) 22 21 (by omega) (by omega)]
    · -- g1 v vs z p j
      rename_i v p j; have hj := j.2
      by_cases h1 : p = lp v
      · subst h1; simp only [inc, true_or, iff_true, chordsCross_eq_true_iff]; right
        have := hslot_step (lp v).1 (rp v).1 (hlr v)
        dsimp [ch, lem1CoreChord, slotT1, zChord, slotAlpha, slotBeta, slotR]; omega
      · by_cases h2 : p = rp v
        · subst h2; simp only [inc, or_true, iff_true, chordsCross_eq_true_iff]; left
          have := hslot_step (lp v).1 (rp v).1 (hlr v)
          dsimp [ch, lem1CoreChord, slotT1, zChord, slotAlpha, slotBeta, slotR]; omega
        · simp only [inc, h1, h2, or_self, iff_false]
          have htw := htwin_vs_slot (l := (lp v).1) (r := (rp v).1) (p := p.1)
            (b := ch (.z p j)) (hpos_lt (.z p j)).2 (hlr v) (Fin.val_ne_of_ne h1)
            (Fin.val_ne_of_ne h2) 21 (by omega)
            (by dsimp [ch, lem1CoreChord, zChord, slotAlpha]; omega)
            (by dsimp [ch, lem1CoreChord, zChord, slotBeta, slotR, W]; omega)
          change ¬ chordsCross (slotL n (lp v).1 + 10 * (2 * n + 1) + 21,
            slotL n (rp v).1 + 10 * (2 * n + 1) + 21) (ch (.z p j)) = true
          rw [htw]; simp
    · -- g1 v vs c1 p j a
      rename_i v p j a; have hj := j.2; have ha := a.2
      simp only [iff_false]
      by_cases h1 : p = lp v
      · subst h1; rw [hno_cross_disj (hpos_lt (.g1 v)).2 (hpos_lt (.c1 (lp v) j a)).2
          (.inr (.inl (by dsimp [ch, lem1CoreChord, slotT1, c1Chord, slotAlpha]; omega)))]; simp
      · by_cases h2 : p = rp v
        · subst h2
          have := hslot_step (lp v).1 (rp v).1 (hlr v)
          rw [hno_cross_disj (hpos_lt (.g1 v)).2 (hpos_lt (.c1 (rp v) j a)).2
            (.inr (.inr (.inl ⟨by dsimp [ch, lem1CoreChord, slotT1, c1Chord, slotAlpha]; omega,
              by dsimp [ch, lem1CoreChord, slotT1, c1Chord, slotAlpha]; omega⟩)))]; simp
        · have htw := htwin_vs_slot (l := (lp v).1) (r := (rp v).1) (p := p.1)
            (b := ch (.c1 p j a)) (hpos_lt (.c1 p j a)).2 (hlr v) (Fin.val_ne_of_ne h1)
            (Fin.val_ne_of_ne h2) 21 (by omega)
            (by dsimp [ch, lem1CoreChord, c1Chord, slotAlpha]; omega)
            (by dsimp [ch, lem1CoreChord, c1Chord, slotAlpha, W]; omega)
          change ¬ chordsCross (slotL n (lp v).1 + 10 * (2 * n + 1) + 21,
            slotL n (rp v).1 + 10 * (2 * n + 1) + 21) (ch (.c1 p j a)) = true
          rw [htw]; simp
    · -- g1 v vs c2 p j a
      rename_i v p j a; have hp := p.2; have hj := j.2; have ha := a.2
      simp only [iff_false]
      by_cases hjm : j.1 + 1 < 2 * n + 1
      · have hch : ch (.c2 p j a) = (slotBeta n p.1 j.1 - 10 + a.1, slotBeta n p.1 j.1 + 3 + a.1) :=
          by simp [ch, lem1CoreChord, c2Chord, hjm]
        by_cases h1 : p = lp v
        · subst h1; have := hslot_step (lp v).1 (rp v).1 (hlr v)
          rw [hch, hno_cross_disj (hpos_lt (.g1 v)).2 (by dsimp [slotBeta, slotR]; omega)
            (.inr (.inr (.inl ⟨by dsimp [ch, lem1CoreChord, slotT1, slotBeta, slotR]; omega,
              by dsimp [ch, lem1CoreChord, slotT1, slotBeta, slotR]; omega⟩)))]; simp
        · by_cases h2 : p = rp v
          · subst h2
            rw [hch, hno_cross_disj (hpos_lt (.g1 v)).2 (by dsimp [slotBeta, slotR]; omega)
              (.inl (by dsimp [ch, lem1CoreChord, slotT1, slotBeta, slotR]; omega))]; simp
          · have htw := htwin_vs_slot (l := (lp v).1) (r := (rp v).1) (p := p.1)
              (b := (slotBeta n p.1 j.1 - 10 + a.1, slotBeta n p.1 j.1 + 3 + a.1))
              (by dsimp [slotBeta, slotR]; omega) (hlr v)
              (Fin.val_ne_of_ne h1) (Fin.val_ne_of_ne h2) 21 (by omega)
              (by dsimp [slotBeta, slotR]; omega) (by dsimp [slotBeta, slotR, W]; omega)
            rw [hch]
            change ¬ chordsCross (slotL n (lp v).1 + 10 * (2 * n + 1) + 21,
              slotL n (rp v).1 + 10 * (2 * n + 1) + 21) _ = true
            rw [htw]; simp
      · by_cases hpn : p.1 + 1 < 2 * n
        · have hje : j.1 = 2 * n := by omega
          have hch : ch (.c2 p j a) =
              (slotBeta n p.1 (2 * n) - 10 + a.1, slotL n (p.1 + 1) + 8 + a.1) := by
            dsimp only [ch, lem1CoreChord, c2Chord]
            simp only [hjm, ↓reduceIte, hpn]; rw [hje]
          rw [chordsCross_comm, hch]
          change ¬ chordsCross _ (slotL n (lp v).1 + 10 * (2 * n + 1) + 21,
            slotL n (rp v).1 + 10 * (2 * n + 1) + 21) = true
          rw [hbridge_vs_twin hpn (hlr v) a 21 (by omega)]; simp
        · have hje : j.1 = 2 * n := by omega
          have hpe : p.1 = 2 * n - 1 := by omega
          have hch : ch (.c2 p j a) =
              (slotL n 0 + 8 + a.1, slotBeta n (2 * n - 1) (2 * n) - 10 + a.1) := by
            dsimp only [ch, lem1CoreChord, c2Chord]
            simp only [hjm, ↓reduceIte, hpn]; rw [hje, hpe]
          have h0l : slotL n 0 ≤ slotL n (lp v).1 := by
            rcases Nat.eq_zero_or_pos (lp v).1 with h | h
            · rw [h]
            · have := hslot_step 0 (lp v).1 h; omega
          have hrn : slotL n (rp v).1 ≤ slotL n (2 * n - 1) := by
            have hr2 := (rp v).2
            rcases eq_or_lt_of_le (show (rp v).1 ≤ 2 * n - 1 by omega) with h | h
            · rw [h]
            · have := hslot_step (rp v).1 (2 * n - 1) h; omega
          rw [chordsCross_comm, hch, hwrap_encl a (hpos_lt (.g1 v)).2
            (by dsimp [ch, lem1CoreChord, slotT1]; omega)
            (by dsimp [ch, lem1CoreChord, slotT1, slotBeta, slotR]; omega)]; simp
    · -- g2 u vs g2 v
      rename_i u v
      by_cases huv : u = v
      · subst huv; simp [adjG]
      · dsimp [ch, lem1CoreChord, adjG, slotT2]
        simp only [chordsCross_eq_true_iff]
        rw [hT_lt (fun h ↦ huv (hll u v (Fin.ext h))) 22 22 (by omega) (by omega),
            hT_lt (fun h ↦ hlr_ne v u (Fin.ext h)) 22 22 (by omega) (by omega),
            hT_lt (fun h ↦ huv (hrr u v (Fin.ext h))) 22 22 (by omega) (by omega),
            hT_lt (fun h ↦ huv (hll v u (Fin.ext h)).symm) 22 22 (by omega) (by omega),
            hT_lt (fun h ↦ hlr_ne u v (Fin.ext h)) 22 22 (by omega) (by omega),
            hT_lt (fun h ↦ huv (hrr v u (Fin.ext h)).symm) 22 22 (by omega) (by omega)]
    · -- g2 v vs z p j
      rename_i v p j; have hj := j.2
      by_cases h1 : p = lp v
      · subst h1; simp only [inc, true_or, iff_true, chordsCross_eq_true_iff]; right
        have := hslot_step (lp v).1 (rp v).1 (hlr v)
        dsimp [ch, lem1CoreChord, slotT2, zChord, slotAlpha, slotBeta, slotR]; omega
      · by_cases h2 : p = rp v
        · subst h2; simp only [inc, or_true, iff_true, chordsCross_eq_true_iff]; left
          have := hslot_step (lp v).1 (rp v).1 (hlr v)
          dsimp [ch, lem1CoreChord, slotT2, zChord, slotAlpha, slotBeta, slotR]; omega
        · simp only [inc, h1, h2, or_self, iff_false]
          have htw := htwin_vs_slot (l := (lp v).1) (r := (rp v).1) (p := p.1)
            (b := ch (.z p j)) (hpos_lt (.z p j)).2 (hlr v) (Fin.val_ne_of_ne h1)
            (Fin.val_ne_of_ne h2) 22 (by omega)
            (by dsimp [ch, lem1CoreChord, zChord, slotAlpha]; omega)
            (by dsimp [ch, lem1CoreChord, zChord, slotBeta, slotR, W]; omega)
          change ¬ chordsCross (slotL n (lp v).1 + 10 * (2 * n + 1) + 22,
            slotL n (rp v).1 + 10 * (2 * n + 1) + 22) (ch (.z p j)) = true
          rw [htw]; simp
    · -- g2 v vs c1 p j a
      rename_i v p j a; have hj := j.2; have ha := a.2
      simp only [iff_false]
      by_cases h1 : p = lp v
      · subst h1; rw [hno_cross_disj (hpos_lt (.g2 v)).2 (hpos_lt (.c1 (lp v) j a)).2
          (.inr (.inl (by dsimp [ch, lem1CoreChord, slotT2, c1Chord, slotAlpha]; omega)))]; simp
      · by_cases h2 : p = rp v
        · subst h2
          have := hslot_step (lp v).1 (rp v).1 (hlr v)
          rw [hno_cross_disj (hpos_lt (.g2 v)).2 (hpos_lt (.c1 (rp v) j a)).2
            (.inr (.inr (.inl ⟨by dsimp [ch, lem1CoreChord, slotT2, c1Chord, slotAlpha]; omega,
              by dsimp [ch, lem1CoreChord, slotT2, c1Chord, slotAlpha]; omega⟩)))]; simp
        · have htw := htwin_vs_slot (l := (lp v).1) (r := (rp v).1) (p := p.1)
            (b := ch (.c1 p j a)) (hpos_lt (.c1 p j a)).2 (hlr v) (Fin.val_ne_of_ne h1)
            (Fin.val_ne_of_ne h2) 22 (by omega)
            (by dsimp [ch, lem1CoreChord, c1Chord, slotAlpha]; omega)
            (by dsimp [ch, lem1CoreChord, c1Chord, slotAlpha, W]; omega)
          change ¬ chordsCross (slotL n (lp v).1 + 10 * (2 * n + 1) + 22,
            slotL n (rp v).1 + 10 * (2 * n + 1) + 22) (ch (.c1 p j a)) = true
          rw [htw]; simp
    · -- g2 v vs c2 p j a
      rename_i v p j a; have hp := p.2; have hj := j.2; have ha := a.2
      simp only [iff_false]
      by_cases hjm : j.1 + 1 < 2 * n + 1
      · have hch : ch (.c2 p j a) = (slotBeta n p.1 j.1 - 10 + a.1, slotBeta n p.1 j.1 + 3 + a.1) :=
          by simp [ch, lem1CoreChord, c2Chord, hjm]
        by_cases h1 : p = lp v
        · subst h1; have := hslot_step (lp v).1 (rp v).1 (hlr v)
          rw [hch, hno_cross_disj (hpos_lt (.g2 v)).2 (by dsimp [slotBeta, slotR]; omega)
            (.inr (.inr (.inl ⟨by dsimp [ch, lem1CoreChord, slotT2, slotBeta, slotR]; omega,
              by dsimp [ch, lem1CoreChord, slotT2, slotBeta, slotR]; omega⟩)))]; simp
        · by_cases h2 : p = rp v
          · subst h2
            rw [hch, hno_cross_disj (hpos_lt (.g2 v)).2 (by dsimp [slotBeta, slotR]; omega)
              (.inl (by dsimp [ch, lem1CoreChord, slotT2, slotBeta, slotR]; omega))]; simp
          · have htw := htwin_vs_slot (l := (lp v).1) (r := (rp v).1) (p := p.1)
              (b := (slotBeta n p.1 j.1 - 10 + a.1, slotBeta n p.1 j.1 + 3 + a.1))
              (by dsimp [slotBeta, slotR]; omega) (hlr v)
              (Fin.val_ne_of_ne h1) (Fin.val_ne_of_ne h2) 22 (by omega)
              (by dsimp [slotBeta, slotR]; omega) (by dsimp [slotBeta, slotR, W]; omega)
            rw [hch]
            change ¬ chordsCross (slotL n (lp v).1 + 10 * (2 * n + 1) + 22,
              slotL n (rp v).1 + 10 * (2 * n + 1) + 22) _ = true
            rw [htw]; simp
      · by_cases hpn : p.1 + 1 < 2 * n
        · have hje : j.1 = 2 * n := by omega
          have hch : ch (.c2 p j a) =
              (slotBeta n p.1 (2 * n) - 10 + a.1, slotL n (p.1 + 1) + 8 + a.1) := by
            dsimp only [ch, lem1CoreChord, c2Chord]
            simp only [hjm, ↓reduceIte, hpn]; rw [hje]
          rw [chordsCross_comm, hch]
          change ¬ chordsCross _ (slotL n (lp v).1 + 10 * (2 * n + 1) + 22,
            slotL n (rp v).1 + 10 * (2 * n + 1) + 22) = true
          rw [hbridge_vs_twin hpn (hlr v) a 22 (by omega)]; simp
        · have hje : j.1 = 2 * n := by omega
          have hpe : p.1 = 2 * n - 1 := by omega
          have hch : ch (.c2 p j a) =
              (slotL n 0 + 8 + a.1, slotBeta n (2 * n - 1) (2 * n) - 10 + a.1) := by
            dsimp only [ch, lem1CoreChord, c2Chord]
            simp only [hjm, ↓reduceIte, hpn]; rw [hje, hpe]
          have h0l : slotL n 0 ≤ slotL n (lp v).1 := by
            rcases Nat.eq_zero_or_pos (lp v).1 with h | h
            · rw [h]
            · have := hslot_step 0 (lp v).1 h; omega
          have hrn : slotL n (rp v).1 ≤ slotL n (2 * n - 1) := by
            have hr2 := (rp v).2
            rcases eq_or_lt_of_le (show (rp v).1 ≤ 2 * n - 1 by omega) with h | h
            · rw [h]
            · have := hslot_step (rp v).1 (2 * n - 1) h; omega
          rw [chordsCross_comm, hch, hwrap_encl a (hpos_lt (.g2 v)).2
            (by dsimp [ch, lem1CoreChord, slotT2]; omega)
            (by dsimp [ch, lem1CoreChord, slotT2, slotBeta, slotR]; omega)]; simp
    · -- z p j vs z p' j'
      rename_i p j p' j'; have hj := j.2; have hj' := j'.2
      simp only [iff_false]
      by_cases hpp : p = p'
      · subst hpp; rw [chordsCross_eq_true_iff]
        dsimp [ch, lem1CoreChord, zChord, slotAlpha, slotBeta, slotR]; omega
      · rw [hslot_disj (hpos_lt _).2 (hpos_lt _).2 (Fin.val_ne_of_ne hpp)
          (by dsimp [ch, lem1CoreChord, zChord, slotAlpha]; omega)
          (by dsimp [ch, lem1CoreChord, zChord, slotBeta, slotR, W]; omega)
          (by dsimp [ch, lem1CoreChord, zChord, slotAlpha]; omega)
          (by dsimp [ch, lem1CoreChord, zChord, slotBeta, slotR, W]; omega)]; simp
    · -- z p j vs c1 p' j' a
      rename_i p j p' j' a; have hj := j.2; have hj' := j'.2; have ha := a.2
      by_cases hpp : p = p'
      · subst hpp; simp only [true_and, chordsCross_eq_true_iff, Fin.ext_iff]
        dsimp [ch, lem1CoreChord, zChord, c1Chord, slotAlpha, slotBeta, slotR]; omega
      · simp only [hpp, false_and, iff_false]
        rw [hslot_disj (hpos_lt _).2 (hpos_lt _).2 (Fin.val_ne_of_ne hpp)
          (by dsimp [ch, lem1CoreChord, zChord, slotAlpha]; omega)
          (by dsimp [ch, lem1CoreChord, zChord, slotBeta, slotR, W]; omega)
          (by dsimp [ch, lem1CoreChord, c1Chord, slotAlpha]; omega)
          (by dsimp [ch, lem1CoreChord, c1Chord, slotAlpha, W]; omega)]; simp
    · -- z p j vs c2 p' j' a
      rename_i p j p' j' a
      have hp := p.2; have hp' := p'.2; have hj := j.2; have hj' := j'.2; have ha := a.2
      by_cases hjm : j'.1 + 1 < 2 * n + 1
      · have hch : ch (.c2 p' j' a) =
            (slotBeta n p'.1 j'.1 - 10 + a.1, slotBeta n p'.1 j'.1 + 3 + a.1) := by
          simp [ch, lem1CoreChord, c2Chord, hjm]
        by_cases hpp : p = p'
        · subst hpp; rw [hch]; simp only [true_and, chordsCross_eq_true_iff, Fin.ext_iff]
          dsimp [ch, lem1CoreChord, zChord, slotAlpha, slotBeta, slotR]; omega
        · simp only [hpp, false_and, iff_false]; rw [hch]
          rw [hslot_disj (p := p.1) (q := p'.1) (hpos_lt _).2 (by dsimp [slotBeta, slotR]; omega)
            (Fin.val_ne_of_ne hpp)
            (by dsimp [ch, lem1CoreChord, zChord, slotAlpha]; omega)
            (by dsimp [ch, lem1CoreChord, zChord, slotBeta, slotR, W]; omega)
            (by dsimp [slotBeta, slotR]; omega)
            (by dsimp [slotBeta, slotR, W]; omega)]; simp
      · have hje' : j'.1 = 2 * n := by omega
        by_cases hpn : p'.1 + 1 < 2 * n
        · have hch : ch (.c2 p' j' a) =
              (slotBeta n p'.1 (2 * n) - 10 + a.1, slotL n (p'.1 + 1) + 8 + a.1) := by
            dsimp only [ch, lem1CoreChord, c2Chord]
            simp only [hjm, ↓reduceIte, hpn]; rw [hje']
          have hsp := hslot_step p'.1 (p'.1 + 1) (by omega)
          rw [hch]
          by_cases hpp : p = p'
          · subst hpp; simp only [true_and, chordsCross_eq_true_iff, Fin.ext_iff, hje']
            dsimp [ch, lem1CoreChord, zChord, slotAlpha, slotBeta, slotR] at *; omega
          · simp only [hpp, false_and, iff_false, chordsCross_eq_true_iff]
            have hne : p.1 ≠ p'.1 := Fin.val_ne_of_ne hpp
            rcases lt_or_gt_of_ne hne with hlt' | hgt'
            · have := hslot_step p.1 p'.1 hlt'
              dsimp [ch, lem1CoreChord, zChord, slotAlpha, slotBeta, slotR] at *; omega
            · have hle : slotL n (p'.1 + 1) ≤ slotL n p.1 := by
                rcases eq_or_lt_of_le (show p'.1 + 1 ≤ p.1 by omega) with h | h
                · rw [h]
                · have := hslot_step (p'.1 + 1) p.1 h; omega
              dsimp [ch, lem1CoreChord, zChord, slotAlpha, slotBeta, slotR] at *; omega
        · have hpe' : p'.1 = 2 * n - 1 := by omega
          have hch : ch (.c2 p' j' a) =
              (slotL n 0 + 8 + a.1, slotBeta n (2 * n - 1) (2 * n) - 10 + a.1) := by
            dsimp only [ch, lem1CoreChord, c2Chord]
            simp only [hjm, ↓reduceIte, hpn]; rw [hje', hpe']
          rw [hch]
          have h0p : slotL n 0 ≤ slotL n p.1 := by
            rcases Nat.eq_zero_or_pos p.1 with h | h
            · rw [h]
            · have := hslot_step 0 p.1 h; omega
          by_cases hpp : p = p'
          · subst hpp; simp only [true_and, chordsCross_eq_true_iff, Fin.ext_iff, hje']
            have := hslot_step 0 (2 * n - 1) (by omega)
            dsimp [ch, lem1CoreChord, zChord, slotAlpha, slotBeta, slotR]
            rw [hpe']; dsimp [slotBeta, slotR] at *; omega
          · simp only [hpp, false_and, iff_false]
            have hlt' : p.1 < 2 * n - 1 := by have := Fin.val_ne_of_ne hpp; omega
            have := hslot_step p.1 (2 * n - 1) hlt'
            rw [chordsCross_comm, hwrap_encl a (hpos_lt (.z p j)).2
              (by dsimp [ch, lem1CoreChord, zChord, slotAlpha]; omega)
              (by dsimp [ch, lem1CoreChord, zChord, slotBeta, slotR]; omega)]; simp
    · -- c1 p j a vs c1 p' j' b
      rename_i p j a p' j' b
      have hj := j.2; have hj' := j'.2; have ha := a.2; have hb := b.2
      by_cases hpp : p = p'
      · subst hpp; simp only [true_and, chordsCross_eq_true_iff, Fin.ext_iff, ne_eq]
        dsimp [ch, lem1CoreChord, c1Chord, slotAlpha]; omega
      · simp only [hpp, false_and, iff_false]
        rw [hslot_disj (hpos_lt _).2 (hpos_lt _).2 (Fin.val_ne_of_ne hpp)
          (by dsimp [ch, lem1CoreChord, c1Chord, slotAlpha]; omega)
          (by dsimp [ch, lem1CoreChord, c1Chord, slotAlpha, W]; omega)
          (by dsimp [ch, lem1CoreChord, c1Chord, slotAlpha]; omega)
          (by dsimp [ch, lem1CoreChord, c1Chord, slotAlpha, W]; omega)]; simp
    · -- c1 p' j' b vs c2 p j a
      rename_i p' j' b p j a
      have hp := p.2; have hp' := p'.2; have hj := j.2; have hj' := j'.2
      have ha := a.2; have hb := b.2
      by_cases hjm : j.1 + 1 < 2 * n + 1
      · have hch : ch (.c2 p j a) =
            (slotBeta n p.1 j.1 - 10 + a.1, slotBeta n p.1 j.1 + 3 + a.1) := by
          simp [ch, lem1CoreChord, c2Chord, hjm]
        have hfalse : ¬ (j.1 = 2 * n ∧ j'.1 = 2 * n ∧ p'.1 = (p.1 + 1) % (2 * n)) := by omega
        simp only [hfalse, iff_false]; rw [hch]
        by_cases hpp : p' = p
        · subst hpp; rw [chordsCross_eq_true_iff]
          dsimp [ch, lem1CoreChord, c1Chord, slotAlpha, slotBeta, slotR]; omega
        · rw [hslot_disj (p := p'.1) (q := p.1) (hpos_lt _).2 (by dsimp [slotBeta, slotR]; omega)
            (Fin.val_ne_of_ne hpp)
            (by dsimp [ch, lem1CoreChord, c1Chord, slotAlpha]; omega)
            (by dsimp [ch, lem1CoreChord, c1Chord, slotAlpha, W]; omega)
            (by dsimp [slotBeta, slotR]; omega)
            (by dsimp [slotBeta, slotR, W]; omega)]; simp
      · have hje : j.1 = 2 * n := by omega
        by_cases hpn : p.1 + 1 < 2 * n
        · have hmod : (p.1 + 1) % (2 * n) = p.1 + 1 := Nat.mod_eq_of_lt hpn
          have hch : ch (.c2 p j a) =
              (slotBeta n p.1 (2 * n) - 10 + a.1, slotL n (p.1 + 1) + 8 + a.1) := by
            dsimp only [ch, lem1CoreChord, c2Chord]
            simp only [hjm, ↓reduceIte, hpn]; rw [hje]
          have hsp := hslot_step p.1 (p.1 + 1) (by omega)
          dsimp only; rw [hch, hmod]; simp only [hje, true_and, chordsCross_eq_true_iff]
          by_cases hpp : p'.1 = p.1 + 1
          · simp only [hpp, and_true]; dsimp [ch, lem1CoreChord, c1Chord, slotAlpha]
            rw [hpp]; dsimp [slotBeta, slotR] at *; omega
          · simp only [hpp, and_false, iff_false]
            by_cases hle : p'.1 ≤ p.1
            · have : slotL n p'.1 ≤ slotL n p.1 := by
                rcases eq_or_lt_of_le hle with h | h
                · rw [h]
                · have := hslot_step p'.1 p.1 h; omega
              dsimp [ch, lem1CoreChord, c1Chord, slotAlpha, slotBeta, slotR] at *; omega
            · have := hslot_step (p.1 + 1) p'.1 (by omega)
              dsimp [ch, lem1CoreChord, c1Chord, slotAlpha, slotBeta, slotR] at *; omega
        · have hpe : p.1 = 2 * n - 1 := by omega
          have hmod : (p.1 + 1) % (2 * n) = 0 := by
            rw [show p.1 + 1 = 2 * n by omega, Nat.mod_self]
          have hch : ch (.c2 p j a) =
              (slotL n 0 + 8 + a.1, slotBeta n (2 * n - 1) (2 * n) - 10 + a.1) := by
            dsimp only [ch, lem1CoreChord, c2Chord]
            simp only [hjm, ↓reduceIte, hpn]; rw [hje, hpe]
          dsimp only; rw [hch, hmod]; simp only [hje, true_and]
          by_cases hp0 : p'.1 = 0
          · simp only [hp0, and_true, chordsCross_eq_true_iff]
            have := hslot_step 0 (2 * n - 1) (by omega)
            dsimp [ch, lem1CoreChord, c1Chord, slotAlpha]; rw [hp0]
            dsimp [slotBeta, slotR] at *; omega
          · simp only [hp0, and_false, iff_false]
            have h1 := hslot_step 0 p'.1 (by omega)
            have h2 : slotL n p'.1 ≤ slotL n (2 * n - 1) := by
              rcases eq_or_lt_of_le (show p'.1 ≤ 2 * n - 1 by omega) with h | h
              · rw [h]
              · have := hslot_step p'.1 (2 * n - 1) h; omega
            rw [chordsCross_comm, hwrap_encl a (hpos_lt (.c1 p' j' b)).2
              (by dsimp [ch, lem1CoreChord, c1Chord, slotAlpha]; omega)
              (by dsimp [ch, lem1CoreChord, c1Chord, slotAlpha, slotBeta, slotR]; omega)]; simp
    · -- c2 p j a vs c2 p' j' b
      rename_i p j a p' j' b
      have hp := p.2; have hp' := p'.2; have hj := j.2; have hj' := j'.2
      have ha := a.2; have hb := b.2
      by_cases hpp : p = p'
      · subst hpp; simp only [true_and, chordsCross_eq_true_iff, Fin.ext_iff, ne_eq]
        dsimp [ch, lem1CoreChord, c2Chord]
        have hs0 := hslot_step 0 p.1
        have hs1 := hslot_step p.1 (p.1 + 1) (by omega)
        split_ifs <;> dsimp [slotBeta, slotR] at * <;>
          (try have := hs0 (by omega)) <;> omega
      · simp only [hpp, false_and, iff_false]
        have hne : p.1 ≠ p'.1 := Fin.val_ne_of_ne hpp
        -- Show `chordsCross (ch (.c2 p j a)) (ch (.c2 p' j' b)) = false` for `p ≠ p'`
        have hc2_diff : ∀ (q1 q2 : Fin (2 * n)) (i1 i2 : Fin (2 * n + 1)) (e1 e2 : Fin 3),
            q1.1 < q2.1 → chordsCross (c2Chord n q1.1 i1.1 e1.1) (c2Chord n q2.1 i2.1 e2.1) =
              false := by
          intro q1 q2 i1 i2 e1 e2 hlt'
          have hq1 := q1.2; have hq2 := q2.2; have hi1 := i1.2; have hi2 := i2.2
          have he1 := e1.2; have he2 := e2.2
          have hq1_lt : q1.1 + 1 < 2 * n := by omega
          have h12 : slotL n (q1.1 + 1) ≤ slotL n q2.1 := by
            rcases eq_or_lt_of_le (show q1.1 + 1 ≤ q2.1 by omega) with h | h
            · rw [h]
            · have := hslot_step (q1.1 + 1) q2.1 h; omega
          have hs1 := hslot_step q1.1 (q1.1 + 1) (by omega)
          have h01 : slotL n 0 ≤ slotL n q1.1 := by
            rcases Nat.eq_zero_or_pos q1.1 with h | h
            · rw [h]
            · have := hslot_step 0 q1.1 h; omega
          apply Bool.eq_false_iff.mpr; rw [ne_eq, chordsCross_eq_true_iff]
          dsimp [c2Chord]
          split_ifs with g1 g2 g3
          · dsimp [slotBeta, slotR] at *; omega
          · have hs2 := hslot_step q2.1 (q2.1 + 1) (by omega)
            dsimp [slotBeta, slotR] at *; omega
          · dsimp [slotBeta, slotR] at *; omega
          · dsimp [slotBeta, slotR] at *; omega
          · have hs2 := hslot_step q2.1 (q2.1 + 1) (by omega)
            dsimp [slotBeta, slotR] at *; omega
          · dsimp [slotBeta, slotR] at *; omega
        rcases lt_or_gt_of_ne hne with h | h
        · change ¬ chordsCross (c2Chord _ _ _ _) (c2Chord _ _ _ _) = true
          rw [hc2_diff p p' j j' a b h]; simp
        · rw [chordsCross_comm]
          change ¬ chordsCross (c2Chord _ _ _ _) (c2Chord _ _ _ _) = true
          rw [hc2_diff p' p j' j b a h]; simp
  intro x y
  let tg : Lem1Core n → ℕ
    | .g1 _ => 0 | .g2 _ => 1 | .z _ _ => 2 | .c1 _ _ _ => 3 | .c2 _ _ _ => 4
  by_cases h : tg x ≤ tg y
  · exact hmain x y h
  · rw [chordsCross_comm, hmain y x (by dsimp [tg] at h; omega)]
    cases x <;> cases y <;> try (dsimp [tg] at h; omega)
    all_goals try rfl
    exact or_congr eq_comm (by dsimp only [adjG]; rw [chordsCross_comm])

/-- Bijection between `Lem1Core n` and `Fin (lem1Step3Diagram N).chords.length` identifying chords
and Step-4 pendant counts 1-to-1. -/
lemma lem1Step3_index {N : ChordDiagram} (hn : 2 ≤ N.chords.length)
    (hN : N.WellFormed)
    (hbnd : ∀ v : Fin N.chords.length,
      1 ≤ (N.chords[v.1]).1 ∧ (N.chords[v.1]).1 < (N.chords[v.1]).2 ∧
      (N.chords[v.1]).2 ≤ 2 * N.chords.length) :
    let n := N.chords.length
    let lp : Fin n → Fin (2 * n) := fun v ↦ ⟨(N.chords[v.1]).1 - 1, by have := hbnd v; omega⟩
    let rp : Fin n → Fin (2 * n) := fun v ↦ ⟨(N.chords[v.1]).2 - 1, by have := hbnd v; omega⟩
    let D3 := lem1Step3Diagram N
    let cnt := lem1Step4Counts n
    (∀ v : Fin n, (lp v).1 < (rp v).1) ∧
    Function.Injective (Sum.elim lp rp) ∧
    Function.Surjective (Sum.elim lp rp) ∧
    D3.WellFormed ∧
    (∀ i : Fin D3.chords.length, 1 ≤ (D3.chords[i.1]).1) ∧
    (∀ i : Fin D3.chords.length, cnt.getD i.1 0 ≤ 4 * n + 9) ∧
    ∃ e : Lem1Core n ≃ Fin D3.chords.length,
      (∀ x : Lem1Core n, D3.chords[(e x).1] = lem1CoreChord lp rp x) ∧
      (∀ x : Lem1Core n, cnt.getD (e x).1 0 =
        match x with
        | .g1 _ | .g2 _ => 4 * n + 3
        | .z _ _ => 6
        | .c1 _ j _ | .c2 _ j _ => if j.1 = 0 then 6 else 9) := by
  intro n lp rp D3 cnt
  have hlr : ∀ v : Fin n, (lp v).1 < (rp v).1 := fun v ↦ by
    have := hbnd v; dsimp [lp, rp]; omega
  have hgetE (i : Fin n) :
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
        intro k hk h1 h2; rcases k with _ | k
        · exact ⟨rfl, rfl⟩
        · have hk' : k < tl.length := Nat.lt_of_succ_lt_succ hk
          have h1' : 2 * k < (tl.flatMap fun c ↦ [c.1, c.2]).length := by
            rw [List.flatMap_cons, List.length_append] at h1; dsimp at h1; omega
          have h2' : 2 * k + 1 < (tl.flatMap fun c ↦ [c.1, c.2]).length := by
            rw [List.flatMap_cons, List.length_append] at h2; dsimp at h2; omega
          obtain ⟨ih1, ih2⟩ := ih k hk' h1' h2'
          exact ⟨by
              change (hd.1 :: hd.2 :: tl.flatMap fun c ↦ [c.1, c.2])[2 * k + 1 + 1] = (tl[k]'hk').1
              simpa only [List.getElem_cons_succ] using ih1,
            by
              change (hd.1 :: hd.2 :: tl.flatMap fun c ↦ [c.1, c.2])[2 * k + 1 + 1 + 1] =
                (tl[k]'hk').2
              simpa only [List.getElem_cons_succ] using ih2⟩
  have hinjE {a b : ℕ} (ha : a < N.endpoints.length) (hb : b < N.endpoints.length)
      (he : N.endpoints[a]'ha = N.endpoints[b]'hb) : a = b :=
    congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hN.2) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) he)
  have hinj : Function.Injective (Sum.elim lp rp) := by
    rintro (u | u) (v | v) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.ext_iff, lp, rp] at h
    · have hu := (hbnd u).1; have hv := (hbnd v).1
      have he : (N.chords[u.1]).1 = (N.chords[v.1]).1 := by omega
      rw [← (hgetE u).1, ← (hgetE v).1] at he
      have := hinjE _ _ he; exact congrArg Sum.inl (Fin.ext (by omega))
    · have hu := (hbnd u).1; have hv := hbnd v
      have he : (N.chords[u.1]).1 = (N.chords[v.1]).2 := by omega
      rw [← (hgetE u).1, ← (hgetE v).2] at he
      have := hinjE _ _ he; omega
    · have hu := hbnd u; have hv := (hbnd v).1
      have he : (N.chords[u.1]).2 = (N.chords[v.1]).1 := by omega
      rw [← (hgetE u).2, ← (hgetE v).1] at he
      have := hinjE _ _ he; omega
    · have hu := hbnd u; have hv := hbnd v
      have he : (N.chords[u.1]).2 = (N.chords[v.1]).2 := by omega
      rw [← (hgetE u).2, ← (hgetE v).2] at he
      have := hinjE _ _ he; exact congrArg Sum.inr (Fin.ext (by omega))
  have hsurj : Function.Surjective (Sum.elim lp rp) := by
    let f0 : Fin (2 * n) → Fin n ⊕ Fin n := fun p ↦
      if h : p.1 < n then .inl ⟨p.1, h⟩ else .inr ⟨p.1 - n, by omega⟩
    have hf0 : Function.Injective f0 := fun a b he ↦ by
      dsimp only [f0] at he; split_ifs at he with ha hb <;> simp at he <;> exact Fin.ext (by omega)
    intro p
    obtain ⟨q, hq⟩ := Finite.surjective_of_injective (hinj.comp hf0) p
    exact ⟨f0 q, hq⟩
  set m := 2 * n + 1
  -- Explicit flat index `idx : Lem1Core n → ℕ`
  have hlenD3 : D3.chords.length = 2 * n + 2 * n * m + 6 * n * m + 6 * n * m := by
    have hfl1 : ((List.range (2 * n)).flatMap fun p ↦
        (List.range m).map fun j ↦ zChord n p j).length = 2 * n * m := by
      rw [List.length_flatMap]; simp
    have hfl2 (f : ℕ → ℕ → ℕ → ℕ × ℕ) :
        ((List.range (2 * n)).flatMap fun p ↦
          (List.range m).flatMap fun j ↦ (List.range 3).map fun a ↦ f p j a).length =
          6 * n * m := by
      rw [List.length_flatMap]
      have h1 : ∀ p, ((List.range m).flatMap fun j ↦ (List.range 3).map fun a ↦ f p j a).length =
          m * 3 := fun _ ↦ by rw [List.length_flatMap]; simp
      simp [h1]; ring
    dsimp [D3, lem1Step3Diagram]
    simp only [List.length_append, List.length_map, hfl1, hfl2, n, m]; ring
  let idx : Lem1Core n → Fin D3.chords.length
    | .g1 v => ⟨v.1, by omega⟩
    | .g2 v => ⟨n + v.1, by omega⟩
    | .z p j => ⟨2 * n + (p.1 * m + j.1), by
        have : p.1 * m + j.1 < 2 * n * m := by
          have : (p.1 + 1) * m ≤ 2 * n * m := Nat.mul_le_mul_right m p.2
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        omega⟩
    | .c1 p j a => ⟨2 * n + 2 * n * m + ((p.1 * m + j.1) * 3 + a.1), by
        have h1 : p.1 * m + j.1 < 2 * n * m := by
          have : (p.1 + 1) * m ≤ 2 * n * m := Nat.mul_le_mul_right m p.2
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have h2 : (p.1 * m + j.1) * 3 + a.1 < 6 * n * m := by
          have : (p.1 * m + j.1 + 1) * 3 ≤ (2 * n * m) * 3 := Nat.mul_le_mul_right 3 h1
          have : (2 * n * m) * 3 = 6 * n * m := by ring
          omega
        omega⟩
    | .c2 p j a => ⟨2 * n + 2 * n * m + 6 * n * m + ((p.1 * m + j.1) * 3 + a.1), by
        have h1 : p.1 * m + j.1 < 2 * n * m := by
          have : (p.1 + 1) * m ≤ 2 * n * m := Nat.mul_le_mul_right m p.2
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have h2 : (p.1 * m + j.1) * 3 + a.1 < 6 * n * m := by
          have : (p.1 * m + j.1 + 1) * 3 ≤ (2 * n * m) * 3 := Nat.mul_le_mul_right 3 h1
          have : (2 * n * m) * 3 = 6 * n * m := by ring
          omega
        omega⟩
  -- Flat indexing lemma for `(List.range A).flatMap fun a ↦ f a` when `∀ a, (f a).length = B`
  have hget_flat {α : Type} (A B : ℕ) (f : ℕ → List α) (hf : ∀ a, (f a).length = B)
      (a b : ℕ) (ha : a < A) (hb : b < B) :
      ((List.range A).flatMap f)[a * B + b]'(by
        have hlen : ((List.range A).flatMap f).length = A * B := by
          rw [List.length_flatMap]; simp [hf]
        have : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right B ha
        rw [Nat.add_mul, Nat.one_mul] at this; omega) = (f a)[b]'(by rw [hf]; exact hb) := by
    induction A with
    | zero => omega
    | succ A ih =>
        simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        have hpre : ((List.range A).flatMap f).length = A * B := by
          rw [List.length_flatMap]; simp [hf]
        by_cases hlt : a < A
        · have hab : a * B + b < A * B := by
            have : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right B hlt
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          rw [List.getElem_append_left (hpre ▸ hab)]; exact ih hlt
        · have hae : a = A := by omega
          subst hae
          rw [List.getElem_append_right (by omega)]; simp [hpre]
  have happL {α : Type} (l1 l2 : List α) {k : ℕ} (hk : k < l1.length)
      {h : k < (l1 ++ l2).length} : (l1 ++ l2)[k]'h = l1[k]'hk := List.getElem_append_left hk
  have happR {α : Type} (l1 l2 : List α) {d : ℕ} (hd : d < l2.length) {k : ℕ}
      (heq : k = l1.length + d) {h : k < (l1 ++ l2).length} : (l1 ++ l2)[k]'h = l2[d]'hd := by
    subst heq; simp
  have hidx_chord (x : Lem1Core n) : D3.chords[(idx x).1] = lem1CoreChord lp rp x := by
    let lg1 := N.chords.map fun c ↦ (slotT1 n (c.1 - 1), slotT1 n (c.2 - 1))
    let lg2 := N.chords.map fun c ↦ (slotT2 n (c.1 - 1), slotT2 n (c.2 - 1))
    let lz := (List.range (2 * n)).flatMap fun p ↦ (List.range m).map fun j ↦ zChord n p j
    let lc1 := (List.range (2 * n)).flatMap fun p ↦
      (List.range m).flatMap fun j ↦ (List.range 3).map fun a ↦ c1Chord n p j a
    let lc2 := (List.range (2 * n)).flatMap fun p ↦
      (List.range m).flatMap fun j ↦ (List.range 3).map fun a ↦ c2Chord n p j a
    have hl_g1 : lg1.length = n := List.length_map _
    have hl_g2 : lg2.length = n := List.length_map _
    have hl_z : lz.length = 2 * n * m := by dsimp [lz]; rw [List.length_flatMap]; simp
    have hl_c1 : lc1.length = 6 * n * m := by
      dsimp [lc1]; rw [List.length_flatMap]
      have h1 (p : ℕ) : ((List.range m).flatMap fun j ↦
          (List.range 3).map fun a ↦ c1Chord n p j a).length = m * 3 := by
        rw [List.length_flatMap]; simp
      simp [h1]; ring
    have hl_c2 : lc2.length = 6 * n * m := by
      dsimp [lc2]; rw [List.length_flatMap]
      have h1 (p : ℕ) : ((List.range m).flatMap fun j ↦
          (List.range 3).map fun a ↦ c2Chord n p j a).length = m * 3 := by
        rw [List.length_flatMap]; simp
      simp [h1]; ring
    have hD3eq : ∀ (k : ℕ) (hk : k < D3.chords.length),
        D3.chords[k]'hk = ((((lg1 ++ lg2) ++ lz) ++ lc1) ++ lc2)[k]'hk := fun _ _ ↦ rfl
    rw [hD3eq]
    have hmul1 (p : Fin (2 * n)) (j : Fin m) : p.1 * m + j.1 < 2 * n * m := by
      have : (p.1 + 1) * m ≤ 2 * n * m := Nat.mul_le_mul_right m p.2
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hmul2 (p : Fin (2 * n)) (j : Fin m) (a : Fin 3) :
        p.1 * (m * 3) + (j.1 * 3 + a.1) < 6 * n * m ∧ j.1 * 3 + a.1 < m * 3 := by
      have hj : (j.1 + 1) * 3 ≤ m * 3 := Nat.mul_le_mul_right 3 j.2
      have hp : (p.1 + 1) * (m * 3) ≤ (2 * n) * (m * 3) := Nat.mul_le_mul_right (m * 3) p.2
      rw [Nat.add_mul, Nat.one_mul] at hj hp
      have : (2 * n) * (m * 3) = 6 * n * m := by ring
      omega
    cases x with
    | g1 v =>
        refine (happL _ lc2 (by
            simp only [List.length_append, hl_g1, hl_g2, hl_z, hl_c1, idx]; omega)).trans <|
          (happL _ lc1 (by
            simp only [List.length_append, hl_g1, hl_g2, hl_z, idx]; omega)).trans <|
          (happL _ lz (by simp only [List.length_append, hl_g1, hl_g2, idx]; omega)).trans <|
          (happL lg1 lg2 (by dsimp [idx]; rw [hl_g1]; exact v.2)).trans ?_
        simp [lg1, idx, lem1CoreChord, lp, rp]
    | g2 v =>
        refine (happL _ lc2 (by
            simp only [List.length_append, hl_g1, hl_g2, hl_z, hl_c1, idx]; omega)).trans <|
          (happL _ lc1 (by
            simp only [List.length_append, hl_g1, hl_g2, hl_z, idx]; omega)).trans <|
          (happL _ lz (by simp only [List.length_append, hl_g1, hl_g2, idx]; omega)).trans <|
          (happR lg1 lg2 (d := v.1) (by rw [hl_g2]; exact v.2)
            (by dsimp [idx]; rw [hl_g1])).trans ?_
        simp [lg2, lem1CoreChord, lp, rp]
    | z p j =>
        have hm1 := hmul1 p j
        refine (happL _ lc2 (by
            simp only [List.length_append, hl_g1, hl_g2, hl_z, hl_c1, idx]; omega)).trans <|
          (happL _ lc1 (by simp only [List.length_append, hl_g1, hl_g2, hl_z, idx]; omega)).trans <|
          (happR _ lz (d := p.1 * m + j.1) (by rwa [hl_z])
            (by simp only [List.length_append, hl_g1, hl_g2, idx]; omega)).trans ?_
        dsimp only [lz, lem1CoreChord]
        rw [hget_flat (2 * n) m _ (fun _ ↦ by simp) p.1 j.1 p.2 j.2]; simp
    | c1 p j a =>
        have ⟨hm2, hjm⟩ := hmul2 p j a
        refine (happL _ lc2 (by
            simp only [List.length_append, hl_g1, hl_g2, hl_z, hl_c1, idx]; linarith)).trans <|
          (happR _ lc1 (d := p.1 * (m * 3) + (j.1 * 3 + a.1)) (by rwa [hl_c1])
            (by simp only [List.length_append, hl_g1, hl_g2, hl_z, idx]; ring)).trans ?_
        dsimp only [lc1, lem1CoreChord]
        rw [hget_flat (2 * n) (m * 3) _ (fun _ ↦ by rw [List.length_flatMap]; simp) p.1 _ p.2 hjm,
          hget_flat m 3 _ (fun _ ↦ by simp) j.1 a.1 j.2 a.2]; simp
    | c2 p j a =>
        have ⟨hm2, hjm⟩ := hmul2 p j a
        refine (happR _ lc2 (d := p.1 * (m * 3) + (j.1 * 3 + a.1)) (by rwa [hl_c2])
          (by simp only [List.length_append, hl_g1, hl_g2, hl_z, hl_c1, idx]; ring)).trans ?_
        dsimp only [lc2, lem1CoreChord]
        rw [hget_flat (2 * n) (m * 3) _ (fun _ ↦ by rw [List.length_flatMap]; simp) p.1 _ p.2 hjm,
          hget_flat m 3 _ (fun _ ↦ by simp) j.1 a.1 j.2 a.2]; simp
  obtain ⟨hpos_c, hll_c, hrr_c, hlr_c, _⟩ := lem1CoreChord_cross_iff hn lp rp hlr hinj
  have hidx_inj : Function.Injective idx := fun x y h ↦ by
    have hx := hidx_chord x; have hy := hidx_chord y
    have hch : lem1CoreChord lp rp x = lem1CoreChord lp rp y := by
      rw [← hx, ← hy]; exact congrArg (fun t : Fin D3.chords.length ↦ D3.chords[t.1]'t.2) h
    exact hll_c x y (congrArg Prod.fst hch)
  have hcard_eq : Fintype.card (Lem1Core n) = Fintype.card (Fin D3.chords.length) := by
    let eqv : Lem1Core n ≃
        Fin n ⊕ Fin n ⊕ (Fin (2 * n) × Fin m) ⊕
        (Fin (2 * n) × Fin m × Fin 3) ⊕ (Fin (2 * n) × Fin m × Fin 3) :=
      { toFun := fun
          | .g1 v => .inl v | .g2 v => .inr (.inl v) | .z p j => .inr (.inr (.inl (p, j)))
          | .c1 p j a => .inr (.inr (.inr (.inl (p, j, a))))
          | .c2 p j a => .inr (.inr (.inr (.inr (p, j, a))))
        invFun := fun
          | .inl v => .g1 v | .inr (.inl v) => .g2 v | .inr (.inr (.inl pj)) => .z pj.1 pj.2
          | .inr (.inr (.inr (.inl pja))) => .c1 pja.1 pja.2.1 pja.2.2
          | .inr (.inr (.inr (.inr pja))) => .c2 pja.1 pja.2.1 pja.2.2
        left_inv := fun x ↦ by cases x <;> rfl
        right_inv := fun x ↦ by
          rcases x with v | v | ⟨p, j⟩ | ⟨p, j, a⟩ | ⟨p, j, a⟩ <;> rfl }
    rw [Fintype.card_congr eqv, Fintype.card_fin, hlenD3]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  let e : Lem1Core n ≃ Fin D3.chords.length :=
    Equiv.ofBijective idx ⟨hidx_inj, (Fintype.bijective_iff_injective_and_card idx).mpr
      ⟨hidx_inj, hcard_eq⟩ |>.2⟩
  have he_ch (x : Lem1Core n) : D3.chords[(e x).1] = lem1CoreChord lp rp x := hidx_chord x
  have hvalD3 : D3.WellFormed := ChordDiagram.isValid_of_inj
    (fun i ↦ by rw [← e.apply_symm_apply i, he_ch]; exact (hpos_c _).2)
    (fun i j h ↦ by
      rw [← e.apply_symm_apply i, ← e.apply_symm_apply j, he_ch, he_ch] at h
      simpa using congrArg e (hll_c _ _ h))
    (fun i j h ↦ by
      rw [← e.apply_symm_apply i, ← e.apply_symm_apply j, he_ch, he_ch] at h
      simpa using congrArg e (hrr_c _ _ h))
    (fun i j h ↦ by
      rw [← e.apply_symm_apply i, ← e.apply_symm_apply j, he_ch, he_ch] at h
      exact hlr_c _ _ h)
  have hcnt_eq (x : Lem1Core n) : cnt.getD (e x).1 0 =
      match x with
      | .g1 _ | .g2 _ => 4 * n + 3
      | .z _ _ => 6
      | .c1 _ j _ | .c2 _ j _ => if j.1 = 0 then 6 else 9 := by
    let cBlk := (List.range (2 * n)).flatMap fun _ ↦
      (List.range m).flatMap fun j ↦ List.replicate 3 (if j == 0 then 6 else 9)
    have h1 : ((List.range m).flatMap fun j ↦
        List.replicate 3 (if j == 0 then 6 else 9)).length = m * 3 := by
      rw [List.length_flatMap]; simp
    have hcL : cBlk.length = 6 * n * m := by
      dsimp only [cBlk]; rw [List.length_flatMap, List.map_const', List.length_range, h1,
        List.sum_replicate, smul_eq_mul]; ring
    have hlenc : cnt.length = D3.chords.length := by
      rw [hlenD3]
      change (((List.replicate (2 * n) (4 * n + 3) ++ List.replicate (2 * n * m) 6) ++ cBlk) ++
        cBlk).length = _
      simp only [List.length_append, List.length_replicate, hcL]
    have hltc : (e x).1 < cnt.length := by rw [hlenc]; exact (e x).2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltc, Option.getD_some]
    have hceq : cnt[(e x).1]'hltc =
        (((List.replicate (2 * n) (4 * n + 3) ++ List.replicate (2 * n * m) 6) ++ cBlk) ++
          cBlk)[(idx x).1]'hltc := rfl
    rw [hceq]
    have hmul1 (p : Fin (2 * n)) (j : Fin m) : p.1 * m + j.1 < 2 * n * m := by
      have : (p.1 + 1) * m ≤ 2 * n * m := Nat.mul_le_mul_right m p.2
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hmul2 (p : Fin (2 * n)) (j : Fin m) (a : Fin 3) :
        p.1 * (m * 3) + (j.1 * 3 + a.1) < 6 * n * m ∧ j.1 * 3 + a.1 < m * 3 := by
      have hj : (j.1 + 1) * 3 ≤ m * 3 := Nat.mul_le_mul_right 3 j.2
      have hp : (p.1 + 1) * (m * 3) ≤ (2 * n) * (m * 3) := Nat.mul_le_mul_right (m * 3) p.2
      rw [Nat.add_mul, Nat.one_mul] at hj hp
      have : (2 * n) * (m * 3) = 6 * n * m := by ring
      omega
    cases x with
    | g1 v =>
        refine (happL _ cBlk (by
            simp only [List.length_append, List.length_replicate, hcL, idx]; omega)).trans <|
          (happL _ cBlk (by
            simp only [List.length_append, List.length_replicate, idx]; omega)).trans <|
          (happL _ _ (by simp only [List.length_replicate, idx]; omega)).trans (by simp)
    | g2 v =>
        refine (happL _ cBlk (by
            simp only [List.length_append, List.length_replicate, hcL, idx]; omega)).trans <|
          (happL _ cBlk (by
            simp only [List.length_append, List.length_replicate, idx]; omega)).trans <|
          (happL _ _ (by simp only [List.length_replicate, idx]; omega)).trans (by simp)
    | z p j =>
        have hm1 := hmul1 p j
        refine (happL _ cBlk (by
            simp only [List.length_append, List.length_replicate, hcL, idx]; omega)).trans <|
          (happL _ cBlk (by
            simp only [List.length_append, List.length_replicate, idx]; omega)).trans <|
          (happR _ _ (d := p.1 * m + j.1) (by simpa only [List.length_replicate] using hm1)
            (by simp only [List.length_replicate, idx])).trans (by simp)
    | c1 p j a =>
        have ⟨hm2, hjm⟩ := hmul2 p j a
        refine (happL _ cBlk (by
            simp only [List.length_append, List.length_replicate, hcL, idx]; linarith)).trans <|
          (happR _ cBlk (d := p.1 * (m * 3) + (j.1 * 3 + a.1)) (by rwa [hcL])
            (by simp only [List.length_append, List.length_replicate, idx]; ring)).trans ?_
        dsimp only [cBlk]
        rw [hget_flat (2 * n) (m * 3) _ (fun _ ↦ h1) p.1 _ p.2 hjm,
          hget_flat m 3 _ (fun _ ↦ by simp) j.1 a.1 j.2 a.2]
        simp only [List.getElem_replicate, beq_iff_eq]
    | c2 p j a =>
        have ⟨hm2, hjm⟩ := hmul2 p j a
        refine (happR _ cBlk (d := p.1 * (m * 3) + (j.1 * 3 + a.1)) (by rwa [hcL])
          (by simp only [List.length_append, List.length_replicate, hcL, idx]; ring)).trans ?_
        dsimp only [cBlk]
        rw [hget_flat (2 * n) (m * 3) _ (fun _ ↦ h1) p.1 _ p.2 hjm,
          hget_flat m 3 _ (fun _ ↦ by simp) j.1 a.1 j.2 a.2]
        simp only [List.getElem_replicate, beq_iff_eq]
  refine ⟨hlr, hinj, hsurj, hvalD3,
    fun i ↦ by rw [← e.apply_symm_apply i, he_ch]; exact (hpos_c _).1,
    fun i ↦ by
      rw [← e.apply_symm_apply i, hcnt_eq]
      rcases e.symm i with _ | _ | ⟨_, _⟩ | ⟨_, j, _⟩ | ⟨_, j, _⟩
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; split_ifs <;> omega
      · dsimp only; split_ifs <;> omega,
    e, he_ch, hcnt_eq⟩


end Papers.arxiv_2111_05545
