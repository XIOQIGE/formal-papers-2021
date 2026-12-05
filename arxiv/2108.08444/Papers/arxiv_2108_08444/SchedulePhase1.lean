module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinji Imahori, "A 1+O(1/N) approximation
   algorithm for TTP(2)", arXiv:2108.08444, https://arxiv.org/abs/2108.08444. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08444.Defs
import Mathlib.Tactic.FinCases

/-!
# Section 3 (Phase 1): Circle-Method Block Construction and Feasibility Properties

This module defines team indexing (`blackTeam`, `grayTeam`), the cyclic rotation bijection
(`pairAt`, `posOf`), the four 4-slot arc tables (`edge1Game`–`edge4Game`, Figs. `edge1`–`edge4`,
`main.tex:303-386`), and the Phase 1 game assignment `phase1Game` (`4 * (2m - 3)` slots across
`2m - 3` blocks of 4 slots, `main.tex:257-400`), and verifies all Phase 1 slot symmetry,
no-self-game, home/away pattern (`HAP4`) compatibility, and no-repeater invariants.

## Main definitions

* `Papers.arxiv_2108_08444.blackTeam`, `grayTeam`, `pairAt`, `posOf`: team and position maps.
* `Papers.arxiv_2108_08444.edge1Game`–`edge4Game`: exact 4-slot arc tables.
* `Papers.arxiv_2108_08444.phase1Game`: Phase 1 game assignment for `n = 4m + 2` (`m ≥ 4`).

## Main results

* `Papers.arxiv_2108_08444.phase1_slot_props`: irreflexivity, symmetry, opposite venues, and
  within-block no-repeater for Phase 1.
* `Papers.arxiv_2108_08444.phase1HAP_compat`, `phase1HAP_last_alternates`: no three consecutive
  home or away games across Phase 1 blocks and at the Phase 1/Phase 2 boundary.
* `Papers.arxiv_2108_08444.phase1_opp_ne_across_blocks`: no repeaters across Phase 1 blocks.
-/

public section

namespace Papers.arxiv_2108_08444

/-! ### Team indexing and cyclic position bijection -/

/-- Black team `(p, c)` in `T₁ = {0, …, 4m - 7}`, where `p < 2m - 3` is the matching pair index
and `c = false` (`true`) selects the first/odd (second/even) team of pair `p`. -/
def blackTeam (m : ℕ) (p : Fin (2 * m - 3)) (c : Bool) : Fin (4 * m + 2) :=
  ⟨2 * p.val + if c then 1 else 0, by cases c <;> simp <;> omega⟩

/-- Gray team `j : Fin 8` in `T₂ = {4m - 6, …, 4m + 1}`:
`0,1` = bottom-right (`n-8, n-7`), `2,3` = top-right (`n-6, n-5`),
`4,5` = leftmost (`n-4, n-3`), `6,7` = intermediate (`n-2, n-1`). -/
def grayTeam (m : ℕ) (j : Fin 8) : Fin (4 * m + 2) :=
  ⟨(4 * m - 6 + j.val) % (4 * m + 2), Nat.mod_lt _ (by omega)⟩

@[simp]
theorem blackTeam_val (m : ℕ) (p : Fin (2 * m - 3)) (c : Bool) :
    (blackTeam m p c).val = 2 * p.val + if c then 1 else 0 := by rfl

theorem blackTeam_lt {m : ℕ} (p : Fin (2 * m - 3)) (c : Bool) :
    (blackTeam m p c).val < 4 * m - 6 := by
  simp only [blackTeam_val]
  have hp := p.isLt
  cases c <;> dsimp <;> omega

theorem blackTeam_div_two {m : ℕ} (p : Fin (2 * m - 3)) (c : Bool) :
    (⟨(blackTeam m p c).val / 2, by have := blackTeam_lt p c; omega⟩ : Fin (2 * m - 3)) = p := by
  apply Fin.ext
  simp only [blackTeam_val]
  cases c <;> dsimp <;> omega

theorem blackTeam_mod_two {m : ℕ} (p : Fin (2 * m - 3)) (c : Bool) :
    decide ((blackTeam m p c).val % 2 = 1) = c := by
  simp only [blackTeam_val]
  cases c <;> simp

theorem grayTeam_val {m : ℕ} (hm : 4 ≤ m) (j : Fin 8) :
    (grayTeam m j).val = 4 * m - 6 + j.val :=
  Nat.mod_eq_of_lt (by omega)

theorem blackTeam_ne_grayTeam {m : ℕ} (hm : 4 ≤ m) (p : Fin (2 * m - 3)) (c : Bool) (j : Fin 8) :
    blackTeam m p c ≠ grayTeam m j := by
  intro h
  have hv := congrArg Fin.val h
  have hlt := blackTeam_lt p c
  rw [grayTeam_val hm] at hv
  omega

theorem grayTeam_ne_blackTeam {m : ℕ} (hm : 4 ≤ m) (j : Fin 8) (p : Fin (2 * m - 3)) (c : Bool) :
    grayTeam m j ≠ blackTeam m p c :=
  (blackTeam_ne_grayTeam hm p c j).symm

theorem blackTeam_inj {m : ℕ} {p₁ p₂ : Fin (2 * m - 3)} {c₁ c₂ : Bool}
    (h : blackTeam m p₁ c₁ = blackTeam m p₂ c₂) : p₁ = p₂ ∧ c₁ = c₂ := by
  have hv := congrArg Fin.val h
  simp only [blackTeam_val] at hv
  cases c₁ <;> cases c₂ <;> simp at hv
  · exact ⟨Fin.ext (by omega), rfl⟩
  · omega
  · omega
  · exact ⟨Fin.ext (by omega), rfl⟩

theorem fin8_cases (j : Fin 8) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
  revert j; decide

theorem grayTeam_inj {m : ℕ} (hm : 4 ≤ m) {j₁ j₂ : Fin 8} (h : grayTeam m j₁ = grayTeam m j₂) :
    j₁ = j₂ := by
  have hv := congrArg Fin.val h
  simp only [grayTeam_val hm] at hv
  exact Fin.ext (by omega)

/-- Black pair index located at cycle position `pos` during block `b` under initial shift `r`. -/
def pairAt {m : ℕ} (r b pos : Fin (2 * m - 3)) : Fin (2 * m - 3) :=
  ⟨(pos.val + b.val + r.val) % (2 * m - 3), Nat.mod_lt _ (Fin.pos r)⟩

/-- Cycle position of black pair `p` during block `b` under initial shift `r`. -/
def posOf {m : ℕ} (r b p : Fin (2 * m - 3)) : Fin (2 * m - 3) :=
  ⟨(p.val + 2 * (2 * m - 3) - b.val - r.val) % (2 * m - 3), Nat.mod_lt _ (Fin.pos r)⟩

@[simp]
theorem pairAt_val {m : ℕ} (r b pos : Fin (2 * m - 3)) :
    (pairAt r b pos).val = (pos.val + b.val + r.val) % (2 * m - 3) := by rfl

@[simp]
theorem posOf_val {m : ℕ} (r b p : Fin (2 * m - 3)) :
    (posOf r b p).val = (p.val + 2 * (2 * m - 3) - b.val - r.val) % (2 * m - 3) := by rfl

theorem pairAt_posOf {m : ℕ} (r b p : Fin (2 * m - 3)) : pairAt r b (posOf r b p) = p := by
  apply Fin.ext
  simp only [pairAt_val, posOf_val]
  have hB : 0 < 2 * m - 3 := Fin.pos r
  have hp : p.val < 2 * m - 3 := p.isLt
  have hb : b.val < 2 * m - 3 := b.isLt
  have hr : r.val < 2 * m - 3 := r.isLt
  rw [Nat.add_assoc, Nat.mod_add_mod,
    show p.val + 2 * (2 * m - 3) - b.val - r.val + (b.val + r.val) = p.val + 2 * (2 * m - 3) by
      omega,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]

theorem posOf_pairAt {m : ℕ} (r b pos : Fin (2 * m - 3)) : posOf r b (pairAt r b pos) = pos := by
  apply Fin.ext
  simp only [pairAt_val, posOf_val]
  have hB : 0 < 2 * m - 3 := Fin.pos r
  have hpos : pos.val < 2 * m - 3 := pos.isLt
  have hb : b.val < 2 * m - 3 := b.isLt
  have hr : r.val < 2 * m - 3 := r.isLt
  have h1 : (pos.val + b.val + r.val) % (2 * m - 3) + 2 * (2 * m - 3) - b.val - r.val =
      (pos.val + b.val + r.val) % (2 * m - 3) + (2 * (2 * m - 3) - b.val - r.val) := by omega
  rw [h1, Nat.mod_add_mod,
    show pos.val + b.val + r.val + (2 * (2 * m - 3) - b.val - r.val) =
      pos.val + 2 * (2 * m - 3) by omega,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpos]

theorem posOf_succ {m : ℕ} (r : Fin (2 * m - 3)) (b : ℕ) (hb : b + 1 < 2 * m - 3)
    (p : Fin (2 * m - 3)) :
    (posOf r ⟨b + 1, hb⟩ p).val =
      ((posOf r ⟨b, by omega⟩ p).val + (2 * m - 3) - 1) % (2 * m - 3) := by
  simp only [posOf_val]
  have hB : 0 < 2 * m - 3 := Fin.pos r
  have hp : p.val < 2 * m - 3 := p.isLt
  have hr : r.val < 2 * m - 3 := r.isLt
  have h1 : (p.val + 2 * (2 * m - 3) - b - r.val) % (2 * m - 3) + (2 * m - 3) - 1 =
      (p.val + 2 * (2 * m - 3) - b - r.val) % (2 * m - 3) + (2 * m - 3 - 1) := by omega
  rw [h1, Nat.mod_add_mod]
  have h2 : p.val + 2 * (2 * m - 3) - b - r.val + (2 * m - 3 - 1) =
      (p.val + 2 * (2 * m - 3) - (b + 1) - r.val) + (2 * m - 3) := by omega
  rw [h2, Nat.add_mod_right]

/-! ### Exact 4-slot arc tables (`Figs. edge1–edge4`, `main.tex:303-386`) -/

/-- Games for an arc with `HHAA` (`t1, t2`) and `AAHH` (`t3, t4`) patterns (Fig. `edge1`). -/
@[expose]
def edge1Game {n : ℕ} (t1 t2 t3 t4 : Fin n) (role s : Fin 4) : Fin n × Bool :=
  match role, s with
  | 0, 0 => (t3, true)  | 0, 1 => (t4, true)  | 0, 2 => (t3, false) | 0, 3 => (t4, false)
  | 1, 0 => (t4, true)  | 1, 1 => (t3, true)  | 1, 2 => (t4, false) | 1, 3 => (t3, false)
  | 2, 0 => (t1, false) | 2, 1 => (t2, false) | 2, 2 => (t1, true)  | 2, 3 => (t2, true)
  | 3, 0 => (t2, false) | 3, 1 => (t1, false) | 3, 2 => (t2, true)  | 3, 3 => (t1, true)

/-- Games for an arc with `HAAH` (`t1, t2`) and `AHHA` (`t3, t4`) patterns (Fig. `edge2`). -/
@[expose]
def edge2Game {n : ℕ} (t1 t2 t3 t4 : Fin n) (role s : Fin 4) : Fin n × Bool :=
  match role, s with
  | 0, 0 => (t3, true)  | 0, 1 => (t4, false) | 0, 2 => (t3, false) | 0, 3 => (t4, true)
  | 1, 0 => (t4, true)  | 1, 1 => (t3, false) | 1, 2 => (t4, false) | 1, 3 => (t3, true)
  | 2, 0 => (t1, false) | 2, 1 => (t2, true)  | 2, 2 => (t1, true)  | 2, 3 => (t2, false)
  | 3, 0 => (t2, false) | 3, 1 => (t1, true)  | 3, 2 => (t2, true)  | 3, 3 => (t1, false)

/-- Games for the leftmost vertical arc with intermediate gray vertex `(x, y)` in blocks
`0, …, B - 2` (Fig. `edge3`). -/
@[expose]
def edge3Game {n : ℕ} (t1 t2 t3 t4 x y : Fin n) (role : Fin 6) (s : Fin 4) : Fin n × Bool :=
  match role, s with
  | 0, 0 => (x, true)   | 0, 1 => (t3, true)  | 0, 2 => (x, false)  | 0, 3 => (t3, false)
  | 1, 0 => (t4, true)  | 1, 1 => (x, true)   | 1, 2 => (t4, false) | 1, 3 => (x, false)
  | 2, 0 => (y, false)  | 2, 1 => (t1, false) | 2, 2 => (y, true)   | 2, 3 => (t1, true)
  | 3, 0 => (t2, false) | 3, 1 => (y, false)  | 3, 2 => (t2, true)  | 3, 3 => (y, true)
  | 4, 0 => (t1, false) | 4, 1 => (t2, false) | 4, 2 => (t1, true)  | 4, 3 => (t2, true)
  | 5, 0 => (t3, true)  | 5, 1 => (t4, true)  | 5, 2 => (t3, false) | 5, 3 => (t4, false)

/-- Games for the leftmost vertical arc with intermediate gray vertex `(x, y)` at the last block
`B - 1` (Fig. `edge4`). -/
@[expose]
def edge4Game {n : ℕ} (t1 t2 t3 t4 x y : Fin n) (role : Fin 6) (s : Fin 4) : Fin n × Bool :=
  match role, s with
  | 0, 0 => (x, true)   | 0, 1 => (t3, false) | 0, 2 => (x, false)  | 0, 3 => (t3, true)
  | 1, 0 => (t4, true)  | 1, 1 => (x, false)  | 1, 2 => (t4, false) | 1, 3 => (x, true)
  | 2, 0 => (y, false)  | 2, 1 => (t1, true)  | 2, 2 => (y, true)   | 2, 3 => (t1, false)
  | 3, 0 => (t2, false) | 3, 1 => (y, true)   | 3, 2 => (t2, true)  | 3, 3 => (y, false)
  | 4, 0 => (t1, false) | 4, 1 => (t2, true)  | 4, 2 => (t1, true)  | 4, 3 => (t2, false)
  | 5, 0 => (t3, true)  | 5, 1 => (t4, false) | 5, 2 => (t3, false) | 5, 3 => (t4, true)

/-- Four-slot home/away patterns appearing in Phase 1 blocks. -/
inductive HAP4 where
  | HHAA | AAHH | HAAH | AHHA
  deriving DecidableEq

/-- Home/away indicator of `HAP4` at local slot `s : Fin 4`. -/
@[expose]
def hap4Bool (h : HAP4) (s : Fin 4) : Bool :=
  match h, s with
  | .HHAA, 0 => true  | .HHAA, 1 => true  | .HHAA, 2 => false | .HHAA, 3 => false
  | .AAHH, 0 => false | .AAHH, 1 => false | .AAHH, 2 => true  | .AAHH, 3 => true
  | .HAAH, 0 => true  | .HAAH, 1 => false | .HAAH, 2 => false | .HAAH, 3 => true
  | .AHHA, 0 => false | .AHHA, 1 => true  | .AHHA, 2 => true  | .AHHA, 3 => false

/-- Legal consecutive-block transition relation between two `HAP4` patterns: neither three
consecutive `true`s nor three consecutive `false`s occur in the 8-slot concatenation. -/
def hap4Compat (h₁ h₂ : HAP4) : Bool :=
  match h₁, h₂ with
  | .HHAA, .HHAA => true | .HHAA, .HAAH => true
  | .AAHH, .AAHH => true | .AAHH, .AHHA => true
  | .HAAH, .HAAH => true | .HAAH, .AAHH => true | .HAAH, .AHHA => true
  | .AHHA, .AHHA => true | .AHHA, .HHAA => true | .AHHA, .HAAH => true
  | _, _ => false

theorem hap4_no_three_concat (h₁ h₂ : HAP4) (hcompat : hap4Compat h₁ h₂ = true)
    (k : Fin 6) :
    let f : Fin 8 → Bool := fun t =>
      if ht : t.val < 4 then hap4Bool h₁ ⟨t.val, ht⟩ else hap4Bool h₂ ⟨t.val - 4, by omega⟩
    ¬(f ⟨k.val, by omega⟩ = f ⟨k.val + 1, by omega⟩ ∧
      f ⟨k.val + 1, by omega⟩ = f ⟨k.val + 2, by omega⟩) := by
  revert hcompat
  fin_cases k <;> cases h₁ <;> cases h₂ <;> decide

theorem edge1Game_snd {n : ℕ} (t1 t2 t3 t4 : Fin n) (role s : Fin 4) :
    (edge1Game t1 t2 t3 t4 role s).2 =
      hap4Bool (if role.val < 2 then .HHAA else .AAHH) s := by
  fin_cases role <;> fin_cases s <;> rfl

theorem edge2Game_snd {n : ℕ} (t1 t2 t3 t4 : Fin n) (role s : Fin 4) :
    (edge2Game t1 t2 t3 t4 role s).2 =
      hap4Bool (if role.val < 2 then .HAAH else .AHHA) s := by
  fin_cases role <;> fin_cases s <;> rfl

theorem edge3Game_snd {n : ℕ} (t1 t2 t3 t4 x y : Fin n) (role : Fin 6) (s : Fin 4) :
    (edge3Game t1 t2 t3 t4 x y role s).2 =
      hap4Bool (if role.val < 2 ∨ role.val = 5 then .HHAA else .AAHH) s := by
  fin_cases role <;> fin_cases s <;> rfl

theorem edge4Game_snd {n : ℕ} (t1 t2 t3 t4 x y : Fin n) (role : Fin 6) (s : Fin 4) :
    (edge4Game t1 t2 t3 t4 x y role s).2 =
      hap4Bool (if role.val < 2 ∨ role.val = 5 then .HAAH else .AHHA) s := by
  fin_cases role <;> fin_cases s <;> rfl

/-! ### Phase 1 schedule definition (`main.tex:257-400`) -/

/-- Phase 1 game assignment for team `i` in block `b` at local slot `s` under initial shift `r`.
-/
def phase1Game (m : ℕ) (hm : 4 ≤ m) (r b : Fin (2 * m - 3)) (s : Fin 4)
    (i : Fin (4 * m + 2)) : Fin (4 * m + 2) × Bool :=
  let B := 2 * m - 3
  let isLast : Bool := decide (b.val = B - 1)
  let pAt (pos : Fin B) : Fin B := pairAt r b pos
  let bt (pos : Fin B) (c : Bool) : Fin (4 * m + 2) := blackTeam m (pAt pos) c
  let gBR0 := grayTeam m 0
  let gBR1 := grayTeam m 1
  let gTR0 := grayTeam m 2
  let gTR1 := grayTeam m 3
  let gL0 := grayTeam m 4
  let gL1 := grayTeam m 5
  let gM0 := grayTeam m 6
  let gM1 := grayTeam m 7
  if hi : i.val < 4 * m - 6 then
    let p : Fin B := ⟨i.val / 2, by omega⟩
    let c : Bool := decide (i.val % 2 = 1)
    let pos := posOf r b p
    let roleTop : Fin 4 := if c then 1 else 0
    let roleBot : Fin 4 := if c then 3 else 2
    if h0 : pos.val = 0 then
      edge2Game (bt ⟨0, by omega⟩ false) (bt ⟨0, by omega⟩ true) gL0 gL1 roleTop s
    else if h1 : pos.val = 1 then
      let role6 : Fin 6 := if c then 1 else 0
      if isLast then
        edge4Game (bt ⟨1, by omega⟩ false) (bt ⟨1, by omega⟩ true)
          (bt ⟨B - 1, by omega⟩ false) (bt ⟨B - 1, by omega⟩ true) gM0 gM1 role6 s
      else
        edge3Game (bt ⟨1, by omega⟩ false) (bt ⟨1, by omega⟩ true)
          (bt ⟨B - 1, by omega⟩ false) (bt ⟨B - 1, by omega⟩ true) gM0 gM1 role6 s
    else if hL : pos.val = B - 1 then
      let role6 : Fin 6 := if c then 3 else 2
      if isLast then
        edge4Game (bt ⟨1, by omega⟩ false) (bt ⟨1, by omega⟩ true)
          (bt ⟨B - 1, by omega⟩ false) (bt ⟨B - 1, by omega⟩ true) gM0 gM1 role6 s
      else
        edge3Game (bt ⟨1, by omega⟩ false) (bt ⟨1, by omega⟩ true)
          (bt ⟨B - 1, by omega⟩ false) (bt ⟨B - 1, by omega⟩ true) gM0 gM1 role6 s
    else if hTR : pos.val = m - 2 then
      edge2Game gTR0 gTR1 (bt ⟨m - 2, by omega⟩ false) (bt ⟨m - 2, by omega⟩ true) roleBot s
    else if hBR : pos.val = m - 1 then
      if isLast then
        edge2Game gBR0 gBR1 (bt ⟨m - 1, by omega⟩ false) (bt ⟨m - 1, by omega⟩ true) roleBot s
      else
        edge1Game gBR0 gBR1 (bt ⟨m - 1, by omega⟩ false) (bt ⟨m - 1, by omega⟩ true) roleBot s
    else if htop : pos.val ≤ m - 3 then
      if isLast then
        edge2Game (bt pos false) (bt pos true)
          (bt ⟨B - pos.val, by omega⟩ false) (bt ⟨B - pos.val, by omega⟩ true) roleTop s
      else
        edge1Game (bt pos false) (bt pos true)
          (bt ⟨B - pos.val, by omega⟩ false) (bt ⟨B - pos.val, by omega⟩ true) roleTop s
    else
      let k : Fin B := ⟨B - pos.val, by omega⟩
      if isLast then
        edge2Game (bt k false) (bt k true) (bt pos false) (bt pos true) roleBot s
      else
        edge1Game (bt k false) (bt k true) (bt pos false) (bt pos true) roleBot s
  else
    let j := i.val - (4 * m - 6)
    if hj0 : j < 2 then
      let role4 : Fin 4 := ⟨j, by omega⟩
      if isLast then
        edge2Game gBR0 gBR1 (bt ⟨m - 1, by omega⟩ false) (bt ⟨m - 1, by omega⟩ true) role4 s
      else
        edge1Game gBR0 gBR1 (bt ⟨m - 1, by omega⟩ false) (bt ⟨m - 1, by omega⟩ true) role4 s
    else if hj2 : j < 4 then
      let role4 : Fin 4 := ⟨j - 2, by omega⟩
      edge2Game gTR0 gTR1 (bt ⟨m - 2, by omega⟩ false) (bt ⟨m - 2, by omega⟩ true) role4 s
    else if hj4 : j < 6 then
      let role4 : Fin 4 := ⟨j - 2, by omega⟩
      edge2Game (bt ⟨0, by omega⟩ false) (bt ⟨0, by omega⟩ true) gL0 gL1 role4 s
    else
      let role6 : Fin 6 := ⟨j - 2, by omega⟩
      if isLast then
        edge4Game (bt ⟨1, by omega⟩ false) (bt ⟨1, by omega⟩ true)
          (bt ⟨B - 1, by omega⟩ false) (bt ⟨B - 1, by omega⟩ true) gM0 gM1 role6 s
      else
        edge3Game (bt ⟨1, by omega⟩ false) (bt ⟨1, by omega⟩ true)
          (bt ⟨B - 1, by omega⟩ false) (bt ⟨B - 1, by omega⟩ true) gM0 gM1 role6 s

/-! ### Phase 1 explicit evaluation equations (reused in feasibility and cost analysis) -/

theorem phase1Game_black_pos0 {m : ℕ} (hm : 4 ≤ m) (r b : Fin (2 * m - 3)) (s : Fin 4)
    (c : Bool) :
    phase1Game m hm r b s (blackTeam m (pairAt r b ⟨0, by omega⟩) c) =
      edge2Game (blackTeam m (pairAt r b ⟨0, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨0, by omega⟩) true)
        (grayTeam m 4) (grayTeam m 5) (if c then 1 else 0) s := by
  unfold phase1Game
  simp only [blackTeam_lt, ↓reduceDIte, blackTeam_div_two, blackTeam_mod_two, posOf_pairAt]

theorem phase1Game_black_pos1 {m : ℕ} (hm : 4 ≤ m) (r b : Fin (2 * m - 3)) (s : Fin 4)
    (c : Bool) :
    phase1Game m hm r b s (blackTeam m (pairAt r b ⟨1, by omega⟩) c) =
      if b.val = 2 * m - 4 then
        edge4Game (blackTeam m (pairAt r b ⟨1, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨1, by omega⟩) true)
          (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) true)
          (grayTeam m 6) (grayTeam m 7) (if c then 1 else 0) s
      else
        edge3Game (blackTeam m (pairAt r b ⟨1, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨1, by omega⟩) true)
          (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) true)
          (grayTeam m 6) (grayTeam m 7) (if c then 1 else 0) s := by
  unfold phase1Game
  have hB1 : 2 * m - 3 - 1 = 2 * m - 4 := by omega
  have h10 : (1 : ℕ) ≠ 0 := by omega
  simp only [blackTeam_lt, ↓reduceDIte, blackTeam_div_two, blackTeam_mod_two, posOf_pairAt,
    hB1, h10, decide_eq_true_eq]

theorem phase1Game_black_posLast {m : ℕ} (hm : 4 ≤ m) (r b : Fin (2 * m - 3)) (s : Fin 4)
    (c : Bool) :
    phase1Game m hm r b s (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) c) =
      if b.val = 2 * m - 4 then
        edge4Game (blackTeam m (pairAt r b ⟨1, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨1, by omega⟩) true)
          (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) true)
          (grayTeam m 6) (grayTeam m 7) (if c then 3 else 2) s
      else
        edge3Game (blackTeam m (pairAt r b ⟨1, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨1, by omega⟩) true)
          (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) true)
          (grayTeam m 6) (grayTeam m 7) (if c then 3 else 2) s := by
  unfold phase1Game
  have hB1 : 2 * m - 3 - 1 = 2 * m - 4 := by omega
  have hne0 : 2 * m - 4 ≠ 0 := by omega
  have hne1 : 2 * m - 4 ≠ 1 := by omega
  simp only [blackTeam_lt, ↓reduceDIte, blackTeam_div_two, blackTeam_mod_two, posOf_pairAt,
    hB1, hne0, hne1, decide_eq_true_eq]

theorem phase1Game_black_posTR {m : ℕ} (hm : 4 ≤ m) (r b : Fin (2 * m - 3)) (s : Fin 4)
    (c : Bool) :
    phase1Game m hm r b s (blackTeam m (pairAt r b ⟨m - 2, by omega⟩) c) =
      edge2Game (grayTeam m 2) (grayTeam m 3)
        (blackTeam m (pairAt r b ⟨m - 2, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨m - 2, by omega⟩) true) (if c then 3 else 2) s := by
  unfold phase1Game
  have h0 : m - 2 ≠ 0 := by omega
  have h1 : m - 2 ≠ 1 := by omega
  have hL : m - 2 ≠ 2 * m - 3 - 1 := by omega
  simp only [blackTeam_lt, ↓reduceDIte, blackTeam_div_two, blackTeam_mod_two, posOf_pairAt,
    h0, h1, hL]

theorem phase1Game_black_posBR {m : ℕ} (hm : 4 ≤ m) (r b : Fin (2 * m - 3)) (s : Fin 4)
    (c : Bool) :
    phase1Game m hm r b s (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) c) =
      if b.val = 2 * m - 4 then
        edge2Game (grayTeam m 0) (grayTeam m 1)
          (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) true) (if c then 3 else 2) s
      else
        edge1Game (grayTeam m 0) (grayTeam m 1)
          (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) true) (if c then 3 else 2) s := by
  unfold phase1Game
  have h0 : m - 1 ≠ 0 := by omega
  have h1 : m - 1 ≠ 1 := by omega
  have hL : m - 1 ≠ 2 * m - 4 := by omega
  have hTR : m - 1 ≠ m - 2 := by omega
  have hB1 : 2 * m - 3 - 1 = 2 * m - 4 := by omega
  simp only [blackTeam_lt, ↓reduceDIte, blackTeam_div_two, blackTeam_mod_two, posOf_pairAt,
    h0, h1, hB1, hL, hTR, decide_eq_true_eq]

theorem phase1Game_black_top {m : ℕ} (hm : 4 ≤ m) (r b : Fin (2 * m - 3)) (s : Fin 4)
    (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k ≤ m - 3) (c : Bool) :
    phase1Game m hm r b s (blackTeam m (pairAt r b ⟨k, by omega⟩) c) =
      if b.val = 2 * m - 4 then
        edge2Game (blackTeam m (pairAt r b ⟨k, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨k, by omega⟩) true)
          (blackTeam m (pairAt r b ⟨2 * m - 3 - k, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨2 * m - 3 - k, by omega⟩) true) (if c then 1 else 0) s
      else
        edge1Game (blackTeam m (pairAt r b ⟨k, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨k, by omega⟩) true)
          (blackTeam m (pairAt r b ⟨2 * m - 3 - k, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨2 * m - 3 - k, by omega⟩) true) (if c then 1 else 0) s := by
  unfold phase1Game
  have h0 : k ≠ 0 := by omega
  have h1 : k ≠ 1 := by omega
  have hL : k ≠ 2 * m - 4 := by omega
  have hTR : k ≠ m - 2 := by omega
  have hBR : k ≠ m - 1 := by omega
  have hB1 : 2 * m - 3 - 1 = 2 * m - 4 := by omega
  simp only [blackTeam_lt, ↓reduceDIte, blackTeam_div_two, blackTeam_mod_two, posOf_pairAt,
    h0, h1, hB1, hL, hTR, hBR, hk2, decide_eq_true_eq]

theorem phase1Game_black_bot {m : ℕ} (hm : 4 ≤ m) (r b : Fin (2 * m - 3)) (s : Fin 4)
    (k : ℕ) (hk1 : 2 ≤ k) (hk2 : k ≤ m - 3) (c : Bool) :
    phase1Game m hm r b s (blackTeam m (pairAt r b ⟨2 * m - 3 - k, by omega⟩) c) =
      if b.val = 2 * m - 4 then
        edge2Game (blackTeam m (pairAt r b ⟨k, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨k, by omega⟩) true)
          (blackTeam m (pairAt r b ⟨2 * m - 3 - k, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨2 * m - 3 - k, by omega⟩) true) (if c then 3 else 2) s
      else
        edge1Game (blackTeam m (pairAt r b ⟨k, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨k, by omega⟩) true)
          (blackTeam m (pairAt r b ⟨2 * m - 3 - k, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨2 * m - 3 - k, by omega⟩) true) (if c then 3 else 2) s := by
  unfold phase1Game
  have h0 : 2 * m - 3 - k ≠ 0 := by omega
  have h1 : 2 * m - 3 - k ≠ 1 := by omega
  have hL : 2 * m - 3 - k ≠ 2 * m - 4 := by omega
  have hTR : 2 * m - 3 - k ≠ m - 2 := by omega
  have hBR : 2 * m - 3 - k ≠ m - 1 := by omega
  have hntop : ¬(2 * m - 3 - k ≤ m - 3) := by omega
  have hsub : (⟨2 * m - 3 - (2 * m - 3 - k), by omega⟩ : Fin (2 * m - 3)) = ⟨k, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hB1 : 2 * m - 3 - 1 = 2 * m - 4 := by omega
  simp only [blackTeam_lt, ↓reduceDIte, blackTeam_div_two, blackTeam_mod_two, posOf_pairAt,
    h0, h1, hB1, hL, hTR, hBR, hntop, hsub, decide_eq_true_eq]

theorem phase1Game_gray_BR {m : ℕ} (hm : 4 ≤ m) (r b : Fin (2 * m - 3)) (s : Fin 4)
    (j : Fin 2) :
    phase1Game m hm r b s (grayTeam m ⟨j.val, by omega⟩) =
      if b.val = 2 * m - 4 then
        edge2Game (grayTeam m 0) (grayTeam m 1)
          (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) true) ⟨j.val, by omega⟩ s
      else
        edge1Game (grayTeam m 0) (grayTeam m 1)
          (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) true) ⟨j.val, by omega⟩ s := by
  unfold phase1Game
  have hge : ¬((grayTeam m ⟨j.val, by omega⟩).val < 4 * m - 6) := by
    simp only [grayTeam_val hm]; omega
  have hsub : (grayTeam m ⟨j.val, by omega⟩).val - (4 * m - 6) = j.val := by
    simp only [grayTeam_val hm]; omega
  have hB1 : 2 * m - 3 - 1 = 2 * m - 4 := by omega
  simp only [hge, ↓reduceDIte, hsub, j.isLt, hB1, decide_eq_true_eq]

theorem phase1Game_gray_TR {m : ℕ} (hm : 4 ≤ m) (r b : Fin (2 * m - 3)) (s : Fin 4)
    (j : Fin 2) :
    phase1Game m hm r b s (grayTeam m ⟨2 + j.val, by omega⟩) =
      edge2Game (grayTeam m 2) (grayTeam m 3)
        (blackTeam m (pairAt r b ⟨m - 2, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨m - 2, by omega⟩) true) ⟨j.val, by omega⟩ s := by
  unfold phase1Game
  have hge : ¬((grayTeam m ⟨2 + j.val, by omega⟩).val < 4 * m - 6) := by
    simp only [grayTeam_val hm]; omega
  have hsub : (grayTeam m ⟨2 + j.val, by omega⟩).val - (4 * m - 6) = 2 + j.val := by
    simp only [grayTeam_val hm]; omega
  have hj0 : ¬(2 + j.val < 2) := by omega
  have hj2 : 2 + j.val < 4 := by omega
  have hrole : (⟨2 + j.val - 2, by omega⟩ : Fin 4) = ⟨j.val, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  simp only [hge, ↓reduceDIte, hsub, hj0, hj2, hrole]

theorem phase1Game_gray_L {m : ℕ} (hm : 4 ≤ m) (r b : Fin (2 * m - 3)) (s : Fin 4)
    (j : Fin 2) :
    phase1Game m hm r b s (grayTeam m ⟨4 + j.val, by omega⟩) =
      edge2Game (blackTeam m (pairAt r b ⟨0, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨0, by omega⟩) true)
        (grayTeam m 4) (grayTeam m 5) ⟨2 + j.val, by omega⟩ s := by
  unfold phase1Game
  have hge : ¬((grayTeam m ⟨4 + j.val, by omega⟩).val < 4 * m - 6) := by
    simp only [grayTeam_val hm]; omega
  have hsub : (grayTeam m ⟨4 + j.val, by omega⟩).val - (4 * m - 6) = 4 + j.val := by
    simp only [grayTeam_val hm]; omega
  have hj0 : ¬(4 + j.val < 2) := by omega
  have hj2 : ¬(4 + j.val < 4) := by omega
  have hj4 : 4 + j.val < 6 := by omega
  have hrole : (⟨4 + j.val - 2, by omega⟩ : Fin 4) = ⟨2 + j.val, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  simp only [hge, ↓reduceDIte, hsub, hj0, hj2, hj4, hrole]

theorem phase1Game_gray_M {m : ℕ} (hm : 4 ≤ m) (r b : Fin (2 * m - 3)) (s : Fin 4)
    (j : Fin 2) :
    phase1Game m hm r b s (grayTeam m ⟨6 + j.val, by omega⟩) =
      if b.val = 2 * m - 4 then
        edge4Game (blackTeam m (pairAt r b ⟨1, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨1, by omega⟩) true)
          (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) true)
          (grayTeam m 6) (grayTeam m 7) ⟨4 + j.val, by omega⟩ s
      else
        edge3Game (blackTeam m (pairAt r b ⟨1, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨1, by omega⟩) true)
          (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) true)
          (grayTeam m 6) (grayTeam m 7) ⟨4 + j.val, by omega⟩ s := by
  unfold phase1Game
  have hge : ¬((grayTeam m ⟨6 + j.val, by omega⟩).val < 4 * m - 6) := by
    simp only [grayTeam_val hm]; omega
  have hsub : (grayTeam m ⟨6 + j.val, by omega⟩).val - (4 * m - 6) = 6 + j.val := by
    simp only [grayTeam_val hm]; omega
  have hj0 : ¬(6 + j.val < 2) := by omega
  have hj2 : ¬(6 + j.val < 4) := by omega
  have hj4 : ¬(6 + j.val < 6) := by omega
  have hrole : (⟨6 + j.val - 2, by omega⟩ : Fin 6) = ⟨4 + j.val, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hB1 : 2 * m - 3 - 1 = 2 * m - 4 := by omega
  simp only [hge, ↓reduceDIte, hsub, hj0, hj2, hj4, hrole, hB1, decide_eq_true_eq]

theorem phase1Game_gray0 {m : ℕ} (hm : 4 ≤ m) (r b : Fin (2 * m - 3)) (s : Fin 4) :
    phase1Game m hm r b s (grayTeam m 0) =
      if b.val = 2 * m - 4 then
        edge2Game (grayTeam m 0) (grayTeam m 1)
          (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) true) 0 s
      else
        edge1Game (grayTeam m 0) (grayTeam m 1)
          (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) true) 0 s :=
  phase1Game_gray_BR hm r b s 0

theorem phase1Game_gray1 {m : ℕ} (hm : 4 ≤ m) (r b : Fin (2 * m - 3)) (s : Fin 4) :
    phase1Game m hm r b s (grayTeam m 1) =
      if b.val = 2 * m - 4 then
        edge2Game (grayTeam m 0) (grayTeam m 1)
          (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) true) 1 s
      else
        edge1Game (grayTeam m 0) (grayTeam m 1)
          (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨m - 1, by omega⟩) true) 1 s :=
  phase1Game_gray_BR hm r b s 1

theorem phase1Game_gray2 {m : ℕ} (hm : 4 ≤ m) (r b : Fin (2 * m - 3)) (s : Fin 4) :
    phase1Game m hm r b s (grayTeam m 2) =
      edge2Game (grayTeam m 2) (grayTeam m 3)
        (blackTeam m (pairAt r b ⟨m - 2, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨m - 2, by omega⟩) true) 0 s :=
  phase1Game_gray_TR hm r b s 0

theorem phase1Game_gray3 {m : ℕ} (hm : 4 ≤ m) (r b : Fin (2 * m - 3)) (s : Fin 4) :
    phase1Game m hm r b s (grayTeam m 3) =
      edge2Game (grayTeam m 2) (grayTeam m 3)
        (blackTeam m (pairAt r b ⟨m - 2, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨m - 2, by omega⟩) true) 1 s :=
  phase1Game_gray_TR hm r b s 1

theorem phase1Game_gray4 {m : ℕ} (hm : 4 ≤ m) (r b : Fin (2 * m - 3)) (s : Fin 4) :
    phase1Game m hm r b s (grayTeam m 4) =
      edge2Game (blackTeam m (pairAt r b ⟨0, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨0, by omega⟩) true)
        (grayTeam m 4) (grayTeam m 5) 2 s :=
  phase1Game_gray_L hm r b s 0

theorem phase1Game_gray5 {m : ℕ} (hm : 4 ≤ m) (r b : Fin (2 * m - 3)) (s : Fin 4) :
    phase1Game m hm r b s (grayTeam m 5) =
      edge2Game (blackTeam m (pairAt r b ⟨0, by omega⟩) false)
        (blackTeam m (pairAt r b ⟨0, by omega⟩) true)
        (grayTeam m 4) (grayTeam m 5) 3 s :=
  phase1Game_gray_L hm r b s 1

theorem phase1Game_gray6 {m : ℕ} (hm : 4 ≤ m) (r b : Fin (2 * m - 3)) (s : Fin 4) :
    phase1Game m hm r b s (grayTeam m 6) =
      if b.val = 2 * m - 4 then
        edge4Game (blackTeam m (pairAt r b ⟨1, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨1, by omega⟩) true)
          (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) true)
          (grayTeam m 6) (grayTeam m 7) 4 s
      else
        edge3Game (blackTeam m (pairAt r b ⟨1, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨1, by omega⟩) true)
          (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) true)
          (grayTeam m 6) (grayTeam m 7) 4 s :=
  phase1Game_gray_M hm r b s 0

theorem phase1Game_gray7 {m : ℕ} (hm : 4 ≤ m) (r b : Fin (2 * m - 3)) (s : Fin 4) :
    phase1Game m hm r b s (grayTeam m 7) =
      if b.val = 2 * m - 4 then
        edge4Game (blackTeam m (pairAt r b ⟨1, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨1, by omega⟩) true)
          (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) true)
          (grayTeam m 6) (grayTeam m 7) 5 s
      else
        edge3Game (blackTeam m (pairAt r b ⟨1, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨1, by omega⟩) true)
          (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) false)
          (blackTeam m (pairAt r b ⟨2 * m - 4, by omega⟩) true)
          (grayTeam m 6) (grayTeam m 7) 5 s :=
  phase1Game_gray_M hm r b s 1


/-- Helper: every team `i : Fin (4 * m + 2)` is either a `blackTeam` at some position `pos` or
one of the 8 `grayTeam`s. -/
theorem team_cases {m : ℕ} (hm : 4 ≤ m) (r b : Fin (2 * m - 3)) (i : Fin (4 * m + 2)) :
    (∃ (pos : Fin (2 * m - 3)) (c : Bool), i = blackTeam m (pairAt r b pos) c) ∨
    (∃ j : Fin 8, i = grayTeam m j) := by
  by_cases hi : i.val < 4 * m - 6
  · left
    let p : Fin (2 * m - 3) := ⟨i.val / 2, by omega⟩
    let c : Bool := decide (i.val % 2 = 1)
    refine ⟨posOf r b p, c, ?_⟩
    rw [pairAt_posOf]
    apply Fin.ext
    simp only [blackTeam_val, p, c]
    by_cases hmod : i.val % 2 = 1
    · simp only [hmod, decide_true, ↓reduceIte]; omega
    · simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  · right
    refine ⟨⟨i.val - (4 * m - 6), by omega⟩, Fin.ext (by simp only [grayTeam_val hm]; omega)⟩

theorem pairAt_inj {m : ℕ} (r b : Fin (2 * m - 3)) :
    Function.Injective (pairAt r b) := fun pos₁ pos₂ h => by
  have := congrArg (posOf r b) h
  simpa [posOf_pairAt] using this

/-- Every Phase 1 slot is irreflexive, symmetric, and has opposite home/away flags, and has no
repeaters within a 4-slot block. -/
theorem phase1_slot_props {m : ℕ} (hm : 4 ≤ m) (r b : Fin (2 * m - 3))
    (i : Fin (4 * m + 2)) :
    (∀ s : Fin 4, (phase1Game m hm r b s i).1 ≠ i) ∧
    (∀ s : Fin 4, (phase1Game m hm r b s (phase1Game m hm r b s i).1).1 = i ∧
      (phase1Game m hm r b s (phase1Game m hm r b s i).1).2 = !(phase1Game m hm r b s i).2) ∧
    (∀ (s : ℕ) (hs : s + 1 < 4),
      (phase1Game m hm r b ⟨s, by omega⟩ i).1 ≠ (phase1Game m hm r b ⟨s + 1, hs⟩ i).1) := by
  have hbt_ne : ∀ (pos₁ pos₂ : Fin (2 * m - 3)) (c₁ c₂ : Bool),
      pos₁ ≠ pos₂ ∨ c₁ ≠ c₂ → blackTeam m (pairAt r b pos₁) c₁ ≠ blackTeam m (pairAt r b pos₂) c₂ :=
    fun pos₁ pos₂ c₁ c₂ h heq => by
      obtain ⟨hp, hc⟩ := blackTeam_inj heq
      rcases h with h | h
      · exact h (pairAt_inj r b hp)
      · exact h hc
  have hgt_ne : ∀ {j₁ j₂ : Fin 8}, j₁ ≠ j₂ → grayTeam m j₁ ≠ grayTeam m j₂ :=
    fun hne heq => hne (grayTeam_inj hm heq)
  rcases team_cases hm r b i with ⟨pos, c, rfl⟩ | ⟨j, rfl⟩
  · by_cases h0 : pos.val = 0
    · have hpos : pos = ⟨0, by omega⟩ := Fin.ext h0
      rw [hpos]; simp_rw [phase1Game_black_pos0]
      refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
      · cases c <;> fin_cases s <;>
          simp [edge2Game, grayTeam_ne_blackTeam hm]
      · cases c <;> fin_cases s <;>
          simp [edge2Game, phase1Game_gray4 hm r b _, phase1Game_gray5 hm r b _]
      · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
        rcases hs' with rfl | rfl | rfl <;> cases c <;>
          simp [edge2Game, hgt_ne (by decide : (4 : Fin 8) ≠ 5),
            hgt_ne (by decide : (5 : Fin 8) ≠ 4)]
    · by_cases h1 : pos.val = 1
      · have hpos : pos = ⟨1, by omega⟩ := Fin.ext h1
        have hposne : (⟨1, by omega⟩ : Fin (2 * m - 3)) ≠ ⟨2 * m - 4, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [hpos]
        by_cases hlast : b.val = 2 * m - 4
        · simp_rw [phase1Game_black_pos1]; simp only [hlast, ↓reduceIte]
          refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
          · cases c <;> fin_cases s <;>
              simp [edge4Game, grayTeam_ne_blackTeam hm, hbt_ne _ _ _ _ (Or.inl hposne.symm)]
          · cases c <;> fin_cases s <;>
              simp [edge4Game, hlast, phase1Game_gray6 hm r b _,
                phase1Game_black_posLast hm r b _ false, phase1Game_black_posLast hm r b _ true]
          · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
            rcases hs' with rfl | rfl | rfl <;> cases c <;>
              simp [edge4Game, blackTeam_ne_grayTeam hm, grayTeam_ne_blackTeam hm]
        · simp_rw [phase1Game_black_pos1]; simp only [hlast, ↓reduceIte]
          refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
          · cases c <;> fin_cases s <;>
              simp [edge3Game, grayTeam_ne_blackTeam hm, hbt_ne _ _ _ _ (Or.inl hposne.symm)]
          · cases c <;> fin_cases s <;>
              simp [edge3Game, hlast, phase1Game_gray6 hm r b _,
                phase1Game_black_posLast hm r b _ false, phase1Game_black_posLast hm r b _ true]
          · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
            rcases hs' with rfl | rfl | rfl <;> cases c <;>
              simp [edge3Game, blackTeam_ne_grayTeam hm, grayTeam_ne_blackTeam hm]
      · by_cases hL : pos.val = 2 * m - 4
        · have hpos : pos = ⟨2 * m - 4, by omega⟩ := Fin.ext hL
          have hposne : (⟨1, by omega⟩ : Fin (2 * m - 3)) ≠ ⟨2 * m - 4, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [hpos]
          by_cases hlast : b.val = 2 * m - 4
          · simp_rw [phase1Game_black_posLast]; simp only [hlast, ↓reduceIte]
            refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
            · cases c <;> fin_cases s <;>
                simp [edge4Game, grayTeam_ne_blackTeam hm, hbt_ne _ _ _ _ (Or.inl hposne)]
            · cases c <;> fin_cases s <;>
                simp [edge4Game, hlast, phase1Game_gray7 hm r b _,
                  phase1Game_black_pos1 hm r b _ false, phase1Game_black_pos1 hm r b _ true]
            · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
              rcases hs' with rfl | rfl | rfl <;> cases c <;>
                simp [edge4Game, blackTeam_ne_grayTeam hm, grayTeam_ne_blackTeam hm]
          · simp_rw [phase1Game_black_posLast]; simp only [hlast, ↓reduceIte]
            refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
            · cases c <;> fin_cases s <;>
                simp [edge3Game, grayTeam_ne_blackTeam hm, hbt_ne _ _ _ _ (Or.inl hposne)]
            · cases c <;> fin_cases s <;>
                simp [edge3Game, hlast, phase1Game_gray7 hm r b _,
                  phase1Game_black_pos1 hm r b _ false, phase1Game_black_pos1 hm r b _ true]
            · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
              rcases hs' with rfl | rfl | rfl <;> cases c <;>
                simp [edge3Game, blackTeam_ne_grayTeam hm, (blackTeam_ne_grayTeam hm _ _ _).symm]
        · by_cases hTR : pos.val = m - 2
          · have hpos : pos = ⟨m - 2, by omega⟩ := Fin.ext hTR
            rw [hpos]; simp_rw [phase1Game_black_posTR]
            refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
            · cases c <;> fin_cases s <;>
                simp [edge2Game, (blackTeam_ne_grayTeam hm _ _ _).symm]
            · cases c <;> fin_cases s <;>
                simp [edge2Game, phase1Game_gray2 hm r b _, phase1Game_gray3 hm r b _]
            · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
              rcases hs' with rfl | rfl | rfl <;> cases c <;>
                simp [edge2Game, hgt_ne (by decide : (2 : Fin 8) ≠ 3),
                  hgt_ne (by decide : (3 : Fin 8) ≠ 2)]
          · by_cases hBR : pos.val = m - 1
            · have hpos : pos = ⟨m - 1, by omega⟩ := Fin.ext hBR
              rw [hpos]
              by_cases hlast : b.val = 2 * m - 4
              · simp_rw [phase1Game_black_posBR]; simp only [hlast, ↓reduceIte]
                refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
                · cases c <;> fin_cases s <;>
                    simp [edge2Game, (blackTeam_ne_grayTeam hm _ _ _).symm]
                · cases c <;> fin_cases s <;>
                    simp [edge2Game, hlast, phase1Game_gray0 hm r b _,
                      phase1Game_gray1 hm r b _]
                · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
                  rcases hs' with rfl | rfl | rfl <;> cases c <;>
                    simp [edge2Game, hgt_ne (by decide : (0 : Fin 8) ≠ 1),
                      hgt_ne (by decide : (1 : Fin 8) ≠ 0)]
              · simp_rw [phase1Game_black_posBR]; simp only [hlast, ↓reduceIte]
                refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
                · cases c <;> fin_cases s <;>
                    simp [edge1Game, (blackTeam_ne_grayTeam hm _ _ _).symm]
                · cases c <;> fin_cases s <;>
                    simp [edge1Game, hlast, phase1Game_gray0 hm r b _,
                      phase1Game_gray1 hm r b _]
                · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
                  rcases hs' with rfl | rfl | rfl <;> cases c <;>
                    simp [edge1Game, hgt_ne (by decide : (0 : Fin 8) ≠ 1),
                      hgt_ne (by decide : (1 : Fin 8) ≠ 0)]
            · by_cases htop : pos.val ≤ m - 3
              · have hk1 : 2 ≤ pos.val := by omega
                have hnepos : (⟨pos.val, pos.isLt⟩ : Fin (2 * m - 3)) ≠
                    ⟨2 * m - 3 - pos.val, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                by_cases hlast : b.val = 2 * m - 4
                · simp_rw [phase1Game_black_top hm r b _ pos.val hk1 htop c]
                  simp only [hlast, ↓reduceIte]
                  refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
                  · cases c <;> fin_cases s <;>
                      simp [edge2Game, hbt_ne _ _ _ _ (Or.inl hnepos.symm)]
                  · cases c <;> fin_cases s <;>
                      simp [edge2Game, hlast, phase1Game_black_bot hm r b _ pos.val hk1 htop false,
                        phase1Game_black_bot hm r b _ pos.val hk1 htop true]
                  · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
                    rcases hs' with rfl | rfl | rfl <;> cases c <;>
                      simp [edge2Game, hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true),
                        hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true.symm)]
                · simp_rw [phase1Game_black_top hm r b _ pos.val hk1 htop c]
                  simp only [hlast, ↓reduceIte]
                  refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
                  · cases c <;> fin_cases s <;>
                      simp [edge1Game, hbt_ne _ _ _ _ (Or.inl hnepos.symm)]
                  · cases c <;> fin_cases s <;>
                      simp [edge1Game, hlast, phase1Game_black_bot hm r b _ pos.val hk1 htop false,
                        phase1Game_black_bot hm r b _ pos.val hk1 htop true]
                  · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
                    rcases hs' with rfl | rfl | rfl <;> cases c <;>
                      simp [edge1Game, hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true),
                        hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true.symm)]
              · let k := 2 * m - 3 - pos.val
                have hk1 : 2 ≤ k := by omega
                have hk2 : k ≤ m - 3 := by omega
                have hpos : pos = ⟨2 * m - 3 - k, by omega⟩ := Fin.ext (by dsimp [k]; omega)
                have hnepos : (⟨k, by omega⟩ : Fin (2 * m - 3)) ≠ ⟨2 * m - 3 - k, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega
                rw [hpos]
                by_cases hlast : b.val = 2 * m - 4
                · simp_rw [phase1Game_black_bot hm r b _ k hk1 hk2 c]; simp only [hlast, ↓reduceIte]
                  refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
                  · cases c <;> fin_cases s <;>
                      simp [edge2Game, hbt_ne _ _ _ _ (Or.inl hnepos)]
                  · cases c <;> fin_cases s <;>
                      simp [edge2Game, hlast, phase1Game_black_top hm r b _ k hk1 hk2 false,
                        phase1Game_black_top hm r b _ k hk1 hk2 true]
                  · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
                    rcases hs' with rfl | rfl | rfl <;> cases c <;>
                      simp [edge2Game, hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true),
                        hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true.symm)]
                · simp_rw [phase1Game_black_bot hm r b _ k hk1 hk2 c]; simp only [hlast, ↓reduceIte]
                  refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
                  · cases c <;> fin_cases s <;>
                      simp [edge1Game, hbt_ne _ _ _ _ (Or.inl hnepos)]
                  · cases c <;> fin_cases s <;>
                      simp [edge1Game, hlast, phase1Game_black_top hm r b _ k hk1 hk2 false,
                        phase1Game_black_top hm r b _ k hk1 hk2 true]
                  · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
                    rcases hs' with rfl | rfl | rfl <;> cases c <;>
                      simp [edge1Game, hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true),
                        hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true.symm)]
  · rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases hlast : b.val = 2 * m - 4
      · simp_rw [phase1Game_gray0 hm r b _]; simp only [hlast, ↓reduceIte]
        refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
        · fin_cases s <;> simp [edge2Game, blackTeam_ne_grayTeam hm]
        · fin_cases s <;> simp [edge2Game, hlast, phase1Game_black_posBR hm r b _ false,
            phase1Game_black_posBR hm r b _ true]
        · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
          rcases hs' with rfl | rfl | rfl <;>
            simp [edge2Game, hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true),
              hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true.symm)]
      · simp_rw [phase1Game_gray0 hm r b _]; simp only [hlast, ↓reduceIte]
        refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
        · fin_cases s <;> simp [edge1Game, blackTeam_ne_grayTeam hm]
        · fin_cases s <;> simp [edge1Game, hlast, phase1Game_black_posBR hm r b _ false,
            phase1Game_black_posBR hm r b _ true]
        · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
          rcases hs' with rfl | rfl | rfl <;>
            simp [edge1Game, hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true),
              hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true.symm)]
    · by_cases hlast : b.val = 2 * m - 4
      · simp_rw [phase1Game_gray1 hm r b _]; simp only [hlast, ↓reduceIte]
        refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
        · fin_cases s <;> simp [edge2Game, blackTeam_ne_grayTeam hm]
        · fin_cases s <;> simp [edge2Game, hlast, phase1Game_black_posBR hm r b _ false,
            phase1Game_black_posBR hm r b _ true]
        · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
          rcases hs' with rfl | rfl | rfl <;>
            simp [edge2Game, hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true),
              hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true.symm)]
      · simp_rw [phase1Game_gray1 hm r b _]; simp only [hlast, ↓reduceIte]
        refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
        · fin_cases s <;> simp [edge1Game, blackTeam_ne_grayTeam hm]
        · fin_cases s <;> simp [edge1Game, hlast, phase1Game_black_posBR hm r b _ false,
            phase1Game_black_posBR hm r b _ true]
        · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
          rcases hs' with rfl | rfl | rfl <;>
            simp [edge1Game, hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true),
              hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true.symm)]
    · simp_rw [phase1Game_gray2 hm r b _]
      refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
      · fin_cases s <;> simp [edge2Game, blackTeam_ne_grayTeam hm]
      · fin_cases s <;> simp [edge2Game, phase1Game_black_posTR hm r b _ false,
          phase1Game_black_posTR hm r b _ true]
      · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
        rcases hs' with rfl | rfl | rfl <;>
          simp [edge2Game, hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true),
            hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true.symm)]
    · simp_rw [phase1Game_gray3 hm r b _]
      refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
      · fin_cases s <;> simp [edge2Game, blackTeam_ne_grayTeam hm]
      · fin_cases s <;> simp [edge2Game, phase1Game_black_posTR hm r b _ false,
          phase1Game_black_posTR hm r b _ true]
      · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
        rcases hs' with rfl | rfl | rfl <;>
          simp [edge2Game, hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true),
            hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true.symm)]
    · simp_rw [phase1Game_gray4 hm r b _]
      refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
      · fin_cases s <;> simp [edge2Game, blackTeam_ne_grayTeam hm]
      · fin_cases s <;> simp [edge2Game, phase1Game_black_pos0 hm r b _ false,
          phase1Game_black_pos0 hm r b _ true]
      · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
        rcases hs' with rfl | rfl | rfl <;>
          simp [edge2Game, hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true),
            hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true.symm)]
    · simp_rw [phase1Game_gray5 hm r b _]
      refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
      · fin_cases s <;> simp [edge2Game, blackTeam_ne_grayTeam hm]
      · fin_cases s <;> simp [edge2Game, phase1Game_black_pos0 hm r b _ false,
          phase1Game_black_pos0 hm r b _ true]
      · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
        rcases hs' with rfl | rfl | rfl <;>
          simp [edge2Game, hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true),
            hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true.symm)]
    · by_cases hlast : b.val = 2 * m - 4
      · simp_rw [phase1Game_gray6 hm r b _]; simp only [hlast, ↓reduceIte]
        refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
        · fin_cases s <;> simp [edge4Game, blackTeam_ne_grayTeam hm]
        · fin_cases s <;> simp [edge4Game, hlast, phase1Game_black_pos1 hm r b _ false,
            phase1Game_black_pos1 hm r b _ true]
        · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
          rcases hs' with rfl | rfl | rfl <;>
            simp [edge4Game, hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true),
              hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true.symm)]
      · simp_rw [phase1Game_gray6 hm r b _]; simp only [hlast, ↓reduceIte]
        refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
        · fin_cases s <;> simp [edge3Game, blackTeam_ne_grayTeam hm]
        · fin_cases s <;> simp [edge3Game, hlast, phase1Game_black_pos1 hm r b _ false,
            phase1Game_black_pos1 hm r b _ true]
        · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
          rcases hs' with rfl | rfl | rfl <;>
            simp [edge3Game, hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true),
              hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true.symm)]
    · by_cases hlast : b.val = 2 * m - 4
      · simp_rw [phase1Game_gray7 hm r b _]; simp only [hlast, ↓reduceIte]
        refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
        · fin_cases s <;> simp [edge4Game, blackTeam_ne_grayTeam hm]
        · fin_cases s <;> simp [edge4Game, hlast, phase1Game_black_posLast hm r b _ false,
            phase1Game_black_posLast hm r b _ true]
        · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
          rcases hs' with rfl | rfl | rfl <;>
            simp [edge4Game, hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true),
              hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true.symm)]
      · simp_rw [phase1Game_gray7 hm r b _]; simp only [hlast, ↓reduceIte]
        refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_⟩
        · fin_cases s <;> simp [edge3Game, blackTeam_ne_grayTeam hm]
        · fin_cases s <;> simp [edge3Game, hlast, phase1Game_black_posLast hm r b _ false,
            phase1Game_black_posLast hm r b _ true]
        · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
          rcases hs' with rfl | rfl | rfl <;>
            simp [edge3Game, hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true),
              hbt_ne _ _ _ _ (Or.inr Bool.false_ne_true.symm)]

/-- Exact `HAP4` pattern of team `i` in Phase 1 block `b`. -/
def phase1HAP (m : ℕ) (r b : Fin (2 * m - 3)) (i : Fin (4 * m + 2)) : HAP4 :=
  let B := 2 * m - 3
  let isLast : Bool := decide (b.val = B - 1)
  if hi : i.val < 4 * m - 6 then
    let pos := posOf r b ⟨i.val / 2, by omega⟩
    if pos.val = 0 then .HAAH
    else if pos.val = m - 2 then .AHHA
    else if pos.val ≤ m - 3 then if isLast then .HAAH else .HHAA
    else if isLast then .AHHA else .AAHH
  else
    let j := i.val - (4 * m - 6)
    if j < 2 then if isLast then .HAAH else .HHAA
    else if j < 4 then .HAAH
    else if j < 6 then .AHHA
    else if j = 6 then if isLast then .AHHA else .AAHH
    else if isLast then .HAAH else .HHAA

theorem phase1Game_snd_eq_hap {m : ℕ} (hm : 4 ≤ m) (r b : Fin (2 * m - 3))
    (s : Fin 4) (i : Fin (4 * m + 2)) :
    (phase1Game m hm r b s i).2 = hap4Bool (phase1HAP m r b i) s := by
  rcases team_cases hm r b i with ⟨pos, c, rfl⟩ | ⟨j, rfl⟩
  · have hhap : phase1HAP m r b (blackTeam m (pairAt r b pos) c) =
        if pos.val = 0 then .HAAH
        else if pos.val = m - 2 then .AHHA
        else if pos.val ≤ m - 3 then if b.val = 2 * m - 4 then .HAAH else .HHAA
        else if b.val = 2 * m - 4 then .AHHA else .AAHH := by
      unfold phase1HAP
      have hB1 : 2 * m - 3 - 1 = 2 * m - 4 := by omega
      simp only [blackTeam_lt, ↓reduceDIte, blackTeam_div_two, posOf_pairAt, hB1, decide_eq_true_eq]
    rw [hhap]
    by_cases h0 : pos.val = 0
    · have hpos : pos = ⟨0, by omega⟩ := Fin.ext h0
      rw [hpos, phase1Game_black_pos0, edge2Game_snd]; cases c <;> simp
    · by_cases h1 : pos.val = 1
      · have hpos : pos = ⟨1, by omega⟩ := Fin.ext h1
        rw [hpos, phase1Game_black_pos1]
        have hle : (1 : ℕ) ≤ m - 3 := by omega
        have hne : (1 : ℕ) ≠ m - 2 := by omega
        by_cases hlast : b.val = 2 * m - 4
        · simp only [hlast, ↓reduceIte, hle, hne, edge4Game_snd]; cases c <;> simp
        · simp only [hlast, ↓reduceIte, hle, hne, edge3Game_snd]; cases c <;> simp
      · by_cases hL : pos.val = 2 * m - 4
        · have hpos : pos = ⟨2 * m - 4, by omega⟩ := Fin.ext hL
          rw [hpos, phase1Game_black_posLast]
          have hne0 : 2 * m - 4 ≠ 0 := by omega
          have hne2 : 2 * m - 4 ≠ m - 2 := by omega
          have hnle : ¬(2 * m - 4 ≤ m - 3) := by omega
          by_cases hlast : b.val = 2 * m - 4
          · simp only [hlast, ↓reduceIte, hne0, hne2, hnle, edge4Game_snd]; cases c <;> simp
          · simp only [hlast, ↓reduceIte, hne0, hne2, hnle, edge3Game_snd]; cases c <;> simp
        · by_cases hTR : pos.val = m - 2
          · have hpos : pos = ⟨m - 2, by omega⟩ := Fin.ext hTR
            rw [hpos, phase1Game_black_posTR, edge2Game_snd]
            have hne0 : m - 2 ≠ 0 := by omega
            cases c <;> simp [hne0]
          · by_cases hBR : pos.val = m - 1
            · have hpos : pos = ⟨m - 1, by omega⟩ := Fin.ext hBR
              rw [hpos, phase1Game_black_posBR]
              have hne0 : m - 1 ≠ 0 := by omega
              have hne2 : m - 1 ≠ m - 2 := by omega
              have hnle : ¬(m - 1 ≤ m - 3) := by omega
              by_cases hlast : b.val = 2 * m - 4
              · simp only [hlast, ↓reduceIte, hne0, hne2, hnle, edge2Game_snd]; cases c <;> simp
              · simp only [hlast, ↓reduceIte, hne0, hne2, hnle, edge1Game_snd]; cases c <;> simp
            · by_cases htop : pos.val ≤ m - 3
              · rw [show phase1Game m hm r b s (blackTeam m (pairAt r b pos) c) =
                    phase1Game m hm r b s (blackTeam m (pairAt r b ⟨pos.val, pos.isLt⟩) c) from rfl,
                  phase1Game_black_top hm r b s pos.val (by omega) htop c]
                by_cases hlast : b.val = 2 * m - 4
                · simp only [hlast, ↓reduceIte, h0, hTR, htop, edge2Game_snd]; cases c <;> simp
                · simp only [hlast, ↓reduceIte, h0, hTR, htop, edge1Game_snd]; cases c <;> simp
              · let k := 2 * m - 3 - pos.val
                have hpos : pos = ⟨2 * m - 3 - k, by omega⟩ := Fin.ext (by dsimp [k]; omega)
                rw [hpos, phase1Game_black_bot hm r b s k (by omega) (by omega) c]
                have hne0 : 2 * m - 3 - k ≠ 0 := by omega
                have hne2 : 2 * m - 3 - k ≠ m - 2 := by omega
                have hnle : ¬(2 * m - 3 - k ≤ m - 3) := by omega
                by_cases hlast : b.val = 2 * m - 4
                · simp only [hlast, ↓reduceIte, hne0, hne2, hnle, edge2Game_snd]; cases c <;> simp
                · simp only [hlast, ↓reduceIte, hne0, hne2, hnle, edge1Game_snd]; cases c <;> simp
  · have hge : ¬((grayTeam m j).val < 4 * m - 6) := by simp only [grayTeam_val hm]; omega
    have hsub : (grayTeam m j).val - (4 * m - 6) = j.val := by simp only [grayTeam_val hm]; omega
    have hB1 : 2 * m - 3 - 1 = 2 * m - 4 := by omega
    rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [phase1Game_gray0 hm r b s]
      unfold phase1HAP; simp only [hge, ↓reduceDIte, hsub, hB1, decide_eq_true_eq]
      by_cases hlast : b.val = 2 * m - 4
      · simp [hlast, edge2Game_snd]
      · simp [hlast, edge1Game_snd]
    · rw [phase1Game_gray1 hm r b s]
      unfold phase1HAP; simp only [hge, ↓reduceDIte, hsub, hB1, decide_eq_true_eq]
      by_cases hlast : b.val = 2 * m - 4
      · simp [hlast, edge2Game_snd]
      · simp [hlast, edge1Game_snd]
    · rw [phase1Game_gray2 hm r b s, edge2Game_snd]
      unfold phase1HAP; simp [hge, hsub]
    · rw [phase1Game_gray3 hm r b s, edge2Game_snd]
      unfold phase1HAP; simp [hge, hsub]
    · rw [phase1Game_gray4 hm r b s, edge2Game_snd]
      unfold phase1HAP; simp [hge, hsub]
    · rw [phase1Game_gray5 hm r b s, edge2Game_snd]
      unfold phase1HAP; simp [hge, hsub]
    · rw [phase1Game_gray6 hm r b s]
      unfold phase1HAP; simp only [hge, ↓reduceDIte, hsub, hB1, decide_eq_true_eq]
      by_cases hlast : b.val = 2 * m - 4
      · simp [hlast, edge4Game_snd]
      · simp [hlast, edge3Game_snd]
    · rw [phase1Game_gray7 hm r b s]
      unfold phase1HAP; simp only [hge, ↓reduceDIte, hsub, hB1, decide_eq_true_eq]
      by_cases hlast : b.val = 2 * m - 4
      · simp [hlast, edge4Game_snd]
      · simp [hlast, edge3Game_snd]

theorem phase1HAP_compat {m : ℕ} (hm : 4 ≤ m) (r : Fin (2 * m - 3))
    (b : ℕ) (hb : b + 1 < 2 * m - 3) (i : Fin (4 * m + 2)) :
    hap4Compat (phase1HAP m r ⟨b, by omega⟩ i) (phase1HAP m r ⟨b + 1, hb⟩ i) = true := by
  unfold phase1HAP
  have hB1 : 2 * m - 3 - 1 = 2 * m - 4 := by omega
  have hb_ne : b ≠ 2 * m - 4 := by omega
  by_cases hi : i.val < 4 * m - 6
  · simp only [hi, ↓reduceDIte, hB1, hb_ne, decide_false, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq]
    set p : Fin (2 * m - 3) := ⟨i.val / 2, by omega⟩
    set pos := posOf r ⟨b, by omega⟩ p
    have hnext := posOf_succ r b hb p
    have hpos_lt : pos.val < 2 * m - 3 := pos.isLt
    by_cases h0 : pos.val = 0
    · have hnext_val : (posOf r ⟨b + 1, hb⟩ p).val = 2 * m - 4 := by
        rw [hnext, h0]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hn1 : 2 * m - 4 ≠ 0 := by omega
      have hn2 : 2 * m - 4 ≠ m - 2 := by omega
      have hn3 : ¬(2 * m - 4 ≤ m - 3) := by omega
      simp only [h0, ↓reduceIte, hnext_val, hn1, hn2, hn3]
      split_ifs <;> decide
    · have hnext_val : (posOf r ⟨b + 1, hb⟩ p).val = pos.val - 1 := by
        rw [hnext]
        have : pos.val + (2 * m - 3) - 1 = (pos.val - 1) + (2 * m - 3) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [h0, ↓reduceIte, hnext_val]
      by_cases hTR : pos.val = m - 2
      · have h1 : pos.val - 1 ≠ 0 := by omega
        have h2 : pos.val - 1 ≠ m - 2 := by omega
        have h3 : pos.val - 1 ≤ m - 3 := by omega
        simp only [h1, h2, h3, ↓reduceIte]
        simp only [hTR, ↓reduceIte]
        split_ifs <;> decide
      · by_cases htop : pos.val ≤ m - 3
        · by_cases h1 : pos.val = 1
          · have hs0 : pos.val - 1 = 0 := by omega
            simp only [hTR, htop, hs0, ↓reduceIte]; decide
          · have hs0 : pos.val - 1 ≠ 0 := by omega
            have hsTR : pos.val - 1 ≠ m - 2 := by omega
            have hstop : pos.val - 1 ≤ m - 3 := by omega
            simp only [hTR, htop, hs0, hsTR, hstop, ↓reduceIte]
            split_ifs <;> decide
        · by_cases hBR : pos.val = m - 1
          · have hs0 : pos.val - 1 ≠ 0 := by omega
            have hsTR : pos.val - 1 = m - 2 := by omega
            simp only [hTR, htop, hs0, ↓reduceIte]
            simp only [hsTR, ↓reduceIte]
            decide
          · have hs0 : pos.val - 1 ≠ 0 := by omega
            have hsTR : pos.val - 1 ≠ m - 2 := by omega
            have hstop : ¬(pos.val - 1 ≤ m - 3) := by omega
            simp only [hTR, htop, hs0, hsTR, hstop, ↓reduceIte]
            split_ifs <;> decide
  · simp only [hi, ↓reduceDIte, hB1, hb_ne, decide_false, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq]
    split_ifs <;> decide

theorem phase1HAP_last_alternates {m : ℕ} (hm : 4 ≤ m) (r : Fin (2 * m - 3))
    (i : Fin (4 * m + 2)) :
    (phase1Game m hm r ⟨2 * m - 4, by omega⟩ 2 i).2 ≠
      (phase1Game m hm r ⟨2 * m - 4, by omega⟩ 3 i).2 := by
  rw [phase1Game_snd_eq_hap, phase1Game_snd_eq_hap]
  unfold phase1HAP
  have hB1 : 2 * m - 3 - 1 = 2 * m - 4 := by omega
  simp only [hB1, decide_true, ↓reduceIte]
  split_ifs <;> decide

/-- Two distinct Phase 1 blocks never match a team with the same opponent (needed for no-repeater
across block boundaries). -/
theorem phase1_opp_ne_across_blocks {m : ℕ} (hm : 4 ≤ m) (r : Fin (2 * m - 3))
    (b : ℕ) (hb : b + 1 < 2 * m - 3) (i : Fin (4 * m + 2)) :
    (phase1Game m hm r ⟨b, by omega⟩ 3 i).1 ≠ (phase1Game m hm r ⟨b + 1, hb⟩ 0 i).1 := by
  have hpair_ne : ∀ (p₁ p₂ : Fin (2 * m - 3)), p₁ ≠ p₂ →
      ∀ c₁ c₂ : Bool, blackTeam m p₁ c₁ ≠ blackTeam m p₂ c₂ := fun p₁ p₂ hp c₁ c₂ h =>
    hp (blackTeam_inj h).1
  have hgt_ne : ∀ {j₁ j₂ : Fin 8}, j₁ ≠ j₂ → grayTeam m j₁ ≠ grayTeam m j₂ :=
    fun hne heq => hne (grayTeam_inj hm heq)
  have hpos_ne : ∀ (a c : Fin (2 * m - 3)),
      (a.val + b) % (2 * m - 3) ≠ (c.val + (b + 1)) % (2 * m - 3) →
      pairAt r ⟨b, by omega⟩ a ≠ pairAt r ⟨b + 1, hb⟩ c := by
    intro a c hne heq
    apply hne
    have hv := congrArg Fin.val heq
    simp only [pairAt_val] at hv
    have hB : 0 < 2 * m - 3 := by omega
    have h1 : (a.val + b + r.val) % (2 * m - 3) =
        ((a.val + b) % (2 * m - 3) + r.val) % (2 * m - 3) := by
      rw [Nat.mod_add_mod]
    have h2 : (c.val + (b + 1) + r.val) % (2 * m - 3) =
        ((c.val + (b + 1)) % (2 * m - 3) + r.val) % (2 * m - 3) := by
      rw [Nat.mod_add_mod]
    rw [h1, h2] at hv
    have hr : r.val < 2 * m - 3 := r.isLt
    have ha : (a.val + b) % (2 * m - 3) < 2 * m - 3 := Nat.mod_lt _ hB
    have hc : (c.val + (b + 1)) % (2 * m - 3) < 2 * m - 3 := Nat.mod_lt _ hB
    by_cases hA : (a.val + b) % (2 * m - 3) + r.val < 2 * m - 3 <;>
      by_cases hC : (c.val + (b + 1)) % (2 * m - 3) + r.val < 2 * m - 3
    · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hC] at hv; omega
    · have hClt : (c.val + (b + 1)) % (2 * m - 3) + r.val - (2 * m - 3) < 2 * m - 3 := by omega
      rw [Nat.mod_eq_of_lt hA, show (c.val + (b + 1)) % (2 * m - 3) + r.val =
          ((c.val + (b + 1)) % (2 * m - 3) + r.val - (2 * m - 3)) + (2 * m - 3) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hClt] at hv; omega
    · have hAlt : (a.val + b) % (2 * m - 3) + r.val - (2 * m - 3) < 2 * m - 3 := by omega
      rw [show (a.val + b) % (2 * m - 3) + r.val =
          ((a.val + b) % (2 * m - 3) + r.val - (2 * m - 3)) + (2 * m - 3) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hAlt, Nat.mod_eq_of_lt hC] at hv; omega
    · have hAlt : (a.val + b) % (2 * m - 3) + r.val - (2 * m - 3) < 2 * m - 3 := by omega
      have hClt : (c.val + (b + 1)) % (2 * m - 3) + r.val - (2 * m - 3) < 2 * m - 3 := by omega
      rw [show (a.val + b) % (2 * m - 3) + r.val =
          ((a.val + b) % (2 * m - 3) + r.val - (2 * m - 3)) + (2 * m - 3) by omega,
        show (c.val + (b + 1)) % (2 * m - 3) + r.val =
          ((c.val + (b + 1)) % (2 * m - 3) + r.val - (2 * m - 3)) + (2 * m - 3) by omega,
        Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hAlt,
        Nat.mod_eq_of_lt hClt] at hv; omega
  have hshift_ne : ∀ (pos : Fin (2 * m - 3)),
      pairAt r ⟨b, by omega⟩ pos ≠ pairAt r ⟨b + 1, hb⟩ pos := fun pos =>
    hpos_ne pos pos (by
      have hB : 2 ≤ 2 * m - 3 := by omega
      intro heq
      have h1 : (pos.val + (b + 1)) % (2 * m - 3) =
          ((pos.val + b) % (2 * m - 3) + 1) % (2 * m - 3) := by
        rw [Nat.mod_add_mod, show pos.val + b + 1 = pos.val + (b + 1) by omega]
      rw [h1] at heq
      have hlt : (pos.val + b) % (2 * m - 3) < 2 * m - 3 := Nat.mod_lt _ (by omega)
      by_cases hlast : (pos.val + b) % (2 * m - 3) + 1 < 2 * m - 3
      · rw [Nat.mod_eq_of_lt hlast] at heq; omega
      · rw [show (pos.val + b) % (2 * m - 3) + 1 = 2 * m - 3 by omega, Nat.mod_self] at heq; omega)
  have hstep2_ne : ∀ (u : ℕ),
      (u + b) % (2 * m - 3) ≠ ((u + 1) + (b + 1)) % (2 * m - 3) := by
    intro u heq
    have h2 : (u + 1 + (b + 1)) % (2 * m - 3) =
        ((u + b) % (2 * m - 3) + 2) % (2 * m - 3) := by
      rw [Nat.mod_add_mod, show u + b + 2 = u + 1 + (b + 1) by omega]
    rw [h2] at heq
    have hlt : (u + b) % (2 * m - 3) < 2 * m - 3 := Nat.mod_lt _ (by omega)
    by_cases hlt2 : (u + b) % (2 * m - 3) + 2 < 2 * m - 3
    · rw [Nat.mod_eq_of_lt hlt2] at heq; omega
    · have hsublt : (u + b) % (2 * m - 3) + 2 - (2 * m - 3) < 2 * m - 3 := by omega
      rw [show (u + b) % (2 * m - 3) + 2 =
          ((u + b) % (2 * m - 3) + 2 - (2 * m - 3)) + (2 * m - 3) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hsublt] at heq; omega
  rcases team_cases hm r ⟨b, by omega⟩ i with ⟨pos, c, rfl⟩ | ⟨j, rfl⟩
  · have hmove : pairAt r ⟨b, by omega⟩ pos =
        pairAt r ⟨b + 1, hb⟩
          ⟨(pos.val + (2 * m - 3) - 1) % (2 * m - 3), Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      simp only [pairAt_val]
      have hpos : pos.val < 2 * m - 3 := pos.isLt
      rw [Nat.add_assoc ((pos.val + (2 * m - 3) - 1) % (2 * m - 3)) (b + 1) r.val,
        Nat.mod_add_mod,
        show pos.val + (2 * m - 3) - 1 + (b + 1 + r.val) =
          (pos.val + b + r.val) + (2 * m - 3) by omega,
        Nat.add_mod_right]
    have hnext_eq : blackTeam m (pairAt r ⟨b, by omega⟩ pos) c =
        blackTeam m (pairAt r ⟨b + 1, hb⟩
          ⟨(pos.val + (2 * m - 3) - 1) % (2 * m - 3), Nat.mod_lt _ (by omega)⟩) c :=
      congrArg (fun p => blackTeam m p c) hmove
    have hb_ne : b ≠ 2 * m - 4 := by omega
    by_cases h0 : pos.val = 0
    · have hpos : pos = ⟨0, by omega⟩ := Fin.ext h0
      have hmv : (⟨(pos.val + (2 * m - 3) - 1) % (2 * m - 3), Nat.mod_lt _ (by omega)⟩ :
          Fin (2 * m - 3)) = ⟨2 * m - 4, by omega⟩ := by
        apply Fin.ext; dsimp; rw [h0, Nat.mod_eq_of_lt (by omega)]; omega
      conv_rhs => rw [hnext_eq, hmv]
      conv_lhs => rw [hpos]
      rw [phase1Game_black_pos0, phase1Game_black_posLast]
      split_ifs <;> cases c <;>
        simp [edge2Game, edge3Game, edge4Game, (blackTeam_ne_grayTeam hm _ _ _).symm,
          hgt_ne (by decide : (5 : Fin 8) ≠ 7)]
    · have hmv_val : (pos.val + (2 * m - 3) - 1) % (2 * m - 3) = pos.val - 1 := by
        have : pos.val + (2 * m - 3) - 1 = (pos.val - 1) + (2 * m - 3) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hmv : (⟨(pos.val + (2 * m - 3) - 1) % (2 * m - 3), Nat.mod_lt _ (by omega)⟩ :
          Fin (2 * m - 3)) = ⟨pos.val - 1, by omega⟩ := Fin.ext hmv_val
      by_cases h1 : pos.val = 1
      · have hpos : pos = ⟨1, by omega⟩ := Fin.ext h1
        have hmv0 : (⟨pos.val - 1, by omega⟩ : Fin (2 * m - 3)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        conv_rhs => rw [hnext_eq, hmv, hmv0]
        conv_lhs => rw [hpos]
        rw [phase1Game_black_pos1, phase1Game_black_pos0]
        simp only [hb_ne, ↓reduceIte]
        cases c <;> simp [edge3Game, edge2Game, blackTeam_ne_grayTeam hm,
          hgt_ne (by decide : (6 : Fin 8) ≠ 5)]
      · by_cases hL : pos.val = 2 * m - 4
        · have hpos : pos = ⟨2 * m - 4, by omega⟩ := Fin.ext hL
          conv_rhs => rw [hnext_eq, hmv]
          conv_lhs => rw [hpos]
          rw [phase1Game_black_posLast]
          simp only [hb_ne, ↓reduceIte]
          by_cases hm4 : m = 4
          · have hmv3 : (⟨pos.val - 1, by omega⟩ : Fin (2 * m - 3)) = ⟨m - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hmv3, phase1Game_black_posBR]
            split_ifs <;> cases c <;>
              simp [edge3Game, edge1Game, edge2Game, blackTeam_ne_grayTeam hm,
                hgt_ne (by decide : (7 : Fin 8) ≠ 1)]
          · have hmvk : (⟨pos.val - 1, by omega⟩ : Fin (2 * m - 3)) =
                ⟨2 * m - 3 - 2, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hmvk, phase1Game_black_bot hm r _ _ 2 (by omega) (by omega)]
            have hne12 : pairAt r ⟨b, by omega⟩ ⟨1, by omega⟩ ≠
                pairAt r ⟨b + 1, hb⟩ ⟨2, by omega⟩ :=
              hpos_ne ⟨1, by omega⟩ ⟨2, by omega⟩ (hstep2_ne 1)
            split_ifs <;> cases c <;>
              simp [edge3Game, edge1Game, edge2Game,
                (blackTeam_ne_grayTeam hm _ _ _).symm, hpair_ne _ _ hne12]
        · by_cases hTR : pos.val = m - 2
          · have hpos : pos = ⟨m - 2, by omega⟩ := Fin.ext hTR
            conv_rhs => rw [hnext_eq, hmv]
            conv_lhs => rw [hpos]
            rw [phase1Game_black_posTR]
            by_cases hm4 : m = 4
            · have hmv1 : (⟨pos.val - 1, by omega⟩ : Fin (2 * m - 3)) = ⟨1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hmv1, phase1Game_black_pos1]
              split_ifs <;> cases c <;>
                simp [edge2Game, edge3Game, edge4Game, (blackTeam_ne_grayTeam hm _ _ _).symm,
                  hgt_ne (by decide : (3 : Fin 8) ≠ 6)]
            · have hmvk : (⟨pos.val - 1, by omega⟩ : Fin (2 * m - 3)) = ⟨m - 3, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hmvk, phase1Game_black_top hm r _ _ (m - 3) (by omega) (by omega)]
              split_ifs <;> cases c <;>
                simp [edge2Game, edge1Game, (blackTeam_ne_grayTeam hm _ _ _).symm]
          · by_cases hBR : pos.val = m - 1
            · have hpos : pos = ⟨m - 1, by omega⟩ := Fin.ext hBR
              have hmvTR : (⟨pos.val - 1, by omega⟩ : Fin (2 * m - 3)) = ⟨m - 2, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              conv_rhs => rw [hnext_eq, hmv, hmvTR]
              conv_lhs => rw [hpos]
              rw [phase1Game_black_posBR, phase1Game_black_posTR]
              simp only [hb_ne, ↓reduceIte]
              cases c <;> simp [edge1Game, edge2Game,
                hgt_ne (by decide : (1 : Fin 8) ≠ 2), hgt_ne (by decide : (0 : Fin 8) ≠ 3)]
            · by_cases htop : pos.val ≤ m - 3
              · conv_rhs => rw [hnext_eq, hmv]
                rw [show phase1Game m hm r ⟨b, by omega⟩ 3
                      (blackTeam m (pairAt r ⟨b, by omega⟩ pos) c) =
                    phase1Game m hm r ⟨b, by omega⟩ 3
                      (blackTeam m (pairAt r ⟨b, by omega⟩ ⟨pos.val, pos.isLt⟩) c) from rfl,
                  phase1Game_black_top hm r _ _ pos.val (by omega) htop c]
                simp only [hb_ne, ↓reduceIte]
                by_cases h2 : pos.val = 2
                · have hmv1 : (⟨pos.val - 1, by omega⟩ : Fin (2 * m - 3)) = ⟨1, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hmv1, phase1Game_black_pos1]
                  have hne_last : pairAt r ⟨b, by omega⟩ ⟨2 * m - 3 - pos.val, by omega⟩ ≠
                      pairAt r ⟨b + 1, hb⟩ ⟨2 * m - 4, by omega⟩ :=
                    hpos_ne ⟨2 * m - 3 - pos.val, by omega⟩ ⟨2 * m - 4, by omega⟩ (by
                      have h := hstep2_ne (2 * m - 3 - pos.val)
                      rw [show 2 * m - 3 - pos.val + 1 = 2 * m - 4 by omega] at h
                      exact h)
                  split_ifs <;> cases c <;>
                    simp [edge1Game, edge3Game, edge4Game, blackTeam_ne_grayTeam hm,
                      hpair_ne _ _ hne_last]
                · rw [phase1Game_black_top hm r _ _ (pos.val - 1) (by omega) (by omega) c]
                  have hne_opp : pairAt r ⟨b, by omega⟩ ⟨2 * m - 3 - pos.val, by omega⟩ ≠
                      pairAt r ⟨b + 1, hb⟩ ⟨2 * m - 3 - (pos.val - 1), by omega⟩ :=
                    hpos_ne _ _ (by
                      have h := hstep2_ne (2 * m - 3 - pos.val)
                      rw [show 2 * m - 3 - pos.val + 1 = 2 * m - 3 - (pos.val - 1) by omega] at h
                      exact h)
                  split_ifs <;> cases c <;>
                    simp [edge1Game, edge2Game, hpair_ne _ _ hne_opp]
              · let k := 2 * m - 3 - pos.val
                have hk1 : 2 ≤ k := by omega
                have hk2 : k ≤ m - 3 := by omega
                have hpos : pos = ⟨2 * m - 3 - k, by omega⟩ := Fin.ext (by dsimp [k]; omega)
                conv_rhs => rw [hnext_eq, hmv]
                conv_lhs => rw [hpos]
                rw [phase1Game_black_bot hm r _ _ k hk1 hk2 c]
                simp only [hb_ne, ↓reduceIte]
                by_cases hkm : pos.val = m
                · have hmvBR : (⟨pos.val - 1, by omega⟩ : Fin (2 * m - 3)) = ⟨m - 1, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hmvBR, phase1Game_black_posBR]
                  split_ifs <;> cases c <;>
                    simp [edge1Game, edge2Game, blackTeam_ne_grayTeam hm]
                · have hmvb : (⟨pos.val - 1, by omega⟩ : Fin (2 * m - 3)) =
                      ⟨2 * m - 3 - (k + 1), by omega⟩ := Fin.ext (by dsimp [k]; omega)
                  rw [hmvb, phase1Game_black_bot hm r _ _ (k + 1) (by omega) (by omega) c]
                  have hne_opp : pairAt r ⟨b, by omega⟩ ⟨k, by omega⟩ ≠
                      pairAt r ⟨b + 1, hb⟩ ⟨k + 1, by omega⟩ :=
                    hpos_ne _ _ (hstep2_ne k)
                  split_ifs <;> cases c <;>
                    simp [edge1Game, edge2Game, hpair_ne _ _ hne_opp]
  · have hb_ne : b ≠ 2 * m - 4 := by omega
    rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [phase1Game_gray0 hm r, phase1Game_gray0 hm r]
      simp only [hb_ne, ↓reduceIte]
      split_ifs <;> simp [edge1Game, edge2Game, hpair_ne _ _ (hshift_ne ⟨m - 1, by omega⟩)]
    · rw [phase1Game_gray1 hm r, phase1Game_gray1 hm r]
      simp only [hb_ne, ↓reduceIte]
      split_ifs <;> simp [edge1Game, edge2Game, hpair_ne _ _ (hshift_ne ⟨m - 1, by omega⟩)]
    · rw [phase1Game_gray2 hm r, phase1Game_gray2 hm r]
      simp [edge2Game, hpair_ne _ _ (hshift_ne ⟨m - 2, by omega⟩)]
    · rw [phase1Game_gray3 hm r, phase1Game_gray3 hm r]
      simp [edge2Game, hpair_ne _ _ (hshift_ne ⟨m - 2, by omega⟩)]
    · rw [phase1Game_gray4 hm r, phase1Game_gray4 hm r]
      simp [edge2Game, hpair_ne _ _ (hshift_ne ⟨0, by omega⟩)]
    · rw [phase1Game_gray5 hm r, phase1Game_gray5 hm r]
      simp [edge2Game, hpair_ne _ _ (hshift_ne ⟨0, by omega⟩)]
    · rw [phase1Game_gray6 hm r, phase1Game_gray6 hm r]
      simp only [hb_ne, ↓reduceIte]
      split_ifs <;> simp [edge3Game, edge4Game, hpair_ne _ _ (hshift_ne ⟨1, by omega⟩)]
    · rw [phase1Game_gray7 hm r, phase1Game_gray7 hm r]
      simp only [hb_ne, ↓reduceIte]
      split_ifs <;> simp [edge3Game, edge4Game, hpair_ne _ _ (hshift_ne ⟨2 * m - 4, by omega⟩)]

/-- No `HAP4` pattern contains three consecutive equal venues within its 4 slots. -/
theorem hap4_no_three_within (h : HAP4) (k : Fin 2) :
    ¬(hap4Bool h ⟨k.val, by omega⟩ = hap4Bool h ⟨k.val + 1, by omega⟩ ∧
      hap4Bool h ⟨k.val + 1, by omega⟩ = hap4Bool h ⟨k.val + 2, by omega⟩) := by
  fin_cases k <;> cases h <;> decide

/-- Slot-3 opponent projection of `edge2Game` for cross-module boundary verification. -/
theorem edge2Game_slot3_fst {n : ℕ} (t1 t2 t3 t4 : Fin n) (role : Fin 4) :
    (edge2Game t1 t2 t3 t4 role 3).1 =
      match role with
      | 0 => t4 | 1 => t3 | 2 => t2 | 3 => t1 := by
  fin_cases role <;> rfl

/-- Slot-3 opponent projection of `edge4Game` for cross-module boundary verification. -/
theorem edge4Game_slot3_fst {n : ℕ} (t1 t2 t3 t4 x y : Fin n) (role : Fin 6) :
    (edge4Game t1 t2 t3 t4 x y role 3).1 =
      match role with
      | 0 => t3 | 1 => x | 2 => t1 | 3 => y | 4 => t2 | 5 => t4 := by
  fin_cases role <;> rfl

end Papers.arxiv_2108_08444
