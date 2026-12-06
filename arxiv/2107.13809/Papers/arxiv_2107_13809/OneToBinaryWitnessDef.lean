module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Barsukov, Mamadou Moustapha Kanté,
   "Generalisations of Matrix Partitions : Complexity and Obstructions", arXiv:2107.13809,
   https://arxiv.org/abs/2107.13809, DOI: https://doi.org/10.1016/j.tcs.2024.114652. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13809.OneToBinaryPTime

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Explicit 25-Vertex Oriented-Tree Bulín Gadget Data and Leveling Decision Procedure

This module constructs an explicit `25`-internal-vertex oriented-tree tuple-substitution gadget
scheme `witnessBulinScheme : BulinGadgetScheme` satisfying all five conditions of Section 5.3
(`mpartition_arxiv.tex:758-773`) unconditionally under standard Lean axioms — combining a central
level-`0` hub `u_0`, three forward directed arms attaching to ports `{0, 1, 2}` at Golomb-ruler
levels `{2, 4, 7}` (pairwise differences `{2, 3, 5}`, minimum gap `2`), and two incomparable
single-reversed length-`7` negative-level paths `Q_0` (reversal at step `2`) and `Q_1` (reversal at
step `3`) terminating at `u_0` — and instantiates `prop_twotoincomplete` on a concrete nontrivial
three-vertex core ternary `⋆`-structure `witnessTernaryTarget` (`prop_twotoincomplete_nonvacuous`).
-/

public section

namespace Papers.arxiv_2107_13809

open Function PaperLib Cslib.Complexity Turing.MultiTapeTM

/-- Internal directed `.star`-arc relation on `Fin 25` for template value `v : PosetStar`:
* `0`: central hub `u_0` (level `0`);
* `1`: arm `0` (`0 → 1 → port 0`, port level `2`);
* `2..4`: arm `1` (`0 → 2 → 3 → 4 → port 1`, port level `4`);
* `5..10`: arm `2` (`0 → 5 → 6 → 7 → 8 → 9 → 10 → port 2`, port level `7`);
* `11..17` (active iff `0 ⪯_⋆ v`): tail `Q_0` (`11 → 12 → 13 ← 14 → 15 → 16 → 17 → 0`);
* `18..24` (active iff `1 ⪯_⋆ v`): tail `Q_1` (`18 → 19 → 20 → 21 ← 22 → 23 → 24 → 0`). -/
@[expose] def wIntArc (v : PosetStar) (a b : ℕ) : Bool :=
  ((a == 0) && ((b == 1) || (b == 2) || (b == 5))) ||
  (((a == 2) && (b == 3)) || ((a == 3) && (b == 4))) ||
  (((a == 5) && (b == 6)) || ((a == 6) && (b == 7)) || ((a == 7) && (b == 8)) ||
    ((a == 8) && (b == 9)) || ((a == 9) && (b == 10))) ||
  (decide ((.zero : PosetStar) ≤ v) &&
    (((a == 11) && (b == 12)) || ((a == 12) && (b == 13)) || ((a == 14) && (b == 13)) ||
     ((a == 14) && (b == 15)) || ((a == 15) && (b == 16)) || ((a == 16) && (b == 17)) ||
     ((a == 17) && (b == 0)))) ||
  (decide ((.one : PosetStar) ≤ v) &&
    (((a == 18) && (b == 19)) || ((a == 19) && (b == 20)) || ((a == 20) && (b == 21)) ||
     ((a == 22) && (b == 21)) || ((a == 22) && (b == 23)) || ((a == 23) && (b == 24)) ||
     ((a == 24) && (b == 0))))

/-- Port attachment map sending arm tip indices `{1, 4, 10}` of `Fin 25` to ports `{0, 1, 2}`. -/
@[expose] def wPortOf (j : Fin 25) : Option (Fin 3) :=
  if j.1 == 1 then some 0
  else if j.1 == 4 then some 1
  else if j.1 == 10 then some 2
  else none

/-- Underlying combinatorial data of the concrete Bulín-style witness scheme. -/
@[expose] def witnessBulinData : BulinData where
  numInt := 25
  numInt_pos := by decide
  baseEdge := .one
  intEdge v j₁ j₂ := if wIntArc v j₁.1 j₂.1 then .star else .zero
  portOf := wPortOf
  intToPort _ j := if (wPortOf j).isSome then .star else .zero
  portToInt _ _ := .zero
  zero_le_intEdge v j₁ j₂ := by split_ifs <;> decide
  zero_le_intToPort _ j := by split_ifs <;> decide
  zero_le_portToInt _ _ := le_rfl
  intEdge_self v j := by cases v <;> fin_cases j <;> rfl
  baseEdge_incomp_zero := by decide

theorem wIntArc_eq (v : PosetStar) (a b : ℕ) :
    wIntArc v a b =
      (((a == 0) && ((b == 1) || (b == 2) || (b == 5))) ||
      (((a == 2) && (b == 3)) || ((a == 3) && (b == 4))) ||
      (((a == 5) && (b == 6)) || ((a == 6) && (b == 7)) || ((a == 7) && (b == 8)) ||
        ((a == 8) && (b == 9)) || ((a == 9) && (b == 10))) ||
      (decide ((.zero : PosetStar) ≤ v) &&
        (((a == 11) && (b == 12)) || ((a == 12) && (b == 13)) || ((a == 14) && (b == 13)) ||
         ((a == 14) && (b == 15)) || ((a == 15) && (b == 16)) || ((a == 16) && (b == 17)) ||
         ((a == 17) && (b == 0)))) ||
      (decide ((.one : PosetStar) ≤ v) &&
        (((a == 18) && (b == 19)) || ((a == 19) && (b == 20)) || ((a == 20) && (b == 21)) ||
         ((a == 22) && (b == 21)) || ((a == 22) && (b == 23)) || ((a == 23) && (b == 24)) ||
         ((a == 24) && (b == 0))))) := rfl

theorem wPortOf_eq (j : Fin 25) :
    wPortOf j = if j.1 == 1 then some 0 else if j.1 == 4 then some 1
      else if j.1 == 10 then some 2 else none := rfl

@[simp] theorem witnessBulinData_numInt : witnessBulinData.numInt = 25 := rfl
@[simp] theorem witnessBulinData_baseEdge : witnessBulinData.baseEdge = .one := rfl
@[simp] theorem witnessBulinData_portOf : witnessBulinData.portOf = wPortOf := rfl
@[simp] theorem witnessBulinData_intEdge (v : PosetStar) (j₁ j₂ : Fin 25) :
    witnessBulinData.intEdge v j₁ j₂ = if wIntArc v j₁.1 j₂.1 then .star else .zero := rfl
@[simp] theorem witnessBulinData_intToPort (v : PosetStar) (j : Fin 25) :
    witnessBulinData.intToPort v j = if (wPortOf j).isSome then .star else .zero := rfl
@[simp] theorem witnessBulinData_portToInt (v : PosetStar) (j : Fin 25) :
    witnessBulinData.portToInt v j = .zero := rfl

/-- Algebraic level `wLevel : Fin 28 → ℤ` of every vertex of `witnessBulinData.gadgetGraph v`:
ports `0, 1, 2` sit at Golomb-ruler levels `2, 4, 7`, hub `3` sits at `0`, arm vertices sit at
`1..6`, and `Q_0, Q_1` sit at `-5..-1`. -/
@[expose] def wLevel (u : Fin 28) : ℤ :=
  match u.1 with
  | 0 => 2 | 1 => 4 | 2 => 7
  | 3 => 0
  | 4 => 1
  | 5 => 1 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 3 | 11 => 4 | 12 => 5 | 13 => 6
  | 14 => -5 | 15 => -4 | 16 => -3 | 17 => -4 | 18 => -3 | 19 => -2 | 20 => -1
  | 21 => -5 | 22 => -4 | 23 => -3 | 24 => -2 | 25 => -3 | 26 => -2 | _ => -1

theorem wLevel_bounds (u : Fin 28) : -5 ≤ wLevel u ∧ wLevel u ≤ 7 := by
  fin_cases u <;> decide

@[simp] theorem wLevel_port_zero : wLevel 0 = 2 := rfl
@[simp] theorem wLevel_port_one : wLevel 1 = 4 := rfl
@[simp] theorem wLevel_port_two : wLevel 2 = 7 := rfl
@[simp] theorem wLevel_hub : wLevel 3 = 0 := rfl
theorem wLevel_eq (u : Fin 28) : wLevel u =
    match u.1 with
    | 0 => 2 | 1 => 4 | 2 => 7 | 3 => 0 | 4 => 1
    | 5 => 1 | 6 => 2 | 7 => 3 | 8 => 1 | 9 => 2 | 10 => 3 | 11 => 4 | 12 => 5 | 13 => 6
    | 14 => -5 | 15 => -4 | 16 => -3 | 17 => -4 | 18 => -3 | 19 => -2 | 20 => -1
    | 21 => -5 | 22 => -4 | 23 => -3 | 24 => -2 | 25 => -3 | 26 => -2 | _ => -1 := rfl

private theorem wLevel_port_mem :
    ∀ u : Fin 28, u.1 < 3 → wLevel u = 2 ∨ wLevel u = 4 ∨ wLevel u = 7 := by decide

private theorem wLevel_port_inj_aux :
    ∀ u₁ u₂ : Fin 28, u₁.1 < 3 → u₂.1 < 3 → wLevel u₁ = wLevel u₂ → u₁ = u₂ := by decide

theorem wLevel_port_inj {u₁ u₂ : Fin 28} (h1 : u₁.1 < 3) (h2 : u₂.1 < 3)
    (heq : wLevel u₁ = wLevel u₂) : u₁ = u₂ :=
  wLevel_port_inj_aux u₁ u₂ h1 h2 heq

private theorem wLevel_golomb_aux :
    ∀ p₁ q₁ p₂ q₂ : Fin 3, p₁ ≠ q₁ →
      wLevel ⟨q₁.1, by omega⟩ - wLevel ⟨p₁.1, by omega⟩ =
        wLevel ⟨q₂.1, by omega⟩ - wLevel ⟨p₂.1, by omega⟩ → p₁ = p₂ := by decide

theorem wLevel_golomb {a₁ b₁ a₂ b₂ : Fin 28}
    (ha1 : a₁.1 < 3) (hb1 : b₁.1 < 3) (ha2 : a₂.1 < 3) (hb2 : b₂.1 < 3)
    (hne : a₁ ≠ b₁) (hdiff : wLevel b₁ - wLevel a₁ = wLevel b₂ - wLevel a₂) :
    a₁ = a₂ := by
  have heq := wLevel_golomb_aux ⟨a₁.1, ha1⟩ ⟨b₁.1, hb1⟩ ⟨a₂.1, ha2⟩ ⟨b₂.1, hb2⟩
    (fun h ↦ hne (Fin.ext (congrArg (fun p : Fin 3 ↦ p.1) h))) (by exact hdiff)
  exact Fin.ext (congrArg (fun p : Fin 3 ↦ p.1) heq)

private theorem wLevel_port_gap_aux :
    ∀ a₁ a₂ : Fin 28, a₁.1 < 3 → a₂.1 < 3 → a₁ ≠ a₂ →
      wLevel a₂ - wLevel a₁ ≤ -2 ∨ 2 ≤ wLevel a₂ - wLevel a₁ := by decide

theorem wLevel_port_gap {a₁ a₂ : Fin 28} (h1 : a₁.1 < 3) (h2 : a₂.1 < 3) (hne : a₁ ≠ a₂) :
    wLevel a₂ - wLevel a₁ ≤ -2 ∨ 2 ≤ wLevel a₂ - wLevel a₁ :=
  wLevel_port_gap_aux a₁ a₂ h1 h2 hne

private def wGadgetEdge (v : PosetStar) (x y : Fin 28) : PosetStar :=
  if hx : x.1 < 3 then
    if hy : y.1 < 3 then .one
    else .zero
  else
    if hy : y.1 < 3 then
      if wPortOf ⟨x.1 - 3, by omega⟩ = some ⟨y.1, hy⟩ then .star else .zero
    else if wIntArc v (x.1 - 3) (y.1 - 3) then .star else .zero

private theorem witnessGadget_interp_eq (v : PosetStar)
    (x y : Fin (witnessBulinData.gadgetGraph v).numVerts) :
    (witnessBulinData.gadgetGraph v).struct.interp 0 ![x, y] =
      wGadgetEdge v ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ := by
  by_cases hx : x.1 < 3
  · by_cases hy : y.1 < 3
    · rw [witnessBulinData.gadgetGraph_interp_port_port v 0 hx hy]
      simp [witnessBulinData, wGadgetEdge, hx, hy]
    · rw [witnessBulinData.gadgetGraph_interp_port_int v 0 hx hy]
      dsimp only [witnessBulinData, wGadgetEdge]
      rw [dite_eq_left hx, dite_eq_right hy]; exact ite_self _
  · by_cases hy : y.1 < 3
    · rw [witnessBulinData.gadgetGraph_interp_int_port v 0 hx hy]
      dsimp only [witnessBulinData, wGadgetEdge]
      rw [dite_eq_right hx, dite_eq_left hy]
      have hx28 : x.1 < 28 := x.2
      let jx : Fin 25 := ⟨x.1 - 3, by omega⟩
      change (if wPortOf jx = some ⟨y.1, hy⟩ then
          if (wPortOf jx).isSome then PosetStar.star else .zero else .zero) =
        if wPortOf jx = some ⟨y.1, hy⟩ then .star else .zero
      cases hpo : wPortOf jx with
      | none => simp
      | some q => by_cases hq : q = ⟨y.1, hy⟩ <;> simp [hq]
    · rw [witnessBulinData.gadgetGraph_interp_int_int v 0 hx hy]
      dsimp only [witnessBulinData, wGadgetEdge]
      rw [dite_eq_right hx, dite_eq_right hy]

private theorem wLevel_step_aux (v : PosetStar) :
    ∀ x y : Fin 28, ¬ (x.1 < 3 ∧ y.1 < 3) → wGadgetEdge v x y ≠ .zero →
      wLevel y = wLevel x + 1 := by
  cases v <;> decide

theorem wLevel_step (v : PosetStar) (x y : Fin (witnessBulinData.gadgetGraph v).numVerts)
    (hnotBB : ¬ (x.1 < 3 ∧ y.1 < 3))
    (hnz : (witnessBulinData.gadgetGraph v).struct.interp 0 ![x, y] ≠ .zero) :
    wLevel ⟨y.1, y.2⟩ = wLevel ⟨x.1, x.2⟩ + 1 := by
  rw [witnessGadget_interp_eq] at hnz
  exact wLevel_step_aux v ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ hnotBB hnz

private theorem wLevel_int_upper {u : Fin 28} (hu : ¬ u.1 < 3) : wLevel u ≤ 6 := by
  fin_cases u <;> simp_all [wLevel]

/-- Map a positive level `ℓ ∈ {1, ..., 7}`, base flag `isB`, and arm index `arm ∈ {0, 1, 2}` to its
unique vertex in `witnessBulinData.gadgetGraph v`. -/
private def armVertex (arm : Fin 3) (isB : Bool) (lvl : ℤ) : Fin 28 :=
  match arm with
  | 0 => if isB then 0 else 4
  | 1 => if isB then 1 else if lvl == 1 then 5 else if lvl == 2 then 6 else 7
  | 2 => if isB then 2
    else if lvl == 1 then 8 else if lvl == 2 then 9 else if lvl == 3 then 10
    else if lvl == 4 then 11 else if lvl == 5 then 12 else 13

/-- Whether a vertex of base flag `isB` and positive level `lvl > 0` fits arm `arm ∈ {0, 1, 2}`. -/
private def fitsArm (arm : Fin 3) (isB : Bool) (lvl : ℤ) : Bool :=
  match arm with
  | 0 => if isB then lvl == 2 else lvl == 1
  | 1 => if isB then lvl == 4 else decide (1 ≤ lvl ∧ lvl ≤ 3)
  | 2 => if isB then lvl == 7 else decide (1 ≤ lvl ∧ lvl ≤ 6)

private theorem armVertex_edge (v : PosetStar) (arm : Fin 3) (bx by_ : Bool) (lx ly : ℤ)
    (hfx : fitsArm arm bx lx = true) (hfy : fitsArm arm by_ ly = true) (hstep : ly = lx + 1) :
    (witnessBulinData.gadgetGraph v).struct.interp 0
      ![armVertex arm bx lx, armVertex arm by_ ly] = .star := by
  subst hstep
  refine (witnessGadget_interp_eq v _ _).trans ?_
  have hbound : 1 ≤ lx ∧ lx ≤ 6 := by
    fin_cases arm <;> cases bx <;> cases by_ <;>
      (dsimp only [fitsArm] at hfx hfy; simp at hfx hfy; omega)
  have aux : ∀ (l : Fin 6) (a : Fin 3) (b₁ b₂ : Bool),
      fitsArm a b₁ (l.1 + 1) = true → fitsArm a b₂ (l.1 + 2) = true →
      wGadgetEdge v (armVertex a b₁ (l.1 + 1)) (armVertex a b₂ (l.1 + 2)) = .star := by
    cases v <;> decide
  have hl : ((lx - 1).toNat : ℤ) + 1 = lx := by omega
  have hl2 : ((lx - 1).toNat : ℤ) + 2 = lx + 1 := by omega
  have hfin : (lx - 1).toNat < 6 := by omega
  have := aux ⟨(lx - 1).toNat, hfin⟩ arm bx by_ (by rwa [hl]) (by rwa [hl2])
  simpa only [hl, hl2] using this

private theorem armVertex_hub_edge (v : PosetStar) (arm : Fin 3) (by_ : Bool)
    (hfy : fitsArm arm by_ 1 = true) :
    (witnessBulinData.gadgetGraph v).struct.interp 0
      ![(⟨3, by decide⟩ : Fin 28), armVertex arm by_ 1] = .star := by
  refine (witnessGadget_interp_eq v _ _).trans ?_
  have aux : ∀ (a : Fin 3) (b : Bool), fitsArm a b 1 = true →
      wGadgetEdge v 3 (armVertex a b 1) = .star := by cases v <;> decide
  exact aux arm by_ hfy

private theorem armVertex_isPort (arm : Fin 3) (bx : Bool) (lx : ℤ) :
    (armVertex arm bx lx).1 < 3 ↔ bx = true := by
  fin_cases arm <;> cases bx <;> dsimp [armVertex] <;> repeat (first | decide | split_ifs)

/-- Map a negative level `lvl ∈ {-5, ..., -1}` and bit `b : Bool` to `Q_0` (`14..20`). -/
private def q0Vertex (lvl : ℤ) (b : Bool) : Fin 28 :=
  if lvl == -5 then 14
  else if lvl == -4 then (if b then 17 else 15)
  else if lvl == -3 then (if b then 18 else 16)
  else if lvl == -2 then 19
  else 20

private theorem q0Vertex_edge {v : PosetStar} (hv : (.zero : PosetStar) ≤ v)
    {lx ly : ℤ} {bx by_ : Bool} (hlx : -5 ≤ lx) (hly : ly ≤ -1) (hstep : ly = lx + 1)
    (h5 : lx = -5 → by_ = false) (h2 : ly = -2 → bx = true)
    (h43 : lx = -4 → by_ = true → bx = true) :
    (witnessBulinData.gadgetGraph v).struct.interp 0 ![q0Vertex lx bx, q0Vertex ly by_] =
      .star := by
  subst hstep
  refine (witnessGadget_interp_eq v _ _).trans ?_
  have aux : ∀ (k : Fin 4) (b₁ b₂ : Bool),
      ((k.1 : ℤ) - 5 = -5 → b₂ = false) → ((k.1 : ℤ) - 4 = -2 → b₁ = true) →
      ((k.1 : ℤ) - 5 = -4 → b₂ = true → b₁ = true) →
      wGadgetEdge v (q0Vertex ((k.1 : ℤ) - 5) b₁) (q0Vertex ((k.1 : ℤ) - 4) b₂) = .star := by
    cases v <;> first | exact absurd hv (by decide) | decide
  let k : Fin 4 := ⟨(lx + 5).toNat, by omega⟩
  have hk1 : (k.1 : ℤ) - 5 = lx := by dsimp [k]; omega
  have hk2 : (k.1 : ℤ) - 4 = lx + 1 := by dsimp [k]; omega
  simpa only [hk1, hk2] using aux k bx by_ (by rwa [hk1]) (by rwa [hk2]) (by rwa [hk1])

/-- Map a negative level `lvl ∈ {-5, ..., -1}` and bit `b : Bool` to `Q_1` (`21..27`). -/
private def q1Vertex (lvl : ℤ) (b : Bool) : Fin 28 :=
  if lvl == -5 then 21
  else if lvl == -4 then 22
  else if lvl == -3 then (if b then 25 else 23)
  else if lvl == -2 then (if b then 26 else 24)
  else 27

private theorem q1Vertex_edge {v : PosetStar} (hv : (.one : PosetStar) ≤ v)
    {lx ly : ℤ} {bx by_ : Bool} (hlx : -5 ≤ lx) (hly : ly ≤ -1) (hstep : ly = lx + 1)
    (h4 : lx = -4 → by_ = false) (h1 : ly = -1 → bx = true)
    (h32 : lx = -3 → by_ = true → bx = true) :
    (witnessBulinData.gadgetGraph v).struct.interp 0 ![q1Vertex lx bx, q1Vertex ly by_] =
      .star := by
  subst hstep
  refine (witnessGadget_interp_eq v _ _).trans ?_
  have aux : ∀ (k : Fin 4) (b₁ b₂ : Bool),
      ((k.1 : ℤ) - 5 = -4 → b₂ = false) → ((k.1 : ℤ) - 4 = -1 → b₁ = true) →
      ((k.1 : ℤ) - 5 = -3 → b₂ = true → b₁ = true) →
      wGadgetEdge v (q1Vertex ((k.1 : ℤ) - 5) b₁) (q1Vertex ((k.1 : ℤ) - 4) b₂) = .star := by
    cases v <;> first | exact absurd hv (by decide) | decide
  let k : Fin 4 := ⟨(lx + 5).toNat, by omega⟩
  have hk1 : (k.1 : ℤ) - 5 = lx := by dsimp [k]; omega
  have hk2 : (k.1 : ℤ) - 4 = lx + 1 := by dsimp [k]; omega
  simpa only [hk1, hk2] using aux k bx by_ (by rwa [hk1]) (by rwa [hk2]) (by rwa [hk1])

/-- Exact characterization of `A ∈ MPStarGraph (witnessBulinData.gadgetGraph v)` via deterministic
componentwise level assignment (used both for the polynomial-time decider of Condition 1 and for
the port-rigidity proof of Condition 5). -/
def IsValidLeveling (v : PosetStar)
    (A : FinRelStruct FinSignature.dirGraphSig PosetStar) (L : Fin A.numVerts → ℤ) : Prop :=
  let isB (x : Fin A.numVerts) : Bool := A.struct.interp 0 ![x, x] == .one
  let arc (x y : Fin A.numVerts) : Prop :=
    ¬ (isB x = true ∧ isB y = true) ∧ A.struct.interp 0 ![x, y] ≠ .zero
  let nzConn (x y : Fin A.numVerts) : Prop :=
    Relation.ReflTransGen (fun a b ↦ L a ≠ 0 ∧ L b ≠ 0 ∧ (arc a b ∨ arc b a)) x y
  (∀ x, isB x = true ∨ A.struct.interp 0 ![x, x] = .zero) ∧
  (∀ x y, isB x = true → isB y = true → A.struct.interp 0 ![x, y] = .one) ∧
  (∀ x, -5 ≤ L x ∧ L x ≤ 7) ∧
  (∀ x, isB x = true → L x = 2 ∨ L x = 4 ∨ L x = 7) ∧
  (∀ x, isB x = false → L x ≤ 6) ∧
  (∀ x y, arc x y → L y = L x + 1) ∧
  -- Positive subcomponents of `A \ L⁻¹(0)` each fit one of the 3 arms:
  (∀ r, 0 < L r → ∃ arm : Fin 3, ∀ x, nzConn r x → fitsArm arm (isB x) (L x) = true) ∧
  -- Negative subcomponents of `A \ L⁻¹(0)` each avoid the forbidden 3-edge forward path of `Q_0`
  -- (when `0 ≤ v`) or `Q_1` (when `1 ≤ v`):
  (∀ r, L r < 0 →
    ((.zero : PosetStar) ≤ v ∧
      ¬ ∃ a b c d, nzConn r a ∧ L a = -5 ∧ arc a b ∧ arc b c ∧ arc c d) ∨
    ((.one : PosetStar) ≤ v ∧
      ¬ ∃ a b c d, nzConn r a ∧ L a = -4 ∧ arc a b ∧ arc b c ∧ arc c d))

private theorem leveling_of_hom_witnessGadget (v : PosetStar)
    (A : FinRelStruct FinSignature.dirGraphSig PosetStar)
    (hhom : Nonempty (A.struct.Hom (witnessBulinData.gadgetGraph v).struct)) :
    ∃ L : Fin A.numVerts → ℤ, IsValidLeveling v A L := by
  let isB (x : Fin A.numVerts) : Bool := A.struct.interp 0 ![x, x] == .one
  let arc (x y : Fin A.numVerts) : Prop :=
    ¬ (isB x = true ∧ isB y = true) ∧ A.struct.interp 0 ![x, y] ≠ .zero
  · rcases hhom with ⟨h⟩
    have hself : ∀ u : Fin (witnessBulinData.gadgetGraph v).numVerts,
        (witnessBulinData.gadgetGraph v).struct.interp 0 ![u, u] =
          if u.1 < 3 then .one else .zero := fun u ↦ by
      rw [witnessGadget_interp_eq]
      exact (show ∀ w : Fin 28, wGadgetEdge v w w = if w.1 < 3 then .one else .zero by
        cases v <;> decide) ⟨u.1, u.2⟩
    have hself_pos : ∀ u : Fin (witnessBulinData.gadgetGraph v).numVerts,
        u.1 < 3 → (witnessBulinData.gadgetGraph v).struct.interp 0 ![u, u] = .one :=
      fun u hlt ↦ (hself u).trans (ite_eq_left hlt)
    have hself_neg : ∀ u : Fin (witnessBulinData.gadgetGraph v).numVerts,
        ¬ u.1 < 3 → (witnessBulinData.gadgetGraph v).struct.interp 0 ![u, u] = .zero :=
      fun u hge ↦ (hself u).trans (ite_eq_right hge)
    have hport : ∀ x, (h x).1 < 3 ↔ isB x = true := by
      intro x
      have hrel := h.map_rel 0 ![x, x]
      have hco : h ∘ ![x, x] = ![h x, h x] := by ext s; fin_cases s <;> rfl
      rw [hco] at hrel
      dsimp [isB]; rw [beq_iff_eq]
      refine ⟨fun hlt ↦ ?_, fun hx1 ↦ ?_⟩
      · rw [hself_pos (h x) hlt] at hrel
        cases hx : A.struct.interp 0 ![x, x] <;> simp [hx] at hrel; rfl
      · by_contra hge
        rw [hx1, hself_neg (h x) hge] at hrel
        exact absurd hrel (by decide)
    refine ⟨fun x ↦ wLevel (h x), ?_, ?_, fun x ↦ wLevel_bounds (h x),
      fun x hx ↦ wLevel_port_mem (h x) ((hport x).mpr hx),
      fun x hx ↦ wLevel_int_upper fun hl ↦ Bool.false_ne_true (hx.symm.trans ((hport x).mp hl)),
      fun x y ⟨hnb, hnz⟩ ↦ ?_, ?_, ?_⟩
    · intro x
      by_cases hb : isB x = true
      · exact Or.inl hb
      · right
        have hge : ¬ (h x).1 < 3 := fun hl ↦ hb ((hport x).mp hl)
        have hrel := h.map_rel 0 ![x, x]
        have hco : h ∘ ![x, x] = ![h x, h x] := by ext s; fin_cases s <;> rfl
        rw [hco, hself_neg (h x) hge] at hrel
        cases hx : A.struct.interp 0 ![x, x] <;> simp [hx] at hrel; rfl
    · intro x y hx hy
      have hrel := h.map_rel 0 ![x, y]
      have hco : h ∘ ![x, y] = ![h x, h y] := by ext s; fin_cases s <;> rfl
      have p1 : (⟨(h x).1, (h x).2⟩ : Fin 28).1 < 3 := (hport x).mpr hx
      have p2 : (⟨(h y).1, (h y).2⟩ : Fin 28).1 < 3 := (hport y).mpr hy
      have hpp : wGadgetEdge v ⟨(h x).1, (h x).2⟩ ⟨(h y).1, (h y).2⟩ = .one := by
        dsimp only [wGadgetEdge]; rw [dite_eq_left p1, dite_eq_left p2]
      rw [hco, witnessGadget_interp_eq v (h x) (h y), hpp] at hrel
      cases hxy : A.struct.interp 0 ![x, y] <;> simp [hxy] at hrel; rfl
    · have hle := h.map_rel 0 ![x, y]
      have hco : h ∘ ![x, y] = ![h x, h y] := by ext s; fin_cases s <;> rfl
      rw [hco] at hle
      refine wLevel_step v (h x) (h y) (fun ⟨h1, h2⟩ ↦ hnb ⟨(hport x).mp h1, (hport y).mp h2⟩)
        fun hz ↦ hnz ?_
      rw [hz] at hle
      cases hxy : A.struct.interp 0 ![x, y] <;> simp [hxy] at hle; rfl
    · -- Positive subcomponents stay in a single arm of `{0, 1, 2}`.
      let armOf (u : Fin 28) : Fin 3 :=
        if u.1 == 0 || u.1 == 4 then 0
        else if u.1 == 1 || (5 ≤ u.1 && u.1 ≤ 7) then 1
        else 2
      have harm_fits : ∀ u : Fin 28, 0 < wLevel u →
          fitsArm (armOf u) (decide (u.1 < 3)) (wLevel u) = true := by decide
      have harm_step_aux : ∀ u₁ u₂ : Fin 28, 0 < wLevel u₁ → 0 < wLevel u₂ →
          ¬ (u₁.1 < 3 ∧ u₂.1 < 3) → wGadgetEdge v u₁ u₂ ≠ .zero → armOf u₁ = armOf u₂ := by
        cases v <;> decide
      have harm_step : ∀ u₁ u₂ : Fin 28, 0 < wLevel u₁ → 0 < wLevel u₂ →
          ¬ (u₁.1 < 3 ∧ u₂.1 < 3) →
          (witnessBulinData.gadgetGraph v).struct.interp 0 ![u₁, u₂] ≠ .zero →
          armOf u₁ = armOf u₂ := fun u₁ u₂ h1 h2 hnb hnz ↦
        harm_step_aux u₁ u₂ h1 h2 hnb ((witnessGadget_interp_eq v u₁ u₂) ▸ hnz)
      intro r hr
      refine ⟨armOf (h r), fun x hrx ↦ ?_⟩
      have hsame : 0 < wLevel (h x) ∧ armOf (h x) = armOf (h r) := by
        induction hrx with
        | refl => exact ⟨hr, rfl⟩
        | @tail a b _ hab ih =>
          obtain ⟨hna, hnb, hedge⟩ := hab
          have hedge_g : ∀ u₁ u₂, arc u₁ u₂ → ¬ ((h u₁).1 < 3 ∧ (h u₂).1 < 3) ∧
              (witnessBulinData.gadgetGraph v).struct.interp 0 ![h u₁, h u₂] ≠ .zero := by
            intro u₁ u₂ ⟨hnbb, hnz⟩
            refine ⟨fun ⟨p1, p2⟩ ↦ hnbb ⟨(hport u₁).mp p1, (hport u₂).mp p2⟩, fun hz ↦ hnz ?_⟩
            have hle := h.map_rel 0 ![u₁, u₂]
            have hco : h ∘ ![u₁, u₂] = ![h u₁, h u₂] := by ext s; fin_cases s <;> rfl
            rw [hco, hz] at hle
            cases hv' : A.struct.interp 0 ![u₁, u₂] <;> simp [hv'] at hle; rfl
          rcases hedge with h1 | h2
          · obtain ⟨hnbb, hnz⟩ := hedge_g a b h1
            have hst : wLevel (h b) = wLevel (h a) + 1 := wLevel_step v (h a) (h b) hnbb hnz
            have hpos_b : 0 < wLevel (h b) := by omega
            exact ⟨hpos_b, (harm_step (h a) (h b) ih.1 hpos_b hnbb hnz).symm.trans ih.2⟩
          · obtain ⟨hnbb, hnz⟩ := hedge_g b a h2
            have hst : wLevel (h a) = wLevel (h b) + 1 := wLevel_step v (h b) (h a) hnbb hnz
            have hna : 0 < wLevel (h a) := ih.1
            have hnb' : wLevel (h b) ≠ 0 := hnb
            have hpos_b : 0 < wLevel (h b) := by omega
            exact ⟨hpos_b, (harm_step (h b) (h a) hpos_b ih.1 hnbb hnz).trans ih.2⟩
      have hbx : isB x = decide ((h x).1 < 3) :=
        Bool.eq_iff_iff.mpr ⟨fun hb ↦ decide_eq_true ((hport x).mpr hb),
          fun hd ↦ (hport x).mp (of_decide_eq_true hd)⟩
      change fitsArm (armOf (h r)) (isB x) (wLevel (h x)) = true
      rw [← hsame.2, hbx]
      exact harm_fits (h x) hsame.1
    · -- Negative subcomponents stay in either `Q_0` (`14..20`) or `Q_1` (`21..27`).
      have hedge_g : ∀ u₁ u₂, arc u₁ u₂ → ¬ ((h u₁).1 < 3 ∧ (h u₂).1 < 3) ∧
          (witnessBulinData.gadgetGraph v).struct.interp 0 ![h u₁, h u₂] ≠ .zero := by
        intro u₁ u₂ ⟨hnbb, hnz⟩
        refine ⟨fun ⟨p1, p2⟩ ↦ hnbb ⟨(hport u₁).mp p1, (hport u₂).mp p2⟩, fun hz ↦ hnz ?_⟩
        have hle := h.map_rel 0 ![u₁, u₂]
        have hco : h ∘ ![u₁, u₂] = ![h u₁, h u₂] := by ext s; fin_cases s <;> rfl
        rw [hco, hz] at hle
        cases hv' : A.struct.interp 0 ![u₁, u₂] <;> simp [hv'] at hle; rfl
      let inQ0 (u : Fin 28) : Bool := decide (14 ≤ u.1 ∧ u.1 ≤ 20)
      have hq_step_aux : ∀ u₁ u₂ : Fin 28, wLevel u₁ < 0 → wLevel u₂ < 0 →
          wGadgetEdge v u₁ u₂ ≠ .zero → inQ0 u₁ = inQ0 u₂ ∧
            (if inQ0 u₁ then (.zero : PosetStar) ≤ v else (.one : PosetStar) ≤ v) := by
        cases v <;> decide
      have hq_step : ∀ u₁ u₂ : Fin 28, wLevel u₁ < 0 → wLevel u₂ < 0 →
          (witnessBulinData.gadgetGraph v).struct.interp 0 ![u₁, u₂] ≠ .zero →
          inQ0 u₁ = inQ0 u₂ ∧
            (if inQ0 u₁ then (.zero : PosetStar) ≤ v else (.one : PosetStar) ≤ v) :=
        fun u₁ u₂ h1 h2 hnz ↦ hq_step_aux u₁ u₂ h1 h2 ((witnessGadget_interp_eq v u₁ u₂) ▸ hnz)
      have hq0_14 : ∀ u : Fin 28, inQ0 u = true → wLevel u = -5 → u = 14 := by decide
      have hq0_15 : ∀ u : Fin 28, wGadgetEdge v 14 u ≠ .zero → u = 15 := by cases v <;> decide
      have hq0_16 : ∀ u : Fin 28, wGadgetEdge v 15 u ≠ .zero → u = 16 := by cases v <;> decide
      have hq0_end : ∀ u : Fin 28, wGadgetEdge v 16 u ≠ .zero → False := by cases v <;> decide
      have hno_q0_path : ∀ u₁ u₂ u₃ u₄ : Fin 28, inQ0 u₁ = true → wLevel u₁ = -5 →
          (witnessBulinData.gadgetGraph v).struct.interp 0 ![u₁, u₂] ≠ .zero →
          (witnessBulinData.gadgetGraph v).struct.interp 0 ![u₂, u₃] ≠ .zero →
          (witnessBulinData.gadgetGraph v).struct.interp 0 ![u₃, u₄] ≠ .zero → False := by
        intro u₁ u₂ u₃ u₄ hq hl h12 h23 h34
        obtain rfl := hq0_14 u₁ hq hl
        obtain rfl := hq0_15 u₂ fun hz ↦ h12 ((witnessGadget_interp_eq v _ u₂).trans hz)
        obtain rfl := hq0_16 u₃ fun hz ↦ h23 ((witnessGadget_interp_eq v _ u₃).trans hz)
        exact hq0_end u₄ fun hz ↦ h34 ((witnessGadget_interp_eq v _ u₄).trans hz)
      have hq1_22 : ∀ u : Fin 28, inQ0 u = false → wLevel u = -4 → u = 22 := by decide
      have hq1_23 : ∀ u : Fin 28, wGadgetEdge v 22 u ≠ .zero → u = 23 := by cases v <;> decide
      have hq1_24 : ∀ u : Fin 28, wGadgetEdge v 23 u ≠ .zero → u = 24 := by cases v <;> decide
      have hq1_end : ∀ u : Fin 28, wGadgetEdge v 24 u ≠ .zero → False := by cases v <;> decide
      have hno_q1_path : ∀ u₁ u₂ u₃ u₄ : Fin 28, inQ0 u₁ = false → wLevel u₁ = -4 →
          (witnessBulinData.gadgetGraph v).struct.interp 0 ![u₁, u₂] ≠ .zero →
          (witnessBulinData.gadgetGraph v).struct.interp 0 ![u₂, u₃] ≠ .zero →
          (witnessBulinData.gadgetGraph v).struct.interp 0 ![u₃, u₄] ≠ .zero → False := by
        intro u₁ u₂ u₃ u₄ hq hl h12 h23 h34
        obtain rfl := hq1_22 u₁ hq hl
        obtain rfl := hq1_23 u₂ fun hz ↦ h12 ((witnessGadget_interp_eq v _ u₂).trans hz)
        obtain rfl := hq1_24 u₃ fun hz ↦ h23 ((witnessGadget_interp_eq v _ u₃).trans hz)
        exact hq1_end u₄ fun hz ↦ h34 ((witnessGadget_interp_eq v _ u₄).trans hz)
      intro r hr
      have hneg_same : ∀ x, Relation.ReflTransGen
          (fun a b ↦ wLevel (h a) ≠ 0 ∧ wLevel (h b) ≠ 0 ∧ (arc a b ∨ arc b a)) r x →
          wLevel (h x) < 0 ∧ inQ0 (h x) = inQ0 (h r) := by
        intro x hrx
        induction hrx with
        | refl => exact ⟨hr, rfl⟩
        | @tail a b _ hab ih =>
          obtain ⟨_, hnb, hedge⟩ := hab
          rcases hedge with h1 | h2
          · obtain ⟨hnbb, hnz⟩ := hedge_g a b h1
            have hst : wLevel (h b) = wLevel (h a) + 1 := wLevel_step v (h a) (h b) hnbb hnz
            have hblt : wLevel (h b) < 0 := by omega
            exact ⟨hblt, (hq_step (h a) (h b) ih.1 hblt hnz).1.symm.trans ih.2⟩
          · obtain ⟨hnbb, hnz⟩ := hedge_g b a h2
            have hst : wLevel (h a) = wLevel (h b) + 1 := wLevel_step v (h b) (h a) hnbb hnz
            have hblt : wLevel (h b) < 0 := by omega
            exact ⟨hblt, (hq_step (h b) (h a) hblt ih.1 hnz).1.trans ih.2⟩
      by_cases h0v : (.zero : PosetStar) ≤ v
      · by_cases h1v : (.one : PosetStar) ≤ v
        · cases hqr : inQ0 (h r)
          · right; refine ⟨h1v, ?_⟩
            rintro ⟨a, b, c, d, hra, hla, hab, hbc, hcd⟩
            exact hno_q1_path (h a) (h b) (h c) (h d) ((hneg_same a hra).2.trans hqr) hla
              (hedge_g a b hab).2 (hedge_g b c hbc).2 (hedge_g c d hcd).2
          · left; refine ⟨h0v, ?_⟩
            rintro ⟨a, b, c, d, hra, hla, hab, hbc, hcd⟩
            exact hno_q0_path (h a) (h b) (h c) (h d) ((hneg_same a hra).2.trans hqr) hla
              (hedge_g a b hab).2 (hedge_g b c hbc).2 (hedge_g c d hcd).2
        · left; refine ⟨h0v, ?_⟩
          rintro ⟨a, b, c, d, _, (hla : wLevel (h a) = -5), hab, hbc, hcd⟩
          have hnz12 := (hedge_g a b hab).2
          have hst : wLevel (h b) = wLevel (h a) + 1 :=
            wLevel_step v (h a) (h b) (hedge_g a b hab).1 hnz12
          have hqa : inQ0 (h a) = true := by
            have hq := (hq_step (h a) (h b) (by omega) (by omega) hnz12).2
            cases hqa' : inQ0 (h a)
            · rw [hqa', ite_eq_right Bool.false_ne_true] at hq; exact absurd hq h1v
            · rfl
          exact hno_q0_path (h a) (h b) (h c) (h d) hqa hla
            hnz12 (hedge_g b c hbc).2 (hedge_g c d hcd).2
      · have h1v : (.one : PosetStar) ≤ v := by
          cases v <;> first | exact absurd (by decide) h0v | decide
        right; refine ⟨h1v, ?_⟩
        rintro ⟨a, b, c, d, _, (hla : wLevel (h a) = -4), hab, hbc, hcd⟩
        have hnz12 := (hedge_g a b hab).2
        have hst : wLevel (h b) = wLevel (h a) + 1 :=
          wLevel_step v (h a) (h b) (hedge_g a b hab).1 hnz12
        have hqa : inQ0 (h a) = false := by
          have hq := (hq_step (h a) (h b) (by omega) (by omega) hnz12).2
          cases hqa' : inQ0 (h a)
          · rfl
          · rw [hqa', ite_eq_left rfl] at hq; exact absurd hq h0v
        exact hno_q1_path (h a) (h b) (h c) (h d) hqa hla
          hnz12 (hedge_g b c hbc).2 (hedge_g c d hcd).2

private theorem hom_witnessGadget_of_leveling (v : PosetStar)
    (A : FinRelStruct FinSignature.dirGraphSig PosetStar)
    (hex : ∃ L : Fin A.numVerts → ℤ, IsValidLeveling v A L) :
    Nonempty (A.struct.Hom (witnessBulinData.gadgetGraph v).struct) := by
  let isB (x : Fin A.numVerts) : Bool := A.struct.interp 0 ![x, x] == .one
  let arc (x y : Fin A.numVerts) : Prop :=
    ¬ (isB x = true ∧ isB y = true) ∧ A.struct.interp 0 ![x, y] ≠ .zero
  · classical
    rcases hex with ⟨L, hloops, hBB, hLbnd, hLB, hLI, hLstep, hpos, hneg⟩
    let nzStep (a b : Fin A.numVerts) : Prop := L a ≠ 0 ∧ L b ≠ 0 ∧ (arc a b ∨ arc b a)
    have hnz_symm : ∀ {u₀ w₀}, Relation.ReflTransGen nzStep u₀ w₀ →
        Relation.ReflTransGen nzStep w₀ u₀ := by
      intro u₀ w₀ h; induction h with
      | refl => exact .refl
      | @tail u w _ huw ih =>
        exact Relation.ReflTransGen.trans (.single ⟨huw.2.1, huw.1, huw.2.2.symm⟩) ih
    let nzSetoid : Setoid { x : Fin A.numVerts // L x ≠ 0 } :=
      { r := fun a b ↦ Relation.ReflTransGen nzStep a.1 b.1
        iseqv := { refl := fun _ ↦ .refl, symm := hnz_symm, trans := fun h1 h2 ↦ h1.trans h2 } }
    let repOf (x : Fin A.numVerts) (hx : L x ≠ 0) : Fin A.numVerts :=
      (Quotient.mk nzSetoid ⟨x, hx⟩).out.1
    have hrep_conn : ∀ x (hx : L x ≠ 0), Relation.ReflTransGen nzStep (repOf x hx) x := by
      intro x hx
      have hq : Quotient.mk nzSetoid (Quotient.mk nzSetoid ⟨x, hx⟩).out =
          Quotient.mk nzSetoid ⟨x, hx⟩ := Quotient.out_eq _
      exact Quotient.exact hq
    have hrep_eq : ∀ x y (hx : L x ≠ 0) (hy : L y ≠ 0), nzStep x y → repOf x hx = repOf y hy := by
      intro x y hx hy hxy
      have hq : Quotient.mk nzSetoid ⟨x, hx⟩ = Quotient.mk nzSetoid ⟨y, hy⟩ :=
        Quotient.sound (.single hxy)
      exact congrArg (fun c ↦ c.out.1) hq
    have hrep_sign : ∀ x (hx : L x ≠ 0), (0 < L x ↔ 0 < L (repOf x hx)) ∧
        (L x < 0 ↔ L (repOf x hx) < 0) := by
      intro x hx
      have hrt := hrep_conn x hx
      generalize repOf x hx = r at hrt
      induction hrt with
      | refl => exact ⟨.rfl, .rfl⟩
      | @tail a b _ hab ih =>
        have hdiff : L b = L a + 1 ∨ L a = L b + 1 :=
          hab.2.2.imp (hLstep a b) (hLstep b a)
        have hna := hab.1; have hnb := hab.2.1
        exact ⟨by omega, by omega⟩
    -- Bit assignments for `Q_0` and `Q_1`:
    let bitQ0 (x : Fin A.numVerts) : Bool :=
      if L x == -3 then decide (∃ z, arc x z ∧ L z = -2)
      else if L x == -4 then decide (∃ y z, arc x y ∧ arc y z ∧ L z = -2)
      else false
    let bitQ1 (x : Fin A.numVerts) : Bool :=
      if L x == -2 then decide (∃ z, arc x z ∧ L z = -1)
      else if L x == -3 then decide (∃ y z, arc x y ∧ arc y z ∧ L z = -1)
      else false
    let useQ0 (r : Fin A.numVerts) (hr : L r < 0) : Bool :=
      decide ((.zero : PosetStar) ≤ v ∧
        ¬ ∃ a b c d, Relation.ReflTransGen nzStep r a ∧ L a = -5 ∧ arc a b ∧ arc b c ∧ arc c d)
    let f (x : Fin A.numVerts) : Fin 28 :=
      if hx0 : L x = 0 then 3
      else if hxp : 0 < L x then
        let r := repOf x hx0
        have hrp : 0 < L r := (hrep_sign x hx0).1.mp hxp
        armVertex (hpos r hrp).choose (isB x) (L x)
      else
        have hxn : L x < 0 := by omega
        let r := repOf x hx0
        have hrn : L r < 0 := (hrep_sign x hx0).2.mp hxn
        if useQ0 r hrn then q0Vertex (L x) (bitQ0 x)
        else q1Vertex (L x) (bitQ1 x)
    refine ⟨⟨f, fun r_rel u ↦ ?_⟩⟩
    obtain rfl : r_rel = 0 := Fin.eq_zero r_rel
    have hu : u = ![u 0, u 1] := by ext s; fin_cases s <;> rfl
    rw [hu]
    let x := u 0; let y := u 1
    change A.struct.interp 0 ![x, y] ≤ (witnessBulinData.gadgetGraph v).struct.interp 0 ![f x, f y]
    by_cases hbb : isB x = true ∧ isB y = true
    · rw [hBB x y hbb.1 hbb.2]
      have hpx : (f x).1 < 3 := by
        have hlx := hLB x hbb.1
        have hx0 : L x ≠ 0 := by omega
        have hxp : 0 < L x := by omega
        dsimp [f]; simp only [hx0, hxp, ↓reduceDIte]
        exact (armVertex_isPort _ _ _).mpr hbb.1
      have hpy : (f y).1 < 3 := by
        have hly := hLB y hbb.2
        have hy0 : L y ≠ 0 := by omega
        have hyp : 0 < L y := by omega
        dsimp [f]; simp only [hy0, hyp, ↓reduceDIte]
        exact (armVertex_isPort _ _ _).mpr hbb.2
      refine le_of_eq ((witnessGadget_interp_eq v _ _).trans ?_).symm
      dsimp only [wGadgetEdge]; simp only [hpx, hpy, ↓reduceDIte]
    · by_cases hzero : A.struct.interp 0 ![x, y] = .zero
      · rw [hzero]
        refine le_of_le_of_eq ?_ (witnessGadget_interp_eq v _ _).symm
        have hzero_le : ∀ a b : Fin 28, ¬ (a.1 < 3 ∧ b.1 < 3) →
          (.zero : PosetStar) ≤ wGadgetEdge v a b := by
          intro a b hnab; dsimp only [wGadgetEdge]
          split_ifs with g1 g2 g3 g4
          · exact absurd ⟨g1, g2⟩ hnab
          · exact le_rfl
          · exact le_top
          · exact le_rfl
          · exact le_top
          · exact le_rfl
        refine hzero_le _ _ fun ⟨h1, h2⟩ ↦ hbb ⟨?_, ?_⟩
        · by_contra hf'; have hbf := Bool.eq_false_iff.mpr hf'
          dsimp [f] at h1; split_ifs at h1
          · omega
          · rw [armVertex_isPort, hbf] at h1; cases h1
          · dsimp [q0Vertex] at h1; split_ifs at h1 <;> omega
          · dsimp [q1Vertex] at h1; split_ifs at h1 <;> omega
        · by_contra hf'; have hbf := Bool.eq_false_iff.mpr hf'
          dsimp [f] at h2; split_ifs at h2
          · omega
          · rw [armVertex_isPort, hbf] at h2; cases h2
          · dsimp [q0Vertex] at h2; split_ifs at h2 <;> omega
          · dsimp [q1Vertex] at h2; split_ifs at h2 <;> omega
      · -- `arc x y` holds: show `E^{T^v}(f x, f y) = .star` (`le_top`)!
        have harc : arc x y := ⟨hbb, hzero⟩
        have hstep := hLstep x y harc
        suffices (witnessBulinData.gadgetGraph v).struct.interp 0 ![f x, f y] = .star by
          rw [this]; exact le_top
        by_cases hx0 : L x = 0
        · have hly : L y = 1 := by omega
          have hy0 : L y ≠ 0 := by omega
          have hyp : 0 < L y := by omega
          have hfy_arm : fitsArm (hpos (repOf y hy0) ((hrep_sign y hy0).1.mp hyp)).choose
              (isB y) 1 = true :=
            hly ▸ (hpos (repOf y hy0) ((hrep_sign y hy0).1.mp hyp)).choose_spec y (hrep_conn y hy0)
          have hfx_eq : f x = (⟨3, by decide⟩ : Fin 28) := by
            dsimp only [f]; rw [dite_eq_left hx0]; rfl
          have hfy_eq : f y = armVertex (hpos (repOf y hy0) ((hrep_sign y hy0).1.mp hyp)).choose
              (isB y) 1 := by
            dsimp only [f]; rw [dite_eq_right hy0, dite_eq_left hyp]; exact congrArg _ hly
          rw [hfx_eq, hfy_eq]
          exact armVertex_hub_edge v _ _ hfy_arm
        · by_cases hy0 : L y = 0
          · have hlx : L x = -1 := by omega
            have hxp : ¬ 0 < L x := by omega
            have hxn : L x < 0 := by omega
            have hfy_eq : f y = (⟨3, by decide⟩ : Fin 28) := by
              dsimp only [f]; rw [dite_eq_left hy0]; rfl
            refine (witnessGadget_interp_eq v _ _).trans ?_
            rw [hfy_eq]
            by_cases hq : useQ0 (repOf x hx0) ((hrep_sign x hx0).2.mp hxn) = true
            · have h0v : (.zero : PosetStar) ≤ v := (of_decide_eq_true hq).1
              have hfx_eq : f x = 20 := by
                dsimp only [f]
                rw [dite_eq_right hx0, dite_eq_right hxp, ite_eq_left hq, hlx]; rfl
              rw [hfx_eq]
              cases v <;> first | exact absurd h0v (by decide) | decide
            · have h1v : (.one : PosetStar) ≤ v := by
                rcases hneg (repOf x hx0) ((hrep_sign x hx0).2.mp hxn) with h1 | h2
                · exact absurd (decide_eq_true h1) hq
                · exact h2.1
              have hfx_eq : f x = 27 := by
                dsimp only [f]
                rw [dite_eq_right hx0, dite_eq_right hxp, ite_eq_right hq, hlx]; rfl
              rw [hfx_eq]
              cases v <;> first | exact absurd h1v (by decide) | decide
          · have hre : repOf x hx0 = repOf y hy0 :=
              hrep_eq x y hx0 hy0 ⟨hx0, hy0, Or.inl harc⟩
            by_cases hxp : 0 < L x
            · have hyp : 0 < L y := by omega
              let r := repOf x hx0
              have hrp : 0 < L r := (hrep_sign x hx0).1.mp hxp
              have hfx_a := (hpos r hrp).choose_spec x (hrep_conn x hx0)
              have hconn_y : Relation.ReflTransGen nzStep r y := by
                dsimp only [r]; rw [hre]; exact hrep_conn y hy0
              have hfy_a : fitsArm (hpos r hrp).choose (isB y) (L y) = true :=
                (hpos r hrp).choose_spec y hconn_y
              have heq_arm : (hpos (repOf y hy0) ((hrep_sign y hy0).1.mp hyp)).choose =
                  (hpos r hrp).choose := by
                have aux : ∀ (w₁ w₂ : Fin A.numVerts), w₁ = w₂ → ∀ (hw1 : 0 < L w₁)
                    (hw2 : 0 < L w₂), (hpos w₁ hw1).choose = (hpos w₂ hw2).choose := by
                  rintro w _ rfl _ _; rfl
                exact aux _ _ hre.symm ((hrep_sign y hy0).1.mp hyp) hrp
              dsimp [f]; simp only [hx0, hxp, hy0, hyp, ↓reduceDIte, heq_arm]
              exact armVertex_edge v _ _ _ _ _ hfx_a hfy_a hstep
            · have hxn : L x < 0 := by omega
              have hyn : L y < 0 := by omega
              have hyp : ¬ 0 < L y := by omega
              let r := repOf x hx0
              have hrn : L r < 0 := (hrep_sign x hx0).2.mp hxn
              have huq_eq : useQ0 (repOf y hy0) ((hrep_sign y hy0).2.mp hyn) = useQ0 r hrn := by
                dsimp [r] at hre ⊢; simp [hre]
              dsimp [f]; simp only [hx0, hxp, hy0, hyp, ↓reduceDIte, huq_eq]
              by_cases hq : useQ0 r hrn = true
              · simp only [r, hq, ↓reduceIte]
                obtain ⟨h0v, hno5⟩ := of_decide_eq_true hq
                refine q0Vertex_edge h0v (hLbnd x).1 (by omega) hstep
                  (fun h5 ↦ by
                    have hy4 : L y = -4 := by omega
                    dsimp [bitQ0]
                    rw [hy4, ite_eq_right (by decide), ite_eq_left (by decide),
                      decide_eq_false_iff_not]
                    rintro ⟨c, d, hyc, hcd, _⟩
                    exact hno5 ⟨x, y, c, d, hrep_conn x hx0, h5, harc, hyc, hcd⟩)
                  (fun h2 ↦ by
                    have hx3 : L x = -3 := by omega
                    simp only [bitQ0, hx3, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq]
                    exact ⟨y, harc, h2⟩)
                  (fun h4 hby ↦ by
                    have hy3 : L y = -3 := by omega
                    have hne3 : ((-4 : ℤ) == -3) = false := by decide
                    simp only [bitQ0, hy3, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hby
                    obtain ⟨z, hyz, hz2⟩ := hby
                    simp only [bitQ0, h4, hne3, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
                      decide_eq_true_eq]
                    exact ⟨y, z, harc, hyz, hz2⟩)
              · simp only [r, hq, Bool.false_eq_true, ↓reduceIte]
                have h1_spec : (.one : PosetStar) ≤ v ∧
                    ¬ ∃ a b c d, Relation.ReflTransGen nzStep r a ∧ L a = -4 ∧
                      arc a b ∧ arc b c ∧ arc c d := by
                  rcases hneg r hrn with h1 | h2
                  · exact absurd (decide_eq_true h1) hq
                  · exact h2
                refine q1Vertex_edge h1_spec.1 (hLbnd x).1 (by omega) hstep
                  (fun h4 ↦ by
                    have hy3 : L y = -3 := by omega
                    dsimp [bitQ1]
                    rw [hy3, ite_eq_right (by decide), ite_eq_left (by decide),
                      decide_eq_false_iff_not]
                    rintro ⟨c, d, hyc, hcd, _⟩
                    exact h1_spec.2 ⟨x, y, c, d, hrep_conn x hx0, h4, harc, hyc, hcd⟩)
                  (fun h1 ↦ by
                    have hx2 : L x = -2 := by omega
                    simp only [bitQ1, hx2, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq]
                    exact ⟨y, harc, h1⟩)
                  (fun h3 hby ↦ by
                    have hy2 : L y = -2 := by omega
                    simp only [bitQ1, hy2, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hby
                    obtain ⟨z, hyz, hz1⟩ := hby
                    have hne2 : ((-3 : ℤ) == -2) = false := by decide
                    simp only [bitQ1, h3, hne2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
                      decide_eq_true_eq]
                    exact ⟨y, z, harc, hyz, hz1⟩)

theorem hom_witnessGadget_iff_leveling (v : PosetStar)
    (A : FinRelStruct FinSignature.dirGraphSig PosetStar) :
    Nonempty (A.struct.Hom (witnessBulinData.gadgetGraph v).struct) ↔
      ∃ L : Fin A.numVerts → ℤ, IsValidLeveling v A L :=
  ⟨leveling_of_hom_witnessGadget v A, hom_witnessGadget_of_leveling v A⟩

/-! ### Deterministic Polynomial-Time Decider for `MP_⋆(witnessBulinData.gadgetGraph v)` -/

/-- One BFS level-propagation step storing shifted levels `s ∈ {1, ..., 13}` representing integer
level `ℓ = (s : ℤ) - 6 ∈ {-5, ..., 7}`, with `0` for unvisited vertices. -/
@[expose] def lvlStep (n : ℕ) (arcB : ℕ → ℕ → Bool) (lvls : List ℕ) : List ℕ :=
  (List.range n).map fun v ↦
    let cur := lvls.getD v 0
    if 0 < cur then cur
    else
      let fromIn := (List.range n).filter fun u ↦ (0 < lvls.getD u 0) && arcB u v
      match fromIn with
      | u :: _ => lvls.getD u 0 + 1
      | [] =>
        let fromOut := (List.range n).filter fun u ↦ (1 < lvls.getD u 0) && arcB v u
        match fromOut with
        | u :: _ => lvls.getD u 0 - 1
        | [] => 0

theorem lvlStep_eq (n : ℕ) (arcB : ℕ → ℕ → Bool) (lvls : List ℕ) :
    lvlStep n arcB lvls = (List.range n).map fun v ↦
      let cur := lvls.getD v 0
      if 0 < cur then cur
      else match (List.range n).filter fun u ↦ (0 < lvls.getD u 0) && arcB u v with
        | u :: _ => lvls.getD u 0 + 1
        | [] => match (List.range n).filter fun u ↦ (1 < lvls.getD u 0) && arcB v u with
          | u :: _ => lvls.getD u 0 - 1 | [] => 0 := rfl

/-- `n`-step BFS level propagation from seed vertex `r` initialized at shifted level `s0`. -/
@[expose] def lvlProp (n : ℕ) (arcB : ℕ → ℕ → Bool) (r s0 : ℕ) : List ℕ :=
  (List.range n).foldl (fun cur _ ↦ lvlStep n arcB cur)
    ((List.range n).map fun v ↦ if v == r then s0 else 0)

theorem length_lvlStep (n : ℕ) (arcB : ℕ → ℕ → Bool) (lvls : List ℕ) :
    (lvlStep n arcB lvls).length = n := by simp [lvlStep]

private theorem lvlStep_preserves_valid {n : ℕ} {arcB : ℕ → ℕ → Bool} {L : Fin n → ℕ}
    (hLpos : ∀ x, 1 ≤ L x)
    (hLarc : ∀ u v : Fin n, arcB u.1 v.1 = true → L v = L u + 1)
    {lvls : List ℕ}
    (hval : ∀ v : Fin n, 0 < lvls.getD v.1 0 → lvls.getD v.1 0 = L v) :
    (∀ v : Fin n, 0 < lvls.getD v.1 0 → (lvlStep n arcB lvls).getD v.1 0 = lvls.getD v.1 0) ∧
    (∀ v : Fin n, 0 < (lvlStep n arcB lvls).getD v.1 0 →
      (lvlStep n arcB lvls).getD v.1 0 = L v) ∧
    (∀ u v : Fin n, 0 < lvls.getD u.1 0 → (arcB u.1 v.1 = true ∨ arcB v.1 u.1 = true) →
      0 < (lvlStep n arcB lvls).getD v.1 0) := by
  have hget : ∀ v : Fin n, (lvlStep n arcB lvls).getD v.1 0 =
      (let cur := lvls.getD v.1 0
       if 0 < cur then cur
       else
         match (List.range n).filter (fun u ↦ (0 < lvls.getD u 0) && arcB u v.1) with
         | u :: _ => lvls.getD u 0 + 1
         | [] =>
           match (List.range n).filter (fun u ↦ (1 < lvls.getD u 0) && arcB v.1 u) with
           | u :: _ => lvls.getD u 0 - 1
           | [] => 0) := fun v ↦ by
    simp [lvlStep, List.getD_eq_getElem?_getD, v.2]
  refine ⟨fun v hv ↦ by rw [hget v, ite_eq_left hv], fun v hv ↦ ?_, fun u v hu huv ↦ ?_⟩
  · rw [hget v] at hv ⊢
    by_cases hc : 0 < lvls.getD v.1 0
    · rw [ite_eq_left hc]; exact hval v hc
    · rw [ite_eq_right hc] at hv ⊢
      cases hfi : (List.range n).filter (fun u ↦ (0 < lvls.getD u 0) && arcB u v.1) with
      | cons u us =>
        have hm := List.mem_filter.mp (hfi ▸ List.mem_cons_self)
        have hun : u < n := List.mem_range.mp hm.1
        obtain ⟨hup, hau⟩ := Bool.and_eq_true_iff.mp hm.2
        have hup' : 0 < lvls.getD u 0 := of_decide_eq_true hup
        dsimp only
        rw [hval ⟨u, hun⟩ hup', ← hLarc ⟨u, hun⟩ v hau]
      | nil =>
        rw [hfi] at hv
        cases hfo : (List.range n).filter (fun u ↦ (1 < lvls.getD u 0) && arcB v.1 u) with
        | nil => rw [hfo] at hv; exact absurd hv (Nat.lt_irrefl 0)
        | cons u us =>
          have hm := List.mem_filter.mp (hfo ▸ List.mem_cons_self)
          have hun : u < n := List.mem_range.mp hm.1
          obtain ⟨hup, hau⟩ := Bool.and_eq_true_iff.mp hm.2
          have hup' : 1 < lvls.getD u 0 := of_decide_eq_true hup
          dsimp only
          rw [hval ⟨u, hun⟩ (Nat.zero_lt_of_lt hup'), hLarc v ⟨u, hun⟩ hau, Nat.add_sub_cancel]
  · rw [hget v]
    by_cases hc : 0 < lvls.getD v.1 0
    · rw [ite_eq_left hc]; exact hc
    · rw [ite_eq_right hc]
      rcases huv with h1 | h2
      · have hin : u.1 ∈ (List.range n).filter (fun w ↦ (0 < lvls.getD w 0) && arcB w v.1) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr u.2,
            Bool.and_eq_true_iff.mpr ⟨decide_eq_true hu, h1⟩⟩
        cases hfi : (List.range n).filter (fun w ↦ (0 < lvls.getD w 0) && arcB w v.1) with
        | nil => rw [hfi] at hin; cases hin
        | cons w ws => dsimp only; omega
      · cases hfi : (List.range n).filter (fun w ↦ (0 < lvls.getD w 0) && arcB w v.1) with
        | cons w ws => dsimp only; omega
        | nil =>
          have hu1 : 1 < lvls.getD u.1 0 := by
            rw [hval u hu, hLarc v u h2]; have := hLpos v; omega
          have hin : u.1 ∈ (List.range n).filter (fun w ↦ (1 < lvls.getD w 0) && arcB v.1 w) :=
            List.mem_filter.mpr ⟨List.mem_range.mpr u.2,
              Bool.and_eq_true_iff.mpr ⟨decide_eq_true hu1, h2⟩⟩
          cases hfo : (List.range n).filter (fun w ↦ (1 < lvls.getD w 0) && arcB v.1 w) with
          | nil => rw [hfo] at hin; cases hin
          | cons w ws =>
            have hm := List.mem_filter.mp (hfo ▸ List.mem_cons_self)
            have hw1 : 1 < lvls.getD w 0 := of_decide_eq_true (Bool.and_eq_true_iff.mp hm.2).1
            dsimp only; omega

private theorem lvlProp_recovers {n : ℕ} {arcB : ℕ → ℕ → Bool} {L : Fin n → ℕ}
    (hLpos : ∀ x, 1 ≤ L x)
    (hLarc : ∀ u v : Fin n, arcB u.1 v.1 = true → L v = L u + 1) (r : Fin n) :
    ∀ x : Fin n,
      x.1 ∈ (let sym (a b : ℕ) : Bool := arcB a b || arcB b a
             (List.range n).foldl (fun cur _ ↦
               (List.range n).filter fun v ↦ cur.any (· == v) || cur.any (fun u ↦ sym u v))
               ((List.range n).filter (· == r.1))) →
      (lvlProp n arcB r.1 (L r)).getD x.1 0 = L x := by
  let sym (a b : ℕ) : Bool := arcB a b || arcB b a
  let iterL (k : ℕ) : List ℕ :=
    (List.range k).foldl (fun cur _ ↦ lvlStep n arcB cur)
      ((List.range n).map fun v ↦ if v == r.1 then L r else 0)
  let iterR (k : ℕ) : List ℕ :=
    (List.range k).foldl (fun cur _ ↦
      (List.range n).filter fun v ↦ cur.any (· == v) || cur.any (fun u ↦ sym u v))
      ((List.range n).filter (· == r.1))
  have hinv : ∀ k : ℕ, (iterL k).length = n ∧
      (∀ v : Fin n, 0 < (iterL k).getD v.1 0 → (iterL k).getD v.1 0 = L v) ∧
      (∀ v : Fin n, v.1 ∈ iterR k → 0 < (iterL k).getD v.1 0) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [iterL], fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · simp only [iterL, List.range_zero, List.foldl_nil, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range v.2, Option.map_some, Option.getD_some] at hv ⊢
        by_cases hvr : v.1 = r.1
        · have : v = r := Fin.ext hvr; subst this; simp
        · simp [beq_false_of_ne hvr] at hv
      · simp only [iterR, List.range_zero, List.foldl_nil, List.mem_filter, List.mem_range,
          beq_iff_eq] at hv
        have : v = r := Fin.ext hv.2; subst this
        have hpos1 := hLpos v
        simp only [iterL, List.range_zero, List.foldl_nil, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range v.2, Option.map_some, Option.getD_some,
          beq_self_eq_true, ↓reduceIte]
        omega
    | succ k ih =>
      obtain ⟨_, hval, hcov⟩ := ih
      obtain ⟨hkeep, hval', hstep⟩ := lvlStep_preserves_valid hLpos hLarc hval
      have hLk : iterL (k + 1) = lvlStep n arcB (iterL k) := by
        simp [iterL, List.range_succ]
      have hRk : iterR (k + 1) = (List.range n).filter (fun v ↦
          (iterR k).any (· == v) || (iterR k).any (fun u ↦ sym u v)) := by
        simp [iterR, List.range_succ]
      rw [hLk, hRk]
      refine ⟨length_lvlStep _ _ _, hval', fun v hv ↦ ?_⟩
      simp only [List.mem_filter, List.mem_range, Bool.or_eq_true, List.any_eq_true,
        beq_iff_eq] at hv
      rcases hv.2 with ⟨u, hu, rfl⟩ | ⟨u, hu, hsuv⟩
      · have hpos := hcov v hu; rw [hkeep v hpos]; exact hpos
      · have hun : u < n := by
          cases k with
          | zero =>
            simp only [iterR, List.range_zero, List.foldl_nil, List.mem_filter,
              List.mem_range] at hu
            exact hu.1
          | succ m =>
            simp only [iterR, List.range_succ, List.foldl_append, List.foldl_cons,
              List.foldl_nil, List.mem_filter, List.mem_range] at hu
            exact hu.1
        have hsu : arcB u v.1 = true ∨ arcB v.1 u = true := by simpa [sym] using hsuv
        exact hstep ⟨u, hun⟩ v (hcov ⟨u, hun⟩ hu) hsu
  intro x hx
  obtain ⟨_, hval, hcov⟩ := hinv n
  exact hval x (hcov x hx)

/-- Natural-number shifted-level (`s = ℓ + 6`) counterpart of `fitsArm` for arm `arm : Fin 3`. -/
@[expose] def fitsArmNat (arm : Fin 3) (isB : Bool) (s : ℕ) : Bool :=
  match arm with
  | 0 => if isB then s == 8 else s == 7
  | 1 => if isB then s == 10 else decide (7 ≤ s ∧ s ≤ 9)
  | 2 => if isB then s == 13 else decide (7 ≤ s ∧ s ≤ 12)

private theorem fitsArmNat_eq (arm : Fin 3) (isB : Bool) (s : ℕ) :
    fitsArmNat arm isB s = fitsArm arm isB ((s : ℤ) - 6) := by
  fin_cases arm <;> cases isB <;>
    (dsimp only [fitsArmNat, fitsArm]; apply Bool.eq_iff_iff.mpr; simp; omega)

/-- Raw Boolean decider for `MP_⋆(witnessBulinData.gadgetGraph v)`. -/
@[expose] def decideWitnessRaw (v : PosetStar) (raw : ℕ × List (List PosetStar)) : Bool :=
  let n := raw.1
  let ev (a b : ℕ) : PosetStar := rawLookup .zero 0 2 raw [a, b]
  let isB (a : ℕ) : Bool := ev a a == .one
  let arcB (a b : ℕ) : Bool := !(isB a && isB b) && (ev a b != .zero)
  let rch (st : ℕ → ℕ → Bool) (src : ℕ) : List ℕ :=
    (List.range n).foldl (fun cur _ ↦
      (List.range n).filter fun w ↦ cur.any (· == w) || cur.any (fun u ↦ st u w))
      ((List.range n).filter (· == src))
  let loopsOk := (List.range n).all fun a ↦ isB a || (ev a a == .zero)
  let bbOk := (List.range n).all fun a ↦
    if isB a then (List.range n).all fun b ↦ if isB b then ev a b == .one else true
    else true
  let compOk (r : ℕ) : Bool :=
    let comp := rch (fun a b ↦ arcB a b || arcB b a) r
    (List.range 13).any fun d ↦
      let s0 := d + 1 -- shifted level in `1..13` (`ℓ = s - 6 ∈ -5..7`)
      let lv := lvlProp n arcB r s0
      let sOf (x : ℕ) : ℕ := lv.getD x 0
      let bndOk := comp.all fun x ↦
        decide (1 ≤ sOf x ∧ sOf x ≤ 13) &&
          (if isB x then (sOf x == 8) || (sOf x == 10) || (sOf x == 13)
           else decide (sOf x ≤ 12))
      let stepOk := comp.all fun x ↦ comp.all fun y ↦
        if arcB x y then sOf y == sOf x + 1 else true
      let nzSt (a b : ℕ) : Bool := (sOf a != 6) && (sOf b != 6) && (arcB a b || arcB b a)
      let posOk := comp.all fun x ↦
        if 6 < sOf x then
          let sub := rch nzSt x
          ([0, 1, 2] : List (Fin 3)).any fun arm ↦ sub.all fun y ↦ fitsArmNat arm (isB y) (sOf y)
        else true
      let hasPath3 (sub : List ℕ) (startS : ℕ) : Bool :=
        sub.any fun a ↦ (sOf a == startS) &&
          (List.range n).any fun b ↦ arcB a b &&
            (List.range n).any fun c ↦ arcB b c &&
              (List.range n).any fun d' ↦ arcB c d'
      let negOk := comp.all fun x ↦
        if sOf x < 6 then
          let sub := rch nzSt x
          (decide ((.zero : PosetStar) ≤ v) && !hasPath3 sub 1) ||
          (decide ((.one : PosetStar) ≤ v) && !hasPath3 sub 2)
        else true
      bndOk && stepOk && posOk && negOk
  loopsOk && bbOk && (List.range n).all compOk

theorem decideWitnessRaw_iff (v : PosetStar)
    (A : FinRelStruct FinSignature.dirGraphSig PosetStar) :
    decideWitnessRaw v (toRaw A) = true ↔
      A ∈ MPStarGraph (witnessBulinData.gadgetGraph v) := by
  rw [mem_mpStar_iff, hom_witnessGadget_iff_leveling]
  let raw := toRaw A
  let n := A.numVerts
  let ev (a b : ℕ) : PosetStar := rawLookup .zero 0 2 raw [a, b]
  have hev : ∀ x y : Fin n, ev x.1 y.1 = A.struct.interp 0 ![x, y] := fun x y ↦
    rawLookup_toRaw .zero A 0 ![x, y]
  let isB (a : ℕ) : Bool := ev a a == .one
  let arcB (a b : ℕ) : Bool := !(isB a && isB b) && (ev a b != .zero)
  let rch (st : ℕ → ℕ → Bool) (src : ℕ) : List ℕ :=
    (List.range n).foldl (fun cur _ ↦
      (List.range n).filter fun w ↦ cur.any (· == w) || cur.any (fun u ↦ st u w))
      ((List.range n).filter (· == src))
  -- Reachability equivalence for `rch`.
  have hrch_iff : ∀ (st : ℕ → ℕ → Bool) (src w : ℕ),
      w ∈ rch st src ↔ src < n ∧ w < n ∧
        Relation.ReflTransGen (fun a b ↦ a < n ∧ b < n ∧ st a b = true) src w := by
    intro st src w
    have hiter : ∀ k, (List.range k).foldl (fun cur _ ↦
        (List.range n).filter fun z ↦ cur.any (· == z) || cur.any (fun u ↦ st u z))
        ((List.range n).filter (· == src)) = reachIter n st src k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp [List.range_succ, reachIter_succ, reachStep_eq, ih]
    change w ∈ (List.range n).foldl _ _ ↔ _
    rw [hiter n]
    exact mem_reachClass_iff
  have hrch_sym_eq : ∀ {st : ℕ → ℕ → Bool}, (∀ a b, st a b = st b a) →
      ∀ {u w : ℕ}, w ∈ rch st u → rch st u = rch st w := by
    intro st hsym u w hw
    have hiter : ∀ z, rch st z = reachClass n st z := fun z ↦ by
      have h : ∀ k, (List.range k).foldl (fun cur _ ↦
          (List.range n).filter fun q ↦ cur.any (· == q) || cur.any (fun p ↦ st p q))
          ((List.range n).filter (· == z)) = reachIter n st z k := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => simp [List.range_succ, reachIter_succ, reachStep_eq, ih]
      exact h n
    rw [hiter u] at hw ⊢; rw [hiter w]
    exact reachClass_eq_of_symm hsym hw
  let symArc (a b : ℕ) : Bool := arcB a b || arcB b a
  have hsymArc : ∀ a b, symArc a b = symArc b a := fun a b ↦ Bool.or_comm _ _
  constructor
  · -- Soundness: if `decideWitnessRaw` accepts, stitch componentwise shifted levels into `L`!
    intro hok
    dsimp only [decideWitnessRaw] at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨hloops, hbb⟩, hcomps⟩ := hok
    have hcomp_ex : ∀ r : ℕ, r < n → ∃ d < 13,
        let lv := lvlProp n arcB r (d + 1)
        let sOf (x : ℕ) : ℕ := lv.getD x 0
        let comp := rch symArc r
        let nzSt (a b : ℕ) : Bool := (sOf a != 6) && (sOf b != 6) && symArc a b
        (∀ x ∈ comp, (1 ≤ sOf x ∧ sOf x ≤ 13) ∧
          (if isB x then sOf x = 8 ∨ sOf x = 10 ∨ sOf x = 13 else sOf x ≤ 12)) ∧
        (∀ x ∈ comp, ∀ y ∈ comp, arcB x y = true → sOf y = sOf x + 1) ∧
        (∀ x ∈ comp, 6 < sOf x → ∃ arm : Fin 3, ∀ y ∈ rch nzSt x,
          fitsArmNat arm (isB y) (sOf y) = true) ∧
        (∀ x ∈ comp, sOf x < 6 →
          ((.zero : PosetStar) ≤ v ∧ ¬ ∃ a ∈ rch nzSt x, sOf a = 1 ∧
            ∃ b < n, arcB a b = true ∧ ∃ c < n, arcB b c = true ∧ ∃ d' < n, arcB c d' = true) ∨
          ((.one : PosetStar) ≤ v ∧ ¬ ∃ a ∈ rch nzSt x, sOf a = 2 ∧
            ∃ b < n, arcB a b = true ∧ ∃ c < n, arcB b c = true ∧ ∃ d' < n, arcB c d' = true)) := by
      intro r hr
      have hc := (List.all_eq_true.mp hcomps) r (List.mem_range.mpr hr)
      simp only [List.any_eq_true, List.mem_range] at hc
      obtain ⟨d, hd, hdk⟩ := hc
      refine ⟨d, hd, ?_⟩
      rcases Bool.and_eq_true_iff.mp hdk with ⟨h123, hneg⟩
      rcases Bool.and_eq_true_iff.mp h123 with ⟨h12, hpos⟩
      rcases Bool.and_eq_true_iff.mp h12 with ⟨hbnd, hstep⟩
      refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun x hx hgt ↦ ?_, fun x hx hlt ↦ ?_⟩
      · have hbx := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp hbnd) x hx)
        refine ⟨of_decide_eq_true hbx.1, ?_⟩
        have hb2 := hbx.2
        change (if isB x = true then _ else _) = true at hb2
        cases h : isB x
        · simp only [h, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hb2 ⊢; exact hb2
        · simp only [h, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hb2 ⊢; tauto
      · have hs := (List.all_eq_true.mp ((List.all_eq_true.mp hstep) x hx)) y hy
        rw [ite_eq_left (Bool.and_eq_true_iff.mp hxy), beq_iff_eq] at hs; exact hs
      · have hp := (List.all_eq_true.mp hpos) x hx
        change (if 6 < (lvlProp n arcB r (d + 1)).getD x 0 then _ else true) = true at hp
        rw [ite_eq_left hgt, List.any_eq_true] at hp
        obtain ⟨arm, _, harm⟩ := hp; exact ⟨arm, List.all_eq_true.mp harm⟩
      · have hn' := (List.all_eq_true.mp hneg) x hx
        change (if (lvlProp n arcB r (d + 1)).getD x 0 < 6 then _ else true) = true at hn'
        rw [ite_eq_left hlt] at hn'
        rcases Bool.or_eq_true_iff.mp hn' with h0 | h1
        · obtain ⟨h0v, hn0⟩ := Bool.and_eq_true_iff.mp h0
          rw [Bool.not_eq_true'] at hn0
          left; refine ⟨of_decide_eq_true h0v,
            fun ⟨a, ha, hsa, b, hb, hab, c, hc, hbc, d', hd', hcd⟩ ↦ Bool.false_ne_true (hn0 ▸ ?_)⟩
          exact List.any_eq_true.mpr ⟨a, ha, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hsa,
            List.any_eq_true.mpr ⟨b, List.mem_range.mpr hb, Bool.and_eq_true_iff.mpr ⟨hab,
              List.any_eq_true.mpr ⟨c, List.mem_range.mpr hc, Bool.and_eq_true_iff.mpr ⟨hbc,
                List.any_eq_true.mpr ⟨d', List.mem_range.mpr hd', hcd⟩⟩⟩⟩⟩⟩⟩
        · obtain ⟨h1v, hn1⟩ := Bool.and_eq_true_iff.mp h1
          rw [Bool.not_eq_true'] at hn1
          right; refine ⟨of_decide_eq_true h1v,
            fun ⟨a, ha, hsa, b, hb, hab, c, hc, hbc, d', hd', hcd⟩ ↦ Bool.false_ne_true (hn1 ▸ ?_)⟩
          exact List.any_eq_true.mpr ⟨a, ha, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hsa,
            List.any_eq_true.mpr ⟨b, List.mem_range.mpr hb, Bool.and_eq_true_iff.mpr ⟨hab,
              List.any_eq_true.mpr ⟨c, List.mem_range.mpr hc, Bool.and_eq_true_iff.mpr ⟨hbc,
                List.any_eq_true.mpr ⟨d', List.mem_range.mpr hd', hcd⟩⟩⟩⟩⟩⟩⟩
    -- Choose canonical component representative `rep x := (rch symArc x).headD x`.
    let rep (x : Fin n) : ℕ := (rch symArc x.1).headD x.1
    have hrep_lt : ∀ x : Fin n, rep x < n ∧ x.1 ∈ rch symArc (rep x) := by
      intro x
      have hx_in : x.1 ∈ rch symArc x.1 := (hrch_iff symArc x.1 x.1).mpr ⟨x.2, x.2, .refl⟩
      have hr_in : rep x ∈ rch symArc x.1 := by
        dsimp [rep]; cases h : rch symArc x.1 with
        | nil => rw [h] at hx_in; cases hx_in
        | cons a as => simp
      have hrn : rep x < n := ((hrch_iff symArc x.1 (rep x)).mp hr_in).2.1
      rw [← hrch_sym_eq hsymArc hr_in]
      exact ⟨hrn, hx_in⟩
    have hrep_adj : ∀ x y : Fin n, symArc x.1 y.1 = true → rep x = rep y := by
      intro x y hxy
      have hy_in : y.1 ∈ rch symArc x.1 :=
        (hrch_iff symArc x.1 y.1).mpr ⟨x.2, y.2, .single ⟨x.2, y.2, hxy⟩⟩
      have heq := hrch_sym_eq hsymArc hy_in
      have hx_in : x.1 ∈ rch symArc x.1 := (hrch_iff symArc x.1 x.1).mpr ⟨x.2, x.2, .refl⟩
      dsimp [rep]; rw [← heq]
      cases h : rch symArc x.1 with
      | nil => rw [h] at hx_in; cases hx_in
      | cons a as => rfl
    let sVal (x : Fin n) : ℕ :=
      let d := (hcomp_ex (rep x) (hrep_lt x).1).choose
      (lvlProp n arcB (rep x) (d + 1)).getD x.1 0
    have hsVal_eq : ∀ (x y : Fin n), y.1 ∈ rch symArc (rep x) →
        sVal y = (lvlProp n arcB (rep x)
          ((hcomp_ex (rep x) (hrep_lt x).1).choose + 1)).getD y.1 0 := by
      intro x y hy
      have hr_eq : rep y = rep x := by
        have heq := hrch_sym_eq hsymArc hy
        have hrx := (hrep_lt x).2
        have hx_in : x.1 ∈ rch symArc x.1 := (hrch_iff symArc x.1 x.1).mpr ⟨x.2, x.2, .refl⟩
        have hr_in : rep x ∈ rch symArc x.1 := by
          dsimp [rep]; cases h : rch symArc x.1 with
          | nil => rw [h] at hx_in; cases hx_in
          | cons a as => simp
        have heq2 := hrch_sym_eq hsymArc hr_in
        dsimp [rep]; rw [← heq, ← heq2]
        cases h : rch symArc x.1 with
        | nil => rw [h] at hx_in; cases hx_in
        | cons a as => rfl
      dsimp [sVal]; simp [hr_eq]
    let L (x : Fin n) : ℤ := (sVal x : ℤ) - 6
    have harc_iff : ∀ x y : Fin n, arcB x.1 y.1 = true ↔
        ¬ ((A.struct.interp 0 ![x, x] == .one) = true ∧
           (A.struct.interp 0 ![y, y] == .one) = true) ∧
        A.struct.interp 0 ![x, y] ≠ .zero := by
      intro x y
      simp only [arcB, isB, hev x x, hev y y, hev x y, Bool.and_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, bne_iff_ne]
      cases (A.struct.interp 0 ![x, x] == .one) <;>
        cases (A.struct.interp 0 ![y, y] == .one) <;> simp
    have hnz_mem : ∀ x y : Fin n,
        Relation.ReflTransGen (fun a b : Fin n ↦ L a ≠ 0 ∧ L b ≠ 0 ∧
          ((arcB a.1 b.1 = true) ∨ (arcB b.1 a.1 = true))) x y →
        y.1 ∈ rch symArc (rep x) ∧
        y.1 ∈ rch (fun a b ↦
          let sOf z := (lvlProp n arcB (rep x)
            ((hcomp_ex (rep x) (hrep_lt x).1).choose + 1)).getD z 0
          (sOf a != 6) && (sOf b != 6) && symArc a b) x.1 := by
      intro x y hrt
      induction hrt with
      | refl =>
        exact ⟨(hrep_lt x).2, (hrch_iff _ x.1 x.1).mpr ⟨x.2, x.2, .refl⟩⟩
      | @tail a b _ hab ih =>
        have hsy : symArc a.1 b.1 = true := by simp [symArc, hab.2.2]
        have hb_comp : b.1 ∈ rch symArc (rep x) := by
          obtain ⟨hrn, han, hra⟩ := (hrch_iff symArc (rep x) a.1).mp ih.1
          exact (hrch_iff symArc (rep x) b.1).mpr ⟨hrn, b.2, hra.tail ⟨han, b.2, hsy⟩⟩
        have hsa : sVal a ≠ 6 := by have := hab.1; dsimp [L] at this; omega
        have hsb : sVal b ≠ 6 := by have := hab.2.1; dsimp [L] at this; omega
        rw [hsVal_eq x a ih.1] at hsa
        rw [hsVal_eq x b hb_comp] at hsb
        obtain ⟨_, _, hxa⟩ := (hrch_iff _ x.1 a.1).mp ih.2
        refine ⟨hb_comp, (hrch_iff _ x.1 b.1).mpr ⟨x.2, b.2, hxa.tail ⟨a.2, b.2, ?_⟩⟩⟩
        simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨⟨hsa, hsb⟩, hsy⟩
    refine ⟨L, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      have hl : isB x.1 = true ∨ ev x.1 x.1 = .zero := by
        have h0 := Bool.or_eq_true_iff.mp
          ((List.all_eq_true.mp hloops) x.1 (List.mem_range.mpr x.2))
        exact h0.imp id beq_iff_eq.mp
      simpa only [isB, hev x x] using hl
    · intro x y hx hy
      have hb1 := (List.all_eq_true.mp hbb) x.1 (List.mem_range.mpr x.2)
      have hx' : isB x.1 = true := by simpa only [isB, hev x x] using hx
      have hy' : isB y.1 = true := by simpa only [isB, hev y y] using hy
      change (if isB x.1 = true then _ else true) = true at hb1
      rw [ite_eq_left hx'] at hb1
      have hb2 := (List.all_eq_true.mp hb1) y.1 (List.mem_range.mpr y.2)
      change (if isB y.1 = true then ev x.1 y.1 == .one else true) = true at hb2
      rw [ite_eq_left hy', beq_iff_eq, hev x y] at hb2; exact hb2
    · intro x
      have hb := ((hcomp_ex (rep x) (hrep_lt x).1).choose_spec.2.1 x.1 (hrep_lt x).2).1
      change 1 ≤ sVal x ∧ sVal x ≤ 13 at hb
      dsimp only [L]; omega
    · intro x hx
      have hx' : isB x.1 = true := by simpa only [isB, hev x x] using hx
      have hb := ((hcomp_ex (rep x) (hrep_lt x).1).choose_spec.2.1 x.1 (hrep_lt x).2).2
      rw [ite_eq_left hx'] at hb
      change sVal x = 8 ∨ sVal x = 10 ∨ sVal x = 13 at hb
      dsimp only [L]; omega
    · intro x hx
      have hx' : isB x.1 = false := by simpa only [isB, hev x x] using hx
      have hb := ((hcomp_ex (rep x) (hrep_lt x).1).choose_spec.2.1 x.1 (hrep_lt x).2).2
      simp only [hx', Bool.false_eq_true, ↓reduceIte] at hb
      change sVal x ≤ 12 at hb
      dsimp only [L]; omega
    · intro x y hxy
      have hab : arcB x.1 y.1 = true := (harc_iff x y).mpr hxy
      have hy_in : y.1 ∈ rch symArc (rep x) := by
        obtain ⟨hrn, hxn, hrx⟩ := (hrch_iff symArc (rep x) x.1).mp (hrep_lt x).2
        exact (hrch_iff symArc (rep x) y.1).mpr
          ⟨hrn, y.2, hrx.tail ⟨hxn, y.2, by simp [symArc, hab]⟩⟩
      have hst := (hcomp_ex (rep x) (hrep_lt x).1).choose_spec.2.2.1 x.1 (hrep_lt x).2 y.1 hy_in hab
      have hsy : sVal y = sVal x + 1 := (hsVal_eq x y hy_in).trans hst
      dsimp only [L]; omega
    · intro r hr
      have hrtg_lift : ∀ {u w : Fin n},
          Relation.ReflTransGen (fun a b : Fin n ↦ L a ≠ 0 ∧ L b ≠ 0 ∧
            ((¬ ((A.struct.interp 0 ![a, a] == .one) = true ∧
                 (A.struct.interp 0 ![b, b] == .one) = true) ∧ A.struct.interp 0 ![a, b] ≠ .zero) ∨
             (¬ ((A.struct.interp 0 ![b, b] == .one) = true ∧
                 (A.struct.interp 0 ![a, a] == .one) = true) ∧ A.struct.interp 0 ![b, a] ≠ .zero)))
            u w →
          Relation.ReflTransGen (fun a b : Fin n ↦ L a ≠ 0 ∧ L b ≠ 0 ∧
            (arcB a.1 b.1 = true ∨ arcB b.1 a.1 = true)) u w := by
        intro u w h; induction h with
        | refl => exact .refl
        | @tail a b _ hab ih =>
          exact ih.tail ⟨hab.1, hab.2.1, hab.2.2.imp (harc_iff a b).mpr (harc_iff b a).mpr⟩
      have hsr : 6 < sVal r := by dsimp [L] at hr; omega
      obtain ⟨arm, harm⟩ := (hcomp_ex (rep r) (hrep_lt r).1).choose_spec.2.2.2.1 r.1
        (hrep_lt r).2 hsr
      refine ⟨arm, fun x hrx ↦ ?_⟩
      obtain ⟨hx_comp, hx_nz⟩ := hnz_mem r x (hrtg_lift hrx)
      have hf := harm x.1 hx_nz
      dsimp only at hf
      rw [← hsVal_eq r x hx_comp, fitsArmNat_eq] at hf
      simpa only [isB, hev x x, L] using hf
    · intro r hr
      have hrtg_lift : ∀ {u w : Fin n},
          Relation.ReflTransGen (fun a b : Fin n ↦ L a ≠ 0 ∧ L b ≠ 0 ∧
            ((¬ ((A.struct.interp 0 ![a, a] == .one) = true ∧
                 (A.struct.interp 0 ![b, b] == .one) = true) ∧ A.struct.interp 0 ![a, b] ≠ .zero) ∨
             (¬ ((A.struct.interp 0 ![b, b] == .one) = true ∧
                 (A.struct.interp 0 ![a, a] == .one) = true) ∧ A.struct.interp 0 ![b, a] ≠ .zero)))
            u w →
          Relation.ReflTransGen (fun a b : Fin n ↦ L a ≠ 0 ∧ L b ≠ 0 ∧
            (arcB a.1 b.1 = true ∨ arcB b.1 a.1 = true)) u w := by
        intro u w h; induction h with
        | refl => exact .refl
        | @tail a b _ hab ih =>
          exact ih.tail ⟨hab.1, hab.2.1, hab.2.2.imp (harc_iff a b).mpr (harc_iff b a).mpr⟩
      have hsr : sVal r < 6 := by dsimp [L] at hr; omega
      rcases (hcomp_ex (rep r) (hrep_lt r).1).choose_spec.2.2.2.2 r.1 (hrep_lt r).2 hsr with
        ⟨h0, hn0⟩ | ⟨h1, hn1⟩
      · left; refine ⟨h0, ?_⟩
        rintro ⟨a, b, c, d', hra, hla, hab, hbc, hcd⟩
        obtain ⟨ha_c, ha_nz⟩ := hnz_mem r a (hrtg_lift hra)
        have hsa : (lvlProp n arcB (rep r)
            ((hcomp_ex (rep r) (hrep_lt r).1).choose + 1)).getD a.1 0 = 1 := by
          rw [← hsVal_eq r a ha_c]; dsimp [L] at hla; omega
        exact hn0 ⟨a.1, ha_nz, hsa, b.1, b.2, (harc_iff a b).mpr hab,
          c.1, c.2, (harc_iff b c).mpr hbc, d'.1, d'.2, (harc_iff c d').mpr hcd⟩
      · right; refine ⟨h1, ?_⟩
        rintro ⟨a, b, c, d', hra, hla, hab, hbc, hcd⟩
        obtain ⟨ha_c, ha_nz⟩ := hnz_mem r a (hrtg_lift hra)
        have hsa : (lvlProp n arcB (rep r)
            ((hcomp_ex (rep r) (hrep_lt r).1).choose + 1)).getD a.1 0 = 2 := by
          rw [← hsVal_eq r a ha_c]; dsimp [L] at hla; omega
        exact hn1 ⟨a.1, ha_nz, hsa, b.1, b.2, (harc_iff a b).mpr hab,
          c.1, c.2, (harc_iff b c).mpr hbc, d'.1, d'.2, (harc_iff c d').mpr hcd⟩
  · -- Completeness: given a valid leveling `L`, `d := (L r + 5).toNat` passes `compOk r`!
    rintro ⟨L, hloops, hBB, hLbnd, hLB, hLI, hLstep, hpos, hneg⟩
    let sL (x : Fin n) : ℕ := (L x + 6).toNat
    have hsL_cast : ∀ x : Fin n, ((sL x : ℤ) - 6) = L x := fun x ↦ by
      have := (hLbnd x).1; dsimp [sL]; omega
    have hsL_bnd : ∀ x : Fin n, 1 ≤ sL x ∧ sL x ≤ 13 := fun x ↦ by
      have := hLbnd x; dsimp [sL]; omega
    have harc_iff : ∀ x y : Fin n, arcB x.1 y.1 = true ↔
        ¬ ((A.struct.interp 0 ![x, x] == .one) = true ∧
           (A.struct.interp 0 ![y, y] == .one) = true) ∧
        A.struct.interp 0 ![x, y] ≠ .zero := by
      intro x y
      simp only [arcB, isB, hev x x, hev y y, hev x y, Bool.and_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, bne_iff_ne]
      cases (A.struct.interp 0 ![x, x] == .one) <;>
        cases (A.struct.interp 0 ![y, y] == .one) <;> simp
    have hsL_arc : ∀ u w : Fin n, arcB u.1 w.1 = true → sL w = sL u + 1 := fun u w huw ↦ by
      have hst := hLstep u w ((harc_iff u w).mp huw)
      have := (hLbnd u).1; have := (hLbnd w).1; dsimp [sL]; omega
    dsimp only [decideWitnessRaw]
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨List.all_eq_true.mpr fun a ha' ↦ ?_, List.all_eq_true.mpr fun a ha' ↦ ?_⟩,
      List.all_eq_true.mpr fun r hr' ↦ ?_⟩
    · have ha : a < n := List.mem_range.mp ha'
      change ((ev a a == .one) || (ev a a == .zero)) = true
      rw [Bool.or_eq_true_iff, hev ⟨a, ha⟩ ⟨a, ha⟩]
      exact (hloops ⟨a, ha⟩).imp id beq_iff_eq.mpr
    · have ha : a < n := List.mem_range.mp ha'
      change (if isB a = true then _ else true) = true
      by_cases hba : isB a = true
      · rw [ite_eq_left hba, List.all_eq_true]
        intro b hb'
        have hb : b < n := List.mem_range.mp hb'
        change (if isB b = true then ev a b == .one else true) = true
        by_cases hbb' : isB b = true
        · rw [ite_eq_left hbb', beq_iff_eq, hev ⟨a, ha⟩ ⟨b, hb⟩]
          exact hBB ⟨a, ha⟩ ⟨b, hb⟩ (by simpa only [isB, hev ⟨a, ha⟩ ⟨a, ha⟩] using hba)
            (by simpa only [isB, hev ⟨b, hb⟩ ⟨b, hb⟩] using hbb')
        · exact ite_eq_right hbb'
      · exact ite_eq_right hba
    · have hr : r < n := List.mem_range.mp hr'
      let rf : Fin n := ⟨r, hr⟩
      rw [List.any_eq_true]
      refine ⟨sL rf - 1, List.mem_range.mpr (by have := hsL_bnd rf; omega), ?_⟩
      have hs0 : sL rf - 1 + 1 = sL rf := by have := (hsL_bnd rf).1; omega
      have hrec : ∀ x : ℕ, (hx : x < n) → x ∈ rch symArc r →
          (lvlProp n arcB r (sL rf - 1 + 1)).getD x 0 = sL ⟨x, hx⟩ := by
        intro x hx hxm; rw [hs0]
        exact lvlProp_recovers (fun z ↦ (hsL_bnd z).1) hsL_arc rf ⟨x, hx⟩ hxm
      have hmem_lt : ∀ x ∈ rch symArc r, x < n := fun x hx ↦ ((hrch_iff symArc r x).mp hx).2.1
      let nzRel (a b : Fin n) : Prop := L a ≠ 0 ∧ L b ≠ 0 ∧
        ((¬ ((A.struct.interp 0 ![a, a] == .one) = true ∧
             (A.struct.interp 0 ![b, b] == .one) = true) ∧ A.struct.interp 0 ![a, b] ≠ .zero) ∨
         (¬ ((A.struct.interp 0 ![b, b] == .one) = true ∧
             (A.struct.interp 0 ![a, a] == .one) = true) ∧ A.struct.interp 0 ![b, a] ≠ .zero))
      have hnz_sound : ∀ x y : ℕ, (hx : x < n) → (hy : y < n) → x ∈ rch symArc r →
          y ∈ rch (fun a b ↦
            ((lvlProp n arcB r (sL rf - 1 + 1)).getD a 0 != 6) &&
            ((lvlProp n arcB r (sL rf - 1 + 1)).getD b 0 != 6) && symArc a b) x →
          y ∈ rch symArc r ∧ Relation.ReflTransGen nzRel ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y hx hy hxc hynz
        obtain ⟨_, _, hrt⟩ := (hrch_iff _ x y).mp hynz
        clear hynz
        suffices ∀ w, Relation.ReflTransGen (fun a b ↦ a < n ∧ b < n ∧
            (((lvlProp n arcB r (sL rf - 1 + 1)).getD a 0 != 6) &&
             ((lvlProp n arcB r (sL rf - 1 + 1)).getD b 0 != 6) && symArc a b) = true) x w →
            ∀ hw : w < n, w ∈ rch symArc r ∧ Relation.ReflTransGen nzRel ⟨x, hx⟩ ⟨w, hw⟩ from
          this y hrt hy
        intro w hrw
        induction hrw with
        | refl => intro _; exact ⟨hxc, .refl⟩
        | @tail a b _ hab ih =>
          intro hbn
          obtain ⟨hac, hxa⟩ := ih hab.1
          have hst := hab.2.2
          simp only [Bool.and_eq_true, bne_iff_ne] at hst
          have hbc : b ∈ rch symArc r := by
            obtain ⟨_, _, hra⟩ := (hrch_iff symArc r a).mp hac
            exact (hrch_iff symArc r b).mpr ⟨hr, hbn, hra.tail ⟨hab.1, hbn, hst.2⟩⟩
          have hla : L ⟨a, hab.1⟩ ≠ 0 := by
            have h1 := hst.1.1; rw [hrec a hab.1 hac] at h1
            have := hsL_cast ⟨a, hab.1⟩; omega
          have hlb : L ⟨b, hbn⟩ ≠ 0 := by
            have h1 := hst.1.2; rw [hrec b hbn hbc] at h1
            have := hsL_cast ⟨b, hbn⟩; omega
          have hedge : arcB a b = true ∨ arcB b a = true := by simpa [symArc] using hst.2
          exact ⟨hbc, hxa.tail ⟨hla, hlb,
            hedge.imp (harc_iff ⟨a, hab.1⟩ ⟨b, hbn⟩).mp (harc_iff ⟨b, hbn⟩ ⟨a, hab.1⟩).mp⟩⟩
      let sOf (z : ℕ) : ℕ := (lvlProp n arcB r (sL rf - 1 + 1)).getD z 0
      let nzSt (a b : ℕ) : Bool := (sOf a != 6) && (sOf b != 6) && symArc a b
      refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨List.all_eq_true.mpr fun x hxc ↦ ?_, List.all_eq_true.mpr fun x hxc ↦
          List.all_eq_true.mpr fun y hyc ↦ ?_⟩, List.all_eq_true.mpr fun x hxc ↦ ?_⟩,
        List.all_eq_true.mpr fun x hxc ↦ ?_⟩
      · have hx := hmem_lt x hxc
        change (decide (1 ≤ sOf x ∧ sOf x ≤ 13) &&
          (if isB x then (sOf x == 8) || (sOf x == 10) || (sOf x == 13)
           else decide (sOf x ≤ 12))) = true
        have hsx : sOf x = sL ⟨x, hx⟩ := hrec x hx hxc
        rw [hsx, Bool.and_eq_true_iff]
        refine ⟨decide_eq_true (hsL_bnd ⟨x, hx⟩), ?_⟩
        by_cases hbx : isB x = true
        · simp only [hbx, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]
          have hlx := hLB ⟨x, hx⟩ (by simpa only [isB, hev ⟨x, hx⟩ ⟨x, hx⟩] using hbx)
          have := hsL_cast ⟨x, hx⟩; omega
        · have hbf := Bool.eq_false_iff.mpr hbx
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
          have hlx := hLI ⟨x, hx⟩ (by simpa only [isB, hev ⟨x, hx⟩ ⟨x, hx⟩] using hbf)
          have := hsL_cast ⟨x, hx⟩; omega
      · have hx := hmem_lt x hxc; have hy := hmem_lt y hyc
        change (if arcB x y = true then sOf y == sOf x + 1 else true) = true
        by_cases hxy : arcB x y = true
        · rw [ite_eq_left hxy, beq_iff_eq]
          dsimp only [sOf]
          rw [hrec x hx hxc, hrec y hy hyc]
          exact hsL_arc ⟨x, hx⟩ ⟨y, hy⟩ hxy
        · exact ite_eq_right hxy
      · have hx := hmem_lt x hxc
        change (if 6 < sOf x then
          ([0, 1, 2] : List (Fin 3)).any fun arm ↦ (rch nzSt x).all fun y ↦
            fitsArmNat arm (isB y) (sOf y) else true) = true
        by_cases hgt : 6 < sOf x
        · rw [ite_eq_left hgt]
          have hsx : sOf x = sL ⟨x, hx⟩ := hrec x hx hxc
          have hlx : 0 < L ⟨x, hx⟩ := by have := hsL_cast ⟨x, hx⟩; omega
          obtain ⟨arm, harm⟩ := hpos ⟨x, hx⟩ hlx
          rw [List.any_eq_true]
          have harm_m : arm ∈ ([0, 1, 2] : List (Fin 3)) := by fin_cases arm <;> decide
          refine ⟨arm, harm_m, List.all_eq_true.mpr fun y hynz ↦ ?_⟩
          have hy : y < n := ((hrch_iff nzSt x y).mp hynz).2.1
          obtain ⟨hyc, hrt⟩ := hnz_sound x y hx hy hxc hynz
          have hsy : sOf y = sL ⟨y, hy⟩ := hrec y hy hyc
          rw [hsy, fitsArmNat_eq, hsL_cast ⟨y, hy⟩]
          simpa only [isB, hev ⟨y, hy⟩ ⟨y, hy⟩] using harm ⟨y, hy⟩ hrt
        · exact ite_eq_right hgt
      · have hx := hmem_lt x hxc
        let hp3 (stS : ℕ) : Bool := (rch nzSt x).any fun a ↦ (sOf a == stS) &&
          (List.range n).any fun b ↦ arcB a b &&
            (List.range n).any fun c ↦ arcB b c &&
              (List.range n).any fun d' ↦ arcB c d'
        change (if sOf x < 6 then
          (decide ((.zero : PosetStar) ≤ v) && !hp3 1) ||
          (decide ((.one : PosetStar) ≤ v) && !hp3 2) else true) = true
        by_cases hlt : sOf x < 6
        · rw [ite_eq_left hlt, Bool.or_eq_true_iff]
          have hsx : sOf x = sL ⟨x, hx⟩ := hrec x hx hxc
          have hlx : L ⟨x, hx⟩ < 0 := by have := hsL_cast ⟨x, hx⟩; omega
          rcases hneg ⟨x, hx⟩ hlx with ⟨h0, hn0⟩ | ⟨h1, hn1⟩
          · left; refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true h0,
              (Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr fun hb0 ↦ hn0 ?_)⟩
            rcases List.any_eq_true.mp hb0 with ⟨a, hanz, ha1⟩
            obtain ⟨hsa', hb1⟩ := Bool.and_eq_true_iff.mp ha1
            rcases List.any_eq_true.mp hb1 with ⟨b, hb', hb2⟩
            obtain ⟨hab, hc1⟩ := Bool.and_eq_true_iff.mp hb2
            rcases List.any_eq_true.mp hc1 with ⟨c, hc', hc2⟩
            obtain ⟨hbc, hd1⟩ := Bool.and_eq_true_iff.mp hc2
            rcases List.any_eq_true.mp hd1 with ⟨d', hd', hcd⟩
            have ha : a < n := ((hrch_iff nzSt x a).mp hanz).2.1
            obtain ⟨hac, hrt⟩ := hnz_sound x a hx ha hxc hanz
            have hsa : sL ⟨a, ha⟩ = 1 := (hrec a ha hac).symm.trans (beq_iff_eq.mp hsa')
            exact ⟨⟨a, ha⟩, ⟨b, List.mem_range.mp hb'⟩, ⟨c, List.mem_range.mp hc'⟩,
              ⟨d', List.mem_range.mp hd'⟩, hrt, by have := hsL_cast ⟨a, ha⟩; omega,
              (harc_iff _ _).mp hab, (harc_iff _ _).mp hbc, (harc_iff _ _).mp hcd⟩
          · right; refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true h1,
              (Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr fun hb0 ↦ hn1 ?_)⟩
            rcases List.any_eq_true.mp hb0 with ⟨a, hanz, ha1⟩
            obtain ⟨hsa', hb1⟩ := Bool.and_eq_true_iff.mp ha1
            rcases List.any_eq_true.mp hb1 with ⟨b, hb', hb2⟩
            obtain ⟨hab, hc1⟩ := Bool.and_eq_true_iff.mp hb2
            rcases List.any_eq_true.mp hc1 with ⟨c, hc', hc2⟩
            obtain ⟨hbc, hd1⟩ := Bool.and_eq_true_iff.mp hc2
            rcases List.any_eq_true.mp hd1 with ⟨d', hd', hcd⟩
            have ha : a < n := ((hrch_iff nzSt x a).mp hanz).2.1
            obtain ⟨hac, hrt⟩ := hnz_sound x a hx ha hxc hanz
            have hsa : sL ⟨a, ha⟩ = 2 := (hrec a ha hac).symm.trans (beq_iff_eq.mp hsa')
            exact ⟨⟨a, ha⟩, ⟨b, List.mem_range.mp hb'⟩, ⟨c, List.mem_range.mp hc'⟩,
              ⟨d', List.mem_range.mp hd'⟩, hrt, by have := hsL_cast ⟨a, ha⟩; omega,
              (harc_iff _ _).mp hab, (harc_iff _ _).mp hbc, (harc_iff _ _).mp hcd⟩
        · exact ite_eq_right hlt

end Papers.arxiv_2107_13809
