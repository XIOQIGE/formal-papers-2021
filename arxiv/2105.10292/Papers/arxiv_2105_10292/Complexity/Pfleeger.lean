module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, Roderick Bloem,
   "Minimization and Synthesis of the Tail in Sequential Compositions of Mealy Machines",
   arXiv:2105.10292, https://arxiv.org/abs/2105.10292. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10292.Complexity.NPAndP
public import CslibFrontier.Computability.Complexity.Problems.Coloring
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Fixed-Alphabet NP-Completeness of IS Mealy Machine Minimization (Pfleeger 1973)

This module proves Pfleeger's theorem (`main.tex`, Section 2 & Theorem 2) unconditionally
under standard Lean axioms over every fixed finite alphabet pair `Fin kY`, `Fin kZ` with
`2 ≤ kY` and `3 ≤ kZ`, by giving a polynomial-time many-one reduction from
`Cslib.Complexity.ThreeColoring` (`ThreeColoring_npHard`) to `ISMealyNImplementable kY kZ`.

## Main definitions

* `Papers.arxiv_2105_10292.graphOrderedEdges`: ordered edge index pairs of a graph.
* `Papers.arxiv_2105_10292.threeColoringToISMealy`: polynomial-time reduction from
  `ThreeColoring` to `ISMealyNImplementable kY kZ`.

## Main results

* `Papers.arxiv_2105_10292.threeColoringToISMealy_mem_iff`.
* `Papers.arxiv_2105_10292.computableInPolyTime_threeColoringToISMealy`.
* `Papers.arxiv_2105_10292.isMealyNImplementable_npHard`.
* `Papers.arxiv_2105_10292.isMealyNImplementable_npComplete`.
-/

public section

namespace Papers.arxiv_2105_10292

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### Reduction from `ThreeColoring` to `ISMealyNImplementable` -/

/-- Ordered edge index pairs `(i, j)` with `i < j < V.length` whose endpoints in
`V = G.distinctVertices` are adjacent in `G`. -/
def graphOrderedEdges (G : Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  let m := V.length
  (List.range m).flatMap fun i =>
    ((List.range m).filter fun j =>
      decide (i < j) && G.adjBool (V.getD i 0) (V.getD j 0)).map fun j => (i, j)

private theorem mem_graphOrderedEdges_iff (G : Graph) (i j : ℕ) :
    (i, j) ∈ graphOrderedEdges G ↔
      i < j ∧ j < G.distinctVertices.length ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) := by
  unfold graphOrderedEdges
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨a, _, b, ⟨hb, hab, hadj⟩, rfl, rfl⟩
    exact ⟨hab, hb, hadj⟩
  · rintro ⟨hij, hj, hadj⟩
    exact ⟨i, by omega, j, ⟨hj, hij, hadj⟩, rfl, rfl⟩

/-- Transition row for root state `r_i` (`0 ≤ i < m`) in the Pfleeger construction. -/
private def pfleegerRootRow (kY m q i : ℕ) : List (Option (ℕ × ℕ)) :=
  (List.range kY).map fun y =>
    if y == 0 then some ((i + 1) % m, if i == 0 then 2 else 0)
    else if y == 1 then some (m + i * q, 0)
    else none

/-- Transition row for layer state `(i, t)` (`0 ≤ i < m`, `0 ≤ t < q`) in the Pfleeger
construction. -/
private def pfleegerLayerRow (kY m q : ℕ) (E : List (ℕ × ℕ)) (i t : ℕ) :
    List (Option (ℕ × ℕ)) :=
  (List.range kY).map fun y =>
    if y == 0 then some (m + i * q + (t + 1) % q, if t == 0 then 1 else 0)
    else if y == 1 then
      if decide (t < E.length) then
        let e := E.getD t (0, 0)
        if i == e.1 then some (0, 0)
        else if i == e.2 then some (0, 1)
        else none
      else none
    else none

/-- Polynomial-time reduction from `ThreeColoring` to `ISMealyNImplementable kY kZ`
for any fixed alphabet sizes `kY ≥ 2`, `kZ ≥ 3`. -/
def threeColoringToISMealy (kY : ℕ) (G : Graph) : ISMealyInstance :=
  let m := G.distinctVertices.length
  let E := graphOrderedEdges G
  let q := max E.length 1
  if m == 0 then
    { machine := { init := 0, rows := [List.replicate kY none] }, bound := 1 }
  else
    { machine :=
        { init := 0
          rows := ((List.range m).map fun i => pfleegerRootRow kY m q i) ++
            gridMap2 m q fun i t => pfleegerLayerRow kY m q E i t }
      bound := m + 3 * q }

/-! ### Structural lemmas for `threeColoringToISMealy` -/

private abbrev pfM (G : Graph) : ℕ := G.distinctVertices.length
private abbrev pfQ (G : Graph) : ℕ := max (graphOrderedEdges G).length 1

private theorem pfQ_pos (G : Graph) : 0 < pfQ G :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ 1)

private theorem pfleeger_init (kY : ℕ) (G : Graph) :
    (threeColoringToISMealy kY G).machine.init = 0 := by
  unfold threeColoringToISMealy
  dsimp only
  split_ifs <;> rfl

private theorem pfleeger_rows_pos (kY : ℕ) (G : Graph) (hm : 0 < pfM G) :
    (threeColoringToISMealy kY G).machine.rows =
      ((List.range (pfM G)).map fun i => pfleegerRootRow kY (pfM G) (pfQ G) i) ++
      gridMap2 (pfM G) (pfQ G) fun i t =>
        pfleegerLayerRow kY (pfM G) (pfQ G) (graphOrderedEdges G) i t := by
  unfold threeColoringToISMealy
  have hbeq : (pfM G == 0) = false := beq_false_of_ne (Nat.ne_of_gt hm)
  simp [hbeq]

private theorem pfleeger_rows_length (kY : ℕ) (G : Graph) (hm : 0 < pfM G) :
    (threeColoringToISMealy kY G).machine.rows.length = pfM G + pfM G * pfQ G := by
  rw [pfleeger_rows_pos kY G hm, List.length_append, List.length_map, List.length_range,
    length_gridMap2]

private theorem pfleeger_bound_pos (kY : ℕ) (G : Graph) (hm : 0 < pfM G) :
    (threeColoringToISMealy kY G).bound = pfM G + 3 * pfQ G := by
  unfold threeColoringToISMealy
  have hbeq : (pfM G == 0) = false := beq_false_of_ne (Nat.ne_of_gt hm)
  simp [hbeq]

private theorem pfleeger_row_root (kY : ℕ) (G : Graph) (hm : 0 < pfM G) {i : ℕ} (hi : i < pfM G) :
    (threeColoringToISMealy kY G).machine.rows.getD i [] =
      pfleegerRootRow kY (pfM G) (pfQ G) i := by
  rw [pfleeger_rows_pos kY G hm]
  have h1 : i < ((List.range (pfM G)).map fun j => pfleegerRootRow kY (pfM G) (pfQ G) j).length :=
    by simp [hi]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega), List.getElem_append_left h1]
  simp

private theorem pfleeger_row_layer (kY : ℕ) (G : Graph) (hm : 0 < pfM G)
    {i t : ℕ} (hi : i < pfM G) (ht : t < pfQ G) :
    (threeColoringToISMealy kY G).machine.rows.getD (pfM G + i * pfQ G + t) [] =
      pfleegerLayerRow kY (pfM G) (pfQ G) (graphOrderedEdges G) i t := by
  rw [pfleeger_rows_pos kY G hm]
  have hleft :
      ((List.range (pfM G)).map fun j => pfleegerRootRow kY (pfM G) (pfQ G) j).length = pfM G := by
    simp
  have hlt_tot : pfM G + i * pfQ G + t <
      (((List.range (pfM G)).map fun j => pfleegerRootRow kY (pfM G) (pfQ G) j) ++
        gridMap2 (pfM G) (pfQ G) fun a b =>
          pfleegerLayerRow kY (pfM G) (pfQ G) (graphOrderedEdges G) a b).length := by
    rw [List.length_append, hleft, length_gridMap2]
    have := rowMajor_lt hi ht
    omega
  rw [List.getD_eq_getElem _ _ hlt_tot, List.getElem_append_right (by omega)]
  have hsub : pfM G + i * pfQ G + t - pfM G = i * pfQ G + t := by omega
  simp only [hleft, hsub]
  have hidx_g : i * pfQ G + t < (gridMap2 (pfM G) (pfQ G) fun a b =>
      pfleegerLayerRow kY (pfM G) (pfQ G) (graphOrderedEdges G) a b).length := by
    rw [length_gridMap2]; exact rowMajor_lt hi ht
  rw [← List.getD_eq_getElem _ [] hidx_g, getD_gridMap2 _ _ _ _ hi ht]

private theorem pfleeger_stepAt_root (kY : ℕ) (G : Graph) (hm : 0 < pfM G)
    {i y : ℕ} (hi : i < pfM G) (hy : y < kY) :
    (threeColoringToISMealy kY G).machine.stepAt i y =
      if y = 0 then some ((i + 1) % pfM G, if i = 0 then 2 else 0)
      else if y = 1 then some (pfM G + i * pfQ G, 0)
      else none := by
  rw [FinISMealy.stepAt_eq_getD]
  rw [pfleeger_row_root kY G hm hi]
  unfold pfleegerRootRow
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hy,
    Option.map_some, Option.getD_some]
  by_cases hy0 : y = 0
  · subst hy0; by_cases hi0 : i = 0 <;> simp [hi0]
  · have hy0b : (y == 0) = false := beq_false_of_ne hy0
    by_cases hy1 : y = 1
    · subst hy1; simp
    · have hy1b : (y == 1) = false := beq_false_of_ne hy1
      simp [hy0, hy1, hy0b, hy1b]

private theorem pfleeger_stepAt_layer (kY : ℕ) (G : Graph) (hm : 0 < pfM G)
    {i t y : ℕ} (hi : i < pfM G) (ht : t < pfQ G) (hy : y < kY) :
    (threeColoringToISMealy kY G).machine.stepAt (pfM G + i * pfQ G + t) y =
      if y = 0 then some (pfM G + i * pfQ G + (t + 1) % pfQ G, if t = 0 then 1 else 0)
      else if y = 1 then
        if t < (graphOrderedEdges G).length then
          let e := (graphOrderedEdges G).getD t (0, 0)
          if i = e.1 then some (0, 0)
          else if i = e.2 then some (0, 1)
          else none
        else none
      else none := by
  rw [FinISMealy.stepAt_eq_getD]
  rw [pfleeger_row_layer kY G hm hi ht]
  unfold pfleegerLayerRow
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hy,
    Option.map_some, Option.getD_some]
  by_cases hy0 : y = 0
  · subst hy0; by_cases ht0 : t = 0 <;> simp [ht0]
  · have hy0b : (y == 0) = false := beq_false_of_ne hy0
    by_cases hy1 : y = 1
    · subst hy1
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq]
      split_ifs <;> simp_all
    · have hy1b : (y == 1) = false := beq_false_of_ne hy1
      simp [hy0, hy1, hy0b, hy1b]

private theorem threeColoringToISMealy_wellFormed {kY kZ : ℕ} (hkZ : 3 ≤ kZ) (G : Graph) :
    (threeColoringToISMealy kY G).machine.WellFormed kY kZ := by
  by_cases hm : pfM G = 0
  · unfold threeColoringToISMealy
    have hbeq : (pfM G == 0) = true := beq_iff_eq.mpr hm
    simp only [hbeq, ↓reduceIte]
    refine ⟨by simp, by simp, ?_⟩
    intro row hrow
    simp only [List.mem_singleton] at hrow
    subst hrow
    refine ⟨by simp, ?_⟩
    intro o ho e he
    simp only [List.mem_replicate] at ho
    rw [ho.2] at he
    cases he
  · have hm_pos : 0 < pfM G := Nat.pos_of_ne_zero hm
    have hq_pos : 0 < pfQ G := pfQ_pos G
    have hlen := pfleeger_rows_length kY G hm_pos
    have hinit := pfleeger_init kY G
    refine ⟨by omega, by omega, ?_⟩
    intro row hrow
    rw [pfleeger_rows_pos kY G hm_pos, List.mem_append] at hrow
    rcases hrow with hroot | hlayer
    · simp only [List.mem_map, List.mem_range] at hroot
      rcases hroot with ⟨i, hi, rfl⟩
      refine ⟨by simp [pfleegerRootRow], ?_⟩
      intro o ho e he
      simp only [pfleegerRootRow, List.mem_map, List.mem_range] at ho
      rcases ho with ⟨y, _, rfl⟩
      by_cases hy0 : y = 0
      · subst hy0
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at he
        subst he
        refine ⟨?_, ?_⟩
        · have := Nat.mod_lt (i + 1) hm_pos; dsimp only; omega
        · dsimp only; by_cases hi0 : i = 0 <;> simp [hi0] <;> omega
      · have hy0b : (y == 0) = false := beq_false_of_ne hy0
        by_cases hy1 : y = 1
        · subst hy1
          simp only [hy0b, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
            Option.some.injEq] at he
          subst he
          have hlt := rowMajor_lt hi hq_pos
          exact ⟨by dsimp only; omega, by dsimp only; omega⟩
        · have hy1b : (y == 1) = false := beq_false_of_ne hy1
          simp [hy0b, hy1b] at he
    · rw [mem_gridMap2_iff] at hlayer
      rcases hlayer with ⟨i, hi, t, ht, rfl⟩
      refine ⟨by simp [pfleegerLayerRow], ?_⟩
      intro o ho e he
      simp only [pfleegerLayerRow, List.mem_map, List.mem_range] at ho
      rcases ho with ⟨y, _, rfl⟩
      by_cases hy0 : y = 0
      · subst hy0
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at he
        subst he
        have hlt := rowMajor_lt hi (Nat.mod_lt (t + 1) hq_pos)
        refine ⟨by dsimp only; omega, ?_⟩
        dsimp only; by_cases ht0 : t = 0 <;> simp [ht0] <;> omega
      · have hy0b : (y == 0) = false := beq_false_of_ne hy0
        by_cases hy1 : y = 1
        · subst hy1
          simp only [hy0b, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at he
          by_cases htE : t < (graphOrderedEdges G).length
          · simp only [htE, decide_true, ↓reduceIte] at he
            by_cases h1 : i = ((graphOrderedEdges G).getD t (0, 0)).1
            · have hb : (i == ((graphOrderedEdges G).getD t (0, 0)).1) = true := beq_iff_eq.mpr h1
              simp only [hb, ↓reduceIte, Option.some.injEq] at he
              subst he; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
            · have hb1 : (i == ((graphOrderedEdges G).getD t (0, 0)).1) = false :=
                beq_false_of_ne h1
              by_cases h2 : i = ((graphOrderedEdges G).getD t (0, 0)).2
              · have hb2 : (i == ((graphOrderedEdges G).getD t (0, 0)).2) = true :=
                  beq_iff_eq.mpr h2
                simp only [hb1, Bool.false_eq_true, ↓reduceIte, hb2, Option.some.injEq] at he
                subst he; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
              · have hb2 : (i == ((graphOrderedEdges G).getD t (0, 0)).2) = false :=
                  beq_false_of_ne h2
                simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at he
                cases he
          · simp only [htE, decide_false, Bool.false_eq_true, ↓reduceIte] at he
            cases he
        · have hy1b : (y == 1) = false := beq_false_of_ne hy1
          simp [hy0b, hy1b] at he

/-! ### Correctness of `threeColoringToISMealy` -/

/-- Running `0^k` in the root cycle of the Pfleeger IS Mealy machine. -/
private theorem pfleeger_root_zeros {kY kZ : ℕ} (hkY : 2 ≤ kY) (hkZ : 3 ≤ kZ) (G : Graph)
    (hm_pos : 0 < pfM G) (k i : ℕ) (hi : i < pfM G) :
    ∃ (zs : List (Fin kZ)) (hzlen : zs.length = k),
      ((threeColoringToISMealy kY G).machine.toISMealyMachine kY kZ
          (threeColoringToISMealy_wellFormed hkZ G)).evalFrom
          ⟨i, by rw [pfleeger_rows_length kY G hm_pos]; omega⟩
          (List.replicate k (⟨0, by omega⟩ : Fin kY)) =
        some (⟨(i + k) % pfM G, by
          rw [pfleeger_rows_length kY G hm_pos]
          have := Nat.mod_lt (i + k) hm_pos; omega⟩, zs) ∧
      ∀ (r : ℕ) (hr : r < k),
        (zs[r]'(hzlen ▸ hr)).1 = if (i + r) % pfM G = 0 then 2 else 0 := by
  have hlen := pfleeger_rows_length kY G hm_pos
  induction k generalizing i with
  | zero =>
    refine ⟨[], rfl, ?_, fun r hr => by omega⟩
    have hmod : (i + 0) % pfM G = i := by rw [Nat.add_zero, Nat.mod_eq_of_lt hi]
    simp only [List.replicate_zero, ISMealyMachine.evalFrom_nil, Option.some.injEq, Prod.mk.injEq,
      and_true]
    exact Fin.ext hmod.symm
  | succ k ih =>
    let i1 := (i + 1) % pfM G
    have hi1 : i1 < pfM G := Nat.mod_lt (i + 1) hm_pos
    let z0 : Fin kZ := ⟨if i = 0 then 2 else 0, by split_ifs <;> omega⟩
    have hst : ((threeColoringToISMealy kY G).machine.toISMealyMachine kY kZ
          (threeColoringToISMealy_wellFormed hkZ G)).step
          ⟨i, by rw [hlen]; omega⟩ ⟨0, by omega⟩ =
        some (⟨i1, by rw [hlen]; omega⟩, z0) := by
      rw [FinISMealy.toISMealyMachine_step_eq_some_iff]
      have h0 := pfleeger_stepAt_root kY G hm_pos hi (by omega : 0 < kY)
      simpa only [↓reduceIte, z0, i1] using h0
    rcases ih i1 hi1 with ⟨zs, hzlen, hev, hget⟩
    have hmod_eq : (i1 + k) % pfM G = (i + (k + 1)) % pfM G := by
      dsimp only [i1]
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k]
    refine ⟨z0 :: zs, by simp [hzlen], ?_, ?_⟩
    · simp only [List.replicate_succ, ISMealyMachine.evalFrom_cons, hst, hev, Option.some.injEq,
        Prod.mk.injEq, and_true]
      exact Fin.ext hmod_eq
    · intro r hr
      rcases r with _ | r
      · simp only [List.getElem_cons_zero, Nat.add_zero, Nat.mod_eq_of_lt hi, z0]
      · simp only [List.getElem_cons_succ]
        have h1 := hget r (by omega)
        have hrmod : (i1 + r) % pfM G = (i + (r + 1)) % pfM G := by
          dsimp only [i1]
          rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 r]
        simpa only [hrmod] using h1

/-- Running `0^k` in a layer cycle of the Pfleeger IS Mealy machine. -/
private theorem pfleeger_layer_zeros {kY kZ : ℕ} (hkY : 2 ≤ kY) (hkZ : 3 ≤ kZ) (G : Graph)
    (hm_pos : 0 < pfM G) (k i t : ℕ) (hi : i < pfM G) (ht : t < pfQ G) :
    ∃ (zs : List (Fin kZ)) (hzlen : zs.length = k),
      ((threeColoringToISMealy kY G).machine.toISMealyMachine kY kZ
          (threeColoringToISMealy_wellFormed hkZ G)).evalFrom
          ⟨pfM G + i * pfQ G + t, by
            rw [pfleeger_rows_length kY G hm_pos]; have := rowMajor_lt hi ht; omega⟩
          (List.replicate k (⟨0, by omega⟩ : Fin kY)) =
        some (⟨pfM G + i * pfQ G + (t + k) % pfQ G, by
          rw [pfleeger_rows_length kY G hm_pos]
          have := rowMajor_lt hi (Nat.mod_lt (t + k) (pfQ_pos G)); omega⟩, zs) ∧
      ∀ (r : ℕ) (hr : r < k),
        (zs[r]'(hzlen ▸ hr)).1 = if (t + r) % pfQ G = 0 then 1 else 0 := by
  have hlen := pfleeger_rows_length kY G hm_pos
  have hq_pos := pfQ_pos G
  induction k generalizing t with
  | zero =>
    refine ⟨[], rfl, ?_, fun r hr => by omega⟩
    have hmod : (t + 0) % pfQ G = t := by rw [Nat.add_zero, Nat.mod_eq_of_lt ht]
    simp only [List.replicate_zero, ISMealyMachine.evalFrom_nil, Option.some.injEq, Prod.mk.injEq,
      and_true]
    exact Fin.ext (by dsimp only; rw [hmod])
  | succ k ih =>
    let t1 := (t + 1) % pfQ G
    have ht1 : t1 < pfQ G := Nat.mod_lt (t + 1) hq_pos
    have hidx : pfM G + i * pfQ G + t < (threeColoringToISMealy kY G).machine.rows.length := by
      rw [hlen]; have := rowMajor_lt hi ht; omega
    have hidx1 : pfM G + i * pfQ G + t1 < (threeColoringToISMealy kY G).machine.rows.length := by
      rw [hlen]; have := rowMajor_lt hi ht1; omega
    let z0 : Fin kZ := ⟨if t = 0 then 1 else 0, by split_ifs <;> omega⟩
    have hst : ((threeColoringToISMealy kY G).machine.toISMealyMachine kY kZ
          (threeColoringToISMealy_wellFormed hkZ G)).step ⟨pfM G + i * pfQ G + t, hidx⟩
          ⟨0, by omega⟩ = some (⟨pfM G + i * pfQ G + t1, hidx1⟩, z0) := by
      rw [FinISMealy.toISMealyMachine_step_eq_some_iff]
      have h0 := pfleeger_stepAt_layer kY G hm_pos hi ht (by omega : 0 < kY)
      simpa only [↓reduceIte, z0, t1] using h0
    rcases ih t1 ht1 with ⟨zs, hzlen, hev, hget⟩
    have hmod_eq : (t1 + k) % pfQ G = (t + (k + 1)) % pfQ G := by
      dsimp only [t1]
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k]
    refine ⟨z0 :: zs, by simp [hzlen], ?_, ?_⟩
    · simp only [List.replicate_succ, ISMealyMachine.evalFrom_cons, hst, hev, Option.some.injEq,
        Prod.mk.injEq, and_true]
      exact Fin.ext (by dsimp only; rw [hmod_eq])
    · intro r hr
      rcases r with _ | r
      · simp only [List.getElem_cons_zero, Nat.add_zero, Nat.mod_eq_of_lt ht, z0]
      · simp only [List.getElem_cons_succ]
        have h1 := hget r (by omega)
        have hrmod : (t1 + r) % pfQ G = (t + (r + 1)) % pfQ G := by
          dsimp only [t1]
          rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 r]
        simpa only [hrmod] using h1

/-- Helper: `ISMealyMachine.evalFrom` over `w₁ ++ w₂`. -/
private theorem isMealy_evalFrom_append {Y Z S : Type*} (N : ISMealyMachine Y Z S)
    (s t u : S) (w₁ w₂ : List Y) (z₁ z₂ : List Z)
    (h₁ : N.evalFrom s w₁ = some (t, z₁)) (h₂ : N.evalFrom t w₂ = some (u, z₂)) :
    N.evalFrom s (w₁ ++ w₂) = some (u, z₁ ++ z₂) := by
  induction w₁ generalizing s z₁ with
  | nil =>
    simp only [ISMealyMachine.evalFrom_nil, Option.some.injEq, Prod.mk.injEq] at h₁
    rcases h₁ with ⟨rfl, rfl⟩
    simpa using h₂
  | cons y w₁ ih =>
    simp only [List.cons_append, ISMealyMachine.evalFrom_cons] at h₁ ⊢
    cases hst : N.step s y with
    | none => simp [hst] at h₁
    | some p =>
      rcases p with ⟨s', z⟩
      simp only [hst] at h₁
      cases hrec : N.evalFrom s' w₁ with
      | none => simp [hrec] at h₁
      | some q =>
        rcases q with ⟨t', z₁'⟩
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h₁
        rcases h₁ with ⟨rfl, rfl⟩
        dsimp only
        rw [ih s' z₁' hrec]
        rfl

/-- Correctness of the Pfleeger reduction: `G ∈ ThreeColoring` iff `threeColoringToISMealy kY G`
is in `ISMealyNImplementable kY kZ` (for every fixed `kY ≥ 2`, `kZ ≥ 3`). -/
theorem threeColoringToISMealy_mem_iff {kY kZ : ℕ} (hkY : 2 ≤ kY) (hkZ : 3 ≤ kZ) (G : Graph) :
    G ∈ ThreeColoring ↔ threeColoringToISMealy kY G ∈ ISMealyNImplementable kY kZ := by
  have hN := threeColoringToISMealy_wellFormed (kY := kY) hkZ G
  by_cases hm : pfM G = 0
  · have hcol : G ∈ ThreeColoring := by
      rw [mem_KColoring_iff]
      refine ⟨fun _ => 0, fun _ _ => Nat.zero_lt_succ 2, fun u hu => ?_⟩
      have hmem : u ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr hu
      have hnil : G.distinctVertices = [] := List.eq_nil_of_length_eq_zero hm
      simp [hnil] at hmem
    have hlen0 : (threeColoringToISMealy kY G).machine.rows.length = 1 := by
      unfold threeColoringToISMealy
      have hbeq : (pfM G == 0) = true := beq_iff_eq.mpr hm
      simp [hbeq]
    have hbound0 : (threeColoringToISMealy kY G).bound = 1 := by
      unfold threeColoringToISMealy
      have hbeq : (pfM G == 0) = true := beq_iff_eq.mpr hm
      simp [hbeq]
    have himpl : threeColoringToISMealy kY G ∈ ISMealyNImplementable kY kZ := by
      refine ⟨hN, (threeColoringToISMealy kY G).machine.rows.length,
        ((threeColoringToISMealy kY G).machine.toISMealyMachine kY kZ hN).complete ⟨0, by omega⟩,
        by omega,
        ((threeColoringToISMealy kY G).machine.toISMealyMachine kY kZ hN).complete_implements
          ⟨0, by omega⟩⟩
    exact ⟨fun _ => himpl, fun _ => hcol⟩
  · have hm_pos : 0 < pfM G := Nat.pos_of_ne_zero hm
    have hq_pos : 0 < pfQ G := pfQ_pos G
    have hlen := pfleeger_rows_length kY G hm_pos
    have hbound := pfleeger_bound_pos kY G hm_pos
    have hinit0_val := pfleeger_init kY G
    constructor
    · -- Forward: 3-coloring → `(pfM G + 3 * pfQ G)`-state implementation
      intro hcol
      rw [mem_KColoring_iff] at hcol
      rcases hcol with ⟨c, hc_lt, hc_adj⟩
      have hcv_lt : ∀ i, i < pfM G → c (G.distinctVertices.getD i 0) < 3 := fun i hi => by
        have hmem : G.distinctVertices.getD i 0 ∈ G.vertices := by
          rw [← Graph.mem_distinctVertices, List.getD_eq_getElem _ _ hi]
          exact List.getElem_mem hi
        exact hc_lt _ hmem
      let Mcol : MealyMachine (Fin kY) (Fin kZ) (Fin (pfM G + 3 * pfQ G)) :=
        { init := ⟨0, by omega⟩
          delta := fun s y =>
            if hs : s.1 < pfM G then
              if y.1 = 0 then ⟨(s.1 + 1) % pfM G, by have := Nat.mod_lt (s.1 + 1) hm_pos; omega⟩
              else if y.1 = 1 then
                ⟨pfM G + c (G.distinctVertices.getD s.1 0) * pfQ G, by
                  have hlt := rowMajor_lt (hcv_lt s.1 hs) hq_pos; omega⟩
              else ⟨0, by omega⟩
            else
              let col := (s.1 - pfM G) / pfQ G
              let t := (s.1 - pfM G) % pfQ G
              if y.1 = 0 then
                ⟨pfM G + col * pfQ G + (t + 1) % pfQ G, by
                  have hcol_lt : col < 3 :=
                    Nat.div_lt_of_lt_mul
                      (Nat.mul_comm 3 (pfQ G) ▸ (by omega : s.1 - pfM G < 3 * pfQ G))
                  have hlt := rowMajor_lt hcol_lt (Nat.mod_lt (t + 1) hq_pos)
                  omega⟩
              else ⟨0, by omega⟩
          lambda := fun s y =>
            if hs : s.1 < pfM G then
              if y.1 = 0 then ⟨if s.1 = 0 then 2 else 0, by split_ifs <;> omega⟩
              else ⟨0, by omega⟩
            else
              let col := (s.1 - pfM G) / pfQ G
              let t := (s.1 - pfM G) % pfQ G
              if y.1 = 0 then ⟨if t = 0 then 1 else 0, by split_ifs <;> omega⟩
              else if y.1 = 1 then
                if t < (graphOrderedEdges G).length then
                  let e := (graphOrderedEdges G).getD t (0, 0)
                  if col = c (G.distinctVertices.getD e.1 0) then ⟨0, by omega⟩
                  else if col = c (G.distinctVertices.getD e.2 0) then ⟨1, by omega⟩
                  else ⟨0, by omega⟩
                else ⟨0, by omega⟩
              else ⟨0, by omega⟩ }
      let sim : Fin (threeColoringToISMealy kY G).machine.rows.length →
          Fin (pfM G + 3 * pfQ G) := fun s =>
        if hs : s.1 < pfM G then ⟨s.1, by omega⟩
        else
          let i := (s.1 - pfM G) / pfQ G
          let t := (s.1 - pfM G) % pfQ G
          have hi : i < pfM G :=
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; have := s.2; omega)
          ⟨pfM G + c (G.distinctVertices.getD i 0) * pfQ G + t, by
            have hlt := rowMajor_lt (hcv_lt i hi) (Nat.mod_lt (s.1 - pfM G) hq_pos)
            omega⟩
      have hsim_step : ∀ (s t : Fin (threeColoringToISMealy kY G).machine.rows.length)
          (y : Fin kY) (z : Fin kZ),
          ((threeColoringToISMealy kY G).machine.toISMealyMachine kY kZ hN).step s y = some (t, z) →
            Mcol.delta (sim s) y = sim t ∧ Mcol.lambda (sim s) y = z := by
        intro s t y z hstep
        rw [FinISMealy.toISMealyMachine_step_eq_some_iff] at hstep
        by_cases hs : s.1 < pfM G
        · rw [pfleeger_stepAt_root kY G hm_pos hs y.2] at hstep
          have hsim_s : (sim s).1 = s.1 := by simp [sim, hs]
          by_cases hy0 : y.1 = 0
          · simp only [hy0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
            have ht_lt : t.1 < pfM G := by rw [← hstep.1]; exact Nat.mod_lt _ hm_pos
            constructor
            · ext; dsimp only [Mcol]; rw [dite_eq_left (by omega : (sim s).1 < pfM G)]
              simp only [hy0, ↓reduceIte, hsim_s]
              dsimp only [sim]; rw [dite_eq_left ht_lt]
              exact hstep.1
            · ext; dsimp only [Mcol]; rw [dite_eq_left (by omega : (sim s).1 < pfM G)]
              simp [hsim_s, hy0, ← hstep.2]
          · by_cases hy1 : y.1 = 1
            · simp only [hy1, Nat.one_ne_zero, ↓reduceIte, Option.some.injEq,
                Prod.mk.injEq] at hstep
              have ht_ge : ¬ t.1 < pfM G := by omega
              have ht_div : (t.1 - pfM G) / pfQ G = s.1 := by
                have hsub : t.1 - pfM G = s.1 * pfQ G + 0 := by omega
                rw [hsub, rowMajor_div hq_pos]
              have ht_mod : (t.1 - pfM G) % pfQ G = 0 := by
                have hsub : t.1 - pfM G = s.1 * pfQ G + 0 := by omega
                rw [hsub, rowMajor_mod hq_pos]
              constructor
              · ext; dsimp only [Mcol]; rw [dite_eq_left (by omega : (sim s).1 < pfM G)]
                simp only [hy1, Nat.one_ne_zero, ↓reduceIte, hsim_s]
                dsimp only [sim]; rw [dite_eq_right ht_ge]
                simp only [ht_div, ht_mod, Nat.add_zero]
              · ext; dsimp only [Mcol]; rw [dite_eq_left (by omega : (sim s).1 < pfM G)]
                simp [hy1, ← hstep.2]
            · simp [hy0, hy1] at hstep
        · let i := (s.1 - pfM G) / pfQ G
          let t0 := (s.1 - pfM G) % pfQ G
          have hi : i < pfM G :=
            Nat.div_lt_of_lt_mul
              (Nat.mul_comm (pfM G) (pfQ G) ▸ (by have := s.2; omega : s.1 - pfM G < pfM G * pfQ G))
          have ht0 : t0 < pfQ G := Nat.mod_lt _ hq_pos
          have hs_eq : s.1 = pfM G + i * pfQ G + t0 := by
            have hdiv := Nat.div_add_mod (s.1 - pfM G) (pfQ G)
            change pfQ G * i + t0 = s.1 - pfM G at hdiv
            rw [Nat.mul_comm] at hdiv
            omega
          have hst_layer := pfleeger_stepAt_layer kY G hm_pos hi ht0 y.2
          rw [← hs_eq] at hst_layer
          rw [hst_layer] at hstep
          have hsim_s : (sim s).1 = pfM G + c (G.distinctVertices.getD i 0) * pfQ G + t0 := by
            simp only [sim, hs, ↓reduceDIte, i, t0]
          have hsim_ge : ¬ (sim s).1 < pfM G := by omega
          have hsim_div : ((sim s).1 - pfM G) / pfQ G = c (G.distinctVertices.getD i 0) := by
            have hsub : (sim s).1 - pfM G = c (G.distinctVertices.getD i 0) * pfQ G + t0 := by omega
            rw [hsub, rowMajor_div ht0]
          have hsim_mod : ((sim s).1 - pfM G) % pfQ G = t0 := by
            have hsub : (sim s).1 - pfM G = c (G.distinctVertices.getD i 0) * pfQ G + t0 := by omega
            rw [hsub, rowMajor_mod ht0]
          by_cases hy0 : y.1 = 0
          · simp only [hy0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
            have ht_ge : ¬ t.1 < pfM G := by omega
            have ht_div : (t.1 - pfM G) / pfQ G = i := by
              have hsub : t.1 - pfM G = i * pfQ G + (t0 + 1) % pfQ G := by omega
              rw [hsub, rowMajor_div (Nat.mod_lt (t0 + 1) hq_pos)]
            have ht_mod : (t.1 - pfM G) % pfQ G = (t0 + 1) % pfQ G := by
              have hsub : t.1 - pfM G = i * pfQ G + (t0 + 1) % pfQ G := by omega
              rw [hsub, rowMajor_mod (Nat.mod_lt (t0 + 1) hq_pos)]
            constructor
            · ext
              dsimp only [Mcol]; rw [dite_eq_right hsim_ge]
              simp only [hy0, ↓reduceIte, hsim_div, hsim_mod]
              dsimp only [sim]; rw [dite_eq_right ht_ge]
              simp only [ht_div, ht_mod]
            · ext
              dsimp only [Mcol]; rw [dite_eq_right hsim_ge]
              simp only [hy0, ↓reduceIte, hsim_mod, ← hstep.2]
          · by_cases hy1 : y.1 = 1
            · simp only [hy1, Nat.one_ne_zero, ↓reduceIte] at hstep
              by_cases htE : t0 < (graphOrderedEdges G).length
              · simp only [htE, ↓reduceIte] at hstep
                set e := (graphOrderedEdges G).getD t0 (0, 0) with he_def
                have he_mem : e ∈ graphOrderedEdges G := by
                  simp only [e, List.getD_eq_getElem _ _ htE]
                  exact List.getElem_mem htE
                have he_adj := (mem_graphOrderedEdges_iff G e.1 e.2).mp he_mem
                have hne_col :
                    c (G.distinctVertices.getD e.1 0) ≠ c (G.distinctVertices.getD e.2 0) := by
                  have h1 : G.distinctVertices.getD e.1 0 ∈ G.vertices := by
                    rw [← Graph.mem_distinctVertices, List.getD_eq_getElem _ _ (by omega)]
                    exact List.getElem_mem _
                  have h2 : G.distinctVertices.getD e.2 0 ∈ G.vertices := by
                    rw [← Graph.mem_distinctVertices, List.getD_eq_getElem _ _ he_adj.2.1]
                    exact List.getElem_mem _
                  exact hc_adj _ h1 _ h2 he_adj.2.2
                by_cases hie1 : i = e.1
                · simp only [hie1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
                  have ht_lt : t.1 < pfM G := by omega
                  constructor
                  · ext
                    dsimp only [Mcol]; rw [dite_eq_right hsim_ge]
                    simp only [hy1, Nat.one_ne_zero, ↓reduceIte]
                    dsimp only [sim]; rw [dite_eq_left ht_lt]
                    exact hstep.1
                  · ext
                    dsimp only [Mcol]; rw [dite_eq_right hsim_ge]
                    simp only [hy1, Nat.one_ne_zero, ↓reduceIte, hsim_div, hsim_mod, htE, hie1,
                      ← he_def]
                    exact hstep.2
                · by_cases hie2 : i = e.2
                  · rw [ite_eq_right hie1, ite_eq_left hie2] at hstep
                    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                    have ht_lt : t.1 < pfM G := by omega
                    have hne' : c (G.distinctVertices.getD e.2 0) ≠
                        c (G.distinctVertices.getD e.1 0) := hne_col.symm
                    constructor
                    · ext
                      dsimp only [Mcol]; rw [dite_eq_right hsim_ge]
                      simp only [hy1, Nat.one_ne_zero, ↓reduceIte]
                      dsimp only [sim]; rw [dite_eq_left ht_lt]
                      exact hstep.1
                    · ext
                      dsimp only [Mcol]; rw [dite_eq_right hsim_ge]
                      simp only [hy1, Nat.one_ne_zero, ↓reduceIte, hsim_div, hsim_mod, htE, hie2,
                        ← he_def, ite_eq_right hne']
                      exact hstep.2
                  · simp [hie1, hie2] at hstep
              · simp [htE] at hstep
            · simp [hy0, hy1] at hstep
      have hsim_eval : ∀ (w : List (Fin kY))
          (s t : Fin (threeColoringToISMealy kY G).machine.rows.length) (zs : List (Fin kZ)),
          ((threeColoringToISMealy kY G).machine.toISMealyMachine kY kZ hN).evalFrom s w =
              some (t, zs) →
            Mcol.evalDeltaFrom (sim s) w = sim t ∧ Mcol.evalLambdaFrom (sim s) w = zs := by
        intro w
        induction w with
        | nil =>
          intro s t zs h
          simp only [ISMealyMachine.evalFrom_nil, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl⟩
        | cons y w ih =>
          intro s t zs h
          simp only [ISMealyMachine.evalFrom_cons] at h
          cases hst :
              ((threeColoringToISMealy kY G).machine.toISMealyMachine kY kZ hN).step s y with
          | none => simp [hst] at h
          | some p =>
            rcases p with ⟨s', z⟩
            simp only [hst] at h
            cases hrec : ((threeColoringToISMealy kY G).machine.toISMealyMachine kY kZ
                hN).evalFrom s' w with
            | none => simp [hrec] at h
            | some q =>
              rcases q with ⟨t', zs'⟩
              simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨hd, hl⟩ := hsim_step s s' y z hst
              obtain ⟨ihd, ihl⟩ := ih s' t' zs' hrec
              exact ⟨by simp [MealyMachine.evalDeltaFrom_cons, hd, ihd],
                by simp [MealyMachine.evalLambdaFrom_cons, hd, hl, ihl]⟩
      refine ⟨hN, pfM G + 3 * pfQ G, Mcol, by omega, fun w t zs hev => ?_⟩
      have hinit_sim :
          sim ((threeColoringToISMealy kY G).machine.toISMealyMachine kY kZ hN).init =
            Mcol.init := by
        ext
        have h0 : ((threeColoringToISMealy kY G).machine.toISMealyMachine kY kZ hN).init.1 = 0 := by
          rw [FinISMealy.toISMealyMachine_init]; exact hinit0_val
        simp [sim, h0, hm_pos, Mcol]
      have := (hsim_eval w _ t zs hev).2
      rwa [hinit_sim] at this
    · -- Backward: `(pfM G + 3 * pfQ G)`-state implementation → 3-coloring via pigeonhole on layers
      rintro ⟨_, n, M, hn_le, himpl⟩
      rw [hbound] at hn_le
      let AN := (threeColoringToISMealy kY G).machine.toISMealyMachine kY kZ hN
      let y0 : Fin kY := ⟨0, by omega⟩
      let y1 : Fin kY := ⟨1, by omega⟩
      let wRoot (i : ℕ) : List (Fin kY) := List.replicate i y0
      let wLayer (i t : ℕ) : List (Fin kY) := List.replicate i y0 ++ [y1] ++ List.replicate t y0
      have hinit0 : AN.init = ⟨0, by rw [hlen]; omega⟩ := by
        ext; rw [FinISMealy.toISMealyMachine_init]; exact hinit0_val
      have hreach_root : ∀ (i : ℕ) (hi : i < pfM G),
          ∃ zs, AN.eval (wRoot i) = some (⟨i, by rw [hlen]; omega⟩, zs) := by
        intro i hi
        rcases pfleeger_root_zeros hkY hkZ G hm_pos i 0 hm_pos with ⟨zs, _, hev, _⟩
        have hmod : i % pfM G = i := Nat.mod_eq_of_lt hi
        refine ⟨zs, ?_⟩
        change AN.evalFrom AN.init (wRoot i) = _
        rw [hinit0]
        simpa [AN, wRoot, y0, hmod] using hev
      have hreach_layer : ∀ (i t : ℕ) (hi : i < pfM G) (ht : t < pfQ G),
          ∃ zs, AN.eval (wLayer i t) =
            some (⟨pfM G + i * pfQ G + t, by rw [hlen]; have := rowMajor_lt hi ht; omega⟩, zs) := by
        intro i t hi ht
        rcases hreach_root i hi with ⟨zs1, hev1⟩
        have hst1 : AN.step ⟨i, by rw [hlen]; omega⟩ y1 =
            some (⟨pfM G + i * pfQ G + 0, by rw [hlen]; have := rowMajor_lt hi hq_pos; omega⟩,
              ⟨0, by omega⟩) := by
          rw [FinISMealy.toISMealyMachine_step_eq_some_iff]
          have h1 := pfleeger_stepAt_root kY G hm_pos hi (by omega : 1 < kY)
          simpa only [Nat.one_ne_zero, ↓reduceIte, Nat.add_zero] using h1
        have hev12 : AN.eval (wRoot i ++ [y1]) =
            some (⟨pfM G + i * pfQ G + 0, by rw [hlen]; have := rowMajor_lt hi hq_pos; omega⟩,
              zs1 ++ [⟨0, by omega⟩]) :=
          isMealy_evalFrom_append AN AN.init ⟨i, by rw [hlen]; omega⟩ _ (wRoot i) [y1] zs1
            [⟨0, by omega⟩] hev1
            (by simp [ISMealyMachine.evalFrom_cons, ISMealyMachine.evalFrom_nil, hst1])
        rcases pfleeger_layer_zeros hkY hkZ G hm_pos t i 0 hi hq_pos with ⟨zs2, _, hev2, _⟩
        have hmod : t % pfQ G = t := Nat.mod_eq_of_lt ht
        refine ⟨zs1 ++ [⟨0, by omega⟩] ++ zs2, ?_⟩
        have happ := isMealy_evalFrom_append AN AN.init _ _ (wRoot i ++ [y1])
          (List.replicate t y0) _ zs2 hev12 hev2
        simpa [wLayer, wRoot, ISMealyMachine.eval_eq_evalFrom, hmod] using happ
      have hsep : ∀ (s₁ s₂ : Fin (threeColoringToISMealy kY G).machine.rows.length)
          (w₁ w₂ u : List (Fin kY)) (zs₁ zs₂ u₁ u₂ : List (Fin kZ))
          (t₁ t₂ : Fin (threeColoringToISMealy kY G).machine.rows.length),
          AN.eval w₁ = some (s₁, zs₁) → AN.eval w₂ = some (s₂, zs₂) →
          AN.evalFrom s₁ u = some (t₁, u₁) → AN.evalFrom s₂ u = some (t₂, u₂) →
          u₁ ≠ u₂ → M.evalDelta w₁ ≠ M.evalDelta w₂ := by
        intro s₁ s₂ w₁ w₂ u zs₁ zs₂ u₁ u₂ t₁ t₂ hw₁ hw₂ hu₁ hu₂ hne heq
        have hev1 := isMealy_evalFrom_append AN AN.init s₁ t₁ w₁ u zs₁ u₁ hw₁ hu₁
        have hev2 := isMealy_evalFrom_append AN AN.init s₂ t₂ w₂ u zs₂ u₂ hw₂ hu₂
        have hm1 := himpl w₁ s₁ zs₁ hw₁
        have hm2 := himpl w₂ s₂ zs₂ hw₂
        have hmu1 := himpl (w₁ ++ u) t₁ (zs₁ ++ u₁) hev1
        have hmu2 := himpl (w₂ ++ u) t₂ (zs₂ ++ u₂) hev2
        rw [MealyMachine.evalLambda_append] at hmu1 hmu2
        change M.evalLambda w₁ ++ M.evalLambdaFrom (M.evalDelta w₁) u = zs₁ ++ u₁ at hmu1
        change M.evalLambda w₂ ++ M.evalLambdaFrom (M.evalDelta w₂) u = zs₂ ++ u₂ at hmu2
        rw [hm1] at hmu1; rw [hm2] at hmu2
        have h1 : M.evalLambdaFrom (M.evalDelta w₁) u = u₁ := List.append_cancel_left hmu1
        have h2 : M.evalLambdaFrom (M.evalDelta w₂) u = u₂ := List.append_cancel_left hmu2
        rw [heq] at h1
        exact hne (h1.symm.trans h2)
      let φR : Fin (pfM G) → Fin n := fun i => M.evalDelta (wRoot i.1)
      let φL : Fin (pfQ G) → Fin (pfM G) → Fin n := fun t i => M.evalDelta (wLayer i.1 t.1)
      have hφR_inj : Function.Injective φR := by
        intro i j hij
        by_contra hne
        have hne_val : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
        let d := (pfM G - i.1) % pfM G
        rcases hreach_root i.1 i.2 with ⟨zs₁, hw₁⟩
        rcases hreach_root j.1 j.2 with ⟨zs₂, hw₂⟩
        rcases pfleeger_root_zeros hkY hkZ G hm_pos (d + 1) i.1 i.2 with ⟨u₁, hl₁, hu₁, hg₁⟩
        rcases pfleeger_root_zeros hkY hkZ G hm_pos (d + 1) j.1 j.2 with ⟨u₂, hl₂, hu₂, hg₂⟩
        have hdi : (i.1 + d) % pfM G = 0 := by
          dsimp only [d]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : i.1 + (pfM G - i.1) = pfM G := by omega
          rw [this, Nat.mod_self]
        have hdj : (j.1 + d) % pfM G ≠ 0 := by
          dsimp only [d]
          intro hzero
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hzero
          rcases Nat.dvd_of_mod_eq_zero hzero with ⟨k, hk⟩
          rcases k with _ | _ | k
          · simp at hk; omega
          · simp at hk; omega
          · have hlt2 : j.1 + (pfM G - i.1) < 2 * pfM G := by omega
            have hge2 : 2 * pfM G ≤ pfM G * (k + 1 + 1) := by nlinarith
            omega
        have hne_u : u₁ ≠ u₂ := by
          intro hu
          have h1 := hg₁ d (by omega)
          have h2 := hg₂ d (by omega)
          rw [ite_eq_left hdi] at h1
          rw [ite_eq_right hdj] at h2
          subst hu
          omega
        exact hsep _ _ _ _ _ _ _ _ _ _ _ hw₁ hw₂ hu₁ hu₂ hne_u hij
      have hφR_disj : ∀ (i j : Fin (pfM G)) (t : Fin (pfQ G)), φR i ≠ φL t j := by
        intro i j t heq
        let d := (pfM G - i.1) % pfM G
        rcases hreach_root i.1 i.2 with ⟨zs₁, hw₁⟩
        rcases hreach_layer j.1 t.1 j.2 t.2 with ⟨zs₂, hw₂⟩
        rcases pfleeger_root_zeros hkY hkZ G hm_pos (d + 1) i.1 i.2 with ⟨u₁, hl₁, hu₁, hg₁⟩
        rcases pfleeger_layer_zeros hkY hkZ G hm_pos (d + 1) j.1 t.1 j.2 t.2 with
          ⟨u₂, hl₂, hu₂, hg₂⟩
        have hdi : (i.1 + d) % pfM G = 0 := by
          dsimp only [d]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : i.1 + (pfM G - i.1) = pfM G := by omega
          rw [this, Nat.mod_self]
        have hne_u : u₁ ≠ u₂ := by
          intro hu
          have h1 := hg₁ d (by omega)
          have h2 := hg₂ d (by omega)
          rw [ite_eq_left hdi] at h1
          subst hu
          split_ifs at h2 <;> omega
        exact hsep _ _ _ _ _ _ _ _ _ _ _ hw₁ hw₂ hu₁ hu₂ hne_u heq
      have hφL_disj : ∀ (t₁ t₂ : Fin (pfQ G)) (i j : Fin (pfM G)), t₁ ≠ t₂ → φL t₁ i ≠ φL t₂ j := by
        intro t₁ t₂ i j hne heq
        have hne_val : t₁.1 ≠ t₂.1 := fun h => hne (Fin.ext h)
        let d := (pfQ G - t₁.1) % pfQ G
        rcases hreach_layer i.1 t₁.1 i.2 t₁.2 with ⟨zs₁, hw₁⟩
        rcases hreach_layer j.1 t₂.1 j.2 t₂.2 with ⟨zs₂, hw₂⟩
        rcases pfleeger_layer_zeros hkY hkZ G hm_pos (d + 1) i.1 t₁.1 i.2 t₁.2 with
          ⟨u₁, hl₁, hu₁, hg₁⟩
        rcases pfleeger_layer_zeros hkY hkZ G hm_pos (d + 1) j.1 t₂.1 j.2 t₂.2 with
          ⟨u₂, hl₂, hu₂, hg₂⟩
        have hdt1 : (t₁.1 + d) % pfQ G = 0 := by
          dsimp only [d]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : t₁.1 + (pfQ G - t₁.1) = pfQ G := by omega
          rw [this, Nat.mod_self]
        have hdt2 : (t₂.1 + d) % pfQ G ≠ 0 := by
          dsimp only [d]
          intro hzero
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hzero
          rcases Nat.dvd_of_mod_eq_zero hzero with ⟨k, hk⟩
          rcases k with _ | _ | k
          · simp at hk; omega
          · simp at hk; omega
          · have hlt2 : t₂.1 + (pfQ G - t₁.1) < 2 * pfQ G := by omega
            have hge2 : 2 * pfQ G ≤ pfQ G * (k + 1 + 1) := by nlinarith
            omega
        have hne_u : u₁ ≠ u₂ := by
          intro hu
          have h1 := hg₁ d (by omega)
          have h2 := hg₂ d (by omega)
          rw [ite_eq_left hdt1] at h1
          rw [ite_eq_right hdt2] at h2
          subst hu
          omega
        exact hsep _ _ _ _ _ _ _ _ _ _ _ hw₁ hw₂ hu₁ hu₂ hne_u heq
      let Rset : Finset (Fin n) := Finset.univ.image φR
      let Lset : Fin (pfQ G) → Finset (Fin n) := fun t => Finset.univ.image (φL t)
      have hRcard : Rset.card = pfM G := by
        rw [Finset.card_image_of_injective _ hφR_inj, Finset.card_univ, Fintype.card_fin]
      have hdisj_RL : Disjoint Rset (Finset.univ.biUnion Lset) := by
        rw [Finset.disjoint_left]
        intro x hxR hxL
        simp only [Rset, Finset.mem_image, Finset.mem_univ, true_and] at hxR
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Lset, Finset.mem_image] at hxL
        rcases hxR with ⟨i, rfl⟩
        rcases hxL with ⟨t, j, hj⟩
        exact hφR_disj i j t hj.symm
      have hdisj_LL : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (pfQ G))) Lset := by
        intro t₁ _ t₂ _ hne
        change Disjoint (Lset t₁) (Lset t₂)
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Lset, Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
        rcases hx1 with ⟨i, rfl⟩
        rcases hx2 with ⟨j, hj⟩
        exact hφL_disj t₁ t₂ i j hne hj.symm
      have hsum_le : pfM G + ∑ t : Fin (pfQ G), (Lset t).card ≤ pfM G + 3 * pfQ G := by
        calc pfM G + ∑ t : Fin (pfQ G), (Lset t).card
            = Rset.card + (Finset.univ.biUnion Lset).card := by
              rw [hRcard, Finset.card_biUnion hdisj_LL]
          _ = (Rset ∪ Finset.univ.biUnion Lset).card :=
              (Finset.card_union_of_disjoint hdisj_RL).symm
          _ ≤ Fintype.card (Fin n) := Finset.card_le_univ _
          _ = n := Fintype.card_fin n
          _ ≤ pfM G + 3 * pfQ G := hn_le
      have hex_layer : ∃ t₀ : Fin (pfQ G), (Lset t₀).card ≤ 3 := by
        by_contra hall
        push Not at hall
        have hge : ∑ t : Fin (pfQ G), 4 ≤ ∑ t : Fin (pfQ G), (Lset t).card :=
          Finset.sum_le_sum fun t _ => hall t
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hge
        omega
      rcases hex_layer with ⟨t₀, ht₀_card⟩
      have hadj_sep : ∀ (i j : Fin (pfM G)),
          G.toSimpleGraph.Adj (G.distinctVertices.getD i.1 0) (G.distinctVertices.getD j.1 0) →
            φL t₀ i ≠ φL t₀ j := by
        intro i j hadj
        have hij_ne : i.1 ≠ j.1 := by
          intro heq
          rw [heq] at hadj
          exact G.toSimpleGraph.ne_of_adj hadj rfl
        wlog hij_lt : i.1 < j.1 generalizing i j
        · exact (this j i hadj.symm hij_ne.symm (by omega)).symm
        have he_mem : (i.1, j.1) ∈ graphOrderedEdges G :=
          (mem_graphOrderedEdges_iff G i.1 j.1).mpr ⟨hij_lt, j.2, hadj⟩
        rw [List.mem_iff_getElem] at he_mem
        rcases he_mem with ⟨tE, htE, he_eq⟩
        have htE_q : tE < pfQ G := lt_of_lt_of_le htE (le_max_left _ 1)
        let d := (tE + pfQ G - t₀.1) % pfQ G
        have hrot : (t₀.1 + d) % pfQ G = tE := by
          dsimp only [d]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hsum : t₀.1 + (tE + pfQ G - t₀.1) = tE + pfQ G := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt htE_q]
        rcases hreach_layer i.1 t₀.1 i.2 t₀.2 with ⟨zs₁, hw₁⟩
        rcases hreach_layer j.1 t₀.1 j.2 t₀.2 with ⟨zs₂, hw₂⟩
        rcases pfleeger_layer_zeros hkY hkZ G hm_pos d i.1 t₀.1 i.2 t₀.2 with ⟨u₁, hl₁, hu₁, _⟩
        rcases pfleeger_layer_zeros hkY hkZ G hm_pos d j.1 t₀.1 j.2 t₀.2 with ⟨u₂, hl₂, hu₂, _⟩
        have heget : (graphOrderedEdges G).getD tE (0, 0) = (i.1, j.1) := by
          rw [List.getD_eq_getElem _ _ htE]; exact he_eq
        have hstep_i : AN.step ⟨pfM G + i.1 * pfQ G + tE, by
            rw [hlen]; have := rowMajor_lt i.2 htE_q; omega⟩ y1 =
            some (⟨0, by rw [hlen]; omega⟩, ⟨0, by omega⟩) := by
          rw [FinISMealy.toISMealyMachine_step_eq_some_iff]
          have h1 := pfleeger_stepAt_layer kY G hm_pos i.2 htE_q (by omega : 1 < kY)
          simpa only [Nat.one_ne_zero, ↓reduceIte, htE, heget] using h1
        have hstep_j : AN.step ⟨pfM G + j.1 * pfQ G + tE, by
            rw [hlen]; have := rowMajor_lt j.2 htE_q; omega⟩ y1 =
            some (⟨0, by rw [hlen]; omega⟩, ⟨1, by omega⟩) := by
          rw [FinISMealy.toISMealyMachine_step_eq_some_iff]
          have h1 := pfleeger_stepAt_layer kY G hm_pos j.2 htE_q (by omega : 1 < kY)
          have hjne : j.1 ≠ i.1 := by omega
          simpa only [Nat.one_ne_zero, ↓reduceIte, htE, heget, hjne] using h1
        have hu₁' : AN.evalFrom ⟨pfM G + i.1 * pfQ G + t₀.1, by
              rw [hlen]; have := rowMajor_lt i.2 t₀.2; omega⟩ (List.replicate d y0 ++ [y1]) =
            some (⟨0, by rw [hlen]; omega⟩, u₁ ++ [⟨0, by omega⟩]) := by
          have h1 : AN.evalFrom ⟨pfM G + i.1 * pfQ G + t₀.1, by
                rw [hlen]; have := rowMajor_lt i.2 t₀.2; omega⟩ (List.replicate d y0) =
              some (⟨pfM G + i.1 * pfQ G + tE, by
                rw [hlen]; have := rowMajor_lt i.2 htE_q; omega⟩, u₁) := by
            simpa [hrot] using hu₁
          exact isMealy_evalFrom_append AN _ _ _ _ [y1] _ [⟨0, by omega⟩] h1
            (by simp [ISMealyMachine.evalFrom_cons, ISMealyMachine.evalFrom_nil, hstep_i])
        have hu₂' : AN.evalFrom ⟨pfM G + j.1 * pfQ G + t₀.1, by
              rw [hlen]; have := rowMajor_lt j.2 t₀.2; omega⟩ (List.replicate d y0 ++ [y1]) =
            some (⟨0, by rw [hlen]; omega⟩, u₂ ++ [⟨1, by omega⟩]) := by
          have h2 : AN.evalFrom ⟨pfM G + j.1 * pfQ G + t₀.1, by
                rw [hlen]; have := rowMajor_lt j.2 t₀.2; omega⟩ (List.replicate d y0) =
              some (⟨pfM G + j.1 * pfQ G + tE, by
                rw [hlen]; have := rowMajor_lt j.2 htE_q; omega⟩, u₂) := by
            simpa [hrot] using hu₂
          exact isMealy_evalFrom_append AN _ _ _ _ [y1] _ [⟨1, by omega⟩] h2
            (by simp [ISMealyMachine.evalFrom_cons, ISMealyMachine.evalFrom_nil, hstep_j])
        have hne_out : u₁ ++ [⟨0, by omega⟩] ≠ u₂ ++ [⟨1, by omega⟩] := by
          intro h
          have hlast := (List.append_inj h (by omega)).2
          have h01 : (⟨0, by omega⟩ : Fin kZ) = ⟨1, by omega⟩ := (List.cons.inj hlast).1
          have h01_val : (0 : ℕ) = 1 := congrArg Fin.val h01
          omega
        exact hsep _ _ _ _ _ _ _ _ _ _ _ hw₁ hw₂ hu₁' hu₂' hne_out
      let eCol : {x // x ∈ Lset t₀} ≃ Fin (Lset t₀).card :=
        Fintype.equivFinOfCardEq (Fintype.card_coe (Lset t₀))
      rw [mem_KColoring_iff]
      refine ⟨fun v => if hv : v ∈ G.vertices then
          let i := G.vertexEquiv.symm ⟨v, hv⟩
          (eCol ⟨φL t₀ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩).1
        else 0, ?_, ?_⟩
      · intro v hv
        simp only [hv, ↓reduceDIte]
        exact lt_of_lt_of_le (eCol _).2 ht₀_card
      · intro u hu v hv hadj heq
        simp only [hu, hv, ↓reduceDIte] at heq
        have hval := eCol.injective (Fin.ext heq)
        have hφeq : φL t₀ (G.vertexEquiv.symm ⟨u, hu⟩) = φL t₀ (G.vertexEquiv.symm ⟨v, hv⟩) :=
          congrArg Subtype.val hval
        have hu_eq : G.distinctVertices.getD (G.vertexEquiv.symm ⟨u, hu⟩).1 0 = u := by
          have := G.vertexEquiv_apply (G.vertexEquiv.symm ⟨u, hu⟩)
          simpa using this.symm
        have hv_eq : G.distinctVertices.getD (G.vertexEquiv.symm ⟨v, hv⟩).1 0 = v := by
          have := G.vertexEquiv_apply (G.vertexEquiv.symm ⟨v, hv⟩)
          simpa using this.symm
        rw [← hu_eq, ← hv_eq] at hadj
        exact hadj_sep _ _ hadj hφeq

/-! ### Polynomial-time computability and NP-completeness of `ISMealyNImplementable` -/

/-- `graphOrderedEdges` is computable in polynomial time. -/
@[fun_prop]
private theorem computableInPolyTime_graphOrderedEdges :
    ComputableInPolyTime graphOrderedEdges encGraph (encList (encPair encUnary encUnary)) := by
  unfold graphOrderedEdges
  have hV : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hm : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp hV
  refine flatMapWithInput (range.comp hm) ?_
  let enc1 := encPair encGraph encUnary
  have hG1 : ComputableInPolyTime (fun p : Graph × ℕ => p.1) enc1 encGraph := fst _ _
  have hi1 : ComputableInPolyTime (fun p : Graph × ℕ => p.2) enc1 encUnary := snd _ _
  have hfilt : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        (List.range p.1.distinctVertices.length).filter fun j =>
          decide (p.2 < j) &&
            p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD j 0))
      enc1 (encList encUnary) := by
    refine filterWithInput (range.comp (hm.comp hG1)) ?_
    let enc2 := encPair enc1 encUnary
    have hG2 := hG1.comp (fst enc1 encUnary)
    have hi2 := hi1.comp (fst enc1 encUnary)
    have hj2 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2) enc2 encUnary := snd _ _
    have hV2 := hV.comp hG2
    exact bool_and' (unary_lt' hi2 hj2)
      (Graph.computableInPolyTime_adjBool_comp hG2
        (listGetDWithInput hV2 hi2 0) (listGetDWithInput hV2 hj2 0))
  refine mapWithInput hfilt ?_
  exact (hi1.comp (fst enc1 encUnary)).prod (snd enc1 encUnary)

/-- `threeColoringToISMealy kY` is computable in polynomial time for every fixed `kY`. -/
@[fun_prop]
theorem computableInPolyTime_threeColoringToISMealy (kY : ℕ) :
    ComputableInPolyTime (threeColoringToISMealy kY) encGraph encISMealyInstance := by
  unfold threeColoringToISMealy
  have hV := Graph.computableInPolyTime_distinctVertices
  have hm : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp hV
  have hE := computableInPolyTime_graphOrderedEdges
  have hq : ComputableInPolyTime (fun G : Graph => max (graphOrderedEdges G).length 1)
      encGraph encUnary :=
    unary_max.comp (((length_list _).comp hE).prod (const 1))
  let encOpt := encOption (encPair encUnary encUnary)
  have hrootRows : ComputableInPolyTime
      (fun G : Graph =>
        (List.range G.distinctVertices.length).map fun i =>
          pfleegerRootRow kY G.distinctVertices.length (max (graphOrderedEdges G).length 1) i)
      encGraph (encList (encList encOpt)) := by
    refine mapWithInput (range.comp hm) ?_
    unfold pfleegerRootRow
    refine mapWithInput (const (encOut := encList encUnary) (List.range kY)) ?_
    let enc1 := encPair encGraph encUnary
    let enc2 := encPair enc1 encUnary
    have hG2 : ComputableInPolyTime (fun r : (Graph × ℕ) × ℕ => r.1.1) enc2 encGraph :=
      (fst encGraph encUnary).comp (fst enc1 encUnary)
    have hi2 : ComputableInPolyTime (fun r : (Graph × ℕ) × ℕ => r.1.2) enc2 encUnary :=
      (snd encGraph encUnary).comp (fst enc1 encUnary)
    have hy2 : ComputableInPolyTime (fun r : (Graph × ℕ) × ℕ => r.2) enc2 encUnary := snd _ _
    have hm2 := hm.comp hG2
    have hq2 := hq.comp hG2
    have hb0 := (optionSome (encPair encUnary encUnary)).comp
      ((unary_mod' (unary_add' hi2 (const 1)) hm2).prod
        (ite' (unary_beq hi2 (const 0)) (const 2) (const 0)))
    have hb1 := (optionSome (encPair encUnary encUnary)).comp
      ((unary_add' hm2 (unary_mul' hi2 hq2)).prod (const 0))
    exact ite' (unary_beq hy2 (const 0)) hb0
      (ite' (unary_beq hy2 (const 1)) hb1 (const (encOut := encOpt) none))
  have hlayerRows : ComputableInPolyTime
      (fun G : Graph =>
        gridMap2 G.distinctVertices.length (max (graphOrderedEdges G).length 1) fun i t =>
          pfleegerLayerRow kY G.distinctVertices.length (max (graphOrderedEdges G).length 1)
            (graphOrderedEdges G) i t)
      encGraph (encList (encList encOpt)) := by
    simp_rw [gridMap2_eq_flatMap]
    refine flatMapWithInput (range.comp hm) ?_
    let enc1 := encPair encGraph encUnary
    refine mapWithInput (range.comp (hq.comp (fst encGraph encUnary))) ?_
    let enc2 := encPair enc1 encUnary
    unfold pfleegerLayerRow
    refine mapWithInput (const (encOut := encList encUnary) (List.range kY)) ?_
    let enc3 := encPair enc2 encUnary
    have hG3 : ComputableInPolyTime (fun r : ((Graph × ℕ) × ℕ) × ℕ => r.1.1.1) enc3 encGraph :=
      (fst encGraph encUnary).comp ((fst enc1 encUnary).comp (fst enc2 encUnary))
    have hi3 : ComputableInPolyTime (fun r : ((Graph × ℕ) × ℕ) × ℕ => r.1.1.2) enc3 encUnary :=
      (snd encGraph encUnary).comp ((fst enc1 encUnary).comp (fst enc2 encUnary))
    have ht3 : ComputableInPolyTime (fun r : ((Graph × ℕ) × ℕ) × ℕ => r.1.2) enc3 encUnary :=
      (snd enc1 encUnary).comp (fst enc2 encUnary)
    have hy3 : ComputableInPolyTime (fun r : ((Graph × ℕ) × ℕ) × ℕ => r.2) enc3 encUnary :=
      snd _ _
    have hm3 := hm.comp hG3
    have hq3 := hq.comp hG3
    have hE3 := hE.comp hG3
    have hb0 := (optionSome (encPair encUnary encUnary)).comp
      ((unary_add' (unary_add' hm3 (unary_mul' hi3 hq3))
        (unary_mod' (unary_add' ht3 (const 1)) hq3)).prod
        (ite' (unary_beq ht3 (const 0)) (const 1) (const 0)))
    have he3 := listGetDWithInput hE3 ht3 (0, 0)
    have hb1_inner := ite' (unary_beq hi3 he3.fst') (const (encOut := encOpt) (some (0, 0)))
      (ite' (unary_beq hi3 he3.snd') (const (encOut := encOpt) (some (0, 1)))
        (const (encOut := encOpt) none))
    have hb1 := ite' (unary_lt' ht3 ((length_list _).comp hE3)) hb1_inner
      (const (encOut := encOpt) none)
    exact ite' (unary_beq hy3 (const 0)) hb0
      (ite' (unary_beq hy3 (const 1)) hb1 (const (encOut := encOpt) none))
  have hmain : ComputableInPolyTime
      (fun G : Graph =>
        ({ machine :=
            { init := 0
              rows := ((List.range G.distinctVertices.length).map fun i =>
                  pfleegerRootRow kY G.distinctVertices.length
                    (max (graphOrderedEdges G).length 1) i) ++
                gridMap2 G.distinctVertices.length (max (graphOrderedEdges G).length 1) fun i t =>
                  pfleegerLayerRow kY G.distinctVertices.length
                    (max (graphOrderedEdges G).length 1) (graphOrderedEdges G) i t }
           bound := G.distinctVertices.length + 3 * max (graphOrderedEdges G).length 1 } :
          ISMealyInstance))
      encGraph encISMealyInstance :=
    encISMealyInstance_mk_polyTime
      (encFinISMealy_mk_polyTime (const 0)
        ((listAppend _).comp (hrootRows.prod hlayerRows)))
      (unary_to_binary.comp (unary_add' hm (unary_mul' (const 3) hq)))
  exact ite' (unary_beq hm (const 0)) (const _) hmain

/-- Polynomial-time many-one reduction from `ThreeColoring` to `ISMealyNImplementable kY kZ`
for any fixed `2 ≤ kY` and `3 ≤ kZ`. -/
theorem polyTimeReducible_threeColoring_isMealy {kY kZ : ℕ} (hkY : 2 ≤ kY) (hkZ : 3 ≤ kZ) :
    PolyTimeReducible encGraph encISMealyInstance ThreeColoring (ISMealyNImplementable kY kZ) :=
  ⟨threeColoringToISMealy kY, computableInPolyTime_threeColoringToISMealy kY,
    threeColoringToISMealy_mem_iff hkY hkZ⟩

/-- **Pfleeger (1973)** (`main.tex`, Section 2): deciding whether an IS Mealy machine is
`n`-implementable is NP-hard over every fixed alphabet pair `Fin kY`, `Fin kZ` with
`2 ≤ kY` and `3 ≤ kZ`. -/
theorem isMealyNImplementable_npHard {kY kZ : ℕ} (hkY : 2 ≤ kY) (hkZ : 3 ≤ kZ) :
    NPHard encISMealyInstance (ISMealyNImplementable kY kZ) :=
  ThreeColoring_npHard.trans (polyTimeReducible_threeColoring_isMealy hkY hkZ)

/-- **Pfleeger (1973)** (`main.tex`, Section 2): deciding whether an IS Mealy machine is
`n`-implementable is NP-complete over every fixed alphabet pair `Fin kY`, `Fin kZ` with
`2 ≤ kY` and `3 ≤ kZ`. -/
theorem isMealyNImplementable_npComplete {kY kZ : ℕ} (hkY : 2 ≤ kY) (hkZ : 3 ≤ kZ) :
    NPComplete encISMealyInstance (ISMealyNImplementable kY kZ) :=
  ⟨isMealyNImplementable_mem_NP kY kZ, isMealyNImplementable_npHard hkY hkZ⟩

end Papers.arxiv_2105_10292
