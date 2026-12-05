module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Farhadi, Alejandro Toriello, Prasad
   Tetali, "The Traveling Firefighter Problem", arXiv:2107.10454,
   https://arxiv.org/abs/2107.10454. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10454.EuclideanSubdiv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase-0 Exact 4-Connected Grid-Walk Subdivision (`main.tex:507-510`)

This module implements exact 4-connected atomic subdivision of grid walks (`subdivideGridSeg`,
`subdivideGridWalk`) and proves exact crossing-event and shift-equivariance identities
(`subdivideGridWalk_spec`, `gridWalkVertEvents_shift`, `gridWalkHorizEvents_shift`) used by
`EuclideanStructure.lean`.
-/

public section

namespace Papers.arxiv_2107_10454

open scoped BigOperators

/-! ### Phase 0: Exact 4-Connected Grid-Segment & Grid-Walk Subdivision -/

section GridSubdivision

private def coordStep (x₁ x₂ i : ℕ) : ℕ :=
  if x₁ ≤ x₂ then x₁ + i else x₁ - i

/-- Absolute integer coordinate distance `|x₁ - x₂|`. -/
def coordDist (x₁ x₂ : ℕ) : ℕ :=
  if x₁ ≤ x₂ then x₂ - x₁ else x₁ - x₂

private theorem coordStep_lt {N : ℕ} {x₁ x₂ : Fin N} {i : ℕ}
    (hi : i ≤ coordDist x₁.val x₂.val) : coordStep x₁.val x₂.val i < N := by
  unfold coordDist at hi; unfold coordStep
  split_ifs at hi ⊢ <;> omega

private theorem coordStep_zero (x₁ x₂ : ℕ) : coordStep x₁ x₂ 0 = x₁ := by
  unfold coordStep; split_ifs <;> omega

private theorem coordStep_dist (x₁ x₂ : ℕ) : coordStep x₁ x₂ (coordDist x₁ x₂) = x₂ := by
  unfold coordStep coordDist; split_ifs <;> omega

private theorem coordStep_adj (x₁ x₂ i : ℕ) (hi : i < coordDist x₁ x₂) :
    coordStep x₁ x₂ i + 1 = coordStep x₁ x₂ (i + 1) ∨
    coordStep x₁ x₂ (i + 1) + 1 = coordStep x₁ x₂ i := by
  unfold coordDist at hi; unfold coordStep
  split_ifs at hi ⊢ <;> omega

private theorem coordStep_shift (x₁ x₂ i a : ℕ) (hi : i ≤ coordDist x₁ x₂) :
    coordStep (x₁ + a) (x₂ + a) i = coordStep x₁ x₂ i + a := by
  unfold coordDist at hi; unfold coordStep
  split_ifs at hi ⊢ <;> omega

private theorem coordDist_shift (x₁ x₂ a : ℕ) :
    coordDist (x₁ + a) (x₂ + a) = coordDist x₁ x₂ := by
  unfold coordDist; split_ifs <;> omega

private def inTimeWindow (d i : ℕ) (t : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧
  (0 < i → ((i : ℝ) - 1 / 2) / (d : ℝ) ≤ t) ∧
  (i < d → t ≤ ((i : ℝ) + 1 / 2) / (d : ℝ))

private theorem coord_mem_of_inTimeWindow (x₁ x₂ i : ℕ) (hi : i ≤ coordDist x₁ x₂)
    {t : ℝ} (ht : inTimeWindow (coordDist x₁ x₂) i t) :
    (coordStep x₁ x₂ i : ℝ) - 1 / 2 ≤ (1 - t) * (x₁ : ℝ) + t * (x₂ : ℝ) ∧
    (1 - t) * (x₁ : ℝ) + t * (x₂ : ℝ) ≤ (coordStep x₁ x₂ i : ℝ) + 1 / 2 := by
  rcases ht with ⟨ht0, ht1, hlo, hhi⟩
  set d := coordDist x₁ x₂
  by_cases hd0 : d = 0
  · have hEq : x₁ = x₂ := by
      have hd_def : d = coordDist x₁ x₂ := rfl
      rw [hd_def] at hd0; unfold coordDist at hd0; split_ifs at hd0 <;> omega
    have hi0 : i = 0 := by omega
    subst hEq; subst hi0
    rw [coordStep_zero]
    constructor <;> linarith
  · have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hlow : (i : ℝ) - 1 / 2 ≤ t * (d : ℝ) := by
      by_cases hi0 : i = 0
      · subst hi0; simp only [Nat.cast_zero]; nlinarith
      · have h1 := hlo (by omega)
        have := (div_le_iff₀ hd_pos).mp h1
        linarith
    have hhigh : t * (d : ℝ) ≤ (i : ℝ) + 1 / 2 := by
      by_cases hid : i < d
      · have h1 := hhi hid
        have := (le_div_iff₀ hd_pos).mp h1
        linarith
      · have hieq : i = d := by omega
        subst hieq
        nlinarith
    unfold coordStep
    by_cases hle : x₁ ≤ x₂
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      have hd_eq : (d : ℝ) = (x₂ : ℝ) - (x₁ : ℝ) := by
        have : d = x₂ - x₁ := by
          dsimp only [d]; unfold coordDist; exact ite_eq_left_iff.mpr fun h ↦ absurd hle h
        rw [this, Nat.cast_sub hle]
      push_cast
      constructor <;> nlinarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
      have hge : x₂ ≤ x₁ := by omega
      have hile : i ≤ x₁ := by
        have : d = x₁ - x₂ := by
          dsimp only [d]; unfold coordDist; exact ite_eq_right_iff.mpr fun h ↦ absurd h hle
        omega
      have hd_eq : (d : ℝ) = (x₁ : ℝ) - (x₂ : ℝ) := by
        have : d = x₁ - x₂ := by
          dsimp only [d]; unfold coordDist; exact ite_eq_right_iff.mpr fun h ↦ absurd h hle
        rw [this, Nat.cast_sub hge]
      rw [Nat.cast_sub hile]
      constructor <;> nlinarith

/-- Linear interpolation point `(1 - t) * (x₁, y₁) + t * (x₂, y₂)` between two grid centers. -/
noncomputable def gridSegPt (x₁ y₁ x₂ y₂ : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mkPt ((1 - t) * (x₁ : ℝ) + t * (x₂ : ℝ)) ((1 - t) * (y₁ : ℝ) + t * (y₂ : ℝ))

theorem dist_gridSegPt {x₁ y₁ x₂ y₂ : ℕ} {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    dist (gridSegPt x₁ y₁ x₂ y₂ t₁) (gridSegPt x₁ y₁ x₂ y₂ t₂) =
      (t₂ - t₁) * dist (mkPt (x₁ : ℝ) (y₁ : ℝ)) (mkPt (x₂ : ℝ) (y₂ : ℝ)) := by
  rw [dist_eq_sqrt, dist_eq_sqrt]
  have hsq : (ptX (gridSegPt x₁ y₁ x₂ y₂ t₁) - ptX (gridSegPt x₁ y₁ x₂ y₂ t₂)) ^ 2 +
      (ptY (gridSegPt x₁ y₁ x₂ y₂ t₁) - ptY (gridSegPt x₁ y₁ x₂ y₂ t₂)) ^ 2 =
      (t₂ - t₁) ^ 2 * ((ptX (mkPt (x₁ : ℝ) (y₁ : ℝ)) - ptX (mkPt (x₂ : ℝ) (y₂ : ℝ))) ^ 2 +
        (ptY (mkPt (x₁ : ℝ) (y₁ : ℝ)) - ptY (mkPt (x₂ : ℝ) (y₂ : ℝ))) ^ 2) := by
    simp only [gridSegPt, ptX_mkPt, ptY_mkPt]; ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]

private theorem inLeafCell_gridSegPt {D : ℕ} {x₁ y₁ x₂ y₂ : Fin (2 ^ D)}
    {iv ih : ℕ} (hiv : iv ≤ coordDist x₁.val x₂.val) (hih : ih ≤ coordDist y₁.val y₂.val)
    {t : ℝ} (htx : inTimeWindow (coordDist x₁.val x₂.val) iv t)
    (hty : inTimeWindow (coordDist y₁.val y₂.val) ih t) :
    inLeafCell D ⟨coordStep x₁.val x₂.val iv, coordStep_lt hiv⟩
      ⟨coordStep y₁.val y₂.val ih, coordStep_lt hih⟩
      (gridSegPt x₁.val y₁.val x₂.val y₂.val t) := by
  rw [inLeafCell_iff]
  have hx := coord_mem_of_inTimeWindow x₁.val x₂.val iv hiv htx
  have hy := coord_mem_of_inTimeWindow y₁.val y₂.val ih hih hty
  simp only [gridSegPt, ptX_mkPt, ptY_mkPt]
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

/-- Recursive Phase-0 grid-segment subdivision emitting 4-connected `AtomicStep D` steps along
`(x₁, y₁) → (x₂, y₂)` starting from `(iv, ih, t)`. -/
private noncomputable def subdivideGridSegAux {D : ℕ} (x₁ y₁ x₂ y₂ : Fin (2 ^ D)) :
    ∀ (rem iv ih : ℕ), (coordDist x₁.val x₂.val - iv) + (coordDist y₁.val y₂.val - ih) = rem →
      iv ≤ coordDist x₁.val x₂.val → ih ≤ coordDist y₁.val y₂.val →
      ∀ (t : ℝ), inTimeWindow (coordDist x₁.val x₂.val) iv t →
      inTimeWindow (coordDist y₁.val y₂.val) ih t →
      List (AtomicStep D)
  | 0, iv, ih, hrem, hiv, hih, t, htx, hty =>
    have hiv_eq : iv = coordDist x₁.val x₂.val := by omega
    have hih_eq : ih = coordDist y₁.val y₂.val := by omega
    let cx : Fin (2 ^ D) := ⟨coordStep x₁.val x₂.val iv, coordStep_lt hiv⟩
    let cy : Fin (2 ^ D) := ⟨coordStep y₁.val y₂.val ih, coordStep_lt hih⟩
    have h1x : inTimeWindow (coordDist x₁.val x₂.val) iv 1 :=
      ⟨by norm_num, le_rfl, fun h0 ↦ by
        have hd_pos : (0 : ℝ) < (coordDist x₁.val x₂.val : ℝ) := by
          have : 0 < coordDist x₁.val x₂.val := by omega
          positivity
        rw [div_le_one hd_pos]
        have : (iv : ℝ) = (coordDist x₁.val x₂.val : ℝ) := by exact_mod_cast hiv_eq
        linarith,
        fun hlt ↦ by omega⟩
    have h1y : inTimeWindow (coordDist y₁.val y₂.val) ih 1 :=
      ⟨by norm_num, le_rfl, fun h0 ↦ by
        have hd_pos : (0 : ℝ) < (coordDist y₁.val y₂.val : ℝ) := by
          have : 0 < coordDist y₁.val y₂.val := by omega
          positivity
        rw [div_le_one hd_pos]
        have : (ih : ℝ) = (coordDist y₁.val y₂.val : ℝ) := by exact_mod_cast hih_eq
        linarith,
        fun hlt ↦ by omega⟩
    [⟨cx, cy, gridSegPt x₁.val y₁.val x₂.val y₂.val t, gridSegPt x₁.val y₁.val x₂.val y₂.val 1,
      inLeafCell_gridSegPt hiv hih htx hty, inLeafCell_gridSegPt hiv hih h1x h1y⟩]
  | rem + 1, iv, ih, hrem, hiv, hih, t, htx, hty =>
    let dx := coordDist x₁.val x₂.val
    let dy := coordDist y₁.val y₂.val
    let nextV : ℝ := ((iv : ℝ) + 1 / 2) / (dx : ℝ)
    let nextH : ℝ := ((ih : ℝ) + 1 / 2) / (dy : ℝ)
    let cx : Fin (2 ^ D) := ⟨coordStep x₁.val x₂.val iv, coordStep_lt hiv⟩
    let cy : Fin (2 ^ D) := ⟨coordStep y₁.val y₂.val ih, coordStep_lt hih⟩
    if hcond : iv < dx ∧ (ih = dy ∨ nextV ≤ nextH) then
      have hdx_pos : (0 : ℝ) < (dx : ℝ) := by
        have : 0 < dx := by omega
        positivity
      have hnv0 : 0 ≤ nextV := by dsimp only [nextV]; positivity
      have hnv1 : nextV ≤ 1 := by
        dsimp only [nextV]; rw [div_le_one hdx_pos]
        have : (iv : ℝ) + 1 ≤ (dx : ℝ) := by exact_mod_cast hcond.1
        linarith
      have ht_le_nv : t ≤ nextV := htx.2.2.2 hcond.1
      have hnv_x : inTimeWindow dx iv nextV :=
        ⟨hnv0, hnv1, fun h0 ↦ (htx.2.2.1 h0).trans ht_le_nv, fun _ ↦ le_rfl⟩
      have hnv_y : inTimeWindow dy ih nextV :=
        ⟨hnv0, hnv1, fun h0 ↦ (hty.2.2.1 h0).trans ht_le_nv, fun hlt ↦
          hcond.2.resolve_left (by omega)⟩
      have hnv_x' : inTimeWindow dx (iv + 1) nextV :=
        ⟨hnv0, hnv1, fun _ ↦ by
          dsimp only [nextV]; push_cast; ring_nf; exact le_rfl,
          fun _ ↦ by
            dsimp only [nextV]; push_cast
            exact div_le_div_of_nonneg_right (by linarith) hdx_pos.le⟩
      ⟨cx, cy, gridSegPt x₁.val y₁.val x₂.val y₂.val t, gridSegPt x₁.val y₁.val x₂.val y₂.val nextV,
        inLeafCell_gridSegPt hiv hih htx hty, inLeafCell_gridSegPt hiv hih hnv_x hnv_y⟩ ::
      subdivideGridSegAux x₁ y₁ x₂ y₂ rem (iv + 1) ih (by omega) (by omega) hih nextV hnv_x' hnv_y
    else
      have hih_lt : ih < dy := by
        by_contra hge
        have hEq : ih = dy := by omega
        have hiv_lt : iv < dx := by omega
        exact hcond ⟨hiv_lt, Or.inl hEq⟩
      have hdy_pos : (0 : ℝ) < (dy : ℝ) := by
        have : 0 < dy := by omega
        positivity
      have hnh0 : 0 ≤ nextH := by dsimp only [nextH]; positivity
      have hnh1 : nextH ≤ 1 := by
        dsimp only [nextH]; rw [div_le_one hdy_pos]
        have : (ih : ℝ) + 1 ≤ (dy : ℝ) := by exact_mod_cast hih_lt
        linarith
      have ht_le_nh : t ≤ nextH := hty.2.2.2 hih_lt
      have hnh_y : inTimeWindow dy ih nextH :=
        ⟨hnh0, hnh1, fun h0 ↦ (hty.2.2.1 h0).trans ht_le_nh, fun _ ↦ le_rfl⟩
      have hnh_x : inTimeWindow dx iv nextH :=
        ⟨hnh0, hnh1, fun h0 ↦ (htx.2.2.1 h0).trans ht_le_nh, fun hlt ↦ by
          have hnotle : ¬ (ih = dy ∨ nextV ≤ nextH) := fun h ↦ hcond ⟨hlt, h⟩
          push Not at hnotle
          exact hnotle.2.le⟩
      have hnh_y' : inTimeWindow dy (ih + 1) nextH :=
        ⟨hnh0, hnh1, fun _ ↦ by
          dsimp only [nextH]; push_cast; ring_nf; exact le_rfl,
          fun _ ↦ by
            dsimp only [nextH]; push_cast
            exact div_le_div_of_nonneg_right (by linarith) hdy_pos.le⟩
      ⟨cx, cy, gridSegPt x₁.val y₁.val x₂.val y₂.val t, gridSegPt x₁.val y₁.val x₂.val y₂.val nextH,
        inLeafCell_gridSegPt hiv hih htx hty, inLeafCell_gridSegPt hiv hih hnh_x hnh_y⟩ ::
      subdivideGridSegAux x₁ y₁ x₂ y₂ rem iv (ih + 1) (by omega) hiv (by omega) nextH hnh_x hnh_y'

/-- Vertical crossing line index for the `j`-th vertical crossing between `x₁` and `x₂`. -/
def vertCrossLine (x₁ x₂ j : ℕ) : ℕ :=
  if x₁ ≤ x₂ then x₁ + j + 1 else x₁ - j

/-- Exact `y`-coordinate of the `j`-th vertical crossing along `(x₁, y₁) → (x₂, y₂)`. -/
noncomputable def vertCrossY (x₁ y₁ x₂ y₂ j : ℕ) : ℝ :=
  let t : ℝ := ((j : ℝ) + 1 / 2) / (coordDist x₁ x₂ : ℝ)
  (1 - t) * (y₁ : ℝ) + t * (y₂ : ℝ)

/-- Exact `x`-coordinate of the `j`-th horizontal crossing along `(x₁, y₁) → (x₂, y₂)`. -/
noncomputable def horizCrossX (x₁ y₁ x₂ y₂ j : ℕ) : ℝ :=
  let t : ℝ := ((j : ℝ) + 1 / 2) / (coordDist y₁ y₂ : ℝ)
  (1 - t) * (x₁ : ℝ) + t * (x₂ : ℝ)

theorem vertCrossLine_shift (x₁ x₂ j a : ℕ) (hj : j < coordDist x₁ x₂) :
    vertCrossLine (x₁ + a) (x₂ + a) j = vertCrossLine x₁ x₂ j + a := by
  unfold coordDist at hj; unfold vertCrossLine
  split_ifs at hj ⊢ <;> omega

theorem vertCrossY_shift (x₁ y₁ x₂ y₂ j a b : ℕ) :
    vertCrossY (x₁ + a) (y₁ + b) (x₂ + a) (y₂ + b) j = vertCrossY x₁ y₁ x₂ y₂ j + (b : ℝ) := by
  unfold vertCrossY
  rw [coordDist_shift]
  push_cast
  ring

theorem horizCrossX_shift (x₁ y₁ x₂ y₂ j a b : ℕ) :
    horizCrossX (x₁ + a) (y₁ + b) (x₂ + a) (y₂ + b) j = horizCrossX x₁ y₁ x₂ y₂ j + (a : ℝ) := by
  unfold horizCrossX
  rw [coordDist_shift]
  push_cast
  ring


private theorem subdivideGridSegAux_spec {D : ℕ} (x₁ y₁ x₂ y₂ : Fin (2 ^ D)) :
    ∀ (rem iv ih : ℕ) (hrem : (coordDist x₁.val x₂.val - iv) + (coordDist y₁.val y₂.val - ih) = rem)
      (hiv : iv ≤ coordDist x₁.val x₂.val) (hih : ih ≤ coordDist y₁.val y₂.val)
      (t : ℝ) (htx : inTimeWindow (coordDist x₁.val x₂.val) iv t)
      (hty : inTimeWindow (coordDist y₁.val y₂.val) ih t),
      let W := subdivideGridSegAux x₁ y₁ x₂ y₂ rem iv ih hrem hiv hih t htx hty
      ValidAtomicWalk W ∧
      (∀ hne : W ≠ [], (W.head hne).cx.val = coordStep x₁.val x₂.val iv ∧
        (W.head hne).cy.val = coordStep y₁.val y₂.val ih ∧
        (W.head hne).p = gridSegPt x₁.val y₁.val x₂.val y₂.val t) ∧
      (∀ hne : W ≠ [], (W.getLast hne).cx = x₂ ∧ (W.getLast hne).cy = y₂ ∧
        (W.getLast hne).q = leafCenter x₂ y₂) ∧
      walkAtomicLen W = (1 - t) * dist (leafCenter x₁ y₁) (leafCenter x₂ y₂) ∧
      vertCrossList W = ((List.range (coordDist x₁.val x₂.val - iv)).map fun k ↦
        (vertCrossLine x₁.val x₂.val (iv + k), vertCrossY x₁.val y₁.val x₂.val y₂.val (iv + k))) ∧
      horizCrossList W = ((List.range (coordDist y₁.val y₂.val - ih)).map fun k ↦
        (vertCrossLine y₁.val y₂.val (ih + k),
          horizCrossX x₁.val y₁.val x₂.val y₂.val (ih + k))) := by
  intro rem
  induction rem with
  | zero =>
    intro iv ih hrem hiv hih t htx hty
    have hiv_eq : iv = coordDist x₁.val x₂.val := by omega
    have hih_eq : ih = coordDist y₁.val y₂.val := by omega
    dsimp only [subdivideGridSegAux]
    refine ⟨⟨List.cons_ne_nil _ _, fun i hi ↦ by simp at hi⟩,
      fun _ ↦ ⟨rfl, rfl, rfl⟩,
      fun _ ↦ ⟨Fin.ext (by simp [hiv_eq, coordStep_dist]),
        Fin.ext (by simp [hih_eq, coordStep_dist]),
        by simp [gridSegPt, leafCenter_eq]⟩,
      ?_, ?_, ?_⟩
    · simp only [walkAtomicLen_cons, walkAtomicLen_nil, add_zero, AtomicStep.len_eq]
      simpa [leafCenter_eq] using dist_gridSegPt htx.2.1
    · simp [vertCrossList_singleton, hiv_eq]
    · simp [horizCrossList_singleton, hih_eq]
  | succ rem ih_rec =>
    intro iv ih hrem hiv hih t htx hty
    dsimp only [subdivideGridSegAux]
    split_ifs with hcond
    · set dx := coordDist x₁.val x₂.val
      set dy := coordDist y₁.val y₂.val
      set nextV : ℝ := ((iv : ℝ) + 1 / 2) / (dx : ℝ)
      have hdx_pos : (0 : ℝ) < (dx : ℝ) := by
        have : 0 < dx := by omega
        positivity
      have hnv0 : 0 ≤ nextV := by dsimp only [nextV]; positivity
      have hnv1 : nextV ≤ 1 := by
        dsimp only [nextV]; rw [div_le_one hdx_pos]
        have : (iv : ℝ) + 1 ≤ (dx : ℝ) := by exact_mod_cast hcond.1
        linarith
      have ht_le_nv : t ≤ nextV := htx.2.2.2 hcond.1
      have hnv_x : inTimeWindow dx iv nextV :=
        ⟨hnv0, hnv1, fun h0 ↦ (htx.2.2.1 h0).trans ht_le_nv, fun _ ↦ le_rfl⟩
      have hnv_y : inTimeWindow dy ih nextV :=
        ⟨hnv0, hnv1, fun h0 ↦ (hty.2.2.1 h0).trans ht_le_nv, fun hlt ↦
          hcond.2.resolve_left (by omega)⟩
      have hnv_x' : inTimeWindow dx (iv + 1) nextV :=
        ⟨hnv0, hnv1, fun _ ↦ by
          dsimp only [nextV]; push_cast; ring_nf; exact le_rfl,
          fun _ ↦ by
            dsimp only [nextV]; push_cast
            exact div_le_div_of_nonneg_right (by linarith) hdx_pos.le⟩
      have hrec := ih_rec (iv + 1) ih (by omega) (by omega) hih nextV hnv_x' hnv_y
      obtain ⟨hval, hhd, hgl, hlen, hvc, hhc⟩ := hrec
      set tail :=
        subdivideGridSegAux x₁ y₁ x₂ y₂ rem (iv + 1) ih (by omega) (by omega) hih nextV hnv_x' hnv_y
      set s0 : AtomicStep D :=
        ⟨⟨coordStep x₁.val x₂.val iv, coordStep_lt hiv⟩,
         ⟨coordStep y₁.val y₂.val ih, coordStep_lt hih⟩,
         gridSegPt x₁.val y₁.val x₂.val y₂.val t,
         gridSegPt x₁.val y₁.val x₂.val y₂.val nextV,
         inLeafCell_gridSegPt hiv hih htx hty, inLeafCell_gridSegPt hiv hih hnv_x hnv_y⟩
      obtain ⟨hhd_x, hhd_y, hhd_p⟩ := hhd hval.1
      have hadj0 : AdjSteps s0 (tail.head hval.1) := by
        refine ⟨hhd_p.symm, Or.inr (Or.inl ⟨Fin.ext hhd_y.symm, ?_⟩)⟩
        simpa only [s0, hhd_x] using coordStep_adj x₁.val x₂.val iv hcond.1
      have hval_all : ValidAtomicWalk (s0 :: tail) :=
        ValidAtomicWalk.append (W₁ := [s0]) ⟨List.cons_ne_nil _ _, fun i hi ↦ by simp at hi⟩
          hval hadj0
      have hgl' : ∀ hne : (s0 :: tail) ≠ [], ((s0 :: tail).getLast hne).cx = x₂ ∧
          ((s0 :: tail).getLast hne).cy = y₂ ∧
          ((s0 :: tail).getLast hne).q = leafCenter x₂ y₂ := fun _ ↦ by
        simpa only [List.getLast_cons hval.1] using hgl hval.1
      refine ⟨hval_all, fun _ ↦ ⟨rfl, rfl, rfl⟩, hgl', ?_, ?_, ?_⟩
      · rw [walkAtomicLen_cons, hlen]
        have hs0_len : s0.len = (nextV - t) * dist (leafCenter x₁ y₁) (leafCenter x₂ y₂) := by
          simpa [AtomicStep.len_eq, s0, leafCenter_eq] using dist_gridSegPt ht_le_nv
        rw [hs0_len]; ring
      · change vertCrossList (s0 :: tail) = _; cases htail : tail with
        | nil => exact absurd htail hval.1
        | cons s1 tl =>
          simp only [htail, List.head_cons] at hhd_x hhd_y hhd_p
          have hvc_tl := htail ▸ hvc; rw [vertCrossList_eq_filterMap]
          rw [List.consecutivePairs_cons_cons, List.filterMap_cons]
          have hcy_eq : s0.cy = s1.cy := Fin.ext hhd_y.symm
          have hsub_len : dx - iv = (dx - (iv + 1)) + 1 := by omega
          have hrange : (List.range (dx - iv)).map (fun k ↦
              (vertCrossLine x₁.val x₂.val (iv + k),
               vertCrossY x₁.val y₁.val x₂.val y₂.val (iv + k))) =
              (vertCrossLine x₁.val x₂.val iv, vertCrossY x₁.val y₁.val x₂.val y₂.val iv) ::
              (List.range (dx - (iv + 1))).map (fun k ↦
                (vertCrossLine x₁.val x₂.val (iv + 1 + k),
                 vertCrossY x₁.val y₁.val x₂.val y₂.val (iv + 1 + k))) := by
            rw [hsub_len, List.range_succ_eq_map, List.map_cons, List.map_map]
            congr 1
            refine List.map_congr_left fun k _ ↦ ?_
            have : iv + (k + 1) = iv + 1 + k := by omega
            simp [this]
          rw [hrange, ← hvc_tl]
          rw [vertCrossList_eq_filterMap]
          have hptY : ptY s0.q = vertCrossY x₁.val y₁.val x₂.val y₂.val iv := by
            simp [s0, gridSegPt, vertCrossY, nextV, dx]
          by_cases hle : x₁.val ≤ x₂.val
          · have hstep : s0.cx.val + 1 = s1.cx.val := by
              rw [hhd_x]; simp [s0, coordStep, hle]; omega
            have hline : s1.cx.val = vertCrossLine x₁.val x₂.val iv := by
              rw [hhd_x]; simp [coordStep, vertCrossLine, hle]; omega
            rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcy_eq, hstep⟩ h]
            simp [hline, hptY]
          · have hstep : s1.cx.val + 1 = s0.cx.val := by
              rw [hhd_x]; simp only [s0, coordStep, ite_eq_right_iff.mpr fun h ↦ absurd h hle]
              have : dx = x₁.val - x₂.val := by
                unfold dx coordDist; exact ite_eq_right_iff.mpr fun h ↦ absurd h hle
              omega
            have hnot1 : ¬ (s0.cy = s1.cy ∧ s0.cx.val + 1 = s1.cx.val) := fun h ↦ by omega
            have hline : s0.cx.val = vertCrossLine x₁.val x₂.val iv := by
              simp [s0, coordStep, vertCrossLine, hle]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
              ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcy_eq, hstep⟩ h]
            simp [hline, hptY]
      · change horizCrossList (s0 :: tail) = _; cases htail : tail with
        | nil => exact absurd htail hval.1
        | cons s1 tl =>
          simp only [htail, List.head_cons] at hhd_x hhd_y hhd_p
          have hhc_tl := htail ▸ hhc; rw [horizCrossList_eq_filterMap]
          rw [List.consecutivePairs_cons_cons, List.filterMap_cons]
          have hcy_eq : s0.cy = s1.cy := Fin.ext hhd_y.symm
          have h1 : ¬ (s0.cx = s1.cx ∧ s0.cy.val + 1 = s1.cy.val) := fun h ↦ by
            have := congrArg Fin.val hcy_eq; omega
          have h2 : ¬ (s0.cx = s1.cx ∧ s1.cy.val + 1 = s0.cy.val) := fun h ↦ by
            have := congrArg Fin.val hcy_eq; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
          exact hhc_tl
    · set dx := coordDist x₁.val x₂.val
      set dy := coordDist y₁.val y₂.val
      have hih_lt : ih < dy := by
        by_contra hge
        have hEq : ih = dy := by omega
        exact hcond ⟨by omega, Or.inl hEq⟩
      set nextH : ℝ := ((ih : ℝ) + 1 / 2) / (dy : ℝ)
      have hdy_pos : (0 : ℝ) < (dy : ℝ) := by
        have : 0 < dy := by omega
        positivity
      have hnh0 : 0 ≤ nextH := by dsimp only [nextH]; positivity
      have hnh1 : nextH ≤ 1 := by
        dsimp only [nextH]; rw [div_le_one hdy_pos]
        have : (ih : ℝ) + 1 ≤ (dy : ℝ) := by exact_mod_cast hih_lt
        linarith
      have ht_le_nh : t ≤ nextH := hty.2.2.2 hih_lt
      have hnh_y : inTimeWindow dy ih nextH :=
        ⟨hnh0, hnh1, fun h0 ↦ (hty.2.2.1 h0).trans ht_le_nh, fun _ ↦ le_rfl⟩
      have hnh_x : inTimeWindow dx iv nextH :=
        ⟨hnh0, hnh1, fun h0 ↦ (htx.2.2.1 h0).trans ht_le_nh, fun hlt ↦ by
          have hnotle : ¬ (ih = dy ∨ ((iv : ℝ) + 1 / 2) / (dx : ℝ) ≤ nextH) :=
            fun h ↦ hcond ⟨hlt, h⟩
          push Not at hnotle
          exact hnotle.2.le⟩
      have hnh_y' : inTimeWindow dy (ih + 1) nextH :=
        ⟨hnh0, hnh1, fun _ ↦ by
          dsimp only [nextH]; push_cast; ring_nf; exact le_rfl,
          fun _ ↦ by
            dsimp only [nextH]; push_cast
            exact div_le_div_of_nonneg_right (by linarith) hdy_pos.le⟩
      have hrec := ih_rec iv (ih + 1) (by omega) hiv (by omega) nextH hnh_x hnh_y'
      obtain ⟨hval, hhd, hgl, hlen, hvc, hhc⟩ := hrec
      set tail :=
        subdivideGridSegAux x₁ y₁ x₂ y₂ rem iv (ih + 1) (by omega) hiv (by omega) nextH hnh_x hnh_y'
      set s0 : AtomicStep D :=
        ⟨⟨coordStep x₁.val x₂.val iv, coordStep_lt hiv⟩,
         ⟨coordStep y₁.val y₂.val ih, coordStep_lt hih⟩,
         gridSegPt x₁.val y₁.val x₂.val y₂.val t,
         gridSegPt x₁.val y₁.val x₂.val y₂.val nextH,
         inLeafCell_gridSegPt hiv hih htx hty, inLeafCell_gridSegPt hiv hih hnh_x hnh_y⟩
      obtain ⟨hhd_x, hhd_y, hhd_p⟩ := hhd hval.1
      have hadj0 : AdjSteps s0 (tail.head hval.1) := by
        refine ⟨hhd_p.symm, Or.inr (Or.inr ⟨Fin.ext hhd_x.symm, ?_⟩)⟩
        simpa only [s0, hhd_y] using coordStep_adj y₁.val y₂.val ih hih_lt
      have hval_all : ValidAtomicWalk (s0 :: tail) :=
        ValidAtomicWalk.append (W₁ := [s0]) ⟨List.cons_ne_nil _ _, fun i hi ↦ by simp at hi⟩
          hval hadj0
      have hgl' : ∀ hne : (s0 :: tail) ≠ [], ((s0 :: tail).getLast hne).cx = x₂ ∧
          ((s0 :: tail).getLast hne).cy = y₂ ∧
          ((s0 :: tail).getLast hne).q = leafCenter x₂ y₂ := fun _ ↦ by
        simpa only [List.getLast_cons hval.1] using hgl hval.1
      refine ⟨hval_all, fun _ ↦ ⟨rfl, rfl, rfl⟩, hgl', ?_, ?_, ?_⟩
      · rw [walkAtomicLen_cons, hlen]
        have hs0_len : s0.len = (nextH - t) * dist (leafCenter x₁ y₁) (leafCenter x₂ y₂) := by
          simpa [AtomicStep.len_eq, s0, leafCenter_eq] using dist_gridSegPt ht_le_nh
        rw [hs0_len]; ring
      · change vertCrossList (s0 :: tail) = _; cases htail : tail with
        | nil => exact absurd htail hval.1
        | cons s1 tl =>
          simp only [htail, List.head_cons] at hhd_x hhd_y hhd_p
          have hvc_tl := htail ▸ hvc; rw [vertCrossList_eq_filterMap]
          rw [List.consecutivePairs_cons_cons, List.filterMap_cons]
          have hcx_eq : s0.cx = s1.cx := Fin.ext hhd_x.symm
          have h1 : ¬ (s0.cy = s1.cy ∧ s0.cx.val + 1 = s1.cx.val) := fun h ↦ by
            have := congrArg Fin.val hcx_eq; omega
          have h2 : ¬ (s0.cy = s1.cy ∧ s1.cx.val + 1 = s0.cx.val) := fun h ↦ by
            have := congrArg Fin.val hcx_eq; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
          exact hvc_tl
      · change horizCrossList (s0 :: tail) = _; cases htail : tail with
        | nil => exact absurd htail hval.1
        | cons s1 tl =>
          simp only [htail, List.head_cons] at hhd_x hhd_y hhd_p
          have hhc_tl := htail ▸ hhc; rw [horizCrossList_eq_filterMap]
          rw [List.consecutivePairs_cons_cons, List.filterMap_cons]
          have hcx_eq : s0.cx = s1.cx := Fin.ext hhd_x.symm
          have hsub_len : dy - ih = (dy - (ih + 1)) + 1 := by omega
          have hrange : (List.range (dy - ih)).map (fun k ↦
              (vertCrossLine y₁.val y₂.val (ih + k),
               horizCrossX x₁.val y₁.val x₂.val y₂.val (ih + k))) =
              (vertCrossLine y₁.val y₂.val ih, horizCrossX x₁.val y₁.val x₂.val y₂.val ih) ::
              (List.range (dy - (ih + 1))).map (fun k ↦
                (vertCrossLine y₁.val y₂.val (ih + 1 + k),
                 horizCrossX x₁.val y₁.val x₂.val y₂.val (ih + 1 + k))) := by
            rw [hsub_len, List.range_succ_eq_map, List.map_cons, List.map_map]
            congr 1
            refine List.map_congr_left fun k _ ↦ ?_
            have : ih + (k + 1) = ih + 1 + k := by omega
            simp [this]
          rw [hrange, ← hhc_tl]
          rw [horizCrossList_eq_filterMap]
          have hptX : ptX s0.q = horizCrossX x₁.val y₁.val x₂.val y₂.val ih := by
            simp [s0, gridSegPt, horizCrossX, nextH, dy]
          by_cases hle : y₁.val ≤ y₂.val
          · have hstep : s0.cy.val + 1 = s1.cy.val := by
              rw [hhd_y]; simp [s0, coordStep, hle]; omega
            have hline : s1.cy.val = vertCrossLine y₁.val y₂.val ih := by
              rw [hhd_y]; simp [coordStep, vertCrossLine, hle]; omega
            rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcx_eq, hstep⟩ h]
            simp [hline, hptX]
          · have hstep : s1.cy.val + 1 = s0.cy.val := by
              rw [hhd_y]; simp only [s0, coordStep, ite_eq_right_iff.mpr fun h ↦ absurd h hle]
              have : dy = y₁.val - y₂.val := by
                unfold dy coordDist; exact ite_eq_right_iff.mpr fun h ↦ absurd h hle
              omega
            have hnot1 : ¬ (s0.cx = s1.cx ∧ s0.cy.val + 1 = s1.cy.val) := fun h ↦ by omega
            have hline : s0.cy.val = vertCrossLine y₁.val y₂.val ih := by
              simp [s0, coordStep, vertCrossLine, hle]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
              ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcx_eq, hstep⟩ h]
            simp [hline, hptX]

/-- Exact Phase-0 4-connected subdivision of the straight grid segment `(x₁, y₁) → (x₂, y₂)`. -/
noncomputable def subdivideGridSeg {D : ℕ} (x₁ y₁ x₂ y₂ : Fin (2 ^ D)) : List (AtomicStep D) :=
  subdivideGridSegAux x₁ y₁ x₂ y₂ (coordDist x₁.val x₂.val + coordDist y₁.val y₂.val) 0 0
    (by simp) (Nat.zero_le _) (Nat.zero_le _) 0
    ⟨le_rfl, by norm_num, fun h ↦ by omega, fun h ↦ by positivity⟩
    ⟨le_rfl, by norm_num, fun h ↦ by omega, fun h ↦ by positivity⟩

theorem subdivideGridSeg_spec {D : ℕ} (x₁ y₁ x₂ y₂ : Fin (2 ^ D)) :
    let W := subdivideGridSeg x₁ y₁ x₂ y₂
    ValidAtomicWalk W ∧
    (∀ hne : W ≠ [], (W.head hne).cx = x₁ ∧ (W.head hne).cy = y₁ ∧
      (W.head hne).p = leafCenter x₁ y₁) ∧
    (∀ hne : W ≠ [], (W.getLast hne).cx = x₂ ∧ (W.getLast hne).cy = y₂ ∧
      (W.getLast hne).q = leafCenter x₂ y₂) ∧
    walkAtomicLen W = dist (leafCenter x₁ y₁) (leafCenter x₂ y₂) ∧
    vertCrossList W = ((List.range (coordDist x₁.val x₂.val)).map fun k ↦
      (vertCrossLine x₁.val x₂.val k, vertCrossY x₁.val y₁.val x₂.val y₂.val k)) ∧
    horizCrossList W = ((List.range (coordDist y₁.val y₂.val)).map fun k ↦
      (vertCrossLine y₁.val y₂.val k, horizCrossX x₁.val y₁.val x₂.val y₂.val k)) := by
  have h := subdivideGridSegAux_spec x₁ y₁ x₂ y₂
    (coordDist x₁.val x₂.val + coordDist y₁.val y₂.val) 0 0 (by simp)
    (Nat.zero_le _) (Nat.zero_le _) 0
    ⟨le_rfl, by norm_num, fun h ↦ by omega, fun h ↦ by positivity⟩
    ⟨le_rfl, by norm_num, fun h ↦ by omega, fun h ↦ by positivity⟩
  obtain ⟨hval, hhd, hgl, hlen, hvc, hhc⟩ := h
  dsimp only [subdivideGridSeg]
  refine ⟨hval, fun hne ↦ ?_, hgl, ?_, ?_, ?_⟩
  · obtain ⟨hx, hy, hp⟩ := hhd hne
    exact ⟨Fin.ext (by simpa [coordStep_zero] using hx),
      Fin.ext (by simpa [coordStep_zero] using hy),
      by simpa [gridSegPt, leafCenter_eq] using hp⟩
  · simpa using hlen
  · simpa using hvc
  · simpa using hhc

/-- Exact Phase-0 4-connected subdivision of any nonempty grid walk. -/
noncomputable def subdivideGridWalk {D : ℕ} :
    List (Fin (2 ^ D) × Fin (2 ^ D)) → List (AtomicStep D)
  | [] => []
  | [p] => [⟨p.1, p.2, leafCenter p.1 p.2, leafCenter p.1 p.2,
      leafCenter_inLeafCell p.1 p.2, leafCenter_inLeafCell p.1 p.2⟩]
  | p :: q :: tl => subdivideGridSeg p.1 p.2 q.1 q.2 ++ subdivideGridWalk (q :: tl)

/-- Exact crossing-event lists of a grid walk before shifting (for shift-equivariance). -/
noncomputable def gridWalkVertEvents : List (ℕ × ℕ) → List (ℕ × ℝ)
  | [] => []
  | [_] => []
  | p :: q :: tl =>
    ((List.range (coordDist p.1 q.1)).map fun k ↦
      (vertCrossLine p.1 q.1 k, vertCrossY p.1 p.2 q.1 q.2 k)) ++ gridWalkVertEvents (q :: tl)

/-- Horizontal grid-line crossing-event list of a grid walk before shifting. -/
noncomputable def gridWalkHorizEvents : List (ℕ × ℕ) → List (ℕ × ℝ)
  | [] => []
  | [_] => []
  | p :: q :: tl =>
    ((List.range (coordDist p.2 q.2)).map fun k ↦
      (vertCrossLine p.2 q.2 k, horizCrossX p.1 p.2 q.1 q.2 k)) ++ gridWalkHorizEvents (q :: tl)

theorem subdivideGridWalk_spec {D : ℕ} :
    ∀ (pts : List (Fin (2 ^ D) × Fin (2 ^ D))) (hne : pts ≠ []),
      let W := subdivideGridWalk pts
      ValidAtomicWalk W ∧
      (∀ hW : W ≠ [], (W.head hW).cx = (pts.head hne).1 ∧ (W.head hW).cy = (pts.head hne).2 ∧
        (W.head hW).p = leafCenter (pts.head hne).1 (pts.head hne).2) ∧
      (∀ hW : W ≠ [], (W.getLast hW).cx = (pts.getLast hne).1 ∧
        (W.getLast hW).cy = (pts.getLast hne).2 ∧
        (W.getLast hW).q = leafCenter (pts.getLast hne).1 (pts.getLast hne).2) ∧
      walkAtomicLen W = walkLen (pts.map fun p ↦ leafCenter p.1 p.2) ∧
      (∀ p ∈ pts, atomicWalkVisits W p.1 p.2) ∧
      vertCrossList W = gridWalkVertEvents (pts.map fun p ↦ (p.1.val, p.2.val)) ∧
      horizCrossList W = gridWalkHorizEvents (pts.map fun p ↦ (p.1.val, p.2.val)) := by
  intro pts
  induction pts with
  | nil => intro hne; exact absurd rfl hne
  | cons p tl ih =>
    intro _
    cases tl with
    | nil =>
      refine ⟨⟨by simp [subdivideGridWalk], fun i hi ↦ by simp [subdivideGridWalk] at hi⟩,
        fun _ ↦ ⟨rfl, rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl, rfl⟩,
        by simp [subdivideGridWalk, AtomicStep.len_eq],
        fun q hq ↦ ?_,
        by simp [subdivideGridWalk, vertCrossList_singleton, gridWalkVertEvents],
        by simp [subdivideGridWalk, horizCrossList_singleton, gridWalkHorizEvents]⟩
      simp only [List.mem_singleton] at hq; subst hq
      exact ⟨_, List.mem_cons_self, rfl, rfl, Or.inl rfl⟩
    | cons q tl' =>
      obtain ⟨hs_val, hs_hd, hs_gl, hs_len, hs_vc, hs_hc⟩ := subdivideGridSeg_spec p.1 p.2 q.1 q.2
      obtain ⟨ht_val, ht_hd, ht_gl, ht_len, ht_vis, ht_vc, ht_hc⟩ := ih (List.cons_ne_nil _ _)
      set S := subdivideGridSeg p.1 p.2 q.1 q.2
      set T := subdivideGridWalk (q :: tl')
      obtain ⟨hgl_x, hgl_y, hgl_q⟩ := hs_gl hs_val.1
      obtain ⟨hhd_x, hhd_y, hhd_p⟩ := ht_hd ht_val.1
      have hjoin : AdjSteps (S.getLast hs_val.1) (T.head ht_val.1) :=
        ⟨hgl_q.trans hhd_p.symm, Or.inl ⟨hgl_x.trans hhd_x.symm, hgl_y.trans hhd_y.symm⟩⟩
      have hval_all : ValidAtomicWalk (S ++ T) := ValidAtomicWalk.append hs_val ht_val hjoin
      have hcp_app : (S ++ T).consecutivePairs =
          S.consecutivePairs ++ (S.getLast hs_val.1, T.head ht_val.1) :: T.consecutivePairs := by
        have hgen : ∀ (A B : List (AtomicStep D)) (hA : A ≠ []) (hB : B ≠ []),
            (A ++ B).consecutivePairs =
              A.consecutivePairs ++ (A.getLast hA, B.head hB) :: B.consecutivePairs := by
          intro A
          induction A with
          | nil => intro _ hA _; exact absurd rfl hA
          | cons a tl ihA =>
            intro B _ hB
            cases tl with
            | nil =>
              cases B with
              | nil => exact absurd rfl hB
              | cons b0 btl => simp [List.consecutivePairs]
            | cons a₂ tl' =>
              have hne' : a₂ :: tl' ≠ [] := List.cons_ne_nil _ _
              simp only [List.cons_append, List.consecutivePairs_cons_cons,
                List.getLast_cons hne']
              rw [← List.cons_append, ihA B hne' hB]
        exact hgen S T hs_val.1 ht_val.1
      dsimp only [subdivideGridWalk]
      have hhd_all : ∀ hW : S ++ T ≠ [], ((S ++ T).head hW).cx = p.1 ∧
          ((S ++ T).head hW).cy = p.2 ∧ ((S ++ T).head hW).p = leafCenter p.1 p.2 := fun _ ↦ by
        rw [List.head_append_of_ne_nil hs_val.1]; exact hs_hd hs_val.1
      have hgl_all : ∀ hW : S ++ T ≠ [], ((S ++ T).getLast hW).cx = ((q :: tl').getLast _).1 ∧
          ((S ++ T).getLast hW).cy = ((q :: tl').getLast _).2 ∧
          ((S ++ T).getLast hW).q =
            leafCenter ((q :: tl').getLast _).1 ((q :: tl').getLast _).2 := fun _ ↦ by
        rw [List.getLast_append_of_ne_nil _ ht_val.1]; exact ht_gl ht_val.1
      refine ⟨hval_all, hhd_all, hgl_all, ?_, ?_, ?_, ?_⟩
      · change walkAtomicLen (S ++ T) = _
        simp only [walkAtomicLen_append, hs_len, ht_len, List.map_cons, walkLen_cons_cons]
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · refine ⟨S.head hs_val.1, List.mem_append_left _ (List.head_mem hs_val.1), ?_⟩
          obtain ⟨hx, hy, hp⟩ := hs_hd hs_val.1
          exact ⟨hx, hy, Or.inl hp⟩
        · obtain ⟨s, hs, hcx, hcy, hpq⟩ := ht_vis r hmem
          exact ⟨s, List.mem_append_right _ hs, hcx, hcy, hpq⟩
      · change vertCrossList (S ++ T) = _
        simp only [vertCrossList_eq_filterMap, hcp_app, List.filterMap_append, List.filterMap_cons]
        have hcx_eq : (S.getLast hs_val.1).cx = (T.head ht_val.1).cx := hgl_x.trans hhd_x.symm
        have h1 : ¬ ((S.getLast hs_val.1).cy = (T.head ht_val.1).cy ∧
            (S.getLast hs_val.1).cx.val + 1 = (T.head ht_val.1).cx.val) := fun h ↦ by
          have := congrArg Fin.val hcx_eq; omega
        have h2 : ¬ ((S.getLast hs_val.1).cy = (T.head ht_val.1).cy ∧
            (T.head ht_val.1).cx.val + 1 = (S.getLast hs_val.1).cx.val) := fun h ↦ by
          have := congrArg Fin.val hcx_eq; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        simpa only [vertCrossList_eq_filterMap, gridWalkVertEvents, List.map_cons] using
          congrArg₂ (· ++ ·) hs_vc ht_vc
      · change horizCrossList (S ++ T) = _
        simp only [horizCrossList_eq_filterMap, hcp_app, List.filterMap_append, List.filterMap_cons]
        have hcy_eq : (S.getLast hs_val.1).cy = (T.head ht_val.1).cy := hgl_y.trans hhd_y.symm
        have h1 : ¬ ((S.getLast hs_val.1).cx = (T.head ht_val.1).cx ∧
            (S.getLast hs_val.1).cy.val + 1 = (T.head ht_val.1).cy.val) := fun h ↦ by
          have := congrArg Fin.val hcy_eq; omega
        have h2 : ¬ ((S.getLast hs_val.1).cx = (T.head ht_val.1).cx ∧
            (T.head ht_val.1).cy.val + 1 = (S.getLast hs_val.1).cy.val) := fun h ↦ by
          have := congrArg Fin.val hcy_eq; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        simpa only [horizCrossList_eq_filterMap, gridWalkHorizEvents, List.map_cons] using
          congrArg₂ (· ++ ·) hs_hc ht_hc

/-- Total vertical and horizontal crossing counts are each bounded by the Euclidean walk length. -/
theorem length_gridWalkVertEvents_le_walkLen :
    ∀ pts : List (ℕ × ℕ),
      ((gridWalkVertEvents pts).length : ℝ) ≤
        walkLen (pts.map fun p ↦ mkPt (p.1 : ℝ) (p.2 : ℝ))
  | [] => by simp [gridWalkVertEvents]
  | [_] => by simp [gridWalkVertEvents]
  | p :: q :: tl => by
    simp only [gridWalkVertEvents, List.length_append, List.length_map, List.length_range,
      Nat.cast_add, List.map_cons, walkLen_cons_cons]
    have hih := length_gridWalkVertEvents_le_walkLen (q :: tl)
    simp only [List.map_cons] at hih
    have hseg : (coordDist p.1 q.1 : ℝ) ≤
        dist (mkPt (p.1 : ℝ) (p.2 : ℝ)) (mkPt (q.1 : ℝ) (q.2 : ℝ)) := by
      have habs : (coordDist p.1 q.1 : ℝ) =
          |ptX (mkPt (p.1 : ℝ) (p.2 : ℝ)) - ptX (mkPt (q.1 : ℝ) (q.2 : ℝ))| := by
        simp only [ptX_mkPt, coordDist]
        by_cases hle : p.1 ≤ q.1
        · have hleR : (p.1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hle
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, Nat.cast_sub hle, abs_sub_comm,
            abs_of_nonneg (by linarith)]
        · have hge : q.1 ≤ p.1 := by omega
          have hgeR : (q.1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hge
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, Nat.cast_sub hge,
            abs_of_nonneg (by linarith)]
      rw [habs]; exact abs_sub_ptX_le_dist _ _
    linarith

theorem length_gridWalkHorizEvents_le_walkLen :
    ∀ pts : List (ℕ × ℕ),
      ((gridWalkHorizEvents pts).length : ℝ) ≤
        walkLen (pts.map fun p ↦ mkPt (p.1 : ℝ) (p.2 : ℝ))
  | [] => by simp [gridWalkHorizEvents]
  | [_] => by simp [gridWalkHorizEvents]
  | p :: q :: tl => by
    simp only [gridWalkHorizEvents, List.length_append, List.length_map, List.length_range,
      Nat.cast_add, List.map_cons, walkLen_cons_cons]
    have hih := length_gridWalkHorizEvents_le_walkLen (q :: tl)
    simp only [List.map_cons] at hih
    have hseg : (coordDist p.2 q.2 : ℝ) ≤
        dist (mkPt (p.1 : ℝ) (p.2 : ℝ)) (mkPt (q.1 : ℝ) (q.2 : ℝ)) := by
      have habs : (coordDist p.2 q.2 : ℝ) =
          |ptY (mkPt (p.1 : ℝ) (p.2 : ℝ)) - ptY (mkPt (q.1 : ℝ) (q.2 : ℝ))| := by
        simp only [ptY_mkPt, coordDist]
        by_cases hle : p.2 ≤ q.2
        · have hleR : (p.2 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast hle
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, Nat.cast_sub hle, abs_sub_comm,
            abs_of_nonneg (by linarith)]
        · have hge : q.2 ≤ p.2 := by omega
          have hgeR : (q.2 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hge
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, Nat.cast_sub hge,
            abs_of_nonneg (by linarith)]
      rw [habs]; exact abs_sub_ptY_le_dist _ _
    linarith

/-- Shift equivariance of vertical crossing events: shifting all grid points by `(a, b)` shifts
every vertical crossing line by `+ a` and every `y`-coordinate by `+ b`. -/
theorem gridWalkVertEvents_shift (a b : ℕ) :
    ∀ pts : List (ℕ × ℕ),
      gridWalkVertEvents (pts.map fun p ↦ (p.1 + a, p.2 + b)) =
        (gridWalkVertEvents pts).map fun e ↦ (e.1 + a, e.2 + (b : ℝ))
  | [] => rfl
  | [_] => rfl
  | p :: q :: tl => by
    simp only [List.map_cons, gridWalkVertEvents, List.map_append, coordDist_shift]
    congr 1
    · rw [List.map_map]
      refine List.map_congr_left fun k hk ↦ ?_
      rw [List.mem_range] at hk
      simp only [Function.comp_def, vertCrossY_shift]
      rw [vertCrossLine_shift p.1 q.1 k a hk]
    · exact gridWalkVertEvents_shift a b (q :: tl)

/-- Shift equivariance of horizontal crossing events: shifting all grid points by `(a, b)` shifts
every horizontal crossing line by `+ b` and every `x`-coordinate by `+ a`. -/
theorem gridWalkHorizEvents_shift (a b : ℕ) :
    ∀ pts : List (ℕ × ℕ),
      gridWalkHorizEvents (pts.map fun p ↦ (p.1 + a, p.2 + b)) =
        (gridWalkHorizEvents pts).map fun e ↦ (e.1 + b, e.2 + (a : ℝ))
  | [] => rfl
  | [_] => rfl
  | p :: q :: tl => by
    simp only [List.map_cons, gridWalkHorizEvents, List.map_append, coordDist_shift]
    congr 1
    · rw [List.map_map]
      refine List.map_congr_left fun k hk ↦ ?_
      rw [List.mem_range] at hk
      simp only [Function.comp_def, horizCrossX_shift]
      rw [vertCrossLine_shift p.2 q.2 k b hk]
    · exact gridWalkHorizEvents_shift a b (q :: tl)

end GridSubdivision

end Papers.arxiv_2107_10454

end
