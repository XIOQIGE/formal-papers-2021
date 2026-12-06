module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Magne, Christophe Paul, Abhijat
   Sharma, Dimitrios M. Thilikos, "Edge-trewidth: Algorithmic and combinatorial properties",
   arXiv:2112.07524, https://arxiv.org/abs/2112.07524. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07524.Cycles

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Three-Path Theta Multigraphs and `obs_2 = {Z_1^2, Z_2^2, Z_3^2, Z_4^2}`

This module defines `thetaPathGraph l₁ l₂ l₃`, the four obstructions `obs2Graph 0 .. obs2Graph 3`
(`Z_1^2, …, Z_4^2` from Figure 4 of `arXiv:2112.07524`), the path-shrinking reduction
`exists_weakTopMinor_obs2_of_thetaPathGraph`, and the exact value `etw_obs2Graph`.
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph

/-! ### 3. Three-Path Theta Graphs and `obs_2 = {Z_1^2, Z_2^2, Z_3^2, Z_4^2}` -/

section ThetaPaths

/-- Vertex index along a path of length `len ≥ 1` between poles `0` and `1` with internal vertices
at `offset, offset + 1, ..., offset + len - 2`. -/
@[expose] def thetaPathVert (offset len k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = len then 1 else offset + (k - 1)

/-- Piecewise formula for `thetaPathVert`. -/
lemma thetaPathVert_eq (offset len k : ℕ) :
    thetaPathVert offset len k = if k = 0 then 0 else if k = len then 1 else offset + (k - 1) :=
  rfl

/-- At `k = len ≥ 1`, `thetaPathVert` evaluates to pole `1`. -/
lemma thetaPathVert_self {offset len : ℕ} (hl : len ≠ 0) :
    thetaPathVert offset len len = 1 := by
  unfold thetaPathVert; simp only [hl, ↓reduceIte]

lemma thetaPathVert_lt {offset len k N : ℕ} (hk : k ≤ len) (hN : offset + (len - 1) ≤ N)
    (h2 : 2 ≤ N) : thetaPathVert offset len k < N := by
  dsimp only [thetaPathVert]; split_ifs <;> omega

lemma thetaPathVert_step_ne {offset len k : ℕ} (hk : k < len) (hoff : 2 ≤ offset) :
    thetaPathVert offset len k ≠ thetaPathVert offset len (k + 1) := by
  unfold thetaPathVert
  by_cases h0 : k = 0
  · subst h0
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    split_ifs <;> omega
  · have hkl : k ≠ len := by omega
    simp only [h0, hkl, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    split_ifs <;> omega

/-- Edge endpoints of `thetaPathGraph l₁ l₂ l₃` (two poles `0, 1` joined by three internally
vertex-disjoint paths of lengths `l₁, l₂, l₃ ≥ 1`). -/
@[expose] def thetaPathEnds (l₁ l₂ l₃ : ℕ) (e : Fin (l₁ + l₂ + l₃)) :
    Sym2 (Fin (2 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1))) :=
  if he1 : e.1 < l₁ then
    s(⟨thetaPathVert 2 l₁ e.1, thetaPathVert_lt (by omega) (by omega) (by omega)⟩,
      ⟨thetaPathVert 2 l₁ (e.1 + 1), thetaPathVert_lt (by omega) (by omega) (by omega)⟩)
  else if he2 : e.1 < l₁ + l₂ then
    s(⟨thetaPathVert (2 + (l₁ - 1)) l₂ (e.1 - l₁),
        thetaPathVert_lt (by omega) (by omega) (by omega)⟩,
      ⟨thetaPathVert (2 + (l₁ - 1)) l₂ (e.1 - l₁ + 1),
        thetaPathVert_lt (by omega) (by omega) (by omega)⟩)
  else
    s(⟨thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (e.1 - l₁ - l₂),
        thetaPathVert_lt (by omega) (by omega) (by omega)⟩,
      ⟨thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (e.1 - l₁ - l₂ + 1),
        thetaPathVert_lt (by omega) (by omega) (by omega)⟩)

/-- Branching endpoint formula for `thetaPathEnds`. -/
lemma thetaPathEnds_eq (l₁ l₂ l₃ : ℕ) (e : Fin (l₁ + l₂ + l₃)) :
    thetaPathEnds l₁ l₂ l₃ e =
      if he1 : e.1 < l₁ then
        s(⟨thetaPathVert 2 l₁ e.1, thetaPathVert_lt (by omega) (by omega) (by omega)⟩,
          ⟨thetaPathVert 2 l₁ (e.1 + 1), thetaPathVert_lt (by omega) (by omega) (by omega)⟩)
      else if he2 : e.1 < l₁ + l₂ then
        s(⟨thetaPathVert (2 + (l₁ - 1)) l₂ (e.1 - l₁),
            thetaPathVert_lt (by omega) (by omega) (by omega)⟩,
          ⟨thetaPathVert (2 + (l₁ - 1)) l₂ (e.1 - l₁ + 1),
            thetaPathVert_lt (by omega) (by omega) (by omega)⟩)
      else
        s(⟨thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (e.1 - l₁ - l₂),
            thetaPathVert_lt (by omega) (by omega) (by omega)⟩,
          ⟨thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (e.1 - l₁ - l₂ + 1),
            thetaPathVert_lt (by omega) (by omega) (by omega)⟩) := rfl

lemma thetaPath_loopless (l₁ l₂ l₃ : ℕ) :
    (Multigraph.mk (thetaPathEnds l₁ l₂ l₃)).IsLoopless := by
  rw [Multigraph.isLoopless_iff]
  intro e he
  change (thetaPathEnds l₁ l₂ l₃ e).IsDiag at he
  have hlt := e.isLt
  dsimp only [thetaPathEnds] at he
  split_ifs at he with he1 he2
  · rw [Sym2.mk_isDiag_iff] at he
    exact thetaPathVert_step_ne he1 (by omega) (congrArg Fin.val he)
  · rw [Sym2.mk_isDiag_iff] at he
    exact thetaPathVert_step_ne (by omega) (by omega) (congrArg Fin.val he)
  · rw [Sym2.mk_isDiag_iff] at he
    exact thetaPathVert_step_ne (by omega) (by omega) (congrArg Fin.val he)

/-- Two poles `0` and `1` joined by three internally vertex-disjoint paths of lengths
`l₁, l₂, l₃`. -/
abbrev thetaPathGraph (l₁ l₂ l₃ : ℕ) : FinMultigraph :=
  ⟨2 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1), l₁ + l₂ + l₃,
   ⟨thetaPathEnds l₁ l₂ l₃⟩, thetaPath_loopless l₁ l₂ l₃⟩

/-- The four obstructions `Z_1^2, Z_2^2, Z_3^2, Z_4^2` of `obs_2` (Figure 4, `arXiv:2112.07524`). -/
abbrev obs2Graph : Fin 4 → FinMultigraph
  | ⟨0, _⟩ => thetaPathGraph 1 1 1
  | ⟨1, _⟩ => thetaPathGraph 2 1 1
  | ⟨2, _⟩ => thetaPathGraph 2 2 1
  | ⟨3, _⟩ => thetaPathGraph 2 2 2

/-- Swapping paths 1 and 2 in `thetaPathGraph` gives an isomorphism. -/
theorem thetaPathGraph_iso_swap12 (l₁ l₂ l₃ : ℕ) :
    Nonempty (Multigraph.Iso (thetaPathGraph l₁ l₂ l₃).graph
      (thetaPathGraph l₂ l₁ l₃).graph) := by
  let N₁ := 2 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1)
  let N₂ := 2 + (l₂ - 1) + (l₁ - 1) + (l₃ - 1)
  let vF : Fin N₁ → Fin N₂ := fun v ↦
    if h1 : v.1 < 2 then ⟨v.1, by omega⟩
    else if h2 : v.1 < 2 + (l₁ - 1) then ⟨v.1 + (l₂ - 1), by omega⟩
    else if h3 : v.1 < 2 + (l₁ - 1) + (l₂ - 1) then ⟨v.1 - (l₁ - 1), by omega⟩
    else ⟨v.1, by have : v.1 < N₁ := v.isLt; omega⟩
  let vG : Fin N₂ → Fin N₁ := fun v ↦
    if h1 : v.1 < 2 then ⟨v.1, by omega⟩
    else if h2 : v.1 < 2 + (l₂ - 1) then ⟨v.1 + (l₁ - 1), by omega⟩
    else if h3 : v.1 < 2 + (l₂ - 1) + (l₁ - 1) then ⟨v.1 - (l₂ - 1), by omega⟩
    else ⟨v.1, by have : v.1 < N₂ := v.isLt; omega⟩
  let eF : Fin (l₁ + l₂ + l₃) → Fin (l₂ + l₁ + l₃) := fun e ↦
    if h1 : e.1 < l₁ then ⟨e.1 + l₂, by omega⟩
    else if h2 : e.1 < l₁ + l₂ then ⟨e.1 - l₁, by omega⟩
    else ⟨e.1, by have : e.1 < l₁ + l₂ + l₃ := e.isLt; omega⟩
  let eG : Fin (l₂ + l₁ + l₃) → Fin (l₁ + l₂ + l₃) := fun e ↦
    if h1 : e.1 < l₂ then ⟨e.1 + l₁, by omega⟩
    else if h2 : e.1 < l₂ + l₁ then ⟨e.1 - l₂, by omega⟩
    else ⟨e.1, by have : e.1 < l₂ + l₁ + l₃ := e.isLt; omega⟩
  have hvl : Function.LeftInverse vG vF := fun v ↦ by
    apply Fin.ext; have hv : v.1 < N₁ := v.isLt; dsimp only [vF]
    by_cases h1 : v.1 < 2
    · simp only [h1, ↓reduceDIte, vG]
    · by_cases h2 : v.1 < 2 + (l₁ - 1)
      · simp only [h1, h2, ↓reduceDIte, vG]
        have ha : ¬ v.1 + (l₂ - 1) < 2 := by omega
        have hb : ¬ v.1 + (l₂ - 1) < 2 + (l₂ - 1) := by omega
        have hc : v.1 + (l₂ - 1) < 2 + (l₂ - 1) + (l₁ - 1) := by omega
        simp only [ha, hb, hc, ↓reduceDIte]; omega
      · by_cases h3 : v.1 < 2 + (l₁ - 1) + (l₂ - 1)
        · simp only [h1, h2, h3, ↓reduceDIte, vG]
          have ha : ¬ v.1 - (l₁ - 1) < 2 := by omega
          have hb : v.1 - (l₁ - 1) < 2 + (l₂ - 1) := by omega
          simp only [ha, hb, ↓reduceDIte]; omega
        · simp only [h1, h2, h3, ↓reduceDIte, vG]
          have hb : ¬ v.1 < 2 + (l₂ - 1) := by omega
          have hc : ¬ v.1 < 2 + (l₂ - 1) + (l₁ - 1) := by omega
          simp only [hb, hc, ↓reduceDIte]
  have hvr : Function.RightInverse vG vF := fun v ↦ by
    apply Fin.ext; have hv : v.1 < N₂ := v.isLt; dsimp only [vG]
    by_cases h1 : v.1 < 2
    · simp only [h1, ↓reduceDIte, vF]
    · by_cases h2 : v.1 < 2 + (l₂ - 1)
      · simp only [h1, h2, ↓reduceDIte, vF]
        have ha : ¬ v.1 + (l₁ - 1) < 2 := by omega
        have hb : ¬ v.1 + (l₁ - 1) < 2 + (l₁ - 1) := by omega
        have hc : v.1 + (l₁ - 1) < 2 + (l₁ - 1) + (l₂ - 1) := by omega
        simp only [ha, hb, hc, ↓reduceDIte]; omega
      · by_cases h3 : v.1 < 2 + (l₂ - 1) + (l₁ - 1)
        · simp only [h1, h2, h3, ↓reduceDIte, vF]
          have ha : ¬ v.1 - (l₂ - 1) < 2 := by omega
          have hb : v.1 - (l₂ - 1) < 2 + (l₁ - 1) := by omega
          simp only [ha, hb, ↓reduceDIte]; omega
        · simp only [h1, h2, h3, ↓reduceDIte, vF]
          have hb : ¬ v.1 < 2 + (l₁ - 1) := by omega
          have hc : ¬ v.1 < 2 + (l₁ - 1) + (l₂ - 1) := by omega
          simp only [hb, hc, ↓reduceDIte]
  have hel : Function.LeftInverse eG eF := fun e ↦ by
    apply Fin.ext; have he : e.1 < l₁ + l₂ + l₃ := e.isLt; dsimp only [eF]
    by_cases h1 : e.1 < l₁
    · simp only [h1, ↓reduceDIte, eG]
      have ha : ¬ e.1 + l₂ < l₂ := by omega
      have hb : e.1 + l₂ < l₂ + l₁ := by omega
      simp only [ha, hb, ↓reduceDIte]; omega
    · by_cases h2 : e.1 < l₁ + l₂
      · simp only [h1, h2, ↓reduceDIte, eG]
        have ha : e.1 - l₁ < l₂ := by omega
        simp only [ha, ↓reduceDIte]; omega
      · simp only [h1, h2, ↓reduceDIte, eG]
        have ha : ¬ e.1 < l₂ := by omega
        have hb : ¬ e.1 < l₂ + l₁ := by omega
        simp only [ha, hb, ↓reduceDIte]
  have her : Function.RightInverse eG eF := fun e ↦ by
    apply Fin.ext; have he : e.1 < l₂ + l₁ + l₃ := e.isLt; dsimp only [eG]
    by_cases h1 : e.1 < l₂
    · simp only [h1, ↓reduceDIte, eF]
      have ha : ¬ e.1 + l₁ < l₁ := by omega
      have hb : e.1 + l₁ < l₁ + l₂ := by omega
      simp only [ha, hb, ↓reduceDIte]; omega
    · by_cases h2 : e.1 < l₂ + l₁
      · simp only [h1, h2, ↓reduceDIte, eF]
        have ha : e.1 - l₂ < l₁ := by omega
        simp only [ha, ↓reduceDIte]; omega
      · simp only [h1, h2, ↓reduceDIte, eF]
        have ha : ¬ e.1 < l₁ := by omega
        have hb : ¬ e.1 < l₁ + l₂ := by omega
        simp only [ha, hb, ↓reduceDIte]
  have hvp1 : ∀ k (hk : k ≤ l₁),
      vF ⟨thetaPathVert 2 l₁ k, thetaPathVert_lt hk (by omega) (by omega)⟩ =
      ⟨thetaPathVert (2 + (l₂ - 1)) l₁ k, thetaPathVert_lt hk (by omega) (by omega)⟩ := by
    intro k hk; apply Fin.ext; dsimp only [vF, thetaPathVert]
    by_cases h0 : k = 0
    · simp [h0]
    · by_cases hl : k = l₁
      · have hl0 : l₁ ≠ 0 := by omega
        simp [hl, hl0]
      · simp only [h0, hl, ↓reduceIte]
        have ha : ¬ 2 + (k - 1) < 2 := by omega
        have hb : 2 + (k - 1) < 2 + (l₁ - 1) := by omega
        simp only [ha, hb, ↓reduceDIte]; omega
  have hvp2 : ∀ k (hk : k ≤ l₂),
      vF ⟨thetaPathVert (2 + (l₁ - 1)) l₂ k, thetaPathVert_lt hk (by omega) (by omega)⟩ =
      ⟨thetaPathVert 2 l₂ k, thetaPathVert_lt hk (by omega) (by omega)⟩ := by
    intro k hk; apply Fin.ext; dsimp only [vF, thetaPathVert]
    by_cases h0 : k = 0
    · simp [h0]
    · by_cases hl : k = l₂
      · have hl0 : l₂ ≠ 0 := by omega
        simp [hl, hl0]
      · simp only [h0, hl, ↓reduceIte]
        have ha : ¬ 2 + (l₁ - 1) + (k - 1) < 2 := by omega
        have hb : ¬ 2 + (l₁ - 1) + (k - 1) < 2 + (l₁ - 1) := by omega
        have hc : 2 + (l₁ - 1) + (k - 1) < 2 + (l₁ - 1) + (l₂ - 1) := by omega
        simp only [ha, hb, hc, ↓reduceDIte]; omega
  have hvp3 : ∀ k (hk : k ≤ l₃),
      vF ⟨thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ k, thetaPathVert_lt hk (by omega) (by omega)⟩ =
      ⟨thetaPathVert (2 + (l₂ - 1) +
        (l₁ - 1)) l₃ k, thetaPathVert_lt hk (by omega) (by omega)⟩ := by
    intro k hk; apply Fin.ext; dsimp only [vF, thetaPathVert]
    by_cases h0 : k = 0
    · simp [h0]
    · by_cases hl : k = l₃
      · have hl0 : l₃ ≠ 0 := by omega
        simp [hl, hl0]
      · simp only [h0, hl, ↓reduceIte]
        have ha : ¬ 2 + (l₁ - 1) + (l₂ - 1) + (k - 1) < 2 := by omega
        have hb : ¬ 2 + (l₁ - 1) + (l₂ - 1) + (k - 1) < 2 + (l₁ - 1) := by omega
        have hc : ¬ 2 + (l₁ - 1) + (l₂ - 1) + (k - 1) < 2 + (l₁ - 1) + (l₂ - 1) := by omega
        simp only [ha, hb, hc, ↓reduceDIte]; omega
  refine ⟨⟨⟨vF, vG, hvl, hvr⟩, ⟨eF, eG, hel, her⟩, fun e ↦ ?_⟩⟩
  change thetaPathEnds l₂ l₁ l₃ (eF e) = Sym2.map vF (thetaPathEnds l₁ l₂ l₃ e)
  have he : e.1 < l₁ + l₂ + l₃ := e.isLt
  dsimp only [thetaPathEnds, eF]
  by_cases h1 : e.1 < l₁
  · have ha : ¬ e.1 + l₂ < l₂ := by omega
    have hb : e.1 + l₂ < l₂ + l₁ := by omega
    simp only [h1, ha, hb, ↓reduceDIte, Sym2.map_mk, Nat.add_sub_cancel]
    rw [hvp1 e.1 (by omega), hvp1 (e.1 + 1) (by omega)]
  · by_cases h2 : e.1 < l₁ + l₂
    · have ha : e.1 - l₁ < l₂ := by omega
      simp only [h1, h2, ha, ↓reduceDIte, Sym2.map_mk]
      rw [hvp2 (e.1 - l₁) (by omega), hvp2 (e.1 - l₁ + 1) (by omega)]
    · have ha : ¬ e.1 < l₂ := by omega
      have hb : ¬ e.1 < l₂ + l₁ := by omega
      simp only [h1, h2, ha, hb, ↓reduceDIte, Sym2.map_mk]
      rw [hvp3 (e.1 - l₁ - l₂) (by omega), hvp3 (e.1 - l₁ - l₂ + 1) (by omega)]
      congr 1 <;> (apply Fin.ext; dsimp only; congr 1; omega)

/-- Swapping paths 2 and 3 in `thetaPathGraph` gives an isomorphism. -/
theorem thetaPathGraph_iso_swap23 (l₁ l₂ l₃ : ℕ) :
    Nonempty (Multigraph.Iso (thetaPathGraph l₁ l₂ l₃).graph
      (thetaPathGraph l₁ l₃ l₂).graph) := by
  let N₁ := 2 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1)
  let N₂ := 2 + (l₁ - 1) + (l₃ - 1) + (l₂ - 1)
  let vF : Fin N₁ → Fin N₂ := fun v ↦
    if h1 : v.1 < 2 + (l₁ - 1) then ⟨v.1, by omega⟩
    else if h2 : v.1 < 2 + (l₁ - 1) + (l₂ - 1) then ⟨v.1 + (l₃ - 1), by omega⟩
    else ⟨v.1 - (l₂ - 1), by have : v.1 < N₁ := v.isLt; omega⟩
  let vG : Fin N₂ → Fin N₁ := fun v ↦
    if h1 : v.1 < 2 + (l₁ - 1) then ⟨v.1, by omega⟩
    else if h2 : v.1 < 2 + (l₁ - 1) + (l₃ - 1) then ⟨v.1 + (l₂ - 1), by omega⟩
    else ⟨v.1 - (l₃ - 1), by have : v.1 < N₂ := v.isLt; omega⟩
  let eF : Fin (l₁ + l₂ + l₃) → Fin (l₁ + l₃ + l₂) := fun e ↦
    if h1 : e.1 < l₁ then ⟨e.1, by omega⟩
    else if h2 : e.1 < l₁ + l₂ then ⟨e.1 + l₃, by omega⟩
    else ⟨e.1 - l₂, by have : e.1 < l₁ + l₂ + l₃ := e.isLt; omega⟩
  let eG : Fin (l₁ + l₃ + l₂) → Fin (l₁ + l₂ + l₃) := fun e ↦
    if h1 : e.1 < l₁ then ⟨e.1, by omega⟩
    else if h2 : e.1 < l₁ + l₃ then ⟨e.1 + l₂, by omega⟩
    else ⟨e.1 - l₃, by have : e.1 < l₁ + l₃ + l₂ := e.isLt; omega⟩
  have hvl : Function.LeftInverse vG vF := fun v ↦ by
    apply Fin.ext; have hv : v.1 < N₁ := v.isLt; dsimp only [vF]
    by_cases h1 : v.1 < 2 + (l₁ - 1)
    · simp only [h1, ↓reduceDIte, vG]
    · by_cases h2 : v.1 < 2 + (l₁ - 1) + (l₂ - 1)
      · simp only [h1, h2, ↓reduceDIte, vG]
        have ha : ¬ v.1 + (l₃ - 1) < 2 + (l₁ - 1) := by omega
        have hb : ¬ v.1 + (l₃ - 1) < 2 + (l₁ - 1) + (l₃ - 1) := by omega
        simp only [ha, hb, ↓reduceDIte]; omega
      · simp only [h1, h2, ↓reduceDIte, vG]
        have ha : ¬ v.1 - (l₂ - 1) < 2 + (l₁ - 1) := by omega
        have hb : v.1 - (l₂ - 1) < 2 + (l₁ - 1) + (l₃ - 1) := by omega
        simp only [ha, hb, ↓reduceDIte]; omega
  have hvr : Function.RightInverse vG vF := fun v ↦ by
    apply Fin.ext; have hv : v.1 < N₂ := v.isLt; dsimp only [vG]
    by_cases h1 : v.1 < 2 + (l₁ - 1)
    · simp only [h1, ↓reduceDIte, vF]
    · by_cases h2 : v.1 < 2 + (l₁ - 1) + (l₃ - 1)
      · simp only [h1, h2, ↓reduceDIte, vF]
        have ha : ¬ v.1 + (l₂ - 1) < 2 + (l₁ - 1) := by omega
        have hb : ¬ v.1 + (l₂ - 1) < 2 + (l₁ - 1) + (l₂ - 1) := by omega
        simp only [ha, hb, ↓reduceDIte]; omega
      · simp only [h1, h2, ↓reduceDIte, vF]
        have ha : ¬ v.1 - (l₃ - 1) < 2 + (l₁ - 1) := by omega
        have hb : v.1 - (l₃ - 1) < 2 + (l₁ - 1) + (l₂ - 1) := by omega
        simp only [ha, hb, ↓reduceDIte]; omega
  have hel : Function.LeftInverse eG eF := fun e ↦ by
    apply Fin.ext; have he : e.1 < l₁ + l₂ + l₃ := e.isLt; dsimp only [eF]
    by_cases h1 : e.1 < l₁
    · simp only [h1, ↓reduceDIte, eG]
    · by_cases h2 : e.1 < l₁ + l₂
      · simp only [h1, h2, ↓reduceDIte, eG]
        have ha : ¬ e.1 + l₃ < l₁ := by omega
        have hb : ¬ e.1 + l₃ < l₁ + l₃ := by omega
        simp only [ha, hb, ↓reduceDIte]; omega
      · simp only [h1, h2, ↓reduceDIte, eG]
        have ha : ¬ e.1 - l₂ < l₁ := by omega
        have hb : e.1 - l₂ < l₁ + l₃ := by omega
        simp only [ha, hb, ↓reduceDIte]; omega
  have her : Function.RightInverse eG eF := fun e ↦ by
    apply Fin.ext; have he : e.1 < l₁ + l₃ + l₂ := e.isLt; dsimp only [eG]
    by_cases h1 : e.1 < l₁
    · simp only [h1, ↓reduceDIte, eF]
    · by_cases h2 : e.1 < l₁ + l₃
      · simp only [h1, h2, ↓reduceDIte, eF]
        have ha : ¬ e.1 + l₂ < l₁ := by omega
        have hb : ¬ e.1 + l₂ < l₁ + l₂ := by omega
        simp only [ha, hb, ↓reduceDIte]; omega
      · simp only [h1, h2, ↓reduceDIte, eF]
        have ha : ¬ e.1 - l₃ < l₁ := by omega
        have hb : e.1 - l₃ < l₁ + l₂ := by omega
        simp only [ha, hb, ↓reduceDIte]; omega
  have hvp1 : ∀ k (hk : k ≤ l₁),
      vF ⟨thetaPathVert 2 l₁ k, thetaPathVert_lt hk (by omega) (by omega)⟩ =
      ⟨thetaPathVert 2 l₁ k, thetaPathVert_lt hk (by omega) (by omega)⟩ := by
    intro k hk; apply Fin.ext; dsimp only [vF, thetaPathVert]
    by_cases h0 : k = 0
    · simp [h0]
    · by_cases hl : k = l₁
      · have hl0 : l₁ ≠ 0 := by omega
        have h1lt : 1 < 2 + (l₁ - 1) := by omega
        simp [hl, hl0, h1lt]
      · simp only [h0, hl, ↓reduceIte]
        have ha : 2 + (k - 1) < 2 + (l₁ - 1) := by omega
        simp only [ha, ↓reduceDIte]
  have hvp2 : ∀ k (hk : k ≤ l₂),
      vF ⟨thetaPathVert (2 + (l₁ - 1)) l₂ k, thetaPathVert_lt hk (by omega) (by omega)⟩ =
      ⟨thetaPathVert (2 + (l₁ - 1) +
        (l₃ - 1)) l₂ k, thetaPathVert_lt hk (by omega) (by omega)⟩ := by
    intro k hk; apply Fin.ext; dsimp only [vF, thetaPathVert]
    by_cases h0 : k = 0
    · simp [h0]
    · by_cases hl : k = l₂
      · have hl0 : l₂ ≠ 0 := by omega
        have h1lt : 1 < 2 + (l₁ - 1) := by omega
        simp [hl, hl0, h1lt]
      · simp only [h0, hl, ↓reduceIte]
        have ha : ¬ 2 + (l₁ - 1) + (k - 1) < 2 + (l₁ - 1) := by omega
        have hb : 2 + (l₁ - 1) + (k - 1) < 2 + (l₁ - 1) + (l₂ - 1) := by omega
        simp only [ha, hb, ↓reduceDIte]; omega
  have hvp3 : ∀ k (hk : k ≤ l₃),
      vF ⟨thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ k, thetaPathVert_lt hk (by omega) (by omega)⟩ =
      ⟨thetaPathVert (2 + (l₁ - 1)) l₃ k, thetaPathVert_lt hk (by omega) (by omega)⟩ := by
    intro k hk; apply Fin.ext; dsimp only [vF, thetaPathVert]
    by_cases h0 : k = 0
    · simp [h0]
    · by_cases hl : k = l₃
      · have hl0 : l₃ ≠ 0 := by omega
        have h1lt : 1 < 2 + (l₁ - 1) := by omega
        simp [hl, hl0, h1lt]
      · simp only [h0, hl, ↓reduceIte]
        have ha : ¬ 2 + (l₁ - 1) + (l₂ - 1) + (k - 1) < 2 + (l₁ - 1) := by omega
        have hb : ¬ 2 + (l₁ - 1) + (l₂ - 1) + (k - 1) < 2 + (l₁ - 1) + (l₂ - 1) := by omega
        simp only [ha, hb, ↓reduceDIte]; omega
  refine ⟨⟨⟨vF, vG, hvl, hvr⟩, ⟨eF, eG, hel, her⟩, fun e ↦ ?_⟩⟩
  change thetaPathEnds l₁ l₃ l₂ (eF e) = Sym2.map vF (thetaPathEnds l₁ l₂ l₃ e)
  have he : e.1 < l₁ + l₂ + l₃ := e.isLt
  dsimp only [thetaPathEnds, eF]
  by_cases h1 : e.1 < l₁
  · simp only [h1, ↓reduceDIte, Sym2.map_mk]
    rw [hvp1 e.1 (by omega), hvp1 (e.1 + 1) (by omega)]
  · by_cases h2 : e.1 < l₁ + l₂
    · have ha : ¬ e.1 + l₃ < l₁ := by omega
      have hb : ¬ e.1 + l₃ < l₁ + l₃ := by omega
      simp only [h1, h2, ha, hb, ↓reduceDIte, Sym2.map_mk]
      rw [hvp2 (e.1 - l₁) (by omega), hvp2 (e.1 - l₁ + 1) (by omega)]
      congr 1 <;> (apply Fin.ext; dsimp only; congr 1; omega)
    · have ha : ¬ e.1 - l₂ < l₁ := by omega
      have hb : e.1 - l₂ < l₁ + l₃ := by omega
      simp only [h1, h2, ha, hb, ↓reduceDIte, Sym2.map_mk]
      rw [hvp3 (e.1 - l₁ - l₂) (by omega), hvp3 (e.1 - l₁ - l₂ + 1) (by omega)]
      congr 1 <;> (apply Fin.ext; dsimp only; congr 1; omega)

/-- Contracting the first internal edge of path 1 shrinks `l₁ ≥ 3` to `l₁ - 1` under `≤_wtp`. -/
theorem thetaPathGraph_shrink1 (l₁ l₂ l₃ : ℕ) (h₁ : 3 ≤ l₁) :
    WeakTopMinor (thetaPathGraph (l₁ - 1) l₂ l₃) (thetaPathGraph l₁ l₂ l₃) := by
  classical
  let G := (thetaPathGraph l₁ l₂ l₃).graph
  let N := 2 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1)
  let N' := 2 + (l₁ - 1 - 1) + (l₂ - 1) + (l₃ - 1)
  let e₀ : Fin (l₁ + l₂ + l₃) := ⟨1, by omega⟩
  let u₀ : Fin N := ⟨2, by omega⟩
  let v₀ : Fin N := ⟨3, by omega⟩
  have hlink : G.IsLink e₀ u₀ v₀ := by
    rw [Multigraph.isLink_iff]
    change thetaPathEnds l₁ l₂ l₃ e₀ = s(u₀, v₀)
    have hlt1 : 1 < l₁ := by omega
    dsimp only [thetaPathEnds, e₀]; simp only [hlt1, ↓reduceDIte]
    congr 1 <;> apply Fin.ext <;> dsimp only [thetaPathVert, u₀, v₀] <;> split_ifs <;> omega
  have hedeg2 : edeg G u₀ = 2 := by
    have hset : {e : Fin (l₁ + l₂ + l₃) | G.Inc e u₀} = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Multigraph.inc_iff]
      change u₀ ∈ thetaPathEnds l₁ l₂ l₃ e ↔ e = ⟨0, by omega⟩ ∨ e = ⟨1, by omega⟩
      have he := e.isLt
      dsimp only [thetaPathEnds]
      split_ifs with he1 he2
      · rw [Sym2.mem_iff]; constructor
        · rintro (h | h)
          · have hv : (2 : ℕ) = thetaPathVert 2 l₁ e.1 := congrArg Fin.val h
            dsimp only [thetaPathVert] at hv
            by_cases h0 : e.1 = 0
            · simp only [h0, ↓reduceIte] at hv; omega
            · have hne : e.1 ≠ l₁ := by omega
              simp only [h0, hne, ↓reduceIte] at hv
              right; exact Fin.ext (by dsimp only; omega)
          · have hv : (2 : ℕ) = thetaPathVert 2 l₁ (e.1 + 1) := congrArg Fin.val h
            dsimp only [thetaPathVert] at hv
            have hne0 : e.1 + 1 ≠ 0 := by omega
            simp only [hne0, ↓reduceIte] at hv
            by_cases h1e : e.1 + 1 = l₁
            · simp only [h1e, ↓reduceIte] at hv; omega
            · simp only [h1e, ↓reduceIte] at hv
              left; exact Fin.ext (by dsimp only; omega)
        · rintro (rfl | rfl)
          · right; apply Fin.ext; dsimp only [u₀, thetaPathVert]; split_ifs <;> omega
          · left; apply Fin.ext; dsimp only [u₀, thetaPathVert]; split_ifs <;> omega
      · rw [Sym2.mem_iff]; constructor
        · rintro (h | h)
          · have hv : (2 : ℕ) = thetaPathVert (2 + (l₁ - 1)) l₂ (e.1 - l₁) := congrArg Fin.val h
            dsimp only [thetaPathVert] at hv; split_ifs at hv <;> omega
          · have hv : (2 : ℕ) = thetaPathVert (2 + (l₁ - 1)) l₂ (e.1 - l₁ + 1) :=
              congrArg Fin.val h
            dsimp only [thetaPathVert] at hv; split_ifs at hv <;> omega
        · rintro (rfl | rfl) <;> (dsimp only at he1; omega)
      · rw [Sym2.mem_iff]; constructor
        · rintro (h | h)
          · have hv : (2 : ℕ) =
                thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (e.1 - l₁ - l₂) := congrArg Fin.val h
            dsimp only [thetaPathVert] at hv; split_ifs at hv <;> omega
          · have hv : (2 : ℕ) =
                thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (e.1 - l₁ - l₂ + 1) := congrArg Fin.val h
            dsimp only [thetaPathVert] at hv; split_ifs at hv <;> omega
        · rintro (rfl | rfl) <;> (dsimp only at he1; omega)
    rw [edeg_eq, hset, Set.ncard_pair (by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)]
  have hedeg3 : edeg G v₀ = 2 := by
    have hset : {e : Fin (l₁ + l₂ + l₃) | G.Inc e v₀} = {⟨1, by omega⟩, ⟨2, by omega⟩} := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Multigraph.inc_iff]
      change v₀ ∈ thetaPathEnds l₁ l₂ l₃ e ↔ e = ⟨1, by omega⟩ ∨ e = ⟨2, by omega⟩
      have he := e.isLt
      dsimp only [thetaPathEnds]
      split_ifs with he1 he2
      · rw [Sym2.mem_iff]; constructor
        · rintro (h | h)
          · have hv : (3 : ℕ) = thetaPathVert 2 l₁ e.1 := congrArg Fin.val h
            dsimp only [thetaPathVert] at hv
            by_cases h0 : e.1 = 0
            · simp only [h0, ↓reduceIte] at hv; omega
            · have hne : e.1 ≠ l₁ := by omega
              simp only [h0, hne, ↓reduceIte] at hv
              right; exact Fin.ext (by dsimp only; omega)
          · have hv : (3 : ℕ) = thetaPathVert 2 l₁ (e.1 + 1) := congrArg Fin.val h
            dsimp only [thetaPathVert] at hv
            have hne0 : e.1 + 1 ≠ 0 := by omega
            simp only [hne0, ↓reduceIte] at hv
            by_cases h1e : e.1 + 1 = l₁
            · simp only [h1e, ↓reduceIte] at hv; omega
            · simp only [h1e, ↓reduceIte] at hv
              left; exact Fin.ext (by dsimp only; omega)
        · rintro (rfl | rfl)
          · right; apply Fin.ext; dsimp only [v₀, thetaPathVert]; split_ifs <;> omega
          · left; apply Fin.ext; dsimp only [v₀, thetaPathVert]; split_ifs <;> omega
      · rw [Sym2.mem_iff]; constructor
        · rintro (h | h)
          · have hv : (3 : ℕ) = thetaPathVert (2 + (l₁ - 1)) l₂ (e.1 - l₁) := congrArg Fin.val h
            dsimp only [thetaPathVert] at hv; split_ifs at hv <;> omega
          · have hv : (3 : ℕ) = thetaPathVert (2 + (l₁ - 1)) l₂ (e.1 - l₁ + 1) :=
              congrArg Fin.val h
            dsimp only [thetaPathVert] at hv; split_ifs at hv <;> omega
        · rintro (rfl | rfl) <;> (dsimp only at he1; omega)
      · rw [Sym2.mem_iff]; constructor
        · rintro (h | h)
          · have hv : (3 : ℕ) =
                thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (e.1 - l₁ - l₂) := congrArg Fin.val h
            dsimp only [thetaPathVert] at hv; split_ifs at hv <;> omega
          · have hv : (3 : ℕ) =
                thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (e.1 - l₁ - l₂ + 1) := congrArg Fin.val h
            dsimp only [thetaPathVert] at hv; split_ifs at hv <;> omega
        · rintro (rfl | rfl) <;> (dsimp only at he1; omega)
    rw [edeg_eq, hset, Set.ncard_pair (by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)]
  have hvdeg2 : vdeg G u₀ = 2 := by
    apply le_antisymm ((vdeg_le_edeg G u₀).trans hedeg2.le)
    let w₁ : Fin N := ⟨0, by omega⟩
    have ha1 : G.Adj u₀ w₁ := (G.adj_iff).mpr
      ⟨by intro h; have hv := congrArg Fin.val h; dsimp only [u₀, w₁] at hv; omega,
      (⟨0, by omega⟩ : Fin (l₁ + l₂ + l₃)), by
        change thetaPathEnds l₁ l₂ l₃ ⟨0, by omega⟩ = s(u₀, w₁)
        have hlt0 : 0 < l₁ := by omega
        rw [Sym2.eq_swap]; dsimp only [thetaPathEnds]; simp only [hlt0, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only [thetaPathVert, u₀, w₁]; split_ifs <;> omega⟩
    have ha2 : G.Adj u₀ v₀ := (G.adj_iff).mpr
      ⟨by intro h; have hv := congrArg Fin.val h; dsimp only [u₀, v₀] at hv; omega,
        e₀, hlink.ends_eq⟩
    rw [vdeg_eq, neighborSet_eq_adj_set]
    calc 2 = ({w₁, v₀} : Set (Fin N)).ncard :=
          (Set.ncard_pair (by
            intro h; have hv := congrArg Fin.val h; dsimp only [w₁, v₀] at hv; omega)).symm
      _ ≤ _ := Set.ncard_le_ncard (by
          intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl
          · exact ha1
          · exact ha2) (Set.toFinite _)
  have hvdeg3 : vdeg G v₀ = 2 := by
    apply le_antisymm ((vdeg_le_edeg G v₀).trans hedeg3.le)
    let w₂ : Fin N := ⟨thetaPathVert 2 l₁ 3, thetaPathVert_lt (by omega) (by omega) (by omega)⟩
    have hne : u₀ ≠ w₂ := by
      intro h; have := congrArg Fin.val h; dsimp only [u₀, w₂, thetaPathVert] at this
      split_ifs at this <;> omega
    have ha1 : G.Adj v₀ u₀ := ((G.adj_iff).mpr
      ⟨by intro h; have hv := congrArg Fin.val h; dsimp only [u₀, v₀] at hv; omega,
        e₀, hlink.ends_eq⟩).symm
    have ha2 : G.Adj v₀ w₂ := (G.adj_iff).mpr ⟨by
      intro h; have := congrArg Fin.val h; dsimp only [v₀, w₂, thetaPathVert] at this
      split_ifs at this <;> omega, (⟨2, by omega⟩ : Fin (l₁ + l₂ + l₃)), by
        change thetaPathEnds l₁ l₂ l₃ ⟨2, by omega⟩ = s(v₀, w₂)
        have hlt2 : 2 < l₁ := by omega
        dsimp only [thetaPathEnds]; simp only [hlt2, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only [thetaPathVert, v₀, w₂]; split_ifs <;> omega⟩
    rw [vdeg_eq, neighborSet_eq_adj_set]
    calc 2 = ({u₀, w₂} : Set (Fin N)).ncard := (Set.ncard_pair hne).symm
      _ ≤ _ := Set.ncard_le_ncard (by
          intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl
          · exact ha1
          · exact ha2) (Set.toFinite _)
  refine WeakTopMinor.of_contractStep (weakContractStep_iff.mpr
    ⟨e₀, u₀, v₀, hlink, hvdeg2, hedeg2, hvdeg3, hedeg3, ⟨?_⟩⟩)
  let q : Fin N → Quotient (G.contractSetoid e₀) := Quotient.mk _
  have hquv : q u₀ = q v₀ :=
    Quotient.sound ((Multigraph.contractSetoid_rel G e₀).mpr (Or.inr hlink.ends_eq))
  let toQ : Fin N' → Quotient (G.contractSetoid e₀) := fun x ↦
    if hx : x.1 < 3 then q ⟨x.1, by omega⟩ else q ⟨x.1 + 1, by have : x.1 < N' := x.isLt; omega⟩
  let fromQ : Quotient (G.contractSetoid e₀) → Fin N' :=
    Quotient.lift (fun x : Fin N ↦
      if hx : x.1 < 3 then ⟨x.1, by omega⟩ else ⟨x.1 - 1, by have : x.1 < N := x.isLt; omega⟩)
      (fun a b hab ↦ by
        rcases (Multigraph.contractSetoid_rel G e₀).mp hab with rfl | hpair
        · rfl
        · rw [hlink.ends_eq] at hpair
          rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact Fin.ext (by
              dsimp only [u₀, v₀]
              have h2 : (2 : ℕ) < 3 := by omega
              have h3 : ¬ (3 : ℕ) < 3 := by omega
              simp only [h2, h3, ↓reduceDIte]))
  have hleft : Function.LeftInverse fromQ toQ := fun x ↦ by
    apply Fin.ext; have hxLt : x.1 < N' := x.isLt; dsimp only [toQ]
    by_cases hx : x.1 < 3
    · simp only [hx, ↓reduceDIte]
      change (if h : x.1 < 3 then (⟨x.1, by omega⟩ : Fin N') else ⟨x.1 - 1, by omega⟩).1 = x.1
      simp only [hx, ↓reduceDIte]
    · simp only [hx, ↓reduceDIte]
      change (if h : x.1 + 1 < 3 then (⟨x.1 + 1, by omega⟩ : Fin N')
        else ⟨x.1 + 1 - 1, by omega⟩).1 = x.1
      have ha : ¬ x.1 + 1 < 3 := by omega
      simp only [ha, ↓reduceDIte]; omega
  have hright : Function.RightInverse fromQ toQ := fun z ↦ by
    refine Quotient.inductionOn z fun x ↦ ?_
    have hxLt : x.1 < N := x.isLt
    change toQ (if hx : x.1 < 3 then ⟨x.1, by omega⟩ else ⟨x.1 - 1, by omega⟩) = q x
    by_cases hx3 : x.1 < 3
    · simp only [hx3, ↓reduceDIte, toQ]
      exact congrArg q (Fin.ext rfl)
    · by_cases hx3' : x.1 = 3
      · have hxv : x = v₀ := Fin.ext hx3'
        simp only [hx3, ↓reduceDIte, toQ]
        have h2 : x.1 - 1 < 3 := by omega
        simp only [h2, ↓reduceDIte]
        rw [show (⟨x.1 - 1, by omega⟩ : Fin N) = u₀ from Fin.ext (by dsimp only [u₀]; omega), hxv]
        exact hquv
      · simp only [hx3, ↓reduceDIte, toQ]
        have hnot : ¬ x.1 - 1 < 3 := by omega
        simp only [hnot, ↓reduceDIte]
        exact congrArg q (Fin.ext (by dsimp only; omega))
  let eEquiv : {e : Fin (l₁ + l₂ + l₃) // e ≠ e₀} ≃ Fin (l₁ - 1 + l₂ + l₃) :=
    ⟨fun e ↦ if he0 : e.1.1 = 0 then ⟨0, by omega⟩ else ⟨e.1.1 - 1, by
        have hne : e.1.1 ≠ 1 := fun h ↦ e.2 (Fin.ext h)
        have : e.1.1 < l₁ + l₂ + l₃ := e.1.isLt; omega⟩,
     fun e ↦ if he0 : e.1 = 0 then ⟨⟨0, by omega⟩, by
        intro h; have hv := congrArg Fin.val h; dsimp only [e₀] at hv; omega⟩
      else ⟨⟨e.1 + 1, by have : e.1 < l₁ - 1 + l₂ + l₃ := e.isLt; omega⟩,
        by intro h; have hv := congrArg Fin.val h; dsimp only [e₀] at hv; omega⟩,
     fun e ↦ Subtype.ext (Fin.ext (by
       have hne : e.1.1 ≠ 1 := fun h ↦ e.2 (Fin.ext h)
       have : e.1.1 < l₁ + l₂ + l₃ := e.1.isLt
       by_cases h0 : e.1.1 = 0
       · simp [h0]
       · simp only [h0, ↓reduceDIte]
         have h1 : ¬ e.1.1 - 1 = 0 := by omega
         simp only [h1, ↓reduceDIte]; omega)),
     fun e ↦ Fin.ext (by
       have : e.1 < l₁ - 1 + l₂ + l₃ := e.isLt
       by_cases h0 : e.1 = 0
       · simp [h0]
       · simp only [h0, ↓reduceDIte]
         have h1 : ¬ e.1 + 1 = 0 := by omega
         simp only [h1, ↓reduceDIte]; omega)⟩
  refine ⟨⟨fromQ, toQ, hright, hleft⟩, eEquiv, fun e ↦ ?_⟩
  change thetaPathEnds (l₁ - 1) l₂ l₃ (eEquiv e) = Sym2.map fromQ ((G.contractEdge e₀).ends e)
  rw [Multigraph.contractEdge_ends, Sym2.map_map]
  have hne : e.1.1 ≠ 1 := fun h ↦ e.2 (Fin.ext h)
  have heLt : e.1.1 < l₁ + l₂ + l₃ := e.1.isLt
  have hmap : ∀ (a : ℕ) (ha : a < N) (b : ℕ) (hb : b < N'),
      (a < 3 ∧ b = a) ∨ (a = 3 ∧ b = 2) ∨ (3 < a ∧ b + 1 = a) →
      (⟨b, hb⟩ : Fin N') = (fromQ ∘ q) ⟨a, ha⟩ := by
    intro a ha b hb h
    apply Fin.ext
    change b = (if hx : a < 3 then (⟨a, by omega⟩ : Fin N') else ⟨a - 1, by omega⟩).1
    rcases h with ⟨h1, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2⟩
    · simp only [h1, ↓reduceDIte]
    · have : ¬ (3 : ℕ) < 3 := by omega
      simp only [this, ↓reduceDIte]
    · have : ¬ a < 3 := by omega
      simp only [this, ↓reduceDIte]; omega
  have hmap_shift : ∀ (off len k : ℕ) (hoff : 4 ≤ off) (hlen : 1 ≤ len) (hk : k ≤ len)
      (h1 : thetaPathVert off len k < N) (h2 : thetaPathVert (off - 1) len k < N'),
      (⟨thetaPathVert (off - 1) len k, h2⟩ : Fin N') =
        (fromQ ∘ q) ⟨thetaPathVert off len k, h1⟩ := by
    intro off len k hoff hlen hk h1 h2
    apply hmap
    by_cases h0 : k = 0
    · left; simp [thetaPathVert, h0]
    · by_cases hl : k = len
      · have hlen0 : len ≠ 0 := by omega
        left; simp [thetaPathVert, hl, hlen0]
      · right; right; simp only [thetaPathVert, h0, hl, ↓reduceIte]; omega
  change thetaPathEnds (l₁ - 1) l₂ l₃ (eEquiv e) =
    Sym2.map (fromQ ∘ q) (thetaPathEnds l₁ l₂ l₃ e.1)
  by_cases h0 : e.1.1 = 0
  · have heEq : eEquiv e = ⟨0, by omega⟩ := Fin.ext (by
      change (if he0 : e.1.1 = 0 then (⟨0, by omega⟩ : Fin (l₁ - 1 + l₂ + l₃))
        else ⟨e.1.1 - 1, by omega⟩).1 = 0
      simp only [h0, ↓reduceDIte])
    rw [heEq]
    have ha : (0 : ℕ) < l₁ - 1 := by omega
    have hb : e.1.1 < l₁ := by omega
    dsimp only [thetaPathEnds]; simp only [ha, hb, ↓reduceDIte, Sym2.map_mk]
    refine congrArg₂ (fun x y ↦ s(x, y)) (hmap _ _ _ _ ?_) (hmap _ _ _ _ ?_)
    · left; simp [thetaPathVert, h0]
    · left
      have h10 : ¬ (0 + 1 : ℕ) = 0 := by omega
      have h1l : ¬ (0 + 1 : ℕ) = l₁ - 1 := by omega
      have h20 : ¬ e.1.1 + 1 = 0 := by omega
      have h2l : ¬ e.1.1 + 1 = l₁ := by omega
      simp only [thetaPathVert, h10, h1l, h20, h2l, ↓reduceIte]; omega
  · have heEq : eEquiv e = ⟨e.1.1 - 1, by omega⟩ := Fin.ext (by
      change (if he0 : e.1.1 = 0 then (⟨0, by omega⟩ : Fin (l₁ - 1 + l₂ + l₃))
        else ⟨e.1.1 - 1, by omega⟩).1 = e.1.1 - 1
      simp only [h0, ↓reduceDIte])
    rw [heEq]
    by_cases h1 : e.1.1 < l₁
    · have ha : e.1.1 - 1 < l₁ - 1 := by omega
      dsimp only [thetaPathEnds]; simp only [h1, ha, ↓reduceDIte, Sym2.map_mk]
      refine congrArg₂ (fun x y ↦ s(x, y)) (hmap _ _ _ _ ?_) (hmap _ _ _ _ ?_)
      · have hne0 : e.1.1 ≠ 0 := h0
        have hnel : e.1.1 ≠ l₁ := by omega
        have hne0' : e.1.1 - 1 ≠ 0 := by omega
        have hnel' : e.1.1 - 1 ≠ l₁ - 1 := by omega
        simp only [thetaPathVert, hne0, hnel, hne0', hnel', ↓reduceIte]; omega
      · have hne0 : e.1.1 + 1 ≠ 0 := by omega
        have hne0' : e.1.1 - 1 + 1 ≠ 0 := by omega
        by_cases hlast : e.1.1 + 1 = l₁
        · have hlast' : e.1.1 - 1 + 1 = l₁ - 1 := by omega
          have hl0 : l₁ ≠ 0 := by omega
          have hl0' : l₁ - 1 ≠ 0 := by omega
          left; simp [thetaPathVert, hlast, hlast', hl0, hl0']
        · have hlast' : ¬ e.1.1 - 1 + 1 = l₁ - 1 := by omega
          right; right; simp only [thetaPathVert, hne0, hne0', hlast, hlast', ↓reduceIte]; omega
    · by_cases h2 : e.1.1 < l₁ + l₂
      · have ha : ¬ e.1.1 - 1 < l₁ - 1 := by omega
        have hb : e.1.1 - 1 < l₁ - 1 + l₂ := by omega
        dsimp only [thetaPathEnds]; simp only [h1, h2, ha, hb, ↓reduceDIte, Sym2.map_mk]
        have hk : e.1.1 - 1 - (l₁ - 1) = e.1.1 - l₁ := by omega
        have hoff : 2 + (l₁ - 1 - 1) = 2 + (l₁ - 1) - 1 := by omega
        simp only [hk, hoff]
        exact congrArg₂ (fun x y ↦ s(x, y))
          (hmap_shift (2 + (l₁ - 1)) l₂ (e.1.1 - l₁) (by omega) (by omega) (by omega) _ _)
          (hmap_shift (2 + (l₁ - 1)) l₂ (e.1.1 - l₁ + 1) (by omega) (by omega) (by omega) _ _)
      · have ha : ¬ e.1.1 - 1 < l₁ - 1 := by omega
        have hb : ¬ e.1.1 - 1 < l₁ - 1 + l₂ := by omega
        dsimp only [thetaPathEnds]; simp only [h1, h2, ha, hb, ↓reduceDIte, Sym2.map_mk]
        have hk : e.1.1 - 1 - (l₁ - 1) - l₂ = e.1.1 - l₁ - l₂ := by omega
        have hoff : 2 + (l₁ - 1 - 1) + (l₂ - 1) = 2 + (l₁ - 1) + (l₂ - 1) - 1 := by omega
        simp only [hk, hoff]
        exact congrArg₂ (fun x y ↦ s(x, y))
          (hmap_shift (2 + (l₁ - 1) + (l₂ - 1)) l₃ (e.1.1 - l₁ - l₂) (by omega) (by omega)
            (by omega) _ _)
          (hmap_shift (2 + (l₁ - 1) + (l₂ - 1)) l₃ (e.1.1 - l₁ - l₂ + 1) (by omega) (by omega)
            (by omega) _ _)

/-- Any `thetaPathGraph l₁ l₂ l₃` (`l₁, l₂, l₃ ≥ 1`) contains one of `obs2Graph 0 .. obs2Graph 3`
as a weak topological minor. -/
theorem exists_weakTopMinor_obs2_of_thetaPathGraph (l₁ l₂ l₃ : ℕ)
    (h₁ : 1 ≤ l₁) (h₂ : 1 ≤ l₂) (h₃ : 1 ≤ l₃) :
    ∃ i : Fin 4, WeakTopMinor (obs2Graph i) (thetaPathGraph l₁ l₂ l₃) := by
  have hred : ∀ s l₁ l₂ l₃, 1 ≤ l₁ → 1 ≤ l₂ → 1 ≤ l₃ → l₁ + l₂ + l₃ = s →
      ∃ a b c, 1 ≤ a ∧ a ≤ 2 ∧ 1 ≤ b ∧ b ≤ 2 ∧ 1 ≤ c ∧ c ≤ 2 ∧
        WeakTopMinor (thetaPathGraph a b c) (thetaPathGraph l₁ l₂ l₃) := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro l₁ l₂ l₃ h₁ h₂ h₃ hs
      by_cases h1 : 3 ≤ l₁
      · obtain ⟨a, b, c, ha1, ha2, hb1, hb2, hc1, hc2, hwtp⟩ :=
          ih (l₁ - 1 + l₂ + l₃) (by omega) (l₁ - 1) l₂ l₃ (by omega) h₂ h₃ rfl
        exact ⟨a, b, c, ha1, ha2, hb1, hb2, hc1, hc2,
          hwtp.trans (thetaPathGraph_shrink1 l₁ l₂ l₃ h1)⟩
      · by_cases h2 : 3 ≤ l₂
        · obtain ⟨a, b, c, ha1, ha2, hb1, hb2, hc1, hc2, hwtp⟩ :=
            ih (l₂ - 1 + l₁ + l₃) (by omega) (l₂ - 1) l₁ l₃ (by omega) h₁ h₃ rfl
          obtain ⟨iso⟩ := thetaPathGraph_iso_swap12 l₂ l₁ l₃
          exact ⟨a, b, c, ha1, ha2, hb1, hb2, hc1, hc2,
            (hwtp.trans (thetaPathGraph_shrink1 l₂ l₁ l₃ h2)).trans
              (WeakTopMinor.of_iso iso)⟩
        · by_cases h3 : 3 ≤ l₃
          · obtain ⟨a, b, c, ha1, ha2, hb1, hb2, hc1, hc2, hwtp⟩ :=
              ih (l₃ - 1 + l₁ + l₂) (by omega) (l₃ - 1) l₁ l₂ (by omega) h₁ h₂ rfl
            obtain ⟨iso1⟩ := thetaPathGraph_iso_swap12 l₃ l₁ l₂
            obtain ⟨iso2⟩ := thetaPathGraph_iso_swap23 l₁ l₃ l₂
            exact ⟨a, b, c, ha1, ha2, hb1, hb2, hc1, hc2,
              ((hwtp.trans (thetaPathGraph_shrink1 l₃ l₁ l₂ h3)).trans
                (WeakTopMinor.of_iso iso1)).trans (WeakTopMinor.of_iso iso2)⟩
          · exact ⟨l₁, l₂, l₃, h₁, by omega, h₂, by omega, h₃, by omega, WeakTopMinor.refl _⟩
  obtain ⟨a, b, c, ha1, ha2, hb1, hb2, hc1, hc2, hwtp⟩ :=
    hred (l₁ + l₂ + l₃) l₁ l₂ l₃ h₁ h₂ h₃ rfl
  interval_cases a <;> interval_cases b <;> interval_cases c
  · exact ⟨0, hwtp⟩
  · obtain ⟨iso1⟩ := thetaPathGraph_iso_swap12 2 1 1
    obtain ⟨iso2⟩ := thetaPathGraph_iso_swap23 1 2 1
    exact ⟨1, (WeakTopMinor.of_iso iso1).trans ((WeakTopMinor.of_iso iso2).trans hwtp)⟩
  · obtain ⟨iso⟩ := thetaPathGraph_iso_swap12 2 1 1
    exact ⟨1, (WeakTopMinor.of_iso iso).trans hwtp⟩
  · obtain ⟨iso1⟩ := thetaPathGraph_iso_swap23 2 2 1
    obtain ⟨iso2⟩ := thetaPathGraph_iso_swap12 2 1 2
    exact ⟨2, (WeakTopMinor.of_iso iso1).trans ((WeakTopMinor.of_iso iso2).trans hwtp)⟩
  · exact ⟨1, hwtp⟩
  · obtain ⟨iso⟩ := thetaPathGraph_iso_swap23 2 2 1
    exact ⟨2, (WeakTopMinor.of_iso iso).trans hwtp⟩
  · exact ⟨2, hwtp⟩
  · exact ⟨3, hwtp⟩

/-- Every `thetaPathGraph l₁ l₂ l₃` (`l₁, l₂, l₃ ≥ 1`) has edge-treewidth at least `3`. -/
theorem three_le_etw_thetaPathGraph (l₁ l₂ l₃ : ℕ) (h₁ : 1 ≤ l₁) (h₂ : 1 ≤ l₂) (h₃ : 1 ≤ l₃) :
    3 ≤ etw (thetaPathGraph l₁ l₂ l₃).graph := by
  classical
  let G := (thetaPathGraph l₁ l₂ l₃).graph
  let N := 2 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1)
  rcases hasEtwLe_iff.mp (hasEtwLe_etw G) with ⟨n, L, hL⟩
  have hpath_cut : ∀ (S : Set (Fin N)) (off len eoff : ℕ) (hlen : 1 ≤ len)
      (hN : off + (len - 1) ≤ N) (hE : eoff + len ≤ l₁ + l₂ + l₃)
      (hends : ∀ k (hk : k < len),
        G.ends (⟨eoff + k, by omega⟩ : Fin (l₁ + l₂ + l₃)) =
          s((⟨thetaPathVert off len k, thetaPathVert_lt (by omega) hN (by omega)⟩ : Fin N),
            (⟨thetaPathVert off len (k + 1), thetaPathVert_lt (by omega) hN (by omega)⟩ : Fin N))),
      ((⟨0, by omega⟩ : Fin N) ∉ S ∧ (⟨1, by omega⟩ : Fin N) ∈ S) ∨
      ((⟨0, by omega⟩ : Fin N) ∈ S ∧ (⟨1, by omega⟩ : Fin N) ∉ S) →
      ∃ k, ∃ (_ : k < len), (⟨eoff + k, by omega⟩ : Fin (l₁ + l₂ + l₃)) ∈ edgeCut G S := by
    intro S off len eoff hlen hN hE hends hsep
    have hstep : ∀ (P : Fin N → Prop) (hP0 : P ⟨0, by omega⟩) (hP1 : ¬ P ⟨1, by omega⟩),
        ∃ k, ∃ (_ : k < len),
          P ⟨thetaPathVert off len k, thetaPathVert_lt (by omega) hN (by omega)⟩ ∧
          ¬ P ⟨thetaPathVert off len (k + 1), thetaPathVert_lt (by omega) hN (by omega)⟩ := by
      intro P hP0 hP1
      by_contra hall; push Not at hall
      have hind : ∀ k (hk : k ≤ len),
          P ⟨thetaPathVert off len k, thetaPathVert_lt hk hN (by omega)⟩ := by
        intro k
        induction k with
        | zero => intro _; simpa [thetaPathVert] using hP0
        | succ m ihm => intro hk; exact hall m (by omega) (ihm (by omega))
      have h1 := hind len le_rfl
      have heq : (⟨thetaPathVert off len len, thetaPathVert_lt le_rfl hN (by omega)⟩ : Fin N) =
          ⟨1, by omega⟩ := Fin.ext (by dsimp only [thetaPathVert]; split_ifs <;> omega)
      exact hP1 (heq ▸ h1)
    rcases hsep with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · obtain ⟨k, hk, hk0, hk1⟩ := hstep (fun v ↦ v ∉ S) h0 (not_not.mpr h1)
      exact ⟨k, hk, mem_edgeCut_iff.mpr ⟨_, not_not.mp hk1, _, hk0,
        (G.isLink_iff).mpr ((hends k hk).trans Sym2.eq_swap)⟩⟩
    · obtain ⟨k, hk, hk0, hk1⟩ := hstep (fun v ↦ v ∈ S) h0 h1
      exact ⟨k, hk, mem_edgeCut_iff.mpr ⟨_, hk0, _, hk1, (G.isLink_iff).mpr (hends k hk)⟩⟩
  let u0 : Fin N := ⟨0, by omega⟩
  let u1 : Fin N := ⟨1, by omega⟩
  have hne01 : L.symm u0 ≠ L.symm u1 :=
    L.symm.injective.ne (by
      intro h; have hv := congrArg Fin.val h; dsimp only [u0, u1] at hv; omega)
  have hmain : ∀ (j : Fin n),
      ((u0 ∉ layoutComp G L j ∧ u1 ∈ layoutComp G L j) ∨
       (u0 ∈ layoutComp G L j ∧ u1 ∉ layoutComp G L j)) →
      3 ≤ (edgeCut G (layoutComp G L j)).ncard := by
    intro j hsep
    obtain ⟨k1, hk1, he1⟩ := hpath_cut (layoutComp G L j) 2 l₁ 0 h₁ (by omega) (by omega)
      (fun k hk ↦ by
        change thetaPathEnds l₁ l₂ l₃ ⟨0 + k, _⟩ = _
        dsimp only [thetaPathEnds]; simp only [zero_add, hk, ↓reduceDIte]; rfl) hsep
    obtain ⟨k2, hk2, he2⟩ := hpath_cut (layoutComp G L j) (2 + (l₁ - 1)) l₂ l₁ h₂ (by omega)
      (by omega)
      (fun k hk ↦ by
        change thetaPathEnds l₁ l₂ l₃ ⟨l₁ + k, _⟩ = _
        have ha : ¬ l₁ + k < l₁ := by omega
        have hb : l₁ + k < l₁ + l₂ := by omega
        dsimp only [thetaPathEnds]
        simp only [ha, hb, ↓reduceDIte, Nat.add_sub_cancel_left]; rfl) hsep
    obtain ⟨k3, hk3, he3⟩ := hpath_cut (layoutComp G L j) (2 + (l₁ - 1) + (l₂ - 1)) l₃ (l₁ + l₂) h₃
      (by omega) (by omega)
      (fun k hk ↦ by
        change thetaPathEnds l₁ l₂ l₃ ⟨l₁ + l₂ + k, _⟩ = _
        have ha : ¬ l₁ + l₂ + k < l₁ := by omega
        have hb : ¬ l₁ + l₂ + k < l₁ + l₂ := by omega
        have hsub : l₁ + l₂ + k - l₁ - l₂ = k := by omega
        dsimp only [thetaPathEnds]; simp only [ha, hb, ↓reduceDIte, hsub]; rfl) hsep
    let e1 : Fin (l₁ + l₂ + l₃) := ⟨0 + k1, by omega⟩
    let e2 : Fin (l₁ + l₂ + l₃) := ⟨l₁ + k2, by omega⟩
    let e3 : Fin (l₁ + l₂ + l₃) := ⟨l₁ + l₂ + k3, by omega⟩
    have h12 : e1 ≠ e2 := fun h ↦ by have := congrArg Fin.val h; dsimp only [e1, e2] at this; omega
    have h13 : e1 ≠ e3 := fun h ↦ by have := congrArg Fin.val h; dsimp only [e1, e3] at this; omega
    have h23 : e2 ≠ e3 := fun h ↦ by have := congrArg Fin.val h; dsimp only [e2, e3] at this; omega
    calc 3 = ({e1, e2, e3} : Set (Fin (l₁ + l₂ + l₃))).ncard := by
          rw [Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23]
      _ ≤ (edgeCut G (layoutComp G L j)).ncard := Set.ncard_le_ncard (by
          intro e he; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
          rcases he with rfl | rfl | rfl
          · exact he1
          · exact he2
          · exact he3) (Set.toFinite _)
  rcases lt_or_gt_of_ne hne01 with hlt | hgt
  · have h1 : u1 ∈ layoutComp G L (L.symm u1) := by
      have h : L (L.symm u1) ∈ layoutComp G L (L.symm u1) :=
        mem_layoutComp_iff.mpr ⟨self_mem_layoutSuffix L _, Reachable.refl _⟩
      rwa [L.apply_symm_apply] at h
    have h0 : u0 ∉ layoutComp G L (L.symm u1) := fun h ↦
      not_lt.mpr (mem_layoutSuffix_iff.mp (mem_layoutComp_iff.mp h).1) hlt
    exact (hmain (L.symm u1) (Or.inl ⟨h0, h1⟩)).trans
      (by rw [← deltaEC_eq]; exact (le_layoutCost (deltaEC G L) _).trans hL)
  · have h0 : u0 ∈ layoutComp G L (L.symm u0) := by
      have h : L (L.symm u0) ∈ layoutComp G L (L.symm u0) :=
        mem_layoutComp_iff.mpr ⟨self_mem_layoutSuffix L _, Reachable.refl _⟩
      rwa [L.apply_symm_apply] at h
    have h1 : u1 ∉ layoutComp G L (L.symm u0) := fun h ↦
      not_lt.mpr (mem_layoutSuffix_iff.mp (mem_layoutComp_iff.mp h).1) hgt
    exact (hmain (L.symm u0) (Or.inr ⟨h0, h1⟩)).trans
      (by rw [← deltaEC_eq]; exact (le_layoutCost (deltaEC G L) _).trans hL)

/-- For `l₁, l₂, l₃ ∈ {1, 2}`, `etw(thetaPathGraph l₁ l₂ l₃) ≤ 3`. -/
theorem etw_thetaPathGraph_le_three (l₁ l₂ l₃ : ℕ)
    (h₁ : 1 ≤ l₁) (h₁' : l₁ ≤ 2) (h₂ : 1 ≤ l₂) (h₂' : l₂ ≤ 2) (h₃ : 1 ≤ l₃) (h₃' : l₃ ≤ 2) :
    etw (thetaPathGraph l₁ l₂ l₃).graph ≤ 3 := by
  classical
  let G := (thetaPathGraph l₁ l₂ l₃).graph
  let N := 2 + (l₁ - 1) + (l₂ - 1) + (l₃ - 1)
  rw [etw_le_iff]
  let f : Fin N → Fin N := fun i ↦
    if i.1 = 0 then ⟨0, by omega⟩
    else if h : i.1 + 1 < N then ⟨i.1 + 1, h⟩
    else ⟨1, by omega⟩
  let g : Fin N → Fin N := fun v ↦
    if v.1 = 0 then ⟨0, by omega⟩
    else if v.1 = 1 then ⟨N - 1, by omega⟩
    else ⟨v.1 - 1, by have : v.1 < N := v.isLt; omega⟩
  let L : Fin N ≃ Fin N := ⟨f, g,
    fun i ↦ Fin.ext (by
      have hi : i.1 < N := i.isLt; dsimp only [f]
      by_cases h0 : i.1 = 0
      · simp [h0, g]
      · by_cases h1 : i.1 + 1 < N
        · simp only [h0, h1, ↓reduceIte, ↓reduceDIte, g]
          have ha : ¬ i.1 + 1 = 0 := by omega
          have hb : ¬ i.1 + 1 = 1 := by omega
          simp only [ha, hb, ↓reduceIte]; omega
        · simp only [h0, h1, ↓reduceIte, ↓reduceDIte, g]
          simp only [one_ne_zero, ↓reduceIte]; omega),
    fun v ↦ Fin.ext (by
      have hv : v.1 < N := v.isLt; dsimp only [g]
      by_cases h0 : v.1 = 0
      · simp [h0, f]
      · by_cases h1 : v.1 = 1
        · simp only [h1, one_ne_zero, ↓reduceIte, f]
          have ha : ¬ N - 1 = 0 := by omega
          have hb : ¬ N - 1 + 1 < N := by omega
          simp only [ha, hb, ↓reduceIte, ↓reduceDIte]
        · simp only [h0, h1, ↓reduceIte, f]
          have ha : ¬ v.1 - 1 = 0 := by omega
          have hb : v.1 - 1 + 1 < N := by omega
          simp only [ha, hb, ↓reduceIte, ↓reduceDIte]; omega)⟩
  refine hasEtwLe_iff.mpr ⟨N, L, layoutCost_le_iff.mpr fun i ↦ ?_⟩
  rw [deltaEC_eq]
  by_cases hi0 : i.1 = 0
  · have hS0 : layoutSuffix L i = Set.univ := by
      ext v; simp only [mem_layoutSuffix_iff, Set.mem_univ, iff_true]
      exact (Nat.le_of_eq hi0).trans (Nat.zero_le _)
    have hcut : edgeCut G (layoutComp G L i) = ∅ := by
      ext e; simp only [mem_edgeCut_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro a ha b hb hlink; apply hb
      have hab : (G.toSimpleGraph.induce (layoutSuffix L i)).Adj
          ⟨a, (mem_layoutComp_iff.mp ha).1⟩ ⟨b, hS0.symm ▸ Set.mem_univ b⟩ :=
        (Multigraph.toSimpleGraph_adj _).mpr
          ((G.adj_iff).mpr ⟨(thetaPathGraph l₁ l₂ l₃).loopless.ne_of_isLink hlink, e,
            hlink.ends_eq⟩)
      exact mem_layoutComp_iff.mpr
        ⟨hS0.symm ▸ Set.mem_univ b, (mem_layoutComp_iff.mp ha).2.trans hab.reachable⟩
    rw [hcut, Set.ncard_empty]; omega
  · have hcomp_eq : layoutComp G L i = layoutSuffix L i := by
      have h1_mem : (⟨1, by omega⟩ : Fin N) ∈ layoutSuffix L i := by
        rw [mem_layoutSuffix_iff]; change i.1 ≤ (g ⟨1, by omega⟩).1
        have hi : i.1 < N := i.isLt
        dsimp only [g]; simp only [one_ne_zero, ↓reduceIte]; omega
      have hadj1 : ∀ v : Fin N, v ∈ layoutSuffix L i → v ≠ (⟨1, by omega⟩ : Fin N) →
          G.Adj v (⟨1, by omega⟩ : Fin N) := by
        intro v hv hne1
        have hv0 : v.1 ≠ 0 := by
          intro h0; have := mem_layoutSuffix_iff.mp hv
          change i.1 ≤ (g v).1 at this; dsimp only [g] at this
          simp only [h0, ↓reduceIte] at this; omega
        have hv1 : v.1 ≠ 1 := fun h ↦ hne1 (Fin.ext h)
        have hvLt : v.1 < N := v.isLt
        refine (G.adj_iff).mpr ⟨hne1, ?_⟩
        by_cases h1v : v.1 < 2 + (l₁ - 1)
        · refine ⟨(⟨1, by omega⟩ : Fin (l₁ + l₂ + l₃)), ?_⟩
          change thetaPathEnds l₁ l₂ l₃ ⟨1, by omega⟩ = s(v, (⟨1, by omega⟩ : Fin N))
          have hlt1 : 1 < l₁ := by omega
          dsimp only [thetaPathEnds]; simp only [hlt1, ↓reduceDIte]
          refine congrArg₂ (fun x y ↦ s(x, y)) ?_ ?_
          · exact Fin.ext (by
              have hl1 : l₁ = 2 := by omega
              have hv2 : v.1 = 2 := by omega
              change thetaPathVert 2 l₁ 1 = v.1
              rw [hl1, hv2]; rfl)
          · exact Fin.ext (by
              change thetaPathVert 2 l₁ (1 + 1) = 1
              dsimp only [thetaPathVert]; split_ifs <;> omega)
        · by_cases h2v : v.1 < 2 + (l₁ - 1) + (l₂ - 1)
          · refine ⟨(⟨l₁ + 1, by omega⟩ : Fin (l₁ + l₂ + l₃)), ?_⟩
            change thetaPathEnds l₁ l₂ l₃ ⟨l₁ + 1, by omega⟩ = s(v, (⟨1, by omega⟩ : Fin N))
            have ha : ¬ l₁ + 1 < l₁ := by omega
            have hb : l₁ + 1 < l₁ + l₂ := by omega
            dsimp only [thetaPathEnds]; simp only [ha, hb, ↓reduceDIte]
            refine congrArg₂ (fun x y ↦ s(x, y)) ?_ ?_
            · exact Fin.ext (by
                change thetaPathVert (2 + (l₁ - 1)) l₂ (l₁ + 1 - l₁) = v.1
                dsimp only [thetaPathVert]; split_ifs <;> omega)
            · exact Fin.ext (by
                change thetaPathVert (2 + (l₁ - 1)) l₂ (l₁ + 1 - l₁ + 1) = 1
                dsimp only [thetaPathVert]; split_ifs <;> omega)
          · refine ⟨(⟨l₁ + l₂ + 1, by omega⟩ : Fin (l₁ + l₂ + l₃)), ?_⟩
            change thetaPathEnds l₁ l₂ l₃ ⟨l₁ + l₂ + 1, by omega⟩ = s(v, (⟨1, by omega⟩ : Fin N))
            have ha : ¬ l₁ + l₂ + 1 < l₁ := by omega
            have hb : ¬ l₁ + l₂ + 1 < l₁ + l₂ := by omega
            dsimp only [thetaPathEnds]; simp only [ha, hb, ↓reduceDIte]
            refine congrArg₂ (fun x y ↦ s(x, y)) ?_ ?_
            · exact Fin.ext (by
                change thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (l₁ + l₂ + 1 - l₁ - l₂) = v.1
                dsimp only [thetaPathVert]; split_ifs <;> omega)
            · exact Fin.ext (by
                change thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃
                  (l₁ + l₂ + 1 - l₁ - l₂ + 1) = 1
                dsimp only [thetaPathVert]; split_ifs <;> omega)
      have hreach1 : ∀ v (hv : v ∈ layoutSuffix L i),
          (G.toSimpleGraph.induce (layoutSuffix L i)).Reachable ⟨v, hv⟩
            ⟨⟨1, by omega⟩, h1_mem⟩ := by
        intro v hv
        by_cases h1 : v = ⟨1, by omega⟩
        · subst h1; exact Reachable.refl _
        · have hadj' : (G.toSimpleGraph.induce (layoutSuffix L i)).Adj ⟨v, hv⟩
              ⟨⟨1, by omega⟩, h1_mem⟩ := (Multigraph.toSimpleGraph_adj _).mpr (hadj1 v hv h1)
          exact hadj'.reachable
      ext v
      exact ⟨fun h ↦ (mem_layoutComp_iff.mp h).1, fun hv ↦
        mem_layoutComp_iff.mpr ⟨hv, (hreach1 _ (self_mem_layoutSuffix L i)).trans
          (hreach1 v hv).symm⟩⟩
    rw [hcomp_eq]
    let pathOf : Fin (l₁ + l₂ + l₃) → Fin 3 := fun e ↦
      if e.1 < l₁ then 0 else if e.1 < l₁ + l₂ then 1 else 2
    have hinj : Set.InjOn pathOf (edgeCut G (layoutSuffix L i)) := by
      intro e₁ he₁ e₂ he₂ hp
      have h0_out : (⟨0, by omega⟩ : Fin N) ∉ layoutSuffix L i := by
        rw [mem_layoutSuffix_iff]; change ¬ i.1 ≤ (g ⟨0, by omega⟩).1; simp [g, hi0]
      have h1_in : (⟨1, by omega⟩ : Fin N) ∈ layoutSuffix L i := by
        rw [mem_layoutSuffix_iff]; change i.1 ≤ (g ⟨1, by omega⟩).1
        have hi : i.1 < N := i.isLt
        dsimp only [g]; simp only [one_ne_zero, ↓reduceIte]; omega
      have hcross_not_both : ∀ (w : Fin N) (ea eb : Fin (l₁ + l₂ + l₃)),
          G.ends ea = s(⟨0, by omega⟩, w) → G.ends eb = s(w, ⟨1, by omega⟩) →
          ea ∈ edgeCut G (layoutSuffix L i) → eb ∈ edgeCut G (layoutSuffix L i) → False := by
        intro w ea eb hea heb hca hcb
        have hwa : w ∈ layoutSuffix L i := by
          rcases mem_edgeCut_iff.mp hca with ⟨a, ha, b, hb, hlink⟩
          have h := hlink.ends_eq.symm.trans hea
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (h0_out ha).elim
          · exact ha
        have hwb : w ∉ layoutSuffix L i := by
          rcases mem_edgeCut_iff.mp hcb with ⟨a, ha, b, hb, hlink⟩
          have h := hlink.ends_eq.symm.trans heb
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hb h1_in).elim
          · exact hb
        exact hwb hwa
      have h1lt : e₁.1 < l₁ + l₂ + l₃ := e₁.isLt
      have h2lt : e₂.1 < l₁ + l₂ + l₃ := e₂.isLt
      dsimp only [pathOf] at hp
      by_cases h1a : e₁.1 < l₁
      · by_cases h2a : e₂.1 < l₁
        · by_cases heq : e₁ = e₂
          · exact heq
          · exfalso
            have hl1 : l₁ = 2 := by omega
            rcases (show (e₁.1 = 0 ∧ e₂.1 = 1) ∨ (e₁.1 = 1 ∧ e₂.1 = 0) by omega) with
              ⟨h10, h21⟩ | ⟨h11, h20⟩
            · refine hcross_not_both ⟨2, by omega⟩ e₁ e₂ ?_ ?_ he₁ he₂
              · change thetaPathEnds l₁ l₂ l₃ e₁ = _
                dsimp only [thetaPathEnds]; simp only [h1a, ↓reduceDIte]
                refine congrArg₂ (fun x y ↦ s(x, y)) ?_ ?_ <;>
                  (apply Fin.ext; dsimp only [thetaPathVert]; split_ifs <;> omega)
              · change thetaPathEnds l₁ l₂ l₃ e₂ = _
                dsimp only [thetaPathEnds]; simp only [h2a, ↓reduceDIte]
                refine congrArg₂ (fun x y ↦ s(x, y)) ?_ ?_ <;>
                  (apply Fin.ext; dsimp only [thetaPathVert]; split_ifs <;> omega)
            · refine hcross_not_both ⟨2, by omega⟩ e₂ e₁ ?_ ?_ he₂ he₁
              · change thetaPathEnds l₁ l₂ l₃ e₂ = _
                dsimp only [thetaPathEnds]; simp only [h2a, ↓reduceDIte]
                refine congrArg₂ (fun x y ↦ s(x, y)) ?_ ?_ <;>
                  (apply Fin.ext; dsimp only [thetaPathVert]; split_ifs <;> omega)
              · change thetaPathEnds l₁ l₂ l₃ e₁ = _
                dsimp only [thetaPathEnds]; simp only [h1a, ↓reduceDIte]
                refine congrArg₂ (fun x y ↦ s(x, y)) ?_ ?_ <;>
                  (apply Fin.ext; dsimp only [thetaPathVert]; split_ifs <;> omega)
        · simp only [h1a, h2a, ↓reduceIte] at hp; split_ifs at hp <;> exact absurd hp (by decide)
      · by_cases h1b : e₁.1 < l₁ + l₂
        · by_cases h2a : e₂.1 < l₁
          · simp only [h1a, h1b, h2a, ↓reduceIte] at hp; exact absurd hp (by decide)
          · by_cases h2b : e₂.1 < l₁ + l₂
            · by_cases heq : e₁ = e₂
              · exact heq
              · exfalso
                have hl2 : l₂ = 2 := by omega
                rcases (show (e₁.1 = l₁ ∧ e₂.1 = l₁ + 1) ∨
                    (e₁.1 = l₁ + 1 ∧ e₂.1 = l₁) by omega) with ⟨h10, h21⟩ | ⟨h11, h20⟩
                · refine hcross_not_both ⟨2 + (l₁ - 1), by omega⟩ e₁ e₂ ?_ ?_ he₁ he₂
                  · change thetaPathEnds l₁ l₂ l₃ e₁ = _
                    dsimp only [thetaPathEnds]; simp only [h1a, h1b, ↓reduceDIte]
                    refine congrArg₂ (fun x y ↦ s(x, y)) ?_ ?_
                    · exact Fin.ext (by
                        change thetaPathVert (2 + (l₁ - 1)) l₂ (e₁.1 - l₁) = 0
                        dsimp only [thetaPathVert]; split_ifs <;> omega)
                    · exact Fin.ext (by
                        change thetaPathVert (2 + (l₁ - 1)) l₂ (e₁.1 - l₁ + 1) = 2 + (l₁ - 1)
                        rw [h10, Nat.sub_self, hl2]; rfl)
                  · change thetaPathEnds l₁ l₂ l₃ e₂ = _
                    dsimp only [thetaPathEnds]; simp only [h2a, h2b, ↓reduceDIte]
                    refine congrArg₂ (fun x y ↦ s(x, y)) ?_ ?_
                    · exact Fin.ext (by
                        change thetaPathVert (2 + (l₁ - 1)) l₂ (e₂.1 - l₁) = 2 + (l₁ - 1)
                        dsimp only [thetaPathVert]; split_ifs <;> omega)
                    · exact Fin.ext (by
                        change thetaPathVert (2 + (l₁ - 1)) l₂ (e₂.1 - l₁ + 1) = 1
                        dsimp only [thetaPathVert]; split_ifs <;> omega)
                · refine hcross_not_both ⟨2 + (l₁ - 1), by omega⟩ e₂ e₁ ?_ ?_ he₂ he₁
                  · change thetaPathEnds l₁ l₂ l₃ e₂ = _
                    dsimp only [thetaPathEnds]; simp only [h2a, h2b, ↓reduceDIte]
                    refine congrArg₂ (fun x y ↦ s(x, y)) ?_ ?_
                    · exact Fin.ext (by
                        change thetaPathVert (2 + (l₁ - 1)) l₂ (e₂.1 - l₁) = 0
                        dsimp only [thetaPathVert]; split_ifs <;> omega)
                    · exact Fin.ext (by
                        change thetaPathVert (2 + (l₁ - 1)) l₂ (e₂.1 - l₁ + 1) = 2 + (l₁ - 1)
                        rw [h20, Nat.sub_self, hl2]; rfl)
                  · change thetaPathEnds l₁ l₂ l₃ e₁ = _
                    dsimp only [thetaPathEnds]; simp only [h1a, h1b, ↓reduceDIte]
                    refine congrArg₂ (fun x y ↦ s(x, y)) ?_ ?_
                    · exact Fin.ext (by
                        change thetaPathVert (2 + (l₁ - 1)) l₂ (e₁.1 - l₁) = 2 + (l₁ - 1)
                        dsimp only [thetaPathVert]; split_ifs <;> omega)
                    · exact Fin.ext (by
                        change thetaPathVert (2 + (l₁ - 1)) l₂ (e₁.1 - l₁ + 1) = 1
                        dsimp only [thetaPathVert]; split_ifs <;> omega)
            · simp only [h1a, h1b, h2a, h2b, ↓reduceIte] at hp; exact absurd hp (by decide)
        · by_cases h2a : e₂.1 < l₁
          · simp only [h1a, h1b, h2a, ↓reduceIte] at hp; exact absurd hp (by decide)
          · by_cases h2b : e₂.1 < l₁ + l₂
            · simp only [h1a, h1b, h2a, h2b, ↓reduceIte] at hp; exact absurd hp (by decide)
            · by_cases heq : e₁ = e₂
              · exact heq
              · exfalso
                have hl3 : l₃ = 2 := by omega
                rcases (show (e₁.1 = l₁ + l₂ ∧ e₂.1 = l₁ + l₂ + 1) ∨
                    (e₁.1 = l₁ + l₂ + 1 ∧ e₂.1 = l₁ + l₂) by omega) with
                  ⟨h10, h21⟩ | ⟨h11, h20⟩
                · refine hcross_not_both ⟨2 + (l₁ - 1) + (l₂ - 1), by omega⟩ e₁ e₂ ?_ ?_ he₁ he₂
                  · change thetaPathEnds l₁ l₂ l₃ e₁ = _
                    dsimp only [thetaPathEnds]; simp only [h1a, h1b, ↓reduceDIte]
                    refine congrArg₂ (fun x y ↦ s(x, y)) ?_ ?_
                    · exact Fin.ext (by
                        change thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (e₁.1 - l₁ - l₂) = 0
                        dsimp only [thetaPathVert]; split_ifs <;> omega)
                    · exact Fin.ext (by
                        change thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (e₁.1 - l₁ - l₂ + 1) =
                          2 + (l₁ - 1) + (l₂ - 1)
                        have hsub0 : e₁.1 - l₁ - l₂ = 0 := by omega
                        rw [hsub0, hl3]; rfl)
                  · change thetaPathEnds l₁ l₂ l₃ e₂ = _
                    dsimp only [thetaPathEnds]; simp only [h2a, h2b, ↓reduceDIte]
                    refine congrArg₂ (fun x y ↦ s(x, y)) ?_ ?_
                    · exact Fin.ext (by
                        change thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (e₂.1 - l₁ - l₂) =
                          2 + (l₁ - 1) + (l₂ - 1)
                        dsimp only [thetaPathVert]; split_ifs <;> omega)
                    · exact Fin.ext (by
                        change thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (e₂.1 - l₁ - l₂ + 1) = 1
                        dsimp only [thetaPathVert]; split_ifs <;> omega)
                · refine hcross_not_both ⟨2 + (l₁ - 1) + (l₂ - 1), by omega⟩ e₂ e₁ ?_ ?_ he₂ he₁
                  · change thetaPathEnds l₁ l₂ l₃ e₂ = _
                    dsimp only [thetaPathEnds]; simp only [h2a, h2b, ↓reduceDIte]
                    refine congrArg₂ (fun x y ↦ s(x, y)) ?_ ?_
                    · exact Fin.ext (by
                        change thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (e₂.1 - l₁ - l₂) = 0
                        dsimp only [thetaPathVert]; split_ifs <;> omega)
                    · exact Fin.ext (by
                        change thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (e₂.1 - l₁ - l₂ + 1) =
                          2 + (l₁ - 1) + (l₂ - 1)
                        have hsub0 : e₂.1 - l₁ - l₂ = 0 := by omega
                        rw [hsub0, hl3]; rfl)
                  · change thetaPathEnds l₁ l₂ l₃ e₁ = _
                    dsimp only [thetaPathEnds]; simp only [h1a, h1b, ↓reduceDIte]
                    refine congrArg₂ (fun x y ↦ s(x, y)) ?_ ?_
                    · exact Fin.ext (by
                        change thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (e₁.1 - l₁ - l₂) =
                          2 + (l₁ - 1) + (l₂ - 1)
                        dsimp only [thetaPathVert]; split_ifs <;> omega)
                    · exact Fin.ext (by
                        change thetaPathVert (2 + (l₁ - 1) + (l₂ - 1)) l₃ (e₁.1 - l₁ - l₂ + 1) = 1
                        dsimp only [thetaPathVert]; split_ifs <;> omega)
    calc (edgeCut G (layoutSuffix L i)).ncard
        ≤ (Set.univ : Set (Fin 3)).ncard :=
          Set.ncard_le_ncard_of_injOn pathOf (fun _ _ ↦ Set.mem_univ _) hinj (Set.toFinite _)
      _ = 3 := by rw [Set.ncard_univ, Nat.card_fin]

/-- Each of the four graphs `obs2Graph i` (`Z_1^2, …, Z_4^2`) has edge-treewidth `3`. -/
theorem etw_obs2Graph (i : Fin 4) : etw (obs2Graph i).graph = 3 := by
  fin_cases i
  · exact le_antisymm (etw_thetaPathGraph_le_three 1 1 1 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega))
      (three_le_etw_thetaPathGraph 1 1 1 (by omega) (by omega) (by omega))
  · exact le_antisymm (etw_thetaPathGraph_le_three 2 1 1 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega))
      (three_le_etw_thetaPathGraph 2 1 1 (by omega) (by omega) (by omega))
  · exact le_antisymm (etw_thetaPathGraph_le_three 2 2 1 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega))
      (three_le_etw_thetaPathGraph 2 2 1 (by omega) (by omega) (by omega))
  · exact le_antisymm (etw_thetaPathGraph_le_three 2 2 2 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega))
      (three_le_etw_thetaPathGraph 2 2 2 (by omega) (by omega) (by omega))

end ThetaPaths

end Papers.arxiv_2112_07524
