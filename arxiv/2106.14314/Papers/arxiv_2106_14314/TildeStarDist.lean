module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Tillquist, Rafael M. Frongillo,
   and Manuel E. Lladser, "Truncated Metric Dimension for Finite Graphs", arXiv:2106.14314 (v1),
   https://arxiv.org/abs/2106.14314. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14314.TildeStarDefs

/-!
# Distances and Hub Resolving Set in $\widetilde{S}_{\beta, k}$

This module establishes exact shortest-path distance formulas and the upper-bound hub resolving
set for the tree family $\widetilde{S}_{\beta, k}$ ($\beta \ge 1$, $k \ge 1$), supporting Section
5.3 of Richard C. Tillquist, Rafael M. Frongillo, and Manuel E. Lladser, *Truncated Metric
Dimension for Finite Graphs* (`arXiv:2106.14314v1`):

1. **Exact distances to the root and non-root hubs**:
   `Papers.arxiv_2106_14314.dist_tildeStarTree_root`,
   `Papers.arxiv_2106_14314.tildeStarDistHub`, and
   `Papers.arxiv_2106_14314.dist_tildeStarTree_hub`.
2. **Upper bound via the $\beta$ hubs**:
   `Papers.arxiv_2106_14314.isTruncatedResolving_tildeStarTree_hubs` proves that
   $\{r_1, \dots, r_\beta\}$ is a $k$-truncated resolving set of $\widetilde{S}_{\beta, k}$.
3. **Pendant-branch additive distance formulas**:
   `Papers.arxiv_2106_14314.dist_tildeStarTree_pendant0_add` and
   `Papers.arxiv_2106_14314.dist_tildeStarTree_pendant_add`.

## Main declarations

* `Papers.arxiv_2106_14314.dist_tildeStarTree_root`.
* `Papers.arxiv_2106_14314.tildeStarDistHub`,
  `Papers.arxiv_2106_14314.tildeStarDistHub_def`,
  `Papers.arxiv_2106_14314.dist_tildeStarTree_hub`.
* `Papers.arxiv_2106_14314.isTruncatedResolving_tildeStarTree_hubs`.
* `Papers.arxiv_2106_14314.dist_tildeStarTree_pendant0_add`,
  `Papers.arxiv_2106_14314.dist_tildeStarTree_pendant_add`.

## Source correspondence

* `arxiv.tex` (`arXiv:2106.14314v1`):
  * Section 5.3 (``) distance identities and hub resolving set for
    $\widetilde{S}_{\beta, k}$: `Papers.arxiv_2106_14314.dist_tildeStarTree_root`,
    `Papers.arxiv_2106_14314.tildeStarDistHub`,
    `Papers.arxiv_2106_14314.dist_tildeStarTree_hub`,
    `Papers.arxiv_2106_14314.isTruncatedResolving_tildeStarTree_hubs`,
    `Papers.arxiv_2106_14314.dist_tildeStarTree_pendant0_add`,
    `Papers.arxiv_2106_14314.dist_tildeStarTree_pendant_add`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_14314

open SimpleGraph

/-! ### Exact Distances in $\widetilde{S}_{\beta, k}$ -/

section TildeStarDist

/-- Exact distance in `tildeStarTree hβ hk` from any vertex `v` to the root `hub ⟨0, _⟩` equals
`tildeStarDepth v`. -/
theorem dist_tildeStarTree_root {β k : ℕ} (hβ : 1 ≤ β) (hk : 1 ≤ k) (v : TildeStarVert β k) :
    (tildeStarTree hβ hk).dist v (.hub ⟨0, by omega⟩) = tildeStarDepth v := by
  have hT := isTree_tildeStarTree hβ hk
  apply le_antisymm
  · suffices h : ∀ d : ℕ, ∀ x : TildeStarVert β k, tildeStarDepth x = d →
        (tildeStarTree hβ hk).dist x (.hub ⟨0, by omega⟩) ≤ d from h (tildeStarDepth v) v rfl
    intro d
    induction d with
    | zero =>
      intro x hx
      cases x with
      | hub j =>
        simp only [tildeStarDepth_hub] at hx
        have hj : j = ⟨0, by omega⟩ := Fin.ext (by
          split_ifs at hx with h
          · exact h
          · simp only [tildeStarBridgeLen_def] at hx; split_ifs at hx; omega)
        rw [hj]; simp
      | pendant0 _ => simp at hx
      | pendant _ _ => simp at hx
      | bridge _ _ => simp at hx
      | branch _ _ _ => simp at hx
    | succ d ih =>
      intro x hx
      cases hp : tildeStarParent hβ hk x with
      | none =>
        cases x with
        | hub j =>
          simp only [tildeStarParent_hub] at hp
          split_ifs at hp with hj
          simp [hj] at hx
        | pendant0 _ => simp only [tildeStarParent_pendant0] at hp; split_ifs at hp
        | pendant _ _ => simp only [tildeStarParent_pendant] at hp; split_ifs at hp
        | bridge _ _ => simp only [tildeStarParent_bridge] at hp; split_ifs at hp
        | branch _ _ _ => simp only [tildeStarParent_branch] at hp; split_ifs at hp
      | some p =>
        have hdp := tildeStarDepth_parent hβ hk x p hp
        have h1 : (tildeStarTree hβ hk).dist x p = 1 :=
          dist_eq_one_iff_adj.mpr ((tildeStarTree_adj hβ hk x p).mpr (Or.inl hp))
        have htri := hT.connected.dist_triangle (u := x) (v := p) (w := .hub ⟨0, by omega⟩)
        have h2 := ih p (by omega)
        omega
  · obtain ⟨p, hp⟩ := (hT.connected v (.hub ⟨0, by omega⟩)).exists_walk_length_eq_dist
    rw [← hp]; clear hp
    generalize hr : (TildeStarVert.hub ⟨0, by omega⟩ : TildeStarVert β k) = r at p
    induction p with
    | nil => rw [← hr]; simp
    | @cons a b c hadj q ih =>
      rw [Walk.length_cons]
      have ih' := ih hr
      rcases (tildeStarTree_adj hβ hk _ _).mp hadj with h | h <;>
        have := tildeStarDepth_parent hβ hk _ _ h <;> omega

/-- Exact distance in `tildeStarTree hβ hk` from any vertex `v` to any non-root hub
`hub ⟨j.val + 1, _⟩` ($j \in \mathrm{Fin}\,(\beta - 1)$). -/
def tildeStarDistHub {β k : ℕ} (j : Fin (β - 1)) : TildeStarVert β k → ℕ
  | .hub j' =>
      if j'.val = 0 then tildeStarBridgeLen k
      else if j'.val = j.val + 1 then 0
      else 2 * tildeStarBridgeLen k
  | .pendant0 d => tildeStarBridgeLen k + d.val + 1
  | .pendant j' d =>
      if j' = j then d.val + 1
      else 2 * tildeStarBridgeLen k + d.val + 1
  | .bridge j' i =>
      if j' = j then tildeStarBridgeLen k - (i.val + 1)
      else tildeStarBridgeLen k + (i.val + 1)
  | .branch j' i d =>
      if j' = j then (tildeStarBridgeLen k - (i.val + 1)) + (d.val + 1)
      else tildeStarBridgeLen k + (i.val + 1) + (d.val + 1)

/-- Definitional expansion of `Papers.arxiv_2106_14314.tildeStarDistHub`. -/
theorem tildeStarDistHub_def {β k : ℕ} (j : Fin (β - 1)) (v : TildeStarVert β k) :
    tildeStarDistHub j v = match v with
      | .hub j' =>
          if j'.val = 0 then tildeStarBridgeLen k
          else if j'.val = j.val + 1 then 0
          else 2 * tildeStarBridgeLen k
      | .pendant0 d => tildeStarBridgeLen k + d.val + 1
      | .pendant j' d =>
          if j' = j then d.val + 1
          else 2 * tildeStarBridgeLen k + d.val + 1
      | .bridge j' i =>
          if j' = j then tildeStarBridgeLen k - (i.val + 1)
          else tildeStarBridgeLen k + (i.val + 1)
      | .branch j' i d =>
          if j' = j then (tildeStarBridgeLen k - (i.val + 1)) + (d.val + 1)
          else tildeStarBridgeLen k + (i.val + 1) + (d.val + 1) := by
  cases v <;> rfl

@[simp, grind =]
theorem tildeStarDistHub_hub {β k : ℕ} (j : Fin (β - 1)) (j' : Fin β) :
    tildeStarDistHub (k := k) j (.hub j') =
      if j'.val = 0 then tildeStarBridgeLen k
      else if j'.val = j.val + 1 then 0
      else 2 * tildeStarBridgeLen k := by rfl

@[simp, grind =]
theorem tildeStarDistHub_pendant0 {β k : ℕ} (j : Fin (β - 1)) (d : Fin (k + 1)) :
    tildeStarDistHub (β := β) j (.pendant0 d) = tildeStarBridgeLen k + d.val + 1 := by rfl

@[simp, grind =]
theorem tildeStarDistHub_pendant {β k : ℕ} (j j' : Fin (β - 1)) (d : Fin k) :
    tildeStarDistHub j (.pendant j' d) =
      if j' = j then d.val + 1
      else 2 * tildeStarBridgeLen k + d.val + 1 := by rfl

@[simp, grind =]
theorem tildeStarDistHub_bridge {β k : ℕ} (j j' : Fin (β - 1))
    (i : Fin (tildeStarBridgeLen k - 1)) :
    tildeStarDistHub j (.bridge j' i) =
      if j' = j then tildeStarBridgeLen k - (i.val + 1)
      else tildeStarBridgeLen k + (i.val + 1) := by rfl

@[simp, grind =]
theorem tildeStarDistHub_branch {β k : ℕ} (j j' : Fin (β - 1))
    (i : Fin (tildeStarBridgeLen k - 1)) (d : Fin (tildeStarSubBranchLen k (i.val + 1))) :
    tildeStarDistHub j (.branch j' i d) =
      if j' = j then (tildeStarBridgeLen k - (i.val + 1)) + (d.val + 1)
      else tildeStarBridgeLen k + (i.val + 1) + (d.val + 1) := by rfl

private lemma tildeStarDistHub_adj_le {β k : ℕ} (hβ : 1 ≤ β) (hk : 1 ≤ k) (j : Fin (β - 1))
    {a b : TildeStarVert β k} (hadj : (tildeStarTree hβ hk).Adj a b) :
    tildeStarDistHub j a ≤ tildeStarDistHub j b + 1 ∧
      tildeStarDistHub j b ≤ tildeStarDistHub j a + 1 := by
  have hL2 : 2 ≤ tildeStarBridgeLen k := by
    simp only [tildeStarBridgeLen_def]; split_ifs <;> omega
  suffices hpar : ∀ u p : TildeStarVert β k, tildeStarParent hβ hk u = some p →
      tildeStarDistHub j u ≤ tildeStarDistHub j p + 1 ∧
        tildeStarDistHub j p ≤ tildeStarDistHub j u + 1 by
    rcases (tildeStarTree_adj hβ hk _ _).mp hadj with h | h
    · exact hpar a b h
    · exact (hpar b a h).symm
  intro u p hp
  cases u with
  | hub j' =>
    simp only [tildeStarParent_hub] at hp
    split_ifs at hp with hj'
    cases hp; simp only [tildeStarDistHub_hub, tildeStarDistHub_bridge, hj', ↓reduceIte]
    have heq_iff : (⟨j'.val - 1, by omega⟩ : Fin (β - 1)) = j ↔ j'.val = j.val + 1 := by
      simp only [Fin.ext_iff]; omega
    simp only [heq_iff]
    split_ifs <;> omega
  | pendant0 d =>
    simp only [tildeStarParent_pendant0] at hp
    split_ifs at hp with hd
    · cases hp; simp only [tildeStarDistHub_pendant0, tildeStarDistHub_hub, hd, ↓reduceIte]; omega
    · cases hp; simp only [tildeStarDistHub_pendant0]; omega
  | pendant j' d =>
    simp only [tildeStarParent_pendant] at hp
    split_ifs at hp with hd
    · cases hp; simp only [tildeStarDistHub_pendant, tildeStarDistHub_hub, hd]
      have hne0 : j'.val + 1 ≠ 0 := by omega
      have heq_iff : j'.val + 1 = j.val + 1 ↔ j' = j := by simp [Fin.ext_iff]
      simp only [hne0, ↓reduceIte, heq_iff]
      split_ifs <;> omega
    · cases hp; simp only [tildeStarDistHub_pendant]; split_ifs <;> omega
  | bridge j' i =>
    simp only [tildeStarParent_bridge] at hp
    split_ifs at hp with hi
    · cases hp; simp only [tildeStarDistHub_bridge, tildeStarDistHub_hub, hi, ↓reduceIte]
      split_ifs <;> omega
    · cases hp; simp only [tildeStarDistHub_bridge]
      have hi_lt := i.isLt
      split_ifs <;> omega
  | branch j' i d =>
    simp only [tildeStarParent_branch] at hp
    split_ifs at hp with hd
    · cases hp; simp only [tildeStarDistHub_branch, tildeStarDistHub_bridge, hd]
      split_ifs <;> omega
    · cases hp; simp only [tildeStarDistHub_branch]; split_ifs <;> omega

/-- Exact distance in `tildeStarTree hβ hk` from any vertex `v` to any non-root hub
`hub ⟨j.val + 1, _⟩` ($j \in \mathrm{Fin}\,(\beta - 1)$) equals `tildeStarDistHub j v`. -/
theorem dist_tildeStarTree_hub {β k : ℕ} (hβ : 1 ≤ β) (hk : 1 ≤ k)
    (j : Fin (β - 1)) (v : TildeStarVert β k) :
    (tildeStarTree hβ hk).dist v (.hub ⟨j.val + 1, by omega⟩) = tildeStarDistHub j v := by
  have hT := isTree_tildeStarTree hβ hk
  have hL2 : 2 ≤ tildeStarBridgeLen k := by
    simp only [tildeStarBridgeLen_def]; split_ifs <;> omega
  apply le_antisymm
  · suffices h : ∀ d : ℕ, ∀ x : TildeStarVert β k, tildeStarDistHub j x = d →
        (tildeStarTree hβ hk).dist x (.hub ⟨j.val + 1, by omega⟩) ≤ d from
      h (tildeStarDistHub j v) v rfl
    intro d
    induction d with
    | zero =>
      intro x hx
      cases x with
      | hub j' =>
        simp only [tildeStarDistHub_hub] at hx
        split_ifs at hx with h1 h2
        · omega
        · have hjeq : j' = ⟨j.val + 1, by omega⟩ := Fin.ext h2
          rw [hjeq]; simp
        · omega
      | pendant0 _ => simp only [tildeStarDistHub_pendant0] at hx; omega
      | pendant _ _ => simp only [tildeStarDistHub_pendant] at hx; split_ifs at hx
      | bridge _ i =>
        simp only [tildeStarDistHub_bridge] at hx
        have := i.isLt
        split_ifs at hx; omega
      | branch _ _ _ => simp only [tildeStarDistHub_branch] at hx; split_ifs at hx
    | succ d ih =>
      intro x hx
      have hex_nbr : ∃ y : TildeStarVert β k, (tildeStarTree hβ hk).Adj x y ∧
          tildeStarDistHub j y = d := by
        cases x with
        | hub j' =>
          simp only [tildeStarDistHub_hub] at hx
          split_ifs at hx with h1 h2
          · refine ⟨.bridge j ⟨0, by omega⟩, (tildeStarTree_adj hβ hk _ _).mpr (Or.inr ?_), ?_⟩
            · simp only [tildeStarParent_bridge, ↓reduceIte]
              congr 2; exact Fin.ext h1.symm
            · simp only [tildeStarDistHub_bridge, ↓reduceIte]; omega
          · refine ⟨.bridge ⟨j'.val - 1, by omega⟩ ⟨tildeStarBridgeLen k - 2, by omega⟩,
              (tildeStarTree_adj hβ hk _ _).mpr (Or.inl (by simp [h1])), ?_⟩
            have hne : (⟨j'.val - 1, by omega⟩ : Fin (β - 1)) ≠ j := by
              intro h; apply h2; have := congrArg Fin.val h; simp only at this; omega
            simp only [tildeStarDistHub_bridge, hne, ↓reduceIte]; omega
        | pendant0 m =>
          cases hp : tildeStarParent hβ hk (.pendant0 m) with
          | none => simp only [tildeStarParent_pendant0] at hp; split_ifs at hp
          | some p =>
            refine ⟨p, (tildeStarTree_adj hβ hk _ _).mpr (Or.inl hp), ?_⟩
            simp only [tildeStarParent_pendant0] at hp
            split_ifs at hp with hm
            · cases hp
              simp only [tildeStarDistHub_pendant0] at hx
              simp only [tildeStarDistHub_hub, ↓reduceIte]; omega
            · cases hp; simp only [tildeStarDistHub_pendant0] at hx ⊢; omega
        | pendant j' m =>
          cases hp : tildeStarParent hβ hk (.pendant j' m) with
          | none => simp only [tildeStarParent_pendant] at hp; split_ifs at hp
          | some p =>
            refine ⟨p, (tildeStarTree_adj hβ hk _ _).mpr (Or.inl hp), ?_⟩
            simp only [tildeStarParent_pendant] at hp
            split_ifs at hp with hm
            · cases hp
              simp only [tildeStarDistHub_pendant] at hx
              simp only [tildeStarDistHub_hub]
              have hne0 : j'.val + 1 ≠ 0 := by omega
              have heq_iff : j'.val + 1 = j.val + 1 ↔ j' = j := by simp [Fin.ext_iff]
              simp only [hne0, ↓reduceIte, heq_iff]
              split_ifs at hx ⊢ <;> omega
            · cases hp; simp only [tildeStarDistHub_pendant] at hx ⊢; split_ifs at hx ⊢ <;> omega
        | bridge j' i =>
          by_cases hjj : j' = j
          · subst hjj
            by_cases hi_last : i.val + 1 = tildeStarBridgeLen k - 1
            · refine ⟨.hub ⟨j'.val + 1, by omega⟩,
                (tildeStarTree_adj hβ hk _ _).mpr (Or.inr ?_), ?_⟩
              · simp only [tildeStarParent_hub, show j'.val + 1 ≠ 0 by omega, ↓reduceDIte,
                  Option.some.injEq, TildeStarVert.bridge.injEq]
                exact ⟨Fin.ext (by simp), Fin.ext (by simp; omega)⟩
              · simp only [tildeStarDistHub_bridge, ↓reduceIte] at hx
                simp only [tildeStarDistHub_hub]
                have hne0 : j'.val + 1 ≠ 0 := by omega
                simp only [hne0, ↓reduceIte]; omega
            · refine ⟨.bridge j' ⟨i.val + 1, by have := i.isLt; omega⟩,
                (tildeStarTree_adj hβ hk _ _).mpr (Or.inr (by simp)), ?_⟩
              simp only [tildeStarDistHub_bridge, ↓reduceIte] at hx ⊢; have := i.isLt; omega
          · cases hp : tildeStarParent hβ hk (.bridge j' i) with
            | none => simp only [tildeStarParent_bridge] at hp; split_ifs at hp
            | some p =>
              refine ⟨p, (tildeStarTree_adj hβ hk _ _).mpr (Or.inl hp), ?_⟩
              simp only [tildeStarParent_bridge] at hp
              split_ifs at hp with hi
              · cases hp
                simp only [tildeStarDistHub_bridge, hjj, ↓reduceIte] at hx
                simp only [tildeStarDistHub_hub, ↓reduceIte]; omega
              · cases hp; simp only [tildeStarDistHub_bridge, hjj, ↓reduceIte] at hx ⊢; omega
        | branch j' i m =>
          cases hp : tildeStarParent hβ hk (.branch j' i m) with
          | none => simp only [tildeStarParent_branch] at hp; split_ifs at hp
          | some p =>
            refine ⟨p, (tildeStarTree_adj hβ hk _ _).mpr (Or.inl hp), ?_⟩
            simp only [tildeStarParent_branch] at hp
            split_ifs at hp with hm
            · cases hp
              simp only [tildeStarDistHub_branch] at hx
              simp only [tildeStarDistHub_bridge]; split_ifs at hx ⊢ <;> omega
            · cases hp; simp only [tildeStarDistHub_branch] at hx ⊢; split_ifs at hx ⊢ <;> omega
      obtain ⟨y, hadj, hy⟩ := hex_nbr
      have h1 : (tildeStarTree hβ hk).dist x y = 1 := dist_eq_one_iff_adj.mpr hadj
      have htri := hT.connected.dist_triangle (u := x) (v := y) (w := .hub ⟨j.val + 1, by omega⟩)
      have h2 := ih y hy
      omega
  · obtain ⟨p, hp⟩ := (hT.connected v (.hub ⟨j.val + 1, by omega⟩)).exists_walk_length_eq_dist
    rw [← hp]; clear hp
    generalize hr : (TildeStarVert.hub ⟨j.val + 1, by omega⟩ : TildeStarVert β k) = r at p
    induction p with
    | nil => rw [← hr]; simp
    | @cons a b _ hadj _ ih =>
      rw [Walk.length_cons]
      have ih' := ih hr
      have h1 := (tildeStarDistHub_adj_le hβ hk j hadj).1
      omega

private lemma eq_hub_of_truncatedDist_tildeStarTree_eq {β k : ℕ} (hk : 1 ≤ k)
    {j₁ : Fin β} {w : TildeStarVert β k}
    (hw0 : min (tildeStarDepth (.hub (k := k) j₁)) (k + 1) = min (tildeStarDepth w) (k + 1))
    (hwj : ∀ j : Fin (β - 1),
      min (tildeStarDistHub j (.hub (k := k) j₁)) (k + 1) = min (tildeStarDistHub j w) (k + 1)) :
    ∃ j₂, w = .hub j₂ := by
  have hL2 : 2 ≤ tildeStarBridgeLen k := by
    simp only [tildeStarBridgeLen_def]; split_ifs <;> omega
  cases w with
  | hub j₂ => exact ⟨j₂, rfl⟩
  | pendant0 d₂ =>
    by_cases h1 : j₁.val = 0
    · simp only [tildeStarDepth_hub, tildeStarDepth_pendant0, h1, ↓reduceIte] at hw0; omega
    · have hj1 := hwj ⟨j₁.val - 1, by omega⟩
      simp only [tildeStarDistHub_hub, tildeStarDistHub_pendant0, h1, ↓reduceIte,
        show j₁.val - 1 + 1 = j₁.val by omega] at hj1; omega
  | pendant j₂ d₂ =>
    by_cases h1 : j₁.val = 0
    · simp only [tildeStarDepth_hub, tildeStarDepth_pendant, h1, ↓reduceIte] at hw0; omega
    · have hj1 := hwj ⟨j₁.val - 1, by omega⟩
      simp only [tildeStarDistHub_hub, tildeStarDistHub_pendant, h1, ↓reduceIte,
        show j₁.val - 1 + 1 = j₁.val by omega] at hj1
      split_ifs at hj1 <;> omega
  | bridge j₂ i₂ =>
    by_cases h1 : j₁.val = 0
    · simp only [tildeStarDepth_hub, tildeStarDepth_bridge, h1, ↓reduceIte] at hw0; omega
    · have hj1 := hwj ⟨j₁.val - 1, by omega⟩
      simp only [tildeStarDistHub_hub, tildeStarDistHub_bridge, h1, ↓reduceIte,
        show j₁.val - 1 + 1 = j₁.val by omega] at hj1
      have := i₂.isLt
      split_ifs at hj1 <;> omega
  | branch j₂ i₂ d₂ =>
    by_cases h1 : j₁.val = 0
    · simp only [tildeStarDepth_hub, tildeStarDepth_branch, h1, ↓reduceIte] at hw0; omega
    · have hj1 := hwj ⟨j₁.val - 1, by omega⟩
      simp only [tildeStarDistHub_hub, tildeStarDistHub_branch, h1, ↓reduceIte,
        show j₁.val - 1 + 1 = j₁.val by omega] at hj1
      split_ifs at hj1 <;> omega

/-- The $\beta$ hub vertices `{hub j | j : Fin β}` form a $k$-truncated resolving set of
`tildeStarTree hβ hk`. -/
theorem isTruncatedResolving_tildeStarTree_hubs {β k : ℕ} (hβ : 1 ≤ β) (hk : 1 ≤ k) :
    IsTruncatedResolving (tildeStarTree hβ hk) k
      ((Finset.univ.image TildeStarVert.hub : Finset (TildeStarVert β k)) :
        Set (TildeStarVert β k)) := by
  have hconn := (isTree_tildeStarTree hβ hk).connected
  have hL2 : 2 ≤ tildeStarBridgeLen k := by
    simp only [tildeStarBridgeLen_def]; split_ifs <;> omega
  have hLk : k ≤ tildeStarBridgeLen k := by
    simp only [tildeStarBridgeLen_def]; split_ifs <;> omega
  rw [isTruncatedResolving_iff_dist hconn]
  refine ⟨⟨.hub ⟨0, by omega⟩, by simp⟩, fun u v heq ↦ ?_⟩
  have h0 := heq (.hub ⟨0, by omega⟩) (by simp)
  simp only [truncatedDist_def, dist_tildeStarTree_root hβ hk] at h0
  have hj_eq : ∀ j : Fin (β - 1),
      min (tildeStarDistHub j u) (k + 1) = min (tildeStarDistHub j v) (k + 1) := fun j ↦ by
    have h := heq (.hub ⟨j.val + 1, by omega⟩) (by simp)
    simpa only [truncatedDist_def, dist_tildeStarTree_hub hβ hk j] using h
  cases u with
  | hub j₁ =>
    obtain ⟨j₂, rfl⟩ := eq_hub_of_truncatedDist_tildeStarTree_eq hk h0 hj_eq
    by_cases h1 : j₁.val = 0
    · by_cases h2 : j₂.val = 0
      · exact congrArg TildeStarVert.hub (Fin.ext (by omega))
      · simp only [tildeStarDepth_hub, h1, h2, ↓reduceIte] at h0; omega
    · have hj1 := hj_eq ⟨j₁.val - 1, by omega⟩
      simp only [tildeStarDistHub_hub, h1, ↓reduceIte,
        show j₁.val - 1 + 1 = j₁.val by omega] at hj1
      split_ifs at hj1 with h2 h3
      · omega
      · exact congrArg TildeStarVert.hub (Fin.ext (by omega))
      · omega
  | pendant0 d₁ =>
    cases v with
    | hub j₂ =>
      obtain ⟨_, h⟩ := eq_hub_of_truncatedDist_tildeStarTree_eq hk h0.symm (fun j ↦ (hj_eq j).symm)
      cases h
    | pendant0 d₂ =>
      simp only [tildeStarDepth_pendant0] at h0
      have := d₁.isLt; have := d₂.isLt
      exact congrArg TildeStarVert.pendant0 (Fin.ext (by omega))
    | pendant j₂ d₂ =>
      have hj2 := hj_eq j₂
      simp only [tildeStarDistHub_pendant0, tildeStarDistHub_pendant, ↓reduceIte] at hj2
      have := d₂.isLt; omega
    | bridge j₂ i₂ =>
      have hj2 := hj_eq j₂
      simp only [tildeStarDistHub_pendant0, tildeStarDistHub_bridge, ↓reduceIte] at hj2
      have := i₂.isLt
      have hL_le : tildeStarBridgeLen k - (i₂.val + 1) ≤ k := by
        simp only [tildeStarBridgeLen_def] at *; split_ifs at * <;> omega
      omega
    | branch j₂ i₂ d₂ =>
      have hj2 := hj_eq j₂
      simp only [tildeStarDistHub_pendant0, tildeStarDistHub_branch, ↓reduceIte] at hj2
      have := d₂.isLt; simp only [tildeStarSubBranchLen_def] at this; omega
  | pendant j₁ d₁ =>
    have hj1 := hj_eq j₁
    cases v with
    | hub j₂ =>
      obtain ⟨_, h⟩ := eq_hub_of_truncatedDist_tildeStarTree_eq hk h0.symm (fun j ↦ (hj_eq j).symm)
      cases h
    | pendant0 d₂ =>
      simp only [tildeStarDistHub_pendant, tildeStarDistHub_pendant0, ↓reduceIte] at hj1
      have := d₁.isLt; omega
    | pendant j₂ d₂ =>
      simp only [tildeStarDistHub_pendant, ↓reduceIte] at hj1
      have := d₁.isLt; have := d₂.isLt
      split_ifs at hj1 with hjj
      · subst j₂; exact congrArg (TildeStarVert.pendant j₁) (Fin.ext (by omega))
      · omega
    | bridge j₂ i₂ =>
      simp only [tildeStarDepth_pendant, tildeStarDepth_bridge] at h0
      have := i₂.isLt
      have hL_lt : i₂.val + 1 ≤ k := by
        simp only [tildeStarBridgeLen_def] at *; split_ifs at * <;> omega
      omega
    | branch j₂ i₂ d₂ =>
      simp only [tildeStarDepth_pendant, tildeStarDepth_branch] at h0
      have := d₂.isLt; simp only [tildeStarSubBranchLen_def] at this; omega
  | bridge j₁ i₁ =>
    have hi1 := i₁.isLt
    have hL_le1 : i₁.val + 1 ≤ k := by
      simp only [tildeStarBridgeLen_def] at *; split_ifs at * <;> omega
    have hL_le2 : tildeStarBridgeLen k - (i₁.val + 1) ≤ k := by
      simp only [tildeStarBridgeLen_def] at *; split_ifs at * <;> omega
    have hj1 := hj_eq j₁
    cases v with
    | hub j₂ =>
      obtain ⟨_, h⟩ := eq_hub_of_truncatedDist_tildeStarTree_eq hk h0.symm (fun j ↦ (hj_eq j).symm)
      cases h
    | pendant0 d₂ =>
      simp only [tildeStarDistHub_bridge, tildeStarDistHub_pendant0, ↓reduceIte] at hj1; omega
    | pendant j₂ d₂ =>
      simp only [tildeStarDepth_bridge, tildeStarDepth_pendant] at h0; omega
    | bridge j₂ i₂ =>
      have hi2 := i₂.isLt
      simp only [tildeStarDepth_bridge] at h0
      simp only [tildeStarDistHub_bridge, ↓reduceIte] at hj1
      split_ifs at hj1 with hjj
      · subst j₂
        have hL_le2' : i₂.val + 1 ≤ k := by
          simp only [tildeStarBridgeLen_def] at *; split_ifs at * <;> omega
        exact congrArg (TildeStarVert.bridge j₁) (Fin.ext (by omega))
      · omega
    | branch j₂ i₂ d₂ =>
      have hd2 := d₂.isLt; simp only [tildeStarSubBranchLen_def] at hd2
      simp only [tildeStarDepth_bridge, tildeStarDepth_branch] at h0
      simp only [tildeStarDistHub_bridge, tildeStarDistHub_branch, ↓reduceIte] at hj1
      split_ifs at hj1 <;> omega
  | branch j₁ i₁ d₁ =>
    have hi1 := i₁.isLt
    have hd1 := d₁.isLt; simp only [tildeStarSubBranchLen_def] at hd1
    have hj1 := hj_eq j₁
    cases v with
    | hub j₂ =>
      obtain ⟨_, h⟩ := eq_hub_of_truncatedDist_tildeStarTree_eq hk h0.symm (fun j ↦ (hj_eq j).symm)
      cases h
    | pendant0 d₂ =>
      simp only [tildeStarDistHub_branch, tildeStarDistHub_pendant0, ↓reduceIte] at hj1; omega
    | pendant j₂ d₂ =>
      simp only [tildeStarDepth_branch, tildeStarDepth_pendant] at h0; omega
    | bridge j₂ i₂ =>
      have hi2 := i₂.isLt
      simp only [tildeStarDepth_branch, tildeStarDepth_bridge] at h0
      simp only [tildeStarDistHub_branch, tildeStarDistHub_bridge, ↓reduceIte] at hj1
      split_ifs at hj1 with hjj
      · have hL_le2' : tildeStarBridgeLen k - (i₂.val + 1) ≤ k := by
          simp only [tildeStarBridgeLen_def] at *; split_ifs at * <;> omega
        omega
      · omega
    | branch j₂ i₂ d₂ =>
      have hi2 := i₂.isLt
      have hd2 := d₂.isLt; simp only [tildeStarSubBranchLen_def] at hd2
      simp only [tildeStarDepth_branch] at h0
      simp only [tildeStarDistHub_branch, ↓reduceIte] at hj1
      split_ifs at hj1 with hjj
      · subst j₂
        have hi_eq : i₁ = i₂ := Fin.ext (by omega)
        subst hi_eq
        exact congrArg (TildeStarVert.branch j₁ i₁) (Fin.ext (by omega))
      · omega

/-- Additive distance formula between a vertex `u` on the root pendant path `pendant0` and any
vertex `v` outside that pendant path in `tildeStarTree hβ hk`. -/
theorem dist_tildeStarTree_pendant0_add {β k : ℕ} (hβ : 1 ≤ β) (hk : 1 ≤ k)
    {u v : TildeStarVert β k} (hu : ∃ d, u = .pendant0 d) (hv : ¬ ∃ d, v = .pendant0 d) :
    (tildeStarTree hβ hk).dist u v = tildeStarDepth u + tildeStarDepth v := by
  classical
  have hconn := (isTree_tildeStarTree hβ hk).connected
  have hle : (tildeStarTree hβ hk).dist u v ≤ tildeStarDepth u + tildeStarDepth v := by
    rw [← dist_tildeStarTree_root hβ hk u, ← dist_tildeStarTree_root hβ hk v, dist_comm (u := v)]
    exact hconn.dist_triangle
  have hge : tildeStarDepth u + tildeStarDepth v ≤ (tildeStarTree hβ hk).dist u v := by
    obtain ⟨w, hw⟩ := (hconn u v).exists_walk_length_eq_dist
    have hmem : TildeStarVert.hub ⟨0, by omega⟩ ∈ w.support := by
      obtain ⟨d, hd_mem, hd1, hd2⟩ := w.exists_boundary_dart
        {x : TildeStarVert β k | ∃ m, x = .pendant0 m} hu hv
      rcases hd1 with ⟨m, hm⟩
      have hadj' : (tildeStarTree hβ hk).Adj (.pendant0 m) d.snd := hm ▸ d.adj
      rcases (tildeStarTree_adj hβ hk _ _).mp hadj' with hp | hp
      · simp only [tildeStarParent_pendant0] at hp
        split_ifs at hp with hm0
        · injection hp with hp
          rw [hp]
          exact w.dart_snd_mem_support_of_mem_darts hd_mem
        · injection hp with hp
          exact absurd ⟨_, hp.symm⟩ hd2
      · rcases hds : d.snd with _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩
        · rw [hds] at hp; simp only [tildeStarParent_hub] at hp; split_ifs at hp; simp at hp
        · exact absurd ⟨_, hds⟩ hd2
        · rw [hds] at hp; simp only [tildeStarParent_pendant] at hp; split_ifs at hp <;> simp at hp
        · rw [hds] at hp; simp only [tildeStarParent_bridge] at hp; split_ifs at hp <;> simp at hp
        · rw [hds] at hp; simp only [tildeStarParent_branch] at hp; split_ifs at hp <;> simp at hp
    let w1 := w.takeUntil (.hub ⟨0, by omega⟩) hmem
    let w2 := w.dropUntil (.hub ⟨0, by omega⟩) hmem
    have hlen : w1.length + w2.length = w.length := by
      rw [← Walk.length_append, Walk.take_spec]
    have h1 : tildeStarDepth u ≤ w1.length :=
      (dist_tildeStarTree_root hβ hk u) ▸ dist_le w1
    have h2 : tildeStarDepth v ≤ w2.length := by
      rw [← dist_tildeStarTree_root hβ hk v, dist_comm]
      exact dist_le w2
    omega
  exact le_antisymm hle hge

/-- Additive distance formula between a vertex `u` on the `j`-th non-root pendant path
`pendant j` and any vertex `v` outside that pendant path in `tildeStarTree hβ hk`. -/
theorem dist_tildeStarTree_pendant_add {β k : ℕ} (hβ : 1 ≤ β) (hk : 1 ≤ k)
    (j : Fin (β - 1)) {u v : TildeStarVert β k} (hu : ∃ d, u = .pendant j d)
    (hv : ¬ ∃ d, v = .pendant j d) :
    (tildeStarTree hβ hk).dist u v = tildeStarDistHub j u + tildeStarDistHub j v := by
  classical
  have hconn := (isTree_tildeStarTree hβ hk).connected
  have hle : (tildeStarTree hβ hk).dist u v ≤ tildeStarDistHub j u + tildeStarDistHub j v := by
    rw [← dist_tildeStarTree_hub hβ hk j u, ← dist_tildeStarTree_hub hβ hk j v, dist_comm (u := v)]
    exact hconn.dist_triangle
  have hge : tildeStarDistHub j u + tildeStarDistHub j v ≤ (tildeStarTree hβ hk).dist u v := by
    obtain ⟨w, hw⟩ := (hconn u v).exists_walk_length_eq_dist
    have hmem : TildeStarVert.hub ⟨j.val + 1, by omega⟩ ∈ w.support := by
      obtain ⟨d, hd_mem, hd1, hd2⟩ := w.exists_boundary_dart
        {x : TildeStarVert β k | ∃ m, x = .pendant j m} hu hv
      rcases hd1 with ⟨m, hm⟩
      have hadj' : (tildeStarTree hβ hk).Adj (.pendant j m) d.snd := hm ▸ d.adj
      rcases (tildeStarTree_adj hβ hk _ _).mp hadj' with hp | hp
      · simp only [tildeStarParent_pendant] at hp
        split_ifs at hp with hm0
        · injection hp with hp
          rw [hp]
          exact w.dart_snd_mem_support_of_mem_darts hd_mem
        · injection hp with hp
          exact absurd ⟨_, hp.symm⟩ hd2
      · rcases hds : d.snd with _ | _ | ⟨j', _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩
        · rw [hds] at hp; simp only [tildeStarParent_hub] at hp; split_ifs at hp; simp at hp
        · rw [hds] at hp
          simp only [tildeStarParent_pendant0] at hp; split_ifs at hp <;> simp at hp
        · rw [hds] at hp; simp only [tildeStarParent_pendant] at hp
          split_ifs at hp with h0
          · simp at hp
          · injection hp with hp
            injection hp with hj' _
            subst hj'
            exact absurd ⟨_, hds⟩ hd2
        · rw [hds] at hp; simp only [tildeStarParent_bridge] at hp; split_ifs at hp <;> simp at hp
        · rw [hds] at hp; simp only [tildeStarParent_branch] at hp; split_ifs at hp <;> simp at hp
    let w1 := w.takeUntil (.hub ⟨j.val + 1, by omega⟩) hmem
    let w2 := w.dropUntil (.hub ⟨j.val + 1, by omega⟩) hmem
    have hlen : w1.length + w2.length = w.length := by
      rw [← Walk.length_append, Walk.take_spec]
    have h1 : tildeStarDistHub j u ≤ w1.length :=
      (dist_tildeStarTree_hub hβ hk j u) ▸ dist_le w1
    have h2 : tildeStarDistHub j v ≤ w2.length := by
      rw [← dist_tildeStarTree_hub hβ hk j v, dist_comm]
      exact dist_le w2
    omega
  exact le_antisymm hle hge

end TildeStarDist

end Papers.arxiv_2106_14314
