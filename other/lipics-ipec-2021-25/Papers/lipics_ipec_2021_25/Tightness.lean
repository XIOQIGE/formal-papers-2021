module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Razgon, "Classification of OBDD Size for
   Monotone 2-CNFs", lipics-ipec-2021-25, DOI: https://doi.org/10.4230/LIPIcs.IPEC.2021.25.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_ipec_2021_25.RectGrid
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tightness of the Quasipolynomial OBDD Bounds (`Section 5`, Skewed Grids & Theorem 22)

This module formalizes Definitions 15–18, Lemmas 19–21, and Theorem 22 of Section 5 of the source
paper, combining the rectangular/square grid results from `RectGrid.lean` with the `p, q, r`-grid
of skewed graphs (`skewedGridGraph p q r`) to show that both bounds of Theorem 14 are
asymptotically best possible:

* **Definitions 15–18**: `SkewedGridV`, `skewedGridGraph`, `horizTopSet`, `horizBotSet`,
  `horizSubgraph`.
* **Lemma 19** (`card_traces_ge_of_horiz_top`, `card_traces_ge_of_horiz_bot`,
  `card_traces_horiz_top`, `card_traces_horiz_bot`): every horizontal subgraph `H = G[U ∪ V]`
  satisfies `|TRACES_H(U)| ≥ (q + 1)^r` and `|TRACES_H(V)| ≥ (q + 1)^r`.
* **Lemma 20** (`skewedGrid_obddSize_ge_pow`, `skewedGrid_obddSize_sq_ge_card_pow`): for
  `p = 2 * r * Nat.clog 2 q`, `obddSize (φ(G)) ≥ q^r`, yielding `n^r ≤ (obddSize (φ(G)))^2`
  whenever `4 * r^2 * Nat.clog 2 q ≤ q`.
* **Lemma 21** (`skewedGrid_luMimWidth_bounds`): `r ≤ lu(G) ≤ r + 2`.
* **Theorem 22** (`theorem22_best_possible_fixed_r`, `theorem22_best_possible_classes`): both
  the fixed-`r` form (with `O(n · 2^{2r+1})` vs `n^{r/2}`) and the growing-`r` form
  (`2^{6 · lu(G)}` vs `n^{Ω(lu(G))}`).
-/

public section

namespace Papers.lipics_ipec_2021_25

section SkewedGridFamily

/-- Vertex type of the `p, q, r`-grid of skewed graphs (Definitions 15–17):
`(layer, pos) : Fin p × Fin (2 * (r * q) - 1)`, where even `pos` (`2 * (m * q + j)`) encodes the
main vertex in main interval `m : Fin r` at index `j : Fin q`, and odd `pos` encodes the
auxiliary 1-subdivision vertex between consecutive main vertices in that layer. -/
abbrev SkewedGridV (p q r : ℕ) := Fin p × Fin (2 * (r * q) - 1)

/-- The `p, q, r`-grid of skewed graphs (Definitions 15–17):
1. Within each layer `l`, the `2 * (r * q) - 1` vertices form a 1-subdivided path.
2. Between consecutive layers `l` and `l + 1`, within each main interval `m`, main vertices
   `(l, m, j)` and `(l + 1, m, k)` are adjacent iff `j ≤ k` (`SKEW`). -/
def skewedGridGraph (p q r : ℕ) : SimpleGraph (SkewedGridV p q r) where
  Adj u v :=
    (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
    (u.2.val % 2 = 0 ∧ v.2.val % 2 = 0 ∧ (u.2.val / 2) / q = (v.2.val / 2) / q ∧
      ((u.1.val + 1 = v.1.val ∧ (u.2.val / 2) % q ≤ (v.2.val / 2) % q) ∨
       (v.1.val + 1 = u.1.val ∧ (v.2.val / 2) % q ≤ (u.2.val / 2) % q)))
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2 | h2⟩ | ⟨he1, he2, hm, ⟨hl, hj⟩ | ⟨hl, hj⟩⟩
    · exact Or.inl ⟨h1.symm, Or.inr h2⟩
    · exact Or.inl ⟨h1.symm, Or.inl h2⟩
    · exact Or.inr ⟨he2, he1, hm.symm, Or.inr ⟨hl, hj⟩⟩
    · exact Or.inr ⟨he2, he1, hm.symm, Or.inl ⟨hl, hj⟩⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨_, h2 | h2⟩ | ⟨_, _, _, ⟨hl, _⟩ | ⟨hl, _⟩⟩ <;> omega⟩

/-- Position `2 * (m * q + j)` of main vertex `(m, j)` in a layer of `SkewedGridV p q r`. -/
def mainPos {q r : ℕ} (m : Fin r) (j : Fin q) : Fin (2 * (r * q) - 1) :=
  ⟨2 * (m.val * q + j.val), by
    have h1 : m.val * q + j.val < r * q := by
      calc
        m.val * q + j.val < m.val * q + q := Nat.add_lt_add_left j.isLt _
        _ = (m.val + 1) * q := by ring
        _ ≤ r * q := Nat.mul_le_mul_right q m.isLt
    omega⟩

theorem mainPos_mod_two {q r : ℕ} (m : Fin r) (j : Fin q) :
    (mainPos m j).val % 2 = 0 := by
  simp [mainPos]

theorem mainPos_div_two {q r : ℕ} (m : Fin r) (j : Fin q) :
    (mainPos m j).val / 2 = m.val * q + j.val := by
  simp [mainPos]

theorem mainPos_interval {q r : ℕ} (m : Fin r) (j : Fin q) :
    ((mainPos m j).val / 2) / q = m.val := by
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => Fin.elim0 (h ▸ j)
  rw [mainPos_div_two, Nat.mul_comm m.val q, Nat.mul_add_div hq,
    Nat.div_eq_of_lt j.isLt, Nat.add_zero]

theorem mainPos_index {q r : ℕ} (m : Fin r) (j : Fin q) :
    ((mainPos m j).val / 2) % q = j.val := by
  rw [mainPos_div_two, Nat.mul_add_mod', Nat.mod_eq_of_lt j.isLt]

theorem mainPos_injective {q r : ℕ} {m₁ m₂ : Fin r} {j₁ j₂ : Fin q}
    (h : mainPos m₁ j₁ = mainPos m₂ j₂) : m₁ = m₂ ∧ j₁ = j₂ := by
  have hm := (mainPos_interval m₁ j₁).symm.trans
    ((congrArg (fun x : Fin _ => (x.val / 2) / q) h).trans (mainPos_interval m₂ j₂))
  have hj := (mainPos_index m₁ j₁).symm.trans
    ((congrArg (fun x : Fin _ => (x.val / 2) % q) h).trans (mainPos_index m₂ j₂))
  exact ⟨Fin.ext hm, Fin.ext hj⟩

/-- Two main vertices in `skewedGridGraph p q r` are adjacent iff they lie in the same main
interval and consecutive layers with `SKEW` ordering. -/
theorem skewedGridGraph_adj_main_iff {p q r : ℕ} {l₁ l₂ : Fin p} {m₁ m₂ : Fin r} {j₁ j₂ : Fin q} :
    (skewedGridGraph p q r).Adj (l₁, mainPos m₁ j₁) (l₂, mainPos m₂ j₂) ↔
      m₁ = m₂ ∧ ((l₁.val + 1 = l₂.val ∧ j₁.val ≤ j₂.val) ∨
        (l₂.val + 1 = l₁.val ∧ j₂.val ≤ j₁.val)) := by
  simp only [skewedGridGraph, mainPos_mod_two, mainPos_interval, mainPos_index, true_and]
  constructor
  · rintro (⟨_, hstep | hstep⟩ | ⟨hm, hskew⟩)
    · have : (mainPos m₁ j₁).val % 2 = 0 := mainPos_mod_two m₁ j₁
      have : (mainPos m₂ j₂).val % 2 = 0 := mainPos_mod_two m₂ j₂
      omega
    · have : (mainPos m₁ j₁).val % 2 = 0 := mainPos_mod_two m₁ j₁
      have : (mainPos m₂ j₂).val % 2 = 0 := mainPos_mod_two m₂ j₂
      omega
    · exact ⟨Fin.ext hm, hskew⟩
  · rintro ⟨rfl, hskew⟩
    exact Or.inr ⟨rfl, hskew⟩

/-- Top forming vertex of a horizontal subgraph specified by `ℓ : Fin r → Fin q → Fin (p - 1)`
(Definition 18). -/
def horizTopV {p q r : ℕ} (ℓ : Fin r → Fin q → Fin (p - 1)) (m : Fin r) (j : Fin q) :
    SkewedGridV p q r :=
  (⟨(ℓ m j).val, by omega⟩, mainPos m j)

/-- Bottom forming vertex of a horizontal subgraph specified by `ℓ : Fin r → Fin q → Fin (p - 1)`
(Definition 18). -/
def horizBotV {p q r : ℕ} (ℓ : Fin r → Fin q → Fin (p - 1)) (m : Fin r) (j : Fin q) :
    SkewedGridV p q r :=
  (⟨(ℓ m j).val + 1, by omega⟩, mainPos m j)

/-- Top forming set `U` of the horizontal subgraph `H(ℓ)` (Definition 18). -/
def horizTopSet {p q r : ℕ} (ℓ : Fin r → Fin q → Fin (p - 1)) : Finset (SkewedGridV p q r) :=
  Finset.univ.image fun mj : Fin r × Fin q => horizTopV ℓ mj.1 mj.2

/-- Bottom forming set `V` of the horizontal subgraph `H(ℓ)` (Definition 18). -/
def horizBotSet {p q r : ℕ} (ℓ : Fin r → Fin q → Fin (p - 1)) : Finset (SkewedGridV p q r) :=
  Finset.univ.image fun mj : Fin r × Fin q => horizBotV ℓ mj.1 mj.2

theorem horizTopSet_disjoint_horizBotSet {p q r : ℕ} (ℓ : Fin r → Fin q → Fin (p - 1)) :
    Disjoint (horizTopSet ℓ) (horizBotSet ℓ) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  obtain ⟨⟨m₁, j₁⟩, _, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨⟨m₂, j₂⟩, _, heq⟩ := Finset.mem_image.mp h2
  have hpos : mainPos m₂ j₂ = mainPos m₁ j₁ := congrArg Prod.snd heq
  obtain ⟨rfl, rfl⟩ := mainPos_injective hpos
  have hlay := congrArg (fun x : SkewedGridV p q r => x.1.val) heq
  dsimp [horizTopV, horizBotV] at hlay
  omega

/-- Induced horizontal subgraph `H = G[U ∪ V]` (Definition 18). -/
def horizSubgraph {p q r : ℕ} (ℓ : Fin r → Fin q → Fin (p - 1)) :
    SimpleGraph { v : SkewedGridV p q r // v ∈ horizTopSet ℓ ∪ horizBotSet ℓ } where
  Adj u v := (skewedGridGraph p q r).Adj u.1 v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => (skewedGridGraph p q r).ne_of_adj h rfl⟩

/-- Core Lemma 19 injection (top side): for any `W` with `horizTopSet ℓ ⊆ W` and
`Disjoint (horizBotSet ℓ) W`, `|TRACES_G(W)| ≥ (q + 1)^r`. -/
theorem card_traces_ge_of_horiz_top {p q r : ℕ} (ℓ : Fin r → Fin q → Fin (p - 1))
    {W : Finset (SkewedGridV p q r)}
    (hU : horizTopSet ℓ ⊆ W) (hV : Disjoint (horizBotSet ℓ) W) :
    (q + 1) ^ r ≤ (traces (skewedGridGraph p q r) W).card := by
  classical
  -- Map each choice `c : Fin r → Option (Fin q)` to the independent subset of `horizTopSet ℓ ⊆ W`
  -- picking at most one vertex `horizTopV ℓ m j` per main interval `m`.
  let chooseSet (c : Fin r → Option (Fin q)) : Finset (SkewedGridV p q r) :=
    (Finset.univ : Finset (Fin r)).biUnion fun m =>
      match c m with
      | none => ∅
      | some j => {horizTopV ℓ m j}
  have hmem_choose : ∀ c v, v ∈ chooseSet c ↔ ∃ m j, c m = some j ∧ v = horizTopV ℓ m j := by
    intro c v
    simp only [chooseSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨m, hm⟩
      cases hcm : c m with
      | none => rw [hcm] at hm; exact absurd hm (Finset.notMem_empty _)
      | some j =>
        rw [hcm] at hm
        exact ⟨m, j, hcm, Finset.mem_singleton.mp hm⟩
    · rintro ⟨m, j, hcm, rfl⟩
      exact ⟨m, by simp [hcm]⟩
  have hisets : ∀ c, chooseSet c ∈ isets (skewedGridGraph p q r) W := by
    intro c
    rw [mem_isets]
    refine ⟨fun v hv => ?_, fun u hu v hv hadj => ?_⟩
    · obtain ⟨m, j, _, rfl⟩ := (hmem_choose c v).mp hv
      exact hU (Finset.mem_image.mpr ⟨(m, j), Finset.mem_univ _, rfl⟩)
    · obtain ⟨m₁, j₁, hcm₁, rfl⟩ := (hmem_choose c u).mp hu
      obtain ⟨m₂, j₂, hcm₂, rfl⟩ := (hmem_choose c v).mp hv
      rw [horizTopV, horizTopV, skewedGridGraph_adj_main_iff] at hadj
      obtain ⟨rfl, ⟨hlay, _⟩ | ⟨hlay, _⟩⟩ := hadj
      · rw [hcm₁] at hcm₂; injection hcm₂ with hj; subst hj; omega
      · rw [hcm₁] at hcm₂; injection hcm₂ with hj; subst hj; omega
  -- If `ℓ m j₁ > ℓ m j₂` or `(ℓ m j₁ = ℓ m j₂ ∧ j₁ < j₂)`,
  -- then `horizBotV ℓ m j₁` is adjacent to `horizTopV ℓ m j₁` and not `horizTopV ℓ m j₂`.
  have hsep : ∀ (m : Fin r) (j₁ j₂ : Fin q),
      ((ℓ m j₂).val < (ℓ m j₁).val ∨ ((ℓ m j₁).val = (ℓ m j₂).val ∧ j₁.val < j₂.val)) →
      ¬ (skewedGridGraph p q r).Adj (horizTopV ℓ m j₂) (horizBotV ℓ m j₁) := by
    intro m j₁ j₂ hord hadj
    rw [horizTopV, horizBotV, skewedGridGraph_adj_main_iff] at hadj
    rcases hadj.2 with ⟨hl, hj⟩ | ⟨hl, _⟩
    · dsimp at hl; rcases hord with h | ⟨_, h⟩ <;> omega
    · dsimp at hl; rcases hord with h | ⟨h, _⟩ <;> omega
  have hinj : Function.Injective (fun c : Fin r → Option (Fin q) =>
      trace (skewedGridGraph p q r) W (chooseSet c)) := by
    intro c₁ c₂ htr
    dsimp only at htr
    funext m
    by_contra hne
    have hbot_out : ∀ j : Fin q, horizBotV ℓ m j ∉ W := fun j =>
      Finset.disjoint_left.mp hV (Finset.mem_image.mpr ⟨(m, j), Finset.mem_univ _, rfl⟩)
    have hbot_in_trace : ∀ c j, c m = some j →
        horizBotV ℓ m j ∈ trace (skewedGridGraph p q r) W (chooseSet c) := by
      intro c j hcm
      rw [mem_trace]
      refine ⟨hbot_out j, horizTopV ℓ m j, (hmem_choose c _).mpr ⟨m, j, hcm, rfl⟩, ?_⟩
      rw [horizTopV, horizBotV, skewedGridGraph_adj_main_iff]
      exact ⟨rfl, Or.inl ⟨rfl, le_rfl⟩⟩
    have hbot_not_in_trace_none : ∀ c j, c m = none →
        horizBotV ℓ m j ∉ trace (skewedGridGraph p q r) W (chooseSet c) := by
      intro c j hcm hmem
      obtain ⟨_, u, hu, hadj⟩ := mem_trace.mp hmem
      obtain ⟨m', j', hcm', rfl⟩ := (hmem_choose c u).mp hu
      rw [horizTopV, horizBotV, skewedGridGraph_adj_main_iff] at hadj
      obtain ⟨rfl, _⟩ := hadj
      rw [hcm] at hcm'
      cases hcm'
    have hbot_not_in_trace_some : ∀ c j₁ j₂, c m = some j₂ →
        ¬ (skewedGridGraph p q r).Adj (horizTopV ℓ m j₂) (horizBotV ℓ m j₁) →
        horizBotV ℓ m j₁ ∉ trace (skewedGridGraph p q r) W (chooseSet c) := by
      intro c j₁ j₂ hcm hnadj hmem
      obtain ⟨_, u, hu, hadj⟩ := mem_trace.mp hmem
      obtain ⟨m', j', hcm', rfl⟩ := (hmem_choose c u).mp hu
      have hm' : m' = m := by
        rw [horizTopV, horizBotV, skewedGridGraph_adj_main_iff] at hadj
        exact hadj.1
      subst hm'
      rw [hcm] at hcm'
      injection hcm' with hj'
      subst hj'
      exact hnadj hadj
    cases hc₁ : c₁ m with
    | none =>
      cases hc₂ : c₂ m with
      | none => exact hne (hc₁.trans hc₂.symm)
      | some j₂ =>
        have h1 := hbot_in_trace c₂ j₂ hc₂
        rw [← htr] at h1
        exact hbot_not_in_trace_none c₁ j₂ hc₁ h1
    | some j₁ =>
      cases hc₂ : c₂ m with
      | none =>
        have h1 := hbot_in_trace c₁ j₁ hc₁
        rw [htr] at h1
        exact hbot_not_in_trace_none c₂ j₁ hc₂ h1
      | some j₂ =>
        have hj_ne : j₁ ≠ j₂ := fun h => hne (by rw [hc₁, hc₂, h])
        by_cases hl : (ℓ m j₁).val = (ℓ m j₂).val
        · rcases Nat.lt_or_gt_of_ne (fun h => hj_ne (Fin.ext h)) with hlt | hgt
          · have h1 := hbot_in_trace c₁ j₁ hc₁
            rw [htr] at h1
            exact hbot_not_in_trace_some c₂ j₁ j₂ hc₂ (hsep m j₁ j₂ (Or.inr ⟨hl, hlt⟩)) h1
          · have h2 := hbot_in_trace c₂ j₂ hc₂
            rw [← htr] at h2
            exact hbot_not_in_trace_some c₁ j₂ j₁ hc₁ (hsep m j₂ j₁ (Or.inr ⟨hl.symm, hgt⟩)) h2
        · rcases Nat.lt_or_gt_of_ne hl with hlt | hgt
          · have h2 := hbot_in_trace c₂ j₂ hc₂
            rw [← htr] at h2
            exact hbot_not_in_trace_some c₁ j₂ j₁ hc₁ (hsep m j₂ j₁ (Or.inl hlt)) h2
          · have h1 := hbot_in_trace c₁ j₁ hc₁
            rw [htr] at h1
            exact hbot_not_in_trace_some c₂ j₁ j₂ hc₂ (hsep m j₁ j₂ (Or.inl hgt)) h1
  have hsub : (Finset.univ : Finset (Fin r → Option (Fin q))).image
      (fun c => trace (skewedGridGraph p q r) W (chooseSet c)) ⊆
      traces (skewedGridGraph p q r) W := by
    intro T hT
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hT
    exact mem_traces.mpr ⟨chooseSet c, hisets c, rfl⟩
  calc
    (q + 1) ^ r = Fintype.card (Fin r → Option (Fin q)) := by
      simp [Fintype.card_option]
    _ = ((Finset.univ : Finset (Fin r → Option (Fin q))).image
          (fun c => trace (skewedGridGraph p q r) W (chooseSet c))).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ (traces (skewedGridGraph p q r) W).card := Finset.card_le_card hsub

/-- Core Lemma 19 injection (bottom side, symmetric): for any `W` with `horizBotSet ℓ ⊆ W` and
`Disjoint (horizTopSet ℓ) W`, `|TRACES_G(W)| ≥ (q + 1)^r`. -/
theorem card_traces_ge_of_horiz_bot {p q r : ℕ} (ℓ : Fin r → Fin q → Fin (p - 1))
    {W : Finset (SkewedGridV p q r)}
    (hV : horizBotSet ℓ ⊆ W) (hU : Disjoint (horizTopSet ℓ) W) :
    (q + 1) ^ r ≤ (traces (skewedGridGraph p q r) W).card := by
  classical
  let chooseSet (c : Fin r → Option (Fin q)) : Finset (SkewedGridV p q r) :=
    (Finset.univ : Finset (Fin r)).biUnion fun m =>
      match c m with
      | none => ∅
      | some j => {horizBotV ℓ m j}
  have hmem_choose : ∀ c v, v ∈ chooseSet c ↔ ∃ m j, c m = some j ∧ v = horizBotV ℓ m j := by
    intro c v
    simp only [chooseSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨m, hm⟩
      cases hcm : c m with
      | none => rw [hcm] at hm; exact absurd hm (Finset.notMem_empty _)
      | some j =>
        rw [hcm] at hm
        exact ⟨m, j, hcm, Finset.mem_singleton.mp hm⟩
    · rintro ⟨m, j, hcm, rfl⟩
      exact ⟨m, by simp [hcm]⟩
  have hisets : ∀ c, chooseSet c ∈ isets (skewedGridGraph p q r) W := by
    intro c
    rw [mem_isets]
    refine ⟨fun v hv => ?_, fun u hu v hv hadj => ?_⟩
    · obtain ⟨m, j, _, rfl⟩ := (hmem_choose c v).mp hv
      exact hV (Finset.mem_image.mpr ⟨(m, j), Finset.mem_univ _, rfl⟩)
    · obtain ⟨m₁, j₁, hcm₁, rfl⟩ := (hmem_choose c u).mp hu
      obtain ⟨m₂, j₂, hcm₂, rfl⟩ := (hmem_choose c v).mp hv
      rw [horizBotV, horizBotV, skewedGridGraph_adj_main_iff] at hadj
      obtain ⟨rfl, ⟨hlay, _⟩ | ⟨hlay, _⟩⟩ := hadj
      · rw [hcm₁] at hcm₂; injection hcm₂ with hj; subst hj; omega
      · rw [hcm₁] at hcm₂; injection hcm₂ with hj; subst hj; omega
  have hsep : ∀ (m : Fin r) (j₁ j₂ : Fin q),
      ((ℓ m j₁).val < (ℓ m j₂).val ∨ ((ℓ m j₁).val = (ℓ m j₂).val ∧ j₂.val < j₁.val)) →
      ¬ (skewedGridGraph p q r).Adj (horizBotV ℓ m j₂) (horizTopV ℓ m j₁) := by
    intro m j₁ j₂ hord hadj
    rw [horizBotV, horizTopV, skewedGridGraph_adj_main_iff] at hadj
    rcases hadj.2 with ⟨hl, _⟩ | ⟨hl, hj⟩
    · dsimp at hl; rcases hord with h | ⟨h, _⟩ <;> omega
    · dsimp at hl; rcases hord with h | ⟨_, h⟩ <;> omega
  have hinj : Function.Injective (fun c : Fin r → Option (Fin q) =>
      trace (skewedGridGraph p q r) W (chooseSet c)) := by
    intro c₁ c₂ htr
    dsimp only at htr
    funext m
    by_contra hne
    have htop_out : ∀ j : Fin q, horizTopV ℓ m j ∉ W := fun j =>
      Finset.disjoint_left.mp hU (Finset.mem_image.mpr ⟨(m, j), Finset.mem_univ _, rfl⟩)
    have htop_in_trace : ∀ c j, c m = some j →
        horizTopV ℓ m j ∈ trace (skewedGridGraph p q r) W (chooseSet c) := by
      intro c j hcm
      rw [mem_trace]
      refine ⟨htop_out j, horizBotV ℓ m j, (hmem_choose c _).mpr ⟨m, j, hcm, rfl⟩, ?_⟩
      rw [horizBotV, horizTopV, skewedGridGraph_adj_main_iff]
      exact ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩
    have htop_not_in_trace_none : ∀ c j, c m = none →
        horizTopV ℓ m j ∉ trace (skewedGridGraph p q r) W (chooseSet c) := by
      intro c j hcm hmem
      obtain ⟨_, u, hu, hadj⟩ := mem_trace.mp hmem
      obtain ⟨m', j', hcm', rfl⟩ := (hmem_choose c u).mp hu
      rw [horizBotV, horizTopV, skewedGridGraph_adj_main_iff] at hadj
      obtain ⟨rfl, _⟩ := hadj
      rw [hcm] at hcm'
      cases hcm'
    have htop_not_in_trace_some : ∀ c j₁ j₂, c m = some j₂ →
        ¬ (skewedGridGraph p q r).Adj (horizBotV ℓ m j₂) (horizTopV ℓ m j₁) →
        horizTopV ℓ m j₁ ∉ trace (skewedGridGraph p q r) W (chooseSet c) := by
      intro c j₁ j₂ hcm hnadj hmem
      obtain ⟨_, u, hu, hadj⟩ := mem_trace.mp hmem
      obtain ⟨m', j', hcm', rfl⟩ := (hmem_choose c u).mp hu
      have hm' : m' = m := by
        rw [horizBotV, horizTopV, skewedGridGraph_adj_main_iff] at hadj
        exact hadj.1
      subst hm'
      rw [hcm] at hcm'
      injection hcm' with hj'
      subst hj'
      exact hnadj hadj
    cases hc₁ : c₁ m with
    | none =>
      cases hc₂ : c₂ m with
      | none => exact hne (hc₁.trans hc₂.symm)
      | some j₂ =>
        have h1 := htop_in_trace c₂ j₂ hc₂
        rw [← htr] at h1
        exact htop_not_in_trace_none c₁ j₂ hc₁ h1
    | some j₁ =>
      cases hc₂ : c₂ m with
      | none =>
        have h1 := htop_in_trace c₁ j₁ hc₁
        rw [htr] at h1
        exact htop_not_in_trace_none c₂ j₁ hc₂ h1
      | some j₂ =>
        have hj_ne : j₁ ≠ j₂ := fun h => hne (by rw [hc₁, hc₂, h])
        by_cases hl : (ℓ m j₁).val = (ℓ m j₂).val
        · rcases Nat.lt_or_gt_of_ne (fun h => hj_ne (Fin.ext h)) with hlt | hgt
          · have h2 := htop_in_trace c₂ j₂ hc₂
            rw [← htr] at h2
            exact htop_not_in_trace_some c₁ j₂ j₁ hc₁ (hsep m j₂ j₁ (Or.inr ⟨hl.symm, hlt⟩)) h2
          · have h1 := htop_in_trace c₁ j₁ hc₁
            rw [htr] at h1
            exact htop_not_in_trace_some c₂ j₁ j₂ hc₂ (hsep m j₁ j₂ (Or.inr ⟨hl, hgt⟩)) h1
        · rcases Nat.lt_or_gt_of_ne hl with hlt | hgt
          · have h1 := htop_in_trace c₁ j₁ hc₁
            rw [htr] at h1
            exact htop_not_in_trace_some c₂ j₁ j₂ hc₂ (hsep m j₁ j₂ (Or.inl hlt)) h1
          · have h2 := htop_in_trace c₂ j₂ hc₂
            rw [← htr] at h2
            exact htop_not_in_trace_some c₁ j₂ j₁ hc₁ (hsep m j₂ j₁ (Or.inl hgt)) h2
  have hsub : (Finset.univ : Finset (Fin r → Option (Fin q))).image
      (fun c => trace (skewedGridGraph p q r) W (chooseSet c)) ⊆
      traces (skewedGridGraph p q r) W := by
    intro T hT
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hT
    exact mem_traces.mpr ⟨chooseSet c, hisets c, rfl⟩
  calc
    (q + 1) ^ r = Fintype.card (Fin r → Option (Fin q)) := by
      simp [Fintype.card_option]
    _ = ((Finset.univ : Finset (Fin r → Option (Fin q))).image
          (fun c => trace (skewedGridGraph p q r) W (chooseSet c))).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ (traces (skewedGridGraph p q r) W).card := Finset.card_le_card hsub

/-- **Lemma 19 (top forming set)**: for any horizontal subgraph `H = G[U ∪ V]`,
`|TRACES_H(U)| ≥ (q + 1)^r`. -/
theorem card_traces_horiz_top {p q r : ℕ} (ℓ : Fin r → Fin q → Fin (p - 1)) :
    (q + 1) ^ r ≤
      (traces (horizSubgraph ℓ)
        (Finset.univ.filter fun v => v.1 ∈ horizTopSet ℓ)).card := by
  classical
  let H := horizSubgraph ℓ
  let UH : Finset { v : SkewedGridV p q r // v ∈ horizTopSet ℓ ∪ horizBotSet ℓ } :=
    Finset.univ.filter fun v => v.1 ∈ horizTopSet ℓ
  let topInH (m : Fin r) (j : Fin q) :
      { v : SkewedGridV p q r // v ∈ horizTopSet ℓ ∪ horizBotSet ℓ } :=
    ⟨horizTopV ℓ m j,
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(m, j), Finset.mem_univ _, rfl⟩)⟩
  let botInH (m : Fin r) (j : Fin q) :
      { v : SkewedGridV p q r // v ∈ horizTopSet ℓ ∪ horizBotSet ℓ } :=
    ⟨horizBotV ℓ m j,
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(m, j), Finset.mem_univ _, rfl⟩)⟩
  let chooseH (c : Fin r → Option (Fin q)) :
      Finset { v : SkewedGridV p q r // v ∈ horizTopSet ℓ ∪ horizBotSet ℓ } :=
    (Finset.univ : Finset (Fin r)).biUnion fun m =>
      match c m with
      | none => ∅
      | some j => {topInH m j}
  have hmemH : ∀ c v, v ∈ chooseH c ↔ ∃ m j, c m = some j ∧ v = topInH m j := by
    intro c v
    simp only [chooseH, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨m, hm⟩
      cases hcm : c m with
      | none => rw [hcm] at hm; exact absurd hm (Finset.notMem_empty _)
      | some j => rw [hcm] at hm; exact ⟨m, j, hcm, Finset.mem_singleton.mp hm⟩
    · rintro ⟨m, j, hcm, rfl⟩
      exact ⟨m, by simp [hcm]⟩
  have hisetsH : ∀ c, chooseH c ∈ isets H UH := by
    intro c
    rw [mem_isets]
    refine ⟨fun v hv => ?_, fun u hu v hv hadj => ?_⟩
    · obtain ⟨m, j, _, rfl⟩ := (hmemH c v).mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_image.mpr ⟨(m, j), Finset.mem_univ _, rfl⟩⟩
    · obtain ⟨m₁, j₁, hcm₁, rfl⟩ := (hmemH c u).mp hu
      obtain ⟨m₂, j₂, hcm₂, rfl⟩ := (hmemH c v).mp hv
      change (skewedGridGraph p q r).Adj (horizTopV ℓ m₁ j₁) (horizTopV ℓ m₂ j₂) at hadj
      rw [horizTopV, horizTopV, skewedGridGraph_adj_main_iff] at hadj
      obtain ⟨rfl, ⟨hlay, _⟩ | ⟨hlay, _⟩⟩ := hadj
      · rw [hcm₁] at hcm₂; injection hcm₂ with hj; subst hj; omega
      · rw [hcm₁] at hcm₂; injection hcm₂ with hj; subst hj; omega
  have hbot_out : ∀ m j, botInH m j ∉ UH := by
    intro m j hmem
    have hv := (Finset.mem_filter.mp hmem).2
    exact Finset.disjoint_left.mp (horizTopSet_disjoint_horizBotSet ℓ) hv
      (Finset.mem_image.mpr ⟨(m, j), Finset.mem_univ _, rfl⟩)
  have hsep : ∀ (m : Fin r) (j₁ j₂ : Fin q),
      ((ℓ m j₂).val < (ℓ m j₁).val ∨ ((ℓ m j₁).val = (ℓ m j₂).val ∧ j₁.val < j₂.val)) →
      ¬ H.Adj (topInH m j₂) (botInH m j₁) := by
    intro m j₁ j₂ hord hadj
    change (skewedGridGraph p q r).Adj (horizTopV ℓ m j₂) (horizBotV ℓ m j₁) at hadj
    rw [horizTopV, horizBotV, skewedGridGraph_adj_main_iff] at hadj
    rcases hadj.2 with ⟨hl, hj⟩ | ⟨hl, _⟩
    · dsimp at hl; rcases hord with h | ⟨_, h⟩ <;> omega
    · dsimp at hl; rcases hord with h | ⟨h, _⟩ <;> omega
  have hinj : Function.Injective (fun c : Fin r → Option (Fin q) => trace H UH (chooseH c)) := by
    intro c₁ c₂ htr
    dsimp only at htr
    funext m
    by_contra hne
    have hin : ∀ c j, c m = some j → botInH m j ∈ trace H UH (chooseH c) := by
      intro c j hcm
      rw [mem_trace]
      refine ⟨hbot_out m j, topInH m j, (hmemH c _).mpr ⟨m, j, hcm, rfl⟩, ?_⟩
      change (skewedGridGraph p q r).Adj (horizTopV ℓ m j) (horizBotV ℓ m j)
      rw [horizTopV, horizBotV, skewedGridGraph_adj_main_iff]
      exact ⟨rfl, Or.inl ⟨rfl, le_rfl⟩⟩
    have hnone : ∀ c j, c m = none → botInH m j ∉ trace H UH (chooseH c) := by
      intro c j hcm hmem
      obtain ⟨_, u, hu, hadj⟩ := mem_trace.mp hmem
      obtain ⟨m', j', hcm', rfl⟩ := (hmemH c u).mp hu
      change (skewedGridGraph p q r).Adj (horizTopV ℓ m' j') (horizBotV ℓ m j) at hadj
      rw [horizTopV, horizBotV, skewedGridGraph_adj_main_iff] at hadj
      obtain ⟨rfl, _⟩ := hadj
      rw [hcm] at hcm'
      cases hcm'
    have hsome : ∀ c j₁ j₂, c m = some j₂ → ¬ H.Adj (topInH m j₂) (botInH m j₁) →
        botInH m j₁ ∉ trace H UH (chooseH c) := by
      intro c j₁ j₂ hcm hnadj hmem
      obtain ⟨_, u, hu, hadj⟩ := mem_trace.mp hmem
      obtain ⟨m', j', hcm', rfl⟩ := (hmemH c u).mp hu
      have hm' : m' = m := by
        change (skewedGridGraph p q r).Adj (horizTopV ℓ m' j') (horizBotV ℓ m j₁) at hadj
        rw [horizTopV, horizBotV, skewedGridGraph_adj_main_iff] at hadj
        exact hadj.1
      subst hm'
      rw [hcm] at hcm'; injection hcm' with hj'; subst hj'
      exact hnadj hadj
    cases hc₁ : c₁ m with
    | none =>
      cases hc₂ : c₂ m with
      | none => exact hne (hc₁.trans hc₂.symm)
      | some j₂ => exact hnone c₁ j₂ hc₁ (htr.symm ▸ hin c₂ j₂ hc₂)
    | some j₁ =>
      cases hc₂ : c₂ m with
      | none => exact hnone c₂ j₁ hc₂ (htr ▸ hin c₁ j₁ hc₁)
      | some j₂ =>
        have hj_ne : j₁ ≠ j₂ := fun h => hne (by rw [hc₁, hc₂, h])
        by_cases hl : (ℓ m j₁).val = (ℓ m j₂).val
        · rcases Nat.lt_or_gt_of_ne (fun h => hj_ne (Fin.ext h)) with hlt | hgt
          · exact hsome c₂ j₁ j₂ hc₂ (hsep m j₁ j₂ (Or.inr ⟨hl, hlt⟩)) (htr ▸ hin c₁ j₁ hc₁)
          · exact hsome c₁ j₂ j₁ hc₁ (hsep m j₂ j₁ (Or.inr ⟨hl.symm, hgt⟩))
              (htr.symm ▸ hin c₂ j₂ hc₂)
        · rcases Nat.lt_or_gt_of_ne hl with hlt | hgt
          · exact hsome c₁ j₂ j₁ hc₁ (hsep m j₂ j₁ (Or.inl hlt)) (htr.symm ▸ hin c₂ j₂ hc₂)
          · exact hsome c₂ j₁ j₂ hc₂ (hsep m j₁ j₂ (Or.inl hgt)) (htr ▸ hin c₁ j₁ hc₁)
  have hsub : (Finset.univ : Finset (Fin r → Option (Fin q))).image
      (fun c => trace H UH (chooseH c)) ⊆ traces H UH := by
    intro T hT
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hT
    exact mem_traces.mpr ⟨chooseH c, hisetsH c, rfl⟩
  calc
    (q + 1) ^ r = Fintype.card (Fin r → Option (Fin q)) := by
      simp [Fintype.card_option]
    _ = ((Finset.univ : Finset (Fin r → Option (Fin q))).image
          (fun c => trace H UH (chooseH c))).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ (traces H UH).card := Finset.card_le_card hsub

/-- **Lemma 19 (bottom forming set)**: for any horizontal subgraph `H = G[U ∪ V]`,
`|TRACES_H(V)| ≥ (q + 1)^r`. -/
theorem card_traces_horiz_bot {p q r : ℕ} (ℓ : Fin r → Fin q → Fin (p - 1)) :
    (q + 1) ^ r ≤
      (traces (horizSubgraph ℓ)
        (Finset.univ.filter fun v => v.1 ∈ horizBotSet ℓ)).card := by
  classical
  let H := horizSubgraph ℓ
  let VH : Finset { v : SkewedGridV p q r // v ∈ horizTopSet ℓ ∪ horizBotSet ℓ } :=
    Finset.univ.filter fun v => v.1 ∈ horizBotSet ℓ
  let topInH (m : Fin r) (j : Fin q) :
      { v : SkewedGridV p q r // v ∈ horizTopSet ℓ ∪ horizBotSet ℓ } :=
    ⟨horizTopV ℓ m j,
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(m, j), Finset.mem_univ _, rfl⟩)⟩
  let botInH (m : Fin r) (j : Fin q) :
      { v : SkewedGridV p q r // v ∈ horizTopSet ℓ ∪ horizBotSet ℓ } :=
    ⟨horizBotV ℓ m j,
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(m, j), Finset.mem_univ _, rfl⟩)⟩
  let chooseH (c : Fin r → Option (Fin q)) :
      Finset { v : SkewedGridV p q r // v ∈ horizTopSet ℓ ∪ horizBotSet ℓ } :=
    (Finset.univ : Finset (Fin r)).biUnion fun m =>
      match c m with
      | none => ∅
      | some j => {botInH m j}
  have hmemH : ∀ c v, v ∈ chooseH c ↔ ∃ m j, c m = some j ∧ v = botInH m j := by
    intro c v
    simp only [chooseH, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨m, hm⟩
      cases hcm : c m with
      | none => rw [hcm] at hm; exact absurd hm (Finset.notMem_empty _)
      | some j => rw [hcm] at hm; exact ⟨m, j, hcm, Finset.mem_singleton.mp hm⟩
    · rintro ⟨m, j, hcm, rfl⟩
      exact ⟨m, by simp [hcm]⟩
  have hisetsH : ∀ c, chooseH c ∈ isets H VH := by
    intro c
    rw [mem_isets]
    refine ⟨fun v hv => ?_, fun u hu v hv hadj => ?_⟩
    · obtain ⟨m, j, _, rfl⟩ := (hmemH c v).mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_image.mpr ⟨(m, j), Finset.mem_univ _, rfl⟩⟩
    · obtain ⟨m₁, j₁, hcm₁, rfl⟩ := (hmemH c u).mp hu
      obtain ⟨m₂, j₂, hcm₂, rfl⟩ := (hmemH c v).mp hv
      change (skewedGridGraph p q r).Adj (horizBotV ℓ m₁ j₁) (horizBotV ℓ m₂ j₂) at hadj
      rw [horizBotV, horizBotV, skewedGridGraph_adj_main_iff] at hadj
      obtain ⟨rfl, ⟨hlay, _⟩ | ⟨hlay, _⟩⟩ := hadj
      · rw [hcm₁] at hcm₂; injection hcm₂ with hj; subst hj; omega
      · rw [hcm₁] at hcm₂; injection hcm₂ with hj; subst hj; omega
  have htop_out : ∀ m j, topInH m j ∉ VH := by
    intro m j hmem
    have hv := (Finset.mem_filter.mp hmem).2
    exact Finset.disjoint_left.mp (horizTopSet_disjoint_horizBotSet ℓ)
      (Finset.mem_image.mpr ⟨(m, j), Finset.mem_univ _, rfl⟩) hv
  have hsep : ∀ (m : Fin r) (j₁ j₂ : Fin q),
      ((ℓ m j₁).val < (ℓ m j₂).val ∨ ((ℓ m j₁).val = (ℓ m j₂).val ∧ j₂.val < j₁.val)) →
      ¬ H.Adj (botInH m j₂) (topInH m j₁) := by
    intro m j₁ j₂ hord hadj
    change (skewedGridGraph p q r).Adj (horizBotV ℓ m j₂) (horizTopV ℓ m j₁) at hadj
    rw [horizBotV, horizTopV, skewedGridGraph_adj_main_iff] at hadj
    rcases hadj.2 with ⟨hl, _⟩ | ⟨hl, hj⟩
    · dsimp at hl; rcases hord with h | ⟨h, _⟩ <;> omega
    · dsimp at hl; rcases hord with h | ⟨_, h⟩ <;> omega
  have hinj : Function.Injective (fun c : Fin r → Option (Fin q) => trace H VH (chooseH c)) := by
    intro c₁ c₂ htr
    dsimp only at htr
    funext m
    by_contra hne
    have hin : ∀ c j, c m = some j → topInH m j ∈ trace H VH (chooseH c) := by
      intro c j hcm
      rw [mem_trace]
      refine ⟨htop_out m j, botInH m j, (hmemH c _).mpr ⟨m, j, hcm, rfl⟩, ?_⟩
      change (skewedGridGraph p q r).Adj (horizBotV ℓ m j) (horizTopV ℓ m j)
      rw [horizBotV, horizTopV, skewedGridGraph_adj_main_iff]
      exact ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩
    have hnone : ∀ c j, c m = none → topInH m j ∉ trace H VH (chooseH c) := by
      intro c j hcm hmem
      obtain ⟨_, u, hu, hadj⟩ := mem_trace.mp hmem
      obtain ⟨m', j', hcm', rfl⟩ := (hmemH c u).mp hu
      change (skewedGridGraph p q r).Adj (horizBotV ℓ m' j') (horizTopV ℓ m j) at hadj
      rw [horizBotV, horizTopV, skewedGridGraph_adj_main_iff] at hadj
      obtain ⟨rfl, _⟩ := hadj
      rw [hcm] at hcm'
      cases hcm'
    have hsome : ∀ c j₁ j₂, c m = some j₂ → ¬ H.Adj (botInH m j₂) (topInH m j₁) →
        topInH m j₁ ∉ trace H VH (chooseH c) := by
      intro c j₁ j₂ hcm hnadj hmem
      obtain ⟨_, u, hu, hadj⟩ := mem_trace.mp hmem
      obtain ⟨m', j', hcm', rfl⟩ := (hmemH c u).mp hu
      have hm' : m' = m := by
        change (skewedGridGraph p q r).Adj (horizBotV ℓ m' j') (horizTopV ℓ m j₁) at hadj
        rw [horizBotV, horizTopV, skewedGridGraph_adj_main_iff] at hadj
        exact hadj.1
      subst hm'
      rw [hcm] at hcm'; injection hcm' with hj'; subst hj'
      exact hnadj hadj
    cases hc₁ : c₁ m with
    | none =>
      cases hc₂ : c₂ m with
      | none => exact hne (hc₁.trans hc₂.symm)
      | some j₂ => exact hnone c₁ j₂ hc₁ (htr.symm ▸ hin c₂ j₂ hc₂)
    | some j₁ =>
      cases hc₂ : c₂ m with
      | none => exact hnone c₂ j₁ hc₂ (htr ▸ hin c₁ j₁ hc₁)
      | some j₂ =>
        have hj_ne : j₁ ≠ j₂ := fun h => hne (by rw [hc₁, hc₂, h])
        by_cases hl : (ℓ m j₁).val = (ℓ m j₂).val
        · rcases Nat.lt_or_gt_of_ne (fun h => hj_ne (Fin.ext h)) with hlt | hgt
          · exact hsome c₁ j₂ j₁ hc₁ (hsep m j₂ j₁ (Or.inr ⟨hl.symm, hlt⟩))
              (htr.symm ▸ hin c₂ j₂ hc₂)
          · exact hsome c₂ j₁ j₂ hc₂ (hsep m j₁ j₂ (Or.inr ⟨hl, hgt⟩)) (htr ▸ hin c₁ j₁ hc₁)
        · rcases Nat.lt_or_gt_of_ne hl with hlt | hgt
          · exact hsome c₂ j₁ j₂ hc₂ (hsep m j₁ j₂ (Or.inl hlt)) (htr ▸ hin c₁ j₁ hc₁)
          · exact hsome c₁ j₂ j₁ hc₁ (hsep m j₂ j₁ (Or.inl hgt)) (htr.symm ▸ hin c₂ j₂ hc₂)
  have hsub : (Finset.univ : Finset (Fin r → Option (Fin q))).image
      (fun c => trace H VH (chooseH c)) ⊆ traces H VH := by
    intro T hT
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hT
    exact mem_traces.mpr ⟨chooseH c, hisetsH c, rfl⟩
  calc
    (q + 1) ^ r = Fintype.card (Fin r → Option (Fin q)) := by
      simp [Fintype.card_option]
    _ = ((Finset.univ : Finset (Fin r → Option (Fin q))).image
          (fun c => trace H VH (chooseH c))).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ (traces H VH).card := Finset.card_le_card hsub

/-- Shared prefix-dichotomy for `skewedGridGraph p q r` (`2 ≤ p, 2 ≤ q, 1 ≤ r`):
for every permutation `π`, either some prefix `U_k` separates a horizontal subgraph's top and
bottom forming sets, or some prefix `U_k` admits an induced `(U_k, U_kᶜ)`-matching of `G` of size
`p / 2`. -/
private theorem skewedGrid_perm_dichotomy {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 1 ≤ r)
    (π : Fin (Fintype.card (SkewedGridV p q r)) ≃ SkewedGridV p q r) :
    (∃ k ≤ Fintype.card (SkewedGridV p q r),
      ∃ ℓ : Fin r → Fin q → Fin (p - 1),
        (horizTopSet ℓ ⊆ prefixSet π k ∧ Disjoint (horizBotSet ℓ) (prefixSet π k)) ∨
        (horizBotSet ℓ ⊆ prefixSet π k ∧ Disjoint (horizTopSet ℓ) (prefixSet π k))) ∨
    (∃ k ≤ Fintype.card (SkewedGridV p q r),
      ∃ M : Finset (Sym2 (SkewedGridV p q r)),
        IsCutInducedMatching (upperSubgraph (skewedGridGraph p q r) (prefixSet π k))
          (prefixSet π k) M ∧ M.card = p / 2) := by
  classical
  have hL : 2 ≤ 2 * (r * q) - 1 := by
    have : 2 ≤ r * q := by nlinarith
    omega
  let hasFullLayer (k : ℕ) : Prop :=
    ∃ l : Fin p, ∀ pos : Fin (2 * (r * q) - 1), (l, pos) ∈ prefixSet π k
  have hfull_n : hasFullLayer (Fintype.card (SkewedGridV p q r)) :=
    ⟨⟨0, by omega⟩, fun pos => by rw [prefixSet_card]; exact Finset.mem_univ _⟩
  let k0 := Nat.find (⟨Fintype.card (SkewedGridV p q r), hfull_n⟩ : ∃ k, hasFullLayer k)
  have hk0_spec : hasFullLayer k0 := Nat.find_spec _
  have hk0_le : k0 ≤ Fintype.card (SkewedGridV p q r) := Nat.find_min' _ hfull_n
  have hk0_pos : 0 < k0 := by
    by_contra h0
    have hk00 : k0 = 0 := by omega
    rw [hk00] at hk0_spec
    obtain ⟨l, hl⟩ := hk0_spec
    have := hl ⟨0, by omega⟩
    rw [prefixSet_zero] at this
    exact Finset.notMem_empty _ this
  by_cases hempty : ∃ y : Fin p, ∀ pos : Fin (2 * (r * q) - 1), (y, pos) ∉ prefixSet π k0
  · left
    obtain ⟨x, hx⟩ := hk0_spec
    obtain ⟨y, hy⟩ := hempty
    have hxy : x.val ≠ y.val := by
      intro h
      have heq : x = y := Fin.ext h
      subst heq
      exact hy ⟨0, by omega⟩ (hx ⟨0, by omega⟩)
    rcases Nat.lt_or_gt_of_ne hxy with hlt | hgt
    · -- `x < y`: walk down from `x` (inside) to `y` (outside) at each coordinate `(m, j)`.
      have hstep : ∀ (m : Fin r) (j : Fin q),
          ∃ t : Fin (p - 1),
            (⟨t.val, by omega⟩, mainPos m j) ∈ prefixSet π k0 ∧
            (⟨t.val + 1, by omega⟩, mainPos m j) ∉ prefixSet π k0 := by
        intro m j
        obtain ⟨t, ht, h1, h2⟩ := exists_step_down
          (fun l : Fin p => (l, mainPos m j) ∈ prefixSet π k0) hlt
          (hx (mainPos m j)) (hy (mainPos m j))
        exact ⟨⟨t, by omega⟩, h1, h2⟩
      let ℓ : Fin r → Fin q → Fin (p - 1) := fun m j => (hstep m j).choose
      refine ⟨k0, hk0_le, ℓ, Or.inl ⟨?_, ?_⟩⟩
      · intro v hv
        obtain ⟨⟨m, j⟩, _, rfl⟩ := Finset.mem_image.mp hv
        exact (hstep m j).choose_spec.1
      · rw [Finset.disjoint_left]
        intro v hv
        obtain ⟨⟨m, j⟩, _, rfl⟩ := Finset.mem_image.mp hv
        exact (hstep m j).choose_spec.2
    · -- `y < x`: walk down from `y` (outside) to `x` (inside) at each coordinate `(m, j)`.
      have hstep : ∀ (m : Fin r) (j : Fin q),
          ∃ t : Fin (p - 1),
            (⟨t.val, by omega⟩, mainPos m j) ∉ prefixSet π k0 ∧
            (⟨t.val + 1, by omega⟩, mainPos m j) ∈ prefixSet π k0 := by
        intro m j
        obtain ⟨t, ht, h1, h2⟩ := exists_step_down
          (fun l : Fin p => (l, mainPos m j) ∉ prefixSet π k0) hgt
          (hy (mainPos m j)) (not_not.mpr (hx (mainPos m j)))
        exact ⟨⟨t, by omega⟩, h1, not_not.mp h2⟩
      let ℓ : Fin r → Fin q → Fin (p - 1) := fun m j => (hstep m j).choose
      refine ⟨k0, hk0_le, ℓ, Or.inr ⟨?_, ?_⟩⟩
      · intro v hv
        obtain ⟨⟨m, j⟩, _, rfl⟩ := Finset.mem_image.mp hv
        exact (hstep m j).choose_spec.2
      · rw [Finset.disjoint_left]
        intro v hv
        obtain ⟨⟨m, j⟩, _, rfl⟩ := Finset.mem_image.mp hv
        exact (hstep m j).choose_spec.1
  · right
    push Not at hempty
    let k1 := k0 - 1
    have hk1_le : k1 ≤ Fintype.card (SkewedGridV p q r) := by omega
    let U1 := prefixSet π k1
    have hnotFull : ¬ hasFullLayer k1 := Nat.find_min _ (by omega : k1 < k0)
    let lastV : SkewedGridV p q r := π ⟨k1, by omega⟩
    have hdiff : ∀ v : SkewedGridV p q r, v ∈ prefixSet π k0 ↔ v ∈ U1 ∨ v = lastV := by
      intro v
      simp only [U1, mem_prefixSet, lastV]
      have hk0_eq : k0 = k1 + 1 := by omega
      rw [hk0_eq, Nat.lt_succ_iff, Nat.le_iff_lt_or_eq]
      constructor
      · rintro (hlt | heq)
        · exact Or.inl hlt
        · right; rw [← π.apply_symm_apply v]; congr 1; exact Fin.ext heq
      · rintro (hlt | rfl)
        · exact Or.inl hlt
        · exact Or.inr (by simp)
    obtain ⟨x, hx⟩ := hk0_spec
    have hlast_layer : lastV.1 = x := by
      by_contra hne
      apply hnotFull
      refine ⟨x, fun pos => ?_⟩
      rcases (hdiff (x, pos)).mp (hx pos) with h | heq
      · exact h
      · exact absurd (congrArg Prod.fst heq).symm hne
    have hedge : ∀ t : Fin (p / 2), ∃ a b : Fin (2 * (r * q) - 1),
        (a.val + 1 = b.val ∨ b.val + 1 = a.val) ∧
        (⟨2 * t.val, by omega⟩, a) ∈ U1 ∧ (⟨2 * t.val, by omega⟩, b) ∉ U1 := by
      intro t
      let l : Fin p := ⟨2 * t.val, by omega⟩
      have hin : ∃ pos, (l, pos) ∈ U1 := by
        by_cases hl : l = x
        · have hex : ∃ pos : Fin (2 * (r * q) - 1), pos ≠ lastV.2 := by
            by_cases h0 : lastV.2.val = 0
            · exact ⟨⟨1, by omega⟩, fun h => by
                have := congrArg Fin.val h; dsimp at this; omega⟩
            · exact ⟨⟨0, by omega⟩, fun h => by
                have := congrArg Fin.val h; dsimp at this; omega⟩
          obtain ⟨pos, hpos⟩ := hex
          refine ⟨pos, ?_⟩
          rw [hl]
          rcases (hdiff (x, pos)).mp (hx pos) with h | heq
          · exact h
          · exact absurd (congrArg Prod.snd heq) hpos
        · obtain ⟨pos, hpos⟩ := hempty l
          refine ⟨pos, ?_⟩
          rcases (hdiff (l, pos)).mp hpos with h | heq
          · exact h
          · exact absurd (congrArg Prod.fst heq |>.trans hlast_layer) hl
      have hout : ∃ pos, (l, pos) ∉ U1 := by
        by_contra hall
        push Not at hall
        exact hnotFull ⟨l, hall⟩
      obtain ⟨p₁, hp₁⟩ := hin
      obtain ⟨p₂, hp₂⟩ := hout
      exact exists_adj_transition (fun pos => (l, pos) ∈ U1) hp₁ hp₂
    let aOf : Fin (p / 2) → Fin (2 * (r * q) - 1) := fun t => (hedge t).choose
    let bOf : Fin (p / 2) → Fin (2 * (r * q) - 1) := fun t => (hedge t).choose_spec.choose
    have hsp : ∀ t : Fin (p / 2),
        ((aOf t).val + 1 = (bOf t).val ∨ (bOf t).val + 1 = (aOf t).val) ∧
        (⟨2 * t.val, by omega⟩, aOf t) ∈ U1 ∧ (⟨2 * t.val, by omega⟩, bOf t) ∉ U1 :=
      fun t => (hedge t).choose_spec.choose_spec
    let edgeOf : Fin (p / 2) → Sym2 (SkewedGridV p q r) := fun t =>
      s((⟨2 * t.val, by omega⟩, aOf t), (⟨2 * t.val, by omega⟩, bOf t))
    let M : Finset (Sym2 (SkewedGridV p q r)) := Finset.univ.image edgeOf
    have hinj : Function.Injective edgeOf := by
      intro t₁ t₂ heq
      have hmem : (⟨2 * t₁.val, by omega⟩, aOf t₁) ∈ edgeOf t₂ := heq ▸ by simp [edgeOf]
      rcases Sym2.mem_iff.mp hmem with h | h <;>
        exact Fin.ext (by
          have := congrArg (fun z : SkewedGridV p q r => z.1.val) h
          dsimp at this
          omega)
    have hM_card : M.card = p / 2 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hM : IsCutInducedMatching (upperSubgraph (skewedGridGraph p q r) U1) U1 M := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro e he
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
        exact ⟨Or.inl ⟨rfl, (hsp t).1⟩, Or.inl (hsp t).2.1⟩
      · intro e₁ he₁ e₂ he₂ hne u hu v hv
        obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp he₂
        have ht_ne : t₁ ≠ t₂ := fun h => hne (by subst h; rfl)
        have hu1 : u.1.val = 2 * t₁.val := by
          rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rfl
        have hv1 : v.1.val = 2 * t₂.val := by
          rcases Sym2.mem_iff.mp hv with rfl | rfl <;> rfl
        have huv : u ≠ v := fun h => ht_ne (Fin.ext (by
          have := congrArg (fun z : SkewedGridV p q r => z.1.val) h; omega))
        refine ⟨huv, fun hadj => ?_⟩
        rcases hadj.1 with ⟨h1, _⟩ | ⟨_, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
        · exact ht_ne (Fin.ext (by have := congrArg Fin.val h1; omega))
        · omega
        · omega
      · intro e he
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
        exact ⟨(⟨2 * t.val, by omega⟩, aOf t), (hsp t).2.1,
          (⟨2 * t.val, by omega⟩, bOf t), (hsp t).2.2, rfl⟩
    exact ⟨k1, hk1_le, M, hM, hM_card⟩

/-- **Lemma 20 (explicit `q^r` lower bound)**: for `q ≥ 2`, `r ≥ 1`, and
`p = 2 * r * Nat.clog 2 q`, `q^r ≤ obddSize (φ(skewedGridGraph p q r))`. -/
theorem skewedGrid_obddSize_ge_pow (q r : ℕ) (hq : 2 ≤ q) (hr : 1 ≤ r) :
    let p := 2 * r * Nat.clog 2 q
    q ^ r ≤ obddSize (monotoneTwoCNFFn (skewedGridGraph p q r)) := by
  intro p
  have hclog : 1 ≤ Nat.clog 2 q := by
    have : 0 < Nat.clog 2 q := Nat.clog_pos (by omega) (by omega)
    omega
  have hp : 2 ≤ p := by
    change 2 ≤ 2 * r * Nat.clog 2 q
    nlinarith
  refine obddSize_ge_of_forall_perm fun π => ?_
  rcases skewedGrid_perm_dichotomy hp hq hr π with ⟨k, hk, ℓ, h1 | h2⟩ | ⟨k, hk, M, hM, hMcard⟩
  · refine ⟨k, hk, ?_⟩
    rw [card_satResiduals_eq_card_traces]
    exact (Nat.pow_le_pow_left (Nat.le_succ q) r).trans (card_traces_ge_of_horiz_top ℓ h1.1 h1.2)
  · refine ⟨k, hk, ?_⟩
    rw [card_satResiduals_eq_card_traces]
    exact (Nat.pow_le_pow_left (Nat.le_succ q) r).trans (card_traces_ge_of_horiz_bot ℓ h2.1 h2.2)
  · refine ⟨k, hk, ?_⟩
    rw [card_satResiduals_eq_card_traces]
    have hq_le : q ≤ 2 ^ Nat.clog 2 q := Nat.le_pow_clog (by omega) q
    have hp2 : p / 2 = r * Nat.clog 2 q := by
      change (2 * r * Nat.clog 2 q) / 2 = r * Nat.clog 2 q
      rw [Nat.mul_assoc]
      exact Nat.mul_div_right _ (by omega)
    calc
      q ^ r ≤ (2 ^ Nat.clog 2 q) ^ r := Nat.pow_le_pow_left hq_le r
      _ = 2 ^ (r * Nat.clog 2 q) := by rw [← pow_mul, Nat.mul_comm]
      _ = 2 ^ M.card := by rw [hMcard, hp2]
      _ ≤ (traces (skewedGridGraph p q r) (prefixSet π k)).card :=
        two_pow_card_le_card_traces_of_matching hM

/-- **Lemma 20 (`n^(r/2)` lower bound)**: whenever `4 * r^2 * Nat.clog 2 q ≤ q`, letting
`p = 2 * r * Nat.clog 2 q` and `n = |V(G)|`, we have `n^r ≤ (obddSize (φ(G)))^2`
(i.e. `obddSize (φ(G)) ≥ n^(r/2)`). -/
theorem skewedGrid_obddSize_sq_ge_card_pow (q r : ℕ) (hq : 2 ≤ q) (hr : 1 ≤ r)
    (hlarge : 4 * r ^ 2 * Nat.clog 2 q ≤ q) :
    let p := 2 * r * Nat.clog 2 q
    (Fintype.card (SkewedGridV p q r)) ^ r ≤
      (obddSize (monotoneTwoCNFFn (skewedGridGraph p q r))) ^ 2 := by
  intro p
  have hcard : Fintype.card (SkewedGridV p q r) ≤ q ^ 2 := by
    have h1 : Fintype.card (SkewedGridV p q r) = p * (2 * (r * q) - 1) := by
      simp [SkewedGridV, Fintype.card_prod]
    have h2 : p * (2 * (r * q) - 1) ≤ p * (2 * (r * q)) :=
      Nat.mul_le_mul_left p (Nat.sub_le _ _)
    have h3 : p * (2 * (r * q)) = (4 * r ^ 2 * Nat.clog 2 q) * q := by
      change 2 * r * Nat.clog 2 q * (2 * (r * q)) = (4 * r ^ 2 * Nat.clog 2 q) * q
      ring
    calc
      Fintype.card (SkewedGridV p q r) ≤ (4 * r ^ 2 * Nat.clog 2 q) * q := h1 ▸ h3 ▸ h2
      _ ≤ q * q := Nat.mul_le_mul_right q hlarge
      _ = q ^ 2 := by ring
  calc
    (Fintype.card (SkewedGridV p q r)) ^ r
        ≤ (q ^ 2) ^ r := Nat.pow_le_pow_left hcard r
    _ = (q ^ r) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (obddSize (monotoneTwoCNFFn (skewedGridGraph p q r))) ^ 2 :=
      Nat.pow_le_pow_left (skewedGrid_obddSize_ge_pow q r hq hr) 2

/-- **Lemma 21**: for `q ≥ 2`, `r ≥ 1`, and `p = 2 * r * Nat.clog 2 q`,
`r ≤ lu(skewedGridGraph p q r) ≤ r + 2`. -/
theorem skewedGrid_luMimWidth_bounds (q r : ℕ) (hq : 2 ≤ q) (hr : 1 ≤ r) :
    let p := 2 * r * Nat.clog 2 q
    r ≤ luMimWidth (skewedGridGraph p q r) ∧
      luMimWidth (skewedGridGraph p q r) ≤ r + 2 := by
  classical
  intro p
  have hclog : 1 ≤ Nat.clog 2 q := by
    have : 0 < Nat.clog 2 q := Nat.clog_pos (by omega) (by omega)
    omega
  have hp : 2 ≤ p := by
    change 2 ≤ 2 * r * Nat.clog 2 q
    nlinarith
  have hLpos : 0 < 2 * (r * q) - 1 := by
    have : 2 ≤ r * q := by nlinarith
    omega
  constructor
  · -- Lower bound `r ≤ lu(G)`.
    refine le_luMimWidth_of_forall_perm fun π => ?_
    rcases skewedGrid_perm_dichotomy hp hq hr π with ⟨k, hk, ℓ, hsep⟩ | ⟨k, hk, M, hM, hMcard⟩
    · -- Take one core-matching edge per main interval `m : Fin r` at index `j = 0`.
      let j0 : Fin q := ⟨0, by omega⟩
      let edgeOf : Fin r → Sym2 (SkewedGridV p q r) := fun m =>
        s(horizTopV ℓ m j0, horizBotV ℓ m j0)
      let M : Finset (Sym2 (SkewedGridV p q r)) := Finset.univ.image edgeOf
      have hinj : Function.Injective edgeOf := by
        intro m₁ m₂ heq
        have hmem : horizTopV ℓ m₁ j0 ∈ edgeOf m₂ := heq ▸ by simp [edgeOf]
        rcases Sym2.mem_iff.mp hmem with h | h <;>
          exact (mainPos_injective (congrArg Prod.snd h)).1
      have hM_card : M.card = r := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hM : IsCutInducedMatching (upperSubgraph (skewedGridGraph p q r) (prefixSet π k))
          (prefixSet π k) M := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro e he
          obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp he
          have hadj : (skewedGridGraph p q r).Adj (horizTopV ℓ m j0) (horizBotV ℓ m j0) := by
            rw [horizTopV, horizBotV, skewedGridGraph_adj_main_iff]
            exact ⟨rfl, Or.inl ⟨rfl, le_rfl⟩⟩
          rcases hsep with ⟨hU, _⟩ | ⟨hV, _⟩
          · exact ⟨hadj, Or.inl (hU (Finset.mem_image.mpr ⟨(m, j0), Finset.mem_univ _, rfl⟩))⟩
          · exact ⟨hadj, Or.inr (hV (Finset.mem_image.mpr ⟨(m, j0), Finset.mem_univ _, rfl⟩))⟩
        · intro e₁ he₁ e₂ he₂ hne u hu v hv
          obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp he₁
          obtain ⟨m₂, _, rfl⟩ := Finset.mem_image.mp he₂
          have hm_ne : m₁ ≠ m₂ := fun h => hne (by subst h; rfl)
          have hu2 : u.2 = mainPos m₁ j0 := by
            rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rfl
          have hv2 : v.2 = mainPos m₂ j0 := by
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> rfl
          have huv : u ≠ v := fun h =>
            hm_ne (mainPos_injective (hu2.symm.trans (congrArg Prod.snd h |>.trans hv2))).1
          refine ⟨huv, fun hadj => ?_⟩
          have hu_eq : u = (u.1, mainPos m₁ j0) := Prod.ext rfl hu2
          have hv_eq : v = (v.1, mainPos m₂ j0) := Prod.ext rfl hv2
          have hadj' : (skewedGridGraph p q r).Adj (u.1, mainPos m₁ j0) (v.1, mainPos m₂ j0) := by
            rw [← hu_eq, ← hv_eq]
            exact hadj.1
          rw [skewedGridGraph_adj_main_iff] at hadj'
          exact hm_ne hadj'.1
        · intro e he
          obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp he
          rcases hsep with ⟨hU, hV⟩ | ⟨hV, hU⟩
          · exact ⟨horizTopV ℓ m j0,
              hU (Finset.mem_image.mpr ⟨(m, j0), Finset.mem_univ _, rfl⟩),
              horizBotV ℓ m j0,
              Finset.disjoint_left.mp hV (Finset.mem_image.mpr ⟨(m, j0), Finset.mem_univ _, rfl⟩),
              rfl⟩
          · exact ⟨horizBotV ℓ m j0,
              hV (Finset.mem_image.mpr ⟨(m, j0), Finset.mem_univ _, rfl⟩),
              horizTopV ℓ m j0,
              Finset.disjoint_left.mp hU (Finset.mem_image.mpr ⟨(m, j0), Finset.mem_univ _, rfl⟩),
              Sym2.eq_swap⟩
      calc
        r = M.card := hM_card.symm
        _ ≤ maxCutInducedMatching (upperSubgraph (skewedGridGraph p q r) (prefixSet π k))
              (prefixSet π k) := le_maxCutInducedMatching_of_matching hM
        _ ≤ permWidth (upperSubgraph (skewedGridGraph p q r)) π :=
          permWidth_le_iff.mp (le_refl _) k hk
    · have hp2 : r ≤ p / 2 := by
        have : p / 2 = r * Nat.clog 2 q := by
          change (2 * r * Nat.clog 2 q) / 2 = r * Nat.clog 2 q
          rw [Nat.mul_assoc]; exact Nat.mul_div_right _ (by omega)
        rw [this]
        exact Nat.le_mul_of_pos_right r (by omega)
      calc
        r ≤ p / 2 := hp2
        _ = M.card := hMcard.symm
        _ ≤ maxCutInducedMatching (upperSubgraph (skewedGridGraph p q r) (prefixSet π k))
              (prefixSet π k) := le_maxCutInducedMatching_of_matching hM
        _ ≤ permWidth (upperSubgraph (skewedGridGraph p q r)) π :=
          permWidth_le_iff.mp (le_refl _) k hk
  · -- Upper bound `lu(G) ≤ r + 2` via layer-by-layer left-to-right permutation `rectGridPerm`.
    let L := 2 * (r * q) - 1
    let π := rectGridPerm p L hLpos
    have hmem := rectGridPerm_mem_prefixSet p L hLpos
    refine (luMimWidth_le_permWidth (skewedGridGraph p q r) π).trans ?_
    rw [permWidth_le_iff]
    intro k hk
    rw [maxCutInducedMatching_le_iff]
    intro M hM
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hM0 : M = ∅ := by
        ext e
        simp only [Finset.notMem_empty, iff_false]
        intro he
        obtain ⟨u, hu, _, _, _⟩ := hM.2 e he
        rw [prefixSet_zero] at hu
        exact Finset.notMem_empty _ hu
      simp [hM0]
    · have hk1 : k - 1 < Fintype.card (SkewedGridV p q r) := by omega
      let lastV : SkewedGridV p q r := π ⟨k - 1, hk1⟩
      have hlast_rank : lastV.1.val * L + lastV.2.val = k - 1 := by
        have h1 : (π.symm lastV).val = k - 1 := by simp [lastV]
        rw [← rectGridPerm_symm_val p L hLpos lastV]
        exact h1
      let x := lastV.1.val
      let r' := (lastV.2.val / 2) / q
      have hr'_lt : r' < r := by
        have h1 : lastV.2.val / 2 < r * q := by
          have := lastV.2.isLt
          omega
        exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq h1 (Nat.mul_comm r q))
      -- Layer bounds for vertices in / out of `prefixSet π k`.
      have hin_le : ∀ u ∈ prefixSet π k,
          u.1.val ≤ x ∧ (u.1.val = x → u.2.val ≤ lastV.2.val) := by
        intro u hu
        rw [hmem] at hu
        constructor
        · by_contra hgt
          have h1 : lastV.1.val * L + lastV.2.val < (x + 1) * L := by
            have := lastV.2.isLt; simp only [x]; nlinarith
          have h2 : (x + 1) * L ≤ u.1.val * L := Nat.mul_le_mul_right L (by omega)
          omega
        · intro hux
          dsimp only [x] at hux
          rw [hux] at hu
          omega
      have hout_ge : ∀ v, v ∉ prefixSet π k →
          x ≤ v.1.val ∧ (v.1.val = x → lastV.2.val < v.2.val) := by
        intro v hv
        rw [hmem] at hv
        constructor
        · by_contra hlt
          have h1 : v.1.val * L + v.2.val < (v.1.val + 1) * L := by
            have := v.2.isLt; nlinarith
          have h2 : (v.1.val + 1) * L ≤ lastV.1.val * L := Nat.mul_le_mul_right L (by omega)
          omega
        · intro hvx
          dsimp only [x] at hvx
          rw [hvx] at hv
          omega
      -- Split `M` into three disjoint categories:
      -- `M1`: edges between layer `x` and `x + 1` (each maps injectively to an interval `≤ r'`)
      -- `M2`: edges between layer `x - 1` and `x` (each maps injectively to an interval `≥ r'`)
      -- `M3`: edges with both endpoints in layer `x` (at most 1 edge!)
      -- Actually prove `M.card ≤ (r' + 1) + (r - r') + 1 = r + 2` via `M1, M2, M3`!
      let M1 := M.filter fun e => ∃ u ∈ prefixSet π k, ∃ v, v ∉ prefixSet π k ∧
        e = s(u, v) ∧ u.1.val = x ∧ v.1.val = x + 1
      let M2 := M.filter fun e => ∃ u ∈ prefixSet π k, ∃ v, v ∉ prefixSet π k ∧
        e = s(u, v) ∧ u.1.val + 1 = x ∧ v.1.val = x
      let M3 := M.filter fun e => ∃ u ∈ prefixSet π k, ∃ v, v ∉ prefixSet π k ∧
        e = s(u, v) ∧ u.1.val = x ∧ v.1.val = x
      have hM_cov : M ⊆ M1 ∪ M2 ∪ M3 := by
        intro e he
        obtain ⟨u, hu, v, hv, rfl⟩ := hM.2 e he
        have hadj : (skewedGridGraph p q r).Adj u v := (hM.1.1 s(u, v) he).1
        have hux := (hin_le u hu).1
        have hvx := (hout_ge v hv).1
        rcases hadj with ⟨h1, _⟩ | ⟨_, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
        · have : u.1.val = v.1.val := congrArg Fin.val h1
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨he, u, hu, v, hv, rfl, by omega, by omega⟩)
        · by_cases h : u.1.val = x
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨he, u, hu, v, hv, rfl, h, by omega⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨he, u, hu, v, hv, rfl, by omega, by omega⟩))
        · omega
      -- Half-graph (`SKEW`) uniqueness helper: two edges in `M` between layers `a` and `a + 1`
      -- within the same interval must be equal!
      have hskew_uniq : ∀ (a : ℕ) {u₁ v₁ u₂ v₂ : SkewedGridV p q r},
          s(u₁, v₁) ∈ M → s(u₂, v₂) ∈ M →
          u₁ ∈ prefixSet π k → u₂ ∈ prefixSet π k →
          u₁.1.val = a → v₁.1.val = a + 1 →
          u₂.1.val = a → v₂.1.val = a + 1 →
          (u₁.2.val / 2) / q = (u₂.2.val / 2) / q →
          s(u₁, v₁) = s(u₂, v₂) := by
        intro a u₁ v₁ u₂ v₂ hm₁ hm₂ hu₁ hu₂ ha₁ hb₁ ha₂ hb₂ hsame
        by_contra hne
        have hadj₁ : (skewedGridGraph p q r).Adj u₁ v₁ := (hM.1.1 s(u₁, v₁) hm₁).1
        have hadj₂ : (skewedGridGraph p q r).Adj u₂ v₂ := (hM.1.1 s(u₂, v₂) hm₂).1
        have h1 : u₁.2.val % 2 = 0 ∧ v₁.2.val % 2 = 0 ∧
            (u₁.2.val / 2) / q = (v₁.2.val / 2) / q ∧
            (u₁.2.val / 2) % q ≤ (v₁.2.val / 2) % q := by
          rcases hadj₁ with ⟨h, _⟩ | ⟨e1, e2, hm, ⟨_, hj⟩ | ⟨hl, _⟩⟩
          · have := congrArg Fin.val h; omega
          · exact ⟨e1, e2, hm, hj⟩
          · omega
        have h2 : u₂.2.val % 2 = 0 ∧ v₂.2.val % 2 = 0 ∧
            (u₂.2.val / 2) / q = (v₂.2.val / 2) / q ∧
            (u₂.2.val / 2) % q ≤ (v₂.2.val / 2) % q := by
          rcases hadj₂ with ⟨h, _⟩ | ⟨e1, e2, hm, ⟨_, hj⟩ | ⟨hl, _⟩⟩
          · have := congrArg Fin.val h; omega
          · exact ⟨e1, e2, hm, hj⟩
          · omega
        rcases le_total ((u₁.2.val / 2) % q) ((u₂.2.val / 2) % q) with hle | hle
        · exact (hM.1.2 hm₁ hm₂ hne (by simp) (by simp)).2
            ⟨Or.inr ⟨h1.1, h2.2.1, hsame.trans h2.2.2.1,
              Or.inl ⟨by omega, hle.trans h2.2.2.2⟩⟩, Or.inl hu₁⟩
        · exact (hM.1.2 hm₂ hm₁ (Ne.symm hne) (by simp) (by simp)).2
            ⟨Or.inr ⟨h2.1, h1.2.1, hsame.symm.trans h1.2.2.1,
              Or.inl ⟨by omega, hle.trans h1.2.2.2⟩⟩, Or.inl hu₂⟩
      -- Bound `M1.card ≤ r' + 1`.
      have hM1_card : M1.card ≤ r' + 1 := by
        let f1 : Sym2 (SkewedGridV p q r) → ℕ := fun e =>
          if h : e ∈ M1 then
            let u := (Finset.mem_filter.mp h).2.choose
            (u.2.val / 2) / q
          else 0
        have hf1_mem : ∀ e ∈ M1, f1 e ∈ Finset.range (r' + 1) := by
          intro e he
          have hsp := (Finset.mem_filter.mp he).2.choose_spec
          set u := (Finset.mem_filter.mp he).2.choose
          have hfe : f1 e = (u.2.val / 2) / q := dite_eq_left he
          rw [hfe, Finset.mem_range, Nat.lt_succ_iff]
          obtain ⟨v, _, _, hux, _⟩ := hsp.2
          have hle := (hin_le u hsp.1).2 hux
          exact Nat.div_le_div_right (Nat.div_le_div_right hle)
        have hf1_inj : Set.InjOn f1 (M1 : Set (Sym2 (SkewedGridV p q r))) := by
          intro e₁ he₁ e₂ he₂ hfe
          have hsp₁ := (Finset.mem_filter.mp he₁).2.choose_spec
          have hsp₂ := (Finset.mem_filter.mp he₂).2.choose_spec
          set u₁ := (Finset.mem_filter.mp he₁).2.choose
          set u₂ := (Finset.mem_filter.mp he₂).2.choose
          obtain ⟨v₁, _, he₁_eq, hux₁, hvx₁⟩ := hsp₁.2
          obtain ⟨v₂, _, he₂_eq, hux₂, hvx₂⟩ := hsp₂.2
          have hf₁ : f1 e₁ = (u₁.2.val / 2) / q := dite_eq_left he₁
          have hf₂ : f1 e₂ = (u₂.2.val / 2) / q := dite_eq_left he₂
          rw [hf₁, hf₂] at hfe
          rw [he₁_eq, he₂_eq]
          exact hskew_uniq x (he₁_eq ▸ (Finset.mem_filter.mp he₁).1)
            (he₂_eq ▸ (Finset.mem_filter.mp he₂).1) hsp₁.1 hsp₂.1 hux₁ hvx₁ hux₂ hvx₂ hfe
        calc
          M1.card = (M1.image f1).card := (Finset.card_image_of_injOn hf1_inj).symm
          _ ≤ (Finset.range (r' + 1)).card :=
            Finset.card_le_card (Finset.image_subset_iff.mpr hf1_mem)
          _ = r' + 1 := Finset.card_range _
      -- Bound `M2.card ≤ r - r'`.
      have hM2_card : M2.card ≤ r - r' := by
        let f2 : Sym2 (SkewedGridV p q r) → ℕ := fun e =>
          if h : e ∈ M2 then
            let v := (Finset.mem_filter.mp h).2.choose_spec.2.choose
            (v.2.val / 2) / q - r'
          else 0
        have hf2_mem : ∀ e ∈ M2, f2 e ∈ Finset.range (r - r') := by
          intro e he
          have hsp := (Finset.mem_filter.mp he).2.choose_spec
          set v := hsp.2.choose
          have hfe : f2 e = (v.2.val / 2) / q - r' := dite_eq_left he
          rw [hfe, Finset.mem_range]
          have hv_lt : (v.2.val / 2) / q < r := by
            have : v.2.val / 2 < r * q := by have := v.2.isLt; omega
            exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
          omega
        have hf2_inj : Set.InjOn f2 (M2 : Set (Sym2 (SkewedGridV p q r))) := by
          intro e₁ he₁ e₂ he₂ hfe
          have hsp₁ := (Finset.mem_filter.mp he₁).2.choose_spec
          have hsp₂ := (Finset.mem_filter.mp he₂).2.choose_spec
          set u₁ := (Finset.mem_filter.mp he₁).2.choose
          set u₂ := (Finset.mem_filter.mp he₂).2.choose
          set v₁ := hsp₁.2.choose
          set v₂ := hsp₂.2.choose
          obtain ⟨hv₁, he₁_eq, hux₁, hvx₁⟩ := hsp₁.2.choose_spec
          obtain ⟨hv₂, he₂_eq, hux₂, hvx₂⟩ := hsp₂.2.choose_spec
          have hf₁ : f2 e₁ = (v₁.2.val / 2) / q - r' := dite_eq_left he₁
          have hf₂ : f2 e₂ = (v₂.2.val / 2) / q - r' := dite_eq_left he₂
          rw [hf₁, hf₂] at hfe
          have hv₁_ge : r' ≤ (v₁.2.val / 2) / q :=
            Nat.div_le_div_right (Nat.div_le_div_right ((hout_ge v₁ hv₁).2 hvx₁).le)
          have hv₂_ge : r' ≤ (v₂.2.val / 2) / q :=
            Nat.div_le_div_right (Nat.div_le_div_right ((hout_ge v₂ hv₂).2 hvx₂).le)
          have hsame_v : (v₁.2.val / 2) / q = (v₂.2.val / 2) / q := by omega
          have hm₁ : s(u₁, v₁) ∈ M := he₁_eq ▸ (Finset.mem_filter.mp he₁).1
          have hm₂ : s(u₂, v₂) ∈ M := he₂_eq ▸ (Finset.mem_filter.mp he₂).1
          have hsame_u1 : (u₁.2.val / 2) / q = (v₁.2.val / 2) / q := by
            have hadj : (skewedGridGraph p q r).Adj u₁ v₁ := (hM.1.1 s(u₁, v₁) hm₁).1
            rcases hadj with ⟨h, _⟩ | ⟨_, _, hm, _⟩
            · have := congrArg Fin.val h
              change u₁.1.val + 1 = x at hux₁
              change v₁.1.val = x at hvx₁
              omega
            · exact hm
          have hsame_u2 : (u₂.2.val / 2) / q = (v₂.2.val / 2) / q := by
            have hadj : (skewedGridGraph p q r).Adj u₂ v₂ := (hM.1.1 s(u₂, v₂) hm₂).1
            rcases hadj with ⟨h, _⟩ | ⟨_, _, hm, _⟩
            · have := congrArg Fin.val h
              change u₂.1.val + 1 = x at hux₂
              change v₂.1.val = x at hvx₂
              omega
            · exact hm
          rw [he₁_eq, he₂_eq]
          exact hskew_uniq (x - 1) hm₁ hm₂ hsp₁.1 hsp₂.1 (by omega) (by omega)
            (by omega) (by omega) (hsame_u1.trans (hsame_v.trans hsame_u2.symm))
        calc
          M2.card = (M2.image f2).card := (Finset.card_image_of_injOn hf2_inj).symm
          _ ≤ (Finset.range (r - r')).card :=
            Finset.card_le_card (Finset.image_subset_iff.mpr hf2_mem)
          _ = r - r' := Finset.card_range _
      -- Bound `M3.card ≤ 1` (the single layer-path edge between `lastV.2` and `lastV.2 + 1`).
      have hM3_card : M3.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro e₁ he₁ e₂ he₂
        obtain ⟨hm₁, u₁, hu₁, v₁, hv₁, rfl, hux₁, hvx₁⟩ := Finset.mem_filter.mp he₁
        obtain ⟨hm₂, u₂, hu₂, v₂, hv₂, rfl, hux₂, hvx₂⟩ := Finset.mem_filter.mp he₂
        have hunique : ∀ u v : SkewedGridV p q r, s(u, v) ∈ M →
            u ∈ prefixSet π k → v ∉ prefixSet π k →
            u.1.val = x → v.1.val = x →
            u.2.val = lastV.2.val ∧ v.2.val = lastV.2.val + 1 := by
          intro u v huv hu hv hux hvx
          have hle := (hin_le u hu).2 hux
          have hgt := (hout_ge v hv).2 hvx
          have hadj : (skewedGridGraph p q r).Adj u v := (hM.1.1 s(u, v) huv).1
          rcases hadj with ⟨_, hstep | hstep⟩ | ⟨_, _, _, ⟨hl, _⟩ | ⟨hl, _⟩⟩
          · omega
          · omega
          · omega
          · omega
        have h1 := hunique u₁ v₁ hm₁ hu₁ hv₁ hux₁ hvx₁
        have h2 := hunique u₂ v₂ hm₂ hu₂ hv₂ hux₂ hvx₂
        have hu_eq : u₁ = u₂ := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        have hv_eq : v₁ = v₂ := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        rw [hu_eq, hv_eq]
      calc
        M.card ≤ (M1 ∪ M2 ∪ M3).card := Finset.card_le_card hM_cov
        _ ≤ (M1 ∪ M2).card + M3.card := Finset.card_union_le _ _
        _ ≤ M1.card + M2.card + M3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (r' + 1) + (r - r') + 1 := by omega
        _ = r + 2 := by omega

/-- Helper arithmetic bound: `4 * m^3 ≤ 2^m` for all `m ≥ 16`. -/
private theorem four_mul_cube_le_two_pow : ∀ m : ℕ, 16 ≤ m → 4 * m ^ 3 ≤ 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le (show 16 ≤ m + 1 from hm) with h16 | hgt
    · have hm15 : m = 15 := by omega
      subst hm15
      decide
    · have hih := ih (by omega)
      have hm16 : 16 ≤ m := by omega
      have hcube : 16 * m ^ 2 ≤ m ^ 3 := by nlinarith
      have hstep : 4 * (m + 1) ^ 3 ≤ 2 * (4 * m ^ 3) := by nlinarith
      calc
        4 * (m + 1) ^ 3 ≤ 2 * (4 * m ^ 3) := hstep
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 hih
        _ = 2 ^ (m + 1) := by rw [pow_succ']

/-- For every fixed `r ≥ 1` and threshold `q₀`, there exists `q ≥ max 2 q₀` satisfying
`4 * r^2 * Nat.clog 2 q ≤ q`. -/
theorem exists_large_q_for_skewedGrid (r q₀ : ℕ) (hr : 1 ≤ r) :
    ∃ q ≥ max 2 q₀, 4 * r ^ 2 * Nat.clog 2 q ≤ q := by
  let k := max (q₀ + 1) (r + 16)
  have hk16 : 16 ≤ k := le_trans (by omega) (le_max_right _ _)
  have hkr : r ≤ k := le_trans (by omega) (le_max_right _ _)
  have hq0 : q₀ < k := lt_of_lt_of_le (Nat.lt_succ_self q₀) (le_max_left _ _)
  refine ⟨2 ^ k, ?_, ?_⟩
  · have hlin : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 1 ≤ k by omega)
      simpa using this
    exact max_le h2 (by omega)
  · rw [Nat.clog_pow 2 k (by omega)]
    have hsq : r ^ 2 ≤ k ^ 2 := by nlinarith
    have h1 : 4 * r ^ 2 * k ≤ 4 * k ^ 3 := by nlinarith
    exact h1.trans (four_mul_cube_le_two_pow k hk16)

/-- **Theorem 22 (best possible bounds, fixed `r ≥ 1`)**:
For every fixed `r ≥ 1` and every size threshold `N`:
1. There exists a rectangular grid `G₁` of at least `N` vertices with `r ≤ lu(G₁) ≤ 2r + 1` and
   `obddSize (φ(G₁)) ≤ |V(G₁)| * 2^(2r + 1) + 2` (linear in `n`, FPT in `r`).
2. There exists a skewed grid `G₂` of at least `N` vertices with `r ≤ lu(G₂) ≤ r + 2` and
   `(|V(G₂)|)^r ≤ (obddSize (φ(G₂)))^2` (i.e. `obddSize (φ(G₂)) ≥ n^(r/2)`). -/
theorem theorem22_best_possible_fixed_r (r N : ℕ) (hr : 1 ≤ r) :
    (∃ p : ℕ, N ≤ Fintype.card (Fin p × Fin (2 * r)) ∧
      r ≤ luMimWidth (rectGridGraph p (2 * r)) ∧
      luMimWidth (rectGridGraph p (2 * r)) ≤ 2 * r + 1 ∧
      obddSize (monotoneTwoCNFFn (rectGridGraph p (2 * r))) ≤
        Fintype.card (Fin p × Fin (2 * r)) * 2 ^ (2 * r + 1) + 2) ∧
    (∃ q : ℕ, 2 ≤ q ∧
      let p := 2 * r * Nat.clog 2 q
      N ≤ Fintype.card (SkewedGridV p q r) ∧
      r ≤ luMimWidth (skewedGridGraph p q r) ∧
      luMimWidth (skewedGridGraph p q r) ≤ r + 2 ∧
      (Fintype.card (SkewedGridV p q r)) ^ r ≤
        (obddSize (monotoneTwoCNFFn (skewedGridGraph p q r))) ^ 2) := by
  constructor
  · let p := max (2 * r) N
    refine ⟨p, ?_, ?_, ?_, ?_⟩
    · simp only [Fintype.card_prod, Fintype.card_fin]
      have hpN : N ≤ p := le_max_right _ _
      nlinarith
    · have h := le_luMimWidth_rectGridGraph p (2 * r) (by omega) (by omega)
      have hp2 : r ≤ p / 2 := by
        have : 2 * r ≤ p := le_max_left _ _
        omega
      have hc2 : (2 * r) / 2 = r := Nat.mul_div_right r (by omega)
      rw [hc2] at h
      exact (le_min hp2 le_rfl).trans h
    · exact (rectGridGraph_traces_le_and_luMimWidth_le p (2 * r) (by omega)).2
    · simpa [Fintype.card_prod] using rectGridGraph_obddSize_le p (2 * r) (by omega)
  · obtain ⟨q, hq_ge, hlarge⟩ := exists_large_q_for_skewedGrid r N hr
    have hq2 : 2 ≤ q := le_trans (le_max_left _ _) hq_ge
    have hqN : N ≤ q := le_trans (le_max_right _ _) hq_ge
    refine ⟨q, hq2, ?_, ?_, ?_, ?_⟩
    · simp only [SkewedGridV, Fintype.card_prod, Fintype.card_fin]
      have hclog : 1 ≤ Nat.clog 2 q := Nat.clog_pos (by omega) (by omega)
      have hp1 : 1 ≤ 2 * r * Nat.clog 2 q := by nlinarith
      have hL : q ≤ 2 * (r * q) - 1 := by
        have : q ≤ r * q := Nat.le_mul_of_pos_left q hr
        omega
      exact hqN.trans (hL.trans (Nat.le_mul_of_pos_left _ hp1))
    · exact (skewedGrid_luMimWidth_bounds q r hq2 hr).1
    · exact (skewedGrid_luMimWidth_bounds q r hq2 hr).2
    · exact skewedGrid_obddSize_sq_ge_card_pow q r hq2 hr hlarge

/-- **Theorem 22 (Introduction form — growing `r`, literal `2^O(lu(G))` vs `n^Ω(lu(G))`)**:
For every `r ≥ 1`, the square grid `G₁ = G_{2r, 2r}` satisfies `r ≤ lu(G₁) ≤ 2r + 1` and
`obddSize (φ(G₁)) ≤ 2^(6 * lu(G₁))`, while for sufficiently large `q`, the skewed grid `G₂`
satisfies `r ≤ lu(G₂) ≤ r + 2` and `(|V(G₂)|)^r ≤ (obddSize (φ(G₂)))^2`. -/
theorem theorem22_best_possible_classes (r : ℕ) (hr : 1 ≤ r) :
    (r ≤ luMimWidth (rectGridGraph (2 * r) (2 * r)) ∧
      luMimWidth (rectGridGraph (2 * r) (2 * r)) ≤ 2 * r + 1 ∧
      obddSize (monotoneTwoCNFFn (rectGridGraph (2 * r) (2 * r))) ≤
        2 ^ (6 * luMimWidth (rectGridGraph (2 * r) (2 * r)))) ∧
    (∃ q : ℕ, 2 ≤ q ∧
      let p := 2 * r * Nat.clog 2 q
      r ≤ luMimWidth (skewedGridGraph p q r) ∧
      luMimWidth (skewedGridGraph p q r) ≤ r + 2 ∧
      (Fintype.card (SkewedGridV p q r)) ^ r ≤
        (obddSize (monotoneTwoCNFFn (skewedGridGraph p q r))) ^ 2) := by
  constructor
  · obtain ⟨hlo, hhi, hobdd⟩ := squareGrid_luMimWidth_and_obddSize r hr
    exact ⟨hlo, hhi, hobdd.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
  · obtain ⟨q, hq_ge, hlarge⟩ := exists_large_q_for_skewedGrid r 2 hr
    have hq2 : 2 ≤ q := le_trans (le_max_left _ _) hq_ge
    exact ⟨q, hq2, (skewedGrid_luMimWidth_bounds q r hq2 hr).1,
      (skewedGrid_luMimWidth_bounds q r hq2 hr).2,
      skewedGrid_obddSize_sq_ge_card_pow q r hq2 hr hlarge⟩

end SkewedGridFamily

end Papers.lipics_ipec_2021_25
