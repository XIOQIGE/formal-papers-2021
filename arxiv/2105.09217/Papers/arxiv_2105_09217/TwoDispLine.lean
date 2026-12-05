module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan K. Mishra, Gautam K. Das,
   "Approximation Algorithms For The Euclidean Dispersion Problems", arXiv:2105.09217,
   https://arxiv.org/abs/2105.09217. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09217.Framework

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4.2: Exact `O(n⁴)` Algorithm for `2`-Dispersion on a Line

This module formalizes Section 4.2 (`main.tex:319–390`, `arXiv:2105.09217`):

- Lemma 4.7 (`\label{lemmaline}`, `main.tex:323`): for a `2`-dispersion solution point `s₀*` and
  supporting points `sᵣ*, sₜ*` on a line, `sᵣ*` and `sₜ*` lie on opposite sides of `s₀*` and the
  three points are consecutive in `S*`.
- Exact order characterization `le_dispersionCost_two_real_iff`: on `ℝ`,
  `α ≤ dispersionCost 2 S ↔ ∀ a < b < c ∈ S, α ≤ c - a`.
- Lemma 4.8 (`\label{implemma_line}`, `main.tex:344`): starting from `S₃ = {s₀*, sᵣ*, sₜ*}` with
  `α = cost₂(S₃)`, every iteration `i = 3, …, k` of Algorithm 2's inner loop (`λ = 1`) succeeds
  and maintains `cost₂(Sᵢ) = α`.
- Theorem 4.10 (`main.tex:385`): `dispersionAlgorithm P k 2 (dispersionFactor 2 true)` returns
  an optimal `k`-element solution for the `2`-dispersion problem on a line in polynomial time
  (see `TwoDispLineFast.lean` for the amortized `O(n⁴)` two-pointer realization).
-/

public section

namespace Papers.arxiv_2105_09217

open Cslib.Algorithms.Lean

section LineGeometry

/-- **Lemma 4.7** (`\label{lemmaline}`, `main.tex:323`, generalized to any finite set `S ⊂ ℝ`):
if `s₀` is a `2`-dispersion solution point of `S` with supporting points `sᵣ, sₜ`, then `sᵣ` and
`sₜ` lie on opposite sides of `s₀` and the three points are consecutive in `S`. -/
theorem lemma_line_solutionPoint_consecutive {S : Finset ℝ} {s₀ sᵣ sₜ : ℝ}
    (hsol : IsTwoSolutionPoint S s₀ sᵣ sₜ) :
    ((sᵣ < s₀ ∧ s₀ < sₜ) ∨ (sₜ < s₀ ∧ s₀ < sᵣ)) ∧
      ∀ s ∈ S, s ≠ s₀ → ¬ (min sᵣ sₜ < s ∧ s < max sᵣ sₜ) := by
  have hr0 := hsol.sᵣ_ne_s₀
  have ht0 := hsol.sₜ_ne_s₀
  have hrt := hsol.sᵣ_ne_sₜ
  have hopp : (sᵣ < s₀ ∧ s₀ < sₜ) ∨ (sₜ < s₀ ∧ s₀ < sᵣ) := by
    rcases lt_or_gt_of_ne hr0 with hr_lt | hr_gt <;>
    rcases lt_or_gt_of_ne ht0 with ht_lt | ht_gt
    · -- Both `sᵣ, sₜ < s₀`: contradiction at the larger of `sᵣ, sₜ`.
      exfalso
      rcases lt_or_gt_of_ne hrt with hrt_lt | hrt_gt
      · have hle := dispersionCost_two_le_add hsol.mem_sₜ hsol.mem_sᵣ hsol.mem_s₀
          hrt ht0.symm hr0
        rw [hsol.cost_eq] at hle
        simp only [Real.dist_eq] at hle
        rw [abs_of_pos (by linarith : 0 < s₀ - sᵣ), abs_of_pos (by linarith : 0 < s₀ - sₜ),
          abs_of_pos (by linarith : 0 < sₜ - sᵣ), abs_of_neg (by linarith : sₜ - s₀ < 0)] at hle
        linarith
      · have hle := dispersionCost_two_le_add hsol.mem_sᵣ hsol.mem_sₜ hsol.mem_s₀
          hrt.symm hr0.symm ht0
        rw [hsol.cost_eq] at hle
        simp only [Real.dist_eq] at hle
        rw [abs_of_pos (by linarith : 0 < s₀ - sᵣ), abs_of_pos (by linarith : 0 < s₀ - sₜ),
          abs_of_pos (by linarith : 0 < sᵣ - sₜ), abs_of_neg (by linarith : sᵣ - s₀ < 0)] at hle
        linarith
    · exact Or.inl ⟨hr_lt, ht_gt⟩
    · exact Or.inr ⟨ht_lt, hr_gt⟩
    · -- Both `s₀ < sᵣ, sₜ`: contradiction at the smaller of `sᵣ, sₜ`.
      exfalso
      rcases lt_or_gt_of_ne hrt with hrt_lt | hrt_gt
      · have hle := dispersionCost_two_le_add hsol.mem_sᵣ hsol.mem_s₀ hsol.mem_sₜ
          hr0.symm hrt.symm ht0.symm
        rw [hsol.cost_eq] at hle
        simp only [Real.dist_eq] at hle
        rw [abs_of_neg (by linarith : s₀ - sᵣ < 0), abs_of_neg (by linarith : s₀ - sₜ < 0),
          abs_of_pos (by linarith : 0 < sᵣ - s₀), abs_of_neg (by linarith : sᵣ - sₜ < 0)] at hle
        linarith
      · have hle := dispersionCost_two_le_add hsol.mem_sₜ hsol.mem_s₀ hsol.mem_sᵣ
          ht0.symm hrt hr0.symm
        rw [hsol.cost_eq] at hle
        simp only [Real.dist_eq] at hle
        rw [abs_of_neg (by linarith : s₀ - sᵣ < 0), abs_of_neg (by linarith : s₀ - sₜ < 0),
          abs_of_pos (by linarith : 0 < sₜ - s₀), abs_of_neg (by linarith : sₜ - sᵣ < 0)] at hle
        linarith
  refine ⟨hopp, fun s hs hs0 ⟨hlo, hhi⟩ ↦ ?_⟩
  rcases hopp with ⟨hr_lt, ht_gt⟩ | ⟨ht_lt, hr_gt⟩
  · have hmin : min sᵣ sₜ = sᵣ := min_eq_left (by linarith)
    have hmax : max sᵣ sₜ = sₜ := max_eq_right (by linarith)
    rw [hmin] at hlo
    rw [hmax] at hhi
    rcases lt_or_gt_of_ne hs0 with hs_lt | hs_gt
    · have hle := dispersionCost_two_le_add hsol.mem_s₀ hs hsol.mem_sₜ hs0 ht0 (ne_of_lt hhi)
      rw [hsol.cost_eq] at hle
      simp only [Real.dist_eq] at hle
      rw [abs_of_pos (by linarith : 0 < s₀ - sᵣ), abs_of_pos (by linarith : 0 < s₀ - s)] at hle
      linarith
    · have hle := dispersionCost_two_le_add hsol.mem_s₀ hsol.mem_sᵣ hs hr0 hs0 (ne_of_lt hlo)
      rw [hsol.cost_eq] at hle
      simp only [Real.dist_eq] at hle
      rw [abs_of_neg (by linarith : s₀ - sₜ < 0), abs_of_neg (by linarith : s₀ - s < 0)] at hle
      linarith
  · have hmin : min sᵣ sₜ = sₜ := min_eq_right (by linarith)
    have hmax : max sᵣ sₜ = sᵣ := max_eq_left (by linarith)
    rw [hmin] at hlo
    rw [hmax] at hhi
    rcases lt_or_gt_of_ne hs0 with hs_lt | hs_gt
    · have hle := dispersionCost_two_le_add hsol.mem_s₀ hs hsol.mem_sᵣ hs0 hr0 (ne_of_lt hhi)
      rw [hsol.cost_eq] at hle
      simp only [Real.dist_eq] at hle
      rw [abs_of_pos (by linarith : 0 < s₀ - sₜ), abs_of_pos (by linarith : 0 < s₀ - s)] at hle
      linarith
    · have hle := dispersionCost_two_le_add hsol.mem_s₀ hsol.mem_sₜ hs ht0 hs0 (ne_of_lt hlo)
      rw [hsol.cost_eq] at hle
      simp only [Real.dist_eq] at hle
      rw [abs_of_neg (by linarith : s₀ - sᵣ < 0), abs_of_neg (by linarith : s₀ - s < 0)] at hle
      linarith

/-- Exact order characterization of `2`-dispersion cost on `ℝ`: for `|S| ≥ 3`,
`α ≤ dispersionCost 2 S` iff every ordered triple `a < b < c` in `S` satisfies `α ≤ c - a`. -/
theorem le_dispersionCost_two_real_iff {S : Finset ℝ} {α : ℝ} (hcard : 3 ≤ S.card) :
    α ≤ dispersionCost 2 S ↔
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → α ≤ c - a := by
  constructor
  · intro h a ha b hb c hc hab hbc
    have hle := (le_dispersionCost_two_iff hcard).mp h b hb a ha c hc
      (ne_of_lt hab) (ne_of_gt hbc) (ne_of_lt (hab.trans hbc))
    simp only [Real.dist_eq] at hle
    rw [abs_of_pos (by linarith : 0 < b - a), abs_of_neg (by linarith : b - c < 0)] at hle
    linarith
  · intro h
    obtain ⟨s₀, sᵣ, sₜ, hsol⟩ := exists_isTwoSolutionPoint hcard
    have hopp := (lemma_line_solutionPoint_consecutive hsol).1
    rw [hsol.cost_eq]
    simp only [Real.dist_eq]
    rcases hopp with ⟨hr, ht⟩ | ⟨ht, hr⟩
    · rw [abs_of_pos (by linarith : 0 < s₀ - sᵣ), abs_of_neg (by linarith : s₀ - sₜ < 0)]
      have := h sᵣ hsol.mem_sᵣ s₀ hsol.mem_s₀ sₜ hsol.mem_sₜ hr ht
      linarith
    · rw [abs_of_neg (by linarith : s₀ - sᵣ < 0), abs_of_pos (by linarith : 0 < s₀ - sₜ)]
      have := h sₜ hsol.mem_sₜ s₀ hsol.mem_s₀ sᵣ hsol.mem_sᵣ ht hr
      linarith

/-- For ordered points `a < b < c` on `ℝ`, `dispersionCost 2 {a, b, c} = c - a`. -/
theorem dispersionCost_two_triple_real {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    dispersionCost 2 ({a, b, c} : Finset ℝ) = c - a := by
  classical
  have hcard : 3 ≤ ({a, b, c} : Finset ℝ).card := by
    rw [Finset.card_insert_of_notMem (by simp [ne_of_lt hab, ne_of_lt (hab.trans hbc)]),
      Finset.card_pair (ne_of_lt hbc)]
  apply le_antisymm
  · have hle := dispersionCost_two_le_add (S := ({a, b, c} : Finset ℝ))
      (by simp) (by simp) (by simp) (ne_of_lt hab) (ne_of_gt hbc) (ne_of_lt (hab.trans hbc))
    simp only [Real.dist_eq] at hle
    rw [abs_of_pos (by linarith : 0 < b - a), abs_of_neg (by linarith : b - c < 0)] at hle
    linarith
  · rw [le_dispersionCost_two_real_iff hcard]
    intro x hx y hy z hz hxy hyz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;> linarith

private theorem exists_two_min {S : Finset ℝ} (hcard : 2 ≤ S.card) :
    ∃ x₁ x₂ : ℝ, x₁ ∈ S ∧ x₂ ∈ S ∧ x₁ < x₂ ∧ ∀ u ∈ S, u = x₁ ∨ x₂ ≤ u := by
  classical
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let x₁ := S.min' hne
  have hx₁ : x₁ ∈ S := Finset.min'_mem S hne
  have herase_ne : (S.erase x₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx₁]
    omega
  let x₂ := (S.erase x₁).min' herase_ne
  have hx₂_er : x₂ ∈ S.erase x₁ := Finset.min'_mem (S.erase x₁) herase_ne
  have hx₂ : x₂ ∈ S := Finset.mem_of_mem_erase hx₂_er
  have hx₂_ne : x₂ ≠ x₁ := (Finset.mem_erase.mp hx₂_er).1
  have hx₁_le : x₁ ≤ x₂ := Finset.min'_le S x₂ hx₂
  refine ⟨x₁, x₂, hx₁, hx₂, lt_of_le_of_ne hx₁_le hx₂_ne.symm, fun u hu ↦ ?_⟩
  by_cases hux : u = x₁
  · exact Or.inl hux
  · exact Or.inr (Finset.min'_le (S.erase x₁) u (Finset.mem_erase.mpr ⟨hux, hu⟩))

private theorem exists_two_max {S : Finset ℝ} (hcard : 2 ≤ S.card) :
    ∃ y₁ y₂ : ℝ, y₁ ∈ S ∧ y₂ ∈ S ∧ y₁ < y₂ ∧ ∀ u ∈ S, u ≤ y₁ ∨ u = y₂ := by
  classical
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let y₂ := S.max' hne
  have hy₂ : y₂ ∈ S := Finset.max'_mem S hne
  have herase_ne : (S.erase y₂).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hy₂]
    omega
  let y₁ := (S.erase y₂).max' herase_ne
  have hy₁_er : y₁ ∈ S.erase y₂ := Finset.max'_mem (S.erase y₂) herase_ne
  have hy₁ : y₁ ∈ S := Finset.mem_of_mem_erase hy₁_er
  have hy₁_ne : y₁ ≠ y₂ := (Finset.mem_erase.mp hy₁_er).1
  have hy₁_le : y₁ ≤ y₂ := Finset.le_max' S y₁ hy₁
  refine ⟨y₁, y₂, hy₁, hy₂, lt_of_le_of_ne hy₁_le hy₁_ne, fun u hu ↦ ?_⟩
  by_cases huy : u = y₂
  · exact Or.inr huy
  · exact Or.inl (Finset.le_max' (S.erase y₂) u (Finset.mem_erase.mpr ⟨huy, hu⟩))

/-- For `q` strictly to the left of the minimum element `x₁` of `S` (with second-smallest `x₂`),
`pointCost 2 q S = (x₁ - q) + (x₂ - q)`. -/
theorem pointCost_two_of_lt_leftMin {S : Finset ℝ} {x₁ x₂ q : ℝ}
    (hcard : 3 ≤ S.card) (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hx12 : x₁ < x₂)
    (hmin : ∀ u ∈ S, u = x₁ ∨ x₂ ≤ u) (hq : q < x₁) :
    pointCost 2 q S = (x₁ - q) + (x₂ - q) := by
  apply le_antisymm
  · have hle := pointCost_two_le_add hx₁ hx₂ (ne_of_gt hq) (ne_of_gt (hq.trans hx12))
      (ne_of_lt hx12)
    simp only [Real.dist_eq] at hle
    rw [abs_of_neg (by linarith : q - x₁ < 0), abs_of_neg (by linarith : q - x₂ < 0)] at hle
    linarith
  · rw [le_pointCost_two_iff hcard]
    intro u hu v hv _ _ huv
    simp only [Real.dist_eq]
    have hu_ge : x₁ ≤ u := by rcases hmin u hu with rfl | h <;> [exact le_rfl; linarith]
    have hv_ge : x₁ ≤ v := by rcases hmin v hv with rfl | h <;> [exact le_rfl; linarith]
    rw [abs_of_neg (by linarith : q - u < 0), abs_of_neg (by linarith : q - v < 0)]
    rcases hmin u hu with rfl | hu2
    · rcases hmin v hv with rfl | hv2
      · exact absurd rfl huv
      · linarith
    · linarith

/-- For `q` strictly to the right of the maximum element `y₂` of `S` (with second-largest `y₁`),
`pointCost 2 q S = (q - y₂) + (q - y₁)`. -/
theorem pointCost_two_of_gt_rightMax {S : Finset ℝ} {y₁ y₂ q : ℝ}
    (hcard : 3 ≤ S.card) (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) (hy12 : y₁ < y₂)
    (hmax : ∀ u ∈ S, u ≤ y₁ ∨ u = y₂) (hq : y₂ < q) :
    pointCost 2 q S = (q - y₂) + (q - y₁) := by
  apply le_antisymm
  · have hle := pointCost_two_le_add hy₂ hy₁ (ne_of_lt hq) (ne_of_lt (hy12.trans hq))
      (ne_of_gt hy12)
    simp only [Real.dist_eq] at hle
    rw [abs_of_pos (by linarith : 0 < q - y₂), abs_of_pos (by linarith : 0 < q - y₁)] at hle
    linarith
  · rw [le_pointCost_two_iff hcard]
    intro u hu v hv _ _ huv
    simp only [Real.dist_eq]
    have hu_le : u ≤ y₂ := by rcases hmax u hu with h | rfl <;> [linarith; exact le_rfl]
    have hv_le : v ≤ y₂ := by rcases hmax v hv with h | rfl <;> [linarith; exact le_rfl]
    rw [abs_of_pos (by linarith : 0 < q - u), abs_of_pos (by linarith : 0 < q - v)]
    rcases hmax u hu with hu1 | rfl
    · linarith
    · rcases hmax v hv with hv1 | rfl
      · linarith
      · exact absurd rfl huv

/-- Feasibility of inserting `q < x₁` on the left of `S` reduces to `α ≤ x₂ - q`. -/
theorem le_dispersionCost_two_insert_left_iff [DecidableEq ℝ] {S : Finset ℝ}
    {x₁ x₂ q α : ℝ} (hcard : 3 ≤ S.card) (hcost : α ≤ dispersionCost 2 S)
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hx12 : x₁ < x₂)
    (hmin : ∀ u ∈ S, u = x₁ ∨ x₂ ≤ u) (hq : q < x₁) :
    α ≤ dispersionCost 2 (insert q S) ↔ α ≤ x₂ - q := by
  have hqnot : q ∉ S := fun hqS ↦ by rcases hmin q hqS with rfl | h <;> linarith
  have hcard' : 3 ≤ (insert q S).card := by rw [Finset.card_insert_of_notMem hqnot]; omega
  rw [le_dispersionCost_two_real_iff hcard']
  constructor
  · intro h
    exact h q (Finset.mem_insert_self q S) x₁ (Finset.mem_insert_of_mem hx₁)
      x₂ (Finset.mem_insert_of_mem hx₂) hq hx12
  · intro hqx a ha b hb c hc hab hbc
    rw [Finset.mem_insert] at ha hb hc
    have hge : ∀ u ∈ S, x₁ ≤ u := fun u hu ↦ by
      rcases hmin u hu with rfl | h <;> [exact le_rfl; linarith]
    rcases ha with rfl | haS
    · have hbS : b ∈ S := hb.resolve_left (ne_of_gt hab)
      have hcS : c ∈ S := hc.resolve_left (ne_of_gt (hab.trans hbc))
      have hc2 : x₂ ≤ c := by
        rcases hmin c hcS with rfl | h
        · linarith [hge b hbS]
        · exact h
      linarith
    · have hbS : b ∈ S := hb.resolve_left (by linarith [hge a haS])
      have hcS : c ∈ S := hc.resolve_left (by linarith [hge a haS])
      exact (le_dispersionCost_two_real_iff hcard).mp hcost a haS b hbS c hcS hab hbc

/-- Feasibility of inserting `q > y₂` on the right of `S` reduces to `α ≤ q - y₁`. -/
theorem le_dispersionCost_two_insert_right_iff [DecidableEq ℝ] {S : Finset ℝ}
    {y₁ y₂ q α : ℝ} (hcard : 3 ≤ S.card) (hcost : α ≤ dispersionCost 2 S)
    (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) (hy12 : y₁ < y₂)
    (hmax : ∀ u ∈ S, u ≤ y₁ ∨ u = y₂) (hq : y₂ < q) :
    α ≤ dispersionCost 2 (insert q S) ↔ α ≤ q - y₁ := by
  have hqnot : q ∉ S := fun hqS ↦ by rcases hmax q hqS with h | rfl <;> linarith
  have hcard' : 3 ≤ (insert q S).card := by rw [Finset.card_insert_of_notMem hqnot]; omega
  rw [le_dispersionCost_two_real_iff hcard']
  constructor
  · intro h
    exact h y₁ (Finset.mem_insert_of_mem hy₁) y₂ (Finset.mem_insert_of_mem hy₂)
      q (Finset.mem_insert_self q S) hy12 hq
  · intro hqy a ha b hb c hc hab hbc
    rw [Finset.mem_insert] at ha hb hc
    have hle : ∀ u ∈ S, u ≤ y₂ := fun u hu ↦ by
      rcases hmax u hu with h | rfl <;> [linarith; exact le_rfl]
    rcases hc with rfl | hcS
    · have haS : a ∈ S := ha.resolve_left (ne_of_lt (hab.trans hbc))
      have hbS : b ∈ S := hb.resolve_left (ne_of_lt hbc)
      have ha1 : a ≤ y₁ := by
        rcases hmax a haS with h | rfl
        · exact h
        · linarith [hle b hbS]
      linarith
    · have haS : a ∈ S := ha.resolve_left (by linarith [hle c hcS])
      have hbS : b ∈ S := hb.resolve_left (by linarith [hle c hcS])
      exact (le_dispersionCost_two_real_iff hcard).mp hcost a haS b hbS c hcS hab hbc

end LineGeometry

section LineExchangeInvariant

/-- Exchange invariant for Algorithm 2 on a line: `S` has size at least `3`, cost at least `α`,
admits no feasible interior point, and extends to a size-`k` subset `T ⊆ P` of cost at least `α`
in which `S` forms a contiguous block. -/
structure LineInv (P : List ℝ) (k : ℕ) (α : ℝ) (S : Finset ℝ) : Prop where
  /-- `S` has at least `3` elements. -/
  card3 : 3 ≤ S.card
  /-- `S` is contained in `P`. -/
  subP : S ⊆ listToFinset P
  /-- `S` has `2`-dispersion cost at least `α`. -/
  costS : α ≤ dispersionCost 2 S
  /-- No point of `P \ S` strictly between two points of `S` is feasible at threshold `α`. -/
  noInt : ∀ q ∈ P, q ∉ S → (∃ a ∈ S, a < q) → (∃ b ∈ S, q < b) →
    by classical exact dispersionCost 2 (insert q S) < α
  /-- `S` extends as a contiguous block to a `k`-element subset `T ⊆ P` of cost at least `α`. -/
  exists_contig : ∃ T ⊆ listToFinset P, T.card = k ∧ S ⊆ T ∧ α ≤ dispersionCost 2 T ∧
    ∀ t ∈ T, t ∉ S → (∀ u ∈ S, t < u) ∨ (∀ u ∈ S, u < t)

/-- Initialization of `LineInv` at `S₃ = {s₀*, sᵣ*, sₜ*}` from an optimal solution `S*`. -/
theorem lineInv_init {P : List ℝ} {k : ℕ} {Sstar : Finset ℝ}
    {s₀ sᵣ sₜ : ℝ} (hopt : IsOptimalDispersion 2 (listToFinset P) k Sstar)
    (hsol : IsTwoSolutionPoint Sstar s₀ sᵣ sₜ) :
    by
      classical
      exact LineInv P k (dispersionCost 2 ({s₀, sᵣ, sₜ} : Finset ℝ)) ({s₀, sᵣ, sₜ} : Finset ℝ) := by
  classical
  set S₃ : Finset ℝ := {s₀, sᵣ, sₜ}
  set α := dispersionCost 2 S₃
  have hcons := lemma_line_solutionPoint_consecutive hsol
  have hS₃sub : S₃ ⊆ Sstar := by
    intro x hx
    simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hsol.mem_s₀
    · exact hsol.mem_sᵣ
    · exact hsol.mem_sₜ
  have hS₃card : S₃.card = 3 := by
    simp [S₃, hsol.sᵣ_ne_s₀.symm, hsol.sₜ_ne_s₀.symm, hsol.sᵣ_ne_sₜ]
  have hαeq : α = max sᵣ sₜ - min sᵣ sₜ := by
    rcases hcons.1 with ⟨hr, ht⟩ | ⟨ht, hr⟩
    · have hS₃eq : S₃ = {sᵣ, s₀, sₜ} := by ext x; simp [S₃]; tauto
      rw [show α = dispersionCost 2 S₃ from rfl, hS₃eq, dispersionCost_two_triple_real hr ht,
        max_eq_right (by linarith), min_eq_left (by linarith)]
    · have hS₃eq : S₃ = {sₜ, s₀, sᵣ} := by ext x; simp [S₃]; tauto
      rw [show α = dispersionCost 2 S₃ from rfl, hS₃eq, dispersionCost_two_triple_real ht hr,
        max_eq_left (by linarith), min_eq_right (by linarith)]
  refine ⟨by omega, hS₃sub.trans hopt.subset, le_rfl, ?_,
    ⟨Sstar, hopt.subset, hopt.card_eq, hS₃sub, by rw [← hsol.dispersionCost_triple], ?_⟩⟩
  · -- No interior point in `(min sᵣ sₜ, max sᵣ sₜ)` is feasible for `S₃`.
    intro q _ hqnot ⟨a, ha, haq⟩ ⟨b, hb, hqb⟩
    have hlo : min sᵣ sₜ < q := by
      have hmin_a : min sᵣ sₜ ≤ a := by
        simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · rcases hcons.1 with ⟨hr, _⟩ | ⟨ht, _⟩
          · exact (min_le_left _ _).trans hr.le
          · exact (min_le_right _ _).trans ht.le
        · exact min_le_left _ _
        · exact min_le_right _ _
      linarith
    have hhi : q < max sᵣ sₜ := by
      have hmax_b : b ≤ max sᵣ sₜ := by
        simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl
        · rcases hcons.1 with ⟨_, ht⟩ | ⟨_, hr⟩
          · exact ht.le.trans (le_max_right _ _)
          · exact hr.le.trans (le_max_left _ _)
        · exact le_max_left _ _
        · exact le_max_right _ _
      linarith
    have hq0 : q ≠ s₀ := fun h ↦ hqnot (by simp [S₃, h])
    have hcard4 : 3 ≤ (insert q S₃).card := by rw [Finset.card_insert_of_notMem hqnot]; omega
    by_contra hge
    push Not at hge
    have hall := (le_dispersionCost_two_real_iff hcard4).mp hge
    rcases hcons.1 with ⟨hr, ht⟩ | ⟨ht, hr⟩
    · rw [min_eq_left (by linarith)] at hlo
      rw [max_eq_right (by linarith)] at hhi
      rcases lt_or_gt_of_ne hq0 with hqlt | hqgt
      · have := hall sᵣ (by simp [S₃]) q (by simp) s₀ (by simp [S₃]) hlo hqlt
        rw [hαeq, max_eq_right (by linarith), min_eq_left (by linarith)] at this
        linarith
      · have := hall s₀ (by simp [S₃]) q (by simp) sₜ (by simp [S₃]) hqgt hhi
        rw [hαeq, max_eq_right (by linarith), min_eq_left (by linarith)] at this
        linarith
    · rw [min_eq_right (by linarith)] at hlo
      rw [max_eq_left (by linarith)] at hhi
      rcases lt_or_gt_of_ne hq0 with hqlt | hqgt
      · have := hall sₜ (by simp [S₃]) q (by simp) s₀ (by simp [S₃]) hlo hqlt
        rw [hαeq, max_eq_left (by linarith), min_eq_right (by linarith)] at this
        linarith
      · have := hall s₀ (by simp [S₃]) q (by simp) sᵣ (by simp [S₃]) hqgt hhi
        rw [hαeq, max_eq_left (by linarith), min_eq_right (by linarith)] at this
        linarith
  · -- Contiguity of `S₃` inside `Sstar` follows immediately from `lemmaline`.
    intro t ht htnot
    have ht0 : t ≠ s₀ := fun h ↦ htnot (by simp [S₃, h])
    have htr : t ≠ sᵣ := fun h ↦ htnot (by simp [S₃, h])
    have htt : t ≠ sₜ := fun h ↦ htnot (by simp [S₃, h])
    have hnotbet := hcons.2 t ht ht0
    rcases hcons.1 with ⟨hr, ht_gt⟩ | ⟨ht_lt, hr_gt⟩
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hnotbet
      by_cases htl : t < sᵣ
      · left
        intro u hu
        simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> linarith
      · right
        have htg : sₜ < t := by
          have hle : sᵣ < t := lt_of_le_of_ne (not_lt.mp htl) htr.symm
          have hge : sₜ ≤ t := not_lt.mp (fun h ↦ hnotbet ⟨hle, h⟩)
          exact lt_of_le_of_ne hge htt.symm
        intro u hu
        simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> linarith
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hnotbet
      by_cases htl : t < sₜ
      · left
        intro u hu
        simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> linarith
      · right
        have htg : sᵣ < t := by
          have hle : sₜ < t := lt_of_le_of_ne (not_lt.mp htl) htt.symm
          have hge : sᵣ ≤ t := not_lt.mp (fun h ↦ hnotbet ⟨hle, h⟩)
          exact lt_of_le_of_ne hge htr.symm
        intro u hu
        simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> linarith

/-- Exchange step preserving `LineInv` under every minimum-`pointCost` feasible insertion. -/
theorem lineInv_step {P : List ℝ} {k : ℕ} {α : ℝ} {S : Finset ℝ}
    (hInv : LineInv P k α S) (hcardk : S.card < k) :
    (∃ q ∈ P, q ∉ S ∧ by classical exact α ≤ dispersionCost 2 (insert q S)) ∧
    (∀ p ∈ P, p ∉ S →
      (by classical exact α ≤ dispersionCost 2 (insert p S)) →
      (∀ q ∈ P, q ∉ S → (by classical exact α ≤ dispersionCost 2 (insert q S)) →
        pointCost 2 p S ≤ pointCost 2 q S) →
      by classical exact LineInv P k α (insert p S)) := by
  classical
  rcases hInv with ⟨hcard3, hSP, hcostS, hnoInt, T, hTP, hTcard, hST, hcostT, hcontig⟩
  have hS3 : 3 ≤ T.card := hcard3.trans (Finset.card_le_card hST)
  have hsdiff_ne : (T \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
    intro hrev
    have := Finset.card_le_card hrev
    omega
  constructor
  · obtain ⟨q, hq⟩ := hsdiff_ne
    rw [Finset.mem_sdiff] at hq
    refine ⟨q, mem_listToFinset.mp (hTP hq.1), hq.2, ?_⟩
    have hinsT : insert q S ⊆ T := Finset.insert_subset hq.1 hST
    have hcard' : 3 ≤ (insert q S).card := by rw [Finset.card_insert_of_notMem hq.2]; omega
    exact hcostT.trans (dispersionCost_anti hinsT hcard')
  · intro p hpP hpnotS hpfeas hpmin
    have hcard_ins : 3 ≤ (insert p S).card := by rw [Finset.card_insert_of_notMem hpnotS]; omega
    have hSP' : insert p S ⊆ listToFinset P := Finset.insert_subset (mem_listToFinset.mpr hpP) hSP
    obtain ⟨x₁, x₂, hx₁, hx₂, hx12, hminS⟩ := exists_two_min (by omega : 2 ≤ S.card)
    obtain ⟨y₁, y₂, hy₁, hy₂, hy12, hmaxS⟩ := exists_two_max (by omega : 2 ≤ S.card)
    -- By `hnoInt`, `p` lies either strictly to the left of `S` or strictly to the right of `S`.
    have hp_side : (∀ u ∈ S, p < u) ∨ (∀ u ∈ S, u < p) := by
      by_cases hlt : p < x₁
      · left
        intro u hu
        rcases hminS u hu with rfl | h2 <;> linarith
      · right
        have hgt : y₂ < p := by
          by_contra hle
          have h1 : ∃ a ∈ S, a < p :=
            ⟨x₁, hx₁, lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hpnotS (h ▸ hx₁))⟩
          have h2 : ∃ b ∈ S, p < b :=
            ⟨y₂, hy₂, lt_of_le_of_ne (not_lt.mp hle) (fun h ↦ hpnotS (h.symm ▸ hy₂))⟩
          linarith [hnoInt p hpP hpnotS h1 h2]
        intro u hu
        rcases hmaxS u hu with h1 | rfl <;> linarith
    -- Helper: preserve `hnoInt` for `insert p S`.
    have hnoInt' : ∀ q ∈ P, q ∉ insert p S →
        (∃ a ∈ insert p S, a < q) → (∃ b ∈ insert p S, q < b) →
        dispersionCost 2 (insert q (insert p S)) < α := by
      intro q hqP hqnot ⟨a, ha, haq⟩ ⟨b, hb, hqb⟩
      have hqp : q ≠ p := fun h ↦ hqnot (Finset.mem_insert_self p S |> fun hm ↦ h ▸ hm)
      have hqnotS : q ∉ S := fun h ↦ hqnot (Finset.mem_insert_of_mem h)
      by_contra hge
      push Not at hge
      have hqfeasS : α ≤ dispersionCost 2 (insert q S) :=
        hge.trans (dispersionCost_anti
          (Finset.insert_subset_insert q (Finset.subset_insert p S))
          (by rw [Finset.card_insert_of_notMem hqnotS]; omega))
      -- `q` cannot lie strictly inside `S`, so `q` lies strictly between `S` and `p`.
      rcases hp_side with hpleft | hpright
      · -- `p < x₁`: since `a < q < b` with `a, b ∈ insert p S`, we must have `p < q < x₁` or `q`
        -- strictly inside `S`.
        have hqlt : q < x₁ := by
          by_contra hge1
          have haS : ∃ a' ∈ S, a' < q :=
            ⟨x₁, hx₁, lt_of_le_of_ne (not_lt.mp hge1) (fun h ↦ hqnotS (h ▸ hx₁))⟩
          have hbS : ∃ b' ∈ S, q < b' := by
            rw [Finset.mem_insert] at hb
            rcases hb with rfl | hbS
            · linarith [hpleft x₁ hx₁]
            · exact ⟨b, hbS, hqb⟩
          linarith [hnoInt q hqP hqnotS haS hbS]
        have hpq : p < q := by
          rw [Finset.mem_insert] at ha
          rcases ha with rfl | haS
          · exact haq
          · have ha1 : x₁ ≤ a := by rcases hminS a haS with rfl | h2 <;> [exact le_rfl; linarith]
            linarith
        have hcp := pointCost_two_of_lt_leftMin hcard3 hx₁ hx₂ hx12 hminS (hpleft x₁ hx₁)
        have hcq := pointCost_two_of_lt_leftMin hcard3 hx₁ hx₂ hx12 hminS hqlt
        have hle := hpmin q hqP hqnotS hqfeasS
        linarith
      · -- `y₂ < p`: symmetrically `y₂ < q < p`.
        have hqgt : y₂ < q := by
          by_contra hle2
          have hbS : ∃ b' ∈ S, q < b' :=
            ⟨y₂, hy₂, lt_of_le_of_ne (not_lt.mp hle2) (fun h ↦ hqnotS (h.symm ▸ hy₂))⟩
          have haS : ∃ a' ∈ S, a' < q := by
            rw [Finset.mem_insert] at ha
            rcases ha with rfl | haS
            · linarith [hpright y₂ hy₂]
            · exact ⟨a, haS, haq⟩
          linarith [hnoInt q hqP hqnotS haS hbS]
        have hqp_lt : q < p := by
          rw [Finset.mem_insert] at hb
          rcases hb with rfl | hbS
          · exact hqb
          · have hb2 : b ≤ y₂ := by rcases hmaxS b hbS with h1 | rfl <;> [linarith; exact le_rfl]
            linarith
        have hcp := pointCost_two_of_gt_rightMax hcard3 hy₁ hy₂ hy12 hmaxS (hpright y₂ hy₂)
        have hcq := pointCost_two_of_gt_rightMax hcard3 hy₁ hy₂ hy12 hmaxS hqgt
        have hle := hpmin q hqP hqnotS hqfeasS
        linarith
    -- Construct the exchanged size-`k` set `T'` containing `insert p S` as a contiguous block.
    set L := T.filter (fun t ↦ t < x₁)
    set R := T.filter (fun t ↦ y₂ < t)
    have hTS_part : ∀ t ∈ T, t ∉ S → t ∈ L ∨ t ∈ R := by
      intro t ht htnot
      rcases hcontig t ht htnot with hlt | hgt
      · exact Or.inl (Finset.mem_filter.mpr ⟨ht, hlt x₁ hx₁⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨ht, hgt y₂ hy₂⟩)
    rcases hp_side with hpleft | hpright
    · -- Case 1: `p < x₁`.
      by_cases hL : L.Nonempty
      · -- Subcase 1a: replace `ℓ₁ = max L` by `p`.
        let ℓ₁ := L.max' hL
        have hℓ₁L : ℓ₁ ∈ L := Finset.max'_mem L hL
        have hℓ₁T : ℓ₁ ∈ T := (Finset.mem_filter.mp hℓ₁L).1
        have hℓ₁lt : ℓ₁ < x₁ := (Finset.mem_filter.mp hℓ₁L).2
        have hℓ₁notS : ℓ₁ ∉ S := fun h ↦ by
          rcases hminS ℓ₁ h with h1 | h2 <;> linarith
        have hℓ₁feas : α ≤ dispersionCost 2 (insert ℓ₁ S) :=
          hcostT.trans (dispersionCost_anti (Finset.insert_subset hℓ₁T hST)
            (by rw [Finset.card_insert_of_notMem hℓ₁notS]; omega))
        have hℓ₁_le_p : ℓ₁ ≤ p := by
          have hcp := pointCost_two_of_lt_leftMin hcard3 hx₁ hx₂ hx12 hminS (hpleft x₁ hx₁)
          have hcℓ := pointCost_two_of_lt_leftMin hcard3 hx₁ hx₂ hx12 hminS hℓ₁lt
          have hle := hpmin ℓ₁ (mem_listToFinset.mp (hTP hℓ₁T)) hℓ₁notS hℓ₁feas
          linarith
        let T' := insert p (T.erase ℓ₁)
        have hpnotTer : p ∉ T.erase ℓ₁ := by
          intro hpTer
          have hpne : p ≠ ℓ₁ := (Finset.mem_erase.mp hpTer).1
          have hpT : p ∈ T := Finset.mem_of_mem_erase hpTer
          have hpL : p ∈ L := Finset.mem_filter.mpr ⟨hpT, hpleft x₁ hx₁⟩
          have hp_le : p ≤ ℓ₁ := Finset.le_max' L p hpL
          exact hpne (le_antisymm hp_le hℓ₁_le_p)
        have hT'card : T'.card = k := by
          dsimp [T']
          rw [Finset.card_insert_of_notMem hpnotTer, Finset.card_erase_of_mem hℓ₁T, hTcard]
          omega
        have hST' : insert p S ⊆ T' := by
          refine Finset.insert_subset (Finset.mem_insert_self p _) fun u hu ↦
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ hℓ₁notS (h ▸ hu), hST hu⟩)
        have hT'P : T' ⊆ listToFinset P :=
          Finset.insert_subset (mem_listToFinset.mpr hpP) ((Finset.erase_subset ℓ₁ T).trans hTP)
        have hT'cost : α ≤ dispersionCost 2 T' := by
          rw [le_dispersionCost_two_real_iff (by rw [hT'card]; omega)]
          intro a ha b hb c hc hab hbc
          have hmem_erase : ∀ u ∈ T.erase ℓ₁, u < ℓ₁ ∨ x₁ ≤ u := by
            intro u hu
            have hune : u ≠ ℓ₁ := (Finset.mem_erase.mp hu).1
            have huT : u ∈ T := Finset.mem_of_mem_erase hu
            by_cases hult : u < x₁
            · left
              exact lt_of_le_of_ne (Finset.le_max' L u (Finset.mem_filter.mpr ⟨huT, hult⟩)) hune
            · exact Or.inr (not_lt.mp hult)
          rw [Finset.mem_insert] at ha hb hc
          rcases ha with hap | haTer
          · -- `p < b < c` with `b, c ∈ T.erase ℓ₁`: since `ℓ₁ ≤ p < b`, `x₁ ≤ b < c`.
            rw [hap] at hab ⊢
            have hbge : x₁ ≤ b := (hmem_erase b (hb.resolve_left (ne_of_gt hab))).resolve_left
              (by linarith)
            have hp_x2 : α ≤ x₂ - p :=
              (le_dispersionCost_two_insert_left_iff hcard3 hcostS hx₁ hx₂ hx12 hminS
                (hpleft x₁ hx₁)).mp hpfeas
            have hbx₂ : x₂ ≤ c := by
              by_cases hcS : c ∈ S
              · rcases hminS c hcS with rfl | h2 <;> [linarith; exact h2]
              · have hcT : c ∈ T := Finset.mem_of_mem_erase
                  (hc.resolve_left (ne_of_gt (hab.trans hbc)))
                rcases hcontig c hcT hcS with hcl | hcr
                · linarith [hcl x₁ hx₁]
                · linarith [hcr x₂ hx₂]
            linarith
          · rcases hb with hbp | hbTer
            · -- `a < p < c` with `a, c ∈ T.erase ℓ₁`: `a < ℓ₁` and `x₁ ≤ c`, so `a < ℓ₁ < c ∈ T`!
              rw [hbp] at hab hbc
              have halt : a < ℓ₁ := (hmem_erase a haTer).resolve_right (by linarith [hpleft x₁ hx₁])
              have hcT : c ∈ T := Finset.mem_of_mem_erase (hc.resolve_left (ne_of_gt hbc))
              exact (le_dispersionCost_two_real_iff hS3).mp hcostT a (Finset.mem_of_mem_erase haTer)
                ℓ₁ hℓ₁T c hcT halt (by linarith)
            · rcases hc with hcp | hcTer
              · -- `a < b < p` with `a, b ∈ T.erase ℓ₁`: `a < b < ℓ₁` in `T`, hence `α ≤ p - a`.
                rw [hcp] at hbc ⊢
                have hblt : b < ℓ₁ :=
                  (hmem_erase b hbTer).resolve_right (by linarith [hpleft x₁ hx₁])
                have hle := (le_dispersionCost_two_real_iff hS3).mp hcostT
                  a (Finset.mem_of_mem_erase haTer) b (Finset.mem_of_mem_erase hbTer) ℓ₁ hℓ₁T
                  hab hblt
                linarith
              · exact (le_dispersionCost_two_real_iff hS3).mp hcostT
                  a (Finset.mem_of_mem_erase haTer) b (Finset.mem_of_mem_erase hbTer)
                  c (Finset.mem_of_mem_erase hcTer) hab hbc
        have hT'contig : ∀ t ∈ T', t ∉ insert p S →
            (∀ u ∈ insert p S, t < u) ∨ (∀ u ∈ insert p S, u < t) := by
          intro t ht htnot
          have htp : t ≠ p := fun h ↦ htnot (by simp [h])
          have htnotS : t ∉ S := fun h ↦ htnot (Finset.mem_insert_of_mem h)
          have htTer : t ∈ T.erase ℓ₁ := (Finset.mem_insert.mp ht).resolve_left htp
          have htne : t ≠ ℓ₁ := (Finset.mem_erase.mp htTer).1
          have htT : t ∈ T := Finset.mem_of_mem_erase htTer
          rcases hcontig t htT htnotS with htl | htr
          · left
            have htL : t ∈ L := Finset.mem_filter.mpr ⟨htT, htl x₁ hx₁⟩
            have htlt : t < ℓ₁ := lt_of_le_of_ne (Finset.le_max' L t htL) htne
            intro u hu
            rw [Finset.mem_insert] at hu
            rcases hu with rfl | huS
            · linarith
            · exact htl u huS
          · right
            intro u hu
            rw [Finset.mem_insert] at hu
            rcases hu with rfl | huS
            · linarith [hpleft x₁ hx₁, htr x₁ hx₁]
            · exact htr u huS
        exact ⟨hcard_ins, hSP', hpfeas, hnoInt', ⟨T', hT'P, hT'card, hST', hT'cost, hT'contig⟩⟩
      · -- Subcase 1b: `L = ∅`, so `R` is nonempty; drop `r_max = max R` and insert `p`!
        have hR : R.Nonempty := by
          obtain ⟨q, hq⟩ := hsdiff_ne
          rw [Finset.mem_sdiff] at hq
          rcases hTS_part q hq.1 hq.2 with hqL | hqR
          · exact absurd ⟨q, hqL⟩ hL
          · exact ⟨q, hqR⟩
        let rₘ := R.max' hR
        have hrₘR : rₘ ∈ R := Finset.max'_mem R hR
        have hrₘT : rₘ ∈ T := (Finset.mem_filter.mp hrₘR).1
        have hrₘgt : y₂ < rₘ := (Finset.mem_filter.mp hrₘR).2
        have hrₘnotS : rₘ ∉ S := fun h ↦ by rcases hmaxS rₘ h with h1 | h2 <;> linarith
        have hpnotT : p ∉ T := by
          intro hpT
          have hpL : p ∈ L := Finset.mem_filter.mpr ⟨hpT, hpleft x₁ hx₁⟩
          exact hL ⟨p, hpL⟩
        let T' := insert p (T.erase rₘ)
        have hT'card : T'.card = k := by
          dsimp [T']
          rw [Finset.card_insert_of_notMem (fun h ↦ hpnotT (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hrₘT, hTcard]
          omega
        have hST' : insert p S ⊆ T' :=
          Finset.insert_subset (Finset.mem_insert_self p _) fun u hu ↦
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ hrₘnotS (h ▸ hu), hST hu⟩)
        have hT'P : T' ⊆ listToFinset P :=
          Finset.insert_subset (mem_listToFinset.mpr hpP) ((Finset.erase_subset rₘ T).trans hTP)
        have hT'cost : α ≤ dispersionCost 2 T' := by
          rw [le_dispersionCost_two_real_iff (by rw [hT'card]; omega)]
          intro a ha b hb c hc hab hbc
          have hTge : ∀ u ∈ T, x₁ ≤ u := fun u hu ↦ by
            by_contra hlt
            exact hL ⟨u, Finset.mem_filter.mpr ⟨hu, not_le.mp hlt⟩⟩
          rw [Finset.mem_insert] at ha hb hc
          rcases ha with hap | haTer
          · rw [hap] at hab ⊢
            have hbT : b ∈ T := Finset.mem_of_mem_erase (hb.resolve_left (ne_of_gt hab))
            have hcT : c ∈ T := Finset.mem_of_mem_erase
              (hc.resolve_left (ne_of_gt (hab.trans hbc)))
            have hp_x2 : α ≤ x₂ - p :=
              (le_dispersionCost_two_insert_left_iff hcard3 hcostS hx₁ hx₂ hx12 hminS
                (hpleft x₁ hx₁)).mp hpfeas
            have hcx₂ : x₂ ≤ c := by
              by_cases hcS : c ∈ S
              · rcases hminS c hcS with rfl | h2 <;> [linarith [hTge b hbT]; exact h2]
              · rcases hcontig c hcT hcS with hcl | hcr
                · linarith [hcl x₁ hx₁, hTge c hcT]
                · linarith [hcr x₂ hx₂]
            linarith
          · have haT := Finset.mem_of_mem_erase haTer
            have hbT : b ∈ T := Finset.mem_of_mem_erase
              (hb.resolve_left (by linarith [hTge a haT, hpleft x₁ hx₁]))
            have hcT : c ∈ T := Finset.mem_of_mem_erase
              (hc.resolve_left (by linarith [hTge a haT, hpleft x₁ hx₁]))
            exact (le_dispersionCost_two_real_iff hS3).mp hcostT a haT b hbT c hcT hab hbc
        have hT'contig : ∀ t ∈ T', t ∉ insert p S →
            (∀ u ∈ insert p S, t < u) ∨ (∀ u ∈ insert p S, u < t) := by
          intro t ht htnot
          have htp : t ≠ p := fun h ↦ htnot (by simp [h])
          have htnotS : t ∉ S := fun h ↦ htnot (Finset.mem_insert_of_mem h)
          have htT : t ∈ T := Finset.mem_of_mem_erase ((Finset.mem_insert.mp ht).resolve_left htp)
          rcases hcontig t htT htnotS with htl | htr
          · exfalso; exact hL ⟨t, Finset.mem_filter.mpr ⟨htT, htl x₁ hx₁⟩⟩
          · right
            intro u hu
            rw [Finset.mem_insert] at hu
            rcases hu with rfl | huS
            · linarith [hpleft x₁ hx₁, htr x₁ hx₁]
            · exact htr u huS
        exact ⟨hcard_ins, hSP', hpfeas, hnoInt', ⟨T', hT'P, hT'card, hST', hT'cost, hT'contig⟩⟩
    · -- Case 2: `y₂ < p` (exact mirror image of Case 1).
      by_cases hR : R.Nonempty
      · -- Subcase 2a: replace `r₁ = min R` by `p`.
        let r₁ := R.min' hR
        have hr₁R : r₁ ∈ R := Finset.min'_mem R hR
        have hr₁T : r₁ ∈ T := (Finset.mem_filter.mp hr₁R).1
        have hr₁gt : y₂ < r₁ := (Finset.mem_filter.mp hr₁R).2
        have hr₁notS : r₁ ∉ S := fun h ↦ by rcases hmaxS r₁ h with h1 | h2 <;> linarith
        have hr₁feas : α ≤ dispersionCost 2 (insert r₁ S) :=
          hcostT.trans (dispersionCost_anti (Finset.insert_subset hr₁T hST)
            (by rw [Finset.card_insert_of_notMem hr₁notS]; omega))
        have hp_le_r₁ : p ≤ r₁ := by
          have hcp := pointCost_two_of_gt_rightMax hcard3 hy₁ hy₂ hy12 hmaxS (hpright y₂ hy₂)
          have hcr := pointCost_two_of_gt_rightMax hcard3 hy₁ hy₂ hy12 hmaxS hr₁gt
          have hle := hpmin r₁ (mem_listToFinset.mp (hTP hr₁T)) hr₁notS hr₁feas
          linarith
        let T' := insert p (T.erase r₁)
        have hpnotTer : p ∉ T.erase r₁ := by
          intro hpTer
          have hpne : p ≠ r₁ := (Finset.mem_erase.mp hpTer).1
          have hpT : p ∈ T := Finset.mem_of_mem_erase hpTer
          have hpR : p ∈ R := Finset.mem_filter.mpr ⟨hpT, hpright y₂ hy₂⟩
          have hr₁_le : r₁ ≤ p := Finset.min'_le R p hpR
          exact hpne (le_antisymm hp_le_r₁ hr₁_le)
        have hT'card : T'.card = k := by
          dsimp [T']
          rw [Finset.card_insert_of_notMem hpnotTer, Finset.card_erase_of_mem hr₁T, hTcard]
          omega
        have hST' : insert p S ⊆ T' :=
          Finset.insert_subset (Finset.mem_insert_self p _) fun u hu ↦
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ hr₁notS (h ▸ hu), hST hu⟩)
        have hT'P : T' ⊆ listToFinset P :=
          Finset.insert_subset (mem_listToFinset.mpr hpP) ((Finset.erase_subset r₁ T).trans hTP)
        have hT'cost : α ≤ dispersionCost 2 T' := by
          rw [le_dispersionCost_two_real_iff (by rw [hT'card]; omega)]
          intro a ha b hb c hc hab hbc
          have hmem_erase : ∀ u ∈ T.erase r₁, u ≤ y₂ ∨ r₁ < u := by
            intro u hu
            have hune : u ≠ r₁ := (Finset.mem_erase.mp hu).1
            have huT : u ∈ T := Finset.mem_of_mem_erase hu
            by_cases hugt : y₂ < u
            · right
              have hminR := Finset.min'_le R u (Finset.mem_filter.mpr ⟨huT, hugt⟩)
              exact lt_of_le_of_ne hminR hune.symm
            · exact Or.inl (not_lt.mp hugt)
          rw [Finset.mem_insert] at ha hb hc
          rcases hc with hcp | hcTer
          · -- `a < b < p` with `a, b ∈ T.erase r₁`: since `b < p ≤ r₁`, `a < b ≤ y₂`.
            rw [hcp] at hbc ⊢
            have hble : b ≤ y₂ := (hmem_erase b (hb.resolve_left (ne_of_lt hbc))).resolve_right
              (by linarith)
            have hp_y1 : α ≤ p - y₁ :=
              (le_dispersionCost_two_insert_right_iff hcard3 hcostS hy₁ hy₂ hy12 hmaxS
                (hpright y₂ hy₂)).mp hpfeas
            have hay₁ : a ≤ y₁ := by
              by_cases haS : a ∈ S
              · rcases hmaxS a haS with h1 | rfl <;> [exact h1; linarith]
              · have haT : a ∈ T := Finset.mem_of_mem_erase
                  (ha.resolve_left (ne_of_lt (hab.trans hbc)))
                rcases hcontig a haT haS with hal | har
                · linarith [hal y₁ hy₁]
                · linarith [har y₂ hy₂]
            linarith
          · rcases hb with hbp | hbTer
            · -- `a < p < c` with `a, c ∈ T.erase r₁`: `a ≤ y₂` and `r₁ < c`, so `a < r₁ < c ∈ T`!
              rw [hbp] at hab hbc
              have hcgt : r₁ < c := (hmem_erase c hcTer).resolve_left (by linarith [hpright y₂ hy₂])
              have haT : a ∈ T := Finset.mem_of_mem_erase (ha.resolve_left (ne_of_lt hab))
              exact (le_dispersionCost_two_real_iff hS3).mp hcostT a haT r₁ hr₁T
                c (Finset.mem_of_mem_erase hcTer) (by linarith) hcgt
            · rcases ha with hap | haTer
              · -- `p < b < c` with `b, c ∈ T.erase r₁`: `r₁ < b < c` in `T`, hence `α ≤ c - p`.
                rw [hap] at hab ⊢
                have hbgt : r₁ < b :=
                  (hmem_erase b hbTer).resolve_left (by linarith [hpright y₂ hy₂])
                have hle := (le_dispersionCost_two_real_iff hS3).mp hcostT
                  r₁ hr₁T b (Finset.mem_of_mem_erase hbTer) c (Finset.mem_of_mem_erase hcTer)
                  hbgt hbc
                linarith
              · exact (le_dispersionCost_two_real_iff hS3).mp hcostT
                  a (Finset.mem_of_mem_erase haTer) b (Finset.mem_of_mem_erase hbTer)
                  c (Finset.mem_of_mem_erase hcTer) hab hbc
        have hT'contig : ∀ t ∈ T', t ∉ insert p S →
            (∀ u ∈ insert p S, t < u) ∨ (∀ u ∈ insert p S, u < t) := by
          intro t ht htnot
          have htp : t ≠ p := fun h ↦ htnot (by simp [h])
          have htnotS : t ∉ S := fun h ↦ htnot (Finset.mem_insert_of_mem h)
          have htTer : t ∈ T.erase r₁ := (Finset.mem_insert.mp ht).resolve_left htp
          have htne : t ≠ r₁ := (Finset.mem_erase.mp htTer).1
          have htT : t ∈ T := Finset.mem_of_mem_erase htTer
          rcases hcontig t htT htnotS with htl | htr
          · left
            intro u hu
            rw [Finset.mem_insert] at hu
            rcases hu with rfl | huS
            · linarith [hpright y₂ hy₂, htl y₂ hy₂]
            · exact htl u huS
          · right
            have htR : t ∈ R := Finset.mem_filter.mpr ⟨htT, htr y₂ hy₂⟩
            have htgt : r₁ < t := lt_of_le_of_ne (Finset.min'_le R t htR) htne.symm
            intro u hu
            rw [Finset.mem_insert] at hu
            rcases hu with rfl | huS
            · linarith
            · exact htr u huS
        exact ⟨hcard_ins, hSP', hpfeas, hnoInt', ⟨T', hT'P, hT'card, hST', hT'cost, hT'contig⟩⟩
      · -- Subcase 2b: `R = ∅`, so `L` is nonempty; drop `ℓ_min = min L` and insert `p`!
        have hL : L.Nonempty := by
          obtain ⟨q, hq⟩ := hsdiff_ne
          rw [Finset.mem_sdiff] at hq
          rcases hTS_part q hq.1 hq.2 with hqL | hqR
          · exact ⟨q, hqL⟩
          · exact absurd ⟨q, hqR⟩ hR
        let ℓₘ := L.min' hL
        have hℓₘL : ℓₘ ∈ L := Finset.min'_mem L hL
        have hℓₘT : ℓₘ ∈ T := (Finset.mem_filter.mp hℓₘL).1
        have hℓₘlt : ℓₘ < x₁ := (Finset.mem_filter.mp hℓₘL).2
        have hℓₘnotS : ℓₘ ∉ S := fun h ↦ by rcases hminS ℓₘ h with h1 | h2 <;> linarith
        have hpnotT : p ∉ T := by
          intro hpT
          exact hR ⟨p, Finset.mem_filter.mpr ⟨hpT, hpright y₂ hy₂⟩⟩
        let T' := insert p (T.erase ℓₘ)
        have hT'card : T'.card = k := by
          dsimp [T']
          rw [Finset.card_insert_of_notMem (fun h ↦ hpnotT (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hℓₘT, hTcard]
          omega
        have hST' : insert p S ⊆ T' :=
          Finset.insert_subset (Finset.mem_insert_self p _) fun u hu ↦
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ hℓₘnotS (h ▸ hu), hST hu⟩)
        have hT'P : T' ⊆ listToFinset P :=
          Finset.insert_subset (mem_listToFinset.mpr hpP) ((Finset.erase_subset ℓₘ T).trans hTP)
        have hT'cost : α ≤ dispersionCost 2 T' := by
          rw [le_dispersionCost_two_real_iff (by rw [hT'card]; omega)]
          intro a ha b hb c hc hab hbc
          have hTle : ∀ u ∈ T, u ≤ y₂ := fun u hu ↦ by
            by_contra hgt
            exact hR ⟨u, Finset.mem_filter.mpr ⟨hu, not_le.mp hgt⟩⟩
          rw [Finset.mem_insert] at ha hb hc
          rcases hc with hcp | hcTer
          · rw [hcp] at hbc ⊢
            have haT : a ∈ T := Finset.mem_of_mem_erase
              (ha.resolve_left (ne_of_lt (hab.trans hbc)))
            have hbT : b ∈ T := Finset.mem_of_mem_erase (hb.resolve_left (ne_of_lt hbc))
            have hp_y1 : α ≤ p - y₁ :=
              (le_dispersionCost_two_insert_right_iff hcard3 hcostS hy₁ hy₂ hy12 hmaxS
                (hpright y₂ hy₂)).mp hpfeas
            have hay₁ : a ≤ y₁ := by
              by_cases haS : a ∈ S
              · rcases hmaxS a haS with h1 | rfl <;> [exact h1; linarith [hTle b hbT]]
              · rcases hcontig a haT haS with hal | har
                · linarith [hal y₁ hy₁]
                · linarith [har y₂ hy₂, hTle a haT]
            linarith
          · have hcT := Finset.mem_of_mem_erase hcTer
            have haT : a ∈ T := Finset.mem_of_mem_erase
              (ha.resolve_left (by linarith [hTle c hcT, hpright y₂ hy₂]))
            have hbT : b ∈ T := Finset.mem_of_mem_erase
              (hb.resolve_left (by linarith [hTle c hcT, hpright y₂ hy₂]))
            exact (le_dispersionCost_two_real_iff hS3).mp hcostT a haT b hbT c hcT hab hbc
        have hT'contig : ∀ t ∈ T', t ∉ insert p S →
            (∀ u ∈ insert p S, t < u) ∨ (∀ u ∈ insert p S, u < t) := by
          intro t ht htnot
          have htp : t ≠ p := fun h ↦ htnot (by simp [h])
          have htnotS : t ∉ S := fun h ↦ htnot (Finset.mem_insert_of_mem h)
          have htT : t ∈ T := Finset.mem_of_mem_erase ((Finset.mem_insert.mp ht).resolve_left htp)
          rcases hcontig t htT htnotS with htl | htr
          · left
            intro u hu
            rw [Finset.mem_insert] at hu
            rcases hu with rfl | huS
            · linarith [hpright y₂ hy₂, htl y₂ hy₂]
            · exact htl u huS
          · exfalso; exact hR ⟨t, Finset.mem_filter.mpr ⟨htT, htr y₂ hy₂⟩⟩
        exact ⟨hcard_ins, hSP', hpfeas, hnoInt', ⟨T', hT'P, hT'card, hST', hT'cost, hT'contig⟩⟩

/-- **Lemma 4.8** (`\label{implemma_line}`, `main.tex:344`): starting from `S₃ = {s₀*, sᵣ*, sₜ*}`
and `α = cost₂(S₃) = cost₂(S*)`, every prefix of `j ≤ k - 3` iterations of Algorithm 2's inner loop
(`γ = 2, λ = 1`) succeeds to produce `S_{3+j} ⊆ P` of size `3 + j` with `cost₂(S_{3+j}) = α`. -/
theorem lemma_line_innerLoop_maintains_cost {P : List ℝ} {k : ℕ}
    {Sstar : Finset ℝ} {s₀ sᵣ sₜ : ℝ}
    (hopt : IsOptimalDispersion 2 (listToFinset P) k Sstar)
    (hsol : IsTwoSolutionPoint Sstar s₀ sᵣ sₜ) {j : ℕ} (hj : j ≤ k - 3) :
    by
      classical
      let S₃ : Finset ℝ := {s₀, sᵣ, sₜ}
      let α := dispersionCost 2 S₃
      exact ∃ Sj, (dispersionInnerLoopM P 2 α j S₃).ret = some Sj ∧
        Sj ⊆ listToFinset P ∧ Sj.card = 3 + j ∧ dispersionCost 2 Sj = α := by
  classical
  set S₃ : Finset ℝ := {s₀, sᵣ, sₜ}
  set α := dispersionCost 2 S₃
  have hS₃card : S₃.card = 3 := by
    simp [S₃, hsol.sᵣ_ne_s₀.symm, hsol.sₜ_ne_s₀.symm, hsol.sᵣ_ne_sₜ]
  have hInv₀ : LineInv P k α S₃ := lineInv_init hopt hsol
  obtain ⟨Sj, hSj, _⟩ := dispersionInnerLoopM_isSome_of_invariant
    (P := P) (γ := 2) (ρ := α) (Inv := LineInv P k α) j hInv₀.subP hInv₀
    (fun S hIS _ _ hhi ↦ lineInv_step hIS (by rw [hS₃card] at hhi; omega))
  have hspec := (dispersionInnerLoopM_spec P 2 α j S₃).1 Sj hSj
  refine ⟨Sj, hSj, hspec.2.1 hInv₀.subP, by rw [hspec.2.2.1, hS₃card], ?_⟩
  exact le_antisymm (dispersionCost_anti hspec.1 (by rw [hS₃card])) (hspec.2.2.2 le_rfl)

/-- **Theorem 4.10 (common framework)** (`main.tex:385`): Algorithm 2 (`dispersionAlgorithm` with
`γ = 2` and `λ = 1 = dispersionFactor 2 true`) returns an optimal solution for the `2`-dispersion
problem on a line in polynomial time. -/
theorem theorem_dispersionAlgorithm_two_line_optimal {P : List ℝ} (hnd : P.Nodup) {k : ℕ}
    (hk3 : 3 ≤ k) {Sstar : Finset ℝ} (hopt : IsOptimalDispersion 2 (listToFinset P) k Sstar) :
    let res := dispersionAlgorithm P k 2 (dispersionFactor 2 true)
    IsOptimalDispersion 2 (listToFinset P) k res.ret.1 ∧
      res.ret.2 = dispersionCost 2 res.ret.1 ∧
      res.time ≤ P.length.choose 3 * (11 + k * (P.length * (k ^ 2 + k + 4))) := by
  classical
  have hlam : dispersionFactor 2 true = 1 := dispersionFactor_line 2
  obtain ⟨s₀, sᵣ, sₜ, hsol⟩ :=
    exists_isTwoSolutionPoint (S := Sstar) (by rw [hopt.card_eq]; exact hk3)
  let S₃ : Finset ℝ := {s₀, sᵣ, sₜ}
  have hS₃P : S₃ ⊆ listToFinset P := by
    intro x hx
    simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hopt.subset hsol.mem_s₀
    · exact hopt.subset hsol.mem_sᵣ
    · exact hopt.subset hsol.mem_sₜ
  have hS₃card : S₃.card = 3 := by
    simp [S₃, hsol.sᵣ_ne_s₀.symm, hsol.sₜ_ne_s₀.symm, hsol.sᵣ_ne_sₜ]
  have hS₃cost : dispersionCost 2 S₃ = dispersionCost 2 Sstar := hsol.dispersionCost_triple
  have hS₃pos : 0 < dispersionCost 2 S₃ := dispersionCost_pos (by omega) (by rw [hS₃card])
  obtain ⟨Sk, hSk, _, _, _⟩ := lemma_line_innerLoop_maintains_cost hopt hsol (j := k - 3) le_rfl
  have hsucc : (dispersionInnerLoopM P 2 (dispersionCost 2 S₃ / 1) (k - 3) S₃).ret.isSome := by
    rw [div_one, hSk]; rfl
  have hspec := dispersionAlgorithm_spec hnd hk3 (le_rfl : (1 : ℝ) ≤ 1) hS₃P hS₃card hS₃pos hsucc
  have htime := dispersionAlgorithm_time_le (lam := 1) hnd hk3
  rw [hlam]
  have hle_opt : dispersionCost 2 (dispersionAlgorithm P k 2 1).ret.1 ≤ dispersionCost 2 Sstar :=
    hopt.le_of_card_eq _ hspec.1 hspec.2.1
  have hge_opt : dispersionCost 2 Sstar ≤ dispersionCost 2 (dispersionAlgorithm P k 2 1).ret.1 := by
    have h1 := hspec.2.2.1
    rw [div_one, hS₃cost] at h1
    exact h1.trans hspec.2.2.2
  have hcost_eq : dispersionCost 2 (dispersionAlgorithm P k 2 1).ret.1 = dispersionCost 2 Sstar :=
    le_antisymm hle_opt hge_opt
  refine ⟨⟨hspec.1, hspec.2.1, fun T hTP hTcard ↦ by
    rw [hcost_eq]; exact hopt.le_of_card_eq T hTP hTcard⟩, ?_, ?_⟩
  · have h1 := hspec.2.2.1
    rw [div_one, hS₃cost] at h1
    linarith [hspec.2.2.2, hcost_eq]
  · simpa using htime

end LineExchangeInvariant

end Papers.arxiv_2105_09217
