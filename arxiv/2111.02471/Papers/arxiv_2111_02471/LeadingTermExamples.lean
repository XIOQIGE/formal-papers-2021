module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren L. Rose, Jeff Suzuki, "Generalized
   integer splines on arbitrary graphs", arXiv:2111.02471, https://arxiv.org/abs/2111.02471,
   DOI: https://doi.org/10.1016/j.disc.2022.113139. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02471.ExampleK4
public import Papers.arxiv_2111_02471.LeadingTerms

/-!
# Worked Path-Based Leading Term Example on `K_4` and `K_3` Erratum Counterexample

Formalizes the non-collapse path-based leading-term calculation on `(k4Graph, k4Weight)` and the
`K_3` counterexample to the intermediate unique-path claim in the proof of Theorem 5.4 (Section 5
of Lauren L. Rose and Jeff Suzuki, *Generalized Integer Splines on Arbitrary Graphs*,
`arXiv:2111.02471`, `journal.tex`).

## Main declarations

* `Papers.arxiv_2111_02471.k4_leadingTerms_by_paths_example`: computes the leading terms
  `1, 12, 60, 120` on `(k4Graph, k4Weight)` directly from `lcmGcdPaths` and
  `lcmGcdFirstZeroPaths`.
* `Papers.arxiv_2111_02471.k3_erratum_lcmGcdPaths_ne_weight`: counterexample on
  `(cycleThree, cycleThreeWeight 3 3 2)` showing `lcmGcdPaths cycleThree A 2 0 = 6 ≠ 2 = A 2`,
  refuting the intermediate proof step `c_j = [\mathcal{P}_{ij}]` in the stage graph.

## Source correspondence

Anchored strictly to the compiled text of `journal.tex`:

* Section 5 (Example 5.5 and Figure `\label{fig:nocollapse}`, lines 765–819):
  `k4_leadingTerms_by_paths_example`.
* Section 5 (proof of `\label{theo:LCM of GCD}`, line 724): `k3_erratum_lcmGcdPaths_ne_weight`.

## Formalization Notes

* Proof of `\label{theo:LCM of GCD}` (`journal.tex`, line 724,
  `arXiv:2111.02471`): the proof claims that in the stage graph `G_i`, the single edge `e_j` of
  weight `c_j` is the only path from `v_i` to `v_j`, and deduces `c_j = [\mathcal{P}_{ij}]`.
  Both intermediate claims are false on `K_3` (`i = 3`, where `G_3 = K_3`) with edge weights
  `(3, 3, 2)` (`k3_erratum_lcmGcdPaths_ne_weight`): there are two simple paths from `v_3` to
  `v_1`, and `[\mathcal{P}_{3,1}] = [2, 3] = 6 ≠ 2 = c_1`.
* Note on Example 5.5 (line 784): the fifth bullet under `L(M_2)` writes `g_3 g_4 g_1` with edge
  weights `20, 8, 12`; the starting vertex `g_2` was omitted from the vertex string for the path
  `g_2 g_3 g_4 g_1`, which has edge weights `20, 8, 12` and GCD `4`.
-/

public section

namespace Papers.arxiv_2111_02471

open scoped Graph Sym2
open Graph

section ExampleK4Paths

private def k4EdgeVal : Fin 4 → Fin 4 → ℕ
  | 0, 1 | 1, 0 => 6
  | 0, 2 | 2, 0 => 6
  | 0, 3 | 3, 0 => 12
  | 1, 2 | 2, 1 => 20
  | 1, 3 | 3, 1 => 15
  | 2, 3 | 3, 2 => 8
  | _, _ => 0

private lemma k4Weight_eq_k4EdgeVal {u v : Fin 4} (h : u ≠ v) :
    k4Weight s(u, v) = k4EdgeVal u v := by
  fin_cases u <;> fin_cases v
  · exact absurd rfl h
  · exact k4Weight_01
  · exact k4Weight_02
  · exact k4Weight_03
  · rw [Sym2.eq_swap]; exact k4Weight_01
  · exact absurd rfl h
  · exact k4Weight_12
  · exact k4Weight_13
  · rw [Sym2.eq_swap]; exact k4Weight_02
  · rw [Sym2.eq_swap]; exact k4Weight_12
  · exact absurd rfl h
  · exact k4Weight_23
  · rw [Sym2.eq_swap]; exact k4Weight_03
  · rw [Sym2.eq_swap]; exact k4Weight_13
  · rw [Sym2.eq_swap]; exact k4Weight_23
  · exact absurd rfl h

private lemma k4Graph_walk_length_le_three {u w : Fin 4} {p : k4Graph.Walk u w} (hp : p.IsPath) :
    p.length ≤ 3 := by
  have hcard : p.support.length ≤ Fintype.card (Fin 4) := hp.support_nodup.length_le_card
  rw [Walk.length_support, Fintype.card_fin] at hcard
  omega

private lemma k4Graph_walk_walkWeightGcd_dvd {u w : Fin 4} (hne : u ≠ w) {p : k4Graph.Walk u w}
    (hp : p.IsPath) {M : ℕ}
    (h1 : u ≠ w → k4EdgeVal u w ∣ M)
    (h2 : ∀ a : Fin 4, u ≠ a → a ≠ w → Nat.gcd (k4EdgeVal u a) (k4EdgeVal a w) ∣ M)
    (h3 : ∀ a b : Fin 4, u ≠ a → a ≠ b → b ≠ w →
      Nat.gcd (k4EdgeVal u a) (Nat.gcd (k4EdgeVal a b) (k4EdgeVal b w)) ∣ M) :
    walkWeightGcd k4Weight p ∣ M := by
  have hlen := k4Graph_walk_length_le_three hp
  cases p with
  | nil => exact absurd rfl hne
  | cons e₁ h₁ p₁ =>
    rcases (k4Graph_isLink_iff _ _ _).mp h₁ with ⟨hne₁, rfl⟩
    rw [walkWeightGcd_cons, k4Weight_eq_k4EdgeVal hne₁]
    cases p₁ with
    | nil =>
      rw [walkWeightGcd_nil, Nat.gcd_zero_right]
      exact h1 hne
    | cons e₂ h₂ p₂ =>
      rcases (k4Graph_isLink_iff _ _ _).mp h₂ with ⟨hne₂, rfl⟩
      rw [walkWeightGcd_cons, k4Weight_eq_k4EdgeVal hne₂]
      cases p₂ with
      | nil =>
        rw [walkWeightGcd_nil, Nat.gcd_zero_right]
        exact h2 _ hne₁ hne₂
      | cons e₃ h₃ p₃ =>
        rcases (k4Graph_isLink_iff _ _ _).mp h₃ with ⟨hne₃, rfl⟩
        rw [walkWeightGcd_cons, k4Weight_eq_k4EdgeVal hne₃]
        cases p₃ with
        | nil =>
          rw [walkWeightGcd_nil, Nat.gcd_zero_right]
          exact h3 _ _ hne₁ hne₂ hne₃
        | cons _ _ _ =>
          simp only [Walk.length_cons] at hlen
          omega

private lemma k4_lcmGcdPaths_1_0 :
    lcmGcdPaths k4Graph k4Weight 1 0 = 12 := by
  have hS : k4Graph.Simple := k4Graph_simple
  have hV : Finite V(k4Graph) := Set.finite_univ.to_subtype
  have hE : Finite E(k4Graph) := finite_edgeSet_of_simple_of_finite k4Graph
  let l10 : k4Graph.IsLink s(1, 0) 1 0 := ⟨by decide, rfl⟩
  let l13 : k4Graph.IsLink s(1, 3) 1 3 := ⟨by decide, rfl⟩
  let l30 : k4Graph.IsLink s(3, 0) 3 0 := ⟨by decide, rfl⟩
  let l12 : k4Graph.IsLink s(1, 2) 1 2 := ⟨by decide, rfl⟩
  let l20 : k4Graph.IsLink s(2, 0) 2 0 := ⟨by decide, rfl⟩
  let l32 : k4Graph.IsLink s(3, 2) 3 2 := ⟨by decide, rfl⟩
  let l23 : k4Graph.IsLink s(2, 3) 2 3 := ⟨by decide, rfl⟩
  let p1 : k4Graph.Walk 1 0 := .cons _ l10 .nil
  let p2 : k4Graph.Walk 1 0 := .cons _ l13 (.cons _ l30 .nil)
  let p3 : k4Graph.Walk 1 0 := .cons _ l12 (.cons _ l20 .nil)
  let p4 : k4Graph.Walk 1 0 := .cons _ l13 (.cons _ l32 (.cons _ l20 .nil))
  let p5 : k4Graph.Walk 1 0 := .cons _ l12 (.cons _ l23 (.cons _ l30 .nil))
  have hp1 : p1.IsPath := by simp [p1]
  have hp2 : p2.IsPath := by simp [p2]
  have hp3 : p3.IsPath := by simp [p3]
  have hp4 : p4.IsPath := by simp [p4]
  have hp5 : p5.IsPath := by simp [p5]
  have hw1 : walkWeightGcd k4Weight p1 = 6 := by
    rw [walkWeightGcd_cons, walkWeightGcd_nil, Nat.gcd_zero_right,
      k4Weight_eq_k4EdgeVal (by decide : (1 : Fin 4) ≠ 0)]
    rfl
  have hw2 : walkWeightGcd k4Weight p2 = 3 := by
    rw [walkWeightGcd_cons, walkWeightGcd_cons, walkWeightGcd_nil, Nat.gcd_zero_right,
      k4Weight_eq_k4EdgeVal (by decide : (1 : Fin 4) ≠ 3),
      k4Weight_eq_k4EdgeVal (by decide : (3 : Fin 4) ≠ 0)]
    rfl
  have hw3 : walkWeightGcd k4Weight p3 = 2 := by
    rw [walkWeightGcd_cons, walkWeightGcd_cons, walkWeightGcd_nil, Nat.gcd_zero_right,
      k4Weight_eq_k4EdgeVal (by decide : (1 : Fin 4) ≠ 2),
      k4Weight_eq_k4EdgeVal (by decide : (2 : Fin 4) ≠ 0)]
    rfl
  have hw4 : walkWeightGcd k4Weight p4 = 1 := by
    rw [walkWeightGcd_cons, walkWeightGcd_cons, walkWeightGcd_cons, walkWeightGcd_nil,
      Nat.gcd_zero_right, k4Weight_eq_k4EdgeVal (by decide : (1 : Fin 4) ≠ 3),
      k4Weight_eq_k4EdgeVal (by decide : (3 : Fin 4) ≠ 2),
      k4Weight_eq_k4EdgeVal (by decide : (2 : Fin 4) ≠ 0)]
    rfl
  have hw5 : walkWeightGcd k4Weight p5 = 4 := by
    rw [walkWeightGcd_cons, walkWeightGcd_cons, walkWeightGcd_cons, walkWeightGcd_nil,
      Nat.gcd_zero_right, k4Weight_eq_k4EdgeVal (by decide : (1 : Fin 4) ≠ 2),
      k4Weight_eq_k4EdgeVal (by decide : (2 : Fin 4) ≠ 3),
      k4Weight_eq_k4EdgeVal (by decide : (3 : Fin 4) ≠ 0)]
    rfl
  refine Nat.dvd_antisymm ?_ ?_
  · rw [lcmGcdPaths_dvd_iff]
    intro p hp
    refine k4Graph_walk_walkWeightGcd_dvd (by decide) hp
      (fun _ ↦ by decide)
      (fun a _ _ ↦ by fin_cases a <;> decide)
      (fun a b _ _ _ ↦ by fin_cases a <;> fin_cases b <;> decide)
  · have d1 : 6 ∣ lcmGcdPaths k4Graph k4Weight 1 0 := by
      conv_lhs => rw [← hw1]
      exact walkWeightGcd_dvd_lcmGcdPaths_of_isPath k4Weight hp1
    have d2 : 3 ∣ lcmGcdPaths k4Graph k4Weight 1 0 := by
      conv_lhs => rw [← hw2]
      exact walkWeightGcd_dvd_lcmGcdPaths_of_isPath k4Weight hp2
    have d3 : 2 ∣ lcmGcdPaths k4Graph k4Weight 1 0 := by
      conv_lhs => rw [← hw3]
      exact walkWeightGcd_dvd_lcmGcdPaths_of_isPath k4Weight hp3
    have d4 : 1 ∣ lcmGcdPaths k4Graph k4Weight 1 0 := by
      conv_lhs => rw [← hw4]
      exact walkWeightGcd_dvd_lcmGcdPaths_of_isPath k4Weight hp4
    have d5 : 4 ∣ lcmGcdPaths k4Graph k4Weight 1 0 := by
      conv_lhs => rw [← hw5]
      exact walkWeightGcd_dvd_lcmGcdPaths_of_isPath k4Weight hp5
    have dlcm : Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm 6 3) 2) 1) 4 ∣
        lcmGcdPaths k4Graph k4Weight 1 0 :=
      Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd d1 d2) d3) d4) d5
    rw [show Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm 6 3) 2) 1) 4 = 12 by decide] at dlcm
    exact dlcm

private lemma k4_lcmGcdFirstZeroPaths_2 :
    let v : Fin 4 ≃ V(k4Graph) := (Equiv.Set.univ (Fin 4)).symm
    have hV : Finite V(k4Graph) := Finite.of_equiv _ v
    have hE : Finite E(k4Graph) :=
      let _ := k4Graph_simple; finite_edgeSet_of_simple_of_finite k4Graph
    @lcmGcdFirstZeroPaths _ _ k4Graph hV hE k4Weight _ v 2 = 60 := by
  intro v hV hE
  have hv : ∀ i : Fin 4, (v i).1 = i := fun _ ↦ rfl
  let l21 : k4Graph.IsLink s(2, 1) (v 2).1 (v 1).1 := ⟨by decide, rfl⟩
  let l20 : k4Graph.IsLink s(2, 0) (v 2).1 (v 0).1 := ⟨by decide, rfl⟩
  let l23 : k4Graph.IsLink s(2, 3) (v 2).1 3 := ⟨by decide, rfl⟩
  let l30 : k4Graph.IsLink s(3, 0) 3 (v 0).1 := ⟨by decide, rfl⟩
  let l31 : k4Graph.IsLink s(3, 1) 3 (v 1).1 := ⟨by decide, rfl⟩
  let p1 : k4Graph.Walk (v 2).1 (v 1).1 := .cons _ l21 .nil
  let p2 : k4Graph.Walk (v 2).1 (v 0).1 := .cons _ l20 .nil
  let p3 : k4Graph.Walk (v 2).1 (v 0).1 := .cons _ l23 (.cons _ l30 .nil)
  let p4 : k4Graph.Walk (v 2).1 (v 1).1 := .cons _ l23 (.cons _ l31 .nil)
  have hf1 : IsFirstZeroPath v 2 1 p1 := ⟨by decide,
    by simp only [p1, Walk.isPath_cons, Walk.isPath_iff_nil, Walk.support_nil, List.mem_singleton,
      Walk.Nil.nil, true_and, hv]; decide,
    fun x hx hxk hxj ↦ by
      simp only [p1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl <;> contradiction⟩
  have hf2 : IsFirstZeroPath v 2 0 p2 := ⟨by decide,
    by simp only [p2, Walk.isPath_cons, Walk.isPath_iff_nil, Walk.support_nil, List.mem_singleton,
      Walk.Nil.nil, true_and, hv]; decide,
    fun x hx hxk hxj ↦ by
      simp only [p2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl <;> contradiction⟩
  have hf3 : IsFirstZeroPath v 2 0 p3 := ⟨by decide,
    by simp only [p3, Walk.isPath_cons, Walk.isPath_iff_nil, Walk.support_cons, Walk.support_nil,
      List.mem_cons, Walk.Nil.nil, not_or, true_and, hv]; decide,
    fun x hx hxk hxj ↦ by
      simp only [p3, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact absurd rfl hxk
      · exact ⟨3, by decide, rfl⟩
      · exact absurd rfl hxj⟩
  have hf4 : IsFirstZeroPath v 2 1 p4 := ⟨by decide,
    by simp only [p4, Walk.isPath_cons, Walk.isPath_iff_nil, Walk.support_cons, Walk.support_nil,
      List.mem_cons, Walk.Nil.nil, not_or, true_and, hv]; decide,
    fun x hx hxk hxj ↦ by
      simp only [p4, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact absurd rfl hxk
      · exact ⟨3, by decide, rfl⟩
      · exact absurd rfl hxj⟩
  have hw1 : walkWeightGcd k4Weight p1 = 20 := by
    rw [walkWeightGcd_cons, walkWeightGcd_nil, Nat.gcd_zero_right,
      k4Weight_eq_k4EdgeVal (by decide : (2 : Fin 4) ≠ 1)]
    rfl
  have hw2 : walkWeightGcd k4Weight p2 = 6 := by
    rw [walkWeightGcd_cons, walkWeightGcd_nil, Nat.gcd_zero_right,
      k4Weight_eq_k4EdgeVal (by decide : (2 : Fin 4) ≠ 0)]
    rfl
  have hw3 : walkWeightGcd k4Weight p3 = 4 := by
    rw [walkWeightGcd_cons, walkWeightGcd_cons, walkWeightGcd_nil, Nat.gcd_zero_right,
      k4Weight_eq_k4EdgeVal (by decide : (2 : Fin 4) ≠ 3),
      k4Weight_eq_k4EdgeVal (by decide : (3 : Fin 4) ≠ 0)]
    rfl
  have hw4 : walkWeightGcd k4Weight p4 = 1 := by
    rw [walkWeightGcd_cons, walkWeightGcd_cons, walkWeightGcd_nil, Nat.gcd_zero_right,
      k4Weight_eq_k4EdgeVal (by decide : (2 : Fin 4) ≠ 3),
      k4Weight_eq_k4EdgeVal (by decide : (3 : Fin 4) ≠ 1)]
    rfl
  refine Nat.dvd_antisymm ?_ ?_
  · rw [lcmGcdFirstZeroPaths_eq_lcm_lcmGcdPaths k4Graph k4Weight v 2, Finset.lcm_dvd_iff]
    intro j hj
    have hj_lt : (j : ℕ) < 2 := (Finset.mem_filter.mp hj).2
    rw [lcmGcdPaths_dvd_iff]
    intro p hp
    fin_cases j
    · refine k4Graph_walk_walkWeightGcd_dvd (by decide) hp
        (fun _ ↦ by decide)
        (fun a _ _ ↦ by fin_cases a <;> decide)
        (fun a b _ _ _ ↦ by fin_cases a <;> fin_cases b <;> decide)
    · refine k4Graph_walk_walkWeightGcd_dvd (by decide) hp
        (fun _ ↦ by decide)
        (fun a _ _ ↦ by fin_cases a <;> decide)
        (fun a b _ _ _ ↦ by fin_cases a <;> fin_cases b <;> decide)
    · simp at hj_lt
    · simp at hj_lt
  · have d1 : 20 ∣ @lcmGcdFirstZeroPaths _ _ k4Graph hV hE k4Weight _ v 2 := by
      conv_lhs => rw [← hw1]
      exact (lcmGcdFirstZeroPaths_dvd_iff k4Graph k4Weight v 2).mp dvd_rfl 1 p1 hf1
    have d2 : 6 ∣ @lcmGcdFirstZeroPaths _ _ k4Graph hV hE k4Weight _ v 2 := by
      conv_lhs => rw [← hw2]
      exact (lcmGcdFirstZeroPaths_dvd_iff k4Graph k4Weight v 2).mp dvd_rfl 0 p2 hf2
    have d3 : 4 ∣ @lcmGcdFirstZeroPaths _ _ k4Graph hV hE k4Weight _ v 2 := by
      conv_lhs => rw [← hw3]
      exact (lcmGcdFirstZeroPaths_dvd_iff k4Graph k4Weight v 2).mp dvd_rfl 0 p3 hf3
    have d4 : 1 ∣ @lcmGcdFirstZeroPaths _ _ k4Graph hV hE k4Weight _ v 2 := by
      conv_lhs => rw [← hw4]
      exact (lcmGcdFirstZeroPaths_dvd_iff k4Graph k4Weight v 2).mp dvd_rfl 1 p4 hf4
    have dlcm : Nat.lcm (Nat.lcm (Nat.lcm 20 6) 4) 1 ∣
        @lcmGcdFirstZeroPaths _ _ k4Graph hV hE k4Weight _ v 2 :=
      Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd d1 d2) d3) d4
    rw [show Nat.lcm (Nat.lcm (Nat.lcm 20 6) 4) 1 = 60 by decide] at dlcm
    exact dlcm

private lemma k4_lcmGcdFirstZeroPaths_3 :
    let v : Fin 4 ≃ V(k4Graph) := (Equiv.Set.univ (Fin 4)).symm
    have hV : Finite V(k4Graph) := Finite.of_equiv _ v
    have hE : Finite E(k4Graph) :=
      let _ := k4Graph_simple; finite_edgeSet_of_simple_of_finite k4Graph
    @lcmGcdFirstZeroPaths _ _ k4Graph hV hE k4Weight _ v 3 = 120 := by
  intro v hV hE
  have hv : ∀ i : Fin 4, (v i).1 = i := fun _ ↦ rfl
  let l30 : k4Graph.IsLink s(3, 0) (v 3).1 (v 0).1 := ⟨by decide, rfl⟩
  let l31 : k4Graph.IsLink s(3, 1) (v 3).1 (v 1).1 := ⟨by decide, rfl⟩
  let l32 : k4Graph.IsLink s(3, 2) (v 3).1 (v 2).1 := ⟨by decide, rfl⟩
  let p1 : k4Graph.Walk (v 3).1 (v 0).1 := .cons _ l30 .nil
  let p2 : k4Graph.Walk (v 3).1 (v 1).1 := .cons _ l31 .nil
  let p3 : k4Graph.Walk (v 3).1 (v 2).1 := .cons _ l32 .nil
  have hf1 : IsFirstZeroPath v 3 0 p1 := ⟨by decide,
    by simp only [p1, Walk.isPath_cons, Walk.isPath_iff_nil, Walk.support_nil, List.mem_singleton,
      Walk.Nil.nil, true_and, hv]; decide,
    fun x hx hxk hxj ↦ by
      simp only [p1, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl <;> contradiction⟩
  have hf2 : IsFirstZeroPath v 3 1 p2 := ⟨by decide,
    by simp only [p2, Walk.isPath_cons, Walk.isPath_iff_nil, Walk.support_nil, List.mem_singleton,
      Walk.Nil.nil, true_and, hv]; decide,
    fun x hx hxk hxj ↦ by
      simp only [p2, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl <;> contradiction⟩
  have hf3 : IsFirstZeroPath v 3 2 p3 := ⟨by decide,
    by simp only [p3, Walk.isPath_cons, Walk.isPath_iff_nil, Walk.support_nil, List.mem_singleton,
      Walk.Nil.nil, true_and, hv]; decide,
    fun x hx hxk hxj ↦ by
      simp only [p3, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl <;> contradiction⟩
  have hw1 : walkWeightGcd k4Weight p1 = 12 := by
    rw [walkWeightGcd_cons, walkWeightGcd_nil, Nat.gcd_zero_right,
      k4Weight_eq_k4EdgeVal (by decide : (3 : Fin 4) ≠ 0)]
    rfl
  have hw2 : walkWeightGcd k4Weight p2 = 15 := by
    rw [walkWeightGcd_cons, walkWeightGcd_nil, Nat.gcd_zero_right,
      k4Weight_eq_k4EdgeVal (by decide : (3 : Fin 4) ≠ 1)]
    rfl
  have hw3 : walkWeightGcd k4Weight p3 = 8 := by
    rw [walkWeightGcd_cons, walkWeightGcd_nil, Nat.gcd_zero_right,
      k4Weight_eq_k4EdgeVal (by decide : (3 : Fin 4) ≠ 2)]
    rfl
  refine Nat.dvd_antisymm ?_ ?_
  · rw [lcmGcdFirstZeroPaths_eq_lcm_lcmGcdPaths k4Graph k4Weight v 3, Finset.lcm_dvd_iff]
    intro j hj
    have hj_lt : (j : ℕ) < 3 := (Finset.mem_filter.mp hj).2
    rw [lcmGcdPaths_dvd_iff]
    intro p hp
    fin_cases j
    · refine k4Graph_walk_walkWeightGcd_dvd (by decide) hp
        (fun _ ↦ by decide)
        (fun a _ _ ↦ by fin_cases a <;> decide)
        (fun a b _ _ _ ↦ by fin_cases a <;> fin_cases b <;> decide)
    · refine k4Graph_walk_walkWeightGcd_dvd (by decide) hp
        (fun _ ↦ by decide)
        (fun a _ _ ↦ by fin_cases a <;> decide)
        (fun a b _ _ _ ↦ by fin_cases a <;> fin_cases b <;> decide)
    · refine k4Graph_walk_walkWeightGcd_dvd (by decide) hp
        (fun _ ↦ by decide)
        (fun a _ _ ↦ by fin_cases a <;> decide)
        (fun a b _ _ _ ↦ by fin_cases a <;> fin_cases b <;> decide)
    · simp at hj_lt
  · have d1 : 12 ∣ @lcmGcdFirstZeroPaths _ _ k4Graph hV hE k4Weight _ v 3 := by
      conv_lhs => rw [← hw1]
      exact (lcmGcdFirstZeroPaths_dvd_iff k4Graph k4Weight v 3).mp dvd_rfl 0 p1 hf1
    have d2 : 15 ∣ @lcmGcdFirstZeroPaths _ _ k4Graph hV hE k4Weight _ v 3 := by
      conv_lhs => rw [← hw2]
      exact (lcmGcdFirstZeroPaths_dvd_iff k4Graph k4Weight v 3).mp dvd_rfl 1 p2 hf2
    have d3 : 8 ∣ @lcmGcdFirstZeroPaths _ _ k4Graph hV hE k4Weight _ v 3 := by
      conv_lhs => rw [← hw3]
      exact (lcmGcdFirstZeroPaths_dvd_iff k4Graph k4Weight v 3).mp dvd_rfl 2 p3 hf3
    have dlcm : Nat.lcm (Nat.lcm 12 15) 8 ∣
        @lcmGcdFirstZeroPaths _ _ k4Graph hV hE k4Weight _ v 3 :=
      Nat.lcm_dvd (Nat.lcm_dvd d1 d2) d3
    rw [show Nat.lcm (Nat.lcm 12 15) 8 = 120 by decide] at dlcm
    exact dlcm

/-- Worked non-collapse leading-term calculation on `(k4Graph, k4Weight)`: computing the LCM of
path-weight GCDs via `lcmGcdPaths` and `lcmGcdFirstZeroPaths` produces leading terms
`1, 12, 60, 120`, agreeing with `k4_flowUpBasis_example` and `k4_collapseStage_stLcm`. -/
theorem k4_leadingTerms_by_paths_example :
    let v : Fin 4 ≃ V(k4Graph) := (Equiv.Set.univ (Fin 4)).symm
    have hV : Finite V(k4Graph) := Finite.of_equiv _ v
    have hE : Finite E(k4Graph) :=
      let _ := k4Graph_simple; finite_edgeSet_of_simple_of_finite k4Graph
    lcmGcdPaths k4Graph k4Weight 1 0 = 12 ∧
      @lcmGcdFirstZeroPaths _ _ k4Graph hV hE k4Weight _ v 2 = 60 ∧
      @lcmGcdFirstZeroPaths _ _ k4Graph hV hE k4Weight _ v 3 = 120 ∧
      ∃ b : Module.Basis (Fin 4) ℤ (splineSubmodule k4Graph k4Weight),
        (∀ i : Fin 4, b i ∈ flowUpClass k4Graph k4Weight v i ∧ 0 < leadingTerm v i (b i)) ∧
        leadingTerm v 0 (b 0) = 1 ∧
        leadingTerm v 1 (b 1) = 12 ∧
        leadingTerm v 2 (b 2) = 60 ∧
        leadingTerm v 3 (b 3) = 120 := by
  intro v hV hE
  have hS : k4Graph.Simple := k4Graph_simple
  obtain ⟨b, hb_min, hb0, hb1, hb2, hb3⟩ := k4_flowUpBasis_example
  have hb : ∀ i : Fin 4, b i ∈ flowUpClass k4Graph k4Weight v i ∧ 0 < leadingTerm v i (b i) :=
    fun i ↦ ⟨(hb_min i).1, (hb_min i).2.1⟩
  have hL0 : leadingTerm v 0 (b 0) = 1 := by
    rw [@leadingTerm_eq_lcm_lcmGcdPaths_of_flowUpBasis _ _ k4Graph hS k4Weight
      k4Weight_pos _ v b hb 0]
    rfl
  have hL1 : leadingTerm v 1 (b 1) = 12 := by
    have hf := @leadingTerm_eq_lcm_lcmGcdPaths_of_flowUpBasis _ _ k4Graph hS k4Weight
      k4Weight_pos _ v b hb 1
    have hS1 : (Finset.univ.filter fun j : Fin 4 ↦ (j : ℕ) < 1) = {0} := by
      ext j
      fin_cases j <;> decide
    rw [hf]
    simp only [Fin.val_one, one_ne_zero, ↓reduceIte, hS1, Finset.lcm_singleton, normalize_eq]
    exact congrArg Nat.cast k4_lcmGcdPaths_1_0
  have hL2 : leadingTerm v 2 (b 2) = 60 := by
    rw [@leadingTerm_eq_lcmGcdFirstZeroPaths _ _ k4Graph hS k4Weight k4Weight_pos _ v 2
      (b 2) (hb_min 2)]
    exact congrArg Nat.cast k4_lcmGcdFirstZeroPaths_2
  have hL3 : leadingTerm v 3 (b 3) = 120 := by
    rw [@leadingTerm_eq_lcmGcdFirstZeroPaths _ _ k4Graph hS k4Weight k4Weight_pos _ v 3
      (b 3) (hb_min 3)]
    exact congrArg Nat.cast k4_lcmGcdFirstZeroPaths_3
  exact ⟨k4_lcmGcdPaths_1_0, k4_lcmGcdFirstZeroPaths_2, k4_lcmGcdFirstZeroPaths_3,
    b, hb, hL0, hL1, hL2, hL3⟩

end ExampleK4Paths

section ErrataCounterexample

/-- Counterexample on `(cycleThree, cycleThreeWeight 3 3 2)` showing that on a connected simple
graph with positive integer edge weights, the stage graph `G_3 = K_3` can contain multiple simple
paths between `v_3` (`2`) and `v_1` (`0`) so that `lcmGcdPaths cycleThree A 2 0 = 6 ≠ 2 = A 2`,
refuting the intermediate unique-path claim that each incident edge weight equals the
corresponding path GCD–LCM. -/
theorem k3_erratum_lcmGcdPaths_ne_weight :
    let A := cycleThreeWeight 3 3 2
    cycleThree.Simple ∧ cycleThree.Connected ∧ IsPosWeight cycleThree A ∧
      ∃ (p q : cycleThree.Walk (2 : Fin 3) (0 : Fin 3)),
        p.IsPath ∧ q.IsPath ∧ p ≠ q ∧
        walkWeightGcd A p = 3 ∧ walkWeightGcd A q = 2 ∧
        lcmGcdPaths cycleThree A 2 0 = 6 ∧
        lcmGcdPaths cycleThree A 2 0 ≠ A 2 := by
  intro A
  have hS : cycleThree.Simple := cycleThree_simple
  have hC : cycleThree.Connected := cycleThree_connected
  have hPos : IsPosWeight cycleThree A := by
    intro e _
    fin_cases e <;> decide
  have h20 : cycleThree.IsLink 2 2 0 := by simp [cycleThree_isLink_iff]
  have h21 : cycleThree.IsLink 1 2 1 := by simp [cycleThree_isLink_iff]
  have h10 : cycleThree.IsLink 0 1 0 := by simp [cycleThree_isLink_iff]
  let p : cycleThree.Walk (2 : Fin 3) (0 : Fin 3) := .cons 1 h21 (.cons 0 h10 .nil)
  let q : cycleThree.Walk (2 : Fin 3) (0 : Fin 3) := .cons 2 h20 .nil
  have hp : p.IsPath := by simp [p]
  have hq : q.IsPath := by simp [q]
  have hne : p ≠ q := by
    intro hEq
    have hlen := congrArg Walk.length hEq
    simp [p, q] at hlen
  have hwp : walkWeightGcd A p = 3 := by
    rw [walkWeightGcd_cons, walkWeightGcd_cons, walkWeightGcd_nil]
    simp [A]
  have hwq : walkWeightGcd A q = 2 := by
    rw [walkWeightGcd_cons, walkWeightGcd_nil]
    simp [A]
  have hlcm : lcmGcdPaths cycleThree A 2 0 = 6 := by
    have hV : Finite V(cycleThree) := Set.finite_univ.to_subtype
    have hE : Finite E(cycleThree) := Set.finite_univ.to_subtype
    refine Nat.dvd_antisymm ?_ ?_
    · rw [lcmGcdPaths_dvd_iff]
      intro r hr
      cases r with
      | cons e₁ r₁ t₁ =>
        rw [walkWeightGcd_cons]
        rw [cycleThree_isLink_iff] at r₁
        rcases r₁ with ⟨rfl, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
          ⟨rfl, ⟨h1, _⟩ | ⟨h1, rfl⟩⟩ | ⟨rfl, ⟨h1, rfl⟩ | ⟨h1, _⟩⟩
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
        · cases t₁ with
          | cons e₂ r₂ t₂ =>
            rw [walkWeightGcd_cons]
            rw [cycleThree_isLink_iff] at r₂
            rcases r₂ with ⟨rfl, ⟨h3, _⟩ | ⟨h3, rfl⟩⟩ |
              ⟨rfl, ⟨h3, rfl⟩ | ⟨h3, _⟩⟩ | ⟨rfl, ⟨h3, _⟩ | ⟨h3, _⟩⟩
            · exact absurd h3 (by decide)
            · exact (Nat.gcd_dvd_right _ _).trans ((Nat.gcd_dvd_left _ _).trans (by
                simp [A]))
            · exfalso
              exact ((Walk.isPath_cons _ _ _).mp hr).2 (by
                rw [Walk.support_cons]
                exact List.mem_cons_of_mem _ t₂.start_mem_support)
            · exact absurd h3 (by decide)
            · exact absurd h3 (by decide)
            · exact absurd h3 (by decide)
        · exact (Nat.gcd_dvd_left _ _).trans (by simp [A])
        · exact absurd h1 (by decide)
    · have dp : 3 ∣ lcmGcdPaths cycleThree A 2 0 := by
        conv_lhs => rw [← hwp]
        exact walkWeightGcd_dvd_lcmGcdPaths_of_isPath A hp
      have dq : 2 ∣ lcmGcdPaths cycleThree A 2 0 := by
        conv_lhs => rw [← hwq]
        exact walkWeightGcd_dvd_lcmGcdPaths_of_isPath A hq
      have dlcm := Nat.lcm_dvd dp dq
      rw [show Nat.lcm 3 2 = 6 by decide] at dlcm
      exact dlcm
  exact ⟨hS, hC, hPos, p, q, hp, hq, hne, hwp, hwq, hlcm, by
    rw [hlcm]
    simp [A]⟩

end ErrataCounterexample

end Papers.arxiv_2111_02471

end
