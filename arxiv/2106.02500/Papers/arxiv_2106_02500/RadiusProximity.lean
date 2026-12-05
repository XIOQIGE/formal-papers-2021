module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Sonwabile Mafunda, "On
   the difference between proximity and other distance parameters in triangle-free graphs and
   $C_4$-free graphs", arXiv:2106.02500 (v1), https://arxiv.org/abs/2106.02500. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02500.Defs

import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radius and Proximity Bounds for Triangle-Free and $C_4$-Free Graphs

This module formalizes Section 5 of Dankelmann and Mafunda, *On the difference between proximity
and other distance parameters in triangle-free graphs and $C_4$-free graphs*
(`arXiv:2106.02500v1`), establishing quadratic-in-radius lower bounds on proximity and sharp
linear-in-$n/\delta$ or $n/(\delta^2 - 2\lfloor\delta/2\rfloor + 1)$ upper bounds on
$\mathrm{rad}(G) - \pi(G)$ for connected triangle-free and $C_4$-free graphs under standard Lean
axioms.

## Main declarations

* `proximity_ge_of_cliqueFree_three_radius`: lower bound on `proximity G` in terms of `n`, `δ`,
  and `r = graphRadius G` for connected triangle-free graphs with `3 ≤ δ`, `1 ≤ r`, `6 ≤ n`.
* `radius_sub_proximity_le_of_cliqueFree_three`: upper bound
  `(graphRadius G : ℝ) - proximity G ≤ ((n : ℝ) - 1) / (2 * (δ : ℝ)) + 11 / 2` for connected
  triangle-free graphs with `3 ≤ δ`, `6 ≤ n`.
* `proximity_ge_of_cycleFour_free_radius`: lower bound on `proximity G` in terms of `n`, `δ`, and
  `r = graphRadius G` for connected $C_4$-free graphs with `3 ≤ δ`, `16 ≤ n`.
* `radius_sub_proximity_le_of_cycleFour_free`: upper bound
  `(graphRadius G : ℝ) - proximity G ≤
    (5 * ((n : ℝ) - 1)) / (4 * ((δ : ℝ) ^ 2 - 2 * ((δ / 2 : ℕ) : ℝ) + 1)) + 4` for connected
  $C_4$-free graphs with `3 ≤ δ`, `16 ≤ n`.

## Source correspondence

Corresponds to Section 5 of `main.tex` (`arXiv:2106.02500v1`,
lines 757–981):
* Theorem 5.1 (``, lines 772–777): `proximity_ge_of_cliqueFree_three_radius`.
* Corollary 5.2 (``, lines 875–880):
  `radius_sub_proximity_le_of_cliqueFree_three`.
* Theorem 5.3 (``, lines 912–917):
  `proximity_ge_of_cycleFour_free_radius`.
* Corollary 5.4 (``, lines 971–975):
  `radius_sub_proximity_le_of_cycleFour_free`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2106_02500

/-! ### 1. Interval Sums and Maximal Separated Subsets -/

section Helpers

private lemma sum_Icc_two_mul_sub_one (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (2 * i - 1) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
    have hge : 1 ≤ 2 * (m + 1) := by omega
    zify [hge]
    ring

private lemma sum_Icc_two_mul_sub_one_interval {a b : ℕ} (ha : 1 ≤ a) (hab : a - 1 ≤ b) :
    ∑ i ∈ Finset.Icc a b, (2 * i - 1) = b ^ 2 - (a - 1) ^ 2 := by
  have hunion : Finset.Icc 1 b = Finset.Icc 1 (a - 1) ∪ Finset.Icc a b := by
    ext i
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (a - 1)) (Finset.Icc a b) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      rw [Finset.mem_Icc] at hi1 hi2
      omega
  have hsum : ∑ i ∈ Finset.Icc 1 b, (2 * i - 1) =
      ∑ i ∈ Finset.Icc 1 (a - 1), (2 * i - 1) + ∑ i ∈ Finset.Icc a b, (2 * i - 1) := by
    rw [hunion, Finset.sum_union hdisj]
  rw [sum_Icc_two_mul_sub_one, sum_Icc_two_mul_sub_one] at hsum
  omega

private lemma two_mul_sum_Icc_sub_two (m : ℕ) :
    2 * ∑ i ∈ Finset.Icc 2 m, (i - 2) = (m - 2) * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases lt_or_ge (m + 1) 2 with hm | hm
    · have hm0 : m = 0 := by omega
      subst hm0
      simp
    · rw [Finset.sum_Icc_succ_top hm, mul_add, ih]
      rcases eq_or_ne m 1 with rfl | hne
      · simp
      · have hm2 : 2 ≤ m := by omega
        have h1 : m + 1 - 2 = m - 1 := by omega
        have h2 : m + 1 - 1 = m := by omega
        rw [h1, h2]
        zify [hm2, show 1 ≤ m by omega]
        ring

private lemma two_mul_sum_Icc_sub_two_interval {a b : ℕ} (ha : 2 ≤ a) (hab : a - 1 ≤ b) :
    2 * ∑ i ∈ Finset.Icc a b, (i - 2) = (b - 2) * (b - 1) - (a - 3) * (a - 2) := by
  have hunion : Finset.Icc 2 b = Finset.Icc 2 (a - 1) ∪ Finset.Icc a b := by
    ext i
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 2 (a - 1)) (Finset.Icc a b) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      rw [Finset.mem_Icc] at hi1 hi2
      omega
  have hsum : 2 * ∑ i ∈ Finset.Icc 2 b, (i - 2) =
      2 * ∑ i ∈ Finset.Icc 2 (a - 1), (i - 2) + 2 * ∑ i ∈ Finset.Icc a b, (i - 2) := by
    rw [hunion, Finset.sum_union hdisj, mul_add]
  rw [two_mul_sum_Icc_sub_two, two_mul_sum_Icc_sub_two] at hsum
  have ha1 : a - 1 - 2 = a - 3 := by omega
  have ha2 : a - 1 - 1 = a - 2 := by omega
  rw [ha1, ha2] at hsum
  omega

private lemma exists_max_pairwise_subset {α : Type*} (E : Finset α) (hE : E.Nonempty)
    (P : α → α → Prop) (hPsym : ∀ x y, P x y → P y x) (hPnot : ∀ x, ¬ P x x) :
    ∃ A ⊆ E, 1 ≤ #A ∧ (A : Set α).Pairwise P ∧
      (¬ 2 ≤ #A → ∀ x ∈ E, ∀ y ∈ E, ¬ P x y) := by
  classical
  let F : Finset (Finset α) := E.powerset.filter fun S ↦ (S : Set α).Pairwise P
  obtain ⟨x₀, hx₀⟩ := hE
  have hx₀_mem : {x₀} ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx₀), by simp⟩
  obtain ⟨A, hAF, hAmax⟩ := Finset.exists_max_image F Finset.card ⟨{x₀}, hx₀_mem⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hAF
  refine ⟨A, hAF.1, ?_, hAF.2, ?_⟩
  · simpa using hAmax {x₀} hx₀_mem
  · intro hlt x hx y hy hxy
    have hne : x ≠ y := fun h ↦ hPnot x (h ▸ hxy)
    have hpair_sub : {x, y} ⊆ E := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      exact hz.elim (fun h ↦ h ▸ hx) (fun h ↦ h ▸ hy)
    have hpair_pw : (({x, y} : Finset α) : Set α).Pairwise P := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hxy
      · exact hPsym _ _ hxy
      · exact (hab rfl).elim
    have hpair_mem : {x, y} ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hpair_sub, hpair_pw⟩
    have hcard_le := hAmax {x, y} hpair_mem
    rw [Finset.card_pair hne] at hcard_le
    exact hlt hcard_le

private lemma real_nat_sub_mul_ge_of_cast {a b : ℕ} (hab : b ≤ a) :
    ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := by
  rw [Nat.cast_sub hab]

private lemma sum_totalDistOn_le_mul_transmission {V : Type*} [Fintype V] (G : SimpleGraph V)
    (u : V) (I : Finset ℕ) (B : ℕ → Finset V) (c : ℕ)
    (hfiber : ∀ v : V, {i ∈ (I : Set ℕ) | v ∈ B i}.ncard ≤ c) :
    ∑ i ∈ I, totalDistOn G u (B i) ≤ c * G.transmission u := by
  classical
  have hfiber' : ∀ v : V, #(I.filter fun i ↦ v ∈ B i) ≤ c := fun v ↦ by
    have hcoe : ((I.filter fun i ↦ v ∈ B i : Finset ℕ) : Set ℕ) =
        {i ∈ (I : Set ℕ) | v ∈ B i} := by ext i; simp
    rw [← Set.ncard_coe_finset, hcoe]
    exact hfiber v
  calc ∑ i ∈ I, totalDistOn G u (B i)
      = ∑ i ∈ I, ∑ v : V, if v ∈ B i then G.dist u v else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [totalDistOn_def, ← Finset.sum_filter]
        congr 1
        ext v
        simp
    _ = ∑ v : V, ∑ i ∈ I, if v ∈ B i then G.dist u v else 0 := Finset.sum_comm
    _ = ∑ v : V, #(I.filter fun i ↦ v ∈ B i) * G.dist u v := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ v : V, c * G.dist u v :=
        Finset.sum_le_sum fun v _ ↦ Nat.mul_le_mul_right _ (hfiber' v)
    _ = c * G.transmission u := by rw [← Finset.mul_sum, ← G.transmission_def]

private lemma cycleFour_ball_coeff_pos (δ : ℕ) (hδ : 3 ≤ δ) :
    0 < (δ : ℝ) ^ 2 - 2 * ((δ / 2 : ℕ) : ℝ) + 1 := by
  have hdiv : ((δ / 2 : ℕ) : ℝ) ≤ (δ : ℝ) / 2 := by
    have h2 : 2 * (δ / 2) ≤ δ := Nat.mul_div_le δ 2
    have h2r : (2 : ℝ) * ((δ / 2 : ℕ) : ℝ) ≤ (δ : ℝ) := by exact_mod_cast h2
    linarith
  have hδ3 : (3 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  nlinarith

end Helpers

/-! ### 2. Triangle-Free Radius and Proximity Bounds -/

section TriangleFree

private lemma exists_edge_layer_pair {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u uR : V} {R i : ℕ} (huR : G.dist u uR = R) (hiR : i + 1 ≤ R) :
    ∃ x y : V, G.dist u x = i ∧ G.dist u y = i + 1 ∧ G.Adj x y := by
  obtain ⟨P, hP⟩ := hconn.exists_walk_length_eq_dist u uR
  have hPlen : P.length = R := hP.trans huR
  refine ⟨P.getVert i, P.getVert (i + 1), ?_, ?_, P.adj_getVert_succ (by omega)⟩
  · exact dist_start_getVert_of_walk_length_eq_dist hP (by omega)
  · exact dist_start_getVert_of_walk_length_eq_dist hP (by omega)

private lemma neighborFinset_totalDistOn_ge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) {δ : ℕ} (hmin : G.minDegree = δ) (u x : V)
    {k : ℕ} (hx : G.dist u x = k) :
    (k - 1) * δ ≤ totalDistOn G u (G.neighborFinset x) := by
  classical
  rw [totalDistOn_def]
  have h1 : ∑ _v ∈ G.neighborFinset x, (k - 1) ≤ ∑ v ∈ G.neighborFinset x, G.dist u v := by
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hvx : G.dist v x = 1 :=
      G.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset x v).mp hv).symm
    have htri_uv : G.dist u x ≤ G.dist u v + G.dist v x := hconn.dist_triangle
    omega
  have hdeg : δ ≤ #(G.neighborFinset x) := by
    rw [G.card_neighborFinset_eq_degree, ← hmin]; exact G.minDegree_le_degree x
  have h2 : (k - 1) * δ ≤ (k - 1) * #(G.neighborFinset x) := Nat.mul_le_mul_left _ hdeg
  have h1' : (k - 1) * #(G.neighborFinset x) ≤ ∑ v ∈ G.neighborFinset x, G.dist u v := by
    simpa [Finset.sum_const, smul_eq_mul, Nat.mul_comm] using h1
  exact h2.trans h1'

private lemma triangleFree_pair_totalDistOn_ge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) {δ : ℕ}
    (hmin : G.minDegree = δ) (u : V) {i : ℕ} (hi : 1 ≤ i) {x y : V}
    (hx : G.dist u x = i) (hy : G.dist u y = i + 1) :
    (2 * i - 1) * δ ≤
      totalDistOn G u (G.neighborFinset x) + totalDistOn G u (G.neighborFinset y) := by
  have hx_sum := neighborFinset_totalDistOn_ge G hconn hmin u x hx
  have hy_sum := neighborFinset_totalDistOn_ge G hconn hmin u y hy
  have hsub : (i + 1 - 1) * δ = i * δ := by simp
  rw [hsub] at hy_sum
  have hmul : (2 * i - 1) * δ = (i - 1) * δ + i * δ := by
    rw [← Nat.add_mul]; congr 1; omega
  omega

private lemma dist_fst_le_four_of_edgeDist_le_two {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {u₁ u₂ v₁ v₂ : V} (hu : G.Adj u₁ u₂) (hv : G.Adj v₁ v₂)
    (hed : edgeDist G s(u₁, u₂) s(v₁, v₂) ≤ 2) :
    G.dist u₁ v₁ ≤ 4 := by
  rw [edgeDist_mk] at hed
  have hu12 : G.dist u₁ u₂ = 1 := G.dist_eq_one_iff_adj.mpr hu
  have hv12 : G.dist v₁ v₂ = 1 := G.dist_eq_one_iff_adj.mpr hv
  have hu21 : G.dist u₂ u₁ = 1 := G.dist_comm (u := u₂) (v := u₁) ▸ hu12
  have hv21 : G.dist v₂ v₁ = 1 := G.dist_comm (u := v₂) (v := v₁) ▸ hv12
  rcases min_le_iff.mp hed with h1 | h2
  · rcases min_le_iff.mp h1 with h11 | h12
    · omega
    · have htri : G.dist u₁ v₁ ≤ G.dist u₁ v₂ + G.dist v₂ v₁ := hconn.dist_triangle
      omega
  · rcases min_le_iff.mp h2 with h21 | h22
    · have htri : G.dist u₁ v₁ ≤ G.dist u₁ u₂ + G.dist u₂ v₁ := hconn.dist_triangle
      omega
    · have htri1 : G.dist u₁ v₁ ≤ G.dist u₁ u₂ + G.dist u₂ v₁ := hconn.dist_triangle
      have htri2 : G.dist u₂ v₁ ≤ G.dist u₂ v₂ + G.dist v₂ v₁ := hconn.dist_triangle
      omega

private lemma triangleFree_layer_sum_and_case2 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {δ r R : ℕ} (hconn : G.Connected) (htri : G.CliqueFree 3)
    (hmin : G.minDegree = δ) (hrad : graphRadius G = r) (hr : 7 ≤ r) (hrR : r ≤ R)
    (u uR : V) (huR : G.dist u uR = R) (hleR : ∀ v : V, G.dist u v ≤ R) :
    ∃ A : ℕ → Finset (V × V),
      (∀ i ∈ Finset.Icc 1 (R - 1), 1 ≤ #(A i)) ∧
      ∑ i ∈ Finset.Icc 1 (R - 1), (2 * i - 1) * δ * #(A i) ≤ 4 * G.transmission u ∧
      (2 * R ≤ 3 * r - 11 →
        ∀ j ∈ Finset.Icc (R - r + 5) (2 * r - R - 6), 2 ≤ #(A j)) := by
  classical
  let E : ℕ → Finset (V × V) := fun i ↦
    Finset.univ.filter fun p ↦ G.dist u p.1 = i ∧ G.dist u p.2 = i + 1 ∧ G.Adj p.1 p.2
  have hE_ne : ∀ i ∈ Finset.Icc 1 (R - 1), (E i).Nonempty := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    obtain ⟨x, y, hx, hy, hadj⟩ := exists_edge_layer_pair hconn huR (i := i) (by omega)
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hy, hadj⟩⟩
  let P : (V × V) → (V × V) → Prop := fun p₁ p₂ ↦
    3 ≤ edgeDist G s(p₁.1, p₁.2) s(p₂.1, p₂.2)
  have hPsym : ∀ p₁ p₂, P p₁ p₂ → P p₂ p₁ := fun p₁ p₂ h ↦ by
    simpa only [P, edgeDist_comm] using h
  have hPnot : ∀ p : V × V, ¬ P p p := fun p h ↦ by
    have hle : edgeDist G s(p.1, p.2) s(p.1, p.2) ≤ G.dist p.1 p.1 :=
      edgeDist_le_of_mem (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    rw [G.dist_self] at hle
    exact absurd (h.trans hle) (by decide)
  have hex : ∀ i : ℕ, ∃ A : Finset (V × V),
      (i ∈ Finset.Icc 1 (R - 1) →
        A ⊆ E i ∧ 1 ≤ #A ∧ (A : Set (V × V)).Pairwise P ∧
        (¬ 2 ≤ #A → ∀ p₁ ∈ E i, ∀ p₂ ∈ E i, ¬ P p₁ p₂)) := fun i ↦ by
    by_cases hi : i ∈ Finset.Icc 1 (R - 1)
    · obtain ⟨A, hsub, h1, hpw, hmax⟩ := exists_max_pairwise_subset (E i) (hE_ne i hi) P hPsym hPnot
      exact ⟨A, fun _ ↦ ⟨hsub, h1, hpw, hmax⟩⟩
    · exact ⟨∅, fun h ↦ (hi h).elim⟩
  choose A hA using hex
  let Npair : (V × V) → Finset V := fun p ↦ G.neighborFinset p.1 ∪ G.neighborFinset p.2
  let B : ℕ → Finset V := fun i ↦ (A i).biUnion Npair
  have hB_lower : ∀ i ∈ Finset.Icc 1 (R - 1),
      (2 * i - 1) * δ * #(A i) ≤ totalDistOn G u (B i) := fun i hi ↦ by
    obtain ⟨hsub, -, hpw, -⟩ := hA i hi
    have hdisj : ((A i : Finset (V × V)) : Set (V × V)).PairwiseDisjoint Npair := by
      intro p₁ hp₁ p₂ hp₂ hne
      change Disjoint (Npair p₁) (Npair p₂)
      rw [← Finset.disjoint_coe]
      have hcoe1 : (Npair p₁ : Set V) = edgeNeighborSet G s(p₁.1, p₁.2) := by
        simp [Npair, edgeNeighborSet_mk, SimpleGraph.coe_neighborFinset]
      have hcoe2 : (Npair p₂ : Set V) = edgeNeighborSet G s(p₂.1, p₂.2) := by
        simp [Npair, edgeNeighborSet_mk, SimpleGraph.coe_neighborFinset]
      rw [hcoe1, hcoe2]
      exact disjoint_edgeNeighborSet_of_edgeDist_ge_three hconn (hpw hp₁ hp₂ hne)
    rw [totalDistOn_def, Finset.sum_biUnion hdisj]
    have hterm : ∀ p ∈ A i, (2 * i - 1) * δ ≤ totalDistOn G u (Npair p) := fun p hp ↦ by
      have hpE := Finset.mem_filter.mp (hsub hp)
      rw [Finset.mem_Icc] at hi
      have hdisj_p : Disjoint (G.neighborFinset p.1) (G.neighborFinset p.2) := by
        rw [← Finset.disjoint_coe, SimpleGraph.coe_neighborFinset, SimpleGraph.coe_neighborFinset]
        exact disjoint_neighborSet_of_cliqueFree_three_adj htri hpE.2.2.2
      rw [totalDistOn_union_disjoint G u hdisj_p (Finset.coe_union _ _).symm]
      exact triangleFree_pair_totalDistOn_ge G hconn hmin u hi.1 hpE.2.1 hpE.2.2.1
    have hsum_const : (2 * i - 1) * δ * #(A i) = ∑ _p ∈ A i, (2 * i - 1) * δ := by
      simp [Nat.mul_comm]
    calc (2 * i - 1) * δ * #(A i)
        = ∑ _p ∈ A i, (2 * i - 1) * δ := hsum_const
      _ ≤ ∑ p ∈ A i, totalDistOn G u (Npair p) := Finset.sum_le_sum hterm
      _ = ∑ p ∈ A i, ∑ x ∈ Npair p, G.dist u x := by
          refine Finset.sum_congr rfl fun p _ ↦ totalDistOn_def G u (Npair p)
  have hfiber : ∀ v : V, #((Finset.Icc 1 (R - 1)).filter fun i ↦ v ∈ B i) ≤ 4 := fun v ↦ by
    let k : ℕ := G.dist u v
    have hmap : ((Finset.Icc 1 (R - 1)).filter fun i ↦ v ∈ B i).image (· + 2) ⊆
        Finset.Icc k (k + 3) := by
      intro m hm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_filter] at hi
      obtain ⟨hsub, -, -, -⟩ := hA i hi.1
      obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp hi.2
      have hpE := Finset.mem_filter.mp (hsub hp)
      rw [Finset.mem_Icc]
      rcases Finset.mem_union.mp hvp with hv1 | hv2
      · have hvx : G.dist v p.1 = 1 :=
          G.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset p.1 v).mp hv1).symm
        have htri1 : G.dist u p.1 ≤ G.dist u v + G.dist v p.1 := hconn.dist_triangle
        have htri2 : G.dist u v ≤ G.dist u p.1 + G.dist p.1 v := hconn.dist_triangle
        rw [G.dist_comm (u := p.1) (v := v)] at htri2
        omega
      · have hvy : G.dist v p.2 = 1 :=
          G.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset p.2 v).mp hv2).symm
        have htri1 : G.dist u p.2 ≤ G.dist u v + G.dist v p.2 := hconn.dist_triangle
        have htri2 : G.dist u v ≤ G.dist u p.2 + G.dist p.2 v := hconn.dist_triangle
        rw [G.dist_comm (u := p.2) (v := v)] at htri2
        omega
    have hcard_eq : #(((Finset.Icc 1 (R - 1)).filter fun i ↦ v ∈ B i).image (· + 2)) =
        #((Finset.Icc 1 (R - 1)).filter fun i ↦ v ∈ B i) :=
      Finset.card_image_of_injective _ fun a b hab ↦ by omega
    calc #((Finset.Icc 1 (R - 1)).filter fun i ↦ v ∈ B i)
        = #(((Finset.Icc 1 (R - 1)).filter fun i ↦ v ∈ B i).image (· + 2)) := hcard_eq.symm
      _ ≤ #(Finset.Icc k (k + 3)) := Finset.card_le_card hmap
      _ = 4 := by rw [Nat.card_Icc]; omega
  have hsum_trans := sum_totalDistOn_le_mul_transmission G u (Finset.Icc 1 (R - 1)) B 4 fun v ↦ by
    have hcoe : (((Finset.Icc 1 (R - 1)).filter fun i ↦ v ∈ B i : Finset ℕ) : Set ℕ) =
        {i ∈ (Finset.Icc 1 (R - 1) : Set ℕ) | v ∈ B i} := by ext i; simp
    rw [← hcoe, Set.ncard_coe_finset]
    exact hfiber v
  refine ⟨A, fun i hi ↦ (hA i hi).2.1, ?_, ?_⟩
  · exact (Finset.sum_le_sum hB_lower).trans hsum_trans
  · intro hcase2 j hj
    rw [Finset.mem_Icc] at hj
    have hj_mem : j ∈ Finset.Icc 1 (R - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    by_contra hlt
    have hnotP := (hA j hj_mem).2.2.2 hlt
    obtain ⟨P0, hP0⟩ := hconn.exists_walk_length_eq_dist u uR
    have hP0len : P0.length = R := hP0.trans huR
    let idx : ℕ := R - r + 5
    have hidx_le : idx ≤ P0.length := by dsimp only [idx]; omega
    let w : V := P0.getVert idx
    have hw_all : ∀ x : V, G.dist w x ≤ r - 1 := fun x ↦ by
      rcases le_or_gt (G.dist u x) j with hux | hux
      · have hwu : G.dist w u = idx := by
          rw [G.dist_comm]; exact dist_start_getVert_of_walk_length_eq_dist hP0 hidx_le
        have htri_wx : G.dist w x ≤ G.dist w u + G.dist u x := hconn.dist_triangle
        omega
      · obtain ⟨P1, hP1⟩ := hconn.exists_walk_length_eq_dist u x
        let p0 : V × V := (P0.getVert j, P0.getVert (j + 1))
        let p1 : V × V := (P1.getVert j, P1.getVert (j + 1))
        have hp0E : p0 ∈ E j := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, P0.adj_getVert_succ (by omega)⟩
          · exact dist_start_getVert_of_walk_length_eq_dist hP0 (by omega)
          · exact dist_start_getVert_of_walk_length_eq_dist hP0 (by omega)
        have hp1E : p1 ∈ E j := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, P1.adj_getVert_succ (by omega)⟩
          · exact dist_start_getVert_of_walk_length_eq_dist hP1 (by omega)
          · exact dist_start_getVert_of_walk_length_eq_dist hP1 (by omega)
        have hed : edgeDist G s(p0.1, p0.2) s(p1.1, p1.2) ≤ 2 := by
          have h := hnotP p0 hp0E p1 hp1E
          dsimp only [P] at h
          omega
        have hdist4 : G.dist p0.1 p1.1 ≤ 4 :=
          dist_fst_le_four_of_edgeDist_le_two hconn
            (P0.adj_getVert_succ (by omega)) (P1.adj_getVert_succ (by omega)) hed
        have hwu_j : G.dist w p0.1 = j - idx :=
          dist_getVert_of_walk_length_eq_dist hP0 (by dsimp only [idx]; omega) (by omega)
        have hvjx : G.dist p1.1 x = P1.length - j := by
          rw [G.dist_comm]; exact dist_end_getVert_of_walk_length_eq_dist hP1 (by omega)
        have hux_le : P1.length ≤ R := hP1.symm ▸ hleR x
        have htri1 : G.dist w x ≤ G.dist w p0.1 + G.dist p0.1 x := hconn.dist_triangle
        have htri2 : G.dist p0.1 x ≤ G.dist p0.1 p1.1 + G.dist p1.1 x := hconn.dist_triangle
        omega
    have hrad_le := graphRadius_le_of_forall_dist_le hconn hw_all
    omega

private lemma triangleFree_transmission_lower {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {δ r : ℕ} (hr : 7 ≤ r) (hconn : G.Connected) (htri : G.CliqueFree 3)
    (hmin : G.minDegree = δ) (hrad : graphRadius G = r) :
    ∃ u : V, avgDist G u = proximity G ∧
      2 * (δ : ℝ) * ((r : ℝ) ^ 2 - 7 * (r : ℝ) + 47 / 8) ≤ 4 * (G.transmission u : ℝ) := by
  have hne : Nonempty V := hconn.nonempty
  obtain ⟨u, hu⟩ := exists_avgDist_eq_proximity G
  let R : ℕ := (G.eccent u).toNat
  have hrR : r ≤ R := by
    rw [← hrad]
    exact Nat.cast_le.mp (by
      rw [coe_graphRadius_of_connected hconn, hconn.coe_toNat_eccent]
      exact G.radius_le_eccent)
  obtain ⟨uR, huR'⟩ := hconn.exists_dist_eq_toNat_eccent u
  have huR : G.dist u uR = R := huR'
  obtain ⟨A, hA1, hsum, hcase2⟩ :=
    triangleFree_layer_sum_and_case2 G hconn htri hmin hrad hr hrR u uR huR
      (hconn.dist_le_toNat_eccent u)
  refine ⟨u, hu, ?_⟩
  by_cases hcase : 3 * r - 10 ≤ 2 * R
  · have hnat : δ * (R - 1) ^ 2 ≤ 4 * G.transmission u := by
      have h1 : ∑ i ∈ Finset.Icc 1 (R - 1), (2 * i - 1) * δ ≤
          ∑ i ∈ Finset.Icc 1 (R - 1), (2 * i - 1) * δ * #(A i) :=
        Finset.sum_le_sum fun i hi ↦ Nat.le_mul_of_pos_right _ (hA1 i hi)
      have h2 : ∑ i ∈ Finset.Icc 1 (R - 1), (2 * i - 1) * δ =
          (∑ i ∈ Finset.Icc 1 (R - 1), (2 * i - 1)) * δ := by
        rw [← Finset.sum_mul]
      rw [h2, sum_Icc_two_mul_sub_one, Nat.mul_comm] at h1
      exact h1.trans hsum
    have hreal : (δ : ℝ) * ((R : ℝ) - 1) ^ 2 ≤ 4 * (G.transmission u : ℝ) := by
      have hcast : ((δ * (R - 1) ^ 2 : ℕ) : ℝ) ≤ (4 * G.transmission u : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_pow, real_nat_sub_mul_ge_of_cast (by omega : 1 ≤ R),
        Nat.cast_one] at hcast
      exact hcast
    have hrR_real : 3 * (r : ℝ) - 10 ≤ 2 * (R : ℝ) := by
      have h3r : 10 ≤ 3 * r := by omega
      have hcast : ((3 * r - 10 : ℕ) : ℝ) ≤ ((2 * R : ℕ) : ℝ) := by exact_mod_cast hcase
      rw [real_nat_sub_mul_ge_of_cast h3r, Nat.cast_mul, Nat.cast_mul] at hcast
      norm_num at hcast
      linarith
    have hsq : ((3 * (r : ℝ) - 12) / 2) ^ 2 ≤ ((R : ℝ) - 1) ^ 2 := by
      have hpos : 0 ≤ (3 * (r : ℝ) - 12) / 2 := by
        have : (7 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      nlinarith
    have hδ0 : (0 : ℝ) ≤ (δ : ℝ) := Nat.cast_nonneg δ
    have hpoly : 2 * ((r : ℝ) ^ 2 - 7 * (r : ℝ) + 47 / 8) ≤ ((3 * (r : ℝ) - 12) / 2) ^ 2 := by
      nlinarith [sq_nonneg ((r : ℝ) - 8)]
    calc 2 * (δ : ℝ) * ((r : ℝ) ^ 2 - 7 * (r : ℝ) + 47 / 8)
        = (δ : ℝ) * (2 * ((r : ℝ) ^ 2 - 7 * (r : ℝ) + 47 / 8)) := by ring
      _ ≤ (δ : ℝ) * ((3 * (r : ℝ) - 12) / 2) ^ 2 := mul_le_mul_of_nonneg_left hpoly hδ0
      _ ≤ (δ : ℝ) * ((R : ℝ) - 1) ^ 2 := mul_le_mul_of_nonneg_left hsq hδ0
      _ ≤ 4 * (G.transmission u : ℝ) := hreal
  · push Not at hcase
    have h2R : 2 * R ≤ 3 * r - 11 := by omega
    have hA2 := hcase2 h2R
    let a : ℕ := R - r + 5
    let b : ℕ := 2 * r - R - 6
    have ha1 : 1 ≤ a := by dsimp only [a]; omega
    have ha_sub : a - 1 ≤ b := by dsimp only [a, b]; omega
    have hb_le : b ≤ R - 1 := by dsimp only [b]; omega
    have hsub_Icc : Finset.Icc a b ⊆ Finset.Icc 1 (R - 1) :=
      Finset.Icc_subset_Icc ha1 hb_le
    have hnat : δ * ((R - 1) ^ 2 + (b ^ 2 - (a - 1) ^ 2)) ≤ 4 * G.transmission u := by
      have hterm : ∀ i ∈ Finset.Icc 1 (R - 1),
          (2 * i - 1) * δ + (if i ∈ Finset.Icc a b then (2 * i - 1) * δ else 0) ≤
            (2 * i - 1) * δ * #(A i) := fun i hi ↦ by
        split_ifs with hij
        · have h2 := hA2 i hij
          calc (2 * i - 1) * δ + (2 * i - 1) * δ
              = (2 * i - 1) * δ * 2 := by ring
            _ ≤ (2 * i - 1) * δ * #(A i) := Nat.mul_le_mul_left _ h2
        · simpa using Nat.le_mul_of_pos_right ((2 * i - 1) * δ) (hA1 i hi)
      have hsum1 : ∑ i ∈ Finset.Icc 1 (R - 1), (2 * i - 1) * δ = (R - 1) ^ 2 * δ := by
        rw [← Finset.sum_mul, sum_Icc_two_mul_sub_one]
      have hsum2 : ∑ i ∈ Finset.Icc 1 (R - 1),
          (if i ∈ Finset.Icc a b then (2 * i - 1) * δ else 0) =
          (b ^ 2 - (a - 1) ^ 2) * δ := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub_Icc, ← Finset.sum_mul,
          sum_Icc_two_mul_sub_one_interval ha1 ha_sub]
      have hcomb := (Finset.sum_le_sum hterm).trans hsum
      rw [Finset.sum_add_distrib, hsum1, hsum2, ← Nat.add_mul, Nat.mul_comm] at hcomb
      exact hcomb
    have hreal : (δ : ℝ) * (((R : ℝ) - 1) ^ 2 +
        ((2 * (r : ℝ) - (R : ℝ) - 6) ^ 2 - ((R : ℝ) - (r : ℝ) + 4) ^ 2)) ≤
        4 * (G.transmission u : ℝ) := by
      have hcast : ((δ * ((R - 1) ^ 2 + (b ^ 2 - (a - 1) ^ 2)) : ℕ) : ℝ) ≤
          (4 * G.transmission u : ℝ) := by exact_mod_cast hnat
      have hpow_le : (a - 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left ha_sub 2
      have ha_eq : a - 1 = R - r + 4 := by dsimp only [a]; omega
      have ha_cast : ((a - 1 : ℕ) : ℝ) = (R : ℝ) - (r : ℝ) + 4 := by
        rw [ha_eq, Nat.cast_add, real_nat_sub_mul_ge_of_cast hrR]
        norm_num
      have hb_cast : (b : ℝ) = 2 * (r : ℝ) - (R : ℝ) - 6 := by
        dsimp only [b]
        have h1 : R ≤ 2 * r := by omega
        have h2 : 6 ≤ 2 * r - R := by omega
        rw [real_nat_sub_mul_ge_of_cast h2, real_nat_sub_mul_ge_of_cast h1, Nat.cast_mul]
        norm_num
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow,
        Nat.cast_pow, real_nat_sub_mul_ge_of_cast (by omega : 1 ≤ R), Nat.cast_one,
        ha_cast, hb_cast] at hcast
      exact hcast
    have hid : ((R : ℝ) - 1) ^ 2 +
        ((2 * (r : ℝ) - (R : ℝ) - 6) ^ 2 - ((R : ℝ) - (r : ℝ) + 4) ^ 2) =
        ((R : ℝ) - (r : ℝ) + 1) ^ 2 + 2 * (r : ℝ) ^ 2 - 14 * (r : ℝ) + 20 := by
      ring
    have hRr_real : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrR
    have hsq1 : (1 : ℝ) ≤ ((R : ℝ) - (r : ℝ) + 1) ^ 2 := by nlinarith
    have hδ0 : (0 : ℝ) ≤ (δ : ℝ) := Nat.cast_nonneg δ
    have hpoly : 2 * ((r : ℝ) ^ 2 - 7 * (r : ℝ) + 47 / 8) ≤
        ((R : ℝ) - (r : ℝ) + 1) ^ 2 + 2 * (r : ℝ) ^ 2 - 14 * (r : ℝ) + 20 := by
      linarith
    rw [hid] at hreal
    calc 2 * (δ : ℝ) * ((r : ℝ) ^ 2 - 7 * (r : ℝ) + 47 / 8)
        = (δ : ℝ) * (2 * ((r : ℝ) ^ 2 - 7 * (r : ℝ) + 47 / 8)) := by ring
      _ ≤ (δ : ℝ) * (((R : ℝ) - (r : ℝ) + 1) ^ 2 + 2 * (r : ℝ) ^ 2 - 14 * (r : ℝ) + 20) :=
          mul_le_mul_of_nonneg_left hpoly hδ0
      _ ≤ 4 * (G.transmission u : ℝ) := hreal

/-- Lower bound on the proximity of a connected triangle-free graph of order $n \ge 6$, minimum
degree $\delta \ge 3$, and radius $r \ge 1$:
$\pi(G) \ge \frac{\delta}{2(n - 1)} \left( r^2 - 7r + \frac{47}{8} \right)$. -/
theorem proximity_ge_of_cliqueFree_three_radius
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n δ r : ℕ} (hδ : 3 ≤ δ) (hr : 1 ≤ r) (hn : 6 ≤ n)
    (hconn : G.Connected) (htri : G.CliqueFree 3)
    (hcard : Fintype.card V = n) (hmin : G.minDegree = δ) (hrad : graphRadius G = r) :
    ((δ : ℝ) / (2 * ((n : ℝ) - 1))) * ((r : ℝ) ^ 2 - 7 * (r : ℝ) + 47 / 8) ≤ proximity G := by
  have hn_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rcases le_or_gt 7 r with hr7 | hr6
  · obtain ⟨u, hu, htr⟩ := triangleFree_transmission_lower G hr7 hconn htri hmin hrad
    rw [← hu, avgDist_def, hcard]
    rw [le_div_iff₀ hn_pos]
    have htr' : ((δ : ℝ) / 2) * ((r : ℝ) ^ 2 - 7 * (r : ℝ) + 47 / 8) ≤
        (G.transmission u : ℝ) := by linarith
    calc ((δ : ℝ) / (2 * ((n : ℝ) - 1))) * ((r : ℝ) ^ 2 - 7 * (r : ℝ) + 47 / 8) * ((n : ℝ) - 1)
        = ((δ : ℝ) / 2) * ((r : ℝ) ^ 2 - 7 * (r : ℝ) + 47 / 8) := by field_simp [hn_pos.ne']
      _ ≤ (G.transmission u : ℝ) := htr'
  · have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
    have hquad_neg : (r : ℝ) ^ 2 - 7 * (r : ℝ) + 47 / 8 ≤ 0 := by
      rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hcoeff_nonneg : 0 ≤ (δ : ℝ) / (2 * ((n : ℝ) - 1)) := by positivity
    have hle0 : ((δ : ℝ) / (2 * ((n : ℝ) - 1))) *
        ((r : ℝ) ^ 2 - 7 * (r : ℝ) + 47 / 8) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoeff_nonneg hquad_neg
    exact hle0.trans (proximity_nonneg G)

/-- Upper bound on the difference between radius and proximity for a connected triangle-free graph
of order $n \ge 6$ and minimum degree $\delta \ge 3$:
$\mathrm{rad}(G) - \pi(G) \le \frac{n - 1}{2\delta} + \frac{11}{2}$. -/
theorem radius_sub_proximity_le_of_cliqueFree_three
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n δ : ℕ} (hδ : 3 ≤ δ) (hn : 6 ≤ n) (hconn : G.Connected) (htri : G.CliqueFree 3)
    (hcard : Fintype.card V = n) (hmin : G.minDegree = δ) :
    (graphRadius G : ℝ) - proximity G ≤ ((n : ℝ) - 1) / (2 * (δ : ℝ)) + 11 / 2 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let r : ℕ := graphRadius G
  have hr : 1 ≤ r := one_le_graphRadius_of_connected hconn
  have hpi := proximity_ge_of_cliqueFree_three_radius G hδ hr hn hconn htri hcard hmin rfl
  have h2δ_le : 2 * δ ≤ n := by
    have := card_le_of_cliqueFree_three_minDegree G htri
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by
    have : (3 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
    linarith
  let a : ℝ := (δ : ℝ) / (2 * ((n : ℝ) - 1))
  have ha_pos : 0 < a := by positivity
  have hsq : 0 ≤ a * (((r : ℝ) - 7 / 2) - 1 / (2 * a)) ^ 2 := by positivity
  have hid1 : ((n : ℝ) - 1) / (2 * (δ : ℝ)) + 7 / 2 + 51 * (δ : ℝ) / (16 * ((n : ℝ) - 1)) -
      ((r : ℝ) - a * ((r : ℝ) ^ 2 - 7 * (r : ℝ) + 47 / 8)) =
      a * (((r : ℝ) - 7 / 2) - 1 / (2 * a)) ^ 2 := by
    dsimp only [a]
    field_simp [hn_pos.ne', hδ_pos.ne']
    ring
  have hbound1 : (r : ℝ) - proximity G ≤
      ((n : ℝ) - 1) / (2 * (δ : ℝ)) + 7 / 2 + 51 * (δ : ℝ) / (16 * ((n : ℝ) - 1)) := by
    linarith
  have hδn : (δ : ℝ) ≤ (n : ℝ) / 2 := by
    have : (2 : ℝ) * (δ : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2δ_le
    linarith
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have htail : 51 * (δ : ℝ) / (16 * ((n : ℝ) - 1)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end TriangleFree

/-! ### 3. $C_4$-Free Radius and Proximity Bounds -/

section CycleFourFree

private lemma cycleFour_free_layer_sum_and_case2 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {δ r R : ℕ} (hconn : G.Connected)
    (hc4 : (SimpleGraph.cycleGraph 4).Free G) (hmin : G.minDegree = δ) (hrad : graphRadius G = r)
    (hr : 5 ≤ r) (hrR : r ≤ R) (u uR : V) (huR : G.dist u uR = R)
    (hleR : ∀ v : V, G.dist u v ≤ R) :
    ∃ A : ℕ → Finset V,
      (∀ i ∈ Finset.Icc 2 R, 1 ≤ #(A i)) ∧
      ∑ i ∈ Finset.Icc 2 R, (i - 2) * (δ ^ 2 - 2 * (δ / 2) + 1) * #(A i) ≤
        5 * G.transmission u ∧
      (2 * R ≤ 3 * r - 10 →
        ∀ j ∈ Finset.Icc (R - r + 5) (2 * r - R - 5), 2 ≤ #(A j)) := by
  classical
  let M : ℕ := δ ^ 2 - 2 * (δ / 2) + 1
  let L : ℕ → Finset V := fun i ↦ Finset.univ.filter fun x ↦ G.dist u x = i
  have hL_ne : ∀ i ∈ Finset.Icc 2 R, (L i).Nonempty := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    obtain ⟨P, hP⟩ := hconn.exists_walk_length_eq_dist u uR
    have hPlen : P.length = R := hP.trans huR
    exact ⟨P.getVert i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, dist_start_getVert_of_walk_length_eq_dist hP (by omega)⟩⟩
  let P : V → V → Prop := fun x y ↦ 5 ≤ G.dist x y
  have hPsym : ∀ x y, P x y → P y x := fun x y h ↦ by simpa only [P, G.dist_comm] using h
  have hPnot : ∀ x : V, ¬ P x x := fun x h ↦ by
    have hx : G.dist x x = 0 := G.dist_self
    dsimp only [P] at h
    omega
  have hex : ∀ i : ℕ, ∃ A : Finset V,
      (i ∈ Finset.Icc 2 R →
        A ⊆ L i ∧ 1 ≤ #A ∧ (A : Set V).Pairwise P ∧
        (¬ 2 ≤ #A → ∀ x ∈ L i, ∀ y ∈ L i, ¬ P x y)) := fun i ↦ by
    by_cases hi : i ∈ Finset.Icc 2 R
    · obtain ⟨A, hsub, h1, hpw, hmax⟩ := exists_max_pairwise_subset (L i) (hL_ne i hi) P hPsym hPnot
      exact ⟨A, fun _ ↦ ⟨hsub, h1, hpw, hmax⟩⟩
    · exact ⟨∅, fun h ↦ (hi h).elim⟩
  choose A hA using hex
  let Ball : V → Finset V := fun x ↦ (G.metricBall x 2).toFinset
  let B : ℕ → Finset V := fun i ↦ (A i).biUnion Ball
  have hB_lower : ∀ i ∈ Finset.Icc 2 R, (i - 2) * M * #(A i) ≤ totalDistOn G u (B i) :=
      fun i hi ↦ by
    obtain ⟨hsub, -, hpw, -⟩ := hA i hi
    have hdisj : ((A i : Finset V) : Set V).PairwiseDisjoint Ball := fun x hx y hy hne ↦ by
      change Disjoint (Ball x) (Ball y)
      rw [← Finset.disjoint_coe]
      dsimp only [Ball]
      rw [Set.coe_toFinset, Set.coe_toFinset]
      exact disjoint_metricBall_two_of_dist_ge_five hconn (hpw hx hy hne)
    rw [totalDistOn_def, Finset.sum_biUnion hdisj]
    have hterm : ∀ x ∈ A i, (i - 2) * M ≤ totalDistOn G u (Ball x) := fun x hx ↦ by
      have hxL := (Finset.mem_filter.mp (hsub hx)).2
      have hcard_ball : M ≤ #(Ball x) := by
        dsimp only [Ball, M]
        rw [← Set.ncard_eq_toFinset_card']
        exact ncard_metricBall_two_ge_of_cycleFour_free_le G hc4 hmin.ge x
      have hdist_ball : ∀ v ∈ Ball x, i - 2 ≤ G.dist u v := fun v hv ↦ by
        have hv' : G.edist x v ≤ 2 := by
          rw [Set.mem_toFinset, SimpleGraph.mem_metricBall_iff] at hv
          exact hv
        have hv_nat : G.dist x v ≤ 2 := by
          rw [← (hconn x v).coe_dist_eq_edist] at hv'
          exact Nat.cast_le.mp hv'
        have htri_ux : G.dist u x ≤ G.dist u v + G.dist v x := hconn.dist_triangle
        rw [G.dist_comm (u := v) (v := x)] at htri_ux
        omega
      rw [totalDistOn_def]
      calc (i - 2) * M
          ≤ (i - 2) * #(Ball x) := Nat.mul_le_mul_left _ hcard_ball
        _ = ∑ _v ∈ Ball x, (i - 2) := by simp [Nat.mul_comm]
        _ ≤ ∑ v ∈ Ball x, G.dist u v := Finset.sum_le_sum hdist_ball
    have hsum_const : (i - 2) * M * #(A i) = ∑ _x ∈ A i, (i - 2) * M := by simp [Nat.mul_comm]
    calc (i - 2) * M * #(A i)
        = ∑ _x ∈ A i, (i - 2) * M := hsum_const
      _ ≤ ∑ x ∈ A i, totalDistOn G u (Ball x) := Finset.sum_le_sum hterm
      _ = ∑ x ∈ A i, ∑ v ∈ Ball x, G.dist u v :=
          Finset.sum_congr rfl fun x _ ↦ totalDistOn_def G u (Ball x)
  have hfiber : ∀ v : V, #((Finset.Icc 2 R).filter fun i ↦ v ∈ B i) ≤ 5 := fun v ↦ by
    let k : ℕ := G.dist u v
    have hmap : ((Finset.Icc 2 R).filter fun i ↦ v ∈ B i).image (· + 2) ⊆
        Finset.Icc k (k + 4) := by
      intro m hm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_filter] at hi
      obtain ⟨hsub, -, -, -⟩ := hA i hi.1
      obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.mp hi.2
      have hxL := (Finset.mem_filter.mp (hsub hx)).2
      have hv_ed : G.edist x v ≤ 2 := by
        rw [Set.mem_toFinset, SimpleGraph.mem_metricBall_iff] at hvx
        exact hvx
      have hv_nat : G.dist x v ≤ 2 := by
        rw [← (hconn x v).coe_dist_eq_edist] at hv_ed
        exact Nat.cast_le.mp hv_ed
      have htri1 : G.dist u x ≤ G.dist u v + G.dist v x := hconn.dist_triangle
      have htri2 : G.dist u v ≤ G.dist u x + G.dist x v := hconn.dist_triangle
      rw [G.dist_comm (u := v) (v := x)] at htri1
      rw [Finset.mem_Icc]
      omega
    have hcard_eq : #(((Finset.Icc 2 R).filter fun i ↦ v ∈ B i).image (· + 2)) =
        #((Finset.Icc 2 R).filter fun i ↦ v ∈ B i) :=
      Finset.card_image_of_injective _ fun a b hab ↦ by omega
    calc #((Finset.Icc 2 R).filter fun i ↦ v ∈ B i)
        = #(((Finset.Icc 2 R).filter fun i ↦ v ∈ B i).image (· + 2)) := hcard_eq.symm
      _ ≤ #(Finset.Icc k (k + 4)) := Finset.card_le_card hmap
      _ = 5 := by rw [Nat.card_Icc]; omega
  have hsum_trans := sum_totalDistOn_le_mul_transmission G u (Finset.Icc 2 R) B 5 fun v ↦ by
    have hcoe : (((Finset.Icc 2 R).filter fun i ↦ v ∈ B i : Finset ℕ) : Set ℕ) =
        {i ∈ (Finset.Icc 2 R : Set ℕ) | v ∈ B i} := by ext i; simp
    rw [← hcoe, Set.ncard_coe_finset]
    exact hfiber v
  refine ⟨A, fun i hi ↦ (hA i hi).2.1, ?_, ?_⟩
  · exact (Finset.sum_le_sum hB_lower).trans hsum_trans
  · intro hcase2 j hj
    rw [Finset.mem_Icc] at hj
    have hj_mem : j ∈ Finset.Icc 2 R := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    by_contra hlt
    have hnotP := (hA j hj_mem).2.2.2 hlt
    obtain ⟨P0, hP0⟩ := hconn.exists_walk_length_eq_dist u uR
    have hP0len : P0.length = R := hP0.trans huR
    let idx : ℕ := R - r + 5
    have hidx_le : idx ≤ P0.length := by dsimp only [idx]; omega
    let w : V := P0.getVert idx
    have hw_all : ∀ x : V, G.dist w x ≤ r - 1 := fun x ↦ by
      rcases lt_or_ge (G.dist u x) j with hux | hux
      · have hwu : G.dist w u = idx := by
          rw [G.dist_comm]; exact dist_start_getVert_of_walk_length_eq_dist hP0 hidx_le
        have htri_wx : G.dist w x ≤ G.dist w u + G.dist u x := hconn.dist_triangle
        omega
      · obtain ⟨P1, hP1⟩ := hconn.exists_walk_length_eq_dist u x
        let u_j : V := P0.getVert j
        let v_j : V := P1.getVert j
        have hujL : u_j ∈ L j := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, dist_start_getVert_of_walk_length_eq_dist hP0 (by omega)⟩
        have hvjL : v_j ∈ L j := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, dist_start_getVert_of_walk_length_eq_dist hP1 (by omega)⟩
        have hdist4 : G.dist u_j v_j ≤ 4 := by
          have h := hnotP u_j hujL v_j hvjL
          dsimp only [P] at h
          omega
        have hwu_j : G.dist w u_j = j - idx :=
          dist_getVert_of_walk_length_eq_dist hP0 (by dsimp only [idx]; omega) (by omega)
        have hvjx : G.dist v_j x = P1.length - j := by
          rw [G.dist_comm]; exact dist_end_getVert_of_walk_length_eq_dist hP1 (by omega)
        have hux_le : P1.length ≤ R := hP1.symm ▸ hleR x
        have htri1 : G.dist w x ≤ G.dist w u_j + G.dist u_j x := hconn.dist_triangle
        have htri2 : G.dist u_j x ≤ G.dist u_j v_j + G.dist v_j x := hconn.dist_triangle
        omega
    have hrad_le := graphRadius_le_of_forall_dist_le hconn hw_all
    omega

private lemma cycleFour_free_transmission_lower {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {δ r : ℕ} (hr : 5 ≤ r) (hconn : G.Connected)
    (hc4 : (SimpleGraph.cycleGraph 4).Free G) (hmin : G.minDegree = δ) (hrad : graphRadius G = r) :
    ∃ u : V, avgDist G u = proximity G ∧
      (((δ : ℝ) ^ 2 - 2 * ((δ / 2 : ℕ) : ℝ) + 1) * ((r : ℝ) - 4) ^ 2) ≤
        5 * (G.transmission u : ℝ) := by
  have hne : Nonempty V := hconn.nonempty
  obtain ⟨u, hu⟩ := exists_avgDist_eq_proximity G
  let M : ℕ := δ ^ 2 - 2 * (δ / 2) + 1
  have hdiv_le : 2 * (δ / 2) ≤ δ ^ 2 := by
    have := Nat.mul_div_le δ 2
    have : δ ≤ δ ^ 2 := by rw [sq]; exact Nat.le_mul_self δ
    omega
  have hM_cast : (M : ℝ) = (δ : ℝ) ^ 2 - 2 * ((δ / 2 : ℕ) : ℝ) + 1 := by
    dsimp only [M]
    rw [Nat.cast_add, Nat.cast_sub hdiv_le]
    push_cast
    rfl
  let R : ℕ := (G.eccent u).toNat
  have hrR : r ≤ R := by
    rw [← hrad]
    exact Nat.cast_le.mp (by
      rw [coe_graphRadius_of_connected hconn, hconn.coe_toNat_eccent]
      exact G.radius_le_eccent)
  obtain ⟨uR, huR'⟩ := hconn.exists_dist_eq_toNat_eccent u
  have huR : G.dist u uR = R := huR'
  obtain ⟨A, hA1, hsum, hcase2⟩ :=
    cycleFour_free_layer_sum_and_case2 G hconn hc4 hmin hrad hr hrR u uR huR
      (hconn.dist_le_toNat_eccent u)
  refine ⟨u, hu, ?_⟩
  rw [← hM_cast]
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  by_cases hcase : 3 * r - 9 ≤ 2 * R
  · have hnat : M * ((R - 2) * (R - 1)) ≤ 10 * G.transmission u := by
      have h1 : ∑ i ∈ Finset.Icc 2 R, (i - 2) * M ≤
          ∑ i ∈ Finset.Icc 2 R, (i - 2) * M * #(A i) :=
        Finset.sum_le_sum fun i hi ↦ Nat.le_mul_of_pos_right _ (hA1 i hi)
      have h2 : 2 * ∑ i ∈ Finset.Icc 2 R, (i - 2) * M = (R - 2) * (R - 1) * M := by
        rw [← Finset.sum_mul, ← mul_assoc, two_mul_sum_Icc_sub_two]
      have h3 : (R - 2) * (R - 1) * M ≤ 10 * G.transmission u := by
        calc (R - 2) * (R - 1) * M
            = 2 * ∑ i ∈ Finset.Icc 2 R, (i - 2) * M := h2.symm
          _ ≤ 2 * ∑ i ∈ Finset.Icc 2 R, (i - 2) * M * #(A i) := Nat.mul_le_mul_left 2 h1
          _ ≤ 2 * (5 * G.transmission u) := Nat.mul_le_mul_left 2 hsum
          _ = 10 * G.transmission u := by ring
      rwa [Nat.mul_comm] at h3
    have hreal : (M : ℝ) * (((R : ℝ) - 2) * ((R : ℝ) - 1)) ≤ 10 * (G.transmission u : ℝ) := by
      have hcast : (M : ℝ) * (((R - 2) * (R - 1) : ℕ) : ℝ) ≤ 10 * (G.transmission u : ℝ) := by
        calc (M : ℝ) * (((R - 2) * (R - 1) : ℕ) : ℝ)
            = ((M * ((R - 2) * (R - 1)) : ℕ) : ℝ) := by rw [← Nat.cast_mul]
          _ ≤ ((10 * G.transmission u : ℕ) : ℝ) := by exact_mod_cast hnat
          _ = 10 * (G.transmission u : ℝ) := by rw [Nat.cast_mul]; norm_num
      rw [Nat.cast_mul, real_nat_sub_mul_ge_of_cast (by omega : 2 ≤ R),
        real_nat_sub_mul_ge_of_cast (by omega : 1 ≤ R)] at hcast
      norm_num at hcast
      exact hcast
    have hrR_real : 3 * (r : ℝ) - 9 ≤ 2 * (R : ℝ) := by
      have hcast : ((3 * r - 9 : ℕ) : ℝ) ≤ ((2 * R : ℕ) : ℝ) := by exact_mod_cast hcase
      rw [real_nat_sub_mul_ge_of_cast (by omega : 9 ≤ 3 * r), Nat.cast_mul, Nat.cast_mul] at hcast
      norm_num at hcast
      linarith
    have hr5_real : (5 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hmul_R : (9 * (r : ℝ) ^ 2 - 72 * (r : ℝ) + 143) / 4 ≤ ((R : ℝ) - 2) * ((R : ℝ) - 1) := by
      have h1 : (3 * (r : ℝ) - 13) / 2 ≤ (R : ℝ) - 2 := by linarith
      have h2 : (3 * (r : ℝ) - 11) / 2 ≤ (R : ℝ) - 1 := by linarith
      have hpos1 : 0 ≤ (3 * (r : ℝ) - 13) / 2 := by linarith
      have hpos2 : 0 ≤ (3 * (r : ℝ) - 11) / 2 := by linarith
      have hprod : ((3 * (r : ℝ) - 13) / 2) * ((3 * (r : ℝ) - 11) / 2) ≤
          ((R : ℝ) - 2) * ((R : ℝ) - 1) := mul_le_mul h1 h2 hpos2 (hpos1.trans h1)
      linarith
    have hpoly : 2 * ((r : ℝ) - 4) ^ 2 ≤ ((R : ℝ) - 2) * ((R : ℝ) - 1) := by
      have hdiff : (9 * (r : ℝ) ^ 2 - 72 * (r : ℝ) + 143) / 4 - 2 * ((r : ℝ) - 4) ^ 2 =
          ((r : ℝ) - 3) * ((r : ℝ) - 5) / 4 := by ring
      have hnonneg : 0 ≤ ((r : ℝ) - 3) * ((r : ℝ) - 5) / 4 := by nlinarith
      linarith
    have h10 : 2 * ((M : ℝ) * ((r : ℝ) - 4) ^ 2) ≤ 2 * (5 * (G.transmission u : ℝ)) := by
      calc 2 * ((M : ℝ) * ((r : ℝ) - 4) ^ 2)
          = (M : ℝ) * (2 * ((r : ℝ) - 4) ^ 2) := by ring
        _ ≤ (M : ℝ) * (((R : ℝ) - 2) * ((R : ℝ) - 1)) := mul_le_mul_of_nonneg_left hpoly hM0
        _ ≤ 10 * (G.transmission u : ℝ) := hreal
        _ = 2 * (5 * (G.transmission u : ℝ)) := by ring
    linarith
  · push Not at hcase
    have h2R : 2 * R ≤ 3 * r - 10 := by omega
    have hA2 := hcase2 h2R
    let a : ℕ := R - r + 5
    let b : ℕ := 2 * r - R - 5
    have ha2 : 2 ≤ a := by dsimp only [a]; omega
    have ha_sub : a - 1 ≤ b := by dsimp only [a, b]; omega
    have hb_le : b ≤ R := by dsimp only [b]; omega
    have hsub_Icc : Finset.Icc a b ⊆ Finset.Icc 2 R := Finset.Icc_subset_Icc ha2 hb_le
    have hnat : M * ((R - 2) * (R - 1) + ((b - 2) * (b - 1) - (a - 3) * (a - 2))) ≤
        10 * G.transmission u := by
      have hterm : ∀ i ∈ Finset.Icc 2 R,
          (i - 2) * M + (if i ∈ Finset.Icc a b then (i - 2) * M else 0) ≤
            (i - 2) * M * #(A i) := fun i hi ↦ by
        split_ifs with hij
        · have h2 := hA2 i hij
          calc (i - 2) * M + (i - 2) * M = (i - 2) * M * 2 := by ring
            _ ≤ (i - 2) * M * #(A i) := Nat.mul_le_mul_left _ h2
        · simpa using Nat.le_mul_of_pos_right ((i - 2) * M) (hA1 i hi)
      have hcomb : 2 * ∑ i ∈ Finset.Icc 2 R,
            ((i - 2) * M + (if i ∈ Finset.Icc a b then (i - 2) * M else 0)) ≤
          2 * (5 * G.transmission u) :=
        Nat.mul_le_mul_left 2 ((Finset.sum_le_sum hterm).trans hsum)
      have hsum1 : 2 * ∑ i ∈ Finset.Icc 2 R, (i - 2) * M = (R - 2) * (R - 1) * M := by
        rw [← Finset.sum_mul, ← mul_assoc, two_mul_sum_Icc_sub_two]
      have hsum2 : 2 * ∑ i ∈ Finset.Icc 2 R, (if i ∈ Finset.Icc a b then (i - 2) * M else 0) =
          ((b - 2) * (b - 1) - (a - 3) * (a - 2)) * M := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub_Icc, ← Finset.sum_mul,
          ← mul_assoc, two_mul_sum_Icc_sub_two_interval ha2 ha_sub]
      rw [Finset.sum_add_distrib, mul_add, hsum1, hsum2, ← Nat.add_mul, Nat.mul_comm] at hcomb
      omega
    have hprod_le : (a - 3) * (a - 2) ≤ (b - 2) * (b - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hreal : (M : ℝ) * (((R : ℝ) - 2) * ((R : ℝ) - 1) +
        (((2 * (r : ℝ) - (R : ℝ) - 7) * (2 * (r : ℝ) - (R : ℝ) - 6)) -
          ((R : ℝ) - (r : ℝ) + 2) * ((R : ℝ) - (r : ℝ) + 3))) ≤
        10 * (G.transmission u : ℝ) := by
      have hcast : (M : ℝ) * (((R - 2) * (R - 1) + ((b - 2) * (b - 1) - (a - 3) * (a - 2)) : ℕ) :
          ℝ) ≤ 10 * (G.transmission u : ℝ) := by
        calc (M : ℝ) * (((R - 2) * (R - 1) +
              ((b - 2) * (b - 1) - (a - 3) * (a - 2)) : ℕ) : ℝ)
            = ((M * ((R - 2) * (R - 1) + ((b - 2) * (b - 1) - (a - 3) * (a - 2))) : ℕ) : ℝ) := by
              rw [← Nat.cast_mul]
          _ ≤ ((10 * G.transmission u : ℕ) : ℝ) := by exact_mod_cast hnat
          _ = 10 * (G.transmission u : ℝ) := by rw [Nat.cast_mul]; norm_num
      have ha3_eq : a - 3 = R - r + 2 := by dsimp only [a]; omega
      have ha2_eq : a - 2 = R - r + 3 := by dsimp only [a]; omega
      have hb2_eq : b - 2 = 2 * r - R - 7 := by dsimp only [b]; omega
      have hb1_eq : b - 1 = 2 * r - R - 6 := by dsimp only [b]; omega
      have ha3 : ((a - 3 : ℕ) : ℝ) = (R : ℝ) - (r : ℝ) + 2 := by
        rw [ha3_eq, Nat.cast_add, real_nat_sub_mul_ge_of_cast hrR]; norm_num
      have ha2' : ((a - 2 : ℕ) : ℝ) = (R : ℝ) - (r : ℝ) + 3 := by
        rw [ha2_eq, Nat.cast_add, real_nat_sub_mul_ge_of_cast hrR]; norm_num
      have hb2 : ((b - 2 : ℕ) : ℝ) = 2 * (r : ℝ) - (R : ℝ) - 7 := by
        have h1 : R ≤ 2 * r := by omega
        have h2 : 7 ≤ 2 * r - R := by omega
        rw [hb2_eq, real_nat_sub_mul_ge_of_cast h2, real_nat_sub_mul_ge_of_cast h1, Nat.cast_mul]
        norm_num
      have hb1 : ((b - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - (R : ℝ) - 6 := by
        have h1 : R ≤ 2 * r := by omega
        have h2 : 6 ≤ 2 * r - R := by omega
        rw [hb1_eq, real_nat_sub_mul_ge_of_cast h2, real_nat_sub_mul_ge_of_cast h1, Nat.cast_mul]
        norm_num
      have hfactor : (((R - 2) * (R - 1) + ((b - 2) * (b - 1) - (a - 3) * (a - 2)) : ℕ) : ℝ) =
          ((R : ℝ) - 2) * ((R : ℝ) - 1) +
            (((2 * (r : ℝ) - (R : ℝ) - 7) * (2 * (r : ℝ) - (R : ℝ) - 6)) -
              ((R : ℝ) - (r : ℝ) + 2) * ((R : ℝ) - (r : ℝ) + 3)) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hprod_le, Nat.cast_mul, Nat.cast_mul,
          real_nat_sub_mul_ge_of_cast (by omega : 2 ≤ R),
          real_nat_sub_mul_ge_of_cast (by omega : 1 ≤ R), ha3, ha2', hb2, hb1]
        norm_num
      rwa [hfactor] at hcast
    have hid : ((R : ℝ) - 2) * ((R : ℝ) - 1) +
        ((2 * (r : ℝ) - (R : ℝ) - 7) * (2 * (r : ℝ) - (R : ℝ) - 6) -
          ((R : ℝ) - (r : ℝ) + 2) * ((R : ℝ) - (r : ℝ) + 3)) =
        ((R : ℝ) - (r : ℝ)) ^ 2 + 5 * ((R : ℝ) - (r : ℝ)) + 2 * ((r : ℝ) - 4) ^ 2 + 6 := by
      ring
    have hRr_real : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrR
    have hpoly : 2 * ((r : ℝ) - 4) ^ 2 ≤
        ((R : ℝ) - (r : ℝ)) ^ 2 + 5 * ((R : ℝ) - (r : ℝ)) + 2 * ((r : ℝ) - 4) ^ 2 + 6 := by
      nlinarith [sq_nonneg ((R : ℝ) - (r : ℝ))]
    rw [hid] at hreal
    have h10 : 2 * ((M : ℝ) * ((r : ℝ) - 4) ^ 2) ≤ 2 * (5 * (G.transmission u : ℝ)) := by
      calc 2 * ((M : ℝ) * ((r : ℝ) - 4) ^ 2)
          = (M : ℝ) * (2 * ((r : ℝ) - 4) ^ 2) := by ring
        _ ≤ (M : ℝ) * (((R : ℝ) - (r : ℝ)) ^ 2 + 5 * ((R : ℝ) - (r : ℝ)) +
            2 * ((r : ℝ) - 4) ^ 2 + 6) := mul_le_mul_of_nonneg_left hpoly hM0
        _ ≤ 10 * (G.transmission u : ℝ) := hreal
        _ = 2 * (5 * (G.transmission u : ℝ)) := by ring
    linarith

private lemma not_graphRadius_eq_one_of_cycleFour_free {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n δ : ℕ} (hδ : 3 ≤ δ) (hn : 2 ≤ n) (hconn : G.Connected)
    (hc4 : (SimpleGraph.cycleGraph 4).Free G) (hcard : Fintype.card V = n)
    (hmin : G.minDegree = δ) : graphRadius G ≠ 1 := by
  classical
  intro hrad
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c, -, hc⟩ := exists_mem_center_eccent_eq_graphRadius hconn
  rw [hrad, Nat.cast_one, G.eccent_eq_one_iff] at hc
  obtain ⟨v, hvc⟩ := exists_ne c
  have hdeg : 3 ≤ #(G.neighborFinset v) := by
    rw [G.card_neighborFinset_eq_degree]
    exact hδ.trans (hmin ▸ G.minDegree_le_degree v)
  have hcard_erase : 2 ≤ #(G.neighborFinset v \ {c}) := by
    have := Finset.card_sdiff_add_card_inter (G.neighborFinset v) ({c} : Finset V)
    have hinter : #(G.neighborFinset v ∩ ({c} : Finset V)) ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hwne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < #(G.neighborFinset v \ {c}))
  rw [Finset.mem_sdiff, Finset.mem_singleton, G.mem_neighborFinset] at hw₁ hw₂
  have hcw₁ : G.Adj c w₁ := hc w₁ (Ne.symm hw₁.2)
  have hcw₂ : G.Adj c w₂ := hc w₂ (Ne.symm hw₂.2)
  let f : Fin 4 → V := ![c, w₁, v, w₂]
  have hadj : ∀ {a b : Fin 4}, (SimpleGraph.cycleGraph 4).Adj a b → G.Adj (f a) (f b) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [f]
    exacts [absurd hab (by decide), hcw₁, absurd hab (by decide), hcw₂,
      hcw₁.symm, absurd hab (by decide), hw₁.1.symm, absurd hab (by decide),
      absurd hab (by decide), hw₁.1, absurd hab (by decide), hw₂.1,
      hcw₂.symm, absurd hab (by decide), hw₂.1.symm, absurd hab (by decide)]
  have hinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [f] at hab
    exacts [rfl, absurd hab hcw₁.ne, absurd hab hvc.symm, absurd hab hcw₂.ne,
      absurd hab hcw₁.ne.symm, rfl, absurd hab hw₁.1.ne.symm, absurd hab hwne,
      absurd hab hvc, absurd hab hw₁.1.ne, rfl, absurd hab hw₂.1.ne,
      absurd hab hcw₂.ne.symm, absurd hab hwne.symm, absurd hab hw₂.1.ne.symm, rfl]
  exact hc4 ⟨⟨⟨f, hadj⟩, hinj⟩⟩

/-- Lower bound on the proximity of a connected $C_4$-free graph of order $n \ge 16$, minimum
degree $\delta \ge 3$, and radius $r$:
$\pi(G) \ge \frac{\delta^2 - 2\lfloor\delta/2\rfloor + 1}{5(n - 1)}
\left( r^2 - 8r + \frac{127}{8} \right)$. -/
theorem proximity_ge_of_cycleFour_free_radius
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n δ r : ℕ} (hδ : 3 ≤ δ) (hn : 16 ≤ n) (hconn : G.Connected)
    (hc4 : (SimpleGraph.cycleGraph 4).Free G)
    (hcard : Fintype.card V = n) (hmin : G.minDegree = δ) (hrad : graphRadius G = r) :
    (((δ : ℝ) ^ 2 - 2 * ((δ / 2 : ℕ) : ℝ) + 1) / (5 * ((n : ℝ) - 1))) *
      ((r : ℝ) ^ 2 - 8 * (r : ℝ) + 127 / 8) ≤ proximity G := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hr1 : 1 ≤ r := hrad ▸ one_le_graphRadius_of_connected hconn
  have hr_ne1 : r ≠ 1 := hrad ▸ not_graphRadius_eq_one_of_cycleFour_free G hδ (by omega) hconn hc4
    hcard hmin
  let M : ℝ := (δ : ℝ) ^ 2 - 2 * ((δ / 2 : ℕ) : ℝ) + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hM_le_n : M ≤ (n : ℝ) := by
    obtain ⟨v₀⟩ := hconn.nonempty
    have hball := ncard_metricBall_two_ge_of_cycleFour_free_le G hc4 hmin.ge v₀
    have hball_le : (G.metricBall v₀ 2).ncard ≤ n := by
      rw [Set.ncard_eq_toFinset_card' (G.metricBall v₀ 2)]
      exact (Finset.card_le_univ _).trans_eq hcard
    have hle_n : δ ^ 2 - 2 * (δ / 2) + 1 ≤ n := hball.trans hball_le
    have hdiv_le : 2 * (δ / 2) ≤ δ ^ 2 := by
      have := Nat.mul_div_le δ 2
      have : δ ≤ δ ^ 2 := by rw [sq]; exact Nat.le_mul_self δ
      omega
    have hcast : ((δ ^ 2 - 2 * (δ / 2) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle_n
    rw [Nat.cast_add, Nat.cast_sub hdiv_le] at hcast
    push_cast at hcast
    exact hcast
  have hM_nonneg : 0 ≤ M := (cycleFour_ball_coeff_pos δ hδ).le
  have hpi1 : 1 ≤ proximity G := one_le_proximity_of_connected hconn (by omega)
  rcases le_or_gt 5 r with hr5 | hr4
  · obtain ⟨u, hu, htr⟩ := cycleFour_free_transmission_lower G hr5 hconn hc4 hmin hrad
    rw [← hu, avgDist_def, hcard, le_div_iff₀ hn_pos]
    have hpoly : (r : ℝ) ^ 2 - 8 * (r : ℝ) + 127 / 8 ≤ ((r : ℝ) - 4) ^ 2 := by linarith
    have htr' : (M / 5) * ((r : ℝ) - 4) ^ 2 ≤ (G.transmission u : ℝ) := by
      dsimp only [M]
      linarith
    calc (M / (5 * ((n : ℝ) - 1))) * ((r : ℝ) ^ 2 - 8 * (r : ℝ) + 127 / 8) * ((n : ℝ) - 1)
        = (M / 5) * ((r : ℝ) ^ 2 - 8 * (r : ℝ) + 127 / 8) := by field_simp [hn_pos.ne']
      _ ≤ (M / 5) * ((r : ℝ) - 4) ^ 2 := mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ ≤ (G.transmission u : ℝ) := htr'
  · have hr_cases : r = 2 ∨ r = 3 ∨ r = 4 := by omega
    have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rcases hr_cases with rfl | rfl | rfl
    · have hnum : (M / (5 * ((n : ℝ) - 1))) * ((2 : ℝ) ^ 2 - 8 * 2 + 127 / 8) ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one (by positivity)]
        nlinarith
      exact hnum.trans hpi1
    · have hnum : (M / (5 * ((n : ℝ) - 1))) * ((3 : ℝ) ^ 2 - 8 * 3 + 127 / 8) ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one (by positivity)]
        nlinarith
      exact hnum.trans hpi1
    · have hle0 : (M / (5 * ((n : ℝ) - 1))) * ((4 : ℝ) ^ 2 - 8 * 4 + 127 / 8) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by norm_num)
      exact hle0.trans (proximity_nonneg G)

/-- Upper bound on the difference between radius and proximity for a connected $C_4$-free graph of
order $n \ge 16$ and minimum degree $\delta \ge 3$:
$\mathrm{rad}(G) - \pi(G) \le \frac{5(n - 1)}{4(\delta^2 - 2\lfloor\delta/2\rfloor + 1)} + 4$. -/
theorem radius_sub_proximity_le_of_cycleFour_free
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n δ : ℕ} (hδ : 3 ≤ δ) (hn : 16 ≤ n) (hconn : G.Connected)
    (hc4 : (SimpleGraph.cycleGraph 4).Free G)
    (hcard : Fintype.card V = n) (hmin : G.minDegree = δ) :
    (graphRadius G : ℝ) - proximity G ≤
      (5 * ((n : ℝ) - 1)) / (4 * ((δ : ℝ) ^ 2 - 2 * ((δ / 2 : ℕ) : ℝ) + 1)) + 4 := by
  let M : ℝ := (δ : ℝ) ^ 2 - 2 * ((δ / 2 : ℕ) : ℝ) + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hM_pos : 0 < M := cycleFour_ball_coeff_pos δ hδ
  let r : ℕ := graphRadius G
  rcases le_or_gt 5 r with hr5 | hr4
  · obtain ⟨u, hu, htr⟩ := cycleFour_free_transmission_lower G hr5 hconn hc4 hmin rfl
    have hpi_lower : (M / (5 * ((n : ℝ) - 1))) * ((r : ℝ) - 4) ^ 2 ≤ proximity G := by
      rw [← hu, avgDist_def, hcard, le_div_iff₀ hn_pos]
      have htr' : (M / 5) * ((r : ℝ) - 4) ^ 2 ≤ (G.transmission u : ℝ) := by
        dsimp only [M]
        linarith
      calc (M / (5 * ((n : ℝ) - 1))) * ((r : ℝ) - 4) ^ 2 * ((n : ℝ) - 1)
          = (M / 5) * ((r : ℝ) - 4) ^ 2 := by field_simp [hn_pos.ne']
        _ ≤ (G.transmission u : ℝ) := htr'
    let a : ℝ := M / (5 * ((n : ℝ) - 1))
    have ha_pos : 0 < a := by positivity
    have hsq : 0 ≤ a * (((r : ℝ) - 4) - 1 / (2 * a)) ^ 2 := by positivity
    have hid : (5 * ((n : ℝ) - 1)) / (4 * M) + 4 -
        ((r : ℝ) - a * ((r : ℝ) - 4) ^ 2) =
        a * (((r : ℝ) - 4) - 1 / (2 * a)) ^ 2 := by
      dsimp only [a]
      field_simp [hn_pos.ne', hM_pos.ne']
      ring
    change (r : ℝ) - proximity G ≤ (5 * ((n : ℝ) - 1)) / (4 * M) + 4
    linarith
  · have hr_le4 : (r : ℝ) ≤ 4 := by
      have : r ≤ 4 := by omega
      exact_mod_cast this
    have hpi1 : 1 ≤ proximity G := one_le_proximity_of_connected hconn (by omega)
    have hfrac : 0 ≤ (5 * ((n : ℝ) - 1)) / (4 * M) := by positivity
    change (r : ℝ) - proximity G ≤ (5 * ((n : ℝ) - 1)) / (4 * M) + 4
    linarith

end CycleFourFree

end Papers.arxiv_2106_02500
