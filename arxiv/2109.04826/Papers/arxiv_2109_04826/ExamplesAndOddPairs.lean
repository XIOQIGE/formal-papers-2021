module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Einollahzadeh, M. A. Nematollahi, "An
   improved lower bound for the Seidel energy of tree graphs", arXiv:2109.04826,
   https://arxiv.org/abs/2109.04826. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2109_04826.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Odd-Set Graph Examples, Odd-Pair Counting, and the Quartic Seidel Energy Bound

This module formalizes the concrete odd-set graph evaluations, the odd-pair counting lower bound
per edge of `Λ(G)`, the quartic Seidel spectral moment identity in terms of the number of odd
pairs `s(G)`, the resulting Seidel energy lower bound under bounded small-eigenvalue deficit
`D_-(G) ≤ 2`, and the Seidel energy lower bound for `P₄` in M. Einollahzadeh and
M. A. Nematollahi, *"An improved lower bound for the Seidel energy of tree graphs"*
(`arXiv:2109.04826v1`), proved under standard Lean axioms.

## Source correspondence

Corresponds to Section 1 and Section 2 of
`An_improved_lower_bound_for_the_Seidel_energy_of_tree_graphs.tex`
(`arXiv:2109.04826v1`):
- Example 1 (lines 129–141): `oddSetGraph_cycleGraph_four`, `oddSetGraphPathGraphFourIso`,
  `oddSetGraph_cycleGraph_five`, `oddSetGraph_completeGraph`.
- Lemma 5 (``, lines 260–269) and edge-summed counting bound:
  `card_oddPairs_fst_ge_sub_three`, `oddPairCount_ge_card_edgeFinset_mul_sub_three`.
- Quartic Seidel trace identity and Remark 6 (``, lines 270–276, 290–291):
  `seidelMatrix_sq_offDiag_sq`, `sum_seidelEigenvalues_sq_sub_one_sq`,
  `seidelEnergy_ge_of_smallDeficit_le_two`.
- Base-case Seidel energy bound for `P₄` (line 282): `seidelEnergy_pathGraph_four_ge`.

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2109_04826

/-! ### 1. Odd-Set Graph Evaluations -/

section Examples

/-- The odd-set graph `Λ(C₄)` of the four-cycle is edgeless. -/
theorem oddSetGraph_cycleGraph_four : oddSetGraph (cycleGraph 4) = ⊥ := by
  ext u v; simp only [bot_adj, iff_false]
  by_cases huv : u = v
  · subst huv; simp
  · rw [not_oddSetGraph_adj_iff (cycleGraph 4) huv]
    revert huv; fin_cases u <;> fin_cases v <;> decide

/-- Explicit graph isomorphism `Λ(P₄) ≃g C₄` realized by swapping vertices `2` and `3` of
`Fin 4`. -/
def oddSetGraphPathGraphFourIso : oddSetGraph (pathGraph 4) ≃g cycleGraph 4 where
  toEquiv := Equiv.swap (2 : Fin 4) (3 : Fin 4)
  map_rel_iff' := by intro a b; rw [oddSetGraph_adj_iff_exists_pair]; revert a b; decide

/-- The odd-set graph `Λ(C₅)` of the five-cycle is the complete graph `⊤`. -/
theorem oddSetGraph_cycleGraph_five : oddSetGraph (cycleGraph 5) = ⊤ := by
  ext u v; rw [top_adj, oddSetGraph_adj_iff_exists_pair]; revert u v; decide

/-- The odd-set graph `Λ(K_V)` of any complete graph is edgeless. -/
theorem oddSetGraph_completeGraph {V : Type*} [DecidableEq V]
    [DecidableRel (completeGraph V).Adj] :
    oddSetGraph (completeGraph V) = ⊥ := by
  ext u v; simp only [bot_adj, iff_false]
  by_cases huv : u = v
  · subst huv; simp
  · rw [not_oddSetGraph_adj_iff (completeGraph V) huv]
    exact Or.inl fun z hzu hzv ↦ by simp [completeGraph_eq_top, hzu.symm, hzv.symm]

end Examples

/-! ### 2. Odd-Pair Counting per Edge of `Λ(G)` -/

section OddPairCounting

private lemma iff_not_of_iff_not_of_iff {P Q R : Prop} (hPQ : P ↔ ¬ Q) (hRP : R ↔ P) :
    Q ↔ ¬ R := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp_all

private lemma iff_not_of_not_iff {P R : Prop} (h : ¬ (R ↔ P)) : P ↔ ¬ R := by
  by_cases hP : P <;> by_cases hR : R <;> simp_all

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every edge `{u, v}` of the odd-set graph `Λ(G)` is the first component of at least
`|V| - 3` odd pairs of `G`. -/
theorem card_oddPairs_fst_ge_sub_three (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (h : (oddSetGraph G).Adj u v) :
    Fintype.card V - 3 ≤ (Finset.univ.filter fun Y : Finset V ↦ IsOddPair G {u, v} Y).card := by
  obtain ⟨huv, x, y, hxy, hxu, hxv, hyu, hyv, hpar⟩ :=
    (oddSetGraph_adj_iff_exists_pair G u v).mp h
  let S₀ : Finset V := {u, v, x, y}
  have hS₀_card : S₀.card = 4 := by
    have hu : u ∉ ({v, x, y} : Finset V) := by simp [huv, hxu.symm, hyu.symm]
    have hv : v ∉ ({x, y} : Finset V) := by simp [hxv.symm, hyv.symm]
    simp [S₀, hu, hv, hxy]
  have h4 : 4 ≤ Fintype.card V := by
    rw [← hS₀_card, ← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ S₀)
  let W : Finset V := Finset.univ \ S₀
  have hW_card : W.card = Fintype.card V - 4 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hS₀_card]
  let f : V → Finset V := fun w ↦
    if ((G.Adj u w ↔ G.Adj v w) ↔ (G.Adj u x ↔ G.Adj v x)) then {y, w} else {x, w}
  have hw_mem (w : V) : w ∈ f w := by dsimp only [f]; split_ifs <;> simp
  have hw_cases (w z : V) (hz : z ∈ f w) : z = x ∨ z = y ∨ z = w := by
    dsimp only [f] at hz; split_ifs at hz <;>
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> tauto
  have hf_inj : Set.InjOn f W := fun w₁ hw₁ w₂ _ hfeq ↦ by
    have hw₁_not : w₁ ∉ S₀ := (Finset.mem_sdiff.mp hw₁).2
    rcases hw_cases w₂ w₁ (hfeq ▸ hw_mem w₁) with rfl | rfl | h12
    · exact absurd (by simp [S₀]) hw₁_not
    · exact absurd (by simp [S₀]) hw₁_not
    · exact h12
  have hxy_not_mem : ({x, y} : Finset V) ∉ W.image f := by
    rw [Finset.mem_image]; rintro ⟨w, hwW, hfw⟩
    have hw_in : w ∈ ({x, y} : Finset V) := hfw ▸ hw_mem w
    have hw_not : w ∉ S₀ := (Finset.mem_sdiff.mp hwW).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
    rcases hw_in with rfl | rfl <;> exact hw_not (by simp [S₀])
  let P : Finset (Finset V) := Finset.univ.filter fun Y : Finset V ↦ IsOddPair G {u, v} Y
  have hsub : insert ({x, y} : Finset V) (W.image f) ⊆ P := fun Y hY ↦ by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Finset.mem_insert, Finset.mem_image] at hY
    rcases hY with rfl | ⟨w, hwW, rfl⟩
    · exact (isOddPair_pair_iff G huv hxy hxu.symm hyu.symm hxv.symm hyv.symm).mpr hpar
    · have hw_not : w ∉ S₀ := (Finset.mem_sdiff.mp hwW).2
      have hwu : w ≠ u := fun e ↦ hw_not (by simp [S₀, e])
      have hwv : w ≠ v := fun e ↦ hw_not (by simp [S₀, e])
      have hwx : w ≠ x := fun e ↦ hw_not (by simp [S₀, e])
      have hwy : w ≠ y := fun e ↦ hw_not (by simp [S₀, e])
      dsimp only [f]; split_ifs with hsame
      · exact (isOddPair_pair_iff G huv hwy.symm hyu.symm hwu.symm hyv.symm hwv.symm).mpr
          (iff_not_of_iff_not_of_iff hpar hsame)
      · exact (isOddPair_pair_iff G huv hwx.symm hxu.symm hwu.symm hxv.symm hwv.symm).mpr
          (iff_not_of_not_iff hsame)
  have hcard_le := Finset.card_le_card hsub
  dsimp only [P] at hcard_le
  rw [Finset.card_insert_of_notMem hxy_not_mem, Finset.card_image_of_injOn hf_inj, hW_card]
    at hcard_le
  omega

/-- Summing the per-edge odd-pair lower bound over all edges of `Λ(G)` yields
`|E(Λ(G))| · (|V| - 3) ≤ s(G)`. -/
theorem oddPairCount_ge_card_edgeFinset_mul_sub_three (G : SimpleGraph V) [DecidableRel G.Adj] :
    (oddSetGraph G).edgeFinset.card * (Fintype.card V - 3) ≤ oddPairCount G := by
  let φ : Sym2 V → Finset V := fun e ↦ Finset.univ.filter (· ∈ e)
  have hφ_pair (u v : V) : φ s(u, v) = {u, v} := by ext z; simp [φ]
  have hφ_inj : Function.Injective φ := fun e₁ e₂ h ↦ by
    ext z; simpa [φ] using Finset.ext_iff.mp h z
  let F : Sym2 V → Finset (Finset V × Finset V) := fun e ↦
    ({φ e} : Finset (Finset V)) ×ˢ (Finset.univ.filter fun Y : Finset V ↦ IsOddPair G (φ e) Y)
  have hdisj : ((oddSetGraph G).edgeFinset : Set (Sym2 V)).PairwiseDisjoint F :=
    fun e₁ _ e₂ _ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
      simp only [F, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
      exact hne (hφ_inj (hp₁.1.symm.trans hp₂.1))
  have hsub : (oddSetGraph G).edgeFinset.biUnion F ⊆
      Finset.univ.filter fun p : Finset V × Finset V ↦ IsOddPair G p.1 p.2 := fun p hp ↦ by
    simp only [Finset.mem_biUnion, F, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨_, _, ⟨hp1, hp2⟩⟩ := hp; rwa [hp1]
  have hcard : ∑ e ∈ (oddSetGraph G).edgeFinset, (F e).card ≤ oddPairCount G := by
    rw [oddPairCount_def, ← Finset.card_biUnion hdisj]; exact Finset.card_le_card hsub
  refine le_trans ?_ hcard
  rw [← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    simp only [F, Finset.card_product, Finset.card_singleton, one_mul, hφ_pair]
    exact card_oddPairs_fst_ge_sub_three G (mem_edgeFinset.mp he)

end OddPairCounting

/-! ### 3. Exact Quartic Seidel Trace Identity -/

section QuarticMoment

private lemma powersetCard_two_insert {α : Type*} [DecidableEq α] {a : α} {t : Finset α}
    (ha : a ∉ t) :
    (insert a t).powersetCard 2 =
      t.powersetCard 2 ∪ t.image (fun y ↦ ({a, y} : Finset α)) := by
  ext X; simp [Finset.powersetCard_succ_insert ha 1, Finset.powersetCard_one]

private lemma sum_ordered_pairs_eq_two_nsmul_powersetCard_two {α M : Type*} [DecidableEq α]
    [AddCommMonoid M] (s : Finset α) (f : Finset α → M) :
    ∑ x ∈ s, ∑ y ∈ s.erase x, f {x, y} = 2 • ∑ X ∈ s.powersetCard 2, f X := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.powersetCard_eq_empty.mpr (by simp : (∅ : Finset α).card < 2)]
    simp
  | @insert a t ha ih =>
    have hdisj : Disjoint (t.powersetCard 2) (t.image fun y ↦ ({a, y} : Finset α)) := by
      rw [Finset.disjoint_left]; intro X hX hXim
      rw [Finset.mem_powersetCard] at hX; rw [Finset.mem_image] at hXim
      obtain ⟨y, _, rfl⟩ := hXim
      exact ha (hX.1 (Finset.mem_insert_self a {y}))
    have hinj : Set.InjOn (fun y ↦ ({a, y} : Finset α)) t := fun y₁ hy₁ y₂ _ h ↦ by
      have hy₁_mem : y₁ ∈ ({a, y₂} : Finset α) := by
        change y₁ ∈ (fun y ↦ ({a, y} : Finset α)) y₂; rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁_mem
      exact hy₁_mem.resolve_left fun e ↦ ha (e ▸ hy₁)
    rw [powersetCard_two_insert ha, Finset.sum_union hdisj, Finset.sum_image hinj,
      Finset.sum_insert ha, Finset.erase_insert ha]
    have hrest : ∑ x ∈ t, ∑ y ∈ (insert a t).erase x, f {x, y} =
        (∑ y ∈ t, f {a, y}) + ∑ x ∈ t, ∑ y ∈ t.erase x, f {x, y} := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hax : a ≠ x := fun e ↦ ha (e ▸ hx)
      have ha_er : a ∉ t.erase x := fun h ↦ ha (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hax, Finset.sum_insert ha_er, Finset.pair_comm x a]
    rw [hrest, ih, smul_add, two_nsmul (∑ y ∈ t, f {a, y})]; abel

private lemma sq_sum_eq_add_offDiag {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℝ) :
    (∑ x ∈ s, g x) ^ 2 = (∑ x ∈ s, g x ^ 2) + ∑ x ∈ s, ∑ y ∈ s.erase x, g x * g y := by
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [← Finset.add_sum_erase s (fun y ↦ g x * g y) hx, ← sq]

private lemma sum_sq_le_sq_sum_of_nonneg {α : Type*} (s : Finset α) (g : α → ℝ)
    (hg : ∀ x ∈ s, 0 ≤ g x) :
    ∑ x ∈ s, g x ^ 2 ≤ (∑ x ∈ s, g x) ^ 2 := by
  classical
  rw [sq_sum_eq_add_offDiag]
  have hnn : 0 ≤ ∑ x ∈ s, ∑ y ∈ s.erase x, g x * g y :=
    Finset.sum_nonneg fun x hx ↦ Finset.sum_nonneg fun y hy ↦
      mul_nonneg (hg x hx) (hg y (Finset.mem_of_mem_erase hy))
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Off-diagonal entry identity for the square of the Seidel matrix: for distinct vertices
`u ≠ v`, `((S(G)²)_{u,v})² = (|V| - 2)² - 4 · #{Y : IsOddPair G {u, v} Y}`. -/
theorem seidelMatrix_sq_offDiag_sq (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : u ≠ v) :
    (((G.seidelMatrix ℝ) ^ 2) u v) ^ 2 =
      ((Fintype.card V : ℝ) - 2) ^ 2 -
        4 * ((Finset.univ.filter fun Y : Finset V ↦ IsOddPair G {u, v} Y).card : ℝ) := by
  let R₀ : Finset V := Finset.univ \ {u, v}
  have huv_card : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
  have h2_le : 2 ≤ Fintype.card V := by
    rw [← huv_card, ← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
  have hR₀_card : (R₀.card : ℝ) = (Fintype.card V : ℝ) - 2 := by
    have hc : R₀.card = Fintype.card V - 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, huv_card]
    rw [hc, Nat.cast_sub h2_le]; norm_num
  let a : V → ℝ := fun w ↦ G.seidelMatrix ℝ u w * G.seidelMatrix ℝ w v
  have hS2 : ((G.seidelMatrix ℝ) ^ 2) u v = ∑ w ∈ R₀, a w := by
    rw [sq, Matrix.mul_apply]; symm
    refine Finset.sum_subset (Finset.subset_univ R₀) fun w _ hw ↦ ?_
    have hwu_or : w = u ∨ w = v := by
      simp only [R₀, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at hw
      push Not at hw; exact hw
    rcases hwu_or with rfl | rfl <;> simp [a]
  have ha_val {w : V} (hw : w ∈ R₀) : a w = if (G.Adj u w ↔ G.Adj v w) then 1 else -1 := by
    have hwu : w ≠ u := fun e ↦ (Finset.mem_sdiff.mp hw).2 (by simp [e])
    have hwv : w ≠ v := fun e ↦ (Finset.mem_sdiff.mp hw).2 (by simp [e])
    simp only [a, seidelMatrix_apply, hwu.symm, hwv, ↓reduceIte, G.adj_comm w v]
    by_cases huw : G.Adj u w <;> by_cases hvw : G.Adj v w <;> simp [huw, hvw]
  have ha_sq {w : V} (hw : w ∈ R₀) : a w ^ 2 = 1 := by rw [ha_val hw]; split_ifs <;> norm_num
  have ha_mul {w₁ w₂ : V} (hw₁ : w₁ ∈ R₀) (hw₂ : w₂ ∈ R₀.erase w₁) :
      a w₁ * a w₂ = 1 - 2 * if IsOddPair G {u, v} {w₁, w₂} then (1 : ℝ) else 0 := by
    have hw₂' : w₂ ∈ R₀ := Finset.mem_of_mem_erase hw₂
    have hw12 : w₁ ≠ w₂ := (Finset.mem_erase.mp hw₂).1.symm
    have hw₁u : u ≠ w₁ := fun e ↦ (Finset.mem_sdiff.mp hw₁).2 (by simp [e])
    have hw₁v : v ≠ w₁ := fun e ↦ (Finset.mem_sdiff.mp hw₁).2 (by simp [e])
    have hw₂u : u ≠ w₂ := fun e ↦ (Finset.mem_sdiff.mp hw₂').2 (by simp [e])
    have hw₂v : v ≠ w₂ := fun e ↦ (Finset.mem_sdiff.mp hw₂').2 (by simp [e])
    have hodd := isOddPair_pair_iff G huv hw12 hw₁u hw₂u hw₁v hw₂v
    rw [ha_val hw₁, ha_val hw₂']
    by_cases h1 : (G.Adj u w₁ ↔ G.Adj v w₁) <;> by_cases h2 : (G.Adj u w₂ ↔ G.Adj v w₂)
    · have hn : ¬ IsOddPair G {u, v} {w₁, w₂} := by rw [hodd]; simp [h1, h2]
      simp only [h1, h2, hn, ↓reduceIte]; norm_num
    · have hp : IsOddPair G {u, v} {w₁, w₂} := by rw [hodd]; simp [h1, h2]
      simp only [h1, h2, hp, ↓reduceIte]; norm_num
    · have hp : IsOddPair G {u, v} {w₁, w₂} := by rw [hodd]; simp [h1, h2]
      simp only [h1, h2, hp, ↓reduceIte]; norm_num
    · have hn : ¬ IsOddPair G {u, v} {w₁, w₂} := by rw [hodd]; simp [h1, h2]
      simp only [h1, h2, hn, ↓reduceIte]; norm_num
  rw [hS2, sq_sum_eq_add_offDiag]
  have hdiag : ∑ w ∈ R₀, a w ^ 2 = (R₀.card : ℝ) := by
    rw [Finset.sum_congr rfl (fun w hw ↦ ha_sq hw), Finset.sum_const, nsmul_eq_mul, mul_one]
  have hoff : ∑ w₁ ∈ R₀, ∑ w₂ ∈ R₀.erase w₁, a w₁ * a w₂ =
      (R₀.card : ℝ) * ((R₀.card : ℝ) - 1) -
        2 * ∑ w₁ ∈ R₀, ∑ w₂ ∈ R₀.erase w₁,
          (if IsOddPair G {u, v} {w₁, w₂} then (1 : ℝ) else 0) := by
    have hcongr := Finset.sum_congr (s₁ := R₀) rfl fun w₁ hw₁ ↦
      Finset.sum_congr (s₁ := R₀.erase w₁) rfl fun w₂ hw₂ ↦ ha_mul hw₁ hw₂
    rw [hcongr]; simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]; congr 1
    have hconst : ∑ w₁ ∈ R₀, ∑ _w₂ ∈ R₀.erase w₁, (1 : ℝ) = ∑ w₁ ∈ R₀, ((R₀.card : ℝ) - 1) :=
      Finset.sum_congr rfl fun w₁ hw₁ ↦ by
        have h1 : 1 ≤ R₀.card := Finset.card_pos.mpr ⟨w₁, hw₁⟩
        rw [Finset.sum_const, Finset.card_erase_of_mem hw₁, nsmul_eq_mul, mul_one,
          Nat.cast_sub h1, Nat.cast_one]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hpair_sum :
      ∑ w₁ ∈ R₀, ∑ w₂ ∈ R₀.erase w₁, (if IsOddPair G {u, v} {w₁, w₂} then (1 : ℝ) else 0) =
        2 * ((Finset.univ.filter fun Y : Finset V ↦ IsOddPair G {u, v} Y).card : ℝ) := by
    rw [sum_ordered_pairs_eq_two_nsmul_powersetCard_two R₀
      (fun Y ↦ if IsOddPair G {u, v} Y then (1 : ℝ) else 0), nsmul_eq_mul, Nat.cast_ofNat]
    congr 1; rw [Finset.card_filter, Nat.cast_sum]
    simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    refine Finset.sum_subset (Finset.subset_univ _) fun Y _ hY ↦ ?_
    simp only [ite_eq_right_iff, one_ne_zero]; intro hodd; exfalso; apply hY
    rw [Finset.mem_powersetCard]
    obtain ⟨hdisj, _, hY2, _⟩ := (isOddPair_def G {u, v} Y).mp hodd
    exact ⟨fun z hz ↦ Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ z, fun hzu ↦ Finset.disjoint_right.mp hdisj hz hzu⟩, hY2⟩
  rw [hdiag, hoff, hpair_sum, hR₀_card]; ring

/-- Quartic Seidel spectral moment identity:
`∑ i, (θᵢ(G)² - 1)² = |V|² (|V| - 2)² - 8 s(G)`. -/
theorem sum_seidelEigenvalues_sq_sub_one_sq (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), (G.seidelEigenvalues i ^ 2 - 1) ^ 2 =
      (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 2) ^ 2 - 8 * (oddPairCount G : ℝ) := by
  by_cases hV : IsEmpty V
  · have hs0 : oddPairCount G = 0 := by
      rw [oddPairCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp
      obtain ⟨u, _, _, _⟩ := Finset.card_eq_two.mp ((isOddPair_def G p.1 p.2).mp hp).2.1
      exact hV.false u
    simp [hs0]
  · rw [not_isEmpty_iff] at hV
    have h1_le : 1 ≤ Fintype.card V := Fintype.card_pos
    have hexpand : ∑ i : Fin (Fintype.card V), (G.seidelEigenvalues i ^ 2 - 1) ^ 2 =
        (∑ i : Fin (Fintype.card V), G.seidelEigenvalues i ^ 4) -
          2 * (∑ i : Fin (Fintype.card V), G.seidelEigenvalues i ^ 2) +
          (Fintype.card V : ℝ) := by
      have hterm (i : Fin (Fintype.card V)) :
          (G.seidelEigenvalues i ^ 2 - 1) ^ 2 =
            G.seidelEigenvalues i ^ 4 - 2 * G.seidelEigenvalues i ^ 2 + 1 := by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hexpand, G.sum_seidelEigenvalues_pow_four, G.sum_seidelEigenvalues_sq]
    let c : Finset V → ℝ := fun X ↦
      ((Finset.univ.filter fun Y : Finset V ↦ IsOddPair G X Y).card : ℝ)
    have hrow (u : V) : ∑ v : V, ((G.seidelMatrix ℝ ^ 2) u v) ^ 2 =
        ((Fintype.card V : ℝ) - 1) ^ 2 +
          (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) ^ 2 -
            4 * ∑ v ∈ Finset.univ.erase u, c {u, v}) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
        G.seidelMatrix_sq_apply_self ℝ u]; congr 1
      have hoff := Finset.sum_congr (s₁ := Finset.univ.erase u) rfl fun v hv ↦
        seidelMatrix_sq_offDiag_sq G (Finset.mem_erase.mp hv).1.symm
      rw [hoff, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, nsmul_eq_mul,
        Nat.cast_sub h1_le, Nat.cast_one]
    have hmat_sum : ∑ u : V, ∑ v : V, ((G.seidelMatrix ℝ ^ 2) u v) ^ 2 =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ 2 +
          (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) ^ 2 -
          4 * ∑ u : V, ∑ v ∈ Finset.univ.erase u, c {u, v} := by
      simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hdouble : ∑ u : V, ∑ v ∈ Finset.univ.erase u, c {u, v} = 2 * (oddPairCount G : ℝ) := by
      rw [sum_ordered_pairs_eq_two_nsmul_powersetCard_two Finset.univ c, two_nsmul, ← two_mul]
      congr 1
      have hpow : ∑ X ∈ Finset.univ.powersetCard 2, c X = ∑ X : Finset V, c X := by
        refine Finset.sum_subset (Finset.subset_univ _) fun X _ hX ↦ ?_
        simp only [c, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro Y _ hodd; apply hX; rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ X, ((isOddPair_def G X Y).mp hodd).2.1⟩
      rw [hpow]; dsimp only [c]; rw [oddPairCount_def, ← Nat.cast_sum]; congr 1
      rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
      simp_rw [Finset.card_filter]
    rw [hmat_sum, hdouble]; ring

end QuarticMoment

/-! ### 4. Seidel Energy Bound Under Small-Eigenvalue Deficit `D_-(G) ≤ 2` -/

section SmallDeficitBound

private lemma seidel_quartic_algebraic_step {n s U Q D t : ℝ}
    (hn : 4 ≤ n) (hs : 0 ≤ s) (hU : 0 ≤ U) (hQ : 0 ≤ Q) (hD_le : D ≤ 2)
    (hD_le_t : D ≤ t) (ht : 0 ≤ t)
    (h2Q : 2 * Q = (U + 1) ^ 2 - (n - 1) ^ 2 - t)
    (hq : 8 * s + 2 * n * (n - 2) * t ≤ 2 * Q ^ 2 + 4 * (U + 2) * Q) :
    n - 4 + Real.sqrt (n ^ 2 - 2 * n + 4 + 4 * Real.sqrt s) ≤ n + U - D := by
  let W : ℝ := U + 2
  let c : ℝ := n ^ 2 - 2 * n + t
  let B : ℝ := (n - 1) ^ 2 * (1 + t) + 4 * s
  have hB_nn : 0 ≤ B := by positivity
  have hWc : 2 * Q + 2 * W = W ^ 2 - c := by dsimp only [W, c]; linarith [h2Q]
  have hW_sq : 4 * B ≤ (W ^ 2 - (c + 2)) ^ 2 := by
    have hcomb : 4 * (4 * s + n * (n - 2) * t) ≤ (2 * Q) ^ 2 + 4 * W * (2 * Q) := by
      dsimp only [W]; linarith [hq]
    have hid : (2 * Q) ^ 2 + 4 * W * (2 * Q) = (W ^ 2 - (c + 2)) ^ 2 - 4 * c - 4 := by
      have h1 : (2 * Q) ^ 2 + 4 * W * (2 * Q) = (2 * Q + 2 * W) ^ 2 - 4 * W ^ 2 := by ring
      rw [h1, hWc]; ring
    have hB_id : 4 * (4 * s + n * (n - 2) * t) + 4 * c + 4 = 4 * B := by dsimp only [B, c]; ring
    linarith
  have hW_diff_nn : 0 ≤ W ^ 2 - (c + 2) := by
    have h1 : W ^ 2 - (c + 2) = 2 * Q + 2 * U + 2 := by dsimp only [W] at hWc ⊢; linarith
    linarith
  have hsqrtB : 2 * Real.sqrt B ≤ W ^ 2 - (c + 2) := by
    have hsq_eq : (2 * Real.sqrt B) ^ 2 = 4 * B := by rw [mul_pow, Real.sq_sqrt hB_nn]; ring
    have hle := Real.sqrt_le_sqrt (hsq_eq ▸ hW_sq)
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hW_diff_nn] at hle
  let A₁ : ℝ := c + 2 + 2 * Real.sqrt B
  have h1_le_A₁ : 1 ≤ A₁ := by
    have hn_poly : 0 ≤ (n - 4) * (n + 2) := mul_nonneg (by linarith) (by linarith)
    have hn_id : n ^ 2 - 2 * n + 2 = (n - 4) * (n + 2) + 10 := by ring
    dsimp only [A₁, c]; linarith [Real.sqrt_nonneg B]
  have hA₁_nn : 0 ≤ A₁ := by linarith
  have hsqrtA₁_le_W : Real.sqrt A₁ ≤ W := by
    have hle : Real.sqrt A₁ ≤ Real.sqrt (W ^ 2) :=
      Real.sqrt_le_sqrt (by dsimp only [A₁]; linarith)
    rwa [Real.sqrt_sq (by dsimp only [W]; linarith)] at hle
  have h1_le_sqrtA₁ : 1 ≤ Real.sqrt A₁ := by simpa using Real.sqrt_le_sqrt h1_le_A₁
  have hsqrt_s_le : 4 * Real.sqrt s ≤ 2 * Real.sqrt B := by
    have h4s_le_B : (2 * Real.sqrt s) ^ 2 ≤ B := by
      rw [mul_pow, Real.sq_sqrt hs]
      have hterm_nn : 0 ≤ (n - 1) ^ 2 * (1 + t) := by positivity
      dsimp only [B]; linarith
    have hle := Real.sqrt_le_sqrt h4s_le_B
    rw [Real.sqrt_sq (by positivity)] at hle; linarith
  let δ : ℝ := 2 - D
  have hδ_nn : 0 ≤ δ := by dsimp only [δ]; linarith
  let A₂ : ℝ := n ^ 2 - 2 * n + 4 + 4 * Real.sqrt s
  have hA₂_le_sq : A₂ ≤ (δ + Real.sqrt A₁) ^ 2 := by
    have hexp : (δ + Real.sqrt A₁) ^ 2 = δ ^ 2 + 2 * δ * Real.sqrt A₁ + A₁ := by
      rw [add_sq, Real.sq_sqrt hA₁_nn]
    have hδ_sqrt : 2 * δ ≤ 2 * δ * Real.sqrt A₁ :=
      le_mul_of_one_le_right (by positivity) h1_le_sqrtA₁
    have hdiff_id : (δ ^ 2 + 2 * δ * Real.sqrt A₁ + A₁) - A₂ =
        δ ^ 2 + (2 * δ * Real.sqrt A₁ - 2 * δ) +
          (2 * Real.sqrt B - 4 * Real.sqrt s) + (t - D) + δ := by
      dsimp only [A₁, A₂, c, δ]; ring
    rw [hexp]; linarith [sq_nonneg δ]
  have hsqrtA₂ : Real.sqrt A₂ ≤ δ + Real.sqrt A₁ :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hA₂_le_sq⟩
  change n - 4 + Real.sqrt A₂ ≤ n + U - D
  dsimp only [W, δ] at hsqrtA₁_le_W hsqrtA₂; linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For every graph `G` of order `n ≥ 4` satisfying `seidelSmallDeficit G ≤ 2`,
`E_S(G) ≥ n - 4 + √(n² - 2n + 4 + 4 √s(G))`. -/
theorem seidelEnergy_ge_of_smallDeficit_le_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 4 ≤ Fintype.card V) (hdef : seidelSmallDeficit G ≤ 2) :
    (Fintype.card V : ℝ) - 4 +
      Real.sqrt ((Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V : ℝ) + 4 +
        4 * Real.sqrt (oddPairCount G : ℝ)) ≤ G.seidelEnergy := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_real : (4 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
  let s : ℝ := (oddPairCount G : ℝ)
  let x : Fin (Fintype.card V) → ℝ := fun i ↦ |G.seidelEigenvalues i|
  let Ipos : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ 1 ≤ x i
  let Ineg : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ ¬ 1 ≤ x i
  let u : Fin (Fintype.card V) → ℝ := fun i ↦ x i - 1
  let U : ℝ := ∑ i ∈ Ipos, u i
  let D : ℝ := seidelSmallDeficit G
  let t : ℝ := ∑ i ∈ Ineg, (1 - x i ^ 2)
  let S2 : ℝ := ∑ i ∈ Ipos, (x i ^ 2 - 1)
  let Q2 : ℝ := ∑ i ∈ Ipos, (x i ^ 2 - 1) ^ 2
  let g : Finset (Fin (Fintype.card V)) → ℝ := fun X ↦ ∏ k ∈ X, u k
  let Q : ℝ := ∑ X ∈ Ipos.powersetCard 2, g X
  have hu_nn {i : Fin (Fintype.card V)} (hi : i ∈ Ipos) : 0 ≤ u i := by
    linarith [(Finset.mem_filter.mp hi).2]
  have hg_nn {X : Finset (Fin (Fintype.card V))} (hX : X ∈ Ipos.powersetCard 2) : 0 ≤ g X :=
    Finset.prod_nonneg fun _ hk ↦ hu_nn ((Finset.mem_powersetCard.mp hX).1 hk)
  have hD_eq : D = ∑ i ∈ Ineg, (1 - x i) := by
    rw [show D = ∑ i : Fin (Fintype.card V), max 0 (1 - x i) from seidelSmallDeficit_def G,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 1 ≤ x i)]
    have hpos_zero : ∑ i ∈ Ipos, max 0 (1 - x i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ max_eq_left (by linarith [(Finset.mem_filter.mp hi).2])
    have hneg_eq : ∑ i ∈ Ineg, max 0 (1 - x i) = ∑ i ∈ Ineg, (1 - x i) :=
      Finset.sum_congr rfl fun i hi ↦
        max_eq_right (by linarith [not_le.mp (Finset.mem_filter.mp hi).2])
    linarith
  have henergy : G.seidelEnergy = n + U - D := by
    have hsum : ∑ i : Fin (Fintype.card V), (x i - 1) = U - D := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 1 ≤ x i) (fun i ↦ x i - 1),
        hD_eq]
      have hneg_u : ∑ i ∈ Ineg, (x i - 1) = -∑ i ∈ Ineg, (1 - x i) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      change U + ∑ i ∈ Ineg, (x i - 1) = U - ∑ i ∈ Ineg, (1 - x i); linarith
    have hE : G.seidelEnergy - n = ∑ i : Fin (Fintype.card V), (x i - 1) := by
      rw [seidelEnergy_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  have hD_le_t : D ≤ t := by
    rw [hD_eq]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have hlt : x i < 1 := not_le.mp (Finset.mem_filter.mp hi).2
    have hsq_le : x i ^ 2 ≤ x i := by rw [sq]; exact mul_le_of_le_one_right (abs_nonneg _) hlt.le
    linarith
  have hx_sq (i : Fin (Fintype.card V)) : x i ^ 2 = G.seidelEigenvalues i ^ 2 := sq_abs _
  have hS2 : S2 = n * (n - 2) + t := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 1 ≤ x i)
      (fun i ↦ x i ^ 2 - 1)
    have hneg_sq : ∑ i ∈ Ineg, (x i ^ 2 - 1) = -t := by
      dsimp only [t]; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have htot2 : ∑ i : Fin (Fintype.card V), (x i ^ 2 - 1) = n * (n - 2) := by
      simp_rw [hx_sq, Finset.sum_sub_distrib, G.sum_seidelEigenvalues_sq, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
    change S2 + ∑ i ∈ Ineg, (x i ^ 2 - 1) = _ at hsplit; linarith
  have h2Q_sum : ∑ i ∈ Ipos, ∑ j ∈ Ipos.erase i, u i * u j = 2 * Q := by
    have hpair : ∑ i ∈ Ipos, ∑ j ∈ Ipos.erase i, u i * u j =
        ∑ i ∈ Ipos, ∑ j ∈ Ipos.erase i, g {i, j} :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ hj ↦
        (Finset.prod_pair (Finset.mem_erase.mp hj).1.symm).symm
    rw [hpair, sum_ordered_pairs_eq_two_nsmul_powersetCard_two Ipos g, two_nsmul, two_mul]
  have h2Q : 2 * Q = (U + 1) ^ 2 - (n - 1) ^ 2 - t := by
    have hU2 : U ^ 2 = (∑ i ∈ Ipos, u i ^ 2) + 2 * Q := by
      rw [sq_sum_eq_add_offDiag Ipos u, h2Q_sum]
    have hu2_sum : ∑ i ∈ Ipos, u i ^ 2 = S2 - 2 * U := by
      have hcongr : ∑ i ∈ Ipos, u i ^ 2 = ∑ i ∈ Ipos, ((x i ^ 2 - 1) - 2 * u i) :=
        Finset.sum_congr rfl fun _ _ ↦ by dsimp only [u]; ring
      rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hu2_sum, hS2] at hU2; linarith
  have hquartic_lb : 8 * s + 2 * n * (n - 2) * t ≤ S2 ^ 2 - Q2 := by
    have hQ2_tot : Q2 + ∑ i ∈ Ineg, (1 - x i ^ 2) ^ 2 = n ^ 2 * (n - 2) ^ 2 - 8 * s := by
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 1 ≤ x i)
        (fun i ↦ (x i ^ 2 - 1) ^ 2)
      have hneg_q : ∑ i ∈ Ineg, (x i ^ 2 - 1) ^ 2 = ∑ i ∈ Ineg, (1 - x i ^ 2) ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      have hall : ∑ i : Fin (Fintype.card V), (x i ^ 2 - 1) ^ 2 = n ^ 2 * (n - 2) ^ 2 - 8 * s := by
        simp_rw [hx_sq]; exact sum_seidelEigenvalues_sq_sub_one_sq G
      change Q2 + ∑ i ∈ Ineg, (x i ^ 2 - 1) ^ 2 = _ at hsplit
      rwa [hneg_q, hall] at hsplit
    have hrem_nn : 0 ≤ ∑ i ∈ Ineg, (1 - x i ^ 2) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hS2_sq : S2 ^ 2 = n ^ 2 * (n - 2) ^ 2 + 2 * n * (n - 2) * t + t ^ 2 := by rw [hS2]; ring
    linarith [sq_nonneg t]
  have hquartic_ub : S2 ^ 2 - Q2 ≤ 2 * Q ^ 2 + 4 * (U + 2) * Q := by
    have hdiff : S2 ^ 2 - Q2 = ∑ i ∈ Ipos, ∑ j ∈ Ipos.erase i, (x i ^ 2 - 1) * (x j ^ 2 - 1) := by
      have hsq := sq_sum_eq_add_offDiag Ipos (fun i ↦ x i ^ 2 - 1)
      change S2 ^ 2 = Q2 + _ at hsq; linarith
    have hexp : ∑ i ∈ Ipos, ∑ j ∈ Ipos.erase i, (x i ^ 2 - 1) * (x j ^ 2 - 1) =
        (∑ i ∈ Ipos, ∑ j ∈ Ipos.erase i, u i ^ 2 * u j ^ 2) +
          2 * (∑ i ∈ Ipos, ∑ j ∈ Ipos.erase i, u i * u j * (u i + u j)) +
          4 * (∑ i ∈ Ipos, ∑ j ∈ Ipos.erase i, u i * u j) := by
      have hpt (i j : Fin (Fintype.card V)) : (x i ^ 2 - 1) * (x j ^ 2 - 1) =
          u i ^ 2 * u j ^ 2 + 2 * (u i * u j * (u i + u j)) + 4 * (u i * u j) := by
        dsimp only [u]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hp1 : ∑ i ∈ Ipos, ∑ j ∈ Ipos.erase i, u i ^ 2 * u j ^ 2 ≤ 2 * Q ^ 2 := by
      have hgsq : ∑ i ∈ Ipos, ∑ j ∈ Ipos.erase i, u i ^ 2 * u j ^ 2 =
          ∑ i ∈ Ipos, ∑ j ∈ Ipos.erase i, g {i, j} ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by
          have hp := Finset.prod_pair (f := u) (Finset.mem_erase.mp hj).1.symm
          change u i ^ 2 * u j ^ 2 = (∏ k ∈ {i, j}, u k) ^ 2; rw [hp]; ring
      rw [hgsq, sum_ordered_pairs_eq_two_nsmul_powersetCard_two Ipos (fun X ↦ g X ^ 2),
        two_nsmul, two_mul]
      linarith [sum_sq_le_sq_sum_of_nonneg (Ipos.powersetCard 2) g (fun _ hX ↦ hg_nn hX)]
    have hp2 : ∑ i ∈ Ipos, ∑ j ∈ Ipos.erase i, u i * u j * (u i + u j) ≤ 2 * U * Q := by
      have hbound : ∑ i ∈ Ipos, ∑ j ∈ Ipos.erase i, u i * u j * (u i + u j) ≤
          ∑ i ∈ Ipos, ∑ j ∈ Ipos.erase i, u i * u j * U := by
        refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        have hj' : j ∈ Ipos := Finset.mem_of_mem_erase hj
        have hsub : ({i, j} : Finset (Fin (Fintype.card V))) ⊆ Ipos := fun k hk ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> assumption
        have hsum_le : u i + u j ≤ U := by
          rw [← Finset.sum_pair hij]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ hk _ ↦ hu_nn hk
        exact mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (hu_nn hi) (hu_nn hj'))
      have hconst : ∑ i ∈ Ipos, ∑ j ∈ Ipos.erase i, u i * u j * U = (2 * Q) * U := by
        simp_rw [← Finset.sum_mul, h2Q_sum]
      linarith
    rw [hdiff, hexp, h2Q_sum]; linarith
  rw [henergy]
  exact seidel_quartic_algebraic_step hn_real (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ hi ↦ hu_nn hi) (Finset.sum_nonneg fun _ hX ↦ hg_nn hX) hdef hD_le_t
    ((seidelSmallDeficit_nonneg G).trans hD_le_t) h2Q (hquartic_lb.trans hquartic_ub)

end SmallDeficitBound

/-! ### 5. Seidel Energy Lower Bound for `P₄` -/

section PathFour

/-- The four-vertex path graph `P₄` has Seidel energy at least `6` (in fact `2 + 2 √5`). -/
theorem seidelEnergy_pathGraph_four_ge : (6 : ℝ) ≤ (pathGraph 4).seidelEnergy := by
  let S : Matrix (Fin 4) (Fin 4) ℝ := (pathGraph 4).seidelMatrix ℝ
  have hmin : (S ^ 2 - 1) * (S ^ 2 - (5 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [S, Matrix.mul_apply, sq, Fin.sum_univ_four, seidelMatrix_apply, pathGraph_adj] <;>
      norm_num
  let hH := (pathGraph 4).isHermitian_seidelMatrix_real
  have heig_poly (i : Fin (Fintype.card (Fin 4))) :
      ((pathGraph 4).seidelEigenvalues i ^ 2 - 1) *
        ((pathGraph 4).seidelEigenvalues i ^ 2 - 5) = 0 := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 4)))
    let j : Fin 4 := e i
    have hj_ev : hH.eigenvalues j = (pathGraph 4).seidelEigenvalues i := by
      dsimp only [hH, Matrix.IsHermitian.eigenvalues, j, e]
      rw [Equiv.symm_apply_apply, seidelEigenvalues_def]
    let v : Fin 4 → ℝ := ⇑(hH.eigenvectorBasis j)
    have hv_ne : v ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero j)
    have hSv : S *ᵥ v = (pathGraph 4).seidelEigenvalues i • v := by
      simpa [S, v, hj_ev] using hH.mulVec_eigenvectorBasis j
    have hS2v : (S ^ 2) *ᵥ v = ((pathGraph 4).seidelEigenvalues i ^ 2) • v := by
      rw [sq, ← Matrix.mulVec_mulVec, hSv, Matrix.mulVec_smul, hSv, smul_smul, ← sq]
    have h5v : (S ^ 2 - (5 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ v =
        ((pathGraph 4).seidelEigenvalues i ^ 2 - 5) • v := by
      rw [Matrix.sub_mulVec, hS2v, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
    have hzero :
        (((S ^ 2 - 1) * (S ^ 2 - (5 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))) *ᵥ v) = 0 := by
      rw [hmin, Matrix.zero_mulVec]
    have heval :
        (((S ^ 2 - 1) * (S ^ 2 - (5 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))) *ᵥ v) =
          (((pathGraph 4).seidelEigenvalues i ^ 2 - 1) *
            ((pathGraph 4).seidelEigenvalues i ^ 2 - 5)) • v := by
      rw [← Matrix.mulVec_mulVec, h5v, Matrix.mulVec_smul, Matrix.sub_mulVec, hS2v,
        Matrix.one_mulVec]
      ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heval] at hzero
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv_ne
    have hk0 := congrFun hzero k
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk0
    exact (mul_eq_zero.mp hk0).resolve_right hk
  have hden : Real.sqrt 5 + 1 ≠ 0 := by positivity
  have h5_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h4_div : (4 : ℝ) / (Real.sqrt 5 + 1) = Real.sqrt 5 - 1 := by
    have hfac : (4 : ℝ) = (Real.sqrt 5 - 1) * (Real.sqrt 5 + 1) := by linear_combination -h5_sq
    rw [hfac, mul_div_cancel_right₀ _ hden]
  have habs_lin (i : Fin (Fintype.card (Fin 4))) :
      |(pathGraph 4).seidelEigenvalues i| =
        1 + ((pathGraph 4).seidelEigenvalues i ^ 2 - 1) / (Real.sqrt 5 + 1) := by
    set a : ℝ := |(pathGraph 4).seidelEigenvalues i|
    have ha_nn : 0 ≤ a := abs_nonneg _
    have ha_sq : a ^ 2 = (pathGraph 4).seidelEigenvalues i ^ 2 := sq_abs _
    rcases mul_eq_zero.mp (ha_sq ▸ heig_poly i) with h1 | h5
    · have ha1 : a = 1 := by nlinarith
      rw [← ha_sq, ha1]; norm_num
    · have ha5 : a ^ 2 = 5 := by linarith
      have ha_eq : a = Real.sqrt 5 := by rw [← Real.sqrt_sq ha_nn, ha5]
      rw [← ha_sq, ha5, ha_eq, show (5 : ℝ) - 1 = 4 by norm_num, h4_div]; ring
  have henergy : (pathGraph 4).seidelEnergy = 2 + 2 * Real.sqrt 5 := by
    rw [seidelEnergy_def]
    simp_rw [habs_lin, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
      (pathGraph 4).sum_seidelEigenvalues_sq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [show ((4 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) - 1) - (4 : ℕ) = 2 * (4 : ℝ) by norm_num,
      mul_div_assoc, h4_div]
    norm_num; ring
  linarith [Real.le_sqrt_of_sq_le (by norm_num : (2 : ℝ) ^ 2 ≤ 5)]

end PathFour

end Papers.arxiv_2109_04826
