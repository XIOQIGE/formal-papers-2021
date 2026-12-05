module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juanjo Rué, Maximilian Wötzel, "Normal
   limiting distributions for systems of linear equations in random sets", arXiv:2111.03526,
   https://arxiv.org/abs/2111.03526, DOI: https://doi.org/10.1016/j.laa.2022.05.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03526.RucinskiMoments

/-!
# Ruciński Subgraph-Count CLT: Dense and Constant-Probability Regimes

Formalizes Cases 1 (`0 < a < 1`) and 2 (`a = 1`, `n ^ 2 * (1 - p) → ∞`) of Ruciński's
subgraph-count central limit theorem for a finite nonempty isolated-free graph `G₀` on `W`
via graph-overlap component vertex-union counting, universal complement-product hitting-set bounds,
and a 4-tuple overlap bound for `disjointPairProdSum`, all under standard Lean axioms.

## Main declarations

* `tendstoInDistribution_stdRV_graphSubCount_of_tendsto_Ioo`: Case 1 Gaussian convergence along a
  subsequence with `(p (ψ k) : ℝ) → a ∈ (0, 1)`.
* `tendstoInDistribution_stdRV_graphSubCount_of_tendsto_one`: Case 2 Gaussian convergence along a
  subsequence with `(p (ψ k) : ℝ) → 1` and `n ^ 2 * (1 - (p n : ℝ)) → ∞`.

## Source correspondence

* `solutions-systems-draft_06.tex`, `\label{thm:rucinski}`
  (adapted from Ruciński 1988, Cases 1 and 2 via `\label{eq:moment_goal}`).

## Source notes

No source divergences.
-/

public section

namespace Papers.arxiv_2111_03526

open SimpleGraph Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Finset Nat ProbabilityTheory Topology

/-! ### 1. Graph-overlap components and vertex-union bounds -/

section GraphOverlapComponents

private def graphOverlapAdj {n k : ℕ} (χ : Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph)
    (i j : Fin k) : Prop :=
  i ≠ j ∧ ¬ Disjoint (subEdgeFinset (χ i)) (subEdgeFinset (χ j))

private lemma graphOverlapReach_symm {n k : ℕ} (χ : Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph)
    {i j : Fin k} (h : Relation.ReflTransGen (graphOverlapAdj χ) i j) :
    Relation.ReflTransGen (graphOverlapAdj χ) j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact (Relation.ReflTransGen.single ⟨hs.1.symm, fun d ↦ hs.2 d.symm⟩).trans ih

private def graphOverlapSetoid {n k : ℕ}
    (χ : Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph) : Setoid (Fin k) where
  r := Relation.ReflTransGen (graphOverlapAdj χ)
  iseqv := ⟨fun _ ↦ .refl, graphOverlapReach_symm χ, fun h1 h2 ↦ h1.trans h2⟩

private noncomputable def graphOverlapComponents {n k : ℕ}
    (χ : Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph) :
    Finpartition (Finset.univ : Finset (Fin k)) :=
  @Finpartition.ofSetoid _ _ _ (graphOverlapSetoid χ) (Classical.decRel _)

private lemma mem_part_iff_graphOverlapReach {n k : ℕ}
    (χ : Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph) {a b : Fin k} :
    b ∈ (graphOverlapComponents χ).part a ↔ Relation.ReflTransGen (graphOverlapAdj χ) a b :=
  @Finpartition.mem_part_ofSetoid_iff_rel _ _ a _ (graphOverlapSetoid χ) (Classical.decRel _) b

private lemma exists_edge_leaving_of_reach {α : Type*} {R : α → α → Prop}
    {S : Finset α} {a b : α} (ha : a ∈ S) (h : Relation.ReflTransGen R a b) :
    b ∉ S → ∃ u ∈ S, ∃ v ∉ S, R u v := by
  induction h with
  | refl => exact fun hb ↦ absurd ha hb
  | @tail c d _ hcd ih =>
    intro hd; by_cases hc : c ∈ S <;> [exact ⟨c, hc, d, hd, hcd⟩; exact ih hc]

private lemma card_vertUnion_le_of_component_aux {n k : ℕ} {W : Type*} [Fintype W] [Nonempty W]
    {G₀ : SimpleGraph W} (hno : ∀ w : W, ∃ u : W, G₀.Adj w u)
    {χ : Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph} (hχ : ∀ i, χ i ∈ copySubgraphs n G₀)
    {B : Finset (Fin k)} (hB : B ∈ (graphOverlapComponents χ).parts) :
    ∀ m : ℕ, m + 1 ≤ #B → ∃ S ⊆ B, #S = m + 1 ∧
      #(S.biUnion fun i ↦ subVertFinset (χ i)) ≤ (m + 1) * (Fintype.card W - 2) + 2 := by
  classical
  have hv₀ : 2 ≤ Fintype.card W := two_le_card_of_no_isolated hno
  intro m; induction m with
  | zero =>
    intro hm; obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < #B)
    refine ⟨{a}, Finset.singleton_subset_iff.mpr ha, Finset.card_singleton a, ?_⟩
    rw [Finset.singleton_biUnion, card_subVertFinset (hχ a)]; omega
  | succ m ih =>
    intro hm; obtain ⟨S, hSB, hScard, hSverts⟩ := ih (by omega)
    obtain ⟨b, hb⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨hSB, fun heq ↦ by subst heq; omega⟩)
    obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < #S)
    have hreach := (mem_part_iff_graphOverlapReach χ).mp
      (((graphOverlapComponents χ).part_eq_of_mem hB (hSB haS)).symm ▸ hb.1)
    obtain ⟨u, huS, v, hvS, huv⟩ := exists_edge_leaving_of_reach haS hreach hb.2
    have hvB : v ∈ B := ((graphOverlapComponents χ).part_eq_of_mem hB (hSB huS)) ▸
      (mem_part_iff_graphOverlapReach χ).mpr (Relation.ReflTransGen.single huv)
    refine ⟨insert v S, Finset.insert_subset_iff.mpr ⟨hvB, hSB⟩,
      by rw [Finset.card_insert_of_notMem hvS, hScard], ?_⟩
    obtain ⟨e, heu, hev⟩ := Finset.not_disjoint_iff.mp huv.2
    let V_S := S.biUnion fun i ↦ subVertFinset (χ i)
    have hS_le : #V_S ≤ (m + 1) * (Fintype.card W - 2) + 2 := hSverts
    have hinter : 2 ≤ #(subVertFinset (χ v) ∩ V_S) := (card_edgeVerts e).symm.trans_le
      (Finset.card_le_card (Finset.subset_inter (edgeVerts_subset_subVertFinset hev)
        ((edgeVerts_subset_subVertFinset heu).trans
          (Finset.subset_biUnion_of_mem (fun i ↦ subVertFinset (χ i)) huS))))
    have hcu := Finset.card_union_add_card_inter (subVertFinset (χ v)) V_S
    have hcard_v : #(subVertFinset (χ v)) = Fintype.card W := card_subVertFinset (hχ v)
    have hstep : (m + 1 + 1) * (Fintype.card W - 2) + 2 =
        (m + 1) * (Fintype.card W - 2) + Fintype.card W := by zify [hv₀]; ring
    rw [show (insert v S).biUnion (fun i ↦ subVertFinset (χ i)) =
      subVertFinset (χ v) ∪ V_S from Finset.biUnion_insert]; omega

private lemma card_vertUnion_le_sum_components {n k : ℕ} {W : Type*} [Fintype W] [Nonempty W]
    {G₀ : SimpleGraph W} (hno : ∀ w : W, ∃ u : W, G₀.Adj w u)
    {χ : Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph} (hχ : ∀ i, χ i ∈ copySubgraphs n G₀) :
    #(Finset.univ.biUnion fun i ↦ subVertFinset (χ i)) ≤
      k * (Fintype.card W - 2) + 2 * #(graphOverlapComponents χ).parts := by
  let C := graphOverlapComponents χ
  have hB_le (B : Finset (Fin k)) (hB : B ∈ C.parts) :
      #(B.biUnion fun i ↦ subVertFinset (χ i)) ≤ #B * (Fintype.card W - 2) + 2 := by
    have hB_pos : 1 ≤ #B := (C.nonempty_of_mem_parts hB).card_pos
    obtain ⟨S, hSB, hScard, hSverts⟩ :=
      card_vertUnion_le_of_component_aux hno hχ hB (#B - 1) (by omega)
    obtain rfl : S = B := Finset.eq_of_subset_of_card_le hSB (by omega)
    simpa [show #S - 1 + 1 = #S by omega] using hSverts
  have hcov : (Finset.univ : Finset (Fin k)).biUnion (fun i ↦ subVertFinset (χ i)) =
      C.parts.biUnion fun B ↦ B.biUnion fun i ↦ subVertFinset (χ i) := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ let ⟨B, hB, hiB⟩ := C.exists_mem (Finset.mem_univ i); ⟨B, hB, i, hiB, hi⟩,
      fun ⟨_, _, i, _, hi⟩ ↦ ⟨i, hi⟩⟩
  calc #(Finset.univ.biUnion fun i ↦ subVertFinset (χ i))
      = #(C.parts.biUnion fun B ↦ B.biUnion fun i ↦ subVertFinset (χ i)) := by rw [hcov]
    _ ≤ ∑ B ∈ C.parts, #(B.biUnion fun i ↦ subVertFinset (χ i)) := Finset.card_biUnion_le
    _ ≤ ∑ B ∈ C.parts, (#B * (Fintype.card W - 2) + 2) := Finset.sum_le_sum hB_le
    _ = k * (Fintype.card W - 2) + 2 * #C.parts := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, C.sum_card_parts, Finset.card_univ,
          Fintype.card_fin, Finset.sum_const, smul_eq_mul, mul_comm #C.parts 2]

private lemma two_le_card_part_of_mem_graphGoodTuple {W : Type*} {G₀ : SimpleGraph W} {n k : ℕ}
    {χ : Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph} (hχ : χ ∈ graphGoodTuple G₀ n k)
    {B : Finset (Fin k)} (hB : B ∈ (graphOverlapComponents χ).parts) : 2 ≤ #B := by
  obtain ⟨i, hiB⟩ := (graphOverlapComponents χ).nonempty_of_mem_parts hB
  obtain ⟨j, hji, hnd⟩ := (mem_graphGoodTuple.mp hχ).2 i
  have hjB : j ∈ B := ((graphOverlapComponents χ).part_eq_of_mem hB hiB) ▸
    (mem_part_iff_graphOverlapReach χ).mpr (Relation.ReflTransGen.single ⟨hji.symm, hnd⟩)
  exact (Finset.card_pair hji.symm).symm.trans_le
    (Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hiB, Finset.singleton_subset_iff.mpr hjB⟩))

private lemma card_graphOverlapComponents_le_half {W : Type*} {G₀ : SimpleGraph W} {n k : ℕ}
    {χ : Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph} (hχ : χ ∈ graphGoodTuple G₀ n k) :
    #(graphOverlapComponents χ).parts ≤ k / 2 := by
  have h2 : 2 * #(graphOverlapComponents χ).parts ≤ k := by
    calc 2 * #(graphOverlapComponents χ).parts
        = ∑ _B ∈ (graphOverlapComponents χ).parts, 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ B ∈ (graphOverlapComponents χ).parts, #B :=
          Finset.sum_le_sum fun B hB ↦ two_le_card_part_of_mem_graphGoodTuple hχ hB
      _ = k := by simpa [Fintype.card_fin] using (graphOverlapComponents χ).sum_card_parts
  omega

private lemma card_graphOverlapComponents_le_sub_one_of_mem_graphNonPaired {W : Type*}
    {G₀ : SimpleGraph W} {n t : ℕ} {χ : Fin (2 * t) → (⊤ : SimpleGraph (Fin n)).Subgraph}
    (hχ : χ ∈ graphNonPairedTuple G₀ n (2 * t)) :
    #(graphOverlapComponents χ).parts ≤ t - 1 := by
  let C := graphOverlapComponents χ
  have hgood := graphNonPairedTuple_subset_graphGoodTuple G₀ n (2 * t) hχ
  have hle : #C.parts ≤ t := by
    have hhalf : #C.parts ≤ (2 * t) / 2 := card_graphOverlapComponents_le_half hgood; omega
  have hne : #C.parts ≠ t := by
    intro heq
    have hcard_two : ∀ B ∈ C.parts, #B = 2 := fun B hB ↦ by
      have hge := two_le_card_part_of_mem_graphGoodTuple hgood hB; by_contra hne2
      have hrem : 2 * (t - 1) ≤ ∑ B' ∈ C.parts.erase B, #B' := by
        calc 2 * (t - 1) = ∑ _B' ∈ C.parts.erase B, 2 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hB, heq, smul_eq_mul, mul_comm]
          _ ≤ ∑ B' ∈ C.parts.erase B, #B' := Finset.sum_le_sum fun B' hB' ↦
              two_le_card_part_of_mem_graphGoodTuple hgood (Finset.mem_erase.mp hB').2
      have hsum_eq : ∑ B' ∈ C.parts, #B' = 2 * t := by
        simpa [Fintype.card_fin] using C.sum_card_parts
      rw [← Finset.add_sum_erase C.parts (fun B' ↦ #B') hB] at hsum_eq; omega
    refine (mem_graphNonPairedTuple.mp hχ).2 (mem_graphPairedTuple.mpr
      ⟨(mem_graphGoodTuple.mp hgood).1, fun i ↦ ?_⟩)
    obtain ⟨j₀, hj₀i, hj₀nd⟩ := (mem_graphGoodTuple.mp hgood).2 i
    refine ⟨j₀, ⟨hj₀i, hj₀nd⟩, fun j ⟨hji, hjnd⟩ ↦ ?_⟩; by_contra hjne
    have hj₀B : j₀ ∈ C.part i :=
      (mem_part_iff_graphOverlapReach χ).mpr (Relation.ReflTransGen.single ⟨hj₀i.symm, hj₀nd⟩)
    have hjB : j ∈ C.part i :=
      (mem_part_iff_graphOverlapReach χ).mpr (Relation.ReflTransGen.single ⟨hji.symm, hjnd⟩)
    have hsub : ({i, j₀, j} : Finset (Fin (2 * t))) ⊆ C.part i := by
      simp [Finset.insert_subset_iff, C.mem_part_self.mpr (Finset.mem_univ i), hj₀B, hjB]
    have h3 : #({i, j₀, j} : Finset (Fin (2 * t))) = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hj₀i.symm, hji.symm]),
        Finset.card_pair (Ne.symm hjne)]
    have hcard3 : 3 ≤ #(C.part i) := h3 ▸ Finset.card_le_card hsub
    have h2' := hcard_two (C.part i) (C.part_mem.mpr (Finset.mem_univ i)); omega
  change #C.parts ≤ t - 1; omega

private lemma card_graphOverlapComponents_le_minHitSetCard {n k : ℕ} {W : Type*} [Finite W]
    [Nonempty W] {G₀ : SimpleGraph W} (hno : ∀ w : W, ∃ u : W, G₀.Adj w u)
    {χ : Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph} (hχ : ∀ i, χ i ∈ copySubgraphs n G₀) :
    #(graphOverlapComponents χ).parts ≤ minHitSetCard (fun i ↦ subEdgeInt (χ i)) Finset.univ := by
  classical
  let C := graphOverlapComponents χ; let E : Fin k → Finset ℤ := fun i ↦ subEdgeInt (χ i)
  have hE_ne : ∀ i ∈ (Finset.univ : Finset (Fin k)), (E i).Nonempty := fun i _ ↦ by
    rw [← Finset.card_pos]; dsimp only [E]; rw [card_subEdgeInt, card_subEdgeFinset (hχ i)]
    exact one_le_card_edgeSet_of_no_isolated hno
  obtain ⟨H, hH_mem, hH_card⟩ := exists_card_eq_minHitSetCard (nonempty_hitSetFinset hE_ne)
  have hdisj : (C.parts : Set (Finset (Fin k))).PairwiseDisjoint (fun B ↦ H ∩ B.biUnion E) := by
    intro B₁ hB₁ B₂ hB₂ hBne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨i₁, hi₁B₁, hzi₁⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hz₁).2
    obtain ⟨i₂, hi₂B₂, hzi₂⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hz₂).2
    have hi_ne : i₁ ≠ i₂ := fun heq ↦ hBne (C.eq_of_mem_parts hB₁ hB₂ (heq ▸ hi₁B₁) hi₂B₂)
    have hi₂B₁ : i₂ ∈ B₁ := (C.part_eq_of_mem hB₁ hi₁B₁) ▸
      (mem_part_iff_graphOverlapReach χ).mpr (Relation.ReflTransGen.single
        ⟨hi_ne, (disjoint_subEdgeInt_iff).not.mp (Finset.not_disjoint_iff.mpr ⟨z, hzi₁, hzi₂⟩)⟩)
    exact hBne (C.eq_of_mem_parts hB₁ hB₂ hi₂B₁ hi₂B₂)
  have hcomp_pos : ∀ B ∈ C.parts, 1 ≤ #(H ∩ B.biUnion E) := fun B hB ↦ by
    obtain ⟨i, hiB⟩ := C.nonempty_of_mem_parts hB
    obtain ⟨z, hzH, hzi⟩ := Finset.not_disjoint_iff.mp
      ((mem_hitSetFinset.mp hH_mem).2 i (Finset.mem_univ i))
    exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hzH, Finset.mem_biUnion.mpr ⟨i, hiB, hzi⟩⟩⟩
  calc #C.parts = ∑ _B ∈ C.parts, 1 := by simp
    _ ≤ ∑ B ∈ C.parts, #(H ∩ B.biUnion E) := Finset.sum_le_sum hcomp_pos
    _ = #(C.parts.biUnion fun B ↦ H ∩ B.biUnion E) := (Finset.card_biUnion hdisj).symm
    _ ≤ #H := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left)
    _ = minHitSetCard E Finset.univ := hH_card

private lemma card_graphGoodTuple_filter_components_le {W : Type*} [Fintype W] [Nonempty W]
    (G₀ : SimpleGraph W) (hno : ∀ w : W, ∃ u : W, G₀.Adj w u)
    {k cMax : ℕ} (hk : 1 ≤ k) (hcMax : 1 ≤ cMax) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (#((graphGoodTuple G₀ n k).filter fun χ ↦ #(graphOverlapComponents χ).parts ≤ cMax) : ℝ) ≤
        C * (n : ℝ) ^ (k * (Fintype.card W - 2) + 2 * cMax) := by
  let M : ℕ := k * (Fintype.card W - 2) + 2 * cMax
  refine ⟨(M : ℝ) ^ (k * Fintype.card W), by positivity, fun n ↦ ?_⟩
  have hsub : (graphGoodTuple G₀ n k).filter (fun χ ↦ #(graphOverlapComponents χ).parts ≤ cMax) ⊆
      (Fintype.piFinset fun _ : Fin k ↦ copySubgraphs n G₀).filter fun χ ↦
        #(Finset.univ.biUnion fun i ↦ subVertFinset (χ i)) ≤ M := fun χ hχ ↦ by
    rw [Finset.mem_filter, mem_graphGoodTuple] at hχ; rw [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨hχ.1.1, (card_vertUnion_le_sum_components hno hχ.1.1).trans (by omega)⟩
  exact_mod_cast (Finset.card_le_card hsub).trans (card_tuple_vertUnion_le G₀ hk (by omega : 1 ≤ M))

private lemma card_graphNonPairedTuple_even_le {W : Type*} [Fintype W] [Nonempty W]
    (G₀ : SimpleGraph W) (hno : ∀ w : W, ∃ u : W, G₀.Adj w u) {t : ℕ} (ht : 2 ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (#(graphNonPairedTuple G₀ n (2 * t)) : ℝ) ≤
      C * (n : ℝ) ^ (t * (2 * Fintype.card W - 2) - 2) := by
  have hv₀ : 2 ≤ Fintype.card W := two_le_card_of_no_isolated hno
  obtain ⟨C, hC, hbound⟩ := card_graphGoodTuple_filter_components_le G₀ hno
    (k := 2 * t) (cMax := t - 1) (by omega) (by omega)
  have hexp : 2 * t * (Fintype.card W - 2) + 2 * (t - 1) = t * (2 * Fintype.card W - 2) - 2 := by
    have h2v : 2 ≤ 2 * Fintype.card W := by omega
    have h2tm : 2 ≤ t * (2 * Fintype.card W - 2) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left (2 * Fintype.card W - 2) (by omega))
    zify [hv₀, show 1 ≤ t by omega, h2v, h2tm]; ring
  rw [hexp] at hbound
  exact ⟨C, hC, fun n ↦ le_trans (Nat.cast_le.mpr (Finset.card_le_card fun χ hχ ↦
    Finset.mem_filter.mpr ⟨graphNonPairedTuple_subset_graphGoodTuple G₀ n (2 * t) hχ,
      card_graphOverlapComponents_le_sub_one_of_mem_graphNonPaired hχ⟩)) (hbound n)⟩

private lemma card_graphGoodTuple_odd_le {W : Type*} [Fintype W] [Nonempty W]
    (G₀ : SimpleGraph W) (hno : ∀ w : W, ∃ u : W, G₀.Adj w u) {t : ℕ} (ht : 1 ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (#(graphGoodTuple G₀ n (2 * t + 1)) : ℝ) ≤
      C * (n : ℝ) ^ ((2 * t + 1) * (Fintype.card W - 1) - 1) := by
  have hv₀ : 2 ≤ Fintype.card W := two_le_card_of_no_isolated hno
  obtain ⟨C, hC, hbound⟩ := card_graphGoodTuple_filter_components_le G₀ hno
    (k := 2 * t + 1) (cMax := t) (by omega) ht
  have hexp : (2 * t + 1) * (Fintype.card W - 2) + 2 * t =
      (2 * t + 1) * (Fintype.card W - 1) - 1 := by
    have hm1 : 1 ≤ (2 * t + 1) * (Fintype.card W - 1) := Nat.mul_pos (by omega) (by omega)
    zify [hv₀, show 1 ≤ Fintype.card W by omega, hm1]; ring
  rw [hexp] at hbound
  exact ⟨C, hC, fun n ↦ le_trans (Nat.cast_le.mpr (Finset.card_le_card fun χ hχ ↦
    Finset.mem_filter.mpr ⟨hχ,
      by simpa [Nat.add_div] using card_graphOverlapComponents_le_half hχ⟩)) (hbound n)⟩

end GraphOverlapComponents

/-! ### 2. Complement hitting-set moment bounds and variance lower bound -/

section MomentAndVarianceBounds

private lemma subEdgeInt_nonempty_of_mem_copySubgraphs {n : ℕ} {W : Type*} [Finite W] [Nonempty W]
    {G₀ : SimpleGraph W} (hno : ∀ w : W, ∃ u : W, G₀.Adj w u)
    {H : (⊤ : SimpleGraph (Fin n)).Subgraph} (hH : H ∈ copySubgraphs n G₀) :
    (subEdgeInt H).Nonempty := by
  rw [← Finset.card_pos, card_subEdgeInt, card_subEdgeFinset hH]
  exact one_le_card_edgeSet_of_no_isolated hno

private lemma minHitSetCard_subEdgeInt_mem_Icc {k n : ℕ} {W : Type*} [Finite W] [Nonempty W]
    {G₀ : SimpleGraph W} (hno : ∀ w : W, ∃ u : W, G₀.Adj w u) (hk : 1 ≤ k)
    {χ : Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph} (hχ : ∀ i, χ i ∈ copySubgraphs n G₀) :
    minHitSetCard (fun i ↦ subEdgeInt (χ i)) Finset.univ ∈ Finset.Icc 1 k := by
  classical
  have hE_ne : ∀ i ∈ (Finset.univ : Finset (Fin k)), (subEdgeInt (χ i)).Nonempty :=
    fun i _ ↦ subEdgeInt_nonempty_of_mem_copySubgraphs hno (hχ i)
  have hpos := minHitSetCard_pos ⟨⟨0, hk⟩, Finset.mem_univ _⟩ hE_ne
  choose z hz using fun i : Fin k ↦ hE_ne i (Finset.mem_univ i)
  have hH : (Finset.univ.image z) ∈ hitSetFinset (fun i ↦ subEdgeInt (χ i)) Finset.univ := by
    rw [mem_hitSetFinset]
    exact ⟨Finset.image_subset_iff.mpr fun i _ ↦
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz i⟩,
      fun i _ ↦ Finset.not_disjoint_iff.mpr
        ⟨z i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hz i⟩⟩
  exact Finset.mem_Icc.mpr ⟨hpos, (minHitSetCard_le_card hH).trans
    (Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin]))⟩

private lemma abs_integral_prod_subEdgeCentered_le {k n : ℕ} {W : Type*} [Finite W] [Nonempty W]
    (G₀ : SimpleGraph W) (hno : ∀ w : W, ∃ u : W, G₀.Adj w u)
    (p : unitInterval) {χ : Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph}
    (hχ : ∀ i, χ i ∈ copySubgraphs n G₀) :
    |∫ S, (∏ i : Fin k, subEdgeCentered p (subEdgeInt (χ i)) S) ∂randIntSet (edgeCard n) p| ≤
      (2 * ((Nat.card G₀.edgeSet : ℝ) + 1)) ^ (k * (Nat.card G₀.edgeSet + 1)) *
        (1 - (p : ℝ)) ^ minHitSetCard (fun i ↦ subEdgeInt (χ i)) Finset.univ := by
  classical
  have heq : (fun S ↦ ∏ i : Fin k, subEdgeCentered p (subEdgeInt (χ i)) S) =
      fun S ↦ (-1 : ℝ) ^ k * ∏ i : Fin k, subEdgeComplCentered p (subEdgeInt (χ i)) S :=
    funext fun S ↦ prod_subEdgeCentered_eq_neg_one_pow_compl p (fun i ↦ subEdgeInt (χ i)) S
  rw [heq, integral_const_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    integral_prod_subEdgeComplCentered_eq_sum]
  let e₀ : ℕ := Nat.card G₀.edgeSet; let E : Fin k → Finset ℤ := fun i ↦ subEdgeInt (χ i)
  have hE_ne : ∀ i ∈ (Finset.univ : Finset (Fin k)), (E i).Nonempty :=
    fun i _ ↦ subEdgeInt_nonempty_of_mem_copySubgraphs hno (hχ i)
  have hE_card : ∀ i : Fin k, #(E i) ≤ e₀ := fun i ↦ by
    dsimp only [E]; rw [card_subEdgeInt, card_subEdgeFinset (hχ i)]
  have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ J ∈ (Finset.univ : Finset (Fin k)).powerset,
      |(∏ j ∈ Jᶜ, (-(1 - (p : ℝ) ^ #(E j)))) *
          ∫ S, (∏ i ∈ J, (1 - subsetIndicator (E i) S)) ∂randIntSet (edgeCard n) p| ≤
        ((e₀ : ℝ) + 1) ^ k * (2 : ℝ) ^ (k * e₀) *
          (1 - (p : ℝ)) ^ minHitSetCard E Finset.univ := fun J _ ↦ by
    have h1 : |∏ j ∈ Jᶜ, (-(1 - (p : ℝ) ^ #(E j)))| ≤ (e₀ : ℝ) ^ #Jᶜ * (1 - (p : ℝ)) ^ #Jᶜ := by
      rw [Finset.abs_prod]
      calc ∏ j ∈ Jᶜ, |-(1 - (p : ℝ) ^ #(E j))|
          = ∏ j ∈ Jᶜ, (1 - (p : ℝ) ^ #(E j)) := Finset.prod_congr rfl fun j _ ↦ by
            rw [abs_neg, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ p.2.1 p.2.2))]
        _ ≤ ∏ _j ∈ Jᶜ, ((e₀ : ℝ) * (1 - (p : ℝ))) := Finset.prod_le_prod₀
            (fun j _ ↦ sub_nonneg.mpr (pow_le_one₀ p.2.1 p.2.2)) fun j _ ↦
              (one_sub_pow_le_nat_mul_one_sub p #(E j)).trans
                (mul_le_mul_of_nonneg_right (by exact_mod_cast hE_card j) hq0)
        _ = (e₀ : ℝ) ^ #Jᶜ * (1 - (p : ℝ)) ^ #Jᶜ := by rw [Finset.prod_const, mul_pow]
    have hI_nn : 0 ≤ ∫ S, (∏ i ∈ J, (1 - subsetIndicator (E i) S)) ∂randIntSet (edgeCard n) p :=
      integral_nonneg fun S ↦
        Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (subsetIndicator_le_one _ _)
    have hI_le : ∫ S, (∏ i ∈ J, (1 - subsetIndicator (E i) S)) ∂randIntSet (edgeCard n) p ≤
        (2 : ℝ) ^ (k * e₀) * (1 - (p : ℝ)) ^ minHitSetCard E J := by
      refine (integral_prod_one_sub_subsetIndicator_le p J E
        (fun i _ ↦ subEdgeInt_subset_intInterval (χ i))).trans ?_
      refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_) (pow_nonneg hq0 _)
      calc #(J.biUnion E) ≤ ∑ i ∈ J, #(E i) := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ J, e₀ := Finset.sum_le_sum fun i _ ↦ hE_card i
        _ ≤ k * e₀ := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right e₀ ((Finset.card_le_univ J).trans_eq (Finset.card_fin k))
    have hexp_ge : minHitSetCard E Finset.univ ≤ minHitSetCard E J + #Jᶜ := by
      rw [Finset.compl_eq_univ_sdiff]; exact minHitSetCard_le_card_add (Finset.subset_univ J) hE_ne
    have hq_pow : (1 - (p : ℝ)) ^ (minHitSetCard E J + #Jᶜ) ≤
        (1 - (p : ℝ)) ^ minHitSetCard E Finset.univ :=
      pow_le_pow_of_le_one hq0 (sub_le_self 1 p.2.1) hexp_ge
    have he_pow : (e₀ : ℝ) ^ #Jᶜ ≤ ((e₀ : ℝ) + 1) ^ k :=
      (pow_le_pow_left₀ (Nat.cast_nonneg e₀) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ e₀ from Nat.cast_nonneg e₀])
          ((Finset.card_le_univ Jᶜ).trans_eq (Finset.card_fin k)))
    rw [abs_mul, abs_of_nonneg hI_nn]
    calc _ ≤ ((e₀ : ℝ) ^ #Jᶜ * (1 - (p : ℝ)) ^ #Jᶜ) *
            ((2 : ℝ) ^ (k * e₀) * (1 - (p : ℝ)) ^ minHitSetCard E J) :=
          mul_le_mul h1 hI_le hI_nn (by positivity)
      _ = (e₀ : ℝ) ^ #Jᶜ * (2 : ℝ) ^ (k * e₀) * (1 - (p : ℝ)) ^ (minHitSetCard E J + #Jᶜ) := by
          rw [pow_add]; ring
      _ ≤ ((e₀ : ℝ) + 1) ^ k * (2 : ℝ) ^ (k * e₀) * (1 - (p : ℝ)) ^ minHitSetCard E Finset.univ :=
          mul_le_mul (mul_le_mul_of_nonneg_right he_pow (by positivity)) hq_pow
            (pow_nonneg hq0 _) (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 _)
  have h2_le : (2 : ℝ) ^ (k * e₀) ≤ (2 * ((e₀ : ℝ) + 1)) ^ (k * e₀) :=
    pow_le_pow_left₀ (by norm_num) (by linarith [show (0 : ℝ) ≤ e₀ from Nat.cast_nonneg e₀]) _
  calc (2 : ℝ) ^ k * (((e₀ : ℝ) + 1) ^ k * (2 : ℝ) ^ (k * e₀))
      = (2 * ((e₀ : ℝ) + 1)) ^ k * (2 : ℝ) ^ (k * e₀) := by rw [mul_pow]; ring
    _ ≤ (2 * ((e₀ : ℝ) + 1)) ^ k * (2 * ((e₀ : ℝ) + 1)) ^ (k * e₀) :=
        mul_le_mul_of_nonneg_left h2_le (by positivity)
    _ = (2 * ((e₀ : ℝ) + 1)) ^ (k * (e₀ + 1)) := by rw [← pow_add]; congr 1; ring

private lemma exists_variance_graphSubCount_lb {W : Type*} [Fintype W] [Nonempty W]
    (G₀ : SimpleGraph W) (hno : ∀ w : W, ∃ u : W, G₀.Adj w u) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : unitInterval,
      c₀ * (p : ℝ) ^ (2 * Nat.card G₀.edgeSet) * (1 - (p : ℝ)) *
          (n : ℝ) ^ (2 * Fintype.card W - 2) ≤
        Var[graphSubCount n G₀; randIntSet (edgeCard n) p] := by
  obtain ⟨c₀, hc₀, N₀, hN₀⟩ := exists_pos_mul_pow_le_card_singleEdgePairs G₀ hno
  refine ⟨c₀, hc₀, N₀, fun n hn p ↦ ?_⟩
  let S₂ := (Fintype.piFinset fun _ : Fin 2 ↦ copySubgraphs n G₀).filter fun y ↦
    ¬ Disjoint (subEdgeFinset (y 0)) (subEdgeFinset (y 1)) ∧
      #(subVertFinset (y 0) ∩ subVertFinset (y 1)) = 2
  have hS₂_sub : S₂ ⊆ graphGoodTuple G₀ n 2 := fun y hy ↦ by
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hy; rw [mem_graphGoodTuple]
    refine ⟨hy.1, fun i ↦ ?_⟩
    fin_cases i <;> [exact ⟨1, by decide, hy.2.1⟩; exact ⟨0, by decide, fun h ↦ hy.2.1 h.symm⟩]
  have hpair_lb : ∀ y ∈ S₂,
      (p : ℝ) ^ (2 * Nat.card G₀.edgeSet) * (1 - (p : ℝ)) ≤
        pairCov p (subEdgeInt (y 0)) (subEdgeInt (y 1)) := fun y hy ↦ by
    have hy' := Finset.mem_filter.mp hy; have hmem := Fintype.mem_piFinset.mp hy'.1
    have hcard : #(subEdgeInt (y 0)) + #(subEdgeInt (y 1)) - 1 ≤ 2 * Nat.card G₀.edgeSet := by
      rw [card_subEdgeInt, card_subEdgeInt, card_subEdgeFinset (hmem 0),
        card_subEdgeFinset (hmem 1)]; omega
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p.2.1 p.2.2 hcard)
      (sub_nonneg.mpr p.2.2)).trans
      (pow_mul_one_sub_le_pairCov p ((disjoint_subEdgeInt_iff).not.mpr hy'.2.1))
  calc c₀ * (p : ℝ) ^ (2 * Nat.card G₀.edgeSet) * (1 - (p : ℝ)) *
          (n : ℝ) ^ (2 * Fintype.card W - 2)
      = (p : ℝ) ^ (2 * Nat.card G₀.edgeSet) * (1 - (p : ℝ)) *
          (c₀ * (n : ℝ) ^ (2 * Fintype.card W - 2)) := by ring
    _ ≤ (p : ℝ) ^ (2 * Nat.card G₀.edgeSet) * (1 - (p : ℝ)) * (#S₂ : ℝ) :=
        mul_le_mul_of_nonneg_left (hN₀ n hn)
          (mul_nonneg (pow_nonneg p.2.1 _) (sub_nonneg.mpr p.2.2))
    _ = ∑ _y ∈ S₂, (p : ℝ) ^ (2 * Nat.card G₀.edgeSet) * (1 - (p : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ y ∈ S₂, pairCov p (subEdgeInt (y 0)) (subEdgeInt (y 1)) := Finset.sum_le_sum hpair_lb
    _ ≤ Var[graphSubCount n G₀; randIntSet (edgeCard n) p] :=
        sum_le_variance_graphSubCount p hS₂_sub

private lemma eventually_var_pos_of_q {W : Type*} [Fintype W] (G₀ : SimpleGraph W)
    (p : ℕ → unitInterval) {ψ : ℕ → ℕ} {c_v : ℝ} (hψ : StrictMono ψ) (hc_v : 0 < c_v)
    (hq_pos : ∀ᶠ k in atTop, 0 < 1 - (p (ψ k) : ℝ))
    (hVar_q : ∀ᶠ k in atTop,
      c_v * (1 - (p (ψ k) : ℝ)) * (ψ k : ℝ) ^ (2 * Fintype.card W - 2) ≤
        Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))]) :
    ∀ᶠ k in atTop, 0 < Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))] := by
  filter_upwards [hVar_q, hq_pos, hψ.tendsto_atTop.eventually (eventually_ge_atTop 1)] with
    k hlb hq hk1
  exact (mul_pos (mul_pos hc_v hq) (pow_pos (Nat.cast_pos.mpr hk1) _)).trans_le hlb

end MomentAndVarianceBounds

/-! ### 3. Four-tuple overlap bound and `disjointPairProdSum` convergence -/

section FourTupleOverlap

private noncomputable def mkFour {n : ℕ}
    (q : (Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph) ×
      (Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph)) :
    Fin 4 → (⊤ : SimpleGraph (Fin n)).Subgraph :=
  ![q.1 0, q.1 1, q.2 0, q.2 1]

private lemma mkFour_injective {n : ℕ} : Function.Injective (mkFour (n := n)) := fun _ _ h ↦
  Prod.ext (funext fun i ↦ by fin_cases i <;> [exact congrFun h 0; exact congrFun h 1])
    (funext fun i ↦ by fin_cases i <;> [exact congrFun h 2; exact congrFun h 3])

private lemma card_overlap_graphGoodTuple_two_le {W : Type*} [Fintype W] [Nonempty W]
    (G₀ : SimpleGraph W) (hno : ∀ w : W, ∃ u : W, G₀.Adj w u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (#(((graphGoodTuple G₀ n 2) ×ˢ (graphGoodTuple G₀ n 2)).filter fun q ↦
          ¬ Disjoint (subEdgeInt (q.1 0) ∪ subEdgeInt (q.1 1))
            (subEdgeInt (q.2 0) ∪ subEdgeInt (q.2 1))) : ℝ) ≤
        C * (n : ℝ) ^ (4 * Fintype.card W - 6) := by
  have hv₀ : 2 ≤ Fintype.card W := two_le_card_of_no_isolated hno
  obtain ⟨C, hC, hbound⟩ := card_graphGoodTuple_filter_components_le G₀ hno
    (k := 4) (cMax := 1) (by omega) (by omega)
  have hexp : 4 * (Fintype.card W - 2) + 2 * 1 = 4 * Fintype.card W - 6 := by
    zify [hv₀, show 6 ≤ 4 * Fintype.card W by omega]; ring
  rw [hexp] at hbound; refine ⟨C, hC, fun n ↦ ?_⟩
  let F_ovl := ((graphGoodTuple G₀ n 2) ×ˢ (graphGoodTuple G₀ n 2)).filter fun q ↦
    ¬ Disjoint (subEdgeInt (q.1 0) ∪ subEdgeInt (q.1 1))
      (subEdgeInt (q.2 0) ∪ subEdgeInt (q.2 1))
  let T_four := (graphGoodTuple G₀ n 4).filter fun χ ↦ #(graphOverlapComponents χ).parts ≤ 1
  have hovl (y : Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph) (hy : y ∈ graphGoodTuple G₀ n 2) :
      ¬ Disjoint (subEdgeFinset (y 0)) (subEdgeFinset (y 1)) := by
    obtain ⟨j, hj, hdj⟩ := (mem_graphGoodTuple.mp hy).2 0
    fin_cases j <;> [exact absurd rfl hj; exact hdj]
  have hmaps : Set.MapsTo (mkFour (n := n)) F_ovl T_four := fun q hq ↦ by
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
    have h1 := mem_graphGoodTuple.mp hq.1.1; have h2 := mem_graphGoodTuple.mp hq.1.2
    have hovl1 := hovl q.1 hq.1.1; have hovl2 := hovl q.2 hq.1.2
    have hgood4 : mkFour q ∈ graphGoodTuple G₀ n 4 := by
      rw [mem_graphGoodTuple]
      refine ⟨fun i ↦ by fin_cases i <;> [exact h1.1 0; exact h1.1 1; exact h2.1 0; exact h2.1 1],
        fun i ↦ by fin_cases i <;> [exact ⟨1, by decide, hovl1⟩;
          exact ⟨0, by decide, fun h ↦ hovl1 h.symm⟩; exact ⟨3, by decide, hovl2⟩;
          exact ⟨2, by decide, fun h ↦ hovl2 h.symm⟩]⟩
    have h01 : Relation.ReflTransGen (graphOverlapAdj (mkFour q)) 0 1 :=
      Relation.ReflTransGen.single ⟨by decide, hovl1⟩
    have h23 : Relation.ReflTransGen (graphOverlapAdj (mkFour q)) 2 3 :=
      Relation.ReflTransGen.single ⟨by decide, hovl2⟩
    have h32 := graphOverlapReach_symm _ h23
    have mk_step (a b : Fin 4) (hne : a ≠ b)
        (h : ¬ Disjoint (subEdgeInt (mkFour q a)) (subEdgeInt (mkFour q b))) :
        Relation.ReflTransGen (graphOverlapAdj (mkFour q)) a b :=
      Relation.ReflTransGen.single ⟨hne, (disjoint_subEdgeInt_iff).not.mp h⟩
    have h02 : Relation.ReflTransGen (graphOverlapAdj (mkFour q)) 0 2 := by
      have hor : ¬ Disjoint (subEdgeInt (q.1 0)) (subEdgeInt (q.2 0)) ∨
          ¬ Disjoint (subEdgeInt (q.1 0)) (subEdgeInt (q.2 1)) ∨
          ¬ Disjoint (subEdgeInt (q.1 1)) (subEdgeInt (q.2 0)) ∨
          ¬ Disjoint (subEdgeInt (q.1 1)) (subEdgeInt (q.2 1)) := by
        by_contra h; push Not at h
        exact hq.2 (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨h.1, h.2.1⟩,
            Finset.disjoint_union_right.mpr ⟨h.2.2.1, h.2.2.2⟩⟩)
      rcases hor with h00 | h01' | h10 | h11
      · exact mk_step 0 2 (by decide) h00
      · exact (mk_step 0 3 (by decide) h01').trans h32
      · exact h01.trans (mk_step 1 2 (by decide) h10)
      · exact (h01.trans (mk_step 1 3 (by decide) h11)).trans h32
    have h03 := h02.trans h23
    have hall : ∀ i : Fin 4, i ∈ (graphOverlapComponents (mkFour q)).part 0 := fun i ↦ by
      rw [mem_part_iff_graphOverlapReach]
      fin_cases i <;> [exact Relation.ReflTransGen.refl; exact h01; exact h02; exact h03]
    let Ccomp := graphOverlapComponents (mkFour q)
    have hparts_le : #Ccomp.parts ≤ 1 := (Finset.card_le_card fun B hB ↦ by
      obtain ⟨i, hiB⟩ := Ccomp.nonempty_of_mem_parts hB
      exact Finset.mem_singleton.mpr (Ccomp.eq_of_mem_parts hB
        (Ccomp.part_mem.mpr (Finset.mem_univ 0)) hiB (hall i))).trans
      (Finset.card_singleton _).le
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hgood4, hparts_le⟩)
  exact ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card_of_injOn mkFour hmaps
    (fun _ _ _ _ h ↦ mkFour_injective h))).trans (hbound n)

private lemma sum_overlap_pairCov_graph_le {W : Type*} [Fintype W] [Nonempty W]
    (G₀ : SimpleGraph W) (hno : ∀ w : W, ∃ u : W, G₀.Adj w u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ p : unitInterval,
      (∑ y₁ ∈ graphGoodTuple G₀ n 2, ∑ y₂ ∈ graphGoodTuple G₀ n 2,
        (if Disjoint (subEdgeInt (y₁ 0) ∪ subEdgeInt (y₁ 1))
            (subEdgeInt (y₂ 0) ∪ subEdgeInt (y₂ 1))
          then (0 : ℝ)
          else pairCov p (subEdgeInt (y₁ 0)) (subEdgeInt (y₁ 1)) *
            pairCov p (subEdgeInt (y₂ 0)) (subEdgeInt (y₂ 1)))) ≤
        C * (1 - (p : ℝ)) ^ 2 * (n : ℝ) ^ (4 * Fintype.card W - 6) := by
  let e₀ : ℕ := Nat.card G₀.edgeSet
  obtain ⟨C₄, hC₄, hbound⟩ := card_overlap_graphGoodTuple_two_le G₀ hno
  refine ⟨C₄ * (e₀ : ℝ) ^ 2, by positivity, fun n p ↦ ?_⟩
  let S₂ := graphGoodTuple G₀ n 2
  let V (y : Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph) := subEdgeInt (y 0) ∪ subEdgeInt (y 1)
  let w (y : Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph) :=
    pairCov p (subEdgeInt (y 0)) (subEdgeInt (y 1))
  have hw_le (y : Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph) (hy : y ∈ S₂) :
      w y ≤ (e₀ : ℝ) * (1 - (p : ℝ)) := by
    have hcard : #(subEdgeInt (y 0) ∩ subEdgeInt (y 1)) ≤ e₀ :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq
        (by rw [card_subEdgeInt, card_subEdgeFinset ((mem_graphGoodTuple.mp hy).1 0)])
    exact (pairCov_le_card_inter_mul_one_sub p _ _).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sub_nonneg.mpr p.2.2))
  let F_ovl := (S₂ ×ˢ S₂).filter fun q ↦ ¬ Disjoint (V q.1) (V q.2)
  have hsum_eq :
      (∑ y₁ ∈ S₂, ∑ y₂ ∈ S₂, if Disjoint (V y₁) (V y₂) then (0 : ℝ) else w y₁ * w y₂) =
        ∑ q ∈ F_ovl, w q.1 * w q.2 := by
    rw [← Finset.sum_product']; symm; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ by by_cases hd : Disjoint (V q.1) (V q.2) <;> simp [hd]
  rw [hsum_eq]
  calc ∑ q ∈ F_ovl, w q.1 * w q.2
      ≤ ∑ _q ∈ F_ovl, ((e₀ : ℝ) * (1 - (p : ℝ))) ^ 2 := Finset.sum_le_sum fun q hq ↦ by
        have hq' := Finset.mem_product.mp (Finset.mem_filter.mp hq).1; rw [sq]
        exact mul_le_mul (hw_le q.1 hq'.1) (hw_le q.2 hq'.2) (pairCov_nonneg _ _ _)
          (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr p.2.2))
    _ = (#F_ovl : ℝ) * ((e₀ : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
    _ ≤ (C₄ * (n : ℝ) ^ (4 * Fintype.card W - 6)) * ((e₀ : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right (hbound n) (by positivity)
    _ = C₄ * (e₀ : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 * (n : ℝ) ^ (4 * Fintype.card W - 6) := by ring

private lemma tendsto_const_mul_inv_atTop {f : ℕ → ℝ} (c : ℝ) (hf : Tendsto f atTop atTop) :
    Tendsto (fun k ↦ c * (f k)⁻¹) atTop (𝓝 0) := by
  simpa only [mul_zero, Pi.inv_apply] using (tendsto_const_nhds (x := c)).mul hf.inv_tendsto_atTop

private lemma tendsto_zero_of_abs_le_eventually {f g : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0)) (hle : ∀ᶠ k in atTop, |f k| ≤ g k) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hle.mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h)

private lemma ratio_sq_cancel {C c q n : ℝ} {t' A E : ℕ}
    (hq : q ≠ 0) (hn : n ≠ 0) (hexp : E * t' = A + 2) :
    (C * n ^ A * q ^ t') / (c * q * n ^ E) ^ t' = (C / c ^ t') * (n ^ 2)⁻¹ := by
  have hden : (c * q * n ^ E) ^ t' = (c ^ t' * n ^ 2) * (q ^ t' * n ^ A) := by
    rw [mul_pow, mul_pow, ← pow_mul, hexp, pow_add]; ring
  rw [hden, show C * n ^ A * q ^ t' = C * (q ^ t' * n ^ A) by ring,
    mul_div_mul_right _ _ (mul_ne_zero (pow_ne_zero t' hq) (pow_ne_zero A hn)),
    div_mul_eq_div_div, div_eq_mul_inv]

private lemma tendsto_disjointPairProdSum_div_variance_graph {W : Type*} [Fintype W] [Nonempty W]
    (G₀ : SimpleGraph W) (hno : ∀ w : W, ∃ u : W, G₀.Adj w u)
    (p : ℕ → unitInterval) {ψ : ℕ → ℕ} {c_v : ℝ} (hψ : StrictMono ψ) (hc_v : 0 < c_v)
    (hq_pos : ∀ᶠ k in atTop, 0 < 1 - (p (ψ k) : ℝ))
    (hVar_lb : ∀ᶠ k in atTop,
      c_v * (1 - (p (ψ k) : ℝ)) * (ψ k : ℝ) ^ (2 * Fintype.card W - 2) ≤
        Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))])
    (t : ℕ) :
    Tendsto (fun k ↦ disjointPairProdSum (graphGoodTuple G₀ (ψ k) 2)
        (fun y ↦ subEdgeInt (y 0) ∪ subEdgeInt (y 1))
        (fun y ↦ pairCov (p (ψ k)) (subEdgeInt (y 0)) (subEdgeInt (y 1))) (t + 2) /
      Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))] ^ (t + 2))
      atTop (𝓝 1) := by
  have hv₀ : 2 ≤ Fintype.card W := two_le_card_of_no_isolated hno
  let t' : ℕ := t + 2; let S₂ (k : ℕ) := graphGoodTuple G₀ (ψ k) 2
  let V_sup {n : ℕ} (y : Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph) :=
    subEdgeInt (y 0) ∪ subEdgeInt (y 1)
  let w (k : ℕ) (y : Fin 2 → (⊤ : SimpleGraph (Fin (ψ k))).Subgraph) :=
    pairCov (p (ψ k)) (subEdgeInt (y 0)) (subEdgeInt (y 1))
  let V (k : ℕ) := Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))]
  let D (k : ℕ) := disjointPairProdSum (S₂ k) V_sup (w k) t'
  have hVar_pos : ∀ᶠ k in atTop, 0 < V k :=
    eventually_var_pos_of_q G₀ p hψ hc_v hq_pos hVar_lb
  obtain ⟨C_ovl, hC_ovl, hovl_bound⟩ := sum_overlap_pairCov_graph_le G₀ hno
  have hdiff_tend : Tendsto (fun k ↦ 1 - D k / V k ^ t') atTop (𝓝 0) := by
    have hinv := tendsto_const_mul_inv_atTop ((t' : ℝ) ^ 2 * (C_ovl / c_v ^ 2))
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
    · filter_upwards [hVar_pos] with k hkV
      have hD_le : D k ≤ V k ^ t' := by
        dsimp only [D, V]; rw [variance_graphSubCount_eq_sum G₀ (ψ k) (p (ψ k))]
        exact disjointPairProdSum_le_pow (S₂ k) V_sup (fun _ _ ↦ pairCov_nonneg _ _ _) t'
      linarith [(div_le_one (pow_pos hkV t')).mpr hD_le]
    · filter_upwards [hVar_pos, hVar_lb, hq_pos,
        hψ.tendsto_atTop.eventually (eventually_ge_atTop 1)] with k hkV hlb hq hk1
      have hψ_pos : (0 : ℝ) < (ψ k : ℝ) := Nat.cast_pos.mpr hk1
      have hsub_le := pow_sub_disjointPairProdSum_le (S₂ k) V_sup
        (w := w k) (fun _ _ ↦ pairCov_nonneg _ _ _) t'
      rw [← variance_graphSubCount_eq_sum G₀ (ψ k) (p (ψ k))] at hsub_le
      have hV_t_pos : 0 < V k ^ t' := pow_pos hkV t'
      let ovl : ℝ := ∑ y₁ ∈ S₂ k, ∑ y₂ ∈ S₂ k,
        if Disjoint (V_sup y₁) (V_sup y₂) then (0 : ℝ) else w k y₁ * w k y₂
      have h1 : 1 - D k / V k ^ t' ≤ (t' : ℝ) ^ 2 * (ovl / V k ^ 2) := by
        rw [sub_div' hV_t_pos.ne', one_mul, div_le_iff₀ hV_t_pos]
        calc V k ^ t' - D k ≤ (t' : ℝ) ^ 2 * V k ^ (t' - 2) * ovl := hsub_le
          _ = (t' : ℝ) ^ 2 * (ovl / V k ^ 2) * (V k ^ (t' - 2) * V k ^ 2) := by
              conv_lhs => rw [← div_mul_cancel₀ ovl (pow_pos hkV 2).ne']
              ring
          _ = (t' : ℝ) ^ 2 * (ovl / V k ^ 2) * V k ^ t' := by
              rw [← pow_add, show t' - 2 + 2 = t' by omega]
      have hV2_lb := pow_le_pow_left₀ (by positivity) hlb 2
      have hden_pos : 0 < (c_v * (1 - (p (ψ k) : ℝ)) *
          (ψ k : ℝ) ^ (2 * Fintype.card W - 2)) ^ 2 := by positivity
      have h2 : ovl / V k ^ 2 ≤ (C_ovl / c_v ^ 2) * ((ψ k : ℝ) ^ 2)⁻¹ := by
        calc ovl / V k ^ 2
            ≤ (C_ovl * (ψ k : ℝ) ^ (4 * Fintype.card W - 6) * (1 - (p (ψ k) : ℝ)) ^ 2) /
                (c_v * (1 - (p (ψ k) : ℝ)) * (ψ k : ℝ) ^ (2 * Fintype.card W - 2)) ^ 2 :=
              (div_le_div₀ (by positivity) (hovl_bound (ψ k) (p (ψ k))) hden_pos hV2_lb).trans_eq
                (by ring)
          _ = (C_ovl / c_v ^ 2) * ((ψ k : ℝ) ^ 2)⁻¹ :=
              ratio_sq_cancel hq.ne' hψ_pos.ne' (by omega)
      exact h1.trans <| (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq
        (by dsimp only [Function.comp_apply]; ring)
  have h1_sub : (fun k ↦ D k / V k ^ t') = fun k ↦ 1 - (1 - D k / V k ^ t') := by ext k; ring
  change Tendsto (fun k ↦ D k / V k ^ t') atTop (𝓝 1)
  rw [h1_sub]; simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff_tend

end FourTupleOverlap

/-! ### 4. Shared moment assembly and hitting-set stratification helpers -/

section MomentHelpers

private lemma tendsto_even_moment_div_variance_of_rem {W : Type*} [Fintype W] [Nonempty W]
    (G₀ : SimpleGraph W) (hno : ∀ w : W, ∃ u : W, G₀.Adj w u)
    (p : ℕ → unitInterval) {ψ : ℕ → ℕ} {c_v : ℝ} (hψ : StrictMono ψ) (hc_v : 0 < c_v)
    (hq_pos : ∀ᶠ k in atTop, 0 < 1 - (p (ψ k) : ℝ))
    (hVar_q : ∀ᶠ k in atTop,
      c_v * (1 - (p (ψ k) : ℝ)) * (ψ k : ℝ) ^ (2 * Fintype.card W - 2) ≤
        Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))])
    (hrem : ∀ t' : ℕ, 2 ≤ t' →
      Tendsto (fun k ↦ (centralMoment (graphSubCount (ψ k) G₀) (2 * t')
          (randIntSet (edgeCard (ψ k)) (p (ψ k))) -
        ∑ χ ∈ graphPairedTuple G₀ (ψ k) (2 * t'),
          ∫ S, (∏ i : Fin (2 * t'), subEdgeCentered (p (ψ k)) (subEdgeInt (χ i)) S)
            ∂randIntSet (edgeCard (ψ k)) (p (ψ k))) /
        Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))] ^ t') atTop (𝓝 0))
    (t : ℕ) :
    Tendsto (fun k ↦ centralMoment (graphSubCount (ψ k) G₀) (2 * t)
        (randIntSet (edgeCard (ψ k)) (p (ψ k))) /
      Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))] ^ t)
      atTop (𝓝 (((2 * t)! : ℝ) / ((2 : ℝ) ^ t * (t ! : ℝ)))) := by
  have hVar_pos := eventually_var_pos_of_q G₀ p hψ hc_v hq_pos hVar_q
  rcases t with _ | _ | t
  · simp only [mul_zero, centralMoment, pow_zero, Pi.one_apply, integral_const, probReal_univ,
      smul_eq_mul, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    exact tendsto_const_nhds
  · rw [show (((2 * 1)! : ℝ) / ((2 : ℝ) ^ 1 * ((1 : ℕ)! : ℝ))) = 1 by norm_num]
    refine tendsto_const_nhds.congr' (hVar_pos.mono fun k hk ↦ ?_)
    dsimp only
    rw [show 2 * (0 + 1) = 2 by omega, show (0 + 1 : ℕ) = 1 by rfl,
      centralMoment_two_eq_variance (measurable_graphSubCount (ψ k) G₀).aemeasurable,
      pow_one, div_self hk.ne']
  · let t' : ℕ := t + 2
    let M (k : ℕ) := centralMoment (graphSubCount (ψ k) G₀) (2 * t')
      (randIntSet (edgeCard (ψ k)) (p (ψ k)))
    let P_sum (k : ℕ) := ∑ χ ∈ graphPairedTuple G₀ (ψ k) (2 * t'),
      ∫ S, (∏ i : Fin (2 * t'), subEdgeCentered (p (ψ k)) (subEdgeInt (χ i)) S)
        ∂randIntSet (edgeCard (ψ k)) (p (ψ k))
    let V (k : ℕ) := Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))]
    let D (k : ℕ) := disjointPairProdSum (graphGoodTuple G₀ (ψ k) 2)
      (fun y ↦ subEdgeInt (y 0) ∪ subEdgeInt (y 1))
      (fun y ↦ pairCov (p (ψ k)) (subEdgeInt (y 0)) (subEdgeInt (y 1))) t'
    have hD_tend := tendsto_disjointPairProdSum_div_variance_graph G₀ hno p hψ hc_v hq_pos hVar_q t
    have hM_split (k : ℕ) : M k / V k ^ t' =
        (M k - P_sum k) / V k ^ t' +
          (#(fpfInvolutionFinset (2 * t')) : ℝ) * (D k / V k ^ t') := by
      dsimp only [M, P_sum, V, D]; rw [sum_graphPairedTuple_integral_eq G₀ (ψ k) t' (p (ψ k))]; ring
    change Tendsto (fun k ↦ M k / V k ^ t') atTop
      (𝓝 (((2 * t')! : ℝ) / ((2 : ℝ) ^ t' * (t' ! : ℝ))))
    simp_rw [hM_split]; rw [← card_fpfInvolutionFinset_two_mul_real t']
    simpa only [zero_add, mul_one] using
      (hrem t' (by omega)).add (hD_tend.const_mul (#(fpfInvolutionFinset (2 * t')) : ℝ))

private lemma abs_sum_abs_div_le {α : Type*} {s : Finset α} {f : α → ℝ} {a b V : ℝ}
    (hb : 0 < b) (hVb : b ≤ V) (hf : ∑ x ∈ s, |f x| ≤ a) :
    |(∑ x ∈ s, |f x|) / V| ≤ a / b := by
  rw [abs_div, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    abs_of_pos (hb.trans_le hVb)]
  exact div_le_div₀ ((Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans hf) hf hb hVb

private lemma sum_abs_integral_filter_minHitSetCard_le {k n r m : ℕ} {C : ℝ} {W : Type*}
    [Finite W] [Nonempty W] (G₀ : SimpleGraph W) (hno : ∀ w : W, ∃ u : W, G₀.Adj w u)
    (p : unitInterval) {T : Finset (Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph)}
    (hT : T ⊆ graphGoodTuple G₀ n k) {s : ℕ} (hrs : r ≤ s)
    (hF_card : (#(T.filter fun χ ↦
        minHitSetCard (fun i ↦ subEdgeInt (χ i)) Finset.univ = s) : ℝ) ≤ C * (n : ℝ) ^ m) :
    (∑ χ ∈ T.filter (fun χ ↦ minHitSetCard (fun i ↦ subEdgeInt (χ i)) Finset.univ = s),
      |∫ S, (∏ i : Fin k, subEdgeCentered p (subEdgeInt (χ i)) S)
        ∂randIntSet (edgeCard n) p|) ≤
      (2 * ((Nat.card G₀.edgeSet : ℝ) + 1)) ^ (k * (Nat.card G₀.edgeSet + 1)) *
        C * (n : ℝ) ^ m * (1 - (p : ℝ)) ^ r := by
  let C_mom : ℝ := (2 * ((Nat.card G₀.edgeSet : ℝ) + 1)) ^ (k * (Nat.card G₀.edgeSet + 1))
  let F_s := T.filter fun χ ↦ minHitSetCard (fun i ↦ subEdgeInt (χ i)) Finset.univ = s
  have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hq_pow := pow_le_pow_of_le_one hq0 (sub_le_self 1 p.2.1) hrs
  calc ∑ χ ∈ F_s, |∫ S, (∏ i : Fin k, subEdgeCentered p (subEdgeInt (χ i)) S)
        ∂randIntSet (edgeCard n) p|
      ≤ ∑ _χ ∈ F_s, C_mom * (1 - (p : ℝ)) ^ r := Finset.sum_le_sum fun χ hχ ↦ by
        have hχ' := Finset.mem_filter.mp hχ
        have hb := abs_integral_prod_subEdgeCentered_le G₀ hno p
          (mem_graphGoodTuple.mp (hT hχ'.1)).1
        rw [hχ'.2] at hb; exact hb.trans (mul_le_mul_of_nonneg_left hq_pow (by positivity))
    _ = (#F_s : ℝ) * (C_mom * (1 - (p : ℝ)) ^ r) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C * (n : ℝ) ^ m) * (C_mom * (1 - (p : ℝ)) ^ r) :=
        mul_le_mul_of_nonneg_right hF_card (mul_nonneg (by positivity) (pow_nonneg hq0 _))
    _ = C_mom * C * (n : ℝ) ^ m * (1 - (p : ℝ)) ^ r := by ring

private lemma sum_abs_integral_filter_minHitSetCard_le_of_components {k n m : ℕ} {C : ℝ}
    {W : Type*} [Finite W] [Nonempty W] (G₀ : SimpleGraph W)
    (hno : ∀ w : W, ∃ u : W, G₀.Adj w u) (p : unitInterval)
    {T : Finset (Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph)}
    (hT : T ⊆ graphGoodTuple G₀ n k) {s : ℕ}
    (hcomp : (#((graphGoodTuple G₀ n k).filter
        fun χ ↦ #(graphOverlapComponents χ).parts ≤ s) : ℝ) ≤ C * (n : ℝ) ^ m) :
    (∑ χ ∈ T.filter (fun χ ↦ minHitSetCard (fun i ↦ subEdgeInt (χ i)) Finset.univ = s),
      |∫ S, (∏ i : Fin k, subEdgeCentered p (subEdgeInt (χ i)) S)
        ∂randIntSet (edgeCard n) p|) ≤
      (2 * ((Nat.card G₀.edgeSet : ℝ) + 1)) ^ (k * (Nat.card G₀.edgeSet + 1)) *
        C * (n : ℝ) ^ m * (1 - (p : ℝ)) ^ s := by
  refine sum_abs_integral_filter_minHitSetCard_le G₀ hno p hT le_rfl ?_
  refine (Nat.cast_le.mpr (Finset.card_le_card fun χ hχ ↦ ?_)).trans hcomp
  rw [Finset.mem_filter] at hχ ⊢
  exact ⟨hT hχ.1, hχ.2 ▸ card_graphOverlapComponents_le_minHitSetCard hno
    (mem_graphGoodTuple.mp (hT hχ.1)).1⟩

private lemma tendsto_sum_div_of_minHitSetCard_Icc {k : ℕ} {W : Type*} [Finite W] [Nonempty W]
    (G₀ : SimpleGraph W) (hno : ∀ w : W, ∃ u : W, G₀.Adj w u) (hk : 1 ≤ k)
    (p : ℕ → unitInterval) (ψ : ℕ → ℕ)
    (T : ∀ k', Finset (Fin k → (⊤ : SimpleGraph (Fin (ψ k'))).Subgraph))
    (hT : ∀ k', T k' ⊆ graphGoodTuple G₀ (ψ k') k)
    (D : ℕ → ℝ) (hD_pos : ∀ᶠ k' in atTop, 0 < D k')
    (hterm : ∀ s ∈ Finset.Icc 1 k, Tendsto (fun k' ↦
      (∑ χ ∈ (T k').filter (fun χ ↦
          minHitSetCard (fun i ↦ subEdgeInt (χ i)) Finset.univ = s),
        |∫ S, (∏ i : Fin k, subEdgeCentered (p (ψ k')) (subEdgeInt (χ i)) S)
          ∂randIntSet (edgeCard (ψ k')) (p (ψ k'))|) / D k') atTop (𝓝 0)) :
    Tendsto (fun k' ↦ (∑ χ ∈ T k', ∫ S, (∏ i : Fin k,
      subEdgeCentered (p (ψ k')) (subEdgeInt (χ i)) S)
      ∂randIntSet (edgeCard (ψ k')) (p (ψ k'))) / D k') atTop (𝓝 0) := by
  classical
  refine tendsto_zero_of_abs_le_eventually
    (by simpa only [Finset.sum_const_zero] using tendsto_finsetSum _ hterm) ?_
  filter_upwards [hD_pos] with k' hk'
  have hpart : T k' = (Finset.Icc 1 k).biUnion fun s ↦
      (T k').filter fun χ ↦ minHitSetCard (fun i ↦ subEdgeInt (χ i)) Finset.univ = s := by
    ext χ; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hχ ↦ ⟨minHitSetCard (fun i ↦ subEdgeInt (χ i)) Finset.univ,
      minHitSetCard_subEdgeInt_mem_Icc hno hk (mem_graphGoodTuple.mp (hT k' hχ)).1, hχ, rfl⟩,
      fun ⟨_, _, hχ, _⟩ ↦ hχ⟩
  have hdisj : (Finset.Icc 1 k : Set ℕ).PairwiseDisjoint (fun s ↦
      (T k').filter fun χ ↦ minHitSetCard (fun i ↦ subEdgeInt (χ i)) Finset.univ = s) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [abs_div, abs_of_pos hk']
  calc |∑ χ ∈ T k', ∫ S, (∏ i : Fin k, subEdgeCentered (p (ψ k')) (subEdgeInt (χ i)) S)
          ∂randIntSet (edgeCard (ψ k')) (p (ψ k'))| / D k'
      ≤ (∑ χ ∈ T k', |∫ S, (∏ i : Fin k, subEdgeCentered (p (ψ k')) (subEdgeInt (χ i)) S)
          ∂randIntSet (edgeCard (ψ k')) (p (ψ k'))|) / D k' :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hk'.le
    _ = _ := by conv_lhs => rw [hpart, Finset.sum_biUnion hdisj, Finset.sum_div]

private lemma sqrt_var_pow_lb {c q n V : ℝ} {v₀ k_m : ℕ}
    (hc : 0 < c) (hq : 0 < q) (hn : 0 < n) (hv₀ : 2 ≤ v₀) (hlb : c * q * n ^ (2 * v₀ - 2) ≤ V) :
    0 < (Real.sqrt c * Real.sqrt q * n ^ (v₀ - 1)) ^ k_m ∧
      (Real.sqrt c * Real.sqrt q * n ^ (v₀ - 1)) ^ k_m ≤ (Real.sqrt V) ^ k_m := by
  have hsqrt : Real.sqrt (c * q * n ^ (2 * v₀ - 2)) =
      Real.sqrt c * Real.sqrt q * n ^ (v₀ - 1) := by
    rw [show 2 * v₀ - 2 = (v₀ - 1) * 2 by omega, Real.sqrt_mul (mul_nonneg hc.le hq.le),
      Real.sqrt_mul hc.le, pow_mul, Real.sqrt_sq (pow_nonneg hn.le _)]
  refine ⟨by positivity, ?_⟩
  rw [← hsqrt]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hlb) _

private lemma tendsto_first_moment_div_sqrt_zero {W : Type*} (G₀ : SimpleGraph W)
    (p : ℕ → unitInterval) (ψ : ℕ → ℕ) :
    Tendsto (fun k ↦ centralMoment (graphSubCount (ψ k) G₀) (2 * 0 + 1)
        (randIntSet (edgeCard (ψ k)) (p (ψ k))) /
      (Real.sqrt Var[graphSubCount (ψ k) G₀;
        randIntSet (edgeCard (ψ k)) (p (ψ k))]) ^ (2 * 0 + 1)) atTop (𝓝 0) := by
  have hzero (k : ℕ) : centralMoment (graphSubCount (ψ k) G₀) (2 * 0 + 1)
      (randIntSet (edgeCard (ψ k)) (p (ψ k))) = 0 := by
    rw [mul_zero, zero_add, centralMoment_graphSubCount_eq_sum, graphGoodTuple_one,
      Finset.sum_empty]
  simp_rw [hzero, zero_div]; exact tendsto_const_nhds

private lemma abs_centralMoment_odd_le_card_good {W : Type*}
    (G₀ : SimpleGraph W) (n t : ℕ) (p : unitInterval) :
    |centralMoment (graphSubCount n G₀) (2 * t + 1) (randIntSet (edgeCard n) p)| ≤
      (#(graphGoodTuple G₀ n (2 * t + 1)) : ℝ) := by
  have h := abs_centralMoment_graphSubCount_sub_paired_le G₀ n (2 * t + 1) p
  rw [graphPairedTuple_odd, Finset.sum_empty, sub_zero] at h
  exact h.trans (Nat.cast_le.mpr
    (Finset.card_le_card (graphNonPairedTuple_subset_graphGoodTuple _ _ _)))

private lemma even_one_ratio_eq {C c q n : ℝ} {t' s A E : ℕ}
    (hq : q ≠ 0) (hn : n ≠ 0) (hst : s ≤ t') (hexp : E * t' = A + 2 * (t' - s)) :
    (C * n ^ A * q ^ s) / (c * q * n ^ E) ^ t' = (C / c ^ t') * ((n ^ 2 * q) ^ (t' - s))⁻¹ := by
  have hqt : q ^ t' = q ^ s * q ^ (t' - s) := by rw [← pow_add, Nat.add_sub_of_le hst]
  have hnE : (n ^ E) ^ t' = n ^ A * (n ^ 2) ^ (t' - s) := by
    rw [← pow_mul, hexp, pow_add, pow_mul]
  have hden : (c * q * n ^ E) ^ t' = (c ^ t' * (n ^ 2 * q) ^ (t' - s)) * (q ^ s * n ^ A) := by
    rw [mul_pow, mul_pow, hqt, hnE, mul_pow]; ring
  rw [hden, show C * n ^ A * q ^ s = C * (q ^ s * n ^ A) by ring,
    mul_div_mul_right _ _ (mul_ne_zero (pow_ne_zero s hq) (pow_ne_zero A hn)),
    div_mul_eq_div_div, div_eq_mul_inv]

private lemma odd_one_lo_ratio_eq {C c q n : ℝ} {t' s A E : ℕ}
    (hq : 0 < q) (hn : 0 < n) (hst : s ≤ t')
    (hexp : E * (2 * t' + 1) = A + (2 * (t' - s) + 1)) :
    (C * n ^ A * q ^ s) / (Real.sqrt c * Real.sqrt q * n ^ E) ^ (2 * t' + 1) =
      (C / (Real.sqrt c) ^ (2 * t' + 1)) *
        ((n ^ 2 * q) ^ (t' - s) * Real.sqrt (n ^ 2 * q))⁻¹ := by
  have hq_km : (Real.sqrt q) ^ (2 * t' + 1) = q ^ s * q ^ (t' - s) * Real.sqrt q := by
    rw [pow_succ, pow_mul, Real.sq_sqrt hq.le, ← pow_add, Nat.add_sub_of_le hst]
  have hn_km : (n ^ E) ^ (2 * t' + 1) = n ^ A * (n ^ 2) ^ (t' - s) * n := by
    rw [← pow_mul, hexp, pow_add, pow_succ, pow_mul]; ring
  have hsqX : Real.sqrt (n ^ 2 * q) = n * Real.sqrt q := by
    rw [Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn.le]
  have hden : (Real.sqrt c * Real.sqrt q * n ^ E) ^ (2 * t' + 1) =
      ((Real.sqrt c) ^ (2 * t' + 1) * ((n ^ 2 * q) ^ (t' - s) * Real.sqrt (n ^ 2 * q))) *
        (q ^ s * n ^ A) := by rw [mul_pow, mul_pow, hq_km, hn_km, hsqX, mul_pow]; ring
  rw [hden, show C * n ^ A * q ^ s = C * (q ^ s * n ^ A) by ring,
    mul_div_mul_right _ _ (mul_ne_zero (pow_ne_zero s hq.ne') (pow_ne_zero A hn.ne')),
    div_mul_eq_div_div, div_eq_mul_inv]

private lemma odd_one_hi_ratio_eq {C c q n : ℝ} {t' A E : ℕ}
    (hq : 0 < q) (hn : 0 < n) (hexp : E * (2 * t' + 1) = A + 1) :
    (C * n ^ A * q ^ (t' + 1)) / (Real.sqrt c * Real.sqrt q * n ^ E) ^ (2 * t' + 1) =
      (C / (Real.sqrt c) ^ (2 * t' + 1)) * Real.sqrt q * n⁻¹ := by
  have hq1 : q ^ (t' + 1) = q ^ t' * (Real.sqrt q * Real.sqrt q) := by
    rw [pow_succ, Real.mul_self_sqrt hq.le]
  have hnum : C * n ^ A * q ^ (t' + 1) =
      (C * Real.sqrt q) * (q ^ t' * Real.sqrt q * n ^ A) := by rw [hq1]; ring
  have hq_km : (Real.sqrt q) ^ (2 * t' + 1) = q ^ t' * Real.sqrt q := by
    rw [pow_succ, pow_mul, Real.sq_sqrt hq.le]
  have hn_km : (n ^ E) ^ (2 * t' + 1) = n ^ A * n := by rw [← pow_mul, hexp, pow_add, pow_one]
  have hden : (Real.sqrt c * Real.sqrt q * n ^ E) ^ (2 * t' + 1) =
      ((Real.sqrt c) ^ (2 * t' + 1) * n) * (q ^ t' * Real.sqrt q * n ^ A) := by
    rw [mul_pow, mul_pow, hq_km, hn_km]; ring
  have hrem : q ^ t' * Real.sqrt q * n ^ A ≠ 0 := by positivity
  rw [hnum, hden, mul_div_mul_right _ _ hrem, div_mul_eq_div_div, div_eq_mul_inv]; ring

end MomentHelpers

/-! ### 5. Case 1: Constant limit probability `0 < a < 1` -/

section CaseConstantP

private lemma tendsto_even_moment_div_variance_Ioo {W : Type*} [Fintype W] [Nonempty W]
    (G₀ : SimpleGraph W) (hno : ∀ w : W, ∃ u : W, G₀.Adj w u)
    (p : ℕ → unitInterval) {ψ : ℕ → ℕ} {c_v : ℝ} (hψ : StrictMono ψ) (hc_v : 0 < c_v)
    (hq_pos : ∀ᶠ k in atTop, 0 < 1 - (p (ψ k) : ℝ))
    (hVar_const : ∀ᶠ k in atTop,
      c_v * (ψ k : ℝ) ^ (2 * Fintype.card W - 2) ≤
        Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))])
    (hVar_q : ∀ᶠ k in atTop,
      c_v * (1 - (p (ψ k) : ℝ)) * (ψ k : ℝ) ^ (2 * Fintype.card W - 2) ≤
        Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))])
    (t : ℕ) :
    Tendsto (fun k ↦ centralMoment (graphSubCount (ψ k) G₀) (2 * t)
        (randIntSet (edgeCard (ψ k)) (p (ψ k))) /
      Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))] ^ t)
      atTop (𝓝 (((2 * t)! : ℝ) / ((2 : ℝ) ^ t * (t ! : ℝ)))) := by
  have hv₀ : 2 ≤ Fintype.card W := two_le_card_of_no_isolated hno
  refine tendsto_even_moment_div_variance_of_rem G₀ hno p hψ hc_v hq_pos hVar_q (fun t' ht' ↦ ?_) t
  obtain ⟨C_np, hC_np, hnp_bound⟩ := card_graphNonPairedTuple_even_le G₀ hno ht'
  refine tendsto_zero_of_abs_le_eventually (tendsto_const_mul_inv_atTop (C_np / c_v ^ t')
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop))) ?_
  filter_upwards [hVar_const, hψ.tendsto_atTop.eventually (eventually_ge_atTop 1)] with k hlb hk1
  have hψ_pos : (0 : ℝ) < (ψ k : ℝ) := Nat.cast_pos.mpr hk1
  have hV_lb := pow_le_pow_left₀ (by positivity) hlb t'
  have hden_pos : 0 < (c_v * (ψ k : ℝ) ^ (2 * Fintype.card W - 2)) ^ t' := by positivity
  have hexp : (2 * Fintype.card W - 2) * t' = (t' * (2 * Fintype.card W - 2) - 2) + 2 := by
    have : 2 ≤ t' * (2 * Fintype.card W - 2) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    rw [mul_comm]; omega
  rw [abs_div, abs_of_pos (hden_pos.trans_le hV_lb)]
  refine (div_le_div₀ (by positivity) ((abs_centralMoment_graphSubCount_sub_paired_le
    G₀ (ψ k) (2 * t') (p (ψ k))).trans (hnp_bound (ψ k))) hden_pos hV_lb).trans_eq ?_
  simpa only [one_pow, mul_one, Function.comp_apply] using
    ratio_sq_cancel one_ne_zero hψ_pos.ne' hexp

private lemma tendsto_odd_moment_div_sqrt_variance_Ioo {W : Type*} [Fintype W] [Nonempty W]
    (G₀ : SimpleGraph W) (hno : ∀ w : W, ∃ u : W, G₀.Adj w u)
    (p : ℕ → unitInterval) {ψ : ℕ → ℕ} {c_v : ℝ} (hψ : StrictMono ψ) (hc_v : 0 < c_v)
    (hVar_const : ∀ᶠ k in atTop,
      c_v * (ψ k : ℝ) ^ (2 * Fintype.card W - 2) ≤
        Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))])
    (t : ℕ) :
    Tendsto (fun k ↦ centralMoment (graphSubCount (ψ k) G₀) (2 * t + 1)
        (randIntSet (edgeCard (ψ k)) (p (ψ k))) /
      (Real.sqrt Var[graphSubCount (ψ k) G₀;
        randIntSet (edgeCard (ψ k)) (p (ψ k))]) ^ (2 * t + 1)) atTop (𝓝 0) := by
  have hv₀ : 2 ≤ Fintype.card W := two_le_card_of_no_isolated hno
  rcases t with _ | t
  · exact tendsto_first_moment_div_sqrt_zero G₀ p ψ
  · let t' : ℕ := t + 1
    obtain ⟨C_odd, hC_odd, hodd_bound⟩ := card_graphGoodTuple_odd_le G₀ hno (t := t') (by omega)
    refine tendsto_zero_of_abs_le_eventually (tendsto_const_mul_inv_atTop
      (C_odd / (Real.sqrt c_v) ^ (2 * t' + 1))
      (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop)) ?_
    filter_upwards [hVar_const, hψ.tendsto_atTop.eventually (eventually_ge_atTop 1)] with k hlb hk1
    have hψ_pos : (0 : ℝ) < (ψ k : ℝ) := Nat.cast_pos.mpr hk1
    obtain ⟨hden_pos, hden_lb⟩ := sqrt_var_pow_lb hc_v zero_lt_one hψ_pos hv₀
      (k_m := 2 * t' + 1) (by simpa using hlb)
    simp only [Real.sqrt_one, mul_one] at hden_pos hden_lb
    have hexp : (Fintype.card W - 1) * (2 * t' + 1) =
        ((2 * t' + 1) * (Fintype.card W - 1) - 1) + 1 := by
      have : 1 ≤ (2 * t' + 1) * (Fintype.card W - 1) := Nat.mul_pos (by omega) (by omega)
      rw [mul_comm]; omega
    rw [abs_div, abs_of_pos (hden_pos.trans_le hden_lb)]
    refine (div_le_div₀ (by positivity) ((abs_centralMoment_odd_le_card_good G₀ (ψ k) t'
      (p (ψ k))).trans (hodd_bound (ψ k))) hden_pos hden_lb).trans_eq ?_
    simpa only [one_pow, Real.sqrt_one, mul_one, Function.comp_apply] using
      odd_one_hi_ratio_eq zero_lt_one hψ_pos hexp

/-- **Case 1 (`0 < a < 1`) central limit theorem**: for any finite nonempty isolated-free graph
`G₀` and any subsequence `(ψ k)` along which `(p (ψ k) : ℝ) → a ∈ (0, 1)`, the standardized
subgraph copy count converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_stdRV_graphSubCount_of_tendsto_Ioo
    {W : Type*} [Finite W] [Nonempty W] (G₀ : SimpleGraph W)
    (hno : ∀ w : W, ∃ u : W, G₀.Adj w u)
    (p : ℕ → unitInterval) {ψ : ℕ → ℕ} {a : ℝ}
    (hψ : StrictMono ψ) (ha0 : 0 < a) (ha1 : a < 1)
    (hp : Tendsto (fun k ↦ (p (ψ k) : ℝ)) atTop (𝓝 a)) :
    TendstoInDistribution
      (fun k ↦ stdRV (graphSubCount (ψ k) G₀) (randIntSet (edgeCard (ψ k)) (p (ψ k))))
      atTop id (fun k ↦ randIntSet (edgeCard (ψ k)) (p (ψ k))) (gaussianReal 0 1) := by
  have : Fintype W := Fintype.ofFinite W
  let e₀ : ℕ := Nat.card G₀.edgeSet
  obtain ⟨c₀, hc₀, N₀, hN₀⟩ := exists_variance_graphSubCount_lb G₀ hno
  let c_v : ℝ := c₀ * (a ^ (2 * e₀) * (1 - a) / 2)
  have hc_v : 0 < c_v := mul_pos hc₀ (div_pos (mul_pos (pow_pos ha0 _) (sub_pos.mpr ha1)) two_pos)
  have hev_p : ∀ᶠ k in atTop,
      a ^ (2 * e₀) * (1 - a) / 2 ≤ (p (ψ k) : ℝ) ^ (2 * e₀) * (1 - (p (ψ k) : ℝ)) := by
    have hlt : a ^ (2 * e₀) * (1 - a) / 2 < a ^ (2 * e₀) * (1 - a) := by
      linarith [mul_pos (pow_pos ha0 (2 * e₀)) (sub_pos.mpr ha1)]
    exact (((hp.pow (2 * e₀)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hp)).eventually
      (Ioi_mem_nhds hlt)).mono fun _ h ↦ h.le
  have hq_pos : ∀ᶠ k in atTop, 0 < 1 - (p (ψ k) : ℝ) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hp).eventually (Ioi_mem_nhds (sub_pos.mpr ha1))
  have hVar_const : ∀ᶠ k in atTop, c_v * (ψ k : ℝ) ^ (2 * Fintype.card W - 2) ≤
      Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))] := by
    filter_upwards [hev_p, hψ.tendsto_atTop.eventually (eventually_ge_atTop N₀)] with k hpk hk
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpk hc₀.le)
      (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_
    simpa only [mul_assoc] using hN₀ (ψ k) hk (p (ψ k))
  have hVar_q : ∀ᶠ k in atTop,
      c_v * (1 - (p (ψ k) : ℝ)) * (ψ k : ℝ) ^ (2 * Fintype.card W - 2) ≤
        Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))] :=
    hVar_const.mono fun k hlb ↦ (mul_le_mul_of_nonneg_right
      (by simpa using mul_le_mul_of_nonneg_left (sub_le_self 1 (p (ψ k)).2.1) hc_v.le)
      (pow_nonneg (Nat.cast_nonneg _) _)).trans hlb
  have hVar_pos := eventually_var_pos_of_q G₀ p hψ hc_v hq_pos hVar_q
  exact tendstoInDistribution_stdRV_graphSubCount_of_moment_goal G₀ ψ p hVar_pos
    (tendsto_even_moment_div_variance_Ioo G₀ hno p hψ hc_v hq_pos hVar_const hVar_q)
    (tendsto_odd_moment_div_sqrt_variance_Ioo G₀ hno p hψ hc_v hVar_const)

end CaseConstantP

/-! ### 6. Case 2: Dense limit probability `a = 1` with `n ^ 2 * (1 - p) → ∞` -/

section CaseDenseP

private lemma tendsto_even_moment_div_variance_one {W : Type*} [Fintype W] [Nonempty W]
    (G₀ : SimpleGraph W) (hno : ∀ w : W, ∃ u : W, G₀.Adj w u)
    (p : ℕ → unitInterval) {ψ : ℕ → ℕ} {c_v : ℝ} (hψ : StrictMono ψ) (hc_v : 0 < c_v)
    (hnq_comp : Tendsto (fun k : ℕ ↦ (ψ k : ℝ) ^ 2 * (1 - (p (ψ k) : ℝ))) atTop atTop)
    (hq_pos : ∀ᶠ k in atTop, 0 < 1 - (p (ψ k) : ℝ))
    (hVar_q : ∀ᶠ k in atTop,
      c_v * (1 - (p (ψ k) : ℝ)) * (ψ k : ℝ) ^ (2 * Fintype.card W - 2) ≤
        Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))])
    (t : ℕ) :
    Tendsto (fun k ↦ centralMoment (graphSubCount (ψ k) G₀) (2 * t)
        (randIntSet (edgeCard (ψ k)) (p (ψ k))) /
      Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))] ^ t)
      atTop (𝓝 (((2 * t)! : ℝ) / ((2 : ℝ) ^ t * (t ! : ℝ)))) := by
  classical
  have hv₀ : 2 ≤ Fintype.card W := two_le_card_of_no_isolated hno
  refine tendsto_even_moment_div_variance_of_rem G₀ hno p hψ hc_v hq_pos hVar_q (fun t' ht' ↦ ?_) t
  let V (k : ℕ) := Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))]
  have hdiff (k : ℕ) : centralMoment (graphSubCount (ψ k) G₀) (2 * t')
        (randIntSet (edgeCard (ψ k)) (p (ψ k))) -
      ∑ χ ∈ graphPairedTuple G₀ (ψ k) (2 * t'), ∫ S, (∏ i : Fin (2 * t'),
        subEdgeCentered (p (ψ k)) (subEdgeInt (χ i)) S) ∂randIntSet (edgeCard (ψ k)) (p (ψ k)) =
      ∑ χ ∈ graphNonPairedTuple G₀ (ψ k) (2 * t'), ∫ S, (∏ i : Fin (2 * t'),
        subEdgeCentered (p (ψ k)) (subEdgeInt (χ i)) S)
        ∂randIntSet (edgeCard (ψ k)) (p (ψ k)) := by
    rw [centralMoment_graphSubCount_eq_sum, ← sum_graphPairedTuple_add_nonPaired G₀ (ψ k) (2 * t')]
    ring
  simp_rw [hdiff]
  let C_mom : ℝ := (2 * ((Nat.card G₀.edgeSet : ℝ) + 1)) ^ ((2 * t') * (Nat.card G₀.edgeSet + 1))
  refine tendsto_sum_div_of_minHitSetCard_Icc G₀ hno (by omega) p ψ
    (fun k ↦ graphNonPairedTuple G₀ (ψ k) (2 * t'))
    (fun k ↦ graphNonPairedTuple_subset_graphGoodTuple G₀ (ψ k) (2 * t')) (fun k ↦ V k ^ t')
    ((eventually_var_pos_of_q G₀ p hψ hc_v hq_pos hVar_q).mono fun _ hk ↦ pow_pos hk t') ?_
  intro s hs; have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  by_cases hst : s ≤ t' - 1
  · obtain ⟨C_s, _, hs_bound⟩ := card_graphGoodTuple_filter_components_le G₀ hno
      (k := 2 * t') (cMax := s) (by omega) hs1
    refine tendsto_zero_of_abs_le_eventually
      (tendsto_const_mul_inv_atTop (C_mom * C_s / c_v ^ t') hnq_comp) ?_
    filter_upwards [hVar_q, hq_pos, hnq_comp.eventually (eventually_ge_atTop 1),
      hψ.tendsto_atTop.eventually (eventually_ge_atTop 1)] with k hlb hq hX1 hk1
    have hψ_pos : (0 : ℝ) < (ψ k : ℝ) := Nat.cast_pos.mpr hk1
    have hden_pos : 0 < (c_v * (1 - (p (ψ k) : ℝ)) *
        (ψ k : ℝ) ^ (2 * Fintype.card W - 2)) ^ t' := by positivity
    have hexp_n : (2 * Fintype.card W - 2) * t' =
        (2 * t' * (Fintype.card W - 2) + 2 * s) + 2 * (t' - s) := by
      have : 2 ≤ 2 * Fintype.card W := by omega
      zify [hv₀, this, show s ≤ t' by omega]; ring
    refine (abs_sum_abs_div_le hden_pos (pow_le_pow_left₀ (by positivity) hlb t')
      (sum_abs_integral_filter_minHitSetCard_le_of_components G₀ hno (p (ψ k))
        (graphNonPairedTuple_subset_graphGoodTuple G₀ (ψ k) (2 * t')) (hs_bound (ψ k)))).trans ?_
    rw [even_one_ratio_eq hq.ne' hψ_pos.ne' (by omega) hexp_n]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (by linarith) (le_self_pow₀ hX1 (by omega))) (by positivity)
  · obtain ⟨C_np, _, hnp_bound⟩ := card_graphNonPairedTuple_even_le G₀ hno ht'
    refine tendsto_zero_of_abs_le_eventually
      (tendsto_const_mul_inv_atTop (C_mom * C_np / c_v ^ t')
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop))) ?_
    filter_upwards [hVar_q, hq_pos, hψ.tendsto_atTop.eventually (eventually_ge_atTop 1)] with
      k hlb hq hk1
    have hψ_pos : (0 : ℝ) < (ψ k : ℝ) := Nat.cast_pos.mpr hk1
    have hden_pos : 0 < (c_v * (1 - (p (ψ k) : ℝ)) *
        (ψ k : ℝ) ^ (2 * Fintype.card W - 2)) ^ t' := by positivity
    have hexp : (2 * Fintype.card W - 2) * t' = (t' * (2 * Fintype.card W - 2) - 2) + 2 := by
      have : 2 ≤ t' * (2 * Fintype.card W - 2) :=
        le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      rw [mul_comm]; omega
    refine (abs_sum_abs_div_le hden_pos (pow_le_pow_left₀ (by positivity) hlb t')
      (sum_abs_integral_filter_minHitSetCard_le G₀ hno (p (ψ k))
        (graphNonPairedTuple_subset_graphGoodTuple G₀ (ψ k) (2 * t')) (by omega : t' ≤ s)
        ((Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans
          (hnp_bound (ψ k))))).trans_eq ?_
    exact ratio_sq_cancel hq.ne' hψ_pos.ne' hexp

private lemma tendsto_odd_moment_div_sqrt_variance_one {W : Type*} [Fintype W] [Nonempty W]
    (G₀ : SimpleGraph W) (hno : ∀ w : W, ∃ u : W, G₀.Adj w u)
    (p : ℕ → unitInterval) {ψ : ℕ → ℕ} {c_v : ℝ} (hψ : StrictMono ψ) (hc_v : 0 < c_v)
    (hp : Tendsto (fun k ↦ (p (ψ k) : ℝ)) atTop (𝓝 1))
    (hnq_comp : Tendsto (fun k : ℕ ↦ (ψ k : ℝ) ^ 2 * (1 - (p (ψ k) : ℝ))) atTop atTop)
    (hq_pos : ∀ᶠ k in atTop, 0 < 1 - (p (ψ k) : ℝ))
    (hVar_q : ∀ᶠ k in atTop,
      c_v * (1 - (p (ψ k) : ℝ)) * (ψ k : ℝ) ^ (2 * Fintype.card W - 2) ≤
        Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))])
    (t : ℕ) :
    Tendsto (fun k ↦ centralMoment (graphSubCount (ψ k) G₀) (2 * t + 1)
        (randIntSet (edgeCard (ψ k)) (p (ψ k))) /
      (Real.sqrt Var[graphSubCount (ψ k) G₀;
        randIntSet (edgeCard (ψ k)) (p (ψ k))]) ^ (2 * t + 1)) atTop (𝓝 0) := by
  classical
  have hv₀ : 2 ≤ Fintype.card W := two_le_card_of_no_isolated hno
  rcases t with _ | t
  · exact tendsto_first_moment_div_sqrt_zero G₀ p ψ
  · let t' : ℕ := t + 1; let k_m : ℕ := 2 * t' + 1
    let C_mom : ℝ := (2 * ((Nat.card G₀.edgeSet : ℝ) + 1)) ^ (k_m * (Nat.card G₀.edgeSet + 1))
    let V (k : ℕ) := Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))]
    simp_rw [centralMoment_graphSubCount_eq_sum]
    refine tendsto_sum_div_of_minHitSetCard_Icc G₀ hno (by omega) p ψ
      (fun k ↦ graphGoodTuple G₀ (ψ k) k_m) (fun _ ↦ Finset.Subset.rfl)
      (fun k ↦ (Real.sqrt (V k)) ^ k_m)
      ((eventually_var_pos_of_q G₀ p hψ hc_v hq_pos hVar_q).mono fun _ hk ↦
        pow_pos (Real.sqrt_pos.mpr hk) _) ?_
    intro s hs; have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    by_cases hst : s ≤ t'
    · obtain ⟨C_s, _, hs_bound⟩ := card_graphGoodTuple_filter_components_le G₀ hno
        (k := k_m) (cMax := s) (by omega) hs1
      refine tendsto_zero_of_abs_le_eventually (tendsto_const_mul_inv_atTop
        (C_mom * C_s / (Real.sqrt c_v) ^ k_m) (Real.tendsto_sqrt_atTop.comp hnq_comp)) ?_
      filter_upwards [hVar_q, hq_pos, hnq_comp.eventually (eventually_ge_atTop 1),
        hψ.tendsto_atTop.eventually (eventually_ge_atTop 1)] with k hlb hq hX1 hk1
      have hψ_pos : (0 : ℝ) < (ψ k : ℝ) := Nat.cast_pos.mpr hk1
      obtain ⟨hden_pos, hden_lb⟩ := sqrt_var_pow_lb hc_v hq hψ_pos hv₀ (k_m := k_m) hlb
      have hexp_n : (Fintype.card W - 1) * (2 * t' + 1) =
          (k_m * (Fintype.card W - 2) + 2 * s) + (2 * (t' - s) + 1) := by
        dsimp only [k_m]; zify [hv₀, show 1 ≤ Fintype.card W by omega, hst]; ring
      have hX_pos : 0 < Real.sqrt ((ψ k : ℝ) ^ 2 * (1 - (p (ψ k) : ℝ))) := by positivity
      refine (abs_sum_abs_div_le hden_pos hden_lb
        (sum_abs_integral_filter_minHitSetCard_le_of_components G₀ hno (p (ψ k))
          Finset.Subset.rfl (hs_bound (ψ k)))).trans ?_
      rw [odd_one_lo_ratio_eq hq hψ_pos hst hexp_n]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ hX_pos (le_mul_of_one_le_left hX_pos.le (one_le_pow₀ hX1))) (by positivity)
    · obtain ⟨C_odd, _, hodd_bound⟩ := card_graphGoodTuple_odd_le G₀ hno (t := t') (by omega)
      have hq0 : Tendsto (fun k ↦ 1 - (p (ψ k) : ℝ)) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
      refine tendsto_zero_of_abs_le_eventually (by
        simpa only [Real.sqrt_zero, mul_zero] using
          (tendsto_const_nhds (x := C_mom * C_odd / (Real.sqrt c_v) ^ k_m)).mul hq0.sqrt) ?_
      filter_upwards [hVar_q, hq_pos, hψ.tendsto_atTop.eventually (eventually_ge_atTop 1)] with
        k hlb hq hk1
      have hψ_pos : (0 : ℝ) < (ψ k : ℝ) := Nat.cast_pos.mpr hk1
      obtain ⟨hden_pos, hden_lb⟩ := sqrt_var_pow_lb hc_v hq hψ_pos hv₀ (k_m := k_m) hlb
      have hexp : (Fintype.card W - 1) * (2 * t' + 1) = (k_m * (Fintype.card W - 1) - 1) + 1 := by
        dsimp only [k_m]
        have : 1 ≤ (2 * t' + 1) * (Fintype.card W - 1) := Nat.mul_pos (by omega) (by omega)
        rw [mul_comm]; omega
      refine (abs_sum_abs_div_le hden_pos hden_lb
        (sum_abs_integral_filter_minHitSetCard_le G₀ hno (p (ψ k)) Finset.Subset.rfl
          (by omega : t' + 1 ≤ s) ((Nat.cast_le.mpr (Finset.card_le_card
            (Finset.filter_subset _ _))).trans (hodd_bound (ψ k))))).trans ?_
      rw [odd_one_hi_ratio_eq hq hψ_pos hexp]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ (ψ k : ℝ) by exact_mod_cast hk1)) (by positivity)

/-- **Case 2 (`a = 1`, `n ^ 2 * (1 - p) → ∞`) central limit theorem**: for any finite nonempty
isolated-free graph `G₀` and any subsequence `(ψ k)` along which `(p (ψ k) : ℝ) → 1`, assuming
`n ^ 2 * (1 - (p n : ℝ)) → ∞`, the standardized subgraph copy count converges in distribution
to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_stdRV_graphSubCount_of_tendsto_one
    {W : Type*} [Finite W] [Nonempty W] (G₀ : SimpleGraph W)
    (hno : ∀ w : W, ∃ u : W, G₀.Adj w u)
    (p : ℕ → unitInterval) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ)
    (hp : Tendsto (fun k ↦ (p (ψ k) : ℝ)) atTop (𝓝 1))
    (hnq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop) :
    TendstoInDistribution
      (fun k ↦ stdRV (graphSubCount (ψ k) G₀) (randIntSet (edgeCard (ψ k)) (p (ψ k))))
      atTop id (fun k ↦ randIntSet (edgeCard (ψ k)) (p (ψ k))) (gaussianReal 0 1) := by
  have : Fintype W := Fintype.ofFinite W
  let e₀ : ℕ := Nat.card G₀.edgeSet
  obtain ⟨c₀, hc₀, N₀, hN₀⟩ := exists_variance_graphSubCount_lb G₀ hno
  let c_v : ℝ := c₀ * (1 / 2 : ℝ) ^ (2 * e₀)
  have hc_v : 0 < c_v := by positivity
  have hnq_comp : Tendsto (fun k : ℕ ↦ (ψ k : ℝ) ^ 2 * (1 - (p (ψ k) : ℝ))) atTop atTop :=
    hnq.comp hψ.tendsto_atTop
  have hq_pos : ∀ᶠ k in atTop, 0 < 1 - (p (ψ k) : ℝ) := by
    filter_upwards [hnq_comp.eventually (eventually_ge_atTop 1)] with k hk
    have hsq_nn : 0 ≤ (ψ k : ℝ) ^ 2 := sq_nonneg _; nlinarith
  have hev_p : ∀ᶠ k in atTop, (1 / 2 : ℝ) ≤ (p (ψ k) : ℝ) :=
    (hp.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun _ h ↦ h.le
  have hVar_q : ∀ᶠ k in atTop,
      c_v * (1 - (p (ψ k) : ℝ)) * (ψ k : ℝ) ^ (2 * Fintype.card W - 2) ≤
        Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))] := by
    filter_upwards [hev_p, hψ.tendsto_atTop.eventually (eventually_ge_atTop N₀)] with k hpk hk
    have hle : c_v * (1 - (p (ψ k) : ℝ)) * (ψ k : ℝ) ^ (2 * Fintype.card W - 2) ≤
        c₀ * (p (ψ k) : ℝ) ^ (2 * e₀) * (1 - (p (ψ k) : ℝ)) *
          (ψ k : ℝ) ^ (2 * Fintype.card W - 2) := by
      dsimp [c_v]; have := pow_le_pow_left₀ (by norm_num) hpk (2 * e₀)
      gcongr; exact sub_nonneg.mpr (p (ψ k)).2.2
    exact hle.trans (hN₀ (ψ k) hk (p (ψ k)))
  have hVar_pos := eventually_var_pos_of_q G₀ p hψ hc_v hq_pos hVar_q
  exact tendstoInDistribution_stdRV_graphSubCount_of_moment_goal G₀ ψ p hVar_pos
    (tendsto_even_moment_div_variance_one G₀ hno p hψ hc_v hnq_comp hq_pos hVar_q)
    (tendsto_odd_moment_div_sqrt_variance_one G₀ hno p hψ hc_v hp hnq_comp hq_pos hVar_q)

end CaseDenseP

end Papers.arxiv_2111_03526
