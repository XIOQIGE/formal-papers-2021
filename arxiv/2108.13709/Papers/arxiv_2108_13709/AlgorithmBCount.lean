module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Sanitt, John Talbot, "The density
   Tur\'an problem for hypergraphs", arXiv:2108.13709, https://arxiv.org/abs/2108.13709.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.GenDyckDescent
public import PaperLib.Combinatorics.LatticePath.GenDyckHeight
public import Papers.arxiv_2108_13709.LowerBound
public import Papers.arxiv_2108_13709.AlgorithmB

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Algorithm (B) Counting Inequality and Non-Regular Density Bound (`arXiv:2108.13709`)

Formalization of the leaf-parent edge-fiber counting bound (`algB_counting_ineq`), the
height-bounded growth constant `algBConst`, and the second inequality of Theorem `main:thm`
(`criticalEdgeDensity_le_of_algB`, proving `d_crit(H) ≤ 1 - 1 / (β(k, h) * (Δ(H) - 1))` for any
connected non-`Δ`-regular `k`-uniform hypergraph `H` with `2 ≤ k`) from Section 1 (lines 102–105)
and Section `proof:sec` (lines 381–400) of Adam Sanitt and John Talbot, *"The density Turán problem
for hypergraphs"* (`arXiv:2108.13709`).

## Main declarations

- **Counting inequality**: `Papers.arxiv_2108_13709.algB_counting_ineq_of_orderTop`,
  `Papers.arxiv_2108_13709.algB_counting_ineq`.
- **Theorem `main:thm` (second inequality)**: `Papers.arxiv_2108_13709.algBConst`,
  `Papers.arxiv_2108_13709.algBConst_def`,
  `Papers.arxiv_2108_13709.one_le_algBConst`,
  `Papers.arxiv_2108_13709.criticalEdgeDensity_le_of_algB`.

## Source correspondence

- `arxiv.tex`:
  - Section `proof:sec` (lines 381–397): `algB_counting_ineq_of_orderTop`, `algB_counting_ineq`.
  - Section 1, Theorem `main:thm` (lines 102–105) and Section `proof:sec` (lines 388–400):
    `algBConst`, `criticalEdgeDensity_le_of_algB`.

## Formalization Notes

None.

Proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2108_13709

open Finset Function
open TauCeti (UniformHypergraph)
open TauCeti.UniformHypergraph

/-! ### Parent-edge fiber bounds and Algorithm (B) counting inequality -/

section CountingBound

open Combinatorics

variable {k : ℕ} {V : Type*} [LinearOrder V]

private noncomputable def candEdges (H : UniformHypergraph k V) (T : SkeletonTree H) :
    Finset (Finset V) :=
  @dite _ (2 ≤ #T.verts) (Classical.propDecidable _)
    (fun _ ↦ @Finset.filter (Finset V)
      (fun e ↦ ∀ p : T.verts, T.graph.Adj ⟨T.minLeaf, T.minLeaf_mem_verts⟩ p → p.1 ∉ e)
      (Classical.decPred _) (H.incEdges T.minLeaf))
    (fun _ ↦ H.incEdges T.minLeaf)

private lemma candEdges_subset_edges {H : UniformHypergraph k V} {T : SkeletonTree H}
    {e : Finset V} (he : e ∈ candEdges H T) : e ∈ H.edges := by
  dsimp only [candEdges] at he
  split_ifs at he
  · exact (mem_incEdges_iff.mp ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he).1).1
  · exact (mem_incEdges_iff.mp he).1

private lemma card_candEdges_le [Fintype V] [Nonempty V] {H : UniformHypergraph k V}
    {T : SkeletonTree H} {top : V} (htop : top ∈ T.verts)
    (htop_deg : H.degree top < H.maxDegree) : #(candEdges H T) ≤ H.maxDegree - 1 := by
  dsimp only [candEdges]
  split_ifs with h2
  · obtain ⟨p, hp, -⟩ :=
      T.existsUnique_adj_of_mem_leaves h2 T.minLeaf_mem_verts T.minLeaf_mem_leaves
    rcases skeletonGraph_adj.mp (T.le_primal hp) with ⟨-, e₀, he₀, hi_e₀, hp_e₀⟩
    have hsub : @Finset.filter (Finset V)
        (fun e ↦ ∀ q : T.verts, T.graph.Adj ⟨T.minLeaf, T.minLeaf_mem_verts⟩ q → q.1 ∉ e)
        (Classical.decPred _) (H.incEdges T.minLeaf) ⊂ H.incEdges T.minLeaf := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun _ hx ↦
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).1, fun hEq ↦ ?_⟩
      have he₀_inc : e₀ ∈ H.incEdges T.minLeaf := mem_incEdges_iff.mpr ⟨he₀, hi_e₀⟩
      rw [← hEq] at he₀_inc
      exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he₀_inc).2 p hp hp_e₀
    have hlt := Finset.card_lt_card hsub; rw [← degree_def] at hlt
    have hle := H.degree_le_maxDegree T.minLeaf; omega
  · have h1 : #T.verts = 1 := Nat.le_antisymm (by omega) T.one_le_card_verts
    rw [T.minLeaf_eq_of_card_verts_eq_one htop h1, ← degree_def]; omega

private noncomputable def candBlowUpEdges (H : UniformHypergraph k V) (n : ℕ)
    (G : UniformHypergraph k (Σ _ : V, Fin n)) (T : SkeletonTree H) :
    Finset (Finset (Σ _ : V, Fin n)) :=
  @Finset.filter (Finset (Σ _ : V, Fin n)) (fun f ↦ f.image Sigma.fst ∈ candEdges H T)
    (Classical.decPred _) ((uniformCompleteBlowUp H n).edges \ G.edges)

private lemma card_candBlowUpEdges_le [Fintype V] [Nonempty V] {H : UniformHypergraph k V} {n : ℕ}
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hG : IsBlowUp H (fun _ ↦ Fin n) G)
    {T : SkeletonTree H} {top : V} (htop : top ∈ T.verts)
    (htop_deg : H.degree top < H.maxDegree) :
    (#(candBlowUpEdges H n G T) : ℝ) ≤
      ((H.maxDegree : ℝ) - 1) * (1 - blowUpDensity H (fun _ ↦ Fin n) G) * (n : ℝ) ^ k := by
  have hmaps : ∀ f ∈ candBlowUpEdges H n G T, f.image Sigma.fst ∈ candEdges H T := fun _ hf ↦
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hf).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]; push_cast
  have hfib : ∀ e ∈ candEdges H T,
      (#((candBlowUpEdges H n G T).filter (·.image Sigma.fst = e)) : ℝ) ≤
        (1 - blowUpDensity H (fun _ ↦ Fin n) G) * (n : ℝ) ^ k := by
    intro e he
    have heH : e ∈ H.edges := candEdges_subset_edges he
    have hfilt_eq : (candBlowUpEdges H n G T).filter (·.image Sigma.fst = e) =
        ((uniformCompleteBlowUp H n).edges.filter (·.image Sigma.fst = e)) \
          (G.edges.filter (·.image Sigma.fst = e)) := by
      ext f; simp only [candBlowUpEdges, @Finset.mem_filter _ _ (Classical.decPred _),
        Finset.mem_sdiff, Finset.mem_filter]
      exact ⟨fun ⟨⟨⟨hf1, hf2⟩, _⟩, h⟩ ↦ ⟨⟨hf1, h⟩, fun hg ↦ hf2 hg.1⟩,
        fun ⟨⟨hf1, h⟩, hnot⟩ ↦ ⟨⟨⟨hf1, fun hg ↦ hnot ⟨hg, h⟩⟩, h ▸ he⟩, h⟩⟩
    have hsub := Finset.filter_subset_filter (·.image Sigma.fst = e)
      (uniformCompleteBlowUp_def H n ▸ isBlowUp_iff.mp hG)
    have hle_nk : #(G.edges.filter (·.image Sigma.fst = e)) ≤ n ^ k := by
      have hc := Finset.card_le_card hsub; rwa [card_uniformCompleteBlowUp_filter_eq n heH] at hc
    rw [hfilt_eq, Finset.card_sdiff_of_subset hsub, card_uniformCompleteBlowUp_filter_eq n heH,
      Nat.cast_sub hle_nk, Nat.cast_pow]
    by_cases hnk0 : (n : ℝ) ^ k = 0
    · have h0 : (#(G.edges.filter (·.image Sigma.fst = e)) : ℝ) = 0 := le_antisymm
        ((by exact_mod_cast hle_nk : _ ≤ (n : ℝ) ^ k).trans_eq hnk0) (Nat.cast_nonneg _)
      rw [hnk0, h0, sub_zero, mul_zero]
    · have hprod : (∏ _v ∈ e, (Fintype.card (Fin n) : ℝ)) = (n : ℝ) ^ k := by
        simp [H.edge_card e heH]
      have hG_eq : (#(G.edges.filter (·.image Sigma.fst = e)) : ℝ) =
          edgeDensityAt H (fun _ ↦ Fin n) G e * (n : ℝ) ^ k := by
        rw [edgeDensityAt_eq, hprod, div_mul_cancel₀ _ hnk0]
      rw [hG_eq, ← one_sub_mul]
      exact mul_le_mul_of_nonneg_right
        (sub_le_sub_left (blowUpDensity_le_edgeDensityAt heH) 1) (by positivity)
  have hdeg_le : (#(candEdges H T) : ℝ) ≤ (H.maxDegree : ℝ) - 1 := by
    have h1 : 1 ≤ H.maxDegree := Nat.lt_of_le_of_lt (Nat.zero_le _) htop_deg
    calc (#(candEdges H T) : ℝ) ≤ ((H.maxDegree - 1 : ℕ) : ℝ) := by
          exact_mod_cast card_candEdges_le htop htop_deg
      _ = (H.maxDegree : ℝ) - 1 := by rw [Nat.cast_sub h1, Nat.cast_one]
  have hfac_nn : 0 ≤ (1 - blowUpDensity H (fun _ ↦ Fin n) G) * (n : ℝ) ^ k :=
    mul_nonneg (sub_nonneg.mpr (blowUpDensity_le_one hG)) (by positivity)
  calc ∑ e ∈ candEdges H T, (#((candBlowUpEdges H n G T).filter (·.image Sigma.fst = e)) : ℝ)
      ≤ ∑ _e ∈ candEdges H T, (1 - blowUpDensity H (fun _ ↦ Fin n) G) * (n : ℝ) ^ k :=
        Finset.sum_le_sum hfib
    _ = (#(candEdges H T) : ℝ) * ((1 - blowUpDensity H (fun _ ↦ Fin n) G) * (n : ℝ) ^ k) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((H.maxDegree : ℝ) - 1) * ((1 - blowUpDensity H (fun _ ↦ Fin n) G) * (n : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_right hdeg_le hfac_nn
    _ = ((H.maxDegree : ℝ) - 1) * (1 - blowUpDensity H (fun _ ↦ Fin n) G) * (n : ℝ) ^ k := by
        ring

private noncomputable def reconstructTree (H : UniformHypergraph k V) (T₀ : SkeletonTree H)
    {n : ℕ} : (t : ℕ) → (Fin t → Option (Finset (Σ _ : V, Fin n))) → SkeletonTree H
  | 0, _ => T₀
  | t + 1, r =>
    let T := reconstructTree H T₀ t (fun i ↦ r i.castSucc)
    match r (Fin.last t) with
    | none => T.eraseLeaf T.minLeaf
    | some f => T.glueEdge T.minLeaf (f.image Sigma.fst)

private def prefixOf {α : Type*} {s : ℕ} (r : Fin s → α) (t : ℕ) (ht : t ≤ s) : Fin t → α :=
  fun i ↦ r (Fin.castLE ht i)

private lemma algBState_tree_eq_reconstructTree [Fintype V] {H : UniformHypergraph k V}
    (hk : 1 ≤ k) {n : ℕ} {T₀ : SkeletonTree H} (hT₀ : T₀.verts = Finset.univ)
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hG : IsBlowUp H (fun _ ↦ Fin n) G)
    (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G) {top : V} (htop_max : ∀ v : V, v ≤ top)
    {s : ℕ} (z : Fin s → Fin n) (t : ℕ) (ht : t ≤ s) :
    (algBState H T₀ G z t).2 = reconstructTree H T₀ t (prefixOf (algBRecords H T₀ G z) t ht) := by
  induction t with
  | zero => rw [algBState_zero]; rfl
  | succ t ih =>
    have hsp := algBState_succ_spec hk hT₀ hG hfree htop_max z ht
    dsimp only [reconstructTree]
    have hprev : (fun i : Fin t ↦ prefixOf (algBRecords H T₀ G z) (t + 1) ht i.castSucc) =
        prefixOf (algBRecords H T₀ G z) t (Nat.le_of_succ_le ht) := rfl
    have hlast : prefixOf (algBRecords H T₀ G z) (t + 1) ht (Fin.last t) =
        algBRecords H T₀ G z ⟨t, ht⟩ := rfl
    rw [hprev, hlast, ← ih (Nat.le_of_succ_le ht)]
    cases hr : algBRecords H T₀ G z ⟨t, ht⟩ with
    | none => exact (hsp.2.1 hr).2.2.1
    | some f =>
      obtain ⟨e, -, -, -, -, hfimg, -, -, -, -, -, -, hTnext, -⟩ := hsp.2.2 f hr
      dsimp only; rw [hTnext, hfimg]

private noncomputable def validRecordPrefixes (H : UniformHypergraph k V) (T₀ : SkeletonTree H)
    (n : ℕ) (G : UniformHypergraph k (Σ _ : V, Fin n)) {s : ℕ}
    (steps : Fin s → GenDyckStep) :
    (t : ℕ) → t ≤ s → Finset (Fin t → Option (Finset (Σ _ : V, Fin n)))
  | 0, _ => {Fin.elim0}
  | t + 1, ht =>
    (validRecordPrefixes H T₀ n G steps t (Nat.le_of_succ_le ht)).biUnion fun r ↦
      let T := reconstructTree H T₀ t r
      match steps ⟨t, ht⟩ with
      | .rise => if 2 ≤ #T.verts then
          {Fin.snoc (α := fun _ ↦ Option (Finset (Σ _ : V, Fin n))) r none} else ∅
      | .fall => (candBlowUpEdges H n G T).image fun f ↦
          Fin.snoc (α := fun _ ↦ Option (Finset (Σ _ : V, Fin n))) r (some f)

private lemma mem_validRecordPrefixes_top {H : UniformHypergraph k V} {T₀ : SkeletonTree H}
    {top : V} (htop : top ∈ T₀.verts) (htop_max : ∀ v : V, v ≤ top) {n : ℕ}
    {G : UniformHypergraph k (Σ _ : V, Fin n)} {s : ℕ}
    (steps : Fin s → GenDyckStep) (t : ℕ) (ht : t ≤ s)
    {r : Fin t → Option (Finset (Σ _ : V, Fin n))}
    (hr : r ∈ validRecordPrefixes H T₀ n G steps t ht) :
    top ∈ (reconstructTree H T₀ t r).verts := by
  induction t with
  | zero => exact htop
  | succ t ih =>
    rw [validRecordPrefixes, Finset.mem_biUnion] at hr
    rcases hr with ⟨r₀, hr₀, hmem⟩
    have htop₀ := ih (Nat.le_of_succ_le ht) hr₀
    set T := reconstructTree H T₀ t r₀
    cases hst : steps ⟨t, ht⟩ with
    | rise =>
      rw [hst] at hmem; dsimp only at hmem
      split_ifs at hmem with h2
      · rw [Finset.mem_singleton] at hmem; subst hmem
        simp only [reconstructTree, Fin.snoc_castSucc, Fin.snoc_last]
        exact T.mem_eraseLeaf_verts_of_ne htop₀ (T.minLeaf_ne_top_of_two_le_card htop_max h2).symm
      · simp at hmem
    | fall =>
      rw [hst] at hmem; dsimp only at hmem; rw [Finset.mem_image] at hmem
      rcases hmem with ⟨f, -, rfl⟩
      simp only [reconstructTree, Fin.snoc_castSucc, Fin.snoc_last]
      exact T.verts_subset_glueEdge T.minLeaf (f.image Sigma.fst) htop₀

private lemma algBRecords_prefix_mem_validRecordPrefixes [Fintype V] {H : UniformHypergraph k V}
    (hk : 1 ≤ k) {n : ℕ} {T₀ : SkeletonTree H} (hT₀ : T₀.verts = Finset.univ)
    {G : UniformHypergraph k (Σ _ : V, Fin n)} (hG : IsBlowUp H (fun _ ↦ Fin n) G)
    (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G) {top : V} (htop_max : ∀ v : V, v ≤ top)
    {s : ℕ} (z : Fin s → Fin n) (t : ℕ) (ht : t ≤ s) :
    prefixOf (algBRecords H T₀ G z) t ht ∈
      validRecordPrefixes H T₀ n G (algBDyckPath H hk hT₀ hG hfree htop_max z).steps t ht := by
  induction t with
  | zero => rw [validRecordPrefixes, Finset.mem_singleton]; funext i; exact Fin.elim0 i
  | succ t ih =>
    have hsnoc : prefixOf (algBRecords H T₀ G z) (t + 1) ht =
        Fin.snoc (α := fun _ ↦ Option (Finset (Σ _ : V, Fin n)))
          (prefixOf (algBRecords H T₀ G z) t (Nat.le_of_succ_le ht))
          (algBRecords H T₀ G z ⟨t, ht⟩) :=
      funext (Fin.lastCases (by simp [Fin.snoc_last]; rfl) (fun j ↦ by
        simp [Fin.snoc_castSucc]; rfl))
    have hTeq : reconstructTree H T₀ t
          (prefixOf (algBRecords H T₀ G z) t (Nat.le_of_succ_le ht)) =
        (algBState H T₀ G z t).2 :=
      (algBState_tree_eq_reconstructTree hk hT₀ hG hfree htop_max z t
        (Nat.le_of_succ_le ht)).symm
    have hsp := algBState_succ_spec hk hT₀ hG hfree htop_max z ht
    rw [validRecordPrefixes, Finset.mem_biUnion]
    refine ⟨prefixOf (algBRecords H T₀ G z) t (Nat.le_of_succ_le ht),
      ih (Nat.le_of_succ_le ht), ?_⟩
    rw [hsnoc, hTeq, steps_algBDyckPath]
    cases hr : algBRecords H T₀ G z ⟨t, ht⟩ with
    | none =>
      rw [toDyckStep_none]; dsimp only
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (hsp.2.1 hr).1 hnot, Finset.mem_singleton]
    | some f =>
      rw [toDyckStep_some]; dsimp only; rw [Finset.mem_image]
      obtain ⟨e, heH, hie, hdisj, -, hfimg, -, hfcomp, hfnG, -⟩ := hsp.2.2 f hr
      refine ⟨f, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨Finset.mem_sdiff.mpr ⟨hfcomp, hfnG⟩, ?_⟩, rfl⟩
      rw [hfimg]; dsimp only [candEdges]
      split_ifs with h2
      · refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨mem_incEdges_iff.mpr ⟨heH, hie⟩, fun p hp hpe ↦ ?_⟩
        have hp_ne : p.1 ≠ (algBState H T₀ G z t).2.minLeaf := fun hEq ↦
          (algBState H T₀ G z t).2.graph.ne_of_adj hp (Subtype.ext hEq.symm)
        exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mpr ⟨hp_ne, hpe⟩) p.2
      · exact mem_incEdges_iff.mpr ⟨heH, hie⟩

private lemma card_validRecordPrefixes_le [Fintype V] [Nonempty V] {H : UniformHypergraph k V}
    {n : ℕ} {T₀ : SkeletonTree H} {G : UniformHypergraph k (Σ _ : V, Fin n)}
    (hG : IsBlowUp H (fun _ ↦ Fin n) G) {top : V} (htop : top ∈ T₀.verts)
    (htop_max : ∀ v : V, v ≤ top) (htop_deg : H.degree top < H.maxDegree) {s : ℕ}
    (steps : Fin s → GenDyckStep) (t : ℕ) (ht : t ≤ s) :
    (#(validRecordPrefixes H T₀ n G steps t ht) : ℝ) ≤
      (((H.maxDegree : ℝ) - 1) * (1 - blowUpDensity H (fun _ ↦ Fin n) G) * (n : ℝ) ^ k) ^
        #{i : Fin t | steps (Fin.castLE ht i) = .fall} := by
  let M : ℝ := ((H.maxDegree : ℝ) - 1) * (1 - blowUpDensity H (fun _ ↦ Fin n) G) * (n : ℝ) ^ k
  have h1Δ : (1 : ℝ) ≤ (H.maxDegree : ℝ) := by
    exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) htop_deg
  have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg (sub_nonneg.mpr h1Δ)
    (sub_nonneg.mpr (blowUpDensity_le_one hG))) (by positivity)
  induction t with
  | zero =>
    rw [validRecordPrefixes, Finset.card_singleton, Nat.cast_one, Finset.filter_eq_empty_iff.mpr
      (fun i _ ↦ Fin.elim0 i), Finset.card_empty, pow_zero]
  | succ t ih =>
    have ih' := ih (Nat.le_of_succ_le ht)
    have hdisj : (validRecordPrefixes H T₀ n G steps t
          (Nat.le_of_succ_le ht) : Set _).PairwiseDisjoint
        fun r ↦ match steps ⟨t, ht⟩ with
          | .rise => if 2 ≤ #(reconstructTree H T₀ t r).verts then
              {Fin.snoc (α := fun _ ↦ Option (Finset (Σ _ : V, Fin n))) r none} else ∅
          | .fall => (candBlowUpEdges H n G (reconstructTree H T₀ t r)).image
              (fun f ↦ Fin.snoc (α := fun _ ↦ Option (Finset (Σ _ : V, Fin n))) r (some f)) := by
      intro r₁ _ r₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      have extract : ∀ {r u}, u ∈ (match steps ⟨t, ht⟩ with
          | .rise => if 2 ≤ #(reconstructTree H T₀ t r).verts then
              {Fin.snoc (α := fun _ ↦ Option (Finset (Σ _ : V, Fin n))) r none} else ∅
          | .fall => (candBlowUpEdges H n G (reconstructTree H T₀ t r)).image
              (fun f ↦ Fin.snoc (α := fun _ ↦ Option (Finset (Σ _ : V, Fin n))) r (some f))) →
          ∃ x, u = Fin.snoc (α := fun _ ↦ Option (Finset (Σ _ : V, Fin n))) r x := by
        intro r u hu
        cases hst : steps ⟨t, ht⟩ <;> rw [hst] at hu
        · split_ifs at hu with h2
          · rw [Finset.mem_singleton] at hu; exact ⟨none, hu⟩
          · simp at hu
        · rw [Finset.mem_image] at hu; rcases hu with ⟨f, -, rfl⟩; exact ⟨some f, rfl⟩
      rcases extract hu₁ with ⟨x₁, rfl⟩; rcases extract hu₂ with ⟨x₂, hEq⟩
      exact hne (funext fun i ↦ by simpa [Fin.snoc_castSucc] using congrFun hEq i.castSucc)
    rw [validRecordPrefixes, Finset.card_biUnion hdisj, Nat.cast_sum]
    have hcnt : #{i : Fin (t + 1) | steps (Fin.castLE ht i) = .fall} =
        #{i : Fin t | steps (Fin.castLE (Nat.le_of_succ_le ht) i) = .fall} +
          (if steps ⟨t, ht⟩ = .fall then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]; rfl
    rw [hcnt]
    cases hst : steps ⟨t, ht⟩ with
    | rise =>
      simp only [show (GenDyckStep.rise = .fall ↔ False) by simp, ite_false, add_zero]
      have hbr : ∀ r ∈ validRecordPrefixes H T₀ n G steps t (Nat.le_of_succ_le ht),
          (#(if 2 ≤ #(reconstructTree H T₀ t r).verts then
              {Fin.snoc (α := fun _ ↦ Option (Finset (Σ _ : V, Fin n))) r none} else ∅) : ℝ) ≤
            1 := fun r _ ↦ by split_ifs <;> simp
      exact (Finset.sum_le_sum hbr).trans (by simpa using ih')
    | fall =>
      simp only [ite_true]
      have hbr : ∀ r ∈ validRecordPrefixes H T₀ n G steps t (Nat.le_of_succ_le ht),
          (#((candBlowUpEdges H n G (reconstructTree H T₀ t r)).image
              fun f ↦ Fin.snoc (α := fun _ ↦ Option (Finset (Σ _ : V, Fin n))) r (some f)) : ℝ) ≤
            M := fun r hr ↦ by
        rw [Finset.card_image_of_injective _ fun f₁ f₂ hEq ↦
          Option.some.inj (by simpa [Fin.snoc_last] using congrFun hEq (Fin.last t))]
        exact card_candBlowUpEdges_le hG (mem_validRecordPrefixes_top htop htop_max steps t
          (Nat.le_of_succ_le ht) hr) htop_deg
      calc ∑ r ∈ validRecordPrefixes H T₀ n G steps t (Nat.le_of_succ_le ht), _
          ≤ ∑ _r ∈ validRecordPrefixes H T₀ n G steps t (Nat.le_of_succ_le ht), M :=
            Finset.sum_le_sum hbr
        _ = (#(validRecordPrefixes H T₀ n G steps t (Nat.le_of_succ_le ht)) : ℝ) * M := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ M ^ #{i : Fin t | steps (Fin.castLE (Nat.le_of_succ_le ht) i) = .fall} * M :=
            mul_le_mul_of_nonneg_right ih' hM_nn
        _ = M ^ (#{i : Fin t | steps (Fin.castLE (Nat.le_of_succ_le ht) i) = .fall} + 1) := by
            rw [pow_succ]

private lemma card_injOn_fst_finsets_le [Fintype V] (n : ℕ) :
    (#(Finset.univ.filter fun P : Finset (Σ _ : V, Fin n) ↦
        Set.InjOn Sigma.fst (P : Set (Σ _ : V, Fin n))) : ℝ) ≤
      (n + 1 : ℝ) ^ Fintype.card V := by
  classical
  let toSec : Finset (Σ _ : V, Fin n) → (V → Option (Fin n)) := fun P v ↦
    if h : ∃ a : Fin n, ⟨v, a⟩ ∈ P then some h.choose else none
  have hinj : Set.InjOn toSec (Finset.univ.filter fun P : Finset (Σ _ : V, Fin n) ↦
      Set.InjOn Sigma.fst (P : Set (Σ _ : V, Fin n))) := by
    intro P₁ hP₁ P₂ hP₂ hEq
    have hsub : ∀ {Q₁ Q₂ : Finset (Σ _ : V, Fin n)},
        Set.InjOn Sigma.fst (Q₁ : Set (Σ _ : V, Fin n)) →
        Set.InjOn Sigma.fst (Q₂ : Set (Σ _ : V, Fin n)) →
        toSec Q₁ = toSec Q₂ → Q₁ ⊆ Q₂ := fun {Q₁ Q₂} hq₁ hq₂ hqEq ⟨v, a⟩ hmem ↦ by
      have hv := congrFun hqEq v; dsimp only [toSec] at hv
      have hex₁ : ∃ b : Fin n, ⟨v, b⟩ ∈ Q₁ := ⟨a, hmem⟩
      rw [dite_eq_left_of_eq_true (eq_true hex₁)] at hv
      have hch₁ : hex₁.choose = a :=
        eq_of_heq (Sigma.ext_iff.mp (hq₁ hex₁.choose_spec hmem rfl)).2
      by_cases hex₂ : ∃ b : Fin n, ⟨v, b⟩ ∈ Q₂
      · rw [dite_eq_left_of_eq_true (eq_true hex₂)] at hv
        exact ((Option.some.inj hv).symm.trans hch₁) ▸ hex₂.choose_spec
      · rw [dite_eq_right_of_eq_false (eq_false hex₂)] at hv; cases hv
    exact Finset.Subset.antisymm
      (hsub (Finset.mem_filter.mp hP₁).2 (Finset.mem_filter.mp hP₂).2 hEq)
      (hsub (Finset.mem_filter.mp hP₂).2 (Finset.mem_filter.mp hP₁).2 hEq.symm)
  exact_mod_cast (Finset.card_le_card_of_injOn toSec (fun _ _ ↦ Finset.mem_univ _) hinj).trans_eq
    (by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin])

/-- **Algorithm (B) counting inequality (ordered version)**: for an `H`-free `n`-blow-up `G` of a
connected `k`-uniform hypergraph `H` (`2 ≤ k`) with top vertex `top` satisfying
`H.degree top < H.maxDegree`, the number of `s`-tuples `n ^ s` is bounded by the height-bounded
`(k - 1)`-Dyck path sum weighted by `((Δ - 1) * (1 - d(G)) * n ^ k) ^ ((s - l) / k)`. -/
theorem algB_counting_ineq_of_orderTop [Fintype V] [Nonempty V] (H : UniformHypergraph k V)
    (hk : 2 ≤ k) (hconn : H.toHypergraph.IsConnected) {top : V} (htop_max : ∀ v : V, v ≤ top)
    (htop_deg : H.degree top < H.maxDegree) (n : ℕ) (G : UniformHypergraph k (Σ _ : V, Fin n))
    (hG : IsBlowUp H (fun _ ↦ Fin n) G) (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G)
    (s : ℕ) :
    (n : ℝ) ^ s ≤
      (n + 1 : ℝ) ^ Fintype.card V *
        ∑ l ∈ Finset.range (Fintype.card V),
          ((genDyckFinset (k - 1) s 0 l (some (Fintype.card V - 1)) none).card : ℝ) *
            (((H.maxDegree : ℝ) - 1) * (1 - blowUpDensity H (fun _ ↦ Fin n) G) * (n : ℝ) ^ k) ^
              ((s - l) / k) := by
  classical
  let T₀ := SkeletonTree.ofConnected H hconn
  have hT₀ : T₀.verts = Finset.univ := SkeletonTree.ofConnected_verts H hconn
  have htop₀ : top ∈ T₀.verts := hT₀ ▸ Finset.mem_univ top
  let PTV : Finset (Finset (Σ _ : V, Fin n)) :=
    Finset.univ.filter fun P ↦ Set.InjOn Sigma.fst (P : Set (Σ _ : V, Fin n))
  let runs := Finset.univ.image (algBRun H T₀ G (s := s))
  have hruns_card : #runs = n ^ s := by
    rw [Finset.card_image_of_injective _
      (algBRun_injective (by omega) hT₀ hG hfree htop_max s),
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  let target := (Finset.range (Fintype.card V)).biUnion fun l ↦
    (genDyckFinset (k - 1) s 0 l (some (Fintype.card V - 1)) none).biUnion
      fun p ↦ PTV ×ˢ validRecordPrefixes H T₀ n G p.steps s le_rfl
  have hruns_sub : runs ⊆ target := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨z, -, rfl⟩; rw [algBRun_def]
    let l := #(algBState H T₀ G z s).1
    let p := algBDyckPath H (by omega) hT₀ hG hfree htop_max z
    have hl : l ∈ Finset.range (Fintype.card V) :=
      Finset.mem_range.mpr (card_final_lt_card_verts H (by omega) hT₀ hG hfree htop_max z)
    have hp : p ∈ genDyckFinset (k - 1) s 0 l (some (Fintype.card V - 1)) none :=
      mem_genDyckFinset_iff.mpr
        ⟨fun _ hh ↦ Option.some.inj hh ▸ algBDyckPath_isHeightBounded H (by omega) hT₀ hG hfree
          htop_max z, fun _ h ↦ False.elim (by simp at h)⟩
    have hP_mem : (algBState H T₀ G z s).1 ∈ PTV :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isPartialTransversal_iff_injOn.mp
        (algBState_invariant (by omega) hT₀ hG hfree htop_max z s le_rfl).1).1⟩
    have hR_mem : algBRecords H T₀ G z ∈ validRecordPrefixes H T₀ n G p.steps s le_rfl :=
      algBRecords_prefix_mem_validRecordPrefixes (by omega) hT₀ hG hfree htop_max z s le_rfl
    exact Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_biUnion.mpr
      ⟨p, hp, Finset.mem_product.mpr ⟨hP_mem, hR_mem⟩⟩⟩
  have hle_nat : n ^ s ≤ ∑ l ∈ Finset.range (Fintype.card V),
      ∑ p ∈ genDyckFinset (k - 1) s 0 l (some (Fintype.card V - 1)) none,
        #PTV * #(validRecordPrefixes H T₀ n G p.steps s le_rfl) :=
    calc n ^ s = #runs := hruns_card.symm
      _ ≤ #target := Finset.card_le_card hruns_sub
      _ ≤ ∑ l ∈ Finset.range (Fintype.card V),
            #((genDyckFinset (k - 1) s 0 l (some (Fintype.card V - 1)) none).biUnion
              fun p ↦ PTV ×ˢ validRecordPrefixes H T₀ n G p.steps s le_rfl) :=
          Finset.card_biUnion_le
      _ ≤ ∑ l ∈ Finset.range (Fintype.card V),
            ∑ p ∈ genDyckFinset (k - 1) s 0 l (some (Fintype.card V - 1)) none,
              #(PTV ×ˢ validRecordPrefixes H T₀ n G p.steps s le_rfl) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
      _ = _ := by simp_rw [Finset.card_product]
  have hle_real : (n : ℝ) ^ s ≤ ∑ l ∈ Finset.range (Fintype.card V),
      ∑ p ∈ genDyckFinset (k - 1) s 0 l (some (Fintype.card V - 1)) none,
        (n + 1 : ℝ) ^ Fintype.card V *
          (((H.maxDegree : ℝ) - 1) * (1 - blowUpDensity H (fun _ ↦ Fin n) G) * (n : ℝ) ^ k) ^
            ((s - l) / k) := by
    have hcast : (n : ℝ) ^ s ≤ ∑ l ∈ Finset.range (Fintype.card V),
        ∑ p ∈ genDyckFinset (k - 1) s 0 l (some (Fintype.card V - 1)) none,
          (#PTV : ℝ) * (#(validRecordPrefixes H T₀ n G p.steps s le_rfl) : ℝ) := by
      exact_mod_cast hle_nat
    refine hcast.trans (Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun p _ ↦ ?_)
    have hV_le := card_validRecordPrefixes_le hG htop₀ htop_max htop_deg p.steps s le_rfl
    have hfc : #{i : Fin s | p.steps (Fin.castLE le_rfl i) = .fall} = (s - l) / k :=
      (by rw [GenDyckPath.fallCount_def]; rfl :
          #{i : Fin s | p.steps (Fin.castLE le_rfl i) = .fall} = p.fallCount).trans
        (fallCount_eq_sub_div (by omega) p).2
    rw [hfc] at hV_le
    exact mul_le_mul (card_injOn_fst_finsets_le n) hV_le (Nat.cast_nonneg _) (by positivity)
  refine hle_real.trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

omit [LinearOrder V] in
/-- **Algorithm (B) counting inequality (`algB_counting_ineq`)**: for any connected `k`-uniform
hypergraph `H` (`2 ≤ k`) that is not `Δ`-regular (`∃ v₀, H.degree v₀ < H.maxDegree`) and any
`H`-free `n`-blow-up `G`,
`n ^ s ≤ (n + 1) ^ |V| * ∑ l < |V|, |D_{k-1}(s, l, |V|-1)| * ((Δ-1)*(1-d(G))*n^k)^((s-l)/k)`. -/
theorem algB_counting_ineq [Fintype V] [Nonempty V] [DecidableEq V]
    (H : UniformHypergraph k V) (hk : 2 ≤ k) (hconn : H.toHypergraph.IsConnected)
    (hnotreg : ∃ v₀ : V, H.degree v₀ < H.maxDegree) (n : ℕ)
    (G : UniformHypergraph k (Σ _ : V, Fin n)) (hG : IsBlowUp H (fun _ ↦ Fin n) G)
    (hfree : ¬ HasTransversal H (fun _ ↦ Fin n) G) (s : ℕ) :
    (n : ℝ) ^ s ≤
      (n + 1 : ℝ) ^ Fintype.card V *
        ∑ l ∈ Finset.range (Fintype.card V),
          ((genDyckFinset (k - 1) s 0 l (some (Fintype.card V - 1)) none).card : ℝ) *
            (((H.maxDegree : ℝ) - 1) * (1 - blowUpDensity H (fun _ ↦ Fin n) G) * (n : ℝ) ^ k) ^
              ((s - l) / k) := by
  rcases hnotreg with ⟨v₀, hv₀⟩
  let h := Fintype.card V
  let topFin : Fin h := ⟨h - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let φ : V ≃ Fin h := (Fintype.equivFin V).trans (Equiv.swap (Fintype.equivFin V v₀) topFin)
  let leV : LE V := ⟨fun x y ↦ φ x ≤ φ y⟩
  let ltV : LT V := ⟨fun x y ↦ φ x < φ y⟩
  let minV : Min V := ⟨fun x y ↦ if φ x ≤ φ y then x else y⟩
  let maxV : Max V := ⟨fun x y ↦ if φ x ≤ φ y then y else x⟩
  let ordV : Ord V := ⟨fun x y ↦ compare (φ x) (φ y)⟩
  let decLE : @DecidableRel V V leV.le := fun x y ↦ inferInstanceAs (Decidable (φ x ≤ φ y))
  let decLT : @DecidableRel V V ltV.lt := fun x y ↦ inferInstanceAs (Decidable (φ x < φ y))
  let linOrd : LinearOrder V :=
    @Function.Injective.linearOrder V (Fin h) _ leV ltV maxV minV ordV ‹DecidableEq V›
      decLE decLT φ φ.injective Iff.rfl Iff.rfl
      (fun x y ↦ (apply_ite φ _ _ _).trans (min_def (φ x) (φ y)).symm)
      (fun x y ↦ (apply_ite φ _ _ _).trans (max_def (φ x) (φ y)).symm)
      (fun _ _ ↦ rfl)
  have htop_max : ∀ v : V, linOrd.le v v₀ := fun v ↦ by
    change φ v ≤ φ v₀
    have hv₀_top : φ v₀ = topFin := by simp [φ]
    rw [hv₀_top]; exact Nat.le_sub_one_of_lt (φ v).isLt
  exact @algB_counting_ineq_of_orderTop k V linOrd _ _ H hk hconn v₀ htop_max hv₀ n G hG hfree s

end CountingBound

/-! ### Theorem `main:thm` (second inequality): non-regular density bound -/

section MainTheoremSecondBound

open Combinatorics

variable {k : ℕ} {V : Type*}

/-- The height-bounded Dyck growth-rate constant `β(k, h) = betaConst (k - 1) (h - 1)` from
Theorem `main:thm`. -/
noncomputable def algBConst (k h : ℕ) : ℝ := betaConst (k - 1) (h - 1)

/-- Definitional unfolding of `algBConst`. -/
lemma algBConst_def (k h : ℕ) : algBConst k h = betaConst (k - 1) (h - 1) := by rfl

/-- Every `algBConst k h` satisfies `1 ≤ algBConst k h`. -/
lemma one_le_algBConst (k h : ℕ) : 1 ≤ algBConst k h :=
  algBConst_def k h ▸ one_le_betaConst (k - 1) (h - 1)

/-- **Theorem `main:thm` (second inequality)**: if `H` is a connected `k`-uniform hypergraph
(`2 ≤ k`) that is not `Δ`-regular (`∃ v₀, H.degree v₀ < H.maxDegree`), then
`d_crit(H) ≤ 1 - 1 / (β(k, |V|) * (Δ(H) - 1))`. -/
theorem criticalEdgeDensity_le_of_algB [Fintype V] [Nonempty V] [DecidableEq V]
    {k : ℕ} (hk : 2 ≤ k) (H : UniformHypergraph k V) (hconn : H.toHypergraph.IsConnected)
    (hnotreg : ∃ v₀ : V, H.degree v₀ < H.maxDegree) :
    criticalEdgeDensity H ≤
      1 - 1 / (algBConst k (Fintype.card V) * ((H.maxDegree : ℝ) - 1)) := by
  obtain ⟨hΔ2, hh2, ⟨e₀, he₀⟩⟩ := two_le_maxDegree_of_connected_not_regular hk hconn hnotreg
  let h := Fintype.card V
  let Δ := H.maxDegree
  let β := algBConst k h
  have hk_le_h : k ≤ h := (H.edge_card e₀ he₀).symm ▸ Finset.card_le_univ e₀
  have hβ1 : 1 ≤ β := one_le_algBConst k h
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ2
    linarith
  have hden_ge1 : 1 ≤ β * ((Δ : ℝ) - 1) := one_le_mul_of_one_le_of_one_le hβ1 hΔ1
  have hden_pos : 0 < β * ((Δ : ℝ) - 1) := lt_of_lt_of_le zero_lt_one hden_ge1
  have hrhs_nn : 0 ≤ 1 - 1 / (β * ((Δ : ℝ) - 1)) :=
    sub_nonneg.mpr (div_le_one_of_le₀ hden_ge1 hden_pos.le)
  rw [criticalEdgeDensity_def]
  set S : Set ℝ := { d : ℝ | ∃ (a : V → ℕ), (∀ v, 0 < a v) ∧
    ∃ G : UniformHypergraph k (Σ v, Fin (a v)), IsBlowUp H (fun v ↦ Fin (a v)) G ∧
      ¬ HasTransversal H (fun v ↦ Fin (a v)) G ∧
      d = blowUpDensity H (fun v ↦ Fin (a v)) G }
  by_cases hSne : S.Nonempty
  · refine csSup_le hSne ?_
    rintro _ ⟨a, ha, G, hG, hfree, rfl⟩
    by_contra! hlt
    have : ∀ v, Nonempty (Fin (a v)) := fun v ↦ ⟨⟨0, ha v⟩⟩
    obtain ⟨hn, G', hG', hfree', -, hdens_eq⟩ :=
      exists_equitable_blowup_same_density H (fun v ↦ Fin (a v)) G hG hfree
    let n := ∏ v : V, Fintype.card (Fin (a v))
    let d := blowUpDensity H (fun _ ↦ Fin n) G'
    have hd_gt : 1 - 1 / (β * ((Δ : ℝ) - 1)) < d := by dsimp only [d, n]; rwa [hdens_eq]
    have hd_le1 : d ≤ 1 := blowUpDensity_le_one hG'
    have h_miss : ∃ e ∈ H.edges, #(G'.edges.filter (·.image Sigma.fst = e)) + 1 ≤ n ^ k := by
      have : ∀ _ : V, Nonempty (Fin n) := fun _ ↦ ⟨⟨0, hn⟩⟩
      have hnot_sec : ¬ ∀ e ∈ H.edges,
          e.image (fun v : V ↦ (⟨v, ⟨0, hn⟩⟩ : Σ _ : V, Fin n)) ∈ G'.edges :=
        fun hs ↦ hfree' ((hasTransversal_iff_exists_section hG').mpr ⟨fun _ ↦ ⟨0, hn⟩, hs⟩)
      push Not at hnot_sec
      rcases hnot_sec with ⟨e, he, hf₀⟩
      let f₀ : Finset (Σ _ : V, Fin n) := e.image fun v ↦ ⟨v, ⟨0, hn⟩⟩
      have hf₀_img : f₀.image Sigma.fst = e := by
        ext v; simp only [f₀, Finset.mem_image]
        exact ⟨fun ⟨_, ⟨w, hw, hwx⟩, hxv⟩ ↦ hxv ▸ hwx ▸ hw,
          fun hv ↦ ⟨⟨v, ⟨0, hn⟩⟩, ⟨v, hv, rfl⟩, rfl⟩⟩
      have hf₀_card : #f₀ = k := by
        rw [Finset.card_image_of_injective e (fun _ _ hEq ↦ congrArg Sigma.fst hEq),
          H.edge_card e he]
      have hf₀_comp : f₀ ∈ (uniformCompleteBlowUp H n).edges := by
        rw [mem_uniformCompleteBlowUp_edges_iff, hf₀_card, hf₀_img, H.edge_card e he]
        exact ⟨rfl, rfl, he⟩
      let C := (uniformCompleteBlowUp H n).edges.filter (·.image Sigma.fst = e)
      let D := G'.edges.filter (·.image Sigma.fst = e)
      have hDC : D ⊆ C := Finset.filter_subset_filter _
        (uniformCompleteBlowUp_def H n ▸ isBlowUp_iff.mp hG')
      have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hDC
      have hpos_sdiff : 1 ≤ #(C \ D) := Finset.card_pos.mpr ⟨f₀, Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨hf₀_comp, hf₀_img⟩, fun hm ↦ hf₀ (Finset.mem_filter.mp hm).1⟩⟩
      have hC_card : #C = n ^ k := card_uniformCompleteBlowUp_filter_eq n he
      exact ⟨e, he, by change #D + 1 ≤ n ^ k; omega⟩
    obtain ⟨e_miss, he_miss, h_miss_card⟩ := h_miss
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
    have h_edge_dens : d ≤ edgeDensityAt H (fun _ ↦ Fin n) G' e_miss :=
      blowUpDensity_le_edgeDensityAt he_miss
    have hprod_nk : (∏ _v ∈ e_miss, (Fintype.card (Fin n) : ℝ)) = (n : ℝ) ^ k := by
      simp [H.edge_card e_miss he_miss]
    rw [edgeDensityAt_eq, hprod_nk, le_div_iff₀ hnk_pos] at h_edge_dens
    have h_miss_real : (#(G'.edges.filter (·.image Sigma.fst = e_miss)) : ℝ) + 1 ≤ (n : ℝ) ^ k := by
      exact_mod_cast h_miss_card
    have h1_le_sub : 1 ≤ (1 - d) * (n : ℝ) ^ k := by linarith
    let M : ℝ := ((Δ : ℝ) - 1) * (1 - d) * (n : ℝ) ^ k
    have h1_le_M : 1 ≤ M := h1_le_sub.trans (by
      calc (1 - d) * (n : ℝ) ^ k = 1 * ((1 - d) * (n : ℝ) ^ k) := (one_mul _).symm
        _ ≤ ((Δ : ℝ) - 1) * ((1 - d) * (n : ℝ) ^ k) := mul_le_mul_of_nonneg_right hΔ1 (by linarith)
        _ = M := by dsimp only [M]; ring)
    obtain ⟨c_b, hc_b_pos, hc_b⟩ :=
      exists_const_card_genDyckFinset_height_le (m := k - 1) (h := h - 1) (by omega) (by omega)
    let q : ℝ := β * ((Δ : ℝ) - 1) * (1 - d)
    have hq_nn : 0 ≤ q := mul_nonneg (mul_nonneg hβ_pos.le (by linarith)) (sub_nonneg.mpr hd_le1)
    have hq_lt1 : q < 1 := by
      have h1d : 1 - d < 1 / (β * ((Δ : ℝ) - 1)) := by linarith
      calc q = (β * ((Δ : ℝ) - 1)) * (1 - d) := rfl
        _ < (β * ((Δ : ℝ) - 1)) * (1 / (β * ((Δ : ℝ) - 1))) := mul_lt_mul_of_pos_left h1d hden_pos
        _ = 1 := mul_one_div_cancel hden_pos.ne'
    let C : ℝ := (n + 1 : ℝ) ^ h * (h : ℝ) * c_b * β ^ (4 * h)
    have hC_pos : 0 < C := by
      have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega) hh2
      positivity
    obtain ⟨t, ht_pow⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hC_pos) hq_lt1
    have hq_succ_lt : C * q ^ (t + 1) < 1 := by
      have hpow_le : q ^ (t + 1) ≤ q ^ t := by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq_nn t) hq_lt1.le
      calc C * q ^ (t + 1) ≤ C * q ^ t := mul_le_mul_of_nonneg_left hpow_le hC_pos.le
        _ < C * C⁻¹ := mul_lt_mul_of_pos_left ht_pow hC_pos
        _ = 1 := mul_inv_cancel₀ hC_pos.ne'
    let s : ℕ := (t + 1) * k
    have hineq := algB_counting_ineq H hk hconn hnotreg n G' hG' hfree' s
    have hterm_le : ∀ l ∈ Finset.range h,
        ((genDyckFinset (k - 1) s 0 l (some (h - 1)) none).card : ℝ) * M ^ ((s - l) / k) ≤
          c_b * β ^ (4 * h) * β ^ (t + 1) * M ^ (t + 1) := by
      intro l _
      have hM_pow : M ^ ((s - l) / k) ≤ M ^ (t + 1) := pow_le_pow_right₀ h1_le_M
        ((Nat.div_le_div_right (Nat.sub_le s l)).trans_eq (Nat.mul_div_left (t + 1) (by omega)))
      have hdyck : ((genDyckFinset (k - 1) s 0 l (some (h - 1)) none).card : ℝ) ≤
          c_b * β ^ (4 * h) * β ^ (t + 1) := by
        rcases Nat.eq_zero_or_pos l with rfl | hl
        · have hs_mul : s = (t + 1) * ((k - 1) + 1) := by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
          have h0 := hc_b (t + 1)
          rw [← hs_mul, ← algBConst_def] at h0
          exact h0.trans (mul_le_mul_of_nonneg_right (by
            simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hβ1 (n := 4 * h)) hc_b_pos.le)
            (pow_nonneg hβ_pos.le (t + 1)))
        · have hs_pos : 1 ≤ s := Nat.mul_pos (Nat.succ_pos t) (by omega)
          obtain ⟨u, hu_le, hcard_u⟩ := card_genDyckFinset_le_full_unbounded
            (by omega : k - 1 ≤ h - 1) (by omega : 1 ≤ k - 1) hs_pos hl
          have hu_bd := hc_b u
          rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hu_le hcard_u hu_bd
          rw [← algBConst_def] at hu_bd
          have hu_le_add : u ≤ 4 * h + (t + 1) := by
            have hadd_div : (s + 4 * (h - 1)) / k = (t + 1) + (4 * (h - 1)) / k := by
              rw [show s = k * (t + 1) from Nat.mul_comm (t + 1) k]
              exact Nat.mul_add_div (by omega) (t + 1) (4 * (h - 1))
            have hdiv_le : (4 * (h - 1)) / k ≤ 4 * (h - 1) := Nat.div_le_self _ _
            omega
          have hβ_pow : β ^ u ≤ β ^ (4 * h) * β ^ (t + 1) := by
            rw [← pow_add]; exact pow_le_pow_right₀ hβ1 hu_le_add
          calc ((genDyckFinset (k - 1) s 0 l (some (h - 1)) none).card : ℝ)
              ≤ ((genDyckFinset (k - 1) (u * k) 0 0 (some (h - 1)) none).card : ℝ) := by
                  exact_mod_cast hcard_u
            _ ≤ c_b * β ^ u := hu_bd
            _ ≤ c_b * β ^ (4 * h) * β ^ (t + 1) := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hβ_pow hc_b_pos.le
      exact mul_le_mul hdyck hM_pow (by positivity) (by positivity)
    have hβM : β * M = q * (n : ℝ) ^ k := by dsimp only [q, M]; ring
    have hns_le : (n : ℝ) ^ s ≤ C * q ^ (t + 1) * (n : ℝ) ^ s := by
      calc (n : ℝ) ^ s
          ≤ (n + 1 : ℝ) ^ h * ∑ l ∈ Finset.range h,
              ((genDyckFinset (k - 1) s 0 l (some (h - 1)) none).card : ℝ) * M ^ ((s - l) / k) :=
            hineq
        _ ≤ (n + 1 : ℝ) ^ h * ∑ _l ∈ Finset.range h,
              (c_b * β ^ (4 * h) * β ^ (t + 1) * M ^ (t + 1)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
        _ = C * (β * M) ^ (t + 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow β M (t + 1)]
            dsimp only [C]; simp only [mul_assoc]
        _ = C * q ^ (t + 1) * (n : ℝ) ^ s := by
            rw [hβM, mul_pow q ((n : ℝ) ^ k) (t + 1), ← pow_mul, mul_comm k (t + 1)]
            dsimp only [C, s]; simp only [mul_assoc]
    have h1_le : 1 ≤ C * q ^ (t + 1) :=
      le_of_mul_le_mul_right (by simpa using hns_le) (pow_pos hn_pos s)
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hSne, Real.sSup_empty]
    exact hrhs_nn

end MainTheoremSecondBound

end Papers.arxiv_2108_13709
