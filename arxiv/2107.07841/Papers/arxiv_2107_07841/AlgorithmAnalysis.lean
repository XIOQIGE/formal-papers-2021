module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Konrad, Kheeran K. Naidu, "On
   Two-Pass Streaming Algorithms for Maximum Bipartite Matching", arXiv:2107.07841,
   https://arxiv.org/abs/2107.07841. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07841.Defs
public import Papers.arxiv_2107_07841.SemiMatchingAnalysis

import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analysis of Algorithm 3 and Theorem 2 (`lem:main_algo_guarantee`, `thm:ub`)

Formalization of Section 4.1 (`lem:main_algo_guarantee` and Theorem 2 `thm:ub`,
main.tex:486–550) of Christian Konrad and Kheeran K. Naidu, *On Two-Pass Streaming Algorithms
for Maximum Bipartite Matching* (`arXiv:2107.07841`).

## Main definitions

- `subsampleEdges`: subsampled matching `M' ⊆ M` induced by a Boolean mask on `M`.
- `twoPassApproxRatio`: closed-form asymptotic approximation ratio of the `(d, p)` two-pass
  meta-algorithm (Theorem 2, main.tex:529–533).

## Main results

- `matchingNumber_GL_add_GR_ge`: Inequality `eq:sum_musubG` (`μ(G_L) + μ(G_R) ≥ 2 (μ(G) - |M|)`).
- `card_candidatePaths_ge`: Inequality `eqn:p` (`|𝒫| ≥ |S_L| + |S_R| - |M'|`).
- `card_maxDisjointAugPaths_ge`: Inequality `eqn:q` (`|𝒬| ≥ |𝒫| / d`), proved via König's
  theorem (`exists_vertex_cover_card_eq_matchingNumber`).
- `main_algo_aug_paths_guarantee`: **Lemma (`lem:main_algo_guarantee`, main.tex:488–522)**.
- `two_pass_meta_algorithm_guarantee`, `twoPassApproxRatio_le_two_sub_sqrt_two`,
  `twoPassApproxRatio_eq_max_iff`, `twoPassApproxRatio_esfandiari`:
  **Theorem 2 (`thm:ub`, main.tex:526–549)**.
-/

public section

namespace Papers.arxiv_2107_07841

open Cslib.Probability.PMF

/-! ### 1. Deterministic Structural Inequalities (`eq:sum_musubG`, `eqn:p`, `eqn:q`) -/

section Deterministic

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- **Inequality `eq:sum_musubG` (main.tex:500–502)**: For any maximal matching `M` of `G`,
the induced subgraphs `G_L = G[A(M) ∪ (B \ B(M))]` and `G_R = G[(A \ A(M)) ∪ B(M)]` satisfy
`2 * μ(G) ≤ 2 * |M| + μ(G_L) + μ(G_R)`. -/
theorem matchingNumber_GL_add_GR_ge (G : BipartiteGraph A B) {M : Finset (A × B)}
    (hM : G.IsMaximalMatching M) :
    2 * G.matchingNumber ≤
      2 * M.card +
        (G.induce (BipartiteGraph.leftVerts M)
          (Finset.univ \ BipartiteGraph.rightVerts M)).matchingNumber +
        (G.induce (Finset.univ \ BipartiteGraph.leftVerts M)
          (BipartiteGraph.rightVerts M)).matchingNumber := by
  obtain ⟨hMm, hMmax⟩ := BipartiteGraph.isMaximalMatching_iff.mp hM
  obtain ⟨Mstar, hMstar, hcard⟩ := G.exists_maximum_matching
  have hMstar' := BipartiteGraph.isMatching_iff.mp hMstar
  let G_L := G.induce (BipartiteGraph.leftVerts M) (Finset.univ \ BipartiteGraph.rightVerts M)
  let G_R := G.induce (Finset.univ \ BipartiteGraph.leftVerts M) (BipartiteGraph.rightVerts M)
  let ML := Mstar.filter fun e =>
    e.1 ∈ BipartiteGraph.leftVerts M ∧ e.2 ∉ BipartiteGraph.rightVerts M
  let MR := Mstar.filter fun e =>
    e.1 ∉ BipartiteGraph.leftVerts M ∧ e.2 ∈ BipartiteGraph.rightVerts M
  let MB := Mstar.filter fun e =>
    e.1 ∈ BipartiteGraph.leftVerts M ∧ e.2 ∈ BipartiteGraph.rightVerts M
  have hML_match : G_L.IsMatching ML := by
    rw [BipartiteGraph.isMatching_iff]
    refine ⟨fun e he => ?_,
      fun e₁ h₁ e₂ h₂ => hMstar'.2.1 e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1,
      fun e₁ h₁ e₂ h₂ => hMstar'.2.2 e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1⟩
    have hf := Finset.mem_filter.mp he
    exact BipartiteGraph.mem_induce_edges.mpr
      ⟨hMstar'.1 hf.1, hf.2.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hf.2.2⟩⟩
  have hMR_match : G_R.IsMatching MR := by
    rw [BipartiteGraph.isMatching_iff]
    refine ⟨fun e he => ?_,
      fun e₁ h₁ e₂ h₂ => hMstar'.2.1 e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1,
      fun e₁ h₁ e₂ h₂ => hMstar'.2.2 e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1⟩
    have hf := Finset.mem_filter.mp he
    exact BipartiteGraph.mem_induce_edges.mpr
      ⟨hMstar'.1 hf.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hf.2.1⟩, hf.2.2⟩
  have hML_le : ML.card ≤ G_L.matchingNumber := hML_match.card_le_matchingNumber
  have hMR_le : MR.card ≤ G_R.matchingNumber := hMR_match.card_le_matchingNumber
  have hcover : Mstar ⊆ ML ∪ MR ∪ MB := by
    intro e he
    by_cases ha : e.1 ∈ BipartiteGraph.leftVerts M
    · by_cases hb : e.2 ∈ BipartiteGraph.rightVerts M
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, ha, hb⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, ha, hb⟩))
    · have hb : e.2 ∈ BipartiteGraph.rightVerts M := by
        rcases hMmax e (hMstar'.1 he) with h | h
        · exact False.elim (ha h)
        · exact h
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, ha, hb⟩))
  have hcov_card : Mstar.card ≤ ML.card + MR.card + MB.card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hdisjLB : Disjoint ML MB := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  have hdisjRB : Disjoint MR MB := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hLB_le : ML.card + MB.card ≤ M.card := by
    rw [← Finset.card_union_of_disjoint hdisjLB, ← hMm.card_leftVerts]
    have hsubM : ML ∪ MB ⊆ Mstar :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    calc (ML ∪ MB).card
        = ((ML ∪ MB).image Prod.fst).card :=
          (Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ =>
            hMstar'.2.1 e₁ (hsubM h₁) e₂ (hsubM h₂)).symm
      _ ≤ (BipartiteGraph.leftVerts M).card := Finset.card_le_card fun a ha => by
          rcases Finset.mem_image.mp ha with ⟨e, he, rfl⟩
          rcases Finset.mem_union.mp he with hL | hB
          · exact (Finset.mem_filter.mp hL).2.1
          · exact (Finset.mem_filter.mp hB).2.1
  have hRB_le : MR.card + MB.card ≤ M.card := by
    rw [← Finset.card_union_of_disjoint hdisjRB, ← hMm.card_rightVerts]
    have hsubM : MR ∪ MB ⊆ Mstar :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    calc (MR ∪ MB).card
        = ((MR ∪ MB).image Prod.snd).card :=
          (Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ =>
            hMstar'.2.2 e₁ (hsubM h₁) e₂ (hsubM h₂)).symm
      _ ≤ (BipartiteGraph.rightVerts M).card := Finset.card_le_card fun b hb => by
          rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
          rcases Finset.mem_union.mp he with hR | hB
          · exact (Finset.mem_filter.mp hR).2.2
          · exact (Finset.mem_filter.mp hB).2.2
  rw [← hcard]
  change 2 * Mstar.card ≤ 2 * M.card + G_L.matchingNumber + G_R.matchingNumber
  omega

/-- **Inequality `eqn:p` (main.tex:505–507)**: `|S_L| + |S_R| ≤ |𝒫| + |M'|`. -/
theorem card_candidatePaths_ge {G : BipartiteGraph A B} {M M' SL SR : Finset (A × B)}
    (hM' : G.IsMatching M')
    (hSL_sub : SL ⊆ (mainAlgoGL G M' M).edges) (hSL_degA : ∀ a, BipartiteGraph.degA SL a ≤ 1)
    (hSR_sub : SR ⊆ (mainAlgoGR G M' M).edges) (hSR_degB : ∀ b, BipartiteGraph.degB SR b ≤ 1) :
    SL.card + SR.card ≤ (mainAlgoCandidatePaths SL SR M').card + M'.card := by
  have hM'm := BipartiteGraph.isMatching_iff.mp hM'
  let M'L := M'.filter fun e => e.1 ∈ BipartiteGraph.leftVerts SL
  let M'R := M'.filter fun e => e.2 ∈ BipartiteGraph.rightVerts SR
  have hSL_card : SL.card = (BipartiteGraph.leftVerts SL).card := by
    have hsum := BipartiteGraph.sum_degA_leftVerts SL
    have h1 : ∀ a ∈ BipartiteGraph.leftVerts SL, BipartiteGraph.degA SL a = 1 := fun a ha => by
      have hp := BipartiteGraph.degA_pos_iff.mpr ha
      have hl := hSL_degA a
      omega
    rw [← hsum, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hSR_card : SR.card = (BipartiteGraph.rightVerts SR).card := by
    have hsum := BipartiteGraph.sum_degB_rightVerts SR
    have h1 : ∀ b ∈ BipartiteGraph.rightVerts SR, BipartiteGraph.degB SR b = 1 := fun b hb => by
      have hp := BipartiteGraph.degB_pos_iff.mpr hb
      have hl := hSR_degB b
      omega
    rw [← hsum, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hM'L_card : M'L.card = SL.card := by
    rw [hSL_card]
    have himg : M'L.image Prod.fst = BipartiteGraph.leftVerts SL := by
      ext a
      simp only [M'L, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨e, ⟨_, ha⟩, rfl⟩; exact ha
      · intro ha
        obtain ⟨b', hb'⟩ := BipartiteGraph.mem_leftVerts_iff.mp ha
        have haM' : a ∈ BipartiteGraph.leftVerts M' :=
          (BipartiteGraph.mem_induce_edges.mp (hSL_sub hb')).2.1
        obtain ⟨b, hb⟩ := BipartiteGraph.mem_leftVerts_iff.mp haM'
        exact ⟨(a, b), ⟨hb, ha⟩, rfl⟩
    rw [← himg]
    exact (Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ =>
      hM'm.2.1 e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1).symm
  have hM'R_card : M'R.card = SR.card := by
    rw [hSR_card]
    have himg : M'R.image Prod.snd = BipartiteGraph.rightVerts SR := by
      ext b
      simp only [M'R, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨e, ⟨_, hb⟩, rfl⟩; exact hb
      · intro hb
        obtain ⟨a', ha'⟩ := BipartiteGraph.mem_rightVerts_iff.mp hb
        have hbM' : b ∈ BipartiteGraph.rightVerts M' :=
          (BipartiteGraph.mem_induce_edges.mp (hSR_sub ha')).2.2
        obtain ⟨a, ha⟩ := BipartiteGraph.mem_rightVerts_iff.mp hbM'
        exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    rw [← himg]
    exact (Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ =>
      hM'm.2.2 e₁ (Finset.mem_filter.mp h₁).1 e₂ (Finset.mem_filter.mp h₂).1).symm
  have hinter_le : (M'L ∩ M'R).card ≤ (mainAlgoCandidatePaths SL SR M').card := by
    have hex : ∀ e ∈ M'L ∩ M'R,
        ∃ p ∈ mainAlgoCandidatePaths SL SR M', p.a = e.1 ∧ p.b = e.2 := by
      intro e he
      have h1 := Finset.mem_filter.mp (Finset.mem_inter.mp he).1
      have h2 := Finset.mem_filter.mp (Finset.mem_inter.mp he).2
      obtain ⟨b', hb'⟩ := BipartiteGraph.mem_leftVerts_iff.mp h1.2
      obtain ⟨a', ha'⟩ := BipartiteGraph.mem_rightVerts_iff.mp h2.2
      exact ⟨⟨e.1, a', e.2, b'⟩, mem_mainAlgoCandidatePaths_iff.mpr ⟨hb', h1.1, ha'⟩, rfl, rfl⟩
    let toPath : A × B → ThreeAugPath A B := fun e =>
      if h : e ∈ M'L ∩ M'R then (hex e h).choose
      else ⟨e.1, e.1, e.2, e.2⟩
    have himg_sub : (M'L ∩ M'R).image toPath ⊆ mainAlgoCandidatePaths SL SR M' := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
      simp only [toPath, he, ↓reduceDIte]
      exact (hex e he).choose_spec.1
    have hinj : Set.InjOn toPath ((M'L ∩ M'R : Finset (A × B)) : Set (A × B)) := by
      intro e₁ h₁ e₂ h₂ hEq
      have h₁' : e₁ ∈ M'L ∩ M'R := Finset.mem_coe.mp h₁
      have h₂' : e₂ ∈ M'L ∩ M'R := Finset.mem_coe.mp h₂
      have hs1 := (hex e₁ h₁').choose_spec
      have hs2 := (hex e₂ h₂').choose_spec
      simp only [toPath, h₁', h₂', ↓reduceDIte] at hEq
      exact Prod.ext (hs1.2.1.symm.trans ((congrArg ThreeAugPath.a hEq).trans hs2.2.1))
        (hs1.2.2.symm.trans ((congrArg ThreeAugPath.b hEq).trans hs2.2.2))
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg_sub
  have hunion_le : (M'L ∪ M'R).card ≤ M'.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hinc := Finset.card_union_add_card_inter M'L M'R
  omega

/-- **Inequality `eqn:q` (main.tex:512)**: `|𝒫| ≤ d * |𝒬|`, proved by applying König's vertex
cover theorem (`exists_vertex_cover_card_eq_matchingNumber`) to the auxiliary bipartite graph
of outer endpoints `(p.a', p.b')` of paths `p ∈ 𝒫`. -/
theorem card_maxDisjointAugPaths_ge {G : BipartiteGraph A B} {M M' SL SR : Finset (A × B)}
    {d : ℕ} (hM : G.IsMatching M) (hM' : M' ⊆ M)
    (hSL_sub : SL ⊆ (mainAlgoGL G M' M).edges)
    (hSL_degA : ∀ a, BipartiteGraph.degA SL a ≤ 1)
    (hSL_degB : ∀ b, BipartiteGraph.degB SL b ≤ d)
    (hSR_sub : SR ⊆ (mainAlgoGR G M' M).edges)
    (hSR_degB : ∀ b, BipartiteGraph.degB SR b ≤ 1)
    (hSR_degA : ∀ a, BipartiteGraph.degA SR a ≤ d) :
    (mainAlgoCandidatePaths SL SR M').card ≤ d * mainAlgoMaxDisjointCount SL SR M' := by
  classical
  have hMm := BipartiteGraph.isMatching_iff.mp hM
  let Pcand := mainAlgoCandidatePaths SL SR M'
  -- Uniqueness of edges in SL at fixed a and in SR at fixed b:
  have hSL_uniq : ∀ a b₁ b₂, (a, b₁) ∈ SL → (a, b₂) ∈ SL → b₁ = b₂ := by
    intro a b₁ b₂ h1 h2
    have hcard1 := hSL_degA a
    rw [BipartiteGraph.degA_eq_card_filter, Finset.card_le_one] at hcard1
    have hEq := hcard1 (a, b₁) (Finset.mem_filter.mpr ⟨h1, rfl⟩)
      (a, b₂) (Finset.mem_filter.mpr ⟨h2, rfl⟩)
    exact congrArg Prod.snd hEq
  have hSR_uniq : ∀ a₁ a₂ b, (a₁, b) ∈ SR → (a₂, b) ∈ SR → a₁ = a₂ := by
    intro a₁ a₂ b h1 h2
    have hcard1 := hSR_degB b
    rw [BipartiteGraph.degB_eq_card_filter, Finset.card_le_one] at hcard1
    have hEq := hcard1 (a₁, b) (Finset.mem_filter.mpr ⟨h1, rfl⟩)
      (a₂, b) (Finset.mem_filter.mpr ⟨h2, rfl⟩)
    exact congrArg Prod.fst hEq
  let Haux : BipartiteGraph A B := ⟨Pcand.image fun p => (p.a', p.b')⟩
  obtain ⟨CA, CB, hCcard, hCcov⟩ := Haux.exists_vertex_cover_card_eq_matchingNumber
  -- Step 1: |Pcand| ≤ d * (CA.card + CB.card) = d * Haux.matchingNumber
  have hP_sub : Pcand ⊆ CA.biUnion (fun u => Pcand.filter fun p => p.a' = u) ∪
      CB.biUnion (fun v => Pcand.filter fun p => p.b' = v) := by
    intro p hp
    have he : (p.a', p.b') ∈ Haux.edges := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    rcases hCcov (p.a', p.b') he with hu | hv
    · exact Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨p.a', hu, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨p.b', hv, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩)
  have hfiberA : ∀ u : A, (Pcand.filter fun p => p.a' = u).card ≤ d := by
    intro u
    have hinj :
        Set.InjOn (fun p : ThreeAugPath A B => (p.a', p.b)) (Pcand.filter fun p => p.a' = u) := by
      intro p₁ h₁ p₂ h₂ hEq
      have hp1 := mem_mainAlgoCandidatePaths_iff.mp (Finset.mem_filter.mp h₁).1
      have hp2 := mem_mainAlgoCandidatePaths_iff.mp (Finset.mem_filter.mp h₂).1
      have ha' : p₁.a' = p₂.a' := congrArg Prod.fst hEq
      have hb : p₁.b = p₂.b := congrArg Prod.snd hEq
      have ha : p₁.a = p₂.a := congrArg Prod.fst (hMm.2.2 _ (hM' hp1.2.1) _ (hM' hp2.2.1) hb)
      have hb' : p₁.b' = p₂.b' := hSL_uniq p₁.a p₁.b' p₂.b' hp1.1 (ha ▸ hp2.1)
      exact ThreeAugPath.ext ha ha' hb hb'
    calc (Pcand.filter fun p => p.a' = u).card
        = ((Pcand.filter fun p => p.a' = u).image fun p => (p.a', p.b)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ BipartiteGraph.degA SR u := Finset.card_le_card fun e he => by
          rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
          have hf := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨(mem_mainAlgoCandidatePaths_iff.mp hf.1).2.2, hf.2⟩
      _ ≤ d := hSR_degA u
  have hfiberB : ∀ v : B, (Pcand.filter fun p => p.b' = v).card ≤ d := by
    intro v
    have hinj :
        Set.InjOn (fun p : ThreeAugPath A B => (p.a, p.b')) (Pcand.filter fun p => p.b' = v) := by
      intro p₁ h₁ p₂ h₂ hEq
      have hp1 := mem_mainAlgoCandidatePaths_iff.mp (Finset.mem_filter.mp h₁).1
      have hp2 := mem_mainAlgoCandidatePaths_iff.mp (Finset.mem_filter.mp h₂).1
      have ha : p₁.a = p₂.a := congrArg Prod.fst hEq
      have hb' : p₁.b' = p₂.b' := congrArg Prod.snd hEq
      have hb : p₁.b = p₂.b := congrArg Prod.snd (hMm.2.1 _ (hM' hp1.2.1) _ (hM' hp2.2.1) ha)
      have ha' : p₁.a' = p₂.a' := hSR_uniq p₁.a' p₂.a' p₁.b hp1.2.2 (hb ▸ hp2.2.2)
      exact ThreeAugPath.ext ha ha' hb hb'
    calc (Pcand.filter fun p => p.b' = v).card
        = ((Pcand.filter fun p => p.b' = v).image fun p => (p.a, p.b')).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ BipartiteGraph.degB SL v := Finset.card_le_card fun e he => by
          rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
          have hf := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨(mem_mainAlgoCandidatePaths_iff.mp hf.1).1, hf.2⟩
      _ ≤ d := hSL_degB v
  have hP_le_mu : Pcand.card ≤ d * Haux.matchingNumber := by
    have hA : (CA.biUnion fun u => Pcand.filter fun p => p.a' = u).card ≤ d * CA.card :=
      Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun u _ => hfiberA u).trans
        (by simp [Nat.mul_comm]))
    have hB : (CB.biUnion fun v => Pcand.filter fun p => p.b' = v).card ≤ d * CB.card :=
      Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun v _ => hfiberB v).trans
        (by simp [Nat.mul_comm]))
    have h1 := (Finset.card_le_card hP_sub).trans (Finset.card_union_le _ _)
    rw [← hCcard, Nat.mul_add]
    omega
  -- Step 2: Lift a maximum matching Naux of Haux to a vertex-disjoint subset Q ⊆ Pcand
  obtain ⟨Naux, hNaux, hNaux_card⟩ := Haux.exists_maximum_matching
  have hNaux' := BipartiteGraph.isMatching_iff.mp hNaux
  have hex_lift : ∀ e ∈ Naux, ∃ p ∈ Pcand, p.a' = e.1 ∧ p.b' = e.2 := fun e he => by
    rcases Finset.mem_image.mp (hNaux'.1 he) with ⟨p, hp, hEq⟩
    exact ⟨p, hp, congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
  let lift : A × B → ThreeAugPath A B := fun e =>
    if h : e ∈ Naux then (hex_lift e h).choose else ⟨e.1, e.1, e.2, e.2⟩
  let Q := Naux.image lift
  have hQ_sub : Q ⊆ Pcand := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
    simp only [lift, he, ↓reduceDIte]
    exact (hex_lift e he).choose_spec.1
  have hQ_card : Q.card = Haux.matchingNumber := by
    rw [← hNaux_card]
    refine Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ hEq => ?_
    have h₁' : e₁ ∈ Naux := Finset.mem_coe.mp h₁
    have h₂' : e₂ ∈ Naux := Finset.mem_coe.mp h₂
    have hs1 := (hex_lift e₁ h₁').choose_spec
    have hs2 := (hex_lift e₂ h₂').choose_spec
    simp only [lift, h₁', h₂', ↓reduceDIte] at hEq
    exact Prod.ext (hs1.2.1.symm.trans ((congrArg ThreeAugPath.a' hEq).trans hs2.2.1))
      (hs1.2.2.symm.trans ((congrArg ThreeAugPath.b' hEq).trans hs2.2.2))
  have hQ_disj : IsVertexDisjointPathSet Q := by
    rw [isVertexDisjointPathSet_iff]
    intro p₁ h₁ p₂ h₂ hne
    rcases Finset.mem_image.mp h₁ with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨e₂, he₂, rfl⟩
    have hene : e₁ ≠ e₂ := fun h => hne (by rw [h])
    have hs1 := (hex_lift e₁ he₁).choose_spec
    have hs2 := (hex_lift e₂ he₂).choose_spec
    simp only [lift, he₁, he₂, ↓reduceDIte]
    set q₁ := (hex_lift e₁ he₁).choose
    set q₂ := (hex_lift e₂ he₂).choose
    have hq1 := mem_mainAlgoCandidatePaths_iff.mp hs1.1
    have hq2 := mem_mainAlgoCandidatePaths_iff.mp hs2.1
    have hq1L := BipartiteGraph.mem_induce_edges.mp (hSL_sub hq1.1)
    have hq1R := BipartiteGraph.mem_induce_edges.mp (hSR_sub hq1.2.2)
    have hq2L := BipartiteGraph.mem_induce_edges.mp (hSL_sub hq2.1)
    have hq2R := BipartiteGraph.mem_induce_edges.mp (hSR_sub hq2.2.2)
    have ha'_ne : q₁.a' ≠ q₂.a' := fun h =>
      hene (hNaux'.2.1 e₁ he₁ e₂ he₂ (hs1.2.1.symm.trans (h.trans hs2.2.1)))
    have hb'_ne : q₁.b' ≠ q₂.b' := fun h =>
      hene (hNaux'.2.2 e₁ he₁ e₂ he₂ (hs1.2.2.symm.trans (h.trans hs2.2.2)))
    have ha_ne : q₁.a ≠ q₂.a := fun h =>
      hb'_ne (hSL_uniq q₁.a q₁.b' q₂.b' hq1.1 (h ▸ hq2.1))
    have hb_ne : q₁.b ≠ q₂.b := fun h =>
      ha'_ne (hSR_uniq q₁.a' q₂.a' q₁.b hq1.2.2 (h ▸ hq2.2.2))
    have ha1_inM : q₁.a ∈ BipartiteGraph.leftVerts M :=
      BipartiteGraph.mem_leftVerts_iff.mpr ⟨q₁.b, hM' hq1.2.1⟩
    have ha2_inM : q₂.a ∈ BipartiteGraph.leftVerts M :=
      BipartiteGraph.mem_leftVerts_iff.mpr ⟨q₂.b, hM' hq2.2.1⟩
    have hb1_inM : q₁.b ∈ BipartiteGraph.rightVerts M :=
      BipartiteGraph.mem_rightVerts_iff.mpr ⟨q₁.a, hM' hq1.2.1⟩
    have hb2_inM : q₂.b ∈ BipartiteGraph.rightVerts M :=
      BipartiteGraph.mem_rightVerts_iff.mpr ⟨q₂.a, hM' hq2.2.1⟩
    rw [ThreeAugPath.vertexDisjoint_iff]
    refine ⟨ha_ne, ?_, ?_, ha'_ne, hb_ne, ?_, ?_, hb'_ne⟩
    · intro h; exact (Finset.mem_sdiff.mp hq2R.2.1).2 (h ▸ ha1_inM)
    · intro h; exact (Finset.mem_sdiff.mp hq1R.2.1).2 (h.symm ▸ ha2_inM)
    · intro h; exact (Finset.mem_sdiff.mp hq2L.2.2).2 (h ▸ hb1_inM)
    · intro h; exact (Finset.mem_sdiff.mp hq1L.2.2).2 (h.symm ▸ hb2_inM)
  have hQ_le : Haux.matchingNumber ≤ mainAlgoMaxDisjointCount SL SR M' := by
    rw [← hQ_card]
    exact card_le_mainAlgoMaxDisjointCount hQ_sub hQ_disj
  exact hP_le_mu.trans (Nat.mul_le_mul_left d hQ_le)

end Deterministic

/-! ### 2. Lemma `lem:main_algo_guarantee`: High-Probability Augmenting-Path Guarantee -/

section MainAlgoGuarantee

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Subsampled matching `M' ⊆ M` induced by a Boolean mask on the subtype `{e // e ∈ M}`. -/
@[expose]
def subsampleEdges (M : Finset (A × B)) (mask : {e : A × B // e ∈ M} → Bool) : Finset (A × B) :=
  M.attach.filter (fun e => mask e = true) |>.map ⟨Subtype.val, Subtype.val_injective⟩

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- Membership characterization of `subsampleEdges`. -/
@[simp]
theorem mem_subsampleEdges_iff {M : Finset (A × B)} {mask : {e : A × B // e ∈ M} → Bool}
    {e : A × B} : e ∈ subsampleEdges M mask ↔ ∃ h : e ∈ M, mask ⟨e, h⟩ = true := by
  simp only [subsampleEdges, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨x, hx⟩, hm, rfl⟩; exact ⟨hx, hm⟩
  · rintro ⟨h, hm⟩; exact ⟨⟨e, h⟩, hm, rfl⟩

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- `subsampleEdges M mask` is always a subset of `M`. -/
theorem subsampleEdges_subset (M : Finset (A × B)) (mask : {e : A × B // e ∈ M} → Bool) :
    subsampleEdges M mask ⊆ M := fun _ he => (mem_subsampleEdges_iff.mp he).1

/-- Transport of `subsamplePMF` along an equivalence `e : ι₁ ≃ ι₂`. -/
private theorem subsamplePMF_toOuterMeasure_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Set (ι₂ → Bool)) :
    ((subsamplePMF ι₁ p hp0 hp1).toOuterMeasure {m | (fun y => m (e.symm y)) ∈ E}).toReal =
      ((subsamplePMF ι₂ p hp0 hp1).toOuterMeasure E).toReal := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  let eqF : (ι₁ → Bool) ≃ (ι₂ → Bool) :=
    { toFun := fun m y => m (e.symm y)
      invFun := fun m' x => m' (e x)
      left_inv := fun m => by ext x; simp
      right_inv := fun m' => by ext y; simp }
  rw [← Equiv.sum_comp eqF.symm]
  refine Finset.sum_congr rfl fun m' _ => ?_
  have hmem : eqF.symm m' ∈ {m : ι₁ → Bool | (fun y => m (e.symm y)) ∈ E} ↔ m' ∈ E := by
    simp [eqF]
  have hmass : subsamplePMF ι₁ p hp0 hp1 (eqF.symm m') = subsamplePMF ι₂ p hp0 hp1 m' := by
    simp only [subsamplePMF_eq_pi, pi_apply, eqF, Equiv.coe_fn_symm_mk]
    exact Fintype.prod_equiv e _ _ fun _ => rfl
  simp only [hmem, hmass]

/-- Restricting a list stream `π` along an injective vertex embedding preserves `greedySemiMatching`
cardinality. -/
private theorem card_greedySemiMatching_map_equiv {X₁ X₂ Y : Type*} [DecidableEq X₁]
    [DecidableEq X₂] [DecidableEq Y] (f : X₁ → X₂) (hf : Function.Injective f) (d : ℕ)
    (l : List (X₁ × Y)) :
    (greedySemiMatching d (l.map fun e => (f e.1, e.2))).card = (greedySemiMatching d l).card := by
  let emb : X₁ × Y ↪ X₂ × Y := ⟨fun e => (f e.1, e.2), fun e₁ e₂ h =>
    Prod.ext (hf (congrArg (Prod.fst : X₂ × Y → X₂) h))
      (congrArg (Prod.snd : X₂ × Y → Y) h)⟩
  have hfold : ∀ (S : Finset (X₁ × Y)) (xs : List (X₁ × Y)),
      (xs.map fun e => (f e.1, e.2)).foldl (greedySemiStep d) (S.map emb) =
        (xs.foldl (greedySemiStep d) S).map emb := by
    intro S xs
    induction xs generalizing S with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.map_cons, List.foldl_cons]
      have hdegA : BipartiteGraph.degA (S.map emb) (f e.1) = BipartiteGraph.degA S e.1 := by
        rw [BipartiteGraph.degA_eq_card_filter, BipartiteGraph.degA_eq_card_filter,
          ← Finset.card_map emb]
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_map, emb]
        constructor
        · rintro ⟨⟨x', hx', rfl⟩, hfe⟩
          exact ⟨x', ⟨hx', hf hfe⟩, rfl⟩
        · rintro ⟨x', ⟨hx', hfe⟩, rfl⟩
          exact ⟨⟨x', hx', rfl⟩, congrArg f hfe⟩
      have hdegB : BipartiteGraph.degB (S.map emb) e.2 = BipartiteGraph.degB S e.2 := by
        rw [BipartiteGraph.degB_eq_card_filter, BipartiteGraph.degB_eq_card_filter,
          ← Finset.card_map emb]
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_map, emb]
        constructor
        · rintro ⟨⟨x', hx', rfl⟩, h2⟩; exact ⟨x', ⟨hx', h2⟩, rfl⟩
        · rintro ⟨x', ⟨hx', h2⟩, rfl⟩; exact ⟨⟨x', hx', rfl⟩, h2⟩
      have hstep : greedySemiStep d (S.map emb) (f e.1, e.2) =
          (greedySemiStep d S e).map emb := by
        rw [greedySemiStep_eq_ite, greedySemiStep_eq_ite]
        simp only [hdegA, hdegB]
        split_ifs
        · rw [Finset.map_insert]; rfl
        · rfl
      rw [hstep]
      exact ih (greedySemiStep d S e)
  have h0 := hfold ∅ l
  simp only [Finset.map_empty] at h0
  rw [greedySemiMatching_eq_foldl, greedySemiMatching_eq_foldl, h0, Finset.card_map]

/-- **Lemma (`lem:main_algo_guarantee`, main.tex:488–522)**: Let `G = (A, B, E)` be a bipartite
graph with `μ(G) ≥ 1`, `π` an edge stream of `G`, `M` a maximal matching of `G` with
`|M| = (1/2 + ε) * μ(G)`, `p ∈ (0, 1]`, and `d ≥ 1`. Under independent Bernoulli(`p`) edge
subsampling `M' ⊆ M`, Algorithm 3 finds `|𝒬|` vertex-disjoint 3-augmenting paths satisfying
`|𝒬| ≥ ((1 - 2 ε) / (d + p) - (1 + 2 ε) / (2 d)) * p * μ(G) - (15 / d) * √(d * μ(G) * ln μ(G))`
with probability at least `1 - μ(G) ^ (-16)`. -/
theorem main_algo_aug_paths_guarantee (G : BipartiteGraph A B) (π : List (A × B))
    (hπ : IsEdgeStream G π) {M : Finset (A × B)} (hM : G.IsMaximalMatching M)
    (hmu : 1 ≤ G.matchingNumber) {d : ℕ} (hd : 1 ≤ d) {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hMcard : (M.card : ℝ) = (1 / 2 + ε) * (G.matchingNumber : ℝ)) :
    1 - ((G.matchingNumber : ℝ) ^ (16 : ℕ))⁻¹ ≤
      ((subsamplePMF {e : A × B // e ∈ M} p hp0.le hp1).toOuterMeasure
        {mask |
          let M' := subsampleEdges M mask
          let SL := mainAlgoSL π M' M d
          let SR := mainAlgoSR π M' M d
          ((1 - 2 * ε) / ((d : ℝ) + p) - (1 + 2 * ε) / (2 * (d : ℝ))) * p *
              (G.matchingNumber : ℝ) -
            (15 / (d : ℝ)) * Real.sqrt ((d : ℝ) * (G.matchingNumber : ℝ) *
              Real.log (G.matchingNumber : ℝ)) ≤
          (mainAlgoMaxDisjointCount SL SR M' : ℝ)}).toReal := by
  classical
  let P := subsamplePMF {e : A × B // e ∈ M} p hp0.le hp1
  by_cases hmu2 : 2 ≤ G.matchingNumber
  · obtain ⟨hMm, _⟩ := BipartiteGraph.isMaximalMatching_iff.mp hM
    have hMm' := BipartiteGraph.isMatching_iff.mp hMm
    have hd_pos : (0 : ℝ) < d := by positivity
    have hmu_pos : (0 : ℝ) < G.matchingNumber := by positivity
    have hmu_gt1 : (1 : ℝ) < G.matchingNumber := by exact_mod_cast (by omega : 1 < G.matchingNumber)
    have hlog_pos : 0 < Real.log (G.matchingNumber : ℝ) := Real.log_pos hmu_gt1
    let G_L := G.induce (BipartiteGraph.leftVerts M) (Finset.univ \ BipartiteGraph.rightVerts M)
    let G_R := G.induce (Finset.univ \ BipartiteGraph.leftVerts M) (BipartiteGraph.rightVerts M)
    let errS : ℝ := 6 * Real.sqrt ((d : ℝ) * (G.matchingNumber : ℝ) *
      Real.log (G.matchingNumber : ℝ))
    let errM : ℝ := 3 * Real.sqrt ((G.matchingNumber : ℝ) * Real.log (G.matchingNumber : ℝ))
    -- Bad event 1: |S_L| too small
    let badL : Set ({e : A × B // e ∈ M} → Bool) :=
      {mask | ((mainAlgoSL π (subsampleEdges M mask) M d).card : ℝ) <
        ((d : ℝ) / ((d : ℝ) + p)) * p * (G_L.matchingNumber : ℝ) - errS}
    -- Bad event 2: |S_R| too small
    let badR : Set ({e : A × B // e ∈ M} → Bool) :=
      {mask | ((mainAlgoSR π (subsampleEdges M mask) M d).card : ℝ) <
        ((d : ℝ) / ((d : ℝ) + p)) * p * (G_R.matchingNumber : ℝ) - errS}
    -- Bad event 3: |M'| too large
    let badM : Set ({e : A × B // e ∈ M} → Bool) :=
      {mask | p * (M.card : ℝ) + errM ≤ ((subsampleEdges M mask).card : ℝ)}
    -- 1. Bound Pr[badL] ≤ μ(G)^(-18) using greedySemiMatching_high_prob_scale on A_L
    have hbadL : (P.toOuterMeasure badL).toReal ≤ ((G.matchingNumber : ℝ) ^ (18 : ℕ))⁻¹ := by
      let AL := {a : A // a ∈ BipartiteGraph.leftVerts M}
      let eqL : {e : A × B // e ∈ M} ≃ AL :=
        Equiv.ofBijective
          (fun e => ⟨e.1.1, BipartiteGraph.mem_leftVerts_iff.mpr ⟨e.1.2, e.2⟩⟩)
          ⟨fun e₁ e₂ h => Subtype.ext (hMm'.2.1 e₁.1 e₁.2 e₂.1 e₂.2 (congrArg Subtype.val h)),
           fun ⟨a, ha⟩ => by
             obtain ⟨b, hb⟩ := BipartiteGraph.mem_leftVerts_iff.mp ha
             exact ⟨⟨(a, b), hb⟩, rfl⟩⟩
      let GL_sub : BipartiteGraph AL B :=
        ⟨(Finset.univ.filter fun e : AL × B => (e.1.1, e.2) ∈ G_L.edges)⟩
      let πL : List (AL × B) :=
        (substream π (BipartiteGraph.leftVerts M)
          (Finset.univ \ BipartiteGraph.rightVerts M)).pmap
          (fun e (h : e.1 ∈ BipartiteGraph.leftVerts M) => (⟨e.1, h⟩, e.2))
          (fun _ h => (mem_substream_iff.mp h).2.1)
      have hπL_stream : IsEdgeStream GL_sub πL := by
        have hsub_st := isEdgeStream_iff.mp (isEdgeStream_substream hπ
          (BipartiteGraph.leftVerts M) (Finset.univ \ BipartiteGraph.rightVerts M))
        rw [isEdgeStream_iff]
        refine ⟨?_, fun e => ?_⟩
        · exact hsub_st.1.pmap (fun e₁ h₁ e₂ h₂ hEq =>
            Prod.ext (congrArg (fun p : AL × B => p.1.1) hEq)
              (congrArg (Prod.snd : AL × B → B) hEq))
        · simp only [πL, GL_sub, List.mem_pmap, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact (hsub_st.2 x).mp hx
          · intro he
            exact ⟨(e.1.1, e.2), (hsub_st.2 _).mpr he, rfl⟩
      have hGL_mu : GL_sub.matchingNumber = G_L.matchingNumber := by
        let emb : AL × B ↪ A × B := ⟨fun e => (e.1.1, e.2), fun e₁ e₂ h =>
          Prod.ext (Subtype.ext (congrArg (Prod.fst : A × B → A) h))
            (congrArg (Prod.snd : A × B → B) h)⟩
        apply le_antisymm
        · obtain ⟨N, hN, hNc⟩ := GL_sub.exists_maximum_matching
          have hN' := BipartiteGraph.isMatching_iff.mp hN
          have hNm : G_L.IsMatching (N.map emb) := by
            rw [BipartiteGraph.isMatching_iff]
            refine ⟨fun e he => ?_, fun e₁ h₁ e₂ h₂ ha => ?_, fun e₁ h₁ e₂ h₂ hb => ?_⟩
            · rcases Finset.mem_map.mp he with ⟨x, hx, rfl⟩
              exact (Finset.mem_filter.mp (hN'.1 hx)).2
            · rcases Finset.mem_map.mp h₁ with ⟨x₁, hx₁, rfl⟩
              rcases Finset.mem_map.mp h₂ with ⟨x₂, hx₂, rfl⟩
              exact congrArg emb (hN'.2.1 x₁ hx₁ x₂ hx₂ (Subtype.ext ha))
            · rcases Finset.mem_map.mp h₁ with ⟨x₁, hx₁, rfl⟩
              rcases Finset.mem_map.mp h₂ with ⟨x₂, hx₂, rfl⟩
              exact congrArg emb (hN'.2.2 x₁ hx₁ x₂ hx₂ hb)
          rw [← hNc, ← Finset.card_map emb]
          exact hNm.card_le_matchingNumber
        · obtain ⟨N, hN, hNc⟩ := G_L.exists_maximum_matching
          have hN' := BipartiteGraph.isMatching_iff.mp hN
          let N' : Finset (AL × B) := Finset.univ.filter fun e => (e.1.1, e.2) ∈ N
          have hN'm : GL_sub.IsMatching N' := by
            rw [BipartiteGraph.isMatching_iff]
            refine ⟨fun e he => Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hN'.1 (Finset.mem_filter.mp he).2⟩,
              fun e₁ h₁ e₂ h₂ ha => ?_, fun e₁ h₁ e₂ h₂ hb => ?_⟩
            · have hEq := hN'.2.1 _ (Finset.mem_filter.mp h₁).2 _ (Finset.mem_filter.mp h₂).2
                (congrArg Subtype.val ha)
              exact Prod.ext ha (congrArg (Prod.snd : A × B → B) hEq)
            · have hEq := hN'.2.2 _ (Finset.mem_filter.mp h₁).2 _ (Finset.mem_filter.mp h₂).2 hb
              exact Prod.ext (Subtype.ext (congrArg Prod.fst hEq)) hb
          have hN'c : N'.card = N.card := by
            rw [← Finset.card_map emb]
            congr 1
            ext ⟨a, b⟩
            simp only [N', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb]
            constructor
            · rintro ⟨⟨⟨u, _⟩, v⟩, huv, hEq⟩
              cases hEq; exact huv
            · intro hab
              have ha := (BipartiteGraph.mem_induce_edges.mp (hN'.1 hab)).2.1
              exact ⟨(⟨a, ha⟩, b), hab, rfl⟩
          rw [← hNc, ← hN'c]
          exact hN'm.card_le_matchingNumber
      have hGL_le_G : GL_sub.matchingNumber ≤ G.matchingNumber := by
        rw [hGL_mu]
        exact BipartiteGraph.matchingNumber_mono (Finset.filter_subset _ _)
      have hcard_eq : ∀ mask : {e : A × B // e ∈ M} → Bool,
          (mainAlgoSL π (subsampleEdges M mask) M d).card =
            (greedySemiMatching d
              (substream πL (filterByMask Finset.univ (fun a => mask (eqL.symm a)))
                Finset.univ)).card := by
        intro mask
        have hmap_eq : (substream πL (filterByMask Finset.univ (fun a => mask (eqL.symm a)))
              Finset.univ).map (fun e : AL × B => (e.1.1, e.2)) =
            substream π (BipartiteGraph.leftVerts (subsampleEdges M mask))
              (Finset.univ \ BipartiteGraph.rightVerts M) := by
          have hpred : ∀ e : A × B,
              (e.1 ∈ BipartiteGraph.leftVerts (subsampleEdges M mask) ∧
                e.2 ∈ Finset.univ \ BipartiteGraph.rightVerts M) ↔
              ((e.1 ∈ BipartiteGraph.leftVerts M ∧
                e.2 ∈ Finset.univ \ BipartiteGraph.rightVerts M) ∧
                ∃ h : e.1 ∈ BipartiteGraph.leftVerts M, mask (eqL.symm ⟨e.1, h⟩) = true) := by
            intro e
            constructor
            · rintro ⟨ha, hb⟩
              obtain ⟨b, hb'⟩ := BipartiteGraph.mem_leftVerts_iff.mp ha
              obtain ⟨hMeb, hmask⟩ := mem_subsampleEdges_iff.mp hb'
              have haM : e.1 ∈ BipartiteGraph.leftVerts M :=
                BipartiteGraph.mem_leftVerts_iff.mpr ⟨b, hMeb⟩
              refine ⟨⟨haM, hb⟩, haM, ?_⟩
              have hsym : eqL.symm ⟨e.1, haM⟩ = ⟨(e.1, b), hMeb⟩ := by
                apply eqL.injective
                rw [eqL.apply_symm_apply]
                rfl
              rwa [hsym]
            · rintro ⟨⟨_, hb⟩, haM, hmask⟩
              refine ⟨?_, hb⟩
              let em := eqL.symm ⟨e.1, haM⟩
              have hfst : em.1.1 = e.1 := congrArg Subtype.val (eqL.apply_symm_apply ⟨e.1, haM⟩)
              exact BipartiteGraph.mem_leftVerts_iff.mpr
                ⟨em.1.2, mem_subsampleEdges_iff.mpr ⟨hfst ▸ em.2, by
                  have hEq : (⟨(e.1, em.1.2), hfst ▸ em.2⟩ : {e // e ∈ M}) = em :=
                    Subtype.ext (Prod.ext hfst.symm rfl)
                  rw [hEq]; exact hmask⟩⟩
          have hmap_gen : ∀ l : List (A × B),
              (substream ((substream l (BipartiteGraph.leftVerts M)
                  (Finset.univ \ BipartiteGraph.rightVerts M)).pmap
                  (fun e (h : e.1 ∈ BipartiteGraph.leftVerts M) => (⟨e.1, h⟩, e.2))
                  (fun _ h => (mem_substream_iff.mp h).2.1))
                (filterByMask Finset.univ (fun a => mask (eqL.symm a))) Finset.univ).map
                (fun e : AL × B => (e.1.1, e.2)) =
              substream l (BipartiteGraph.leftVerts (subsampleEdges M mask))
                (Finset.univ \ BipartiteGraph.rightVerts M) := by
            intro l
            induction l with
            | nil => simp [substream_nil]
            | cons e rest ih =>
              simp only [substream_eq_filter, mem_filterByMask_iff, Finset.mem_univ, true_and,
                and_true] at ih ⊢
              simp only [List.filter_cons]
              by_cases h1 : e.1 ∈ BipartiteGraph.leftVerts M ∧
                  e.2 ∈ Finset.univ \ BipartiteGraph.rightVerts M
              · have h1d : decide (e.1 ∈ BipartiteGraph.leftVerts M ∧
                    e.2 ∈ Finset.univ \ BipartiteGraph.rightVerts M) = true := decide_eq_true h1
                simp only [h1d, ↓reduceIte, List.pmap_cons, List.filter_cons]
                by_cases h2 : mask (eqL.symm ⟨e.1, h1.1⟩) = true
                · have hL : decide (e.1 ∈ BipartiteGraph.leftVerts (subsampleEdges M mask) ∧
                      e.2 ∈ Finset.univ \ BipartiteGraph.rightVerts M) = true :=
                    decide_eq_true ((hpred e).mpr ⟨h1, h1.1, h2⟩)
                  simp only [decide_eq_true h2, ↓reduceIte, List.map_cons, hL]
                  exact congrArg (List.cons e) ih
                · have hL : decide (e.1 ∈ BipartiteGraph.leftVerts (subsampleEdges M mask) ∧
                      e.2 ∈ Finset.univ \ BipartiteGraph.rightVerts M) = false :=
                    decide_eq_false fun hc => by
                      obtain ⟨_, _, h2'⟩ := (hpred e).mp hc
                      exact h2 h2'
                  simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte, hL]
                  exact ih
              · have h1d : decide (e.1 ∈ BipartiteGraph.leftVerts M ∧
                    e.2 ∈ Finset.univ \ BipartiteGraph.rightVerts M) = false := decide_eq_false h1
                have hL : decide (e.1 ∈ BipartiteGraph.leftVerts (subsampleEdges M mask) ∧
                    e.2 ∈ Finset.univ \ BipartiteGraph.rightVerts M) = false :=
                  decide_eq_false fun hc => h1 ((hpred e).mp hc).1
                simp only [h1d, hL, Bool.false_eq_true, ↓reduceIte]
                exact ih
          exact hmap_gen π
        rw [mainAlgoSL_eq, ← hmap_eq]
        exact card_greedySemiMatching_map_equiv Subtype.val Subtype.val_injective d _
      have hbadL_eq : badL = {mask | (fun a => mask (eqL.symm a)) ∈
          {m : AL → Bool | ((greedySemiMatching d
            (substream πL (filterByMask Finset.univ m) Finset.univ)).card : ℝ) <
            ((d : ℝ) / ((d : ℝ) + p)) * p * (GL_sub.matchingNumber : ℝ) - errS}} := by
        ext mask
        simp only [badL, Set.mem_ofPred_eq, hcard_eq, hGL_mu]
      rw [hbadL_eq, subsamplePMF_toOuterMeasure_equiv eqL hp0.le hp1]
      exact greedySemiMatching_high_prob_scale GL_sub πL hπL_stream hd hmu2 hGL_le_G hp0 hp1
    -- 2. Bound Pr[badR] ≤ μ(G)^(-18) symmetrically via swap on B_R
    have hbadR : (P.toOuterMeasure badR).toReal ≤ ((G.matchingNumber : ℝ) ^ (18 : ℕ))⁻¹ := by
      let BR := {b : B // b ∈ BipartiteGraph.rightVerts M}
      let eqR : {e : A × B // e ∈ M} ≃ BR :=
        Equiv.ofBijective
          (fun e => ⟨e.1.2, BipartiteGraph.mem_rightVerts_iff.mpr ⟨e.1.1, e.2⟩⟩)
          ⟨fun e₁ e₂ h => Subtype.ext (hMm'.2.2 e₁.1 e₁.2 e₂.1 e₂.2 (congrArg Subtype.val h)),
           fun ⟨b, hb⟩ => by
             obtain ⟨a, ha⟩ := BipartiteGraph.mem_rightVerts_iff.mp hb
             exact ⟨⟨(a, b), ha⟩, rfl⟩⟩
      let GR_sub : BipartiteGraph BR A :=
        ⟨Finset.univ.filter fun e : BR × A => (e.2, e.1.1) ∈ G_R.edges⟩
      let πR : List (BR × A) :=
        (substream π (Finset.univ \ BipartiteGraph.leftVerts M)
          (BipartiteGraph.rightVerts M)).pmap
          (fun e (h : e.2 ∈ BipartiteGraph.rightVerts M) => (⟨e.2, h⟩, e.1))
          (fun _ h => (mem_substream_iff.mp h).2.2)
      have hπR_stream : IsEdgeStream GR_sub πR := by
        have hsub_st := isEdgeStream_iff.mp (isEdgeStream_substream hπ
          (Finset.univ \ BipartiteGraph.leftVerts M) (BipartiteGraph.rightVerts M))
        rw [isEdgeStream_iff]
        refine ⟨?_, fun e => ?_⟩
        · exact hsub_st.1.pmap (fun e₁ h₁ e₂ h₂ hEq =>
            Prod.ext (congrArg Prod.snd hEq) (congrArg (fun p => p.1.1) hEq))
        · simp only [πR, GR_sub, List.mem_pmap, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact (hsub_st.2 x).mp hx
          · intro he; exact ⟨(e.2, e.1.1), (hsub_st.2 _).mpr he, rfl⟩
      have hGR_mu : GR_sub.matchingNumber = G_R.matchingNumber := by
        let emb : BR × A ↪ A × B := ⟨fun e => (e.2, e.1.1), fun e₁ e₂ h =>
          Prod.ext (Subtype.ext (congrArg Prod.snd h)) (congrArg Prod.fst h)⟩
        apply le_antisymm
        · obtain ⟨N, hN, hNc⟩ := GR_sub.exists_maximum_matching
          have hN' := BipartiteGraph.isMatching_iff.mp hN
          have hNm : G_R.IsMatching (N.map emb) := by
            rw [BipartiteGraph.isMatching_iff]
            refine ⟨fun e he => ?_, fun e₁ h₁ e₂ h₂ ha => ?_, fun e₁ h₁ e₂ h₂ hb => ?_⟩
            · rcases Finset.mem_map.mp he with ⟨x, hx, rfl⟩
              exact (Finset.mem_filter.mp (hN'.1 hx)).2
            · rcases Finset.mem_map.mp h₁ with ⟨x₁, hx₁, rfl⟩
              rcases Finset.mem_map.mp h₂ with ⟨x₂, hx₂, rfl⟩
              exact congrArg emb (hN'.2.2 x₁ hx₁ x₂ hx₂ ha)
            · rcases Finset.mem_map.mp h₁ with ⟨x₁, hx₁, rfl⟩
              rcases Finset.mem_map.mp h₂ with ⟨x₂, hx₂, rfl⟩
              exact congrArg emb (hN'.2.1 x₁ hx₁ x₂ hx₂ (Subtype.ext hb))
          rw [← hNc, ← Finset.card_map emb]
          exact hNm.card_le_matchingNumber
        · obtain ⟨N, hN, hNc⟩ := G_R.exists_maximum_matching
          have hN' := BipartiteGraph.isMatching_iff.mp hN
          let N' : Finset (BR × A) := Finset.univ.filter fun e => (e.2, e.1.1) ∈ N
          have hN'm : GR_sub.IsMatching N' := by
            rw [BipartiteGraph.isMatching_iff]
            refine ⟨fun e he => Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hN'.1 (Finset.mem_filter.mp he).2⟩,
              fun e₁ h₁ e₂ h₂ hb => ?_, fun e₁ h₁ e₂ h₂ ha => ?_⟩
            · have hEq := hN'.2.2 _ (Finset.mem_filter.mp h₁).2 _ (Finset.mem_filter.mp h₂).2
                (congrArg Subtype.val hb)
              exact Prod.ext hb (congrArg Prod.fst hEq)
            · have hEq := hN'.2.1 _ (Finset.mem_filter.mp h₁).2 _ (Finset.mem_filter.mp h₂).2 ha
              exact Prod.ext (Subtype.ext (congrArg Prod.snd hEq)) ha
          have hN'c : N'.card = N.card := by
            rw [← Finset.card_map emb]
            congr 1
            ext ⟨a, b⟩
            simp only [N', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb]
            constructor
            · rintro ⟨⟨⟨v, _⟩, u⟩, huv, hEq⟩; cases hEq; exact huv
            · intro hab
              have hb := (BipartiteGraph.mem_induce_edges.mp (hN'.1 hab)).2.2
              exact ⟨(⟨b, hb⟩, a), hab, rfl⟩
          rw [← hNc, ← hN'c]
          exact hN'm.card_le_matchingNumber
      have hGR_le_G : GR_sub.matchingNumber ≤ G.matchingNumber := by
        rw [hGR_mu]
        exact BipartiteGraph.matchingNumber_mono (Finset.filter_subset _ _)
      have hcard_eq : ∀ mask : {e : A × B // e ∈ M} → Bool,
          (mainAlgoSR π (subsampleEdges M mask) M d).card =
            (greedySemiMatching d
              (substream πR (filterByMask Finset.univ (fun b => mask (eqR.symm b)))
                Finset.univ)).card := by
        intro mask
        have hmap_eq : (substream πR (filterByMask Finset.univ (fun b => mask (eqR.symm b)))
              Finset.univ).map (fun e : BR × A => (e.1.1, e.2)) =
            (substream π (Finset.univ \ BipartiteGraph.leftVerts M)
              (BipartiteGraph.rightVerts (subsampleEdges M mask))).map Prod.swap := by
          have hpred : ∀ e : A × B,
              (e.1 ∈ Finset.univ \ BipartiteGraph.leftVerts M ∧
                e.2 ∈ BipartiteGraph.rightVerts (subsampleEdges M mask)) ↔
              ((e.1 ∈ Finset.univ \ BipartiteGraph.leftVerts M ∧
                e.2 ∈ BipartiteGraph.rightVerts M) ∧
                ∃ h : e.2 ∈ BipartiteGraph.rightVerts M, mask (eqR.symm ⟨e.2, h⟩) = true) := by
            intro e
            constructor
            · rintro ⟨ha, hb⟩
              obtain ⟨a, ha'⟩ := BipartiteGraph.mem_rightVerts_iff.mp hb
              obtain ⟨hMea, hmask⟩ := mem_subsampleEdges_iff.mp ha'
              have hbM : e.2 ∈ BipartiteGraph.rightVerts M :=
                BipartiteGraph.mem_rightVerts_iff.mpr ⟨a, hMea⟩
              refine ⟨⟨ha, hbM⟩, hbM, ?_⟩
              have hsym : eqR.symm ⟨e.2, hbM⟩ = ⟨(a, e.2), hMea⟩ := by
                apply eqR.injective
                rw [eqR.apply_symm_apply]
                rfl
              rwa [hsym]
            · rintro ⟨⟨ha, _⟩, hbM, hmask⟩
              refine ⟨ha, ?_⟩
              let em := eqR.symm ⟨e.2, hbM⟩
              have hsnd : em.1.2 = e.2 := congrArg Subtype.val (eqR.apply_symm_apply ⟨e.2, hbM⟩)
              exact BipartiteGraph.mem_rightVerts_iff.mpr
                ⟨em.1.1, mem_subsampleEdges_iff.mpr ⟨hsnd ▸ em.2, by
                  have hEq : (⟨(em.1.1, e.2), hsnd ▸ em.2⟩ : {e // e ∈ M}) = em :=
                    Subtype.ext (Prod.ext rfl hsnd.symm)
                  rw [hEq]; exact hmask⟩⟩
          have hmap_gen : ∀ l : List (A × B),
              (substream ((substream l (Finset.univ \ BipartiteGraph.leftVerts M)
                  (BipartiteGraph.rightVerts M)).pmap
                  (fun e (h : e.2 ∈ BipartiteGraph.rightVerts M) => (⟨e.2, h⟩, e.1))
                  (fun _ h => (mem_substream_iff.mp h).2.2))
                (filterByMask Finset.univ (fun b => mask (eqR.symm b))) Finset.univ).map
                (fun e : BR × A => (e.1.1, e.2)) =
              (substream l (Finset.univ \ BipartiteGraph.leftVerts M)
                (BipartiteGraph.rightVerts (subsampleEdges M mask))).map Prod.swap := by
            intro l
            induction l with
            | nil => simp [substream_nil]
            | cons e rest ih =>
              simp only [substream_eq_filter, mem_filterByMask_iff, Finset.mem_univ, true_and,
                and_true] at ih ⊢
              simp only [List.filter_cons]
              by_cases h1 : e.1 ∈ Finset.univ \ BipartiteGraph.leftVerts M ∧
                  e.2 ∈ BipartiteGraph.rightVerts M
              · have h1d : decide (e.1 ∈ Finset.univ \ BipartiteGraph.leftVerts M ∧
                    e.2 ∈ BipartiteGraph.rightVerts M) = true := decide_eq_true h1
                simp only [h1d, ↓reduceIte, List.pmap_cons, List.filter_cons]
                by_cases h2 : mask (eqR.symm ⟨e.2, h1.2⟩) = true
                · have hR : decide (e.1 ∈ Finset.univ \ BipartiteGraph.leftVerts M ∧
                      e.2 ∈ BipartiteGraph.rightVerts (subsampleEdges M mask)) = true :=
                    decide_eq_true ((hpred e).mpr ⟨h1, h1.2, h2⟩)
                  simp only [decide_eq_true h2, ↓reduceIte, List.map_cons, hR]
                  exact congrArg (List.cons (e.2, e.1)) ih
                · have hR : decide (e.1 ∈ Finset.univ \ BipartiteGraph.leftVerts M ∧
                      e.2 ∈ BipartiteGraph.rightVerts (subsampleEdges M mask)) = false :=
                    decide_eq_false fun hc => by
                      obtain ⟨_, _, h2'⟩ := (hpred e).mp hc
                      exact h2 h2'
                  simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte, hR]
                  exact ih
              · have h1d : decide (e.1 ∈ Finset.univ \ BipartiteGraph.leftVerts M ∧
                    e.2 ∈ BipartiteGraph.rightVerts M) = false := decide_eq_false h1
                have hR : decide (e.1 ∈ Finset.univ \ BipartiteGraph.leftVerts M ∧
                    e.2 ∈ BipartiteGraph.rightVerts (subsampleEdges M mask)) = false :=
                  decide_eq_false fun hc => h1 ((hpred e).mp hc).1
                simp only [h1d, hR, Bool.false_eq_true, ↓reduceIte]
                exact ih
          exact hmap_gen π
        rw [mainAlgoSR_eq, Finset.card_map, ← hmap_eq]
        exact card_greedySemiMatching_map_equiv Subtype.val Subtype.val_injective d _
      have hbadR_eq : badR = {mask | (fun b => mask (eqR.symm b)) ∈
          {m : BR → Bool | ((greedySemiMatching d
            (substream πR (filterByMask Finset.univ m) Finset.univ)).card : ℝ) <
            ((d : ℝ) / ((d : ℝ) + p)) * p * (GR_sub.matchingNumber : ℝ) - errS}} := by
        ext mask
        simp only [badR, Set.mem_ofPred_eq, hcard_eq, hGR_mu]
      rw [hbadR_eq, subsamplePMF_toOuterMeasure_equiv eqR hp0.le hp1]
      exact greedySemiMatching_high_prob_scale GR_sub πR hπR_stream hd hmu2 hGR_le_G hp0 hp1
    -- 3. Bound Pr[badM] ≤ μ(G)^(-18) via Hoeffding (`pi_sum_ge_mean_add`)
    have hbadM : (P.toOuterMeasure badM).toReal ≤ ((G.matchingNumber : ℝ) ^ (18 : ℕ))⁻¹ := by
      by_cases hM0 : M.card = 0
      · have hempty : badM = ∅ := by
          ext mask
          simp only [badM, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          have hsub0 : (subsampleEdges M mask).card = 0 :=
            Nat.eq_zero_of_le_zero
              ((Finset.card_le_card (subsampleEdges_subset M mask)).trans_eq hM0)
          rw [hM0, hsub0, Nat.cast_zero, mul_zero, zero_add]
          positivity
        rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
        positivity
      · have hMpos : (0 : ℝ) < M.card := by
          have : 0 < M.card := Nat.pos_of_ne_zero hM0
          exact_mod_cast this
        have hM_le_mu : (M.card : ℝ) ≤ (G.matchingNumber : ℝ) := by
          exact_mod_cast hMm.card_le_matchingNumber
        let score : {e : A × B // e ∈ M} → Bool → ℝ := fun _ b => if b then 1 else 0
        have hscore : ∀ i a, a ∈ (bernoulliPMF p hp0.le hp1).support →
            score i a ∈ Set.Icc 0 (1 : ℝ) := fun _ a _ => by
          cases a <;> simp [score]
        have hmean : (∑ _i : {e : A × B // e ∈ M}, ∑ a : Bool,
            (bernoulliPMF p hp0.le hp1 a).toReal * score _i a) = p * (M.card : ℝ) := by
          have h1 : ∀ i : {e : A × B // e ∈ M},
              (∑ a : Bool, (bernoulliPMF p hp0.le hp1 a).toReal * score i a) = p := fun _ => by
            rw [Fintype.sum_bool]
            simp [score]
          simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
        have hsum_eq : ∀ mask : {e : A × B // e ∈ M} → Bool,
            (∑ i : {e : A × B // e ∈ M}, score i (mask i)) =
              ((subsampleEdges M mask).card : ℝ) := by
          intro mask
          simp only [subsampleEdges, Finset.card_map, score]
          rw [← Finset.sum_filter]
          simp
        have hbadM_eq : badM = {mask | (∑ i : {e : A × B // e ∈ M}, ∑ a : Bool,
              (bernoulliPMF p hp0.le hp1 a).toReal * score i a) + errM ≤
            ∑ i : {e : A × B // e ∈ M}, score i (mask i)} := by
          ext mask
          simp only [badM, Set.mem_ofPred_eq, hmean, hsum_eq]
        rw [hbadM_eq]
        have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add
          (fun _ : {e : A × B // e ∈ M} => bernoulliPMF p hp0.le hp1) score
          zero_le_one hscore (by positivity : 0 ≤ errM)
        refine hhoeff.trans ?_
        have herrM_sq : errM ^ 2 =
            9 * ((G.matchingNumber : ℝ) * Real.log (G.matchingNumber : ℝ)) := by
          dsimp only [errM]
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          ring
        have hcardM : (Fintype.card {e : A × B // e ∈ M} : ℝ) = (M.card : ℝ) := by
          rw [Fintype.card_coe]
        have hexp_le : -2 * errM ^ 2 / ((Fintype.card {e : A × B // e ∈ M} : ℝ) * 1 ^ 2) ≤
            -(18 * Real.log (G.matchingNumber : ℝ)) := by
          rw [hcardM, one_pow, mul_one, herrM_sq, neg_mul, neg_div, neg_le_neg_iff,
            le_div_iff₀ hMpos]
          nlinarith
        calc Real.exp (-2 * errM ^ 2 / ((Fintype.card {e : A × B // e ∈ M} : ℝ) * 1 ^ 2))
            ≤ Real.exp (-(18 * Real.log (G.matchingNumber : ℝ))) := Real.exp_le_exp.mpr hexp_le
          _ = ((G.matchingNumber : ℝ) ^ (18 : ℕ))⁻¹ := by
              rw [Real.exp_neg,
                show (18 : ℝ) * Real.log (G.matchingNumber : ℝ) =
                  ((18 : ℕ) : ℝ) * Real.log (G.matchingNumber : ℝ) by norm_num,
                ← Real.log_pow, Real.exp_log (by positivity)]
    -- 4. Combine deterministic bounds on good event (complement of badL ∪ badR ∪ badM)
    let good : Set ({e : A × B // e ∈ M} → Bool) :=
      {mask |
        let M' := subsampleEdges M mask
        let SL := mainAlgoSL π M' M d
        let SR := mainAlgoSR π M' M d
        ((1 - 2 * ε) / ((d : ℝ) + p) - (1 + 2 * ε) / (2 * (d : ℝ))) * p *
            (G.matchingNumber : ℝ) -
          (15 / (d : ℝ)) * Real.sqrt ((d : ℝ) * (G.matchingNumber : ℝ) *
            Real.log (G.matchingNumber : ℝ)) ≤
        (mainAlgoMaxDisjointCount SL SR M' : ℝ)}
    have hgood_compl : goodᶜ ⊆ badL ∪ (badR ∪ badM) := by
      intro mask hnot
      by_contra hnotBad
      simp only [Set.mem_union, not_or] at hnotBad
      obtain ⟨hL, hR, hM'b⟩ := hnotBad
      simp only [badL, badR, badM, Set.mem_ofPred_eq, not_lt, not_le] at hL hR hM'b
      apply hnot
      simp only [good, Set.mem_ofPred_eq]
      let M' := subsampleEdges M mask
      let SL := mainAlgoSL π M' M d
      let SR := mainAlgoSR π M' M d
      have hM'sub : M' ⊆ M := subsampleEdges_subset M mask
      have hM'm : G.IsMatching M' := hMm.subset hM'sub
      have hSL_semi := BipartiteGraph.isSemiMatching_iff.mp
        (isSemiMatching_greedySemiMatching (G := mainAlgoGL G M' M) d
          (π := substream π (BipartiteGraph.leftVerts M')
            (Finset.univ \ BipartiteGraph.rightVerts M))
          (fun e he => by
            have h := mem_substream_iff.mp he
            exact BipartiteGraph.mem_induce_edges.mpr
              ⟨(isEdgeStream_iff.mp hπ).2 e |>.mp h.1, h.2.1, h.2.2⟩))
      have hSR_raw := BipartiteGraph.isSemiMatching_iff.mp
        (isSemiMatching_greedySemiMatching (G := (mainAlgoGR G M' M).swap) d
          (π := (substream π (Finset.univ \ BipartiteGraph.leftVerts M)
            (BipartiteGraph.rightVerts M')).map Prod.swap)
          (fun e he => by
            rcases List.mem_map.mp he with ⟨e', he', rfl⟩
            have h := mem_substream_iff.mp he'
            exact BipartiteGraph.mem_swap_edges.mpr (BipartiteGraph.mem_induce_edges.mpr
              ⟨(isEdgeStream_iff.mp hπ).2 e' |>.mp h.1, h.2.1, h.2.2⟩)))
      have hSR_sub : SR ⊆ (mainAlgoGR G M' M).edges := fun e he => by
        rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
        exact BipartiteGraph.mem_swap_edges.mp (hSR_raw.1 he')
      have hSR_degB : ∀ b, BipartiteGraph.degB SR b ≤ 1 := fun b => by
        dsimp only [SR]
        rw [mainAlgoSR_eq, BipartiteGraph.degB_map_swap]
        exact hSR_raw.2.1 b
      have hSR_degA : ∀ a, BipartiteGraph.degA SR a ≤ d := fun a => by
        dsimp only [SR]
        rw [mainAlgoSR_eq, BipartiteGraph.degA_map_swap]
        exact hSR_raw.2.2 a
      have hp_ineq := card_candidatePaths_ge hM'm hSL_semi.1 hSL_semi.2.1 hSR_sub hSR_degB
      have hq_ineq := card_maxDisjointAugPaths_ge hMm hM'sub hSL_semi.1 hSL_semi.2.1
        hSL_semi.2.2 hSR_sub hSR_degB hSR_degA
      have hGLR_nat := matchingNumber_GL_add_GR_ge G hM
      have hGLR : (1 - 2 * ε) * (G.matchingNumber : ℝ) ≤
          (G_L.matchingNumber : ℝ) + (G_R.matchingNumber : ℝ) := by
        have hnatR : 2 * (G.matchingNumber : ℝ) ≤
            2 * (M.card : ℝ) + (G_L.matchingNumber : ℝ) + (G_R.matchingNumber : ℝ) := by
          exact_mod_cast hGLR_nat
        linarith
      have hdQ_ge : (SL.card : ℝ) + (SR.card : ℝ) - (M'.card : ℝ) ≤
          (d : ℝ) * (mainAlgoMaxDisjointCount SL SR M' : ℝ) := by
        have h1 : (SL.card : ℝ) + (SR.card : ℝ) ≤
            ((mainAlgoCandidatePaths SL SR M').card : ℝ) + (M'.card : ℝ) := by
          exact_mod_cast hp_ineq
        have h2 : ((mainAlgoCandidatePaths SL SR M').card : ℝ) ≤
            (d : ℝ) * (mainAlgoMaxDisjointCount SL SR M' : ℝ) := by
          exact_mod_cast hq_ineq
        linarith
      have herrM_le : errM ≤ 3 * Real.sqrt ((d : ℝ) * (G.matchingNumber : ℝ) *
          Real.log (G.matchingNumber : ℝ)) := by
        dsimp only [errM]
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        nlinarith [mul_nonneg hmu_pos.le hlog_pos.le]
      have hsum_comb : ((d : ℝ) / ((d : ℝ) + p)) * p * ((1 - 2 * ε) * (G.matchingNumber : ℝ)) -
            p * ((1 / 2 + ε) * (G.matchingNumber : ℝ)) -
            15 * Real.sqrt ((d : ℝ) * (G.matchingNumber : ℝ) *
              Real.log (G.matchingNumber : ℝ)) ≤
          (d : ℝ) * (mainAlgoMaxDisjointCount SL SR M' : ℝ) := by
        have hcoef_nn : (0 : ℝ) ≤ ((d : ℝ) / ((d : ℝ) + p)) * p := by positivity
        have h1 : ((d : ℝ) / ((d : ℝ) + p)) * p * ((1 - 2 * ε) * (G.matchingNumber : ℝ)) ≤
            ((d : ℝ) / ((d : ℝ) + p)) * p * (G_L.matchingNumber : ℝ) +
            ((d : ℝ) / ((d : ℝ) + p)) * p * (G_R.matchingNumber : ℝ) := by
          have := mul_le_mul_of_nonneg_left hGLR hcoef_nn
          linarith
        dsimp only [errS] at hL hR
        change ((d : ℝ) / ((d : ℝ) + p)) * p * (G_L.matchingNumber : ℝ) -
            6 * Real.sqrt ((d : ℝ) * (G.matchingNumber : ℝ) *
              Real.log (G.matchingNumber : ℝ)) ≤ (SL.card : ℝ) at hL
        change ((d : ℝ) / ((d : ℝ) + p)) * p * (G_R.matchingNumber : ℝ) -
            6 * Real.sqrt ((d : ℝ) * (G.matchingNumber : ℝ) *
              Real.log (G.matchingNumber : ℝ)) ≤ (SR.card : ℝ) at hR
        change (M'.card : ℝ) < p * (M.card : ℝ) + errM at hM'b
        rw [hMcard] at hM'b
        linarith
      have hdiv : (((d : ℝ) / ((d : ℝ) + p)) * p * ((1 - 2 * ε) * (G.matchingNumber : ℝ)) -
            p * ((1 / 2 + ε) * (G.matchingNumber : ℝ)) -
            15 * Real.sqrt ((d : ℝ) * (G.matchingNumber : ℝ) *
              Real.log (G.matchingNumber : ℝ))) / (d : ℝ) ≤
          (mainAlgoMaxDisjointCount SL SR M' : ℝ) :=
        (div_le_iff₀ hd_pos).mpr
          (by rw [mul_comm (mainAlgoMaxDisjointCount SL SR M' : ℝ) (d : ℝ)]; exact hsum_comb)
      refine le_trans ?_ hdiv
      have hEq : (((d : ℝ) / ((d : ℝ) + p)) * p * ((1 - 2 * ε) * (G.matchingNumber : ℝ)) -
            p * ((1 / 2 + ε) * (G.matchingNumber : ℝ)) -
            15 * Real.sqrt ((d : ℝ) * (G.matchingNumber : ℝ) *
              Real.log (G.matchingNumber : ℝ))) / (d : ℝ) =
          ((1 - 2 * ε) / ((d : ℝ) + p) - (1 + 2 * ε) / (2 * (d : ℝ))) * p *
              (G.matchingNumber : ℝ) -
            (15 / (d : ℝ)) * Real.sqrt ((d : ℝ) * (G.matchingNumber : ℝ) *
              Real.log (G.matchingNumber : ℝ)) := by
        have hdp : (d : ℝ) + p ≠ 0 := by linarith
        field_simp [hd_pos.ne', hdp]
      linarith
    have hfail_le : (P.toOuterMeasure goodᶜ).toReal ≤
        ((G.matchingNumber : ℝ) ^ (16 : ℕ))⁻¹ := by
      have hunion1 : P.toOuterMeasure goodᶜ ≤
          P.toOuterMeasure badL + (P.toOuterMeasure badR + P.toOuterMeasure badM) := by
        refine (PMF.toOuterMeasure_mono P fun _ hx => hgood_compl hx.1).trans ?_
        exact (MeasureTheory.measure_union_le _ _).trans
          (add_le_add le_rfl (MeasureTheory.measure_union_le _ _))
      have hunionR : (P.toOuterMeasure goodᶜ).toReal ≤
          (P.toOuterMeasure badL).toReal +
            ((P.toOuterMeasure badR).toReal + (P.toOuterMeasure badM).toReal) := by
        have h1 := ENNReal.toReal_le_add hunion1 (Cslib.Probability.PMF.toOuterMeasure_ne_top P _)
          (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top P _,
            Cslib.Probability.PMF.toOuterMeasure_ne_top P _⟩)
        rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top P _)
          (Cslib.Probability.PMF.toOuterMeasure_ne_top P _)] at h1
        exact h1
      have h3le : 3 * ((G.matchingNumber : ℝ) ^ (18 : ℕ))⁻¹ ≤
          ((G.matchingNumber : ℝ) ^ (16 : ℕ))⁻¹ := by
        have h2sq : (4 : ℝ) ≤ (G.matchingNumber : ℝ) ^ (2 : ℕ) := by
          have : (2 : ℝ) ≤ (G.matchingNumber : ℝ) := by exact_mod_cast hmu2
          nlinarith
        have hpow : (G.matchingNumber : ℝ) ^ (18 : ℕ) =
            (G.matchingNumber : ℝ) ^ (16 : ℕ) * (G.matchingNumber : ℝ) ^ (2 : ℕ) := by ring
        rw [hpow, mul_inv]
        have hinv16 : (0 : ℝ) ≤ ((G.matchingNumber : ℝ) ^ (16 : ℕ))⁻¹ := by positivity
        have hinv2 : 3 * ((G.matchingNumber : ℝ) ^ (2 : ℕ))⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (by positivity)]
          linarith
        calc 3 * (((G.matchingNumber : ℝ) ^ (16 : ℕ))⁻¹ * ((G.matchingNumber : ℝ) ^ (2 : ℕ))⁻¹)
            = ((G.matchingNumber : ℝ) ^ (16 : ℕ))⁻¹ * (3 * ((G.matchingNumber : ℝ) ^ (2 : ℕ))⁻¹) :=
              by ring
          _ ≤ ((G.matchingNumber : ℝ) ^ (16 : ℕ))⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hinv2 hinv16
          _ = ((G.matchingNumber : ℝ) ^ (16 : ℕ))⁻¹ := mul_one _
      linarith
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl P good
    linarith
  · have hmu1 : G.matchingNumber = 1 := by omega
    rw [hmu1]
    norm_num

end MainAlgoGuarantee

/-! ### 3. Theorem 2 (`thm:ub`): Approximation Ratio and Optimal Parameters -/

section Theorem2

/-- Closed-form asymptotic approximation ratio of the `(d, p)` two-pass streaming meta-algorithm
from Theorem 2 (`thm:ub`, main.tex:529–533). -/
@[expose]
noncomputable def twoPassApproxRatio (d : ℕ) (p : ℝ) : ℝ :=
  if p ≤ (d : ℝ) * (Real.sqrt 2 - 1) then
    1 / 2 + (1 / ((d : ℝ) + p) - 1 / (2 * (d : ℝ))) * p
  else
    1 / 2 + ((d : ℝ) - p) / (6 * (d : ℝ) + 2 * p)

/-- Closed form of `twoPassApproxRatio d p` in the regime `p ≤ d (√2 - 1)`. -/
theorem twoPassApproxRatio_of_le {d : ℕ} {p : ℝ} (h : p ≤ (d : ℝ) * (Real.sqrt 2 - 1)) :
    twoPassApproxRatio d p = 1 / 2 + (1 / ((d : ℝ) + p) - 1 / (2 * (d : ℝ))) * p := by
  simp [twoPassApproxRatio, h]

/-- **Theorem 2 (`thm:ub`, main.tex:526–549) — Algorithm Guarantee**: For every bipartite graph
`G = (A, B, E)` with `μ(G) ≥ 1`, edge stream `π` of `G`, `p ∈ (0, 1]`, and `d ≥ 1`, let
`M = Greedy(π)` be the first-pass matching and let `M_out(mask)` be the matching obtained by
augmenting `M` with a maximum vertex-disjoint subset `𝒬 ⊆ 𝒫` returned by Algorithm 3 under
independent Bernoulli(`p`) edge subsampling `M' ⊆ M`. Then:
1. `M_out(mask)` is always a valid matching in `G`;
2. with probability at least `1 - μ(G) ^ (-16)`,
   `|M_out| ≥ twoPassApproxRatio d p * μ(G) - (15 / d) * √(d * μ(G) * ln μ(G))`. -/
theorem two_pass_meta_algorithm_guarantee {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (G : BipartiteGraph A B) (π : List (A × B)) (hπ : IsEdgeStream G π)
    (hmu : 1 ≤ G.matchingNumber) {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    let M := greedyMatching π
    let augMatching : ({e : A × B // e ∈ M} → Bool) → Finset (A × B) := fun mask =>
      let M' := subsampleEdges M mask
      let SL := mainAlgoSL π M' M d
      let SR := mainAlgoSR π M' M d
      mainAlgoAugment M (exists_mainAlgoMaxDisjointPaths SL SR M').choose
    (∀ mask, G.IsMatching (augMatching mask)) ∧
    1 - ((G.matchingNumber : ℝ) ^ (16 : ℕ))⁻¹ ≤
      ((subsamplePMF {e : A × B // e ∈ M} p hp0.le hp1).toOuterMeasure
        {mask | twoPassApproxRatio d p * (G.matchingNumber : ℝ) -
            (15 / (d : ℝ)) * Real.sqrt ((d : ℝ) * (G.matchingNumber : ℝ) *
              Real.log (G.matchingNumber : ℝ)) ≤
          ((augMatching mask).card : ℝ)}).toReal := by
  classical
  intro M augMatching
  have hMmax : G.IsMaximalMatching M := isMaximalMatching_greedyMatching hπ
  have hMm : G.IsMatching M := (BipartiteGraph.isMaximalMatching_iff.mp hMmax).1
  have haug_spec : ∀ mask, G.IsMatching (augMatching mask) ∧
      (augMatching mask).card = M.card +
        mainAlgoMaxDisjointCount (mainAlgoSL π (subsampleEdges M mask) M d)
          (mainAlgoSR π (subsampleEdges M mask) M d) (subsampleEdges M mask) := by
    intro mask
    let M' := subsampleEdges M mask
    let SL := mainAlgoSL π M' M d
    let SR := mainAlgoSR π M' M d
    have hQ := (exists_mainAlgoMaxDisjointPaths SL SR M').choose_spec
    have hSL_sub : SL ⊆ (mainAlgoGL G M' M).edges :=
      (BipartiteGraph.isSemiMatching_iff.mp (isSemiMatching_greedySemiMatching
        (G := mainAlgoGL G M' M) d
        (π := substream π (BipartiteGraph.leftVerts M') (Finset.univ \ BipartiteGraph.rightVerts M))
        fun e he => by
          have h := mem_substream_iff.mp he
          exact BipartiteGraph.mem_induce_edges.mpr
            ⟨(isEdgeStream_iff.mp hπ).2 e |>.mp h.1, h.2.1, h.2.2⟩)).1
    have hSR_sub : SR ⊆ (mainAlgoGR G M' M).edges := fun e he => by
      rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
      have hsemi := BipartiteGraph.isSemiMatching_iff.mp (isSemiMatching_greedySemiMatching
        (G := (mainAlgoGR G M' M).swap) d
        (π := (substream π (Finset.univ \ BipartiteGraph.leftVerts M)
          (BipartiteGraph.rightVerts M')).map Prod.swap)
        fun x hx => by
          rcases List.mem_map.mp hx with ⟨x', hx', rfl⟩
          have h := mem_substream_iff.mp hx'
          exact BipartiteGraph.mem_swap_edges.mpr (BipartiteGraph.mem_induce_edges.mpr
            ⟨(isEdgeStream_iff.mp hπ).2 x' |>.mp h.1, h.2.1, h.2.2⟩))
      exact BipartiteGraph.mem_swap_edges.mp (hsemi.1 he')
    have hres := mainAlgoAugment_isMatching_and_card hMm (subsampleEdges_subset M mask)
      hSL_sub hSR_sub hQ.1 hQ.2.1
    exact ⟨hres.1, by rw [hres.2, hQ.2.2]⟩
  refine ⟨fun mask => (haug_spec mask).1, ?_⟩
  have hmu_pos : (0 : ℝ) < G.matchingNumber := by positivity
  let ε : ℝ := (M.card : ℝ) / (G.matchingNumber : ℝ) - 1 / 2
  have hMcard : (M.card : ℝ) = (1 / 2 + ε) * (G.matchingNumber : ℝ) := by
    dsimp only [ε]; field_simp [hmu_pos.ne']; ring
  have hε0 : 0 ≤ ε := by
    have hhalf := hMmax.matchingNumber_le_two_mul
    have hhalfR : (G.matchingNumber : ℝ) ≤ 2 * (M.card : ℝ) := by exact_mod_cast hhalf
    dsimp only [ε]
    rw [sub_nonneg, le_div_iff₀ hmu_pos]
    linarith
  have hguar := main_algo_aug_paths_guarantee G π hπ hMmax hmu hd hp0 hp1 hMcard
  refine hguar.trans ?_
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (PMF.toOuterMeasure_mono _ fun mask hmask => ?_)
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hmask ⊢
  have hmask1 := hmask.1
  rw [(haug_spec mask).2, Nat.cast_add, hMcard]
  have hd_pos : (0 : ℝ) < d := by positivity
  have hdp_pos : (0 : ℝ) < (d : ℝ) + p := by linarith
  have hQ_nn : (0 : ℝ) ≤ (mainAlgoMaxDisjointCount (mainAlgoSL π (subsampleEdges M mask) M d)
      (mainAlgoSR π (subsampleEdges M mask) M d) (subsampleEdges M mask) : ℝ) := Nat.cast_nonneg _
  have herr_nn : 0 ≤ (15 / (d : ℝ)) * Real.sqrt ((d : ℝ) * (G.matchingNumber : ℝ) *
      Real.log (G.matchingNumber : ℝ)) := by positivity
  -- Algebraic minimization over ε ≥ 0 of max(1/2 + ε, 1/2 + ε + ((1-2ε)/(d+p) - (1+2ε)/(2d))*p)
  have hslope_id : (1 / 2 + ε) + ((1 - 2 * ε) / ((d : ℝ) + p) - (1 + 2 * ε) / (2 * (d : ℝ))) * p =
      (1 / 2 + (1 / ((d : ℝ) + p) - 1 / (2 * (d : ℝ))) * p) +
        ε * (((d : ℝ) ^ 2 - 2 * (d : ℝ) * p - p ^ 2) / ((d : ℝ) * ((d : ℝ) + p))) := by
    field_simp [hd_pos.ne', hdp_pos.ne']
    ring
  unfold twoPassApproxRatio
  split_ifs with hcase
  · -- Case 1: p ≤ d (√2 - 1), slope ≥ 0 so minimized at ε = 0
    have hnum_nn : 0 ≤ (d : ℝ) ^ 2 - 2 * (d : ℝ) * p - p ^ 2 := by
      have h1 : (d : ℝ) + p ≤ (d : ℝ) * Real.sqrt 2 := by linarith
      have hsq : ((d : ℝ) + p) ^ 2 ≤ ((d : ℝ) * Real.sqrt 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h2 : ((d : ℝ) * Real.sqrt 2) ^ 2 = 2 * (d : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      linarith
    have hratio_ge : 1 / 2 + (1 / ((d : ℝ) + p) - 1 / (2 * (d : ℝ))) * p ≤
        (1 / 2 + ε) + ((1 - 2 * ε) / ((d : ℝ) + p) - (1 + 2 * ε) / (2 * (d : ℝ))) * p := by
      rw [hslope_id]
      have hterm : 0 ≤ ε * (((d : ℝ) ^ 2 - 2 * (d : ℝ) * p - p ^ 2) /
          ((d : ℝ) * ((d : ℝ) + p))) := mul_nonneg hε0 (div_nonneg hnum_nn (by positivity))
      linarith
    nlinarith
  · -- Case 2: p > d (√2 - 1), slope < 0 so max(1/2 + ε, f(ε)) ≥ 1/2 + (d - p) / (6d + 2p)
    push Not at hcase
    let εstar : ℝ := ((d : ℝ) - p) / (6 * (d : ℝ) + 2 * p)
    by_cases hε_ge : εstar ≤ ε
    · have : (1 / 2 + εstar) * (G.matchingNumber : ℝ) ≤ (1 / 2 + ε) * (G.matchingNumber : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hmu_pos.le
      linarith
    · push Not at hε_ge
      have hnum_neg : (d : ℝ) ^ 2 - 2 * (d : ℝ) * p - p ^ 2 ≤ 0 := by
        have h1 : (d : ℝ) * Real.sqrt 2 < (d : ℝ) + p := by linarith
        have hsq : ((d : ℝ) * Real.sqrt 2) ^ 2 ≤ ((d : ℝ) + p) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1.le 2
        have h2 : ((d : ℝ) * Real.sqrt 2) ^ 2 = 2 * (d : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
        linarith
      have h62_pos : 0 < 6 * (d : ℝ) + 2 * p := by positivity
      have hat_star : (1 / 2 + εstar) +
            ((1 - 2 * εstar) / ((d : ℝ) + p) - (1 + 2 * εstar) / (2 * (d : ℝ))) * p =
          1 / 2 + εstar := by
        dsimp only [εstar]
        field_simp [hd_pos.ne', hdp_pos.ne', h62_pos.ne']
        ring
      have hdiff : ((1 / 2 + ε) +
            ((1 - 2 * ε) / ((d : ℝ) + p) - (1 + 2 * ε) / (2 * (d : ℝ))) * p) -
            ((1 / 2 + εstar) +
              ((1 - 2 * εstar) / ((d : ℝ) + p) - (1 + 2 * εstar) / (2 * (d : ℝ))) * p) =
          (ε - εstar) * (((d : ℝ) ^ 2 - 2 * (d : ℝ) * p - p ^ 2) /
            ((d : ℝ) * ((d : ℝ) + p))) := by
        field_simp [hd_pos.ne', hdp_pos.ne']
        ring
      have hprod_nn : 0 ≤ (ε - εstar) * (((d : ℝ) ^ 2 - 2 * (d : ℝ) * p - p ^ 2) /
          ((d : ℝ) * ((d : ℝ) + p))) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (div_nonpos_of_nonpos_of_nonneg hnum_neg
          (by positivity))
      have hratio_ge : 1 / 2 + εstar ≤
          (1 / 2 + ε) + ((1 - 2 * ε) / ((d : ℝ) + p) - (1 + 2 * ε) / (2 * (d : ℝ))) * p := by
        linarith
      nlinarith

/-- **Theorem 2 (`thm:ub`, main.tex:534) — Upper Bound on Approximation Ratio**: For every
integer `d ≥ 1` and `p > 0`, `twoPassApproxRatio d p ≤ 2 - √2`. -/
theorem twoPassApproxRatio_le_two_sub_sqrt_two {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 < p) :
    twoPassApproxRatio d p ≤ 2 - Real.sqrt 2 := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hdp_pos : (0 : ℝ) < (d : ℝ) + p := by linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  unfold twoPassApproxRatio
  split_ifs with hcase
  · have hdiff : (2 - Real.sqrt 2) - (1 / 2 + (1 / ((d : ℝ) + p) - 1 / (2 * (d : ℝ))) * p) =
        (p - (d : ℝ) * (Real.sqrt 2 - 1)) ^ 2 / (2 * (d : ℝ) * ((d : ℝ) + p)) := by
      field_simp [hd_pos.ne', hdp_pos.ne']
      ring_nf
      rw [hsq2]
      ring
    have hnn : 0 ≤ (p - (d : ℝ) * (Real.sqrt 2 - 1)) ^ 2 / (2 * (d : ℝ) * ((d : ℝ) + p)) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith
  · push Not at hcase
    have h62_pos : (0 : ℝ) < 6 * (d : ℝ) + 2 * p := by positivity
    have h4m : 0 < 4 - 2 * Real.sqrt 2 := by
      have : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      linarith
    have hdiff : (2 - Real.sqrt 2) - (1 / 2 + ((d : ℝ) - p) / (6 * (d : ℝ) + 2 * p)) =
        (4 - 2 * Real.sqrt 2) * (p - (d : ℝ) * (Real.sqrt 2 - 1)) / (6 * (d : ℝ) + 2 * p) := by
      field_simp [h62_pos.ne']
      nlinarith [hsq2]
    have hpos : 0 < (4 - 2 * Real.sqrt 2) * (p - (d : ℝ) * (Real.sqrt 2 - 1)) /
        (6 * (d : ℝ) + 2 * p) :=
      div_pos (mul_pos h4m (sub_pos.mpr hcase)) h62_pos
    linarith

/-- **Theorem 2 (`thm:ub`, main.tex:534) — Exact Maximizers**: Among all integers `d ≥ 1` and
`p ∈ (0, 1]`, the approximation ratio `twoPassApproxRatio d p` attains its maximum `2 - √2`
if and only if `(d = 1 ∧ p = √2 - 1)` or `(d = 2 ∧ p = 2 (√2 - 1))`. -/
theorem twoPassApproxRatio_eq_max_iff {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    twoPassApproxRatio d p = 2 - Real.sqrt 2 ↔
      (d = 1 ∧ p = Real.sqrt 2 - 1) ∨ (d = 2 ∧ p = 2 * (Real.sqrt 2 - 1)) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hdp_pos : (0 : ℝ) < (d : ℝ) + p := by linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqrt2_gt : (1.41 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt2_lt : Real.sqrt 2 < 1.42 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · intro hEq
    unfold twoPassApproxRatio at hEq
    split_ifs at hEq with hcase
    · have hdiff : (2 - Real.sqrt 2) - (1 / 2 + (1 / ((d : ℝ) + p) - 1 / (2 * (d : ℝ))) * p) =
          (p - (d : ℝ) * (Real.sqrt 2 - 1)) ^ 2 / (2 * (d : ℝ) * ((d : ℝ) + p)) := by
        field_simp [hd_pos.ne', hdp_pos.ne']
        ring_nf
        rw [hsq2]
        ring
      have hzero : (p - (d : ℝ) * (Real.sqrt 2 - 1)) ^ 2 = 0 := by
        have h1 : (p - (d : ℝ) * (Real.sqrt 2 - 1)) ^ 2 / (2 * (d : ℝ) * ((d : ℝ) + p)) = 0 := by
          linarith
        exact (div_eq_zero_iff.mp h1).resolve_right (by positivity)
      have hp_eq : p = (d : ℝ) * (Real.sqrt 2 - 1) := sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
      have hd_le2 : d ≤ 2 := by
        by_contra hgt
        have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast (by omega : 3 ≤ d)
        nlinarith
      have hcases : d = 1 ∨ d = 2 := by omega
      rcases hcases with rfl | rfl
      · left; exact ⟨rfl, by simpa using hp_eq⟩
      · right; exact ⟨rfl, by simpa using hp_eq⟩
    · push Not at hcase
      have h62_pos : (0 : ℝ) < 6 * (d : ℝ) + 2 * p := by positivity
      have h4m : 0 < 4 - 2 * Real.sqrt 2 := by linarith
      have hdiff : (2 - Real.sqrt 2) - (1 / 2 + ((d : ℝ) - p) / (6 * (d : ℝ) + 2 * p)) =
          (4 - 2 * Real.sqrt 2) * (p - (d : ℝ) * (Real.sqrt 2 - 1)) / (6 * (d : ℝ) + 2 * p) := by
        field_simp [h62_pos.ne']
        nlinarith [hsq2]
      have hpos : 0 < (4 - 2 * Real.sqrt 2) * (p - (d : ℝ) * (Real.sqrt 2 - 1)) /
          (6 * (d : ℝ) + 2 * p) :=
        div_pos (mul_pos h4m (sub_pos.mpr hcase)) h62_pos
      linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · unfold twoPassApproxRatio
      simp only [show Real.sqrt 2 - 1 ≤ (1 : ℕ) * (Real.sqrt 2 - 1) by simp, ↓reduceIte]
      push_cast
      have hden : (1 : ℝ) + (Real.sqrt 2 - 1) ≠ 0 := by linarith
      field_simp [hden]
      ring_nf
      rw [hsq2]
      ring
    · unfold twoPassApproxRatio
      simp only [show 2 * (Real.sqrt 2 - 1) ≤ (2 : ℕ) * (Real.sqrt 2 - 1) by simp, ↓reduceIte]
      push_cast
      have hden : (2 : ℝ) + 2 * (Real.sqrt 2 - 1) ≠ 0 := by linarith
      field_simp [hden]
      ring_nf
      rw [hsq2]
      ring

/-- Specialization to Esfandiari et al.'s deterministic `(d = 3, p = 1)` algorithm
(Section 1, main.tex:189–190): `twoPassApproxRatio 3 1 = 1 / 2 + 1 / 12`. -/
theorem twoPassApproxRatio_esfandiari : twoPassApproxRatio 3 1 = 1 / 2 + 1 / 12 := by
  unfold twoPassApproxRatio
  have hsqrt2_gt : (1.41 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  simp only [show (1 : ℝ) ≤ (3 : ℕ) * (Real.sqrt 2 - 1) by push_cast; linarith, ↓reduceIte]
  norm_num

end Theorem2

end Papers.arxiv_2107_07841
