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

public import Papers.arxiv_2106_14314.TildeStarDist
public import Papers.arxiv_2106_14314.ExtremeGraphsTop

/-!
# Extreme Tree Constructions ($S_n$ and $\widetilde{S}_{\beta, k}$)

This module formalizes Section 5.3 of Richard C. Tillquist, Rafael M. Frongillo, and Manuel E.
Lladser, *Truncated Metric Dimension for Finite Graphs* (`arXiv:2106.14314v1`), building on
`Papers.arxiv_2106_14314.TildeStarDefs`, `Papers.arxiv_2106_14314.TildeStarDist`, and
`Papers.arxiv_2106_14314.ExtremeGraphsTop` (whose $\widetilde{S}_{\beta, k}$ definitions and
distance results are re-exported):

1. **Star graphs maximize $\beta_k$ among trees (``)**:
   - `Papers.arxiv_2106_14314.truncatedMetricDim_starGraph`: for $n = |V| > 2$ and $k \ge 1$,
     $\beta_k(S_n) = n - 2$.
   - `Papers.arxiv_2106_14314.truncatedMetricDim_tree_le_starGraph_of_card_eq` and
     `Papers.arxiv_2106_14314.truncatedMetricDim_tree_le_starGraph`: for any finite tree $T$ on
     $n > 2$ vertices and $k \ge 1$, $\beta_k(T) \le \beta_k(S_n)$.
2. **Exact truncated metric dimension of $\widetilde{S}_{\beta, k}$**:
   - `Papers.arxiv_2106_14314.truncatedMetricDim_tildeStarTree`: exact truncated metric
     dimension $\beta_k(\widetilde{S}_{\beta, k}) = \beta$ for all $\beta \ge 1$ and $k \ge 1$,
     combining the hub resolving set from `Papers.arxiv_2106_14314.TildeStarDist` with the
     pair-separation lower bound on pendant leaves.

## Main declarations

* `Papers.arxiv_2106_14314.truncatedMetricDim_starGraph`,
  `Papers.arxiv_2106_14314.truncatedMetricDim_tree_le_starGraph_of_card_eq`,
  `Papers.arxiv_2106_14314.truncatedMetricDim_tree_le_starGraph`.
* `Papers.arxiv_2106_14314.truncatedMetricDim_tildeStarTree`.
* Re-exported from `Papers.arxiv_2106_14314.TildeStarDefs`:
  `Papers.arxiv_2106_14314.TildeStarVert`, `Papers.arxiv_2106_14314.tildeStarTree`,
  `Papers.arxiv_2106_14314.isTree_tildeStarTree`,
  `Papers.arxiv_2106_14314.sum_tildeStarSubBranchLen`,
  `Papers.arxiv_2106_14314.card_tildeStarVert`,
  `Papers.arxiv_2106_14314.card_tildeStarVert_one_counterexample`.

## Source correspondence

* `arxiv.tex` (`arXiv:2106.14314v1`):
  * Lemma 5.2 (``):
    `Papers.arxiv_2106_14314.truncatedMetricDim_starGraph`,
    `Papers.arxiv_2106_14314.truncatedMetricDim_tree_le_starGraph_of_card_eq`,
    `Papers.arxiv_2106_14314.truncatedMetricDim_tree_le_starGraph`.
  * Section 5.3 (``) $\beta_k(\widetilde{S}_{\beta, k}) = \beta$:
    `Papers.arxiv_2106_14314.truncatedMetricDim_tildeStarTree` (together with
    `Papers.arxiv_2106_14314.TildeStarDefs` and `Papers.arxiv_2106_14314.TildeStarDist`).

## Formalization Notes

* Section 5.3 vertex-count display for $\widetilde{S}_{\beta, k}$: see
  `Papers.arxiv_2106_14314.card_tildeStarVert` and
  `Papers.arxiv_2106_14314.card_tildeStarVert_one_counterexample` in
  `Papers.arxiv_2106_14314.TildeStarDefs`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2106_14314

open SimpleGraph

/-! ### Star Graphs Maximize $\beta_k$ Among Trees -/

section StarTreeMax

/-- For any finite type `V` with `2 < Fintype.card V`, any center `r : V`, and `1 ≤ k`,
the star graph $S_n = \mathrm{starGraph}\, r$ satisfies $\beta_k(S_n) = n - 2$. -/
theorem truncatedMetricDim_starGraph {V : Type*} [Fintype V] (r : V) (hn : 2 < Fintype.card V)
    {k : ℕ} (hk : 1 ≤ k) : truncatedMetricDim (starGraph r) k = Fintype.card V - 2 := by
  classical
  have : Nonempty V := ⟨r⟩
  have hconn : (starGraph r).Connected := connected_starGraph r
  have hne_top : starGraph r ≠ ⊤ := by
    intro htop
    have hcard_c : (Finset.univ.erase r).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase r).card)
    have hadj : (starGraph r).Adj u v := by rw [htop]; exact huv
    rw [starGraph_adj] at hadj
    rcases hadj.2 with rfl | rfl
    · exact (Finset.mem_erase.mp hu).1 rfl
    · exact (Finset.mem_erase.mp hv).1 rfl
  have hlt1 : truncatedMetricDim (starGraph r) 1 < Fintype.card V - 1 :=
    truncatedMetricDim_one_lt_card_sub_one hconn hne_top hn
  have hle : truncatedMetricDim (starGraph r) k ≤ Fintype.card V - 2 := by
    have := truncatedMetricDim_antitone (starGraph r) hk; omega
  have hge : Fintype.card V - 2 ≤ truncatedMetricDim (starGraph r) k := by
    refine le_truncatedMetricDim_of_forall fun R hR ↦ ?_
    let Lmiss : Finset V := (Finset.univ.erase r).filter fun v ↦ v ∉ R
    have hLle : Lmiss.card ≤ 1 := by
      by_contra hgt
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < Lmiss.card)
      have hur : u ≠ r := (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).1
      have hvr : v ≠ r := (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1
      have huR : u ∉ R := (Finset.mem_filter.mp hu).2
      have hvR : v ∉ R := (Finset.mem_filter.mp hv).2
      rw [isTruncatedResolving_iff_dist hconn] at hR
      have heq : u = v := hR.2 fun w hw ↦ by
        have hwR : w ∈ R := Finset.mem_coe.mp hw
        have huw : u ≠ w := fun h ↦ huR (h ▸ hwR)
        have hvw : v ≠ w := fun h ↦ hvR (h ▸ hwR)
        by_cases hwr : w = r
        · subst hwr
          have h1 : (starGraph w).dist u w = 1 :=
            dist_eq_one_iff_adj.mpr (starGraph_center_adj' hur.symm)
          have h2 : (starGraph w).dist v w = 1 :=
            dist_eq_one_iff_adj.mpr (starGraph_center_adj' hvr.symm)
          simp [truncatedDist_def, h1, h2]
        · have hdu : (starGraph r).dist u w = 2 := by
            have hle2 : (starGraph r).dist u w ≤ 2 :=
              dist_le (Walk.cons (starGraph_center_adj' hur.symm)
                (Walk.cons (starGraph_center_adj (Ne.symm hwr)) .nil))
            have hgt1 : 1 < (starGraph r).dist u w :=
              hconn.one_lt_dist_of_ne_of_not_adj huw (by simp [starGraph_adj, hur, hwr])
            omega
          have hdv : (starGraph r).dist v w = 2 := by
            have hle2 : (starGraph r).dist v w ≤ 2 :=
              dist_le (Walk.cons (starGraph_center_adj' hvr.symm)
                (Walk.cons (starGraph_center_adj (Ne.symm hwr)) .nil))
            have hgt1 : 1 < (starGraph r).dist v w :=
              hconn.one_lt_dist_of_ne_of_not_adj hvw (by simp [starGraph_adj, hvr, hwr])
            omega
          simp [truncatedDist_def, hdu, hdv]
      exact huv heq
    have hsub : Finset.univ \ R ⊆ insert r Lmiss := by
      intro x hx
      have hxR : x ∉ R := (Finset.mem_sdiff.mp hx).2
      by_cases hxr : x = r
      · subst hxr; simp
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hxr, Finset.mem_univ _⟩, hxR⟩)
    have hle_diff : (Finset.univ \ R).card ≤ 2 :=
      (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
    have hcompl : (Finset.univ \ R).card = Fintype.card V - R.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  exact le_antisymm hle hge

/-- For any finite tree `T` on `V` and star graph `starGraph r` on `W` of equal vertex cardinality
`n = Fintype.card V > 2`, and any `k ≥ 1`, $\beta_k(T) \le \beta_k(S_n)$. -/
theorem truncatedMetricDim_tree_le_starGraph_of_card_eq {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} (hT : T.IsTree) (r : W) (hcard : Fintype.card V = Fintype.card W)
    (hn : 2 < Fintype.card V) {k : ℕ} (hk : 1 ≤ k) :
    truncatedMetricDim T k ≤ truncatedMetricDim (starGraph r) k := by
  classical
  have : Nonempty V := hT.connected.nonempty
  rw [truncatedMetricDim_starGraph r (hcard ▸ hn) hk, ← hcard]
  have hne_top : T ≠ ⊤ := by
    intro htop
    have h3 : 2 < (Finset.univ : Finset V).card := by simpa using hn
    obtain ⟨a, _, b, _, c, _, hab, hac, hbc⟩ := Finset.two_lt_card.mp h3
    have hadj_ab : T.Adj a b := by rw [htop]; exact hab
    have hadj_bc : T.Adj b c := by rw [htop]; exact hbc
    have hadj_ca : T.Adj c a := by rw [htop]; exact hac.symm
    let p : T.Walk a a := Walk.cons hadj_ab (Walk.cons hadj_bc (Walk.cons hadj_ca .nil))
    have hcyc : p.IsCycle := by
      refine Walk.IsCycle.mk (Walk.IsCircuit.mk (Walk.IsTrail.mk ?_) (by simp [p])) ?_
      · simp [p, hab, hac, hbc, hab.symm, hac.symm]
      · simp [p, hbc, hab.symm, hac.symm]
    exact hT.isAcyclic p hcyc
  have hlt1 : truncatedMetricDim T 1 < Fintype.card V - 1 :=
    truncatedMetricDim_one_lt_card_sub_one hT.connected hne_top hn
  have hle : truncatedMetricDim T k ≤ truncatedMetricDim T 1 := truncatedMetricDim_antitone T hk
  omega

/-- For any finite tree `T` on `n > 2` vertices, any center `r : V`, and any `k ≥ 1`,
$\beta_k(T) \le \beta_k(S_n)$. -/
theorem truncatedMetricDim_tree_le_starGraph {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (hn : 2 < Fintype.card V) {k : ℕ} (hk : 1 ≤ k) :
    truncatedMetricDim T k ≤ truncatedMetricDim (starGraph r) k :=
  truncatedMetricDim_tree_le_starGraph_of_card_eq hT r rfl hn hk

end StarTreeMax

/-! ### Exact Truncated Metric Dimension of $\widetilde{S}_{\beta, k}$ -/

section TildeStarTree

private def tildeStarLeafA {β k : ℕ} (hk : 1 ≤ k) (p : Fin β) : TildeStarVert β k :=
  if hp : p.val = 0 then .pendant0 ⟨k, by omega⟩
  else .pendant ⟨p.val - 1, by omega⟩ ⟨k - 1, by omega⟩

private def tildeStarLeafB {β k : ℕ} (hk : 1 ≤ k) (p : Fin β) : TildeStarVert β k :=
  if hp : p.val = 0 then .pendant0 ⟨k - 1, by omega⟩
  else if k = 1 then .hub p
  else .pendant ⟨p.val - 1, by omega⟩ ⟨k - 2, by omega⟩

private lemma dist_tildeStarLeaf_ge {β k : ℕ} (hβ : 1 ≤ β) (hk : 1 ≤ k) {p q : Fin β}
    (hpq : p ≠ q) :
    2 * k + 1 ≤ (tildeStarTree hβ hk).dist (tildeStarLeafA hk p) (tildeStarLeafA hk q) ∧
      2 * k + 1 ≤ (tildeStarTree hβ hk).dist (tildeStarLeafA hk p) (tildeStarLeafB hk q) ∧
      2 * k + 1 ≤ (tildeStarTree hβ hk).dist (tildeStarLeafB hk p) (tildeStarLeafA hk q) ∧
      2 * k + 1 ≤ (tildeStarTree hβ hk).dist (tildeStarLeafB hk p) (tildeStarLeafB hk q) := by
  have hL2 : 2 ≤ tildeStarBridgeLen k := by
    simp only [tildeStarBridgeLen_def]; split_ifs <;> omega
  have hLk : k ≤ tildeStarBridgeLen k := by
    simp only [tildeStarBridgeLen_def]; split_ifs <;> omega
  by_cases hp0 : p.val = 0
  · have hq0 : q.val ≠ 0 := fun h ↦ hpq (Fin.ext (by omega))
    simp only [tildeStarLeafA, tildeStarLeafB, hp0, hq0, ↓reduceDIte]
    have hAp :
        ∃ d, TildeStarVert.pendant0 (β := β) (k := k) ⟨k, by omega⟩ = .pendant0 d := ⟨_, rfl⟩
    have hBp :
        ∃ d, TildeStarVert.pendant0 (β := β) (k := k) ⟨k - 1, by omega⟩ = .pendant0 d := ⟨_, rfl⟩
    have hAq_not : ¬ ∃ d,
        TildeStarVert.pendant (β := β) (k := k) ⟨q.val - 1, by omega⟩ ⟨k - 1, by omega⟩ =
          .pendant0 d := by rintro ⟨_, ⟨⟩⟩
    have h1 := dist_tildeStarTree_pendant0_add hβ hk hAp hAq_not
    have h3 := dist_tildeStarTree_pendant0_add hβ hk hBp hAq_not
    simp only [tildeStarDepth_pendant0, tildeStarDepth_pendant] at h1 h3
    split_ifs with hk1
    · have hBq_not : ¬ ∃ d, TildeStarVert.hub (β := β) (k := k) q = .pendant0 d := by
        rintro ⟨_, ⟨⟩⟩
      have h2 := dist_tildeStarTree_pendant0_add hβ hk hAp hBq_not
      have h4 := dist_tildeStarTree_pendant0_add hβ hk hBp hBq_not
      simp only [tildeStarDepth_pendant0, tildeStarDepth_hub, hq0, ↓reduceIte] at h2 h4
      omega
    · have hBq_not : ¬ ∃ d,
          TildeStarVert.pendant (β := β) (k := k) ⟨q.val - 1, by omega⟩ ⟨k - 2, by omega⟩ =
            .pendant0 d := by rintro ⟨_, ⟨⟩⟩
      have h2 := dist_tildeStarTree_pendant0_add hβ hk hAp hBq_not
      have h4 := dist_tildeStarTree_pendant0_add hβ hk hBp hBq_not
      simp only [tildeStarDepth_pendant0, tildeStarDepth_pendant] at h2 h4
      omega
  · by_cases hq0 : q.val = 0
    · simp only [tildeStarLeafA, tildeStarLeafB, hp0, hq0, ↓reduceDIte]
      have hAq :
          ∃ d, TildeStarVert.pendant0 (β := β) (k := k) ⟨k, by omega⟩ = .pendant0 d := ⟨_, rfl⟩
      have hBq :
          ∃ d, TildeStarVert.pendant0 (β := β) (k := k) ⟨k - 1, by omega⟩ = .pendant0 d := ⟨_, rfl⟩
      have hAp_not : ¬ ∃ d,
          TildeStarVert.pendant (β := β) (k := k) ⟨p.val - 1, by omega⟩ ⟨k - 1, by omega⟩ =
            .pendant0 d := by rintro ⟨_, ⟨⟩⟩
      have h1 := dist_tildeStarTree_pendant0_add hβ hk hAq hAp_not
      have h2 := dist_tildeStarTree_pendant0_add hβ hk hBq hAp_not
      rw [dist_comm] at h1 h2
      simp only [tildeStarDepth_pendant0, tildeStarDepth_pendant] at h1 h2
      split_ifs with hk1
      · have hBp_not : ¬ ∃ d, TildeStarVert.hub (β := β) (k := k) p = .pendant0 d := by
          rintro ⟨_, ⟨⟩⟩
        have h3 := dist_tildeStarTree_pendant0_add hβ hk hAq hBp_not
        have h4 := dist_tildeStarTree_pendant0_add hβ hk hBq hBp_not
        rw [dist_comm] at h3 h4
        simp only [tildeStarDepth_pendant0, tildeStarDepth_hub, hp0, ↓reduceIte] at h3 h4
        omega
      · have hBp_not : ¬ ∃ d,
            TildeStarVert.pendant (β := β) (k := k) ⟨p.val - 1, by omega⟩ ⟨k - 2, by omega⟩ =
              .pendant0 d := by rintro ⟨_, ⟨⟩⟩
        have h3 := dist_tildeStarTree_pendant0_add hβ hk hAq hBp_not
        have h4 := dist_tildeStarTree_pendant0_add hβ hk hBq hBp_not
        rw [dist_comm] at h3 h4
        simp only [tildeStarDepth_pendant0, tildeStarDepth_pendant] at h3 h4
        omega
    · simp only [tildeStarLeafA, tildeStarLeafB, hp0, hq0, ↓reduceDIte]
      set jp : Fin (β - 1) := ⟨p.val - 1, by omega⟩
      set jq : Fin (β - 1) := ⟨q.val - 1, by omega⟩
      have hjpq : jp ≠ jq := fun h ↦
        hpq (Fin.ext (by have := congrArg Fin.val h; simp only [jp, jq] at this; omega))
      have hAp :
          ∃ d, TildeStarVert.pendant (β := β) (k := k) jp ⟨k - 1, by omega⟩ = .pendant jp d :=
        ⟨_, rfl⟩
      have hAq_not : ¬ ∃ d,
          TildeStarVert.pendant (β := β) (k := k) jq ⟨k - 1, by omega⟩ = .pendant jp d := by
        rintro ⟨_, h⟩; exact hjpq (TildeStarVert.pendant.inj h).1.symm
      have h1 := dist_tildeStarTree_pendant_add hβ hk jp hAp hAq_not
      simp only [tildeStarDistHub_pendant, hjpq.symm, ↓reduceIte] at h1
      split_ifs with hk1
      · have h2 := dist_tildeStarTree_hub hβ hk jq (.pendant jp ⟨k - 1, by omega⟩)
        have hq_eq : (⟨jq.val + 1, by omega⟩ : Fin β) = q :=
          Fin.ext (by simp only [jq]; omega)
        rw [hq_eq] at h2
        simp only [tildeStarDistHub_pendant, hjpq, ↓reduceIte] at h2
        have h3 := dist_tildeStarTree_hub hβ hk jp (.pendant jq ⟨k - 1, by omega⟩)
        have hp_eq : (⟨jp.val + 1, by omega⟩ : Fin β) = p :=
          Fin.ext (by simp only [jp]; omega)
        rw [hp_eq, dist_comm] at h3
        simp only [tildeStarDistHub_pendant, hjpq.symm, ↓reduceIte] at h3
        have h4 := dist_tildeStarTree_hub hβ hk jq (.hub p)
        rw [hq_eq] at h4
        have hp_ne : p.val ≠ jq.val + 1 := by
          simp only [jq]; intro h; apply hpq; exact Fin.ext (by omega)
        simp only [tildeStarDistHub_hub, hp0, ↓reduceIte, hp_ne] at h4
        omega
      · have hBp : ∃ d,
            TildeStarVert.pendant (β := β) (k := k) jp ⟨k - 2, by omega⟩ = .pendant jp d :=
          ⟨_, rfl⟩
        have hBq_not : ¬ ∃ d,
            TildeStarVert.pendant (β := β) (k := k) jq ⟨k - 2, by omega⟩ = .pendant jp d := by
          rintro ⟨_, h⟩; exact hjpq (TildeStarVert.pendant.inj h).1.symm
        have h2 := dist_tildeStarTree_pendant_add hβ hk jp hAp hBq_not
        have h3 := dist_tildeStarTree_pendant_add hβ hk jp hBp hAq_not
        have h4 := dist_tildeStarTree_pendant_add hβ hk jp hBp hBq_not
        simp only [tildeStarDistHub_pendant, hjpq.symm, ↓reduceIte] at h2 h3 h4
        omega

private lemma truncatedMetricDim_tildeStarTree_ge {β k : ℕ} (hβ : 1 ≤ β) (hk : 1 ≤ k) :
    β ≤ truncatedMetricDim (tildeStarTree hβ hk) k := by
  have hconn := (isTree_tildeStarTree hβ hk).connected
  have : Nonempty (TildeStarVert β k) := ⟨.hub ⟨0, by omega⟩⟩
  refine le_truncatedMetricDim_of_forall fun R hR ↦ ?_
  rw [isTruncatedResolving_iff_dist hconn] at hR
  have hAB_ne : ∀ p : Fin β, tildeStarLeafA hk p ≠ tildeStarLeafB hk p := by
    intro p; simp only [tildeStarLeafA, tildeStarLeafB]
    split_ifs with hp hk1
    · intro h; have := congrArg Fin.val (TildeStarVert.pendant0.inj h); simp only at this; omega
    · rintro ⟨⟩
    · intro h; have := congrArg Fin.val (TildeStarVert.pendant.inj h).2; simp only at this; omega
  by_contra hlt
  have hcover : ∀ p : Fin β, ∃ r ∈ R,
      (tildeStarTree hβ hk).dist r (tildeStarLeafA hk p) ≤ k ∨
        (tildeStarTree hβ hk).dist r (tildeStarLeafB hk p) ≤ k := by
    intro p
    by_contra hnone; push Not at hnone
    have heq : tildeStarLeafA hk p = tildeStarLeafB hk p := hR.2 fun r hr ↦ by
      have ⟨h1, h2⟩ := hnone r (Finset.mem_coe.mp hr)
      rw [dist_comm] at h1 h2
      simp only [truncatedDist_def]
      omega
    exact hAB_ne p heq
  choose f hfR hfcov using hcover
  have hfinj : Function.Injective f := by
    intro p q hpq_f
    by_contra hne
    have ⟨h1, h2, h3, h4⟩ := dist_tildeStarLeaf_ge hβ hk hne
    have hp := hfcov p
    have hq := hpq_f ▸ hfcov q
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · have htri := hconn.dist_triangle
        (u := tildeStarLeafA hk p) (v := f p) (w := tildeStarLeafA hk q)
      rw [dist_comm (u := tildeStarLeafA hk p) (v := f p)] at htri; omega
    · have htri := hconn.dist_triangle
        (u := tildeStarLeafA hk p) (v := f p) (w := tildeStarLeafB hk q)
      rw [dist_comm (u := tildeStarLeafA hk p) (v := f p)] at htri; omega
    · have htri := hconn.dist_triangle
        (u := tildeStarLeafB hk p) (v := f p) (w := tildeStarLeafA hk q)
      rw [dist_comm (u := tildeStarLeafB hk p) (v := f p)] at htri; omega
    · have htri := hconn.dist_triangle
        (u := tildeStarLeafB hk p) (v := f p) (w := tildeStarLeafB hk q)
      rw [dist_comm (u := tildeStarLeafB hk p) (v := f p)] at htri; omega
  have hcard_le : β ≤ R.card := by
    have hsub : Finset.univ.image f ⊆ R := fun r hr ↦ by
      rcases Finset.mem_image.mp hr with ⟨p, -, rfl⟩; exact hfR p
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin] at this
    exact this
  omega

/-- For all $\beta \ge 1$ and $k \ge 1$, the $k$-truncated metric dimension of the tree
$\widetilde{S}_{\beta, k}$ (`Papers.arxiv_2106_14314.tildeStarTree hβ hk`) equals $\beta$. -/
theorem truncatedMetricDim_tildeStarTree {β k : ℕ} (hβ : 1 ≤ β) (hk : 1 ≤ k) :
    truncatedMetricDim (tildeStarTree hβ hk) k = β := by
  let R : Finset (TildeStarVert β k) := Finset.univ.image TildeStarVert.hub
  have hRcard : R.card = β := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ TildeStarVert.hub.inj h),
      Finset.card_univ, Fintype.card_fin]
  have hupper : truncatedMetricDim (tildeStarTree hβ hk) k ≤ β :=
    (truncatedMetricDim_le_of_isTruncatedResolving
      (isTruncatedResolving_tildeStarTree_hubs hβ hk)).trans_eq hRcard
  exact le_antisymm hupper (truncatedMetricDim_tildeStarTree_ge hβ hk)

end TildeStarTree

end Papers.arxiv_2106_14314
