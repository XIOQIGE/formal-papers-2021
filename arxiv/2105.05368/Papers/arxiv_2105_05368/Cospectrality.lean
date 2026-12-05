module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahfar T K, Chithra A V (Chithra A),
   "Normalized Laplacian spectra of central vertex join and central edge join of graphs",
   arXiv:2105.05368 (v1), https://arxiv.org/abs/2105.05368. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05368.CentralSpectrum
public import Papers.arxiv_2105_05368.EdgeJoinSpectrum
public import Papers.arxiv_2105_05368.VertexJoinSpectrum

import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral

/-!
# Normalized Laplacian Cospectrality, Non-Regularity, and Non-Isomorphic Families

This module formalizes under standard Lean axioms the first half of Section 5 of Jahfar T K and
Chithra A V, *"Normalized Laplacian spectra of central vertex join and central edge join of
graphs"* (`arXiv:2105.05368v1`):

1. **$\mathcal{L}$-Cospectrality and Non-Regularity (Theorem 5.1)**:
   Whenever $(G_1, G_2)$ and $(H_1, H_2)$ are pairs of $\mathcal{L}$-cospectral regular graphs,
   $C(G_1)$ and $C(G_2)$, $G_1 \dot{\vee} H_1$ and $G_2 \dot{\vee} H_2$, and
   $G_1 \veebar H_1$ and $G_2 \veebar H_2$ are $\mathcal{L}$-cospectral and (under the sharp degree
   and order conditions excluding $C_4 \simeq K_2 \dot{\vee} K_1$ and $n = 3$ central graphs)
   non-regular.
2. **Isomorphism Rigidity**:
   Graph-isomorphism cancellation for $C(G)$ ($|V| \ne 3$), $G \dot{\vee} K_2$ ($r$-regular with
   $r \ge 1$ and $|V| \ge 2$), and $G \veebar K_2$ ($r$-regular with $r \ge 2$ and $|V| \ge 6$).
3. **Van Dam–Haemers Regular Cospectral Pair and Non-Isomorphic Witnesses (Example 5.1 & Figures
   1–2)**:
   Formalizes the exact 10-vertex 4-regular Van Dam–Haemers cospectral pair `vanDamHaemersTenG`
   and `vanDamHaemersTenH` on `Fin 10` extracted directly from Figures 1–2 (`pict1000.jpg`,
   `pict1001.jpg`, `pict102.jpg`, `pict104.jpg`, and the source archive diagram `pict101.jpg`),
   proving connectedness, 4-regularity, cospectrality via a Godsil–McKay switching matrix, and
   non-isomorphism via maximum common-neighbor counts (`3` in `G` vs. `≤ 2` in `H`), yielding
   connected non-regular non-isomorphic $\mathcal{L}$-cospectral pairs under $C(\cdot)$,
   $(\cdot) \dot{\vee} K_2$, and $(\cdot) \veebar K_2$.

## Main declarations

- **$\mathcal{L}$-cospectrality (`Papers.arxiv_2105_05368`)**:
  `AreNormLapCospectral.centralGraph`, `AreNormLapCospectral.centralVertexJoin`,
  `AreNormLapCospectral.centralEdgeJoin`.
- **Non-regularity (`Papers.arxiv_2105_05368`)**:
  `not_isRegularOfDegree_centralGraph`, `not_isRegularOfDegree_centralVertexJoin_of_ne_three`,
  `not_isRegularOfDegree_centralVertexJoin`, `not_isRegularOfDegree_centralVertexJoin_of_regular`,
  `not_isRegularOfDegree_centralEdgeJoin`, `not_isRegularOfDegree_centralEdgeJoin_of_connected`,
  `areNormLapCospectral_and_not_regular_centralVertexJoin`,
  `areNormLapCospectral_and_not_regular_centralEdgeJoin`,
  `areNormLapCospectral_and_not_regular_centralEdgeJoin_of_connected`.
- **Isomorphism rigidity (`Papers.arxiv_2105_05368`)**:
  `nonempty_iso_centralGraph_iff`, `nonempty_iso_centralVertexJoin_top_fin_two_iff`,
  `nonempty_iso_centralEdgeJoin_top_fin_two_iff`.
- **Van Dam–Haemers Figure 1–2 witnesses (`Papers.arxiv_2105_05368`)**:
  `vanDamHaemersTenG`, `vanDamHaemersTenG_def`, `vanDamHaemersTenG_adj`,
  `vanDamHaemersTenH`, `vanDamHaemersTenH_def`, `vanDamHaemersTenH_adj`,
  `connected_vanDamHaemersTenG`, `connected_vanDamHaemersTenH`,
  `isRegularOfDegree_vanDamHaemersTenG`, `isRegularOfDegree_vanDamHaemersTenH`,
  `card_edgeFinset_vanDamHaemersTenG`, `card_edgeFinset_vanDamHaemersTenH`,
  `areCospectral_vanDamHaemersTenG_vanDamHaemersTenH`,
  `areNormLapCospectral_vanDamHaemersTenG_vanDamHaemersTenH`,
  `isEmpty_iso_vanDamHaemersTenG_vanDamHaemersTenH`,
  `vanDamHaemersTen_centralGraph_witness`,
  `vanDamHaemersTen_centralVertexJoin_witness`,
  `vanDamHaemersTen_centralEdgeJoin_witness`.

## Source correspondence

Corresponds to `normalisedcentralfinal.tex` (`arXiv:2105.05368v1`):
- **Section 5, Theorem 5.1 (lines 496–501)**: `AreNormLapCospectral.centralGraph`,
  `AreNormLapCospectral.centralVertexJoin`, `AreNormLapCospectral.centralEdgeJoin`,
  `not_isRegularOfDegree_centralGraph`, `not_isRegularOfDegree_centralVertexJoin`,
  `not_isRegularOfDegree_centralEdgeJoin`, `areNormLapCospectral_and_not_regular_centralVertexJoin`,
  `areNormLapCospectral_and_not_regular_centralEdgeJoin`.
- **Section 5, Example 5.1 and Figures 1–2 (lines 502–554)**:
  `nonempty_iso_centralGraph_iff`, `nonempty_iso_centralVertexJoin_top_fin_two_iff`,
  `nonempty_iso_centralEdgeJoin_top_fin_two_iff`, `vanDamHaemersTenG`, `vanDamHaemersTenH`,
  `areNormLapCospectral_vanDamHaemersTenG_vanDamHaemersTenH`,
  `isEmpty_iso_vanDamHaemersTenG_vanDamHaemersTenH`,
  `vanDamHaemersTen_centralGraph_witness`,
  `vanDamHaemersTen_centralVertexJoin_witness`,
  `vanDamHaemersTen_centralEdgeJoin_witness`.

-/

@[expose] public section

open Finset
open scoped Matrix Polynomial

namespace Papers.arxiv_2105_05368

/-! ### 1. $\mathcal{L}$-Cospectrality of Central Graphs and Central Joins -/

section Cospectrality

private lemma eq_bot_of_isRegularOfDegree_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 0) : G = ⊥ := by
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  intro hadj
  have hpos : 0 < G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
  simp [hG.degree_eq u] at hpos

private lemma adjEigenvalues_bot {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableRel (⊥ : SimpleGraph V).Adj] (i : Fin (Fintype.card V)) :
    (⊥ : SimpleGraph V).adjEigenvalues i = 0 := by
  have hev := (⊥ : SimpleGraph V).eval_charpoly_adjMatrix_adjEigenvalues i
  have hadj0 : (⊥ : SimpleGraph V).adjMatrix ℝ = 0 := by ext u v; simp
  rw [hadj0, Matrix.charpoly_zero, Polynomial.eval_X_pow] at hev
  by_contra hx
  exact pow_ne_zero _ hx hev

private lemma adjEigenvalues_eq_of_areNormLapCospectral {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hcos : AreNormLapCospectral G₁ G₂) (i : Fin (Fintype.card V₁)) :
    G₁.adjEigenvalues i = G₂.adjEigenvalues (finCongr hcos.card_eq i) := by
  have : Nonempty V₁ := Fintype.card_pos_iff.mp (Fin.pos i)
  have hr : r₁ = r₂ := hcos.deg_eq_of_isRegularOfDegree hG₁ hG₂
  rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁
  · have hbot₁ : G₁ = ⊥ := eq_bot_of_isRegularOfDegree_zero hG₁
    have hbot₂ : G₂ = ⊥ := eq_bot_of_isRegularOfDegree_zero (hr ▸ hG₂)
    subst hbot₁; subst hbot₂
    rw [adjEigenvalues_bot, adjEigenvalues_bot]
  · have hr₂ : 0 < r₂ := hr ▸ hr₁
    have hnl := hcos.normLapEigenvalues_eq i
    rw [normLapEigenvalues_of_isRegularOfDegree hG₁ hr₁ i,
      normLapEigenvalues_of_isRegularOfDegree hG₂ hr₂ (finCongr hcos.card_eq i), ← hr] at hnl
    have hr₁_ne : (r₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr₁).ne'
    have hdiv : G₁.adjEigenvalues i / (r₁ : ℝ) =
        G₂.adjEigenvalues (finCongr hcos.card_eq i) / (r₁ : ℝ) := by linarith
    exact (div_left_inj₀ hr₁_ne).mp hdiv

private lemma areNormLapCospectral_of_areCospectral_of_isRegularOfDegree {V W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) (hH : H.IsRegularOfDegree r)
    (hcos : G.AreCospectral H) : AreNormLapCospectral G H := by
  rw [areNormLapCospectral_iff_multiset_eq]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hbotG : G = ⊥ := eq_bot_of_isRegularOfDegree_zero hG
    have hbotH : H = ⊥ := eq_bot_of_isRegularOfDegree_zero hH
    subst hbotG; subst hbotH
    have hzG : ∀ i : Fin (Fintype.card V), normLapEigenvalues (⊥ : SimpleGraph V) i = 0 :=
      fun i ↦ by
        have hev := eval_charpoly_normLapMatrix_normLapEigenvalues (⊥ : SimpleGraph V) i
        rw [SimpleGraph.normLapMatrix_bot, Matrix.charpoly_zero, Polynomial.eval_X_pow] at hev
        by_contra hx
        exact pow_ne_zero _ hx hev
    have hzH : ∀ j : Fin (Fintype.card W), normLapEigenvalues (⊥ : SimpleGraph W) j = 0 :=
      fun j ↦ by
        have hev := eval_charpoly_normLapMatrix_normLapEigenvalues (⊥ : SimpleGraph W) j
        rw [SimpleGraph.normLapMatrix_bot, Matrix.charpoly_zero, Polynomial.eval_X_pow] at hev
        by_contra hx
        exact pow_ne_zero _ hx hev
    have hrepG : Multiset.map (normLapEigenvalues (⊥ : SimpleGraph V)) Finset.univ.val =
        Multiset.replicate (Fintype.card V) 0 :=
      Multiset.eq_replicate.mpr ⟨by simp, fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx; exact hzG i⟩
    have hrepH : Multiset.map (normLapEigenvalues (⊥ : SimpleGraph W)) Finset.univ.val =
        Multiset.replicate (Fintype.card W) 0 :=
      Multiset.eq_replicate.mpr ⟨by simp, fun x hx ↦ by
        obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx; exact hzH j⟩
    rw [hrepG, hrepH, hcos.card_eq]
  · have hspec := (SimpleGraph.areCospectral_iff_spectrumMultiset_eq G H).mp hcos
    rw [G.spectrumMultiset_eq_map_adjEigenvalues, H.spectrumMultiset_eq_map_adjEigenvalues] at hspec
    have hmap := congrArg (Multiset.map fun μ : ℝ ↦ 1 - μ / (r : ℝ)) hspec
    simp only [Multiset.map_map, Function.comp_def] at hmap
    simpa only [← normLapEigenvalues_of_isRegularOfDegree hG hr,
      ← normLapEigenvalues_of_isRegularOfDegree hH hr] using hmap

private lemma prod_filter_val_ne_zero_congr {n₁ n₂ : ℕ} (h : n₁ = n₂) {M : Type*} [CommMonoid M]
    (f : Fin n₁ → M) (g : Fin n₂ → M) (hfg : ∀ i : Fin n₁, f i = g (finCongr h i)) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin n₁ ↦ i.val ≠ 0), f i) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ j.val ≠ 0), g j := by
  refine Finset.prod_bij (fun i _ ↦ finCongr h i) ?_ ?_ ?_ (fun i _ ↦ hfg i)
  · intro i hi
    rw [mem_filter] at hi ⊢
    exact ⟨mem_univ _, hi.2⟩
  · intro a _ b _ hab
    exact (finCongr h).injective hab
  · intro j hj
    rw [mem_filter] at hj
    refine ⟨(finCongr h).symm j, ?_, by simp⟩
    rw [mem_filter]
    exact ⟨mem_univ _, hj.2⟩

/-- Central graphs of $\mathcal{L}$-cospectral regular graphs on at least `2` vertices are
$\mathcal{L}$-cospectral. -/
theorem AreNormLapCospectral.centralGraph {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hcos : AreNormLapCospectral G₁ G₂) (hV₁ : 2 ≤ Fintype.card V₁) :
    AreNormLapCospectral (arxiv_2105_05368.centralGraph G₁)
      (arxiv_2105_05368.centralGraph G₂) := by
  have : Nonempty V₁ := Fintype.card_pos_iff.mp (by omega)
  have hcard : Fintype.card V₁ = Fintype.card V₂ := hcos.card_eq
  have hcardR : (Fintype.card V₁ : ℝ) = (Fintype.card V₂ : ℝ) := by exact_mod_cast hcard
  have hV₂ : 2 ≤ Fintype.card V₂ := hcard ▸ hV₁
  have hr : r₁ = r₂ := hcos.deg_eq_of_isRegularOfDegree hG₁ hG₂
  have hm : G₁.edgeFinset.card = G₂.edgeFinset.card :=
    hcos.card_edgeFinset_eq_of_isRegularOfDegree hG₁ hG₂
  have hprod :
      (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
        ((Polynomial.X - 1) *
            (Polynomial.X - 1 + Polynomial.C ((-1 - G₁.adjEigenvalues i) /
              ((Fintype.card V₁ : ℝ) - 1))) -
          Polynomial.C ((G₁.adjEigenvalues i + (r₁ : ℝ)) /
            (2 * ((Fintype.card V₁ : ℝ) - 1))))) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V₂) ↦ j.val ≠ 0),
        ((Polynomial.X - 1) *
            (Polynomial.X - 1 + Polynomial.C ((-1 - G₂.adjEigenvalues j) /
              ((Fintype.card V₂ : ℝ) - 1))) -
          Polynomial.C ((G₂.adjEigenvalues j + (r₂ : ℝ)) /
            (2 * ((Fintype.card V₂ : ℝ) - 1)))) := by
    refine prod_filter_val_ne_zero_congr hcard _ _ fun i ↦ ?_
    rw [adjEigenvalues_eq_of_areNormLapCospectral hG₁ hG₂ hcos i, hcardR, hr]
  have hne : (Polynomial.X - 1 : ℝ[X]) ^ Fintype.card V₁ ≠ 0 :=
    pow_ne_zero _ (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ))
  rw [areNormLapCospectral_def]
  refine mul_left_cancel₀ hne ?_
  calc (Polynomial.X - 1 : ℝ[X]) ^ Fintype.card V₁ *
          (arxiv_2105_05368.centralGraph G₁).normLapMatrix.charpoly
      = (Polynomial.X - 1) ^ G₁.edgeFinset.card *
          ((Polynomial.X - 1) *
              (Polynomial.X - 1 + Polynomial.C (((Fintype.card V₁ : ℝ) - 1 - (r₁ : ℝ)) /
                ((Fintype.card V₁ : ℝ) - 1))) -
            Polynomial.C ((r₁ : ℝ) / ((Fintype.card V₁ : ℝ) - 1))) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
            ((Polynomial.X - 1) *
                (Polynomial.X - 1 + Polynomial.C ((-1 - G₁.adjEigenvalues i) /
                  ((Fintype.card V₁ : ℝ) - 1))) -
              Polynomial.C ((G₁.adjEigenvalues i + (r₁ : ℝ)) /
                (2 * ((Fintype.card V₁ : ℝ) - 1)))) :=
        mul_charpoly_normLapMatrix_centralGraph hG₁ hV₁
    _ = (Polynomial.X - 1) ^ G₂.edgeFinset.card *
          ((Polynomial.X - 1) *
              (Polynomial.X - 1 + Polynomial.C (((Fintype.card V₂ : ℝ) - 1 - (r₂ : ℝ)) /
                ((Fintype.card V₂ : ℝ) - 1))) -
            Polynomial.C ((r₂ : ℝ) / ((Fintype.card V₂ : ℝ) - 1))) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V₂) ↦ j.val ≠ 0),
            ((Polynomial.X - 1) *
                (Polynomial.X - 1 + Polynomial.C ((-1 - G₂.adjEigenvalues j) /
                  ((Fintype.card V₂ : ℝ) - 1))) -
              Polynomial.C ((G₂.adjEigenvalues j + (r₂ : ℝ)) /
                (2 * ((Fintype.card V₂ : ℝ) - 1)))) := by
        rw [hprod, hm, hcardR, hr]
    _ = (Polynomial.X - 1) ^ Fintype.card V₂ *
          (arxiv_2105_05368.centralGraph G₂).normLapMatrix.charpoly :=
        (mul_charpoly_normLapMatrix_centralGraph hG₂ hV₂).symm
    _ = (Polynomial.X - 1) ^ Fintype.card V₁ *
          (arxiv_2105_05368.centralGraph G₂).normLapMatrix.charpoly := by
        rw [hcard]

/-- Central vertex joins of pairs of $\mathcal{L}$-cospectral regular graphs on nonempty vertex
sets are $\mathcal{L}$-cospectral. -/
theorem AreNormLapCospectral.centralVertexJoin {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    [Nonempty V₁] [Nonempty W₁]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    {r₁ r₂ s₁ s₂ : ℕ}
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hcosG : AreNormLapCospectral G₁ G₂)
    (hH₁ : H₁.IsRegularOfDegree s₁) (hH₂ : H₂.IsRegularOfDegree s₂)
    (hcosH : AreNormLapCospectral H₁ H₂) :
    AreNormLapCospectral (arxiv_2105_05368.centralVertexJoin G₁ H₁)
      (arxiv_2105_05368.centralVertexJoin G₂ H₂) := by
  have : Nonempty V₂ := Fintype.card_pos_iff.mp (hcosG.card_eq ▸ Fintype.card_pos)
  have : Nonempty W₂ := Fintype.card_pos_iff.mp (hcosH.card_eq ▸ Fintype.card_pos)
  have hcardV : Fintype.card V₁ = Fintype.card V₂ := hcosG.card_eq
  have hcardW : Fintype.card W₁ = Fintype.card W₂ := hcosH.card_eq
  have hcardVR : (Fintype.card V₁ : ℝ) = (Fintype.card V₂ : ℝ) := by exact_mod_cast hcardV
  have hcardWR : (Fintype.card W₁ : ℝ) = (Fintype.card W₂ : ℝ) := by exact_mod_cast hcardW
  have hr : r₁ = r₂ := hcosG.deg_eq_of_isRegularOfDegree hG₁ hG₂
  have hs : s₁ = s₂ := hcosH.deg_eq_of_isRegularOfDegree hH₁ hH₂
  have hm : G₁.edgeFinset.card = G₂.edgeFinset.card :=
    hcosG.card_edgeFinset_eq_of_isRegularOfDegree hG₁ hG₂
  have hprodH :
      (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card W₁) ↦ i.val ≠ 0),
        (Polynomial.X - Polynomial.C ((Fintype.card V₁ : ℝ) / ((s₁ : ℝ) + Fintype.card V₁)) -
          Polynomial.C ((s₁ : ℝ) / ((s₁ : ℝ) + Fintype.card V₁) *
            normLapEigenvalues H₁ i))) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card W₂) ↦ j.val ≠ 0),
        (Polynomial.X - Polynomial.C ((Fintype.card V₂ : ℝ) / ((s₂ : ℝ) + Fintype.card V₂)) -
          Polynomial.C ((s₂ : ℝ) / ((s₂ : ℝ) + Fintype.card V₂) *
            normLapEigenvalues H₂ j)) := by
    refine prod_filter_val_ne_zero_congr hcardW _ _ fun i ↦ ?_
    rw [hcosH.normLapEigenvalues_eq i, hcardVR, hs]
  have hprodG :
      (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
        ((Polynomial.X - 1) ^ 2 -
            Polynomial.C ((r₁ : ℝ) / ((Fintype.card V₁ : ℝ) + Fintype.card W₁ - 1)) -
            Polynomial.C ((1 + (r₁ : ℝ)) / ((Fintype.card V₁ : ℝ) + Fintype.card W₁ - 1)) *
              (Polynomial.X - 1) +
            Polynomial.C ((r₁ : ℝ) * normLapEigenvalues G₁ i /
              (2 * ((Fintype.card V₁ : ℝ) + Fintype.card W₁ - 1))) +
          Polynomial.C ((r₁ : ℝ) * normLapEigenvalues G₁ i /
            ((Fintype.card V₁ : ℝ) + Fintype.card W₁ - 1)) * (Polynomial.X - 1))) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V₂) ↦ j.val ≠ 0),
        ((Polynomial.X - 1) ^ 2 -
            Polynomial.C ((r₂ : ℝ) / ((Fintype.card V₂ : ℝ) + Fintype.card W₂ - 1)) -
            Polynomial.C ((1 + (r₂ : ℝ)) / ((Fintype.card V₂ : ℝ) + Fintype.card W₂ - 1)) *
              (Polynomial.X - 1) +
            Polynomial.C ((r₂ : ℝ) * normLapEigenvalues G₂ j /
              (2 * ((Fintype.card V₂ : ℝ) + Fintype.card W₂ - 1))) +
          Polynomial.C ((r₂ : ℝ) * normLapEigenvalues G₂ j /
            ((Fintype.card V₂ : ℝ) + Fintype.card W₂ - 1)) * (Polynomial.X - 1)) := by
    refine prod_filter_val_ne_zero_congr hcardV _ _ fun i ↦ ?_
    rw [hcosG.normLapEigenvalues_eq i, hcardVR, hcardWR, hr]
  have hne : (Polynomial.X - 1 : ℝ[X]) ^ Fintype.card V₁ ≠ 0 :=
    pow_ne_zero _ (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ))
  rw [areNormLapCospectral_def]
  refine mul_left_cancel₀ hne ?_
  calc (Polynomial.X - 1 : ℝ[X]) ^ Fintype.card V₁ *
          (arxiv_2105_05368.centralVertexJoin G₁ H₁).normLapMatrix.charpoly
      = _ := charpoly_normLapMatrix_centralVertexJoin_mul_pow hG₁ hH₁
    _ = _ := by rw [hprodH, hprodG, hm, hcardVR, hcardWR, hr, hs]
    _ = (Polynomial.X - 1) ^ Fintype.card V₂ *
          (arxiv_2105_05368.centralVertexJoin G₂ H₂).normLapMatrix.charpoly :=
        (charpoly_normLapMatrix_centralVertexJoin_mul_pow hG₂ hH₂).symm
    _ = (Polynomial.X - 1) ^ Fintype.card V₁ *
          (arxiv_2105_05368.centralVertexJoin G₂ H₂).normLapMatrix.charpoly := by rw [hcardV]

/-- Central edge joins of pairs of $\mathcal{L}$-cospectral regular graphs are
$\mathcal{L}$-cospectral whenever $|V_1| \ge 2$, $W_1$ is nonempty, and $s_1 + |E(G_1)| > 0$. -/
theorem AreNormLapCospectral.centralEdgeJoin {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    {r₁ r₂ s₁ s₂ : ℕ}
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hcosG : AreNormLapCospectral G₁ G₂)
    (hH₁ : H₁.IsRegularOfDegree s₁) (hH₂ : H₂.IsRegularOfDegree s₂)
    (hcosH : AreNormLapCospectral H₁ H₂)
    (hV₁ : 2 ≤ Fintype.card V₁) [Nonempty W₁] (hmr : 0 < s₁ + G₁.edgeFinset.card) :
    AreNormLapCospectral (arxiv_2105_05368.centralEdgeJoin G₁ H₁)
      (arxiv_2105_05368.centralEdgeJoin G₂ H₂) := by
  have : Nonempty W₂ := Fintype.card_pos_iff.mp (hcosH.card_eq ▸ Fintype.card_pos)
  have hcardV : Fintype.card V₁ = Fintype.card V₂ := hcosG.card_eq
  have hcardW : Fintype.card W₁ = Fintype.card W₂ := hcosH.card_eq
  have hV₂ : 2 ≤ Fintype.card V₂ := hcardV ▸ hV₁
  have hs : s₁ = s₂ := hcosH.deg_eq_of_isRegularOfDegree hH₁ hH₂
  have hm : G₁.edgeFinset.card = G₂.edgeFinset.card :=
    hcosG.card_edgeFinset_eq_of_isRegularOfDegree hG₁ hG₂
  have hmR : (G₁.edgeFinset.card : ℝ) = (G₂.edgeFinset.card : ℝ) := by exact_mod_cast hm
  have hmr₂ : 0 < s₂ + G₂.edgeFinset.card := hs ▸ hm ▸ hmr
  have : Nonempty V₁ := Fintype.card_pos_iff.mp (by omega)
  have hr : r₁ = r₂ := hcosG.deg_eq_of_isRegularOfDegree hG₁ hG₂
  have hprodH :
      (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card W₁) ↦ i.val ≠ 0),
        (Polynomial.X -
            Polynomial.C ((G₁.edgeFinset.card : ℝ) / ((s₁ : ℝ) + G₁.edgeFinset.card)) -
          Polynomial.C ((s₁ : ℝ) / ((s₁ : ℝ) + G₁.edgeFinset.card) *
            normLapEigenvalues H₁ i))) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card W₂) ↦ j.val ≠ 0),
        (Polynomial.X -
            Polynomial.C ((G₂.edgeFinset.card : ℝ) / ((s₂ : ℝ) + G₂.edgeFinset.card)) -
          Polynomial.C ((s₂ : ℝ) / ((s₂ : ℝ) + G₂.edgeFinset.card) *
            normLapEigenvalues H₂ j)) := by
    refine prod_filter_val_ne_zero_congr hcardW _ _ fun i ↦ ?_
    rw [hcosH.normLapEigenvalues_eq i, hmR, hs]
  have hprodG :
      (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
        centralEdgeJoinQuad (Fintype.card V₁) (Fintype.card W₁) r₁ (normLapEigenvalues G₁ i)) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V₂) ↦ j.val ≠ 0),
        centralEdgeJoinQuad (Fintype.card V₂) (Fintype.card W₂) r₂ (normLapEigenvalues G₂ j) := by
    refine prod_filter_val_ne_zero_congr hcardV _ _ fun i ↦ ?_
    rw [hcosG.normLapEigenvalues_eq i]
    set μ := normLapEigenvalues G₂ (finCongr hcardV i)
    rw [hcardV, hcardW, hr]
  have hne : (Polynomial.X - 1 : ℝ[X]) ^ (Fintype.card V₁ + 1) ≠ 0 :=
    pow_ne_zero _ (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ))
  rw [areNormLapCospectral_def]
  refine mul_left_cancel₀ hne ?_
  calc (Polynomial.X - 1 : ℝ[X]) ^ (Fintype.card V₁ + 1) *
          (arxiv_2105_05368.centralEdgeJoin G₁ H₁).normLapMatrix.charpoly
      = _ := charpoly_normLapMatrix_centralEdgeJoin_mul_pow hG₁ hH₁ hV₁ hmr
    _ = _ := by rw [hprodH, hprodG, hm, hcardV, hcardW, hr, hs]
    _ = (Polynomial.X - 1) ^ (Fintype.card V₂ + 1) *
          (arxiv_2105_05368.centralEdgeJoin G₂ H₂).normLapMatrix.charpoly :=
        (charpoly_normLapMatrix_centralEdgeJoin_mul_pow hG₂ hH₂ hV₂ hmr₂).symm
    _ = (Polynomial.X - 1) ^ (Fintype.card V₁ + 1) *
          (arxiv_2105_05368.centralEdgeJoin G₂ H₂).normLapMatrix.charpoly := by rw [hcardV]

end Cospectrality

/-! ### 2. Non-Regularity of Central Graphs and Central Joins -/

section NonRegularity

private lemma exists_vert_and_edge_of_edgeFinset_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hE : 0 < G.edgeFinset.card) :
    Nonempty V ∧ Nonempty G.edgeSet := by
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hE
  have hs' := G.mem_edgeFinset.mp hs
  induction s using Sym2.ind with
  | _ u v => exact ⟨⟨u⟩, ⟨⟨s(u, v), hs'⟩⟩⟩

private lemma card_verts_eq_two_of_connected_of_isRegular_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hG : G.IsRegularOfDegree 1) : Fintype.card V = 2 := by
  classical
  obtain ⟨u₀⟩ := hconn.nonempty
  have hcu : (G.neighborFinset u₀).card = 1 := by
    rw [G.card_neighborFinset_eq_degree, hG.degree_eq u₀]
  obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hcu
  have hadj : G.Adj u₀ v₀ := (G.mem_neighborFinset u₀ v₀).mp (hv₀ ▸ Finset.mem_singleton_self v₀)
  have hne : u₀ ≠ v₀ := hadj.ne
  have hcv : (G.neighborFinset v₀).card = 1 := by
    rw [G.card_neighborFinset_eq_degree, hG.degree_eq v₀]
  have hv_mem : u₀ ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ u₀).mpr hadj.symm
  have hnv : G.neighborFinset v₀ = {u₀} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcv
    rw [hw] at hv_mem
    rw [hw, Finset.mem_singleton.mp hv_mem]
  have hclosed : ∀ a ∈ ({u₀, v₀} : Set V), ∀ b : V, G.Adj a b → b ∈ ({u₀, v₀} : Set V) := by
    rintro a (ha | ha) b hab
    · rw [ha] at hab
      have hb := (G.mem_neighborFinset u₀ b).mpr hab
      rw [hv₀, Finset.mem_singleton] at hb
      exact Or.inr hb
    · rw [ha] at hab
      have hb := (G.mem_neighborFinset v₀ b).mpr hab
      rw [hnv, Finset.mem_singleton] at hb
      exact Or.inl hb
  have hwalk : ∀ {a b : V}, a ∈ ({u₀, v₀} : Set V) → G.Walk a b → b ∈ ({u₀, v₀} : Set V) := by
    intro a b ha p
    induction p with
    | nil => exact ha
    | cons hadj' _ ih => exact ih (hclosed _ ha _ hadj')
  have hall : (Finset.univ : Finset V) = {u₀, v₀} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hwalk (Or.inl rfl) (hconn.preconnected u₀ x).some
  rw [← Finset.card_univ, hall, Finset.card_pair hne]

/-- The central graph `centralGraph G` of any graph `G` with at least one edge and `|V| ≠ 3` is
not regular. -/
theorem not_isRegularOfDegree_centralGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE : 0 < G.edgeFinset.card)
    (hV : Fintype.card V ≠ 3) (d : ℕ) : ¬ (centralGraph G).IsRegularOfDegree d := by
  intro hreg
  obtain ⟨⟨v⟩, ⟨e⟩⟩ := exists_vert_and_edge_of_edgeFinset_pos hE
  have h1 := hreg (.inl v)
  have h2 := hreg (.inr e)
  simp only [degree_centralGraph_inl, degree_centralGraph_inr] at h1 h2
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

/-- The central vertex join `centralVertexJoin G₁ G₂` is non-regular whenever `G₁` has at least
one edge and `|V₁| + |V₂| ≠ 3`. -/
theorem not_isRegularOfDegree_centralVertexJoin_of_ne_three {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hE : 0 < G₁.edgeFinset.card) (hsum : Fintype.card V₁ + Fintype.card V₂ ≠ 3) (d : ℕ) :
    ¬ (centralVertexJoin G₁ G₂).IsRegularOfDegree d := by
  intro hreg
  obtain ⟨⟨v⟩, ⟨e⟩⟩ := exists_vert_and_edge_of_edgeFinset_pos hE
  have h1 := hreg (.inl (.inl v))
  have h2 := hreg (.inl (.inr e))
  simp only [degree_centralVertexJoin_inl_inl, degree_centralVertexJoin_inl_inr] at h1 h2
  have hpos : 1 ≤ Fintype.card V₁ := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

/-- The central vertex join `centralVertexJoin G₁ G₂` is non-regular whenever `G₁` has at least
one edge and `|V₂| ≥ 2`. -/
theorem not_isRegularOfDegree_centralVertexJoin {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hE : 0 < G₁.edgeFinset.card) (hV₂ : 2 ≤ Fintype.card V₂) (d : ℕ) :
    ¬ (centralVertexJoin G₁ G₂).IsRegularOfDegree d := by
  obtain ⟨⟨v⟩, -⟩ := exists_vert_and_edge_of_edgeFinset_pos hE
  have hpos : 1 ≤ Fintype.card V₁ := Fintype.card_pos_iff.mpr ⟨v⟩
  have hlt : 1 < Fintype.card V₁ := by
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hE
    induction s using Sym2.ind with
    | _ x y => exact Fintype.one_lt_card_iff.mpr ⟨x, y, G₁.ne_of_adj (G₁.mem_edgeFinset.mp hs)⟩
  exact not_isRegularOfDegree_centralVertexJoin_of_ne_three G₁ G₂ hE (by omega) d

/-- The central vertex join `centralVertexJoin G₁ G₂` is non-regular when `G₁` is regular of
positive degree on a nonempty vertex set and `|V₂| ≥ 2`. -/
theorem not_isRegularOfDegree_centralVertexJoin_of_regular {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [Nonempty V₁]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hr₁ : 1 ≤ r₁) (hV₂ : 2 ≤ Fintype.card V₂) (d : ℕ) :
    ¬ (centralVertexJoin G₁ G₂).IsRegularOfDegree d := by
  have h2m := two_mul_card_edgeFinset_of_isRegularOfDegree hG₁
  have hposV : 0 < Fintype.card V₁ := Fintype.card_pos
  have hE : 0 < G₁.edgeFinset.card := by nlinarith
  exact not_isRegularOfDegree_centralVertexJoin G₁ G₂ hE hV₂ d

/-- The central edge join `centralEdgeJoin G₁ G₂` is non-regular whenever `G₁` is `r₁`-regular
with `r₁ ≥ 2` and both `V₁, V₂` are nonempty. -/
theorem not_isRegularOfDegree_centralEdgeJoin {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hr₁ : 2 ≤ r₁) (d : ℕ) :
    ¬ (centralEdgeJoin G₁ G₂).IsRegularOfDegree d := by
  intro hreg
  obtain ⟨v₁⟩ := ‹Nonempty V₁›
  obtain ⟨v₂⟩ := ‹Nonempty V₂›
  have h1 := hreg (.inl (.inl v₁))
  have h2 := hreg (.inr v₂)
  simp only [degree_centralEdgeJoin_inl_inl, degree_centralEdgeJoin_inr] at h1 h2
  have h2m := two_mul_card_edgeFinset_of_isRegularOfDegree hG₁
  have hle : Fintype.card V₁ ≤ G₁.edgeFinset.card := by nlinarith
  have hposV : 1 ≤ Fintype.card V₁ := Fintype.card_pos
  omega

/-- The central edge join `centralEdgeJoin G₁ G₂` is non-regular whenever `G₁` is connected and
`r₁`-regular with `r₁ ≥ 1` and `V₂` is nonempty. -/
theorem not_isRegularOfDegree_centralEdgeJoin_of_connected {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hconn : G₁.Connected) {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hr₁ : 1 ≤ r₁) (d : ℕ) :
    ¬ (centralEdgeJoin G₁ G₂).IsRegularOfDegree d := by
  have : Nonempty V₁ := hconn.nonempty
  rcases le_or_gt 2 r₁ with hr2 | hrlt
  · exact not_isRegularOfDegree_centralEdgeJoin G₂ hG₁ hr2 d
  · have hr1 : r₁ = 1 := by omega
    subst hr1
    have hcard : Fintype.card V₁ = 2 := card_verts_eq_two_of_connected_of_isRegular_one hconn hG₁
    have h2m := two_mul_card_edgeFinset_of_isRegularOfDegree hG₁
    have hm : G₁.edgeFinset.card = 1 := by omega
    obtain ⟨⟨v⟩, ⟨e⟩⟩ := exists_vert_and_edge_of_edgeFinset_pos (by omega : 0 < G₁.edgeFinset.card)
    intro hreg
    have h1 := hreg (.inl (.inl v))
    have h2 := hreg (.inl (.inr e))
    simp only [degree_centralEdgeJoin_inl_inl, degree_centralEdgeJoin_inl_inr, hcard] at h1 h2
    have hposW : 1 ≤ Fintype.card V₂ := Fintype.card_pos
    omega

/-- **Non-regular $\mathcal{L}$-cospectral construction (central vertex join)**:
for $\mathcal{L}$-cospectral regular graphs $(G_1, G_2)$ with $r_1 \ge 1$ and
$\mathcal{L}$-cospectral regular graphs $(H_1, H_2)$ on at least $2$ vertices,
$G_1 \dot{\vee} H_1$ and $G_2 \dot{\vee} H_2$ are $\mathcal{L}$-cospectral and both are
non-regular. -/
theorem areNormLapCospectral_and_not_regular_centralVertexJoin {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    [Nonempty V₁]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    {r₁ r₂ s₁ s₂ : ℕ}
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hcosG : AreNormLapCospectral G₁ G₂) (hr₁ : 1 ≤ r₁)
    (hH₁ : H₁.IsRegularOfDegree s₁) (hH₂ : H₂.IsRegularOfDegree s₂)
    (hcosH : AreNormLapCospectral H₁ H₂) (hW₁ : 2 ≤ Fintype.card W₁) :
    AreNormLapCospectral (centralVertexJoin G₁ H₁) (centralVertexJoin G₂ H₂) ∧
      (∀ d : ℕ, ¬ (centralVertexJoin G₁ H₁).IsRegularOfDegree d) ∧
      (∀ d : ℕ, ¬ (centralVertexJoin G₂ H₂).IsRegularOfDegree d) := by
  have : Nonempty W₁ := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty V₂ := Fintype.card_pos_iff.mp (hcosG.card_eq ▸ Fintype.card_pos)
  have hr₂ : 1 ≤ r₂ := hcosG.deg_eq_of_isRegularOfDegree hG₁ hG₂ ▸ hr₁
  have hW₂ : 2 ≤ Fintype.card W₂ := hcosH.card_eq ▸ hW₁
  exact ⟨hcosG.centralVertexJoin hG₁ hG₂ hH₁ hH₂ hcosH,
    not_isRegularOfDegree_centralVertexJoin_of_regular H₁ hG₁ hr₁ hW₁,
    not_isRegularOfDegree_centralVertexJoin_of_regular H₂ hG₂ hr₂ hW₂⟩

/-- **Non-regular $\mathcal{L}$-cospectral construction (central edge join)**:
for $\mathcal{L}$-cospectral regular graphs $(G_1, G_2)$ with $r_1 \ge 2$ and nonempty $V_1$,
and $\mathcal{L}$-cospectral regular graphs $(H_1, H_2)$ on nonempty vertex sets,
$G_1 \veebar H_1$ and $G_2 \veebar H_2$ are $\mathcal{L}$-cospectral and both are non-regular. -/
theorem areNormLapCospectral_and_not_regular_centralEdgeJoin {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    [Nonempty V₁] [Nonempty W₁]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    {r₁ r₂ s₁ s₂ : ℕ}
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hcosG : AreNormLapCospectral G₁ G₂) (hr₁ : 2 ≤ r₁)
    (hH₁ : H₁.IsRegularOfDegree s₁) (hH₂ : H₂.IsRegularOfDegree s₂)
    (hcosH : AreNormLapCospectral H₁ H₂) :
    AreNormLapCospectral (centralEdgeJoin G₁ H₁) (centralEdgeJoin G₂ H₂) ∧
      (∀ d : ℕ, ¬ (centralEdgeJoin G₁ H₁).IsRegularOfDegree d) ∧
      (∀ d : ℕ, ¬ (centralEdgeJoin G₂ H₂).IsRegularOfDegree d) := by
  have : Nonempty V₂ := Fintype.card_pos_iff.mp (hcosG.card_eq ▸ Fintype.card_pos)
  have : Nonempty W₂ := Fintype.card_pos_iff.mp (hcosH.card_eq ▸ Fintype.card_pos)
  have hr₂ : 2 ≤ r₂ := hcosG.deg_eq_of_isRegularOfDegree hG₁ hG₂ ▸ hr₁
  obtain ⟨v₁⟩ := ‹Nonempty V₁›
  have hV₁ : 2 ≤ Fintype.card V₁ :=
    Nat.le_of_lt (lt_of_le_of_lt hr₁ (hG₁.degree_eq v₁ ▸ G₁.degree_lt_card_verts v₁))
  have h2m := two_mul_card_edgeFinset_of_isRegularOfDegree hG₁
  have hm₁ : 0 < G₁.edgeFinset.card := by
    have : 0 < Fintype.card V₁ := Fintype.card_pos
    nlinarith
  exact ⟨hcosG.centralEdgeJoin hG₁ hG₂ hH₁ hH₂ hcosH hV₁ (by omega),
    not_isRegularOfDegree_centralEdgeJoin H₁ hG₁ hr₁,
    not_isRegularOfDegree_centralEdgeJoin H₂ hG₂ hr₂⟩

/-- Connected variant of `areNormLapCospectral_and_not_regular_centralEdgeJoin` covering $r_1 = 1$
as well. -/
theorem areNormLapCospectral_and_not_regular_centralEdgeJoin_of_connected {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    [Nonempty W₁]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    {r₁ r₂ s₁ s₂ : ℕ}
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected)
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hcosG : AreNormLapCospectral G₁ G₂) (hr₁ : 1 ≤ r₁)
    (hH₁ : H₁.IsRegularOfDegree s₁) (hH₂ : H₂.IsRegularOfDegree s₂)
    (hcosH : AreNormLapCospectral H₁ H₂) :
    AreNormLapCospectral (centralEdgeJoin G₁ H₁) (centralEdgeJoin G₂ H₂) ∧
      (∀ d : ℕ, ¬ (centralEdgeJoin G₁ H₁).IsRegularOfDegree d) ∧
      (∀ d : ℕ, ¬ (centralEdgeJoin G₂ H₂).IsRegularOfDegree d) := by
  have : Nonempty V₁ := hconn₁.nonempty
  have : Nonempty W₂ := Fintype.card_pos_iff.mp (hcosH.card_eq ▸ Fintype.card_pos)
  have hr₂ : 1 ≤ r₂ := hcosG.deg_eq_of_isRegularOfDegree hG₁ hG₂ ▸ hr₁
  obtain ⟨v₁⟩ := ‹Nonempty V₁›
  have hV₁ : 2 ≤ Fintype.card V₁ :=
    lt_of_le_of_lt hr₁ (hG₁.degree_eq v₁ ▸ G₁.degree_lt_card_verts v₁)
  have h2m := two_mul_card_edgeFinset_of_isRegularOfDegree hG₁
  have hm₁ : 0 < G₁.edgeFinset.card := by
    have : 0 < Fintype.card V₁ := Fintype.card_pos
    nlinarith
  exact ⟨hcosG.centralEdgeJoin hG₁ hG₂ hH₁ hH₂ hcosH hV₁ (by omega),
    not_isRegularOfDegree_centralEdgeJoin_of_connected H₁ hconn₁ hG₁ hr₁,
    not_isRegularOfDegree_centralEdgeJoin_of_connected H₂ hconn₂ hG₂ hr₂⟩

end NonRegularity

/-! ### 3. Isomorphism Rigidity of $C(G)$, $G \dot{\vee} K_2$, and $G \veebar K_2$ -/

section IsomorphismRigidity

private def edgeSetEquivOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.edgeSet ≃ H.edgeSet where
  toFun := fun ⟨s, hs⟩ ↦ ⟨Sym2.map e s, by
    induction s using Sym2.ind with
    | _ u v => simpa [SimpleGraph.mem_edgeSet, e.map_rel_iff] using hs⟩
  invFun := fun ⟨s, hs⟩ ↦ ⟨Sym2.map e.symm s, by
    induction s using Sym2.ind with
    | _ u v => simpa [SimpleGraph.mem_edgeSet, e.symm.map_rel_iff] using hs⟩
  left_inv := fun ⟨s, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map])
  right_inv := fun ⟨s, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map])

private lemma mem_sym2_map_iso_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) (s : Sym2 V) : e u ∈ Sym2.map e s ↔ u ∈ s := by
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨x, hx, h⟩
    exact (e.injective h) ▸ hx
  · intro hu
    exact ⟨u, hu, rfl⟩

private def isoCentralGraphOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : centralGraph G ≃g centralGraph H where
  toEquiv := Equiv.sumCongr e.toEquiv (edgeSetEquivOfIso e)
  map_rel_iff' := by
    rintro (u | s₁) (v | s₂)
    · simp [centralGraph_adj_inl_inl, e.injective.ne_iff, e.map_rel_iff]
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, centralGraph_adj_inl_inr,
        edgeSetEquivOfIso, Equiv.coe_fn_mk]
      exact mem_sym2_map_iso_iff e u s₂.1
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, centralGraph_adj_inr_inl,
        edgeSetEquivOfIso, Equiv.coe_fn_mk]
      exact mem_sym2_map_iso_iff e v s₁.1
    · simp

private def isoCentralVertexJoinOfIso {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) :
    centralVertexJoin G₁ G₂ ≃g centralVertexJoin H₁ H₂ where
  toEquiv := Equiv.sumCongr (isoCentralGraphOfIso e₁).toEquiv e₂.toEquiv
  map_rel_iff' := by
    rintro ((u | s) | x) ((v | t) | y)
    · simp [(isoCentralGraphOfIso e₁).map_rel_iff]
    · simp [(isoCentralGraphOfIso e₁).map_rel_iff]
    · simp [isoCentralGraphOfIso]
    · simp [(isoCentralGraphOfIso e₁).map_rel_iff]
    · simp [(isoCentralGraphOfIso e₁).map_rel_iff]
    · simp [isoCentralGraphOfIso]
    · simp [isoCentralGraphOfIso]
    · simp [isoCentralGraphOfIso]
    · simp [e₂.map_rel_iff]

private def isoCentralEdgeJoinOfIso {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) :
    centralEdgeJoin G₁ G₂ ≃g centralEdgeJoin H₁ H₂ where
  toEquiv := Equiv.sumCongr (isoCentralGraphOfIso e₁).toEquiv e₂.toEquiv
  map_rel_iff' := by
    rintro ((u | s) | x) ((v | t) | y)
    · simp [(isoCentralGraphOfIso e₁).map_rel_iff]
    · simp [(isoCentralGraphOfIso e₁).map_rel_iff]
    · simp [isoCentralGraphOfIso]
    · simp [(isoCentralGraphOfIso e₁).map_rel_iff]
    · simp [(isoCentralGraphOfIso e₁).map_rel_iff]
    · simp [isoCentralGraphOfIso]
    · simp [isoCentralGraphOfIso]
    · simp [isoCentralGraphOfIso]
    · simp [e₂.map_rel_iff]

private noncomputable def isoOfInjSubgraph {V W X Y : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {PG : SimpleGraph X} {PH : SimpleGraph Y}
    (ι₁ : V → X) (hι₁ : Function.Injective ι₁)
    (ι₂ : W → Y) (hι₂ : Function.Injective ι₂)
    (hG_adj : ∀ u v : V, PG.Adj (ι₁ u) (ι₁ v) ↔ u ≠ v ∧ ¬ G.Adj u v)
    (hH_adj : ∀ u v : W, PH.Adj (ι₂ u) (ι₂ v) ↔ u ≠ v ∧ ¬ H.Adj u v)
    (φ : PG ≃g PH)
    (hmap : ∀ v : V, ∃ w : W, φ (ι₁ v) = ι₂ w)
    (hinv : ∀ w : W, ∃ v : V, φ.symm (ι₂ w) = ι₁ v) :
    G ≃g H :=
  { toFun := fun v ↦ (hmap v).choose
    invFun := fun w ↦ (hinv w).choose
    left_inv := fun v ↦ by
      apply hι₁
      apply φ.injective
      have h1 : φ (ι₁ ((hinv (hmap v).choose).choose)) = ι₂ (hmap v).choose := by
        calc φ (ι₁ ((hinv (hmap v).choose).choose))
            = φ (φ.symm (ι₂ (hmap v).choose)) := congrArg φ (hinv (hmap v).choose).choose_spec.symm
          _ = ι₂ (hmap v).choose := φ.apply_symm_apply _
      exact h1.trans (hmap v).choose_spec.symm
    right_inv := fun w ↦ by
      apply hι₂
      apply φ.symm.injective
      have h1 : φ.symm (ι₂ ((hmap (hinv w).choose).choose)) = ι₁ (hinv w).choose := by
        calc φ.symm (ι₂ ((hmap (hinv w).choose).choose))
            = φ.symm (φ (ι₁ (hinv w).choose)) :=
              congrArg φ.symm (hmap (hinv w).choose).choose_spec.symm
          _ = ι₁ (hinv w).choose := φ.symm_apply_apply _
      exact h1.trans (hinv w).choose_spec.symm
    map_rel_iff' := fun {u v} ↦ by
      by_cases huv : u = v
      · subst huv
        simp
      · have he_ne : (hmap u).choose ≠ (hmap v).choose := fun heq ↦ huv <| by
          apply hι₁
          apply φ.injective
          rw [(hmap u).choose_spec, (hmap v).choose_spec, heq]
        have hiff : PG.Adj (ι₁ u) (ι₁ v) ↔ PH.Adj (ι₂ (hmap u).choose) (ι₂ (hmap v).choose) := by
          rw [← (hmap u).choose_spec, ← (hmap v).choose_spec]
          exact φ.map_rel_iff.symm
        rw [hG_adj, hH_adj] at hiff
        have hnot : (¬ G.Adj u v) ↔ (¬ H.Adj (hmap u).choose (hmap v).choose) :=
          ⟨fun hna ↦ (hiff.mp ⟨huv, hna⟩).2, fun hna ↦ (hiff.mpr ⟨he_ne, hna⟩).2⟩
        exact (not_iff_not.mp hnot).symm }

/-- Isomorphism rigidity for the central graph: for finite simple graphs `G` and `H` with
`|V| ≠ 3` and `|W| ≠ 3`, `centralGraph G ≃g centralGraph H` if and only if `G ≃g H`. -/
theorem nonempty_iso_centralGraph_iff {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hV : Fintype.card V ≠ 3) (hW : Fintype.card W ≠ 3) :
    Nonempty (centralGraph G ≃g centralGraph H) ↔ Nonempty (G ≃g H) := by
  classical
  refine ⟨fun ⟨φ⟩ ↦ ⟨?_⟩, fun ⟨e⟩ ↦ ⟨isoCentralGraphOfIso e⟩⟩
  have hmap : ∀ v : V, ∃ w : W, φ (.inl v) = .inl w := fun v ↦ by
    cases hφ : φ (.inl v) with
    | inl w => exact ⟨w, rfl⟩
    | inr f =>
      exfalso
      have hdeg := φ.degree_eq (.inl v)
      rw [hφ, degree_centralGraph_inl, degree_centralGraph_inr] at hdeg
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
      omega
  have hinv : ∀ w : W, ∃ v : V, φ.symm (.inl w) = .inl v := fun w ↦ by
    cases hφ : φ.symm (.inl w) with
    | inl v => exact ⟨v, rfl⟩
    | inr e =>
      exfalso
      have hdeg := φ.symm.degree_eq (.inl w)
      rw [hφ, degree_centralGraph_inl, degree_centralGraph_inr] at hdeg
      have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨w⟩
      omega
  exact isoOfInjSubgraph Sum.inl Sum.inl_injective Sum.inl Sum.inl_injective
    (centralGraph_adj_inl_inl G) (centralGraph_adj_inl_inl H) φ hmap hinv

/-- Isomorphism rigidity for the central vertex join with $K_2$: for `r`-regular graphs `G` and
`H` with `1 ≤ r`, `2 ≤ |V|`, and `2 ≤ |W|`, `centralVertexJoin G K₂ ≃g centralVertexJoin H K₂` if
and only if `G ≃g H`. -/
theorem nonempty_iso_centralVertexJoin_top_fin_two_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) (hH : H.IsRegularOfDegree r) (hr : 1 ≤ r)
    (hV : 2 ≤ Fintype.card V) (hW : 2 ≤ Fintype.card W) :
    Nonempty (centralVertexJoin G (⊤ : SimpleGraph (Fin 2)) ≃g
      centralVertexJoin H (⊤ : SimpleGraph (Fin 2))) ↔ Nonempty (G ≃g H) := by
  classical
  refine ⟨fun ⟨φ⟩ ↦ ⟨?_⟩,
    fun ⟨e⟩ ↦ ⟨isoCentralVertexJoinOfIso e (SimpleGraph.Iso.refl (G := (⊤ : SimpleGraph (Fin 2))))⟩⟩
  let K₂ : SimpleGraph (Fin 2) := ⊤
  have hmap : ∀ v : V, ∃ w : W, φ (.inl (.inl v)) = .inl (.inl w) := fun v ↦ by
    have hdeg_pos : 0 < (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree, hG.degree_eq v]; exact hr
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hdeg_pos
    have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    let e : G.edgeSet := ⟨s(v, u), G.mem_edgeSet.mpr hadj⟩
    have he_adj : (centralVertexJoin G K₂).Adj (.inl (.inl v)) (.inl (.inr e)) := by
      simp [e]
    have he_deg2 : (centralVertexJoin H K₂).degree (φ (.inl (.inr e))) = 2 := by
      rw [φ.degree_eq, degree_centralVertexJoin_inl_inr]
    have hφ_e : ∃ f : H.edgeSet, φ (.inl (.inr e)) = .inl (.inr f) := by
      rcases hfe : φ (.inl (.inr e)) with (w | f) | j
      · rw [hfe, degree_centralVertexJoin_inl_inl] at he_deg2
        simp only [Fintype.card_fin] at he_deg2; omega
      · exact ⟨f, rfl⟩
      · rw [hfe, degree_centralVertexJoin_inr] at he_deg2
        have htop_deg : K₂.degree j = 1 := SimpleGraph.IsRegularOfDegree.top.degree_eq j
        rw [htop_deg] at he_deg2; omega
    obtain ⟨f, hf⟩ := hφ_e
    have hφ_adj : (centralVertexJoin H K₂).Adj (φ (.inl (.inl v))) (.inl (.inr f)) :=
      hf ▸ φ.map_rel_iff.mpr he_adj
    rcases hv : φ (.inl (.inl v)) with (w | e') | j
    · exact ⟨w, rfl⟩
    · exfalso
      have hdeg := φ.degree_eq (.inl (.inl v))
      rw [hv, degree_centralVertexJoin_inl_inl, degree_centralVertexJoin_inl_inr] at hdeg
      simp only [Fintype.card_fin] at hdeg; omega
    · exfalso
      rw [hv] at hφ_adj
      exact centralVertexJoin_adj_inr_inl_inr H K₂ j f hφ_adj
  have hinv : ∀ w : W, ∃ v : V, φ.symm (.inl (.inl w)) = .inl (.inl v) := fun w ↦ by
    have hdeg_pos : 0 < (H.neighborFinset w).card := by
      rw [H.card_neighborFinset_eq_degree, hH.degree_eq w]; exact hr
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hdeg_pos
    have hadj : H.Adj w u := (H.mem_neighborFinset w u).mp hu
    let f : H.edgeSet := ⟨s(w, u), H.mem_edgeSet.mpr hadj⟩
    have hf_adj : (centralVertexJoin H K₂).Adj (.inl (.inl w)) (.inl (.inr f)) := by
      simp [f]
    have hf_deg2 : (centralVertexJoin G K₂).degree (φ.symm (.inl (.inr f))) = 2 := by
      rw [φ.symm.degree_eq, degree_centralVertexJoin_inl_inr]
    have hφ_f : ∃ e : G.edgeSet, φ.symm (.inl (.inr f)) = .inl (.inr e) := by
      rcases hfe : φ.symm (.inl (.inr f)) with (v | e) | j
      · rw [hfe, degree_centralVertexJoin_inl_inl] at hf_deg2
        simp only [Fintype.card_fin] at hf_deg2; omega
      · exact ⟨e, rfl⟩
      · rw [hfe, degree_centralVertexJoin_inr] at hf_deg2
        have htop_deg : K₂.degree j = 1 := SimpleGraph.IsRegularOfDegree.top.degree_eq j
        rw [htop_deg] at hf_deg2; omega
    obtain ⟨e, he⟩ := hφ_f
    have hφ_adj : (centralVertexJoin G K₂).Adj (φ.symm (.inl (.inl w))) (.inl (.inr e)) :=
      he ▸ φ.symm.map_rel_iff.mpr hf_adj
    rcases hw : φ.symm (.inl (.inl w)) with (v | f') | j
    · exact ⟨v, rfl⟩
    · exfalso
      have hdeg := φ.symm.degree_eq (.inl (.inl w))
      rw [hw, degree_centralVertexJoin_inl_inl, degree_centralVertexJoin_inl_inr] at hdeg
      simp only [Fintype.card_fin] at hdeg; omega
    · exfalso
      rw [hw] at hφ_adj
      exact centralVertexJoin_adj_inr_inl_inr G K₂ j e hφ_adj
  exact isoOfInjSubgraph (Sum.inl ∘ Sum.inl) (Sum.inl_injective.comp Sum.inl_injective)
    (Sum.inl ∘ Sum.inl) (Sum.inl_injective.comp Sum.inl_injective)
    (centralGraph_adj_inl_inl G) (centralGraph_adj_inl_inl H) φ hmap hinv

/-- Isomorphism rigidity for the central edge join with $K_2$: for `r`-regular graphs `G` and `H`
with `2 ≤ r`, `6 ≤ |V|`, and `6 ≤ |W|`, `centralEdgeJoin G K₂ ≃g centralEdgeJoin H K₂` if and
only if `G ≃g H`. -/
theorem nonempty_iso_centralEdgeJoin_top_fin_two_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) (hH : H.IsRegularOfDegree r) (hr : 2 ≤ r)
    (hV : 6 ≤ Fintype.card V) (hW : 6 ≤ Fintype.card W) :
    Nonempty (centralEdgeJoin G (⊤ : SimpleGraph (Fin 2)) ≃g
      centralEdgeJoin H (⊤ : SimpleGraph (Fin 2))) ↔ Nonempty (G ≃g H) := by
  classical
  refine ⟨fun ⟨φ⟩ ↦ ⟨?_⟩,
    fun ⟨e⟩ ↦ ⟨isoCentralEdgeJoinOfIso e (SimpleGraph.Iso.refl (G := (⊤ : SimpleGraph (Fin 2))))⟩⟩
  let K₂ : SimpleGraph (Fin 2) := ⊤
  have hcard_tot : Fintype.card ((V ⊕ G.edgeSet) ⊕ Fin 2) =
      Fintype.card ((W ⊕ H.edgeSet) ⊕ Fin 2) := Fintype.card_congr φ.toEquiv
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, G.card_edgeSet, H.card_edgeSet] at hcard_tot
  have h2mG := two_mul_card_edgeFinset_of_isRegularOfDegree hG
  have h2mH := two_mul_card_edgeFinset_of_isRegularOfDegree hH
  have hmul : (2 + r) * Fintype.card V = (2 + r) * Fintype.card W := by nlinarith
  have hcardVW : Fintype.card V = Fintype.card W := Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have hmG : Fintype.card V ≤ G.edgeFinset.card := by nlinarith
  have hmH : Fintype.card W ≤ H.edgeFinset.card := by nlinarith
  have hmap : ∀ v : V, ∃ w : W, φ (.inl (.inl v)) = .inl (.inl w) := fun v ↦ by
    have hdeg := φ.degree_eq (.inl (.inl v))
    rcases hv : φ (.inl (.inl v)) with (w | f) | j
    · exact ⟨w, rfl⟩
    · exfalso
      rw [hv, degree_centralEdgeJoin_inl_inl, degree_centralEdgeJoin_inl_inr] at hdeg
      simp only [Fintype.card_fin] at hdeg; omega
    · exfalso
      rw [hv, degree_centralEdgeJoin_inl_inl, degree_centralEdgeJoin_inr] at hdeg
      have htop_deg : K₂.degree j = 1 := SimpleGraph.IsRegularOfDegree.top.degree_eq j
      rw [htop_deg] at hdeg; omega
  have hinv : ∀ w : W, ∃ v : V, φ.symm (.inl (.inl w)) = .inl (.inl v) := fun w ↦ by
    have hdeg := φ.symm.degree_eq (.inl (.inl w))
    rcases hw : φ.symm (.inl (.inl w)) with (v | e) | j
    · exact ⟨v, rfl⟩
    · exfalso
      rw [hw, degree_centralEdgeJoin_inl_inl, degree_centralEdgeJoin_inl_inr] at hdeg
      simp only [Fintype.card_fin] at hdeg; omega
    · exfalso
      rw [hw, degree_centralEdgeJoin_inl_inl, degree_centralEdgeJoin_inr] at hdeg
      have htop_deg : K₂.degree j = 1 := SimpleGraph.IsRegularOfDegree.top.degree_eq j
      rw [htop_deg] at hdeg; omega
  exact isoOfInjSubgraph (Sum.inl ∘ Sum.inl) (Sum.inl_injective.comp Sum.inl_injective)
    (Sum.inl ∘ Sum.inl) (Sum.inl_injective.comp Sum.inl_injective)
    (centralGraph_adj_inl_inl G) (centralGraph_adj_inl_inl H) φ hmap hinv

end IsomorphismRigidity

/-! ### 4. Van Dam–Haemers Regular Cospectral Pair from Figures 1–2 -/

section VanDamHaemersTen

/-- The 10-vertex 4-regular graph $G$ from the Van Dam–Haemers cospectral pair (2003), extracted
from Figures 1–2 (`pict1000.jpg`, `pict102.jpg`, and `pict101.jpg`) with vertices `0..9 : Fin 10`
indexed clockwise from the top-left vertex of the decagon. -/
def vanDamHaemersTenG : SimpleGraph (Fin 10) where
  Adj u v :=
    (min u v, max u v) ∈
      ({(0, 1), (0, 2), (0, 8), (0, 9), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 5),
        (3, 6), (4, 5), (4, 7), (5, 6), (5, 7), (6, 8), (6, 9), (7, 8), (7, 9), (8, 9)} :
        Finset (Fin 10 × Fin 10))
  symm := ⟨fun _ _ h ↦ by simpa only [min_comm, max_comm] using h⟩
  loopless := ⟨fun u hu ↦ by rw [min_self, max_self] at hu; revert u hu; decide⟩

/-- Definitional expansion of `vanDamHaemersTenG`. -/
theorem vanDamHaemersTenG_def :
    vanDamHaemersTenG =
      { Adj := fun u v ↦
          (min u v, max u v) ∈
            ({(0, 1), (0, 2), (0, 8), (0, 9), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 5),
              (3, 6), (4, 5), (4, 7), (5, 6), (5, 7), (6, 8), (6, 9), (7, 8), (7, 9), (8, 9)} :
              Finset (Fin 10 × Fin 10))
        symm := vanDamHaemersTenG.symm, loopless := vanDamHaemersTenG.loopless } := rfl

/-- Adjacency characterization in `vanDamHaemersTenG`. -/
@[simp, grind =]
theorem vanDamHaemersTenG_adj (u v : Fin 10) :
    vanDamHaemersTenG.Adj u v ↔
      (min u v, max u v) ∈
        ({(0, 1), (0, 2), (0, 8), (0, 9), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 5),
          (3, 6), (4, 5), (4, 7), (5, 6), (5, 7), (6, 8), (6, 9), (7, 8), (7, 9), (8, 9)} :
          Finset (Fin 10 × Fin 10)) := Iff.rfl

instance instDecidableRelVanDamHaemersTenGAdj : DecidableRel vanDamHaemersTenG.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((min u v, max u v) ∈
    ({(0, 1), (0, 2), (0, 8), (0, 9), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 5),
      (3, 6), (4, 5), (4, 7), (5, 6), (5, 7), (6, 8), (6, 9), (7, 8), (7, 9), (8, 9)} :
      Finset (Fin 10 × Fin 10))))

/-- The 10-vertex 4-regular cospectral mate $H$ from the Van Dam–Haemers pair (2003), extracted
from Figure 2 (`pict104.jpg`, matching `pict1001.jpg` under the $180^\circ$ rotation
$v \mapsto v + 5 \pmod{10}$) with vertices `0..9 : Fin 10` in the same clockwise decagon frame. -/
def vanDamHaemersTenH : SimpleGraph (Fin 10) where
  Adj u v :=
    (min u v, max u v) ∈
      ({(0, 1), (0, 2), (0, 8), (0, 9), (1, 2), (1, 4), (1, 7), (2, 3), (2, 4), (3, 4),
        (3, 5), (3, 9), (4, 5), (5, 6), (5, 7), (6, 7), (6, 8), (6, 9), (7, 8), (8, 9)} :
        Finset (Fin 10 × Fin 10))
  symm := ⟨fun _ _ h ↦ by simpa only [min_comm, max_comm] using h⟩
  loopless := ⟨fun u hu ↦ by rw [min_self, max_self] at hu; revert u hu; decide⟩

/-- Definitional expansion of `vanDamHaemersTenH`. -/
theorem vanDamHaemersTenH_def :
    vanDamHaemersTenH =
      { Adj := fun u v ↦
          (min u v, max u v) ∈
            ({(0, 1), (0, 2), (0, 8), (0, 9), (1, 2), (1, 4), (1, 7), (2, 3), (2, 4), (3, 4),
              (3, 5), (3, 9), (4, 5), (5, 6), (5, 7), (6, 7), (6, 8), (6, 9), (7, 8), (8, 9)} :
              Finset (Fin 10 × Fin 10))
        symm := vanDamHaemersTenH.symm, loopless := vanDamHaemersTenH.loopless } := rfl

/-- Adjacency characterization in `vanDamHaemersTenH`. -/
@[simp, grind =]
theorem vanDamHaemersTenH_adj (u v : Fin 10) :
    vanDamHaemersTenH.Adj u v ↔
      (min u v, max u v) ∈
        ({(0, 1), (0, 2), (0, 8), (0, 9), (1, 2), (1, 4), (1, 7), (2, 3), (2, 4), (3, 4),
          (3, 5), (3, 9), (4, 5), (5, 6), (5, 7), (6, 7), (6, 8), (6, 9), (7, 8), (8, 9)} :
          Finset (Fin 10 × Fin 10)) := Iff.rfl

instance instDecidableRelVanDamHaemersTenHAdj : DecidableRel vanDamHaemersTenH.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((min u v, max u v) ∈
    ({(0, 1), (0, 2), (0, 8), (0, 9), (1, 2), (1, 4), (1, 7), (2, 3), (2, 4), (3, 4),
      (3, 5), (3, 9), (4, 5), (5, 6), (5, 7), (6, 7), (6, 8), (6, 9), (7, 8), (8, 9)} :
      Finset (Fin 10 × Fin 10))))

/-- `vanDamHaemersTenG` is connected. -/
theorem connected_vanDamHaemersTenG : vanDamHaemersTenG.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v ↦ ?_⟩
  have h01 : vanDamHaemersTenG.Reachable 0 1 := SimpleGraph.Adj.reachable (by decide)
  have h02 : vanDamHaemersTenG.Reachable 0 2 := SimpleGraph.Adj.reachable (by decide)
  have h13 : vanDamHaemersTenG.Reachable 1 3 := SimpleGraph.Adj.reachable (by decide)
  have h14 : vanDamHaemersTenG.Reachable 1 4 := SimpleGraph.Adj.reachable (by decide)
  have h35 : vanDamHaemersTenG.Reachable 3 5 := SimpleGraph.Adj.reachable (by decide)
  have h36 : vanDamHaemersTenG.Reachable 3 6 := SimpleGraph.Adj.reachable (by decide)
  have h47 : vanDamHaemersTenG.Reachable 4 7 := SimpleGraph.Adj.reachable (by decide)
  have h08 : vanDamHaemersTenG.Reachable 0 8 := SimpleGraph.Adj.reachable (by decide)
  have h09 : vanDamHaemersTenG.Reachable 0 9 := SimpleGraph.Adj.reachable (by decide)
  fin_cases v
  · exact SimpleGraph.Reachable.rfl
  · exact h01
  · exact h02
  · exact h01.trans h13
  · exact h01.trans h14
  · exact (h01.trans h13).trans h35
  · exact (h01.trans h13).trans h36
  · exact (h01.trans h14).trans h47
  · exact h08
  · exact h09

/-- `vanDamHaemersTenH` is connected. -/
theorem connected_vanDamHaemersTenH : vanDamHaemersTenH.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v ↦ ?_⟩
  have h01 : vanDamHaemersTenH.Reachable 0 1 := SimpleGraph.Adj.reachable (by decide)
  have h02 : vanDamHaemersTenH.Reachable 0 2 := SimpleGraph.Adj.reachable (by decide)
  have h23 : vanDamHaemersTenH.Reachable 2 3 := SimpleGraph.Adj.reachable (by decide)
  have h14 : vanDamHaemersTenH.Reachable 1 4 := SimpleGraph.Adj.reachable (by decide)
  have h35 : vanDamHaemersTenH.Reachable 3 5 := SimpleGraph.Adj.reachable (by decide)
  have h96 : vanDamHaemersTenH.Reachable 9 6 := SimpleGraph.Adj.reachable (by decide)
  have h17 : vanDamHaemersTenH.Reachable 1 7 := SimpleGraph.Adj.reachable (by decide)
  have h08 : vanDamHaemersTenH.Reachable 0 8 := SimpleGraph.Adj.reachable (by decide)
  have h09 : vanDamHaemersTenH.Reachable 0 9 := SimpleGraph.Adj.reachable (by decide)
  fin_cases v
  · exact SimpleGraph.Reachable.rfl
  · exact h01
  · exact h02
  · exact h02.trans h23
  · exact h01.trans h14
  · exact (h02.trans h23).trans h35
  · exact h09.trans h96
  · exact h01.trans h17
  · exact h08
  · exact h09

/-- `vanDamHaemersTenG` is `4`-regular. -/
theorem isRegularOfDegree_vanDamHaemersTenG : vanDamHaemersTenG.IsRegularOfDegree 4 := by
  intro v
  rw [← vanDamHaemersTenG.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  revert v
  decide

/-- `vanDamHaemersTenH` is `4`-regular. -/
theorem isRegularOfDegree_vanDamHaemersTenH : vanDamHaemersTenH.IsRegularOfDegree 4 := by
  intro v
  rw [← vanDamHaemersTenH.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  revert v
  decide

/-- `vanDamHaemersTenG` has `20` edges. -/
theorem card_edgeFinset_vanDamHaemersTenG : vanDamHaemersTenG.edgeFinset.card = 20 := by
  have h2m := two_mul_card_edgeFinset_of_isRegularOfDegree isRegularOfDegree_vanDamHaemersTenG
  simp only [Fintype.card_fin] at h2m
  omega

/-- `vanDamHaemersTenH` has `20` edges. -/
theorem card_edgeFinset_vanDamHaemersTenH : vanDamHaemersTenH.edgeFinset.card = 20 := by
  have h2m := two_mul_card_edgeFinset_of_isRegularOfDegree isRegularOfDegree_vanDamHaemersTenH
  simp only [Fintype.card_fin] at h2m
  omega

private def gmSwitchInt : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j ↦
    if i ∈ ({1, 4, 6, 9} : Finset (Fin 10)) ∧ j ∈ ({1, 4, 6, 9} : Finset (Fin 10)) then
      if (i, j) ∈ ({(1, 6), (6, 1), (4, 9), (9, 4)} : Finset (Fin 10 × Fin 10)) then -1 else 1
    else if i = j then 2 else 0

/-- `vanDamHaemersTenG` and `vanDamHaemersTenH` are adjacency-cospectral via Godsil–McKay
switching on $\{1, 4, 6, 9\}$ composed with $(1\,6)(4\,9)$. -/
theorem areCospectral_vanDamHaemersTenG_vanDamHaemersTenH :
    vanDamHaemersTenG.AreCospectral vanDamHaemersTenH := by
  rw [SimpleGraph.areCospectral_def]
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  let T : Matrix (Fin 10) (Fin 10) ℝ := gmSwitchInt.map f
  let Tinv : Matrix (Fin 10) (Fin 10) ℝ := (1 / 4 : ℝ) • Tᵀ
  have hTT_int : gmSwitchInt * gmSwitchIntᵀ = (4 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) := by
    ext i j
    revert i j
    decide
  have hT_T_int : gmSwitchIntᵀ * gmSwitchInt = (4 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) := by
    ext i j
    revert i j
    decide
  have hTA_int : gmSwitchInt * vanDamHaemersTenG.adjMatrix ℤ =
      vanDamHaemersTenH.adjMatrix ℤ * gmSwitchInt := by
    ext i j
    revert i j
    decide
  have hTT : T * Tᵀ = (4 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) := by
    have h := congrArg (Matrix.map · f) hTT_int
    rw [Matrix.map_mul] at h
    change T * Tᵀ = _ at h
    refine h.trans ?_
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> norm_num [f]
  have hT_T : Tᵀ * T = (4 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ) := by
    have h := congrArg (Matrix.map · f) hT_T_int
    rw [Matrix.map_mul] at h
    change Tᵀ * T = _ at h
    refine h.trans ?_
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> norm_num [f]
  have hTTinv : T * Tinv = 1 := by
    dsimp [Tinv]
    rw [Matrix.mul_smul, hTT, smul_smul]
    norm_num
  have hTinvT : Tinv * T = 1 := by
    dsimp [Tinv]
    rw [Matrix.smul_mul, hT_T, smul_smul]
    norm_num
  have hG_map : (vanDamHaemersTenG.adjMatrix ℤ).map f = vanDamHaemersTenG.adjMatrix ℝ := by
    ext i j
    simp [f, SimpleGraph.adjMatrix_apply]
  have hH_map : (vanDamHaemersTenH.adjMatrix ℤ).map f = vanDamHaemersTenH.adjMatrix ℝ := by
    ext i j
    simp [f, SimpleGraph.adjMatrix_apply]
  have hTA : T * vanDamHaemersTenG.adjMatrix ℝ = vanDamHaemersTenH.adjMatrix ℝ * T := by
    have h := congrArg (Matrix.map · f) hTA_int
    simpa [T, hG_map, hH_map, Matrix.map_mul] using h
  have hconj : vanDamHaemersTenH.adjMatrix ℝ = (T * vanDamHaemersTenG.adjMatrix ℝ) * Tinv := by
    calc vanDamHaemersTenH.adjMatrix ℝ
        = vanDamHaemersTenH.adjMatrix ℝ * (T * Tinv) := by rw [hTTinv, Matrix.mul_one]
      _ = (vanDamHaemersTenH.adjMatrix ℝ * T) * Tinv := by rw [Matrix.mul_assoc]
      _ = (T * vanDamHaemersTenG.adjMatrix ℝ) * Tinv := by rw [← hTA]
  rw [hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hTinvT, Matrix.one_mul]

/-- `vanDamHaemersTenG` and `vanDamHaemersTenH` are $\mathcal{L}$-cospectral. -/
theorem areNormLapCospectral_vanDamHaemersTenG_vanDamHaemersTenH :
    AreNormLapCospectral vanDamHaemersTenG vanDamHaemersTenH :=
  areNormLapCospectral_of_areCospectral_of_isRegularOfDegree
    isRegularOfDegree_vanDamHaemersTenG isRegularOfDegree_vanDamHaemersTenH
    areCospectral_vanDamHaemersTenG_vanDamHaemersTenH

/-- `vanDamHaemersTenG` and `vanDamHaemersTenH` are not isomorphic (`1` and `2` share `3` common
neighbors `{0, 3, 4}` in `vanDamHaemersTenG`, whereas every distinct pair in `vanDamHaemersTenH`
has at most `2` common neighbors). -/
theorem isEmpty_iso_vanDamHaemersTenG_vanDamHaemersTenH :
    IsEmpty (vanDamHaemersTenG ≃g vanDamHaemersTenH) := by
  refine ⟨fun φ ↦ ?_⟩
  have hG3 : (Finset.univ.filter (fun z : Fin 10 ↦
      vanDamHaemersTenG.Adj 1 z ∧ vanDamHaemersTenG.Adj 2 z)).card = 3 := by decide
  have hH2 : ∀ u v : Fin 10, u ≠ v → (Finset.univ.filter (fun z : Fin 10 ↦
      vanDamHaemersTenH.Adj u z ∧ vanDamHaemersTenH.Adj v z)).card ≤ 2 := by decide
  have hle : (Finset.univ.filter (fun z : Fin 10 ↦
        vanDamHaemersTenG.Adj 1 z ∧ vanDamHaemersTenG.Adj 2 z)).card ≤
      (Finset.univ.filter (fun z : Fin 10 ↦
        vanDamHaemersTenH.Adj (φ 1) z ∧ vanDamHaemersTenH.Adj (φ 2) z)).card := by
    refine Finset.card_le_card_of_injOn φ ?_ (fun _ _ _ _ h ↦ φ.injective h)
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨φ.map_rel_iff.mpr hz.1, φ.map_rel_iff.mpr hz.2⟩
  have hne : φ 1 ≠ φ 2 := φ.injective.ne (by decide)
  have h2 := hH2 (φ 1) (φ 2) hne
  omega

/-- The Figure 1 central graphs $C(G)$ and $C(H)$ are connected, non-regular, non-isomorphic,
$\mathcal{L}$-cospectral graphs. -/
theorem vanDamHaemersTen_centralGraph_witness :
    (centralGraph vanDamHaemersTenG).Connected ∧
      (centralGraph vanDamHaemersTenH).Connected ∧
      (∀ d : ℕ, ¬ (centralGraph vanDamHaemersTenG).IsRegularOfDegree d) ∧
      (∀ d : ℕ, ¬ (centralGraph vanDamHaemersTenH).IsRegularOfDegree d) ∧
      IsEmpty (centralGraph vanDamHaemersTenG ≃g centralGraph vanDamHaemersTenH) ∧
      AreNormLapCospectral (centralGraph vanDamHaemersTenG) (centralGraph vanDamHaemersTenH) := by
  have hcard10 : Fintype.card (Fin 10) = 10 := Fintype.card_fin 10
  have hEG : 0 < vanDamHaemersTenG.edgeFinset.card := by
    rw [card_edgeFinset_vanDamHaemersTenG]; omega
  have hEH : 0 < vanDamHaemersTenH.edgeFinset.card := by
    rw [card_edgeFinset_vanDamHaemersTenH]; omega
  have hne3 : Fintype.card (Fin 10) ≠ 3 := by omega
  have hniso : IsEmpty (centralGraph vanDamHaemersTenG ≃g centralGraph vanDamHaemersTenH) := by
    rw [← not_nonempty_iff, nonempty_iso_centralGraph_iff _ _ hne3 hne3, not_nonempty_iff]
    exact isEmpty_iso_vanDamHaemersTenG_vanDamHaemersTenH
  exact ⟨connected_centralGraph vanDamHaemersTenG (by omega),
    connected_centralGraph vanDamHaemersTenH (by omega),
    not_isRegularOfDegree_centralGraph vanDamHaemersTenG hEG hne3,
    not_isRegularOfDegree_centralGraph vanDamHaemersTenH hEH hne3,
    hniso,
    areNormLapCospectral_vanDamHaemersTenG_vanDamHaemersTenH.centralGraph
      isRegularOfDegree_vanDamHaemersTenG isRegularOfDegree_vanDamHaemersTenH (by omega)⟩

/-- The Example 5.1 and Figure 2 central vertex joins $G \dot{\vee} K_2$ and $H \dot{\vee} K_2$
are connected, non-regular, non-isomorphic, $\mathcal{L}$-cospectral graphs. -/
theorem vanDamHaemersTen_centralVertexJoin_witness :
    (centralVertexJoin vanDamHaemersTenG (⊤ : SimpleGraph (Fin 2))).Connected ∧
      (centralVertexJoin vanDamHaemersTenH (⊤ : SimpleGraph (Fin 2))).Connected ∧
      (∀ d : ℕ,
        ¬ (centralVertexJoin vanDamHaemersTenG (⊤ : SimpleGraph (Fin 2))).IsRegularOfDegree d) ∧
      (∀ d : ℕ,
        ¬ (centralVertexJoin vanDamHaemersTenH (⊤ : SimpleGraph (Fin 2))).IsRegularOfDegree d) ∧
      IsEmpty (centralVertexJoin vanDamHaemersTenG (⊤ : SimpleGraph (Fin 2)) ≃g
        centralVertexJoin vanDamHaemersTenH (⊤ : SimpleGraph (Fin 2))) ∧
      AreNormLapCospectral (centralVertexJoin vanDamHaemersTenG (⊤ : SimpleGraph (Fin 2)))
        (centralVertexJoin vanDamHaemersTenH (⊤ : SimpleGraph (Fin 2))) := by
  have hcard10 : Fintype.card (Fin 10) = 10 := Fintype.card_fin 10
  have hcos := areNormLapCospectral_and_not_regular_centralVertexJoin
    isRegularOfDegree_vanDamHaemersTenG isRegularOfDegree_vanDamHaemersTenH
    areNormLapCospectral_vanDamHaemersTenG_vanDamHaemersTenH (by omega)
    (SimpleGraph.IsRegularOfDegree.top (V := Fin 2))
    (SimpleGraph.IsRegularOfDegree.top (V := Fin 2))
    (AreNormLapCospectral.refl _) (by decide)
  have hniso : IsEmpty (centralVertexJoin vanDamHaemersTenG (⊤ : SimpleGraph (Fin 2)) ≃g
      centralVertexJoin vanDamHaemersTenH (⊤ : SimpleGraph (Fin 2))) := by
    rw [← not_nonempty_iff,
      nonempty_iso_centralVertexJoin_top_fin_two_iff isRegularOfDegree_vanDamHaemersTenG
        isRegularOfDegree_vanDamHaemersTenH (by omega) (by omega) (by omega),
      not_nonempty_iff]
    exact isEmpty_iso_vanDamHaemersTenG_vanDamHaemersTenH
  exact ⟨connected_centralVertexJoin _ _, connected_centralVertexJoin _ _,
    hcos.2.1, hcos.2.2, hniso, hcos.1⟩

/-- The Theorem 5.1 companion central edge joins $G \veebar K_2$ and $H \veebar K_2$ are
connected, non-regular, non-isomorphic, $\mathcal{L}$-cospectral graphs. -/
theorem vanDamHaemersTen_centralEdgeJoin_witness :
    (centralEdgeJoin vanDamHaemersTenG (⊤ : SimpleGraph (Fin 2))).Connected ∧
      (centralEdgeJoin vanDamHaemersTenH (⊤ : SimpleGraph (Fin 2))).Connected ∧
      (∀ d : ℕ,
        ¬ (centralEdgeJoin vanDamHaemersTenG (⊤ : SimpleGraph (Fin 2))).IsRegularOfDegree d) ∧
      (∀ d : ℕ,
        ¬ (centralEdgeJoin vanDamHaemersTenH (⊤ : SimpleGraph (Fin 2))).IsRegularOfDegree d) ∧
      IsEmpty (centralEdgeJoin vanDamHaemersTenG (⊤ : SimpleGraph (Fin 2)) ≃g
        centralEdgeJoin vanDamHaemersTenH (⊤ : SimpleGraph (Fin 2))) ∧
      AreNormLapCospectral (centralEdgeJoin vanDamHaemersTenG (⊤ : SimpleGraph (Fin 2)))
        (centralEdgeJoin vanDamHaemersTenH (⊤ : SimpleGraph (Fin 2))) := by
  have hEG : 0 < vanDamHaemersTenG.edgeFinset.card := by
    rw [card_edgeFinset_vanDamHaemersTenG]; omega
  have hEH : 0 < vanDamHaemersTenH.edgeFinset.card := by
    rw [card_edgeFinset_vanDamHaemersTenH]; omega
  have hcard10 : Fintype.card (Fin 10) = 10 := Fintype.card_fin 10
  have hcos := areNormLapCospectral_and_not_regular_centralEdgeJoin
    isRegularOfDegree_vanDamHaemersTenG isRegularOfDegree_vanDamHaemersTenH
    areNormLapCospectral_vanDamHaemersTenG_vanDamHaemersTenH (by omega)
    (SimpleGraph.IsRegularOfDegree.top (V := Fin 2))
    (SimpleGraph.IsRegularOfDegree.top (V := Fin 2))
    (AreNormLapCospectral.refl _)
  have hniso : IsEmpty (centralEdgeJoin vanDamHaemersTenG (⊤ : SimpleGraph (Fin 2)) ≃g
      centralEdgeJoin vanDamHaemersTenH (⊤ : SimpleGraph (Fin 2))) := by
    rw [← not_nonempty_iff,
      nonempty_iso_centralEdgeJoin_top_fin_two_iff isRegularOfDegree_vanDamHaemersTenG
        isRegularOfDegree_vanDamHaemersTenH (by omega) (by omega) (by omega),
      not_nonempty_iff]
    exact isEmpty_iso_vanDamHaemersTenG_vanDamHaemersTenH
  exact ⟨connected_centralEdgeJoin_of_edgeFinset_pos _ _ hEG,
    connected_centralEdgeJoin_of_edgeFinset_pos _ _ hEH,
    hcos.2.1, hcos.2.2, hniso, hcos.1⟩

end VanDamHaemersTen

end Papers.arxiv_2105_05368
