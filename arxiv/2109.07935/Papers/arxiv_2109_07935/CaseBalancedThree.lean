module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vojtěch Dvořák, Harry Metrebian, "A new upper bound for the Ramsey number of fans",
arXiv:2109.07935 (v1), https://arxiv.org/abs/2109.07935 (DOI:
https://doi.org/10.1016/j.ejc.2022.103680). Original paper copyright (c) 2021-2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode and Section 5
thereof). Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2109_07935.Coverability

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Balanced Degrees with a Big 3-Coverable Clique

This module formalizes Subsection 4.4 ($d < \frac{8}{3}n + 6$ with a $3$-coverable big clique) of
Dvořák and Metrebian, *A new upper bound for the Ramsey number of fans* (`arXiv:2109.07935v1`).

Under the balanced degree bound $3 d < 8 n + 18$ on a graph $G$ of order
$\lfloor \frac{31}{6}n + 15 \rfloor$ containing neither $F_n$ nor $\overline{F_n}$, every vertex has
both degree and non-degree at least $\frac{5}{2}n + \frac{15}{2}$. Given a $3$-coverable clique $A$
with $6 |A| \ge 7 n + 30$ and a greedy $3$-covering sequence $(v_0, v_1, v_2)$, we establish:

1. Cardinality bounds on $C(v_0, A)$, $C(v_1, A)$, and
   $C(v_2, A) \setminus (C(v_0, A) \cup C(v_1, A))$ (`claim_fivesix`).
2. The combined witness-set lower bound $9(|S(v_0, A)| + |S(v_1, A)|) > 16 n + 144$
   (`claim_s1new`).
3. Existence of a clique $T \subseteq N_{G^c}(v_2) \setminus (S(v_0, A) \cup S(v_1, A))$ with
   $2 |T| > n + 10 + 2 |N_{G^c}(T) \cap (S(v_0, A) \cup S(v_1, A))|$ (`claim_Texistsagain`).
4. Existence and universal bounds for every largest removal complement clique
   `C` (`IsRemovalIndepSet G (S(v_0, A)) (S(v_1, A)) |N_T| C`) and every maximum complement
   clique `Cmax ⊆ S(v_0, A) ∪ S(v_1, A)`, satisfying
   $|S(v_0, A)| + |S(v_1, A)| + 2 |T| \le |C| + |N_T| + 2 n + 6$ with bounded erasures from
   both witness sets (`claim_Cislargeagain`).
5. Contradiction by assembling a copy of $F_n$ in $G^c$ centered in $C \cap S(v_0, A)$ or
   $C \cap S(v_1, A)$, yielding monochromatic fan containment whenever a monochromatic big
   $3$-coverable clique exists (`case_balanced_three_coverable`).

## Main declarations

- `Papers.arxiv_2109_07935.claim_fivesix`
- `Papers.arxiv_2109_07935.claim_s1new`
- `Papers.arxiv_2109_07935.claim_Texistsagain`
- `Papers.arxiv_2109_07935.claim_Cislargeagain`
- `Papers.arxiv_2109_07935.case_balanced_three_coverable`

## Source correspondence

Corresponds to `septemberv1.tex` (`arXiv:2109.07935v1`), Subsection 4.4 (lines 392–498):
- Claim 4.6 (`septemberv1.tex:404-416`): `Papers.arxiv_2109_07935.claim_fivesix`.
- Claim 4.7 (`septemberv1.tex:424-434`): `Papers.arxiv_2109_07935.claim_s1new`.
- Claim 4.8 (`septemberv1.tex:438-442`): `Papers.arxiv_2109_07935.claim_Texistsagain`.
- Claim 4.9 (`septemberv1.tex:451-457`): `Papers.arxiv_2109_07935.claim_Cislargeagain`.
- Subsection 4.4 conclusion (`septemberv1.tex:392-498`):
  `Papers.arxiv_2109_07935.case_balanced_three_coverable`.
-/

@[expose] public section

namespace Papers.arxiv_2109_07935

open Finset SimpleGraph

/-! ### 1. Degree, Greedy 3-Covering, and Matching Helpers -/

section Helpers

variable {V : Type*}

private lemma degree_two_mul_ge [Fintype V] {G : SimpleGraph V} {n d : ℕ}
    (hV : Fintype.card V = 31 * n / 6 + 15)
    (hd_ub : ∀ v : V, (G.neighborsIn Finset.univ {v}).card ≤ d ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd : 3 * d < 8 * n + 18) (v : V) :
    5 * n + 15 ≤ 2 * (G.neighborsIn Finset.univ {v}).card ∧
      5 * n + 15 ≤ 2 * (Gᶜ.neighborsIn Finset.univ {v}).card := by
  have hsum := card_neighborsIn_add_compl G v
  have hub := hd_ub v
  omega

private lemma fanWitnessS_two_mul_ge [Fintype V] {G : SimpleGraph V} {n d : ℕ} {A : Finset V}
    (hV : Fintype.card V = 31 * n / 6 + 15) (hNoG : ¬ friendshipGraph n ⊑ G)
    (hd_ub : ∀ v : V, (G.neighborsIn Finset.univ {v}).card ≤ d ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd : 3 * d < 8 * n + 18) (hAcq : G.IsClique (A : Set V)) {v : V} (hvA : v ∈ A) :
    2 * n < (G.neighborsIn Finset.univ {v}).card ∧
      2 * (fanWitnessC G n A v).card + n + 15 ≤ 2 * (fanWitnessS G n A v).card := by
  have hdeg2 := (degree_two_mul_ge hV hd_ub hd v).1
  have hdeg : 2 * n < (G.neighborsIn Finset.univ {v}).card := by omega
  have hS := fanWitnessS_card_ge hNoG hAcq hvA hdeg
  exact ⟨hdeg, by omega⟩

private lemma fin3_greedy_cover_props [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    {A : Finset V} {vs : Fin 3 → V} (hvs : IsGreedyCoveringSeq G n A 3 vs) :
    (∀ i : Fin 3, vs i ∈ A) ∧
      fanWitnessC G n A (vs 0) ∪ fanWitnessC G n A (vs 1) ∪ fanWitnessC G n A (vs 2) = A ∧
      (fanWitnessC G n A (vs 2) \ fanWitnessC G n A (vs 0)).card ≤
        (fanWitnessC G n A (vs 1) \ fanWitnessC G n A (vs 0)).card ∧
      A.card ≤ 3 * (fanWitnessC G n A (vs 0)).card ∧
      2 * A.card ≤
        3 * ((fanWitnessC G n A (vs 0)).card + (fanWitnessC G n A (vs 1)).card) := by
  have hfin := (isGreedyCoveringSeq_iff_finset G n A 3 vs).mp hvs
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by
    ext i
    fin_cases i <;> simp
  have hf1 : Finset.univ.filter (fun i : Fin 3 ↦ i < 1) = {0} := by
    ext i
    fin_cases i <;> decide
  have hf1v : Finset.univ.filter (fun i : Fin 3 ↦ i.val < 1) = {0} := by
    ext i
    fin_cases i <;> decide
  have hf2v : Finset.univ.filter (fun i : Fin 3 ↦ i.val < 2) = {0, 1} := by
    ext i
    fin_cases i <;> decide
  have hunion :
      fanWitnessC G n A (vs 0) ∪ fanWitnessC G n A (vs 1) ∪ fanWitnessC G n A (vs 2) = A := by
    have hbi := hfin.2.1
    rw [huniv, biUnion_insert, biUnion_insert, singleton_biUnion, ← union_assoc] at hbi
    exact hbi
  have hanti := isGreedyCoveringSeq_antitone_step hvs (by decide : (1 : Fin 3) < 2)
  rw [hf1, singleton_biUnion] at hanti
  have hp1 := isGreedyCoveringSeq_prefix_sum_mul hvs (by decide : 1 ≤ 3)
  rw [hf1v, sum_singleton, one_mul] at hp1
  have hp2 := isGreedyCoveringSeq_prefix_sum_mul hvs (by decide : 2 ≤ 3)
  rw [hf2v, sum_pair (by decide : (0 : Fin 3) ≠ 1)] at hp2
  exact ⟨hfin.1, hunion, hanti, hp1, hp2⟩

private lemma fanWitnessS_subset_compl_neighbors_two [Fintype V] {G : SimpleGraph V} {n : ℕ}
    {A : Finset V} {vs : Fin 3 → V} (hvs : IsGreedyCoveringSeq G n A 3 vs)
    {i : Fin 3} (hi : i < 2) :
    fanWitnessS G n A (vs i) ⊆ Gᶜ.neighborsIn Finset.univ {vs 2} := fun x hx ↦ by
  have hprop := (isGreedyCoveringSeq_iff G n A 3 vs).mp hvs
  refine mem_neighborsIn.mpr ⟨mem_univ x, vs 2, mem_singleton_self _, (compl_adj _ _ _).mpr
    ⟨fun heq ↦ Finset.disjoint_left.mp (disjoint_fanWitnessS G n A (vs i)) hx (heq ▸ hprop.1 2),
      fun hadj ↦ hprop.2.2.1 2 i hi ?_⟩⟩
  rw [fanWitnessC_def]
  exact mem_neighborsIn.mpr ⟨hprop.1 2, x, hx, hadj.symm⟩

private lemma compl_adj_of_mem_fanWitnessS_sdiff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {n : ℕ} {A : Finset V} {v x y : V} (hx : x ∈ fanWitnessS G n A v)
    (hy : y ∈ A \ fanWitnessC G n A v) :
    Gᶜ.Adj x y := by
  obtain ⟨hyA, hyC⟩ := mem_sdiff.mp hy
  refine (compl_adj G x y).mpr
    ⟨fun heq ↦ Finset.disjoint_left.mp (disjoint_fanWitnessS G n A v) hx (heq ▸ hyA),
      fun hadj ↦ hyC ?_⟩
  rw [fanWitnessC_def]
  exact mem_neighborsIn.mpr ⟨hyA, x, hx, hadj⟩

private lemma exists_complete_bipartite_match [DecidableEq V] {H : SimpleGraph V}
    {X Y : Finset V} (hdisj : Disjoint X Y) {k : ℕ} (hX : k ≤ X.card) (hY : k ≤ Y.card)
    (hadj : ∀ x ∈ X, ∀ y ∈ Y, H.Adj x y) :
    ∃ X₁ Y₁ : Finset V, X₁ ⊆ X ∧ Y₁ ⊆ Y ∧ X₁.card = k ∧ Y₁.card = k ∧
      ∃ M : V → Option V, H.IsMatchOn (X₁ ∪ Y₁) M ∧ matchedOn (X₁ ∪ Y₁) M = 2 * k := by
  obtain ⟨X₁, hX₁, hX₁c⟩ := exists_subset_card_eq hX
  obtain ⟨Y₁, hY₁, hY₁c⟩ := exists_subset_card_eq hY
  let eX := X₁.equivFin.trans (finCongr hX₁c)
  let eY := (Y₁.equivFin.trans (finCongr hY₁c)).symm
  let f : V → V := fun x ↦ if hx : x ∈ X₁ then (eY (eX ⟨x, hx⟩)).1 else x
  have hinj : Set.InjOn f X₁ := fun x hx y hy hxy ↦ by
    dsimp only [f] at hxy
    split_ifs at hxy with hx' hy'
    exacts [congrArg Subtype.val (eX.injective (eY.injective (Subtype.ext hxy))),
      (hy' hy).elim, (hx' hx).elim, (hx' hx).elim]
  have hf : ∀ x ∈ X₁, f x ∈ Y₁ ∧ H.Adj x (f x) := fun x hx ↦ by
    dsimp only [f]
    split_ifs
    have hm := (eY (eX ⟨x, hx⟩)).2
    exact ⟨hm, hadj x (hX₁ hx) _ (hY₁ hm)⟩
  obtain ⟨M, hM, hMc, _⟩ := isMatchOn_of_bipartite_injOn (hdisj.mono hX₁ hY₁) Subset.rfl hinj hf
  rw [hX₁c] at hMc
  exact ⟨X₁, Y₁, hX₁, hY₁, hX₁c, hY₁c, M, hM, hMc⟩

private lemma exists_complete_bipartite_plus_clique_match [DecidableEq V] {H : SimpleGraph V}
    {P Q : Finset V} (hdisj : Disjoint P Q) (hPcq : H.IsClique (P : Set V))
    (hadj : ∀ p ∈ P, ∀ q ∈ Q, H.Adj p q) :
    ∃ U ⊆ P ∪ Q, ∃ M : V → Option V, H.IsMatchOn U M ∧
      matchedOn U M =
        2 * min P.card Q.card + 2 * ((P.card - min P.card Q.card) / 2) := by
  let r := min P.card Q.card
  obtain ⟨P₁, Q₁, hP₁, hQ₁, hP₁c, _, M₁, hM₁, hMc₁⟩ :=
    exists_complete_bipartite_match hdisj (min_le_left _ _) (min_le_right _ _) hadj
  let Pr := P \ P₁
  have hPrc : Pr.card = P.card - r := by
    rw [card_sdiff_of_subset hP₁, hP₁c]
  obtain ⟨M₂, hM₂, hMc₂⟩ := isMatchOn_pair_clique (hPcq.subset sdiff_subset)
  change H.IsMatchOn Pr M₂ at hM₂
  change matchedOn Pr M₂ = 2 * (Pr.card / 2) at hMc₂
  have hdisj_u : Disjoint (P₁ ∪ Q₁) Pr :=
    disjoint_union_left.mpr ⟨disjoint_sdiff_self_right,
      (hdisj.mono sdiff_subset hQ₁).symm⟩
  obtain ⟨M, hM, hMc⟩ := isMatchOn_union_disjoint hdisj_u hM₁ hM₂
  have hUsub : (P₁ ∪ Q₁) ∪ Pr ⊆ P ∪ Q := union_subset
    (union_subset_union hP₁ hQ₁) (sdiff_subset.trans subset_union_left)
  exact ⟨(P₁ ∪ Q₁) ∪ Pr, hUsub, M, hM, by rw [hMc, hMc₁, hMc₂, hPrc]⟩

private lemma match_count_lower_bound {n k₀ x s q : ℕ} (hs : 1 ≤ s) (hkx : k₀ ≤ x)
    (hkq : k₀ ≤ q) (hc1 : 2 * n + 3 ≤ x + s + q)
    (hc2 : s + k₀ ≤ q → 2 * n + 3 ≤ k₀ + x + 2 * s) :
    2 * n ≤ 2 * k₀ + 2 * ((x - k₀) / 2) + 2 * min (s - 1) (q - k₀) +
      2 * (((s - 1) - min (s - 1) (q - k₀)) / 2) := by
  omega

private lemma white_fan_of_witness_split [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    {A C Z : Finset V} {vs : Fin 3 → V} (hvs : IsGreedyCoveringSeq G n A 3 vs)
    {i j : Fin 3} (hij : i ≠ j) (hCcq : Gᶜ.IsClique (C : Set V))
    {a : V} (haC : a ∈ C) (haS : a ∈ fanWitnessS G n A (vs i))
    (hZ : Z ⊆ (A \ fanWitnessC G n A (vs i)) \ fanWitnessC G n A (vs j))
    {k₀ : ℕ} (hk₀X : k₀ ≤ (C ∩ fanWitnessS G n A (vs j)).card) (hk₀Z : k₀ ≤ Z.card)
    (hc1 : 2 * n + 3 ≤ (C ∩ fanWitnessS G n A (vs j)).card +
      (fanWitnessS G n A (vs i)).card + (A \ fanWitnessC G n A (vs i)).card)
    (hc2 : (fanWitnessS G n A (vs i)).card + k₀ ≤ (A \ fanWitnessC G n A (vs i)).card →
      2 * n + 3 ≤ k₀ + (C ∩ fanWitnessS G n A (vs j)).card +
        2 * (fanWitnessS G n A (vs i)).card) :
    friendshipGraph n ⊑ Gᶜ := by
  let Sᵢ := fanWitnessS G n A (vs i)
  let Sⱼ := fanWitnessS G n A (vs j)
  let Cᵢ := fanWitnessC G n A (vs i)
  let Cⱼ := fanWitnessC G n A (vs j)
  let X := C ∩ Sⱼ
  let P := Sᵢ.erase a
  have hdisj_SiSj : Disjoint Sᵢ Sⱼ := isGreedyCoveringSeq_disjoint_fanWitnessS hvs hij
  have hdisj_SiA : Disjoint Sᵢ A := disjoint_fanWitnessS G n A (vs i)
  have hdisj_SjA : Disjoint Sⱼ A := disjoint_fanWitnessS G n A (vs j)
  have hZ_Ai : Z ⊆ A \ Cᵢ := hZ.trans sdiff_subset
  have hZ_Aj : Z ⊆ A \ Cⱼ := fun z hz ↦ by
    obtain ⟨hzAi, hzCj⟩ := mem_sdiff.mp (hZ hz)
    exact mem_sdiff.mpr ⟨sdiff_subset hzAi, hzCj⟩
  obtain ⟨X₁, Z₁, hX₁, hZ₁, hX₁c, hZ₁c, M₁, hM₁, hMc₁⟩ :=
    exists_complete_bipartite_match (hdisj_SjA.mono inter_subset_right (hZ_Aj.trans sdiff_subset))
      hk₀X hk₀Z (fun x hx z hz ↦ compl_adj_of_mem_fanWitnessS_sdiff
        (inter_subset_right hx) (hZ_Aj hz))
  let Xr := X \ X₁
  have hXrc : Xr.card = X.card - k₀ := by rw [card_sdiff_of_subset hX₁, hX₁c]
  obtain ⟨M₂, hM₂, hMc₂⟩ :=
    isMatchOn_pair_clique (hCcq.subset (sdiff_subset.trans inter_subset_left))
  change Gᶜ.IsMatchOn Xr M₂ at hM₂
  change matchedOn Xr M₂ = 2 * (Xr.card / 2) at hMc₂
  obtain ⟨M₁₂, hM₁₂, hMc₁₂⟩ := isMatchOn_union_disjoint
    (disjoint_union_left.mpr ⟨disjoint_sdiff_self_right,
      (hdisj_SjA.mono (sdiff_subset.trans inter_subset_right)
        (hZ₁.trans (hZ_Aj.trans sdiff_subset))).symm⟩) hM₁ hM₂
  let Q' := (A \ Cᵢ) \ Z₁
  have hPc : P.card = Sᵢ.card - 1 := card_erase_of_mem haS
  have hQ'c : Q'.card = (A \ Cᵢ).card - k₀ := by
    rw [card_sdiff_of_subset (hZ₁.trans hZ_Ai), hZ₁c]
  obtain ⟨U₃, hU₃, M₃, hM₃, hMc₃⟩ :=
    exists_complete_bipartite_plus_clique_match (P := P) (Q := Q')
      (hdisj_SiA.mono (erase_subset a Sᵢ) (sdiff_subset.trans sdiff_subset))
      ((G.isClique_compl.mpr (fanWitnessS_isIndepSet G n A (vs i))).subset (erase_subset a Sᵢ))
      (fun p hp q hq ↦ compl_adj_of_mem_fanWitnessS_sdiff (erase_subset a Sᵢ hp) (sdiff_subset hq))
  have hdisj_all : Disjoint ((X₁ ∪ Z₁) ∪ Xr) U₃ := by
    refine Disjoint.mono_right hU₃ (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩)
    · exact disjoint_union_right.mpr
        ⟨hdisj_SiSj.symm.mono (hX₁.trans inter_subset_right) (erase_subset a Sᵢ),
          hdisj_SjA.mono (hX₁.trans inter_subset_right) (sdiff_subset.trans sdiff_subset)⟩
    · exact disjoint_union_right.mpr
        ⟨hdisj_SiA.symm.mono (hZ₁.trans (hZ_Ai.trans sdiff_subset)) (erase_subset a Sᵢ),
          disjoint_sdiff_self_right⟩
    · exact disjoint_union_right.mpr
        ⟨hdisj_SiSj.symm.mono (sdiff_subset.trans inter_subset_right) (erase_subset a Sᵢ),
          hdisj_SjA.mono (sdiff_subset.trans inter_subset_right)
            (sdiff_subset.trans sdiff_subset)⟩
  obtain ⟨Mall, hMall, hMcall⟩ := isMatchOn_union_disjoint hdisj_all hM₁₂ hM₃
  have hnb : ((X₁ ∪ Z₁) ∪ Xr) ∪ U₃ ⊆ Gᶜ.neighborsIn Finset.univ {a} := by
    have hX_nb : X ⊆ Gᶜ.neighborsIn Finset.univ {a} := fun u hu ↦ by
      obtain ⟨huC, huSj⟩ := mem_inter.mp hu
      exact mem_neighborsIn.mpr ⟨mem_univ u, a, mem_singleton_self a,
        hCcq haC huC (fun heq ↦ Finset.disjoint_left.mp hdisj_SiSj haS (heq ▸ huSj))⟩
    have hP_nb : P ⊆ Gᶜ.neighborsIn Finset.univ {a} := fun u hu ↦
      mem_neighborsIn.mpr ⟨mem_univ u, a, mem_singleton_self a, (compl_adj G a u).mpr
        ⟨(ne_of_mem_erase hu).symm,
          fanWitnessS_isIndepSet G n A (vs i) haS (erase_subset a Sᵢ hu)
            (ne_of_mem_erase hu).symm⟩⟩
    have hAi_nb : A \ Cᵢ ⊆ Gᶜ.neighborsIn Finset.univ {a} := fun u hu ↦
      mem_neighborsIn.mpr ⟨mem_univ u, a, mem_singleton_self a,
        compl_adj_of_mem_fanWitnessS_sdiff haS hu⟩
    exact union_subset (union_subset
      (union_subset (hX₁.trans hX_nb) ((hZ₁.trans hZ_Ai).trans hAi_nb))
      (sdiff_subset.trans hX_nb))
      (hU₃.trans (union_subset hP_nb (sdiff_subset.trans hAi_nb)))
  refine friendshipGraph_isContained_of_isMatchOn_neighborsIn hnb hMall ?_
  rw [hMcall, hMc₁₂, hMc₁, hMc₂, hXrc, hMc₃, hPc, hQ'c, ← Nat.add_assoc]
  exact match_count_lower_bound (card_pos.mpr ⟨a, haS⟩) hk₀X
    (hk₀Z.trans (card_le_card hZ_Ai)) hc1 hc2

end Helpers

/-! ### 2. Subsection 4.4 Claims -/

section Claims

variable {V : Type*}

/-- Under balanced degrees (`3 * d < 8 * n + 18`) on `31 * n / 6 + 15` vertices in a graph
containing neither `F_n` nor `F_nᶜ`, any greedy `3`-covering sequence `vs` of a clique `A` with
`7 * n + 30 ≤ 6 * A.card` satisfies:
- `A.card ≤ 3 * |C(vs 0, A)|` and `6 * |C(vs 0, A)| ≤ 5 * n`,
- `|A \ C(vs 0, A)| ≤ 2 * |C(vs 1, A)|`, `n ≤ 3 * |A \ C(vs 0, A)|`, and `n ≤ 6 * |C(vs 1, A)|`,
- `n ≤ 6 * |C(vs 2, A) \ (C(vs 0, A) ∪ C(vs 1, A))|`. -/
theorem claim_fivesix [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n d : ℕ}
    {A : Finset V} {vs : Fin 3 → V}
    (hV : Fintype.card V = 31 * n / 6 + 15)
    (hNoG : ¬ friendshipGraph n ⊑ G) (hNoGc : ¬ friendshipGraph n ⊑ Gᶜ)
    (hd_ub : ∀ v : V, (G.neighborsIn Finset.univ {v}).card ≤ d ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd : 3 * d < 8 * n + 18)
    (hAcq : G.IsClique (A : Set V)) (hAbig : 7 * n + 30 ≤ 6 * A.card)
    (hvs : IsGreedyCoveringSeq G n A 3 vs) :
    (A.card ≤ 3 * (fanWitnessC G n A (vs 0)).card ∧
      6 * (fanWitnessC G n A (vs 0)).card ≤ 5 * n) ∧
    ((A \ fanWitnessC G n A (vs 0)).card ≤ 2 * (fanWitnessC G n A (vs 1)).card ∧
      n ≤ 3 * (A \ fanWitnessC G n A (vs 0)).card ∧
      n ≤ 6 * (fanWitnessC G n A (vs 1)).card) ∧
    n ≤ 6 * (fanWitnessC G n A (vs 2) \
      (fanWitnessC G n A (vs 0) ∪ fanWitnessC G n A (vs 1))).card := by
  obtain ⟨hvA, hunion, hanti, hC₀_lb, _⟩ := fin3_greedy_cover_props hvs
  obtain ⟨hdeg₀, hS₀_ge⟩ := fanWitnessS_two_mul_ge hV hNoG hd_ub hd hAcq (hvA 0)
  obtain ⟨_, hS₁_ge⟩ := fanWitnessS_two_mul_ge hV hNoG hd_ub hd hAcq (hvA 1)
  have hC₀_le := fanWitnessC_card_le hNoG hAcq (hvA 0) hdeg₀
  have hC₀sub := fanWitnessC_subset G n A (vs 0)
  set C₀ := fanWitnessC G n A (vs 0)
  set C₁ := fanWitnessC G n A (vs 1)
  set C₂ := fanWitnessC G n A (vs 2)
  have hAle : A.card ≤ 2 * n := by
    by_contra! hgt
    exact hNoG (friendshipGraph_isContained_of_isClique hAcq hgt)
  have hC₀_ub : 6 * C₀.card ≤ 5 * n := by omega
  have hAC₀_eq : (A \ C₀).card + C₀.card = A.card := card_sdiff_add_card_eq_card hC₀sub
  have hAC₀_sub : A \ C₀ ⊆ (C₁ \ C₀) ∪ (C₂ \ C₀) := fun a ha ↦ by
    obtain ⟨haA, haC₀⟩ := mem_sdiff.mp ha
    rw [← hunion, union_assoc, mem_union] at haA
    rcases haA with ha0 | ha12
    · exact (haC₀ ha0).elim
    · rcases mem_union.mp ha12 with ha1 | ha2
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ha1, haC₀⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨ha2, haC₀⟩)
  have hAC₀_le_2C₁ : (A \ C₀).card ≤ 2 * C₁.card := by
    have h1 := (card_le_card hAC₀_sub).trans (card_union_le _ _)
    have h2 : (C₁ \ C₀).card ≤ C₁.card := card_le_card sdiff_subset
    omega
  have hAC₀_lb : n ≤ 3 * (A \ C₀).card := by omega
  have hC₂_rem : n ≤ 6 * (C₂ \ (C₀ ∪ C₁)).card := by
    by_contra! hlt
    have hA_cov : A ⊆ (C₀ ∪ C₁) ∪ (C₂ \ (C₀ ∪ C₁)) := fun a ha ↦ by
      by_cases ha01 : a ∈ C₀ ∪ C₁
      · exact mem_union_left _ ha01
      · rw [← hunion, mem_union] at ha
        exact mem_union_right _ (mem_sdiff.mpr ⟨ha.resolve_left ha01, ha01⟩)
    have hA_le_sum : A.card ≤ C₀.card + C₁.card + (C₂ \ (C₀ ∪ C₁)).card := by
      calc A.card ≤ ((C₀ ∪ C₁) ∪ (C₂ \ (C₀ ∪ C₁))).card := card_le_card hA_cov
        _ ≤ (C₀ ∪ C₁).card + (C₂ \ (C₀ ∪ C₁)).card := card_union_le _ _
        _ ≤ C₀.card + C₁.card + (C₂ \ (C₀ ∪ C₁)).card :=
            Nat.add_le_add_right (card_union_le C₀ C₁) _
    let I : Finset (Fin 3) := {0, 1}
    have hI_sub : I ⊆ Finset.univ.filter (· < (2 : Fin 3)) := by decide
    have hI_card : I.card = 2 := by decide
    have hI_sum : ∑ i ∈ I, (fanWitnessS G n A (vs i)).card =
        (fanWitnessS G n A (vs 0)).card + (fanWitnessS G n A (vs 1)).card :=
      sum_pair (by decide : (0 : Fin 3) ≠ 1)
    have hsum_ge : 2 * n + I.card ≤ ∑ i ∈ I, (fanWitnessS G n A (vs i)).card := by
      rw [hI_card, hI_sum]
      omega
    exact hNoGc (friendshipGraph_compl_of_fanWitnessS_sum hvs 2 hI_sub hsum_ge)
  exact ⟨⟨hC₀_lb, hC₀_ub⟩, ⟨hAC₀_le_2C₁, hAC₀_lb, by omega⟩, hC₂_rem⟩

/-- Under balanced degrees (`3 * d < 8 * n + 18`) on `31 * n / 6 + 15` vertices in an `F_n`-free
graph `G`, any greedy `3`-covering sequence `vs` of a clique `A` with `7 * n + 30 ≤ 6 * A.card`
satisfies `16 * n + 144 < 9 * (|S(vs 0, A)| + |S(vs 1, A)|)`. -/
theorem claim_s1new [Fintype V] {G : SimpleGraph V} {n d : ℕ}
    {A : Finset V} {vs : Fin 3 → V}
    (hV : Fintype.card V = 31 * n / 6 + 15) (hNoG : ¬ friendshipGraph n ⊑ G)
    (hd_ub : ∀ v : V, (G.neighborsIn Finset.univ {v}).card ≤ d ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd : 3 * d < 8 * n + 18)
    (hAcq : G.IsClique (A : Set V)) (hAbig : 7 * n + 30 ≤ 6 * A.card)
    (hvs : IsGreedyCoveringSeq G n A 3 vs) :
    16 * n + 144 < 9 * ((fanWitnessS G n A (vs 0)).card + (fanWitnessS G n A (vs 1)).card) := by
  classical
  obtain ⟨hvA, _, _, _, hC₀₁⟩ := fin3_greedy_cover_props hvs
  obtain ⟨_, hS₀⟩ := fanWitnessS_two_mul_ge hV hNoG hd_ub hd hAcq (hvA 0)
  obtain ⟨_, hS₁⟩ := fanWitnessS_two_mul_ge hV hNoG hd_ub hd hAcq (hvA 1)
  omega

/-- Under balanced degrees (`3 * d < 8 * n + 18`) on `31 * n / 6 + 15` vertices in a graph whose
complement `Gᶜ` is `F_n`-free, any greedy `3`-covering sequence `vs` of `A` admits a clique
`T ⊆ Gᶜ.neighborsIn Finset.univ {vs 2} \ (S(vs 0, A) ∪ S(vs 1, A))` of `G` with
`n + 10 + 2 * |Gᶜ.neighborsIn (S(vs 0, A) ∪ S(vs 1, A)) T| < 2 * |T|`. -/
theorem claim_Texistsagain [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n d : ℕ}
    {A : Finset V} {vs : Fin 3 → V}
    (hV : Fintype.card V = 31 * n / 6 + 15) (hNoGc : ¬ friendshipGraph n ⊑ Gᶜ)
    (hd_ub : ∀ v : V, (G.neighborsIn Finset.univ {v}).card ≤ d ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd : 3 * d < 8 * n + 18)
    (hvs : IsGreedyCoveringSeq G n A 3 vs) :
    ∃ T ⊆ Gᶜ.neighborsIn Finset.univ {vs 2} \
        (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)),
      G.IsClique (T : Set V) ∧
      n + 10 +
        2 * (Gᶜ.neighborsIn (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)) T).card <
          2 * T.card := by
  have hNW2 := (degree_two_mul_ge hV hd_ub hd (vs 2)).2
  have hNW : 2 * n + 2 + (n + 10) / 2 ≤ (Gᶜ.neighborsIn Finset.univ {vs 2}).card := by omega
  obtain ⟨T, hTsub, hTcq, hTgt⟩ := exists_black_clique_T_of_coverable3 hNoGc hvs hNW
  exact ⟨T, hTsub, hTcq, by omega⟩

/-- Given a clique `T ⊆ Gᶜ.neighborsIn Finset.univ {vs 2} \ (S(vs 0, A) ∪ S(vs 1, A))` of `G`
satisfying `n + 10 + 2 * |N_T| < 2 * |T|` under the balanced-degree big `3`-coverable hypotheses
in an `F_n`-free graph `G`, we have `T.card ≤ n + 3`:
- a largest `C` satisfying `IsRemovalIndepSet G (S(vs 0, A)) (S(vs 1, A)) |N_T| C` exists, and
  every such largest `C` is a complement clique inside `S(vs 0, A) ∪ S(vs 1, A)` satisfying
  `|S(vs 0, A)| + |S(vs 1, A)| + 2 * |T| ≤ |C| + |N_T| + 2 * n + 6` while erasing at most
  `|N_T| + n + 3 - |T|` vertices from each witness set, and
- every maximum-size complement clique `Cmax ⊆ S(vs 0, A) ∪ S(vs 1, A)` satisfies the same
  cardinality lower bound `|S(vs 0, A)| + |S(vs 1, A)| + 2 * |T| ≤ |Cmax| + |N_T| + 2 * n + 6`. -/
theorem claim_Cislargeagain [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n d : ℕ}
    {A : Finset V} {vs : Fin 3 → V} {T : Finset V}
    (hV : Fintype.card V = 31 * n / 6 + 15) (hNoG : ¬ friendshipGraph n ⊑ G)
    (hd_ub : ∀ v : V, (G.neighborsIn Finset.univ {v}).card ≤ d ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd : 3 * d < 8 * n + 18)
    (hAcq : G.IsClique (A : Set V)) (hAbig : 7 * n + 30 ≤ 6 * A.card)
    (hvs : IsGreedyCoveringSeq G n A 3 vs)
    (hTsub : T ⊆ Gᶜ.neighborsIn Finset.univ {vs 2} \
      (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)))
    (hTcq : G.IsClique (T : Set V))
    (hTgt : n + 10 +
      2 * (Gᶜ.neighborsIn (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)) T).card <
        2 * T.card) :
    T.card ≤ n + 3 ∧
      (∃ C, IsRemovalIndepSet G (fanWitnessS G n A (vs 0)) (fanWitnessS G n A (vs 1))
          (Gᶜ.neighborsIn (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)) T).card C ∧
        ∀ C', IsRemovalIndepSet G (fanWitnessS G n A (vs 0)) (fanWitnessS G n A (vs 1))
          (Gᶜ.neighborsIn (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)) T).card C' →
          C'.card ≤ C.card) ∧
      (∀ C, IsRemovalIndepSet G (fanWitnessS G n A (vs 0)) (fanWitnessS G n A (vs 1))
          (Gᶜ.neighborsIn (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)) T).card C →
        (∀ C', IsRemovalIndepSet G (fanWitnessS G n A (vs 0)) (fanWitnessS G n A (vs 1))
          (Gᶜ.neighborsIn (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)) T).card C' →
          C'.card ≤ C.card) →
        C ⊆ fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1) ∧
          Gᶜ.IsClique (C : Set V) ∧
          (fanWitnessS G n A (vs 0)).card + (fanWitnessS G n A (vs 1)).card + 2 * T.card ≤
            C.card +
              (Gᶜ.neighborsIn (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)) T).card +
              2 * n + 6 ∧
          (fanWitnessS G n A (vs 0) \ C).card ≤
            (Gᶜ.neighborsIn (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)) T).card +
              n + 3 - T.card ∧
          (fanWitnessS G n A (vs 1) \ C).card ≤
            (Gᶜ.neighborsIn (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)) T).card +
              n + 3 - T.card) ∧
      (∀ Cmax ⊆ fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1),
        Gᶜ.IsClique (Cmax : Set V) →
        (∀ C' ⊆ fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1),
          Gᶜ.IsClique (C' : Set V) → C'.card ≤ Cmax.card) →
        (fanWitnessS G n A (vs 0)).card + (fanWitnessS G n A (vs 1)).card + 2 * T.card ≤
          Cmax.card +
            (Gᶜ.neighborsIn (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)) T).card +
            2 * n + 6) := by
  let S₀ := fanWitnessS G n A (vs 0)
  let S₁ := fanWitnessS G n A (vs 1)
  have hs1 := claim_s1new hV hNoG hd_ub hd hAcq hAbig hvs
  have hdisjS : Disjoint S₀ S₁ :=
    isGreedyCoveringSeq_disjoint_fanWitnessS hvs (by decide : (0 : Fin 3) ≠ 1)
  have hTne : T.Nonempty := card_pos.mp (by omega)
  have hdisjT : Disjoint T (S₀ ∪ S₁) := disjoint_sdiff_self_left.mono_left hTsub
  have h1 : T.card ≤ n + 3 →
      (Gᶜ.neighborsIn (S₀ ∪ S₁) T).card + 2 * n + 2 < T.card + S₀.card + S₁.card := by
    intro _
    dsimp only [S₀, S₁] at hs1 hTgt ⊢
    omega
  have h2 : n + 3 < T.card →
      (Gᶜ.neighborsIn (S₀ ∪ S₁) T).card + n ≤ S₀.card + S₁.card := by
    intro hTlarge
    have hS₀₁_sub : S₀ ∪ S₁ ⊆ Gᶜ.neighborsIn Finset.univ {vs 2} := union_subset
      (fanWitnessS_subset_compl_neighbors_two hvs (by decide : (0 : Fin 3) < 2))
      (fanWitnessS_subset_compl_neighbors_two hvs (by decide : (1 : Fin 3) < 2))
    have hTS_sub : T ∪ (S₀ ∪ S₁) ⊆ Gᶜ.neighborsIn Finset.univ {vs 2} :=
      union_subset (hTsub.trans sdiff_subset) hS₀₁_sub
    have hTS_le_d : T.card + (S₀.card + S₁.card) ≤ d := by
      rw [← card_union_of_disjoint hdisjS, ← card_union_of_disjoint hdisjT]
      exact (card_le_card hTS_sub).trans (hd_ub (vs 2)).2
    dsimp only [S₀, S₁] at hs1 hTS_le_d
    omega
  obtain ⟨hTle, ⟨C₀, hC₀rem, hC₀max⟩, hCbounds⟩ :=
    exists_max_isRemovalIndepSet hNoG hTcq hTne
      (fanWitnessS_isIndepSet G n A (vs 0)) (fanWitnessS_isIndepSet G n A (vs 1))
      hdisjS hdisjT h1 h2
  refine ⟨hTle, ⟨C₀, hC₀rem, hC₀max⟩, fun C hCrem hCmax ↦ ?_, fun Cmax _ _ hmax ↦ ?_⟩
  · obtain ⟨hCsub, hCind, hCcard, hS₀rem, hS₁rem⟩ := hCbounds C hCrem hCmax
    exact ⟨hCsub, G.isClique_compl.mpr hCind, hCcard, hS₀rem, hS₁rem⟩
  · obtain ⟨hC₀sub, hC₀ind, hC₀card, _, _⟩ := hCbounds C₀ hC₀rem hC₀max
    have hle := hmax C₀ hC₀sub (G.isClique_compl.mpr hC₀ind)
    omega

end Claims

/-! ### 3. Main Theorem of Subsection 4.4 -/

section BalancedThreeCoverable

private lemma case_balanced_three_coverable_black {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n d : ℕ} (hn : 1 ≤ n) (hV : Fintype.card V = 31 * n / 6 + 15)
    (hd_ub : ∀ v : V, (G.neighborsIn Finset.univ {v}).card ≤ d ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd : 3 * d < 8 * n + 18) {A : Finset V} (hAbig : 7 * n + 30 ≤ 6 * A.card)
    (hAcq : G.IsClique (A : Set V)) (hAcov : IsTCoverable G n A 3) :
    friendshipGraph n ⊑ G ∨ friendshipGraph n ⊑ Gᶜ := by
  classical
  by_contra hcontra
  obtain ⟨hNoG, hNoGc⟩ := not_or.mp hcontra
  have hdeg : ∀ v ∈ A, 2 * n < (G.neighborsIn Finset.univ {v}).card := fun v _ ↦ by
    have h2lt5 : 2 * (2 * n) < 5 * n := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by decide : 4 < 5) hn
    have hdeg2 := (degree_two_mul_ge hV hd_ub hd v).1
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le (h2lt5.trans_le (Nat.le_add_right _ 15)) hdeg2)
  have hA_ub : 2 * A.card ≤ 3 * n + 1 := by
    have hnot4 : ¬ (3 * (2 * n + 1) < 4 * A.card) := fun hgt ↦
      absurd (le_of_isTCoverable_of_card_gt hNoG hAcq hdeg hAcov (k := 4) hgt) (by decide)
    omega
  obtain ⟨_, ⟨vs, hvs⟩, _⟩ := (isTCoverable_iff G n A 3).mp hAcov
  obtain ⟨hvA, hunion, hanti, _⟩ := fin3_greedy_cover_props hvs
  obtain ⟨⟨hC₀_lb, _⟩, ⟨_, _, hC₁_lb⟩, hC₂_rem⟩ :=
    claim_fivesix hV hNoG hNoGc hd_ub hd hAcq hAbig hvs
  have hs1 := claim_s1new hV hNoG hd_ub hd hAcq hAbig hvs
  obtain ⟨T, hTsub, hTcq, hTgt⟩ := claim_Texistsagain hV hNoGc hd_ub hd hvs
  obtain ⟨hTle, ⟨C, hCrem, hCmax⟩, hCbounds, _⟩ :=
    claim_Cislargeagain hV hNoG hd_ub hd hAcq hAbig hvs hTsub hTcq hTgt
  obtain ⟨hCsub, hCcq, hCcard, hS₀rem, hS₁rem⟩ := hCbounds C hCrem hCmax
  obtain ⟨_, hS₀_ge⟩ := fanWitnessS_two_mul_ge hV hNoG hd_ub hd hAcq (hvA 0)
  obtain ⟨_, hS₁_ge⟩ := fanWitnessS_two_mul_ge hV hNoG hd_ub hd hAcq (hvA 1)
  have hdisjS := isGreedyCoveringSeq_disjoint_fanWitnessS hvs (by decide : (0 : Fin 3) ≠ 1)
  have hC₀sub := fanWitnessC_subset G n A (vs 0)
  have hC₁sub := fanWitnessC_subset G n A (vs 1)
  have hC₂sub := fanWitnessC_subset G n A (vs 2)
  set S₀ := fanWitnessS G n A (vs 0) with hS₀_def
  set S₁ := fanWitnessS G n A (vs 1) with hS₁_def
  set C₀ := fanWitnessC G n A (vs 0) with hC₀_def
  set C₁ := fanWitnessC G n A (vs 1) with hC₁_def
  set C₂ := fanWitnessC G n A (vs 2)
  have hCS₀_add : (S₀ \ C).card + (C ∩ S₀).card = S₀.card := by
    rw [inter_comm]; exact card_sdiff_add_card_inter S₀ C
  have hCS₁_add : (S₁ \ C).card + (C ∩ S₁).card = S₁.card := by
    rw [inter_comm]; exact card_sdiff_add_card_inter S₁ C
  obtain ⟨a₁, ha₁⟩ := card_pos.mp (show 0 < (C ∩ S₀).card by omega)
  obtain ⟨a₂, ha₂⟩ := card_pos.mp (show 0 < (C ∩ S₁).card by omega)
  have hC_split : C.card = (C ∩ S₀).card + (C ∩ S₁).card := by
    have hEq : C = (C ∩ S₀) ∪ (C ∩ S₁) := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hCsub]
    conv_lhs => rw [hEq]
    exact card_union_of_disjoint (hdisjS.mono inter_subset_right inter_subset_right)
  have hAC₀_card : (A \ C₀).card + C₀.card = A.card := card_sdiff_add_card_eq_card hC₀sub
  have hAC₁_card : (A \ C₁).card + C₁.card = A.card := card_sdiff_add_card_eq_card hC₁sub
  by_cases hCS₁_large : n < 3 * (C ∩ S₁).card
  · exact hNoGc (white_fan_of_witness_split hvs (by decide : (0 : Fin 3) ≠ 1) hCcq
      (mem_inter.mp ha₁).1 (mem_inter.mp ha₁).2 (Z := ∅) (empty_subset _) (Nat.zero_le _)
      (Nat.zero_le _)
      (by rw [← hS₀_def, ← hS₁_def, ← hC₀_def]; omega)
      (by rw [← hS₀_def, ← hS₁_def, ← hC₀_def]; omega))
  · by_cases hC₁_mid : 5 * n ≤ 18 * C₁.card
    · exact hNoGc (white_fan_of_witness_split hvs (by decide : (1 : Fin 3) ≠ 0) hCcq
        (mem_inter.mp ha₂).1 (mem_inter.mp ha₂).2 (Z := ∅) (empty_subset _) (Nat.zero_le _)
        (Nat.zero_le _)
        (by rw [← hS₀_def, ← hS₁_def, ← hC₁_def]; omega)
        (by rw [← hS₀_def, ← hS₁_def, ← hC₁_def]; omega))
    · set Z := C₂ \ (C₀ ∪ C₁)
      have hZ_sub : Z ⊆ (A \ C₁) \ C₀ := fun z hz ↦ by
        obtain ⟨hz2, hz01⟩ := mem_sdiff.mp hz
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hC₂sub hz2,
          fun h1 ↦ hz01 (mem_union_right _ h1)⟩, fun h0 ↦ hz01 (mem_union_left _ h0)⟩
      have hZ_le_C₁ : Z.card ≤ C₁.card := by
        have hsub1 : Z ⊆ C₂ \ C₀ := sdiff_subset_sdiff Subset.rfl subset_union_left
        have hsub2 : C₁ \ C₀ ⊆ C₁ := sdiff_subset
        exact ((card_le_card hsub1).trans hanti).trans (card_le_card hsub2)
      have hA_cov : A ⊆ (C₀ ∪ C₁) ∪ Z := fun a ha ↦ by
        by_cases ha01 : a ∈ C₀ ∪ C₁
        · exact mem_union_left _ ha01
        · rw [← hunion, mem_union] at ha
          exact mem_union_right _ (mem_sdiff.mpr ⟨ha.resolve_left ha01, ha01⟩)
      have hA_le_sum : A.card ≤ C₀.card + C₁.card + Z.card := by
        calc A.card ≤ ((C₀ ∪ C₁) ∪ Z).card := card_le_card hA_cov
          _ ≤ (C₀ ∪ C₁).card + Z.card := card_union_le _ _
          _ ≤ C₀.card + C₁.card + Z.card := Nat.add_le_add_right (card_union_le C₀ C₁) _
      set k₀ := (n + 5) / 6 with hk₀_def
      have hk₀Z : k₀ ≤ Z.card := by omega
      have hk₀X : k₀ ≤ (C ∩ S₀).card := by omega
      exact hNoGc (white_fan_of_witness_split hvs (by decide : (1 : Fin 3) ≠ 0) hCcq
        (mem_inter.mp ha₂).1 (mem_inter.mp ha₂).2 hZ_sub hk₀X hk₀Z
        (by rw [← hS₀_def, ← hS₁_def, ← hC₁_def]; omega)
        (by rw [← hS₀_def, ← hS₁_def, ← hC₁_def]; omega))

/-- If `G` is a graph on `31 * n / 6 + 15` vertices (`1 ≤ n`) whose maximum degree and maximum
complement degree are bounded by `d` with `3 * d < 8 * n + 18`, and `G` or `Gᶜ` contains a
`3`-coverable clique `A` satisfying `7 * n + 30 ≤ 6 * A.card`, then `G` or `Gᶜ` contains the
friendship graph `F_n`. -/
theorem case_balanced_three_coverable {V : Type*} [Fintype V] {G : SimpleGraph V} {n d : ℕ}
    (hn : 1 ≤ n) (hV : Fintype.card V = 31 * n / 6 + 15)
    (hd_ub : ∀ v : V, (G.neighborsIn Finset.univ {v}).card ≤ d ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd : 3 * d < 8 * n + 18)
    (hbig : ∃ A : Finset V, 7 * n + 30 ≤ 6 * A.card ∧
      ((G.IsClique (A : Set V) ∧ IsTCoverable G n A 3) ∨
       (Gᶜ.IsClique (A : Set V) ∧ IsTCoverable Gᶜ n A 3))) :
    friendshipGraph n ⊑ G ∨ friendshipGraph n ⊑ Gᶜ := by
  obtain ⟨A, hAbig, ⟨hAcq, hAcov⟩ | ⟨hAcq, hAcov⟩⟩ := hbig
  · exact case_balanced_three_coverable_black hn hV hd_ub hd hAbig hAcq hAcov
  · have hd_ub' : ∀ v : V, (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d ∧
        (Gᶜᶜ.neighborsIn Finset.univ {v}).card ≤ d := fun v ↦ by
      rw [compl_compl]
      exact ⟨(hd_ub v).2, (hd_ub v).1⟩
    have hres := case_balanced_three_coverable_black hn hV hd_ub' hd hAbig hAcq hAcov
    rw [compl_compl] at hres
    exact hres.symm

end BalancedThreeCoverable

end Papers.arxiv_2109_07935
