module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vojtěch Dvořák, Harry Metrebian, "A new upper bound for the Ramsey number of fans",
arXiv:2109.07935 (v1), https://arxiv.org/abs/2109.07935 (DOI:
https://doi.org/10.1016/j.ejc.2022.103680). Original paper copyright (c) 2021-2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode and Section 5
thereof). Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2109_07935.CaseBalancedThree
public import Papers.arxiv_2109_07935.CasesLowAndMid

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Balanced 2-Coverable Case and Main Upper Bound for Fan Ramsey Numbers

This module completes the formalization of Dvořák and Metrebian, *A new upper bound for the Ramsey
number of fans* (`arXiv:2109.07935v1`), establishing the final balanced `2`-coverable case and
assembling all five degree and coverability regimes to prove the main upper bound
$R(F_n) \le \lfloor \frac{31}{6} n + 15 \rfloor$ for every $n \ge 1$:

1. **Balanced Degrees with Every Big Clique `2`-Coverable**: under $3 d < 8 n + 18$ on a graph of
   order $\lfloor \frac{31}{6} n + 15 \rfloor$ in which every monochromatic clique $C$ satisfying
   $6 |C| \ge 7 n + 30$ is `2`-coverable and every monochromatic clique of order at least $n + 1$
   is at most `3`-coverable:
   - extraction of two disjoint cliques $A, B$ of the same color with $3 |A| < 4 n + 3$,
     $n + 1 \le |B| \le |A|$, and $|A| + |B| = \lfloor \frac{7}{3} n + 18 \rfloor$
     (`claim_twocliqq`);
   - non-disjointness between $S(v_0, A)$ and some witness set $S(w_i, B)$ of a greedy covering of
     $B$ (`claim_notalldisjoint`);
   - witness-set cardinality lower bounds for $S(w_i, B)$ and $S(v_0, A)$ (`claim_lastclaim`);
   - monochromatic fan construction centered at $a \in S(v_0, A) \cap S(w_i, B)$ in both subcases
     $n \le 3 |B \setminus C(w_i, B)|$ and $3 |B \setminus C(w_i, B)| < n$
     (`case_balanced_two_coverable`).
2. **Main Ramsey Upper Bound**: assembly of all five cases on graphs of order equal to or at least
   $\lfloor \frac{31}{6} n + 15 \rfloor$ (`friendshipGraph_or_compl_of_card_eq`,
   `friendshipGraph_or_compl_of_card_le`) and the resulting `ℕ`, `ℚ`, and `ℝ` upper bounds on
   `edgeRamseyNumber₂ (friendshipGraph n) (friendshipGraph n)` (`ramsey_friendship_upper_bound`,
   `ramsey_friendship_upper_bound_rat`, `ramsey_friendship_upper_bound_real`).
3. **Lower-Bound, Exact Small-Order, and Witness Evaluations**: the universal lower bound
   $4 n + 1 \le R(F_n, F_n)$ witnessed by $2 K_{2n}$
   (`four_mul_add_one_le_edgeRamseyNumber₂_friendshipGraph`), exact evaluation $R(F_1, F_1) = 6$
   (`edgeRamseyNumber₂_friendshipGraph_one`), and concrete small-order witnesses at $n = 1$
   and $n = 2$ (`exists_nontrivial_friendshipGraph_ramsey_witness`).

## Main declarations

- `Papers.arxiv_2109_07935.claim_twocliqq`
- `Papers.arxiv_2109_07935.claim_notalldisjoint`
- `Papers.arxiv_2109_07935.claim_lastclaim`
- `Papers.arxiv_2109_07935.case_balanced_two_coverable`
- `Papers.arxiv_2109_07935.friendshipGraph_or_compl_of_card_eq`
- `Papers.arxiv_2109_07935.friendshipGraph_or_compl_of_card_le`
- `Papers.arxiv_2109_07935.ramsey_friendship_upper_bound`
- `Papers.arxiv_2109_07935.ramsey_friendship_upper_bound_rat`
- `Papers.arxiv_2109_07935.ramsey_friendship_upper_bound_real`
- `Papers.arxiv_2109_07935.four_mul_add_one_le_edgeRamseyNumber₂_friendshipGraph`
- `Papers.arxiv_2109_07935.edgeRamseyNumber₂_friendshipGraph_one`
- `Papers.arxiv_2109_07935.exists_nontrivial_friendshipGraph_ramsey_witness`

## Source correspondence

Corresponds to `septemberv1.tex` (`arXiv:2109.07935v1`):
- Section 1, bipartite lower bound $R(F_n) > 4n$ (`septemberv1.tex:97`):
  `Papers.arxiv_2109_07935.four_mul_add_one_le_edgeRamseyNumber₂_friendshipGraph`.
- Section 1, Theorem 1.1 (`septemberv1.tex:102-105`, proved at `237-245`, `503-589`):
  `Papers.arxiv_2109_07935.friendshipGraph_or_compl_of_card_eq`,
  `Papers.arxiv_2109_07935.friendshipGraph_or_compl_of_card_le`,
  `Papers.arxiv_2109_07935.ramsey_friendship_upper_bound`,
  `Papers.arxiv_2109_07935.ramsey_friendship_upper_bound_rat`,
  `Papers.arxiv_2109_07935.ramsey_friendship_upper_bound_real`.
- Subsection 4.5 (`septemberv1.tex:503-589`):
  - Claim 4.10 (`septemberv1.tex:509-523`): `Papers.arxiv_2109_07935.claim_twocliqq`.
  - Claim 4.11 (`septemberv1.tex:534-547`): `Papers.arxiv_2109_07935.claim_notalldisjoint`.
  - Claim 4.12 (`septemberv1.tex:553-566`): `Papers.arxiv_2109_07935.claim_lastclaim`.
  - Subsection 4.5 conclusion (`septemberv1.tex:570-589`):
    `Papers.arxiv_2109_07935.case_balanced_two_coverable`.
-/

@[expose] public section

namespace Papers.arxiv_2109_07935

open Finset SimpleGraph

/-! ### 1. Degree, Coverability, and Matching Helpers -/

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

private lemma isTCoverable_two_card_lt [Fintype V] {H : SimpleGraph V} {n : ℕ} {C : Finset V}
    (hNoH : ¬ friendshipGraph n ⊑ H) (hCcq : H.IsClique (C : Set V))
    (hdeg : ∀ v ∈ C, 2 * n < (H.neighborsIn Finset.univ {v}).card)
    (hcov : IsTCoverable H n C 2) :
    3 * C.card < 4 * n + 3 := by
  by_contra! hge
  have h3 := le_of_isTCoverable_of_card_gt hNoH hCcq hdeg hcov (k := 3) (by omega)
  omega

private lemma exists_disjoint_subcliques_of_sum {K : SimpleGraph V} {P Q : Finset V} {M : ℕ}
    (hdisj : Disjoint P Q) (hPcq : K.IsClique (P : Set V)) (hQcq : K.IsClique (Q : Set V))
    (hQP : Q.card ≤ P.card) (hM : M ≤ P.card + Q.card) :
    ∃ A B : Finset V, Disjoint A B ∧ B.card ≤ A.card ∧ A.card + B.card = M ∧
      K.IsClique (A : Set V) ∧ K.IsClique (B : Set V) := by
  let b := min Q.card (M / 2)
  let a := M - b
  have hbQ : b ≤ Q.card := min_le_left _ _
  have haP : a ≤ P.card := by dsimp only [a, b]; omega
  obtain ⟨A, hAP, hAc⟩ := exists_subset_card_eq haP
  obtain ⟨B, hBQ, hBc⟩ := exists_subset_card_eq hbQ
  refine ⟨A, B, hdisj.mono hAP hBQ, ?_, ?_, hPcq.subset hAP, hQcq.subset hBQ⟩
  · dsimp only [a, b] at hAc hBc; omega
  · dsimp only [a, b] at hAc hBc; omega

private lemma claim_twocliqq_of_clique [Fintype V] {H : SimpleGraph V} {n d : ℕ}
    (hV : Fintype.card V = 31 * n / 6 + 15)
    (hNoH : ¬ friendshipGraph n ⊑ H) (hNoHc : ¬ friendshipGraph n ⊑ Hᶜ)
    (hd_ub : ∀ v : V, (H.neighborsIn Finset.univ {v}).card ≤ d ∧
      (Hᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd : 3 * d < 8 * n + 18) (h2d : 31 * n / 6 + 14 ≤ 2 * d)
    (hbig2_Hc : ∀ K : Finset V, 7 * n + 30 ≤ 6 * K.card →
      Hᶜ.IsClique (K : Set V) → IsTCoverable Hᶜ n K 2)
    {C : Finset V} (hCcq : H.IsClique (C : Set V)) (hC_card : 2 * d - 4 * n - 8 ≤ C.card)
    (hCcov : IsTCoverable H n C 2) :
    ∃ A B : Finset V, Disjoint A B ∧ 3 * A.card < 4 * n + 3 ∧ B.card ≤ A.card ∧
      n + 1 ≤ B.card ∧ A.card + B.card = 7 * n / 3 + 18 ∧
      Hᶜ.IsClique (A : Set V) ∧ Hᶜ.IsClique (B : Set V) := by
  classical
  obtain ⟨_, ⟨us, hus⟩, _⟩ := (isTCoverable_iff H n C 2).mp hCcov
  have hus_prop := (isGreedyCoveringSeq_iff H n C 2 us).mp hus
  have hC_sub : C ⊆ fanWitnessC H n C (us 0) ∪ fanWitnessC H n C (us 1) := fun x hx ↦ by
    obtain ⟨j, hj⟩ := hus_prop.2.1 x hx
    fin_cases j
    · exact mem_union_left _ hj
    · exact mem_union_right _ hj
  have hC_le : C.card ≤
      (fanWitnessC H n C (us 0)).card + (fanWitnessC H n C (us 1)).card :=
    (card_le_card hC_sub).trans (card_union_le _ _)
  have hdeg0 : 31 * n / 6 + 14 - d ≤ (H.neighborsIn Finset.univ {us 0}).card := by
    have hsum := card_neighborsIn_add_compl H (us 0); have hub := (hd_ub (us 0)).2; omega
  have hdeg1 : 31 * n / 6 + 14 - d ≤ (H.neighborsIn Finset.univ {us 1}).card := by
    have hsum := card_neighborsIn_add_compl H (us 1); have hub := (hd_ub (us 1)).2; omega
  have hS0 := fanWitnessS_card_ge hNoH hCcq (hus_prop.1 0) (by omega)
  have hS1 := fanWitnessS_card_ge hNoH hCcq (hus_prop.1 1) (by omega)
  let S₀ := fanWitnessS H n C (us 0)
  let S₁ := fanWitnessS H n C (us 1)
  have hS_sum : 7 * n / 3 + 18 ≤ S₀.card + S₁.card := by dsimp only [S₀, S₁]; omega
  have hdisjS : Disjoint S₀ S₁ :=
    isGreedyCoveringSeq_disjoint_fanWitnessS hus (by decide : (0 : Fin 2) ≠ 1)
  have hS₀cq : Hᶜ.IsClique (S₀ : Set V) :=
    H.isClique_compl.mpr (fanWitnessS_isIndepSet H n C (us 0))
  have hS₁cq : Hᶜ.IsClique (S₁ : Set V) :=
    H.isClique_compl.mpr (fanWitnessS_isIndepSet H n C (us 1))
  obtain ⟨A, B, hdisjAB, hBA, hAB_sum, hAcq, hBcq⟩ :
      ∃ A B : Finset V, Disjoint A B ∧ B.card ≤ A.card ∧ A.card + B.card = 7 * n / 3 + 18 ∧
        Hᶜ.IsClique (A : Set V) ∧ Hᶜ.IsClique (B : Set V) := by
    by_cases hle : S₁.card ≤ S₀.card
    · exact exists_disjoint_subcliques_of_sum hdisjS hS₀cq hS₁cq hle hS_sum
    · exact exists_disjoint_subcliques_of_sum hdisjS.symm hS₁cq hS₀cq (by omega) (by omega)
  have hdeg_c : ∀ v ∈ A, 2 * n < (Hᶜ.neighborsIn Finset.univ {v}).card := fun v _ ↦ by
    have h2 := (degree_two_mul_ge hV hd_ub hd v).2; omega
  have hAbig : 7 * n + 30 ≤ 6 * A.card := by omega
  have hA_lt : 3 * A.card < 4 * n + 3 :=
    isTCoverable_two_card_lt hNoHc hAcq hdeg_c (hbig2_Hc A hAbig hAcq)
  exact ⟨A, B, hdisjAB, hA_lt, hBA, by omega, hAB_sum, hAcq, hBcq⟩

private lemma isTCoverable_two_of_big [Fintype V] {H : SimpleGraph V} {n d : ℕ}
    (hV : Fintype.card V = 31 * n / 6 + 15) (hNoH : ¬ friendshipGraph n ⊑ H)
    (hd_compl : ∀ v : V, (Hᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd : 3 * d < 8 * n + 18)
    (hcov_le : ∀ C : Finset V, n + 1 ≤ C.card → ∀ t,
      H.IsClique (C : Set V) → IsTCoverable H n C t → t ≤ 3)
    (hno3 : ∀ C : Finset V, 7 * n + 30 ≤ 6 * C.card →
      H.IsClique (C : Set V) → ¬ IsTCoverable H n C 3)
    {C : Finset V} (hCbig : 7 * n + 30 ≤ 6 * C.card) (hCcq : H.IsClique (C : Set V)) :
    IsTCoverable H n C 2 := by
  have hdeg : ∀ v ∈ C, 2 * n < (H.neighborsIn Finset.univ {v}).card := fun v _ ↦ by
    have hsum := card_neighborsIn_add_compl H v; have hub := hd_compl v; omega
  obtain ⟨t, ht⟩ := exists_isTCoverable hNoH hCcq (by omega) hdeg
  have ht_ge : 2 ≤ t := le_of_isTCoverable_of_card_gt hNoH hCcq hdeg ht (k := 2) (by omega)
  have ht_le : t ≤ 3 := hcov_le C (by omega) t hCcq ht
  have ht_ne3 : t ≠ 3 := fun h3 ↦ hno3 C hCbig hCcq (h3 ▸ ht)
  obtain rfl : t = 2 := by omega
  exact ht

end Helpers

/-! ### 2. Balanced Degrees with Every Big Clique 2-Coverable -/

section BalancedTwoCoverable

/-- Under balanced degrees (`3 * d < 8 * n + 18`) on `31 * n / 6 + 15` vertices in a graph `G`
containing neither `F_n` nor `F_nᶜ` in which every monochromatic clique `C` satisfying
`7 * n + 30 ≤ 6 * C.card` is `2`-coverable, there exist two disjoint cliques `A, B` of the same
color with `3 * A.card < 4 * n + 3`, `n + 1 ≤ B.card ≤ A.card`, and
`A.card + B.card = 7 * n / 3 + 18`. -/
theorem claim_twocliqq {V : Type*} [Fintype V] {G : SimpleGraph V} {n d : ℕ}
    (hV : Fintype.card V = 31 * n / 6 + 15)
    (hNoG : ¬ friendshipGraph n ⊑ G) (hNoGc : ¬ friendshipGraph n ⊑ Gᶜ)
    (hd_ub : ∀ v : V, (G.neighborsIn Finset.univ {v}).card ≤ d ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd_ex : ∃ v : V, (G.neighborsIn Finset.univ {v}).card = d ∨
      (Gᶜ.neighborsIn Finset.univ {v}).card = d)
    (hd : 3 * d < 8 * n + 18)
    (hbig2 : ∀ C : Finset V, 7 * n + 30 ≤ 6 * C.card →
      (G.IsClique (C : Set V) → IsTCoverable G n C 2) ∧
        (Gᶜ.IsClique (C : Set V) → IsTCoverable Gᶜ n C 2)) :
    ∃ A B : Finset V, Disjoint A B ∧ 3 * A.card < 4 * n + 3 ∧ B.card ≤ A.card ∧
      n + 1 ≤ B.card ∧ A.card + B.card = 7 * n / 3 + 18 ∧
      ((G.IsClique (A : Set V) ∧ G.IsClique (B : Set V)) ∨
        (Gᶜ.IsClique (A : Set V) ∧ Gᶜ.IsClique (B : Set V))) := by
  obtain ⟨v₀, hv₀⟩ := hd_ex
  have h2d : 31 * n / 6 + 14 ≤ 2 * d := by
    have hsum := card_neighborsIn_add_compl G v₀
    have hub := hd_ub v₀
    rcases hv₀ with hv₀ | hv₀ <;> omega
  have hd_lt : d < 3 * n := by
    have hlt := card_neighborsIn_lt_three_mul_of_not_friendshipGraph hNoG hNoGc v₀
    rcases hv₀ with hv₀ | hv₀ <;> omega
  obtain ⟨C, hC_card, hCcq | hCcq⟩ := exists_monochromatic_clique_of_not_friendshipGraph
    hNoG hNoGc (by omega) ⟨v₀, hv₀.imp Eq.ge Eq.ge⟩
  · have hCbig : 7 * n + 30 ≤ 6 * C.card := by omega
    obtain ⟨A, B, hdisj, hAub, hBA, hBlo, hsum, hAcq, hBcq⟩ :=
      claim_twocliqq_of_clique hV hNoG hNoGc hd_ub hd h2d (fun K hK ↦ (hbig2 K hK).2)
        hCcq hC_card ((hbig2 C hCbig).1 hCcq)
    exact ⟨A, B, hdisj, hAub, hBA, hBlo, hsum, Or.inr ⟨hAcq, hBcq⟩⟩
  · have hCbig : 7 * n + 30 ≤ 6 * C.card := by omega
    have hd_ub' : ∀ v : V, (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d ∧
        (Gᶜᶜ.neighborsIn Finset.univ {v}).card ≤ d := fun v ↦ by
      rw [compl_compl]; exact ⟨(hd_ub v).2, (hd_ub v).1⟩
    obtain ⟨A, B, hdisj, hAub, hBA, hBlo, hsum, hAcq, hBcq⟩ :=
      claim_twocliqq_of_clique (H := Gᶜ) hV hNoGc (by rw [compl_compl]; exact hNoG) hd_ub' hd h2d
        (fun K hK hKcq ↦ by rw [compl_compl] at hKcq ⊢; exact (hbig2 K hK).1 hKcq)
        hCcq hC_card ((hbig2 C hCbig).2 hCcq)
    rw [compl_compl] at hAcq hBcq
    exact ⟨A, B, hdisj, hAub, hBA, hBlo, hsum, Or.inl ⟨hAcq, hBcq⟩⟩

/-- For disjoint cliques `A, B` of `G` with `n + 1 ≤ B.card` and `A.card + B.card = 7 * n / 3 + 18`
in an `F_n`-free graph `G` on `31 * n / 6 + 15` vertices under `3 * d < 8 * n + 18`, if `vsA` is a
greedy `2`-covering sequence of `A` and `vsB` is a greedy `tB`-covering sequence of `B` with
`tB ≤ 3`, then some witness set `fanWitnessS G n B (vsB i)` is not disjoint from
`fanWitnessS G n A (vsA 0)`. -/
theorem claim_notalldisjoint {V : Type*} [Fintype V] {G : SimpleGraph V} {n d tB : ℕ}
    {A B : Finset V} {vsA : Fin 2 → V} {vsB : Fin tB → V}
    (hV : Fintype.card V = 31 * n / 6 + 15) (hNoG : ¬ friendshipGraph n ⊑ G)
    (hd_ub : ∀ v : V, (G.neighborsIn Finset.univ {v}).card ≤ d ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd : 3 * d < 8 * n + 18)
    (hdisjAB : Disjoint A B) (hAcq : G.IsClique (A : Set V)) (hBcq : G.IsClique (B : Set V))
    (hB_lo : n + 1 ≤ B.card) (hAB_sum : A.card + B.card = 7 * n / 3 + 18)
    (hvsA : IsGreedyCoveringSeq G n A 2 vsA) (htB : tB ≤ 3)
    (hvsB : IsGreedyCoveringSeq G n B tB vsB) :
    ∃ i : Fin tB, ¬ Disjoint (fanWitnessS G n B (vsB i)) (fanWitnessS G n A (vsA 0)) := by
  classical
  by_contra! hdisj_all
  have hvsA_mem := ((isGreedyCoveringSeq_iff G n A 2 vsA).mp hvsA).1
  have hvsB_prop := (isGreedyCoveringSeq_iff G n B tB vsB).mp hvsB
  have hBle : B.card ≤ 2 * n := by
    by_contra! hgt
    exact hNoG (friendshipGraph_isContained_of_isClique hBcq hgt)
  have htB_ge2 : 2 ≤ tB := by
    obtain ⟨b₀, hb₀⟩ := card_pos.mp (by omega : 0 < B.card)
    obtain ⟨i₀, _⟩ := hvsB_prop.2.1 b₀ hb₀
    have htB1 : 1 ≤ tB := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i₀)
    by_contra! hlt2
    obtain rfl : tB = 1 := by omega
    have hB_sub : B ⊆ fanWitnessC G n B (vsB 0) := fun b hb ↦ by
      obtain ⟨j, hj⟩ := hvsB_prop.2.1 b hb
      rwa [Subsingleton.elim j 0] at hj
    have hB_le_C := card_le_card hB_sub
    obtain ⟨hdegB0, _⟩ := fanWitnessS_two_mul_ge hV hNoG hd_ub hd hBcq (hvsB_prop.1 0)
    have hCB0_le := fanWitnessC_card_le hNoG hBcq (hvsB_prop.1 0) hdegB0
    omega
  let SA₀ := fanWitnessS G n A (vsA 0)
  let UB := Finset.univ.biUnion fun i : Fin tB ↦ fanWitnessS G n B (vsB i)
  have hUB_card : UB.card = ∑ i : Fin tB, (fanWitnessS G n B (vsB i)).card :=
    card_biUnion fun i _ j _ hij ↦ isGreedyCoveringSeq_disjoint_fanWitnessS hvsB hij
  have hdisj_UB_SA₀ : Disjoint UB SA₀ := Finset.disjoint_left.mpr fun x hx hSA ↦
    let ⟨i, _, hxi⟩ := mem_biUnion.mp hx
    Finset.disjoint_left.mp (hdisj_all i) hxi hSA
  have hSA₀_ge : A.card + n + 15 ≤ 2 * SA₀.card := by
    obtain ⟨_, hS0⟩ := fanWitnessS_two_mul_ge hV hNoG hd_ub hd hAcq (hvsA_mem 0)
    have hp := isGreedyCoveringSeq_prefix_sum_mul hvsA (m := 1) (by decide : 1 ≤ 2)
    have hf : Finset.univ.filter (fun i : Fin 2 ↦ i.val < 1) = {0} := by decide
    rw [hf, sum_singleton, one_mul] at hp
    dsimp only [SA₀]; omega
  have hUB_ge : 2 * B.card + 2 * n + 30 ≤ 2 * UB.card := by
    have hB_cov : B.card ≤ ∑ i : Fin tB, (fanWitnessC G n B (vsB i)).card := by
      have hfin := (isGreedyCoveringSeq_iff_finset G n B tB vsB).mp hvsB
      exact (congrArg Finset.card hfin.2.1.symm).trans_le card_biUnion_le
    have hS_each : ∀ i ∈ (Finset.univ : Finset (Fin tB)),
        2 * (fanWitnessC G n B (vsB i)).card + (n + 15) ≤
          2 * (fanWitnessS G n B (vsB i)).card := fun i _ ↦
      (fanWitnessS_two_mul_ge hV hNoG hd_ub hd hBcq (hvsB_prop.1 i)).2
    have hsum := sum_le_sum hS_each
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, ← hUB_card] at hsum
    have hmul : 2 * (n + 15) ≤ tB * (n + 15) := Nat.mul_le_mul_right _ htB_ge2
    omega
  have hinter_le : ((A ∪ B) ∩ (SA₀ ∪ UB)).card ≤ 4 := by
    have hA_SA₀ : A ∩ SA₀ = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (disjoint_fanWitnessS G n A (vsA 0)).symm
    have hB_UB : B ∩ UB = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
      (Finset.disjoint_left.mpr fun b hb hUB ↦
        let ⟨i, _, hbi⟩ := mem_biUnion.mp hUB
        Finset.disjoint_right.mp (disjoint_fanWitnessS G n B (vsB i)) hb hbi)
    have hB_SA₀ : (B ∩ SA₀).card ≤ 1 :=
      isClique_inter_isIndepSet_card_le_one hBcq (fanWitnessS_isIndepSet G n A (vsA 0))
    have hA_UB : (A ∩ UB).card ≤ tB := by
      rw [inter_biUnion]
      calc (Finset.univ.biUnion fun i : Fin tB ↦ A ∩ fanWitnessS G n B (vsB i)).card
          ≤ ∑ i : Fin tB, (A ∩ fanWitnessS G n B (vsB i)).card := card_biUnion_le
        _ ≤ ∑ _ : Fin tB, 1 := sum_le_sum fun i _ ↦
            isClique_inter_isIndepSet_card_le_one hAcq (fanWitnessS_isIndepSet G n B (vsB i))
        _ = tB := by simp
    have hEq : (A ∪ B) ∩ (SA₀ ∪ UB) = (B ∩ SA₀) ∪ (A ∩ UB) := by
      rw [inter_union_distrib_left, union_inter_distrib_right, union_inter_distrib_right,
        hA_SA₀, hB_UB, empty_union, union_empty]
    rw [hEq]
    exact (card_union_le _ _).trans (by omega)
  have hunion_eq := card_union_add_card_inter (A ∪ B) (SA₀ ∪ UB)
  have hunion_le : ((A ∪ B) ∪ (SA₀ ∪ UB)).card ≤ Fintype.card V := card_le_univ _
  rw [card_union_of_disjoint hdisjAB, card_union_of_disjoint hdisj_UB_SA₀.symm] at hunion_eq
  omega

/-- Under balanced degrees (`3 * d < 8 * n + 18`) on `31 * n / 6 + 15` vertices in an `F_n`-free
graph `G`, if `A, B` are cliques of `G` with `B.card ≤ A.card` and
`A.card + B.card = 7 * n / 3 + 18`, `vsA` is a greedy `2`-covering sequence of `A`, and `vsB` is a
greedy `tB`-covering sequence of `B`, then for every `i : Fin tB`:
- `n + 14 ≤ 2 * (fanWitnessS G n B (vsB i)).card`,
- `2 * (A \ fanWitnessC G n A (vsA 0)).card + n + 14 ≤ 2 * (fanWitnessS G n A (vsA 0)).card`,
- `5 * n + 45 ≤ 3 * ((fanWitnessS G n A (vsA 0)).card + (A \ fanWitnessC G n A (vsA 0)).card)`. -/
theorem claim_lastclaim {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {n d tB : ℕ} {A B : Finset V} {vsA : Fin 2 → V} {vsB : Fin tB → V}
    (hV : Fintype.card V = 31 * n / 6 + 15) (hNoG : ¬ friendshipGraph n ⊑ G)
    (hd_ub : ∀ v : V, (G.neighborsIn Finset.univ {v}).card ≤ d ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd : 3 * d < 8 * n + 18)
    (hAcq : G.IsClique (A : Set V)) (hBcq : G.IsClique (B : Set V))
    (hBA : B.card ≤ A.card) (hAB_sum : A.card + B.card = 7 * n / 3 + 18)
    (hvsA : IsGreedyCoveringSeq G n A 2 vsA) (hvsB : IsGreedyCoveringSeq G n B tB vsB)
    (i : Fin tB) :
    n + 14 ≤ 2 * (fanWitnessS G n B (vsB i)).card ∧
      2 * (A \ fanWitnessC G n A (vsA 0)).card + n + 14 ≤
        2 * (fanWitnessS G n A (vsA 0)).card ∧
      5 * n + 45 ≤
        3 * ((fanWitnessS G n A (vsA 0)).card + (A \ fanWitnessC G n A (vsA 0)).card) := by
  have hvsA_mem := ((isGreedyCoveringSeq_iff G n A 2 vsA).mp hvsA).1
  have hvsB_mem := ((isGreedyCoveringSeq_iff G n B tB vsB).mp hvsB).1
  obtain ⟨_, hSB⟩ := fanWitnessS_two_mul_ge hV hNoG hd_ub hd hBcq (hvsB_mem i)
  obtain ⟨_, hSA⟩ := fanWitnessS_two_mul_ge hV hNoG hd_ub hd hAcq (hvsA_mem 0)
  have hp := isGreedyCoveringSeq_prefix_sum_mul hvsA (m := 1) (by decide : 1 ≤ 2)
  have hf : Finset.univ.filter (fun j : Fin 2 ↦ j.val < 1) = {0} := by decide
  rw [hf, sum_singleton, one_mul] at hp
  have hsdiff : (A \ fanWitnessC G n A (vsA 0)).card + (fanWitnessC G n A (vsA 0)).card = A.card :=
    card_sdiff_add_card_eq_card (fanWitnessC_subset G n A (vsA 0))
  exact ⟨by omega, by omega, by omega⟩

private lemma friendshipGraph_compl_of_subcase_large_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {A B : Finset V} {vA wB a : V}
    (hdisjAB : Disjoint A B) (haSA : a ∈ fanWitnessS G n A vA)
    (hBSA_le : (B ∩ fanWitnessS G n A vA).card ≤ 1)
    (hSB'_card : (fanWitnessS G n B wB).card - 2 ≤ ((fanWitnessS G n B wB).erase a \ A).card)
    (hSB_lo : n + 14 ≤ 2 * (fanWitnessS G n B wB).card)
    (hSA_RA : 2 * (A \ fanWitnessC G n A vA).card + n + 14 ≤ 2 * (fanWitnessS G n A vA).card)
    (hSA_sum : 5 * n + 45 ≤
      3 * ((fanWitnessS G n A vA).card + (A \ fanWitnessC G n A vA).card))
    (hW_nb : ((fanWitnessS G n A vA ∪ fanWitnessS G n B wB).erase a ∪
      (A \ fanWitnessC G n A vA) ∪ (B \ fanWitnessC G n B wB)) ⊆ Gᶜ.neighborsIn Finset.univ {a})
    (hcase : n ≤ 3 * (B \ fanWitnessC G n B wB).card) :
    friendshipGraph n ⊑ Gᶜ := by
  let S_A := fanWitnessS G n A vA
  let R_A := A \ fanWitnessC G n A vA
  let S_B := fanWitnessS G n B wB
  let R_B := B \ fanWitnessC G n B wB
  let S_B' := S_B.erase a \ A
  let W := (S_A ∪ S_B).erase a ∪ R_A ∪ R_B
  have hSA_ind := fanWitnessS_isIndepSet G n A vA
  have hdisj_SA_A := disjoint_fanWitnessS G n A vA
  have hdisj_SB_B := disjoint_fanWitnessS G n B wB
  let k₁ := (n + 2) / 3
  obtain ⟨X₁, Y₁, hX₁, hY₁, hX₁c, _, M₁, hM₁, hMc₁⟩ :=
    exists_complete_bipartite_match (X := S_B') (Y := R_B) (k := k₁)
      (hdisj_SB_B.mono (sdiff_subset.trans (erase_subset a S_B)) sdiff_subset)
      (by dsimp only [k₁, S_B', S_B] at *; omega) (by dsimp only [k₁, R_B] at *; omega)
      (fun x hx y hy ↦ compl_adj_of_mem_fanWitnessS_sdiff
        (erase_subset a S_B (sdiff_subset hx)) hy)
  let U₁ := X₁ ∪ Y₁
  have hdisj_U₁_RA : Disjoint U₁ R_A := disjoint_union_left.mpr
    ⟨disjoint_sdiff_self_left.mono hX₁ sdiff_subset,
      hdisjAB.symm.mono (hY₁.trans sdiff_subset) sdiff_subset⟩
  let S_A' := S_A.erase a \ U₁
  have hSA'_card : S_A.card - k₁ - 2 ≤ S_A'.card := by
    have heq := card_sdiff_add_card_inter (S_A.erase a) U₁
    have hsub : S_A.erase a ∩ U₁ ⊆ X₁ ∪ (B ∩ S_A) := fun x hx ↦ by
      obtain ⟨hxSA, hxU₁⟩ := mem_inter.mp hx
      rcases mem_union.mp hxU₁ with hxX | hxY
      · exact mem_union_left _ hxX
      · exact mem_union_right _ (mem_inter.mpr ⟨sdiff_subset (hY₁ hxY), erase_subset a S_A hxSA⟩)
    have hinter := (card_le_card hsub).trans (card_union_le _ _)
    have her := card_erase_of_mem haSA
    dsimp only [S_A', S_A] at *; omega
  obtain ⟨X₂, Y₂, hX₂, hY₂, hX₂c, _, M₂, hM₂, hMc₂⟩ :=
    exists_complete_bipartite_match (X := S_A') (Y := R_A) (k := R_A.card)
      (hdisj_SA_A.mono (sdiff_subset.trans (erase_subset a S_A)) sdiff_subset)
      (by dsimp only [k₁, S_A, R_A] at *; omega) le_rfl
      (fun x hx y hy ↦ compl_adj_of_mem_fanWitnessS_sdiff
        (erase_subset a S_A (sdiff_subset hx)) hy)
  let P₃ := S_A' \ X₂
  have hP₃c : P₃.card = S_A'.card - R_A.card := by rw [card_sdiff_of_subset hX₂, hX₂c]
  obtain ⟨M₃, hM₃, hMc₃⟩ := isMatchOn_pair_clique ((G.isClique_compl.mpr hSA_ind).subset
    (sdiff_subset.trans (sdiff_subset.trans (erase_subset a S_A))))
  change Gᶜ.IsMatchOn P₃ M₃ at hM₃
  change matchedOn P₃ M₃ = 2 * (P₃.card / 2) at hMc₃
  obtain ⟨M₂₃, hM₂₃, hMc₂₃⟩ := isMatchOn_union_disjoint (disjoint_union_left.mpr
    ⟨disjoint_sdiff_self_right, (hdisj_SA_A.mono
      (sdiff_subset.trans (sdiff_subset.trans (erase_subset a S_A)))
      (hY₂.trans sdiff_subset)).symm⟩) hM₂ hM₃
  obtain ⟨Mall, hMall, hMcall⟩ := isMatchOn_union_disjoint (disjoint_union_right.mpr
    ⟨disjoint_union_right.mpr ⟨disjoint_sdiff_self_right.mono_right hX₂,
      hdisj_U₁_RA.mono_right hY₂⟩,
      disjoint_sdiff_self_right.mono_right sdiff_subset⟩) hM₁ hM₂₃
  have hsub_W : U₁ ∪ ((X₂ ∪ Y₂) ∪ P₃) ⊆ W := by
    have hX₁W : X₁ ⊆ W := fun x hx ↦ mem_union_left _ (mem_union_left _
      (mem_erase.mpr ⟨(mem_erase.mp (sdiff_subset (hX₁ hx))).1,
        mem_union_right _ (erase_subset a S_B (sdiff_subset (hX₁ hx)))⟩))
    have hSA'W : S_A' ⊆ W := fun x hx ↦ mem_union_left _ (mem_union_left _
      (mem_erase.mpr ⟨(mem_erase.mp (sdiff_subset hx)).1,
        mem_union_left _ (erase_subset a S_A (sdiff_subset hx))⟩))
    exact union_subset (union_subset hX₁W (hY₁.trans subset_union_right))
      (union_subset (union_subset (hX₂.trans hSA'W)
        (hY₂.trans (subset_union_right.trans subset_union_left)))
        (sdiff_subset.trans hSA'W))
  exact friendshipGraph_isContained_of_isMatchOn_neighborsIn (hsub_W.trans hW_nb) hMall
    (by rw [hMcall, hMc₁, hMc₂₃, hMc₂, hMc₃, hP₃c]; dsimp only [k₁, S_A, R_A] at *; omega)

private lemma friendshipGraph_compl_of_subcase_small_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {A B : Finset V} {vA wB a : V}
    (hdisjAB : Disjoint A B) (hAB_sum : A.card + B.card = 7 * n / 3 + 18)
    (haSA : a ∈ fanWitnessS G n A vA) (haSB : a ∈ fanWitnessS G n B wB)
    (hASB_le : (A ∩ fanWitnessS G n B wB).card ≤ 1)
    (hBSA_le : (B ∩ fanWitnessS G n A vA).card ≤ 1)
    (hSB'_card : (fanWitnessS G n B wB).card - 2 ≤ ((fanWitnessS G n B wB).erase a \ A).card)
    (hSA2 : 2 * (fanWitnessC G n A vA).card + n + 15 ≤ 2 * (fanWitnessS G n A vA).card)
    (hSB2 : 2 * (fanWitnessC G n B wB).card + n + 15 ≤ 2 * (fanWitnessS G n B wB).card)
    (hSA_RA : 2 * (A \ fanWitnessC G n A vA).card + n + 14 ≤ 2 * (fanWitnessS G n A vA).card)
    (hI_ub : 6 * (fanWitnessS G n A vA ∩ fanWitnessS G n B wB).card ≤ max (8 * n + 4) (7 * n + 29))
    (hW_nb : ((fanWitnessS G n A vA ∪ fanWitnessS G n B wB).erase a ∪
      (A \ fanWitnessC G n A vA) ∪ (B \ fanWitnessC G n B wB)) ⊆ Gᶜ.neighborsIn Finset.univ {a})
    (hcase : 3 * (B \ fanWitnessC G n B wB).card < n) :
    friendshipGraph n ⊑ Gᶜ := by
  let S_A := fanWitnessS G n A vA
  let R_A := A \ fanWitnessC G n A vA
  let S_B := fanWitnessS G n B wB
  let R_B := B \ fanWitnessC G n B wB
  let S_B' := S_B.erase a \ A
  let W := (S_A ∪ S_B).erase a ∪ R_A ∪ R_B
  have hSA_ind := fanWitnessS_isIndepSet G n A vA
  have hSB_ind := fanWitnessS_isIndepSet G n B wB
  have hdisj_SA_A := disjoint_fanWitnessS G n A vA
  have hdisj_SB_B := disjoint_fanWitnessS G n B wB
  obtain ⟨X₁, Y₁, hX₁, hY₁, hX₁c, hY₁c, M₁, hM₁, hMc₁⟩ :=
    exists_complete_bipartite_match (X := S_B') (Y := R_B) (k := R_B.card)
      (hdisj_SB_B.mono (sdiff_subset.trans (erase_subset a S_B)) sdiff_subset)
      (by dsimp only [S_B', S_B, R_B] at *; omega) le_rfl
      (fun x hx y hy ↦ compl_adj_of_mem_fanWitnessS_sdiff
        (erase_subset a S_B (sdiff_subset hx)) hy)
  have hY₁_eq : Y₁ = R_B := eq_of_subset_of_card_le hY₁ hY₁c.ge
  rw [hY₁_eq] at hM₁ hMc₁
  let U₁ := X₁ ∪ R_B
  have hdisj_U₁_RA : Disjoint U₁ R_A := disjoint_union_left.mpr
    ⟨disjoint_sdiff_self_left.mono hX₁ sdiff_subset,
      hdisjAB.symm.mono sdiff_subset sdiff_subset⟩
  let S_A' := S_A.erase a \ U₁
  have hSA'_card : S_A.card - R_B.card - 2 ≤ S_A'.card := by
    have heq := card_sdiff_add_card_inter (S_A.erase a) U₁
    have hsub : S_A.erase a ∩ U₁ ⊆ X₁ ∪ (B ∩ S_A) := fun x hx ↦ by
      obtain ⟨hxSA, hxU₁⟩ := mem_inter.mp hx
      rcases mem_union.mp hxU₁ with hxX | hxY
      · exact mem_union_left _ hxX
      · exact mem_union_right _ (mem_inter.mpr ⟨sdiff_subset hxY, erase_subset a S_A hxSA⟩)
    have hinter := (card_le_card hsub).trans (card_union_le _ _)
    have her := card_erase_of_mem haSA
    dsimp only [S_A', S_A] at *; omega
  obtain ⟨X₂, Y₂, hX₂, hY₂, hX₂c, hY₂c, M₂, hM₂, hMc₂⟩ :=
    exists_complete_bipartite_match (X := S_A') (Y := R_A) (k := R_A.card)
      (hdisj_SA_A.mono (sdiff_subset.trans (erase_subset a S_A)) sdiff_subset)
      (by dsimp only [S_A, R_A, R_B] at *; omega) le_rfl
      (fun x hx y hy ↦ compl_adj_of_mem_fanWitnessS_sdiff
        (erase_subset a S_A (sdiff_subset hx)) hy)
  have hY₂_eq : Y₂ = R_A := eq_of_subset_of_card_le hY₂ hY₂c.ge
  rw [hY₂_eq] at hM₂ hMc₂
  let U₂ := X₂ ∪ R_A
  let P₃ := S_A' \ X₂
  let P₄ := (S_B.erase a \ S_A) \ (X₁ ∪ R_A)
  obtain ⟨M₃, hM₃, hMc₃⟩ := isMatchOn_pair_clique ((G.isClique_compl.mpr hSA_ind).subset
    (sdiff_subset.trans (sdiff_subset.trans (erase_subset a S_A))))
  change Gᶜ.IsMatchOn P₃ M₃ at hM₃
  change matchedOn P₃ M₃ = 2 * (P₃.card / 2) at hMc₃
  obtain ⟨M₄, hM₄, hMc₄⟩ := isMatchOn_pair_clique ((G.isClique_compl.mpr hSB_ind).subset
    (sdiff_subset.trans (sdiff_subset.trans (erase_subset a S_B))))
  change Gᶜ.IsMatchOn P₄ M₄ at hM₄
  change matchedOn P₄ M₄ = 2 * (P₄.card / 2) at hMc₄
  have hdisj_12 : Disjoint U₁ U₂ := disjoint_union_right.mpr
    ⟨disjoint_sdiff_self_right.mono_right hX₂, hdisj_U₁_RA⟩
  have hdisj_12_3 : Disjoint (U₁ ∪ U₂) P₃ := disjoint_union_left.mpr
    ⟨disjoint_sdiff_self_right.mono_right sdiff_subset,
      disjoint_union_left.mpr ⟨disjoint_sdiff_self_right,
        (hdisj_SA_A.mono (sdiff_subset.trans (sdiff_subset.trans (erase_subset a S_A)))
          sdiff_subset).symm⟩⟩
  have hdisj_123_4 : Disjoint (U₁ ∪ U₂ ∪ P₃) P₄ := by
    refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
    · exact disjoint_union_left.mpr
        ⟨disjoint_sdiff_self_right.mono_left subset_union_left,
          (hdisj_SB_B.mono (sdiff_subset.trans (sdiff_subset.trans (erase_subset a S_B)))
            sdiff_subset).symm⟩
    · exact disjoint_union_left.mpr
        ⟨(disjoint_sdiff_self_right.mono_left (hX₂.trans (sdiff_subset.trans
            (erase_subset a S_A)))).mono_right sdiff_subset,
          disjoint_sdiff_self_right.mono_left subset_union_right⟩
    · exact (disjoint_sdiff_self_right.mono_left (sdiff_subset.trans (sdiff_subset.trans
        (erase_subset a S_A)))).mono_right sdiff_subset
  obtain ⟨M₁₂, hM₁₂, hMc₁₂⟩ := isMatchOn_union_disjoint hdisj_12 hM₁ hM₂
  obtain ⟨M₁₂₃, hM₁₂₃, hMc₁₂₃⟩ := isMatchOn_union_disjoint hdisj_12_3 hM₁₂ hM₃
  obtain ⟨Mall, hMall, hMcall⟩ := isMatchOn_union_disjoint hdisj_123_4 hM₁₂₃ hM₄
  have hpart_eq : U₁ ∪ U₂ ∪ P₃ ∪ P₄ = W := by
    ext x
    simp only [U₁, U₂, P₃, P₄, S_A', W, mem_union, mem_sdiff, mem_erase]
    constructor
    · rintro ((((hxX₁ | hxRB) | (hxX₂ | hxRA)) | ⟨⟨⟨hne, hxSA⟩, _⟩, _⟩) | ⟨⟨⟨hne, hxSB⟩, _⟩, _⟩)
      · have hx' := mem_erase.mp (sdiff_subset (hX₁ hxX₁))
        exact Or.inl (Or.inl ⟨hx'.1, Or.inr hx'.2⟩)
      · exact Or.inr hxRB
      · have hx' := mem_erase.mp (sdiff_subset (hX₂ hxX₂))
        exact Or.inl (Or.inl ⟨hx'.1, Or.inl hx'.2⟩)
      · exact Or.inl (Or.inr hxRA)
      · exact Or.inl (Or.inl ⟨hne, Or.inl hxSA⟩)
      · exact Or.inl (Or.inl ⟨hne, Or.inr hxSB⟩)
    · intro hxW
      by_cases hxU₁ : x ∈ X₁ ∨ x ∈ R_B
      · exact Or.inl (Or.inl (Or.inl hxU₁))
      · by_cases hxRA : x ∈ R_A
        · exact Or.inl (Or.inl (Or.inr (Or.inr hxRA)))
        · rcases hxW with (⟨hne, hxSA | hxSB⟩ | hxRA') | hxRB'
          · by_cases hxX₂ : x ∈ X₂
            · exact Or.inl (Or.inl (Or.inr (Or.inl hxX₂)))
            · exact Or.inl (Or.inr ⟨⟨⟨hne, hxSA⟩, hxU₁⟩, hxX₂⟩)
          · by_cases hxSA : x ∈ S_A
            · by_cases hxX₂ : x ∈ X₂
              · exact Or.inl (Or.inl (Or.inr (Or.inl hxX₂)))
              · exact Or.inl (Or.inr ⟨⟨⟨hne, hxSA⟩, hxU₁⟩, hxX₂⟩)
            · exact Or.inr ⟨⟨⟨hne, hxSB⟩, hxSA⟩, fun h ↦ h.elim (fun h1 ↦ hxU₁ (Or.inl h1)) hxRA⟩
          · exact (hxRA hxRA').elim
          · exact (hxU₁ (Or.inr hxRB')).elim
  have hW_card_split : W.card = 2 * R_B.card + 2 * R_A.card + P₃.card + P₄.card := by
    have hU₁c : U₁.card = 2 * R_B.card := by
      dsimp only [U₁]
      rw [card_union_of_disjoint (hdisj_SB_B.mono (hX₁.trans (sdiff_subset.trans
        (erase_subset a S_B))) sdiff_subset), hX₁c]
      dsimp only [R_B]; omega
    have hU₂c : U₂.card = 2 * R_A.card := by
      dsimp only [U₂]
      rw [card_union_of_disjoint (hdisj_SA_A.mono (hX₂.trans (sdiff_subset.trans
        (erase_subset a S_A))) sdiff_subset), hX₂c]
      dsimp only [R_A]; omega
    rw [← hpart_eq, card_union_of_disjoint hdisj_123_4, card_union_of_disjoint hdisj_12_3,
      card_union_of_disjoint hdisj_12, hU₁c, hU₂c]
  have hW_ge : 2 * n + 2 ≤ W.card := by
    let W₀ := (S_A ∪ S_B) ∪ (R_A ∪ R_B)
    have ha_not_RAB : a ∉ R_A ∪ R_B := fun h ↦ (mem_union.mp h).elim
      (fun hRA ↦ Finset.disjoint_left.mp hdisj_SA_A haSA (sdiff_subset hRA))
      (fun hRB ↦ Finset.disjoint_left.mp hdisj_SB_B haSB (sdiff_subset hRB))
    have hW_eq : W = W₀.erase a := by
      ext x; simp only [W, W₀, mem_union, mem_erase]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim (fun ⟨hne, hu⟩ ↦ ⟨hne, Or.inl hu⟩)
          fun hRA ↦ ⟨fun heq ↦ ha_not_RAB (heq ▸ mem_union_left _ hRA), Or.inr (Or.inl hRA)⟩)
          (fun hRB ↦ ⟨fun heq ↦ ha_not_RAB (heq ▸ mem_union_right _ hRB), Or.inr (Or.inr hRB)⟩),
        fun ⟨hne, h⟩ ↦ h.elim (fun hu ↦ Or.inl (Or.inl ⟨hne, hu⟩))
          (fun hr ↦ hr.elim (Or.inl ∘ Or.inr) Or.inr)⟩
    have hW₀_er : W.card + 1 = W₀.card := by
      rw [hW_eq]; exact card_erase_add_one (mem_union_left _ (mem_union_left _ haSA))
    have hW₀_un := card_union_add_card_inter (S_A ∪ S_B) (R_A ∪ R_B)
    have hSAB_un := card_union_add_card_inter S_A S_B
    have hRAB_un : (R_A ∪ R_B).card = R_A.card + R_B.card :=
      card_union_of_disjoint (hdisjAB.mono sdiff_subset sdiff_subset)
    have hinter_W₀ : ((S_A ∪ S_B) ∩ (R_A ∪ R_B)).card ≤ 2 := by
      have hsub : (S_A ∪ S_B) ∩ (R_A ∪ R_B) ⊆ (B ∩ S_A) ∪ (A ∩ S_B) := fun x hx ↦ by
        obtain ⟨hxS, hxR⟩ := mem_inter.mp hx
        rcases mem_union.mp hxS with hxSA | hxSB <;> rcases mem_union.mp hxR with hxRA | hxRB
        · exact (Finset.disjoint_left.mp hdisj_SA_A hxSA (sdiff_subset hxRA)).elim
        · exact mem_union_left _ (mem_inter.mpr ⟨sdiff_subset hxRB, hxSA⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨sdiff_subset hxRA, hxSB⟩)
        · exact (Finset.disjoint_left.mp hdisj_SB_B hxSB (sdiff_subset hxRB)).elim
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by dsimp only [S_A, S_B]; omega))
    have hsdiffA := card_sdiff_add_card_eq_card (fanWitnessC_subset G n A vA)
    have hsdiffB := card_sdiff_add_card_eq_card (fanWitnessC_subset G n B wB)
    change W₀.card + ((S_A ∪ S_B) ∩ (R_A ∪ R_B)).card =
      (S_A ∪ S_B).card + (R_A ∪ R_B).card at hW₀_un
    dsimp only [S_A, S_B, R_A, R_B] at *; omega
  rw [hpart_eq] at hMall hMcall
  exact friendshipGraph_isContained_of_isMatchOn_neighborsIn hW_nb hMall
    (by rw [hMcall, hMc₁₂₃, hMc₁₂, hMc₁, hMc₂, hMc₃, hMc₄]; omega)

private lemma false_of_balanced_two_coverable_black {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n d : ℕ} (hV : Fintype.card V = 31 * n / 6 + 15)
    (hNoG : ¬ friendshipGraph n ⊑ G) (hNoGc : ¬ friendshipGraph n ⊑ Gᶜ)
    (hd_ub : ∀ v : V, (G.neighborsIn Finset.univ {v}).card ≤ d ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd : 3 * d < 8 * n + 18)
    (hcovB_le : ∀ t, ∀ B : Finset V, n + 1 ≤ B.card → G.IsClique (B : Set V) →
      IsTCoverable G n B t → t ≤ 3)
    (hbig2_G : ∀ C : Finset V, 7 * n + 30 ≤ 6 * C.card →
      G.IsClique (C : Set V) → IsTCoverable G n C 2)
    (hbig2_Gc : ∀ C : Finset V, 7 * n + 30 ≤ 6 * C.card →
      Gᶜ.IsClique (C : Set V) → IsTCoverable Gᶜ n C 2)
    {A B : Finset V} (hdisjAB : Disjoint A B) (hBA : B.card ≤ A.card)
    (hB_lo : n + 1 ≤ B.card) (hAB_sum : A.card + B.card = 7 * n / 3 + 18)
    (hAcq : G.IsClique (A : Set V)) (hBcq : G.IsClique (B : Set V)) :
    False := by
  classical
  have hAcov : IsTCoverable G n A 2 := hbig2_G A (by omega) hAcq
  obtain ⟨_, ⟨vsA, hvsA⟩, _⟩ := (isTCoverable_iff G n A 2).mp hAcov
  have hdegB : ∀ v ∈ B, 2 * n < (G.neighborsIn Finset.univ {v}).card := fun v _ ↦ by
    have h2 := (degree_two_mul_ge hV hd_ub hd v).1; omega
  obtain ⟨tB, htB_cov⟩ := exists_isTCoverable hNoG hBcq (by omega) hdegB
  have htB_le : tB ≤ 3 := hcovB_le tB B hB_lo hBcq htB_cov
  obtain ⟨_, ⟨vsB, hvsB⟩, _⟩ := (isTCoverable_iff G n B tB).mp htB_cov
  obtain ⟨i, hnot_disj⟩ :=
    claim_notalldisjoint hV hNoG hd_ub hd hdisjAB hAcq hBcq hB_lo hAB_sum hvsA htB_le hvsB
  obtain ⟨a, haSB, haSA⟩ := Finset.not_disjoint_iff.mp hnot_disj
  obtain ⟨hSB_lo, hSA_RA, hSA_sum⟩ :=
    claim_lastclaim hV hNoG hd_ub hd hAcq hBcq hBA hAB_sum hvsA hvsB i
  let vA := vsA 0
  let wB := vsB i
  have hSA_ind := fanWitnessS_isIndepSet G n A vA
  have hSB_ind := fanWitnessS_isIndepSet G n B wB
  have hW_nb : ((fanWitnessS G n A vA ∪ fanWitnessS G n B wB).erase a ∪
      (A \ fanWitnessC G n A vA) ∪ (B \ fanWitnessC G n B wB)) ⊆
      Gᶜ.neighborsIn Finset.univ {a} := fun u hu ↦ by
    refine mem_neighborsIn.mpr ⟨mem_univ u, a, mem_singleton_self a, ?_⟩
    rcases mem_union.mp hu with h1 | hRB
    · rcases mem_union.mp h1 with hSAB | hRA
      · obtain ⟨hne, huU⟩ := mem_erase.mp hSAB
        rcases mem_union.mp huU with huSA | huSB
        · exact (compl_adj G a u).mpr ⟨hne.symm, hSA_ind haSA huSA hne.symm⟩
        · exact (compl_adj G a u).mpr ⟨hne.symm, hSB_ind haSB huSB hne.symm⟩
      · exact compl_adj_of_mem_fanWitnessS_sdiff haSA hRA
    · exact compl_adj_of_mem_fanWitnessS_sdiff haSB hRB
  have hASB_le : (A ∩ fanWitnessS G n B wB).card ≤ 1 :=
    isClique_inter_isIndepSet_card_le_one hAcq hSB_ind
  have hBSA_le : (B ∩ fanWitnessS G n A vA).card ≤ 1 :=
    isClique_inter_isIndepSet_card_le_one hBcq hSA_ind
  have hSB'_card : (fanWitnessS G n B wB).card - 2 ≤
      ((fanWitnessS G n B wB).erase a \ A).card := by
    have heq := card_sdiff_add_card_inter ((fanWitnessS G n B wB).erase a) A
    have hsub : (fanWitnessS G n B wB).erase a ∩ A ⊆ A ∩ fanWitnessS G n B wB := fun x hx ↦
      mem_inter.mpr ⟨(mem_inter.mp hx).2, erase_subset a _ (mem_inter.mp hx).1⟩
    have hle := card_le_card hsub
    have her := card_erase_of_mem haSB
    dsimp only [wB] at *; omega
  by_cases hcase : n ≤ 3 * (B \ fanWitnessC G n B wB).card
  · exact hNoGc (friendshipGraph_compl_of_subcase_large_sdiff hdisjAB haSA hBSA_le hSB'_card
      hSB_lo hSA_RA hSA_sum hW_nb hcase)
  · push Not at hcase
    have hI_ub : 6 * (fanWitnessS G n A vA ∩ fanWitnessS G n B wB).card ≤
        max (8 * n + 4) (7 * n + 29) := by
      by_cases hIbig : 7 * n + 30 ≤ 6 * (fanWitnessS G n A vA ∩ fanWitnessS G n B wB).card
      · have hIcq : Gᶜ.IsClique ((fanWitnessS G n A vA ∩ fanWitnessS G n B wB : Finset V) :
            Set V) := (G.isClique_compl.mpr hSA_ind).subset inter_subset_left
        have hdegI : ∀ v ∈ fanWitnessS G n A vA ∩ fanWitnessS G n B wB,
            2 * n < (Gᶜ.neighborsIn Finset.univ {v}).card := fun v _ ↦ by
          have h2 := (degree_two_mul_ge hV hd_ub hd v).2; omega
        have hlt := isTCoverable_two_card_lt hNoGc hIcq hdegI (hbig2_Gc _ hIbig hIcq)
        omega
      · omega
    have hvA_mem := ((isGreedyCoveringSeq_iff G n A 2 vsA).mp hvsA).1 0
    have hwB_mem := ((isGreedyCoveringSeq_iff G n B tB vsB).mp hvsB).1 i
    obtain ⟨_, hSA2⟩ := fanWitnessS_two_mul_ge hV hNoG hd_ub hd hAcq hvA_mem
    obtain ⟨_, hSB2⟩ := fanWitnessS_two_mul_ge hV hNoG hd_ub hd hBcq hwB_mem
    exact hNoGc (friendshipGraph_compl_of_subcase_small_sdiff hdisjAB hAB_sum haSA haSB hASB_le
      hBSA_le hSB'_card hSA2 hSB2 hSA_RA hI_ub hW_nb hcase)

/-- If `G` is a graph on `31 * n / 6 + 15` vertices whose maximum degree in `G` and `Gᶜ` is `d`
with `3 * d < 8 * n + 18`, every monochromatic clique of order at least `n + 1` is at most
`3`-coverable, and every monochromatic clique `C` satisfying `7 * n + 30 ≤ 6 * C.card` is
`2`-coverable, then either `G` or `Gᶜ` contains `friendshipGraph n`. -/
theorem case_balanced_two_coverable {V : Type*} [Fintype V] {G : SimpleGraph V} {n d : ℕ}
    (hV : Fintype.card V = 31 * n / 6 + 15)
    (hd_ub : ∀ v : V, (G.neighborsIn Finset.univ {v}).card ≤ d ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd_ex : ∃ v : V, (G.neighborsIn Finset.univ {v}).card = d ∨
      (Gᶜ.neighborsIn Finset.univ {v}).card = d)
    (hd : 3 * d < 8 * n + 18)
    (hcov : ∀ C : Finset V, n + 1 ≤ C.card → ∀ t,
      (G.IsClique (C : Set V) ∧ IsTCoverable G n C t) ∨
        (Gᶜ.IsClique (C : Set V) ∧ IsTCoverable Gᶜ n C t) → t ≤ 3)
    (hbig2 : ∀ C : Finset V, 7 * n + 30 ≤ 6 * C.card →
      (G.IsClique (C : Set V) → IsTCoverable G n C 2) ∧
        (Gᶜ.IsClique (C : Set V) → IsTCoverable Gᶜ n C 2)) :
    friendshipGraph n ⊑ G ∨ friendshipGraph n ⊑ Gᶜ := by
  by_contra hNo
  obtain ⟨hNoG, hNoGc⟩ := not_or.mp hNo
  obtain ⟨A, B, hdisjAB, _, hBA, hB_lo, hAB_sum, ⟨hAcq, hBcq⟩ | ⟨hAcq, hBcq⟩⟩ :=
    claim_twocliqq hV hNoG hNoGc hd_ub hd_ex hd hbig2
  · exact false_of_balanced_two_coverable_black hV hNoG hNoGc hd_ub hd
      (fun t K hK hKcq hKcov ↦ hcov K hK t (Or.inl ⟨hKcq, hKcov⟩))
      (fun K hK ↦ (hbig2 K hK).1) (fun K hK ↦ (hbig2 K hK).2)
      hdisjAB hBA hB_lo hAB_sum hAcq hBcq
  · have hd_ub' : ∀ v : V, (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d ∧
        (Gᶜᶜ.neighborsIn Finset.univ {v}).card ≤ d := fun v ↦ by
      rw [compl_compl]; exact ⟨(hd_ub v).2, (hd_ub v).1⟩
    exact false_of_balanced_two_coverable_black (G := Gᶜ) hV hNoGc
      (by rw [compl_compl]; exact hNoG) hd_ub' hd
      (fun t K hK hKcq hKcov ↦ hcov K hK t (Or.inr ⟨hKcq, hKcov⟩))
      (fun K hK ↦ (hbig2 K hK).2)
      (fun K hK hKcq ↦ by rw [compl_compl] at hKcq ⊢; exact (hbig2 K hK).1 hKcq)
      hdisjAB hBA hB_lo hAB_sum hAcq hBcq

end BalancedTwoCoverable

/-! ### 3. Main Upper Bound on Fan Ramsey Numbers -/

section MainResult

/-- Every finite graph `G` on `31 * n / 6 + 15` vertices (`1 ≤ n`) either contains the friendship
graph `friendshipGraph n` or has complement `Gᶜ` containing `friendshipGraph n`. -/
theorem friendshipGraph_or_compl_of_card_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (hn : 1 ≤ n) (hV : Fintype.card V = 31 * n / 6 + 15) :
    friendshipGraph n ⊑ G ∨ friendshipGraph n ⊑ Gᶜ := by
  classical
  have huniv_ne : (Finset.univ : Finset V).Nonempty :=
    card_pos.mp (by rw [card_univ, hV]; omega)
  let degMax (v : V) : ℕ :=
    max (G.neighborsIn Finset.univ {v}).card (Gᶜ.neighborsIn Finset.univ {v}).card
  obtain ⟨v₀, _, hv₀_max⟩ := exists_max_image Finset.univ degMax huniv_ne
  let d := degMax v₀
  have hd_ub : ∀ v : V, (G.neighborsIn Finset.univ {v}).card ≤ d ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d := fun v ↦
    ⟨(le_max_left _ _).trans (hv₀_max v (mem_univ v)),
      (le_max_right _ _).trans (hv₀_max v (mem_univ v))⟩
  have hd_ex : ∃ v : V, (G.neighborsIn Finset.univ {v}).card = d ∨
      (Gᶜ.neighborsIn Finset.univ {v}).card = d :=
    ⟨v₀, (max_choice _ _).imp Eq.symm Eq.symm⟩
  by_cases hd1 : 11 * n + 20 ≤ 4 * d
  · exact case_very_unbalanced_deg hV hd_ub hd_ex hd1
  · push Not at hd1
    by_contra hNo
    obtain ⟨hNoG, hNoGc⟩ := not_or.mp hNo
    have hcov : ∀ C : Finset V, n + 1 ≤ C.card → ∀ t,
        (G.IsClique (C : Set V) ∧ IsTCoverable G n C t) ∨
          (Gᶜ.IsClique (C : Set V) ∧ IsTCoverable Gᶜ n C t) → t ≤ 3 := by
      intro C hC t hCt
      by_contra! ht4
      exact case_high_coverability hV hNoG hNoGc hd_ub hd1 ⟨C, hC, t, ht4, hCt⟩
    by_cases hd2 : 8 * n + 18 ≤ 3 * d
    · exact hNo (case_mid_unbalanced_deg hV hd_ub hd_ex hd2 hd1 hcov)
    · push Not at hd2
      by_cases hex3 : ∃ A : Finset V, 7 * n + 30 ≤ 6 * A.card ∧
          ((G.IsClique (A : Set V) ∧ IsTCoverable G n A 3) ∨
            (Gᶜ.IsClique (A : Set V) ∧ IsTCoverable Gᶜ n A 3))
      · exact hNo (case_balanced_three_coverable hn hV hd_ub hd2 hex3)
      · have hbig2 : ∀ C : Finset V, 7 * n + 30 ≤ 6 * C.card →
            (G.IsClique (C : Set V) → IsTCoverable G n C 2) ∧
              (Gᶜ.IsClique (C : Set V) → IsTCoverable Gᶜ n C 2) := fun C hCbig ↦
          ⟨isTCoverable_two_of_big hV hNoG (fun v ↦ (hd_ub v).2) hd2
              (fun K hK t hKcq hKt ↦ hcov K hK t (Or.inl ⟨hKcq, hKt⟩))
              (fun K hK hKcq hK3 ↦ hex3 ⟨K, hK, Or.inl ⟨hKcq, hK3⟩⟩) hCbig,
            isTCoverable_two_of_big (H := Gᶜ) hV hNoGc
              (fun v ↦ by rw [compl_compl]; exact (hd_ub v).1) hd2
              (fun K hK t hKcq hKt ↦ hcov K hK t (Or.inr ⟨hKcq, hKt⟩))
              (fun K hK hKcq hK3 ↦ hex3 ⟨K, hK, Or.inr ⟨hKcq, hK3⟩⟩) hCbig⟩
        exact hNo (case_balanced_two_coverable hV hd_ub hd_ex hd2 hcov hbig2)

/-- Every finite graph `G` on at least `31 * n / 6 + 15` vertices (`1 ≤ n`) either contains the
friendship graph `friendshipGraph n` or has complement `Gᶜ` containing `friendshipGraph n`. -/
theorem friendshipGraph_or_compl_of_card_le {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (hn : 1 ≤ n) (hV : 31 * n / 6 + 15 ≤ Fintype.card V) :
    friendshipGraph n ⊑ G ∨ friendshipGraph n ⊑ Gᶜ := by
  have huniv : 31 * n / 6 + 15 ≤ (Finset.univ : Finset V).card := by rwa [card_univ]
  obtain ⟨S, _, hScard⟩ := exists_subset_card_eq huniv
  rcases friendshipGraph_or_compl_of_card_eq (G := G.induce (S : Set V)) hn
      (by simp only [Finset.coe_sort_coe, Fintype.card_coe, hScard]) with hG | hGc
  · exact Or.inl (hG.trans (Copy.induce G (S : Set V)).isContained)
  · have hcompl : (G.induce (S : Set V))ᶜ = Gᶜ.induce (S : Set V) := by
      ext ⟨x, _⟩ ⟨y, _⟩; simp [compl_adj]
    rw [hcompl] at hGc
    exact Or.inr (hGc.trans (Copy.induce Gᶜ (S : Set V)).isContained)

/-- **Dvořák–Metrebian Fan Ramsey Upper Bound** (`ℕ` form): for every `n ≥ 1`, the diagonal
two-color Ramsey number of the friendship graph `friendshipGraph n` satisfies
`edgeRamseyNumber₂ (friendshipGraph n) (friendshipGraph n) ≤ 31 * n / 6 + 15`. -/
theorem ramsey_friendship_upper_bound (n : ℕ) (hn : 1 ≤ n) :
    edgeRamseyNumber₂ (friendshipGraph n) (friendshipGraph n) ≤ 31 * n / 6 + 15 := by
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  intro G
  exact friendshipGraph_or_compl_of_card_eq hn (Fintype.card_fin _)

/-- **Dvořák–Metrebian Fan Ramsey Upper Bound** (`ℚ` form): for every `n ≥ 1`,
`(edgeRamseyNumber₂ (friendshipGraph n) (friendshipGraph n) : ℚ) ≤ (31 : ℚ) / 6 * n + 15`. -/
theorem ramsey_friendship_upper_bound_rat (n : ℕ) (hn : 1 ≤ n) :
    (edgeRamseyNumber₂ (friendshipGraph n) (friendshipGraph n) : ℚ) ≤
      (31 : ℚ) / 6 * n + 15 := by
  have hnat : (edgeRamseyNumber₂ (friendshipGraph n) (friendshipGraph n) : ℚ) ≤
      ((31 * n / 6 + 15 : ℕ) : ℚ) := by exact_mod_cast ramsey_friendship_upper_bound n hn
  have hdiv : ((6 * (31 * n / 6) : ℕ) : ℚ) ≤ ((31 * n : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_div_le (31 * n) 6
  push_cast at hnat hdiv
  linarith

/-- **Dvořák–Metrebian Fan Ramsey Upper Bound** (`ℝ` form): for every `n ≥ 1`,
`(edgeRamseyNumber₂ (friendshipGraph n) (friendshipGraph n) : ℝ) ≤ (31 : ℝ) / 6 * n + 15`. -/
theorem ramsey_friendship_upper_bound_real (n : ℕ) (hn : 1 ≤ n) :
    (edgeRamseyNumber₂ (friendshipGraph n) (friendshipGraph n) : ℝ) ≤
      (31 : ℝ) / 6 * n + 15 := by
  have hnat : (edgeRamseyNumber₂ (friendshipGraph n) (friendshipGraph n) : ℝ) ≤
      ((31 * n / 6 + 15 : ℕ) : ℝ) := by exact_mod_cast ramsey_friendship_upper_bound n hn
  have hdiv : ((6 * (31 * n / 6) : ℕ) : ℝ) ≤ ((31 * n : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_div_le (31 * n) 6
  push_cast at hnat hdiv
  linarith

end MainResult

/-! ### 4. Lower Bound, Small-Order Evaluation, and Intended-Domain Witnesses -/

section WitnessesAndSharpness

/-- Universal bipartite lower bound `4 * n + 1 ≤ R(F_n, F_n)` for `1 ≤ n`, witnessed by `2 K_{2n}`
(whose complement is the complete bipartite graph `K_{2n, 2n}` and hence triangle-free). -/
theorem four_mul_add_one_le_edgeRamseyNumber₂_friendshipGraph (n : ℕ) (hn : 1 ≤ n) :
    4 * n + 1 ≤ edgeRamseyNumber₂ (friendshipGraph n) (friendshipGraph n) := by
  let H := cliqueUnion (fun _ : Fin 2 ↦ 2 * n)
  have hNoH : ¬ friendshipGraph n ⊑ H := not_friendshipGraph_isContained_cliqueUnion_two_mul 2 n
  have hNoHc : ¬ friendshipGraph n ⊑ Hᶜ := fun h ↦
    not_top_isContained_compl_cliqueUnion 2 (2 * n)
      (friendshipGraphOneIsoTopThree.symm.isContained.trans ((friendshipGraph_mono hn).trans h))
  have hlt := lt_edgeRamseyNumber₂_of_avoid hNoH hNoHc
  have hcard : Nat.card (Σ _ : Fin 2, Fin (2 * n)) = 4 * n := by
    rw [Nat.card_eq_fintype_card, card_cliqueUnion_verts]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  omega

/-- Exact diagonal Ramsey number at `n = 1`: `R(F_1, F_1) = 6`. -/
theorem edgeRamseyNumber₂_friendshipGraph_one :
    edgeRamseyNumber₂ (friendshipGraph 1) (friendshipGraph 1) = 6 := by
  rw [edgeRamseyNumber₂_eq_of_iso SimpleGraph.Iso.refl friendshipGraphOneIsoTopThree,
    edgeRamseyNumber₂_friendshipGraph_one_top_three]

/-- Concrete small-order sharpness witness for diagonal fan Ramsey numbers:
- `friendshipGraph 1` is isomorphic to `K_3` (`⊤ : SimpleGraph (Fin 3)`) with
  `R(F_1, F_1) = 6 ≤ 31 * 1 / 6 + 15 = 20`,
- on the nontrivial `8`-vertex graph `2 K_4`, neither `2 K_4` nor its complement `K_{4, 4}`
  contains `friendshipGraph 2`,
- `9 ≤ edgeRamseyNumber₂ (friendshipGraph 2) (friendshipGraph 2) ≤ 25 = 31 * 2 / 6 + 15`. -/
theorem exists_nontrivial_friendshipGraph_ramsey_witness :
    Nonempty (friendshipGraph 1 ≃g (⊤ : SimpleGraph (Fin 3))) ∧
      edgeRamseyNumber₂ (friendshipGraph 1) (friendshipGraph 1) = 6 ∧
      edgeRamseyNumber₂ (friendshipGraph 1) (friendshipGraph 1) ≤ 31 * 1 / 6 + 15 ∧
      Nontrivial (Σ _ : Fin 2, Fin 4) ∧
      ¬ friendshipGraph 2 ⊑ cliqueUnion (fun _ : Fin 2 ↦ 4) ∧
      ¬ friendshipGraph 2 ⊑ (cliqueUnion (fun _ : Fin 2 ↦ 4))ᶜ ∧
      9 ≤ edgeRamseyNumber₂ (friendshipGraph 2) (friendshipGraph 2) ∧
      edgeRamseyNumber₂ (friendshipGraph 2) (friendshipGraph 2) ≤ 25 ∧
      31 * 2 / 6 + 15 = 25 := by
  refine ⟨⟨friendshipGraphOneIsoTopThree⟩, edgeRamseyNumber₂_friendshipGraph_one,
    ramsey_friendship_upper_bound 1 le_rfl, ⟨⟨0, 0⟩, ⟨1, 0⟩, by decide⟩,
    not_friendshipGraph_isContained_cliqueUnion_two_mul 2 2,
    fun h ↦ not_top_isContained_compl_cliqueUnion 2 4
      (friendshipGraphOneIsoTopThree.symm.isContained.trans
        ((friendshipGraph_mono (by decide : 1 ≤ 2)).trans h)),
    four_mul_add_one_le_edgeRamseyNumber₂_friendshipGraph 2 (by decide),
    ramsey_friendship_upper_bound 2 (by decide), rfl⟩

end WitnessesAndSharpness

end Papers.arxiv_2109_07935
