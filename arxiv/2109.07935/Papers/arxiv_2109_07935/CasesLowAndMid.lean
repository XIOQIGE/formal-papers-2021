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
# Unbalanced-Degree Cases and High-Coverability Exclusion for Fan Ramsey Numbers

This module formalizes the first three cases of the proof of the upper bound
$R(F_n) \le \lfloor \frac{31}{6} n + 15 \rfloor$ in Dvořák and Metrebian,
*A new upper bound for the Ramsey number of fans* (`arXiv:2109.07935v1`):

1. **Shared `t ≥ 4` Fan Extraction**: when a clique `A` in an `F_n`-free graph `G` is
   `t`-coverable with `4 ≤ t` and every vertex of `A` has sufficiently large degree, the witness
   independent sets `S(v_1, A), …, S(v_{t-1}, A)` yield a copy of `F_n` in `Gᶜ` centered at
   `v_t` (`friendshipGraph_compl_of_isTCoverable_ge_four`).
2. **Very Unbalanced Degree Case ($d \ge \frac{11}{4} n + 5$)**: if the maximum monochromatic
   degree `d` satisfies `11 * n + 20 ≤ 4 * d` on `31 * n / 6 + 15` vertices, then either `G` or
   `Gᶜ` contains `F_n` (`case_very_unbalanced_deg`).
3. **High-Coverability Exclusion ($d < \frac{11}{4} n + 5$ and $t \ge 4$)**: when
   `4 * d < 11 * n + 20`, no monochromatic clique of order at least `n + 1` can be `t`-coverable
   for any `t ≥ 4` (`case_high_coverability`).
4. **Moderately Unbalanced Degree Case ($\frac{8}{3} n + 6 \le d < \frac{11}{4} n + 5$ and
   $t \le 3$)**: degree refinement on the `3`-covering vertices (`claim_betterthantrivdegs`),
   witness-neighborhood cardinality bounds (`claim_twothirds`, `claim_s1s2`), auxiliary black
   clique extraction inside `N_W(v_3)` (`claim_Texists`), large white clique extraction inside
   `S(v_1, A) ∪ S(v_2, A)` (`claim_Cislarge`), and the resulting fan construction establishing
   `friendshipGraph n ⊑ G ∨ friendshipGraph n ⊑ Gᶜ` (`case_mid_unbalanced_deg`).

## Main declarations

- `Papers.arxiv_2109_07935.friendshipGraph_compl_of_isTCoverable_ge_four`
- `Papers.arxiv_2109_07935.case_very_unbalanced_deg`
- `Papers.arxiv_2109_07935.case_high_coverability`
- `Papers.arxiv_2109_07935.claim_betterthantrivdegs`
- `Papers.arxiv_2109_07935.claim_twothirds`
- `Papers.arxiv_2109_07935.claim_s1s2`
- `Papers.arxiv_2109_07935.claim_Texists`
- `Papers.arxiv_2109_07935.claim_Cislarge`
- `Papers.arxiv_2109_07935.case_mid_unbalanced_deg`

## Source correspondence

Corresponds to `septemberv1.tex` (`arXiv:2109.07935v1`):
- Subsection 4.1 (`septemberv1.tex:245-260`):
  `Papers.arxiv_2109_07935.friendshipGraph_compl_of_isTCoverable_ge_four`,
  `Papers.arxiv_2109_07935.case_very_unbalanced_deg`.
- Subsection 4.2 (`septemberv1.tex:262-276`):
  `Papers.arxiv_2109_07935.friendshipGraph_compl_of_isTCoverable_ge_four`,
  `Papers.arxiv_2109_07935.case_high_coverability`.
- Subsection 4.3 (`septemberv1.tex:278-390`):
  - Claim 4.1 (`septemberv1.tex:284-300`):
    `Papers.arxiv_2109_07935.claim_betterthantrivdegs`.
  - Claim 4.2 (`septemberv1.tex:308-314`):
    `Papers.arxiv_2109_07935.claim_twothirds`.
  - Claim 4.3 (`septemberv1.tex:323-331`):
    `Papers.arxiv_2109_07935.claim_s1s2`.
  - Claim 4.4 (`septemberv1.tex:335-343`):
    `Papers.arxiv_2109_07935.claim_Texists`.
  - Claim 4.5 (`septemberv1.tex:349-357`):
    `Papers.arxiv_2109_07935.claim_Cislarge`.
  - Conclusion of Subsection 4.3 (`septemberv1.tex:278-390`):
    `Papers.arxiv_2109_07935.case_mid_unbalanced_deg`.

## Formalization notes

- **Subsection 4.3, concluding fan construction (`septemberv1.tex`, line 389,
  `arXiv:2109.07935v1`)**: In the subcase `|S(v_2, A)| < |A \ C(v_2, A)|`, the prose writes
  `"We construct a black fan centred at a_2"`, while the blades it specifies—pairing vertices of
  the independent set `S(v_2, A) \ {a_2}` with non-adjacent vertices in `A \ C(v_2, A)` and
  pairing vertices within the independent set `C ∩ S(v_1, A)` around `a_2 ∈ C ∩ S(v_2, A)`—are
  all non-edges of `G` and therefore form a white fan (`friendshipGraph n ⊑ Gᶜ`), matching the
  symmetric construction centered at `a_1` at line 376. This formalization proves
  `friendshipGraph n ⊑ Gᶜ` directly.
-/

@[expose] public section

namespace Papers.arxiv_2109_07935

open Finset SimpleGraph

/-! ### 1. Shared Degree Helpers and `t ≥ 4` Fan Extraction -/

section HighCoverabilityFan

private lemma card_neighborsIn_ge_of_compl_le {V : Type*} [Fintype V] {H : SimpleGraph V}
    {n d : ℕ} (hV : Fintype.card V = 31 * n / 6 + 15)
    (hd_compl : ∀ v : V, (Hᶜ.neighborsIn Finset.univ {v}).card ≤ d) (v : V) :
    31 * n / 6 + 14 - d ≤ (H.neighborsIn Finset.univ {v}).card := by
  have hsum := card_neighborsIn_add_compl H v
  have hle := hd_compl v
  omega

/-- If `A` is a `t`-coverable clique (`4 ≤ t`) in an `F_n`-free graph `G` such that every vertex
of `A` has at least `deg_lo > 2 * n` neighbors in `G` and
`8 * n ≤ 3 * A.card + 4 * (t - 1) * (deg_lo - 2 * n - 1)`, then `Gᶜ` contains a copy of
`friendshipGraph n`. -/
theorem friendshipGraph_compl_of_isTCoverable_ge_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n t deg_lo : ℕ} {A : Finset V}
    (hNoG : ¬ friendshipGraph n ⊑ G) (hAcq : G.IsClique (A : Set V))
    (ht : IsTCoverable G n A t) (ht4 : 4 ≤ t) (hdeg_gt : 2 * n < deg_lo)
    (hdeg : ∀ v ∈ A, deg_lo ≤ (G.neighborsIn Finset.univ {v}).card)
    (hbound : 8 * n ≤ 3 * A.card + 4 * (t - 1) * (deg_lo - 2 * n - 1)) :
    friendshipGraph n ⊑ Gᶜ := by
  classical
  obtain ⟨_, ⟨vs, hvs⟩, _⟩ := (isTCoverable_iff G n A t).mp ht
  have hvs_mem := ((isGreedyCoveringSeq_iff G n A t vs).mp hvs).1
  let i₀ : Fin t := ⟨t - 1, by omega⟩
  let I : Finset (Fin t) := Finset.univ.filter (· < i₀)
  have hI_eq : I = Finset.univ.filter (fun i : Fin t ↦ i.val < t - 1) := rfl
  have hI_card : I.card = t - 1 := by
    rw [← Fintype.card_fin (t - 1), ← Finset.card_univ]
    exact Eq.symm (Finset.card_bij (fun i _ ↦ Fin.castLE (by omega) i)
      (fun i _ ↦ mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr i.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective (by omega) h)
      fun j hj ↦ ⟨⟨j.val, (mem_filter.mp hj).2⟩, mem_univ _, Fin.ext rfl⟩)
  have hpref := isGreedyCoveringSeq_prefix_sum_mul hvs (m := t - 1) (by omega)
  rw [← hI_eq] at hpref
  have h3A : 3 * A.card ≤ 4 * ∑ i ∈ I, (fanWitnessC G n A (vs i)).card := by
    have hmul : t * (3 * A.card) ≤ t * (4 * ∑ i ∈ I, (fanWitnessC G n A (vs i)).card) := by
      calc t * (3 * A.card)
          = (3 * t) * A.card := by ring
        _ ≤ (4 * (t - 1)) * A.card := Nat.mul_le_mul_right A.card (by omega)
        _ = 4 * ((t - 1) * A.card) := by ring
        _ ≤ 4 * (t * ∑ i ∈ I, (fanWitnessC G n A (vs i)).card) := Nat.mul_le_mul_left 4 hpref
        _ = t * (4 * ∑ i ∈ I, (fanWitnessC G n A (vs i)).card) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hS_each : ∀ i ∈ I,
      (fanWitnessC G n A (vs i)).card + (deg_lo - 2 * n) ≤
        (fanWitnessS G n A (vs i)).card := fun i _ ↦ by
    have hvd := hdeg (vs i) (hvs_mem i)
    have hge := fanWitnessS_card_ge hNoG hAcq (hvs_mem i) (by omega)
    omega
  have hS_sum : (∑ i ∈ I, (fanWitnessC G n A (vs i)).card) + (t - 1) * (deg_lo - 2 * n) ≤
      ∑ i ∈ I, (fanWitnessS G n A (vs i)).card := by
    have h1 := sum_le_sum hS_each
    rw [sum_add_distrib, sum_const, hI_card, smul_eq_mul] at h1
    exact h1
  have h4_le : 4 * (2 * n + I.card) ≤ 4 * ∑ i ∈ I, (fanWitnessS G n A (vs i)).card := by
    rw [hI_card]
    have hmul_assoc : 4 * (t - 1) * (deg_lo - 2 * n - 1) =
        4 * ((t - 1) * (deg_lo - 2 * n - 1)) := Nat.mul_assoc 4 _ _
    have hsub : (t - 1) * (deg_lo - 2 * n - 1) + (t - 1) = (t - 1) * (deg_lo - 2 * n) := by
      have h1 : deg_lo - 2 * n - 1 + 1 = deg_lo - 2 * n := by omega
      calc (t - 1) * (deg_lo - 2 * n - 1) + (t - 1)
          = (t - 1) * (deg_lo - 2 * n - 1 + 1) := by ring
        _ = (t - 1) * (deg_lo - 2 * n) := by rw [h1]
    omega
  exact friendshipGraph_compl_of_fanWitnessS_sum hvs i₀ (Subset.rfl : I ⊆ I) (by omega)

end HighCoverabilityFan

/-! ### 2. Very Unbalanced Degree Case ($d \ge \frac{11}{4} n + 5$) -/

section VeryUnbalancedDeg

private lemma false_of_very_unbalanced_clique {V : Type*} [Fintype V] {H : SimpleGraph V}
    {n d : ℕ} (hV : Fintype.card V = 31 * n / 6 + 15)
    (hNoH : ¬ friendshipGraph n ⊑ H) (hNoHc : ¬ friendshipGraph n ⊑ Hᶜ)
    (hd_compl : ∀ v : V, (Hᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd_lo : 11 * n + 20 ≤ 4 * d) (hd_3n : d ≤ 3 * n)
    {A : Finset V} (hAcq : H.IsClique (A : Set V)) (hA_card : 2 * d - 4 * n - 8 ≤ A.card) :
    False := by
  let deg_lo := 31 * n / 6 + 14 - d
  have hdeg_all : ∀ v : V, deg_lo ≤ (H.neighborsIn Finset.univ {v}).card :=
    card_neighborsIn_ge_of_compl_le hV hd_compl
  have hdeg_gt : 2 * n < deg_lo := by dsimp only [deg_lo]; omega
  obtain ⟨t, ht⟩ := exists_isTCoverable hNoH hAcq (by omega)
    (fun v _ ↦ hdeg_gt.trans_le (hdeg_all v))
  have ht4 : 4 ≤ t := le_of_isTCoverable_of_card_gt hNoH hAcq
    (fun v _ ↦ hdeg_gt.trans_le (hdeg_all v)) ht (by omega)
  have hbound : 8 * n ≤ 3 * A.card + 4 * (t - 1) * (deg_lo - 2 * n - 1) := by
    let k := deg_lo - 2 * n - 1
    have hk : 12 * k + 24 * n + 12 * d ≥ 62 * n + 146 := by
      dsimp only [k, deg_lo]; omega
    have hmul : 3 * k ≤ (t - 1) * k := Nat.mul_le_mul_right k (by omega)
    change 8 * n ≤ 3 * A.card + 4 * (t - 1) * k
    rw [Nat.mul_assoc 4 (t - 1) k]
    omega
  exact hNoHc (friendshipGraph_compl_of_isTCoverable_ge_four hNoH hAcq ht ht4 hdeg_gt
    (fun v _ ↦ hdeg_all v) hbound)

/-- If `G` is a graph on `31 * n / 6 + 15` vertices whose maximum degree in `G` and `Gᶜ` is `d`
with `11 * n + 20 ≤ 4 * d`, then either `G` or `Gᶜ` contains `friendshipGraph n`. -/
theorem case_very_unbalanced_deg {V : Type*} [Fintype V] {G : SimpleGraph V} {n d : ℕ}
    (hV : Fintype.card V = 31 * n / 6 + 15)
    (hd_ub : ∀ v : V, (G.neighborsIn Finset.univ {v}).card ≤ d ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd_ex : ∃ v : V, (G.neighborsIn Finset.univ {v}).card = d ∨
      (Gᶜ.neighborsIn Finset.univ {v}).card = d)
    (hd_lo : 11 * n + 20 ≤ 4 * d) :
    friendshipGraph n ⊑ G ∨ friendshipGraph n ⊑ Gᶜ := by
  by_contra hNo
  rw [not_or] at hNo
  obtain ⟨hNoG, hNoGc⟩ := hNo
  obtain ⟨v₀, hv₀⟩ := hd_ex
  have hd_lt : d < 3 * n := by
    have hlt := card_neighborsIn_lt_three_mul_of_not_friendshipGraph hNoG hNoGc v₀
    rcases hv₀ with hv₀ | hv₀ <;> omega
  obtain ⟨A, hA_card, hAcq | hAcq⟩ := exists_monochromatic_clique_of_not_friendshipGraph hNoG
    hNoGc (by omega) ⟨v₀, hv₀.imp Eq.ge Eq.ge⟩
  · exact false_of_very_unbalanced_clique hV hNoG hNoGc (fun v ↦ (hd_ub v).2) hd_lo hd_lt.le
      hAcq hA_card
  · exact false_of_very_unbalanced_clique (H := Gᶜ) hV hNoGc (by simpa using hNoG)
      (fun v ↦ by simpa using (hd_ub v).1) hd_lo hd_lt.le hAcq hA_card

end VeryUnbalancedDeg

/-! ### 3. High-Coverability Exclusion ($d < \frac{11}{4} n + 5$ and $t \ge 4$) -/

section HighCoverabilityCase

private lemma false_of_high_coverability_black {V : Type*} [Fintype V] {H : SimpleGraph V}
    {n d t : ℕ} (hV : Fintype.card V = 31 * n / 6 + 15)
    (hNoH : ¬ friendshipGraph n ⊑ H) (hNoHc : ¬ friendshipGraph n ⊑ Hᶜ)
    (hd_compl : ∀ v : V, (Hᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd_hi : 4 * d < 11 * n + 20) {A : Finset V} (hA_card : n + 1 ≤ A.card)
    (hAcq : H.IsClique (A : Set V)) (ht : IsTCoverable H n A t) (ht4 : 4 ≤ t) :
    False := by
  let deg_lo := 31 * n / 6 + 14 - d
  have hdeg_all : ∀ v : V, deg_lo ≤ (H.neighborsIn Finset.univ {v}).card :=
    card_neighborsIn_ge_of_compl_le hV hd_compl
  have hdeg_gt : 2 * n < deg_lo := by dsimp only [deg_lo]; omega
  have hbound : 8 * n ≤ 3 * A.card + 4 * (t - 1) * (deg_lo - 2 * n - 1) := by
    let k := deg_lo - 2 * n - 1
    have hk : 5 * n + 89 ≤ 12 * k := by dsimp only [k, deg_lo]; omega
    have hmul : 3 * k ≤ (t - 1) * k := Nat.mul_le_mul_right k (by omega)
    change 8 * n ≤ 3 * A.card + 4 * (t - 1) * k
    rw [Nat.mul_assoc 4 (t - 1) k]
    omega
  exact hNoHc (friendshipGraph_compl_of_isTCoverable_ge_four hNoH hAcq ht ht4 hdeg_gt
    (fun v _ ↦ hdeg_all v) hbound)

/-- If neither `G` nor `Gᶜ` contains `friendshipGraph n` on `31 * n / 6 + 15` vertices and every
vertex has degree at most `d` in `G` and `Gᶜ` with `4 * d < 11 * n + 20`, then no monochromatic
clique of order at least `n + 1` is `t`-coverable for `t ≥ 4`. -/
theorem case_high_coverability {V : Type*} [Fintype V] {G : SimpleGraph V} {n d : ℕ}
    (hV : Fintype.card V = 31 * n / 6 + 15)
    (hNoG : ¬ friendshipGraph n ⊑ G) (hNoGc : ¬ friendshipGraph n ⊑ Gᶜ)
    (hd_ub : ∀ v : V, (G.neighborsIn Finset.univ {v}).card ≤ d ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd_hi : 4 * d < 11 * n + 20)
    (hex : ∃ A : Finset V, n + 1 ≤ A.card ∧ ∃ t ≥ 4,
      (G.IsClique (A : Set V) ∧ IsTCoverable G n A t) ∨
        (Gᶜ.IsClique (A : Set V) ∧ IsTCoverable Gᶜ n A t)) :
    False := by
  obtain ⟨A, hA_card, t, ht4, ⟨hAcq, ht⟩ | ⟨hAcq, ht⟩⟩ := hex
  · exact false_of_high_coverability_black hV hNoG hNoGc (fun v ↦ (hd_ub v).2) hd_hi hA_card
      hAcq ht ht4
  · exact false_of_high_coverability_black (H := Gᶜ) hV hNoGc (by simpa using hNoG)
      (fun v ↦ by simpa using (hd_ub v).1) hd_hi hA_card hAcq ht ht4

end HighCoverabilityCase

/-! ### 4. Moderately Unbalanced Degree Case ($\frac{8}{3} n + 6 \le d < \frac{11}{4} n + 5$) -/

section MidUnbalancedDeg

private lemma exists_subset_isClique_of_top_induce {V : Type*} {H : SimpleGraph V}
    {S : Finset V} {k : ℕ} (hK : (⊤ : SimpleGraph (Fin k)) ⊑ H.induce (S : Set V)) :
    ∃ B ⊆ S, B.card = k ∧ H.IsClique (B : Set V) := by
  classical
  obtain ⟨cK⟩ := hK
  let f : Fin k → V := fun x ↦ (cK x).1
  have hf_inj : Function.Injective f := Subtype.val_injective.comp cK.injective
  refine ⟨Finset.univ.image f, fun u hu ↦ ?_, ?_, fun u hu w hw hne ↦ ?_⟩
  · obtain ⟨x, _, rfl⟩ := mem_image.mp hu
    exact (cK x).2
  · rw [card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]
  · obtain ⟨x, _, rfl⟩ := mem_image.mp (mem_coe.mp hu)
    obtain ⟨y, _, rfl⟩ := mem_image.mp (mem_coe.mp hw)
    have hxy : x ≠ y := fun h ↦ hne (congrArg f h)
    exact cK.toHom.map_adj hxy

private lemma exists_clique_subset_neighborsIn {V : Type*} [Fintype V] {H : SimpleGraph V}
    {n d' : ℕ} (hNoH : ¬ friendshipGraph n ⊑ H) (hNoHc : ¬ friendshipGraph n ⊑ Hᶜ)
    {v : V} (hd' : d' = (H.neighborsIn Finset.univ {v}).card)
    (hcond : 8 * (3 * n - d' + 4) < 5 * n) :
    ∃ B ⊆ H.neighborsIn Finset.univ {v}, 2 * d' - 4 * n - 8 ≤ B.card ∧
      (H.IsClique (B : Set V) ∨ Hᶜ.IsClique (B : Set V)) := by
  let S := H.neighborsIn Finset.univ {v}
  have hd'_lt : d' < 3 * n :=
    hd' ▸ (card_neighborsIn_lt_three_mul_of_not_friendshipGraph hNoH hNoHc v).1
  let c := 3 * n - d' + 4
  have hScard : Fintype.card (S : Set V) = 3 * n - c + 4 := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]
    dsimp only [S, c]
    omega
  have h2c : 2 * d' - 4 * n - 8 ≤ 2 * n - 2 * c := by dsimp only [c]; omega
  rcases crucial_lemma (H.induce (S : Set V)) hcond hScard with hM | hF | hK | hKc
  · have hsub : (S : Set V) ⊆ H.neighborSet v := fun u hu ↦ by
      obtain ⟨_, w, hw, hwu⟩ := mem_neighborsIn.mp hu
      rwa [mem_singleton.mp hw] at hwu
    exact False.elim (hNoH (friendshipGraph_isContained_iff.mpr
      ⟨v, cliqueUnion_two_isContained_induce_mono hsub hM⟩))
  · have hcompl : (H.induce (S : Set V))ᶜ = Hᶜ.induce (S : Set V) := by
      ext ⟨x, _⟩ ⟨y, _⟩
      simp [compl_adj]
    rw [hcompl] at hF
    exact False.elim (hNoHc (hF.trans (Copy.induce Hᶜ (S : Set V)).isContained))
  · obtain ⟨B, hBS, hBcard, hBcq⟩ := exists_subset_isClique_of_top_induce hK
    exact ⟨B, hBS, hBcard ▸ h2c, Or.inl hBcq⟩
  · have hcompl : (H.induce (S : Set V))ᶜ = Hᶜ.induce (S : Set V) := by
      ext ⟨x, _⟩ ⟨y, _⟩
      simp [compl_adj]
    rw [hcompl] at hKc
    obtain ⟨B, hBS, hBcard, hBcq⟩ := exists_subset_isClique_of_top_induce hKc
    exact ⟨B, hBS, hBcard ▸ h2c, Or.inr hBcq⟩

/-- Every vertex in a `3`-covering sequence `vs` of a clique `A` with `4 * n + 12 ≤ 3 * A.card`
in a `(F_n, F_n)`-Ramsey counterexample on `31 * n / 6 + 15` vertices (`4 * d < 11 * n + 20`)
satisfies `5 * n + 10 ≤ 2 * (G.neighborsIn Finset.univ {vs i}).card`. -/
theorem claim_betterthantrivdegs {V : Type*} [Fintype V] {G : SimpleGraph V} {n d : ℕ}
    (hV : Fintype.card V = 31 * n / 6 + 15)
    (hNoG : ¬ friendshipGraph n ⊑ G) (hNoGc : ¬ friendshipGraph n ⊑ Gᶜ)
    (hd_ub : ∀ v : V, (G.neighborsIn Finset.univ {v}).card ≤ d ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd_hi : 4 * d < 11 * n + 20)
    {A : Finset V} (hAcq : G.IsClique (A : Set V)) (hA_lo : 4 * n + 12 ≤ 3 * A.card)
    {vs : Fin 3 → V} (hvs : IsGreedyCoveringSeq G n A 3 vs) :
    ∀ i : Fin 3, 5 * n + 10 ≤ 2 * (G.neighborsIn Finset.univ {vs i}).card := by
  classical
  intro i
  by_contra! hlt
  have hvs_mem := ((isGreedyCoveringSeq_iff G n A 3 vs).mp hvs).1
  have hsum_deg := card_neighborsIn_add_compl G (vs i)
  let d' := (Gᶜ.neighborsIn Finset.univ {vs i}).card
  have hd'_lo : 8 * n + 24 ≤ 3 * d' := by dsimp only [d']; omega
  have hd'_lt : d' < 3 * n :=
    (card_neighborsIn_lt_three_mul_of_not_friendshipGraph hNoG hNoGc (vs i)).2
  obtain ⟨B, hBsub, hB_card, hBcq_or⟩ :=
    exists_clique_subset_neighborsIn (H := Gᶜ) (v := vs i) hNoGc (by simpa using hNoG) rfl
      (by dsimp only [d'] at hd'_lo hd'_lt ⊢; omega)
  have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
    obtain ⟨_, w, hw, hwx⟩ := mem_neighborsIn.mp (hBsub hxB)
    rw [mem_singleton.mp hw] at hwx
    obtain ⟨hne, hnot⟩ := (compl_adj _ _ _).mp hwx
    exact hnot (hAcq (hvs_mem i) hxA hne)
  rcases hBcq_or with hBcq_c | hBcq
  · let k := min A.card B.card
    have hk_lo : 4 * n + 12 ≤ 3 * k := by dsimp only [k, d'] at *; omega
    rcases bipartite_clique_indep_fan_of_subsets (k := k) (by omega) hdisjAB
      (min_le_left _ _) (min_le_right _ _) hAcq hBcq_c with hF | hFc
    · exact hNoG ((friendshipGraph_mono (by omega : n ≤ (3 * k - 3) / 4)).trans hF)
    · exact hNoGc ((friendshipGraph_mono (by omega : n ≤ (3 * k - 3) / 4)).trans hFc)
  · rw [compl_compl] at hBcq
    have hB_lo : 4 * n + 24 ≤ 3 * B.card := by dsimp only [d'] at hd'_lo hB_card; omega
    let S₀ := fanWitnessS G n A (vs 0)
    let S₁ := fanWitnessS G n A (vs 1)
    let S₂ := fanWitnessS G n A (vs 2)
    let U_S := S₀ ∪ S₁ ∪ S₂
    have hS01 : Disjoint S₀ S₁ := isGreedyCoveringSeq_disjoint_fanWitnessS hvs (by decide)
    have hS02 : Disjoint S₀ S₂ := isGreedyCoveringSeq_disjoint_fanWitnessS hvs (by decide)
    have hS12 : Disjoint S₁ S₂ := isGreedyCoveringSeq_disjoint_fanWitnessS hvs (by decide)
    have hUS_card : U_S.card = S₀.card + S₁.card + S₂.card := by
      dsimp only [U_S]
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hS02, hS12⟩),
        card_union_of_disjoint hS01]
    have hdisj_AUS : Disjoint A U_S := disjoint_union_right.mpr
      ⟨disjoint_union_right.mpr ⟨(disjoint_fanWitnessS G n A (vs 0)).symm,
        (disjoint_fanWitnessS G n A (vs 1)).symm⟩,
        (disjoint_fanWitnessS G n A (vs 2)).symm⟩
    have hBS_inter : (B ∩ U_S).card ≤ 3 := by
      have hsub : B ∩ U_S = (B ∩ S₀) ∪ (B ∩ S₁) ∪ (B ∩ S₂) := by
        dsimp only [U_S]
        rw [inter_union_distrib_left, inter_union_distrib_left]
      have hi0 := isClique_inter_isIndepSet_card_le_one hBcq (fanWitnessS_isIndepSet G n A (vs 0))
      have hi1 := isClique_inter_isIndepSet_card_le_one hBcq (fanWitnessS_isIndepSet G n A (vs 1))
      have hi2 := isClique_inter_isIndepSet_card_le_one hBcq (fanWitnessS_isIndepSet G n A (vs 2))
      have hc := (card_union_le (B ∩ S₀ ∪ B ∩ S₁) (B ∩ S₂)).trans
        (Nat.add_le_add_right (card_union_le (B ∩ S₀) (B ∩ S₁)) _)
      rw [← hsub] at hc
      dsimp only [S₀, S₁, S₂] at hc
      omega
    have htot_le : A.card + B.card + (S₀.card + S₁.card + S₂.card) ≤ 31 * n / 6 + 18 := by
      have hunion := card_union_add_card_inter (A ∪ B) U_S
      have hinter_eq : (A ∪ B) ∩ U_S = B ∩ U_S := by
        rw [union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj_AUS, empty_union]
      have hle_univ : ((A ∪ B) ∪ U_S).card ≤ Fintype.card V := card_le_univ _
      rw [card_union_of_disjoint hdisjAB, hinter_eq, hUS_card] at hunion
      omega
    let deg_lo := 31 * n / 6 + 14 - d
    have hdeg_all : ∀ v : V, deg_lo ≤ (G.neighborsIn Finset.univ {v}).card :=
      card_neighborsIn_ge_of_compl_le hV (fun v ↦ (hd_ub v).2)
    have hS_ge : ∀ j : Fin 3,
        (fanWitnessC G n A (vs j)).card + deg_lo ≤
          (fanWitnessS G n A (vs j)).card + 2 * n := fun j ↦ by
      have hv_deg := hdeg_all (vs j)
      have hgt : 2 * n < (G.neighborsIn Finset.univ {vs j}).card := by
        dsimp only [deg_lo] at hv_deg; omega
      have hge := fanWitnessS_card_ge hNoG hAcq (hvs_mem j) hgt
      omega
    have hC_sum : A.card ≤ (fanWitnessC G n A (vs 0)).card + (fanWitnessC G n A (vs 1)).card +
        (fanWitnessC G n A (vs 2)).card := by
      have hcov_all := ((isGreedyCoveringSeq_iff G n A 3 vs).mp hvs).2.1
      have hsubA : A ⊆ fanWitnessC G n A (vs 0) ∪ fanWitnessC G n A (vs 1) ∪
          fanWitnessC G n A (vs 2) := fun a ha ↦ by
        obtain ⟨j, hj⟩ := hcov_all a ha
        fin_cases j
        · exact mem_union_left _ (mem_union_left _ hj)
        · exact mem_union_left _ (mem_union_right _ hj)
        · exact mem_union_right _ hj
      exact (card_le_card hsubA).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
    have h0 := hS_ge 0
    have h1 := hS_ge 1
    have h2 := hS_ge 2
    dsimp only [deg_lo, S₀, S₁, S₂] at h0 h1 h2 htot_le
    omega

/-- Cardinality bounds on the first two witness overlaps `C(v_1, A)` and `C(v_2, A)` of a
`3`-covering sequence `vs` for a clique `A` with `4 * n + 12 ≤ 3 * A.card`. -/
theorem claim_twothirds {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    (hNoG : ¬ friendshipGraph n ⊑ G) {A : Finset V} (hAcq : G.IsClique (A : Set V))
    (hA_lo : 4 * n + 12 ≤ 3 * A.card)
    (hdeg : ∀ v ∈ A, 2 * n < (G.neighborsIn Finset.univ {v}).card)
    {vs : Fin 3 → V} (hvs : IsGreedyCoveringSeq G n A 3 vs) :
    A.card ≤ 3 * (fanWitnessC G n A (vs 0)).card ∧
      3 * (fanWitnessC G n A (vs 0)).card ≤ 2 * n ∧
      (A \ fanWitnessC G n A (vs 0)).card ≤ 2 * (fanWitnessC G n A (vs 1)).card ∧
      2 * n ≤ 3 * (A \ fanWitnessC G n A (vs 0)).card ∧
      n ≤ 3 * (fanWitnessC G n A (vs 1)).card := by
  let C₀ := fanWitnessC G n A (vs 0)
  let C₁ := fanWitnessC G n A (vs 1)
  let C₂ := fanWitnessC G n A (vs 2)
  have hfin := (isGreedyCoveringSeq_iff_finset G n A 3 vs).mp hvs
  have hAle : A.card ≤ 2 * n := by
    by_contra! hgt
    exact hNoG (friendshipGraph_isContained_of_isClique hAcq hgt)
  have h1 : A.card ≤ 3 * C₀.card := by
    have hp := isGreedyCoveringSeq_prefix_sum_mul hvs (m := 1) (by decide)
    have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ i.val < 1) = {0} := by decide
    rw [hfilt, sum_singleton, one_mul] at hp
    exact hp
  have h2 : 3 * C₀.card ≤ 2 * n := by
    have hle := fanWitnessC_card_le hNoG hAcq (hfin.1 0) (hdeg _ (hfin.1 0))
    change C₀.card ≤ 2 * n + 1 - A.card at hle
    omega
  have h3 : (A \ C₀).card ≤ 2 * C₁.card := by
    have hsub : A \ C₀ ⊆ (C₁ \ C₀) ∪ (C₂ \ C₀) := fun a ha ↦ by
      obtain ⟨haA, ha0⟩ := mem_sdiff.mp ha
      rw [← hfin.2.1] at haA
      obtain ⟨j, _, haj⟩ := mem_biUnion.mp haA
      fin_cases j
      · exact (ha0 haj).elim
      · exact mem_union_left _ (mem_sdiff.mpr ⟨haj, ha0⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨haj, ha0⟩)
    have hanti := isGreedyCoveringSeq_antitone_step hvs (by decide : (1 : Fin 3) < 2)
    have hfilt1 : Finset.univ.filter (· < (1 : Fin 3)) = {0} := by decide
    rw [hfilt1, singleton_biUnion] at hanti
    change (C₂ \ C₀).card ≤ (C₁ \ C₀).card at hanti
    have hle1 : (C₁ \ C₀).card ≤ C₁.card := card_le_card sdiff_subset
    have hle_un := (card_le_card hsub).trans (card_union_le _ _)
    omega
  have hC₀_sdiff : (A \ C₀).card + C₀.card = A.card :=
    card_sdiff_add_card_eq_card (fanWitnessC_subset G n A (vs 0))
  dsimp only [C₀, C₁] at *
  exact ⟨h1, h2, h3, by omega, by omega⟩

/-- Lower bound on the combined size of the first two witness independent sets `S(v_1, A)` and
`S(v_2, A)` in a `3`-covering sequence `vs` of `A` (`4 * n + 12 ≤ 3 * A.card`). -/
theorem claim_s1s2 {V : Type*} [Fintype V] {G : SimpleGraph V} {n d : ℕ}
    (hV : Fintype.card V = 31 * n / 6 + 15)
    (hNoG : ¬ friendshipGraph n ⊑ G) (hNoGc : ¬ friendshipGraph n ⊑ Gᶜ)
    (hd_ub : ∀ v : V, (G.neighborsIn Finset.univ {v}).card ≤ d ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd_hi : 4 * d < 11 * n + 20)
    {A : Finset V} (hAcq : G.IsClique (A : Set V)) (hA_lo : 4 * n + 12 ≤ 3 * A.card)
    {vs : Fin 3 → V} (hvs : IsGreedyCoveringSeq G n A 3 vs) :
    17 * n + 90 <
      9 * ((fanWitnessS G n A (vs 0)).card + (fanWitnessS G n A (vs 1)).card) := by
  have hdegs := claim_betterthantrivdegs hV hNoG hNoGc hd_ub hd_hi hAcq hA_lo hvs
  have hvs_mem := ((isGreedyCoveringSeq_iff G n A 3 vs).mp hvs).1
  have hdeg0 := hdegs 0
  have hdeg1 := hdegs 1
  have hS0 := fanWitnessS_card_ge hNoG hAcq (hvs_mem 0) (by omega)
  have hS1 := fanWitnessS_card_ge hNoG hAcq (hvs_mem 1) (by omega)
  have hpref := isGreedyCoveringSeq_prefix_sum_mul hvs (m := 2) (by decide)
  have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ i.val < 2) = {0, 1} := by decide
  rw [hfilt, sum_pair (by decide)] at hpref
  omega

/-- Existence of a clique `T` of `G` inside
`Gᶜ.neighborsIn Finset.univ {vs 2} \ (S(v_1, A) ∪ S(v_2, A))` whose cardinality exceeds its
complement-neighborhood inside `S(v_1, A) ∪ S(v_2, A)` by strictly more than `5 * n / 12 + 6`. -/
theorem claim_Texists {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n d : ℕ}
    (hV : Fintype.card V = 31 * n / 6 + 15) (hNoGc : ¬ friendshipGraph n ⊑ Gᶜ)
    (hd_ub : ∀ v : V, (G.neighborsIn Finset.univ {v}).card ≤ d ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd_hi : 4 * d < 11 * n + 20) {A : Finset V} {vs : Fin 3 → V}
    (hvs : IsGreedyCoveringSeq G n A 3 vs) :
    ∃ T ⊆ Gᶜ.neighborsIn Finset.univ {vs 2} \
        (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)),
      G.IsClique (T : Set V) ∧
      5 * n + 72 +
        12 * (Gᶜ.neighborsIn (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)) T).card <
        12 * T.card := by
  have hsum := card_neighborsIn_add_compl G (vs 2)
  have hd2 := (hd_ub (vs 2)).1
  obtain ⟨T, hTsub, hTcq, hTk⟩ := exists_black_clique_T_of_coverable3 (k := 5 * n / 12 + 6)
    hNoGc hvs (by omega)
  exact ⟨T, hTsub, hTcq, by omega⟩

private lemma fanWitnessS_subset_compl_of_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n t : ℕ} {A : Finset V} {vs : Fin t → V} (hvs : IsGreedyCoveringSeq G n A t vs)
    {i j : Fin t} (hij : i < j) :
    fanWitnessS G n A (vs i) ⊆ Gᶜ.neighborsIn Finset.univ {vs j} := fun x hx ↦ by
  have hprop := (isGreedyCoveringSeq_iff G n A t vs).mp hvs
  refine mem_neighborsIn.mpr ⟨mem_univ x, vs j, mem_singleton_self _, (compl_adj _ _ _).mpr
    ⟨fun heq ↦ Finset.disjoint_left.mp (disjoint_fanWitnessS G n A (vs i)) hx
      (heq ▸ hprop.1 j), fun hadj ↦ hprop.2.2.1 j i hij ?_⟩⟩
  rw [fanWitnessC_def]
  exact mem_neighborsIn.mpr ⟨hprop.1 j, x, hx, hadj.symm⟩

/-- Given a clique `T` inside `Gᶜ.neighborsIn Finset.univ {vs 2} \ (S(v_1, A) ∪ S(v_2, A))`
satisfying `5 * n + 72 + 12 * N_T.card < 12 * T.card`, we have `T.card ≤ n + 3`, a largest
removal independent set `C` satisfying
`IsRemovalIndepSet G (fanWitnessS G n A (vs 0)) (fanWitnessS G n A (vs 1)) N_T.card C` exists,
and every such largest `C` is an independent set inside `S(v_1, A) ∪ S(v_2, A)` satisfying
`S₀.card + S₁.card + 2 * T.card ≤ C.card + N_T.card + 2 * n + 6` while erasing at most
`N_T.card + n + 3 - T.card` vertices from each of `S(v_1, A)` and `S(v_2, A)`. -/
theorem claim_Cislarge {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n d : ℕ}
    (hV : Fintype.card V = 31 * n / 6 + 15)
    (hNoG : ¬ friendshipGraph n ⊑ G) (hNoGc : ¬ friendshipGraph n ⊑ Gᶜ)
    (hd_ub : ∀ v : V, (G.neighborsIn Finset.univ {v}).card ≤ d ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd_hi : 4 * d < 11 * n + 20)
    {A : Finset V} (hAcq : G.IsClique (A : Set V)) (hA_lo : 4 * n + 12 ≤ 3 * A.card)
    {vs : Fin 3 → V} (hvs : IsGreedyCoveringSeq G n A 3 vs)
    {T : Finset V}
    (hTsub : T ⊆ Gᶜ.neighborsIn Finset.univ {vs 2} \
      (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)))
    (hTcq : G.IsClique (T : Set V))
    (hTcard : 5 * n + 72 +
      12 * (Gᶜ.neighborsIn (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)) T).card <
      12 * T.card) :
    T.card ≤ n + 3 ∧
      (∃ C, IsRemovalIndepSet G (fanWitnessS G n A (vs 0)) (fanWitnessS G n A (vs 1))
          (Gᶜ.neighborsIn (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)) T).card C ∧
        ∀ C', IsRemovalIndepSet G (fanWitnessS G n A (vs 0)) (fanWitnessS G n A (vs 1))
          (Gᶜ.neighborsIn (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)) T).card C' →
          C'.card ≤ C.card) ∧
      ∀ C, IsRemovalIndepSet G (fanWitnessS G n A (vs 0)) (fanWitnessS G n A (vs 1))
          (Gᶜ.neighborsIn (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)) T).card C →
        (∀ C', IsRemovalIndepSet G (fanWitnessS G n A (vs 0)) (fanWitnessS G n A (vs 1))
          (Gᶜ.neighborsIn (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)) T).card C' →
          C'.card ≤ C.card) →
        C ⊆ fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1) ∧
          G.IsIndepSet (C : Set V) ∧
          (fanWitnessS G n A (vs 0)).card + (fanWitnessS G n A (vs 1)).card + 2 * T.card ≤
            C.card +
              (Gᶜ.neighborsIn (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)) T).card +
              2 * n + 6 ∧
          (fanWitnessS G n A (vs 0) \ C).card ≤
            (Gᶜ.neighborsIn (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)) T).card +
              n + 3 - T.card ∧
          (fanWitnessS G n A (vs 1) \ C).card ≤
            (Gᶜ.neighborsIn (fanWitnessS G n A (vs 0) ∪ fanWitnessS G n A (vs 1)) T).card +
              n + 3 - T.card := by
  let S₀ := fanWitnessS G n A (vs 0)
  let S₁ := fanWitnessS G n A (vs 1)
  have hs1s2 := claim_s1s2 hV hNoG hNoGc hd_ub hd_hi hAcq hA_lo hvs
  have hdisjS := isGreedyCoveringSeq_disjoint_fanWitnessS hvs (by decide : (0 : Fin 3) ≠ 1)
  have hdisjT : Disjoint T (S₀ ∪ S₁) := disjoint_sdiff_self_left.mono_left hTsub
  have hTS_le_d : T.card + (S₀.card + S₁.card) ≤ d := by
    rw [← card_union_of_disjoint hdisjS, ← card_union_of_disjoint hdisjT]
    refine (card_le_card (union_subset (hTsub.trans sdiff_subset) (union_subset
      (fanWitnessS_subset_compl_of_lt hvs (by decide : (0 : Fin 3) < 2))
      (fanWitnessS_subset_compl_of_lt hvs (by decide : (1 : Fin 3) < 2))))).trans
      (hd_ub (vs 2)).2
  exact exists_max_isRemovalIndepSet hNoG hTcq (card_pos.mp (by omega))
    (fanWitnessS_isIndepSet G n A (vs 0)) (fanWitnessS_isIndepSet G n A (vs 1))
    hdisjS hdisjT (fun _ ↦ by dsimp only [S₀, S₁] at *; omega)
    (fun _ ↦ by dsimp only [S₀, S₁] at *; omega)

private lemma friendshipGraph_compl_of_witness_center {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {A C : Finset V} {vs : Fin 3 → V}
    (hvs : IsGreedyCoveringSeq G n A 3 vs) (hC_ind : G.IsIndepSet (C : Set V))
    {i j : Fin 3} (hij : i ≠ j) {a : V}
    (ha : a ∈ C ∩ fanWitnessS G n A (vs i))
    (hblades : n ≤ min ((fanWitnessS G n A (vs i)).card - 1)
        (A \ fanWitnessC G n A (vs i)).card +
      ((fanWitnessS G n A (vs i)).card - 1 -
        min ((fanWitnessS G n A (vs i)).card - 1) (A \ fanWitnessC G n A (vs i)).card) / 2 +
      (C ∩ fanWitnessS G n A (vs j)).card / 2) :
    friendshipGraph n ⊑ Gᶜ := by
  let S_i := fanWitnessS G n A (vs i)
  let C_i := fanWitnessC G n A (vs i)
  let S_j := fanWitnessS G n A (vs j)
  obtain ⟨haC, haSi⟩ := mem_inter.mp ha
  let X := S_i.erase a
  let Y := A \ C_i
  let Z := C ∩ S_j
  have hX_card : X.card = S_i.card - 1 := card_erase_of_mem haSi
  have hSi_ind := fanWitnessS_isIndepSet G n A (vs i)
  have hSj_ind := fanWitnessS_isIndepSet G n A (vs j)
  have hdisj_SiA := disjoint_fanWitnessS G n A (vs i)
  have hdisj_SjA := disjoint_fanWitnessS G n A (vs j)
  have hdisj_SiSj := isGreedyCoveringSeq_disjoint_fanWitnessS hvs hij
  have hdisj_XY : Disjoint X Y := hdisj_SiA.mono (erase_subset a S_i) sdiff_subset
  have hdisj_XZ : Disjoint X Z := hdisj_SiSj.mono (erase_subset a S_i) inter_subset_right
  have hdisj_YZ : Disjoint Y Z := hdisj_SjA.symm.mono sdiff_subset inter_subset_right
  have hadj_SiY : ∀ x ∈ S_i, ∀ y ∈ Y, Gᶜ.Adj x y := fun x hx y hy ↦ by
    obtain ⟨hyA, hyCi⟩ := mem_sdiff.mp hy
    refine (compl_adj _ _ _).mpr ⟨fun heq ↦ Finset.disjoint_left.mp hdisj_SiA hx (heq ▸ hyA),
      fun hadj ↦ hyCi ?_⟩
    rw [show C_i = G.neighborsIn A S_i from fanWitnessC_def G n A (vs i)]
    exact mem_neighborsIn.mpr ⟨hyA, x, hx, hadj⟩
  have hnb_a : X ∪ Y ∪ Z ⊆ Gᶜ.neighborsIn Finset.univ {a} := fun u hu ↦ by
    refine mem_neighborsIn.mpr ⟨mem_univ u, a, mem_singleton_self a, ?_⟩
    rcases mem_union.mp hu with hxy | hz
    · rcases mem_union.mp hxy with hx | hy
      · exact (compl_adj _ _ _).mpr ⟨(ne_of_mem_erase hx).symm,
          hSi_ind haSi (erase_subset a S_i hx) (ne_of_mem_erase hx).symm⟩
      · exact hadj_SiY a haSi u hy
    · obtain ⟨huC, huSj⟩ := mem_inter.mp hz
      have hne : a ≠ u := fun heq ↦ Finset.disjoint_left.mp hdisj_SiSj haSi (heq ▸ huSj)
      exact (compl_adj _ _ _).mpr ⟨hne, hC_ind haC huC hne⟩
  let m := min X.card Y.card
  obtain ⟨X₁, hX₁, hX₁c⟩ := exists_subset_card_eq (min_le_left X.card Y.card)
  obtain ⟨Y₁, hY₁, hY₁c⟩ := exists_subset_card_eq (min_le_right X.card Y.card)
  have hdisj₁ : Disjoint X₁ Y₁ := hdisj_XY.mono hX₁ hY₁
  obtain ⟨M₁, hM₁, _, hMc₁⟩ := (hall_isMatchOn_deficiency_iff (H := Gᶜ) hdisj₁ 0).mpr fun S hS ↦ by
    by_cases hSne : S.Nonempty
    · obtain ⟨x, hxS⟩ := hSne
      have hY₁_sub : Y₁ ⊆ Gᶜ.neighborsIn Y₁ S := fun y hy ↦
        mem_neighborsIn.mpr ⟨hy, x, hxS, hadj_SiY x (erase_subset a S_i (hX₁ (hS hxS))) y (hY₁ hy)⟩
      have hle1 : S.card ≤ X₁.card := card_le_card hS
      have hle2 : Y₁.card ≤ (Gᶜ.neighborsIn Y₁ S).card := card_le_card hY₁_sub
      omega
    · rw [not_nonempty_iff_eq_empty.mp hSne]
      simp
  let X₂ := X \ X₁
  have hX₂_card : X₂.card = X.card - m := by rw [card_sdiff_of_subset hX₁, hX₁c]
  obtain ⟨M₂, hM₂, hMc₂⟩ := isMatchOn_pair_clique
    ((G.isClique_compl.mpr hSi_ind).subset ((sdiff_subset : X₂ ⊆ X).trans (erase_subset a S_i)))
  change Gᶜ.IsMatchOn X₂ M₂ at hM₂
  change matchedOn X₂ M₂ = 2 * (X₂.card / 2) at hMc₂
  obtain ⟨M₃, hM₃, hMc₃⟩ := isMatchOn_pair_clique
    ((G.isClique_compl.mpr hSj_ind).subset (inter_subset_right : Z ⊆ S_j))
  change Gᶜ.IsMatchOn Z M₃ at hM₃
  change matchedOn Z M₃ = 2 * (Z.card / 2) at hMc₃
  obtain ⟨M₁₂, hM₁₂, hMc₁₂⟩ := isMatchOn_union_disjoint (S₂ := X₂)
    (disjoint_union_left.mpr ⟨disjoint_sdiff_self_right,
      hdisj_XY.symm.mono hY₁ sdiff_subset⟩) hM₁ hM₂
  obtain ⟨M, hM, hMc⟩ := isMatchOn_union_disjoint (S₂ := Z)
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_XZ.mono_left hX₁,
      hdisj_YZ.mono_left hY₁⟩, hdisj_XZ.mono_left sdiff_subset⟩) hM₁₂ hM₃
  have hsub_nb : ((X₁ ∪ Y₁) ∪ X₂ ∪ Z) ⊆ Gᶜ.neighborsIn Finset.univ {a} :=
    (union_subset_union_left (union_subset
      (union_subset_union hX₁ hY₁) (sdiff_subset.trans subset_union_left))).trans hnb_a
  refine friendshipGraph_isContained_of_isMatchOn_neighborsIn hsub_nb hM ?_
  rw [hMc, hMc₁₂, hMc₂, hMc₃, hX₂_card, hX_card]
  rw [hX₁c] at hMc₁
  dsimp only [m] at hMc₁ ⊢
  rw [hX_card] at hMc₁
  dsimp only [Y, Z, S_i, C_i, S_j] at hMc₁ hblades ⊢
  omega

private lemma false_of_mid_unbalanced_black_clique {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n d : ℕ} (hV : Fintype.card V = 31 * n / 6 + 15)
    (hNoG : ¬ friendshipGraph n ⊑ G) (hNoGc : ¬ friendshipGraph n ⊑ Gᶜ)
    (hd_ub : ∀ v : V, (G.neighborsIn Finset.univ {v}).card ≤ d ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd_hi : 4 * d < 11 * n + 20)
    {A : Finset V} (hAcq : G.IsClique (A : Set V)) (hA_lo : 4 * n + 12 ≤ 3 * A.card)
    (ht3 : IsTCoverable G n A 3) :
    False := by
  classical
  obtain ⟨_, ⟨vs, hvs⟩, _⟩ := (isTCoverable_iff G n A 3).mp ht3
  have hvs_mem := ((isGreedyCoveringSeq_iff G n A 3 vs).mp hvs).1
  have hdeg_all : ∀ v : V, 2 * n < (G.neighborsIn Finset.univ {v}).card := fun v ↦ by
    have hge := card_neighborsIn_ge_of_compl_le hV (fun w ↦ (hd_ub w).2) v
    omega
  have hA_ub : 2 * A.card ≤ 3 * n + 1 := by
    by_contra! hgt
    have h4 := le_of_isTCoverable_of_card_gt hNoG hAcq (fun v _ ↦ hdeg_all v) ht3
      (k := 4) (by omega)
    omega
  have hdegs := claim_betterthantrivdegs hV hNoG hNoGc hd_ub hd_hi hAcq hA_lo hvs
  have h23 := claim_twothirds hNoG hAcq hA_lo (fun v _ ↦ hdeg_all v) hvs
  have hs1s2 := claim_s1s2 hV hNoG hNoGc hd_ub hd_hi hAcq hA_lo hvs
  obtain ⟨T, hTsub, hTcq, hTcard⟩ := claim_Texists hV hNoGc hd_ub hd_hi hvs
  obtain ⟨hT_le, ⟨C, hCrem, hCmax⟩, hCbounds⟩ :=
    claim_Cislarge hV hNoG hNoGc hd_ub hd_hi hAcq hA_lo hvs hTsub hTcq hTcard
  obtain ⟨hCsub, hC_ind, hC_card, hS₀_rem, hS₁_rem⟩ := hCbounds C hCrem hCmax
  let S₀ := fanWitnessS G n A (vs 0)
  let S₁ := fanWitnessS G n A (vs 1)
  let C₀ := fanWitnessC G n A (vs 0)
  let C₁ := fanWitnessC G n A (vs 1)
  have hdeg0 := hdegs 0
  have hdeg1 := hdegs 1
  have hS0_ge := fanWitnessS_card_ge hNoG hAcq (hvs_mem 0) (hdeg_all (vs 0))
  have hS1_ge := fanWitnessS_card_ge hNoG hAcq (hvs_mem 1) (hdeg_all (vs 1))
  have hC₀_sdiff : (A \ C₀).card + C₀.card = A.card :=
    card_sdiff_add_card_eq_card (fanWitnessC_subset G n A (vs 0))
  have hC₁_sdiff : (A \ C₁).card + C₁.card = A.card :=
    card_sdiff_add_card_eq_card (fanWitnessC_subset G n A (vs 1))
  have hS₀_split : (S₀ \ C).card + (C ∩ S₀).card = S₀.card := by
    rw [inter_comm]; exact card_sdiff_add_card_inter S₀ C
  have hS₁_split : (S₁ \ C).card + (C ∩ S₁).card = S₁.card := by
    rw [inter_comm]; exact card_sdiff_add_card_inter S₁ C
  have hdisjS := isGreedyCoveringSeq_disjoint_fanWitnessS hvs (by decide : (0 : Fin 3) ≠ 1)
  have hC_split : (C ∩ S₀).card + (C ∩ S₁).card = C.card := by
    rw [← card_union_of_disjoint (hdisjS.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, inter_eq_left.mpr hCsub]
  dsimp only [S₀, S₁, C₀, C₁] at *
  obtain ⟨a₁, ha₁⟩ := card_pos.mp (by omega : 0 < (C ∩ fanWitnessS G n A (vs 0)).card)
  obtain ⟨a₂, ha₂⟩ := card_pos.mp (by omega : 0 < (C ∩ fanWitnessS G n A (vs 1)).card)
  by_cases hcase : n < 6 * (C ∩ fanWitnessS G n A (vs 1)).card
  · have hmin : min ((fanWitnessS G n A (vs 0)).card - 1)
        (A \ fanWitnessC G n A (vs 0)).card = (A \ fanWitnessC G n A (vs 0)).card :=
      min_eq_right (by omega)
    exact hNoGc (friendshipGraph_compl_of_witness_center hvs hC_ind (by decide : (0 : Fin 3) ≠ 1)
      ha₁ (by rw [hmin]; omega))
  · exact hNoGc (friendshipGraph_compl_of_witness_center hvs hC_ind (by decide : (1 : Fin 3) ≠ 0)
      ha₂ (by
        by_cases hle : (A \ fanWitnessC G n A (vs 1)).card ≤ (fanWitnessS G n A (vs 1)).card - 1
        · rw [min_eq_right hle]; omega
        · rw [min_eq_left (by omega)]; omega))

private lemma isTCoverable_three_of_clique {V : Type*} [Fintype V] {H : SimpleGraph V}
    {n d : ℕ} (hV : Fintype.card V = 31 * n / 6 + 15)
    (hNoH : ¬ friendshipGraph n ⊑ H)
    (hd_compl : ∀ v : V, (Hᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd_hi : 4 * d < 11 * n + 20)
    {A : Finset V} (hAcq : H.IsClique (A : Set V)) (hA_lo : 4 * n + 12 ≤ 3 * A.card)
    (hcov_le : ∀ t, IsTCoverable H n A t → t ≤ 3) :
    IsTCoverable H n A 3 := by
  have hdeg_all : ∀ v : V, 2 * n < (H.neighborsIn Finset.univ {v}).card := fun v ↦ by
    have hge := card_neighborsIn_ge_of_compl_le hV hd_compl v
    omega
  obtain ⟨t, ht⟩ := exists_isTCoverable hNoH hAcq (by omega) (fun v _ ↦ hdeg_all v)
  have ht_ge : 3 ≤ t := le_of_isTCoverable_of_card_gt hNoH hAcq (fun v _ ↦ hdeg_all v) ht
    (k := 3) (by omega)
  have ht_le : t ≤ 3 := hcov_le t ht
  obtain rfl : t = 3 := by omega
  exact ht

/-- If `G` is a graph on `31 * n / 6 + 15` vertices whose maximum degree in `G` and `Gᶜ` is `d`
satisfying `8 * n + 18 ≤ 3 * d` and `4 * d < 11 * n + 20`, and every monochromatic clique of order
at least `n + 1` is at most `3`-coverable, then either `G` or `Gᶜ` contains `friendshipGraph n`. -/
theorem case_mid_unbalanced_deg {V : Type*} [Fintype V] {G : SimpleGraph V} {n d : ℕ}
    (hV : Fintype.card V = 31 * n / 6 + 15)
    (hd_ub : ∀ v : V, (G.neighborsIn Finset.univ {v}).card ≤ d ∧
      (Gᶜ.neighborsIn Finset.univ {v}).card ≤ d)
    (hd_ex : ∃ v : V, (G.neighborsIn Finset.univ {v}).card = d ∨
      (Gᶜ.neighborsIn Finset.univ {v}).card = d)
    (hd_lo : 8 * n + 18 ≤ 3 * d) (hd_hi : 4 * d < 11 * n + 20)
    (hcov : ∀ A : Finset V, n + 1 ≤ A.card → ∀ t,
      (G.IsClique (A : Set V) ∧ IsTCoverable G n A t) ∨
        (Gᶜ.IsClique (A : Set V) ∧ IsTCoverable Gᶜ n A t) → t ≤ 3) :
    friendshipGraph n ⊑ G ∨ friendshipGraph n ⊑ Gᶜ := by
  by_contra hNo
  rw [not_or] at hNo
  obtain ⟨hNoG, hNoGc⟩ := hNo
  obtain ⟨v₀, hv₀⟩ := hd_ex
  obtain ⟨A, hA_card, hAcq | hAcq⟩ := exists_monochromatic_clique_of_not_friendshipGraph hNoG
    hNoGc (by omega) ⟨v₀, hv₀.imp Eq.ge Eq.ge⟩
  · have hA_lo : 4 * n + 12 ≤ 3 * A.card := by omega
    have ht3 := isTCoverable_three_of_clique hV hNoG (fun v ↦ (hd_ub v).2) hd_hi hAcq hA_lo
      fun t ht ↦ hcov A (by omega) t (Or.inl ⟨hAcq, ht⟩)
    exact false_of_mid_unbalanced_black_clique hV hNoG hNoGc hd_ub hd_hi hAcq hA_lo ht3
  · have hA_lo : 4 * n + 12 ≤ 3 * A.card := by omega
    have ht3 := isTCoverable_three_of_clique (H := Gᶜ) hV hNoGc
      (fun v ↦ by simpa using (hd_ub v).1) hd_hi hAcq hA_lo
      fun t ht ↦ hcov A (by omega) t (Or.inr ⟨hAcq, ht⟩)
    exact false_of_mid_unbalanced_black_clique (G := Gᶜ) hV hNoGc (by simpa using hNoG)
      (fun v ↦ ⟨(hd_ub v).2, by simpa using (hd_ub v).1⟩) hd_hi hAcq hA_lo ht3

end MidUnbalancedDeg

end Papers.arxiv_2109_07935
