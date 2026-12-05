module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jessica De Silva, Adam B. Dionne, Aidan
   Dunkelberg, Pamela E. Harris, "Very Well-Covered Graphs with the Erd\H{o}s-Ko-Rado Property",
   arXiv:2106.09067, https://arxiv.org/abs/2106.09067, DOI:
   https://doi.org/10.2140/involve.2023.16.35. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_09067.PendantPath

/-!
# Maximum `r`-Stars and Non-`n`-EKR for Pendant Path Graphs

Formalizes the main theorems of Section 3 (`\label{thetheorem}` and `\label{notNEKR}`) and the
conjectured `r`-EKR regime of Section 4 of De Silva, Dionne, Dunkelberg, and Harris,
*Very well-covered graphs with the Erdős–Ko–Rado property* (`arXiv:2106.09067`).

## Main declarations

- `card_indepStar_coronaK1_pathGraph_one`, `card_indepStar_coronaK1_pathGraph_two`,
  `card_indepStar_coronaK1_pathGraph_one_vertex`, `card_indepStar_coronaK1_pathGraph_le_second`:
  base cases `r = 1, 2`, single-vertex case `n = 1`, and maximum `r`-stars of `P_n^*` for `2 ≤ n`
  centered at the two pendant vertices attached to the second outermost vertices of `P_n`.
- `not_isEKR_coronaK1_pathGraph_self`, `not_isStrictlyEKR_coronaK1_pathGraph_self`,
  `isEKR_coronaK1_pathGraph_self_of_le_three`: failure of `n`-EKR and strict `n`-EKR on `P_n^*` for
  all `4 ≤ n`, with sharpness for `1 ≤ n ≤ 3`.
- `PendantPathEKRConjecture`, `pendantPathEKRConjecture_of_holroydTalbot`: conjectured `r`-EKR
  regime `1 ≤ r`, `2 * r ≤ n` for `P_n^*` deduced from the Holroyd–Talbot conjecture.

## Source correspondence

`Well_Covered_Graphs_with_the_EKR_Property.tex`:
- `\label{thetheorem}` (Section 1, line 161; Section 3, lines 537–552):
  `card_indepStar_coronaK1_pathGraph_one`, `card_indepStar_coronaK1_pathGraph_two`,
  `card_indepStar_coronaK1_pathGraph_one_vertex`, `card_indepStar_coronaK1_pathGraph_le_second`.
- `\label{notNEKR}` (Section 3, lines 556–569): `not_isEKR_coronaK1_pathGraph_self`,
  `not_isStrictlyEKR_coronaK1_pathGraph_self`, `isEKR_coronaK1_pathGraph_self_of_le_three`.
- Future-work conjecture (Section 4, lines 575–577): `PendantPathEKRConjecture`,
  `pendantPathEKRConjecture_of_holroydTalbot`.

## Formalization Notes

See `README.md#formalization-notes`: when `n = 1`, the single-vertex path `P_1` has no second
outermost vertices. Adding `2 ≤ n` repairs `\label{thetheorem}` sharply, while `n = 1` is handled
separately by `card_indepStar_coronaK1_pathGraph_one_vertex`.
-/

@[expose] public section

namespace Papers.arxiv_2106_09067

open SimpleGraph

/-! ### 1. Maximum `r`-Stars of `P_n^*` -/

section MaximumStarsPath

/-- Base case `r = 1`: every pendant `1`-star of `P_n^*` has cardinality `1`. -/
theorem card_indepStar_coronaK1_pathGraph_one {n : ℕ} (i : Fin n) :
    (((pathGraph n).coronaK1).indepStar 1 (.inr i)).card = 1 := by simp

/-- Base case `r = 2`: every pendant `2`-star of `P_n^*` has cardinality `2 * n - 2`. -/
theorem card_indepStar_coronaK1_pathGraph_two {n : ℕ} (i : Fin n) :
    (((pathGraph n).coronaK1).indepStar 2 (.inr i)).card = 2 * n - 2 := by
  let p : Fin n ⊕ Fin n := .inr i
  let x : Fin n ⊕ Fin n := .inl i
  have heq : ((pathGraph n).coronaK1).indepStar 2 p =
      (Finset.univ \ ({p, x} : Finset (Fin n ⊕ Fin n))).image (fun u ↦ {p, u}) := by
    ext S; simp only [mem_indepStar_iff, isNIndepSet_iff, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨⟨hSind, hScard⟩, hpS⟩
      obtain ⟨u, huS, hup⟩ := Finset.exists_mem_ne (hScard ▸ by omega : 1 < S.card) p
      have hux : u ≠ x := fun h ↦ hSind hpS (h ▸ huS) (by simp [p, x]) (by simp [p, x])
      have hpair : ({p, u} : Finset _) = S := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hpS (Finset.singleton_subset_iff.mpr huS))
        (by rw [Finset.card_pair (Ne.symm hup), hScard])
      exact ⟨u, ⟨hup, hux⟩, hpair⟩
    · rintro ⟨u, ⟨hup, hux⟩, rfl⟩
      refine ⟨⟨fun a ha b hb hab hadj ↦ ?_, Finset.card_pair (Ne.symm hup)⟩,
        Finset.mem_insert_self _ _⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hab rfl
      · rcases b with j | j <;>
          simp only [p, coronaK1_adj_inr_inl, not_coronaK1_adj_inr_inr] at hadj
        exact hux (congrArg Sum.inl hadj.symm)
      · rcases a with j | j <;>
          simp only [p, coronaK1_adj_inl_inr, not_coronaK1_adj_inr_inr] at hadj
        exact hux (congrArg Sum.inl hadj)
      · exact hab rfl
  rw [heq, Finset.card_image_of_injOn]
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Finset.card_pair (by simp [p, x])]; omega
  · intro u₁ hu₁ u₂ _ heq'
    dsimp only at heq'
    have hup₁ : u₁ ≠ p := fun h ↦ (Finset.mem_sdiff.mp hu₁).2 (by simp [h])
    have hm : u₁ ∈ ({p, u₂} : Finset _) := by
      rw [← heq']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (Finset.mem_insert.mp hm).elim (fun h ↦ (hup₁ h).elim) Finset.mem_singleton.mp

/-- Single-vertex complement `n = 1`: in `P_1^*`, both vertices have identical `r`-star sizes. -/
theorem card_indepStar_coronaK1_pathGraph_one_vertex (r : ℕ) (v : Fin 1 ⊕ Fin 1) :
    (((pathGraph 1).coronaK1).indepStar r v).card =
      (((pathGraph 1).coronaK1).indepStar r (.inr 0)).card := by
  rcases v with i | i <;> fin_cases i
  · let e : (pathGraph 1).coronaK1 ≃g (pathGraph 1).coronaK1 :=
      { toEquiv := Equiv.sumComm (Fin 1) (Fin 1)
        map_rel_iff' := fun {x y} ↦ by
          rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;> decide }
    exact e.card_indepStar r (.inl 0)
  · rfl

private lemma card_indepStar_coronaK1_pathGraph_inr_le_one {n r : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (((pathGraph n).coronaK1).indepStar r (.inr i)).card ≤
      (((pathGraph n).coronaK1).indepStar r (.inr ⟨1, by omega⟩)).card := by
  induction r using Nat.strongRecOn generalizing n with
  | ind r ihr =>
    rcases r with _ | _ | _ | r'
    · simp
    · simp
    · rw [card_indepStar_coronaK1_pathGraph_two, card_indepStar_coronaK1_pathGraph_two]
    · set r0 := r' + 3
      rcases lt_or_ge n r0 with hnr | hnr
      · have hemp : ((pathGraph n).coronaK1).indepStar r0 (.inr i) = ∅ := by
          refine Finset.eq_empty_iff_forall_notMem.mpr fun S hS ↦ ?_
          obtain ⟨hSind, hScard⟩ := (mem_indepStar_iff.mp hS).1
          have hle := hSind.card_le_indepNum
          simp only [indepNum_coronaK1, Fintype.card_fin] at hle
          omega
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      · induction n, hnr using Nat.le_induction with
        | base =>
          exact (card_indepStar_coronaK1_pathGraph_self_le_second hn (.inr i)).1
        | succ l hl ihl =>
          have hl4 : 4 ≤ l + 1 := by omega
          have hrec2 := card_indepStar_coronaK1_pathGraph_recurrence
            (n := l + 1) (r := r0) (i := 1) (by omega) (by omega)
          change (((pathGraph (l + 1)).coronaK1).indepStar r0 (.inr ⟨1, by omega⟩)).card =
            (((pathGraph l).coronaK1).indepStar r0 (.inr ⟨1, by omega⟩)).card +
            (((pathGraph l).coronaK1).indepStar (r0 - 1) (.inr ⟨1, by omega⟩)).card +
            (((pathGraph (l - 1)).coronaK1).indepStar (r0 - 1) (.inr ⟨1, by omega⟩)).card +
            (((pathGraph (l - 1)).coronaK1).indepStar (r0 - 2) (.inr ⟨1, by omega⟩)).card at hrec2
          rcases lt_trichotomy (i : ℕ) (l - 1) with hilt | hieq | higt
          · have hreci := card_indepStar_coronaK1_pathGraph_recurrence
              (n := l + 1) (r := r0) (i := (i : ℕ)) (by omega) (by omega)
            change (((pathGraph (l + 1)).coronaK1).indepStar r0 (.inr ⟨i, by omega⟩)).card =
              (((pathGraph l).coronaK1).indepStar r0 (.inr ⟨i, by omega⟩)).card +
              (((pathGraph l).coronaK1).indepStar (r0 - 1) (.inr ⟨i, by omega⟩)).card +
              (((pathGraph (l - 1)).coronaK1).indepStar (r0 - 1) (.inr ⟨i, by omega⟩)).card +
              (((pathGraph (l - 1)).coronaK1).indepStar (r0 - 2) (.inr ⟨i, by omega⟩)).card at hreci
            have hi_eq : (⟨(i : ℕ), by omega⟩ : Fin (l + 1)) = i := Fin.ext rfl
            rw [hi_eq] at hreci
            have ha := ihl (by omega) ⟨(i : ℕ), by omega⟩
            have hb := ihr (r0 - 1) (by omega) (by omega : 2 ≤ l) ⟨(i : ℕ), by omega⟩
            have hc := ihr (r0 - 1) (by omega) (by omega : 2 ≤ l - 1) ⟨(i : ℕ), by omega⟩
            have hd := ihr (r0 - 2) (by omega) (by omega : 2 ≤ l - 1) ⟨(i : ℕ), by omega⟩
            omega
          · have hi_eq : i = ⟨l + 1 - 2, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hi_eq]
            have hrev : (⟨1, by omega⟩ : Fin (l + 1)).rev = ⟨l + 1 - 2, by omega⟩ := by
              ext; simp
            rw [← hrev, card_indepStar_coronaK1_pathGraph_inr_rev]
          · have hi_eq : i = ⟨l + 1 - 1, by omega⟩ := by
              have := i.isLt; ext; dsimp; omega
            rw [hi_eq]
            have hsym := (card_indepStar_coronaK1_pathGraph_symmetry hl4 (by omega : 1 ≤ r0)).1
            change (((pathGraph (l + 1)).coronaK1).indepStar r0 (.inr ⟨l + 1 - 1, by omega⟩)).card =
              (((pathGraph l).coronaK1).indepStar r0 (.inr ⟨0, by omega⟩)).card +
              (((pathGraph l).coronaK1).indepStar (r0 - 1) (.inr ⟨0, by omega⟩)).card +
              (((pathGraph (l - 1)).coronaK1).indepStar (r0 - 1) (.inr ⟨0, by omega⟩)).card +
              (((pathGraph (l - 1)).coronaK1).indepStar (r0 - 2) (.inr ⟨0, by omega⟩)).card at hsym
            have ha := ihl (by omega) ⟨0, by omega⟩
            have hb := ihr (r0 - 1) (by omega) (by omega : 2 ≤ l) ⟨0, by omega⟩
            have hc := ihr (r0 - 1) (by omega) (by omega : 2 ≤ l - 1) ⟨0, by omega⟩
            have hd := ihr (r0 - 2) (by omega) (by omega : 2 ≤ l - 1) ⟨0, by omega⟩
            omega

/-- **Maximum `r`-stars of `P_n^*`**: for all `2 ≤ n` and `r : ℕ` (including `1 ≤ r ≤ n`), the
`r`-stars centered at the two pendant vertices appended to the second outermost vertices of `P_n`
(`⟨1, _⟩` and `⟨n - 2, _⟩` in 0-indexed `Fin n`) achieve maximum cardinality among all `r`-stars of
`P_n^*`. -/
theorem card_indepStar_coronaK1_pathGraph_le_second {n r : ℕ} (hn : 2 ≤ n) (v : Fin n ⊕ Fin n) :
    (((pathGraph n).coronaK1).indepStar r v).card ≤
      (((pathGraph n).coronaK1).indepStar r (.inr ⟨1, by omega⟩)).card ∧
    (((pathGraph n).coronaK1).indepStar r (.inr ⟨n - 2, by omega⟩)).card =
      (((pathGraph n).coronaK1).indepStar r (.inr ⟨1, by omega⟩)).card := by
  have hrev : (⟨1, by omega⟩ : Fin n).rev = ⟨n - 2, by omega⟩ := by ext; simp
  have heq : (((pathGraph n).coronaK1).indepStar r (.inr ⟨n - 2, by omega⟩)).card =
      (((pathGraph n).coronaK1).indepStar r (.inr ⟨1, by omega⟩)).card := by
    rw [← hrev, card_indepStar_coronaK1_pathGraph_inr_rev]
  refine ⟨?_, heq⟩
  obtain ⟨k, hk⟩ := card_indepStar_coronaK1_le_pendant (pathGraph n) r v
  exact hk.trans (card_indepStar_coronaK1_pathGraph_inr_le_one hn k)

end MaximumStarsPath

/-! ### 2. Failure of `n`-EKR on `P_n^*` (`4 ≤ n`) and Future-Work Conjecture -/

section NonNEKRPath

private def altSetA (n : ℕ) : Finset (Fin n ⊕ Fin n) :=
  Finset.univ.image (fun i : Fin n ↦ if Even (i : ℕ) then .inl i else .inr i)

private def altSetC (n : ℕ) : Finset (Fin n ⊕ Fin n) :=
  Finset.univ.image (fun i : Fin n ↦ if Even (i : ℕ) then .inr i else .inl i)

private lemma altSetA_mem_indepSetsOfCard (n : ℕ) :
    altSetA n ∈ ((pathGraph n).coronaK1).indepSetsOfCard n := by
  have hcor : ((pathGraph n).coronaK1).indepSetsOfCard (Fintype.card (Fin n)) =
      ((pathGraph n).coronaK1).indepSetsOfCard n := by simp
  rw [← hcor, mem_indepSetsOfCard_card_coronaK1_iff]
  refine ⟨fun u hu v hv _ hadj ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    by_cases ha : Even (a : ℕ) <;> by_cases hb : Even (b : ℕ)
    · simp only [ha, hb, ↓reduceIte, coronaK1_adj_inl_inl, pathGraph_adj] at hadj
      rcases hadj with h | h
      · have h' := congrArg Even h; rw [Nat.even_add_one] at h'; exact (h'.mpr hb) ha
      · have h' := congrArg Even h; rw [Nat.even_add_one] at h'; exact (h'.mpr ha) hb
    · simp only [ha, hb, ↓reduceIte, coronaK1_adj_inl_inr] at hadj
      exact hb (congrArg Fin.val hadj ▸ ha)
    · simp only [ha, hb, ↓reduceIte, coronaK1_adj_inr_inl] at hadj
      exact ha (congrArg Fin.val hadj ▸ hb)
    · simp [ha, hb] at hadj
  · by_cases hi : Even (i : ℕ)
    · refine Or.inl ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [hi]⟩, ?_⟩
      simp only [altSetA, Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨j, hj⟩; split_ifs at hj with hjE
      obtain rfl := Sum.inr.inj hj; exact absurd hi hjE
    · refine Or.inr ⟨?_, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [hi]⟩⟩
      simp only [altSetA, Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨j, hj⟩; split_ifs at hj with hjE
      obtain rfl := Sum.inl.inj hj; exact absurd hjE hi

private lemma altSetC_mem_indepSetsOfCard (n : ℕ) :
    altSetC n ∈ ((pathGraph n).coronaK1).indepSetsOfCard n := by
  have hcor : ((pathGraph n).coronaK1).indepSetsOfCard (Fintype.card (Fin n)) =
      ((pathGraph n).coronaK1).indepSetsOfCard n := by simp
  rw [← hcor, mem_indepSetsOfCard_card_coronaK1_iff]
  refine ⟨fun u hu v hv _ hadj ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    by_cases ha : Even (a : ℕ) <;> by_cases hb : Even (b : ℕ)
    · simp [ha, hb] at hadj
    · simp only [ha, hb, ↓reduceIte, coronaK1_adj_inr_inl] at hadj
      exact hb (congrArg Fin.val hadj ▸ ha)
    · simp only [ha, hb, ↓reduceIte, coronaK1_adj_inl_inr] at hadj
      exact ha (congrArg Fin.val hadj ▸ hb)
    · simp only [ha, hb, ↓reduceIte, coronaK1_adj_inl_inl, pathGraph_adj] at hadj
      rcases hadj with h | h
      · have h' := congrArg Even h; rw [Nat.even_add_one] at h'; exact hb (h'.mp ha)
      · have h' := congrArg Even h; rw [Nat.even_add_one] at h'; exact ha (h'.mp hb)
  · by_cases hi : Even (i : ℕ)
    · refine Or.inr ⟨?_, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [hi]⟩⟩
      simp only [altSetC, Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨j, hj⟩; split_ifs at hj with hjE
      obtain rfl := Sum.inl.inj hj; exact absurd hi hjE
    · refine Or.inl ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [hi]⟩, ?_⟩
      simp only [altSetC, Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨j, hj⟩; split_ifs at hj with hjE
      obtain rfl := Sum.inr.inj hj; exact absurd hjE hi

/-- Any two disjoint maximum independent sets `S₁, S₂ ∈ \mathcal{I}^{(n)}(P_n^*)` on `n ≥ 1`
must be the two alternating sets `A` and `C`. -/
private lemma eq_altSetA_or_altSetC_of_disjoint {n : ℕ} (hn : 1 ≤ n)
    {S₁ S₂ : Finset (Fin n ⊕ Fin n)}
    (hS₁ : S₁ ∈ ((pathGraph n).coronaK1).indepSetsOfCard n)
    (hS₂ : S₂ ∈ ((pathGraph n).coronaK1).indepSetsOfCard n)
    (hdisj : Disjoint S₁ S₂) :
    S₁ = altSetA n ∨ S₁ = altSetC n := by
  have hcor : ((pathGraph n).coronaK1).indepSetsOfCard (Fintype.card (Fin n)) =
      ((pathGraph n).coronaK1).indepSetsOfCard n := by simp
  obtain ⟨hS₁_ind, hxor₁⟩ := mem_indepSetsOfCard_card_coronaK1_iff.mp (hcor ▸ hS₁)
  obtain ⟨hS₂_ind, hxor₂⟩ := mem_indepSetsOfCard_card_coronaK1_iff.mp (hcor ▸ hS₂)
  have hinl_compl : ∀ i : Fin n, (.inl i : Fin n ⊕ Fin n) ∉ S₁ → (.inl i : Fin n ⊕ Fin n) ∈ S₂ := by
    intro i hnot1
    have hr1 : (.inr i : Fin n ⊕ Fin n) ∈ S₁ := by
      rcases hxor₁ i with ⟨hl, _⟩ | ⟨_, hr⟩; exacts [(hnot1 hl).elim, hr]
    rcases hxor₂ i with ⟨hl, _⟩ | ⟨_, hr⟩
    exacts [hl, (Finset.disjoint_left.mp hdisj hr1 hr).elim]
  have halt : ∀ k : ℕ, (hk : k + 1 < n) →
      ((.inl ⟨k, by omega⟩ : Fin n ⊕ Fin n) ∈ S₁ ↔
        (.inl ⟨k + 1, hk⟩ : Fin n ⊕ Fin n) ∉ S₁) := by
    intro k hk
    refine ⟨fun h1 h2 ↦ hS₁_ind h1 h2 (by simp [Fin.ext_iff]) (by simp [pathGraph_adj]),
      fun hnot1 ↦ by_contra fun hnot0 ↦ ?_⟩
    exact hS₂_ind (hinl_compl _ hnot0) (hinl_compl _ hnot1)
      (by simp [Fin.ext_iff]) (by simp [pathGraph_adj])
  have eq_altA_of_iff (hiff : ∀ k : ℕ, (hk : k < n) →
      ((.inl ⟨k, hk⟩ : Fin n ⊕ Fin n) ∈ S₁ ↔ Even k)) : S₁ = altSetA n := by
    ext u; simp only [altSetA, Finset.mem_image, Finset.mem_univ, true_and]
    rcases u with i | i
    · refine ⟨fun hiS ↦ ⟨i, by simp [(hiff i.1 i.2).mp hiS]⟩, ?_⟩
      rintro ⟨j, hj⟩; split_ifs at hj with hjE
      obtain rfl := Sum.inl.inj hj; exact (hiff j.1 j.2).mpr hjE
    · refine ⟨fun hiS ↦ ⟨i, ?_⟩, ?_⟩
      · have hnotL : (.inl i : Fin n ⊕ Fin n) ∉ S₁ := fun hl ↦
          hS₁_ind hl hiS Sum.inl_ne_inr (by simp)
        have hnotE : ¬ Even (i : ℕ) := fun hE ↦ hnotL ((hiff i.1 i.2).mpr hE)
        simp [hnotE]
      · rintro ⟨j, hj⟩; split_ifs at hj with hjE
        obtain rfl := Sum.inr.inj hj
        rcases hxor₁ j with ⟨hl, _⟩ | ⟨_, hr⟩
        · exact (hjE ((hiff j.1 j.2).mp hl)).elim
        · exact hr
  have eq_altC_of_iff (hiff : ∀ k : ℕ, (hk : k < n) →
      ((.inl ⟨k, hk⟩ : Fin n ⊕ Fin n) ∈ S₁ ↔ ¬ Even k)) : S₁ = altSetC n := by
    ext u; simp only [altSetC, Finset.mem_image, Finset.mem_univ, true_and]
    rcases u with i | i
    · refine ⟨fun hiS ↦ ⟨i, by simp [(hiff i.1 i.2).mp hiS]⟩, ?_⟩
      rintro ⟨j, hj⟩; split_ifs at hj with hjE
      obtain rfl := Sum.inl.inj hj; exact (hiff j.1 j.2).mpr hjE
    · refine ⟨fun hiS ↦ ⟨i, ?_⟩, ?_⟩
      · have hnotL : (.inl i : Fin n ⊕ Fin n) ∉ S₁ := fun hl ↦
          hS₁_ind hl hiS Sum.inl_ne_inr (by simp)
        have hE : Even (i : ℕ) := by_contra fun hnotE ↦ hnotL ((hiff i.1 i.2).mpr hnotE)
        simp [hE]
      · rintro ⟨j, hj⟩; split_ifs at hj with hjE
        obtain rfl := Sum.inr.inj hj
        rcases hxor₁ j with ⟨hl, _⟩ | ⟨_, hr⟩
        · exact ((hiff j.1 j.2).mp hl hjE).elim
        · exact hr
  by_cases h0 : (.inl ⟨0, hn⟩ : Fin n ⊕ Fin n) ∈ S₁
  · refine Or.inl (eq_altA_of_iff fun k ↦ ?_)
    induction k with
    | zero => intro _; exact iff_of_true h0 Even.zero
    | succ k ih =>
      intro hk; have ihk := ih (by omega)
      have hiff1 := halt k hk; rw [ihk] at hiff1; rw [Nat.even_add_one]
      exact iff_not_comm.mp hiff1
  · refine Or.inr (eq_altC_of_iff fun k ↦ ?_)
    induction k with
    | zero => intro _; exact iff_of_false h0 (not_not.mpr Even.zero)
    | succ k ih =>
      intro hk; have ihk := ih (by omega)
      have hiff1 := halt k hk; rw [ihk] at hiff1; rw [Nat.even_add_one]
      exact iff_not_comm.mp hiff1

/-- **Failure of `n`-EKR on `P_n^*` for `4 ≤ n`**: for every `n ≥ 4`, the pendant path graph
`P_n^* = (pathGraph n).coronaK1` is not `n`-EKR. -/
theorem not_isEKR_coronaK1_pathGraph_self {n : ℕ} (hn : 4 ≤ n) :
    ¬ ((pathGraph n).coronaK1).IsEKR n := by
  rintro ⟨v, hv⟩
  let ℬ := ((pathGraph n).coronaK1).indepSetsOfCard n \ {altSetC n}
  have hℬ : ((pathGraph n).coronaK1).IsIntersectingIndepFamily n ℬ := by
    rw [isIntersectingIndepFamily_iff]
    refine ⟨Finset.sdiff_subset, fun S₁ hS₁ S₂ hS₂ hdisj ↦ ?_⟩
    obtain ⟨hS₁_mem, hS₁_neC⟩ := Finset.mem_sdiff.mp hS₁
    obtain ⟨hS₂_mem, hS₂_neC⟩ := Finset.mem_sdiff.mp hS₂
    rw [Finset.mem_singleton] at hS₁_neC hS₂_neC
    rcases eq_altSetA_or_altSetC_of_disjoint (by omega) hS₁_mem hS₂_mem hdisj with rfl | h1C
    · rcases eq_altSetA_or_altSetC_of_disjoint (by omega) hS₂_mem hS₁_mem hdisj.symm with rfl | h2C
      · have h0A : (.inl ⟨0, by omega⟩ : Fin n ⊕ Fin n) ∈ altSetA n :=
          Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩
        exact Finset.not_disjoint_iff.mpr ⟨.inl ⟨0, by omega⟩, h0A, h0A⟩ hdisj
      · exact hS₂_neC h2C
    · exact hS₁_neC h1C
  have hℬ_card : ℬ.card = shiftedFib n - 1 := by
    rw [Finset.card_sdiff_of_subset
        (Finset.singleton_subset_iff.mpr (altSetC_mem_indepSetsOfCard n)),
      card_indepSetsOfCard_coronaK1_pathGraph_self n, Finset.card_singleton]
  have hstar_le : (((pathGraph n).coronaK1).indepStar n v).card ≤ 2 * shiftedFib (n - 2) := by
    refine (card_indepStar_coronaK1_pathGraph_self_le_second (by omega : 2 ≤ n) v).1.trans ?_
    rw [card_indepStar_coronaK1_pathGraph_self n ⟨1, by omega⟩, shiftedFib_one,
      show n - 1 - 1 = n - 2 by omega]
  have hle := hv ℬ hℬ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hsub : m + 4 - 2 = m + 2 := by omega
  rw [hℬ_card] at hle
  rw [hsub] at hstar_le
  have hfib4 : shiftedFib (m + 4) =
      shiftedFib (m + 2) + shiftedFib (m + 1) + shiftedFib (m + 2) := by
    rw [show m + 4 = (m + 2) + 2 by omega, shiftedFib_add_two (m + 2),
      show m + 2 + 1 = (m + 1) + 2 by omega, shiftedFib_add_two (m + 1)]
  have hm1 : 2 ≤ shiftedFib (m + 1) := shiftedFib_mono (by omega : 1 ≤ m + 1)
  omega

/-- Every strictly `r`-EKR graph is `r`-EKR, so `P_n^*` is not strictly `n`-EKR for `4 ≤ n`. -/
theorem not_isStrictlyEKR_coronaK1_pathGraph_self {n : ℕ} (hn : 4 ≤ n) :
    ¬ ((pathGraph n).coronaK1).IsStrictlyEKR n :=
  fun h ↦ not_isEKR_coronaK1_pathGraph_self hn h.isEKR

/-- **Sharpness of `4 ≤ n` in non-`n`-EKR**: for `1 ≤ n ≤ 3`, `P_n^*` is `n`-EKR. -/
theorem isEKR_coronaK1_pathGraph_self_of_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    ((pathGraph n).coronaK1).IsEKR n := by
  have hne : Nonempty (Fin n ⊕ Fin n) := ⟨.inr ⟨0, hn1⟩⟩
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl
  · exact isEKR_one _
  · refine ⟨.inr ⟨1, by omega⟩, fun 𝒜 h𝒜 ↦ ?_⟩
    have hcard : (((pathGraph 2).coronaK1).indepStar 2 (.inr ⟨1, by omega⟩)).card = 2 := by
      rw [card_indepStar_coronaK1_pathGraph_self 2 ⟨1, by omega⟩]; rfl
    rw [hcard]
    by_cases hC : altSetC 2 ∈ 𝒜
    · have hsub : 𝒜 ⊆ ((pathGraph 2).coronaK1).indepSetsOfCard 2 \ {altSetA 2} := by
        intro S hS; rw [Finset.mem_sdiff, Finset.mem_singleton]
        refine ⟨h𝒜.1 hS, fun hSA ↦ ?_⟩
        subst hSA
        have hdisj : Disjoint (altSetA 2) (altSetC 2) := Finset.disjoint_left.mpr fun u huA huC ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huA
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp huC
          fin_cases i <;> fin_cases j <;> simp at hj
        exact (isIntersectingIndepFamily_iff.mp h𝒜).2 hS hC hdisj
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset
          (Finset.singleton_subset_iff.mpr (altSetA_mem_indepSetsOfCard 2)),
        card_indepSetsOfCard_coronaK1_pathGraph_self 2, Finset.card_singleton] at hc
      exact hc
    · have hsub : 𝒜 ⊆ ((pathGraph 2).coronaK1).indepSetsOfCard 2 \ {altSetC 2} :=
        fun S hS ↦ Finset.mem_sdiff.mpr ⟨h𝒜.1 hS, Finset.notMem_singleton.mpr fun h ↦ hC (h ▸ hS)⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset
          (Finset.singleton_subset_iff.mpr (altSetC_mem_indepSetsOfCard 2)),
        card_indepSetsOfCard_coronaK1_pathGraph_self 2, Finset.card_singleton] at hc
      exact hc
  · refine ⟨.inr ⟨1, by omega⟩, fun 𝒜 h𝒜 ↦ ?_⟩
    have hcard : (((pathGraph 3).coronaK1).indepStar 3 (.inr ⟨1, by omega⟩)).card = 4 := by
      rw [card_indepStar_coronaK1_pathGraph_self 3 ⟨1, by omega⟩]; rfl
    rw [hcard]
    by_cases hC : altSetC 3 ∈ 𝒜
    · have hsub : 𝒜 ⊆ ((pathGraph 3).coronaK1).indepSetsOfCard 3 \ {altSetA 3} := by
        intro S hS; rw [Finset.mem_sdiff, Finset.mem_singleton]
        refine ⟨h𝒜.1 hS, fun hSA ↦ ?_⟩
        subst hSA
        have hdisj : Disjoint (altSetA 3) (altSetC 3) := Finset.disjoint_left.mpr fun u huA huC ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huA
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp huC
          fin_cases i <;> fin_cases j <;> simp at hj
        exact (isIntersectingIndepFamily_iff.mp h𝒜).2 hS hC hdisj
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset
          (Finset.singleton_subset_iff.mpr (altSetA_mem_indepSetsOfCard 3)),
        card_indepSetsOfCard_coronaK1_pathGraph_self 3, Finset.card_singleton] at hc
      exact hc
    · have hsub : 𝒜 ⊆ ((pathGraph 3).coronaK1).indepSetsOfCard 3 \ {altSetC 3} :=
        fun S hS ↦ Finset.mem_sdiff.mpr ⟨h𝒜.1 hS, Finset.notMem_singleton.mpr fun h ↦ hC (h ▸ hS)⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset
          (Finset.singleton_subset_iff.mpr (altSetC_mem_indepSetsOfCard 3)),
        card_indepSetsOfCard_coronaK1_pathGraph_self 3, Finset.card_singleton] at hc
      exact hc

/-- **Pendant Path EKR Conjecture** (De Silva–Dionne–Dunkelberg–Harris, Section 4): for all
`1 ≤ r` and `2 * r ≤ n`, the pendant path graph `P_n^* = (pathGraph n).coronaK1` is `r`-EKR. -/
def PendantPathEKRConjecture : Prop :=
  ∀ n r : ℕ, 1 ≤ r → 2 * r ≤ n → ((pathGraph n).coronaK1).IsEKR r

/-- The Holroyd–Talbot conjecture implies `PendantPathEKRConjecture`. -/
theorem pendantPathEKRConjecture_of_holroydTalbot (hHT : HolroydTalbotConjecture) :
    PendantPathEKRConjecture := by
  intro n r hr h2r
  have h := (hHT.apply (pathGraph n).coronaK1).1 r hr
  rw [minMaximalIndepCard_coronaK1, Fintype.card_fin] at h
  exact h h2r

end NonNEKRPath

end Papers.arxiv_2106_09067

end
