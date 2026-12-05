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

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.ErdosKoRado
public import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Pendant Complete Graphs and the Erdős–Ko–Rado Property

Formalizes Sections 1 and 2 of De Silva, Dionne, Dunkelberg, and Harris, *Very well-covered graphs
with the Erdős–Ko–Rado property* (`arXiv:2106.09067`): classical Erdős–Ko–Rado on
`E_n = (⊥ : SimpleGraph (Fin n))` and the Erdős–Ko–Rado and strict Erdős–Ko–Rado theorems on
pendant complete graphs `K_n^* = (⊤ : SimpleGraph (Fin n)).coronaK1`.

## Main declarations

- `isEKR_bot_fin`, `isStrictlyEKR_bot_fin`: Erdős–Ko–Rado on `E_n`.
- `card_indepSetsOfCard_coronaK1_top`, `coronaK1TopInduceComplInrIso`,
  `card_indepStar_coronaK1_top_inr`: independent-set and star counts.
- `exists_intersectingIndepFamily_coronaK1_top_inter_not_subset_inl`: compression lemma.
- `isEKR_coronaK1_top`, `isStrictlyEKR_coronaK1_top`: EKR and strict EKR on `K_n^*`, with
  witness `pendantComplete_witness_five_two` on `K_5^*` at `r = 2`.

## Source correspondence

`Well_Covered_Graphs_with_the_EKR_Property.tex`:
- Classical EKR on `E_n` (Section 1, line 133): `not_isEKR_bot_fin_zero`, `isEKR_bot_fin`,
  `isEKR_bot_fin_of_one_le`, `isStrictlyEKR_bot_fin`.
- Independent-set count on `K_n^*` (Section 2, line 173): `card_indepSetsOfCard_coronaK1_top`,
  `card_indepSetsOfCard_coronaK1_top_ite`.
- `\label{cliqstars}` (lines 188–199): `not_card_indepStar_eq_card_indepSetsOfCard_at_zero`,
  `coronaK1TopInduceComplInrIso`, `card_indepStar_coronaK1_top_inr`,
  `card_indepStar_coronaK1_top_inr_eq_Z`.
- `\label{pendint}` (lines 203–256):
  `exists_intersectingIndepFamily_coronaK1_top_inter_not_subset_inl`.
- `\label{pkEKR}` (line 158; lines 288–327): `not_isEKR_coronaK1_top_zero_zero`,
  `isEKR_coronaK1_top`, `isEKR_coronaK1_top_of_one_le`, `isStrictlyEKR_coronaK1_top`,
  `pendantComplete_witness_five_two`.

## Formalization Notes

See `README.md#formalization-notes`: under `0 ∈ ℕ`, both non-strict `r`-EKR claims (line 133 on
`E_n` and `\label{pkEKR}` on `K_n^*`) fail at `(n = 0, r = 0)` on an empty vertex set; adding
`1 ≤ n` repairs both sharply, and `\label{cliqstars}` (line 190) requires `1 ≤ r` under `ℕ`
subtraction `r - 1` (or `indepSetsOfCardZ ((r : ℤ) - 1)` for all `r : ℕ`).
-/

@[expose] public section

namespace Papers.arxiv_2106_09067

open SimpleGraph

/-! ### 1. Classical Erdős–Ko–Rado on `E_n = (⊥ : SimpleGraph (Fin n))` -/

section EdgelessFin

/-- At `(n = 0, r = 0)`, `2 * 0 ≤ 0` holds, yet `(⊥ : SimpleGraph (Fin 0))` is not `0`-EKR because
`Fin 0` has no vertex to center a `0`-star. -/
theorem not_isEKR_bot_fin_zero : 2 * 0 ≤ 0 ∧ ¬ (⊥ : SimpleGraph (Fin 0)).IsEKR 0 :=
  ⟨le_rfl, not_isEKR_of_isEmpty ⊥ 0⟩

/-- For `1 ≤ n` and `2 * r ≤ n`, the edgeless graph `(⊥ : SimpleGraph (Fin n))` is `r`-EKR. -/
theorem isEKR_bot_fin {n r : ℕ} (hn : 1 ≤ n) (hr : 2 * r ≤ n) :
    (⊥ : SimpleGraph (Fin n)).IsEKR r := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact isEKR_bot (by simpa using hr)

/-- For `1 ≤ r` and `2 * r ≤ n`, the edgeless graph `(⊥ : SimpleGraph (Fin n))` is `r`-EKR. -/
theorem isEKR_bot_fin_of_one_le {n r : ℕ} (hr1 : 1 ≤ r) (hr : 2 * r ≤ n) :
    (⊥ : SimpleGraph (Fin n)).IsEKR r :=
  isEKR_bot_fin (by omega) hr

/-- For `2 * r < n`, the edgeless graph `(⊥ : SimpleGraph (Fin n))` is strictly `r`-EKR. -/
theorem isStrictlyEKR_bot_fin {n r : ℕ} (hr : 2 * r < n) :
    (⊥ : SimpleGraph (Fin n)).IsStrictlyEKR r :=
  isStrictlyEKR_bot (by simpa using hr)

end EdgelessFin

/-! ### 2. Independent Sets and Pendant Stars of `K_n^*` -/

section IndepSetsAndStarsCoronaK1Top

private lemma isIndepSet_coronaK1_top_iff {n : ℕ} {S : Finset (Fin n ⊕ Fin n)} :
    ((⊤ : SimpleGraph (Fin n)).coronaK1).IsIndepSet (S : Set (Fin n ⊕ Fin n)) ↔
      (∀ i j : Fin n, Sum.inl i ∈ S → Sum.inl j ∈ S → i = j) ∧
      (∀ i : Fin n, Sum.inl i ∈ S → Sum.inr i ∉ S) := by
  refine ⟨fun hS ↦ ⟨fun i j hi hj ↦ ?_, fun i hi hri ↦ hS hi hri Sum.inl_ne_inr (by simp)⟩,
    fun ⟨huniq, hpair⟩ u hu v hv hne ↦ ?_⟩
  · by_contra hne; exact hS hi hj (Sum.inl_injective.ne hne) (by simp [hne])
  · rw [Finset.mem_coe] at hu hv
    rcases u with i | i <;> rcases v with j | j
    · exact fun _ ↦ hne (congrArg Sum.inl (huniq i j hu hv))
    · simp only [coronaK1_adj_inl_inr]; rintro rfl; exact hpair i hu hv
    · simp only [coronaK1_adj_inr_inl]; rintro rfl; exact hpair i hv hu
    · exact not_coronaK1_adj_inr_inr _ i j

private lemma injOn_elim_of_isIndepSet_coronaK1 {V : Type*} {G : SimpleGraph V}
    {S : Finset (V ⊕ V)} (hS : G.coronaK1.IsIndepSet (S : Set (V ⊕ V))) :
    Set.InjOn (Sum.elim id id) (S : Set (V ⊕ V)) := by
  intro u hu v hv heq; rw [Finset.mem_coe] at hu hv
  rcases u with i | i <;> rcases v with j | j
  · exact congrArg Sum.inl heq
  · dsimp at heq; subst heq; exact (hS hu hv Sum.inl_ne_inr (by simp)).elim
  · dsimp at heq; subst heq; exact (hS hu hv Sum.inr_ne_inl (by simp)).elim
  · exact congrArg Sum.inr heq

private lemma card_le_of_isIndepSet_coronaK1_top {n : ℕ} {S : Finset (Fin n ⊕ Fin n)}
    (hS : ((⊤ : SimpleGraph (Fin n)).coronaK1).IsIndepSet (S : Set (Fin n ⊕ Fin n))) :
    S.card ≤ n := by
  calc S.card = (S.image (Sum.elim id id)).card :=
        (Finset.card_image_of_injOn (injOn_elim_of_isIndepSet_coronaK1 hS)).symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := Fintype.card_fin n

private def inrIndices {n : ℕ} (S : Finset (Fin n ⊕ Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun k : Fin n ↦ Sum.inr k ∈ S)

@[simp] private lemma mem_inrIndices {n : ℕ} {S : Finset (Fin n ⊕ Fin n)} {k : Fin n} :
    k ∈ inrIndices S ↔ Sum.inr k ∈ S := by simp [inrIndices]

@[simp] private lemma inrIndices_image_inr {n : ℕ} (T : Finset (Fin n)) :
    inrIndices (T.image Sum.inr) = T := by ext k; simp

private lemma image_inr_inrIndices_of_forall_inl_notMem {n : ℕ} {S : Finset (Fin n ⊕ Fin n)}
    (h : ∀ k : Fin n, Sum.inl k ∉ S) : (inrIndices S).image Sum.inr = S := by
  ext (k | k) <;> simp [h]

private def extBaseSet {n : ℕ} (R : Finset (Fin n)) (k : Fin n) : Finset (Fin n ⊕ Fin n) :=
  insert (.inl k) (R.image Sum.inr)

private def extBaseSuperset {n : ℕ} (ℛ : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n ⊕ Fin n)) :=
  ℛ.biUnion (fun R ↦ (Finset.univ \ R).image (extBaseSet R))

@[simp] private lemma inrIndices_extBaseSet {n : ℕ} (R : Finset (Fin n)) (k : Fin n) :
    inrIndices (extBaseSet R k) = R := by ext m; simp [extBaseSet]

private lemma eq_extBaseSet_inrIndices_of_isIndepSet {n : ℕ} {S : Finset (Fin n ⊕ Fin n)}
    (hS : ((⊤ : SimpleGraph (Fin n)).coronaK1).IsIndepSet (S : Set (Fin n ⊕ Fin n)))
    {i : Fin n} (hi : Sum.inl i ∈ S) :
    i ∉ inrIndices S ∧ S = extBaseSet (inrIndices S) i := by
  obtain ⟨huniq, hpair⟩ := isIndepSet_coronaK1_top_iff.mp hS
  refine ⟨by simp [hpair i hi], ?_⟩
  ext (k | k)
  · simp only [extBaseSet, Finset.mem_insert, Sum.inl.injEq, Finset.mem_image, reduceCtorEq,
      and_false, exists_false, or_false]
    exact ⟨fun hk ↦ huniq k i hk hi, fun h ↦ h ▸ hi⟩
  · simp [extBaseSet]

private lemma isNIndepSet_image_inr {n : ℕ} (T : Finset (Fin n)) :
    ((⊤ : SimpleGraph (Fin n)).coronaK1).IsNIndepSet T.card (T.image Sum.inr) := by
  rw [isNIndepSet_iff, isIndepSet_coronaK1_top_iff]
  exact ⟨⟨by simp, by simp⟩, Finset.card_image_of_injective T Sum.inr_injective⟩

private lemma isNIndepSet_extBaseSet {n : ℕ} {R : Finset (Fin n)} {k : Fin n} (hk : k ∉ R) :
    ((⊤ : SimpleGraph (Fin n)).coronaK1).IsNIndepSet (R.card + 1) (extBaseSet R k) := by
  rw [isNIndepSet_iff, isIndepSet_coronaK1_top_iff]
  refine ⟨⟨fun i j hi hj ↦ ?_, fun i hi ↦ ?_⟩, ?_⟩
  · simp only [extBaseSet, Finset.mem_insert, Sum.inl.injEq, Finset.mem_image, reduceCtorEq,
      and_false, exists_false, or_false] at hi hj
    exact hi.trans hj.symm
  · simp only [extBaseSet, Finset.mem_insert, Sum.inl.injEq, Finset.mem_image, reduceCtorEq,
      and_false, exists_false, or_false] at hi
    subst hi; simp [extBaseSet, hk]
  · rw [extBaseSet, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective R Sum.inr_injective]

private lemma card_extBaseSuperset {n r : ℕ} {ℛ : Finset (Finset (Fin n))}
    (hℛ_sz : (ℛ : Set (Finset (Fin n))).Sized (r - 1)) (hr : 1 ≤ r) (hrn : r ≤ n) :
    (extBaseSuperset ℛ).card = (n - r + 1) * ℛ.card := by
  rw [extBaseSuperset, Finset.card_biUnion]
  · have hfib : ∀ R ∈ ℛ, ((Finset.univ \ R).image (extBaseSet R)).card = n - r + 1 := fun R hR ↦ by
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, Fintype.card_fin,
          hℛ_sz hR]; omega
      · intro k₁ _ k₂ _ heq
        simpa [extBaseSet] using (heq ▸ Finset.mem_insert_self (Sum.inl k₁) _ :
          Sum.inl k₁ ∈ extBaseSet R k₂)
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro R₁ _ R₂ _ hne
    refine Finset.disjoint_left.mpr fun X hX₁ hX₂ ↦ hne ?_
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hX₁
    obtain ⟨k₂, _, heq⟩ := Finset.mem_image.mp hX₂
    simpa using (congrArg inrIndices heq).symm

private lemma choose_add_sub_mul_choose_pred (m s : ℕ) (hs : 1 ≤ s) (hsm : s ≤ m) :
    m.choose s + (m - s + 1) * m.choose (s - 1) = (s + 1) * m.choose s := by
  have h := Nat.choose_succ_right_eq m (s - 1)
  rw [Nat.sub_add_cancel hs, show m - (s - 1) = m - s + 1 by omega] at h
  have hmul : (m - s + 1) * m.choose (s - 1) = s * m.choose s := by
    rw [Nat.mul_comm, ← h, Nat.mul_comm]
  rw [hmul, ← one_add_mul s, add_comm 1 s]

/-- For all `n r : ℕ`, the pendant complete graph `(⊤ : SimpleGraph (Fin n)).coronaK1` has exactly
`(r + 1) * n.choose r` independent sets of cardinality `r`. -/
theorem card_indepSetsOfCard_coronaK1_top (n r : ℕ) :
    (((⊤ : SimpleGraph (Fin n)).coronaK1).indepSetsOfCard r).card = (r + 1) * n.choose r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · by_cases hrn : r ≤ n
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      set ℐ := ((⊤ : SimpleGraph (Fin n)).coronaK1).indepSetsOfCard r
      set ℐp := ℐ.filter (fun S ↦ ∀ i : Fin n, Sum.inl i ∉ S)
      set ℐx := ℐ.filter (fun S ↦ ¬ ∀ i : Fin n, Sum.inl i ∉ S)
      have hpart : ℐ.card = ℐp.card + ℐx.card :=
        (Finset.card_filter_add_card_filter_not (s := ℐ) (fun S ↦ ∀ i : Fin n, Sum.inl i ∉ S)).symm
      have hℐp : ℐp = ((Finset.univ : Finset (Fin n)).powersetCard r).image (·.image Sum.inr) := by
        ext S; simp only [ℐp, ℐ, Finset.mem_filter, mem_indepSetsOfCard_iff, Finset.mem_image,
          Finset.mem_powersetCard_univ]
        refine ⟨fun ⟨hS, hno⟩ ↦ ⟨inrIndices S, ?_, image_inr_inrIndices_of_forall_inl_notMem hno⟩,
          fun ⟨T, hT, hTS⟩ ↦ hTS ▸ ⟨hT ▸ isNIndepSet_image_inr T, by simp⟩⟩
        have hc := congrArg Finset.card (image_inr_inrIndices_of_forall_inl_notMem hno)
        rwa [Finset.card_image_of_injective _ Sum.inr_injective, hS.card_eq] at hc
      have hℐp_card : ℐp.card = n.choose r := by
        rw [hℐp, Finset.card_image_of_injective _
          (fun _ _ h ↦ by simpa using congrArg inrIndices h),
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hℐx : ℐx = extBaseSuperset ((Finset.univ : Finset (Fin n)).powersetCard (r - 1)) := by
        ext S; simp only [ℐx, ℐ, extBaseSuperset, Finset.mem_filter, mem_indepSetsOfCard_iff,
          not_forall, Decidable.not_not, Finset.mem_biUnion, Finset.mem_powersetCard_univ,
          Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hS, k, hk⟩ ↦ ?_, fun ⟨R, hR, k, hk, hRS⟩ ↦ ?_⟩
        · obtain ⟨hk_not, hS_eq⟩ := eq_extBaseSet_inrIndices_of_isIndepSet hS.isIndepSet hk
          have hc := hS.card_eq
          rw [hS_eq, extBaseSet, Finset.card_insert_of_notMem (by simp),
            Finset.card_image_of_injective _ Sum.inr_injective] at hc
          exact ⟨inrIndices S, by omega, k, hk_not, hS_eq.symm⟩
        · subst hRS; have hind := isNIndepSet_extBaseSet hk
          rw [hR, Nat.sub_add_cancel hr1] at hind; exact ⟨hind, k, Finset.mem_insert_self _ _⟩
      have hℐx_card : ℐx.card = (n - r + 1) * n.choose (r - 1) := by
        rw [hℐx, card_extBaseSuperset (fun _ hR ↦ (Finset.mem_powersetCard.mp hR).2) hr1 hrn,
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hpart, hℐp_card, hℐx_card, choose_add_sub_mul_choose_pred n r hr1 hrn]
    · have hemp : ((⊤ : SimpleGraph (Fin n)).coronaK1).indepSetsOfCard r = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun S hS ↦ hrn <|
          (mem_indepSetsOfCard_iff.mp hS).card_eq ▸
            card_le_of_isIndepSet_coronaK1_top (mem_indepSetsOfCard_iff.mp hS).isIndepSet
      rw [hemp, Finset.card_empty, Nat.choose_eq_zero_of_lt (not_le.mp hrn), mul_zero]

/-- Piecewise formulation of the `r`-independent set count of
`(⊤ : SimpleGraph (Fin n)).coronaK1` for all `n r : ℕ`. -/
theorem card_indepSetsOfCard_coronaK1_top_ite (n r : ℕ) :
    (((⊤ : SimpleGraph (Fin n)).coronaK1).indepSetsOfCard r).card =
      if r ≤ n then (r + 1) * n.choose r else 0 := by
  rw [card_indepSetsOfCard_coronaK1_top]; split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp h), mul_zero]

/-- Deleting the closed neighborhood `N[.inr i] = {.inl i, .inr i}` of a pendant vertex `.inr i`
in `(⊤ : SimpleGraph (Fin n)).coronaK1` yields a graph isomorphic to
`(⊤ : SimpleGraph (Fin (n - 1))).coronaK1`. -/
def coronaK1TopInduceComplInrIso {n : ℕ} (i : Fin n) :
    ((⊤ : SimpleGraph (Fin n)).coronaK1).induce
      (((⊤ : SimpleGraph (Fin n)).coronaK1).closedNeighborSet (.inr i))ᶜ ≃g
    (⊤ : SimpleGraph (Fin (n - 1))).coronaK1 :=
  match n, i with
  | 0, i => i.elim0
  | n + 1, i =>
    { toFun := fun
        | ⟨.inl a, hu⟩ => .inl ((finSuccAboveEquiv i).symm
            ⟨a, fun h ↦ hu (Or.inr (by simp [h]))⟩)
        | ⟨.inr a, hu⟩ => .inr ((finSuccAboveEquiv i).symm
            ⟨a, fun h ↦ hu (Or.inl (congrArg Sum.inr h))⟩)
      invFun := fun
        | .inl k => ⟨.inl (finSuccAboveEquiv i k).1, by simp [(finSuccAboveEquiv i k).2.symm]⟩
        | .inr k => ⟨.inr (finSuccAboveEquiv i k).1, by simp [(finSuccAboveEquiv i k).2]⟩
      left_inv := by rintro ⟨a | a, hu⟩ <;> simp
      right_inv := by rintro (k | k) <;> simp
      map_rel_iff' := by rintro ⟨a | a, h₁⟩ ⟨b | b, h₂⟩ <;> simp [Subtype.ext_iff] }

/-- At `(n = 1, r = 0)`, `0 ≤ 1` holds, yet `(((⊤ : SimpleGraph (Fin 1)).coronaK1).indepStar 0
(.inr 0)).card = 0`, whereas `(((⊤ : SimpleGraph (Fin (1 - 1))).coronaK1).indepSetsOfCard
(0 - 1)).card = 1`. -/
theorem not_card_indepStar_eq_card_indepSetsOfCard_at_zero :
    (((⊤ : SimpleGraph (Fin 1)).coronaK1).indepStar 0 (.inr 0)).card ≠
      (((⊤ : SimpleGraph (Fin (1 - 1))).coronaK1).indepSetsOfCard (0 - 1)).card := by
  simp

/-- For `i : Fin n` and `1 ≤ r`, the pendant `r`-star centered at `.inr i` in
`(⊤ : SimpleGraph (Fin n)).coronaK1` has cardinality equal to the count of `(r - 1)`-independent
sets in `(⊤ : SimpleGraph (Fin (n - 1))).coronaK1`, namely `r * (n - 1).choose (r - 1)`. -/
theorem card_indepStar_coronaK1_top_inr {n r : ℕ} (i : Fin n) (hr : 1 ≤ r) :
    (((⊤ : SimpleGraph (Fin n)).coronaK1).indepStar r (.inr i)).card =
      (((⊤ : SimpleGraph (Fin (n - 1))).coronaK1).indepSetsOfCard (r - 1)).card ∧
    (((⊤ : SimpleGraph (Fin (n - 1))).coronaK1).indepSetsOfCard (r - 1)).card =
      r * (n - 1).choose (r - 1) := by
  classical
  refine ⟨(card_indepStar_eq_card_indepSetsOfCard_induce_compl
    (⊤ : SimpleGraph (Fin n)).coronaK1 hr (Sum.inr i)).trans
    ((coronaK1TopInduceComplInrIso i).card_indepSetsOfCard (r - 1)), ?_⟩
  rw [card_indepSetsOfCard_coronaK1_top, Nat.sub_add_cancel hr]

/-- Totalized-subtraction-free `ℤ`-indexed pendant star deletion identity on
`(⊤ : SimpleGraph (Fin n)).coronaK1` valid for all `r : ℕ`. -/
theorem card_indepStar_coronaK1_top_inr_eq_Z {n : ℕ} (i : Fin n) (r : ℕ) :
    (((⊤ : SimpleGraph (Fin n)).coronaK1).indepStar r (.inr i)).card =
      (((⊤ : SimpleGraph (Fin (n - 1))).coronaK1).indepSetsOfCardZ ((r : ℤ) - 1)).card := by
  classical
  exact (card_indepStar_eq_card_indepSetsOfCardZ_induce_compl
    (⊤ : SimpleGraph (Fin n)).coronaK1 r (Sum.inr i)).trans
    ((coronaK1TopInduceComplInrIso i).card_indepSetsOfCardZ ((r : ℤ) - 1))

end IndepSetsAndStarsCoronaK1Top

/-! ### 3. Base-Clique Intersection Elimination via Iterated Compression -/

section CompressionCoronaK1Top

private def swapInlInr {n : ℕ} (i : Fin n) (A : Finset (Fin n ⊕ Fin n)) :
    Finset (Fin n ⊕ Fin n) := insert (.inr i) (A.erase (.inl i))

private def compressSet {n : ℕ} (i : Fin n) (ℱ : Finset (Finset (Fin n ⊕ Fin n)))
    (A : Finset (Fin n ⊕ Fin n)) : Finset (Fin n ⊕ Fin n) :=
  if ∃ C ∈ ℱ, A ∩ C = {.inl i} then swapInlInr i A else A

private def compressStep {n : ℕ} (i : Fin n) (ℱ : Finset (Finset (Fin n ⊕ Fin n))) :
    Finset (Finset (Fin n ⊕ Fin n)) := ℱ.image (compressSet i ℱ)

private lemma compressSet_of_exists {n : ℕ} {i : Fin n} {ℱ : Finset (Finset (Fin n ⊕ Fin n))}
    {A : Finset (Fin n ⊕ Fin n)} (h : ∃ C ∈ ℱ, A ∩ C = {.inl i}) :
    compressSet i ℱ A = swapInlInr i A := ite_eq_left h

private lemma compressSet_of_not_exists {n : ℕ} {i : Fin n} {ℱ : Finset (Finset (Fin n ⊕ Fin n))}
    {A : Finset (Fin n ⊕ Fin n)} (h : ¬ ∃ C ∈ ℱ, A ∩ C = {.inl i}) :
    compressSet i ℱ A = A := ite_eq_right h

private lemma inl_mem_of_inter_eq_singleton_inl {n : ℕ} {A C : Finset (Fin n ⊕ Fin n)}
    {i : Fin n} (h : A ∩ C = {.inl i}) : Sum.inl i ∈ A ∧ Sum.inl i ∈ C :=
  Finset.mem_inter.mp (h ▸ Finset.mem_singleton_self _)

private lemma swapInlInr_isNIndepSet_and_no_inl {n r : ℕ} {A : Finset (Fin n ⊕ Fin n)}
    (hA : ((⊤ : SimpleGraph (Fin n)).coronaK1).IsNIndepSet r A) {i : Fin n} (hi : Sum.inl i ∈ A) :
    ((⊤ : SimpleGraph (Fin n)).coronaK1).IsNIndepSet r (swapInlInr i A) ∧
      ∀ j : Fin n, Sum.inl j ∉ swapInlInr i A := by
  obtain ⟨huniq, hpair⟩ := isIndepSet_coronaK1_top_iff.mp hA.isIndepSet
  have hno_inl : ∀ j : Fin n, Sum.inl j ∉ swapInlInr i A := fun j hj ↦ by
    simp only [swapInlInr, Finset.mem_insert, reduceCtorEq, Finset.mem_erase, false_or] at hj
    exact hj.1 (congrArg Sum.inl (huniq j i hj.2 hi))
  refine ⟨?_, hno_inl⟩; rw [isNIndepSet_iff, isIndepSet_coronaK1_top_iff]
  refine ⟨⟨fun j _ hj _ ↦ (hno_inl j hj).elim, fun j hj ↦ (hno_inl j hj).elim⟩, ?_⟩
  have hnot : Sum.inr i ∉ A.erase (.inl i) := fun hm ↦ hpair i hi (Finset.mem_of_mem_erase hm)
  rw [swapInlInr, Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hi, hA.card_eq,
    Nat.sub_add_cancel (hA.card_eq ▸ Finset.card_pos.mpr ⟨.inl i, hi⟩)]

private lemma image_elim_swapInlInr {n : ℕ} {A : Finset (Fin n ⊕ Fin n)} {i : Fin n}
    (hi : Sum.inl i ∈ A) :
    (swapInlInr i A).image (Sum.elim id id) = A.image (Sum.elim id id) := by
  ext k; simp only [swapInlInr, Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
  refine ⟨?_, fun ⟨u, hu, huk⟩ ↦ ?_⟩
  · rintro ⟨u, rfl | ⟨_, hu⟩, rfl⟩
    · exact ⟨.inl i, hi, rfl⟩
    · exact ⟨u, hu, rfl⟩
  · by_cases hui : u = .inl i
    · subst hui; exact ⟨.inr i, Or.inl rfl, huk⟩
    · exact ⟨u, Or.inr ⟨hui, hu⟩, huk⟩

private lemma swapInlInr_inj_of_isIndepSet {n : ℕ} {A₁ A₂ : Finset (Fin n ⊕ Fin n)} {i : Fin n}
    (hA₁ : ((⊤ : SimpleGraph (Fin n)).coronaK1).IsIndepSet (A₁ : Set (Fin n ⊕ Fin n)))
    (hA₂ : ((⊤ : SimpleGraph (Fin n)).coronaK1).IsIndepSet (A₂ : Set (Fin n ⊕ Fin n)))
    (hi₁ : Sum.inl i ∈ A₁) (hi₂ : Sum.inl i ∈ A₂)
    (heq : swapInlInr i A₁ = swapInlInr i A₂) : A₁ = A₂ := by
  have hri₁ := (isIndepSet_coronaK1_top_iff.mp hA₁).2 i hi₁
  have hri₂ := (isIndepSet_coronaK1_top_iff.mp hA₂).2 i hi₂
  ext v; by_cases hvi : v = .inl i
  · subst hvi; exact iff_of_true hi₁ hi₂
  · by_cases hvri : v = .inr i
    · subst hvri; exact iff_of_false hri₁ hri₂
    · have hm : ∀ A, v ∈ swapInlInr i A ↔ v ∈ A := fun A ↦ by simp [swapInlInr, hvi, hvri]
      rw [← hm A₁, heq, hm A₂]

private lemma swapInlInr_ne_fixed_of_intersecting {n r : ℕ} {ℱ : Finset (Finset (Fin n ⊕ Fin n))}
    (hℱ : ((⊤ : SimpleGraph (Fin n)).coronaK1).IsIntersectingIndepFamily r ℱ)
    {i : Fin n} {A C D : Finset (Fin n ⊕ Fin n)}
    (hC : C ∈ ℱ) (hD : D ∈ ℱ) (hAD : A ∩ D = {.inl i}) : swapInlInr i A ≠ C := by
  intro heq
  have hriD : Sum.inr i ∉ D := (isIndepSet_coronaK1_top_iff.mp
    (mem_indepSetsOfCard_iff.mp (hℱ.1 hD)).isIndepSet).2 i (inl_mem_of_inter_eq_singleton_inl hAD).2
  obtain ⟨w, hwC, hwD⟩ := Finset.not_disjoint_iff.mp ((isIntersectingIndepFamily_iff.mp hℱ).2 hC hD)
  rw [← heq] at hwC; simp only [swapInlInr, Finset.mem_insert, Finset.mem_erase] at hwC
  exact hwC.elim (fun h ↦ hriD (h ▸ hwD)) fun ⟨hwne, hwA⟩ ↦
    hwne (Finset.mem_singleton.mp (hAD ▸ Finset.mem_inter.mpr ⟨hwA, hwD⟩))

private lemma not_disjoint_swapInlInr_of_inter_ne {n : ℕ} {A₁ A₂ : Finset (Fin n ⊕ Fin n)}
    {i : Fin n} (hint : ¬ Disjoint A₁ A₂) (hne : A₁ ∩ A₂ ≠ {.inl i}) :
    ¬ Disjoint (swapInlInr i A₁) A₂ := by
  obtain ⟨v, hv⟩ := Finset.not_disjoint_iff.mp hint
  have hex : ∃ w ∈ A₁ ∩ A₂, w ≠ .inl i := by
    by_contra! hall; exact hne (Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hall v (Finset.mem_inter.mpr hv) ▸ Finset.mem_inter.mpr hv, hall⟩)
  obtain ⟨w, hw, hwne⟩ := hex
  exact Finset.not_disjoint_iff.mpr ⟨w,
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwne, (Finset.mem_inter.mp hw).1⟩),
    (Finset.mem_inter.mp hw).2⟩

private lemma compressStep_props {n r : ℕ} {ℱ : Finset (Finset (Fin n ⊕ Fin n))}
    (hℱ : ((⊤ : SimpleGraph (Fin n)).coronaK1).IsIntersectingIndepFamily r ℱ) (i : Fin n) :
    ((⊤ : SimpleGraph (Fin n)).coronaK1).IsIntersectingIndepFamily r (compressStep i ℱ) ∧
    (compressStep i ℱ).card = ℱ.card ∧
    (∀ B ∈ compressStep i ℱ, ∀ j : Fin n, Sum.inl j ∈ B → B ∈ ℱ ∧ compressSet i ℱ B = B) ∧
    (∀ B₁ ∈ compressStep i ℱ, ∀ B₂ ∈ compressStep i ℱ, B₁ ∩ B₂ ≠ {.inl i}) := by
  have hsub : compressStep i ℱ ⊆ ((⊤ : SimpleGraph (Fin n)).coronaK1).indepSetsOfCard r := by
    intro B hB; obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    by_cases hcond : ∃ C ∈ ℱ, A ∩ C = {.inl i}
    · rw [compressSet_of_exists hcond, mem_indepSetsOfCard_iff]; obtain ⟨C, _, hAC⟩ := hcond
      exact (swapInlInr_isNIndepSet_and_no_inl (mem_indepSetsOfCard_iff.mp (hℱ.1 hA))
        (inl_mem_of_inter_eq_singleton_inl hAC).1).1
    · rw [compressSet_of_not_exists hcond]; exact hℱ.1 hA
  have hint_pair : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ,
      ¬ Disjoint (compressSet i ℱ A₁) (compressSet i ℱ A₂) := by
    intro A₁ hA₁ A₂ hA₂; have hℱ_int := (isIntersectingIndepFamily_iff.mp hℱ).2
    by_cases h₁ : ∃ C ∈ ℱ, A₁ ∩ C = {.inl i} <;> by_cases h₂ : ∃ C ∈ ℱ, A₂ ∩ C = {.inl i}
    · rw [compressSet_of_exists h₁, compressSet_of_exists h₂]
      exact Finset.not_disjoint_iff.mpr ⟨.inr i, Finset.mem_insert_self _ _,
        Finset.mem_insert_self _ _⟩
    · rw [compressSet_of_exists h₁, compressSet_of_not_exists h₂]
      exact not_disjoint_swapInlInr_of_inter_ne (hℱ_int hA₁ hA₂)
        (fun heq ↦ h₂ ⟨A₁, hA₁, (Finset.inter_comm A₂ A₁).trans heq⟩)
    · rw [compressSet_of_not_exists h₁, compressSet_of_exists h₂, disjoint_comm]
      exact not_disjoint_swapInlInr_of_inter_ne (hℱ_int hA₂ hA₁)
        (fun heq ↦ h₁ ⟨A₂, hA₂, (Finset.inter_comm A₁ A₂).trans heq⟩)
    · rw [compressSet_of_not_exists h₁, compressSet_of_not_exists h₂]; exact hℱ_int hA₁ hA₂
  have hinj : Set.InjOn (compressSet i ℱ) (ℱ : Set (Finset (Fin n ⊕ Fin n))) := by
    intro A₁ hA₁ A₂ hA₂ heq; rw [Finset.mem_coe] at hA₁ hA₂
    by_cases h₁ : ∃ C ∈ ℱ, A₁ ∩ C = {.inl i} <;> by_cases h₂ : ∃ C ∈ ℱ, A₂ ∩ C = {.inl i}
    · rw [compressSet_of_exists h₁, compressSet_of_exists h₂] at heq
      obtain ⟨C₁, _, hAC₁⟩ := h₁; obtain ⟨C₂, _, hAC₂⟩ := h₂
      exact swapInlInr_inj_of_isIndepSet (mem_indepSetsOfCard_iff.mp (hℱ.1 hA₁)).isIndepSet
        (mem_indepSetsOfCard_iff.mp (hℱ.1 hA₂)).isIndepSet
        (inl_mem_of_inter_eq_singleton_inl hAC₁).1 (inl_mem_of_inter_eq_singleton_inl hAC₂).1 heq
    · rw [compressSet_of_exists h₁, compressSet_of_not_exists h₂] at heq; obtain ⟨D, hD, hAD⟩ := h₁
      exact (swapInlInr_ne_fixed_of_intersecting hℱ hA₂ hD hAD heq).elim
    · rw [compressSet_of_not_exists h₁, compressSet_of_exists h₂] at heq; obtain ⟨D, hD, hAD⟩ := h₂
      exact (swapInlInr_ne_fixed_of_intersecting hℱ hA₁ hD hAD heq.symm).elim
    · rwa [compressSet_of_not_exists h₁, compressSet_of_not_exists h₂] at heq
  have hinl_back : ∀ B ∈ compressStep i ℱ, ∀ j : Fin n,
      Sum.inl j ∈ B → B ∈ ℱ ∧ compressSet i ℱ B = B := by
    intro B hB j hjB; obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    by_cases hcond : ∃ C ∈ ℱ, A ∩ C = {.inl i}
    · rw [compressSet_of_exists hcond] at hjB; obtain ⟨C, _, hAC⟩ := hcond
      exact ((swapInlInr_isNIndepSet_and_no_inl (mem_indepSetsOfCard_iff.mp (hℱ.1 hA))
        (inl_mem_of_inter_eq_singleton_inl hAC).1).2 j hjB).elim
    · have hfix := compressSet_of_not_exists hcond; rw [hfix]; exact ⟨hA, hfix⟩
  refine ⟨isIntersectingIndepFamily_iff.mpr ⟨hsub, fun B₁ hB₁ B₂ hB₂ ↦ ?_⟩,
    Finset.card_image_of_injOn hinj, hinl_back, fun B₁ hB₁ B₂ hB₂ heq ↦ ?_⟩
  · obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hB₂; exact hint_pair A₁ hA₁ A₂ hA₂
  · obtain ⟨hi₁, hi₂⟩ := inl_mem_of_inter_eq_singleton_inl heq
    obtain ⟨_, hfix₁⟩ := hinl_back B₁ hB₁ i hi₁
    rw [compressSet_of_exists ⟨B₂, (hinl_back B₂ hB₂ i hi₂).1, heq⟩] at hfix₁
    rw [← hfix₁] at hi₁; simp [swapInlInr] at hi₁

private def compressIter {n : ℕ} :
    (m : ℕ) → m ≤ n → Finset (Finset (Fin n ⊕ Fin n)) → Finset (Finset (Fin n ⊕ Fin n))
  | 0, _, 𝒜 => 𝒜
  | m + 1, hm, 𝒜 => compressStep ⟨m, hm⟩ (compressIter m (Nat.le_of_succ_le hm) 𝒜)

private def compressFamily {n : ℕ} (𝒜 : Finset (Finset (Fin n ⊕ Fin n))) :
    Finset (Finset (Fin n ⊕ Fin n)) := compressIter n le_rfl 𝒜

private lemma compressIter_props {n r : ℕ} {𝒜 : Finset (Finset (Fin n ⊕ Fin n))}
    (h𝒜 : ((⊤ : SimpleGraph (Fin n)).coronaK1).IsIntersectingIndepFamily r 𝒜) :
    ∀ (m : ℕ) (hm : m ≤ n),
      ((⊤ : SimpleGraph (Fin n)).coronaK1).IsIntersectingIndepFamily r (compressIter m hm 𝒜) ∧
      (compressIter m hm 𝒜).card = 𝒜.card ∧
      (∀ B ∈ compressIter m hm 𝒜, ∀ j : Fin n, Sum.inl j ∈ B → B ∈ 𝒜) ∧
      (∀ (k : ℕ) (hk : k < m), ∀ B₁ ∈ compressIter m hm 𝒜, ∀ B₂ ∈ compressIter m hm 𝒜,
        B₁ ∩ B₂ ≠ {.inl ⟨k, by omega⟩}) ∧
      (∀ B ∈ compressIter m hm 𝒜, B ∈ 𝒜 ∨ ((∀ j : Fin n, Sum.inl j ∉ B) ∧
        ∃ (k : ℕ) (hk : k < m), ∃ A ∈ 𝒜, Sum.inl ⟨k, by omega⟩ ∈ A ∧
          B = swapInlInr ⟨k, by omega⟩ A ∧
          compressSet ⟨k, by omega⟩ (compressIter k (by omega) 𝒜) A = B))
  | 0, _ => ⟨h𝒜, rfl, fun _ hB _ _ ↦ hB, fun _ hk ↦ by omega, fun _ hB ↦ Or.inl hB⟩
  | m + 1, hm => by
    have hm' : m ≤ n := Nat.le_of_succ_le hm
    obtain ⟨hℱ, hcard, hinl𝒜, hprev, hpre⟩ := compressIter_props h𝒜 m hm'
    obtain ⟨hℱ', hcard', hinl_step, hcur⟩ := compressStep_props hℱ ⟨m, hm⟩
    refine ⟨hℱ', hcard'.trans hcard,
      fun B hB j hjB ↦ hinl𝒜 B (hinl_step B hB j hjB).1 j hjB, ?_, ?_⟩
    · intro k hk B₁ hB₁ B₂ hB₂; rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
      · exact hcur B₁ hB₁ B₂ hB₂
      · intro heq; obtain ⟨hi₁, hi₂⟩ := inl_mem_of_inter_eq_singleton_inl heq
        exact hprev k hlt B₁ (hinl_step B₁ hB₁ _ hi₁).1 B₂ (hinl_step B₂ hB₂ _ hi₂).1 heq
    · intro B hB; obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
      by_cases hcond : ∃ C ∈ compressIter m hm' 𝒜, A ∩ C = {.inl ⟨m, hm⟩}
      · have hcs := compressSet_of_exists hcond; obtain ⟨C, _, hAC⟩ := hcond
        have hiA := (inl_mem_of_inter_eq_singleton_inl hAC).1
        rw [hcs]; exact Or.inr ⟨(swapInlInr_isNIndepSet_and_no_inl
          (mem_indepSetsOfCard_iff.mp (hℱ.1 hA)) hiA).2, m, Nat.lt_succ_self m, A,
          hinl𝒜 A hA ⟨m, hm⟩ hiA, hiA, rfl, hcs⟩
      · have hcs := compressSet_of_not_exists hcond; rw [hcs]
        exact (hpre A hA).imp id fun ⟨hno, k, hk, A₀, hA₀, hi₀, hB₀, hcs₀⟩ ↦
          ⟨hno, k, Nat.lt_succ_of_lt hk, A₀, hA₀, hi₀, hB₀, hcs₀⟩

private lemma mem_compressIter_and_fixed_of_inl_mem {n r : ℕ} {𝒜 : Finset (Finset (Fin n ⊕ Fin n))}
    (h𝒜 : ((⊤ : SimpleGraph (Fin n)).coronaK1).IsIntersectingIndepFamily r 𝒜) :
    ∀ (m : ℕ) (hm : m ≤ n) {B : Finset (Fin n ⊕ Fin n)} {j : Fin n},
      B ∈ compressIter m hm 𝒜 → Sum.inl j ∈ B → ∀ (k : ℕ) (hk : k < m),
        B ∈ compressIter k (by omega) 𝒜 ∧
          compressSet ⟨k, by omega⟩ (compressIter k (by omega) 𝒜) B = B
  | 0, _, _, _, _, _, _, hk => by omega
  | m + 1, hm, B, j, hB, hjB, k, hk => by
    have hm' : m ≤ n := Nat.le_of_succ_le hm
    obtain ⟨hBm, hfixm⟩ := (compressStep_props (compressIter_props h𝒜 m hm').1 ⟨m, hm⟩).2.2.1
      B hB j hjB
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
    · exact ⟨hBm, hfixm⟩
    · exact mem_compressIter_and_fixed_of_inl_mem h𝒜 m hm' hBm hjB k hlt

private lemma inter_not_subset_inl_of_compressFamily {n r : ℕ} {𝒜 : Finset (Finset (Fin n ⊕ Fin n))}
    (h𝒜 : ((⊤ : SimpleGraph (Fin n)).coronaK1).IsIntersectingIndepFamily r 𝒜) :
    ∀ B₁ ∈ compressFamily 𝒜, ∀ B₂ ∈ compressFamily 𝒜,
      ¬ ((B₁ ∩ B₂ : Finset (Fin n ⊕ Fin n)) : Set (Fin n ⊕ Fin n)) ⊆ Set.range Sum.inl := by
  obtain ⟨hℬ, _, _, hne_inl, _⟩ := compressIter_props h𝒜 n le_rfl; intro B₁ hB₁ B₂ hB₂ hsub
  obtain ⟨u, hu⟩ := Finset.not_disjoint_iff.mp ((isIntersectingIndepFamily_iff.mp hℬ).2 hB₁ hB₂)
  obtain ⟨i, rfl⟩ := hsub (Finset.mem_coe.mpr (Finset.mem_inter.mpr hu))
  refine hne_inl i.val i.isLt B₁ hB₁ B₂ hB₂
    (Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_inter.mpr hu, fun v hv ↦ ?_⟩)
  obtain ⟨j, rfl⟩ := hsub (Finset.mem_coe.mpr hv)
  exact congrArg Sum.inl ((isIndepSet_coronaK1_top_iff.mp
    (mem_indepSetsOfCard_iff.mp (hℬ.1 hB₁)).isIndepSet).1 j i (Finset.mem_inter.mp hv).1 hu.1)

/-- Every intersecting independent `r`-family `𝒜` of `(⊤ : SimpleGraph (Fin n)).coronaK1` admits an
equicardinal intersecting independent `r`-family `ℬ` such that no pairwise intersection `B₁ ∩ B₂`
(`B₁, B₂ ∈ ℬ`) is contained in the base clique `Set.range Sum.inl`. -/
theorem exists_intersectingIndepFamily_coronaK1_top_inter_not_subset_inl {n r : ℕ}
    {𝒜 : Finset (Finset (Fin n ⊕ Fin n))}
    (h𝒜 : ((⊤ : SimpleGraph (Fin n)).coronaK1).IsIntersectingIndepFamily r 𝒜) :
    ∃ ℬ : Finset (Finset (Fin n ⊕ Fin n)),
      ((⊤ : SimpleGraph (Fin n)).coronaK1).IsIntersectingIndepFamily r ℬ ∧ 𝒜.card = ℬ.card ∧
      ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ,
        ¬ ((B₁ ∩ B₂ : Finset (Fin n ⊕ Fin n)) : Set (Fin n ⊕ Fin n)) ⊆ Set.range Sum.inl := by
  obtain ⟨hℬ, hcard, _, _, _⟩ := compressIter_props h𝒜 n le_rfl
  exact ⟨compressFamily 𝒜, hℬ, hcard.symm, inter_not_subset_inl_of_compressFamily h𝒜⟩

end CompressionCoronaK1Top

/-! ### 4. Main Erdős–Ko–Rado and Strict Erdős–Ko–Rado Theorems on `K_n^*` -/

section MainTheoremCoronaK1Top

/-- At `(n = 0, r = 0)`, `2 * 0 ≤ 0` holds, yet `((⊤ : SimpleGraph (Fin 0)).coronaK1)` is not
`0`-EKR because its vertex set `Fin 0 ⊕ Fin 0` is empty. -/
theorem not_isEKR_coronaK1_top_zero_zero :
    2 * 0 ≤ 0 ∧ ¬ ((⊤ : SimpleGraph (Fin 0)).coronaK1).IsEKR 0 :=
  ⟨le_rfl, not_isEKR_of_isEmpty _ 0⟩

private def pendOnlySubfamily {n : ℕ} (ℬ : Finset (Finset (Fin n ⊕ Fin n))) :
    Finset (Finset (Fin n)) := (ℬ.filter (fun B ↦ ∀ k : Fin n, Sum.inl k ∉ B)).image inrIndices

private def hasBaseSubfamily {n : ℕ} (ℬ : Finset (Finset (Fin n ⊕ Fin n))) :
    Finset (Finset (Fin n ⊕ Fin n)) := ℬ.filter (fun B ↦ ¬ ∀ k : Fin n, Sum.inl k ∉ B)

private lemma card_le_choose_pred_of_bot_intersecting {n s : ℕ} (hs1 : 1 ≤ s) (hs : 2 * s ≤ n)
    {𝒞 : Finset (Finset (Fin n))} (h𝒞 : (⊥ : SimpleGraph (Fin n)).IsIntersectingIndepFamily s 𝒞) :
    𝒞.card ≤ (n - 1).choose (s - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨v, hv⟩ := isEKR_bot (V := Fin n) (by simpa using hs)
  refine (hv 𝒞 h𝒞).trans_eq ?_
  have hstar : (⊥ : SimpleGraph (Fin n)).indepStar s v =
      ((Finset.univ.erase v).powersetCard (s - 1)).image (insert v) := by
    ext S
    simp only [mem_indepStar_iff, isNIndepSet_iff, Finset.mem_image, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨_, hcard⟩, hvS⟩
      exact ⟨S.erase v, ⟨Finset.erase_subset_erase v (Finset.subset_univ S),
        by rw [Finset.card_erase_of_mem hvS, hcard]⟩, Finset.insert_erase hvS⟩
    · rintro ⟨T, ⟨hT, hTcard⟩, rfl⟩
      have hvT : v ∉ T := fun hm ↦ (Finset.mem_erase.mp (hT hm)).1 rfl
      exact ⟨⟨fun _ _ _ _ _ ↦ not_false,
        by rw [Finset.card_insert_of_notMem hvT, hTcard, Nat.sub_add_cancel hs1]⟩,
        Finset.mem_insert_self v T⟩
  rw [hstar, Finset.card_image_of_injOn, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  intro T₁ hT₁ T₂ hT₂ heq
  have hv₁ : v ∉ T₁ := fun hm ↦
    (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT₁)).1 hm)).1 rfl
  have hv₂ : v ∉ T₂ := fun hm ↦
    (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT₂)).1 hm)).1 rfl
  have h := congrArg (Finset.erase · v) heq
  simpa [Finset.erase_insert hv₁, Finset.erase_insert hv₂] using h

private lemma partition_compressed_family {n r : ℕ} (hr : 2 ≤ r) (h2r : 2 * r ≤ n)
    {ℬ : Finset (Finset (Fin n ⊕ Fin n))}
    (hℬ : ((⊤ : SimpleGraph (Fin n)).coronaK1).IsIntersectingIndepFamily r ℬ)
    (hno_inl : ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ,
      ¬ ((B₁ ∩ B₂ : Finset (Fin n ⊕ Fin n)) : Set (Fin n ⊕ Fin n)) ⊆ Set.range Sum.inl) :
    ℬ.card = (pendOnlySubfamily ℬ).card + (hasBaseSubfamily ℬ).card ∧
    (⊥ : SimpleGraph (Fin n)).IsIntersectingIndepFamily r (pendOnlySubfamily ℬ) ∧
    (pendOnlySubfamily ℬ).card ≤ (n - 1).choose (r - 1) ∧
    (⊥ : SimpleGraph (Fin n)).IsIntersectingIndepFamily (r - 1)
      ((hasBaseSubfamily ℬ).image inrIndices) ∧
    ((hasBaseSubfamily ℬ).image inrIndices).card ≤ (n - 1).choose (r - 2) ∧
    hasBaseSubfamily ℬ ⊆ extBaseSuperset ((hasBaseSubfamily ℬ).image inrIndices) ∧
    (hasBaseSubfamily ℬ).card ≤ (n - r + 1) * ((hasBaseSubfamily ℬ).image inrIndices).card := by
  set Bp := ℬ.filter (fun B ↦ ∀ k : Fin n, Sum.inl k ∉ B)
  have hpart : ℬ.card = Bp.card + (hasBaseSubfamily ℬ).card :=
    (Finset.card_filter_add_card_filter_not (s := ℬ) (fun B ↦ ∀ k : Fin n, Sum.inl k ∉ B)).symm
  have hBp_card : Bp.card = (pendOnlySubfamily ℬ).card := by
    symm; refine Finset.card_image_of_injOn fun B₁ hB₁ B₂ hB₂ heq ↦ ?_
    rw [Finset.mem_coe, Finset.mem_filter] at hB₁ hB₂
    rw [← image_inr_inrIndices_of_forall_inl_notMem hB₁.2, heq,
      image_inr_inrIndices_of_forall_inl_notMem hB₂.2]
  have hSp_int : (⊥ : SimpleGraph (Fin n)).IsIntersectingIndepFamily r (pendOnlySubfamily ℬ) := by
    rw [isIntersectingIndepFamily_iff, indepSetsOfCard_bot]
    refine ⟨fun I hI ↦ ?_, fun I₁ hI₁ I₂ hI₂ ↦ ?_⟩
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hI
      obtain ⟨hBℬ, hBno⟩ := Finset.mem_filter.mp hB
      have hc := congrArg Finset.card (image_inr_inrIndices_of_forall_inl_notMem hBno)
      rw [Finset.card_image_of_injective _ Sum.inr_injective, hℬ.sized hBℬ] at hc
      exact Finset.mem_powersetCard_univ.mpr hc
    · obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hI₁
      obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hI₂
      obtain ⟨hB₁ℬ, hB₁no⟩ := Finset.mem_filter.mp hB₁
      obtain ⟨u, hu₁, hu₂⟩ := Finset.not_disjoint_iff.mp
        ((isIntersectingIndepFamily_iff.mp hℬ).2 hB₁ℬ (Finset.mem_filter.mp hB₂).1)
      rcases u with k | k
      · exact (hB₁no k hu₁).elim
      · exact Finset.not_disjoint_iff.mpr ⟨k, by simp [hu₁], by simp [hu₂]⟩
  set ℛ := (hasBaseSubfamily ℬ).image inrIndices
  have hℛ_int : (⊥ : SimpleGraph (Fin n)).IsIntersectingIndepFamily (r - 1) ℛ := by
    rw [isIntersectingIndepFamily_iff, indepSetsOfCard_bot]
    refine ⟨fun R hR ↦ ?_, fun R₁ hR₁ R₂ hR₂ ↦ ?_⟩
    · obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hR
      obtain ⟨hXℬ, hXex⟩ := Finset.mem_filter.mp hX; push Not at hXex; obtain ⟨k, hkX⟩ := hXex
      obtain ⟨_, hX_eq⟩ := eq_extBaseSet_inrIndices_of_isIndepSet
        (mem_indepSetsOfCard_iff.mp (hℬ.1 hXℬ)).isIndepSet hkX
      have hc := hℬ.sized hXℬ
      rw [hX_eq, extBaseSet, Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ Sum.inr_injective] at hc
      exact Finset.mem_powersetCard_univ.mpr (by omega)
    · obtain ⟨X₁, hX₁, rfl⟩ := Finset.mem_image.mp hR₁
      obtain ⟨X₂, hX₂, rfl⟩ := Finset.mem_image.mp hR₂
      obtain ⟨u, hu_mem, hu_not_inl⟩ := Set.not_subset.mp
        (hno_inl X₁ (Finset.mem_filter.mp hX₁).1 X₂ (Finset.mem_filter.mp hX₂).1)
      obtain ⟨hu₁, hu₂⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hu_mem)
      rcases u with k | k
      · exact (hu_not_inl ⟨k, rfl⟩).elim
      · exact Finset.not_disjoint_iff.mpr ⟨k, by simp [hu₁], by simp [hu₂]⟩
  have hℛ_le : ℛ.card ≤ (n - 1).choose (r - 2) := by
    simpa [show r - 1 - 1 = r - 2 by omega] using
      card_le_choose_pred_of_bot_intersecting (by omega) (by omega) hℛ_int
  have hBx_sub : hasBaseSubfamily ℬ ⊆ extBaseSuperset ℛ := fun X hX ↦ by
    obtain ⟨hXℬ, hXex⟩ := Finset.mem_filter.mp hX; push Not at hXex; obtain ⟨k, hkX⟩ := hXex
    obtain ⟨hk_not, hX_eq⟩ := eq_extBaseSet_inrIndices_of_isIndepSet
      (mem_indepSetsOfCard_iff.mp (hℬ.1 hXℬ)).isIndepSet hkX
    exact Finset.mem_biUnion.mpr ⟨inrIndices X, Finset.mem_image_of_mem _ hX,
      Finset.mem_image.mpr ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk_not⟩, hX_eq.symm⟩⟩
  exact ⟨hpart.trans (congrArg (· + (hasBaseSubfamily ℬ).card) hBp_card), hSp_int,
    card_le_choose_pred_of_bot_intersecting (by omega) h2r hSp_int, hℛ_int, hℛ_le, hBx_sub,
    (Finset.card_le_card hBx_sub).trans_eq
      (card_extBaseSuperset hℛ_int.sized (by omega) (by omega))⟩

private lemma choose_pred_add_sub_mul_choose_sub_two (n r : ℕ) (hr : 2 ≤ r) (hrn : r ≤ n) :
    (n - 1).choose (r - 1) + (n - r + 1) * (n - 1).choose (r - 2) =
      r * (n - 1).choose (r - 1) := by
  have h := choose_add_sub_mul_choose_pred (n - 1) (r - 1) (by omega) (by omega)
  rwa [show n - 1 - (r - 1) + 1 = n - r + 1 by omega, show r - 1 - 1 = r - 2 by omega,
    show r - 1 + 1 = r by omega] at h

private lemma card_le_star_of_isIntersectingIndepFamily_coronaK1_top {n r : ℕ}
    (hr : 2 ≤ r) (h2r : 2 * r ≤ n) {𝒜 : Finset (Finset (Fin n ⊕ Fin n))}
    (h𝒜 : ((⊤ : SimpleGraph (Fin n)).coronaK1).IsIntersectingIndepFamily r 𝒜) :
    𝒜.card ≤ r * (n - 1).choose (r - 1) := by
  obtain ⟨ℬ, hℬ, hcard, hno_inl⟩ :=
    exists_intersectingIndepFamily_coronaK1_top_inter_not_subset_inl h𝒜
  obtain ⟨hpart, _, hSp_le, _, hℛ_le, _, hBx_le⟩ := partition_compressed_family hr h2r hℬ hno_inl
  have := Nat.mul_le_mul_left (n - r + 1) hℛ_le
  have := choose_pred_add_sub_mul_choose_sub_two n r hr (by omega); omega

/-- For `1 ≤ n` and `2 * r ≤ n`, the pendant complete graph
`(⊤ : SimpleGraph (Fin n)).coronaK1` is `r`-EKR. -/
theorem isEKR_coronaK1_top {n r : ℕ} (hn : 1 ≤ n) (hr : 2 * r ≤ n) :
    ((⊤ : SimpleGraph (Fin n)).coronaK1).IsEKR r := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨.inr ⟨0, hn⟩⟩
  rcases r with _ | _ | r'
  · exact isEKR_zero _
  · exact isEKR_one _
  · refine ⟨.inr ⟨0, hn⟩, fun 𝒜 h𝒜 ↦ ?_⟩
    have hst := card_indepStar_coronaK1_top_inr (r := r' + 2) ⟨0, hn⟩ (by omega)
    rw [hst.1, hst.2]; exact card_le_star_of_isIntersectingIndepFamily_coronaK1_top (by omega) hr h𝒜

/-- For `1 ≤ r` and `2 * r ≤ n`, the pendant complete graph
`(⊤ : SimpleGraph (Fin n)).coronaK1` is `r`-EKR. -/
theorem isEKR_coronaK1_top_of_one_le {n r : ℕ} (hr1 : 1 ≤ r) (hr : 2 * r ≤ n) :
    ((⊤ : SimpleGraph (Fin n)).coronaK1).IsEKR r := isEKR_coronaK1_top (by omega) hr

private noncomputable def starFamily {n : ℕ} (i : Fin n) (r : ℕ) : Finset (Finset (Fin n)) :=
  (⊥ : SimpleGraph (Fin n)).indepStar r i

private lemma mem_starFamily {n : ℕ} {i : Fin n} {r : ℕ} {S : Finset (Fin n)} :
    S ∈ starFamily i r ↔ S.card = r ∧ i ∈ S := by
  simp [starFamily]

private lemma exists_extBaseSet_starFamily_subset {n r : ℕ} (hr2 : 2 ≤ r) {j : Fin n}
    {U : Finset (Fin n)} (hjU : j ∉ U) (hU : r - 1 ≤ U.card) :
    ∃ R ∈ starFamily j (r - 1), ∃ k₀ ∉ R,
      k₀ ∈ U ∧ ∀ u ∈ extBaseSet R k₀, Sum.elim id id u = j ∨ Sum.elim id id u ∈ U := by
  obtain ⟨K, hK_sub, hK_card⟩ := Finset.exists_subset_card_eq hU
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
  have hjK : j ∉ K := fun hm ↦ hjU (hK_sub hm)
  set R := insert j (K.erase k₀)
  refine ⟨R, mem_starFamily.mpr ⟨?_, Finset.mem_insert_self _ _⟩, k₀, ?_, hK_sub hk₀, ?_⟩
  · rw [Finset.card_insert_of_notMem (fun hm ↦ hjK (Finset.mem_of_mem_erase hm)),
      Finset.card_erase_of_mem hk₀, hK_card]; omega
  · simp only [R, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
    exact ⟨fun hkj ↦ hjK (hkj ▸ hk₀), fun h ↦ absurd rfl h⟩
  · intro u hu
    simp only [extBaseSet, R, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hu
    rcases hu with rfl | ⟨y, rfl | ⟨_, hy⟩, rfl⟩
    · exact Or.inr (hK_sub hk₀)
    · exact Or.inl rfl
    · exact Or.inr (hK_sub hy)

private lemma eq_center_of_compressed_stars {n r : ℕ} (hr2 : 2 ≤ r) (hr : 2 * r < n)
    {𝒜 : Finset (Finset (Fin n ⊕ Fin n))}
    (h𝒜 : ((⊤ : SimpleGraph (Fin n)).coronaK1).IsIntersectingIndepFamily r 𝒜) {i j : Fin n}
    (hi_mem : ∀ I ∈ starFamily i r, I.image Sum.inr ∈ compressFamily 𝒜)
    (hj_mem : ∀ R ∈ starFamily j (r - 1), ∀ k ∉ R, extBaseSet R k ∈ 𝒜) : i = j := by
  by_contra hne
  have hu1 : (Finset.univ \ ({i, j} : Finset (Fin n))).card = n - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hne]
  obtain ⟨I', hI'_sub, hI'_card⟩ := Finset.exists_subset_card_eq
    (by rw [hu1]; omega : r - 1 ≤ (Finset.univ \ ({i, j} : Finset (Fin n))).card)
  set U := (Finset.univ \ ({i, j} : Finset (Fin n))) \ I'
  have hjU : j ∉ U := fun hm ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hm).1).2
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
  obtain ⟨R, hR_star, k₀, hk₀_not_R, _, hX_elim⟩ := exists_extBaseSet_starFamily_subset hr2 hjU
    (by rw [Finset.card_sdiff_of_subset hI'_sub, hu1, hI'_card]; omega)
  have hi_not_I' : i ∉ I' := fun hm ↦
    (Finset.mem_sdiff.mp (hI'_sub hm)).2 (Finset.mem_insert_self _ _)
  set I := insert i I'
  have hP_mem : I.image Sum.inr ∈ compressFamily 𝒜 := hi_mem I <| mem_starFamily.mpr
    ⟨by rw [Finset.card_insert_of_notMem hi_not_I', hI'_card]; omega, Finset.mem_insert_self _ _⟩
  have hP_elim : (I.image Sum.inr).image (Sum.elim id id) = I := by ext x; simp
  obtain ⟨A, hA_mem, hA_elim⟩ : ∃ A ∈ 𝒜, A.image (Sum.elim id id) = I := by
    rcases (compressIter_props h𝒜 n le_rfl).2.2.2.2 (I.image Sum.inr) hP_mem with
      hP𝒜 | ⟨_, _, _, A₀, hA₀, hi₀, hPA₀, _⟩
    · exact ⟨I.image Sum.inr, hP𝒜, hP_elim⟩
    · exact ⟨A₀, hA₀, by rw [← image_elim_swapInlInr hi₀, ← hPA₀, hP_elim]⟩
  refine (isIntersectingIndepFamily_iff.mp h𝒜).2 hA_mem (hj_mem R hR_star k₀ hk₀_not_R)
    (Finset.disjoint_left.mpr fun u huA huX ↦ ?_)
  set x := Sum.elim id id u
  have hxI : x ∈ I := hA_elim ▸ Finset.mem_image_of_mem (Sum.elim id id) huA
  have hxX : x = j ∨ x ∈ U := hX_elim u huX
  rcases Finset.mem_insert.mp hxI with hxi | hxI' <;> rcases hxX with hxj | hxU
  · exact hne (hxi.symm.trans hxj)
  · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxU).1).2 (hxi ▸ Finset.mem_insert_self _ _)
  · exact (Finset.mem_sdiff.mp (hI'_sub hxI')).2
      (hxj.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
  · exact (Finset.mem_sdiff.mp hxU).2 hxI'

private lemma compressFamily_subset_of_eq_indepStar {n r : ℕ} (hr2 : 2 ≤ r) (hr : 2 * r < n)
    {𝒜 : Finset (Finset (Fin n ⊕ Fin n))}
    (h𝒜 : ((⊤ : SimpleGraph (Fin n)).coronaK1).IsIntersectingIndepFamily r 𝒜) {i : Fin n}
    (hℬ_eq : compressFamily 𝒜 = ((⊤ : SimpleGraph (Fin n)).coronaK1).indepStar r (.inr i))
    (hi_mem : ∀ R ∈ starFamily i (r - 1), ∀ k ∉ R, extBaseSet R k ∈ 𝒜) :
    compressFamily 𝒜 ⊆ 𝒜 := by
  intro B hB
  rcases (compressIter_props h𝒜 n le_rfl).2.2.2.2 B hB with
    hB𝒜 | ⟨hB_no_inl, k, hk, A, hA𝒜, hiA, hBA, hcs⟩
  · exact hB𝒜
  · set m : Fin n := ⟨k, hk⟩
    have hri_B : Sum.inr i ∈ B := (mem_indepStar_iff.mp (hℬ_eq ▸ hB)).2
    by_cases hmi : m = i
    · subst hmi; set S_idx := A.image (Sum.elim id id)
      have hA_ind := mem_indepSetsOfCard_iff.mp (h𝒜.1 hA𝒜)
      have hU_card : r - 1 ≤ (Finset.univ \ S_idx).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injOn (injOn_elim_of_isIndepSet_coronaK1 hA_ind.isIndepSet),
          hA_ind.card_eq]; omega
      have hmU : m ∉ Finset.univ \ S_idx := fun hm ↦
        (Finset.mem_sdiff.mp hm).2 (Finset.mem_image_of_mem (Sum.elim id id) hiA)
      obtain ⟨R, hR_star, k₀, hk₀_not_R, hk₀_mem_U, hX_elim⟩ :=
        exists_extBaseSet_starFamily_subset hr2 hmU hU_card
      refine ((isIntersectingIndepFamily_iff.mp h𝒜).2 hA𝒜 (hi_mem R hR_star k₀ hk₀_not_R)
        (Finset.disjoint_left.mpr fun u huA huX ↦ ?_)).elim
      rcases hX_elim u huX with hum | huU
      · rcases u with a | a
        · dsimp at hum; subst hum
          have hk₀_ne : k₀ ≠ m := fun h ↦ hmU (h ▸ hk₀_mem_U)
          simp [extBaseSet, hk₀_ne.symm] at huX
        · dsimp at hum; subst hum
          exact (isIndepSet_coronaK1_top_iff.mp hA_ind.isIndepSet).2 m hiA huA
      · exact (Finset.mem_sdiff.mp huU).2 (Finset.mem_image_of_mem _ huA)
    · have hri_A : Sum.inr i ∈ A := by
        rw [hBA] at hri_B
        simp only [swapInlInr, Finset.mem_insert, Sum.inr.injEq, Finset.mem_erase] at hri_B
        exact hri_B.elim (fun hij' ↦ (hmi hij'.symm).elim) And.right
      have hA_mem_ℬ : A ∈ compressFamily 𝒜 :=
        hℬ_eq.symm ▸ mem_indepStar_iff.mpr ⟨mem_indepSetsOfCard_iff.mp (h𝒜.1 hA𝒜), hri_A⟩
      have hfix := (mem_compressIter_and_fixed_of_inl_mem h𝒜 n le_rfl hA_mem_ℬ hiA k hk).2
      rw [hcs] at hfix; exact (hB_no_inl m (hfix ▸ hiA)).elim

private lemma eq_starFamily_of_card_eq_choose_pred {n s : ℕ} (hs1 : 1 ≤ s) (hs : 2 * s < n)
    {𝒞 : Finset (Finset (Fin n))} (h𝒞 : (⊥ : SimpleGraph (Fin n)).IsIntersectingIndepFamily s 𝒞)
    (hcard : 𝒞.card = (n - 1).choose (s - 1)) : ∃ i : Fin n, 𝒞 = starFamily i s := by
  obtain ⟨i, hi⟩ := isStrictlyEKR_bot_fin hs 𝒞 h𝒞 fun 𝒟 h𝒟 ↦
    hcard ▸ card_le_choose_pred_of_bot_intersecting hs1 hs.le h𝒟
  exact ⟨i, hi⟩

/-- For `2 * r < n`, the pendant complete graph `(⊤ : SimpleGraph (Fin n)).coronaK1` is strictly
`r`-EKR. -/
theorem isStrictlyEKR_coronaK1_top {n r : ℕ} (hr : 2 * r < n) :
    ((⊤ : SimpleGraph (Fin n)).coronaK1).IsStrictlyEKR r := by
  have hn : 1 ≤ n := by omega
  have : Nonempty (Fin n ⊕ Fin n) := ⟨.inr ⟨0, hn⟩⟩
  rcases r with _ | _ | r'
  · exact isStrictlyEKR_zero _
  · exact isStrictlyEKR_one _
  · set r0 := r' + 2; have hr2 : 2 ≤ r0 := by omega
    let G := (⊤ : SimpleGraph (Fin n)).coronaK1
    have hv₀_card : (G.indepStar r0 (.inr ⟨0, hn⟩)).card = r0 * (n - 1).choose (r0 - 1) := by
      have hst := card_indepStar_coronaK1_top_inr (r := r0) ⟨0, hn⟩ (by omega)
      exact hst.1.trans hst.2
    have hv₀_ekr : ∀ 𝒜, G.IsIntersectingIndepFamily r0 𝒜 →
        𝒜.card ≤ (G.indepStar r0 (.inr ⟨0, hn⟩)).card := fun 𝒜 h𝒜 ↦
      hv₀_card ▸ card_le_star_of_isIntersectingIndepFamily_coronaK1_top hr2 hr.le h𝒜
    rw [isStrictlyEKR_iff_of_isEKR hv₀_ekr]; intro 𝒜 h𝒜 hge
    have h𝒜_card : 𝒜.card = r0 * (n - 1).choose (r0 - 1) :=
      le_antisymm (hv₀_card ▸ hv₀_ekr 𝒜 h𝒜) (hv₀_card ▸ hge)
    set ℬ := compressFamily 𝒜
    obtain ⟨hℬ, hℬ_card, hinl𝒜, _, _⟩ : G.IsIntersectingIndepFamily r0 ℬ ∧ ℬ.card = 𝒜.card ∧
      (∀ B ∈ ℬ, ∀ j : Fin n, Sum.inl j ∈ B → B ∈ 𝒜) ∧ _ := compressIter_props h𝒜 n le_rfl
    obtain ⟨hpart, hSp_int, hSp_le, hℛ_int, hℛ_le, hBx_sub, hBx_le⟩ :=
      partition_compressed_family hr2 hr.le hℬ (inter_not_subset_inl_of_compressFamily h𝒜)
    set Sp := pendOnlySubfamily ℬ; set Bx := hasBaseSubfamily ℬ; set ℛ := Bx.image inrIndices
    have hid := choose_pred_add_sub_mul_choose_sub_two n r0 hr2 (by omega)
    have hmul_le := Nat.mul_le_mul_left (n - r0 + 1) hℛ_le
    have hSp_eq : Sp.card = (n - 1).choose (r0 - 1) := by omega
    have hBx_card : Bx.card = (n - r0 + 1) * ℛ.card := by omega
    have hℛ_eq : ℛ.card = (n - 1).choose (r0 - 2) := by
      by_contra hne
      have := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hℛ_le hne) (by omega : 0 < n - r0 + 1)
      omega
    have hBx_eq : Bx = extBaseSuperset ℛ := Finset.eq_of_subset_of_card_le hBx_sub
      (by rw [card_extBaseSuperset hℛ_int.sized (by omega) (by omega), hBx_card])
    have hBx_sub_𝒜 : Bx ⊆ 𝒜 := fun X hX ↦ by
      obtain ⟨hXℬ, hXex⟩ := Finset.mem_filter.mp hX; push Not at hXex; obtain ⟨k, hkX⟩ := hXex
      exact hinl𝒜 X hXℬ k hkX
    obtain ⟨i, hi_star⟩ := eq_starFamily_of_card_eq_choose_pred (by omega) hr hSp_int hSp_eq
    obtain ⟨j, hj_star⟩ := eq_starFamily_of_card_eq_choose_pred (by omega)
      (by omega : 2 * (r0 - 1) < n) hℛ_int
      (by simpa [show r0 - 1 - 1 = r0 - 2 by omega] using hℛ_eq)
    have hi_mem : ∀ I ∈ starFamily i r0, I.image Sum.inr ∈ ℬ := fun I hI ↦ by
      obtain ⟨B, hB, heq⟩ := Finset.mem_image.mp (hi_star ▸ hI)
      obtain ⟨hBℬ, hBno⟩ := Finset.mem_filter.mp hB
      rwa [← image_inr_inrIndices_of_forall_inl_notMem hBno, heq] at hBℬ
    have hj_mem : ∀ R ∈ starFamily j (r0 - 1), ∀ k ∉ R, extBaseSet R k ∈ 𝒜 :=
      fun R hR k hk ↦ hBx_sub_𝒜 <| hBx_eq ▸ Finset.mem_biUnion.mpr ⟨R, hj_star ▸ hR,
        Finset.mem_image.mpr ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩, rfl⟩⟩
    have hij : i = j := eq_center_of_compressed_stars hr2 hr h𝒜 hi_mem hj_mem; subst hij
    have hℬ_sub_star : ℬ ⊆ G.indepStar r0 (.inr i) := fun B hB ↦ by
      refine mem_indepStar_iff.mpr ⟨mem_indepSetsOfCard_iff.mp (hℬ.1 hB), ?_⟩
      by_cases hno : ∀ k : Fin n, Sum.inl k ∉ B
      · have hI : inrIndices B ∈ Sp := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hB, hno⟩)
        exact mem_inrIndices.mp (mem_starFamily.mp (hi_star ▸ hI)).2
      · have hmemBx : B ∈ Bx := Finset.mem_filter.mpr ⟨hB, hno⟩; rw [hBx_eq] at hmemBx
        obtain ⟨R, hR, hB_img⟩ := Finset.mem_biUnion.mp hmemBx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hB_img
        exact Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem Sum.inr (mem_starFamily.mp (hj_star ▸ hR)).2)
    have hst_card : (G.indepStar r0 (.inr i)).card = r0 * (n - 1).choose (r0 - 1) := by
      have hst := card_indepStar_coronaK1_top_inr (r := r0) i (by omega); exact hst.1.trans hst.2
    have hℬ_eq_star : ℬ = G.indepStar r0 (.inr i) :=
      Finset.eq_of_subset_of_card_le hℬ_sub_star (by omega)
    have hℬ_eq_𝒜 : ℬ = 𝒜 := Finset.eq_of_subset_of_card_le
      (compressFamily_subset_of_eq_indepStar hr2 hr h𝒜 hℬ_eq_star hj_mem) hℬ_card.ge
    exact ⟨.inr i, hℬ_eq_𝒜.symm.trans hℬ_eq_star⟩

/-- Intended-domain witness on `K_5^*` at `r = 2`: `2 * 2 < 5`, `(⊤ : SimpleGraph (Fin 5)).coronaK1`
is both strictly `2`-EKR and `2`-EKR, and every pendant `2`-star has cardinality `8`. -/
theorem pendantComplete_witness_five_two :
    2 * 2 < 5 ∧ ((⊤ : SimpleGraph (Fin 5)).coronaK1).IsStrictlyEKR 2 ∧
    ((⊤ : SimpleGraph (Fin 5)).coronaK1).IsEKR 2 ∧
    (((⊤ : SimpleGraph (Fin 5)).coronaK1).indepStar 2 (.inr 0)).card = 8 := by
  have hlt : 2 * 2 < 5 := by omega
  have hstrict := isStrictlyEKR_coronaK1_top hlt
  have hcard := (card_indepStar_coronaK1_top_inr (0 : Fin 5) (by omega : 1 ≤ 2)).1.trans
    (card_indepStar_coronaK1_top_inr (0 : Fin 5) (by omega : 1 ≤ 2)).2
  exact ⟨hlt, hstrict, hstrict.isEKR, by norm_num at hcard; exact hcard⟩

end MainTheoremCoronaK1Top

end Papers.arxiv_2106_09067

end
