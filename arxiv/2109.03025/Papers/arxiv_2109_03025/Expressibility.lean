module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Hofman, Jakub Różycki, "Linear
   equations for unordered data vectors in $[D]^k\to{}Z^d$", arXiv:2109.03025,
   https://arxiv.org/abs/2109.03025, DOI: https://doi.org/10.46298/lmcs-18(4:11)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03025.SimpleHypergraphs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Expressing a hypergraph with simple hypergraphs (Section 8)

Formalization of the main expressibility results of Section 8 of arXiv:2109.03025:
* Lemma 8.6 (`lem_isolating_vertex`): from an `m`-isolated `k`-hypergraph `H` (`m < k`) and a
  simple family `𝒮` for `{H}`, one can add a `ℤ`-sum `G ∈ ℤ-Sums(Eq(𝒮))` (supported by `V(H)`
  when `|V(H)| ≥ 2k`) so that `H + G` is pre-`(m + 1)`-isolated.
* Theorem 8.2 (`th_expressibility_with_simple`): if `𝒮` is a simple family for `{H}`, then
  `H ∈ ℤ-Sums(Eq(𝒮))`, and moreover `V(H)` supports `H` for `𝒮` whenever `|V(H)| ≥ 2k`.
-/

public section

namespace Papers.arxiv_2109_03025

open scoped BigOperators

namespace Hypergraph

/-! ### Poset on `r`-subsets of `Fin n` (for Lemma 8.6) -/

section SetPoset

private abbrev RSet (n r : ℕ) := {s : Finset (Fin n) // s.card = r}

private def setNth {n r : ℕ} (L : RSet n r) : Fin r ↪o Fin n :=
  L.1.orderEmbOfFin L.2

private lemma setNth_mem {n r : ℕ} (L : RSet n r) (j : Fin r) : setNth L j ∈ L.1 :=
  Finset.orderEmbOfFin_mem L.1 L.2 j

private lemma mem_iff_exists_setNth {n r : ℕ} (L : RSet n r) {x : Fin n} :
    x ∈ L.1 ↔ ∃ j : Fin r, setNth L j = x := by
  constructor
  · intro hx
    have hrange : Set.range (setNth L) = (L.1 : Set (Fin n)) :=
      Finset.range_orderEmbOfFin L.1 L.2
    have hx' : x ∈ Set.range (setNth L) := by rw [hrange]; exact hx
    exact hx'
  · rintro ⟨j, rfl⟩
    exact setNth_mem L j

private lemma setNth_eq_of_strictMono {n r : ℕ} (L : RSet n r) (f : Fin r → Fin n)
    (hf : StrictMono f) (himg : Finset.univ.image f = L.1) :
    ∀ j : Fin r, setNth L j = f j := by
  have hfun : f = ⇑(L.1.orderEmbOfFin L.2) :=
    Finset.orderEmbOfFin_unique L.2 (fun j => himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j))
      hf
  intro j
  exact (congrFun hfun j).symm

/-- Componentwise order on `r`-subsets of `Fin n`: `L₁ ≤ L₂` iff the `j`-th smallest element
of `L₁` is `≤` the `j`-th smallest element of `L₂` for every `j : Fin r`. -/
private def setLe {n r : ℕ} (L₁ L₂ : RSet n r) : Prop :=
  ∀ j : Fin r, setNth L₁ j ≤ setNth L₂ j

private instance instDecidableSetLe {n r : ℕ} (L₁ L₂ : RSet n r) : Decidable (setLe L₁ L₂) :=
  Fintype.decidableForallFintype

private lemma setLe_refl {n r : ℕ} (L : RSet n r) : setLe L L :=
  fun _ => le_rfl

private lemma setLe_trans {n r : ℕ} {L₁ L₂ L₃ : RSet n r}
    (h₁₂ : setLe L₁ L₂) (h₂₃ : setLe L₂ L₃) : setLe L₁ L₃ :=
  fun j => (h₁₂ j).trans (h₂₃ j)

private lemma setLe_antisymm {n r : ℕ} {L₁ L₂ : RSet n r}
    (h₁₂ : setLe L₁ L₂) (h₂₁ : setLe L₂ L₁) : L₁ = L₂ := by
  apply Subtype.ext
  ext x
  rw [mem_iff_exists_setNth, mem_iff_exists_setNth]
  have hnth : ∀ j : Fin r, setNth L₁ j = setNth L₂ j :=
    fun j => le_antisymm (h₁₂ j) (h₂₁ j)
  simp only [hnth]

/-- If `K` is the image of an injection `f : Fin r → Fin n` bounded above coordinatewise by
`setNth L`, then `setLe K L`. -/
private lemma setLe_of_exists_inj {n r : ℕ} {K L : RSet n r} (f : Fin r → Fin n)
    (hfinj : Function.Injective f) (himg : Finset.univ.image f = K.1)
    (hle : ∀ j : Fin r, f j ≤ setNth L j) : setLe K L := by
  intro t
  by_contra hlt
  have hgt : setNth L t < setNth K t := lt_of_not_ge hlt
  let S : Finset (Fin r) := Finset.univ.filter (fun j : Fin r => j.1 ≤ t.1)
  have hScard : S.card = t.1 + 1 := by
    have hbij : S.card = (Finset.range (t.1 + 1)).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro m hm
        have hm' : m < t.1 + 1 := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hsub : S.image f ⊆ K.1.filter (fun x => x < setNth K t) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [← himg]; exact Finset.mem_image_of_mem f (Finset.mem_univ j)
    · have h1 : f j ≤ setNth L j := hle j
      have h2 : setNth L j ≤ setNth L t := (setNth L).monotone (Fin.mk_le_mk.mpr hj)
      exact lt_of_le_of_lt (h1.trans h2) hgt
  have hKfilt : (K.1.filter (fun x => x < setNth K t)).card = t.1 := by
    have hbij : (K.1.filter (fun x => x < setNth K t)).card = (Finset.range t.1).card := by
      refine Finset.card_bij (fun x hx => (Classical.choose ((mem_iff_exists_setNth K).mp
          (Finset.mem_filter.mp hx).1)).1) ?_ ?_ ?_
      · intro x hx
        have hmem := (mem_iff_exists_setNth K).mp (Finset.mem_filter.mp hx).1
        have hspec := Classical.choose_spec hmem
        have hlt' : setNth K (Classical.choose hmem) < setNth K t := by
          rw [hspec]; exact (Finset.mem_filter.mp hx).2
        have hlt_fin : Classical.choose hmem < t := (setNth K).lt_iff_lt.mp hlt'
        exact Finset.mem_range.mpr hlt_fin
      · intro x₁ hx₁ x₂ hx₂ heq
        have hs1 := Classical.choose_spec ((mem_iff_exists_setNth K).mp
          (Finset.mem_filter.mp hx₁).1)
        have hs2 := Classical.choose_spec ((mem_iff_exists_setNth K).mp
          (Finset.mem_filter.mp hx₂).1)
        have hfin : Classical.choose ((mem_iff_exists_setNth K).mp
            (Finset.mem_filter.mp hx₁).1) =
            Classical.choose ((mem_iff_exists_setNth K).mp
            (Finset.mem_filter.mp hx₂).1) := Fin.ext heq
        rw [← hs1, ← hs2, hfin]
      · intro m hm
        have hm' : m < t.1 := Finset.mem_range.mp hm
        let j : Fin r := ⟨m, by omega⟩
        refine ⟨setNth K j, Finset.mem_filter.mpr ⟨setNth_mem K j,
          (setNth K).strictMono (show j < t by exact hm')⟩, ?_⟩
        have hspec := Classical.choose_spec ((mem_iff_exists_setNth K).mp (setNth_mem K j))
        have hj_eq : Classical.choose ((mem_iff_exists_setNth K).mp (setNth_mem K j)) = j :=
          (setNth K).injective hspec
        rw [hj_eq]
    rw [hbij, Finset.card_range]
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hfinj, hScard, hKfilt] at hcard_le
  omega

/-- Predicate that the top `s` elements of `L : RSet n r` satisfy the tail condition
`L[j] ≥ 2 * j + 1` (0-indexed version of `i_j ≥ 2j`). -/
private def IsTailSuffix {n r : ℕ} (L : RSet n r) (s : ℕ) : Prop :=
  s ≤ r ∧ ∀ j : Fin r, r - s ≤ j.1 → 2 * j.1 + 1 ≤ (setNth L j).1

private instance instDecidableIsTailSuffix {n r : ℕ} (L : RSet n r) (s : ℕ) :
    Decidable (IsTailSuffix L s) :=
  instDecidableAnd

private lemma isTailSuffix_zero {n r : ℕ} (L : RSet n r) : IsTailSuffix L 0 :=
  ⟨Nat.zero_le r, fun j hj => by omega⟩

/-- The maximal tail length `|Y_L|` for `L : RSet n r`. -/
private def yTail {n r : ℕ} (L : RSet n r) : ℕ :=
  ((Finset.range (r + 1)).filter (IsTailSuffix L)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos r), isTailSuffix_zero L⟩⟩

private lemma yTail_spec {n r : ℕ} (L : RSet n r) : IsTailSuffix L (yTail L) :=
  (Finset.mem_filter.mp (Finset.max'_mem _ _)).2

private lemma le_yTail {n r : ℕ} {L : RSet n r} {s : ℕ} (hs : IsTailSuffix L s) :
    s ≤ yTail L :=
  have hsr : s ≤ r := hs.1
  Finset.le_max' _ s (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs⟩)

private lemma yTail_mono {n r : ℕ} {L₁ L₂ : RSet n r} (h : setLe L₁ L₂) :
    yTail L₁ ≤ yTail L₂ := by
  apply le_yTail
  refine ⟨(yTail_spec L₁).1, fun j hj => ?_⟩
  exact ((yTail_spec L₁).2 j hj).trans (h j)

private lemma yTail_pos_of_not_subset_init {n r : ℕ} (hr : 1 ≤ r) {L : RSet n r}
    (hnot : ¬ L.1 ⊆ Finset.univ.filter (fun x : Fin n => x.1 < 2 * r - 1)) :
    1 ≤ yTail L := by
  apply le_yTail
  refine ⟨hr, fun j hj => ?_⟩
  have hjlast : j = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hjlast]
  have hex : ∃ x ∈ L.1, 2 * r - 1 ≤ x.1 := by
    by_contra hall
    push Not at hall
    apply hnot
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hall x hx⟩
  rcases hex with ⟨x, hxL, hxge⟩
  rcases (mem_iff_exists_setNth L).mp hxL with ⟨i, rfl⟩
  have hle : setNth L i ≤ setNth L ⟨r - 1, by omega⟩ :=
    (setNth L).monotone (show i ≤ ⟨r - 1, by omega⟩ from by
      change i.1 ≤ r - 1; omega)
  change (setNth L i).1 ≤ (setNth L ⟨r - 1, by omega⟩).1 at hle
  dsimp only
  omega

/-- If `yTail L = r` and `2 * r ≤ n`, then the `r` smallest elements of `Finset.univ \ L.1`
form a disjoint `r`-subset `L'` strictly below `L` coordinatewise. -/
private lemma exists_disjoint_lt_of_yTail_eq {n r : ℕ} (hn : 2 * r ≤ n) {L : RSet n r}
    (hy : yTail L = r) :
    ∃ L' : RSet n r, Disjoint L'.1 L.1 ∧ ∀ j : Fin r, setNth L' j < setNth L j := by
  have hall : ∀ j : Fin r, 2 * j.1 + 1 ≤ (setNth L j).1 := by
    intro j
    have hspec := (yTail_spec L).2 j
    rw [hy, Nat.sub_self] at hspec
    exact hspec (Nat.zero_le _)
  let U : Finset (Fin n) := Finset.univ \ L.1
  have hUcard : U.card = n - r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      L.2]
  let eU : Fin U.card ↪o Fin n := U.orderEmbOfFin rfl
  let f : Fin r → Fin n := fun j => eU ⟨j.1, by omega⟩
  have hf_strict : StrictMono f := fun i j hij => eU.strictMono (by exact hij)
  let L' : RSet n r := ⟨Finset.univ.image f, by
    rw [Finset.card_image_of_injective _ hf_strict.injective, Finset.card_fin]⟩
  have hdisj : Disjoint L'.1 L.1 := by
    rw [Finset.disjoint_left]
    intro x hxL' hxL
    rcases Finset.mem_image.mp hxL' with ⟨j, _, rfl⟩
    have hfU : f j ∈ U := Finset.orderEmbOfFin_mem U rfl ⟨j.1, by omega⟩
    exact (Finset.mem_sdiff.mp hfU).2 hxL
  have hnthL' : ∀ j : Fin r, setNth L' j = f j := setNth_eq_of_strictMono L' f hf_strict rfl
  refine ⟨L', hdisj, fun j => ?_⟩
  rw [hnthL' j]
  by_contra hnotlt
  have hge : setNth L j ≤ f j := le_of_not_gt hnotlt
  -- Count elements of `Fin n` strictly less than `setNth L j`.
  let below : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x < setNth L j)
  have hbelow_card : below.card = (setNth L j).1 := by
    have hbij : below.card = (Finset.range (setNth L j).1).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_range.mpr hx
      · intro x₁ _ x₂ _ h; exact Fin.ext h
      · intro m hm
        have hm' : m < (setNth L j).1 := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hbelow_sub : below ⊆ (below ∩ L.1) ∪ (below ∩ U) := by
    intro x hx
    by_cases hxL : x ∈ L.1
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxL⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxL⟩⟩)
  have hL_le : (below ∩ L.1).card ≤ j.1 := by
    have hsubL : below ∩ L.1 ⊆
        (Finset.univ.filter (fun i : Fin r => i.1 < j.1)).image (setNth L) := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxb, hxL⟩
      simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hxb
      rcases (mem_iff_exists_setNth L).mp hxL with ⟨i, rfl⟩
      have hij : i < j := (setNth L).lt_iff_lt.mp hxb
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩, rfl⟩
    calc (below ∩ L.1).card
        ≤ ((Finset.univ.filter (fun i : Fin r => i.1 < j.1)).image (setNth L)).card :=
          Finset.card_le_card hsubL
      _ ≤ (Finset.univ.filter (fun i : Fin r => i.1 < j.1)).card := Finset.card_image_le
      _ = j.1 := by
        have hbij : (Finset.univ.filter (fun i : Fin r => i.1 < j.1)).card =
            (Finset.range j.1).card := by
          refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_range.mpr hi
          · intro _ _ _ _ h; exact Fin.ext h
          · intro m hm
            have hm' : m < j.1 := Finset.mem_range.mp hm
            exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
        rw [hbij, Finset.card_range]
  have hU_le : (below ∩ U).card ≤ j.1 := by
    have hsubU : below ∩ U ⊆
        (Finset.univ.filter (fun i : Fin U.card => i.1 < j.1)).image eU := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxb, hxU⟩
      simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hxb
      have hrange : Set.range eU = (U : Set (Fin n)) := Finset.range_orderEmbOfFin U rfl
      have hx' : x ∈ Set.range eU := by rw [hrange]; exact hxU
      rcases hx' with ⟨i, rfl⟩
      have hltU : eU i < eU ⟨j.1, by omega⟩ := lt_of_lt_of_le hxb hge
      have hij : i < ⟨j.1, by omega⟩ := eU.lt_iff_lt.mp hltU
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩, rfl⟩
    calc (below ∩ U).card
        ≤ ((Finset.univ.filter (fun i : Fin U.card => i.1 < j.1)).image eU).card :=
          Finset.card_le_card hsubU
      _ ≤ (Finset.univ.filter (fun i : Fin U.card => i.1 < j.1)).card := Finset.card_image_le
      _ = j.1 := by
        have hbij : (Finset.univ.filter (fun i : Fin U.card => i.1 < j.1)).card =
            (Finset.range j.1).card := by
          refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_range.mpr hi
          · intro _ _ _ _ h; exact Fin.ext h
          · intro m hm
            have hm' : m < j.1 := Finset.mem_range.mp hm
            exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
        rw [hbij, Finset.card_range]
  have htot := (Finset.card_le_card hbelow_sub).trans (Finset.card_union_le _ _)
  have hge_j := hall j
  omega

/-- Tail-extension lemma (used in the reduced-form contradiction of Lemma 8.6):
replacing the lower `r - s` elements of `L` (where `s = yTail L`, `1 ≤ s < r`) with any
`(r - s)`-subset `K` disjoint from the top `s` elements `Y` of `L` that is not contained in
`{0, …, 2(r - s) - 2}` yields a set `L₂ = K ∪ Y` with `yTail L₂ ≥ s + 1`. -/
private lemma yTail_union_gt {n r s : ℕ} (_hs1 : 1 ≤ s) (hsr : s < r)
    {L : RSet n r} (hLy : IsTailSuffix L s)
    {K : Finset (Fin n)} (hKcard : K.card = r - s)
    (hdisj : Disjoint K ((Finset.univ.filter (fun j : Fin r => r - s ≤ j.1)).image (setNth L)))
    (hKnot : ¬ K ⊆ Finset.univ.filter (fun x : Fin n => x.1 < 2 * (r - s) - 1)) :
    let Y := (Finset.univ.filter (fun j : Fin r => r - s ≤ j.1)).image (setNth L)
    ∃ hcard : (K ∪ Y).card = r, s + 1 ≤ yTail (⟨K ∪ Y, hcard⟩ : RSet n r) := by
  intro Y
  have hYcard : Y.card = s := by
    rw [Finset.card_image_of_injective _ (setNth L).injective]
    have hbij : (Finset.univ.filter (fun j : Fin r => r - s ≤ j.1)).card =
        (Finset.range s).card := by
      refine Finset.card_bij (fun j _ => j.1 - (r - s)) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact Fin.ext (by omega)
      · intro m hm
        have hm' : m < s := Finset.mem_range.mp hm
        exact ⟨⟨r - s + m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          by dsimp; omega⟩
    rw [hbij, Finset.card_range]
  have hcard : (K ∪ Y).card = r := by
    rw [Finset.card_union_of_disjoint hdisj, hKcard, hYcard]; omega
  refine ⟨hcard, le_yTail ?_⟩
  let L₂ : RSet n r := ⟨K ∪ Y, hcard⟩
  refine ⟨by omega, fun j hj => ?_⟩
  -- Show there are at least `r - j.1` elements of `L₂.1` with value `≥ 2 * j.1 + 1`.
  have hcount : r - j.1 ≤ (L₂.1.filter (fun x : Fin n => 2 * j.1 + 1 ≤ x.1)).card := by
    by_cases hjs : r - s ≤ j.1
    · let T := (Finset.univ.filter (fun i : Fin r => j.1 ≤ i.1)).image (setNth L)
      have hTsub : T ⊆ L₂.1.filter (fun x : Fin n => 2 * j.1 + 1 ≤ x.1) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩, rfl⟩),
          ?_⟩
        have := hLy.2 i (by omega)
        omega
      have hTcard : T.card = r - j.1 := by
        rw [Finset.card_image_of_injective _ (setNth L).injective]
        have hbij : (Finset.univ.filter (fun i : Fin r => j.1 ≤ i.1)).card =
            (Finset.range (r - j.1)).card := by
          refine Finset.card_bij (fun i _ => i.1 - j.1) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_range.mpr (by omega)
          · intro i₁ hi₁ i₂ hi₂ h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
            exact Fin.ext (by omega)
          · intro m hm
            have hm' : m < r - j.1 := Finset.mem_range.mp hm
            exact ⟨⟨j.1 + m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
              by dsimp; omega⟩
        rw [hbij, Finset.card_range]
      rw [← hTcard]
      exact Finset.card_le_card hTsub
    · -- Here `j.1 = r - s - 1`, so `r - j.1 = s + 1`.
      have hjeq : j.1 = r - (s + 1) := by omega
      have hexK : ∃ x₀ ∈ K, 2 * (r - s) - 1 ≤ x₀.1 := by
        by_contra hall
        push Not at hall
        apply hKnot
        intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hall x hx⟩
      rcases hexK with ⟨x₀, hx₀K, hx₀ge⟩
      have hx₀notY : x₀ ∉ Y := Finset.disjoint_left.mp hdisj hx₀K
      have hsub : insert x₀ Y ⊆ L₂.1.filter (fun x : Fin n => 2 * j.1 + 1 ≤ x.1) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxY
        · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hx₀K, by omega⟩
        · rcases Finset.mem_image.mp hxY with ⟨i, hi, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have := hLy.2 i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hxY, by omega⟩
      have hcard_ins : (insert x₀ Y).card = r - j.1 := by
        rw [Finset.card_insert_of_notMem hx₀notY, hYcard]; omega
      rw [← hcard_ins]
      exact Finset.card_le_card hsub
  -- Now deduce `2 * j.1 + 1 ≤ (setNth L₂ j).1`: otherwise at most `r - (j.1 + 1)` elements of `L₂`
  -- can be `≥ 2 * j.1 + 1`.
  by_contra hlt
  have hgt : (setNth L₂ j).1 < 2 * j.1 + 1 := Nat.lt_of_not_le hlt
  have hsub_hi : L₂.1.filter (fun x : Fin n => 2 * j.1 + 1 ≤ x.1) ⊆
      (Finset.univ.filter (fun i : Fin r => j.1 < i.1)).image (setNth L₂) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxL₂, hxge⟩
    rcases (mem_iff_exists_setNth L₂).mp hxL₂ with ⟨i, rfl⟩
    have hlt_x : setNth L₂ j < setNth L₂ i := by
      change (setNth L₂ j).1 < (setNth L₂ i).1; omega
    have hji : j < i := (setNth L₂).lt_iff_lt.mp hlt_x
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hji⟩, rfl⟩
  have hhi_card : (Finset.univ.filter (fun i : Fin r => j.1 < i.1)).card = r - (j.1 + 1) := by
    have hbij : (Finset.univ.filter (fun i : Fin r => j.1 < i.1)).card =
        (Finset.range (r - (j.1 + 1))).card := by
      refine Finset.card_bij (fun i _ => i.1 - (j.1 + 1)) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        exact Fin.ext (by omega)
      · intro m hm
        have hm' : m < r - (j.1 + 1) := Finset.mem_range.mp hm
        exact ⟨⟨j.1 + 1 + m, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
    rw [hbij, Finset.card_range]
  have hle_hi : (L₂.1.filter (fun x : Fin n => 2 * j.1 + 1 ≤ x.1)).card ≤ r - (j.1 + 1) := by
    calc (L₂.1.filter (fun x : Fin n => 2 * j.1 + 1 ≤ x.1)).card
        ≤ ((Finset.univ.filter (fun i : Fin r => j.1 < i.1)).image (setNth L₂)).card :=
          Finset.card_le_card hsub_hi
      _ ≤ (Finset.univ.filter (fun i : Fin r => j.1 < i.1)).card := Finset.card_image_le
      _ = r - (j.1 + 1) := hhi_card
  omega

/-- Every nonempty finite set of `RSet n r` has a `setLe`-maximal element above any given
element `L₀`. -/
private lemma exists_maximal_above {n r : ℕ} {F : Finset (RSet n r)} {L₀ : RSet n r}
    (hL₀ : L₀ ∈ F) :
    ∃ L ∈ F, setLe L₀ L ∧ ∀ K ∈ F, setLe L K → K = L := by
  let U : Finset (RSet n r) := F.filter (fun K => setLe L₀ K)
  have hUne : U.Nonempty := ⟨L₀, Finset.mem_filter.mpr ⟨hL₀, setLe_refl L₀⟩⟩
  let score : RSet n r → ℕ := fun L => ∑ j : Fin r, (setNth L j).1
  obtain ⟨L, hLU, hLmax⟩ := Finset.exists_max_image U score hUne
  rcases Finset.mem_filter.mp hLU with ⟨hLF, hL₀L⟩
  refine ⟨L, hLF, hL₀L, fun K hKF hLK => ?_⟩
  have hKU : K ∈ U := Finset.mem_filter.mpr ⟨hKF, setLe_trans hL₀L hLK⟩
  have hsc : score K ≤ score L := hLmax K hKU
  have hle_pt : ∀ j ∈ (Finset.univ : Finset (Fin r)), (setNth L j).1 ≤ (setNth K j).1 :=
    fun j _ => hLK j
  have hsc_le : score L ≤ score K := Finset.sum_le_sum hle_pt
  have hsc_eq : score L = score K := le_antisymm hsc_le hsc
  have hpt_eq : ∀ j : Fin r, (setNth L j).1 = (setNth K j).1 := by
    by_contra hne
    push Not at hne
    rcases hne with ⟨j₀, hj₀⟩
    have hlt : (setNth L j₀).1 < (setNth K j₀).1 := lt_of_le_of_ne (hLK j₀) hj₀
    have hstrict : score L < score K :=
      Finset.sum_lt_sum hle_pt ⟨j₀, Finset.mem_univ j₀, hlt⟩
    omega
  exact setLe_antisymm (fun j => Fin.mk_le_mk.mpr (le_of_eq (hpt_eq j).symm)) hLK

end SetPoset

/-! ### Lemma 8.6 (`lem:isolating a vertex`) -/

/-- Reduced-form half of Lemma 8.6: if `K` (`K.verts ⊆ V`, `V = im(emb)`) is `m`-isolated (`m < k`)
and no `setLe`-maximal `(m + 1)`-subset of `V` with nonzero weight in `K` admits a disjoint
strictly smaller `(m + 1)`-subset, then `K` is already pre-`(m + 1)`-isolated. -/
private lemma lem_isolating_vertex_reduced {D : Type*} [DecidableEq D] [Infinite D]
    {k d m n : ℕ} (hmk : m < k) (h2r : 2 * (m + 1) ≤ n)
    {V : Finset D} (e : Fin n ≃ V)
    {K : Hypergraph D k d} (hKV : K.verts ⊆ V) (hKisol : K.IsMIsolated m)
    (hreduced :
      let emb : Fin n ↪ D := ⟨fun i => (e i).1, fun _ _ h => e.injective (Subtype.ext h)⟩
      let active : Finset (RSet n (m + 1)) :=
        Finset.univ.filter (fun L : RSet n (m + 1) => K.subWeight (L.1.map emb) ≠ 0)
      ∀ L ∈ active, (∀ K' ∈ active, setLe L K' → K' = L) →
        ∀ L' : RSet n (m + 1), Disjoint L'.1 L.1 → ¬ ∀ j : Fin (m + 1), setNth L' j < setNth L j) :
    K.IsPreMIsolated (m + 1) := by
  let r : ℕ := m + 1
  have hr : 1 ≤ r := Nat.succ_pos m
  let emb : Fin n ↪ D := ⟨fun i => (e i).1, fun _ _ h => e.injective (Subtype.ext h)⟩
  have hemb_symm : ∀ (x : D) (hx : x ∈ V), emb (e.symm ⟨x, hx⟩) = x := fun x hx => by
    change (e (e.symm ⟨x, hx⟩)).1 = x
    rw [Equiv.apply_symm_apply]
  let liftSet : RSet n r → Finset D := fun L => L.1.map emb
  have hlift_card : ∀ L : RSet n r, (liftSet L).card = r := fun L => by
    simp [liftSet, L.2]
  let active : Finset (RSet n r) :=
    Finset.univ.filter (fun L : RSet n r => K.subWeight (liftSet L) ≠ 0)
  have himpr : ∀ L ∈ active, (∀ K' ∈ active, setLe L K' → K' = L) →
      ∀ L' : RSet n r, Disjoint L'.1 L.1 → ¬ ∀ j : Fin r, setNth L' j < setNth L j := hreduced
  let initFin : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.1 < 2 * r - 1)
  let X : Finset D := (initFin.map emb) ∩ K.verts
  have hXsub : X ⊆ K.verts := Finset.inter_subset_right
  have hXcard : X.card ≤ 2 * r - 1 := by
    have h1 : X.card ≤ initFin.card :=
      (Finset.card_le_card Finset.inter_subset_left).trans (by rw [Finset.card_map])
    have h2 : initFin.card = 2 * r - 1 := by
      have hbij : initFin.card = (Finset.range (2 * r - 1)).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          simp only [initFin, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact Finset.mem_range.mpr hx
        · intro _ _ _ _ h; exact Fin.ext h
        · intro a ha
          have ha' : a < 2 * r - 1 := Finset.mem_range.mp ha
          exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩, rfl⟩
      rw [hbij, Finset.card_range]
    omega
  -- Show every `L ∈ active` satisfies `L.1 ⊆ initFin`.
  have hall_init : ∀ L ∈ active, L.1 ⊆ initFin := by
    by_contra hbad
    push Not at hbad
    let bad : Finset (RSet n r) := active.filter (fun L => ¬ L.1 ⊆ initFin)
    have hbad_ne : bad.Nonempty := by
      rcases hbad with ⟨L, hL, hnot⟩
      exact ⟨L, Finset.mem_filter.mpr ⟨hL, hnot⟩⟩
    obtain ⟨L, hLbad, hLmax⟩ := Finset.exists_max_image bad yTail hbad_ne
    rcases Finset.mem_filter.mp hLbad with ⟨hLact, hLnot⟩
    let s : ℕ := yTail L
    have hs1 : 1 ≤ s := yTail_pos_of_not_subset_init hr hLnot
    have hsr_le : s ≤ r := (yTail_spec L).1
    have hsr : s < r := by
      by_contra hge
      have hseq : yTail L = r := by omega
      obtain ⟨L_top, hL_top_act, hLL_top, hL_top_max⟩ := exists_maximal_above hLact
      have hmono := yTail_mono hLL_top
      rw [hseq] at hmono
      have hL_top_y : yTail L_top = r := le_antisymm (yTail_spec L_top).1 hmono
      obtain ⟨L', hdisj', hlt'⟩ := exists_disjoint_lt_of_yTail_eq h2r hL_top_y
      exact himpr L_top hL_top_act hL_top_max L' hdisj' hlt'
    let Yfin : Finset (Fin n) :=
      (Finset.univ.filter (fun j : Fin r => r - s ≤ j.1)).image (setNth L)
    let YD : Finset D := Yfin.map emb
    have hYfin_card : Yfin.card = s := by
      rw [Finset.card_image_of_injective _ (setNth L).injective]
      have hbij : (Finset.univ.filter (fun j : Fin r => r - s ≤ j.1)).card =
          (Finset.range s).card := by
        refine Finset.card_bij (fun j _ => j.1 - (r - s)) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          exact Fin.ext (by omega)
        · intro a ha
          have ha' : a < s := Finset.mem_range.mp ha
          exact ⟨⟨r - s + a, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
      rw [hbij, Finset.card_range]
    have hYD_card : YD.card = s := by simp [YD, hYfin_card]
    have hYfin_sub_L : Yfin ⊆ L.1 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact setNth_mem L j
    have hLsubK : liftSet L ⊆ K.verts := by
      by_contra hnot
      exact (Finset.mem_filter.mp hLact).2 (subWeight_eq_zero_of_not_subset K hnot)
    have hYD_sub_K : YD ⊆ K.verts :=
      (Finset.map_subset_map.mpr hYfin_sub_L).trans hLsubK
    let G' : Hypergraph D (k - YD.card) d := K.cut YD
    let r' : ℕ := r - s
    have hr'1 : 1 ≤ r' := by omega
    have hr'le : r' ≤ k - YD.card := by omega
    have hG'isol_prev : G'.IsMIsolated (r' - 1) := by
      have his := isMIsolated_cut hYD_sub_K (by omega) (by omega) hKisol
      have heq : m - YD.card = r' - 1 := by omega
      rwa [heq] at his
    let initFin' : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.1 < 2 * r' - 1)
    let X' : Finset D := (initFin'.map emb) ∩ G'.verts
    have hX'card : X'.card ≤ 2 * r' - 1 := by
      have h1 : X'.card ≤ initFin'.card :=
        (Finset.card_le_card Finset.inter_subset_left).trans (by rw [Finset.card_map])
      have h2 : initFin'.card = 2 * r' - 1 := by
        have hbij : initFin'.card = (Finset.range (2 * r' - 1)).card := by
          refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
          · intro x hx
            simp only [initFin', Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact Finset.mem_range.mpr hx
          · intro _ _ _ _ h; exact Fin.ext h
          · intro a ha
            have ha' : a < 2 * r' - 1 := Finset.mem_range.mp ha
            exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩, rfl⟩
        rw [hbij, Finset.card_range]
      omega
    have hG'pre : G'.IsPreMIsolated r' := by
      refine ⟨hG'isol_prev, X', Finset.inter_subset_right, hX'card, ?_⟩
      intro Z hZG' hZc hZnotX'
      have hZK : Z ⊆ K.verts := hZG'.trans Finset.sdiff_subset
      have hdisjZYD : Disjoint Z YD :=
        Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (hZG' hx)).2
      rw [lem_isolation_down K hYD_sub_K (by omega) hZK hdisjZYD]
      have hZV : Z ⊆ V := hZK.trans hKV
      let Zfin : Finset (Fin n) := Finset.univ.filter (fun i => emb i ∈ Z)
      have hZfin_map : Zfin.map emb = Z := by
        ext x
        simp only [Zfin, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hxZ
          refine ⟨e.symm ⟨x, hZV hxZ⟩, ?_, hemb_symm x (hZV hxZ)⟩
          rw [hemb_symm x (hZV hxZ)]
          exact hxZ
      have hZfin_card : Zfin.card = r - s := by
        have := congrArg Finset.card hZfin_map
        simpa [hZc, r'] using this
      have hdisjZY : Disjoint Zfin Yfin := by
        rw [← Finset.disjoint_map emb, hZfin_map]
        exact hdisjZYD
      have hZnot : ¬ Zfin ⊆ initFin' := by
        intro hsub
        apply hZnotX'
        refine Finset.subset_inter ?_ hZG'
        rw [← hZfin_map]
        exact Finset.map_subset_map.mpr hsub
      obtain ⟨hL₂card, hL₂y⟩ := yTail_union_gt hs1 hsr (yTail_spec L) hZfin_card hdisjZY hZnot
      let L₂ : RSet n r := ⟨Zfin ∪ Yfin, hL₂card⟩
      have hL₂y' : s + 1 ≤ yTail L₂ := hL₂y
      have hL₂lift : liftSet L₂ = Z ∪ YD := by
        simp [liftSet, L₂, Finset.map_union, hZfin_map, YD]
      rw [← hL₂lift]
      by_contra hne
      have hL₂act : L₂ ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ L₂, hne⟩
      have hL₂not : ¬ L₂.1 ⊆ initFin := by
        intro hsub
        have hspec₂ := yTail_spec L₂
        have hlast := hspec₂.2 ⟨r - 1, by omega⟩ (by dsimp; omega)
        dsimp only at hlast
        have hmem := hsub (setNth_mem L₂ ⟨r - 1, by omega⟩)
        simp only [initFin, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        omega
      have hL₂bad : L₂ ∈ bad := Finset.mem_filter.mpr ⟨hL₂act, hL₂not⟩
      have hle : yTail L₂ ≤ s := hLmax L₂ hL₂bad
      omega
    have hG'isol : G'.IsMIsolated r' := lem_small_isolated_vanish hr'1 hr'le hG'pre
    have hLdiff_sub : liftSet L \ YD ⊆ G'.verts :=
      Finset.sdiff_subset_sdiff hLsubK Finset.Subset.rfl
    have hYD_sub_L : YD ⊆ liftSet L := Finset.map_subset_map.mpr hYfin_sub_L
    have hLdiff_card : (liftSet L \ YD).card = r' := by
      rw [Finset.card_sdiff_of_subset hYD_sub_L, hlift_card L, hYD_card]
    have hG'zero := hG'isol (liftSet L \ YD) hLdiff_sub (le_of_eq hLdiff_card)
    rw [lem_isolation_down K hYD_sub_K (by omega) (Finset.sdiff_subset.trans hLsubK)
      Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hYD_sub_L] at hG'zero
    exact (Finset.mem_filter.mp hLact).2 hG'zero
  refine ⟨hKisol, X, hXsub, hXcard, ?_⟩
  intro Y hYK hYc hYnotX
  have hYV : Y ⊆ V := hYK.trans hKV
  let Y' : Finset (Fin n) := Finset.univ.filter (fun i => emb i ∈ Y)
  have hY'map : Y'.map emb = Y := by
    ext x
    simp only [Y', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hxY
      refine ⟨e.symm ⟨x, hYV hxY⟩, ?_, hemb_symm x (hYV hxY)⟩
      rw [hemb_symm x (hYV hxY)]
      exact hxY
  have hY'card : Y'.card = r := by
    have := congrArg Finset.card hY'map
    simpa [hYc] using this
  by_contra hne
  have hact : (⟨Y', hY'card⟩ : RSet n r) ∈ active := by
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, liftSet, hY'map]
    exact hne
  have hsub_init : Y' ⊆ initFin := hall_init ⟨Y', hY'card⟩ hact
  apply hYnotX
  refine Finset.subset_inter ?_ hYK
  rw [← hY'map]
  exact Finset.map_subset_map.mpr hsub_init

/-- Core supported version of Lemma 8.6 (`lem:isolating a vertex`) when `|V(H)| ≥ 2k`:
given an `m`-isolated `k`-hypergraph `H` (`m < k`, `2k ≤ |V(H)|`) and a simple family `𝒮` for
`{H}`, there exists `G` with `SupportsFor H.verts G 𝒮` and `G.verts ⊆ H.verts` such that
`H + G` is pre-`(m + 1)`-isolated. -/
theorem lem_isolating_vertex_supported {D : Type*} [DecidableEq D] [Infinite D]
    {k d m : ℕ} (hmk : m < k) {H : Hypergraph D k d} {𝒮 : Set (Hypergraph D k d)}
    (hVcard : 2 * k ≤ H.verts.card) (hisol : H.IsMIsolated m)
    (h𝒮 : IsSimpleFamilyFor 𝒮 {H}) :
    ∃ G : Hypergraph D k d,
      SupportsFor H.verts G 𝒮 ∧ G.verts ⊆ H.verts ∧ (H + G).IsPreMIsolated (m + 1) := by
  have hk : 1 ≤ k := by omega
  let V : Finset D := H.verts
  let n : ℕ := V.card
  let r : ℕ := m + 1
  have hr : 1 ≤ r := Nat.succ_pos m
  have h2r : 2 * r ≤ n := by dsimp only [r, n, V]; omega
  -- Fix a linear ordering of `V` via a bijection `e : Fin n ≃ V`.
  let e : Fin n ≃ V := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  let emb : Fin n ↪ D := ⟨fun i => (e i).1, fun _ _ h => e.injective (Subtype.ext h)⟩
  have hemb_symm : ∀ (x : D) (hx : x ∈ V), emb (e.symm ⟨x, hx⟩) = x := fun x hx => by
    change (e (e.symm ⟨x, hx⟩)).1 = x
    rw [Equiv.apply_symm_apply]
  have himg_emb : Finset.univ.image emb = V := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, hemb_symm x hx⟩
  let liftSet : RSet n r → Finset D := fun L => L.1.map emb
  have hlift_sub : ∀ L : RSet n r, liftSet L ⊆ V := fun L x hx => by
    rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩; exact (e i).2
  have hlift_card : ∀ L : RSet n r, (liftSet L).card = r := fun L => by
    simp [liftSet, L.2]
  -- Downward closure of `{L : RSet n r | K.subWeight (liftSet L) ≠ 0}`.
  let active (K : Hypergraph D k d) : Finset (RSet n r) :=
    Finset.univ.filter (fun L : RSet n r => K.subWeight (liftSet L) ≠ 0)
  let downClosure (K : Hypergraph D k d) : Finset (RSet n r) :=
    Finset.univ.filter (fun Z : RSet n r => ∃ L ∈ active K, setLe Z L)
  -- Strong induction on `(downClosure K).card` for hypergraphs `K` reachable from `H`.
  suffices hrec : ∀ N : ℕ, ∀ K : Hypergraph D k d,
      K.verts ⊆ V → K.IsMIsolated m → IsSimpleFamilyFor 𝒮 {K} →
      (downClosure K).card ≤ N →
      ∃ G : Hypergraph D k d,
        SupportsFor V G 𝒮 ∧ G.verts ⊆ V ∧ (K + G).IsPreMIsolated r by
    exact hrec (downClosure H).card H Finset.Subset.rfl hisol h𝒮 le_rfl
  intro N
  induction N with
  | zero =>
    intro K hKV hKisol _ hdown0
    have hact_empty : active K = ∅ := by
      ext L
      simp only [Finset.notMem_empty, iff_false]
      intro hL
      have hmem : L ∈ downClosure K :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ L, L, hL, setLe_refl L⟩
      have hpos : 0 < (downClosure K).card := Finset.card_pos.mpr ⟨L, hmem⟩
      omega
    refine ⟨0, supportsFor_zero V 𝒮, Finset.empty_subset V, ?_⟩
    have hK0 : (K + 0).weight = K.weight := by ext e i; simp
    refine ⟨isMIsolated_of_weight_eq hKisol hK0.symm, ∅, Finset.empty_subset _, by simp, ?_⟩
    intro Y hYV hYc _
    rw [subWeight_eq_of_weight_eq hK0 Y]
    have hYV' : Y ⊆ V := hYV.trans (by simp [hKV])
    -- Pull `Y` back to `RSet n r`.
    let Y' : Finset (Fin n) := Finset.univ.filter (fun i => emb i ∈ Y)
    have hY'map : Y'.map emb = Y := by
      ext x
      simp only [Y', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hxY
        refine ⟨e.symm ⟨x, hYV' hxY⟩, ?_, hemb_symm x (hYV' hxY)⟩
        rw [hemb_symm x (hYV' hxY)]
        exact hxY
    have hY'card : Y'.card = r := by
      have := congrArg Finset.card hY'map
      simpa [hYc] using this
    by_contra hne
    have hmem : (⟨Y', hY'card⟩ : RSet n r) ∈ active K := by
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, liftSet, hY'map]
      exact hne
    rw [hact_empty] at hmem
    exact Finset.notMem_empty _ hmem
  | succ N ih =>
    intro K hKV hKisol h𝒮K hdown
    -- Check if there exists a maximal `L ∈ active K` admitting a disjoint `L'` with
    -- `∀ j, setNth L' j < setNth L j`.
    by_cases himpr : ∃ L ∈ active K, (∀ K' ∈ active K, setLe L K' → K' = L) ∧
        ∃ L' : RSet n r, Disjoint L'.1 L.1 ∧ ∀ j : Fin r, setNth L' j < setNth L j
    · rcases himpr with ⟨L, hL_act, hL_max, L', hdisjLL', hL'ltL⟩
      -- Obtain an `(r, K.subWeight (liftSet L))`-simple hypergraph in `𝒮`, re-embedded in `V`
      -- with `α' = emb ∘ setNth L` and `β' = emb ∘ setNth L'`.
      have hLsubK : liftSet L ⊆ K.verts := by
        by_contra hnot
        have hw0 : K.subWeight (liftSet L) = 0 := subWeight_eq_zero_of_not_subset K hnot
        exact (Finset.mem_filter.mp hL_act).2 hw0
      have hw_mem :
          K.subWeight (liftSet L) ∈ zSums (levelWeights ({K} : Set (Hypergraph D k d)) r) :=
        mem_zSums_of_mem ⟨K, Set.mem_singleton K, liftSet L, hLsubK, hlift_card L, rfl⟩
      obtain ⟨S₀, hS₀𝒮, hS₀simp⟩ := h𝒮K.2 r (by omega) (K.subWeight (liftSet L)) hw_mem
      let α' : Fin r → D := fun j => emb (setNth L j)
      let β' : Fin r → D := fun j => emb (setNth L' j)
      have hα' : Function.Injective α' := emb.injective.comp (setNth L).injective
      have hβ' : Function.Injective β' := emb.injective.comp (setNth L').injective
      have himgA' : Finset.univ.image α' = liftSet L := by
        ext x
        simp only [α', liftSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · rintro ⟨j, rfl⟩; exact ⟨setNth L j, setNth_mem L j, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          rcases (mem_iff_exists_setNth L).mp hi with ⟨j, rfl⟩
          exact ⟨j, rfl⟩
      have himgB' : Finset.univ.image β' = liftSet L' := by
        ext x
        simp only [β', liftSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · rintro ⟨j, rfl⟩; exact ⟨setNth L' j, setNth_mem L' j, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          rcases (mem_iff_exists_setNth L').mp hi with ⟨j, rfl⟩
          exact ⟨j, rfl⟩
      have hdisjA'B' : Disjoint (Finset.univ.image α') (Finset.univ.image β') := by
        rw [himgA', himgB']
        change Disjoint (L.1.map emb) (L'.1.map emb)
        rw [Finset.disjoint_map]
        exact hdisjLL'.symm
      obtain ⟨π, C', hSsubV, hwS⟩ := isSimple_reembed hk hS₀simp hVcard hα' hβ' hdisjA'B'
        (himgA' ▸ hlift_sub L) (himgB' ▸ hlift_sub L')
      let S : Hypergraph D k d := S₀.permAct π
      have hS_eq : S ∈ eqClass 𝒮 := ⟨S₀, hS₀𝒮, isEquivalent_permAct π S₀⟩
      have hS_simp : IsSimple r (K.subWeight (liftSet L)) S := ⟨by omega, α', β', C', hwS⟩
      let K' : Hypergraph D k d := K - S
      have hK'V : K'.verts ⊆ V := Finset.union_subset hKV hSsubV
      have hK'isol : K'.IsMIsolated m :=
        isMIsolated_sub hKisol (isSimple_isMIsolated_of_succ hS_simp)
      have h𝒮K' : IsSimpleFamilyFor 𝒮 {K'} :=
        lem_adding_simple_graphs h𝒮K (neg_inZSums (mem_inZSums hS_eq))
      -- Every `M : RSet n r` with `S.subWeight (liftSet M) ≠ 0` satisfies `setLe M L`.
      have hS_support_le : ∀ M : RSet n r, S.subWeight (liftSet M) ≠ 0 → setLe M L := by
        intro M hMne
        have hMsub : liftSet M ⊆ S.verts := by
          by_contra hnot; exact hMne (subWeight_eq_zero_of_not_subset S hnot)
        have hex_c : ∃ c : Fin r → Bool, liftSet M = simpleTransversal α' β' c := by
          by_contra hnot
          push Not at hnot
          exact hMne (hwS.2.2.2.2.2.2.2.2.1 (liftSet M) hMsub (hlift_card M) hnot)
        rcases hex_c with ⟨c, hc⟩
        let f : Fin r → Fin n := fun j => if c j then setNth L' j else setNth L j
        have hf_inj : Function.Injective f := by
          intro i j hij
          cases hci : c i <;> cases hcj : c j <;>
            simp only [f, hci, hcj, Bool.false_eq_true, ↓reduceIte] at hij
          · exact (setNth L).injective hij
          · exfalso
            exact Finset.disjoint_left.mp hdisjLL' (setNth_mem L' j) (hij ▸ setNth_mem L i)
          · exfalso
            exact Finset.disjoint_left.mp hdisjLL' (setNth_mem L' i) (hij.symm ▸ setNth_mem L j)
          · exact (setNth L').injective hij
        have hf_img : Finset.univ.image f = M.1 := by
          ext x
          have hmem := Finset.ext_iff.mp hc (emb x)
          simp only [liftSet, simpleTransversal_eq, Finset.mem_map, Finset.mem_image,
            Finset.mem_univ, true_and, α', β', f] at hmem ⊢
          constructor
          · rintro ⟨j, rfl⟩
            have h1 : ∃ j', (if c j' then emb (setNth L' j') else emb (setNth L j')) =
                emb (if c j then setNth L' j else setNth L j) := ⟨j, by cases c j <;> rfl⟩
            rcases hmem.mpr h1 with ⟨y, hy, hyx⟩
            exact (emb.injective hyx) ▸ hy
          · intro hxM
            rcases hmem.mp ⟨x, hxM, rfl⟩ with ⟨j, hj⟩
            have hj' : emb (if c j then setNth L' j else setNth L j) = emb x := by
              cases hcj : c j <;> simpa [hcj] using hj
            exact ⟨j, emb.injective hj'⟩
        exact setLe_of_exists_inj f hf_inj hf_img (fun j => by
          dsimp only [f]
          cases c j
          · exact le_rfl
          · exact le_of_lt (hL'ltL j))
      -- Show `downClosure K' ⊂ downClosure K`, strictly decreasing cardinality!
      have hdown_sub : downClosure K' ⊆ downClosure K := by
        intro Z hZ
        rcases (Finset.mem_filter.mp hZ).2 with ⟨M, hM_act, hZM⟩
        have hMne : K'.subWeight (liftSet M) ≠ 0 := (Finset.mem_filter.mp hM_act).2
        rw [subWeight_sub] at hMne
        by_cases hKM : K.subWeight (liftSet M) ≠ 0
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ Z, M,
            Finset.mem_filter.mpr ⟨Finset.mem_univ M, hKM⟩, hZM⟩
        · push Not at hKM
          have hSM : S.subWeight (liftSet M) ≠ 0 := by
            intro h0; apply hMne; simp [hKM, h0]
          have hML : setLe M L := hS_support_le M hSM
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ Z, L, hL_act, setLe_trans hZM hML⟩
      have hL_in : L ∈ downClosure K :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ L, L, hL_act, setLe_refl L⟩
      have hL_not_in : L ∉ downClosure K' := by
        intro hLin
        rcases (Finset.mem_filter.mp hLin).2 with ⟨M, hM_act, hLM⟩
        have hMne : K'.subWeight (liftSet M) ≠ 0 := (Finset.mem_filter.mp hM_act).2
        rw [subWeight_sub] at hMne
        by_cases hML_eq : M = L
        · subst hML_eq
          have hSL : S.subWeight (liftSet M) = K.subWeight (liftSet M) := by
            have htrans := hwS.2.2.2.2.2.2.2.1 (fun _ => false)
            rw [simpleTransversal_false, himgA'] at htrans
            simpa using htrans
          exact hMne (by rw [hSL, sub_self])
        · by_cases hKM : K.subWeight (liftSet M) ≠ 0
          · exact hML_eq (hL_max M (Finset.mem_filter.mpr ⟨Finset.mem_univ M, hKM⟩) hLM)
          · push Not at hKM
            have hSM : S.subWeight (liftSet M) ≠ 0 := by
              intro h0; apply hMne; simp [hKM, h0]
            exact hML_eq (setLe_antisymm (hS_support_le M hSM) hLM)
      have hcard_lt : (downClosure K').card < (downClosure K).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hdown_sub, fun heq =>
          hL_not_in (heq ▸ hL_in)⟩)
      obtain ⟨G', hG'supp, hG'V, hG'pre⟩ := ih K' hK'V hK'isol h𝒮K' (by omega)
      refine ⟨G' - S, supportsFor_sub hG'supp (supportsFor_of_mem hS_eq hSsubV),
        Finset.union_subset hG'V hSsubV, ?_⟩
      -- `(K + (G' - S)).weight = (K' + G').weight`.
      have hweq : (K' + G').weight = (K + (G' - S)).weight := by
        ext e i
        simp only [K', add_weight, sub_weight, Pi.add_apply, Pi.sub_apply]
        abel
      rcases hG'pre with ⟨h1, X, hXV, hXc, h2⟩
      refine ⟨isMIsolated_of_weight_eq h1 hweq, X, ?_, hXc, ?_⟩
      · intro x hx
        have hmem := hXV hx
        simp only [K', add_verts, sub_verts, Finset.mem_union] at hmem ⊢
        rcases hmem with (hK | hS) | hG'
        · exact Or.inl hK
        · exact Or.inr (Or.inr hS)
        · exact Or.inr (Or.inl hG')
      · intro Y _ hYc hYX
        rw [← subWeight_eq_of_weight_eq hweq Y]
        by_cases hYK' : Y ⊆ (K' + G').verts
        · exact h2 Y hYK' hYc hYX
        · exact subWeight_eq_zero_of_not_subset _ hYK'
    · -- Reduced form: no maximal `L ∈ active K` has a disjoint `L' < L`.
      have hKpre : K.IsPreMIsolated r :=
        lem_isolating_vertex_reduced hmk h2r e hKV hKisol
          (fun L hL hmax L' hd hlt => himpr ⟨L, hL, hmax, L', hd, hlt⟩)
      refine ⟨0, supportsFor_zero V 𝒮, Finset.empty_subset V, ?_⟩
      have hK0 : (K + 0).weight = K.weight := by ext e' i; simp
      rcases hKpre with ⟨h1, X, hXV, hXc, h2⟩
      refine ⟨isMIsolated_of_weight_eq h1 hK0.symm, X, hXV.trans (by simp), hXc, ?_⟩
      intro Y hYK0 hYc hYnotX
      rw [subWeight_eq_of_weight_eq hK0 Y]
      exact h2 Y (by simpa using hYK0) hYc hYnotX

/-- **Lemma 8.6 (`lem:isolating a vertex`)**: Let `H` be an `m`-isolated `k`-hypergraph (`m < k`)
and `𝒮` a simple family for `{H}`. Then there exists `G ∈ ℤ-Sums(Eq(𝒮))` such that `H + G` is
pre-`(m + 1)`-isolated; moreover, if `|V(H)| ≥ 2k`, then `V(H)` supports `G` for `𝒮`. -/
theorem lem_isolating_vertex {D : Type*} [DecidableEq D] [Infinite D]
    {k d m : ℕ} (hmk : m < k) {H : Hypergraph D k d} {𝒮 : Set (Hypergraph D k d)}
    (hisol : H.IsMIsolated m) (h𝒮 : IsSimpleFamilyFor 𝒮 {H}) :
    ∃ G : Hypergraph D k d,
      InZSums (eqClass 𝒮) G ∧ (H + G).IsPreMIsolated (m + 1) ∧
      (2 * k ≤ H.verts.card → SupportsFor H.verts G 𝒮) := by
  by_cases hV : 2 * k ≤ H.verts.card
  · obtain ⟨G, hGsupp, _, hpre⟩ := lem_isolating_vertex_supported hmk hV hisol h𝒮
    exact ⟨G, supportsFor_inZSums hGsupp, hpre, fun _ => hGsupp⟩
  · -- Pad `H` with isolated vertices to size `2k`.
    obtain ⟨V, hHV, hVcard⟩ := exists_superset_card H.verts (2 * k)
    let H' : Hypergraph D k d := H.padVerts V hHV
    have hH'isol : H'.IsMIsolated m := isMIsolated_of_weight_eq hisol rfl
    have h𝒮H' : IsSimpleFamilyFor 𝒮 {H'} := by
      refine ⟨h𝒮.1, fun l hl g hg => h𝒮.2 l hl g ?_⟩
      have hsub : levelWeights ({H'} : Set (Hypergraph D k d)) l ⊆
          zSums (levelWeights ({H} : Set (Hypergraph D k d)) l) := by
        rintro w ⟨K, hK, X, _, hXc, rfl⟩
        rw [Set.mem_singleton_iff] at hK; subst hK
        rw [subWeight_eq_of_weight_eq (padVerts_weight H V hHV) X]
        by_cases hXH : X ⊆ H.verts
        · exact mem_zSums_of_mem ⟨H, Set.mem_singleton H, X, hXH, hXc, rfl⟩
        · rw [subWeight_eq_zero_of_not_subset H hXH]; exact zero_mem_zSums _
      have h1 := zSums_mono hsub
      rw [zSums_zSums] at h1
      exact h1 hg
    obtain ⟨G, hGsupp, _, hpre⟩ :=
      lem_isolating_vertex_supported hmk (by simp [H', hVcard]) hH'isol h𝒮H'
    refine ⟨G, supportsFor_inZSums hGsupp, ?_, fun hle => absurd hle hV⟩
    -- `(H + G).weight = (H' + G).weight`.
    have hweq : (H' + G).weight = (H + G).weight := by
      ext e i; simp [H']
    rcases hpre with ⟨h1, X, hXV, hXc, h2⟩
    refine ⟨isMIsolated_of_weight_eq h1 hweq, X ∩ (H + G).verts, Finset.inter_subset_right,
      (Finset.card_le_card Finset.inter_subset_left).trans hXc, ?_⟩
    intro Y hYHG hYc hYnot
    rw [← subWeight_eq_of_weight_eq hweq Y]
    have hYH'G : Y ⊆ (H' + G).verts := hYHG.trans (Finset.union_subset_union_left hHV)
    apply h2 Y hYH'G hYc
    intro hYX
    exact hYnot (Finset.subset_inter hYX hYHG)

/-! ### Theorem 8.2 (`th:expresibility with simple`) -/

/-- **Theorem 8.2 (`th:expresibility with simple`)**: Let `H` be a `k`-hypergraph (`k ≥ 1`) and
let `𝒮` be a simple family for `{H}`. Then `H ∈ ℤ-Sums(Eq(𝒮))`; moreover, if `|V(H)| ≥ 2k`
(i.e. `|V(H)| > 2k - 1`), then `V(H)` supports `H` for `𝒮`. -/
theorem th_expressibility_with_simple {D : Type*} [DecidableEq D] [Infinite D]
    {k d : ℕ} (hk : 1 ≤ k) {H : Hypergraph D k d} {𝒮 : Set (Hypergraph D k d)}
    (h𝒮 : IsSimpleFamilyFor 𝒮 {H}) :
    InZSums (eqClass 𝒮) H ∧ (2 * k ≤ H.verts.card → SupportsFor H.verts H 𝒮) := by
  -- First prove the supported version for any `K` with `2 * k ≤ K.verts.card`.
  have hmain : ∀ K : Hypergraph D k d, 2 * k ≤ K.verts.card → IsSimpleFamilyFor 𝒮 {K} →
      SupportsFor K.verts K 𝒮 := by
    intro K hKV h𝒮K
    -- Inductively build `G_j` for `j = 0, …, k` such that `K - G_j` is `j`-isolated,
    -- `SupportsFor K.verts G_j 𝒮`, and `G_j.verts ⊆ K.verts`.
    have hind : ∀ j ≤ k, ∃ G : Hypergraph D k d,
        SupportsFor K.verts G 𝒮 ∧ G.verts ⊆ K.verts ∧ (K - G).IsMIsolated j := by
      intro j
      induction j with
      | zero =>
        intro _
        have h0mem : K.subWeight ∅ ∈ zSums (levelWeights ({K} : Set (Hypergraph D k d)) 0) :=
          mem_zSums_of_mem ⟨K, Set.mem_singleton K, ∅, Finset.empty_subset _, rfl, rfl⟩
        obtain ⟨S₀, hS₀𝒮, hS₀simp⟩ := h𝒮K.2 0 (Nat.zero_le k) (K.subWeight ∅) h0mem
        let α0 : Fin 0 → D := Fin.elim0
        obtain ⟨π, C', hSsub, hwS⟩ := isSimple_reembed hk hS₀simp hKV
          (α' := α0) (β' := α0) (fun i => i.elim0) (fun i => i.elim0)
          (by simp) (by simp) (by simp)
        let S : Hypergraph D k d := S₀.permAct π
        refine ⟨S, supportsFor_of_mem ⟨S₀, hS₀𝒮, isEquivalent_permAct π S₀⟩ hSsub, hSsub, ?_⟩
        intro X _ hX0
        have hXe : X = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hX0)
        subst hXe
        rw [subWeight_sub]
        have hS0 : S.subWeight ∅ = K.subWeight ∅ := by
          have htr := hwS.2.2.2.2.2.2.2.1 (fun i => i.elim0)
          have hempty : simpleTransversal α0 α0 (fun i => i.elim0) = ∅ := by
            ext x; simp [simpleTransversal_eq]
          rw [hempty] at htr
          simpa using htr
        rw [hS0, sub_self]
      | succ j ih =>
        intro hjk
        obtain ⟨Gj, hGjsupp, hGjV, hGjisol⟩ := ih (by omega)
        have hKGj_verts : (K - Gj).verts = K.verts := by
          rw [sub_verts, Finset.union_eq_left.mpr hGjV]
        have h𝒮KGj : IsSimpleFamilyFor 𝒮 {K - Gj} :=
          lem_adding_simple_graphs h𝒮K (neg_inZSums (supportsFor_inZSums hGjsupp))
        obtain ⟨Gstep, hGstepsupp, hGstepV, hpre⟩ :=
          lem_isolating_vertex_supported (by omega) (by rw [hKGj_verts]; exact hKV) hGjisol h𝒮KGj
        rw [hKGj_verts] at hGstepsupp hGstepV
        have hisol_succ : ((K - Gj) + Gstep).IsMIsolated (j + 1) :=
          lem_small_isolated_vanish (Nat.succ_pos j) hjk hpre
        refine ⟨Gj - Gstep, supportsFor_sub hGjsupp hGstepsupp,
          Finset.union_subset hGjV hGstepV, ?_⟩
        have hweq : ((K - Gj) + Gstep).weight = (K - (Gj - Gstep)).weight := by
          ext e i; simp only [add_weight, sub_weight, Pi.add_apply, Pi.sub_apply]; abel
        exact isMIsolated_of_weight_eq hisol_succ hweq
    obtain ⟨Gk, hGksupp, _, hGkisol⟩ := hind k le_rfl
    have hzero : (K - Gk).weight = 0 := isMIsolated_k_weight_eq_zero hGkisol
    have hweq : Gk.weight = K.weight := by
      ext e i
      have h := congrFun (congrFun hzero e) i
      simp only [sub_weight, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h
      exact h.symm
    exact supportsFor_of_weight_eq hGksupp hweq
  refine ⟨?_, fun hV => hmain H hV h𝒮⟩
  -- For the general `InZSums` conclusion, pad `H` to size `max H.verts.card (2 * k)`.
  obtain ⟨V, hHV, hVcard⟩ := exists_superset_card H.verts (2 * k)
  let H' : Hypergraph D k d := H.padVerts V hHV
  have h𝒮H' : IsSimpleFamilyFor 𝒮 {H'} := by
    refine ⟨h𝒮.1, fun l hl g hg => h𝒮.2 l hl g ?_⟩
    have hsub : levelWeights ({H'} : Set (Hypergraph D k d)) l ⊆
        zSums (levelWeights ({H} : Set (Hypergraph D k d)) l) := by
      rintro w ⟨K, hK, X, _, hXc, rfl⟩
      rw [Set.mem_singleton_iff] at hK; subst hK
      rw [subWeight_eq_of_weight_eq (padVerts_weight H V hHV) X]
      by_cases hXH : X ⊆ H.verts
      · exact mem_zSums_of_mem ⟨H, Set.mem_singleton H, X, hXH, hXc, rfl⟩
      · rw [subWeight_eq_zero_of_not_subset H hXH]; exact zero_mem_zSums _
    have h1 := zSums_mono hsub
    rw [zSums_zSums] at h1
    exact h1 hg
  have hsupp' := hmain H' (by simp [H', hVcard]) h𝒮H'
  exact inZSums_of_weight_eq (supportsFor_inZSums hsupp') (padVerts_weight H V hHV)

end Hypergraph

end Papers.arxiv_2109_03025
