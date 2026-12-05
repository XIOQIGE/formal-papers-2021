module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Shumyatsky, "Bounded conjugacy
   classes, commutators, and approximate subgroups", arXiv:2102.11857,
   https://arxiv.org/abs/2102.11857, DOI: https://doi.org/10.1093/qmath/haab049. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11857.Preliminaries

import TauCeti.GroupTheory.Commutator

/-!
# Bounded Conjugacy Classes, Commutators, and Approximate Subgroups: Section 4 Lemmas

This module extracts the Section 4 commutator-normality helpers, symmetric commutator-conjugate
cover lemmas, and the proofs of `` and `` from Pavel Shumyatsky's paper
*Bounded conjugacy classes, commutators, and approximate subgroups* (`arXiv:2102.11857`), proved
under standard Lean axioms.

## Main declarations

- Commutator-normality inclusions:
  `Papers.arxiv_2102_11857.commutator_zpowers_le_iff_forall`,
  `Papers.arxiv_2102_11857.commutator_zpowers_mul_le`,
  `Papers.arxiv_2102_11857.commutator_zpowers_inv_le`,
  `Papers.arxiv_2102_11857.commutator_zpowers_conj_le_iff`,
  `Papers.arxiv_2102_11857.commutator_commutator_le_iff`,
  `Papers.arxiv_2102_11857.commutator_top_zpowers_le_iff`.
- Commutator conjugate set and word-bounded conjugacy-class covers:
  `Papers.arxiv_2102_11857.commutatorConjSet_normal`,
  `Papers.arxiv_2102_11857.commutatorConjSet_closure`,
  `Papers.arxiv_2102_11857.commutatorConjSet_conjClass`,
  `Papers.arxiv_2102_11857.commutatorConjSet_symm`,
  `Papers.arxiv_2102_11857.exists_conj_cover_and_centralizer_of_symm_gen`.
- Single-element commutator bound (``):
  `Papers.arxiv_2102_11857.singleCommutatorBound`,
  `Papers.arxiv_2102_11857.singleCommutatorBound_def`,
  `Papers.arxiv_2102_11857.one_le_singleCommutatorBound`,
  `Papers.arxiv_2102_11857.finite_and_card_commutator_commutator_top_zpowers_le`,
  `Papers.arxiv_2102_11857.exists_card_commutator_commutator_top_zpowers_le`.
- Closure factorization and `H`-conjugacy class bound (``):
  `Papers.arxiv_2102_11857.closure_subset_closure_mul_self`,
  `Papers.arxiv_2102_11857.conjClass_commutator_closure_finite_and_ncard_le`.

## Source correspondence

- `main.tex` (`arXiv:2102.11857`), Section 4:
  - `` — `Papers.arxiv_2102_11857.singleCommutatorBound`,
    `Papers.arxiv_2102_11857.singleCommutatorBound_def`,
    `Papers.arxiv_2102_11857.one_le_singleCommutatorBound`,
    `Papers.arxiv_2102_11857.finite_and_card_commutator_commutator_top_zpowers_le`,
    `Papers.arxiv_2102_11857.exists_card_commutator_commutator_top_zpowers_le`.
  - `` —
    `Papers.arxiv_2102_11857.conjClass_commutator_closure_finite_and_ncard_le`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2102_11857

public section

open Subgroup
open scoped Nat Pointwise commutatorElement

section CommutatorNormalHelpers

variable {G : Type*} [Group G]

private lemma commutatorElement_mul_right_eq (g u v : G) :
    ⁅g, u * v⁆ = ⁅g, u⁆ * (u * ⁅g, v⁆ * u⁻¹) := by
  rw [commutatorElement_mul_right_eq_mul_conj]
  simp only [mul_assoc]

/-- For a normal subgroup `N`, `[H, zpowers u] ≤ N` if and only if `⁅h, u⁆ ∈ N` for all
`h ∈ H`. -/
theorem commutator_zpowers_le_iff_forall {H N : Subgroup G} [N.Normal] {u : G} :
    ⁅H, zpowers u⁆ ≤ N ↔ ∀ h ∈ H, ⁅h, u⁆ ∈ N := by
  refine ⟨fun hle h hh ↦ hle (commutator_mem_commutator hh (mem_zpowers u)), fun hmem ↦ ?_⟩
  rw [zpowers_eq_closure, TauCeti.commutator_closure_le_iff]
  intro h hh z hz
  exact Set.mem_singleton_iff.mp hz ▸ hmem h hh

/-- For a normal subgroup `N`, if `[H, zpowers u] ≤ N` and `[H, zpowers v] ≤ N`, then
`[H, zpowers (u * v)] ≤ N`. -/
theorem commutator_zpowers_mul_le {H N : Subgroup G} [hN : N.Normal] {u v : G}
    (hu : ⁅H, zpowers u⁆ ≤ N) (hv : ⁅H, zpowers v⁆ ≤ N) :
    ⁅H, zpowers (u * v)⁆ ≤ N := by
  rw [commutator_zpowers_le_iff_forall] at hu hv ⊢
  intro h hh
  rw [commutatorElement_mul_right_eq]
  exact N.mul_mem (hu h hh) (hN.conj_mem _ (hv h hh) u)

/-- For a normal subgroup `N`, if `[H, zpowers u] ≤ N`, then `[H, zpowers u⁻¹] ≤ N`. -/
theorem commutator_zpowers_inv_le {H N : Subgroup G} [hN : N.Normal] {u : G}
    (hu : ⁅H, zpowers u⁆ ≤ N) :
    ⁅H, zpowers u⁻¹⁆ ≤ N := by
  rw [commutator_zpowers_le_iff_forall] at hu ⊢
  intro h hh
  rw [commutatorElement_inv_right, ← commutatorElement_inv]
  simpa only [inv_inv] using hN.conj_mem _ (N.inv_mem (hu h hh)) u⁻¹

/-- When `H` and `N` are normal subgroups of `G`, `[H, zpowers (g * u * g⁻¹)] ≤ N` if and only
if `[H, zpowers u] ≤ N`. -/
theorem commutator_zpowers_conj_le_iff {H N : Subgroup G} [hH : H.Normal] [hN : N.Normal]
    (g u : G) :
    ⁅H, zpowers (g * u * g⁻¹)⁆ ≤ N ↔ ⁅H, zpowers u⁆ ≤ N := by
  have hdir : ∀ c x : G, ⁅H, zpowers x⁆ ≤ N → ⁅H, zpowers (c * x * c⁻¹)⁆ ≤ N := by
    intro c x hx
    rw [commutator_zpowers_le_iff_forall] at hx ⊢
    intro h hh
    have hid : ⁅h, c * x * c⁻¹⁆ = c * ⁅c⁻¹ * h * c, x⁆ * c⁻¹ := by
      simp only [commutatorElement_def]; group
    rw [hid]
    have hch : c⁻¹ * h * c ∈ H := by simpa only [inv_inv] using hH.conj_mem h hh c⁻¹
    exact hN.conj_mem _ (hx _ hch) c
  refine ⟨fun hconj ↦ ?_, hdir g u⟩
  have hback := hdir g⁻¹ (g * u * g⁻¹) hconj
  rwa [show g⁻¹ * (g * u * g⁻¹) * (g⁻¹)⁻¹ = u by group] at hback

/-- For a normal subgroup `N`, `[H, [U, B]] ≤ N` if and only if `[H, zpowers ⁅u, b⁆] ≤ N` for
all `u ∈ U` and `b ∈ B`. -/
theorem commutator_commutator_le_iff {H U B N : Subgroup G} [N.Normal] :
    ⁅H, ⁅U, B⁆⁆ ≤ N ↔ ∀ u ∈ U, ∀ b ∈ B, ⁅H, zpowers ⁅u, b⁆⁆ ≤ N := by
  rw [commutator_def U B, TauCeti.commutator_closure_le_iff]
  simp_rw [commutator_zpowers_le_iff_forall]
  constructor
  · exact fun h u hu b hb x hx ↦ h x hx ⁅u, b⁆ ⟨u, hu, b, hb, rfl⟩
  · rintro h x hx _ ⟨u, hu, b, hb, rfl⟩
    exact h u hu b hb x hx

/-- For a normal subgroup `N`, `[H, [G, zpowers y]] ≤ N` if and only if
`[H, zpowers ⁅g, y⁆] ≤ N` for all `g : G`. -/
theorem commutator_top_zpowers_le_iff {H N : Subgroup G} [N.Normal] {y : G} :
    ⁅H, ⁅(⊤ : Subgroup G), zpowers y⁆⁆ ≤ N ↔ ∀ g : G, ⁅H, zpowers ⁅g, y⁆⁆ ≤ N := by
  rw [commutator_zpowers_eq_closure ⊤ (by rw [normalizer_eq_top]; trivial),
    TauCeti.commutator_closure_le_iff]
  simp_rw [commutator_zpowers_le_iff_forall]
  constructor
  · exact fun h g x hx ↦ h x hx ⁅g, y⁆ ⟨g, mem_top g, rfl⟩
  · rintro h x hx _ ⟨g, -, rfl⟩
    exact h g x hx

end CommutatorNormalHelpers

section GeneratorSetAndWordCover

variable {G : Type*} [Group G]

/-- The set of all `G`-conjugates of commutators `⁅g, a⁆` (`g ∈ G`, `a ∈ A`) is invariant under
conjugation by elements of `G`. -/
theorem commutatorConjSet_normal (A : Set G) :
    ∀ x ∈ Group.conjugatesOfSet {c : G | ∃ g : G, ∃ a ∈ A, ⁅g, a⁆ = c},
      ∀ g : G,
        g * x * g⁻¹ ∈ Group.conjugatesOfSet {c : G | ∃ g : G, ∃ a ∈ A, ⁅g, a⁆ = c} := by
  intro x hx g
  rw [Group.mem_conjugatesOfSet_iff] at hx ⊢
  obtain ⟨c, hc, hcx⟩ := hx
  exact ⟨c, hc, hcx.trans (isConj_iff.mpr ⟨g, rfl⟩)⟩

/-- The subgroup generated by all `G`-conjugates of commutators `⁅g, a⁆` (`g ∈ G`, `a ∈ A`)
equals `[G, ⟨A⟩]`. -/
theorem commutatorConjSet_closure (A : Set G) :
    closure (Group.conjugatesOfSet {c : G | ∃ g : G, ∃ a ∈ A, ⁅g, a⁆ = c}) =
      ⁅(⊤ : Subgroup G), closure A⁆ := by
  have hH_norm : (⁅(⊤ : Subgroup G), closure A⁆).Normal := commutator_top_normal (closure A)
  refine le_antisymm ?_ ?_
  · rw [closure_le]
    intro x hx
    rw [Group.mem_conjugatesOfSet_iff] at hx
    obtain ⟨c, ⟨g, a, ha, rfl⟩, hcx⟩ := hx
    obtain ⟨u, rfl⟩ := isConj_iff.mp hcx
    exact hH_norm.conj_mem _ (commutator_mem_commutator (mem_top g) (subset_closure ha)) u
  · rw [commutator_top_closure_eq_closure]
    exact closure_mono fun c hc ↦ Group.mem_conjugatesOfSet_iff.mpr ⟨c, hc, IsConj.refl c⟩

/-- If every commutator `⁅g, a⁆` (`g ∈ G`, `a ∈ A`) has a finite `G`-conjugacy class of size at
most `n`, then the same bound holds for every `G`-conjugate of such a commutator. -/
theorem commutatorConjSet_conjClass {A : Set G} {n : ℕ}
    (hConj : ∀ g : G, ∀ a ∈ A,
      (ConjClasses.mk ⁅g, a⁆).carrier.Finite ∧ (ConjClasses.mk ⁅g, a⁆).carrier.ncard ≤ n) :
    ∀ x ∈ Group.conjugatesOfSet {c : G | ∃ g : G, ∃ a ∈ A, ⁅g, a⁆ = c},
      (ConjClasses.mk x).carrier.Finite ∧ (ConjClasses.mk x).carrier.ncard ≤ n := by
  intro x hx
  rw [Group.mem_conjugatesOfSet_iff] at hx
  obtain ⟨c, ⟨g, a, ha, rfl⟩, hcx⟩ := hx
  rw [ConjClasses.mk_eq_mk_iff_isConj.mpr hcx.symm]
  exact hConj g a ha

/-- When `A` is symmetric (`A⁻¹ = A`), the set of all `G`-conjugates of commutators `⁅g, a⁆`
(`g ∈ G`, `a ∈ A`) is symmetric. -/
theorem commutatorConjSet_symm {A : Set G} (hSymm : A⁻¹ = A) :
    (Group.conjugatesOfSet {c : G | ∃ g : G, ∃ a ∈ A, ⁅g, a⁆ = c})⁻¹ =
      Group.conjugatesOfSet {c : G | ∃ g : G, ∃ a ∈ A, ⁅g, a⁆ = c} := by
  have hsub : ∀ y ∈ Group.conjugatesOfSet {c : G | ∃ g : G, ∃ a ∈ A, ⁅g, a⁆ = c},
      y⁻¹ ∈ Group.conjugatesOfSet {c : G | ∃ g : G, ∃ a ∈ A, ⁅g, a⁆ = c} := by
    intro y hy
    rw [Group.mem_conjugatesOfSet_iff] at hy ⊢
    obtain ⟨_, ⟨g, a, ha, rfl⟩, hcy⟩ := hy
    obtain ⟨u, rfl⟩ := isConj_iff.mp hcy
    refine ⟨⁅g, a⁻¹⁆, ⟨g, a⁻¹, hSymm ▸ Set.inv_mem_inv.mpr ha, rfl⟩, isConj_iff.mpr ⟨u * a, ?_⟩⟩
    simp only [commutatorElement_def]; group
  ext y
  exact ⟨fun hy ↦ inv_inv y ▸ hsub y⁻¹ hy, fun hy ↦ Set.mem_inv.mpr (inv_inv y ▸ hsub y hy)⟩

/-- Given a symmetric generating set `Y` of `H` with `G`-conjugacy classes of size at most `n` and
an element `x ∈ H` whose `H`-conjugacy class is finite of size `m ≤ n`, there exist
`b : Fin m → ↥H` covering `x^H` by left conjugation, each of `Y`-word length at most `m - 1`,
whose ambient centralizer has finite index at most `n ^ ((n - 1) * n)` in `G`. -/
theorem exists_conj_cover_and_centralizer_of_symm_gen {m n : ℕ} {H : Subgroup G}
    {Y : Set G} (hn : 1 ≤ n) (hm_le : m ≤ n) (hY_symm : Y⁻¹ = Y) (hY_gen : closure Y = H)
    (hY_conj : ∀ y ∈ Y, (ConjClasses.mk y).carrier.Finite ∧ (ConjClasses.mk y).carrier.ncard ≤ n)
    {x : G} (hxH : x ∈ H)
    (hx_fin : (ConjClasses.mk (⟨x, hxH⟩ : ↥H)).carrier.Finite)
    (hx_card : (ConjClasses.mk (⟨x, hxH⟩ : ↥H)).carrier.ncard = m) :
    ∃ b : Fin m → ↥H,
      (ConjClasses.mk (⟨x, hxH⟩ : ↥H)).carrier =
        (Set.range fun i : Fin m ↦ b i * ⟨x, hxH⟩ * (b i)⁻¹) ∧
      (∀ i : Fin m, Monoid.setWordLength Y (b i : G) ≤ m - 1) ∧
      (centralizer (Set.range fun i : Fin m ↦ (b i : G))).FiniteIndex ∧
      (centralizer (Set.range fun i : Fin m ↦ (b i : G))).index ≤ n ^ ((n - 1) * n) := by
  classical
  let YH : Set ↥H := Subtype.val ⁻¹' Y
  have hYH_symm : YH⁻¹ = YH := by
    ext ⟨y, _⟩
    exact show y⁻¹ ∈ Y ↔ y ∈ Y by rw [← Set.mem_inv, hY_symm]
  have hYH_gen : closure YH = ⊤ := by subst hY_gen; exact closure_closure_coe_preimage
  let xH : ↥H := ⟨x, hxH⟩
  let L : Subgroup ↥H := centralizer {xH}
  have hL_fin : L.FiniteIndex := (conjClass_finite_iff_centralizer_finiteIndex xH).mp hx_fin
  have hL_idx : L.index = m := by rw [← ConjClasses.ncard_carrier_mk xH, hx_card]
  let _ : Fintype (↥H ⧸ L) := L.fintypeQuotientOfFiniteIndex
  have hcard_Q : Fintype.card (↥H ⧸ L) = m := by
    rw [← Nat.card_eq_fintype_card, ← L.index_eq_card, hL_idx]
  let eQ : Fin m ≃ (↥H ⧸ L) := (Fintype.equivFinOfCardEq hcard_Q).symm
  choose rep hrep_coset hrep_len using fun q : ↥H ⧸ L ↦
    exists_mem_leftCoset_setWordLength_le L hYH_symm hYH_gen q.out
  let b : Fin m → ↥H := fun i ↦ rep (eQ i)
  have hb_cover : (ConjClasses.mk xH).carrier =
      Set.range fun i : Fin m ↦ b i * xH * (b i)⁻¹ := by
    ext z
    simp only [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff,
      Set.mem_range]
    constructor
    · rintro ⟨c, hc⟩
      have hz : z = c⁻¹ * xH * c := by rw [← hc]; group
      obtain ⟨i, hi⟩ := eQ.surjective ((c⁻¹ : ↥H) : ↥H ⧸ L)
      have hbi_eq : (b i : ↥H ⧸ L) = eQ i := by
        have hmem := hrep_coset (eQ i)
        rw [mem_leftCoset_iff, SetLike.mem_coe, ← QuotientGroup.eq] at hmem
        exact hmem.symm.trans (QuotientGroup.out_eq' (eQ i))
      have hdiff : (b i)⁻¹ * c⁻¹ ∈ L := QuotientGroup.eq.mp (hbi_eq.trans hi)
      have hcomm : Commute ((b i)⁻¹ * c⁻¹) xH := (mem_centralizer_iff.mp hdiff xH rfl).symm
      refine ⟨i, ?_⟩
      have hconj : ((b i)⁻¹ * c⁻¹) * xH * ((b i)⁻¹ * c⁻¹)⁻¹ = xH := by rw [hcomm.eq]; group
      calc
        b i * xH * (b i)⁻¹ = b i * (((b i)⁻¹ * c⁻¹) * xH * ((b i)⁻¹ * c⁻¹)⁻¹) * (b i)⁻¹ := by
          rw [hconj]
        _ = c⁻¹ * xH * c := by group
        _ = z := hz.symm
    · rintro ⟨i, rfl⟩
      exact ⟨(b i)⁻¹, by group⟩
  have hlen_bG : ∀ i : Fin m, Monoid.setWordLength Y (b i : G) ≤ m - 1 := by
    intro i
    have hsubmon : (Submonoid.closure YH : Set ↥H) = (closure YH : Set ↥H) :=
      submonoid_closure_eq_subgroup_closure_of_symm hYH_symm
    have hbi_mon : b i ∈ Submonoid.closure YH := by
      rw [← SetLike.mem_coe, hsubmon, SetLike.mem_coe, hYH_gen]; trivial
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hbi_mon
    rw [Monoid.isWordOver_iff] at hw
    have hwG : Monoid.IsWordOver Y (w.map Subtype.val) (b i : G) := by
      rw [Monoid.isWordOver_iff]
      refine ⟨fun y hy ↦ ?_, ?_⟩
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
        exact hw.1 u hu
      · rw [← H.coe_subtype, ← MonoidHom.map_list_prod H.subtype w, hw.2]
    exact (Monoid.setWordLength_le_length hwG).trans
      (by simpa only [List.length_map, hlen, hL_idx] using hrep_len (eQ i))
  have hbi_mem : ∀ i : Fin m, (b i : G) ∈ closure Y := fun i ↦ hY_gen ▸ (b i).2
  obtain ⟨hU_fin, hU_idx_m⟩ :=
    centralizer_finiteIndex_and_index_le_of_setWordLength_le hn hY_symm hY_conj hbi_mem hlen_bG
  refine ⟨b, hb_cover, hlen_bG, hU_fin, hU_idx_m.trans ?_⟩
  exact Nat.pow_le_pow_right hn (Nat.mul_le_mul (Nat.sub_le_sub_right hm_le 1) hm_le)

end GeneratorSetAndWordCover

section LemmaOne

/-- Explicit `n`-dependent upper bound for the order of `[H, [G, a]]` in ``, where
`H = [G, ⟨A⟩]`. -/
def singleCommutatorBound (n : ℕ) : ℕ :=
  (commutatorNormalClosureBound n) ^ ((n ^ ((n - 1) * n))! + 1)

/-- Unfolding of `singleCommutatorBound`. -/
lemma singleCommutatorBound_def (n : ℕ) :
    singleCommutatorBound n =
      (commutatorNormalClosureBound n) ^ ((n ^ ((n - 1) * n))! + 1) := by
  rfl

/-- `singleCommutatorBound n` is always at least `1`. -/
theorem one_le_singleCommutatorBound (n : ℕ) : 1 ≤ singleCommutatorBound n := by
  rw [singleCommutatorBound_def]
  exact Nat.one_le_pow _ _ (one_le_commutatorNormalClosureBound n)

/-- **Finite `n`-bounded order of `[H, [G, a]]` (``).** Let `A` be a subset of a group
`G` such that every commutator `⁅g, x⁆` (`g ∈ G`, `x ∈ A`) has a finite conjugacy class in `G` of
size at most `n`, and let `H = ⁅(⊤ : Subgroup G), closure A⁆`. Then for any `a ∈ A`, the subgroup
`⁅H, ⁅(⊤ : Subgroup G), zpowers a⁆⁆` is finite of order at most `singleCommutatorBound n`. -/
theorem finite_and_card_commutator_commutator_top_zpowers_le {n : ℕ} {G : Type*} [Group G]
    {A : Set G}
    (hConj : ∀ g : G, ∀ x ∈ A,
      (ConjClasses.mk ⁅g, x⁆).carrier.Finite ∧ (ConjClasses.mk ⁅g, x⁆).carrier.ncard ≤ n)
    {a : G} (ha : a ∈ A) :
    Finite ↥⁅⁅(⊤ : Subgroup G), closure A⁆, ⁅(⊤ : Subgroup G), zpowers a⁆⁆ ∧
      Nat.card ↥⁅⁅(⊤ : Subgroup G), closure A⁆, ⁅(⊤ : Subgroup G), zpowers a⁆⁆ ≤
        singleCommutatorBound n := by
  classical
  let H : Subgroup G := ⁅(⊤ : Subgroup G), closure A⁆
  have hH_norm : H.Normal := commutator_top_normal (closure A)
  let X : Set G := Group.conjugatesOfSet {c : G | ∃ g : G, ∃ x ∈ A, ⁅g, x⁆ = c}
  have hX_norm : ∀ y ∈ X, ∀ g : G, g * y * g⁻¹ ∈ X := commutatorConjSet_normal A
  have hX_gen : closure X = H := commutatorConjSet_closure A
  have hX_conj := commutatorConjSet_conjClass hConj
  let Y : Set G := X ∪ X⁻¹
  have hY_symm : Y⁻¹ = Y := by ext y; simp only [Y, Set.mem_inv, Set.mem_union, inv_inv, or_comm]
  have hY_gen : closure Y = H := by
    refine le_antisymm ?_ (hX_gen ▸ closure_mono Set.subset_union_left)
    rw [closure_le]
    rintro y (hy | hy)
    · exact hX_gen ▸ subset_closure hy
    · exact inv_inv y ▸ inv_mem (hX_gen ▸ subset_closure hy)
  have hY_conj :
      ∀ y ∈ Y, (ConjClasses.mk y).carrier.Finite ∧ (ConjClasses.mk y).carrier.ncard ≤ n := by
    rintro y (hy | hy)
    · exact hX_conj y hy
    · exact (conjClass_inv_finite_and_ncard_le_iff y n).mp (hX_conj y⁻¹ hy)
  have hga_H : ∀ g : G, ⁅g, a⁆ ∈ H :=
    fun g ↦ commutator_mem_commutator (mem_top g) (subset_closure ha)
  have hn : 1 ≤ n :=
    (Nat.succ_le_of_lt
      ((Set.ncard_pos (hConj 1 a ha).1).mpr ⟨⁅1, a⁆, ConjClasses.mem_carrier_mk⟩)).trans
      (hConj 1 a ha).2
  have hga_sub : ∀ g : G, (ConjClasses.mk (⟨⁅g, a⁆, hga_H g⟩ : ↥H)).carrier.Finite ∧
      (ConjClasses.mk (⟨⁅g, a⁆, hga_H g⟩ : ↥H)).carrier.ncard ≤ n := fun g ↦
    ⟨(conjClass_subgroup_finite_and_ncard_le H (hga_H g) (hConj g a ha).1).1,
      (conjClass_subgroup_finite_and_ncard_le H (hga_H g) (hConj g a ha).1).2.trans
        (hConj g a ha).2⟩
  obtain ⟨g₀, hm₀_le, hg₀_max⟩ :=
    exists_max_nat_image (fun g : G ↦ (ConjClasses.mk (⟨⁅g, a⁆, hga_H g⟩ : ↥H)).carrier.ncard)
      fun g ↦ (hga_sub g).2
  set m₀ : ℕ := (ConjClasses.mk (⟨⁅g₀, a⁆, hga_H g₀⟩ : ↥H)).carrier.ncard
  obtain ⟨b, hb_cover, _, hU_fin, hU_idx⟩ :=
    exists_conj_cover_and_centralizer_of_symm_gen hn hm₀_le hY_symm hY_gen hY_conj
      (hga_H g₀) (hga_sub g₀).1 rfl
  let U : Subgroup G := centralizer (Set.range fun i : Fin m₀ ↦ (b i : G))
  let U₀ : Subgroup G := U.normalCore
  have hU₀_norm : U₀.Normal := U.normalCore_normal
  have hU₀_fin : U₀.FiniteIndex := inferInstance
  have hU₀_idx : U₀.index ≤ (n ^ ((n - 1) * n))! :=
    U.index_normalCore_le_factorial_index.trans (Nat.factorial_le hU_idx)
  let N_sub : G → Subgroup G := fun g ↦
    normalClosure ((⁅H, zpowers ⁅g, a⁆⁆ : Subgroup G) : Set G)
  have hN_bound : ∀ g : G,
      Finite ↥(N_sub g) ∧ Nat.card ↥(N_sub g) ≤ commutatorNormalClosureBound n := fun g ↦ by
    have hmemX : ⁅g, a⁆ ∈ X :=
      Group.mem_conjugatesOfSet_iff.mpr ⟨⁅g, a⁆, ⟨g, a, ha, rfl⟩, .refl _⟩
    simpa only [hX_gen] using finite_and_card_normalClosure_commutator_le hX_norm hX_conj hmemX
  let T₀ : Subgroup G := N_sub g₀
  have hT₀_norm : T₀.Normal := normalClosure_normal
  have hU₀_comm : ∀ g ∈ U₀, ⁅H, zpowers ⁅g, a⁆⁆ ≤ T₀ := by
    intro g hgU₀
    have hga_U₀ : ⁅g, a⁆ ∈ U₀ := by
      have hid : ⁅g, a⁆ = g * (a * g⁻¹ * a⁻¹) := by simp only [commutatorElement_def]; group
      exact hid ▸ U₀.mul_mem hgU₀ (hU₀_norm.conj_mem _ (U₀.inv_mem hgU₀) a)
    let uG : G := g₀ * ⁅g, a⁆ * g₀⁻¹
    have hu_U : uG ∈ U := U.normalCore_le (hU₀_norm.conj_mem _ hga_U₀ g₀)
    let uH : ↥H := ⟨uG, hH_norm.conj_mem _ (hga_H g) g₀⟩
    let x₀H : ↥H := ⟨⁅g₀, a⁆, hga_H g₀⟩
    have hprod_eq : uH * x₀H = ⟨⁅g₀ * g, a⁆, hga_H (g₀ * g)⟩ :=
      Subtype.ext (commutatorElement_mul_left_eq_conj_mul g₀ g a).symm
    have hyx_fin : (ConjClasses.mk (uH * x₀H)).carrier.Finite := hprod_eq ▸ (hga_sub (g₀ * g)).1
    have hyx_card : (ConjClasses.mk (uH * x₀H)).carrier.ncard ≤ m₀ :=
      hprod_eq ▸ hg₀_max (g₀ * g)
    have huH_cent : uH ∈ centralizer (Set.range b) := by
      rw [mem_centralizer_iff]
      rintro _ ⟨i, rfl⟩
      exact Subtype.ext (mem_centralizer_iff.mp hu_U (b i : G) ⟨i, rfl⟩)
    have hmap : ⁅H, zpowers uG⁆ ≤ ⁅H, zpowers ⁅g₀, a⁆⁆ := by
      simpa only [map_commutator, Subgroup.map_top, H.range_subtype, MonoidHom.map_zpowers,
        H.coe_subtype] using map_mono (f := H.subtype)
          (commutator_top_zpowers_le_of_conj_cover rfl hyx_fin hyx_card hb_cover huH_cent)
    exact (commutator_zpowers_conj_le_iff g₀ ⁅g, a⁆).mp (hmap.trans subset_normalClosure)
  obtain ⟨C, -, hC_card, hC_cov⟩ := exists_finset_subset_covBySMul_subgroup Set.univ U₀
  obtain ⟨hSC_norm, -, hSC_fin, hSC_card'⟩ := finite_iSup_normal_and_card_pow_le C H N_sub
    (one_le_commutatorNormalClosureBound n) (hC_card.trans hU₀_idx)
    (fun c _ ↦ normalClosure_le_normal (commutator_le_left H _))
    (fun _ _ ↦ normalClosure_normal) (fun c _ ↦ hN_bound c)
  obtain ⟨hT₀_fin, hT₀_card⟩ := hN_bound g₀
  let N_all : Subgroup G := T₀ ⊔ ⨆ c ∈ C, N_sub c
  have hNall_norm : N_all.Normal := sup_normal T₀ _
  have hsub_Nall : ⁅H, ⁅(⊤ : Subgroup G), zpowers a⁆⁆ ≤ N_all := by
    rw [commutator_top_zpowers_le_iff]
    intro g
    obtain ⟨c, hcC, hgc⟩ := Set.mem_iUnion₂.mp (hC_cov (Set.mem_univ g))
    rw [mem_leftCoset_iff, SetLike.mem_coe] at hgc
    rw [show g = c * (c⁻¹ * g) from (mul_inv_cancel_left c g).symm,
      commutatorElement_mul_left_eq_conj_mul]
    have hx_le : ⁅H, zpowers (c * ⁅c⁻¹ * g, a⁆ * c⁻¹)⁆ ≤ N_all :=
      (commutator_zpowers_conj_le_iff c ⁅c⁻¹ * g, a⁆).mpr
        ((hU₀_comm _ hgc).trans le_sup_left)
    have hc_le : ⁅H, zpowers ⁅c, a⁆⁆ ≤ N_all :=
      (subset_normalClosure (s := ((⁅H, zpowers ⁅c, a⁆⁆ : Subgroup G) : Set G))).trans
        ((le_biSup N_sub hcC).trans le_sup_right)
    exact commutator_zpowers_mul_le hx_le hc_le
  obtain ⟨hfin, hcard⟩ := finite_le_sup_normal_and_card_le
    (normalClosure_le_normal (commutator_le_left H (zpowers ⁅g₀, a⁆)))
    hsub_Nall hT₀_card hSC_card'
  refine ⟨hfin, hcard.trans ?_⟩
  rw [singleCommutatorBound_def, pow_succ, mul_comm]

universe u

/-- Uniform existential form of ``: for every `n : ℕ`, there exists a uniform positive
bound `B` on the order of `⁅⁅(⊤ : Subgroup G), closure A⁆, ⁅(⊤ : Subgroup G), zpowers a⁆⁆` for
`a ∈ A` across all groups `G : Type u`. -/
theorem exists_card_commutator_commutator_top_zpowers_le (n : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧
      ∀ {G : Type u} [Group G] {A : Set G},
        (∀ g : G, ∀ x ∈ A,
          (ConjClasses.mk ⁅g, x⁆).carrier.Finite ∧ (ConjClasses.mk ⁅g, x⁆).carrier.ncard ≤ n) →
        ∀ {a : G}, a ∈ A →
          Finite ↥⁅⁅(⊤ : Subgroup G), closure A⁆, ⁅(⊤ : Subgroup G), zpowers a⁆⁆ ∧
            Nat.card
              ↥⁅⁅(⊤ : Subgroup G), closure A⁆, ⁅(⊤ : Subgroup G), zpowers a⁆⁆ ≤ B :=
  ⟨singleCommutatorBound n, one_le_singleCommutatorBound n,
    fun hConj _ ha ↦ finite_and_card_commutator_commutator_top_zpowers_le hConj ha⟩

end LemmaOne

section LemmaThree

/-- If `A` is a nonempty symmetric subset of a group `G` satisfying `A * A ⊆ E * A`, then the
subgroup generated by `A` is contained in `⟨E⟩ * A`. -/
theorem closure_subset_closure_mul_self {G : Type*} [Group G] {A E : Set G}
    (hA : A.Nonempty) (hSymm : A⁻¹ = A) (hCov : A * A ⊆ E * A) :
    (closure A : Set G) ⊆ (closure E : Set G) * A := by
  intro b hb
  have hsubmon : (Submonoid.closure A : Set G) = (closure A : Set G) :=
    submonoid_closure_eq_subgroup_closure_of_symm hSymm
  have hb_mon : b ∈ Submonoid.closure A := by rw [← SetLike.mem_coe, hsubmon]; exact hb
  have hact : ∀ z ∈ Submonoid.closure A,
      ∀ w ∈ (closure E : Set G) * A, w * z ∈ (closure E : Set G) * A := by
    intro z hz
    induction hz using Submonoid.closure_induction with
    | mem x hx =>
      rintro w ⟨u, huE, a₁, ha₁, rfl⟩
      obtain ⟨e, heE, a₂, ha₂, heq⟩ := Set.mem_mul.mp (hCov (Set.mul_mem_mul ha₁ hx))
      refine ⟨u * e, mul_mem huE (subset_closure heE), a₂, ha₂, ?_⟩
      dsimp only at heq ⊢
      rw [mul_assoc, heq, mul_assoc]
    | one =>
      intro w hw
      simpa only [mul_one] using hw
    | mul x y _ _ ihx ihy =>
      intro w hw
      rw [← mul_assoc]
      exact ihy (w * x) (ihx w hw)
  obtain ⟨a₀, ha₀⟩ := hA
  have ha₀_inv : a₀⁻¹ ∈ A := hSymm ▸ Set.inv_mem_inv.mpr ha₀
  obtain ⟨e₀, he₀, a₁, ha₁, heq₀⟩ := Set.mem_mul.mp (hCov (Set.mul_mem_mul ha₀ ha₀_inv))
  have h1_mem : (1 : G) ∈ (closure E : Set G) * A := by
    refine ⟨e₀, subset_closure he₀, a₁, ha₁, ?_⟩
    dsimp only at heq₀ ⊢
    rw [heq₀, mul_inv_cancel]
  simpa only [one_mul] using hact b hb_mon 1 h1_mem

private lemma conjClass_center_mul_eq {K : Type*} [Group K] {z x : K} (hz : z ∈ center K) :
    (ConjClasses.mk (z * x)).carrier = (z * ·) '' (ConjClasses.mk x).carrier := by
  have hcomm : ∀ k : K, k * z = z * k := fun k ↦ mem_center_iff.mp hz k
  ext y
  simp only [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff,
    Set.mem_image]
  constructor
  · rintro ⟨k, hk⟩
    have hy : y = k⁻¹ * (z * x) * k := by rw [← hk]; group
    refine ⟨k⁻¹ * x * k, ⟨k, by group⟩, ?_⟩
    calc
      z * (k⁻¹ * x * k) = (z * k⁻¹) * x * k := by group
      _ = (k⁻¹ * z) * x * k := by rw [hcomm k⁻¹]
      _ = y := by rw [hy]; group
  · rintro ⟨w, ⟨k, hw⟩, rfl⟩
    have hw' : w = k⁻¹ * x * k := by rw [← hw]; group
    refine ⟨k, ?_⟩
    calc
      k * (z * w) * k⁻¹ = (k * z) * w * k⁻¹ := by group
      _ = (z * k) * (k⁻¹ * x * k) * k⁻¹ := by rw [hcomm k, hw']
      _ = z * x := by group

/-- **Uniform `H`-conjugacy class bound on `[G, ⟨A⟩]` (``).** Suppose `A` is a
nonempty symmetric subset of `G` with `A * A ⊆ E * A`, `H = ⁅(⊤ : Subgroup G), closure A⁆`,
`⁅(⊤ : Subgroup G), closure E⁆` centralizes `H`, and every commutator `⁅g, a⁆` (`g ∈ G`, `a ∈ A`)
has a finite `H`-conjugacy class of size at most `m`. Then for every `g ∈ G` and `b ∈ closure A`,
`⁅g, b⁆` has a finite `H`-conjugacy class of size at most `m`. -/
theorem conjClass_commutator_closure_finite_and_ncard_le {m : ℕ} {G : Type*} [Group G]
    {A E : Set G} (hA : A.Nonempty) (hSymm : A⁻¹ = A) (hCov : A * A ⊆ E * A)
    (hE_cent : ⁅(⊤ : Subgroup G), closure E⁆ ≤
      centralizer ((⁅(⊤ : Subgroup G), closure A⁆ : Subgroup G) : Set G))
    (hm_bound : ∀ (g a : G) (ha : a ∈ A),
      (ConjClasses.mk (⟨⁅g, a⁆,
        commutator_mem_commutator (mem_top g) (subset_closure ha)⟩ :
          ↥⁅(⊤ : Subgroup G), closure A⁆)).carrier.Finite ∧
      (ConjClasses.mk (⟨⁅g, a⁆,
        commutator_mem_commutator (mem_top g) (subset_closure ha)⟩ :
          ↥⁅(⊤ : Subgroup G), closure A⁆)).carrier.ncard ≤ m)
    (g : G) {b : G} (hb : b ∈ closure A) :
    (ConjClasses.mk (⟨⁅g, b⁆, commutator_mem_commutator (mem_top g) hb⟩ :
        ↥⁅(⊤ : Subgroup G), closure A⁆)).carrier.Finite ∧
      (ConjClasses.mk (⟨⁅g, b⁆, commutator_mem_commutator (mem_top g) hb⟩ :
        ↥⁅(⊤ : Subgroup G), closure A⁆)).carrier.ncard ≤ m := by
  let H : Subgroup G := ⁅(⊤ : Subgroup G), closure A⁆
  have hH_norm : H.Normal := commutator_top_normal (closure A)
  obtain ⟨e, heE, a, haA, hbea⟩ :=
    Set.mem_mul.mp (closure_subset_closure_mul_self hA hSymm hCov hb)
  have hga_H : ⁅g, a⁆ ∈ H := commutator_mem_commutator (mem_top g) (subset_closure haA)
  have hx_H : e * ⁅g, a⁆ * e⁻¹ ∈ H := hH_norm.conj_mem _ hga_H e
  have hgb_H : ⁅g, b⁆ ∈ H := commutator_mem_commutator (mem_top g) hb
  have hgb_eq : ⁅g, b⁆ = ⁅g, e⁆ * (e * ⁅g, a⁆ * e⁻¹) := by
    rw [← hbea, commutatorElement_mul_right_eq]
  have hge_H : ⁅g, e⁆ ∈ H := by
    have heq : ⁅g, e⁆ = ⁅g, b⁆ * (e * ⁅g, a⁆ * e⁻¹)⁻¹ := by rw [hgb_eq]; group
    exact heq ▸ H.mul_mem hgb_H (H.inv_mem hx_H)
  let zH : ↥H := ⟨⁅g, e⁆, hge_H⟩
  let xH : ↥H := ⟨e * ⁅g, a⁆ * e⁻¹, hx_H⟩
  let gbH : ↥H := ⟨⁅g, b⁆, hgb_H⟩
  have hgbH_eq : gbH = zH * xH := Subtype.ext hgb_eq
  have hzH_cent : zH ∈ center ↥H := by
    rw [mem_center_iff]
    intro h
    have hge_cent : ⁅g, e⁆ ∈ centralizer (H : Set G) :=
      hE_cent (commutator_mem_commutator (mem_top g) heE)
    exact Subtype.ext (mem_centralizer_iff.mp hge_cent h.1 h.2)
  have hx_conj := conjClass_subgroup_conj_finite_and_ncard hga_H e
  have hga_bnd := hm_bound g a haA
  have hx_fin : (ConjClasses.mk xH).carrier.Finite := hx_conj.1.mpr hga_bnd.1
  have hx_card : (ConjClasses.mk xH).carrier.ncard ≤ m := hx_conj.2.trans_le hga_bnd.2
  change (ConjClasses.mk gbH).carrier.Finite ∧ (ConjClasses.mk gbH).carrier.ncard ≤ m
  rw [hgbH_eq, conjClass_center_mul_eq hzH_cent]
  refine ⟨hx_fin.image (zH * ·), ?_⟩
  rw [Set.ncard_image_of_injective _ (mul_right_injective zH)]
  exact hx_card

end LemmaThree

end

end Papers.arxiv_2102_11857
