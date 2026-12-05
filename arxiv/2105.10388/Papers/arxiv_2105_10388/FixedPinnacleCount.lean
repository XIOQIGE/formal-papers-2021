module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Domagalski, Jinting Liang, Quinn
   Minnich, Bruce E. Sagan, Jamie Schmidt, Alexander Sietsema, "Pinnacle set properties",
   arXiv:2105.10388, https://arxiv.org/abs/2105.10388, DOI:
   https://doi.org/10.1016/j.disc.2022.112882. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Papers.arxiv_2105_10388.CyclicPlacementFiber

import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# Enumeration of Permutations with a Fixed Pinnacle Set

Inclusion-exclusion enumeration of permutations in `Equiv.Perm (Fin n)` with a prescribed admissible
pinnacle set `S` (`Papers.arxiv_2105_10388.pinnaclePermCount S n`) under standard Lean axioms
(re-exporting `CyclicPlacementFiber`):

- Fixed-ordering placement enumeration via inclusion-exclusion
  (`Papers.arxiv_2105_10388.card_placements_fixed_order`).
- Master dale-subset summation formula for `pinnaclePermCount S n` in both `ℤ` and `ℚ`
  (`Papers.arxiv_2105_10388.pinnaclePermCount_eq_dale_sum_int`,
  `Papers.arxiv_2105_10388.pinnaclePermCount_eq_dale_sum`).

## Main declarations

- `Papers.arxiv_2105_10388.card_placements_fixed_order`: alternating powerset count of placements
  with fixed cyclic pinnacle-index ordering `τ` whose induced cyclic permutation has pinnacle set
  `insert (n + 1) S`.
- `Papers.arxiv_2105_10388.pinnaclePermCount_eq_dale_sum_int`,
  `Papers.arxiv_2105_10388.pinnaclePermCount_eq_dale_sum`: signed dale-subset formula for `p_S(n)`
  over `{B ⊆ DaleElem S.card | B.card ≤ S.card}` in `ℤ` and `ℚ`.

## Source correspondence

`main.tex` (``):
- `` (Section 4, lines 1185–1211): `card_placements_fixed_order`.
- `` and `` (Section 1, lines 664–675; Section 4, lines 1241–1286):
  `pinnaclePermCount_eq_dale_sum_int` and `pinnaclePermCount_eq_dale_sum`.

## Formalization Notes

Section 4 fixes the standing setup that `S` is an admissible pinnacle set for permutations in
`\mathfrak{S}_n` (`S ∈ admissiblePinnacleSets n`, `main.tex` line 1014), so that `s_d ≤ n < s_{d+1}`
and `n_d = n - s_d ≥ 0`; if an admissible `S` violates `S ⊆ [1, n]` (for instance `n = 1, S = {3}`),
the dale summation evaluates to `1 / 2 ≠ 0 = p_{3}(1)` (certified in
`Papers.arxiv_2105_10388.SmallPinnacleCounts` and `Papers.arxiv_2105_10388.CompositionCounts`).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2105_10388

/-! ### Fixed-ordering placement enumeration -/

section FixedOrderPlacements

private def gapSlotEquiv {d : ℕ} (σ : Equiv.Perm (Fin (d + 1))) :
    Fin (d + 1) × DaleSide ≃ Fin (d + 1) × DaleSide where
  toFun q := match q.2 with
    | .left => (σ (cyclicNext q.1), .left)
    | .right => (σ q.1, .right)
  invFun p := match p.2 with
    | .left => (cyclicPrev (σ.symm p.1), .left)
    | .right => (σ.symm p.1, .right)
  left_inv := by rintro ⟨g, _ | _⟩ <;> simp
  right_inv := by rintro ⟨k, _ | _⟩ <;> simp

private lemma mem_gapElemSet_iff_gapSlotEquiv {S : Finset ℕ} {n : ℕ}
    {P : CyclicPlacement S n} {τ : CyclicPerm (S.card + 1)} (hord : P.order = τ)
    (x : ↑(Finset.Icc 1 (n + 1) \ insert (n + 1) S)) (g : Fin (S.card + 1)) :
    x.1 ∈ P.gapElemSet g ↔
      ((gapSlotEquiv (extendPermLast (CyclicPerm.equivPermInit S.card τ))).symm (P.assign x)).1 =
        g := by
  set σ := extendPermLast (CyclicPerm.equivPermInit S.card τ)
  have hext : P.extOrder = σ := by rw [CyclicPlacement.extOrder_def, hord]
  rw [CyclicPlacement.gapElemSet_def, hext, Finset.mem_union, P.mem_factorSet_iff,
    P.mem_factorSet_iff]
  rcases hassign : P.assign x with ⟨k, _ | _⟩
  · simp only [gapSlotEquiv, Equiv.coe_fn_symm_mk, hassign, Prod.mk.injEq, reduceCtorEq,
      and_false, exists_false, and_true, false_or]
    exact ⟨fun ⟨_, hk⟩ ↦ by rw [hk, σ.symm_apply_apply, cyclicPrev_cyclicNext],
      fun hg ↦ ⟨x.2, by rw [← hg, cyclicNext_cyclicPrev, σ.apply_symm_apply]⟩⟩
  · simp only [gapSlotEquiv, Equiv.coe_fn_symm_mk, hassign, Prod.mk.injEq, and_true, reduceCtorEq,
      and_false, exists_false, or_false]
    exact ⟨fun ⟨_, hk⟩ ↦ by rw [hk, σ.symm_apply_apply],
      fun hg ↦ ⟨x.2, by rw [← hg, σ.apply_symm_apply]⟩⟩

private def validSlots (S : Finset ℕ) (n x : ℕ) : Finset (Fin (S.card + 1) × DaleSide) :=
  Finset.univ.filter fun p ↦ x < pinnacleBoundary S n (p.1.val + 1)

private def allowedSlots (S : Finset ℕ) (n : ℕ) (σ : Equiv.Perm (Fin (S.card + 1)))
    (B : Finset (DaleElem S.card)) (x : ℕ) : Finset (Fin (S.card + 1) × DaleSide) :=
  (validSlots S n x).filter fun p ↦
    ∀ (hd : 1 ≤ S.card) (e : DaleElem S.card), e ∈ B →
      permDaleGap hd σ ((gapSlotEquiv σ).symm p).1 = e →
      ¬ (x < pinnacleBoundary S n (e.rank.val + 1))

private lemma forall_daleSet_eq_empty_iff {S : Finset ℕ} {n : ℕ}
    {τ : CyclicPerm (S.card + 1)} {B : Finset (DaleElem S.card)} (hB : B ⊆ daleRankSet τ)
    {P : CyclicPlacement S n} (hord : P.order = τ) :
    (∀ e ∈ B, P.daleSet e = ∅) ↔
      ∀ x : ↑(Finset.Icc 1 (n + 1) \ insert (n + 1) S),
        P.assign x ∈
          allowedSlots S n (extendPermLast (CyclicPerm.equivPermInit S.card τ)) B x.1 := by
  set σ := extendPermLast (CyclicPerm.equivPermInit S.card τ)
  have hext : P.extOrder = σ := by rw [CyclicPlacement.extOrder_def, hord]
  have hmk : CyclicPerm.mk σ = τ := (CyclicPerm.equivPermInit S.card).symm_apply_apply τ
  constructor
  · intro hempty x
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.valid x⟩, ?_⟩
    intro hd e heB hg hlt
    let g := ((gapSlotEquiv σ).symm (P.assign x)).1
    have hx_gap : x.1 ∈ P.gapElemSet g := (mem_gapElemSet_iff_gapSlotEquiv hord x g).mpr rfl
    have he_eq : e = permDaleGap hd P.extOrder g := by rw [hext, hg]
    have hx_dale : x.1 ∈ P.daleSet e := by
      rw [he_eq, P.daleSet_permDaleGap hd g]
      exact Finset.mem_filter.mpr ⟨hx_gap, he_eq ▸ hlt⟩
    rw [hempty e heB] at hx_dale
    exact Finset.notMem_empty _ hx_dale
  · intro hall e heB
    let hd : 1 ≤ S.card := Nat.succ_le_of_lt (Nat.zero_lt_of_lt e.rank.isLt)
    have he_mk : e ∈ daleRankSet (CyclicPerm.mk σ) := hmk.symm ▸ hB heB
    rw [daleRankSet_mk_of_pos hd, Finset.mem_image] at he_mk
    obtain ⟨g, _, he_eq⟩ := he_mk
    have he_ext : e = permDaleGap hd P.extOrder g := by rw [hext, he_eq]
    rw [he_ext, P.daleSet_permDaleGap hd g, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rw [Finset.mem_filter] at hv
    have hvU : v ∈ Finset.Icc 1 (n + 1) \ insert (n + 1) S := by
      rcases Finset.mem_union.mp hv.1 with hf | hf <;>
        exact ((P.mem_factorSet_iff _).mp hf).1
    have hg_eq : ((gapSlotEquiv σ).symm (P.assign ⟨v, hvU⟩)).1 = g :=
      (mem_gapElemSet_iff_gapSlotEquiv hord ⟨v, hvU⟩ g).mp hv.1
    have hallow := (Finset.mem_filter.mp (hall ⟨v, hvU⟩)).2 hd (permDaleGap hd σ g)
      (he_eq ▸ heB) (congrArg (permDaleGap hd σ) hg_eq)
    rw [hext] at hv
    exact hallow hv.2

private lemma card_placements_daleSet_empty {S : Finset ℕ} {n : ℕ}
    (τ : CyclicPerm (S.card + 1)) {B : Finset (DaleElem S.card)} (hB : B ⊆ daleRankSet τ) :
    #{P : CyclicPlacement S n | P.order = τ ∧ ∀ e ∈ B, P.daleSet e = ∅} =
      ∏ x ∈ Finset.Icc 1 (n + 1) \ insert (n + 1) S,
        (allowedSlots S n (extendPermLast (CyclicPerm.equivPermInit S.card τ)) B x).card := by
  set U := Finset.Icc 1 (n + 1) \ insert (n + 1) S
  set σ := extendPermLast (CyclicPerm.equivPermInit S.card τ)
  let ev : {P : CyclicPlacement S n // P.order = τ ∧ ∀ e ∈ B, P.daleSet e = ∅} ≃
      (∀ x : ↑U, ↑(allowedSlots S n σ B x.1)) :=
    { toFun := fun P x ↦ ⟨P.1.assign x, (forall_daleSet_eq_empty_iff hB P.2.1).mp P.2.2 x⟩
      invFun := fun f ↦
        ⟨{ order := τ
           assign := fun x ↦ (f x).1
           valid := fun x ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp (f x).2).1).2 },
         rfl, (forall_daleSet_eq_empty_iff hB rfl).mpr fun x ↦ (f x).2⟩
      left_inv := fun P ↦ Subtype.ext (CyclicPlacement.ext P.2.1.symm rfl)
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr ev, Fintype.card_pi]
  simp only [Fintype.card_coe, Finset.univ_eq_attach]
  exact Finset.prod_attach U (fun x ↦ (allowedSlots S n σ B x).card)

private lemma card_allowedSlots_of_mem_Ioo {S : Finset ℕ} {n : ℕ} (hS : S ⊆ Finset.Icc 1 n)
    (τ : CyclicPerm (S.card + 1)) {B : Finset (DaleElem S.card)} (hB : B ⊆ daleRankSet τ)
    {i : ℕ} (hi : i < S.card + 1) {x : ℕ}
    (hx : x ∈ Finset.Ioo (pinnacleBoundary S n i) (pinnacleBoundary S n (i + 1))) :
    let σ := extendPermLast (CyclicPerm.equivPermInit S.card τ)
    daleCountGe B (i + 1) ≤ S.card + 1 - i ∧
      (allowedSlots S n σ B x).card = 2 * (S.card + 1 - i - daleCountGe B (i + 1)) := by
  intro σ
  rw [Finset.mem_Ioo] at hx
  have hx_lt_iff : ∀ k : Fin (S.card + 1),
      x < pinnacleBoundary S n (k.val + 1) ↔ i ≤ k.val := fun k ↦ by
    constructor
    · intro hlt; by_contra hnot
      have hle : pinnacleBoundary S n (k.val + 1) ≤ pinnacleBoundary S n i := by
        rcases eq_or_lt_of_le (by omega : k.val + 1 ≤ i) with heq | hlt'
        · rw [heq]
        · exact le_of_lt (pinnacleBoundary_strictMono hS hlt' (by omega))
      omega
    · intro hle
      have hbound : pinnacleBoundary S n (i + 1) ≤ pinnacleBoundary S n (k.val + 1) := by
        rcases eq_or_lt_of_le (Nat.add_le_add_right hle 1) with heq | hlt'
        · rw [heq]
        · exact le_of_lt (pinnacleBoundary_strictMono hS hlt' (Nat.succ_le_of_lt k.isLt))
      omega
  have hvalid_eq : validSlots S n x =
      (Finset.univ.filter fun k : Fin (S.card + 1) ↦ i ≤ k.val) ×ˢ Finset.univ := by
    ext ⟨k, side⟩; simp [validSlots, hx_lt_iff k]
  have hcard_valid : (validSlots S n x).card = 2 * (S.card + 1 - i) := by
    rw [hvalid_eq, Finset.card_product, Finset.card_univ, card_daleSide, mul_comm]
    congr 1
    have himg : (Finset.univ.filter fun k : Fin (S.card + 1) ↦ i ≤ k.val).image Fin.val =
        Finset.Ico i (S.card + 1) := by
      ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ico]
      exact ⟨fun ⟨k, hk, hm⟩ ↦ hm ▸ ⟨hk, k.isLt⟩, fun ⟨hm₁, hm₂⟩ ↦ ⟨⟨m, hm₂⟩, hm₁, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
  let forbGaps : Finset (Fin (S.card + 1)) :=
    Finset.univ.filter fun g ↦
      ∃ hd : 1 ≤ S.card, permDaleGap hd σ g ∈ B ∧ i + 1 ≤ (permDaleGap hd σ g).rank.val + 1
  let forbSlots : Finset (Fin (S.card + 1) × DaleSide) :=
    (forbGaps ×ˢ Finset.univ).map (gapSlotEquiv σ).toEmbedding
  have hforb_sub : forbSlots ⊆ validSlots S n x := by
    intro p hp
    obtain ⟨⟨g, side⟩, hg_mem, rfl⟩ := Finset.mem_map.mp hp
    have hg_forb : g ∈ forbGaps := (Finset.mem_product.mp hg_mem).1
    obtain ⟨hd, _, hi_rk⟩ := (Finset.mem_filter.mp hg_forb).2
    have hrk := rank_permDaleGap hd σ g
    rw [hvalid_eq, Finset.mem_product]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
    cases side <;> simp only [Equiv.toEmbedding_apply, gapSlotEquiv, Equiv.coe_fn_mk] <;> omega
  have hallow_sdiff : allowedSlots S n σ B x = validSlots S n x \ forbSlots := by
    ext p
    simp only [allowedSlots, Finset.mem_filter, Finset.mem_sdiff]
    refine and_congr_right fun _ ↦ ?_
    simp only [forbSlots, Finset.mem_map, Finset.mem_product, Finset.mem_univ, and_true,
      Equiv.toEmbedding_apply, forbGaps, Finset.mem_filter, true_and]
    constructor
    · rintro h ⟨⟨g, side⟩, ⟨hd, heB, hi_le⟩, rfl⟩
      dsimp only at heB hi_le
      have hsymm : (gapSlotEquiv σ).symm (gapSlotEquiv σ (g, side)) = (g, side) :=
        (gapSlotEquiv σ).symm_apply_apply _
      have hrk_lt : (permDaleGap hd σ g).rank.val < S.card + 1 :=
        Nat.lt_succ_of_lt (permDaleGap hd σ g).rank.isLt
      have hi_le' : i ≤ (⟨(permDaleGap hd σ g).rank.val, hrk_lt⟩ : Fin (S.card + 1)).val := by
        dsimp only; omega
      have hx_lt := (hx_lt_iff ⟨(permDaleGap hd σ g).rank.val, hrk_lt⟩).mpr hi_le'
      exact h hd (permDaleGap hd σ g) heB (by simp [hsymm]) hx_lt
    · intro hnot hd e heB hg hx_lt
      have hrk_lt : e.rank.val < S.card + 1 := Nat.lt_succ_of_lt e.rank.isLt
      have hi_le : i ≤ e.rank.val := (hx_lt_iff ⟨e.rank.val, hrk_lt⟩).mp hx_lt
      exact hnot ⟨(gapSlotEquiv σ).symm p, ⟨hd, hg.symm ▸ heB, by rw [hg]; omega⟩,
        (gapSlotEquiv σ).apply_symm_apply p⟩
  have hcard_forb : forbSlots.card = 2 * daleCountGe B (i + 1) := by
    rw [Finset.card_map, Finset.card_product, Finset.card_univ, card_daleSide, mul_comm]
    congr 1
    by_cases hd : 1 ≤ S.card
    · have hmk : CyclicPerm.mk σ = τ := (CyclicPerm.equivPermInit S.card).symm_apply_apply τ
      have himg : forbGaps.image (permDaleGap hd σ) =
          B.filter (fun e ↦ i + 1 ≤ e.rank.val + 1) := by
        ext e
        simp only [forbGaps, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨g, ⟨_, heB, hle⟩, heq⟩ ↦ heq ▸ ⟨heB, hle⟩, fun ⟨heB, hle⟩ ↦ ?_⟩
        have he_mk : e ∈ daleRankSet (CyclicPerm.mk σ) := hmk.symm ▸ hB heB
        rw [daleRankSet_mk_of_pos hd, Finset.mem_image] at he_mk
        obtain ⟨g, _, rfl⟩ := he_mk
        exact ⟨g, ⟨hd, heB, hle⟩, rfl⟩
      rw [← Finset.card_image_of_injective _ (permDaleGap_injective hd σ), himg, daleCountGe_def]
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hS0
      have hB0 : B = ∅ := Finset.subset_empty.mp ((daleRankSet_zero τ) ▸ hB)
      have hf0 : forbGaps = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun g hg ↦ by
        obtain ⟨hd', _⟩ := (Finset.mem_filter.mp hg).2; exact hd hd'
      rw [hf0, hB0, daleCountGe_def]; rfl
  have hle_card : forbSlots.card ≤ (validSlots S n x).card := Finset.card_le_card hforb_sub
  rw [hcard_forb, hcard_valid] at hle_card
  refine ⟨by omega, ?_⟩
  rw [hallow_sdiff, Finset.card_sdiff_of_subset hforb_sub, hcard_valid, hcard_forb]; omega

private lemma biUnion_gap_intervals {S : Finset ℕ} {n : ℕ} (hS : S ⊆ Finset.Icc 1 n) :
    (Finset.range (S.card + 1)).biUnion
        (fun i ↦ Finset.Ioo (pinnacleBoundary S n i) (pinnacleBoundary S n (i + 1))) =
      Finset.Icc 1 (n + 1) \ insert (n + 1) S ∧
    ((Finset.range (S.card + 1)) : Set ℕ).PairwiseDisjoint
        (fun i ↦ Finset.Ioo (pinnacleBoundary S n i) (pinnacleBoundary S n (i + 1))) := by
  let gapIoo (i : ℕ) : Finset ℕ :=
    Finset.Ioo (pinnacleBoundary S n i) (pinnacleBoundary S n (i + 1))
  have hdisj : ((Finset.range (S.card + 1)) : Set ℕ).PairwiseDisjoint gapIoo := by
    intro i₁ hi₁ i₂ hi₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
    wlog hlt : i₁ < i₂ generalizing i₁ i₂
    · exact (this hi₂ hi₁ hne.symm (by omega)).symm
    change Disjoint (gapIoo i₁) (gapIoo i₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_Ioo] at hx₁ hx₂
    have hle : pinnacleBoundary S n (i₁ + 1) ≤ pinnacleBoundary S n i₂ := by
      rcases eq_or_lt_of_le (by omega : i₁ + 1 ≤ i₂) with heq | hlt'
      · rw [heq]
      · exact le_of_lt (pinnacleBoundary_strictMono hS hlt' (by omega))
    omega
  refine ⟨?_, hdisj⟩
  have hsub : (Finset.range (S.card + 1)).biUnion gapIoo ⊆
      Finset.Icc 1 (n + 1) \ insert (n + 1) S := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    rw [Finset.mem_range] at hi; rw [Finset.mem_Ioo] at hxi
    have htop : pinnacleBoundary S n (i + 1) ≤ n + 1 := by
      rcases eq_or_lt_of_le (by omega : i + 1 ≤ S.card + 1) with heq | hlt'
      · rw [heq, pinnacleBoundary_card_add_one]
      · exact le_of_lt (by simpa using pinnacleBoundary_strictMono hS hlt' le_rfl)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun hmem ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_fin_pinnacleBoundary_eq (S := S) (n := n) hmem
    rw [← hk] at hxi
    rcases le_or_gt (k.val + 1) i with hle | hgt
    · have hb : pinnacleBoundary S n (k.val + 1) ≤ pinnacleBoundary S n i := by
        rcases eq_or_lt_of_le hle with heq | hlt'
        · rw [heq]
        · exact le_of_lt (pinnacleBoundary_strictMono hS hlt' (by omega))
      omega
    · have hb : pinnacleBoundary S n (i + 1) ≤ pinnacleBoundary S n (k.val + 1) := by
        rcases eq_or_lt_of_le (by omega : i + 1 ≤ k.val + 1) with heq | hlt'
        · rw [heq]
        · exact le_of_lt (pinnacleBoundary_strictMono hS hlt' (Nat.succ_le_of_lt k.isLt))
      omega
  have hsdiff_eq : Finset.Icc 1 (n + 1) \ insert (n + 1) S = Finset.Icc 1 n \ S := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, by omega⟩, fun hxS ↦ h3 (Or.inr hxS)⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, by omega⟩, fun h ↦ h.elim (by omega) h3⟩⟩
  refine Finset.eq_of_subset_of_card_le hsub ?_
  have hS_le : S.card ≤ n := by
    have := Finset.card_le_card hS; simp only [Nat.card_Icc] at this; omega
  rw [Finset.card_biUnion hdisj, hsdiff_eq, Finset.card_sdiff_of_subset hS]
  simp only [Nat.card_Icc]
  have hcard_eq : ∑ i ∈ Finset.range (S.card + 1), (gapIoo i).card =
      ∑ i ∈ Finset.range (S.card + 1), pinnacleGap S n i :=
    Finset.sum_congr rfl fun i _ ↦ by simp [gapIoo, Nat.card_Ioo, pinnacleGap_def]
  rw [hcard_eq, sum_pinnacleGap hS]; omega

private lemma mem_finset_inf_iff {ι α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset ι) (f : ι → Finset α) (x : α) :
    x ∈ s.inf f ↔ ∀ i ∈ s, x ∈ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.inf_insert, ih]

/-- Fixed-ordering placement count: for `1 ≤ n`, `S ∈ admissiblePinnacleSets n`, and any cyclic
ordering `τ : CyclicPerm (S.card + 1)` of the pinnacle indices, the number of placements
`P : CyclicPlacement S n` with `P.order = τ` and
`cyclicPinnacleSet P.toCyclicPerm = insert (n + 1) S` is given by the alternating powerset sum over
`B ⊆ daleRankSet τ`. -/
theorem card_placements_fixed_order {n : ℕ} {S : Finset ℕ}
    (hn : 1 ≤ n) (hS : S ∈ admissiblePinnacleSets n) (τ : CyclicPerm (S.card + 1)) :
    (#{P : CyclicPlacement S n |
        P.order = τ ∧ cyclicPinnacleSet P.toCyclicPerm = insert (n + 1) S} : ℤ) =
      ∑ B ∈ (daleRankSet τ).powerset,
        (-1 : ℤ) ^ B.card *
          ∏ i ∈ Finset.range (S.card + 1),
            (2 : ℤ) ^ pinnacleGap S n i *
              ((S.card : ℤ) + 1 - (i : ℤ) - (daleCountGe B (i + 1) : ℤ)) ^
                pinnacleGap S n i := by
  have hS_sub : S ⊆ Finset.Icc 1 n := ((mem_admissiblePinnacleSets_iff_admissible hn).mp hS).2
  let α := {P : CyclicPlacement S n // P.order = τ}
  let bad (e : DaleElem S.card) : Finset α :=
    Finset.univ.filter fun P : α ↦ P.1.daleSet e = ∅
  have hgood_card :
      #{P : CyclicPlacement S n |
          P.order = τ ∧ cyclicPinnacleSet P.toCyclicPerm = insert (n + 1) S} =
        ((daleRankSet τ).inf fun e ↦ (bad e)ᶜ).card := by
    refine Finset.card_bij (fun P hP ↦ ⟨P, (Finset.mem_filter.mp hP).2.1⟩)
      (fun P hP ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun Q hQ ↦ ⟨Q.1, ?_, rfl⟩)
    · obtain ⟨_, hord, hpin⟩ := Finset.mem_filter.mp hP
      rw [mem_finset_inf_iff]
      intro e he
      rw [Finset.mem_compl, Finset.mem_filter, not_and_or]; right
      exact Finset.nonempty_iff_ne_empty.mp
        ((P.cyclicPinnacleSet_toCyclicPerm_eq_iff hn hS).mp hpin e (hord.symm ▸ he))
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Q.2, ?_⟩
      rw [Q.1.cyclicPinnacleSet_toCyclicPerm_eq_iff hn hS, Q.2]
      intro e he
      have hmem := (mem_finset_inf_iff _ _ Q).mp hQ e he
      rw [Finset.mem_compl, Finset.mem_filter] at hmem
      exact Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ hmem ⟨Finset.mem_univ _, h0⟩
  rw [hgood_card, Finset.inclusion_exclusion_card_inf_compl]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hB_sub : B ⊆ daleRankSet τ := Finset.mem_powerset.mp hB
  congr 1
  have hinf_card : (B.inf bad).card =
      #{P : CyclicPlacement S n | P.order = τ ∧ ∀ e ∈ B, P.daleSet e = ∅} := by
    refine Finset.card_bij (fun Q _ ↦ Q.1) (fun Q hQ ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun P hP ↦ ?_)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Q.2, fun e he ↦ ?_⟩
      exact (Finset.mem_filter.mp ((mem_finset_inf_iff B bad Q).mp hQ e he)).2
    · obtain ⟨_, hord, hempty⟩ := Finset.mem_filter.mp hP
      refine ⟨⟨P, hord⟩, (mem_finset_inf_iff B bad ⟨P, hord⟩).mpr fun e he ↦ ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hempty e he⟩
  rw [hinf_card, card_placements_daleSet_empty τ hB_sub]
  obtain ⟨hbiU, hdisj⟩ := biUnion_gap_intervals hS_sub
  rw [← hbiU, Finset.prod_biUnion hdisj, Nat.cast_prod]
  set σ := extendPermLast (CyclicPerm.equivPermInit S.card τ)
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi_lt : i < S.card + 1 := Finset.mem_range.mp hi
  have hconst :
      ∏ x ∈ Finset.Ioo (pinnacleBoundary S n i) (pinnacleBoundary S n (i + 1)),
          (allowedSlots S n σ B x).card =
        (2 * (S.card + 1 - i - daleCountGe B (i + 1))) ^ pinnacleGap S n i := by
    have hcongr :
        ∏ x ∈ Finset.Ioo (pinnacleBoundary S n i) (pinnacleBoundary S n (i + 1)),
            (allowedSlots S n σ B x).card =
          ∏ _x ∈ Finset.Ioo (pinnacleBoundary S n i) (pinnacleBoundary S n (i + 1)),
            (2 * (S.card + 1 - i - daleCountGe B (i + 1))) :=
      Finset.prod_congr rfl fun x hx ↦ (card_allowedSlots_of_mem_Ioo hS_sub τ hB_sub hi_lt hx).2
    rw [hcongr, Finset.prod_const, Nat.card_Ioo, ← pinnacleGap_def]
  rw [hconst, Nat.cast_pow, Nat.cast_mul, mul_pow]
  by_cases hgap0 : pinnacleGap S n i = 0
  · simp [hgap0]
  · congr 2
    have hpos : 0 < pinnacleBoundary S n (i + 1) - pinnacleBoundary S n i - 1 :=
      Nat.pos_of_ne_zero hgap0
    let x₀ := pinnacleBoundary S n i + 1
    have hx₀ : x₀ ∈ Finset.Ioo (pinnacleBoundary S n i) (pinnacleBoundary S n (i + 1)) :=
      Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    have hle := (card_allowedSlots_of_mem_Ioo hS_sub τ hB_sub hi_lt hx₀).1
    omega

end FixedOrderPlacements

/-! ### Main dale-subset summation formula -/

section MainFormula

/-- Integer dale-subset summation formula for `pinnaclePermCount S n`: for `1 ≤ n` and
`S ∈ admissiblePinnacleSets n`, `p_S(n)` equals `2 ^ (n - 2d - 1)` times the signed dale-subset
sum over `B ⊆ D` with `|B| ≤ d` (`d = |S|`). -/
theorem pinnaclePermCount_eq_dale_sum_int {n : ℕ} {S : Finset ℕ}
    (hn : 1 ≤ n) (hS : S ∈ admissiblePinnacleSets n) :
    (pinnaclePermCount S n : ℤ) =
      (2 : ℤ) ^ (n - 2 * S.card - 1) *
        ∑ B ∈ Finset.univ.filter (fun B : Finset (DaleElem S.card) ↦ B.card ≤ S.card),
          (-1 : ℤ) ^ B.card * ((S.card - B.card).factorial : ℤ) *
            (∏ i ∈ Finset.range B.card,
              ((S.card : ℤ) + 1 - (i : ℤ) - (daleSubRank B (B.card - i) : ℤ))) *
            (∏ i ∈ Finset.range (S.card + 1),
              ((S.card : ℤ) + 1 - (i : ℤ) - (daleCountGe B (i + 1) : ℤ)) ^
                pinnacleGap S n i) := by
  obtain ⟨hadm, hS_sub⟩ := (mem_admissiblePinnacleSets_iff_admissible hn).mp hS
  have hn1_notMem : n + 1 ∉ S := add_one_notMem_of_mem_admissiblePinnacleSets hS
  have h2d : 2 * S.card + 1 ≤ n :=
    two_mul_card_add_one_le_of_mem_admissiblePinnacleSets hn hS
  let goodPl : Finset (CyclicPlacement S n) :=
    Finset.univ.filter fun P ↦ cyclicPinnacleSet P.toCyclicPerm = insert (n + 1) S
  let goodCyc : Finset (CyclicPerm (n + 1)) :=
    Finset.univ.filter fun c ↦ cyclicPinnacleSet c = insert (n + 1) S
  have hgood_by_cyc : goodPl.card = pinnaclePermCount S n * 2 ^ (S.card + 1) := by
    have hmaps : ∀ P ∈ goodPl, P.toCyclicPerm ∈ goodCyc := fun P hP ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hP).2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hcongr : ∑ c ∈ goodCyc, (goodPl.filter (fun P ↦ P.toCyclicPerm = c)).card =
        ∑ _c ∈ goodCyc, 2 ^ (S.card + 1) :=
      Finset.sum_congr rfl fun c hc ↦ by
        have hc_pin := (Finset.mem_filter.mp hc).2
        have hflt_eq : goodPl.filter (fun P ↦ P.toCyclicPerm = c) =
            Finset.univ.filter (fun P : CyclicPlacement S n ↦ P.toCyclicPerm = c) := by
          ext P; simp only [goodPl, Finset.mem_filter, Finset.mem_univ, true_and,
            and_iff_right_iff_imp]
          exact fun hPc ↦ hPc ▸ hc_pin
        rw [hflt_eq]; exact card_placements_toCyclicPerm_eq hn hS hc_pin
    rw [hcongr, Finset.sum_const, smul_eq_mul,
      ← pinnaclePermCount_eq_card_cyclicPinnacleSet hn hn1_notMem]
  have hgood_by_ord : (goodPl.card : ℤ) =
      ∑ τ : CyclicPerm (S.card + 1),
        (#{P : CyclicPlacement S n |
          P.order = τ ∧ cyclicPinnacleSet P.toCyclicPerm = insert (n + 1) S} : ℤ) := by
    have hmaps : ∀ P ∈ goodPl, P.order ∈ (Finset.univ : Finset (CyclicPerm (S.card + 1))) :=
      fun _ _ ↦ Finset.mem_univ _
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    congr 1; congr 1; ext P; simp [goodPl, and_comm]
  let prodTerm (B : Finset (DaleElem S.card)) : ℤ :=
    ∏ i ∈ Finset.range (S.card + 1),
      ((S.card : ℤ) + 1 - (i : ℤ) - (daleCountGe B (i + 1) : ℤ)) ^ pinnacleGap S n i
  have hpow2 : (∏ i ∈ Finset.range (S.card + 1), (2 : ℤ) ^ pinnacleGap S n i) =
      (2 : ℤ) ^ (n - S.card) := by
    rw [Finset.prod_pow_eq_pow_sum, sum_pinnacleGap hS_sub]
  have hfixed_trim : ∀ τ : CyclicPerm (S.card + 1),
      (#{P : CyclicPlacement S n |
          P.order = τ ∧ cyclicPinnacleSet P.toCyclicPerm = insert (n + 1) S} : ℤ) =
        (2 : ℤ) ^ (n - S.card) *
          ∑ B ∈ (daleRankSet τ).powerset.filter (fun B ↦ B.card ≤ S.card),
            (-1 : ℤ) ^ B.card * prodTerm B := fun τ ↦ by
    rw [card_placements_fixed_order hn hS τ]
    have hfactor : ∀ B : Finset (DaleElem S.card),
        (-1 : ℤ) ^ B.card *
          (∏ i ∈ Finset.range (S.card + 1),
            (2 : ℤ) ^ pinnacleGap S n i *
              ((S.card : ℤ) + 1 - (i : ℤ) - (daleCountGe B (i + 1) : ℤ)) ^
                pinnacleGap S n i) =
        (2 : ℤ) ^ (n - S.card) * ((-1 : ℤ) ^ B.card * prodTerm B) := fun B ↦ by
      rw [Finset.prod_mul_distrib, hpow2]; ring
    simp_rw [hfactor, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (daleRankSet τ).powerset (fun B ↦ B.card ≤ S.card)]
    suffices hzero :
        (∑ B ∈ (daleRankSet τ).powerset.filter (fun B ↦ ¬ B.card ≤ S.card),
          (-1 : ℤ) ^ B.card * prodTerm B) = 0 by rw [hzero, add_zero]
    refine Finset.sum_eq_zero fun B hB ↦ ?_
    obtain ⟨hB_pow, hB_gt⟩ := Finset.mem_filter.mp hB
    have hB_sub : B ⊆ daleRankSet τ := Finset.mem_powerset.mp hB_pow
    have hd_pos : 1 ≤ S.card := by
      by_contra hd0
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hS0
      have hB0 : B = ∅ := Finset.subset_empty.mp ((daleRankSet_zero τ) ▸ hB_sub)
      rw [hB0] at hB_gt; exact hB_gt (le_refl _)
    have hB_le : B.card ≤ S.card + 1 :=
      (Finset.card_le_card hB_sub).trans_eq (card_daleRankSet hd_pos τ)
    have hB_card : B.card = S.card + 1 := by omega
    have hn0_ne : pinnacleGap S n 0 ≠ 0 := by
      have hlt0 : 1 - 1 < S.card := by omega
      rw [pinnacleGap_def, pinnacleBoundary_zero, pinnacleBoundary_of_lt S n Nat.one_pos hlt0]
      have h3 := three_le_of_mem_of_isAdmissiblePinnacleSet hadm _
        (Finset.orderEmbOfFin_mem S rfl ⟨1 - 1, hlt0⟩)
      omega
    have hprod0 : prodTerm B = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos _)) ?_
      rw [Nat.zero_add, daleCountGe_one, hB_card]
      have hz : (S.card : ℤ) + 1 - ((0 : ℕ) : ℤ) - ((S.card + 1 : ℕ) : ℤ) = 0 := by
        push_cast; ring
      rw [hz, zero_pow hn0_ne]
    rw [hprod0, mul_zero]
  let lowB := Finset.univ.filter (fun B : Finset (DaleElem S.card) ↦ B.card ≤ S.card)
  have hswap :
      (∑ τ : CyclicPerm (S.card + 1),
        ∑ B ∈ (daleRankSet τ).powerset.filter (fun B ↦ B.card ≤ S.card),
          (-1 : ℤ) ^ B.card * prodTerm B) =
      ∑ B ∈ lowB,
        (#{τ : CyclicPerm (S.card + 1) | B ⊆ daleRankSet τ} : ℤ) *
          ((-1 : ℤ) ^ B.card * prodTerm B) := by
    have hinner : ∀ τ : CyclicPerm (S.card + 1),
        (∑ B ∈ (daleRankSet τ).powerset.filter (fun B ↦ B.card ≤ S.card),
          (-1 : ℤ) ^ B.card * prodTerm B) =
        ∑ B ∈ lowB, if B ⊆ daleRankSet τ then (-1 : ℤ) ^ B.card * prodTerm B else 0 := fun τ ↦ by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext B; simp [lowB, and_comm]
    simp_rw [hinner]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have heq_int : (2 : ℤ) ^ (S.card + 1) * (pinnaclePermCount S n : ℤ) =
      (2 : ℤ) ^ (S.card + 1) * ((2 : ℤ) ^ (n - 2 * S.card - 1) *
        ∑ B ∈ lowB,
          (-1 : ℤ) ^ B.card * ((S.card - B.card).factorial : ℤ) *
            (∏ i ∈ Finset.range B.card,
              ((S.card : ℤ) + 1 - (i : ℤ) - (daleSubRank B (B.card - i) : ℤ))) *
            prodTerm B) := by
    have hlhs : ((goodPl.card : ℕ) : ℤ) =
        (2 : ℤ) ^ (S.card + 1) * (pinnaclePermCount S n : ℤ) := by
      rw [hgood_by_cyc]; push_cast; ring
    rw [← hlhs, hgood_by_ord]
    simp_rw [hfixed_trim, ← Finset.mul_sum, hswap]
    have hexp : n - S.card = (S.card + 1) + (n - 2 * S.card - 1) := by omega
    rw [hexp, pow_add, mul_assoc]; congr 2
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [card_cyclicPerm_daleRankSet_superset (Finset.mem_filter.mp hB).2]; ring
  exact mul_left_cancel₀ (pow_ne_zero _ (by decide)) heq_int

/-- Rational dale-subset summation formula for `pinnaclePermCount S n`: for `1 ≤ n` and
`S ∈ admissiblePinnacleSets n`, `p_S(n)` in `ℚ` equals `2 ^ (n - 2|S| - 1)` (with signed `ℤ`
exponent) times the dale-subset sum over `B ⊆ D` with `|B| ≤ |S|`. -/
theorem pinnaclePermCount_eq_dale_sum {n : ℕ} {S : Finset ℕ}
    (hn : 1 ≤ n) (hS : S ∈ admissiblePinnacleSets n) :
    (pinnaclePermCount S n : ℚ) =
      (2 : ℚ) ^ ((n : ℤ) - 2 * (S.card : ℤ) - 1) *
        ∑ B ∈ Finset.univ.filter (fun B : Finset (DaleElem S.card) ↦ B.card ≤ S.card),
          (-1 : ℚ) ^ B.card * ((S.card - B.card).factorial : ℚ) *
            (∏ i ∈ Finset.range B.card,
              ((S.card : ℚ) + 1 - (i : ℚ) - (daleSubRank B (B.card - i) : ℚ))) *
            (∏ i ∈ Finset.range (S.card + 1),
              ((S.card : ℚ) + 1 - (i : ℚ) - (daleCountGe B (i + 1) : ℚ)) ^
                pinnacleGap S n i) := by
  have h2d : 2 * S.card + 1 ≤ n :=
    two_mul_card_add_one_le_of_mem_admissiblePinnacleSets hn hS
  have hexp : ((n : ℤ) - 2 * (S.card : ℤ) - 1) = ((n - 2 * S.card - 1 : ℕ) : ℤ) := by omega
  have hint := congrArg (Int.cast : ℤ → ℚ) (pinnaclePermCount_eq_dale_sum_int hn hS)
  rw [hexp, zpow_natCast]
  simpa only [Int.cast_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_sum,
    Int.cast_neg, Int.cast_one, Int.cast_prod, Int.cast_sub, Int.cast_add] using hint

end MainFormula

end Papers.arxiv_2105_10388
