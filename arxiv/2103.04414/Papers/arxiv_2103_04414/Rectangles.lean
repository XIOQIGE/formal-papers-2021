module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: EDUARDO SILVA, "Subshifts and colorings on
   ascending HNN-extensions of finitely generated abelian groups", arXiv:2103.04414v3,
   https://arxiv.org/abs/2103.04414, DOI: https://doi.org/10.1017/etds.2021.95. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04414.Preliminaries

import Mathlib.Topology.Order

/-!
# Rectangles, Følner Property, Edge Boundary, and Vanishing Isoperimetry in $\mathrm{BS}(1, N)$

This module formalizes the rectangle sequence $R_m = \{a^k t^i \mid 0 \le k < N^m,\ 0 \le i < m\}$
in $\mathrm{BS}(1, N)$ (`bsRectangle N m`), its exact cardinality and difference formulas, its
right Følner property (`bsRectangle_isRightFoelnerSeq`), its exact edge-boundary formulas in
`bsCayley N` (`ncard_edgeBoundarySet_bsRectangle`, `ncard_edgeBoundarySet_bsRectangle_mul_pred`),
and the vanishing of the edge-isoperimetric constant of `bsCayley N`
(`infEdgeIsoperimetricConst_bsCayley_eq_zero`) from Eduardo Silva, *Subshifts and colorings on
ascending HNN-extensions of finitely generated abelian groups* (`arXiv:2103.04414v3`).

## Main declarations

* `Papers.arxiv_2103_04414.bsRectangle`, `Papers.arxiv_2103_04414.coe_bsRectangle`
* `Papers.arxiv_2103_04414.card_bsRectangle`, `Papers.arxiv_2103_04414.bsRectangle_mono`
* `Papers.arxiv_2103_04414.card_sdiff_bsRectangle_succ`
* `Papers.arxiv_2103_04414.bsRectangle_isRightFoelnerSeq`
* `Papers.arxiv_2103_04414.ncard_edgeBoundarySet_bsRectangle`
* `Papers.arxiv_2103_04414.ncard_edgeBoundarySet_bsRectangle_mul_pred`
* `Papers.arxiv_2103_04414.infEdgeIsoperimetricConst_bsCayley_eq_zero`

## Source correspondence

* `Subshifts_and_colorings_on_ascending_HNN_extensions.tex` (`arXiv:2103.04414v3`):
  - Proposition 2.4: `bsRectangle`, `bsRectangle_isRightFoelnerSeq`.
  - Proof of Theorem 4.9:
    `ncard_edgeBoundarySet_bsRectangle`, `ncard_edgeBoundarySet_bsRectangle_mul_pred`,
    `infEdgeIsoperimetricConst_bsCayley_eq_zero`.
  - Proof of Theorem 4.10: `card_sdiff_bsRectangle_succ`.
-/

public section

namespace Papers.arxiv_2103_04414

open BaumslagSolitar Filter Set
open scoped symmDiff Topology

/-- The rectangle of height `m` in `BaumslagSolitar 1 (N : ℤ)`:
$$R_m = \{a^k t^i \mid 0 \le k < N^m,\ 0 \le i < m\}.$$ -/
noncomputable def bsRectangle (N m : ℕ) : Finset (BaumslagSolitar 1 (N : ℤ)) := by
  classical
  exact (Finset.range (N ^ m) ×ˢ Finset.range m).image
    (fun p ↦ (a 1 (N : ℤ)) ^ (p.1 : ℤ) * (t 1 (N : ℤ)) ^ p.2)

private lemma bsRectangle_def (N m : ℕ) [DecidableEq (BaumslagSolitar 1 (N : ℤ))] :
    bsRectangle N m =
      (Finset.range (N ^ m) ×ˢ Finset.range m).image
        (fun p ↦ (a 1 (N : ℤ)) ^ (p.1 : ℤ) * (t 1 (N : ℤ)) ^ p.2) := by
  unfold bsRectangle
  convert rfl

/-- Underlying set of `bsRectangle N m`. -/
theorem coe_bsRectangle (N m : ℕ) :
    (bsRectangle N m : Set (BaumslagSolitar 1 (N : ℤ))) =
      {g | ∃ k < N ^ m, ∃ i < m, g = (a 1 (N : ℤ)) ^ (k : ℤ) * (t 1 (N : ℤ)) ^ i} := by
  classical
  ext g
  rw [Finset.mem_coe, bsRectangle_def]
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨k, i, ⟨hk, hi⟩, h⟩ ↦ ⟨k, hk, i, hi, h.symm⟩,
    fun ⟨k, hk, i, hi, h⟩ ↦ ⟨k, i, ⟨hk, hi⟩, h.symm⟩⟩

@[simp, grind =]
theorem mem_bsRectangle_iff (N m : ℕ) {g : BaumslagSolitar 1 (N : ℤ)} :
    g ∈ bsRectangle N m ↔
      ∃ k < N ^ m, ∃ i < m, g = (a 1 (N : ℤ)) ^ (k : ℤ) * (t 1 (N : ℤ)) ^ i := by
  rw [← Finset.mem_coe, coe_bsRectangle]
  rfl

/-- For `1 ≤ N`, the rectangle `bsRectangle N m` has exact cardinality `m * N ^ m`. -/
theorem card_bsRectangle {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    (bsRectangle N m).card = m * N ^ m := by
  classical
  rw [bsRectangle_def, Finset.card_image_of_injective]
  · rw [Finset.card_product, Finset.card_range, Finset.card_range, mul_comm]
  · intro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ h
    have hinj := bs_a_zpow_mul_t_pow_injective (N := N) (by omega)
      (a₁ := ((k₁ : ℤ), i₁)) (a₂ := ((k₂ : ℤ), i₂)) h
    simp only [Prod.mk.injEq, Nat.cast_inj] at hinj
    exact Prod.ext hinj.1 hinj.2

/-- For `1 ≤ N` and `1 ≤ m`, `bsRectangle N m` is nonempty (it contains `1`). -/
theorem bsRectangle_nonempty {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    (bsRectangle N m).Nonempty :=
  ⟨1, (mem_bsRectangle_iff N m).mpr ⟨0, Nat.pos_of_ne_zero (pow_ne_zero m (by omega)),
    0, by omega, by simp⟩⟩

/-- For `1 ≤ N`, `bsRectangle N` is monotone in height `m`. -/
theorem bsRectangle_mono {N : ℕ} (hN : 1 ≤ N) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    bsRectangle N m₁ ⊆ bsRectangle N m₂ := fun g hg ↦ by
  rcases (mem_bsRectangle_iff N m₁).mp hg with ⟨k, hk, i, hi, rfl⟩
  exact (mem_bsRectangle_iff N m₂).mpr
    ⟨k, lt_of_lt_of_le hk (Nat.pow_le_pow_right hN hm), i, lt_of_lt_of_le hi hm, rfl⟩

/-- Exact cardinality of the set difference `bsRectangle N (m + 1) \ bsRectangle N m` for `1 ≤ N`:
$$|R_{m+1} \setminus R_m| = N^m (m (N - 1) + N).$$ -/
theorem card_sdiff_bsRectangle_succ {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    ((bsRectangle N (m + 1) : Set (BaumslagSolitar 1 (N : ℤ))) \
      (bsRectangle N m : Set (BaumslagSolitar 1 (N : ℤ)))).ncard =
      N ^ m * (m * (N - 1) + N) := by
  classical
  rw [← Finset.coe_sdiff, Set.ncard_coe_finset,
    Finset.card_sdiff_of_subset (bsRectangle_mono hN (Nat.le_succ m)),
    card_bsRectangle hN (m + 1), card_bsRectangle hN m, pow_succ]
  have hsub : m * (N - 1) + N = (m + 1) * N - m := by
    have h1 : m * (N - 1) = m * N - m := by rw [Nat.mul_sub_left_distrib, mul_one]
    have h2 : m ≤ m * N := Nat.le_mul_of_pos_right m hN
    have h3 : (m + 1) * N = m * N + N := by ring
    omega
  rw [hsub, Nat.mul_sub_left_distrib]
  ring_nf

private lemma card_symmDiff_image_mul_right {G : Type*} [Group G] [DecidableEq G]
    (R : Finset G) (s : G) :
    (R.image (· * s) ∆ R).card = 2 * (R.filter fun u ↦ u * s ∉ R).card := by
  have hcard_eq : (R.image (· * s)).card = R.card :=
    Finset.card_image_of_injective R (mul_left_injective s)
  have h1 : (R.image (· * s) ∆ R).card =
      (R.image (· * s) \ R).card + (R \ R.image (· * s)).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have ha := Finset.card_sdiff_add_card_inter (R.image (· * s)) R
  have hb := Finset.card_sdiff_add_card_inter R (R.image (· * s))
  rw [Finset.inter_comm] at hb
  have h3 : (R.image (· * s) \ R).card = (R.filter fun u ↦ u * s ∉ R).card := by
    refine Finset.card_bij (fun x _ ↦ x * s⁻¹) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ mul_right_cancel h)
      (fun u hu ↦ ?_)
    · rcases Finset.mem_sdiff.mp hx with ⟨himg, hxR⟩
      rcases Finset.mem_image.mp himg with ⟨u, hu, rfl⟩
      simpa [Finset.mem_filter, mul_assoc] using ⟨hu, hxR⟩
    · rcases Finset.mem_filter.mp hu with ⟨huR, hus⟩
      exact ⟨u * s, Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ huR, hus⟩, by simp⟩
  omega

private lemma card_filter_mul_inv_eq {G : Type*} [Group G] [DecidableEq G]
    (R : Finset G) (s : G) :
    (R.filter fun u ↦ u * s⁻¹ ∉ R).card = (R.filter fun u ↦ u * s ∉ R).card := by
  have h1 : (R.filter fun u ↦ u * s⁻¹ ∉ R) = R \ R.image (· * s) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image]
    exact and_congr_right fun _ ↦ ⟨fun h ⟨v, hv, heq⟩ ↦ h (by simpa [← heq, mul_assoc] using hv),
      fun h hinv ↦ h ⟨u * s⁻¹, hinv, by simp⟩⟩
  have h2 : (R.image (· * s)).card = R.card :=
    Finset.card_image_of_injective R (mul_left_injective s)
  have ha := Finset.card_sdiff_add_card_inter (R.image (· * s)) R
  have hb := Finset.card_sdiff_add_card_inter R (R.image (· * s))
  rw [Finset.inter_comm] at hb
  have h4 := card_symmDiff_image_mul_right R s
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff] at h4
  rw [h1]
  omega

private lemma card_filter_bsRectangle_mul_t {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    [DecidableEq (BaumslagSolitar 1 (N : ℤ))] :
    ((bsRectangle N m).filter fun u ↦ u * t 1 (N : ℤ) ∉ bsRectangle N m).card = N ^ m := by
  have hinj := bs_a_zpow_mul_t_pow_injective (N := N) (by omega)
  rw [← Finset.card_range (N ^ m)]
  symm
  refine Finset.card_bij (fun k _ ↦ (a 1 (N : ℤ)) ^ (k : ℤ) * (t 1 (N : ℤ)) ^ (m - 1))
    (fun k hk ↦ Finset.mem_filter.mpr
      ⟨(mem_bsRectangle_iff N m).mpr ⟨k, Finset.mem_range.mp hk, m - 1, by omega, rfl⟩,
       fun hmem ↦ by
        rcases (mem_bsRectangle_iff N m).mp hmem with ⟨k', _, i', hi', heq⟩
        have heq' : (a 1 (N : ℤ)) ^ (k : ℤ) * (t 1 (N : ℤ)) ^ m =
            (a 1 (N : ℤ)) ^ (k' : ℤ) * (t 1 (N : ℤ)) ^ i' := by
          simpa [mul_assoc, ← pow_succ, Nat.sub_add_cancel hm] using heq
        have hp := hinj (a₁ := ((k : ℤ), m)) (a₂ := ((k' : ℤ), i')) heq'
        simp only [Prod.mk.injEq] at hp
        omega⟩)
    (fun k₁ _ k₂ _ h ↦ by
      have hp := hinj (a₁ := ((k₁ : ℤ), m - 1)) (a₂ := ((k₂ : ℤ), m - 1)) h
      simp only [Prod.mk.injEq, Nat.cast_inj] at hp
      exact hp.1)
    (fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨huR, hut⟩
      rcases (mem_bsRectangle_iff N m).mp huR with ⟨k, hk, i, hi, rfl⟩
      have hieq : i = m - 1 := by
        by_contra hne
        apply hut
        rw [mul_assoc, ← pow_succ]
        exact (mem_bsRectangle_iff N m).mpr ⟨k, hk, i + 1, by omega, rfl⟩
      exact ⟨k, Finset.mem_range.mpr hk, by rw [hieq]⟩)

private lemma card_symmDiff_bsRectangle_mul_t {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    [DecidableEq (BaumslagSolitar 1 (N : ℤ))] :
    ((bsRectangle N m).image (· * t 1 (N : ℤ)) ∆ bsRectangle N m).card = 2 * N ^ m := by
  rw [card_symmDiff_image_mul_right, card_filter_bsRectangle_mul_t hN hm]

private lemma card_filter_bsRectangle_mul_a {N m : ℕ} (hN : 1 ≤ N)
    [DecidableEq (BaumslagSolitar 1 (N : ℤ))] :
    ((bsRectangle N m).filter fun u ↦ u * a 1 (N : ℤ) ∉ bsRectangle N m).card =
      ∑ i ∈ Finset.range m, N ^ i := by
  have hinj := bs_a_zpow_mul_t_pow_injective (N := N) (by omega)
  let S : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range m).sigma fun i ↦ Finset.Ico (N ^ m - N ^ i) (N ^ m)
  have hS_card : S.card = ∑ i ∈ Finset.range m, N ^ i := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : N ^ i ≤ N ^ m := Nat.pow_le_pow_right hN (Finset.mem_range.mp hi).le
    rw [Nat.card_Ico]
    omega
  rw [← hS_card]
  symm
  refine Finset.card_bij (fun p _ ↦ (a 1 (N : ℤ)) ^ (p.2 : ℤ) * (t 1 (N : ℤ)) ^ p.1)
    (fun ⟨i, k⟩ hp ↦ by
      rcases Finset.mem_sigma.mp hp with ⟨hi, hk⟩
      dsimp only at hi hk ⊢
      have him : i < m := Finset.mem_range.mp hi
      rcases Finset.mem_Ico.mp hk with ⟨hk_lo, hk_hi⟩
      have hi_le : N ^ i ≤ N ^ m := Nat.pow_le_pow_right hN him.le
      refine Finset.mem_filter.mpr ⟨(mem_bsRectangle_iff N m).mpr ⟨k, hk_hi, i, him, rfl⟩,
        fun hmem ↦ by
          rcases (mem_bsRectangle_iff N m).mp hmem with ⟨k', hk', i', _, heq⟩
          rw [bs_a_zpow_mul_t_pow_mul_a] at heq
          have heq' : (a 1 (N : ℤ)) ^ ((k + N ^ i : ℕ) : ℤ) * (t 1 (N : ℤ)) ^ i =
              (a 1 (N : ℤ)) ^ (k' : ℤ) * (t 1 (N : ℤ)) ^ i' := by
            simpa [Nat.cast_add, Nat.cast_pow] using heq
          have hp' := hinj (a₁ := (((k + N ^ i : ℕ) : ℤ), i)) (a₂ := ((k' : ℤ), i')) heq'
          simp only [Prod.mk.injEq, Nat.cast_inj] at hp'
          omega⟩)
    (fun ⟨i₁, k₁⟩ _ ⟨i₂, k₂⟩ _ h ↦ by
      have hp' := hinj (a₁ := ((k₁ : ℤ), i₁)) (a₂ := ((k₂ : ℤ), i₂)) h
      simp only [Prod.mk.injEq, Nat.cast_inj] at hp'
      cases hp'.1
      cases hp'.2
      rfl)
    (fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨huR, hua⟩
      rcases (mem_bsRectangle_iff N m).mp huR with ⟨k, hk, i, hi, rfl⟩
      have hk_lo : N ^ m - N ^ i ≤ k := by
        by_contra hlt
        apply hua
        rw [bs_a_zpow_mul_t_pow_mul_a]
        exact (mem_bsRectangle_iff N m).mpr
          ⟨k + N ^ i, by omega, i, hi, by simp [Nat.cast_add, Nat.cast_pow]⟩
      exact ⟨⟨i, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hi,
        Finset.mem_Ico.mpr ⟨hk_lo, hk⟩⟩, rfl⟩)

private lemma card_symmDiff_bsRectangle_mul_a {N m : ℕ} (hN : 1 ≤ N)
    [DecidableEq (BaumslagSolitar 1 (N : ℤ))] :
    ((bsRectangle N m).image (· * a 1 (N : ℤ)) ∆ bsRectangle N m).card =
      2 * ∑ i ∈ Finset.range m, N ^ i := by
  rw [card_symmDiff_image_mul_right, card_filter_bsRectangle_mul_a hN]

private lemma sum_pow_mul_pred (N m : ℕ) (hN : 1 ≤ N) :
    (∑ i ∈ Finset.range m, N ^ i) * (N - 1) = N ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h1 : 1 ≤ N ^ m := Nat.one_le_pow m N hN
    have h2 : N ^ m * (N - 1) = N ^ (m + 1) - N ^ m := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
    have h3 : N ^ m ≤ N ^ (m + 1) := Nat.pow_le_pow_right hN (Nat.le_succ m)
    omega

private lemma card_symmDiff_bsRectangle_mul_a_mul_pred {N m : ℕ} (hN : 1 ≤ N)
    [DecidableEq (BaumslagSolitar 1 (N : ℤ))] :
    ((bsRectangle N m).image (· * a 1 (N : ℤ)) ∆ bsRectangle N m).card * (N - 1) =
      2 * (N ^ m - 1) := by
  rw [card_symmDiff_bsRectangle_mul_a hN, mul_assoc, sum_pow_mul_pred N m hN]

private lemma card_image_mul_right_symmDiff_inv {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (g : G) :
    (S.image (· * g⁻¹) ∆ S).card = (S.image (· * g) ∆ S).card := by
  have hinj : Function.Injective (· * g : G → G) := mul_left_injective g
  have h1 : (S.image (· * g⁻¹) ∆ S).image (· * g) = S ∆ S.image (· * g) := by
    rw [Finset.image_symmDiff _ _ hinj, Finset.image_image]
    have hcomp : ((· * g) ∘ (· * g⁻¹) : G → G) = id := funext fun x ↦ by simp
    rw [hcomp, Finset.image_id]
  rw [← Finset.card_image_of_injective _ hinj, h1, symmDiff_comm]

private lemma card_image_mul_right_symmDiff_mul_le {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (g₁ g₂ : G) :
    (S.image (· * (g₁ * g₂)) ∆ S).card ≤
      (S.image (· * g₁) ∆ S).card + (S.image (· * g₂) ∆ S).card := by
  have hinj : Function.Injective (· * g₂ : G → G) := mul_left_injective g₂
  have hshift : S.image (· * (g₁ * g₂)) ∆ S.image (· * g₂) =
      (S.image (· * g₁) ∆ S).image (· * g₂) := by
    rw [Finset.image_symmDiff _ _ hinj, Finset.image_image]
    congr 1; ext x; simp
  calc (S.image (· * (g₁ * g₂)) ∆ S).card
      ≤ ((S.image (· * (g₁ * g₂)) ∆ S.image (· * g₂)) ∪ (S.image (· * g₂) ∆ S)).card :=
        Finset.card_le_card (symmDiff_triangle _ _ _)
    _ ≤ (S.image (· * (g₁ * g₂)) ∆ S.image (· * g₂)).card + (S.image (· * g₂) ∆ S).card :=
        Finset.card_union_le _ _
    _ = (S.image (· * g₁) ∆ S).card + (S.image (· * g₂) ∆ S).card := by
        rw [hshift, Finset.card_image_of_injective _ hinj]

private lemma isRightFoelnerSeq_of_closure_eq_top {G : Type*} [Group G] [DecidableEq G]
    {F : ℕ → Finset G} {S : Set G} (hne : ∀ n, (F n).Nonempty)
    (hS : Subgroup.closure S = ⊤)
    (hlim : ∀ s ∈ S,
      Tendsto (fun n ↦ (((F n).image (· * s) ∆ F n).card : ℝ) / ((F n).card : ℝ))
        atTop (𝓝 0)) :
    SymbolicDynamics.FullShift.IsRightFoelnerSeq F := by
  let H : Subgroup G :=
    { carrier := {g : G | Tendsto
        (fun n ↦ (((F n).image (· * g) ∆ F n).card : ℝ) / ((F n).card : ℝ)) atTop (𝓝 0)}
      one_mem' := by
        have h1 : ∀ n, (((F n).image (· * (1 : G)) ∆ F n).card : ℝ) / ((F n).card : ℝ) = 0 := by
          intro n
          have heq : (F n).image (· * (1 : G)) = F n := by ext x; simp
          rw [heq, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty, Nat.cast_zero, zero_div]
        exact tendsto_const_nhds.congr fun n ↦ (h1 n).symm
      inv_mem' := fun {g} hg ↦ hg.congr fun n ↦ by rw [card_image_mul_right_symmDiff_inv]
      mul_mem' := fun {g₁ g₂} h₁ h₂ ↦ by
        refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_)
          (by simpa only [add_zero] using h₁.add h₂)
        have hle : (((F n).image (· * (g₁ * g₂)) ∆ F n).card : ℝ) ≤
            (((F n).image (· * g₁) ∆ F n).card : ℝ) +
              (((F n).image (· * g₂) ∆ F n).card : ℝ) := by
          exact_mod_cast card_image_mul_right_symmDiff_mul_le (F n) g₁ g₂
        rw [← add_div]
        exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _) }
  have htop : (⊤ : Subgroup G) ≤ H := by
    rw [← hS]; exact (Subgroup.closure_le H).mpr hlim
  exact SymbolicDynamics.FullShift.isRightFoelnerSeq_iff_finset.mpr
    ⟨hne, fun g ↦ htop (Subgroup.mem_top g)⟩

/-- For every `2 ≤ N`, the rectangles `m ↦ bsRectangle N (m + 1)` form a right Følner sequence in
`BaumslagSolitar 1 (N : ℤ)`. -/
theorem bsRectangle_isRightFoelnerSeq {N : ℕ} (hN : 2 ≤ N) :
    SymbolicDynamics.FullShift.IsRightFoelnerSeq (fun m ↦ bsRectangle N (m + 1)) := by
  classical
  refine isRightFoelnerSeq_of_closure_eq_top (S := bsGenSet N)
    (fun m ↦ bsRectangle_nonempty (by omega) (Nat.succ_pos m))
    ((bsGenSet_def N).symm ▸ closure_a_t 1 (N : ℤ)) ?_
  intro s hs
  rcases (mem_bsGenSet_iff N).mp hs with rfl | rfl
  · refine squeeze_zero (g := fun m : ℕ ↦ (2 : ℝ) / ((m + 1 : ℕ) : ℝ)) (fun _ ↦ by positivity)
      (fun m ↦ ?_) ((tendsto_const_div_atTop_nhds_zero_nat 2).comp (tendsto_add_atTop_nat 1))
    rw [card_bsRectangle (by omega)]
    have hle : ((bsRectangle N (m + 1)).image (· * a 1 (N : ℤ)) ∆ bsRectangle N (m + 1)).card ≤
        2 * N ^ (m + 1) := by
      have hmul := card_symmDiff_bsRectangle_mul_a_mul_pred (N := N) (m := m + 1) (by omega)
      calc ((bsRectangle N (m + 1)).image (· * a 1 (N : ℤ)) ∆ bsRectangle N (m + 1)).card
          ≤ ((bsRectangle N (m + 1)).image (· * a 1 (N : ℤ)) ∆ bsRectangle N (m + 1)).card *
              (N - 1) := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ 2 * N ^ (m + 1) := hmul ▸ Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
    have hpow_pos : (0 : ℝ) < (N ^ (m + 1) : ℝ) := by positivity
    have hleR : (((bsRectangle N (m + 1)).image (· * a 1 (N : ℤ)) ∆
        bsRectangle N (m + 1)).card : ℝ) ≤ 2 * (N ^ (m + 1) : ℝ) := by exact_mod_cast hle
    calc ((((bsRectangle N (m + 1)).image (· * a 1 (N : ℤ)) ∆ bsRectangle N (m + 1)).card : ℝ)) /
          (((m + 1) * N ^ (m + 1) : ℕ) : ℝ)
        ≤ (2 * (N ^ (m + 1) : ℝ)) / (((m + 1 : ℕ) : ℝ) * (N ^ (m + 1) : ℝ)) := by
            rw [Nat.cast_mul, Nat.cast_pow]
            exact div_le_div_of_nonneg_right hleR (by positivity)
      _ = (2 : ℝ) / ((m + 1 : ℕ) : ℝ) := mul_div_mul_right _ _ hpow_pos.ne'
  · exact ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun m ↦ by
        rw [card_symmDiff_bsRectangle_mul_t (by omega) (Nat.succ_pos m),
          card_bsRectangle (by omega)]
        have hpow_pos : (0 : ℝ) < (N ^ (m + 1) : ℝ) := by positivity
        simp [Nat.cast_mul, Nat.cast_pow, mul_div_mul_right _ _ hpow_pos.ne']

private lemma ncard_edgeBoundarySet_bsCayley {N : ℕ} (hN : 2 ≤ N)
    [DecidableEq (BaumslagSolitar 1 (N : ℤ))] (R : Finset (BaumslagSolitar 1 (N : ℤ))) :
    ((bsCayley N).edgeBoundarySet (R : Set (BaumslagSolitar 1 (N : ℤ)))).ncard =
      (R.image (· * a 1 (N : ℤ)) ∆ R).card + (R.image (· * t 1 (N : ℤ)) ∆ R).card := by
  rcases bs_generators_pairwise_distinct hN with ⟨_, _, ha_inv, hb_inv, hab, hab_inv, ha_inv_b,
    ha_inv_b_inv⟩
  let dirs : Finset (BaumslagSolitar 1 (N : ℤ)) :=
    {a 1 (N : ℤ), (a 1 (N : ℤ))⁻¹, t 1 (N : ℤ), (t 1 (N : ℤ))⁻¹}
  let P : Finset (BaumslagSolitar 1 (N : ℤ) × BaumslagSolitar 1 (N : ℤ)) :=
    (R ×ˢ dirs).filter fun p ↦ p.1 * p.2 ∉ R
  have hBfin : ((bsCayley N).edgeBoundarySet (R : Set (BaumslagSolitar 1 (N : ℤ)))).Finite :=
    (bsCayley N).finite_edgeBoundarySet_of_finite (Finset.finite_toSet R)
  have hB_eq : hBfin.toFinset.card = P.card := by
    refine (Finset.card_bij (fun p _ ↦ s(p.1, p.1 * p.2)) ?_ ?_ ?_).symm
    · intro ⟨u, s⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hus⟩
      rcases Finset.mem_product.mp hprod with ⟨huR, hs⟩
      rw [hBfin.mem_toFinset, SimpleGraph.mem_edgeBoundarySet_mk]
      refine ⟨(bsCayley_adj_iff_signed (by omega) u (u * s)).mpr ?_,
        Or.inl ⟨Finset.mem_coe.mpr huR, by simpa using hus⟩⟩
      simp only [dirs, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> tauto
    · intro ⟨u₁, s₁⟩ hp₁ ⟨u₂, s₂⟩ hp₂ heq
      have hu₁ : u₁ ∈ R := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
      have hus₂ : u₂ * s₂ ∉ R := (Finset.mem_filter.mp hp₂).2
      rcases Sym2.eq_iff.mp heq with ⟨rfl, hmul⟩ | ⟨hbad, _⟩
      · exact Prod.ext rfl (mul_left_cancel hmul)
      · exact (hus₂ (hbad ▸ hu₁)).elim
    · intro e he
      refine Sym2.ind (fun u v huv ↦ ?_) e (hBfin.mem_toFinset.mp he)
      rw [SimpleGraph.mem_edgeBoundarySet_mk] at huv
      have mkMem {x s : BaumslagSolitar 1 (N : ℤ)} {y : Sym2 (BaumslagSolitar 1 (N : ℤ))}
          (hx : x ∈ R) (hs : s ∈ dirs) (hy : x * s ∉ R) (he : s(x, x * s) = y) :
          ∃ p, ∃ (_ : p ∈ P), s(p.1, p.1 * p.2) = y :=
        ⟨(x, s), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hs⟩, hy⟩, he⟩
      rcases huv with ⟨hadj, ⟨huR, hvR⟩ | ⟨hvR, huR⟩⟩
      · rcases (bsCayley_adj_iff_signed (by omega) u v).mp hadj with rfl | rfl | rfl | rfl <;>
          exact mkMem huR (by simp [dirs]) hvR rfl
      · rcases (bsCayley_adj_iff_signed (by omega) v u).mp hadj.symm with rfl | rfl | rfl | rfl <;>
          exact mkMem hvR (by simp [dirs]) huR Sym2.eq_swap
  have hP_card : P.card = ∑ s ∈ dirs, (R.filter fun u ↦ u * s ∉ R).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := P) (t := dirs)
      (fun p hp ↦ Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)]
    refine Finset.sum_congr rfl fun s hs ↦ Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpP, hps⟩
        rcases Finset.mem_filter.mp hpP with ⟨hprod, hus⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).1, hps ▸ hus⟩)
      (fun p₁ hp₁ p₂ hp₂ h1 ↦ Prod.ext h1
        ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm))
      (fun u hu ↦ by
        rcases Finset.mem_filter.mp hu with ⟨huR, hus⟩
        exact ⟨(u, s), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huR, hs⟩, hus⟩, rfl⟩, rfl⟩)
  have h1 : a 1 (N : ℤ) ∉ ({(a 1 (N : ℤ))⁻¹, t 1 (N : ℤ), (t 1 (N : ℤ))⁻¹} :
      Finset (BaumslagSolitar 1 (N : ℤ))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have h2 : (a 1 (N : ℤ))⁻¹ ∉ ({t 1 (N : ℤ), (t 1 (N : ℤ))⁻¹} :
      Finset (BaumslagSolitar 1 (N : ℤ))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [Set.ncard_eq_toFinset_card _ hBfin, hB_eq, hP_card]
  simp only [dirs, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair hb_inv,
    card_filter_mul_inv_eq, card_symmDiff_image_mul_right]
  omega

/-- Exact edge-boundary cardinality of `bsRectangle N m` in `bsCayley N`:
$$|\partial_E R_m| = 2 \sum_{i = 0}^{m} N^i.$$ -/
theorem ncard_edgeBoundarySet_bsRectangle {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) :
    ((bsCayley N).edgeBoundarySet (bsRectangle N m : Set (BaumslagSolitar 1 (N : ℤ)))).ncard =
      2 * ∑ i ∈ Finset.range (m + 1), N ^ i := by
  classical
  rw [ncard_edgeBoundarySet_bsCayley hN, card_symmDiff_bsRectangle_mul_a (by omega),
    card_symmDiff_bsRectangle_mul_t (by omega) hm, Finset.sum_range_succ, mul_add]

/-- Closed-form edge-boundary identity `|\partial_E R_m| * (N - 1) = 2 * (N ^ (m + 1) - 1)` for
`2 ≤ N` and `1 ≤ m`. -/
theorem ncard_edgeBoundarySet_bsRectangle_mul_pred {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) :
    ((bsCayley N).edgeBoundarySet (bsRectangle N m : Set (BaumslagSolitar 1 (N : ℤ)))).ncard *
        (N - 1) = 2 * (N ^ (m + 1) - 1) := by
  rw [ncard_edgeBoundarySet_bsRectangle hN hm, mul_assoc, sum_pow_mul_pred N (m + 1) (by omega)]

/-- For every `2 ≤ N`, the edge-isoperimetric constant of `bsCayley N` equals `0`. -/
theorem infEdgeIsoperimetricConst_bsCayley_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    (bsCayley N).infEdgeIsoperimetricConst = 0 := by
  refine SimpleGraph.infEdgeIsoperimetricConst_eq_zero_of_tendsto (bsCayley N)
    (F := fun m ↦ bsRectangle N (m + 1))
    (fun m ↦ bsRectangle_nonempty (by omega) (Nat.succ_pos m)) ?_
  refine squeeze_zero (g := fun m : ℕ ↦ (2 * (N : ℝ)) / ((m + 1 : ℕ) : ℝ)) (fun _ ↦ by positivity)
    (fun m ↦ ?_) ((tendsto_const_div_atTop_nhds_zero_nat (2 * (N : ℝ))).comp
      (tendsto_add_atTop_nat 1))
  rw [card_bsRectangle (by omega)]
  have hmul := ncard_edgeBoundarySet_bsRectangle_mul_pred hN (Nat.succ_pos m)
  have hle : ((bsCayley N).edgeBoundarySet
      (bsRectangle N (m + 1) : Set (BaumslagSolitar 1 (N : ℤ)))).ncard ≤ 2 * N ^ (m + 2) := by
    calc ((bsCayley N).edgeBoundarySet
            (bsRectangle N (m + 1) : Set (BaumslagSolitar 1 (N : ℤ)))).ncard
        ≤ ((bsCayley N).edgeBoundarySet
            (bsRectangle N (m + 1) : Set (BaumslagSolitar 1 (N : ℤ)))).ncard * (N - 1) :=
            Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ 2 * N ^ (m + 2) := hmul ▸ Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
  have hpow_pos : (0 : ℝ) < (N ^ (m + 1) : ℝ) := by positivity
  have hleR : (((bsCayley N).edgeBoundarySet
      (bsRectangle N (m + 1) : Set (BaumslagSolitar 1 (N : ℤ)))).ncard : ℝ) ≤
      (2 * (N : ℝ)) * (N ^ (m + 1) : ℝ) := by
    have hpow2 : (2 * N ^ (m + 2) : ℕ) = (2 * N) * N ^ (m + 1) := by
      rw [pow_succ]
      ring
    exact_mod_cast (hpow2 ▸ hle)
  calc ((((bsCayley N).edgeBoundarySet
          (bsRectangle N (m + 1) : Set (BaumslagSolitar 1 (N : ℤ)))).ncard : ℝ)) /
        (((m + 1) * N ^ (m + 1) : ℕ) : ℝ)
      ≤ ((2 * (N : ℝ)) * (N ^ (m + 1) : ℝ)) / (((m + 1 : ℕ) : ℝ) * (N ^ (m + 1) : ℝ)) := by
          rw [Nat.cast_mul, Nat.cast_pow]
          exact div_le_div_of_nonneg_right hleR (by positivity)
    _ = (2 * (N : ℝ)) / ((m + 1 : ℕ) : ℝ) := mul_div_mul_right _ _ hpow_pos.ne'

end Papers.arxiv_2103_04414
