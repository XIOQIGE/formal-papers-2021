module

/- Source paper attribution (adapted work):
   Adapted from: Alexander L. Gavrilyuk, Klaus Metsch, and Francesco Pavese,
   "A modular equality for m-ovoids of elliptic quadrics",
   arXiv:2111.07350 (v1), https://arxiv.org/abs/2111.07350.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2111_07350.CollinearityGraph
public import Papers.arxiv_2111_07350.ModularEquality

/-!
# Lower Bound for $m$ and $1$-Systems on $Q^-(7, q)$

This module formalizes the first part of Section 4 of
Gavrilyuk–Metsch–Pavese (2021) on top of `Papers.arxiv_2111_07350.ModularEquality` and
`Papers.arxiv_2111_07350.CollinearityGraph`:

1. **Line-intersection equations and lower bound**:
   `Papers.arxiv_2111_07350.sum_quadricLinesThrough_ncard_inter_sub_one` (`\eqref{eq:minus1}`),
   `Papers.arxiv_2111_07350.sum_quadricLinesThrough_ncard_inter_sub_one_sq` (`\eqref{eq:minus2}`),
   `Papers.arxiv_2111_07350.sum_quadricLinesThrough_mul_pred_eq` (`\eqref{eq:minus}`), the
   improved lower bound `Papers.arxiv_2111_07350.m_ge_lowerBound_of_isMOvoid` (Theorem
   `\ref{theorembound}`), its rank-`3` corollary
   `Papers.arxiv_2111_07350.add_one_le_of_isMOvoid_rank_three` ($m \ge q + 1$), and
   `Papers.arxiv_2111_07350.sum_quadricLinesThrough_mul_pred_rank_three_eq` (`\eqref{eq:minus3}`).
2. **$1$-systems on $Q^-(7, q)$**:
   `Papers.arxiv_2111_07350.IsOneSystem`, extraction of a `1`-system from a `(q + 1)`-ovoid whose
   points each lie on a quadric line contained in `O`
   (`Papers.arxiv_2111_07350.exists_isOneSystem_of_isMOvoid_rank_three`), and the converse
   construction `Papers.arxiv_2111_07350.isMOvoid_biUnion_of_isOneSystem`.

## Main declarations

- `Papers.arxiv_2111_07350.sum_quadricLinesThrough_ncard_inter_sub_one`,
  `Papers.arxiv_2111_07350.sum_quadricLinesThrough_ncard_inter_sub_one_sq`,
  `Papers.arxiv_2111_07350.sum_quadricLinesThrough_mul_pred_eq`,
  `Papers.arxiv_2111_07350.m_ge_lowerBound_of_isMOvoid`,
  `Papers.arxiv_2111_07350.add_one_le_of_isMOvoid_rank_three`,
  `Papers.arxiv_2111_07350.sum_quadricLinesThrough_mul_pred_rank_three_eq`.
- `Papers.arxiv_2111_07350.IsOneSystem`, `Papers.arxiv_2111_07350.isOneSystem_def`,
  `Papers.arxiv_2111_07350.isOneSystem_iff`,
  `Papers.arxiv_2111_07350.ncard_inter_le_two_of_line_subset_rank_three`,
  `Papers.arxiv_2111_07350.exists_isOneSystem_of_isMOvoid_rank_three`,
  `Papers.arxiv_2111_07350.isMOvoid_biUnion_of_isOneSystem`.

## Source correspondence

- `text12.tex` (`\label{sect:ineq}`, lines 932–986):
  - Definition of $1$-system (lines 936–937): `Papers.arxiv_2111_07350.IsOneSystem`.
  - Theorem `\ref{theorembound}` and `\eqref{eq:minus1}`–`\eqref{eq:minus}` (lines 952–978):
    `sum_quadricLinesThrough_ncard_inter_sub_one`,
    `sum_quadricLinesThrough_ncard_inter_sub_one_sq`, `sum_quadricLinesThrough_mul_pred_eq`,
    `m_ge_lowerBound_of_isMOvoid`.
  - Rank-`3` lower bound, `\eqref{eq:minus3}`, and $1$-system correspondence (lines 980–986):
    `add_one_le_of_isMOvoid_rank_three`, `sum_quadricLinesThrough_mul_pred_rank_three_eq`,
    `exists_isOneSystem_of_isMOvoid_rank_three`, `isMOvoid_biUnion_of_isOneSystem`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2111_07350

open Projectivization

/-! ### 1. Finite-context and line-counting helpers -/

section Helpers

private lemma finite_subspace_of_elliptic {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) :
    Finite (Projectivization.Subspace F V) := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  have : Finite (Submodule F V) :=
    Finite.of_injective (fun W : Submodule F V ↦ (W : Set V)) SetLike.coe_injective
  exact Finite.of_injective Subspace.submodule Subspace.submodule.injective

private lemma finite_proj_of_elliptic {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) :
    Finite (ℙ F V) := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  exact Quotient.finite _

private lemma ncard_biUnion_const {α β : Type*} [Finite α] [Finite β]
    {s : Set α} {f : α → Set β} (hdisj : s.PairwiseDisjoint f) {k : ℕ}
    (hk : ∀ a ∈ s, (f a).ncard = k) :
    (⋃ a ∈ s, f a).ncard = s.ncard * k := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  have hsub : (⋃ a ∈ s, f a).toFinset = s.toFinset.biUnion (fun a ↦ (f a).toFinset) := by
    ext b; simp
  have hdisj' : (s.toFinset : Set α).PairwiseDisjoint (fun a ↦ (f a).toFinset) := by
    intro a ha b hb hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_coe, Set.mem_toFinset] at ha hb
    exact (Set.disjoint_left.mp (hdisj ha hb hne))
      (Set.mem_toFinset.mp hx1) (Set.mem_toFinset.mp hx2)
  rw [Set.ncard_eq_toFinset_card' _, hsub, Finset.card_biUnion hdisj']
  have hsum : ∑ a ∈ s.toFinset, (f a).toFinset.card = ∑ _a ∈ s.toFinset, k := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← Set.ncard_eq_toFinset_card' _]
    exact hk a (Set.mem_toFinset.mp ha)
  rw [hsum, Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card' s]

private lemma pairwiseDisjoint_sdiff_point_through {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {P₀ : ℙ F V} {S : Set (Projectivization.Subspace F V)}
    (hS : ∀ ℓ ∈ S, Module.finrank F ℓ.submodule = 2 ∧ P₀ ∈ ℓ) :
    S.PairwiseDisjoint (fun ℓ ↦ ((ℓ : Set (ℙ F V)) \ {P₀})) := by
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro R ⟨hR₁, hRP₀⟩ ⟨hR₂, _⟩
  apply hne
  have hjoin : ∀ ℓ ∈ S, R ∈ ℓ → joinLine P₀ R = ℓ := fun ℓ hℓ hR ↦ by
    have : Module.Finite F ℓ.submodule :=
      Module.finite_of_finrank_pos (by rw [(hS ℓ hℓ).1]; omega)
    exact Subspace.submodule.injective <| Submodule.eq_of_le_of_finrank_eq
      (Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨(hS ℓ hℓ).2, hR⟩))
      (by rw [finrank_submodule_joinLine_eq_two_iff.mpr (Ne.symm hRP₀), (hS ℓ hℓ).1])
  exact (hjoin ℓ₁ hℓ₁ hR₁).symm.trans (hjoin ℓ₂ hℓ₂ hR₂)

/-- On a finite elliptic quadric `Q`, any line `ℓ ∈ quadricLinesThrough Q P₀` passing through a
point `P₀ ∈ O` satisfies `1 ≤ |ℓ ∩ O|`. -/
theorem one_le_ncard_line_inter
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q)
    {O : Set (ℙ F V)} {P₀ : ℙ F V} (hP₀O : P₀ ∈ O)
    {ℓ : Projectivization.Subspace F V} (hℓ : ℓ ∈ quadricLinesThrough Q P₀) :
    1 ≤ ((ℓ : Set (ℙ F V)) ∩ O).ncard := by
  have := finite_proj_of_elliptic hQ
  have hℓ' := mem_quadricLinesThrough_iff.mp hℓ
  exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨P₀, hℓ'.2.1, hP₀O⟩)

/-- On a finite elliptic quadric `Q`, any line `ℓ ∈ quadricLinesThrough Q P₀` meets `O` in at most
`Nat.card F + 1` points. -/
theorem ncard_line_inter_le_add_one
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q)
    {O : Set (ℙ F V)} {ℓ : Projectivization.Subspace F V} {P₀ : ℙ F V}
    (hℓ : ℓ ∈ quadricLinesThrough Q P₀) :
    ((ℓ : Set (ℙ F V)) ∩ O).ncard ≤ Nat.card F + 1 := by
  have := finite_proj_of_elliptic hQ
  have hℓ' := mem_quadricLinesThrough_iff.mp hℓ
  have hqline : IsQuadricLine Q ℓ := isQuadricLine_iff.mpr ⟨hℓ'.1, hℓ'.2.2⟩
  exact (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)).trans_eq
    (ncard_isQuadricLine hqline)

/-- If a quadric line `ℓ` meets `O` in `Nat.card F + 1` points, then `(ℓ : Set (ℙ F V)) ⊆ O`. -/
theorem quadricLine_subset_of_ncard_inter_eq
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q)
    {O : Set (ℙ F V)} {ℓ : Projectivization.Subspace F V} (hℓ : IsQuadricLine Q ℓ)
    (hc : ((ℓ : Set (ℙ F V)) ∩ O).ncard = Nat.card F + 1) :
    (ℓ : Set (ℙ F V)) ⊆ O := by
  have := finite_proj_of_elliptic hQ
  have heq : (ℓ : Set (ℙ F V)) ∩ O = (ℓ : Set (ℙ F V)) :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_left
      (by rw [hc, ncard_isQuadricLine hℓ]) (Set.toFinite _)
  exact heq ▸ Set.inter_subset_right

end Helpers

/-! ### 2. Line-intersection identities and the lower bound (`Theorem \ref{theorembound}`) -/

section LineSumsAndLowerBound

private lemma quotientWeight_indicator_quadricLinesThroughEquiv
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q)
    {O : Set (ℙ F V)} {P₀ : ℙ F V} (hP₀Q : P₀ ∈ projectiveQuadric Q) (hP₀O : P₀ ∈ O)
    (ℓ : quadricLinesThrough Q P₀) :
    quotientWeight hP₀Q (indicatorWeight O) (quadricLinesThroughEquiv hP₀Q ℓ) =
      ((((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1 : ℕ) : ℤ) := by
  have := finite_proj_of_elliptic hQ
  have h1 : 1 ≤ ((ℓ.1 : Set (ℙ F V)) ∩ O).ncard := one_le_ncard_line_inter hQ hP₀O ℓ.2
  rw [quotientWeight_quadricLinesThroughEquiv, pointWeightSum_indicatorWeight,
    indicatorWeight_of_mem hP₀O]
  zify [h1]

/-- **Equation `\eqref{eq:minus1}`**: for an `m`-ovoid `O` of a finite elliptic quadric `Q` of
rank `r ≥ 1` and any point `P₀ ∈ O`, the sum of `|ℓ ∩ O| - 1` over all lines `ℓ ∈ L(P₀)`
equals `(m - 1) * (q ^ r + 1)`. -/
theorem sum_quadricLinesThrough_ncard_inter_sub_one
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m) {P₀ : ℙ F V} (hP₀O : P₀ ∈ O) :
    (∑ᶠ ℓ : quadricLinesThrough Q P₀, (((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1)) =
      (m - 1) * (Nat.card F ^ r + 1) := by
  classical
  have := finite_proj_of_elliptic hQ
  have := finite_subspace_of_elliptic hQ
  cases nonempty_fintype (quadricLinesThrough Q P₀)
  cases nonempty_fintype (ℙ F V)
  have hP₀Q : P₀ ∈ projectiveQuadric Q := hO.1 hP₀O
  have hm1 : 1 ≤ m := hO.one_le_of_mem hQ hP₀O
  have htan := ncard_pointPolarHyperplane_inter_of_isMOvoid_of_mem hQ hr hO hP₀O
  have hP₀H : P₀ ∈ (pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ O :=
    ⟨mem_pointPolarHyperplane_iff.mpr (arePolarOrthogonal_self_of_mem_projectiveQuadric hP₀Q),
      hP₀O⟩
  have htan_diff : (((pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ O) \ {P₀}).ncard =
      (m - 1) * (Nat.card F ^ r + 1) := by
    have hs := Set.ncard_sdiff (Set.singleton_subset_iff.mpr hP₀H) (Set.toFinite _)
    rw [Set.ncard_singleton, htan] at hs
    omega
  have hpart : (((pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ O) \ {P₀}) =
      ⋃ ℓ ∈ quadricLinesThrough Q P₀, (((ℓ : Set (ℙ F V)) ∩ O) \ {P₀}) := by
    ext R
    simp only [Set.mem_sdiff, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff,
      Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨⟨hRH, hRO⟩, hRP⟩ ↦ ?_, ?_⟩
    · refine ⟨joinLine P₀ R, mem_quadricLinesThrough_iff.mpr ?_, ⟨mem_joinLine_right P₀ R, hRO⟩,
        hRP⟩
      exact ⟨finrank_submodule_joinLine_eq_two_iff.mpr (Ne.symm hRP), mem_joinLine_left P₀ R,
        (joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal hP₀Q (hO.1 hRO)).mpr
          (mem_pointPolarHyperplane_iff.mp hRH)⟩
    · rintro ⟨ℓ, hℓ, ⟨hRℓ, hRO⟩, hRP⟩
      exact ⟨⟨quadricLinesThrough_le_pointPolarHyperplane hP₀Q hℓ hRℓ, hRO⟩, hRP⟩
  have hdisj : (quadricLinesThrough Q P₀).PairwiseDisjoint
      (fun ℓ ↦ (((ℓ : Set (ℙ F V)) ∩ O) \ {P₀})) := by
    have hd := pairwiseDisjoint_sdiff_point_through (P₀ := P₀) (S := quadricLinesThrough Q P₀)
      fun ℓ hℓ ↦ ⟨(mem_quadricLinesThrough_iff.mp hℓ).1, (mem_quadricLinesThrough_iff.mp hℓ).2.1⟩
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    exact Set.disjoint_left.mpr fun R hR₁ hR₂ ↦
      Set.disjoint_left.mp (hd hℓ₁ hℓ₂ hne) ⟨hR₁.1.1, hR₁.2⟩ ⟨hR₂.1.1, hR₂.2⟩
  rw [finsum_eq_sum_of_fintype]
  have hfib : ∀ ℓ : quadricLinesThrough Q P₀,
      ((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1 = (((ℓ.1 : Set (ℙ F V)) ∩ O) \ {P₀}).ncard := fun ℓ ↦ by
    have hP₀_in : P₀ ∈ (ℓ.1 : Set (ℙ F V)) ∩ O :=
      ⟨(mem_quadricLinesThrough_iff.mp ℓ.2).2.1, hP₀O⟩
    have hs := Set.ncard_sdiff (Set.singleton_subset_iff.mpr hP₀_in) (Set.toFinite _)
    have h1 := one_le_ncard_line_inter hQ hP₀O ℓ.2
    rw [Set.ncard_singleton] at hs
    omega
  rw [Finset.sum_congr rfl fun ℓ _ ↦ hfib ℓ]
  have htoFin :
      (∑ ℓ : quadricLinesThrough Q P₀, (((ℓ.1 : Set (ℙ F V)) ∩ O) \ {P₀}).ncard) =
        ∑ ℓ ∈ (quadricLinesThrough Q P₀).toFinset, (((ℓ : Set (ℙ F V)) ∩ O) \ {P₀}).ncard := by
    rw [← Finset.sum_coe_sort (quadricLinesThrough Q P₀).toFinset
      (fun ℓ ↦ (((ℓ : Set (ℙ F V)) ∩ O) \ {P₀}).ncard)]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset.symm)
      _ _ (fun _ ↦ rfl)
  rw [htoFin]
  have hdisj' :
      ((quadricLinesThrough Q P₀).toFinset : Set (Projectivization.Subspace F V)).PairwiseDisjoint
      (fun ℓ ↦ (((ℓ : Set (ℙ F V)) ∩ O) \ {P₀}).toFinset) := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro R hR₁ hR₂
    rw [Finset.mem_coe, Set.mem_toFinset] at hℓ₁ hℓ₂
    exact (Set.disjoint_left.mp (hdisj hℓ₁ hℓ₂ hne))
      (Set.mem_toFinset.mp hR₁) (Set.mem_toFinset.mp hR₂)
  have hbi : ((((pointPolarHyperplane Q P₀ : Set (ℙ F V)) ∩ O) \ {P₀})).toFinset =
      (quadricLinesThrough Q P₀).toFinset.biUnion
        (fun ℓ ↦ (((ℓ : Set (ℙ F V)) ∩ O) \ {P₀}).toFinset) := by
    ext R
    simp only [Set.mem_toFinset, hpart, Set.mem_iUnion, Finset.mem_biUnion, exists_prop]
  rw [← Finset.sum_congr rfl (fun ℓ _ ↦ (Set.ncard_eq_toFinset_card' _).symm),
    ← Finset.card_biUnion hdisj', ← hbi, ← Set.ncard_eq_toFinset_card' _]
  exact htan_diff

/-- **Equation `\eqref{eq:minus2}`**: for an `m`-ovoid `O` of a finite elliptic quadric `Q` of
rank `r ≥ 1` and any point `P₀ ∈ O`, the sum of `(|ℓ ∩ O| - 1)^2` over `ℓ ∈ L(P₀)` equals
`1 + (1 + m * (q - 1))^2 - (q + 1) * (q ^ r + 1) + m * (q ^ r + q)`. -/
theorem sum_quadricLinesThrough_ncard_inter_sub_one_sq
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m) {P₀ : ℙ F V} (hP₀O : P₀ ∈ O) :
    ((∑ᶠ ℓ : quadricLinesThrough Q P₀,
        (((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1) ^ 2 : ℕ) : ℤ) =
      1 + (1 + (m : ℤ) * ((Nat.card F : ℤ) - 1)) ^ 2 -
        ((Nat.card F : ℤ) + 1) * ((Nat.card F : ℤ) ^ r + 1) +
        (m : ℤ) * ((Nat.card F : ℤ) ^ r + (Nat.card F : ℤ)) := by
  classical
  have := finite_subspace_of_elliptic hQ
  have hP₀Q : P₀ ∈ projectiveQuadric Q := hO.1 hP₀O
  have hQ' := isEllipticQuadricForm_quotientQuadricForm hQ hr hP₀Q
  have := finite_proj_of_elliptic hQ'
  cases nonempty_fintype (quadricLinesThrough Q P₀)
  cases nonempty_fintype (ℙ F (TangentQuotient Q P₀))
  have hnorm := weightedNormSq_quotientWeight_indicator hQ hr hO hP₀Q
  rw [indicatorWeight_of_mem hP₀O, one_mul] at hnorm
  rw [← hnorm, finsum_eq_sum_of_fintype]
  push_cast
  rw [weightedNormSq_eq_pointWeightSum_quadric (fun y hy ↦ quotientWeight_of_notMem hP₀Q _ hy),
    pointWeightSum_eq_sum_toFinset]
  dsimp only
  let _ := Fintype.ofFinite ↥(projectiveQuadric (quotientQuadricForm Q P₀ hP₀Q))
  let eToFin : quadricLinesThrough Q P₀ ≃
      (projectiveQuadric (quotientQuadricForm Q P₀ hP₀Q)).toFinset :=
    (quadricLinesThroughEquiv hP₀Q).trans (Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset.symm)
  rw [← Finset.sum_coe_sort (projectiveQuadric (quotientQuadricForm Q P₀ hP₀Q)).toFinset
    (fun y ↦ (quotientWeight hP₀Q (indicatorWeight O) y) ^ 2)]
  refine Fintype.sum_equiv eToFin _ _ fun ℓ ↦ ?_
  dsimp only [eToFin, Equiv.trans_apply, Equiv.subtypeEquivRight_apply]
  rw [quotientWeight_indicator_quadricLinesThroughEquiv hQ hP₀Q hP₀O ℓ]

/-- **Equation `\eqref{eq:minus}`**: for an `m`-ovoid `O` of a finite elliptic quadric `Q` of
rank `r ≥ 1` and any point `P₀ ∈ O`, with `t_ℓ = |ℓ ∩ O| - 1`,
`∑_{ℓ ∈ L(P₀)} t_ℓ * (t_ℓ - 1) = m^2 * (q - 1)^2 + 3 * m * (q - 1) - q^(r + 1) - q + 2`. -/
theorem sum_quadricLinesThrough_mul_pred_eq
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m) {P₀ : ℙ F V} (hP₀O : P₀ ∈ O) :
    ((∑ᶠ ℓ : quadricLinesThrough Q P₀,
        (((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1) *
          ((((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1) - 1) : ℕ) : ℤ) =
      (m : ℤ) ^ 2 * ((Nat.card F : ℤ) - 1) ^ 2 + 3 * (m : ℤ) * ((Nat.card F : ℤ) - 1) -
        (Nat.card F : ℤ) ^ (r + 1) - (Nat.card F : ℤ) + 2 := by
  classical
  have := finite_subspace_of_elliptic hQ
  cases nonempty_fintype (quadricLinesThrough Q P₀)
  have h1 := sum_quadricLinesThrough_ncard_inter_sub_one hQ hr hO hP₀O
  have h2 := sum_quadricLinesThrough_ncard_inter_sub_one_sq hQ hr hO hP₀O
  rw [finsum_eq_sum_of_fintype] at h1 h2 ⊢
  have hm1 : 1 ≤ m := hO.one_le_of_mem hQ hP₀O
  have h1z : (∑ ℓ : quadricLinesThrough Q P₀,
        ((((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1 : ℕ) : ℤ)) =
      ((m : ℤ) - 1) * ((Nat.card F : ℤ) ^ r + 1) := by
    have h1' := congrArg (Nat.cast (R := ℤ)) h1
    push_cast [hm1] at h1'
    exact h1'
  have hid : ((∑ ℓ : quadricLinesThrough Q P₀,
        (((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1) *
          ((((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1) - 1) : ℕ) : ℤ) =
      ∑ ℓ : quadricLinesThrough Q P₀,
        ((((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1 : ℕ) : ℤ) *
          (((((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1 : ℕ) : ℤ) - 1) := by
    push_cast
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    set t : ℕ := ((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · simp [ht0]
    · simp [Int.ofNat_sub htpos]
  have hid2 : ∑ ℓ : quadricLinesThrough Q P₀,
        ((((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1 : ℕ) : ℤ) *
          (((((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1 : ℕ) : ℤ) - 1) =
      (∑ ℓ : quadricLinesThrough Q P₀,
          ((((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1 : ℕ) : ℤ) ^ 2) -
        (∑ ℓ : quadricLinesThrough Q P₀,
          ((((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1 : ℕ) : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [hid, hid2]
  push_cast at h2
  rw [h2, h1z, pow_succ']
  ring

private lemma quad_poly_nonneg_of_isMOvoid
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m) (hm : 0 < m) :
    (0 : ℤ) ≤
      (m : ℤ) ^ 2 * ((Nat.card F : ℤ) - 1) ^ 2 + 3 * (m : ℤ) * ((Nat.card F : ℤ) - 1) -
        (Nat.card F : ℤ) ^ (r + 1) - (Nat.card F : ℤ) + 2 := by
  have hr : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    obtain ⟨_, hm0⟩ := hO.eq_empty_and_zero_of_rank_zero hQ
    omega
  have hOne : O.Nonempty := Set.nonempty_iff_ne_empty.mpr
    ((hO.eq_empty_iff_zero hQ).not.mpr hm.ne')
  obtain ⟨P₀, hP₀O⟩ := hOne
  rw [← sum_quadricLinesThrough_mul_pred_eq hQ hr hO hP₀O]
  exact Int.natCast_nonneg _

/-- **Theorem `\ref{theorembound}`**: if an elliptic quadric `Q` of rank `r` over a finite field
`F` of cardinality `q` admits an `m`-ovoid `O` with `m > 0`, then
`(Real.sqrt (4 * q^(r + 1) + 4 * q + 1) - 3) / (2 * (q - 1)) ≤ m`. -/
theorem m_ge_lowerBound_of_isMOvoid
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m) (hm : 0 < m) :
    (Real.sqrt (4 * (Nat.card F : ℝ) ^ (r + 1) + 4 * (Nat.card F : ℝ) + 1) - 3) /
      (2 * ((Nat.card F : ℝ) - 1)) ≤ (m : ℝ) := by
  have hpoly : (0 : ℝ) ≤
      (m : ℝ) ^ 2 * ((Nat.card F : ℝ) - 1) ^ 2 + 3 * (m : ℝ) * ((Nat.card F : ℝ) - 1) -
        (Nat.card F : ℝ) ^ (r + 1) - (Nat.card F : ℝ) + 2 := by
    exact_mod_cast quad_poly_nonneg_of_isMOvoid hQ hO hm
  have hq : (2 : ℝ) ≤ Nat.card F := by exact_mod_cast (Finite.one_lt_card : 2 ≤ Nat.card F)
  have hden : (0 : ℝ) < 2 * ((Nat.card F : ℝ) - 1) := by linarith
  have hsq : 4 * (Nat.card F : ℝ) ^ (r + 1) + 4 * (Nat.card F : ℝ) + 1 ≤
      (2 * (m : ℝ) * ((Nat.card F : ℝ) - 1) + 3) ^ 2 := by
    linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnonneg : 0 ≤ 2 * (m : ℝ) * ((Nat.card F : ℝ) - 1) + 3 := by nlinarith
  have hsqrt : Real.sqrt (4 * (Nat.card F : ℝ) ^ (r + 1) + 4 * (Nat.card F : ℝ) + 1) ≤
      2 * (m : ℝ) * ((Nat.card F : ℝ) - 1) + 3 :=
    Real.sqrt_le_iff.mpr ⟨hnonneg, hsq⟩
  exact (div_le_iff₀ hden).mpr (by linarith)

/-- **Rank-`3` lower bound**: any nonempty `m`-ovoid of $Q^-(7, q)$ satisfies `q + 1 ≤ m`. -/
theorem add_one_le_of_isMOvoid_rank_three
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 3 Q)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m) (hm : 0 < m) :
    Nat.card F + 1 ≤ m := by
  have hpoly := quad_poly_nonneg_of_isMOvoid hQ hO hm
  by_contra hlt
  have hmq : (m : ℤ) ≤ (Nat.card F : ℤ) := by omega
  have hq : (2 : ℤ) ≤ (Nat.card F : ℤ) := by
    exact_mod_cast (Finite.one_lt_card : 2 ≤ Nat.card F)
  have hm0 : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
  have hsub1 : (0 : ℤ) ≤ (Nat.card F : ℤ) - 1 := by omega
  have hsubm : (0 : ℤ) ≤ (Nat.card F : ℤ) - (m : ℤ) := by omega
  have hmon : (m : ℤ) ^ 2 * ((Nat.card F : ℤ) - 1) ^ 2 +
      3 * (m : ℤ) * ((Nat.card F : ℤ) - 1) ≤
      (Nat.card F : ℤ) ^ 2 * ((Nat.card F : ℤ) - 1) ^ 2 +
      3 * (Nat.card F : ℤ) * ((Nat.card F : ℤ) - 1) := by
    have h1 : 0 ≤ ((Nat.card F : ℤ) - m) * ((Nat.card F : ℤ) + m) * ((Nat.card F : ℤ) - 1) ^ 2 :=
      mul_nonneg (mul_nonneg hsubm (by omega)) (sq_nonneg _)
    have h2 : 0 ≤ 3 * ((Nat.card F : ℤ) - m) * ((Nat.card F : ℤ) - 1) :=
      mul_nonneg (mul_nonneg (by omega) hsubm) hsub1
    linarith
  have hneg : (Nat.card F : ℤ) ^ 2 * ((Nat.card F : ℤ) - 1) ^ 2 +
      3 * (Nat.card F : ℤ) * ((Nat.card F : ℤ) - 1) -
      (Nat.card F : ℤ) ^ (3 + 1) - (Nat.card F : ℤ) + 2 < 0 := by
    have hid : (Nat.card F : ℤ) ^ 2 * ((Nat.card F : ℤ) - 1) ^ 2 +
        3 * (Nat.card F : ℤ) * ((Nat.card F : ℤ) - 1) -
        (Nat.card F : ℤ) ^ (3 + 1) - (Nat.card F : ℤ) + 2 =
        -(2 * ((Nat.card F : ℤ) - 1) * ((Nat.card F : ℤ) ^ 2 - (Nat.card F : ℤ) + 1)) := by
      ring
    rw [hid]
    nlinarith
  linarith

/-- **Equation `\eqref{eq:minus3}`**: for a `(q + 1)`-ovoid `O` of $Q^-(7, q)$ and `P₀ ∈ O`,
with `t_ℓ = |ℓ ∩ O| - 1`, `∑_{ℓ ∈ L(P₀)} t_ℓ * (t_ℓ - 1) = q * (q - 1)`. -/
theorem sum_quadricLinesThrough_mul_pred_rank_three_eq
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 3 Q)
    {O : Set (ℙ F V)} (hO : IsMOvoid Q O (Nat.card F + 1))
    {P₀ : ℙ F V} (hP₀O : P₀ ∈ O) :
    (∑ᶠ ℓ : quadricLinesThrough Q P₀,
        (((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1) *
          ((((ℓ.1 : Set (ℙ F V)) ∩ O).ncard - 1) - 1)) =
      Nat.card F * (Nat.card F - 1) := by
  have hz := sum_quadricLinesThrough_mul_pred_eq hQ (by decide) hO hP₀O
  have h1 : 1 ≤ Nat.card F := (Finite.card_pos (α := F)).succ_le
  zify [h1]
  rw [hz]
  push_cast
  ring

end LineSumsAndLowerBound

/-! ### 3. $1$-Systems on $Q^-(7, q)$ and $(q + 1)$-ovoid correspondence -/

section OneSystem

/-- A *$1$-system* of $Q^-(7, q)$ (`Q : QuadraticForm F V`) is a set `L` of `q ^ 4 + 1` pairwise
disjoint lines on `Q` such that every plane `π` of `Q` containing a line `ℓ ∈ L` is disjoint from
every other line `ℓ' ∈ L`. -/
def IsOneSystem {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (L : Set (Projectivization.Subspace F V)) : Prop :=
  Finite F ∧
  (∀ ℓ ∈ L, IsQuadricLine Q ℓ) ∧
  L.ncard = Nat.card F ^ 4 + 1 ∧
  L.PairwiseDisjoint (fun ℓ ↦ (ℓ : Set (ℙ F V))) ∧
  ∀ ℓ ∈ L, ∀ π : Projectivization.Subspace F V, Module.finrank F π.submodule = 3 →
    (π : Set (ℙ F V)) ⊆ projectiveQuadric Q → ℓ ≤ π →
    ∀ ℓ' ∈ L, ℓ' ≠ ℓ → Disjoint (π : Set (ℙ F V)) (ℓ' : Set (ℙ F V))

/-- Definitional unfolding of `Papers.arxiv_2111_07350.IsOneSystem`. -/
theorem isOneSystem_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (L : Set (Projectivization.Subspace F V)) :
    IsOneSystem Q L =
      (Finite F ∧
      (∀ ℓ ∈ L, IsQuadricLine Q ℓ) ∧
      L.ncard = Nat.card F ^ 4 + 1 ∧
      L.PairwiseDisjoint (fun ℓ ↦ (ℓ : Set (ℙ F V))) ∧
      ∀ ℓ ∈ L, ∀ π : Projectivization.Subspace F V, Module.finrank F π.submodule = 3 →
        (π : Set (ℙ F V)) ⊆ projectiveQuadric Q → ℓ ≤ π →
        ∀ ℓ' ∈ L, ℓ' ≠ ℓ → Disjoint (π : Set (ℙ F V)) (ℓ' : Set (ℙ F V))) := rfl

/-- Characterization of `Papers.arxiv_2111_07350.IsOneSystem`. -/
@[simp, grind =]
theorem isOneSystem_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {L : Set (Projectivization.Subspace F V)} :
    IsOneSystem Q L ↔
      Finite F ∧
      (∀ ℓ ∈ L, IsQuadricLine Q ℓ) ∧
      L.ncard = Nat.card F ^ 4 + 1 ∧
      L.PairwiseDisjoint (fun ℓ ↦ (ℓ : Set (ℙ F V))) ∧
      ∀ ℓ ∈ L, ∀ π : Projectivization.Subspace F V, Module.finrank F π.submodule = 3 →
        (π : Set (ℙ F V)) ⊆ projectiveQuadric Q → ℓ ≤ π →
        ∀ ℓ' ∈ L, ℓ' ≠ ℓ → Disjoint (π : Set (ℙ F V)) (ℓ' : Set (ℙ F V)) := Iff.rfl

private lemma ncard_inter_sub_one_eq_card_of_subset
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {O : Set (ℙ F V)} {ℓ : Projectivization.Subspace F V}
    (hℓ : IsQuadricLine Q ℓ) (hsub : (ℓ : Set (ℙ F V)) ⊆ O) :
    ((ℓ : Set (ℙ F V)) ∩ O).ncard - 1 = Nat.card F := by
  rw [Set.inter_eq_left.mpr hsub, ncard_isQuadricLine hℓ]
  omega

/-- If `O` is a `(q + 1)`-ovoid of $Q^-(7, q)$, `P₀ ∈ O`, and `ℓ₀ ∈ L(P₀)` is contained in `O`,
then every other line `ℓ ∈ L(P₀)` meets `O` in at most `2` points (`1` or `2`). -/
theorem ncard_inter_le_two_of_line_subset_rank_three
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 3 Q)
    {O : Set (ℙ F V)} (hO : IsMOvoid Q O (Nat.card F + 1)) {P₀ : ℙ F V} (hP₀O : P₀ ∈ O)
    {ℓ₀ : Projectivization.Subspace F V} (hℓ₀ : ℓ₀ ∈ quadricLinesThrough Q P₀)
    (hℓ₀O : (ℓ₀ : Set (ℙ F V)) ⊆ O)
    {ℓ : Projectivization.Subspace F V} (hℓ : ℓ ∈ quadricLinesThrough Q P₀) (hne : ℓ ≠ ℓ₀) :
    1 ≤ ((ℓ : Set (ℙ F V)) ∩ O).ncard ∧ ((ℓ : Set (ℙ F V)) ∩ O).ncard ≤ 2 := by
  classical
  have := finite_subspace_of_elliptic hQ
  cases nonempty_fintype (quadricLinesThrough Q P₀)
  have h1 := one_le_ncard_line_inter hQ hP₀O hℓ
  refine ⟨h1, ?_⟩
  have hsum := sum_quadricLinesThrough_mul_pred_rank_three_eq hQ hO hP₀O
  rw [finsum_eq_sum_of_fintype] at hsum
  let ℓp₀ : quadricLinesThrough Q P₀ := ⟨ℓ₀, hℓ₀⟩
  let ℓp : quadricLinesThrough Q P₀ := ⟨ℓ, hℓ⟩
  have hne' : ℓp ≠ ℓp₀ := fun h ↦ hne (congrArg Subtype.val h)
  have hℓ₀_line : IsQuadricLine Q ℓ₀ :=
    isQuadricLine_iff.mpr ⟨(mem_quadricLinesThrough_iff.mp hℓ₀).1,
      (mem_quadricLinesThrough_iff.mp hℓ₀).2.2⟩
  have ht0 : ((ℓ₀ : Set (ℙ F V)) ∩ O).ncard - 1 = Nat.card F :=
    ncard_inter_sub_one_eq_card_of_subset hℓ₀_line hℓ₀O
  have hle_sum :
      ((((ℓ : Set (ℙ F V)) ∩ O).ncard - 1) *
          ((((ℓ : Set (ℙ F V)) ∩ O).ncard - 1) - 1)) +
        Nat.card F * (Nat.card F - 1) ≤
      ∑ x : quadricLinesThrough Q P₀,
        (((x.1 : Set (ℙ F V)) ∩ O).ncard - 1) *
          ((((x.1 : Set (ℙ F V)) ∩ O).ncard - 1) - 1) := by
    have hs := Finset.add_sum_erase Finset.univ
      (fun x : quadricLinesThrough Q P₀ ↦
        (((x.1 : Set (ℙ F V)) ∩ O).ncard - 1) *
          ((((x.1 : Set (ℙ F V)) ∩ O).ncard - 1) - 1)) (Finset.mem_univ ℓp₀)
    have hmem : ℓp ∈ Finset.univ.erase ℓp₀ := Finset.mem_erase.mpr ⟨hne', Finset.mem_univ _⟩
    have hs2 := Finset.single_le_sum
      (f := fun x : quadricLinesThrough Q P₀ ↦
        (((x.1 : Set (ℙ F V)) ∩ O).ncard - 1) *
          ((((x.1 : Set (ℙ F V)) ∩ O).ncard - 1) - 1))
      (fun _ _ ↦ Nat.zero_le _) hmem
    dsimp only [ℓp₀, ℓp] at hs hs2
    rw [ht0] at hs
    omega
  rw [hsum] at hle_sum
  set t : ℕ := ((ℓ : Set (ℙ F V)) ∩ O).ncard - 1
  have ht_mul : t * (t - 1) = 0 := by omega
  rcases mul_eq_zero.mp ht_mul with ht0' | ht1' <;> omega

/-- If `O` is a `(q + 1)`-ovoid of $Q^-(7, q)$ such that every point `P₀ ∈ O` lies on at least
one quadric line contained in `O`, then the lines of `Q` contained in `O` form a `1`-system
whose union is `O`. -/
theorem exists_isOneSystem_of_isMOvoid_rank_three
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 3 Q)
    {O : Set (ℙ F V)} (hO : IsMOvoid Q O (Nat.card F + 1))
    (hcov : ∀ P₀ ∈ O,
      ∃ ℓ : Projectivization.Subspace F V, IsQuadricLine Q ℓ ∧ P₀ ∈ ℓ ∧ (ℓ : Set (ℙ F V)) ⊆ O) :
    ∃ L : Set (Projectivization.Subspace F V),
      IsOneSystem Q L ∧ O = ⋃ ℓ ∈ L, (ℓ : Set (ℙ F V)) := by
  have := finite_proj_of_elliptic hQ
  have := finite_subspace_of_elliptic hQ
  let L : Set (Projectivization.Subspace F V) :=
    {ℓ : Projectivization.Subspace F V | IsQuadricLine Q ℓ ∧ (ℓ : Set (ℙ F V)) ⊆ O}
  have hpart : O = ⋃ ℓ ∈ L, (ℓ : Set (ℙ F V)) := by
    ext P
    refine ⟨fun hP ↦ ?_, ?_⟩
    · obtain ⟨ℓ, hℓ, hPℓ, hℓO⟩ := hcov P hP
      exact Set.mem_iUnion₂.mpr ⟨ℓ, ⟨hℓ, hℓO⟩, hPℓ⟩
    · intro hP
      obtain ⟨ℓ, ⟨_, hℓO⟩, hPℓ⟩ := Set.mem_iUnion₂.mp hP
      exact hℓO hPℓ
  have hdisj : L.PairwiseDisjoint (fun ℓ ↦ (ℓ : Set (ℙ F V))) := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro P hP₁ hP₂
    have hPO : P ∈ O := hℓ₁.2 hP₁
    have hℓ₁' : ℓ₁ ∈ quadricLinesThrough Q P :=
      mem_quadricLinesThrough_iff.mpr ⟨hℓ₁.1.1, hP₁, hℓ₁.1.2⟩
    have hℓ₂' : ℓ₂ ∈ quadricLinesThrough Q P :=
      mem_quadricLinesThrough_iff.mpr ⟨hℓ₂.1.1, hP₂, hℓ₂.1.2⟩
    have hle2 :=
      (ncard_inter_le_two_of_line_subset_rank_three hQ hO hPO hℓ₁' hℓ₁.2 hℓ₂' hne.symm).2
    have hcard : ((ℓ₂ : Set (ℙ F V)) ∩ O).ncard = Nat.card F + 1 := by
      rw [Set.inter_eq_left.mpr hℓ₂.2, ncard_isQuadricLine hℓ₂.1]
    have hq : 2 ≤ Nat.card F := Finite.one_lt_card
    omega
  have hLcard : L.ncard = Nat.card F ^ 4 + 1 := by
    have hO_card : O.ncard = (Nat.card F + 1) * (Nat.card F ^ 4 + 1) := by
      simpa using hO.ncard_eq hQ
    have hU_card : (⋃ ℓ ∈ L, (ℓ : Set (ℙ F V))).ncard = L.ncard * (Nat.card F + 1) :=
      ncard_biUnion_const hdisj fun ℓ hℓ ↦ ncard_isQuadricLine hℓ.1
    rw [← hpart, hO_card, mul_comm] at hU_card
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) hU_card.symm
  have hplane : ∀ ℓ ∈ L, ∀ π : Projectivization.Subspace F V, Module.finrank F π.submodule = 3 →
      (π : Set (ℙ F V)) ⊆ projectiveQuadric Q → ℓ ≤ π →
      ∀ ℓ' ∈ L, ℓ' ≠ ℓ → Disjoint (π : Set (ℙ F V)) (ℓ' : Set (ℙ F V)) := by
    intro ℓ hℓ π hπ_dim hπQ hℓπ ℓ' hℓ' hne
    have hπ_gen : IsQuadricGenerator Q π :=
      (isQuadricGenerator_iff_subset_and_finrank hQ).mpr ⟨hπQ, hπ_dim⟩
    have hsub : (ℓ : Set (ℙ F V)) ⊆ (π : Set (ℙ F V)) ∩ O :=
      Set.subset_inter hℓπ hℓ.2
    have hπO : (π : Set (ℙ F V)) ∩ O = (ℓ : Set (ℙ F V)) :=
      (Set.eq_of_subset_of_ncard_le hsub
        (by rw [hO.2 π hπ_gen, ncard_isQuadricLine hℓ.1]) (Set.toFinite _)).symm
    rw [Set.disjoint_left]
    intro R hRπ hRℓ'
    have hRπO : R ∈ (π : Set (ℙ F V)) ∩ O := ⟨hRπ, hℓ'.2 hRℓ'⟩
    rw [hπO] at hRπO
    exact Set.disjoint_left.mp (hdisj hℓ' hℓ hne) hRℓ' hRπO
  exact ⟨L, isOneSystem_iff.mpr ⟨‹Finite F›, fun ℓ hℓ ↦ hℓ.1, hLcard, hdisj, hplane⟩, hpart⟩

private lemma submodule_sup_subspace {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (S₁ S₂ : Projectivization.Subspace K V) : (S₁ ⊔ S₂).submodule = S₁.submodule ⊔ S₂.submodule :=
  le_antisymm (by
    have hle : S₁ ⊔ S₂ ≤ (S₁.submodule ⊔ S₂.submodule).projectivization :=
      sup_le ((Subspace.submodule.map_rel_iff).mp
        (le_sup_left.trans_eq (Subspace.submodule.apply_symm_apply _).symm))
        ((Subspace.submodule.map_rel_iff).mp
          (le_sup_right.trans_eq (Subspace.submodule.apply_symm_apply _).symm))
    simpa only [Subspace.submodule.apply_symm_apply] using Subspace.submodule.monotone hle)
    (sup_le (Subspace.submodule.monotone le_sup_left) (Subspace.submodule.monotone le_sup_right))

private lemma submodule_span_singleton_sup_eq_plane_of_notMem
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {P : ℙ F V} {ℓ : Projectivization.Subspace F V} (hℓ : Module.finrank F ℓ.submodule = 2)
    (hP : P ∉ ℓ) :
    Module.finrank F (Subspace.span {P} ⊔ ℓ).submodule = 3 := by
  have : Module.Finite F (Subspace.span {P} : Projectivization.Subspace F V).submodule := by
    rw [Subspace.submodule_span_singleton]
    exact Module.finite_of_finrank_pos (by rw [P.finrank_submodule]; omega)
  have : Module.Finite F ℓ.submodule := Module.finite_of_finrank_pos (by rw [hℓ]; omega)
  have hinf : (Subspace.span {P} ⊓ ℓ).submodule = ⊥ := by
    rw [Subspace.submodule_inf, Subspace.submodule_span_singleton, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    have : Module.Finite F P.submodule :=
      Module.finite_of_finrank_pos (by rw [P.finrank_submodule]; omega)
    have hPv : P.submodule ≤ F ∙ v :=
      (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv.1))
        (by rw [finrank_span_singleton hv0, P.finrank_submodule])).ge
    have hPsub : P.submodule ≤ ℓ.submodule :=
      hPv.trans (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv.2))
    rw [← P.mk_rep] at hP
    exact hP ((Subspace.mem_submodule_iff ℓ P.rep_ne_zero).mp
      (hPsub (P.submodule_eq ▸ Submodule.mem_span_singleton_self P.rep)))
  have hgrass := Subspace.finrank_sup_add_finrank_inf_eq (Subspace.span {P}) ℓ
  rw [hinf, finrank_bot, add_zero, Subspace.submodule_span_singleton, P.finrank_submodule, hℓ]
    at hgrass
  exact hgrass

private lemma ncard_line_inter_pointPolarHyperplane_eq_one_of_not_le
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q)
    {P : ℙ F V} {ℓ : Projectivization.Subspace F V} (hℓ : Module.finrank F ℓ.submodule = 2)
    (hnle : ¬ ℓ ≤ pointPolarHyperplane Q P) :
    ((ℓ : Set (ℙ F V)) ∩ (pointPolarHyperplane Q P : Set (ℙ F V))).ncard = 1 := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  have : Finite (ℙ F V) := Quotient.finite _
  have hH_dim := finrank_submodule_pointPolarHyperplane_add_one hQ.ker_polarBilin_eq_bot P
  have hsup_le : Module.finrank F (ℓ ⊔ pointPolarHyperplane Q P).submodule ≤ Module.finrank F V :=
    Submodule.finrank_le _
  have hinf_lt : Module.finrank F (ℓ ⊓ pointPolarHyperplane Q P).submodule < 2 := by
    by_contra hge
    have hle : (ℓ ⊓ pointPolarHyperplane Q P).submodule ≤ ℓ.submodule := by
      rw [Subspace.submodule_inf]
      exact inf_le_left
    have hle2 : Module.finrank F ℓ.submodule ≤
        Module.finrank F (ℓ ⊓ pointPolarHyperplane Q P).submodule := by omega
    have heq := Submodule.eq_of_le_of_finrank_le hle hle2
    have hle_sub : ℓ.submodule ≤ (pointPolarHyperplane Q P).submodule :=
      heq.ge.trans (by rw [Subspace.submodule_inf]; exact inf_le_right)
    exact hnle ((Subspace.submodule.map_rel_iff).mp hle_sub)
  have hgrass := Subspace.finrank_sup_add_finrank_inf_eq ℓ (pointPolarHyperplane Q P)
  have hinf_dim : Module.finrank F (ℓ ⊓ pointPolarHyperplane Q P).submodule = 1 := by omega
  have hfin : Module.Finite F (ℓ ⊓ pointPolarHyperplane Q P).submodule := inferInstance
  rw [← Subspace.coe_inf, ← Nat.card_coe_set_eq,
    Subspace.card_eq_pow_finrank_sub_one_div, hinf_dim, pow_one]
  exact Nat.div_self (Nat.sub_pos_of_lt (Finite.one_lt_card : 1 < Nat.card F))

/-- **Converse construction**: on $Q^-(7, q)$ (`IsEllipticQuadricForm 3 Q`), the union of the
lines of any `1`-system `L` is a `(q + 1)`-ovoid of `Q`. -/
theorem isMOvoid_biUnion_of_isOneSystem
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm 3 Q)
    {L : Set (Projectivization.Subspace F V)} (hL : IsOneSystem Q L) :
    IsMOvoid Q (⋃ ℓ ∈ L, (ℓ : Set (ℙ F V))) (Nat.card F + 1) := by
  classical
  obtain ⟨hfinF, hL_lines, hL_card, hL_disj, hL_plane⟩ := hL
  have : Finite F := hfinF
  have := finite_proj_of_elliptic hQ
  have := finite_subspace_of_elliptic hQ
  cases nonempty_fintype ↥(projectiveQuadric Q)
  cases nonempty_fintype (Projectivization.Subspace F V)
  let q : ℕ := Nat.card F
  have hq : 2 ≤ q := Finite.one_lt_card
  let O : Set (ℙ F V) := ⋃ ℓ ∈ L, (ℓ : Set (ℙ F V))
  have hO_sub : O ⊆ projectiveQuadric Q := by
    intro P hP
    obtain ⟨ℓ, hℓ, hPℓ⟩ := Set.mem_iUnion₂.mp hP
    exact (hL_lines ℓ hℓ).2 hPℓ
  have hO_card : O.ncard = (q + 1) * (q ^ 4 + 1) := by
    rw [ncard_biUnion_const hL_disj fun ℓ hℓ ↦ ncard_isQuadricLine (hL_lines ℓ hℓ), hL_card,
      mul_comm]
  let Y : Finset ↥(projectiveQuadric Q) := (Subtype.val ⁻¹' O).toFinset
  have hY_img : Subtype.val '' (Y : Set ↥(projectiveQuadric Q)) = O := by
    ext P
    simp only [Y, Set.mem_image, Finset.mem_coe, Set.mem_toFinset, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ hx, fun hP ↦ ⟨⟨P, hO_sub hP⟩, hP, rfl⟩⟩
  have hY_card : Y.card = (q + 1) * (q ^ 4 + 1) := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective, hY_img,
      hO_card]
  have hdeg : ∀ u ∈ Y, (Y.filter ((ellipticCollinearityGraph Q).Adj u)).card = q * (q ^ 3 + 1) :=
      fun u hu ↦ by
    have huO : u.1 ∈ O := by simpa [Y] using hu
    obtain ⟨ℓ₀, hℓ₀, huℓ₀⟩ := Set.mem_iUnion₂.mp huO
    have himg :
        Subtype.val '' ((Y.filter ((ellipticCollinearityGraph Q).Adj u) : Finset _) :
            Set ↥(projectiveQuadric Q)) =
          (O \ {u.1}) ∩ (pointPolarHyperplane Q u.1 : Set (ℙ F V)) := by
      ext R
      simp only [Y, Set.mem_image, Finset.mem_filter, Set.mem_toFinset,
        Set.mem_preimage, ellipticCollinearityGraph_adj, Set.mem_inter_iff, Set.mem_sdiff,
        Set.mem_singleton_iff, SetLike.mem_coe, mem_pointPolarHyperplane_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨R', hRQ⟩, ⟨hRO, hne, hpol⟩, rfl⟩
        exact ⟨⟨hRO, fun heq ↦ hne heq.symm⟩, hpol⟩
      · rintro ⟨⟨hRO, hne⟩, hpol⟩
        exact ⟨⟨R, hO_sub hRO⟩, ⟨hRO, fun heq ↦ hne heq.symm, hpol⟩, rfl⟩
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
    have hsplit : (O \ {u.1}) ∩ (pointPolarHyperplane Q u.1 : Set (ℙ F V)) =
        (((ℓ₀ : Set (ℙ F V)) \ {u.1}) ∩ (pointPolarHyperplane Q u.1 : Set (ℙ F V))) ∪
        ⋃ ℓ ∈ L \ {ℓ₀}, ((ℓ : Set (ℙ F V)) ∩ (pointPolarHyperplane Q u.1 : Set (ℙ F V))) := by
      ext R
      simp only [O, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iUnion, Set.mem_singleton_iff,
        Set.mem_union, SetLike.mem_coe, exists_prop]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨⟨ℓ, hℓ, hRℓ⟩, hne⟩, hpol⟩
        by_cases h : ℓ = ℓ₀
        · subst h; exact Or.inl ⟨⟨hRℓ, hne⟩, hpol⟩
        · exact Or.inr ⟨ℓ, ⟨hℓ, h⟩, hRℓ, hpol⟩
      · rintro (⟨⟨hRℓ, hne⟩, hpol⟩ | ⟨ℓ, ⟨hℓ, hne⟩, hRℓ, hpol⟩)
        · exact ⟨⟨⟨ℓ₀, hℓ₀, hRℓ⟩, hne⟩, hpol⟩
        · refine ⟨⟨⟨ℓ, hℓ, hRℓ⟩, fun heq ↦ ?_⟩, hpol⟩
          subst heq
          exact Set.disjoint_left.mp (hL_disj hℓ hℓ₀ hne) hRℓ huℓ₀
    have hdisj_self : Disjoint
        (((ℓ₀ : Set (ℙ F V)) \ {u.1}) ∩ (pointPolarHyperplane Q u.1 : Set (ℙ F V)))
        (⋃ ℓ ∈ L \ {ℓ₀}, ((ℓ : Set (ℙ F V)) ∩ (pointPolarHyperplane Q u.1 : Set (ℙ F V)))) := by
      rw [Set.disjoint_left]
      rintro R ⟨⟨hRℓ₀, _⟩, _⟩ hR2
      obtain ⟨ℓ, ⟨hℓ, hne⟩, hRℓ, _⟩ := Set.mem_iUnion₂.mp hR2
      exact Set.disjoint_left.mp (hL_disj hℓ hℓ₀ hne) hRℓ hRℓ₀
    have hdisj_rest : (L \ {ℓ₀}).PairwiseDisjoint
        (fun ℓ ↦ ((ℓ : Set (ℙ F V)) ∩ (pointPolarHyperplane Q u.1 : Set (ℙ F V)))) :=
      fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne ↦
        Set.disjoint_left.mpr fun R hR₁ hR₂ ↦
          Set.disjoint_left.mp (hL_disj hℓ₁.1 hℓ₂.1 hne) hR₁.1 hR₂.1
    have hself_card :
        (((ℓ₀ : Set (ℙ F V)) \ {u.1}) ∩ (pointPolarHyperplane Q u.1 : Set (ℙ F V))).ncard = q := by
      have hsub : (ℓ₀ : Set (ℙ F V)) ⊆ (pointPolarHyperplane Q u.1 : Set (ℙ F V)) := fun R hR ↦ by
        rw [SetLike.mem_coe, mem_pointPolarHyperplane_iff,
          ← joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal u.2 ((hL_lines ℓ₀ hℓ₀).2 hR)]
        exact (SetLike.coe_subset_coe.mpr (joinLine_le_iff.mpr ⟨huℓ₀, hR⟩)).trans
          (hL_lines ℓ₀ hℓ₀).2
      rw [Set.inter_eq_left.mpr (Set.sdiff_subset.trans hsub),
        Set.ncard_sdiff (Set.singleton_subset_iff.mpr huℓ₀) (Set.toFinite _),
        ncard_isQuadricLine (hL_lines ℓ₀ hℓ₀), Set.ncard_singleton]
      dsimp only [q]
      omega
    have hrest_fib : ∀ ℓ ∈ L \ {ℓ₀},
        ((ℓ : Set (ℙ F V)) ∩ (pointPolarHyperplane Q u.1 : Set (ℙ F V))).ncard = 1 := by
      rintro ℓ ⟨hℓ, hne⟩
      have hu_not : u.1 ∉ ℓ := fun h ↦ Set.disjoint_left.mp (hL_disj hℓ hℓ₀ hne) h huℓ₀
      have hnle : ¬ ℓ ≤ pointPolarHyperplane Q u.1 := fun hle ↦ by
        let π : Projectivization.Subspace F V := Subspace.span {u.1} ⊔ ℓ
        have hπ_dim : Module.finrank F π.submodule = 3 :=
          submodule_span_singleton_sup_eq_plane_of_notMem (hL_lines ℓ hℓ).1 hu_not
        have hπQ : (π : Set (ℙ F V)) ⊆ projectiveQuadric Q := by
          rw [subset_projectiveQuadric_iff_isTotallyIsotropic, QuadraticMap.isTotallyIsotropic_iff]
          intro z hz
          have hsub_eq : π.submodule = u.1.submodule ⊔ ℓ.submodule := by
            dsimp only [π]
            rw [submodule_sup_subspace, Subspace.submodule_span_singleton]
          rw [hsub_eq] at hz
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
          have haQ : Q a = 0 := mem_projectiveQuadric_iff.mp u.2 a ha
          have hbQ : Q b = 0 :=
            (subset_projectiveQuadric_iff_isTotallyIsotropic.mp
              (hL_lines ℓ hℓ).2).apply_eq_zero hb
          have hab : QuadraticMap.polar Q a b = 0 := by
            have hb_pol : b ∈ (pointPolarHyperplane Q u.1).submodule :=
              (Subspace.submodule.monotone hle) hb
            rw [submodule_pointPolarHyperplane, mem_polarSubmodule_iff] at hb_pol
            exact hb_pol a ha
          rw [QuadraticMap.map_add Q, haQ, hbQ, hab, add_zero, add_zero]
        have hdisj_π := hL_plane ℓ hℓ π hπ_dim hπQ le_sup_right ℓ₀ hℓ₀ (Ne.symm hne)
        have hu_mem_π : u.1 ∈ π :=
          IsConcreteLE.le_iff.mp (le_sup_left : Subspace.span {u.1} ≤ π)
            (Subspace.subset_span _ rfl)
        exact Set.disjoint_left.mp hdisj_π hu_mem_π huℓ₀
      exact ncard_line_inter_pointPolarHyperplane_eq_one_of_not_le hQ (hL_lines ℓ hℓ).1 hnle
    have hLdiff_card : (L \ {ℓ₀}).ncard = q ^ 4 := by
      have hs := Set.ncard_sdiff (Set.singleton_subset_iff.mpr hℓ₀) (Set.toFinite _)
      rw [hL_card, Set.ncard_singleton] at hs
      dsimp only [q]
      omega
    rw [hsplit, Set.ncard_union_eq hdisj_self (Set.toFinite _) (Set.toFinite _), hself_card,
      ncard_biUnion_const hdisj_rest hrest_fib, hLdiff_card]
    ring
  have hN : orderedAdjPairs (ellipticCollinearityGraph Q) Y =
      Y.card * (q * (q ^ 3 + 1)) := by
    rw [orderedAdjPairs_eq_sum_card_filter,
      Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]
  have hiff := (ellipticCollinearityGraph_lower_eq_iff_isMOvoid hQ (by omega) Y).mp ?_
  · obtain ⟨m', hm'⟩ := hiff
    rw [hY_img] at hm'
    have hm_eq : m' * (q ^ 4 + 1) = (q + 1) * (q ^ 4 + 1) := by
      simpa only [q, ← hm'.ncard_eq hQ] using hO_card
    have heq : m' = q + 1 := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) hm_eq
    rwa [← heq]
  · rw [hN, hY_card]
    push_cast
    have hden : (0 : ℝ) < (q : ℝ) ^ 4 + 1 := by positivity
    field_simp [hden.ne']
    ring

end OneSystem

end Papers.arxiv_2111_07350
