module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francois Baccelli, Sanket S. Kalamkar,
   "Bandwidth Allocation and Service Differentiation in D2D Wireless Networks", arXiv:2108.11472
   (v1), https://arxiv.org/abs/2108.11472, DOI:
   https://doi.org/10.1109/INFOCOM41043.2020.9155469. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Adaptive Bandwidth Allocation Models and Overlap Probabilities

This module formalizes the random and contiguous bandwidth allocation (BA) models of Section II-B
and the combinatorial chunk-overlap probability mass functions of Theorem 1 in Baccelli and
Kalamkar (`arXiv:2108.11472v1`).

A normalized total bandwidth $W = 1$ is partitioned into $K$ orthogonal chunks `Fin K` of width
$1 / K$ each. A user of type $k \in \{1, \dots, K\}$ selects $k$ chunks either uniformly among all
$\binom{K}{k}$ subsets (Random BA) or uniformly among the $K - k + 1$ contiguous intervals of
length $k$ (Contiguous BA).

## Main declarations

- `Papers.arxiv_2108_11472.TypePMF`: probability distribution $(p_1, \dots, p_K)$ over user
  types $1 \le k \le K$.
- `Papers.arxiv_2108_11472.randomChunkFamily`,
  `Papers.arxiv_2108_11472.contiguousChunkSet`,
  `Papers.arxiv_2108_11472.contiguousChunkFamily`: admissible chunk subsets $\mathcal{T}_k$
  for Random BA and Contiguous BA with exact cardinalities $\binom{K}{k}$ and $K - k + 1$.
- `Papers.arxiv_2108_11472.randomOverlapProb`: hypergeometric overlap probability
  $p_{k,i}^{(t)} = \binom{k}{t}\binom{K-k}{i-t} / \binom{K}{i}$, derived from counting
  intersecting subset pairs (`card_randomOverlapPairs_eq`), with normalization
  `sum_randomOverlapProb_eq_one` and mean overlap `sum_mul_randomOverlapProb_eq` ($ik/K$).
- `Papers.arxiv_2108_11472.contiguousOverlapProb`: piecewise overlap probability for Contiguous
  BA, derived from counting overlapping contiguous intervals (`card_contiguousOverlapPairs_eq`),
  with normalization `sum_contiguousOverlapProb_eq_one`.
- `Papers.arxiv_2108_11472.BAAllocationScheme`,
  `Papers.arxiv_2108_11472.randomBAScheme`,
  `Papers.arxiv_2108_11472.contiguousBAScheme`: unified interface for BA overlap kernels.

## Source correspondence

- `Bandwidth_part_infocom_2020_Camera_Ready6.tex`:
  - Section II-B: `TypePMF`, `randomChunkFamily`,
    `contiguousChunkSet`, `contiguousChunkFamily`, `card_randomChunkFamily`,
    `card_contiguousChunkFamily`.
  - Section IV-A:
    `randomOverlapProb`, `card_randomOverlapPairs_eq`, `contiguousOverlapProb`,
    `card_contiguousOverlapPairs_eq`.
  - Section V-B (Proposition 1): `sum_mul_randomOverlapProb_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_11472

open Finset
open scoped BigOperators

/-! ### User Type Probability Distributions -/

/-- A probability mass function `p` over user types `1 ≤ k ≤ K` (Section II-B). -/
@[ext]
structure TypePMF (K : ℕ) where
  /-- Probability `p k` that a user has type `k` (requesting `k` bandwidth chunks). -/
  prob : ℕ → ℝ
  /-- Nonnegativity of type probabilities on `1 ≤ k ≤ K`. -/
  nonneg : ∀ k, 1 ≤ k → k ≤ K → 0 ≤ prob k
  /-- Total probability mass over `1 ≤ k ≤ K` equals `1`. -/
  sum_eq_one : ∑ k ∈ Finset.Icc 1 K, prob k = 1

namespace TypePMF

/-- Each type probability `p k` is bounded above by `1` for `1 ≤ k ≤ K`. -/
theorem le_one {K : ℕ} (p : TypePMF K) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    p.prob k ≤ 1 := by
  have hmem : k ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hk1, hkK⟩
  calc p.prob k ≤ ∑ j ∈ Finset.Icc 1 K, p.prob j :=
        Finset.single_le_sum (fun j hj ↦ p.nonneg j (Finset.mem_Icc.mp hj).1
          (Finset.mem_Icc.mp hj).2) hmem
    _ = 1 := p.sum_eq_one

/-- A `TypePMF K` implies `1 ≤ K` because `∑ k ∈ Icc 1 K, p k = 1`. -/
theorem one_le_chunks {K : ℕ} (p : TypePMF K) : 1 ≤ K := by
  by_contra hK
  push Not at hK
  have hemp : Finset.Icc 1 K = ∅ := Finset.Icc_eq_empty (by omega)
  have hsum := p.sum_eq_one
  rw [hemp, Finset.sum_empty] at hsum
  norm_num at hsum

/-- Deterministic type distribution concentrated on a single type `k₀ ∈ [1, K]`. -/
def dirac (K k₀ : ℕ) (hk1 : 1 ≤ k₀) (hkK : k₀ ≤ K) : TypePMF K where
  prob k := if k = k₀ then 1 else 0
  nonneg k _ _ := by split_ifs <;> norm_num
  sum_eq_one := by
    rw [Finset.sum_ite_eq' (Finset.Icc 1 K) k₀ (fun _ ↦ (1 : ℝ))]
    simp [hk1, hkK]

@[simp]
theorem dirac_prob {K k₀ : ℕ} (hk1 : 1 ≤ k₀) (hkK : k₀ ≤ K) (k : ℕ) :
    (dirac K k₀ hk1 hkK).prob k = if k = k₀ then 1 else 0 := by
  unfold dirac
  rfl

end TypePMF

/-! ### Random and Contiguous Bandwidth Chunk Families -/

/-- The family `𝒯_k` of all `k`-element subsets of `Fin K` in Random BA (Section II-B). -/
def randomChunkFamily (K k : ℕ) : Finset (Finset (Fin K)) :=
  Finset.powersetCard k Finset.univ

theorem randomChunkFamily_def (K k : ℕ) :
    randomChunkFamily K k = Finset.powersetCard k Finset.univ := by
  unfold randomChunkFamily
  rfl

@[simp]
theorem mem_randomChunkFamily_iff {K k : ℕ} {S : Finset (Fin K)} :
    S ∈ randomChunkFamily K k ↔ S.card = k := by
  simp [randomChunkFamily]

/-- The number of admissible chunk sets for a type-`k` user in Random BA is `K.choose k`. -/
theorem card_randomChunkFamily (K k : ℕ) :
    (randomChunkFamily K k).card = K.choose k := by
  simp [randomChunkFamily]

/-- The contiguous block `{a, a + 1, ..., a + k - 1}` of `k` chunks in `Fin K`. -/
def contiguousChunkSet (K k a : ℕ) : Finset (Fin K) :=
  Finset.univ.filter fun x : Fin K ↦ a ≤ x.val ∧ x.val < a + k

theorem contiguousChunkSet_def (K k a : ℕ) :
    contiguousChunkSet K k a =
      Finset.univ.filter fun x : Fin K ↦ a ≤ x.val ∧ x.val < a + k := by
  unfold contiguousChunkSet
  rfl

@[simp]
theorem mem_contiguousChunkSet_iff {K k a : ℕ} {x : Fin K} :
    x ∈ contiguousChunkSet K k a ↔ a ≤ x.val ∧ x.val < a + k := by
  simp [contiguousChunkSet]

/-- A valid contiguous block of `k` chunks starting at `a ≤ K - k` has cardinality `k`. -/
theorem card_contiguousChunkSet {K k a : ℕ} (hak : a + k ≤ K) :
    (contiguousChunkSet K k a).card = k := by
  have hbij : (Finset.Ico a (a + k)).attach.image
      (fun n ↦ (⟨n.1, by have := Finset.mem_Ico.mp n.2; omega⟩ : Fin K)) =
        contiguousChunkSet K k a := by
    ext x
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico,
      mem_contiguousChunkSet_iff]
    constructor
    · rintro ⟨n, ⟨hn1, hn2⟩, rfl⟩
      exact ⟨hn1, hn2⟩
    · rintro ⟨hx1, hx2⟩
      exact ⟨x.val, ⟨hx1, hx2⟩, Fin.ext rfl⟩
  rw [← hbij, Finset.card_image_of_injective, Finset.card_attach, Nat.card_Ico,
    Nat.add_sub_cancel_left]
  intro m n hmn
  exact Subtype.ext (congrArg Fin.val hmn)

/-- Injectivity of `a ↦ contiguousChunkSet K k a` for `1 ≤ k ≤ K` and `a + k ≤ K`. -/
theorem contiguousChunkSet_injOn {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    Set.InjOn (contiguousChunkSet K k) (Finset.range (K - k + 1)) := by
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have ha0 : (⟨a, by omega⟩ : Fin K) ∈ contiguousChunkSet K k a := by
    rw [mem_contiguousChunkSet_iff]
    exact ⟨le_rfl, Nat.lt_add_of_pos_right hk1⟩
  rw [hab, mem_contiguousChunkSet_iff] at ha0
  have hb0 : (⟨b, by omega⟩ : Fin K) ∈ contiguousChunkSet K k b := by
    rw [mem_contiguousChunkSet_iff]
    exact ⟨le_rfl, Nat.lt_add_of_pos_right hk1⟩
  rw [← hab, mem_contiguousChunkSet_iff] at hb0
  dsimp only at ha0 hb0
  omega

/-- The family of `K - k + 1` contiguous chunk sets of size `k` in Contiguous BA. -/
def contiguousChunkFamily (K k : ℕ) : Finset (Finset (Fin K)) :=
  (Finset.range (K - k + 1)).image (contiguousChunkSet K k)

theorem contiguousChunkFamily_def (K k : ℕ) :
    contiguousChunkFamily K k =
      (Finset.range (K - k + 1)).image (contiguousChunkSet K k) := by
  unfold contiguousChunkFamily
  rfl

/-- The number of admissible chunk sets for a type-`k` user in Contiguous BA is `K - k + 1`. -/
theorem card_contiguousChunkFamily {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    (contiguousChunkFamily K k).card = K - k + 1 := by
  rw [contiguousChunkFamily, Finset.card_image_of_injOn (contiguousChunkSet_injOn hk1 hkK),
    Finset.card_range]

/-! ### Random BA Overlap Probability (`eq:pt`) -/

/-- The overlap probability `p_{k,i}^{(t)}` for Random BA (Theorem 1, `eq:pt`). -/
def randomOverlapProb (K k i t : ℕ) : ℝ :=
  if t ≤ min k i then
    ((k.choose t : ℝ) * ((K - k).choose (i - t) : ℝ)) / (K.choose i : ℝ)
  else 0

theorem randomOverlapProb_def (K k i t : ℕ) :
    randomOverlapProb K k i t =
      if t ≤ min k i then
        ((k.choose t : ℝ) * ((K - k).choose (i - t) : ℝ)) / (K.choose i : ℝ)
      else 0 := by
  unfold randomOverlapProb
  rfl

theorem randomOverlapProb_nonneg (K k i t : ℕ) :
    0 ≤ randomOverlapProb K k i t := by
  unfold randomOverlapProb
  split_ifs <;> positivity

theorem randomOverlapProb_eq_zero_of_lt_sub {K k i t : ℕ} (hk : k ≤ K) (ht : t < i + k - K) :
    randomOverlapProb K k i t = 0 := by
  unfold randomOverlapProb
  split_ifs with hmin
  · have h1 : K - k < i - t := by omega
    simp [Nat.choose_eq_zero_of_lt h1]
  · rfl

theorem randomOverlapProb_eq_zero_of_min_lt {K k i t : ℕ} (ht : min k i < t) :
    randomOverlapProb K k i t = 0 := by
  unfold randomOverlapProb
  simp [not_le.mpr ht]

/-- `randomOverlapProb K k i t` equals `TauCeti.Probability.hypergeometricWeight`. -/
theorem randomOverlapProb_eq_toReal_hypergeometricWeight (K k i t : ℕ) :
    randomOverlapProb K k i t =
      (TauCeti.Probability.hypergeometricWeight K k i t).toReal := by
  unfold randomOverlapProb
  by_cases hti : t ≤ i
  · rw [TauCeti.Probability.hypergeometricWeight_of_le hti]
    by_cases htk : t ≤ k
    · have hmin : t ≤ min k i := le_min htk hti
      simp [hmin, ENNReal.toReal_div, ENNReal.toReal_mul]
    · have hmin : ¬ t ≤ min k i := by omega
      simp [hmin, Nat.choose_eq_zero_of_lt (by omega : k < t)]
  · rw [TauCeti.Probability.hypergeometricWeight_of_not_le hti]
    have hmin : ¬ t ≤ min k i := by omega
    simp [hmin]

/-- Counting intersecting subset pairs `(A, B) ∈ 𝒯_k × 𝒯_i` with `(A ∩ B).card = t`. -/
theorem card_randomOverlapPairs_eq {K k i t : ℕ} (hti : t ≤ i) :
    (((randomChunkFamily K k) ×ˢ (randomChunkFamily K i)).filter
      fun p ↦ (p.1 ∩ p.2).card = t).card =
      K.choose k * (k.choose t * (K - k).choose (i - t)) := by
  have hrow : ∀ A ∈ randomChunkFamily K k,
      ((randomChunkFamily K i).filter fun B ↦ (A ∩ B).card = t).card =
        k.choose t * (K - k).choose (i - t) := by
    intro A hA
    rw [mem_randomChunkFamily_iff] at hA
    let dom := (Finset.powersetCard t A) ×ˢ (Finset.powersetCard (i - t) (Finset.univ \ A))
    have hcard_dom : dom.card = k.choose t * (K - k).choose (i - t) := by
      rw [Finset.card_product, Finset.card_powersetCard, hA,
        Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
        Finset.card_univ, Fintype.card_fin, hA]
    rw [← hcard_dom]
    refine (Finset.card_bij'
      (fun (p : Finset (Fin K) × Finset (Fin K)) _ ↦ p.1 ∪ p.2)
      (fun (S : Finset (Fin K)) _ ↦ (A ∩ S, S \ A)) ?_ ?_ ?_ ?_).symm
    · intro p hp
      simp only [dom, Finset.mem_product, Finset.mem_powersetCard] at hp
      rcases hp with ⟨⟨hp1A, hp1c⟩, ⟨hp2A, hp2c⟩⟩
      have hdisj : Disjoint p.1 p.2 := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        (Finset.mem_sdiff.mp (hp2A hx2)).2 (hp1A hx1)
      have hinter : A ∩ (p.1 ∪ p.2) = p.1 := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hxA, h⟩ ↦ h.resolve_right fun hx2 ↦
          (Finset.mem_sdiff.mp (hp2A hx2)).2 hxA,
          fun hx1 ↦ ⟨hp1A hx1, Or.inl hx1⟩⟩
      rw [Finset.mem_filter, mem_randomChunkFamily_iff]
      refine ⟨?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hp1c, hp2c]
        omega
      · rw [hinter, hp1c]
    · intro S hS
      rw [Finset.mem_filter, mem_randomChunkFamily_iff] at hS
      simp only [dom, Finset.mem_product, Finset.mem_powersetCard]
      refine ⟨⟨Finset.inter_subset_left, hS.2⟩,
        ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) (Finset.Subset.refl A), ?_⟩⟩
      have hsum := Finset.card_inter_add_card_sdiff S A
      rw [Finset.inter_comm] at hsum
      omega
    · intro p hp
      simp only [dom, Finset.mem_product, Finset.mem_powersetCard] at hp
      ext1
      · ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hxA, h⟩ ↦ h.resolve_right fun hx2 ↦
          (Finset.mem_sdiff.mp (hp.2.1 hx2)).2 hxA,
          fun hx1 ↦ ⟨hp.1.1 hx1, Or.inl hx1⟩⟩
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨h, hxA⟩ ↦ h.resolve_left fun hx1 ↦ hxA (hp.1.1 hx1),
          fun hx2 ↦ ⟨Or.inr hx2, (Finset.mem_sdiff.mp (hp.2.1 hx2)).2⟩⟩
    · intro S _
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
  have hdecomp : ((randomChunkFamily K k) ×ˢ (randomChunkFamily K i)).filter
      (fun p ↦ (p.1 ∩ p.2).card = t) =
      (randomChunkFamily K k).biUnion fun A ↦
        ((randomChunkFamily K i).filter fun B ↦ (A ∩ B).card = t).image fun B ↦ (A, B) := by
    ext ⟨A, B⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨⟨hA, hB⟩, hcard⟩
      exact ⟨A, hA, B, ⟨hB, hcard⟩, rfl⟩
    · rintro ⟨A', hA', B', ⟨hB', hcard⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨⟨hA', hB'⟩, hcard⟩
  rw [hdecomp, Finset.card_biUnion]
  · have hrow' : ∀ A ∈ randomChunkFamily K k,
        (((randomChunkFamily K i).filter fun B ↦ (A ∩ B).card = t).image fun B ↦ (A, B)).card =
          k.choose t * (K - k).choose (i - t) := by
      intro A hA
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), hrow A hA]
    rw [Finset.sum_congr rfl hrow', Finset.sum_const, card_randomChunkFamily, smul_eq_mul]
  · intro A₁ _ A₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

/-- The Random BA overlap probabilities sum to `1` over `t ∈ [i + k - K, min k i]`. -/
theorem sum_randomOverlapProb_eq_one {K k i : ℕ} (hk : k ≤ K) (hi : i ≤ K) :
    ∑ t ∈ Finset.Icc (i + k - K) (min k i), randomOverlapProb K k i t = 1 := by
  have hfull : ∑ t ∈ Finset.Icc (i + k - K) (min k i), randomOverlapProb K k i t =
      ∑ t ∈ Finset.range (i + 1), randomOverlapProb K k i t := by
    refine Finset.sum_subset_zero_on_sdiff (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_Icc] at ht
      rw [Finset.mem_range]
      omega
    · simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at ht
      by_cases hlow : t < i + k - K
      · exact randomOverlapProb_eq_zero_of_lt_sub hk hlow
      · exact randomOverlapProb_eq_zero_of_min_lt (by omega)
  rw [hfull]
  simp_rw [randomOverlapProb_eq_toReal_hypergeometricWeight]
  have hsum := TauCeti.Probability.sum_hypergeometricWeight hk hi
  have hsum_real := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_sum (fun t _ ↦ TauCeti.Probability.hypergeometricWeight_ne_top K k i t hi),
    ENNReal.toReal_one] at hsum_real
  exact hsum_real

/-- Mean overlap identity for Random BA (Section V-B, Proposition 1):
`∑ t ∈ Icc (i + k - K) (min k i), t * p_{k,i}^{(t)} = i * k / K`. -/
theorem sum_mul_randomOverlapProb_eq {K k i : ℕ} (hk : k ≤ K) (hi : i ≤ K) :
    ∑ t ∈ Finset.Icc (i + k - K) (min k i), (t : ℝ) * randomOverlapProb K k i t =
      (i : ℝ) * (k : ℝ) / (K : ℝ) := by
  have hfull : ∑ t ∈ Finset.Icc (i + k - K) (min k i), (t : ℝ) * randomOverlapProb K k i t =
      ∑ t ∈ Finset.range (i + 1), (t : ℝ) * randomOverlapProb K k i t := by
    refine Finset.sum_subset_zero_on_sdiff (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_Icc] at ht
      rw [Finset.mem_range]
      omega
    · simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at ht
      by_cases hlow : t < i + k - K
      · rw [randomOverlapProb_eq_zero_of_lt_sub hk hlow, mul_zero]
      · rw [randomOverlapProb_eq_zero_of_min_lt (by omega), mul_zero]
  rw [hfull]
  simp_rw [randomOverlapProb_eq_toReal_hypergeometricWeight]
  have hmean := TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure hk hi
  have hmeas : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  change (∫ x : ℝ, id x ∂_) = _ at hmean
  rw [MeasureTheory.integral_map hmeas.aemeasurable aestronglyMeasurable_id] at hmean
  dsimp only [id] at hmean
  rw [TauCeti.Probability.integral_hypergeometricMeasure (fun t : ℕ ↦ (t : ℝ)) hk] at hmean
  simpa [smul_eq_mul, mul_comm] using hmean

/-! ### Contiguous BA Overlap Probability (`eq:pt_cont`) -/

/-- The overlap probability `p_{k,i}^{(t)}` for Contiguous BA (Theorem 1, `eq:pt_cont`). -/
def contiguousOverlapProb (K k i t : ℕ) : ℝ :=
  if t = 0 ∧ k + i ≤ K then
    ((K - k - i + 1 : ℝ) * (K - k - i + 2 : ℝ)) / ((K - k + 1 : ℝ) * (K - i + 1 : ℝ))
  else if 0 < t ∧ t < min k i ∧ k + i - t ≤ K then
    (2 * (K + t - k - i + 1 : ℝ)) / ((K - k + 1 : ℝ) * (K - i + 1 : ℝ))
  else if t = k ∧ k ≤ i then
    (i - k + 1 : ℝ) / (K - k + 1 : ℝ)
  else if t = i ∧ i < k then
    (k - i + 1 : ℝ) / (K - i + 1 : ℝ)
  else 0

theorem contiguousOverlapProb_def (K k i t : ℕ) :
    contiguousOverlapProb K k i t =
      if t = 0 ∧ k + i ≤ K then
        ((K - k - i + 1 : ℝ) * (K - k - i + 2 : ℝ)) / ((K - k + 1 : ℝ) * (K - i + 1 : ℝ))
      else if 0 < t ∧ t < min k i ∧ k + i - t ≤ K then
        (2 * (K + t - k - i + 1 : ℝ)) / ((K - k + 1 : ℝ) * (K - i + 1 : ℝ))
      else if t = k ∧ k ≤ i then
        (i - k + 1 : ℝ) / (K - k + 1 : ℝ)
      else if t = i ∧ i < k then
        (k - i + 1 : ℝ) / (K - i + 1 : ℝ)
      else 0 := by
  unfold contiguousOverlapProb
  rfl

theorem contiguousOverlapProb_nonneg {K k i : ℕ} (hkK : k ≤ K) (hiK : i ≤ K) (t : ℕ) :
    0 ≤ contiguousOverlapProb K k i t := by
  unfold contiguousOverlapProb
  have hk' : (k : ℝ) ≤ K := by exact_mod_cast hkK
  have hi' : (i : ℝ) ≤ K := by exact_mod_cast hiK
  split_ifs with h1 h2 h3 h4
  · have hki : (k : ℝ) + i ≤ K := by exact_mod_cast h1.2
    have hnum1 : (0 : ℝ) ≤ K - k - i + 1 := by linarith
    have hnum2 : (0 : ℝ) ≤ K - k - i + 2 := by linarith
    positivity
  · have hkit : (k : ℝ) + i ≤ (K : ℝ) + t := by exact_mod_cast (by omega : k + i ≤ K + t)
    have hnum : (0 : ℝ) ≤ K + t - k - i + 1 := by linarith
    positivity
  · have hki : (k : ℝ) ≤ i := by exact_mod_cast h3.2
    positivity
  · have hik : (i : ℝ) ≤ k := by exact_mod_cast h4.2.le
    positivity
  · exact le_rfl

theorem contiguousOverlapProb_eq_zero_of_lt_sub {K k i t : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hi1 : 1 ≤ i) (hiK : i ≤ K) (ht : t < i + k - K) :
    contiguousOverlapProb K k i t = 0 := by
  unfold contiguousOverlapProb
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

theorem contiguousOverlapProb_eq_zero_of_min_lt {K k i t : ℕ} (ht : min k i < t) :
    contiguousOverlapProb K k i t = 0 := by
  unfold contiguousOverlapProb
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Exact cardinality of the intersection of two valid contiguous chunk blocks. -/
theorem card_inter_contiguousChunkSet {K k i a b : ℕ} (hak : a + k ≤ K) (hbi : b + i ≤ K) :
    (contiguousChunkSet K k a ∩ contiguousChunkSet K i b).card =
      min (a + k) (b + i) - max a b := by
  have hbij : (Finset.Ico (max a b) (min (a + k) (b + i))).attach.image
      (fun n ↦ (⟨n.1, by
        have hmem := Finset.mem_Ico.mp n.2
        simp only [Nat.min_def] at hmem
        split_ifs at hmem <;> omega⟩ : Fin K)) =
        contiguousChunkSet K k a ∩ contiguousChunkSet K i b := by
    ext x
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico,
      Finset.mem_inter, mem_contiguousChunkSet_iff]
    constructor
    · rintro ⟨n, ⟨hn1, hn2⟩, rfl⟩
      dsimp only
      simp only [Nat.min_def, Nat.max_def] at hn1 hn2
      split_ifs at hn1 hn2 <;> exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · rintro ⟨⟨hx1, hx2⟩, ⟨hx3, hx4⟩⟩
      refine ⟨x.val, ⟨?_, ?_⟩, Fin.ext rfl⟩
      · simp only [Nat.max_def]; split_ifs <;> omega
      · simp only [Nat.min_def]; split_ifs <;> omega
  rw [← hbij, Finset.card_image_of_injective, Finset.card_attach, Nat.card_Ico]
  intro m n hmn
  exact Subtype.ext (congrArg Fin.val hmn)

/-- Combinatorial count of contiguous block pairs `(a, b) ∈ range (K - k + 1) × range (K - i + 1)`
with overlap `t`, verifying `eq:pt_cont` for all `1 ≤ k ≤ K` and `1 ≤ i ≤ K`. -/
theorem card_contiguousOverlapPairs_eq {K k i t : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hi1 : 1 ≤ i) (hiK : i ≤ K) :
    (((Finset.range (K - k + 1)) ×ˢ (Finset.range (K - i + 1))).filter
      fun p ↦ (contiguousChunkSet K k p.1 ∩ contiguousChunkSet K i p.2).card = t).card =
      if t = 0 ∧ k + i ≤ K then (K - k - i + 1) * (K - k - i + 2)
      else if 0 < t ∧ t < min k i ∧ k + i - t ≤ K then 2 * (K + t - k - i + 1)
      else if t = k ∧ k ≤ i then (K - i + 1) * (i - k + 1)
      else if t = i ∧ i < k then (K - k + 1) * (k - i + 1)
      else 0 := by
  have hcongr : ((Finset.range (K - k + 1)) ×ˢ (Finset.range (K - i + 1))).filter
      (fun p ↦ (contiguousChunkSet K k p.1 ∩ contiguousChunkSet K i p.2).card = t) =
      ((Finset.range (K - k + 1)) ×ˢ (Finset.range (K - i + 1))).filter
      (fun p ↦ min (p.1 + k) (p.2 + i) - max p.1 p.2 = t) := by
    refine Finset.filter_congr fun p hp ↦ ?_
    simp only [Finset.mem_product, Finset.mem_range] at hp
    rw [card_inter_contiguousChunkSet (by omega) (by omega)]
  rw [hcongr]
  split_ifs with h1 h2 h3 h4
  · rcases h1 with ⟨ht0, hki⟩
    subst t
    let M := K - k - i
    let S₁ := ((Finset.range (M + 1)).sigma fun a ↦ Finset.range (M + 1 - a)).image
      (fun q : Σ _ : ℕ, ℕ ↦ (q.1, q.1 + k + q.2))
    let S₂ := ((Finset.range (M + 1)).sigma fun b ↦ Finset.range (M + 1 - b)).image
      (fun q : Σ _ : ℕ, ℕ ↦ (q.1 + i + q.2, q.1))
    have hunion : ((Finset.range (K - k + 1)) ×ˢ (Finset.range (K - i + 1))).filter
        (fun p ↦ min (p.1 + k) (p.2 + i) - max p.1 p.2 = 0) = S₁ ∪ S₂ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        S₁, S₂, Finset.mem_image, Finset.mem_sigma]
      constructor
      · rintro ⟨⟨ha, hb⟩, hmin⟩
        simp only [Nat.min_def, Nat.max_def] at hmin
        have hdisj : a + k ≤ b ∨ b + i ≤ a := by split_ifs at hmin <;> omega
        rcases hdisj with hab | hba
        · left
          refine ⟨⟨a, b - (a + k)⟩, ?_, ?_⟩
          · dsimp only; exact ⟨by omega, by omega⟩
          · ext <;> dsimp; omega
        · right
          refine ⟨⟨b, a - (b + i)⟩, ?_, ?_⟩
          · dsimp only; exact ⟨by omega, by omega⟩
          · ext <;> dsimp; omega
      · rintro (⟨⟨a', d⟩, ⟨ha', hd⟩, heq⟩ | ⟨⟨b', d⟩, ⟨hb', hd⟩, heq⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          dsimp only; simp only [Nat.min_def, Nat.max_def]; split_ifs <;> omega
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          dsimp only; simp only [Nat.min_def, Nat.max_def]; split_ifs <;> omega
    have hdisjS : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ hS₁ hS₂
      simp only [S₁, S₂, Finset.mem_image, Finset.mem_sigma, Finset.mem_range] at hS₁ hS₂
      rcases hS₁ with ⟨⟨a₁, d₁⟩, _, heq1⟩
      rcases hS₂ with ⟨⟨b₂, d₂⟩, _, heq2⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
      obtain ⟨h1', h2'⟩ := Prod.mk.inj heq2
      omega
    have hcard_sig : ((Finset.range (M + 1)).sigma fun a ↦ Finset.range (M + 1 - a)).card * 2 =
        (M + 1) * (M + 2) := by
      rw [Finset.card_sigma]
      simp only [Finset.card_range]
      clear hunion hdisjS S₁ S₂
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ']
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        linarith
    have hcardS₁ :
        S₁.card = ((Finset.range (M + 1)).sigma fun a ↦ Finset.range (M + 1 - a)).card := by
      apply Finset.card_image_of_injOn
      intro x _ y _ hxy
      obtain ⟨h1', h2'⟩ := Prod.mk.inj hxy
      refine Sigma.ext h1' (heq_of_eq ?_)
      omega
    have hcardS₂ :
        S₂.card = ((Finset.range (M + 1)).sigma fun b ↦ Finset.range (M + 1 - b)).card := by
      apply Finset.card_image_of_injOn
      intro x _ y _ hxy
      obtain ⟨h1', h2'⟩ := Prod.mk.inj hxy
      refine Sigma.ext h2' (heq_of_eq ?_)
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisjS, hcardS₁, hcardS₂, ← mul_two, hcard_sig]
  · rcases h2 with ⟨ht0, htmin, hkit⟩
    let N := K + t - k - i + 1
    let S₁ := (Finset.range N).image fun a ↦ (a, a + k - t)
    let S₂ := (Finset.range N).image fun b ↦ (b + i - t, b)
    have hunion : ((Finset.range (K - k + 1)) ×ˢ (Finset.range (K - i + 1))).filter
        (fun p ↦ min (p.1 + k) (p.2 + i) - max p.1 p.2 = t) = S₁ ∪ S₂ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        S₁, S₂, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb⟩, hmin⟩
        simp only [Nat.min_def, Nat.max_def] at hmin htmin
        have hcases : (a < b ∧ b = a + k - t) ∨ (b < a ∧ a = b + i - t) := by
          split_ifs at hmin htmin <;> omega
        rcases hcases with ⟨hab, rfl⟩ | ⟨hba, rfl⟩
        · exact Or.inl ⟨a, by omega, rfl⟩
        · exact Or.inr ⟨b, by omega, rfl⟩
      · rintro (⟨a', ha', heq⟩ | ⟨b', hb', heq⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          simp only [Nat.min_def, Nat.max_def] at htmin ⊢; split_ifs at htmin ⊢ <;> omega
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          simp only [Nat.min_def, Nat.max_def] at htmin ⊢; split_ifs at htmin ⊢ <;> omega
    have hdisjS : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ hS₁ hS₂
      simp only [S₁, S₂, Finset.mem_image, Finset.mem_range] at hS₁ hS₂
      rcases hS₁ with ⟨a', _, heq1⟩
      rcases hS₂ with ⟨b', _, heq2⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
      obtain ⟨h1', h2'⟩ := Prod.mk.inj heq2
      omega
    have hcardS₁ : S₁.card = N := by
      rw [Finset.card_image_of_injOn (fun x _ y _ hxy ↦ (Prod.mk.inj hxy).1), Finset.card_range]
    have hcardS₂ : S₂.card = N := by
      rw [Finset.card_image_of_injOn (fun x _ y _ hxy ↦ (Prod.mk.inj hxy).2), Finset.card_range]
    rw [hunion, Finset.card_union_of_disjoint hdisjS, hcardS₁, hcardS₂]
    omega
  · rcases h3 with ⟨htk, hki⟩
    subst t
    let S := ((Finset.range (K - i + 1)) ×ˢ (Finset.range (i - k + 1))).image
      fun q : ℕ × ℕ ↦ (q.1 + q.2, q.1)
    have heqS : ((Finset.range (K - k + 1)) ×ˢ (Finset.range (K - i + 1))).filter
        (fun p ↦ min (p.1 + k) (p.2 + i) - max p.1 p.2 = k) = S := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, S, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb⟩, hmin⟩
        simp only [Nat.min_def, Nat.max_def] at hmin
        refine ⟨(b, a - b), ⟨hb, by split_ifs at hmin <;> omega⟩, ?_⟩
        ext <;> dsimp; split_ifs at hmin <;> omega
      · rintro ⟨⟨b', d⟩, ⟨hb', hd⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        refine ⟨⟨by omega, hb'⟩, ?_⟩
        simp only [Nat.min_def, Nat.max_def]; split_ifs <;> omega
    rw [heqS, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x _ y _ hxy
    obtain ⟨h1', h2'⟩ := Prod.mk.inj hxy
    ext <;> omega
  · rcases h4 with ⟨hti, hik⟩
    subst t
    let S := ((Finset.range (K - k + 1)) ×ˢ (Finset.range (k - i + 1))).image
      fun q : ℕ × ℕ ↦ (q.1, q.1 + q.2)
    have heqS : ((Finset.range (K - k + 1)) ×ˢ (Finset.range (K - i + 1))).filter
        (fun p ↦ min (p.1 + k) (p.2 + i) - max p.1 p.2 = i) = S := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, S, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb⟩, hmin⟩
        simp only [Nat.min_def, Nat.max_def] at hmin
        refine ⟨(a, b - a), ⟨ha, by split_ifs at hmin <;> omega⟩, ?_⟩
        ext <;> dsimp; split_ifs at hmin <;> omega
      · rintro ⟨⟨a', d⟩, ⟨ha', hd⟩, heq⟩
        obtain ⟨rfl, h2'⟩ := Prod.mk.inj heq
        refine ⟨⟨ha', by omega⟩, ?_⟩
        simp only [Nat.min_def, Nat.max_def]; split_ifs <;> omega
    rw [heqS, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x _ y _ hxy
    obtain ⟨h1', h2'⟩ := Prod.mk.inj hxy
    ext <;> omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only [Nat.min_def, Nat.max_def] at h1 h2 h3 h4 ⊢
    split_ifs at h1 h2 h3 h4 ⊢ <;> omega

/-- `contiguousOverlapProb K k i t` equals the ratio of contiguous overlap pairs to
`(K - k + 1) * (K - i + 1)`. -/
theorem contiguousOverlapProb_eq_card_div {K k i t : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hi1 : 1 ≤ i) (hiK : i ≤ K) :
    contiguousOverlapProb K k i t =
      ((((Finset.range (K - k + 1)) ×ˢ (Finset.range (K - i + 1))).filter
        fun p ↦ (contiguousChunkSet K k p.1 ∩ contiguousChunkSet K i p.2).card = t).card : ℝ) /
        ((K - k + 1 : ℝ) * (K - i + 1 : ℝ)) := by
  rw [card_contiguousOverlapPairs_eq hk1 hkK hi1 hiK, contiguousOverlapProb_def]
  have hk' : (k : ℝ) ≤ K := by exact_mod_cast hkK
  have hi' : (i : ℝ) ≤ K := by exact_mod_cast hiK
  have hKk : (0 : ℝ) < (K - k + 1 : ℝ) := by linarith
  have hKi : (0 : ℝ) < (K - i + 1 : ℝ) := by linarith
  split_ifs with h1 h2 h3 h4
  · rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    push_cast
    ring
  · rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_add]
    push_cast
    ring
  · rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_sub hiK, Nat.cast_sub h3.2]
    push_cast
    field_simp [hKk.ne', hKi.ne']
  · rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_sub hkK, Nat.cast_sub h4.2.le]
    push_cast
    field_simp [hKk.ne', hKi.ne']
  · simp

/-- The Contiguous BA overlap probabilities sum to `1` over `t ∈ [i + k - K, min k i]`. -/
theorem sum_contiguousOverlapProb_eq_one {K k i : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hi1 : 1 ≤ i) (hiK : i ≤ K) :
    ∑ t ∈ Finset.Icc (i + k - K) (min k i), contiguousOverlapProb K k i t = 1 := by
  simp_rw [contiguousOverlapProb_eq_card_div hk1 hkK hi1 hiK]
  rw [← Finset.sum_div]
  have hpart : ∑ t ∈ Finset.Icc (i + k - K) (min k i),
      (((Finset.range (K - k + 1)) ×ˢ (Finset.range (K - i + 1))).filter
        fun p ↦ (contiguousChunkSet K k p.1 ∩ contiguousChunkSet K i p.2).card = t).card =
      ((Finset.range (K - k + 1)) ×ˢ (Finset.range (K - i + 1))).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range]
      constructor
      · rintro ⟨_, _, hp, _⟩
        exact hp
      · intro hp
        refine ⟨(contiguousChunkSet K k p.1 ∩ contiguousChunkSet K i p.2).card, ?_, hp, rfl⟩
        rw [card_inter_contiguousChunkSet (by omega) (by omega)]
        simp only [Nat.min_def, Nat.max_def]; split_ifs <;> omega
    · intro t₁ _ t₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact hne (hp₁.2.symm.trans hp₂.2)
  have hk' : (k : ℝ) ≤ K := by exact_mod_cast hkK
  have hi' : (i : ℝ) ≤ K := by exact_mod_cast hiK
  have hKk : (0 : ℝ) < (K - k + 1 : ℝ) := by linarith
  have hKi : (0 : ℝ) < (K - i + 1 : ℝ) := by linarith
  have hcast : (∑ t ∈ Finset.Icc (i + k - K) (min k i),
      ((((Finset.range (K - k + 1)) ×ˢ (Finset.range (K - i + 1))).filter
        fun p ↦ (contiguousChunkSet K k p.1 ∩ contiguousChunkSet K i p.2).card = t).card : ℝ)) =
      (K - k + 1 : ℝ) * (K - i + 1 : ℝ) := by
    have hnat := congrArg (Nat.cast : ℕ → ℝ) hpart
    rw [Nat.cast_sum, Finset.card_product, Finset.card_range, Finset.card_range,
      Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_sub hkK, Nat.cast_sub hiK] at hnat
    push_cast at hnat
    exact hnat
  rw [hcast, div_self (mul_ne_zero hKk.ne' hKi.ne')]

/-! ### Unified Bandwidth Allocation Scheme Interface -/

/-- A bandwidth allocation scheme on `K` chunks specified by its chunk-overlap probabilities
`p_{k,i}^{(t)}` (Section II-B). -/
structure BAAllocationScheme (K : ℕ) where
  /-- Probability `overlapProb k i t` that a type-`i` interferer shares `t` chunks with a
  type-`k` typical transmitter. -/
  overlapProb : ℕ → ℕ → ℕ → ℝ
  /-- Overlap probabilities are nonnegative for valid types `1 ≤ k ≤ K`, `1 ≤ i ≤ K`. -/
  nonneg : ∀ {k i}, 1 ≤ k → k ≤ K → 1 ≤ i → i ≤ K → ∀ t, 0 ≤ overlapProb k i t
  /-- Overlap probabilities vanish below `i + k - K`. -/
  eq_zero_of_lt_sub : ∀ {k i t}, 1 ≤ k → k ≤ K → 1 ≤ i → i ≤ K →
    t < i + k - K → overlapProb k i t = 0
  /-- Overlap probabilities vanish above `min k i`. -/
  eq_zero_of_min_lt : ∀ {k i t}, min k i < t → overlapProb k i t = 0
  /-- Overlap probabilities sum to `1` over `t ∈ [i + k - K, min k i]` for valid types. -/
  sum_eq_one : ∀ {k i}, 1 ≤ k → k ≤ K → 1 ≤ i → i ≤ K →
    ∑ t ∈ Finset.Icc (i + k - K) (min k i), overlapProb k i t = 1

/-- The Random BA allocation scheme (`eq:pt`). -/
def randomBAScheme (K : ℕ) : BAAllocationScheme K where
  overlapProb := randomOverlapProb K
  nonneg _ _ _ _ t := randomOverlapProb_nonneg K _ _ t
  eq_zero_of_lt_sub _ hkK _ _ ht := randomOverlapProb_eq_zero_of_lt_sub hkK ht
  eq_zero_of_min_lt := randomOverlapProb_eq_zero_of_min_lt
  sum_eq_one _ hkK _ hiK := sum_randomOverlapProb_eq_one hkK hiK

/-- The Contiguous BA allocation scheme (`eq:pt_cont`). -/
def contiguousBAScheme (K : ℕ) : BAAllocationScheme K where
  overlapProb := contiguousOverlapProb K
  nonneg _ hkK _ hiK t := contiguousOverlapProb_nonneg hkK hiK t
  eq_zero_of_lt_sub hk1 hkK hi1 hiK ht := contiguousOverlapProb_eq_zero_of_lt_sub hk1 hkK hi1 hiK ht
  eq_zero_of_min_lt := contiguousOverlapProb_eq_zero_of_min_lt
  sum_eq_one := sum_contiguousOverlapProb_eq_one

@[simp]
theorem randomBAScheme_overlapProb (K k i t : ℕ) :
    (randomBAScheme K).overlapProb k i t = randomOverlapProb K k i t := by
  unfold randomBAScheme
  rfl

@[simp]
theorem contiguousBAScheme_overlapProb (K k i t : ℕ) :
    (contiguousBAScheme K).overlapProb k i t = contiguousOverlapProb K k i t := by
  unfold contiguousBAScheme
  rfl

end Papers.arxiv_2108_11472
