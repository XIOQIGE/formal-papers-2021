module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Dolžan, "The Metric Dimension of the
   Zero-Divisor Graph of a Matrix Semiring", arXiv:2111.07717 (v1),
   https://arxiv.org/abs/2111.07717. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07717.BooleanStrata

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Metric Dimension of the Zero-Divisor Graph of Boolean Matrices

This module completes Section 3 of Dolžan's paper on the metric dimension of the zero-divisor
graph $\Gamma(M_n(\mathbb{B}))$ of $n \times n$ matrices over the binary Boolean semifield
$\mathbb{B}$ (`BoolSemifield`), building on `Papers.arxiv_2111_07717.BooleanStrata`, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_07717.initFinset`, `Papers.arxiv_2111_07717.omittedRepSet`,
  `Papers.arxiv_2111_07717.boolResolvingMatrices`,
  `Papers.arxiv_2111_07717.boolResolvingFinset`: the resolving candidate $W_R \subseteq
  V(\Gamma(M_n(\mathbb{B})))$ obtained by omitting one representative from each twin stratum and
  omitting $T_{N_{n - 1}, \emptyset}$ and $T_{\emptyset, N_{n - 1}}$.
* `Papers.arxiv_2111_07717.card_boolResolvingFinset_int`,
  `Papers.arxiv_2111_07717.twin_sum_le_card_of_isMetricGenerator`: exact cardinality formula for
  $W_R$ (`2 ≤ n`) and the twin-stratum lower bound on any resolving set.
* `Papers.arxiv_2111_07717.isMetricGenerator_boolResolvingFinset`,
  `Papers.arxiv_2111_07717.metricDim_zeroDivisorGraph_boolMatrix`: resolvability of $W_R$ for
  `3 ≤ n` and the exact metric dimension formula for $\Gamma(M_n(\mathbb{B}))$ for all `2 ≤ n`.
* `Papers.arxiv_2111_07717.card_zeroDivisorsFinset_boolMatrix_int`,
  `Papers.arxiv_2111_07717.card_zeroDivisorsFinset_boolMatrix_sub_metricDim`,
  `Papers.arxiv_2111_07717.metricDim_zeroDivisorGraph_boolMatrix_three`,
  `Papers.arxiv_2111_07717.literal_mul_ne_zero_formula_three_ne_metricDim`: exact count of
  $|Z(M_n(\mathbb{B}))|$, closed-form difference $|Z(M_n(\mathbb{B}))| -
  \mathrm{dim}_M(\Gamma(M_n(\mathbb{B}))) = 2^{2n} - 2^{n + 1} - 2n + 3$, and concrete `n = 3`
  evaluations.

## Source correspondence

* Section 3 (`main.tex`, lines 253–284, 312–366): construction of
  $R$ and $W_R$, Lemma 3.6 (``), Remark 3.7 (``), Theorem 3.10
  (``), and Theorem 3.11 (``).

## Formalization Notes

* **Summation index condition in Lemma 3.6, Remark 3.7, and Theorem 3.11** (`arXiv:2111.07717v1`,
  lines 268, 280, 348): `ij ≠ 0` literally drops `i = 0` and `j = 0` terms (`58` at `n = 3`),
  whereas `I ∪ J ≠ ∅` requires `i + j ≠ 0` (`202` at `n = 3`, see
  `literal_mul_ne_zero_formula_three_ne_metricDim`).
-/

@[expose] public section

namespace Papers.arxiv_2111_07717

section ResolvingSetAndMetricDim

private lemma ssubset_univ_of_card_lt {n : ℕ} {s : Finset (Fin n)} (h : s.card < n) :
    s ⊂ Finset.univ :=
  ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ by
    rw [heq, Finset.card_univ, Fintype.card_fin] at h; omega⟩

/-- The initial-segment index set $N_{n - 1} \subseteq N_n$ consisting of indices `< n - 1`. -/
def initFinset (n : ℕ) : Finset (Fin n) := Finset.univ.filter fun k ↦ k.val < n - 1

/-- Definitional expansion of `initFinset`. -/
theorem initFinset_def (n : ℕ) : initFinset n = Finset.univ.filter fun k ↦ k.val < n - 1 := rfl

/-- Membership characterization for `initFinset`. -/
@[simp, grind =]
theorem mem_initFinset_iff {n : ℕ} {k : Fin n} : k ∈ initFinset n ↔ k.val < n - 1 := by
  simp [initFinset]

private lemma initFinset_eq_erase {n : ℕ} (hn : 1 ≤ n) :
    initFinset n = Finset.univ.erase ⟨n - 1, by omega⟩ := by
  ext k; simp only [mem_initFinset_iff, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
    Fin.ext_iff]; have := k.isLt; omega

private lemma card_initFinset {n : ℕ} (hn : 1 ≤ n) : (initFinset n).card = n - 1 := by
  rw [initFinset_eq_erase hn, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

/-- Set $R$ of omitted twin-stratum representatives used in constructing $W_R$: one representative
`X I J` for each nonempty proper `I, J ⊂ Finset.univ`, one representative `Y I` of
$T_{I, \emptyset}$ and `Z I` of $T_{\emptyset, I}$ for each nonempty proper `I` with
`I.card ≤ n - 2`, together with $T_{N_{n - 1}, \emptyset}$ and $T_{\emptyset, N_{n - 1}}$. -/
noncomputable def omittedRepSet (n : ℕ)
    (X : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield)
    (Y Z : Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield) :
    Finset (Matrix (Fin n) (Fin n) BoolSemifield) := by
  classical
  let P := Finset.univ.filter fun I : Finset (Fin n) ↦ I.Nonempty ∧ I ⊂ Finset.univ
  let S := Finset.univ.filter fun I : Finset (Fin n) ↦
    I.Nonempty ∧ I ⊂ Finset.univ ∧ I.card ≤ n - 2
  exact (P ×ˢ P).image (fun p ↦ X p.1 p.2) ∪ (S.biUnion fun I ↦ {Y I, Z I}) ∪
    boolStratum n (initFinset n) ∅ ∪ boolStratum n ∅ (initFinset n)

/-- Definitional expansion of `omittedRepSet`. -/
theorem omittedRepSet_def (n : ℕ)
    (X : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield)
    (Y Z : Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield) :
    omittedRepSet n X Y Z = (by
      classical
      let P := Finset.univ.filter fun I : Finset (Fin n) ↦ I.Nonempty ∧ I ⊂ Finset.univ
      let S := Finset.univ.filter fun I : Finset (Fin n) ↦
        I.Nonempty ∧ I ⊂ Finset.univ ∧ I.card ≤ n - 2
      exact (P ×ˢ P).image (fun p ↦ X p.1 p.2) ∪ (S.biUnion fun I ↦ {Y I, Z I}) ∪
        boolStratum n (initFinset n) ∅ ∪ boolStratum n ∅ (initFinset n)) := rfl

/-- Matrix finset $W_R = (\bigcup_{I, J \subsetneq N_n,\, I \cup J \neq \emptyset} T_{I, J})
\setminus R$ of resolving matrices in $M_n(\mathbb{B})$. -/
noncomputable def boolResolvingMatrices (n : ℕ)
    (X : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield)
    (Y Z : Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield) :
    Finset (Matrix (Fin n) (Fin n) BoolSemifield) := by
  classical
  let G := (Finset.univ ×ˢ Finset.univ).filter fun p : Finset (Fin n) × Finset (Fin n) ↦
    p.1 ⊂ Finset.univ ∧ p.2 ⊂ Finset.univ ∧ (p.1 ∪ p.2).Nonempty
  exact (G.biUnion fun p ↦ boolStratum n p.1 p.2) \ omittedRepSet n X Y Z

/-- Definitional expansion of `boolResolvingMatrices`. -/
theorem boolResolvingMatrices_def (n : ℕ)
    (X : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield)
    (Y Z : Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield) :
    boolResolvingMatrices n X Y Z = (by
      classical
      let G := (Finset.univ ×ˢ Finset.univ).filter fun p : Finset (Fin n) × Finset (Fin n) ↦
        p.1 ⊂ Finset.univ ∧ p.2 ⊂ Finset.univ ∧ (p.1 ∪ p.2).Nonempty
      exact (G.biUnion fun p ↦ boolStratum n p.1 p.2) \ omittedRepSet n X Y Z) := rfl

/-- Vertex finset $W_R \subseteq V(\Gamma(M_n(\mathbb{B})))$ corresponding to
`boolResolvingMatrices n X Y Z`. -/
noncomputable def boolResolvingFinset (n : ℕ)
    (X : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield)
    (Y Z : Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield) :
    Finset (nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)) := by
  classical exact Finset.univ.filter fun u ↦ u.1 ∈ boolResolvingMatrices n X Y Z

/-- Definitional expansion of `boolResolvingFinset`. -/
theorem boolResolvingFinset_def (n : ℕ)
    (X : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield)
    (Y Z : Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield) :
    boolResolvingFinset n X Y Z =
      (by classical exact Finset.univ.filter fun u ↦ u.1 ∈ boolResolvingMatrices n X Y Z) := rfl

/-- Membership characterization for `boolResolvingFinset`. -/
@[simp, grind =]
theorem mem_boolResolvingFinset_iff {n : ℕ}
    {X : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield}
    {Y Z : Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield}
    {u : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)} :
    u ∈ boolResolvingFinset n X Y Z ↔
      (u : Matrix (Fin n) (Fin n) BoolSemifield) ∈ boolResolvingMatrices n X Y Z := by
  classical simp [boolResolvingFinset]

private noncomputable def validStratumPairs (n : ℕ) :
    Finset (Finset (Fin n) × Finset (Fin n)) := by
  classical exact (Finset.univ ×ˢ Finset.univ).filter fun p ↦
    p.1 ⊂ Finset.univ ∧ p.2 ⊂ Finset.univ ∧ (p.1 ∪ p.2).Nonempty

private lemma mem_validStratumPairs_iff {n : ℕ} {p : Finset (Fin n) × Finset (Fin n)} :
    p ∈ validStratumPairs n ↔ p.1 ⊂ Finset.univ ∧ p.2 ⊂ Finset.univ ∧ (p.1 ∪ p.2).Nonempty := by
  classical simp [validStratumPairs]

private lemma zeroRows_zeroCols_mem_validStratumPairs {n : ℕ}
    (u : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)) :
    (zeroRows u.1, zeroCols u.1) ∈ validStratumPairs n := by
  obtain ⟨hu0, hzd⟩ := (mem_nonZeroZeroDivisors_matrix_iff u.1).mp u.2
  refine mem_validStratumPairs_iff.mpr
    ⟨zeroRows_ssubset_univ_iff.mpr hu0, zeroCols_ssubset_univ_iff.mpr hu0, ?_⟩
  exact hzd.elim (fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_union_left _ hi⟩)
    fun ⟨j, hj⟩ ↦ ⟨j, Finset.mem_union_right _ hj⟩

private lemma card_finset_eq_sum_validStratumPairs {n : ℕ}
    (W : Finset (nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield))) :
    W.card = ∑ p ∈ validStratumPairs n, (boolStratumVertices n p.1 p.2 ∩ W).card := by
  classical
  have hW : W = (validStratumPairs n).biUnion fun p ↦ boolStratumVertices n p.1 p.2 ∩ W := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_inter]
    exact ⟨fun hu ↦ ⟨(zeroRows u.1, zeroCols u.1), zeroRows_zeroCols_mem_validStratumPairs u,
      mem_boolStratumVertices_iff.mpr (mem_boolStratum_iff.mpr ⟨rfl, rfl⟩), hu⟩,
      fun ⟨_, _, _, hu⟩ ↦ hu⟩
  conv_lhs => rw [hW]
  refine Finset.card_biUnion fun p _ q _ hpq ↦ Finset.disjoint_left.mpr fun u hup huq ↦ ?_
  obtain ⟨hr1, hc1⟩ := mem_boolStratum_iff.mp (mem_boolStratumVertices_iff.mp
    (Finset.mem_inter.mp hup).1)
  obtain ⟨hr2, hc2⟩ := mem_boolStratum_iff.mp (mem_boolStratumVertices_iff.mp
    (Finset.mem_inter.mp huq).1)
  exact hpq (Prod.ext (hr1.symm.trans hr2) (hc1.symm.trans hc2))

private noncomputable def smallStratumPairs (n : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) := by
  classical exact (validStratumPairs n).filter fun p ↦ p.1.card ≤ n - 2 ∧ p.2.card ≤ n - 2

private noncomputable def largeStratumPairs (n : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) := by
  classical exact (validStratumPairs n).filter fun p ↦ p.1.card = n - 1 ∨ p.2.card = n - 1

private lemma validStratumPairs_eq_union_small_large {n : ℕ} (hn : 2 ≤ n) :
    validStratumPairs n = smallStratumPairs n ∪ largeStratumPairs n ∧
      Disjoint (smallStratumPairs n) (largeStratumPairs n) := by
  classical
  refine ⟨Finset.ext fun p ↦ ?_, Finset.disjoint_left.mpr fun p hs hl ↦ ?_⟩
  · simp only [smallStratumPairs, largeStratumPairs, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hp ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    obtain ⟨h1, h2, _⟩ := mem_validStratumPairs_iff.mp hp
    have hc1 : p.1.card < n := by
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card h1
    have hc2 : p.2.card < n := by
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card h2
    exact if hs : p.1.card ≤ n - 2 ∧ p.2.card ≤ n - 2 then Or.inl ⟨hp, hs⟩
      else Or.inr ⟨hp, by omega⟩
  · simp only [smallStratumPairs, largeStratumPairs, Finset.mem_filter] at hs hl
    obtain ⟨_, hs1, hs2⟩ := hs; obtain ⟨_, hl1 | hl2⟩ := hl <;> omega

private def twinDoubleSum (n : ℕ) : ℤ :=
  ∑ p ∈ ((Finset.range (n - 1) ×ˢ Finset.range (n - 1)).filter fun p ↦ p.1 + p.2 ≠ 0),
    (n.choose p.1 : ℤ) * (n.choose p.2 : ℤ) *
      ((∑ k ∈ Finset.range (n - p.2 + 1),
          (-1 : ℤ) ^ k * ((n - p.2).choose k : ℤ) *
            ((2 : ℤ) ^ (n - p.2 - k) - 1) ^ (n - p.1)) - 1)

private lemma sum_smallStratumPairs_int_eq {n : ℕ} (hn : 2 ≤ n) :
    ∑ p ∈ smallStratumPairs n, ((boolStratumCard n p.1 p.2 : ℤ) - 1) = twinDoubleSum n := by
  classical
  let idx := (Finset.range (n - 1) ×ˢ Finset.range (n - 1)).filter fun q ↦ q.1 + q.2 ≠ 0
  have hbij : smallStratumPairs n = idx.biUnion fun q ↦
      (Finset.univ : Finset (Fin n)).powersetCard q.1 ×ˢ
        (Finset.univ : Finset (Fin n)).powersetCard q.2 := by
    ext p; simp only [smallStratumPairs, mem_validStratumPairs_iff, Finset.mem_filter,
      Finset.mem_biUnion, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, idx, Finset.mem_range]
    refine ⟨fun ⟨⟨_, _, hne⟩, hc1, hc2⟩ ↦ ⟨(p.1.card, p.2.card), ⟨⟨by omega, by omega⟩, fun h0 ↦ by
      rw [Finset.card_eq_zero.mp (by omega : p.1.card = 0),
        Finset.card_eq_zero.mp (by omega : p.2.card = 0)] at hne; simp at hne⟩, rfl, rfl⟩, ?_⟩
    rintro ⟨⟨i, j⟩, ⟨⟨hi, hj⟩, hij⟩, rfl, rfl⟩
    have hne : (p.1 ∪ p.2).Nonempty := by
      by_cases h1 : p.1.Nonempty; · exact h1.mono Finset.subset_union_left
      rw [Finset.not_nonempty_iff_eq_empty] at h1
      exact (Finset.card_pos.mp (Nat.pos_of_ne_zero (by rw [h1] at hij; simpa using hij))).mono
        Finset.subset_union_right
    exact ⟨⟨ssubset_univ_of_card_lt (by omega), ssubset_univ_of_card_lt (by omega), hne⟩,
      by omega, by omega⟩
  rw [hbij, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    have hconst : ∀ p ∈ (Finset.univ : Finset (Fin n)).powersetCard q.1 ×ˢ
        (Finset.univ : Finset (Fin n)).powersetCard q.2,
        (boolStratumCard n p.1 p.2 : ℤ) - 1 =
          (∑ k ∈ Finset.range (n - q.2 + 1), (-1 : ℤ) ^ k * ((n - q.2).choose k : ℤ) *
            ((2 : ℤ) ^ (n - q.2 - k) - 1) ^ (n - q.1)) - 1 := fun p hp ↦ by
      simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp
      rw [boolStratumCard_int_eq (ssubset_univ_of_card_lt (by omega))
        (ssubset_univ_of_card_lt (by omega)), hp.1, hp.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_product,
      Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
  · refine fun q₁ _ q₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    simp only [Finset.mem_product, Finset.mem_powersetCard] at hp₁ hp₂
    exact hne (Prod.ext (hp₁.1.2.symm.trans hp₂.1.2) (hp₁.2.2.symm.trans hp₂.2.2))

private lemma mem_omittedRepSet_of_mem_boolStratum {n : ℕ}
    {X : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield}
    {Y Z : Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield}
    (hX : ∀ I J, I.Nonempty → I ⊂ Finset.univ → J.Nonempty → J ⊂ Finset.univ →
      X I J ∈ boolStratum n I J)
    (hY : ∀ I, I.Nonempty → I ⊂ Finset.univ → I.card ≤ n - 2 → Y I ∈ boolStratum n I ∅)
    (hZ : ∀ J, J.Nonempty → J ⊂ Finset.univ → J.card ≤ n - 2 → Z J ∈ boolStratum n ∅ J)
    {I J : Finset (Fin n)} (hp : (I, J) ∈ validStratumPairs n)
    {A : Matrix (Fin n) (Fin n) BoolSemifield} (hA : A ∈ boolStratum n I J) :
    A ∈ omittedRepSet n X Y Z ↔
      (I.Nonempty ∧ J.Nonempty ∧ A = X I J) ∨
      (I.Nonempty ∧ J = ∅ ∧ I.card ≤ n - 2 ∧ A = Y I) ∨
      (I = ∅ ∧ J.Nonempty ∧ J.card ≤ n - 2 ∧ A = Z J) ∨
      (I = initFinset n ∧ J = ∅) ∨ (I = ∅ ∧ J = initFinset n) := by
  classical
  obtain ⟨hI, hJ, _⟩ := mem_validStratumPairs_iff.mp hp
  have hdisj : ∀ {I' J'}, A ∈ boolStratum n I' J' → I = I' ∧ J = J' := fun h2 ↦
    ⟨(mem_boolStratum_iff.mp hA).1.symm.trans (mem_boolStratum_iff.mp h2).1,
     (mem_boolStratum_iff.mp hA).2.symm.trans (mem_boolStratum_iff.mp h2).2⟩
  simp only [omittedRepSet, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro (((⟨⟨I', J'⟩, ⟨⟨hIn, hIs⟩, ⟨hJn, hJs⟩⟩, rfl⟩ |
      ⟨K, ⟨hKn, hKs, hKc⟩, rfl | rfl⟩) | hinit1) | hinit2)
    · obtain ⟨rfl, rfl⟩ := hdisj (hX I' J' hIn hIs hJn hJs); exact Or.inl ⟨hIn, hJn, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hdisj (hY K hKn hKs hKc); exact Or.inr (Or.inl ⟨hKn, rfl, hKc, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := hdisj (hZ K hKn hKs hKc)
      exact Or.inr (Or.inr (Or.inl ⟨rfl, hKn, hKc, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hdisj hinit1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hdisj hinit2))))
  · rintro (⟨hIn, hJn, rfl⟩ | ⟨hIn, rfl, hIc, rfl⟩ | ⟨rfl, hJn, hJc, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨(I, J), ⟨⟨hIn, hI⟩, ⟨hJn, hJ⟩⟩, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨I, ⟨hIn, hI, hIc⟩, Or.inl rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨J, ⟨hJn, hJ, hJc⟩, Or.inr rfl⟩))
    · exact Or.inl (Or.inr hA)
    · exact Or.inr hA

private lemma card_finset_int_of_sdiff_le_one {n : ℕ} (hn : 2 ≤ n)
    {W : Finset (nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield))}
    (h1 : ∀ p ∈ validStratumPairs n, (boolStratumVertices n p.1 p.2 \ W).card ≤ 1) :
    (by
      classical
      exact (W.card : ℤ) = twinDoubleSum n +
        (((validStratumPairs n).filter fun p ↦ boolStratumVertices n p.1 p.2 ⊆ W).card : ℤ)) := by
  classical
  let K := (validStratumPairs n).filter fun p ↦ boolStratumVertices n p.1 p.2 ⊆ W
  have hterm : ∀ p ∈ validStratumPairs n,
      ((boolStratumVertices n p.1 p.2 ∩ W).card : ℤ) =
        ((boolStratumCard n p.1 p.2 : ℤ) - 1) + if p ∈ K then 1 else 0 := fun p hp ↦ by
    obtain ⟨hI, hJ, hne⟩ := mem_validStratumPairs_iff.mp hp
    have hcard := card_boolStratumVertices hI hJ hne
    have hadd := Finset.card_inter_add_card_sdiff (boolStratumVertices n p.1 p.2) W
    have hle1 := h1 p hp
    by_cases hsub : boolStratumVertices n p.1 p.2 ⊆ W
    · have hpK : p ∈ K := Finset.mem_filter.mpr ⟨hp, hsub⟩
      have := Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr hsub)
      rw [ite_eq_left hpK]; omega
    · have hpK : p ∉ K := fun h ↦ hsub (Finset.mem_filter.mp h).2
      have := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hsub)
      rw [ite_eq_right hpK]; omega
  obtain ⟨hunion, hdisj⟩ := validStratumPairs_eq_union_small_large hn
  have hzero_large : ∑ p ∈ largeStratumPairs n, ((boolStratumCard n p.1 p.2 : ℤ) - 1) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      obtain ⟨hpv, hcard⟩ := Finset.mem_filter.mp hp
      obtain ⟨hI, hJ, _⟩ := mem_validStratumPairs_iff.mp hpv
      rw [boolStratumCard_eq_one_of_card_eq_sub_one hI hJ hcard]; ring
  rw [card_finset_eq_sum_validStratumPairs W, Nat.cast_sum, Finset.sum_congr rfl hterm,
    Finset.sum_add_distrib, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul, mul_one,
    hunion, Finset.sum_union hdisj, sum_smallStratumPairs_int_eq hn, hzero_large, add_zero]

private def isFullStratumPair (n : ℕ) (I J : Finset (Fin n)) : Prop :=
  (J = ∅ ∧ I.card = n - 1 ∧ I ≠ initFinset n) ∨ (I = ∅ ∧ J.card = n - 1 ∧ J ≠ initFinset n)

private lemma card_sdiff_boolResolvingFinset_eq {n : ℕ} (hn : 2 ≤ n)
    {X : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield}
    {Y Z : Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield}
    (hX : ∀ I J, I.Nonempty → I ⊂ Finset.univ → J.Nonempty → J ⊂ Finset.univ →
      X I J ∈ boolStratum n I J)
    (hY : ∀ I, I.Nonempty → I ⊂ Finset.univ → I.card ≤ n - 2 → Y I ∈ boolStratum n I ∅)
    (hZ : ∀ J, J.Nonempty → J ⊂ Finset.univ → J.card ≤ n - 2 → Z J ∈ boolStratum n ∅ J)
    {I J : Finset (Fin n)} (hp : (I, J) ∈ validStratumPairs n) :
    (by
      classical
      exact (boolStratumVertices n I J \ boolResolvingFinset n X Y Z).card =
        if isFullStratumPair n I J then 0 else 1) := by
  classical
  let W := boolResolvingFinset n X Y Z
  obtain ⟨hI, hJ, hne⟩ := mem_validStratumPairs_iff.mp hp
  have hc1 : I.card < n := by
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hI
  have hc2 : J.card < n := by
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hJ
  have hmem : ∀ u, u ∈ boolStratumVertices n I J \ W ↔
      u ∈ boolStratumVertices n I J ∧ u.1 ∈ omittedRepSet n X Y Z := fun u ↦ by
    simp only [Finset.mem_sdiff, W, mem_boolResolvingFinset_iff, boolResolvingMatrices,
      Finset.mem_biUnion, not_and, Classical.not_not]
    exact ⟨fun ⟨hu, h⟩ ↦ ⟨hu, h ⟨(I, J), by simpa [validStratumPairs] using hp,
      mem_boolStratumVertices_iff.mp hu⟩⟩, fun ⟨hu, hR⟩ ↦ ⟨hu, fun _ ↦ hR⟩⟩
  have hinit_c := card_initFinset (n := n) (by omega)
  by_cases hfull : isFullStratumPair n I J
  · rw [ite_eq_left hfull, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu; obtain ⟨huV, huR⟩ := (hmem u).mp hu
    rw [mem_omittedRepSet_of_mem_boolStratum hX hY hZ hp
      (mem_boolStratumVertices_iff.mp huV)] at huR
    rcases hfull with ⟨rfl, hIc, hni⟩ | ⟨rfl, hJc, hni⟩
    · rcases huR with ⟨_, hJn, _⟩ | ⟨_, _, hle, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact absurd hJn (by simp)
      · omega
      · simp at hIc; omega
      · exact hni rfl
      · simp at hIc; omega
    · rcases huR with ⟨hIn, _⟩ | ⟨hIn, _⟩ | ⟨_, _, hle, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact absurd hIn (by simp)
      · exact absurd hIn (by simp)
      · omega
      · simp at hJc; omega
      · exact hni rfl
  · rw [ite_eq_right hfull]
    have hsing : ∀ A (hAT : A ∈ boolStratum n I J),
        (∀ B ∈ boolStratum n I J, B ∈ omittedRepSet n X Y Z ↔ B = A) →
        (boolStratumVertices n I J \ W).card = 1 := fun A hAT hiff ↦ by
      rw [Finset.card_eq_one]
      refine ⟨⟨A, mem_nonZeroZeroDivisors_of_mem_boolStratum hI hJ hne hAT⟩,
        Finset.eq_singleton_iff_unique_mem.mpr ⟨(hmem _).mpr ⟨mem_boolStratumVertices_iff.mpr hAT,
          (hiff A hAT).mpr rfl⟩, fun u hu ↦ Subtype.ext ?_⟩⟩
      obtain ⟨huV, huR⟩ := (hmem u).mp hu
      exact (hiff u.1 (mem_boolStratumVertices_iff.mp huV)).mp huR
    by_cases hIJ : I.Nonempty ∧ J.Nonempty
    · refine hsing (X I J) (hX I J hIJ.1 hI hIJ.2 hJ) fun B hB ↦ ?_
      rw [mem_omittedRepSet_of_mem_boolStratum hX hY hZ hp hB]
      simp [hIJ.1, hIJ.2, Finset.nonempty_iff_ne_empty.mp hIJ.1,
        Finset.nonempty_iff_ne_empty.mp hIJ.2]
    · by_cases hJ0 : J = ∅
      · subst hJ0; have hIne : I.Nonempty := by simpa using hne
        by_cases hle : I.card ≤ n - 2
        · refine hsing (Y I) (hY I hIne hI hle) fun B hB ↦ ?_
          have hni : I ≠ initFinset n := fun h ↦ by rw [h] at hle; omega
          rw [mem_omittedRepSet_of_mem_boolStratum hX hY hZ hp hB]
          simp [hIne, Finset.nonempty_iff_ne_empty.mp hIne, hle, hni]
        · have hIi : I = initFinset n :=
            by_contra fun hni ↦ hfull (Or.inl ⟨rfl, by omega, hni⟩)
          subst hIi
          have ht1 := boolStratumCard_eq_one_of_card_eq_sub_one hI hJ (Or.inl hinit_c)
          refine hsing (defaultX n (initFinset n) ∅) (defaultX_mem_boolStratum hI hJ) fun B hB ↦ ?_
          rw [mem_omittedRepSet_of_mem_boolStratum hX hY hZ hp hB]
          exact ⟨fun _ ↦ Finset.card_le_one.mp ht1.le B hB _ (defaultX_mem_boolStratum hI hJ),
            fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
      · have hJne := Finset.nonempty_iff_ne_empty.mpr hJ0
        have hI0 : I = ∅ := by_contra fun h ↦ hIJ ⟨Finset.nonempty_iff_ne_empty.mpr h, hJne⟩
        subst hI0
        by_cases hle : J.card ≤ n - 2
        · refine hsing (Z J) (hZ J hJne hJ hle) fun B hB ↦ ?_
          have hni : J ≠ initFinset n := fun h ↦ by rw [h] at hle; omega
          rw [mem_omittedRepSet_of_mem_boolStratum hX hY hZ hp hB]
          simp [hJ0, hJne, hle, hni]
        · have hJi : J = initFinset n :=
            by_contra fun hni ↦ hfull (Or.inr ⟨rfl, by omega, hni⟩)
          subst hJi
          have ht1 := boolStratumCard_eq_one_of_card_eq_sub_one hI hJ (Or.inr hinit_c)
          refine hsing (defaultX n ∅ (initFinset n)) (defaultX_mem_boolStratum hI hJ) fun B hB ↦ ?_
          rw [mem_omittedRepSet_of_mem_boolStratum hX hY hZ hp hB]
          exact ⟨fun _ ↦ Finset.card_le_one.mp ht1.le B hB _ (defaultX_mem_boolStratum hI hJ),
            fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩

private lemma card_sdiff_boolResolvingFinset_le_one {n : ℕ} (hn : 2 ≤ n)
    {X : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield}
    {Y Z : Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield}
    (hX : ∀ I J, I.Nonempty → I ⊂ Finset.univ → J.Nonempty → J ⊂ Finset.univ →
      X I J ∈ boolStratum n I J)
    (hY : ∀ I, I.Nonempty → I ⊂ Finset.univ → I.card ≤ n - 2 → Y I ∈ boolStratum n I ∅)
    (hZ : ∀ J, J.Nonempty → J ⊂ Finset.univ → J.card ≤ n - 2 → Z J ∈ boolStratum n ∅ J)
    {p : Finset (Fin n) × Finset (Fin n)} (hp : p ∈ validStratumPairs n) :
    (by
      classical
      exact (boolStratumVertices n p.1 p.2 \ boolResolvingFinset n X Y Z).card ≤ 1) := by
  classical
  rw [card_sdiff_boolResolvingFinset_eq hn hX hY hZ hp]; split_ifs <;> omega

/-- Cardinality formula for the resolving candidate $W_R$ (`boolResolvingFinset`) when `2 ≤ n`
(with the corrected summation index condition `p.1 + p.2 ≠ 0`, i.e., `(i, j) ≠ (0, 0)`):
$$|W_R| = 2(n - 1) + \sum_{\substack{0 \le i, j \le n - 2 \\ i + j \neq 0}}
\binom{n}{i}\binom{n}{j}(t_{i, j} - 1).$$ -/
theorem card_boolResolvingFinset_int {n : ℕ} (hn : 2 ≤ n)
    {X : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield}
    {Y Z : Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield}
    (hX : ∀ I J, I.Nonempty → I ⊂ Finset.univ → J.Nonempty → J ⊂ Finset.univ →
      X I J ∈ boolStratum n I J)
    (hY : ∀ I, I.Nonempty → I ⊂ Finset.univ → I.card ≤ n - 2 → Y I ∈ boolStratum n I ∅)
    (hZ : ∀ J, J.Nonempty → J ⊂ Finset.univ → J.card ≤ n - 2 → Z J ∈ boolStratum n ∅ J) :
    ((boolResolvingFinset n X Y Z).card : ℤ) =
      2 * ((n : ℤ) - 1) +
        ∑ p ∈ ((Finset.range (n - 1) ×ˢ Finset.range (n - 1)).filter fun p ↦ p.1 + p.2 ≠ 0),
          (n.choose p.1 : ℤ) * (n.choose p.2 : ℤ) *
            ((∑ k ∈ Finset.range (n - p.2 + 1),
                (-1 : ℤ) ^ k * ((n - p.2).choose k : ℤ) *
                  ((2 : ℤ) ^ (n - p.2 - k) - 1) ^ (n - p.1)) - 1) := by
  classical
  let W := boolResolvingFinset n X Y Z
  let S_er := ((Finset.univ : Finset (Fin n)).powersetCard (n - 1)).erase (initFinset n)
  let rcSet := S_er ×ˢ ({∅} : Finset (Finset (Fin n))) ∪ ({∅} : Finset (Finset (Fin n))) ×ˢ S_er
  have h0s : (∅ : Finset (Fin n)) ⊂ Finset.univ := ssubset_univ_of_card_lt (by simp; omega)
  have hK_eq :
      ((validStratumPairs n).filter fun p ↦ boolStratumVertices n p.1 p.2 ⊆ W) = rcSet := by
    ext ⟨I, J⟩; simp only [Finset.mem_filter, rcSet, S_er, Finset.mem_union, Finset.mem_product,
      Finset.mem_erase, Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨hp, hsub⟩ ↦ ?_, fun hrc ↦ ?_⟩
    · have h0 := Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr hsub)
      rw [card_sdiff_boolResolvingFinset_eq hn hX hY hZ hp] at h0
      have hfull : isFullStratumPair n I J := by split_ifs at h0 with hf; · exact hf
      rcases hfull with ⟨hJ0, hc1, hni⟩ | ⟨hI0, hc2, hni⟩
      · exact Or.inl ⟨⟨hni, hc1⟩, hJ0⟩
      · exact Or.inr ⟨hI0, hni, hc2⟩
    · have hfull : isFullStratumPair n I J ∧ (I, J) ∈ validStratumPairs n := by
        rcases hrc with ⟨⟨hni, hc1⟩, rfl⟩ | ⟨rfl, hni, hc2⟩
        · exact ⟨Or.inl ⟨rfl, hc1, hni⟩, mem_validStratumPairs_iff.mpr
            ⟨ssubset_univ_of_card_lt (by dsimp only; omega), h0s,
              (Finset.card_pos.mp (by dsimp only; omega)).mono Finset.subset_union_left⟩⟩
        · exact ⟨Or.inr ⟨rfl, hc2, hni⟩, mem_validStratumPairs_iff.mpr
            ⟨h0s, ssubset_univ_of_card_lt (by dsimp only; omega),
              (Finset.card_pos.mp (by dsimp only; omega)).mono Finset.subset_union_right⟩⟩
      refine ⟨hfull.2, Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp ?_)⟩
      rw [card_sdiff_boolResolvingFinset_eq hn hX hY hZ hfull.2, ite_eq_left hfull.1]
  have hdisj_rc : Disjoint (S_er ×ˢ ({∅} : Finset (Finset (Fin n))))
      (({∅} : Finset (Finset (Fin n))) ×ˢ S_er) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [S_er, Finset.mem_product, Finset.mem_erase, Finset.mem_powersetCard,
        Finset.mem_singleton] at h1 h2
      have hc := h1.1.2.2; rw [h2.1, Finset.card_empty] at hc; omega
  have hcard_er : S_er.card = n - 1 := by
    have hmem : initFinset n ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - 1) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_initFinset (by omega)⟩
    have hsym := Nat.choose_symm (by omega : n - 1 ≤ n)
    rw [show n - (n - 1) = 1 by omega, Nat.choose_one_right] at hsym
    rw [Finset.card_erase_of_mem hmem, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, ← hsym]
  rw [card_finset_int_of_sdiff_le_one hn fun p hp ↦
      card_sdiff_boolResolvingFinset_le_one hn hX hY hZ hp,
    hK_eq, Finset.card_union_of_disjoint hdisj_rc, Finset.card_product, Finset.card_product,
    hcard_er, Finset.card_singleton, mul_one, one_mul]
  push_cast [show 1 ≤ n by omega]; change twinDoubleSum n + _ = 2 * ((n : ℤ) - 1) + twinDoubleSum n
  ring

/-- Every metric generator (resolving set) $W$ of $\Gamma(M_n(\mathbb{B}))$ (`2 ≤ n`) must contain
at least $t_{I, J} - 1$ vertices from each twin stratum $T_{I, J}$ with $|I|, |J| \le n - 2$ and
$I \cup J \neq \emptyset$, giving the twin-stratum lower bound:
$$\sum_{\substack{0 \le i, j \le n - 2 \\ i + j \neq 0}}
\binom{n}{i}\binom{n}{j}(t_{i, j} - 1) \le |W|.$$ -/
theorem twin_sum_le_card_of_isMetricGenerator {n : ℕ} (hn : 2 ≤ n)
    {W : Finset (nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield))}
    (hW : (zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).IsMetricGenerator
      (W : Set (nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)))) :
    (∑ p ∈ ((Finset.range (n - 1) ×ˢ Finset.range (n - 1)).filter fun p ↦ p.1 + p.2 ≠ 0),
        (n.choose p.1 : ℤ) * (n.choose p.2 : ℤ) *
          ((∑ k ∈ Finset.range (n - p.2 + 1),
              (-1 : ℤ) ^ k * ((n - p.2).choose k : ℤ) *
                ((2 : ℤ) ^ (n - p.2 - k) - 1) ^ (n - p.1)) - 1)) ≤ (W.card : ℤ) := by
  classical
  change twinDoubleSum n ≤ (W.card : ℤ)
  rw [card_finset_int_of_sdiff_le_one hn fun p _ ↦
    card_sdiff_le_one_of_pairwise_isTwin (pairwise_isTwin_boolStratumVertices (I := p.1) (J := p.2))
      hW]
  have : (0 : ℤ) ≤
      (((validStratumPairs n).filter fun p ↦ boolStratumVertices n p.1 p.2 ⊆ W).card : ℤ) :=
    Nat.cast_nonneg _
  linarith

private lemma two_le_boolStratumCard_row {n : ℕ} (hn : 3 ≤ n) {I : Finset (Fin n)}
    (hI : I ⊂ Finset.univ) (hIc : I.card ≤ n - 2) : 2 ≤ boolStratumCard n I ∅ := by
  classical
  have hsdiff : 1 < (Finset.univ \ I).card := by
    rw [Finset.card_sdiff_of_subset hI.subset, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ I).card)
  obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hi₁]; omega : 0 < ((Finset.univ \ I).erase i₁).card)
  obtain ⟨hi21, hi2s⟩ := Finset.mem_erase.mp hi₂
  have hi₁I : i₁ ∉ I := (Finset.mem_sdiff.mp hi₁).2
  have hi₂I : i₂ ∉ I := (Finset.mem_sdiff.mp hi2s).2
  let j₀ : Fin n := ⟨0, by omega⟩; let j₁ : Fin n := ⟨1, by omega⟩
  have hj01 : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  let M : Matrix (Fin n) (Fin n) BoolSemifield :=
    Matrix.of fun i j ↦ if i ∉ I ∧ ¬ (i = i₁ ∧ j = j₀) then 1 else 0
  have hM : M ∈ boolStratum n I ∅ := by
    rw [mem_boolStratum_iff_entries]
    refine ⟨fun i hi k ↦ by simp [M, hi], fun j hj ↦ absurd hj (by simp),
      fun s hs ↦ ?_, fun u _ ↦ ?_⟩
    · by_cases hs1 : s = i₁
      · exact ⟨j₁, by simp [M, hs, hj01.symm]⟩
      · exact ⟨j₀, by simp [M, hs, hs1]⟩
    · by_cases hu0 : u = j₀
      · exact ⟨i₂, by simp [M, hi₂I, hi21]⟩
      · exact ⟨i₁, by simp [M, hi₁I, hu0]⟩
  have hD := defaultX_mem_boolStratum hI
    ((Finset.ssubset_iff_of_subset (Finset.empty_subset _)).mpr ⟨j₀, Finset.mem_univ j₀, by simp⟩)
  have hne : M ≠ defaultX n I ∅ := fun h ↦ by
    have he := congr_fun₂ h i₁ j₀
    change (if i₁ ∉ I ∧ ¬ (i₁ = i₁ ∧ j₀ = j₀) then (1 : BoolSemifield) else 0) =
      defaultX n I ∅ i₁ j₀ at he
    simp [defaultX_apply, hi₁I] at he
  rw [boolStratumCard_def]
  calc
    2 = ({M, defaultX n I ∅} : Finset _).card := (Finset.card_pair hne).symm
    _ ≤ _ := Finset.card_le_card
      (Finset.insert_subset_iff.mpr ⟨hM, Finset.singleton_subset_iff.mpr hD⟩)

private lemma transpose_mem_boolResolvingFinset_iff {n : ℕ}
    {X : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield}
    {Y Z : Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield}
    (hX : ∀ I J, I.Nonempty → I ⊂ Finset.univ → J.Nonempty → J ⊂ Finset.univ →
      X I J ∈ boolStratum n I J)
    (hY : ∀ I, I.Nonempty → I ⊂ Finset.univ → I.card ≤ n - 2 → Y I ∈ boolStratum n I ∅)
    (hZ : ∀ J, J.Nonempty → J ⊂ Finset.univ → J.card ≤ n - 2 → Z J ∈ boolStratum n ∅ J)
    {u : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)} :
    transposeVertex u ∈ boolResolvingFinset n (fun I J ↦ (X J I).transpose)
        (fun I ↦ (Z I).transpose) (fun J ↦ (Y J).transpose) ↔
      u ∈ boolResolvingFinset n X Y Z := by
  have hX' : ∀ I J, I.Nonempty → I ⊂ Finset.univ → J.Nonempty → J ⊂ Finset.univ →
      (X J I).transpose ∈ boolStratum n I J := fun I J hIn hIs hJn hJs ↦
    transpose_mem_boolStratum_iff.mpr (hX J I hJn hJs hIn hIs)
  have hY' : ∀ I, I.Nonempty → I ⊂ Finset.univ → I.card ≤ n - 2 →
      (Z I).transpose ∈ boolStratum n I ∅ := fun I hIn hIs hIc ↦
    transpose_mem_boolStratum_iff.mpr (hZ I hIn hIs hIc)
  have hZ' : ∀ J, J.Nonempty → J ⊂ Finset.univ → J.card ≤ n - 2 →
      (Y J).transpose ∈ boolStratum n ∅ J := fun J hJn hJs hJc ↦
    transpose_mem_boolStratum_iff.mpr (hY J hJn hJs hJc)
  have hp := zeroRows_zeroCols_mem_validStratumPairs u
  have hp' := zeroRows_zeroCols_mem_validStratumPairs (transposeVertex u)
  have huA : u.1 ∈ boolStratum n (zeroRows u.1) (zeroCols u.1) := mem_boolStratum_iff.mpr ⟨rfl, rfl⟩
  have huA' : (transposeVertex u).1 ∈ boolStratum n (zeroRows (transposeVertex u).1)
      (zeroCols (transposeVertex u).1) := mem_boolStratum_iff.mpr ⟨rfl, rfl⟩
  have hmem : ∀ {X₀ Y₀ Z₀} (v : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)),
      v ∈ boolResolvingFinset n X₀ Y₀ Z₀ ↔ v.1 ∉ omittedRepSet n X₀ Y₀ Z₀ := fun v ↦ by
    classical
    rw [mem_boolResolvingFinset_iff]
    simp only [boolResolvingMatrices, Finset.mem_sdiff, Finset.mem_biUnion]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨(zeroRows v.1, zeroCols v.1),
      by simpa [validStratumPairs] using zeroRows_zeroCols_mem_validStratumPairs v,
      mem_boolStratum_iff.mpr ⟨rfl, rfl⟩⟩, h⟩⟩
  rw [hmem, hmem]; refine not_congr ?_
  rw [mem_omittedRepSet_of_mem_boolStratum hX' hY' hZ' hp' huA',
    mem_omittedRepSet_of_mem_boolStratum hX hY hZ hp huA]
  simp only [coe_transposeVertex, zeroRows_transpose, zeroCols_transpose, Matrix.transpose_inj]
  refine ⟨?_, ?_⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h2, h1, h3⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3, h4⟩))
    · exact Or.inr (Or.inl ⟨h2, h1, h3, h4⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h2, h1, h3⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3, h4⟩))
    · exact Or.inr (Or.inl ⟨h2, h1, h3, h4⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))

private lemma exists_mem_boolResolvingFinset_row {n : ℕ} (hn : 3 ≤ n)
    {X : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield}
    {Y Z : Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield}
    (hX : ∀ I J, I.Nonempty → I ⊂ Finset.univ → J.Nonempty → J ⊂ Finset.univ →
      X I J ∈ boolStratum n I J)
    (hY : ∀ I, I.Nonempty → I ⊂ Finset.univ → I.card ≤ n - 2 → Y I ∈ boolStratum n I ∅)
    (hZ : ∀ J, J.Nonempty → J ⊂ Finset.univ → J.card ≤ n - 2 → Z J ∈ boolStratum n ∅ J)
    {I : Finset (Fin n)} (hIne : I.Nonempty) (hI : I ⊂ Finset.univ)
    (hcond : I.card ≤ n - 2 ∨ I ≠ initFinset n) :
    ∃ c ∈ boolResolvingFinset n X Y Z,
      (c : Matrix (Fin n) (Fin n) BoolSemifield) ∈ boolStratum n I ∅ := by
  classical
  have h0s : (∅ : Finset (Fin n)) ⊂ Finset.univ := ssubset_univ_of_card_lt (by simp; omega)
  have hp : (I, ∅) ∈ validStratumPairs n :=
    mem_validStratumPairs_iff.mpr ⟨hI, h0s, by simpa using hIne⟩
  suffices ∃ C ∈ boolStratum n I ∅, C ∉ omittedRepSet n X Y Z by
    obtain ⟨C, hCT, hCR⟩ := this
    refine ⟨⟨C, mem_nonZeroZeroDivisors_of_mem_boolStratum hI h0s (by simpa using hIne) hCT⟩,
      mem_boolResolvingFinset_iff.mpr ?_, hCT⟩
    simp only [boolResolvingMatrices, Finset.mem_sdiff, Finset.mem_biUnion]
    exact ⟨⟨(I, ∅), by simpa [validStratumPairs] using hp, hCT⟩, hCR⟩
  by_cases hIc : I.card ≤ n - 2
  · have hpos : 0 < (boolStratum n I ∅ \ {Y I}).card := by
      have h2 := two_le_boolStratumCard_row hn hI hIc
      rw [boolStratumCard_def] at h2
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (hY I hIne hI hIc)),
        Finset.card_singleton]; omega
    obtain ⟨C, hCs⟩ := Finset.card_pos.mp hpos
    obtain ⟨hCT, hCY⟩ := Finset.mem_sdiff.mp hCs
    refine ⟨C, hCT, fun hR ↦ hCY (Finset.mem_singleton.mpr ?_)⟩
    rw [mem_omittedRepSet_of_mem_boolStratum hX hY hZ hp hCT] at hR
    have hninit : I ≠ initFinset n := fun h ↦ by
      have := card_initFinset (n := n) (by omega); rw [h] at hIc; omega
    simpa [hIne, Finset.nonempty_iff_ne_empty.mp hIne, hIc, hninit] using hR
  · have hninit : I ≠ initFinset n := hcond.resolve_left hIc
    refine ⟨defaultX n I ∅, defaultX_mem_boolStratum hI h0s, fun hR ↦ ?_⟩
    rw [mem_omittedRepSet_of_mem_boolStratum hX hY hZ hp (defaultX_mem_boolStratum hI h0s)] at hR
    simp [hIne, Finset.nonempty_iff_ne_empty.mp hIne, hIc, hninit] at hR

private lemma exists_mem_boolResolvingFinset_col {n : ℕ} (hn : 3 ≤ n)
    {X : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield}
    {Y Z : Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield}
    (hX : ∀ I J, I.Nonempty → I ⊂ Finset.univ → J.Nonempty → J ⊂ Finset.univ →
      X I J ∈ boolStratum n I J)
    (hY : ∀ I, I.Nonempty → I ⊂ Finset.univ → I.card ≤ n - 2 → Y I ∈ boolStratum n I ∅)
    (hZ : ∀ J, J.Nonempty → J ⊂ Finset.univ → J.card ≤ n - 2 → Z J ∈ boolStratum n ∅ J)
    {J : Finset (Fin n)} (hJne : J.Nonempty) (hJ : J ⊂ Finset.univ)
    (hcond : J.card ≤ n - 2 ∨ J ≠ initFinset n) :
    ∃ c ∈ boolResolvingFinset n X Y Z,
      (c : Matrix (Fin n) (Fin n) BoolSemifield) ∈ boolStratum n ∅ J := by
  obtain ⟨c', hc'W, hc'T⟩ := exists_mem_boolResolvingFinset_row hn
    (fun I K hIn hIs hKn hKs ↦ transpose_mem_boolStratum_iff.mpr (hX K I hKn hKs hIn hIs))
    (fun I hIn hIs hIc ↦ transpose_mem_boolStratum_iff.mpr (hZ I hIn hIs hIc))
    (fun K hKn hKs hKc ↦ transpose_mem_boolStratum_iff.mpr (hY K hKn hKs hKc)) hJne hJ hcond
  refine ⟨transposeVertex c', ?_, transpose_mem_boolStratum_iff.mpr hc'T⟩
  rwa [← transpose_mem_boolResolvingFinset_iff hX hY hZ, transposeVertex_involutive]

private lemma exists_dist_ne_of_zeroRows_ne {n : ℕ} (hn : 3 ≤ n)
    {X : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield}
    {Y Z : Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield}
    (hX : ∀ I J, I.Nonempty → I ⊂ Finset.univ → J.Nonempty → J ⊂ Finset.univ →
      X I J ∈ boolStratum n I J)
    (hY : ∀ I, I.Nonempty → I ⊂ Finset.univ → I.card ≤ n - 2 → Y I ∈ boolStratum n I ∅)
    (hZ : ∀ J, J.Nonempty → J ⊂ Finset.univ → J.card ≤ n - 2 → Z J ∈ boolStratum n ∅ J)
    {a b : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)}
    (haW : a ∉ boolResolvingFinset n X Y Z) (hbW : b ∉ boolResolvingFinset n X Y Z)
    (hzr : zeroRows a.1 ≠ zeroRows b.1) :
    ∃ c ∈ boolResolvingFinset n X Y Z,
      (zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).dist a c ≠
        (zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).dist b c := by
  classical
  let G := zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)
  let W := boolResolvingFinset n X Y Z
  let last : Fin n := ⟨n - 1, by omega⟩
  have hsub_case : ∀ {u v : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)},
      u ∉ W → v ∉ W → ¬ zeroRows u.1 ⊆ zeroRows v.1 →
      (2 ≤ (zeroRows u.1).card ∨ zeroRows u.1 ≠ {last}) →
      ∃ c ∈ W, G.dist u c ≠ G.dist v c := fun {u v} huW hvW hnsub hcond ↦ by
    have hIUs : zeroRows u.1 ⊂ Finset.univ := zeroRows_ssubset_univ_iff.mpr (coe_ne_zero u)
    have hIUne : (zeroRows u.1).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦
      hnsub (by rw [h0]; exact Finset.empty_subset _)
    have hJCne : (Finset.univ \ zeroRows u.1).Nonempty := Finset.sdiff_nonempty.mpr hIUs.not_subset
    have hJCs : Finset.univ \ zeroRows u.1 ⊂ Finset.univ := by
      obtain ⟨x, hx⟩ := hIUne
      exact (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
        ⟨x, Finset.mem_univ x, by simp [hx]⟩
    have hJCcond : (Finset.univ \ zeroRows u.1).card ≤ n - 2 ∨
        Finset.univ \ zeroRows u.1 ≠ initFinset n := by
      rcases hcond with h2 | hnl
      · refine Or.inl ?_
        rw [Finset.card_sdiff_of_subset hIUs.subset, Finset.card_univ, Fintype.card_fin]; omega
      · refine Or.inr fun hJCi ↦ hnl ?_
        have hs : Finset.univ \ (Finset.univ \ zeroRows u.1) = zeroRows u.1 :=
          Finset.sdiff_sdiff_eq_self hIUs.subset
        rw [hJCi, initFinset_eq_erase (by omega)] at hs
        ext x; rw [← hs]; simp [last]
    obtain ⟨c, hcW, hcT⟩ := exists_mem_boolResolvingFinset_col hn hX hY hZ hJCne hJCs hJCcond
    obtain ⟨hrc, hcc⟩ := mem_boolStratum_iff.mp hcT
    have hcu_m : c.1 * u.1 = 0 := (matrix_mul_eq_zero_iff c.1 u.1).mpr
      (by rw [hcc, Finset.sdiff_sdiff_eq_self hIUs.subset])
    have hadj_u : G.Adj u c := ⟨fun h ↦ huW (h ▸ hcW), Or.inr hcu_m⟩
    have hnadj_v : ¬ G.Adj v c := by
      rintro ⟨_, hvc_m | hcv_m⟩
      · have hs := (matrix_mul_eq_zero_iff v.1 c.1).mp hvc_m
        rw [hrc, Finset.subset_empty, Finset.sdiff_eq_empty_iff_subset] at hs
        exact coe_ne_zero v (zeroCols_eq_univ_iff.mp ((Finset.subset_univ _).antisymm hs))
      · have hs := (matrix_mul_eq_zero_iff c.1 v.1).mp hcv_m
        rw [hcc, Finset.sdiff_sdiff_eq_self hIUs.subset] at hs; exact hnsub hs
    refine ⟨c, hcW, fun heq ↦ hnadj_v (SimpleGraph.dist_eq_one_iff_adj.mp ?_)⟩
    exact heq.symm.trans (SimpleGraph.dist_eq_one_iff_adj.mpr hadj_u)
  have hempty_case : ∀ {u v : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)},
      u ∉ W → v ∉ W → (zeroRows u.1).Nonempty → zeroRows v.1 = ∅ →
      ∃ c ∈ W, G.dist u c ≠ G.dist v c := fun {u v} _ _ hIUne hIV0 ↦ by
    have hJVs : zeroCols v.1 ⊂ Finset.univ := zeroCols_ssubset_univ_iff.mpr (coe_ne_zero v)
    obtain ⟨k, _, hk⟩ := Finset.exists_of_ssubset hJVs
    have hk_s : ({k} : Finset (Fin n)) ⊂ Finset.univ := ssubset_univ_of_card_lt (by simp; omega)
    obtain ⟨c, hcW, hcT⟩ := exists_mem_boolResolvingFinset_col hn hX hY hZ
      (Finset.singleton_nonempty k) hk_s (Or.inl (by simp; omega))
    have hd3 : G.dist v c = 3 := dist_eq_three_of_disjoint_boolStratum
      (Or.inr ⟨zeroCols v.1, {k}, mem_boolStratum_iff.mpr ⟨hIV0, rfl⟩, hcT, hJVs, hk_s,
        Finset.disjoint_singleton_right.mpr hk⟩)
    obtain ⟨l, hl⟩ := hIUne; obtain ⟨_, hcc⟩ := mem_boolStratum_iff.mp hcT
    have hce := (mul_stdMatrix_eq_zero_iff c.1 k l).mpr (by simp [hcc])
    have heu := (stdMatrix_mul_eq_zero_iff k l u.1).mpr hl
    let e : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield) :=
      ⟨stdMatrix BoolSemifield k l,
        mk_mem_nonZeroZeroDivisors (stdMatrix_ne_zero k l) (coe_ne_zero c) (Or.inr hce)⟩
    have hle2 : G.dist u c ≤ 2 := ENat.toNat_le_of_le_natCast ((SimpleGraph.edist_triangle).trans
      ((add_le_add (edist_le_one_of_mul_eq_zero u e (Or.inr heu))
        (edist_le_one_of_mul_eq_zero e c (Or.inr hce))).trans_eq one_add_one_eq_two))
    exact ⟨c, hcW, by omega⟩
  have hwlog : ∀ {u v : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)},
      u ∉ W → v ∉ W → zeroRows u.1 ≠ zeroRows v.1 →
      (zeroRows v.1).card ≤ (zeroRows u.1).card →
      ∃ c ∈ W, G.dist u c ≠ G.dist v c := fun {u v} huW hvW hne hle ↦ by
    have hnsub : ¬ zeroRows u.1 ⊆ zeroRows v.1 := fun hs ↦
      hne (Finset.eq_of_subset_of_card_le hs hle)
    have hIUne : (zeroRows u.1).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦
      hnsub (by rw [h0]; exact Finset.empty_subset _)
    by_cases hcond : 2 ≤ (zeroRows u.1).card ∨ zeroRows u.1 ≠ {last}
    · exact hsub_case huW hvW hnsub hcond
    · push Not at hcond
      by_cases hIV0 : zeroRows v.1 = ∅
      · exact hempty_case huW hvW hIUne hIV0
      · have hIV1 : (zeroRows v.1).card = 1 := by
          have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hIV0); omega
        have hnVU : ¬ zeroRows v.1 ⊆ zeroRows u.1 := fun hs ↦
          hne (Finset.eq_of_subset_of_card_le hs (by omega)).symm
        obtain ⟨c, hcW, hne_d⟩ := hsub_case hvW huW hnVU
          (Or.inr fun hvL ↦ hne (hcond.2.trans hvL.symm))
        exact ⟨c, hcW, hne_d.symm⟩
  rcases le_total (zeroRows b.1).card (zeroRows a.1).card with hle | hle
  · exact hwlog haW hbW hzr hle
  · obtain ⟨c, hcW, hne_d⟩ := hwlog hbW haW hzr.symm hle
    exact ⟨c, hcW, hne_d.symm⟩

/-- For `3 ≤ n` and any valid choice of representatives `X`, `Y`, `Z`, the vertex set
`boolResolvingFinset n X Y Z` is a metric generator (resolving set) of $\Gamma(M_n(\mathbb{B}))$. -/
theorem isMetricGenerator_boolResolvingFinset {n : ℕ} (hn : 3 ≤ n)
    {X : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield}
    {Y Z : Finset (Fin n) → Matrix (Fin n) (Fin n) BoolSemifield}
    (hX : ∀ I J, I.Nonempty → I ⊂ Finset.univ → J.Nonempty → J ⊂ Finset.univ →
      X I J ∈ boolStratum n I J)
    (hY : ∀ I, I.Nonempty → I ⊂ Finset.univ → I.card ≤ n - 2 → Y I ∈ boolStratum n I ∅)
    (hZ : ∀ J, J.Nonempty → J ⊂ Finset.univ → J.card ≤ n - 2 → Z J ∈ boolStratum n ∅ J) :
    (zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).IsMetricGenerator
      (boolResolvingFinset n X Y Z :
        Set (nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield))) := by
  classical
  let G := zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)
  let W := boolResolvingFinset n X Y Z
  have hconn := connected_zeroDivisorGraph_matrix (S := BoolSemifield) (by omega : 2 ≤ n)
  rw [hconn.isMetricGenerator_iff_dist]
  intro a b hab
  by_cases haW : a ∈ W
  · refine ⟨a, haW, ?_⟩
    rw [SimpleGraph.dist_self]
    exact fun h0 ↦ hab ((hconn a b).dist_eq_zero_iff.mp h0.symm)
  · by_cases hbW : b ∈ W
    · refine ⟨b, hbW, ?_⟩
      rw [SimpleGraph.dist_self]
      exact fun h0 ↦ hab ((hconn b a).dist_eq_zero_iff.mp h0).symm
    · by_cases hzr : zeroRows a.1 ≠ zeroRows b.1
      · obtain ⟨c, hcW, hd⟩ := exists_dist_ne_of_zeroRows_ne hn hX hY hZ haW hbW hzr
        exact ⟨c, hcW, by simpa [SimpleGraph.dist_comm] using hd⟩
      · push Not at hzr
        have hzc : zeroCols a.1 ≠ zeroCols b.1 := fun hzc_eq ↦ by
          have hp := zeroRows_zeroCols_mem_validStratumPairs a
          have haS : a ∈ boolStratumVertices n (zeroRows a.1) (zeroCols a.1) \ W :=
            Finset.mem_sdiff.mpr ⟨mem_boolStratumVertices_iff.mpr
              (mem_boolStratum_iff.mpr ⟨rfl, rfl⟩), haW⟩
          have hbS : b ∈ boolStratumVertices n (zeroRows a.1) (zeroCols a.1) \ W :=
            Finset.mem_sdiff.mpr ⟨mem_boolStratumVertices_iff.mpr
              (mem_boolStratum_iff.mpr ⟨hzr.symm, hzc_eq.symm⟩), hbW⟩
          exact hab (Finset.card_le_one.mp
            (card_sdiff_boolResolvingFinset_le_one (by omega) hX hY hZ hp) a haS b hbS)
        have haW' : transposeVertex a ∉ boolResolvingFinset n (fun I J ↦ (X J I).transpose)
            (fun I ↦ (Z I).transpose) (fun J ↦ (Y J).transpose) :=
          mt (transpose_mem_boolResolvingFinset_iff hX hY hZ).mp haW
        have hbW' : transposeVertex b ∉ boolResolvingFinset n (fun I J ↦ (X J I).transpose)
            (fun I ↦ (Z I).transpose) (fun J ↦ (Y J).transpose) :=
          mt (transpose_mem_boolResolvingFinset_iff hX hY hZ).mp hbW
        have hzr' : zeroRows (transposeVertex a : Matrix (Fin n) (Fin n) BoolSemifield) ≠
            zeroRows (transposeVertex b : Matrix (Fin n) (Fin n) BoolSemifield) := by
          simpa [coe_transposeVertex, zeroRows_transpose] using hzc
        obtain ⟨c', hc'W, hd'⟩ := exists_dist_ne_of_zeroRows_ne hn
          (fun I J hIn hIs hJn hJs ↦ transpose_mem_boolStratum_iff.mpr (hX J I hJn hJs hIn hIs))
          (fun I hIn hIs hIc ↦ transpose_mem_boolStratum_iff.mpr (hZ I hIn hIs hIc))
          (fun J hJn hJs hJc ↦ transpose_mem_boolStratum_iff.mpr (hY J hJn hJs hJc))
          haW' hbW' hzr'
        have hcW : transposeVertex c' ∈ W := by
          rwa [← transpose_mem_boolResolvingFinset_iff hX hY hZ, transposeVertex_involutive]
        refine ⟨transposeVertex c', hcW, ?_⟩
        rw [SimpleGraph.dist_comm (u := transposeVertex c') (v := a),
          SimpleGraph.dist_comm (u := transposeVertex c') (v := b),
          ← dist_transposeVertex (by omega) a (transposeVertex c'),
          ← dist_transposeVertex (by omega) b (transposeVertex c'),
          transposeVertex_involutive]
        exact hd'

private noncomputable def rowHitFinset {n : ℕ}
    (W : Finset (nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield))) :
    Finset (Fin n) := by
  classical exact Finset.univ.filter fun r ↦ ∃ J : Finset (Fin n),
    J.card ≤ n - 2 ∧ boolStratumVertices n (Finset.univ.erase r) J ⊆ W

private noncomputable def colHitFinset {n : ℕ}
    (W : Finset (nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield))) :
    Finset (Fin n) := by
  classical exact Finset.univ.filter fun c ↦ ∃ I : Finset (Fin n),
    I.card ≤ n - 2 ∧ boolStratumVertices n I (Finset.univ.erase c) ⊆ W

private noncomputable def pairHitFinset {n : ℕ}
    (W : Finset (nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield))) :
    Finset (Fin n × Fin n) := by
  classical exact Finset.univ.filter fun q ↦
    boolStratumVertices n (Finset.univ.erase q.1) (Finset.univ.erase q.2) ⊆ W

private lemma erase_eq_erase_iff {n : ℕ} {a b : Fin n} :
    Finset.univ.erase a = Finset.univ.erase b ↔ a = b := by
  refine ⟨fun h ↦ by_contra fun hab ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
  rw [h] at hb; exact (Finset.mem_erase.mp hb).1 rfl

private lemma eq_erase_of_card_eq_sub_one {n : ℕ} {s : Finset (Fin n)} {x : Fin n}
    (hc : s.card = n - 1) (hx : x ∉ s) : s = Finset.univ.erase x := by
  refine Finset.eq_of_subset_of_card_le
    (fun y hy ↦ Finset.mem_erase.mpr ⟨fun hyx ↦ hx (hyx ▸ hy), Finset.mem_univ y⟩) ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin, hc]

private lemma erase_nonempty_of_three_le {n : ℕ} (hn : 3 ≤ n) (a : Fin n) :
    (Finset.univ.erase a).Nonempty := by
  by_cases ha0 : a.val = 0
  · exact ⟨⟨1, by omega⟩, by simp [Fin.ext_iff, ha0]⟩
  · exact ⟨⟨0, by omega⟩, by simp [Fin.ext_iff, Ne.symm ha0]⟩

private lemma row_pair_bound_of_isMetricGenerator {n : ℕ} (hn : 3 ≤ n)
    {W : Finset (nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield))}
    (hW : (zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).IsMetricGenerator
      (W : Set (nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)))) :
    (n - (rowHitFinset W).card) * (n - (rowHitFinset W).card - 1) ≤ (pairHitFinset W).card := by
  classical
  let G := zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)
  have hconn := connected_zeroDivisorGraph_matrix (S := BoolSemifield) (by omega : 2 ≤ n)
  have hkey : ∀ r j k : Fin n, j ≠ k → r ∉ rowHitFinset W →
      j ∈ rowHitFinset W ∨ k ∈ rowHitFinset W ∨
        (j, r) ∈ pairHitFinset W ∨ (k, r) ∈ pairHitFinset W := fun r j k hjk hrn ↦ by
    have her_s : ∀ a : Fin n, Finset.univ.erase a ⊂ Finset.univ := fun a ↦
      Finset.erase_ssubset (Finset.mem_univ a)
    have hmk_u : ∀ c : Fin n,
        ∃ u ∈ boolStratumVertices n (Finset.univ.erase r) {c}, u ∉ W := fun c ↦ by
      have hnsub : ¬ boolStratumVertices n (Finset.univ.erase r) {c} ⊆ W := fun hsub ↦
        hrn (by
          simp only [rowHitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨{c}, by simp; omega, hsub⟩)
      obtain ⟨u, hu⟩ := Finset.sdiff_nonempty.mpr hnsub
      exact ⟨u, (Finset.mem_sdiff.mp hu).1, (Finset.mem_sdiff.mp hu).2⟩
    obtain ⟨u, huV, huW⟩ := hmk_u j; obtain ⟨v, hvV, hvW⟩ := hmk_u k
    obtain ⟨hru, hcu⟩ := mem_boolStratum_iff.mp (mem_boolStratumVertices_iff.mp huV)
    obtain ⟨hrv, hcv⟩ := mem_boolStratum_iff.mp (mem_boolStratumVertices_iff.mp hvV)
    have huv : u ≠ v := fun h ↦ hjk (Finset.singleton_injective
      (hcu.symm.trans ((congrArg (zeroCols ∘ Subtype.val) h).trans hcv)))
    obtain ⟨w, hwW, hdw⟩ := ((hconn.isMetricGenerator_iff_dist _).mp hW) huv
    have hw_ne_u : w ≠ u := fun h ↦ huW (h ▸ hwW)
    have hw_ne_v : w ≠ v := fun h ↦ hvW (h ▸ hwW)
    have her_ne := erase_nonempty_of_three_le hn r
    have hdu2 : G.dist w u ≤ 2 := by
      rw [SimpleGraph.dist_comm]
      exact dist_le_two_of_mem_boolStratum_nonempty (mem_boolStratumVertices_iff.mp huV)
        her_ne (Finset.singleton_nonempty j)
    have hdv2 : G.dist w v ≤ 2 := by
      rw [SimpleGraph.dist_comm]
      exact dist_le_two_of_mem_boolStratum_nonempty (mem_boolStratumVertices_iff.mp hvV)
        her_ne (Finset.singleton_nonempty k)
    have hdu0 : G.dist w u ≠ 0 := by rwa [Ne, (hconn w u).dist_eq_zero_iff]
    have hdv0 : G.dist w v ≠ 0 := by rwa [Ne, (hconn w v).dist_eq_zero_iff]
    have hadj_iff : ∀ {z : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield)} {c : Fin n},
        z ≠ w → zeroRows z.1 = Finset.univ.erase r → zeroCols z.1 = {c} →
        (G.Adj w z ↔ zeroRows w.1 = Finset.univ.erase c ∨ r ∈ zeroCols w.1) :=
      fun {z c} hzw hrz hcz ↦ by
        rw [SimpleGraph.adj_comm, zeroDivisorGraph_adj]
        simp only [Ne, hzw, not_false_eq_true, true_and, matrix_mul_eq_zero_iff, hrz, hcz]
        have hs1 : Finset.univ \ {c} ⊆ zeroRows w.1 ↔ zeroRows w.1 = Finset.univ.erase c := by
          rw [← Finset.erase_eq]
          refine ⟨fun hs ↦ ?_, fun h ↦ h ▸ Finset.Subset.refl _⟩
          have hlt : (zeroRows w.1).card < n := by
            simpa [Finset.card_univ, Fintype.card_fin] using
              Finset.card_lt_card (zeroRows_ssubset_univ_iff.mpr (coe_ne_zero w))
          refine (Finset.eq_of_subset_of_card_le hs ?_).symm
          rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
          omega
        have hs2 : Finset.univ \ zeroCols w.1 ⊆ Finset.univ.erase r ↔ r ∈ zeroCols w.1 :=
          ⟨fun hs ↦ by_contra fun hrw ↦
            (Finset.mem_erase.mp (hs (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hrw⟩))).1 rfl,
           fun hrw x hx ↦ Finset.mem_erase.mpr
            ⟨fun hxr ↦ (Finset.mem_sdiff.mp hx).2 (hxr ▸ hrw), Finset.mem_univ x⟩⟩
        rw [hs1, hs2]
    have hdiff_adj : (G.Adj w u ∧ ¬ G.Adj w v) ∨ (G.Adj w v ∧ ¬ G.Adj w u) := by
      change G.dist w u ≠ G.dist w v at hdw
      by_cases h1 : G.dist w u = 1
      · exact Or.inl ⟨SimpleGraph.dist_eq_one_iff_adj.mp h1,
          fun hav ↦ hdw (h1.trans (SimpleGraph.dist_eq_one_iff_adj.mpr hav).symm)⟩
      · have h2 : G.dist w v = 1 := by omega
        exact Or.inr ⟨SimpleGraph.dist_eq_one_iff_adj.mp h2,
          fun hau ↦ hdw ((SimpleGraph.dist_eq_one_iff_adj.mpr hau).trans h2.symm)⟩
    have hex_m : ∃ m : Fin n, (m = j ∨ m = k) ∧ zeroRows w.1 = Finset.univ.erase m ∧
        r ∉ zeroCols w.1 := by
      rcases hdiff_adj with ⟨hau, hnav⟩ | ⟨hav, hnau⟩
      · rw [hadj_iff hw_ne_u.symm hru hcu] at hau; rw [hadj_iff hw_ne_v.symm hrv hcv] at hnav
        exact ⟨j, Or.inl rfl, hau.resolve_right fun hr ↦ hnav (Or.inr hr),
          fun hr ↦ hnav (Or.inr hr)⟩
      · rw [hadj_iff hw_ne_v.symm hrv hcv] at hav; rw [hadj_iff hw_ne_u.symm hru hcu] at hnau
        exact ⟨k, Or.inr rfl, hav.resolve_right fun hr ↦ hnau (Or.inr hr),
          fun hr ↦ hnau (Or.inr hr)⟩
    obtain ⟨m, hmk, hrw, hr_nzc⟩ := hex_m
    have hzw_s : zeroCols w.1 ⊂ Finset.univ := zeroCols_ssubset_univ_iff.mpr (coe_ne_zero w)
    have hc_er : (Finset.univ.erase m).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
    have ht1 := boolStratumCard_eq_one_of_card_eq_sub_one (her_s m) hzw_s (Or.inl hc_er)
    have hsubW : boolStratumVertices n (Finset.univ.erase m) (zeroCols w.1) ⊆ W := fun z hz ↦ by
      have hzw_eq : z = w := Subtype.ext (Finset.card_le_one.mp ht1.le z.1
        (mem_boolStratumVertices_iff.mp hz) w.1 (mem_boolStratum_iff.mpr ⟨hrw, rfl⟩))
      exact hzw_eq ▸ hwW
    have hc_lt : (zeroCols w.1).card < n := by
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hzw_s
    by_cases hzc_le : (zeroCols w.1).card ≤ n - 2
    · have hm_row : m ∈ rowHitFinset W := by
        simp only [rowHitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨zeroCols w.1, hzc_le, hsubW⟩
      rcases hmk with rfl | rfl
      · exact Or.inl hm_row
      · exact Or.inr (Or.inl hm_row)
    · have hc_eq : (zeroCols w.1).card = n - 1 := by omega
      have hzc_er : zeroCols w.1 = Finset.univ.erase r := eq_erase_of_card_eq_sub_one hc_eq hr_nzc
      have hm_pair : (m, r) ∈ pairHitFinset W := by
        simp only [pairHitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        rwa [← hzc_er]
      rcases hmk with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl hm_pair))
      · exact Or.inr (Or.inr (Or.inr hm_pair))
  let Ac := Finset.univ \ rowHitFinset W
  have hAc_card : Ac.card = n - (rowHitFinset W).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hrow_sum : ∀ r ∈ Ac, Ac.card - 1 ≤ (Ac.filter fun j ↦ (j, r) ∈ pairHitFinset W).card :=
    fun r hr ↦ by
      have hrn : r ∉ rowHitFinset W := (Finset.mem_sdiff.mp hr).2
      have hle1 : (Ac.filter fun j ↦ (j, r) ∉ pairHitFinset W).card ≤ 1 :=
        Finset.card_le_one.mpr fun j hj k hk ↦ by_contra fun hjk ↦ by
          obtain ⟨hjA, hjp⟩ := Finset.mem_filter.mp hj
          obtain ⟨hkA, hkp⟩ := Finset.mem_filter.mp hk
          rcases hkey r j k hjk hrn with hjr | hkr | hpj | hpk
          · exact (Finset.mem_sdiff.mp hjA).2 hjr
          · exact (Finset.mem_sdiff.mp hkA).2 hkr
          · exact hjp hpj
          · exact hkp hpk
      have hadd := Finset.card_filter_add_card_filter_not
        (fun j ↦ (j, r) ∈ pairHitFinset W) (s := Ac)
      omega
  have hsum_le : ∑ r ∈ Ac, (Ac.filter fun j ↦ (j, r) ∈ pairHitFinset W).card ≤
      (pairHitFinset W).card := by
    let fib : Fin n → Finset (Fin n × Fin n) := fun r ↦
      (Ac.filter fun j ↦ (j, r) ∈ pairHitFinset W).image fun j ↦ (j, r)
    have hdisj : (Ac : Set (Fin n)).PairwiseDisjoint fib :=
      fun r₁ _ r₂ _ hne ↦ Finset.disjoint_left.mpr fun q h1 h2 ↦ by
        obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (Prod.mk.inj heq).2.symm
    have hfib_card : ∀ r ∈ Ac, (Ac.filter fun j ↦ (j, r) ∈ pairHitFinset W).card = (fib r).card :=
      fun r _ ↦ (Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1).symm
    rw [Finset.sum_congr rfl hfib_card, ← Finset.card_biUnion hdisj]
    refine Finset.card_le_card fun q hq ↦ ?_
    obtain ⟨r, _, hqf⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hqf
    exact (Finset.mem_filter.mp hj).2
  calc
    (n - (rowHitFinset W).card) * (n - (rowHitFinset W).card - 1)
      = ∑ _r ∈ Ac, (Ac.card - 1) := by rw [Finset.sum_const, smul_eq_mul, hAc_card]
    _ ≤ ∑ r ∈ Ac, (Ac.filter fun j ↦ (j, r) ∈ pairHitFinset W).card :=
        Finset.sum_le_sum hrow_sum
    _ ≤ (pairHitFinset W).card := hsum_le

/-- Exact metric dimension of the zero-divisor graph $\Gamma(M_n(\mathbb{B}))$ for every $n \ge 2$
(with the corrected summation index condition `p.1 + p.2 ≠ 0`, i.e., $i + j \neq 0$):
$$\mathrm{dim}_M(\Gamma(M_n(\mathbb{B}))) = 2(n - 1) +
\sum_{\substack{0 \le i, j \le n - 2 \\ i + j \neq 0}}
\binom{n}{i}\binom{n}{j}(t_{i, j} - 1).$$ -/
theorem metricDim_zeroDivisorGraph_boolMatrix {n : ℕ} (hn : 2 ≤ n) :
    ((zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).metricDim : ℤ) =
      2 * ((n : ℤ) - 1) +
        ∑ p ∈ ((Finset.range (n - 1) ×ˢ Finset.range (n - 1)).filter fun p ↦ p.1 + p.2 ≠ 0),
          (n.choose p.1 : ℤ) * (n.choose p.2 : ℤ) *
            ((∑ k ∈ Finset.range (n - p.2 + 1),
                (-1 : ℤ) ^ k * ((n - p.2).choose k : ℤ) *
                  ((2 : ℤ) ^ (n - p.2 - k) - 1) ^ (n - p.1)) - 1) := by
  classical
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [metricDim_zeroDivisorGraph_boolMatrix_two]
    have hemp : ((Finset.range (2 - 1) ×ˢ Finset.range (2 - 1)).filter
        fun p ↦ p.1 + p.2 ≠ 0) = ∅ := by decide
    rw [hemp, Finset.sum_empty]; norm_num
  · change ((zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).metricDim : ℤ) =
      2 * ((n : ℤ) - 1) + twinDoubleSum n
    have hX : ∀ I J : Finset (Fin n), I.Nonempty → I ⊂ Finset.univ →
        J.Nonempty → J ⊂ Finset.univ → defaultX n I J ∈ boolStratum n I J :=
      fun _ _ _ hI _ hJ ↦ defaultX_mem_boolStratum hI hJ
    have hY : ∀ I : Finset (Fin n), I.Nonempty → I ⊂ Finset.univ → I.card ≤ n - 2 →
        defaultY n I ∈ boolStratum n I ∅ := fun _ hIn hI _ ↦ defaultY_mem_boolStratum hIn hI
    have hZ : ∀ J : Finset (Fin n), J.Nonempty → J ⊂ Finset.univ → J.card ≤ n - 2 →
        defaultZ n J ∈ boolStratum n ∅ J := fun _ hJn hJ _ ↦ defaultZ_mem_boolStratum hJn hJ
    apply le_antisymm
    · have hgen := isMetricGenerator_boolResolvingFinset hn3 hX hY hZ
      have hle_nat := SimpleGraph.metricDim_le_of_isMetricGenerator hgen
      have hle_int : ((zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).metricDim : ℤ) ≤
          ((boolResolvingFinset n (defaultX n) (defaultY n) (defaultZ n)).card : ℤ) :=
        Nat.cast_le.mpr hle_nat
      exact hle_int.trans_eq (card_boolResolvingFinset_int hn hX hY hZ)
    · obtain ⟨W, hWcard, hW⟩ :=
        (zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).exists_finset_card_eq_metricDim
      rw [← hWcard, card_finset_int_of_sdiff_le_one hn fun p _ ↦
        card_sdiff_le_one_of_pairwise_isTwin
          (pairwise_isTwin_boolStratumVertices (I := p.1) (J := p.2)) hW]
      let K := (validStratumPairs n).filter fun p ↦ boolStratumVertices n p.1 p.2 ⊆ W
      suffices 2 * ((n : ℤ) - 1) ≤ (K.card : ℤ) by linarith
      have her_valid : ∀ a : Fin n, ∀ s : Finset (Fin n), s ⊂ Finset.univ →
          (Finset.univ.erase a, s) ∈ validStratumPairs n ∧
          (s, Finset.univ.erase a) ∈ validStratumPairs n := fun a s hs ↦ by
        have her_s : Finset.univ.erase a ⊂ Finset.univ := Finset.erase_ssubset (Finset.mem_univ a)
        have her_ne := erase_nonempty_of_three_le hn3 a
        exact ⟨mem_validStratumPairs_iff.mpr ⟨her_s, hs, her_ne.mono Finset.subset_union_left⟩,
          mem_validStratumPairs_iff.mpr ⟨hs, her_s, her_ne.mono Finset.subset_union_right⟩⟩
      let Kr := K.filter fun p ↦ p.1.card = n - 1 ∧ p.2.card ≤ n - 2
      let Kc := K.filter fun p ↦ p.1.card ≤ n - 2 ∧ p.2.card = n - 1
      let Kp := K.filter fun p ↦ p.1.card = n - 1 ∧ p.2.card = n - 1
      have hdisj_rc : Disjoint Kr Kc := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hdisj_rp : Disjoint (Kr ∪ Kc) Kp := Finset.disjoint_left.mpr fun p h12 h3 ↦ by
        have := (Finset.mem_filter.mp h3).2
        rcases Finset.mem_union.mp h12 with h1 | h2
        · have := (Finset.mem_filter.mp h1).2; omega
        · have := (Finset.mem_filter.mp h2).2; omega
      have hK_ge : Kr.card + Kc.card + Kp.card ≤ K.card := by
        rw [← Finset.card_union_of_disjoint hdisj_rc, ← Finset.card_union_of_disjoint hdisj_rp]
        exact Finset.card_le_card (Finset.union_subset
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (Finset.filter_subset _ _))
      have hKr_ge : (rowHitFinset W).card ≤ Kr.card := by
        have hsub : rowHitFinset W ⊆ Kr.biUnion fun p ↦ Finset.univ \ p.1 := fun r hr ↦ by
          simp only [rowHitFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          obtain ⟨J, hcJ, hsubJ⟩ := hr
          refine Finset.mem_biUnion.mpr ⟨(Finset.univ.erase r, J), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨(her_valid r J (ssubset_univ_of_card_lt (by omega))).1,
              hsubJ⟩, ?_, hcJ⟩, by simp⟩
          rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
        have h1 : ∀ p ∈ Kr, (Finset.univ \ p.1).card = 1 := fun p hp ↦ by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, (Finset.mem_filter.mp hp).2.1]; omega
        exact (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans_eq
          ((Finset.sum_congr rfl h1).trans (by simp)))
      have hKc_ge : (colHitFinset W).card ≤ Kc.card := by
        have hsub : colHitFinset W ⊆ Kc.biUnion fun p ↦ Finset.univ \ p.2 := fun c hc ↦ by
          simp only [colHitFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          obtain ⟨I, hcI, hsubI⟩ := hc
          refine Finset.mem_biUnion.mpr ⟨(I, Finset.univ.erase c), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨(her_valid c I (ssubset_univ_of_card_lt (by omega))).2,
              hsubI⟩, hcI, ?_⟩, by simp⟩
          rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
        have h1 : ∀ p ∈ Kc, (Finset.univ \ p.2).card = 1 := fun p hp ↦ by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, (Finset.mem_filter.mp hp).2.2]; omega
        exact (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans_eq
          ((Finset.sum_congr rfl h1).trans (by simp)))
      have hKp_ge : (pairHitFinset W).card ≤ Kp.card := by
        let f : Fin n × Fin n → Finset (Fin n) × Finset (Fin n) :=
          fun q ↦ (Finset.univ.erase q.1, Finset.univ.erase q.2)
        refine (Finset.card_image_of_injective _ fun q₁ q₂ heq ↦ Prod.ext
          (erase_eq_erase_iff.mp (Prod.mk.inj heq).1)
          (erase_eq_erase_iff.mp (Prod.mk.inj heq).2)).symm.trans_le
          (Finset.card_le_card fun p hp ↦ ?_)
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        simp only [pairHitFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨(her_valid q.1 _ (Finset.erase_ssubset (Finset.mem_univ q.2))).1, hq⟩, ?_, ?_⟩ <;>
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      let W' := W.image transposeVertex
      have hconn := connected_zeroDivisorGraph_matrix (S := BoolSemifield) hn
      have hW' : (zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).IsMetricGenerator
          (W' : Set (nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield))) := by
        rw [hconn.isMetricGenerator_iff_dist]; intro u v huv
        have huv' : transposeVertex u ≠ transposeVertex v := fun h ↦
          huv (by simpa using congrArg transposeVertex h)
        obtain ⟨w, hwW, hdw⟩ := ((hconn.isMetricGenerator_iff_dist _).mp hW) huv'
        refine ⟨transposeVertex w, Finset.mem_image.mpr ⟨w, hwW, rfl⟩, ?_⟩
        rw [← dist_transposeVertex hn (transposeVertex w) u,
          ← dist_transposeVertex hn (transposeVertex w) v, transposeVertex_involutive]; exact hdw
      have hrow_W' : rowHitFinset W' = colHitFinset W := by
        ext c; simp only [rowHitFinset, colHitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨J, hcJ, hsub⟩ ↦ ⟨J, hcJ, fun u hu ↦ ?_⟩,
          fun ⟨I, hcI, hsub⟩ ↦ ⟨I, hcI, fun u hu ↦ ?_⟩⟩
        · have hut : transposeVertex u ∈ boolStratumVertices n (Finset.univ.erase c) J :=
            mem_boolStratumVertices_iff.mpr
              (transpose_mem_boolStratum_iff.mpr (mem_boolStratumVertices_iff.mp hu))
          obtain ⟨w, hwW, hwu⟩ := Finset.mem_image.mp (hsub hut)
          have hwu_eq : w = u := by simpa using congrArg transposeVertex hwu
          exact hwu_eq ▸ hwW
        · have hut : transposeVertex u ∈ boolStratumVertices n I (Finset.univ.erase c) :=
            mem_boolStratumVertices_iff.mpr
              (transpose_mem_boolStratum_iff.mpr (mem_boolStratumVertices_iff.mp hu))
          exact Finset.mem_image.mpr ⟨transposeVertex u, hsub hut, transposeVertex_involutive u⟩
      have hpair_W' : (pairHitFinset W').card = (pairHitFinset W).card := by
        refine Finset.card_bij (fun q _ ↦ (q.2, q.1)) (fun q hq ↦ ?_)
          (fun q₁ _ q₂ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          fun q hq ↦ ⟨(q.2, q.1), ?_, rfl⟩
        · simp only [pairHitFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          intro u hu
          have hut : transposeVertex u ∈
              boolStratumVertices n (Finset.univ.erase q.1) (Finset.univ.erase q.2) :=
            mem_boolStratumVertices_iff.mpr
              (transpose_mem_boolStratum_iff.mpr (mem_boolStratumVertices_iff.mp hu))
          obtain ⟨w, hwW, hwu⟩ := Finset.mem_image.mp (hq hut)
          have hwu_eq : w = u := by simpa using congrArg transposeVertex hwu
          exact hwu_eq ▸ hwW
        · simp only [pairHitFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          intro u hu
          have hut : transposeVertex u ∈
              boolStratumVertices n (Finset.univ.erase q.1) (Finset.univ.erase q.2) :=
            mem_boolStratumVertices_iff.mpr
              (transpose_mem_boolStratum_iff.mpr (mem_boolStratumVertices_iff.mp hu))
          exact Finset.mem_image.mpr ⟨transposeVertex u, hq hut, transposeVertex_involutive u⟩
      have hbx := row_pair_bound_of_isMetricGenerator hn3 hW
      have hby := row_pair_bound_of_isMetricGenerator hn3 hW'
      rw [hrow_W', hpair_W'] at hby
      have hr_le : (rowHitFinset W).card ≤ n :=
        (Finset.card_le_card (Finset.subset_univ (rowHitFinset W))).trans_eq (by simp)
      have hc_le : (colHitFinset W).card ≤ n :=
        (Finset.card_le_card (Finset.subset_univ (colHitFinset W))).trans_eq (by simp)
      let x : ℤ := (n - (rowHitFinset W).card : ℕ)
      let y : ℤ := (n - (colHitFinset W).card : ℕ)
      let e : ℤ := (pairHitFinset W).card
      have hquad : ∀ z : ℕ, 2 * (z : ℤ) - 2 ≤ ((z * (z - 1) : ℕ) : ℤ) := fun z ↦ by
        rcases z with _ | _ | m
        · norm_num
        · norm_num
        · push_cast; nlinarith
      have hx_e : 2 * x - 2 ≤ e := (hquad _).trans (Nat.cast_le.mpr hbx)
      have hy_e : 2 * y - 2 ≤ e := (hquad _).trans (Nat.cast_le.mpr hby)
      have hxy : x + y ≤ e + 2 := by omega
      have hsumK_nat : (rowHitFinset W).card + (colHitFinset W).card + (pairHitFinset W).card ≤
          K.card := (Nat.add_le_add (Nat.add_le_add hKr_ge hKc_ge) hKp_ge).trans hK_ge
      have hsumK : ((rowHitFinset W).card : ℤ) + ((colHitFinset W).card : ℤ) +
          ((pairHitFinset W).card : ℤ) ≤ (K.card : ℤ) := by exact_mod_cast hsumK_nat
      have hdef_x : x = (n : ℤ) - (rowHitFinset W).card := Nat.cast_sub hr_le
      have hdef_y : y = (n : ℤ) - (colHitFinset W).card := Nat.cast_sub hc_le
      have he_def : ((pairHitFinset W).card : ℤ) = e := rfl
      linarith

/-- Inclusion-exclusion formula for the number of zero-divisors $|Z(M_n(\mathbb{B}))|$ (`1 ≤ n`):
$$|Z(M_n(\mathbb{B}))| = 2^{n^2} - \sum_{k=0}^{n} (-1)^k \binom{n}{k} (2^{n - k} - 1)^n.$$ -/
theorem card_zeroDivisorsFinset_boolMatrix_int {n : ℕ} (hn : 1 ≤ n) :
    ((zeroDivisorsFinset (Matrix (Fin n) (Fin n) BoolSemifield)).card : ℤ) =
      (2 : ℤ) ^ (n * n) -
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ k * (n.choose k : ℤ) * ((2 : ℤ) ^ (n - k) - 1) ^ n := by
  have hzd := card_zeroDivisorsFinset_matrix_add_noZeroRowCol (S := BoolSemifield) hn
  rw [BoolSemifield.card_eq_two] at hzd
  have hcast : ((zeroDivisorsFinset (Matrix (Fin n) (Fin n) BoolSemifield)).card : ℤ) +
      ((noZeroRowColFinset n n BoolSemifield).card : ℤ) = (2 : ℤ) ^ (n * n) := by
    exact_mod_cast hzd
  rw [card_noZeroRowColFinset_int, BoolSemifield.card_eq_two] at hcast
  push_cast at hcast; linarith

/-- Closed-form identity for $|Z(M_n(\mathbb{B}))| - \mathrm{dim}_M(\Gamma(M_n(\mathbb{B})))$ when
`2 ≤ n`:
$$|Z(M_n(\mathbb{B}))| - \mathrm{dim}_M(\Gamma(M_n(\mathbb{B}))) =
2^{2n} - 2^{n + 1} - 2n + 3.$$ -/
theorem card_zeroDivisorsFinset_boolMatrix_sub_metricDim {n : ℕ} (hn : 2 ≤ n) :
    ((zeroDivisorsFinset (Matrix (Fin n) (Fin n) BoolSemifield)).card : ℤ) -
        ((zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).metricDim : ℤ) =
      (2 : ℤ) ^ (2 * n) - (2 : ℤ) ^ (n + 1) - 2 * (n : ℤ) + 3 := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hzd_split : (zeroDivisorsFinset (Matrix (Fin n) (Fin n) BoolSemifield)).card =
      (Finset.univ : Finset (nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield))).card +
        1 := by
    rw [card_zeroDivisorsFinset_eq_card_nonZeroZeroDivisorsFinset_add_one,
      ← natCard_nonZeroZeroDivisors_eq_card_nonZeroZeroDivisorsFinset, Nat.card_eq_fintype_card,
      Finset.card_univ]
  have huniv_int := card_finset_int_of_sdiff_le_one hn
    (W := (Finset.univ : Finset (nonZeroZeroDivisors (Matrix (Fin n) (Fin n) BoolSemifield))))
    fun p _ ↦ by
      rw [Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _), Finset.card_empty]; omega
  have hfilt : ((validStratumPairs n).filter fun p ↦ boolStratumVertices n p.1 p.2 ⊆ Finset.univ) =
      validStratumPairs n := Finset.filter_eq_self.mpr fun _ _ ↦ Finset.subset_univ _
  rw [hfilt] at huniv_int
  have hvalid_card : (validStratumPairs n).card + 1 = (2 ^ n - 1) * (2 ^ n - 1) := by
    let P := (Finset.univ : Finset (Finset (Fin n))).erase Finset.univ
    have hP_card : P.card = 2 ^ n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
        Fintype.card_fin]
    have hins : insert (∅, ∅) (validStratumPairs n) = P ×ˢ P := by
      ext ⟨I, J⟩
      simp only [Finset.mem_insert, Prod.mk.injEq, mem_validStratumPairs_iff, P,
        Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true,
        ssubset_iff_subset_ne, Finset.subset_univ, true_and]
      have h0ne : (∅ : Finset (Fin n)) ≠ Finset.univ := fun h ↦ by
        have := congrArg Finset.card h; simp [Fintype.card_fin] at this; omega
      by_cases hIJ0 : I = ∅ ∧ J = ∅
      · rcases hIJ0 with ⟨rfl, rfl⟩; simp [h0ne]
      · refine ⟨fun h ↦ h.elim (fun h0 ↦ absurd h0 hIJ0) fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, h2, Finset.nonempty_iff_ne_empty.mpr ?_⟩⟩
        simpa [Finset.union_eq_empty] using hIJ0
    have hnmem : (∅, ∅) ∉ validStratumPairs n := fun h ↦ by
      have := (mem_validStratumPairs_iff.mp h).2.2; simp at this
    have hcard := congrArg Finset.card hins
    rw [Finset.card_insert_of_notMem hnmem, Finset.card_product, hP_card] at hcard; omega
  have hvc_int : ((validStratumPairs n).card : ℤ) + 1 =
      ((2 : ℤ) ^ n - 1) * ((2 : ℤ) ^ n - 1) := by
    have hcast := congrArg (Nat.cast (R := ℤ)) hvalid_card
    push_cast [Nat.one_le_pow n 2 (by decide)] at hcast; exact hcast
  have hmd_eq : ((zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).metricDim : ℤ) =
      2 * ((n : ℤ) - 1) + twinDoubleSum n := metricDim_zeroDivisorGraph_boolMatrix hn
  rw [hzd_split, Nat.cast_add, Nat.cast_one, huniv_int, add_assoc, hvc_int, hmd_eq,
    show 2 * n = n + n by ring, pow_add, pow_succ]
  ring

/-- Concrete evaluation at $n = 3$: $\mathrm{dim}_M(\Gamma(M_3(\mathbb{B}))) = 202$. -/
theorem metricDim_zeroDivisorGraph_boolMatrix_three :
    (zeroDivisorGraph (Matrix (Fin 3) (Fin 3) BoolSemifield)).metricDim = 202 := by
  have hz : ((zeroDivisorGraph (Matrix (Fin 3) (Fin 3) BoolSemifield)).metricDim : ℤ) = 202 := by
    rw [metricDim_zeroDivisorGraph_boolMatrix (by decide : 2 ≤ 3)]; decide
  exact_mod_cast hz

/-- Counterexample for the literal `p.1 * p.2 ≠ 0` (`ij ≠ 0`) summation condition at $n = 3$:
replacing `p.1 + p.2 ≠ 0` by `p.1 * p.2 ≠ 0` yields `58` instead of
$\mathrm{dim}_M(\Gamma(M_3(\mathbb{B}))) = 202$. -/
theorem literal_mul_ne_zero_formula_three_ne_metricDim :
    (2 * ((3 : ℤ) - 1) +
      ∑ p ∈ ((Finset.range (3 - 1) ×ˢ Finset.range (3 - 1)).filter fun p ↦ p.1 * p.2 ≠ 0),
        ((3 : ℕ).choose p.1 : ℤ) * ((3 : ℕ).choose p.2 : ℤ) *
          ((∑ k ∈ Finset.range (3 - p.2 + 1),
              (-1 : ℤ) ^ k * ((3 - p.2).choose k : ℤ) *
                ((2 : ℤ) ^ (3 - p.2 - k) - 1) ^ (3 - p.1)) - 1)) = 58 ∧
    (58 : ℤ) ≠ ((zeroDivisorGraph (Matrix (Fin 3) (Fin 3) BoolSemifield)).metricDim : ℤ) := by
  refine ⟨by decide, ?_⟩
  rw [metricDim_zeroDivisorGraph_boolMatrix_three]; decide

end ResolvingSetAndMetricDim

end Papers.arxiv_2111_07717
