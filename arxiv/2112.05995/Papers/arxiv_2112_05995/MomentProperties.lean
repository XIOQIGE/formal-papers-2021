module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Collins, Jianfeng Yao, Wangjun Yuan,
   "On spectral distribution of sample covariance matrices from large dimensional and large
   k-fold tensor products", arXiv:2112.05995, https://arxiv.org/abs/2112.05995, DOI:
   https://doi.org/10.1214/22-ejp825. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.PSeries
public import Papers.arxiv_2112_05995.Defs
public import Papers.arxiv_2112_05995.DeltaGraphs
public import Papers.arxiv_2112_05995.DeltaCounting
public import Papers.arxiv_2112_05995.SpectralTightness

import Mathlib.Tactic.FinCases

/-!
# Explicit Limiting Spectral Moments, Carleman Growth, and Marčenko--Pastur Identification

This module enumerates the canonical tree sequence sets $\mathcal{C}_{s,p}^{(1)}$ for
$p \in \{1, 2, 3, 4\}$, computes the first four limiting spectral moments $\gamma_1, \dots,
\gamma_4$ in closed form, proves the fourth-moment lower bound $m_4 \ge 1$, analyzes Carleman's
condition for the unit-weight limiting moment sequence in both regimes $m_4 > 1$ and $m_4 = 1$,
and identifies the $d = 0$ and $m_4 = 1$ unit-weight limiting moments with the moments of the
scaled Marčenko--Pastur distribution under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_05995.canonicalTreeSeqs_one`,
  `Papers.arxiv_2112_05995.canonicalTreeSeqs_one_one` --
  `Papers.arxiv_2112_05995.canonicalTreeSeqs_four_four`: explicit enumerations of
  $\mathcal{C}_{1,p}^{(1)}$ and $\mathcal{C}_{s,p}^{(1)}$ for $1 \le s \le p \le 4$.
* `Papers.arxiv_2112_05995.limitingSpectralMoment_one` --
  `Papers.arxiv_2112_05995.limitingSpectralMoment_const_one_four`,
  `Papers.arxiv_2112_05995.gamma1_const_one_eq_one_iff`: closed-form formulas for the first four
  limiting spectral moments and the unit-weight first-moment specialization.
* `Papers.arxiv_2112_05995.one_le_rawAbsMoment_four`,
  `Papers.arxiv_2112_05995.le_limitingSpectralMoment_const_one`,
  `Papers.arxiv_2112_05995.carlemanTerm`,
  `Papers.arxiv_2112_05995.summable_carlemanTerm_of_one_lt_m4`,
  `Papers.arxiv_2112_05995.not_summable_carlemanTerm_of_m4_eq_one`: fourth-moment bound and
  failure/satisfaction of Carleman's divergence condition.
* `Papers.arxiv_2112_05995.limitingSpectralMomentZero_const_one_eq_sum` and Marčenko--Pastur
  moment identities (`limitingSpectralMomentZero_const_one_eq_integral_pow_scaledMarchenkoPastur`,
  `limitingSpectralMoment_m4_one_const_one_eq_integral_pow_scaledMarchenkoPastur`).

## Source correspondence

* `LSD-1211.tex`, lines 171--179 (`arXiv:2112.05995`): `canonicalTreeSeqs_one_one` --
  `canonicalTreeSeqs_four_four`, `limitingSpectralMoment_one` --
  `limitingSpectralMoment_const_one_four`, `gamma1_const_one_eq_one_iff`.
* `LSD-1211.tex`, lines 182--185 (`arXiv:2112.05995`): `one_le_rawAbsMoment_four`,
  `le_limitingSpectralMoment_const_one`, `carlemanTerm`, `summable_carlemanTerm_of_one_lt_m4`,
  `not_summable_carlemanTerm_of_m4_eq_one`.
* `LSD-1211.tex`, lines 659--666 (`arXiv:2112.05995`):
  `limitingSpectralMomentZero_const_one_eq_sum`,
  `limitingSpectralMomentZero_const_one_eq_integral_pow_scaledMarchenkoPastur`,
  `limitingSpectralMoment_m4_one_const_one_eq_integral_pow_scaledMarchenkoPastur`.

## Formalization Notes

See `README.md#formalization-notes` for line 174 of `LSD-1211.tex` (`arXiv:2112.05995`),
where $\gamma_1$ is printed as $1$ rather than $c$ (addressed by
`limitingSpectralMoment_const_one_one` and `gamma1_const_one_eq_one_iff`), and for Remark 2.2
(lines 182--185), where failure of Carleman's condition requires $m_4 > 1$ (when $m_4 = 1$,
`not_summable_carlemanTerm_of_m4_eq_one` shows Carleman's condition holds).
-/

public section
noncomputable section

namespace Papers.arxiv_2112_05995

open MeasureTheory Finset BigOperators Filter
open scoped NNReal Topology

/-! ### Explicit enumerations of canonical tree sequences for small lengths -/

private lemma mem_canonicalTreeSeqs_of_le_three {s p : ℕ} (hp1 : 1 ≤ p) (hp3 : p ≤ 3)
    {α : Fin p → Fin s}
    (hsurj : ∀ t : Fin s, ∃ j : Fin p, α j = t)
    (h0 : (α ⟨0, hp1⟩).val = 0)
    (hstep : ∀ u : Fin p, 0 < u.val →
      (α u).val ≤ (Finset.univ.filter (· < u)).sup (fun j ↦ (α j).val) + 1) :
    α ∈ canonicalTreeSeqs s p := by
  rw [mem_canonicalTreeSeqs_iff_isNoncrossing hp1]
  refine ⟨mem_canonicalSeqs_iff.mpr ⟨hsurj, fun _ ↦ h0, hstep⟩, ?_⟩
  exact Finpartition.isNoncrossing_iff_part.mpr fun a _ b _ c _ d _ hab hbc hcd ↦ by
    have : a.val < b.val := hab
    have : b.val < c.val := hbc
    have : c.val < d.val := hcd
    omega

private lemma mem_canonicalTreeSeqs_four {s : ℕ} {α : Fin 4 → Fin s}
    (hsurj : ∀ t : Fin s, ∃ j : Fin 4, α j = t)
    (h0 : (α 0).val = 0)
    (hstep : ∀ u : Fin 4, 0 < u.val →
      (α u).val ≤ (Finset.univ.filter (· < u)).sup (fun j ↦ (α j).val) + 1)
    (hnc : α 0 = α 2 → α 1 = α 3 → α 0 = α 1) :
    α ∈ canonicalTreeSeqs s 4 := by
  rw [mem_canonicalTreeSeqs_iff_isNoncrossing (by omega)]
  refine ⟨mem_canonicalSeqs_iff.mpr ⟨hsurj, fun _ ↦ h0, hstep⟩, ?_⟩
  exact Finpartition.isNoncrossing_iff_part.mpr fun a _ b _ c hc d hd hab hbc hcd ↦ by
    have ha : a = 0 := Fin.ext (by
      have : a.val < b.val := hab; have : b.val < c.val := hbc; have : c.val < d.val := hcd; omega)
    have hb : b = 1 := Fin.ext (by
      have : a.val < b.val := hab; have : b.val < c.val := hbc; have : c.val < d.val := hcd; omega)
    have hc' : c = 2 := Fin.ext (by
      have : a.val < b.val := hab; have : b.val < c.val := hbc; have : c.val < d.val := hcd; omega)
    have hd' : d = 3 := Fin.ext (by
      have : a.val < b.val := hab; have : b.val < c.val := hbc; have : c.val < d.val := hcd; omega)
    subst ha hb hc' hd'
    rw [mem_part_kerPartition_iff] at hc hd
    have h01 : α 0 = α 1 := hnc hc hd
    ext v
    simp [mem_part_kerPartition_iff, h01]

private lemma eq_canonicalTreeSeqs_of_subset_card {s p : ℕ} (hp : 1 ≤ p) (hs : 1 ≤ s)
    (S : Finset (Fin p → Fin s)) (hsub : S ⊆ canonicalTreeSeqs s p)
    (hcard : p.choose (s - 1) * p.choose s / p ≤ S.card) :
    canonicalTreeSeqs s p = S :=
  (Finset.eq_of_subset_of_card_le hsub (by rw [card_canonicalTreeSeqs hp hs]; exact hcard)).symm

/-- For every `1 ≤ p`, the unique canonical tree `1`-sequence of length `p` is the constant zero
sequence. -/
theorem canonicalTreeSeqs_one {p : ℕ} (hp : 1 ≤ p) :
    canonicalTreeSeqs 1 p = {fun _ ↦ 0} := by
  refine eq_canonicalTreeSeqs_of_subset_card hp (by omega) {fun _ ↦ 0} ?_ ?_
  · rw [Finset.singleton_subset_iff, mem_canonicalTreeSeqs_iff_isNoncrossing hp]
    refine ⟨mem_canonicalSeqs_iff.mpr ⟨fun t ↦ ⟨⟨0, hp⟩, Subsingleton.elim _ _⟩,
      fun _ ↦ rfl, fun _ _ ↦ Nat.zero_le _⟩, ?_⟩
    exact Finpartition.isNoncrossing_iff_part.mpr fun a _ b _ _ _ _ _ _ _ _ ↦ by
      ext v; simp [mem_part_kerPartition_iff]
  · simp [Nat.div_self hp]

/-- Explicit enumeration of canonical tree `1`-sequences of length `1`. -/
theorem canonicalTreeSeqs_one_one : canonicalTreeSeqs 1 1 = {![0]} := by
  rw [canonicalTreeSeqs_one (by omega)]
  congr 1; funext i; fin_cases i; rfl

/-- Explicit enumeration of canonical tree `1`-sequences of length `2`. -/
theorem canonicalTreeSeqs_one_two : canonicalTreeSeqs 1 2 = {![0, 0]} := by
  rw [canonicalTreeSeqs_one (by omega)]
  congr 1; funext i; fin_cases i <;> rfl

/-- Explicit enumeration of canonical tree `2`-sequences of length `2`. -/
theorem canonicalTreeSeqs_two_two : canonicalTreeSeqs 2 2 = {![0, 1]} := by
  refine eq_canonicalTreeSeqs_of_subset_card (by omega) (by omega) {![0, 1]} ?_ (by decide)
  rw [Finset.singleton_subset_iff]
  exact mem_canonicalTreeSeqs_of_le_three (by omega) (by omega) (by decide) rfl (by decide)

/-- Explicit enumeration of canonical tree `1`-sequences of length `3`. -/
theorem canonicalTreeSeqs_one_three : canonicalTreeSeqs 1 3 = {![0, 0, 0]} := by
  rw [canonicalTreeSeqs_one (by omega)]
  congr 1; funext i; fin_cases i <;> rfl

/-- Explicit enumeration of canonical tree `2`-sequences of length `3`. -/
theorem canonicalTreeSeqs_two_three :
    canonicalTreeSeqs 2 3 = {![0, 0, 1], ![0, 1, 0], ![0, 1, 1]} := by
  refine eq_canonicalTreeSeqs_of_subset_card (by omega) (by omega)
    {![0, 0, 1], ![0, 1, 0], ![0, 1, 1]} ?_ (by decide)
  intro α hα
  simp only [Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl | rfl <;>
    exact mem_canonicalTreeSeqs_of_le_three (by omega) (by omega) (by decide) rfl (by decide)

/-- Explicit enumeration of canonical tree `3`-sequences of length `3`. -/
theorem canonicalTreeSeqs_three_three : canonicalTreeSeqs 3 3 = {![0, 1, 2]} := by
  refine eq_canonicalTreeSeqs_of_subset_card (by omega) (by omega) {![0, 1, 2]} ?_ (by decide)
  rw [Finset.singleton_subset_iff]
  exact mem_canonicalTreeSeqs_of_le_three (by omega) (by omega) (by decide) rfl (by decide)

/-- Explicit enumeration of canonical tree `1`-sequences of length `4`. -/
theorem canonicalTreeSeqs_one_four : canonicalTreeSeqs 1 4 = {![0, 0, 0, 0]} := by
  rw [canonicalTreeSeqs_one (by omega)]
  congr 1; funext i; fin_cases i <;> rfl

/-- Explicit enumeration of canonical tree `2`-sequences of length `4`. -/
theorem canonicalTreeSeqs_two_four :
    canonicalTreeSeqs 2 4 =
      {![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0],
        ![0, 1, 1, 1], ![0, 0, 1, 1], ![0, 1, 1, 0]} := by
  refine eq_canonicalTreeSeqs_of_subset_card (by omega) (by omega)
    {![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0],
      ![0, 1, 1, 1], ![0, 0, 1, 1], ![0, 1, 1, 0]} ?_ (by decide)
  intro α hα
  simp only [Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact mem_canonicalTreeSeqs_four (by decide) rfl (by decide) (by decide)

/-- Explicit enumeration of canonical tree `3`-sequences of length `4`. -/
theorem canonicalTreeSeqs_three_four :
    canonicalTreeSeqs 3 4 =
      {![0, 0, 1, 2], ![0, 1, 0, 2], ![0, 1, 1, 2],
        ![0, 1, 2, 0], ![0, 1, 2, 1], ![0, 1, 2, 2]} := by
  refine eq_canonicalTreeSeqs_of_subset_card (by omega) (by omega)
    {![0, 0, 1, 2], ![0, 1, 0, 2], ![0, 1, 1, 2],
      ![0, 1, 2, 0], ![0, 1, 2, 1], ![0, 1, 2, 2]} ?_ (by decide)
  intro α hα
  simp only [Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact mem_canonicalTreeSeqs_four (by decide) rfl (by decide) (by decide)

/-- Explicit enumeration of canonical tree `4`-sequences of length `4`. -/
theorem canonicalTreeSeqs_four_four : canonicalTreeSeqs 4 4 = {![0, 1, 2, 3]} := by
  refine eq_canonicalTreeSeqs_of_subset_card (by omega) (by omega) {![0, 1, 2, 3]} ?_ (by decide)
  rw [Finset.singleton_subset_iff]
  exact mem_canonicalTreeSeqs_four (by decide) rfl (by decide) (by decide)

/-! ### Closed-form expressions for the first four limiting spectral moments -/

private lemma exp_mul_nat (x : ℝ) (n : ℕ) :
    Real.exp (x * (n : ℝ)) = (Real.exp x) ^ n := by
  rw [mul_comm, Real.exp_nat_mul]

/-- Closed-form expression for the first limiting spectral moment. -/
theorem limitingSpectralMoment_one (c d m₄ : ℝ) (m_τ : ℕ → ℝ) :
    limitingSpectralMoment c d m₄ m_τ 1 = c * m_τ 1 := by
  rw [limitingSpectralMoment_def, show Finset.Icc 1 1 = {1} from by decide, Finset.sum_singleton,
    canonicalTreeSeqs_one_one, Finset.sum_singleton, Fin.prod_univ_one, Fin.sum_univ_one]
  have hdeg : seqDeg (![0] : Fin 1 → Fin 1) 0 = 1 := by rw [seqDeg_def]; decide
  rw [hdeg]
  norm_num

/-- Unit-weight specialization of the first limiting spectral moment. -/
theorem limitingSpectralMoment_const_one_one (c d m₄ : ℝ) :
    limitingSpectralMoment c d m₄ (fun _ ↦ 1) 1 = c := by
  rw [limitingSpectralMoment_one, mul_one]

/-- The unit-weight first limiting spectral moment equals `1` if and only if `c = 1`. -/
theorem gamma1_const_one_eq_one_iff (c d m₄ : ℝ) :
    limitingSpectralMoment c d m₄ (fun _ ↦ 1) 1 = 1 ↔ c = 1 := by
  rw [limitingSpectralMoment_const_one_one]

/-- Closed-form expression for the second limiting spectral moment. -/
theorem limitingSpectralMoment_two (c d m₄ : ℝ) (m_τ : ℕ → ℝ) :
    limitingSpectralMoment c d m₄ m_τ 2 =
      c * m_τ 2 * Real.exp (d * (m₄ - 1)) + c ^ 2 * m_τ 1 ^ 2 := by
  rw [limitingSpectralMoment_def, show Finset.Icc 1 2 = {1, 2} from by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), canonicalTreeSeqs_one_two,
    canonicalTreeSeqs_two_two, Finset.sum_singleton, Finset.sum_singleton,
    Fin.prod_univ_one, Fin.sum_univ_one, Fin.prod_univ_two, Fin.sum_univ_two]
  have h1 : seqDeg (![0, 0] : Fin 2 → Fin 1) 0 = 2 := by rw [seqDeg_def]; decide
  have h20 : seqDeg (![0, 1] : Fin 2 → Fin 2) 0 = 1 := by rw [seqDeg_def]; decide
  have h21 : seqDeg (![0, 1] : Fin 2 → Fin 2) 1 = 1 := by rw [seqDeg_def]; decide
  rw [h1, h20, h21]
  norm_num
  ring

/-- Unit-weight specialization of the second limiting spectral moment. -/
theorem limitingSpectralMoment_const_one_two (c d m₄ : ℝ) :
    limitingSpectralMoment c d m₄ (fun _ ↦ 1) 2 = c * Real.exp (d * (m₄ - 1)) + c ^ 2 := by
  rw [limitingSpectralMoment_two]
  ring

/-- Closed-form expression for the third limiting spectral moment. -/
theorem limitingSpectralMoment_three (c d m₄ : ℝ) (m_τ : ℕ → ℝ) :
    limitingSpectralMoment c d m₄ m_τ 3 =
      c * m_τ 3 * (Real.exp (d * (m₄ - 1))) ^ 3 +
        3 * c ^ 2 * m_τ 2 * m_τ 1 * Real.exp (d * (m₄ - 1)) + c ^ 3 * m_τ 1 ^ 3 := by
  rw [limitingSpectralMoment_def, show Finset.Icc 1 3 = {1, 2, 3} from by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
    canonicalTreeSeqs_one_three, canonicalTreeSeqs_two_three, canonicalTreeSeqs_three_three,
    Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sum_singleton]
  simp only [Fin.prod_univ_one, Fin.sum_univ_one, Fin.prod_univ_two, Fin.sum_univ_two,
    Fin.prod_univ_three, Fin.sum_univ_three]
  have h10 : seqDeg (![0, 0, 0] : Fin 3 → Fin 1) 0 = 3 := by rw [seqDeg_def]; decide
  have h2a0 : seqDeg (![0, 0, 1] : Fin 3 → Fin 2) 0 = 2 := by rw [seqDeg_def]; decide
  have h2a1 : seqDeg (![0, 0, 1] : Fin 3 → Fin 2) 1 = 1 := by rw [seqDeg_def]; decide
  have h2b0 : seqDeg (![0, 1, 0] : Fin 3 → Fin 2) 0 = 2 := by rw [seqDeg_def]; decide
  have h2b1 : seqDeg (![0, 1, 0] : Fin 3 → Fin 2) 1 = 1 := by rw [seqDeg_def]; decide
  have h2c0 : seqDeg (![0, 1, 1] : Fin 3 → Fin 2) 0 = 1 := by rw [seqDeg_def]; decide
  have h2c1 : seqDeg (![0, 1, 1] : Fin 3 → Fin 2) 1 = 2 := by rw [seqDeg_def]; decide
  have h30 : seqDeg (![0, 1, 2] : Fin 3 → Fin 3) 0 = 1 := by rw [seqDeg_def]; decide
  have h31 : seqDeg (![0, 1, 2] : Fin 3 → Fin 3) 1 = 1 := by rw [seqDeg_def]; decide
  have h32 : seqDeg (![0, 1, 2] : Fin 3 → Fin 3) 2 = 1 := by rw [seqDeg_def]; decide
  rw [h10, h2a0, h2a1, h2b0, h2b1, h2c0, h2c1, h30, h31, h32]
  have hch3 : ((Nat.choose 3 2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  have hch2 : ((Nat.choose 2 2 : ℕ) : ℝ) = 1 := by norm_num
  have hch1 : ((Nat.choose 1 2 : ℕ) : ℝ) = 0 := by norm_num
  rw [hch3, hch2, hch1, exp_mul_nat]
  norm_num
  ring

/-- Unit-weight specialization of the third limiting spectral moment. -/
theorem limitingSpectralMoment_const_one_three (c d m₄ : ℝ) :
    limitingSpectralMoment c d m₄ (fun _ ↦ 1) 3 =
      c * (Real.exp (d * (m₄ - 1))) ^ 3 + 3 * c ^ 2 * Real.exp (d * (m₄ - 1)) + c ^ 3 := by
  rw [limitingSpectralMoment_three]
  ring

private lemma sum_canonicalTreeSeqs_two_four (d m₄ : ℝ) (m_τ : ℕ → ℝ) :
    ∑ α ∈ canonicalTreeSeqs 2 4,
        (∏ t : Fin 2, m_τ (seqDeg α t)) *
          Real.exp (d * (m₄ - 1) * ∑ t : Fin 2, ((seqDeg α t).choose 2 : ℝ)) =
      4 * m_τ 3 * m_τ 1 * (Real.exp (d * (m₄ - 1))) ^ 3 +
        2 * m_τ 2 ^ 2 * (Real.exp (d * (m₄ - 1))) ^ 2 := by
  rw [canonicalTreeSeqs_two_four, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [Fin.prod_univ_two, Fin.sum_univ_two]
  have ha0 : seqDeg (![0, 0, 0, 1] : Fin 4 → Fin 2) 0 = 3 := by rw [seqDeg_def]; decide
  have ha1 : seqDeg (![0, 0, 0, 1] : Fin 4 → Fin 2) 1 = 1 := by rw [seqDeg_def]; decide
  have hb0 : seqDeg (![0, 0, 1, 0] : Fin 4 → Fin 2) 0 = 3 := by rw [seqDeg_def]; decide
  have hb1 : seqDeg (![0, 0, 1, 0] : Fin 4 → Fin 2) 1 = 1 := by rw [seqDeg_def]; decide
  have hc0 : seqDeg (![0, 1, 0, 0] : Fin 4 → Fin 2) 0 = 3 := by rw [seqDeg_def]; decide
  have hc1 : seqDeg (![0, 1, 0, 0] : Fin 4 → Fin 2) 1 = 1 := by rw [seqDeg_def]; decide
  have hd0 : seqDeg (![0, 1, 1, 1] : Fin 4 → Fin 2) 0 = 1 := by rw [seqDeg_def]; decide
  have hd1 : seqDeg (![0, 1, 1, 1] : Fin 4 → Fin 2) 1 = 3 := by rw [seqDeg_def]; decide
  have he0 : seqDeg (![0, 0, 1, 1] : Fin 4 → Fin 2) 0 = 2 := by rw [seqDeg_def]; decide
  have he1 : seqDeg (![0, 0, 1, 1] : Fin 4 → Fin 2) 1 = 2 := by rw [seqDeg_def]; decide
  have hf0 : seqDeg (![0, 1, 1, 0] : Fin 4 → Fin 2) 0 = 2 := by rw [seqDeg_def]; decide
  have hf1 : seqDeg (![0, 1, 1, 0] : Fin 4 → Fin 2) 1 = 2 := by rw [seqDeg_def]; decide
  rw [ha0, ha1, hb0, hb1, hc0, hc1, hd0, hd1, he0, he1, hf0, hf1]
  have h3 : ((Nat.choose 3 2 : ℕ) : ℝ) + ((Nat.choose 1 2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  have h3' : ((Nat.choose 1 2 : ℕ) : ℝ) + ((Nat.choose 3 2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  have h2 : ((Nat.choose 2 2 : ℕ) : ℝ) + ((Nat.choose 2 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h3, h3', h2, exp_mul_nat, exp_mul_nat]
  ring

private lemma sum_canonicalTreeSeqs_three_four (d m₄ : ℝ) (m_τ : ℕ → ℝ) :
    ∑ α ∈ canonicalTreeSeqs 3 4,
        (∏ t : Fin 3, m_τ (seqDeg α t)) *
          Real.exp (d * (m₄ - 1) * ∑ t : Fin 3, ((seqDeg α t).choose 2 : ℝ)) =
      6 * m_τ 2 * m_τ 1 ^ 2 * Real.exp (d * (m₄ - 1)) := by
  rw [canonicalTreeSeqs_three_four, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [Fin.prod_univ_three, Fin.sum_univ_three]
  have ha0 : seqDeg (![0, 0, 1, 2] : Fin 4 → Fin 3) 0 = 2 := by rw [seqDeg_def]; decide
  have ha1 : seqDeg (![0, 0, 1, 2] : Fin 4 → Fin 3) 1 = 1 := by rw [seqDeg_def]; decide
  have ha2 : seqDeg (![0, 0, 1, 2] : Fin 4 → Fin 3) 2 = 1 := by rw [seqDeg_def]; decide
  have hb0 : seqDeg (![0, 1, 0, 2] : Fin 4 → Fin 3) 0 = 2 := by rw [seqDeg_def]; decide
  have hb1 : seqDeg (![0, 1, 0, 2] : Fin 4 → Fin 3) 1 = 1 := by rw [seqDeg_def]; decide
  have hb2 : seqDeg (![0, 1, 0, 2] : Fin 4 → Fin 3) 2 = 1 := by rw [seqDeg_def]; decide
  have hc0 : seqDeg (![0, 1, 1, 2] : Fin 4 → Fin 3) 0 = 1 := by rw [seqDeg_def]; decide
  have hc1 : seqDeg (![0, 1, 1, 2] : Fin 4 → Fin 3) 1 = 2 := by rw [seqDeg_def]; decide
  have hc2 : seqDeg (![0, 1, 1, 2] : Fin 4 → Fin 3) 2 = 1 := by rw [seqDeg_def]; decide
  have hd0 : seqDeg (![0, 1, 2, 0] : Fin 4 → Fin 3) 0 = 2 := by rw [seqDeg_def]; decide
  have hd1 : seqDeg (![0, 1, 2, 0] : Fin 4 → Fin 3) 1 = 1 := by rw [seqDeg_def]; decide
  have hd2 : seqDeg (![0, 1, 2, 0] : Fin 4 → Fin 3) 2 = 1 := by rw [seqDeg_def]; decide
  have he0 : seqDeg (![0, 1, 2, 1] : Fin 4 → Fin 3) 0 = 1 := by rw [seqDeg_def]; decide
  have he1 : seqDeg (![0, 1, 2, 1] : Fin 4 → Fin 3) 1 = 2 := by rw [seqDeg_def]; decide
  have he2 : seqDeg (![0, 1, 2, 1] : Fin 4 → Fin 3) 2 = 1 := by rw [seqDeg_def]; decide
  have hf0 : seqDeg (![0, 1, 2, 2] : Fin 4 → Fin 3) 0 = 1 := by rw [seqDeg_def]; decide
  have hf1 : seqDeg (![0, 1, 2, 2] : Fin 4 → Fin 3) 1 = 1 := by rw [seqDeg_def]; decide
  have hf2 : seqDeg (![0, 1, 2, 2] : Fin 4 → Fin 3) 2 = 2 := by rw [seqDeg_def]; decide
  rw [ha0, ha1, ha2, hb0, hb1, hb2, hc0, hc1, hc2, hd0, hd1, hd2, he0, he1, he2, hf0, hf1, hf2]
  have hch2 : ((Nat.choose 2 2 : ℕ) : ℝ) = 1 := by norm_num
  have hch1 : ((Nat.choose 1 2 : ℕ) : ℝ) = 0 := by norm_num
  rw [hch2, hch1]
  norm_num
  ring

/-- Closed-form expression for the fourth limiting spectral moment. -/
theorem limitingSpectralMoment_four (c d m₄ : ℝ) (m_τ : ℕ → ℝ) :
    limitingSpectralMoment c d m₄ m_τ 4 =
      c * m_τ 4 * (Real.exp (d * (m₄ - 1))) ^ 6 +
        4 * c ^ 2 * m_τ 3 * m_τ 1 * (Real.exp (d * (m₄ - 1))) ^ 3 +
        2 * c ^ 2 * m_τ 2 ^ 2 * (Real.exp (d * (m₄ - 1))) ^ 2 +
        6 * c ^ 3 * m_τ 2 * m_τ 1 ^ 2 * Real.exp (d * (m₄ - 1)) + c ^ 4 * m_τ 1 ^ 4 := by
  rw [limitingSpectralMoment_def, show Finset.Icc 1 4 = {1, 2, 3, 4} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 4), canonicalTreeSeqs_one_four,
    sum_canonicalTreeSeqs_two_four, sum_canonicalTreeSeqs_three_four,
    canonicalTreeSeqs_four_four, Finset.sum_singleton, Finset.sum_singleton,
    Fin.prod_univ_one, Fin.sum_univ_one, Fin.prod_univ_four, Fin.sum_univ_four]
  have h10 : seqDeg (![0, 0, 0, 0] : Fin 4 → Fin 1) 0 = 4 := by rw [seqDeg_def]; decide
  have h40 : seqDeg (![0, 1, 2, 3] : Fin 4 → Fin 4) 0 = 1 := by rw [seqDeg_def]; decide
  have h41 : seqDeg (![0, 1, 2, 3] : Fin 4 → Fin 4) 1 = 1 := by rw [seqDeg_def]; decide
  have h42 : seqDeg (![0, 1, 2, 3] : Fin 4 → Fin 4) 2 = 1 := by rw [seqDeg_def]; decide
  have h43 : seqDeg (![0, 1, 2, 3] : Fin 4 → Fin 4) 3 = 1 := by rw [seqDeg_def]; decide
  rw [h10, h40, h41, h42, h43]
  have hch4 : ((Nat.choose 4 2 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) := by
    exact_mod_cast (by decide : Nat.choose 4 2 = 6)
  have hch1 : ((Nat.choose 1 2 : ℕ) : ℝ) = 0 := by norm_num
  rw [hch4, hch1, exp_mul_nat]
  norm_num
  ring

/-- Unit-weight specialization of the fourth limiting spectral moment. -/
theorem limitingSpectralMoment_const_one_four (c d m₄ : ℝ) :
    limitingSpectralMoment c d m₄ (fun _ ↦ 1) 4 =
      c * (Real.exp (d * (m₄ - 1))) ^ 6 +
        4 * c ^ 2 * (Real.exp (d * (m₄ - 1))) ^ 3 +
        2 * c ^ 2 * (Real.exp (d * (m₄ - 1))) ^ 2 +
        6 * c ^ 3 * Real.exp (d * (m₄ - 1)) + c ^ 4 := by
  rw [limitingSpectralMoment_four]
  ring

/-! ### Narayana sum and Marčenko--Pastur moment identification -/

/-- When `m₄ = 1`, the limiting spectral moment agrees with the slow-growth `d = 0` moment. -/
@[simp]
theorem limitingSpectralMoment_m4_one (c d : ℝ) (m_τ : ℕ → ℝ) (p : ℕ) :
    limitingSpectralMoment c d 1 m_τ p = limitingSpectralMomentZero c m_τ p := by
  simp [limitingSpectralMoment_def, limitingSpectralMomentZero_def]

/-- Narayana polynomial formula for the unit-weight slow-growth limiting spectral moment. -/
theorem limitingSpectralMomentZero_const_one_eq_sum (c : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    limitingSpectralMomentZero c (fun _ ↦ 1) p =
      ∑ s ∈ Finset.Icc 1 p,
        (1 / (p : ℝ)) * (p.choose (s - 1) : ℝ) * (p.choose s : ℝ) * c ^ s := by
  rw [limitingSpectralMomentZero_def]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [card_canonicalTreeSeqs_cast_real hp hs1, one_div]
  ring

/-- Identification of the unit-weight slow-growth limiting spectral moment with the `p`-th moment
of the scaled Marčenko--Pastur probability measure. -/
theorem limitingSpectralMomentZero_const_one_eq_integral_pow_scaledMarchenkoPastur
    (c : ℝ≥0) {p : ℕ} (hp : 1 ≤ p) :
    limitingSpectralMomentZero (c : ℝ) (fun _ ↦ 1) p =
      ∫ x, x ^ p ∂(scaledMarchenkoPastur c : Measure ℝ) := by
  rw [limitingSpectralMomentZero_const_one_eq_sum (c : ℝ) hp,
    integral_pow_scaledMarchenkoPastur_eq_sum c hp]

/-- Identification of the unit-weight `m₄ = 1` limiting spectral moment with the `p`-th moment of
the scaled Marčenko--Pastur probability measure. -/
theorem limitingSpectralMoment_m4_one_const_one_eq_integral_pow_scaledMarchenkoPastur
    (c : ℝ≥0) (d : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    limitingSpectralMoment (c : ℝ) d 1 (fun _ ↦ 1) p =
      ∫ x, x ^ p ∂(scaledMarchenkoPastur c : Measure ℝ) := by
  rw [limitingSpectralMoment_m4_one,
    limitingSpectralMomentZero_const_one_eq_integral_pow_scaledMarchenkoPastur c hp]

/-! ### Fourth-moment lower bound and Carleman's condition -/

/-- Any complex random variable with unit second absolute moment and integrable fourth absolute
moment satisfies `1 ≤ E[‖ξ₁‖ ^ 4]`. -/
theorem one_le_rawAbsMoment_four {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {ξ₁ : Ω₀ → ℂ} (hVar : rawAbsMoment ξ₁ P₀ 2 = 1)
    (hInt4 : Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ 4) P₀) :
    1 ≤ rawAbsMoment ξ₁ P₀ 4 := by
  have hInt2 : Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ 2) P₀ := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ ‖ξ₁ ω‖ ^ 2) P₀ := by
      have hsq : (fun ω ↦ ‖ξ₁ ω‖ ^ 2) = fun ω ↦ Real.sqrt (‖ξ₁ ω‖ ^ 4) := funext fun ω ↦ by
        rw [show ‖ξ₁ ω‖ ^ 4 = (‖ξ₁ ω‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
      rw [hsq]
      exact Real.continuous_sqrt.comp_aestronglyMeasurable hInt4.aestronglyMeasurable
    refine (hInt4.add (integrable_const (1 : ℝ))).mono' hmeas
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (‖ξ₁ ω‖ ^ 2 - 1)]
  have hnonneg : 0 ≤ ∫ ω, (‖ξ₁ ω‖ ^ 2 - 1) ^ 2 ∂P₀ :=
    integral_nonneg fun ω ↦ sq_nonneg _
  have hsub : Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ 4 - 2 * ‖ξ₁ ω‖ ^ 2) P₀ :=
    hInt4.sub (hInt2.const_mul 2)
  have hexpand : (fun ω ↦ (‖ξ₁ ω‖ ^ 2 - 1) ^ 2) =
      fun ω ↦ (‖ξ₁ ω‖ ^ 4 - 2 * ‖ξ₁ ω‖ ^ 2) + 1 := funext fun ω ↦ by ring
  rw [hexpand, integral_add hsub (integrable_const 1),
    integral_sub hInt4 (hInt2.const_mul 2), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hnonneg
  rw [rawAbsMoment_def] at hVar ⊢
  linarith

/-- Lower bound for the unit-weight `p`-th limiting spectral moment obtained by retaining only the
`s = 1` term `c * exp(d * (m₄ - 1)) ^ (p * (p - 1) / 2)`. -/
theorem le_limitingSpectralMoment_const_one {c d m₄ : ℝ} {p : ℕ} (hp : 1 ≤ p) (hc : 0 ≤ c) :
    c * (Real.exp (d * (m₄ - 1))) ^ (p * (p - 1) / 2) ≤
      limitingSpectralMoment c d m₄ (fun _ ↦ 1) p := by
  rw [limitingSpectralMoment_def]
  have hmem : (1 : ℕ) ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨le_rfl, hp⟩
  let g : ℕ → ℝ := fun s ↦ c ^ s * ∑ α ∈ canonicalTreeSeqs s p,
    (∏ _t : Fin s, (1 : ℝ)) *
      Real.exp (d * (m₄ - 1) * ∑ t : Fin s, ((seqDeg α t).choose 2 : ℝ))
  have hterm : g 1 = c * (Real.exp (d * (m₄ - 1))) ^ (p * (p - 1) / 2) := by
    dsimp only [g]
    rw [pow_one, canonicalTreeSeqs_one hp, Finset.sum_singleton, Fin.prod_univ_one,
      Fin.sum_univ_one, one_mul]
    have hdeg : seqDeg (fun _ : Fin p ↦ (0 : Fin 1)) 0 = p := by
      rw [seqDeg_def]
      simp
    rw [hdeg, Nat.choose_two_right, exp_mul_nat]
  calc c * (Real.exp (d * (m₄ - 1))) ^ (p * (p - 1) / 2)
      = g 1 := hterm.symm
    _ ≤ ∑ s ∈ Finset.Icc 1 p, g s := by
        refine Finset.single_le_sum (fun s _ ↦ ?_) hmem
        dsimp only [g]
        refine mul_nonneg (pow_nonneg hc s) (Finset.sum_nonneg fun α _ ↦ ?_)
        simp only [Finset.prod_const_one, one_mul]
        exact (Real.exp_pos _).le

/-- The `(p + 1)`-st Carleman summand `γ_{2(p+1)}^{-1 / (2(p+1))}` for the unit-weight limiting
moment sequence. -/
def carlemanTerm (c d m₄ : ℝ) (p : ℕ) : ℝ :=
  (limitingSpectralMoment c d m₄ (fun _ ↦ 1) (2 * (p + 1))) ^
    (-(1 / (2 * ((p + 1) : ℝ))))

theorem carlemanTerm_def (c d m₄ : ℝ) (p : ℕ) :
    carlemanTerm c d m₄ p =
      (limitingSpectralMoment c d m₄ (fun _ ↦ 1) (2 * (p + 1))) ^
        (-(1 / (2 * ((p + 1) : ℝ)))) := by rfl

/-- When `c > 0`, `d > 0`, and `m₄ > 1`, the Carleman series `∑ γ_{2(p+1)}^{-1/(2(p+1))}`
converges, so Carleman's divergence condition fails. -/
theorem summable_carlemanTerm_of_one_lt_m4 {c d m₄ : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hm4 : 1 < m₄) : Summable (carlemanTerm c d m₄) := by
  let θ : ℝ := Real.exp (d * (m₄ - 1))
  have hθ_gt : 1 < θ := Real.one_lt_exp_iff.mpr (mul_pos hd (sub_pos.mpr hm4))
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ_gt
  let M : ℝ := max 1 (c ^ (-(1 / 2 : ℝ)))
  have hgeom : Summable (fun p : ℕ ↦ M * (θ⁻¹) ^ p) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hθ_pos.le)
      (inv_lt_one_of_one_lt₀ hθ_gt)).mul_left M
  refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_) hgeom
  · rw [carlemanTerm_def]
    have hlow := le_limitingSpectralMoment_const_one (d := d) (m₄ := m₄)
      (p := 2 * (p + 1)) (by omega) hc.le
    have hpos : 0 ≤ limitingSpectralMoment c d m₄ (fun _ ↦ 1) (2 * (p + 1)) :=
      le_trans (mul_nonneg hc.le (pow_nonneg hθ_pos.le _)) hlow
    exact Real.rpow_nonneg hpos _
  · rw [carlemanTerm_def]
    have hlow := le_limitingSpectralMoment_const_one (d := d) (m₄ := m₄)
      (p := 2 * (p + 1)) (by omega) hc.le
    have htri : 2 * (p + 1) * (2 * (p + 1) - 1) / 2 = (p + 1) * (2 * p + 1) := by
      have h1 : 2 * (p + 1) - 1 = 2 * p + 1 := by omega
      rw [h1, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    rw [htri] at hlow
    let e : ℝ := -(1 / (2 * ((p + 1) : ℝ)))
    have he_nonpos : e ≤ 0 := neg_nonpos.mpr (by positivity)
    have hbase_pos : 0 < c * θ ^ ((p + 1) * (2 * p + 1)) := mul_pos hc (pow_pos hθ_pos _)
    have hle1 : (limitingSpectralMoment c d m₄ (fun _ ↦ 1) (2 * (p + 1))) ^ e ≤
        (c * θ ^ ((p + 1) * (2 * p + 1))) ^ e :=
      Real.rpow_le_rpow_of_nonpos hbase_pos hlow he_nonpos
    have hsplit : (c * θ ^ ((p + 1) * (2 * p + 1))) ^ e =
        c ^ e * (θ ^ ((p + 1) * (2 * p + 1))) ^ e :=
      Real.mul_rpow hc.le (pow_nonneg hθ_pos.le _)
    have hc_le : c ^ e ≤ M := by
      have he_ge : -(1 / 2 : ℝ) ≤ e := by
        dsimp only [e]
        have hp1 : (1 : ℝ) ≤ (p : ℝ) + 1 := by linarith
        have hdiv : 1 / (2 * ((p : ℝ) + 1)) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      rcases le_or_gt 1 c with hc1 | hc1
      · exact (Real.rpow_le_rpow_of_exponent_le hc1 he_nonpos).trans
          (by rw [Real.rpow_zero]; exact le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hc hc1.le he_ge).trans (le_max_right _ _)
    have hθ_le : (θ ^ ((p + 1) * (2 * p + 1))) ^ e ≤ (θ⁻¹) ^ p := by
      rw [← Real.rpow_natCast θ ((p + 1) * (2 * p + 1)), ← Real.rpow_mul hθ_pos.le]
      have hexp : (((p + 1) * (2 * p + 1) : ℕ) : ℝ) * e ≤ -(p : ℝ) := by
        dsimp only [e]
        have hne : ((p : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        have hcalc : ((p : ℝ) + 1) * (2 * (p : ℝ) + 1) * -(1 / (2 * ((p : ℝ) + 1))) =
            -(p : ℝ) - 1 / 2 := by
          field_simp [hne]
          ring
        linarith
      calc θ ^ ((((p + 1) * (2 * p + 1) : ℕ) : ℝ) * e)
          ≤ θ ^ (-(p : ℝ)) := Real.rpow_le_rpow_of_exponent_le hθ_gt.le hexp
        _ = (θ⁻¹) ^ p := by
            rw [Real.rpow_neg hθ_pos.le, Real.rpow_natCast, inv_pow]
    calc (limitingSpectralMoment c d m₄ (fun _ ↦ 1) (2 * (p + 1))) ^ e
        ≤ c ^ e * (θ ^ ((p + 1) * (2 * p + 1))) ^ e := hle1.trans_eq hsplit
      _ ≤ M * (θ⁻¹) ^ p :=
          mul_le_mul hc_le hθ_le (Real.rpow_nonneg (pow_nonneg hθ_pos.le _) _)
            (le_trans zero_le_one (le_max_left _ _))

/-- When `c > 0` and `m₄ = 1`, the Carleman series `∑ γ_{2(p+1)}^{-1/(2(p+1))}` diverges because
its terms are uniformly bounded below by `(√c + 1)⁻² > 0`. -/
theorem not_summable_carlemanTerm_of_m4_eq_one {c d : ℝ} (hc : 0 < c) :
    ¬ Summable (carlemanTerm c d 1) := by
  intro hSumm
  let c' : ℝ≥0 := ⟨c, hc.le⟩
  let B : ℝ := (c.sqrt + 1) ^ 2
  have hB_pos : 0 < B := sq_pos_of_pos (by linarith [Real.sqrt_nonneg c])
  have hlb : ∀ p : ℕ, B⁻¹ ≤ carlemanTerm c d 1 p := fun p ↦ by
    rw [carlemanTerm_def]
    have hmom_eq : limitingSpectralMoment c d 1 (fun _ ↦ 1) (2 * (p + 1)) =
        ∫ x, x ^ (2 * (p + 1)) ∂(scaledMarchenkoPastur c' : Measure ℝ) :=
      limitingSpectralMoment_m4_one_const_one_eq_integral_pow_scaledMarchenkoPastur c' d (by omega)
    have hmom_pos : 0 < limitingSpectralMoment c d 1 (fun _ ↦ 1) (2 * (p + 1)) := by
      have hlow := le_limitingSpectralMoment_const_one (c := c) (d := d) (m₄ := 1)
        (p := 2 * (p + 1)) (by omega) hc.le
      exact lt_of_lt_of_le (by simpa using hc) hlow
    have hae : ∀ᵐ x ∂(scaledMarchenkoPastur c' : Measure ℝ), x ∈ Set.Icc 0 B :=
      ae_iff.mpr (scaledMarchenkoPastur_compl_Icc_eq_zero c')
    have hmom_le : limitingSpectralMoment c d 1 (fun _ ↦ 1) (2 * (p + 1)) ≤
        B ^ (2 * (p + 1)) := by
      rw [hmom_eq]
      calc ∫ x, x ^ (2 * (p + 1)) ∂(scaledMarchenkoPastur c' : Measure ℝ)
          ≤ ∫ _x, B ^ (2 * (p + 1)) ∂(scaledMarchenkoPastur c' : Measure ℝ) :=
            integral_mono_ae (integrable_pow_scaledMarchenkoPastur c' (2 * (p + 1)))
              (integrable_const _) (hae.mono fun x hx ↦ pow_le_pow_left₀ hx.1 hx.2 _)
        _ = B ^ (2 * (p + 1)) := by simp
    let e : ℝ := -(1 / (2 * ((p + 1) : ℝ)))
    have he_nonpos : e ≤ 0 := neg_nonpos.mpr (by positivity)
    have hpow_inv : (B ^ (2 * (p + 1))) ^ e = B⁻¹ := by
      rw [← Real.rpow_natCast B (2 * (p + 1)), ← Real.rpow_mul hB_pos.le]
      have hne : ((p : ℝ) + 1) ≠ 0 := by positivity
      have hexp : (((2 * (p + 1) : ℕ) : ℝ) * e) = -1 := by
        dsimp only [e]
        push_cast
        field_simp [hne]
      rw [hexp, Real.rpow_neg_one]
    calc B⁻¹ = (B ^ (2 * (p + 1))) ^ e := hpow_inv.symm
      _ ≤ (limitingSpectralMoment c d 1 (fun _ ↦ 1) (2 * (p + 1))) ^ e :=
          Real.rpow_le_rpow_of_nonpos hmom_pos hmom_le he_nonpos
  have hle0 : B⁻¹ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hSumm.tendsto_atTop_zero
      (Filter.Eventually.of_forall hlb)
  exact not_lt_of_ge hle0 (inv_pos.mpr hB_pos)

end Papers.arxiv_2112_05995

end
