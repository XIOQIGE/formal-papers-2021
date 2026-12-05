module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John J. F. Fournier, Dean Vrecko, "Minimal
   Fourier majorants in $L^p$", arXiv:2112.13799, https://arxiv.org/abs/2112.13799. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13799.IntroBounds

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Algebraic Frequency Sums and $L^{2j} \to L^p$ Continuity of $(\overline{G})^{j-1} G^j$

Provides the frequency difference-sum predicate `sumCopiesDiff` (and its monotonicity in $j$,
Remark L1050–1076) and the quantitative $L^{2j} \to L^p$ ($p = 2j/(2j-1)$) Lipschitz estimate for
$G \mapsto (\overline G)^{j-1} G^j$ used in Sections 1, 3, and 4 of John J. F. Fournier and
Dean Vrecko, *"Minimal Fourier majorants in $L^p$"* (`arXiv:2112.13799`, 2021-12-24).

## Main declarations

* `sumCopiesDiff`, `sumCopiesDiffFinset`, `sumCopiesDiff_succ_subset`,
  `sumCopiesDiff_mono_order`: algebraic sum of $j$ copies of $S$ and $j - 1$ copies of $-S$.
* `norm_conjPowFactor_sub_le`, `eLpNorm_conjPowFactor_sub_le`: pointwise and $L^{2j} \to L^p$
  Lipschitz estimates for `conjPowFactor j`.

## Source correspondence

* Section 1 (Remark L1050–1076)
* Section 3 (L1889–1905)

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory Filter Metric
open scoped ENNReal Topology ComplexConjugate

namespace Papers.arxiv_2112_13799

/-! ### 1. Algebraic Frequency Sums `sumCopiesDiff` -/

section FrequencySums

/-- The algebraic sum of `j` copies of `S` and `j - 1` copies of `-S`:
$\{ \sum_{i=1}^j a_i - \sum_{k=1}^{j-1} b_k : a_i, b_k \in S \}$. -/
def sumCopiesDiff (j : ℕ) (S : Set ℤ) : Set ℤ :=
  {n : ℤ | ∃ (a : Fin j → ℤ) (b : Fin (j - 1) → ℤ),
    (∀ i, a i ∈ S) ∧ (∀ k, b k ∈ S) ∧ (∑ i, a i) - (∑ k, b k) = n}

/-- Finite-set version of `sumCopiesDiff` when `S : Finset ℤ`. -/
def sumCopiesDiffFinset (j : ℕ) (S : Finset ℤ) : Finset ℤ :=
  ((Fintype.piFinset fun _ : Fin j ↦ S) ×ˢ
    (Fintype.piFinset fun _ : Fin (j - 1) ↦ S)).image
      fun p ↦ (∑ i, p.1 i) - (∑ k, p.2 k)

theorem mem_sumCopiesDiff_iff {j : ℕ} {S : Set ℤ} {n : ℤ} :
    n ∈ sumCopiesDiff j S ↔ ∃ (a : Fin j → ℤ) (b : Fin (j - 1) → ℤ),
      (∀ i, a i ∈ S) ∧ (∀ k, b k ∈ S) ∧ (∑ i, a i) - (∑ k, b k) = n :=
  Iff.rfl

theorem mem_sumCopiesDiffFinset_iff {j : ℕ} {S : Finset ℤ} {n : ℤ} :
    n ∈ sumCopiesDiffFinset j S ↔ n ∈ sumCopiesDiff j (S : Set ℤ) := by
  simp only [sumCopiesDiffFinset, Finset.mem_image, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_coe, mem_sumCopiesDiff_iff]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hsum⟩
    exact ⟨a, b, ha, hb, hsum⟩
  · rintro ⟨a, b, ha, hb, hsum⟩
    exact ⟨(a, b), ⟨ha, hb⟩, hsum⟩

/-- Monotonicity of `sumCopiesDiff j S` in `j` for `1 ≤ j` (Remark L1050–1076, $p \to 1^+$). -/
theorem sumCopiesDiff_succ_subset {j : ℕ} (hj : 1 ≤ j) (S : Set ℤ) :
    sumCopiesDiff j S ⊆ sumCopiesDiff (j + 1) S := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj) with ⟨j', rfl⟩
  rintro n ⟨a, b, ha, hb, rfl⟩
  let a' : Fin (j' + 2) → ℤ := Fin.cons (a 0) a
  let b' : Fin (j' + 1) → ℤ := Fin.cons (a 0) b
  refine ⟨a', b', Fin.cases (ha 0) ha, Fin.cases (ha 0) hb, ?_⟩
  have ha_sum : (∑ i : Fin (j' + 2), a' i) = a 0 + ∑ i : Fin (j' + 1), a i := by
    simp [a', Fin.sum_univ_succ]
  have hb_sum : (∑ k : Fin (j' + 1), b' k) = a 0 + ∑ k : Fin j', b k := by
    simp [b', Fin.sum_univ_succ]
  change (∑ i : Fin (j' + 2), a' i) - (∑ k : Fin (j' + 1), b' k) =
    (∑ i : Fin (j' + 1), a i) - (∑ k : Fin j', b k)
  rw [ha_sum, hb_sum]
  ring

theorem sumCopiesDiff_mono_order {j₁ j₂ : ℕ} (hj : 1 ≤ j₁) (h12 : j₁ ≤ j₂) (S : Set ℤ) :
    sumCopiesDiff j₁ S ⊆ sumCopiesDiff j₂ S := by
  induction h12 with
  | refl => exact Set.Subset.rfl
  | @step m hm ih => exact ih.trans (sumCopiesDiff_succ_subset (hj.trans hm) S)

end FrequencySums

/-! ### 2. $L^{2j} \to L^p$ Continuity of `conjPowFactor j` -/

section ConjPowContinuity

variable {T : ℝ} [Fact (0 < T)]

private lemma norm_pow_sub_pow_le (z₁ z₂ : ℂ) (m : ℕ) :
    ‖z₁ ^ m - z₂ ^ m‖ ≤ (m : ℝ) * ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖) ^ (m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k'
    · simp
    · have hdecomp : z₁ ^ (k' + 2) - z₂ ^ (k' + 2) =
          (z₁ - z₂) * z₁ ^ (k' + 1) + z₂ * (z₁ ^ (k' + 1) - z₂ ^ (k' + 1)) := by ring
      have hM : 0 ≤ ‖z₁‖ + ‖z₂‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      have hz₂_le : ‖z₂‖ ≤ ‖z₁‖ + ‖z₂‖ := le_add_of_nonneg_left (norm_nonneg _)
      have hpow₁ : ‖z₁ ^ (k' + 1)‖ ≤ (‖z₁‖ + ‖z₂‖) ^ (k' + 1) := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)) (k' + 1)
      have htri : ‖z₁ ^ (k' + 2) - z₂ ^ (k' + 2)‖ ≤
          ‖z₁ - z₂‖ * ‖z₁ ^ (k' + 1)‖ + ‖z₂‖ * ‖z₁ ^ (k' + 1) - z₂ ^ (k' + 1)‖ := by
        rw [hdecomp]
        exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      have hterm1 : ‖z₁ - z₂‖ * ‖z₁ ^ (k' + 1)‖ ≤ ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖) ^ (k' + 1) :=
        mul_le_mul_of_nonneg_left hpow₁ (norm_nonneg _)
      have hterm2 : ‖z₂‖ * ‖z₁ ^ (k' + 1) - z₂ ^ (k' + 1)‖ ≤
          ((k' + 1 : ℕ) : ℝ) * ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖) ^ (k' + 1) := by
        have hih := mul_le_mul hz₂_le ih (norm_nonneg _) hM
        calc ‖z₂‖ * ‖z₁ ^ (k' + 1) - z₂ ^ (k' + 1)‖
            ≤ (‖z₁‖ + ‖z₂‖) * (((k' + 1 : ℕ) : ℝ) * ‖z₁ - z₂‖ *
                (‖z₁‖ + ‖z₂‖) ^ k') := by
              simpa [Nat.succ_sub_one] using hih
          _ = ((k' + 1 : ℕ) : ℝ) * ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖) ^ (k' + 1) := by
              rw [pow_succ]; ring
      calc ‖z₁ ^ (k' + 2) - z₂ ^ (k' + 2)‖
          ≤ ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖) ^ (k' + 1) +
              ((k' + 1 : ℕ) : ℝ) * ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖) ^ (k' + 1) :=
            htri.trans (add_le_add hterm1 hterm2)
        _ = ((k' + 1 + 1 : ℕ) : ℝ) * ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖) ^ (k' + 1) := by
            push_cast; ring

theorem norm_conjPowFactor_sub_le {j : ℕ} (hj : 1 < j) (a b : ℂ) :
    ‖(starRingEnd ℂ a) ^ (j - 1) * a ^ j - (starRingEnd ℂ b) ^ (j - 1) * b ^ j‖ ≤
      ((2 * j - 1 : ℕ) : ℝ) * ‖a - b‖ * (‖a‖ + ‖b‖) ^ (2 * j - 2) := by
  let u := starRingEnd ℂ a
  let v := starRingEnd ℂ b
  have hdecomp : u ^ (j - 1) * a ^ j - v ^ (j - 1) * b ^ j =
      (u ^ (j - 1) - v ^ (j - 1)) * a ^ j + v ^ (j - 1) * (a ^ j - b ^ j) := by ring
  have hu : ‖u‖ = ‖a‖ := RCLike.norm_conj a
  have hv : ‖v‖ = ‖b‖ := RCLike.norm_conj b
  have huv : ‖u - v‖ = ‖a - b‖ := by
    rw [← map_sub (starRingEnd ℂ), RCLike.norm_conj]
  have htri : ‖u ^ (j - 1) * a ^ j - v ^ (j - 1) * b ^ j‖ ≤
      ‖u ^ (j - 1) - v ^ (j - 1)‖ * ‖a‖ ^ j + ‖b‖ ^ (j - 1) * ‖a ^ j - b ^ j‖ := by
    rw [hdecomp]
    exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul, norm_pow, norm_pow, hv])
  have haM : ‖a‖ ^ j ≤ (‖a‖ + ‖b‖) ^ j :=
    pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)) j
  have hbM : ‖b‖ ^ (j - 1) ≤ (‖a‖ + ‖b‖) ^ (j - 1) :=
    pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left (norm_nonneg _)) (j - 1)
  have h1 : ‖u ^ (j - 1) - v ^ (j - 1)‖ * ‖a‖ ^ j ≤
      ((j - 1 : ℕ) : ℝ) * ‖a - b‖ * (‖a‖ + ‖b‖) ^ (2 * j - 2) := by
    have hpow := norm_pow_sub_pow_le u v (j - 1)
    rw [hu, hv, huv] at hpow
    have hmul := mul_le_mul hpow haM (by positivity) (by positivity)
    calc ‖u ^ (j - 1) - v ^ (j - 1)‖ * ‖a‖ ^ j
        ≤ ((j - 1 : ℕ) : ℝ) * ‖a - b‖ * (‖a‖ + ‖b‖) ^ (j - 1 - 1) * (‖a‖ + ‖b‖) ^ j := hmul
      _ = ((j - 1 : ℕ) : ℝ) * ‖a - b‖ * ((‖a‖ + ‖b‖) ^ (j - 1 - 1) * (‖a‖ + ‖b‖) ^ j) := by
          ring
      _ = ((j - 1 : ℕ) : ℝ) * ‖a - b‖ * (‖a‖ + ‖b‖) ^ (2 * j - 2) := by
          rw [← pow_add, show (j - 1 - 1) + j = 2 * j - 2 by omega]
  have h2 : ‖b‖ ^ (j - 1) * ‖a ^ j - b ^ j‖ ≤
      (j : ℝ) * ‖a - b‖ * (‖a‖ + ‖b‖) ^ (2 * j - 2) := by
    have hpow := norm_pow_sub_pow_le a b j
    have hmul := mul_le_mul hbM hpow (norm_nonneg _) (by positivity)
    calc ‖b‖ ^ (j - 1) * ‖a ^ j - b ^ j‖
        ≤ (‖a‖ + ‖b‖) ^ (j - 1) * ((j : ℝ) * ‖a - b‖ * (‖a‖ + ‖b‖) ^ (j - 1)) := hmul
      _ = (j : ℝ) * ‖a - b‖ * ((‖a‖ + ‖b‖) ^ (j - 1) * (‖a‖ + ‖b‖) ^ (j - 1)) := by ring
      _ = (j : ℝ) * ‖a - b‖ * (‖a‖ + ‖b‖) ^ (2 * j - 2) := by
          rw [← pow_add, show (j - 1) + (j - 1) = 2 * j - 2 by omega]
  have hcast : ((j - 1 : ℕ) : ℝ) + (j : ℝ) = ((2 * j - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hj.le, Nat.cast_sub (by omega : 1 ≤ 2 * j)]
    push_cast
    ring
  calc ‖u ^ (j - 1) * a ^ j - v ^ (j - 1) * b ^ j‖
      ≤ ‖u ^ (j - 1) - v ^ (j - 1)‖ * ‖a‖ ^ j + ‖b‖ ^ (j - 1) * ‖a ^ j - b ^ j‖ := htri
    _ ≤ ((j - 1 : ℕ) : ℝ) * ‖a - b‖ * (‖a‖ + ‖b‖) ^ (2 * j - 2) +
          (j : ℝ) * ‖a - b‖ * (‖a‖ + ‖b‖) ^ (2 * j - 2) := add_le_add h1 h2
    _ = ((2 * j - 1 : ℕ) : ℝ) * ‖a - b‖ * (‖a‖ + ‖b‖) ^ (2 * j - 2) := by
        rw [← hcast]; ring

/-- Quantitative $L^{2j} \to L^p$ Lipschitz estimate for `conjPowFactor j` (`p = 2j/(2j-1)`). -/
theorem eLpNorm_conjPowFactor_sub_le {j : ℕ} (hj : 1 < j) {g G : AddCircle T → ℂ}
    (hg : MemLp g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (hG : MemLp G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle) :
    (eLpNorm (fun x ↦ conjPowFactor j g x - conjPowFactor j G x)
        (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle).toReal ≤
      ((2 * j - 1 : ℕ) : ℝ) *
        (eLpNorm (g - G) (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal *
        ((eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal +
          (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal) ^
          (2 * j - 2) := by
  let p := specialExponent j
  have hpq := holderConjugate_specialExponent hj
  have hp0 : 0 < p := hpq.pos
  have hj1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  let r₁ : ℝ := 2 * (j : ℝ) - 1
  let r₂ : ℝ := (2 * (j : ℝ) - 1) / (2 * (j : ℝ) - 2)
  have hr₁_pos : 0 < r₁ := by dsimp only [r₁]; linarith
  have hden_pos : 0 < 2 * (j : ℝ) - 2 := by linarith
  have hr₂_pos : 0 < r₂ := div_pos hr₁_pos hden_pos
  have hr₁_ne : 2 * (j : ℝ) - 1 ≠ 0 := hr₁_pos.ne'
  have hden_ne : 2 * (j : ℝ) - 2 ≠ 0 := hden_pos.ne'
  have hr12 : Real.HolderConjugate r₁ r₂ := by
    refine ⟨?_, hr₁_pos, hr₂_pos⟩
    dsimp only [r₁, r₂]
    rw [inv_one, inv_div]
    field_simp [hr₁_ne]
    ring
  have : ENNReal.HolderConjugate (ENNReal.ofReal r₁) (ENNReal.ofReal r₂) :=
    ennreal_holderConjugate_ofReal hr12
  have h2j_pos : (0 : ℝ) < 2 * (j : ℝ) := by positivity
  have h2j_eq : p * r₁ = 2 * (j : ℝ) := by
    dsimp only [p, r₁]
    rw [specialExponent_def]
    field_simp [hr₁_ne]
  have hm_eq : ((2 * j - 2 : ℕ) : ℝ) * p * r₂ = 2 * (j : ℝ) := by
    have h2j2 : ((2 * j - 2 : ℕ) : ℝ) = 2 * (j : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * j)]
      push_cast
      rfl
    rw [h2j2]
    dsimp only [p, r₂]
    rw [specialExponent_def]
    field_simp [hr₁_ne, hden_ne]
  let u : AddCircle T → ℝ := fun x ↦ ‖g x - G x‖ ^ p
  let v : AddCircle T → ℝ := fun x ↦ (‖g x‖ + ‖G x‖) ^ (((2 * j - 2 : ℕ) : ℝ) * p)
  have hu_mem : MemLp u (ENNReal.ofReal r₁) AddCircle.haarAddCircle := by
    have hm_sub := (hg.sub hG).aestronglyMeasurable
    have hmeas : AEStronglyMeasurable u AddCircle.haarAddCircle :=
      ((Real.continuous_rpow_const hp0.le).comp continuous_norm).comp_aestronglyMeasurable hm_sub
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hr₁_pos).ne' ENNReal.ofReal_ne_top hmeas,
      ENNReal.toReal_ofReal hr₁_pos.le]
    have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr h2j_pos).ne' ENNReal.ofReal_ne_top
      (hg.sub hG).aestronglyMeasurable).mp (hg.sub hG).eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal h2j_pos.le] at hlt
    refine lt_of_le_of_lt (le_of_eq ?_) hlt
    congr 1 with x
    rw [← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr₁_pos.le,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h2j_pos.le]
    congr 1
    dsimp only [u, Pi.sub_apply]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), h2j_eq]
  have hsum_mem : MemLp (fun x ↦ ‖g x‖ + ‖G x‖) (ENNReal.ofReal (2 * (j : ℝ)))
      AddCircle.haarAddCircle :=
    hg.norm.add hG.norm
  have hv_mem : MemLp v (ENNReal.ofReal r₂) AddCircle.haarAddCircle := by
    have hmeas : AEStronglyMeasurable v AddCircle.haarAddCircle :=
      (Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable
        hsum_mem.aestronglyMeasurable
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hr₂_pos).ne' ENNReal.ofReal_ne_top hmeas,
      ENNReal.toReal_ofReal hr₂_pos.le]
    have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr h2j_pos).ne' ENNReal.ofReal_ne_top
      hsum_mem.aestronglyMeasurable).mp hsum_mem.eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal h2j_pos.le] at hlt
    refine lt_of_le_of_lt (le_of_eq ?_) hlt
    congr 1 with x
    rw [← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr₂_pos.le,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h2j_pos.le]
    congr 1
    dsimp only [v]
    have hnn : 0 ≤ ‖g x‖ + ‖G x‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _), Real.norm_of_nonneg hnn,
      ← Real.rpow_mul hnn, hm_eq]
  have hdiff_mem : MemLp (fun x ↦ conjPowFactor j g x - conjPowFactor j G x)
      (ENNReal.ofReal p) AddCircle.haarAddCircle :=
    (memLp_conjPowFactor hj hg).sub (memLp_conjPowFactor hj hG)
  have hpt_le : ∀ x : AddCircle T,
      ‖conjPowFactor j g x - conjPowFactor j G x‖ ^ p ≤
        ((2 * j - 1 : ℕ) : ℝ) ^ p * (u x * v x) := fun x ↦ by
    have hbound := norm_conjPowFactor_sub_le hj (g x) (G x)
    have hrpow := Real.rpow_le_rpow (norm_nonneg _) hbound hp0.le
    have h2j1_nn : (0 : ℝ) ≤ ((2 * j - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hnn_m : 0 ≤ (‖g x‖ + ‖G x‖) ^ (2 * j - 2) := by positivity
    rw [Real.mul_rpow (mul_nonneg h2j1_nn (norm_nonneg _)) hnn_m,
      Real.mul_rpow h2j1_nn (norm_nonneg _), ← Real.rpow_natCast (‖g x‖ + ‖G x‖) (2 * j - 2),
      ← Real.rpow_mul (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hrpow
    simpa [conjPowFactor_apply, u, v, mul_assoc] using hrpow
  have hint_uv : Integrable (fun x ↦ u x * v x) AddCircle.haarAddCircle := by
    simpa [Pi.mul_def] using hu_mem.integrable_mul hv_mem
  have hint_lhs_le : (∫ x, ‖conjPowFactor j g x - conjPowFactor j G x‖ ^ p
        ∂AddCircle.haarAddCircle) ≤
      ((2 * j - 1 : ℕ) : ℝ) ^ p * ∫ x, u x * v x ∂AddCircle.haarAddCircle := by
    have hi1 : Integrable (fun x ↦ ‖conjPowFactor j g x - conjPowFactor j G x‖ ^ p)
        AddCircle.haarAddCircle := by
      simpa [ENNReal.toReal_ofReal hp0.le] using
        hdiff_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [← integral_const_mul]
    exact integral_mono hi1 (hint_uv.const_mul _) hpt_le
  have hholder := TauCeti.enorm_integral_mul_le (μ := AddCircle.haarAddCircle (T := T))
    (p := ENNReal.ofReal r₁) (q := ENNReal.ofReal r₂) (u := u) (v := v)
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hu_mem.eLpNorm_ne_top hv_mem.eLpNorm_ne_top) hholder
  rw [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm, ENNReal.toReal_mul,
    Real.norm_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _))] at htoReal
  have hu_norm : (eLpNorm u (ENNReal.ofReal r₁) AddCircle.haarAddCircle).toReal =
      (eLpNorm (g - G) (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ^ p := by
    rw [hu_mem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hr₁_pos).ne'
        ENNReal.ofReal_ne_top,
      (hg.sub hG).eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr h2j_pos).ne'
        ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr₁_pos.le, ENNReal.toReal_ofReal h2j_pos.le]
    have hint_eq : (∫ x, ‖u x‖ ^ r₁ ∂AddCircle.haarAddCircle) =
        ∫ x, ‖(g - G) x‖ ^ (2 * (j : ℝ)) ∂AddCircle.haarAddCircle := by
      congr 1 with x
      dsimp only [u, Pi.sub_apply]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _), h2j_eq]
    have hi_nn : 0 ≤ ∫ x, ‖(g - G) x‖ ^ (2 * (j : ℝ)) ∂AddCircle.haarAddCircle :=
      integral_nonneg fun _ ↦ by positivity
    rw [hint_eq, ENNReal.toReal_ofReal (Real.rpow_nonneg hi_nn _),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hi_nn _), ← Real.rpow_mul hi_nn]
    congr 1
    dsimp only [p, r₁]
    rw [specialExponent_def]
    field_simp [hr₁_ne]
  have hv_norm : (eLpNorm v (ENNReal.ofReal r₂) AddCircle.haarAddCircle).toReal =
      (eLpNorm (fun x ↦ ‖g x‖ + ‖G x‖) (ENNReal.ofReal (2 * (j : ℝ)))
        AddCircle.haarAddCircle).toReal ^ (((2 * j - 2 : ℕ) : ℝ) * p) := by
    rw [hv_mem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hr₂_pos).ne'
        ENNReal.ofReal_ne_top,
      hsum_mem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr h2j_pos).ne'
        ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr₂_pos.le, ENNReal.toReal_ofReal h2j_pos.le]
    have hint_eq : (∫ x, ‖v x‖ ^ r₂ ∂AddCircle.haarAddCircle) =
        ∫ x, ‖‖g x‖ + ‖G x‖‖ ^ (2 * (j : ℝ)) ∂AddCircle.haarAddCircle := by
      congr 1 with x
      dsimp only [v]
      have hnn : 0 ≤ ‖g x‖ + ‖G x‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _), Real.norm_of_nonneg hnn,
        ← Real.rpow_mul hnn, hm_eq]
    have hi_nn : 0 ≤ ∫ x, ‖‖g x‖ + ‖G x‖‖ ^ (2 * (j : ℝ)) ∂AddCircle.haarAddCircle :=
      integral_nonneg fun _ ↦ by positivity
    rw [hint_eq, ENNReal.toReal_ofReal (Real.rpow_nonneg hi_nn _),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hi_nn _), ← Real.rpow_mul hi_nn]
    congr 1
    have h2j2 : ((2 * j - 2 : ℕ) : ℝ) = 2 * (j : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * j)]; push_cast; rfl
    rw [h2j2]
    dsimp only [p, r₂]
    rw [specialExponent_def]
    field_simp [hr₁_ne, hden_ne]
  have hsum_le : (eLpNorm (fun x ↦ ‖g x‖ + ‖G x‖) (ENNReal.ofReal (2 * (j : ℝ)))
        AddCircle.haarAddCircle).toReal ≤
      (eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal +
        (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal := by
    have h1 : Fact (1 ≤ ENNReal.ofReal (2 * (j : ℝ))) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
    have hadd := norm_add_le (hg.norm.toLp fun x ↦ ‖g x‖) (hG.norm.toLp fun x ↦ ‖G x‖)
    rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hg.norm.coeFn_toLp,
      eLpNorm_congr_ae hG.norm.coeFn_toLp,
      eLpNorm_congr_norm_ae hg.norm.aestronglyMeasurable hg.aestronglyMeasurable
        (ae_of_all _ fun _ ↦ norm_norm _),
      eLpNorm_congr_norm_ae hG.norm.aestronglyMeasurable hG.aestronglyMeasurable
        (ae_of_all _ fun _ ↦ norm_norm _)] at hadd
    refine le_trans ?_ hadd
    apply le_of_eq
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_add (hg.norm.toLp fun x ↦ ‖g x‖) (hG.norm.toLp fun x ↦ ‖G x‖),
      hg.norm.coeFn_toLp, hG.norm.coeFn_toLp] with x hadd' h1' h2'
    rw [hadd', Pi.add_apply, h1', h2']
  have hv_norm_le : (eLpNorm v (ENNReal.ofReal r₂) AddCircle.haarAddCircle).toReal ≤
      ((eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal +
        (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal) ^
          (((2 * j - 2 : ℕ) : ℝ) * p) := by
    rw [hv_norm]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg hsum_le (by positivity)
  have hlhs_eq : (eLpNorm (fun x ↦ conjPowFactor j g x - conjPowFactor j G x)
      (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal ^ p =
      ∫ x, ‖conjPowFactor j g x - conjPowFactor j G x‖ ^ p ∂AddCircle.haarAddCircle := by
    rw [hdiff_mem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    have hi_nn : 0 ≤ ∫ x, ‖conjPowFactor j g x - conjPowFactor j G x‖ ^ p
        ∂AddCircle.haarAddCircle := integral_nonneg fun _ ↦ by positivity
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hi_nn _), ← Real.rpow_mul hi_nn,
      inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  have hp_bound : (eLpNorm (fun x ↦ conjPowFactor j g x - conjPowFactor j G x)
        (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal ^ p ≤
      (((2 * j - 1 : ℕ) : ℝ) *
        (eLpNorm (g - G) (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal *
        ((eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal +
          (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal) ^
          (2 * j - 2)) ^ p := by
    rw [hlhs_eq]
    refine hint_lhs_le.trans ?_
    have hprod := mul_le_mul_of_nonneg_left
      (htoReal.trans (mul_le_mul_of_nonneg_left hv_norm_le ENNReal.toReal_nonneg))
      (Real.rpow_nonneg (Nat.cast_nonneg (2 * j - 1)) p)
    rw [hu_norm] at hprod
    refine hprod.trans_eq ?_
    have hc1 : (0 : ℝ) ≤ ((2 * j - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hc2 : (0 : ℝ) ≤
        (eLpNorm (g - G) (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal :=
      ENNReal.toReal_nonneg
    have hc3 : (0 : ℝ) ≤
        ((eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal +
          (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal) ^
          (2 * j - 2) := by positivity
    rw [Real.mul_rpow (mul_nonneg hc1 hc2) hc3, Real.mul_rpow hc1 hc2,
      ← Real.rpow_natCast (_ + _) (2 * j - 2), ← Real.rpow_mul (by positivity), mul_assoc]
  have hrhs_nn : 0 ≤ ((2 * j - 1 : ℕ) : ℝ) *
      (eLpNorm (g - G) (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal *
      ((eLpNorm g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal +
        (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal) ^
        (2 * j - 2) := by positivity
  exact (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg hrhs_nn hp0).mp hp_bound

end ConjPowContinuity

end Papers.arxiv_2112_13799
