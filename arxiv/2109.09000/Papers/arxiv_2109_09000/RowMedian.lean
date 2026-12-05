module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Bárány, Jozsef Solymosi, "Smaller
   Gershgorin disks for multiple eigenvalues for complex matrices", arXiv:2109.09000,
   https://arxiv.org/abs/2109.09000. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Row Medians, Reduced Gershgorin Radii, and Real Shift Reduction

This module formalizes the sorted-tuple median infrastructure, the zero-augmented and off-diagonal
reduced Gershgorin radii of real square matrices, the real-case shift characterization, and the
zero-sum bounded-weights off-diagonal inner-product estimate from Imre Bárány and József Solymosi,
*Smaller Gershgorin disks for multiple eigenvalues for complex matrices* (`arXiv:2109.09000`,
`Gersh2022Oct.tex`):

1. **Sorted tuple medians and `ℓ₁`-deviation minimization**: lower and upper medians `lowerMedian`
   and `upperMedian` defined via `TauCeti.orderStatistic` on `x : Fin m → ℝ` (`0 < m`), convexity
   of `t ↦ ∑ j, |x j - t|`, constancy and global minimization on the median interval
   `[lowerMedian hm x, upperMedian hm x]`, and quantitative slope growth bounds for odd and even
   tuple lengths via `Fin.rev` pairing.
2. **Zero-augmented row median `t_i` and reduced radius `r_i`**: the diagonal-zeroed row
   `zeroAugRow`, its medians `rowZeroMedian` and `rowZeroUpperMedian`, the reduced radius
   `reducedGershgorinRadius`, minimization over all real shifts, constancy on the median interval,
   nonnegativity, and comparison `r_i ≤ R_i` with `Matrix.offDiagRowSum`.
3. **Off-diagonal row median `t_i^*`, median interval `J_i`, and radius `r_i^*`**: `offDiagTuple`,
   `offDiagLowerMedian`, `offDiagUpperMedian`, `offDiagMedianInterval`, and `offDiagReducedRadius`
   for `2 ≤ n`, constancy of the off-diagonal `ℓ₁` deviation across `J_i`, global minimization, and
   `r_i^* ≤ r_i`.
4. **Real-case shift reduction**: equivalence between existence of a shift `c` making row `i`
   strictly diagonally dominant at `μ` and strict dominance at `t_i^*` when `n` is even (for both
   real and complex shifts `c` and complex `μ`), or at one of the two endpoints of `J_i` when `n`
   is odd (both for real shifts `c : ℝ` with complex `μ : ℂ`, and for complex shifts `c : ℂ` with
   real `μ : ℝ`; an explicit `5 × 5` witness records that a non-real shift `c : ℂ` can beat both
   real endpoints when `n` is odd and `μ` is non-real).
5. **Bounded zero-sum off-diagonal dot-product estimate**: for any `t : Fin n → ℂ` with
   `∑ j, t j = 0` and `∀ j, ‖t j‖ ≤ 1`, `‖∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * t j‖ ≤ r_i`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2109_09000`:

- `lowerMedian`, `lowerMedian_def`, `upperMedian`, `upperMedian_def`, `lowerMedian_const`,
  `upperMedian_const`, `lowerMedian_le_upperMedian`, `lowerMedian_eq_upperMedian_of_odd`,
  `convexOn_sum_abs_sub`, `sum_abs_sub_eq_of_mem_Icc`, `sum_abs_sub_const_on_Icc`,
  `sum_abs_sub_le_of_mem_Icc`, `sum_abs_sub_lowerMedian_le`, `sum_abs_sub_upperMedian_le`,
  `sum_abs_sub_lowerMedian_add_norm_le_of_odd`, `sum_abs_sub_lowerMedian_add_abs_le_of_odd`,
  `sum_abs_sub_upperMedian_add_sub_le`, `sum_abs_sub_lowerMedian_add_sub_le`,
  `sum_abs_sub_upperMedian_add_two_mul_le_of_even`,
  `sum_abs_sub_lowerMedian_add_two_mul_le_of_even`.
- `zeroAugRow`, `zeroAugRow_def`, `zeroAugRow_self`, `zeroAugRow_of_ne`, `rowZeroMedian`,
  `rowZeroMedian_def`, `rowZeroUpperMedian`, `rowZeroUpperMedian_def`,
  `rowZeroMedian_le_rowZeroUpperMedian`, `reducedGershgorinRadius`, `reducedGershgorinRadius_def`,
  `sum_abs_zeroAugRow_sub`, `reducedGershgorinRadius_eq_sum_zeroAugRow`,
  `reducedGershgorinRadius_le_abs_add_sum`, `abs_add_sum_eq_reducedGershgorinRadius_of_mem_Icc`,
  `reducedGershgorinRadius_nonneg`, `reducedGershgorinRadius_le_offDiagRowSum`.
- `offDiagTuple`, `offDiagTuple_def`, `sum_offDiagTuple`, `offDiagLowerMedian`,
  `offDiagLowerMedian_def`, `offDiagUpperMedian`, `offDiagUpperMedian_def`,
  `offDiagMedianInterval`, `offDiagMedianInterval_def`, `offDiagReducedRadius`,
  `offDiagReducedRadius_def`, `offDiagLowerMedian_le_offDiagUpperMedian`,
  `offDiagLowerMedian_mem_offDiagMedianInterval`, `offDiagUpperMedian_mem_offDiagMedianInterval`,
  `offDiagLowerMedian_eq_offDiagUpperMedian_of_even`, `sum_abs_sub_eq_offDiagReducedRadius_of_mem`,
  `offDiagReducedRadius_le_sum_abs_sub`, `offDiagReducedRadius_nonneg`,
  `offDiagReducedRadius_le_reducedGershgorinRadius`, `offDiagReducedRadius_le_offDiagRowSum`.
- `exists_complex_shifted_diag_dom_iff_of_even`, `exists_real_shifted_diag_dom_iff_of_even`,
  `exists_real_shifted_diag_dom_real_iff_of_even`, `exists_real_shifted_diag_dom_iff_of_odd`,
  `exists_real_shifted_diag_dom_real_iff_of_odd`,
  `exists_complex_shifted_diag_dom_real_iff_of_odd`, `exists_real_shifted_diag_dom_iff`,
  `exists_odd_complex_shift_not_endpoint`.
- `norm_offDiag_dot_le_reducedGershgorinRadius`.

## Source correspondence

- `Gersh2022Oct.tex` (`arXiv:2109.09000`):
  - Section 1 (`line 161`, zero-augmented median $t_i$ and radius $r_i$): `zeroAugRow`,
    `rowZeroMedian`, `rowZeroUpperMedian`, `reducedGershgorinRadius`,
    `reducedGershgorinRadius_eq_sum_zeroAugRow`, `reducedGershgorinRadius_le_abs_add_sum`,
    `abs_add_sum_eq_reducedGershgorinRadius_of_mem_Icc`, `reducedGershgorinRadius_le_offDiagRowSum`.
  - Section 1 (`lines 196, 202`, off-diagonal median $t_i^*$, radius $r_i^*$, and $r_i^* \le r_i$):
    `offDiagTuple`, `offDiagLowerMedian`, `offDiagUpperMedian`, `offDiagMedianInterval`,
    `offDiagReducedRadius`, `offDiagReducedRadius_le_reducedGershgorinRadius`.
  - Section 3 (`\label{sec:real}`, `lines 239–240`, convexity and median minimization of
    $f(t) = \sum_{j \ne i} |a_{i,j} - t|$ and constancy on $J$): `convexOn_sum_abs_sub`,
    `sum_abs_sub_eq_of_mem_Icc`, `sum_abs_sub_const_on_Icc`, `sum_abs_sub_lowerMedian_le`,
    `sum_abs_sub_eq_offDiagReducedRadius_of_mem`, `offDiagReducedRadius_le_sum_abs_sub`.
  - Section 3, Claim 3.1 (`\label{cl:real}`, `lines 241–258`):
    `exists_complex_shifted_diag_dom_iff_of_even`, `exists_real_shifted_diag_dom_iff_of_even`,
    `exists_real_shifted_diag_dom_real_iff_of_even`, `exists_real_shifted_diag_dom_iff_of_odd`,
    `exists_real_shifted_diag_dom_real_iff_of_odd`,
    `exists_complex_shifted_diag_dom_real_iff_of_odd`, `exists_real_shifted_diag_dom_iff`,
    `exists_odd_complex_shift_not_endpoint`.
  - Section 5, Lemma 5.2 (`\label{l:basic}`, `lines 324, 337–349`):
    `norm_offDiag_dot_le_reducedGershgorinRadius`.
-/

public section

namespace Papers.arxiv_2109_09000

open Matrix

/-! ### Sorted tuple medians and `ℓ₁`-deviation minimization -/

section Medians

variable {m : ℕ}

/-- The lower median of a nonempty tuple `x : Fin m → ℝ`, defined as the `(m - 1) / 2`-th order
statistic `TauCeti.orderStatistic ⟨(m - 1) / 2, _⟩ x`. -/
noncomputable def lowerMedian (hm : 0 < m) (x : Fin m → ℝ) : ℝ :=
  TauCeti.orderStatistic ⟨(m - 1) / 2, by omega⟩ x

/-- Definitional expansion of `lowerMedian`. -/
theorem lowerMedian_def (hm : 0 < m) (x : Fin m → ℝ) :
    lowerMedian hm x = TauCeti.orderStatistic ⟨(m - 1) / 2, by omega⟩ x := by rfl

/-- The upper median of a nonempty tuple `x : Fin m → ℝ`, defined as the `(m / 2)`-th order
statistic `TauCeti.orderStatistic ⟨m / 2, _⟩ x`. -/
noncomputable def upperMedian (hm : 0 < m) (x : Fin m → ℝ) : ℝ :=
  TauCeti.orderStatistic ⟨m / 2, by omega⟩ x

/-- Definitional expansion of `upperMedian`. -/
theorem upperMedian_def (hm : 0 < m) (x : Fin m → ℝ) :
    upperMedian hm x = TauCeti.orderStatistic ⟨m / 2, by omega⟩ x := by rfl

/-- The lower median of a constant tuple `fun _ ↦ c` is `c`. -/
@[simp]
theorem lowerMedian_const (hm : 0 < m) (c : ℝ) : lowerMedian hm (fun _ ↦ c) = c := by
  simp [lowerMedian_def, TauCeti.orderStatistic_def]

/-- The upper median of a constant tuple `fun _ ↦ c` is `c`. -/
@[simp]
theorem upperMedian_const (hm : 0 < m) (c : ℝ) : upperMedian hm (fun _ ↦ c) = c := by
  simp [upperMedian_def, TauCeti.orderStatistic_def]

/-- For any nonempty tuple `x : Fin m → ℝ`, the lower median is at most the upper median. -/
theorem lowerMedian_le_upperMedian (hm : 0 < m) (x : Fin m → ℝ) :
    lowerMedian hm x ≤ upperMedian hm x := by
  rw [lowerMedian_def, upperMedian_def, TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort x (Fin.mk_le_mk.mpr (by omega))

/-- When `m` is odd, the lower and upper medians of `x : Fin m → ℝ` coincide. -/
theorem lowerMedian_eq_upperMedian_of_odd (hm : 0 < m) (x : Fin m → ℝ) (hodd : Odd m) :
    lowerMedian hm x = upperMedian hm x := by
  obtain ⟨k, rfl⟩ := hodd
  have hidx :
      (⟨(2 * k + 1 - 1) / 2, by omega⟩ : Fin (2 * k + 1)) = ⟨(2 * k + 1) / 2, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  simp only [lowerMedian_def, upperMedian_def, hidx]

/-- For any tuple `x : Fin m → ℝ`, the `ℓ₁`-deviation function `t ↦ ∑ j : Fin m, |x j - t|` is
convex on `ℝ`. -/
theorem convexOn_sum_abs_sub (x : Fin m → ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ ∑ j : Fin m, |x j - t|) := by
  refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hlin : x j - (u * a + v * b) = u * (x j - a) + v * (x j - b) := by
    calc
      x j - (u * a + v * b) = (u + v) * x j - (u * a + v * b) := by rw [huv, one_mul]
      _ = u * (x j - a) + v * (x j - b) := by ring
  calc
    |x j - (u * a + v * b)| = |u * (x j - a) + v * (x j - b)| := by rw [hlin]
    _ ≤ |u * (x j - a)| + |v * (x j - b)| := abs_add_le _ _
    _ = u * |x j - a| + v * |x j - b| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]

private lemma sum_comp_sort {M : Type*} [AddCommMonoid M] (x : Fin m → ℝ) (F : ℝ → M) :
    (∑ j : Fin m, F ((x ∘ Tuple.sort x) j)) = ∑ j : Fin m, F (x j) :=
  Equiv.sum_comp (Tuple.sort x) fun j ↦ F (x j)

private lemma sum_comp_rev {M : Type*} [AddCommMonoid M] (f : Fin m → M) :
    (∑ j : Fin m, f (Fin.rev j)) = ∑ j : Fin m, f j :=
  Equiv.sum_comp Fin.revPerm f

private lemma rev_lowerMedian_idx (hm : 0 < m) :
    Fin.rev (⟨(m - 1) / 2, by omega⟩ : Fin m) = ⟨m / 2, by omega⟩ :=
  Fin.ext (by simp [Fin.rev]; omega)

private lemma abs_sub_add_rev_eq_of_mem_Icc (hm : 0 < m) (x : Fin m → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (lowerMedian hm x) (upperMedian hm x)) (j : Fin m) :
    |(x ∘ Tuple.sort x) j - t| + |(x ∘ Tuple.sort x) (Fin.rev j) - t| =
      |(x ∘ Tuple.sort x) j - (x ∘ Tuple.sort x) (Fin.rev j)| := by
  let b : Fin m → ℝ := x ∘ Tuple.sort x
  let k₁ : Fin m := ⟨(m - 1) / 2, by omega⟩
  let k₂ : Fin m := ⟨m / 2, by omega⟩
  have hmono : Monotone b := Tuple.monotone_sort x
  rw [lowerMedian_def, upperMedian_def, TauCeti.orderStatistic_def,
    TauCeti.orderStatistic_def] at ht
  rcases ht with ⟨ht₁, ht₂⟩
  change b k₁ ≤ t at ht₁
  change t ≤ b k₂ at ht₂
  change |b j - t| + |b (Fin.rev j) - t| = |b j - b (Fin.rev j)|
  have hj_cases : j.val ≤ (m - 1) / 2 ∨ m / 2 ≤ j.val := by omega
  rcases hj_cases with hle | hge
  · have hj₁ : b j ≤ b k₁ := hmono (Fin.mk_le_mk.mpr hle)
    have hj₂ : b k₂ ≤ b (Fin.rev j) := hmono (show k₂ ≤ Fin.rev j by simp [k₂, Fin.rev]; omega)
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    ring
  · have hj₁ : b k₂ ≤ b j := hmono (Fin.mk_le_mk.mpr hge)
    have hj₂ : b (Fin.rev j) ≤ b k₁ := hmono (show Fin.rev j ≤ k₁ by simp [k₁, Fin.rev]; omega)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    ring

/-- For every `t` in the median interval `[lowerMedian hm x, upperMedian hm x]`,
twice the `ℓ₁` deviation `∑ j, |x j - t|` equals the paired sorted spread
`∑ j, |(x ∘ Tuple.sort x) j - (x ∘ Tuple.sort x) (Fin.rev j)|`. -/
theorem sum_abs_sub_eq_of_mem_Icc (hm : 0 < m) (x : Fin m → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (lowerMedian hm x) (upperMedian hm x)) :
    2 * ∑ j : Fin m, |x j - t| =
      ∑ j : Fin m, |(x ∘ Tuple.sort x) j - (x ∘ Tuple.sort x) (Fin.rev j)| := by
  have hsum : (∑ j : Fin m, (|(x ∘ Tuple.sort x) j - t| + |(x ∘ Tuple.sort x) (Fin.rev j) - t|)) =
      2 * ∑ j : Fin m, |x j - t| := by
    rw [Finset.sum_add_distrib, sum_comp_rev (fun j ↦ |(x ∘ Tuple.sort x) j - t|),
      sum_comp_sort x (fun r ↦ |r - t|), two_mul]
  rw [← hsum]
  exact Finset.sum_congr rfl fun j _ ↦ abs_sub_add_rev_eq_of_mem_Icc hm x ht j

/-- The `ℓ₁` deviation `t ↦ ∑ j : Fin m, |x j - t|` is constant on the median interval
`[lowerMedian hm x, upperMedian hm x]`. -/
theorem sum_abs_sub_const_on_Icc (hm : 0 < m) (x : Fin m → ℝ) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (lowerMedian hm x) (upperMedian hm x))
    (ht₂ : t₂ ∈ Set.Icc (lowerMedian hm x) (upperMedian hm x)) :
    (∑ j : Fin m, |x j - t₁|) = ∑ j : Fin m, |x j - t₂| := by
  have h₁ := sum_abs_sub_eq_of_mem_Icc hm x ht₁
  have h₂ := sum_abs_sub_eq_of_mem_Icc hm x ht₂
  linarith

private lemma two_mul_sum_abs_sub_add_defect_le (hm : 0 < m) (x : Fin m → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (lowerMedian hm x) (upperMedian hm x)) {g : ℝ → ℝ}
    (hg : ∀ a b : ℝ, |a - b| ≤ g a + g b) (S : Finset (Fin m)) :
    2 * (∑ j : Fin m, |x j - t|) +
        (∑ j ∈ S, (g ((x ∘ Tuple.sort x) j) + g ((x ∘ Tuple.sort x) (Fin.rev j)) -
          |(x ∘ Tuple.sort x) j - (x ∘ Tuple.sort x) (Fin.rev j)|)) ≤
      2 * ∑ j : Fin m, g (x j) := by
  let b : Fin m → ℝ := x ∘ Tuple.sort x
  have hsplit₁ := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (Finset.subset_univ S)
    (f := fun j ↦ |b j - b (Fin.rev j)|)
  have hsplit₂ := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (Finset.subset_univ S)
    (f := fun j ↦ g (b j) + g (b (Fin.rev j)))
  have hsdiff : (∑ j ∈ Finset.univ \ S, |b j - b (Fin.rev j)|) ≤
      ∑ j ∈ Finset.univ \ S, (g (b j) + g (b (Fin.rev j))) :=
    Finset.sum_le_sum fun j _ ↦ hg (b j) (b (Fin.rev j))
  have honS : (∑ j ∈ S, |b j - b (Fin.rev j)|) +
      (∑ j ∈ S, (g (b j) + g (b (Fin.rev j)) - |b j - b (Fin.rev j)|)) =
      ∑ j ∈ S, (g (b j) + g (b (Fin.rev j))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ add_sub_cancel _ _
  have hdoub : (∑ j : Fin m, (g (b j) + g (b (Fin.rev j)))) = 2 * ∑ j : Fin m, g (x j) := by
    rw [Finset.sum_add_distrib, sum_comp_rev (fun j ↦ g (b j)), sum_comp_sort x g, two_mul]
  rw [sum_abs_sub_eq_of_mem_Icc hm x ht]
  linarith

private lemma abs_sub_le_abs_sub_add_abs_sub (y a b : ℝ) : |a - b| ≤ |a - y| + |b - y| := by
  have h : a - b = (a - y) - (b - y) := by ring
  rw [h]
  exact abs_sub _ _

/-- Every point `t` in the median interval `[lowerMedian hm x, upperMedian hm x]`
minimizes `y ↦ ∑ j : Fin m, |x j - y|` over all `y : ℝ`. -/
theorem sum_abs_sub_le_of_mem_Icc (hm : 0 < m) (x : Fin m → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (lowerMedian hm x) (upperMedian hm x)) (y : ℝ) :
    (∑ j : Fin m, |x j - t|) ≤ ∑ j : Fin m, |x j - y| := by
  have h := two_mul_sum_abs_sub_add_defect_le hm x ht (abs_sub_le_abs_sub_add_abs_sub y) ∅
  simp only [Finset.sum_empty, add_zero] at h
  linarith

/-- The lower median minimizes `y ↦ ∑ j : Fin m, |x j - y|` over all `y : ℝ`. -/
theorem sum_abs_sub_lowerMedian_le (hm : 0 < m) (x : Fin m → ℝ) (y : ℝ) :
    (∑ j : Fin m, |x j - lowerMedian hm x|) ≤ ∑ j : Fin m, |x j - y| :=
  sum_abs_sub_le_of_mem_Icc hm x ⟨le_rfl, lowerMedian_le_upperMedian hm x⟩ y

/-- The upper median minimizes `y ↦ ∑ j : Fin m, |x j - y|` over all `y : ℝ`. -/
theorem sum_abs_sub_upperMedian_le (hm : 0 < m) (x : Fin m → ℝ) (y : ℝ) :
    (∑ j : Fin m, |x j - upperMedian hm x|) ≤ ∑ j : Fin m, |x j - y| :=
  sum_abs_sub_le_of_mem_Icc hm x ⟨lowerMedian_le_upperMedian hm x, le_rfl⟩ y

/-- When `m` is odd, for every complex shift `z : ℂ`, the complex `ℓ₁` deviation of `x` from `z`
exceeds its minimum real `ℓ₁` deviation at `lowerMedian hm x` by at least
`‖(lowerMedian hm x : ℂ) - z‖`. -/
theorem sum_abs_sub_lowerMedian_add_norm_le_of_odd (hm : 0 < m) (x : Fin m → ℝ) (hodd : Odd m)
    (z : ℂ) :
    (∑ j : Fin m, |x j - lowerMedian hm x|) + ‖(lowerMedian hm x : ℂ) - z‖ ≤
      ∑ j : Fin m, ‖(x j : ℂ) - z‖ := by
  let k₀ : Fin m := ⟨(m - 1) / 2, by omega⟩
  have hrev : Fin.rev k₀ = k₀ := by
    dsimp only [k₀]
    rw [rev_lowerMedian_idx hm]
    obtain ⟨q, rfl⟩ := hodd
    exact Fin.ext (by dsimp; omega)
  have htri : ∀ a b : ℝ, |a - b| ≤ ‖(a : ℂ) - z‖ + ‖(b : ℂ) - z‖ := fun a b ↦ by
    calc
      |a - b| = ‖((a - b : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖((a : ℂ) - z) - ((b : ℂ) - z)‖ := by push_cast; ring_nf
      _ ≤ ‖(a : ℂ) - z‖ + ‖(b : ℂ) - z‖ := norm_sub_le _ _
  have h := two_mul_sum_abs_sub_add_defect_le hm x ⟨le_rfl, lowerMedian_le_upperMedian hm x⟩ htri
    {k₀}
  simp only [Finset.sum_singleton, hrev, sub_self, abs_zero, sub_zero] at h
  dsimp only [Function.comp_apply, k₀] at h
  rw [← TauCeti.orderStatistic_def ⟨(m - 1) / 2, by omega⟩ x, ← lowerMedian_def hm x] at h
  linarith

/-- When `m` is odd, for every `y : ℝ`, the `ℓ₁` deviation of `x` from `y` exceeds its minimum at
`lowerMedian hm x` by at least `|y - lowerMedian hm x|`. -/
theorem sum_abs_sub_lowerMedian_add_abs_le_of_odd (hm : 0 < m) (x : Fin m → ℝ) (hodd : Odd m)
    (y : ℝ) :
    (∑ j : Fin m, |x j - lowerMedian hm x|) + |y - lowerMedian hm x| ≤
      ∑ j : Fin m, |x j - y| := by
  have h := sum_abs_sub_lowerMedian_add_norm_le_of_odd hm x hodd (y : ℂ)
  have hnorm : ∀ a : ℝ, ‖(a : ℂ) - (y : ℂ)‖ = |a - y| := fun a ↦ by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simp only [hnorm] at h
  rwa [abs_sub_comm] at h

/-- For any nonempty tuple `x : Fin m → ℝ` and `y ≥ upperMedian hm x`, the `ℓ₁` deviation of `x`
at `y` exceeds its value at `upperMedian hm x` by at least `y - upperMedian hm x`. -/
theorem sum_abs_sub_upperMedian_add_sub_le (hm : 0 < m) (x : Fin m → ℝ) (y : ℝ)
    (hy : upperMedian hm x ≤ y) :
    (∑ j : Fin m, |x j - upperMedian hm x|) + (y - upperMedian hm x) ≤
      ∑ j : Fin m, |x j - y| := by
  have hle : lowerMedian hm x ≤ upperMedian hm x := lowerMedian_le_upperMedian hm x
  have h := two_mul_sum_abs_sub_add_defect_le hm x ⟨hle, le_rfl⟩
    (abs_sub_le_abs_sub_add_abs_sub y) {⟨(m - 1) / 2, by omega⟩}
  rw [Finset.sum_singleton, rev_lowerMedian_idx hm] at h
  dsimp only [Function.comp_apply] at h
  rw [← TauCeti.orderStatistic_def ⟨(m - 1) / 2, by omega⟩ x,
    ← TauCeti.orderStatistic_def ⟨m / 2, by omega⟩ x, ← lowerMedian_def hm x,
    ← upperMedian_def hm x] at h
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h
  linarith

/-- For any nonempty tuple `x : Fin m → ℝ` and `y ≤ lowerMedian hm x`, the `ℓ₁` deviation of `x`
at `y` exceeds its value at `lowerMedian hm x` by at least `lowerMedian hm x - y`. -/
theorem sum_abs_sub_lowerMedian_add_sub_le (hm : 0 < m) (x : Fin m → ℝ) (y : ℝ)
    (hy : y ≤ lowerMedian hm x) :
    (∑ j : Fin m, |x j - lowerMedian hm x|) + (lowerMedian hm x - y) ≤
      ∑ j : Fin m, |x j - y| := by
  have hle : lowerMedian hm x ≤ upperMedian hm x := lowerMedian_le_upperMedian hm x
  have h := two_mul_sum_abs_sub_add_defect_le hm x ⟨le_rfl, hle⟩
    (abs_sub_le_abs_sub_add_abs_sub y) {⟨(m - 1) / 2, by omega⟩}
  rw [Finset.sum_singleton, rev_lowerMedian_idx hm] at h
  dsimp only [Function.comp_apply] at h
  rw [← TauCeti.orderStatistic_def ⟨(m - 1) / 2, by omega⟩ x,
    ← TauCeti.orderStatistic_def ⟨m / 2, by omega⟩ x, ← lowerMedian_def hm x,
    ← upperMedian_def hm x] at h
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)] at h
  linarith

/-- When `m` is positive and even, the right slope above `upperMedian hm x` is at least `2`:
for `y ≥ upperMedian hm x`, `∑ j, |x j - y|` exceeds its minimum by at least
`2 * (y - upperMedian hm x)`. -/
theorem sum_abs_sub_upperMedian_add_two_mul_le_of_even (hm : 0 < m) (x : Fin m → ℝ)
    (heven : Even m) (y : ℝ) (hy : upperMedian hm x ≤ y) :
    (∑ j : Fin m, |x j - upperMedian hm x|) + 2 * (y - upperMedian hm x) ≤
      ∑ j : Fin m, |x j - y| := by
  let k₁ : Fin m := ⟨(m - 1) / 2, by omega⟩
  let k₂ : Fin m := ⟨m / 2, by omega⟩
  have hk₁₂ : k₁ ≠ k₂ := by
    obtain ⟨q, hq⟩ := heven
    intro h
    have hval := congr_arg Fin.val h
    dsimp [k₁, k₂] at hval
    omega
  have hrev₁ : Fin.rev k₁ = k₂ := Fin.ext (by dsimp [k₁, k₂, Fin.rev]; omega)
  have hrev₂ : Fin.rev k₂ = k₁ := Fin.ext (by dsimp [k₁, k₂, Fin.rev]; omega)
  have hle : lowerMedian hm x ≤ upperMedian hm x := lowerMedian_le_upperMedian hm x
  have h := two_mul_sum_abs_sub_add_defect_le hm x ⟨hle, le_rfl⟩
    (abs_sub_le_abs_sub_add_abs_sub y) {k₁, k₂}
  rw [Finset.sum_pair hk₁₂, hrev₁, hrev₂] at h
  change 2 * (∑ j : Fin m, |x j - upperMedian hm x|) +
      ((|(x ∘ Tuple.sort x) k₁ - y| + |(x ∘ Tuple.sort x) k₂ - y| -
          |(x ∘ Tuple.sort x) k₁ - (x ∘ Tuple.sort x) k₂|) +
        (|(x ∘ Tuple.sort x) k₂ - y| + |(x ∘ Tuple.sort x) k₁ - y| -
          |(x ∘ Tuple.sort x) k₂ - (x ∘ Tuple.sort x) k₁|)) ≤
    2 * ∑ j : Fin m, |x j - y| at h
  change 2 * (∑ j : Fin m, |x j - upperMedian hm x|) +
      ((|x (Tuple.sort x k₁) - y| + |x (Tuple.sort x k₂) - y| -
          |x (Tuple.sort x k₁) - x (Tuple.sort x k₂)|) +
        (|x (Tuple.sort x k₂) - y| + |x (Tuple.sort x k₁) - y| -
          |x (Tuple.sort x k₂) - x (Tuple.sort x k₁)|)) ≤
    2 * ∑ j : Fin m, |x j - y| at h
  rw [← TauCeti.orderStatistic_def k₁ x, ← TauCeti.orderStatistic_def k₂ x,
    ← lowerMedian_def hm x, ← upperMedian_def hm x] at h
  rw [abs_of_nonpos (show lowerMedian hm x - y ≤ 0 by linarith),
    abs_of_nonpos (show upperMedian hm x - y ≤ 0 by linarith),
    abs_of_nonpos (show lowerMedian hm x - upperMedian hm x ≤ 0 by linarith),
    abs_of_nonneg (show 0 ≤ upperMedian hm x - lowerMedian hm x by linarith)] at h
  linarith

/-- When `m` is positive and even, the left slope below `lowerMedian hm x` is at most `-2`:
for `y ≤ lowerMedian hm x`, `∑ j, |x j - y|` exceeds its minimum by at least
`2 * (lowerMedian hm x - y)`. -/
theorem sum_abs_sub_lowerMedian_add_two_mul_le_of_even (hm : 0 < m) (x : Fin m → ℝ)
    (heven : Even m) (y : ℝ) (hy : y ≤ lowerMedian hm x) :
    (∑ j : Fin m, |x j - lowerMedian hm x|) + 2 * (lowerMedian hm x - y) ≤
      ∑ j : Fin m, |x j - y| := by
  let k₁ : Fin m := ⟨(m - 1) / 2, by omega⟩
  let k₂ : Fin m := ⟨m / 2, by omega⟩
  have hk₁₂ : k₁ ≠ k₂ := by
    obtain ⟨q, hq⟩ := heven
    intro h
    have hval := congr_arg Fin.val h
    dsimp [k₁, k₂] at hval
    omega
  have hrev₁ : Fin.rev k₁ = k₂ := Fin.ext (by dsimp [k₁, k₂, Fin.rev]; omega)
  have hrev₂ : Fin.rev k₂ = k₁ := Fin.ext (by dsimp [k₁, k₂, Fin.rev]; omega)
  have hle : lowerMedian hm x ≤ upperMedian hm x := lowerMedian_le_upperMedian hm x
  have h := two_mul_sum_abs_sub_add_defect_le hm x ⟨le_rfl, hle⟩
    (abs_sub_le_abs_sub_add_abs_sub y) {k₁, k₂}
  rw [Finset.sum_pair hk₁₂, hrev₁, hrev₂] at h
  change 2 * (∑ j : Fin m, |x j - lowerMedian hm x|) +
      ((|x (Tuple.sort x k₁) - y| + |x (Tuple.sort x k₂) - y| -
          |x (Tuple.sort x k₁) - x (Tuple.sort x k₂)|) +
        (|x (Tuple.sort x k₂) - y| + |x (Tuple.sort x k₁) - y| -
          |x (Tuple.sort x k₂) - x (Tuple.sort x k₁)|)) ≤
    2 * ∑ j : Fin m, |x j - y| at h
  rw [← TauCeti.orderStatistic_def k₁ x, ← TauCeti.orderStatistic_def k₂ x,
    ← lowerMedian_def hm x, ← upperMedian_def hm x] at h
  rw [abs_of_nonneg (show 0 ≤ lowerMedian hm x - y by linarith),
    abs_of_nonneg (show 0 ≤ upperMedian hm x - y by linarith),
    abs_of_nonpos (show lowerMedian hm x - upperMedian hm x ≤ 0 by linarith),
    abs_of_nonneg (show 0 ≤ upperMedian hm x - lowerMedian hm x by linarith)] at h
  linarith

end Medians

/-! ### Zero-augmented row median `t_i` and reduced Gershgorin radius `r_i` -/

section ZeroAugmentedRow

variable {n : ℕ}

/-- Row `i` of a real `n × n` matrix `A` with its diagonal entry `A i i` replaced by `0`. -/
def zeroAugRow (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : Fin n → ℝ :=
  Function.update (A i) i 0

/-- Definitional expansion of `zeroAugRow`. -/
theorem zeroAugRow_def (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    zeroAugRow A i = Function.update (A i) i 0 := by rfl

/-- The `i`-th entry of `zeroAugRow A i` is `0`. -/
@[simp, grind =]
theorem zeroAugRow_self (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    zeroAugRow A i i = 0 := by
  simp [zeroAugRow_def]

/-- Off the diagonal (`j ≠ i`), `zeroAugRow A i j` agrees with `A i j`. -/
@[simp, grind =]
theorem zeroAugRow_of_ne (A : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hij : j ≠ i) :
    zeroAugRow A i j = A i j := by
  simp [zeroAugRow_def, hij]

/-- The lower median `t_i` of the zero-augmented `i`-th row `(A_{i,1}, ..., 0, ..., A_{i,n})` of a
real `n × n` matrix `A`. -/
noncomputable def rowZeroMedian (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  lowerMedian i.pos (zeroAugRow A i)

/-- Definitional expansion of `rowZeroMedian`. -/
theorem rowZeroMedian_def (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    rowZeroMedian A i = lowerMedian i.pos (zeroAugRow A i) := by rfl

/-- The upper median of the zero-augmented `i`-th row of a real `n × n` matrix `A`. -/
noncomputable def rowZeroUpperMedian (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  upperMedian i.pos (zeroAugRow A i)

/-- Definitional expansion of `rowZeroUpperMedian`. -/
theorem rowZeroUpperMedian_def (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    rowZeroUpperMedian A i = upperMedian i.pos (zeroAugRow A i) := by rfl

/-- For every row `i` of `A`, `rowZeroMedian A i ≤ rowZeroUpperMedian A i`. -/
theorem rowZeroMedian_le_rowZeroUpperMedian (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    rowZeroMedian A i ≤ rowZeroUpperMedian A i :=
  lowerMedian_le_upperMedian i.pos (zeroAugRow A i)

/-- The reduced Gershgorin radius `r_i = |t_i| + ∑_{j ≠ i} |A_{i,j} - t_i|` of row `i` of a real
`n × n` matrix `A`, where `t_i = rowZeroMedian A i`. -/
noncomputable def reducedGershgorinRadius (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  |rowZeroMedian A i| + ∑ j ∈ Finset.univ.erase i, |A i j - rowZeroMedian A i|

/-- Definitional expansion of `reducedGershgorinRadius`. -/
theorem reducedGershgorinRadius_def (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    reducedGershgorinRadius A i =
      |rowZeroMedian A i| + ∑ j ∈ Finset.univ.erase i, |A i j - rowZeroMedian A i| := by rfl

/-- For any `x : ℝ`, the `ℓ₁` deviation of `zeroAugRow A i` from `x` equals
`|x| + ∑ j ∈ Finset.univ.erase i, |A i j - x|`. -/
theorem sum_abs_zeroAugRow_sub (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (x : ℝ) :
    (∑ j : Fin n, |zeroAugRow A i j - x|) = |x| + ∑ j ∈ Finset.univ.erase i, |A i j - x| := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ |zeroAugRow A i j - x|) (Finset.mem_univ i),
    zeroAugRow_self, zero_sub, abs_neg]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [zeroAugRow_of_ne A (Finset.mem_erase.mp hj).1]

/-- The reduced Gershgorin radius `reducedGershgorinRadius A i` equals the `ℓ₁` deviation of
`zeroAugRow A i` at `rowZeroMedian A i`. -/
theorem reducedGershgorinRadius_eq_sum_zeroAugRow (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    reducedGershgorinRadius A i = ∑ j : Fin n, |zeroAugRow A i j - rowZeroMedian A i| :=
  (sum_abs_zeroAugRow_sub A i (rowZeroMedian A i)).symm

/-- For every `x : ℝ`, `reducedGershgorinRadius A i ≤ |x| + ∑ j ∈ Finset.univ.erase i, |A i j - x|`.
-/
theorem reducedGershgorinRadius_le_abs_add_sum (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (x : ℝ) :
    reducedGershgorinRadius A i ≤ |x| + ∑ j ∈ Finset.univ.erase i, |A i j - x| := by
  rw [reducedGershgorinRadius_eq_sum_zeroAugRow, ← sum_abs_zeroAugRow_sub, rowZeroMedian_def]
  exact sum_abs_sub_lowerMedian_le i.pos (zeroAugRow A i) x

/-- For every `t` in `[rowZeroMedian A i, rowZeroUpperMedian A i]`,
`|t| + ∑ j ∈ Finset.univ.erase i, |A i j - t| = reducedGershgorinRadius A i`. -/
theorem abs_add_sum_eq_reducedGershgorinRadius_of_mem_Icc (A : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) {t : ℝ} (ht : t ∈ Set.Icc (rowZeroMedian A i) (rowZeroUpperMedian A i)) :
    |t| + ∑ j ∈ Finset.univ.erase i, |A i j - t| = reducedGershgorinRadius A i := by
  rw [← sum_abs_zeroAugRow_sub, reducedGershgorinRadius_eq_sum_zeroAugRow]
  exact sum_abs_sub_const_on_Icc i.pos (zeroAugRow A i) ht
    ⟨le_rfl, rowZeroMedian_le_rowZeroUpperMedian A i⟩

/-- Every reduced Gershgorin radius `reducedGershgorinRadius A i` is nonnegative. -/
theorem reducedGershgorinRadius_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    0 ≤ reducedGershgorinRadius A i := by
  rw [reducedGershgorinRadius_eq_sum_zeroAugRow]
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Every reduced Gershgorin radius `reducedGershgorinRadius A i` is at most the classical
off-diagonal row sum `A.offDiagRowSum i`. -/
theorem reducedGershgorinRadius_le_offDiagRowSum (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    reducedGershgorinRadius A i ≤ A.offDiagRowSum i := by
  simpa [offDiagRowSum_def, Real.norm_eq_abs] using reducedGershgorinRadius_le_abs_add_sum A i 0

end ZeroAugmentedRow

/-! ### Off-diagonal row median `t_i^*`, median interval `J_i`, and radius `r_i^*` -/

section OffDiagMedian

variable {n : ℕ}

/-- The `(n - 1)`-tuple of off-diagonal entries of row `i` of `A : Matrix (Fin n) (Fin n) ℝ`,
indexed in increasing column order via `Finset.orderIsoOfFin` on `Finset.univ.erase i`. -/
def offDiagTuple (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : Fin (n - 1) → ℝ :=
  fun k ↦ A i (((Finset.univ.erase i).orderIsoOfFin (by simp)) k)

/-- Definitional expansion of `offDiagTuple`. -/
theorem offDiagTuple_def (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    offDiagTuple A i = fun k ↦ A i (((Finset.univ.erase i).orderIsoOfFin (by simp)) k) := by rfl

/-- Summing any function `g` into an additive commutative monoid over `offDiagTuple A i` agrees
with summing `g (A i j)` over `j ∈ Finset.univ.erase i`. -/
theorem sum_offDiagTuple {M : Type*} [AddCommMonoid M] (A : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (g : ℝ → M) :
    (∑ k : Fin (n - 1), g (offDiagTuple A i k)) = ∑ j ∈ Finset.univ.erase i, g (A i j) := by
  let e : Fin (n - 1) ≃ ↥(Finset.univ.erase i) :=
    ((Finset.univ.erase i).orderIsoOfFin (by simp)).toEquiv
  calc
    (∑ k : Fin (n - 1), g (offDiagTuple A i k))
      = ∑ k : Fin (n - 1), g (A i (e k).1) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [offDiagTuple_def]
        rfl
    _ = ∑ j : ↥(Finset.univ.erase i), g (A i j.1) := e.sum_comp fun j ↦ g (A i j.1)
    _ = ∑ j ∈ Finset.univ.erase i, g (A i j) :=
      Finset.sum_coe_sort (Finset.univ.erase i) (fun j ↦ g (A i j))

/-- The lower median `t_i^-` of the `(n - 1)` off-diagonal entries of row `i` of a real `n × n`
matrix `A` (`2 ≤ n`); when `n` is even this is the unique off-diagonal median `t_i^*`. -/
noncomputable def offDiagLowerMedian (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n)
    (i : Fin n) : ℝ :=
  lowerMedian (by omega) (offDiagTuple A i)

/-- Definitional expansion of `offDiagLowerMedian`. -/
theorem offDiagLowerMedian_def (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n) (i : Fin n) :
    offDiagLowerMedian A hn i = lowerMedian (by omega) (offDiagTuple A i) := by rfl

/-- The upper median `t_i^+` of the `(n - 1)` off-diagonal entries of row `i` of a real `n × n`
matrix `A` (`2 ≤ n`). -/
noncomputable def offDiagUpperMedian (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n)
    (i : Fin n) : ℝ :=
  upperMedian (by omega) (offDiagTuple A i)

/-- Definitional expansion of `offDiagUpperMedian`. -/
theorem offDiagUpperMedian_def (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n) (i : Fin n) :
    offDiagUpperMedian A hn i = upperMedian (by omega) (offDiagTuple A i) := by rfl

/-- The compact median interval `J_i = [t_i^-, t_i^+]` of the off-diagonal entries of row `i` of
a real `n × n` matrix `A` (`2 ≤ n`). -/
noncomputable def offDiagMedianInterval (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n)
    (i : Fin n) : Set ℝ :=
  Set.Icc (offDiagLowerMedian A hn i) (offDiagUpperMedian A hn i)

/-- Definitional expansion of `offDiagMedianInterval`. -/
theorem offDiagMedianInterval_def (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n) (i : Fin n) :
    offDiagMedianInterval A hn i =
      Set.Icc (offDiagLowerMedian A hn i) (offDiagUpperMedian A hn i) := by rfl

/-- The off-diagonal reduced Gershgorin radius `r_i^* = ∑_{j ≠ i} |A_{i,j} - t_i^-|` of row `i`
of a real `n × n` matrix `A` (`2 ≤ n`). -/
noncomputable def offDiagReducedRadius (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n)
    (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, |A i j - offDiagLowerMedian A hn i|

/-- Definitional expansion of `offDiagReducedRadius`. -/
theorem offDiagReducedRadius_def (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n) (i : Fin n) :
    offDiagReducedRadius A hn i =
      ∑ j ∈ Finset.univ.erase i, |A i j - offDiagLowerMedian A hn i| := by rfl

/-- For `2 ≤ n`, the lower off-diagonal median of row `i` is at most the upper off-diagonal median.
-/
theorem offDiagLowerMedian_le_offDiagUpperMedian (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n)
    (i : Fin n) :
    offDiagLowerMedian A hn i ≤ offDiagUpperMedian A hn i :=
  lowerMedian_le_upperMedian (by omega) (offDiagTuple A i)

/-- The lower off-diagonal median `offDiagLowerMedian A hn i` belongs to
`offDiagMedianInterval A hn i`. -/
theorem offDiagLowerMedian_mem_offDiagMedianInterval (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n)
    (i : Fin n) :
    offDiagLowerMedian A hn i ∈ offDiagMedianInterval A hn i :=
  ⟨le_rfl, offDiagLowerMedian_le_offDiagUpperMedian A hn i⟩

/-- The upper off-diagonal median `offDiagUpperMedian A hn i` belongs to
`offDiagMedianInterval A hn i`. -/
theorem offDiagUpperMedian_mem_offDiagMedianInterval (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n)
    (i : Fin n) :
    offDiagUpperMedian A hn i ∈ offDiagMedianInterval A hn i :=
  ⟨offDiagLowerMedian_le_offDiagUpperMedian A hn i, le_rfl⟩

/-- When `n ≥ 2` is even, `n - 1` is odd, so the lower and upper off-diagonal medians coincide. -/
theorem offDiagLowerMedian_eq_offDiagUpperMedian_of_even (A : Matrix (Fin n) (Fin n) ℝ)
    (hn : 2 ≤ n) (heven : Even n) (i : Fin n) :
    offDiagLowerMedian A hn i = offDiagUpperMedian A hn i := by
  apply lowerMedian_eq_upperMedian_of_odd (by omega)
  obtain ⟨k, rfl⟩ := heven
  exact ⟨k - 1, by omega⟩

/-- For every `t ∈ offDiagMedianInterval A hn i`, the off-diagonal `ℓ₁` deviation
`∑ j ∈ Finset.univ.erase i, |A i j - t|` equals `offDiagReducedRadius A hn i`. -/
theorem sum_abs_sub_eq_offDiagReducedRadius_of_mem (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n)
    (i : Fin n) {t : ℝ} (ht : t ∈ offDiagMedianInterval A hn i) :
    ∑ j ∈ Finset.univ.erase i, |A i j - t| = offDiagReducedRadius A hn i := by
  rw [offDiagReducedRadius_def, ← sum_offDiagTuple A i (fun y ↦ |y - t|),
    ← sum_offDiagTuple A i (fun y ↦ |y - offDiagLowerMedian A hn i|)]
  exact sum_abs_sub_const_on_Icc (by omega) (offDiagTuple A i) ht
    (offDiagLowerMedian_mem_offDiagMedianInterval A hn i)

/-- For every `x : ℝ`, `offDiagReducedRadius A hn i ≤ ∑ j ∈ Finset.univ.erase i, |A i j - x|`. -/
theorem offDiagReducedRadius_le_sum_abs_sub (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n)
    (i : Fin n) (x : ℝ) :
    offDiagReducedRadius A hn i ≤ ∑ j ∈ Finset.univ.erase i, |A i j - x| := by
  rw [offDiagReducedRadius_def, ← sum_offDiagTuple A i (fun y ↦ |y - offDiagLowerMedian A hn i|),
    ← sum_offDiagTuple A i (fun y ↦ |y - x|), offDiagLowerMedian_def]
  exact sum_abs_sub_lowerMedian_le (by omega) (offDiagTuple A i) x

/-- Every off-diagonal reduced Gershgorin radius `offDiagReducedRadius A hn i` is nonnegative. -/
theorem offDiagReducedRadius_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n) (i : Fin n) :
    0 ≤ offDiagReducedRadius A hn i :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The off-diagonal reduced radius `r_i^*` is at most the zero-augmented reduced radius `r_i`. -/
theorem offDiagReducedRadius_le_reducedGershgorinRadius (A : Matrix (Fin n) (Fin n) ℝ)
    (hn : 2 ≤ n) (i : Fin n) :
    offDiagReducedRadius A hn i ≤ reducedGershgorinRadius A i := by
  have hle := offDiagReducedRadius_le_sum_abs_sub A hn i (rowZeroMedian A i)
  have habs : 0 ≤ |rowZeroMedian A i| := abs_nonneg _
  rw [reducedGershgorinRadius_def]
  linarith

/-- The off-diagonal reduced radius `r_i^*` is at most the classical off-diagonal row sum `R_i`. -/
theorem offDiagReducedRadius_le_offDiagRowSum (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n)
    (i : Fin n) :
    offDiagReducedRadius A hn i ≤ A.offDiagRowSum i :=
  (offDiagReducedRadius_le_reducedGershgorinRadius A hn i).trans
    (reducedGershgorinRadius_le_offDiagRowSum A i)

end OffDiagMedian

/-! ### Real-case shift reduction for shifted diagonal dominance -/

section RealShiftReduction

variable {n : ℕ}

private lemma complex_norm_sub_ofReal (a b : ℝ) : ‖(a : ℂ) - (b : ℂ)‖ = |a - b| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_sub_le_max_of_mem_Icc {z₀ : ℂ} {a b c r : ℝ} (hc : c ∈ Set.Icc a b)
    (ha : ‖z₀ - (a : ℂ)‖ ≤ r) (hb : ‖z₀ - (b : ℂ)‖ ≤ r) :
    ‖z₀ - (c : ℂ)‖ ≤ r := by
  rcases hc with ⟨hac, hcb⟩
  rcases eq_or_lt_of_le (hac.trans hcb) with rfl | hab
  · obtain rfl : a = c := le_antisymm hac hcb
    exact ha
  · let θ : ℝ := (c - a) / (b - a)
    have hθ₀ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hac) (sub_pos.mpr hab).le
    have hθ₁ : 0 ≤ 1 - θ := by
      have h1 : 1 - θ = (b - c) / (b - a) := by
        rw [one_sub_div (sub_ne_zero.mpr hab.ne')]
        ring
      rw [h1]
      exact div_nonneg (sub_nonneg.mpr hcb) (sub_pos.mpr hab).le
    have hc_comb : c = (1 - θ) * a + θ * b := by
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      dsimp [θ]
      field_simp [hne]
      ring
    have hz_comb : z₀ - (c : ℂ) = ((1 - θ : ℝ) : ℂ) * (z₀ - (a : ℂ)) +
        (θ : ℂ) * (z₀ - (b : ℂ)) := by
      rw [hc_comb]
      push_cast
      ring
    calc
      ‖z₀ - (c : ℂ)‖
        = ‖((1 - θ : ℝ) : ℂ) * (z₀ - (a : ℂ)) + (θ : ℂ) * (z₀ - (b : ℂ))‖ := by rw [hz_comb]
      _ ≤ ‖((1 - θ : ℝ) : ℂ) * (z₀ - (a : ℂ))‖ + ‖(θ : ℂ) * (z₀ - (b : ℂ))‖ := norm_add_le _ _
      _ = (1 - θ) * ‖z₀ - (a : ℂ)‖ + θ * ‖z₀ - (b : ℂ)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg hθ₁, abs_of_nonneg hθ₀]
      _ ≤ (1 - θ) * r + θ * r :=
        add_le_add (mul_le_mul_of_nonneg_left ha hθ₁) (mul_le_mul_of_nonneg_left hb hθ₀)
      _ = r := by ring

/-- When `n ≥ 2` is even, row `i` of a real `n × n` matrix `A` admits a complex shift `c : ℂ`
satisfying `∑_{j ≠ i} ‖A_{i,j} - c‖ < ‖A_{i,i} - c - μ‖` if and only if `c = t_i^*` satisfies the
inequality, i.e., `r_i^* < ‖A_{i,i} - t_i^* - μ‖`. -/
theorem exists_complex_shifted_diag_dom_iff_of_even (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n)
    (heven : Even n) (i : Fin n) (μ : ℂ) :
    (∃ c : ℂ, ∑ j ∈ Finset.univ.erase i, ‖(A i j : ℂ) - c‖ < ‖(A i i : ℂ) - c - μ‖) ↔
      offDiagReducedRadius A hn i < ‖(A i i : ℂ) - offDiagLowerMedian A hn i - μ‖ := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ⟨offDiagLowerMedian A hn i, ?_⟩⟩
  · have hodd : Odd (n - 1) := by
      obtain ⟨k, rfl⟩ := heven
      exact ⟨k - 1, by omega⟩
    have hlow : offDiagReducedRadius A hn i + ‖(offDiagLowerMedian A hn i : ℂ) - c‖ ≤
        ∑ j ∈ Finset.univ.erase i, ‖(A i j : ℂ) - c‖ := by
      rw [offDiagReducedRadius_def,
        ← sum_offDiagTuple A i (fun y ↦ |y - offDiagLowerMedian A hn i|),
        ← sum_offDiagTuple A i (fun y ↦ ‖(y : ℂ) - c‖), offDiagLowerMedian_def]
      exact sum_abs_sub_lowerMedian_add_norm_le_of_odd (by omega) (offDiagTuple A i) hodd c
    have htri : ‖(A i i : ℂ) - c - μ‖ ≤
        ‖(A i i : ℂ) - offDiagLowerMedian A hn i - μ‖ +
          ‖(offDiagLowerMedian A hn i : ℂ) - c‖ := by
      have hsplit : (A i i : ℂ) - c - μ =
          ((A i i : ℂ) - offDiagLowerMedian A hn i - μ) +
            ((offDiagLowerMedian A hn i : ℂ) - c) := by ring
      rw [hsplit]
      exact norm_add_le _ _
    linarith
  · simpa [offDiagReducedRadius_def, complex_norm_sub_ofReal] using h

/-- When `n ≥ 2` is even, row `i` of a real `n × n` matrix `A` admits a real shift `c : ℝ`
satisfying `∑_{j ≠ i} |A_{i,j} - c| < ‖A_{i,i} - c - μ‖` if and only if `c = t_i^*` satisfies the
inequality. -/
theorem exists_real_shifted_diag_dom_iff_of_even (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n)
    (heven : Even n) (i : Fin n) (μ : ℂ) :
    (∃ c : ℝ, ∑ j ∈ Finset.univ.erase i, |A i j - c| < ‖(A i i : ℂ) - c - μ‖) ↔
      offDiagReducedRadius A hn i < ‖(A i i : ℂ) - offDiagLowerMedian A hn i - μ‖ := by
  refine ⟨fun ⟨c, hc⟩ ↦ (exists_complex_shifted_diag_dom_iff_of_even A hn heven i μ).mp ⟨c, ?_⟩,
    fun h ↦ ⟨offDiagLowerMedian A hn i, by rwa [← offDiagReducedRadius_def]⟩⟩
  simpa [complex_norm_sub_ofReal] using hc

/-- Pure real specialization (`μ : ℝ`, `c : ℝ`) of `exists_real_shifted_diag_dom_iff_of_even` for
even `n ≥ 2`. -/
theorem exists_real_shifted_diag_dom_real_iff_of_even (A : Matrix (Fin n) (Fin n) ℝ)
    (hn : 2 ≤ n) (heven : Even n) (i : Fin n) (μ : ℝ) :
    (∃ c : ℝ, ∑ j ∈ Finset.univ.erase i, |A i j - c| < |A i i - c - μ|) ↔
      offDiagReducedRadius A hn i < |A i i - offDiagLowerMedian A hn i - μ| := by
  have hnorm : ∀ c : ℝ, ‖(A i i : ℂ) - (c : ℂ) - (μ : ℂ)‖ = |A i i - c - μ| := fun c ↦ by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simpa [hnorm] using exists_real_shifted_diag_dom_iff_of_even A hn heven i (μ : ℂ)

/-- When `n ≥ 3` is odd, row `i` of a real `n × n` matrix `A` admits a real shift `c : ℝ`
satisfying `∑_{j ≠ i} |A_{i,j} - c| < ‖A_{i,i} - c - μ‖` if and only if the inequality holds at
one of the two endpoints `t_i^-` or `t_i^+` of `offDiagMedianInterval A (by omega) i`. -/
theorem exists_real_shifted_diag_dom_iff_of_odd (A : Matrix (Fin n) (Fin n) ℝ) (hn : 3 ≤ n)
    (hodd : Odd n) (i : Fin n) (μ : ℂ) :
    (∃ c : ℝ, ∑ j ∈ Finset.univ.erase i, |A i j - c| < ‖(A i i : ℂ) - c - μ‖) ↔
      offDiagReducedRadius A (by omega) i <
        ‖(A i i : ℂ) - offDiagLowerMedian A (by omega) i - μ‖ ∨
      offDiagReducedRadius A (by omega) i <
        ‖(A i i : ℂ) - offDiagUpperMedian A (by omega) i - μ‖ := by
  have hn₂ : 2 ≤ n := by omega
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hnot
    rcases hnot with ⟨hlow_le, hupp_le⟩
    have heven : Even (n - 1) := by
      obtain ⟨k, rfl⟩ := hodd
      exact ⟨k, by omega⟩
    rcases lt_trichotomy c (offDiagLowerMedian A hn₂ i) with hlt | rfl | hgt
    · have hslope : offDiagReducedRadius A hn₂ i + 2 * (offDiagLowerMedian A hn₂ i - c) ≤
          ∑ j ∈ Finset.univ.erase i, |A i j - c| := by
        rw [offDiagReducedRadius_def,
          ← sum_offDiagTuple A i (fun y ↦ |y - offDiagLowerMedian A hn₂ i|),
          ← sum_offDiagTuple A i (fun y ↦ |y - c|), offDiagLowerMedian_def]
        exact sum_abs_sub_lowerMedian_add_two_mul_le_of_even (by omega) (offDiagTuple A i)
          heven c hlt.le
      have htri : ‖(A i i : ℂ) - c - μ‖ ≤
          ‖(A i i : ℂ) - offDiagLowerMedian A hn₂ i - μ‖ +
            (offDiagLowerMedian A hn₂ i - c) := by
        have hsplit : (A i i : ℂ) - c - μ =
            ((A i i : ℂ) - offDiagLowerMedian A hn₂ i - μ) +
              ((offDiagLowerMedian A hn₂ i - c : ℝ) : ℂ) := by push_cast; ring
        calc
          ‖(A i i : ℂ) - c - μ‖
            ≤ ‖(A i i : ℂ) - offDiagLowerMedian A hn₂ i - μ‖ +
                ‖((offDiagLowerMedian A hn₂ i - c : ℝ) : ℂ)‖ := by
              rw [hsplit]; exact norm_add_le _ _
          _ = ‖(A i i : ℂ) - offDiagLowerMedian A hn₂ i - μ‖ +
                (offDiagLowerMedian A hn₂ i - c) := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    · rw [← offDiagReducedRadius_def] at hc
      linarith
    · rcases le_or_gt c (offDiagUpperMedian A hn₂ i) with hle_upp | hgt_upp
      · have hmem : c ∈ offDiagMedianInterval A hn₂ i := ⟨hgt.le, hle_upp⟩
        rw [sum_abs_sub_eq_offDiagReducedRadius_of_mem A hn₂ i hmem] at hc
        have hconv : ‖((A i i : ℂ) - μ) - (c : ℂ)‖ ≤ offDiagReducedRadius A hn₂ i :=
          norm_sub_le_max_of_mem_Icc hmem
            (by simpa [sub_right_comm] using hlow_le)
            (by simpa [sub_right_comm] using hupp_le)
        have hc' : offDiagReducedRadius A hn₂ i < ‖((A i i : ℂ) - μ) - (c : ℂ)‖ := by
          simpa [sub_right_comm] using hc
        linarith
      · have hupp_eq : ∑ j ∈ Finset.univ.erase i, |A i j - offDiagUpperMedian A hn₂ i| =
            offDiagReducedRadius A hn₂ i :=
          sum_abs_sub_eq_offDiagReducedRadius_of_mem A hn₂ i
            (offDiagUpperMedian_mem_offDiagMedianInterval A hn₂ i)
        have hslope : offDiagReducedRadius A hn₂ i + 2 * (c - offDiagUpperMedian A hn₂ i) ≤
            ∑ j ∈ Finset.univ.erase i, |A i j - c| := by
          rw [← hupp_eq, ← sum_offDiagTuple A i (fun y ↦ |y - offDiagUpperMedian A hn₂ i|),
            ← sum_offDiagTuple A i (fun y ↦ |y - c|), offDiagUpperMedian_def]
          exact sum_abs_sub_upperMedian_add_two_mul_le_of_even (by omega) (offDiagTuple A i)
            heven c hgt_upp.le
        have htri : ‖(A i i : ℂ) - c - μ‖ ≤
            ‖(A i i : ℂ) - offDiagUpperMedian A hn₂ i - μ‖ +
              (c - offDiagUpperMedian A hn₂ i) := by
          have hsplit : (A i i : ℂ) - c - μ =
              ((A i i : ℂ) - offDiagUpperMedian A hn₂ i - μ) -
                ((c - offDiagUpperMedian A hn₂ i : ℝ) : ℂ) := by push_cast; ring
          calc
            ‖(A i i : ℂ) - c - μ‖
              ≤ ‖(A i i : ℂ) - offDiagUpperMedian A hn₂ i - μ‖ +
                  ‖((c - offDiagUpperMedian A hn₂ i : ℝ) : ℂ)‖ := by
                rw [hsplit]; exact norm_sub_le _ _
            _ = ‖(A i i : ℂ) - offDiagUpperMedian A hn₂ i - μ‖ +
                  (c - offDiagUpperMedian A hn₂ i) := by
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        linarith
  · rcases h with hlow | hupp
    · exact ⟨offDiagLowerMedian A hn₂ i, by rwa [← offDiagReducedRadius_def]⟩
    · refine ⟨offDiagUpperMedian A hn₂ i, ?_⟩
      rwa [sum_abs_sub_eq_offDiagReducedRadius_of_mem A hn₂ i
        (offDiagUpperMedian_mem_offDiagMedianInterval A hn₂ i)]

/-- Pure real specialization (`μ : ℝ`, `c : ℝ`) of `exists_real_shifted_diag_dom_iff_of_odd` for
odd `n ≥ 3`. -/
theorem exists_real_shifted_diag_dom_real_iff_of_odd (A : Matrix (Fin n) (Fin n) ℝ) (hn : 3 ≤ n)
    (hodd : Odd n) (i : Fin n) (μ : ℝ) :
    (∃ c : ℝ, ∑ j ∈ Finset.univ.erase i, |A i j - c| < |A i i - c - μ|) ↔
      offDiagReducedRadius A (by omega) i <
        |A i i - offDiagLowerMedian A (by omega) i - μ| ∨
      offDiagReducedRadius A (by omega) i <
        |A i i - offDiagUpperMedian A (by omega) i - μ| := by
  have hnorm : ∀ c : ℝ, ‖(A i i : ℂ) - (c : ℂ) - (μ : ℂ)‖ = |A i i - c - μ| := fun c ↦ by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simpa [hnorm] using exists_real_shifted_diag_dom_iff_of_odd A hn hodd i (μ : ℂ)

/-- Complex-shift equivalence for real eigenvalues when `n ≥ 3` is odd: row `i` of a real
`n × n` matrix `A` admits a complex shift `c : ℂ` with
`∑_{j ≠ i} ‖A_{i,j} - c‖ < ‖A_{i,i} - c - μ‖` (`μ : ℝ`) if and only if the inequality holds at
one of the two endpoints `t_i^-` or `t_i^+` of `offDiagMedianInterval A (by omega) i`. -/
theorem exists_complex_shifted_diag_dom_real_iff_of_odd (A : Matrix (Fin n) (Fin n) ℝ)
    (hn : 3 ≤ n) (hodd : Odd n) (i : Fin n) (μ : ℝ) :
    (∃ c : ℂ, ∑ j ∈ Finset.univ.erase i, ‖(A i j : ℂ) - c‖ < ‖(A i i : ℂ) - c - (μ : ℂ)‖) ↔
      offDiagReducedRadius A (by omega) i <
        |A i i - offDiagLowerMedian A (by omega) i - μ| ∨
      offDiagReducedRadius A (by omega) i <
        |A i i - offDiagUpperMedian A (by omega) i - μ| := by
  rw [← exists_real_shifted_diag_dom_real_iff_of_odd A hn hodd i μ]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c.re, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨(c : ℂ), ?_⟩⟩
  · by_contra! hle
    let z : Fin n → ℂ := fun j ↦ ((|A i j - c.re| : ℝ) : ℂ) + (c.im : ℂ) * Complex.I
    have hnorm_z : ∀ j : Fin n, ‖z j‖ = ‖(A i j : ℂ) - c‖ := fun j ↦ by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
      have hre₁ : (z j).re = |A i j - c.re| := by simp [z]
      have him₁ : (z j).im = c.im := by simp [z]
      have hre₂ : ((A i j : ℂ) - c).re = A i j - c.re := by simp
      have him₂ : ((A i j : ℂ) - c).im = -c.im := by simp
      rw [hre₁, him₁, hre₂, him₂, sq_abs, neg_sq]
    have hsum_z : (∑ j ∈ Finset.univ.erase i, z j) =
        ((∑ j ∈ Finset.univ.erase i, |A i j - c.re| : ℝ) : ℂ) +
          ((n - 1 : ℕ) : ℝ) * (c.im : ℂ) * Complex.I := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_fin, nsmul_eq_mul, ← Complex.ofReal_sum]
      simp only [Complex.ofReal_natCast]
      ring
    have hle_norm : ‖(A i i : ℂ) - c - (μ : ℂ)‖ ≤ ‖∑ j ∈ Finset.univ.erase i, z j‖ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
      refine Real.sqrt_le_sqrt ?_
      have hre₁ : ((A i i : ℂ) - c - (μ : ℂ)).re = A i i - c.re - μ := by simp
      have him₁ : ((A i i : ℂ) - c - (μ : ℂ)).im = -c.im := by simp
      have hre₂ :
          (∑ j ∈ Finset.univ.erase i, z j).re = ∑ j ∈ Finset.univ.erase i, |A i j - c.re| := by
        rw [hsum_z]
        simp
      have him₂ : (∑ j ∈ Finset.univ.erase i, z j).im = ((n - 1 : ℕ) : ℝ) * c.im := by
        rw [hsum_z]
        simp
      rw [hre₁, him₁, hre₂, him₂]
      have hsq_re : (A i i - c.re - μ) ^ 2 ≤ (∑ j ∈ Finset.univ.erase i, |A i j - c.re|) ^ 2 := by
        rw [← sq_abs (A i i - c.re - μ)]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      have hcard_ge : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ n - 1)
      have hsq_im : (-c.im) ^ 2 ≤ (((n - 1 : ℕ) : ℝ) * c.im) ^ 2 := by
        rw [neg_sq, mul_pow]
        have h1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        nlinarith [sq_nonneg c.im]
      exact add_le_add hsq_re hsq_im
    have hsum_le :
        ‖∑ j ∈ Finset.univ.erase i, z j‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖(A i j : ℂ) - c‖ := by
      calc
        ‖∑ j ∈ Finset.univ.erase i, z j‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖z j‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.univ.erase i, ‖(A i j : ℂ) - c‖ :=
            Finset.sum_congr rfl fun j _ ↦ hnorm_z j
    linarith
  · have hnorm_lhs : ‖(A i i : ℂ) - (c : ℂ) - (μ : ℂ)‖ = |A i i - c - μ| := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simpa [complex_norm_sub_ofReal, hnorm_lhs] using hc

/-- Unified parity-free form of the real-shift characterization for any `n ≥ 2`: row `i` of a real
`n × n` matrix `A` admits `c : ℝ` with `∑_{j ≠ i} |A_{i,j} - c| < ‖A_{i,i} - c - μ‖` if and only
if the inequality holds at `offDiagLowerMedian A hn i` or `offDiagUpperMedian A hn i`. -/
theorem exists_real_shifted_diag_dom_iff (A : Matrix (Fin n) (Fin n) ℝ) (hn : 2 ≤ n) (i : Fin n)
    (μ : ℂ) :
    (∃ c : ℝ, ∑ j ∈ Finset.univ.erase i, |A i j - c| < ‖(A i i : ℂ) - c - μ‖) ↔
      offDiagReducedRadius A hn i < ‖(A i i : ℂ) - offDiagLowerMedian A hn i - μ‖ ∨
      offDiagReducedRadius A hn i < ‖(A i i : ℂ) - offDiagUpperMedian A hn i - μ‖ := by
  rcases Nat.even_or_odd n with heven | hodd
  · rw [exists_real_shifted_diag_dom_iff_of_even A hn heven i μ,
      ← offDiagLowerMedian_eq_offDiagUpperMedian_of_even A hn heven i, or_self]
  · have hn₃ : 3 ≤ n := by
      obtain ⟨k, rfl⟩ := hodd
      omega
    exact exists_real_shifted_diag_dom_iff_of_odd A hn₃ hodd i μ

/-- For odd dimension `n = 5` and non-real `μ : ℂ`, there exist a real matrix row, a non-real
shift `c = -Complex.I`, and `μ = -(2019 / 10) * Complex.I` satisfying strict complex-shifted
diagonal dominance even though neither real endpoint of `offDiagMedianInterval` does (showing that
the odd-dimension endpoint equivalence requires real shifts `c : ℝ` when `μ` is non-real). -/
theorem exists_odd_complex_shift_not_endpoint :
    let row : Fin 5 → ℝ := ![0, -100, -1, 1, 100]
    let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun _ j ↦ row j
    let μ : ℂ := -((2019 / 10 : ℝ) : ℂ) * Complex.I
    let c : ℂ := -Complex.I
    Odd (5 : ℕ) ∧
      (∑ j ∈ Finset.univ.erase (0 : Fin 5), ‖(A 0 j : ℂ) - c‖ < ‖(A 0 0 : ℂ) - c - μ‖) ∧
      ‖(A 0 0 : ℂ) - offDiagLowerMedian A (by decide) 0 - μ‖ ≤
        offDiagReducedRadius A (by decide) 0 ∧
      ‖(A 0 0 : ℂ) - offDiagUpperMedian A (by decide) 0 - μ‖ ≤
        offDiagReducedRadius A (by decide) 0 := by
  dsimp only
  have hodd : Odd (5 : ℕ) := ⟨2, rfl⟩
  let row : Fin 5 → ℝ := ![0, -100, -1, 1, 100]
  let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun _ j ↦ row j
  let μ : ℂ := -((2019 / 10 : ℝ) : ℂ) * Complex.I
  let c : ℂ := -Complex.I
  have h100 : ∀ s : ℝ, |s| = 100 → ‖(s : ℂ) + Complex.I‖ < 100.005 := by
    intro s hs
    have hs2 : s ^ 2 = 10000 := by
      rw [← sq_abs, hs]
      norm_num
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hre : ((s : ℂ) + Complex.I).re = s := by simp
    have him : ((s : ℂ) + Complex.I).im = 1 := by simp
    rw [hre, him, hs2, Real.sqrt_lt' (by norm_num)]
    norm_num
  have h1 : ∀ s : ℝ, |s| = 1 → ‖(s : ℂ) + Complex.I‖ < 1.415 := by
    intro s hs
    have hs2 : s ^ 2 = 1 := by
      rw [← sq_abs, hs]
      norm_num
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hre : ((s : ℂ) + Complex.I).re = s := by simp
    have him : ((s : ℂ) + Complex.I).im = 1 := by simp
    rw [hre, him, hs2, Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlhs : ‖(A 0 0 : ℂ) - c - μ‖ = 202.9 := by
    have heq : (A 0 0 : ℂ) - c - μ = ((2029 / 10 : ℝ) : ℂ) * Complex.I := by
      simp only [A, row, c, μ, Matrix.of_apply, Matrix.cons_val_zero, Complex.ofReal_zero]
      push_cast
      ring
    rw [heq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    norm_num
  have herase : (Finset.univ.erase (0 : Fin 5)) = {1, 2, 3, 4} := by decide
  have hrhs : ∑ j ∈ Finset.univ.erase (0 : Fin 5), ‖(A 0 j : ℂ) - c‖ < 202.9 := by
    have hexpand : ∑ j ∈ Finset.univ.erase (0 : Fin 5), ‖(A 0 j : ℂ) - c‖ =
        ‖((-100 : ℝ) : ℂ) + Complex.I‖ + ‖((-1 : ℝ) : ℂ) + Complex.I‖ +
          ‖((1 : ℝ) : ℂ) + Complex.I‖ + ‖((100 : ℝ) : ℂ) + Complex.I‖ := by
      rw [herase]
      simp [A, row, c, sub_neg_eq_add, add_assoc]
    rw [hexpand]
    have h1a := h100 (-100) (by norm_num)
    have h1b := h100 100 (by norm_num)
    have h2a := h1 (-1) (by norm_num)
    have h2b := h1 1 (by norm_num)
    linarith
  have hcard_le : ∀ t : ℝ,
      (Finset.univ.filter fun k : Fin 4 ↦ offDiagTuple A 0 k ≤ t).card =
        ∑ j ∈ ({1, 2, 3, 4} : Finset (Fin 5)), if A 0 j ≤ t then (1 : ℕ) else 0 := by
    intro t
    rw [Finset.card_filter, sum_offDiagTuple A 0 (fun y ↦ if y ≤ t then (1 : ℕ) else 0),
      herase]
  have hcard_lt : ∀ t : ℝ,
      (Finset.univ.filter fun k : Fin 4 ↦ offDiagTuple A 0 k < t).card =
        ∑ j ∈ ({1, 2, 3, 4} : Finset (Fin 5)), if A 0 j < t then (1 : ℕ) else 0 := by
    intro t
    rw [Finset.card_filter, sum_offDiagTuple A 0 (fun y ↦ if y < t then (1 : ℕ) else 0),
      herase]
  have hlow : offDiagLowerMedian A (by decide) 0 = -1 := by
    rw [offDiagLowerMedian_def, lowerMedian_def]
    refine le_antisymm ?_ (le_of_not_gt ?_)
    · rw [TauCeti.orderStatistic_le_iff, hcard_le (-1)]
      norm_num [A, row]
    · rw [TauCeti.orderStatistic_lt_iff, hcard_lt (-1)]
      norm_num [A, row]
  have hupp : offDiagUpperMedian A (by decide) 0 = 1 := by
    rw [offDiagUpperMedian_def, upperMedian_def]
    refine le_antisymm ?_ (le_of_not_gt ?_)
    · rw [TauCeti.orderStatistic_le_iff, hcard_le 1]
      norm_num [A, row]
    · rw [TauCeti.orderStatistic_lt_iff, hcard_lt 1]
      norm_num [A, row]
  have hrad : offDiagReducedRadius A (by decide) 0 = 202 := by
    rw [offDiagReducedRadius_def, hlow, herase]
    norm_num [A, row]
  have hbound : ∀ t : ℝ, |t| = 1 →
      ‖(A 0 0 : ℂ) - (t : ℂ) - μ‖ ≤ 202 := by
    intro t ht
    have ht2 : t ^ 2 = 1 := by
      rw [← sq_abs, ht]
      norm_num
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hre : ((A 0 0 : ℂ) - (t : ℂ) - μ).re = -t := by
      simp [A, row, μ]
    have him : ((A 0 0 : ℂ) - (t : ℂ) - μ).im = 2019 / 10 := by
      simp [A, row, μ]
    rw [hre, him, neg_sq, ht2, Real.sqrt_le_left (by norm_num)]
    norm_num
  refine ⟨hodd, hrhs.trans_eq hlhs.symm, ?_, ?_⟩
  · rw [hlow, hrad]
    exact hbound (-1) (by norm_num)
  · rw [hupp, hrad]
    exact hbound 1 (by norm_num)

end RealShiftReduction

/-! ### Bounded zero-sum off-diagonal dot-product bound -/

section OffDiagDotBound

/-- For any real `n × n` matrix `A`, row `i`, and complex vector `t : Fin n → ℂ` with
`∑ j, t j = 0` and `‖t j‖ ≤ 1` for all `j`, the off-diagonal sum `∑_{j ≠ i} A_{i,j} t_j` has
complex norm at most `reducedGershgorinRadius A i`. -/
theorem norm_offDiag_dot_le_reducedGershgorinRadius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) {t : Fin n → ℂ} (hsum : ∑ j : Fin n, t j = 0) (ht : ∀ j : Fin n, ‖t j‖ ≤ 1) :
    ‖∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * t j‖ ≤ reducedGershgorinRadius A i := by
  have hoff_eq : (∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * t j) =
      ∑ j : Fin n, ((zeroAugRow A i j - rowZeroMedian A i : ℝ) : ℂ) * t j := by
    have haug : (∑ j : Fin n, (zeroAugRow A i j : ℂ) * t j) =
        ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * t j := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (zeroAugRow A i j : ℂ) * t j)
        (Finset.mem_univ i), zeroAugRow_self, Complex.ofReal_zero, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [zeroAugRow_of_ne A (Finset.mem_erase.mp hj).1]
    calc
      (∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * t j)
        = (∑ j : Fin n, (zeroAugRow A i j : ℂ) * t j) -
            (rowZeroMedian A i : ℂ) * (∑ j : Fin n, t j) := by
          rw [haug, hsum, mul_zero, sub_zero]
      _ = ∑ j : Fin n, ((zeroAugRow A i j - rowZeroMedian A i : ℝ) : ℂ) * t j := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  calc
    ‖∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * t j‖
      = ‖∑ j : Fin n, ((zeroAugRow A i j - rowZeroMedian A i : ℝ) : ℂ) * t j‖ := by rw [hoff_eq]
    _ ≤ ∑ j : Fin n, ‖((zeroAugRow A i j - rowZeroMedian A i : ℝ) : ℂ) * t j‖ := norm_sum_le _ _
    _ = ∑ j : Fin n, |zeroAugRow A i j - rowZeroMedian A i| * ‖t j‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ j : Fin n, |zeroAugRow A i j - rowZeroMedian A i| * 1 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ht j) (abs_nonneg _)
    _ = reducedGershgorinRadius A i := by
        simp only [mul_one, ← reducedGershgorinRadius_eq_sum_zeroAugRow A i]

end OffDiagDotBound

end Papers.arxiv_2109_09000
