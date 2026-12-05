module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heejune Kim, "Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime", arXiv:2102.05279,
https://arxiv.org/abs/2102.05279. Original paper copyright (c) 2021 Heejune Kim, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.BottleneckMixing
public import Papers.arxiv_2102_05279.Model
public import Papers.arxiv_2102_05279.Spectral

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2102_05279.MagChain

/-!
# Exponentially Slow Mixing in the Low-Temperature Regime

This module formalizes Section 6 and the low-temperature slow-mixing theorem of Heejune Kim,
*Cutoff phenomenon of the Glauber dynamics for the Ising model on complete multipartite graphs in
the high temperature regime* (`arXiv:2102.05279`), proving via a bottleneck conductance argument
and a directional free-energy rate analysis along the Perron left eigenvector that the Glauber
dynamics mixes exponentially slowly whenever $\beta > \beta_{\mathrm{cr}}$.

## Main declarations

- **Canonical integer block-size realization**:
  `canonicalSizes`, `totalVertices_canonicalSizes`, `canonicalSizes_pos`,
  `abs_canonicalSizes_sub_le`, `abs_partProp_canonicalSizes_sub_le`,
  `eventually_one_le_mul_part`, `eventually_canonicalSizes_pos`,
  `tendsto_partProp_canonicalSizes`.
- **Positive-magnetization cut, near-zero boundary, and bottleneck bounds**:
  `posMagCut`, `mem_posMagCut`, `nearZeroMagSet`, `mem_nearZeroMagSet`,
  `sum_gibbsVec_posMagCut_le_half`, `sum_gibbsVec_posMagCut_pos`,
  `matrixEdgeFlow_glauberMatrix_posMagCut_le`, `sum_isingBoltzmannWeight_nearZeroMagSet_le`,
  `inv_four_mul_bottleneck_le_glauberMixingTime`.
- **Method-of-types binomial lower bound and directional free-energy functional**:
  `inv_succ_mul_exp_neg_binEntropy_le_choose`, `freeEnergyRate`, `freeEnergyDir`,
  `freeEnergyRate_add_const_half`, `freeEnergyDir_zero`, `hasDerivAt_freeEnergyDir`,
  `hasDerivAt_deriv_freeEnergyDir`, `deriv_freeEnergyDir_zero`,
  `deriv_deriv_freeEnergyDir_zero`, `deriv_deriv_freeEnergyDir_perronLeftVec_zero_pos`,
  `exists_gamma_freeEnergyDir_gt_log_two`.
- **Low-temperature exponentially slow mixing**:
  `exists_exp_le_glauberMixingTime`, `exists_exp_le_glauberMixingTime_quarter`,
  `exists_exp_le_glauberMixingTime_of_partProp_eq`,
  `exists_exp_le_glauberMixingTime_quarter_of_partProp_eq`,
  `exists_exp_le_glauberMixingTime_canonicalSizes`,
  `exists_exp_le_glauberMixingTime_quarter_canonicalSizes`.

## Source correspondence

In `main.tex` (`arXiv:2102.05279`):
- Section 1.4 (`K_{np_1, ..., np_m}` integer block realization): `canonicalSizes`,
  `totalVertices_canonicalSizes`, `canonicalSizes_pos`, `tendsto_partProp_canonicalSizes`.
- `\thlabel{lowtempresult}` and Section `\label{section6}`:
  - Bottleneck mixing lower bound: `inv_four_mul_bottleneck_le_glauberMixingTime`.
  - Cut `A`, boundary `B`, and conductance upper bound: `posMagCut`, `nearZeroMagSet`,
    `sum_gibbsVec_posMagCut_le_half`, `matrixEdgeFlow_glauberMatrix_posMagCut_le`,
    `sum_isingBoltzmannWeight_nearZeroMagSet_le`.
  - Method-of-types binomial bound and directional free energy $f(\gamma)$:
    `inv_succ_mul_exp_neg_binEntropy_le_choose`, `freeEnergyRate`, `freeEnergyDir`,
    `freeEnergyDir_zero`, `hasDerivAt_freeEnergyDir`, `hasDerivAt_deriv_freeEnergyDir`,
    `exists_gamma_freeEnergyDir_gt_log_two`.
  - Main exponential mixing-time lower bounds for $\beta > \beta_{\mathrm{cr}}$:
    `exists_exp_le_glauberMixingTime`, `exists_exp_le_glauberMixingTime_quarter`,
    `exists_exp_le_glauberMixingTime_of_partProp_eq`,
    `exists_exp_le_glauberMixingTime_canonicalSizes`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05279

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Canonical integer block-size realization `canonicalSizes` -/

section CanonicalSizes

/-- Canonical integer part sizes realizing proportions `p : Fin m → ℝ` on `n` total vertices:
parts `i` with `i.1 + 1 < m` have size `⌊n * p i⌋₊`, and the final part absorbs the remainder
`n - ∑_{j.1 + 1 < m} ⌊n * p j⌋₊`. -/
noncomputable def canonicalSizes {m : ℕ} (p : Fin m → ℝ) (n : ℕ) (i : Fin m) : ℕ :=
  if i.1 + 1 < m then ⌊(n : ℝ) * p i⌋₊
  else n - ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m), ⌊(n : ℝ) * p j⌋₊

/-- Definitional unfolding of `canonicalSizes`. -/
theorem canonicalSizes_def {m : ℕ} (p : Fin m → ℝ) (n : ℕ) (i : Fin m) :
    canonicalSizes p n i =
      if i.1 + 1 < m then ⌊(n : ℝ) * p i⌋₊
      else n - ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m), ⌊(n : ℝ) * p j⌋₊ := rfl

private lemma filter_lt_pred_eq_erase {m : ℕ} (hm : 0 < m) :
    Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m) =
      Finset.univ.erase ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff,
    and_true]
  change j.1 + 1 < m ↔ ¬ j.1 = m - 1
  have hj := j.2; omega

private lemma sum_floor_init_le_real {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1) (n : ℕ) :
    ((∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m), ⌊(n : ℝ) * p j⌋₊ : ℕ) : ℝ) ≤
      (n : ℝ) * (1 - p ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) := by
  set last : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  rw [filter_lt_pred_eq_erase hm, Nat.cast_sum]
  refine (Finset.sum_le_sum fun j _ ↦
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hp_nn j))).trans_eq ?_
  rw [← Finset.mul_sum]; congr 1
  linarith [Finset.add_sum_erase Finset.univ p (Finset.mem_univ last), hp_sum]

private lemma sum_floor_init_le_nat {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1) (n : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m), ⌊(n : ℝ) * p j⌋₊ ≤ n := by
  have hreal := sum_floor_init_le_real hm hp_nn hp_sum n
  have hlast_nn : 0 ≤ p ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := hp_nn _
  have hle : ((∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m),
      ⌊(n : ℝ) * p j⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) :=
    hreal.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  exact_mod_cast hle

/-- For `0 < m` and nonnegative proportions `p` summing to `1`, the total number of vertices in
`canonicalSizes p n` equals `n` for every `n : ℕ`. -/
theorem totalVertices_canonicalSizes {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1) (n : ℕ) :
    totalVertices (canonicalSizes p n) = n := by
  set last : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  rw [totalVertices_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
  have hlast : canonicalSizes p n last =
      n - ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m), ⌊(n : ℝ) * p j⌋₊ := by
    rw [canonicalSizes_def, ite_eq_right (by dsimp [last]; omega)]
  have herase : ∑ j ∈ Finset.univ.erase last, canonicalSizes p n j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m), ⌊(n : ℝ) * p j⌋₊ := by
    rw [← filter_lt_pred_eq_erase hm]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [canonicalSizes_def, ite_eq_left (Finset.mem_filter.mp hj).2]
  have hle := sum_floor_init_le_nat hm hp_nn hp_sum n
  rw [hlast, herase]; omega

/-- Whenever `1 ≤ n * p i` for all `i : Fin m` (with `∑ i, p i = 1`), every part of
`canonicalSizes p n` has strictly positive size. -/
theorem canonicalSizes_pos {m : ℕ} {p : Fin m → ℝ} (hp_sum : ∑ i : Fin m, p i = 1)
    {n : ℕ} (hn : ∀ i, 1 ≤ (n : ℝ) * p i) (i : Fin m) :
    0 < canonicalSizes p n i := by
  have hm : 0 < m := Fin.pos i
  have hp_nn : ∀ j, 0 ≤ p j := fun j ↦ by
    by_cases hn0 : n = 0
    · have := hn j; simp [hn0] at this; linarith
    · exact nonneg_of_mul_nonneg_right (zero_le_one.trans (hn j))
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))
  rw [canonicalSizes_def]
  split_ifs with hi
  · exact Nat.pos_of_ne_zero (Nat.floor_pos.mpr (hn i)).ne'
  · have hreal := sum_floor_init_le_real hm hp_nn hp_sum n
    have hlast := hn ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    have hsucc_le : (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m),
        ⌊(n : ℝ) * p j⌋₊) + 1 ≤ n := by
      have : ((∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 + 1 < m),
          ⌊(n : ℝ) * p j⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by rw [Nat.cast_add, Nat.cast_one]; linarith
      exact_mod_cast this
    omega

/-- Uniform integer-rounding error bound `|(canonicalSizes p n i : ℝ) - n * p i| ≤ m` for
nonnegative proportions `p` summing to `1`. -/
theorem abs_canonicalSizes_sub_le {m : ℕ} {p : Fin m → ℝ} (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin m, p i = 1) (n : ℕ) (i : Fin m) :
    |(canonicalSizes p n i : ℝ) - (n : ℝ) * p i| ≤ (m : ℝ) := by
  have hm : 0 < m := Fin.pos i
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [canonicalSizes_def]
  split_ifs with hi
  · have h1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hp_nn i))
    have h2 := Nat.lt_floor_add_one ((n : ℝ) * p i)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · set last : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    have hi_eq : i = last := by ext; dsimp [last]; have := i.2; omega
    subst hi_eq
    rw [Nat.cast_sub (sum_floor_init_le_nat hm hp_nn hp_sum n), filter_lt_pred_eq_erase hm,
      Nat.cast_sum]
    have hdiff_eq : (n : ℝ) - (∑ x ∈ Finset.univ.erase last, (⌊(n : ℝ) * p x⌋₊ : ℝ)) -
        (n : ℝ) * p last =
        ∑ x ∈ Finset.univ.erase last, ((n : ℝ) * p x - (⌊(n : ℝ) * p x⌋₊ : ℝ)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      linear_combination (n : ℝ) *
        ((Finset.add_sum_erase Finset.univ p (Finset.mem_univ last)).trans hp_sum).symm
    rw [hdiff_eq, abs_of_nonneg (Finset.sum_nonneg fun x _ ↦
      sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hp_nn x))))]
    calc ∑ x ∈ Finset.univ.erase last, ((n : ℝ) * p x - (⌊(n : ℝ) * p x⌋₊ : ℝ))
        ≤ ∑ _x ∈ Finset.univ.erase last, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ by linarith [Nat.lt_floor_add_one ((n : ℝ) * p x)]
      _ = ((Finset.univ.erase last).card : ℝ) := by simp
      _ ≤ (Fintype.card (Fin m) : ℝ) := by exact_mod_cast Finset.card_le_univ _
      _ = (m : ℝ) := by simp

/-- Proportion error bound `|partProp (canonicalSizes p n) i - p i| ≤ m / n` for `0 < n` and
nonnegative proportions `p` summing to `1`. -/
theorem abs_partProp_canonicalSizes_sub_le {m : ℕ} {p : Fin m → ℝ} (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin m, p i = 1) {n : ℕ} (hn : 0 < n) (i : Fin m) :
    |partProp (canonicalSizes p n) i - p i| ≤ (m : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [partProp_def, totalVertices_canonicalSizes (Fin.pos i) hp_nn hp_sum n,
    show (canonicalSizes p n i : ℝ) / (n : ℝ) - p i =
      ((canonicalSizes p n i : ℝ) - (n : ℝ) * p i) / (n : ℝ) by field_simp [hn_pos.ne'],
    abs_div, abs_of_pos hn_pos]
  exact div_le_div_of_nonneg_right (abs_canonicalSizes_sub_le hp_nn hp_sum n i) hn_pos.le

/-- For strictly positive `p`, eventually in `n` we have `1 ≤ n * p i` for all `i : Fin m`. -/
theorem eventually_one_le_mul_part {m : ℕ} {p : Fin m → ℝ} (hp_pos : ∀ i, 0 < p i) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin m, 1 ≤ (n : ℝ) * p i := by
  rw [eventually_all]; intro i
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / p i)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (div_le_iff₀ (hp_pos i)).mp (hN.trans (Nat.cast_le.mpr hn))

/-- For strictly positive proportions `p` summing to `1`, eventually every part of
`canonicalSizes p n` is strictly positive. -/
theorem eventually_canonicalSizes_pos {m : ℕ} {p : Fin m → ℝ} (hp_pos : ∀ i, 0 < p i)
    (hp_sum : ∑ i : Fin m, p i = 1) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin m, 0 < canonicalSizes p n i := by
  filter_upwards [eventually_one_le_mul_part hp_pos] with n hn i
  exact canonicalSizes_pos hp_sum hn i

/-- For nonnegative proportions `p` summing to `1`, `partProp (canonicalSizes p n) i` converges to
`p i` as `n → ∞`. -/
theorem tendsto_partProp_canonicalSizes {m : ℕ} {p : Fin m → ℝ} (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin m, p i = 1) (i : Fin m) :
    Tendsto (fun n : ℕ ↦ partProp (canonicalSizes p n) i) atTop (𝓝 (p i)) := by
  have hzero : Tendsto (fun n : ℕ ↦ (m : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (m : ℝ))).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_gt_atTop 0] with n hn
  simpa [Real.norm_eq_abs] using abs_partProp_canonicalSizes_sub_le hp_nn hp_sum hn i

end CanonicalSizes

/-! ### 2. Cut `posMagCut`, boundary `nearZeroMagSet`, and bottleneck conductance bounds -/

section BottleneckCut

/-- Positive total-magnetization cut $A = \{\sigma \in \Omega : \sum_i S^{(i)}(\sigma) > 0\}$. -/
noncomputable def posMagCut {m : ℕ} (sizes : Fin m → ℕ) : Finset (Config sizes) :=
  Finset.univ.filter fun σ ↦ 0 < ∑ i : Fin m, blockMag sizes σ i

/-- Definitional unfolding of `posMagCut`. -/
theorem posMagCut_def {m : ℕ} (sizes : Fin m → ℕ) :
    posMagCut sizes = Finset.univ.filter fun σ ↦ 0 < ∑ i : Fin m, blockMag sizes σ i := rfl

/-- Membership characterization of `posMagCut`. -/
@[simp, grind =]
theorem mem_posMagCut {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) :
    σ ∈ posMagCut sizes ↔ 0 < ∑ i : Fin m, blockMag sizes σ i := by simp [posMagCut_def]

/-- Near-zero total-magnetization boundary set
$B = \{\sigma \in \Omega : |\sum_i S^{(i)}(\sigma)| \le 1 / n\}$. -/
noncomputable def nearZeroMagSet {m : ℕ} (sizes : Fin m → ℕ) : Finset (Config sizes) :=
  Finset.univ.filter fun σ ↦ |∑ i : Fin m, blockMag sizes σ i| ≤ 1 / (totalVertices sizes : ℝ)

/-- Definitional unfolding of `nearZeroMagSet`. -/
theorem nearZeroMagSet_def {m : ℕ} (sizes : Fin m → ℕ) :
    nearZeroMagSet sizes = Finset.univ.filter fun σ ↦
      |∑ i : Fin m, blockMag sizes σ i| ≤ 1 / (totalVertices sizes : ℝ) := rfl

/-- Membership characterization of `nearZeroMagSet`. -/
@[simp, grind =]
theorem mem_nearZeroMagSet {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) :
    σ ∈ nearZeroMagSet sizes ↔
      |∑ i : Fin m, blockMag sizes σ i| ≤ 1 / (totalVertices sizes : ℝ) := by
  simp [nearZeroMagSet_def]

/-- By spin-flip symmetry of the zero-field Gibbs measure, the cut `posMagCut sizes` has Gibbs mass
at most `1 / 2`. -/
theorem sum_gibbsVec_posMagCut_le_half {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) :
    ∑ σ ∈ posMagCut sizes, gibbsVec sizes β σ ≤ 1 / 2 := by
  have himg_sub : (posMagCut sizes).image flipConfig ⊆ (posMagCut sizes)ᶜ := fun τ hτ ↦ by
    rcases Finset.mem_image.mp hτ with ⟨σ, hσ, rfl⟩
    rw [Finset.mem_compl, mem_posMagCut]
    have hpos := (mem_posMagCut sizes σ).mp hσ
    simp only [blockMag_flipConfig, Finset.sum_neg_distrib]; linarith
  have himg_sum : ∑ τ ∈ (posMagCut sizes).image flipConfig, gibbsVec sizes β τ =
      ∑ σ ∈ posMagCut sizes, gibbsVec sizes β σ := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ flipConfig_injective h)]
    exact Finset.sum_congr rfl fun σ _ ↦ gibbsVec_flipConfig sizes β σ
  have hcompl_le : ∑ σ ∈ posMagCut sizes, gibbsVec sizes β σ ≤
      ∑ τ ∈ (posMagCut sizes)ᶜ, gibbsVec sizes β τ :=
    himg_sum ▸ Finset.sum_le_sum_of_subset_of_nonneg himg_sub
      fun τ _ _ ↦ (gibbsVec_pos sizes β τ).le
  linarith [(Finset.sum_add_sum_compl (posMagCut sizes) (gibbsVec sizes β)).trans
    (isProbDist_gibbsVec sizes β).sum_eq_one]

private lemma sum_blockMag_eq_sum_isingSpin_div {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) :
    ∑ i : Fin m, blockMag sizes σ i =
      (∑ u : MultipartiteVertex sizes, isingSpin (σ u)) / (totalVertices sizes : ℝ) := by
  simp only [blockMag_def, ← Finset.sum_div, Fintype.sum_sigma]

/-- When `0 < totalVertices sizes`, the Gibbs mass of `posMagCut sizes` is strictly positive. -/
theorem sum_gibbsVec_posMagCut_pos {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) :
    0 < ∑ σ ∈ posMagCut sizes, gibbsVec sizes β σ := by
  have hall_mem : (fun _ : MultipartiteVertex sizes ↦ true) ∈ posMagCut sizes := by
    rw [mem_posMagCut, sum_blockMag_eq_sum_isingSpin_div]
    simp only [isingSpin_true, Finset.sum_const, Finset.card_univ, card_multipartiteVertex,
      nsmul_eq_mul, mul_one]
    exact div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hn)
  exact lt_of_lt_of_le (gibbsVec_pos sizes β _)
    (Finset.single_le_sum (fun τ _ ↦ (gibbsVec_pos sizes β τ).le) hall_mem)

private def intSpin (b : Bool) : ℤ := if b then 1 else -1

private lemma intSpin_coe (b : Bool) : (intSpin b : ℝ) = isingSpin b := by
  cases b <;> simp [intSpin]

private lemma sum_isingSpin_eq_intSpin_sum {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) :
    ∑ u : MultipartiteVertex sizes, isingSpin (σ u) =
      ((∑ u : MultipartiteVertex sizes, intSpin (σ u) : ℤ) : ℝ) := by
  rw [Int.cast_sum]; exact Finset.sum_congr rfl fun u _ ↦ (intSpin_coe (σ u)).symm

private lemma mem_nearZeroMagSet_of_edge {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) {β : ℝ} {σ τ : Config sizes}
    (hσ : σ ∈ posMagCut sizes) (hτ : τ ∈ (posMagCut sizes)ᶜ)
    (hP : glauberMatrix sizes β σ τ ≠ 0) :
    τ ∈ nearZeroMagSet sizes := by
  have hn_pos : (0 : ℝ) < (totalVertices sizes : ℝ) := Nat.cast_pos.mpr hn
  have hne : σ ≠ τ := fun h ↦ Finset.mem_compl.mp hτ (h ▸ hσ)
  have hd_lt : hammingDist σ τ < 2 := by
    by_contra hd_ge; push Not at hd_ge; rw [glauberMatrix_def] at hP
    exact hP (uniformizedChain_isingGlauberGenerator_eq_zero_of_two_le_hammingDist
      β (multipartiteCoupling sizes) 0 (totalVertices sizes : ℝ) hd_ge)
  obtain ⟨⟨i, v⟩, rfl⟩ := hammingDist_eq_one_iff.mp
    (by have := hammingDist_pos.mpr hne; omega : hammingDist σ τ = 1)
  have hsum_flip : ∑ j : Fin m, blockMag sizes (isingFlipSite σ ⟨i, v⟩) j =
      (∑ j : Fin m, blockMag sizes σ j) -
        2 * isingSpin (σ ⟨i, v⟩) / (totalVertices sizes : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (blockMag sizes σ) (Finset.mem_univ i), blockMag_isingFlipSite_eq,
      Finset.sum_congr rfl fun j hj ↦
        blockMag_isingFlipSite_ne sizes σ (Finset.ne_of_mem_erase hj) v]
    ring
  set Sσ : ℤ := ∑ w : MultipartiteVertex sizes, intSpin (σ w)
  set Sτ : ℤ := ∑ w : MultipartiteVertex sizes, intSpin (isingFlipSite σ ⟨i, v⟩ w)
  have hSσ_real : ∑ j : Fin m, blockMag sizes σ j = (Sσ : ℝ) / (totalVertices sizes : ℝ) := by
    rw [sum_blockMag_eq_sum_isingSpin_div, sum_isingSpin_eq_intSpin_sum]
  have hSτ_real : ∑ j : Fin m, blockMag sizes (isingFlipSite σ ⟨i, v⟩) j =
      (Sτ : ℝ) / (totalVertices sizes : ℝ) := by
    rw [sum_blockMag_eq_sum_isingSpin_div, sum_isingSpin_eq_intSpin_sum]
  have hSσ_pos : 0 < Sσ := by
    have hpos := (mem_posMagCut sizes σ).mp hσ
    rw [hSσ_real, div_pos_iff_of_pos_right hn_pos] at hpos; exact_mod_cast hpos
  have hSτ_le : Sτ ≤ 0 := by
    have hnot := Finset.mem_compl.mp hτ
    rw [mem_posMagCut, not_lt, hSτ_real, div_nonpos_iff] at hnot
    rcases hnot with ⟨_, hbad⟩ | ⟨hle, _⟩; · linarith
    exact_mod_cast hle
  have hstep_int : Sτ = Sσ - 2 * intSpin (σ ⟨i, v⟩) := by
    have h1 := hsum_flip; rw [hSτ_real, hSσ_real, ← intSpin_coe] at h1
    field_simp [hn_pos.ne'] at h1
    exact_mod_cast (show (Sτ : ℝ) = (Sσ : ℝ) - 2 * (intSpin (σ ⟨i, v⟩) : ℝ) by linarith)
  have habs_int : |Sτ| ≤ 1 := by
    have hspin : intSpin (σ ⟨i, v⟩) = 1 ∨ intSpin (σ ⟨i, v⟩) = -1 := by
      cases σ ⟨i, v⟩ <;> simp [intSpin]
    exact abs_le.mpr ⟨by rcases hspin with h1 | h1 <;> omega,
      by rcases hspin with h1 | h1 <;> omega⟩
  rw [mem_nearZeroMagSet, hSτ_real, abs_div, abs_of_pos hn_pos]
  exact div_le_div_of_nonneg_right (by exact_mod_cast habs_int) hn_pos.le

/-- **Boundary edge-flow bound**: since single-site spin flips change the integer total spin by
`±2`, every Glauber transition from `posMagCut sizes` to `(posMagCut sizes)ᶜ` lands in
`nearZeroMagSet sizes`, whence reversibility yields
`matrixEdgeFlow P μ A Aᶜ ≤ ∑ τ ∈ nearZeroMagSet sizes, μ τ`. -/
theorem matrixEdgeFlow_glauberMatrix_posMagCut_le {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) :
    matrixEdgeFlow (glauberMatrix sizes β) (gibbsVec sizes β)
        (posMagCut sizes) (posMagCut sizes)ᶜ ≤
      ∑ τ ∈ nearZeroMagSet sizes, gibbsVec sizes β τ := by
  have hP := isStochasticMatrix_glauberMatrix hn β
  have hrev := isReversibleMeasure_glauberMatrix hn β
  rw [matrixEdgeFlow_def, Finset.sum_comm]
  have hfilter : ∑ τ ∈ (posMagCut sizes)ᶜ, ∑ σ ∈ posMagCut sizes,
      gibbsVec sizes β σ * glauberMatrix sizes β σ τ =
      ∑ τ ∈ (posMagCut sizes)ᶜ ∩ nearZeroMagSet sizes,
        ∑ σ ∈ posMagCut sizes, gibbsVec sizes β σ * glauberMatrix sizes β σ τ := by
    symm; refine Finset.sum_subset Finset.inter_subset_left fun τ hτ hnot ↦ ?_
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    have hzero : glauberMatrix sizes β σ τ = 0 := by
      by_contra hne; exact hnot (Finset.mem_inter.mpr ⟨hτ, mem_nearZeroMagSet_of_edge hn hσ hτ hne⟩)
    rw [hzero, mul_zero]
  rw [hfilter]
  have hterm_le (τ : Config sizes) :
      ∑ σ ∈ posMagCut sizes, gibbsVec sizes β σ * glauberMatrix sizes β σ τ ≤
        gibbsVec sizes β τ := by
    calc ∑ σ ∈ posMagCut sizes, gibbsVec sizes β σ * glauberMatrix sizes β σ τ
        = gibbsVec sizes β τ * ∑ σ ∈ posMagCut sizes, glauberMatrix sizes β τ σ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ hrev σ τ
      _ ≤ gibbsVec sizes β τ * ∑ σ : Config sizes, glauberMatrix sizes β τ σ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun σ _ _ ↦ hP.nonneg τ σ) (gibbsVec_pos sizes β τ).le
      _ = gibbsVec sizes β τ := by rw [hP.row_sum τ, mul_one]
  exact (Finset.sum_le_sum fun τ _ ↦ hterm_le τ).trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun τ _ _ ↦ (gibbsVec_pos sizes β τ).le)

/-- **Boltzmann-weight upper bound on `nearZeroMagSet`**: for `0 < totalVertices sizes` and
`0 ≤ β`, every configuration in `nearZeroMagSet sizes` has Boltzmann weight at most `exp (β / 2)`,
giving `∑ τ ∈ nearZeroMagSet sizes, w(τ) ≤ exp (β / 2) * 2 ^ n`. -/
theorem sum_isingBoltzmannWeight_nearZeroMagSet_le {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) {β : ℝ} (hβ : 0 ≤ β) :
    ∑ τ ∈ nearZeroMagSet sizes, isingBoltzmannWeight β (multipartiteCoupling sizes) 0 τ ≤
      Real.exp (β / 2) * (2 : ℝ) ^ totalVertices sizes := by
  have hn1 : (1 : ℝ) ≤ (totalVertices sizes : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (totalVertices sizes : ℝ) := Nat.cast_pos.mpr hn
  have hpt (τ : Config sizes) (hτ : τ ∈ nearZeroMagSet sizes) :
      isingBoltzmannWeight β (multipartiteCoupling sizes) 0 τ ≤ Real.exp (β / 2) := by
    rw [isingBoltzmannWeight_def, isingHamiltonian_multipartite hn τ, Real.exp_le_exp]
    have hsq_le : (∑ i : Fin m, blockMag sizes τ i) ^ 2 ≤ (1 / (totalVertices sizes : ℝ)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((mem_nearZeroMagSet sizes τ).mp hτ) 2
    have hquad_le : (∑ i : Fin m, blockMag sizes τ i) ^ 2 - ∑ i : Fin m, blockMag sizes τ i ^ 2 ≤
        (1 / (totalVertices sizes : ℝ)) ^ 2 := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (blockMag sizes τ i)]
    have hprod_le : (totalVertices sizes : ℝ) * (1 / (totalVertices sizes : ℝ)) ^ 2 ≤ 1 := by
      rw [show (totalVertices sizes : ℝ) * (1 / (totalVertices sizes : ℝ)) ^ 2 =
        1 / (totalVertices sizes : ℝ) by field_simp [hn_pos.ne']]
      exact div_le_one_of_le₀ hn1 hn_pos.le
    calc -β * (-(totalVertices sizes : ℝ) / 2 *
            ((∑ i : Fin m, blockMag sizes τ i) ^ 2 - ∑ i : Fin m, blockMag sizes τ i ^ 2))
        = (β / 2) * ((totalVertices sizes : ℝ) *
            ((∑ i : Fin m, blockMag sizes τ i) ^ 2 - ∑ i : Fin m, blockMag sizes τ i ^ 2)) := by
          ring
      _ ≤ (β / 2) * ((totalVertices sizes : ℝ) * (1 / (totalVertices sizes : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hquad_le hn_pos.le) (by linarith)
      _ ≤ β / 2 := by nlinarith
  calc ∑ τ ∈ nearZeroMagSet sizes, isingBoltzmannWeight β (multipartiteCoupling sizes) 0 τ
      ≤ ∑ _τ ∈ nearZeroMagSet sizes, Real.exp (β / 2) := Finset.sum_le_sum hpt
    _ = ((nearZeroMagSet sizes).card : ℝ) * Real.exp (β / 2) := by simp
    _ ≤ (Fintype.card (Config sizes) : ℝ) * Real.exp (β / 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) (Real.exp_pos _).le
    _ = Real.exp (β / 2) * (2 : ℝ) ^ totalVertices sizes := by
        have hcard : Fintype.card (Config sizes) = 2 ^ totalVertices sizes := by
          rw [Fintype.card_fun, Fintype.card_bool, card_multipartiteVertex]
        rw [hcard, Nat.cast_pow, Nat.cast_ofNat, mul_comm]

private lemma pow_eq_zero_of_edgeFlow_eq_zero {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P) (hπ_pos : ∀ x, 0 < π x)
    {A : Finset S} (hflow : matrixEdgeFlow P π A Aᶜ = 0) :
    ∀ k : ℕ, ∀ x ∈ A, ∀ y ∈ Aᶜ, (P ^ k) x y = 0 := by
  have hstep : ∀ x ∈ A, ∀ y ∈ Aᶜ, P x y = 0 := by
    rw [matrixEdgeFlow_def, Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg (hπ_pos x).le (hP.nonneg x y))] at hflow
    intro x hx y hy; have hx0 := hflow x hx
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun z _ ↦ mul_nonneg (hπ_pos x).le (hP.nonneg x z))] at hx0
    exact (mul_eq_zero.mp (hx0 y hy)).resolve_left (hπ_pos x).ne'
  intro k; induction k with
  | zero => intro x hx y hy; rw [pow_zero]; exact Matrix.one_apply_ne fun h ↦
      Finset.mem_compl.mp hy (h ▸ hx)
  | succ k ih =>
    intro x hx y hy; rw [pow_succ, Matrix.mul_apply, ← Finset.sum_add_sum_compl A]
    rw [Finset.sum_eq_zero fun z hz ↦ by rw [hstep z hz y hy, mul_zero],
      Finset.sum_eq_zero fun z hz ↦ by rw [ih x hx z hz, zero_mul], add_zero]

private lemma matrixConductanceRatio_pos_of_isPrimitive {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (hπ_prob : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {A : Finset S}
    (hA_pos : 0 < ∑ x ∈ A, π x) (hA_half : ∑ x ∈ A, π x ≤ 1 / 2) :
    0 < matrixConductanceRatio P π A := by
  obtain ⟨x₀, hx₀⟩ : A.Nonempty := by
    by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE; simp [hE] at hA_pos
  obtain ⟨y₀, hy₀⟩ : Aᶜ.Nonempty := by
    by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
    have htot := Finset.sum_add_sum_compl A π
    rw [hE, Finset.sum_empty, add_zero, hπ_prob.sum_eq_one] at htot; linarith
  rcases eq_or_lt_of_le (matrixEdgeFlow_nonneg hP.nonneg (fun x ↦ (hπ_pos x).le) A Aᶜ) with
    h0 | hpos
  · obtain ⟨k, _, hk⟩ := hPrim.exists_pos_pow
    linarith [pow_eq_zero_of_edgeFlow_eq_zero hP hπ_pos h0.symm k x₀ hx₀ y₀ hy₀, hk x₀ y₀]
  · exact div_pos hpos hA_pos

private lemma toPMF_toMeasure_gibbsVec_eq_gibbsMeasure {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) :
    (isProbDist_gibbsVec sizes β).toPMF.toMeasure = gibbsMeasure sizes β := by
  refine Measure.ext_of_singleton fun σ ↦ ?_
  have h1 : (isProbDist_gibbsVec sizes β).toPMF.toMeasure.real {σ} = gibbsVec sizes β σ := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton σ),
      (isProbDist_gibbsVec sizes β).toReal_toPMF_apply]
  have h2 : (gibbsMeasure sizes β).real {σ} = gibbsVec sizes β σ := by
    rw [gibbsMeasure_def, gibbsVec_def, isingGibbsMeasure_real_singleton_eq_isingGibbsVec]
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ {σ}),
    ← ENNReal.ofReal_toReal (measure_ne_top (gibbsMeasure sizes β) {σ})]
  exact congrArg ENNReal.ofReal (h1.trans h2.symm)

/-- **Bottleneck mixing-time lower bound for multipartite Ising Glauber dynamics**:
for `0 < totalVertices sizes` and any inverse temperature `β : ℝ`,
`1 / (4 * (glauberKernel hn β).bottleneckRatio (gibbsMeasure sizes β)) ≤
  (glauberMixingTime sizes β (1 / 4) : ℝ)`. -/
theorem inv_four_mul_bottleneck_le_glauberMixingTime {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) :
    1 / (4 * (glauberKernel hn β).bottleneckRatio (gibbsMeasure sizes β)) ≤
      (glauberMixingTime sizes β (1 / 4) : ℝ) := by
  classical
  have hP := isStochasticMatrix_glauberMatrix hn β
  have hPrim := isPrimitive_glauberMatrix hn β
  have hstat := isStationaryMeasure_glauberMatrix hn β
  have hprob := isProbDist_gibbsVec sizes β
  have hmap_eq : (glauberRowStochastic hn β).val.map ((↑) : ℝ≥0 → ℝ) = glauberMatrix sizes β :=
    Matrix.ext fun σ τ ↦ glauberRowStochastic_val_coe hn β σ τ
  have hmass_finset (B : Finset (Config sizes)) :
      hprob.toPMF.toMeasure.real (B : Set (Config sizes)) = ∑ σ ∈ B, gibbsVec sizes β σ := by
    rw [← MeasureTheory.sum_measureReal_singleton]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton σ),
      hprob.toReal_toPMF_apply]
  have hne : {A : Set (Config sizes) |
      0 < hprob.toPMF.toMeasure.real A ∧ hprob.toPMF.toMeasure.real A ≤ 1 / 2}.Nonempty :=
    ⟨(posMagCut sizes : Set (Config sizes)),
      (hmass_finset _) ▸ sum_gibbsVec_posMagCut_pos hn β,
      (hmass_finset _) ▸ sum_gibbsVec_posMagCut_le_half sizes β⟩
  obtain ⟨Aset, ⟨hA₀, hA₁⟩, hEq⟩ := Kernel.exists_mem_conductanceRatio_eq_bottleneckRatio
    (Matrix.rowStochastic.toKernel (glauberRowStochastic hn β)) hprob.toPMF.toMeasure hne
  let A : Finset (Config sizes) := Finset.univ.filter (· ∈ Aset)
  have hAcoe : (A : Set (Config sizes)) = Aset := by ext σ; simp [A]
  have hΦ_pos : 0 < (Matrix.rowStochastic.toKernel (glauberRowStochastic hn β)).bottleneckRatio
      hprob.toPMF.toMeasure := by
    rw [← hEq, ← hAcoe, ← matrixConductanceRatio_eq_kernel_conductanceRatio
      (glauberRowStochastic hn β) hprob A, hmap_eq]
    exact matrixConductanceRatio_pos_of_isPrimitive hP hPrim hprob (gibbsVec_pos sizes β)
      ((hAcoe ▸ hmass_finset A) ▸ hA₀) ((hAcoe ▸ hmass_finset A) ▸ hA₁)
  obtain ⟨t, ht⟩ := hPrim.exists_forall_tvDistVec_vecMul_pow_le hP hstat hprob
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hex : ∃ t : ℕ, ((glauberRowStochastic hn β).val.map ((↑) : ℝ≥0 → ℝ)).maxTvDist
      (gibbsVec sizes β) t ≤ 1 / 4 := ⟨t, hmap_eq.symm ▸ Matrix.maxTvDist_le_of_forall
    (by norm_num) ht⟩
  have hbound := Matrix.inv_four_mul_bottleneckRatio_le_mixingTime_quarter
    (glauberRowStochastic hn β) (hmap_eq.symm ▸ hstat) hprob hne hΦ_pos hex
  rwa [hmap_eq, ← glauberKernel_def, toPMF_toMeasure_gibbsVec_eq_gibbsMeasure,
    ← glauberMixingTime_def] at hbound

end BottleneckCut

/-! ### 3. Method-of-types binomial lower bound and directional free-energy functional -/

section FreeEnergyAndTypes

/-- **Elementary method-of-types binomial lower bound**: for any integers `0 ≤ K ≤ M` and
empirical frequency `q = K / M`,
`(1 / (M + 1)) * exp (-M * (q * log q + (1 - q) * log (1 - q))) ≤ M.choose K`. -/
theorem inv_succ_mul_exp_neg_binEntropy_le_choose {M K : ℕ} (hKM : K ≤ M) :
    (1 / ((M : ℝ) + 1)) * Real.exp (-(M : ℝ) *
      (((K : ℝ) / (M : ℝ)) * Real.log ((K : ℝ) / (M : ℝ)) +
        (1 - (K : ℝ) / (M : ℝ)) * Real.log (1 - (K : ℝ) / (M : ℝ)))) ≤
      (M.choose K : ℝ) := by
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  rcases eq_or_lt_of_le (Nat.zero_le K) with rfl | hK_pos
  · simp only [Nat.cast_zero, zero_div, zero_mul, sub_zero, Real.log_one, mul_zero, add_zero,
      Real.exp_zero, mul_one, Nat.choose_zero_right, Nat.cast_one]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) M]) hM1_pos.le
  rcases eq_or_lt_of_le hKM with rfl | hKM_lt
  · have hM_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK_pos).ne'
    simp only [div_self hM_ne, Real.log_one, mul_zero, sub_self, zero_mul, add_zero,
      Real.exp_zero, mul_one, Nat.choose_self, Nat.cast_one]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) K]) hM1_pos.le
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_trans hK_pos hKM_lt)
  set q : ℝ := (K : ℝ) / (M : ℝ)
  have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr hK_pos) hM_real
  have h1q_eq : 1 - q = ((M - K : ℕ) : ℝ) / (M : ℝ) := by
    dsimp only [q]; rw [Nat.cast_sub hKM]; field_simp [hM_real.ne']
  have h1q_pos : 0 < 1 - q :=
    h1q_eq ▸ div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hKM_lt)) hM_real
  set T : ℕ → ℝ := fun j ↦ (M.choose j : ℝ) * q ^ j * (1 - q) ^ (M - j)
  have hT_nn (j : ℕ) : 0 ≤ T j := by dsimp only [T]; positivity
  have hadj (j : ℕ) (hj : j < M) :
      (((j + 1 : ℕ) : ℝ) * ((M - K : ℕ) : ℝ)) * T (j + 1) =
        (((M - j : ℕ) : ℝ) * (K : ℝ)) * T j := by
    have hchoose : ((j + 1 : ℕ) : ℝ) * (M.choose (j + 1) : ℝ) =
        ((M - j : ℕ) : ℝ) * (M.choose j : ℝ) := by
      exact_mod_cast ((mul_comm (j + 1) (M.choose (j + 1))).trans
        (Nat.choose_succ_right_eq M j)).trans (mul_comm _ _)
    have hsub_pow : (1 - q) ^ (M - j) = (1 - q) ^ (M - (j + 1)) * (1 - q) := by
      rw [show M - j = (M - (j + 1)) + 1 by omega, pow_succ]
    have hq_rel : ((M - K : ℕ) : ℝ) * q = (K : ℝ) * (1 - q) := by
      rw [h1q_eq]; dsimp only [q]; field_simp [hM_real.ne']
    dsimp only [T]; rw [pow_succ, hsub_pow]
    calc (((j + 1 : ℕ) : ℝ) * ((M - K : ℕ) : ℝ)) *
            ((M.choose (j + 1) : ℝ) * (q ^ j * q) * (1 - q) ^ (M - (j + 1)))
        = (((j + 1 : ℕ) : ℝ) * (M.choose (j + 1) : ℝ)) *
            (((M - K : ℕ) : ℝ) * q) * q ^ j * (1 - q) ^ (M - (j + 1)) := by ring
      _ = (((M - j : ℕ) : ℝ) * (M.choose j : ℝ)) *
            ((K : ℝ) * (1 - q)) * q ^ j * (1 - q) ^ (M - (j + 1)) := by rw [hchoose, hq_rel]
      _ = (((M - j : ℕ) : ℝ) * (K : ℝ)) *
            ((M.choose j : ℝ) * q ^ j * ((1 - q) ^ (M - (j + 1)) * (1 - q))) := by ring
  have hT_le_of_le : ∀ d j : ℕ, j + d = K → T j ≤ T K := fun d ↦ by
    induction d with
    | zero => intro j hj; rw [Nat.add_zero] at hj; exact hj ▸ le_rfl
    | succ d ih =>
      intro j hj
      have hjM : j < M := lt_trans (by omega : j < K) hKM_lt
      have hcoef_le : ((j + 1 : ℕ) : ℝ) * ((M - K : ℕ) : ℝ) ≤ ((M - j : ℕ) : ℝ) * (K : ℝ) := by
        rw [mul_comm ((M - j : ℕ) : ℝ)]
        exact_mod_cast Nat.mul_le_mul (show j + 1 ≤ K by omega) (show M - K ≤ M - j by omega)
      have hcoef_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * ((M - K : ℕ) : ℝ) :=
        mul_pos (Nat.cast_pos.mpr (Nat.succ_pos j))
          (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hKM_lt))
      exact (le_of_mul_le_mul_left ((hadj j hjM).symm ▸
        mul_le_mul_of_nonneg_right hcoef_le (hT_nn j)) hcoef_pos).trans (ih (j + 1) (by omega))
  have hT_le_of_ge : ∀ j : ℕ, K ≤ j → j ≤ M → T j ≤ T K := fun j hjK ↦ by
    induction j, hjK using Nat.le_induction with
    | base => exact fun _ ↦ le_rfl
    | succ j _ ih =>
      intro hj1M; have hjM : j < M := by omega
      have hcoef_le : ((M - j : ℕ) : ℝ) * (K : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * ((M - K : ℕ) : ℝ) := by
        rw [mul_comm ((j + 1 : ℕ) : ℝ)]
        exact_mod_cast Nat.mul_le_mul (show M - j ≤ M - K by omega) (show K ≤ j + 1 by omega)
      have hcoef_pos : (0 : ℝ) < ((M - j : ℕ) : ℝ) * (K : ℝ) :=
        mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hjM)) (Nat.cast_pos.mpr hK_pos)
      exact (le_of_mul_le_mul_left ((hadj j hjM) ▸
        mul_le_mul_of_nonneg_right hcoef_le (hT_nn (j + 1))) hcoef_pos).trans (ih hjM.le)
  have hsum_one : ∑ j ∈ Finset.range (M + 1), T j = 1 := by
    have hbin := add_pow q (1 - q) M
    rw [add_sub_cancel, one_pow] at hbin; rw [hbin]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [T]; ring
  have hone_le : 1 ≤ ((M : ℝ) + 1) * T K := by
    calc (1 : ℝ) = ∑ j ∈ Finset.range (M + 1), T j := hsum_one.symm
      _ ≤ ∑ _j ∈ Finset.range (M + 1), T K := Finset.sum_le_sum fun j hj ↦ by
          rcases le_or_gt j K with h | h
          · exact hT_le_of_le (K - j) j (by omega)
          · exact hT_le_of_ge j h.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = ((M : ℝ) + 1) * T K := by simp [Nat.cast_add, Nat.cast_one]
  set E : ℝ := (M : ℝ) * (q * Real.log q + (1 - q) * Real.log (1 - q))
  have hTK_eq : T K = (M.choose K : ℝ) * Real.exp E := by
    dsimp only [T]; rw [mul_assoc]
    congr 1
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos, ← Real.rpow_natCast,
      Real.rpow_def_of_pos h1q_pos, ← Real.exp_add]
    congr 1; dsimp only [E]
    have hMq : (M : ℝ) * q = (K : ℝ) := mul_div_cancel₀ _ hM_real.ne'
    have hM1q : (M : ℝ) * (1 - q) = ((M - K : ℕ) : ℝ) := by
      rw [h1q_eq, mul_div_cancel₀ _ hM_real.ne']
    linear_combination -Real.log q * hMq - Real.log (1 - q) * hM1q
  rw [hTK_eq] at hone_le
  have hexp_inv : Real.exp (-E) * Real.exp E = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [show -(M : ℝ) * (q * Real.log q + (1 - q) * Real.log (1 - q)) = -E by dsimp [E]; ring]
  calc (1 / ((M : ℝ) + 1)) * Real.exp (-E)
      ≤ (1 / ((M : ℝ) + 1)) * Real.exp (-E) *
          (((M : ℝ) + 1) * ((M.choose K : ℝ) * Real.exp E)) :=
        le_mul_of_one_le_right (by positivity) hone_le
    _ = ((1 / ((M : ℝ) + 1)) * ((M : ℝ) + 1)) *
          (Real.exp (-E) * Real.exp E) * (M.choose K : ℝ) := by ring
    _ = (M.choose K : ℝ) := by rw [one_div_mul_cancel hM1_pos.ne', hexp_inv, mul_one, one_mul]

/-- Free-energy rate functional $f(k_1, \dots, k_m)$ for spin-density profile $k \in [0, 1]^m$ on
part proportions $p$:
$$f(k) = \frac{\beta}{2}\Bigl(\Bigl(\sum_i (2k_i - 1)p_i\Bigr)^2 - \sum_i (2k_i - 1)^2 p_i^2\Bigr)
  - \sum_i p_i \bigl((1 - k_i)\ln(1 - k_i) + k_i \ln k_i\bigr).$$ -/
noncomputable def freeEnergyRate {m : ℕ} (p : Fin m → ℝ) (β : ℝ) (k : Fin m → ℝ) : ℝ :=
  (β / 2) * ((∑ i : Fin m, (2 * k i - 1) * p i) ^ 2 -
      ∑ i : Fin m, (2 * k i - 1) ^ 2 * p i ^ 2) -
    ∑ i : Fin m, p i * ((1 - k i) * Real.log (1 - k i) + k i * Real.log (k i))

/-- Definitional unfolding of `freeEnergyRate`. -/
theorem freeEnergyRate_def {m : ℕ} (p : Fin m → ℝ) (β : ℝ) (k : Fin m → ℝ) :
    freeEnergyRate p β k =
      (β / 2) * ((∑ i : Fin m, (2 * k i - 1) * p i) ^ 2 -
          ∑ i : Fin m, (2 * k i - 1) ^ 2 * p i ^ 2) -
        ∑ i : Fin m, p i * ((1 - k i) * Real.log (1 - k i) + k i * Real.log (k i)) := rfl

/-- Directional slice $f(\gamma) = f((1/2, \dots, 1/2) + \gamma v)$ of the free-energy rate along
direction $v : \mathrm{Fin}\,m \to \mathbb{R}$:
$$f(\gamma) = 2\beta\gamma^2\Bigl(\Bigl(\sum_i v_i p_i\Bigr)^2 - \sum_i v_i^2 p_i^2\Bigr)
  - \sum_i p_i \bigl((1/2 - \gamma v_i)\ln(1/2 - \gamma v_i) +
    (1/2 + \gamma v_i)\ln(1/2 + \gamma v_i)\bigr).$$ -/
noncomputable def freeEnergyDir {m : ℕ} (p : Fin m → ℝ) (β : ℝ) (v : Fin m → ℝ) (γ : ℝ) : ℝ :=
  2 * β * γ ^ 2 * ((∑ i : Fin m, v i * p i) ^ 2 - ∑ i : Fin m, v i ^ 2 * p i ^ 2) -
    ∑ i : Fin m, p i * ((1 / 2 - γ * v i) * Real.log (1 / 2 - γ * v i) +
      (1 / 2 + γ * v i) * Real.log (1 / 2 + γ * v i))

/-- Definitional unfolding of `freeEnergyDir`. -/
theorem freeEnergyDir_def {m : ℕ} (p : Fin m → ℝ) (β : ℝ) (v : Fin m → ℝ) (γ : ℝ) :
    freeEnergyDir p β v γ =
      2 * β * γ ^ 2 * ((∑ i : Fin m, v i * p i) ^ 2 - ∑ i : Fin m, v i ^ 2 * p i ^ 2) -
        ∑ i : Fin m, p i * ((1 / 2 - γ * v i) * Real.log (1 / 2 - γ * v i) +
          (1 / 2 + γ * v i) * Real.log (1 / 2 + γ * v i)) := rfl

/-- Evaluating `freeEnergyRate` at `k_i = 1 / 2 + γ * v_i` coincides with `freeEnergyDir`. -/
theorem freeEnergyRate_add_const_half {m : ℕ} (p : Fin m → ℝ) (β : ℝ) (v : Fin m → ℝ) (γ : ℝ) :
    freeEnergyRate p β (fun i ↦ 1 / 2 + γ * v i) = freeEnergyDir p β v γ := by
  rw [freeEnergyRate_def, freeEnergyDir_def]
  have hlin : ∑ i : Fin m, (2 * (1 / 2 + γ * v i) - 1) * p i = 2 * γ * ∑ i : Fin m, v i * p i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsq : ∑ i : Fin m, (2 * (1 / 2 + γ * v i) - 1) ^ 2 * p i ^ 2 =
      4 * γ ^ 2 * ∑ i : Fin m, v i ^ 2 * p i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hent : ∑ i : Fin m, p i *
        ((1 - (1 / 2 + γ * v i)) * Real.log (1 - (1 / 2 + γ * v i)) +
          (1 / 2 + γ * v i) * Real.log (1 / 2 + γ * v i)) =
      ∑ i : Fin m, p i * ((1 / 2 - γ * v i) * Real.log (1 / 2 - γ * v i) +
        (1 / 2 + γ * v i) * Real.log (1 / 2 + γ * v i)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show (1 : ℝ) - (1 / 2 + γ * v i) = 1 / 2 - γ * v i by ring]
  rw [hlin, hsq, hent]; ring

/-- At `γ = 0`, `freeEnergyDir p β v 0 = log 2` whenever `∑ i, p i = 1`. -/
theorem freeEnergyDir_zero {m : ℕ} {p : Fin m → ℝ} (hp_sum : ∑ i : Fin m, p i = 1)
    (β : ℝ) (v : Fin m → ℝ) :
    freeEnergyDir p β v 0 = Real.log 2 := by
  rw [freeEnergyDir_def]
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hterm (i : Fin m) :
      p i * ((1 / 2 - 0 * v i) * Real.log (1 / 2 - 0 * v i) +
        (1 / 2 + 0 * v i) * Real.log (1 / 2 + 0 * v i)) = -p i * Real.log 2 := by
    simp only [zero_mul, sub_zero, add_zero, hlog]; ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, Finset.sum_neg_distrib, hp_sum]; ring

private lemma hasDerivAt_mul_log {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) (hpos : 0 < g x) :
    HasDerivAt (fun t ↦ g t * Real.log (g t)) (g' * (Real.log (g x) + 1)) x :=
  (hg.mul (hg.log hpos.ne')).congr_deriv (by field_simp [hpos.ne'])

/-- **First derivative of `freeEnergyDir`** for `∀ i, |γ * v i| < 1 / 2`:
$$f'(\gamma) = 4\beta\gamma\Bigl(\Bigl(\sum_i v_i p_i\Bigr)^2 - \sum_i v_i^2 p_i^2\Bigr)
  - \sum_i p_i v_i\bigl(-\ln(1/2 - \gamma v_i) + \ln(1/2 + \gamma v_i)\bigr).$$ -/
theorem hasDerivAt_freeEnergyDir {m : ℕ} (p : Fin m → ℝ) (β : ℝ) (v : Fin m → ℝ) {γ : ℝ}
    (hγ : ∀ i : Fin m, |γ * v i| < 1 / 2) :
    HasDerivAt (freeEnergyDir p β v)
      (4 * β * γ * ((∑ i : Fin m, v i * p i) ^ 2 - ∑ i : Fin m, v i ^ 2 * p i ^ 2) -
        ∑ i : Fin m, p i * v i *
          (-Real.log (1 / 2 - γ * v i) + Real.log (1 / 2 + γ * v i))) γ := by
  set D : ℝ := (∑ i : Fin m, v i * p i) ^ 2 - ∑ i : Fin m, v i ^ 2 * p i ^ 2
  have hquad : HasDerivAt (fun t : ℝ ↦ 2 * β * t ^ 2 * D) (4 * β * γ * D) γ :=
    (((by simpa using hasDerivAt_pow 2 γ : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * γ) γ).const_mul
      (2 * β)).mul_const D).congr_deriv (by ring)
  refine hquad.fun_sub (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ ?_)
  have habs := abs_lt.mp (hγ i)
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / 2 - t * v i) (-v i) γ :=
    ((hasDerivAt_const γ (1 / 2 : ℝ)).fun_sub
      ((hasDerivAt_id γ).mul_const (v i))).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t : ℝ ↦ 1 / 2 + t * v i) (v i) γ :=
    ((hasDerivAt_const γ (1 / 2 : ℝ)).fun_add
      ((hasDerivAt_id γ).mul_const (v i))).congr_deriv (by ring)
  exact (((hasDerivAt_mul_log hd1 (by linarith)).fun_add
    (hasDerivAt_mul_log hd2 (by linarith))).const_mul (p i)).congr_deriv (by ring)

/-- **Second derivative of `freeEnergyDir`** for `∀ i, |γ * v i| < 1 / 2`:
$$f''(\gamma) = 4\beta\Bigl(\Bigl(\sum_i v_i p_i\Bigr)^2 - \sum_i v_i^2 p_i^2\Bigr)
  - \sum_i p_i v_i^2\Bigl(\frac{1}{1/2 - \gamma v_i} + \frac{1}{1/2 + \gamma v_i}\Bigr).$$ -/
theorem hasDerivAt_deriv_freeEnergyDir {m : ℕ} (p : Fin m → ℝ) (β : ℝ) (v : Fin m → ℝ) {γ : ℝ}
    (hγ : ∀ i : Fin m, |γ * v i| < 1 / 2) :
    HasDerivAt (deriv (freeEnergyDir p β v))
      (4 * β * ((∑ i : Fin m, v i * p i) ^ 2 - ∑ i : Fin m, v i ^ 2 * p i ^ 2) -
        ∑ i : Fin m, p i * v i ^ 2 *
          (1 / (1 / 2 - γ * v i) + 1 / (1 / 2 + γ * v i))) γ := by
  set D : ℝ := (∑ i : Fin m, v i * p i) ^ 2 - ∑ i : Fin m, v i ^ 2 * p i ^ 2
  have hopen : IsOpen {t : ℝ | ∀ i : Fin m, |t * v i| < 1 / 2} := by
    rw [show {t : ℝ | ∀ i : Fin m, |t * v i| < 1 / 2} =
      ⋂ i : Fin m, {t : ℝ | |t * v i| < 1 / 2} by ext t; simp]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt (continuous_abs.comp (continuous_id.mul continuous_const)) continuous_const
  have hev : deriv (freeEnergyDir p β v) =ᶠ[𝓝 γ] fun t ↦ 4 * β * t * D -
      ∑ i : Fin m, p i * v i * (-Real.log (1 / 2 - t * v i) + Real.log (1 / 2 + t * v i)) := by
    filter_upwards [hopen.mem_nhds hγ] with t ht; exact (hasDerivAt_freeEnergyDir p β v ht).deriv
  rw [hev.hasDerivAt_iff]
  have hquad : HasDerivAt (fun t : ℝ ↦ 4 * β * t * D) (4 * β * D) γ := by
    simpa using ((hasDerivAt_id γ).const_mul (4 * β)).mul_const D
  refine hquad.fun_sub (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ ?_)
  have habs := abs_lt.mp (hγ i)
  have hpos1 : 0 < 1 / 2 - γ * v i := by linarith
  have hpos2 : 0 < 1 / 2 + γ * v i := by linarith
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / 2 - t * v i) (-v i) γ :=
    ((hasDerivAt_const γ (1 / 2 : ℝ)).fun_sub
      ((hasDerivAt_id γ).mul_const (v i))).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t : ℝ ↦ 1 / 2 + t * v i) (v i) γ :=
    ((hasDerivAt_const γ (1 / 2 : ℝ)).fun_add
      ((hasDerivAt_id γ).mul_const (v i))).congr_deriv (by ring)
  exact (((hd1.log hpos1.ne').fun_neg.fun_add (hd2.log hpos2.ne')).const_mul
    (p i * v i)).congr_deriv (by field_simp [hpos1.ne', hpos2.ne'])

/-- At `γ = 0`, the first derivative of `freeEnergyDir` vanishes. -/
@[simp, grind =]
theorem deriv_freeEnergyDir_zero {m : ℕ} (p : Fin m → ℝ) (β : ℝ) (v : Fin m → ℝ) :
    deriv (freeEnergyDir p β v) 0 = 0 := by
  rw [(hasDerivAt_freeEnergyDir p β v (γ := 0) (fun _ ↦ by norm_num)).deriv]; simp

/-- At `γ = 0`, `f''(0) = 4 * β * ((∑ v_i p_i)^2 - ∑ v_i^2 p_i^2) - 4 * ∑ p_i v_i^2`. -/
theorem deriv_deriv_freeEnergyDir_zero {m : ℕ} (p : Fin m → ℝ) (β : ℝ) (v : Fin m → ℝ) :
    deriv (deriv (freeEnergyDir p β v)) 0 =
      4 * β * ((∑ i : Fin m, v i * p i) ^ 2 - ∑ i : Fin m, v i ^ 2 * p i ^ 2) -
        4 * ∑ i : Fin m, p i * v i ^ 2 := by
  rw [(hasDerivAt_deriv_freeEnergyDir p β v (γ := 0) (fun _ ↦ by norm_num)).deriv]
  congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by norm_num; ring

/-- Along the Perron left eigenvector `perronLeftVec p`, `f''(0) > 0` whenever `2 ≤ m`,
`∀ i, 0 < p i`, and `betaCr p < β`. -/
theorem deriv_deriv_freeEnergyDir_perronLeftVec_zero_pos {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) {β : ℝ} (hβ : betaCr p < β) :
    0 < deriv (deriv (freeEnergyDir p β (perronLeftVec p))) 0 := by
  rw [deriv_deriv_freeEnergyDir_zero]
  have hcr := betaCr_eq_quad_ratio hm hp
  rw [hcr, div_lt_iff₀ (quad_denom_pos hm hp)] at hβ
  have hcomm : ∑ i : Fin m, p i * perronLeftVec p i ^ 2 =
      ∑ i : Fin m, perronLeftVec p i ^ 2 * p i := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  linarith

private lemma binEntropy_symm_upper {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    (1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) ≤ u ^ 2 + u ^ 4 := by
  let φ : ℝ → ℝ := fun t ↦
    t ^ 2 + t ^ 4 - ((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t))
  let φ' : ℝ → ℝ := fun t ↦ 2 * t + 4 * t ^ 3 - (Real.log (1 + t) - Real.log (1 - t))
  have hd1 : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have ht2 : 0 < 1 - t := by linarith [ht.2, hu1]
    have hp2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have hp4 : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
    have hl1 := hasDerivAt_mul_log ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)) ht1
    have hl2 := hasDerivAt_mul_log ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)) ht2
    exact ((hp2.add hp4).sub (hl1.add hl2)).congr_deriv (by dsimp [φ']; ring)
  have hd2 : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt φ' (2 * t ^ 2 * (5 - 6 * t ^ 2) / (1 - t ^ 2)) t := fun t ht ↦ by
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have ht2 : 0 < 1 - t := by linarith [ht.2, hu1]
    have hden : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2, hu1]
    have hp1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have hp3 : HasDerivAt (fun s : ℝ ↦ 4 * s ^ 3) (12 * t ^ 2) t :=
      ((hasDerivAt_pow 3 t).const_mul 4).congr_deriv (by push_cast; ring)
    have hl1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).log ht1.ne'
    have hl2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-(1 - t)⁻¹) t :=
      (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).log ht2.ne').congr_deriv
        (by simp [neg_div])
    exact ((hp1.add hp3).sub (hl1.sub hl2)).congr_deriv
      (by field_simp [ht1.ne', ht2.ne', hden]; ring)
  have hmono2 : MonotoneOn φ' (Set.Icc 0 u) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc 0 u) (fun t ht ↦ (hd2 t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd2 t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ by
      have hm := interior_subset ht
      exact div_nonneg (mul_nonneg (by positivity) (by nlinarith [hm.1, hm.2, hu1]))
        (by nlinarith [hm.1, hm.2, hu1])
  have hmono1 : MonotoneOn φ (Set.Icc 0 u) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc 0 u) (fun t ht ↦ (hd1 t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd1 t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ by
      have hm := interior_subset ht
      simpa [φ'] using hmono2 (Set.left_mem_Icc.mpr hu0) hm hm.1
  have hval := hmono1 (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0] at hval; dsimp only [φ] at hval; linarith

/-- **Strict positivity of the free-energy gain above `log 2` in the low-temperature regime**:
for `2 ≤ m`, `∀ i, 0 < p i`, `∑ i, p i = 1`, and `betaCr p < β`, there exists `γ > 0` with
`∀ i, γ * perronLeftVec p i < 1 / 4` such that
`Real.log 2 < freeEnergyDir p β (perronLeftVec p) γ`. -/
theorem exists_gamma_freeEnergyDir_gt_log_two {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1)
    {β : ℝ} (hβ : betaCr p < β) :
    ∃ γ : ℝ, 0 < γ ∧ (∀ i : Fin m, γ * perronLeftVec p i < 1 / 4) ∧
      Real.log 2 < freeEnergyDir p β (perronLeftVec p) γ := by
  have hm0 : 0 < m := by omega
  set a := perronLeftVec p
  have ha_pos : ∀ i, 0 < a i := perronLeftVec_pos hp_pos
  have ha_le_one (i : Fin m) : a i ≤ 1 := by
    rw [← sum_perronLeftVec_eq_one hm0 hp_pos]
    exact Finset.single_le_sum (fun j _ ↦ (ha_pos j).le) (Finset.mem_univ i)
  set D : ℝ := (∑ i : Fin m, a i * p i) ^ 2 - ∑ i : Fin m, a i ^ 2 * p i ^ 2
  have hD_pos : 0 < D := quad_denom_pos hm hp_pos
  set S₂ : ℝ := ∑ i : Fin m, a i ^ 2 * p i
  set S₄ : ℝ := ∑ i : Fin m, a i ^ 4 * p i
  have hS₄_pos : 0 < S₄ := by
    have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
    exact Finset.sum_pos (fun i _ ↦ mul_pos (pow_pos (ha_pos i) 4) (hp_pos i)) Finset.univ_nonempty
  have hδ_pos : 0 < β * D - S₂ := by
    have hcr := betaCr_eq_quad_ratio hm hp_pos
    rw [hcr, div_lt_iff₀ hD_pos] at hβ; dsimp only [D, S₂]; linarith
  set δ : ℝ := β * D - S₂
  set γ : ℝ := min (1 / 5 : ℝ) (Real.sqrt (δ / (8 * S₄)))
  have hγ_pos : 0 < γ := lt_min (by norm_num) (Real.sqrt_pos.mpr (div_pos hδ_pos (by positivity)))
  have hγ_sq_le : 4 * γ ^ 2 * S₄ ≤ δ / 2 := by
    have hsq : γ ^ 2 ≤ δ / (8 * S₄) := (pow_le_pow_left₀ hγ_pos.le (min_le_right _ _) 2).trans_eq
      (Real.sq_sqrt (div_nonneg hδ_pos.le (by positivity)))
    have hmul := mul_le_mul_of_nonneg_right hsq (show (0 : ℝ) ≤ 4 * S₄ by positivity)
    have hrhs : δ / (8 * S₄) * (4 * S₄) = δ / 2 := by field_simp [hS₄_pos.ne']; ring
    linarith
  have hγa_lt (i : Fin m) : γ * a i < 1 / 4 := by
    nlinarith [ha_le_one i, ha_pos i, hγ_pos, min_le_left (1 / 5 : ℝ) (Real.sqrt (δ / (8 * S₄)))]
  refine ⟨γ, hγ_pos, hγa_lt, ?_⟩
  have hent_bound (i : Fin m) :
      (1 / 2 - γ * a i) * Real.log (1 / 2 - γ * a i) +
        (1 / 2 + γ * a i) * Real.log (1 / 2 + γ * a i) ≤
      -Real.log 2 + 2 * γ ^ 2 * a i ^ 2 + 8 * γ ^ 4 * a i ^ 4 := by
    set u : ℝ := 2 * γ * a i
    have hu0 : 0 ≤ u := mul_nonneg (mul_nonneg zero_le_two hγ_pos.le) (ha_pos i).le
    have hu1 : u ≤ 1 / 2 := by dsimp [u]; linarith [hγa_lt i]
    rw [show 1 / 2 - γ * a i = (1 - u) / 2 by dsimp [u]; ring,
      show 1 / 2 + γ * a i = (1 + u) / 2 by dsimp [u]; ring,
      Real.log_div (by linarith : (0 : ℝ) < 1 - u).ne' two_ne_zero,
      Real.log_div (by linarith : (0 : ℝ) < 1 + u).ne' two_ne_zero]
    have hup := binEntropy_symm_upper hu0 hu1
    have hrew : (1 - u) / 2 * (Real.log (1 - u) - Real.log 2) +
        (1 + u) / 2 * (Real.log (1 + u) - Real.log 2) =
      -Real.log 2 + (1 / 2 : ℝ) * ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) := by
      ring
    have hu_pow : (1 / 2 : ℝ) * (u ^ 2 + u ^ 4) = 2 * γ ^ 2 * a i ^ 2 + 8 * γ ^ 4 * a i ^ 4 := by
      dsimp [u]; ring
    linarith
  have hsum_ent : ∑ i : Fin m, p i * ((1 / 2 - γ * a i) * Real.log (1 / 2 - γ * a i) +
      (1 / 2 + γ * a i) * Real.log (1 / 2 + γ * a i)) ≤
      -Real.log 2 + 2 * γ ^ 2 * S₂ + 8 * γ ^ 4 * S₄ := by
    refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hent_bound i) (hp_pos i).le
      ).trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    have h1 : ∑ x : Fin m, p x * -Real.log 2 = -Real.log 2 := by
      rw [← Finset.sum_mul, hp_sum]; ring
    have h2 : ∑ x : Fin m, p x * (2 * γ ^ 2 * a x ^ 2) = 2 * γ ^ 2 * S₂ := by
      dsimp only [S₂]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h3 : ∑ x : Fin m, p x * (8 * γ ^ 4 * a x ^ 4) = 8 * γ ^ 4 * S₄ := by
      dsimp only [S₄]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, h2, h3]
  rw [freeEnergyDir_def]
  have hgain : 0 < 2 * γ ^ 2 * δ - 8 * γ ^ 4 * S₄ := by
    rw [show 2 * γ ^ 2 * δ - 8 * γ ^ 4 * S₄ = 2 * γ ^ 2 * (δ - 4 * γ ^ 2 * S₄) by ring]
    exact mul_pos (by positivity) (by linarith)
  dsimp only [a, D, δ] at hsum_ent hgain ⊢; linarith

end FreeEnergyAndTypes

/-! ### 4. Main low-temperature slow-mixing theorems -/

section LowTempSlowMixing

private lemma card_bool_fun_true_eq_choose (M K : ℕ) :
    (Finset.univ.filter fun g : Fin M → Bool ↦
      (Finset.univ.filter fun v : Fin M ↦ g v = true).card = K).card = M.choose K := by
  have hbij : (Finset.univ.filter fun g : Fin M → Bool ↦
      (Finset.univ.filter fun v : Fin M ↦ g v = true).card = K).card =
      ((Finset.univ : Finset (Fin M)).powersetCard K).card := by
    refine Finset.card_bij (fun g _ ↦ Finset.univ.filter fun v ↦ g v = true) ?_ ?_ ?_
    · exact fun _ hg ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp hg).2⟩
    · intro g₁ _ g₂ _ heq; ext v
      have hmem := Finset.ext_iff.mp heq v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact Bool.eq_iff_iff.mpr hmem
    · intro S hS
      let g : Fin M → Bool := fun v ↦ decide (v ∈ S)
      have hfilt : (Finset.univ.filter fun v : Fin M ↦ g v = true) = S := by ext v; simp [g]
      exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g,
        hfilt.symm ▸ (Finset.mem_powersetCard.mp hS).2⟩, hfilt⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_fiber_configToMagState {m : ℕ} (sizes : Fin m → ℕ) (s : MagState sizes) :
    (Finset.univ.filter fun σ : Config sizes ↦ configToMagState sizes σ = s).card =
      ∏ i : Fin m, (sizes i).choose (s i).1 := by
  let S : ∀ i : Fin m, Finset (Fin (sizes i) → Bool) := fun i ↦
    Finset.univ.filter fun g ↦
      (Finset.univ.filter fun v : Fin (sizes i) ↦ g v = true).card = (s i).1
  have hbij : (Finset.univ.filter fun σ : Config sizes ↦ configToMagState sizes σ = s).card =
      (Fintype.piFinset S).card := by
    refine Finset.card_bij (fun σ _ i v ↦ σ ⟨i, v⟩) ?_ ?_ ?_
    · intro σ hσ; rw [Fintype.mem_piFinset]; intro i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        congrArg (fun x : Fin (sizes i + 1) ↦ x.1) (congrFun (Finset.mem_filter.mp hσ).2 i)⟩
    · intro σ₁ _ σ₂ _ heq; ext ⟨i, v⟩; exact congrFun (congrFun heq i) v
    · intro g hg; rw [Fintype.mem_piFinset] at hg
      exact ⟨fun u ↦ g u.1 u.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        funext fun i ↦ Fin.ext (Finset.mem_filter.mp (hg i)).2⟩, rfl⟩
  rw [hbij, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun i _ ↦ card_bool_fun_true_eq_choose (sizes i) (s i).1

private lemma sum_isingBoltzmannWeight_posMagCut_ge {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) (β : ℝ) (s : MagState sizes)
    (hs_pos : 0 < ∑ i : Fin m, magOfState sizes s i) :
    (∏ i : Fin m, (1 / ((sizes i : ℝ) + 1))) *
        Real.exp ((totalVertices sizes : ℝ) *
          freeEnergyRate (partProp sizes) β (fun i ↦ ((s i).1 : ℝ) / (sizes i : ℝ))) ≤
      ∑ σ ∈ posMagCut sizes, isingBoltzmannWeight β (multipartiteCoupling sizes) 0 σ := by
  have hn : 0 < totalVertices sizes := totalVertices_pos hm hpos
  have hn_real : (0 : ℝ) < (totalVertices sizes : ℝ) := Nat.cast_pos.mpr hn
  set kHat : Fin m → ℝ := fun i ↦ ((s i).1 : ℝ) / (sizes i : ℝ)
  set F : Finset (Config sizes) :=
    Finset.univ.filter fun σ : Config sizes ↦ configToMagState sizes σ = s
  have hF_sub : F ⊆ posMagCut sizes := fun σ hσ ↦ by
    rw [mem_posMagCut]
    have hmag : ∑ i : Fin m, blockMag sizes σ i = ∑ i : Fin m, magOfState sizes s i :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← magOfState_configToMagState, (Finset.mem_filter.mp hσ).2]
    rwa [hmag]
  have hmag_eq (i : Fin m) : magOfState sizes s i = (2 * kHat i - 1) * partProp sizes i := by
    have hi_ne : (sizes i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hpos i)).ne'
    rw [magOfState_def, partProp_def]; dsimp only [kHat]; field_simp [hi_ne, hn_real.ne']
  have hw_eq (σ : Config sizes) (hσ : σ ∈ F) :
      isingBoltzmannWeight β (multipartiteCoupling sizes) 0 σ =
        Real.exp ((totalVertices sizes : ℝ) * ((β / 2) *
          ((∑ i : Fin m, (2 * kHat i - 1) * partProp sizes i) ^ 2 -
            ∑ i : Fin m, (2 * kHat i - 1) ^ 2 * partProp sizes i ^ 2))) := by
    have hbm (i : Fin m) : blockMag sizes σ i = (2 * kHat i - 1) * partProp sizes i := by
      rw [← magOfState_configToMagState, (Finset.mem_filter.mp hσ).2, hmag_eq]
    rw [isingBoltzmannWeight_def, isingHamiltonian_multipartite hn σ]
    congr 1; simp_rw [hbm, mul_pow]; ring
  have hchoose_prod : (∏ i : Fin m, (1 / ((sizes i : ℝ) + 1))) *
      Real.exp (-(totalVertices sizes : ℝ) * ∑ i : Fin m, partProp sizes i *
        ((1 - kHat i) * Real.log (1 - kHat i) + kHat i * Real.log (kHat i))) ≤ (F.card : ℝ) := by
    rw [card_fiber_configToMagState, Nat.cast_prod]
    have hprod_le : ∏ i : Fin m, ((1 / ((sizes i : ℝ) + 1)) * Real.exp (-(sizes i : ℝ) *
        (kHat i * Real.log (kHat i) + (1 - kHat i) * Real.log (1 - kHat i)))) ≤
        ∏ i : Fin m, ((sizes i).choose (s i).1 : ℝ) := by
      gcongr with i
      exact inv_succ_mul_exp_neg_binEntropy_le_choose (Nat.le_of_lt_succ (s i).2)
    refine le_trans ?_ hprod_le
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    refine le_of_eq (congrArg _ (congrArg Real.exp ?_))
    rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linear_combination -((1 - kHat i) * Real.log (1 - kHat i) + kHat i * Real.log (kHat i)) *
      totalVertices_mul_partProp hn i
  set E_quad : ℝ := (β / 2) * ((∑ i : Fin m, (2 * kHat i - 1) * partProp sizes i) ^ 2 -
    ∑ i : Fin m, (2 * kHat i - 1) ^ 2 * partProp sizes i ^ 2)
  set E_ent : ℝ := ∑ i : Fin m, partProp sizes i *
    ((1 - kHat i) * Real.log (1 - kHat i) + kHat i * Real.log (kHat i))
  calc (∏ i : Fin m, (1 / ((sizes i : ℝ) + 1))) *
          Real.exp ((totalVertices sizes : ℝ) * freeEnergyRate (partProp sizes) β kHat)
      = ((∏ i : Fin m, (1 / ((sizes i : ℝ) + 1))) *
          Real.exp (-(totalVertices sizes : ℝ) * E_ent)) *
          Real.exp ((totalVertices sizes : ℝ) * E_quad) := by
        rw [mul_assoc, ← Real.exp_add, freeEnergyRate_def]; congr 2; dsimp [E_quad, E_ent]; ring
    _ ≤ (F.card : ℝ) * Real.exp ((totalVertices sizes : ℝ) * E_quad) :=
        mul_le_mul_of_nonneg_right hchoose_prod (Real.exp_pos _).le
    _ = ∑ σ ∈ F, isingBoltzmannWeight β (multipartiteCoupling sizes) 0 σ := by
        rw [Finset.sum_congr rfl hw_eq, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ σ ∈ posMagCut sizes, isingBoltzmannWeight β (multipartiteCoupling sizes) 0 σ :=
        Finset.sum_le_sum_of_subset_of_nonneg hF_sub
          fun σ _ _ ↦ (isingBoltzmannWeight_pos _ _ _ σ).le

private lemma one_le_glauberMixingTime_of_two_le {m : ℕ} {sizes : Fin m → ℕ}
    (hn2 : 2 ≤ totalVertices sizes) (β : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 3 / 4) :
    1 ≤ glauberMixingTime sizes β ε := by
  have hn : 0 < totalVertices sizes := by omega
  have hprob := isProbDist_gibbsVec sizes β
  have hcard_ge : 4 ≤ Fintype.card (Config sizes) := by
    rw [Fintype.card_fun, Fintype.card_bool, card_multipartiteVertex]
    exact (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hn2
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : Config sizes, gibbsVec sizes β σ₀ ≤ 1 / 4 := by
    by_contra hall; push Not at hall
    have hsum_gt : (Fintype.card (Config sizes) : ℝ) * (1 / 4 : ℝ) <
        ∑ σ : Config sizes, gibbsVec sizes β σ := by
      simpa using Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun σ _ ↦ hall σ
    have hcard_real : (4 : ℝ) ≤ (Fintype.card (Config sizes) : ℝ) := by exact_mod_cast hcard_ge
    linarith [hprob.sum_eq_one]
  have htv0 : 3 / 4 ≤ glauberMaxTvDist sizes β 0 := by
    classical
    let δ : Config sizes → ℝ := Pi.single σ₀ 1
    have hδ : IsProbDist δ := isProbDist_pi_single σ₀
    have habs := abs_sum_sub_le_tvDistVec (hδ.sum_eq_one.trans hprob.sum_eq_one.symm) {σ₀}
    simp only [Finset.sum_singleton, δ, Pi.single_eq_same] at habs
    have h2 := Matrix.tvDistVec_vecMul_pow_le_maxTvDist (glauberMatrix sizes β)
      (gibbsVec sizes β) 0 hδ
    rw [pow_zero, Matrix.vecMul_one, ← glauberMaxTvDist_def] at h2
    linarith [le_abs_self (1 - gibbsVec sizes β σ₀)]
  have hatt : glauberMaxTvDist sizes β (glauberMixingTime sizes β ε) ≤ ε :=
    (isPrimitive_glauberMatrix hn β).maxTvDist_mixingTime_le
      (isStochasticMatrix_glauberMatrix hn β) (isStationaryMeasure_glauberMatrix hn β) hprob hε0
  by_contra hlt
  have hzero : glauberMixingTime sizes β ε = 0 := by omega
  rw [hzero] at hatt; linarith

private lemma tendsto_freeEnergyRate_of_tendsto {m : ℕ} {p k : Fin m → ℝ} (β : ℝ)
    (hk0 : ∀ i, 0 < k i) (hk1 : ∀ i, k i < 1) {q k' : ℕ → Fin m → ℝ}
    (hq : ∀ i, Tendsto (fun r ↦ q r i) atTop (𝓝 (p i)))
    (hk' : ∀ i, Tendsto (fun r ↦ k' r i) atTop (𝓝 (k i))) :
    Tendsto (fun r ↦ freeEnergyRate (q r) β (k' r)) atTop (𝓝 (freeEnergyRate p β k)) := by
  simp only [freeEnergyRate_def]
  have hlin : Tendsto (fun r ↦ ∑ i : Fin m, (2 * k' r i - 1) * q r i) atTop
      (𝓝 (∑ i : Fin m, (2 * k i - 1) * p i)) :=
    tendsto_finsetSum _ fun i _ ↦
      ((tendsto_const_nhds.mul (hk' i)).sub tendsto_const_nhds).mul (hq i)
  have hsq : Tendsto (fun r ↦ ∑ i : Fin m, (2 * k' r i - 1) ^ 2 * q r i ^ 2) atTop
      (𝓝 (∑ i : Fin m, (2 * k i - 1) ^ 2 * p i ^ 2)) :=
    tendsto_finsetSum _ fun i _ ↦
      (((tendsto_const_nhds.mul (hk' i)).sub tendsto_const_nhds).pow 2).mul ((hq i).pow 2)
  have hent : Tendsto (fun r ↦ ∑ i : Fin m, q r i *
      ((1 - k' r i) * Real.log (1 - k' r i) + k' r i * Real.log (k' r i))) atTop
      (𝓝 (∑ i : Fin m, p i * ((1 - k i) * Real.log (1 - k i) + k i * Real.log (k i)))) := by
    refine tendsto_finsetSum _ fun i _ ↦ (hq i).mul ?_
    have hsub : Tendsto (fun r ↦ 1 - k' r i) atTop (𝓝 (1 - k i)) :=
      tendsto_const_nhds.sub (hk' i)
    exact (hsub.mul ((Real.continuousAt_log (sub_pos.mpr (hk1 i)).ne').tendsto.comp hsub)).add
      ((hk' i).mul ((Real.continuousAt_log (hk0 i).ne').tendsto.comp (hk' i)))
  exact (tendsto_const_nhds.mul ((hlin.pow 2).sub hsq)).sub hent

private lemma tendsto_part_size_atTop {m : ℕ} {p : Fin m → ℝ} (hp_pos : ∀ i, 0 < p i)
    {sizes : ℕ → Fin m → ℕ}
    (hn_tendsto : Tendsto (fun r ↦ totalVertices (sizes r)) atTop atTop)
    (hp_tendsto : ∀ i, Tendsto (fun r ↦ partProp (sizes r) i) atTop (𝓝 (p i))) (i : Fin m) :
    Tendsto (fun r ↦ (sizes r i : ℝ)) atTop atTop := by
  have hprod := (tendsto_natCast_atTop_atTop.comp hn_tendsto).atTop_mul_pos (hp_pos i)
    (hp_tendsto i)
  refine hprod.congr' ?_
  filter_upwards [hn_tendsto.eventually_gt_atTop 0] with r hr
  exact totalVertices_mul_partProp hr i

private lemma eventually_conductance_posMagCut_le {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1)
    {β : ℝ} (hβ : betaCr p < β)
    {sizes : ℕ → Fin m → ℕ} (hsizes_pos : ∀ r i, 0 < sizes r i)
    (hn_tendsto : Tendsto (fun r ↦ totalVertices (sizes r)) atTop atTop)
    (hp_tendsto : ∀ i, Tendsto (fun r ↦ partProp (sizes r) i) atTop (𝓝 (p i))) :
    ∃ η > 0, ∀ᶠ r : ℕ in atTop,
      matrixConductanceRatio (glauberMatrix (sizes r) β) (gibbsVec (sizes r) β)
        (posMagCut (sizes r)) ≤
      Real.exp (β / 2 - 2 * η * (totalVertices (sizes r) : ℝ)) := by
  have hm0 : 0 < m := by omega
  have hβ_pos : 0 < β := lt_trans (betaCr_pos hm hp_pos) hβ
  obtain ⟨γ, hγ_pos, hγa_lt, hf_gt⟩ := exists_gamma_freeEnergyDir_gt_log_two hm hp_pos hp_sum hβ
  set k : Fin m → ℝ := fun i ↦ 1 / 2 + γ * perronLeftVec p i
  have hk_gt_half (i : Fin m) : 1 / 2 < k i := by
    dsimp only [k]; linarith [mul_pos hγ_pos (perronLeftVec_pos hp_pos i)]
  have hk_lt_one (i : Fin m) : k i < 1 := by dsimp only [k]; linarith [hγa_lt i]
  have hrate_gt : Real.log 2 < freeEnergyRate p β k := by rwa [freeEnergyRate_add_const_half]
  set η : ℝ := (freeEnergyRate p β k - Real.log 2) / 4
  have hη_pos : 0 < η := by dsimp [η]; linarith
  let s : ∀ r : ℕ, MagState (sizes r) := fun r i ↦
    ⟨⌊k i * (sizes r i : ℝ)⌋₊, Nat.lt_succ_of_le (by
      have hle : (⌊k i * (sizes r i : ℝ)⌋₊ : ℝ) ≤ (sizes r i : ℝ) :=
        (Nat.floor_le (mul_nonneg (by linarith [hk_gt_half i]) (Nat.cast_nonneg _))).trans
          (by nlinarith [hk_lt_one i, Nat.cast_nonneg (α := ℝ) (sizes r i)])
      exact_mod_cast hle)⟩
  let kHat : ℕ → Fin m → ℝ := fun r i ↦ ((s r i).1 : ℝ) / (sizes r i : ℝ)
  have hkHat_tendsto (i : Fin m) : Tendsto (fun r ↦ kHat r i) atTop (𝓝 (k i)) := by
    have hzero : Tendsto (fun r ↦ 1 / (sizes r i : ℝ)) atTop (𝓝 0) := by
      simp_rw [one_div]
      exact tendsto_inv_atTop_zero.comp (tendsto_part_size_atTop hp_pos hn_tendsto hp_tendsto i)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) hzero
    have hM_pos : (0 : ℝ) < (sizes r i : ℝ) := Nat.cast_pos.mpr (hsizes_pos r i)
    have hfl1 : (⌊k i * (sizes r i : ℝ)⌋₊ : ℝ) ≤ k i * (sizes r i : ℝ) :=
      Nat.floor_le (mul_nonneg (by linarith [hk_gt_half i]) hM_pos.le)
    have hfl2 := Nat.lt_floor_add_one (k i * (sizes r i : ℝ))
    have hrew : kHat r i - k i =
        ((⌊k i * (sizes r i : ℝ)⌋₊ : ℝ) - k i * (sizes r i : ℝ)) / (sizes r i : ℝ) := by
      dsimp only [kHat, s]; field_simp [hM_pos.ne']
    rw [Real.norm_eq_abs, hrew, abs_div, abs_of_pos hM_pos]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hM_pos.le
  have hev_kHat_gt : ∀ᶠ r : ℕ in atTop, ∀ i : Fin m, 1 / 2 < kHat r i :=
    eventually_all.mpr fun i ↦ (hkHat_tendsto i).eventually (Ioi_mem_nhds (hk_gt_half i))
  have hev_rate : ∀ᶠ r : ℕ in atTop,
      Real.log 2 + 3 * η ≤ freeEnergyRate (partProp (sizes r)) β (kHat r) := by
    have ht := tendsto_freeEnergyRate_of_tendsto β
      (fun i ↦ lt_trans (by norm_num) (hk_gt_half i)) hk_lt_one hp_tendsto hkHat_tendsto
    exact (ht.eventually (Ioi_mem_nhds (by dsimp [η]; linarith))).mono fun _ h ↦ h.le
  set c : ℝ := η / (m : ℝ)
  have hc_pos : 0 < c := div_pos hη_pos (Nat.cast_pos.mpr hm0)
  have hev_poly : ∀ᶠ r : ℕ in atTop,
      ((totalVertices (sizes r) : ℝ) + 1) ^ m ≤ Real.exp (η * (totalVertices (sizes r) : ℝ)) := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (4 / c ^ 2)
    filter_upwards [hn_tendsto.eventually_ge_atTop (max N₀ 1)] with r hr
    set n : ℝ := (totalVertices (sizes r) : ℝ)
    have hn_ge1 : 1 ≤ n := by
      simpa only [Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr ((le_max_right N₀ 1).trans hr)
    have hc2n : 4 ≤ n * c ^ 2 := (div_le_iff₀ (sq_pos_of_pos hc_pos)).mp
      (hN₀.trans ((Nat.cast_le (α := ℝ)).mpr ((le_max_left N₀ 1).trans hr)))
    have hquad : n + 1 ≤ (1 + c * n / 2) ^ 2 := by
      have : n ≤ c ^ 2 * n ^ 2 / 4 := by nlinarith
      nlinarith [mul_nonneg hc_pos.le (zero_le_one.trans hn_ge1)]
    have hexp1 : n + 1 ≤ Real.exp (c * n) := by
      have hle := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (c * n / 2)) 2
      have h1 : (c * n / 2 + 1) ^ 2 = (1 + c * n / 2) ^ 2 := by ring
      have h2 : (Real.exp (c * n / 2)) ^ 2 = Real.exp (c * n) := by
        rw [sq, ← Real.exp_add]; ring_nf
      linarith
    calc (n + 1) ^ m ≤ (Real.exp (c * n)) ^ m := pow_le_pow_left₀ (by positivity) hexp1 m
      _ = Real.exp ((m : ℝ) * (c * n)) := (Real.exp_nat_mul (c * n) m).symm
      _ = Real.exp (η * n) := by
          congr 1; dsimp [c]; field_simp [(Nat.cast_pos.mpr hm0).ne']
  refine ⟨η, hη_pos, ?_⟩
  filter_upwards [hev_kHat_gt, hev_rate, hev_poly] with r hkHat_gt hrate_r hpoly_r
  have hn : 0 < totalVertices (sizes r) := totalVertices_pos hm0 (hsizes_pos r)
  set n : ℝ := (totalVertices (sizes r) : ℝ)
  set Z : ℝ := isingPartition β (multipartiteCoupling (sizes r)) 0
  have hZ_pos : 0 < Z := isingPartition_pos β (multipartiteCoupling (sizes r)) 0
  have hs_pos : 0 < ∑ i : Fin m, magOfState (sizes r) (s r) i := by
    have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
    refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    have hi_ne : (sizes r i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hsizes_pos r i)).ne'
    have heq : magOfState (sizes r) (s r) i = (2 * kHat r i - 1) * partProp (sizes r) i := by
      rw [magOfState_def, partProp_def]; dsimp only [kHat]
      field_simp [hi_ne, (Nat.cast_pos.mpr hn).ne']
    rw [heq]; exact mul_pos (by linarith [hkHat_gt i]) (partProp_pos (hsizes_pos r i))
  have hnum_le : matrixEdgeFlow (glauberMatrix (sizes r) β) (gibbsVec (sizes r) β)
      (posMagCut (sizes r)) (posMagCut (sizes r))ᶜ ≤ Real.exp (β / 2 + n * Real.log 2) / Z := by
    refine (matrixEdgeFlow_glauberMatrix_posMagCut_le hn β).trans ?_
    simp only [gibbsVec_def, isingGibbsVec_def, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    refine (sum_isingBoltzmannWeight_nearZeroMagSet_le hn hβ_pos.le).trans_eq ?_
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2),
      ← Real.exp_add]
  have hden_ge : Real.exp (n * Real.log 2 + 2 * η * n) / Z ≤
      ∑ σ ∈ posMagCut (sizes r), gibbsVec (sizes r) β σ := by
    simp only [gibbsVec_def, isingGibbsVec_def, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    refine le_trans ?_ (sum_isingBoltzmannWeight_posMagCut_ge hm0 (hsizes_pos r) β (s r) hs_pos)
    have hprod_inv : Real.exp (-η * n) ≤ ∏ i : Fin m, (1 / ((sizes r i : ℝ) + 1)) := by
      have h1 : Real.exp (-η * n) ≤ 1 / (n + 1) ^ m := by
        rw [neg_mul, Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) hpoly_r
      have h2 : 1 / (n + 1) ^ m ≤ ∏ i : Fin m, (1 / ((sizes r i : ℝ) + 1)) := by
        rw [show 1 / (n + 1) ^ m = ∏ _i : Fin m, (1 / (n + 1)) by simp [one_div]]
        gcongr with i
        have hle_tot : sizes r i ≤ totalVertices (sizes r) :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        exact (Nat.cast_le (α := ℝ)).mpr hle_tot
      exact h1.trans h2
    have hexp_ge : Real.exp (n * (Real.log 2 + 3 * η)) ≤
        Real.exp (n * freeEnergyRate (partProp (sizes r)) β (kHat r)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrate_r
        (Nat.cast_nonneg (totalVertices (sizes r))))
    calc Real.exp (n * Real.log 2 + 2 * η * n)
        = Real.exp (-η * n) * Real.exp (n * (Real.log 2 + 3 * η)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ (∏ i : Fin m, (1 / ((sizes r i : ℝ) + 1))) *
            Real.exp (n * freeEnergyRate (partProp (sizes r)) β (kHat r)) :=
          mul_le_mul hprod_inv hexp_ge (Real.exp_pos _).le
            (Finset.prod_nonneg fun _ _ ↦ by positivity)
  rw [matrixConductanceRatio_def]
  calc matrixEdgeFlow (glauberMatrix (sizes r) β) (gibbsVec (sizes r) β)
          (posMagCut (sizes r)) (posMagCut (sizes r))ᶜ /
          ∑ σ ∈ posMagCut (sizes r), gibbsVec (sizes r) β σ
      ≤ (Real.exp (β / 2 + n * Real.log 2) / Z) / (Real.exp (n * Real.log 2 + 2 * η * n) / Z) :=
        div_le_div₀ (div_nonneg (Real.exp_pos _).le hZ_pos.le) hnum_le
          (div_pos (Real.exp_pos _) hZ_pos) hden_ge
    _ = Real.exp (β / 2 - 2 * η * n) := by
        rw [div_div_div_cancel_right₀ hZ_pos.ne', ← Real.exp_sub]; congr 1; ring

/-- **Low-temperature exponentially slow mixing (general sequence form)**
(`\thlabel{lowtempresult}` in `arXiv:2102.05279`):
for `2 ≤ m`, strictly positive proportions `p` summing to `1`, `betaCr p < β`, any sequence of
complete multipartite graphs `sizes : ℕ → Fin m → ℕ` with nonempty parts,
`totalVertices (sizes r) → ∞`, and `partProp (sizes r) i → p i` for every `i`, and any mixing
threshold `ε ∈ (0, 1 / 2)`, there exist constants `C₁ > 0` and `C₂ > 0` such that
`C₁ * exp (C₂ * totalVertices (sizes r)) ≤ glauberMixingTime (sizes r) β ε` for all `r : ℕ`. -/
theorem exists_exp_le_glauberMixingTime {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1)
    {β : ℝ} (hβ : betaCr p < β)
    {sizes : ℕ → Fin m → ℕ} (hsizes_pos : ∀ r i, 0 < sizes r i)
    (hn_tendsto : Tendsto (fun r ↦ totalVertices (sizes r)) atTop atTop)
    (hp_tendsto : ∀ i, Tendsto (fun r ↦ partProp (sizes r) i) atTop (𝓝 (p i)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ r : ℕ,
      C₁ * Real.exp (C₂ * (totalVertices (sizes r) : ℝ)) ≤
        (glauberMixingTime (sizes r) β ε : ℝ) := by
  have hm0 : 0 < m := by omega
  obtain ⟨η, hη_pos, hev_cond⟩ :=
    eventually_conductance_posMagCut_le hm hp_pos hp_sum hβ hsizes_pos hn_tendsto hp_tendsto
  obtain ⟨R, hR⟩ := eventually_atTop.mp hev_cond
  set c₀ : ℝ := (1 / 2 - ε) * Real.exp (-(β / 2))
  have hc₀_pos : 0 < c₀ := mul_pos (by linarith) (Real.exp_pos _)
  have hlarge (r : ℕ) (hr : R ≤ r) :
      c₀ * Real.exp (2 * η * (totalVertices (sizes r) : ℝ)) ≤
        (glauberMixingTime (sizes r) β ε : ℝ) := by
    have hn : 0 < totalVertices (sizes r) := totalVertices_pos hm0 (hsizes_pos r)
    set n : ℝ := (totalVertices (sizes r) : ℝ)
    set tMix : ℕ := glauberMixingTime (sizes r) β ε
    have hP := isStochasticMatrix_glauberMatrix hn β
    have hstat := isStationaryMeasure_glauberMatrix hn β
    have hprob := isProbDist_gibbsVec (sizes r) β
    have htv_lb := Matrix.sub_mul_matrixConductanceRatio_le_maxTvDist hP hstat hprob
      (sum_gibbsVec_posMagCut_pos hn β) (sum_gibbsVec_posMagCut_le_half (sizes r) β) tMix
    have htv_ub := (isPrimitive_glauberMatrix hn β).maxTvDist_mixingTime_le hP hstat hprob hε0
    have hmul_le : 1 / 2 - (tMix : ℝ) * Real.exp (β / 2 - 2 * η * n) ≤ ε :=
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (hR r hr) (Nat.cast_nonneg tMix)) (1 / 2)).trans
        (htv_lb.trans htv_ub)
    calc c₀ * Real.exp (2 * η * n)
        = (1 / 2 - ε) * Real.exp (-(β / 2) + 2 * η * n) := by
          dsimp [c₀]; rw [mul_assoc, ← Real.exp_add]
      _ ≤ ((tMix : ℝ) * Real.exp (β / 2 - 2 * η * n)) * Real.exp (-(β / 2) + 2 * η * n) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = (tMix : ℝ) * Real.exp ((β / 2 - 2 * η * n) + (-(β / 2) + 2 * η * n)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ = (tMix : ℝ) := by simp
  set C₂ : ℝ := 2 * η
  have hC₂_pos : 0 < C₂ := by positivity
  let S_init : Finset ℝ := (Finset.range (R + 1)).image fun r ↦
    min c₀ (Real.exp (-C₂ * (totalVertices (sizes r) : ℝ)))
  have hS_ne : S_init.Nonempty :=
    Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (Nat.succ_pos R)⟩ _
  set C₁ : ℝ := S_init.min' hS_ne
  have hC₁_pos : 0 < C₁ := by
    rw [Finset.lt_min'_iff]; intro x hx
    rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩
    exact lt_min hc₀_pos (Real.exp_pos _)
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, fun r ↦ ?_⟩
  rcases le_or_gt R r with hr | hr
  · have hmem : min c₀ (Real.exp (-C₂ * (totalVertices (sizes 0) : ℝ))) ∈ S_init :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos R), rfl⟩
    exact (mul_le_mul_of_nonneg_right ((Finset.min'_le S_init _ hmem).trans (min_le_left _ _))
      (Real.exp_pos _).le).trans (hlarge r hr)
  · have hmem : min c₀ (Real.exp (-C₂ * (totalVertices (sizes r) : ℝ))) ∈ S_init :=
      Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), rfl⟩
    have hn2 : 2 ≤ totalVertices (sizes r) := by
      rw [totalVertices_def]
      exact hm.trans ((show m = ∑ _i : Fin m, 1 by simp).trans_le
        (Finset.sum_le_sum fun i _ ↦ hsizes_pos r i))
    have hone_le : (1 : ℝ) ≤ (glauberMixingTime (sizes r) β ε : ℝ) := by
      exact_mod_cast one_le_glauberMixingTime_of_two_le hn2 β hε0 (by linarith)
    calc C₁ * Real.exp (C₂ * (totalVertices (sizes r) : ℝ))
        ≤ Real.exp (-C₂ * (totalVertices (sizes r) : ℝ)) *
            Real.exp (C₂ * (totalVertices (sizes r) : ℝ)) :=
          mul_le_mul_of_nonneg_right ((Finset.min'_le S_init _ hmem).trans (min_le_right _ _))
            (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
      _ ≤ (glauberMixingTime (sizes r) β ε : ℝ) := hone_le

/-- **Low-temperature exponentially slow mixing at the standard `ε = 1 / 4` threshold**:
for `2 ≤ m`, `∀ i, 0 < p i`, `∑ i, p i = 1`, and `betaCr p < β`, any graph sequence `sizes` with
nonempty parts, `totalVertices (sizes r) → ∞`, and `partProp (sizes r) i → p i` satisfies
`C₁ * exp (C₂ * totalVertices (sizes r)) ≤ glauberMixingTime (sizes r) β (1 / 4)` for all `r`. -/
theorem exists_exp_le_glauberMixingTime_quarter {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1)
    {β : ℝ} (hβ : betaCr p < β)
    {sizes : ℕ → Fin m → ℕ} (hsizes_pos : ∀ r i, 0 < sizes r i)
    (hn_tendsto : Tendsto (fun r ↦ totalVertices (sizes r)) atTop atTop)
    (hp_tendsto : ∀ i, Tendsto (fun r ↦ partProp (sizes r) i) atTop (𝓝 (p i))) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ r : ℕ,
      C₁ * Real.exp (C₂ * (totalVertices (sizes r) : ℝ)) ≤
        (glauberMixingTime (sizes r) β (1 / 4) : ℝ) :=
  exists_exp_le_glauberMixingTime hm hp_pos hp_sum hβ hsizes_pos hn_tendsto hp_tendsto
    (by norm_num) (by norm_num)

/-- **Exact-proportion sequence corollary**: for `2 ≤ m`, `∀ i, 0 < p i`, `∑ i, p i = 1`,
`betaCr p < β`, `ε ∈ (0, 1 / 2)`, and any sequence `sizes : ℕ → Fin m → ℕ` with exact block
proportions `partProp (sizes r) = p` and `totalVertices (sizes r) → ∞`, the mixing time grows
exponentially in `totalVertices (sizes r)`. -/
theorem exists_exp_le_glauberMixingTime_of_partProp_eq {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1)
    {β : ℝ} (hβ : betaCr p < β)
    {sizes : ℕ → Fin m → ℕ} (hprop : ∀ r, partProp (sizes r) = p)
    (hn_tendsto : Tendsto (fun r ↦ totalVertices (sizes r)) atTop atTop)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ r : ℕ,
      C₁ * Real.exp (C₂ * (totalVertices (sizes r) : ℝ)) ≤
        (glauberMixingTime (sizes r) β ε : ℝ) := by
  have hsizes_pos (r : ℕ) (i : Fin m) : 0 < sizes r i := by
    by_contra h0
    have hpi : partProp (sizes r) i = p i := congrFun (hprop r) i
    rw [partProp_def, Nat.eq_zero_of_not_pos h0, Nat.cast_zero, zero_div] at hpi
    linarith [hp_pos i]
  exact exists_exp_le_glauberMixingTime hm hp_pos hp_sum hβ hsizes_pos hn_tendsto
    (fun i ↦ by simp_rw [hprop]; exact tendsto_const_nhds) hε0 hε1

/-- **Exact-proportion sequence corollary at `ε = 1 / 4`**. -/
theorem exists_exp_le_glauberMixingTime_quarter_of_partProp_eq {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1)
    {β : ℝ} (hβ : betaCr p < β)
    {sizes : ℕ → Fin m → ℕ} (hprop : ∀ r, partProp (sizes r) = p)
    (hn_tendsto : Tendsto (fun r ↦ totalVertices (sizes r)) atTop atTop) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ r : ℕ,
      C₁ * Real.exp (C₂ * (totalVertices (sizes r) : ℝ)) ≤
        (glauberMixingTime (sizes r) β (1 / 4) : ℝ) :=
  exists_exp_le_glauberMixingTime_of_partProp_eq hm hp_pos hp_sum hβ hprop hn_tendsto
    (by norm_num) (by norm_num)

/-- **Canonical `n`-vertex sequence corollary**: for `2 ≤ m`, strictly positive proportions `p`
summing to `1`, `betaCr p < β`, and `ε ∈ (0, 1 / 2)`, there exist constants `C₁ > 0` and `C₂ > 0`
such that for every `n : ℕ` with `∀ i, 1 ≤ n * p i`,
`C₁ * exp (C₂ * n) ≤ glauberMixingTime (canonicalSizes p n) β ε`. -/
theorem exists_exp_le_glauberMixingTime_canonicalSizes {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1)
    {β : ℝ} (hβ : betaCr p < β) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ n : ℕ, (∀ i : Fin m, 1 ≤ (n : ℝ) * p i) →
      C₁ * Real.exp (C₂ * (n : ℝ)) ≤
        (glauberMixingTime (canonicalSizes p n) β ε : ℝ) := by
  have hm0 : 0 < m := by omega
  have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ (hp_pos i).le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_one_le_mul_part hp_pos)
  have hshift : Tendsto (fun r : ℕ ↦ r + N₀) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun r hr ↦ by omega⟩
  let seq : ℕ → Fin m → ℕ := fun r ↦ canonicalSizes p (r + N₀)
  have hseq_pos (r : ℕ) (i : Fin m) : 0 < seq r i :=
    canonicalSizes_pos hp_sum (hN₀ (r + N₀) (Nat.le_add_left N₀ r)) i
  have hseq_tot : Tendsto (fun r ↦ totalVertices (seq r)) atTop atTop := by
    rw [show (fun r ↦ totalVertices (seq r)) = fun r ↦ r + N₀ from
      funext fun r ↦ totalVertices_canonicalSizes hm0 hp_nn hp_sum (r + N₀)]
    exact hshift
  have hseq_prop (i : Fin m) : Tendsto (fun r ↦ partProp (seq r) i) atTop (𝓝 (p i)) :=
    (tendsto_partProp_canonicalSizes hp_nn hp_sum i).comp hshift
  obtain ⟨c₁, hc₁_pos, C₂, hC₂_pos, hseq_lb⟩ :=
    exists_exp_le_glauberMixingTime hm hp_pos hp_sum hβ hseq_pos hseq_tot hseq_prop hε0 hε1
  set C₁ : ℝ := min c₁ (Real.exp (-C₂ * (N₀ : ℝ)))
  refine ⟨C₁, lt_min hc₁_pos (Real.exp_pos _), C₂, hC₂_pos, fun n hn ↦ ?_⟩
  rcases le_or_gt N₀ n with hge | hlt
  · have hbound := hseq_lb (n - N₀)
    dsimp only [seq] at hbound
    rw [Nat.sub_add_cancel hge, totalVertices_canonicalSizes hm0 hp_nn hp_sum n] at hbound
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans hbound
  · have hn2 : 2 ≤ totalVertices (canonicalSizes p n) := by
      rw [totalVertices_def]
      exact hm.trans ((show m = ∑ _i : Fin m, 1 by simp).trans_le
        (Finset.sum_le_sum fun i _ ↦ canonicalSizes_pos hp_sum hn i))
    have hone_le : (1 : ℝ) ≤ (glauberMixingTime (canonicalSizes p n) β ε : ℝ) := by
      exact_mod_cast one_le_glauberMixingTime_of_two_le hn2 β hε0 (by linarith)
    have hC₁_le : C₁ ≤ Real.exp (-C₂ * (n : ℝ)) :=
      (min_le_right _ _).trans (Real.exp_le_exp.mpr
        (by have : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hlt.le
            nlinarith))
    calc C₁ * Real.exp (C₂ * (n : ℝ))
        ≤ Real.exp (-C₂ * (n : ℝ)) * Real.exp (C₂ * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hC₁_le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
      _ ≤ (glauberMixingTime (canonicalSizes p n) β ε : ℝ) := hone_le

/-- **Canonical `n`-vertex sequence corollary at `ε = 1 / 4`**. -/
theorem exists_exp_le_glauberMixingTime_quarter_canonicalSizes {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1)
    {β : ℝ} (hβ : betaCr p < β) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ n : ℕ, (∀ i : Fin m, 1 ≤ (n : ℝ) * p i) →
      C₁ * Real.exp (C₂ * (n : ℝ)) ≤
        (glauberMixingTime (canonicalSizes p n) β (1 / 4) : ℝ) :=
  exists_exp_le_glauberMixingTime_canonicalSizes hm hp_pos hp_sum hβ (by norm_num) (by norm_num)

end LowTempSlowMixing

end Papers.arxiv_2102_05279
