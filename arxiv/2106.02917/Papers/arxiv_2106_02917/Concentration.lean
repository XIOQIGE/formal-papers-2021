module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikram Govindan, Wei Xie, "On the
   Stratification of Product Portfolios", arXiv:2106.02917, https://arxiv.org/abs/2106.02917.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Herfindahl
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2106_02917.Stratification

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Herfindahl–Hirschman Concentration Index and Threshold Calibration

This module formalizes the concentration-based threshold calibration framework from Section
"Varying Revenue Thresholds Based on Concentration" of Govindan and Xie, *On the Stratification of
Product Portfolios* (`arXiv:2106.02917v1`), under standard Lean axioms, reusing
`InformationTheory.herfindahlIndex`, `InformationTheory.marketShare`,
`InformationTheory.normalizedHerfindahl`, `InformationTheory.basisPointsHerfindahl`, and
`InformationTheory.conditionalHerfindahl` from `PaperLib.Analysis.Convex.Herfindahl`:

1. Market-share (`marketHerfindahl`), individual item revenue share (`revenueShare`), portfolio
   Herfindahl–Hirschman index (`herfindahlIndex`), and slice-level index (`sliceHerfindahlIndex`),
   with nonnegativity, scale invariance, permutation invariance, slice fiber decomposition, and
   coarse-graining pushforward monotonicity.
2. Exact variance decomposition around $1 / n$, sharp extremal bounds $10^4 / n \le H \le 10^4$
   with equality characterizations, strict inequality $H < 10^4$ on strictly positive portfolios
   of size $n \ge 2$, and asymptotic tightness along `concentratedPortfolio`.
3. Observation 1: same-size Pigou–Dalton concentration transfers and strict majorization
   monotonicity on `revenueShare`, together with leading-item share bounds $10^4 C_1^2 \le H \le
   10^4 C_1$, the single-item class-`A` theorem for $H \ge 10^4 t_a$, monotonicity of class `A` in
   $t_a$, threshold-raising guarantee, and explicit low- and high-concentration brand witnesses.
4. Observation 2: inverse item-count ratio $H_2 / H_1 = n_1 / n_2$, standing-assumption
   counterexample showing evenly distributed items need not receive the same `ABCD` class,
   standing-hypothesis non-vacuity witness, and sharp monochromaticity characterization.
5. Exact arithmetic and classification verifications for the four-item concentrated and uniform
   benchmark portfolios (`table3Revenue` and `table4Revenue`).

## Formalization notes

1. **Evenly distributed items do not generally receive the same class under $f(k)$**
   (`arXiv:2106.02917v1`, Section "Varying Revenue Thresholds Based on Concentration",
   Observation 2, lines 319–320): The source states that for a portfolio with evenly distributed
   revenue ($r_i / R = 1 / n$), *"all items within each portfolio are identical and will receive
   the same class."* Because the `ABCD` classifier acts on cumulative revenue shares $C_k = k / n$,
   evenly distributed portfolios with multiple items generally span multiple classes
   (`uniform_portfolio_not_same_class_counterexample`, `abcdClass_table4Revenue`), and are
   monochromatic under `abcdClass` iff $1 - 1 / n < t_a$ (`uniform_portfolio_all_same_class_iff`,
   `uniform_portfolio_all_same_class_iff_eq_one`).
-/

public section

namespace Papers.arxiv_2106_02917

/-! ### Market-Share, Portfolio, and Slice Herfindahl–Hirschman Indices -/

/-- Market-share Herfindahl–Hirschman concentration index $10^4 \sum_{i=0}^{n-1} s_i^2$ for a
vector of shares $s : \mathrm{Fin}\, n \to \mathbb{R}$. -/
public noncomputable def marketHerfindahl {n : ℕ} (s : Fin n → ℝ) : ℝ :=
  (10 ^ 4 : ℝ) * InformationTheory.herfindahlIndex s

/-- Definitional unfolding of `marketHerfindahl`. -/
theorem marketHerfindahl_def {n : ℕ} (s : Fin n → ℝ) :
    marketHerfindahl s = (10 ^ 4 : ℝ) * ∑ i : Fin n, (s i) ^ 2 := by
  rw [marketHerfindahl, InformationTheory.herfindahlIndex_def]

/-- The market-share Herfindahl–Hirschman index of the zero share vector is zero. -/
@[simp]
theorem marketHerfindahl_zero {n : ℕ} : marketHerfindahl (0 : Fin n → ℝ) = 0 := by
  rw [marketHerfindahl, InformationTheory.herfindahlIndex_zero, mul_zero]

/-- The market-share Herfindahl–Hirschman index of an empty vector (`n = 0`) is zero. -/
@[simp]
theorem marketHerfindahl_fin_zero (s : Fin 0 → ℝ) : marketHerfindahl s = 0 := by
  simp [marketHerfindahl_def]

/-- The market-share Herfindahl–Hirschman index is always nonnegative. -/
theorem marketHerfindahl_nonneg {n : ℕ} (s : Fin n → ℝ) : 0 ≤ marketHerfindahl s :=
  mul_nonneg (by positivity) (InformationTheory.herfindahlIndex_nonneg s)

/-- Individual item revenue share $r_i / \sum_{j=0}^{n-1} r_j$, recalled from
`InformationTheory.marketShare`. -/
public noncomputable abbrev revenueShare {n : ℕ} (r : Fin n → ℝ) (i : Fin n) : ℝ :=
  InformationTheory.marketShare r i

/-- Definitional unfolding of `revenueShare`. -/
theorem revenueShare_def {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    revenueShare r i = r i / totalRevenue r := by
  rw [revenueShare, InformationTheory.marketShare_apply, totalRevenue_def]

/-- Individual item revenue shares are nonnegative for nonnegative portfolios. -/
theorem revenueShare_nonneg {n : ℕ} {r : Fin n → ℝ} (hr : ∀ j, 0 ≤ r j) (i : Fin n) :
    0 ≤ revenueShare r i :=
  InformationTheory.marketShare_nonneg hr i

/-- Individual item revenue shares never exceed $1$ for nonnegative portfolios. -/
theorem revenueShare_le_one {n : ℕ} {r : Fin n → ℝ} (hr : ∀ j, 0 ≤ r j) (i : Fin n) :
    revenueShare r i ≤ 1 := by
  rcases eq_or_ne (totalRevenue r) 0 with hzero | hne
  · rw [revenueShare_def, hzero, div_zero]; norm_num
  · have hsum : ∑ y : Fin n, r y ≠ 0 := by rwa [← totalRevenue_def]
    exact (InformationTheory.isProbDist_marketShare hr hsum).le_one i

/-- The item revenue shares sum to $1$ whenever total portfolio revenue is nonzero. -/
theorem sum_revenueShare {n : ℕ} {r : Fin n → ℝ} (hR : totalRevenue r ≠ 0) :
    ∑ i : Fin n, revenueShare r i = 1 :=
  InformationTheory.sum_marketShare_eq_one hR

/-- For a nonempty portfolio, the first item's revenue share equals $C_1$. -/
theorem revenueShare_zero_eq_cumRevenueShare_one {n : ℕ} (r : Fin n → ℝ) (hn : 0 < n) :
    revenueShare r ⟨0, hn⟩ = cumRevenueShare r 1 := by
  rw [revenueShare_def, cumRevenueShare_def, cumRevenue_one r hn]

/-- Portfolio Herfindahl–Hirschman concentration index
$H(r) = 10^4 \sum_{i=0}^{n-1} (r_i / \sum_j r_j)^2$, recalled from
`InformationTheory.basisPointsHerfindahl`. -/
public noncomputable abbrev herfindahlIndex {n : ℕ} (r : Fin n → ℝ) : ℝ :=
  InformationTheory.basisPointsHerfindahl r

/-- Definitional unfolding of `herfindahlIndex`. -/
theorem herfindahlIndex_def {n : ℕ} (r : Fin n → ℝ) :
    herfindahlIndex r = (10 ^ 4 : ℝ) * ∑ i : Fin n, (r i / totalRevenue r) ^ 2 := by
  rw [herfindahlIndex, InformationTheory.basisPointsHerfindahl_def,
    InformationTheory.normalizedHerfindahl_def, totalRevenue_def]
  norm_num

/-- `herfindahlIndex` equals `marketHerfindahl` evaluated on item revenue shares. -/
theorem herfindahlIndex_eq_marketHerfindahl {n : ℕ} (r : Fin n → ℝ) :
    herfindahlIndex r = marketHerfindahl (revenueShare r) := by
  rw [herfindahlIndex, InformationTheory.basisPointsHerfindahl_def,
    InformationTheory.normalizedHerfindahl_eq_herfindahlIndex_marketShare, marketHerfindahl]
  norm_num

/-- The portfolio Herfindahl–Hirschman index of the zero revenue vector is zero. -/
theorem herfindahlIndex_zero {n : ℕ} : herfindahlIndex (0 : Fin n → ℝ) = 0 :=
  InformationTheory.basisPointsHerfindahl_zero

/-- The portfolio Herfindahl–Hirschman index of an empty portfolio (`n = 0`) is zero. -/
theorem herfindahlIndex_fin_zero (r : Fin 0 → ℝ) : herfindahlIndex r = 0 := by
  simp [herfindahlIndex_def]

/-- The portfolio Herfindahl–Hirschman index is always nonnegative. -/
theorem herfindahlIndex_nonneg {n : ℕ} (r : Fin n → ℝ) : 0 ≤ herfindahlIndex r :=
  InformationTheory.basisPointsHerfindahl_nonneg r

/-- The portfolio Herfindahl–Hirschman index is invariant under nonzero rescaling of revenues. -/
theorem herfindahlIndex_smul {n : ℕ} (r : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) :
    herfindahlIndex (fun i ↦ c * r i) = herfindahlIndex r :=
  InformationTheory.basisPointsHerfindahl_smul hc r

/-- The portfolio Herfindahl–Hirschman index is invariant under permuting item order. -/
theorem herfindahlIndex_comp_equiv {n : ℕ} (r : Fin n → ℝ) (e : Fin n ≃ Fin n) :
    herfindahlIndex (r ∘ e) = herfindahlIndex r :=
  InformationTheory.basisPointsHerfindahl_comp_equiv e r

/-- Herfindahl–Hirschman concentration index restricted to an arbitrary finite slice $Q$ of a
product hierarchy. -/
public noncomputable def sliceHerfindahlIndex {ι : Type*} (r : ι → ℝ) (Q : Finset ι) : ℝ :=
  (10 ^ 4 : ℝ) * InformationTheory.normalizedHerfindahl (fun x : Q ↦ r x.1)

/-- Definitional unfolding of `sliceHerfindahlIndex`. -/
theorem sliceHerfindahlIndex_def {ι : Type*} (r : ι → ℝ) (Q : Finset ι) :
    sliceHerfindahlIndex r Q = (10 ^ 4 : ℝ) * ∑ i ∈ Q, (r i / ∑ j ∈ Q, r j) ^ 2 := by
  rw [sliceHerfindahlIndex, InformationTheory.normalizedHerfindahl_def]
  simp only [Finset.sum_coe_sort Q r, Finset.sum_coe_sort Q (fun i ↦ (r i / ∑ j ∈ Q, r j) ^ 2)]

/-- The slice Herfindahl–Hirschman index over the empty slice is zero. -/
@[simp]
theorem sliceHerfindahlIndex_empty {ι : Type*} (r : ι → ℝ) :
    sliceHerfindahlIndex r ∅ = 0 := by
  simp [sliceHerfindahlIndex_def]

/-- The slice Herfindahl–Hirschman index is always nonnegative. -/
theorem sliceHerfindahlIndex_nonneg {ι : Type*} (r : ι → ℝ) (Q : Finset ι) :
    0 ≤ sliceHerfindahlIndex r Q :=
  mul_nonneg (by positivity) (InformationTheory.normalizedHerfindahl_nonneg _)

/-- The slice Herfindahl–Hirschman index is invariant under nonzero rescaling of revenues. -/
theorem sliceHerfindahlIndex_smul {ι : Type*} (r : ι → ℝ) (Q : Finset ι) {c : ℝ} (hc : c ≠ 0) :
    sliceHerfindahlIndex (fun i ↦ c * r i) Q = sliceHerfindahlIndex r Q := by
  rw [sliceHerfindahlIndex, sliceHerfindahlIndex]
  exact congrArg ((10 ^ 4 : ℝ) * ·) (InformationTheory.normalizedHerfindahl_smul hc _)

/-- Over `Finset.univ` of an $n$-item portfolio, `sliceHerfindahlIndex` agrees with
`herfindahlIndex`. -/
@[simp]
theorem sliceHerfindahlIndex_univ {n : ℕ} (r : Fin n → ℝ) :
    sliceHerfindahlIndex r Finset.univ = herfindahlIndex r := by
  rw [sliceHerfindahlIndex_def, herfindahlIndex_def, totalRevenue_def]

/-- For any finite slice `Q`, `sliceHerfindahlIndex` equals $10^4$ times
`InformationTheory.conditionalHerfindahl`. -/
theorem sliceHerfindahlIndex_eq_conditionalHerfindahl {ι : Type*} (r : ι → ℝ) (Q : Finset ι) :
    sliceHerfindahlIndex r Q = (10 ^ 4 : ℝ) * InformationTheory.conditionalHerfindahl r Q := by
  rw [sliceHerfindahlIndex, InformationTheory.conditionalHerfindahl_def]

/-- Within-slice decomposition along a hierarchy projection `f : Fin n → Y`: the portfolio HHI
equals the slice-share-squared weighted sum of slice HHIs. -/
theorem herfindahlIndex_eq_sum_sliceHerfindahl {n : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y]
    (f : Fin n → Y) {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) :
    herfindahlIndex r =
      ∑ y : Y, (∑ i ∈ Finset.univ.filter (fun i ↦ f i = y), revenueShare r i) ^ 2 *
        sliceHerfindahlIndex r (Finset.univ.filter (fun i ↦ f i = y)) := by
  rw [herfindahlIndex_eq_marketHerfindahl, marketHerfindahl,
    InformationTheory.herfindahlIndex_eq_sum_fiber_mul_conditionalHerfindahl f
      (revenueShare_nonneg hr), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  set Q : Finset (Fin n) := Finset.univ.filter (fun i ↦ f i = y)
  rw [sliceHerfindahlIndex_eq_conditionalHerfindahl]
  rcases eq_or_ne (totalRevenue r) 0 with hzero | hne
  · have hr0 : r = 0 := funext fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hr k).mp hzero i (Finset.mem_univ i)
    subst hr0
    simp [InformationTheory.conditionalHerfindahl_def]
  · have hcond :
        InformationTheory.conditionalHerfindahl (revenueShare r) Q =
          InformationTheory.conditionalHerfindahl r Q := by
      simp only [InformationTheory.conditionalHerfindahl_def]
      have hsmul :
          (fun x : Q ↦ revenueShare r x.1) = (totalRevenue r)⁻¹ • (fun x : Q ↦ r x.1) := by
        ext x
        simp [smul_eq_mul, div_eq_inv_mul]
      rw [hsmul]
      exact InformationTheory.normalizedHerfindahl_smul (inv_ne_zero hne) _
    rw [hcond]
    ring

/-- Coarse-graining monotonicity: aggregating nonnegative item revenues along a hierarchy map
`f : Fin n → Fin m` cannot decrease the Herfindahl–Hirschman index. -/
theorem herfindahlIndex_le_pushforward {n m : ℕ} (f : Fin n → Fin m) {r : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) :
    herfindahlIndex r ≤
      herfindahlIndex (fun y : Fin m ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ f i = y), r i) := by
  rw [herfindahlIndex, herfindahlIndex, InformationTheory.basisPointsHerfindahl_def,
    InformationTheory.basisPointsHerfindahl_def]
  exact mul_le_mul_of_nonneg_left
    (InformationTheory.normalizedHerfindahl_le_normalizedHerfindahl_pushforward f hr) (by norm_num)

/-! ### Exact Variance Decomposition, Extremal Bounds, and Asymptotic Tightness -/

/-- Exact variance decomposition around the uniform share $1 / n$:
$H(r) = 10^4 / n + 10^4 \sum_{i=0}^{n-1} (s_i - 1 / n)^2$. -/
theorem herfindahlIndex_eq_add_sq_dev {n : ℕ} {r : Fin n → ℝ} (hn : 0 < n)
    (hR : totalRevenue r ≠ 0) :
    herfindahlIndex r =
      (10 ^ 4 : ℝ) / (n : ℝ) +
        (10 ^ 4 : ℝ) * ∑ i : Fin n, (revenueShare r i - 1 / (n : ℝ)) ^ 2 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hw : ∑ y : Fin n, r y ≠ 0 := by rwa [← totalRevenue_def]
  rw [herfindahlIndex, InformationTheory.basisPointsHerfindahl_def,
    InformationTheory.normalizedHerfindahl_eq_inv_card_add_sq_dev hw]
  simp only [Fintype.card_fin, one_div]
  norm_num
  ring

/-- Sharp lower bound $10^4 / n \le H(r)$ for any nonempty portfolio with nonzero total
revenue. -/
theorem div_le_herfindahlIndex {n : ℕ} {r : Fin n → ℝ} (hn : 0 < n) (hR : totalRevenue r ≠ 0) :
    (10 ^ 4 : ℝ) / (n : ℝ) ≤ herfindahlIndex r := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hw : ∑ y : Fin n, r y ≠ 0 := by rwa [← totalRevenue_def]
  rw [herfindahlIndex, InformationTheory.basisPointsHerfindahl_def]
  have hle := InformationTheory.inv_card_le_normalizedHerfindahl hw
  simp only [Fintype.card_fin] at hle
  rw [show (10 ^ 4 : ℝ) / (n : ℝ) = 10000 * (n : ℝ)⁻¹ by norm_num; ring]
  exact mul_le_mul_of_nonneg_left hle (by norm_num)

/-- Total revenue of a constant portfolio $r_i = c$ equals $n c$. -/
private theorem totalRevenue_const {n : ℕ} (c : ℝ) :
    totalRevenue (fun _ : Fin n ↦ c) = (n : ℝ) * c := by
  rw [totalRevenue_def]; simp

/-- Equality characterization for the lower bound: $H(r) = 10^4 / n$ iff all items have identical
revenue. -/
theorem herfindahlIndex_eq_div_iff {n : ℕ} {r : Fin n → ℝ} (hn : 0 < n)
    (hR : totalRevenue r ≠ 0) :
    herfindahlIndex r = (10 ^ 4 : ℝ) / (n : ℝ) ↔ ∀ i j : Fin n, r i = r j := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hw : ∑ y : Fin n, r y ≠ 0 := by rwa [← totalRevenue_def]
  rw [herfindahlIndex, InformationTheory.basisPointsHerfindahl_def,
    show (10 ^ 4 : ℝ) / (n : ℝ) = 10000 * (Fintype.card (Fin n) : ℝ)⁻¹ by
      simp [div_eq_mul_inv]; norm_num,
    mul_right_inj' (by norm_num : (10000 : ℝ) ≠ 0),
    InformationTheory.normalizedHerfindahl_eq_inv_card_iff hw]
  simp only [Fintype.card_fin]
  refine ⟨fun h i j ↦ by rw [h i, h j], fun hall i ↦ ?_⟩
  have hsum : ∑ y : Fin n, r y = (n : ℝ) * r i := by
    rw [Finset.sum_congr rfl fun y _ ↦ hall y i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))]

/-- A nonempty uniform portfolio with nonzero constant revenue achieves $H = 10^4 / n$. -/
theorem herfindahlIndex_const {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : c ≠ 0) :
    herfindahlIndex (fun _ : Fin n ↦ c) = (10 ^ 4 : ℝ) / (n : ℝ) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [herfindahlIndex, InformationTheory.basisPointsHerfindahl_const hc]
  simp only [Fintype.card_fin]
  norm_num

/-- Sharp upper bound $H(r) \le 10^4$ for any portfolio with nonnegative item revenues. -/
theorem herfindahlIndex_le_ten_thousand {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) :
    herfindahlIndex r ≤ (10 ^ 4 : ℝ) := by
  rw [herfindahlIndex]
  linarith [InformationTheory.basisPointsHerfindahl_le_ten_thousand hr]

/-- Equality characterization for the upper bound: on a nonnegative portfolio with positive total
revenue, $H(r) = 10^4$ iff all revenue is concentrated in a single item. -/
theorem herfindahlIndex_eq_ten_thousand_iff {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hR : 0 < totalRevenue r) :
    herfindahlIndex r = (10 ^ 4 : ℝ) ↔ ∃ i₀ : Fin n, ∀ j : Fin n, j ≠ i₀ → r j = 0 := by
  have hRne : totalRevenue r ≠ 0 := ne_of_gt hR
  have hsum : ∑ y : Fin n, r y ≠ 0 := by rwa [← totalRevenue_def]
  have hp : ProbabilityTheory.IsProbDist (revenueShare r) :=
    InformationTheory.isProbDist_marketShare hr hsum
  rw [herfindahlIndex, InformationTheory.basisPointsHerfindahl_def,
    InformationTheory.normalizedHerfindahl_eq_herfindahlIndex_marketShare,
    show (10 ^ 4 : ℝ) = 10000 * 1 by norm_num,
    mul_right_inj' (by norm_num : (10000 : ℝ) ≠ 0),
    InformationTheory.herfindahlIndex_eq_one_iff hp]
  constructor
  · rintro ⟨i₀, hi₀⟩
    refine ⟨i₀, fun j hj ↦ ?_⟩
    have hsum2 : revenueShare r i₀ + revenueShare r j ≤ ∑ i : Fin n, revenueShare r i := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i₀, j} : Finset _))
        fun k _ _ ↦ hp.nonneg k
      rwa [Finset.sum_pair hj.symm] at hle
    have hother : revenueShare r j = 0 := by linarith [hp.sum_eq_one, hp.nonneg j]
    rw [revenueShare_def, div_eq_zero_iff] at hother
    exact hother.resolve_right hRne
  · rintro ⟨i₀, hzero⟩
    have htot : totalRevenue r = r i₀ := by
      rw [totalRevenue_def]
      exact Finset.sum_eq_single i₀ (fun j _ hj ↦ hzero j hj) fun h ↦ absurd (Finset.mem_univ i₀) h
    exact ⟨i₀, by rw [revenueShare_def, htot, div_self (by rwa [← htot])]⟩

/-- On a sorted nonnegative portfolio with positive total revenue, $H(r) = 10^4$ iff every item
after the leading item has zero revenue. -/
theorem herfindahlIndex_eq_ten_thousand_iff_of_antitone {n : ℕ} {r : Fin n → ℝ} (hn : 0 < n)
    (hr_anti : Antitone r) (hr : ∀ i, 0 ≤ r i) (hR : 0 < totalRevenue r) :
    herfindahlIndex r = (10 ^ 4 : ℝ) ↔ ∀ i : Fin n, 0 < (i : ℕ) → r i = 0 := by
  rw [herfindahlIndex_eq_ten_thousand_iff hr hR]
  constructor
  · rintro ⟨i₀, hzero⟩ i hi
    have hr0_pos : 0 < r ⟨0, hn⟩ := pos_zero_of_antitone_totalRevenue_pos hn hr_anti hR
    have hi₀_eq : i₀ = ⟨0, hn⟩ := by
      by_contra hne
      linarith [hzero ⟨0, hn⟩ (Ne.symm hne)]
    exact hzero i (hi₀_eq ▸ fun heq ↦ by have : (i : ℕ) = 0 := congrArg Fin.val heq; omega)
  · intro hzero
    refine ⟨⟨0, hn⟩, fun j hj ↦ hzero j ?_⟩
    have hj0 : (j : ℕ) ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
    omega

/-- Strict upper bound $H(r) < 10^4$ on every portfolio of at least two items with strictly
positive item revenues. -/
theorem herfindahlIndex_lt_ten_thousand_of_pos {n : ℕ} {r : Fin n → ℝ} (hn : 2 ≤ n)
    (hr : ∀ i, 0 < r i) : herfindahlIndex r < (10 ^ 4 : ℝ) := by
  have hn0 : 0 < n := by omega
  have hR : 0 < totalRevenue r := totalRevenue_pos_of_pos hn0 hr
  have hsum : ∑ y : Fin n, r y ≠ 0 := ne_of_gt (by rwa [← totalRevenue_def])
  have _ : Nontrivial (Fin n) := ⟨⟨⟨0, hn0⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  have hp := InformationTheory.isProbDist_marketShare (fun i ↦ le_of_lt (hr i)) hsum
  have hpos : ∀ i : Fin n, 0 < revenueShare r i := fun i ↦ by
    rw [revenueShare_def]; exact div_pos (hr i) hR
  have hlt := InformationTheory.herfindahlIndex_lt_one_of_nontrivial hp hpos
  rw [herfindahlIndex, InformationTheory.basisPointsHerfindahl_def,
    InformationTheory.normalizedHerfindahl_eq_herfindahlIndex_marketShare]
  linarith

/-- One-parameter family $(M, 1, \dots, 1)$ of $(n + 1)$-item portfolios concentrating revenue on
the leading item as $M \to +\infty$. -/
def concentratedPortfolio (n : ℕ) (M : ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons M (fun _ ↦ 1)

/-- Definitional unfolding of `concentratedPortfolio`. -/
theorem concentratedPortfolio_def (n : ℕ) (M : ℝ) :
    concentratedPortfolio n M = Fin.cons M (fun _ ↦ 1) := by rfl

/-- `concentratedPortfolio n M` is sorted in non-increasing order whenever $1 \le M$. -/
theorem concentratedPortfolio_antitone (n : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    Antitone (concentratedPortfolio n M) := by
  intro i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · intro _; simp [concentratedPortfolio_def]
  · intro _; simp [concentratedPortfolio_def, hM]
  · intro hij; exact absurd hij (not_le_of_gt (Fin.succ_pos i'))
  · intro _; simp [concentratedPortfolio_def]

/-- Every item in `concentratedPortfolio n M` has strictly positive revenue whenever $0 < M$. -/
theorem concentratedPortfolio_pos (n : ℕ) {M : ℝ} (hM : 0 < M) (i : Fin (n + 1)) :
    0 < concentratedPortfolio n M i := by
  refine Fin.cases ?_ (fun _ ↦ ?_) i
  · simpa [concentratedPortfolio_def] using hM
  · simp [concentratedPortfolio_def]

/-- Total revenue of `concentratedPortfolio n M` equals $M + n$. -/
theorem totalRevenue_concentratedPortfolio (n : ℕ) (M : ℝ) :
    totalRevenue (concentratedPortfolio n M) = M + (n : ℝ) := by
  rw [totalRevenue_def, Fin.sum_univ_succ]
  simp [concentratedPortfolio_def]

/-- Closed-form Herfindahl–Hirschman index of `concentratedPortfolio n M`. -/
theorem herfindahlIndex_concentratedPortfolio (n : ℕ) (M : ℝ) :
    herfindahlIndex (concentratedPortfolio n M) =
      (10 ^ 4 : ℝ) * ((M ^ 2 + (n : ℝ)) / (M + (n : ℝ)) ^ 2) := by
  rw [herfindahlIndex_def, totalRevenue_concentratedPortfolio, Fin.sum_univ_succ]
  simp only [concentratedPortfolio_def, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [div_pow, div_pow, one_pow, mul_div_assoc', mul_one, ← add_div]

/-- Asymptotic tightness of $H < 10^4$ on strictly positive portfolios: as $M \to +\infty$,
`herfindahlIndex (concentratedPortfolio n M)` converges to $10^4$. -/
theorem tendsto_herfindahlIndex_concentratedPortfolio (n : ℕ) :
    Filter.Tendsto (fun M : ℝ ↦ herfindahlIndex (concentratedPortfolio n M))
      Filter.atTop (nhds (10 ^ 4 : ℝ)) := by
  have hinv := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hnum : Filter.Tendsto (fun M : ℝ ↦ 1 + (n : ℝ) * (M⁻¹) ^ 2) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (n : ℝ))).mul (hinv.pow 2))
  have hden : Filter.Tendsto (fun M : ℝ ↦ (1 + (n : ℝ) * M⁻¹) ^ 2) Filter.atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (n : ℝ))).mul hinv)).pow 2
  have hlim : Filter.Tendsto
      (fun M : ℝ ↦ (10 ^ 4 : ℝ) * ((1 + (n : ℝ) * (M⁻¹) ^ 2) / (1 + (n : ℝ) * M⁻¹) ^ 2))
      Filter.atTop (nhds (10 ^ 4 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (10 ^ 4 : ℝ))).mul (hnum.div hden (by norm_num))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with M hM
  rw [herfindahlIndex_concentratedPortfolio]
  congr 1
  field_simp [ne_of_gt hM]

/-! ### Observation 1: Transfers, Majorization, Top-Item Bounds, and Brand Witnesses -/

/-- Effect of a single coordinate update on a finite sum over `Fin n`. -/
private theorem sum_update_univ {n : ℕ} (f : Fin n → ℝ) (a : Fin n) (v : ℝ) :
    ∑ k : Fin n, Function.update f a v k = (∑ k : Fin n, f k) - f a + v := by
  have h1 := Finset.add_sum_erase Finset.univ (Function.update f a v) (Finset.mem_univ a)
  have h2 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)
  have hcongr : ∑ k ∈ Finset.univ.erase a, Function.update f a v k =
      ∑ k ∈ Finset.univ.erase a, f k :=
    Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) v f
  rw [Function.update_self, hcongr] at h1
  linarith

/-- Transferring revenue $\delta$ from item $j$ to a distinct item $i$ preserves total revenue. -/
theorem totalRevenue_pigouDalton {n : ℕ} (r : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (δ : ℝ) :
    totalRevenue (Function.update (Function.update r i (r i + δ)) j (r j - δ)) =
      totalRevenue r := by
  rw [totalRevenue_def, totalRevenue_def, sum_update_univ, sum_update_univ,
    Function.update_of_ne hij.symm]
  ring

/-- Same-size Pigou–Dalton concentration transfer: transferring $\delta > 0$ from item $j$ to a
distinct item $i$ with $r_j \le r_i$ strictly increases $H$ whenever total revenue is nonzero. -/
theorem herfindahlIndex_lt_of_pigouDalton {n : ℕ} {r : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j)
    (hle : r j ≤ r i) {δ : ℝ} (hδ : 0 < δ) (hR : totalRevenue r ≠ 0) :
    herfindahlIndex r <
      herfindahlIndex (Function.update (Function.update r i (r i + δ)) j (r j - δ)) := by
  let r' : Fin n → ℝ := Function.update (Function.update r i (r i + δ)) j (r j - δ)
  have htot : totalRevenue r' = totalRevenue r := totalRevenue_pigouDalton r hij δ
  have hrobin : r = TauCeti.robinHood r' i j δ := by
    ext k
    by_cases hki : k = i
    · subst hki
      rw [TauCeti.robinHood_apply_left r' hij δ]
      dsimp only [r']; rw [Function.update_of_ne hij, Function.update_self]; ring
    · by_cases hkj : k = j
      · subst hkj
        rw [TauCeti.robinHood_apply_right r' hij δ]
        dsimp only [r']; rw [Function.update_self]; ring
      · rw [TauCeti.robinHood_apply_of_ne r' hki hkj δ]
        dsimp only [r']; rw [Function.update_of_ne hkj, Function.update_of_ne hki]
  have hgap : δ < r' i - r' j := by
    dsimp only [r']
    rw [Function.update_of_ne hij, Function.update_self, Function.update_self]; linarith
  have hlt : InformationTheory.herfindahlIndex r < InformationTheory.herfindahlIndex r' := by
    conv_lhs => rw [hrobin]
    exact InformationTheory.herfindahlIndex_robinHood_lt hij hδ hgap
  have hdiv :
      InformationTheory.normalizedHerfindahl r < InformationTheory.normalizedHerfindahl r' := by
    rw [InformationTheory.normalizedHerfindahl_eq_herfindahlIndex_div,
      InformationTheory.normalizedHerfindahl_eq_herfindahlIndex_div,
      ← totalRevenue_def, ← totalRevenue_def, htot]
    exact div_lt_div_of_pos_right hlt (sq_pos_of_ne_zero hR)
  rw [herfindahlIndex, herfindahlIndex, InformationTheory.basisPointsHerfindahl_def,
    InformationTheory.basisPointsHerfindahl_def]
  exact mul_lt_mul_of_pos_left hdiv (by norm_num)

/-- Observation 1 (majorization monotonicity on sorted portfolios): if sorted positive-revenue
portfolios `r₁` and `r₂` satisfy `revenueShare r₁ ≺ revenueShare r₂` with distinct revenue shares,
then `herfindahlIndex r₁ < herfindahlIndex r₂`. -/
theorem herfindahlIndex_lt_of_majorizedBy {n : ℕ} {r₁ r₂ : Fin n → ℝ}
    (h₁ : Antitone r₁) (h₂ : Antitone r₂)
    (hR₁ : 0 < totalRevenue r₁) (hR₂ : 0 < totalRevenue r₂)
    (hmaj : TauCeti.MajorizedBy (revenueShare r₁) (revenueShare r₂))
    (hne : revenueShare r₁ ≠ revenueShare r₂) :
    herfindahlIndex r₁ < herfindahlIndex r₂ := by
  have hs₁ : Antitone (revenueShare r₁) := fun _ _ hij ↦ by
    rw [revenueShare_def, revenueShare_def]
    exact div_le_div_of_nonneg_right (h₁ hij) (le_of_lt hR₁)
  have hs₂ : Antitone (revenueShare r₂) := fun _ _ hij ↦ by
    rw [revenueShare_def, revenueShare_def]
    exact div_le_div_of_nonneg_right (h₂ hij) (le_of_lt hR₂)
  have hlt := InformationTheory.herfindahlIndex_lt_of_majorizedBy_of_antitone hs₁ hs₂ hmaj hne
  rw [herfindahlIndex_eq_marketHerfindahl, herfindahlIndex_eq_marketHerfindahl,
    marketHerfindahl, marketHerfindahl]
  exact mul_lt_mul_of_pos_left hlt (by positivity)

/-- Lower bound linking $H(r)$ to the squared leading item share: $10^4 C_1^2 \le H(r)$. -/
theorem ten_thousand_mul_first_share_sq_le_herfindahlIndex {n : ℕ} {r : Fin n → ℝ} (hn : 0 < n) :
    (10 ^ 4 : ℝ) * (cumRevenueShare r 1) ^ 2 ≤ herfindahlIndex r := by
  rw [herfindahlIndex_eq_marketHerfindahl, marketHerfindahl_def,
    ← revenueShare_zero_eq_cumRevenueShare_one r hn]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (revenueShare r i))
      (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
    (by positivity)

/-- Upper bound linking $H(r)$ to the leading item share: $H(r) \le 10^4 C_1$ for every nonempty
sorted nonnegative portfolio. -/
theorem herfindahlIndex_le_ten_thousand_mul_first_share {n : ℕ} {r : Fin n → ℝ} (hn : 0 < n)
    (hr_anti : Antitone r) (hr : ∀ i, 0 ≤ r i) :
    herfindahlIndex r ≤ (10 ^ 4 : ℝ) * cumRevenueShare r 1 := by
  rcases eq_or_ne (totalRevenue r) 0 with hzero | hne
  · rw [herfindahlIndex_def, cumRevenueShare_def, hzero]; simp
  · rw [herfindahlIndex_eq_marketHerfindahl, marketHerfindahl_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hle_first : ∀ i : Fin n, revenueShare r i ≤ cumRevenueShare r 1 := fun i ↦ by
      rw [← revenueShare_zero_eq_cumRevenueShare_one r hn, revenueShare_def, revenueShare_def]
      exact div_le_div_of_nonneg_right (hr_anti (Fin.mk_le_mk.mpr (Nat.zero_le i.1)))
        (totalRevenue_nonneg hr)
    calc
      ∑ i : Fin n, (revenueShare r i) ^ 2
          ≤ ∑ i : Fin n, cumRevenueShare r 1 * revenueShare r i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h0 := revenueShare_nonneg hr i
            have h1 := hle_first i
            nlinarith
      _ = cumRevenueShare r 1 * ∑ i : Fin n, revenueShare r i := (Finset.mul_sum ..).symm
      _ = cumRevenueShare r 1 := by rw [sum_revenueShare hne, mul_one]

/-- On a nonempty sorted nonnegative portfolio, $10^4 t_a \le H(r)$ implies $t_a \le C_1$. -/
theorem first_share_ge_of_herfindahlIndex_ge {n : ℕ} {r : Fin n → ℝ} {ta : ℝ} (hn : 0 < n)
    (hr_anti : Antitone r) (hr : ∀ i, 0 ≤ r i) (hH : (10 ^ 4 : ℝ) * ta ≤ herfindahlIndex r) :
    ta ≤ cumRevenueShare r 1 := by
  linarith [herfindahlIndex_le_ten_thousand_mul_first_share hn hr_anti hr]

/-- Single-item class-`A` phenomenon under high concentration: whenever $10^4 t_a \le H(r)$, the
leading item alone is classified as `.classA`. -/
theorem single_classA_of_herfindahlIndex_ge {n : ℕ} {r : Fin n → ℝ} {ta : ℝ} (tb tc : ℝ)
    (hn : 0 < n) (hr_anti : Antitone r) (hr : ∀ i, 0 < r i) (hta : 0 < ta)
    (hH : (10 ^ 4 : ℝ) * ta ≤ herfindahlIndex r) :
    Finset.univ.filter (fun i ↦ abcdClass r ta tb tc i = .classA) = {⟨0, hn⟩} := by
  have hC1 := first_share_ge_of_herfindahlIndex_ge hn hr_anti (fun i ↦ le_of_lt (hr i)) hH
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact abcdClass_eq_classA_iff_eq_zero tb tc hn hr hta hC1 i

/-- Raising $t_a$ enlarges (monotonically) the set of `.classA` items. -/
theorem classA_monotone_ta {n : ℕ} {r : Fin n → ℝ} {ta₁ ta₂ : ℝ} (tb₁ tc₁ tb₂ tc₂ : ℝ)
    (hta : ta₁ ≤ ta₂) :
    Finset.univ.filter (fun i ↦ abcdClass r ta₁ tb₁ tc₁ i = .classA) ⊆
      Finset.univ.filter (fun i ↦ abcdClass r ta₂ tb₂ tc₂ i = .classA) := by
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  rw [abcdClass_eq_classA_iff] at hi ⊢
  exact lt_of_lt_of_le hi hta

/-- Threshold-raising remedy: raising $t_a' > C_1$ on a positive portfolio of size $n \ge 2$
guarantees at least two `.classA` items. -/
theorem two_items_classA_of_raised_ta {n : ℕ} {r : Fin n → ℝ} {ta' : ℝ} (tb' tc' : ℝ)
    (hn : 2 ≤ n) (hr : ∀ i, 0 < r i) (hta' : cumRevenueShare r 1 < ta') :
    2 ≤ (Finset.univ.filter (fun i ↦ abcdClass r ta' tb' tc' i = .classA)).card := by
  have hn0 : 0 < n := by omega
  have hC1_pos : 0 < cumRevenueShare r 1 := by
    rw [cumRevenueShare_def, cumRevenue_one r hn0]
    exact div_pos (hr ⟨0, hn0⟩) (totalRevenue_pos_of_pos hn0 hr)
  let i0 : Fin n := ⟨0, hn0⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h0A := abcdClass_zero_eq_classA r tb' tc' hn0 (lt_trans hC1_pos hta')
  have h1A : abcdClass r ta' tb' tc' i1 = .classA := by rw [abcdClass_eq_classA_iff]; exact hta'
  have hsub : ({i0, i1} : Finset (Fin n)) ⊆
      Finset.univ.filter (fun i ↦ abcdClass r ta' tb' tc' i = .classA) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hi with rfl | rfl <;> assumption
  have hne : i0 ≠ i1 := fun h ↦ by have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub

/-- Block-summation helper over `Finset.range` for piecewise-constant revenue profiles. -/
private theorem sum_range_block (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) (v : ℝ)
    (hg : ∀ k, a ≤ k → k < b → g k = v) :
    ∑ k ∈ Finset.range b, g k = (∑ k ∈ Finset.range a, g k) + ((b - a : ℕ) : ℝ) * v := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Finset.sum_range_add, Nat.add_sub_cancel_left]
  congr 1
  have hc : ∑ x ∈ Finset.range c, g (a + x) = ∑ _x ∈ Finset.range c, v :=
    Finset.sum_congr rfl fun x hx ↦ hg (a + x) (Nat.le_add_right a x)
      (Nat.add_lt_add_left (Finset.mem_range.mp hx) a)
  rw [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Step profile for the 1000-item low-concentration brand portfolio
(`100 × 9, 300 × 5, 600 × 1`). -/
private def lowBrandVal (k : ℕ) : ℝ :=
  if k < 100 then 9 else if k < 400 then 5 else 1

/-- Low-concentration brand graphical-regime witness (p. 7): a sorted strictly positive 1000-item
portfolio (`100 × 9, 300 × 5, 600 × 1`, total revenue $3000$) where every item share is $< 1\%$
($\le 0.003 < 0.01$) and $H = 18$. -/
theorem low_concentration_brand_witness :
    ∃ r : Fin 1000 → ℝ, Antitone r ∧ (∀ i, 0 < r i) ∧
      (∀ i, revenueShare r i < 0.01) ∧ herfindahlIndex r = 18 := by
  let r : Fin 1000 → ℝ := fun i ↦ lowBrandVal i.1
  have hpos : ∀ i : Fin 1000, 0 < r i := fun i ↦ by
    dsimp only [r, lowBrandVal]; split_ifs <;> norm_num
  have hanti : Antitone r := fun i j hij ↦ by
    dsimp only [r, lowBrandVal]; have : i.1 ≤ j.1 := hij; split_ifs <;> first | omega | norm_num
  have hsum : ∑ i : Fin 1000, r i = 3000 := by
    rw [Fin.sum_univ_eq_sum_range lowBrandVal,
      sum_range_block lowBrandVal (by omega : 400 ≤ 1000) 1
        (fun k _ _ ↦ by simp only [lowBrandVal]; split_ifs <;> first | omega | norm_num),
      sum_range_block lowBrandVal (by omega : 100 ≤ 400) 5
        (fun k _ _ ↦ by simp only [lowBrandVal]; split_ifs <;> first | omega | norm_num),
      sum_range_block lowBrandVal (by omega : 0 ≤ 100) 9
        (fun k _ _ ↦ by simp only [lowBrandVal]; split_ifs; first | omega | norm_num)]
    norm_num
  have hsq : ∑ i : Fin 1000, r i ^ 2 = 16200 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ lowBrandVal k ^ 2),
      sum_range_block (fun k ↦ lowBrandVal k ^ 2) (by omega : 400 ≤ 1000) 1
        (fun k _ _ ↦ by simp only [lowBrandVal]; split_ifs <;> first | omega | norm_num),
      sum_range_block (fun k ↦ lowBrandVal k ^ 2) (by omega : 100 ≤ 400) 25
        (fun k _ _ ↦ by simp only [lowBrandVal]; split_ifs <;> first | omega | norm_num),
      sum_range_block (fun k ↦ lowBrandVal k ^ 2) (by omega : 0 ≤ 100) 81
        (fun k _ _ ↦ by simp only [lowBrandVal]; split_ifs; first | omega | norm_num)]
    norm_num
  have htot : totalRevenue r = 3000 := by rw [totalRevenue_def, hsum]
  have hshare : ∀ i : Fin 1000, revenueShare r i < 0.01 := fun i ↦ by
    rw [revenueShare_def, htot]
    have hle : r i ≤ 9 := by dsimp only [r, lowBrandVal]; split_ifs <;> norm_num
    linarith
  have hH : herfindahlIndex r = 18 := by
    rw [herfindahlIndex, InformationTheory.basisPointsHerfindahl_def,
      InformationTheory.normalizedHerfindahl_eq_herfindahlIndex_div,
      InformationTheory.herfindahlIndex_def, hsum, hsq]
    norm_num
  exact ⟨r, hanti, hpos, hshare, hH⟩

/-- Step profile for the 32-item high-concentration brand portfolio (`1 × 104, 6 × 16, 1 × 12,
2 × 10, 19 × 8, 2 × 6, 1 × 4`). -/
private def highBrandVal (k : ℕ) : ℝ :=
  if k < 1 then 104
  else if k < 7 then 16
  else if k < 8 then 12
  else if k < 10 then 10
  else if k < 29 then 8
  else if k < 31 then 6
  else 4

/-- High-concentration brand graphical-regime witness (p. 7): a sorted strictly positive 32-item
portfolio (`1 × 104, 6 × 16, 1 × 12, 2 × 10, 19 × 8, 2 × 6, 1 × 4`, total revenue $400$) where
$C_1 = 0.26 > 0.15$, $H = 875$, at $t_a = 0.25$ only item `0` is `.classA`, and raising to
$t_a' = 0.30$ expands `.classA` to at least two items. -/
theorem high_concentration_brand_witness (tb tc : ℝ) :
    ∃ r : Fin 32 → ℝ, Antitone r ∧ (∀ i, 0 < r i) ∧
      0.15 < revenueShare r ⟨0, by omega⟩ ∧
      herfindahlIndex r = 875 ∧
      Finset.univ.filter (fun i ↦ abcdClass r 0.25 tb tc i = .classA) = {⟨0, by omega⟩} ∧
      Finset.univ.filter (fun i ↦ abcdClass r 0.25 tb tc i = .classA) ⊂
        Finset.univ.filter (fun i ↦ abcdClass r 0.30 tb tc i = .classA) ∧
      2 ≤ (Finset.univ.filter (fun i ↦ abcdClass r 0.30 tb tc i = .classA)).card := by
  let r : Fin 32 → ℝ := fun i ↦ highBrandVal i.1
  have hpos : ∀ i : Fin 32, 0 < r i := fun i ↦ by
    dsimp only [r, highBrandVal]; split_ifs <;> norm_num
  have hanti : Antitone r := fun i j hij ↦ by
    dsimp only [r, highBrandVal]; have : i.1 ≤ j.1 := hij; split_ifs <;> first | omega | norm_num
  have hsum : ∑ i : Fin 32, r i = 400 := by
    rw [Fin.sum_univ_eq_sum_range highBrandVal,
      sum_range_block highBrandVal (by omega : 31 ≤ 32) 4
        (fun k _ _ ↦ by simp only [highBrandVal]; split_ifs <;> first | omega | norm_num),
      sum_range_block highBrandVal (by omega : 29 ≤ 31) 6
        (fun k _ _ ↦ by simp only [highBrandVal]; split_ifs <;> first | omega | norm_num),
      sum_range_block highBrandVal (by omega : 10 ≤ 29) 8
        (fun k _ _ ↦ by simp only [highBrandVal]; split_ifs <;> first | omega | norm_num),
      sum_range_block highBrandVal (by omega : 8 ≤ 10) 10
        (fun k _ _ ↦ by simp only [highBrandVal]; split_ifs <;> first | omega | norm_num),
      sum_range_block highBrandVal (by omega : 7 ≤ 8) 12
        (fun k _ _ ↦ by simp only [highBrandVal]; split_ifs <;> first | omega | norm_num),
      sum_range_block highBrandVal (by omega : 1 ≤ 7) 16
        (fun k _ _ ↦ by simp only [highBrandVal]; split_ifs <;> first | omega | norm_num),
      sum_range_block highBrandVal (by omega : 0 ≤ 1) 104
        (fun k _ _ ↦ by simp only [highBrandVal]; split_ifs; first | omega | norm_num)]
    norm_num
  have hsq : ∑ i : Fin 32, r i ^ 2 = 14000 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ highBrandVal k ^ 2),
      sum_range_block (fun k ↦ highBrandVal k ^ 2) (by omega : 31 ≤ 32) 16
        (fun k _ _ ↦ by simp only [highBrandVal]; split_ifs <;> first | omega | norm_num),
      sum_range_block (fun k ↦ highBrandVal k ^ 2) (by omega : 29 ≤ 31) 36
        (fun k _ _ ↦ by simp only [highBrandVal]; split_ifs <;> first | omega | norm_num),
      sum_range_block (fun k ↦ highBrandVal k ^ 2) (by omega : 10 ≤ 29) 64
        (fun k _ _ ↦ by simp only [highBrandVal]; split_ifs <;> first | omega | norm_num),
      sum_range_block (fun k ↦ highBrandVal k ^ 2) (by omega : 8 ≤ 10) 100
        (fun k _ _ ↦ by simp only [highBrandVal]; split_ifs <;> first | omega | norm_num),
      sum_range_block (fun k ↦ highBrandVal k ^ 2) (by omega : 7 ≤ 8) 144
        (fun k _ _ ↦ by simp only [highBrandVal]; split_ifs <;> first | omega | norm_num),
      sum_range_block (fun k ↦ highBrandVal k ^ 2) (by omega : 1 ≤ 7) 256
        (fun k _ _ ↦ by simp only [highBrandVal]; split_ifs <;> first | omega | norm_num),
      sum_range_block (fun k ↦ highBrandVal k ^ 2) (by omega : 0 ≤ 1) 10816
        (fun k _ _ ↦ by simp only [highBrandVal]; split_ifs; first | omega | norm_num)]
    norm_num
  have htot : totalRevenue r = 400 := by rw [totalRevenue_def, hsum]
  have hs0 : revenueShare r ⟨0, by omega⟩ = 0.26 := by
    rw [revenueShare_def, htot]
    change highBrandVal 0 / 400 = 0.26
    simp [highBrandVal]; norm_num
  have hC1 : cumRevenueShare r 1 = 0.26 := by
    rw [← revenueShare_zero_eq_cumRevenueShare_one r (by omega), hs0]
  have hH : herfindahlIndex r = 875 := by
    rw [herfindahlIndex, InformationTheory.basisPointsHerfindahl_def,
      InformationTheory.normalizedHerfindahl_eq_herfindahlIndex_div,
      InformationTheory.herfindahlIndex_def, hsum, hsq]
    norm_num
  have hA25 :
      Finset.univ.filter (fun i ↦ abcdClass r 0.25 tb tc i = .classA) = {⟨0, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact abcdClass_eq_classA_iff_eq_zero tb tc (by omega) hpos (by norm_num) (by linarith) i
  have hcard30 :=
    two_items_classA_of_raised_ta tb tc (by omega) hpos (by linarith : cumRevenueShare r 1 < 0.30)
  have hssub :
      Finset.univ.filter (fun i ↦ abcdClass r 0.25 tb tc i = .classA) ⊂
        Finset.univ.filter (fun i ↦ abcdClass r 0.30 tb tc i = .classA) := by
    rw [Finset.ssubset_iff_of_subset (classA_monotone_ta tb tc tb tc (by norm_num))]
    by_contra hnone
    push Not at hnone
    have hle := Finset.card_le_card (fun x hx ↦ hnone x hx)
    rw [hA25, Finset.card_singleton] at hle
    omega
  exact ⟨r, hanti, hpos, by linarith, hH, hA25, hssub, hcard30⟩

/-! ### Observation 2: Uniform Portfolios, Inverse Ratio, and Classification -/

/-- Inverse item-count ratio for uniform portfolios: for two nonempty uniform portfolios of sizes
$n_1$ and $n_2$ with nonzero revenues, $H(r_2) / H(r_1) = n_1 / n_2$. -/
theorem herfindahlIndex_uniform_ratio {n₁ n₂ : ℕ} {r₁ : Fin n₁ → ℝ} {r₂ : Fin n₂ → ℝ}
    {c₁ c₂ : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hr₁ : ∀ i, r₁ i = c₁) (hr₂ : ∀ j, r₂ j = c₂) :
    herfindahlIndex r₂ / herfindahlIndex r₁ = (n₁ : ℝ) / (n₂ : ℝ) := by
  have _ : Nonempty (Fin n₁) := ⟨⟨0, hn₁⟩⟩
  have _ : Nonempty (Fin n₂) := ⟨⟨0, hn₂⟩⟩
  rw [funext hr₁, funext hr₂, herfindahlIndex, herfindahlIndex,
    InformationTheory.basisPointsHerfindahl_def, InformationTheory.basisPointsHerfindahl_def,
    mul_div_mul_left _ _ (by norm_num : (10000 : ℝ) ≠ 0),
    InformationTheory.normalizedHerfindahl_uniform_ratio hc₁ hc₂]
  simp only [Fintype.card_fin]

/-- Prefix cumulative revenue of a constant portfolio $r_i = c$ for $k \le n$ equals $k c$. -/
private theorem cumRevenue_const {n : ℕ} (c : ℝ) {k : ℕ} (hk : k ≤ n) :
    cumRevenue (fun _ : Fin n ↦ c) k = (k : ℝ) * c := by
  induction k with
  | zero => simp
  | succ m ih => rw [cumRevenue_succ (by omega), ih (by omega)]; push_cast; ring

/-- Cumulative revenue share of a constant portfolio with nonzero item revenue $c$ equals
$k / n$ for every $k \le n$. -/
theorem cumRevenueShare_const {n k : ℕ} {c : ℝ} (hc : c ≠ 0) (hk : k ≤ n) :
    cumRevenueShare (fun _ : Fin n ↦ c) k = (k : ℝ) / (n : ℝ) := by
  rw [cumRevenueShare_def, cumRevenue_const c hk, totalRevenue_const]
  exact mul_div_mul_right (k : ℝ) (n : ℝ) hc

/-- Counterexample showing that evenly distributed items do not all receive the same `ABCD` class:
on $r = (100, 100, 100)$ ($H = 10000 / 3$) with $(0.25, 0.65, 0.95)$, items `0`, `1`, and `2`
receive `.classA`, `.classB`, and `.classC` under both `abcdClass` and literal clauses. -/
theorem uniform_portfolio_not_same_class_counterexample :
    let r : Fin 3 → ℝ := ![100, 100, 100]
    let i0 : Fin 3 := ⟨0, by omega⟩
    let i1 : Fin 3 := ⟨1, by omega⟩
    let i2 : Fin 3 := ⟨2, by omega⟩
    Antitone r ∧ (∀ i, 0 < r i) ∧ (∀ i j, r i = r j) ∧ totalRevenue r = 300 ∧
      herfindahlIndex r = 10000 / 3 ∧
      abcdClass r 0.25 0.65 0.95 i0 = .classA ∧
      abcdClass r 0.25 0.65 0.95 i1 = .classB ∧
      abcdClass r 0.25 0.65 0.95 i2 = .classC ∧
      (¬ ∀ i j : Fin 3, abcdClass r 0.25 0.65 0.95 i = abcdClass r 0.25 0.65 0.95 j) ∧
      (IsLiteralAClause r 0.25 i0 ∧ ¬ IsLiteralBClause r 0.25 0.65 i0 ∧
        ¬ IsLiteralCClause r 0.65 0.95 i0 ∧ ¬ IsLiteralDClause r 0.95 i0) ∧
      (¬ IsLiteralAClause r 0.25 i1 ∧ IsLiteralBClause r 0.25 0.65 i1 ∧
        ¬ IsLiteralCClause r 0.65 0.95 i1 ∧ ¬ IsLiteralDClause r 0.95 i1) ∧
      (¬ IsLiteralAClause r 0.25 i2 ∧ ¬ IsLiteralBClause r 0.25 0.65 i2 ∧
        IsLiteralCClause r 0.65 0.95 i2 ∧ ¬ IsLiteralDClause r 0.95 i2) := by
  dsimp only
  set r : Fin 3 → ℝ := ![100, 100, 100]
  have hr_eq : r = fun _ : Fin 3 ↦ (100 : ℝ) := by
    ext i; fin_cases i <;> norm_num [r]
  have hR : totalRevenue r = 300 := by rw [hr_eq, totalRevenue_const]; norm_num
  have hH : herfindahlIndex r = 10000 / 3 := by
    rw [hr_eq, herfindahlIndex_const (by omega) (by norm_num)]; norm_num
  have hpos : ∀ i : Fin 3, 0 < r i := fun i ↦ by rw [hr_eq]; norm_num
  have hs0 : cumRevenueShare r 0 = 0 := cumRevenueShare_zero r
  have hs1 : cumRevenueShare r 1 = 1 / 3 := by
    rw [hr_eq, cumRevenueShare_const (by norm_num) (by omega)]; norm_num
  have hs2 : cumRevenueShare r 2 = 2 / 3 := by
    rw [hr_eq, cumRevenueShare_const (by norm_num) (by omega)]; norm_num
  have hs3 : cumRevenueShare r 3 = 1 := cumRevenueShare_self (by linarith)
  have hA0 : abcdClass r 0.25 0.65 0.95 ⟨0, by omega⟩ = .classA :=
    abcdClass_zero_eq_classA r 0.65 0.95 (by omega) (by norm_num)
  have hB1 : abcdClass r 0.25 0.65 0.95 ⟨1, by omega⟩ = .classB := by
    rw [abcdClass_eq_classB_iff]
    change 0.25 ≤ cumRevenueShare r 1 ∧ cumRevenueShare r 1 < 0.65; rw [hs1]; norm_num
  have hC2 : abcdClass r 0.25 0.65 0.95 ⟨2, by omega⟩ = .classC := by
    rw [abcdClass_eq_classC_iff r (by norm_num)]
    change 0.65 ≤ cumRevenueShare r 2 ∧ cumRevenueShare r 2 < 0.95; rw [hs2]; norm_num
  refine ⟨fun _ _ _ ↦ by rw [hr_eq], hpos, fun _ _ ↦ by rw [hr_eq], hR, hH, hA0, hB1, hC2,
    (fun hall ↦ by
      have h01 := hall ⟨0, by omega⟩ ⟨1, by omega⟩
      rw [hA0, hB1] at h01
      cases h01),
    ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [isLiteralAClause_iff, isLiteralBClause_iff, isLiteralCClause_iff,
        isLiteralDClause_iff]
    · change cumRevenueShare r 1 ≤ 0.25 ∨ _; rw [hs0, hs1]; norm_num
    · rw [hs0, hs1]; norm_num
    · rw [hs0, hs1]; norm_num
    · rw [hs0, hs1]; norm_num
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [isLiteralAClause_iff, isLiteralBClause_iff, isLiteralCClause_iff,
        isLiteralDClause_iff]
    · change ¬ (cumRevenueShare r 2 ≤ 0.25 ∨ _); rw [hs1, hs2]; norm_num
    · rw [hs1, hs2]; norm_num
    · rw [hs1, hs2]; norm_num
    · rw [hs1, hs2]; norm_num
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [isLiteralAClause_iff, isLiteralBClause_iff, isLiteralCClause_iff,
        isLiteralDClause_iff]
    · change ¬ (cumRevenueShare r 3 ≤ 0.25 ∨ _); rw [hs2, hs3]; norm_num
    · rw [hs2, hs3]; norm_num
    · rw [hs2, hs3]; norm_num
    · rw [hs2, hs3]; norm_num

/-- Non-vacuity witness under the standing hypotheses of Observation 2: sorted strictly positive
uniform portfolios `(150, 150)` and `(100, 100, 100)` realize $H_2 / H_1 = 2 / 3$, while the
$1$-item uniform portfolio `(300)` is monochromatic under `abcdClass`. -/
theorem uniform_portfolio_standing_witness :
    let r₁ : Fin 2 → ℝ := fun _ ↦ 150
    let r₂ : Fin 3 → ℝ := fun _ ↦ 100
    let r₀ : Fin 1 → ℝ := fun _ ↦ 300
    Antitone r₁ ∧ Antitone r₂ ∧ Antitone r₀ ∧
      (∀ i, 0 < r₁ i) ∧ (∀ i, 0 < r₂ i) ∧ (∀ i, 0 < r₀ i) ∧
      herfindahlIndex r₁ = 5000 ∧ herfindahlIndex r₂ = 10000 / 3 ∧
      herfindahlIndex r₂ / herfindahlIndex r₁ = 2 / 3 ∧
      (∀ i j : Fin 1, abcdClass r₀ 0.25 0.65 0.95 i = abcdClass r₀ 0.25 0.65 0.95 j) := by
  dsimp only
  have hH1 : herfindahlIndex (fun _ : Fin 2 ↦ (150 : ℝ)) = 5000 := by
    rw [herfindahlIndex_const (by omega) (by norm_num)]; norm_num
  have hH2 : herfindahlIndex (fun _ : Fin 3 ↦ (100 : ℝ)) = 10000 / 3 := by
    rw [herfindahlIndex_const (by omega) (by norm_num)]; norm_num
  have hrat : herfindahlIndex (fun _ : Fin 3 ↦ (100 : ℝ)) /
      herfindahlIndex (fun _ : Fin 2 ↦ (150 : ℝ)) = 2 / 3 := by
    rw [herfindahlIndex_uniform_ratio (by omega) (by omega) (by norm_num) (by norm_num)
      (fun _ ↦ rfl) (fun _ ↦ rfl)]
    norm_num
  refine ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, hH1, hH2, hrat,
    fun i j ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]⟩

/-- Sharp characterization of monochromaticity on uniform positive portfolios: for $n > 0$,
$c > 0$, and $t_a > 0$, all items of $r_i = c$ receive the same class iff $1 - 1 / n < t_a$. -/
theorem uniform_portfolio_all_same_class_iff {n : ℕ} {c ta : ℝ} (tb tc : ℝ) (hn : 0 < n)
    (hc : 0 < c) (hta : 0 < ta) :
    (∀ i j : Fin n,
        abcdClass (fun _ : Fin n ↦ c) ta tb tc i =
          abcdClass (fun _ : Fin n ↦ c) ta tb tc j) ↔
      1 - 1 / (n : ℝ) < ta := by
  let r : Fin n → ℝ := fun _ ↦ c
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hlast_share : ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one, sub_div, div_self hnR]
  constructor
  · intro hall
    have h0A := abcdClass_zero_eq_classA r tb tc hn hta
    have hlastA : abcdClass r ta tb tc ⟨n - 1, by omega⟩ = .classA := by
      rw [hall ⟨n - 1, by omega⟩ ⟨0, hn⟩, h0A]
    have hlt := (abcdClass_eq_classA_iff r ta tb tc ⟨n - 1, by omega⟩).mp hlastA
    have hshare : cumRevenueShare r (n - 1) = 1 - 1 / (n : ℝ) := by
      dsimp only [r]; rw [cumRevenueShare_const (ne_of_gt hc) (by omega), hlast_share]
    linarith
  · intro hlt i j
    have hallA : ∀ k : Fin n, abcdClass r ta tb tc k = .classA := fun k ↦ by
      rw [abcdClass_eq_classA_iff]
      have hshare := cumRevenueShare_const (n := n) (k := k.1) (ne_of_gt hc) (Nat.le_of_lt k.isLt)
      have hdiv_le : (k.1 : ℝ) / (n : ℝ) ≤ 1 - 1 / (n : ℝ) := by
        rw [← hlast_share]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg n)
      linarith
    rw [hallA i, hallA j]

/-- Equivalent upper-bound form when $0 < t_a < 1$: monochromatic iff $n < 1 / (1 - t_a)$. -/
theorem uniform_portfolio_all_same_class_iff_lt_inv {n : ℕ} {c ta : ℝ} (tb tc : ℝ) (hn : 0 < n)
    (hc : 0 < c) (hta : 0 < ta) (hta1 : ta < 1) :
    (∀ i j : Fin n,
        abcdClass (fun _ : Fin n ↦ c) ta tb tc i =
          abcdClass (fun _ : Fin n ↦ c) ta tb tc j) ↔
      (n : ℝ) < 1 / (1 - ta) := by
  rw [uniform_portfolio_all_same_class_iff tb tc hn hc hta, lt_div_iff₀ (sub_pos.mpr hta1)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact ⟨fun h ↦ by have h' :=
    (lt_div_iff₀ hn_pos).mp (by linarith : 1 - ta < 1 / (n : ℝ)); linarith,
    fun h ↦ by have h' := (lt_div_iff₀ hn_pos).mpr (by linarith : (1 - ta) * (n : ℝ) < 1); linarith⟩

/-- Whenever $0 < t_a \le 1 / 2$ (covering $t_a = 0.25$), a nonempty uniform positive portfolio is
monochromatic under `abcdClass` if and only if $n = 1$. -/
theorem uniform_portfolio_all_same_class_iff_eq_one {n : ℕ} {c ta : ℝ} (tb tc : ℝ) (hn : 0 < n)
    (hc : 0 < c) (hta : 0 < ta) (hta_half : ta ≤ 1 / 2) :
    (∀ i j : Fin n,
        abcdClass (fun _ : Fin n ↦ c) ta tb tc i =
          abcdClass (fun _ : Fin n ↦ c) ta tb tc j) ↔
      n = 1 := by
  rw [uniform_portfolio_all_same_class_iff tb tc hn hc hta]
  constructor
  · intro hlt; by_contra hne
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h2]
  · rintro rfl; norm_num; exact hta

/-! ### Four-Item Concentrated and Uniform Benchmark Portfolios (Tables 3 and 4) -/

/-- Concentrated four-item benchmark revenue vector $(180, 90, 50, 20)$. -/
def table3Revenue : Fin 4 → ℝ := ![180, 90, 50, 20]

/-- Definitional unfolding of `table3Revenue`. -/
theorem table3Revenue_def : table3Revenue = ![180, 90, 50, 20] := by rfl

/-- `table3Revenue` is strictly decreasing. -/
theorem table3Revenue_strictAnti : StrictAnti table3Revenue := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢ <;>
    first | exact absurd hij (by decide) | norm_num [table3Revenue_def]

/-- Every item in `table3Revenue` has strictly positive revenue. -/
theorem table3Revenue_pos (i : Fin 4) : 0 < table3Revenue i := by
  fin_cases i <;> norm_num [table3Revenue_def]

/-- Total revenue of `table3Revenue` equals $340$. -/
theorem totalRevenue_table3Revenue : totalRevenue table3Revenue = 340 := by
  rw [totalRevenue_def, Fin.sum_univ_four]; norm_num [table3Revenue_def]

/-- Exact Herfindahl–Hirschman index of `table3Revenue`: $H = 1085000 / 289$. -/
theorem herfindahlIndex_table3Revenue : herfindahlIndex table3Revenue = 1085000 / 289 := by
  rw [herfindahlIndex_def, totalRevenue_table3Revenue,
    Fin.sum_univ_four]; norm_num [table3Revenue_def]

/-- Strict integer bracket $3754 < H < 3755$ for `table3Revenue`. -/
theorem herfindahlIndex_table3Revenue_bounds :
    3754 < herfindahlIndex table3Revenue ∧ herfindahlIndex table3Revenue < 3755 := by
  rw [herfindahlIndex_table3Revenue]; norm_num

/-- Integer floor of the Herfindahl–Hirschman index of `table3Revenue` equals $3754$. -/
theorem floor_herfindahlIndex_table3Revenue : Int.floor (herfindahlIndex table3Revenue) = 3754 := by
  rw [Int.floor_eq_iff, herfindahlIndex_table3Revenue]; norm_num

/-- At $(0.25, 0.65, 0.95)$, only the leading item of `table3Revenue` is `.classA`. -/
theorem classA_table3Revenue_default :
    Finset.univ.filter (fun i ↦ abcdClass table3Revenue 0.25 0.65 0.95 i = .classA) =
      {⟨0, by omega⟩} := by
  refine single_classA_of_herfindahlIndex_ge 0.65 0.95 (by omega)
    table3Revenue_strictAnti.antitone table3Revenue_pos (by norm_num) ?_
  rw [herfindahlIndex_table3Revenue]; norm_num

/-- Raising $t_a$ from $0.25$ to $0.60$ expands `.classA` of `table3Revenue` to `{0, 1}`. -/
theorem classA_table3Revenue_raised :
    Finset.univ.filter (fun i ↦ abcdClass table3Revenue 0.60 0.65 0.95 i = .classA) =
      {⟨0, by omega⟩, ⟨1, by omega⟩} := by
  have hc0 : cumRevenue table3Revenue 0 = 0 := cumRevenue_zero table3Revenue
  have hc1 : cumRevenue table3Revenue 1 = 180 := by
    rw [cumRevenue_succ (by omega), hc0]; norm_num [table3Revenue_def]
  have hc2 : cumRevenue table3Revenue 2 = 270 := by
    rw [cumRevenue_succ (by omega), hc1]; norm_num [table3Revenue_def]
  have hc3 : cumRevenue table3Revenue 3 = 320 := by
    rw [cumRevenue_succ (by omega), hc2]; norm_num [table3Revenue_def]
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  rw [abcdClass_eq_classA_iff]
  fin_cases i <;> dsimp only
  · simp only [cumRevenueShare_zero]; norm_num
  · rw [cumRevenueShare_def, hc1, totalRevenue_table3Revenue]; norm_num
  · rw [cumRevenueShare_def, hc2, totalRevenue_table3Revenue]
    exact ⟨fun h ↦ by norm_num at h, by rintro (h | h) <;> cases h⟩
  · rw [cumRevenueShare_def, hc3, totalRevenue_table3Revenue]
    exact ⟨fun h ↦ by norm_num at h, by rintro (h | h) <;> cases h⟩

/-- Uniform four-item benchmark revenue vector $(85, 85, 85, 85)$. -/
def table4Revenue : Fin 4 → ℝ := ![85, 85, 85, 85]

/-- Definitional unfolding of `table4Revenue`. -/
theorem table4Revenue_def : table4Revenue = ![85, 85, 85, 85] := by rfl

private theorem table4Revenue_eq_const : table4Revenue = fun _ : Fin 4 ↦ (85 : ℝ) := by
  ext i; fin_cases i <;> norm_num [table4Revenue_def]

/-- `table4Revenue` is sorted in non-increasing (`Antitone`) order. -/
theorem table4Revenue_antitone : Antitone table4Revenue :=
    fun _ _ _ ↦ by rw [table4Revenue_eq_const]

/-- Every item in `table4Revenue` has strictly positive revenue. -/
theorem table4Revenue_pos (i : Fin 4) : 0 < table4Revenue i := by
  rw [table4Revenue_eq_const]; norm_num

/-- Total revenue of `table4Revenue` equals $340$, matching `table3Revenue`. -/
theorem totalRevenue_table4Revenue : totalRevenue table4Revenue = 340 := by
  rw [table4Revenue_eq_const, totalRevenue_const]; norm_num

/-- Exact Herfindahl–Hirschman index of `table4Revenue`: $H = 2500 = 10^4 / 4$. -/
theorem herfindahlIndex_table4Revenue : herfindahlIndex table4Revenue = 2500 := by
  rw [table4Revenue_eq_const, herfindahlIndex_const (by omega) (by norm_num)]; norm_num

/-- For the same item count ($n = 4$) and total revenue ($340$), `table4Revenue` has strictly
lower concentration than `table3Revenue`. -/
theorem herfindahlIndex_table4Revenue_lt_table3Revenue :
    herfindahlIndex table4Revenue < herfindahlIndex table3Revenue := by
  rw [herfindahlIndex_table4Revenue, herfindahlIndex_table3Revenue]; norm_num

/-- On the uniform benchmark `table4Revenue` at $(0.25, 0.65, 0.95)$, `abcdClass` assigns three
distinct classes (`A, B, B, C`). -/
theorem abcdClass_table4Revenue :
    abcdClass table4Revenue 0.25 0.65 0.95 = ![.classA, .classB, .classB, .classC] := by
  have hs : ∀ k ≤ 4, cumRevenueShare table4Revenue k = (k : ℝ) / 4 := fun k hk ↦ by
    rw [table4Revenue_eq_const, cumRevenueShare_const (by norm_num) hk]; norm_num
  ext i
  fin_cases i <;> dsimp only
  · exact abcdClass_zero_eq_classA table4Revenue 0.65 0.95 (by omega) (by norm_num)
  · change abcdClass table4Revenue 0.25 0.65 0.95 ⟨1, by omega⟩ = .classB
    rw [abcdClass_eq_classB_iff]
    change 0.25 ≤ cumRevenueShare table4Revenue 1 ∧ cumRevenueShare table4Revenue 1 < 0.65
    rw [hs 1 (by omega)]; norm_num
  · change abcdClass table4Revenue 0.25 0.65 0.95 ⟨2, by omega⟩ = .classB
    rw [abcdClass_eq_classB_iff]
    change 0.25 ≤ cumRevenueShare table4Revenue 2 ∧ cumRevenueShare table4Revenue 2 < 0.65
    rw [hs 2 (by omega)]; norm_num
  · change abcdClass table4Revenue 0.25 0.65 0.95 ⟨3, by omega⟩ = .classC
    rw [abcdClass_eq_classC_iff table4Revenue (by norm_num)]
    change 0.65 ≤ cumRevenueShare table4Revenue 3 ∧ cumRevenueShare table4Revenue 3 < 0.95
    rw [hs 3 (by omega)]; norm_num

end Papers.arxiv_2106_02917

end
