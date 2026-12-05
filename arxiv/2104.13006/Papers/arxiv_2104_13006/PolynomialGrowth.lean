module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lei Shang and Min Wu,
"On the exponent of convergence of Engel series", arXiv:2104.13006 (v1),
https://arxiv.org/abs/2104.13006. Original paper copyright (c) 2021 Lei Shang and Min Wu,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Geometric.PackingMeasure
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Papers.arxiv_2104_13006.Exponent

import Mathlib.Analysis.PSeries

/-!
# Polynomial Growth Upper Bounds and Full-Measure Consequences for Engel Series

This module formalizes under standard Lean axioms the Hausdorff dimension upper bounds for sets
of prescribed lower polynomial digit growth
$D(x) = \liminf_{n \to \infty} \frac{\log d_n(x)}{\log n}$ and the resulting Lebesgue measure and
fractal dimension properties of the convergence-exponent level and sublevel sets for Lei Shang and
Min Wu, *On the exponent of convergence of Engel series* (`arXiv:2104.13006v1`):

1. **Sub-linear polynomial growth vanishing**: For $\beta < 1$, the set
   $\{x \in (0, 1) : D(x) \le \beta\}$ has Hausdorff dimension $0$.
2. **Band polynomial growth upper bound**: For $1 \le p \le q < \infty$, the band set
   $\{x \in (0, 1) : p \le D(x) \le q\}$ has Hausdorff dimension at most $(q - 1) / p$.
3. **Full sublevel polynomial growth upper bound**: For every $\alpha \in [0, \infty]$,
   $\dim_{\mathrm{H}}\{x \in (0, 1) : D(x) \le \alpha\}$ is at most $0$ when $\alpha \le 1$, at
   most $(\alpha - 1) / \alpha$ when $1 < \alpha < \infty$, and at most $1$ when $\alpha = \infty$.
4. **Lebesgue almost-everywhere vanishing and full-dimension sublevel sets**: Because
   $\dim_{\mathrm{H}}\{x \in (0, 1) : D(x) \le k + 2\} \le \frac{k + 1}{k + 2} < 1$, the set
   $\{x \in (0, 1) : \lambda(x) \ne 0\}$ has Lebesgue measure $0$. Consequently, $\lambda(x) = 0$
   almost everywhere on $(0, 1)$, $\{x \in (0, 1) : \lambda(x) = 0\}$ and every sublevel set
   $\{x \in (0, 1) : \lambda(x) \le \alpha\}$ have Lebesgue measure $1$, and every sublevel set has
   Hausdorff, packing, lower box-counting, and upper box-counting dimensions equal to $1$.

## Main declarations (in `Papers.arxiv_2104_13006`)

- **Polynomial growth Hausdorff dimension upper bounds**:
  - `dimH_engelLowerGrowth_le_of_lt_one`.
  - `dimH_engelLowerGrowth_Icc_le_ofReal`, `dimH_engelLowerGrowth_Icc_le`.
  - `dimH_engelLowerGrowth_le_upper`.
- **Lebesgue measure and sublevel set consequences**:
  - `volume_engelConvExp_ne_zero`, `ae_engelConvExp_eq_zero`.
  - `volume_engelLevelSet_zero`, `volume_engelLevelSet_of_pos`,
    `volume_engelSublevelSet`.
  - `dimH_engelSublevelSet`, `packingDim_engelSublevelSet`,
    `boxDim_engelSublevelSet`.

## Source correspondence

- `main.tex` (`arXiv:2104.13006v1`), Section 4:
  - Eq. (7) (lines 589–592, 607–635): `dimH_engelLowerGrowth_le_of_lt_one`.
  - Eq. (8) (lines 593–596, 638–682): `dimH_engelLowerGrowth_Icc_le_ofReal`,
    `dimH_engelLowerGrowth_Icc_le`.
  - Upper-bound proof of Theorem 4.2 (lines 700–768):
    `dimH_engelLowerGrowth_le_upper`.
- `main.tex` (`arXiv:2104.13006v1`), Sections 1, 3, and 4
  (lines 135, 138, 445, 518):
  - Lebesgue almost-everywhere vanishing of $\lambda(x)$ and measure of level/sublevel sets:
    `volume_engelConvExp_ne_zero`, `ae_engelConvExp_eq_zero`,
    `volume_engelLevelSet_zero`, `volume_engelLevelSet_of_pos`,
    `volume_engelSublevelSet`.
  - Full Hausdorff, packing, and box-counting dimensions of
    $\{x \in (0, 1) : \lambda(x) \le \alpha\}$:
    `dimH_engelSublevelSet`, `packingDim_engelSublevelSet`,
    `boxDim_engelSublevelSet`.
-/

@[expose] public section

open Real
open scoped NNReal ENNReal MeasureTheory Topology

namespace Papers.arxiv_2104_13006

/-! ### 1. Combinatorial and Hausdorff-measure covering helpers -/

private lemma choose_mul_factorial_le_pow : ∀ a k : ℕ, a.choose k * k.factorial ≤ a ^ k
  | _, 0 => by simp
  | 0, k + 1 => by simp
  | a + 1, k + 1 => by
    have hstep : (a + 1).choose (k + 1) * (k + 1) = (a + 1) * a.choose k := by
      simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq a k).symm
    calc
      (a + 1).choose (k + 1) * (k + 1).factorial
          = ((a + 1).choose (k + 1) * (k + 1)) * k.factorial := by
            rw [Nat.factorial_succ, Nat.mul_assoc]
      _ = (a + 1) * (a.choose k * k.factorial) := by rw [hstep, Nat.mul_assoc]
      _ ≤ (a + 1) * a ^ k := Nat.mul_le_mul_left (a + 1) (choose_mul_factorial_le_pow a k)
      _ ≤ (a + 1) * (a + 1) ^ k :=
            Nat.mul_le_mul_left (a + 1) (Nat.pow_le_pow_left (Nat.le_succ a) k)
      _ = (a + 1) ^ (k + 1) := by rw [Nat.pow_succ']

private lemma choose_le_pow (a k : ℕ) : a.choose k ≤ a ^ k :=
  (Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)).trans (choose_mul_factorial_le_pow a k)

private lemma dimH_le_one_of_subset_Ioo {S : Set ℝ} (hS : S ⊆ Set.Ioo (0 : ℝ) 1) :
    dimH S ≤ 1 := by
  rw [← Real.dimH_segment (x := (0 : ℝ)) (y := 1) zero_ne_one, segment_eq_Icc zero_le_one]
  exact dimH_mono fun x hx ↦ Set.Ioo_subset_Icc_self (hS hx)

private lemma exists_engelDigit_le_floor_rpow_of_engelLowerGrowth_lt {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hirr : Irrational x) {c : ℝ}
    (hlt : engelLowerGrowth x < ENNReal.ofReal c) {n : ℕ} (hn : 2 ≤ n) :
    ∃ k ≥ n, engelDigit k x ≤ ⌊(k : ℝ) ^ c⌋₊ := by
  rw [engelLowerGrowth_def] at hlt
  obtain ⟨k, hnk, hk_lt⟩ := Filter.frequently_atTop.mp
    (Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt) n
  have hk2 : 2 ≤ k := hn.trans hnk
  have hdiv_lt : Real.log (engelDigit k x) / Real.log k < c := by
    by_contra! hge
    exact hk_lt.not_ge (ENNReal.ofReal_le_ofReal hge)
  have hlog_k_pos : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hk2)
  have hd2 : 2 ≤ engelDigit k x :=
    (irrational_iff_forall_two_le_engelDigit hx).mp hirr k (by omega)
  have hdk_pos : (0 : ℝ) < (engelDigit k x : ℝ) := by positivity
  have hlog_lt : Real.log (engelDigit k x) < Real.log ((k : ℝ) ^ c) := by
    rw [Real.log_rpow (by positivity)]
    linarith [(div_lt_iff₀ hlog_k_pos).mp hdiv_lt]
  exact ⟨k, hnk, Nat.le_floor ((Real.log_lt_log_iff hdk_pos (by positivity)).mp hlog_lt).le⟩

private lemma dimH_le_ofReal_of_engelCylinder_cover {S : Set ℝ} {N₀ : ℕ}
    (F : ∀ k : ℕ, Finset (Fin k → ℕ)) {δ g : ℕ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hδ_nonneg : ∀ k ≥ N₀, 0 ≤ δ k) (hδ_anti : ∀ ⦃m n : ℕ⦄, N₀ ≤ m → m ≤ n → δ n ≤ δ m)
    (hδ_zero : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hcov : ∀ n ≥ N₀, S ⊆ ⋃ (k : ℕ) (_ : n ≤ k) (σ ∈ F k), engelCylinder k σ)
    (hdiam : ∀ k ≥ N₀, ∀ σ ∈ F k, Metric.diam (engelCylinder k σ) ≤ δ k)
    (hg_nonneg : ∀ k, 0 ≤ g k) (hg_sum : Summable g)
    (hterm : ∀ k ≥ N₀, ((F k).card : ℝ) * (δ k) ^ s ≤ g k) :
    dimH S ≤ ENNReal.ofReal s := by
  let ι : ℕ → Type := fun n ↦ Σ k : {k : ℕ // n ≤ k}, {σ : Fin k.1 → ℕ // σ ∈ F k.1}
  let t : ∀ n : ℕ, ι n → Set ℝ := fun _ i ↦ engelCylinder i.1.1 i.2.1
  let r : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (δ n)
  have hr_zero : Filter.Tendsto r Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, r] using (ENNReal.continuous_ofReal.tendsto 0).comp hδ_zero
  have hediam_le : ∀ k ≥ N₀, ∀ σ ∈ F k,
      Metric.ediam (engelCylinder k σ) ≤ ENNReal.ofReal (δ k) := fun k hk σ hσ ↦ by
    have hlt_top : Metric.ediam (engelCylinder k σ) < ⊤ :=
      (Metric.ediam_mono (engelCylinder_subset_Ioo k σ)).trans_lt (by simp [Real.ediam_Ioo])
    rw [← ENNReal.ofReal_toReal hlt_top.ne, ← Metric.diam]
    exact ENNReal.ofReal_le_ofReal (hdiam k hk σ hσ)
  have ht_diam : ∀ᶠ n : ℕ in Filter.atTop, ∀ i : ι n, Metric.ediam (t n i) ≤ r n := by
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn ⟨⟨k, hnk⟩, ⟨σ, hσ⟩⟩
    exact (hediam_le k (hn.trans hnk) σ hσ).trans (ENNReal.ofReal_le_ofReal (hδ_anti hn hnk))
  have ht_cov : ∀ᶠ n : ℕ in Filter.atTop, S ⊆ ⋃ i : ι n, t n i := by
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn x hx
    rcases Set.mem_iUnion₂.mp (hcov n hn hx) with ⟨k, hnk, hxk⟩
    rcases Set.mem_iUnion₂.mp hxk with ⟨σ, hσ, hxσ⟩
    exact Set.mem_iUnion.mpr ⟨⟨⟨k, hnk⟩, ⟨σ, hσ⟩⟩, hxσ⟩
  have hmeas_le :=
    MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum s S r hr_zero t ht_diam ht_cov
  have htsum_bound : ∀ᶠ n : ℕ in Filter.atTop,
      (∑' i : ι n, Metric.ediam (t n i) ^ s) ≤ ENNReal.ofReal (∑' m : ℕ, g (m + n)) := by
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    rw [tsum_sigma']
    let e : ℕ ≃ {k : ℕ // n ≤ k} :=
      { toFun := fun m ↦ ⟨m + n, Nat.le_add_left n m⟩
        invFun := fun k ↦ k.1 - n
        left_inv := fun m ↦ Nat.add_sub_cancel m n
        right_inv := fun k ↦ Subtype.ext (Nat.sub_add_cancel k.2) }
    rw [← e.tsum_eq]
    have hg_shift : Summable (fun m : ℕ ↦ g (m + n)) := (summable_nat_add_iff n).mpr hg_sum
    rw [ENNReal.ofReal_tsum_of_nonneg (fun m ↦ hg_nonneg (m + n)) hg_shift]
    refine tsum_le_tsum fun m ↦ ?_
    have hmn : N₀ ≤ m + n := hn.trans (Nat.le_add_left n m)
    rw [tsum_fintype]
    calc
      (∑ σ : {σ : Fin (m + n) → ℕ // σ ∈ F (m + n)},
          Metric.ediam (engelCylinder (m + n) σ.1) ^ s)
          ≤ ∑ _σ : {σ : Fin (m + n) → ℕ // σ ∈ F (m + n)},
              ENNReal.ofReal ((δ (m + n)) ^ s) :=
            Finset.sum_le_sum fun σ _ ↦
              (ENNReal.rpow_le_rpow (hediam_le (m + n) hmn σ.1 σ.2) hs).trans_eq
                (ENNReal.ofReal_rpow_of_nonneg (hδ_nonneg (m + n) hmn) hs)
      _ = ENNReal.ofReal (((F (m + n)).card : ℝ) * (δ (m + n)) ^ s) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (g (m + n)) := ENNReal.ofReal_le_ofReal (hterm (m + n) hmn)
  have htail_zero : Filter.Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal (∑' m : ℕ, g (m + n))) Filter.atTop (nhds 0) := by
    have hreal_tail : Filter.Tendsto (fun n : ℕ ↦ ∑' m : ℕ, g (m + n)) Filter.atTop (nhds 0) := by
      have hsub : Filter.Tendsto
          (fun n : ℕ ↦ (∑' i : ℕ, g i) - ∑ i ∈ Finset.range n, g i) Filter.atTop (nhds 0) := by
        simpa [sub_self] using
          (tendsto_const_nhds (x := ∑' i : ℕ, g i)).sub hg_sum.hasSum.tendsto_sum_nat
      exact hsub.congr fun n ↦ by linarith [hg_sum.sum_add_tsum_nat_add n]
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal_tail
  have hH_zero : μH[s] S = 0 :=
    le_antisymm
      (hmeas_le.trans ((Filter.liminf_le_liminf htsum_bound).trans_eq htail_zero.liminf_eq))
      zero_le
  let snn : ℝ≥0 := ⟨s, hs⟩
  have hsnn : (snn : ℝ≥0∞) = ENNReal.ofReal s := (ENNReal.ofReal_coe_nnreal).symm
  rw [← hsnn]
  refine dimH_le_of_hausdorffMeasure_ne_top ?_
  rw [show (snn : ℝ) = s from rfl, hH_zero]
  exact ENNReal.zero_ne_top

/-! ### 2. Sub-linear polynomial growth (`β < 1`) -/

private lemma summable_sublinear_cover_bound {c ε : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hε : 0 < ε) :
    Summable (fun k : ℕ ↦ (2 * (k : ℝ)) ^ ((k : ℝ) ^ c) * ((1 / 2 : ℝ) ^ k) ^ ε) := by
  set d : ℝ := (1 - c) / 2
  have hd_pos : 0 < d := by dsimp [d]; linarith
  set η : ℝ := ε * Real.log 2 / 2
  have hη_pos : 0 < η := div_pos (mul_pos hε (Real.log_pos one_lt_two)) zero_lt_two
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (max 1 ((((2 : ℝ) ^ d / d) / η) ^ d⁻¹))
  have hN₁_one : 1 ≤ N₁ := by exact_mod_cast (le_max_left _ _).trans hN₁
  have hgeom : Summable (fun m : ℕ ↦ (Real.exp (-η)) ^ (m + N₁)) :=
    (summable_nat_add_iff N₁).mpr
      (summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hη_pos)))
  rw [← summable_nat_add_iff N₁]
  refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  set k : ℕ := m + N₁
  have hk1 : 1 ≤ k := hN₁_one.trans (Nat.le_add_left N₁ m)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hlog_bound : Real.log (2 * (k : ℝ)) ≤ ((2 : ℝ) ^ d / d) * (k : ℝ) ^ d := by
    have h1 : d * Real.log (2 * (k : ℝ)) ≤ (2 * (k : ℝ)) ^ d :=
      (Real.log_rpow h2k_pos d).symm.le.trans
        ((Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2k_pos d)).trans (by linarith))
    rw [Real.mul_rpow zero_le_two hk_pos.le] at h1
    rwa [div_mul_eq_mul_div, le_div_iff₀ hd_pos, mul_comm]
  have hk_d_ge : ((2 : ℝ) ^ d / d) / η ≤ (k : ℝ) ^ d := by
    have hN₁_le_k : (N₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_add_left N₁ m
    have hbase_le : (((2 : ℝ) ^ d / d) / η) ^ d⁻¹ ≤ (k : ℝ) :=
      ((le_max_right 1 _).trans hN₁).trans hN₁_le_k
    calc
      ((2 : ℝ) ^ d / d) / η = ((((2 : ℝ) ^ d / d) / η) ^ d⁻¹) ^ d := by
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd_pos.ne', Real.rpow_one]
      _ ≤ (k : ℝ) ^ d := Real.rpow_le_rpow (by positivity) hbase_le hd_pos.le
  have hcoef_le : (2 : ℝ) ^ d / d ≤ η * (k : ℝ) ^ d := by linarith [(div_le_iff₀ hη_pos).mp hk_d_ge]
  have hexp_sublinear : (k : ℝ) ^ c * Real.log (2 * (k : ℝ)) ≤ η * (k : ℝ) := by
    have hsum_exp : c + d + d = 1 := by dsimp [d]; ring
    calc
      (k : ℝ) ^ c * Real.log (2 * (k : ℝ))
          ≤ (k : ℝ) ^ c * (((2 : ℝ) ^ d / d) * (k : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_left hlog_bound (by positivity)
      _ = ((2 : ℝ) ^ d / d) * (k : ℝ) ^ (c + d) := by
            rw [← mul_assoc, mul_comm ((k : ℝ) ^ c), mul_assoc, ← Real.rpow_add hk_pos]
      _ ≤ (η * (k : ℝ) ^ d) * (k : ℝ) ^ (c + d) :=
            mul_le_mul_of_nonneg_right hcoef_le (by positivity)
      _ = η * (k : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hk_pos, add_comm d (c + d), hsum_exp, Real.rpow_one]
  have hpow_half : ((1 / 2 : ℝ) ^ k) ^ ε = Real.exp (-(2 * η) * (k : ℝ)) := by
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k), Real.log_pow, one_div,
      Real.log_inv]
    congr 1; dsimp [η]; ring
  rw [Real.rpow_def_of_pos h2k_pos, mul_comm (Real.log (2 * (k : ℝ))), hpow_half, ← Real.exp_add,
    ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma card_engelBoundedTuples_le_two_mul_rpow {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (hc1 : c < 1) :
    ((engelBoundedTuples k ⌊(k : ℝ) ^ c⌋₊).card : ℝ) ≤ (2 * (k : ℝ)) ^ ((k : ℝ) ^ c) := by
  set M : ℕ := ⌊(k : ℝ) ^ c⌋₊
  by_cases hM : 2 ≤ M
  · have hk1 : 1 ≤ k := by omega
    have hM_le_k : M ≤ k := Nat.floor_le_of_le <|
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) hc1.le).trans_eq (Real.rpow_one _)
    have hcard_nat : (engelBoundedTuples k M).card ≤ (2 * k) ^ M := by
      rw [card_engelBoundedTuples hk1 hM]
      have hsymm : (k + M - 2).choose k = (k + M - 2).choose (M - 2) := by
        have hsub : k + M - 2 - k = M - 2 := by omega
        rw [← hsub]
        exact (Nat.choose_symm (by omega : k ≤ k + M - 2)).symm
      rw [hsymm]
      exact (choose_le_pow _ _).trans
        ((Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) (Nat.sub_le M 2)))
    calc
      ((engelBoundedTuples k M).card : ℝ) ≤ (((2 * k) ^ M : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ = (2 * (k : ℝ)) ^ (M : ℝ) := by simp [Real.rpow_natCast]
      _ ≤ (2 * (k : ℝ)) ^ ((k : ℝ) ^ c) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * k))
              (Nat.floor_le (by positivity))
  · have hemp : engelBoundedTuples k M = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      have h0 := (mem_engelBoundedTuples.mp hσ).1 ⟨0, by omega⟩
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity

/-- For any $\beta < 1$, the set $\{x \in (0, 1) : D(x) \le \beta\}$ of numbers whose Engel digits
have sub-linear lower polynomial growth rate has Hausdorff dimension $0$. -/
theorem dimH_engelLowerGrowth_le_of_lt_one {β : ℝ≥0∞} (hβ : β < 1) :
    dimH {x ∈ Set.Ioo (0 : ℝ) 1 | engelLowerGrowth x ≤ β} = 0 := by
  let S_rat : Set ℝ := {x ∈ Set.Ioo (0 : ℝ) 1 | ¬ Irrational x ∧ engelLowerGrowth x ≤ β}
  let S_irr : Set ℝ := {x ∈ Set.Ioo (0 : ℝ) 1 | Irrational x ∧ engelLowerGrowth x ≤ β}
  have hsplit : {x ∈ Set.Ioo (0 : ℝ) 1 | engelLowerGrowth x ≤ β} = S_rat ∪ S_irr := by
    ext x
    simp only [S_rat, S_irr, Set.mem_ofPred_eq, Set.mem_union]
    by_cases h : Irrational x <;> tauto
  have hrat_zero : dimH S_rat = 0 := by
    refine Set.Countable.dimH_zero ((Set.countable_range ((↑) : ℚ → ℝ)).mono fun x hx ↦ ?_)
    have hnot : ¬ Irrational x := hx.2.1
    rwa [Irrational, not_not] at hnot
  rw [hsplit, dimH_union, hrat_zero, zero_max]
  refine le_antisymm ?_ zero_le
  have hβ_top : β ≠ ⊤ := (hβ.trans ENNReal.one_lt_top).ne
  set b : ℝ := β.toReal
  have hb_nonneg : 0 ≤ b := ENNReal.toReal_nonneg
  have hb_lt_one : b < 1 := by simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hβ
  have hb_ofReal : ENNReal.ofReal b = β := ENNReal.ofReal_toReal hβ_top
  have hdim_le : ∀ ε : ℝ, 0 < ε → b + ε < 1 → dimH S_irr ≤ ENNReal.ofReal ε := by
    intro ε hε hbe1
    set c : ℝ := b + ε
    have hc0 : 0 < c := by dsimp [c]; linarith
    refine dimH_le_ofReal_of_engelCylinder_cover (N₀ := 2)
      (fun k ↦ engelBoundedTuples k ⌊(k : ℝ) ^ c⌋₊)
      (δ := fun k ↦ (1 / 2 : ℝ) ^ k)
      (g := fun k ↦ (2 * (k : ℝ)) ^ ((k : ℝ) ^ c) * ((1 / 2 : ℝ) ^ k) ^ ε)
      hε.le (fun _ _ ↦ by positivity)
      (fun m n _ hmn ↦ pow_le_pow_of_le_one (by positivity) (by norm_num) hmn)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
      ?_ (fun k _ σ _ ↦ diam_engelCylinder_le_two_pow k σ)
      (fun _ ↦ by positivity) (summable_sublinear_cover_bound hc0 hbe1 hε)
      (fun k hk ↦ mul_le_mul_of_nonneg_right
        (card_engelBoundedTuples_le_two_mul_rpow hk hbe1) (by positivity))
    intro n hn x ⟨hx, hirr, hxβ⟩
    have hlt_c : engelLowerGrowth x < ENNReal.ofReal c :=
      (hxβ.trans_eq hb_ofReal.symm).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hc0).mpr (by linarith))
    obtain ⟨k, hnk, hdk_le⟩ :=
      exists_engelDigit_le_floor_rpow_of_engelLowerGrowth_lt hx hirr hlt_c hn
    have hd2 := (irrational_iff_forall_two_le_engelDigit hx).mp hirr
    have hmono := engelDigit_mono_of_irrational hx hirr
    let σ : Fin k → ℕ := fun i ↦ engelDigit (i.1 + 1) x
    have hσ_mem : σ ∈ engelBoundedTuples k ⌊(k : ℝ) ^ c⌋₊ :=
      mem_engelBoundedTuples.mpr
        ⟨fun i ↦ ⟨hd2 (i.1 + 1) (Nat.le_add_left 1 i.1),
          (hmono (Nat.le_add_left 1 i.1) (by omega)).trans hdk_le⟩,
        fun i j hij ↦ hmono (Nat.le_add_left 1 i.1) (Nat.add_le_add_right hij 1)⟩
    have hx_cyl : x ∈ engelCylinder k σ :=
      (mem_engelCylinder_iff_of_one_le
        (fun i ↦ (by decide : 1 ≤ 2).trans (hd2 (i.1 + 1) (Nat.le_add_left 1 i.1)))).mpr
        ⟨hx, fun _ ↦ rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨k, hnk, Set.mem_iUnion₂.mpr ⟨σ, hσ_mem, hx_cyl⟩⟩
  have htend0 : Filter.Tendsto
      (fun m : ℕ ↦ ENNReal.ofReal ((1 - b) / ((m + 2 : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun m : ℕ ↦ (((m + 2 : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2))
    have hreal : Filter.Tendsto
        (fun m : ℕ ↦ (1 - b) / ((m + 2 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hinv.const_mul (1 - b)
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  refine le_of_tendsto_of_tendsto tendsto_const_nhds htend0 (Filter.Eventually.of_forall fun m ↦ ?_)
  have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 m
  have hle : (1 - b) / ((m + 2 : ℕ) : ℝ) ≤ (1 - b) / 2 :=
    div_le_div_of_nonneg_left (by linarith) zero_lt_two hm2
  exact hdim_le _ (div_pos (by linarith) (by positivity)) (by linarith)

/-! ### 3. Band polynomial growth upper bound (`1 ≤ p ≤ q < ∞`) -/

private lemma factorial_mul_prod_Icc {N : ℕ} (hN : 1 ≤ N) :
    ∀ {k : ℕ}, N - 1 ≤ k →
      ((N - 1).factorial : ℝ) * (∏ j ∈ Finset.Icc N k, (j : ℝ)) = (k.factorial : ℝ) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp [Finset.Icc_eq_empty (by omega : ¬ N ≤ N - 1)]
  | succ m _ ih =>
    rw [Finset.prod_Icc_succ_top (by omega : N ≤ m + 1) (fun j ↦ (j : ℝ)), ← mul_assoc, ih,
      Nat.factorial_succ]
    push_cast; ring

private lemma pow_le_factorial_add (K : ℕ) : ∀ m : ℕ, K ^ m ≤ (K + m).factorial
  | 0 => by simp [Nat.one_le_iff_ne_zero, Nat.factorial_ne_zero]
  | m + 1 => by
    calc
      K ^ (m + 1) = K ^ m * K := Nat.pow_succ K m
      _ ≤ (K + m).factorial * (K + m + 1) := Nat.mul_le_mul (pow_le_factorial_add K m) (by omega)
      _ = (K + (m + 1)).factorial := by rw [← Nat.add_assoc, Nat.factorial_succ, Nat.mul_comm]

private lemma summable_pow_mul_factorial_rpow_neg {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    Summable (fun k : ℕ ↦ A ^ k * (k.factorial : ℝ) ^ (-ε)) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (max 1 ((2 * A) ^ (2 / ε)))
  have hK1 : 1 ≤ K := by exact_mod_cast (le_max_left _ _).trans hK
  have hK_real_ge : 2 * A ≤ (K : ℝ) ^ (ε / 2) := by
    have hexp1 : (2 / ε) * (ε / 2) = 1 := by field_simp [hε.ne']
    calc
      2 * A = ((2 * A) ^ (2 / ε)) ^ (ε / 2) := by
        rw [← Real.rpow_mul (by positivity), hexp1, Real.rpow_one]
      _ ≤ (K : ℝ) ^ (ε / 2) :=
        Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hK) (by positivity)
  rw [← summable_nat_add_iff (2 * K)]
  refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1))
    |>.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  set k : ℕ := m + 2 * K
  have hfact_ge : (K : ℝ) ^ (m + K) ≤ (k.factorial : ℝ) := by
    have hnat : K ^ (m + K) ≤ k.factorial := by
      rw [show k = K + (m + K) by omega]
      exact pow_le_factorial_add K (m + K)
    exact_mod_cast hnat
  have h2A_le_fact : (2 * A) ^ k ≤ (k.factorial : ℝ) ^ ε := by
    have hk_cast : (k : ℝ) ≤ 2 * ((m + K : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * (m + K))
    have hk_le : (k : ℝ) * (ε / 2) ≤ ((m + K : ℕ) : ℝ) * ε := by
      linarith [mul_le_mul_of_nonneg_right hk_cast (half_pos hε).le]
    calc
      (2 * A) ^ k ≤ ((K : ℝ) ^ (ε / 2)) ^ k := pow_le_pow_left₀ (by positivity) hK_real_ge k
      _ = (K : ℝ) ^ ((k : ℝ) * (ε / 2)) := by
            rw [← Real.rpow_natCast ((K : ℝ) ^ (ε / 2)) k, ← Real.rpow_mul (by positivity),
              mul_comm]
      _ ≤ (K : ℝ) ^ (((m + K : ℕ) : ℝ) * ε) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK1) hk_le
      _ = ((K : ℝ) ^ (m + K)) ^ ε := by
            rw [← Real.rpow_natCast (K : ℝ) (m + K), ← Real.rpow_mul (by positivity)]
      _ ≤ (k.factorial : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hfact_ge hε.le
  have hinv_le : (k.factorial : ℝ) ^ (-ε) ≤ ((2 * A) ^ k)⁻¹ := by
    rw [Real.rpow_neg (Nat.cast_nonneg _)]
    exact inv_anti₀ (by positivity) h2A_le_fact
  calc
    A ^ k * (k.factorial : ℝ) ^ (-ε) ≤ A ^ k * ((2 * A) ^ k)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = (A / (2 * A)) ^ k := by rw [← div_eq_mul_inv, div_pow]
    _ = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (2 * K) := by
          rw [show A / (2 * A) = (1 / 2 : ℝ) by field_simp [hA.ne'], pow_add]
    _ ≤ (1 / 2 : ℝ) ^ m := by
          nlinarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := 2 * K),
            pow_pos (by positivity : (0 : ℝ) < 1 / 2) m]

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma diam_engelCylinder_band_le {N k : ℕ} (hN : 2 ≤ N) (hNk : N ≤ k) {r : ℝ}
    {σ : Fin k → ℕ} (hσ2 : ∀ i : Fin k, 2 ≤ σ i) (hmono : Monotone σ)
    (hlo : ∀ i : Fin k, N ≤ i.1 + 1 → ((i.1 + 1 : ℕ) : ℝ) ^ r ≤ (σ i : ℝ)) :
    Metric.diam (engelCylinder k σ) ≤
      (((N - 1).factorial : ℝ) / (k.factorial : ℝ)) ^ r := by
  have hk_pos : 0 < k := by omega
  rw [diam_engelCylinder hk_pos (isEngelAdmissibleFin_iff.mpr ⟨hσ2, hmono⟩)]
  have hprod_ge : ((k.factorial : ℝ) / ((N - 1).factorial : ℝ)) ^ r ≤ ∏ i : Fin k, (σ i : ℝ) := by
    have hfact_div : (k.factorial : ℝ) / ((N - 1).factorial : ℝ) =
        ∏ j ∈ Finset.Icc N k, (j : ℝ) := by
      have hN_fac_ne : ((N - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [div_eq_iff hN_fac_ne, mul_comm]
      exact (factorial_mul_prod_Icc (by omega) (by omega)).symm
    rw [hfact_div, finset_prod_rpow _ _ r (fun _ _ ↦ Nat.cast_nonneg _)]
    have hinj : Function.Injective (fun i : Fin k ↦ i.1 + 1) := fun a b h ↦ by
      dsimp at h; exact Fin.ext (by omega)
    have hmap : Finset.Icc N k =
        (Finset.univ.filter (fun i : Fin k ↦ N ≤ i.1 + 1)).map
          ⟨fun i : Fin k ↦ i.1 + 1, hinj⟩ := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hNj, hjk⟩ ↦ ⟨⟨j - 1, by omega⟩, by dsimp; omega, by dsimp; omega⟩, ?_⟩
      rintro ⟨i, hiN, rfl⟩; exact ⟨hiN, by dsimp; omega⟩
    rw [hmap, Finset.prod_map]
    calc
      (∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ N ≤ i.1 + 1), ((i.1 + 1 : ℕ) : ℝ) ^ r)
          ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ N ≤ i.1 + 1), (σ i : ℝ) := by
            gcongr with i hi
            exact hlo i (Finset.mem_filter.mp hi).2
      _ ≤ ∏ i : Fin k, (σ i : ℝ) := by
            rw [← Nat.cast_prod, ← Nat.cast_prod, Nat.cast_le]
            refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) fun i _ _ ↦ ?_
            have := hσ2 i; omega
  have hlast_ge : (1 : ℝ) ≤ (σ ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (σ ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩ : ℝ) := by exact_mod_cast hσ2 _
    linarith
  have hpos_div : 0 < (k.factorial : ℝ) / ((N - 1).factorial : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hmul_ge : ((k.factorial : ℝ) / ((N - 1).factorial : ℝ)) ^ r ≤
      (∏ i : Fin k, (σ i : ℝ)) * ((σ ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩ : ℝ) - 1) := by
    simpa using mul_le_mul hprod_ge hlast_ge zero_le_one
      ((Real.rpow_pos_of_pos hpos_div r).le.trans hprod_ge)
  calc
    ((∏ i : Fin k, (σ i : ℝ)) * ((σ ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩ : ℝ) - 1))⁻¹
        ≤ (((k.factorial : ℝ) / ((N - 1).factorial : ℝ)) ^ r)⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hpos_div r) hmul_ge
    _ = (((N - 1).factorial : ℝ) / (k.factorial : ℝ)) ^ r := by
          rw [← Real.inv_rpow hpos_div.le, inv_div]

private lemma card_engelBoundedTuples_band_le {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 1 ≤ c) :
    ((engelBoundedTuples k ⌊(k : ℝ) ^ c⌋₊).card : ℝ) ≤
      (2 * Real.exp c) ^ k * (k.factorial : ℝ) ^ (c - 1) := by
  set M : ℕ := ⌊(k : ℝ) ^ c⌋₊
  have hk1 : 1 ≤ k := by omega
  have hk_le_rpow : (k : ℝ) ≤ (k : ℝ) ^ c :=
    (Real.rpow_one (k : ℝ)).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) hc)
  have hM2 : 2 ≤ M :=
    Nat.le_floor ((by exact_mod_cast hk : (2 : ℝ) ≤ (k : ℝ)).trans hk_le_rpow)
  have hcard_fac : ((engelBoundedTuples k M).card : ℝ) * (k.factorial : ℝ) ≤
      ((k : ℝ) + (M : ℝ)) ^ k := by
    have hnat : (engelBoundedTuples k M).card * k.factorial ≤ (k + M) ^ k := by
      rw [card_engelBoundedTuples hk1 hM2]
      exact (choose_mul_factorial_le_pow (k + M - 2) k).trans (Nat.pow_le_pow_left (by omega) k)
    exact_mod_cast hnat
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hk_pow_le : (k : ℝ) ^ k ≤ Real.exp (k : ℝ) * (k.factorial : ℝ) := by
    rw [← div_le_iff₀ hfac_pos]
    exact (Finset.single_le_sum (f := fun i : ℕ ↦ (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1))
  have hM_le : (M : ℝ) ≤ (k : ℝ) ^ c := Nat.floor_le (by positivity)
  have hsum_pow : ((k : ℝ) + (M : ℝ)) ^ k ≤ (2 * Real.exp c) ^ k * (k.factorial : ℝ) ^ c := calc
    ((k : ℝ) + (M : ℝ)) ^ k ≤ (2 * (k : ℝ) ^ c) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    _ = (2 : ℝ) ^ k * ((k : ℝ) ^ k) ^ c := by
          rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ c) k, ← Real.rpow_mul (Nat.cast_nonneg k),
            mul_comm c (k : ℝ), Real.rpow_mul (Nat.cast_nonneg k), Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ k * (Real.exp (k : ℝ) * (k.factorial : ℝ)) ^ c :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hk_pow_le (by linarith))
            (by positivity)
    _ = (2 * Real.exp c) ^ k * (k.factorial : ℝ) ^ c := by
          rw [Real.mul_rpow (Real.exp_nonneg _) (Nat.cast_nonneg _), ← Real.exp_mul,
            Real.exp_nat_mul, mul_pow, mul_assoc]
  rw [← le_div_iff₀ hfac_pos] at hcard_fac
  refine hcard_fac.trans ?_
  rw [div_le_iff₀ hfac_pos, mul_assoc, ← Real.rpow_add_one hfac_pos.ne', sub_add_cancel]
  exact hsum_pow

private lemma dimH_bandPiece_le {N : ℕ} (hN : 2 ≤ N) {p q ε : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hε0 : 0 < ε) (hεp : ε < p) :
    dimH {x ∈ Set.Ioo (0 : ℝ) 1 |
      Irrational x ∧ (∀ j ≥ N, (j : ℝ) ^ (p - ε) ≤ (engelDigit j x : ℝ)) ∧
        ∀ n ≥ N, ∃ k ≥ n, engelDigit k x ≤ ⌊(k : ℝ) ^ (q + ε)⌋₊} ≤
      ENNReal.ofReal ((q + 2 * ε - 1) / (p - ε)) := by
  set r : ℝ := p - ε
  have hr_pos : 0 < r := by dsimp [r]; linarith
  set c : ℝ := q + ε
  have hc1 : 1 ≤ c := by dsimp [c]; linarith
  set s : ℝ := (q + 2 * ε - 1) / r
  have hs_pos : 0 < s := div_pos (by linarith) hr_pos
  let F : ∀ k : ℕ, Finset (Fin k → ℕ) := fun k ↦
    (engelBoundedTuples k ⌊(k : ℝ) ^ c⌋₊).filter
      fun σ ↦ ∀ i : Fin k, N ≤ i.1 + 1 → ((i.1 + 1 : ℕ) : ℝ) ^ r ≤ (σ i : ℝ)
  let δ : ℕ → ℝ := fun k ↦ (((N - 1).factorial : ℝ) / (k.factorial : ℝ)) ^ r
  let C₀ : ℝ := ((N - 1).factorial : ℝ) ^ (q + 2 * ε - 1)
  let g : ℕ → ℝ := fun k ↦ C₀ * ((2 * Real.exp c) ^ k * (k.factorial : ℝ) ^ (-ε))
  have hδ_zero : Filter.Tendsto δ Filter.atTop (nhds 0) := by
    have hbound_zero : Filter.Tendsto
        (fun k : ℕ ↦ ((N - 1).factorial : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) := by
      have hmul : Filter.Tendsto
          (fun k : ℕ ↦ ((N - 1).factorial : ℝ) * (k : ℝ)⁻¹) Filter.atTop (nhds 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
          ((N - 1).factorial : ℝ)
      exact hmul.congr fun k ↦ (div_eq_mul_inv _ _).symm
    have hdiv_zero : Filter.Tendsto
        (fun k : ℕ ↦ ((N - 1).factorial : ℝ) / (k.factorial : ℝ)) Filter.atTop (nhds 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_ hbound_zero
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (by exact_mod_cast Nat.self_le_factorial k)
    have hrpow_cont : Filter.Tendsto (fun u : ℝ ↦ u ^ r) (nhds 0) (nhds 0) := by
      simpa [Real.zero_rpow hr_pos.ne'] using
        (Real.continuousAt_rpow_const 0 r (Or.inr hr_pos.le)).tendsto
    exact hrpow_cont.comp hdiv_zero
  refine dimH_le_ofReal_of_engelCylinder_cover (N₀ := N) F hs_pos.le
    (fun _ _ ↦ by positivity)
    (fun m n _ hmn ↦ Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (Nat.factorial_pos m))
        (by exact_mod_cast Nat.factorial_le hmn)) hr_pos.le)
    hδ_zero ?_ ?_ (fun _ ↦ by positivity)
    ((summable_pow_mul_factorial_rpow_neg (A := 2 * Real.exp c) (by positivity) hε0).mul_left C₀)
    ?_
  · intro n hn x ⟨hx, hirr, hlo, hfreq⟩
    obtain ⟨k, hnk, hdk_le⟩ := hfreq n hn
    let σ : Fin k → ℕ := fun i ↦ engelDigit (i.1 + 1) x
    have hd2 := (irrational_iff_forall_two_le_engelDigit hx).mp hirr
    have hmono := engelDigit_mono_of_irrational hx hirr
    have hσ_mem : σ ∈ F k := Finset.mem_filter.mpr
      ⟨mem_engelBoundedTuples.mpr
        ⟨fun i ↦ ⟨hd2 (i.1 + 1) (Nat.le_add_left 1 i.1),
          (hmono (Nat.le_add_left 1 i.1) (by omega)).trans hdk_le⟩,
        fun i j hij ↦ hmono (Nat.le_add_left 1 i.1) (Nat.add_le_add_right hij 1)⟩,
      fun i hiN ↦ hlo (i.1 + 1) hiN⟩
    have hx_cyl : x ∈ engelCylinder k σ :=
      (mem_engelCylinder_iff_of_one_le
        (fun i ↦ (by decide : 1 ≤ 2).trans (hd2 (i.1 + 1) (Nat.le_add_left 1 i.1)))).mpr
        ⟨hx, fun _ ↦ rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨k, hnk, Set.mem_iUnion₂.mpr ⟨σ, hσ_mem, hx_cyl⟩⟩
  · intro k hk σ hσ
    rcases Finset.mem_filter.mp hσ with ⟨hσ_tup, hσ_lo⟩
    rcases mem_engelBoundedTuples.mp hσ_tup with ⟨hσ_bds, hσ_mono⟩
    exact diam_engelCylinder_band_le hN hk (fun i ↦ (hσ_bds i).1) hσ_mono hσ_lo
  · intro k hk
    have hcard_le : ((F k).card : ℝ) ≤ (2 * Real.exp c) ^ k * (k.factorial : ℝ) ^ (c - 1) :=
      (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
        (card_engelBoundedTuples_band_le (hN.trans hk) hc1)
    have hrs : r * s = q + 2 * ε - 1 := mul_div_cancel₀ _ hr_pos.ne'
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hδ_pow : (δ k) ^ s = C₀ * (k.factorial : ℝ) ^ (-(q + 2 * ε - 1)) := by
      dsimp [δ, C₀]
      rw [← Real.rpow_mul (by positivity), hrs,
        Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), div_eq_mul_inv,
        Real.rpow_neg (Nat.cast_nonneg _)]
    calc
      ((F k).card : ℝ) * (δ k) ^ s
          ≤ ((2 * Real.exp c) ^ k * (k.factorial : ℝ) ^ (c - 1)) * (δ k) ^ s :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = C₀ * ((2 * Real.exp c) ^ k *
            ((k.factorial : ℝ) ^ (c - 1) * (k.factorial : ℝ) ^ (-(q + 2 * ε - 1)))) := by
            rw [hδ_pow]; ring
      _ = g k := by
            dsimp [g, c]; rw [← Real.rpow_add hfac_pos]; congr 3; ring

/-- For real exponents $1 \le p \le q$, the band set
$\{x \in (0, 1) : p \le D(x) \le q\}$ has Hausdorff dimension at most $(q - 1) / p$. -/
theorem dimH_engelLowerGrowth_Icc_le_ofReal {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    dimH {x ∈ Set.Ioo (0 : ℝ) 1 |
      ENNReal.ofReal p ≤ engelLowerGrowth x ∧ engelLowerGrowth x ≤ ENNReal.ofReal q} ≤
      ENNReal.ofReal ((q - 1) / p) := by
  set S : Set ℝ :=
    {x ∈ Set.Ioo (0 : ℝ) 1 |
      ENNReal.ofReal p ≤ engelLowerGrowth x ∧ engelLowerGrowth x ≤ ENNReal.ofReal q}
  have hdim_eps : ∀ ε : ℝ, 0 < ε → ε < p →
      dimH S ≤ ENNReal.ofReal ((q + 2 * ε - 1) / (p - ε)) := by
    intro ε hε0 hεp
    let B : ℕ → Set ℝ := fun N ↦
      {x ∈ Set.Ioo (0 : ℝ) 1 |
        Irrational x ∧ (∀ j ≥ N, (j : ℝ) ^ (p - ε) ≤ (engelDigit j x : ℝ)) ∧
          ∀ n ≥ N, ∃ k ≥ n, engelDigit k x ≤ ⌊(k : ℝ) ^ (q + ε)⌋₊}
    have hsub : S ⊆ ⋃ N : {N : ℕ // 2 ≤ N}, B N.1 := by
      intro x ⟨hx, hpx, hxq⟩
      have hp_pos : 0 < p := by linarith
      have hirr : Irrational x := by
        by_contra hrat
        rw [engelLowerGrowth_of_not_irrational hx hrat] at hpx
        exact (ENNReal.ofReal_pos.mpr hp_pos).not_ge hpx
      have hd2 := (irrational_iff_forall_two_le_engelDigit hx).mp hirr
      have hlo_lt : ENNReal.ofReal (p - ε) < engelLowerGrowth x :=
        ((ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr (by linarith)).trans_le hpx
      rw [engelLowerGrowth_def] at hlo_lt
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
        (Filter.eventually_lt_of_lt_liminf hlo_lt (by isBoundedDefault))
      set N : ℕ := max N₁ 2
      have hN2 : 2 ≤ N := le_max_right N₁ 2
      refine Set.mem_iUnion.mpr ⟨⟨N, hN2⟩, hx, hirr, ?_, fun n hn ↦ ?_⟩
      · intro j hj
        have hj2 : 2 ≤ j := hN2.trans hj
        have hlt_j := hN₁ j ((le_max_left N₁ 2).trans hj)
        have hdiv_gt : p - ε < Real.log (engelDigit j x) / Real.log j := by
          by_contra! hle
          exact hlt_j.not_ge (ENNReal.ofReal_le_ofReal hle)
        have hlog_j_pos : 0 < Real.log (j : ℝ) :=
          Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hj2)
        have hlog_gt : Real.log ((j : ℝ) ^ (p - ε)) < Real.log (engelDigit j x) := by
          rw [Real.log_rpow (by positivity)]
          exact (lt_div_iff₀ hlog_j_pos).mp hdiv_gt
        have hdj_pos : (0 : ℝ) < (engelDigit j x : ℝ) := by have := hd2 j (by omega); positivity
        exact ((Real.log_lt_log_iff (by positivity) hdj_pos).mp hlog_gt).le
      · have hhi_lt : engelLowerGrowth x < ENNReal.ofReal (q + ε) :=
          hxq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
        exact exists_engelDigit_le_floor_rpow_of_engelLowerGrowth_lt hx hirr hhi_lt (hN2.trans hn)
    calc
      dimH S ≤ dimH (⋃ N : {N : ℕ // 2 ≤ N}, B N.1) := dimH_mono hsub
      _ = ⨆ N : {N : ℕ // 2 ≤ N}, dimH (B N.1) := dimH_iUnion _
      _ ≤ ENNReal.ofReal ((q + 2 * ε - 1) / (p - ε)) :=
            iSup_le fun N ↦ dimH_bandPiece_le N.2 hp hpq hε0 hεp
  have htend : Filter.Tendsto
      (fun m : ℕ ↦
        ENNReal.ofReal ((q + 2 * (1 / ((m + 2 : ℕ) : ℝ)) - 1) / (p - 1 / ((m + 2 : ℕ) : ℝ))))
      Filter.atTop (nhds (ENNReal.ofReal ((q - 1) / p))) := by
    have hinv : Filter.Tendsto (fun m : ℕ ↦ 1 / ((m + 2 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2))).congr
        fun m ↦ (one_div _).symm
    have hnum : Filter.Tendsto
        (fun m : ℕ ↦ q + 2 * (1 / ((m + 2 : ℕ) : ℝ)) - 1) Filter.atTop (nhds (q - 1)) := by
      simpa using (tendsto_const_nhds.add (hinv.const_mul 2)).sub tendsto_const_nhds
    have hden : Filter.Tendsto
        (fun m : ℕ ↦ p - 1 / ((m + 2 : ℕ) : ℝ)) Filter.atTop (nhds p) := by
      simpa using tendsto_const_nhds.sub hinv
    exact (ENNReal.continuous_ofReal.tendsto _).comp (hnum.div hden (by linarith))
  refine le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall fun m ↦ ?_)
  have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 m
  have hle : 1 / ((m + 2 : ℕ) : ℝ) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one zero_lt_two hm2
  exact hdim_eps _ (div_pos one_pos (by positivity)) (by linarith)

/-- For extended-real exponents $1 \le p \le q$ with $q \ne \infty$, the band set
$\{x \in (0, 1) : p \le D(x) \le q\}$ has Hausdorff dimension at most $(q - 1) / p$. -/
theorem dimH_engelLowerGrowth_Icc_le {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≠ ⊤) :
    dimH {x ∈ Set.Ioo (0 : ℝ) 1 | p ≤ engelLowerGrowth x ∧ engelLowerGrowth x ≤ q} ≤
      (q - 1) / p := by
  have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top hq hpq
  have hp_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hpq_real : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
  have h1 := dimH_engelLowerGrowth_Icc_le_ofReal hp_real hpq_real
  rw [ENNReal.ofReal_toReal hp_top, ENNReal.ofReal_toReal hq] at h1
  refine h1.trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_sub _ zero_le_one,
    ENNReal.ofReal_toReal hq, ENNReal.ofReal_one, ENNReal.ofReal_toReal hp_top]

/-! ### 4. Full upper bound on `dimH {x ∈ (0, 1) : D(x) ≤ α}` -/

private lemma dimH_engelLowerGrowth_le_one :
    dimH {x ∈ Set.Ioo (0 : ℝ) 1 | engelLowerGrowth x ≤ 1} = 0 := by
  refine le_antisymm ?_ zero_le
  let U : ℕ → Set ℝ := fun k ↦
    {x ∈ Set.Ioo (0 : ℝ) 1 |
      engelLowerGrowth x ≤ ENNReal.ofReal (1 - 1 / ((k + 2 : ℕ) : ℝ))}
  let E₁ : Set ℝ := {x ∈ Set.Ioo (0 : ℝ) 1 | 1 ≤ engelLowerGrowth x ∧ engelLowerGrowth x ≤ 1}
  have hsub : {x ∈ Set.Ioo (0 : ℝ) 1 | engelLowerGrowth x ≤ 1} ⊆ (⋃ k : ℕ, U k) ∪ E₁ := by
    intro x ⟨hx, hx1⟩
    rcases eq_or_lt_of_le hx1 with heq | hlt
    · exact Or.inr ⟨hx, heq.symm.le, heq.le⟩
    · have htop : engelLowerGrowth x ≠ ⊤ := (hlt.trans ENNReal.one_lt_top).ne
      set d : ℝ := (engelLowerGrowth x).toReal
      have hd_lt : d < 1 := by simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
      obtain ⟨k, hk⟩ := exists_nat_ge (1 / (1 - d))
      have hk2_gt : 1 / (1 - d) < ((k + 2 : ℕ) : ℝ) :=
        hk.trans_lt (by exact_mod_cast (by omega : k < k + 2))
      have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hd_le : d ≤ 1 - 1 / ((k + 2 : ℕ) : ℝ) := by
        have hinv : 1 / ((k + 2 : ℕ) : ℝ) < 1 - d :=
          (div_lt_iff₀ hk2_pos).mpr
            (((div_lt_iff₀ (by linarith)).mp hk2_gt).trans_eq (mul_comm _ _))
        linarith
      refine Or.inl (Set.mem_iUnion.mpr ⟨k, hx, ?_⟩)
      rw [← ENNReal.ofReal_toReal htop]
      exact ENNReal.ofReal_le_ofReal hd_le
  have hU_zero : ∀ k : ℕ, dimH (U k) = 0 := fun k ↦
    dimH_engelLowerGrowth_le_of_lt_one <| ENNReal.ofReal_lt_one.mpr <| by
      linarith [div_pos one_pos (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ))]
  have hE₁_zero : dimH E₁ ≤ 0 :=
    (dimH_engelLowerGrowth_Icc_le le_rfl le_rfl ENNReal.one_ne_top).trans_eq (by simp)
  calc
    dimH {x ∈ Set.Ioo (0 : ℝ) 1 | engelLowerGrowth x ≤ 1}
        ≤ dimH ((⋃ k : ℕ, U k) ∪ E₁) := dimH_mono hsub
    _ = max (dimH (⋃ k : ℕ, U k)) (dimH E₁) := dimH_union _ _
    _ ≤ 0 := by simp [dimH_iUnion, hU_zero, le_antisymm hE₁_zero zero_le]

private lemma dimH_engelLowerGrowth_Ioc_one_le_slice {a : ℝ} (ha : 1 < a) {k : ℕ}
    (hk_pos_nat : 1 ≤ k) (hk_gt : a - 1 < (k : ℝ)) :
    dimH {x ∈ Set.Ioo (0 : ℝ) 1 |
      1 < engelLowerGrowth x ∧ engelLowerGrowth x ≤ ENNReal.ofReal a} ≤
      ENNReal.ofReal ((a - 1) / (1 + (((k : ℝ) - 1) / (k : ℝ)) * (a - 1))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set γ : ℝ := (a - 1) / (k : ℝ)
  have hγ0 : 0 < γ := div_pos (by linarith) hk_pos
  have hγ1 : γ < 1 := (div_lt_one hk_pos).mpr hk_gt
  let E : Fin k → Set ℝ := fun j ↦
    {x ∈ Set.Ioo (0 : ℝ) 1 |
      ENNReal.ofReal (1 + γ * (j.1 : ℝ)) ≤ engelLowerGrowth x ∧
        engelLowerGrowth x ≤ ENNReal.ofReal (1 + γ * ((j.1 + 1 : ℕ) : ℝ))}
  have hcovE : {x ∈ Set.Ioo (0 : ℝ) 1 |
      1 < engelLowerGrowth x ∧ engelLowerGrowth x ≤ ENNReal.ofReal a} ⊆ ⋃ j : Fin k, E j := by
    intro x ⟨hx, h1x, hxα⟩
    have hx_top : engelLowerGrowth x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxα
    set d : ℝ := (engelLowerGrowth x).toReal
    have hd1 : 1 < d := by simpa using ENNReal.toReal_strict_mono hx_top h1x
    have hda : d ≤ a := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hxα).trans
      (ENNReal.toReal_ofReal (by linarith)).le
    have hd_ofReal : ENNReal.ofReal d = engelLowerGrowth x := ENNReal.ofReal_toReal hx_top
    set t : ℝ := (d - 1) / γ
    have ht_nonneg : 0 ≤ t := div_nonneg (by linarith) hγ0.le
    have ht_le_k : t ≤ (k : ℝ) := by
      dsimp [t, γ]; rw [div_div_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    let j₀ : ℕ := min (k - 1) ⌊t⌋₊
    have hj₀_lo : (j₀ : ℝ) ≤ t := by
      rcases le_or_gt ⌊t⌋₊ (k - 1) with hfl | hfl
      · rw [show j₀ = ⌊t⌋₊ from min_eq_right hfl]; exact Nat.floor_le ht_nonneg
      · rw [show j₀ = k - 1 from min_eq_left hfl.le]
        have hk_le_t : (k : ℝ) ≤ t := (Nat.le_floor_iff ht_nonneg).mp (by omega : k ≤ ⌊t⌋₊)
        exact (by exact_mod_cast Nat.sub_le k 1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ)).trans hk_le_t
    have hj₀_hi : t ≤ ((j₀ + 1 : ℕ) : ℝ) := by
      rcases le_or_gt ⌊t⌋₊ (k - 1) with hfl | hfl
      · rw [show j₀ = ⌊t⌋₊ from min_eq_right hfl]; push_cast; exact (Nat.lt_floor_add_one t).le
      · rwa [show j₀ = k - 1 from min_eq_left hfl.le, Nat.sub_add_cancel hk_pos_nat]
    have hgt : γ * t = d - 1 := mul_div_cancel₀ _ hγ0.ne'
    refine Set.mem_iUnion.mpr ⟨⟨j₀, (min_le_left _ _).trans_lt (by omega)⟩, hx, ?_, ?_⟩ <;>
      rw [← hd_ofReal] <;> refine ENNReal.ofReal_le_ofReal ?_
    · linarith [mul_le_mul_of_nonneg_left hj₀_lo hγ0.le]
    · linarith [mul_le_mul_of_nonneg_left hj₀_hi hγ0.le]
  refine (dimH_mono hcovE).trans ((dimH_iUnion E).trans_le (iSup_le fun j ↦ ?_))
  have hp_j : 1 ≤ 1 + γ * (j.1 : ℝ) := by linarith [mul_nonneg hγ0.le (Nat.cast_nonneg j.1)]
  have hpq_j : 1 + γ * (j.1 : ℝ) ≤ 1 + γ * ((j.1 + 1 : ℕ) : ℝ) := by
    gcongr; exact_mod_cast Nat.le_succ j.1
  refine (dimH_engelLowerGrowth_Icc_le_ofReal hp_j hpq_j).trans (ENNReal.ofReal_le_ofReal ?_)
  set u : ℝ := ((j.1 + 1 : ℕ) : ℝ)
  have hu_ge1 : 1 ≤ u := by dsimp [u]; exact_mod_cast Nat.le_add_left 1 j.1
  have hu_lek : u ≤ (k : ℝ) := by dsimp [u]; exact_mod_cast Nat.succ_le_of_lt j.2
  have hk1_nonneg : 0 ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos_nat
    linarith
  have hden1_pos : 0 < 1 + γ * (u - 1) := by linarith [mul_nonneg hγ0.le (by linarith : 0 ≤ u - 1)]
  have hden2_pos : 0 < 1 + γ * ((k : ℝ) - 1) := by linarith [mul_nonneg hγ0.le hk1_nonneg]
  have hk_rhs : (γ * (k : ℝ)) / (1 + γ * ((k : ℝ) - 1)) =
      (a - 1) / (1 + (((k : ℝ) - 1) / (k : ℝ)) * (a - 1)) := by
    dsimp [γ]; rw [div_mul_cancel₀ _ hk_pos.ne']; congr 1; ring
  rw [show 1 + γ * u - 1 = γ * u by ring,
    show 1 + γ * (j.1 : ℝ) = 1 + γ * (u - 1) by dsimp [u]; push_cast; ring,
    ← hk_rhs, div_le_div_iff₀ hden1_pos hden2_pos]
  have hdiff_id : γ * (k : ℝ) * (1 + γ * (u - 1)) - γ * u * (1 + γ * ((k : ℝ) - 1)) =
      γ * (1 - γ) * ((k : ℝ) - u) := by ring
  have hprod_nonneg : 0 ≤ γ * (1 - γ) * ((k : ℝ) - u) :=
    mul_nonneg (mul_nonneg hγ0.le (by linarith)) (by linarith)
  linarith

/-- For every $\alpha \in [0, \infty]$, the sublevel set $\{x \in (0, 1) : D(x) \le \alpha\}$ of
the lower polynomial Engel digit growth rate satisfies $\dim_{\mathrm{H}} \le 0$ for $\alpha < 1$,
$\dim_{\mathrm{H}} \le 1$ for $\alpha = \infty$, and $\dim_{\mathrm{H}} \le (\alpha - 1) / \alpha$
for $1 \le \alpha < \infty$. -/
theorem dimH_engelLowerGrowth_le_upper (α : ℝ≥0∞) :
    dimH {x ∈ Set.Ioo (0 : ℝ) 1 | engelLowerGrowth x ≤ α} ≤
      (if α < 1 then 0 else if α = ⊤ then 1 else (α - 1) / α) := by
  split_ifs with hα1 hα_top
  · exact (dimH_engelLowerGrowth_le_of_lt_one hα1).le
  · exact dimH_le_one_of_subset_Ioo fun _ hx ↦ hx.1
  · rcases eq_or_lt_of_le (not_lt.mp hα1) with rfl | h1_lt
    · simpa using dimH_engelLowerGrowth_le_one.le
    · set a : ℝ := α.toReal
      have ha_gt1 : 1 < a := by simpa using ENNReal.toReal_strict_mono hα_top h1_lt
      have ha_ofReal : ENNReal.ofReal a = α := ENNReal.ofReal_toReal hα_top
      rw [show (α - 1) / α = ENNReal.ofReal ((a - 1) / a) by
        rw [ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_sub a zero_le_one,
          ha_ofReal, ENNReal.ofReal_one]]
      let S_hi : Set ℝ :=
        {x ∈ Set.Ioo (0 : ℝ) 1 |
          1 < engelLowerGrowth x ∧ engelLowerGrowth x ≤ ENNReal.ofReal a}
      have hsplit : {x ∈ Set.Ioo (0 : ℝ) 1 | engelLowerGrowth x ≤ α} ⊆
          {x ∈ Set.Ioo (0 : ℝ) 1 | engelLowerGrowth x ≤ 1} ∪ S_hi := fun x ⟨hx, hxα⟩ ↦
        (le_or_gt (engelLowerGrowth x) 1).imp (fun h ↦ ⟨hx, h⟩)
          (fun h ↦ ⟨hx, h, ha_ofReal.symm ▸ hxα⟩)
      have hle_hi : dimH {x ∈ Set.Ioo (0 : ℝ) 1 | engelLowerGrowth x ≤ α} ≤ dimH S_hi :=
        (dimH_mono hsplit).trans_eq (by rw [dimH_union, dimH_engelLowerGrowth_le_one, zero_max])
      refine hle_hi.trans ?_
      let k₀ : ℕ := ⌊a - 1⌋₊ + 1
      have htend_k : Filter.Tendsto
          (fun m : ℕ ↦ ENNReal.ofReal
            ((a - 1) / (1 + ((((m + k₀ : ℕ) : ℝ) - 1) / ((m + k₀ : ℕ) : ℝ)) * (a - 1))))
          Filter.atTop (nhds (ENNReal.ofReal ((a - 1) / a))) := by
        have hinv : Filter.Tendsto (fun m : ℕ ↦ 1 / ((m + k₀ : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat k₀))).congr
            fun m ↦ (one_div _).symm
        have hrat : Filter.Tendsto
            (fun m : ℕ ↦ (((m + k₀ : ℕ) : ℝ) - 1) / ((m + k₀ : ℕ) : ℝ))
            Filter.atTop (nhds 1) := by
          have hsub : Filter.Tendsto
              (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m + k₀ : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
            simpa using tendsto_const_nhds.sub hinv
          refine hsub.congr fun m ↦ ?_
          have hpos : ((m + k₀ : ℕ) : ℝ) ≠ 0 := by
            have : 1 ≤ k₀ := Nat.le_add_left 1 _
            exact_mod_cast (by omega : m + k₀ ≠ 0)
          field_simp [hpos]
        have hden : Filter.Tendsto
            (fun m : ℕ ↦ 1 + ((((m + k₀ : ℕ) : ℝ) - 1) / ((m + k₀ : ℕ) : ℝ)) * (a - 1))
            Filter.atTop (nhds a) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hrat.mul_const (a - 1))
        exact (ENNReal.continuous_ofReal.tendsto _).comp
          (tendsto_const_nhds.div hden (by linarith))
      refine le_of_tendsto_of_tendsto tendsto_const_nhds htend_k
        (Filter.Eventually.of_forall fun m ↦ ?_)
      have hk_pos_nat : 1 ≤ m + k₀ := (Nat.le_add_left 1 _).trans (Nat.le_add_left k₀ m)
      have hk_gt : a - 1 < ((m + k₀ : ℕ) : ℝ) :=
        (Nat.lt_floor_add_one (a - 1)).trans_le (by exact_mod_cast Nat.le_add_left k₀ m)
      exact dimH_engelLowerGrowth_Ioc_one_le_slice ha_gt1 hk_pos_nat hk_gt

/-! ### 5. Lebesgue measure and sublevel set consequences -/

/-- The set $\{x \in (0, 1) : \lambda(x) \ne 0\}$ of points with positive Engel convergence
exponent has Lebesgue measure $0$. -/
theorem volume_engelConvExp_ne_zero :
    MeasureTheory.volume {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x ≠ 0} = 0 := by
  let S : ℕ → Set ℝ := fun k ↦
    {x ∈ Set.Ioo (0 : ℝ) 1 | engelLowerGrowth x ≤ ((k + 2 : ℕ) : ℝ≥0∞)}
  have hsub : {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x ≠ 0} ⊆ ⋃ k : ℕ, S k := by
    intro x ⟨hx, hne⟩
    have hirr : Irrational x := by
      by_contra hrat
      exact hne (engelConvExp_of_not_irrational hx hrat)
    rw [engelConvExp_eq_inv_engelLowerGrowth_of_irrational hx hirr] at hne
    have hne_top : engelLowerGrowth x ≠ ⊤ := fun htop ↦ by simp [htop] at hne
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hne_top
    exact Set.mem_iUnion.mpr ⟨k, hx, hk.le.trans (by exact_mod_cast (by omega : k ≤ k + 2))⟩
  refine MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_iUnion_null fun k ↦ ?_)
  rw [← MeasureTheory.hausdorffMeasure_real]
  change μH[((1 : ℝ≥0) : ℝ)] (S k) = 0
  refine hausdorffMeasure_of_dimH_lt ?_
  have hupper := dimH_engelLowerGrowth_le_upper ((k + 2 : ℕ) : ℝ≥0∞)
  have hnot_lt : ¬ (((k + 2 : ℕ) : ℝ≥0∞) < 1) :=
    not_lt.mpr (by exact_mod_cast (by omega : 1 ≤ k + 2))
  have hne_top : ((k + 2 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (k + 2)
  simp only [hnot_lt, hne_top, ↓reduceIte] at hupper
  refine hupper.trans_lt ?_
  rw [ENNReal.coe_one, ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inl hne_top), one_mul,
    show ((k + 2 : ℕ) : ℝ≥0∞) - 1 = ((k + 1 : ℕ) : ℝ≥0∞) by
      rw [show k + 2 = (k + 1) + 1 by omega, Nat.cast_succ,
        ENNReal.add_sub_cancel_right ENNReal.one_ne_top]]
  exact_mod_cast (by omega : k + 1 < k + 2)

/-- For Lebesgue almost every $x \in (0, 1)$, the Engel convergence exponent satisfies
`engelConvExp x = 0`. -/
theorem ae_engelConvExp_eq_zero :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)), engelConvExp x = 0 := by
  rw [MeasureTheory.ae_iff, MeasureTheory.Measure.restrict_apply' measurableSet_Ioo]
  have heq : {x : ℝ | ¬ engelConvExp x = 0} ∩ Set.Ioo (0 : ℝ) 1 =
      {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x ≠ 0} := by ext x; simp [and_comm]
  rw [heq]
  exact volume_engelConvExp_ne_zero

/-- The zero level set $\{x \in (0, 1) : \lambda(x) = 0\}$ has full Lebesgue measure $1$. -/
theorem volume_engelLevelSet_zero :
    MeasureTheory.volume {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x = 0} = 1 := by
  have hsub : {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x = 0} ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hx ↦ hx.1
  refine le_antisymm ((MeasureTheory.measure_mono hsub).trans_eq (by simp [Real.volume_Ioo])) ?_
  have hcov : Set.Ioo (0 : ℝ) 1 ⊆
      {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x = 0} ∪
        {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x ≠ 0} := fun x hx ↦
    (em (engelConvExp x = 0)).imp (fun h0 ↦ ⟨hx, h0⟩) (fun h0 ↦ ⟨hx, h0⟩)
  calc
    (1 : ℝ≥0∞) = MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) := by simp [Real.volume_Ioo]
    _ ≤ MeasureTheory.volume
          ({x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x = 0} ∪
            {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x ≠ 0}) :=
          MeasureTheory.measure_mono hcov
    _ ≤ MeasureTheory.volume {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x = 0} +
          MeasureTheory.volume {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x ≠ 0} :=
          MeasureTheory.measure_union_le _ _
    _ = MeasureTheory.volume {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x = 0} := by
          rw [volume_engelConvExp_ne_zero, add_zero]

/-- For every $\alpha > 0$, the level set $\{x \in (0, 1) : \lambda(x) = \alpha\}$ has Lebesgue
measure $0$. -/
theorem volume_engelLevelSet_of_pos {α : ℝ≥0∞} (hα : 0 < α) :
    MeasureTheory.volume {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x = α} = 0 := by
  refine MeasureTheory.measure_mono_null ?_ volume_engelConvExp_ne_zero
  exact fun _ hx ↦ ⟨hx.1, hx.2 ▸ hα.ne'⟩

/-- For every $\alpha \in [0, \infty]$, the sublevel set
$\{x \in (0, 1) : \lambda(x) \le \alpha\}$ has full Lebesgue measure $1$. -/
theorem volume_engelSublevelSet (α : ℝ≥0∞) :
    MeasureTheory.volume {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x ≤ α} = 1 := by
  have hsub : {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x ≤ α} ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hx ↦ hx.1
  refine le_antisymm ((MeasureTheory.measure_mono hsub).trans_eq (by simp [Real.volume_Ioo])) ?_
  exact volume_engelLevelSet_zero.symm.trans_le
    (MeasureTheory.measure_mono fun _ hx ↦ ⟨hx.1, hx.2 ▸ zero_le⟩)

/-- For every $\alpha \in [0, \infty]$, the sublevel set
$\{x \in (0, 1) : \lambda(x) \le \alpha\}$ has Hausdorff dimension $1$. -/
theorem dimH_engelSublevelSet (α : ℝ≥0∞) :
    dimH {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x ≤ α} = 1 := by
  refine le_antisymm (dimH_le_one_of_subset_Ioo fun _ hx ↦ hx.1) ?_
  have hne : μH[((1 : ℝ≥0) : ℝ)] {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x ≤ α} ≠ 0 := by
    rw [NNReal.coe_one, MeasureTheory.hausdorffMeasure_real, volume_engelSublevelSet α]
    exact one_ne_zero
  simpa using le_dimH_of_hausdorffMeasure_ne_zero hne

/-- For every $\alpha \in [0, \infty]$, the sublevel set
$\{x \in (0, 1) : \lambda(x) \le \alpha\}$ has packing dimension $1$. -/
theorem packingDim_engelSublevelSet (α : ℝ≥0∞) :
    Metric.packingDim {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x ≤ α} = 1 := by
  have hsub : {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x ≤ α} ⊆ Set.Icc (0 : ℝ) 1 :=
    fun _ hx ↦ Set.Ioo_subset_Icc_self hx.1
  refine le_antisymm ((Metric.packingDim_mono hsub).trans_eq Metric.packingDim_Icc_zero_one)
    ((dimH_engelSublevelSet α).symm.trans_le (Metric.dimH_le_packingDim _))

/-- For every $\alpha \in [0, \infty]$, both the lower and upper box-counting dimensions of the
sublevel set $\{x \in (0, 1) : \lambda(x) \le \alpha\}$ equal $1$. -/
theorem boxDim_engelSublevelSet (α : ℝ≥0∞) :
    Metric.lowerBoxDim {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x ≤ α} = 1 ∧
      Metric.upperBoxDim {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x ≤ α} = 1 := by
  set E : Set ℝ := {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x ≤ α}
  have hlo : 1 ≤ Metric.lowerBoxDim E :=
    (dimH_engelSublevelSet α).symm.trans_le (Metric.dimH_le_lowerBoxDim E)
  have hmid : Metric.lowerBoxDim E ≤ Metric.upperBoxDim E := Metric.lowerBoxDim_le_upperBoxDim E
  have hsub : E ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦ Set.Ioo_subset_Icc_self hx.1
  have hhi : Metric.upperBoxDim E ≤ 1 :=
    (Metric.upperBoxDim_mono hsub).trans_eq Metric.upperBoxDim_Icc_zero_one
  exact ⟨le_antisymm (hmid.trans hhi) hlo, le_antisymm hhi (hlo.trans hmid)⟩

end Papers.arxiv_2104_13006

end
