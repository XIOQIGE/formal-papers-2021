module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lei Shang and Min Wu,
"On the exponent of convergence of Engel series", arXiv:2104.13006 (v1),
https://arxiv.org/abs/2104.13006. Original paper copyright (c) 2021 Lei Shang and Min Wu,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2104_13006.Cylinders

import PaperLib.MeasureTheory.Geometric.CantorGap

/-!
# Hausdorff Dimension of Engel Digit Window Sets

This module formalizes under standard Lean axioms the Hausdorff dimension formula for Engel digit
window sets stated in Section 2 of Lei Shang and Min Wu, *On the exponent of convergence of Engel
series* (`arXiv:2104.13006v1`): for a non-decreasing real sequence $\{t_n\}_{n \ge 1}$ with
$t_1 \ge 2$ and $t_n \to \infty$, the window set
$\mathbb{E}(\{t_n\}) = \{x \in (0, 1) : \forall n \ge 1,\; n\,t_n < d_n(x) \le (n + 1)\,t_n\}$
satisfies $\dim_{\mathrm{H}} \mathbb{E}(\{t_n\}) = (1 + \eta)^{-1}$, where
$\eta = \limsup_{n \to \infty} (\log (n + 1)! + \log t_{n + 1}) / \log (t_1 \cdots t_n)$.

## Main declarations (in `Papers.arxiv_2104_13006`)

- `engelWindowSet`, `engelWindowSet_def`, `mem_engelWindowSet_iff`,
  `engelWindowSet_subset_Ioo`, `irrational_of_mem_engelWindowSet`.
- `engelWindowEta`, `engelWindowEta_def`, `engelWindowEta_eq_limsup_sum_log`.
- `dimH_engelWindowSet`.

## Source correspondence

- `main.tex` (`arXiv:2104.13006v1`), Section 2, Lemma 2.6
  (`[SW2, Lemma 2.6]`, lines 255–268): `engelWindowSet`, `engelWindowEta`,
  `dimH_engelWindowSet`.
-/

@[expose] public section

open Real
open scoped NNReal ENNReal MeasureTheory Topology

namespace Papers.arxiv_2104_13006

/-! ### 1. Engel digit window set and growth-rate parameter -/

/-- The Engel digit window set
`𝔼({t_n}) = {x ∈ (0, 1) : ∀ n ≥ 1, n t_n < d_n(x) ≤ (n + 1) t_n}`
associated with a real sequence `t : ℕ → ℝ`. -/
def engelWindowSet (t : ℕ → ℝ) : Set ℝ :=
  {x ∈ Set.Ioo (0 : ℝ) 1 |
    ∀ n : ℕ, n ≥ 1 → (n : ℝ) * t n < (engelDigit n x : ℝ) ∧
      (engelDigit n x : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * t n}

/-- Definitional unfolding of `Real.engelWindowSet`. -/
theorem engelWindowSet_def (t : ℕ → ℝ) :
    engelWindowSet t =
      {x ∈ Set.Ioo (0 : ℝ) 1 |
        ∀ n : ℕ, n ≥ 1 → (n : ℝ) * t n < (engelDigit n x : ℝ) ∧
          (engelDigit n x : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * t n} := rfl

/-- Membership characterization for `Real.engelWindowSet`. -/
@[simp, grind =]
theorem mem_engelWindowSet_iff {t : ℕ → ℝ} {x : ℝ} :
    x ∈ engelWindowSet t ↔
      x ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ n : ℕ, n ≥ 1 → (n : ℝ) * t n < (engelDigit n x : ℝ) ∧
          (engelDigit n x : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * t n := Iff.rfl

/-- Every Engel digit window set is contained in the open unit interval `(0, 1)`. -/
theorem engelWindowSet_subset_Ioo (t : ℕ → ℝ) : engelWindowSet t ⊆ Set.Ioo (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1

/-- When `0 < t n` for all `n ≥ 1`, every point in `Real.engelWindowSet t` is irrational. -/
theorem irrational_of_mem_engelWindowSet {t : ℕ → ℝ} (ht : ∀ n ≥ 1, 0 < t n) {x : ℝ}
    (hx : x ∈ engelWindowSet t) : Irrational x := by
  rw [irrational_iff_forall_two_le_engelDigit hx.1]
  intro n hn
  have hpos : (0 : ℝ) < (engelDigit n x : ℝ) :=
    (mul_pos (by exact_mod_cast hn) (ht n hn)).trans (hx.2 n hn).1
  exact (two_le_engelDigit_iff hn).mpr ((one_le_engelDigit_iff hn).mp (by exact_mod_cast hpos))

/-- The growth-rate parameter
`η = limsup_{n → ∞} (log (n + 1)! + log t_{n + 1}) / log (t_1 ⋯ t_n)` in `ℝ≥0∞`
associated with `t : ℕ → ℝ`. -/
noncomputable def engelWindowEta (t : ℕ → ℝ) : ℝ≥0∞ :=
  Filter.limsup
    (fun n : ℕ ↦ ENNReal.ofReal
      ((Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1))) /
        Real.log (∏ k ∈ Finset.Icc 1 n, t k)))
    Filter.atTop

/-- Definitional unfolding of `Real.engelWindowEta`. -/
theorem engelWindowEta_def (t : ℕ → ℝ) :
    engelWindowEta t =
      Filter.limsup
        (fun n : ℕ ↦ ENNReal.ofReal
          ((Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1))) /
            Real.log (∏ k ∈ Finset.Icc 1 n, t k)))
        Filter.atTop := rfl

/-- Sum-of-logarithms representation of `Real.engelWindowEta` when `0 < t k` for all `k ≥ 1`. -/
theorem engelWindowEta_eq_limsup_sum_log {t : ℕ → ℝ} (ht : ∀ k ≥ 1, 0 < t k) :
    engelWindowEta t =
      Filter.limsup
        (fun n : ℕ ↦ ENNReal.ofReal
          ((Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1))) /
            ∑ k ∈ Finset.Icc 1 n, Real.log (t k)))
        Filter.atTop := by
  rw [engelWindowEta_def]; congr 1; ext n
  rw [Real.log_prod fun k hk ↦ (ht k (Finset.mem_Icc.mp hk).1).ne']

/-! ### 2. Integer window endpoints and Cesàro log-sum growth -/

private noncomputable def windowLo (t : ℕ → ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) * t n⌋₊ + 1
private noncomputable def windowHi (t : ℕ → ℝ) (n : ℕ) : ℕ := ⌊((n + 1 : ℕ) : ℝ) * t n⌋₊

private lemma mem_Icc_windowLo_windowHi_iff {t : ℕ → ℝ} {n d : ℕ} (htn : 0 ≤ t n) :
    ((n : ℝ) * t n < (d : ℝ) ∧ (d : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * t n) ↔
      windowLo t n ≤ d ∧ d ≤ windowHi t n := by
  rw [← Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) htn),
    ← Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg _) htn)]
  dsimp [windowLo, windowHi]; omega

private lemma windowLo_gt_mul (t : ℕ → ℝ) (n : ℕ) : (n : ℝ) * t n < (windowLo t n : ℝ) := by
  simpa [windowLo] using Nat.lt_floor_add_one ((n : ℝ) * t n)

private lemma windowLo_sub_one_le {t : ℕ → ℝ} {n : ℕ} (htn : 0 ≤ t n) :
    (windowLo t n : ℝ) - 1 ≤ (n : ℝ) * t n := by
  simpa [windowLo] using Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) htn)

private lemma three_le_windowLo {t : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (htn : 2 ≤ t n) :
    3 ≤ windowLo t n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfl : 2 ≤ ⌊(n : ℝ) * t n⌋₊ := Nat.le_floor (by nlinarith : (2 : ℝ) ≤ (n : ℝ) * t n)
  dsimp [windowLo]; omega

private lemma half_mul_le_windowLo_sub_one {t : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (htn : 2 ≤ t n) :
    ((n : ℝ) * t n) / 2 ≤ (windowLo t n : ℝ) - 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt := Nat.lt_floor_add_one ((n : ℝ) * t n)
  have heq : (windowLo t n : ℝ) - 1 = (⌊(n : ℝ) * t n⌋₊ : ℝ) := by simp [windowLo]
  nlinarith

private lemma windowLo_lt_windowHi {t : ℕ → ℝ} {n : ℕ} (htn : 2 ≤ t n) :
    windowLo t n < windowHi t n := by
  have hle := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (by linarith : 0 ≤ t n))
  have hfl : ((⌊(n : ℝ) * t n⌋₊ + 2 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * t n := by push_cast; linarith
  have hnat : ⌊(n : ℝ) * t n⌋₊ + 2 ≤ windowHi t n := Nat.le_floor hfl
  dsimp [windowLo]; omega

private lemma prod_fin_succ_eq_prod_Icc {α : Type*} [CommMonoid α] (f : ℕ → α) (n : ℕ) :
    (∏ i : Fin n, f (i.1 + 1)) = ∏ j ∈ Finset.Icc 1 n, f j := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Finset.prod_Icc_succ_top (Nat.le_add_left 1 m) f, ← ih]; rfl

private lemma prod_Icc_cast_eq_factorial (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 n, (j : ℝ)) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 m) (fun j ↦ (j : ℝ)), ih, Nat.factorial_succ]
    push_cast; ring

private lemma sum_Icc_add_range_shift (f : ℕ → ℝ) (N k : ℕ) :
    (∑ j ∈ Finset.Icc 1 N, f j) + (∑ r ∈ Finset.range k, f (N + r + 1)) =
      ∑ j ∈ Finset.Icc 1 (N + k), f j := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, show N + (m + 1) = N + m + 1 by omega,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ N + m + 1) f]

section WindowSeqHelpers

variable {t : ℕ → ℝ} (ht_two : 2 ≤ t 1) (ht_mono : ∀ ⦃m k : ℕ⦄, 1 ≤ m → m ≤ k → t m ≤ t k)

include ht_two ht_mono in
private lemma two_le_seq {n : ℕ} (hn : 1 ≤ n) : 2 ≤ t n := ht_two.trans (ht_mono le_rfl hn)

include ht_two ht_mono in
private lemma prod_Icc_seq_pos (n : ℕ) : 0 < ∏ k ∈ Finset.Icc 1 n, t k :=
  Finset.prod_pos fun k hk ↦ by linarith [two_le_seq ht_two ht_mono (Finset.mem_Icc.mp hk).1]

include ht_two ht_mono in
private lemma windowHi_lt_windowLo_of_lt {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    windowHi t a < windowLo t b := by
  have hta : 0 ≤ t a := by linarith [two_le_seq ht_two ht_mono ha]
  have htb : 0 ≤ t b := by linarith [two_le_seq ht_two ht_mono (ha.trans hab.le)]
  have hab1 : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hle : (windowHi t a : ℝ) ≤ (b : ℝ) * t b :=
    (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hta)).trans
      (mul_le_mul hab1 (ht_mono ha hab.le) hta (Nat.cast_nonneg b))
  exact_mod_cast hle.trans_lt (windowLo_gt_mul t b)

include ht_two ht_mono in
private lemma two_pow_le_prod_Icc_seq (n : ℕ) : (2 : ℝ) ^ n ≤ ∏ k ∈ Finset.Icc 1 n, t k := by
  calc (2 : ℝ) ^ n = ∏ _k ∈ Finset.Icc 1 n, (2 : ℝ) := by simp [Nat.card_Icc]
    _ ≤ ∏ k ∈ Finset.Icc 1 n, t k := by
      gcongr with k hk; exact two_le_seq ht_two ht_mono (Finset.mem_Icc.mp hk).1

include ht_two ht_mono in
private lemma mul_log_two_le_log_prod_Icc (n : ℕ) :
    (n : ℝ) * Real.log 2 ≤ Real.log (∏ k ∈ Finset.Icc 1 n, t k) := by
  simpa [Real.log_pow] using
    Real.log_le_log (by positivity) (two_pow_le_prod_Icc_seq ht_two ht_mono n)

include ht_two ht_mono in
private lemma log_prod_Icc_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Real.log (∏ k ∈ Finset.Icc 1 n, t k) :=
  (mul_pos (by exact_mod_cast hn) (Real.log_pos one_lt_two)).trans_le
    (mul_log_two_le_log_prod_Icc ht_two ht_mono n)

include ht_two ht_mono in
private lemma tendsto_linear_div_log_prod_zero
    (ht_tend : Filter.Tendsto t Filter.atTop Filter.atTop) (a b : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (a + (n : ℝ) * b) / Real.log (∏ k ∈ Finset.Icc 1 n, t k))
      Filter.atTop (nhds 0) := by
  have hnat : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (∏ k ∈ Finset.Icc 1 n, t k))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      ((Real.tendsto_log_atTop.comp ht_tend).eventually_ge_atTop (4 / ε))
    set N := max 1 N₁
    filter_upwards [Filter.eventually_ge_atTop (2 * N)] with n hn
    have hn1 : 1 ≤ n := by omega
    have hpos_S := log_prod_Icc_pos ht_two ht_mono hn1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg n) hpos_S.le),
      div_lt_iff₀ hpos_S, Real.log_prod fun k hk ↦ by
        linarith [two_le_seq ht_two ht_mono (Finset.mem_Icc.mp hk).1]]
    have hsum_ge : ((Finset.Icc N n).card : ℝ) * (4 / ε) ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (t k) :=
      (by simp : ((Finset.Icc N n).card : ℝ) * (4 / ε) = ∑ _k ∈ Finset.Icc N n, (4 / ε)).le.trans
        ((Finset.sum_le_sum fun k hk ↦
            hN₁ k ((le_max_right 1 N₁).trans (Finset.mem_Icc.mp hk).1)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (le_max_left 1 N₁) le_rfl)
            fun k hk _ ↦ Real.log_nonneg
              (by linarith [two_le_seq ht_two ht_mono (Finset.mem_Icc.mp hk).1])))
    have hcard : (n : ℝ) ≤ 2 * ((Finset.Icc N n).card : ℝ) := by
      exact_mod_cast (by rw [Nat.card_Icc]; omega : n ≤ 2 * (Finset.Icc N n).card)
    have hmul := mul_le_mul_of_nonneg_left hsum_ge hε.le
    have hsimp : ε * (((Finset.Icc N n).card : ℝ) * (4 / ε)) =
        4 * ((Finset.Icc N n).card : ℝ) := by field_simp
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hone : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log (∏ k ∈ Finset.Icc 1 n, t k))
      Filter.atTop (nhds 0) :=
    squeeze_zero'
      (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          exact div_nonneg zero_le_one (log_prod_Icc_pos ht_two ht_mono hn).le)
      (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          exact div_le_div_of_nonneg_right (by exact_mod_cast hn)
            (log_prod_Icc_pos ht_two ht_mono hn).le) hnat
  exact (by simpa using (hone.const_mul a).add (hnat.mul_const b) :
    Filter.Tendsto (fun n : ℕ ↦ a * ((1 : ℝ) / Real.log (∏ k ∈ Finset.Icc 1 n, t k)) +
      ((n : ℝ) / Real.log (∏ k ∈ Finset.Icc 1 n, t k)) * b) Filter.atTop (nhds 0)).congr
    fun _ ↦ by ring

/-! ### 3. Hausdorff dimension upper bound -/

private noncomputable def windowTuples (t : ℕ → ℝ) (n : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i : Fin n ↦ Finset.Icc (windowLo t (i.1 + 1)) (windowHi t (i.1 + 1))

private noncomputable def windowCoverInterval (t : ℕ → ℝ) (n : ℕ) (σ : Fin n → ℕ) : Set ℝ :=
  Set.Ioo (engelCylinderLeft n σ)
    (engelCylinderLeft n σ + ((∏ i : Fin n, (σ i : ℝ)) * ((windowLo t (n + 1) : ℝ) - 1))⁻¹)

private noncomputable def windowCoverDiam (t : ℕ → ℝ) (n : ℕ) : ℝ :=
  2 / (((n + 1).factorial : ℝ) * (∏ k ∈ Finset.Icc 1 n, t k) * t (n + 1))

include ht_two ht_mono in
private lemma engelWindowSet_subset_biUnion_windowCoverInterval {n : ℕ} :
    engelWindowSet t ⊆ ⋃ σ ∈ windowTuples t n, windowCoverInterval t n σ := by
  intro x hx
  let σ : Fin n → ℕ := fun i ↦ engelDigit (i.1 + 1) x
  have hwin : ∀ m ≥ 1, windowLo t m ≤ engelDigit m x ∧ engelDigit m x ≤ windowHi t m := fun m hm ↦
    (mem_Icc_windowLo_windowHi_iff (by linarith [two_le_seq ht_two ht_mono hm])).mp (hx.2 m hm)
  have hσ_mem : σ ∈ windowTuples t n :=
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (hwin (i.1 + 1) (Nat.le_add_left 1 i.1))
  have hσ2 : ∀ i : Fin n, 2 ≤ σ i := fun i ↦
    (by decide : 2 ≤ 3).trans ((three_le_windowLo (Nat.le_add_left 1 i.1)
      (two_le_seq ht_two ht_mono (Nat.le_add_left 1 i.1))).trans
        (hwin (i.1 + 1) (Nat.le_add_left 1 i.1)).1)
  have hmono : Monotone σ := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact ((hwin (i.1 + 1) (Nat.le_add_left 1 i.1)).2.trans
        (windowHi_lt_windowLo_of_lt ht_two ht_mono (Nat.le_add_left 1 i.1)
          (Nat.add_lt_add_right hlt 1)).le).trans (hwin (j.1 + 1) (Nat.le_add_left 1 j.1)).1
  have hσM : ∀ i : Fin n, σ i ≤ windowLo t (n + 1) := fun i ↦
    (hwin (i.1 + 1) (Nat.le_add_left 1 i.1)).2.trans
      (windowHi_lt_windowLo_of_lt ht_two ht_mono (Nat.le_add_left 1 i.1)
        (Nat.add_lt_add_right i.2 1)).le
  have hM2 : 2 ≤ windowLo t (n + 1) := (by decide : 2 ≤ 3).trans
    (three_le_windowLo (Nat.le_add_left 1 n) (two_le_seq ht_two ht_mono (Nat.le_add_left 1 n)))
  refine Set.mem_biUnion hσ_mem ?_
  rw [windowCoverInterval, ← biUnion_engelCylinder_snoc hσ2 hmono hM2 hσM]
  let τ : Fin (n + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) σ (engelDigit (n + 1) x)
  refine Set.mem_iUnion₂.mpr ⟨engelDigit (n + 1) x, (hwin (n + 1) (Nat.le_add_left 1 n)).1, ?_⟩
  have h1 : ∀ j : Fin (n + 1), 1 ≤ τ j := fun j ↦
    Fin.lastCases (by
      simp only [τ, Fin.snoc_last]
      exact (by decide : 1 ≤ 2).trans (hM2.trans (hwin (n + 1) (Nat.le_add_left 1 n)).1))
      (fun i ↦ by simp only [τ, Fin.snoc_castSucc]; exact (by decide : 1 ≤ 2).trans (hσ2 i)) j
  change x ∈ engelCylinder (n + 1) τ
  exact (mem_engelCylinder_iff_of_one_le h1).mpr
    ⟨hx.1, fun j ↦ Fin.lastCases (by simp [τ]) (fun i ↦ by simp [τ, σ]) j⟩

include ht_two ht_mono in
private lemma ediam_windowCoverInterval_le {n : ℕ} {σ : Fin n → ℕ} (hσ : σ ∈ windowTuples t n) :
    Metric.ediam (windowCoverInterval t n σ) ≤ ENNReal.ofReal (windowCoverDiam t n) := by
  rw [windowCoverInterval, Real.ediam_Ioo, add_sub_cancel_left]
  refine ENNReal.ofReal_le_ofReal ?_
  have hprod_ge : (n.factorial : ℝ) * (∏ k ∈ Finset.Icc 1 n, t k) ≤ ∏ i : Fin n, (σ i : ℝ) := by
    rw [← prod_Icc_cast_eq_factorial, ← prod_fin_succ_eq_prod_Icc (fun k ↦ (k : ℝ)),
      ← prod_fin_succ_eq_prod_Icc t, ← Finset.prod_mul_distrib]
    gcongr with i _
    · intro j _; have := two_le_seq ht_two ht_mono (Nat.le_add_left 1 j.1); positivity
    · exact (windowLo_gt_mul t (i.1 + 1)).le.trans
        (by exact_mod_cast (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hσ) i)).1)
  have hlast_ge := half_mul_le_windowLo_sub_one (Nat.le_add_left 1 n)
    (two_le_seq ht_two ht_mono (Nat.le_add_left 1 n))
  have htn1_two : 2 ≤ t (n + 1) := two_le_seq ht_two ht_mono (Nat.le_add_left 1 n)
  have hprod_pos := prod_Icc_seq_pos ht_two ht_mono n
  have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hmul_ge : (((n + 1).factorial : ℝ) * (∏ k ∈ Finset.Icc 1 n, t k) * t (n + 1)) / 2 ≤
      (∏ i : Fin n, (σ i : ℝ)) * ((windowLo t (n + 1) : ℝ) - 1) := by
    have hmul := mul_le_mul hprod_ge hlast_ge (by positivity)
      ((mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) hprod_pos).le.trans hprod_ge)
    rw [hfac]; linarith
  have heq : ((((n + 1).factorial : ℝ) * (∏ k ∈ Finset.Icc 1 n, t k) * t (n + 1)) / 2)⁻¹ =
      windowCoverDiam t n := by dsimp [windowCoverDiam]; field_simp
  exact heq ▸ inv_anti₀ (by positivity) hmul_ge

include ht_two ht_mono in
private lemma card_windowTuples_le (n : ℕ) :
    ((windowTuples t n).card : ℝ) ≤ (2 : ℝ) ^ n * ∏ k ∈ Finset.Icc 1 n, t k := by
  rw [windowTuples, Fintype.card_piFinset, Nat.cast_prod, ← prod_fin_succ_eq_prod_Icc t,
    show (2 : ℝ) ^ n * ∏ i : Fin n, t (i.1 + 1) = ∏ i : Fin n, (2 * t (i.1 + 1)) by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
  gcongr with i
  have hti := two_le_seq ht_two ht_mono (Nat.le_add_left 1 i.1)
  have hlt := windowLo_lt_windowHi hti
  have hhi : (windowHi t (i.1 + 1) : ℝ) ≤ ((i.1 + 1 + 1 : ℕ) : ℝ) * t (i.1 + 1) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have hlo := windowLo_gt_mul t (i.1 + 1)
  rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  push_cast at hlo hhi; linarith

include ht_two ht_mono in
private lemma windowCoverDiam_bounds (n : ℕ) :
    0 ≤ windowCoverDiam t n ∧ windowCoverDiam t n ≤ (1 / 2 : ℝ) ^ n := by
  dsimp [windowCoverDiam]
  have hpow := two_pow_le_prod_Icc_seq ht_two ht_mono n
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hfac : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
  have htn1 : (2 : ℝ) ≤ t (n + 1) := two_le_seq ht_two ht_mono (Nat.le_add_left 1 n)
  have h1 : (2 : ℝ) ^ n ≤ ((n + 1).factorial : ℝ) * ∏ k ∈ Finset.Icc 1 n, t k := by nlinarith
  have hden : 2 * (2 : ℝ) ^ n ≤
      ((n + 1).factorial : ℝ) * (∏ k ∈ Finset.Icc 1 n, t k) * t (n + 1) := by nlinarith
  refine ⟨div_nonneg zero_le_two (by linarith), (div_le_iff₀ (by linarith)).mpr ?_⟩
  calc (2 : ℝ) = ((1 / 2 : ℝ) ^ n) * (2 * (2 : ℝ) ^ n) := by rw [one_div, inv_pow]; field_simp
    _ ≤ ((1 / 2 : ℝ) ^ n) * (((n + 1).factorial : ℝ) * (∏ k ∈ Finset.Icc 1 n, t k) * t (n + 1)) :=
      mul_le_mul_of_nonneg_left hden (by positivity)

include ht_two ht_mono in
private lemma windowCover_sum_tendsto_zero (ht_tend : Filter.Tendsto t Filter.atTop Filter.atTop)
    {seq : ℕ → ℕ} (hseq_ge : ∀ k : ℕ, k + 1 ≤ seq k) {s η' : ℝ} (hs0 : 0 < s)
    (hη'_gt : (1 - s) / s < η')
    (hseq_eta : ∀ k : ℕ, η' < (Real.log ((seq k + 1).factorial : ℝ) + Real.log (t (seq k + 1))) /
      Real.log (∏ j ∈ Finset.Icc 1 (seq k), t j)) :
    Filter.Tendsto
      (fun k : ℕ ↦ ((windowTuples t (seq k)).card : ℝ) * (windowCoverDiam t (seq k)) ^ s)
      Filter.atTop (nhds 0) := by
  set c : ℝ := s * η' - (1 - s)
  have hc_pos : 0 < c := by have := (div_lt_iff₀ hs0).mp hη'_gt; linarith
  have hseq_atTop : Filter.Tendsto seq Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ (Nat.le_succ k).trans (hseq_ge k)) Filter.tendsto_id
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    (((tendsto_linear_div_log_prod_zero ht_two ht_mono ht_tend 0 (Real.log 2)).comp
      hseq_atTop).eventually (gt_mem_nhds (half_pos hc_pos)))
  set α : ℝ := (c / 2) * Real.log 2
  have hα_pos : 0 < α := mul_pos (half_pos hc_pos) (Real.log_pos one_lt_two)
  have hgeom : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ s * (Real.exp (-α)) ^ k)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hα_pos))).const_mul ((2 : ℝ) ^ s)
  refine squeeze_zero' (Filter.Eventually.of_forall fun k ↦ mul_nonneg (Nat.cast_nonneg _)
    (Real.rpow_nonneg (windowCoverDiam_bounds ht_two ht_mono _).1 _)) ?_ hgeom
  filter_upwards [Filter.eventually_ge_atTop K₀] with k hk
  set n := seq k
  have hP_pos := prod_Icc_seq_pos ht_two ht_mono n
  set S : ℝ := Real.log (∏ j ∈ Finset.Icc 1 n, t j)
  have hS_pos : 0 < S := log_prod_Icc_pos ht_two ht_mono ((Nat.le_add_left 1 k).trans (hseq_ge k))
  have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
  have htn1_pos : 0 < t (n + 1) := by linarith [two_le_seq ht_two ht_mono (Nat.le_add_left 1 n)]
  set L : ℝ := Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1))
  have hLS := mul_lt_mul_of_pos_left ((lt_div_iff₀ hS_pos).mp (hseq_eta k)) hs0
  have hcard_exp : ((windowTuples t n).card : ℝ) ≤ Real.exp ((n : ℝ) * Real.log 2 + S) := by
    refine (card_windowTuples_le ht_two ht_mono n).trans_eq ?_
    rw [Real.exp_add, Real.exp_log hP_pos, ← Real.rpow_natCast (2 : ℝ) n,
      Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2)]
  have hdiam_eq : (windowCoverDiam t n) ^ s = (2 : ℝ) ^ s * Real.exp (-s * (S + L)) := by
    have hden_exp : ((n + 1).factorial : ℝ) * (∏ j ∈ Finset.Icc 1 n, t j) * t (n + 1) =
        Real.exp (S + L) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hP_pos, Real.exp_log hfac_pos,
        Real.exp_log htn1_pos]; ring
    rw [windowCoverDiam, hden_exp, Real.div_rpow zero_le_two (Real.exp_nonneg _),
      div_eq_mul_inv, ← Real.exp_mul, ← Real.exp_neg]; congr 2; ring
  have hlog_le : (n : ℝ) * Real.log 2 < (c / 2) * S :=
    (div_lt_iff₀ hS_pos).mp (by simpa [Function.comp_def, S, n] using hK₀ k hk)
  have hS_ge : (k : ℝ) * Real.log 2 ≤ S :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ k).trans (hseq_ge k))
      (Real.log_nonneg one_le_two)).trans (mul_log_two_le_log_prod_Icc ht_two ht_mono n)
  have h2 := mul_le_mul_of_nonpos_right hS_ge (by linarith : -(c / 2) ≤ 0)
  have hexp_le : ((n : ℝ) * Real.log 2 + S) + (-s * (S + L)) ≤ -α * (k : ℝ) := by
    have : (1 - s) * S - s * (η' * S) = -c * S := by dsimp [c]; ring
    have : (k : ℝ) * Real.log 2 * -(c / 2) = -α * (k : ℝ) := by dsimp [α]; ring
    linarith
  rw [hdiam_eq, ← Real.exp_nat_mul, mul_comm (k : ℝ) (-α)]
  exact (mul_le_mul_of_nonneg_right hcard_exp (by positivity)).trans
    ((by rw [mul_left_comm, ← Real.exp_add] : _ = _).le.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)))

include ht_two ht_mono in
private lemma dimH_engelWindowSet_le_ofReal_of_lt
    (ht_tend : Filter.Tendsto t Filter.atTop Filter.atTop)
    {s η' : ℝ} (hs0 : 0 < s) (hη'_gt : (1 - s) / s < η')
    (hη'_lt : ENNReal.ofReal η' < engelWindowEta t) :
    dimH (engelWindowSet t) ≤ ENNReal.ofReal s := by
  rw [engelWindowEta_def] at hη'_lt
  have hfreq := Filter.frequently_atTop.mp
    (Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hη'_lt)
  let seq : ℕ → ℕ := fun k ↦ (hfreq (k + 1)).choose
  have hseq_ge : ∀ k : ℕ, k + 1 ≤ seq k := fun k ↦ (hfreq (k + 1)).choose_spec.1
  have hseq_eta : ∀ k : ℕ, η' < (Real.log ((seq k + 1).factorial : ℝ) + Real.log (t (seq k + 1))) /
      Real.log (∏ j ∈ Finset.Icc 1 (seq k), t j) := fun k ↦ by
    by_contra! hle; exact (hfreq (k + 1)).choose_spec.2.not_ge (ENNReal.ofReal_le_ofReal hle)
  let ι : ℕ → Type := fun k ↦ {σ : Fin (seq k) → ℕ // σ ∈ windowTuples t (seq k)}
  let cov : ∀ k : ℕ, ι k → Set ℝ := fun k i ↦ windowCoverInterval t (seq k) i.1
  have hr_zero : Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal (windowCoverDiam t (seq k)))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp <|
      squeeze_zero (fun k ↦ (windowCoverDiam_bounds ht_two ht_mono (seq k)).1)
        (fun k ↦ (windowCoverDiam_bounds ht_two ht_mono (seq k)).2.trans
          (pow_le_pow_of_le_one (by positivity) (by norm_num) ((Nat.le_succ k).trans (hseq_ge k))))
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
  have hmeas_le := MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum s (engelWindowSet t) _
    hr_zero cov (Filter.Eventually.of_forall fun k i ↦
      ediam_windowCoverInterval_le ht_two ht_mono i.2)
    (Filter.Eventually.of_forall fun k x hx ↦ by
      rcases Set.mem_iUnion₂.mp
        (engelWindowSet_subset_biUnion_windowCoverInterval ht_two ht_mono (n := seq k) hx) with
        ⟨σ, hσ, hxσ⟩
      exact Set.mem_iUnion.mpr ⟨⟨σ, hσ⟩, hxσ⟩)
  have htsum_le : ∀ k : ℕ, (∑' i : ι k, Metric.ediam (cov k i) ^ s) ≤
      ENNReal.ofReal (((windowTuples t (seq k)).card : ℝ) * (windowCoverDiam t (seq k)) ^ s) := by
    intro k; rw [tsum_fintype]
    refine (Finset.sum_le_sum fun i _ ↦
      (ENNReal.rpow_le_rpow (ediam_windowCoverInterval_le ht_two ht_mono i.2) hs0.le).trans_eq
        (ENNReal.ofReal_rpow_of_nonneg (windowCoverDiam_bounds ht_two ht_mono _).1
          hs0.le)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hennreal_zero : Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal
      (((windowTuples t (seq k)).card : ℝ) * (windowCoverDiam t (seq k)) ^ s))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp
      (windowCover_sum_tendsto_zero ht_two ht_mono ht_tend hseq_ge hs0 hη'_gt hseq_eta)
  have hH_zero : μH[s] (engelWindowSet t) = 0 :=
    le_antisymm (hmeas_le.trans ((Filter.liminf_le_liminf
      (Filter.Eventually.of_forall htsum_le)).trans_eq hennreal_zero.liminf_eq)) zero_le
  let snn : ℝ≥0 := ⟨s, hs0.le⟩
  have hsnn : (snn : ℝ≥0∞) = ENNReal.ofReal s := ENNReal.ofReal_coe_nnreal.symm
  rw [← hsnn]
  refine dimH_le_of_hausdorffMeasure_ne_top ?_
  rw [show (snn : ℝ) = s from rfl, hH_zero]; exact ENNReal.zero_ne_top

include ht_two ht_mono in
private lemma dimH_engelWindowSet_le (ht_tend : Filter.Tendsto t Filter.atTop Filter.atTop) :
    dimH (engelWindowSet t) ≤ (1 + engelWindowEta t)⁻¹ := by
  refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
  rcases le_or_gt 1 z with hz1 | hz1
  · refine le_trans ?_ hz1
    rw [← Real.dimH_segment (x := (0 : ℝ)) (y := 1) zero_ne_one, segment_eq_Icc zero_le_one]
    exact dimH_mono fun x hx ↦ Set.Ioo_subset_Icc_self (engelWindowSet_subset_Ioo t hx)
  · have hz_ne : z ≠ ⊤ := (hz1.trans ENNReal.one_lt_top).ne
    set s : ℝ := z.toReal
    have hs0 : 0 < s := ENNReal.toReal_pos (lt_of_le_of_lt zero_le hz).ne' hz_ne
    have hs1 : s < 1 := by
      rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hz1
    rw [← ENNReal.ofReal_toReal hz_ne]
    rcases eq_top_or_lt_top (engelWindowEta t) with htop | hlt_top
    · exact dimH_engelWindowSet_le_ofReal_of_lt ht_two ht_mono ht_tend hs0
        (lt_add_one ((1 - s) / s)) (htop ▸ ENNReal.ofReal_lt_top)
    · set e : ℝ := (engelWindowEta t).toReal
      have he0 : 0 ≤ e := ENNReal.toReal_nonneg
      have he_ofReal : ENNReal.ofReal e = engelWindowEta t := ENNReal.ofReal_toReal hlt_top.ne
      have hinv_eq : (1 + engelWindowEta t)⁻¹ = ENNReal.ofReal ((1 + e)⁻¹) := by
        rw [← he_ofReal, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one he0,
          ENNReal.ofReal_inv_of_pos (by linarith)]
      have hus : (1 + e)⁻¹ < s :=
        (ENNReal.ofReal_lt_ofReal_iff hs0).mp (hinv_eq ▸ ENNReal.ofReal_toReal hz_ne ▸ hz)
      have h1 := mul_lt_mul_of_pos_right hus (by linarith : (0 : ℝ) < 1 + e)
      rw [inv_mul_cancel₀ (by linarith)] at h1
      have hlt_e : (1 - s) / s < e := (div_lt_iff₀ hs0).mpr (by linarith)
      set η' : ℝ := ((1 - s) / s + e) / 2
      exact dimH_engelWindowSet_le_ofReal_of_lt (η' := η') ht_two ht_mono ht_tend hs0
        (by dsimp [η']; linarith) (he_ofReal ▸ (ENNReal.ofReal_lt_ofReal_iff
          ((div_pos (by linarith) hs0).trans hlt_e)).mpr (by dsimp [η']; linarith))

end WindowSeqHelpers

/-! ### 4. Hausdorff dimension lower bound and main theorem -/

private noncomputable def windowSubHi (t : ℕ → ℝ) (N₀ k : ℕ) : ℕ :=
  ⌊(((N₀ + k + 1 : ℕ) : ℝ) + 1 / 2) * t (N₀ + k + 1)⌋₊
private noncomputable def windowBranch (t : ℕ → ℝ) (N₀ k : ℕ) : ℕ :=
  windowSubHi t N₀ k - windowLo t (N₀ + k + 1) + 1

private noncomputable def windowTreeWord (t : ℕ → ℝ) (N₀ k : ℕ)
    (ω : ∀ j : ℕ, Fin (windowBranch t N₀ j)) (i : Fin (N₀ + k)) : ℕ :=
  if i.1 < N₀ then windowLo t (i.1 + 1)
  else windowLo t (N₀ + (i.1 - N₀) + 1) + (ω (i.1 - N₀)).1

private noncomputable def windowTreeLeft (t : ℕ → ℝ) (N₀ k : ℕ)
    (ω : ∀ j : ℕ, Fin (windowBranch t N₀ j)) : ℝ :=
  engelCylinderLeft (N₀ + k) (windowTreeWord t N₀ k ω) +
    ((∏ i : Fin (N₀ + k), (windowTreeWord t N₀ k ω i : ℝ)) * (windowSubHi t N₀ k : ℝ))⁻¹

private noncomputable def windowTreeRight (t : ℕ → ℝ) (N₀ k : ℕ)
    (ω : ∀ j : ℕ, Fin (windowBranch t N₀ j)) : ℝ :=
  engelCylinderLeft (N₀ + k) (windowTreeWord t N₀ k ω) +
    ((∏ i : Fin (N₀ + k), (windowTreeWord t N₀ k ω i : ℝ)) *
      ((windowLo t (N₀ + k + 1) : ℝ) - 1))⁻¹

private noncomputable def windowProdMax (t : ℕ → ℝ) (N₀ k : ℕ) : ℝ :=
  (∏ j ∈ Finset.range N₀, (windowLo t (j + 1) : ℝ)) *
    ∏ r ∈ Finset.range k, (windowSubHi t N₀ r : ℝ)

private noncomputable def windowGap (t : ℕ → ℝ) (N₀ k : ℕ) : ℝ :=
  (2 * ((N₀ + k + 2 : ℕ) : ℝ) * windowProdMax t N₀ k * (windowSubHi t N₀ k : ℝ) ^ 2)⁻¹

section LowerBoundHelpers

variable {t : ℕ → ℝ} {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (ht_two : 2 ≤ t 1)
  (ht_mono : ∀ ⦃m k : ℕ⦄, 1 ≤ m → m ≤ k → t m ≤ t k) (ht_six : ∀ n ≥ N₀ + 1, 6 ≤ t n)

include ht_six in
private lemma windowBranch_bounds (k : ℕ) :
    windowLo t (N₀ + k + 1) < windowSubHi t N₀ k ∧
      (1 / 3 : ℝ) * t (N₀ + k + 1) ≤ (windowBranch t N₀ k : ℝ) ∧
      2 ≤ windowBranch t N₀ k ∧ windowSubHi t N₀ k ≤ windowHi t (N₀ + k + 1) := by
  set n := N₀ + k + 1
  have htn6 : 6 ≤ t n := ht_six n (by omega)
  have hlo_le : (windowLo t n : ℝ) ≤ (n : ℝ) * t n + 1 := by
    linarith [windowLo_sub_one_le (t := t) (n := n) (by linarith)]
  have hfl := Nat.lt_floor_add_one (((n : ℝ) + 1 / 2) * t n)
  have hhi_gt : ((n : ℝ) + 1 / 2) * t n - 1 < (windowSubHi t N₀ k : ℝ) := by
    dsimp [windowSubHi, n]; linarith
  have hlt_nat : windowLo t n < windowSubHi t N₀ k := by
    exact_mod_cast (by linarith : (windowLo t n : ℝ) < (windowSubHi t N₀ k : ℝ))
  have hcast : (windowBranch t N₀ k : ℝ) = (windowSubHi t N₀ k : ℝ) - (windowLo t n : ℝ) + 1 := by
    dsimp [windowBranch, n]; rw [Nat.cast_add, Nat.cast_sub hlt_nat.le, Nat.cast_one]
  refine ⟨hlt_nat, by linarith, by exact_mod_cast (by linarith : (2 : ℝ) ≤ windowBranch t N₀ k),
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by dsimp [n]; push_cast; linarith) (by linarith))⟩

include ht_six in
private lemma one_le_windowSubHi (k : ℕ) : (1 : ℝ) ≤ (windowSubHi t N₀ k : ℝ) := by
  have h3 := three_le_windowLo (n := N₀ + k + 1) (by omega)
    (by linarith [ht_six (N₀ + k + 1) (by omega)])
  have hlt := (windowBranch_bounds ht_six k).1
  exact_mod_cast (by omega : 1 ≤ windowSubHi t N₀ k)

include ht_six in
private lemma windowSubHi_le_two_mul (k : ℕ) :
    (windowSubHi t N₀ k : ℝ) ≤ 2 * ((N₀ + k + 1 : ℕ) : ℝ) * t (N₀ + k + 1) := by
  have htk : 6 ≤ t (N₀ + k + 1) := ht_six (N₀ + k + 1) (by omega)
  have hc : ((N₀ + k + 1 : ℕ) : ℝ) + 1 / 2 ≤ 2 * ((N₀ + k + 1 : ℕ) : ℝ) := by
    linarith [show (1 : ℝ) ≤ ((N₀ + k + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ N₀ + k + 1)]
  exact (Nat.floor_le (mul_nonneg (by positivity) (by linarith))).trans
    (mul_le_mul_of_nonneg_right hc (by linarith))

include ht_mono ht_six in
private lemma windowSubHi_step_bounds (k : ℕ) :
    windowSubHi t N₀ k + 2 ≤ windowLo t (N₀ + k + 2) ∧
      windowSubHi t N₀ k ≤ windowSubHi t N₀ (k + 1) := by
  set n := N₀ + k + 1
  have htn6 : 6 ≤ t n := ht_six n (by omega)
  have htn1_6 : 6 ≤ t (n + 1) := ht_six (n + 1) (by omega)
  have hhi_le : (windowSubHi t N₀ k : ℝ) ≤ ((n : ℝ) + 1 / 2) * t (n + 1) :=
    (Nat.floor_le (mul_nonneg (by positivity) (by linarith))).trans
      (mul_le_mul_of_nonneg_left (ht_mono (by omega) (Nat.le_succ n)) (by positivity))
  have hlo_gt : ((n : ℝ) + 1) * t (n + 1) < (windowLo t (N₀ + k + 2) : ℝ) := by
    rw [show N₀ + k + 2 = n + 1 by omega]; simpa using windowLo_gt_mul t (n + 1)
  have hnat : windowSubHi t N₀ k + 3 < windowLo t (N₀ + k + 2) := by
    exact_mod_cast (by linarith : (windowSubHi t N₀ k : ℝ) + 3 < (windowLo t (N₀ + k + 2) : ℝ))
  have hlt_succ := (windowBranch_bounds ht_six (k + 1)).1
  rw [show N₀ + (k + 1) + 1 = N₀ + k + 2 by omega] at hlt_succ
  exact ⟨by omega, by omega⟩

private lemma windowTreeWord_last (k : ℕ) (ω : ∀ j : ℕ, Fin (windowBranch t N₀ j)) :
    windowTreeWord t N₀ (k + 1) ω (Fin.last (N₀ + k)) = windowLo t (N₀ + k + 1) + (ω k).1 := by
  dsimp [windowTreeWord]; change (if N₀ + k < N₀ then _ else _) = _
  split_ifs with h
  · omega
  · exact congrArg (fun m ↦ windowLo t (N₀ + m + 1) + (ω m).1) (Nat.add_sub_cancel_left N₀ k)

private lemma engelCylinderLeft_windowTreeWord_succ (k : ℕ)
    (ω : ∀ j : ℕ, Fin (windowBranch t N₀ j)) :
    engelCylinderLeft (N₀ + (k + 1)) (windowTreeWord t N₀ (k + 1) ω) =
      engelCylinderLeft (N₀ + k) (windowTreeWord t N₀ k ω) +
        ((∏ i : Fin (N₀ + k), (windowTreeWord t N₀ k ω i : ℝ)) *
          ((windowLo t (N₀ + k + 1) + (ω k).1 : ℕ) : ℝ))⁻¹ := by
  have hsnoc : windowTreeWord t N₀ (k + 1) ω =
      Fin.snoc (windowTreeWord t N₀ k ω) (windowLo t (N₀ + k + 1) + (ω k).1) := by
    ext i; refine Fin.lastCases (by simpa using windowTreeWord_last k ω)
      (fun r ↦ by simp [windowTreeWord, Fin.snoc_castSucc]) i
  change engelCylinderLeft ((N₀ + k) + 1) (windowTreeWord t N₀ (k + 1) ω) = _
  rw [hsnoc, engelCylinderLeft_snoc]

private lemma prod_windowTreeWord_succ (k : ℕ) (ω : ∀ j : ℕ, Fin (windowBranch t N₀ j)) :
    (∏ i : Fin (N₀ + (k + 1)), (windowTreeWord t N₀ (k + 1) ω i : ℝ)) =
      (∏ i : Fin (N₀ + k), (windowTreeWord t N₀ k ω i : ℝ)) *
        ((windowLo t (N₀ + k + 1) + (ω k).1 : ℕ) : ℝ) := by
  change (∏ i : Fin ((N₀ + k) + 1), (windowTreeWord t N₀ (k + 1) ω i : ℝ)) = _
  rw [Fin.prod_univ_castSucc, windowTreeWord_last]; rfl

private lemma windowTreeWord_congr {k : ℕ} {ω ω' : ∀ j : ℕ, Fin (windowBranch t N₀ j)}
    (h : ∀ j < k, ω j = ω' j) : windowTreeWord t N₀ k ω = windowTreeWord t N₀ k ω' := by
  ext i; dsimp [windowTreeWord]; split_ifs with hi
  · rfl
  · rw [h (i.1 - N₀) (by omega)]

include ht_two ht_mono ht_six in
private lemma windowTreeWord_bounds (k : ℕ) (ω : ∀ j : ℕ, Fin (windowBranch t N₀ j))
    (i : Fin (N₀ + k)) :
    windowLo t (i.1 + 1) ≤ windowTreeWord t N₀ k ω i ∧
      windowTreeWord t N₀ k ω i ≤ windowHi t (i.1 + 1) ∧
      windowTreeWord t N₀ k ω i < windowLo t (N₀ + k + 1) := by
  dsimp [windowTreeWord]; split_ifs with hi
  · have hlt_hi := windowLo_lt_windowHi (two_le_seq ht_two ht_mono (Nat.le_add_left 1 i.1))
    exact ⟨le_rfl, hlt_hi.le, hlt_hi.trans
      (windowHi_lt_windowLo_of_lt ht_two ht_mono (Nat.le_add_left 1 i.1) (by omega))⟩
  · set r := i.1 - N₀
    have hidx : N₀ + r + 1 = i.1 + 1 := by omega
    rcases windowBranch_bounds ht_six r with ⟨hlt_r, _, _, hsub_hi_r⟩
    have hω_lt : (ω r).1 < windowSubHi t N₀ r - windowLo t (N₀ + r + 1) + 1 := (ω r).2
    have hle_sub : windowLo t (N₀ + r + 1) + (ω r).1 ≤ windowSubHi t N₀ r := by omega
    have hlt_end := hsub_hi_r.trans_lt
      (windowHi_lt_windowLo_of_lt ht_two ht_mono (by omega) (by omega : N₀ + r + 1 < N₀ + k + 1))
    rw [hidx] at hle_sub hsub_hi_r ⊢
    exact ⟨Nat.le_add_right _ _, hle_sub.trans hsub_hi_r, hle_sub.trans_lt hlt_end⟩

include ht_two ht_mono ht_six in
private lemma prod_windowTreeWord_pos (k : ℕ) (ω : ∀ j : ℕ, Fin (windowBranch t N₀ j)) :
    0 < ∏ i : Fin (N₀ + k), (windowTreeWord t N₀ k ω i : ℝ) :=
  Finset.prod_pos fun i _ ↦ by
    have := (three_le_windowLo (Nat.le_add_left 1 i.1)
      (two_le_seq ht_two ht_mono (Nat.le_add_left 1 i.1))).trans
      (windowTreeWord_bounds ht_two ht_mono ht_six k ω i).1; positivity

include ht_six in
private lemma prod_windowTreeWord_le_max (k : ℕ) (ω : ∀ j : ℕ, Fin (windowBranch t N₀ j)) :
    (∏ i : Fin (N₀ + k), (windowTreeWord t N₀ k ω i : ℝ)) ≤ windowProdMax t N₀ k := by
  rw [Fin.prod_univ_add, windowProdMax]; gcongr
  · rw [← Fin.prod_univ_eq_prod_range]
    exact le_of_eq (Finset.prod_congr rfl fun j _ ↦ by simp [windowTreeWord, j.2])
  · rw [← Fin.prod_univ_eq_prod_range]; gcongr with r _
    dsimp [windowTreeWord]; split_ifs with h
    · omega
    · have hlt_r := (windowBranch_bounds ht_six r.1).1
      have hω_lt : (ω r.1).1 < windowSubHi t N₀ r.1 - windowLo t (N₀ + r.1 + 1) + 1 := (ω r.1).2
      rw [congrArg (fun m ↦ windowLo t (N₀ + m + 1) + (ω m).1) (Nat.add_sub_cancel_left N₀ r.1)]
      exact_mod_cast (by omega : windowLo t (N₀ + r.1 + 1) + (ω r.1).1 ≤ windowSubHi t N₀ r.1)

include ht_two ht_mono ht_six in
private lemma windowTree_nested (k : ℕ) (ω : ∀ j : ℕ, Fin (windowBranch t N₀ j)) :
    windowTreeLeft t N₀ k ω ≤ windowTreeRight t N₀ k ω ∧
      windowTreeLeft t N₀ k ω ≤ windowTreeLeft t N₀ (k + 1) ω ∧
      windowTreeRight t N₀ (k + 1) ω ≤ windowTreeRight t N₀ k ω := by
  set P := ∏ i : Fin (N₀ + k), (windowTreeWord t N₀ k ω i : ℝ)
  have hP_pos : 0 < P := prod_windowTreeWord_pos ht_two ht_mono ht_six k ω
  set d : ℕ := windowLo t (N₀ + k + 1) + (ω k).1
  have hlt_k := (windowBranch_bounds ht_six k).1
  have hlo3 : 3 ≤ windowLo t (N₀ + k + 1) :=
    three_le_windowLo (by omega) (by linarith [ht_six (N₀ + k + 1) (by omega)])
  have hd_lo : windowLo t (N₀ + k + 1) ≤ d := Nat.le_add_right _ _
  have hd_hi : d ≤ windowSubHi t N₀ k := by have := (ω k).2; dsimp [windowBranch] at this; omega
  have hA1_pos : (0 : ℝ) < (windowLo t (N₀ + k + 1) : ℝ) - 1 := by
    linarith [show (3 : ℝ) ≤ windowLo t (N₀ + k + 1) by exact_mod_cast hlo3]
  refine ⟨?_, ?_, ?_⟩
  · dsimp [windowTreeLeft, windowTreeRight]
    have hle : (windowLo t (N₀ + k + 1) : ℝ) - 1 ≤ (windowSubHi t N₀ k : ℝ) := by
      linarith [show (windowLo t (N₀ + k + 1) : ℝ) < windowSubHi t N₀ k by exact_mod_cast hlt_k]
    linarith [inv_anti₀ (mul_pos hP_pos hA1_pos) (mul_le_mul_of_nonneg_left hle hP_pos.le)]
  · rw [windowTreeLeft, windowTreeLeft, engelCylinderLeft_windowTreeWord_succ,
      prod_windowTreeWord_succ]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by have := hlo3.trans hd_lo; positivity
    have hd_real : (d : ℝ) ≤ (windowSubHi t N₀ k : ℝ) := by exact_mod_cast hd_hi
    have hinv_le := inv_anti₀ (mul_pos hP_pos hd_pos) (mul_le_mul_of_nonneg_left hd_real hP_pos.le)
    have hpos_next : 0 ≤ (P * (d : ℝ) * (windowSubHi t N₀ (k + 1) : ℝ))⁻¹ := by positivity
    dsimp only [P, d] at *; linarith
  · rw [windowTreeRight, windowTreeRight, engelCylinderLeft_windowTreeWord_succ,
      prod_windowTreeWord_succ]
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hlo3.trans hd_lo
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hd_lt_next : (d : ℝ) - 1 ≤ (windowLo t (N₀ + (k + 1) + 1) : ℝ) - 1 := by
      rw [show N₀ + (k + 1) + 1 = N₀ + k + 2 by omega]
      have hnat := (Nat.add_le_add_right hd_hi 2).trans (windowSubHi_step_bounds ht_mono ht_six k).1
      have : ((d + 2 : ℕ) : ℝ) ≤ (windowLo t (N₀ + k + 2) : ℝ) := by exact_mod_cast hnat
      push_cast at this; linarith
    have h1 := inv_anti₀ (by positivity : 0 < P * (d : ℝ) * ((d : ℝ) - 1))
      (mul_le_mul_of_nonneg_left hd_lt_next (by positivity))
    have h2 : (P * (d : ℝ))⁻¹ + (P * (d : ℝ) * ((d : ℝ) - 1))⁻¹ = (P * ((d : ℝ) - 1))⁻¹ := by
      field_simp; ring
    have hd_ge_lo : (windowLo t (N₀ + k + 1) : ℝ) - 1 ≤ (d : ℝ) - 1 := by
      linarith [show (windowLo t (N₀ + k + 1) : ℝ) ≤ d by exact_mod_cast hd_lo]
    have h3 := inv_anti₀ (mul_pos hP_pos hA1_pos) (mul_le_mul_of_nonneg_left hd_ge_lo hP_pos.le)
    dsimp only [P, d] at *; linarith

include hN₀ ht_two ht_mono ht_six in
private lemma windowTree_mem_engelWindowSet (ω : ∀ j : ℕ, Fin (windowBranch t N₀ j)) (x : ℝ)
    (hx : ∀ k : ℕ, x ∈ Set.Icc (windowTreeLeft t N₀ k ω) (windowTreeRight t N₀ k ω)) :
    x ∈ engelWindowSet t := by
  have hcyl : ∀ k : ℕ, x ∈ engelCylinder (N₀ + k) (windowTreeWord t N₀ k ω) := fun k ↦ by
    have hn_pos : 0 < N₀ + k := by omega
    have hσ2 : ∀ i : Fin (N₀ + k), 2 ≤ windowTreeWord t N₀ k ω i := fun i ↦
      (by decide : 2 ≤ 3).trans ((three_le_windowLo (Nat.le_add_left 1 i.1)
        (two_le_seq ht_two ht_mono (Nat.le_add_left 1 i.1))).trans
          (windowTreeWord_bounds ht_two ht_mono ht_six k ω i).1)
    have hmono : Monotone (windowTreeWord t N₀ k ω) := fun i j hij ↦ by
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact ((windowTreeWord_bounds ht_two ht_mono ht_six k ω i).2.1.trans
          (windowHi_lt_windowLo_of_lt ht_two ht_mono (Nat.le_add_left 1 i.1)
            (Nat.add_lt_add_right hlt 1)).le).trans
          (windowTreeWord_bounds ht_two ht_mono ht_six k ω j).1
    rw [engelCylinder_eq_Ico hn_pos (isEngelAdmissibleFin_iff.mpr ⟨hσ2, hmono⟩), Set.mem_Ico]
    rcases hx k with ⟨hx_lo, hx_hi⟩
    set P := ∏ i : Fin (N₀ + k), (windowTreeWord t N₀ k ω i : ℝ)
    have hP_pos : 0 < P := prod_windowTreeWord_pos ht_two ht_mono ht_six k ω
    refine ⟨?_, ?_⟩
    · rw [windowTreeLeft] at hx_lo
      linarith [show 0 ≤ (P * (windowSubHi t N₀ k : ℝ))⁻¹ by positivity]
    · rw [windowTreeRight] at hx_hi
      have hdiff := engelCylinderRight_sub_left hn_pos hσ2
      let lastIdx : Fin (N₀ + k) := ⟨N₀ + k - 1, Nat.sub_lt hn_pos zero_lt_one⟩
      have hlast2 : (2 : ℝ) ≤ (windowTreeWord t N₀ k ω lastIdx : ℝ) :=
        by exact_mod_cast hσ2 lastIdx
      have hlast_sub_lt : (windowTreeWord t N₀ k ω lastIdx : ℝ) - 1 <
          (windowLo t (N₀ + k + 1) : ℝ) - 1 := by
        linarith [show (windowTreeWord t N₀ k ω lastIdx : ℝ) < windowLo t (N₀ + k + 1) by
          exact_mod_cast (windowTreeWord_bounds ht_two ht_mono ht_six k ω lastIdx).2.2]
      linarith [inv_strictAnti₀ (mul_pos hP_pos (by linarith))
        (mul_lt_mul_of_pos_left hlast_sub_lt hP_pos)]
  rw [mem_engelWindowSet_iff]
  refine ⟨(hcyl 0).1, fun n hn ↦ ?_⟩
  let i : Fin (N₀ + n) := ⟨n - 1, by omega⟩
  rcases windowTreeWord_bounds ht_two ht_mono ht_six n ω i with ⟨hlo, hhi, _⟩
  rw [show i.1 + 1 = n from Nat.sub_add_cancel hn] at hlo hhi
  rw [show engelDigit n x = windowTreeWord t N₀ n ω i by
    simpa [i, Nat.sub_add_cancel hn] using ((hcyl n).2 i).2]
  exact (mem_Icc_windowLo_windowHi_iff (by linarith [two_le_seq ht_two ht_mono hn])).mpr ⟨hlo, hhi⟩

include ht_two ht_mono ht_six in
private lemma windowGap_pos_and_anti :
    (∀ k : ℕ, 0 < windowGap t N₀ k) ∧ ∀ k : ℕ, windowGap t N₀ (k + 1) ≤ windowGap t N₀ k := by
  have hmax_pos : ∀ k : ℕ, 0 < windowProdMax t N₀ k := fun k ↦ by
    rw [windowProdMax]
    refine mul_pos (Finset.prod_pos fun j _ ↦ ?_)
      (Finset.prod_pos fun r _ ↦ zero_lt_one.trans_le (one_le_windowSubHi ht_six r))
    have := three_le_windowLo (Nat.le_add_left 1 j)
      (two_le_seq ht_two ht_mono (Nat.le_add_left 1 j)); positivity
  refine ⟨fun k ↦ by
    dsimp [windowGap]; have := hmax_pos k
    have := zero_lt_one.trans_le (one_le_windowSubHi ht_six k); positivity, fun k ↦ ?_⟩
  dsimp [windowGap]
  have hk_pos := zero_lt_one.trans_le (one_le_windowSubHi ht_six k)
  refine inv_anti₀ (by have := hmax_pos k; positivity) ?_
  have h1 : 2 * ((N₀ + k + 2 : ℕ) : ℝ) ≤ 2 * ((N₀ + (k + 1) + 2 : ℕ) : ℝ) := by gcongr; omega
  have h2 : windowProdMax t N₀ k ≤ windowProdMax t N₀ (k + 1) := by
    rw [show windowProdMax t N₀ (k + 1) = windowProdMax t N₀ k * (windowSubHi t N₀ k : ℝ) by
      simp only [windowProdMax, Finset.prod_range_succ, mul_assoc]]
    exact le_mul_of_one_le_right (hmax_pos k).le (one_le_windowSubHi ht_six k)
  exact mul_le_mul (mul_le_mul h1 h2 (hmax_pos k).le (by positivity))
    (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast (windowSubHi_step_bounds ht_mono ht_six k).2) 2)
    (by positivity) (by have := hmax_pos (k + 1); positivity)

include ht_two ht_mono ht_six in
private lemma windowTree_sep_lt (k : ℕ) {ω ω' : ∀ j : ℕ, Fin (windowBranch t N₀ j)}
    (hpre : ∀ j < k, ω j = ω' j) (hlt : (ω k).1 < (ω' k).1)
    {x y : ℝ} (hx : x ∈ Set.Icc (windowTreeLeft t N₀ (k + 1) ω) (windowTreeRight t N₀ (k + 1) ω))
    (hy : y ∈ Set.Icc (windowTreeLeft t N₀ (k + 1) ω') (windowTreeRight t N₀ (k + 1) ω')) :
    windowGap t N₀ k ≤ x - y := by
  have hw_eq := windowTreeWord_congr hpre
  set L₀ := engelCylinderLeft (N₀ + k) (windowTreeWord t N₀ k ω)
  set P₀ := ∏ i : Fin (N₀ + k), (windowTreeWord t N₀ k ω i : ℝ)
  have hP₀_pos : 0 < P₀ := prod_windowTreeWord_pos ht_two ht_mono ht_six k ω
  have hP₀_le : P₀ ≤ windowProdMax t N₀ k := prod_windowTreeWord_le_max ht_six k ω
  set u : ℕ := windowLo t (N₀ + k + 1) + (ω k).1
  set v : ℕ := windowLo t (N₀ + k + 1) + (ω' k).1
  have huv : u + 1 ≤ v := by dsimp [u, v]; omega
  have hu3 : 3 ≤ u := (three_le_windowLo (by omega)
    (by linarith [ht_six (N₀ + k + 1) (by omega)])).trans (Nat.le_add_right _ _)
  have hv_le_B : v ≤ windowSubHi t N₀ k := by have := (ω' k).2; dsimp [windowBranch] at this; omega
  have hx_gt : L₀ + (P₀ * ((v : ℝ) - 1))⁻¹ ≤ x := by
    have hx_lo := hx.1; rw [windowTreeLeft, engelCylinderLeft_windowTreeWord_succ] at hx_lo
    have huv_real : (u : ℝ) ≤ (v : ℝ) - 1 := by
      have : ((u + 1 : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
      push_cast at this; linarith
    have hinv_le := inv_anti₀ (mul_pos hP₀_pos (by positivity : (0 : ℝ) < u))
      (mul_le_mul_of_nonneg_left huv_real hP₀_pos.le)
    have hpos_add : 0 ≤ ((∏ i : Fin (N₀ + (k + 1)), (windowTreeWord t N₀ (k + 1) ω i : ℝ)) *
        (windowSubHi t N₀ (k + 1) : ℝ))⁻¹ := by positivity
    have hx_lo' : L₀ + (P₀ * (u : ℝ))⁻¹ +
        ((∏ i : Fin (N₀ + (k + 1)), (windowTreeWord t N₀ (k + 1) ω i : ℝ)) *
          (windowSubHi t N₀ (k + 1) : ℝ))⁻¹ ≤ x := hx_lo
    linarith
  have hy_le : y ≤ L₀ + (P₀ * (v : ℝ))⁻¹ +
      (P₀ * (v : ℝ) * ((windowLo t (N₀ + k + 2) : ℝ) - 1))⁻¹ := by
    have hy_hi := hy.2
    rw [windowTreeRight, engelCylinderLeft_windowTreeWord_succ, prod_windowTreeWord_succ, ← hw_eq,
      show N₀ + (k + 1) + 1 = N₀ + k + 2 by omega] at hy_hi
    exact hy_hi
  set M : ℝ := (windowLo t (N₀ + k + 2) : ℝ)
  have hv4 : (4 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (by omega : 4 ≤ v)
  have hM1_pos : 0 < M - 1 := by
    have : ((v + 2 : ℕ) : ℝ) ≤ M := by
      dsimp [M]
      exact_mod_cast (Nat.add_le_add_right hv_le_B 2).trans
        (windowSubHi_step_bounds ht_mono ht_six k).1
    push_cast at this; linarith
  have halg : (P₀ * ((v : ℝ) - 1))⁻¹ - ((P₀ * (v : ℝ))⁻¹ + (P₀ * (v : ℝ) * (M - 1))⁻¹) =
      ((M - (v : ℝ)) / (M - 1)) / (P₀ * ((v : ℝ) * ((v : ℝ) - 1))) := by
    have : (0 : ℝ) < (v : ℝ) := by linarith
    have : (0 : ℝ) < (v : ℝ) - 1 := by linarith
    field_simp; ring
  have hratio_ge : (2 * ((N₀ + k + 2 : ℕ) : ℝ))⁻¹ ≤ (M - (v : ℝ)) / (M - 1) := by
    set n1 := N₀ + k + 2
    have htn_pos : 0 < t (N₀ + k + 1) := by linarith [ht_six (N₀ + k + 1) (by omega)]
    have htn1_pos : 0 < t n1 := by linarith [ht_six n1 (by omega)]
    have hv_le_t : (v : ℝ) ≤ (((N₀ + k + 1 : ℕ) : ℝ) + 1 / 2) * t n1 :=
      ((by exact_mod_cast hv_le_B : (v : ℝ) ≤ (windowSubHi t N₀ k : ℝ)).trans
        (Nat.floor_le (mul_nonneg (by positivity) htn_pos.le))).trans
        (mul_le_mul_of_nonneg_left (ht_mono (by omega) (by omega)) (by positivity))
    have hM_gt : (n1 : ℝ) * t n1 < M := windowLo_gt_mul t n1
    have hM1_le : M - 1 ≤ (n1 : ℝ) * t n1 := windowLo_sub_one_le htn1_pos.le
    have hn_eq : (n1 : ℝ) = ((N₀ + k + 1 : ℕ) : ℝ) + 1 := by dsimp [n1]; push_cast; ring
    rw [← one_div, div_le_div_iff₀ (by positivity) hM1_pos]; nlinarith
  have hvB : (v : ℝ) ≤ (windowSubHi t N₀ k : ℝ) := by exact_mod_cast hv_le_B
  have hvv_pos : 0 < (v : ℝ) * ((v : ℝ) - 1) := by nlinarith
  have hden_pos1 : 0 < P₀ * ((v : ℝ) * ((v : ℝ) - 1)) := mul_pos hP₀_pos hvv_pos
  have hden_le : P₀ * ((v : ℝ) * ((v : ℝ) - 1)) ≤
      windowProdMax t N₀ k * (windowSubHi t N₀ k : ℝ) ^ 2 :=
    mul_le_mul hP₀_le (by nlinarith) hvv_pos.le (hP₀_pos.le.trans hP₀_le)
  have hgap_le : windowGap t N₀ k ≤
      ((M - (v : ℝ)) / (M - 1)) / (P₀ * ((v : ℝ) * ((v : ℝ) - 1))) := by
    rw [windowGap, show (2 * ((N₀ + k + 2 : ℕ) : ℝ) * windowProdMax t N₀ k *
        (windowSubHi t N₀ k : ℝ) ^ 2)⁻¹ = (2 * ((N₀ + k + 2 : ℕ) : ℝ))⁻¹ /
        (windowProdMax t N₀ k * (windowSubHi t N₀ k : ℝ) ^ 2) by field_simp,
      div_le_div_iff₀ (hden_pos1.trans_le hden_le) hden_pos1]
    exact mul_le_mul hratio_ge hden_le hden_pos1.le
      ((inv_pos.mpr (by positivity)).le.trans hratio_ge)
  linarith

include ht_two ht_mono ht_six in
private lemma windowTree_sep (k : ℕ) (ω ω' : ∀ j : ℕ, Fin (windowBranch t N₀ j))
    (hpre : ∀ j < k, ω j = ω' j) (hne : ω k ≠ ω' k)
    (x : ℝ) (hx : x ∈ Set.Icc (windowTreeLeft t N₀ (k + 1) ω) (windowTreeRight t N₀ (k + 1) ω))
    (y : ℝ) (hy : y ∈ Set.Icc (windowTreeLeft t N₀ (k + 1) ω') (windowTreeRight t N₀ (k + 1) ω')) :
    windowGap t N₀ k ≤ |x - y| := by
  have hpos := (windowGap_pos_and_anti ht_two ht_mono ht_six).1 k
  rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
  · have h := windowTree_sep_lt ht_two ht_mono ht_six k hpre hlt hx hy
    rwa [abs_of_nonneg (by linarith)]
  · have h := windowTree_sep_lt ht_two ht_mono ht_six k (fun j hj ↦ (hpre j hj).symm) hgt hy hx
    rw [abs_sub_comm]; rwa [abs_of_nonneg (by linarith)]

include ht_two ht_mono ht_six in
private lemma log_windowBranch_mul_gap_ge (k : ℕ) :
    -(Real.log (24 * ∏ j ∈ Finset.range N₀, (windowLo t (j + 1) : ℝ)) + 3 +
        ((N₀ + k : ℕ) : ℝ) * (Real.log 2 + 2) +
        (Real.log ((N₀ + k + 1).factorial : ℝ) + Real.log (t (N₀ + k + 1))) +
        Real.log (∏ j ∈ Finset.Icc 1 (N₀ + k), t j)) ≤
      Real.log ((windowBranch t N₀ k : ℝ) * windowGap t N₀ k) := by
  set N := N₀ + k
  set C₀ : ℝ := ∏ j ∈ Finset.range N₀, (windowLo t (j + 1) : ℝ)
  have hC₀_pos : 0 < C₀ := Finset.prod_pos fun j _ ↦ by
    have := three_le_windowLo (Nat.le_add_left 1 j)
      (two_le_seq ht_two ht_mono (Nat.le_add_left 1 j)); positivity
  have hB_log : ∀ r : ℕ, Real.log (windowSubHi t N₀ r : ℝ) ≤
      Real.log 2 + Real.log ((N₀ + r + 1 : ℕ) : ℝ) + Real.log (t (N₀ + r + 1)) := fun r ↦ by
    have htr : 6 ≤ t (N₀ + r + 1) := ht_six (N₀ + r + 1) (by omega)
    have hlog := Real.log_le_log (zero_lt_one.trans_le (one_le_windowSubHi ht_six r))
      (windowSubHi_le_two_mul ht_six r)
    rwa [Real.log_mul (by positivity) (by linarith), Real.log_mul two_ne_zero (by positivity)]
      at hlog
  have hme_pos : 0 < (windowBranch t N₀ k : ℝ) * windowGap t N₀ k :=
    mul_pos (by have := (windowBranch_bounds ht_six k).2.2.1; positivity)
      ((windowGap_pos_and_anti ht_two ht_mono ht_six).1 k)
  have hm_ge := (windowBranch_bounds ht_six k).2.1
  have hBk_le := windowSubHi_le_two_mul ht_six k
  have htn1_6 : 6 ≤ t (N + 1) := ht_six (N + 1) (by omega)
  have hBm_le : (windowSubHi t N₀ k : ℝ) / (windowBranch t N₀ k : ℝ) ≤ 6 * ((N + 1 : ℕ) : ℝ) :=
    (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  have hprod_B_pos : 0 < ∏ r ∈ Finset.range (k + 1), (windowSubHi t N₀ r : ℝ) :=
    Finset.prod_pos fun r _ ↦ zero_lt_one.trans_le (one_le_windowSubHi ht_six r)
  have hinv_ub : ((windowBranch t N₀ k : ℝ) * windowGap t N₀ k)⁻¹ ≤
      (12 * C₀ * ((N + 2 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ)) *
        ∏ r ∈ Finset.range (k + 1), (windowSubHi t N₀ r : ℝ) := by
    have hm_ne : (windowBranch t N₀ k : ℝ) ≠ 0 := by linarith
    rw [show ((windowBranch t N₀ k : ℝ) * windowGap t N₀ k)⁻¹ =
      (2 * ((N + 2 : ℕ) : ℝ) * C₀ * ((windowSubHi t N₀ k : ℝ) / (windowBranch t N₀ k : ℝ))) *
        ∏ r ∈ Finset.range (k + 1), (windowSubHi t N₀ r : ℝ) by
      rw [windowGap, show N₀ + k + 2 = N + 2 by omega, windowProdMax, Finset.prod_range_succ]
      dsimp [C₀]; field_simp]
    refine mul_le_mul_of_nonneg_right ?_ hprod_B_pos.le
    linarith [mul_le_mul_of_nonneg_left hBm_le (by positivity : 0 ≤ 2 * ((N + 2 : ℕ) : ℝ) * C₀)]
  have h12_pos : 0 < 12 * C₀ := by positivity
  have hlog_inv := Real.log_le_log (inv_pos.mpr hme_pos) hinv_ub
  rw [Real.log_mul (by positivity) hprod_B_pos.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul h12_pos.ne' (by positivity),
    Real.log_prod fun r _ ↦ (zero_lt_one.trans_le (one_le_windowSubHi ht_six r)).ne',
    Real.log_inv] at hlog_inv
  have hfac_sum : (∑ r ∈ Finset.range (k + 1), Real.log ((N₀ + r + 1 : ℕ) : ℝ)) ≤
      Real.log ((N + 1).factorial : ℝ) := by
    have hj_ne : ∀ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) ≠ 0 := fun j hj ↦ by
      exact_mod_cast (by have := (Finset.mem_Icc.mp hj).1; omega)
    have h0 : 0 ≤ ∑ j ∈ Finset.Icc 1 N₀, Real.log (j : ℝ) := Finset.sum_nonneg fun j hj ↦
      Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hj).1)
    rw [← prod_Icc_cast_eq_factorial, Real.log_prod hj_ne, show N + 1 = N₀ + (k + 1) by omega,
      ← sum_Icc_add_range_shift (fun j ↦ Real.log (j : ℝ)) N₀ (k + 1)]
    linarith
  have ht_sum : ∑ r ∈ Finset.range k, Real.log (t (N₀ + r + 1)) ≤
      Real.log (∏ j ∈ Finset.Icc 1 N, t j) := by
    have h0 : 0 ≤ ∑ j ∈ Finset.Icc 1 N₀, Real.log (t j) := Finset.sum_nonneg fun j hj ↦
      Real.log_nonneg (by linarith [two_le_seq ht_two ht_mono (Finset.mem_Icc.mp hj).1])
    rw [Real.log_prod fun j hj ↦ by linarith [two_le_seq ht_two ht_mono (Finset.mem_Icc.mp hj).1],
      ← sum_Icc_add_range_shift (fun j ↦ Real.log (t j)) N₀ k]
    linarith
  have hsum_B : (∑ r ∈ Finset.range (k + 1), Real.log (windowSubHi t N₀ r : ℝ)) ≤
      ((k + 1 : ℕ) : ℝ) * Real.log 2 +
        (Real.log ((N + 1).factorial : ℝ) + Real.log (t (N + 1))) +
        Real.log (∏ j ∈ Finset.Icc 1 N, t j) := by
    have h1 := Finset.sum_le_sum fun r (_ : r ∈ Finset.range (k + 1)) ↦ hB_log r
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Finset.sum_range_succ (fun r ↦ Real.log (t _))] at h1
    dsimp [N] at *; linarith
  have hN2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((N + 2 : ℕ) : ℝ))
  have hN1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))
  have h24 : Real.log (12 * C₀) + Real.log 2 = Real.log (24 * C₀) := by
    rw [← Real.log_mul h12_pos.ne' two_ne_zero]; congr 1; ring
  have hk_le : (k : ℝ) * Real.log 2 ≤ (N : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left k N₀) (Real.log_nonneg one_le_two)
  push_cast at hlog_inv hN2 hN1 hsum_B ⊢; linarith

include hN₀ ht_two ht_mono ht_six in
private lemma windowTree_eventually_prod_mul_rpow
    (ht_tend : Filter.Tendsto t Filter.atTop Filter.atTop)
    {η s : ℝ} (hη_nonneg : 0 ≤ η) (hη_eq : engelWindowEta t = ENNReal.ofReal η)
    (hs0 : 0 < s) (hs_lt : s < (1 + η)⁻¹) :
    ∀ᶠ k : ℕ in Filter.atTop,
      (1 : ℝ) ≤ (∏ r ∈ Finset.range k, (windowBranch t N₀ r : ℝ)) *
        ((windowBranch t N₀ k : ℝ) * windowGap t N₀ k) ^ s := by
  have hs1 : s < 1 := hs_lt.trans_le (inv_le_one_of_one_le₀ (by linarith))
  have hs_mul : s * (1 + η) < 1 := by
    have h := mul_lt_mul_of_pos_right hs_lt (by linarith : (0 : ℝ) < 1 + η)
    rwa [inv_mul_cancel₀ (by linarith)] at h
  set δ : ℝ := (1 - s * (1 + η)) / 4
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  set S : ℕ → ℝ := fun N ↦ Real.log (∏ j ∈ Finset.Icc 1 N, t j)
  set L : ℕ → ℝ := fun N ↦ Real.log ((N + 1).factorial : ℝ) + Real.log (t (N + 1))
  set A : ℝ := Real.log (24 * ∏ j ∈ Finset.range N₀, (windowLo t (j + 1) : ℝ)) + 3
  set B : ℝ := Real.log 2 + 2
  have hshift : Filter.Tendsto (fun k : ℕ ↦ N₀ + k) Filter.atTop Filter.atTop := by
    simpa [Nat.add_comm] using Filter.tendsto_add_atTop_nat N₀
  have hlt_top : engelWindowEta t < ENNReal.ofReal (η + δ) :=
    hη_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  rw [engelWindowEta_def] at hlt_top
  have hLS_ev : ∀ᶠ k : ℕ in Filter.atTop, L (N₀ + k) ≤ (η + δ) * S (N₀ + k) := by
    filter_upwards [hshift.eventually (Filter.eventually_lt_of_limsup_lt hlt_top)] with k hk
    have hdiv_lt : L (N₀ + k) / S (N₀ + k) < η + δ := by
      by_contra! hge; exact hk.not_ge (ENNReal.ofReal_le_ofReal hge)
    exact ((div_lt_iff₀
      (log_prod_Icc_pos ht_two ht_mono (hN₀.trans (Nat.le_add_right N₀ k)))).mp hdiv_lt).le
  have herr_ev : ∀ a b : ℝ, ∀ᶠ k : ℕ in Filter.atTop,
      a + ((N₀ + k : ℕ) : ℝ) * b ≤ δ * S (N₀ + k) := fun a b ↦ by
    filter_upwards [((tendsto_linear_div_log_prod_zero ht_two ht_mono ht_tend a b).comp
      hshift).eventually (gt_mem_nhds hδ_pos)] with k hk
    exact ((div_lt_iff₀
      (log_prod_Icc_pos ht_two ht_mono (hN₀.trans (Nat.le_add_right N₀ k)))).mp hk).le
  filter_upwards [hLS_ev, herr_ev (S N₀) (Real.log 3), herr_ev A B] with k hk_LS hk_e1 hk_e2
  set N := N₀ + k
  have hS_eq : ∀ m : ℕ, S m = ∑ j ∈ Finset.Icc 1 m, Real.log (t j) := fun m ↦
    Real.log_prod fun j hj ↦ by linarith [two_le_seq ht_two ht_mono (Finset.mem_Icc.mp hj).1]
  have hnum_log : S N - (S N₀ + (N : ℝ) * Real.log 3) ≤
      Real.log (∏ r ∈ Finset.range k, (windowBranch t N₀ r : ℝ)) := by
    rw [Real.log_prod fun r _ ↦ by have := (windowBranch_bounds ht_six r).2.2.1; positivity]
    have hsum : ∑ r ∈ Finset.range k, (Real.log (t (N₀ + r + 1)) - Real.log 3) ≤
        ∑ r ∈ Finset.range k, Real.log (windowBranch t N₀ r : ℝ) :=
      Finset.sum_le_sum fun r _ ↦ by
        have htr : 0 < t (N₀ + r + 1) := by linarith [ht_six (N₀ + r + 1) (by omega)]
        have h := Real.log_le_log (by positivity) (windowBranch_bounds ht_six r).2.1
        rw [Real.log_mul (by positivity) htr.ne', one_div, Real.log_inv] at h; linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hshift_t := sum_Icc_add_range_shift (fun j ↦ Real.log (t j)) N₀ k
    have hk_le_N : (k : ℝ) * Real.log 3 ≤ (N : ℝ) * Real.log 3 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left k N₀)
        (Real.log_nonneg (by norm_num))
    rw [hS_eq N, hS_eq N₀]; linarith
  have hme_pos : 0 < (windowBranch t N₀ k : ℝ) * windowGap t N₀ k :=
    mul_pos (by have := (windowBranch_bounds ht_six k).2.2.1; positivity)
      ((windowGap_pos_and_anti ht_two ht_mono ht_six).1 k)
  have hlog_me := log_windowBranch_mul_gap_ge ht_two ht_mono ht_six k
  have hbranch_prod_pos : 0 < ∏ r ∈ Finset.range k, (windowBranch t N₀ r : ℝ) :=
    Finset.prod_pos fun r _ ↦ by have := (windowBranch_bounds ht_six r).2.2.1; positivity
  have hS_pos : 0 < S N := log_prod_Icc_pos ht_two ht_mono (hN₀.trans (Nat.le_add_right N₀ k))
  have htot_log : 0 ≤ Real.log ((∏ r ∈ Finset.range k, (windowBranch t N₀ r : ℝ)) *
      ((windowBranch t N₀ k : ℝ) * windowGap t N₀ k) ^ s) := by
    rw [Real.log_mul hbranch_prod_pos.ne' (Real.rpow_pos_of_pos hme_pos s).ne',
      Real.log_rpow hme_pos]
    have hmul_s := mul_le_mul_of_nonneg_left hlog_me hs0.le
    have hpos_coef : 0 ≤ ((1 - δ) - s * (1 + η + 2 * δ)) * S N :=
      mul_nonneg (by dsimp [δ]; nlinarith) hS_pos.le
    dsimp [A, B, L, S, N] at *; nlinarith
  have hexp := Real.exp_le_exp.mpr htot_log
  rwa [Real.exp_zero, Real.exp_log (mul_pos hbranch_prod_pos (Real.rpow_pos_of_pos hme_pos s))]
    at hexp

end LowerBoundHelpers

private lemma le_dimH_engelWindowSet {t : ℕ → ℝ} (ht_two : 2 ≤ t 1)
    (ht_mono : ∀ ⦃m k : ℕ⦄, 1 ≤ m → m ≤ k → t m ≤ t k)
    (ht_tend : Filter.Tendsto t Filter.atTop Filter.atTop) :
    (1 + engelWindowEta t)⁻¹ ≤ dimH (engelWindowSet t) := by
  rcases eq_top_or_lt_top (engelWindowEta t) with htop | hlt_top
  · simp [htop]
  · obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (ht_tend.eventually_ge_atTop 6)
    set N₀ := max 1 N₁
    have hN₀ : 1 ≤ N₀ := le_max_left 1 N₁
    have ht_six : ∀ n ≥ N₀ + 1, 6 ≤ t n := fun n hn ↦
      hN₁ n ((le_max_right 1 N₁).trans (by omega))
    set η : ℝ := (engelWindowEta t).toReal
    have hη_nonneg : 0 ≤ η := ENNReal.toReal_nonneg
    have hη_eq : engelWindowEta t = ENNReal.ofReal η := (ENNReal.ofReal_toReal hlt_top.ne).symm
    rw [show (1 + engelWindowEta t)⁻¹ = ENNReal.ofReal ((1 + η)⁻¹) by
      rw [hη_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hη_nonneg,
        ENNReal.ofReal_inv_of_pos (by linarith)]]
    have hv_pos : 0 < (1 + η)⁻¹ := inv_pos.mpr (by linarith)
    refine le_of_forall_lt_imp_le_of_dense fun z hz ↦ ?_
    rcases eq_zero_or_pos z with rfl | hz_pos
    · exact zero_le
    · have hz_ne : z ≠ ⊤ := (hz.trans ENNReal.ofReal_lt_top).ne
      have hs0 : 0 < z.toReal := ENNReal.toReal_pos hz_pos.ne' hz_ne
      have hs_lt : z.toReal < (1 + η)⁻¹ := by
        rw [← ENNReal.ofReal_toReal hz_ne] at hz
        exact (ENNReal.ofReal_lt_ofReal_iff hv_pos).mp hz
      rw [← ENNReal.ofReal_toReal hz_ne]
      exact MeasureTheory.ofReal_le_dimH_of_cantor_tree_gaps
        (m := windowBranch t N₀) (a := windowTreeLeft t N₀) (b := windowTreeRight t N₀)
        (ε := windowGap t N₀) (fun k ↦ (windowBranch_bounds ht_six k).2.2.1)
        (fun k ω ↦ (windowTree_nested ht_two ht_mono ht_six k ω).1)
        (fun k ω ↦ (windowTree_nested ht_two ht_mono ht_six k ω).2.1)
        (fun k ω ↦ (windowTree_nested ht_two ht_mono ht_six k ω).2.2)
        (fun k _ _ h ↦ by dsimp [windowTreeLeft]; rw [windowTreeWord_congr h])
        (fun k _ _ h ↦ by dsimp [windowTreeRight]; rw [windowTreeWord_congr h])
        (windowGap_pos_and_anti ht_two ht_mono ht_six).1
        (windowGap_pos_and_anti ht_two ht_mono ht_six).2
        (windowTree_sep ht_two ht_mono ht_six)
        (windowTree_mem_engelWindowSet hN₀ ht_two ht_mono ht_six)
        (windowTree_eventually_prod_mul_rpow hN₀ ht_two ht_mono ht_six ht_tend hη_nonneg hη_eq
          hs0 hs_lt)

/-- Hausdorff dimension formula for the Engel digit window set: for any non-decreasing sequence
`t : ℕ → ℝ` with `2 ≤ t 1` and `t n → ∞`,
`dimH (engelWindowSet t) = (1 + engelWindowEta t)⁻¹`. -/
theorem dimH_engelWindowSet {t : ℕ → ℝ}
    (ht_two : 2 ≤ t 1)
    (ht_mono : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → t m ≤ t n)
    (ht_tend : Filter.Tendsto t Filter.atTop Filter.atTop) :
    dimH (engelWindowSet t) = (1 + engelWindowEta t)⁻¹ :=
  le_antisymm (dimH_engelWindowSet_le ht_two ht_mono ht_tend)
    (le_dimH_engelWindowSet ht_two ht_mono ht_tend)

end Papers.arxiv_2104_13006

end
