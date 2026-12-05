module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lei Shang and Min Wu,
"On the exponent of convergence of Engel series", arXiv:2104.13006 (v1),
https://arxiv.org/abs/2104.13006. Original paper copyright (c) 2021 Lei Shang and Min Wu,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2104_13006.Cylinders

import Mathlib.Analysis.PSeries
import Papers.arxiv_2104_13006.SequenceExponent
import Papers.arxiv_2104_13006.WindowDimension

/-!
# Hausdorff Dimension of Fast-Growth Engel Digit Sets

This module formalizes under standard Lean axioms the Hausdorff dimension theory for fast-growth
Engel digit sets $\{x \in (0, 1) : \forall n \ge N,\; d_n(x) \ge \varphi(n)\}$ and the associated
iterated-logarithm base $\log B = \limsup_{n \to \infty} (\log \log \varphi(n)) / n$ from Section 2
of Lei Shang and Min Wu, *On the exponent of convergence of Engel series* (`arXiv:2104.13006v1`,
citing Fang and Wu `[FWnon, Theorem 4.4 & Lemma 4.5]`):
- **Fast-growth sets and base**: `Papers.arxiv_2104_13006.engelFastGrowthSet`,
  `Papers.arxiv_2104_13006.engelFastGrowthBase`, irrationality, clamping invariance at `2`, and
  `1 ≤ engelFastGrowthBase φ` when `φ(n) ≥ c > 1`.
- **Hausdorff dimension formulas**: Lower bound via `Papers.arxiv_2104_13006.engelWindowSet` and
  upper bound via the Fang–Wu digit-jump lemma and stratified prefix/tail covering bounds over
  admissible cylinders.
- **Counterexample for `B < 1`**: $\varphi(n) = \exp(\exp(-n)) > 1$ with $\log \varphi(n) > 0$,
  $B = e^{-1} < 1$, and Hausdorff dimension $1 \ne B^{-1} = e$.

## Main declarations (in `Papers.arxiv_2104_13006`)

- `engelFastGrowthSet`, `engelFastGrowthSet_def`, `mem_engelFastGrowthSet_iff`,
  `engelFastGrowthSet_subset_Ioo`, `irrational_of_mem_engelFastGrowthSet`,
  `engelFastGrowthSet_eq_max_two`.
- `engelFastGrowthBase`, `engelFastGrowthBase_def`, `log_engelFastGrowthBase`,
  `one_le_engelFastGrowthBase_of_eventually_ge`.
- `dimH_engelFastGrowthSet_of_two_le`, `dimH_engelFastGrowthSet_of_pos`,
  `dimH_engelFastGrowthSet_of_one_lt`, `dimH_engelFastGrowthSet_of_eventually_ge`,
  `dimH_engelFastGrowthSet_of_tendsto_atTop`.
- `engelFastGrowthCounterexample`, `engelFastGrowthCounterexample_def`,
  `one_lt_engelFastGrowthCounterexample`,
  `engelFastGrowthBase_engelFastGrowthCounterexample`,
  `dimH_engelFastGrowthSet_engelFastGrowthCounterexample`,
  `dimH_engelFastGrowthSet_engelFastGrowthCounterexample_ne`.

## Source correspondence

- `main.tex` (`arXiv:2104.13006v1`), Section 2, Lemma 2.5
  (`[FWnon, Theorem 4.4 & Lemma 4.5]`, lines 231–240): `engelFastGrowthSet`,
  `engelFastGrowthBase`, `dimH_engelFastGrowthSet_of_two_le`,
  `dimH_engelFastGrowthSet_of_pos`, `dimH_engelFastGrowthSet_of_one_lt`,
  `dimH_engelFastGrowthSet_of_eventually_ge`, `dimH_engelFastGrowthSet_of_tendsto_atTop`.

## Formalization notes

- In `main.tex` (`arXiv:2104.13006v1`), Lemma 2.5 (lines 231–240) states
  $\dim_{\mathrm{H}}\{x \in (0, 1) : d_n(x) \ge \varphi(n),\; \forall n \ge N\} = 1 / B$ with
  $\log B = \limsup_{n \to \infty} (\log \log \varphi(n)) / n$ for an arbitrary
  $\varphi : \mathbb{N} \to \mathbb{R}^{+}$, omitting the hypothesis from `[FWnon, Theorem 4.4]`
  that $\varphi(n)$ be bounded away from $1$ from below (satisfied in Theorem 4.4 where
  $\varphi(n) = e^{(1 - \varepsilon)\phi(n)} \to \infty$). When $\varphi(n) > 1$ approaches $1$
  rapidly enough that $B < 1$, $1 / B > 1$ exceeds $\dim_{\mathrm{H}}(0, 1) = 1$: for
  $\varphi(n) = \exp(\exp(-n))$ (`engelFastGrowthCounterexample`), $\varphi(n) > 1$ and
  $\log \varphi(n) = e^{-n} > 0$ for all $n \in \mathbb{N}$ with $B = e^{-1}$, whereas the
  fast-growth set has Hausdorff dimension $1 = (\max(1, B))^{-1} \ne 1 / B$
  (`dimH_engelFastGrowthSet_engelFastGrowthCounterexample_ne`). See `README.md#formalization-notes`.
-/

@[expose] public section

open Real
open scoped NNReal ENNReal MeasureTheory Topology

namespace Papers.arxiv_2104_13006

/-! ### 1. Fast-growth Engel digit set and iterated-logarithm base -/

/-- The fast-growth Engel digit set `{x ∈ (0, 1) : ∀ n ≥ N, φ(n) ≤ d_n(x)}` associated with a
threshold function `φ : ℕ → ℝ` and starting index `N : ℕ`. -/
def engelFastGrowthSet (φ : ℕ → ℝ) (N : ℕ) : Set ℝ :=
  {x ∈ Set.Ioo (0 : ℝ) 1 | ∀ n ≥ N, φ n ≤ (engelDigit n x : ℝ)}

/-- Definitional unfolding of `Real.engelFastGrowthSet`. -/
theorem engelFastGrowthSet_def (φ : ℕ → ℝ) (N : ℕ) :
    engelFastGrowthSet φ N = {x ∈ Set.Ioo (0 : ℝ) 1 | ∀ n ≥ N, φ n ≤ (engelDigit n x : ℝ)} := rfl

/-- Membership characterization for `Real.engelFastGrowthSet`. -/
@[simp, grind =]
theorem mem_engelFastGrowthSet_iff {φ : ℕ → ℝ} {N : ℕ} {x : ℝ} :
    x ∈ engelFastGrowthSet φ N ↔
      x ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ n ≥ N, φ n ≤ (engelDigit n x : ℝ) := Iff.rfl

/-- Every fast-growth Engel digit set is contained in the open unit interval `(0, 1)`. -/
theorem engelFastGrowthSet_subset_Ioo (φ : ℕ → ℝ) (N : ℕ) :
    engelFastGrowthSet φ N ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hx ↦ hx.1

private lemma irrational_of_eventually_pos_engelDigit {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    {M : ℕ} (hM : 1 ≤ M) (hd : ∀ n ≥ M, (0 : ℝ) < (engelDigit n x : ℝ)) : Irrational x := by
  rw [irrational_iff_not_hasFiniteEngelExpansion hx]; rintro ⟨k, _, hk0⟩
  set n := max M (k + 1)
  have hzero : engelMap^[n - 1] x = 0 := engelMap_iterate_eq_zero_of_eq_zero hk0 (by omega)
  have hd0 : engelDigit n x = 0 := by
    by_contra hne
    exact (hzero ▸ (engelDigit_ne_zero_iff (hM.trans (le_max_left M (k + 1)))).mp hne).1.false
  have hpos := hd n (le_max_left M (k + 1)); simp [hd0] at hpos

/-- When `1 ≤ N` and `0 < φ n` for all `n ≥ N`, every point of `Real.engelFastGrowthSet φ N` is
irrational. -/
theorem irrational_of_mem_engelFastGrowthSet {φ : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hφ : ∀ n ≥ N, 0 < φ n) {x : ℝ} (hx : x ∈ engelFastGrowthSet φ N) : Irrational x :=
  irrational_of_eventually_pos_engelDigit hx.1 hN fun n hn ↦ (hφ n hn).trans_le (hx.2 n hn)

/-- Because every irrational `x ∈ (0, 1)` satisfies `2 ≤ d_n(x)` for all `n ≥ 1`, clamping a
positive threshold `φ` at `2` leaves `Real.engelFastGrowthSet φ N` unchanged. -/
theorem engelFastGrowthSet_eq_max_two {φ : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) (hφ : ∀ n ≥ N, 0 < φ n) :
    engelFastGrowthSet φ N = engelFastGrowthSet (fun n ↦ max 2 (φ n)) N := by
  ext x; constructor
  · intro hx
    have hall2 := (irrational_iff_forall_two_le_engelDigit hx.1).mp
      (irrational_of_mem_engelFastGrowthSet hN hφ hx)
    exact ⟨hx.1, fun n hn ↦ max_le (by exact_mod_cast hall2 n (hN.trans hn)) (hx.2 n hn)⟩
  · exact fun hx ↦ ⟨hx.1, fun n hn ↦ (le_max_right 2 (φ n)).trans (hx.2 n hn)⟩

/-- The iterated-logarithm growth base `B ∈ [0, ∞]` associated with `φ : ℕ → ℝ`, defined by
`log B = limsup_{n → ∞} (log (log (φ n)) / n)` in `EReal`. -/
noncomputable def engelFastGrowthBase (φ : ℕ → ℝ) : ℝ≥0∞ :=
  EReal.exp (Filter.limsup
    (fun n : ℕ ↦ ((Real.log (Real.log (φ n)) / (n : ℝ) : ℝ) : EReal)) Filter.atTop)

/-- Definitional unfolding of `Real.engelFastGrowthBase`. -/
theorem engelFastGrowthBase_def (φ : ℕ → ℝ) :
    engelFastGrowthBase φ = EReal.exp (Filter.limsup
      (fun n : ℕ ↦ ((Real.log (Real.log (φ n)) / (n : ℝ) : ℝ) : EReal)) Filter.atTop) := rfl

/-- Taking `ENNReal.log` of `Real.engelFastGrowthBase φ` recovers
`limsup_{n → ∞} (log (log (φ n)) / n)` in `EReal`. -/
@[simp, grind =]
theorem log_engelFastGrowthBase (φ : ℕ → ℝ) :
    ENNReal.log (engelFastGrowthBase φ) = Filter.limsup
      (fun n : ℕ ↦ ((Real.log (Real.log (φ n)) / (n : ℝ) : ℝ) : EReal)) Filter.atTop := by
  rw [engelFastGrowthBase_def, EReal.log_exp]

private lemma tendsto_const_div_nat_ereal_zero (a : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ ((a / (n : ℝ) : ℝ) : EReal)) Filter.atTop (nhds 0) := by
  have hreal : Filter.Tendsto (fun n : ℕ ↦ a / (n : ℝ)) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := a)).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  simpa [Function.comp_def] using (continuous_coe_real_ereal.tendsto 0).comp hreal

/-- If `φ(n) ≥ c` eventually for some constant `c > 1`, then `1 ≤ engelFastGrowthBase φ`. -/
theorem one_le_engelFastGrowthBase_of_eventually_ge {φ : ℕ → ℝ} {c : ℝ}
    (hc : 1 < c) (hφ : ∀ᶠ n in Filter.atTop, c ≤ φ n) : 1 ≤ engelFastGrowthBase φ := by
  rw [engelFastGrowthBase_def, EReal.one_le_exp_iff]
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ((Real.log (Real.log c) / (n : ℝ) : ℝ) : EReal) ≤
      ((Real.log (Real.log (φ n)) / (n : ℝ) : ℝ) : EReal) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hφ] with n _ hφn
    have hll := Real.log_le_log (Real.log_pos hc) (Real.log_le_log (by linarith) hφn)
    exact_mod_cast div_le_div_of_nonneg_right hll (Nat.cast_nonneg n)
  exact (tendsto_const_div_nat_ereal_zero (Real.log (Real.log c))).limsup_eq.symm.trans_le
    (Filter.limsup_le_limsup hev)

private lemma engelFastGrowthBase_congr_eventually {φ ψ : ℕ → ℝ}
    (h : ∀ᶠ n in Filter.atTop, φ n = ψ n) : engelFastGrowthBase φ = engelFastGrowthBase ψ := by
  rw [engelFastGrowthBase_def, engelFastGrowthBase_def]
  exact congrArg EReal.exp (Filter.limsup_congr (h.mono fun _ hn ↦ by rw [hn]))

private lemma engelFastGrowthBase_max_two_of_eventually_gt_one {φ : ℕ → ℝ}
    (hφ : ∀ᶠ n in Filter.atTop, 1 < φ n) :
    engelFastGrowthBase (fun n ↦ max 2 (φ n)) = max 1 (engelFastGrowthBase φ) := by
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ((Real.log (Real.log (max 2 (φ n))) / (n : ℝ) : ℝ) : EReal) =
        max ((Real.log (Real.log 2) / (n : ℝ) : ℝ) : EReal)
          ((Real.log (Real.log (φ n)) / (n : ℝ) : ℝ) : EReal) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hφ] with n _ hφn
    rcases le_total 2 (φ n) with hle | hle
    · have hll := Real.log_le_log (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two hle)
      rw [max_eq_right hle, max_eq_right
        (EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right hll (Nat.cast_nonneg n)))]
    · have hll := Real.log_le_log (Real.log_pos hφn) (Real.log_le_log (by linarith) hle)
      rw [max_eq_left hle, max_eq_left
        (EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right hll (Nat.cast_nonneg n)))]
  have hlim0 := (tendsto_const_div_nat_ereal_zero (Real.log (Real.log 2))).limsup_eq
  rw [engelFastGrowthBase_def, engelFastGrowthBase_def, Filter.limsup_congr hev,
    _root_.limsup_max, hlim0]
  set L := Filter.limsup
    (fun n : ℕ ↦ ((Real.log (Real.log (φ n)) / (n : ℝ) : ℝ) : EReal)) Filter.atTop
  rcases le_total (0 : EReal) L with h | h
  · rw [max_eq_right h, max_eq_right (by simpa using EReal.expOrderIso.monotone h)]
  · rw [max_eq_left h, EReal.exp_zero, max_eq_left (by simpa using EReal.expOrderIso.monotone h)]

/-! ### 2. Lower bound via Engel digit window sets -/

private lemma geom_sum_Icc_mul_sub_one (q : ℝ) (n : ℕ) :
    (q - 1) * (∑ k ∈ Finset.Icc 1 n, q ^ k) = q ^ (n + 1) - q := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m) (q ^ ·), mul_add, ih]; ring

private lemma tendsto_log_factorial_div_pow {q : ℝ} (hq : 1 < q) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log ((n + 1).factorial : ℝ) / q ^ (n + 1))
      Filter.atTop (nhds 0) := by
  have hpow :=
    (tendsto_pow_const_div_const_pow_of_one_lt 2 hq).comp (Filter.tendsto_add_atTop_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun n ↦ div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.factorial_pos _)) (by positivity))
    fun n ↦ div_le_div_of_nonneg_right ?_ (by positivity)
  have hfac : ((n + 1).factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by
    exact_mod_cast Nat.factorial_le_pow (n + 1)
  have hlog1 : Real.log ((n + 1).factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * Real.log (n + 1 : ℕ) := by
    simpa [Real.log_pow] using Real.log_le_log (by exact_mod_cast Nat.factorial_pos _) hfac
  have hlog2 : Real.log ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
  exact hlog1.trans ((mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)).trans_eq (sq _).symm)

private lemma engelWindowEta_const_mul_exp_pow {C q : ℝ} (hC : 2 ≤ C) (hq : 1 < q) :
    engelWindowEta (fun n ↦ C * Real.exp (q ^ n)) = ENNReal.ofReal (q - 1) := by
  set t : ℕ → ℝ := fun n ↦ C * Real.exp (q ^ n)
  have hC_pos : 0 < C := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hlog_t : ∀ k : ℕ, Real.log (t k) = Real.log C + q ^ k := fun k ↦ by
    dsimp [t]; rw [Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [engelWindowEta_eq_limsup_sum_log (fun k _ ↦ mul_pos hC_pos (Real.exp_pos _))]
  have hpow_atTop := (tendsto_pow_atTop_atTop_of_one_lt hq).comp (Filter.tendsto_add_atTop_nat 1)
  have hconst_div : ∀ a : ℝ, Filter.Tendsto (fun n : ℕ ↦ a / q ^ (n + 1)) Filter.atTop (nhds 0) :=
    fun a ↦ by simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := a)).mul (tendsto_inv_atTop_zero.comp hpow_atTop)
  have hlin_div : Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * Real.log C) / q ^ (n + 1)) Filter.atTop (nhds 0) := by
    have h1 :=
      (tendsto_pow_const_div_const_pow_of_one_lt 1 hq).comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / q ^ (n + 1)) Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun n ↦ div_nonneg (Nat.cast_nonneg n) (by positivity))
        (fun n ↦ div_le_div_of_nonneg_right (by simp) (by positivity))
    simpa [mul_div_right_comm] using h2.mul_const (Real.log C)
  set u : ℕ → ℝ := fun n ↦
    Real.log ((n + 1).factorial : ℝ) / q ^ (n + 1) + Real.log C / q ^ (n + 1) + 1
  set v : ℕ → ℝ := fun n ↦ ((n : ℝ) * Real.log C) / q ^ (n + 1) + (1 - q / q ^ (n + 1)) / (q - 1)
  have hu : Filter.Tendsto u Filter.atTop (nhds 1) := by
    simpa [u] using ((tendsto_log_factorial_div_pow hq).add (hconst_div (Real.log C))).add
      tendsto_const_nhds
  have hv : Filter.Tendsto v Filter.atTop (nhds ((q - 1)⁻¹)) := by
    simpa [v, one_div] using hlin_div.add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (hconst_div q)).div_const (q - 1))
  have huv : Filter.Tendsto (fun n ↦ u n / v n) Filter.atTop (nhds (q - 1)) := by
    simpa [Pi.div_def, div_inv_eq_mul] using hu.div hv (inv_ne_zero hq1_pos.ne')
  have hrat : Filter.Tendsto
      (fun n : ℕ ↦ (Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1))) /
        ∑ k ∈ Finset.Icc 1 n, Real.log (t k)) Filter.atTop (nhds (q - 1)) := by
    refine huv.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with n _
    have hqn_ne : q ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (by linarith)
    have hsum_eq : (∑ k ∈ Finset.Icc 1 n, Real.log (t k)) =
        (n : ℝ) * Real.log C + (q ^ (n + 1) - q) / (q - 1) := by
      simp_rw [hlog_t]
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      congr 1; rw [eq_div_iff hq1_pos.ne', mul_comm, geom_sum_Icc_mul_sub_one]
    have hu_eq : (Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1))) / q ^ (n + 1) = u n := by
      rw [hlog_t, ← add_assoc, add_div, add_div, div_self hqn_ne]
    have hv_eq : (∑ k ∈ Finset.Icc 1 n, Real.log (t k)) / q ^ (n + 1) = v n := by
      rw [hsum_eq, add_div, div_right_comm _ (q - 1) (q ^ (n + 1)), sub_div, div_self hqn_ne]
    rw [← hu_eq, ← hv_eq, div_div_div_cancel_right₀ hqn_ne]
  exact ((ENNReal.continuous_ofReal.tendsto (q - 1)).comp hrat).limsup_eq

private lemma ofReal_inv_add_le_dimH_engelFastGrowthSet {φ : ℕ → ℝ} {N : ℕ}
    (hφ : ∀ n ≥ 1, 2 ≤ φ n) (hN : 1 ≤ N) {b ε : ℝ}
    (hb_ge : 1 ≤ b) (hb_eq : engelFastGrowthBase φ = ENNReal.ofReal b) (hε : 0 < ε) :
    ENNReal.ofReal ((b + ε)⁻¹) ≤ dimH (engelFastGrowthSet φ N) := by
  set q : ℝ := b + ε
  have hq : 1 < q := by dsimp [q]; linarith
  have hq_pos : 0 < q := by linarith
  have hlog_lt : ENNReal.log (engelFastGrowthBase φ) < ((Real.log q : ℝ) : EReal) := by
    rw [← ENNReal.log_ofReal_of_pos hq_pos, ENNReal.log_lt_log_iff, hb_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr (by dsimp [q]; linarith)
  rw [log_engelFastGrowthBase] at hlog_lt
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlog_lt)
  set N₁ := max N N₀
  have hφ_tail : ∀ n ≥ N₁, φ n ≤ Real.exp (q ^ n) := fun n hn ↦ by
    have hn1 : 1 ≤ n := hN.trans ((le_max_left N N₀).trans hn)
    have hlt_real := EReal.coe_lt_coe_iff.mp (hN₀ n ((le_max_right N N₀).trans hn))
    have hmul_lt : Real.log (Real.log (φ n)) < Real.log (q ^ n) := by
      rw [Real.log_pow]; linarith [(div_lt_iff₀ (by exact_mod_cast hn1 : (0 : ℝ) < n)).mp hlt_real]
    have hφ2 : 2 ≤ φ n := hφ n hn1
    have hlogφ_pos := (Real.log_pos one_lt_two).trans_le (Real.log_le_log zero_lt_two hφ2)
    have hexp := Real.exp_lt_exp.mpr hmul_lt
    rw [Real.exp_log hlogφ_pos, Real.exp_log (pow_pos hq_pos n)] at hexp
    have hexp2 := Real.exp_lt_exp.mpr hexp
    rwa [Real.exp_log (by linarith)] at hexp2 |> le_of_lt
  set S_fin : Finset ℝ := insert 2 ((Finset.Ico N N₁).image φ)
  set C : ℝ := S_fin.max' (Finset.insert_nonempty _ _)
  have hC2 : 2 ≤ C := Finset.le_max' S_fin 2 (Finset.mem_insert_self _ _)
  have hC_Ico : ∀ n ∈ Finset.Ico N N₁, φ n ≤ C := fun n hn ↦
    Finset.le_max' S_fin (φ n) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem φ hn))
  set t : ℕ → ℝ := fun n ↦ C * Real.exp (q ^ n)
  have ht_two : 2 ≤ t 1 := by
    have := Real.one_le_exp (by positivity : 0 ≤ q ^ 1); dsimp [t]; nlinarith
  have ht_mono : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → t m ≤ t n := fun _ _ _ hmn ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (pow_le_pow_right₀ hq.le hmn)) (by linarith)
  have ht_tend := Filter.Tendsto.const_mul_atTop (by linarith : 0 < C)
    (Real.tendsto_exp_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hq))
  have hsub : engelWindowSet t ⊆ engelFastGrowthSet φ N := fun x hx ↦ by
    rw [mem_engelWindowSet_iff] at hx; refine ⟨hx.1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := hN.trans hn
    have htn_ge : 2 ≤ t n := ht_two.trans (ht_mono le_rfl hn1)
    have htn_le_dig : t n ≤ (engelDigit n x : ℝ) := by
      have hn_cast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith [(hx.2 n hn1).1, mul_le_mul_of_nonneg_right hn_cast (by linarith : 0 ≤ t n)]
    have hφ_le_tn : φ n ≤ t n := by
      rcases lt_or_ge n N₁ with hn_lt | hn_ge
      · have := hC_Ico n (Finset.mem_Ico.mpr ⟨hn, hn_lt⟩)
        have := Real.one_le_exp (by positivity : 0 ≤ q ^ n); dsimp [t]; nlinarith
      · have := hφ_tail n hn_ge; have := Real.exp_pos (q ^ n); dsimp [t]; nlinarith
    exact hφ_le_tn.trans htn_le_dig
  have hdim_win := dimH_engelWindowSet ht_two ht_mono ht_tend
  rw [engelWindowEta_const_mul_exp_pow hC2 hq, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by linarith : 0 ≤ q - 1),
    show 1 + (q - 1) = q by ring, ← ENNReal.ofReal_inv_of_pos hq_pos] at hdim_win
  exact hdim_win ▸ dimH_mono hsub

private lemma le_dimH_engelFastGrowthSet_of_two_le {φ : ℕ → ℝ} {N : ℕ}
    (hφ : ∀ n ≥ 1, 2 ≤ φ n) (hN : 1 ≤ N) :
    (engelFastGrowthBase φ)⁻¹ ≤ dimH (engelFastGrowthSet φ N) := by
  rcases eq_top_or_lt_top (engelFastGrowthBase φ) with htop | hlt_top
  · simp [htop]
  · have hbase_ge := one_le_engelFastGrowthBase_of_eventually_ge one_lt_two
      ((Filter.eventually_ge_atTop 1).mono hφ)
    set b : ℝ := (engelFastGrowthBase φ).toReal
    have hb_eq : engelFastGrowthBase φ = ENNReal.ofReal b := (ENNReal.ofReal_toReal hlt_top.ne).symm
    have hb_ge : 1 ≤ b := by simpa using ENNReal.toReal_mono hlt_top.ne hbase_ge
    rw [hb_eq, ← ENNReal.ofReal_inv_of_pos (by linarith : 0 < b)]
    have h2 : Filter.Tendsto (fun m : ℕ ↦ b + 1 / ((m : ℝ) + 1)) Filter.atTop (nhds b) := by
      simpa using (tendsto_const_nhds (x := b)).add tendsto_one_div_add_atTop_nhds_zero_nat
    have htend := (ENNReal.continuous_ofReal.tendsto (b⁻¹)).comp (h2.inv₀ (by linarith))
    exact le_of_tendsto htend <| Filter.Eventually.of_forall fun m ↦
      ofReal_inv_add_le_dimH_engelFastGrowthSet hφ hN hb_ge hb_eq
        (one_div_pos.mpr (Nat.cast_add_one_pos m))

/-! ### 3. Upper bound via digit jumps and admissible product sums -/

private lemma ofReal_one_half : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]

private lemma fin_prod_rpow {j : ℕ} (f : Fin j → ℝ) (hf : ∀ i, 0 ≤ f i) (x : ℝ) :
    (∏ i : Fin j, f i) ^ x = ∏ i : Fin j, f i ^ x := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Real.mul_rpow (hf 0) (Finset.prod_nonneg fun i _ ↦ hf _),
      ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ), Fin.prod_univ_succ]

private lemma two_pow_le_prod_of_two_le {j : ℕ} {σ : Fin j → ℕ} (hσ : ∀ i, 2 ≤ σ i) :
    (2 : ℝ) ^ j ≤ ∏ i : Fin j, (σ i : ℝ) := by
  calc
    (2 : ℝ) ^ j = ∏ _i : Fin j, (2 : ℝ) := by simp
    _ ≤ ∏ i : Fin j, (σ i : ℝ) := by gcongr with i; exact_mod_cast hσ i

private lemma tendsto_tsum_nat_add_zero {f : ℕ → ℝ} (hf : Summable f) :
    Filter.Tendsto (fun n : ℕ ↦ ∑' m : ℕ, f (m + n)) Filter.atTop (nhds 0) := by
  have hsub : Filter.Tendsto (fun n : ℕ ↦ (∑' i : ℕ, f i) - ∑ i ∈ Finset.range n, f i)
      Filter.atTop (nhds 0) := by
    simpa [sub_self] using
      (tendsto_const_nhds (x := ∑' i : ℕ, f i)).sub hf.hasSum.tendsto_sum_nat
  exact hsub.congr fun n ↦ by linarith [hf.sum_add_tsum_nat_add n]

private lemma choose_mul_factorial_le_pow_nat : ∀ a k : ℕ, a.choose k * k.factorial ≤ a ^ k
  | _, 0 => by simp
  | 0, _ + 1 => by simp
  | a + 1, k + 1 => by
    have hstep : (a + 1).choose (k + 1) * (k + 1) = (a + 1) * a.choose k := by
      simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq a k).symm
    calc
      (a + 1).choose (k + 1) * (k + 1).factorial = (a + 1) * (a.choose k * k.factorial) := by
        rw [Nat.factorial_succ, ← Nat.mul_assoc, hstep, Nat.mul_assoc]
      _ ≤ (a + 1) * a ^ k := Nat.mul_le_mul_left (a + 1) (choose_mul_factorial_le_pow_nat a k)
      _ ≤ (a + 1) ^ (k + 1) := by
        rw [Nat.pow_succ']; exact Nat.mul_le_mul_left (a + 1) (Nat.pow_le_pow_left (by omega) k)

private lemma card_engelBoundedTuples_le_pow {j k M : ℕ} (hk : k ≤ j) (hM : 2 ≤ M) :
    (engelBoundedTuples k M).card ≤ (j + M) ^ M := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact (Finset.card_le_univ _).trans
      (Fintype.card_unique.trans_le (Nat.one_le_pow M (j + M) (by omega)))
  · rw [card_engelBoundedTuples hk_pos hM]
    have hsymm : (k + M - 2).choose k = (k + M - 2).choose (M - 2) := by
      simpa [show k + M - 2 - k = M - 2 by omega] using
        (Nat.choose_symm (by omega : k ≤ k + M - 2)).symm
    have hch : (k + M - 2).choose (M - 2) ≤ (k + M - 2) ^ (M - 2) :=
      (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)).trans (choose_mul_factorial_le_pow_nat _ _)
    exact (hsymm ▸ hch).trans
      ((Nat.pow_le_pow_left (by omega) (M - 2)).trans (Nat.pow_le_pow_right (by omega) (by omega)))

private lemma exists_engelDigit_gt_prod_rpow {φ : ℕ → ℝ} {N : ℕ}
    (hφ : ∀ n ≥ 1, 2 ≤ φ n) (hN : 1 ≤ N) {B'' B' : ℝ}
    (hB'' : 1 < B'') (hBB : B'' < B') (hB'_lt : ENNReal.ofReal B' < engelFastGrowthBase φ)
    {x : ℝ} (hx : x ∈ engelFastGrowthSet φ N) (J : ℕ) :
    ∃ j ≥ J, (∏ i ∈ Finset.Icc 1 j, (engelDigit i x : ℝ)) ^ (B'' - 1) <
      (engelDigit (j + 1) x : ℝ) := by
  by_contra! hle_all
  have hirr := irrational_of_mem_engelFastGrowthSet hN
    (fun n hn ↦ by linarith [hφ n (hN.trans hn)]) hx
  have hall2 := (irrational_iff_forall_two_le_engelDigit hx.1).mp hirr
  have hdig_pos : ∀ i ≥ 1, (0 : ℝ) < (engelDigit i x : ℝ) := fun i hi ↦ by
    have := hall2 i hi; positivity
  have hlog_nonneg : ∀ i ≥ 1, 0 ≤ Real.log (engelDigit i x : ℝ) := fun i hi ↦
    Real.log_nonneg (by have := hall2 i hi; exact_mod_cast (by omega : 1 ≤ engelDigit i x))
  set S : ℕ → ℝ := fun j ↦ 1 + ∑ i ∈ Finset.Icc 1 j, Real.log (engelDigit i x : ℝ)
  have hS_step : ∀ j ≥ J, S (j + 1) ≤ B'' * S j := fun j hj ↦ by
    have hprod_pos : 0 < ∏ i ∈ Finset.Icc 1 j, (engelDigit i x : ℝ) :=
      Finset.prod_pos fun i hi ↦ hdig_pos i (Finset.mem_Icc.mp hi).1
    have h1 := Real.log_le_log (hdig_pos (j + 1) (by omega)) (hle_all j hj)
    rw [Real.log_rpow hprod_pos,
      Real.log_prod fun i hi ↦ (hdig_pos i (Finset.mem_Icc.mp hi).1).ne'] at h1
    have hS_succ : S (j + 1) = S j + Real.log (engelDigit (j + 1) x : ℝ) := by
      dsimp [S]
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 j) (fun i ↦ Real.log (engelDigit i x : ℝ)),
        add_assoc]
    dsimp [S] at hS_succ ⊢; nlinarith
  have hS_pow : ∀ k : ℕ, S (J + k) ≤ (B'') ^ k * S J := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show J + (k + 1) = (J + k) + 1 by omega, pow_succ', mul_assoc]
      exact (hS_step (J + k) (Nat.le_add_right J k)).trans
        (mul_le_mul_of_nonneg_left ih (by linarith))
  have hB'_pos : 0 < B' := by linarith
  have hlog_lt : ((Real.log B' : ℝ) : EReal) < ENNReal.log (engelFastGrowthBase φ) := by
    rwa [← ENNReal.log_ofReal_of_pos hB'_pos, ENNReal.log_lt_log_iff]
  rw [log_engelFastGrowthBase] at hlog_lt
  have hfreq := Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hlog_lt
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div (by linarith)).mpr hBB)).eventually_gt_atTop
      (S J / (B'') ^ J))
  obtain ⟨m, hm_ge, hm_lt⟩ := Filter.frequently_atTop.mp hfreq (max (max N J) (max M₀ 1))
  obtain ⟨h1, h2⟩ := max_le_iff.mp hm_ge
  obtain ⟨hmN, hmJ⟩ := max_le_iff.mp h1; obtain ⟨hmM₀, hm1⟩ := max_le_iff.mp h2
  have hmul_lt : Real.log ((B') ^ m) < Real.log (Real.log (φ m)) := by
    rw [Real.log_pow]; have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    linarith [(lt_div_iff₀ hm_pos).mp (EReal.coe_lt_coe_iff.mp hm_lt)]
  have hlogφ_pos := (Real.log_pos one_lt_two).trans_le (Real.log_le_log zero_lt_two (hφ m hm1))
  have hpow_lt_logφ : (B') ^ m < Real.log (φ m) := by
    have hexp := Real.exp_lt_exp.mpr hmul_lt
    rwa [Real.exp_log (pow_pos hB'_pos m), Real.exp_log hlogφ_pos] at hexp
  have hdig_lt_S : Real.log (engelDigit m x : ℝ) < S m := by
    have := Finset.single_le_sum (fun i hi ↦ hlog_nonneg i (Finset.mem_Icc.mp hi).1)
      (Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩); dsimp [S]; linarith
  have hSm_le : S m ≤ (B'') ^ (m - J) * S J := by simpa [Nat.add_sub_of_le hmJ] using hS_pow (m - J)
  have hB'_lt_bound := (hpow_lt_logφ.trans_le (Real.log_le_log (by linarith [hφ m hm1])
    (hx.2 m hmN))).trans (hdig_lt_S.trans_le hSm_le)
  have hB''J_pos : 0 < (B'') ^ J := pow_pos (by linarith) J
  have hmul_pow : (B') ^ m * (B'') ^ J < (B'') ^ m * S J := by
    have h := mul_lt_mul_of_pos_right hB'_lt_bound hB''J_pos
    rwa [show (B'') ^ (m - J) * S J * (B'') ^ J = ((B'') ^ (m - J) * (B'') ^ J) * S J by ring,
      ← pow_add, Nat.sub_add_cancel hmJ] at h
  have hdiv_lt : (B' / B'') ^ m < S J / (B'') ^ J := by
    rw [div_pow, div_lt_div_iff₀ (pow_pos (by linarith) m) hB''J_pos]; linarith
  exact hdiv_lt.not_gt (hM₀ m hmM₀)

private noncomputable def fastCoverInterval (B'' : ℝ) (j : ℕ) (σ : Fin j → ℕ) : Set ℝ :=
  Set.Icc (engelCylinderLeft j σ) (engelCylinderLeft j σ +
    ((∏ i : Fin j, (σ i : ℝ)) * (⌊(∏ i : Fin j, (σ i : ℝ)) ^ (B'' - 1)⌋₊ : ℝ))⁻¹)

private lemma prod_fin_succ_eq_prod_Icc_nat (f : ℕ → ℝ) (j : ℕ) :
    (∏ i : Fin j, f (i.1 + 1)) = ∏ k ∈ Finset.Icc 1 j, f k := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Finset.prod_Icc_succ_top (Nat.le_add_left 1 m) f, ← ih]; rfl

private lemma mem_fastCoverInterval_of_gt_prod_rpow {B'' : ℝ} (hB'' : 1 < B'') {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hirr : Irrational x) {j : ℕ}
    (hgt : (∏ i ∈ Finset.Icc 1 j, (engelDigit i x : ℝ)) ^ (B'' - 1) <
      (engelDigit (j + 1) x : ℝ)) :
    IsEngelAdmissibleFin j (fun i : Fin j ↦ engelDigit (i.1 + 1) x) ∧
      x ∈ fastCoverInterval B'' j (fun i : Fin j ↦ engelDigit (i.1 + 1) x) := by
  set σ : Fin j → ℕ := fun i ↦ engelDigit (i.1 + 1) x
  set k : ℕ := engelDigit (j + 1) x
  have hall2 := (irrational_iff_forall_two_le_engelDigit hx).mp hirr
  have hσ2 : ∀ i : Fin j, 2 ≤ σ i := fun i ↦ hall2 (i.1 + 1) (Nat.le_add_left 1 i.1)
  have hσ_cyl : x ∈ engelCylinder j σ :=
    (mem_engelCylinder_iff_of_one_le fun i ↦ le_trans (by decide : 1 ≤ 2) (hσ2 i)).mpr
      ⟨hx, fun _ ↦ rfl⟩
  have hadm := isEngelAdmissibleFin_iff_nonempty_engelCylinder.mpr ⟨x, hσ_cyl⟩
  have hsnoc_cyl : x ∈ engelCylinder (j + 1) (Fin.snoc σ k) := by
    rw [mem_engelCylinder_iff_of_one_le]
    · exact ⟨hx, fun i ↦ Fin.lastCases (by simp [k]) (fun r ↦ by simp [σ]) i⟩
    · refine fun i ↦ Fin.lastCases ?_ (fun r ↦ ?_) i
      · simp only [Fin.snoc_last]
        exact le_trans (by decide : 1 ≤ 2) (hall2 (j + 1) (Nat.le_add_left 1 j))
      · simp only [Fin.snoc_castSucc]; exact le_trans (by decide : 1 ≤ 2) (hσ2 r)
  have hadm_snoc := isEngelAdmissibleFin_iff_nonempty_engelCylinder.mpr ⟨x, hsnoc_cyl⟩
  rw [engelCylinder_eq_Ico (Nat.succ_pos j) hadm_snoc,
    engelCylinderLeft_snoc, engelCylinderRight_snoc] at hsnoc_cyl
  set P : ℝ := ∏ i : Fin j, (σ i : ℝ)
  have hP_eq : P = ∏ i ∈ Finset.Icc 1 j, (engelDigit i x : ℝ) :=
    prod_fin_succ_eq_prod_Icc_nat (fun m ↦ (engelDigit m x : ℝ)) j
  have hP_ge1 : 1 ≤ P :=
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (two_pow_le_prod_of_two_le hσ2)
  have hP_pos : 0 < P := by linarith
  set L : ℕ := ⌊P ^ (B'' - 1)⌋₊
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    exact_mod_cast Nat.le_floor (by exact_mod_cast Real.one_le_rpow hP_ge1 (by linarith))
  have hL_lt_k : L < k := (Nat.floor_lt (by positivity)).mpr (hP_eq.symm ▸ hgt)
  have hLk_real : (L : ℝ) ≤ (k : ℝ) - 1 := by
    have : ((L + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hL_lt_k
    push_cast at this; linarith
  have hinv_le : (P * ((k : ℝ) - 1))⁻¹ ≤ (P * (L : ℝ))⁻¹ :=
    inv_anti₀ (mul_pos hP_pos hL_pos) (mul_le_mul_of_nonneg_left hLk_real hP_pos.le)
  have hinv_k_nonneg : 0 ≤ (P * (k : ℝ))⁻¹ := by positivity
  refine ⟨hadm, ⟨by linarith [hsnoc_cyl.1], ?_⟩⟩
  dsimp [fastCoverInterval, P, L] at hsnoc_cyl hinv_le ⊢; linarith [hsnoc_cyl.2]

private lemma ediam_fastCoverInterval_bounds {B'' : ℝ} (hB'' : 1 < B'') {j : ℕ}
    {σ : Fin j → ℕ} (hσ : IsEngelAdmissibleFin j σ) :
    Metric.ediam (fastCoverInterval B'' j σ) ≤
      ENNReal.ofReal (2 * (∏ i : Fin j, (σ i : ℝ)) ^ (-B'')) ∧
    Metric.ediam (fastCoverInterval B'' j σ) ≤ ENNReal.ofReal (2 * ((2 : ℝ) ^ (-B'')) ^ j) := by
  obtain ⟨hσ2, _⟩ := isEngelAdmissibleFin_iff.mp hσ
  set P : ℝ := ∏ i : Fin j, (σ i : ℝ)
  have hP_ge_pow : (2 : ℝ) ^ j ≤ P := two_pow_le_prod_of_two_le hσ2
  have hP_ge1 : 1 ≤ P := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hP_ge_pow
  have hP_pos : 0 < P := by linarith
  set u : ℝ := P ^ (B'' - 1)
  set L : ℕ := ⌊u⌋₊
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast Nat.le_floor (by exact_mod_cast Real.one_le_rpow hP_ge1 (by linarith))
  have hu_half : u / 2 ≤ (L : ℝ) := by linarith [Nat.lt_floor_add_one u]
  have hPL_ge : P ^ B'' / 2 ≤ P * (L : ℝ) := by
    have hPu : P * u = P ^ B'' := by
      dsimp [u]
      rw [← Real.rpow_one_add' hP_pos.le (by linarith), show 1 + (B'' - 1) = B'' by ring]
    linarith [mul_le_mul_of_nonneg_left hu_half hP_pos.le]
  have hlen_le : (P * (L : ℝ))⁻¹ ≤ 2 * P ^ (-B'') :=
    (inv_anti₀ (half_pos (Real.rpow_pos_of_pos hP_pos B'')) hPL_ge).trans_eq
      (by rw [inv_div, div_eq_mul_inv, Real.rpow_neg hP_pos.le B''])
  have hediam1 : Metric.ediam (fastCoverInterval B'' j σ) ≤ ENNReal.ofReal (2 * P ^ (-B'')) := by
    dsimp [fastCoverInterval]; rw [Real.ediam_Icc, add_sub_cancel_left]
    exact ENNReal.ofReal_le_ofReal hlen_le
  have hpow_le : P ^ (-B'') ≤ ((2 : ℝ) ^ (-B'')) ^ j :=
    (Real.rpow_le_rpow_of_nonpos (by positivity) hP_ge_pow (by linarith)).trans_eq
      (by rw [← Real.rpow_natCast 2 j, ← Real.rpow_mul zero_le_two, mul_comm,
        Real.rpow_mul zero_le_two, Real.rpow_natCast])
  exact ⟨hediam1, hediam1.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

private lemma le_iff_lt_card_filter_of_monotone {j M : ℕ} {σ : Fin j → ℕ} (hmono : Monotone σ)
    (i : Fin j) : σ i ≤ M ↔ i.1 < (Finset.univ.filter (fun a : Fin j ↦ σ a ≤ M)).card := by
  set S := Finset.univ.filter (fun a : Fin j ↦ σ a ≤ M)
  constructor
  · intro hi
    let emb : Fin (i.1 + 1) ↪ Fin j :=
      ⟨fun r ↦ ⟨r.1, Nat.lt_of_lt_of_le r.2 i.2⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hsub : (Finset.univ : Finset (Fin (i.1 + 1))).map emb ⊆ S := fun a ha ↦ by
      rcases Finset.mem_map.mp ha with ⟨r, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hmono (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp r.2))).trans hi⟩
    simpa using Finset.card_le_card hsub
  · intro hlt; by_contra hnot
    have hgt : ∀ a : {a : Fin j // a ∈ S}, a.1.1 < i.1 := fun ⟨a, ha⟩ ↦ by
      by_contra hge
      exact hnot ((hmono (Fin.le_def.mpr (Nat.not_lt.mp hge))).trans (Finset.mem_filter.mp ha).2)
    let emb : {a : Fin j // a ∈ S} ↪ Fin i.1 :=
      ⟨fun a ↦ ⟨a.1.1, hgt a⟩, fun a b h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h))⟩
    have hcard := Finset.card_le_univ (S.attach.map emb)
    simp only [Finset.card_map, Finset.card_attach, Fintype.card_fin] at hcard; omega

private lemma tsum_fin_pi_prod (m : ℕ) {D : Type*} (w : D → ℝ≥0∞) :
    (∑' ρ : (Fin m → D), ∏ r : Fin m, w (ρ r)) = (∑' d : D, w d) ^ m := by
  induction m with
  | zero => rw [tsum_fintype]; simp [Finset.univ_unique]
  | succ m ih =>
    let e : D × (Fin m → D) ≃ (Fin (m + 1) → D) :=
      ⟨fun p ↦ Fin.cons (α := fun _ ↦ D) p.1 p.2, fun ρ ↦ (ρ 0, Fin.tail ρ),
        fun ⟨d, ρ⟩ ↦ by ext <;> simp, Fin.cons_self_tail⟩
    rw [← e.tsum_eq, tsum_prod']; dsimp [e]
    have hstep : ∀ d : D, (∑' ρ : (Fin m → D), ∏ r : Fin (m + 1),
        w (Fin.cons (α := fun _ ↦ D) d ρ r)) = w d * (∑' x : D, w x) ^ m := fun d ↦ by
      have hprod : ∀ ρ : Fin m → D, (∏ r : Fin (m + 1), w (Fin.cons (α := fun _ ↦ D) d ρ r)) =
          w d * ∏ r : Fin m, w (ρ r) := fun ρ ↦ by
        rw [Fin.prod_univ_succ, Fin.cons_zero]
        exact congrArg (w d * ·) (Finset.prod_congr rfl fun r _ ↦ by rw [Fin.cons_succ])
      simp_rw [hprod]; exact ENNReal.tsum_mul_left.trans (congrArg (w d * ·) ih)
    simp_rw [hstep]; exact ENNReal.tsum_mul_right.trans (pow_succ' (∑' x : D, w x) m).symm

private lemma exists_tail_rpow_tsum_le_half {α : ℝ} (hα : 1 < α) :
    ∃ M ≥ 2, (∑' d : {d : ℕ // M + 1 ≤ d}, ENNReal.ofReal ((d.1 : ℝ) ^ (-α))) ≤ 1 / 2 := by
  have hsum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-α)) := Real.summable_nat_rpow.mpr (by linarith)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_tsum_nat_add_zero hsum).eventually (gt_mem_nhds one_half_pos))
  set M := max 2 K₀; refine ⟨M, le_max_left 2 K₀, ?_⟩
  let e : ℕ ≃ {d : ℕ // M + 1 ≤ d} :=
    ⟨fun m ↦ ⟨m + (M + 1), Nat.le_add_left (M + 1) m⟩, fun d ↦ d.1 - (M + 1),
      fun m ↦ Nat.add_sub_cancel m (M + 1), fun d ↦ Subtype.ext (Nat.sub_add_cancel d.2)⟩
  rw [← e.tsum_eq]
  have hshift : Summable (fun m : ℕ ↦ ((m + (M + 1) : ℕ) : ℝ) ^ (-α)) :=
    (summable_nat_add_iff (M + 1)).mpr hsum
  dsimp [e]; rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hshift, ← ofReal_one_half]
  exact ENNReal.ofReal_le_ofReal (hK₀ (M + 1) (by omega)).le

private lemma tsum_admissible_prod_rpow_le {α : ℝ} (hα : 1 < α) {M : ℕ} (hM : 2 ≤ M)
    (hM_tail : (∑' d : {d : ℕ // M + 1 ≤ d}, ENNReal.ofReal ((d.1 : ℝ) ^ (-α))) ≤ 1 / 2) {j : ℕ} :
    (∑' σ : {σ : Fin j → ℕ // IsEngelAdmissibleFin j σ},
        ∏ i : Fin j, ENNReal.ofReal ((σ.1 i : ℝ) ^ (-α))) ≤
      ENNReal.ofReal (((j + M : ℕ) : ℝ) ^ (M + 1) * (1 / 2 : ℝ) ^ j) := by
  let TailElem := {d : ℕ // M + 1 ≤ d}
  let Pref (k : ℕ) := {τ : Fin k → ℕ // τ ∈ engelBoundedTuples k M}
  let Strat := Σ k : Fin (j + 1), Pref k.1 × (Fin (j - k.1) → TailElem)
  let W : Strat → ℝ≥0∞ := fun p ↦ (∏ r : Fin p.1.1, ENNReal.ofReal ((p.2.1.1 r : ℝ) ^ (-α))) *
    (∏ r : Fin (j - p.1.1), ENNReal.ofReal (((p.2.2 r).1 : ℝ) ^ (-α)))
  let cut : {σ : Fin j → ℕ // IsEngelAdmissibleFin j σ} → Fin (j + 1) := fun σ ↦
    ⟨(Finset.univ.filter (fun i : Fin j ↦ σ.1 i ≤ M)).card,
      Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin j))⟩
  let Φ : {σ : Fin j → ℕ // IsEngelAdmissibleFin j σ} → Strat := fun σ ↦
    let k := cut σ; have hσ := isEngelAdmissibleFin_iff.mp σ.2
    ⟨k, ⟨⟨fun r ↦ σ.1 ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.lt_succ_iff.mp k.2)⟩, by
      rw [mem_engelBoundedTuples]
      exact ⟨fun r ↦ ⟨hσ.1 _, (le_iff_lt_card_filter_of_monotone hσ.2 _).mpr r.2⟩,
        fun a b hab ↦ hσ.2 (Fin.mk_le_mk.mpr hab)⟩⟩,
      fun r ↦ ⟨σ.1 ⟨k.1 + r.1, by omega⟩, by
        have hnot : ¬ σ.1 ⟨k.1 + r.1, by omega⟩ ≤ M := by
          rw [le_iff_lt_card_filter_of_monotone hσ.2]; change ¬ k.1 + r.1 < k.1; omega
        omega⟩⟩⟩
  let Ψ : Strat → (Fin j → ℕ) := fun p i ↦
    if h : i.1 < p.1.1 then p.2.1.1 ⟨i.1, h⟩ else (p.2.2 ⟨i.1 - p.1.1, by omega⟩).1
  have hΨ : ∀ σ, Ψ (Φ σ) = σ.1 := fun σ ↦ funext fun i ↦ by
    dsimp [Ψ, Φ]; split_ifs with h
    · rfl
    · exact congrArg σ.1 (Fin.ext (Nat.add_sub_of_le (Nat.not_lt.mp h)))
  have hΦ_inj : Function.Injective Φ := fun σ₁ σ₂ h ↦ Subtype.ext (by rw [← hΨ σ₁, ← hΨ σ₂, h])
  have hW_eq : ∀ σ, (∏ i : Fin j, ENNReal.ofReal ((σ.1 i : ℝ) ^ (-α))) = W (Φ σ) := fun σ ↦ by
    have hadd : (cut σ).1 + (j - (cut σ).1) = j := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (cut σ).2)
    rw [← (finCongr hadd).prod_comp (fun i : Fin j ↦ ENNReal.ofReal ((σ.1 i : ℝ) ^ (-α))),
      Fin.prod_univ_add]; rfl
  simp_rw [hW_eq]
  have hstep1 : (∑' p : Strat, W p) ≤
      ∑ _k : Fin (j + 1), (((j + M) ^ M : ℕ) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ j := by
    rw [tsum_sigma', tsum_fintype]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_le : k.1 ≤ j := Nat.lt_succ_iff.mp k.2
    rw [tsum_prod', tsum_fintype]
    have hinner : ∀ τ : Pref k.1, (∑' ρ : (Fin (j - k.1) → TailElem), W ⟨k, (τ, ρ)⟩) =
        (∏ r : Fin k.1, ENNReal.ofReal ((τ.1 r : ℝ) ^ (-α))) *
          (∑' d : TailElem, ENNReal.ofReal ((d.1 : ℝ) ^ (-α))) ^ (j - k.1) := fun τ ↦ by
      dsimp only [W]
      exact ENNReal.tsum_mul_left.trans <|
        congrArg ((∏ r : Fin k.1, ENNReal.ofReal ((τ.1 r : ℝ) ^ (-α))) * ·) <|
          tsum_fin_pi_prod (j - k.1) (fun d : TailElem ↦ ENNReal.ofReal ((d.1 : ℝ) ^ (-α)))
    simp_rw [hinner]; rw [← Finset.sum_mul]
    have hpref : (∑ τ : Pref k.1, ∏ r : Fin k.1, ENNReal.ofReal ((τ.1 r : ℝ) ^ (-α))) ≤
        (((j + M) ^ M : ℕ) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ k.1 := by
      have hterm : ∀ τ : Pref k.1,
          (∏ r : Fin k.1, ENNReal.ofReal ((τ.1 r : ℝ) ^ (-α))) ≤ (1 / 2 : ℝ≥0∞) ^ k.1 := fun τ ↦ by
        have hτ := (mem_engelBoundedTuples.mp τ.2).1
        refine (Finset.prod_le_prod (g := fun _ ↦ (1 / 2 : ℝ≥0∞)) fun r _ ↦ ?_).trans_eq (by simp)
        have h2r : (2 : ℝ) ≤ (τ.1 r : ℝ) := by exact_mod_cast (hτ r).1
        have hrpow : (τ.1 r : ℝ) ^ (-α) ≤ 1 / 2 :=
          (Real.rpow_le_rpow_of_nonpos zero_lt_two h2r (by linarith)).trans
            ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : -α ≤ -1)).trans_eq
              (by norm_num))
        exact (ENNReal.ofReal_le_ofReal hrpow).trans_eq ofReal_one_half
      calc
        _ ≤ ∑ _τ : Pref k.1, (1 / 2 : ℝ≥0∞) ^ k.1 := Finset.sum_le_sum fun τ _ ↦ hterm τ
        _ = ((engelBoundedTuples k.1 M).card : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ k.1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ ≤ (((j + M) ^ M : ℕ) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ k.1 := by
            gcongr; exact_mod_cast card_engelBoundedTuples_le_pow hk_le hM
    exact (mul_le_mul' hpref (pow_le_pow_left' hM_tail (j - k.1))).trans_eq
      (by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hk_le])
  refine (tsum_comp_le_tsum_of_injective hΦ_inj W).trans (hstep1.trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hnat : (j + 1) * (j + M) ^ M ≤ (j + M) ^ (M + 1) := by
    rw [Nat.pow_succ']; exact Nat.mul_le_mul_right ((j + M) ^ M) (by omega)
  have h1 : ((j + 1 : ℕ) : ℝ≥0∞) * (((j + M) ^ M : ℕ) : ℝ≥0∞) ≤
      (((j + M) ^ (M + 1) : ℕ) : ℝ≥0∞) := by exact_mod_cast hnat
  have h2 : (((j + M) ^ (M + 1) : ℕ) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ j =
      ENNReal.ofReal (((j + M : ℕ) : ℝ) ^ (M + 1) * (1 / 2 : ℝ) ^ j) := by
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 1 / 2) j, ofReal_one_half]
    congr 1; norm_cast
  exact (mul_le_mul' h1 le_rfl).trans_eq h2

private lemma summable_fastCover_majorant (s : ℝ) (M : ℕ) :
    Summable (fun j : ℕ ↦ (2 : ℝ) ^ s * (((j + M : ℕ) : ℝ) ^ (M + 1) * (1 / 2 : ℝ) ^ j)) := by
  have hbase : Summable (fun k : ℕ ↦ (k : ℝ) ^ (M + 1) * (1 / 2 : ℝ) ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one (M + 1) (by norm_num)
  have hshift : Summable (fun j : ℕ ↦ ((j + M : ℕ) : ℝ) ^ (M + 1) * (1 / 2 : ℝ) ^ (j + M)) :=
    (summable_nat_add_iff M).mpr hbase
  have h2M : (2 : ℝ) ^ M * (1 / 2 : ℝ) ^ M = 1 := by rw [← mul_pow]; norm_num
  refine (hshift.mul_left ((2 : ℝ) ^ s * (2 : ℝ) ^ M)).congr fun j ↦ ?_
  calc (2 : ℝ) ^ s * (2 : ℝ) ^ M * (((j + M : ℕ) : ℝ) ^ (M + 1) * (1 / 2 : ℝ) ^ (j + M))
      = (2 : ℝ) ^ s * (((j + M : ℕ) : ℝ) ^ (M + 1) * (1 / 2 : ℝ) ^ j) *
          ((2 : ℝ) ^ M * (1 / 2 : ℝ) ^ M) := by rw [pow_add]; ring
    _ = (2 : ℝ) ^ s * (((j + M : ℕ) : ℝ) ^ (M + 1) * (1 / 2 : ℝ) ^ j) := by rw [h2M, mul_one]

private lemma dimH_engelFastGrowthSet_le_ofReal {φ : ℕ → ℝ} {N : ℕ}
    (hφ : ∀ n ≥ 1, 2 ≤ φ n) (hN : 1 ≤ N) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlt : (engelFastGrowthBase φ)⁻¹ < ENNReal.ofReal s) :
    dimH (engelFastGrowthSet φ N) ≤ ENNReal.ofReal s := by
  have hinv_lt : ENNReal.ofReal (1 / s) < engelFastGrowthBase φ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hs0, ← ENNReal.inv_lt_inv, inv_inv]; exact hlt
  have h1s_gt1 : 1 < 1 / s := (one_lt_div hs0).mpr hs1
  have hex_B' : ∃ B' : ℝ, 1 / s < B' ∧ ENNReal.ofReal B' < engelFastGrowthBase φ := by
    rcases eq_top_or_lt_top (engelFastGrowthBase φ) with htop | hlt_top
    · exact ⟨1 / s + 1, by linarith, htop ▸ ENNReal.ofReal_lt_top⟩
    · set b := (engelFastGrowthBase φ).toReal
      have hb_eq : engelFastGrowthBase φ = ENNReal.ofReal b :=
        (ENNReal.ofReal_toReal hlt_top.ne).symm
      have h1s_lt_b : 1 / s < b := by
        by_contra! hge; exact (hb_eq ▸ hinv_lt).not_ge (ENNReal.ofReal_le_ofReal hge)
      exact ⟨(1 / s + b) / 2, by linarith,
        hb_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)⟩
  obtain ⟨B', h1s_B', hB'_lt⟩ := hex_B'
  set B'' : ℝ := (1 / s + B') / 2
  have h1s_B'' : 1 / s < B'' := by dsimp [B'']; linarith
  have hB''_gt1 : 1 < B'' := h1s_gt1.trans h1s_B''
  have hBB : B'' < B' := by dsimp [B'']; linarith
  set α : ℝ := B'' * s
  have hα_gt1 : 1 < α := by
    have h := mul_lt_mul_of_pos_right h1s_B'' hs0; rwa [one_div, inv_mul_cancel₀ hs0.ne'] at h
  obtain ⟨M, hM, hM_tail⟩ := exists_tail_rpow_tsum_le_half hα_gt1
  set S := engelFastGrowthSet φ N
  let ι : ℕ → Type := fun n ↦
    Σ j : {j : ℕ // max 1 n ≤ j}, {σ : Fin j.1 → ℕ // IsEngelAdmissibleFin j.1 σ}
  let t : ∀ n : ℕ, ι n → Set ℝ := fun _ i ↦ fastCoverInterval B'' i.1.1 i.2.1
  set q2 : ℝ := (2 : ℝ) ^ (-B'')
  have hq2_nonneg : 0 ≤ q2 := by positivity
  have hq2_lt1 : q2 < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let r : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (2 * q2 ^ n)
  have hr_zero : Filter.Tendsto r Filter.atTop (nhds 0) := by
    have hreal : Filter.Tendsto (fun n : ℕ ↦ 2 * q2 ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq2_nonneg hq2_lt1)
    simpa [Function.comp_def, r] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  have ht_diam : ∀ᶠ n : ℕ in Filter.atTop, ∀ i : ι n, Metric.ediam (t n i) ≤ r n :=
    Filter.Eventually.of_forall fun n ⟨⟨_, hnj⟩, ⟨_, hσ⟩⟩ ↦
      ((ediam_fastCoverInterval_bounds hB''_gt1 hσ).2).trans <| ENNReal.ofReal_le_ofReal <|
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hq2_nonneg hq2_lt1.le ((le_max_right 1 n).trans hnj)) zero_le_two
  have ht_cov : ∀ᶠ n : ℕ in Filter.atTop, S ⊆ ⋃ i : ι n, t n i :=
    Filter.Eventually.of_forall fun n x hx ↦ by
      obtain ⟨j, hj, hgt⟩ := exists_engelDigit_gt_prod_rpow hφ hN hB''_gt1 hBB hB'_lt hx (max 1 n)
      have hirr := irrational_of_mem_engelFastGrowthSet hN
        (fun k hk ↦ by linarith [hφ k (hN.trans hk)]) hx
      obtain ⟨hadm, hmem⟩ := mem_fastCoverInterval_of_gt_prod_rpow hB''_gt1 hx.1 hirr hgt
      exact Set.mem_iUnion.mpr ⟨⟨⟨j, hj⟩, ⟨_, hadm⟩⟩, hmem⟩
  have hmeas_le :=
    MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum s S r hr_zero t ht_diam ht_cov
  set g : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ s * (((j + M : ℕ) : ℝ) ^ (M + 1) * (1 / 2 : ℝ) ^ j)
  have hg_nonneg : ∀ j, 0 ≤ g j := fun j ↦ by dsimp [g]; positivity
  have hg_sum : Summable g := summable_fastCover_majorant s M
  have htsum_bound : ∀ᶠ n : ℕ in Filter.atTop,
      (∑' i : ι n, Metric.ediam (t n i) ^ s) ≤ ENNReal.ofReal (∑' m : ℕ, g (m + n)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    rw [tsum_sigma']
    let e : ℕ ≃ {j : ℕ // max 1 n ≤ j} :=
      ⟨fun m ↦ ⟨m + n, (max_eq_right hn1).symm ▸ Nat.le_add_left n m⟩, fun j ↦ j.1 - n,
        fun m ↦ Nat.add_sub_cancel m n,
        fun j ↦ Subtype.ext (Nat.sub_add_cancel ((le_max_right 1 n).trans j.2))⟩
    rw [← e.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun m ↦ hg_nonneg (m + n))
      ((summable_nat_add_iff n).mpr hg_sum)]
    refine tsum_le_tsum fun m ↦ ?_
    set j := m + n
    have hterm : ∀ σ : {σ : Fin j → ℕ // IsEngelAdmissibleFin j σ},
        Metric.ediam (fastCoverInterval B'' j σ.1) ^ s ≤
          ENNReal.ofReal ((2 : ℝ) ^ s) * ∏ i : Fin j, ENNReal.ofReal ((σ.1 i : ℝ) ^ (-α)) := by
      intro σ
      have hd1 := (ediam_fastCoverInterval_bounds hB''_gt1 σ.2).1
      have hσ2 := (isEngelAdmissibleFin_iff.mp σ.2).1
      have hP_pos : 0 < ∏ i : Fin j, (σ.1 i : ℝ) :=
        Finset.prod_pos fun i _ ↦ by have := hσ2 i; positivity
      refine (ENNReal.rpow_le_rpow hd1 hs0.le).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0.le,
        Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul hP_pos.le,
        show -B'' * s = -α by dsimp [α]; ring, ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [fin_prod_rpow _ (fun i ↦ Nat.cast_nonneg _) (-α),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
    exact ((tsum_le_tsum hterm).trans_eq ENNReal.tsum_mul_left).trans <|
      (mul_le_mul' le_rfl (tsum_admissible_prod_rpow_le hα_gt1 hM hM_tail)).trans_eq
        (ENNReal.ofReal_mul (by positivity)).symm
  have htail_zero : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (∑' m : ℕ, g (m + n)))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_tsum_nat_add_zero hg_sum)
  have hH_zero : μH[s] S = 0 := le_antisymm
    (hmeas_le.trans ((Filter.liminf_le_liminf htsum_bound).trans_eq htail_zero.liminf_eq)) zero_le
  let snn : ℝ≥0 := ⟨s, hs0.le⟩
  have hsnn : (snn : ℝ≥0∞) = ENNReal.ofReal s := (ENNReal.ofReal_coe_nnreal).symm
  rw [← hsnn]; refine dimH_le_of_hausdorffMeasure_ne_top ?_
  rw [show (snn : ℝ) = s from rfl, hH_zero]; exact ENNReal.zero_ne_top

private lemma dimH_engelFastGrowthSet_le_of_two_le {φ : ℕ → ℝ} {N : ℕ}
    (hφ : ∀ n ≥ 1, 2 ≤ φ n) (hN : 1 ≤ N) :
    dimH (engelFastGrowthSet φ N) ≤ (engelFastGrowthBase φ)⁻¹ := by
  have hdim_le1 : dimH (engelFastGrowthSet φ N) ≤ 1 := by
    rw [← Real.dimH_segment (x := (0 : ℝ)) (y := 1) zero_ne_one, segment_eq_Icc zero_le_one]
    exact dimH_mono fun x hx ↦ Set.Ioo_subset_Icc_self (engelFastGrowthSet_subset_Ioo φ N hx)
  refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
  rcases le_or_gt 1 z with hz1 | hz_lt1
  · exact hdim_le1.trans hz1
  · have hz_pos : 0 < z := zero_le.trans_lt hz
    have hz_ne_top : z ≠ ⊤ := (hz_lt1.trans_le le_top).ne
    have hs0 : 0 < z.toReal := ENNReal.toReal_pos hz_pos.ne' hz_ne_top
    have hs1 : z.toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal hz_ne_top ENNReal.one_ne_top).mpr hz_lt1
    have hz_eq : ENNReal.ofReal z.toReal = z := ENNReal.ofReal_toReal hz_ne_top
    rw [← hz_eq] at hz ⊢
    exact dimH_engelFastGrowthSet_le_ofReal hφ hN hs0 hs1 hz

/-! ### 4. Main Hausdorff dimension theorems -/

/-- When `2 ≤ φ n` for all `n ≥ 1` and `1 ≤ N`, the Hausdorff dimension of
`Real.engelFastGrowthSet φ N` equals `(engelFastGrowthBase φ)⁻¹`. -/
theorem dimH_engelFastGrowthSet_of_two_le {φ : ℕ → ℝ} {N : ℕ}
    (hφ : ∀ n ≥ 1, 2 ≤ φ n) (hN : 1 ≤ N) :
    dimH (engelFastGrowthSet φ N) = (engelFastGrowthBase φ)⁻¹ :=
  le_antisymm (dimH_engelFastGrowthSet_le_of_two_le hφ hN)
    (le_dimH_engelFastGrowthSet_of_two_le hφ hN)

/-- For any positive threshold `φ : ℕ → ℝ` (`0 < φ n` for all `n ≥ 1`) and `1 ≤ N`, the Hausdorff
dimension of `Real.engelFastGrowthSet φ N` equals
`(engelFastGrowthBase (fun n ↦ max 2 (φ n)))⁻¹`. -/
theorem dimH_engelFastGrowthSet_of_pos {φ : ℕ → ℝ} {N : ℕ}
    (hφ : ∀ n ≥ 1, 0 < φ n) (hN : 1 ≤ N) :
    dimH (engelFastGrowthSet φ N) = (engelFastGrowthBase (fun n ↦ max 2 (φ n)))⁻¹ := by
  rw [engelFastGrowthSet_eq_max_two hN (fun n hn ↦ hφ n (hN.trans hn)),
    dimH_engelFastGrowthSet_of_two_le (fun _ _ ↦ le_max_left 2 _) hN]

/-- Sharp Hausdorff dimension formula when `1 < φ n` for all `n ≥ 1` and `1 ≤ N`:
`dimH (engelFastGrowthSet φ N) = (max 1 (engelFastGrowthBase φ))⁻¹`. -/
theorem dimH_engelFastGrowthSet_of_one_lt {φ : ℕ → ℝ} {N : ℕ}
    (hφ : ∀ n ≥ 1, 1 < φ n) (hN : 1 ≤ N) :
    dimH (engelFastGrowthSet φ N) = (max 1 (engelFastGrowthBase φ))⁻¹ := by
  rw [dimH_engelFastGrowthSet_of_pos (fun n hn ↦ zero_lt_one.trans (hφ n hn)) hN,
    engelFastGrowthBase_max_two_of_eventually_gt_one ((Filter.eventually_ge_atTop 1).mono hφ)]

/-- When `φ(n)` is eventually bounded below by a constant `c > 1` and `1 ≤ N`, the Hausdorff
dimension of `Real.engelFastGrowthSet φ N` equals `(engelFastGrowthBase φ)⁻¹`. -/
theorem dimH_engelFastGrowthSet_of_eventually_ge {φ : ℕ → ℝ} {N : ℕ} {c : ℝ}
    (hc : 1 < c) (hφ : ∀ᶠ n in Filter.atTop, c ≤ φ n) (hN : 1 ≤ N) :
    dimH (engelFastGrowthSet φ N) = (engelFastGrowthBase φ)⁻¹ := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hφ
  set φ' : ℕ → ℝ := fun n ↦ if N ≤ n then max 2 (φ n) else 2
  have hset_eq : engelFastGrowthSet φ N = engelFastGrowthSet φ' N := by
    ext x; constructor
    · intro hx
      have hirr := irrational_of_eventually_pos_engelDigit hx.1 (hN.trans (le_max_left N N₀))
        fun n hn ↦ by
          linarith [hc, hN₀ n ((le_max_right N N₀).trans hn), hx.2 n ((le_max_left N N₀).trans hn)]
      have hall2 := (irrational_iff_forall_two_le_engelDigit hx.1).mp hirr
      refine ⟨hx.1, fun n hn ↦ ?_⟩; simp only [φ', hn, ↓reduceIte]
      exact max_le (by exact_mod_cast hall2 n (hN.trans hn)) (hx.2 n hn)
    · refine fun hx ↦ ⟨hx.1, fun n hn ↦ ?_⟩
      have h := hx.2 n hn; simp only [φ', hn, ↓reduceIte] at h
      exact (le_max_right 2 (φ n)).trans h
  have hφ'_two : ∀ n ≥ 1, 2 ≤ φ' n := fun _ _ ↦ by dsimp [φ']; split_ifs <;> simp
  have hbase_eq : engelFastGrowthBase φ' = engelFastGrowthBase φ := by
    have hev_eq : ∀ᶠ n in Filter.atTop, φ' n = max 2 (φ n) := by
      filter_upwards [Filter.eventually_ge_atTop N] with n hn; simp [φ', hn]
    rw [engelFastGrowthBase_congr_eventually hev_eq,
      engelFastGrowthBase_max_two_of_eventually_gt_one (hφ.mono fun _ hn ↦ hc.trans_le hn),
      max_eq_right (one_le_engelFastGrowthBase_of_eventually_ge hc hφ)]
  rw [hset_eq, dimH_engelFastGrowthSet_of_two_le hφ'_two hN, hbase_eq]

/-- When `φ(n) → ∞` as `n → ∞` and `1 ≤ N`, the Hausdorff dimension of
`Real.engelFastGrowthSet φ N` equals `(engelFastGrowthBase φ)⁻¹`. -/
theorem dimH_engelFastGrowthSet_of_tendsto_atTop {φ : ℕ → ℝ} {N : ℕ}
    (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop) (hN : 1 ≤ N) :
    dimH (engelFastGrowthSet φ N) = (engelFastGrowthBase φ)⁻¹ :=
  dimH_engelFastGrowthSet_of_eventually_ge one_lt_two (hφ.eventually_ge_atTop 2) hN

/-! ### 5. Counterexample to unguarded `φ : ℕ → ℝ⁺` when `B < 1` -/

/-- Explicit sequence `φ(n) = exp(exp(-n))` witnessing that `dimH (engelFastGrowthSet φ 1)` differs
from `(engelFastGrowthBase φ)⁻¹` when `φ : ℕ → ℝ` satisfies `1 < φ n` for all `n` (so both `φ n`
and `log (φ n)` are strictly positive everywhere) while `engelFastGrowthBase φ < 1`. -/
noncomputable def engelFastGrowthCounterexample (n : ℕ) : ℝ :=
  Real.exp (Real.exp (-(n : ℝ)))

/-- Definitional unfolding of `Real.engelFastGrowthCounterexample`. -/
theorem engelFastGrowthCounterexample_def (n : ℕ) :
    engelFastGrowthCounterexample n = Real.exp (Real.exp (-(n : ℝ))) := rfl

/-- Every term of `Real.engelFastGrowthCounterexample` is strictly greater than `1` (hence both
`0 < φ n` and `0 < log (φ n)` hold for all `n : ℕ`). -/
theorem one_lt_engelFastGrowthCounterexample (n : ℕ) :
    1 < engelFastGrowthCounterexample n := by
  rw [engelFastGrowthCounterexample_def, Real.one_lt_exp_iff]; exact Real.exp_pos _

/-- The iterated-logarithm growth base of `Real.engelFastGrowthCounterexample` equals `e⁻¹ < 1`. -/
theorem engelFastGrowthBase_engelFastGrowthCounterexample :
    engelFastGrowthBase engelFastGrowthCounterexample = ENNReal.ofReal (Real.exp (-1)) := by
  rw [engelFastGrowthBase_def]
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ((Real.log (Real.log (engelFastGrowthCounterexample n)) / (n : ℝ) : ℝ) : EReal) =
        ((-1 : ℝ) : EReal) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [engelFastGrowthCounterexample_def, Real.log_exp, Real.log_exp, neg_div, div_self hn_ne]
  rw [Filter.limsup_congr hev, Filter.limsup_const, EReal.exp_coe]

/-- The fast-growth set associated with `Real.engelFastGrowthCounterexample` has Hausdorff
dimension `1`. -/
theorem dimH_engelFastGrowthSet_engelFastGrowthCounterexample :
    dimH (engelFastGrowthSet engelFastGrowthCounterexample 1) = 1 := by
  rw [dimH_engelFastGrowthSet_of_one_lt (fun n _ ↦ one_lt_engelFastGrowthCounterexample n) le_rfl,
    engelFastGrowthBase_engelFastGrowthCounterexample]
  have hle : ENNReal.ofReal (Real.exp (-1)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by norm_num))
  rw [max_eq_left hle, inv_one]

/-- For `Real.engelFastGrowthCounterexample`, `dimH (engelFastGrowthSet φ 1) = 1` does not equal
`(engelFastGrowthBase φ)⁻¹ = e`. -/
theorem dimH_engelFastGrowthSet_engelFastGrowthCounterexample_ne :
    dimH (engelFastGrowthSet engelFastGrowthCounterexample 1) ≠
      (engelFastGrowthBase engelFastGrowthCounterexample)⁻¹ := by
  rw [dimH_engelFastGrowthSet_engelFastGrowthCounterexample,
    engelFastGrowthBase_engelFastGrowthCounterexample,
    ← ENNReal.ofReal_inv_of_pos (Real.exp_pos (-1)), ← Real.exp_neg, neg_neg]
  have hlt : (1 : ℝ≥0∞) < ENNReal.ofReal (Real.exp 1) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos 1)).mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  exact hlt.ne

end Papers.arxiv_2104_13006

end
