module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "On
   Erd\H{o}s's Method for Bounding the Partition Function", arXiv:2101.11542,
   https://arxiv.org/abs/2101.11542. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11542.Defs
public import Papers.arxiv_2101_11542.AnalyticEstimates

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Erdős-Method Upper Bounds for Shifted and Residue-Class Partitions

This module completes, under standard Lean axioms, the formalization of Asaf Cohen Antonir and
Asaf Shapira, *On Erdős's Method for Bounding the Partition Function* (`arXiv:2101.11542`).
Combining the double-counting recurrence and residue-class decompositions from `Defs` with the
analytic kernel estimates, square-root concavity inequality, and Basel series evaluation from
`AnalyticEstimates`, we prove the shifted generating-series identity, the exponential moment bound
on $A^+(m, R)$, the main upper bound on $p_{A^+}(n)$, Erdős's classical bound on the unrestricted
partition function $p(n)$, Nathanson's explicit and $(1 + o(1))$ asymptotic upper bounds on
$p_A(n)$, and non-degenerate intended-domain witnesses.

## Main declarations

* `Papers.arxiv_2101_11542.summable_mul_pow_shiftedSingleResidueParts`: summability of
  $\sum_{a \in A_r^+} a t^a$ for $1 \le m$, $r < m$, and $0 < t < 1$.
* `Papers.arxiv_2101_11542.tsum_mul_pow_shiftedSingleResidueParts`: closed-form identity
  $\sum_{a \in A_r^+} a t^a = ((r + m) t^{r + m} - r t^{2m + r}) / (1 - t^m)^2$.
* `Papers.arxiv_2101_11542.summable_mul_pow_shiftedResidueParts`: summability of
  $\sum_{a \in A^+} a t^a$ for $1 \le m$, $R \subseteq \{0, \dots, m - 1\}$, and $0 < t < 1$.
* `Papers.arxiv_2101_11542.tsum_mul_pow_shiftedResidueParts`: closed-form generating-series
  identity $\sum_{a \in A^+} a t^a =
  \sum_{r \in R} ((r + m) t^{r + m} - r t^{2m + r}) / (1 - t^m)^2$.
* `Papers.arxiv_2101_11542.summable_mul_exp_neg_shiftedResidueParts`: summability of
  $\sum_{a \in A^+} a e^{-a x}$ for $x > 0$.
* `Papers.arxiv_2101_11542.tsum_mul_exp_neg_shiftedResidueParts_le`: exponential moment upper
  bound $\sum_{a \in A^+} a e^{-a x} \le |R| / (m x^2)$ for $x > 0$.
* `Papers.arxiv_2101_11542.restrictedCount_shiftedResidueParts_le_exp`: exponential upper bound
  $p_{A^+}(n) \le \exp(\pi \sqrt{2 n |R| / (3 m)})$.
* `Papers.arxiv_2101_11542.log_restrictedCount_shiftedResidueParts_le_of_pos`: logarithmic upper
  bound $\log p_{A^+}(n) \le \pi \sqrt{2 n |R| / (3 m)}$ when $p_{A^+}(n) > 0$.
* `Papers.arxiv_2101_11542.log_restrictedCount_shiftedResidueParts_le`: unconditional
  logarithmic upper bound $\log p_{A^+}(n) \le \pi \sqrt{2 n |R| / (3 m)}$ for all $n$.
* `Papers.arxiv_2101_11542.card_partition_le_exp`: Erdős's classical exponential upper bound
  $p(n) \le \exp(\pi \sqrt{2 n / 3})$.
* `Papers.arxiv_2101_11542.log_card_partition_le`: Erdős's classical logarithmic upper bound
  $\log p(n) \le \pi \sqrt{2 n / 3}$.
* `Papers.arxiv_2101_11542.restrictedCount_residueParts_le_pow_mul_exp`: explicit
  polynomial-times-exponential upper bound
  $p_A(n) \le (n + 1)^{|R| + 1} \exp(\pi \sqrt{2 n |R| / (3 m)})$.
* `Papers.arxiv_2101_11542.log_restrictedCount_residueParts_le_add_of_pos`: explicit logarithmic
  upper bound $\log p_A(n) \le (|R| + 1) \log(n + 1) + \pi \sqrt{2 n |R| / (3 m)}$ when
  $p_A(n) > 0$.
* `Papers.arxiv_2101_11542.log_restrictedCount_residueParts_le_add`: explicit logarithmic upper
  bound $\log p_A(n) \le (|R| + 1) \log(n + 1) + \pi \sqrt{2 n |R| / (3 m)}$ for all $n$.
* `Papers.arxiv_2101_11542.exists_tendsto_zero_log_restrictedCount_residueParts_le`: Nathanson's
  $(1 + o(1))$ asymptotic upper bound with an explicit vanishing error sequence $E_n \to 0$.
* `Papers.arxiv_2101_11542.eventually_log_restrictedCount_residueParts_le`: eventual
  $(1 + \varepsilon)$ logarithmic upper bound on $p_A(n)$ for every $\varepsilon > 0$.
* `Papers.arxiv_2101_11542.eventually_restrictedCount_residueParts_le_exp`: eventual
  $(1 + \varepsilon)$ exponential upper bound on $p_A(n)$ for every $\varepsilon > 0$.
* `Papers.arxiv_2101_11542.pos_restrictedCount_shiftedResidueParts_mul` and
  `Papers.arxiv_2101_11542.pos_restrictedCount_residueParts_mul`: infinite families of positive
  values $p_{A^+}(k(r + m)) \ge 1$ and $p_A(k(r + m)) \ge 1$ for $r \in R$.
* `Papers.arxiv_2101_11542.intendedDomain_witness_mod_four`: concrete non-degenerate
  multi-residue witness ($m = 4$, $R = \{0, 1\}$, $n = 8$) verifying $1 < p_{A^+}(8) < p_A(8)$ and
  $0 < \log p_{A^+}(8) \le \pi \sqrt{2 \cdot 8 \cdot |R| / (3 \cdot 4)}$.

## Source correspondence

* Section 1, Equation `(1)` (``, `main.tex`, lines 149–151 and Footnote 2):
  `card_partition_le_exp`, `log_card_partition_le`.
* Section 1, Equation `(2)` (``, `main.tex`, lines 155–157 and 169–176):
  `restrictedCount_residueParts_le_pow_mul_exp`,
  `log_restrictedCount_residueParts_le_add_of_pos`,
  `log_restrictedCount_residueParts_le_add`,
  `exists_tendsto_zero_log_restrictedCount_residueParts_le`,
  `eventually_log_restrictedCount_residueParts_le`,
  `eventually_restrictedCount_residueParts_le_exp`.
* Section 1, Theorem 1 (``, `main.tex`, lines 165–167) and Section 2, inductive
  proof (`main.tex`, lines 232–241): `restrictedCount_shiftedResidueParts_le_exp`,
  `log_restrictedCount_shiftedResidueParts_le_of_pos`,
  `log_restrictedCount_shiftedResidueParts_le`,
  `pos_restrictedCount_shiftedResidueParts_mul`, `pos_restrictedCount_residueParts_mul`,
  `intendedDomain_witness_mod_four`.
* Section 2, Equation `(3)` (``, `main.tex`, lines 186–194):
  `summable_mul_pow_shiftedSingleResidueParts`, `tsum_mul_pow_shiftedSingleResidueParts`,
  `summable_mul_pow_shiftedResidueParts`, `tsum_mul_pow_shiftedResidueParts`.
* Section 2, Equation `(5)` (``, `main.tex`, lines 216–219):
  `summable_mul_exp_neg_shiftedResidueParts`, `tsum_mul_exp_neg_shiftedResidueParts_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_11542

open scoped Finset

/-! ### Shifted Generating-Series Identities -/

/-- Summability of the weighted power series $\sum_{a \in A_r^+} a t^a$ over a single shifted
residue class $A_r^+$ for $1 \le m$, $r < m$, and $0 < t < 1$. -/
theorem summable_mul_pow_shiftedSingleResidueParts {m r : ℕ} {t : ℝ} (hm : 1 ≤ m) (hr : r < m)
    (ht0 : 0 < t) (ht1 : t < 1) :
    Summable (fun a : shiftedSingleResidueParts m r ↦ ((a : ℕ) : ℝ) * t ^ (a : ℕ)) := by
  rw [← (shiftedSingleResiduePartsEquiv hr).summable_iff]
  simpa only [Function.comp_def, shiftedSingleResiduePartsEquiv_apply_coe] using
    summable_shiftedSingleResidue_term hm ht0 ht1

/-- Closed-form evaluation of $\sum_{a \in A_r^+} a t^a$ for $1 \le m$, $r < m$, and
$0 < t < 1$. -/
theorem tsum_mul_pow_shiftedSingleResidueParts {m r : ℕ} {t : ℝ} (hm : 1 ≤ m) (hr : r < m)
    (ht0 : 0 < t) (ht1 : t < 1) :
    (∑' a : shiftedSingleResidueParts m r, ((a : ℕ) : ℝ) * t ^ (a : ℕ)) =
      ((r + m : ℝ) * t ^ (r + m) - (r : ℝ) * t ^ (2 * m + r)) / (1 - t ^ m) ^ 2 := by
  rw [← (shiftedSingleResiduePartsEquiv hr).tsum_eq]
  simpa only [shiftedSingleResiduePartsEquiv_apply_coe] using
    tsum_shiftedSingleResidue_term hm ht0 ht1

/-- Summability of the weighted power series $\sum_{a \in A^+} a t^a$ over $A^+(m, R)$ for
$1 \le m$, $R \subseteq \{0, \dots, m - 1\}$, and $0 < t < 1$. -/
theorem summable_mul_pow_shiftedResidueParts {m : ℕ} {R : Finset ℕ} {t : ℝ} (hm : 1 ≤ m)
    (hR : R ⊆ Finset.range m) (ht0 : 0 < t) (ht1 : t < 1) :
    Summable (fun a : shiftedResidueParts m R ↦ ((a : ℕ) : ℝ) * t ^ (a : ℕ)) := by
  rw [← (shiftedResiduePartsEquiv hR).summable_iff]
  have hnonneg :
      0 ≤ (fun rk : R × ℕ ↦
        (((shiftedResiduePartsEquiv hR rk : shiftedResidueParts m R) : ℕ) : ℝ) *
          t ^ ((shiftedResiduePartsEquiv hR rk : shiftedResidueParts m R) : ℕ)) := by
    intro rk
    positivity
  refine (summable_prod_of_nonneg hnonneg).mpr ⟨fun r ↦ ?_, Summable.of_finite⟩
  simpa only [shiftedResiduePartsEquiv_apply_coe] using
    summable_shiftedSingleResidue_term (r := (r : ℕ)) hm ht0 ht1

/-- Closed-form identity $\sum_{a \in A^+} a t^a =
\sum_{r \in R} ((r + m) t^{r + m} - r t^{2m + r}) / (1 - t^m)^2$ for $1 \le m$,
$R \subseteq \{0, \dots, m - 1\}$, and $0 < t < 1$. -/
theorem tsum_mul_pow_shiftedResidueParts {m : ℕ} {R : Finset ℕ} {t : ℝ} (hm : 1 ≤ m)
    (hR : R ⊆ Finset.range m) (ht0 : 0 < t) (ht1 : t < 1) :
    (∑' a : shiftedResidueParts m R, ((a : ℕ) : ℝ) * t ^ (a : ℕ)) =
      ∑ r ∈ R, (((r + m : ℝ) * t ^ (r + m) - (r : ℝ) * t ^ (2 * m + r)) / (1 - t ^ m) ^ 2) := by
  let e := shiftedResiduePartsEquiv hR
  let f : shiftedResidueParts m R → ℝ := fun a ↦ ((a : ℕ) : ℝ) * t ^ (a : ℕ)
  have hsum_prod : Summable (f ∘ e) :=
    e.summable_iff.mpr (summable_mul_pow_shiftedResidueParts hm hR ht0 ht1)
  have hsum_fiber : ∀ r : R, Summable (fun k : ℕ ↦ (f ∘ e) (r, k)) := by
    intro r
    simpa only [Function.comp_def, f, e, shiftedResiduePartsEquiv_apply_coe] using
      summable_shiftedSingleResidue_term (r := (r : ℕ)) hm ht0 ht1
  rw [← e.tsum_eq]
  change (∑' rk : R × ℕ, (f ∘ e) rk) = _
  rw [hsum_prod.tsum_prod' hsum_fiber, tsum_fintype]
  have hinner : ∀ r : R,
      (∑' k : ℕ, (f ∘ e) (r, k)) =
        ((((r : ℕ) : ℝ) + (m : ℝ)) * t ^ ((r : ℕ) + m) -
          ((r : ℕ) : ℝ) * t ^ (2 * m + (r : ℕ))) / (1 - t ^ m) ^ 2 := by
    intro r
    simpa only [Function.comp_def, f, e, shiftedResiduePartsEquiv_apply_coe] using
      tsum_shiftedSingleResidue_term (r := (r : ℕ)) hm ht0 ht1
  simp_rw [hinner]
  exact Finset.sum_coe_sort R (fun r : ℕ ↦
    (((r + m : ℝ) * t ^ (r + m) - (r : ℝ) * t ^ (2 * m + r)) / (1 - t ^ m) ^ 2))

/-! ### Exponential Moment Upper Bound on Shifted Residue Classes -/

private theorem exp_neg_pow_eq (x : ℝ) (k : ℕ) :
    Real.exp (-x) ^ k = Real.exp (-(k : ℝ) * x) := by
  rw [← Real.exp_nat_mul]
  exact congrArg Real.exp (by ring)

/-- Summability of the exponential moment series $\sum_{a \in A^+} a e^{-a x}$ for $1 \le m$,
$R \subseteq \{0, \dots, m - 1\}$, and $x > 0$. -/
theorem summable_mul_exp_neg_shiftedResidueParts {m : ℕ} {R : Finset ℕ} {x : ℝ} (hm : 1 ≤ m)
    (hR : R ⊆ Finset.range m) (hx : 0 < x) :
    Summable (fun a : shiftedResidueParts m R ↦ ((a : ℕ) : ℝ) * Real.exp (-((a : ℕ) : ℝ) * x)) := by
  have ht0 : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have ht1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  refine (summable_mul_pow_shiftedResidueParts hm hR ht0 ht1).congr fun a ↦ ?_
  rw [exp_neg_pow_eq]

/-- Exponential moment upper bound $\sum_{a \in A^+} a e^{-a x} \le |R| / (m x^2)$ for $1 \le m$,
$R \subseteq \{0, \dots, m - 1\}$, and $x > 0$. -/
theorem tsum_mul_exp_neg_shiftedResidueParts_le {m : ℕ} {R : Finset ℕ} {x : ℝ} (hm : 1 ≤ m)
    (hR : R ⊆ Finset.range m) (hx : 0 < x) :
    (∑' a : shiftedResidueParts m R, ((a : ℕ) : ℝ) * Real.exp (-((a : ℕ) : ℝ) * x)) ≤
      (R.card : ℝ) / ((m : ℝ) * x ^ 2) := by
  let t : ℝ := Real.exp (-x)
  have ht0 : 0 < t := Real.exp_pos (-x)
  have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hrewrite :
      (fun a : shiftedResidueParts m R ↦ ((a : ℕ) : ℝ) * Real.exp (-((a : ℕ) : ℝ) * x)) =
        fun a : shiftedResidueParts m R ↦ ((a : ℕ) : ℝ) * t ^ (a : ℕ) := by
    ext a
    dsimp [t]
    rw [exp_neg_pow_eq]
  rw [hrewrite, tsum_mul_pow_shiftedResidueParts hm hR ht0 ht1]
  have hterm_le : ∀ r ∈ R,
      (((r + m : ℝ) * t ^ (r + m) - (r : ℝ) * t ^ (2 * m + r)) / (1 - t ^ m) ^ 2) ≤
        1 / ((m : ℝ) * x ^ 2) := by
    intro r hr
    have hr_lt : r < m := Finset.mem_range.mp (hR hr)
    have hp1 : t ^ (r + m) = Real.exp (-((r + m : ℝ) * x)) := by
      dsimp [t]
      rw [← Real.exp_nat_mul]
      exact congrArg Real.exp (by push_cast; ring)
    have hp2 : t ^ (2 * m + r) = Real.exp (-((2 * m + r : ℝ) * x)) := by
      dsimp [t]
      rw [← Real.exp_nat_mul]
      exact congrArg Real.exp (by push_cast; ring)
    have hp3 : t ^ m = Real.exp (-((m : ℝ) * x)) := by
      dsimp [t]
      rw [← Real.exp_nat_mul]
      exact congrArg Real.exp (by ring)
    rw [hp1, hp2, hp3]
    exact shiftedResidueKernel_le hr_lt hx
  calc
    ∑ r ∈ R, (((r + m : ℝ) * t ^ (r + m) - (r : ℝ) * t ^ (2 * m + r)) / (1 - t ^ m) ^ 2) ≤
        ∑ _r ∈ R, (1 / ((m : ℝ) * x ^ 2)) := Finset.sum_le_sum hterm_le
    _ = (R.card : ℝ) / ((m : ℝ) * x ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-! ### Main Upper Bound on Shifted Residue-Class Partitions -/

private theorem pi_mul_sqrt_two_mul_div_three_eq (m k : ℕ) (R : Finset ℕ) :
    Real.pi * Real.sqrt (2 * (k : ℝ) * (R.card : ℝ) / (3 * (m : ℝ))) =
      Real.pi * Real.sqrt (2 * (R.card : ℝ) / (3 * (m : ℝ))) * Real.sqrt (k : ℝ) := by
  have h_eq :
      2 * (k : ℝ) * (R.card : ℝ) / (3 * (m : ℝ)) =
        (2 * (R.card : ℝ) / (3 * (m : ℝ))) * (k : ℝ) := by
    ring
  rw [h_eq, Real.sqrt_mul (by positivity), mul_assoc]

private theorem sum_filter_shiftedResidueParts_le_tsum {m n : ℕ} {R : Finset ℕ} (hm : 1 ≤ m)
    (hR : R ⊆ Finset.range m) {x : ℝ} (hx : 0 < x) :
    (∑ a ∈ (Finset.Icc 1 n).filter (· ∈ shiftedResidueParts m R),
        (a : ℝ) * Real.exp (-(a : ℝ) * x)) ≤
      (R.card : ℝ) / ((m : ℝ) * x ^ 2) := by
  let A := (Finset.Icc 1 n).filter (· ∈ shiftedResidueParts m R)
  let emb : {a // a ∈ A} ↪ shiftedResidueParts m R :=
    ⟨fun a ↦ ⟨a.1, (Finset.mem_filter.mp a.2).2⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let U : Finset (shiftedResidueParts m R) := A.attach.map emb
  have hsum_eq :
      (∑ a ∈ A, (a : ℝ) * Real.exp (-(a : ℝ) * x)) =
        ∑ b ∈ U, ((b : ℕ) : ℝ) * Real.exp (-((b : ℕ) : ℝ) * x) := by
    rw [← Finset.sum_attach A]
    symm
    exact Finset.sum_map A.attach emb
      (fun b : shiftedResidueParts m R ↦ ((b : ℕ) : ℝ) * Real.exp (-((b : ℕ) : ℝ) * x))
  rw [hsum_eq]
  refine ((summable_mul_exp_neg_shiftedResidueParts hm hR hx).sum_le_tsum U ?_).trans
    (tsum_mul_exp_neg_shiftedResidueParts_le hm hR hx)
  intro b _
  positivity

/-- Main exponential upper bound on partitions into the shifted residue-class set $A^+(m, R)$:
for $1 \le m$, $R \subseteq \{0, \dots, m - 1\}$, and every $n \in \mathbb{N}$,
$p_{A^+}(n) \le \exp(\pi \sqrt{2 n |R| / (3 m)})$. -/
theorem restrictedCount_shiftedResidueParts_le_exp {m : ℕ} {R : Finset ℕ} (hm : 1 ≤ m)
    (hR : R ⊆ Finset.range m) (n : ℕ) :
    (Nat.Partition.restrictedCount (shiftedResidueParts m R) n : ℝ) ≤
      Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) * (R.card : ℝ) / (3 * (m : ℝ)))) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    rcases R.eq_empty_or_nonempty with rfl | hRne
    · rw [shiftedResidueParts_empty, Nat.Partition.restrictedCount_empty,
        ite_eq_right_iff.mpr fun h ↦ (hn0 h).elim, Nat.cast_zero]
      exact (Real.exp_pos _).le
    let S := shiftedResidueParts m R
    let c : ℝ := Real.pi * Real.sqrt (2 * (R.card : ℝ) / (3 * (m : ℝ)))
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have hR_pos : 0 < (R.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hc_pos : 0 < c := by
      dsimp [c]
      exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))
    have hc_sq : c ^ 2 = Real.pi ^ 2 * (2 * (R.card : ℝ) / (3 * (m : ℝ))) := by
      dsimp [c]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [pi_mul_sqrt_two_mul_div_three_eq m n R]
    have hrec_nat := mul_restrictedCount_eq_sum_filter S n
    have hrec :
        (n : ℝ) * (Nat.Partition.restrictedCount S n : ℝ) =
          ∑ a ∈ (Finset.Icc 1 n).filter (· ∈ S),
            (a : ℝ) *
              ∑ k ∈ Finset.Icc 1 (n / a), (Nat.Partition.restrictedCount S (n - a * k) : ℝ) := by
      exact_mod_cast hrec_nat
    have hstep1 :
        (∑ a ∈ (Finset.Icc 1 n).filter (· ∈ S),
            (a : ℝ) *
              ∑ k ∈ Finset.Icc 1 (n / a), (Nat.Partition.restrictedCount S (n - a * k) : ℝ)) ≤
          Real.exp (c * Real.sqrt (n : ℝ)) *
            ∑ a ∈ (Finset.Icc 1 n).filter (· ∈ S),
              ∑ k ∈ Finset.Icc 1 (n / a),
                (a : ℝ) * Real.exp (-(a : ℝ) * (c * (k : ℝ) / (2 * Real.sqrt (n : ℝ)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have ha_icc : a ∈ Finset.Icc 1 n := (Finset.mem_filter.mp ha).1
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha_icc).1
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      obtain ⟨hk1, hka⟩ := Finset.mem_Icc.mp hk
      have hak_pos : 1 ≤ a * k := Nat.mul_pos ha1 hk1
      have hak_le : a * k ≤ n := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le ha1).mp hka
      have hsub_lt : n - a * k < n := by omega
      have h_ih : (Nat.Partition.restrictedCount S (n - a * k) : ℝ) ≤
          Real.exp (c * Real.sqrt ((n - a * k : ℕ) : ℝ)) := by
        simpa only [S, pi_mul_sqrt_two_mul_div_three_eq m (n - a * k) R] using
          ih (n - a * k) hsub_lt
      have h_conc :
          Real.sqrt ((n - a * k : ℕ) : ℝ) ≤
            Real.sqrt (n : ℝ) - ((a * k : ℕ) : ℝ) / (2 * Real.sqrt (n : ℝ)) := by
        rw [Nat.cast_sub hak_le]
        exact sqrt_sub_le hn_pos (Nat.cast_nonneg _) (Nat.cast_le.mpr hak_le)
      have hexp_le :
          Real.exp (c * Real.sqrt ((n - a * k : ℕ) : ℝ)) ≤
            Real.exp (c * Real.sqrt (n : ℝ)) *
              Real.exp (-(a : ℝ) * (c * (k : ℝ) / (2 * Real.sqrt (n : ℝ)))) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hmul_le :
            c * Real.sqrt ((n - a * k : ℕ) : ℝ) ≤
              c * (Real.sqrt (n : ℝ) - ((a * k : ℕ) : ℝ) / (2 * Real.sqrt (n : ℝ))) :=
          mul_le_mul_of_nonneg_left h_conc hc_pos.le
        refine hmul_le.trans_eq ?_
        push_cast
        ring
      calc
        (a : ℝ) * (Nat.Partition.restrictedCount S (n - a * k) : ℝ) ≤
            (a : ℝ) * (Real.exp (c * Real.sqrt (n : ℝ)) *
              Real.exp (-(a : ℝ) * (c * (k : ℝ) / (2 * Real.sqrt (n : ℝ))))) :=
          mul_le_mul_of_nonneg_left (h_ih.trans hexp_le) (Nat.cast_nonneg a)
        _ = Real.exp (c * Real.sqrt (n : ℝ)) *
              ((a : ℝ) * Real.exp (-(a : ℝ) * (c * (k : ℝ) / (2 * Real.sqrt (n : ℝ))))) := by
          ring
    have hstep2 :
        (∑ a ∈ (Finset.Icc 1 n).filter (· ∈ S),
            ∑ k ∈ Finset.Icc 1 (n / a),
              (a : ℝ) * Real.exp (-(a : ℝ) * (c * (k : ℝ) / (2 * Real.sqrt (n : ℝ))))) ≤
          ∑ j ∈ Finset.range n,
            ∑ a ∈ (Finset.Icc 1 n).filter (· ∈ S),
              (a : ℝ) *
                Real.exp (-(a : ℝ) * (c * ((j + 1 : ℕ) : ℝ) / (2 * Real.sqrt (n : ℝ)))) := by
      have h_ext :
          (∑ a ∈ (Finset.Icc 1 n).filter (· ∈ S),
              ∑ k ∈ Finset.Icc 1 (n / a),
                (a : ℝ) * Real.exp (-(a : ℝ) * (c * (k : ℝ) / (2 * Real.sqrt (n : ℝ))))) ≤
            ∑ a ∈ (Finset.Icc 1 n).filter (· ∈ S),
              ∑ k ∈ Finset.Icc 1 n,
                (a : ℝ) * Real.exp (-(a : ℝ) * (c * (k : ℝ) / (2 * Real.sqrt (n : ℝ)))) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
        intro k hk
        obtain ⟨hk1, hka⟩ := Finset.mem_Icc.mp hk
        exact Finset.mem_Icc.mpr ⟨hk1, hka.trans (Nat.div_le_self n a)⟩
      refine h_ext.trans_eq ?_
      rw [Finset.sum_comm]
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
        rw [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (Finset.mem_Icc.mp hk₁).1
        have h2 := (Finset.mem_Icc.mp hk₂).1
        omega
      · intro j hj
        have hjn : j < n := Finset.mem_range.mp hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel j 1⟩
      · intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [Nat.sub_add_cancel hk1]
    have hstep3 :
        (∑ j ∈ Finset.range n,
            ∑ a ∈ (Finset.Icc 1 n).filter (· ∈ S),
              (a : ℝ) *
                Real.exp (-(a : ℝ) * (c * ((j + 1 : ℕ) : ℝ) / (2 * Real.sqrt (n : ℝ))))) ≤
          (n : ℝ) := by
      have hterm_j : ∀ j ∈ Finset.range n,
          (∑ a ∈ (Finset.Icc 1 n).filter (· ∈ S),
              (a : ℝ) *
                Real.exp (-(a : ℝ) * (c * ((j + 1 : ℕ) : ℝ) / (2 * Real.sqrt (n : ℝ))))) ≤
            (n : ℝ) * (6 / Real.pi ^ 2) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by
        intro j _
        let x : ℝ := c * ((j + 1 : ℕ) : ℝ) / (2 * Real.sqrt (n : ℝ))
        have hj_pos : 0 < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
        have hx_pos : 0 < x := div_pos (mul_pos hc_pos hj_pos) (mul_pos two_pos hsqrt_n_pos)
        have hbound := sum_filter_shiftedResidueParts_le_tsum (n := n) hm hR hx_pos
        refine hbound.trans_eq ?_
        dsimp [x]
        have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        have hR_ne : (R.card : ℝ) ≠ 0 := hR_pos.ne'
        have hj_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := hj_pos.ne'
        have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := hsqrt_n_pos.ne'
        have hc_ne : c ≠ 0 := hc_pos.ne'
        field_simp [hpi_ne, hm_ne, hR_ne, hj_ne, hsq_ne, hc_ne]
        rw [hsq_n, hc_sq]
        field_simp [hm_ne]
        ring
      calc
        (∑ j ∈ Finset.range n,
            ∑ a ∈ (Finset.Icc 1 n).filter (· ∈ S),
              (a : ℝ) *
                Real.exp (-(a : ℝ) * (c * ((j + 1 : ℕ) : ℝ) / (2 * Real.sqrt (n : ℝ))))) ≤
            ∑ j ∈ Finset.range n,
              (n : ℝ) * (6 / Real.pi ^ 2) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm_j
        _ = (n : ℝ) * (6 / Real.pi ^ 2) *
              ∑ j ∈ Finset.range n, (1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by
          rw [← Finset.mul_sum]
        _ ≤ (n : ℝ) * (6 / Real.pi ^ 2) *
              (∑' j : ℕ, 1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact summable_succ_inv_sq.sum_le_tsum (Finset.range n) (fun _ _ ↦ by positivity)
        _ = (n : ℝ) := by
          rw [tsum_succ_inv_sq]
          have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi_ne]
    have hmul_le :
        (n : ℝ) * (Nat.Partition.restrictedCount S n : ℝ) ≤
          (n : ℝ) * Real.exp (c * Real.sqrt (n : ℝ)) := by
      calc
        (n : ℝ) * (Nat.Partition.restrictedCount S n : ℝ) ≤
            Real.exp (c * Real.sqrt (n : ℝ)) *
              ∑ a ∈ (Finset.Icc 1 n).filter (· ∈ S),
                ∑ k ∈ Finset.Icc 1 (n / a),
                  (a : ℝ) * Real.exp (-(a : ℝ) * (c * (k : ℝ) / (2 * Real.sqrt (n : ℝ)))) := by
          rw [hrec]
          exact hstep1
        _ ≤ Real.exp (c * Real.sqrt (n : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left (hstep2.trans hstep3) (Real.exp_pos _).le
        _ = (n : ℝ) * Real.exp (c * Real.sqrt (n : ℝ)) := mul_comm _ _
    exact le_of_mul_le_mul_left hmul_le hn_pos

/-- Logarithmic upper bound $\log p_{A^+}(n) \le \pi \sqrt{2 n |R| / (3 m)}$ when $1 \le m$,
$R \subseteq \{0, \dots, m - 1\}$, and $p_{A^+}(n) > 0$. -/
theorem log_restrictedCount_shiftedResidueParts_le_of_pos {m : ℕ} {R : Finset ℕ} (hm : 1 ≤ m)
    (hR : R ⊆ Finset.range m) {n : ℕ}
    (hpos : 0 < Nat.Partition.restrictedCount (shiftedResidueParts m R) n) :
    Real.log (Nat.Partition.restrictedCount (shiftedResidueParts m R) n : ℝ) ≤
      Real.pi * Real.sqrt (2 * (n : ℝ) * (R.card : ℝ) / (3 * (m : ℝ))) := by
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr hpos)]
  exact restrictedCount_shiftedResidueParts_le_exp hm hR n

/-- Logarithmic upper bound $\log p_{A^+}(n) \le \pi \sqrt{2 n |R| / (3 m)}$ for $1 \le m$,
$R \subseteq \{0, \dots, m - 1\}$, and every $n \in \mathbb{N}$. -/
theorem log_restrictedCount_shiftedResidueParts_le {m : ℕ} {R : Finset ℕ} (hm : 1 ≤ m)
    (hR : R ⊆ Finset.range m) (n : ℕ) :
    Real.log (Nat.Partition.restrictedCount (shiftedResidueParts m R) n : ℝ) ≤
      Real.pi * Real.sqrt (2 * (n : ℝ) * (R.card : ℝ) / (3 * (m : ℝ))) := by
  rcases Nat.eq_zero_or_pos (Nat.Partition.restrictedCount (shiftedResidueParts m R) n) with
      h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    positivity
  · exact log_restrictedCount_shiftedResidueParts_le_of_pos hm hR hpos

/-! ### Erdős's Classical Upper Bound on the Unrestricted Partition Function -/

/-- Erdős's classical exponential upper bound $p(n) \le \exp(\pi \sqrt{2 n / 3})$ on the
unrestricted partition function, obtained by specializing $m = 1$ and $R = \{0\}$. -/
theorem card_partition_le_exp (n : ℕ) :
    (Fintype.card n.Partition : ℝ) ≤ Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by
  rw [← restrictedCount_shiftedResidueParts_one_zero n]
  have hsub : ({0} : Finset ℕ) ⊆ Finset.range 1 := by decide
  simpa using restrictedCount_shiftedResidueParts_le_exp le_rfl hsub n

/-- Erdős's classical logarithmic upper bound $\log p(n) \le \pi \sqrt{2 n / 3}$ on the
unrestricted partition function. -/
theorem log_card_partition_le (n : ℕ) :
    Real.log (Fintype.card n.Partition : ℝ) ≤ Real.pi * Real.sqrt (2 * (n : ℝ) / 3) := by
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr Fintype.card_pos)]
  exact card_partition_le_exp n

/-! ### Nathanson's Explicit and Asymptotic Upper Bounds on $p_A(n)$ -/

/-- Explicit upper bound $p_A(n) \le (n + 1)^{|R| + 1} \exp(\pi \sqrt{2 n |R| / (3 m)})$ on
partitions into the full residue-class set $A(m, R)$ for $1 \le m$ and
$R \subseteq \{0, \dots, m - 1\}$. -/
theorem restrictedCount_residueParts_le_pow_mul_exp {m : ℕ} {R : Finset ℕ} (hm : 1 ≤ m)
    (hR : R ⊆ Finset.range m) (n : ℕ) :
    (Nat.Partition.restrictedCount (residueParts m R) n : ℝ) ≤
      ((n : ℝ) + 1) ^ (R.card + 1) *
        Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) * (R.card : ℝ) / (3 * (m : ℝ)))) := by
  have hconv_nat := restrictedCount_residueParts_eq_sum hR n
  have hconv :
      (Nat.Partition.restrictedCount (residueParts m R) n : ℝ) =
        ∑ n' ∈ Finset.range (n + 1),
          (Nat.Partition.restrictedCount (nonzeroResidues R : Set ℕ) n' : ℝ) *
            (Nat.Partition.restrictedCount (shiftedResidueParts m R) (n - n') : ℝ) := by
    exact_mod_cast hconv_nat
  rw [hconv]
  let B : ℝ := Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) * (R.card : ℝ) / (3 * (m : ℝ))))
  have hterm : ∀ n' ∈ Finset.range (n + 1),
      (Nat.Partition.restrictedCount (nonzeroResidues R : Set ℕ) n' : ℝ) *
          (Nat.Partition.restrictedCount (shiftedResidueParts m R) (n - n') : ℝ) ≤
        ((n : ℝ) + 1) ^ R.card * B := by
    intro n' hn'
    have hn'le : n' ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn')
    have h1_nat :
        Nat.Partition.restrictedCount (nonzeroResidues R : Set ℕ) n' ≤ (n + 1) ^ R.card :=
      (restrictedCount_nonzeroResidues_le R n').trans
        (Nat.pow_le_pow_left (Nat.add_le_add_right hn'le 1) R.card)
    have h1 :
        (Nat.Partition.restrictedCount (nonzeroResidues R : Set ℕ) n' : ℝ) ≤
          ((n : ℝ) + 1) ^ R.card := by
      exact_mod_cast h1_nat
    have hsub_le : ((n - n' : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n n')
    have harg_le :
        2 * ((n - n' : ℕ) : ℝ) * (R.card : ℝ) / (3 * (m : ℝ)) ≤
          2 * (n : ℝ) * (R.card : ℝ) / (3 * (m : ℝ)) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsub_le zero_le_two) (Nat.cast_nonneg _)
    have h2 : (Nat.Partition.restrictedCount (shiftedResidueParts m R) (n - n') : ℝ) ≤ B := by
      refine (restrictedCount_shiftedResidueParts_le_exp hm hR (n - n')).trans ?_
      dsimp [B]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt harg_le) Real.pi_pos.le)
    exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
  calc
    (∑ n' ∈ Finset.range (n + 1),
        (Nat.Partition.restrictedCount (nonzeroResidues R : Set ℕ) n' : ℝ) *
          (Nat.Partition.restrictedCount (shiftedResidueParts m R) (n - n') : ℝ)) ≤
        ∑ _n' ∈ Finset.range (n + 1), ((n : ℝ) + 1) ^ R.card * B :=
      Finset.sum_le_sum hterm
    _ = ((n : ℝ) + 1) ^ (R.card + 1) * B := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring

/-- Explicit logarithmic upper bound
$\log p_A(n) \le (|R| + 1) \log(n + 1) + \pi \sqrt{2 n |R| / (3 m)}$ when $1 \le m$,
$R \subseteq \{0, \dots, m - 1\}$, and $p_A(n) > 0$. -/
theorem log_restrictedCount_residueParts_le_add_of_pos {m : ℕ} {R : Finset ℕ} (hm : 1 ≤ m)
    (hR : R ⊆ Finset.range m) {n : ℕ}
    (hpos : 0 < Nat.Partition.restrictedCount (residueParts m R) n) :
    Real.log (Nat.Partition.restrictedCount (residueParts m R) n : ℝ) ≤
      ((R.card + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) +
        Real.pi * Real.sqrt (2 * (n : ℝ) * (R.card : ℝ) / (3 * (m : ℝ))) := by
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr hpos), Real.exp_add, Real.exp_nat_mul,
    Real.exp_log (by positivity : 0 < (n : ℝ) + 1)]
  exact restrictedCount_residueParts_le_pow_mul_exp hm hR n

/-- Explicit logarithmic upper bound
$\log p_A(n) \le (|R| + 1) \log(n + 1) + \pi \sqrt{2 n |R| / (3 m)}$ for $1 \le m$,
$R \subseteq \{0, \dots, m - 1\}$, and every $n \in \mathbb{N}$. -/
theorem log_restrictedCount_residueParts_le_add {m : ℕ} {R : Finset ℕ} (hm : 1 ≤ m)
    (hR : R ⊆ Finset.range m) (n : ℕ) :
    Real.log (Nat.Partition.restrictedCount (residueParts m R) n : ℝ) ≤
      ((R.card + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) +
        Real.pi * Real.sqrt (2 * (n : ℝ) * (R.card : ℝ) / (3 * (m : ℝ))) := by
  rcases Nat.eq_zero_or_pos (Nat.Partition.restrictedCount (residueParts m R) n) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    positivity
  · exact log_restrictedCount_residueParts_le_add_of_pos hm hR hpos

/-- Nathanson's $(1 + o(1))$ asymptotic upper bound on $\log p_A(n)$: for $1 \le m$ and
$R \subseteq \{0, \dots, m - 1\}$, there exists a sequence $E : \mathbb{N} \to \mathbb{R}$ tending
to $0$ at infinity such that $\log p_A(n) \le (1 + E_n) \pi \sqrt{2 n |R| / (3 m)}$ for all $n$. -/
theorem exists_tendsto_zero_log_restrictedCount_residueParts_le {m : ℕ} {R : Finset ℕ}
    (hm : 1 ≤ m) (hR : R ⊆ Finset.range m) :
    ∃ E : ℕ → ℝ, Filter.Tendsto E Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, Real.log (Nat.Partition.restrictedCount (residueParts m R) n : ℝ) ≤
        (1 + E n) * (Real.pi * Real.sqrt (2 * (n : ℝ) * (R.card : ℝ) / (3 * (m : ℝ)))) := by
  rcases R.eq_empty_or_nonempty with rfl | hRne
  · refine ⟨fun _ ↦ 0, tendsto_const_nhds, fun n ↦ ?_⟩
    rw [residueParts_empty, Nat.Partition.restrictedCount_empty]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp [hn0]
  · let c : ℝ := Real.pi * Real.sqrt (2 * (R.card : ℝ) / (3 * (m : ℝ)))
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have hR_pos : 0 < (R.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
    have hc_pos : 0 < c := by
      dsimp [c]
      exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))
    let E : ℕ → ℝ := fun n ↦
      (((R.card + 1 : ℕ) : ℝ) / c) * (Real.log ((n : ℝ) + 1) / Real.sqrt (n : ℝ))
    have hE_tendsto : Filter.Tendsto E Filter.atTop (nhds 0) := by
      simpa [E] using tendsto_log_add_one_div_sqrt_atTop.const_mul (((R.card + 1 : ℕ) : ℝ) / c)
    refine ⟨E, hE_tendsto, fun n ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [pi_mul_sqrt_two_mul_div_three_eq m n R]
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hc_ne : c ≠ 0 := hc_pos.ne'
      refine (log_restrictedCount_residueParts_le_add hm hR n).trans_eq ?_
      rw [pi_mul_sqrt_two_mul_div_three_eq m n R]
      change ((R.card + 1 : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) + c * Real.sqrt (n : ℝ) =
        (1 + E n) * (c * Real.sqrt (n : ℝ))
      dsimp [E]
      field_simp [hc_ne, hsq_ne]
      ring

/-- Eventual $(1 + \varepsilon)$ logarithmic upper bound on $p_A(n)$ for every $\varepsilon > 0$. -/
theorem eventually_log_restrictedCount_residueParts_le {m : ℕ} {R : Finset ℕ} (hm : 1 ≤ m)
    (hR : R ⊆ Finset.range m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (Nat.Partition.restrictedCount (residueParts m R) n : ℝ) ≤
        (1 + ε) * (Real.pi * Real.sqrt (2 * (n : ℝ) * (R.card : ℝ) / (3 * (m : ℝ)))) := by
  obtain ⟨E, hE_tendsto, hE_bound⟩ :=
    exists_tendsto_zero_log_restrictedCount_residueParts_le hm hR
  filter_upwards [hE_tendsto.eventually (gt_mem_nhds hε)] with n hn
  refine (hE_bound n).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Eventual $(1 + \varepsilon)$ exponential upper bound on $p_A(n)$ for every $\varepsilon > 0$. -/
theorem eventually_restrictedCount_residueParts_le_exp {m : ℕ} {R : Finset ℕ} (hm : 1 ≤ m)
    (hR : R ⊆ Finset.range m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (Nat.Partition.restrictedCount (residueParts m R) n : ℝ) ≤
        Real.exp
          ((1 + ε) * (Real.pi * Real.sqrt (2 * (n : ℝ) * (R.card : ℝ) / (3 * (m : ℝ))))) := by
  filter_upwards [eventually_log_restrictedCount_residueParts_le hm hR hε] with n hn
  rcases Nat.eq_zero_or_pos (Nat.Partition.restrictedCount (residueParts m R) n) with h0 | hpos
  · rw [h0, Nat.cast_zero]
    exact (Real.exp_pos _).le
  · exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hpos)).mp hn

/-! ### Arithmetic-Progression Positivity and Non-Degenerate Intended-Domain Witness -/

/-- Every multiple $k (r + m)$ with $r \in R \subseteq \{0, \dots, m - 1\}$ and $1 \le m$ admits
at least one partition into $A^+(m, R)$, witnessing infinitely many positive values of
$p_{A^+}(n)$. -/
theorem pos_restrictedCount_shiftedResidueParts_mul {m r : ℕ} {R : Finset ℕ} (hm : 1 ≤ m)
    (hr : r ∈ R) (hR : R ⊆ Finset.range m) (k : ℕ) :
    0 < Nat.Partition.restrictedCount (shiftedResidueParts m R) (k * (r + m)) := by
  have hr_lt : r < m := Finset.mem_range.mp (hR hr)
  have ha1 : 1 ≤ r + m := by omega
  have haS : r + m ∈ shiftedResidueParts m R := by
    rw [mem_shiftedResidueParts]
    refine ⟨Nat.le_add_left m r, ?_⟩
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
    exact hr
  exact pos_restrictedCount_mul ha1 haS k

/-- Every multiple $k (r + m)$ with $r \in R \subseteq \{0, \dots, m - 1\}$ and $1 \le m$ admits
at least one partition into $A(m, R)$. -/
theorem pos_restrictedCount_residueParts_mul {m r : ℕ} {R : Finset ℕ} (hm : 1 ≤ m)
    (hr : r ∈ R) (hR : R ⊆ Finset.range m) (k : ℕ) :
    0 < Nat.Partition.restrictedCount (residueParts m R) (k * (r + m)) :=
  (pos_restrictedCount_shiftedResidueParts_mul hm hr hR k).trans_le
    (Nat.Partition.restrictedCount_mono (shiftedResidueParts_subset_residueParts hm R) _)

/-- Non-degenerate multi-residue intended-domain witness ($m = 4$, $R = \{0, 1\}$, $n = 8$)
simultaneously inhabiting all standing assumptions and exhibiting $1 < p_{A^+}(8) < p_A(8)$ together
with a strictly positive non-trivial logarithmic upper bound. -/
theorem intendedDomain_witness_mod_four :
    (1 ≤ (4 : ℕ)) ∧
      (({0, 1} : Finset ℕ) ⊆ Finset.range 4) ∧
      (({0, 1} : Finset ℕ).card = 2) ∧
      ((nonzeroResidues ({0, 1} : Finset ℕ)).card = 1) ∧
      (1 < Nat.Partition.restrictedCount (shiftedResidueParts 4 {0, 1}) 8) ∧
      (Nat.Partition.restrictedCount (shiftedResidueParts 4 {0, 1}) 8 <
        Nat.Partition.restrictedCount (residueParts 4 {0, 1}) 8) ∧
      (0 < Real.log (Nat.Partition.restrictedCount (shiftedResidueParts 4 {0, 1}) 8 : ℝ)) ∧
      (Real.log (Nat.Partition.restrictedCount (shiftedResidueParts 4 {0, 1}) 8 : ℝ) ≤
        Real.pi * Real.sqrt (2 * (8 : ℝ) * (({0, 1} : Finset ℕ).card : ℝ) / (3 * (4 : ℝ)))) := by
  have hm : 1 ≤ (4 : ℕ) := by decide
  have hR : ({0, 1} : Finset ℕ) ⊆ Finset.range 4 := by decide
  have hcard : ({0, 1} : Finset ℕ).card = 2 := by decide
  have hcard_nz : (nonzeroResidues ({0, 1} : Finset ℕ)).card = 1 := by
    rw [nonzeroResidues_def]
    decide
  let p₁ : (8 : ℕ).Partition :=
    { parts := {8}
      parts_pos := fun hx ↦ by
        rw [Multiset.mem_singleton.mp hx]
        decide
      parts_sum := by simp }
  let p₂ : (8 : ℕ).Partition :=
    { parts := {4, 4}
      parts_pos := fun hx ↦ by
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · decide
        · rw [Multiset.mem_singleton.mp hx']
          decide
      parts_sum := by simp }
  have hp₁ : p₁ ∈ Nat.Partition.restricted 8 (· ∈ shiftedResidueParts 4 {0, 1}) := by
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a ha
    dsimp [p₁] at ha
    rw [Multiset.mem_singleton.mp ha, mem_shiftedResidueParts]
    decide
  have hp₂ : p₂ ∈ Nat.Partition.restricted 8 (· ∈ shiftedResidueParts 4 {0, 1}) := by
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a ha
    dsimp [p₂] at ha
    rcases Multiset.mem_cons.mp ha with rfl | ha'
    · rw [mem_shiftedResidueParts]
      decide
    · rw [Multiset.mem_singleton.mp ha', mem_shiftedResidueParts]
      decide
  have hp_ne : p₁ ≠ p₂ := by
    intro heq
    have hlen : p₁.parts.card = p₂.parts.card := congrArg (fun q ↦ q.parts.card) heq
    dsimp [p₁, p₂] at hlen
    norm_num at hlen
  have hgt1 : 1 < Nat.Partition.restrictedCount (shiftedResidueParts 4 {0, 1}) 8 := by
    rw [Nat.Partition.restrictedCount_eq_card_restricted, Fintype.card_coe]
    exact Finset.one_lt_card.mpr ⟨p₁, hp₁, p₂, hp₂, hp_ne⟩
  have hstrict :
      Nat.Partition.restrictedCount (shiftedResidueParts 4 {0, 1}) 8 <
        Nat.Partition.restrictedCount (residueParts 4 {0, 1}) 8 := by
    rw [Nat.Partition.restrictedCount_eq_card_restricted,
      Nat.Partition.restrictedCount_eq_card_restricted, Fintype.card_coe, Fintype.card_coe]
    let p₃ : (8 : ℕ).Partition :=
      { parts := Multiset.replicate 8 1
        parts_pos := fun hx ↦ by
          rw [Multiset.eq_of_mem_replicate hx]
          decide
        parts_sum := by simp }
    have hsub_fin :
        Nat.Partition.restricted 8 (· ∈ shiftedResidueParts 4 {0, 1}) ⊆
          Nat.Partition.restricted 8 (· ∈ residueParts 4 {0, 1}) := by
      intro p hp
      simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact fun a ha ↦ shiftedResidueParts_subset_residueParts hm {0, 1} (hp a ha)
    have hp₃_in : p₃ ∈ Nat.Partition.restricted 8 (· ∈ residueParts 4 {0, 1}) := by
      simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro a ha
      rw [Multiset.eq_of_mem_replicate ha, mem_residueParts]
      decide
    have hp₃_not : p₃ ∉ Nat.Partition.restricted 8 (· ∈ shiftedResidueParts 4 {0, 1}) := by
      simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hall
      have h1 : 1 ∈ p₃.parts := Multiset.mem_replicate.mpr ⟨by decide, rfl⟩
      have hmem := (mem_shiftedResidueParts.mp (hall 1 h1)).1
      omega
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_fin, fun heq ↦ ?_⟩)
    rw [← heq] at hp₃_in
    exact hp₃_not hp₃_in
  have hlog_pos :
      0 < Real.log (Nat.Partition.restrictedCount (shiftedResidueParts 4 {0, 1}) 8 : ℝ) :=
    Real.log_pos (by exact_mod_cast hgt1)
  have hlog_le := log_restrictedCount_shiftedResidueParts_le hm hR 8
  exact ⟨hm, hR, hcard, hcard_nz, hgt1, hstrict, hlog_pos, hlog_le⟩

end Papers.arxiv_2101_11542
