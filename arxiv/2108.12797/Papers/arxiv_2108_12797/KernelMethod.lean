module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Lattice paths with
   infinitely many down steps -- the negative boundary model", arXiv:2108.12797 (v1),
   https://arxiv.org/abs/2108.12797. Original paper copyright (c) 2021 Helmut Prodinger, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2108_12797.PowerSeriesParam

/-!
# Generating Functions and the Kernel Method for Nonnegative Deutsch Paths

Formalization of Section 2 of Helmut Prodinger, *Lattice paths with infinitely many down steps --
the negative boundary model* (`arXiv:2108.12797v1`, `main.tex`,
lines 89–90 and 103–168):

1. **Right-to-left reading bijection at target height `0`**: identifies `deutschNonnegCount t 0 n`
   with the cardinality of reversed Deutsch paths of length `n` from `(0, 0)` to `(n, t)` staying
   nonnegative (`deutschNonnegCount_zero_eq_ncard_revDeutschPath`).
2. **Univariate generating-function recursion**: defines the tail series `deutschNonnegTailGF` and
   establishes both the finite-tail recursion (`deutschNonnegGF_eq_rec`) and its topological
   `HasSum` / `tsum` counterparts (`hasSum_deutschNonnegGF_gt`, `deutschNonnegGF_eq_tsum`) in
   `PowerSeries.WithPiTopology`.
3. **Bivariate generating function, total generating function, and functional kernel equation**:
   defines `deutschBivarGF` in `PowerSeries (Polynomial R)`, `deutschBivarSeries` in
   `PowerSeries (PowerSeries R)`, and `deutschTotalNonnegGF` in `PowerSeries R`, proves
   `hasSum_deutschNonnegGF` and `tsum_deutschNonnegGF`, and derives the kernel equation in
   `PowerSeries (Polynomial R)`, `PowerSeries (PowerSeries R)`, and
   `LaurentSeries (LaurentSeries K)`.
4. **Quadratic kernel roots and formal kernel cancellation**: defines `deutschKernelRoot₁` and
   `deutschKernelRoot₂` on `ℝ`, proves the shifted quadratic factorization on `(0, 1 / 3]` and the
   rational parametrization $r_1 = 1 / v$, $r_2 = v$ under $z = v / (1 + v + v^2)$ for
   $v \in (0, 1]$, and proves the formal power-series cancellation identity
   $z F(z, 1) = (1 + v)^t v$ (`deutschSubstSeries_mul_subst_deutschTotalNonnegGF`) over any
   commutative ring.
5. **Repaired rational identities and statement-discrepancy counterexamples**: proves the repaired
   denominator identity (`deutschKernel_div_eq`), exact polynomial division
   (`deutschKernel_num_factor`, `deutschKernel_num_div`), reciprocal expansion factor
   (`deutschKernel_inv_factor`), and concrete counterexamples documenting the two typographical
   omissions in lines 137 and 145 of `arXiv:2108.12797v1`.
6. **Coefficient extraction `[u^j] F(z, u)` and special cases `t = 0`, `j = 0`**: extracts the
   convolution formula for `(deutschNonnegGF R t j).subst (deutschSubstSeries R)` in both
   `PowerSeries R` unit form and `LaurentSeries K` fraction form, together with the closed forms
   for $t = 0$ and for $j = 0$, $t \ge 1$.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2108_12797`:
- **Right-to-left reading**: `deutschNonnegCount_zero_eq_ncard_revDeutschPath`.
- **Univariate recursion**: `deutschNonnegTailGF`, `deutschNonnegTailGF_def`,
  `coeff_deutschNonnegTailGF`, `map_deutschNonnegTailGF`, `deutschNonnegTailGF_eq_add_succ`,
  `deutschNonnegGF_eq_rec`, `hasSum_deutschNonnegGF_gt`, `summable_deutschNonnegGF_gt`,
  `deutschNonnegGF_eq_tsum`.
- **Bivariate and total generating functions & kernel equation**: `deutschBivarGF`,
  `deutschBivarGF_def`, `coeff_deutschBivarGF`, `coeff_coeff_deutschBivarGF`,
  `extract_deutschBivarGF`, `deutschBivarSeries`, `deutschBivarSeries_def`,
  `coeff_deutschBivarSeries`, `deutschTotalNonnegGF`, `deutschTotalNonnegGF_def`,
  `coeff_deutschTotalNonnegGF`, `map_deutschTotalNonnegGF`,
  `deutschNonnegGF_zero_add_tail_eq_total`, `hasSum_deutschNonnegGF`,
  `summable_deutschNonnegGF`, `tsum_deutschNonnegGF`, `deutschBivarSeries_kernel_eq`,
  `deutschBivarGF_kernel_eq`, `deutschKernelDenomUnit`, `deutschKernelDenomUnit_def`,
  `val_deutschKernelDenomUnit`, `deutschBivarSeries_eq_mul_inv`, `coe_deutschBivarSeries_eq_div`.
- **Kernel roots & kernel cancellation**: `deutschKernelRoot₁`, `deutschKernelRoot₁_def`,
  `deutschKernelRoot₂`, `deutschKernelRoot₂_def`, `deutschKernelDiscrim_nonneg`,
  `deutschKernel_factorization_real`, `deutschKernel_shifted_eq_denom`,
  `deutschKernelRoot₁_param`, `deutschKernelRoot₂_param`,
  `deutschSubstSeries_mul_subst_deutschTotalNonnegGF`, `coe_subst_deutschTotalNonnegGF_mul_z`.
- **Repaired rational steps & counterexamples**: `deutschKernel_div_eq`,
  `deutschKernel_printed_denom_counterexample`, `deutschKernel_printed_denom_laurent_ne`,
  `deutschKernel_num_factor`, `deutschKernel_num_div`,
  `deutschKernel_num_printed_counterexample`, `deutschKernel_num_printed_poly_ne`,
  `deutschKernel_inv_factor`.
- **Coefficient extraction & special cases**: `subst_deutschNonnegGF_eq_conv_units`,
  `coe_subst_deutschNonnegGF_eq_conv_div`, `laurent_inv_deutschSubstSeries_mul_one_add_inv_pow`,
  `coe_subst_deutschNonnegGF_eq_conv_kernelRoot`, `subst_deutschNonnegGF_zero_left_units`,
  `coe_subst_deutschNonnegGF_zero_left_kernelRoot`, `subst_deutschNonnegGF_zero_right_units`,
  `coe_subst_deutschNonnegGF_zero_right_kernelRoot`.

## Source correspondence

Source file: `main.tex` (`arXiv:2108.12797v1`):
- Right-to-left reading interpretation (lines 89–90, 160–161):
  `deutschNonnegCount_zero_eq_ncard_revDeutschPath`.
- Univariate recursion (line 108): `deutschNonnegGF_eq_rec`, `hasSum_deutschNonnegGF_gt`,
  `deutschNonnegGF_eq_tsum`.
- Bivariate generating function and functional kernel equation (lines 112–121):
  `deutschBivarGF`, `deutschBivarSeries`, `deutschTotalNonnegGF`, `deutschBivarGF_kernel_eq`,
  `deutschBivarSeries_kernel_eq`, `coe_deutschBivarSeries_eq_div`.
- Shifted quadratic factorization, roots $r_1, r_2$, and parameter substitution (lines 124–142):
  `deutschKernelRoot₁`, `deutschKernelRoot₂`, `deutschKernel_factorization_real`,
  `deutschKernel_shifted_eq_denom`, `deutschKernelRoot₁_param`, `deutschKernelRoot₂_param`.
- Kernel cancellation $z F(z, 1) = (1 + v)^t v$ (line 132):
  `deutschSubstSeries_mul_subst_deutschTotalNonnegGF`, `coe_subst_deutschTotalNonnegGF_mul_z`.
- Rational kernel division, numerator quotient, and reciprocal factor (lines 137, 145, 149):
  `deutschKernel_div_eq`, `deutschKernel_num_factor`, `deutschKernel_num_div`,
  `deutschKernel_inv_factor`.
- Coefficient extraction $[u^j] F(z, u)$ and special cases $t = 0$, $j = 0$ (lines 153–165):
  `subst_deutschNonnegGF_eq_conv_units`, `coe_subst_deutschNonnegGF_eq_conv_div`,
  `coe_subst_deutschNonnegGF_eq_conv_kernelRoot`, `subst_deutschNonnegGF_zero_left_units`,
  `coe_subst_deutschNonnegGF_zero_left_kernelRoot`, `subst_deutschNonnegGF_zero_right_units`,
  `coe_subst_deutschNonnegGF_zero_right_kernelRoot`.

## Formalization Notes

Two intermediate displayed formulas in Section 2 of `main.tex`
(`arXiv:2108.12797v1`) contain typographical omissions that are silently corrected in the
subsequent displays of the paper:
- **Line 137**: the denominator factors are printed as $u - r_2$ and $z(u - r_1)$ instead of
  $u - 1 - r_2$ and $z(u - 1 - r_1)$ (whereas lines 124, 145, and 149 use the shifted factors
  $u - 1 - r_2$ and $u - 1 - r_1$). See `deutschKernel_div_eq` for the repaired identity and
  `deutschKernel_printed_denom_counterexample` / `deutschKernel_printed_denom_laurent_ne` for
  counterexamples to the unshifted formula.
- **Line 145**: in the polynomial quotient $(u^t(1 - u) + v(1 + v)^t) / (u - 1 - v)$, the factor
  $u^k$ inside the sum $-v \sum_{k=0}^{t-1} (1 + v)^{t-1-k} u^k - u^t$ is omitted in print,
  then restored on line 153. See `deutschKernel_num_factor` and `deutschKernel_num_div` for the
  repaired quotient and `deutschKernel_num_printed_counterexample` /
  `deutschKernel_num_printed_poly_ne` for counterexamples to the printed sum.
-/

namespace Papers.arxiv_2108_12797

@[expose] public section

/-! ### 1. Right-to-left reading interpretation at target height `0` -/

section Reversal

/-- Reading Deutsch paths of length `n` from `(0, t)` to `(n, 0)` in the nonnegative half-plane
from right to left yields a bijection onto reversed Deutsch paths of length `n` from `(0, 0)` to
`(n, t)` staying nonnegative. -/
theorem deutschNonnegCount_zero_eq_ncard_revDeutschPath (t n : ℕ) :
    deutschNonnegCount t 0 n =
      Set.ncard { q : RevDeutschPath 0 n | q.StaysAbove 0 ∧ q.final = (t : ℤ) } := by
  rw [deutschNonnegCount_eq_ncard]
  refine Set.ncard_congr
    (fun p hp ↦ (DeutschPath.reverseEquiv ⟨p, hp.2⟩).1)
    (fun p hp ↦ ⟨(DeutschPath.staysAbove_reverseEquiv_iff ⟨p, hp.2⟩ 0).mpr hp.1,
      (DeutschPath.reverseEquiv ⟨p, hp.2⟩).2⟩)
    (fun p₁ p₂ hp₁ hp₂ heq ↦
      congrArg Subtype.val (DeutschPath.reverseEquiv.injective (Subtype.ext heq)))
    (fun q hq ↦ ?_)
  let p' := DeutschPath.reverseEquiv.symm ⟨q, hq.2⟩
  have hp'_rev : DeutschPath.reverseEquiv p' = ⟨q, hq.2⟩ :=
    DeutschPath.reverseEquiv.apply_symm_apply ⟨q, hq.2⟩
  exact ⟨p'.1, ⟨(DeutschPath.staysAbove_reverseEquiv_iff p' 0).mp (by rw [hp'_rev]; exact hq.1),
    p'.2⟩, congrArg Subtype.val hp'_rev⟩

end Reversal

/-! ### 2. Univariate generating-function recursion -/

section UnivariateRec

/-- Formal power series packaging the strict-upper tail sums
$\sum_{k = j + 1}^{t + n} \mathrm{deutschNonnegCount}(t, k, n) X^n$ over `R`. -/
def deutschNonnegTailGF (R : Type*) [Semiring R] (t j : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ ∑ k ∈ Finset.Icc (j + 1) (t + n), (deutschNonnegCount t k n : R)

/-- Definitional equation for `Papers.arxiv_2108_12797.deutschNonnegTailGF`. -/
theorem deutschNonnegTailGF_def (R : Type*) [Semiring R] (t j : ℕ) :
    deutschNonnegTailGF R t j =
      PowerSeries.mk fun n ↦
        ∑ k ∈ Finset.Icc (j + 1) (t + n), (deutschNonnegCount t k n : R) := rfl

@[simp, grind =]
theorem coeff_deutschNonnegTailGF (R : Type*) [Semiring R] (t j n : ℕ) :
    PowerSeries.coeff n (deutschNonnegTailGF R t j) =
      ∑ k ∈ Finset.Icc (j + 1) (t + n), (deutschNonnegCount t k n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem map_deutschNonnegTailGF {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (t j : ℕ) :
    PowerSeries.map f (deutschNonnegTailGF R t j) = deutschNonnegTailGF S t j := by
  ext n; simp

/-- One-term splitting of the tail series:
`deutschNonnegTailGF R t j = deutschNonnegGF R t (j + 1) + deutschNonnegTailGF R t (j + 1)`. -/
theorem deutschNonnegTailGF_eq_add_succ (R : Type*) [Semiring R] (t j : ℕ) :
    deutschNonnegTailGF R t j =
      deutschNonnegGF R t (j + 1) + deutschNonnegTailGF R t (j + 1) := by
  ext n
  rw [coeff_deutschNonnegTailGF, map_add, coeff_deutschNonnegGF, coeff_deutschNonnegTailGF]
  by_cases hle : j + 1 ≤ t + n
  · rw [← Finset.insert_Icc_add_one_left_eq_Icc hle, Finset.sum_insert (by simp)]
  · have hlt : t + n < j + 1 := Nat.lt_of_not_ge hle
    rw [Finset.Icc_eq_empty_of_lt hlt, Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty,
      deutschNonnegCount_eq_zero_of_lt hlt, Nat.cast_zero, add_zero]

/-- Step-by-step formal power-series recursion for `deutschNonnegGF R t j`:
$f_j(X) = [t = j] + X f_{j - 1}(X) + X \sum_{k > j} f_k(X)$ with $f_{-1}(X) = 0$. -/
theorem deutschNonnegGF_eq_rec (R : Type*) [Semiring R] (t j : ℕ) :
    deutschNonnegGF R t j =
      (if t = j then 1 else 0) +
        PowerSeries.X * (if 0 < j then deutschNonnegGF R t (j - 1) else 0) +
        PowerSeries.X * deutschNonnegTailGF R t j := by
  ext n
  cases n with
  | zero =>
    rw [coeff_deutschNonnegGF, deutschNonnegCount_zero]
    split_ifs <;> simp
  | succ n =>
    rw [coeff_deutschNonnegGF, deutschNonnegCount_succ, Nat.cast_add, Nat.cast_sum,
      map_add, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      coeff_deutschNonnegTailGF]
    have hconst : PowerSeries.coeff (n + 1)
        (if t = j then (1 : PowerSeries R) else 0) = 0 := by split_ifs <;> simp
    rw [hconst, zero_add]
    congr 1; split_ifs <;> simp

open scoped PowerSeries.WithPiTopology in
/-- In the coefficientwise product topology on `PowerSeries R`, the family
`k ↦ deutschNonnegGF R t k` for `k > j` has sum `deutschNonnegTailGF R t j`. -/
theorem hasSum_deutschNonnegGF_gt (R : Type*) [Semiring R] [TopologicalSpace R] (t j : ℕ) :
    HasSum (fun k : {k : ℕ // j < k} ↦ deutschNonnegGF R t k.1) (deutschNonnegTailGF R t j) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff R]
  intro n
  rw [coeff_deutschNonnegTailGF]
  let S : Finset {k : ℕ // j < k} := (Finset.Icc (j + 1) (t + n)).subtype fun k ↦ j < k
  have hsum :
      (∑ k ∈ S, PowerSeries.coeff n (deutschNonnegGF R t k.1)) =
        ∑ k ∈ Finset.Icc (j + 1) (t + n), (deutschNonnegCount t k n : R) := by
    simp only [S, coeff_deutschNonnegGF]
    exact Finset.sum_subtype_of_mem (fun k ↦ (deutschNonnegCount t k n : R)) fun k hk ↦ by
      have := (Finset.mem_Icc.mp hk).1; omega
  rw [← hsum]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  have hnot : k.1 ∉ Finset.Icc (j + 1) (t + n) := fun hmem ↦ hk (Finset.mem_subtype.mpr hmem)
  rw [coeff_deutschNonnegGF,
    deutschNonnegCount_eq_zero_of_lt (by rw [Finset.mem_Icc] at hnot; have := k.2; omega),
    Nat.cast_zero]

open scoped PowerSeries.WithPiTopology in
/-- Summability of `k ↦ deutschNonnegGF R t k` over `{k : ℕ // j < k}` in
`PowerSeries.WithPiTopology`. -/
theorem summable_deutschNonnegGF_gt (R : Type*) [Semiring R] [TopologicalSpace R] (t j : ℕ) :
    Summable (fun k : {k : ℕ // j < k} ↦ deutschNonnegGF R t k.1) :=
  (hasSum_deutschNonnegGF_gt R t j).summable

open scoped PowerSeries.WithPiTopology in
/-- Infinite-series recursion for `deutschNonnegGF R t j` in `PowerSeries.WithPiTopology` over a
Hausdorff semiring `R`. -/
theorem deutschNonnegGF_eq_tsum (R : Type*) [Semiring R] [TopologicalSpace R] [T2Space R]
    (t j : ℕ) :
    deutschNonnegGF R t j =
      (if t = j then 1 else 0) +
        PowerSeries.X * (if 0 < j then deutschNonnegGF R t (j - 1) else 0) +
        PowerSeries.X * ∑' k : {k : ℕ // j < k}, deutschNonnegGF R t k.1 := by
  rw [(hasSum_deutschNonnegGF_gt R t j).tsum_eq, ← deutschNonnegGF_eq_rec]

end UnivariateRec

/-! ### 3. Bivariate generating function, total generating function, and kernel equation -/

section BivarKernel

/-- Bivariate generating function $F(z, u) = \sum_{n \ge 0} \bigl(\sum_{j=0}^{t+n}
\mathrm{deutschNonnegCount}(t, j, n) u^j\bigr) z^n$ in `PowerSeries (Polynomial R)`, where the
outer indeterminate `PowerSeries.X` represents $z$ and `Polynomial.X` represents $u$. -/
noncomputable def deutschBivarGF (R : Type*) [Semiring R] (t : ℕ) :
    PowerSeries (Polynomial R) :=
  PowerSeries.mk fun n ↦
    ∑ j ∈ Finset.range (t + n + 1), Polynomial.monomial j (deutschNonnegCount t j n : R)

/-- Definitional equation for `Papers.arxiv_2108_12797.deutschBivarGF`. -/
theorem deutschBivarGF_def (R : Type*) [Semiring R] (t : ℕ) :
    deutschBivarGF R t =
      PowerSeries.mk fun n ↦
        ∑ j ∈ Finset.range (t + n + 1),
          Polynomial.monomial j (deutschNonnegCount t j n : R) := rfl

@[simp, grind =]
theorem coeff_deutschBivarGF (R : Type*) [Semiring R] (t n : ℕ) :
    PowerSeries.coeff n (deutschBivarGF R t) =
      ∑ j ∈ Finset.range (t + n + 1), Polynomial.monomial j (deutschNonnegCount t j n : R) :=
  PowerSeries.coeff_mk n _

/-- Extracting the degree-`j` polynomial coefficient of the `z^n`-coefficient of
`deutschBivarGF R t` recovers `(deutschNonnegCount t j n : R)`. -/
theorem coeff_coeff_deutschBivarGF (R : Type*) [Semiring R] (t n j : ℕ) :
    (PowerSeries.coeff n (deutschBivarGF R t)).coeff j = (deutschNonnegCount t j n : R) := by
  rw [coeff_deutschBivarGF, ← Polynomial.lcoeff_apply (R := R), map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hj : j < t + n + 1
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      split_ifs
      · omega
      · rfl
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr hj) hmem
  · rw [Finset.sum_eq_zero, deutschNonnegCount_eq_zero_of_lt (by omega), Nat.cast_zero]
    intro k hk
    rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    have := Finset.mem_range.mp hk
    split_ifs
    · omega
    · rfl

/-- Extracting the $u^j$-coefficient of each $z^n$-term of `deutschBivarGF R t` recovers the
univariate generating function `deutschNonnegGF R t j`. -/
theorem extract_deutschBivarGF (R : Type*) [Semiring R] (t j : ℕ) :
    PowerSeries.mk (fun n ↦ (PowerSeries.coeff n (deutschBivarGF R t)).coeff j) =
      deutschNonnegGF R t j := by
  ext n; rw [PowerSeries.coeff_mk, coeff_coeff_deutschBivarGF, coeff_deutschNonnegGF]

/-- Bivariate generating series $\sum_{j \ge 0} f_j(z) u^j$ packaged in
`PowerSeries (PowerSeries R)`, where the outer indeterminate represents $u$ and the inner
indeterminate represents $z$. -/
def deutschBivarSeries (R : Type*) [Semiring R] (t : ℕ) : PowerSeries (PowerSeries R) :=
  PowerSeries.mk (deutschNonnegGF R t)

/-- Definitional equation for `Papers.arxiv_2108_12797.deutschBivarSeries`. -/
theorem deutschBivarSeries_def (R : Type*) [Semiring R] (t : ℕ) :
    deutschBivarSeries R t = PowerSeries.mk (deutschNonnegGF R t) := rfl

@[simp, grind =]
theorem coeff_deutschBivarSeries (R : Type*) [Semiring R] (t j : ℕ) :
    PowerSeries.coeff j (deutschBivarSeries R t) = deutschNonnegGF R t j :=
  PowerSeries.coeff_mk j _

/-- Total nonnegative half-plane generating function $F(z, 1)$, obtained by evaluating the
polynomial $u$-variable of `deutschBivarGF R t` at $u = 1$. -/
noncomputable def deutschTotalNonnegGF (R : Type*) [Semiring R] (t : ℕ) : PowerSeries R :=
  PowerSeries.map (Polynomial.eval₂RingHom' (RingHom.id R) 1 fun _ ↦ Commute.one_right _)
    (deutschBivarGF R t)

/-- Definitional equation for `Papers.arxiv_2108_12797.deutschTotalNonnegGF`. -/
theorem deutschTotalNonnegGF_def (R : Type*) [Semiring R] (t : ℕ) :
    deutschTotalNonnegGF R t =
      PowerSeries.map (Polynomial.eval₂RingHom' (RingHom.id R) 1 fun _ ↦ Commute.one_right _)
        (deutschBivarGF R t) := rfl

@[simp, grind =]
theorem coeff_deutschTotalNonnegGF (R : Type*) [Semiring R] (t n : ℕ) :
    PowerSeries.coeff n (deutschTotalNonnegGF R t) =
      ∑ j ∈ Finset.range (t + n + 1), (deutschNonnegCount t j n : R) := by
  rw [deutschTotalNonnegGF_def, PowerSeries.coeff_map, coeff_deutschBivarGF, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp [Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_monomial]

@[simp]
theorem map_deutschTotalNonnegGF {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (t : ℕ) :
    PowerSeries.map f (deutschTotalNonnegGF R t) = deutschTotalNonnegGF S t := by
  ext n; simp

/-- Decomposition of the total generating function $F(z, 1)$ into $f_0(z)$ plus the strict-upper
tail at $j = 0$. -/
theorem deutschNonnegGF_zero_add_tail_eq_total (R : Type*) [Semiring R] (t : ℕ) :
    deutschNonnegGF R t 0 + deutschNonnegTailGF R t 0 = deutschTotalNonnegGF R t := by
  ext n
  rw [map_add, coeff_deutschNonnegGF, coeff_deutschNonnegTailGF, coeff_deutschTotalNonnegGF,
    Finset.sum_range_succ', add_comm]
  congr 1
  rw [← Finset.Ico_add_one_right_eq_Icc]
  refine Finset.sum_bij (fun k _ ↦ k - 1)
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega))
    (fun a ha b hb h ↦ by have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega)
    (fun m hm ↦ ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩,
      Nat.add_sub_cancel m 1⟩)
    (fun k hk ↦ by rw [Nat.sub_add_cancel (Finset.mem_Ico.mp hk).1])

open scoped PowerSeries.WithPiTopology in
/-- In `PowerSeries.WithPiTopology`, the sequence `j ↦ deutschNonnegGF R t j` has sum
`deutschTotalNonnegGF R t`. -/
theorem hasSum_deutschNonnegGF (R : Type*) [Semiring R] [TopologicalSpace R] (t : ℕ) :
    HasSum (deutschNonnegGF R t) (deutschTotalNonnegGF R t) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff R]
  intro n
  rw [coeff_deutschTotalNonnegGF]
  simp_rw [coeff_deutschNonnegGF]
  refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
  rw [deutschNonnegCount_eq_zero_of_lt (by rw [Finset.mem_range] at hj; omega), Nat.cast_zero]

open scoped PowerSeries.WithPiTopology in
/-- Summability of `deutschNonnegGF R t` in `PowerSeries.WithPiTopology`. -/
theorem summable_deutschNonnegGF (R : Type*) [Semiring R] [TopologicalSpace R] (t : ℕ) :
    Summable (deutschNonnegGF R t) :=
  (hasSum_deutschNonnegGF R t).summable

open scoped PowerSeries.WithPiTopology in
/-- In `PowerSeries.WithPiTopology` over a Hausdorff semiring `R`,
$\sum'_{j \ge 0} f_j(z) = F(z, 1)$. -/
theorem tsum_deutschNonnegGF (R : Type*) [Semiring R] [TopologicalSpace R] [T2Space R] (t : ℕ) :
    ∑' j : ℕ, deutschNonnegGF R t j = deutschTotalNonnegGF R t :=
  (hasSum_deutschNonnegGF R t).tsum_eq

private noncomputable def swapPolyPowerSeries (R : Type*) [CommRing R] :
    PowerSeries (Polynomial R) →+* PowerSeries (PowerSeries R) where
  toFun P := PowerSeries.mk fun j ↦ PowerSeries.mk fun n ↦ (PowerSeries.coeff n P).coeff j
  map_one' := by
    ext j n
    by_cases hn : n = 0 <;> by_cases hj : j = 0 <;>
      simp [hn, hj, PowerSeries.coeff_one, Polynomial.coeff_one]
  map_mul' P Q := by
    ext j n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      ← Polynomial.lcoeff_apply (R := R), map_sum, map_sum (PowerSeries.coeff n)]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_mul, PowerSeries.coeff_mul,
      PowerSeries.coeff_mk]
    rw [Finset.sum_comm]
  map_zero' := by ext j n; simp
  map_add' P Q := by ext j n; simp

private theorem swapPolyPowerSeries_injective (R : Type*) [CommRing R] :
    Function.Injective (swapPolyPowerSeries R) := fun _ _ h ↦ by
  ext n j
  simpa [swapPolyPowerSeries] using congrArg (fun S ↦ PowerSeries.coeff n (PowerSeries.coeff j S)) h

private theorem swapPolyPowerSeries_X (R : Type*) [CommRing R] :
    swapPolyPowerSeries R PowerSeries.X = PowerSeries.C PowerSeries.X := by
  ext j n
  by_cases hn : n = 1 <;> by_cases hj : j = 0 <;>
    simp [swapPolyPowerSeries, hn, hj, PowerSeries.coeff_X, PowerSeries.coeff_C,
      Polynomial.coeff_one]

private theorem swapPolyPowerSeries_C_X (R : Type*) [CommRing R] :
    swapPolyPowerSeries R (PowerSeries.C Polynomial.X) = PowerSeries.X := by
  ext j n
  by_cases hn : n = 0 <;> by_cases hj : j = 1
  · simp [swapPolyPowerSeries, hn, hj]
  · simp [swapPolyPowerSeries, hn, hj, PowerSeries.coeff_X, Polynomial.coeff_X, Ne.symm hj]
  · simp [swapPolyPowerSeries, hn, hj, PowerSeries.coeff_C]
  · simp [swapPolyPowerSeries, hn, hj, PowerSeries.coeff_C, PowerSeries.coeff_X]

private theorem swapPolyPowerSeries_bivarGF (R : Type*) [CommRing R] (t : ℕ) :
    swapPolyPowerSeries R (deutschBivarGF R t) = deutschBivarSeries R t := by
  ext j n
  rw [swapPolyPowerSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, coeff_coeff_deutschBivarGF,
    coeff_deutschBivarSeries, coeff_deutschNonnegGF]

private theorem swapPolyPowerSeries_map_C (R : Type*) [CommRing R] (g : PowerSeries R) :
    swapPolyPowerSeries R (PowerSeries.map Polynomial.C g) = PowerSeries.C g := by
  ext j n
  simp only [swapPolyPowerSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_map, Polynomial.coeff_C, PowerSeries.coeff_C]
  split_ifs <;> rfl

private theorem coeff_kernel_lhs {S : Type*} [CommRing S] (a b : S) (F : PowerSeries S) (j : ℕ) :
    PowerSeries.coeff j
        (PowerSeries.C a * F - PowerSeries.X * (PowerSeries.C a * F) +
          PowerSeries.X ^ 2 * (PowerSeries.C b * F)) =
      a * PowerSeries.coeff j F -
        (if 0 < j then a * PowerSeries.coeff (j - 1) F else 0) +
        (if 2 ≤ j then b * PowerSeries.coeff (j - 2) F else 0) := by
  rw [map_add (PowerSeries.coeff j), map_sub (PowerSeries.coeff j), PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  cases j with
  | zero => simp
  | succ j =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
    split_ifs <;> simp [PowerSeries.coeff_C_mul]

/-- Functional kernel equation for `deutschBivarSeries R t` in `PowerSeries (PowerSeries R)`
over any commutative ring `R`, where `u = PowerSeries.X` and `z = PowerSeries.C PowerSeries.X`:
$(z - z u + z u^2 + 1 - u) F(z, u) = u^t (1 - u) + z F(z, 1)$. -/
theorem deutschBivarSeries_kernel_eq (R : Type*) [CommRing R] (t : ℕ) :
    let u : PowerSeries (PowerSeries R) := PowerSeries.X
    let z : PowerSeries (PowerSeries R) := PowerSeries.C PowerSeries.X
    (z - z * u + z * u ^ 2 + 1 - u) * deutschBivarSeries R t =
      u ^ t * (1 - u) + z * PowerSeries.C (deutschTotalNonnegGF R t) := by
  intro u z
  have hker :
      (z - z * u + z * u ^ 2 + 1 - u) * deutschBivarSeries R t =
        PowerSeries.C (1 + PowerSeries.X) * deutschBivarSeries R t -
          PowerSeries.X * (PowerSeries.C (1 + PowerSeries.X) * deutschBivarSeries R t) +
          PowerSeries.X ^ 2 * (PowerSeries.C PowerSeries.X * deutschBivarSeries R t) := by
    have hc : PowerSeries.C (1 + PowerSeries.X) = (1 : PowerSeries (PowerSeries R)) + z := by
      simp [z]
    rw [hc]; dsimp only [u, z]; ring
  have hrhs :
      u ^ t * (1 - u) + z * PowerSeries.C (deutschTotalNonnegGF R t) =
        PowerSeries.X ^ t - PowerSeries.X ^ (t + 1) +
          PowerSeries.C (PowerSeries.X * deutschTotalNonnegGF R t) := by
    simp only [u, z, map_mul]; ring
  rw [hker, hrhs]
  refine PowerSeries.ext fun j ↦ ?_
  rw [coeff_kernel_lhs, map_add (PowerSeries.coeff j), map_sub (PowerSeries.coeff j),
    PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  cases j with
  | zero =>
    have h0 := deutschNonnegGF_eq_rec R t 0
    have htot := deutschNonnegGF_zero_add_tail_eq_total R t
    simp only [Nat.lt_irrefl, ↓reduceIte, mul_zero, add_zero] at h0
    simp only [coeff_deutschBivarSeries, Nat.lt_irrefl, ↓reduceIte, sub_zero,
      show ¬ 2 ≤ 0 by omega, add_zero, PowerSeries.coeff_zero_C,
      ite_eq_right (by omega : (0 : ℕ) ≠ t + 1)]
    rw [← htot, mul_add, add_mul, one_mul, ← add_assoc, h0]
    simp only [eq_comm]; ring
  | succ j =>
    rw [PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero j), add_zero]
    cases j with
    | zero =>
      have h0 := deutschNonnegGF_eq_rec R t 0
      have h1 := deutschNonnegGF_eq_rec R t 1
      rw [deutschNonnegTailGF_eq_add_succ R t 0, mul_add] at h0
      simp only [Nat.lt_irrefl, ↓reduceIte, mul_zero, add_zero] at h0
      simp only [zero_add, Nat.zero_lt_one, ↓reduceIte, Nat.sub_self, coeff_deutschBivarSeries,
        show ¬ 2 ≤ 1 by omega, add_zero] at h1 ⊢
      have hdiff :
          (1 + PowerSeries.X) * deutschNonnegGF R t 1 -
              (1 + PowerSeries.X) * deutschNonnegGF R t 0 =
            (if t = 1 then 1 else 0) - (if t = 0 then 1 else 0) := by
        linear_combination h1 - h0
      rw [hdiff]; simp [eq_comm]
    | succ j =>
      have h1 := deutschNonnegGF_eq_rec R t (j + 1)
      have h2 := deutschNonnegGF_eq_rec R t (j + 2)
      rw [deutschNonnegTailGF_eq_add_succ R t (j + 1), mul_add] at h1
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel,
        show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega,
        show 2 ≤ j + 2 by omega, coeff_deutschBivarSeries, Nat.add_right_cancel_iff] at h1 h2 ⊢
      have hdiff :
          (1 + PowerSeries.X) * deutschNonnegGF R t (j + 2) -
              (1 + PowerSeries.X) * deutschNonnegGF R t (j + 1) +
              PowerSeries.X * deutschNonnegGF R t j =
            (if t = j + 2 then 1 else 0) - (if t = j + 1 then 1 else 0) := by
        linear_combination h2 - h1
      rw [hdiff]; simp [eq_comm]

/-- Functional kernel equation for `deutschBivarGF R t` in `PowerSeries (Polynomial R)` over any
commutative ring `R`, where `z = PowerSeries.X` and `u = PowerSeries.C Polynomial.X`:
$(z - z u + z u^2 + 1 - u) F(z, u) = u^t (1 - u) + z F(z, 1)$. -/
theorem deutschBivarGF_kernel_eq (R : Type*) [CommRing R] (t : ℕ) :
    let z : PowerSeries (Polynomial R) := PowerSeries.X
    let u : PowerSeries (Polynomial R) := PowerSeries.C Polynomial.X
    (z - z * u + z * u ^ 2 + 1 - u) * deutschBivarGF R t =
      u ^ t * (1 - u) + z * PowerSeries.map Polynomial.C (deutschTotalNonnegGF R t) := by
  intro z u
  apply swapPolyPowerSeries_injective R
  simpa only [z, u, map_mul, map_add, map_sub, map_pow, map_one, swapPolyPowerSeries_X,
    swapPolyPowerSeries_C_X, swapPolyPowerSeries_bivarGF, swapPolyPowerSeries_map_C] using
    deutschBivarSeries_kernel_eq R t

/-- The kernel denominator $z - z u + z u^2 + 1 - u$ as a unit of `PowerSeries (PowerSeries R)`
over a commutative ring `R`, since its $u^0$-constant coefficient is the unit $1 + z$. -/
noncomputable def deutschKernelDenomUnit (R : Type*) [CommRing R] :
    (PowerSeries (PowerSeries R))ˣ :=
  let u : PowerSeries (PowerSeries R) := PowerSeries.X
  let z : PowerSeries (PowerSeries R) := PowerSeries.C PowerSeries.X
  let d : PowerSeries (PowerSeries R) := z - z * u + z * u ^ 2 + 1 - u
  { val := d
    inv := PowerSeries.invOfUnit d (oneAddXUnit R)
    val_inv := PowerSeries.mul_invOfUnit d (oneAddXUnit R) (by simp [d, u, z, add_comm])
    inv_val := PowerSeries.invOfUnit_mul d (oneAddXUnit R) (by simp [d, u, z, add_comm]) }

/-- Definitional equation for `Papers.arxiv_2108_12797.deutschKernelDenomUnit`. -/
theorem deutschKernelDenomUnit_def (R : Type*) [CommRing R] :
    deutschKernelDenomUnit R =
      let u : PowerSeries (PowerSeries R) := PowerSeries.X
      let z : PowerSeries (PowerSeries R) := PowerSeries.C PowerSeries.X
      let d : PowerSeries (PowerSeries R) := z - z * u + z * u ^ 2 + 1 - u
      ⟨d, PowerSeries.invOfUnit d (oneAddXUnit R),
        PowerSeries.mul_invOfUnit d (oneAddXUnit R) (by simp [d, u, z, add_comm]),
        PowerSeries.invOfUnit_mul d (oneAddXUnit R) (by simp [d, u, z, add_comm])⟩ := rfl

@[simp]
theorem val_deutschKernelDenomUnit (R : Type*) [CommRing R] :
    (deutschKernelDenomUnit R : PowerSeries (PowerSeries R)) =
      PowerSeries.C PowerSeries.X - PowerSeries.C PowerSeries.X * PowerSeries.X +
        PowerSeries.C PowerSeries.X * PowerSeries.X ^ 2 + 1 - PowerSeries.X := rfl

/-- Unit-inverse form of the bivariate generating series in `PowerSeries (PowerSeries R)` over
any commutative ring `R`. -/
theorem deutschBivarSeries_eq_mul_inv (R : Type*) [CommRing R] (t : ℕ) :
    let u : PowerSeries (PowerSeries R) := PowerSeries.X
    let z : PowerSeries (PowerSeries R) := PowerSeries.C PowerSeries.X
    deutschBivarSeries R t =
      (u ^ t * (1 - u) + z * PowerSeries.C (deutschTotalNonnegGF R t)) *
        (↑(deutschKernelDenomUnit R)⁻¹ : PowerSeries (PowerSeries R)) := by
  intro u z
  have h := congrArg (· * (↑(deutschKernelDenomUnit R)⁻¹ : PowerSeries (PowerSeries R)))
    (deutschBivarSeries_kernel_eq R t)
  have hmul :
      (z - z * u + z * u ^ 2 + 1 - u) * deutschBivarSeries R t *
          (↑(deutschKernelDenomUnit R)⁻¹ : PowerSeries (PowerSeries R)) =
        deutschBivarSeries R t := by
    rw [mul_comm _ (deutschBivarSeries R t), mul_assoc, ← val_deutschKernelDenomUnit R,
      Units.mul_inv, mul_one]
  exact hmul.symm.trans h

/-- Fraction form of the kernel equation in the iterated Laurent field
`LaurentSeries (LaurentSeries K)` over any field `K`:
$F(z, u) = (u^t (1 - u) + z F(z, 1)) / (z - z u + z u^2 + 1 - u)$, with nonzero denominator. -/
theorem coe_deutschBivarSeries_eq_div (K : Type*) [Field K] (t : ℕ) :
    let z₀ : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
    let u : LaurentSeries (LaurentSeries K) :=
      ((PowerSeries.X : PowerSeries (LaurentSeries K)) : LaurentSeries (LaurentSeries K))
    let z : LaurentSeries (LaurentSeries K) :=
      ((PowerSeries.C z₀ : PowerSeries (LaurentSeries K)) : LaurentSeries (LaurentSeries K))
    let cF1 : LaurentSeries (LaurentSeries K) :=
      ((PowerSeries.C ((deutschTotalNonnegGF K t : PowerSeries K) : LaurentSeries K) :
          PowerSeries (LaurentSeries K)) : LaurentSeries (LaurentSeries K))
    z - z * u + z * u ^ 2 + 1 - u ≠ 0 ∧
      ((PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) (deutschBivarSeries K t) :
          PowerSeries (LaurentSeries K)) : LaurentSeries (LaurentSeries K)) =
        (u ^ t * (1 - u) + z * cF1) / (z - z * u + z * u ^ 2 + 1 - u) := by
  intro z₀ u z cF1
  let dPS : PowerSeries (LaurentSeries K) :=
    PowerSeries.C z₀ - PowerSeries.C z₀ * PowerSeries.X +
      PowerSeries.C z₀ * PowerSeries.X ^ 2 + 1 - PowerSeries.X
  have hd_coe : ((dPS : PowerSeries (LaurentSeries K)) : LaurentSeries (LaurentSeries K)) =
      z - z * u + z * u ^ 2 + 1 - u := by simp [dPS, u, z]
  have hd_ps_ne : dPS ≠ 0 := fun h0 ↦ by
    have hc := congrArg PowerSeries.constantCoeff h0
    simp only [dPS, map_sub, map_add, map_mul, map_pow, map_one, map_zero,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, mul_zero, sub_zero, add_zero,
      zero_pow (by omega : 2 ≠ 0)] at hc
    exact laurent_one_add_X_ne_zero K (by rwa [add_comm] at hc)
  have hd_ne : z - z * u + z * u ^ 2 + 1 - u ≠ 0 := by
    rw [← hd_coe]
    exact (map_ne_zero_iff (HahnSeries.ofPowerSeries ℤ (LaurentSeries K))
      HahnSeries.ofPowerSeries_injective).mpr hd_ps_ne
  refine ⟨hd_ne, ?_⟩
  rw [eq_div_iff hd_ne, mul_comm]
  have hmap := congrArg
    (fun S ↦ ((PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) S :
      PowerSeries (LaurentSeries K)) : LaurentSeries (LaurentSeries K)))
    (deutschBivarSeries_kernel_eq K t)
  simpa only [u, z, z₀, cF1, map_mul, map_add, map_sub, map_pow, map_one, PowerSeries.map_X,
    PowerSeries.map_C] using hmap

end BivarKernel

/-! ### 4. Quadratic kernel roots `r₁, r₂` and parameter substitution `z = v / (1 + v + v ^ 2)` -/

section KernelRoots

/-- Upper root $r_1(z) = (1 - z + \sqrt{1 - 2 z - 3 z^2}) / (2 z)$ of the shifted kernel quadratic
$z r^2 + (z - 1) r + z = 0$ on `ℝ`. -/
noncomputable def deutschKernelRoot₁ (z : ℝ) : ℝ :=
  (1 - z + Real.sqrt (1 - 2 * z - 3 * z ^ 2)) / (2 * z)

/-- Definitional equation for `Papers.arxiv_2108_12797.deutschKernelRoot₁`. -/
theorem deutschKernelRoot₁_def (z : ℝ) :
    deutschKernelRoot₁ z = (1 - z + Real.sqrt (1 - 2 * z - 3 * z ^ 2)) / (2 * z) := rfl

/-- Small root $r_2(z) = (1 - z - \sqrt{1 - 2 z - 3 z^2}) / (2 z)$ of the shifted kernel quadratic
$z r^2 + (z - 1) r + z = 0$ on `ℝ`. -/
noncomputable def deutschKernelRoot₂ (z : ℝ) : ℝ :=
  (1 - z - Real.sqrt (1 - 2 * z - 3 * z ^ 2)) / (2 * z)

/-- Definitional equation for `Papers.arxiv_2108_12797.deutschKernelRoot₂`. -/
theorem deutschKernelRoot₂_def (z : ℝ) :
    deutschKernelRoot₂ z = (1 - z - Real.sqrt (1 - 2 * z - 3 * z ^ 2)) / (2 * z) := rfl

/-- Nonnegativity of the kernel discriminant $1 - 2 z - 3 z^2 = (1 - 3 z)(1 + z)$ on
`[-1, 1 / 3]`. -/
theorem deutschKernelDiscrim_nonneg {z : ℝ} (hz0 : -1 ≤ z) (hz1 : z ≤ 1 / 3) :
    0 ≤ 1 - 2 * z - 3 * z ^ 2 := by
  rw [show 1 - 2 * z - 3 * z ^ 2 = (1 - 3 * z) * (1 + z) by ring]
  exact mul_nonneg (by linarith) (by linarith)

/-- Factorization of the shifted quadratic kernel denominator over `ℝ` for $0 < z \le 1 / 3$:
$z (u - 1 - r_1(z)) (u - 1 - r_2(z)) = z (u - 1)^2 + (u - 1)(z - 1) + z$. -/
theorem deutschKernel_factorization_real {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1 / 3) (u : ℝ) :
    z * (u - 1 - deutschKernelRoot₁ z) * (u - 1 - deutschKernelRoot₂ z) =
      z * (u - 1) ^ 2 + (u - 1) * (z - 1) + z := by
  have hz_ne : 2 * z ≠ 0 := by positivity
  set s : ℝ := Real.sqrt (1 - 2 * z - 3 * z ^ 2)
  have hs : s ^ 2 = 1 - 2 * z - 3 * z ^ 2 :=
    Real.sq_sqrt (deutschKernelDiscrim_nonneg (by linarith) hz1)
  rw [deutschKernelRoot₁_def, deutschKernelRoot₂_def]
  change z * (u - 1 - (1 - z + s) / (2 * z)) * (u - 1 - (1 - z - s) / (2 * z)) = _
  apply mul_right_cancel₀ (mul_ne_zero hz_ne hz_ne)
  have h1 : (u - 1 - (1 - z + s) / (2 * z)) * (2 * z) = 2 * z * (u - 1) - (1 - z + s) := by
    rw [sub_mul, div_mul_cancel₀ _ hz_ne]; ring
  have h2 : (u - 1 - (1 - z - s) / (2 * z)) * (2 * z) = 2 * z * (u - 1) - (1 - z - s) := by
    rw [sub_mul, div_mul_cancel₀ _ hz_ne]; ring
  calc z * (u - 1 - (1 - z + s) / (2 * z)) * (u - 1 - (1 - z - s) / (2 * z)) * (2 * z * (2 * z))
      = z * ((u - 1 - (1 - z + s) / (2 * z)) * (2 * z)) *
          ((u - 1 - (1 - z - s) / (2 * z)) * (2 * z)) := by ring
    _ = z * (2 * z * (u - 1) - (1 - z + s)) * (2 * z * (u - 1) - (1 - z - s)) := by rw [h1, h2]
    _ = z * ((2 * z * (u - 1) - (1 - z)) ^ 2 - s ^ 2) := by ring
    _ = z * ((2 * z * (u - 1) - (1 - z)) ^ 2 - (1 - 2 * z - 3 * z ^ 2)) := by rw [hs]
    _ = (z * (u - 1) ^ 2 + (u - 1) * (z - 1) + z) * (2 * z * (2 * z)) := by ring

/-- Algebraic equivalence between the shifted quadratic form around $u = 1$ and the expanded
kernel denominator $z - z u + z u^2 + 1 - u$. -/
theorem deutschKernel_shifted_eq_denom (z u : ℝ) :
    z * (u - 1) ^ 2 + (u - 1) * (z - 1) + z = z - z * u + z * u ^ 2 + 1 - u := by
  ring

private theorem sqrt_discrim_param {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    Real.sqrt (1 - 2 * (v / (1 + v + v ^ 2)) - 3 * (v / (1 + v + v ^ 2)) ^ 2) =
      (1 - v ^ 2) / (1 + v + v ^ 2) := by
  have htri : 0 < 1 + v + v ^ 2 := by positivity
  have hsq :
      1 - 2 * (v / (1 + v + v ^ 2)) - 3 * (v / (1 + v + v ^ 2)) ^ 2 =
        ((1 - v ^ 2) / (1 + v + v ^ 2)) ^ 2 := by
    field_simp [htri.ne']; ring
  rw [hsq, Real.sqrt_sq (div_nonneg (by nlinarith) htri.le)]

/-- Under $z = v / (1 + v + v^2)$ for $0 < v \le 1$, the upper kernel root simplifies to
$r_1(z) = 1 / v$. -/
theorem deutschKernelRoot₁_param {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    deutschKernelRoot₁ (v / (1 + v + v ^ 2)) = 1 / v := by
  have htri : 0 < 1 + v + v ^ 2 := by positivity
  rw [deutschKernelRoot₁_def, sqrt_discrim_param hv0 hv1]
  field_simp [hv0.ne', htri.ne']; ring

/-- Under $z = v / (1 + v + v^2)$ for $0 < v \le 1$, the small kernel root simplifies to
$r_2(z) = v$. -/
theorem deutschKernelRoot₂_param {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    deutschKernelRoot₂ (v / (1 + v + v ^ 2)) = v := by
  have htri : 0 < 1 + v + v ^ 2 := by positivity
  rw [deutschKernelRoot₂_def, sqrt_discrim_param hv0 hv1]
  field_simp [hv0.ne', htri.ne']; ring

end KernelRoots

/-! ### 5. Formal kernel cancellation `z F(z, 1) = (1 + v) ^ t * v` -/

section KernelCancellation

private theorem coeff_mul_deutschSubstSeries_pow_of_lt {R : Type*} [CommRing R]
    (c : PowerSeries R) {d n : ℕ} (hdn : d < n) :
    PowerSeries.coeff d (c * (deutschSubstSeries R) ^ n) = 0 := by
  rw [deutschSubstSeries_def, mul_pow, ← mul_assoc, mul_comm c _, mul_assoc,
    PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

private theorem sum_coeff_mul_deutschSubstSeries_pow_eq {R : Type*} [CommRing R]
    (P : ℕ → PowerSeries R) {d N : ℕ} (hdN : d < N) :
    (∑ n ∈ Finset.range N, PowerSeries.coeff d (P n * (deutschSubstSeries R) ^ n)) =
      ∑ n ∈ Finset.range (d + 1), PowerSeries.coeff d (P n * (deutschSubstSeries R) ^ n) :=
  (Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hnot ↦
    coeff_mul_deutschSubstSeries_pow_of_lt (P n)
      (by rw [Finset.mem_range] at hnot; omega)).symm

private noncomputable def evalOuterSubst (R : Type*) [CommRing R] :
    PowerSeries (PowerSeries R) →+* PowerSeries R where
  toFun P :=
    PowerSeries.mk fun d ↦
      ∑ n ∈ Finset.range (d + 1),
        PowerSeries.coeff d (PowerSeries.coeff n P * (deutschSubstSeries R) ^ n)
  map_one' := by
    ext d
    rw [PowerSeries.coeff_mk, Finset.sum_eq_single 0]
    · simp
    · intro n _ hn0; simp [PowerSeries.coeff_one, hn0]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ d)) hmem
  map_mul' P Q := by
    ext d
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    let Pd : PowerSeries R :=
      ∑ a ∈ Finset.range (d + 1), PowerSeries.coeff a P * (deutschSubstSeries R) ^ a
    let Qd : PowerSeries R :=
      ∑ b ∈ Finset.range (d + 1), PowerSeries.coeff b Q * (deutschSubstSeries R) ^ b
    have hrhs :
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
          PowerSeries.coeff p.1 (PowerSeries.mk fun k ↦
            ∑ n ∈ Finset.range (k + 1),
              PowerSeries.coeff k (PowerSeries.coeff n P * (deutschSubstSeries R) ^ n)) *
          PowerSeries.coeff p.2 (PowerSeries.mk fun k ↦
            ∑ n ∈ Finset.range (k + 1),
              PowerSeries.coeff k (PowerSeries.coeff n Q * (deutschSubstSeries R) ^ n))) =
        PowerSeries.coeff d (Pd * Qd) := by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        ← sum_coeff_mul_deutschSubstSeries_pow_eq (fun n ↦ PowerSeries.coeff n P)
          (N := d + 1) (by omega),
        ← sum_coeff_mul_deutschSubstSeries_pow_eq (fun n ↦ PowerSeries.coeff n Q)
          (N := d + 1) (by omega),
        map_sum, map_sum]
    rw [hrhs]
    simp only [Pd, Qd, Finset.sum_mul_sum, map_sum]
    have hbox :
        (∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1),
          PowerSeries.coeff d
            (PowerSeries.coeff a P * (deutschSubstSeries R) ^ a *
              (PowerSeries.coeff b Q * (deutschSubstSeries R) ^ b))) =
        ∑ p ∈ Finset.range (d + 1) ×ˢ Finset.range (d + 1),
          PowerSeries.coeff d
            (PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q *
              (deutschSubstSeries R) ^ (p.1 + p.2)) := by
      rw [Finset.sum_product]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        congr 1; rw [pow_add]; ring
    rw [hbox]
    let tri : Finset (ℕ × ℕ) :=
      (Finset.range (d + 1)).biUnion Finset.HasAntidiagonal.antidiagonal
    have hsub : tri ⊆ Finset.range (d + 1) ×ˢ Finset.range (d + 1) := fun p hp ↦ by
      rcases Finset.mem_biUnion.mp hp with ⟨n, hn, hp_anti⟩
      rw [Finset.mem_range] at hn; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp_anti
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega
    have htri_eq :
        (∑ p ∈ Finset.range (d + 1) ×ˢ Finset.range (d + 1),
          PowerSeries.coeff d
            (PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q *
              (deutschSubstSeries R) ^ (p.1 + p.2))) =
        ∑ p ∈ tri,
          PowerSeries.coeff d
            (PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q *
              (deutschSubstSeries R) ^ (p.1 + p.2)) :=
      (Finset.sum_subset hsub fun p _ hnot ↦
        coeff_mul_deutschSubstSeries_pow_of_lt _ (by
          by_contra hle
          exact hnot (Finset.mem_biUnion.mpr ⟨p.1 + p.2, Finset.mem_range.mpr (by omega),
            Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩))).symm
    rw [htri_eq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [PowerSeries.coeff_mul n P Q, Finset.sum_mul, map_sum]
      exact Finset.sum_congr rfl fun p hp ↦ by
        rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
    · exact fun m _ n _ hmn ↦ Finset.disjoint_left.mpr fun p hpm hpn ↦ hmn
        ((Finset.HasAntidiagonal.mem_antidiagonal.mp hpm).symm.trans
          (Finset.HasAntidiagonal.mem_antidiagonal.mp hpn))
  map_zero' := by ext d; simp
  map_add' P Q := by ext d; simp [add_mul, Finset.sum_add_distrib]

private theorem evalOuterSubst_X (R : Type*) [CommRing R] :
    evalOuterSubst R PowerSeries.X = deutschSubstSeries R := by
  ext d
  simp only [evalOuterSubst, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  cases d with
  | zero => simp
  | succ d =>
    rw [Finset.sum_eq_single 1]
    · simp
    · intro n _ hn1; rw [PowerSeries.coeff_X, ite_eq_right hn1, zero_mul, map_zero]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem

private theorem evalOuterSubst_C (R : Type*) [CommRing R] (g : PowerSeries R) :
    evalOuterSubst R (PowerSeries.C g) = g := by
  ext d
  simp only [evalOuterSubst, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro n _ hn0; rw [PowerSeries.coeff_C, ite_eq_right hn0, zero_mul, map_zero]
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ d)) hmem

private theorem evalOuterSubst_map_C (R : Type*) [CommRing R] (f : PowerSeries R) :
    evalOuterSubst R (PowerSeries.map PowerSeries.C f) = f.subst (deutschSubstSeries R) := by
  ext d
  simp only [evalOuterSubst, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_map, PowerSeries.coeff_C_mul]
  rw [PowerSeries.coeff_subst' (hasSubst_deutschSubstSeries R) f d]
  simp_rw [smul_eq_mul]
  symm
  refine finsum_eq_sum_of_support_subset _ (s := Finset.range (d + 1)) fun n hn ↦ ?_
  rw [Function.mem_support] at hn
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hnot
  have h0 := coeff_mul_deutschSubstSeries_pow_of_lt (1 : PowerSeries R)
    (d := d) (n := n) (by omega)
  rw [one_mul] at h0
  exact hn (by rw [h0, mul_zero])

/-- Formal kernel cancellation over any commutative ring `R`: substituting
$z = \mathrm{deutschSubstSeries}(R) = X (1 + X + X^2)^{-1}$ into the total generating function
$F(z, 1)$ gives $z F(z, 1) = (1 + X)^t X$. -/
theorem deutschSubstSeries_mul_subst_deutschTotalNonnegGF (R : Type*) [CommRing R] (t : ℕ) :
    deutschSubstSeries R * (deutschTotalNonnegGF R t).subst (deutschSubstSeries R) =
      (1 + PowerSeries.X) ^ t * PowerSeries.X := by
  let evU : Polynomial R →+* PowerSeries R :=
    Polynomial.eval₂RingHom PowerSeries.C (1 + PowerSeries.X)
  let Φ : PowerSeries (Polynomial R) →+* PowerSeries R :=
    (evalOuterSubst R).comp (PowerSeries.map evU)
  have hΦ_X : Φ PowerSeries.X = deutschSubstSeries R := by simp [Φ, evalOuterSubst_X]
  have hΦ_u : Φ (PowerSeries.C Polynomial.X) = 1 + PowerSeries.X := by
    simp [Φ, evU, evalOuterSubst_C]
  have hΦ_F1 : Φ (PowerSeries.map Polynomial.C (deutschTotalNonnegGF R t)) =
      (deutschTotalNonnegGF R t).subst (deutschSubstSeries R) := by
    have hmap : PowerSeries.map evU (PowerSeries.map Polynomial.C (deutschTotalNonnegGF R t)) =
        PowerSeries.map PowerSeries.C (deutschTotalNonnegGF R t) := by ext n; simp [evU]
    change evalOuterSubst R
        (PowerSeries.map evU (PowerSeries.map Polynomial.C (deutschTotalNonnegGF R t))) = _
    rw [hmap, evalOuterSubst_map_C]
  have hker := congrArg Φ (deutschBivarGF_kernel_eq R t)
  simp only [map_mul, map_add, map_sub, map_pow, map_one, hΦ_X, hΦ_u, hΦ_F1] at hker
  have hvanish :
      deutschSubstSeries R - deutschSubstSeries R * (1 + PowerSeries.X) +
          deutschSubstSeries R * (1 + PowerSeries.X) ^ 2 + 1 - (1 + PowerSeries.X) = 0 := by
    calc deutschSubstSeries R - deutschSubstSeries R * (1 + PowerSeries.X) +
            deutschSubstSeries R * (1 + PowerSeries.X) ^ 2 + 1 - (1 + PowerSeries.X)
        = deutschSubstSeries R * (1 + PowerSeries.X + PowerSeries.X ^ 2) - PowerSeries.X := by ring
      _ = PowerSeries.X - PowerSeries.X := by rw [deutschSubstSeries_mul_trinom]
      _ = 0 := sub_self _
  rw [hvanish, zero_mul] at hker
  linear_combination -hker

/-- Coerced `LaurentSeries K` form of kernel cancellation over a field `K`:
$F(z, 1) z = (1 + v)^t v$ for $v = X$ and $z = \mathrm{deutschSubstSeries}(K)$. -/
theorem coe_subst_deutschTotalNonnegGF_mul_z (K : Type*) [Field K] (t : ℕ) :
    let v : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
    let z : LaurentSeries K := ((deutschSubstSeries K : PowerSeries K) : LaurentSeries K)
    (((deutschTotalNonnegGF K t).subst (deutschSubstSeries K) : PowerSeries K) : LaurentSeries K) *
        z = (1 + v) ^ t * v := by
  intro v z
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K)
    (deutschSubstSeries_mul_subst_deutschTotalNonnegGF K t)
  rw [mul_comm]
  simpa only [v, z, map_mul, map_pow, map_add, map_one] using h

end KernelCancellation

/-! ### 6. Repaired rational identities and statement-discrepancy counterexamples -/

section RepairedRational

/-- Repaired iterated-division form of the kernel equation over any field `K`: when
$z (u - 1 - r_1)(u - 1 - r_2) = z - z u + z u^2 + 1 - u$ and $z$, $u - 1 - r_1$, $u - 1 - r_2$
are nonzero, dividing $(u^t(1 - u) + z F_1)$ successively by $u - 1 - r_2$ and $z(u - 1 - r_1)$
equals $(u^t(1 - u) + z F_1) / (z - z u + z u^2 + 1 - u)$. -/
theorem deutschKernel_div_eq {K : Type*} [Field K] (t : ℕ) {z u r₁ r₂ F1 : K}
    (hfac : z * (u - 1 - r₁) * (u - 1 - r₂) = z - z * u + z * u ^ 2 + 1 - u)
    (hz : z ≠ 0) (hr₁ : u - 1 - r₁ ≠ 0) (hr₂ : u - 1 - r₂ ≠ 0) :
    ((u ^ t * (1 - u) + z * F1) / (u - 1 - r₂)) / (z * (u - 1 - r₁)) =
      (u ^ t * (1 - u) + z * F1) / (z - z * u + z * u ^ 2 + 1 - u) := by
  have hden : z - z * u + z * u ^ 2 + 1 - u ≠ 0 := by
    rw [← hfac]; exact mul_ne_zero (mul_ne_zero hz hr₁) hr₂
  rw [div_div, div_eq_div_iff (mul_ne_zero hr₂ (mul_ne_zero hz hr₁)) hden, ← hfac]
  ring

/-- Counterexample on genuine real parameters (`v = 1 / 2`, `z = v / (1 + v + v ^ 2) = 2 / 7`,
`r₁ = deutschKernelRoot₁ z`, `r₂ = deutschKernelRoot₂ z`, `t = 0`, `u = 0`) showing that all
standing bounds (`0 < z ≤ 1 / 3`) and denominator nonvanishing conditions hold simultaneously, yet
the unshifted denominator expression printed on line 137 of `arXiv:2108.12797v1` evaluates to
`21 / 4` rather than the true value `7 / 6`. -/
theorem deutschKernel_printed_denom_counterexample :
    let v : ℝ := 1 / 2
    let z : ℝ := v / (1 + v + v ^ 2)
    let r₁ : ℝ := deutschKernelRoot₁ z
    let r₂ : ℝ := deutschKernelRoot₂ z
    let u : ℝ := 0
    0 < z ∧ z ≤ 1 / 3 ∧
      u - r₂ ≠ 0 ∧ z * (u - r₁) ≠ 0 ∧
      u - 1 - r₂ ≠ 0 ∧ z * (u - 1 - r₁) ≠ 0 ∧
      z - z * u + z * u ^ 2 + 1 - u ≠ 0 ∧
      ((u ^ 0 * (1 - u) + (1 + r₂) ^ 0 * r₂) / (u - r₂)) / (z * (u - r₁)) ≠
        ((u ^ 0 * (1 - u) + (1 + r₂) ^ 0 * r₂) / (u - 1 - r₂)) / (z * (u - 1 - r₁)) := by
  intro v z r₁ r₂ u
  have hv0 : (0 : ℝ) < v := by norm_num [v]
  have hv1 : v ≤ 1 := by norm_num [v]
  have hr₁ : r₁ = 2 := by
    change deutschKernelRoot₁ (v / (1 + v + v ^ 2)) = 2
    rw [deutschKernelRoot₁_param hv0 hv1]; norm_num [v]
  have hr₂ : r₂ = 1 / 2 := deutschKernelRoot₂_param hv0 hv1
  have hz : z = 2 / 7 := by norm_num [z, v]
  rw [hz, hr₁, hr₂]; norm_num [u]

private theorem coe_powerSeries_ne_zero_of_constantCoeff {R : Type*} [CommRing R]
    {P : PowerSeries R} (hP : PowerSeries.constantCoeff P ≠ 0) :
    ((P : PowerSeries R) : LaurentSeries R) ≠ 0 := fun h0 ↦
  hP (by
    have hps : P = 0 := HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
    rw [hps, map_zero])

/-- Formal Laurent-series disproof in `LaurentSeries (LaurentSeries ℚ)` at `t = 0`: with
$v = X \in \mathbb{Q}\mathopen{(\!(}v\mathclose{)\!)}$, $z = v / (1 + v + v^2)$, $r_1 = 1 / v$,
$r_2 = v$, and $u = X$, the unshifted fraction $((u^0(1 - u) + (1 + r_2)^0 r_2) / (u - r_2)) /
(z(u - r_1))$ does not equal $((u^0(1 - u) + (1 + r_2)^0 r_2) / (u - 1 - r_2)) /
(z(u - 1 - r_1))$. -/
theorem deutschKernel_printed_denom_laurent_ne :
    let v : LaurentSeries ℚ := ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ)
    let z : LaurentSeries (LaurentSeries ℚ) :=
      ((PowerSeries.C (v / (1 + v + v ^ 2)) : PowerSeries (LaurentSeries ℚ)) :
        LaurentSeries (LaurentSeries ℚ))
    let r₁ : LaurentSeries (LaurentSeries ℚ) :=
      ((PowerSeries.C (1 / v) : PowerSeries (LaurentSeries ℚ)) : LaurentSeries (LaurentSeries ℚ))
    let r₂ : LaurentSeries (LaurentSeries ℚ) :=
      ((PowerSeries.C v : PowerSeries (LaurentSeries ℚ)) : LaurentSeries (LaurentSeries ℚ))
    let u : LaurentSeries (LaurentSeries ℚ) :=
      ((PowerSeries.X : PowerSeries (LaurentSeries ℚ)) : LaurentSeries (LaurentSeries ℚ))
    ((u ^ 0 * (1 - u) + (1 + r₂) ^ 0 * r₂) / (u - r₂)) / (z * (u - r₁)) ≠
      ((u ^ 0 * (1 - u) + (1 + r₂) ^ 0 * r₂) / (u - 1 - r₂)) / (z * (u - 1 - r₁)) := by
  intro v z r₁ r₂ u heq
  have hv_ne : v ≠ 0 :=
    (map_ne_zero_iff (HahnSeries.ofPowerSeries ℤ ℚ) HahnSeries.ofPowerSeries_injective).mpr
      PowerSeries.X_ne_zero
  have h1v_ne : 1 + v ≠ 0 := laurent_one_add_X_ne_zero ℚ
  have h1rv_ne : 1 + 1 / v ≠ 0 := fun hsum ↦ by
    have hmul := congrArg (· * v) hsum
    rw [add_mul, one_mul, div_mul_cancel₀ _ hv_ne, zero_mul, add_comm] at hmul
    exact h1v_ne hmul
  have hz_ne : z ≠ 0 := coe_powerSeries_ne_zero_of_constantCoeff
    (by rw [PowerSeries.constantCoeff_C]; exact div_ne_zero hv_ne (laurent_trinom_X_ne_zero ℚ))
  have hnum_ne : u ^ 0 * (1 - u) + (1 + r₂) ^ 0 * r₂ ≠ 0 := by
    have hcoe : (((1 - PowerSeries.X + PowerSeries.C v : PowerSeries (LaurentSeries ℚ)) :
        LaurentSeries (LaurentSeries ℚ))) = u ^ 0 * (1 - u) + (1 + r₂) ^ 0 * r₂ := by
      simp [u, r₂]
    rw [← hcoe]
    exact coe_powerSeries_ne_zero_of_constantCoeff (by simpa using h1v_ne)
  have hd1 : u - r₂ ≠ 0 := by
    rw [show u - r₂ = (((PowerSeries.X - PowerSeries.C v : PowerSeries (LaurentSeries ℚ)) :
        LaurentSeries (LaurentSeries ℚ))) by simp [u, r₂]]
    exact coe_powerSeries_ne_zero_of_constantCoeff (by simpa using hv_ne)
  have hd2 : u - r₁ ≠ 0 := by
    rw [show u - r₁ = (((PowerSeries.X - PowerSeries.C (1 / v) : PowerSeries (LaurentSeries ℚ)) :
        LaurentSeries (LaurentSeries ℚ))) by simp [u, r₁]]
    exact coe_powerSeries_ne_zero_of_constantCoeff (by simpa using hv_ne)
  have hd3 : u - 1 - r₂ ≠ 0 := by
    rw [show u - 1 - r₂ = (((PowerSeries.X - 1 - PowerSeries.C v :
        PowerSeries (LaurentSeries ℚ)) : LaurentSeries (LaurentSeries ℚ))) by simp [u, r₂]]
    exact coe_powerSeries_ne_zero_of_constantCoeff (fun hc ↦ h1v_ne (by
      simp only [map_sub, PowerSeries.constantCoeff_X, map_one, PowerSeries.constantCoeff_C,
        zero_sub] at hc
      linear_combination -hc))
  have hd4 : u - 1 - r₁ ≠ 0 := by
    rw [show u - 1 - r₁ = (((PowerSeries.X - 1 - PowerSeries.C (1 / v) :
        PowerSeries (LaurentSeries ℚ)) : LaurentSeries (LaurentSeries ℚ))) by simp [u, r₁]]
    exact coe_powerSeries_ne_zero_of_constantCoeff (fun hc ↦ h1rv_ne (by
      simp only [map_sub, PowerSeries.constantCoeff_X, map_one, PowerSeries.constantCoeff_C,
        zero_sub] at hc
      linear_combination -hc))
  have hcross :
      (u ^ 0 * (1 - u) + (1 + r₂) ^ 0 * r₂) * ((u - 1 - r₂) * (z * (u - 1 - r₁))) =
        (u ^ 0 * (1 - u) + (1 + r₂) ^ 0 * r₂) * ((u - r₂) * (z * (u - r₁))) := by
    have h1 :
        (((u ^ 0 * (1 - u) + (1 + r₂) ^ 0 * r₂) / (u - r₂)) / (z * (u - r₁))) *
            (z * (u - r₁)) * (u - r₂) =
          u ^ 0 * (1 - u) + (1 + r₂) ^ 0 * r₂ := by
      rw [div_mul_cancel₀ _ (mul_ne_zero hz_ne hd2), div_mul_cancel₀ _ hd1]
    have h2 :
        (((u ^ 0 * (1 - u) + (1 + r₂) ^ 0 * r₂) / (u - 1 - r₂)) / (z * (u - 1 - r₁))) *
            (z * (u - 1 - r₁)) * (u - 1 - r₂) =
          u ^ 0 * (1 - u) + (1 + r₂) ^ 0 * r₂ := by
      rw [div_mul_cancel₀ _ (mul_ne_zero hz_ne hd4), div_mul_cancel₀ _ hd3]
    calc
      (u ^ 0 * (1 - u) + (1 + r₂) ^ 0 * r₂) * ((u - 1 - r₂) * (z * (u - 1 - r₁)))
        = (((u ^ 0 * (1 - u) + (1 + r₂) ^ 0 * r₂) / (u - r₂)) / (z * (u - r₁))) *
            (z * (u - r₁)) * (u - r₂) * ((u - 1 - r₂) * (z * (u - 1 - r₁))) := by rw [h1]
      _ = (((u ^ 0 * (1 - u) + (1 + r₂) ^ 0 * r₂) / (u - 1 - r₂)) / (z * (u - 1 - r₁))) *
            (z * (u - 1 - r₁)) * (u - 1 - r₂) * ((u - r₂) * (z * (u - r₁))) := by
            rw [heq]; ring
      _ = (u ^ 0 * (1 - u) + (1 + r₂) ^ 0 * r₂) * ((u - r₂) * (z * (u - r₁))) := by rw [h2]
  have hprod : (u - r₂) * (u - r₁) = (u - 1 - r₂) * (u - 1 - r₁) := by
    apply mul_left_cancel₀ (mul_ne_zero hnum_ne hz_ne)
    linear_combination -hcross
  have hlin : 2 * u - (1 + r₁ + r₂) = 0 := by linear_combination hprod
  have hps_lin :
      (2 * PowerSeries.X - (1 + PowerSeries.C (1 / v) + PowerSeries.C v) :
        PowerSeries (LaurentSeries ℚ)) = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    have hcoe : (((2 * PowerSeries.X - (1 + PowerSeries.C (1 / v) + PowerSeries.C v) :
        PowerSeries (LaurentSeries ℚ)) : LaurentSeries (LaurentSeries ℚ))) =
        2 * u - (1 + r₁ + r₂) := by simp [u, r₁, r₂, map_ofNat]
    rw [hcoe, hlin, map_zero]
  have hc1 := congrArg (PowerSeries.coeff 1) hps_lin
  have h2X : PowerSeries.coeff 1 (2 * PowerSeries.X : PowerSeries (LaurentSeries ℚ)) = 2 := by
    rw [show (2 : PowerSeries (LaurentSeries ℚ)) = PowerSeries.C 2 by rw [map_ofNat],
      PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one]
  have hconst : PowerSeries.coeff 1
      (1 + PowerSeries.C (1 / v) + PowerSeries.C v : PowerSeries (LaurentSeries ℚ)) = 0 := by
    rw [show (1 + PowerSeries.C (1 / v) + PowerSeries.C v : PowerSeries (LaurentSeries ℚ)) =
        PowerSeries.C (1 + 1 / v + v) by rw [← map_one PowerSeries.C, ← map_add, ← map_add],
      PowerSeries.coeff_C, ite_eq_right one_ne_zero]
  rw [map_sub (PowerSeries.coeff 1), h2X, hconst, sub_zero, map_zero] at hc1
  have hcoe2 : (((2 : PowerSeries ℚ) : LaurentSeries ℚ)) = 0 := by rw [map_ofNat]; exact hc1
  have h2ps : (2 : PowerSeries ℚ) = 0 :=
    HahnSeries.ofPowerSeries_injective (Γ := ℤ) (hcoe2.trans (map_zero _).symm)
  have h2q := congrArg PowerSeries.constantCoeff h2ps
  rw [map_ofNat, map_zero] at h2q
  norm_num at h2q

/-- Exact division-free polynomial factorization of $u^t (1 - u) + v (1 + v)^t$ by $(u - 1 - v)$
over any commutative ring `A`, restoring the $u^k$ factor inside the sum. -/
theorem deutschKernel_num_factor {A : Type*} [CommRing A] (t : ℕ) (u v : A) :
    u ^ t * (1 - u) + v * (1 + v) ^ t =
      (u - 1 - v) * (-v * (∑ k ∈ Finset.range t, (1 + v) ^ (t - 1 - k) * u ^ k) - u ^ t) := by
  induction t with
  | zero => simp; ring
  | succ n ih =>
    have hsum :
        (∑ k ∈ Finset.range (n + 1), (1 + v) ^ (n - k) * u ^ k) =
          (1 + v) * (∑ k ∈ Finset.range n, (1 + v) ^ (n - 1 - k) * u ^ k) + u ^ n := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [show n - k = n - 1 - k + 1 by have := Finset.mem_range.mp hk; omega, pow_succ']
      ring
    simp only [Nat.add_sub_cancel, hsum]
    calc u ^ (n + 1) * (1 - u) + v * (1 + v) ^ (n + 1)
        = (1 + v) * (u ^ n * (1 - u) + v * (1 + v) ^ n) +
            (u - 1 - v) * (u ^ n * (1 - u)) := by ring
      _ = (1 + v) * ((u - 1 - v) *
            (-v * (∑ k ∈ Finset.range n, (1 + v) ^ (n - 1 - k) * u ^ k) - u ^ n)) +
            (u - 1 - v) * (u ^ n * (1 - u)) := by rw [ih]
      _ = (u - 1 - v) *
            (-v * ((1 + v) * (∑ k ∈ Finset.range n, (1 + v) ^ (n - 1 - k) * u ^ k) + u ^ n) -
              u ^ (n + 1)) := by ring

/-- Exact quotient $(u^t (1 - u) + v (1 + v)^t) / (u - 1 - v)$ over any field `K` when
`u - 1 - v ≠ 0`. -/
theorem deutschKernel_num_div {K : Type*} [Field K] (t : ℕ) {u v : K} (hu : u - 1 - v ≠ 0) :
    (u ^ t * (1 - u) + v * (1 + v) ^ t) / (u - 1 - v) =
      -v * (∑ k ∈ Finset.range t, (1 + v) ^ (t - 1 - k) * u ^ k) - u ^ t := by
  rw [deutschKernel_num_factor, mul_div_cancel_left₀ _ hu]

/-- Rational counterexample at `t = 2`, `u = 0`, `v = 1` in `ℚ` (`u - 1 - v = -2 ≠ 0`): the
quotient `(u ^ 2 * (1 - u) + v * (1 + v) ^ 2) / (u - 1 - v)` equals `-2`, whereas omitting `u ^ k`
as printed on line 145 of `arXiv:2108.12797v1` gives `-3`. -/
theorem deutschKernel_num_printed_counterexample :
    let u : ℚ := 0
    let v : ℚ := 1
    u - 1 - v ≠ 0 ∧
      (u ^ 2 * (1 - u) + v * (1 + v) ^ 2) / (u - 1 - v) ≠
        -v * (∑ k ∈ Finset.range 2, (1 + v) ^ (2 - 1 - k)) - u ^ 2 := by
  intro u v
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [u, v]

/-- Polynomial counterexample in `Polynomial ℚ` at `t = 2`, `v = 1`: omitting the factor `X ^ k`
inside the sum breaks the polynomial factorization of `X ^ 2 * (1 - X) + 1 * (1 + 1) ^ 2`. -/
theorem deutschKernel_num_printed_poly_ne :
    (Polynomial.X : Polynomial ℚ) ^ 2 * (1 - Polynomial.X) + 1 * (1 + 1) ^ 2 ≠
      (Polynomial.X - 1 - 1) *
        (-1 * (∑ k ∈ Finset.range 2, (1 + (1 : Polynomial ℚ)) ^ (2 - 1 - k)) -
          Polynomial.X ^ 2) := by
  intro heq
  have hev := congrArg (Polynomial.eval 0) heq
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hev
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_neg] at hev
  norm_num at hev

/-- Geometric-series reciprocal preparation over a field `K`:
$1 / (z(u - 1 - r_1)) = -1 / (z(1 + r_1)(1 - u / (1 + r_1)))$ whenever $z \ne 0$,
$1 + r_1 \ne 0$, and $u - 1 - r_1 \ne 0$. -/
theorem deutschKernel_inv_factor {K : Type*} [Field K] {z u r₁ : K}
    (hz : z ≠ 0) (hr₁ : 1 + r₁ ≠ 0) (hu : u - 1 - r₁ ≠ 0) :
    1 / (z * (u - 1 - r₁)) = -1 / (z * (1 + r₁) * (1 - u / (1 + r₁))) := by
  have hsub : (1 + r₁) * (1 - u / (1 + r₁)) = -(u - 1 - r₁) := by
    rw [mul_sub, mul_one, mul_div_cancel₀ u hr₁]; ring
  have hden1 : z * (u - 1 - r₁) ≠ 0 := mul_ne_zero hz hu
  have hden2 : z * (1 + r₁) * (1 - u / (1 + r₁)) ≠ 0 := by
    rw [mul_assoc, hsub, mul_neg]; exact neg_ne_zero.mpr hden1
  rw [div_eq_div_iff hden1 hden2, mul_assoc, hsub]; ring

end RepairedRational

/-! ### 7. Coefficient extraction `[u^j] F(z, u)` and special cases `t = 0`, `j = 0` -/

section CoeffExtraction

private theorem one_sub_C_mul_X_mul_geom {S : Type*} [CommRing S] (w : S) :
    (1 - PowerSeries.C w * PowerSeries.X) * PowerSeries.mk (fun ℓ ↦ w ^ ℓ) = 1 := by
  refine PowerSeries.ext fun ℓ ↦ ?_
  cases ℓ with
  | zero => simp
  | succ ℓ =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, pow_succ', sub_self,
      PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero ℓ)]

private theorem inv_oneAddXUnit_pow_eq_zpow {R : Type*} [CommRing R] (ℓ : ℕ) :
    (↑(oneAddXUnit R)⁻¹ : PowerSeries R) ^ (ℓ + 1) =
      (((oneAddXUnit R) ^ (-((ℓ + 1 : ℕ) : ℤ)) : (PowerSeries R)ˣ) : PowerSeries R) := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]

/-- Explicit Section 2 convolution formula in `PowerSeries R` over any commutative ring `R`:
substituting $z = \mathrm{deutschSubstSeries}(R) = v / (1 + v + v^2)$ into $f_j(z)$ yields the
finite sum of unit powers of $1 + v$. -/
theorem subst_deutschNonnegGF_eq_conv_units (R : Type*) [CommRing R] (t j : ℕ) :
    let v : PowerSeries R := PowerSeries.X
    (deutschNonnegGF R t j).subst (deutschSubstSeries R) =
      (∑ k ∈ Finset.range (min t (j + 1)),
        v * (1 + v) ^ (t - 1 - k) * (1 + v + v ^ 2) * v ^ (j - k) *
          (((oneAddXUnit R) ^ (-((j - k + 1 : ℕ) : ℤ)) : (PowerSeries R)ˣ) : PowerSeries R)) +
      (if t ≤ j then
        (1 + v + v ^ 2) * v ^ (j - t) *
          (((oneAddXUnit R) ^ (-((j - t + 1 : ℕ) : ℤ)) : (PowerSeries R)ˣ) : PowerSeries R)
       else 0) := by
  intro v
  let z₀ : PowerSeries R := deutschSubstSeries R
  let u : PowerSeries (PowerSeries R) := PowerSeries.X
  let Φ : PowerSeries (PowerSeries R) →+* PowerSeries (PowerSeries R) :=
    PowerSeries.map (deutschSubstAlgHom R).toRingHom
  set G : PowerSeries (PowerSeries R) := Φ (deutschBivarSeries R t) with hG_def
  have hG_coeff : PowerSeries.coeff j G = (deutschNonnegGF R t j).subst z₀ := by
    rw [hG_def, PowerSeries.coeff_map, coeff_deutschBivarSeries, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, deutschSubstAlgHom_apply]
  have hΦ_X : Φ (PowerSeries.C PowerSeries.X) = PowerSeries.C z₀ := by
    rw [PowerSeries.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, deutschSubstAlgHom_apply,
      PowerSeries.subst_X (hasSubst_deutschSubstSeries R)]
  have hΦ_F1 :
      Φ (PowerSeries.C PowerSeries.X * PowerSeries.C (deutschTotalNonnegGF R t)) =
        PowerSeries.C ((1 + v) ^ t * v) := by
    rw [map_mul, hΦ_X, PowerSeries.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      deutschSubstAlgHom_apply, ← map_mul, deutschSubstSeries_mul_subst_deutschTotalNonnegGF R t]
  have hker_subst :
      (PowerSeries.C z₀ - PowerSeries.C z₀ * u + PowerSeries.C z₀ * u ^ 2 + 1 - u) * G =
        u ^ t * (1 - u) + PowerSeries.C ((1 + v) ^ t * v) := by
    have hker := congrArg Φ (deutschBivarSeries_kernel_eq R t)
    rw [map_mul, ← hG_def, map_sub, map_add, map_add, map_sub, map_mul, map_mul, map_pow, map_one,
      map_add, map_mul, map_pow, map_sub, map_one, PowerSeries.map_X, hΦ_X, hΦ_F1] at hker
    exact hker
  have htri_mul :
      PowerSeries.C (1 + v + v ^ 2) *
          (PowerSeries.C z₀ - PowerSeries.C z₀ * u + PowerSeries.C z₀ * u ^ 2 + 1 - u) =
        -(u - PowerSeries.C (1 + v)) * (PowerSeries.C (1 + v) - PowerSeries.C v * u) := by
    have hcz : PowerSeries.C (1 + v + v ^ 2) * PowerSeries.C z₀ =
        (PowerSeries.C v : PowerSeries (PowerSeries R)) := by
      rw [← map_mul, mul_comm, deutschSubstSeries_mul_trinom]
    have h1v : (PowerSeries.C (1 + v) : PowerSeries (PowerSeries R)) = 1 + PowerSeries.C v := by
      rw [map_add, map_one]
    have htri_c :
        (PowerSeries.C (1 + v + v ^ 2) : PowerSeries (PowerSeries R)) =
          1 + PowerSeries.C v + PowerSeries.C v ^ 2 := by
      rw [map_add, map_add, map_one, map_pow]
    rw [h1v]
    rw [htri_c] at hcz ⊢
    linear_combination (1 - u + u ^ 2) * hcz
  let numPoly : PowerSeries (PowerSeries R) :=
    PowerSeries.C v *
      (∑ k ∈ Finset.range t, PowerSeries.C ((1 + v) ^ (t - 1 - k)) * u ^ k) + u ^ t
  have hrhs_fac :
      u ^ t * (1 - u) + PowerSeries.C ((1 + v) ^ t * v) =
        -(u - PowerSeries.C (1 + v)) * numPoly := by
    have hfac := deutschKernel_num_factor t u (PowerSeries.C v)
    have hcv : PowerSeries.C ((1 + v) ^ t * v) =
        PowerSeries.C v * (1 + PowerSeries.C v) ^ t := by
      rw [mul_comm, map_mul, map_pow, map_add, map_one]
    have hsum_c :
        (∑ k ∈ Finset.range t, (1 + PowerSeries.C v) ^ (t - 1 - k) * u ^ k) =
          ∑ k ∈ Finset.range t, PowerSeries.C ((1 + v) ^ (t - 1 - k)) * u ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [map_pow, map_add, map_one]
    rw [hcv, hfac, hsum_c,
      show (PowerSeries.C (1 + v) : PowerSeries (PowerSeries R)) = 1 + PowerSeries.C v by
        rw [map_add, map_one]]
    dsimp only [numPoly]; ring
  have hprod_eq :
      -(u - PowerSeries.C (1 + v)) * ((PowerSeries.C (1 + v) - PowerSeries.C v * u) * G) =
        -(u - PowerSeries.C (1 + v)) * (PowerSeries.C (1 + v + v ^ 2) * numPoly) := by
    calc -(u - PowerSeries.C (1 + v)) * ((PowerSeries.C (1 + v) - PowerSeries.C v * u) * G)
        = PowerSeries.C (1 + v + v ^ 2) *
            ((PowerSeries.C z₀ - PowerSeries.C z₀ * u + PowerSeries.C z₀ * u ^ 2 + 1 - u) * G) := by
          rw [← mul_assoc, ← htri_mul, mul_assoc]
      _ = PowerSeries.C (1 + v + v ^ 2) *
            (u ^ t * (1 - u) + PowerSeries.C ((1 + v) ^ t * v)) := by rw [hker_subst]
      _ = -(u - PowerSeries.C (1 + v)) * (PowerSeries.C (1 + v + v ^ 2) * numPoly) := by
          rw [hrhs_fac]; ring
  have hu_unit : IsUnit (-(u - PowerSeries.C (1 + v))) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    rw [show PowerSeries.constantCoeff (-(u - PowerSeries.C (1 + v))) =
        (oneAddXUnit R : PowerSeries R) by simp [u, v, val_oneAddXUnit]]
    exact (oneAddXUnit R).isUnit
  have hlin_eq :
      (PowerSeries.C (1 + v) - PowerSeries.C v * u) * G =
        PowerSeries.C (1 + v + v ^ 2) * numPoly :=
    hu_unit.mul_left_cancel hprod_eq
  let w : PowerSeries R := v * (↑(oneAddXUnit R)⁻¹ : PowerSeries R)
  let Kinv : PowerSeries (PowerSeries R) :=
    PowerSeries.C (↑(oneAddXUnit R)⁻¹ : PowerSeries R) * PowerSeries.mk (fun ℓ ↦ w ^ ℓ)
  have hKinv_mul :
      Kinv * (PowerSeries.C (1 + v) - PowerSeries.C v * u) = 1 := by
    have hfactor :
        PowerSeries.C (1 + v) - PowerSeries.C v * u =
          PowerSeries.C (oneAddXUnit R : PowerSeries R) * (1 - PowerSeries.C w * u) := by
      have hw : (oneAddXUnit R : PowerSeries R) * w = v := by
        calc (oneAddXUnit R : PowerSeries R) * (v * (↑(oneAddXUnit R)⁻¹ : PowerSeries R))
            = v * ((oneAddXUnit R : PowerSeries R) * (↑(oneAddXUnit R)⁻¹ : PowerSeries R)) := by
              ring
          _ = v := by rw [Units.mul_inv, mul_one]
      rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, hw, val_oneAddXUnit]
    calc Kinv * (PowerSeries.C (1 + v) - PowerSeries.C v * u)
        = (PowerSeries.C (↑(oneAddXUnit R)⁻¹ : PowerSeries R) *
            PowerSeries.C (oneAddXUnit R : PowerSeries R)) *
            ((1 - PowerSeries.C w * u) * PowerSeries.mk (fun ℓ ↦ w ^ ℓ)) := by
          rw [hfactor]; dsimp only [Kinv, u]; ring
      _ = 1 := by rw [← map_mul, Units.inv_mul, map_one, one_mul, one_sub_C_mul_X_mul_geom]
  have hG_explicit : G = numPoly * (PowerSeries.C (1 + v + v ^ 2) * Kinv) := by
    calc G = 1 * G := (one_mul G).symm
      _ = Kinv * ((PowerSeries.C (1 + v) - PowerSeries.C v * u) * G) := by
          rw [← mul_assoc, hKinv_mul]
      _ = Kinv * (PowerSeries.C (1 + v + v ^ 2) * numPoly) := by rw [hlin_eq]
      _ = numPoly * (PowerSeries.C (1 + v + v ^ 2) * Kinv) := by ring
  let H : PowerSeries (PowerSeries R) := PowerSeries.C (1 + v + v ^ 2) * Kinv
  have hH_coeff : ∀ ℓ : ℕ, PowerSeries.coeff ℓ H =
      (1 + v + v ^ 2) * v ^ ℓ *
        (((oneAddXUnit R) ^ (-((ℓ + 1 : ℕ) : ℤ)) : (PowerSeries R)ˣ) : PowerSeries R) := by
    intro ℓ
    simp only [H, Kinv, w, ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk, mul_pow, ← inv_oneAddXUnit_pow_eq_zpow]
    ring
  rw [← hG_coeff, hG_explicit]
  change PowerSeries.coeff j (numPoly * H) = _
  dsimp only [numPoly]
  rw [add_mul, map_add (PowerSeries.coeff j), Finset.mul_sum, Finset.sum_mul,
    map_sum (PowerSeries.coeff j)]
  congr 1
  · have hsum_ite :
        (∑ x ∈ Finset.range t,
          PowerSeries.coeff j
            (PowerSeries.C v * (PowerSeries.C ((1 + v) ^ (t - 1 - x)) * u ^ x) * H)) =
        ∑ x ∈ Finset.range t,
          if x ≤ j then
            v * (1 + v) ^ (t - 1 - x) * PowerSeries.coeff (j - x) H
          else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show PowerSeries.C v * (PowerSeries.C ((1 + v) ^ (t - 1 - k)) * u ^ k) * H =
            PowerSeries.C (v * (1 + v) ^ (t - 1 - k)) * (u ^ k * H) by rw [map_mul]; ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      split_ifs <;> simp
    rw [hsum_ite, ← Finset.sum_subset (Finset.range_mono (min_le_left t (j + 1)))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≤ j := by have := Finset.mem_range.mp hk; omega
      simp only [hkj, ↓reduceIte, hH_coeff (j - k)]
      ring
    · intro k hk hnot
      rw [ite_eq_right (by rw [Finset.mem_range] at hk hnot; omega)]
  · rw [show PowerSeries.coeff j (u ^ t * H) =
        if t ≤ j then PowerSeries.coeff (j - t) H else 0 from PowerSeries.coeff_X_pow_mul' H t j]
    split_ifs
    · rw [hH_coeff (j - t)]
    · rfl

/-- Field fraction form of the Section 2 convolution formula in `LaurentSeries K` over any field
`K`: under $z = v / (1 + v + v^2)$, $f_j(z)$ expands as a finite sum of rational powers of $v$
and $1 + v$. -/
theorem coe_subst_deutschNonnegGF_eq_conv_div (K : Type*) [Field K] (t j : ℕ) :
    let v : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
    (((deutschNonnegGF K t j).subst (deutschSubstSeries K) : PowerSeries K) : LaurentSeries K) =
      (∑ k ∈ Finset.range (min t (j + 1)),
        v * (1 + v) ^ (t - 1 - k) * ((1 + v + v ^ 2) * v ^ (j - k) / (1 + v) ^ (j - k + 1))) +
      (if t ≤ j then (1 + v + v ^ 2) * v ^ (j - t) / (1 + v) ^ (j - t + 1) else 0) := by
  intro v
  have hunit_div : ∀ ℓ : ℕ,
      ((((oneAddXUnit K) ^ (-((ℓ + 1 : ℕ) : ℤ)) : (PowerSeries K)ˣ) : PowerSeries K) :
        LaurentSeries K) = ((1 + v) ^ (ℓ + 1))⁻¹ := fun ℓ ↦ by
    rw [coe_powerSeries_unit_zpow, val_oneAddXUnit, PowerSeries.coe_add, PowerSeries.coe_one,
      zpow_neg, zpow_natCast]
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K)
    (subst_deutschNonnegGF_eq_conv_units K t j)
  rw [h, map_add, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [v, map_mul, map_pow, map_add, map_one]
    rw [hunit_div (j - k), div_eq_mul_inv]; ring
  · split_ifs
    · simp only [v, map_mul, map_pow, map_add, map_one]
      rw [hunit_div (j - t), div_eq_mul_inv]
    · simp

/-- Algebraic bridge in `LaurentSeries K` over a field `K` identifying the reciprocal factor
$1 / (z (1 + r_1)^{\ell + 1})$ (with $z = \mathrm{deutschSubstSeries}(K)$ and $r_1 = 1 / v$) with
$(1 + v + v^2) v^\ell / (1 + v)^{\ell + 1}$. -/
theorem laurent_inv_deutschSubstSeries_mul_one_add_inv_pow (K : Type*) [Field K] (ℓ : ℕ) :
    let v : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
    let z : LaurentSeries K := ((deutschSubstSeries K : PowerSeries K) : LaurentSeries K)
    let r₁ : LaurentSeries K := 1 / v
    1 / (z * (1 + r₁) ^ (ℓ + 1)) = (1 + v + v ^ 2) * v ^ ℓ / (1 + v) ^ (ℓ + 1) := by
  intro v z r₁
  have hv_ne : v ≠ 0 :=
    (map_ne_zero_iff (HahnSeries.ofPowerSeries ℤ K) HahnSeries.ofPowerSeries_injective).mpr
      PowerSeries.X_ne_zero
  have htri_ne : 1 + v + v ^ 2 ≠ 0 := laurent_trinom_X_ne_zero K
  have h1v_ne : 1 + v ≠ 0 := laurent_one_add_X_ne_zero K
  have h1r : 1 + r₁ = (1 + v) / v := by dsimp only [r₁]; field_simp [hv_ne]; ring
  have hz : z = v / (1 + v + v ^ 2) := coe_deutschSubstSeries K
  rw [hz, h1r, div_pow]
  field_simp [hv_ne, htri_ne, h1v_ne]; ring

/-- Direct $(z, r_1)$-form of the Section 2 convolution formula in `LaurentSeries K` over any
field `K`, expressed via $1 / (z (1 + r_1)^{\ell + 1})$ with $r_1 = 1 / v$. -/
theorem coe_subst_deutschNonnegGF_eq_conv_kernelRoot (K : Type*) [Field K] (t j : ℕ) :
    let v : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
    let z : LaurentSeries K := ((deutschSubstSeries K : PowerSeries K) : LaurentSeries K)
    let r₁ : LaurentSeries K := 1 / v
    (((deutschNonnegGF K t j).subst (deutschSubstSeries K) : PowerSeries K) : LaurentSeries K) =
      (∑ k ∈ Finset.range (min t (j + 1)),
        v * (1 + v) ^ (t - 1 - k) * (1 / (z * (1 + r₁) ^ (j - k + 1)))) +
      (if t ≤ j then 1 / (z * (1 + r₁) ^ (j - t + 1)) else 0) := by
  intro v z r₁
  rw [coe_subst_deutschNonnegGF_eq_conv_div K t j]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by
      rw [laurent_inv_deutschSubstSeries_mul_one_add_inv_pow K (j - k)]
  · split_ifs
    · rw [laurent_inv_deutschSubstSeries_mul_one_add_inv_pow K (j - t)]
    · rfl

/-- Special case $t = 0$ in `PowerSeries R` over any commutative ring `R`:
$f_j(z) = (1 + v + v^2) v^j (1 + v)^{-(j + 1)}$. -/
theorem subst_deutschNonnegGF_zero_left_units (R : Type*) [CommRing R] (j : ℕ) :
    let v : PowerSeries R := PowerSeries.X
    (deutschNonnegGF R 0 j).subst (deutschSubstSeries R) =
      (1 + v + v ^ 2) * v ^ j *
        (((oneAddXUnit R) ^ (-((j + 1 : ℕ) : ℤ)) : (PowerSeries R)ˣ) : PowerSeries R) := by
  intro v
  rw [subst_deutschNonnegGF_eq_conv_units R 0 j]
  simp [v]

/-- Special case $t = 0$ in `LaurentSeries K` over any field `K`, expressing $f_j(z)$ both via
$1 / (z (1 + r_1)^{j + 1})$ ($r_1 = 1 / v$) and as $(1 + v + v^2) v^j / (1 + v)^{j + 1}$. -/
theorem coe_subst_deutschNonnegGF_zero_left_kernelRoot (K : Type*) [Field K] (j : ℕ) :
    let v : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
    let z : LaurentSeries K := ((deutschSubstSeries K : PowerSeries K) : LaurentSeries K)
    let r₁ : LaurentSeries K := 1 / v
    (((deutschNonnegGF K 0 j).subst (deutschSubstSeries K) : PowerSeries K) : LaurentSeries K) =
        1 / (z * (1 + r₁) ^ (j + 1)) ∧
      1 / (z * (1 + r₁) ^ (j + 1)) = (1 + v + v ^ 2) * v ^ j / (1 + v) ^ (j + 1) := by
  intro v z r₁
  refine ⟨?_, laurent_inv_deutschSubstSeries_mul_one_add_inv_pow K j⟩
  rw [coe_subst_deutschNonnegGF_eq_conv_kernelRoot K 0 j]
  simp only [Nat.zero_min, Finset.range_zero, Finset.sum_empty, zero_add, Nat.zero_le,
    ↓reduceIte, Nat.sub_zero]
  rfl

/-- Special case $j = 0$, $1 \le t$ in `PowerSeries R` over any commutative ring `R`:
$f_0(z) = v (1 + v + v^2) (1 + v)^{t - 2}$. -/
theorem subst_deutschNonnegGF_zero_right_units (R : Type*) [CommRing R] {t : ℕ} (ht : 1 ≤ t) :
    let v : PowerSeries R := PowerSeries.X
    (deutschNonnegGF R t 0).subst (deutschSubstSeries R) =
      v * (1 + v + v ^ 2) *
        (((oneAddXUnit R) ^ ((t : ℤ) - 2) : (PowerSeries R)ˣ) : PowerSeries R) := by
  intro v
  rw [subst_deutschNonnegGF_eq_conv_units R t 0, Nat.min_eq_right ht, Finset.sum_range_one,
    ite_eq_right (by omega : ¬ t ≤ 0), add_zero, Nat.sub_zero, pow_zero, mul_one]
  have hu :
      (1 + PowerSeries.X) ^ (t - 1) *
          (((oneAddXUnit R) ^ (-((1 : ℕ) : ℤ)) : (PowerSeries R)ˣ) : PowerSeries R) =
        (((oneAddXUnit R) ^ ((t : ℤ) - 2) : (PowerSeries R)ˣ) : PowerSeries R) := by
    rw [show (1 + PowerSeries.X : PowerSeries R) ^ (t - 1) =
        (((oneAddXUnit R) ^ (((t - 1 : ℕ) : ℤ)) : (PowerSeries R)ˣ) : PowerSeries R) by
          rw [zpow_natCast, Units.val_pow_eq_pow_val, val_oneAddXUnit],
      ← Units.val_mul, ← zpow_add]
    congr 2; omega
  dsimp only [v]
  linear_combination PowerSeries.X * (1 + PowerSeries.X + PowerSeries.X ^ 2) * hu

/-- Special case $j = 0$, $1 \le t$ in `LaurentSeries K` over any field `K`, proving both the
kernel-root identity $f_0(z) = v (1 + v)^{t - 1} / (z (1 + r_1))$ ($r_1 = 1 / v$) and its
simplified form $v (1 + v + v^2) (1 + v)^{t - 2}$. -/
theorem coe_subst_deutschNonnegGF_zero_right_kernelRoot (K : Type*) [Field K] {t : ℕ}
    (ht : 1 ≤ t) :
    let v : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
    let z : LaurentSeries K := ((deutschSubstSeries K : PowerSeries K) : LaurentSeries K)
    let r₁ : LaurentSeries K := 1 / v
    (((deutschNonnegGF K t 0).subst (deutschSubstSeries K) : PowerSeries K) : LaurentSeries K) =
        v * (1 + v) ^ (t - 1) * (1 / (z * (1 + r₁))) ∧
      v * (1 + v) ^ (t - 1) * (1 / (z * (1 + r₁))) =
        v * (1 + v + v ^ 2) * (1 + v) ^ ((t : ℤ) - 2) := by
  intro v z r₁
  have h1 :
      (((deutschNonnegGF K t 0).subst (deutschSubstSeries K) : PowerSeries K) : LaurentSeries K) =
        v * (1 + v) ^ (t - 1) * (1 / (z * (1 + r₁))) := by
    rw [coe_subst_deutschNonnegGF_eq_conv_kernelRoot K t 0, Nat.min_eq_right ht,
      Finset.sum_range_one, ite_eq_right (by omega : ¬ t ≤ 0), add_zero, Nat.sub_zero, pow_one]
  have h2 :
      (((deutschNonnegGF K t 0).subst (deutschSubstSeries K) : PowerSeries K) : LaurentSeries K) =
        v * (1 + v + v ^ 2) * (1 + v) ^ ((t : ℤ) - 2) := by
    have h := congrArg (HahnSeries.ofPowerSeries ℤ K)
      (subst_deutschNonnegGF_zero_right_units K ht)
    rw [h, map_mul, map_mul, coe_powerSeries_unit_zpow, val_oneAddXUnit]
    simp [v]
  exact ⟨h1, h1.symm.trans h2⟩

end CoeffExtraction

end

end Papers.arxiv_2108_12797
