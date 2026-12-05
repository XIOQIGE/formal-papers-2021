module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cocommutative q-cycle coalgebra structures on the dual of the truncated
   polynomial algebra", arXiv:2107.08340 (v1), https://arxiv.org/abs/2107.08340. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2107_08340.StandardCycleGenerating

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Differential Operators `∂_x^v`, `∂_y^u`, and `∂^k` in `K⟦x, y⟧`

Following Subsection 3.1 (lines 693–850) of Guccione, Guccione, and Valqui (`arXiv:2107.08340v1`),
this module establishes the formal substitution/differential operators `∂_x^v` (`sccPartialX1`),
their bivariate extensions `∂_x^v`, `∂_y^u`, and `∂^k` (`sccPartialX`, `sccPartialY`,
`sccPartial`), the binomial expansion of `\mathfrak{p}_{d+w, v}^w`, the operator identity
`∑_{h=1}^u \mathfrak{p}_{uv}^h ℓ_h = (∂_x^v ℓ)_u`, the identification `(∂^j G)_{ik} = R(i, j, k)`,
and the reduction of `SatisfiesBraidPolyEq (sccCoeff f v₀)` to symmetry of `(∂^j G)_{ik}`.

## Main declarations

* `Papers.arxiv_2107_08340.bivarYCoeff_zero_subst_X_add`,
  `Papers.arxiv_2107_08340.bivarYCoeff_pos_subst_X_add`,
  `Papers.arxiv_2107_08340.pderiv_subst_bivar`,
  `Papers.arxiv_2107_08340.pderiv_zero_bivarSubstY`,
  `Papers.arxiv_2107_08340.pderiv_one_bivarSubstY`,
  `Papers.arxiv_2107_08340.bivarYCoeff_subst_of_yCoeff_zero`:
  bivariate power series substitution and chain-rule helpers.
* `Papers.arxiv_2107_08340.sccPartialX1`, `Papers.arxiv_2107_08340.sccPartialX`,
  `Papers.arxiv_2107_08340.sccPartialY`, `Papers.arxiv_2107_08340.sccPartial`:
  formal differential operators `∂_x^v`, `∂_y^u`, and `∂^k`.
* `Papers.arxiv_2107_08340.sccCoeff_eq_sum_choose_sccOverG`,
  `Papers.arxiv_2107_08340.sum_sccCoeff_mul_coeff`,
  `Papers.arxiv_2107_08340.bivarYCoeff_sccPartial_sccBigG_eq`,
  `Papers.arxiv_2107_08340.bivarCoeff_sccPartial_sccBigG`,
  `Papers.arxiv_2107_08340.satisfiesBraidPolyEq_of_bivarCoeff_sccPartial_symm`:
  binomial formula for `\mathfrak{p}`, differential realization of `\mathfrak{p}`-sums,
  identification `(∂^j G)_{ik} = R(i, j, k)`, and symmetry reduction of the braid equation.

## Source correspondence

* `main.tex` (`arXiv:2107.08340v1`, Subsection 3.1, lines 693–850):
  ``, ``,
  ``, ``,
  ``, ``,
  ``, ``, ``,
  ``.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08340

open PowerSeries

/-! ### 1. Bivariate Substitution and Partial Derivative Helpers -/

section GeneralHelpers

variable {K : Type*} [Field K]

/-- Vanishing of `coeff v (s ^ k)` for `v < k` whenever `coeff 0 s = 0`. -/
theorem coeff_pow_eq_zero_of_lt {s : PowerSeries K} (hs0 : coeff 0 s = 0)
    {k v : ℕ} (hvk : v < k) : coeff v (s ^ k) = 0 := by
  induction k generalizing v with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, coeff_mul]; refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rcases Nat.eq_zero_or_pos ab.2 with h2 | h2
    · rw [h2, hs0, mul_zero]
    · rw [ih (by omega), zero_mul]

/-- Vanishing of `bivarYCoeff v (Q ^ k)` for `v < k` whenever `bivarYCoeff 0 Q = 0`. -/
theorem bivarYCoeff_pow_eq_zero_of_lt {Q : MvPowerSeries (Fin 2) K}
    (hQ0 : bivarYCoeff 0 Q = 0) {k v : ℕ} (hvk : v < k) : bivarYCoeff v (Q ^ k) = 0 := by
  induction k generalizing v with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, bivarYCoeff_mul]; refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rcases Nat.eq_zero_or_pos ab.2 with h2 | h2
    · rw [h2, hQ0, mul_zero]
    · rw [ih (by omega), zero_mul]

/-- Vanishing of `bivarYCoeff v (Q ^ k)` for `v < k * m` when `bivarYCoeff j Q = 0` for `j < m`. -/
theorem bivarYCoeff_pow_eq_zero_of_gap {Q : MvPowerSeries (Fin 2) K} {m : ℕ}
    (hQ : ∀ j < m, bivarYCoeff j Q = 0) {k v : ℕ} (hvk : v < k * m) :
    bivarYCoeff v (Q ^ k) = 0 := by
  induction k generalizing v with
  | zero => simp at hvk
  | succ k ih =>
    rw [pow_succ, bivarYCoeff_mul]; refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    by_cases h2 : ab.2 < m
    · rw [hQ ab.2 h2, mul_zero]
    · rw [ih (by rw [Nat.succ_mul] at hvk; omega), zero_mul]

private lemma bivarCoeff_pow_eq_zero_of_constantCoeff_zero {A : MvPowerSeries (Fin 2) K}
    (hA : MvPowerSeries.constantCoeff A = 0) {u v k : ℕ} (h : u + v < k) :
    bivarCoeff u v (A ^ k) = 0 := by
  induction k generalizing u v with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, ← coeff_bivarYCoeff, bivarYCoeff_mul, map_sum]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab; rw [coeff_mul]
    refine Finset.sum_eq_zero fun cd hcd ↦ ?_
    rw [Finset.mem_antidiagonal] at hcd; rw [coeff_bivarYCoeff, coeff_bivarYCoeff]
    by_cases h0 : cd.2 = 0 ∧ ab.2 = 0
    · rw [h0.1, h0.2, ← constantCoeff_bivar, hA, mul_zero]
    · rw [ih (by omega), zero_mul]

/-- Reindex a sum over `Finset.antidiagonal n` as `∑ a ∈ Finset.range (n + 1), g (a, n - a)`. -/
theorem sum_antidiagonal_eq_sum_range_sub {M : Type*} [AddCommMonoid M] (n : ℕ)
    (g : ℕ × ℕ → M) :
    ∑ ab ∈ Finset.antidiagonal n, g ab = ∑ a ∈ Finset.range (n + 1), g (a, n - a) := by
  refine Finset.sum_bij (fun ab _ ↦ ab.1) (fun ab hab ↦ ?_) (fun ab₁ hab₁ ab₂ hab₂ h ↦ ?_)
    (fun a ha ↦ ⟨(a, n - a), ?_, rfl⟩) (fun ab hab ↦ ?_)
  · rw [Finset.mem_antidiagonal] at hab; rw [Finset.mem_range]; omega
  · rw [Finset.mem_antidiagonal] at hab₁ hab₂; ext <;> omega
  · rw [Finset.mem_range] at ha; rw [Finset.mem_antidiagonal]; omega
  · rw [Finset.mem_antidiagonal] at hab; congr 1; ext <;> [rfl; omega]

/-- Reindex a sum over `Finset.Icc 1 n` as a shifted sum over `Finset.range n`. -/
theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ∑ i ∈ Finset.Icc 1 n, g i = ∑ m ∈ Finset.range n, g (m + 1) := by
  refine Finset.sum_bij (fun i _ ↦ i - 1) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
    (fun m hm ↦ ⟨m + 1, ?_, Nat.add_sub_cancel m 1⟩) (fun i hi ↦ ?_)
  · rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
  · rw [Finset.mem_Icc] at hi₁ hi₂; omega
  · rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
  · rw [Finset.mem_Icc] at hi; rw [show i - 1 + 1 = i by omega]

private lemma sum_range_succ_eq_sum_Icc_one {M : Type*} [AddCommMonoid M] (n : ℕ) {g : ℕ → M}
    (hg0 : g 0 = 0) : ∑ i ∈ Finset.range (n + 1), g i = ∑ i ∈ Finset.Icc 1 n, g i := by
  rw [Finset.sum_range_succ', hg0, add_zero, sum_Icc_one_eq_sum_range]

/-- Degree-zero `y`-coefficient of `h(x + Q)` is `h` whenever `Q_0 = 0` and `Q(0, 0) = 0`. -/
theorem bivarYCoeff_zero_subst_X_add {Q : MvPowerSeries (Fin 2) K}
    (hQ0 : bivarYCoeff 0 Q = 0) (hQc : MvPowerSeries.constantCoeff Q = 0) (h : PowerSeries K) :
    bivarYCoeff 0 (subst (MvPowerSeries.X 0 + Q) h) = h := by
  have hAc : MvPowerSeries.constantCoeff (MvPowerSeries.X 0 + Q) = 0 := by simp [hQc]
  have hAs : HasSubst (MvPowerSeries.X 0 + Q) := HasSubst.of_constantCoeff_zero hAc
  have hy0 (j : ℕ) : bivarYCoeff 0 ((MvPowerSeries.X 0 + Q) ^ j) = X ^ j := by
    induction j with
    | zero =>
      have h1 : (1 : MvPowerSeries (Fin 2) K) = bivarOfX 1 := by simp
      rw [pow_zero, pow_zero, h1, bivarYCoeff_bivarOfX]; simp
    | succ j ih =>
      rw [pow_succ, bivarYCoeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ih,
        map_add, ← bivarOfX_X, bivarYCoeff_bivarOfX, hQ0, pow_succ]; simp
  ext u; rw [coeff_bivarYCoeff, bivarCoeff_def, coeff_subst hAs]
  have hsupp : (Function.support fun j : ℕ ↦ coeff j h •
      MvPowerSeries.coeff (bivarExp u 0) ((MvPowerSeries.X 0 + Q) ^ j)) ⊆ ({u} : Finset ℕ) := by
    intro j hj; rw [Function.mem_support] at hj; rw [Finset.mem_coe, Finset.mem_singleton]
    by_contra hju; apply hj
    rw [← bivarCoeff_def, ← coeff_bivarYCoeff, hy0 j, coeff_X_pow,
      ite_eq_right_iff.mpr (fun h' ↦ absurd h'.symm hju), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_singleton, ← bivarCoeff_def,
    ← coeff_bivarYCoeff, hy0 u, coeff_X_pow]; simp

/-- Chain rule for `MvPowerSeries.pderiv i (PowerSeries.subst A h)` in `MvPowerSeries (Fin 2) K`. -/
theorem pderiv_subst_bivar (i : Fin 2) {A : MvPowerSeries (Fin 2) K}
    (hAc : MvPowerSeries.constantCoeff A = 0) (h : PowerSeries K) :
    MvPowerSeries.pderiv i (subst A h) = subst A (derivative h) * MvPowerSeries.pderiv i A := by
  have hAs : HasSubst A := HasSubst.of_constantCoeff_zero hAc
  refine bivar_ext fun u v ↦ ?_
  set N := u + v + 2
  have hvan {a b k : ℕ} (hk : a + b < k) : bivarCoeff a b (A ^ k) = 0 :=
    bivarCoeff_pow_eq_zero_of_constantCoeff_zero hAc hk
  have hsupp_l : (Function.support fun k : ℕ ↦ coeff k h •
      MvPowerSeries.coeff (bivarExp u v + Finsupp.single i 1) (A ^ k)) ⊆ Finset.range N := by
    intro k hk; rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_range]
    by_contra! hge; apply hk
    have heq : bivarExp u v + Finsupp.single i 1 =
        if i = 0 then bivarExp (u + 1) v else bivarExp u (v + 1) := by
      fin_cases i <;> ext j <;> fin_cases j <;> simp [bivarExp_def, add_assoc, add_left_comm]
    rw [heq]; split_ifs <;> rw [← bivarCoeff_def, hvan (by omega), smul_zero]
  have htrunc_l : bivarCoeff u v (MvPowerSeries.pderiv i (subst A h)) =
      ∑ k ∈ Finset.range N, coeff k h * bivarCoeff u v (MvPowerSeries.pderiv i (A ^ k)) := by
    rw [bivarCoeff_def, MvPowerSeries.coeff_pderiv, coeff_subst hAs,
      finsum_eq_sum_of_support_subset _ hsupp_l, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [bivarCoeff_def, MvPowerSeries.coeff_pderiv, smul_eq_mul, mul_assoc]
  have hprod (P Q : MvPowerSeries (Fin 2) K) : bivarCoeff u v (P * Q) =
      ∑ ab ∈ Finset.antidiagonal v, ∑ cd ∈ Finset.antidiagonal u,
        bivarCoeff cd.1 ab.1 P * bivarCoeff cd.2 ab.2 Q := by
    rw [← coeff_bivarYCoeff, bivarYCoeff_mul, map_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [coeff_mul]
    exact Finset.sum_congr rfl fun cd _ ↦ by rw [coeff_bivarYCoeff, coeff_bivarYCoeff]
  have hcoeff_sub (a b : ℕ) (hab : a + b ≤ u + v) :
      bivarCoeff a b (subst A (derivative h)) =
      ∑ m ∈ Finset.range (N - 1), coeff m (derivative h) * bivarCoeff a b (A ^ m) := by
    rw [bivarCoeff_def, coeff_subst hAs]
    have hs : (Function.support fun m : ℕ ↦ coeff m (derivative h) •
        MvPowerSeries.coeff (bivarExp a b) (A ^ m)) ⊆ Finset.range (N - 1) := by
      intro m hm; rw [Function.mem_support] at hm; rw [Finset.mem_coe, Finset.mem_range]
      by_contra! hge; apply hm; rw [← bivarCoeff_def, hvan (by omega), smul_zero]
    rw [finsum_eq_sum_of_support_subset _ hs]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← bivarCoeff_def, smul_eq_mul]
  have htrunc_r : bivarCoeff u v (subst A (derivative h) * MvPowerSeries.pderiv i A) =
      ∑ m ∈ Finset.range (N - 1),
        coeff m (derivative h) * bivarCoeff u v (A ^ m * MvPowerSeries.pderiv i A) := by
    rw [hprod]
    trans ∑ ab ∈ Finset.antidiagonal v, ∑ cd ∈ Finset.antidiagonal u, ∑ m ∈ Finset.range (N - 1),
        coeff m (derivative h) * (bivarCoeff cd.1 ab.1 (A ^ m) *
          bivarCoeff cd.2 ab.2 (MvPowerSeries.pderiv i A))
    · refine Finset.sum_congr rfl fun ab hab ↦ Finset.sum_congr rfl fun cd hcd ↦ ?_
      rw [Finset.mem_antidiagonal] at hab hcd
      rw [hcoeff_sub cd.1 ab.1 (by omega), Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp_rw [hprod, Finset.mul_sum]
      trans ∑ ab ∈ Finset.antidiagonal v, ∑ m ∈ Finset.range (N - 1), ∑ cd ∈ Finset.antidiagonal u,
          coeff m (derivative h) * (bivarCoeff cd.1 ab.1 (A ^ m) *
            bivarCoeff cd.2 ab.2 (MvPowerSeries.pderiv i A))
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
  rw [htrunc_l, htrunc_r, show N = (N - 1) + 1 by omega, Finset.sum_range_succ', pow_zero,
    MvPowerSeries.pderiv_one, map_zero, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPowerSeries.pderiv_pow, Nat.add_sub_cancel, coeff_derivative]
  have hsmul : ((m + 1 : ℕ) : MvPowerSeries (Fin 2) K) * A ^ m * MvPowerSeries.pderiv i A =
      ((m + 1 : ℕ) : K) • (A ^ m * MvPowerSeries.pderiv i A) := by
    rw [mul_assoc, ← nsmul_eq_mul, Nat.cast_smul_eq_nsmul]
  rw [hsmul, map_smul, smul_eq_mul]; push_cast; ring

/-- Commutation of `∂/∂x` with `y`-slot substitution `bivarSubstY`. -/
theorem pderiv_zero_bivarSubstY {s : PowerSeries K} (hs : constantCoeff s = 0)
    (R : MvPowerSeries (Fin 2) K) :
    MvPowerSeries.pderiv 0 (bivarSubstY hs R) = bivarSubstY hs (MvPowerSeries.pderiv 0 R) := by
  have hs0 : coeff 0 s = 0 := by rwa [coeff_zero_eq_constantCoeff_apply]
  refine bivar_ext_yCoeff fun v ↦ ?_
  rw [bivarYCoeff_pderiv_zero, bivarYCoeff_bivarSubstY hs, bivarYCoeff_bivarSubstY hs]
  have hsupp (Q : MvPowerSeries (Fin 2) K) : (Function.support fun k : ℕ ↦
      coeff v (s ^ k) • bivarYCoeff k Q) ⊆ Finset.range (v + 1) := by
    intro k hk; rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_range]
    by_contra! hge; exact hk (by rw [coeff_pow_eq_zero_of_lt hs0 (by omega), zero_smul])
  rw [finsum_eq_sum_of_support_subset _ (hsupp R),
    finsum_eq_sum_of_support_subset _ (hsupp (MvPowerSeries.pderiv 0 R)), map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Derivation.map_smul, bivarYCoeff_pderiv_zero]

/-- Chain rule for `∂/∂y` composed with `y`-slot substitution `bivarSubstY`. -/
theorem pderiv_one_bivarSubstY {s : PowerSeries K} (hs : constantCoeff s = 0)
    (R : MvPowerSeries (Fin 2) K) :
    MvPowerSeries.pderiv 1 (bivarSubstY hs R) =
      bivarOfY (derivative s) * bivarSubstY hs (MvPowerSeries.pderiv 1 R) := by
  have hs0 : coeff 0 s = 0 := by rwa [coeff_zero_eq_constantCoeff_apply]
  refine bivar_ext_yCoeff fun v ↦ ?_
  rw [bivarYCoeff_pderiv_one, bivarYCoeff_bivarSubstY hs, bivarYCoeff_mul]
  have hsupp_l : (Function.support fun k : ℕ ↦
      coeff (v + 1) (s ^ k) • bivarYCoeff k R) ⊆ Finset.range (v + 2) := by
    intro k hk; rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_range]
    by_contra! hge; exact hk (by rw [coeff_pow_eq_zero_of_lt hs0 (by omega), zero_smul])
  rw [finsum_eq_sum_of_support_subset _ hsupp_l, Finset.smul_sum, Finset.sum_range_succ',
    pow_zero, coeff_one, ite_eq_right_iff.mpr (by omega), zero_smul, smul_zero, add_zero]
  have hstep : ∑ m ∈ Finset.range (v + 1),
      (v + 1 : K) • (coeff (v + 1) (s ^ (m + 1)) • bivarYCoeff (m + 1) R) =
      ∑ m ∈ Finset.range (v + 1),
        (∑ ab ∈ Finset.antidiagonal v, coeff ab.1 (derivative s) * coeff ab.2 (s ^ m)) •
        ((m + 1 : K) • bivarYCoeff (m + 1) R) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hderiv : coeff v (derivative (s ^ (m + 1))) =
        (m + 1 : K) * ∑ ab ∈ Finset.antidiagonal v,
          coeff ab.1 (derivative s) * coeff ab.2 (s ^ m) := by
      rw [derivative_pow, Nat.add_sub_cancel, mul_assoc,
        show ((m + 1 : ℕ) : PowerSeries K) * (s ^ m * derivative s) =
          ((m + 1 : ℕ) : K) • (derivative s * s ^ m) by
            rw [mul_comm (s ^ m), ← nsmul_eq_mul, Nat.cast_smul_eq_nsmul],
        coeff_smul, smul_eq_mul, coeff_mul]; push_cast; rfl
    rw [coeff_derivative] at hderiv
    rw [smul_smul, smul_smul, mul_comm (v + 1 : K), hderiv, mul_comm (m + 1 : K)]
  rw [hstep]; simp_rw [Finset.sum_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab; rw [bivarYCoeff_bivarOfY, bivarYCoeff_bivarSubstY hs]
  have hsupp_r : (Function.support fun m : ℕ ↦
      coeff ab.2 (s ^ m) • bivarYCoeff m (MvPowerSeries.pderiv 1 R)) ⊆ Finset.range (v + 1) := by
    intro m hm; rw [Function.mem_support] at hm; rw [Finset.mem_coe, Finset.mem_range]
    by_contra! hge; exact hm (by rw [coeff_pow_eq_zero_of_lt hs0 (by omega), zero_smul])
  rw [finsum_eq_sum_of_support_subset _ hsupp_r, ← smul_eq_C_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [bivarYCoeff_pderiv_one]; simp only [smul_smul, mul_assoc]

/-- Finite `y`-coefficient expansion of `PowerSeries.subst A s` when `bivarYCoeff 0 A = 0`. -/
theorem bivarYCoeff_subst_of_yCoeff_zero {A : MvPowerSeries (Fin 2) K}
    (hA0 : bivarYCoeff 0 A = 0) (s : PowerSeries K) (j : ℕ) :
    bivarYCoeff j (subst A s) =
      ∑ h ∈ Finset.range (j + 1), coeff h s • bivarYCoeff j (A ^ h) := by
  have hAc : MvPowerSeries.constantCoeff A = 0 := by
    rw [constantCoeff_bivar, ← coeff_bivarYCoeff, hA0, map_zero]
  ext u; rw [coeff_bivarYCoeff, bivarCoeff_def, coeff_subst (HasSubst.of_constantCoeff_zero hAc),
    map_sum]
  have hsupp : (Function.support fun h : ℕ ↦
      coeff h s • MvPowerSeries.coeff (bivarExp u j) (A ^ h)) ⊆ Finset.range (j + 1) := by
    intro h hh; rw [Function.mem_support] at hh; rw [Finset.mem_coe, Finset.mem_range]
    by_contra! hge; apply hh
    rw [← bivarCoeff_def, ← coeff_bivarYCoeff, bivarYCoeff_pow_eq_zero_of_lt hA0 (by omega),
      map_zero, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [coeff_smul, coeff_bivarYCoeff, bivarCoeff_def]

end GeneralHelpers

section GeneralHelpersCharZero

variable {K : Type*} [Field K] [CharZero K]

private lemma ascFactorial_eq_choose_mul_factorial (r k : ℕ) :
    (r + 1).ascFactorial k = (r + k).choose k * k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.ascFactorial_succ, ih, Nat.factorial_succ, show r + (k + 1) = (r + k) + 1 by omega]
    have h := Nat.add_one_mul_choose_eq (r + k) k
    calc
      (r + 1 + k) * ((r + k).choose k * k.factorial)
          = ((r + k + 1) * (r + k).choose k) * k.factorial := by ring
      _ = ((r + k + 1).choose (k + 1) * (k + 1)) * k.factorial := by rw [h]
      _ = (r + k + 1).choose (k + 1) * ((k + 1) * k.factorial) := by ring

private lemma choose_mul_coeff_eq_inv_factorial_mul_coeff_iterate_deriv (h : PowerSeries K)
    (r k : ℕ) :
    ((r + k).choose k : K) * coeff (r + k) h =
      ((k.factorial : K)⁻¹) * coeff r (derivative^[k] h) := by
  have hk_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [coeff_iterate_derivative, ascFactorial_eq_choose_mul_factorial]; push_cast; field_simp [hk_ne]

/-- Taylor expansion of positive `y`-coefficients of `h(x + Q)` when `Q_0 = 0` and `Q(0, 0) = 0`. -/
theorem bivarYCoeff_pos_subst_X_add {Q : MvPowerSeries (Fin 2) K}
    (hQ0 : bivarYCoeff 0 Q = 0) (hQc : MvPowerSeries.constantCoeff Q = 0)
    {v : ℕ} (hv : 0 < v) (h : PowerSeries K) :
    bivarYCoeff v (subst (MvPowerSeries.X 0 + Q) h) =
      ∑ k ∈ Finset.Icc 1 v, ((k.factorial : K)⁻¹) • (bivarYCoeff v (Q ^ k) * derivative^[k] h) := by
  have hAc : MvPowerSeries.constantCoeff (MvPowerSeries.X 0 + Q) = 0 := by simp [hQc]
  ext u; rw [coeff_bivarYCoeff, bivarCoeff_def, coeff_subst (HasSubst.of_constantCoeff_zero hAc)]
  have hsupp : (Function.support fun j : ℕ ↦ coeff j h •
      MvPowerSeries.coeff (bivarExp u v) ((MvPowerSeries.X 0 + Q) ^ j)) ⊆
      Finset.range (u + v + 1) := by
    intro j hj; rw [Function.mem_support] at hj; rw [Finset.mem_coe, Finset.mem_range]
    by_contra! hge; apply hj
    rw [← bivarCoeff_def, bivarCoeff_pow_eq_zero_of_constantCoeff_zero hAc (by omega), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hpow (j : ℕ) : bivarCoeff u v ((MvPowerSeries.X 0 + Q) ^ j) =
      ∑ k ∈ Finset.Icc 1 v,
        if k ≤ j ∧ j - k ≤ u then
          (j.choose k : K) * coeff (u - (j - k)) (bivarYCoeff v (Q ^ k))
        else 0 := by
    rw [add_comm (MvPowerSeries.X 0) Q, add_pow, ← coeff_bivarYCoeff, map_sum, map_sum]
    have hterm (k : ℕ) (hk : k ∈ Finset.range (j + 1)) :
        coeff u (bivarYCoeff v
          (Q ^ k * MvPowerSeries.X 0 ^ (j - k) * (j.choose k : MvPowerSeries (Fin 2) K))) =
        if k ≤ j ∧ j - k ≤ u then
          (j.choose k : K) * coeff (u - (j - k)) (bivarYCoeff v (Q ^ k))
        else 0 := by
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hmul : Q ^ k * MvPowerSeries.X 0 ^ (j - k) * (j.choose k : MvPowerSeries (Fin 2) K) =
          (j.choose k : K) • (bivarOfX (X ^ (j - k)) * Q ^ k) := by
        rw [map_pow, bivarOfX_X, ← nsmul_eq_mul', Nat.cast_smul_eq_nsmul, mul_comm (Q ^ k)]
      rw [hmul, map_smul, map_smul, bivarYCoeff_bivarOfX_mul, coeff_X_pow_mul', smul_eq_mul]
      by_cases hle : j - k ≤ u
      · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hle h'),
          ite_eq_left_iff.mpr (fun h' ↦ absurd ⟨hkj, hle⟩ h')]
      · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hle),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp.2 hle), mul_zero]
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.Icc 1 v)),
      ← Finset.sum_subset (Finset.subset_union_right (s₁ := Finset.range (j + 1)))]
    · intro k _ hk_not
      by_cases hk0 : k = 0
      · subst hk0; have h1 : (1 : MvPowerSeries (Fin 2) K) = bivarOfX 1 := by simp
        rw [pow_zero, h1, bivarYCoeff_bivarOfX,
          ite_eq_right_iff.mpr (fun h' ↦ absurd h' (Nat.ne_of_gt hv)), map_zero, mul_zero]
        split_ifs <;> rfl
      · rw [bivarYCoeff_pow_eq_zero_of_lt hQ0 (by rw [Finset.mem_Icc] at hk_not; omega),
          map_zero, mul_zero]; split_ifs <;> rfl
    · intro k _ hk_not
      exact ite_eq_right_iff.mpr (fun hp ↦ absurd hp.1 (by rw [Finset.mem_range] at hk_not; omega))
  have hlhs : ∑ j ∈ Finset.range (u + v + 1),
      coeff j h • MvPowerSeries.coeff (bivarExp u v) ((MvPowerSeries.X 0 + Q) ^ j) =
      ∑ k ∈ Finset.Icc 1 v, ∑ j ∈ Finset.range (u + v + 1),
        if k ≤ j ∧ j - k ≤ u then
          coeff j h * ((j.choose k : K) * coeff (u - (j - k)) (bivarYCoeff v (Q ^ k)))
        else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← bivarCoeff_def, smul_eq_mul, hpow j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  rw [hlhs, map_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [coeff_smul, smul_eq_mul, coeff_mul, sum_antidiagonal_eq_sum_range_sub, Finset.mul_sum]
  have hrhs_rew : ∑ a ∈ Finset.range (u + 1),
      ((k.factorial : K)⁻¹) * (coeff a (bivarYCoeff v (Q ^ k)) * coeff (u - a) (derivative^[k] h)) =
      ∑ r ∈ Finset.range (u + 1),
        coeff (r + k) h * (((r + k).choose k : K) * coeff (u - r) (bivarYCoeff v (Q ^ k))) := by
    refine Finset.sum_bij (fun a _ ↦ u - a) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_)
      (fun r hr ↦ ⟨u - r, ?_, ?_⟩) (fun a ha ↦ ?_)
    · rw [Finset.mem_range] at ha ⊢; omega
    · rw [Finset.mem_range] at ha₁ ha₂; omega
    · rw [Finset.mem_range] at hr ⊢; omega
    · rw [Finset.mem_range] at hr; omega
    · rw [Finset.mem_range] at ha; rw [show u - (u - a) = a by omega]
      linear_combination -(coeff a (bivarYCoeff v (Q ^ k))) *
        choose_mul_coeff_eq_inv_factorial_mul_coeff_iterate_deriv h (u - a) k
  rw [hrhs_rew]; symm
  refine Finset.sum_bij_ne_zero (fun r _ _ ↦ r + k) (fun r hr _ ↦ ?_)
    (fun _ _ _ _ _ _ heq ↦ by omega) (fun j hj hne ↦ ?_) (fun r hr _ ↦ ?_)
  · rw [Finset.mem_range] at hr ⊢; omega
  · rw [Finset.mem_range] at hj
    by_cases hcond : k ≤ j ∧ j - k ≤ u
    · refine ⟨j - k, Finset.mem_range.mpr (by omega), ?_, by omega⟩
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hcond h')] at hne
      rw [show j - k + k = j by omega]; exact hne
    · exact absurd (ite_eq_right_iff.mpr (fun h' ↦ absurd h' hcond)) hne
  · rw [Finset.mem_range] at hr
    rw [ite_eq_left_iff.mpr (fun h' ↦ absurd ⟨by omega, by omega⟩ h'), Nat.add_sub_cancel]

end GeneralHelpersCharZero

/-! ### 2. Univariate Differential Operators `∂_x^v` (`sccPartialX1`) -/

section PartialX1

variable {K : Type*} [Field K] [CharZero K]

/-- The formal differential operator `∂_x^v : K⟦x⟧ →ₗ[K] K⟦x⟧` defined implicitly by
`h(G(x, y)) = ∑_{v ≥ 0} (∂_x^v h)(x) y^v`. -/
def sccPartialX1 (f : PowerSeries K) (v₀ v : ℕ) : PowerSeries K →ₗ[K] PowerSeries K :=
  (bivarYCoeff v).comp
    (substAlgHom (HasSubst.of_constantCoeff_zero (constantCoeff_sccBigG f v₀))).toLinearMap

theorem sccPartialX1_def (f : PowerSeries K) (v₀ v : ℕ) (h : PowerSeries K) :
    sccPartialX1 f v₀ v h = bivarYCoeff v (subst (sccBigG f v₀) h) := by
  rw [sccPartialX1, LinearMap.comp_apply, AlgHom.toLinearMap_apply, coe_substAlgHom]

/-- Defining coefficient identity `h(G)_v = ∂_x^v h`. -/
theorem bivarYCoeff_subst_sccBigG (f : PowerSeries K) (v₀ v : ℕ) (h : PowerSeries K) :
    bivarYCoeff v (subst (sccBigG f v₀) h) = sccPartialX1 f v₀ v h :=
  (sccPartialX1_def f v₀ v h).symm

/-- Base evaluation `∂_x^0 = id`. -/
@[simp] theorem sccPartialX1_zero (f : PowerSeries K) (v₀ : ℕ) :
    sccPartialX1 f v₀ 0 = LinearMap.id := by
  ext h : 1
  rw [sccPartialX1_def, sccBigG_eq_X_add_sccOverG,
    bivarYCoeff_zero_subst_X_add (by simp) (constantCoeff_sccOverG f v₀), LinearMap.id_apply]

/-- Evaluation on `X`: `∂_x^v x = g_v`. -/
@[simp] theorem sccPartialX1_X (f : PowerSeries K) (v₀ v : ℕ) :
    sccPartialX1 f v₀ v X = sccGSeq f v₀ v := by
  rw [sccPartialX1_def, subst_X (HasSubst.of_constantCoeff_zero (constantCoeff_sccBigG f v₀)),
    bivarYCoeff_sccBigG]

/-- Finite differential expansion `∂_x^v h = ∑_{k=1}^v (k!)⁻¹ (G̅^k)_v h^{(k)}` for `v > 0`. -/
theorem sccPartialX1_eq_sum_deriv (f : PowerSeries K) (v₀ : ℕ) {v : ℕ} (hv : 0 < v)
    (h : PowerSeries K) :
    sccPartialX1 f v₀ v h =
      ∑ k ∈ Finset.Icc 1 v,
        ((k.factorial : K)⁻¹) • (bivarYCoeff v (sccOverG f v₀ ^ k) * derivative^[k] h) := by
  rw [sccPartialX1_def, sccBigG_eq_X_add_sccOverG,
    bivarYCoeff_pos_subst_X_add (by simp) (constantCoeff_sccOverG f v₀) hv]

private lemma bivarYCoeff_sccOverG_eq_zero_of_lt {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) {j : ℕ} (hj : j < v₀) :
    bivarYCoeff j (sccOverG f v₀) = 0 := by
  rw [bivarYCoeff_sccOverG]; split_ifs with hj0
  · rfl
  · exact hf.sccGSeq_eq_zero_of_lt (Nat.pos_of_ne_zero hj0) hj

/-- Vanishing `∂_x^v = 0` for `0 < v < v₀`. -/
theorem sccPartialX1_eq_zero_of_lt {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) {v : ℕ} (hv0 : 0 < v) (hv : v < v₀) :
    sccPartialX1 f v₀ v = 0 := by
  ext h : 1; rw [sccPartialX1_eq_sum_deriv f v₀ hv0, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [bivarYCoeff_pow_eq_zero_of_gap (fun j hj ↦ bivarYCoeff_sccOverG_eq_zero_of_lt hf hj)
    (lt_of_lt_of_le hv (Nat.le_mul_of_pos_left v₀ hk.1)), zero_mul, smul_zero]

/-- Derivation formula `∂_x^{v₀} h = g h'`. -/
theorem sccPartialX1_self {f : PowerSeries K} {v₀ : ℕ} (hf : IsStandardParamSeries f v₀)
    (h : PowerSeries K) : sccPartialX1 f v₀ v₀ h = sccSmallG f v₀ * derivative h := by
  have hv₀ : 0 < v₀ := hf.one_le
  rw [sccPartialX1_eq_sum_deriv f v₀ hv₀, Finset.sum_eq_single 1]
  · simp [hf.sccGSeq_self, Nat.ne_of_gt hv₀]
  · intro k hk hk1; rw [Finset.mem_Icc] at hk
    have hk2 : 2 ≤ k := by omega
    rw [bivarYCoeff_pow_eq_zero_of_gap (fun j hj ↦ bivarYCoeff_sccOverG_eq_zero_of_lt hf hj)
      (by nlinarith), zero_mul, smul_zero]
  · intro h1; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hf.one_le⟩) h1

/-- Evaluation `∂_x^{v₀} f = f (f^{v₀} - 1)`. -/
theorem sccPartialX1_self_param {f : PowerSeries K} {v₀ : ℕ} (hf : IsStandardParamSeries f v₀) :
    sccPartialX1 f v₀ v₀ f = f * (f ^ v₀ - 1) := by
  rw [sccPartialX1_self hf, hf.sccSmallG_mul_derivative]

/-- Every `∂_x^v` has locally finite coefficients (`(X)`-adic continuity). -/
theorem isCoeffLocallyFinite_sccPartialX1 (f : PowerSeries K) (v₀ v : ℕ) :
    IsCoeffLocallyFinite (sccPartialX1 f v₀ v) := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · rw [sccPartialX1_zero]; exact IsCoeffLocallyFinite.id
  · rw [isCoeffLocallyFinite_iff]; intro u; refine ⟨u + v + 1, fun h hh ↦ ?_⟩
    rw [sccPartialX1_eq_sum_deriv f v₀ hv, map_sum]; refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk; rw [coeff_smul, coeff_mul]
    suffices hsum : ∑ ab ∈ Finset.antidiagonal u,
        coeff ab.1 (bivarYCoeff v (sccOverG f v₀ ^ k)) * coeff ab.2 (derivative^[k] h) = 0 by
      rw [hsum, smul_zero]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [coeff_iterate_derivative, hh (ab.2 + k) (by omega), mul_zero, mul_zero]

/-! ### 3. Binomial Expansion of `\mathfrak{p}_{d+w, v}^w` and Differential Operator Sum -/

omit [CharZero K] in
/-- Binomial expansion `\mathfrak{p}_{d+w, v}^w = ∑_{i=1}^w \binom{w}{i} (G̅^i)_{d+i, v}`
for `v ≠ 0 ∨ d ≠ 0` and all `w : ℕ`. -/
theorem sccCoeff_eq_sum_choose_sccOverG (f : PowerSeries K) (v₀ : ℕ) {v d w : ℕ}
    (hvd : v ≠ 0 ∨ d ≠ 0) :
    sccCoeff f v₀ (d + w) v w =
      ∑ i ∈ Finset.Icc 1 w, (w.choose i : K) * bivarCoeff (d + i) v (sccOverG f v₀ ^ i) := by
  rw [sccCoeff_eq_bivarCoeff_pow, sccBigG_eq_X_add_sccOverG, add_comm (MvPowerSeries.X 0),
    add_pow, map_sum, sum_range_succ_eq_sum_Icc_one]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hmul : sccOverG f v₀ ^ i * MvPowerSeries.X 0 ^ (w - i) *
        (w.choose i : MvPowerSeries (Fin 2) K) =
        (w.choose i : K) • (bivarOfX (X ^ (w - i)) * sccOverG f v₀ ^ i) := by
      rw [map_pow, bivarOfX_X, ← nsmul_eq_mul', Nat.cast_smul_eq_nsmul,
        mul_comm (sccOverG f v₀ ^ i)]
    rw [hmul, map_smul, ← coeff_bivarYCoeff, bivarYCoeff_bivarOfX_mul, coeff_X_pow_mul',
      ite_eq_left_iff.mpr (fun _ ↦ by omega), show d + w - (w - i) = d + i by omega,
      coeff_bivarYCoeff, smul_eq_mul]
  · rw [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      ← bivarOfX_X, ← map_pow, bivarCoeff_bivarOfX]
    split_ifs with hv0
    · rw [coeff_X_pow]; exact ite_eq_right_iff.mpr fun _ ↦ by rcases hvd with _ | _ <;> omega
    · rfl

/-- Differential realization `∑_{h=1}^u \mathfrak{p}_{uv}^h ℓ_h = (∂_x^v ℓ)_u` for `u ≥ 1`. -/
theorem sum_sccCoeff_mul_coeff (f : PowerSeries K) (v₀ : ℕ) {u : ℕ} (hu : 1 ≤ u) (v : ℕ)
    (ℓ : PowerSeries K) :
    ∑ h ∈ Finset.Icc 1 u, sccCoeff f v₀ u v h * coeff h ℓ =
      coeff u (sccPartialX1 f v₀ v ℓ) := by
  have hGs : HasSubst (sccBigG f v₀) := HasSubst.of_constantCoeff_zero (constantCoeff_sccBigG f v₀)
  rw [sccPartialX1_def, coeff_bivarYCoeff, bivarCoeff_def, coeff_subst hGs]
  have hsupp : (Function.support fun h : ℕ ↦ coeff h ℓ •
      MvPowerSeries.coeff (bivarExp u v) (sccBigG f v₀ ^ h)) ⊆ Finset.Icc 1 u := by
    intro h hh; rw [Function.mem_support] at hh; rw [Finset.mem_coe, Finset.mem_Icc]
    by_contra hnot; apply hh; rw [← bivarCoeff_def, ← sccCoeff_eq_bivarCoeff_pow]
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · rw [sccCoeff_zero, ite_eq_right_iff.mpr (by omega), smul_zero]
    · rw [sccCoeff_eq_zero_of_lt f v₀ (by omega), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  exact Finset.sum_congr rfl fun h _ ↦ by
    rw [← bivarCoeff_def, ← sccCoeff_eq_bivarCoeff_pow, smul_eq_mul, mul_comm]

end PartialX1

/-! ### 4. Bivariate Operators `∂_x^v`, `∂_y^u`, `∂^k`, and Braid Sum Identification -/

section BivariateOperators

variable {K : Type*} [Field K] [CharZero K]

/-- Extension of `∂_x^v` to `MvPowerSeries (Fin 2) K` acting coefficientwise in `y`. -/
def sccPartialX (f : PowerSeries K) (v₀ v : ℕ) :
    MvPowerSeries (Fin 2) K →ₗ[K] MvPowerSeries (Fin 2) K := bivarMapX (sccPartialX1 f v₀ v)

/-- Extension of `∂_y^u` to `MvPowerSeries (Fin 2) K` acting along the second variable `y`. -/
def sccPartialY (f : PowerSeries K) (v₀ u : ℕ) :
    MvPowerSeries (Fin 2) K →ₗ[K] MvPowerSeries (Fin 2) K := bivarMapY (sccPartialX1 f v₀ u)

theorem sccPartialX_def (f : PowerSeries K) (v₀ v : ℕ) :
    sccPartialX f v₀ v = bivarMapX (sccPartialX1 f v₀ v) := by rfl
theorem sccPartialY_def (f : PowerSeries K) (v₀ u : ℕ) :
    sccPartialY f v₀ u = bivarMapY (sccPartialX1 f v₀ u) := by rfl
@[simp] theorem bivarYCoeff_sccPartialX (f : PowerSeries K) (v₀ v k : ℕ)
    (H : MvPowerSeries (Fin 2) K) :
    bivarYCoeff k (sccPartialX f v₀ v H) = sccPartialX1 f v₀ v (bivarYCoeff k H) := by
  rw [sccPartialX_def, bivarYCoeff_bivarMapX]
@[simp] theorem sccPartialX_zero (f : PowerSeries K) (v₀ : ℕ) :
    sccPartialX f v₀ 0 = LinearMap.id := by rw [sccPartialX_def, sccPartialX1_zero, bivarMapX_id]
@[simp] theorem sccPartialY_zero (f : PowerSeries K) (v₀ : ℕ) :
    sccPartialY f v₀ 0 = LinearMap.id := by rw [sccPartialY_def, sccPartialX1_zero, bivarMapY_id]
@[simp] theorem bivarSwap_sccPartialX (f : PowerSeries K) (v₀ v : ℕ)
    (H : MvPowerSeries (Fin 2) K) :
    bivarSwap (sccPartialX f v₀ v H) = sccPartialY f v₀ v (bivarSwap H) := by
  rw [sccPartialX_def, sccPartialY_def, bivarMapY_bivarSwap]
@[simp] theorem bivarSwap_sccPartialY (f : PowerSeries K) (v₀ u : ℕ)
    (H : MvPowerSeries (Fin 2) K) :
    bivarSwap (sccPartialY f v₀ u H) = sccPartialX f v₀ u (bivarSwap H) := by
  rw [sccPartialX_def, sccPartialY_def, bivarSwap_bivarMapY]

omit [CharZero K] in
private lemma bivarYCoeff_iterate_pderiv_zero (k v : ℕ) (H : MvPowerSeries (Fin 2) K) :
    bivarYCoeff v ((MvPowerSeries.pderiv 0)^[k] H) = derivative^[k] (bivarYCoeff v H) := by
  induction k generalizing H with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, bivarYCoeff_pderiv_zero]

omit [CharZero K] in
private lemma bivarSwap_iterate_pderiv_zero (k : ℕ) (H : MvPowerSeries (Fin 2) K) :
    bivarSwap ((MvPowerSeries.pderiv 0)^[k] (bivarSwap H)) = (MvPowerSeries.pderiv 1)^[k] H := by
  induction k generalizing H with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pderiv_zero_bivarSwap, ih]

/-- Finite differential expansion of `∂_x^v` on `MvPowerSeries (Fin 2) K` for `v > 0`. -/
theorem sccPartialX_eq_sum_pderiv (f : PowerSeries K) (v₀ : ℕ) {v : ℕ} (hv : 0 < v)
    (H : MvPowerSeries (Fin 2) K) :
    sccPartialX f v₀ v H =
      ∑ i ∈ Finset.Icc 1 v,
        ((i.factorial : K)⁻¹) •
          (bivarOfX (bivarYCoeff v (sccOverG f v₀ ^ i)) * (MvPowerSeries.pderiv 0)^[i] H) := by
  refine bivar_ext_yCoeff fun k ↦ ?_
  rw [bivarYCoeff_sccPartialX, sccPartialX1_eq_sum_deriv f v₀ hv, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, bivarYCoeff_bivarOfX_mul, bivarYCoeff_iterate_pderiv_zero]

/-- Explicit differential expansion of `∂_y^u` matching `∑_{i=1}^u (i!)⁻¹ (G̅^i)_u(y) H_y^{(i)}`. -/
theorem sccPartialY_eq_sum_pderiv (f : PowerSeries K) (v₀ : ℕ) {u : ℕ} (hu : 0 < u)
    (H : MvPowerSeries (Fin 2) K) :
    sccPartialY f v₀ u H =
      ∑ i ∈ Finset.Icc 1 u,
        ((i.factorial : K)⁻¹) •
          (bivarOfY (bivarYCoeff u (sccOverG f v₀ ^ i)) * (MvPowerSeries.pderiv 1)^[i] H) := by
  rw [sccPartialY_def, bivarMapY_def, ← sccPartialX_def, sccPartialX_eq_sum_pderiv f v₀ hu, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, map_mul, bivarSwap_bivarOfX, bivarSwap_iterate_pderiv_zero]

/-- Vanishing `∂_x^v = 0` on `MvPowerSeries (Fin 2) K` for `0 < v < v₀`. -/
theorem sccPartialX_eq_zero_of_lt {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) {v : ℕ} (hv0 : 0 < v) (hv : v < v₀) :
    sccPartialX f v₀ v = 0 := by
  ext H : 1; refine bivar_ext_yCoeff fun k ↦ ?_
  rw [bivarYCoeff_sccPartialX, sccPartialX1_eq_zero_of_lt hf hv0 hv]; simp

/-- Vanishing `∂_y^u = 0` on `MvPowerSeries (Fin 2) K` for `0 < u < v₀`. -/
theorem sccPartialY_eq_zero_of_lt {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) {u : ℕ} (hu0 : 0 < u) (hu : u < v₀) :
    sccPartialY f v₀ u = 0 := by
  ext H : 1
  rw [sccPartialY_def, bivarMapY_def, ← sccPartialX_def, sccPartialX_eq_zero_of_lt hf hu0 hu]; simp

/-- Action `∂_x^{v₀} H = g(x) H_x`. -/
theorem sccPartialX_self {f : PowerSeries K} {v₀ : ℕ} (hf : IsStandardParamSeries f v₀)
    (H : MvPowerSeries (Fin 2) K) :
    sccPartialX f v₀ v₀ H = bivarOfX (sccSmallG f v₀) * MvPowerSeries.pderiv 0 H := by
  refine bivar_ext_yCoeff fun k ↦ ?_
  rw [bivarYCoeff_sccPartialX, sccPartialX1_self hf, bivarYCoeff_bivarOfX_mul,
    bivarYCoeff_pderiv_zero]

/-- Action `∂_y^{v₀} H = g(y) H_y`. -/
theorem sccPartialY_self {f : PowerSeries K} {v₀ : ℕ} (hf : IsStandardParamSeries f v₀)
    (H : MvPowerSeries (Fin 2) K) :
    sccPartialY f v₀ v₀ H = bivarOfY (sccSmallG f v₀) * MvPowerSeries.pderiv 1 H := by
  rw [sccPartialY_def, bivarMapY_def, ← sccPartialX_def, sccPartialX_self hf, map_mul,
    bivarSwap_bivarOfX, pderiv_zero_bivarSwap, bivarSwap_bivarSwap]

/-- Commutativity `∂_x^v (∂_y^u H) = ∂_y^u (∂_x^v H)` on `MvPowerSeries (Fin 2) K`. -/
theorem sccPartialX_comm_sccPartialY (f : PowerSeries K) (v₀ v u : ℕ)
    (H : MvPowerSeries (Fin 2) K) :
    sccPartialX f v₀ v (sccPartialY f v₀ u H) = sccPartialY f v₀ u (sccPartialX f v₀ v H) :=
  bivarMapX_comm_bivarMapY (isCoeffLocallyFinite_sccPartialX1 f v₀ v) H

/-- Global differential operator `∂^k = ∑_{a + b = k} ∂_x^a ∘ ∂_y^b` on `K⟦x, y⟧`. -/
def sccPartial (f : PowerSeries K) (v₀ k : ℕ) :
    MvPowerSeries (Fin 2) K →ₗ[K] MvPowerSeries (Fin 2) K :=
  ∑ ab ∈ Finset.antidiagonal k, (sccPartialX f v₀ ab.1).comp (sccPartialY f v₀ ab.2)

theorem sccPartial_def (f : PowerSeries K) (v₀ k : ℕ) :
    sccPartial f v₀ k =
      ∑ ab ∈ Finset.antidiagonal k, (sccPartialX f v₀ ab.1).comp (sccPartialY f v₀ ab.2) := by rfl

theorem sccPartial_apply (f : PowerSeries K) (v₀ k : ℕ) (H : MvPowerSeries (Fin 2) K) :
    sccPartial f v₀ k H =
      ∑ ab ∈ Finset.antidiagonal k, sccPartialX f v₀ ab.1 (sccPartialY f v₀ ab.2 H) := by
  rw [sccPartial_def, LinearMap.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ rfl

@[simp] theorem sccPartial_zero (f : PowerSeries K) (v₀ : ℕ) :
    sccPartial f v₀ 0 = LinearMap.id := by
  rw [sccPartial_def, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, sccPartialX_zero,
    sccPartialY_zero, LinearMap.comp_id]

/-- Equivariance of `∂^k` under variable swap `bivarSwap`. -/
theorem bivarSwap_sccPartial (f : PowerSeries K) (v₀ k : ℕ) (H : MvPowerSeries (Fin 2) K) :
    bivarSwap (sccPartial f v₀ k H) = sccPartial f v₀ k (bivarSwap H) := by
  rw [sccPartial_apply, map_sum, sccPartial_apply, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [bivarSwap_sccPartialX, bivarSwap_sccPartialY, sccPartialX_comm_sccPartialY]; rfl

/-- Decomposition `∂^{v₀} H = ∂_x^{v₀} H + ∂_y^{v₀} H` under `IsStandardParamSeries f v₀`. -/
theorem sccPartial_self {f : PowerSeries K} {v₀ : ℕ} (hf : IsStandardParamSeries f v₀)
    (H : MvPowerSeries (Fin 2) K) :
    sccPartial f v₀ v₀ H = sccPartialX f v₀ v₀ H + sccPartialY f v₀ v₀ H := by
  have hv₀ : 0 < v₀ := hf.one_le
  rw [sccPartial_apply, sum_antidiagonal_eq_sum_range_sub, Finset.sum_range_succ, Nat.sub_self,
    sccPartialY_zero, LinearMap.id_apply, add_comm]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, v₀ = m + 1 := ⟨v₀ - 1, by omega⟩
  rw [Finset.sum_range_succ', Nat.sub_zero, sccPartialX_zero, LinearMap.id_apply]
  have hmid : ∑ k ∈ Finset.range m,
      sccPartialX f (m + 1) (k + 1) (sccPartialY f (m + 1) (m + 1 - (k + 1)) H) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [sccPartialX_eq_zero_of_lt hf (Nat.succ_pos k) (by omega), LinearMap.zero_apply]
  rw [hmid, zero_add]

/-- Coefficient formula `(∂_y^b H)_k = ∑_{l=1}^k \mathfrak{p}_{kb}^l H_l` for `k ≥ 1`. -/
theorem bivarYCoeff_sccPartialY (f : PowerSeries K) (v₀ b : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (H : MvPowerSeries (Fin 2) K) :
    bivarYCoeff k (sccPartialY f v₀ b H) =
      ∑ l ∈ Finset.Icc 1 k, (sccCoeff f v₀ k b l) • bivarYCoeff l H := by
  ext u
  rw [coeff_bivarYCoeff, map_sum, ← bivarCoeff_bivarSwap, bivarSwap_sccPartialY, sccPartialX_def,
    bivarCoeff_bivarMapX, ← sum_sccCoeff_mul_coeff f v₀ hk b]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [coeff_smul, coeff_bivarYCoeff, coeff_bivarYCoeff, bivarCoeff_bivarSwap, smul_eq_mul]

/-- Expansion `(∂^j G)_k = ∑_{a+b=j} ∑_{l=1}^k \mathfrak{p}_{kb}^l ∂_x^a g_l` for `k ≥ 1`. -/
theorem bivarYCoeff_sccPartial_sccBigG_eq (f : PowerSeries K) (v₀ j : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    bivarYCoeff k (sccPartial f v₀ j (sccBigG f v₀)) =
      ∑ ab ∈ Finset.antidiagonal j, ∑ l ∈ Finset.Icc 1 k,
        (sccCoeff f v₀ k ab.2 l) • sccPartialX1 f v₀ ab.1 (sccGSeq f v₀ l) := by
  rw [sccPartial_apply, map_sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [sccPartialX_comm_sccPartialY, bivarYCoeff_sccPartialY f v₀ ab.2 hk]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [bivarYCoeff_sccPartialX, bivarYCoeff_sccBigG]

/-- Identification `(∂^j G)_{ik} = R(i, j, k)` for all `i > 0`, `k > 0`, and `j ≥ 0`. -/
theorem bivarCoeff_sccPartial_sccBigG (f : PowerSeries K) (v₀ : ℕ) {i k : ℕ}
    (hi : 0 < i) (hk : 0 < k) (j : ℕ) :
    bivarCoeff i k (sccPartial f v₀ j (sccBigG f v₀)) = braidSumR (sccCoeff f v₀) i j k := by
  rw [← coeff_bivarYCoeff, bivarYCoeff_sccPartial_sccBigG_eq f v₀ j hk, map_sum, braidSumR_def]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [map_sum]
  have hlhs : ∑ l ∈ Finset.Icc 1 k, coeff i
        ((sccCoeff f v₀ k ab.2 l) • sccPartialX1 f v₀ ab.1 (sccGSeq f v₀ l)) =
      ∑ h ∈ Finset.Icc 1 i, ∑ l ∈ Finset.Icc 1 k,
        sccCoeff f v₀ i ab.1 h * sccCoeff f v₀ k ab.2 l * sccCoeff f v₀ h l 1 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [coeff_smul, smul_eq_mul, ← sum_sccCoeff_mul_coeff f v₀ hi ab.1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ ↦ by rw [sccCoeff_one, bivarCoeff_sccBigG]; ring
  rw [hlhs, sum_range_succ_eq_sum_Icc_one i (Finset.sum_eq_zero fun l _ ↦ by
    rw [sccCoeff_zero, ite_eq_right_iff.mpr (by omega), zero_mul, zero_mul])]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  exact (sum_range_succ_eq_sum_Icc_one k (by
    rw [sccCoeff_zero, ite_eq_right_iff.mpr (by omega), mul_zero, zero_mul])).symm

/-- Reduction of `SatisfiesBraidPolyEq (sccCoeff f v₀)` to symmetry `(∂^k G)_{ij} = (∂^j G)_{ik}`
for positive indices `i, j, k > 0`. -/
theorem satisfiesBraidPolyEq_of_bivarCoeff_sccPartial_symm (f : PowerSeries K) (v₀ : ℕ)
    (hsym : ∀ i j k : ℕ, 0 < i → 0 < j → 0 < k →
      bivarCoeff i j (sccPartial f v₀ k (sccBigG f v₀)) =
        bivarCoeff i k (sccPartial f v₀ j (sccBigG f v₀))) :
    SatisfiesBraidPolyEq (sccCoeff f v₀) := by
  rw [satisfiesBraidPolyEq_iff]; intro i j k
  by_cases h0 : i = 0 ∨ j = 0 ∨ k = 0
  · exact braidSumR_sccCoeff_eq_of_zero f v₀ h0
  · push Not at h0
    have hi : 0 < i := Nat.pos_of_ne_zero h0.1
    have hj : 0 < j := Nat.pos_of_ne_zero h0.2.1
    have hk : 0 < k := Nat.pos_of_ne_zero h0.2.2
    rw [← bivarCoeff_sccPartial_sccBigG f v₀ hi hk j,
      ← bivarCoeff_sccPartial_sccBigG f v₀ hi hj k]
    exact (hsym i j k hi hj hk).symm

end BivariateOperators

end Papers.arxiv_2107_08340

end

end
