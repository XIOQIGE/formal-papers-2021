module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tania Biswas, Sayantan Maity, Abhijit
   Banerjee, "On transcendental meromorphic solutions of certain types of differential
   equations", arXiv:2103.14893, https://arxiv.org/abs/2103.14893. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14893.Defs

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Power-Derivative Factorization and Zero Finiteness for `arXiv:2103.14893`

Formal differential-polynomial factorization `(X_0 ^ m)^{(t)} = X_0 ^ (m - t) * powDerivFactor m t`,
rationality from finite poles plus `proximity = O(log)`, and the unified vanishing-order proof
that finite-order transcendental solutions of Equation (2.1) satisfying an eliminated linear ODE
have at most finitely many zeros.

## Main declarations

* `Papers.arxiv_2103_14893.powDerivFactor`: recursive differential polynomial factor of
  `(f^m)^{(t)}`.
* `Papers.arxiv_2103_14893.totalDegree_powDerivFactor_le`: `totalDegree (powDerivFactor m t) ≤ t`.
* `Papers.arxiv_2103_14893.diffPolyIterDeriv_X_zero_pow`: formal derivative factorization of
  `X 0 ^ m`.
* `Papers.arxiv_2103_14893.isRationalFunction_of_finite_poles_proximity_isBigO_log`: finite
  poles and `m(r, g) = O(log r)` imply rationality of `g`.
* `Papers.arxiv_2103_14893.finite_zeros_of_leading_ode`: finiteness of zeros for Eq. (2.1)
  solutions after Wronskian--Cramer elimination.

## Source correspondence

* `main.tex` (`arXiv:2103.14893`):
  - Eq. `(4.5)`–`(4.21)` (`IB`): `powDerivFactor`, `finite_zeros_of_leading_ode`.
  - Eq. `(4.26)`–`(4.48)` (`IIA`, `IIB`, `IIC`): `finite_zeros_of_leading_ode`.
-/

public noncomputable section

open Asymptotics Filter MeromorphicOn Polynomial Real Topology ValueDistribution

namespace Papers.arxiv_2103_14893

private lemma codiscrete_deriv_eq' {f g : ℂ → ℂ} (h : f =ᶠ[codiscrete ℂ] g) :
    deriv f =ᶠ[codiscrete ℂ] deriv g :=
  mem_codiscrete_iff_forall_mem_nhdsNE.mpr fun z ↦
    Filter.EventuallyEq.nhdsNE_deriv (mem_codiscrete_iff_forall_mem_nhdsNE.mp h z)

private lemma codiscrete_iteratedDeriv_eq' (m : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[codiscrete ℂ] g) :
    iteratedDeriv m f =ᶠ[codiscrete ℂ] iteratedDeriv m g := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact codiscrete_deriv_eq' ih

/-- Recursive differential polynomial factor `powDerivFactor m t` satisfying
`(X_0 ^ m)^{(t)} = X_0 ^ (m - t) * powDerivFactor m t` whenever `t ≤ m`. -/
def powDerivFactor (m : ℕ) : ℕ → MvPolynomial ℕ (RatFunc ℂ)
  | 0 => 1
  | t + 1 =>
      MvPolynomial.C (RatFunc.C ((m : ℂ) - (t : ℂ))) * MvPolynomial.X 1 * powDerivFactor m t +
        MvPolynomial.X 0 * diffPolyDeriv (powDerivFactor m t)

/-- Base case `t = 0` for `powDerivFactor`. -/
@[simp]
theorem powDerivFactor_zero (m : ℕ) : powDerivFactor m 0 = 1 := by rfl

/-- Recursive step for `powDerivFactor`. -/
@[simp]
theorem powDerivFactor_succ (m t : ℕ) :
    powDerivFactor m (t + 1) =
      MvPolynomial.C (RatFunc.C ((m : ℂ) - (t : ℂ))) * MvPolynomial.X 1 * powDerivFactor m t +
        MvPolynomial.X 0 * diffPolyDeriv (powDerivFactor m t) := by
  rfl

private lemma diffPolyDeriv_X_pow (i k : ℕ) :
    diffPolyDeriv ((MvPolynomial.X i : MvPolynomial ℕ (RatFunc ℂ)) ^ k) =
      MvPolynomial.C (RatFunc.C (k : ℂ)) * MvPolynomial.X i ^ (k - 1) * MvPolynomial.X (i + 1) := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, map_zero, zero_mul]
    rw [← MvPolynomial.C_1, diffPolyDeriv_C, ratFuncDeriv_one, map_zero]
  | succ k ih =>
    rw [pow_succ, diffPolyDeriv_mul, ih, diffPolyDeriv_X, Nat.add_sub_cancel]
    rcases k with _ | k
    · simp [pow_zero]
    · rw [Nat.add_sub_cancel, pow_succ (MvPolynomial.X i) k]
      have hcast : ((k + 1 : ℕ) : ℂ) + 1 = ((k + 2 : ℕ) : ℂ) := by push_cast; ring
      rw [← hcast, map_add, map_add, map_one, MvPolynomial.C_1]
      ring

private lemma diffPolyIterDeriv_add (k : ℕ) (P Q : MvPolynomial ℕ (RatFunc ℂ)) :
    diffPolyIterDeriv k (P + Q) = diffPolyIterDeriv k P + diffPolyIterDeriv k Q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [diffPolyIterDeriv_succ, diffPolyIterDeriv_succ, diffPolyIterDeriv_succ, ih,
      diffPolyDeriv_add]

private lemma diffPolyIterDeriv_C_mul (c : ℂ) (k : ℕ) (P : MvPolynomial ℕ (RatFunc ℂ)) :
    diffPolyIterDeriv k (MvPolynomial.C (RatFunc.C c) * P) =
      MvPolynomial.C (RatFunc.C c) * diffPolyIterDeriv k P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [diffPolyIterDeriv_succ, diffPolyIterDeriv_succ, ih, diffPolyDeriv_mul, diffPolyDeriv_C,
      ratFuncDeriv_C, map_zero, zero_mul, zero_add]

/-- Total-degree bound for `powDerivFactor`. -/
theorem totalDegree_powDerivFactor_le (m t : ℕ) : (powDerivFactor m t).totalDegree ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [powDerivFactor_succ]
    have hX1 : (MvPolynomial.X 1 : MvPolynomial ℕ (RatFunc ℂ)).totalDegree ≤ 1 := by simp
    have hX0 : (MvPolynomial.X 0 : MvPolynomial ℕ (RatFunc ℂ)).totalDegree ≤ 1 := by simp
    have hC0 : (MvPolynomial.C (RatFunc.C ((m : ℂ) - (t : ℂ))) :
        MvPolynomial ℕ (RatFunc ℂ)).totalDegree ≤ 0 := by rw [MvPolynomial.totalDegree_C]
    have h1 : (MvPolynomial.C (RatFunc.C ((m : ℂ) - (t : ℂ))) * MvPolynomial.X 1).totalDegree ≤
        1 :=
      (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add hC0 hX1).trans_eq (zero_add 1))
    have h2 : (MvPolynomial.C (RatFunc.C ((m : ℂ) - (t : ℂ))) * MvPolynomial.X 1 *
        powDerivFactor m t).totalDegree ≤ t + 1 :=
      ((MvPolynomial.totalDegree_mul _ _).trans (add_le_add h1 ih)).trans (by omega)
    have h3 : ((MvPolynomial.X 0 : MvPolynomial ℕ (RatFunc ℂ)) *
        diffPolyDeriv (powDerivFactor m t)).totalDegree ≤ t + 1 :=
      ((MvPolynomial.totalDegree_mul _ _).trans
        (add_le_add hX0 ((totalDegree_diffPolyDeriv_le _).trans ih))).trans (by omega)
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le h2 h3)

/-- Factorization of `(X 0 ^ m)^{(t)}` via `powDerivFactor m t` for `t ≤ m`. -/
theorem diffPolyIterDeriv_X_zero_pow {m t : ℕ} (ht : t ≤ m) :
    diffPolyIterDeriv t ((MvPolynomial.X 0 : MvPolynomial ℕ (RatFunc ℂ)) ^ m) =
      MvPolynomial.X 0 ^ (m - t) * powDerivFactor m t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have htm : t ≤ m := Nat.le_of_succ_le ht
    have hmt : m - t = (m - (t + 1)) + 1 := by omega
    rw [diffPolyIterDeriv_succ, ih htm, diffPolyDeriv_mul, diffPolyDeriv_X_pow, hmt,
      Nat.add_sub_cancel, pow_succ (MvPolynomial.X 0) (m - (t + 1)), powDerivFactor_succ]
    have hcast : (((m - (t + 1) + 1 : ℕ) : ℂ)) = (m : ℂ) - (t : ℂ) := by
      have : m - (t + 1) + 1 = m - t := by omega
      rw [this, Nat.cast_sub htm]
    rw [hcast]
    ring

private def leadFactorZero (n k t : ℕ) : MvPolynomial ℕ (RatFunc ℂ) :=
  MvPolynomial.X 0 ^ (k - t) * powDerivFactor n t

private def leadFactorNonzero (a : ℂ) (n k t : ℕ) : MvPolynomial ℕ (RatFunc ℂ) :=
  MvPolynomial.X 0 ^ (k + 2 - t) * powDerivFactor n t +
    MvPolynomial.C (RatFunc.C (a / ((n - 1 : ℕ) : ℂ))) *
      MvPolynomial.X 0 ^ (k - t) * powDerivFactor (n - 1) (t + 1)

private lemma diffPolyIterDeriv_leadingDiffPoly_zero {n k t : ℕ} (hkn : k ≤ n) (ht : t ≤ k) :
    diffPolyIterDeriv t (leadingDiffPoly 0 n) =
      MvPolynomial.X 0 ^ (n - k) * leadFactorZero n k t := by
  have hlead0 : leadingDiffPoly 0 n = (MvPolynomial.X 0 : MvPolynomial ℕ (RatFunc ℂ)) ^ n := by
    simp [leadingDiffPoly_def]
  rw [hlead0, diffPolyIterDeriv_X_zero_pow (ht.trans hkn), leadFactorZero, ← mul_assoc,
    ← pow_add]
  congr 2
  omega

private lemma diffPolyIterDeriv_leadingDiffPoly_nonzero (a : ℂ) {n k t : ℕ} (hkn : k + 2 ≤ n)
    (ht : t ≤ k) :
    diffPolyIterDeriv t (leadingDiffPoly a n) =
      MvPolynomial.X 0 ^ (n - k - 2) * leadFactorNonzero a n k t := by
  have hn2 : 2 ≤ n := by omega
  have hn1_c : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlead : leadingDiffPoly a n =
      (MvPolynomial.X 0 : MvPolynomial ℕ (RatFunc ℂ)) ^ n +
        MvPolynomial.C (RatFunc.C (a / ((n - 1 : ℕ) : ℂ))) *
          diffPolyDeriv ((MvPolynomial.X 0 : MvPolynomial ℕ (RatFunc ℂ)) ^ (n - 1)) := by
    rw [leadingDiffPoly_def, diffPolyDeriv_X_pow]
    have hn2_sub : n - 1 - 1 = n - 2 := by omega
    rw [hn2_sub, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, div_mul_cancel₀ _ hn1_c]
  rw [hlead, diffPolyIterDeriv_add, diffPolyIterDeriv_C_mul,
    show diffPolyIterDeriv t (diffPolyDeriv ((MvPolynomial.X 0 : MvPolynomial ℕ (RatFunc ℂ)) ^
      (n - 1))) = diffPolyIterDeriv (t + 1) ((MvPolynomial.X 0 : MvPolynomial ℕ (RatFunc ℂ)) ^
      (n - 1)) by rw [diffPolyIterDeriv_def, diffPolyIterDeriv_def, Function.iterate_succ_apply],
    diffPolyIterDeriv_X_zero_pow (by omega : t ≤ n),
    diffPolyIterDeriv_X_zero_pow (by omega : t + 1 ≤ n - 1), leadFactorNonzero]
  have hpow1 : (MvPolynomial.X 0 : MvPolynomial ℕ (RatFunc ℂ)) ^ (n - t) =
      MvPolynomial.X 0 ^ (n - k - 2) * MvPolynomial.X 0 ^ (k + 2 - t) := by
    rw [← pow_add]; congr 1; omega
  have hpow2 : (MvPolynomial.X 0 : MvPolynomial ℕ (RatFunc ℂ)) ^ (n - 1 - (t + 1)) =
      MvPolynomial.X 0 ^ (n - k - 2) * MvPolynomial.X 0 ^ (k - t) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow1, hpow2]
  ring

private lemma evalRatDiffPoly_pow_X_zero (m : ℕ) (f : ℂ → ℂ) :
    evalRatDiffPoly ((MvPolynomial.X 0 : MvPolynomial ℕ (RatFunc ℂ)) ^ m) f =ᶠ[codiscrete ℂ]
      fun z ↦ f z ^ m := by
  induction m with
  | zero => filter_upwards with z; simp
  | succ m ih =>
    rw [pow_succ]
    filter_upwards [evalRatDiffPoly_mul_eventuallyEq _ (MvPolynomial.X 0) f, ih] with z h1 h2
    rw [h1, h2, evalRatDiffPoly_X, iteratedDeriv_zero, pow_succ]

private lemma le_meromorphicOrderAt_finset_sum' {ι : Type*} (s : Finset ι)
    (g : ι → ℂ → ℂ) {z : ℂ} {m : WithTop ℤ}
    (hg : ∀ i ∈ s, MeromorphicAt (g i) z)
    (hord : ∀ i ∈ s, m ≤ meromorphicOrderAt (g i) z) :
    m ≤ meromorphicOrderAt (fun w ↦ ∑ i ∈ s, g i w) z := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    rw [meromorphicOrderAt_eq_top_iff.mpr (Eventually.of_forall fun _ ↦ rfl)]
    exact le_top
  | insert a t ha ih =>
    rw [show (fun w ↦ ∑ i ∈ insert a t, g i w) = g a + fun w ↦ ∑ i ∈ t, g i w from
      funext fun w ↦ Finset.sum_insert ha]
    exact (le_min (hord a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hord i (Finset.mem_insert_of_mem hi)))).trans
      (meromorphicOrderAt_add (hg a (Finset.mem_insert_self a t))
        (MeromorphicAt.fun_sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))

private lemma poleMultiplicity_eq_zero_of_meromorphicOrderAt_nonneg {f : ℂ → ℂ} (hf : Meromorphic f)
    {z : ℂ} (hnn : 0 ≤ meromorphicOrderAt f z) : poleMultiplicity f z = 0 := by
  rw [poleMultiplicity_def, divisor_apply hf.meromorphicOn (Set.mem_univ z)]
  exact Int.toNat_eq_zero.mpr (neg_nonpos.mpr (WithTop.untop₀_nonneg.mpr hnn))

private lemma finite_poles_evalRatDiffPoly (R : MvPolynomial ℕ (RatFunc ℂ)) {f : ℂ → ℂ}
    (hf : Meromorphic f) (hpoles : {z : ℂ | 0 < poleMultiplicity f z}.Finite) :
    {z : ℂ | 0 < poleMultiplicity (evalRatDiffPoly R f) z}.Finite := by
  classical
  have hfin_coeff : (⋃ d ∈ R.support,
      {z : ℂ | meromorphicOrderAt (evalRatFunc (R.coeff d)) z < 0}).Finite :=
    R.support.finite_toSet.biUnion fun d _ ↦ finite_poles_evalRatFunc (R.coeff d)
  refine (hpoles.union hfin_coeff).subset fun z hz ↦ ?_
  by_contra hnot
  rw [Set.mem_union, Set.mem_iUnion₂, not_or] at hnot
  push Not at hnot
  have hfm_nn : 0 ≤ meromorphicOrderAt f z := by
    by_contra hlt
    apply hnot.1
    change 0 < poleMultiplicity f z
    rw [poleMultiplicity_def, divisor_apply hf.meromorphicOn (Set.mem_univ z)]
    have hlt' : meromorphicOrderAt f z < 0 := lt_of_not_ge hlt
    lift meromorphicOrderAt f z to ℤ using hlt'.ne_top with m hm
    have hm_neg : m < 0 := by simpa [← hm] using hlt'
    rw [WithTop.untop₀_coe]
    omega
  obtain ⟨g, hg_an, hfg⟩ := (hf z).meromorphicOrderAt_nonneg_iff.mp hfm_nn
  have hit_nn : ∀ i : ℕ, 0 ≤ meromorphicOrderAt (iteratedDeriv i f) z := fun i ↦ by
    have heq_i : iteratedDeriv i f =ᶠ[𝓝[≠] z] iteratedDeriv i g := by
      induction i with
      | zero => exact hfg
      | succ i ih =>
        rw [iteratedDeriv_succ, iteratedDeriv_succ]
        exact ih.nhdsNE_deriv
    rw [meromorphicOrderAt_congr heq_i, iteratedDeriv_eq_iterate]
    exact (hg_an.iterated_deriv i).meromorphicOrderAt_nonneg
  have hterm_nn : ∀ d ∈ R.support,
      (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦
        evalRatFunc (R.coeff d) w * ∏ i ∈ d.support, iteratedDeriv i f w ^ d i) z := by
    intro d hd
    have hcoeff_nn : 0 ≤ meromorphicOrderAt (evalRatFunc (R.coeff d)) z :=
      not_lt.mp fun hlt ↦ hnot.2 d hd hlt
    have hprod_mer : MeromorphicAt (fun w ↦ ∏ i ∈ d.support, iteratedDeriv i f w ^ d i) z :=
      MeromorphicAt.fun_prod fun i _ ↦ (meromorphic_iteratedDeriv hf i z).fun_pow (d i)
    have hprod_nn : 0 ≤ meromorphicOrderAt (fun w ↦
        ∏ i ∈ d.support, iteratedDeriv i f w ^ d i) z := by
      rw [meromorphicOrderAt_fun_prod fun i _ ↦ (meromorphic_iteratedDeriv hf i z).fun_pow (d i)]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      change 0 ≤ meromorphicOrderAt ((iteratedDeriv i f) ^ d i) z
      rw [meromorphicOrderAt_pow (meromorphic_iteratedDeriv hf i z)]
      cases hord : meromorphicOrderAt (iteratedDeriv i f) z with
      | top => by_cases hdi : d i = 0 <;> simp [hdi]
      | coe m =>
        have hm0 : 0 ≤ m := by exact_mod_cast hord ▸ hit_nn i
        rw [show ((d i : ℕ) : WithTop ℤ) * (m : WithTop ℤ) = ((d i * m : ℤ) : WithTop ℤ) by
          norm_cast]
        exact WithTop.coe_le_coe.mpr (mul_nonneg (Nat.cast_nonneg _) hm0)
    change 0 ≤ meromorphicOrderAt
      (evalRatFunc (R.coeff d) * fun w ↦ ∏ i ∈ d.support, iteratedDeriv i f w ^ d i) z
    rw [meromorphicOrderAt_mul (meromorphic_evalRatFunc (R.coeff d) z) hprod_mer]
    exact add_nonneg hcoeff_nn hprod_nn
  have hsum_nn : 0 ≤ meromorphicOrderAt (evalRatDiffPoly R f) z := by
    refine le_meromorphicOrderAt_finset_sum' R.support _ (fun d _ ↦ ?_) hterm_nn
    exact (meromorphic_evalRatFunc (R.coeff d) z).mul
      (MeromorphicAt.fun_prod fun i _ ↦ (meromorphic_iteratedDeriv hf i z).fun_pow (d i))
  have hpm0 := poleMultiplicity_eq_zero_of_meromorphicOrderAt_nonneg
    (meromorphic_evalRatDiffPoly R hf) hsum_nn
  exact absurd hpm0 (ne_of_gt hz)

private lemma finite_poles_mul_evalRatFunc {f : ℂ → ℂ} (hf : Meromorphic f)
    (hpoles : {z : ℂ | 0 < poleMultiplicity f z}.Finite) (r : RatFunc ℂ) :
    {z : ℂ | 0 < poleMultiplicity (fun w ↦ f w * evalRatFunc r w) z}.Finite := by
  refine (hpoles.union (finite_poles_evalRatFunc r)).subset fun z hz ↦ ?_
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  have hfm_nn : 0 ≤ meromorphicOrderAt f z := by
    by_contra hlt
    apply hnot.1
    change 0 < poleMultiplicity f z
    rw [poleMultiplicity_def, divisor_apply hf.meromorphicOn (Set.mem_univ z)]
    have hlt' : meromorphicOrderAt f z < 0 := lt_of_not_ge hlt
    lift meromorphicOrderAt f z to ℤ using hlt'.ne_top with m hm
    have hm_neg : m < 0 := by simpa [← hm] using hlt'
    rw [WithTop.untop₀_coe]
    omega
  have hrm_nn : 0 ≤ meromorphicOrderAt (evalRatFunc r) z := not_lt.mp hnot.2
  have hmul_nn : 0 ≤ meromorphicOrderAt (fun w ↦ f w * evalRatFunc r w) z := by
    change 0 ≤ meromorphicOrderAt (f * evalRatFunc r) z
    rw [meromorphicOrderAt_mul (hf z) (meromorphic_evalRatFunc r z)]
    exact add_nonneg hfm_nn hrm_nn
  have hpm0 := poleMultiplicity_eq_zero_of_meromorphicOrderAt_nonneg
    (hf.mul (meromorphic_evalRatFunc r)) hmul_nn
  exact absurd hpm0 (ne_of_gt hz)

/-- If `g : ℂ → ℂ` is meromorphic on `ℂ` with finitely many poles and `m(r, g) = O(log r)`, then
`g` is a rational function (`IsRationalFunction g`). -/
theorem isRationalFunction_of_finite_poles_proximity_isBigO_log {g : ℂ → ℂ} (hg : Meromorphic g)
    (hpoles : {z : ℂ | 0 < poleMultiplicity g z}.Finite)
    (hprox : proximity g ⊤ =O[atTop] Real.log) : IsRationalFunction g := by
  obtain ⟨C, hC0, hC⟩ := unintegratedCounting_bdd_of_finite hpoles
  have hN_O : logCounting g ⊤ =O[atTop] Real.log := by
    refine IsBigO.of_bound (|logCounting g ⊤ 1| + C) ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with R hR_exp
    have h1_le_e : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hR1 : 1 ≤ R := h1_le_e.trans hR_exp
    have hlog1 : 1 ≤ Real.log R := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hR_exp
    have hsub := logCounting_sub_le_unintegratedCounting_mul_log_div g zero_lt_one hR1
    rw [div_one] at hsub
    have hN_le : logCounting g ⊤ R ≤ logCounting g ⊤ 1 + C * Real.log R := by
      have hlog_nn : 0 ≤ Real.log R := zero_le_one.trans hlog1
      linarith [mul_le_mul_of_nonneg_right (hC R) hlog_nn]
    rw [Real.norm_of_nonneg (logCounting_nonneg hR1),
      Real.norm_of_nonneg (zero_le_one.trans hlog1)]
    calc logCounting g ⊤ R ≤ logCounting g ⊤ 1 + C * Real.log R := hN_le
      _ ≤ |logCounting g ⊤ 1| * Real.log R + C * Real.log R := by
          gcongr
          exact (le_abs_self (logCounting g ⊤ 1)).trans
            (le_mul_of_one_le_right (abs_nonneg _) hlog1)
      _ = (|logCounting g ⊤ 1| + C) * Real.log R := by ring
  have hT_O : characteristic g ⊤ =O[atTop] Real.log :=
    (hprox.add hN_O).congr_left fun R ↦ rfl
  exact isRationalFunction_of_finite_poles_isBigO_log hg hpoles hT_O

private lemma analyticOrderAt_fun_pow {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) (m : ℕ) :
    analyticOrderAt (fun z ↦ f z ^ m) z₀ = m * analyticOrderAt f z₀ := by
  induction m with
  | zero =>
    simp only [pow_zero, CharP.cast_eq_zero, zero_mul]
    exact (analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.mpr one_ne_zero
  | succ m ih =>
    change analyticOrderAt ((fun z ↦ f z ^ m) • f) z₀ = ↑(m + 1) * analyticOrderAt f z₀
    rw [analyticOrderAt_smul (hf.fun_pow m) hf, ih]
    push_cast; ring

private lemma zero_order_cont_of_finite_zeros {f : ℂ → ℂ} (hf : Meromorphic f)
    {z₀ : ℂ} (hz0 : 0 < zeroMultiplicity f z₀) :
    ∃ (p : ℕ) (h : ℂ → ℂ), 1 ≤ p ∧ AnalyticAt ℂ h z₀ ∧ analyticOrderAt h z₀ = p ∧
      f =ᶠ[𝓝[≠] z₀] h := by
  have hp_pos : 0 < zeroMultiplicity f z₀ := hz0
  rw [zeroMultiplicity_def, divisor_apply hf.meromorphicOn (Set.mem_univ z₀)] at hp_pos
  have hne_top : meromorphicOrderAt f z₀ ≠ ⊤ := by
    intro htop
    rw [htop, WithTop.untop₀_top] at hp_pos
    simp at hp_pos
  lift meromorphicOrderAt f z₀ to ℤ using hne_top with m hm
  rw [WithTop.untop₀_coe] at hp_pos
  have hm_pos : 0 < m := by omega
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hm_pos.le
  have hp1 : 1 ≤ p := by omega
  obtain ⟨g, hg_an, hg_ne, hfg⟩ := (meromorphicOrderAt_eq_int_iff (hf z₀)).mp hm.symm
  refine ⟨p, fun z ↦ (z - z₀) ^ p * g z, hp1,
    ((analyticAt_id.sub analyticAt_const).pow p).mul hg_an, ?_, ?_⟩
  · have hpow_an : AnalyticAt ℂ (fun z : ℂ ↦ (z - z₀) ^ p) z₀ :=
      (analyticAt_id.sub analyticAt_const).pow p
    have hcent : analyticOrderAt (fun z : ℂ ↦ (z - z₀) ^ p) z₀ = p :=
      analyticOrderAt_centeredMonomial (𝕜 := ℂ) (z₀ := z₀) (n := p)
    change analyticOrderAt ((fun z ↦ (z - z₀) ^ p) • g) z₀ = p
    rw [analyticOrderAt_smul hpow_an hg_an, hcent,
      hg_an.analyticOrderAt_eq_zero.mpr hg_ne, add_zero]
  · filter_upwards [hfg] with z hz
    simpa [zpow_natCast, smul_eq_mul] using hz

private lemma evalRatDiffPoly_C_mul_sum {m : ℕ} (B : Fin m → RatFunc ℂ)
    (F : Fin m → MvPolynomial ℕ (RatFunc ℂ)) (f : ℂ → ℂ) :
    evalRatDiffPoly (∑ t : Fin m, MvPolynomial.C (B t) * F t) f =ᶠ[codiscrete ℂ]
      fun z ↦ ∑ t : Fin m, evalRatFunc (B t) z * evalRatDiffPoly (F t) f z := by
  have hterm : ∀ t : Fin m,
      evalRatDiffPoly (MvPolynomial.C (B t) * F t) f =ᶠ[codiscrete ℂ]
        fun z ↦ evalRatFunc (B t) z * evalRatDiffPoly (F t) f z := fun t ↦
    (evalRatDiffPoly_mul_eventuallyEq (MvPolynomial.C (B t)) (F t) f).mono fun z hz ↦ by
      simpa using hz
  have hsum_step : ∀ s : Finset (Fin m),
      evalRatDiffPoly (∑ t ∈ s, MvPolynomial.C (B t) * F t) f =ᶠ[codiscrete ℂ]
        fun z ↦ ∑ t ∈ s, evalRatDiffPoly (MvPolynomial.C (B t) * F t) f z := by
    intro s
    induction s using Finset.induction with
    | empty => filter_upwards with z; simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [evalRatDiffPoly_add_eventuallyEq (MvPolynomial.C (B a) * F a)
          (∑ x ∈ t, MvPolynomial.C (B x) * F x) f, ih] with z h1 h2
      rw [h1, h2, Finset.sum_insert ha]
  filter_upwards [hsum_step Finset.univ,
    (eventually_all_finset (Finset.univ : Finset (Fin m))).mpr fun t _ ↦ hterm t]
    with z h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun t _ ↦ h2 t (Finset.mem_univ t)

private def leadFactorSel (a : ℂ) (n k t : ℕ) : MvPolynomial ℕ (RatFunc ℂ) :=
  if a = 0 then leadFactorZero n k t else leadFactorNonzero a n k t

private lemma diffPolyIterDeriv_leadingDiffPoly_sel {a : ℂ} {n k : ℕ}
    (hbound : (a = 0 ∧ k + 1 ≤ n) ∨ (a ≠ 0 ∧ k + 4 ≤ n)) (t : Fin (k + 1)) :
    diffPolyIterDeriv t.val (leadingDiffPoly a n) =
      MvPolynomial.X 0 ^ (if a = 0 then n - k else n - k - 2) * leadFactorSel a n k t.val := by
  rcases hbound with ⟨rfl, hkn⟩ | ⟨ha0, hkn⟩
  · simp only [leadFactorSel, ↓reduceIte]
    exact diffPolyIterDeriv_leadingDiffPoly_zero (by omega) (Nat.le_of_lt_succ t.isLt)
  · simp only [leadFactorSel, ha0, ↓reduceIte]
    exact diffPolyIterDeriv_leadingDiffPoly_nonzero a (by omega) (Nat.le_of_lt_succ t.isLt)

private lemma clunie_eq_of_leading_ode {a : ℂ} {n k : ℕ} {P : MvPolynomial ℕ (RatFunc ℂ)}
    {f : ℂ → ℂ} {B : Fin (k + 1) → RatFunc ℂ} (hf : Meromorphic f)
    (hode : (fun z ↦ ∑ m : Fin (k + 1),
        evalRatFunc (B m) z * iteratedDeriv m.val (lhsTerm a P n f) z) =ᶠ[codiscrete ℂ] 0)
    (hbound : (a = 0 ∧ k + 1 ≤ n ∧ P.totalDegree ≤ n - k - 1) ∨
      (a ≠ 0 ∧ k + 4 ≤ n ∧ P.totalDegree ≤ n - k - 3)) :
    let m₀ : ℕ := if a = 0 then n - k else n - k - 2
    let R_poly : MvPolynomial ℕ (RatFunc ℂ) :=
      ∑ t : Fin (k + 1), MvPolynomial.C (B t) * leadFactorSel a n k t.val
    let Q_poly : MvPolynomial ℕ (RatFunc ℂ) :=
      -∑ t : Fin (k + 1), MvPolynomial.C (B t) * diffPolyIterDeriv t.val P
    1 ≤ m₀ ∧ Q_poly.totalDegree ≤ m₀ - 1 ∧
      (fun z ↦ f z ^ m₀ * evalRatDiffPoly R_poly f z) =ᶠ[codiscrete ℂ]
        evalRatDiffPoly Q_poly f := by
  intro m₀ R_poly Q_poly
  have hm₀_pos : 1 ≤ m₀ := by
    rcases hbound with ⟨rfl, hkn, _⟩ | ⟨ha0, hkn, _⟩
    · simp only [m₀, ↓reduceIte]; omega
    · simp only [m₀, ha0, ↓reduceIte]; omega
  have hP_deg : P.totalDegree ≤ m₀ - 1 := by
    rcases hbound with ⟨rfl, hkn, hdeg⟩ | ⟨ha0, hkn, hdeg⟩
    · simp only [m₀, ↓reduceIte]; omega
    · simp only [m₀, ha0, ↓reduceIte]; omega
  have hQ_deg : Q_poly.totalDegree ≤ m₀ - 1 := by
    refine (MvPolynomial.totalDegree_neg _).le.trans ?_
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun t _ ↦ ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simpa using (totalDegree_diffPolyIterDeriv_le t.val P).trans hP_deg
  have hbound' : (a = 0 ∧ k + 1 ≤ n) ∨ (a ≠ 0 ∧ k + 4 ≤ n) :=
    hbound.imp (fun h ↦ ⟨h.1, h.2.1⟩) (fun h ↦ ⟨h.1, h.2.1⟩)
  have hpoly_lhs :
      MvPolynomial.X 0 ^ m₀ * R_poly =
        ∑ t : Fin (k + 1),
          MvPolynomial.C (B t) * diffPolyIterDeriv t.val (leadingDiffPoly a n) := by
    dsimp only [R_poly]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [diffPolyIterDeriv_leadingDiffPoly_sel hbound' t]; ring
  have hsplit_deriv : ∀ t : Fin (k + 1),
      iteratedDeriv t.val (lhsTerm a P n f) =ᶠ[codiscrete ℂ]
        fun z ↦ evalRatDiffPoly (diffPolyIterDeriv t.val (leadingDiffPoly a n)) f z +
          evalRatDiffPoly (diffPolyIterDeriv t.val P) f z := fun t ↦ by
    have hlhs_split : lhsTerm a P n f =ᶠ[codiscrete ℂ]
        evalRatDiffPoly (leadingDiffPoly a n) f + evalRatDiffPoly P f := by
      filter_upwards [evalRatDiffPoly_leadingDiffPoly_eventuallyEq a n f] with z hz
      simp only [lhsTerm_def, Pi.add_apply]; rw [hz]
    have hiter_add :
        iteratedDeriv t.val (evalRatDiffPoly (leadingDiffPoly a n) f + evalRatDiffPoly P f)
          =ᶠ[codiscrete ℂ] fun z ↦
            iteratedDeriv t.val (evalRatDiffPoly (leadingDiffPoly a n) f) z +
              iteratedDeriv t.val (evalRatDiffPoly P f) z := by
      induction t.val with
      | zero => filter_upwards with z; simp
      | succ r ih =>
        filter_upwards [codiscrete_deriv_eq' ih,
          (meromorphic_iteratedDeriv (meromorphic_evalRatDiffPoly (leadingDiffPoly a n) hf)
            r).meromorphicOn.analyticAt_mem_codiscreteWithin,
          (meromorphic_iteratedDeriv (meromorphic_evalRatDiffPoly P hf)
            r).meromorphicOn.analyticAt_mem_codiscreteWithin] with z hdz h1 h2
        rw [iteratedDeriv_succ, hdz, deriv_fun_add h1.differentiableAt h2.differentiableAt,
          ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    filter_upwards [codiscrete_iteratedDeriv_eq' t.val hlhs_split, hiter_add,
      iteratedDeriv_evalRatDiffPoly_eventuallyEq t.val (leadingDiffPoly a n) hf,
      iteratedDeriv_evalRatDiffPoly_eventuallyEq t.val P hf] with z h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  refine ⟨hm₀_pos, hQ_deg, ?_⟩
  filter_upwards [evalRatDiffPoly_mul_eventuallyEq (MvPolynomial.X 0 ^ m₀) R_poly f,
    evalRatDiffPoly_pow_X_zero m₀ f, hpoly_lhs ▸ evalRatDiffPoly_C_mul_sum B
      (fun t ↦ diffPolyIterDeriv t.val (leadingDiffPoly a n)) f,
    evalRatDiffPoly_C_mul_sum B (fun t ↦ diffPolyIterDeriv t.val P) f, hode,
    (eventually_all_finset (Finset.univ : Finset (Fin (k + 1)))).mpr fun t _ ↦
      hsplit_deriv t] with z hmul hx hLsum hQsum hzode hsp
  simp only [Pi.zero_apply] at hzode
  have hQneg : evalRatDiffPoly Q_poly f z =
      -evalRatDiffPoly
        (∑ t : Fin (k + 1), MvPolynomial.C (B t) * diffPolyIterDeriv t.val P) f z := by
    simpa [Q_poly] using evalRatDiffPoly_neg
      (∑ t : Fin (k + 1), MvPolynomial.C (B t) * diffPolyIterDeriv t.val P) f z
  rw [← hx, ← hmul, hLsum]
  have hsum_sp : ∑ t : Fin (k + 1), evalRatFunc (B t) z *
      iteratedDeriv t.val (lhsTerm a P n f) z =
      (∑ t : Fin (k + 1), evalRatFunc (B t) z *
        evalRatDiffPoly (diffPolyIterDeriv t.val (leadingDiffPoly a n)) f z) +
      (∑ t : Fin (k + 1), evalRatFunc (B t) z *
        evalRatDiffPoly (diffPolyIterDeriv t.val P) f z) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [hsp t (Finset.mem_univ t), mul_add]
  rw [hzode] at hsum_sp
  rw [hQneg, hQsum, eq_neg_of_add_eq_zero_left hsum_sp.symm]

private lemma evalRatDiffPoly_R_poly_eventuallyEq_zero {a : ℂ} {n k : ℕ}
    {P : MvPolynomial ℕ (RatFunc ℂ)} {f : ℂ → ℂ} {B : Fin (k + 1) → RatFunc ℂ}
    (hf : Meromorphic f) (hf_trans : IsTranscendental f) (hf_ord : IsFiniteNevanlinnaOrder f)
    (hpoles : {z : ℂ | 0 < poleMultiplicity f z}.Finite)
    (hode : (fun z ↦ ∑ m : Fin (k + 1),
        evalRatFunc (B m) z * iteratedDeriv m.val (lhsTerm a P n f) z) =ᶠ[codiscrete ℂ] 0)
    (hbound : (a = 0 ∧ k + 1 ≤ n ∧ P.totalDegree ≤ n - k - 1) ∨
      (a ≠ 0 ∧ k + 4 ≤ n ∧ P.totalDegree ≤ n - k - 3)) :
    evalRatDiffPoly (∑ t : Fin (k + 1), MvPolynomial.C (B t) * leadFactorSel a n k t.val) f
      =ᶠ[codiscrete ℂ] 0 := by
  classical
  set m₀ : ℕ := if a = 0 then n - k else n - k - 2
  set R_poly : MvPolynomial ℕ (RatFunc ℂ) :=
    ∑ t : Fin (k + 1), MvPolynomial.C (B t) * leadFactorSel a n k t.val
  set Q_poly : MvPolynomial ℕ (RatFunc ℂ) :=
    -∑ t : Fin (k + 1), MvPolynomial.C (B t) * diffPolyIterDeriv t.val P
  obtain ⟨hm₀_pos, hQ_deg, hclunie_eq⟩ := clunie_eq_of_leading_ode hf hode hbound
  have hR_prox : proximity (evalRatDiffPoly R_poly f) ⊤ =O[atTop] Real.log :=
    isBigO_proximity_log_of_pow_mul_eq_ratDiffPoly_finiteOrder hf_trans hf_ord
      (hQ_deg.trans (Nat.sub_le m₀ 1)) hclunie_eq
  have hR_rat : IsRationalFunction (evalRatDiffPoly R_poly f) :=
    isRationalFunction_of_finite_poles_proximity_isBigO_log (meromorphic_evalRatDiffPoly R_poly hf)
      (finite_poles_evalRatDiffPoly R_poly hf hpoles) hR_prox
  rw [isRationalFunction_def] at hR_rat
  obtain ⟨r_R, hr_R⟩ := hR_rat
  have hr_zero : r_R = 0 := by
    by_contra hr_ne
    let toMerom (S : MvPolynomial ℕ (RatFunc ℂ)) : MvPolynomial ℕ (ℂ → ℂ) :=
      ∑ d ∈ S.support, MvPolynomial.monomial d (evalRatFunc (S.coeff d))
    have hsupp_Q : (toMerom Q_poly).support ⊆ Q_poly.support := fun d hd ↦ by
      rw [MvPolynomial.mem_support_iff] at hd
      by_contra hnot
      have hc0 : (toMerom Q_poly).coeff d = 0 := by
        simp only [toMerom, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        exact Finset.sum_eq_zero fun e he ↦ by simp [show e ≠ d from fun h ↦ hnot (h ▸ he)]
      exact hd hc0
    have hcoeff_Q : ∀ d ∈ (toMerom Q_poly).support,
        (toMerom Q_poly).coeff d = evalRatFunc (Q_poly.coeff d) := fun d hd ↦ by
      have hdQ := hsupp_Q hd
      simp only [toMerom, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single d (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd hdQ h)]
      simp
    let P_one : MvPolynomial ℕ (ℂ → ℂ) := MvPolynomial.C (evalRatFunc r_R) * MvPolynomial.X 0
    have hP_one_supp : P_one.support ⊆ {Finsupp.single 0 1} := fun d hd ↦ by
      rw [MvPolynomial.mem_support_iff] at hd
      simp only [P_one, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hd
      by_cases h : Finsupp.single 0 1 = d
      · exact Finset.mem_singleton.mpr h.symm
      · simp [h] at hd
    have hP_one_coeff : P_one.coeff (Finsupp.single 0 1) = evalRatFunc r_R := by
      simp [P_one, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    have hP_one_eval : ∀ z : ℂ, evalMeromDiffPoly P_one f z = evalRatFunc r_R z * f z := fun z ↦ by
      rw [evalMeromDiffPoly_def, Finset.sum_subset hP_one_supp fun d _ hd ↦ by
          rw [MvPolynomial.notMem_support_iff.mp hd, Pi.zero_apply, zero_mul],
        Finset.sum_singleton, hP_one_coeff]
      simp [Finsupp.support_single, iteratedDeriv_zero]
    have hQ_eval : evalRatDiffPoly Q_poly f = evalMeromDiffPoly (toMerom Q_poly) f :=
      funext (evalRatDiffPoly_eq_evalMeromDiffPoly Q_poly f)
    have hmul_eq : (fun z ↦ f z ^ (m₀ - 1) * evalMeromDiffPoly P_one f z) =ᶠ[codiscrete ℂ]
        evalMeromDiffPoly (toMerom Q_poly) f := by
      filter_upwards [hclunie_eq, hr_R] with z hz hrz
      rw [← hQ_eval, ← hz, hP_one_eval, ← hrz]
      have hm_split : (if a = 0 then n - k else n - k - 2) = (m₀ - 1) + 1 :=
        (Nat.sub_add_cancel hm₀_pos).symm
      conv_rhs => lhs; rw [hm_split, pow_succ]
      ring
    have hprox_prod : proximity (fun z ↦ f z * evalRatFunc r_R z) ⊤ =O[atTop] Real.log := by
      have h1 := isBigO_proximity_log_of_pow_mul_eq_diffPoly_finiteOrder hf_trans hf_ord
        (P := P_one) (Q := toMerom Q_poly) (n := m₀ - 1)
        (fun c hc ↦ by
          rw [Finset.mem_singleton.mp (hP_one_supp hc), hP_one_coeff]
          exact ⟨meromorphic_evalRatFunc r_R, isBigO_proximity_evalRatFunc_log r_R⟩)
        (fun d hd ↦ by
          rw [hcoeff_Q d hd]
          exact ⟨meromorphic_evalRatFunc _, isBigO_proximity_evalRatFunc_log _⟩)
        ((Finset.sup_mono hsupp_Q).trans hQ_deg) hmul_eq
      rwa [show evalMeromDiffPoly P_one f = fun z ↦ f z * evalRatFunc r_R z from
        funext fun z ↦ by rw [hP_one_eval, mul_comm]] at h1
    have hrat_prod : IsRationalFunction (fun z ↦ f z * evalRatFunc r_R z) :=
      isRationalFunction_of_finite_poles_proximity_isBigO_log
        (hf.mul (meromorphic_evalRatFunc r_R))
        (finite_poles_mul_evalRatFunc hf hpoles r_R) hprox_prod
    rw [isRationalFunction_def] at hrat_prod
    obtain ⟨r_prod, hr_prod⟩ := hrat_prod
    have hrat_f : IsRationalFunction f := by
      refine (isRationalFunction_def f).mpr ⟨r_prod / r_R, ?_⟩
      filter_upwards [hr_prod, evalRatFunc_div_eventuallyEq r_prod r_R,
        (meromorphic_evalRatFunc r_R).meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
          fun z _ htop ↦ by
            have hzero : evalRatFunc r_R =ᶠ[codiscrete ℂ] evalRatFunc 0 :=
              ((Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero
                (meromorphic_evalRatFunc r_R)).mp ⟨z, htop⟩).mono fun w hw ↦ by
                  simpa [evalRatFunc_zero] using hw
            exact hr_ne (evalRatFunc_injective_codiscrete hzero)] with z hpz hdiv hrnz
      rw [hdiv, ← hpz, mul_div_cancel_right₀ _ hrnz]
    exact ((isTranscendental_iff_not_isRationalFunction hf).mp hf_trans) hrat_f
  filter_upwards [hr_R] with z hrz
  simp [hrz, hr_zero]

private lemma finite_zeros_leadFactor_order {a : ℂ} {n k : ℕ} {f : ℂ → ℂ} (hf : Meromorphic f)
    (hbound : (a = 0 ∧ k + 1 ≤ n) ∨ (a ≠ 0 ∧ k + 4 ≤ n)) {z₀ : ℂ} {p : ℕ} (hp1 : 1 ≤ p)
    {h : ℂ → ℂ} (hh_an : AnalyticAt ℂ h z₀) (hh_ord : analyticOrderAt h z₀ = p)
    (hfh : f =ᶠ[𝓝[≠] z₀] h) :
    ∀ t : Fin (k + 1),
      meromorphicOrderAt (evalRatDiffPoly (leadFactorSel a n k t.val) f) z₀ =
        (((if a = 0 then k * p - t.val else (k + 1) * p - 1 - t.val : ℕ) : ℤ) : WithTop ℤ) := by
  let m₀ : ℕ := if a = 0 then n - k else n - k - 2
  let lhs_h : ℂ → ℂ := fun w ↦ h w ^ n + a * h w ^ (n - 2) * deriv h w
  have hlhs_an : AnalyticAt ℂ lhs_h z₀ :=
    (hh_an.pow n).add (((analyticAt_const.mul (hh_an.pow (n - 2)))).mul hh_an.deriv)
  have hlhs_ord : analyticOrderAt lhs_h z₀ =
      ((if a = 0 then n * p else (n - 1) * p - 1 : ℕ) : ENat) := by
    by_cases ha0 : a = 0
    · simp only [ha0, ↓reduceIte]
      have hlhs0 : lhs_h = fun w ↦ h w ^ n := by ext w; simp [lhs_h, ha0]
      rw [hlhs0, analyticOrderAt_fun_pow hh_an n, hh_ord]
      norm_cast
    · simp only [ha0, ↓reduceIte]
      have hpow_n : analyticOrderAt (fun w ↦ h w ^ n) z₀ = ((n * p : ℕ) : ENat) := by
        rw [analyticOrderAt_fun_pow hh_an n, hh_ord]; norm_cast
      have hderiv_ord : analyticOrderAt (deriv h) z₀ = ((p - 1 : ℕ) : ENat) := by
        have h1 := analyticOrderAt_deriv_of_pos hh_an (n := p - 1)
          (by rw [hh_ord]; norm_cast; omega)
        simpa using h1
      have hn2 : 2 ≤ n := by
        rcases hbound with ⟨rfl, _⟩ | ⟨_, hkn⟩
        · exact absurd rfl ha0
        · omega
      have ha_ord : analyticOrderAt (fun w ↦ a * h w ^ (n - 2) * deriv h w) z₀ =
          (((n - 1) * p - 1 : ℕ) : ENat) := by
        have ha_c : analyticOrderAt (fun _ : ℂ ↦ a) z₀ = 0 :=
          analyticAt_const.analyticOrderAt_eq_zero.mpr ha0
        have hord12 : analyticOrderAt (fun w ↦ a * h w ^ (n - 2)) z₀ =
            (((n - 2) * p : ℕ) : ENat) := by
          change analyticOrderAt ((fun _ : ℂ ↦ a) • (fun w ↦ h w ^ (n - 2))) z₀ = _
          rw [analyticOrderAt_smul analyticAt_const (hh_an.fun_pow (n - 2)), ha_c,
            analyticOrderAt_fun_pow hh_an (n - 2), hh_ord, zero_add]
          norm_cast
        change analyticOrderAt ((fun w ↦ a * h w ^ (n - 2)) • deriv h) z₀ = _
        rw [analyticOrderAt_smul ((analyticAt_const (v := a)).fun_mul (hh_an.fun_pow (n - 2)))
          hh_an.deriv, hord12, hderiv_ord]
        have hnat_eq : (n - 2) * p + (p - 1) = (n - 1) * p - 1 := by
          zify [hn2, hp1, show 1 ≤ n by omega,
            show 1 ≤ (n - 1) * p from Nat.mul_pos (by omega) hp1]
          ring
        exact_mod_cast hnat_eq
      rw [show lhs_h = (fun w ↦ h w ^ n) + fun w ↦ a * h w ^ (n - 2) * deriv h w from rfl,
        analyticOrderAt_add_eq_right_of_lt]
      · exact ha_ord
      · rw [ha_ord, hpow_n]
        norm_cast
        have hlt_np : (n - 1) * p - 1 < n * p := by
          have : (n - 1) * p + p = n * p := by zify [show 1 ≤ n by omega]; ring
          omega
        exact hlt_np
  intro t
  have hM0_ge : t.val ≤ (if a = 0 then n * p else (n - 1) * p - 1) := by
    rcases hbound with ⟨rfl, hkn⟩ | ⟨ha0, hkn⟩
    · simp only [↓reduceIte]
      exact (Nat.le_of_lt_succ t.isLt).trans ((by omega : k ≤ n).trans
        (Nat.le_mul_of_pos_right n hp1))
    · simp only [ha0, ↓reduceIte]
      have h1 : t.val ≤ k := Nat.le_of_lt_succ t.isLt
      have h2 : k + 1 ≤ (n - 1) * p := (by omega : k + 1 ≤ n - 1).trans
        (Nat.le_mul_of_pos_right (n - 1) hp1)
      omega
  have hit_h : analyticOrderAt (iteratedDeriv t.val lhs_h) z₀ =
      (((if a = 0 then n * p else (n - 1) * p - 1) - t.val : ℕ) : ENat) := by
    rw [iteratedDeriv_eq_iterate]
    exact analyticOrderAt_iterated_deriv hlhs_ord.symm hM0_ge
  have hlhs_fh : (fun w ↦ f w ^ n + a * f w ^ (n - 2) * deriv f w) =ᶠ[𝓝[≠] z₀] lhs_h := by
    filter_upwards [hfh, hfh.nhdsNE_deriv] with w hw hdw
    simp only [lhs_h, hw, hdw]
  have hit_eq : iteratedDeriv t.val (fun w ↦ f w ^ n + a * f w ^ (n - 2) * deriv f w)
      =ᶠ[𝓝[≠] z₀] iteratedDeriv t.val lhs_h := by
    clear hlhs_ord hit_h
    induction t.val with
    | zero => exact hlhs_fh
    | succ r ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      exact ih.nhdsNE_deriv
  have hprod_eq :
      (fun z ↦ f z ^ m₀ * evalRatDiffPoly (leadFactorSel a n k t.val) f z) =ᶠ[codiscrete ℂ]
        iteratedDeriv t.val (fun w ↦ f w ^ n + a * f w ^ (n - 2) * deriv f w) := by
    have h1 := evalRatDiffPoly_mul_eventuallyEq (MvPolynomial.X 0 ^ m₀)
      (leadFactorSel a n k t.val) f
    have h2 := evalRatDiffPoly_pow_X_zero m₀ f
    have h3 := diffPolyIterDeriv_leadingDiffPoly_sel hbound t ▸
      iteratedDeriv_evalRatDiffPoly_eventuallyEq t.val (leadingDiffPoly a n) hf
    have h4 := codiscrete_iteratedDeriv_eq' t.val
      (evalRatDiffPoly_leadingDiffPoly_eventuallyEq a n f)
    filter_upwards [h1, h2, h3, h4] with z h1z h2z h3z h4z
    rw [← h2z, ← h1z, ← h3z, h4z]
  have hord_mul := meromorphicOrderAt_congr
    (Filter.EventuallyEq.trans (mem_codiscrete_iff_forall_mem_nhdsNE.mp hprod_eq z₀) hit_eq)
  have hmul_split :
      meromorphicOrderAt (fun z ↦ f z ^ m₀ * evalRatDiffPoly (leadFactorSel a n k t.val) f z) z₀ =
        m₀ * meromorphicOrderAt f z₀ +
          meromorphicOrderAt (evalRatDiffPoly (leadFactorSel a n k t.val) f) z₀ := by
    change meromorphicOrderAt ((f ^ m₀) * evalRatDiffPoly (leadFactorSel a n k t.val) f) z₀ = _
    rw [meromorphicOrderAt_mul ((hf z₀).pow m₀)
        ((meromorphic_evalRatDiffPoly (leadFactorSel a n k t.val) hf) z₀),
      meromorphicOrderAt_pow (hf z₀)]
  rw [hmul_split, meromorphicOrderAt_congr hfh, hh_an.meromorphicOrderAt_eq, hh_ord,
    iteratedDeriv_eq_iterate, (AnalyticAt.iterated_deriv hlhs_an t.val).meromorphicOrderAt_eq,
    ← iteratedDeriv_eq_iterate, hit_h] at hord_mul
  have hge_mp : m₀ * p ≤ (if a = 0 then n * p else (n - 1) * p - 1) - t.val := by
    rcases hbound with ⟨rfl, hkn⟩ | ⟨ha0, hkn⟩
    · simp only [↓reduceIte, m₀]
      have hsum_p : (n - k) * p + k * p = n * p := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have htk : t.val ≤ k * p :=
        (Nat.le_of_lt_succ t.isLt).trans (Nat.le_mul_of_pos_right k hp1)
      omega
    · simp only [ha0, ↓reduceIte, m₀]
      have hsum_p : (n - k - 2) * p + (k + 1) * p = (n - 1) * p := by
        rw [← Nat.add_mul]; congr 1; omega
      have htk : t.val + 1 ≤ (k + 1) * p :=
        (by have := t.isLt; omega : t.val + 1 ≤ k + 1).trans
          (Nat.le_mul_of_pos_right (k + 1) hp1)
      omega
  have hsub_nat : (if a = 0 then n * p else (n - 1) * p - 1) - t.val - m₀ * p =
      if a = 0 then k * p - t.val else (k + 1) * p - 1 - t.val := by
    rcases hbound with ⟨rfl, hkn⟩ | ⟨ha0, hkn⟩
    · simp only [↓reduceIte, m₀]
      have hsum_p : (n - k) * p + k * p = n * p := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    · simp only [ha0, ↓reduceIte, m₀]
      have hsum_p : (n - k - 2) * p + (k + 1) * p = (n - 1) * p := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
  simp only [ENat.map_natCast] at hord_mul
  cases hord : meromorphicOrderAt (evalRatDiffPoly (leadFactorSel a n k t.val) f) z₀ with
  | top =>
    rw [hord, WithTop.add_top] at hord_mul
    exact absurd hord_mul.symm WithTop.coe_ne_top
  | coe v =>
    have hsplit_nat : (if a = 0 then n * p else (n - 1) * p - 1) - t.val =
        m₀ * p + (if a = 0 then k * p - t.val else (k + 1) * p - 1 - t.val) := by
      rw [← hsub_nat, Nat.add_sub_cancel' hge_mp]
    rw [hord, hsplit_nat, ← WithTop.coe_natCast m₀, ← WithTop.coe_mul, ← WithTop.coe_add]
      at hord_mul
    have hv := WithTop.coe_eq_coe.mp hord_mul
    push_cast at hv
    congr 1
    push_cast
    exact add_left_cancel hv

/-- Unified zero-finiteness theorem for solutions of Equation (2.1) after Cramer elimination:
if `f` is finite-order transcendental meromorphic with finitely many poles and solves
`∑ m : Fin (k + 1), B_m * (f^n + a f^{n-2} f' + P[f])^{(m)} = 0` codiscretely with `B_k ≠ 0`
and `P.totalDegree ≤ n - k - 1` (`a = 0`) or `P.totalDegree ≤ n - k - 3` (`a ≠ 0`), then `f` has
at most finitely many zeros. -/
theorem finite_zeros_of_leading_ode {a : ℂ} {n k : ℕ} {P : MvPolynomial ℕ (RatFunc ℂ)}
    {f : ℂ → ℂ} {B : Fin (k + 1) → RatFunc ℂ}
    (hf : Meromorphic f)
    (hf_trans : IsTranscendental f) (hf_ord : IsFiniteNevanlinnaOrder f)
    (hpoles : {z : ℂ | 0 < poleMultiplicity f z}.Finite)
    (hB_last : B (Fin.last k) ≠ 0)
    (hode : (fun z ↦ ∑ m : Fin (k + 1),
        evalRatFunc (B m) z * iteratedDeriv m.val (lhsTerm a P n f) z) =ᶠ[codiscrete ℂ] 0)
    (hbound : (a = 0 ∧ k + 1 ≤ n ∧ P.totalDegree ≤ n - k - 1) ∨
      (a ≠ 0 ∧ k + 4 ≤ n ∧ P.totalDegree ≤ n - k - 3)) :
    {z : ℂ | 0 < zeroMultiplicity f z}.Finite := by
  classical
  let R_poly : MvPolynomial ℕ (RatFunc ℂ) :=
    ∑ t : Fin (k + 1), MvPolynomial.C (B t) * leadFactorSel a n k t.val
  have hR_zero := evalRatDiffPoly_R_poly_eventuallyEq_zero hf hf_trans hf_ord hpoles hode hbound
  have hbound' : (a = 0 ∧ k + 1 ≤ n) ∨ (a ≠ 0 ∧ k + 4 ≤ n) :=
    hbound.imp (fun h ↦ ⟨h.1, h.2.1⟩) (fun h ↦ ⟨h.1, h.2.1⟩)
  let S_bad : Set ℂ :=
    (⋃ t : Fin (k + 1), {z : ℂ | meromorphicOrderAt (evalRatFunc (B t)) z < 0}) ∪
      {z : ℂ | 0 < meromorphicOrderAt (evalRatFunc (B (Fin.last k))) z}
  have hS_fin : S_bad.Finite :=
    (Set.finite_iUnion fun t ↦ finite_poles_evalRatFunc (B t)).union
      (finite_zeros_evalRatFunc hB_last)
  refine hS_fin.subset fun z₀ hz₀ ↦ ?_
  by_contra hz_not
  rw [Set.mem_union, Set.mem_iUnion, not_or] at hz_not
  push Not at hz_not
  have hB_nn : ∀ t : Fin (k + 1), 0 ≤ meromorphicOrderAt (evalRatFunc (B t)) z₀ := fun t ↦
    not_lt.mp (hz_not.1 t)
  have hB_last_eq : meromorphicOrderAt (evalRatFunc (B (Fin.last k))) z₀ = 0 :=
    le_antisymm (not_lt.mp hz_not.2) (hB_nn (Fin.last k))
  obtain ⟨p, h, hp1, hh_an, hh_ord, hfh⟩ := zero_order_cont_of_finite_zeros hf hz₀
  have hit_ord := finite_zeros_leadFactor_order hf hbound' hp1 hh_an hh_ord hfh
  let M_k : ℤ := (if a = 0 then k * p - k else (k + 1) * p - 1 - k : ℕ)
  have hMk_lt : ∀ t : Fin k,
      (M_k : WithTop ℤ) <
        meromorphicOrderAt (fun z ↦ evalRatFunc (B t.castSucc) z *
          evalRatDiffPoly (leadFactorSel a n k t.castSucc.val) f z) z₀ := fun t ↦ by
    have hmul : meromorphicOrderAt (fun z ↦ evalRatFunc (B t.castSucc) z *
          evalRatDiffPoly (leadFactorSel a n k t.castSucc.val) f z) z₀ =
        meromorphicOrderAt (evalRatFunc (B t.castSucc)) z₀ +
          meromorphicOrderAt (evalRatDiffPoly (leadFactorSel a n k t.castSucc.val) f) z₀ := by
      change meromorphicOrderAt (evalRatFunc (B t.castSucc) *
        evalRatDiffPoly (leadFactorSel a n k t.castSucc.val) f) z₀ = _
      exact meromorphicOrderAt_mul (meromorphic_evalRatFunc (B t.castSucc) z₀)
        (meromorphic_evalRatDiffPoly (leadFactorSel a n k t.castSucc.val) hf z₀)
    rw [hmul, hit_ord t.castSucc]
    have hlt_ord : M_k < (if a = 0 then k * p - t.val else (k + 1) * p - 1 - t.val : ℕ) := by
      rcases hbound' with ⟨rfl, _⟩ | ⟨ha0, _⟩
      · simp only [M_k, ↓reduceIte]
        have := t.isLt
        have : k ≤ k * p := Nat.le_mul_of_pos_right k hp1
        omega
      · simp only [M_k, ha0, ↓reduceIte]
        have := t.isLt
        have : k + 1 ≤ (k + 1) * p := Nat.le_mul_of_pos_right (k + 1) hp1
        omega
    exact (WithTop.coe_lt_coe.mpr hlt_ord).trans_le (le_add_of_nonneg_left (hB_nn t.castSucc))
  have hlast_ord :
      meromorphicOrderAt (fun z ↦ evalRatFunc (B (Fin.last k)) z *
          evalRatDiffPoly (leadFactorSel a n k (Fin.last k).val) f z) z₀ =
        (M_k : WithTop ℤ) := by
    have hmul : meromorphicOrderAt (fun z ↦ evalRatFunc (B (Fin.last k)) z *
          evalRatDiffPoly (leadFactorSel a n k (Fin.last k).val) f z) z₀ =
        meromorphicOrderAt (evalRatFunc (B (Fin.last k))) z₀ +
          meromorphicOrderAt (evalRatDiffPoly (leadFactorSel a n k (Fin.last k).val) f) z₀ := by
      change meromorphicOrderAt (evalRatFunc (B (Fin.last k)) *
        evalRatDiffPoly (leadFactorSel a n k (Fin.last k).val) f) z₀ = _
      exact meromorphicOrderAt_mul (meromorphic_evalRatFunc (B (Fin.last k)) z₀)
        (meromorphic_evalRatDiffPoly (leadFactorSel a n k (Fin.last k).val) hf z₀)
    rw [hmul, hB_last_eq, zero_add, hit_ord (Fin.last k)]
    simp [M_k]
  have hR_sum_eq :
      evalRatDiffPoly R_poly f =ᶠ[codiscrete ℂ] fun z ↦
        (∑ t : Fin k, evalRatFunc (B t.castSucc) z *
          evalRatDiffPoly (leadFactorSel a n k t.castSucc.val) f z) +
        evalRatFunc (B (Fin.last k)) z *
          evalRatDiffPoly (leadFactorSel a n k (Fin.last k).val) f z := by
    filter_upwards [evalRatDiffPoly_C_mul_sum B (fun t ↦ leadFactorSel a n k t.val) f] with z hz
    dsimp only [R_poly]
    rw [hz, Fin.sum_univ_castSucc]
  have hsum_init_gt :
      (M_k + 1 : WithTop ℤ) ≤
        meromorphicOrderAt (fun z ↦ ∑ t : Fin k, evalRatFunc (B t.castSucc) z *
          evalRatDiffPoly (leadFactorSel a n k t.castSucc.val) f z) z₀ := by
    refine le_meromorphicOrderAt_finset_sum' Finset.univ _ (fun (t : Fin k) _ ↦
      (meromorphic_evalRatFunc (B t.castSucc) z₀).mul
        (meromorphic_evalRatDiffPoly (leadFactorSel a n k t.castSucc.val) hf z₀)) fun t _ ↦ ?_
    have hlt := hMk_lt t
    cases hord : meromorphicOrderAt (fun z ↦ evalRatFunc (B t.castSucc) z *
        evalRatDiffPoly (leadFactorSel a n k t.castSucc.val) f z) z₀ with
    | top => exact le_top
    | coe v =>
      rw [hord] at hlt
      norm_cast at hlt ⊢
  have hR_ord : meromorphicOrderAt (evalRatDiffPoly R_poly f) z₀ = (M_k : WithTop ℤ) := by
    rw [meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hR_sum_eq z₀)]
    change meromorphicOrderAt
      ((fun z ↦ ∑ t : Fin k, evalRatFunc (B t.castSucc) z *
          evalRatDiffPoly (leadFactorSel a n k t.castSucc.val) f z) +
        fun z ↦ evalRatFunc (B (Fin.last k)) z *
          evalRatDiffPoly (leadFactorSel a n k (Fin.last k).val) f z) z₀ = _
    refine (meromorphicOrderAt_add_eq_right_of_lt (MeromorphicAt.fun_sum fun (t : Fin k) _ ↦
      (meromorphic_evalRatFunc (B t.castSucc) z₀).mul
        (meromorphic_evalRatDiffPoly (leadFactorSel a n k t.castSucc.val) hf z₀)) ?_).trans
      hlast_ord
    rw [hlast_ord]
    exact (WithTop.coe_lt_coe.mpr (lt_add_one M_k)).trans_le hsum_init_gt
  have hR_top : meromorphicOrderAt (evalRatDiffPoly R_poly f) z₀ = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hR_zero z₀)
  rw [hR_top] at hR_ord
  exact WithTop.top_ne_coe hR_ord

end Papers.arxiv_2103_14893
