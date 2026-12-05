module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, "Integral
   Recurrences from A to Z", arXiv:2102.10170 (v1), https://arxiv.org/abs/2102.10170. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Nat.Choose.Central

/-!
# The Almkvist–Zeilberger Method and Elementary Case Studies

This module formalizes the Introduction and Sections 1–3 of Robert Dougherty-Bliss, *Integral
Recurrences from A to Z* (`arXiv:2102.10170v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

- **Section 1 (Quickstart guide to the AZ algorithm)**:
  - `shiftSeq`, `shiftFun`, `linRecOp`, and `fib_shift_recurrence`: shift operators on sequences
    and parameter-dependent functions, linear recurrence operators, and the Fibonacci shift
    recurrence.
  - `wz_sum_Ico_eq` and `wz_sum_Ico_eq_zero`: the finite telescoping Wilf–Zeilberger summation
    principle.
  - `az_intervalIntegral_eq`, `az_intervalIntegral_unit_eq`, `az_intervalIntegral_unit_eq_zero`,
    `az_integral_Ioi_eq_zero`, and `az_integral_univ_eq_zero`: the general Almkvist–Zeilberger
    definite and improper integral recurrence principles.
- **Introduction case study**:
  - `introIntegrand`, `introIntegral`, `hasDerivAt_neg_mul_introIntegrand`,
    `introIntegral_az_recurrence`, `introIntegral_succ`, `introIntegral_zero`, and
    `introIntegral_eq`: evaluation of `∫ x : ℝ, x^(2n) / (x^2 + 1)^(n + 1) = π / 4^n * C(2n, n)`.
- **Section 2 (Factorials)**:
  - `factorialIntegrand`, `factorialIntegral`, `hasDerivAt_factorialCert`,
    `factorialIntegral_az_recurrence`, `factorialIntegral_succ`, `factorialIntegral_zero`, and
    `factorialIntegral_eq_factorial`: evaluation of `∫ x in Ioi 0, exp (-x) * x^n = n!`.
- **Section 3 ("A Complicated Integral")**:
  - `complicatedIntegrand`, `complicatedIntegral`, `hasDerivAt_complicatedCert`,
    `complicatedIntegral_az_recurrence`, `complicatedIntegral_succ`, `complicatedIntegral_zero`,
    and `complicatedIntegral_eq`: evaluation of
    `∫ x in Ioi 0, x^n / (x + 1)^(n + r + 1) = (r * C(r + n, n))⁻¹` for `0 < r`.
-/

@[expose] public section

namespace Papers.arxiv_2102_10170

open Filter Topology MeasureTheory

/-! ### Section 1: Shift operators, WZ telescoping, and general AZ principles -/

/-- The forward shift operator `N a(n) = a(n + 1)` on sequences. -/
def shiftSeq {α : Type*} (a : ℕ → α) (n : ℕ) : α :=
  a (n + 1)

@[simp]
theorem shiftSeq_apply {α : Type*} (a : ℕ → α) (n : ℕ) :
    shiftSeq a n = a (n + 1) :=
  rfl

@[simp]
theorem shiftSeq_iterate {α : Type*} (k : ℕ) (a : ℕ → α) (n : ℕ) :
    (shiftSeq^[k] a) n = a (n + k) := by
  induction k generalizing a n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, shiftSeq_apply]
    exact congrArg a (by omega)

/-- The forward shift operator `N F_n(x) = F_{n + 1}(x)` on parameter-dependent functions. -/
def shiftFun (F : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  F (n + 1) x

@[simp]
theorem shiftFun_apply (F : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :
    shiftFun F n x = F (n + 1) x :=
  rfl

@[simp]
theorem shiftFun_iterate (k : ℕ) (F : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (shiftFun^[k] F) n x = F (n + k) x := by
  induction k generalizing F n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, shiftFun_apply]
    exact congrFun (congrArg F (by omega)) x

/-- The Fibonacci sequence satisfies `(N² - N - 1) F(n) = 0`. -/
theorem fib_shift_recurrence (n : ℕ) :
    ((shiftSeq (shiftSeq fun k => (Nat.fib k : ℤ)) n) -
      shiftSeq (fun k => (Nat.fib k : ℤ)) n - (Nat.fib n : ℤ)) = 0 := by
  simp only [shiftSeq_apply]
  have h : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h' : (Nat.fib (n + 2) : ℤ) = (Nat.fib n : ℤ) + (Nat.fib (n + 1) : ℤ) := by
    exact_mod_cast h
  linarith

/-- A general linear recurrence operator `L(N, n) a(n) = ∑_{k=0}^d p_k(n) a(n + k)`. -/
def linRecOp (d : ℕ) (p : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), p k n * a (n + k)

@[simp]
theorem linRecOp_apply (d : ℕ) (p : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (n : ℕ) :
    linRecOp d p a n = ∑ k ∈ Finset.range (d + 1), p k n * a (n + k) :=
  rfl

private lemma sum_Ico_sub_eq {a b : ℕ} (hab : a ≤ b) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico a b, (g (k + 1) - g k) = g b - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

/-- General Wilf–Zeilberger finite telescoping sum principle on `[a, b)`. -/
theorem wz_sum_Ico_eq {d a b n : ℕ} (hab : a ≤ b)
    (p : ℕ → ℕ → ℝ) (f G : ℕ → ℕ → ℝ)
    (hcert : ∀ k ∈ Finset.Ico a b,
      ∑ j ∈ Finset.range (d + 1), p j n * f (n + j) k = G n (k + 1) - G n k) :
    ∑ j ∈ Finset.range (d + 1), p j n * (∑ k ∈ Finset.Ico a b, f (n + j) k) =
      G n b - G n a := by
  have hswap :
      ∑ j ∈ Finset.range (d + 1), p j n * (∑ k ∈ Finset.Ico a b, f (n + j) k) =
        ∑ k ∈ Finset.Ico a b, ∑ j ∈ Finset.range (d + 1), p j n * f (n + j) k := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap, Finset.sum_congr rfl hcert]
  exact sum_Ico_sub_eq hab (G n)

/-- Homogeneous Wilf–Zeilberger finite telescoping recurrence when boundary terms vanish. -/
theorem wz_sum_Ico_eq_zero {d a b n : ℕ} (hab : a ≤ b)
    (p : ℕ → ℕ → ℝ) (f G : ℕ → ℕ → ℝ)
    (hcert : ∀ k ∈ Finset.Ico a b,
      ∑ j ∈ Finset.range (d + 1), p j n * f (n + j) k = G n (k + 1) - G n k)
    (ha : G n a = 0) (hb : G n b = 0) :
    ∑ j ∈ Finset.range (d + 1), p j n * (∑ k ∈ Finset.Ico a b, f (n + j) k) = 0 := by
  rw [wz_sum_Ico_eq hab p f G hcert, ha, hb, sub_zero]

private lemma intervalIntegrable_finset_sum_fun {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfun : (fun x => ∑ j ∈ insert i s, f j x) =
        fun x => f i x + ∑ j ∈ s, f j x := by
      funext x
      exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_fun {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfun : (fun x => ∑ j ∈ insert i s, f j x) =
        fun x => f i x + ∑ j ∈ s, f j x := by
      funext x
      exact Finset.sum_insert hi
    rw [hfun, Finset.sum_insert hi]
    have hsi : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum_fun s hsi), ih hsi]

private lemma integrable_finset_sum_fun {ι : Type*} (s : Finset ι) {μ : Measure ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfun : (fun x => ∑ j ∈ insert i s, f j x) =
        fun x => f i x + ∑ j ∈ s, f j x := by
      funext x
      exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_fun {ι : Type*} (s : Finset ι) {μ : Measure ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfun : (fun x => ∑ j ∈ insert i s, f j x) =
        fun x => f i x + ∑ j ∈ s, f j x := by
      funext x
      exact Finset.sum_insert hi
    rw [hfun, Finset.sum_insert hi]
    have hsi : ∀ j ∈ s, Integrable (f j) μ :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_fun s hsi), ih hsi]

/-- General Almkvist–Zeilberger definite integral identity on `[a, b]`. -/
theorem az_intervalIntegral_eq {d n : ℕ} {a b : ℝ} (hab : a ≤ b)
    (p : ℕ → ℕ → ℝ) (F R : ℕ → ℝ → ℝ)
    (hint : ∀ k ∈ Finset.range (d + 1), IntervalIntegrable (F (n + k)) volume a b)
    (hcont : ContinuousOn (fun x => R n x * F n x) (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (fun x => R n x * F n x)
        (∑ k ∈ Finset.range (d + 1), p k n * F (n + k) x) x) :
    ∑ k ∈ Finset.range (d + 1), p k n * (∫ x in a..b, F (n + k) x) =
      R n b * F n b - R n a * F n a := by
  have hint_mul : ∀ k ∈ Finset.range (d + 1),
      IntervalIntegrable (fun x => p k n * F (n + k) x) volume a b :=
    fun k hk => (hint k hk).const_mul (p k n)
  have hint_sum :
      IntervalIntegrable (fun x => ∑ k ∈ Finset.range (d + 1), p k n * F (n + k) x) volume a b :=
    intervalIntegrable_finset_sum_fun (Finset.range (d + 1)) hint_mul
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint_sum
  calc
    ∑ k ∈ Finset.range (d + 1), p k n * (∫ x in a..b, F (n + k) x)
        = ∑ k ∈ Finset.range (d + 1), ∫ x in a..b, p k n * F (n + k) x := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul]
    _ = ∫ x in a..b, ∑ k ∈ Finset.range (d + 1), p k n * F (n + k) x :=
      (intervalIntegral_finset_sum_fun (Finset.range (d + 1)) hint_mul).symm
    _ = R n b * F n b - R n a * F n a := hftc

/-- General Almkvist–Zeilberger definite integral identity on `[0, 1]`. -/
theorem az_intervalIntegral_unit_eq {d n : ℕ}
    (p : ℕ → ℕ → ℝ) (F R : ℕ → ℝ → ℝ)
    (hint : ∀ k ∈ Finset.range (d + 1), IntervalIntegrable (F (n + k)) volume (0 : ℝ) 1)
    (hcont : ContinuousOn (fun x => R n x * F n x) (Set.Icc (0 : ℝ) 1))
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x => R n x * F n x)
        (∑ k ∈ Finset.range (d + 1), p k n * F (n + k) x) x) :
    ∑ k ∈ Finset.range (d + 1), p k n * (∫ x in (0 : ℝ)..1, F (n + k) x) =
      R n 1 * F n 1 - R n 0 * F n 0 :=
  az_intervalIntegral_eq (by norm_num) p F R hint hcont hderiv

/-- Homogeneous Almkvist–Zeilberger recurrence on `[0, 1]` when `F_n(0) = F_n(1) = 0`. -/
theorem az_intervalIntegral_unit_eq_zero {d n : ℕ}
    (p : ℕ → ℕ → ℝ) (F R : ℕ → ℝ → ℝ)
    (hint : ∀ k ∈ Finset.range (d + 1), IntervalIntegrable (F (n + k)) volume (0 : ℝ) 1)
    (hcont : ContinuousOn (fun x => R n x * F n x) (Set.Icc (0 : ℝ) 1))
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x => R n x * F n x)
        (∑ k ∈ Finset.range (d + 1), p k n * F (n + k) x) x)
    (h0 : F n 0 = 0) (h1 : F n 1 = 0) :
    ∑ k ∈ Finset.range (d + 1), p k n * (∫ x in (0 : ℝ)..1, F (n + k) x) = 0 := by
  rw [az_intervalIntegral_unit_eq p F R hint hcont hderiv, h0, h1]
  ring

/-- General Almkvist–Zeilberger improper integral recurrence on `(0, ∞)`. -/
theorem az_integral_Ioi_eq_zero {d n : ℕ}
    (p : ℕ → ℕ → ℝ) (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ)
    (hint : ∀ k ∈ Finset.range (d + 1), IntegrableOn (F (n + k)) (Set.Ioi (0 : ℝ)))
    (hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt G (∑ k ∈ Finset.range (d + 1), p k n * F (n + k) x) x)
    (hzero : G 0 = 0) (htop : Tendsto G atTop (𝓝 0)) :
    ∑ k ∈ Finset.range (d + 1), p k n * (∫ x in Set.Ioi (0 : ℝ), F (n + k) x) = 0 := by
  have hint_mul : ∀ k ∈ Finset.range (d + 1),
      IntegrableOn (fun x => p k n * F (n + k) x) (Set.Ioi (0 : ℝ)) :=
    fun k hk => (hint k hk).const_mul (p k n)
  have hint_sum :
      IntegrableOn (fun x => ∑ k ∈ Finset.range (d + 1), p k n * F (n + k) x) (Set.Ioi (0 : ℝ)) :=
    integrable_finset_sum_fun (Finset.range (d + 1)) hint_mul
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_sum htop
  rw [hzero, sub_zero] at hftc
  calc
    ∑ k ∈ Finset.range (d + 1), p k n * (∫ x in Set.Ioi (0 : ℝ), F (n + k) x)
        = ∑ k ∈ Finset.range (d + 1), ∫ x in Set.Ioi (0 : ℝ), p k n * F (n + k) x := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul]
    _ = ∫ x in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.range (d + 1), p k n * F (n + k) x :=
      (integral_finset_sum_fun (Finset.range (d + 1)) hint_mul).symm
    _ = 0 := hftc

/-- General Almkvist–Zeilberger improper integral recurrence on `(-∞, ∞)`. -/
theorem az_integral_univ_eq_zero {d n : ℕ}
    (p : ℕ → ℕ → ℝ) (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ)
    (hint : ∀ k ∈ Finset.range (d + 1), Integrable (F (n + k)))
    (hderiv : ∀ x : ℝ,
      HasDerivAt G (∑ k ∈ Finset.range (d + 1), p k n * F (n + k) x) x)
    (hbot : Tendsto G atBot (𝓝 0)) (htop : Tendsto G atTop (𝓝 0)) :
    ∑ k ∈ Finset.range (d + 1), p k n * (∫ x : ℝ, F (n + k) x) = 0 := by
  have hint_mul : ∀ k ∈ Finset.range (d + 1),
      Integrable (fun x => p k n * F (n + k) x) :=
    fun k hk => (hint k hk).const_mul (p k n)
  have hint_sum :
      Integrable (fun x => ∑ k ∈ Finset.range (d + 1), p k n * F (n + k) x) :=
    integrable_finset_sum_fun (Finset.range (d + 1)) hint_mul
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv hint_sum hbot htop
  rw [sub_zero] at hftc
  calc
    ∑ k ∈ Finset.range (d + 1), p k n * (∫ x : ℝ, F (n + k) x)
        = ∑ k ∈ Finset.range (d + 1), ∫ x : ℝ, p k n * F (n + k) x := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul]
    _ = ∫ x : ℝ, ∑ k ∈ Finset.range (d + 1), p k n * F (n + k) x :=
      (integral_finset_sum_fun (Finset.range (d + 1)) hint_mul).symm
    _ = 0 := hftc

/-! ### Introduction case study: `∫_{-∞}^∞ x^(2n) / (x^2 + 1)^(n + 1) dx` -/

/-- The integrand `x^(2n) / (x^2 + 1)^(n + 1)` of the introduction case study. -/
noncomputable def introIntegrand (n : ℕ) (x : ℝ) : ℝ :=
  x ^ (2 * n) / (x ^ 2 + 1) ^ (n + 1)

/-- The integral `I(n) = ∫_{-∞}^∞ x^(2n) / (x^2 + 1)^(n + 1) dx`. -/
noncomputable def introIntegral (n : ℕ) : ℝ :=
  ∫ x : ℝ, introIntegrand n x

/-- Almkvist–Zeilberger differential certificate for `introIntegrand`. -/
theorem hasDerivAt_neg_mul_introIntegrand (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => -t * introIntegrand n t)
      ((-2 * (n : ℝ) - 1) * introIntegrand n x +
        (2 * (n : ℝ) + 2) * introIntegrand (n + 1) x) x := by
  have hden : x ^ 2 + 1 ≠ 0 := by positivity
  have hden_pow : (x ^ 2 + 1) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hden
  have hnum : HasDerivAt (fun t : ℝ => (-1 : ℝ) * t ^ (2 * n + 1))
      ((-1 : ℝ) * (((2 * n + 1 : ℕ) : ℝ) * x ^ (2 * n))) x := by
    simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (2 * n + 1) x).const_mul (-1 : ℝ)
  have hbase : HasDerivAt (fun t : ℝ => t ^ 2 + 1) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (1 : ℝ)
  have hdenom : HasDerivAt (fun t : ℝ => (t ^ 2 + 1) ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * (x ^ 2 + 1) ^ n * (2 * x)) x := by
    have h := hbase.pow (n + 1)
    exact h.congr_deriv (by simp)
  have hdiv := hnum.div hdenom hden_pow
  have hfun : (fun t : ℝ => -t * introIntegrand n t) =
      fun t : ℝ => (-1 : ℝ) * t ^ (2 * n + 1) / (t ^ 2 + 1) ^ (n + 1) := by
    funext t
    simp only [introIntegrand]
    ring
  rw [hfun]
  refine hdiv.congr_deriv ?_
  simp only [introIntegrand, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  field_simp [hden]
  ring

/-- `introIntegrand n x` is everywhere nonnegative. -/
theorem introIntegrand_nonneg (n : ℕ) (x : ℝ) : 0 ≤ introIntegrand n x := by
  unfold introIntegrand
  have h1 : 0 ≤ x ^ (2 * n) := by
    rw [pow_mul]
    positivity
  have h2 : 0 ≤ (x ^ 2 + 1) ^ (n + 1) := by positivity
  exact div_nonneg h1 h2

/-- Pointwise domination `introIntegrand n x ≤ (1 + x^2)⁻¹`. -/
theorem introIntegrand_le_inv_one_add_sq (n : ℕ) (x : ℝ) :
    introIntegrand n x ≤ (1 + x ^ 2)⁻¹ := by
  unfold introIntegrand
  have hpos : 0 < x ^ 2 + 1 := by positivity
  have hpow : x ^ (2 * n) ≤ (x ^ 2 + 1) ^ n := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg x) (by linarith) n
  have hne : (x ^ 2 + 1) ^ n ≠ 0 := pow_ne_zero n hpos.ne'
  calc
    x ^ (2 * n) / (x ^ 2 + 1) ^ (n + 1)
        ≤ (x ^ 2 + 1) ^ n / (x ^ 2 + 1) ^ (n + 1) :=
      div_le_div_of_nonneg_right hpow (by positivity)
    _ = (1 + x ^ 2)⁻¹ := by
      rw [pow_succ (x ^ 2 + 1) n, div_mul_eq_div_div, div_self hne, one_div, add_comm]

/-- Integrability of `introIntegrand n` on `ℝ`. -/
theorem integrable_introIntegrand (n : ℕ) : Integrable (introIntegrand n) := by
  have hcont : Continuous (introIntegrand n) := by
    unfold introIntegrand
    refine (continuous_pow (2 * n)).div ?_ fun x => by positivity
    exact ((continuous_pow 2).add continuous_const).pow (n + 1)
  refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (introIntegrand_nonneg n x)]
  exact introIntegrand_le_inv_one_add_sq n x

private lemma norm_neg_mul_introIntegrand_le_inv_abs (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ‖-x * introIntegrand n x‖ ≤ |x|⁻¹ := by
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (introIntegrand_nonneg n x)]
  have h1 : |x| * introIntegrand n x ≤ |x| * (1 + x ^ 2)⁻¹ :=
    mul_le_mul_of_nonneg_left (introIntegrand_le_inv_one_add_sq n x) (abs_nonneg x)
  have hxpos : 0 < |x| := abs_pos.mpr hx
  have h2 : |x| * (1 + x ^ 2)⁻¹ ≤ |x|⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < 1 + x ^ 2)]
    rw [inv_mul_eq_div, le_div_iff₀ hxpos]
    have hsq : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
    linarith
  exact h1.trans h2

/-- The boundary term `-x * introIntegrand n x` vanishes at `+∞`. -/
theorem tendsto_neg_mul_introIntegrand_atTop (n : ℕ) :
    Tendsto (fun x : ℝ => -x * introIntegrand n x) atTop (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ => |x|⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_abs_atTop_atTop
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact norm_neg_mul_introIntegrand_le_inv_abs n hx.ne'

/-- The boundary term `-x * introIntegrand n x` vanishes at `-∞`. -/
theorem tendsto_neg_mul_introIntegrand_atBot (n : ℕ) :
    Tendsto (fun x : ℝ => -x * introIntegrand n x) atBot (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ => |x|⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_abs_atBot_atTop
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  exact norm_neg_mul_introIntegrand_le_inv_abs n hx.ne

/-- The AZ recurrence `(-2n - 1) I(n) + (2n + 2) I(n + 1) = 0`. -/
theorem introIntegral_az_recurrence (n : ℕ) :
    (-2 * (n : ℝ) - 1) * introIntegral n + (2 * (n : ℝ) + 2) * introIntegral (n + 1) = 0 := by
  let p : ℕ → ℕ → ℝ := fun k m => if k = 0 then -2 * (m : ℝ) - 1 else 2 * (m : ℝ) + 2
  have h := az_integral_univ_eq_zero (d := 1) (n := n) p introIntegrand
    (fun t => -t * introIntegrand n t)
    (fun k _ => integrable_introIntegrand (n + k))
    (fun x => by
      simpa [p, Finset.sum_range_succ] using hasDerivAt_neg_mul_introIntegrand n x)
    (tendsto_neg_mul_introIntegrand_atBot n)
    (tendsto_neg_mul_introIntegrand_atTop n)
  simpa [p, introIntegral, Finset.sum_range_succ] using h

/-- First-order recurrence `I(n + 1) = (2n + 1) / (2(n + 1)) * I(n)`. -/
theorem introIntegral_succ (n : ℕ) :
    introIntegral (n + 1) = (2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1)) * introIntegral n := by
  have h := introIntegral_az_recurrence n
  have hne : (2 * ((n : ℝ) + 1)) ≠ 0 := by positivity
  field_simp [hne]
  linarith

/-- Initial value `I(0) = π`. -/
theorem introIntegral_zero : introIntegral 0 = Real.pi := by
  have hfun : introIntegrand 0 = fun x : ℝ => (1 + x ^ 2)⁻¹ := by
    funext x
    simp [introIntegrand, add_comm]
  rw [introIntegral, hfun, integral_univ_inv_one_add_sq]

/-- Closed form `∫_{-∞}^∞ x^(2n) / (x^2 + 1)^(n + 1) dx = π / 4^n * C(2n, n)`. -/
theorem introIntegral_eq (n : ℕ) :
    introIntegral n = Real.pi / 4 ^ n * ((2 * n).choose n : ℝ) := by
  induction n with
  | zero =>
    simp [introIntegral_zero]
  | succ n ih =>
    rw [introIntegral_succ, ih]
    have hcb := Nat.succ_mul_centralBinom_succ n
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hcb
    have hcbR : ((n : ℝ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) := by
      exact_mod_cast hcb
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
    have hratio : ((2 * (n + 1)).choose (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * ((2 * n).choose n : ℝ) := by
      field_simp [hne]
      linarith
    rw [hratio, pow_succ]
    field_simp [hne, h4]
    ring

/-! ### Section 2: Factorials -/

/-- The integrand `e^(-x) x^n` of Section 2. -/
noncomputable def factorialIntegrand (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x) * x ^ n

/-- The integral `I(n) = ∫_0^∞ e^(-x) x^n dx`. -/
noncomputable def factorialIntegral (n : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), factorialIntegrand n x

/-- Almkvist–Zeilberger differential certificate (Equation 1) for `factorialIntegrand`. -/
theorem hasDerivAt_factorialCert (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => -(Real.exp (-t) * t ^ (n + 1)))
      (factorialIntegrand (n + 1) x - ((n : ℝ) + 1) * factorialIntegrand n x) x := by
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (hasDerivAt_neg x).exp
  have hpow : HasDerivAt (fun t : ℝ => t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * x ^ n) x := by
    simpa [Nat.add_sub_cancel] using hasDerivAt_pow (n + 1) x
  have hprod := (hexp.mul hpow).const_mul (-1 : ℝ)
  have hfun : (fun t : ℝ => -(Real.exp (-t) * t ^ (n + 1))) =
      fun t : ℝ => (-1 : ℝ) * (Real.exp (-t) * t ^ (n + 1)) := by
    funext t
    ring
  rw [hfun]
  refine hprod.congr_deriv ?_
  simp only [factorialIntegrand, Nat.cast_add, Nat.cast_one]
  ring

/-- Integrability of `factorialIntegrand n` on `(0, ∞)`. -/
theorem integrableOn_factorialIntegrand (n : ℕ) :
    IntegrableOn (factorialIntegrand n) (Set.Ioi (0 : ℝ)) := by
  have hgam : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (((n : ℝ) + 1) - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent (by positivity)
  refine hgam.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp [factorialIntegrand]

/-- The boundary term `-(e^(-x) x^(n + 1))` vanishes at `+∞`. -/
theorem tendsto_factorialCert_atTop (n : ℕ) :
    Tendsto (fun x : ℝ => -(Real.exp (-x) * x ^ (n + 1))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 1)).neg
  simpa [mul_comm] using h

/-- The AZ recurrence `I(n + 1) - (n + 1) I(n) = 0`. -/
theorem factorialIntegral_az_recurrence (n : ℕ) :
    factorialIntegral (n + 1) - ((n : ℝ) + 1) * factorialIntegral n = 0 := by
  let p : ℕ → ℕ → ℝ := fun k m => if k = 0 then -((m : ℝ) + 1) else 1
  have h := az_integral_Ioi_eq_zero (d := 1) (n := n) p factorialIntegrand
    (fun t => -(Real.exp (-t) * t ^ (n + 1)))
    (fun k _ => integrableOn_factorialIntegrand (n + k))
    (fun x _ => by
      have hd := hasDerivAt_factorialCert n x
      refine hd.congr_deriv ?_
      simp [p, Finset.sum_range_succ]
      ring)
    (by simp)
    (tendsto_factorialCert_atTop n)
  simp only [p, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ite_true,
    one_ne_zero, ite_false, add_zero, one_mul] at h
  change (∫ x in Set.Ioi (0 : ℝ), factorialIntegrand (n + 1) x) -
      ((n : ℝ) + 1) * (∫ x in Set.Ioi (0 : ℝ), factorialIntegrand n x) = 0
  linarith

/-- First-order recurrence `I(n + 1) = (n + 1) I(n)`. -/
theorem factorialIntegral_succ (n : ℕ) :
    factorialIntegral (n + 1) = ((n : ℝ) + 1) * factorialIntegral n := by
  linarith [factorialIntegral_az_recurrence n]

/-- Initial value `I(0) = 1`. -/
theorem factorialIntegral_zero : factorialIntegral 0 = 1 := by
  have hfun : factorialIntegrand 0 = fun x : ℝ => Real.exp (-x) := by
    funext x
    simp [factorialIntegrand]
  rw [factorialIntegral, hfun, integral_exp_neg_Ioi_zero]

/-- Proposition (Section 2): `∫_0^∞ e^(-x) x^n dx = n!`. -/
theorem factorialIntegral_eq_factorial (n : ℕ) :
    factorialIntegral n = (n.factorial : ℝ) := by
  induction n with
  | zero =>
    simp [factorialIntegral_zero]
  | succ n ih =>
    rw [factorialIntegral_succ, ih, Nat.factorial_succ]
    push_cast
    ring

/-! ### Section 3: "A Complicated Integral" -/

/-- The integrand `x^n / (x + 1)^(n + r + 1)` of Section 3. -/
noncomputable def complicatedIntegrand (r n : ℕ) (x : ℝ) : ℝ :=
  x ^ n / (x + 1) ^ (n + r + 1)

/-- The integral `I(n) = ∫_0^∞ x^n / (x + 1)^(n + r + 1) dx`. -/
noncomputable def complicatedIntegral (r n : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), complicatedIntegrand r n x

/-- Almkvist–Zeilberger differential certificate (Equation 2) for `complicatedIntegrand`. -/
theorem hasDerivAt_complicatedCert (r n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun t : ℝ => t * complicatedIntegrand r n t)
      (((n : ℝ) + 1) * complicatedIntegrand r n x -
        ((n : ℝ) + (r : ℝ) + 1) * complicatedIntegrand r (n + 1) x) x := by
  have hden : x + 1 ≠ 0 := by linarith
  have hden_pow : (x + 1) ^ (n + r + 1) ≠ 0 := pow_ne_zero (n + r + 1) hden
  have hnum : HasDerivAt (fun t : ℝ => t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * x ^ n) x := by
    simpa [Nat.add_sub_cancel] using hasDerivAt_pow (n + 1) x
  have hbase : HasDerivAt (fun t : ℝ => t + 1) 1 x := by
    simpa using (hasDerivAt_id x).add_const (1 : ℝ)
  have hdenom : HasDerivAt (fun t : ℝ => (t + 1) ^ (n + r + 1))
      (((n + r + 1 : ℕ) : ℝ) * (x + 1) ^ (n + r)) x := by
    have h := hbase.pow (n + r + 1)
    exact h.congr_deriv (by simp)
  have hdiv := hnum.div hdenom hden_pow
  have hfun : (fun t : ℝ => t * complicatedIntegrand r n t) =
      fun t : ℝ => t ^ (n + 1) / (t + 1) ^ (n + r + 1) := by
    funext t
    simp only [complicatedIntegrand]
    ring
  rw [hfun]
  refine hdiv.congr_deriv ?_
  simp only [complicatedIntegrand, Nat.cast_add, Nat.cast_one]
  have hexp : n + 1 + r + 1 = (n + r + 1) + 1 := by omega
  rw [hexp]
  field_simp [hden]
  ring

/-- `complicatedIntegrand r n x` is nonnegative for `x ≥ 0`. -/
theorem complicatedIntegrand_nonneg (r n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ complicatedIntegrand r n x := by
  unfold complicatedIntegrand
  exact div_nonneg (pow_nonneg hx n) (pow_nonneg (by linarith) (n + r + 1))

/-- Pointwise domination `complicatedIntegrand r n x ≤ (x + 1)^(-r - 1)` for `x ≥ 0`. -/
theorem complicatedIntegrand_le_rpow (r n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    complicatedIntegrand r n x ≤ (x + 1) ^ (-(r : ℝ) - 1) := by
  unfold complicatedIntegrand
  have hpos : 0 < x + 1 := by linarith
  have hpow : x ^ n ≤ (x + 1) ^ n := pow_le_pow_left₀ hx (by linarith) n
  have hne : (x + 1) ^ n ≠ 0 := pow_ne_zero n hpos.ne'
  have hexp : n + r + 1 = n + (r + 1) := by omega
  calc
    x ^ n / (x + 1) ^ (n + r + 1)
        ≤ (x + 1) ^ n / (x + 1) ^ (n + r + 1) :=
      div_le_div_of_nonneg_right hpow (by positivity)
    _ = ((x + 1) ^ (r + 1))⁻¹ := by
      rw [hexp, pow_add, div_mul_eq_div_div, div_self hne, one_div]
    _ = (x + 1) ^ (-(r : ℝ) - 1) := by
      have hcast : (-(r : ℝ) - 1) = -((r + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Real.rpow_neg hpos.le, Real.rpow_natCast]

/-- Integrability of `complicatedIntegrand r n` on `(0, ∞)` for `r > 0`. -/
theorem integrableOn_complicatedIntegrand {r : ℕ} (hr : 0 < r) (n : ℕ) :
    IntegrableOn (complicatedIntegrand r n) (Set.Ioi (0 : ℝ)) := by
  have ha : -(r : ℝ) - 1 < -1 := by
    have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    linarith
  have hdom : IntegrableOn (fun x : ℝ => (x + 1) ^ (-(r : ℝ) - 1)) (Set.Ioi 0) :=
    integrableOn_add_rpow_Ioi_of_lt ha (by norm_num)
  have hcont : ContinuousOn (complicatedIntegrand r n) (Set.Ioi (0 : ℝ)) := by
    unfold complicatedIntegrand
    refine (continuousOn_pow n).div ?_ fun x hx => ?_
    · exact (continuousOn_id.add continuousOn_const).pow (n + r + 1)
    · have hx' : 0 < x := hx
      positivity
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 ≤ x := le_of_lt hx
  rw [Real.norm_of_nonneg (complicatedIntegrand_nonneg r n hx')]
  exact complicatedIntegrand_le_rpow r n hx'

/-- The boundary term `x * complicatedIntegrand r n x` vanishes at `+∞` for `r > 0`. -/
theorem tendsto_complicatedCert_atTop {r : ℕ} (hr : 0 < r) (n : ℕ) :
    Tendsto (fun x : ℝ => x * complicatedIntegrand r n x) atTop (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ => (x + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact mul_nonneg hx (complicatedIntegrand_nonneg r n hx)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    unfold complicatedIntegrand
    have hpos : 0 < x + 1 := by linarith
    have h1le : 1 ≤ x + 1 := by linarith
    have hpow : x ^ (n + 1) ≤ (x + 1) ^ (n + 1) := pow_le_pow_left₀ hx (by linarith) (n + 1)
    have hpowr : x + 1 ≤ (x + 1) ^ r := by
      simpa using pow_le_pow_right₀ h1le hr
    have hmul : x * (x ^ n / (x + 1) ^ (n + r + 1)) =
        x ^ (n + 1) / ((x + 1) ^ (n + 1) * (x + 1) ^ r) := by
      have hexp : n + r + 1 = (n + 1) + r := by omega
      rw [hexp, pow_add, pow_succ']
      ring
    rw [hmul]
    have hne : (x + 1) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hpos.ne'
    calc
      x ^ (n + 1) / ((x + 1) ^ (n + 1) * (x + 1) ^ r)
          ≤ (x + 1) ^ (n + 1) / ((x + 1) ^ (n + 1) * (x + 1) ^ r) :=
        div_le_div_of_nonneg_right hpow (by positivity)
      _ = ((x + 1) ^ r)⁻¹ := by
        rw [div_mul_eq_div_div, div_self hne, one_div]
      _ ≤ (x + 1)⁻¹ := inv_anti₀ hpos hpowr

/-- The AZ recurrence `(n + 1) I(n) - (n + r + 1) I(n + 1) = 0` for `r > 0`. -/
theorem complicatedIntegral_az_recurrence {r : ℕ} (hr : 0 < r) (n : ℕ) :
    ((n : ℝ) + 1) * complicatedIntegral r n -
      ((n : ℝ) + (r : ℝ) + 1) * complicatedIntegral r (n + 1) = 0 := by
  let p : ℕ → ℕ → ℝ := fun k m => if k = 0 then (m : ℝ) + 1 else -((m : ℝ) + (r : ℝ) + 1)
  have h := az_integral_Ioi_eq_zero (d := 1) (n := n) p (complicatedIntegrand r)
    (fun t => t * complicatedIntegrand r n t)
    (fun k _ => integrableOn_complicatedIntegrand hr (n + k))
    (fun x hx => by
      have hd := hasDerivAt_complicatedCert r n hx
      refine hd.congr_deriv ?_
      simp [p, Finset.sum_range_succ]
      ring)
    (by simp)
    (tendsto_complicatedCert_atTop hr n)
  simp only [p, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ite_true,
    one_ne_zero, ite_false, add_zero] at h
  change ((n : ℝ) + 1) * (∫ x in Set.Ioi (0 : ℝ), complicatedIntegrand r n x) -
      ((n : ℝ) + (r : ℝ) + 1) * (∫ x in Set.Ioi (0 : ℝ), complicatedIntegrand r (n + 1) x) = 0
  linarith

/-- First-order recurrence `I(n + 1) = (n + 1) / (n + r + 1) * I(n)` for `r > 0`. -/
theorem complicatedIntegral_succ {r : ℕ} (hr : 0 < r) (n : ℕ) :
    complicatedIntegral r (n + 1) =
      ((n : ℝ) + 1) / ((n : ℝ) + (r : ℝ) + 1) * complicatedIntegral r n := by
  have h := complicatedIntegral_az_recurrence hr n
  have hne : (n : ℝ) + (r : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]
  linarith

/-- Initial value `I(0) = 1 / r` for `r > 0`. -/
theorem complicatedIntegral_zero {r : ℕ} (hr : 0 < r) :
    complicatedIntegral r 0 = (r : ℝ)⁻¹ := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -((r : ℝ) * (t + 1) ^ r)⁻¹) (complicatedIntegrand r 0 x) x := by
    intro x hx
    have hx1 : 0 < x + 1 := by linarith [Set.mem_Ici.mp hx]
    have hbase : HasDerivAt (fun t : ℝ => t + 1) 1 x := by
      simpa using (hasDerivAt_id x).add_const (1 : ℝ)
    have hpow : HasDerivAt (fun t : ℝ => (t + 1) ^ r) ((r : ℝ) * (x + 1) ^ (r - 1)) x := by
      have h := hbase.pow r
      exact h.congr_deriv (by simp)
    have hmul := hpow.const_mul (r : ℝ)
    have hne : (r : ℝ) * (x + 1) ^ r ≠ 0 := by positivity
    have hinv := (hmul.inv hne).const_mul (-1 : ℝ)
    have hfun : (fun t : ℝ => -((r : ℝ) * (t + 1) ^ r)⁻¹) =
        fun t : ℝ => (-1 : ℝ) * ((r : ℝ) * (t + 1) ^ r)⁻¹ := by
      funext t
      ring
    rw [hfun]
    refine hinv.congr_deriv ?_
    simp only [complicatedIntegrand, zero_add, pow_zero]
    have hpow_r : (x + 1) ^ r = (x + 1) ^ (r - 1) * (x + 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
    have hpow_r1 : (x + 1) ^ (r + 1) = (x + 1) ^ (r - 1) * (x + 1) ^ 2 := by
      rw [pow_succ, hpow_r]
      ring
    rw [hpow_r, hpow_r1]
    field_simp [hrpos.ne', hx1.ne']
  have htop : Tendsto (fun t : ℝ => -((r : ℝ) * (t + 1) ^ r)⁻¹) atTop (𝓝 0) := by
    have hpow_top : Tendsto (fun t : ℝ => (t + 1) ^ r) atTop atTop :=
      (tendsto_pow_atTop hr.ne').comp (tendsto_id.atTop_add tendsto_const_nhds)
    have hmul_top : Tendsto (fun t : ℝ => (r : ℝ) * (t + 1) ^ r) atTop atTop :=
      Tendsto.const_mul_atTop hrpos hpow_top
    simpa using (tendsto_inv_atTop_zero.comp hmul_top).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_complicatedIntegrand hr 0) htop
  rw [complicatedIntegral, hftc]
  simp

private lemma succ_mul_choose_add (r n : ℕ) :
    (n + 1) * (r + n + 1).choose (n + 1) = (r + n + 1) * (r + n).choose n := by
  have h := Nat.add_one_mul_choose_eq (r + n) n
  linarith

/-- Proposition (Section 3): `∫_0^∞ x^n / (x + 1)^(n + r + 1) dx = (r * C(r + n, n))⁻¹`. -/
theorem complicatedIntegral_eq {r : ℕ} (hr : 0 < r) (n : ℕ) :
    complicatedIntegral r n = ((r : ℝ) * ((r + n).choose n : ℝ))⁻¹ := by
  induction n with
  | zero =>
    simp [complicatedIntegral_zero hr]
  | succ n ih =>
    rw [complicatedIntegral_succ hr, ih]
    have hbin : ((n : ℝ) + 1) * ((r + n + 1).choose (n + 1) : ℝ) =
        ((r : ℝ) + (n : ℝ) + 1) * ((r + n).choose n : ℝ) := by
      exact_mod_cast succ_mul_choose_add r n
    have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    have hpos : (0 : ℝ) < ((r + n).choose n : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left n r))
    have hpos' : (0 : ℝ) < ((r + (n + 1)).choose (n + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left (n + 1) r))
    have hden : (n : ℝ) + (r : ℝ) + 1 ≠ 0 := by positivity
    have hadd : r + (n + 1) = r + n + 1 := by omega
    rw [hadd] at hpos' ⊢
    field_simp [hrne, hpos.ne', hpos'.ne', hden]
    linarith

end Papers.arxiv_2102_10170
