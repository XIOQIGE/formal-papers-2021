module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dmitry V. Dolgy, Dae san Kim,
   Hye Kyung Kim, Seong Ho Park, "A note on degenerate generalized Laguerre polynomials and Lah
   numbers", arXiv:2107.02571, https://arxiv.org/abs/2107.02571. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.WellKnown

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Degenerate Generalized Laguerre Polynomials

This module defines the degenerate generalized Laguerre polynomials $L_{n,\lambda}^{(\alpha)}(X)$
in `K[X]` over any characteristic-zero field `K`, establishes their algebraic and degree API and
classical specialization to `Polynomial.genLaguerre` and `PaperLib.Polynomial.laguerre` at
$\lambda = 0$,
proves both the formal power-series generating identity in `(K[X])⟦X⟧` and the convergent
real-analytic generating series for $|t| < 1$ and $|\lambda x t| < 1 - |t|$, derives the Gamma
function representations for general $\alpha \notin \mathbb{Z}_{\le -1}$ and for $\alpha = -1$,
and provides a concrete non-vacuity witness with $\lambda \neq 0$ and $\alpha \notin \mathbb{Z}$.

## Main declarations

* `degGenLaguerre`, `degGenLaguerre_def`, `coeff_degGenLaguerre`, `degGenLaguerre_zero`,
  `degGenLaguerre_one`, `eval_zero_degGenLaguerre`, `degree_degGenLaguerre_le`,
  `natDegree_degGenLaguerre_le`, `degree_degGenLaguerre`, `natDegree_degGenLaguerre`,
  `leadingCoeff_degGenLaguerre`, `degGenLaguerre_ne_zero`, `map_degGenLaguerre`: definition,
  closed-form coefficients, low-degree evaluations, degree bounds and exact degree under
  $(1)_{n,\lambda} \neq 0$, and functoriality.
* `degGenLaguerre_zero_left`, `degGenLaguerre_zero_zero_eq_laguerre`: bridges at $\lambda = 0$
  to `Polynomial.genLaguerre` and `PaperLib.Polynomial.laguerre`.
* `degGenLaguerreGenSeries`, `degGenLaguerreGenSeries_def`, `degGenLaguerreGenSeries_neg_one`,
  `coeff_degGenLaguerreGenSeries`: formal generating series
  $(1 - t)^{-(\alpha + 1)} e_\lambda(-X t / (1 - t))$ in `(K[X])⟦X⟧`.
* `hasSum_degGenLaguerre_mul_pow`, `tsum_degGenLaguerre_mul_pow`: real-analytic generating function
  on $|t| < 1$ with $|\lambda x t| < 1 - |t|$.
* `eval_degGenLaguerre_eq_gamma`, `eval_degGenLaguerre_neg_one_eq_sum_Icc`,
  `eval_degGenLaguerre_neg_one_eq_gamma`: Gamma-function and integer-index expansions.
* `exists_degGenLaguerre_witness`: non-vacuity witness with $\lambda \neq 0$ and
  $\alpha \notin \mathbb{Z}$.

## Source correspondence

* `main.tex` (arXiv:2107.02571, Sections 1--2, lines 83--250):
  - Equations (8)--(9), (13) & Theorem 1: `degGenLaguerre`, `degGenLaguerreGenSeries`,
    `degGenLaguerreGenSeries_neg_one`, `coeff_degGenLaguerreGenSeries`,
    `hasSum_degGenLaguerre_mul_pow`, `tsum_degGenLaguerre_mul_pow`.
  - Equations (17)--(18): `eval_degGenLaguerre_eq_gamma` (with sharp non-pole condition
    `∀ k : ℕ, α + 1 ≠ -(k : ℝ)`), `eval_degGenLaguerre_neg_one_eq_gamma` (with `1 ≤ n`).
-/

@[expose] public section

namespace Papers.arxiv_2107_02571

open Finset Polynomial
open scoped Nat Topology PowerSeries

/-! ### Section 1: Definition, Algebraic API, and Classical Bridges -/

section Algebraic

variable (K : Type*) [Field K] [CharZero K]

/-- The `n`-th degenerate generalized Laguerre polynomial $L_{n,\lambda}^{(\alpha)}(X) \in K[X]$
over a characteristic-zero field `K`. -/
noncomputable def degGenLaguerre (lam α : K) (n : ℕ) : K[X] :=
  ∑ m ∈ range (n + 1),
    C (Ring.choose (α + n) (n - m) * (-1 : K) ^ m * degenerateDescFactorial lam 1 m / (m ! : K)) *
      X ^ m

/-- Definitional expansion of `degGenLaguerre`. -/
theorem degGenLaguerre_def (lam α : K) (n : ℕ) :
    degGenLaguerre K lam α n =
      ∑ m ∈ range (n + 1),
        C (Ring.choose (α + n) (n - m) * (-1 : K) ^ m * degenerateDescFactorial lam 1 m /
            (m ! : K)) *
          X ^ m :=
  rfl

/-- Closed-form `m`-th coefficient of `degGenLaguerre K lam α n`. -/
@[simp, grind =]
theorem coeff_degGenLaguerre (lam α : K) (n m : ℕ) :
    (degGenLaguerre K lam α n).coeff m =
      if m ≤ n then
        Ring.choose (α + n) (n - m) * (-1 : K) ^ m * degenerateDescFactorial lam 1 m / (m ! : K)
      else 0 := by
  rw [degGenLaguerre_def, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hm : m ≤ n
  · rw [ite_eq_left hm, sum_eq_single m]
    · simp
    · intro j _ hjm
      simp [hjm.symm]
    · intro hnot
      exact absurd (mem_range.mpr (Nat.lt_succ_of_le hm)) hnot
  · rw [ite_eq_right hm]
    refine sum_eq_zero fun j hj ↦ ?_
    have hjm : m ≠ j := by
      have := mem_range.mp hj
      omega
    simp [hjm]

/-- The degree-`0` degenerate generalized Laguerre polynomial is `1`. -/
@[simp, grind =]
theorem degGenLaguerre_zero (lam α : K) : degGenLaguerre K lam α 0 = 1 := by
  rw [degGenLaguerre_def, range_one, sum_singleton]
  simp

/-- The degree-`1` degenerate generalized Laguerre polynomial is `C (α + 1) - X`. -/
theorem degGenLaguerre_one (lam α : K) : degGenLaguerre K lam α 1 = C (α + 1) - X := by
  rw [degGenLaguerre_def, sum_range_succ, sum_range_one]
  simp only [Nat.cast_one, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one,
    degenerateDescFactorial_zero, degenerateDescFactorial_one, Nat.factorial_zero,
    Nat.factorial_one, div_one, Ring.choose_one_right, Ring.choose_zero_right]
  rw [C_add, C_mul, C_neg, C_1]
  ring

/-- Constant-term evaluation `L_{n,\lambda}^{(\alpha)}(0) = Ring.choose (α + n) n`. -/
@[simp]
theorem eval_zero_degGenLaguerre (lam α : K) (n : ℕ) :
    (degGenLaguerre K lam α n).eval 0 = Ring.choose (α + n) n := by
  rw [← coeff_zero_eq_eval_zero, coeff_degGenLaguerre]
  simp

/-- Upper degree bound `(degGenLaguerre K lam α n).degree ≤ n`. -/
theorem degree_degGenLaguerre_le (lam α : K) (n : ℕ) :
    (degGenLaguerre K lam α n).degree ≤ n := by
  rw [degree_le_iff_coeff_zero]
  intro k hk
  norm_cast at hk
  rw [coeff_degGenLaguerre, ite_eq_right (not_le.mpr hk)]

/-- Upper natural-degree bound `(degGenLaguerre K lam α n).natDegree ≤ n`. -/
theorem natDegree_degGenLaguerre_le (lam α : K) (n : ℕ) :
    (degGenLaguerre K lam α n).natDegree ≤ n :=
  natDegree_le_of_degree_le (degree_degGenLaguerre_le K lam α n)

/-- Exact degree `(degGenLaguerre K lam α n).degree = n` when `(1)_{n,\lambda} ≠ 0`. -/
@[simp]
theorem degree_degGenLaguerre (lam α : K) (n : ℕ) (h : degenerateDescFactorial lam 1 n ≠ 0) :
    (degGenLaguerre K lam α n).degree = n := by
  refine le_antisymm (degree_degGenLaguerre_le K lam α n) (le_degree_of_ne_zero ?_)
  rw [coeff_degGenLaguerre, ite_eq_left le_rfl, Nat.sub_self, Ring.choose_zero_right, one_mul]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) h)
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

/-- Exact natural degree `(degGenLaguerre K lam α n).natDegree = n` when `(1)_{n,\lambda} ≠ 0`. -/
@[simp]
theorem natDegree_degGenLaguerre (lam α : K) (n : ℕ) (h : degenerateDescFactorial lam 1 n ≠ 0) :
    (degGenLaguerre K lam α n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_degGenLaguerre K lam α n h)

/-- Leading coefficient of `degGenLaguerre K lam α n` when `(1)_{n,\lambda} ≠ 0`. -/
@[simp]
theorem leadingCoeff_degGenLaguerre (lam α : K) (n : ℕ)
    (h : degenerateDescFactorial lam 1 n ≠ 0) :
    (degGenLaguerre K lam α n).leadingCoeff =
      (-1 : K) ^ n * degenerateDescFactorial lam 1 n / (n ! : K) := by
  rw [leadingCoeff, natDegree_degGenLaguerre K lam α n h, coeff_degGenLaguerre, ite_eq_left le_rfl,
    Nat.sub_self, Ring.choose_zero_right, one_mul]

/-- `degGenLaguerre K lam α n` is nonzero whenever `(1)_{n,\lambda} ≠ 0`. -/
theorem degGenLaguerre_ne_zero (lam α : K) (n : ℕ) (h : degenerateDescFactorial lam 1 n ≠ 0) :
    degGenLaguerre K lam α n ≠ 0 :=
  (degGenLaguerre K lam α n).degree_ne_bot.mp (by simp [degree_degGenLaguerre K lam α n h])

/-- Specialization at `lam = 0` recovers `Polynomial.genLaguerre K α n`. -/
theorem degGenLaguerre_zero_left (α : K) (n : ℕ) :
    degGenLaguerre K 0 α n = Polynomial.genLaguerre K α n := by
  ext m
  rw [coeff_degGenLaguerre, Polynomial.coeff_genLaguerre]
  by_cases hm : m ≤ n
  · rw [ite_eq_left hm, ite_eq_left hm, degenerateDescFactorial_zero_left, one_pow, mul_one,
      mul_comm (Ring.choose (α + n) (n - m))]
  · rw [ite_eq_right hm, ite_eq_right hm]

end Algebraic

/-- Functoriality of `degGenLaguerre` under ring homomorphisms between characteristic-zero
fields. -/
@[simp]
theorem map_degGenLaguerre {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) (lam α : K) (n : ℕ) :
    (degGenLaguerre K lam α n).map f = degGenLaguerre L (f lam) (f α) n := by
  ext m
  rw [Polynomial.coeff_map, coeff_degGenLaguerre, coeff_degGenLaguerre]
  by_cases hm : m ≤ n
  · rw [ite_eq_left hm, ite_eq_left hm, map_div₀, map_mul, map_mul, Ring.map_choose, map_add,
      map_natCast, map_pow, map_neg, map_one, RingHom.map_degenerateDescFactorial, map_one,
      map_natCast]
  · rw [ite_eq_right hm, ite_eq_right hm, map_zero]

/-- Specialization at `lam = 0` and `α = 0` over `ℚ` recovers `PaperLib.Polynomial.laguerre n`. -/
theorem degGenLaguerre_zero_zero_eq_laguerre (n : ℕ) :
    degGenLaguerre ℚ 0 0 n = PaperLib.Polynomial.laguerre n := by
  rw [degGenLaguerre_zero_left, Polynomial.genLaguerre_zero_param]
  change (PaperLib.Polynomial.laguerre n).map (RingHom.id ℚ) = PaperLib.Polynomial.laguerre n
  rw [Polynomial.map_id]

/-! ### Section 2: Formal Generating Series -/

section FormalGeneratingSeries

variable (K : Type*) [Field K] [CharZero K]

/-- Formal generating power series
$(1 - t)^{-(\alpha + 1)} e_\lambda\!\left(-X \frac{t}{1 - t}\right) \in
(K[X])\llbracket X \rrbracket$
for the degenerate generalized Laguerre polynomials. -/
noncomputable def degGenLaguerreGenSeries (lam α : K) : (K[X])⟦X⟧ :=
  ((PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (-(α + 1)))).map Polynomial.C) *
    (PowerSeries.degExp (Polynomial.C lam) (1 : K[X])).subst
      (-PowerSeries.C Polynomial.X * (PowerSeries.X * (PowerSeries.invOneSubPow (K[X]) 1).val))

/-- Definitional expansion of `degGenLaguerreGenSeries`. -/
theorem degGenLaguerreGenSeries_def (lam α : K) :
    degGenLaguerreGenSeries K lam α =
      ((PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (-(α + 1)))).map Polynomial.C) *
        (PowerSeries.degExp (Polynomial.C lam) (1 : K[X])).subst
          (-PowerSeries.C Polynomial.X *
            (PowerSeries.X * (PowerSeries.invOneSubPow (K[X]) 1).val)) :=
  rfl

/-- At `α = -1`, the prefactor `(1 - t)^{-(\alpha + 1)}` collapses to `1`, leaving the generating
series `e_\lambda(-X t / (1 - t))`. -/
theorem degGenLaguerreGenSeries_neg_one (lam : K) :
    degGenLaguerreGenSeries K lam (-1) =
      (PowerSeries.degExp (Polynomial.C lam) (1 : K[X])).subst
        (-PowerSeries.C Polynomial.X *
          (PowerSeries.X * (PowerSeries.invOneSubPow (K[X]) 1).val)) := by
  have hbin : PowerSeries.binomialSeries K (-((-1 : K) + 1)) = 1 := by
    rw [neg_add_cancel, neg_zero]
    ext k
    cases k with
    | zero => simp
    | succ k => simp
  rw [degGenLaguerreGenSeries_def, hbin]
  simp

private lemma coeff_rescale_neg_binomialSeries {R : Type*} [CommRing R] [BinomialRing R]
    (r : R) (l : ℕ) :
    PowerSeries.coeff l (PowerSeries.rescale (-1 : R) (PowerSeries.binomialSeries R (-r))) =
      Ring.choose (r + l - 1) l := by
  rw [PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one,
    Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast, ← mul_assoc,
    ← mul_pow]
  norm_num

private lemma invOneSubPow_val_pow {S : Type*} [CommRing S] (m : ℕ) :
    (PowerSeries.invOneSubPow S 1).val ^ m = (PowerSeries.invOneSubPow S m).val := by
  induction m with
  | zero => simp [PowerSeries.invOneSubPow_zero]
  | succ m ih => rw [pow_succ, ih, ← Units.val_mul, ← PowerSeries.invOneSubPow_add]

omit [CharZero K] in
private lemma map_C_invOneSubPow_val (m : ℕ) :
    ((PowerSeries.invOneSubPow K m).val).map (Polynomial.C : K →+* K[X]) =
      (PowerSeries.invOneSubPow (K[X]) m).val := by
  cases m with
  | zero => simp [PowerSeries.invOneSubPow_zero]
  | succ m =>
    ext k
    simp [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]

private lemma invOneSubPow_val_eq_rescale_binomialSeries (m : ℕ) :
    (PowerSeries.invOneSubPow K m).val =
      PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (-(m : K))) := by
  have h1 : PowerSeries.rescale (-1 : K) (PowerSeries.invOneSubPow K m).val =
      PowerSeries.binomialSeries K (-(m : K)) := by
    rw [PowerSeries.rescale_neg_one_invOneSubPow]
    ext l
    simp only [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, zsmul_eq_mul]
    have hm := Ring.map_choose (Int.castRingHom K) (-m : ℤ) l
    rw [map_neg, map_natCast, eq_intCast] at hm
    exact hm
  have h2 := congrArg (PowerSeries.rescale (-1 : K)) h1
  have hinv : PowerSeries.rescale (-1 : K)
      (PowerSeries.rescale (-1 : K) (PowerSeries.invOneSubPow K m).val) =
      (PowerSeries.invOneSubPow K m).val := by
    ext l
    simp only [PowerSeries.coeff_rescale, ← mul_assoc, ← mul_pow]
    norm_num
  rwa [hinv] at h2

private lemma mul_invOneSubPow_val (α : K) (m : ℕ) :
    ((PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (-(α + 1)))).map Polynomial.C) *
        (PowerSeries.invOneSubPow (K[X]) m).val =
      (PowerSeries.rescale (-1 : K)
        (PowerSeries.binomialSeries K (-(α + (m : K) + 1)))).map Polynomial.C := by
  rw [← map_C_invOneSubPow_val K m, invOneSubPow_val_eq_rescale_binomialSeries K m, ← map_mul,
    ← map_mul, ← PowerSeries.binomialSeries_add]
  congr 3
  ring

private lemma coeff_X_pow_mul_of_lt {S : Type*} [CommRing S] {k m : ℕ} (hkm : k < m)
    (w : S⟦X⟧) : PowerSeries.coeff k (PowerSeries.X ^ m * w) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine sum_eq_zero fun p hp ↦ ?_
  have hp1 : p.1 ≤ k := (mem_antidiagonal.mp hp) ▸ Nat.le_add_right p.1 p.2
  have hne : p.1 ≠ m := by omega
  simp [hne]

/-- Coefficient extraction for the formal generating series:
`PowerSeries.coeff n (degGenLaguerreGenSeries K lam α) = degGenLaguerre K lam α n`. -/
theorem coeff_degGenLaguerreGenSeries (lam α : K) (n : ℕ) :
    PowerSeries.coeff n (degGenLaguerreGenSeries K lam α) = degGenLaguerre K lam α n := by
  let F : (K[X])⟦X⟧ :=
    (PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (-(α + 1)))).map Polynomial.C
  let v : (K[X])⟦X⟧ := -PowerSeries.C Polynomial.X * (PowerSeries.invOneSubPow (K[X]) 1).val
  let u : (K[X])⟦X⟧ := -PowerSeries.C Polynomial.X *
    (PowerSeries.X * (PowerSeries.invOneSubPow (K[X]) 1).val)
  let f : (K[X])⟦X⟧ := PowerSeries.degExp (Polynomial.C lam) (1 : K[X])
  have hu_const : PowerSeries.constantCoeff u = 0 := by
    simp [u]
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu_const
  have hu_eq : u = PowerSeries.X * v := by
    dsimp [u, v]
    ring
  let G_n : (K[X])⟦X⟧ := ∑ m ∈ range (n + 1), PowerSeries.C (PowerSeries.coeff m f) * u ^ m
  have hG_agree : ∀ k ≤ n, PowerSeries.coeff k (f.subst u) = PowerSeries.coeff k G_n := by
    intro k hk
    rw [PowerSeries.coeff_subst' hu, show G_n = ∑ m ∈ range (n + 1),
      PowerSeries.C (PowerSeries.coeff m f) * u ^ m from rfl, map_sum]
    simp_rw [PowerSeries.coeff_C_mul]
    rw [← finsum_eq_sum_of_support_subset]
    · refine finsum_congr fun m ↦ ?_
      simp [smul_eq_mul]
    · intro m hm
      rw [mem_coe, mem_range]
      by_contra hlt
      have hkm : k < m := by omega
      have hpow : u ^ m = PowerSeries.X ^ m * v ^ m := by
        rw [hu_eq, mul_pow]
      have hzero : PowerSeries.coeff k (u ^ m) = 0 := by
        rw [hpow]
        exact coeff_X_pow_mul_of_lt hkm (v ^ m)
      rw [Function.mem_support] at hm
      simp [hzero] at hm
  have hmul_agree : PowerSeries.coeff n (F * f.subst u) = PowerSeries.coeff n (F * G_n) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun p hp ↦ ?_
    have hp2 : p.2 ≤ n := (mem_antidiagonal.mp hp) ▸ Nat.le_add_left p.2 p.1
    rw [hG_agree p.2 hp2]
  change PowerSeries.coeff n (F * f.subst u) = degGenLaguerre K lam α n
  rw [hmul_agree]
  have hFG : F * G_n =
      ∑ m ∈ range (n + 1), PowerSeries.C (PowerSeries.coeff m f) * (F * u ^ m) := by
    dsimp only [G_n]
    rw [mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hFG, map_sum, degGenLaguerre_def]
  refine sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hu_pow : u ^ m =
      PowerSeries.C ((-Polynomial.X : K[X]) ^ m) *
        (PowerSeries.X ^ m * (PowerSeries.invOneSubPow (K[X]) m).val) := by
    have h1 : u = PowerSeries.C (-Polynomial.X : K[X]) *
        (PowerSeries.X * (PowerSeries.invOneSubPow (K[X]) 1).val) := by
      simp [u]
    rw [h1, mul_pow, ← map_pow, mul_pow, invOneSubPow_val_pow]
  have hFu : F * u ^ m =
      PowerSeries.C ((-Polynomial.X : K[X]) ^ m) *
        (PowerSeries.X ^ m * (F * (PowerSeries.invOneSubPow (K[X]) m).val)) := by
    rw [hu_pow]
    ring
  rw [PowerSeries.coeff_C_mul, hFu, PowerSeries.coeff_C_mul]
  have hcoeff_X : PowerSeries.coeff n
      (PowerSeries.X ^ m * (F * (PowerSeries.invOneSubPow (K[X]) m).val)) =
      PowerSeries.coeff (n - m) (F * (PowerSeries.invOneSubPow (K[X]) m).val) := by
    rw [← Nat.add_sub_cancel' hmn]
    simp [PowerSeries.coeff_X_pow_mul']
  rw [hcoeff_X]
  dsimp only [F]
  rw [mul_invOneSubPow_val K α m, PowerSeries.coeff_map, coeff_rescale_neg_binomialSeries]
  have hchoose : α + (m : K) + 1 + ((n - m : ℕ) : K) - 1 = α + (n : K) := by
    have hcast : (m : K) + ((n - m : ℕ) : K) = (n : K) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' hmn]
    linear_combination hcast
  rw [hchoose]
  have hf_coeff : PowerSeries.coeff m f =
      Polynomial.C (degenerateDescFactorial lam 1 m / (m ! : K)) := by
    dsimp only [f]
    rw [PowerSeries.coeff_degExp, Algebra.smul_def]
    have hdeg : degenerateDescFactorial (Polynomial.C lam) (1 : K[X]) m =
        Polynomial.C (degenerateDescFactorial lam 1 m) := by
      rw [← (Polynomial.C : K →+* K[X]).map_one,
        ← RingHom.map_degenerateDescFactorial (Polynomial.C : K →+* K[X])]
    have halg : algebraMap ℚ (K[X]) (m ! : ℚ)⁻¹ = Polynomial.C ((m ! : K)⁻¹) := by
      have hrat : (algebraMap ℚ (K[X])) (m ! : ℚ)⁻¹ =
          Polynomial.C (algebraMap ℚ K (m ! : ℚ)⁻¹) := by
        change ((Polynomial.C : K →+* K[X]).comp (algebraMap ℚ K)) (m ! : ℚ)⁻¹ = _
        rfl
      rw [hrat, RingHom.map_rat_algebraMap]
      simp
    rw [hdeg, halg, ← map_mul, div_eq_mul_inv, mul_comm]
  have hnegX : (-Polynomial.X : K[X]) ^ m = Polynomial.C ((-1 : K) ^ m) * Polynomial.X ^ m := by
    rw [neg_eq_neg_one_mul, mul_pow, ← C_1, ← C_neg, ← C_pow]
  rw [hf_coeff, hnegX, div_eq_mul_inv, div_eq_mul_inv]
  simp only [C_mul]
  ring

end FormalGeneratingSeries

/-! ### Section 3: Real-Analytic Generating Function -/

section Analytic

private lemma descPochhammer_eval_eq_prod {R : Type*} [CommRing R] (r : R) (l : ℕ) :
    (descPochhammer R l).eval r = ∏ j ∈ range l, (r - (j : R)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, ih, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_natCast, Finset.prod_range_succ]

private lemma descPochhammer_smeval_eq_eval_real (r : ℝ) (l : ℕ) :
    (descPochhammer ℤ l).smeval r = (descPochhammer ℝ l).eval r := by
  induction l with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast]
    simp

private lemma abs_choose_add_le (α : ℝ) (m l : ℕ) :
    |Ring.choose (α + m + l) l| ≤ (Nat.choose (Nat.ceil |α| + m + l) l : ℝ) := by
  set M : ℕ := Nat.ceil |α|
  have hM : |α| ≤ (M : ℝ) := Nat.le_ceil |α|
  have hl_pos : (0 : ℝ) < (l ! : ℝ) := Nat.cast_pos.mpr l.factorial_pos
  have hL : |(l ! : ℝ) * Ring.choose (α + m + l) l| = (l ! : ℝ) * |Ring.choose (α + m + l) l| := by
    rw [abs_mul, abs_of_pos hl_pos]
  have hR : (l ! : ℝ) * (Nat.choose (M + m + l) l : ℝ) =
      ∏ j ∈ range l, (((M + m + l : ℕ) : ℝ) - (j : ℝ)) := by
    have hch : Ring.choose (((M + m + l : ℕ) : ℝ)) l = (Nat.choose (M + m + l) l : ℝ) :=
      Ring.choose_natCast (M + m + l) l
    rw [← hch, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
      descPochhammer_smeval_eq_eval_real, descPochhammer_eval_eq_prod]
  have hprod_lhs : (l ! : ℝ) * Ring.choose (α + m + l) l =
      ∏ j ∈ range l, (α + (m : ℝ) + (l : ℝ) - (j : ℝ)) := by
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
      descPochhammer_smeval_eq_eval_real, descPochhammer_eval_eq_prod]
  have hbound : |∏ j ∈ range l, (α + (m : ℝ) + (l : ℝ) - (j : ℝ))| ≤
      ∏ j ∈ range l, (((M + m + l : ℕ) : ℝ) - (j : ℝ)) := by
    rw [Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦ ?_
    have hjl : j < l := Finset.mem_range.mp hj
    have hj_le : j ≤ m + l := by omega
    have h1 : α + (m : ℝ) + (l : ℝ) - (j : ℝ) = α + ((m + l - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub hj_le, Nat.cast_add]
      ring
    have h2 : (((M + m + l : ℕ) : ℝ) - (j : ℝ)) = (M : ℝ) + ((m + l - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub hj_le]
      push_cast
      ring
    rw [h1, h2]
    have hnn : 0 ≤ ((m + l - j : ℕ) : ℝ) := Nat.cast_nonneg (m + l - j)
    calc
      |α + ((m + l - j : ℕ) : ℝ)| ≤ |α| + |((m + l - j : ℕ) : ℝ)| := abs_add_le _ _
      _ = |α| + ((m + l - j : ℕ) : ℝ) := by rw [abs_of_nonneg hnn]
      _ ≤ (M : ℝ) + ((m + l - j : ℕ) : ℝ) := add_le_add_left hM _
  rw [← hprod_lhs, hL, ← hR] at hbound
  exact le_of_mul_le_mul_left hbound hl_pos

private lemma abs_degenerateDescFactorial_le (lam : ℝ) (m : ℕ) :
    |degenerateDescFactorial lam 1 m| ≤ degenerateDescFactorial (-|lam|) 1 m := by
  rw [degenerateDescFactorial_def, degenerateDescFactorial_def, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ ?_
  calc
    |1 - (k : ℝ) * lam| ≤ |(1 : ℝ)| + |(k : ℝ) * lam| := abs_sub _ _
    _ = 1 - (k : ℝ) * (-|lam|) := by
      rw [abs_one, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      ring

private lemma degenerateDescFactorial_neg_abs_nonneg (lam : ℝ) (m : ℕ) :
    0 ≤ degenerateDescFactorial (-|lam|) 1 m := by
  rw [degenerateDescFactorial_def]
  refine Finset.prod_nonneg fun k _ ↦ ?_
  have h1 : 0 ≤ (k : ℝ) * |lam| := mul_nonneg (Nat.cast_nonneg k) (abs_nonneg lam)
  linarith

private lemma choose_neg_sub_add_one (r t : ℝ) (l : ℕ) :
    Ring.choose (-(r + 1)) l * (-t) ^ l = Ring.choose (r + l) l * t ^ l := by
  rw [Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast, neg_pow t l]
  have hsq : (-1 : ℝ) ^ l * (-1 : ℝ) ^ l = 1 := by
    rw [← mul_pow]
    norm_num
  have hr : r + 1 + (l : ℝ) - 1 = r + (l : ℝ) := by ring
  rw [hr]
  linear_combination (Ring.choose (r + (l : ℝ)) l * t ^ l) * hsq

private lemma hasSum_double_rearrange {f : ℕ → ℕ → ℝ} {A : ℕ → ℝ} {S : ℝ}
    (hsumm : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2))
    (hinner : ∀ m : ℕ, HasSum (fun l ↦ f m l) (A m))
    (houter : HasSum A S) :
    HasSum (fun n : ℕ ↦ ∑ m ∈ range (n + 1), f m (n - m)) S := by
  have hprod : HasSum (fun p : ℕ × ℕ ↦ f p.1 p.2) S := by
    have hfib := hsumm.hasSum.prod_fiberwise hinner
    have hsum := hsumm.hasSum
    rwa [hfib.unique houter] at hsum
  have hsig : HasSum (fun x : Σ n : ℕ, antidiagonal n ↦ f (x.2 : ℕ × ℕ).1 (x.2 : ℕ × ℕ).2) S :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hprod
  have hsum_antidiag : HasSum (fun n : ℕ ↦ ∑ p ∈ antidiagonal n, f p.1 p.2) S := by
    refine HasSum.sigma (g := fun n ↦ ∑ p ∈ antidiagonal n, f p.1 p.2) hsig fun n ↦ ?_
    have hfin : HasSum (fun p : antidiagonal n ↦ f (p : ℕ × ℕ).1 (p : ℕ × ℕ).2)
        (∑ p : antidiagonal n, f (p : ℕ × ℕ).1 (p : ℕ × ℕ).2) :=
      hasSum_fintype _
    rwa [Finset.sum_coe_sort (antidiagonal n) (fun p ↦ f p.1 p.2)] at hfin
  refine hsum_antidiag.congr_fun fun n ↦ ?_
  exact (Nat.sum_antidiagonal_eq_sum_range_succ (fun m l ↦ f m l) n).symm

/-- Real-analytic generating function identity for the degenerate generalized Laguerre
polynomials: for $|t| < 1$ and $|\lambda x t| < 1 - |t|$,
$\sum_{n=0}^{\infty} L_{n,\lambda}^{(\alpha)}(x)\, t^n = (1 - t)^{-(\alpha + 1)}\,
e_\lambda\!\left(-\frac{xt}{1 - t}\right)$. -/
theorem hasSum_degGenLaguerre_mul_pow (lam α x t : ℝ) (ht : |t| < 1)
    (hconv : |lam * x * t| < 1 - |t|) :
    HasSum (fun n : ℕ ↦ (degGenLaguerre ℝ lam α n).eval x * t ^ n)
      ((1 - t) ^ (-(α + 1)) * Real.degenerateExp lam 1 (-x * t / (1 - t))) := by
  have h1t_pos : 0 < 1 - |t| := sub_pos.mpr ht
  have h1t_le : 1 - |t| ≤ 1 - t := sub_le_sub_left (le_abs_self t) 1
  have h1mt_pos : 0 < 1 - t := h1t_pos.trans_le h1t_le
  have hconv_exp : |lam * (-x * t / (1 - t))| < 1 := by
    have heq : |lam * (-x * t / (1 - t))| = |lam * x * t| / (1 - t) := by
      rw [show lam * (-x * t / (1 - t)) = -(lam * x * t) / (1 - t) by ring, abs_div, abs_neg,
        abs_of_pos h1mt_pos]
    rw [heq, div_lt_one h1mt_pos]
    exact hconv.trans_le h1t_le
  have hconv_abs : |(-|lam|) * (|x * t| / (1 - |t|))| < 1 := by
    have heq : |(-|lam|) * (|x * t| / (1 - |t|))| = |lam * x * t| / (1 - |t|) := by
      rw [abs_mul, abs_neg, abs_abs, abs_div, abs_abs, abs_of_pos h1t_pos, ← mul_div_assoc,
        ← abs_mul, mul_assoc]
    rw [heq, div_lt_one h1t_pos]
    exact hconv
  let F : ℕ → ℕ → ℝ := fun m l ↦
    (degenerateDescFactorial lam 1 m * (-x * t) ^ m / (m ! : ℝ)) *
      (Ring.choose (α + m + l) l * t ^ l)
  let A : ℕ → ℝ := fun m ↦
    (1 - t) ^ (-(α + 1)) * (degenerateDescFactorial lam 1 m * ((-x * t / (1 - t)) ^ m / (m ! : ℝ)))
  have hinner : ∀ m : ℕ, HasSum (fun l ↦ F m l) (A m) := by
    intro m
    have hbin : HasSum (fun l : ℕ ↦ Ring.choose (α + m + l) l * t ^ l)
        ((1 - t) ^ (-(α + m + 1))) := by
      have h0 := Real.hasSum_choose_mul_pow (-(α + m + 1)) (by simpa using ht : |-t| < 1)
      refine (h0.congr_fun fun l ↦ (choose_neg_sub_add_one (α + m) t l).symm).trans_eq ?_
      rw [sub_eq_add_neg]
    have hsplit : (1 - t) ^ (-(α + m + 1)) = (1 - t) ^ (-(α + 1)) * ((1 - t) ^ m)⁻¹ := by
      have hexp : -(α + (m : ℝ) + 1) = -(α + 1) + -(m : ℝ) := by ring
      rw [hexp, Real.rpow_add h1mt_pos, Real.rpow_neg h1mt_pos.le (m : ℝ), Real.rpow_natCast]
    have hmul := hbin.mul_left (degenerateDescFactorial lam 1 m * (-x * t) ^ m / (m ! : ℝ))
    refine hmul.trans_eq ?_
    rw [hsplit]
    dsimp only [A]
    rw [div_pow, show (degenerateDescFactorial lam 1 m * (-x * t) ^ m / (m ! : ℝ)) *
        ((1 - t) ^ (-(α + 1)) * ((1 - t) ^ m)⁻¹) =
      (1 - t) ^ (-(α + 1)) *
        (degenerateDescFactorial lam 1 m * ((-x * t) ^ m / (1 - t) ^ m / (m ! : ℝ))) by ring]
  have houter : HasSum A
      ((1 - t) ^ (-(α + 1)) * Real.degenerateExp lam 1 (-x * t / (1 - t))) :=
    (Real.hasSum_degenerateExp hconv_exp).mul_left ((1 - t) ^ (-(α + 1)))
  let M : ℕ := Nat.ceil |α|
  let G : ℕ → ℕ → ℝ := fun m l ↦
    (degenerateDescFactorial (-|lam|) 1 m * |x * t| ^ m / (m ! : ℝ)) *
      ((Nat.choose (M + m + l) l : ℝ) * |t| ^ l)
  have hG_nonneg : ∀ p : ℕ × ℕ, 0 ≤ G p.1 p.2 := fun p ↦ by
    dsimp only [G]
    exact mul_nonneg
      (div_nonneg (mul_nonneg (degenerateDescFactorial_neg_abs_nonneg lam p.1) (by positivity))
        (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (by positivity))
  have hG_inner : ∀ m : ℕ, HasSum (fun l ↦ G m l)
      ((degenerateDescFactorial (-|lam|) 1 m * |x * t| ^ m / (m ! : ℝ)) *
        (1 - |t|) ^ (-((M : ℝ) + (m : ℝ) + 1))) := by
    intro m
    have hbin : HasSum (fun l : ℕ ↦ (Nat.choose (M + m + l) l : ℝ) * |t| ^ l)
        ((1 - |t|) ^ (-((M : ℝ) + (m : ℝ) + 1))) := by
      have h0 := Real.hasSum_choose_mul_pow (-((M : ℝ) + (m : ℝ) + 1))
        (by simpa using ht : |(-|t|)| < 1)
      refine (h0.congr_fun fun l ↦ ?_).trans_eq ?_
      · have h1 := choose_neg_sub_add_one ((M + m : ℕ) : ℝ) |t| l
        have hcast : ((M + m : ℕ) : ℝ) + (l : ℝ) = ((M + m + l : ℕ) : ℝ) := by push_cast; ring
        have hcast1 : ((M + m : ℕ) : ℝ) + 1 = (M : ℝ) + (m : ℝ) + 1 := by push_cast; ring
        rw [hcast, Ring.choose_natCast] at h1
        rw [hcast1] at h1
        exact h1.symm
      · rw [sub_eq_add_neg]
    exact hbin.mul_left _
  have hG_outer : Summable (fun m ↦ ∑' l : ℕ, G m l) := by
    have heq : (fun m ↦ ∑' l : ℕ, G m l) = fun m ↦ (1 - |t|) ^ (-((M : ℝ) + 1)) *
        (degenerateDescFactorial (-|lam|) 1 m * ((|x * t| / (1 - |t|)) ^ m / (m ! : ℝ))) := by
      ext m
      rw [(hG_inner m).tsum_eq]
      have hexp : -((M : ℝ) + (m : ℝ) + 1) = -((M : ℝ) + 1) + -(m : ℝ) := by ring
      rw [hexp, Real.rpow_add h1t_pos, Real.rpow_neg h1t_pos.le (m : ℝ), Real.rpow_natCast,
        div_pow]
      ring
    rw [heq]
    exact (Real.hasSum_degenerateExp hconv_abs).summable.mul_left _
  have hG_summ : Summable (fun p : ℕ × ℕ ↦ G p.1 p.2) :=
    (summable_prod_of_nonneg hG_nonneg).mpr ⟨fun m ↦ (hG_inner m).summable, hG_outer⟩
  have hF_summ : Summable (fun p : ℕ × ℕ ↦ F p.1 p.2) := by
    refine hG_summ.of_norm_bounded fun p ↦ ?_
    dsimp only [F, G]
    have hm_nn : 0 ≤ (p.1 ! : ℝ) := Nat.cast_nonneg p.1.factorial
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_of_nonneg hm_nn, show |-x * t| = |x * t| by rw [neg_mul, abs_neg]]
    refine mul_le_mul (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_degenerateDescFactorial_le lam p.1) (by positivity))
      hm_nn)
      (mul_le_mul_of_nonneg_right (abs_choose_add_le α p.1 p.2) (by positivity))
      (by positivity)
      (div_nonneg (mul_nonneg (degenerateDescFactorial_neg_abs_nonneg lam p.1) (by positivity))
        hm_nn)
  refine (hasSum_double_rearrange hF_summ hinner houter).congr_fun fun n ↦ ?_
  rw [degGenLaguerre_def, Polynomial.eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, F]
  have hpow : (-x * t) ^ m * t ^ (n - m) = (-1 : ℝ) ^ m * x ^ m * t ^ n := by
    rw [show -x * t = (-1 : ℝ) * x * t by ring, mul_pow, mul_pow, mul_assoc ((-1 : ℝ) ^ m * x ^ m),
      ← pow_add, Nat.add_sub_cancel' hmn]
  have hadd : α + (m : ℝ) + ((n - m : ℕ) : ℝ) = α + (n : ℝ) := by
    have hcast : (m : ℝ) + ((n - m : ℕ) : ℝ) = (n : ℝ) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' hmn]
    linear_combination hcast
  rw [hadd]
  calc
    Ring.choose (α + (n : ℝ)) (n - m) * (-1 : ℝ) ^ m *
        degenerateDescFactorial lam 1 m / (m ! : ℝ) * x ^ m * t ^ n =
      (Ring.choose (α + (n : ℝ)) (n - m) * degenerateDescFactorial lam 1 m / (m ! : ℝ)) *
        ((-1 : ℝ) ^ m * x ^ m * t ^ n) := by ring
    _ = (Ring.choose (α + (n : ℝ)) (n - m) * degenerateDescFactorial lam 1 m / (m ! : ℝ)) *
        ((-x * t) ^ m * t ^ (n - m)) := by rw [← hpow]
    _ = degenerateDescFactorial lam 1 m * (-x * t) ^ m / (m ! : ℝ) *
        (Ring.choose (α + (n : ℝ)) (n - m) * t ^ (n - m)) := by ring

/-- `tsum` form of `hasSum_degGenLaguerre_mul_pow`. -/
theorem tsum_degGenLaguerre_mul_pow (lam α x t : ℝ) (ht : |t| < 1)
    (hconv : |lam * x * t| < 1 - |t|) :
    ∑' n : ℕ, (degGenLaguerre ℝ lam α n).eval x * t ^ n =
      (1 - t) ^ (-(α + 1)) * Real.degenerateExp lam 1 (-x * t / (1 - t)) :=
  (hasSum_degGenLaguerre_mul_pow lam α x t ht hconv).tsum_eq

end Analytic

/-! ### Section 4: Gamma Function Expressions -/

section GammaExpressions

private lemma gamma_add_nat_eq_ascPochhammer_mul (r : ℝ) (d : ℕ)
    (hr : ∀ j : ℕ, r + j ≠ 0) :
    Real.Gamma (r + d) = (ascPochhammer ℝ d).eval r * Real.Gamma r := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd : r + (d : ℝ) ≠ 0 := hr d
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hd, ih,
      ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast]
    ring

private lemma factorial_mul_choose_eq_ascPochhammer_real (r : ℝ) (d : ℕ) :
    (d ! : ℝ) * Ring.choose (r + d - 1) d = (ascPochhammer ℝ d).eval r := by
  rw [← nsmul_eq_mul, ← Ring.multichoose_eq, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    ascPochhammer_smeval_eq_eval]

/-- Gamma-function representation of `(degGenLaguerre ℝ lam α n).eval x` whenever
`α + 1 ∉ ℤ_{≤ 0}`:
`(degGenLaguerre ℝ lam α n).eval x = (Γ(n + α + 1) / Γ(n + 1)) * ∑ m ∈ range (n + 1), ...`. -/
theorem eval_degGenLaguerre_eq_gamma (lam α x : ℝ) (n : ℕ)
    (hα : ∀ k : ℕ, α + 1 ≠ -(k : ℝ)) :
    (degGenLaguerre ℝ lam α n).eval x =
      (Real.Gamma (n + α + 1) / Real.Gamma (n + 1)) *
        ∑ m ∈ range (n + 1),
          degenerateDescFactorial lam 1 m * (n.choose m : ℝ) * (-x) ^ m /
            Real.Gamma (m + α + 1) := by
  rw [degGenLaguerre_def, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hgamma_m_ne : Real.Gamma (m + α + 1) ≠ 0 := by
    refine Real.Gamma_ne_zero fun k hk ↦ hα (m + k) ?_
    push_cast
    linarith
  have hgamma_n_eq : Real.Gamma ((n : ℝ) + α + 1) =
      ((n - m)! : ℝ) * Ring.choose (α + (n : ℝ)) (n - m) * Real.Gamma ((m : ℝ) + α + 1) := by
    have hr : ∀ j : ℕ, (m : ℝ) + α + 1 + (j : ℝ) ≠ 0 := fun j hj ↦
      hα (m + j) (by push_cast; linarith)
    have hshift := gamma_add_nat_eq_ascPochhammer_mul ((m : ℝ) + α + 1) (n - m) hr
    have h1 : (m : ℝ) + α + 1 + ((n - m : ℕ) : ℝ) = (n : ℝ) + α + 1 := by
      rw [Nat.cast_sub hmn]
      ring
    have h2 : (m : ℝ) + α + 1 + ((n - m : ℕ) : ℝ) - 1 = α + (n : ℝ) := by
      rw [Nat.cast_sub hmn]
      ring
    rw [h1, ← factorial_mul_choose_eq_ascPochhammer_real ((m : ℝ) + α + 1) (n - m), h2] at hshift
    exact hshift
  have hgamma_nat : Real.Gamma ((n : ℝ) + 1) = (n ! : ℝ) := Real.Gamma_nat_eq_factorial n
  have hbin : (n.choose m : ℝ) * (m ! : ℝ) * ((n - m)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hnm_ne : ((n - m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - m).factorial_ne_zero
  have hch_ne : (n.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmn).ne'
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [hgamma_n_eq, hgamma_nat, ← hbin, neg_pow x m]
  field_simp [hm_ne, hnm_ne, hch_ne, hgamma_m_ne]

/-- Index-shifted expansion of `degGenLaguerre ℝ lam (-1) n` for `1 ≤ n`. -/
theorem eval_degGenLaguerre_neg_one_eq_sum_Icc (lam x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (degGenLaguerre ℝ lam (-1) n).eval x =
      ∑ m ∈ Icc 1 n,
        degenerateDescFactorial lam 1 m * (-x) ^ m / (m ! : ℝ) *
          ((n - 1).choose (m - 1) : ℝ) := by
  rw [degGenLaguerre_def, Polynomial.eval_finsetSum, ← Nat.sub_add_cancel hn,
    Finset.sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, degenerateDescFactorial_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, mul_one]
  have h0 : Ring.choose ((-1 : ℝ) + ((n - 1 + 1 : ℕ) : ℝ)) (n - 1 + 1) = 0 := by
    have hcast : (-1 : ℝ) + ((n - 1 + 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self (n - 1))]
    simp
  rw [h0, add_zero]
  have hIcc : Icc 1 (n - 1 + 1) = (range (n - 1 + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext m
    simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [hIcc, Finset.sum_map]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n - 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [Function.Embedding.coeFn_mk, Nat.add_sub_add_right]
  have hch : Ring.choose ((-1 : ℝ) + ((n - 1 + 1 : ℕ) : ℝ)) (n - 1 - k) =
      ((n - 1).choose k : ℝ) := by
    have hcast : (-1 : ℝ) + ((n - 1 + 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast, Ring.choose_natCast, Nat.choose_symm hkn]
  rw [hch, neg_pow x (k + 1)]
  simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
  ring

/-- Gamma-function and binomial expansions of `degGenLaguerre ℝ lam (-1) n` for `1 ≤ n`. -/
theorem eval_degGenLaguerre_neg_one_eq_gamma (lam x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (degGenLaguerre ℝ lam (-1) n).eval x =
        (1 / (n : ℝ)) *
          ∑ m ∈ range (n + 1),
            degenerateDescFactorial lam 1 m * (n.choose m : ℝ) * (-x) ^ m / Real.Gamma m ∧
      (degGenLaguerre ℝ lam (-1) n).eval x =
        ∑ m ∈ Icc 1 n,
          degenerateDescFactorial lam 1 m * (-x) ^ m / (m ! : ℝ) *
            ((n - 1).choose (m - 1) : ℝ) := by
  have hIcc := eval_degGenLaguerre_neg_one_eq_sum_Icc lam x hn
  refine ⟨?_, hIcc⟩
  rw [hIcc]
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.mul_sum, Finset.sum_range_succ']
  rw [Nat.cast_zero, Real.Gamma_zero, div_zero, mul_zero, add_zero]
  have hIcc_map : Icc 1 (n' + 1) = (range (n' + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext m
    simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [hIcc_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have hgamma : Real.Gamma ((k + 1 : ℕ) : ℝ) = (k ! : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Real.Gamma_nat_eq_factorial k
  have hn_ne : ((n' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hch : ((n' : ℝ) + 1) * (n'.choose k : ℝ) =
      ((n' + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
    have hnat : ((n' + 1 : ℕ) : ℝ) * (n'.choose k : ℝ) =
        ((n' + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n' k
    simpa [Nat.cast_add, Nat.cast_one] using hnat
  rw [hgamma, Nat.factorial_succ]
  push_cast
  field_simp [hn_ne, hk_ne, hfac_ne]
  linear_combination degenerateDescFactorial lam 1 (k + 1) * (-x) ^ (k + 1) * hch

end GammaExpressions

/-! ### Section 5: Non-Vacuity Witness -/

/-- Non-vacuity witness exhibiting nontrivial parameters $\lambda = 2 \neq 0$ and
$\alpha = 1/2 \notin \mathbb{Z}$ across `ℚ` and `ℝ`, verifying joint satisfiability of the
analytic generating function and Gamma-function hypotheses. -/
theorem exists_degGenLaguerre_witness :
    Nontrivial ℚ ∧ Nontrivial ℝ ∧
      (2 : ℚ) ≠ 0 ∧ (¬ ∃ k : ℤ, (1 / 2 : ℚ) = (k : ℚ)) ∧
      degGenLaguerre ℚ 2 (1 / 2) 2 = C (15 / 8) - C (5 / 2) * X - C (1 / 2) * X ^ 2 ∧
      degGenLaguerre ℚ 2 (1 / 2) 2 ≠ degGenLaguerre ℚ 0 (1 / 2) 2 ∧
      ((1 / 10 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧
        |(2 : ℝ) * 1 * (1 / 10)| < 1 - |(1 / 10 : ℝ)| ∧
        (∀ k : ℕ, (1 / 2 : ℝ) + 1 ≠ -(k : ℝ))) ∧
      (degGenLaguerre ℝ 2 (1 / 2) 2).eval 1 = -9 / 8 := by
  have hnotZ : ¬ ∃ k : ℤ, (1 / 2 : ℚ) = (k : ℚ) := by
    rintro ⟨k, hk⟩
    have hmul : (1 : ℚ) = (2 * k : ℤ) := by
      push_cast
      linarith
    have hint : (1 : ℤ) = 2 * k := Int.cast_injective hmul
    omega
  have hpoly : degGenLaguerre ℚ 2 (1 / 2) 2 = C (15 / 8) - C (5 / 2) * X - C (1 / 2) * X ^ 2 := by
    rw [degGenLaguerre_def, sum_range_succ, sum_range_succ, sum_range_one]
    have hc2 : Ring.choose ((1 / 2 : ℚ) + 2) 2 = 15 / 8 := by
      rw [Ring.choose, Ring.multichoose,
        show (1 / 2 : ℚ) + 2 - (2 : ℕ) + 1 = 3 / 2 by norm_num]
      have h2 := @BinomialRing.factorial_nsmul_multichoose ℚ _ inferInstance _ (3 / 2 : ℚ) 2
      norm_num [ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
        Polynomial.smeval_X] at h2
      have h2' : (2 : ℚ) * BinomialRing.multichoose (3 / 2 : ℚ) 2 = 15 / 4 := h2
      linarith
    have hc1 : Ring.choose ((1 / 2 : ℚ) + 2) 1 = 5 / 2 := by
      rw [Ring.choose_one_right]
      norm_num
    have hc0 : Ring.choose ((1 / 2 : ℚ) + 2) 0 = 1 := Ring.choose_zero_right _
    have hd0 : degenerateDescFactorial (2 : ℚ) 1 0 = 1 := degenerateDescFactorial_zero _ _
    have hd1 : degenerateDescFactorial (2 : ℚ) 1 1 = 1 := degenerateDescFactorial_one _ _
    have hd2 : degenerateDescFactorial (2 : ℚ) 1 2 = -1 := by
      rw [degenerateDescFactorial_two]
      norm_num
    simp only [Nat.cast_ofNat, Nat.sub_zero, show 2 - 1 = 1 from rfl, Nat.sub_self, hc2, hc1, hc0,
      hd0, hd1, hd2, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_one]
    norm_num
    ring
  have hne : degGenLaguerre ℚ 2 (1 / 2) 2 ≠ degGenLaguerre ℚ 0 (1 / 2) 2 := by
    intro heq
    have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 2) heq
    simp only [coeff_degGenLaguerre, le_refl, ↓reduceIte, Nat.sub_self, Ring.choose_zero_right,
      one_mul, pow_two, neg_mul, mul_neg, neg_neg, Nat.factorial_two, Nat.cast_ofNat,
      degenerateDescFactorial_two] at hc
    norm_num at hc
  have heval : (degGenLaguerre ℝ 2 (1 / 2) 2).eval 1 = -9 / 8 := by
    have hmap := congrArg (Polynomial.map (algebraMap ℚ ℝ)) hpoly
    rw [map_degGenLaguerre] at hmap
    have hmap' : degGenLaguerre ℝ 2 (1 / 2) 2 =
        C (15 / 8 : ℝ) - C (5 / 2 : ℝ) * X - C (1 / 2 : ℝ) * X ^ 2 := by
      simpa [map_sub, map_mul, map_pow, Polynomial.map_C, Polynomial.map_X] using hmap
    rw [hmap']
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_pow]
    norm_num
  refine ⟨inferInstance, inferInstance, by norm_num, hnotZ, hpoly, hne,
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, fun k hk ↦ ?_⟩, heval⟩
  have hpos : (0 : ℝ) < 1 / 2 + 1 := by norm_num
  have hnonpos : -(k : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  linarith

end Papers.arxiv_2107_02571
