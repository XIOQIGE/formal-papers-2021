module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaya Lakein, Anne Larsen, "A Proof of
   Merca's Conjectures on Sums of Odd Divisor Functions", arXiv:2107.07637,
   https://arxiv.org/abs/2107.07637. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Expand
public import Papers.arxiv_2107_07637.Defs

import PaperLib.NumberTheory.LSeries.LambertSeries.Basic
import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import PaperLib.NumberTheory.QSeries.Lebesgue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Discrete
import TauCeti.RingTheory.PowerSeries.CoeffProd

/-!
# Unconditional Proofs of Merca's $q$-Series Congruences (`arxiv-2107.07637`)

Formalization of the $q$-series generating-function proofs of Mircea Merca's three congruences
referenced in Kaya Lakein and Anne Larsen, *A Proof of Merca's Conjectures on Sums of Odd
Divisor Functions* (`arXiv:2107.07637`), proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2107_07637.sigOddSeries`, `Papers.arxiv_2107_07637.coeff_sigOddSeries`:
  formal Lambert series $\sum_{n \ge 1} \sigma_{\mathrm{odd}}(n) q^n$.
* `Papers.arxiv_2107_07637.oddProdSeries`, `Papers.arxiv_2107_07637.isUnit_oddProdSeries`,
  `Papers.arxiv_2107_07637.oddProdSeries_mul_sigOddSeries_eq`:
  the odd $q$-Pochhammer product $(q; q^2)_\infty$ and its logarithmic derivative relation
  $(q; q^2)_\infty \sum_{n \ge 1} \sigma_{\mathrm{odd}}(n) q^n = -q \frac{d}{dq} (q; q^2)_\infty$.
* `Papers.arxiv_2107_07637.unsignedPentagonalSeries`:
  the unsigned generalized pentagonal series $\sum_{k \in \mathbb{Z}} q^{P_5(k)}$.
* `Papers.arxiv_2107_07637.holdsCongruenceOne_five`,
  `Papers.arxiv_2107_07637.holdsCongruenceOne_six`:
  congruence (2) for $m = 5$ and $m = 6$.
* `Papers.arxiv_2107_07637.holdsCongruenceTwo_six`,
  `Papers.arxiv_2107_07637.holdsCongruenceTwo_three`,
  `Papers.arxiv_2107_07637.holdsCongruenceTwo_two`:
  congruence (3) for $m \in \{6, 3, 2\}$.
* `Papers.arxiv_2107_07637.holdsCongruenceThree_four`,
  `Papers.arxiv_2107_07637.holdsCongruenceThree_two`:
  congruence (4) for $m \in \{4, 2\}$.
-/

public section

namespace Papers.arxiv_2107_07637

open PaperLib
open scoped PowerSeries.WithPiTopology

/-! ### Generating Function for $\sigma_{\mathrm{odd}}(n)$ -/

/-- Formal Lambert series $\sum_{n=1}^\infty \sigma_{\mathrm{odd}}(n) X^n$ over $\mathbb{Z}$. -/
noncomputable def sigOddSeries : PowerSeries ℤ :=
  PowerSeries.lambertSeries (fun m ↦ if Odd m then (m : ℤ) else 0)

/-- The $n$-th coefficient of `sigOddSeries` is $\sigma_{\mathrm{odd}}(n)$ for every
$n \in \mathbb{N}$. -/
@[simp]
theorem coeff_sigOddSeries (n : ℕ) : PowerSeries.coeff n sigOddSeries = sigOdd (n : ℤ) := by
  rw [sigOddSeries, PowerSeries.coeff_lambertSeries, sigOdd_natCast, Finset.sum_filter]

private lemma extendZero_coeff_sigOddSeries (z : ℤ) :
    Int.extendZero (fun m ↦ PowerSeries.coeff m sigOddSeries) z = sigOdd z := by
  by_cases hz : 0 ≤ z
  · rw [Int.extendZero_of_nonneg _ hz, coeff_sigOddSeries, Int.toNat_of_nonneg hz]
  · have hlt : z < 0 := not_le.mp hz
    rw [Int.extendZero_of_neg _ hlt, sigOdd_of_nonpos hlt.le]

/-! ### Odd Product Series and Its Logarithmic Derivative Identity -/

/-- Formal infinite product $(X; X^2)_\infty = \prod_{k=0}^\infty (1 - X^{2k+1})$ in
$\mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def oddProdSeries : PowerSeries ℤ :=
  ∏' k : ℕ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * k + 1))

private lemma oddProdSeries_eq_mul_pow :
    oddProdSeries =
      ∏' k : ℕ,
        (1 - (PowerSeries.X : PowerSeries ℤ) * ((PowerSeries.X : PowerSeries ℤ) ^ 2) ^ k) := by
  refine congrArg tprod (funext fun k ↦ ?_)
  rw [← pow_mul, ← pow_succ']

/-- `oddProdSeries` is a unit in $\mathbb{Z}\llbracket X \rrbracket$. -/
theorem isUnit_oddProdSeries : IsUnit oddProdSeries := by
  rw [oddProdSeries_eq_mul_pow]
  exact PowerSeries.isUnit_tprod_one_sub_mul_pow
    (PowerSeries.constantCoeff_X (R := ℤ)) (by simp)

private noncomputable def oddProdTrunc (N : ℕ) : PowerSeries ℤ :=
  ∏ k ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * k + 1))

private noncomputable def sigOddTrunc (N : ℕ) : PowerSeries ℤ :=
  ∑ k ∈ Finset.range N,
    PowerSeries.lambertTerm ((2 * k + 1 : ℕ) : ℤ) (2 * k + 1) (2 * k + 1)

private lemma neg_X_mul_derivative_oddProdTrunc (N : ℕ) :
    -(PowerSeries.X * PowerSeries.derivative (oddProdTrunc N)) =
      oddProdTrunc N * sigOddTrunc N := by
  induction N with
  | zero => simp [oddProdTrunc, sigOddTrunc]
  | succ N ih =>
    set m : ℕ := 2 * N + 1
    have hm0 : m ≠ 0 := by positivity
    have hP : oddProdTrunc (N + 1) = oddProdTrunc N * (1 - PowerSeries.X ^ m) := by
      simp [oddProdTrunc, Finset.prod_range_succ, m]
    have hS : sigOddTrunc (N + 1) =
        sigOddTrunc N + PowerSeries.lambertTerm (m : ℤ) m m := by
      simp [sigOddTrunc, Finset.sum_range_succ, m]
    have hd_sub : PowerSeries.derivative (1 - (PowerSeries.X : PowerSeries ℤ) ^ m) =
        -((m : PowerSeries ℤ) * PowerSeries.X ^ (m - 1)) := by
      rw [map_sub, PowerSeries.derivative_one, zero_sub, PowerSeries.derivative_pow,
        PowerSeries.derivative_X, mul_one]
    have hmul_pow : (PowerSeries.X : PowerSeries ℤ) * PowerSeries.X ^ (m - 1) =
        PowerSeries.X ^ m := by
      conv_rhs => rw [show m = (m - 1) + 1 by omega]
      rw [← pow_succ']
    have hlam : (1 - (PowerSeries.X : PowerSeries ℤ) ^ m) *
        PowerSeries.lambertTerm (m : ℤ) m m = PowerSeries.C (m : ℤ) * PowerSeries.X ^ m := by
      rw [mul_comm]
      exact PowerSeries.mul_one_sub_X_pow_lambertTerm (m : ℤ) m hm0
    have hC : (m : PowerSeries ℤ) = PowerSeries.C (m : ℤ) := by
      simp
    rw [hP, hS, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hd_sub]
    calc
      -(PowerSeries.X *
          (oddProdTrunc N * -((m : PowerSeries ℤ) * PowerSeries.X ^ (m - 1)) +
            (1 - PowerSeries.X ^ m) * PowerSeries.derivative (oddProdTrunc N)))
          = oddProdTrunc N * ((m : PowerSeries ℤ) * (PowerSeries.X * PowerSeries.X ^ (m - 1))) +
              (1 - PowerSeries.X ^ m) *
                (-(PowerSeries.X * PowerSeries.derivative (oddProdTrunc N))) := by ring
      _ = oddProdTrunc N * (PowerSeries.C (m : ℤ) * PowerSeries.X ^ m) +
            (1 - PowerSeries.X ^ m) * (oddProdTrunc N * sigOddTrunc N) := by
          rw [hmul_pow, hC, ih]
      _ = oddProdTrunc N * (1 - PowerSeries.X ^ m) *
            (sigOddTrunc N + PowerSeries.lambertTerm (m : ℤ) m m) := by
          calc
            oddProdTrunc N * (PowerSeries.C (m : ℤ) * PowerSeries.X ^ m) +
                (1 - PowerSeries.X ^ m) * (oddProdTrunc N * sigOddTrunc N)
                = oddProdTrunc N * (1 - PowerSeries.X ^ m) * sigOddTrunc N +
                    oddProdTrunc N * ((1 - PowerSeries.X ^ m) *
                      PowerSeries.lambertTerm (m : ℤ) m m) := by rw [hlam]; ring
            _ = oddProdTrunc N * (1 - PowerSeries.X ^ m) *
                  (sigOddTrunc N + PowerSeries.lambertTerm (m : ℤ) m m) := by ring

private lemma coeff_oddProdSeries_eq_oddProdTrunc {k n : ℕ} (hk : k ≤ n) :
    PowerSeries.coeff k oddProdSeries = PowerSeries.coeff k (oddProdTrunc (n + 1)) := by
  have hp := PowerSeries.hasProd_one_sub_mul_pow
    (c := (PowerSeries.X : PowerSeries ℤ)) (q := (PowerSeries.X : PowerSeries ℤ) ^ 2)
    (by simp)
  have hodd : PowerSeries.coeff k oddProdSeries =
      PowerSeries.coeff k (oddProdTrunc (k + 1)) := by
    rw [oddProdSeries_eq_mul_pow, hp.tprod_eq, PowerSeries.coeff_mk, oddProdTrunc]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← pow_mul, ← pow_succ']
  rw [hodd, oddProdTrunc, oddProdTrunc]
  refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (Nat.succ_le_succ hk)) fun i hi ↦ ?_).symm
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
  rw [sub_sub_cancel_left]
  exact dvd_neg.mpr (pow_dvd_pow _ (by omega))

private lemma sum_Icc_lambertTerm_eq_sigOddTrunc (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 (2 * N),
        PowerSeries.lambertTerm (if Odd m then (m : ℤ) else 0) (id m) m) =
      sigOddTrunc N := by
  induction N with
  | zero => simp [sigOddTrunc]
  | succ N ih =>
    have hsplit : Finset.Icc 1 (2 * (N + 1)) =
        insert (2 * N + 2) (insert (2 * N + 1) (Finset.Icc 1 (2 * N))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : 2 * N + 2 ∉ insert (2 * N + 1) (Finset.Icc 1 (2 * N)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot2 : 2 * N + 1 ∉ Finset.Icc 1 (2 * N) := by
      simp only [Finset.mem_Icc]
      omega
    have heven : ¬ Odd (2 * N + 2) := Nat.not_odd_iff_even.mpr ⟨N + 1, by omega⟩
    have hodd : Odd (2 * N + 1) := ⟨N, rfl⟩
    rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (heven h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hodd)),
      PowerSeries.lambertTerm_zero_left, zero_add, ih, sigOddTrunc, sigOddTrunc,
      Finset.sum_range_succ, add_comm]
    rfl

private lemma coeff_sigOddSeries_eq_sigOddTrunc {k n : ℕ} (hk : k ≤ n) :
    PowerSeries.coeff k sigOddSeries = PowerSeries.coeff k (sigOddTrunc (n + 1)) := by
  rw [sigOddSeries, PowerSeries.lambertSeries_def,
    ← PowerSeries.coeff_sum_lambertTerm_eq_coeff_shiftedLambertSeries
      (s := id) (fun _ _ ↦ le_rfl) (by omega : k ≤ 2 * (n + 1)),
    sum_Icc_lambertTerm_eq_sigOddTrunc (n + 1)]

/-- Coefficient of $X^n$ in $X \frac{d}{dX} f$ equals $n \cdot \mathrm{coeff}_n(f)$. -/
theorem coeff_X_mul_derivative (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative f) =
      (n : ℤ) * PowerSeries.coeff n f := by
  cases n with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- Logarithmic derivative identity
$(X; X^2)_\infty \sum_{n=1}^\infty \sigma_{\mathrm{odd}}(n) X^n =
-X \frac{d}{dX} (X; X^2)_\infty$. -/
theorem oddProdSeries_mul_sigOddSeries_eq :
    oddProdSeries * sigOddSeries = -(PowerSeries.X * PowerSeries.derivative oddProdSeries) := by
  ext n
  have hmul : PowerSeries.coeff n (oddProdSeries * sigOddSeries) =
      PowerSeries.coeff n (oddProdTrunc (n + 1) * sigOddTrunc (n + 1)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_oddProdSeries_eq_oddProdTrunc (by omega : p.1 ≤ n),
      coeff_sigOddSeries_eq_sigOddTrunc (by omega : p.2 ≤ n)]
  rw [hmul, ← neg_X_mul_derivative_oddProdTrunc (n + 1), map_neg, map_neg,
    coeff_X_mul_derivative, coeff_X_mul_derivative, coeff_oddProdSeries_eq_oddProdTrunc le_rfl]

/-! ### Derivative Divisibility and Unit Cancellation Helpers -/

/-- Every coefficient of $X \frac{d}{dX} \mathrm{expand}_p(f)$ is divisible by $p$. -/
theorem dvd_coeff_X_mul_derivative_expand {p : ℕ} (hp : p ≠ 0) (f : PowerSeries ℤ) (n : ℕ) :
    (p : ℤ) ∣
      PowerSeries.coeff n
        (PowerSeries.X * PowerSeries.derivative (PowerSeries.expand p hp f)) := by
  rw [coeff_X_mul_derivative]
  by_cases hd : p ∣ n
  · exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _
  · rw [PowerSeries.coeff_expand_of_not_dvd p hp f hd, mul_zero]
    exact dvd_zero _

/-- Every coefficient of $X \frac{d}{dX} \mathrm{expand}_p(\varphi(-X))$ is divisible by $2p$. -/
theorem two_mul_dvd_coeff_X_mul_derivative_expand_rescale_phi {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    (2 * (p : ℤ)) ∣
      PowerSeries.coeff n
        (PowerSeries.X *
          PowerSeries.derivative
            (PowerSeries.expand p hp
              (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ)))) := by
  rw [coeff_X_mul_derivative]
  by_cases hd : p ∣ n
  · obtain ⟨m, rfl⟩ := hd
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_ramanujanPhi]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have h2 : (2 : ℤ) ∣
          (if m = 0 then (1 : ℤ) else if Nat.sqrt m ^ 2 = m then 2 else 0) := by
        simp only [hm0, ↓reduceIte]
        split_ifs <;> simp
      have hpm : (p : ℤ) ∣ ((p * m : ℕ) : ℤ) := by
        push_cast
        exact dvd_mul_right _ _
      rw [mul_comm (2 : ℤ) (p : ℤ)]
      exact mul_dvd_mul hpm (dvd_mul_of_dvd_right h2 _)
  · rw [PowerSeries.coeff_expand_of_not_dvd p hp _ hd, mul_zero]
    exact dvd_zero _

private lemma dvd_coeff_mul_left {d : ℤ} (F : PowerSeries ℤ) {G : PowerSeries ℤ}
    (h : ∀ n : ℕ, d ∣ PowerSeries.coeff n G) (n : ℕ) :
    d ∣ PowerSeries.coeff n (F * G) := by
  rw [PowerSeries.coeff_mul]
  exact Finset.dvd_sum fun p _ ↦ dvd_mul_of_dvd_right (h p.2) _

/-- Cancelling a unit factor preserves coefficientwise divisibility by $d$. -/
theorem dvd_coeff_of_isUnit_mul {d : ℤ} {u A : PowerSeries ℤ} (hu : IsUnit u)
    (h : ∀ n : ℕ, d ∣ PowerSeries.coeff n (u * A)) (n : ℕ) :
    d ∣ PowerSeries.coeff n A := by
  obtain ⟨v, rfl⟩ := hu
  have hA : A = (↑v⁻¹ : PowerSeries ℤ) * (↑v * A) := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [hA]
  exact dvd_coeff_mul_left (↑v⁻¹ : PowerSeries ℤ) h n

private lemma oddProdSeries_mul_deriv_sub_sigOdd {G F : PowerSeries ℤ}
    (hGF : oddProdSeries * G = F) :
    oddProdSeries * (PowerSeries.X * PowerSeries.derivative G - sigOddSeries * G) =
      PowerSeries.X * PowerSeries.derivative F := by
  have hderiv : PowerSeries.X * PowerSeries.derivative (oddProdSeries * G) =
      PowerSeries.X * PowerSeries.derivative F := by
    rw [hGF]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add] at hderiv
  have hX : PowerSeries.X * (G * PowerSeries.derivative oddProdSeries) =
      -(oddProdSeries * (sigOddSeries * G)) := by
    calc
      PowerSeries.X * (G * PowerSeries.derivative oddProdSeries)
          = G * (PowerSeries.X * PowerSeries.derivative oddProdSeries) := by ring
      _ = G * (-(oddProdSeries * sigOddSeries)) := by
          rw [← neg_neg (PowerSeries.X * PowerSeries.derivative oddProdSeries),
            ← oddProdSeries_mul_sigOddSeries_eq]
      _ = -(oddProdSeries * (sigOddSeries * G)) := by ring
  calc
    oddProdSeries * (PowerSeries.X * PowerSeries.derivative G - sigOddSeries * G)
        = PowerSeries.X * (oddProdSeries * PowerSeries.derivative G) +
            -(oddProdSeries * (sigOddSeries * G)) := by ring
    _ = PowerSeries.X * (oddProdSeries * PowerSeries.derivative G) +
          PowerSeries.X * (G * PowerSeries.derivative oddProdSeries) := by rw [hX]
    _ = PowerSeries.X * PowerSeries.derivative F := hderiv

private lemma modEq_coeff_sigOdd_mul_of_eq {d : ℤ} {G F : PowerSeries ℤ}
    (hGF : oddProdSeries * G = F)
    (hd : ∀ n : ℕ, d ∣ PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative F))
    (n : ℕ) :
    PowerSeries.coeff n (sigOddSeries * G) ≡ (n : ℤ) * PowerSeries.coeff n G [ZMOD d] := by
  have hdiv : d ∣ PowerSeries.coeff n
      (PowerSeries.X * PowerSeries.derivative G - sigOddSeries * G) :=
    dvd_coeff_of_isUnit_mul isUnit_oddProdSeries
      (fun m ↦ by rw [oddProdSeries_mul_deriv_sub_sigOdd hGF]; exact hd m) n
  rw [map_sub, coeff_X_mul_derivative] at hdiv
  exact Int.modEq_iff_dvd.mpr hdiv

/-! ### Pentagonal Bridge and `HoldsCongruenceOne` for $m = 5$ and $m = 6$ -/

private lemma natCast_pentagonal_eq_genPolygonal (k : ℤ) :
    (pentagonal k : ℤ) = Nat.genPolygonal 5 k := by
  have h1 : 2 * (pentagonal k : ℤ) = k * (3 * k - 1) := by
    have hp := natCast_pentagonal k
    have hd : (2 : ℤ) ∣ k * (3 * k - 1) := by
      rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨r * (3 * (r + r) - 1), by ring⟩
      · exact ⟨(2 * r + 1) * (3 * r + 1), by ring⟩
    omega
  have h2 := Nat.two_mul_genPolygonal 5 k
  push_cast at h2
  linarith

private lemma genPolygonal_five_gt_of_notMem_Icc (n : ℕ) {k : ℤ}
    (hk : k ∉ Finset.Icc (-((n : ℤ) + 5)) ((n : ℤ) + 5)) :
    (n : ℤ) < Nat.genPolygonal 5 k := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  rcases hk with hlt | hgt
  · exact genPolygonal_gt_of_lt_neg_of_ge_three (by decide : 3 ≤ 5) n hlt
  · exact genPolygonal_gt_of_gt_of_ge_three (by decide : 3 ≤ 5) n hgt

private lemma two_mul_tri_nat (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_dvd_sub_negOnePow_mul (k : ℤ) (a : ℤ) :
    (2 : ℤ) ∣ (k.negOnePow : ℤ) * a - a := by
  rcases Int.even_or_odd k with hk | hk
  · rw [Int.negOnePow_even k hk]; simp
  · rw [Int.negOnePow_odd k hk]; exact ⟨-a, by simp; ring⟩

/-- `HoldsCongruenceOne 5` holds: for every $n \ge 1$,
$\sum_{k=-\infty}^{\infty} \sigma_{\mathrm{odd}}(n - P_5(k)) \equiv n \pmod 2$ if $n = P_5(j)$
and $\equiv 0 \pmod 2$ otherwise. -/
theorem holdsCongruenceOne_five : HoldsCongruenceOne 5 := by
  rw [holdsCongruenceOne_iff]
  intro n _
  set E2 := PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ)
  have hP : oddProdSeries * E2 = PowerSeries.pentagonalSeries ℤ := by
    simpa [oddProdSeries, E2] using PowerSeries.tprod_one_sub_odd_mul_expand_two (R := ℤ)
  have hmod :
      PowerSeries.coeff n (sigOddSeries * PowerSeries.pentagonalSeries ℤ) ≡
        (n : ℤ) * PowerSeries.coeff n (PowerSeries.pentagonalSeries ℤ) [ZMOD 2] := by
    have hdiff : sigOddSeries * PowerSeries.pentagonalSeries ℤ +
        PowerSeries.X * PowerSeries.derivative (PowerSeries.pentagonalSeries ℤ) =
        oddProdSeries * (PowerSeries.X * PowerSeries.derivative E2) := by
      rw [← oddProdSeries_mul_deriv_sub_sigOdd hP]
      nth_rw 1 [← hP]
      ring
    have hd := dvd_coeff_mul_left oddProdSeries
      (fun m ↦ dvd_coeff_X_mul_derivative_expand (NeZero.ne 2)
        (PowerSeries.pentagonalSeries ℤ) m) n
    rw [← hdiff, map_add, coeff_X_mul_derivative] at hd
    rw [Int.modEq_iff_dvd]
    rcases hd with ⟨t, ht⟩
    push_cast at ht
    exact ⟨(n : ℤ) * PowerSeries.coeff n (PowerSeries.pentagonalSeries ℤ) - t, by linarith⟩
  have hcoeff :
      PowerSeries.coeff n (sigOddSeries * PowerSeries.pentagonalSeries ℤ) =
        ∑ k ∈ Finset.Icc (-((n : ℤ) + 5)) ((n : ℤ) + 5),
          (k.negOnePow : ℤ) * sigOdd ((n : ℤ) - Nat.genPolygonal 5 k) := by
    rw [PowerSeries.coeff_mul_pentagonalSeries,
      Int.finsum_eq_sum_Icc (a := -((n : ℤ) + 5)) (b := (n : ℤ) + 5)]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul, Int.cast_id, natCast_pentagonal_eq_genPolygonal,
        extendZero_coeff_sigOddSeries]
    · intro k hk
      have hgt := genPolygonal_five_gt_of_notMem_Icc n hk
      rw [natCast_pentagonal_eq_genPolygonal, extendZero_coeff_sigOddSeries,
        sigOdd_of_nonpos (by omega), Units.smul_def, zsmul_eq_mul, mul_zero]
  have hcongr_sum :
      (∑' k : ℤ, sigOdd ((n : ℤ) - Nat.genPolygonal 5 k)) ≡
        PowerSeries.coeff n (sigOddSeries * PowerSeries.pentagonalSeries ℤ) [ZMOD 2] := by
    rw [tsum_sigOdd_sub_genPolygonal_eq_sum (by decide : 3 ≤ 5) n, hcoeff, Int.modEq_iff_dvd]
    simp only [Nat.cast_ofNat, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun k _ ↦
      two_dvd_sub_negOnePow_mul k (sigOdd ((n : ℤ) - Nat.genPolygonal 5 k))
  refine ⟨summable_sigOdd_sub_genPolygonal (by decide : 3 ≤ 5) n, ?_, ?_⟩
  · rintro ⟨j, hj⟩
    have hnj : n = pentagonal j := by have := natCast_pentagonal_eq_genPolygonal j; omega
    rw [hnj, PowerSeries.coeff_pentagonalSeries_pentagonal, Int.cast_id, ← hnj,
      mul_comm (n : ℤ)] at hmod
    exact (hcongr_sum.trans hmod).trans
      (Int.modEq_iff_dvd.mpr (two_dvd_sub_negOnePow_mul j n)).symm
  · intro hnot
    have hnr : n ∉ Set.range pentagonal := by
      rintro ⟨j, rfl⟩; exact hnot ⟨j, natCast_pentagonal_eq_genPolygonal j⟩
    rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hnr, mul_zero] at hmod
    exact hcongr_sum.trans hmod

private lemma genPolygonal_six_altIntSeq (m : ℕ) :
    Nat.genPolygonal 6 (Int.altIntSeq m) = ((m * (m + 1) / 2 : ℕ) : ℤ) := by
  have htri : (2 : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
    exact_mod_cast two_mul_tri_nat m
  have h6 : Nat.genPolygonal 6 (Int.altIntSeq m) =
      Int.altIntSeq m * (2 * Int.altIntSeq m - 1) :=
    Nat.genPolygonal_six_eq (Int.altIntSeq m)
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · rw [h6, Int.altIntSeq_two_mul]
    push_cast at htri ⊢
    nlinarith
  · rw [h6, Int.altIntSeq_two_mul_add_one]
    push_cast at htri ⊢
    nlinarith

private lemma injective_altIntSeq : Function.Injective Int.altIntSeq := by
  intro a b hab
  rcases Nat.even_or_odd' a with ⟨r, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' b with ⟨s, rfl | rfl⟩
  · rw [Int.altIntSeq_two_mul, Int.altIntSeq_two_mul] at hab
    omega
  · rw [Int.altIntSeq_two_mul, Int.altIntSeq_two_mul_add_one] at hab
    omega
  · rw [Int.altIntSeq_two_mul_add_one, Int.altIntSeq_two_mul] at hab
    omega
  · rw [Int.altIntSeq_two_mul_add_one, Int.altIntSeq_two_mul_add_one] at hab
    omega

private noncomputable def altIntEquiv : ℕ ≃ ℤ :=
  Equiv.ofBijective Int.altIntSeq ⟨injective_altIntSeq, Int.surjective_altIntSeq⟩

/-- Product identity $(X; X^2)_\infty \psi(X) = (X^2; X^2)_\infty$ over $\mathbb{Z}$. -/
theorem oddProdSeries_mul_ramanujanPsi :
    oddProdSeries * PowerSeries.ramanujanPsi ℤ =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) := by
  refine (PowerSeries.isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2)).mul_right_cancel ?_
  calc
    oddProdSeries * PowerSeries.ramanujanPsi ℤ *
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ)
        = (oddProdSeries * PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ)) *
            PowerSeries.ramanujanPsi ℤ := by ring
    _ = PowerSeries.pentagonalSeries ℤ * PowerSeries.ramanujanPsi ℤ := by
        rw [show oddProdSeries *
            PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) =
            PowerSeries.pentagonalSeries ℤ from
          PowerSeries.tprod_one_sub_odd_mul_expand_two (R := ℤ)]
    _ = PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) := by
        rw [PowerSeries.pentagonalSeries_mul_ramanujanPsi, sq]

/-- `HoldsCongruenceOne 6` holds: for every $n \ge 1$,
$\sum_{k=-\infty}^{\infty} \sigma_{\mathrm{odd}}(n - P_6(k)) \equiv n \pmod 2$ if $n = P_6(j)$
and $\equiv 0 \pmod 2$ otherwise. -/
theorem holdsCongruenceOne_six : HoldsCongruenceOne 6 := by
  rw [holdsCongruenceOne_iff]
  intro n _
  have hmod :
      PowerSeries.coeff n (sigOddSeries * PowerSeries.ramanujanPsi ℤ) ≡
        (n : ℤ) * PowerSeries.coeff n (PowerSeries.ramanujanPsi ℤ) [ZMOD 2] :=
    modEq_coeff_sigOdd_mul_of_eq oddProdSeries_mul_ramanujanPsi
      (fun m ↦ dvd_coeff_X_mul_derivative_expand (NeZero.ne 2)
        (PowerSeries.pentagonalSeries ℤ) m) n
  have htri_le : ∀ m : ℕ, n + 1 ≤ m → (n : ℤ) < Nat.genPolygonal 6 (Int.altIntSeq m) := by
    intro m hm
    rw [genPolygonal_six_altIntSeq]
    have hle : m ≤ m * (m + 1) / 2 := by
      have ht := two_mul_tri_nat m
      rcases m with _ | k
      · simp
      · nlinarith
    omega
  have htsum_eq :
      (∑' k : ℤ, sigOdd ((n : ℤ) - Nat.genPolygonal 6 k)) =
        ∑ k ∈ Finset.range (n + 1), sigOdd ((n : ℤ) - Nat.genPolygonal 6 (Int.altIntSeq k)) := by
    rw [← altIntEquiv.tsum_eq]
    refine tsum_eq_sum (s := Finset.range (n + 1)) ?_
    intro m hm
    change sigOdd ((n : ℤ) - Nat.genPolygonal 6 (Int.altIntSeq m)) = 0
    exact sigOdd_of_nonpos
      (by have := htri_le m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm)); omega)
  have hcoeff :
      PowerSeries.coeff n (sigOddSeries * PowerSeries.ramanujanPsi ℤ) =
        ∑' k : ℤ, sigOdd ((n : ℤ) - Nat.genPolygonal 6 k) := by
    rw [PowerSeries.coeff_mul_ramanujanPsi, Int.finsum_eq_sum_range (B := n + 1), htsum_eq]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← genPolygonal_six_altIntSeq, extendZero_coeff_sigOddSeries]
    · intro m hm
      rw [← genPolygonal_six_altIntSeq, extendZero_coeff_sigOddSeries,
        sigOdd_of_nonpos (by have := htri_le m hm; omega)]
  refine ⟨summable_sigOdd_sub_genPolygonal (by decide : 3 ≤ 6) n, ?_, ?_⟩
  · rintro ⟨j, hj⟩
    obtain ⟨m, rfl⟩ := Int.surjective_altIntSeq j
    have hm_eq : m * (m + 1) / 2 = n := by
      have h6 := genPolygonal_six_altIntSeq m
      omega
    rw [hcoeff, ← hm_eq, PowerSeries.coeff_ramanujanPsi_tri, mul_one, hm_eq] at hmod
    exact hmod
  · intro hnot
    have hno_tri : ∀ m : ℕ, m * (m + 1) / 2 ≠ n := by
      intro m hm
      exact hnot ⟨Int.altIntSeq m, by rw [genPolygonal_six_altIntSeq, hm]⟩
    rw [hcoeff, PowerSeries.coeff_ramanujanPsi_eq_zero _ hno_tri, mul_zero] at hmod
    exact hmod

/-! ### Unsigned Pentagonal Series and `HoldsCongruenceTwo` for $m \in \{6, 3, 2\}$ -/

/-- Unsigned generalized pentagonal generating function $\sum_{k \in \mathbb{Z}} X^{P_5(k)}$
over $\mathbb{Z}$. -/
noncomputable def unsignedPentagonalSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦
    if (Finset.Icc (-((n : ℤ) + 5)) ((n : ℤ) + 5)).filter
        (fun k ↦ (n : ℤ) = Nat.genPolygonal 5 k) = ∅
    then 0 else 1

/-- Coefficient of $X^{P_5(k)}$ in `unsignedPentagonalSeries` equals $1$. -/
theorem coeff_unsignedPentagonalSeries_pentagonal (k : ℤ) :
    PowerSeries.coeff (pentagonal k) unsignedPentagonalSeries = 1 := by
  have hk_mem : k ∈ Finset.Icc (-((pentagonal k : ℤ) + 5)) ((pentagonal k : ℤ) + 5) := by
    by_contra hnot
    have hgt := genPolygonal_five_gt_of_notMem_Icc (pentagonal k) hnot
    have := natCast_pentagonal_eq_genPolygonal k
    omega
  have hne : (Finset.Icc (-((pentagonal k : ℤ) + 5)) ((pentagonal k : ℤ) + 5)).filter
      (fun j ↦ (pentagonal k : ℤ) = Nat.genPolygonal 5 j) ≠ ∅ := by
    rw [← Finset.nonempty_iff_ne_empty]
    exact ⟨k, Finset.mem_filter.mpr ⟨hk_mem, natCast_pentagonal_eq_genPolygonal k⟩⟩
  rw [unsignedPentagonalSeries, PowerSeries.coeff_mk]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)

/-- All coefficients of `unsignedPentagonalSeries` at non-pentagonal exponents vanish. -/
theorem coeff_unsignedPentagonalSeries_eq_zero {n : ℕ}
    (hn : ¬ ∃ k : ℤ, (n : ℤ) = Nat.genPolygonal 5 k) :
    PowerSeries.coeff n unsignedPentagonalSeries = 0 := by
  have hempty : (Finset.Icc (-((n : ℤ) + 5)) ((n : ℤ) + 5)).filter
      (fun k ↦ (n : ℤ) = Nat.genPolygonal 5 k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro k _ hkeq
    exact hn ⟨k, hkeq⟩
  rw [unsignedPentagonalSeries, PowerSeries.coeff_mk]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hempty)

private lemma hasSum_unsignedPentagonalSeries :
    HasSum (fun k : ℤ ↦ (PowerSeries.X : PowerSeries ℤ) ^ pentagonal k)
      unsignedPentagonalSeries := by
  have hinj : Function.Injective pentagonal := pentagonal_injective
  have h0 : ∀ n : ℕ, n ∉ Set.range pentagonal →
      PowerSeries.coeff n unsignedPentagonalSeries = 0 := by
    intro n hn
    apply coeff_unsignedPentagonalSeries_eq_zero
    rintro ⟨j, hj⟩
    exact hn ⟨j, by have := natCast_pentagonal_eq_genPolygonal j; omega⟩
  have hbase : HasSum (fun n : ℕ ↦ PowerSeries.monomial n
      (PowerSeries.coeff n unsignedPentagonalSeries)) unsignedPentagonalSeries :=
    unsignedPentagonalSeries.hasSum_of_monomials_self
  have hcomp : HasSum ((fun n : ℕ ↦ PowerSeries.monomial n
      (PowerSeries.coeff n unsignedPentagonalSeries)) ∘ pentagonal) unsignedPentagonalSeries :=
    (hinj.hasSum_iff fun n hn ↦ by simp [h0 n hn]).mpr hbase
  refine hcomp.congr_fun fun k ↦ ?_
  simp [PowerSeries.monomial_eq_C_mul_X_pow, coeff_unsignedPentagonalSeries_pentagonal]

private lemma two_mul_natCast_pentagonal_neg (k : ℤ) :
    2 * (pentagonal (-k) : ℤ) = 3 * k ^ 2 + k := by
  rw [natCast_pentagonal_eq_genPolygonal]
  have hgen := Nat.two_mul_genPolygonal 5 (-k)
  push_cast at hgen
  linarith

private lemma jacobiTerm_X_sq_X (k : ℤ) :
    QAnalogue.jacobiTerm ((PowerSeries.X : PowerSeries ℤ) ^ 2) PowerSeries.X k =
      (PowerSeries.X : PowerSeries ℤ) ^ pentagonal (-k) := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, ← pow_mul, ← pow_add]
    congr 1
    rcases n with _ | m
    · simp [pentagonal_def]
    · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]
      have ht1 := two_mul_tri_nat (m + 1)
      have ht2 := two_mul_tri_nat m
      have h2nat : 2 * (2 * ((m + 1) * (m + 1 + 1) / 2) + m * (m + 1) / 2) =
          2 * ((m + 1) * (m + 1 + 1)) + m * (m + 1) := by omega
      have h2z : (2 : ℤ) * ((2 * ((m + 1) * (m + 1 + 1) / 2) + m * (m + 1) / 2 : ℕ) : ℤ) =
          2 * (((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) + 1)) + (m : ℤ) * ((m : ℤ) + 1) := by
        exact_mod_cast h2nat
      have hp := two_mul_natCast_pentagonal_neg ((m + 1 : ℕ) : ℤ)
      have hmatch : (2 : ℤ) * (2 * ((m + 1) * (m + 1 + 1) / 2) + m * (m + 1) / 2 : ℕ) =
          (2 : ℤ) * (pentagonal (-((m + 1 : ℕ) : ℤ)) : ℕ) := by
        rw [h2z, hp]; push_cast; ring
      exact Int.ofNat.inj (mul_left_cancel₀ (by norm_num) hmatch)
  | negSucc n =>
    simp only [QAnalogue.jacobiTerm_negSucc, ← pow_mul, ← pow_add]
    congr 1
    have ht1 := two_mul_tri_nat n
    have ht2 := two_mul_tri_nat (n + 1)
    rw [show n + 1 + 1 = n + 2 from rfl] at ht2
    have h2nat : 2 * (2 * (n * (n + 1) / 2) + (n + 1) * (n + 2) / 2) =
        2 * (n * (n + 1)) + (n + 1) * (n + 2) := by linarith
    have h2z : (2 : ℤ) * ((2 * (n * (n + 1) / 2) + (n + 1) * (n + 2) / 2 : ℕ) : ℤ) =
        2 * ((n : ℤ) * ((n : ℤ) + 1)) + ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
      exact_mod_cast h2nat
    have hp := two_mul_natCast_pentagonal_neg (Int.negSucc n)
    have hmatch : (2 : ℤ) * (2 * (n * (n + 1) / 2) + (n + 1) * (n + 2) / 2 : ℕ) =
        (2 : ℤ) * (pentagonal (-Int.negSucc n) : ℕ) := by
      rw [h2z, hp, Int.negSucc_eq]; ring
    exact Int.ofNat.inj (mul_left_cancel₀ (by norm_num) hmatch)

private lemma unsignedPentagonalSeries_eq_tprod :
    unsignedPentagonalSeries =
      PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries ℤ) *
        (∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * n + 2))) *
        (∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * n + 1))) := by
  have hj := PowerSeries.jacobi_triple_product
    (a := (PowerSeries.X : PowerSeries ℤ) ^ 2) (b := (PowerSeries.X : PowerSeries ℤ))
    (by simp) (PowerSeries.constantCoeff_X (R := ℤ))
  have hx3 : (PowerSeries.X : PowerSeries ℤ) ^ 2 * PowerSeries.X = PowerSeries.X ^ 3 := by ring
  have hrhs : (∑' k : ℤ, QAnalogue.jacobiTerm ((PowerSeries.X : PowerSeries ℤ) ^ 2)
      PowerSeries.X k) = unsignedPentagonalSeries := by
    have hsum : (∑' k : ℤ, (PowerSeries.X : PowerSeries ℤ) ^ pentagonal (-k)) =
        unsignedPentagonalSeries :=
      ((Equiv.neg ℤ).hasSum_iff.mpr hasSum_unsignedPentagonalSeries).tsum_eq
    rw [← hsum]
    exact congrArg tsum (funext jacobiTerm_X_sq_X)
  have hl1 : (∏' n : ℕ, (1 - ((PowerSeries.X : PowerSeries ℤ) ^ 2 * PowerSeries.X) ^ (n + 1))) =
      PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries ℤ) := by
    rw [PowerSeries.expand_pentagonalSeries_eq_tprod]
    exact congrArg tprod (funext fun n ↦ by rw [hx3, ← pow_mul])
  have hl2 : (∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ 2 *
      (PowerSeries.X ^ 2 * PowerSeries.X) ^ n)) =
      ∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * n + 2)) :=
    congrArg tprod (funext fun n ↦ by rw [hx3, ← pow_mul, ← pow_add, add_comm 2])
  have hl3 : (∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) *
      (PowerSeries.X ^ 2 * PowerSeries.X) ^ n)) =
      ∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * n + 1)) :=
    congrArg tprod (funext fun n ↦ by rw [hx3, ← pow_mul, ← pow_succ'])
  rw [← hrhs, ← hj, hl1, hl2, hl3]

/-- Product identity
$(X; X^2)_\infty \sum_{k \in \mathbb{Z}} X^{P_5(k)} = \mathrm{expand}_3(\varphi(-X))$ over
$\mathbb{Z}$. -/
theorem oddProdSeries_mul_unsignedPentagonalSeries :
    oddProdSeries * unsignedPentagonalSeries =
      PowerSeries.expand 3 (NeZero.ne 3)
        (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ)) := by
  have hdvd1 : ∀ d : ℕ, ∃ B : ℕ, ∀ i : ℕ, B ≤ i →
      (PowerSeries.X : PowerSeries ℤ) ^ (d + 1) ∣ (1 + PowerSeries.X ^ (i + 1)) - 1 :=
    fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [add_sub_cancel_left]
      exact pow_dvd_pow _ (by omega)⟩
  have hsplit3 : (∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (n + 1))) =
      (∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * n + 1))) *
        (∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * n + 2))) *
        (∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * (n + 1)))) := by
    have h := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 3) hdvd1
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at h
    rw [h]
    congr 1
  have hmult : Multipliable fun n : ℕ ↦ (1 + (PowerSeries.X : PowerSeries ℤ) ^ (n + 1)) := by
    have hm := PowerSeries.multipliable_one_add_mul_pow
      (c := (PowerSeries.X : PowerSeries ℤ)) (q := (PowerSeries.X : PowerSeries ℤ))
      (PowerSeries.constantCoeff_X (R := ℤ))
    simpa only [← pow_succ'] using hm
  have hexp_add : PowerSeries.expand 3 (NeZero.ne 3)
      (∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (n + 1))) =
      ∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * (n + 1))) := by
    rw [PowerSeries.expand_tprod hmult]
    congr 1
    funext n
    rw [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
  have hexp_inv : (∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * (n + 1)))) *
      PowerSeries.expand 3 (NeZero.ne 3) oddProdSeries = 1 := by
    have h1 := congrArg (PowerSeries.expand 3 (NeZero.ne 3))
      (PowerSeries.tprod_one_add_succ_mul_tprod_one_sub_odd (R := ℤ))
    rw [map_mul, map_one, hexp_add] at h1
    exact h1
  have hrec : (∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (n + 1))) * oddProdSeries = 1 :=
    PowerSeries.tprod_one_add_succ_mul_tprod_one_sub_odd (R := ℤ)
  have hstep : oddProdSeries * unsignedPentagonalSeries *
      (∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * (n + 1)))) =
      PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries ℤ) := by
    calc
      oddProdSeries * unsignedPentagonalSeries *
          (∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * (n + 1))))
          = PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries ℤ) *
              (((∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * n + 1))) *
                (∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * n + 2))) *
                (∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * (n + 1))))) *
                oddProdSeries) := by
              rw [unsignedPentagonalSeries_eq_tprod]
              ring
      _ = PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries ℤ) := by
          rw [← hsplit3, hrec, mul_one]
  have hphi : oddProdSeries * PowerSeries.pentagonalSeries ℤ =
      PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ) := by
    have hp : PowerSeries.pentagonalSeries ℤ =
        oddProdSeries * PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) :=
      (PowerSeries.tprod_one_sub_odd_mul_expand_two (R := ℤ)).symm
    conv_lhs => rw [hp]
    rw [PowerSeries.rescale_neg_one_ramanujanPhi_eq_tprod]
    change oddProdSeries * (oddProdSeries * _) = oddProdSeries ^ 2 * _
    ring
  calc
    oddProdSeries * unsignedPentagonalSeries
        = oddProdSeries * unsignedPentagonalSeries *
            ((∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * (n + 1)))) *
              PowerSeries.expand 3 (NeZero.ne 3) oddProdSeries) := by rw [hexp_inv, mul_one]
    _ = (oddProdSeries * unsignedPentagonalSeries *
          (∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * (n + 1))))) *
          PowerSeries.expand 3 (NeZero.ne 3) oddProdSeries := by ring
    _ = PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.pentagonalSeries ℤ) *
          PowerSeries.expand 3 (NeZero.ne 3) oddProdSeries := by rw [hstep]
    _ = PowerSeries.expand 3 (NeZero.ne 3) (oddProdSeries * PowerSeries.pentagonalSeries ℤ) := by
        rw [← map_mul, mul_comm]
    _ = PowerSeries.expand 3 (NeZero.ne 3)
          (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ)) := by rw [hphi]

private lemma coeff_mul_tsum_int_one {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (f g : PowerSeries R) (e : ℤ → ℕ)
    (hg : HasSum (fun k : ℤ ↦ (PowerSeries.X : PowerSeries R) ^ e k) g)
    {n : ℕ} {B : ℤ} (hB : ∀ k : ℤ, B < |k| → n < e k) :
    PowerSeries.coeff n (f * g) =
      ∑ᶠ k : ℤ, Int.extendZero (fun m ↦ PowerSeries.coeff m f) ((n : ℤ) - e k) := by
  have hg' : HasSum (fun k : ℤ ↦ (1 : R) • (PowerSeries.X : PowerSeries R) ^ e k) g :=
    hg.congr_fun fun _ ↦ one_smul R _
  rw [← hg'.tsum_eq]
  simpa only [one_mul] using PowerSeries.coeff_mul_tsum_int f hg'.summable hB

/-- `HoldsCongruenceTwo 6` holds: for every $n \ge 1$,
$\sum_{k=-\infty}^{\infty} \sigma_{\mathrm{odd}}(n - P_5(k)) \equiv n \pmod 6$ if $n = P_5(j)$
and $\equiv 0 \pmod 6$ otherwise. -/
theorem holdsCongruenceTwo_six : HoldsCongruenceTwo 6 := by
  rw [holdsCongruenceTwo_iff]
  intro n _
  have hmod := modEq_coeff_sigOdd_mul_of_eq oddProdSeries_mul_unsignedPentagonalSeries
    (fun m ↦ by
      simpa using two_mul_dvd_coeff_X_mul_derivative_expand_rescale_phi (NeZero.ne 3) m) n
  have hcoeff :
      PowerSeries.coeff n (sigOddSeries * unsignedPentagonalSeries) =
        ∑' k : ℤ, sigOdd ((n : ℤ) - Nat.genPolygonal 5 k) := by
    have hts := coeff_mul_tsum_int_one sigOddSeries unsignedPentagonalSeries pentagonal
      hasSum_unsignedPentagonalSeries (n := n) (B := (n : ℤ) + 5) fun k hk ↦ by
        have hgt := genPolygonal_five_gt_of_notMem_Icc n (k := k)
          (fun h ↦ by have := abs_le.mpr (Finset.mem_Icc.mp h); omega)
        have hnat := natCast_pentagonal_eq_genPolygonal k
        omega
    rw [hts, tsum_sigOdd_sub_genPolygonal_eq_sum (by decide : 3 ≤ 5) n]
    rw [Int.finsum_eq_sum_Icc (a := -((n : ℤ) + 5)) (b := (n : ℤ) + 5)]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [natCast_pentagonal_eq_genPolygonal, extendZero_coeff_sigOddSeries]
    · intro k hk
      have hgt := genPolygonal_five_gt_of_notMem_Icc n hk
      rw [natCast_pentagonal_eq_genPolygonal, extendZero_coeff_sigOddSeries,
        sigOdd_of_nonpos (by omega)]
  refine ⟨summable_sigOdd_sub_genPolygonal (by decide : 3 ≤ 5) n, ?_, ?_⟩
  · rintro ⟨j, hj⟩
    have hnj : n = pentagonal j := by
      have := natCast_pentagonal_eq_genPolygonal j
      omega
    rw [hcoeff, hnj, coeff_unsignedPentagonalSeries_pentagonal, mul_one, ← hnj] at hmod
    exact hmod
  · intro hnot
    rw [hcoeff, coeff_unsignedPentagonalSeries_eq_zero hnot, mul_zero] at hmod
    exact hmod

private lemma holdsCongruenceTwo_of_dvd {a b : ℕ} (hab : a ∣ b) (hb : HoldsCongruenceTwo b) :
    HoldsCongruenceTwo a := by
  rw [holdsCongruenceTwo_iff] at hb ⊢
  intro n hn
  obtain ⟨hs, h1, h2⟩ := hb n hn
  have hdvd : (a : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr hab
  exact ⟨hs, fun h ↦ (h1 h).of_dvd hdvd, fun h ↦ (h2 h).of_dvd hdvd⟩

/-- `HoldsCongruenceTwo 3` holds by divisibility from `holdsCongruenceTwo_six`. -/
theorem holdsCongruenceTwo_three : HoldsCongruenceTwo 3 :=
  holdsCongruenceTwo_of_dvd (by decide : 3 ∣ 6) holdsCongruenceTwo_six

/-- `HoldsCongruenceTwo 2` holds by divisibility from `holdsCongruenceTwo_six`. -/
theorem holdsCongruenceTwo_two : HoldsCongruenceTwo 2 :=
  holdsCongruenceTwo_of_dvd (by decide : 2 ∣ 6) holdsCongruenceTwo_six

/-! ### Signed Pentagonal Series and `HoldsCongruenceThree` for $m \in \{4, 2\}$ -/

private lemma negOnePow_ceilHalf_neg_eq_genPolygonal_three (k : ℤ) :
    (Int.ceilHalf (-k)).negOnePow = Int.negOnePow (Nat.genPolygonal 3 (-k)) := by
  rw [Int.negOnePow_ceilHalf_neg_eq_negOnePow_mul_pentagonal, ← Int.negOnePow_add,
    Int.negOnePow_eq_iff, natCast_pentagonal_eq_genPolygonal]
  have h5 := Nat.two_mul_genPolygonal 5 k
  have h3 := Nat.two_mul_genPolygonal 3 (-k)
  push_cast at h5 h3
  have heq : k + Nat.genPolygonal 5 k - Nat.genPolygonal 3 (-k) = k * (k + 1) := by linarith
  rw [heq]
  exact Int.even_mul_succ_self k

/-- Product identity
$(X; X^2)_\infty \sum_{k \in \mathbb{Z}} (-1)^{P_3(-k)} X^{P_5(k)} =
\mathrm{expand}_2(\varphi(-X))$ over $\mathbb{Z}$. -/
theorem oddProdSeries_mul_signedPentagonalSeries :
    oddProdSeries * PowerSeries.signedPentagonalSeries ℤ =
      PowerSeries.expand 2 (NeZero.ne 2)
        (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ)) := by
  calc
    oddProdSeries * PowerSeries.signedPentagonalSeries ℤ
        = oddProdSeries *
            ((∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))) *
              PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ)) := by
          rw [PowerSeries.signedPentagonalSeries_def,
            ← PowerSeries.tprod_one_add_odd_mul_expand_two (R := ℤ)]
    _ = ((∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))) * oddProdSeries) *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) := by ring
    _ = (∏' n : ℕ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (4 * n + 2))) *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) := by
        rw [show (∏' n : ℕ, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))) * oddProdSeries =
            ∏' n : ℕ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (4 * n + 2)) from
          PowerSeries.tprod_one_add_odd_mul_tprod_one_sub_odd (R := ℤ)]
    _ = (∏' n : ℕ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (4 * n + 2))) *
          ((∏' n : ℕ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (4 * n + 2))) *
            PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries ℤ)) := by
        rw [← PowerSeries.tprod_one_sub_four_add_two_mul_expand_four (R := ℤ)]
    _ = (∏' n : ℕ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (4 * n + 2))) ^ 2 *
          PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries ℤ) := by ring
    _ = PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ)) := by
        rw [PowerSeries.expand_two_rescale_neg_one_ramanujanPhi_eq_tprod]

/-- `HoldsCongruenceThree 4` holds: for every $n \ge 1$,
$\sum_{k=-\infty}^{\infty} (-1)^{P_3(-k)} \sigma_{\mathrm{odd}}(n - P_5(k)) \equiv
(-1)^{P_3(-j)} n \pmod 4$ if $n = P_5(j)$ and $\equiv 0 \pmod 4$ otherwise. -/
theorem holdsCongruenceThree_four : HoldsCongruenceThree 4 := by
  rw [holdsCongruenceThree_iff]
  intro n _
  have hmod := modEq_coeff_sigOdd_mul_of_eq oddProdSeries_mul_signedPentagonalSeries
    (fun m ↦ by
      simpa using two_mul_dvd_coeff_X_mul_derivative_expand_rescale_phi (NeZero.ne 2) m) n
  have hcoeff :
      PowerSeries.coeff n (sigOddSeries * PowerSeries.signedPentagonalSeries ℤ) =
        ∑' k : ℤ, (Int.negOnePow (Nat.genPolygonal 3 (-k)) : ℤ) *
          sigOdd ((n : ℤ) - Nat.genPolygonal 5 k) := by
    rw [PowerSeries.coeff_mul_signedPentagonalSeries, ← finsum_comp_equiv (Equiv.neg ℤ),
      tsum_signed_sigOdd_sub_genPolygonal_five_eq_sum n]
    simp only [Equiv.neg_apply, neg_neg]
    rw [Int.finsum_eq_sum_Icc (a := -((n : ℤ) + 5)) (b := (n : ℤ) + 5)]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul, Int.cast_id, negOnePow_ceilHalf_neg_eq_genPolygonal_three,
        natCast_pentagonal_eq_genPolygonal, extendZero_coeff_sigOddSeries]
    · intro k hk
      have hgt := genPolygonal_five_gt_of_notMem_Icc n hk
      rw [natCast_pentagonal_eq_genPolygonal, extendZero_coeff_sigOddSeries,
        sigOdd_of_nonpos (by omega), smul_zero]
  refine ⟨summable_signed_sigOdd_sub_genPolygonal_five n, ?_, ?_⟩
  · intro j hj
    have hnj : n = pentagonal j := by
      have := natCast_pentagonal_eq_genPolygonal j
      omega
    have hcs : PowerSeries.coeff n (PowerSeries.signedPentagonalSeries ℤ) =
        (Int.negOnePow (Nat.genPolygonal 3 (-j)) : ℤ) := by
      rw [hnj, PowerSeries.coeff_signedPentagonalSeries_pentagonal,
        negOnePow_ceilHalf_neg_eq_genPolygonal_three, Int.cast_id]
    rw [hcoeff, hcs, mul_comm (n : ℤ)] at hmod
    exact hmod
  · intro hnot
    have hnr : n ∉ Set.range pentagonal := by
      rintro ⟨j, rfl⟩
      exact hnot ⟨j, natCast_pentagonal_eq_genPolygonal j⟩
    rw [hcoeff, PowerSeries.coeff_signedPentagonalSeries_eq_zero ℤ hnr, mul_zero] at hmod
    exact hmod

private lemma holdsCongruenceThree_of_dvd {a b : ℕ} (hab : a ∣ b)
    (hb : HoldsCongruenceThree b) : HoldsCongruenceThree a := by
  rw [holdsCongruenceThree_iff] at hb ⊢
  intro n hn
  obtain ⟨hs, h1, h2⟩ := hb n hn
  have hdvd : (a : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr hab
  exact ⟨hs, fun j hj ↦ (h1 j hj).of_dvd hdvd, fun h ↦ (h2 h).of_dvd hdvd⟩

/-- `HoldsCongruenceThree 2` holds by divisibility from `holdsCongruenceThree_four`. -/
theorem holdsCongruenceThree_two : HoldsCongruenceThree 2 :=
  holdsCongruenceThree_of_dvd (by decide : 2 ∣ 4) holdsCongruenceThree_four

end Papers.arxiv_2107_07637
