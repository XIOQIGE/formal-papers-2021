module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Uday Kiran, "An Algebraic Approach to
   q-Partial Fractions and Sylvester Denumerants", arXiv:2104.10989,
   https://arxiv.org/abs/2104.10989, DOI: https://doi.org/10.1007/s11139-022-00595-z. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius
public import Papers.arxiv_2104_10989.QPartialFraction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sylvester Denumerants and Explicit $q$-Partial Fraction Representations

Formalizes Sylvester denumerants `d(t; A)` and their generating functions (`(\ref{gen_fun})`),
the general rational generating series `ratGenSeries`/`ratGenCoeff`, the generating function
equality `(\ref{transformed_new})`, the explicit $q$-partial fraction representation of
denumerants (`Section 5.1`, `(\ref{denum})`), and the worked example `\{9, 17, 31\}`.

## Main declarations

- `denumerant`, `denumerant_eq_finset_card`, `denumerant_eq_natCard`,
  `denumerant_generating_function`.
- `ratGenSeries`, `ratGenCoeff`, `ratGenCoeff_eq_denumerant`, `ratGenCoeff_eq_qpf_sum`.
- `qpfCoeff_one_eq`, `denumerant_coprime_eq`.
- `example_9_17_31_fPoly_sum`, `example_9_17_31_qpfCoeff`.

## Source correspondence (`main.tex`)

- Introduction (`(\ref{gen_fun})`, `(\ref{transformed_new})`, lines 96--125): `denumerant`,
  `denumerant_eq_finset_card`, `denumerant_eq_natCard`, `denumerant_generating_function`,
  `ratGenCoeff_eq_denumerant`.
- Section 5.1 (`(\ref{denum})`, lines 979--1045): `ratGenCoeff_eq_qpf_sum`, `qpfCoeff_one_eq`,
  `denumerant_coprime_eq`, `example_9_17_31_fPoly_sum`, `example_9_17_31_qpfCoeff`.
-/

public section

namespace Papers.arxiv_2104_10989

open scoped Papers.arxiv_2104_10989 Polynomial

private lemma one_sub_X_ne_zero {K : Type*} [Field K] : (1 - Polynomial.X : K[X]) ≠ 0 := fun h ↦ by
  have hc := congrArg (Polynomial.eval (0 : K)) h; simp at hc

private lemma degree_one_sub_X_pow_poly {K : Type*} [Field K] {b : ℕ} (hb : 1 ≤ b) :
    (1 - Polynomial.X ^ b : K[X]).degree = (b : WithBot ℕ) := by
  rw [sub_eq_add_neg, add_comm, Polynomial.degree_add_eq_left_of_degree_lt (by
    rw [Polynomial.degree_neg, Polynomial.degree_X_pow, Polynomial.degree_one]
    exact WithBot.coe_lt_coe.mpr hb), Polynomial.degree_neg, Polynomial.degree_X_pow]

private lemma one_sub_X_pow_ne_zero {K : Type*} [Field K] {b : ℕ} (hb : 1 ≤ b) :
    (1 - Polynomial.X ^ b : K[X]) ≠ 0 := fun h ↦ by
  have hd := degree_one_sub_X_pow_poly (K := K) hb
  rw [h, Polynomial.degree_zero] at hd; exact WithBot.bot_ne_coe hd

private lemma coe_ps_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) :
    ((∑ i ∈ s, f i : ℚ[X]) : PowerSeries ℚ) = ∑ i ∈ s, (f i : PowerSeries ℚ) :=
  map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) f s

private lemma coe_ps_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) :
    ((∏ i ∈ s, f i : ℚ[X]) : PowerSeries ℚ) = ∏ i ∈ s, (f i : PowerSeries ℚ) :=
  map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) f s

/-! ### Section 4: Sylvester Denumerants and Section 5.1 Representation -/

section DenumerantSection

open scoped Polynomial

/-- Sylvester's denumerant `d(t; A)`: the number of nonnegative integer tuples `x : Fin r → ℕ`
satisfying `∑ i, x i * A i = t`, defined as `Nat.denumerant A (t : ℤ)`. -/
noncomputable abbrev denumerant {r : ℕ} (t : ℕ) (A : Fin r → ℕ) : ℕ :=
  Nat.denumerant A (t : ℤ)

private lemma bound_of_sum_mul_eq {r t : ℕ} {A x : Fin r → ℕ} (hA : ∀ i, 1 ≤ A i)
    (hsum : ∑ i, x i * A i = t) (i : Fin r) : x i ∈ Finset.range (t + 1) := by
  rw [Finset.mem_range]
  have h1 : x i ≤ x i * A i := Nat.le_mul_of_pos_right _ (hA i)
  have h2 := Finset.single_le_sum (f := fun j ↦ x j * A j) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)
  omega

private lemma sum_coinRep_iff {r t : ℕ} {A x : Fin r → ℕ} :
    (∑ i, (A i : ℤ) * (x i : ℤ) = (t : ℤ)) ↔ ∑ i, x i * A i = t := by
  rw [show (∑ i, (A i : ℤ) * (x i : ℤ)) = ((∑ i, x i * A i : ℕ) : ℤ) by
    push_cast; simp_rw [mul_comm]]
  exact Int.natCast_inj

/-- Bounding-box `Finset` cardinality characterization of `denumerant` when `1 ≤ A i`. -/
theorem denumerant_eq_finset_card {r : ℕ} (t : ℕ) (A : Fin r → ℕ) (hA : ∀ i, 1 ≤ A i) :
    denumerant t A =
      (Finset.filter (fun x : Fin r → ℕ ↦ ∑ i, x i * A i = t)
        (Fintype.piFinset fun _ ↦ Finset.range (t + 1))).card := by
  classical
  have hfin := Nat.finite_coinRepSet (fun i ↦ hA i) (t : ℤ)
  let instFin : Fintype ↑(Nat.coinRepSet A (t : ℤ)) := hfin.fintype
  dsimp only [denumerant]
  rw [Nat.denumerant_def, Set.ncard_eq_toFinset_card']
  congr 1
  ext x
  simp only [Set.mem_toFinset, Nat.mem_coinRepSet_iff, Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨fun hx ↦ let hx' := sum_coinRep_iff.mp hx; ⟨fun i ↦ bound_of_sum_mul_eq hA hx' i, hx'⟩,
    fun ⟨_, hx⟩ ↦ sum_coinRep_iff.mpr hx⟩

/-- When all parts `A i` are positive (`1 ≤ A i`), `denumerant t A` equals the unrestricted
cardinality `Nat.card {x : Fin r → ℕ // ∑ i, x i * A i = t}`. -/
theorem denumerant_eq_natCard {r : ℕ} (t : ℕ) (A : Fin r → ℕ) (hA : ∀ i, 1 ≤ A i) :
    denumerant t A = Nat.card {x : Fin r → ℕ // ∑ i, x i * A i = t} := by
  have hfin := Nat.finite_coinRepSet (fun i ↦ hA i) (t : ℤ)
  let instFin : Fintype ↑(Nat.coinRepSet A (t : ℤ)) := hfin.fintype
  dsimp only [denumerant]
  rw [Nat.denumerant_def, Set.ncard_eq_toFinset_card', ← Fintype.card_coe,
    ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun x ↦
        ⟨x.1, sum_coinRep_iff.mp (Nat.mem_coinRepSet_iff.mp (Set.mem_toFinset.mp x.2))⟩
      invFun := fun x ↦
        ⟨x.1, Set.mem_toFinset.mpr (Nat.mem_coinRepSet_iff.mpr (sum_coinRep_iff.mpr x.2))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- **Generating function of Sylvester's denumerant**: when `∀ i, 1 ≤ A i`,
`(∑ t, d(t; A) X^t) * ∏ i, (1 - X^{A i}) = 1` in `PowerSeries ℚ`. -/
theorem denumerant_generating_function {r : ℕ} (A : Fin r → ℕ) (hA : ∀ i, 1 ≤ A i) :
    (PowerSeries.mk fun t ↦ (denumerant t A : ℚ)) * ∏ i, (1 - PowerSeries.X ^ A i) = 1 := by
  have h := Nat.prod_one_sub_X_pow_mul_denumerantSeries ℚ (fun i ↦ hA i)
  rw [mul_comm, Nat.denumerantSeries_def] at h
  exact h

/-- Formal power series expansion of `p(X) / ((1 - X)^m * ∏ j, (1 - X^{n_j})^{r_j})`. -/
noncomputable def ratGenSeries {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X]) : PowerSeries ℚ :=
  (p : PowerSeries ℚ) * ((1 - PowerSeries.X) ^ m * ∏ j, (1 - PowerSeries.X ^ n j) ^ r j)⁻¹

/-- Unfolding identity for `ratGenSeries`. -/
theorem ratGenSeries_def {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X]) :
    ratGenSeries n r m p =
      (p : PowerSeries ℚ) *
        ((1 - PowerSeries.X) ^ m * ∏ j, (1 - PowerSeries.X ^ n j) ^ r j)⁻¹ := by rfl

/-- The `t`-th power series coefficient of `ratGenSeries n r m p`. -/
noncomputable def ratGenCoeff {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X]) (t : ℕ) : ℚ :=
  PowerSeries.coeff t (ratGenSeries n r m p)

/-- Unfolding identity for `ratGenCoeff`. -/
theorem ratGenCoeff_def {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X]) (t : ℕ) :
    ratGenCoeff n r m p t = PowerSeries.coeff t (ratGenSeries n r m p) := by rfl

private lemma constantCoeff_one_sub_X_pow {b : ℕ} (hb : 1 ≤ b) :
    PowerSeries.constantCoeff (1 - PowerSeries.X ^ b : PowerSeries ℚ) = 1 := by
  rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_X_pow, ite_eq_right (by omega), sub_zero]

private lemma constantCoeff_denom_ne_zero {k : ℕ} (n r : Fin k → ℕ) (m : ℕ)
    (hn : ∀ j, 1 ≤ n j) :
    PowerSeries.constantCoeff
      ((1 - PowerSeries.X : PowerSeries ℚ) ^ m * ∏ j, (1 - PowerSeries.X ^ n j) ^ r j) ≠ 0 := by
  rw [map_mul, map_pow, map_prod]
  have h1 : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries ℚ) = 1 := by simp
  have h2 : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      PowerSeries.constantCoeff ((1 - PowerSeries.X ^ n j : PowerSeries ℚ) ^ r j) = 1 :=
    fun j _ ↦ by rw [map_pow, constantCoeff_one_sub_X_pow (hn j), one_pow]
  rw [h1, one_pow, Finset.prod_eq_one h2, one_mul]; exact one_ne_zero

/-- **Generating function equality (Eq. `transformed_new`)**: if
`p(X) / ((1 - X)^m ∏ (1 - X^{n_j})^{r_j}) = 1 / ∏ (1 - X^{A_i})` in `RatFunc ℚ`, then
`ratGenCoeff n r m p t = d(t; A)` for all `t`. -/
theorem ratGenCoeff_eq_denumerant {k rA : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X])
    (A : Fin rA → ℕ) (hn : ∀ j, 1 ≤ n j) (hA : ∀ i, 1 ≤ A i)
    (heq : algebraMap ℚ[X] (RatFunc ℚ) p /
        ((1 - RatFunc.X) ^ m * ∏ j, (1 - RatFunc.X ^ n j) ^ r j) =
      1 / ∏ i, (1 - RatFunc.X ^ A i)) (t : ℕ) :
    ratGenCoeff n r m p t = (denumerant t A : ℚ) := by
  let D1 : ℚ[X] := (1 - Polynomial.X) ^ m * ∏ j, (1 - Polynomial.X ^ n j) ^ r j
  let D2 : ℚ[X] := ∏ i, (1 - Polynomial.X ^ A i)
  have hD1_ne : algebraMap ℚ[X] (RatFunc ℚ) D1 ≠ 0 :=
    RatFunc.algebraMap_ne_zero (mul_ne_zero (pow_ne_zero _ one_sub_X_ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (one_sub_X_pow_ne_zero (hn j))))
  have hD2_ne : algebraMap ℚ[X] (RatFunc ℚ) D2 ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ one_sub_X_pow_ne_zero (hA i))
  have hD1_rf : algebraMap ℚ[X] (RatFunc ℚ) D1 =
      (1 - RatFunc.X) ^ m * ∏ j, (1 - RatFunc.X ^ n j) ^ r j := by
    simp [D1, map_mul, map_pow, map_sub, map_one, map_prod, RatFunc.algebraMap_X]
  have hD2_rf : algebraMap ℚ[X] (RatFunc ℚ) D2 = ∏ i, (1 - RatFunc.X ^ A i) := by
    simp [D2, map_prod, map_sub, map_one, map_pow, RatFunc.algebraMap_X]
  rw [← hD1_rf, ← hD2_rf, div_eq_div_iff hD1_ne hD2_ne, one_mul, ← map_mul] at heq
  have hps : (p : PowerSeries ℚ) * (D2 : PowerSeries ℚ) = (D1 : PowerSeries ℚ) := by
    exact_mod_cast RatFunc.algebraMap_injective ℚ heq
  have hD1_ps : (D1 : PowerSeries ℚ) =
      (1 - PowerSeries.X) ^ m * ∏ j, (1 - PowerSeries.X ^ n j) ^ r j := by
    simp only [D1, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X, coe_ps_prod]
  have hD2_ps : (D2 : PowerSeries ℚ) = ∏ i, (1 - PowerSeries.X ^ A i) := by
    simp only [D2, coe_ps_prod, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X]
  have hgen := denumerant_generating_function A hA; rw [← hD2_ps] at hgen
  have hseries : ratGenSeries n r m p = PowerSeries.mk fun u ↦ (denumerant u A : ℚ) := by
    rw [ratGenSeries_def, ← hD1_ps]
    calc (p : PowerSeries ℚ) * (D1 : PowerSeries ℚ)⁻¹
        = (PowerSeries.mk fun u ↦ (denumerant u A : ℚ)) * (D2 : PowerSeries ℚ) *
            (p : PowerSeries ℚ) * (D1 : PowerSeries ℚ)⁻¹ := by rw [hgen, one_mul]
      _ = (PowerSeries.mk fun u ↦ (denumerant u A : ℚ)) *
            ((D1 : PowerSeries ℚ) * (D1 : PowerSeries ℚ)⁻¹) := by rw [← hps]; ring
      _ = PowerSeries.mk fun u ↦ (denumerant u A : ℚ) := by
            rw [PowerSeries.mul_inv_cancel _
              (hD1_ps ▸ constantCoeff_denom_ne_zero n r m hn), mul_one]
  rw [ratGenCoeff_def, hseries, PowerSeries.coeff_mk]

private lemma coeff_poly_mul_inv_one_sub_X_pow_pow {b l : ℕ} (hb : 1 ≤ b) (hl : 1 ≤ l)
    (h : ℚ[X]) (hh : h.degree < (b : WithBot ℕ)) (t : ℕ) :
    PowerSeries.coeff t ((h : PowerSeries ℚ) * ((1 - PowerSeries.X ^ b : PowerSeries ℚ) ^ l)⁻¹) =
      ((t / b + l - 1).choose (l - 1) : ℚ) * h.coeff (t % b) := by
  rw [PowerSeries.coeff_mul]
  have hsub : (t % b, b * (t / b)) ∈ Finset.antidiagonal t := by
    rw [Finset.mem_antidiagonal, add_comm]; exact Nat.div_add_mod t b
  rw [Finset.sum_eq_single (t % b, b * (t / b))]
  · rw [Polynomial.coeff_coe, coeff_inv_one_sub_X_pow_pow hb hl,
      ite_eq_left (dvd_mul_right b (t / b)), Nat.mul_div_cancel_left _ hb, mul_comm]
  · intro xy hxy hne
    rw [Finset.mem_antidiagonal] at hxy
    rw [Polynomial.coeff_coe, coeff_inv_one_sub_X_pow_pow hb hl]
    split_ifs with hdvd
    · by_cases hlt : xy.1 < b
      · obtain ⟨q, hq⟩ := hdvd
        have h1 : xy.1 = t % b := by
          rw [← hxy, hq, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        have h2 : xy.2 = b * (t / b) := by have := Nat.div_add_mod t b; omega
        exact absurd (Prod.ext h1 h2) hne
      · push Not at hlt
        rw [Polynomial.coeff_eq_zero_of_degree_lt (hh.trans_le (WithBot.coe_le_coe.mpr hlt)),
          zero_mul]
    · rw [mul_zero]
  · intro hnot; exact absurd hsub hnot

/-- **Section 5.1 explicit denumerant representation (`main.tex`, line 982)**: the `t`-th
coefficient of `p(X) / ((1 - X)^m ∏ (1 - X^{n_j})^{r_j})` equals the polynomial-part binomial
sum plus the piecewise-periodic sub-wave sum. -/
theorem ratGenCoeff_eq_qpf_sum {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X])
    (hn : ∀ j, 2 ≤ n j) (hr : ∀ j, 1 ≤ r j)
    (hcop : Pairwise fun i j ↦ Nat.Coprime (n i) (n j))
    (hdeg : p.degree < ((m + ∑ j, r j * n j : ℕ) : WithBot ℕ)) (t : ℕ) :
    ratGenCoeff n r m p t =
      ∑ j ∈ Finset.range (m + ∑ l, r l),
        qpfCoeff n r p j * ((t + (m + ∑ l, r l) - j - 1).choose t : ℚ) +
      ∑ j, ∑ i ∈ Finset.range (r j),
        ((t / n j + r j - i - 1).choose (r j - i - 1) : ℚ) *
          (qpfWaveSubPoly n r m p j i).coeff (t % n j) := by
  set s := ∑ l, r l
  let D : ℚ[X] := (1 - Polynomial.X) ^ m * ∏ j, (1 - Polynomial.X ^ n j) ^ r j
  have hD_ps : (D : PowerSeries ℚ) =
      (1 - PowerSeries.X) ^ m * ∏ j, (1 - PowerSeries.X ^ n j) ^ r j := by
    simp only [D, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X, coe_ps_prod]
  have hD_rf : algebraMap ℚ[X] (RatFunc ℚ) D =
      (1 - RatFunc.X) ^ m * ∏ j, (1 - RatFunc.X ^ n j) ^ r j := by
    simp [D, map_mul, map_pow, map_sub, map_one, map_prod, RatFunc.algebraMap_X]
  have hD_ne : algebraMap ℚ[X] (RatFunc ℚ) D ≠ 0 :=
    RatFunc.algebraMap_ne_zero (mul_ne_zero (pow_ne_zero _ one_sub_X_ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦
        pow_ne_zero _ (one_sub_X_pow_ne_zero (by have := hn j; omega))))
  have hD_factor : D = (1 - Polynomial.X) ^ (m + s) * ∏ j, psiPoly ℚ (n j) ^ r j := by
    dsimp only [D]
    simp_rw [show ∀ j : Fin k, (1 - Polynomial.X ^ n j : ℚ[X]) ^ r j =
      (1 - Polynomial.X) ^ r j * psiPoly ℚ (n j) ^ r j from
      fun j ↦ by rw [← one_sub_X_mul_psiPoly, mul_pow]]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← pow_add]
  have hqpf := congrArg (· * algebraMap ℚ[X] (RatFunc ℚ) D)
    (qpf_decomposition_second n r m p hn hr hcop hdeg)
  rw [← hD_rf, div_mul_cancel₀ _ hD_ne, add_mul, Finset.sum_mul, Finset.sum_mul] at hqpf
  let U : ℕ → ℚ[X] := fun j ↦ (1 - Polynomial.X) ^ j * ∏ l, psiPoly ℚ (n l) ^ r l
  let V : Fin k → ℕ → ℚ[X] := fun j i ↦
    (1 - Polynomial.X) ^ m * (1 - Polynomial.X ^ n j) ^ i *
      ∏ l ∈ Finset.univ.erase j, (1 - Polynomial.X ^ n l) ^ r l
  have hDU : ∀ j ∈ Finset.range (m + s), D = (1 - Polynomial.X) ^ (m + s - j) * U j := fun j hj ↦ by
    rw [Finset.mem_range] at hj
    dsimp only [U]; rw [hD_factor, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hDV : ∀ (j : Fin k), ∀ i ∈ Finset.range (r j),
      D = (1 - Polynomial.X ^ n j) ^ (r j - i) * V j i := fun j i hi ↦ by
    rw [Finset.mem_range] at hi
    dsimp only [D, V]
    rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ (1 - Polynomial.X ^ n l : ℚ[X]) ^ r l)
      (Finset.mem_univ j), show (1 - Polynomial.X ^ n j : ℚ[X]) ^ r j =
      (1 - Polynomial.X ^ n j) ^ (r j - i) * (1 - Polynomial.X ^ n j) ^ i by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]]; ring
  have hpoly_eq : p = ∑ j ∈ Finset.range (m + s), Polynomial.C (qpfCoeff n r p j) * U j +
      ∑ j, ∑ i ∈ Finset.range (r j), qpfWaveSubPoly n r m p j i * V j i := by
    apply RatFunc.algebraMap_injective ℚ
    rw [hqpf, map_add, map_sum, map_sum]; congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hDU j hj, map_mul (algebraMap ℚ[X] (RatFunc ℚ)), map_pow, map_sub, map_one,
        RatFunc.algebraMap_X]
      have hne : (1 - RatFunc.X : RatFunc ℚ) ^ (m + s - j) ≠ 0 := pow_ne_zero _ (by
        simpa [map_sub, map_one, RatFunc.algebraMap_X] using
          RatFunc.algebraMap_ne_zero (one_sub_X_ne_zero (K := ℚ)))
      rw [← mul_assoc, div_mul_cancel₀ _ hne]
      simp only [U, map_mul, RatFunc.algebraMap_C]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hDV j i hi, map_mul (algebraMap ℚ[X] (RatFunc ℚ)), map_pow, map_sub, map_one, map_pow,
        RatFunc.algebraMap_X]
      have hne : (1 - RatFunc.X ^ n j : RatFunc ℚ) ^ (r j - i) ≠ 0 := pow_ne_zero _ (by
        simpa [map_sub, map_one, map_pow, RatFunc.algebraMap_X] using
          RatFunc.algebraMap_ne_zero (one_sub_X_pow_ne_zero (K := ℚ) (by have := hn j; omega)))
      rw [← mul_assoc, div_mul_cancel₀ _ hne]
      simp only [V, map_mul]
  let S_rhs : PowerSeries ℚ :=
    ∑ j ∈ Finset.range (m + s),
      PowerSeries.C (qpfCoeff n r p j) * ((1 - PowerSeries.X : PowerSeries ℚ) ^ (m + s - j))⁻¹ +
    ∑ j, ∑ i ∈ Finset.range (r j),
      (qpfWaveSubPoly n r m p j i : PowerSeries ℚ) *
        ((1 - PowerSeries.X ^ n j : PowerSeries ℚ) ^ (r j - i))⁻¹
  have hS_mul : S_rhs * (D : PowerSeries ℚ) = (p : PowerSeries ℚ) := by
    dsimp only [S_rhs]; rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    have hp_ps : (p : PowerSeries ℚ) =
        ∑ j ∈ Finset.range (m + s), PowerSeries.C (qpfCoeff n r p j) * (U j : PowerSeries ℚ) +
        ∑ j, ∑ i ∈ Finset.range (r j),
          (qpfWaveSubPoly n r m p j i : PowerSeries ℚ) * (V j i : PowerSeries ℚ) := by
      conv_lhs => rw [hpoly_eq]
      simp only [Polynomial.coe_add, coe_ps_sum, Polynomial.coe_mul, Polynomial.coe_C]
    rw [hp_ps]; congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hD_j : (D : PowerSeries ℚ) =
          (1 - PowerSeries.X) ^ (m + s - j) * (U j : PowerSeries ℚ) := by
        rw [hDU j hj]; simp [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
          Polynomial.coe_one, Polynomial.coe_X]
      rw [hD_j, mul_assoc, ← mul_assoc _ ((1 - PowerSeries.X) ^ (m + s - j)),
        PowerSeries.inv_mul_cancel _ (by rw [map_pow]; simp), one_mul]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hD_ji : (D : PowerSeries ℚ) =
          (1 - PowerSeries.X ^ n j) ^ (r j - i) * (V j i : PowerSeries ℚ) := by
        rw [hDV j i hi]; simp [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
          Polynomial.coe_one, Polynomial.coe_X]
      rw [hD_ji, mul_assoc, ← mul_assoc _ ((1 - PowerSeries.X ^ n j) ^ (r j - i)),
        PowerSeries.inv_mul_cancel _ (by
          rw [map_pow, constantCoeff_one_sub_X_pow (by have := hn j; omega), one_pow]
          exact one_ne_zero), one_mul]
  have hS_eq : ratGenSeries n r m p = S_rhs := by
    rw [ratGenSeries_def, ← hD_ps, ← hS_mul, mul_assoc,
      PowerSeries.mul_inv_cancel _
        (hD_ps ▸ constantCoeff_denom_ne_zero n r m (fun j ↦ by have := hn j; omega)), mul_one]
  rw [ratGenCoeff_def, hS_eq]; dsimp only [S_rhs]; rw [map_add, map_sum, map_sum]; congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; rw [PowerSeries.coeff_C_mul]
    have hc := coeff_inv_one_sub_X_pow_pow (K := ℚ) (b := 1) (l := m + s - j) le_rfl (by omega) t
    simp only [pow_one, one_dvd, ↓reduceIte, Nat.div_one] at hc; rw [hc]
    congr 2
    have hch : (t + (m + s - j) - 1).choose (m + s - j - 1) = (t + (m + s) - j - 1).choose t := by
      have h1 : t + (m + s - j) - 1 = t + (m + s) - j - 1 := by omega
      rw [h1]
      exact Nat.choose_symm_of_eq_add (n := t + (m + s) - j - 1) (a := m + s - j - 1) (b := t)
        (by omega)
    exact_mod_cast hch
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [coeff_poly_mul_inv_one_sub_X_pow_pow (by have := hn j; omega) (by omega)
      (qpfWaveSubPoly n r m p j i) (degree_qpfWaveSubPoly_lt n r m p j i (hn j)) t,
      show t / n j + (r j - i) - 1 = t / n j + r j - i - 1 by omega]

/-- For `p = 1` and `r = fun _ ↦ 1`, `qpfCoeff` reduces to the product of `f_j^{(n_l)}(1)`
evaluations (Section 5.1, line 989). -/
theorem qpfCoeff_one_eq {k : ℕ} (n : Fin k → ℕ) (hn : ∀ j, 1 ≤ n j) (j : ℕ) :
    qpfCoeff n (fun _ ↦ 1) 1 j =
      (∏ l, (n l : ℚ))⁻¹ * ∑ i : {f : Fin k → ℕ // ∑ l, f l = j},
        ∏ l, (fPoly (n l) (i.1 l)).eval 1 := by
  rw [qpfCoeff_def]; simp only [pow_one]; rw [mul_assoc]; congr 1; rw [Finset.mul_sum]
  have hzero_deriv : ∀ a : ℕ, (Polynomial.derivative^[a] (1 : ℚ[X])).eval 1 =
      if a = 0 then 1 else 0 := fun a ↦ by
    cases a with
    | zero => simp
    | succ a =>
      have h0 : ∀ r : ℕ, Polynomial.derivative^[r] (0 : ℚ[X]) = 0 := Nat.rec rfl fun _ ih ↦ by
        rw [Function.iterate_succ_apply, Polynomial.derivative_zero, ih]
      rw [Function.iterate_succ_apply, Polynomial.derivative_one, h0, Polynomial.eval_zero]; simp
  refine Finset.sum_bij_ne_zero (fun i _ hi ↦ ⟨fun l ↦ i.1 l.succ, ?_⟩)
    (fun _ _ _ ↦ Finset.mem_univ _) (fun i₁ _ hi₁ i₂ _ hi₂ h ↦ ?_) (fun f _ hfne ↦ ?_)
    (fun i _ hi ↦ ?_)
  · have hi0 : i.1 0 = 0 := by by_contra hne; simp [hzero_deriv, hne] at hi
    have hsum := i.2; rw [Fin.sum_univ_succ, hi0, zero_add] at hsum; exact hsum
  · have hi₁0 : i₁.1 0 = 0 := by by_contra hne; simp [hzero_deriv, hne] at hi₁
    have hi₂0 : i₂.1 0 = 0 := by by_contra hne; simp [hzero_deriv, hne] at hi₂
    apply Subtype.ext; ext x
    cases x using Fin.cases with
    | zero => rw [hi₁0, hi₂0]
    | succ l => exact congrFun (congrArg Subtype.val h) l
  · refine ⟨⟨Fin.cons 0 f.1, by rw [Fin.sum_univ_succ]; simp [f.2]⟩, Finset.mem_univ _, ?_,
      Subtype.ext (funext fun l ↦ by simp)⟩
    intro h0
    have hval : (-1 : ℚ) ^ j * (1 * ∏ l, recipDegBernoulliOrder 1 (n l) (f.1 l) /
        ((f.1 l).factorial : ℚ)) = 0 := by simpa using h0
    have hf : ∏ l, (fPoly (n l) (f.1 l)).eval 1 = 0 := by
      simp_rw [fPoly_eval_one (hn _)]
      rw [show ∏ l : Fin k, (-1 : ℚ) ^ f.1 l * recipDegBernoulli (n l) (f.1 l) /
          ((f.1 l).factorial : ℚ) = (-1 : ℚ) ^ (∑ l, f.1 l) * ∏ l,
          recipDegBernoulli (n l) (f.1 l) / ((f.1 l).factorial : ℚ) by
        rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun l _ ↦ by ring, f.2]
      simpa using hval
    exact hfne hf
  · have hi0 : i.1 0 = 0 := by by_contra hne; simp [hzero_deriv, hne] at hi
    have hsum : ∑ l : Fin k, i.1 l.succ = j := by
      have h := i.2; rw [Fin.sum_univ_succ, hi0, zero_add] at h; exact h
    conv_lhs =>
      rw [hi0, Function.iterate_zero_apply, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one,
        div_one, one_mul]
    simp_rw [recipDegBernoulliOrder_one_left, fPoly_eval_one (hn _)]
    rw [show (-1 : ℚ) ^ j = (-1 : ℚ) ^ (∑ l : Fin k, i.1 l.succ) by rw [hsum],
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ ↦ by ring

/-- **Coprime Sylvester denumerant formula (Section 5.1, Eq. `denum`)**: for `1 ≤ k` pairwise
coprime integers `n_1, ..., n_k ≥ 2`, `d(t; n_1, ..., n_k)` decomposes into a polynomial part of
degree `k - 1` (computed from `f_i^{(n_l)}(1)`) plus a `∏ n_l`-periodic wave sum. -/
theorem denumerant_coprime_eq {k : ℕ} (hk : 1 ≤ k) (n : Fin k → ℕ) (hn : ∀ j, 2 ≤ n j)
    (hcop : Pairwise fun i j ↦ Nat.Coprime (n i) (n j)) (t : ℕ) :
    (denumerant t n : ℚ) =
      ∑ j ∈ Finset.range k,
        ((∏ l, (n l : ℚ))⁻¹ * ∑ i : {f : Fin k → ℕ // ∑ l, f l = j},
          ∏ l, (fPoly (n l) (i.1 l)).eval 1) * ((t + k - j - 1).choose t : ℚ) +
      ∑ j, (qpfWavePoly n (fun _ ↦ 1) 0 1 j).coeff (t % n j) := by
  have h1 : ∀ j, 1 ≤ n j := fun j ↦ by have := hn j; omega
  have hden := ratGenCoeff_eq_denumerant n (fun _ ↦ 1) 0 1 n h1 h1 (by simp) t
  have hdeg : (1 : ℚ[X]).degree < ((0 + ∑ j : Fin k, 1 * n j : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_one, zero_add]
    refine Nat.cast_pos.mpr ?_
    have hle := Finset.single_le_sum (f := fun j : Fin k ↦ 1 * n j) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨0, hk⟩ : Fin k))
    have := hn ⟨0, hk⟩; simp only [one_mul] at hle ⊢; omega
  rw [← hden, ratGenCoeff_eq_qpf_sum n (fun _ ↦ 1) 0 1 hn (fun _ ↦ le_rfl) hcop hdeg t,
    show (0 + ∑ _l : Fin k, (1 : ℕ)) = k by simp]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [qpfCoeff_one_eq n h1 j]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.range_one, Finset.sum_singleton]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul,
      qpfWaveSubPoly_def, pow_zero, Nat.factorial_zero, div_one, Polynomial.C_1,
      one_apply_eq_self]
    have hdeg_j : (qpfWavePoly n (fun _ ↦ 1) 0 1 j).degree <
        (1 - Polynomial.X ^ n j : ℚ[X]).degree := by
      rw [degree_one_sub_X_pow_poly (h1 j)]
      simpa using degree_qpfWavePoly_lt n (fun _ ↦ 1) 0 1 j (hn j) le_rfl
    rw [(Polynomial.mod_eq_self_iff (one_sub_X_pow_ne_zero (h1 j))).mpr hdeg_j]

/-! ### Section 5: Worked Example `{9, 17, 31}` (`main.tex`, lines 1002--1045) -/

/-- Worked example `{9, 17, 31}`: `f_1^{(9)}(1) + f_1^{(17)}(1) + f_1^{(31)}(1) = 27`. -/
theorem example_9_17_31_fPoly_sum :
    (fPoly 9 1).eval 1 + (fPoly 17 1).eval 1 + (fPoly 31 1).eval 1 = 27 := by
  rw [fPoly_one_eval_one (by omega), fPoly_one_eval_one (by omega),
    fPoly_one_eval_one (by omega)]
  norm_num

/-- Worked example `{9, 17, 31}`: the polynomial-part coefficients satisfy
`c_0 = 1 / 4743` and `c_1 = 27 / 4743`. -/
theorem example_9_17_31_qpfCoeff :
    qpfCoeff ![9, 17, 31] (fun _ ↦ 1) 1 0 = 1 / 4743 ∧
      qpfCoeff ![9, 17, 31] (fun _ ↦ 1) 1 1 = 27 / 4743 := by
  have hn : ∀ j : Fin 3, 1 ≤ (![9, 17, 31] : Fin 3 → ℕ) j := fun j ↦ by fin_cases j <;> decide
  have hprod : (∏ l : Fin 3, ((![9, 17, 31] : Fin 3 → ℕ) l : ℚ)) = 4743 := by
    rw [Fin.prod_univ_three]; norm_num
  constructor
  · rw [qpfCoeff_one_eq _ hn 0, hprod]
    have h0 : ∑ i : {f : Fin 3 → ℕ // ∑ l, f l = 0},
        ∏ l : Fin 3, (fPoly (![9, 17, 31] l) (i.1 l)).eval 1 = 1 := by
      have hsub : ∀ i : {f : Fin 3 → ℕ // ∑ l, f l = 0}, i = ⟨fun _ ↦ 0, by simp⟩ := fun i ↦ by
        apply Subtype.ext; ext l
        have h := i.2; rw [Fin.sum_univ_three] at h; fin_cases l <;> dsimp <;> omega
      rw [Finset.sum_eq_single ⟨fun _ ↦ 0, by simp⟩ (fun b _ hb ↦ absurd (hsub b) hb)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    rw [h0]; norm_num
  · rw [qpfCoeff_one_eq _ hn 1, hprod]
    let e0 : {f : Fin 3 → ℕ // ∑ l, f l = 1} := ⟨![1, 0, 0], by decide⟩
    let e1 : {f : Fin 3 → ℕ // ∑ l, f l = 1} := ⟨![0, 1, 0], by decide⟩
    let e2 : {f : Fin 3 → ℕ // ∑ l, f l = 1} := ⟨![0, 0, 1], by decide⟩
    have huniv : (Finset.univ : Finset {f : Fin 3 → ℕ // ∑ l, f l = 1}) = {e0, e1, e2} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hx := x.2; rw [Fin.sum_univ_three] at hx
      by_cases h0 : x.1 0 = 1
      · left; apply Subtype.ext; ext l; fin_cases l <;> dsimp [e0] <;> omega
      · by_cases h1 : x.1 1 = 1
        · right; left; apply Subtype.ext; ext l; fin_cases l <;> dsimp [e1] <;> omega
        · right; right; apply Subtype.ext; ext l; fin_cases l <;> dsimp [e2] <;> omega
    have hne01 : e0 ≠ e1 := fun h ↦ by
      have := congrFun (congrArg Subtype.val h) 0; simp [e0, e1] at this
    have hne02 : e0 ≠ e2 := fun h ↦ by
      have := congrFun (congrArg Subtype.val h) 0; simp [e0, e2] at this
    have hne12 : e1 ≠ e2 := fun h ↦ by
      have := congrFun (congrArg Subtype.val h) 1; simp [e1, e2] at this
    rw [huniv, Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
      Finset.sum_singleton]
    simp only [e0, e1, e2, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, fPoly_zero_eval_one, mul_one,
      one_mul]
    rw [← add_assoc, example_9_17_31_fPoly_sum]; norm_num

/-- Polynomial `g_0(x) = 1 + 27 (1 - x)` from Example `{9, 17, 31}` (`main.tex`, line 1023). -/
noncomputable def exmp_9_17_31_g0 : ℚ[X] :=
  1 + 27 * (1 - Polynomial.X)

/-- Unfolding identity for `exmp_9_17_31_g0`. -/
theorem exmp_9_17_31_g0_def :
    exmp_9_17_31_g0 = 1 + 27 * (1 - Polynomial.X) := by rfl

/-- Polynomial `g_1(x)` from Example `{9, 17, 31}` (`main.tex`, line 1024). -/
noncomputable def exmp_9_17_31_g1 : ℚ[X] :=
  -2 - 6 * Polynomial.X - 3 * Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 -
    3 * Polynomial.X ^ 4 - 6 * Polynomial.X ^ 5 - 2 * Polynomial.X ^ 6

/-- Unfolding identity for `exmp_9_17_31_g1`. -/
theorem exmp_9_17_31_g1_def :
    exmp_9_17_31_g1 =
      -2 - 6 * Polynomial.X - 3 * Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 -
        3 * Polynomial.X ^ 4 - 6 * Polynomial.X ^ 5 - 2 * Polynomial.X ^ 6 := by rfl

/-- Polynomial `g_2(x)` from Example `{9, 17, 31}` (`main.tex`, line 1025). -/
noncomputable def exmp_9_17_31_g2 : ℚ[X] :=
  13 + 4 * Polynomial.X + 7 * Polynomial.X ^ 2 + 5 * Polynomial.X ^ 3 - 2 * Polynomial.X ^ 4 +
    3 * Polynomial.X ^ 5 + 3 * Polynomial.X ^ 6 - 2 * Polynomial.X ^ 7 + 5 * Polynomial.X ^ 8 +
    7 * Polynomial.X ^ 9 + 4 * Polynomial.X ^ 10 + 13 * Polynomial.X ^ 11 - Polynomial.X ^ 13 +
    10 * Polynomial.X ^ 14 - Polynomial.X ^ 15

/-- Unfolding identity for `exmp_9_17_31_g2`. -/
theorem exmp_9_17_31_g2_def :
    exmp_9_17_31_g2 =
      13 + 4 * Polynomial.X + 7 * Polynomial.X ^ 2 + 5 * Polynomial.X ^ 3 - 2 * Polynomial.X ^ 4 +
        3 * Polynomial.X ^ 5 + 3 * Polynomial.X ^ 6 - 2 * Polynomial.X ^ 7 + 5 * Polynomial.X ^ 8 +
        7 * Polynomial.X ^ 9 + 4 * Polynomial.X ^ 10 + 13 * Polynomial.X ^ 11 - Polynomial.X ^ 13 +
        10 * Polynomial.X ^ 14 - Polynomial.X ^ 15 := by rfl

/-- Polynomial `g_3(x)` from Example `{9, 17, 31}` (`main.tex`, lines 1026--1028). -/
noncomputable def exmp_9_17_31_g3 : ℚ[X] :=
  14 + 13 * Polynomial.X - 3 * Polynomial.X ^ 2 - 3 * Polynomial.X ^ 3 + 13 * Polynomial.X ^ 4 +
    14 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 7 - 11 * Polynomial.X ^ 8 + 23 * Polynomial.X ^ 9 +
    11 * Polynomial.X ^ 10 - 16 * Polynomial.X ^ 11 + 4 * Polynomial.X ^ 12 +
    9 * Polynomial.X ^ 13 - Polynomial.X ^ 14 + 5 * Polynomial.X ^ 15 - 4 * Polynomial.X ^ 16 +
    3 * Polynomial.X ^ 17 + 26 * Polynomial.X ^ 18 + 3 * Polynomial.X ^ 19 -
    4 * Polynomial.X ^ 20 + 5 * Polynomial.X ^ 21 - Polynomial.X ^ 22 + 9 * Polynomial.X ^ 23 +
    4 * Polynomial.X ^ 24 - 16 * Polynomial.X ^ 25 + 11 * Polynomial.X ^ 26 +
    23 * Polynomial.X ^ 27 - 11 * Polynomial.X ^ 28 + 2 * Polynomial.X ^ 29

/-- Unfolding identity for `exmp_9_17_31_g3`. -/
theorem exmp_9_17_31_g3_def :
    exmp_9_17_31_g3 =
      14 + 13 * Polynomial.X - 3 * Polynomial.X ^ 2 - 3 * Polynomial.X ^ 3 +
        13 * Polynomial.X ^ 4 + 14 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 7 -
        11 * Polynomial.X ^ 8 + 23 * Polynomial.X ^ 9 + 11 * Polynomial.X ^ 10 -
        16 * Polynomial.X ^ 11 + 4 * Polynomial.X ^ 12 + 9 * Polynomial.X ^ 13 -
        Polynomial.X ^ 14 + 5 * Polynomial.X ^ 15 - 4 * Polynomial.X ^ 16 +
        3 * Polynomial.X ^ 17 + 26 * Polynomial.X ^ 18 + 3 * Polynomial.X ^ 19 -
        4 * Polynomial.X ^ 20 + 5 * Polynomial.X ^ 21 - Polynomial.X ^ 22 +
        9 * Polynomial.X ^ 23 + 4 * Polynomial.X ^ 24 - 16 * Polynomial.X ^ 25 +
        11 * Polynomial.X ^ 26 + 23 * Polynomial.X ^ 27 - 11 * Polynomial.X ^ 28 +
        2 * Polynomial.X ^ 29 := by rfl

private lemma exmp_9_17_31_poly_identity :
    Polynomial.C (1 / 4743 : ℚ) * exmp_9_17_31_g0 *
        ((1 - Polynomial.X ^ 9) * (1 - Polynomial.X ^ 17) * (1 - Polynomial.X ^ 31)) +
      Polynomial.C (1 / 9 : ℚ) * exmp_9_17_31_g1 *
        ((1 - Polynomial.X) ^ 3 * (1 - Polynomial.X ^ 17) * (1 - Polynomial.X ^ 31)) +
      Polynomial.C (1 / 17 : ℚ) * exmp_9_17_31_g2 *
        ((1 - Polynomial.X) ^ 3 * (1 - Polynomial.X ^ 9) * (1 - Polynomial.X ^ 31)) +
      Polynomial.C (1 / 31 : ℚ) * exmp_9_17_31_g3 *
        ((1 - Polynomial.X) ^ 3 * (1 - Polynomial.X ^ 9) * (1 - Polynomial.X ^ 17)) =
      (1 - Polynomial.X) ^ 3 := by
  have h4743 : Polynomial.C (4743 : ℚ) ≠ 0 := by simp
  apply mul_left_cancel₀ h4743
  simp only [mul_add, ← mul_assoc, ← map_mul]
  norm_num only
  rw [exmp_9_17_31_g0_def, exmp_9_17_31_g1_def, exmp_9_17_31_g2_def, exmp_9_17_31_g3_def]
  simp only [map_one, map_ofNat]
  ring

/-- **Worked Example `{9, 17, 31}`, `$q$-partial fraction` (`main.tex`, line 1032)**:
`1 / ((1 - X^9)(1 - X^17)(1 - X^31)) = (1/4743) g_0/(1 - X)^3 + (1/9) g_1/(1 - X^9) +
(1/17) g_2/(1 - X^17) + (1/31) g_3/(1 - X^31)` in `RatFunc ℚ`. -/
theorem example_9_17_31_qpf :
    (1 : RatFunc ℚ) /
        ((1 - RatFunc.X ^ 9) * (1 - RatFunc.X ^ 17) * (1 - RatFunc.X ^ 31)) =
      RatFunc.C (1 / 4743 : ℚ) * algebraMap ℚ[X] (RatFunc ℚ) exmp_9_17_31_g0 /
          (1 - RatFunc.X) ^ 3 +
        RatFunc.C (1 / 9 : ℚ) * algebraMap ℚ[X] (RatFunc ℚ) exmp_9_17_31_g1 /
          (1 - RatFunc.X ^ 9) +
        RatFunc.C (1 / 17 : ℚ) * algebraMap ℚ[X] (RatFunc ℚ) exmp_9_17_31_g2 /
          (1 - RatFunc.X ^ 17) +
        RatFunc.C (1 / 31 : ℚ) * algebraMap ℚ[X] (RatFunc ℚ) exmp_9_17_31_g3 /
          (1 - RatFunc.X ^ 31) := by
  have h1 : (1 - RatFunc.X : RatFunc ℚ) ≠ 0 := by
    simpa only [map_sub, map_one, RatFunc.algebraMap_X] using
      RatFunc.algebraMap_ne_zero (one_sub_X_ne_zero (K := ℚ))
  have h9 : (1 - RatFunc.X ^ 9 : RatFunc ℚ) ≠ 0 := by
    simpa only [map_sub, map_one, map_pow, RatFunc.algebraMap_X] using
      RatFunc.algebraMap_ne_zero (one_sub_X_pow_ne_zero (K := ℚ) (b := 9) (by omega))
  have h17 : (1 - RatFunc.X ^ 17 : RatFunc ℚ) ≠ 0 := by
    simpa only [map_sub, map_one, map_pow, RatFunc.algebraMap_X] using
      RatFunc.algebraMap_ne_zero (one_sub_X_pow_ne_zero (K := ℚ) (b := 17) (by omega))
  have h31 : (1 - RatFunc.X ^ 31 : RatFunc ℚ) ≠ 0 := by
    simpa only [map_sub, map_one, map_pow, RatFunc.algebraMap_X] using
      RatFunc.algebraMap_ne_zero (one_sub_X_pow_ne_zero (K := ℚ) (b := 31) (by omega))
  have hmap := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) exmp_9_17_31_poly_identity
  simp only [map_add, map_mul, map_sub, map_pow, map_one, RatFunc.algebraMap_C,
    RatFunc.algebraMap_X] at hmap
  field_simp [h1, h9, h17, h31]
  linear_combination -hmap

/-- **Worked Example `{9, 17, 31}`, explicit denumerant formula (`main.tex`, lines 1036--1044)**:
for all `t : ℕ`, `d(t; 9, 17, 31)` equals the printed sum of binomial terms and periodic
coefficients of `g_1, g_2, g_3`. -/
theorem example_9_17_31_denumerant (t : ℕ) :
    (denumerant t ![9, 17, 31] : ℚ) =
      (1 / 4743 : ℚ) * (((t + 2).choose t : ℚ) + 27 * ((t + 1).choose t : ℚ)) +
        (1 / 9 : ℚ) * exmp_9_17_31_g1.coeff (t % 9) +
        (1 / 17 : ℚ) * exmp_9_17_31_g2.coeff (t % 17) +
        (1 / 31 : ℚ) * exmp_9_17_31_g3.coeff (t % 31) := by
  set p1 : PowerSeries ℚ := 1 - PowerSeries.X
  set p9 : PowerSeries ℚ := 1 - PowerSeries.X ^ 9
  set p17 : PowerSeries ℚ := 1 - PowerSeries.X ^ 17
  set p31 : PowerSeries ℚ := 1 - PowerSeries.X ^ 31
  have hu1 : IsUnit p1 := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [p1])
  have hu9 : IsUnit p9 := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [p9])
  have hu17 : IsUnit p17 := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [p17])
  have hu31 : IsUnit p31 := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [p31])
  have hgen := denumerant_generating_function ![9, 17, 31] (fun i ↦ by fin_cases i <;> decide)
  rw [Fin.prod_univ_three] at hgen
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hgen
  set F : PowerSeries ℚ := PowerSeries.mk fun n ↦ (denumerant n ![9, 17, 31] : ℚ)
  have hF_mul : F * (p9 * p17 * p31) = 1 := hgen
  have hmap := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) exmp_9_17_31_poly_identity
  simp only [map_add, map_mul, map_sub, map_pow, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C, Polynomial.coe_X] at hmap
  have hseries : F =
      PowerSeries.C (1 / 4743 : ℚ) * (p1 ^ 3)⁻¹ +
        PowerSeries.C (27 / 4743 : ℚ) * (p1 ^ 2)⁻¹ +
        PowerSeries.C (1 / 9 : ℚ) * ((exmp_9_17_31_g1 : PowerSeries ℚ) * p9⁻¹) +
        PowerSeries.C (1 / 17 : ℚ) * ((exmp_9_17_31_g2 : PowerSeries ℚ) * p17⁻¹) +
        PowerSeries.C (1 / 31 : ℚ) * ((exmp_9_17_31_g3 : PowerSeries ℚ) * p31⁻¹) := by
    have hD_unit : IsUnit (p1 ^ 3 * p9 * p17 * p31) :=
      (((hu1.pow 3).mul hu9).mul hu17).mul hu31
    apply hD_unit.mul_right_cancel
    have hi1_3 : (p1 ^ 3)⁻¹ * p1 ^ 3 = 1 := PowerSeries.inv_mul_cancel _ (by
      rw [map_pow, show PowerSeries.constantCoeff p1 = 1 by simp [p1], one_pow]; exact one_ne_zero)
    have hi1_2 : (p1 ^ 2)⁻¹ * p1 ^ 2 = 1 := PowerSeries.inv_mul_cancel _ (by
      rw [map_pow, show PowerSeries.constantCoeff p1 = 1 by simp [p1], one_pow]; exact one_ne_zero)
    have hi9 : p9⁻¹ * p9 = 1 := PowerSeries.inv_mul_cancel _ (by simp [p9])
    have hi17 : p17⁻¹ * p17 = 1 := PowerSeries.inv_mul_cancel _ (by simp [p17])
    have hi31 : p31⁻¹ * p31 = 1 := PowerSeries.inv_mul_cancel _ (by simp [p31])
    have hg0 : (exmp_9_17_31_g0 : PowerSeries ℚ) = 1 + PowerSeries.C (27 : ℚ) * p1 := by
      rw [exmp_9_17_31_g0_def, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul,
        show ((27 : ℚ[X]) : PowerSeries ℚ) = PowerSeries.C (27 : ℚ) by
          change Polynomial.coeToPowerSeries.ringHom (27 : ℚ[X]) = PowerSeries.C (27 : ℚ)
          rw [map_ofNat, map_ofNat],
        Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
    have h27 : PowerSeries.C (27 / 4743 : ℚ) =
        PowerSeries.C (1 / 4743 : ℚ) * PowerSeries.C (27 : ℚ) := by
      rw [← map_mul]; norm_num
    have hL : F * (p1 ^ 3 * p9 * p17 * p31) = p1 ^ 3 := by
      calc F * (p1 ^ 3 * p9 * p17 * p31) = (F * (p9 * p17 * p31)) * p1 ^ 3 := by ring
        _ = 1 * p1 ^ 3 := by rw [hF_mul]
        _ = p1 ^ 3 := one_mul _
    have hR0 : PowerSeries.C (1 / 4743 : ℚ) * (p1 ^ 3)⁻¹ * (p1 ^ 3 * p9 * p17 * p31) =
        PowerSeries.C (1 / 4743 : ℚ) * (p9 * p17 * p31) := by
      calc _ = PowerSeries.C (1 / 4743 : ℚ) * ((p1 ^ 3)⁻¹ * p1 ^ 3) * (p9 * p17 * p31) := by ring
        _ = _ := by rw [hi1_3, mul_one]
    have hR0' : PowerSeries.C (27 / 4743 : ℚ) * (p1 ^ 2)⁻¹ * (p1 ^ 3 * p9 * p17 * p31) =
        PowerSeries.C (1 / 4743 : ℚ) * (PowerSeries.C (27 : ℚ) * p1) * (p9 * p17 * p31) := by
      rw [h27]
      calc _ = PowerSeries.C (1 / 4743 : ℚ) * PowerSeries.C (27 : ℚ) *
              ((p1 ^ 2)⁻¹ * p1 ^ 2) * (p1 * (p9 * p17 * p31)) := by ring
        _ = _ := by rw [hi1_2, mul_one]; ring
    have hR1 : PowerSeries.C (1 / 9 : ℚ) * ((exmp_9_17_31_g1 : PowerSeries ℚ) * p9⁻¹) *
        (p1 ^ 3 * p9 * p17 * p31) =
        PowerSeries.C (1 / 9 : ℚ) * (exmp_9_17_31_g1 : PowerSeries ℚ) *
          (p1 ^ 3 * p17 * p31) := by
      calc _ = PowerSeries.C (1 / 9 : ℚ) * (exmp_9_17_31_g1 : PowerSeries ℚ) *
              (p9⁻¹ * p9) * (p1 ^ 3 * p17 * p31) := by ring
        _ = _ := by rw [hi9, mul_one]
    have hR2 : PowerSeries.C (1 / 17 : ℚ) * ((exmp_9_17_31_g2 : PowerSeries ℚ) * p17⁻¹) *
        (p1 ^ 3 * p9 * p17 * p31) =
        PowerSeries.C (1 / 17 : ℚ) * (exmp_9_17_31_g2 : PowerSeries ℚ) *
          (p1 ^ 3 * p9 * p31) := by
      calc _ = PowerSeries.C (1 / 17 : ℚ) * (exmp_9_17_31_g2 : PowerSeries ℚ) *
              (p17⁻¹ * p17) * (p1 ^ 3 * p9 * p31) := by ring
        _ = _ := by rw [hi17, mul_one]
    have hR3 : PowerSeries.C (1 / 31 : ℚ) * ((exmp_9_17_31_g3 : PowerSeries ℚ) * p31⁻¹) *
        (p1 ^ 3 * p9 * p17 * p31) =
        PowerSeries.C (1 / 31 : ℚ) * (exmp_9_17_31_g3 : PowerSeries ℚ) *
          (p1 ^ 3 * p9 * p17) := by
      calc _ = PowerSeries.C (1 / 31 : ℚ) * (exmp_9_17_31_g3 : PowerSeries ℚ) *
              (p31⁻¹ * p31) * (p1 ^ 3 * p9 * p17) := by ring
        _ = _ := by rw [hi31, mul_one]
    have hmap' : PowerSeries.C (1 / 4743 : ℚ) * (1 + PowerSeries.C (27 : ℚ) * p1) *
          (p9 * p17 * p31) +
        PowerSeries.C (1 / 9 : ℚ) * (exmp_9_17_31_g1 : PowerSeries ℚ) * (p1 ^ 3 * p17 * p31) +
        PowerSeries.C (1 / 17 : ℚ) * (exmp_9_17_31_g2 : PowerSeries ℚ) * (p1 ^ 3 * p9 * p31) +
        PowerSeries.C (1 / 31 : ℚ) * (exmp_9_17_31_g3 : PowerSeries ℚ) * (p1 ^ 3 * p9 * p17) =
        p1 ^ 3 := by
      rw [← hg0]; exact hmap
    rw [hL, add_mul, add_mul, add_mul, add_mul, hR0, hR0', hR1, hR2, hR3]
    refine hmap'.symm.trans ?_
    rw [mul_add (PowerSeries.C (1 / 4743 : ℚ)), mul_one, add_mul]
  have hc := congrArg (PowerSeries.coeff t) hseries
  simp only [F, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C_mul] at hc
  have h1_3 : PowerSeries.coeff t ((p1 ^ 3)⁻¹) = ((t + 2).choose t : ℚ) := by
    have h := coeff_inv_one_sub_X_pow_pow (K := ℚ) (b := 1) (l := 3) le_rfl (by omega) t
    simp only [pow_one, one_dvd, ↓reduceIte, Nat.div_one] at h
    rw [show p1 = 1 - PowerSeries.X from rfl, h, show t + 3 - 1 = t + 2 by omega,
      show 3 - 1 = 2 by rfl, Nat.choose_symm_add]
  have h1_2 : PowerSeries.coeff t ((p1 ^ 2)⁻¹) = ((t + 1).choose t : ℚ) := by
    have h := coeff_inv_one_sub_X_pow_pow (K := ℚ) (b := 1) (l := 2) le_rfl (by omega) t
    simp only [pow_one, one_dvd, ↓reduceIte, Nat.div_one] at h
    rw [show p1 = 1 - PowerSeries.X from rfl, h, show t + 2 - 1 = t + 1 by omega,
      show 2 - 1 = 1 by rfl, Nat.choose_symm_add]
  have hg1_deg : exmp_9_17_31_g1.degree < (9 : WithBot ℕ) := by
    rw [exmp_9_17_31_g1_def]; compute_degree!
  have hg2_deg : exmp_9_17_31_g2.degree < (17 : WithBot ℕ) := by
    rw [exmp_9_17_31_g2_def]; compute_degree!
  have hg3_deg : exmp_9_17_31_g3.degree < (31 : WithBot ℕ) := by
    rw [exmp_9_17_31_g3_def]; compute_degree!
  have hc1 : PowerSeries.coeff t ((exmp_9_17_31_g1 : PowerSeries ℚ) * p9⁻¹) =
      exmp_9_17_31_g1.coeff (t % 9) := by
    have h := coeff_poly_mul_inv_one_sub_X_pow_pow (b := 9) (l := 1) (by omega) le_rfl
      exmp_9_17_31_g1 hg1_deg t
    simpa [p9] using h
  have hc2 : PowerSeries.coeff t ((exmp_9_17_31_g2 : PowerSeries ℚ) * p17⁻¹) =
      exmp_9_17_31_g2.coeff (t % 17) := by
    have h := coeff_poly_mul_inv_one_sub_X_pow_pow (b := 17) (l := 1) (by omega) le_rfl
      exmp_9_17_31_g2 hg2_deg t
    simpa [p17] using h
  have hc3 : PowerSeries.coeff t ((exmp_9_17_31_g3 : PowerSeries ℚ) * p31⁻¹) =
      exmp_9_17_31_g3.coeff (t % 31) := by
    have h := coeff_poly_mul_inv_one_sub_X_pow_pow (b := 31) (l := 1) (by omega) le_rfl
      exmp_9_17_31_g3 hg3_deg t
    simpa [p31] using h
  rw [h1_3, h1_2, hc1, hc2, hc3] at hc
  rw [hc]; ring

end DenumerantSection

end Papers.arxiv_2104_10989
