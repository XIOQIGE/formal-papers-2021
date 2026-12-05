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

public import Papers.arxiv_2104_10989.Denumerant
public import Papers.arxiv_2104_10989.FourierDedekindSum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sylvester Waves and the Structure Theorem

Formalizes the polynomial wave `W_1(t; A)` (Section 1.1 Eq. `(\ref{W1})`, Section 7.1
Eq. `(\ref{sec_W1})`), the generalized binomial identity `(\ref{comb_n})`, evaluation of the
sub-wave numerators `h_{ij}` at roots of unity (Theorem `\ref{eval_hj}` and Eq. `(\ref{h0j_term})`),
and the Sylvester wave decomposition and Structure Theorem (Theorem `\ref{structure_theorem}`,
Section 7.2, and Section 7.3 Eq. `(\ref{Wnj_S})`). Worked examples `p_5(t)` and
`\mathbf{C} = (n_1, n_1, n_2)` are in `Papers.arxiv_2104_10989.SylvesterExamples`.

## Main declarations

- **Generalized binomial polynomial**: `ratChoose`, `ratChoose_natCast`, `ratChoose_neg_identity`
  (`(\ref{comb_n})`), `choosePoly`, `eval_choosePoly`.
- **Polynomial wave `W_1`**: `polyWave`, `qpfPolyWave`, `polyWave_eq_qpfPolyWave`,
  `polyEval_inv_prod_psiPoly_eq`, `polyWave_eq_coeff_gen_poly_part`,
  `qpfPolyWave_eq_polyWave_of_genFun_eq`.
- **Sub-wave root-of-unity evaluation (`Theorem \ref{eval_hj}`)**:
  `eval_qpfWaveSubPoly_rootOfUnity`, `eval_qpfWaveSubPoly_zero_rootOfUnity`,
  `eval_qpfWaveSubPoly_zero_one`.
- **Sylvester waves & Structure Theorem (`Theorem \ref{structure_theorem}`)**:
  `sylvesterWave`, `waveLeadingCoeff`, `eraseFin`, `ratGenCoeff_eq_wave_decomp`,
  `denumerant_eq_polyWave_add_sylvesterWaves`, `waveLeadingCoeff_periodic`,
  `waveLeadingCoeff_eq_genFDS`, `sylvesterWave_quasiPoly`, `sylvesterWave_asymptotic`,
  `structure_theorem_upper_limit_counterexample`.

## Source correspondence (`main.tex`)

- Theorem (Polynomial Part) `(\ref{W1})` and Section 7.1 `(\ref{sec_W1})` (lines 157--163,
  1298--1318): `polyWave`, `qpfPolyWave`, `polyWave_eq_qpfPolyWave`,
  `polyEval_inv_prod_psiPoly_eq`, `polyWave_eq_coeff_gen_poly_part`,
  `qpfPolyWave_eq_polyWave_of_genFun_eq`.
- Eq. `(\ref{comb_n})` (lines 1141--1149): `ratChoose`, `ratChoose_neg_identity`.
- Theorem `\ref{eval_hj}` and Eq. `(\ref{h0j_term})` (lines 1335--1347):
  `eval_qpfWaveSubPoly_rootOfUnity`, `eval_qpfWaveSubPoly_zero_rootOfUnity`.
- Theorem `\ref{structure_theorem}` and Section 7.2--7.3 (lines 219--229, 250--254, 1325--1377,
  1418--1427): `sylvesterWave`, `waveLeadingCoeff`, `ratGenCoeff_eq_wave_decomp`,
  `denumerant_eq_polyWave_add_sylvesterWaves`, `sylvesterWave_quasiPoly`,
  `sylvesterWave_asymptotic`, `waveLeadingCoeff_eq_genFDS`,
  `structure_theorem_upper_limit_counterexample`.

## Formalization Notes

- Theorem `\ref{structure_theorem}` (line 226) prints upper summation limit `r_j - 1` instead of
  `n_j - 1` in `P_j(\xi_j)`; disproved by `structure_theorem_upper_limit_counterexample` and
  repaired in `waveLeadingCoeff` / `sylvesterWave_quasiPoly`.
-/

public section

namespace Papers.arxiv_2104_10989

open Complex Polynomial
open scoped BigOperators Polynomial PowerSeries

/-! ### Generalized binomial coefficients and Eq. `(\ref{comb_n})` -/

/-- Generalized binomial coefficient `C(x, l) = x (x - 1) ⋯ (x - l + 1) / l!` over `ℚ`. -/
def ratChoose (x : ℚ) (l : ℕ) : ℚ :=
  (∏ i ∈ Finset.range l, (x - (i : ℚ))) / (l.factorial : ℚ)

/-- Unfolding identity for `ratChoose`. -/
theorem ratChoose_def (x : ℚ) (l : ℕ) :
    ratChoose x l = (∏ i ∈ Finset.range l, (x - (i : ℚ))) / (l.factorial : ℚ) := by rfl

@[simp]
theorem ratChoose_zero (x : ℚ) : ratChoose x 0 = 1 := by
  simp [ratChoose_def]

@[simp]
theorem ratChoose_one (x : ℚ) : ratChoose x 1 = x := by
  simp [ratChoose_def]

/-- For natural numbers `n, l`, `ratChoose (n : ℚ) l` agrees with `n.choose l`. -/
theorem ratChoose_natCast (n l : ℕ) : ratChoose (n : ℚ) l = (n.choose l : ℚ) := by
  have hdesc : (∏ i ∈ Finset.range l, ((n : ℚ) - (i : ℚ))) = (n.descFactorial l : ℚ) := by
    induction l with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, mul_comm]
      by_cases hkn : k ≤ n
      · rw [Nat.cast_mul, Nat.cast_sub hkn]
      · have hzero : n.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp [hzero]
  rw [ratChoose_def]
  have hfac : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  rw [div_eq_iff hfac, hdesc, ← Nat.cast_mul, mul_comm,
    ← Nat.descFactorial_eq_factorial_mul_choose]

/-- For `t, d : ℕ`, `ratChoose (t + d : ℚ) d = ((t + d).choose t : ℚ)`. -/
theorem ratChoose_add_natCast (t d : ℕ) :
    ratChoose ((t : ℚ) + (d : ℚ)) d = ((t + d).choose t : ℚ) := by
  rw [← Nat.cast_add, ratChoose_natCast, Nat.choose_symm_add]

/-- **Eq. `(\ref{comb_n})` (`main.tex`, lines 1141--1149)**: negation identity for generalized
binomial coefficients, `(-1)^l C(-t + λ, l) = C(t + l - 1 - λ, l)`. -/
theorem ratChoose_neg_identity (t lam : ℚ) (l : ℕ) :
    (-1 : ℚ) ^ l * ratChoose (-t + lam) l = ratChoose (t + (l : ℚ) - 1 - lam) l := by
  rw [ratChoose_def, ratChoose_def, ← mul_div_assoc]
  congr 1
  rw [← Finset.prod_range_reflect (fun i ↦ t + (l : ℚ) - 1 - lam - (i : ℚ)) l]
  have hpow : (-1 : ℚ) ^ l = ∏ _i ∈ Finset.range l, (-1 : ℚ) := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hil : i < l := Finset.mem_range.mp hi
  have hcast : ((l - 1 - i : ℕ) : ℚ) = (l : ℚ) - 1 - (i : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast]; ring

/-- Polynomial `choosePoly d` whose evaluation at `x` is `ratChoose (x + d) d`. -/
noncomputable def choosePoly (d : ℕ) : ℚ[X] :=
  Polynomial.C ((d.factorial : ℚ)⁻¹) *
    ∏ i ∈ Finset.range d, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℚ))

/-- Unfolding identity for `choosePoly`. -/
theorem choosePoly_def (d : ℕ) :
    choosePoly d = Polynomial.C ((d.factorial : ℚ)⁻¹) *
      ∏ i ∈ Finset.range d, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℚ)) := by rfl

/-- Evaluation of `choosePoly d` at `x : ℚ` equals `ratChoose (x + d) d`. -/
theorem eval_choosePoly (d : ℕ) (x : ℚ) :
    (choosePoly d).eval x = ratChoose (x + (d : ℚ)) d := by
  rw [choosePoly_def, ratChoose_def, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, div_eq_inv_mul]
  congr 1
  rw [← Finset.prod_range_reflect (fun i ↦ x + (d : ℚ) - (i : ℚ)) d]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hid : i < d := Finset.mem_range.mp hi
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  have hcast : ((d - 1 - i : ℕ) : ℚ) = (d : ℚ) - 1 - (i : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast]; push_cast; ring

/-- Degree of `choosePoly d` equals `d`. -/
theorem natDegree_choosePoly (d : ℕ) : (choosePoly d).natDegree = d := by
  rw [choosePoly_def]
  have hfac : ((d.factorial : ℚ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  rw [Polynomial.natDegree_C_mul hfac, Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦
    Polynomial.monic_X_add_C _]
  simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
    mul_one]

/-- Leading coefficient of `choosePoly d` equals `(d!)⁻¹`. -/
theorem leadingCoeff_choosePoly (d : ℕ) :
    (choosePoly d).leadingCoeff = (d.factorial : ℚ)⁻¹ := by
  rw [choosePoly_def]
  have hmon : (∏ i ∈ Finset.range d, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℚ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_add_C _
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmon.leadingCoeff, mul_one]

/-- Coefficient of `X^d` in `choosePoly d` equals `(d!)⁻¹`. -/
theorem coeff_choosePoly_self (d : ℕ) :
    (choosePoly d).coeff d = (d.factorial : ℚ)⁻¹ := by
  have h := Polynomial.coeff_natDegree (p := choosePoly d)
  rw [natDegree_choosePoly, leadingCoeff_choosePoly] at h
  exact h

/-! ### Section 1.1 & 7.1: Polynomial Part `W_1(t; A)` -/

/-- **Polynomial part `W_1(t; A)` (`main.tex`, Eq. `(\ref{W1})` and Eq. `(\ref{sec_W1})`)** for
an arbitrary tuple `A : Fin r → ℕ` of positive integers. -/
noncomputable def polyWave {r : ℕ} (t : ℚ) (A : Fin r → ℕ) : ℚ :=
  (∏ i : Fin r, (A i : ℚ))⁻¹ * ∑ j ∈ Finset.range r,
    (-1 : ℚ) ^ j * ratChoose (t + ((r - 1 - j : ℕ) : ℚ)) (r - 1 - j) *
      ∑ c : {f : Fin r → ℕ // ∑ i : Fin r, f i = j},
        ∏ i : Fin r, recipDegBernoulli (A i) (c.1 i) / ((c.1 i).factorial : ℚ)

/-- Unfolding identity for `polyWave`. -/
theorem polyWave_def {r : ℕ} (t : ℚ) (A : Fin r → ℕ) :
    polyWave t A = (∏ i : Fin r, (A i : ℚ))⁻¹ * ∑ j ∈ Finset.range r,
      (-1 : ℚ) ^ j * ratChoose (t + ((r - 1 - j : ℕ) : ℚ)) (r - 1 - j) *
        ∑ c : {f : Fin r → ℕ // ∑ i : Fin r, f i = j},
          ∏ i : Fin r, recipDegBernoulli (A i) (c.1 i) / ((c.1 i).factorial : ℚ) := by rfl

/-- Polynomial part `W_1` associated to a general `q`-partial fraction numerator `p` and
denominators `(1 - X)^m ∏ (1 - X^{n_j})^{r_j}`, evaluated at `t : ℚ`. -/
noncomputable def qpfPolyWave {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X]) (t : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (m + ∑ l, r l),
    qpfCoeff n r p j *
      ratChoose (t + ((m + ∑ l, r l - j - 1 : ℕ) : ℚ)) (m + ∑ l, r l - j - 1)

/-- Unfolding identity for `qpfPolyWave`. -/
theorem qpfPolyWave_def {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X]) (t : ℚ) :
    qpfPolyWave n r m p t = ∑ j ∈ Finset.range (m + ∑ l, r l),
      qpfCoeff n r p j *
        ratChoose (t + ((m + ∑ l, r l - j - 1 : ℕ) : ℚ)) (m + ∑ l, r l - j - 1) := by rfl

/-- For `t : ℕ`, `qpfPolyWave` equals the binomial sum appearing in Section 5.1. -/
theorem qpfPolyWave_natCast {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X]) (t : ℕ) :
    qpfPolyWave n r m p (t : ℚ) = ∑ j ∈ Finset.range (m + ∑ l, r l),
      qpfCoeff n r p j * ((t + (m + ∑ l, r l) - j - 1).choose t : ℚ) := by
  rw [qpfPolyWave_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < m + ∑ l, r l := Finset.mem_range.mp hj
  rw [ratChoose_add_natCast,
    show t + (m + ∑ l, r l - j - 1) = t + (m + ∑ l, r l) - j - 1 by omega]

/-- For an arbitrary tuple `A : Fin r → ℕ` with `1 ≤ A i`, `polyWave t A` coincides with
`qpfPolyWave A (fun _ ↦ 1) 0 1 t`. -/
theorem polyWave_eq_qpfPolyWave {r : ℕ} (t : ℚ) (A : Fin r → ℕ) (hA : ∀ i, 1 ≤ A i) :
    polyWave t A = qpfPolyWave A (fun _ ↦ 1) 0 1 t := by
  rw [polyWave_def, qpfPolyWave_def]
  have hsum1 : ∑ _l : Fin r, (1 : ℕ) = r := by simp
  simp only [hsum1, zero_add]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < r := Finset.mem_range.mp hj
  have hsub : r - 1 - j = r - j - 1 := by omega
  rw [hsub, qpfCoeff_one_eq A hA j]
  have hinner : ∑ c : {f : Fin r → ℕ // ∑ i : Fin r, f i = j},
      ∏ i : Fin r, (fPoly (A i) (c.1 i)).eval 1 =
      (-1 : ℚ) ^ j * ∑ c : {f : Fin r → ℕ // ∑ i : Fin r, f i = j},
        ∏ i : Fin r, recipDegBernoulli (A i) (c.1 i) / ((c.1 i).factorial : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [fPoly_eval_one (hA _)]
    rw [show (-1 : ℚ) ^ j = (-1 : ℚ) ^ (∑ i : Fin r, c.1 i) by rw [c.2],
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hinner]; ring

/-- **Section 7.1 (lines 1300--1303)**: for any tuple `A : Fin r → ℕ` of positive integers
(not necessarily pairwise coprime), the `(1 - X)^r`-part `polyEval 1 (∏ Ψ_{A_i}) ((1 - X)^r)`
equals `qpfPolyPart A (fun _ ↦ 1) 0 1`. -/
theorem polyEval_inv_prod_psiPoly_eq {r : ℕ} (A : Fin r → ℕ) (hA : ∀ i, 1 ≤ A i) :
    polyEval (1 : ℚ[X]) (∏ i : Fin r, psiPoly ℚ (A i)) ((1 - Polynomial.X) ^ r) =
      qpfPolyPart A (fun _ ↦ 1) 0 1 := by
  have h := qpfPolyPart_eq_polyEval A (fun _ ↦ 1) 0 1 hA
  simpa using h.symm

/-- **Theorem (Polynomial Part, Eq. `(\ref{W1})` and Eq. `(\ref{sec_W1})`)**: for any tuple
`A : Fin r → ℕ` of positive integers and `t : ℕ`, `polyWave (t : ℚ) A` is the `t`-th power series
coefficient of `polyEval 1 (∏ Ψ_{A_i}) ((1 - X)^r) / (1 - X)^r`. -/
theorem polyWave_eq_coeff_gen_poly_part {r : ℕ} (A : Fin r → ℕ) (hA : ∀ i, 1 ≤ A i) (t : ℕ) :
    polyWave (t : ℚ) A =
      PowerSeries.coeff t
        ((polyEval (1 : ℚ[X]) (∏ i : Fin r, psiPoly ℚ (A i)) ((1 - Polynomial.X) ^ r) :
            PowerSeries ℚ) *
          (PowerSeries.mk fun n ↦ ((n + r - 1).choose n : ℚ))) := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp [polyWave_def, polyEval_one_denom]
  · rw [polyWave_eq_qpfPolyWave (t : ℚ) A hA, qpfPolyWave_natCast,
      polyEval_inv_prod_psiPoly_eq A hA, qpfPolyPart_def]
    have hsum1 : ∑ _l : Fin r, (1 : ℕ) = r := by simp
    simp only [hsum1, zero_add]
    have hcoe : ((∑ j ∈ Finset.range r,
          Polynomial.C (qpfCoeff A (fun _ ↦ 1) 1 j) * (1 - Polynomial.X) ^ j : ℚ[X]) :
        PowerSeries ℚ) =
        ∑ j ∈ Finset.range r,
          PowerSeries.C (qpfCoeff A (fun _ ↦ 1) 1 j) * (1 - PowerSeries.X) ^ j := by
      change Polynomial.coeToPowerSeries.ringHom (R := ℚ) _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_sub,
          Polynomial.coe_one, Polynomial.coe_X]
    rw [hcoe, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < r := Finset.mem_range.mp hj
    have h1X_mul : (1 - PowerSeries.X : PowerSeries ℚ) ^ j *
        (PowerSeries.mk fun n ↦ ((n + r - 1).choose n : ℚ)) =
        PowerSeries.mk fun n ↦ ((n + (r - j) - 1).choose n : ℚ) := by
      have hser : ∀ l : ℕ, 1 ≤ l →
          (1 - PowerSeries.X : PowerSeries ℚ) ^ l *
            (PowerSeries.mk fun n ↦ ((n + l - 1).choose n : ℚ)) = 1 := by
        intro l hl
        have hc := coeff_inv_one_sub_X_pow_pow (K := ℚ) (b := 1) (l := l) (by omega) hl
        have hmk : (PowerSeries.mk fun m ↦ ((m + l - 1).choose m : ℚ)) =
            ((1 - PowerSeries.X : PowerSeries ℚ) ^ l)⁻¹ := by
          ext m
          have hm := hc m
          simp only [pow_one, one_dvd, ↓reduceIte, Nat.div_one] at hm
          rw [PowerSeries.coeff_mk, hm, show m + l - 1 = m + (l - 1) by omega,
            Nat.choose_symm_add]
        rw [hmk]
        exact PowerSeries.mul_inv_cancel _ (by
          rw [map_pow, map_sub, map_one, PowerSeries.constantCoeff_X, sub_zero, one_pow]
          exact one_ne_zero)
      have hunit : IsUnit ((1 - PowerSeries.X : PowerSeries ℚ) ^ (r - j)) :=
        (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)).pow (r - j)
      apply hunit.mul_left_cancel
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega), hser r hrpos,
        hser (r - j) (by omega)]
    rw [mul_assoc, h1X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      show t + (r - j) - 1 = t + r - j - 1 by omega]

/-! ### Section 7.2: Evaluation of `h_{ij}` at Roots of Unity (`Theorem \ref{eval_hj}`) -/

private lemma one_sub_X_pow_ne_zero_sw {K : Type*} [Field K] {b : ℕ} (hb : 1 ≤ b) :
    (1 - Polynomial.X ^ b : K[X]) ≠ 0 := fun h ↦ by
  have hdeg : (1 - Polynomial.X ^ b : K[X]).degree = (b : WithBot ℕ) := by
    rw [sub_eq_add_neg, add_comm, Polynomial.degree_add_eq_left_of_degree_lt (by
      rw [Polynomial.degree_neg, Polynomial.degree_X_pow, Polynomial.degree_one]
      exact WithBot.coe_lt_coe.mpr hb), Polynomial.degree_neg, Polynomial.degree_X_pow]
  rw [h, Polynomial.degree_zero] at hdeg; exact WithBot.bot_ne_coe hdeg

private lemma rootOfUnity_pow_ne_one_of_Ico {b α : ℕ} (hα : α ∈ Finset.Ico 1 b) :
    rootOfUnity b ^ α ≠ 1 := by
  rw [Finset.mem_Ico] at hα
  have hb : 1 ≤ b := by omega
  intro h1
  have hdvd : b ∣ α := (isPrimitiveRoot_rootOfUnity hb).dvd_of_pow_eq_one α h1
  exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

private lemma rootOfUnity_pow_mul_ne_one_of_coprime {b c α : ℕ} (hcop : Nat.Coprime c b)
    (hα : α ∈ Finset.Ico 1 b) :
    (rootOfUnity b ^ α) ^ c ≠ 1 := by
  rw [Finset.mem_Ico] at hα
  have hb : 1 ≤ b := by omega
  intro h1
  rw [← pow_mul] at h1
  have hdvd : b ∣ α * c := (isPrimitiveRoot_rootOfUnity hb).dvd_of_pow_eq_one _ h1
  have hdvdα : b ∣ α := hcop.symm.dvd_of_dvd_mul_right hdvd
  exact absurd (Nat.le_of_dvd (by omega) hdvdα) (by omega)

/-- **Theorem `\ref{eval_hj}` (`main.tex`, line 1338)**: for any `j : Fin k`, `i : ℕ`, and any
`α : ℕ`, evaluating `h_{ij} = qpfWaveSubPoly n r m p j i` at `ξ_j^α` gives
`((-1)^i / i!) * (D_{n_j}^i h_j)(ξ_j^α)`. -/
theorem eval_qpfWaveSubPoly_rootOfUnity {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X])
    (j : Fin k) (i α : ℕ) (hn : 1 ≤ n j) :
    ((qpfWaveSubPoly n r m p j i).map (algebraMap ℚ ℂ)).eval (rootOfUnity (n j) ^ α) =
      ((-1 : ℂ) ^ i / (i.factorial : ℂ)) *
        (((divDiffOp ℚ (n j) ^ i) (qpfWavePoly n r m p j)).map (algebraMap ℚ ℂ)).eval
          (rootOfUnity (n j) ^ α) := by
  rw [qpfWaveSubPoly_def, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
    Polynomial.eval_C]
  have hcast : algebraMap ℚ ℂ ((-1 : ℚ) ^ i / (i.factorial : ℚ)) =
      (-1 : ℂ) ^ i / (i.factorial : ℂ) := by simp
  rw [hcast]; congr 1
  have hpow : (rootOfUnity (n j) ^ α) ^ n j = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, rootOfUnity_pow hn, one_pow]
  have hdiv : ((divDiffOp ℚ (n j) ^ i) (qpfWavePoly n r m p j) % (1 - Polynomial.X ^ n j)) =
      (divDiffOp ℚ (n j) ^ i) (qpfWavePoly n r m p j) -
        (1 - Polynomial.X ^ n j) *
          ((divDiffOp ℚ (n j) ^ i) (qpfWavePoly n r m p j) / (1 - Polynomial.X ^ n j)) := by
    have h := EuclideanDomain.div_add_mod
      ((divDiffOp ℚ (n j) ^ i) (qpfWavePoly n r m p j)) (1 - Polynomial.X ^ n j)
    exact eq_sub_of_add_eq' h
  rw [hdiv, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
    hpow, sub_self, zero_mul, sub_zero]

/-- Evaluating `qpfWaveSubPoly n r m p j 0` at `1` gives `0` whenever `1 ≤ r j`. -/
theorem eval_qpfWaveSubPoly_zero_one {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X])
    (j : Fin k) (hr : 1 ≤ r j) :
    (qpfWaveSubPoly n r m p j 0).eval 1 = 0 := by
  rw [qpfWaveSubPoly_def]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_mul,
    one_apply_eq_self]
  have hdiv : qpfWavePoly n r m p j % (1 - Polynomial.X ^ n j) =
      qpfWavePoly n r m p j -
        (1 - Polynomial.X ^ n j) * (qpfWavePoly n r m p j / (1 - Polynomial.X ^ n j)) :=
    eq_sub_of_add_eq' (EuclideanDomain.div_add_mod _ _)
  rw [hdiv, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, sub_self, zero_mul, sub_zero,
    qpfWavePoly_def, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, sub_self, zero_pow (by omega), zero_mul]

/-- **Eq. `(\ref{h0j_term})` (`main.tex`, line 1342, generalized to all `1 ≤ α < n_j`)**:
evaluating `h_{0j} = qpfWaveSubPoly n r m p j 0` at `ξ_j^α` gives
`p(ξ_j^α) / ((1 - ξ_j^α)^m ∏_{l ≠ j} (1 - ξ_j^{α n_l})^{r_l})`. -/
theorem eval_qpfWaveSubPoly_zero_rootOfUnity {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X])
    (j : Fin k) (α : ℕ) (hn : ∀ l, 2 ≤ n l) (hr : ∀ l, 1 ≤ r l)
    (hcop : Pairwise fun i l ↦ Nat.Coprime (n i) (n l))
    (hα : α ∈ Finset.Ico 1 (n j)) :
    ((qpfWaveSubPoly n r m p j 0).map (algebraMap ℚ ℂ)).eval (rootOfUnity (n j) ^ α) =
      (p.map (algebraMap ℚ ℂ)).eval (rootOfUnity (n j) ^ α) /
        ((1 - rootOfUnity (n j) ^ α) ^ m *
          ∏ l ∈ Finset.univ.erase j, (1 - rootOfUnity (n j) ^ (α * n l)) ^ r l) := by
  have hnj1 : 1 ≤ n j := by have := hn j; omega
  rw [eval_qpfWaveSubPoly_rootOfUnity n r m p j 0 α hnj1]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, one_apply_eq_self]
  set z : ℂ := rootOfUnity (n j) ^ α
  have hz_ne1 : z ≠ 1 := rootOfUnity_pow_ne_one_of_Ico hα
  have h1z_ne : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz_ne1.symm
  have hznj : z ^ n j = 1 := by
    dsimp only [z]; rw [← pow_mul, mul_comm, pow_mul, rootOfUnity_pow hnj1, one_pow]
  have hpsi_z : ((psiPoly ℚ (n j)).map (algebraMap ℚ ℂ)).eval z = 0 := by
    have hfac := congrArg (fun q : ℚ[X] ↦ (q.map (algebraMap ℚ ℂ)).eval z)
      (one_sub_X_mul_psiPoly (R := ℚ) (n j))
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X, hznj, sub_self] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left h1z_ne
  set s := ∑ l, r l
  set den : ℚ[X] := (1 - Polynomial.X) ^ (m + s) *
    ∏ l ∈ Finset.univ.erase j, psiPoly ℚ (n l) ^ r l
  have hcop_den : IsCoprime den (psiPoly ℚ (n j) ^ r j) := by
    dsimp only [den]
    refine IsCoprime.mul_left
      (((isCoprime_one_sub_X_psiPoly hnj1).pow_left).pow_right) ?_
    refine IsCoprime.prod_left fun l hl ↦ ?_
    have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
    exact ((isCoprime_psiPoly (hcop hlj) (by have := hn l; omega) hnj1).pow_left).pow_right
  obtain ⟨u, v, huv⟩ := hcop_den
  have hspec_eval : (den.map (algebraMap ℚ ℂ)).eval z *
      ((polyEval p den (psiPoly ℚ (n j) ^ r j)).map (algebraMap ℚ ℂ)).eval z =
      (p.map (algebraMap ℚ ℂ)).eval z := by
    rw [polyEval_eq_of_isCoprime huv]
    have hmod : (u * p) % (psiPoly ℚ (n j) ^ r j) =
        u * p - psiPoly ℚ (n j) ^ r j * ((u * p) / (psiPoly ℚ (n j) ^ r j)) :=
      eq_sub_of_add_eq' (EuclideanDomain.div_add_mod _ _)
    have hrj0 : r j ≠ 0 := by have := hr j; omega
    rw [hmod]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      hpsi_z, zero_pow hrj0, zero_mul, sub_zero]
    have huv_z := congrArg (fun q : ℚ[X] ↦ (q.map (algebraMap ℚ ℂ)).eval z) huv
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one,
      hpsi_z, zero_pow hrj0, mul_zero, add_zero] at huv_z
    calc (den.map (algebraMap ℚ ℂ)).eval z *
          ((u.map (algebraMap ℚ ℂ)).eval z * (p.map (algebraMap ℚ ℂ)).eval z)
        = ((u.map (algebraMap ℚ ℂ)).eval z * (den.map (algebraMap ℚ ℂ)).eval z) *
            (p.map (algebraMap ℚ ℂ)).eval z := by ring
      _ = (p.map (algebraMap ℚ ℂ)).eval z := by rw [huv_z, one_mul]
  have hden_eval : (den.map (algebraMap ℚ ℂ)).eval z =
      (1 - z) ^ r j * ((1 - z) ^ m *
        ∏ l ∈ Finset.univ.erase j, (1 - rootOfUnity (n j) ^ (α * n l)) ^ r l) := by
    dsimp only [den]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_prod, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_prod]
    have hsum_erase : m + s = r j + m + ∑ l ∈ Finset.univ.erase j, r l := by
      have := Finset.add_sum_erase Finset.univ r (Finset.mem_univ j); omega
    rw [hsum_erase, pow_add, pow_add, ← Finset.prod_pow_eq_pow_sum, mul_assoc, mul_assoc]
    congr 1; congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [← mul_pow]
    congr 1
    have hfac := congrArg (fun q : ℚ[X] ↦ (q.map (algebraMap ℚ ℂ)).eval z)
      (one_sub_X_mul_psiPoly (R := ℚ) (n l))
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X] at hfac
    simpa [z, ← pow_mul] using hfac
  have hdenom_ne : (1 - z) ^ m *
      ∏ l ∈ Finset.univ.erase j, (1 - rootOfUnity (n j) ^ (α * n l)) ^ r l ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero m h1z_ne) (Finset.prod_ne_zero_iff.mpr fun l hl ↦ ?_)
    have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
    refine pow_ne_zero (r l) (sub_ne_zero.mpr (Ne.symm ?_))
    rw [pow_mul]
    exact rootOfUnity_pow_mul_ne_one_of_coprime (hcop hlj) hα
  rw [qpfWavePoly_def, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, eq_div_iff hdenom_ne]
  rw [hden_eval] at hspec_eval
  linear_combination hspec_eval

/-! ### Section 7.2--7.3: Sylvester Waves and Structure Theorem -/

/-- The `j`-th Sylvester wave `W_{n_j}(t)` associated to `p(X) / ((1 - X)^m ∏ (1 - X^{n_l})^{r_l})`,
given by the `t`-th coefficient of `g_j(X) / (1 - X^{n_j})^{r_j}`. -/
noncomputable def sylvesterWave {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X])
    (j : Fin k) (t : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (r j),
    ((t / n j + r j - i - 1).choose (r j - i - 1) : ℚ) *
      (qpfWaveSubPoly n r m p j i).coeff (t % n j)

/-- Unfolding identity for `sylvesterWave`. -/
theorem sylvesterWave_def {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X])
    (j : Fin k) (t : ℕ) :
    sylvesterWave n r m p j t = ∑ i ∈ Finset.range (r j),
      ((t / n j + r j - i - 1).choose (r j - i - 1) : ℚ) *
        (qpfWaveSubPoly n r m p j i).coeff (t % n j) := by rfl

/-- **Eq. `(\ref{decomposition})` / `(\ref{denum_decompose})`**: the `t`-th coefficient of the
rational generating function splits as `W_1(t) + ∑_j W_{n_j}(t)`. -/
theorem ratGenCoeff_eq_wave_decomp {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X])
    (hn : ∀ j, 2 ≤ n j) (hr : ∀ j, 1 ≤ r j)
    (hcop : Pairwise fun i j ↦ Nat.Coprime (n i) (n j))
    (hdeg : p.degree < ((m + ∑ j, r j * n j : ℕ) : WithBot ℕ)) (t : ℕ) :
    ratGenCoeff n r m p t =
      qpfPolyWave n r m p (t : ℚ) + ∑ j, sylvesterWave n r m p j t := by
  rw [ratGenCoeff_eq_qpf_sum n r m p hn hr hcop hdeg t, qpfPolyWave_natCast]
  rfl

/-- Leading periodic coefficient `P_j(ξ_j; t)` of the `j`-th Sylvester wave (Theorem
`\ref{structure_theorem}`, Eq. `(\ref{wave_j})`, with the repaired summation limit `n_j - 1`). -/
noncomputable def waveLeadingCoeff {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X])
    (j : Fin k) (t : ℤ) : ℂ :=
  ((n j : ℂ) ^ r j)⁻¹ * ∑ α ∈ Finset.Ico 1 (n j),
    (p.map (algebraMap ℚ ℂ)).eval (rootOfUnity (n j) ^ α) *
      rootOfUnity (n j) ^ (-(α : ℤ) * t) /
      ((1 - rootOfUnity (n j) ^ α) ^ m *
        ∏ l ∈ Finset.univ.erase j, (1 - rootOfUnity (n j) ^ (α * n l)) ^ r l)

/-- Unfolding identity for `waveLeadingCoeff`. -/
theorem waveLeadingCoeff_def {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X])
    (j : Fin k) (t : ℤ) :
    waveLeadingCoeff n r m p j t = ((n j : ℂ) ^ r j)⁻¹ * ∑ α ∈ Finset.Ico 1 (n j),
      (p.map (algebraMap ℚ ℂ)).eval (rootOfUnity (n j) ^ α) *
        rootOfUnity (n j) ^ (-(α : ℤ) * t) /
        ((1 - rootOfUnity (n j) ^ α) ^ m *
          ∏ l ∈ Finset.univ.erase j, (1 - rootOfUnity (n j) ^ (α * n l)) ^ r l) := by rfl

/-- `waveLeadingCoeff n r m p j` is periodic in `t` with period `n j`. -/
theorem waveLeadingCoeff_periodic {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X])
    (j : Fin k) (hn : 1 ≤ n j) (t : ℤ) :
    waveLeadingCoeff n r m p j (t + (n j : ℤ)) = waveLeadingCoeff n r m p j t := by
  rw [waveLeadingCoeff_def, waveLeadingCoeff_def]
  congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hpow : rootOfUnity (n j) ^ (-(α : ℤ) * (t + (n j : ℤ))) =
      rootOfUnity (n j) ^ (-(α : ℤ) * t) := by
    rw [mul_add, zpow_add₀ (rootOfUnity_ne_zero _)]
    have h1 : rootOfUnity (n j) ^ (-(α : ℤ) * (n j : ℤ)) = 1 := by
      rw [mul_comm, zpow_mul, zpow_natCast, rootOfUnity_pow hn, one_zpow]
    rw [h1, mul_one]
  rw [hpow]

/-- Drop the `j`-th entry of a tuple `n : Fin k → ℕ`, producing `Fin (k - 1) → ℕ`. -/
def eraseFin {k : ℕ} (j : Fin k) (n : Fin k → ℕ) : Fin (k - 1) → ℕ :=
  fun i ↦ n ⟨if i.1 < j.1 then i.1 else i.1 + 1, by have := i.2; have := j.2; split_ifs <;> omega⟩

/-- Unfolding identity for `eraseFin`. -/
theorem eraseFin_def {k : ℕ} (j : Fin k) (n : Fin k → ℕ) (i : Fin (k - 1)) :
    eraseFin j n i =
      n ⟨if i.1 < j.1 then i.1 else i.1 + 1, by have := i.2; have := j.2; split_ifs <;> omega⟩ := by
  rfl

/-- Product over `Fin (k - 1)` of `f (eraseFin j n i)` equals the product over `univ.erase j`. -/
theorem prod_eraseFin {k : ℕ} {M : Type*} [CommMonoid M] (j : Fin k) (n : Fin k → ℕ) (f : ℕ → M) :
    ∏ i : Fin (k - 1), f (eraseFin j n i) = ∏ l ∈ Finset.univ.erase j, f (n l) := by
  refine Finset.prod_bij
    (fun i _ ↦ (⟨if i.1 < j.1 then i.1 else i.1 + 1,
      by have := i.2; have := j.2; split_ifs <;> omega⟩ : Fin k))
    (fun i _ ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_) (fun l hl ↦ ?_) (fun i _ ↦ by rfl)
  · rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    split_ifs at hv <;> omega
  · have hv := congrArg Fin.val h
    dsimp only at hv
    apply Fin.ext
    split_ifs at hv <;> omega
  · rw [Finset.mem_erase] at hl
    have hne : l.1 ≠ j.1 := fun h ↦ hl.1 (Fin.ext h)
    refine ⟨⟨if l.1 < j.1 then l.1 else l.1 - 1,
      by have := l.2; have := j.2; split_ifs <;> omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    dsimp only
    split_ifs <;> omega

/-- **Section 7.3 Eq. `(\ref{Wnj_S})` (`main.tex`, lines 252 & 1421)**: when all multiplicities
are equal (`r = fun _ ↦ r₀`), `waveLeadingCoeff` coincides with the generalized Fourier-Dedekind
sum `S_{-t}^{(m, r₀, p)}(n_1, ..., \hat{n_j}, ..., n_k; n_j)`. -/
theorem waveLeadingCoeff_eq_genFDS {k : ℕ} (n : Fin k → ℕ) (m r₀ : ℕ) (p : ℚ[X])
    (j : Fin k) (t : ℤ) :
    waveLeadingCoeff n (fun _ ↦ r₀) m p j t = genFDS m r₀ p (-t) (eraseFin j n) (n j) := by
  rw [waveLeadingCoeff_def, genFDS_def]
  congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [prod_eraseFin j n (fun x ↦ (1 - rootOfUnity (n j) ^ (α * x)) ^ r₀),
    show -(α : ℤ) * t = (α : ℤ) * (-t) by ring]

/-- For `r j = 1`, `sylvesterWave` equals `waveLeadingCoeff` identically. -/
theorem sylvesterWave_eq_waveLeadingCoeff_of_r_eq_one {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X])
    (j : Fin k) (hn : ∀ l, 2 ≤ n l) (hr : ∀ l, 1 ≤ r l) (hrj : r j = 1)
    (hcop : Pairwise fun i l ↦ Nat.Coprime (n i) (n l)) (t : ℕ) :
    (sylvesterWave n r m p j t : ℂ) = waveLeadingCoeff n r m p j (t : ℤ) := by
  have hnj1 : 1 ≤ n j := by have := hn j; omega
  rw [sylvesterWave_def, hrj]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, Nat.choose_zero_right,
    Nat.cast_one, one_mul]
  let a : ℤ → ℂ := fun u ↦ ((qpfWaveSubPoly n r m p j 0).coeff (u % (n j : ℤ)).toNat : ℂ)
  have ha_per : ∀ u : ℤ, a (u + (n j : ℤ)) = a u := fun u ↦ by
    dsimp only [a]; rw [Int.add_emod_right]
  have hh : (qpfWaveSubPoly n r m p j 0).map (algebraMap ℚ ℂ) =
      ∑ u ∈ Finset.range (n j), Polynomial.C (a u) * Polynomial.X ^ u := by
    have hdeg := degree_qpfWaveSubPoly_lt n r m p j 0 (hn j)
    ext d
    have hsum_coeff : (∑ u ∈ Finset.range (n j),
        Polynomial.C (a u) * Polynomial.X ^ u).coeff d =
        ∑ u ∈ Finset.range (n j), (Polynomial.C (a u) * Polynomial.X ^ u).coeff d :=
      map_sum (Polynomial.lcoeff ℂ d) _ _
    rw [Polynomial.coeff_map, hsum_coeff]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hd
    · have hdlt : d < n j := Finset.mem_range.mp hd
      dsimp only [a]
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg d) (Int.ofNat_lt.mpr hdlt), Int.toNat_natCast]
      rfl
    · have hge : n j ≤ d := by rw [Finset.mem_range] at hd; omega
      rw [Polynomial.coeff_eq_zero_of_degree_lt (hdeg.trans_le (WithBot.coe_le_coe.mpr hge)),
        map_zero]
  have hdft := dft_inversion_of_periodic hnj1 a ha_per
    ((qpfWaveSubPoly n r m p j 0).map (algebraMap ℚ ℂ)) hh (t : ℤ)
  have hat : a (t : ℤ) = ((qpfWaveSubPoly n r m p j 0).coeff (t % n j) : ℂ) := by
    dsimp only [a]; rw [← Int.natCast_emod, Int.toNat_natCast]
  rw [← hat, hdft, waveLeadingCoeff_def, hrj, pow_one]
  congr 1
  have hsplit : Finset.range (n j) = insert 0 (Finset.Ico 1 (n j)) := by
    ext u; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h0 : ((qpfWaveSubPoly n r m p j 0).map (algebraMap ℚ ℂ)).eval (rootOfUnity (n j) ^ 0) =
      0 := by
    rw [pow_zero, ← map_one (algebraMap ℚ ℂ), Polynomial.eval_map_apply,
      eval_qpfWaveSubPoly_zero_one n r m p j (hr j), map_zero]
  rw [h0, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [eval_qpfWaveSubPoly_zero_rootOfUnity n r m p j α hn hr hcop hα, div_mul_eq_mul_div,
    show -(t : ℤ) * (α : ℤ) = -(α : ℤ) * (t : ℤ) by ring]

/-- **Theorem `\ref{structure_theorem}` (`main.tex`, lines 219--229 & 1350--1377)**: each
Sylvester wave `W_{n_j}(t)` is a quasi-polynomial of degree `r_j - 1` with `n_j`-periodic
coefficients `α_s(t)`, whose top-order coefficient `α_{r_j - 1}(t)` equals
`waveLeadingCoeff n r m p j t / (r_j - 1)!`. -/
theorem sylvesterWave_quasiPoly {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X])
    (j : Fin k) (hn : ∀ l, 2 ≤ n l) (hr : ∀ l, 1 ≤ r l)
    (hcop : Pairwise fun i l ↦ Nat.Coprime (n i) (n l)) :
    ∃ α : Fin (r j) → ℤ → ℂ,
      (∀ s (t : ℤ), α s (t + (n j : ℤ)) = α s t) ∧
      (∀ t : ℕ, (sylvesterWave n r m p j t : ℂ) = ∑ s : Fin (r j), α s t * (t : ℂ) ^ (s : ℕ)) ∧
      (∀ t : ℤ, α ⟨r j - 1, by have := hr j; omega⟩ t =
        waveLeadingCoeff n r m p j t / ((r j - 1).factorial : ℂ)) := by
  have hnj1 : 1 ≤ n j := by have := hn j; omega
  have hrj1 : 1 ≤ r j := hr j
  have hnjC : (n j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let rem : ℤ → ℕ := fun u ↦ (u % (n j : ℤ)).toNat
  have hrem_per : ∀ u : ℤ, rem (u + (n j : ℤ)) = rem u := fun u ↦ by
    dsimp only [rem]; rw [Int.add_emod_right]
  have hrem_nat : ∀ t : ℕ, rem (t : ℤ) = t % n j := fun t ↦ by
    dsimp only [rem]; rw [← Int.natCast_emod, Int.toNat_natCast]
  let Q : ℕ → ℤ → ℂ[X] := fun i u ↦
    ((choosePoly (r j - i - 1)).map (algebraMap ℚ ℂ)).comp
      (Polynomial.C ((n j : ℂ)⁻¹) * Polynomial.X -
        Polynomial.C ((rem u : ℂ) / (n j : ℂ)))
  let α : Fin (r j) → ℤ → ℂ := fun s u ↦
    ∑ i ∈ Finset.range (r j),
      (Q i u).coeff s.1 * ((qpfWaveSubPoly n r m p j i).coeff (rem u) : ℂ)
  refine ⟨α, ?_, ?_, ?_⟩
  · intro s u
    dsimp only [α, Q]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [hrem_per u]
  · intro t
    rw [sylvesterWave_def, Rat.cast_sum]
    have hterm : ∀ i ∈ Finset.range (r j),
        ((((t / n j + r j - i - 1).choose (r j - i - 1) : ℚ) *
            (qpfWaveSubPoly n r m p j i).coeff (t % n j) : ℚ) : ℂ) =
        ∑ s : Fin (r j),
          (Q i (t : ℤ)).coeff s.1 * ((qpfWaveSubPoly n r m p j i).coeff (rem (t : ℤ)) : ℂ) *
            (t : ℂ) ^ (s : ℕ) := by
      intro i hi
      have hilt : i < r j := Finset.mem_range.mp hi
      rw [Rat.cast_mul, hrem_nat t]
      have hdiv : ((t / n j : ℕ) : ℂ) =
          (t : ℂ) * (n j : ℂ)⁻¹ - ((t % n j : ℕ) : ℂ) / (n j : ℂ) := by
        have hdm : t % n j + n j * (t / n j) = t := Nat.mod_add_div t (n j)
        have hdmC : ((t % n j : ℕ) : ℂ) + (n j : ℂ) * ((t / n j : ℕ) : ℂ) = (t : ℂ) := by
          exact_mod_cast hdm
        field_simp [hnjC]; linear_combination hdmC
      have hch : (((t / n j + r j - i - 1).choose (r j - i - 1) : ℚ) : ℂ) =
          (Q i (t : ℤ)).eval (t : ℂ) := by
        have hidx : t / n j + (r j - i - 1) = t / n j + r j - i - 1 := by
          rw [Nat.sub_sub, Nat.sub_sub, Nat.add_sub_assoc (by omega)]
        have h1 : ((t / n j + r j - i - 1).choose (r j - i - 1) : ℚ) =
            (choosePoly (r j - i - 1)).eval ((t / n j : ℕ) : ℚ) := by
          rw [eval_choosePoly, ← Nat.cast_add, ratChoose_natCast, hidx]
        rw [h1]
        dsimp only [Q]
        rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_C, hrem_nat t, mul_comm (n j : ℂ)⁻¹, ← hdiv]
        have hrat : (algebraMap ℚ ℂ) ((t / n j : ℕ) : ℚ) = ((t / n j : ℕ) : ℂ) := by simp
        rw [← hrat, Polynomial.eval_map_apply]; rfl
      rw [hch]
      have hdegQ : (Q i (t : ℤ)).natDegree < r j := by
        dsimp only [Q]
        have hdeg_lin : (Polynomial.C ((n j : ℂ)⁻¹) * Polynomial.X -
            Polynomial.C ((rem (t : ℤ) : ℂ) / (n j : ℂ))).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        have hdeg_map : ((choosePoly (r j - i - 1)).map (algebraMap ℚ ℂ)).natDegree ≤
            r j - i - 1 :=
          (Polynomial.natDegree_map_le).trans (natDegree_choosePoly _).le
        exact ((Polynomial.natDegree_comp_le).trans (Nat.mul_le_mul hdeg_map hdeg_lin)).trans_lt
          (by omega)
      rw [Polynomial.eval_eq_sum_range' hdegQ, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [α]; rw [Finset.sum_mul]
  · intro u
    dsimp only [α]
    rw [Finset.sum_eq_single 0]
    · have hcoeff0 : (Q 0 u).coeff (r j - 1) =
          (((r j - 1).factorial : ℂ)⁻¹) * ((n j : ℂ)⁻¹) ^ (r j - 1) := by
        dsimp only [Q]
        set d := r j - 1
        set L : ℂ[X] := Polynomial.C ((n j : ℂ)⁻¹) * Polynomial.X -
          Polynomial.C ((rem u : ℂ) / (n j : ℂ))
        have hne : (n j : ℂ)⁻¹ ≠ 0 := inv_ne_zero hnjC
        have hCX_deg : (Polynomial.C ((n j : ℂ)⁻¹) * Polynomial.X).degree = 1 := by
          rw [Polynomial.degree_C_mul_X hne]
        have hC_deg_lt : (Polynomial.C (-((rem u : ℂ) / (n j : ℂ)))).degree <
            (Polynomial.C ((n j : ℂ)⁻¹) * Polynomial.X).degree := by
          rw [hCX_deg]
          exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by omega))
        have hL_eq : L = Polynomial.C ((n j : ℂ)⁻¹) * Polynomial.X +
            Polynomial.C (-((rem u : ℂ) / (n j : ℂ))) := by
          simp [L, sub_eq_add_neg]
        have hL_deg : L.natDegree = 1 := by
          rw [hL_eq, Polynomial.natDegree_add_eq_left_of_degree_lt hC_deg_lt,
            Polynomial.natDegree_C_mul_X _ hne]
        have hL_lc : L.leadingCoeff = (n j : ℂ)⁻¹ := by
          rw [hL_eq, add_comm, Polynomial.leadingCoeff_add_of_degree_lt hC_deg_lt,
            Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            Polynomial.leadingCoeff_X, mul_one]
        have hC_deg : ((choosePoly d).map (algebraMap ℚ ℂ)).natDegree = d := by
          rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
            natDegree_choosePoly]
        have hC_lc : ((choosePoly d).map (algebraMap ℚ ℂ)).leadingCoeff =
            (((d.factorial : ℂ)⁻¹)) := by
          rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ ℂ).injective,
            leadingCoeff_choosePoly]
          simp
        have hcomp_deg : (((choosePoly d).map (algebraMap ℚ ℂ)).comp L).natDegree = d := by
          rw [Polynomial.natDegree_comp, hC_deg, hL_deg, mul_one]
        have hcomp_lc : (((choosePoly d).map (algebraMap ℚ ℂ)).comp L).leadingCoeff =
            (((d.factorial : ℂ)⁻¹)) * ((n j : ℂ)⁻¹) ^ d := by
          rw [Polynomial.leadingCoeff_comp (by omega), hC_lc, hL_lc, hC_deg]
        rw [Nat.sub_zero]
        conv_lhs => rw [← hcomp_deg]
        rw [Polynomial.coeff_natDegree, hcomp_lc]
      rw [hcoeff0]
      let a : ℤ → ℂ := fun v ↦ ((qpfWaveSubPoly n r m p j 0).coeff (rem v) : ℂ)
      have ha_per : ∀ v : ℤ, a (v + (n j : ℤ)) = a v := fun v ↦ by
        dsimp only [a]; rw [hrem_per v]
      have hh : (qpfWaveSubPoly n r m p j 0).map (algebraMap ℚ ℂ) =
          ∑ v ∈ Finset.range (n j), Polynomial.C (a v) * Polynomial.X ^ v := by
        have hdeg := degree_qpfWaveSubPoly_lt n r m p j 0 (hn j)
        ext d
        have hsum_coeff : (∑ v ∈ Finset.range (n j),
            Polynomial.C (a v) * Polynomial.X ^ v).coeff d =
            ∑ v ∈ Finset.range (n j), (Polynomial.C (a v) * Polynomial.X ^ v).coeff d :=
          map_sum (Polynomial.lcoeff ℂ d) _ _
        rw [Polynomial.coeff_map, hsum_coeff]
        simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
        split_ifs with hd
        · have hdlt : d < n j := Finset.mem_range.mp hd
          dsimp only [a, rem]
          rw [Int.emod_eq_of_lt (Int.natCast_nonneg d) (Int.ofNat_lt.mpr hdlt), Int.toNat_natCast]
          rfl
        · have hge : n j ≤ d := by rw [Finset.mem_range] at hd; omega
          rw [Polynomial.coeff_eq_zero_of_degree_lt (hdeg.trans_le (WithBot.coe_le_coe.mpr hge)),
            map_zero]
      have hdft := dft_inversion_of_periodic hnj1 a ha_per
        ((qpfWaveSubPoly n r m p j 0).map (algebraMap ℚ ℂ)) hh u
      change (((r j - 1).factorial : ℂ)⁻¹ * ((n j : ℂ)⁻¹) ^ (r j - 1)) * a u = _
      rw [hdft, waveLeadingCoeff_def]
      have hsplit : Finset.range (n j) = insert 0 (Finset.Ico 1 (n j)) := by
        ext v; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h0 : ((qpfWaveSubPoly n r m p j 0).map (algebraMap ℚ ℂ)).eval
          (rootOfUnity (n j) ^ 0) = 0 := by
        rw [pow_zero, ← map_one (algebraMap ℚ ℂ), Polynomial.eval_map_apply,
          eval_qpfWaveSubPoly_zero_one n r m p j (hr j), map_zero]
      rw [h0, zero_mul, zero_add]
      have hsum_eq : ∑ α ∈ Finset.Ico 1 (n j),
            ((qpfWaveSubPoly n r m p j 0).map (algebraMap ℚ ℂ)).eval (rootOfUnity (n j) ^ α) *
              rootOfUnity (n j) ^ (-u * (α : ℤ)) =
          ∑ α ∈ Finset.Ico 1 (n j),
            (p.map (algebraMap ℚ ℂ)).eval (rootOfUnity (n j) ^ α) *
              rootOfUnity (n j) ^ (-(α : ℤ) * u) /
              ((1 - rootOfUnity (n j) ^ α) ^ m *
                ∏ l ∈ Finset.univ.erase j, (1 - rootOfUnity (n j) ^ (α * n l)) ^ r l) := by
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        rw [eval_qpfWaveSubPoly_zero_rootOfUnity n r m p j α hn hr hcop hα, div_mul_eq_mul_div,
          show -u * (α : ℤ) = -(α : ℤ) * u by ring]
      rw [hsum_eq]
      set S : ℂ := ∑ α ∈ Finset.Ico 1 (n j),
        (p.map (algebraMap ℚ ℂ)).eval (rootOfUnity (n j) ^ α) *
          rootOfUnity (n j) ^ (-(α : ℤ) * u) /
          ((1 - rootOfUnity (n j) ^ α) ^ m *
            ∏ l ∈ Finset.univ.erase j, (1 - rootOfUnity (n j) ^ (α * n l)) ^ r l)
      have hpow : ((n j : ℂ)⁻¹) ^ (r j - 1) * (n j : ℂ)⁻¹ = ((n j : ℂ) ^ r j)⁻¹ := by
        rw [inv_pow, ← mul_inv, ← pow_succ, Nat.sub_add_cancel hrj1]
      rw [div_eq_inv_mul]
      calc (((r j - 1).factorial : ℂ)⁻¹ * ((n j : ℂ)⁻¹) ^ (r j - 1)) * ((n j : ℂ)⁻¹ * S)
          = (((r j - 1).factorial : ℂ)⁻¹) *
              ((((n j : ℂ)⁻¹) ^ (r j - 1) * (n j : ℂ)⁻¹) * S) := by ring
        _ = (((r j - 1).factorial : ℂ)⁻¹) * (((n j : ℂ) ^ r j)⁻¹ * S) := by rw [hpow]
    · intro i hi hi0
      have hilt : i < r j := Finset.mem_range.mp hi
      have hdeg_lt : (Q i u).natDegree < r j - 1 := by
        dsimp only [Q]
        have hdeg_lin : (Polynomial.C ((n j : ℂ)⁻¹) * Polynomial.X -
            Polynomial.C ((rem u : ℂ) / (n j : ℂ))).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        have hdeg_map : ((choosePoly (r j - i - 1)).map (algebraMap ℚ ℂ)).natDegree ≤
            r j - i - 1 :=
          (Polynomial.natDegree_map_le).trans (natDegree_choosePoly _).le
        exact ((Polynomial.natDegree_comp_le).trans (Nat.mul_le_mul hdeg_map hdeg_lin)).trans_lt
          (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, zero_mul]
    · intro h0; exact absurd (Finset.mem_range.mpr hrj1) h0

/-- **Theorem `\ref{structure_theorem}` asymptotic form (`main.tex`, Eq. `(\ref{wave_j})`)**:
for `r j ≥ 2`, `W_{n_j}(t) - P_j(ξ_j; t) t^{r_j - 1} / (r_j - 1)! = O(t^{r_j - 2})`. -/
theorem sylvesterWave_asymptotic {k : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X])
    (j : Fin k) (hn : ∀ l, 2 ≤ n l) (hr : ∀ l, 1 ≤ r l) (hrj2 : 2 ≤ r j)
    (hcop : Pairwise fun i l ↦ Nat.Coprime (n i) (n l)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t →
      ‖(sylvesterWave n r m p j t : ℂ) -
          waveLeadingCoeff n r m p j (t : ℤ) * (t : ℂ) ^ (r j - 1) /
            ((r j - 1).factorial : ℂ)‖ ≤ C * (t : ℝ) ^ (r j - 2) := by
  obtain ⟨α, hper, hdecomp, htop⟩ := sylvesterWave_quasiPoly n r m p j hn hr hcop
  have hnj0 : 0 < n j := by have := hn j; omega
  have hper_mod : ∀ (s : Fin (r j)) (t : ℕ), α s (t : ℤ) = α s ((t % n j : ℕ) : ℤ) := by
    intro s t
    have hmul : ∀ q : ℕ, ∀ u : ℤ, α s (u + (q : ℤ) * (n j : ℤ)) = α s u := by
      intro q; induction q with
      | zero => intro u; simp
      | succ q ih =>
        intro u
        rw [show u + ((q + 1 : ℕ) : ℤ) * (n j : ℤ) = (u + (q : ℤ) * (n j : ℤ)) + (n j : ℤ) by
          push_cast; ring, hper, ih]
    have hdmN : t = t % n j + (t / n j) * n j := by
      have h := Nat.mod_add_div t (n j); rw [mul_comm] at h; exact h.symm
    have hdm : (t : ℤ) = ((t % n j : ℕ) : ℤ) + ((t / n j : ℕ) : ℤ) * (n j : ℤ) := by
      exact_mod_cast hdmN
    rw [hdm, hmul]
  let top : Fin (r j) := ⟨r j - 1, by omega⟩
  let C : ℝ := ∑ s ∈ Finset.univ.erase top, ∑ u ∈ Finset.range (n j), ‖α s (u : ℤ)‖
  refine ⟨C, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
    fun t ht ↦ ?_⟩
  rw [hdecomp t, ← Finset.add_sum_erase Finset.univ
    (fun s : Fin (r j) ↦ α s (t : ℤ) * (t : ℂ) ^ (s : ℕ)) (Finset.mem_univ top)]
  have htop_eq : α top (t : ℤ) * (t : ℂ) ^ (top : ℕ) =
      waveLeadingCoeff n r m p j (t : ℤ) * (t : ℂ) ^ (r j - 1) / ((r j - 1).factorial : ℂ) := by
    rw [htop (t : ℤ), div_mul_eq_mul_div]
  rw [htop_eq, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  have hs_le : (s : ℕ) ≤ r j - 2 := by
    have hne : s ≠ top := (Finset.mem_erase.mp hs).1
    have hlt := s.2
    have hne_val : s.1 ≠ r j - 1 := fun h ↦ hne (Fin.ext h)
    omega
  rw [norm_mul, norm_pow, Complex.norm_natCast, hper_mod s t]
  have hle_sum : ‖α s ((t % n j : ℕ) : ℤ)‖ ≤ ∑ u ∈ Finset.range (n j), ‖α s (u : ℤ)‖ :=
    Finset.single_le_sum (f := fun u : ℕ ↦ ‖α s (u : ℤ)‖) (fun u _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr (Nat.mod_lt t hnj0))
  have hpow_le : (t : ℝ) ^ (s : ℕ) ≤ (t : ℝ) ^ (r j - 2) :=
    pow_le_pow_right₀ (by exact_mod_cast ht) hs_le
  exact mul_le_mul hle_sum hpow_le (pow_nonneg (Nat.cast_nonneg t) _)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- **Source erratum counterexample (`main.tex`, Theorem `\ref{structure_theorem}`, line 226)**:
the printed upper limit `r_j - 1` (instead of `n_j - 1`) in `P_j(\xi_j)` yields an empty sum
(`0`) whenever `r_j = 1`, contradicting the true leading coefficient `W_2(0; (1, 2)) = 1/4`
for `A = (1, 2)` (`m = 1, n = ![2], r = ![1], p = 1`, satisfying `gcd(A) = 1`). -/
theorem structure_theorem_upper_limit_counterexample :
    let n : Fin 1 → ℕ := ![2]
    let r : Fin 1 → ℕ := ![1]
    (((n 0 : ℂ) ^ r 0)⁻¹ * ∑ α ∈ Finset.Ico 1 (r 0),
        ((1 : ℚ[X]).map (algebraMap ℚ ℂ)).eval (rootOfUnity (n 0) ^ α) *
          rootOfUnity (n 0) ^ (-(α : ℤ) * (0 : ℤ)) /
          ((1 - rootOfUnity (n 0) ^ α) ^ 1 *
            ∏ l ∈ Finset.univ.erase (0 : Fin 1), (1 - rootOfUnity (n 0) ^ (α * n l)) ^ r l)) ≠
      waveLeadingCoeff n r 1 1 0 0 := by
  simp only [waveLeadingCoeff_def, Matrix.cons_val_zero, Finset.Ico_self, Finset.sum_empty,
    mul_zero, pow_one, Polynomial.map_one, Polynomial.eval_one]
  have hIco : Finset.Ico (1 : ℕ) 2 = {1} := by decide
  rw [hIco, Finset.sum_singleton]
  simp only [zpow_zero, pow_one, rootOfUnity_two]
  norm_num

/-! ### Structure Theorem Polynomial-Part Bridge (`\ref{structure_theorem}`) -/

private lemma degree_one_sub_X_Q : (1 - Polynomial.X : ℚ[X]).degree = (1 : WithBot ℕ) := by
  rw [sub_eq_add_neg, add_comm, Polynomial.degree_add_eq_left_of_degree_lt
    (by rw [Polynomial.degree_neg, Polynomial.degree_X, Polynomial.degree_one]; decide),
    Polynomial.degree_neg, Polynomial.degree_X]

private lemma dvd_sub_of_mod_eq_mod {a x y : ℚ[X]} (h : x % a = y % a) : a ∣ x - y := by
  refine ⟨x / a - y / a, ?_⟩
  have hx := EuclideanDomain.mod_add_div x a
  have hy := EuclideanDomain.mod_add_div y a
  rw [h] at hx
  calc x - y = (y % a + a * (x / a)) - (y % a + a * (y / a)) := by rw [hx, hy]
    _ = a * (x / a - y / a) := by ring

/-- **Structure Theorem polynomial-part bridge (`main.tex`, Theorem `\ref{structure_theorem}`,
lines 219--229)**: whenever a denumerant generating function `1 / ∏_i (1 - X^{A_i})` equals the
reduced form `p(X) / ((1 - X)^m ∏_j (1 - X^{n_j})^{r_j})`, the `q`-partial fraction polynomial
wave `qpfPolyWave n r m p t` coincides with `polyWave t A` (`W_1(t; A)` in Eq. `(\ref{W1})`)
for all `t : ℚ`. -/
theorem qpfPolyWave_eq_polyWave_of_genFun_eq {k rA : ℕ} (n r : Fin k → ℕ) (m : ℕ) (p : ℚ[X])
    (A : Fin rA → ℕ) (hA : ∀ i, 1 ≤ A i) (hn : ∀ j, 2 ≤ n j)
    (hgen : algebraMap ℚ[X] (RatFunc ℚ) p /
        ((1 - RatFunc.X) ^ m * ∏ j : Fin k, (1 - RatFunc.X ^ n j) ^ r j) =
      1 / ∏ i : Fin rA, (1 - RatFunc.X ^ A i))
    (t : ℚ) :
    qpfPolyWave n r m p t = polyWave t A := by
  set s : ℕ := ∑ j : Fin k, r j
  set M : ℕ := max (m + s) rA
  have h1X_ne : (1 - RatFunc.X : RatFunc ℚ) ≠ 0 := by
    have h0 : (1 - Polynomial.X : ℚ[X]) ≠ 0 := fun h ↦ by
      have hc := congrArg (Polynomial.eval (0 : ℚ)) h; simp at hc
    simpa only [map_sub, map_one, RatFunc.algebraMap_X] using RatFunc.algebraMap_ne_zero h0
  have hpsi_ne : ∀ d : ℕ, 1 ≤ d → algebraMap ℚ[X] (RatFunc ℚ) (psiPoly ℚ d) ≠ 0 := fun d hd ↦
    RatFunc.algebraMap_ne_zero (psiPoly_ne_zero hd)
  have hfac : ∀ d : ℕ, (1 - RatFunc.X ^ d : RatFunc ℚ) =
      (1 - RatFunc.X) * algebraMap ℚ[X] (RatFunc ℚ) (psiPoly ℚ d) := fun d ↦ by
    have h := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) (one_sub_X_mul_psiPoly (R := ℚ) d)
    simpa only [map_mul, map_sub, map_one, map_pow, RatFunc.algebraMap_X] using h.symm
  have hLHS_denom : (1 - RatFunc.X : RatFunc ℚ) ^ m *
      ∏ j : Fin k, (1 - RatFunc.X ^ n j) ^ r j =
      (1 - RatFunc.X) ^ (m + s) *
        algebraMap ℚ[X] (RatFunc ℚ) (∏ j : Fin k, psiPoly ℚ (n j) ^ r j) := by
    simp_rw [hfac, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_prod]
    simp_rw [map_pow]; dsimp only [s]; rw [pow_add]; ring
  have hRHS_denom : ∏ i : Fin rA, (1 - RatFunc.X ^ A i : RatFunc ℚ) =
      (1 - RatFunc.X) ^ rA * algebraMap ℚ[X] (RatFunc ℚ) (∏ i : Fin rA, psiPoly ℚ (A i)) := by
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_prod]
  rw [hLHS_denom, hRHS_denom] at hgen
  have hP1_ne : algebraMap ℚ[X] (RatFunc ℚ) (∏ j : Fin k, psiPoly ℚ (n j) ^ r j) ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      rw [map_pow]; exact pow_ne_zero _ (hpsi_ne _ (by have := hn j; omega))
  have hP2_ne : algebraMap ℚ[X] (RatFunc ℚ) (∏ i : Fin rA, psiPoly ℚ (A i)) ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hpsi_ne _ (hA i)
  -- Clear denominators in `RatFunc ℚ` and pull back to `ℚ[X]`
  have hpoly_eq : p * (1 - Polynomial.X) ^ (M - (m + s)) * (∏ i : Fin rA, psiPoly ℚ (A i)) =
      (1 - Polynomial.X) ^ (M - rA) * (∏ j : Fin k, psiPoly ℚ (n j) ^ r j) := by
    apply RatFunc.algebraMap_injective ℚ
    simp only [map_mul, map_pow, map_sub, map_one, RatFunc.algebraMap_X]
    have hmul := congrArg (· * ((1 - RatFunc.X) ^ M *
        algebraMap ℚ[X] (RatFunc ℚ) (∏ j : Fin k, psiPoly ℚ (n j) ^ r j) *
        algebraMap ℚ[X] (RatFunc ℚ) (∏ i : Fin rA, psiPoly ℚ (A i)))) hgen
    have h1M : (1 - RatFunc.X : RatFunc ℚ) ^ M =
        (1 - RatFunc.X) ^ (m + s) * (1 - RatFunc.X) ^ (M - (m + s)) := by
      rw [← pow_add, Nat.add_sub_of_le (le_max_left _ _)]
    have h2M : (1 - RatFunc.X : RatFunc ℚ) ^ M =
        (1 - RatFunc.X) ^ rA * (1 - RatFunc.X) ^ (M - rA) := by
      rw [← pow_add, Nat.add_sub_of_le (le_max_right _ _)]
    have hne1 : (1 - RatFunc.X : RatFunc ℚ) ^ (m + s) ≠ 0 := pow_ne_zero _ h1X_ne
    have hne2 : (1 - RatFunc.X : RatFunc ℚ) ^ rA ≠ 0 := pow_ne_zero _ h1X_ne
    have hL : algebraMap ℚ[X] (RatFunc ℚ) p /
          ((1 - RatFunc.X) ^ (m + s) *
            algebraMap ℚ[X] (RatFunc ℚ) (∏ j : Fin k, psiPoly ℚ (n j) ^ r j)) *
          ((1 - RatFunc.X) ^ M *
            algebraMap ℚ[X] (RatFunc ℚ) (∏ j : Fin k, psiPoly ℚ (n j) ^ r j) *
            algebraMap ℚ[X] (RatFunc ℚ) (∏ i : Fin rA, psiPoly ℚ (A i))) =
        algebraMap ℚ[X] (RatFunc ℚ) p * (1 - RatFunc.X) ^ (M - (m + s)) *
          algebraMap ℚ[X] (RatFunc ℚ) (∏ i : Fin rA, psiPoly ℚ (A i)) := by
      rw [h1M]; field_simp [hne1, hP1_ne]
    have hR : 1 / ((1 - RatFunc.X) ^ rA *
            algebraMap ℚ[X] (RatFunc ℚ) (∏ i : Fin rA, psiPoly ℚ (A i))) *
          ((1 - RatFunc.X) ^ M *
            algebraMap ℚ[X] (RatFunc ℚ) (∏ j : Fin k, psiPoly ℚ (n j) ^ r j) *
            algebraMap ℚ[X] (RatFunc ℚ) (∏ i : Fin rA, psiPoly ℚ (A i))) =
        (1 - RatFunc.X) ^ (M - rA) *
          algebraMap ℚ[X] (RatFunc ℚ) (∏ j : Fin k, psiPoly ℚ (n j) ^ r j) := by
      rw [h2M]; field_simp [hne2, hP2_ne]
    rw [hL, hR] at hmul; exact hmul
  -- Compare principal parts modulo `(1 - X)^M` via `polyEval`
  have hpartL := qpfPolyPart_eq_polyEval n r m p (fun j ↦ by have := hn j; omega)
  have hpartR := polyEval_inv_prod_psiPoly_eq A hA
  have hcop1 : IsCoprime (∏ j : Fin k, psiPoly ℚ (n j) ^ r j) ((1 - Polynomial.X) ^ M) :=
    (IsCoprime.prod_left fun j _ ↦
      (isCoprime_one_sub_X_psiPoly (K := ℚ) (by have := hn j; omega)).symm.pow_left).pow_right
  have hcop2 : IsCoprime (∏ i : Fin rA, psiPoly ℚ (A i)) ((1 - Polynomial.X) ^ M) :=
    (IsCoprime.prod_left fun i _ ↦
      (isCoprime_one_sub_X_psiPoly (K := ℚ) (hA i)).symm).pow_right
  have hdvd1M : (1 - Polynomial.X : ℚ[X]) ^ M ∣
      (1 - Polynomial.X) ^ (M - (m + s)) * qpfPolyPart n r m p *
        (∏ j : Fin k, psiPoly ℚ (n j) ^ r j) -
        p * (1 - Polynomial.X) ^ (M - (m + s)) := by
    have hcop_ms : IsCoprime (∏ j : Fin k, psiPoly ℚ (n j) ^ r j)
        ((1 - Polynomial.X) ^ (m + s)) :=
      (IsCoprime.prod_left fun j _ ↦
        (isCoprime_one_sub_X_psiPoly (K := ℚ) (by have := hn j; omega)).symm.pow_left).pow_right
    have hpe := polyEval_mul_mod_eq p hcop_ms
    rw [← hpartL] at hpe
    obtain ⟨q1, hq1⟩ := dvd_sub_of_mod_eq_mod hpe
    refine ⟨q1, ?_⟩
    have hpow : (1 - Polynomial.X : ℚ[X]) ^ M =
        (1 - Polynomial.X) ^ (M - (m + s)) * (1 - Polynomial.X) ^ (m + s) := by
      rw [← pow_add, Nat.sub_add_cancel (le_max_left _ _)]
    rw [hpow]; linear_combination ((1 - Polynomial.X : ℚ[X]) ^ (M - (m + s))) * hq1
  have hdvd2M : (1 - Polynomial.X : ℚ[X]) ^ M ∣
      (1 - Polynomial.X) ^ (M - rA) * qpfPolyPart A (fun _ ↦ 1) 0 1 *
        (∏ i : Fin rA, psiPoly ℚ (A i)) -
        (1 - Polynomial.X) ^ (M - rA) := by
    have hcop_rA : IsCoprime (∏ i : Fin rA, psiPoly ℚ (A i)) ((1 - Polynomial.X) ^ rA) :=
      (IsCoprime.prod_left fun i _ ↦
        (isCoprime_one_sub_X_psiPoly (K := ℚ) (hA i)).symm).pow_right
    have hpe := polyEval_mul_mod_eq (1 : ℚ[X]) hcop_rA
    rw [hpartR] at hpe
    obtain ⟨q2, hq2⟩ := dvd_sub_of_mod_eq_mod hpe
    refine ⟨q2, ?_⟩
    have hpow : (1 - Polynomial.X : ℚ[X]) ^ M =
        (1 - Polynomial.X) ^ (M - rA) * (1 - Polynomial.X) ^ rA := by
      rw [← pow_add, Nat.sub_add_cancel (le_max_right _ _)]
    rw [hpow]; linear_combination ((1 - Polynomial.X : ℚ[X]) ^ (M - rA)) * hq2
  have hprod_eq : (1 - Polynomial.X) ^ (M - (m + s)) * qpfPolyPart n r m p =
      (1 - Polynomial.X) ^ (M - rA) * qpfPolyPart A (fun _ ↦ 1) 0 1 := by
    have hd0 : (1 - Polynomial.X : ℚ[X]) ^ M ∣
        ((1 - Polynomial.X) ^ (M - (m + s)) * qpfPolyPart n r m p -
          (1 - Polynomial.X) ^ (M - rA) * qpfPolyPart A (fun _ ↦ 1) 0 1) *
          ((∏ j : Fin k, psiPoly ℚ (n j) ^ r j) * (∏ i : Fin rA, psiPoly ℚ (A i))) := by
      obtain ⟨q1, hq1⟩ := hdvd1M
      obtain ⟨q2, hq2⟩ := hdvd2M
      refine ⟨q1 * (∏ i : Fin rA, psiPoly ℚ (A i)) - q2 * (∏ j : Fin k, psiPoly ℚ (n j) ^ r j), ?_⟩
      linear_combination
        (∏ i : Fin rA, psiPoly ℚ (A i)) * hq1 - (∏ j : Fin k, psiPoly ℚ (n j) ^ r j) * hq2 +
          hpoly_eq
    have hdvd : (1 - Polynomial.X : ℚ[X]) ^ M ∣
        (1 - Polynomial.X) ^ (M - (m + s)) * qpfPolyPart n r m p -
          (1 - Polynomial.X) ^ (M - rA) * qpfPolyPart A (fun _ ↦ 1) 0 1 :=
      (hcop1.mul_left hcop2).symm.dvd_of_dvd_mul_right hd0
    have hdegL : ((1 - Polynomial.X) ^ (M - (m + s)) * qpfPolyPart n r m p).degree <
        (M : WithBot ℕ) := by
      rcases Nat.eq_zero_or_pos (m + s) with h0 | hpos
      · have hzero : qpfPolyPart n r m p = 0 := by rw [qpfPolyPart_def, h0]; simp
        rw [hzero, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe M
      · have hdeg1 : ((1 - Polynomial.X : ℚ[X]) ^ (M - (m + s))).degree =
            ((M - (m + s) : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_pow, degree_one_sub_X_Q, nsmul_eq_mul, mul_one]
        have hdeg2 : (qpfPolyPart n r m p).degree < ((m + s : ℕ) : WithBot ℕ) := by
          rw [qpfPolyPart_def]
          refine (Polynomial.degree_sum_le _ _).trans_lt
            ((Finset.sup_lt_iff (WithBot.bot_lt_coe (m + s))).mpr fun j hj ↦ ?_)
          have hjlt : j < m + s := Finset.mem_range.mp hj
          refine ((Polynomial.degree_mul_le _ _).trans
            (add_le_add Polynomial.degree_C_le le_rfl)).trans_lt ?_
          rw [zero_add, Polynomial.degree_pow, degree_one_sub_X_Q, nsmul_eq_mul, mul_one]
          exact WithBot.coe_lt_coe.mpr hjlt
        refine (Polynomial.degree_mul_le _ _).trans_lt ?_
        rw [hdeg1]
        refine (WithBot.add_lt_add_left WithBot.coe_ne_bot hdeg2).trans_eq ?_
        change (((M - (m + s) + (m + s) : ℕ) : WithBot ℕ)) = (M : WithBot ℕ)
        rw [Nat.sub_add_cancel (le_max_left _ _)]
    have hdegR : ((1 - Polynomial.X) ^ (M - rA) * qpfPolyPart A (fun _ ↦ 1) 0 1).degree <
        (M : WithBot ℕ) := by
      rcases Nat.eq_zero_or_pos rA with h0 | hpos
      · have hzero : qpfPolyPart A (fun _ ↦ 1) 0 1 = 0 := by
          rw [qpfPolyPart_def]; simp [h0]
        rw [hzero, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe M
      · have hdeg1 : ((1 - Polynomial.X : ℚ[X]) ^ (M - rA)).degree =
            ((M - rA : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_pow, degree_one_sub_X_Q, nsmul_eq_mul, mul_one]
        have hdeg2 : (qpfPolyPart A (fun _ ↦ 1) 0 1).degree < (rA : WithBot ℕ) := by
          rw [qpfPolyPart_def]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one, zero_add]
          refine (Polynomial.degree_sum_le _ _).trans_lt
            ((Finset.sup_lt_iff (WithBot.bot_lt_coe rA)).mpr fun j hj ↦ ?_)
          have hjlt : j < rA := Finset.mem_range.mp hj
          refine ((Polynomial.degree_mul_le _ _).trans
            (add_le_add Polynomial.degree_C_le le_rfl)).trans_lt ?_
          rw [zero_add, Polynomial.degree_pow, degree_one_sub_X_Q, nsmul_eq_mul, mul_one]
          exact WithBot.coe_lt_coe.mpr hjlt
        refine (Polynomial.degree_mul_le _ _).trans_lt ?_
        rw [hdeg1]
        refine (WithBot.add_lt_add_left WithBot.coe_ne_bot hdeg2).trans_eq ?_
        change (((M - rA + rA : ℕ) : WithBot ℕ)) = (M : WithBot ℕ)
        rw [Nat.sub_add_cancel (le_max_right _ _)]
    have hdegM : ((1 - Polynomial.X : ℚ[X]) ^ M).degree = (M : WithBot ℕ) := by
      rw [Polynomial.degree_pow, degree_one_sub_X_Q, nsmul_eq_mul, mul_one]
    have hsub_deg : ((1 - Polynomial.X) ^ (M - (m + s)) * qpfPolyPart n r m p -
        (1 - Polynomial.X) ^ (M - rA) * qpfPolyPart A (fun _ ↦ 1) 0 1).degree <
        ((1 - Polynomial.X : ℚ[X]) ^ M).degree := by
      rw [hdegM]; exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hdegL hdegR)
    refine sub_eq_zero.mp ?_
    by_contra hne
    exact not_le_of_gt hsub_deg (Polynomial.degree_le_of_dvd hdvd hne)
  -- Compose with `1 - X` to equate coefficients of `(1 - X)^a`
  have hcomp := congrArg (fun q : ℚ[X] ↦ q.comp (1 - Polynomial.X)) hprod_eq
  have hcomp_1X : (1 - Polynomial.X : ℚ[X]).comp (1 - Polynomial.X) = Polynomial.X := by
    simp [Polynomial.sub_comp]
  have hcomp_L : ((1 - Polynomial.X) ^ (M - (m + s)) * qpfPolyPart n r m p).comp
      (1 - Polynomial.X) =
      ∑ j ∈ Finset.range (m + s),
        Polynomial.C (qpfCoeff n r p j) * Polynomial.X ^ (M - (m + s) + j) := by
    rw [Polynomial.mul_comp, Polynomial.pow_comp, hcomp_1X, qpfPolyPart_def,
      Polynomial.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, hcomp_1X, pow_add]; ring
  have hcomp_R : ((1 - Polynomial.X) ^ (M - rA) * qpfPolyPart A (fun _ ↦ 1) 0 1).comp
      (1 - Polynomial.X) =
      ∑ j ∈ Finset.range rA,
        Polynomial.C (qpfCoeff A (fun _ ↦ 1) 1 j) * Polynomial.X ^ (M - rA + j) := by
    rw [Polynomial.mul_comp, Polynomial.pow_comp, hcomp_1X, qpfPolyPart_def,
      Polynomial.sum_comp, Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, hcomp_1X, pow_add]; ring
  rw [hcomp_L, hcomp_R] at hcomp
  rw [polyWave_eq_qpfPolyWave t A hA, qpfPolyWave_def, qpfPolyWave_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, zero_add]
  have hsum_eq : ∀ (N0 : ℕ) (hN0 : N0 ≤ M) (c : ℕ → ℚ),
      ∑ j ∈ Finset.range N0, c j * ratChoose (t + (N0 - j - 1 : ℕ)) (N0 - j - 1) =
      ∑ a ∈ Finset.range M,
        (∑ j ∈ Finset.range N0, Polynomial.C (c j) * Polynomial.X ^ (M - N0 + j)).coeff a *
          ratChoose (t + (M - a - 1 : ℕ)) (M - a - 1) := by
    intro N0 hN0 c
    have hcoeff : ∀ a : ℕ,
        (∑ j ∈ Finset.range N0, Polynomial.C (c j) * Polynomial.X ^ (M - N0 + j)).coeff a =
          if M - N0 ≤ a ∧ a < M then c (a - (M - N0)) else 0 := fun a ↦ by
      have hms := map_sum (Polynomial.lcoeff ℚ a)
        (fun j ↦ Polynomial.C (c j) * Polynomial.X ^ (M - N0 + j)) (Finset.range N0)
      change (∑ j ∈ Finset.range N0, Polynomial.C (c j) * Polynomial.X ^ (M - N0 + j)).coeff a =
        ∑ j ∈ Finset.range N0, (Polynomial.C (c j) * Polynomial.X ^ (M - N0 + j)).coeff a at hms
      rw [hms]
      simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases ha : M - N0 ≤ a ∧ a < M
      · simp only [ha, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single (a - (M - N0))]
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), mul_one]
        · intro b _ hb; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · simp only [ha, ↓reduceIte]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hblt : b < N0 := Finset.mem_range.mp hb
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), mul_zero]
    simp_rw [hcoeff, ite_mul, zero_mul, ← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ ↦ M - N0 + j)
      (fun j hj ↦ by
        have hjlt : j < N0 := Finset.mem_range.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun a ha ↦ by
        have ha2 := (Finset.mem_filter.mp ha).2
        exact ⟨a - (M - N0), Finset.mem_range.mpr (by omega), by omega⟩)
      (fun j hj ↦ by
        have := Finset.mem_range.mp hj
        rw [show M - N0 + j - (M - N0) = j by omega,
          show M - (M - N0 + j) - 1 = N0 - j - 1 by omega])
  change ∑ j ∈ Finset.range (m + s),
      qpfCoeff n r p j * ratChoose (t + (m + s - j - 1 : ℕ)) (m + s - j - 1) = _
  rw [hsum_eq (m + s) (le_max_left _ _) (qpfCoeff n r p),
    hsum_eq rA (le_max_right _ _) (qpfCoeff A (fun _ ↦ 1) 1), hcomp]

/-- **Structure Theorem (`main.tex`, Theorem `\ref{structure_theorem}`, lines 219--229)**:
for any denumerant `d(t; A)` whose generating function is written in reduced form
`p(X) / ((1 - X)^m ∏_j (1 - X^{n_j})^{r_j})`, we have the exact Sylvester wave decomposition
`d(t; A) = W_1(t; A) + ∑_j W_{n_j}(t; A)` with `W_1(t; A) = polyWave t A` (Eq. `(\ref{W1})`). -/
theorem denumerant_eq_polyWave_add_sylvesterWaves {k rA : ℕ} (n r : Fin k → ℕ) (m : ℕ)
    (p : ℚ[X]) (A : Fin rA → ℕ) (hA : ∀ i, 1 ≤ A i) (hn : ∀ j, 2 ≤ n j) (hr : ∀ j, 1 ≤ r j)
    (hcop : Pairwise fun i j ↦ Nat.Coprime (n i) (n j))
    (hdeg : p.degree < ((m + ∑ j : Fin k, r j * n j : ℕ) : WithBot ℕ))
    (hgen : algebraMap ℚ[X] (RatFunc ℚ) p /
        ((1 - RatFunc.X) ^ m * ∏ j : Fin k, (1 - RatFunc.X ^ n j) ^ r j) =
      1 / ∏ i : Fin rA, (1 - RatFunc.X ^ A i))
    (t : ℕ) :
    (denumerant t A : ℚ) =
      polyWave (t : ℚ) A + ∑ j : Fin k, sylvesterWave n r m p j t := by
  rw [← ratGenCoeff_eq_denumerant n r m p A (fun j ↦ by have := hn j; omega) hA hgen t,
    ratGenCoeff_eq_wave_decomp n r m p hn hr hcop hdeg t,
    qpfPolyWave_eq_polyWave_of_genFun_eq n r m p A hA hn hgen (t : ℚ)]

end Papers.arxiv_2104_10989
