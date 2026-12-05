module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Araujo-Voces, Víctor Quesada, "An
   exact, unconditional, nuisance-agnostic test for contingency tables", arXiv:2110.14315 (v1),
   https://arxiv.org/abs/2110.14315. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# General $(d + 1) \times m$ Contingency Table Two-Sided m-Test

This module formalizes the two-sided m-test probability distribution, closed-form simplex
evaluation, row-shift recurrence, marginal normalization, and Proof 3 erratum repair for general
$(d + 1) \times m$ contingency tables from the Supplementary Material of Araujo-Voces and Quesada
(`arXiv:2110.14315v1`, *Definitions* and *Proofs 3–4*).

## Main Results
- `iteratedSimplexIntegral`, `iteratedSimplexIntegral_eq`: recursive definition and closed-form
  factorial evaluation of the $d$-fold nested simplex integral over $0 \le l_d \le \cdots \le l_1
  \le u$.
- `twoSidedDByMProb`, `twoSidedDByMProb_eq_factorial`, `twoSidedDByMProb_two_rows`: exact
  nuisance-marginalized probability of a $(d + 1) \times m$ table, row/column permutation
  invariance, and specialization to the $2 \times m$ Beta-integral formula at $d = 1$.
- `twoSidedDByMProb_allLastRowTable`, `erratum_proof3_counterexample`: sharp closed form
  $d!\,(\sum_j n_j)! / (d + \sum_j n_j)! = \binom{d + \sum_j n_j}{d}^{-1}$ for tables concentrated
  in the last row, together with an explicit $3 \times 1$ counterexample ($1/3 \ne 1$) refuting the
  paper's Proof 3 formula $d! / (1 + \sum_j n_j)$.
- `multinomial_step_rows01`, `twoSidedDByMProb_step_rows01`, `twoSidedDByMProb_step_rows`:
  adjacent and arbitrary two-row shift recurrences (Proof 4 and Note 2).
- `dByMTableFinset`, `sum_twoSidedDByMProb_eq_one`: proof that the two-sided probabilities sum to
  $1$ over all $(d + 1) \times m$ tables with fixed column marginals.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2110_14315

open scoped BigOperators

/-! ### Iterated Simplex Integral -/

/-- The nested $(d + 1)$-row simplex integral
$\int_0^u (u - l_1)^{a_0} \int_0^{l_1} (l_1 - l_2)^{a_1} \cdots l_d^{a_d}\, dl_d \cdots dl_1$
appearing in the nuisance-marginalized $(d + 1) \times m$ contingency table probability. -/
@[expose]
noncomputable def iteratedSimplexIntegral : ∀ (d : ℕ), (Fin (d + 1) → ℕ) → ℝ → ℝ
  | 0, a, u => u ^ a 0
  | d + 1, a, u =>
      ∫ l in (0 : ℝ)..u, (u - l) ^ a 0 * iteratedSimplexIntegral d (fun i ↦ a i.succ) l

@[simp]
theorem iteratedSimplexIntegral_zero (a : Fin (0 + 1) → ℕ) (u : ℝ) :
    iteratedSimplexIntegral 0 a u = u ^ a 0 := rfl

@[simp]
theorem iteratedSimplexIntegral_succ (d : ℕ) (a : Fin (d + 2) → ℕ) (u : ℝ) :
    iteratedSimplexIntegral (d + 1) a u =
      ∫ l in (0 : ℝ)..u, (u - l) ^ a 0 * iteratedSimplexIntegral d (fun i ↦ a i.succ) l := rfl

private lemma beta_nat_succ_nat_succ (p q : ℕ) :
    ProbabilityTheory.beta ((p + 1 : ℕ) : ℝ) ((q + 1 : ℕ) : ℝ) =
      ((p.factorial * q.factorial : ℝ) / ((p + q + 1).factorial : ℝ)) := by
  have hp : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
  have hq : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  rw [ProbabilityTheory.beta_eq_betaIntegralReal _ _ hp hq,
    Complex.betaIntegral_eq_Gamma_mul_div _ _ (by exact_mod_cast hp) (by exact_mod_cast hq)]
  have hsum : (((p + 1 : ℕ) : ℝ) : ℂ) + (((q + 1 : ℕ) : ℝ) : ℂ) =
      ((p + q + 1 : ℕ) : ℂ) + 1 := by
    push_cast
    ring
  have hp1 : (((p + 1 : ℕ) : ℝ) : ℂ) = (p : ℂ) + 1 := by push_cast; ring
  have hq1 : (((q + 1 : ℕ) : ℝ) : ℂ) = (q : ℂ) + 1 := by push_cast; ring
  rw [hsum, hp1, hq1, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial, ← Nat.cast_mul]
  have hcast : (((p.factorial * q.factorial : ℕ) : ℂ) / (((p + q + 1).factorial : ℕ) : ℂ)) =
      ((((p.factorial * q.factorial : ℕ) : ℝ) / (((p + q + 1).factorial : ℕ) : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re, Nat.cast_mul]

private lemma integral_one_sub_pow_mul_pow (p q : ℕ) (u : ℝ) :
    ∫ l in (0 : ℝ)..u, (u - l) ^ q * l ^ p =
      u ^ (p + q + 1) * ((p.factorial * q.factorial : ℝ) / ((p + q + 1).factorial : ℝ)) := by
  have hscale : u * ∫ t in (0 : ℝ)..1, (u - u * t) ^ q * (u * t) ^ p =
      ∫ l in (0 : ℝ)..u, (u - l) ^ q * l ^ p := by
    have h := intervalIntegral.mul_integral_comp_mul_left
      (f := fun l ↦ (u - l) ^ q * l ^ p) (a := 0) (b := 1) (c := u)
    simpa [mul_zero, mul_one] using h
  have hrew : ∫ t in (0 : ℝ)..1, (u - u * t) ^ q * (u * t) ^ p =
      u ^ (p + q) * ∫ t in (0 : ℝ)..1, t ^ p * (1 - t) ^ q := by
    have hfun : (fun t : ℝ ↦ (u - u * t) ^ q * (u * t) ^ p) =
        fun t : ℝ ↦ u ^ (p + q) * (t ^ p * (1 - t) ^ q) := by
      ext t
      have h1 : u - u * t = u * (1 - t) := by ring
      rw [h1, mul_pow, mul_pow, pow_add]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
  have hbeta : ∫ t in (0 : ℝ)..1, t ^ p * (1 - t) ^ q =
      ProbabilityTheory.beta ((p + 1 : ℕ) : ℝ) ((q + 1 : ℕ) : ℝ) := by
    have hfun : (fun t : ℝ ↦ t ^ p * (1 - t) ^ q) =
        fun t : ℝ ↦ t ^ (((p + 1 : ℕ) : ℝ) - 1) * (1 - t) ^ (((q + 1 : ℕ) : ℝ) - 1) := by
      ext t
      have hp' : ((p + 1 : ℕ) : ℝ) - 1 = (p : ℝ) := by push_cast; ring
      have hq' : ((q + 1 : ℕ) : ℝ) - 1 = (q : ℝ) := by push_cast; ring
      rw [hp', hq', Real.rpow_natCast, Real.rpow_natCast]
    rw [hfun]
    exact TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) (by positivity)
  rw [← hscale, hrew, hbeta, beta_nat_succ_nat_succ, ← mul_assoc, ← pow_succ']

/-- Closed-form evaluation of the $(d + 1)$-row iterated simplex integral (`mtest.tex`,
Supplementary Material, *Definitions*). -/
theorem iteratedSimplexIntegral_eq (d : ℕ) (a : Fin (d + 1) → ℕ) {u : ℝ} (hu : 0 ≤ u) :
    iteratedSimplexIntegral d a u =
      u ^ (d + ∑ i : Fin (d + 1), a i) *
        ((∏ i : Fin (d + 1), (a i).factorial : ℝ) /
          ((d + ∑ i : Fin (d + 1), a i).factorial : ℝ)) := by
  induction d generalizing u with
  | zero =>
      simp only [iteratedSimplexIntegral_zero]
      have hs : ∑ i : Fin (0 + 1), a i = a 0 := Fin.sum_univ_one a
      have hp : (∏ i : Fin (0 + 1), ((a i).factorial : ℝ)) = ((a 0).factorial : ℝ) :=
        Fin.prod_univ_one (fun i ↦ ((a i).factorial : ℝ))
      rw [hs, hp]
      simp only [zero_add]
      have hfac : ((a 0).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [div_self hfac, mul_one]
  | succ d ih =>
      rcases eq_or_lt_of_le hu with rfl | _
      · simp only [iteratedSimplexIntegral_succ, intervalIntegral.integral_same]
        have hpos : d + 1 + ∑ i : Fin (d + 2), a i ≠ 0 := by omega
        rw [zero_pow hpos, zero_mul]
      · set a' : Fin (d + 1) → ℕ := fun i ↦ a i.succ
        set S' : ℕ := d + ∑ i : Fin (d + 1), a' i
        have hsum : d + 1 + ∑ i : Fin (d + 2), a i = S' + a 0 + 1 := by
          rw [Fin.sum_univ_succ]
          dsimp [a', S']
          omega
        have hprod : (∏ i : Fin (d + 2), (a i).factorial : ℝ) =
            ((a 0).factorial : ℝ) * (∏ i : Fin (d + 1), (a' i).factorial : ℝ) := by
          simp only [Fin.prod_univ_succ]
          rfl
        rw [iteratedSimplexIntegral_succ]
        have hcongr : ∫ l in (0 : ℝ)..u, (u - l) ^ a 0 * iteratedSimplexIntegral d a' l =
            ∫ l in (0 : ℝ)..u, ((u - l) ^ a 0 * l ^ S') *
              ((∏ i : Fin (d + 1), (a' i).factorial : ℝ) / (S'.factorial : ℝ)) := by
          refine intervalIntegral.integral_congr fun l hl ↦ ?_
          rw [Set.uIcc_of_le hu] at hl
          rw [ih a' hl.1]
          dsimp [S']
          ring
        rw [hcongr, intervalIntegral.integral_mul_const, integral_one_sub_pow_mul_pow S' (a 0),
          hsum, hprod]
        have hS' : (S'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hS']

/-! ### General $(d + 1) \times m$ Two-Sided m-Test Probability -/

/-- The two-sided m-test probability of observing a $(d + 1) \times m$ contingency table `o`
under the uniform Dirichlet prior on the $d$-dimensional probability simplex (`mtest.tex`,
Supplementary Material, *Definitions*). -/
@[expose]
noncomputable def twoSidedDByMProb {d m : ℕ} (o : Matrix (Fin (d + 1)) (Fin m) ℕ) : ℝ :=
  (d.factorial : ℝ) *
    (∏ j : Fin m, (Nat.multinomial Finset.univ (fun i : Fin (d + 1) ↦ o i j) : ℝ)) *
    iteratedSimplexIntegral d (fun i : Fin (d + 1) ↦ ∑ j : Fin m, o i j) 1

theorem twoSidedDByMProb_def {d m : ℕ} (o : Matrix (Fin (d + 1)) (Fin m) ℕ) :
    twoSidedDByMProb o =
      (d.factorial : ℝ) *
        (∏ j : Fin m, (Nat.multinomial Finset.univ (fun i : Fin (d + 1) ↦ o i j) : ℝ)) *
        iteratedSimplexIntegral d (fun i : Fin (d + 1) ↦ ∑ j : Fin m, o i j) 1 := rfl

/-- Closed-form factorial expression for `twoSidedDByMProb`. -/
theorem twoSidedDByMProb_eq_factorial {d m : ℕ} (o : Matrix (Fin (d + 1)) (Fin m) ℕ) :
    twoSidedDByMProb o =
      (d.factorial : ℝ) *
        (∏ j : Fin m, (Nat.multinomial Finset.univ (fun i : Fin (d + 1) ↦ o i j) : ℝ)) *
        ((∏ i : Fin (d + 1), (∑ j : Fin m, o i j).factorial : ℝ) /
          ((d + ∑ i : Fin (d + 1), ∑ j : Fin m, o i j).factorial : ℝ)) := by
  rw [twoSidedDByMProb_def, iteratedSimplexIntegral_eq _ _ zero_le_one, one_pow, one_mul]

/-- Every $(d + 1) \times m$ contingency table has strictly positive m-test probability. -/
theorem twoSidedDByMProb_pos {d m : ℕ} (o : Matrix (Fin (d + 1)) (Fin m) ℕ) :
    0 < twoSidedDByMProb o := by
  rw [twoSidedDByMProb_eq_factorial]
  have hd : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hmult : 0 < ∏ j : Fin m, (Nat.multinomial Finset.univ (fun i : Fin (d + 1) ↦ o i j) : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (@Nat.multinomial_pos _ Finset.univ _)
  have hnum : 0 < (∏ i : Fin (d + 1), ((∑ j : Fin m, o i j).factorial : ℝ)) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hden : 0 < ((d + ∑ i : Fin (d + 1), ∑ j : Fin m, o i j).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

/-- A degenerate $1 \times m$ table ($d = 0$) has probability $1$. -/
theorem twoSidedDByMProb_zero_rows {m : ℕ} (o : Matrix (Fin 1) (Fin m) ℕ) :
    twoSidedDByMProb o = 1 := by
  rw [twoSidedDByMProb_def, iteratedSimplexIntegral_zero]
  have hmult : ∀ j : Fin m, Nat.multinomial Finset.univ (fun i : Fin 1 ↦ o i j) = 1 := by
    intro j
    have hfun : (fun i : Fin 1 ↦ o i j) = Pi.single (0 : Fin 1) (o 0 j) := by
      ext i
      rw [Fin.eq_zero i, Pi.single_eq_same]
    rw [hfun, Nat.multinomial_single]
  simp only [hmult, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, one_pow, mul_one]

private lemma multinomial_univ_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → ℕ) :
    Nat.multinomial Finset.univ (fun i ↦ f (σ i)) = Nat.multinomial Finset.univ f := by
  have h1 := Nat.multinomial_spec (s := Finset.univ) (f := fun i ↦ f (σ i))
  have h2 := Nat.multinomial_spec (s := Finset.univ) (f := f)
  have hprod : ∏ i : Fin n, (f (σ i)).factorial = ∏ i : Fin n, (f i).factorial :=
    Equiv.prod_comp σ (fun i ↦ (f i).factorial)
  have hsum : ∑ i : Fin n, f (σ i) = ∑ i : Fin n, f i :=
    Equiv.sum_comp σ f
  rw [hprod, hsum, ← h2] at h1
  exact Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun i _ ↦ Nat.factorial_pos _) h1

/-- Invariance of `twoSidedDByMProb` under permutation of outcome rows. -/
theorem twoSidedDByMProb_perm_rows {d m : ℕ} (σ : Equiv.Perm (Fin (d + 1)))
    (o : Matrix (Fin (d + 1)) (Fin m) ℕ) :
    twoSidedDByMProb (o.submatrix σ id) = twoSidedDByMProb o := by
  rw [twoSidedDByMProb_eq_factorial, twoSidedDByMProb_eq_factorial]
  simp only [Matrix.submatrix_apply, id_eq]
  have hmult : ∀ j : Fin m,
      Nat.multinomial Finset.univ (fun i : Fin (d + 1) ↦ o (σ i) j) =
        Nat.multinomial Finset.univ (fun i : Fin (d + 1) ↦ o i j) :=
    fun j ↦ multinomial_univ_comp_perm σ (fun i ↦ o i j)
  have hprod : (∏ i : Fin (d + 1), (∑ j : Fin m, o (σ i) j).factorial : ℝ) =
      (∏ i : Fin (d + 1), (∑ j : Fin m, o i j).factorial : ℝ) := by
    exact_mod_cast Equiv.prod_comp σ (fun i ↦ (∑ j : Fin m, o i j).factorial)
  have hsum : ∑ i : Fin (d + 1), ∑ j : Fin m, o (σ i) j =
      ∑ i : Fin (d + 1), ∑ j : Fin m, o i j :=
    Equiv.sum_comp σ (fun i ↦ ∑ j : Fin m, o i j)
  simp only [hmult, hprod, hsum]

/-- Invariance of `twoSidedDByMProb` under permutation of experiment columns. -/
theorem twoSidedDByMProb_perm_cols {d m : ℕ} (τ : Equiv.Perm (Fin m))
    (o : Matrix (Fin (d + 1)) (Fin m) ℕ) :
    twoSidedDByMProb (o.submatrix id τ) = twoSidedDByMProb o := by
  rw [twoSidedDByMProb_def, twoSidedDByMProb_def]
  simp only [Matrix.submatrix_apply, id_eq]
  have hmult : ∏ j : Fin m, (Nat.multinomial Finset.univ (fun i : Fin (d + 1) ↦ o i (τ j)) : ℝ) =
      ∏ j : Fin m, (Nat.multinomial Finset.univ (fun i : Fin (d + 1) ↦ o i j) : ℝ) :=
    Equiv.prod_comp τ (fun j ↦ (Nat.multinomial Finset.univ (fun i : Fin (d + 1) ↦ o i j) : ℝ))
  have hrow : ∀ i : Fin (d + 1), ∑ j : Fin m, o i (τ j) = ∑ j : Fin m, o i j :=
    fun i ↦ Equiv.sum_comp τ (fun j ↦ o i j)
  simp only [hmult, hrow]

/-- At $d = 1$ ($2 \times m$ contingency table), `twoSidedDByMProb` reduces to the product of
binomial coefficients times the $1$-dimensional Beta integral (`mtest.tex`, Eq. (2)). -/
theorem twoSidedDByMProb_two_rows {m : ℕ} (s f : Fin m → ℕ) :
    twoSidedDByMProb (Matrix.of ![s, f]) =
      (∏ j : Fin m, ((s j + f j).choose (s j) : ℝ)) *
        ∫ θ in (0 : ℝ)..1, θ ^ (∑ j : Fin m, s j) * (1 - θ) ^ (∑ j : Fin m, f j) := by
  rw [twoSidedDByMProb_def, Nat.factorial_one, Nat.cast_one, one_mul]
  have hmult : ∀ j : Fin m,
      Nat.multinomial Finset.univ (fun i : Fin 2 ↦ Matrix.of ![s, f] i j) =
        (s j + f j).choose (s j) := by
    intro j
    have hfun : (fun i : Fin 2 ↦ Matrix.of ![s, f] i j) = ![s j, f j] := by
      ext i
      fin_cases i <;> rfl
    rw [hfun, Nat.multinomial_univ_two,
      Nat.choose_eq_factorial_div_factorial (Nat.le_add_right (s j) (f j)),
      Nat.add_sub_cancel_left]
  have hint : iteratedSimplexIntegral 1
      (fun i : Fin 2 ↦ ∑ j : Fin m, Matrix.of ![s, f] i j) 1 =
      ∫ θ in (0 : ℝ)..1, θ ^ (∑ j : Fin m, s j) * (1 - θ) ^ (∑ j : Fin m, f j) := by
    simp only [iteratedSimplexIntegral_succ, iteratedSimplexIntegral_zero, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun θ : ℝ ↦ θ ^ (∑ j : Fin m, s j) * (1 - θ) ^ (∑ j : Fin m, f j))
      (a := 0) (b := 1) (d := 1)
    simpa [sub_zero, sub_self, sub_sub_cancel] using hsub
  simp only [hmult, hint]

/-! ### Multinomial Ratio Identity (Note 2) -/

/-- Shifting one count from row $1$ to row $0$ multiplies a multinomial coefficient by
$c_1 / (c_0 + 1)$ (`mtest.tex`, Note 2). -/
theorem multinomial_step_rows01 {d : ℕ} (c : Fin (d + 2) → ℕ) (hc1 : 1 ≤ c 1) :
    (Nat.multinomial Finset.univ
      (Function.update (Function.update c 0 (c 0 + 1)) 1 (c 1 - 1)) : ℝ) =
      (c 1 : ℝ) / (c 0 + 1 : ℝ) * (Nat.multinomial Finset.univ c : ℝ) := by
  set c' : Fin (d + 2) → ℕ := Function.update (Function.update c 0 (c 0 + 1)) 1 (c 1 - 1)
  have h01 : (0 : Fin (d + 2)) ≠ 1 := Fin.zero_ne_one
  have hc'0 : c' 0 = c 0 + 1 := by simp [c', h01]
  have hc'1 : c' 1 = c 1 - 1 := by simp [c']
  have hc'tail : ∀ k : Fin d, c' k.succ.succ = c k.succ.succ := by
    intro k
    have hk0 : k.succ.succ ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
    have hk1 : k.succ.succ ≠ (1 : Fin (d + 2)) := by
      rw [← Fin.succ_zero_eq_one]
      exact Fin.succ_inj.ne.mpr (Fin.succ_ne_zero k)
    simp [c', hk0, hk1]
  have hsum : ∑ i : Fin (d + 2), c' i = ∑ i : Fin (d + 2), c i := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.succ_zero_eq_one, hc'0, hc'1, hc'tail]
    omega
  have hprod : c 1 * ∏ i : Fin (d + 2), (c' i).factorial =
      (c 0 + 1) * ∏ i : Fin (d + 2), (c i).factorial := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.succ_zero_eq_one, hc'0, hc'1, hc'tail]
    have hf0 : (c 0 + 1).factorial = (c 0 + 1) * (c 0).factorial := Nat.factorial_succ (c 0)
    have hf1 : (c 1).factorial = c 1 * (c 1 - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hc1, Nat.factorial_succ, Nat.sub_add_cancel hc1]
    rw [hf0, hf1]
    set P : ℕ := (c 0).factorial * ((c 1 - 1).factorial * ∏ x : Fin d, (c x.succ.succ).factorial)
    have hL : c 1 * ((c 0 + 1) * (c 0).factorial *
        ((c 1 - 1).factorial * ∏ x : Fin d, (c x.succ.succ).factorial)) =
        c 1 * (c 0 + 1) * P := by
      dsimp [P]
      ring
    have hR : (c 0 + 1) * ((c 0).factorial *
        (c 1 * (c 1 - 1).factorial * ∏ x : Fin d, (c x.succ.succ).factorial)) =
        c 1 * (c 0 + 1) * P := by
      dsimp [P]
      ring
    exact hL.trans hR.symm
  have hnat : (c 0 + 1) * Nat.multinomial Finset.univ c' = c 1 * Nat.multinomial Finset.univ c := by
    have hpos : 0 < (c 0 + 1) * ∏ i : Fin (d + 2), (c' i).factorial :=
      Nat.mul_pos (Nat.succ_pos _) (Finset.prod_pos fun i _ ↦ Nat.factorial_pos _)
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    calc
      ((c 0 + 1) * ∏ i : Fin (d + 2), (c' i).factorial) *
          ((c 0 + 1) * Nat.multinomial Finset.univ c')
        = (c 0 + 1) * ((c 0 + 1) *
            ((∏ i : Fin (d + 2), (c' i).factorial) * Nat.multinomial Finset.univ c')) := by
          ring
      _ = (c 0 + 1) * ((c 0 + 1) * (∑ i : Fin (d + 2), c' i).factorial) := by
          rw [Nat.multinomial_spec]
      _ = (c 0 + 1) * ((c 0 + 1) * (∑ i : Fin (d + 2), c i).factorial) := by
          rw [hsum]
      _ = (c 0 + 1) * ((c 0 + 1) *
            ((∏ i : Fin (d + 2), (c i).factorial) * Nat.multinomial Finset.univ c)) := by
          rw [← Nat.multinomial_spec]
      _ = (c 0 + 1) * (((c 0 + 1) * ∏ i : Fin (d + 2), (c i).factorial) *
            Nat.multinomial Finset.univ c) := by
          ring
      _ = (c 0 + 1) * ((c 1 * ∏ i : Fin (d + 2), (c' i).factorial) *
            Nat.multinomial Finset.univ c) := by
          rw [← hprod]
      _ = ((c 0 + 1) * ∏ i : Fin (d + 2), (c' i).factorial) *
            (c 1 * Nat.multinomial Finset.univ c) := by
          ring
  have hcast : ((c 0 + 1 : ℝ)) * (Nat.multinomial Finset.univ c' : ℝ) =
      (c 1 : ℝ) * (Nat.multinomial Finset.univ c : ℝ) := by
    exact_mod_cast hnat
  have hne : (c 0 + 1 : ℝ) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hne]
  linarith [mul_comm (Nat.multinomial Finset.univ c' : ℝ) (c 0 + 1 : ℝ)]

/-! ### Proof 3: Last-Row Concentration Formula and Erratum Repair -/

/-- The $(d + 1) \times m$ contingency table with column marginals `n` concentrated in the last
row `Fin.last d` and zeros in all earlier rows. -/
@[expose]
def allLastRowTable {d m : ℕ} (n : Fin m → ℕ) : Matrix (Fin (d + 1)) (Fin m) ℕ :=
  Matrix.of fun i j ↦ if i = Fin.last d then n j else 0

@[simp]
theorem allLastRowTable_apply {d m : ℕ} (n : Fin m → ℕ) (i : Fin (d + 1)) (j : Fin m) :
    allLastRowTable (d := d) n i j = if i = Fin.last d then n j else 0 := rfl

/-- Sharp closed form for the probability of a $(d + 1) \times m$ contingency table with all
observations in the final row (`mtest.tex`, Supplementary Material, Proof 3 repair). -/
theorem twoSidedDByMProb_allLastRowTable {d m : ℕ} (n : Fin m → ℕ) :
    twoSidedDByMProb (allLastRowTable (d := d) n) =
      ((d.factorial : ℝ) * ((∑ j : Fin m, n j).factorial : ℝ)) /
        ((d + ∑ j : Fin m, n j).factorial : ℝ) := by
  rw [twoSidedDByMProb_eq_factorial]
  have hmult : ∀ j : Fin m,
      Nat.multinomial Finset.univ (fun i : Fin (d + 1) ↦ allLastRowTable (d := d) n i j) = 1 := by
    intro j
    have hfun : (fun i : Fin (d + 1) ↦ allLastRowTable (d := d) n i j) =
        Pi.single (Fin.last d) (n j) := by
      ext i
      by_cases hi : i = Fin.last d
      · subst hi
        simp
      · simp [hi]
    rw [hfun, Nat.multinomial_single]
  have hrow : ∀ i : Fin (d + 1),
      ∑ j : Fin m, allLastRowTable (d := d) n i j =
        if i = Fin.last d then ∑ j : Fin m, n j else 0 := by
    intro i
    by_cases hi : i = Fin.last d <;> simp [hi]
  have hprod : (∏ i : Fin (d + 1), (∑ j : Fin m, allLastRowTable (d := d) n i j).factorial : ℝ) =
      ((∑ j : Fin m, n j).factorial : ℝ) := by
    suffices hnat : ∏ i : Fin (d + 1), (∑ j : Fin m, allLastRowTable (d := d) n i j).factorial =
        (∑ j : Fin m, n j).factorial by exact_mod_cast hnat
    simp only [hrow]
    rw [Finset.prod_eq_single (Fin.last d)]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hsum : ∑ i : Fin (d + 1), ∑ j : Fin m, allLastRowTable (d := d) n i j =
      ∑ j : Fin m, n j := by
    simp only [hrow]
    rw [Finset.sum_eq_single (Fin.last d)]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp only [hmult, hprod, hsum, Nat.cast_one, Finset.prod_const_one, mul_one, mul_div_assoc]

/-- Equivalent binomial-coefficient form $1 / \binom{d + \sum_j n_j}{d}$ for
`twoSidedDByMProb_allLastRowTable`. -/
theorem twoSidedDByMProb_allLastRowTable_eq_inv_choose {d m : ℕ} (n : Fin m → ℕ) :
    twoSidedDByMProb (allLastRowTable (d := d) n) =
      1 / (((d + ∑ j : Fin m, n j).choose d : ℝ)) := by
  rw [twoSidedDByMProb_allLastRowTable]
  set N : ℕ := ∑ j : Fin m, n j
  have hchoose : (d + N).choose d * (d.factorial * N.factorial) = (d + N).factorial := by
    have h := Nat.add_choose_mul_factorial_mul_factorial d N
    rw [Nat.choose_symm_add]
    calc
      (d + N).choose N * (d.factorial * N.factorial) =
          (d + N).choose N * d.factorial * N.factorial := by ring
      _ = (d + N).factorial := h
  have hcast : ((d + N).choose d : ℝ) * ((d.factorial : ℝ) * (N.factorial : ℝ)) =
      ((d + N).factorial : ℝ) := by
    exact_mod_cast hchoose
  have hden1 : ((d + N).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hden2 : ((d + N).choose d : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_right d N)))
  rw [div_eq_div_iff hden1 hden2, one_mul, ← hcast]
  ring

/-- Explicit $3 \times 1$ counterexample ($d = 2$, $m = 1$, $n_0 = 1$) refuting Proof 3 of the
Supplementary Material (`mtest.tex`, line 256), which claims $P = d! / (1 + \sum_j n_j) = 1$,
whereas the exact probability is $1 / 3$. -/
theorem erratum_proof3_counterexample :
    twoSidedDByMProb (allLastRowTable (d := 2) (fun _ : Fin 1 ↦ 1)) = 1 / 3 ∧
      ((2 : ℕ).factorial : ℝ) / (1 + (∑ _j : Fin 1, (1 : ℕ) : ℕ) : ℝ) = 1 := by
  rw [twoSidedDByMProb_allLastRowTable]
  norm_num

/-! ### Proof 4: Row-Shift Recurrence for $(d + 2) \times m$ Tables -/

private def shiftRowsMatrix {d m : ℕ} (o : Matrix (Fin (d + 2)) (Fin m) ℕ)
    (r₁ r₂ : Fin (d + 2)) (j : Fin m) : Matrix (Fin (d + 2)) (Fin m) ℕ :=
  Matrix.of fun i k ↦
    if k = j then
      Function.update (Function.update (fun r ↦ o r j) r₁ (o r₁ j + 1)) r₂ (o r₂ j - 1) i
    else o i k

/-- Row-shift recurrence between rows $0$ and $1$ in column $j$ (`mtest.tex`, Supplementary
Material, Proof 4). -/
theorem twoSidedDByMProb_step_rows01 {d m : ℕ} (o : Matrix (Fin (d + 2)) (Fin m) ℕ)
    (j : Fin m) (ho1j : 1 ≤ o 1 j) :
    twoSidedDByMProb
        (Matrix.of fun i k ↦
          if k = j then
            Function.update (Function.update (fun r ↦ o r j) 0 (o 0 j + 1)) 1 (o 1 j - 1) i
          else o i k) =
      (((o 1 j : ℝ) * (1 + (∑ k : Fin m, o 0 k : ℕ) : ℝ)) /
        (((o 0 j + 1 : ℝ)) * ((∑ k : Fin m, o 1 k : ℕ) : ℝ))) *
        twoSidedDByMProb o := by
  set o' : Matrix (Fin (d + 2)) (Fin m) ℕ := shiftRowsMatrix o 0 1 j
  change twoSidedDByMProb o' = _
  have h01 : (0 : Fin (d + 2)) ≠ 1 := Fin.zero_ne_one
  have ho'col_j : (fun i : Fin (d + 2) ↦ o' i j) =
      Function.update (Function.update (fun r ↦ o r j) 0 (o 0 j + 1)) 1 (o 1 j - 1) := by
    ext i
    simp [o', shiftRowsMatrix]
  have ho'col_ne : ∀ k : Fin m, k ≠ j → (fun i : Fin (d + 2) ↦ o' i k) = (fun i ↦ o i k) := by
    intro k hk
    ext i
    simp [o', shiftRowsMatrix, hk]
  have hmult_prod :
      (∏ k : Fin m, (Nat.multinomial Finset.univ (fun i : Fin (d + 2) ↦ o' i k) : ℝ)) =
        ((o 1 j : ℝ) / (o 0 j + 1 : ℝ)) *
          (∏ k : Fin m, (Nat.multinomial Finset.univ (fun i : Fin (d + 2) ↦ o i k) : ℝ)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ho'col_j,
      multinomial_step_rows01 (fun r ↦ o r j) ho1j]
    have hrest :
        (∏ k ∈ Finset.univ.erase j,
          (Nat.multinomial Finset.univ (fun i : Fin (d + 2) ↦ o' i k) : ℝ)) =
        (∏ k ∈ Finset.univ.erase j,
          (Nat.multinomial Finset.univ (fun i : Fin (d + 2) ↦ o i k) : ℝ)) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [ho'col_ne k (Finset.ne_of_mem_erase hk)]
    rw [hrest]
    ring
  have hrow0 : ∑ k : Fin m, o' 0 k = (∑ k : Fin m, o 0 k) + 1 := by
    have hfun : (fun k : Fin m ↦ o' 0 k) = Function.update (fun k ↦ o 0 k) j (o 0 j + 1) := by
      ext k
      by_cases hk : k = j
      · subst hk; simp [o', shiftRowsMatrix, h01]
      · simp [o', shiftRowsMatrix, hk]
    rw [hfun, Finset.sum_update_of_mem (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ (fun k ↦ o 0 k) (Finset.mem_univ j),
      Finset.sdiff_singleton_eq_erase]
    ring
  have hrow1 : ∑ k : Fin m, o' 1 k = (∑ k : Fin m, o 1 k) - 1 := by
    have hfun : (fun k : Fin m ↦ o' 1 k) = Function.update (fun k ↦ o 1 k) j (o 1 j - 1) := by
      ext k
      by_cases hk : k = j
      · subst hk; simp [o', shiftRowsMatrix]
      · simp [o', shiftRowsMatrix, hk]
    have hle : o 1 j ≤ ∑ k : Fin m, o 1 k :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    rw [hfun, Finset.sum_update_of_mem (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ (fun k ↦ o 1 k) (Finset.mem_univ j),
      Finset.sdiff_singleton_eq_erase]
    omega
  have hrow_tail : ∀ r : Fin d, ∑ k : Fin m, o' r.succ.succ k = ∑ k : Fin m, o r.succ.succ k := by
    intro r
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hr0 : r.succ.succ ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
    have hr1 : r.succ.succ ≠ (1 : Fin (d + 2)) := by
      rw [← Fin.succ_zero_eq_one]
      exact Fin.succ_inj.ne.mpr (Fin.succ_ne_zero r)
    by_cases hk : k = j
    · subst hk; simp [o', shiftRowsMatrix, hr0, hr1]
    · simp [o', shiftRowsMatrix, hk]
  have hsum1_pos : 1 ≤ ∑ k : Fin m, o 1 k :=
    le_trans ho1j (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
  have htot : ∑ i : Fin (d + 2), ∑ k : Fin m, o' i k = ∑ i : Fin (d + 2), ∑ k : Fin m, o i k := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.succ_zero_eq_one, hrow0, hrow1, hrow_tail]
    omega
  have hfac_prod :
      (∏ i : Fin (d + 2), (∑ k : Fin m, o' i k).factorial : ℝ) =
        ((1 + (∑ k : Fin m, o 0 k : ℕ) : ℝ) / ((∑ k : Fin m, o 1 k : ℕ) : ℝ)) *
          (∏ i : Fin (d + 2), (∑ k : Fin m, o i k).factorial : ℝ) := by
    simp only [Fin.prod_univ_succ, Fin.succ_zero_eq_one, hrow0, hrow1, hrow_tail]
    have hf0 : (((∑ k : Fin m, o 0 k) + 1).factorial : ℝ) =
        (1 + (∑ k : Fin m, o 0 k : ℕ) : ℝ) * ((∑ k : Fin m, o 0 k).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hf1 : ((∑ k : Fin m, o 1 k).factorial : ℝ) =
        ((∑ k : Fin m, o 1 k : ℕ) : ℝ) * (((∑ k : Fin m, o 1 k) - 1).factorial : ℝ) := by
      have hnat : (∑ k : Fin m, o 1 k).factorial =
          (∑ k : Fin m, o 1 k) * ((∑ k : Fin m, o 1 k) - 1).factorial := by
        conv_lhs => rw [← Nat.sub_add_cancel hsum1_pos, Nat.factorial_succ,
          Nat.sub_add_cancel hsum1_pos]
      exact_mod_cast hnat
    have hs1_ne : ((∑ k : Fin m, o 1 k : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    rw [hf0, hf1]
    field_simp [hs1_ne]
  rw [twoSidedDByMProb_eq_factorial o', twoSidedDByMProb_eq_factorial o,
    hmult_prod, hfac_prod, htot]
  have h0j_ne : (o 0 j + 1 : ℝ) ≠ 0 := by positivity
  have hs1_ne : ((∑ k : Fin m, o 1 k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden_ne : (((d + 1 + ∑ i : Fin (d + 2), ∑ k : Fin m, o i k).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [h0j_ne, hs1_ne, hden_ne]

/-- General row-shift recurrence between any two distinct rows `r₁ ≠ r₂` in column `j`. -/
theorem twoSidedDByMProb_step_rows {d m : ℕ} (o : Matrix (Fin (d + 2)) (Fin m) ℕ)
    {r₁ r₂ : Fin (d + 2)} (hr : r₁ ≠ r₂) (j : Fin m) (ho2j : 1 ≤ o r₂ j) :
    twoSidedDByMProb
        (Matrix.of fun i k ↦
          if k = j then
            Function.update (Function.update (fun r ↦ o r j) r₁ (o r₁ j + 1)) r₂ (o r₂ j - 1) i
          else o i k) =
      (((o r₂ j : ℝ) * (1 + (∑ k : Fin m, o r₁ k : ℕ) : ℝ)) /
        (((o r₁ j + 1 : ℝ)) * ((∑ k : Fin m, o r₂ k : ℕ) : ℝ))) *
        twoSidedDByMProb o := by
  let σ₁ : Equiv.Perm (Fin (d + 2)) := Equiv.swap 0 r₁
  have hσ₁_0 : σ₁ 0 = r₁ := Equiv.swap_apply_left 0 r₁
  have hσ₁_symm_r₂ : σ₁.symm r₂ ≠ 0 := by
    intro h
    have : r₂ = σ₁ 0 := (Equiv.symm_apply_eq σ₁).mp h
    exact hr (hσ₁_0.symm.trans this.symm)
  let σ₂ : Equiv.Perm (Fin (d + 2)) := Equiv.swap 1 (σ₁.symm r₂)
  have hσ₂_0 : σ₂ 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one hσ₁_symm_r₂.symm
  have hσ₂_1 : σ₂ 1 = σ₁.symm r₂ := Equiv.swap_apply_left 1 (σ₁.symm r₂)
  let σ : Equiv.Perm (Fin (d + 2)) := σ₂.trans σ₁
  have hσ0 : σ 0 = r₁ := by simp [σ, hσ₂_0, hσ₁_0]
  have hσ1 : σ 1 = r₂ := by simp [σ, hσ₂_1]
  have hsub :
      (shiftRowsMatrix o r₁ r₂ j).submatrix σ id = shiftRowsMatrix (o.submatrix σ id) 0 1 j := by
    ext i k
    simp only [Matrix.submatrix_apply, id_eq, shiftRowsMatrix, Matrix.of_apply]
    by_cases hk : k = j
    · simp only [hk, ↓reduceIte]
      by_cases hi1 : i = 1
      · subst hi1
        simp [hσ1]
      · have hσi_r₂ : σ i ≠ r₂ := fun h ↦ hi1 (σ.injective (h.trans hσ1.symm))
        rw [Function.update_of_ne hi1, Function.update_of_ne hσi_r₂]
        by_cases hi0 : i = 0
        · subst hi0
          simp [hσ0]
        · have hσi_r₁ : σ i ≠ r₁ := fun h ↦ hi0 (σ.injective (h.trans hσ0.symm))
          rw [Function.update_of_ne hi0, Function.update_of_ne hσi_r₁]
    · simp [hk]
  have hstep := twoSidedDByMProb_step_rows01 (o.submatrix σ id) j
    (by simpa [Matrix.submatrix_apply, hσ1] using ho2j)
  change twoSidedDByMProb (shiftRowsMatrix o r₁ r₂ j) = _
  rw [← twoSidedDByMProb_perm_rows σ (shiftRowsMatrix o r₁ r₂ j), hsub]
  change twoSidedDByMProb (shiftRowsMatrix (o.submatrix σ id) 0 1 j) = _ at hstep
  rw [hstep, twoSidedDByMProb_perm_rows σ o]
  simp only [Matrix.submatrix_apply, id_eq, hσ0, hσ1]

/-! ### Marginal Normalization over Fixed-Column-Total Tables -/

private def colTableOf {d m : ℕ} (c : Fin m → Fin (d + 1) → ℕ) :
    Matrix (Fin (d + 1)) (Fin m) ℕ :=
  Matrix.of fun i j ↦ c j i

@[simp]
private lemma colTableOf_apply {d m : ℕ} (c : Fin m → Fin (d + 1) → ℕ)
    (i : Fin (d + 1)) (j : Fin m) :
    colTableOf c i j = c j i := rfl

private lemma colTableOf_injective {d m : ℕ} : Function.Injective (@colTableOf d m) := by
  intro c₁ c₂ h
  funext j i
  exact congrFun (congrFun h i) j

/-- The finite set of all $(d + 1) \times m$ contingency tables with prescribed column marginals
`n : Fin m → ℕ`. -/
def dByMTableFinset (d : ℕ) {m : ℕ} (n : Fin m → ℕ) :
    Finset (Matrix (Fin (d + 1)) (Fin m) ℕ) :=
  (Fintype.piFinset fun j : Fin m ↦
    Finset.piAntidiag (Finset.univ : Finset (Fin (d + 1))) (n j)).map
    ⟨colTableOf, colTableOf_injective⟩

@[simp]
theorem mem_dByMTableFinset {d m : ℕ} {n : Fin m → ℕ} {o : Matrix (Fin (d + 1)) (Fin m) ℕ} :
    o ∈ dByMTableFinset d n ↔ ∀ j : Fin m, ∑ i : Fin (d + 1), o i j = n j := by
  simp only [dByMTableFinset, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_piAntidiag,
    Finset.mem_univ, implies_true, and_true, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨c, hc, rfl⟩ j
    exact hc j
  · intro ho
    refine ⟨fun j i ↦ o i j, ho, ?_⟩
    ext i j
    rfl

private def simplexCoords : ∀ (d : ℕ), (Fin d → ℝ) → ℝ → (Fin (d + 1) → ℝ)
  | 0, _, u => fun _ ↦ u
  | d + 1, l, u =>
      Fin.cons (α := fun _ ↦ ℝ) (u - l 0) (simplexCoords d (fun i ↦ l i.succ) (l 0))

private lemma sum_simplexCoords :
    ∀ (d : ℕ) (l : Fin d → ℝ) (u : ℝ), ∑ i : Fin (d + 1), simplexCoords d l u i = u
  | 0, _, u => by simp [simplexCoords]
  | d + 1, l, u => by
      rw [simplexCoords, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, sum_simplexCoords d]
      ring

private lemma continuous_simplexCoords :
    ∀ (d : ℕ) (i : Fin (d + 1)), Continuous fun p : (Fin d → ℝ) × ℝ ↦ simplexCoords d p.1 p.2 i
  | 0, _ => continuous_snd
  | d + 1, i => by
      refine Fin.cases ?_ ?_ i
      · exact continuous_snd.sub ((continuous_apply 0).comp continuous_fst)
      · intro j
        have hcomp : Continuous fun p : (Fin (d + 1) → ℝ) × ℝ ↦
            ((fun k : Fin d ↦ p.1 k.succ), p.1 0) :=
          (continuous_pi fun k ↦ (continuous_apply k.succ).comp continuous_fst).prodMk
            ((continuous_apply 0).comp continuous_fst)
        exact (continuous_simplexCoords d j).comp hcomp

private noncomputable def simplexIntegralOp : ∀ (d : ℕ), ((Fin d → ℝ) → ℝ) → ℝ → ℝ
  | 0, F, _ => F Fin.elim0
  | d + 1, F, u =>
      ∫ l₀ in (0 : ℝ)..u, simplexIntegralOp d (fun l' ↦ F (Fin.cons (α := fun _ ↦ ℝ) l₀ l')) l₀

private lemma continuous_simplexIntegralOp :
    ∀ (d : ℕ) {X : Type*} [TopologicalSpace X] {F : X → (Fin d → ℝ) → ℝ}
      (_hF : Continuous F.uncurry) {s : X → ℝ} (_hs : Continuous s),
      Continuous fun x ↦ simplexIntegralOp d (F x) (s x)
  | 0, X, _, _, hF, _, _ =>
      hF.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : X ↦ Fin.elim0))
  | d + 1, X, _, F, hF, _, hs => by
      have hG : Continuous
          (fun p : (X × ℝ) × (Fin d → ℝ) ↦ F p.1.1 (Fin.cons (α := fun _ ↦ ℝ) p.1.2 p.2)) := by
        have harg : Continuous
            fun p : (X × ℝ) × (Fin d → ℝ) ↦ (p.1.1, Fin.cons (α := fun _ ↦ ℝ) p.1.2 p.2) := by
          refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun i ↦ ?_)
          refine Fin.cases ?_ ?_ i
          · exact continuous_snd.comp continuous_fst
          · intro j
            exact (continuous_apply j).comp continuous_snd
        exact hF.comp harg
      have hIH := continuous_simplexIntegralOp d (X := X × ℝ)
        (F := fun q l' ↦ F q.1 (Fin.cons (α := fun _ ↦ ℝ) q.2 l')) hG continuous_snd
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun x l₀ ↦ simplexIntegralOp d (fun l' ↦ F x (Fin.cons (α := fun _ ↦ ℝ) l₀ l')) l₀)
        hIH hs

private lemma simplexIntegralOp_const_mul :
    ∀ (d : ℕ) (c : ℝ) (F : (Fin d → ℝ) → ℝ) (u : ℝ),
      simplexIntegralOp d (fun l ↦ c * F l) u = c * simplexIntegralOp d F u
  | 0, _, _, _ => rfl
  | d + 1, c, F, u => by
      simp only [simplexIntegralOp, simplexIntegralOp_const_mul d c,
        intervalIntegral.integral_const_mul]

private lemma continuous_sum_simplexIntegralOp {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin (d + 1) → ℝ) → ℝ) (hf : ∀ x ∈ s, Continuous (f x)) :
    Continuous fun l₀ : ℝ ↦
      ∑ x ∈ s, simplexIntegralOp d (fun l' ↦ f x (Fin.cons (α := fun _ ↦ ℝ) l₀ l')) l₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_cont : Continuous fun l₀ : ℝ ↦
          simplexIntegralOp d (fun l' ↦ f a (Fin.cons (α := fun _ ↦ ℝ) l₀ l')) l₀ := by
        have hF : Continuous
            (fun p : ℝ × (Fin d → ℝ) ↦ f a (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2)) := by
          have hcons : Continuous fun p : ℝ × (Fin d → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2 :=
            continuous_pi fun i ↦
              Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i
          exact (hf a (Finset.mem_insert_self a s)).comp hcons
        exact continuous_simplexIntegralOp d hF continuous_id
      exact ha_cont.add (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma simplexIntegralOp_sum :
    ∀ (d : ℕ) {ι : Type*} (s : Finset ι) (f : ι → (Fin d → ℝ) → ℝ),
      (∀ x ∈ s, Continuous (f x)) → ∀ (u : ℝ),
      simplexIntegralOp d (fun l ↦ ∑ x ∈ s, f x l) u = ∑ x ∈ s, simplexIntegralOp d (f x) u
  | 0 => fun _ _ _ _ ↦ rfl
  | d + 1 => fun s f hf u ↦ by
      classical
      simp only [simplexIntegralOp]
      have hcongr : ∀ t : Finset _, (∀ x ∈ t, Continuous (f x)) →
          (fun l₀ : ℝ ↦ simplexIntegralOp d
            (fun l' ↦ ∑ x ∈ t, f x (Fin.cons (α := fun _ ↦ ℝ) l₀ l')) l₀) =
          fun l₀ : ℝ ↦ ∑ x ∈ t, simplexIntegralOp d
            (fun l' ↦ f x (Fin.cons (α := fun _ ↦ ℝ) l₀ l')) l₀ := by
        intro t ht
        ext l₀
        refine simplexIntegralOp_sum d t _ (fun x hx ↦ ?_) l₀
        have hcons : Continuous fun l' : Fin d → ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) l₀ l' :=
          continuous_pi fun i ↦ Fin.cases continuous_const (fun j ↦ continuous_apply j) i
        exact (ht x hx).comp hcons
      rw [hcongr s hf]
      suffices hlin : ∀ t : Finset _, (∀ x ∈ t, Continuous (f x)) →
          ∫ l₀ in (0 : ℝ)..u,
            ∑ x ∈ t, simplexIntegralOp d (fun l' ↦ f x (Fin.cons (α := fun _ ↦ ℝ) l₀ l')) l₀ =
          ∑ x ∈ t,
            ∫ l₀ in (0 : ℝ)..u,
              simplexIntegralOp d (fun l' ↦ f x (Fin.cons (α := fun _ ↦ ℝ) l₀ l')) l₀ from
        hlin s hf
      intro t ht
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
          have ht' : ∀ x ∈ t, Continuous (f x) :=
            fun x hx ↦ ht x (Finset.mem_insert_of_mem hx)
          have ha_cont : Continuous fun l₀ : ℝ ↦
              simplexIntegralOp d (fun l' ↦ f a (Fin.cons (α := fun _ ↦ ℝ) l₀ l')) l₀ := by
            have hF : Continuous
                (fun p : ℝ × (Fin d → ℝ) ↦ f a (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2)) := by
              have hcons : Continuous fun p : ℝ × (Fin d → ℝ) ↦
                  Fin.cons (α := fun _ ↦ ℝ) p.1 p.2 :=
                continuous_pi fun i ↦
                  Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i
              exact (ht a (Finset.mem_insert_self a t)).comp hcons
            exact continuous_simplexIntegralOp d hF continuous_id
          simp only [Finset.sum_insert ha]
          rw [intervalIntegral.integral_add (ha_cont.intervalIntegrable 0 u)
              ((continuous_sum_simplexIntegralOp t f ht').intervalIntegrable 0 u),
            ih ht']

private lemma simplexIntegralOp_prod_simplexCoords :
    ∀ (d : ℕ) (a : Fin (d + 1) → ℕ) (u : ℝ),
      simplexIntegralOp d (fun l ↦ ∏ i : Fin (d + 1), (simplexCoords d l u i) ^ a i) u =
        iteratedSimplexIntegral d a u
  | 0, a, u => by
      simp [simplexIntegralOp, simplexCoords]
  | d + 1, a, u => by
      simp only [simplexIntegralOp, simplexCoords, iteratedSimplexIntegral_succ]
      congr 1 with l₀
      have hinner :
          (fun l' : Fin d → ℝ ↦
            ∏ i : Fin (d + 2),
              Fin.cons (α := fun _ ↦ ℝ) (u - Fin.cons (α := fun _ ↦ ℝ) l₀ l' 0)
                (simplexCoords d (fun k ↦ Fin.cons (α := fun _ ↦ ℝ) l₀ l' k.succ)
                  (Fin.cons (α := fun _ ↦ ℝ) l₀ l' 0)) i ^ a i) =
          fun l' : Fin d → ℝ ↦
            (u - l₀) ^ a 0 * ∏ i : Fin (d + 1), (simplexCoords d l' l₀ i) ^ a i.succ := by
        ext l'
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hinner, simplexIntegralOp_const_mul, simplexIntegralOp_prod_simplexCoords d]

/-- The two-sided probabilities sum to $1$ over all $(d + 1) \times m$ contingency tables with
fixed column marginals `n`. -/
theorem sum_twoSidedDByMProb_eq_one (d : ℕ) {m : ℕ} (n : Fin m → ℕ) :
    ∑ o ∈ dByMTableFinset d n, twoSidedDByMProb o = 1 := by
  classical
  let S : Finset (Fin m → Fin (d + 1) → ℕ) :=
    Fintype.piFinset fun j : Fin m ↦ Finset.piAntidiag (Finset.univ : Finset (Fin (d + 1))) (n j)
  have hpoint : ∀ l : Fin d → ℝ,
      (1 : ℝ) = ∑ c ∈ S,
        (∏ j : Fin m, (Nat.multinomial Finset.univ (c j) : ℝ)) *
          ∏ i : Fin (d + 1), (simplexCoords d l 1 i) ^ (∑ j : Fin m, c j i) := by
    intro l
    have h1 : (1 : ℝ) = ∏ j : Fin m, (∑ i : Fin (d + 1), simplexCoords d l 1 i) ^ (n j) := by
      simp [sum_simplexCoords d l 1]
    conv_lhs => rw [h1]
    simp_rw [Finset.sum_pow_eq_sum_piAntidiag]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    refine congrArg ((∏ j : Fin m, (Nat.multinomial Finset.univ (c j) : ℝ)) * ·) ?_
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact Finset.prod_pow_eq_pow_sum Finset.univ (fun j : Fin m ↦ c j i)
      (simplexCoords d l 1 i)
  have hcont : ∀ c ∈ S, Continuous fun l : Fin d → ℝ ↦
      (∏ j : Fin m, (Nat.multinomial Finset.univ (c j) : ℝ)) *
        ∏ i : Fin (d + 1), (simplexCoords d l 1 i) ^ (∑ j : Fin m, c j i) := by
    intro c _
    refine continuous_const.mul ?_
    induction (Finset.univ : Finset (Fin (d + 1))) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert i s hi ih =>
        simp only [Finset.prod_insert hi]
        have h1_const : Continuous fun _ : Fin d → ℝ ↦ (1 : ℝ) := continuous_const
        have hi_cont : Continuous fun l : Fin d → ℝ ↦
            (simplexCoords d l 1 i) ^ (∑ j : Fin m, c j i) :=
          ((continuous_simplexCoords d i).comp (continuous_id.prodMk h1_const)).pow _
        exact hi_cont.mul ih
  have hconst1 : (fun _ : Fin d → ℝ ↦ (1 : ℝ)) =
      fun l ↦ ∏ i : Fin (d + 1), (simplexCoords d l 1 i) ^ (0 : ℕ) := by
    ext l
    simp
  have hlhs : (d.factorial : ℝ) * simplexIntegralOp d (fun _ ↦ (1 : ℝ)) 1 = 1 := by
    rw [hconst1, simplexIntegralOp_prod_simplexCoords, iteratedSimplexIntegral_eq _ _ zero_le_one]
    simp only [Finset.sum_const_zero, add_zero, one_pow, Nat.factorial_zero, Nat.cast_one,
      Finset.prod_const_one, one_mul]
    have hd : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    exact mul_one_div_cancel hd
  have hrhs : (d.factorial : ℝ) * simplexIntegralOp d
      (fun l ↦ ∑ c ∈ S,
        (∏ j : Fin m, (Nat.multinomial Finset.univ (c j) : ℝ)) *
          ∏ i : Fin (d + 1), (simplexCoords d l 1 i) ^ (∑ j : Fin m, c j i)) 1 =
      ∑ o ∈ dByMTableFinset d n, twoSidedDByMProb o := by
    rw [simplexIntegralOp_sum d S _ hcont 1, Finset.mul_sum]
    simp only [simplexIntegralOp_const_mul, simplexIntegralOp_prod_simplexCoords]
    rw [dByMTableFinset, Finset.sum_map]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, twoSidedDByMProb_def, colTableOf_apply]
    ring
  calc
    ∑ o ∈ dByMTableFinset d n, twoSidedDByMProb o
      = (d.factorial : ℝ) * simplexIntegralOp d
          (fun l ↦ ∑ c ∈ S,
            (∏ j : Fin m, (Nat.multinomial Finset.univ (c j) : ℝ)) *
              ∏ i : Fin (d + 1), (simplexCoords d l 1 i) ^ (∑ j : Fin m, c j i)) 1 := hrhs.symm
    _ = (d.factorial : ℝ) * simplexIntegralOp d (fun _ ↦ (1 : ℝ)) 1 := by
          congr 2
          ext l
          exact (hpoint l).symm
    _ = 1 := hlhs

end Papers.arxiv_2110_14315
