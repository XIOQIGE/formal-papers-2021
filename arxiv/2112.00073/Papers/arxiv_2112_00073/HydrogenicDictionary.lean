module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael K.-H. Kiessling, Eric Ling, A.
   Shadi Tahvildar-Zadeh, "On the discrete Dirac spectrum of a point electron in the
   zero-gravity Kerr–Newman spacetime", arXiv:2112.00073, https://arxiv.org/abs/2112.00073, DOI:
   https://doi.org/10.1063/5.0084471. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2112_00073.HydrogenicSpectra

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Gordon Radial Eigenfunctions, Prüfer Endpoints, and Radial Denominator Zeros (`a → 0` Limit)

This module formalizes the radial eigenfunction theory and root-counting proof of Section 4 of
Kiessling, Ling, and Tahvildar-Zadeh (2022), `arXiv:2112.00073`, under standard Lean axioms:

1. **Terminating confluent hypergeometric polynomials (`(4.17)`)**: `confluentPoly M β`
   (`F(-M, β, X)`), its relation `confluentPoly_eq_genLaguerre` to generalized Laguerre
   polynomials `L_M^{(β - 1)}`, and the two first-order differential-recurrence identities
   `X_mul_derivative_confluentPoly` and `X_mul_derivative_confluentPoly_succ`.
2. **Gordon's radial hydrogenic eigenfunctions and Prüfer endpoints (`(4.13)`–`(4.20)`)**:
   `gordonRho`, `gordonEta`, `gordonMu`, `gordonPhi1`, `gordonPhi2`, `gordonU`, and `gordonV`,
   proof that `(gordonU M k γ, gordonV M k γ)` solves the radial Dirac eigenvalue equation
   `fhOperatorOp k γ 1 ... = (E * u, E * v)` on `(0, ∞)` (`fhOperatorOp_gordonUV`), the radial
   Prüfer formula `gordonOmegaPrincipal`, and the endpoint identities `omega_inf_eq_neg_arccos`,
   `sin_gordonOmegaPrincipal_zero`, and `gordonOmegaPrincipal_zero_branch`.
3. **Zeros of the confluent hypergeometric denominator (`Proposition 4.1`,
   `zeros_of_omega_denom`)**: Sturm–Liouville orthogonality lower bound `M - 1`, Descartes' rule
   of signs upper bound, and exact positive root count (`M` for `k < 0`, `M - 1` for `k > 0` and
   `|γ| < 1 / 2`) of `omegaDenomPoly M k γ`.

## Main declarations

* `confluentPoly`, `confluentPoly_eq_genLaguerre`, `X_mul_derivative_confluentPoly`,
  `X_mul_derivative_confluentPoly_succ`.
* `gordonRho`, `gordonEta`, `gordonMu`, `gordonPhi1`, `gordonPhi2`, `gordonU`, `gordonV`,
  `fhOperatorOp_gordonUV`.
* `gordonOmegaPrincipal`, `gordonOmegaPrincipal_eq_two_arctan_ratio`, `omega_inf_eq_neg_arccos`,
  `sin_gordonOmegaPrincipal_zero`, `gordonOmegaPrincipal_zero_branch`.
* `omegaDenomPoly`, `omegaDenomPoly_eq_gordonMu`, `zeros_of_omega_denom`.

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`), Section 4:
  eqs. `(4.12)`–`(4.20)` and Proposition `\label{zeros of Om denom prop}` (Prop. 4.1).
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial Real Set
open scoped Nat

namespace Papers.arxiv_2112_00073

noncomputable section

/-! ### 1. Terminating Confluent Hypergeometric Polynomials (`(4.17)`) -/

/-- Terminating confluent hypergeometric polynomial `F(-M, β, X)`. -/
def confluentPoly (M : ℕ) (β : ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (M + 1),
    Polynomial.C ((-1 : ℝ) ^ i * (Nat.choose M i : ℝ) /
      (∏ j ∈ Finset.range i, (β + (j : ℝ)))) * Polynomial.X ^ i

lemma confluentPoly_def (M : ℕ) (β : ℝ) :
    confluentPoly M β = ∑ i ∈ Finset.range (M + 1),
      Polynomial.C ((-1 : ℝ) ^ i * (Nat.choose M i : ℝ) /
        (∏ j ∈ Finset.range i, (β + (j : ℝ)))) * Polynomial.X ^ i := rfl

@[simp]
lemma coeff_confluentPoly (M : ℕ) (β : ℝ) (i : ℕ) :
    (confluentPoly M β).coeff i =
      if i ≤ M then
        (-1 : ℝ) ^ i * (Nat.choose M i : ℝ) / (∏ j ∈ Finset.range i, (β + (j : ℝ)))
      else 0 := by
  rw [confluentPoly_def, Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i ≤ M
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hnot
  · rw [ite_eq_right hi]
    exact Finset.sum_eq_zero fun j hj ↦ by
      simp [show i ≠ j by have := Finset.mem_range.mp hj; omega]

@[simp]
lemma eval_zero_confluentPoly (M : ℕ) (β : ℝ) :
    (confluentPoly M β).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_confluentPoly, ite_eq_left (Nat.zero_le M)]
  simp

private lemma factorial_mul_choose_eq_prod (β : ℝ) (M : ℕ) :
    ((M ! : ℝ)) * Ring.choose (β + (M : ℝ) - 1) M = ∏ j ∈ Finset.range M, (β + (j : ℝ)) := by
  induction M generalizing β with
  | zero => simp
  | succ m ih =>
    have hsm := Ring.choose_smul_choose (β + ((m + 1 : ℕ) : ℝ) - 1) (show m ≤ m + 1 by omega)
    rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
      nsmul_eq_mul] at hsm
    have harg1 : β + ((m + 1 : ℕ) : ℝ) - 1 - (m : ℝ) = β := by push_cast; ring
    have harg2 : β + ((m + 1 : ℕ) : ℝ) - 1 = (β + 1) + (m : ℝ) - 1 := by push_cast; ring
    rw [harg1, harg2] at hsm
    have hshift : ∏ j ∈ Finset.range (m + 1), (β + (j : ℝ)) =
        β * ∏ j ∈ Finset.range m, ((β + 1) + (j : ℝ)) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
      exact congrArg (β * ·) (Finset.prod_congr rfl fun j _ ↦ by ring)
    rw [hshift, ← ih (β + 1), Nat.factorial_succ, Nat.cast_mul, harg2]
    linear_combination (m ! : ℝ) * hsm

private lemma choose_mul_prod_eq_choose_mul_prod {M i : ℕ} (β : ℝ) (hi : i ≤ M) :
    (Nat.choose M i : ℝ) * (i ! : ℝ) * (∏ j ∈ Finset.range M, (β + (j : ℝ))) =
      (M ! : ℝ) * Ring.choose (β - 1 + (M : ℝ)) (M - i) *
        (∏ j ∈ Finset.range i, (β + (j : ℝ))) := by
  have hprodM := factorial_mul_choose_eq_prod β M
  have hprodi := factorial_mul_choose_eq_prod β i
  have h1 := Ring.choose_smul_choose (β - 1 + (M : ℝ)) (show M - i ≤ M by omega)
  rw [Nat.sub_sub_self hi, Nat.choose_symm hi, nsmul_eq_mul,
    show β - 1 + (M : ℝ) - ((M - i : ℕ) : ℝ) = β + (i : ℝ) - 1 by rw [Nat.cast_sub hi]; ring]
    at h1
  rw [← hprodM, ← hprodi, show β + (M : ℝ) - 1 = β - 1 + (M : ℝ) by ring]
  linear_combination (M ! : ℝ) * (i ! : ℝ) * h1

/-- Relation between `confluentPoly M β` and the generalized Laguerre polynomial
`Polynomial.genLaguerre ℝ (β - 1) M`. -/
theorem confluentPoly_eq_genLaguerre (M : ℕ) {β : ℝ} (hβ : ∀ j < M, β + (j : ℝ) ≠ 0) :
    confluentPoly M β =
      Polynomial.C ((M ! : ℝ) / (∏ j ∈ Finset.range M, (β + (j : ℝ)))) *
        Polynomial.genLaguerre ℝ (β - 1) M := by
  ext i
  rw [coeff_confluentPoly, Polynomial.coeff_C_mul, Polynomial.coeff_genLaguerre]
  by_cases hi : i ≤ M
  · rw [ite_eq_left hi, ite_eq_left hi]
    have hprodM : (∏ j ∈ Finset.range M, (β + (j : ℝ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hβ j (Finset.mem_range.mp hj)
    have hprodi : (∏ j ∈ Finset.range i, (β + (j : ℝ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hβ j (lt_of_lt_of_le (Finset.mem_range.mp hj) hi)
    have hif : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hrel := choose_mul_prod_eq_choose_mul_prod β hi
    field_simp [hprodM, hprodi, hif]
    linear_combination hrel
  · rw [ite_eq_right hi, ite_eq_right hi, mul_zero]

private lemma coeff_X_mul_derivative (P : ℝ[X]) (i : ℕ) :
    (X * P.derivative).coeff i = (i : ℝ) * P.coeff i := by
  cases i with
  | zero => simp
  | succ m => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring

/-- First-order degree-lowering derivative identity
`X * (F(-M, β, X))' = M F(-M, β, X) - M F(-M + 1, β, X)`. -/
theorem X_mul_derivative_confluentPoly (M : ℕ) (β : ℝ) :
    X * (confluentPoly M β).derivative =
      C (M : ℝ) * confluentPoly M β - C (M : ℝ) * confluentPoly (M - 1) β := by
  cases M with
  | zero => simp [confluentPoly]
  | succ m =>
    ext i
    rw [coeff_X_mul_derivative, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, coeff_confluentPoly, coeff_confluentPoly, Nat.add_sub_cancel]
    by_cases hi : i ≤ m + 1
    · rw [ite_eq_left hi]
      by_cases hi_eq : i = m + 1
      · subst hi_eq; rw [ite_eq_right (by omega : ¬ m + 1 ≤ m), mul_zero, sub_zero]
      · have him : i ≤ m := by omega
        rw [ite_eq_left him]
        have hch_nat : (m + 1 - i) * Nat.choose (m + 1) i = (m + 1) * Nat.choose m i := by
          have h1 := Nat.choose_mul (n := m + 1) (k := m + 1 - i) (s := 1) (by omega)
          rw [Nat.choose_symm hi, Nat.choose_one_right, Nat.choose_one_right,
            Nat.add_sub_cancel, show m + 1 - i - 1 = m - i by omega, Nat.choose_symm him] at h1
          linarith
        have hch : (((m + 1 : ℕ) : ℝ) - (i : ℝ)) * (Nat.choose (m + 1) i : ℝ) =
            ((m + 1 : ℕ) : ℝ) * (Nat.choose m i : ℝ) := by
          rw [← Nat.cast_sub hi]; exact_mod_cast hch_nat
        set d : ℝ := ∏ j ∈ Finset.range i, (β + (j : ℝ))
        calc (i : ℝ) * ((-1 : ℝ) ^ i * (Nat.choose (m + 1) i : ℝ) / d)
            = (((m + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) i : ℝ) -
                (((m + 1 : ℕ) : ℝ) - (i : ℝ)) * (Nat.choose (m + 1) i : ℝ)) *
                ((-1 : ℝ) ^ i / d) := by ring
          _ = (((m + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) i : ℝ) -
                ((m + 1 : ℕ) : ℝ) * (Nat.choose m i : ℝ)) * ((-1 : ℝ) ^ i / d) := by rw [hch]
          _ = ((m + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ i * (Nat.choose (m + 1) i : ℝ) / d) -
                ((m + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ i * (Nat.choose m i : ℝ) / d) := by ring
    · have him : ¬ i ≤ m := by omega
      rw [ite_eq_right hi, ite_eq_right him]; ring

/-- First-order degree-raising derivative identity
`(m + β) F(-m, β, X) + X (F(-m, β, X))' - X F(-m, β, X) = (m + β) F(-(m + 1), β, X)`. -/
theorem X_mul_derivative_confluentPoly_succ (m : ℕ) {β : ℝ}
    (hβ : ∀ j ≤ m, β + (j : ℝ) ≠ 0) :
    C ((m : ℝ) + β) * confluentPoly m β + X * (confluentPoly m β).derivative -
      X * confluentPoly m β = C ((m : ℝ) + β) * confluentPoly (m + 1) β := by
  ext i
  cases i with
  | zero => simp [coeff_confluentPoly]
  | succ j =>
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      coeff_X_mul_derivative, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
      coeff_confluentPoly, coeff_confluentPoly, coeff_confluentPoly]
    by_cases hjm : m < j
    · rw [ite_eq_right (by omega : ¬ j + 1 ≤ m), ite_eq_right (by omega : ¬ j ≤ m),
        ite_eq_right (by omega : ¬ j + 1 ≤ m + 1)]; ring
    · have hj_le : j ≤ m := not_lt.mp hjm
      by_cases hjeq : j = m
      · subst hjeq
        rw [ite_eq_right (by omega : ¬ j + 1 ≤ j), ite_eq_left le_rfl, ite_eq_left le_rfl,
          Nat.choose_self, Nat.choose_self, Nat.cast_one, Finset.prod_range_succ]
        have hp_ne : (∏ k ∈ Finset.range j, (β + (k : ℝ))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k hk ↦
            hβ k (Nat.le_of_lt (Finset.mem_range.mp hk))
        have hbj : β + (j : ℝ) ≠ 0 := hβ j le_rfl
        field_simp [hp_ne, hbj]; rw [pow_succ]; ring
      · have hj1_le : j + 1 ≤ m := by omega
        rw [ite_eq_left hj1_le, ite_eq_left hj_le,
          ite_eq_left (by omega : j + 1 ≤ m + 1), Finset.prod_range_succ]
        have hp_ne : (∏ k ∈ Finset.range j, (β + (k : ℝ))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k hk ↦
            hβ k ((Nat.le_of_lt (Finset.mem_range.mp hk)).trans hj_le)
        have hbj : β + (j : ℝ) ≠ 0 := hβ j hj_le
        have hch1 : (Nat.choose m (j + 1) : ℝ) * ((j : ℝ) + 1) =
            (Nat.choose m j : ℝ) * ((m : ℝ) - (j : ℝ)) := by
          rw [← Nat.cast_sub hj_le]; exact_mod_cast Nat.choose_succ_right_eq m j
        have hch2 : (Nat.choose (m + 1) (j + 1) : ℝ) =
            (Nat.choose m j : ℝ) + (Nat.choose m (j + 1) : ℝ) := by
          exact_mod_cast Nat.choose_succ_succ m j
        field_simp [hp_ne, hbj]; push_cast; rw [pow_succ, hch2]
        linear_combination ((-1 : ℝ) ^ j * (-1)) * hch1

/-! ### 2. Gordon's Radial Hydrogenic Eigenfunctions and Prüfer Endpoints (`(4.13)`–`(4.20)`) -/

/-- Relativistic centrifugal exponent `ρ = √(k² - γ²)`. -/
def gordonRho (k γ : ℝ) : ℝ := Real.sqrt (k ^ 2 - γ ^ 2)

lemma gordonRho_def (k γ : ℝ) : gordonRho k γ = Real.sqrt (k ^ 2 - γ ^ 2) := rfl

private lemma gordonRho_pos_sq {k γ : ℝ} (hk : |γ| < |k|) :
    0 < gordonRho k γ ∧ gordonRho k γ ^ 2 = k ^ 2 - γ ^ 2 := by
  have hsq : |γ| ^ 2 < |k| ^ 2 := sq_lt_sq.mpr (by simpa [abs_abs] using hk)
  rw [sq_abs, sq_abs] at hsq
  have hkg : 0 < k ^ 2 - γ ^ 2 := by linarith
  exact ⟨Real.sqrt_pos.mpr hkg, Real.sq_sqrt hkg.le⟩

private lemma sommerfeldEnergy_eq_div (M : ℕ) {k γ : ℝ} (hk : |γ| < |k|) :
    sommerfeldEnergy M k γ 1 =
      ((M : ℝ) + gordonRho k γ) / Real.sqrt (((M : ℝ) + gordonRho k γ) ^ 2 + γ ^ 2) := by
  have hρ_pos : 0 < gordonRho k γ := (gordonRho_pos_sq hk).1
  have hMρ_pos : 0 < (M : ℝ) + gordonRho k γ := by positivity
  set S : ℝ := Real.sqrt (((M : ℝ) + gordonRho k γ) ^ 2 + γ ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = ((M : ℝ) + gordonRho k γ) ^ 2 + γ ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : 1 + γ ^ 2 / ((M : ℝ) + gordonRho k γ) ^ 2 =
      (S / ((M : ℝ) + gordonRho k γ)) ^ 2 := by
    rw [div_pow, hS_sq]; field_simp [hMρ_pos.ne']
  rw [sommerfeldEnergy_def, ← gordonRho_def, h1,
    Real.sqrt_sq (div_nonneg hS_pos.le hMρ_pos.le), one_div_div]

private lemma k_sub_gordonRad_neg (M : ℕ) {k γ : ℝ} (hk : |γ| < |k|) (hM : k < 0 ∨ 1 ≤ M) :
    k - Real.sqrt (((M : ℝ) + gordonRho k γ) ^ 2 + γ ^ 2) < 0 := by
  obtain ⟨hρ_pos, hρ_sq⟩ := gordonRho_pos_sq hk
  set S : ℝ := Real.sqrt (((M : ℝ) + gordonRho k γ) ^ 2 + γ ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = ((M : ℝ) + gordonRho k γ) ^ 2 + γ ^ 2 := Real.sq_sqrt (by positivity)
  rcases hM with hk_neg | hM1
  · linarith
  · have hM_pos : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hsq : |k| ^ 2 < S ^ 2 := by rw [sq_abs, hS_sq]; nlinarith
    have habs : |k| < S := (abs_lt_of_sq_lt_sq' (by linarith) hS_pos.le).2
    linarith [le_abs_self k]

/-- Asymptotic radial decay rate `η = √(1 - E_{M,k}²)` at unit mass `m = 1`. -/
def gordonEta (M : ℕ) (k γ : ℝ) : ℝ := Real.sqrt (1 - sommerfeldEnergy M k γ 1 ^ 2)

lemma gordonEta_def (M : ℕ) (k γ : ℝ) :
    gordonEta M k γ = Real.sqrt (1 - sommerfeldEnergy M k γ 1 ^ 2) := rfl

/-- Explicit rationalized formula `η = -γ / √((M + ρ)² + γ²)` for `γ < 0` and `|γ| < |k|`. -/
theorem gordonEta_eq (M : ℕ) {k γ : ℝ} (hγ : γ < 0) (hk : |γ| < |k|) :
    gordonEta M k γ = -γ / Real.sqrt (((M : ℝ) + gordonRho k γ) ^ 2 + γ ^ 2) :=
  sqrt_one_sub_sommerfeldEnergy_sq M hγ hk

/-- Positivity `0 < η` for `γ ≠ 0` and `|γ| < |k|`. -/
theorem gordonEta_pos (M : ℕ) {k γ : ℝ} (hγ : γ ≠ 0) (hk : |γ| < |k|) :
    0 < gordonEta M k γ := by
  have hlt := sommerfeldEnergy_lt_one M hγ hk
  have hpos := sommerfeldEnergy_pos M k γ
  rw [gordonEta_def]; exact Real.sqrt_pos.mpr (by nlinarith)

/-- Gordon's amplitude ratio `μ = M / (k + γ / η)`. -/
def gordonMu (M : ℕ) (k γ : ℝ) : ℝ := (M : ℝ) / (k + γ / gordonEta M k γ)

lemma gordonMu_def (M : ℕ) (k γ : ℝ) :
    gordonMu M k γ = (M : ℝ) / (k + γ / gordonEta M k γ) := rfl

/-- Explicit radical formula `μ = M / (k - √((M + ρ)² + γ²))` for `γ < 0` and `|γ| < |k|`. -/
theorem gordonMu_eq (M : ℕ) {k γ : ℝ} (hγ : γ < 0) (hk : |γ| < |k|) :
    gordonMu M k γ =
      (M : ℝ) / (k - Real.sqrt (((M : ℝ) + gordonRho k γ) ^ 2 + γ ^ 2)) := by
  rw [gordonMu_def, gordonEta_eq M hγ hk]
  set S : ℝ := Real.sqrt (((M : ℝ) + gordonRho k γ) ^ 2 + γ ^ 2)
  have hdiv : γ / (-γ / S) = -S := by field_simp [hγ.ne]
  rw [hdiv, sub_eq_add_neg]

/-- First auxiliary Gordon radial component
`φ₁(r) = μ exp(-η r) r^ρ F(-M + 1, 2ρ + 1, 2η r)` (normalized with `c₂ = 1, c₁ = μ`). -/
def gordonPhi1 (M : ℕ) (k γ r : ℝ) : ℝ :=
  gordonMu M k γ * Real.exp (-gordonEta M k γ * r) * r ^ gordonRho k γ *
    (confluentPoly (M - 1) (2 * gordonRho k γ + 1)).eval (2 * gordonEta M k γ * r)

lemma gordonPhi1_def (M : ℕ) (k γ r : ℝ) :
    gordonPhi1 M k γ r =
      gordonMu M k γ * Real.exp (-gordonEta M k γ * r) * r ^ gordonRho k γ *
        (confluentPoly (M - 1) (2 * gordonRho k γ + 1)).eval (2 * gordonEta M k γ * r) := rfl

/-- Second auxiliary Gordon radial component
`φ₂(r) = exp(-η r) r^ρ F(-M, 2ρ + 1, 2η r)` (normalized with `c₂ = 1`). -/
def gordonPhi2 (M : ℕ) (k γ r : ℝ) : ℝ :=
  Real.exp (-gordonEta M k γ * r) * r ^ gordonRho k γ *
    (confluentPoly M (2 * gordonRho k γ + 1)).eval (2 * gordonEta M k γ * r)

lemma gordonPhi2_def (M : ℕ) (k γ r : ℝ) :
    gordonPhi2 M k γ r =
      Real.exp (-gordonEta M k γ * r) * r ^ gordonRho k γ *
        (confluentPoly M (2 * gordonRho k γ + 1)).eval (2 * gordonEta M k γ * r) := rfl

/-- Upper radial spinor component `u(r) = √(1 + E_{M,k}) (φ₁(r) + φ₂(r))` of Gordon's hydrogenic
eigenfunction. -/
def gordonU (M : ℕ) (k γ r : ℝ) : ℝ :=
  Real.sqrt (1 + sommerfeldEnergy M k γ 1) * (gordonPhi1 M k γ r + gordonPhi2 M k γ r)

lemma gordonU_def (M : ℕ) (k γ r : ℝ) :
    gordonU M k γ r =
      Real.sqrt (1 + sommerfeldEnergy M k γ 1) * (gordonPhi1 M k γ r + gordonPhi2 M k γ r) := rfl

/-- Lower radial spinor component `v(r) = √(1 - E_{M,k}) (φ₁(r) - φ₂(r))` of Gordon's hydrogenic
eigenfunction. -/
def gordonV (M : ℕ) (k γ r : ℝ) : ℝ :=
  Real.sqrt (1 - sommerfeldEnergy M k γ 1) * (gordonPhi1 M k γ r - gordonPhi2 M k γ r)

lemma gordonV_def (M : ℕ) (k γ r : ℝ) :
    gordonV M k γ r =
      Real.sqrt (1 - sommerfeldEnergy M k γ 1) * (gordonPhi1 M k γ r - gordonPhi2 M k γ r) := rfl

private lemma hasDerivAt_gordonTerm (η ρ : ℝ) (P : ℝ[X]) {r : ℝ} (hr : 0 < r) :
    ∃ g' : ℝ,
      HasDerivAt (fun t : ℝ ↦ Real.exp (-η * t) * t ^ ρ * P.eval (2 * η * t)) g' r ∧
      r * g' = Real.exp (-η * r) * r ^ ρ *
        ((-η * r + ρ) * P.eval (2 * η * r) +
          (2 * η * r) * P.derivative.eval (2 * η * r)) := by
  have hd_l1 : HasDerivAt (fun t : ℝ ↦ -η * t) (-η) r := by
    simpa using (hasDerivAt_id r).const_mul (-η)
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-η * t)) (Real.exp (-η * r) * (-η)) r :=
    hd_l1.exp
  have hd_rpow : HasDerivAt (fun t : ℝ ↦ t ^ ρ) (ρ * r ^ (ρ - 1)) r := by
    simpa [mul_one] using (hasDerivAt_id r).rpow_const (Or.inl hr.ne')
  have hd_l2 : HasDerivAt (fun t : ℝ ↦ 2 * η * t) (2 * η) r := by
    simpa using (hasDerivAt_id r).const_mul (2 * η)
  have hd_P : HasDerivAt (fun t : ℝ ↦ P.eval (2 * η * t))
      (P.derivative.eval (2 * η * r) * (2 * η)) r :=
    (P.hasDerivAt (2 * η * r)).comp r hd_l2
  refine ⟨_, (hd_exp.mul hd_rpow).mul hd_P, ?_⟩
  have hrpow : r ^ (ρ - 1) * r = r ^ ρ := by
    conv_lhs => rhs; rw [← Real.rpow_one r]
    rw [← Real.rpow_add hr, sub_add_cancel]
  calc r * (((Real.exp (-η * r) * (-η)) * r ^ ρ + Real.exp (-η * r) * (ρ * r ^ (ρ - 1))) *
          P.eval (2 * η * r) + Real.exp (-η * r) * r ^ ρ *
          (P.derivative.eval (2 * η * r) * (2 * η)))
      = Real.exp (-η * r) * (-η * r * r ^ ρ + ρ * (r ^ (ρ - 1) * r)) * P.eval (2 * η * r) +
          Real.exp (-η * r) * r ^ ρ * ((2 * η * r) * P.derivative.eval (2 * η * r)) := by ring
    _ = Real.exp (-η * r) * r ^ ρ *
          ((-η * r + ρ) * P.eval (2 * η * r) +
            (2 * η * r) * P.derivative.eval (2 * η * r)) := by rw [hrpow]; ring

/-- Gordon's radial eigenfunctions `(gordonU M k γ, gordonV M k γ)` are differentiable on `(0, ∞)`
and solve the radial Dirac eigenvalue equation `(fh_k (u, v))(r) = E_{M,k} (u(r), v(r))` at unit
mass `m = 1` whenever `γ < 0`, `|γ| < |k|`, and `(M : ℕ)` satisfies `k < 0 ∨ 1 ≤ M`. -/
theorem fhOperatorOp_gordonUV (M : ℕ) {k γ : ℝ} (hγ : γ < 0) (hk : |γ| < |k|)
    (hM : k < 0 ∨ 1 ≤ M) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (gordonU M k γ) r ∧
    DifferentiableAt ℝ (gordonV M k γ) r ∧
    fhOperatorOp k γ 1 (gordonU M k γ r) (gordonV M k γ r)
      (deriv (gordonU M k γ) r) (deriv (gordonV M k γ) r) r =
      (sommerfeldEnergy M k γ 1 * gordonU M k γ r,
       sommerfeldEnergy M k γ 1 * gordonV M k γ r) := by
  obtain ⟨hρ_pos, hρ_sq⟩ := gordonRho_pos_sq hk
  set ρ : ℝ := gordonRho k γ
  set E : ℝ := sommerfeldEnergy M k γ 1
  have hE_pos : 0 < E := sommerfeldEnergy_pos M k γ
  have hE_lt : E < 1 := sommerfeldEnergy_lt_one M hγ.ne hk
  set η : ℝ := gordonEta M k γ
  have hη_pos : 0 < η := gordonEta_pos M hγ.ne hk
  set S : ℝ := Real.sqrt (((M : ℝ) + ρ) ^ 2 + γ ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = ((M : ℝ) + ρ) ^ 2 + γ ^ 2 := Real.sq_sqrt (by positivity)
  have hη_eq : η = -γ / S := gordonEta_eq M hγ hk
  have hE_eq : E = ((M : ℝ) + ρ) / S := sommerfeldEnergy_eq_div M hk
  have hγE : γ * E = -((M : ℝ) + ρ) * η := by
    rw [hE_eq, hη_eq]; field_simp [hS_pos.ne']
  have hk_sub_S_neg : k - S < 0 := k_sub_gordonRad_neg M hk hM
  set μ : ℝ := gordonMu M k γ
  have hμ_eq : μ = (M : ℝ) / (k - S) := gordonMu_eq M hγ hk
  have hkS_η : (k - S) * η = k * η + γ := by rw [hη_eq]; field_simp [hS_pos.ne']; ring
  have hk_add_S_η : (k + S) * η = k * η - γ := by rw [hη_eq]; field_simp [hS_pos.ne']; ring
  have hμ_rel1 : (k * η + γ) * μ = (M : ℝ) * η := by
    rw [← hkS_η, hμ_eq]; field_simp [hk_sub_S_neg.ne]
  have hμ_rel2 : k * η - γ = -μ * ((M : ℝ) + 2 * ρ) * η := by
    rw [← hk_add_S_η, hμ_eq]
    have hdiff : (k - S) * (k + S) = -(M : ℝ) * ((M : ℝ) + 2 * ρ) := by
      calc (k - S) * (k + S) = k ^ 2 - S ^ 2 := by ring
        _ = k ^ 2 - (((M : ℝ) + ρ) ^ 2 + γ ^ 2) := by rw [hS_sq]
        _ = ρ ^ 2 - ((M : ℝ) + ρ) ^ 2 := by linarith [hρ_sq]
        _ = -(M : ℝ) * ((M : ℝ) + 2 * ρ) := by ring
    field_simp [hk_sub_S_neg.ne]
    linear_combination hdiff
  set β : ℝ := 2 * ρ + 1
  have hβ_ne : ∀ j : ℕ, β + (j : ℝ) ≠ 0 := fun j ↦ by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; dsimp [β]; linarith
  set P_a : ℝ[X] := confluentPoly (M - 1) β
  set P_b : ℝ[X] := confluentPoly M β
  obtain ⟨g_a', hda, hra⟩ := hasDerivAt_gordonTerm η ρ P_a hr
  obtain ⟨g_b', hdb, hrb⟩ := hasDerivAt_gordonTerm η ρ P_b hr
  have hd_phi1 : HasDerivAt (gordonPhi1 M k γ) (μ * g_a') r := by
    have hfun : gordonPhi1 M k γ =
        fun t ↦ μ * (Real.exp (-η * t) * t ^ ρ * P_a.eval (2 * η * t)) := by
      ext t; dsimp only [gordonPhi1, μ, η, ρ, P_a, β]; ring
    rw [hfun]; exact hda.const_mul μ
  have hd_phi2 : HasDerivAt (gordonPhi2 M k γ) g_b' r := hdb
  set sp : ℝ := Real.sqrt (1 + E)
  set sm : ℝ := Real.sqrt (1 - E)
  have hd_u : HasDerivAt (gordonU M k γ) (sp * (μ * g_a' + g_b')) r :=
    (hd_phi1.add hd_phi2).const_mul sp
  have hd_v : HasDerivAt (gordonV M k γ) (sm * (μ * g_a' - g_b')) r :=
    (hd_phi1.sub hd_phi2).const_mul sm
  refine ⟨hd_u.differentiableAt, hd_v.differentiableAt, ?_⟩
  rw [hd_u.deriv, hd_v.deriv]
  set x : ℝ := 2 * η * r
  set W : ℝ := Real.exp (-η * r) * r ^ ρ
  have hphi1_val : gordonPhi1 M k γ r = μ * W * P_a.eval x := by
    dsimp only [gordonPhi1, μ, W, η, ρ, P_a, β, x]; ring
  have hphi2_val : gordonPhi2 M k γ r = W * P_b.eval x := rfl
  have hid1 := congrArg (Polynomial.eval x) (X_mul_derivative_confluentPoly M β)
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_C] at hid1
  have hEqA : r * η * (g_b' + η * gordonPhi2 M k γ r) +
      (k * η + γ) * gordonPhi1 M k γ r + γ * E * gordonPhi2 M k γ r = 0 := by
    have hrg : r * η * g_b' = η * (r * g_b') := by ring
    rw [mul_add, hrg, hrb, show P_b = confluentPoly M β from rfl, hid1,
      hphi1_val, hphi2_val, hγE]
    dsimp only [P_a]
    linear_combination (W * (confluentPoly (M - 1) β).eval x) * hμ_rel1
  have hEqB : r * η * (μ * g_a' - η * gordonPhi1 M k γ r) -
      γ * E * gordonPhi1 M k γ r + (k * η - γ) * gordonPhi2 M k γ r = 0 := by
    rcases eq_or_ne M 0 with rfl | hM_ne0
    · have hμ0 : μ = 0 := by rw [hμ_eq, Nat.cast_zero, zero_div]
      rw [hμ_rel2, hphi1_val, hμ0]; ring
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr (Nat.one_le_iff_ne_zero.mpr hM_ne0)
      have hid2 := congrArg (Polynomial.eval x)
        (X_mul_derivative_confluentPoly_succ m (β := β) (fun j _ ↦ hβ_ne j))
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at hid2
      have hrg : r * η * (μ * g_a') = μ * η * (r * g_a') := by ring
      have hmβ : (m : ℝ) + β = ((m + 1 : ℕ) : ℝ) + 2 * ρ := by dsimp [β]; push_cast; ring
      rw [mul_sub, hrg, hra, hphi1_val, hphi2_val, hγE, hμ_rel2]
      dsimp only [P_a, P_b]
      rw [Nat.add_sub_cancel]
      rw [hmβ] at hid2
      have hlin_x : x = 2 * η * r := rfl
      linear_combination (μ * η * W) * hid2 +
        (μ * η * W * (confluentPoly m β).eval x) * hlin_x
  have hsp_sq : sp ^ 2 = 1 + E := Real.sq_sqrt (by linarith)
  have hsm_sq : sm ^ 2 = 1 - E := Real.sq_sqrt (by linarith)
  have hs_prod : sp * sm = η := by
    dsimp only [sp, sm, η, gordonEta]
    rw [← Real.sqrt_mul (by linarith : 0 ≤ 1 + E)]
    exact congrArg Real.sqrt (by ring)
  have hs1 : (1 + E) * sm = sp * η := by rw [← hsp_sq, ← hs_prod]; ring
  have hs2 : (1 - E) * sp = sm * η := by rw [← hsm_sq, ← hs_prod]; ring
  have hrη_ne : r * η ≠ 0 := mul_ne_zero hr.ne' hη_pos.ne'
  have hu_val : gordonU M k γ r = sp * (gordonPhi1 M k γ r + gordonPhi2 M k γ r) := rfl
  have hv_val : gordonV M k γ r = sm * (gordonPhi1 M k γ r - gordonPhi2 M k γ r) := rfl
  rw [fhOperatorOp_def, hu_val, hv_val]
  refine Prod.ext ?_ ?_
  · apply mul_left_cancel₀ hrη_ne
    have hclear : r * η * ((1 + γ / r) * (sp * (gordonPhi1 M k γ r + gordonPhi2 M k γ r)) -
          sm * (μ * g_a' - g_b') +
          k / r * (sm * (gordonPhi1 M k γ r - gordonPhi2 M k γ r))) -
        r * η * (E * (sp * (gordonPhi1 M k γ r + gordonPhi2 M k γ r))) =
        r * η * ((1 - E) * sp) * (gordonPhi1 M k γ r + gordonPhi2 M k γ r) +
        γ * (sp * η) * (gordonPhi1 M k γ r + gordonPhi2 M k γ r) -
        r * η * sm * (μ * g_a' - g_b') +
        k * η * sm * (gordonPhi1 M k γ r - gordonPhi2 M k γ r) := by
      field_simp [hr.ne']; ring
    apply sub_eq_zero.mp
    rw [hclear, hs2, ← hs1]
    linear_combination sm * hEqA - sm * hEqB
  · apply mul_left_cancel₀ hrη_ne
    have hclear : r * η * (sp * (μ * g_a' + g_b') +
          k / r * (sp * (gordonPhi1 M k γ r + gordonPhi2 M k γ r)) +
          (-1 + γ / r) * (sm * (gordonPhi1 M k γ r - gordonPhi2 M k γ r))) -
        r * η * (E * (sm * (gordonPhi1 M k γ r - gordonPhi2 M k γ r))) =
        r * η * sp * (μ * g_a' + g_b') +
        k * η * sp * (gordonPhi1 M k γ r + gordonPhi2 M k γ r) -
        r * η * ((1 + E) * sm) * (gordonPhi1 M k γ r - gordonPhi2 M k γ r) +
        γ * (sm * η) * (gordonPhi1 M k γ r - gordonPhi2 M k γ r) := by
      field_simp [hr.ne']; ring
    apply sub_eq_zero.mp
    rw [hclear, hs1, ← hs2]
    linear_combination sp * hEqA + sp * hEqB

/-- Principal-branch radial Prüfer angle `Ω(r)` associated with Gordon's hydrogenic
eigenfunction. -/
def gordonOmegaPrincipal (M : ℕ) (k γ r : ℝ) : ℝ :=
  let E := sommerfeldEnergy M k γ 1
  let ρ := gordonRho k γ
  let η := gordonEta M k γ
  let μ := gordonMu M k γ
  let P₁ := (confluentPoly (M - 1) (2 * ρ + 1)).eval (2 * η * r)
  let P₂ := (confluentPoly M (2 * ρ + 1)).eval (2 * η * r)
  2 * Real.arctan (Real.sqrt ((1 - E) / (1 + E)) * ((μ * P₁ - P₂) / (μ * P₁ + P₂)))

lemma gordonOmegaPrincipal_def (M : ℕ) (k γ r : ℝ) :
    gordonOmegaPrincipal M k γ r =
      let E := sommerfeldEnergy M k γ 1
      let ρ := gordonRho k γ
      let η := gordonEta M k γ
      let μ := gordonMu M k γ
      let P₁ := (confluentPoly (M - 1) (2 * ρ + 1)).eval (2 * η * r)
      let P₂ := (confluentPoly M (2 * ρ + 1)).eval (2 * η * r)
      2 * Real.arctan (Real.sqrt ((1 - E) / (1 + E)) * ((μ * P₁ - P₂) / (μ * P₁ + P₂))) := rfl

/-- Away from the zeros of `gordonU M k γ r` on `(0, ∞)`, `gordonOmegaPrincipal M k γ r` equals
`2 arctan(v(r) / u(r))`. -/
theorem gordonOmegaPrincipal_eq_two_arctan_ratio (M : ℕ) {k γ r : ℝ} (hγ : γ < 0)
    (hk : |γ| < |k|) (hr : 0 < r) (hu : gordonU M k γ r ≠ 0) :
    gordonOmegaPrincipal M k γ r =
      2 * Real.arctan (gordonV M k γ r / gordonU M k γ r) := by
  set E : ℝ := sommerfeldEnergy M k γ 1
  have hE_pos : 0 < E := sommerfeldEnergy_pos M k γ
  have hE_lt : E < 1 := sommerfeldEnergy_lt_one M hγ.ne hk
  set ρ : ℝ := gordonRho k γ
  set η : ℝ := gordonEta M k γ
  set μ : ℝ := gordonMu M k γ
  set P₁ : ℝ := (confluentPoly (M - 1) (2 * ρ + 1)).eval (2 * η * r)
  set P₂ : ℝ := (confluentPoly M (2 * ρ + 1)).eval (2 * η * r)
  set W : ℝ := Real.exp (-η * r) * r ^ ρ
  have hW_ne : W ≠ 0 := mul_ne_zero (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hr ρ).ne'
  have hs_pos : 0 < Real.sqrt (1 + E) := Real.sqrt_pos.mpr (by linarith)
  have hu_eq : gordonU M k γ r = Real.sqrt (1 + E) * W * (μ * P₁ + P₂) := by
    dsimp only [gordonU, gordonPhi1, gordonPhi2, E, ρ, η, μ, P₁, P₂, W]; ring
  have hv_eq : gordonV M k γ r = Real.sqrt (1 - E) * W * (μ * P₁ - P₂) := by
    dsimp only [gordonV, gordonPhi1, gordonPhi2, E, ρ, η, μ, P₁, P₂, W]; ring
  have hden_ne : μ * P₁ + P₂ ≠ 0 := fun h0 ↦ hu (by rw [hu_eq, h0, mul_zero])
  have hsqrt_div : Real.sqrt ((1 - E) / (1 + E)) = Real.sqrt (1 - E) / Real.sqrt (1 + E) :=
    Real.sqrt_div (by linarith : 0 ≤ 1 - E) (1 + E)
  have hdef : gordonOmegaPrincipal M k γ r =
      2 * Real.arctan (Real.sqrt ((1 - E) / (1 + E)) * ((μ * P₁ - P₂) / (μ * P₁ + P₂))) := rfl
  rw [hdef, hu_eq, hv_eq, hsqrt_div]
  congr 2
  field_simp [hs_pos.ne', hW_ne, hden_ne]

/-- Value of `gordonOmegaPrincipal` at `r = 0`. -/
@[simp]
theorem gordonOmegaPrincipal_zero (M : ℕ) (k γ : ℝ) :
    gordonOmegaPrincipal M k γ 0 =
      2 * Real.arctan (Real.sqrt ((1 - sommerfeldEnergy M k γ 1) /
        (1 + sommerfeldEnergy M k γ 1)) * ((gordonMu M k γ - 1) / (gordonMu M k γ + 1))) := by
  simp [gordonOmegaPrincipal_def]

/-- Asymptotic radial Prüfer endpoint identity `-2 arctan(√((1 - E) / (1 + E))) = -arccos E` for
all `E ∈ (-1, 1]`. -/
theorem omega_inf_eq_neg_arccos {E : ℝ} (hE1 : -1 < E) (hE2 : E ≤ 1) :
    -2 * Real.arctan (Real.sqrt ((1 - E) / (1 + E))) = -Real.arccos E := by
  set t : ℝ := Real.sqrt ((1 - E) / (1 + E))
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = (1 - E) / (1 + E) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have h1pE : 0 < 1 + E := by linarith
  have hatan_nonneg : 0 ≤ Real.arctan t := Real.arctan_nonneg.mpr ht_nonneg
  have hatan_lt : Real.arctan t < Real.pi / 2 := Real.arctan_lt_pi_div_two t
  set α : ℝ := 2 * Real.arctan t
  have hcos : Real.cos α = E := by
    dsimp only [α]
    rw [Real.cos_two_mul, Real.cos_arctan, one_div, inv_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 1 + t ^ 2), ht_sq]
    field_simp [h1pE.ne']; ring
  have harccos : Real.arccos E = α := by
    rw [← hcos, Real.arccos_cos (by dsimp [α]; linarith) (by dsimp [α]; linarith)]
  dsimp only [α] at harccos
  linarith

private lemma gordon_zero_arg_eq (M : ℕ) {k γ : ℝ} (hγ : γ < 0) (hk : |γ| < |k|)
    (hM : k < 0 ∨ 1 ≤ M) :
    Real.sqrt ((1 - sommerfeldEnergy M k γ 1) / (1 + sommerfeldEnergy M k γ 1)) *
      ((gordonMu M k γ - 1) / (gordonMu M k γ + 1)) = -γ / (k - gordonRho k γ) := by
  obtain ⟨hρ_pos, hρ_sq⟩ := gordonRho_pos_sq hk
  set ρ : ℝ := gordonRho k γ
  set E : ℝ := sommerfeldEnergy M k γ 1
  set S : ℝ := Real.sqrt (((M : ℝ) + ρ) ^ 2 + γ ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = ((M : ℝ) + ρ) ^ 2 + γ ^ 2 := Real.sq_sqrt (by positivity)
  have hE_eq : E = ((M : ℝ) + ρ) / S := sommerfeldEnergy_eq_div M hk
  have hSMρ_pos : 0 < S + (M : ℝ) + ρ := by positivity
  have hsqrt_E : Real.sqrt ((1 - E) / (1 + E)) = -γ / (S + (M : ℝ) + ρ) := by
    have h1 : (1 - E) / (1 + E) = (-γ / (S + (M : ℝ) + ρ)) ^ 2 := by
      rw [hE_eq, div_pow]
      have hden_add : 1 + ((M : ℝ) + ρ) / S = (S + (M : ℝ) + ρ) / S := by
        field_simp [hS_pos.ne']; ring
      have hden_sub : 1 - ((M : ℝ) + ρ) / S = (S - (M : ℝ) - ρ) / S := by
        field_simp [hS_pos.ne']; ring
      rw [hden_add, hden_sub, div_div_div_cancel_right₀ hS_pos.ne']
      field_simp [hSMρ_pos.ne']; linarith [hS_sq]
    rw [h1, Real.sqrt_sq (div_nonneg (by linarith) hSMρ_pos.le)]
  have hk_ne_ρ : k - ρ ≠ 0 := fun h0 ↦ by
    rw [sub_eq_zero.mp h0] at hρ_sq; linarith [sq_pos_iff.mpr hγ.ne]
  have hk_sub_S_neg : k - S < 0 := k_sub_gordonRad_neg M hk hM
  have hMkS_pos : 0 < (M : ℝ) - k + S := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hfac : (S + (M : ℝ) + ρ) * ((M : ℝ) + k - S) = (k - ρ) * ((M : ℝ) - k + S) := by
    calc (S + (M : ℝ) + ρ) * ((M : ℝ) + k - S)
        = ((M : ℝ) + ρ) * ((M : ℝ) + k) + (k - ρ) * S - S ^ 2 := by ring
      _ = ((M : ℝ) + ρ) * ((M : ℝ) + k) + (k - ρ) * S - (((M : ℝ) + ρ) ^ 2 + γ ^ 2) := by
          rw [hS_sq]
      _ = (k - ρ) * ((M : ℝ) - k + S) + (k ^ 2 - ρ ^ 2 - γ ^ 2) := by ring
      _ = (k - ρ) * ((M : ℝ) - k + S) := by rw [hρ_sq]; ring
  have hMk_add_ne : (M : ℝ) + k - S ≠ 0 := fun h0 ↦ by
    have hmul0 : (k - ρ) * ((M : ℝ) - k + S) = 0 := by rw [← hfac, h0, mul_zero]
    exact (mul_eq_zero.mp hmul0).elim hk_ne_ρ hMkS_pos.ne'
  have hμ_rat : (gordonMu M k γ - 1) / (gordonMu M k γ + 1) =
      ((M : ℝ) - k + S) / ((M : ℝ) + k - S) := by
    have hμ_S : gordonMu M k γ = (M : ℝ) / (k - S) := gordonMu_eq M hγ hk
    have hm1 : (M : ℝ) / (k - S) - 1 = ((M : ℝ) - k + S) / (k - S) := by
      field_simp [hk_sub_S_neg.ne]; ring
    have hp1 : (M : ℝ) / (k - S) + 1 = ((M : ℝ) + k - S) / (k - S) := by
      field_simp [hk_sub_S_neg.ne]; ring
    rw [hμ_S, hm1, hp1, div_div_div_cancel_right₀ hk_sub_S_neg.ne]
  change Real.sqrt ((1 - E) / (1 + E)) * ((gordonMu M k γ - 1) / (gordonMu M k γ + 1)) =
    -γ / (k - ρ)
  rw [hsqrt_E, hμ_rat]
  calc -γ / (S + (M : ℝ) + ρ) * (((M : ℝ) - k + S) / ((M : ℝ) + k - S))
      = (-γ * ((M : ℝ) - k + S)) / ((S + (M : ℝ) + ρ) * ((M : ℝ) + k - S)) :=
          div_mul_div_comm _ _ _ _
    _ = (-γ * ((M : ℝ) - k + S)) / ((k - ρ) * ((M : ℝ) - k + S)) := by rw [hfac]
    _ = -γ / (k - ρ) := mul_div_mul_right (-γ) (k - ρ) hMkS_pos.ne'

/-- Origin radial Prüfer sine identity `sin(Ω(0)) = -γ / k`. -/
theorem sin_gordonOmegaPrincipal_zero (M : ℕ) {k γ : ℝ} (hγ : γ < 0) (hk : |γ| < |k|)
    (hM : k < 0 ∨ 1 ≤ M) :
    Real.sin (gordonOmegaPrincipal M k γ 0) = -γ / k := by
  have hk_ne : k ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hk; linarith [abs_nonneg γ]
  obtain ⟨_, hρ_sq⟩ := gordonRho_pos_sq hk
  set ρ : ℝ := gordonRho k γ
  have hk_ne_ρ : k - ρ ≠ 0 := fun h0 ↦ by
    rw [sub_eq_zero.mp h0] at hρ_sq; linarith [sq_pos_iff.mpr hγ.ne]
  rw [gordonOmegaPrincipal_zero, gordon_zero_arg_eq M hγ hk hM]
  set w : ℝ := -γ / (k - ρ)
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have h2w : 2 * (w / Real.sqrt (1 + w ^ 2)) * (1 / Real.sqrt (1 + w ^ 2)) =
      2 * w / (1 + w ^ 2) := by
    have hsq : Real.sqrt (1 + w ^ 2) * Real.sqrt (1 + w ^ 2) = 1 + w ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    calc 2 * (w / Real.sqrt (1 + w ^ 2)) * (1 / Real.sqrt (1 + w ^ 2))
        = (2 * w) / (Real.sqrt (1 + w ^ 2) * Real.sqrt (1 + w ^ 2)) := by ring
      _ = 2 * w / (1 + w ^ 2) := by rw [hsq]
  rw [h2w]; dsimp only [w]
  have h1w2 : 1 + (-γ / (k - ρ)) ^ 2 = 2 * k / (k - ρ) := by
    field_simp [hk_ne_ρ]; linarith [hρ_sq]
  rw [h1w2]; field_simp [hk_ne_ρ, hk_ne]

/-- Exact branch values of `Ω(0)` depending on `sgn(k)`: for `k < 0`,
`gordonOmegaPrincipal M k γ 0 = arcsin(-γ / k)`, while for `k > 0` (shifting by `-2π`),
`gordonOmegaPrincipal M k γ 0 - 2π = -π - arcsin(-γ / k)`. -/
theorem gordonOmegaPrincipal_zero_branch (M : ℕ) {k γ : ℝ} (hγ : γ < 0) (hk : |γ| < |k|)
    (hM : k < 0 ∨ 1 ≤ M) :
    (k < 0 → gordonOmegaPrincipal M k γ 0 = Real.arcsin (-γ / k)) ∧
    (0 < k → gordonOmegaPrincipal M k γ 0 - 2 * Real.pi =
      -Real.pi - Real.arcsin (-γ / k)) := by
  have hsin := sin_gordonOmegaPrincipal_zero M hγ hk hM
  obtain ⟨hρ_pos, hρ_sq⟩ := gordonRho_pos_sq hk
  set ρ : ℝ := gordonRho k γ
  have harg := gordon_zero_arg_eq M hγ hk hM
  refine ⟨fun hk_neg ↦ ?_, fun hk_pos ↦ ?_⟩
  · have hk_sub_neg : k - ρ < 0 := by linarith
    set w : ℝ := -γ / (k - ρ)
    have hw_neg : w < 0 := div_neg_of_pos_of_neg (by linarith) hk_sub_neg
    have hw_gt_neg1 : -1 < w := by
      dsimp only [w]; rw [lt_div_iff_of_neg hk_sub_neg]
      have hk_lt_γ : k < γ := by rw [abs_of_neg hγ, abs_of_neg hk_neg] at hk; linarith
      linarith
    have hatan_gt : -(Real.pi / 4) < Real.arctan w := by
      have h1 : Real.arctan (-1) = -(Real.pi / 4) := by rw [Real.arctan_neg, Real.arctan_one]
      rw [← h1]; exact Real.arctan_strictMono hw_gt_neg1
    have hatan_lt : Real.arctan w < 0 := Real.arctan_lt_zero.mpr hw_neg
    have hθ_eq : gordonOmegaPrincipal M k γ 0 = 2 * Real.arctan w := by
      rw [gordonOmegaPrincipal_zero, harg]
    rw [← hsin, Real.arcsin_sin (by rw [hθ_eq]; linarith) (by rw [hθ_eq]; linarith)]
  · have hk_gt_ρ : ρ < k := by
      have : ρ ^ 2 < k ^ 2 := by linarith [sq_pos_iff.mpr hγ.ne]
      exact (abs_lt_of_sq_lt_sq' (by linarith) hk_pos.le).2
    have hk_sub_pos : 0 < k - ρ := by linarith
    set w : ℝ := -γ / (k - ρ)
    have hw_gt_1 : 1 < w := by
      dsimp only [w]; rw [one_lt_div hk_sub_pos]
      have h1 : (k - ρ) ^ 2 < (-γ) ^ 2 := by
        calc (k - ρ) ^ 2 = 2 * ρ * (ρ - k) + γ ^ 2 := by linarith [hρ_sq]
          _ < (-γ) ^ 2 := by nlinarith
      exact (abs_lt_of_sq_lt_sq' (by linarith) (by linarith : 0 ≤ -γ)).2
    have hatan_gt : Real.pi / 4 < Real.arctan w := by
      rw [← Real.arctan_one]; exact Real.arctan_strictMono hw_gt_1
    have hatan_lt : Real.arctan w < Real.pi / 2 := Real.arctan_lt_pi_div_two w
    set θ₀ : ℝ := gordonOmegaPrincipal M k γ 0
    have hθ_eq : θ₀ = 2 * Real.arctan w := by
      dsimp only [θ₀]; rw [gordonOmegaPrincipal_zero, harg]
    have hsin_pi : Real.sin (Real.pi - θ₀) = -γ / k := by rw [Real.sin_pi_sub, hsin]
    have harcsin : Real.arcsin (-γ / k) = Real.pi - θ₀ := by
      rw [← hsin_pi, Real.arcsin_sin (by rw [hθ_eq]; linarith) (by rw [hθ_eq]; linarith)]
    dsimp only [θ₀] at harcsin; linarith

/-! ### 3. Zeros of the Radial Prüfer Denominator (`Proposition 4.1`, `zeros_of_omega_denom`) -/

/-- Denominator polynomial `Q_M(x) = μ F(-M + 1, 2ρ + 1, x) + F(-M, 2ρ + 1, x)` of the
limiting radial Prüfer rational function. -/
def omegaDenomPoly (M : ℕ) (k γ : ℝ) : Polynomial ℝ :=
  let ρ : ℝ := Real.sqrt (k ^ 2 - γ ^ 2)
  let μ : ℝ := (M : ℝ) / (k - Real.sqrt (((M : ℝ) + ρ) ^ 2 + γ ^ 2))
  Polynomial.C μ * confluentPoly (M - 1) (2 * ρ + 1) + confluentPoly M (2 * ρ + 1)

lemma omegaDenomPoly_def (M : ℕ) (k γ : ℝ) :
    omegaDenomPoly M k γ =
      let ρ : ℝ := Real.sqrt (k ^ 2 - γ ^ 2)
      let μ : ℝ := (M : ℝ) / (k - Real.sqrt (((M : ℝ) + ρ) ^ 2 + γ ^ 2))
      Polynomial.C μ * confluentPoly (M - 1) (2 * ρ + 1) + confluentPoly M (2 * ρ + 1) := rfl

/-- Identification of `omegaDenomPoly M k γ` with the denominator polynomial formed from
`gordonMu M k γ` and `gordonRho k γ` for `γ < 0` and `|γ| < |k|`. -/
theorem omegaDenomPoly_eq_gordonMu (M : ℕ) {k γ : ℝ} (hγ : γ < 0) (hk : |γ| < |k|) :
    omegaDenomPoly M k γ =
      Polynomial.C (gordonMu M k γ) * confluentPoly (M - 1) (2 * gordonRho k γ + 1) +
        confluentPoly M (2 * gordonRho k γ + 1) := by
  rw [omegaDenomPoly_def, gordonMu_eq M hγ hk, gordonRho_def]

private lemma list_signVariations_alternating :
    ∀ (M : ℕ) (f : ℕ → ℝ), (∀ i ≤ M, 0 < (-1 : ℝ) ^ i * f i) →
      ((List.range (M + 1)).reverse.map f).signVariations = M := by
  intro M; induction M with
  | zero => intro f _; simp
  | succ m ih =>
    intro f hf
    have hrev : (List.range (m + 2)).reverse.map f =
        f (m + 1) :: f m :: (List.range m).reverse.map f := by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]; simp
    have h1 := hf (m + 1) le_rfl
    have h0 := hf m (Nat.le_succ m)
    have hne1 : f (m + 1) ≠ 0 := fun hz ↦ by simp [hz] at h1
    have hne0 : f m ≠ 0 := fun hz ↦ by simp [hz] at h0
    have hsgn : SignType.sign (f (m + 1)) ≠ SignType.sign (f m) := by
      rcases Nat.even_or_odd m with he | ho
      · have hp0 : (-1 : ℝ) ^ m = 1 := he.neg_one_pow
        have hp1 : (-1 : ℝ) ^ (m + 1) = -1 := by rw [pow_succ, hp0]; ring
        rw [hp0, one_mul] at h0; rw [hp1, neg_one_mul, neg_pos] at h1
        rw [sign_neg h1, sign_pos h0]; decide
      · have hp0 : (-1 : ℝ) ^ m = -1 := ho.neg_one_pow
        have hp1 : (-1 : ℝ) ^ (m + 1) = 1 := by rw [pow_succ, hp0]; ring
        rw [hp0, neg_one_mul, neg_pos] at h0; rw [hp1, one_mul] at h1
        rw [sign_pos h1, sign_neg h0]; decide
    rw [hrev, List.signVariations_cons_cons_of_ne_zero _ hne1 hne0, ite_eq_right hsgn]
    have hrec : f m :: (List.range m).reverse.map f = (List.range (m + 1)).reverse.map f := by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]; simp
    rw [hrec, ih f (fun i hi ↦ hf i (hi.trans (Nat.le_succ m)))]

private lemma list_signVariations_almost_alternating :
    ∀ (m : ℕ) (f : ℕ → ℝ), f 0 < 0 → f 1 < 0 →
      (∀ i, 1 ≤ i → i ≤ m + 2 → 0 < (-1 : ℝ) ^ i * f i) →
      ((List.range (m + 3)).reverse.map f).signVariations = m + 1 := by
  intro m; induction m with
  | zero =>
    intro f hf0 hf1 hf
    have hrev : (List.range 3).reverse.map f = [f 2, f 1, f 0] := by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]; simp
    have h2 : 0 < f 2 := by simpa using hf 2 (by omega) le_rfl
    rw [hrev, List.signVariations_cons_cons_of_ne_zero _ h2.ne' hf1.ne,
      List.signVariations_cons_cons_of_ne_zero _ hf1.ne hf0.ne,
      List.signVariations_singleton, sign_pos h2, sign_neg hf1, sign_neg hf0]; decide
  | succ k ih =>
    intro f hf0 hf1 hf
    have hrev : (List.range (k + 4)).reverse.map f =
        f (k + 3) :: f (k + 2) :: (List.range (k + 2)).reverse.map f := by
      conv_lhs =>
        rw [show k + 4 = (k + 3) + 1 from rfl, List.range_succ, List.reverse_append,
          List.reverse_singleton, List.singleton_append,
          show k + 3 = (k + 2) + 1 from rfl, List.range_succ, List.reverse_append,
          List.reverse_singleton, List.singleton_append]
      simp
    have h1 := hf (k + 3) (by omega) le_rfl
    have h0 := hf (k + 2) (by omega) (Nat.le_succ _)
    have hne1 : f (k + 3) ≠ 0 := fun hz ↦ by simp [hz] at h1
    have hne0 : f (k + 2) ≠ 0 := fun hz ↦ by simp [hz] at h0
    have hsgn : SignType.sign (f (k + 3)) ≠ SignType.sign (f (k + 2)) := by
      rcases Nat.even_or_odd (k + 2) with he | ho
      · have hp0 : (-1 : ℝ) ^ (k + 2) = 1 := he.neg_one_pow
        have hp1 : (-1 : ℝ) ^ (k + 3) = -1 := by rw [pow_succ, hp0]; ring
        rw [hp0, one_mul] at h0; rw [hp1, neg_one_mul, neg_pos] at h1
        rw [sign_neg h1, sign_pos h0]; decide
      · have hp0 : (-1 : ℝ) ^ (k + 2) = -1 := ho.neg_one_pow
        have hp1 : (-1 : ℝ) ^ (k + 3) = 1 := by rw [pow_succ, hp0]; ring
        rw [hp0, neg_one_mul, neg_pos] at h0; rw [hp1, one_mul] at h1
        rw [sign_pos h1, sign_neg h0]; decide
    rw [hrev, List.signVariations_cons_cons_of_ne_zero _ hne1 hne0, ite_eq_right hsgn]
    have hrec : f (k + 2) :: (List.range (k + 2)).reverse.map f =
        (List.range (k + 3)).reverse.map f := by
      conv_rhs =>
        rw [show k + 3 = (k + 2) + 1 from rfl, List.range_succ, List.reverse_append,
          List.reverse_singleton, List.singleton_append, List.map_cons]
    rw [hrec, ih f hf0 hf1 (fun i hi1 hi2 ↦ hf i hi1 (hi2.trans (Nat.le_succ _)))]

private lemma card_toFinset_filter_le_countP (s : Multiset ℝ) (p : ℝ → Prop) [DecidablePred p] :
    (s.toFinset.filter p).card ≤ s.countP p := by
  rw [Multiset.countP_eq_card_filter, ← Multiset.toFinset_filter]
  exact Multiset.toFinset_card_le (s.filter p)

private lemma eval_constant_sign_on_Ioi_of_no_roots {R : ℝ[X]}
    (hR : ∀ x : ℝ, 0 < x → R.eval x ≠ 0) :
    (∀ x : ℝ, 0 < x → 0 < R.eval x) ∨ (∀ x : ℝ, 0 < x → R.eval x < 0) := by
  have h1 : R.eval 1 ≠ 0 := hR 1 one_pos
  have no_opp : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      ¬ (R.eval a ≤ 0 ∧ 0 ≤ R.eval b) ∧ ¬ (R.eval b ≤ 0 ∧ 0 ≤ R.eval a) := by
    intro a b ha hab; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hab R.continuous.continuousOn h
      exact hR c (ha.trans_le hc.1) hce
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hab R.continuous.continuousOn h
      exact hR c (ha.trans_le hc.1) hce
  rcases lt_or_gt_of_ne h1 with hneg | hpos
  · right; intro x hx
    rcases lt_or_gt_of_ne (hR x hx) with hlt | hgt
    · exact hlt
    · rcases le_total x 1 with hx1 | h1x
      · exact False.elim ((no_opp hx hx1).2 ⟨hneg.le, hgt.le⟩)
      · exact False.elim ((no_opp one_pos h1x).1 ⟨hneg.le, hgt.le⟩)
  · left; intro x hx
    rcases lt_or_gt_of_ne (hR x hx) with hlt | hgt
    · rcases le_total x 1 with hx1 | h1x
      · exact False.elim ((no_opp hx hx1).1 ⟨hlt.le, hpos.le⟩)
      · exact False.elim ((no_opp one_pos h1x).2 ⟨hlt.le, hpos.le⟩)
    · exact hgt

private lemma eval_constant_sign_on_Ici_of_no_roots {R : ℝ[X]} (hR0 : R.eval 0 ≠ 0)
    (hR : ∀ x : ℝ, 0 < x → R.eval x ≠ 0) :
    (∀ x : ℝ, 0 ≤ x → 0 < R.eval x) ∨ (∀ x : ℝ, 0 ≤ x → R.eval x < 0) := by
  have hno : ∀ x : ℝ, 0 ≤ x → R.eval x ≠ 0 := fun x hx ↦
    (eq_or_lt_of_le hx).elim (fun h ↦ h ▸ hR0) (hR x)
  rcases lt_or_gt_of_ne hR0 with hneg | hpos
  · right; intro x hx
    rcases lt_or_gt_of_ne (hno x hx) with hlt | hgt
    · exact hlt
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hx R.continuous.continuousOn ⟨hneg.le, hgt.le⟩
      exact absurd hce (hno c hc.1)
  · left; intro x hx
    rcases lt_or_gt_of_ne (hno x hx) with hlt | hgt
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hx R.continuous.continuousOn ⟨hlt.le, hpos.le⟩
      exact absurd hce (hno c hc.1)
    · exact hgt

private lemma integral_laguerreWeight_mul_pos_of_nonneg_on_Ioi {α : ℝ}
    {f : ℝ → ℝ} (hfcont : Continuous f)
    (hint : IntegrableOn (fun x ↦ f x * (x ^ α * Real.exp (-x))) (Set.Ioi 0))
    (hfnonneg : ∀ x : ℝ, 0 < x → 0 ≤ f x) (hfpos : ∃ c : ℝ, 0 < c ∧ 0 < f c) :
    0 < ∫ x in Set.Ioi (0 : ℝ), f x * (x ^ α * Real.exp (-x)) := by
  classical
  rcases hfpos with ⟨c, hc, hfc⟩
  let g : ℝ → ℝ := fun x ↦ f x * (x ^ α * Real.exp (-x))
  have hg_cont : ContinuousOn g (Set.Ioi 0) := by
    have hrpow : ContinuousOn (fun x : ℝ ↦ x ^ α) (Set.Ioi 0) :=
      continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)
    exact hfcont.continuousOn.mul (hrpow.mul (Real.continuous_exp.comp continuous_neg).continuousOn)
  let U : Set ℝ := Set.Ioi 0 ∩ g ⁻¹' Set.Ioi 0
  have hUopen : IsOpen U := hg_cont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
  have hgc : 0 < g c := mul_pos hfc (mul_pos (Real.rpow_pos_of_pos hc α) (Real.exp_pos (-c)))
  have hU_meas : 0 < volume U := hUopen.measure_pos volume ⟨c, hc, hgc⟩
  have hle : (∫ x in U, g x) ≤ ∫ x in Set.Ioi (0 : ℝ), g x := by
    refine setIntegral_mono_set hint ?_ Set.inter_subset_left.eventuallySubset
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx ↦
      mul_nonneg (hfnonneg x hx) (mul_nonneg (Real.rpow_nonneg hx.le α) (Real.exp_pos (-x)).le))
  have hU_pos : 0 < ∫ x in U, g x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · exact hU_meas.trans_le (measure_mono fun x hx ↦ ⟨Function.mem_support.mpr hx.2.ne', hx⟩)
    · exact (ae_restrict_iff' hUopen.measurableSet).mpr
        (Filter.Eventually.of_forall fun _ hx ↦ hx.2.le)
    · exact hint.mono_set Set.inter_subset_left
  exact hU_pos.trans_le hle

private lemma omegaDenom_odd_pos_roots_ge {α c₁ c₂ : ℝ} (hα : -1 < α) {M : ℕ} (hM : 2 ≤ M)
    (hc₂ : c₂ ≠ 0) :
    let Q := Polynomial.C c₁ * Polynomial.genLaguerre ℝ α (M - 1) +
      Polynomial.C c₂ * Polynomial.genLaguerre ℝ α M
    M - 1 ≤ (Q.roots.toFinset.filter
      (fun r ↦ 0 < r ∧ Odd (Q.rootMultiplicity r))).card := by
  classical
  intro Q
  have hQne : Q ≠ 0 := fun h0 ↦ by
    have hcM := congrArg (fun P : ℝ[X] ↦ P.coeff M) h0
    simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_genLaguerre,
      show ¬ M ≤ M - 1 by omega, ↓reduceIte, le_rfl, Nat.sub_self, Ring.choose_zero_right,
      mul_one, mul_zero, zero_add, Polynomial.coeff_zero] at hcM
    exact hc₂ (mul_eq_zero.mp hcM |>.resolve_right
      (div_ne_zero (pow_ne_zero M (by norm_num))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M))))
  set S : Finset ℝ := Q.roots.toFinset.filter (fun r ↦ 0 < r ∧ Odd (Q.rootMultiplicity r))
  by_contra hlt
  have hlt' : S.card < M - 1 := Nat.lt_of_not_ge hlt
  let Z : ℝ[X] := ∏ r ∈ S, (X - C r)
  have hZdeg : Z.natDegree < M - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C r]
    simpa using hlt'
  have horth1 := Polynomial.integral_poly_mul_genLaguerre_eq_zero hα hZdeg
  have horth2 := Polynomial.integral_poly_mul_genLaguerre_eq_zero hα
    (lt_of_lt_of_le hZdeg (Nat.sub_le M 1))
  have hint1 : IntegrableOn (fun x : ℝ ↦
      c₁ * (Z.eval x * (Polynomial.genLaguerre ℝ α (M - 1)).eval x *
        (x ^ α * Real.exp (-x)))) (Set.Ioi 0) :=
    ((Polynomial.integrableOn_poly_mul_laguerreWeight hα
      (Z * Polynomial.genLaguerre ℝ α (M - 1))).congr_fun
      (fun x _ ↦ by simp [Polynomial.eval_mul]) measurableSet_Ioi).const_mul c₁
  have hint2 : IntegrableOn (fun x : ℝ ↦
      c₂ * (Z.eval x * (Polynomial.genLaguerre ℝ α M).eval x *
        (x ^ α * Real.exp (-x)))) (Set.Ioi 0) :=
    ((Polynomial.integrableOn_poly_mul_laguerreWeight hα
      (Z * Polynomial.genLaguerre ℝ α M)).congr_fun
      (fun x _ ↦ by simp [Polynomial.eval_mul]) measurableSet_Ioi).const_mul c₂
  have hintZQ : IntegrableOn (fun x : ℝ ↦
      (Z.eval x * Q.eval x) * (x ^ α * Real.exp (-x))) (Set.Ioi 0) :=
    (Polynomial.integrableOn_poly_mul_laguerreWeight hα (Z * Q)).congr_fun
      (fun x _ ↦ by simp [Polynomial.eval_mul]) measurableSet_Ioi
  have horthQ : ∫ x in Set.Ioi (0 : ℝ),
      (Z.eval x * Q.eval x) * (x ^ α * Real.exp (-x)) = 0 := by
    have hsplit : ∫ x in Set.Ioi (0 : ℝ),
        (Z.eval x * Q.eval x) * (x ^ α * Real.exp (-x)) =
        c₁ * (∫ x in Set.Ioi (0 : ℝ),
          Z.eval x * (Polynomial.genLaguerre ℝ α (M - 1)).eval x * (x ^ α * Real.exp (-x))) +
        c₂ * (∫ x in Set.Ioi (0 : ℝ),
          Z.eval x * (Polynomial.genLaguerre ℝ α M).eval x * (x ^ α * Real.exp (-x))) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add hint1 hint2]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; ring
    rw [hsplit, horth1, horth2, mul_zero, mul_zero, add_zero]
  obtain ⟨q, hqp, _, hqroots⟩ := Q.exists_prod_multiset_X_sub_C_mul
  have hQfac : Q = (∏ r ∈ Q.roots.toFinset, (X - C r) ^ Q.rootMultiplicity r) * q := by
    rw [← Polynomial.prod_multiset_root_eq_finset_root, hqp]
  have hqne : q ≠ 0 := fun hq0 ↦ hQne (by rw [hQfac, hq0, mul_zero])
  set A : Finset ℝ := Q.roots.toFinset.filter (fun r ↦ 0 < r)
  set B : Finset ℝ := Q.roots.toFinset.filter (fun r ↦ ¬ (0 < r))
  have hsplit : Q.roots.toFinset = A ∪ B := (Finset.filter_union_filter_not_eq _ _).symm
  have hdisj : Disjoint A B := Finset.disjoint_filter_filter_not _ _ _
  have hSA : S ⊆ A := fun r hr ↦ by
    simp only [S, A, Finset.mem_filter] at hr ⊢; exact ⟨hr.1, hr.2.1⟩
  let R : ℝ[X] := (∏ r ∈ B, (X - C r) ^ Q.rootMultiplicity r) * q
  have hRno : ∀ x : ℝ, 0 < x → R.eval x ≠ 0 := by
    intro x hx hRx; rw [Polynomial.eval_mul, Polynomial.eval_prod] at hRx
    rcases mul_eq_zero.mp hRx with hB0 | hq0
    · obtain ⟨r, hrB, hr0⟩ := Finset.prod_eq_zero_iff.mp hB0
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hr0
      exact (Finset.mem_filter.mp hrB).2 ((sub_eq_zero.mp (eq_zero_of_pow_eq_zero hr0)) ▸ hx)
    · exact Multiset.notMem_zero x (hqroots ▸ (Polynomial.mem_roots hqne).mpr hq0)
  have hZQeval : ∀ x : ℝ, Z.eval x * Q.eval x =
      (∏ r ∈ A, (x - r) ^ (Q.rootMultiplicity r + if r ∈ S then 1 else 0)) * R.eval x := by
    intro x
    have hQev : Q.eval x = (∏ r ∈ A, (x - r) ^ Q.rootMultiplicity r) * R.eval x := by
      conv_lhs => rw [hQfac, hsplit, Finset.prod_union hdisj, mul_assoc]
      simp only [R, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hZev : Z.eval x = ∏ r ∈ A, (x - r) ^ (if r ∈ S then 1 else 0) := by
      rw [← Finset.prod_subset hSA (fun r _ hrS ↦ by simp [hrS])]
      simp only [Z, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      exact Finset.prod_congr rfl fun r hr ↦ by simp [hr]
    rw [hZev, hQev, ← mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg (· * R.eval x) (Finset.prod_congr rfl fun r _ ↦ by rw [← pow_add, add_comm])
  have heven_exp : ∀ r ∈ A, Even (Q.rootMultiplicity r + if r ∈ S then 1 else 0) := by
    intro r hr
    by_cases hodd : Odd (Q.rootMultiplicity r)
    · have hrS : r ∈ S := Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2, hodd⟩
      rw [ite_eq_left hrS]; exact hodd.add_odd odd_one
    · have hrS : r ∉ S := fun h ↦ hodd (Finset.mem_filter.mp h).2.2
      rw [ite_eq_right hrS, add_zero]; exact Nat.not_odd_iff_even.mp hodd
  have hprod_nonneg : ∀ x : ℝ,
      0 ≤ ∏ r ∈ A, (x - r) ^ (Q.rootMultiplicity r + if r ∈ S then 1 else 0) :=
    fun x ↦ Finset.prod_nonneg fun r hr ↦ (heven_exp r hr).pow_nonneg (x - r)
  have hex : ∃ c : ℝ, 0 < c ∧
      0 < ∏ r ∈ A, (c - r) ^ (Q.rootMultiplicity r + if r ∈ S then 1 else 0) := by
    obtain ⟨c, hcIoi, hcnot⟩ := ((Set.Ioi_infinite (0 : ℝ)).sdiff A.finite_toSet).nonempty
    refine ⟨c, hcIoi, Finset.prod_pos fun r hr ↦ ?_⟩
    have hcr : c - r ≠ 0 := sub_ne_zero.mpr fun h ↦ hcnot (h ▸ hr)
    exact lt_of_le_of_ne ((heven_exp r hr).pow_nonneg (c - r)) (pow_ne_zero _ hcr).symm
  rcases eval_constant_sign_on_Ioi_of_no_roots hRno with hRpos | hRneg
  · have hpos := integral_laguerreWeight_mul_pos_of_nonneg_on_Ioi (α := α)
      (f := fun x ↦ Z.eval x * Q.eval x) (Z.continuous.mul Q.continuous) hintZQ
      (fun x hx ↦ (hZQeval x).symm ▸ mul_nonneg (hprod_nonneg x) (hRpos x hx).le)
      (by rcases hex with ⟨c, hc, hcp⟩
          exact ⟨c, hc, (hZQeval c).symm ▸ mul_pos hcp (hRpos c hc)⟩)
    linarith
  · have hintZQ_neg : IntegrableOn (fun x : ℝ ↦
        (-(Z.eval x * Q.eval x)) * (x ^ α * Real.exp (-x))) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hintZQ.const_mul (-1)) (fun x _ ↦ by ring) measurableSet_Ioi
    have hpos := integral_laguerreWeight_mul_pos_of_nonneg_on_Ioi (α := α)
      (f := fun x ↦ -(Z.eval x * Q.eval x))
      (continuous_neg.comp (Z.continuous.mul Q.continuous)) hintZQ_neg
      (fun x hx ↦ by
        rw [hZQeval x]
        linarith [mul_nonpos_of_nonneg_of_nonpos (hprod_nonneg x) (hRneg x hx).le])
      (by rcases hex with ⟨c, hc, hcp⟩
          exact ⟨c, hc, by rw [hZQeval c]; linarith [mul_neg_of_pos_of_neg hcp (hRneg c hc)]⟩)
    have hneg_int : ∫ x in Set.Ioi (0 : ℝ),
        (-(Z.eval x * Q.eval x)) * (x ^ α * Real.exp (-x)) =
        -(∫ x in Set.Ioi (0 : ℝ), (Z.eval x * Q.eval x) * (x ^ α * Real.exp (-x))) := by
      simp_rw [neg_mul]; exact integral_neg _
    rw [hneg_int, horthQ, neg_zero] at hpos; exact lt_irrefl 0 hpos

private lemma pos_roots_card_eq_of_endpoint_signs {Q : ℝ[X]} {M : ℕ} (hQ0 : 0 < Q.eval 0)
    (hQtop : ∃ R₀ : ℝ, ∀ x : ℝ, R₀ < x → 0 < (-1 : ℝ) ^ M * Q.eval x)
    (hodd_ge : M - 1 ≤ (Q.roots.toFinset.filter
      (fun r ↦ 0 < r ∧ Odd (Q.rootMultiplicity r))).card)
    (hcount_le : Q.roots.countP (fun r ↦ 0 < r) ≤ M) :
    (Q.roots.toFinset.filter (fun r ↦ 0 < r)).card = M := by
  classical
  have hQne : Q ≠ 0 := fun hz ↦ by simp [hz] at hQ0
  set A : Finset ℝ := Q.roots.toFinset.filter (fun r ↦ 0 < r)
  set S : Finset ℝ := Q.roots.toFinset.filter (fun r ↦ 0 < r ∧ Odd (Q.rootMultiplicity r))
  have hSA : S ⊆ A := fun r hr ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.1⟩
  have hA_bounds : M - 1 ≤ A.card ∧ A.card ≤ M :=
    ⟨hodd_ge.trans (Finset.card_le_card hSA),
      (card_toFinset_filter_le_countP Q.roots _).trans hcount_le⟩
  rcases eq_or_lt_of_le hA_bounds.2 with hA_eq | hA_lt
  · exact hA_eq
  · exfalso
    have hM_pos : 1 ≤ M := by omega
    have hA_eq_sub : A.card = M - 1 := by omega
    have hSA_eq : S = A := Finset.eq_of_subset_of_card_le hSA (by omega)
    obtain ⟨q, hqp, _, hqroots⟩ := Q.exists_prod_multiset_X_sub_C_mul
    have hQfac : Q = (∏ r ∈ Q.roots.toFinset, (X - C r) ^ Q.rootMultiplicity r) * q := by
      rw [← Polynomial.prod_multiset_root_eq_finset_root, hqp]
    set B : Finset ℝ := Q.roots.toFinset.filter (fun r ↦ ¬ (0 < r))
    have hsplit : Q.roots.toFinset = A ∪ B := (Finset.filter_union_filter_not_eq _ _).symm
    have hdisj : Disjoint A B := Finset.disjoint_filter_filter_not _ _ _
    let q₀ : ℝ[X] := (∏ r ∈ B, (X - C r) ^ Q.rootMultiplicity r) * q
    have hQ_eq_q₀ : ∀ x : ℝ, Q.eval x =
        (∏ r ∈ A, (x - r) ^ Q.rootMultiplicity r) * q₀.eval x := by
      intro x; conv_lhs => rw [hQfac, hsplit, Finset.prod_union hdisj, mul_assoc]
      simp only [q₀, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hq₀_no : ∀ x : ℝ, 0 < x → q₀.eval x ≠ 0 := by
      intro x hx hq₀x; rw [Polynomial.eval_mul, Polynomial.eval_prod] at hq₀x
      rcases mul_eq_zero.mp hq₀x with hB0 | hq0
      · obtain ⟨r, hrB, hr0⟩ := Finset.prod_eq_zero_iff.mp hB0
        rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hr0
        exact (Finset.mem_filter.mp hrB).2 ((sub_eq_zero.mp (eq_zero_of_pow_eq_zero hr0)) ▸ hx)
      · have hmem : x ∈ q.roots := (Polynomial.mem_roots (fun h0 ↦ hQne (by
          rw [hQfac, h0, mul_zero]))).mpr hq0
        exact Multiset.notMem_zero x (hqroots ▸ hmem)
    have hq₀_0 : q₀.eval 0 ≠ 0 := fun h0 ↦ by
      have := hQ_eq_q₀ 0; rw [h0, mul_zero] at this; linarith
    obtain ⟨R₀, hR₀⟩ := hQtop
    set B_A : ℝ := ∑ r ∈ A, |r|
    set x_big : ℝ := max (max R₀ B_A) 0 + 1
    have hx_big_pos : 0 < x_big := by linarith [le_max_right (max R₀ B_A) (0 : ℝ)]
    have hx_big_R₀ : R₀ < x_big := by
      linarith [le_max_left R₀ B_A, le_max_left (max R₀ B_A) (0 : ℝ)]
    have hprod_big_pos : 0 < ∏ r ∈ A, (x_big - r) ^ Q.rootMultiplicity r := by
      refine Finset.prod_pos fun r hr ↦ pow_pos (sub_pos.mpr ?_) _
      have hr_le : r ≤ B_A := (le_abs_self r).trans
        (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hr)
      linarith [le_max_right R₀ B_A, le_max_left (max R₀ B_A) (0 : ℝ)]
    have hQ_big := hR₀ x_big hx_big_R₀
    rw [hQ_eq_q₀ x_big] at hQ_big
    have hq₀_big : 0 < (-1 : ℝ) ^ M * q₀.eval x_big :=
      pos_of_mul_pos_right (by linear_combination hQ_big :
        0 < (∏ r ∈ A, (x_big - r) ^ Q.rootMultiplicity r) * ((-1 : ℝ) ^ M * q₀.eval x_big))
        hprod_big_pos.le
    have hq₀_same : 0 < (-1 : ℝ) ^ M * q₀.eval 0 := by
      rcases eval_constant_sign_on_Ici_of_no_roots hq₀_0 hq₀_no with hpos | hneg
      · have h2 := hpos 0 le_rfl
        rcases Nat.even_or_odd M with he | ho
        · rw [he.neg_one_pow, one_mul] at hq₀_big ⊢; exact h2
        · rw [ho.neg_one_pow, neg_one_mul, neg_pos] at hq₀_big
          linarith [hpos x_big hx_big_pos.le]
      · have h2 := hneg 0 le_rfl
        rcases Nat.even_or_odd M with he | ho
        · rw [he.neg_one_pow, one_mul] at hq₀_big; linarith [hneg x_big hx_big_pos.le]
        · rw [ho.neg_one_pow, neg_one_mul, neg_pos] at hq₀_big ⊢; exact h2
    rw [hQ_eq_q₀ 0] at hQ0
    have hprod_0 : (∏ r ∈ A, ((0 : ℝ) - r) ^ Q.rootMultiplicity r) =
        (-1 : ℝ) ^ (∑ r ∈ A, Q.rootMultiplicity r) *
          (∏ r ∈ A, r ^ Q.rootMultiplicity r) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ ↦ by rw [zero_sub, neg_eq_neg_one_mul, mul_pow]
    have hprod_r_pos : 0 < ∏ r ∈ A, r ^ Q.rootMultiplicity r :=
      Finset.prod_pos fun r hr ↦ pow_pos (Finset.mem_filter.mp hr).2 _
    have hsum_odd : Odd (∑ r ∈ A, Q.rootMultiplicity r) ↔ Odd A.card := by
      have hall_odd : ∀ r ∈ A, Odd (Q.rootMultiplicity r) := fun r hr ↦
        (Finset.mem_filter.mp (hSA_eq ▸ hr)).2.2
      clear hSA_eq hSA hA_bounds hA_lt hA_eq_sub hodd_ge hcount_le hQ0 hprod_0
        hq₀_same hq₀_big hq₀_no hq₀_0 hQ_eq_q₀ hprod_r_pos hQ_big hprod_big_pos B_A x_big
        hx_big_pos hx_big_R₀ q₀ B hsplit hdisj
      revert hall_odd; induction A using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hall_odd; rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        have ha_odd := hall_odd a (Finset.mem_insert_self a s)
        have hs_ih := ih (fun r hr ↦ hall_odd r (Finset.mem_insert_of_mem hr))
        rcases Nat.even_or_odd s.card with he | ho
        · have he_sum : Even (∑ r ∈ s, Q.rootMultiplicity r) :=
            Nat.not_odd_iff_even.mp (fun ho_s ↦ Nat.not_odd_iff_even.mpr he (hs_ih.mp ho_s))
          exact ⟨fun _ ↦ he.add_odd odd_one, fun _ ↦ ha_odd.add_even he_sum⟩
        · have ho_sum : Odd (∑ r ∈ s, Q.rootMultiplicity r) := hs_ih.mpr ho
          exact ⟨fun h ↦ absurd h (Nat.not_odd_iff_even.mpr (ha_odd.add_odd ho_sum)),
            fun h ↦ absurd h (Nat.not_odd_iff_even.mpr (ho.add_odd odd_one))⟩
    have hpar_diff : (-1 : ℝ) ^ (∑ r ∈ A, Q.rootMultiplicity r) = -((-1 : ℝ) ^ M) := by
      rw [hA_eq_sub] at hsum_odd
      rcases Nat.even_or_odd M with he | ho
      · have ⟨k, hk⟩ := he
        rw [he.neg_one_pow, (hsum_odd.mpr ⟨k - 1, by omega⟩).neg_one_pow]
      · have ⟨k, hk⟩ := ho
        have he_sub : Even (M - 1) := ⟨k, by omega⟩
        have hnot_odd : ¬ Odd (∑ r ∈ A, Q.rootMultiplicity r) :=
          fun h ↦ Nat.not_odd_iff_even.mpr he_sub (hsum_odd.mp h)
        rw [ho.neg_one_pow, (Nat.not_odd_iff_even.mp hnot_odd).neg_one_pow]; ring
    rw [hprod_0, hpar_diff] at hQ0
    have hcontra : (-1 : ℝ) ^ M * q₀.eval 0 < 0 :=
      neg_of_mul_neg_left (by linarith :
        ((-1 : ℝ) ^ M * q₀.eval 0) * (∏ r ∈ A, r ^ Q.rootMultiplicity r) < 0) hprod_r_pos.le
    linarith

private lemma alt_term_pos {M i : ℕ} {β μ : ℝ} (hi : i < M)
    (hprod : 0 < ∏ j ∈ Finset.range i, (β + (j : ℝ)))
    (hfac : 0 < μ + (M : ℝ) / ((M : ℝ) - (i : ℝ))) :
    0 < (-1 : ℝ) ^ i * ((-1 : ℝ) ^ i * (Nat.choose (M - 1) i : ℝ) /
      (∏ j ∈ Finset.range i, (β + (j : ℝ))) *
      (μ + (M : ℝ) / ((M : ℝ) - (i : ℝ)))) := by
  have hsq : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hch_pos : (0 : ℝ) < (Nat.choose (M - 1) i : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have heq : (-1 : ℝ) ^ i * ((-1 : ℝ) ^ i * (Nat.choose (M - 1) i : ℝ) /
        (∏ j ∈ Finset.range i, (β + (j : ℝ))) * (μ + (M : ℝ) / ((M : ℝ) - (i : ℝ)))) =
      ((Nat.choose (M - 1) i : ℝ) / (∏ j ∈ Finset.range i, (β + (j : ℝ)))) *
        (μ + (M : ℝ) / ((M : ℝ) - (i : ℝ))) := by
    calc _ = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) *
          (((Nat.choose (M - 1) i : ℝ) / (∏ j ∈ Finset.range i, (β + (j : ℝ)))) *
            (μ + (M : ℝ) / ((M : ℝ) - (i : ℝ)))) := by ring
      _ = _ := by rw [hsq, one_mul]
  rw [heq]; exact mul_pos (div_pos hch_pos hprod) hfac

/-- Exact positive root count of `omegaDenomPoly M k γ`: for `k ∈ ℤ \ {0}`, `γ < 0` with
`|γ| < 1 / 2`, and `M : ℕ` (`1 ≤ M` if `0 < k`), the polynomial `omegaDenomPoly M k γ` has `M`
distinct positive roots when `k < 0` and `M - 1` distinct positive roots when `0 < k`. -/
theorem zeros_of_omega_denom {k : ℤ} (hk : k ≠ 0) {γ : ℝ} (hγ_neg : γ < 0)
    (hγ_abs : |γ| < 1 / 2) {M : ℕ} (hM : k < 0 ∨ 1 ≤ M) :
    ((omegaDenomPoly M (k : ℝ) γ).roots.toFinset.filter (fun x ↦ 0 < x)).card =
      if k < 0 then M else M - 1 := by
  classical
  have hk_abs_ge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  obtain ⟨hρ_pos, hρ_sq⟩ := gordonRho_pos_sq (k := (k : ℝ)) (γ := γ) (by linarith)
  set ρ : ℝ := gordonRho (k : ℝ) γ
  set β : ℝ := 2 * ρ + 1
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hβ_ne : ∀ j : ℕ, β + (j : ℝ) ≠ 0 := fun j ↦ by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  have hprod_pos : ∀ i : ℕ, 0 < ∏ j ∈ Finset.range i, (β + (j : ℝ)) := fun i ↦
    Finset.prod_pos fun j _ ↦ by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  set Q : ℝ[X] := omegaDenomPoly M (k : ℝ) γ
  rcases eq_or_ne M 0 with rfl | hM_ne0
  · have hk_neg : k < 0 := hM.resolve_right (by omega)
    rw [ite_eq_left hk_neg]
    have hQ1 : Q = 1 := by
      simp only [Q, omegaDenomPoly, Nat.cast_zero, zero_div, map_zero, zero_mul, zero_add,
        confluentPoly, Finset.range_one, Finset.sum_singleton, pow_zero,
        Nat.choose_self, Nat.cast_one, mul_one, Finset.range_zero, Finset.prod_empty, div_one,
        map_one]
    rw [hQ1, Polynomial.roots_one]; simp
  · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM_ne0
    have hM_ne_r : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_ne0
    have hM_ge_one : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    set R_den : ℝ := Real.sqrt (((M : ℝ) + ρ) ^ 2 + γ ^ 2)
    have hR_den_pos : 0 < R_den := Real.sqrt_pos.mpr (by positivity)
    have hR_den_sq : R_den ^ 2 = ((M : ℝ) + ρ) ^ 2 + γ ^ 2 := Real.sq_sqrt (by positivity)
    have hR_gt_abs_k : |(k : ℝ)| < R_den := by
      have hsq : |(k : ℝ)| ^ 2 < R_den ^ 2 := by rw [sq_abs, hR_den_sq]; nlinarith
      exact (abs_lt_of_sq_lt_sq' (by linarith) hR_den_pos.le).2
    have hden_neg : (k : ℝ) - R_den < 0 := by linarith [le_abs_self (k : ℝ), hR_gt_abs_k]
    set μ : ℝ := (M : ℝ) / ((k : ℝ) - R_den)
    have hQ_eq : Q = Polynomial.C μ * confluentPoly (M - 1) β + confluentPoly M β := rfl
    have hQ_coeff : ∀ i ≤ M, Q.coeff i =
        if i = M then (-1 : ℝ) ^ M / (∏ j ∈ Finset.range M, (β + (j : ℝ)))
        else (-1 : ℝ) ^ i * (Nat.choose (M - 1) i : ℝ) /
          (∏ j ∈ Finset.range i, (β + (j : ℝ))) * (μ + (M : ℝ) / ((M : ℝ) - (i : ℝ))) := by
      intro i hi
      rw [hQ_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_confluentPoly,
        coeff_confluentPoly, ite_eq_left hi]
      by_cases hiM : i = M
      · rw [hiM, ite_eq_left rfl, ite_eq_right (by omega : ¬ M ≤ M - 1)]; simp
      · have hi_lt : i ≤ M - 1 := by omega
        rw [ite_eq_right hiM, ite_eq_left hi_lt]
        have hch_real : (Nat.choose M i : ℝ) =
            (Nat.choose (M - 1) i : ℝ) * ((M : ℝ) / ((M : ℝ) - (i : ℝ))) := by
          have h1 : M * Nat.choose (M - 1) i = (M - i) * Nat.choose M i := by
            have hmul := Nat.choose_mul (n := M) (k := M - i) (s := 1) (by omega)
            rw [Nat.choose_symm hi, Nat.choose_one_right, Nat.choose_one_right,
              show M - i - 1 = M - 1 - i by omega, Nat.choose_symm hi_lt] at hmul
            linarith
          have hcast : (((M - i : ℕ) : ℝ)) * (Nat.choose M i : ℝ) =
              (M : ℝ) * (Nat.choose (M - 1) i : ℝ) := by exact_mod_cast h1.symm
          rw [Nat.cast_sub hi] at hcast
          have hsub_ne : (M : ℝ) - (i : ℝ) ≠ 0 := by
            have : (i : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : i < M)
            linarith
          field_simp [hsub_ne]; linear_combination hcast
        rw [hch_real]; ring
    have hQ_deg : Q.natDegree = M := by
      refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
      · rw [hQ_eq]; refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          rw [confluentPoly_def]; refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨by omega, fun i hi ↦ (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_⟩
          have := Finset.mem_range.mp hi; omega
        · rw [confluentPoly_def]; refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le M, fun i hi ↦ (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_⟩
          have := Finset.mem_range.mp hi; omega
      · rw [hQ_coeff M le_rfl, ite_eq_left rfl]
        exact div_ne_zero (pow_ne_zero M (by norm_num)) (hprod_pos M).ne'
    have hQ_ne0 : Q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hQ_deg; omega
    have hμ_neg_case : k < 0 → 0 < μ + 1 := by
      intro hk_neg
      have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have hR_gt_M : (M : ℝ) < R_den := by
        have : (M : ℝ) ^ 2 < R_den ^ 2 := by rw [hR_den_sq]; nlinarith
        exact (abs_lt_of_sq_lt_sq' (by linarith) hR_den_pos.le).2
      have hμ_gt : -1 < μ := by dsimp only [μ]; rw [lt_div_iff_of_neg hden_neg]; linarith
      linarith
    have hμ_pos_case : 0 < k → μ + 1 < 0 ∧ (2 ≤ M → 0 < μ + (M : ℝ) / ((M : ℝ) - 1)) := by
      intro hk_pos
      have hk_r : 0 < (k : ℝ) := by exact_mod_cast hk_pos
      have hk_sq_eq : (k : ℝ) ^ 2 = ρ ^ 2 + γ ^ 2 := by linarith
      have hdiff_prod : (R_den - (k : ℝ)) * (R_den + (k : ℝ)) =
          (M : ℝ) * ((M : ℝ) + 2 * ρ) := by
        calc (R_den - (k : ℝ)) * (R_den + (k : ℝ)) = R_den ^ 2 - (k : ℝ) ^ 2 := by ring
          _ = ((M : ℝ) + ρ) ^ 2 + γ ^ 2 - (ρ ^ 2 + γ ^ 2) := by rw [hR_den_sq, hk_sq_eq]
          _ = (M : ℝ) * ((M : ℝ) + 2 * ρ) := by ring
      have hM2ρ : 0 < (M : ℝ) + 2 * ρ := by positivity
      have hμ_rat : -μ = (R_den + (k : ℝ)) / ((M : ℝ) + 2 * ρ) := by
        dsimp only [μ]; rw [← div_neg, neg_sub]
        field_simp [(show R_den - (k : ℝ) ≠ 0 by linarith), hM2ρ.ne']
        linear_combination -hdiff_prod
      have hk_gt_ρ : ρ < (k : ℝ) := by
        have : ρ ^ 2 < (k : ℝ) ^ 2 := by linarith [sq_pos_iff.mpr hγ_neg.ne]
        exact (abs_lt_of_sq_lt_sq' (by linarith) hk_r.le).2
      have hR_gt_Mρ : (M : ℝ) + ρ < R_den := by
        have : ((M : ℝ) + ρ) ^ 2 < R_den ^ 2 := by
          rw [hR_den_sq]; linarith [sq_pos_iff.mpr hγ_neg.ne]
        exact (abs_lt_of_sq_lt_sq' (by linarith) hR_den_pos.le).2
      refine ⟨by linarith [show 1 < -μ by rw [hμ_rat, one_lt_div hM2ρ]; linarith], fun hM2 ↦ ?_⟩
      have hk_le_ρ_abs : (k : ℝ) ≤ ρ + |γ| := by
        have : (k : ℝ) ^ 2 ≤ (ρ + |γ|) ^ 2 := by
          rw [hk_sq_eq]; nlinarith [sq_abs γ, show 0 ≤ 2 * ρ * |γ| by positivity]
        exact (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2
      have hR_le_Mρ_abs : R_den ≤ (M : ℝ) + ρ + |γ| := by
        have : R_den ^ 2 ≤ ((M : ℝ) + ρ + |γ|) ^ 2 := by
          rw [hR_den_sq]; nlinarith [sq_abs γ, show 0 ≤ 2 * ((M : ℝ) + ρ) * |γ| by positivity]
        exact (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2
      have hM1_pos : 0 < (M : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
        linarith
      have hfrac_lt : 2 * |γ| / ((M : ℝ) + 2 * ρ) < 1 / ((M : ℝ) - 1) := by
        rw [div_lt_div_iff₀ hM2ρ hM1_pos]; nlinarith [hγ_abs, hM1_pos, hρ_pos]
      have h1 : -μ ≤ 1 + 2 * |γ| / ((M : ℝ) + 2 * ρ) := by
        rw [hμ_rat]
        calc (R_den + (k : ℝ)) / ((M : ℝ) + 2 * ρ)
            ≤ (((M : ℝ) + 2 * ρ) + 2 * |γ|) / ((M : ℝ) + 2 * ρ) :=
              div_le_div_of_nonneg_right (by linarith) hM2ρ.le
          _ = 1 + 2 * |γ| / ((M : ℝ) + 2 * ρ) := by field_simp [hM2ρ.ne']
      have h2 : 1 + 1 / ((M : ℝ) - 1) = (M : ℝ) / ((M : ℝ) - 1) := by
        field_simp [hM1_pos.ne']; ring
      linarith
    rcases eq_or_ne M 1 with rfl | hM_ne1
    · have hc0 : confluentPoly 0 β = 1 := by simp [confluentPoly]
      have hc1 : confluentPoly 1 β = 1 - Polynomial.C (1 / β) * X := by
        simp [confluentPoly, Finset.sum_range_succ, div_eq_mul_inv, sub_eq_add_neg]
      have hβ_inv_ne : (1 / β : ℝ) ≠ 0 := one_div_ne_zero hβ_pos.ne'
      set x₀ : ℝ := β * (μ + 1)
      have hQ_fac : Q = Polynomial.C (-(1 / β)) * (X - Polynomial.C x₀) := by
        rw [hQ_eq, Nat.sub_self, hc0, hc1]; dsimp [x₀]
        simp only [one_div, map_neg, map_one, map_mul, map_add]
        have hbb : Polynomial.C β⁻¹ * Polynomial.C β = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hβ_pos.ne', map_one]
        calc Polynomial.C μ * 1 + (1 - Polynomial.C β⁻¹ * X)
            = -Polynomial.C β⁻¹ * X + 1 * (Polynomial.C μ + 1) := by ring
          _ = -Polynomial.C β⁻¹ * X + (Polynomial.C β⁻¹ * Polynomial.C β) *
                (Polynomial.C μ + 1) := by rw [hbb]
          _ = -Polynomial.C β⁻¹ * (X - Polynomial.C β * (Polynomial.C μ + 1)) := by ring
      rw [hQ_fac, Polynomial.roots_C_mul _ (neg_ne_zero.mpr hβ_inv_ne),
        Polynomial.roots_X_sub_C, Multiset.toFinset_singleton]
      by_cases hk_neg : k < 0
      · rw [ite_eq_left hk_neg, Finset.filter_singleton,
          ite_eq_left (mul_pos hβ_pos (hμ_neg_case hk_neg)), Finset.card_singleton]
      · rw [ite_eq_right hk_neg, Nat.sub_self, Finset.filter_singleton,
          ite_eq_right (not_lt_of_gt (mul_neg_of_pos_of_neg hβ_pos (hμ_pos_case (by omega)).1)),
          Finset.card_empty]
    · have hM2 : 2 ≤ M := by omega
      have hc₂_ne : ((M ! : ℝ) / (∏ j ∈ Finset.range M, (β + (j : ℝ)))) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)) (hprod_pos M).ne'
      have hQ_lag : Q =
          Polynomial.C (μ * (((M - 1)! : ℝ) /
            (∏ j ∈ Finset.range (M - 1), (β + (j : ℝ))))) *
            Polynomial.genLaguerre ℝ (β - 1) (M - 1) +
          Polynomial.C ((M ! : ℝ) / (∏ j ∈ Finset.range M, (β + (j : ℝ)))) *
            Polynomial.genLaguerre ℝ (β - 1) M := by
        rw [hQ_eq, confluentPoly_eq_genLaguerre (M - 1) (fun j _ ↦ hβ_ne j),
          confluentPoly_eq_genLaguerre M (fun j _ ↦ hβ_ne j), ← mul_assoc, ← Polynomial.C_mul]
      have hodd_ge : M - 1 ≤ (Q.roots.toFinset.filter
          (fun r ↦ 0 < r ∧ Odd (Q.rootMultiplicity r))).card := by
        simpa only [hQ_lag] using
          omegaDenom_odd_pos_roots_ge (by dsimp [β]; linarith : -1 < β - 1) hM2 hc₂_ne
      by_cases hk_neg : k < 0
      · rw [ite_eq_left hk_neg]
        have hμ1 := hμ_neg_case hk_neg
        have hsign_alt : ∀ i ≤ M, 0 < (-1 : ℝ) ^ i * Q.coeff i := by
          intro i hi; rw [hQ_coeff i hi]
          by_cases hiM : i = M
          · rw [hiM, ite_eq_left rfl, ← mul_div_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
              one_pow, one_div]; exact inv_pos.mpr (hprod_pos M)
          · rw [ite_eq_right hiM]
            have hsub_pos : 0 < (M : ℝ) - (i : ℝ) := by
              have : (i : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : i < M)
              linarith
            have hfrac_ge : (1 : ℝ) ≤ (M : ℝ) / ((M : ℝ) - (i : ℝ)) := by
              rw [one_le_div hsub_pos]; linarith [Nat.cast_nonneg (α := ℝ) i]
            exact alt_term_pos (by omega) (hprod_pos i) (by linarith)
        have hsv : Q.signVariations = M := by
          rw [Polynomial.signVariations, Polynomial.coeffList_of_ne_zero hQ_ne0, hQ_deg]
          exact list_signVariations_alternating M Q.coeff hsign_alt
        refine pos_roots_card_eq_of_endpoint_signs ?_ ?_ hodd_ge
          (hsv ▸ Polynomial.roots_countP_pos_le_signVariations Q)
        · rw [← Polynomial.coeff_zero_eq_eval_zero, hQ_coeff 0 (Nat.zero_le M),
            ite_eq_right (by omega)]; simp [hM_ne_r, hμ1]
        · refine ⟨max 1 ((∏ j ∈ Finset.range M, (β + (j : ℝ))) *
              (∑ i ∈ Finset.range M, |Q.coeff i|)), fun x hxR ↦ ?_⟩
          set dM : ℝ := ∏ j ∈ Finset.range M, (β + (j : ℝ))
          set B_c : ℝ := ∑ i ∈ Finset.range M, |Q.coeff i|
          have hdM_pos : 0 < dM := hprod_pos M
          have hx1 : 1 < x := (le_max_left _ _).trans_lt hxR
          have hx_pos : 0 < x := by linarith
          have hx_bd : dM * B_c < x := (le_max_right _ _).trans_lt hxR
          let R_rem : ℝ[X] := ∑ i ∈ Finset.range M, Polynomial.C (Q.coeff i) * X ^ i
          have hQ_split : Q = Polynomial.C (Q.coeff M) * X ^ M + R_rem := by
            ext j; rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
            by_cases hjM : j = M
            · subst hjM; rw [ite_eq_left rfl, mul_one, Finset.sum_eq_zero (fun i hi ↦
                ite_eq_right (by have := Finset.mem_range.mp hi; omega)), add_zero]
            · rw [ite_eq_right hjM, mul_zero, zero_add]
              by_cases hjlt : j < M
              · exact ((Finset.sum_eq_single j (fun i _ hij ↦ ite_eq_right hij.symm)
                  (fun hnot ↦ absurd (Finset.mem_range.mpr hjlt) hnot)).trans
                  (ite_eq_left rfl)).symm
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j)]
                exact (Finset.sum_eq_zero fun i hi ↦
                  ite_eq_right (by have := Finset.mem_range.mp hi; omega)).symm
          have hR_bd : |R_rem.eval x| ≤ B_c * x ^ (M - 1) := by
            rw [Polynomial.eval_finsetSum, Finset.sum_mul]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_X, abs_mul, abs_pow, abs_of_pos hx_pos]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hx1.le (by have := Finset.mem_range.mp hi; omega))
              (abs_nonneg _)
          have hsq : (-1 : ℝ) ^ M * (-1 : ℝ) ^ M = 1 := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
          have hlead : (-1 : ℝ) ^ M * (Polynomial.C (Q.coeff M) * X ^ M).eval x =
              (1 / dM) * x ^ M := by
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_X]; rw [hQ_coeff M le_rfl, ite_eq_left rfl]
            calc (-1 : ℝ) ^ M * ((-1 : ℝ) ^ M / dM * x ^ M)
                = ((-1 : ℝ) ^ M * (-1 : ℝ) ^ M) * ((1 / dM) * x ^ M) := by ring
              _ = (1 / dM) * x ^ M := by rw [hsq, one_mul]
          have hxM : x ^ M = x * x ^ (M - 1) := by
            conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
          have hrem_lt : |(-1 : ℝ) ^ M * R_rem.eval x| < (1 / dM) * x ^ M := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hxM]
            calc |R_rem.eval x| ≤ B_c * x ^ (M - 1) := hR_bd
              _ < (x / dM) * x ^ (M - 1) := mul_lt_mul_of_pos_right
                  ((lt_div_iff₀' hdM_pos).mpr hx_bd) (pow_pos hx_pos _)
              _ = (1 / dM) * (x * x ^ (M - 1)) := by ring
          rw [hQ_split, Polynomial.eval_add, mul_add, hlead]
          linarith [(abs_lt.mp hrem_lt).1]
      · rw [ite_eq_right hk_neg]
        obtain ⟨hμ_lt_0, hμ_gt_M⟩ := hμ_pos_case (by omega : 0 < k)
        have hμM := hμ_gt_M hM2
        have hc0 : Q.coeff 0 < 0 := by
          rw [hQ_coeff 0 (Nat.zero_le M), ite_eq_right (by omega)]; simp [hM_ne_r, hμ_lt_0]
        have hsign_tail : ∀ i, 1 ≤ i → i ≤ M → 0 < (-1 : ℝ) ^ i * Q.coeff i := by
          intro i hi1 hiM; rw [hQ_coeff i hiM]
          by_cases hiM_ne : i = M
          · rw [hiM_ne, ite_eq_left rfl, ← mul_div_assoc, ← pow_add, ← two_mul, pow_mul,
              neg_one_sq, one_pow, one_div]; exact inv_pos.mpr (hprod_pos M)
          · rw [ite_eq_right hiM_ne]
            have hsub_pos : 0 < (M : ℝ) - (i : ℝ) := by
              have : (i : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : i < M)
              linarith
            have hsub_le : (M : ℝ) - (i : ℝ) ≤ (M : ℝ) - 1 := by
              have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
              linarith
            have hfrac_ge : (M : ℝ) / ((M : ℝ) - 1) ≤ (M : ℝ) / ((M : ℝ) - (i : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) hsub_pos hsub_le
            exact alt_term_pos (by omega) (hprod_pos i) (by linarith)
        have hc1 : Q.coeff 1 < 0 := by
          have h1 := hsign_tail 1 le_rfl (by omega)
          simp only [pow_one, neg_one_mul, neg_pos] at h1; exact h1
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM2
        have hsv : Q.signVariations = m + 1 := by
          rw [Polynomial.signVariations, Polynomial.coeffList_of_ne_zero hQ_ne0, hQ_deg]
          exact list_signVariations_almost_alternating m Q.coeff hc0 hc1 hsign_tail
        set A : Finset ℝ := Q.roots.toFinset.filter (fun r ↦ 0 < r)
        set S : Finset ℝ := Q.roots.toFinset.filter (fun r ↦ 0 < r ∧ Odd (Q.rootMultiplicity r))
        have hSA : S ⊆ A := fun r hr ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.1⟩
        have hlo : m + 1 ≤ A.card := by simpa using hodd_ge.trans (Finset.card_le_card hSA)
        have hhi : A.card ≤ m + 1 :=
          (card_toFinset_filter_le_countP Q.roots _).trans
            (hsv ▸ Polynomial.roots_countP_pos_le_signVariations Q)
        simpa using le_antisymm hhi hlo

end

end Papers.arxiv_2112_00073
