module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun-Ming Zhu, "An alternate circular
   summation formula of theta functions and its applications", arXiv:2106.14034,
   https://arxiv.org/abs/2106.14034. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14034.CircularSummation

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Infinite $q$-Pochhammer Power Expansions via Alternate Circular Summation

This module formalizes the two hyperplane-series identities for $(q; q)_\infty^{2n}$ and
$(q^{2n}; q^{2n})_\infty^{2n}$ and their proofs via the alternate circular summation formula for
$\theta_3$ from Jun-Ming Zhu, *An alternate circular summation formula of theta functions and its
applications* (`arXiv:2106.14034v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2106.14034».oddPiShift`, `Papers.«arxiv-2106.14034».oddPiTauShift`,
  `Papers.«arxiv-2106.14034».oddDiffWeight`: antisymmetric odd-multiple shift vectors
  $(\frac{\pi}{4n}, \frac{3\pi}{4n}, \dots, -\frac{(2n-1)\pi}{4n})$ and their $\tau$-multiples on
  `Fin (2 * n) → ℂ`, together with the weighted difference linear form
  $\sum_{l=1}^n (s_l - s_{n+l})(2l - 1)$.
- `Papers.«arxiv-2106.14034».prod_one_add_exp_odd_pi_div_two_mul`,
  `Papers.«arxiv-2106.14034».prod_theta3_add_sub_odd_pi`,
  `Papers.«arxiv-2106.14034».altCircularCoeff_two_mul_oddPiShift`: finite cyclotomic product
  factorization of $1 + w^{2n}$, the shifted $\theta_3$ product identity producing
  $\theta_3(2nz \mid 2n\tau)$, and the closed-form evaluation of $H_{2m, 2n}$ at `oddPiShift n`.
- `Papers.«arxiv-2106.14034».qPochhammerInf_nome_pow_two_mul_first_general`,
  `Papers.«arxiv-2106.14034».qPochhammerInf_nome_pow_two_mul_first`,
  `Papers.«arxiv-2106.14034».qPochhammerInf_pow_two_mul_first`: the general-$m$, $m = 1$ upper
  half-plane, and punctured open unit-disk expansions of $(q; q)_\infty^{2n}$.
- `Papers.«arxiv-2106.14034».prod_qPochhammerInf_pow_range`,
  `Papers.«arxiv-2106.14034».prod_theta3_add_sub_odd_pi_mul_tau`,
  `Papers.«arxiv-2106.14034».altCircularCoeff_oddPiTauShift`: base-splitting infinite product
  identity for `qPochhammerInf`, the $\tau$-shifted $\theta_3$ product identity producing
  $\theta_3(x \mid \tau / (2n))$, and the closed-form evaluation of $H_{m, 2n}$ at
  `oddPiTauShift n τ`.
- `Papers.«arxiv-2106.14034».qPochhammerInf_nome_pow_two_mul_second_general`,
  `Papers.«arxiv-2106.14034».qPochhammerInf_nome_pow_two_mul_second`,
  `Papers.«arxiv-2106.14034».qPochhammerInf_pow_two_mul_second`: the corrected general-$m$, $m = 1$
  upper half-plane, and punctured open unit-disk expansions of $(q^{2n}; q^{2n})_\infty^{2n}$.
- `Papers.«arxiv-2106.14034».not_qPochhammerInf_nome_pow_two_mul_second_literal`: concrete
  counterexample at $n = 1$, $\tau = i$ to the unrescaled exponents printed in the second power
  expansion.

## Source correspondence

- `main.tex`, Section 1: lines 320--328 (`\label{q1}`, `\eqref{qq}`,
  `qPochhammerInf_nome_pow_two_mul_first`, `qPochhammerInf_pow_two_mul_first`), lines 330--339
  (`\label{q2}`, `\eqref{qqq}`, `qPochhammerInf_nome_pow_two_mul_second`,
  `qPochhammerInf_pow_two_mul_second`).
- `main.tex`, Section 4: lines 743--828
  (`prod_theta3_add_sub_odd_pi`, `altCircularCoeff_two_mul_oddPiShift`,
  `qPochhammerInf_nome_pow_two_mul_first_general`), lines 831--880
  (`prod_theta3_add_sub_odd_pi_mul_tau`, `altCircularCoeff_oddPiTauShift`,
  `qPochhammerInf_nome_pow_two_mul_second_general`).

## Formalization Notes

- In `arXiv:2106.14034v1`, `main.tex` lines 330--339 (`\label{q2}`, `\eqref{qqq}`) and lines
  872--876, the substitution $\tau \mapsto 2n\tau$ into the evaluation of $H_{m, 2n}$ at
  $y_l = \frac{(2l-1)\pi\tau}{4n}$, $y_{n+l} = -\frac{(2l-1)\pi\tau}{4n}$ scales the prefactor
  exponent $-\frac{m^2(2n)}{8} = -\frac{m^2 n}{4}$ by $2n$ to $-\frac{m^2 n^2}{2}$ (so $q^{-n^2/2}$
  at $m = 1$) rather than $-\frac{m^2 n}{2}$ ($q^{-n/2}$ at $m = 1$), and scales the linear phase
  exponent $\frac{1}{4n}\sum_{l=1}^n (s_l - s_{n+l})(2l-1)$ by $2n$ to
  $\frac{1}{2}\sum_{l=1}^n (s_l - s_{n+l})(2l-1)$ rather than
  $\frac{1}{4}\sum_{l=1}^n (s_l - s_{n+l})(2l-1)$. Even at $n = 1$ (where $n^2/2 = n/2 = 1/2$), the
  literal $+\frac{1}{4}$ coefficient fails at $\tau = i$, as proved in
  `not_qPochhammerInf_nome_pow_two_mul_second_literal`; the corrected identities are proved in
  `qPochhammerInf_nome_pow_two_mul_second_general`, `qPochhammerInf_nome_pow_two_mul_second`, and
  `qPochhammerInf_pow_two_mul_second`.
-/

@[expose] public section

namespace Papers.arxiv_2106_14034

/-! ### 1. Antisymmetric Odd-Multiple Shift Vectors and Weighted Difference Form -/

/-- Antisymmetric odd-multiple shift vector on `Fin (2 * n)` sending $l < n$ to
$\frac{(2l + 1)\pi}{4n}$ and $n + l$ to $-\frac{(2l + 1)\pi}{4n}$. -/
noncomputable def oddPiShift (n : ℕ) (i : Fin (2 * n)) : ℂ :=
  if i.1 < n then ((2 * i.1 + 1 : ℕ) : ℂ) * Real.pi / (4 * n)
  else -(((2 * (i.1 - n) + 1 : ℕ) : ℂ) * Real.pi / (4 * n))

/-- Modular-scaled antisymmetric odd-multiple shift vector `oddPiShift n i * τ` on `Fin (2 * n)`. -/
noncomputable def oddPiTauShift (n : ℕ) (τ : ℂ) (i : Fin (2 * n)) : ℂ :=
  oddPiShift n i * τ

/-- Odd-weighted difference linear form $\sum_{l=0}^{n-1} (s_l - s_{n+l})(2l + 1)$ for
$s : \mathrm{Fin}\,(2n) \to \mathbb{Z}$, matching $\sum_{l=1}^n (s_l - s_{n+l})(2l - 1)$ in
$1$-indexed notation. -/
def oddDiffWeight (n : ℕ) (s : Fin (2 * n) → ℤ) : ℤ :=
  ∑ l : Fin n,
    (s ((Fin.castAdd n l).cast (two_mul n).symm) -
      s ((Fin.natAdd n l).cast (two_mul n).symm)) * (2 * (l : ℕ) + 1 : ℤ)

/-- Defining piecewise formula for `oddPiShift`. -/
theorem oddPiShift_def (n : ℕ) (i : Fin (2 * n)) :
    oddPiShift n i =
      if i.1 < n then ((2 * i.1 + 1 : ℕ) : ℂ) * Real.pi / (4 * n)
      else -(((2 * (i.1 - n) + 1 : ℕ) : ℂ) * Real.pi / (4 * n)) := rfl

/-- Defining formula `oddPiTauShift n τ i = oddPiShift n i * τ`. -/
theorem oddPiTauShift_def (n : ℕ) (τ : ℂ) (i : Fin (2 * n)) :
    oddPiTauShift n τ i = oddPiShift n i * τ := rfl

/-- Defining finite-sum formula for `oddDiffWeight`. -/
theorem oddDiffWeight_def (n : ℕ) (s : Fin (2 * n) → ℤ) :
    oddDiffWeight n s =
      ∑ l : Fin n,
        (s ((Fin.castAdd n l).cast (two_mul n).symm) -
          s ((Fin.natAdd n l).cast (two_mul n).symm)) * (2 * (l : ℕ) + 1 : ℤ) := rfl

/-- On the first $n$ coordinates, `oddPiShift` evaluates to $\frac{(2l + 1)\pi}{4n}$. -/
@[simp, grind =] theorem oddPiShift_castAdd (n : ℕ) (l : Fin n) :
    oddPiShift n ((Fin.castAdd n l).cast (two_mul n).symm) =
      ((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi / (4 * n) := by
  simp [oddPiShift_def, l.isLt]

/-- On the last $n$ coordinates (`Fin.natAdd`), `oddPiShift` evaluates to
$-\frac{(2l + 1)\pi}{4n}$. -/
theorem oddPiShift_natAdd (n : ℕ) (l : Fin n) :
    oddPiShift n ((Fin.natAdd n l).cast (two_mul n).symm) =
      -(((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi / (4 * n)) := by
  simp [oddPiShift_def]

/-- On the last $n$ coordinates (`Fin.addNat`), `oddPiShift` evaluates to
$-\frac{(2l + 1)\pi}{4n}$. -/
@[simp, grind =] theorem oddPiShift_addNat (n : ℕ) (l : Fin n) :
    oddPiShift n ((l.addNat n).cast (two_mul n).symm) =
      -(((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi / (4 * n)) := by
  simp [oddPiShift_def]

/-- The coordinates of `oddPiShift n` sum to zero. -/
@[simp, grind =] theorem sum_oddPiShift (n : ℕ) : ∑ i : Fin (2 * n), oddPiShift n i = 0 := by
  rw [← (finCongr (two_mul n)).symm.sum_comp, Fin.sum_univ_add]
  simp only [finCongr_symm_apply, oddPiShift_castAdd, oddPiShift_natAdd, Finset.sum_neg_distrib,
    add_neg_cancel]

/-- The coordinates of `oddPiTauShift n τ` sum to zero. -/
@[simp, grind =] theorem sum_oddPiTauShift (n : ℕ) (τ : ℂ) :
    ∑ i : Fin (2 * n), oddPiTauShift n τ i = 0 := by
  simp_rw [oddPiTauShift_def, ← Finset.sum_mul, sum_oddPiShift, zero_mul]

/-- Pairing an integer vector $s : \mathrm{Fin}\,(2n) \to \mathbb{Z}$ against `oddPiShift n` yields
$\frac{\pi}{4n}\,\mathrm{oddDiffWeight}(n, s)$. -/
theorem sum_mul_oddPiShift (n : ℕ) (s : Fin (2 * n) → ℤ) :
    (∑ i : Fin (2 * n), (s i : ℂ) * oddPiShift n i) =
      (oddDiffWeight n s : ℂ) * Real.pi / (4 * n) := by
  rw [← (finCongr (two_mul n)).symm.sum_comp, Fin.sum_univ_add]
  simp only [finCongr_symm_apply, oddPiShift_castAdd, oddPiShift_natAdd]
  rw [← Finset.sum_add_distrib, oddDiffWeight_def]
  push_cast
  rw [Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma exists_nome_eq_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∃ τ : ℂ, 0 < τ.im ∧ nome τ = q := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let τ : ℂ := Complex.log q / (2 * Real.pi * Complex.I)
  refine ⟨τ, ?_, ?_⟩
  · have hτ_eq : τ = ((1 / (2 * Real.pi) : ℝ) : ℂ) * (-(Complex.log q * Complex.I)) := by
      simp only [τ]
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [hpi, Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    rw [hτ_eq, Complex.im_ofReal_mul, Complex.neg_im, Complex.mul_I_im, Complex.log_re]
    have hlog : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.mpr hq0) hq
    have hpos : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
    nlinarith
  · simp only [nome_def, τ]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (Complex.log q / (2 * Real.pi * Complex.I)) =
        Complex.log q := by field_simp [hpi, Complex.I_ne_zero]
    rw [harg, Complex.exp_log hq0]

private lemma tendsto_finset_prod_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {g : ι → ℂ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun M ↦ ∏ i ∈ s, f i M) Filter.atTop (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 2. First Infinite $q$-Pochhammer Power Formula: Expansion of $(q; q)_\infty^{2n}$ -/

private lemma poly_eq_prod_X_sub_C_of_injective_roots {F : Type*} [Field F] {N : ℕ}
    {P : Polynomial F} (hmonic : P.Monic) (hdeg : P.natDegree = N) {r : Fin N → F}
    (hinj : Function.Injective r) (hroots : ∀ k : Fin N, P.IsRoot (r k)) :
    P = ∏ k : Fin N, (Polynomial.X - Polynomial.C (r k)) := by
  have hdvd : ∀ s : Finset (Fin N), (∏ k ∈ s, (Polynomial.X - Polynomial.C (r k))) ∣ P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      obtain ⟨R, hR⟩ := ih
      have heval : P.eval (r a) = (∏ k ∈ s, (r a - r k)) * R.eval (r a) := by
        rw [hR, Polynomial.eval_mul, Polynomial.eval_prod]; simp
      have hprod_ne : (∏ k ∈ s, (r a - r k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr fun heq ↦ ha (hinj heq ▸ hk)
      have hR_root : R.IsRoot (r a) :=
        (mul_eq_zero.mp (heval ▸ hroots a)).resolve_left hprod_ne
      obtain ⟨S, hS⟩ := Polynomial.dvd_iff_isRoot.mpr hR_root
      exact ⟨S, by rw [Finset.prod_insert ha, hR, hS]; ring⟩
  obtain ⟨C, hC⟩ := hdvd Finset.univ
  set Q : Polynomial F := ∏ k : Fin N, (Polynomial.X - Polynomial.C (r k))
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (r k)
  have hQ_deg : Q.natDegree = N := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (r k)]
    simp
  have hC_ne : C ≠ 0 := fun h0 ↦ hmonic.ne_zero (by rw [hC, h0, mul_zero])
  have hC_monic : C.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hC
    rw [hmonic.leadingCoeff, Polynomial.leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hC_deg : C.natDegree = 0 := by
    have hmul_deg := Polynomial.natDegree_mul hQ_monic.ne_zero hC_ne
    rw [← hC, hdeg, hQ_deg] at hmul_deg; omega
  rw [hC, Polynomial.eq_one_of_monic_natDegree_zero hC_monic hC_deg, mul_one]

/-- Finite cyclotomic product identity: for any positive integer $n$ and $w \in \mathbb{C}$,
$\prod_{l=0}^{n-1} (1 + e^{(2l+1)\pi i / (2n)} w)(1 + e^{-(2l+1)\pi i / (2n)} w) = 1 + w^{2n}$. -/
theorem prod_one_add_exp_odd_pi_div_two_mul {n : ℕ} (hn : 0 < n) (w : ℂ) :
    (∏ l : Fin n,
        ((1 + Complex.exp (((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi * Complex.I / (2 * n)) * w) *
          (1 +
            Complex.exp (-(((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi * Complex.I / (2 * n))) * w))) =
      1 + w ^ (2 * n) := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let ζ : ℕ → ℂ := fun k ↦ Complex.exp (((2 * k + 1 : ℕ) : ℂ) * Real.pi * Complex.I / (2 * n))
  let r : Fin (2 * n) → ℂ := fun k ↦ -ζ k.1
  have hP_monic : ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + Polynomial.C 1).Monic :=
    Polynomial.monic_X_pow_add_C 1 (by omega)
  have hP_deg : ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + Polynomial.C 1).natDegree = 2 * n :=
    Polynomial.natDegree_X_pow_add_C
  have hr_inj : Function.Injective r := by
    intro j k hjk
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (neg_injective hjk)
    have hm' := congrArg (fun u : ℂ ↦ 2 * (n : ℂ) * u) hm
    field_simp [hnc] at hm'
    have hcast : ((2 * (j.1 : ℤ) + 1 : ℤ) : ℂ) =
        ((2 * (k.1 : ℤ) + 1 + 4 * (n : ℤ) * m : ℤ) : ℂ) := by
      push_cast at hm' ⊢
      linear_combination hm'
    have hint : 2 * (j.1 : ℤ) + 1 = 2 * (k.1 : ℤ) + 1 + 4 * (n : ℤ) * m :=
      Int.cast_injective hcast
    have hj : (j.1 : ℤ) < 2 * (n : ℤ) := by exact_mod_cast j.2
    have hk : (k.1 : ℤ) < 2 * (n : ℤ) := by exact_mod_cast k.2
    have hnpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
    rcases lt_trichotomy m 0 with hm0 | rfl | hm0
    · exfalso; nlinarith [show m ≤ -1 by omega]
    · exact Fin.ext (by omega)
    · exfalso; nlinarith [show 1 ≤ m by omega]
  have hr_roots : ∀ k : Fin (2 * n),
      ((Polynomial.X : Polynomial ℂ) ^ (2 * n) + Polynomial.C 1).IsRoot (r k) := by
    intro k
    rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    have hpow : (r k) ^ (2 * n) = -1 := by
      simp only [r, ζ]
      rw [neg_pow, Even.neg_one_pow ⟨n, two_mul n⟩, one_mul, ← Complex.exp_nat_mul]
      have harg : ((2 * n : ℕ) : ℂ) * (((2 * k.1 + 1 : ℕ) : ℂ) * Real.pi * Complex.I / (2 * n)) =
          (k.1 : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
        push_cast; field_simp [hnc]
      rw [harg, Complex.exp_add,
        show Complex.exp ((k.1 : ℂ) * (2 * Real.pi * Complex.I)) = 1 from
          Complex.exp_eq_one_iff.mpr ⟨k.1, by push_cast; rfl⟩,
        Complex.exp_pi_mul_I, one_mul]
    rw [hpow, neg_add_cancel]
  have hpoly := poly_eq_prod_X_sub_C_of_injective_roots hP_monic hP_deg hr_inj hr_roots
  have hfull : (∏ k : Fin (2 * n), (1 + ζ k.1 * w)) = 1 + w ^ (2 * n) := by
    by_cases hw : w = 0
    · subst hw; simp [zero_pow (by omega : 2 * n ≠ 0)]
    · have heval := congrArg (Polynomial.eval w⁻¹) hpoly
      rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_prod] at heval
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, r, sub_neg_eq_add]
        at heval
      calc (∏ k : Fin (2 * n), (1 + ζ k.1 * w))
          = ∏ k : Fin (2 * n), (w * (w⁻¹ + ζ k.1)) :=
            Finset.prod_congr rfl fun k _ ↦ by rw [mul_add, mul_inv_cancel₀ hw]; ring
        _ = w ^ (2 * n) * ∏ k : Fin (2 * n), (w⁻¹ + ζ k.1) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        _ = w ^ (2 * n) * ((w⁻¹) ^ (2 * n) + 1) := by rw [← heval]
        _ = 1 + w ^ (2 * n) := by
            rw [mul_add, mul_one, ← mul_pow, mul_inv_cancel₀ hw, one_pow, add_comm]
  rw [← hfull, ← (finCongr (two_mul n)).symm.prod_comp, Fin.prod_univ_add]
  simp only [finCongr_symm_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  rw [← Equiv.prod_comp Fin.revPerm (fun l : Fin n ↦ 1 + ζ (n + l.1) * w),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  simp only [Fin.revPerm_apply]
  congr 2
  have hrev : 2 * (n + (Fin.rev l).1) + 1 + (2 * l.1 + 1) = 4 * n := by
    have hl := l.2; rw [Fin.val_rev]; omega
  have hrev_c : ((2 * (n + (Fin.rev l).1) + 1 : ℕ) : ℂ) =
      4 * (n : ℂ) - ((2 * l.1 + 1 : ℕ) : ℂ) := by
    have h : ((2 * (n + (Fin.rev l).1) + 1 : ℕ) : ℂ) + ((2 * l.1 + 1 : ℕ) : ℂ) = 4 * (n : ℂ) := by
      exact_mod_cast hrev
    linear_combination h
  simp only [ζ]
  rw [hrev_c,
    show (4 * (n : ℂ) - ((2 * l.1 + 1 : ℕ) : ℂ)) * Real.pi * Complex.I / (2 * n) =
      2 * Real.pi * Complex.I + -(((2 * l.1 + 1 : ℕ) : ℂ) * Real.pi * Complex.I / (2 * n)) by
      field_simp [hnc]; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]

private lemma prod_qPochhammerInf_odd_pi_div_two_mul {n : ℕ} (hn : 0 < n) {q : ℂ} (hq : ‖q‖ < 1)
    (a : ℂ) :
    (∏ l : Fin n,
        (TauCeti.qPochhammerInf
            (-a * Complex.exp (((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi * Complex.I / (2 * n))) q *
          TauCeti.qPochhammerInf
            (-a * Complex.exp (-(((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi * Complex.I / (2 * n))))
            q)) =
      TauCeti.qPochhammerInf (-(a ^ (2 * n))) (q ^ (2 * n)) := by
  let ζ : Fin n → ℂ := fun l ↦
    Complex.exp (((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi * Complex.I / (2 * n))
  let ζ' : Fin n → ℂ := fun l ↦
    Complex.exp (-(((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi * Complex.I / (2 * n)))
  have hfin : ∀ M : ℕ,
      (∏ l : Fin n,
          (TauCeti.qPochhammer (-a * ζ l) q M * TauCeti.qPochhammer (-a * ζ' l) q M)) =
        TauCeti.qPochhammer (-(a ^ (2 * n))) (q ^ (2 * n)) M := fun M ↦ by
    simp_rw [TauCeti.qPochhammer_def, ← Finset.prod_mul_distrib]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    calc (∏ x : Fin n, (1 - -a * ζ x * q ^ k) * (1 - -a * ζ' x * q ^ k))
        = ∏ x : Fin n, ((1 + ζ x * (a * q ^ k)) * (1 + ζ' x * (a * q ^ k))) :=
          Finset.prod_congr rfl fun _ _ ↦ by ring
      _ = 1 + (a * q ^ k) ^ (2 * n) := prod_one_add_exp_odd_pi_div_two_mul hn (a * q ^ k)
      _ = 1 - -(a ^ (2 * n)) * (q ^ (2 * n)) ^ k := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k (2 * n)]; ring
  have hq2n : ‖q ^ (2 * n)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have ht1 := tendsto_finset_prod_atTop Finset.univ fun l _ ↦
    (TauCeti.tendsto_qPochhammer hq (-a * ζ l)).mul (TauCeti.tendsto_qPochhammer hq (-a * ζ' l))
  have ht2 := TauCeti.tendsto_qPochhammer hq2n (-(a ^ (2 * n)))
  exact tendsto_nhds_unique ht1 (ht2.congr fun M ↦ (hfin M).symm)

/-- Product identity for $\theta_3$ shifted by odd multiples of $\frac{\pi}{4n}$: for $n > 0$ and
$\mathrm{Im}\,\tau > 0$,
$\prod_{l=0}^{n-1} \theta_3(z + \frac{(2l+1)\pi}{4n} \mid \tau)\,
\theta_3(z - \frac{(2l+1)\pi}{4n} \mid \tau) =
\frac{(q; q)_\infty^{2n}}{(q^{2n}; q^{2n})_\infty}\,\theta_3(2nz \mid 2n\tau)$. -/
theorem prod_theta3_add_sub_odd_pi {n : ℕ} (hn : 0 < n) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (∏ l : Fin n,
        theta3 (z + ((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi / (4 * n)) τ *
          theta3 (z - ((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi / (4 * n)) τ) =
      (TauCeti.qPochhammerInf (nome τ) (nome τ) ^ (2 * n) /
          TauCeti.qPochhammerInf (nome τ ^ (2 * n)) (nome τ ^ (2 * n))) *
        theta3 (2 * n * z) (2 * n * τ) := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hq : ‖nome τ‖ < 1 := norm_nome_lt_one hτ
  have hq2n : ‖nome τ ^ (2 * n)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  have hτ2n : 0 < (2 * (n : ℂ) * τ).im := by
    rw [show 2 * (n : ℂ) * τ = ((2 * (n : ℝ) : ℝ) : ℂ) * τ by push_cast; ring,
      Complex.im_ofReal_mul]
    exact mul_pos (by positivity) hτ
  let u : ℂ := nomePow τ (1 / 2) * Complex.exp (2 * Complex.I * z)
  let v : ℂ := nomePow τ (1 / 2) * Complex.exp (-2 * Complex.I * z)
  let ζ : Fin n → ℂ := fun l ↦
    Complex.exp (((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi * Complex.I / (2 * n))
  let ζ' : Fin n → ℂ := fun l ↦
    Complex.exp (-(((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi * Complex.I / (2 * n)))
  have hterm : ∀ l : Fin n,
      theta3 (z + ((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi / (4 * n)) τ *
          theta3 (z - ((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi / (4 * n)) τ =
        TauCeti.qPochhammerInf (nome τ) (nome τ) ^ 2 *
          ((TauCeti.qPochhammerInf (-u * ζ l) (nome τ) *
              TauCeti.qPochhammerInf (-u * ζ' l) (nome τ)) *
            (TauCeti.qPochhammerInf (-v * ζ l) (nome τ) *
              TauCeti.qPochhammerInf (-v * ζ' l) (nome τ))) := fun l ↦ by
    rw [theta3_eq_qPochhammerInf hτ, theta3_eq_qPochhammerInf hτ]
    have hfac : ∀ a b : ℂ, -nomePow τ (1 / 2) * Complex.exp (a + b) =
        (-nomePow τ (1 / 2) * Complex.exp a) * Complex.exp b := fun a b ↦ by
      rw [Complex.exp_add]; ring
    rw [show 2 * Complex.I * (z + ((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi / (4 * n)) =
          2 * Complex.I * z + ((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi * Complex.I / (2 * n) by
          field_simp [hnc]; ring,
        show -2 * Complex.I * (z + ((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi / (4 * n)) =
          -2 * Complex.I * z + -(((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi * Complex.I / (2 * n)) by
          field_simp [hnc]; ring,
        show 2 * Complex.I * (z - ((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi / (4 * n)) =
          2 * Complex.I * z + -(((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi * Complex.I / (2 * n)) by
          field_simp [hnc]; ring,
        show -2 * Complex.I * (z - ((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi / (4 * n)) =
          -2 * Complex.I * z + ((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi * Complex.I / (2 * n) by
          field_simp [hnc]; ring,
        hfac, hfac, hfac, hfac]
    simp only [u, v, ζ, ζ', neg_mul]; ring
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    ← pow_mul, prod_qPochhammerInf_odd_pi_div_two_mul hn hq u,
    prod_qPochhammerInf_odd_pi_div_two_mul hn hq v, theta3_eq_qPochhammerInf hτ2n (2 * n * z)]
  have hnome2n : nome (2 * (n : ℂ) * τ) = nome τ ^ (2 * n) := by
    rw [← nomePow_one (2 * (n : ℂ) * τ), nomePow_mul_left, mul_one,
      show 2 * (n : ℂ) = ((2 * n : ℕ) : ℂ) by push_cast; ring, nomePow_natCast]
  have hpow2n : ∀ c : ℂ, -((nomePow τ (1 / 2) * Complex.exp (c * z)) ^ (2 * n)) =
      -nomePow (2 * (n : ℂ) * τ) (1 / 2) * Complex.exp (c * (2 * (n : ℂ) * z)) := fun c ↦ by
    simp only [nomePow_def]
    rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
      neg_mul (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
    congr 2; push_cast; ring
  have hne : TauCeti.qPochhammerInf (nome τ ^ (2 * n)) (nome τ ^ (2 * n)) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2n hq2n
  rw [hnome2n, show -(u ^ (2 * n)) = _ from hpow2n (2 * Complex.I),
    show -(v ^ (2 * n)) = _ from hpow2n (-2 * Complex.I)]
  field_simp [hne]

private lemma sum_range_mul_blocks (B A : ℕ) (f : ℕ → ℂ) :
    (∑ k ∈ Finset.range (B * A), f k) =
      ∑ b ∈ Finset.range B, ∑ a ∈ Finset.range A, f (b * A + a) := by
  induction B with
  | zero => simp
  | succ B ih => rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

/-- Closed-form evaluation of $H_{2m, 2n}$ at `oddPiShift n`: for $m, n > 0$ and
$\mathrm{Im}\,\tau > 0$,
$H_{2m, 2n}(\frac{\pi}{4n}, \dots, -\frac{(2n-1)\pi}{4n} \mid \tau) =
\frac{4mn\,(q; q)_\infty^{2n}}{(q^{2n}; q^{2n})_\infty}$. -/
theorem altCircularCoeff_two_mul_oddPiShift {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {τ : ℂ} (hτ : 0 < τ.im) :
    altCircularCoeff (2 * m) (2 * n) (oddPiShift n) τ =
      4 * (m : ℂ) * n * TauCeti.qPochhammerInf (nome τ) (nome τ) ^ (2 * n) /
        TauCeti.qPochhammerInf (nome τ ^ (2 * n)) (nome τ ^ (2 * n)) := by
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hτ2n : 0 < (2 * (n : ℂ) * τ).im := by
    rw [show 2 * (n : ℂ) * τ = ((2 * (n : ℝ) : ℝ) : ℂ) * τ by push_cast; ring,
      Complex.im_ofReal_mul]
    exact mul_pos (by positivity) hτ
  have hτ8 : 0 < (8 * (m : ℂ) ^ 2 * n * τ).im := by
    rw [show 8 * (m : ℂ) ^ 2 * n * τ = ((8 * (m : ℝ) ^ 2 * (n : ℝ) : ℝ) : ℂ) * τ by
      push_cast; ring, Complex.im_ofReal_mul]
    exact mul_pos (by positivity) hτ
  have hcirc := theta3_alt_circular_sum_two_mul_right (Nat.mul_pos two_pos hm) hn
    (sum_oddPiShift n) hτ 0
  have hprod_k : ∀ k : ℕ,
      (-1 : ℂ) ^ k *
        (∏ j : Fin (2 * n),
          theta3 (0 + oddPiShift n j + k * Real.pi / (2 * ((2 * m : ℕ) : ℂ) * n)) τ) =
        (TauCeti.qPochhammerInf (nome τ) (nome τ) ^ (2 * n) /
            TauCeti.qPochhammerInf (nome τ ^ (2 * n)) (nome τ ^ (2 * n))) *
          ((-1 : ℂ) ^ k * theta3 (0 + k * Real.pi / (2 * m)) (2 * n * τ)) := fun k ↦ by
    have hp : (∏ j : Fin (2 * n),
          theta3 (0 + oddPiShift n j + k * Real.pi / (2 * ((2 * m : ℕ) : ℂ) * n)) τ) =
        (TauCeti.qPochhammerInf (nome τ) (nome τ) ^ (2 * n) /
            TauCeti.qPochhammerInf (nome τ ^ (2 * n)) (nome τ ^ (2 * n))) *
          theta3 (0 + k * Real.pi / (2 * m)) (2 * n * τ) := by
      rw [← (finCongr (two_mul n)).symm.prod_comp, Fin.prod_univ_add]
      simp only [finCongr_symm_apply, oddPiShift_castAdd, oddPiShift_natAdd, zero_add]
      rw [← Finset.prod_mul_distrib]
      refine (Finset.prod_congr rfl fun x _ ↦ ?_).trans
        ((prod_theta3_add_sub_odd_pi hn hτ ((k : ℂ) * Real.pi / (4 * m * n))).trans ?_)
      · congr 1 <;> congr 1 <;> push_cast <;> ring
      · congr 2; field_simp [hmc, hnc]; ring
    rw [hp]; ring
  simp_rw [hprod_k, ← Finset.mul_sum] at hcirc
  rw [show 2 * (2 * m) * n = (2 * n) * (2 * m) by ring, sum_range_mul_blocks] at hcirc
  have hblock : ∀ b : ℕ,
      (∑ a ∈ Finset.range (2 * m),
          (-1 : ℂ) ^ (b * (2 * m) + a) *
            theta3 (0 + ((b * (2 * m) + a : ℕ) : ℂ) * Real.pi / (2 * m)) (2 * n * τ)) =
        ∑ a ∈ Finset.range (2 * m),
          (-1 : ℂ) ^ a * theta3 (0 + (a : ℂ) * Real.pi / (2 * m)) (2 * n * τ) := fun b ↦ by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsign : (-1 : ℂ) ^ (b * (2 * m) + a) = (-1 : ℂ) ^ a := by
      rw [pow_add, mul_comm b (2 * m), pow_mul, Even.neg_one_pow ⟨m, two_mul m⟩, one_pow, one_mul]
    have harg : (0 : ℂ) + ((b * (2 * m) + a : ℕ) : ℂ) * Real.pi / (2 * m) =
        (0 + (a : ℂ) * Real.pi / (2 * m)) + ((b : ℤ) : ℂ) * Real.pi := by
      push_cast; field_simp [hmc]; ring
    rw [hsign, harg, theta3_add_int_mul_pi]
  simp_rw [hblock, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    theta3_alt_circular_sum_single hm hτ2n 0] at hcirc
  simp only [mul_zero] at hcirc
  rw [show 2 * ((2 * m : ℕ) : ℂ) ^ 2 * (n : ℂ) * τ = 8 * (m : ℂ) ^ 2 * n * τ by push_cast; ring,
    show 4 * (m : ℂ) ^ 2 * (2 * (n : ℂ) * τ) = 8 * (m : ℂ) ^ 2 * n * τ by ring] at hcirc
  have hcancel :
      (TauCeti.qPochhammerInf (nome τ) (nome τ) ^ (2 * n) /
          TauCeti.qPochhammerInf (nome τ ^ (2 * n)) (nome τ ^ (2 * n)) *
          (((2 * n : ℕ) : ℂ) * (2 * (m : ℂ)))) *
        theta2 0 (8 * (m : ℂ) ^ 2 * n * τ) =
      altCircularCoeff (2 * m) (2 * n) (oddPiShift n) τ *
        theta2 0 (8 * (m : ℂ) ^ 2 * n * τ) := by linear_combination hcirc
  rw [(mul_right_cancel₀ (theta2_zero_ne_zero hτ8) hcancel).symm]
  push_cast; ring

/-- General-$m$ hyperplane-series expansion of $(q; q)_\infty^{2n}$ on the upper half-plane:
for all positive integers $m, n$ and $\mathrm{Im}\,\tau > 0$,
$(q; q)_\infty^{2n} = q^{-m^2 n} (q^{2n}; q^{2n})_\infty
\sum_{s_1 + \dots + s_{2n} = 2mn} q^{(s_1^2 + \dots + s_{2n}^2)/2}
e^{\frac{\pi i}{2n}\sum_{l=1}^n (s_l - s_{n+l})(2l-1)}$. -/
theorem qPochhammerInf_nome_pow_two_mul_first_general {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {τ : ℂ} (hτ : 0 < τ.im) :
    TauCeti.qPochhammerInf (nome τ) (nome τ) ^ (2 * n) =
      nome τ ^ (-(m ^ 2 * n : ℤ)) *
        TauCeti.qPochhammerInf (nome τ ^ (2 * n)) (nome τ ^ (2 * n)) *
        ∑' s : {s : Fin (2 * n) → ℤ // ∑ i, s i = (2 * m * n : ℤ)},
          nomePow τ ((∑ i, (s.1 i : ℂ) ^ 2) / 2) *
            Complex.exp (Real.pi * Complex.I / (2 * n) * (oddDiffWeight n s.1 : ℂ)) := by
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hq : ‖nome τ‖ < 1 := norm_nome_lt_one hτ
  have hq2n : ‖nome τ ^ (2 * n)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  have hne2n : TauCeti.qPochhammerInf (nome τ ^ (2 * n)) (nome τ ^ (2 * n)) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2n hq2n
  have heval := altCircularCoeff_two_mul_oddPiShift hm hn hτ
  rw [altCircularCoeff_def] at heval
  have hhalf : ((2 * m * (2 * n) : ℕ) : ℤ) / 2 = (2 * m * n : ℤ) := by
    have h2 : ((2 * m * (2 * n) : ℕ) : ℤ) = 2 * (2 * (m : ℤ) * (n : ℤ)) := by push_cast; ring
    rw [h2, Int.mul_ediv_cancel_left _ (by decide)]
  let e : {s : Fin (2 * n) → ℤ // ∑ j, s j = ((2 * m * (2 * n) : ℕ) : ℤ) / 2} ≃
      {s : Fin (2 * n) → ℤ // ∑ i, s i = (2 * m * n : ℤ)} :=
    Equiv.subtypeEquivRight fun s ↦ by rw [hhalf]
  rw [← e.symm.tsum_eq] at heval
  have hpre : ((2 * m : ℕ) * (2 * n : ℕ) : ℂ) *
      nomePow τ (-(((2 * m : ℕ) : ℂ) ^ 2 * (2 * n : ℕ) / 8)) =
      4 * (m : ℂ) * n * nome τ ^ (-(m ^ 2 * n : ℤ)) := by
    rw [← nomePow_intCast]; push_cast; congr 1 <;> [ring; (congr 1; ring)]
  have htsum_eq :
      (∑' s : {s : Fin (2 * n) → ℤ // ∑ i, s i = (2 * m * n : ℤ)},
          nomePow τ ((∑ j, ((e.symm s).1 j : ℂ) ^ 2) / 2) *
            Complex.exp (2 * Complex.I * ∑ j, ((e.symm s).1 j : ℂ) * oddPiShift n j)) =
        ∑' s : {s : Fin (2 * n) → ℤ // ∑ i, s i = (2 * m * n : ℤ)},
          nomePow τ ((∑ i, (s.1 i : ℂ) ^ 2) / 2) *
            Complex.exp (Real.pi * Complex.I / (2 * n) * (oddDiffWeight n s.1 : ℂ)) := by
    refine tsum_congr fun s ↦ ?_
    change nomePow τ ((∑ i, (s.1 i : ℂ) ^ 2) / 2) *
      Complex.exp (2 * Complex.I * ∑ i, (s.1 i : ℂ) * oddPiShift n i) = _
    rw [sum_mul_oddPiShift]; congr 2; field_simp [hnc]; ring
  rw [hpre, htsum_eq, eq_div_iff hne2n] at heval
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hmc) hnc) ?_
  linear_combination -heval

/-- Hyperplane-series expansion of $(q; q)_\infty^{2n}$ on the upper half-plane:
for any positive integer $n$ and $\mathrm{Im}\,\tau > 0$,
$(q; q)_\infty^{2n} = q^{-n} (q^{2n}; q^{2n})_\infty
\sum_{s_1 + \dots + s_{2n} = 2n} q^{(s_1^2 + \dots + s_{2n}^2)/2}
e^{\frac{\pi i}{2n}\sum_{l=1}^n (s_l - s_{n+l})(2l-1)}$. -/
theorem qPochhammerInf_nome_pow_two_mul_first {n : ℕ} (hn : 0 < n) {τ : ℂ} (hτ : 0 < τ.im) :
    TauCeti.qPochhammerInf (nome τ) (nome τ) ^ (2 * n) =
      (nome τ) ^ (-(n : ℤ)) *
        TauCeti.qPochhammerInf (nome τ ^ (2 * n)) (nome τ ^ (2 * n)) *
        ∑' s : {s : Fin (2 * n) → ℤ // ∑ i, s i = (2 * n : ℤ)},
          nomePow τ ((∑ i, (s.1 i : ℂ) ^ 2) / 2) *
            Complex.exp (Real.pi * Complex.I / (2 * n) * (oddDiffWeight n s.1 : ℂ)) := by
  have h := qPochhammerInf_nome_pow_two_mul_first_general one_pos hn hτ
  let e : {s : Fin (2 * n) → ℤ // ∑ i, s i = (2 * (1 : ℕ) * n : ℤ)} ≃
      {s : Fin (2 * n) → ℤ // ∑ i, s i = (2 * n : ℤ)} :=
    Equiv.subtypeEquivRight fun s ↦ by simp
  rw [← e.symm.tsum_eq] at h
  simpa [e] using h

private lemma two_dvd_sum_sq_of_even_sum {k : ℕ} (s : Fin k → ℤ) (h : Even (∑ i, s i)) :
    (2 : ℤ) ∣ ∑ i, s i ^ 2 := by
  have hsum_dvd : (2 : ℤ) ∣ ∑ i : Fin k, (s i ^ 2 - s i) := Finset.dvd_sum fun i _ ↦ by
    rw [show s i ^ 2 - s i = s i * (s i - 1) by ring]
    exact (Int.even_mul_pred_self (s i)).two_dvd
  have hadd := dvd_add hsum_dvd h.two_dvd
  rwa [Finset.sum_sub_distrib, sub_add_cancel] at hadd

/-- Unit-disk hyperplane-series expansion of $(q; q)_\infty^{2n}$ in pure integer powers of $q$:
for any $q \in \mathbb{C}$ with $0 < \lVert q \rVert < 1$ and any positive integer $n$,
$(q; q)_\infty^{2n} = q^{-n} (q^{2n}; q^{2n})_\infty
\sum_{s_1 + \dots + s_{2n} = 2n} q^{(s_1^2 + \dots + s_{2n}^2)/2}
e^{\frac{\pi i}{2n}\sum_{l=1}^n (s_l - s_{n+l})(2l-1)}$. -/
theorem qPochhammerInf_pow_two_mul_first {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) {n : ℕ}
    (hn : 0 < n) :
    TauCeti.qPochhammerInf q q ^ (2 * n) =
      q ^ (-(n : ℤ)) * TauCeti.qPochhammerInf (q ^ (2 * n)) (q ^ (2 * n)) *
        ∑' s : {s : Fin (2 * n) → ℤ // ∑ i, s i = (2 * n : ℤ)},
          q ^ ((∑ i, s.1 i ^ 2) / 2) *
            Complex.exp (Real.pi * Complex.I / (2 * n) * (oddDiffWeight n s.1 : ℂ)) := by
  obtain ⟨τ, hτ, rfl⟩ := exists_nome_eq_of_norm_lt_one hq hq0
  rw [qPochhammerInf_nome_pow_two_mul_first hn hτ]
  congr 1; refine tsum_congr fun s ↦ ?_; congr 1
  have hdvd : (2 : ℤ) ∣ ∑ i, s.1 i ^ 2 :=
    two_dvd_sum_sq_of_even_sum s.1 (s.2.symm ▸ ⟨(n : ℤ), two_mul (n : ℤ)⟩)
  have hcast : (((∑ i, s.1 i ^ 2) / 2 : ℤ) : ℂ) = (∑ i, (s.1 i : ℂ) ^ 2) / 2 := by
    have h2 : (2 : ℂ) * (((∑ i, s.1 i ^ 2) / 2 : ℤ) : ℂ) = ∑ i, (s.1 i : ℂ) ^ 2 := by
      exact_mod_cast Int.mul_ediv_cancel' hdvd
    rw [eq_div_iff two_ne_zero]; linear_combination h2
  rw [← hcast, nomePow_intCast]

/-! ### 3. Second Infinite $q$-Pochhammer Power Formula and Source-Erratum Counterexample -/

/-- Base-splitting infinite product identity: for any $N > 0$, $\lVert p \rVert < 1$, and
$a \in \mathbb{C}$, $\prod_{r=0}^{N-1} (a p^r; p^N)_\infty = (a; p)_\infty$. -/
theorem prod_qPochhammerInf_pow_range {N : ℕ} (hN : 0 < N) {p : ℂ} (hp : ‖p‖ < 1) (a : ℂ) :
    (∏ r ∈ Finset.range N, TauCeti.qPochhammerInf (a * p ^ r) (p ^ N)) =
      TauCeti.qPochhammerInf a p := by
  have hfin : ∀ M : ℕ,
      (∏ r ∈ Finset.range N, TauCeti.qPochhammer (a * p ^ r) (p ^ N) M) =
        TauCeti.qPochhammer a p (N * M) := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      simp_rw [TauCeti.qPochhammer_succ]
      rw [Finset.prod_mul_distrib, ih, Nat.mul_succ, TauCeti.qPochhammer_add,
        TauCeti.qPochhammer_def]
      congr 1; refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [← pow_mul, mul_assoc a, ← pow_add, add_comm r (N * M), pow_add, mul_assoc]
  have hpN : ‖p ^ N‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg p) hp hN.ne'
  have ht1 := tendsto_finset_prod_atTop (Finset.range N) fun r _ ↦
    TauCeti.tendsto_qPochhammer hpN (a * p ^ r)
  have hmul_top : Filter.Tendsto (fun M : ℕ ↦ N * M) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun M ↦ Nat.le_mul_of_pos_left M hN) Filter.tendsto_id
  have ht2 := (TauCeti.tendsto_qPochhammer hp a).comp hmul_top
  exact tendsto_nhds_unique ht1 (ht2.congr fun M ↦ (hfin M).symm)

/-- Product identity for $\theta_3$ shifted by odd multiples of $\frac{\pi\tau}{4n}$: for $n > 0$
and $\mathrm{Im}\,\tau > 0$,
$\prod_{l=0}^{n-1} \theta_3(x + \frac{(2l+1)\pi\tau}{4n} \mid \tau)\,
\theta_3(x - \frac{(2l+1)\pi\tau}{4n} \mid \tau) =
\frac{(q; q)_\infty^{2n}}{(q^{1/(2n)}; q^{1/(2n)})_\infty}\,\theta_3(x \mid \frac{\tau}{2n})$. -/
theorem prod_theta3_add_sub_odd_pi_mul_tau {n : ℕ} (hn : 0 < n) {τ : ℂ} (hτ : 0 < τ.im)
    (x : ℂ) :
    (∏ l : Fin n,
        theta3 (x + ((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi * τ / (4 * n)) τ *
          theta3 (x - ((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi * τ / (4 * n)) τ) =
      (TauCeti.qPochhammerInf (nome τ) (nome τ) ^ (2 * n) /
          TauCeti.qPochhammerInf (nomePow τ (1 / (2 * (n : ℂ))))
            (nomePow τ (1 / (2 * (n : ℂ))))) *
        theta3 x (τ / (2 * n)) := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let p : ℂ := nomePow τ (1 / (2 * (n : ℂ)))
  have hp : ‖p‖ < 1 := by
    have hr : 1 / (2 * (n : ℂ)) = ((1 / (2 * (n : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
    simpa only [p, hr] using norm_nomePow_lt_one hτ (by positivity : (0 : ℝ) < 1 / (2 * (n : ℝ)))
  have hτ_div : 0 < (τ / (2 * n)).im := by
    rw [show (2 * (n : ℂ)) = ((2 * (n : ℝ) : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
    exact div_pos hτ (by positivity)
  have hp_pow : ∀ k : ℕ, p ^ k = nomePow τ ((k : ℂ) / (2 * (n : ℂ))) := fun k ↦ by
    simp only [p, nomePow_def, ← Complex.exp_nat_mul]; congr 1; ring
  have hp2n : p ^ (2 * n) = nome τ := by
    rw [hp_pow, show ((2 * n : ℕ) : ℂ) / (2 * (n : ℂ)) = 1 by push_cast; field_simp [hnc],
      nomePow_one]
  have hexp_shift : ∀ (s e : ℂ) (k : ℕ),
      1 / 2 + s / (4 * (n : ℂ)) = 1 / (4 * (n : ℂ)) + (k : ℂ) / (2 * (n : ℂ)) →
      -nomePow τ (1 / 2) * Complex.exp (e + 2 * Complex.I * (s * Real.pi * τ / (4 * n))) =
        (-nomePow (τ / (2 * n)) (1 / 2) * Complex.exp e) * p ^ k := by
    intro s e k hse
    simp only [hp_pow, nomePow_def]
    have hexp_eq :
        Complex.exp (2 * Real.pi * Complex.I * (1 / 2) * τ +
            (e + 2 * Complex.I * (s * Real.pi * τ / (4 * n)))) =
          Complex.exp (2 * Real.pi * Complex.I * (1 / 2) * (τ / (2 * n)) + e +
            2 * Real.pi * Complex.I * ((k : ℂ) / (2 * n)) * τ) := by
      congr 1
      have hs_eq : s = 2 * (k : ℂ) + 1 - 2 * (n : ℂ) := by
        have h4n := congrArg (fun w : ℂ ↦ 4 * (n : ℂ) * w) hse
        field_simp [hnc] at h4n
        linear_combination h4n / 2
      rw [hs_eq]; field_simp [hnc]; ring
    calc -Complex.exp (2 * Real.pi * Complex.I * (1 / 2) * τ) *
            Complex.exp (e + 2 * Complex.I * (s * Real.pi * τ / (4 * n)))
        = -Complex.exp (2 * Real.pi * Complex.I * (1 / 2) * τ +
            (e + 2 * Complex.I * (s * Real.pi * τ / (4 * n)))) := by
          rw [neg_mul, ← Complex.exp_add]
      _ = -Complex.exp (2 * Real.pi * Complex.I * (1 / 2) * (τ / (2 * n)) + e +
            2 * Real.pi * Complex.I * ((k : ℂ) / (2 * n)) * τ) := by rw [hexp_eq]
      _ = (-Complex.exp (2 * Real.pi * Complex.I * (1 / 2) * (τ / (2 * n))) * Complex.exp e) *
            Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (2 * n)) * τ) := by
          rw [Complex.exp_add, Complex.exp_add]; ring
  let u₀ : ℂ := -nomePow (τ / (2 * n)) (1 / 2) * Complex.exp (2 * Complex.I * x)
  let v₀ : ℂ := -nomePow (τ / (2 * n)) (1 / 2) * Complex.exp (-2 * Complex.I * x)
  have hterm : ∀ l : Fin n,
      theta3 (x + ((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi * τ / (4 * n)) τ *
          theta3 (x - ((2 * (l : ℕ) + 1 : ℕ) : ℂ) * Real.pi * τ / (4 * n)) τ =
        TauCeti.qPochhammerInf (nome τ) (nome τ) ^ 2 *
          ((TauCeti.qPochhammerInf (u₀ * p ^ (Fin.rev l).1) (p ^ (2 * n)) *
              TauCeti.qPochhammerInf (u₀ * p ^ (n + l.1)) (p ^ (2 * n))) *
            (TauCeti.qPochhammerInf (v₀ * p ^ (Fin.rev l).1) (p ^ (2 * n)) *
              TauCeti.qPochhammerInf (v₀ * p ^ (n + l.1)) (p ^ (2 * n)))) := fun l ↦ by
    rw [theta3_eq_qPochhammerInf hτ, theta3_eq_qPochhammerInf hτ, hp2n]
    have hrev_c : 1 / 2 + -((2 * l.1 + 1 : ℕ) : ℂ) / (4 * (n : ℂ)) =
        1 / (4 * (n : ℂ)) + ((Fin.rev l).1 : ℂ) / (2 * (n : ℂ)) := by
      have h : (2 : ℂ) * ((Fin.rev l).1 : ℂ) + ((2 * l.1 + 1 : ℕ) : ℂ) + 1 = 2 * (n : ℂ) := by
        exact_mod_cast (show 2 * (Fin.rev l).1 + (2 * l.1 + 1) + 1 = 2 * n by
          have hl := l.2; rw [Fin.val_rev]; omega)
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hnc)
      calc (4 : ℂ) * n * (1 / 2 + -((2 * l.1 + 1 : ℕ) : ℂ) / (4 * n))
          = 2 * (n : ℂ) - ((2 * l.1 + 1 : ℕ) : ℂ) := by field_simp [hnc]; ring
        _ = 1 + 2 * ((Fin.rev l).1 : ℂ) := by linear_combination -h
        _ = (4 : ℂ) * n * (1 / (4 * n) + ((Fin.rev l).1 : ℂ) / (2 * n)) := by
          field_simp [hnc]; ring
    have hadd_c : 1 / 2 + ((2 * l.1 + 1 : ℕ) : ℂ) / (4 * (n : ℂ)) =
        1 / (4 * (n : ℂ)) + ((n + l.1 : ℕ) : ℂ) / (2 * (n : ℂ)) := by
      push_cast; field_simp [hnc]; ring
    rw [show 2 * Complex.I * (x + ((2 * l.1 + 1 : ℕ) : ℂ) * Real.pi * τ / (4 * n)) =
          2 * Complex.I * x + 2 * Complex.I * (((2 * l.1 + 1 : ℕ) : ℂ) * Real.pi * τ / (4 * n)) by
          ring,
        show -2 * Complex.I * (x + ((2 * l.1 + 1 : ℕ) : ℂ) * Real.pi * τ / (4 * n)) =
          -2 * Complex.I * x + 2 * Complex.I * (-((2 * l.1 + 1 : ℕ) : ℂ) * Real.pi * τ / (4 * n))
          by ring,
        show 2 * Complex.I * (x - ((2 * l.1 + 1 : ℕ) : ℂ) * Real.pi * τ / (4 * n)) =
          2 * Complex.I * x + 2 * Complex.I * (-((2 * l.1 + 1 : ℕ) : ℂ) * Real.pi * τ / (4 * n)) by
          ring,
        show -2 * Complex.I * (x - ((2 * l.1 + 1 : ℕ) : ℂ) * Real.pi * τ / (4 * n)) =
          -2 * Complex.I * x + 2 * Complex.I * (((2 * l.1 + 1 : ℕ) : ℂ) * Real.pi * τ / (4 * n)) by
          ring,
        hexp_shift _ _ _ hadd_c, hexp_shift _ _ _ hrev_c, hexp_shift _ _ _ hrev_c,
        hexp_shift _ _ _ hadd_c]
    simp only [u₀, v₀]; ring
  have hcombine : ∀ w : ℂ,
      (∏ l : Fin n,
          (TauCeti.qPochhammerInf (w * p ^ (Fin.rev l).1) (p ^ (2 * n)) *
            TauCeti.qPochhammerInf (w * p ^ (n + l.1)) (p ^ (2 * n)))) =
        TauCeti.qPochhammerInf w p := fun w ↦ by
    rw [Finset.prod_mul_distrib,
      show (∏ l : Fin n, TauCeti.qPochhammerInf (w * p ^ (Fin.rev l).1) (p ^ (2 * n))) =
        ∏ l : Fin n, TauCeti.qPochhammerInf (w * p ^ l.1) (p ^ (2 * n)) from
        Equiv.prod_comp Fin.revPerm
          (fun l : Fin n ↦ TauCeti.qPochhammerInf (w * p ^ l.1) (p ^ (2 * n))),
      Fin.prod_univ_eq_prod_range (fun r ↦ TauCeti.qPochhammerInf (w * p ^ r) (p ^ (2 * n))) n,
      Fin.prod_univ_eq_prod_range
        (fun r ↦ TauCeti.qPochhammerInf (w * p ^ (n + r)) (p ^ (2 * n))) n,
      ← Finset.prod_range_add, ← two_mul n]
    exact prod_qPochhammerInf_pow_range (Nat.mul_pos two_pos hn) hp w
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    ← pow_mul, hcombine u₀, hcombine v₀, theta3_eq_qPochhammerInf hτ_div x]
  have hnome_div : nome (τ / (2 * n)) = p := by
    simp only [nome_def, p, nomePow_def]; congr 1; field_simp [hnc]
  have hp_ne : TauCeti.qPochhammerInf p p ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hp hp
  rw [hnome_div]
  change TauCeti.qPochhammerInf (nome τ) (nome τ) ^ (2 * n) *
      (TauCeti.qPochhammerInf u₀ p * TauCeti.qPochhammerInf v₀ p) =
    TauCeti.qPochhammerInf (nome τ) (nome τ) ^ (2 * n) / TauCeti.qPochhammerInf p p *
      (TauCeti.qPochhammerInf p p * TauCeti.qPochhammerInf u₀ p * TauCeti.qPochhammerInf v₀ p)
  field_simp [hp_ne]

/-- Closed-form evaluation of $H_{m, 2n}$ at `oddPiTauShift n τ`: for $m, n > 0$ and
$\mathrm{Im}\,\tau > 0$,
$H_{m, 2n}(\frac{\pi\tau}{4n}, \dots, -\frac{(2n-1)\pi\tau}{4n} \mid \tau) =
\frac{2mn\,(q; q)_\infty^{2n}}{(q^{1/(2n)}; q^{1/(2n)})_\infty}$. -/
theorem altCircularCoeff_oddPiTauShift {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {τ : ℂ} (hτ : 0 < τ.im) :
    altCircularCoeff m (2 * n) (oddPiTauShift n τ) τ =
      2 * (m : ℂ) * n * TauCeti.qPochhammerInf (nome τ) (nome τ) ^ (2 * n) /
        TauCeti.qPochhammerInf (nomePow τ (1 / (2 * (n : ℂ))))
          (nomePow τ (1 / (2 * (n : ℂ)))) := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hτ_div : 0 < (τ / (2 * n)).im := by
    rw [show (2 * (n : ℂ)) = ((2 * (n : ℝ) : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
    exact div_pos hτ (by positivity)
  have hτ2 : 0 < (2 * (m : ℂ) ^ 2 * n * τ).im := by
    rw [show 2 * (m : ℂ) ^ 2 * n * τ = ((2 * (m : ℝ) ^ 2 * (n : ℝ) : ℝ) : ℂ) * τ by
      push_cast; ring, Complex.im_ofReal_mul]
    exact mul_pos (by positivity) hτ
  have hcirc := theta3_alt_circular_sum_two_mul_right hm hn (sum_oddPiTauShift n τ) hτ 0
  have hprod_k : ∀ k : ℕ,
      (-1 : ℂ) ^ k *
        (∏ j : Fin (2 * n), theta3 (0 + oddPiTauShift n τ j + k * Real.pi / (2 * m * n)) τ) =
        (TauCeti.qPochhammerInf (nome τ) (nome τ) ^ (2 * n) /
            TauCeti.qPochhammerInf (nomePow τ (1 / (2 * (n : ℂ))))
              (nomePow τ (1 / (2 * (n : ℂ))))) *
          ((-1 : ℂ) ^ k * theta3 (0 + k * Real.pi / (2 * (m * n : ℕ))) (τ / (2 * n))) := fun k ↦ by
    have hp : (∏ j : Fin (2 * n),
          theta3 (0 + oddPiTauShift n τ j + k * Real.pi / (2 * m * n)) τ) =
        (TauCeti.qPochhammerInf (nome τ) (nome τ) ^ (2 * n) /
            TauCeti.qPochhammerInf (nomePow τ (1 / (2 * (n : ℂ))))
              (nomePow τ (1 / (2 * (n : ℂ))))) *
          theta3 (0 + k * Real.pi / (2 * (m * n : ℕ))) (τ / (2 * n)) := by
      rw [← (finCongr (two_mul n)).symm.prod_comp, Fin.prod_univ_add]
      simp only [finCongr_symm_apply, oddPiTauShift_def, oddPiShift_castAdd, oddPiShift_natAdd,
        zero_add]
      rw [← Finset.prod_mul_distrib]
      refine (Finset.prod_congr rfl fun x _ ↦ ?_).trans
        ((prod_theta3_add_sub_odd_pi_mul_tau hn hτ ((k : ℂ) * Real.pi / (2 * m * n))).trans ?_)
      · congr 1 <;> congr 1 <;> ring
      · congr 2; push_cast; ring
    rw [hp]; ring
  simp_rw [hprod_k, ← Finset.mul_sum] at hcirc
  rw [show 2 * m * n = 2 * (m * n) by ring,
    theta3_alt_circular_sum_single (Nat.mul_pos hm hn) hτ_div 0] at hcirc
  simp only [mul_zero] at hcirc
  rw [show 4 * ((m * n : ℕ) : ℂ) ^ 2 * (τ / (2 * n)) = 2 * (m : ℂ) ^ 2 * n * τ by
      push_cast; field_simp [hnc]; ring] at hcirc
  have hcancel :
      (TauCeti.qPochhammerInf (nome τ) (nome τ) ^ (2 * n) /
          TauCeti.qPochhammerInf (nomePow τ (1 / (2 * (n : ℂ))))
            (nomePow τ (1 / (2 * (n : ℂ)))) *
          (2 * ((m * n : ℕ) : ℂ))) *
        theta2 0 (2 * (m : ℂ) ^ 2 * n * τ) =
      altCircularCoeff m (2 * n) (oddPiTauShift n τ) τ *
        theta2 0 (2 * (m : ℂ) ^ 2 * n * τ) := by linear_combination hcirc
  rw [(mul_right_cancel₀ (theta2_zero_ne_zero hτ2) hcancel).symm]
  push_cast; ring

/-- General-$m$ hyperplane-series expansion of $(q^{2n}; q^{2n})_\infty^{2n}$ on the upper
half-plane: for all positive integers $m, n$ and $\mathrm{Im}\,\tau > 0$,
$(q^{2n}; q^{2n})_\infty^{2n} = q^{-m^2 n^2 / 2} (q; q)_\infty
\sum_{s_1 + \dots + s_{2n} = mn}
q^{n(s_1^2 + \dots + s_{2n}^2) + \frac{1}{2}\sum_{l=1}^n (s_l - s_{n+l})(2l-1)}$. -/
theorem qPochhammerInf_nome_pow_two_mul_second_general {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {τ : ℂ} (hτ : 0 < τ.im) :
    TauCeti.qPochhammerInf (nome τ ^ (2 * n)) (nome τ ^ (2 * n)) ^ (2 * n) =
      nomePow τ (-((m : ℂ) ^ 2 * (n : ℂ) ^ 2 / 2)) *
        TauCeti.qPochhammerInf (nome τ) (nome τ) *
        ∑' s : {s : Fin (2 * n) → ℤ // ∑ i, s i = (m * n : ℤ)},
          nomePow τ ((n : ℂ) * (∑ i, (s.1 i : ℂ) ^ 2) + (oddDiffWeight n s.1 : ℂ) / 2) := by
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hq : ‖nome τ‖ < 1 := norm_nome_lt_one hτ
  have hne : TauCeti.qPochhammerInf (nome τ) (nome τ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let τ' : ℂ := 2 * (n : ℂ) * τ
  have hτ' : 0 < τ'.im := by
    rw [show τ' = ((2 * (n : ℝ) : ℝ) : ℂ) * τ by simp only [τ']; push_cast; ring,
      Complex.im_ofReal_mul]
    exact mul_pos (by positivity) hτ
  have heval := altCircularCoeff_oddPiTauShift hm hn hτ'
  have hnome2n : nome τ' = nome τ ^ (2 * n) := by
    simp only [τ']
    rw [← nomePow_one (2 * (n : ℂ) * τ), nomePow_mul_left, mul_one,
      show 2 * (n : ℂ) = ((2 * n : ℕ) : ℂ) by push_cast; ring, nomePow_natCast]
  have hnome_frac : nomePow τ' (1 / (2 * (n : ℂ))) = nome τ := by
    simp only [τ']
    rw [nomePow_mul_left, show 2 * (n : ℂ) * (1 / (2 * (n : ℂ))) = 1 by field_simp [hnc],
      nomePow_one]
  rw [hnome2n, hnome_frac, altCircularCoeff_def] at heval
  have hhalf : ((m * (2 * n) : ℕ) : ℤ) / 2 = (m * n : ℤ) := by
    have h2 : ((m * (2 * n) : ℕ) : ℤ) = 2 * ((m : ℤ) * (n : ℤ)) := by push_cast; ring
    rw [h2, Int.mul_ediv_cancel_left _ (by decide)]
  let e : {s : Fin (2 * n) → ℤ // ∑ j, s j = ((m * (2 * n) : ℕ) : ℤ) / 2} ≃
      {s : Fin (2 * n) → ℤ // ∑ i, s i = (m * n : ℤ)} :=
    Equiv.subtypeEquivRight fun s ↦ by rw [hhalf]
  rw [← e.symm.tsum_eq] at heval
  have hpre : ((m : ℂ) * (2 * n : ℕ)) * nomePow τ' (-((m : ℂ) ^ 2 * (2 * n : ℕ) / 8)) =
      2 * (m : ℂ) * n * nomePow τ (-((m : ℂ) ^ 2 * (n : ℂ) ^ 2 / 2)) := by
    simp only [τ']; rw [nomePow_mul_left]; push_cast; congr 1 <;> [ring; (congr 1; ring)]
  have htsum_eq :
      (∑' s : {s : Fin (2 * n) → ℤ // ∑ i, s i = (m * n : ℤ)},
          nomePow τ' ((∑ j, ((e.symm s).1 j : ℂ) ^ 2) / 2) *
            Complex.exp (2 * Complex.I * ∑ j, ((e.symm s).1 j : ℂ) * oddPiTauShift n τ' j)) =
        ∑' s : {s : Fin (2 * n) → ℤ // ∑ i, s i = (m * n : ℤ)},
          nomePow τ ((n : ℂ) * (∑ i, (s.1 i : ℂ) ^ 2) + (oddDiffWeight n s.1 : ℂ) / 2) := by
    refine tsum_congr fun s ↦ ?_
    change nomePow τ' ((∑ i, (s.1 i : ℂ) ^ 2) / 2) *
      Complex.exp (2 * Complex.I * ∑ i, (s.1 i : ℂ) * oddPiTauShift n τ' i) = _
    simp only [oddPiTauShift_def, ← mul_assoc, ← Finset.sum_mul, sum_mul_oddPiShift]
    have hq_part : nomePow τ' ((∑ i, (s.1 i : ℂ) ^ 2) / 2) =
        nomePow τ ((n : ℂ) * ∑ i, (s.1 i : ℂ) ^ 2) := by
      simp only [τ']; rw [nomePow_mul_left]; congr 1; ring
    have hl_part :
        Complex.exp (2 * Complex.I * ((oddDiffWeight n s.1 : ℂ) * Real.pi / (4 * n)) * τ') =
          nomePow τ ((oddDiffWeight n s.1 : ℂ) / 2) := by
      simp only [τ', nomePow_def]; congr 1; field_simp [hnc]; ring
    rw [hq_part, hl_part, ← nomePow_add]
  rw [hpre, htsum_eq, eq_div_iff hne] at heval
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hmc) hnc) ?_
  linear_combination -heval

/-- Hyperplane-series expansion of $(q^{2n}; q^{2n})_\infty^{2n}$ on the upper half-plane:
for any positive integer $n$ and $\mathrm{Im}\,\tau > 0$,
$(q^{2n}; q^{2n})_\infty^{2n} = q^{-n^2 / 2} (q; q)_\infty
\sum_{s_1 + \dots + s_{2n} = n}
q^{n(s_1^2 + \dots + s_{2n}^2) + \frac{1}{2}\sum_{l=1}^n (s_l - s_{n+l})(2l-1)}$. -/
theorem qPochhammerInf_nome_pow_two_mul_second {n : ℕ} (hn : 0 < n) {τ : ℂ} (hτ : 0 < τ.im) :
    TauCeti.qPochhammerInf (nome τ ^ (2 * n)) (nome τ ^ (2 * n)) ^ (2 * n) =
      nomePow τ (-((n : ℂ) ^ 2 / 2)) *
        TauCeti.qPochhammerInf (nome τ) (nome τ) *
        ∑' s : {s : Fin (2 * n) → ℤ // ∑ i, s i = (n : ℤ)},
          nomePow τ ((n : ℂ) * (∑ i, (s.1 i : ℂ) ^ 2) + (oddDiffWeight n s.1 : ℂ) / 2) := by
  have h := qPochhammerInf_nome_pow_two_mul_second_general one_pos hn hτ
  let e : {s : Fin (2 * n) → ℤ // ∑ i, s i = ((1 : ℕ) * n : ℤ)} ≃
      {s : Fin (2 * n) → ℤ // ∑ i, s i = (n : ℤ)} :=
    Equiv.subtypeEquivRight fun s ↦ by simp
  rw [← e.symm.tsum_eq] at h
  simpa [e] using h

private lemma two_dvd_second_exponent {n : ℕ} (s : Fin (2 * n) → ℤ) (hs : ∑ i, s i = (n : ℤ)) :
    (2 : ℤ) ∣ (2 * (n : ℤ) * ∑ i, s i ^ 2 + oddDiffWeight n s - (n : ℤ) ^ 2) := by
  have hsplit : (∑ i : Fin (2 * n), s i) =
      ∑ l : Fin n,
        (s ((Fin.castAdd n l).cast (two_mul n).symm) +
          s ((Fin.natAdd n l).cast (two_mul n).symm)) := by
    rw [← (finCongr (two_mul n)).symm.sum_comp, Fin.sum_univ_add, ← Finset.sum_add_distrib]; rfl
  have hodd_sub : (2 : ℤ) ∣ (oddDiffWeight n s - ∑ i, s i) := by
    rw [oddDiffWeight_def, hsplit, ← Finset.sum_sub_distrib]
    refine ⟨∑ l : Fin n,
      ((l : ℤ) * s ((Fin.castAdd n l).cast (two_mul n).symm) -
        ((l : ℤ) + 1) * s ((Fin.natAdd n l).cast (two_mul n).symm)), ?_⟩
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnsq : (2 : ℤ) ∣ ((n : ℤ) ^ 2 - (n : ℤ)) := by
    rw [show (n : ℤ) ^ 2 - (n : ℤ) = (n : ℤ) * ((n : ℤ) - 1) by ring]
    exact (Int.even_mul_pred_self (n : ℤ)).two_dvd
  obtain ⟨a, ha⟩ := hodd_sub
  obtain ⟨b, hb⟩ := hnsq
  exact ⟨(n : ℤ) * ∑ i, s i ^ 2 + a - b, by linarith⟩

/-- Unit-disk hyperplane-series expansion of $(q^{2n}; q^{2n})_\infty^{2n}$ in pure integer powers
of $q$: for any $q \in \mathbb{C}$ with $0 < \lVert q \rVert < 1$ and any positive integer $n$,
$(q^{2n}; q^{2n})_\infty^{2n} = (q; q)_\infty
\sum_{s_1 + \dots + s_{2n} = n}
q^{(2n(s_1^2 + \dots + s_{2n}^2) + \sum_{l=1}^n (s_l - s_{n+l})(2l-1) - n^2)/2}$. -/
theorem qPochhammerInf_pow_two_mul_second {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) {n : ℕ}
    (hn : 0 < n) :
    TauCeti.qPochhammerInf (q ^ (2 * n)) (q ^ (2 * n)) ^ (2 * n) =
      TauCeti.qPochhammerInf q q *
        ∑' s : {s : Fin (2 * n) → ℤ // ∑ i, s i = (n : ℤ)},
          q ^ ((2 * (n : ℤ) * ∑ i, s.1 i ^ 2 + oddDiffWeight n s.1 - (n : ℤ) ^ 2) / 2) := by
  obtain ⟨τ, hτ, rfl⟩ := exists_nome_eq_of_norm_lt_one hq hq0
  rw [qPochhammerInf_nome_pow_two_mul_second hn hτ,
    mul_comm (nomePow τ (-((n : ℂ) ^ 2 / 2))), mul_assoc, ← tsum_mul_left]
  congr 1; refine tsum_congr fun s ↦ ?_
  rw [← nomePow_add]
  have hdvd := two_dvd_second_exponent s.1 s.2
  have hcast :
      (((2 * (n : ℤ) * ∑ i, s.1 i ^ 2 + oddDiffWeight n s.1 - (n : ℤ) ^ 2) / 2 : ℤ) : ℂ) =
        -((n : ℂ) ^ 2 / 2) +
          ((n : ℂ) * (∑ i, (s.1 i : ℂ) ^ 2) + (oddDiffWeight n s.1 : ℂ) / 2) := by
    have h2 : (2 : ℂ) *
        (((2 * (n : ℤ) * ∑ i, s.1 i ^ 2 + oddDiffWeight n s.1 - (n : ℤ) ^ 2) / 2 : ℤ) : ℂ) =
        ((2 * (n : ℤ) * ∑ i, s.1 i ^ 2 + oddDiffWeight n s.1 - (n : ℤ) ^ 2 : ℤ) : ℂ) := by
      exact_mod_cast Int.mul_ediv_cancel' hdvd
    push_cast at h2
    linear_combination h2 / 2
  rw [← hcast, nomePow_intCast]

private def twoOneSumEquiv : ℤ ≃ {s : Fin (2 * 1) → ℤ // ∑ i, s i = (1 : ℤ)} where
  toFun m := ⟨![m + 1, -m], by simp [Fin.sum_univ_two]⟩
  invFun s := s.1 0 - 1
  left_inv m := by simp
  right_inv s := by
    have hs : s.1 0 + s.1 1 = 1 := by simpa [Fin.sum_univ_two] using s.2
    ext i; fin_cases i <;> [simp; (simp; omega)]

private lemma twoOneSumEquiv_val (m : ℤ) : (twoOneSumEquiv m).1 = ![m + 1, -m] := rfl

private lemma oddDiffWeight_one (s : Fin (2 * 1) → ℤ) : oddDiffWeight 1 s = s 0 - s 1 := by
  simp [oddDiffWeight_def]

/-- Counterexample at $n = 1$, $\tau = i$ to the unrescaled $+\frac{1}{4}$ linear exponent in the
literal printed second power formula: all hypotheses $n > 0$ and $\mathrm{Im}\,\tau > 0$ hold, yet
the two sides are unequal. -/
theorem not_qPochhammerInf_nome_pow_two_mul_second_literal :
    0 < (1 : ℕ) ∧ 0 < Complex.I.im ∧
      TauCeti.qPochhammerInf (nome Complex.I ^ (2 * 1)) (nome Complex.I ^ (2 * 1)) ^ (2 * 1) ≠
        nomePow Complex.I (-((1 : ℂ) / 2)) *
          TauCeti.qPochhammerInf (nome Complex.I) (nome Complex.I) *
          ∑' s : {s : Fin (2 * 1) → ℤ // ∑ i, s i = (1 : ℤ)},
            nomePow Complex.I
              ((1 : ℂ) * (∑ i, (s.1 i : ℂ) ^ 2) + (oddDiffWeight 1 s.1 : ℂ) / 4) := by
  refine ⟨one_pos, by simp, fun heq ↦ ?_⟩
  let r : ℝ := Real.exp (-2 * Real.pi)
  have hr_eq : ‖nome Complex.I‖ = r := by simp [r, norm_nome]
  have hr_nonneg : 0 ≤ r := Real.exp_nonneg _
  have hr_le : r ≤ 1 / 27 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have he2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have he6 : (27 : ℝ) ≤ Real.exp 6 := by
      have h3 : Real.exp 6 = Real.exp 2 * Real.exp 2 * Real.exp 2 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      rw [h3]; nlinarith
    have hmono : Real.exp (-2 * Real.pi) ≤ Real.exp (-6) := Real.exp_le_exp.mpr (by linarith)
    have hinv : Real.exp (-6) ≤ 1 / 27 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) he6
    exact hmono.trans hinv
  have hexp_tenth : ∀ u : ℝ, u ≤ 1 / 10 → Real.exp u ≤ 10 / 9 := fun u hu ↦ by
    have h1 : 9 / 10 ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have hprod : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos u]
  let q2 : ℂ := nome Complex.I ^ 2
  have hq2_norm : ‖q2‖ ≤ 1 / 100 := by rw [norm_pow, hr_eq]; nlinarith
  have hq2_lt : ‖q2‖ < 1 := by linarith
  have h1_sub_q2 : 99 / 100 ≤ ‖1 - q2‖ := by
    have htri : (1 : ℝ) ≤ ‖1 - q2‖ + ‖q2‖ := by simpa using norm_add_le (1 - q2) q2
    linarith
  have htprod_q2 : 8 / 9 ≤ ‖∏' k : ℕ, (1 - q2 ^ (k + 1) * q2)‖ := by
    have hsub := TauCeti.norm_tprod_one_sub_pow_mul_sub_one_le hq2_lt q2
    have hu : ‖q2‖ * ‖q2‖ / (1 - ‖q2‖) ≤ 1 / 10 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg q2]
    have hexpu : Real.exp (‖q2‖ * ‖q2‖ / (1 - ‖q2‖)) ≤ 10 / 9 := hexp_tenth _ hu
    set P : ℂ := ∏' k : ℕ, (1 - q2 ^ (k + 1) * q2)
    have htri : (1 : ℝ) ≤ ‖P‖ + ‖P - 1‖ := by
      have h := norm_add_le P (1 - P)
      rw [add_sub_cancel, norm_one, norm_sub_rev] at h; exact h
    linarith
  have hlhs_gt : 1 / 2 <
      ‖TauCeti.qPochhammerInf (nome Complex.I ^ (2 * 1)) (nome Complex.I ^ (2 * 1)) ^ (2 * 1)‖ := by
    change 1 / 2 < ‖TauCeti.qPochhammerInf q2 q2 ^ 2‖
    rw [norm_pow, TauCeti.qPochhammerInf_def, norm_mul]
    have hge : 22 / 25 ≤ ‖1 - q2‖ * ‖∏' k : ℕ, (1 - q2 ^ (k + 1) * q2)‖ := by nlinarith
    nlinarith
  have hq_lt : ‖nome Complex.I‖ < 1 := by rw [hr_eq]; linarith
  have hqp_le : ‖TauCeti.qPochhammerInf (nome Complex.I) (nome Complex.I)‖ ≤ 6 / 5 := by
    have hle := TauCeti.norm_qPochhammerInf_le hq_lt (nome Complex.I)
    have h1q : ‖1 - nome Complex.I‖ ≤ 28 / 27 := by
      have h := norm_sub_le (1 : ℂ) (nome Complex.I)
      rw [norm_one, hr_eq] at h; linarith
    have hv : ‖nome Complex.I‖ * ‖nome Complex.I‖ / (1 - ‖nome Complex.I‖) ≤ 1 / 10 := by
      rw [hr_eq, div_le_iff₀ (by linarith)]; nlinarith
    have hexpv := hexp_tenth _ hv
    nlinarith [norm_nonneg (1 - nome Complex.I),
      Real.exp_nonneg (‖nome Complex.I‖ * ‖nome Complex.I‖ / (1 - ‖nome Complex.I‖))]
  let g : ℤ → ℂ := fun m ↦
    nomePow Complex.I (-((1 : ℂ) / 2)) *
      nomePow Complex.I
        ((1 : ℂ) * (∑ i, ((twoOneSumEquiv m).1 i : ℂ) ^ 2) +
          (oddDiffWeight 1 (twoOneSumEquiv m).1 : ℂ) / 4)
  have hg_val : ∀ m : ℤ,
      g m = nomePow Complex.I (2 * (m : ℂ) ^ 2 + 5 * (m : ℂ) / 2 + 3 / 4) := fun m ↦ by
    have hsum2 : (∑ i : Fin (2 * 1), ((twoOneSumEquiv m).1 i : ℂ) ^ 2) =
        ((twoOneSumEquiv m).1 0 : ℂ) ^ 2 + ((twoOneSumEquiv m).1 1 : ℂ) ^ 2 :=
      Fin.sum_univ_two _
    dsimp only [g]
    rw [hsum2]
    simp only [twoOneSumEquiv_val, oddDiffWeight_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, ← nomePow_add]
    congr 1; push_cast; ring
  have hnorm_real : ∀ x : ℝ, ‖nomePow Complex.I (x : ℂ)‖ = Real.exp (-2 * Real.pi * x) :=
    fun x ↦ by rw [norm_nomePow, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have hg_nat : ∀ k : ℕ, ‖g (k : ℤ)‖ ≤ Real.exp (-3 * Real.pi / 2) * r ^ k := fun k ↦ by
    rw [hg_val (k : ℤ),
      show 2 * ((k : ℤ) : ℂ) ^ 2 + 5 * ((k : ℤ) : ℂ) / 2 + 3 / 4 =
        ((2 * (k : ℝ) ^ 2 + 5 * (k : ℝ) / 2 + 3 / 4 : ℝ) : ℂ) by push_cast; ring,
      hnorm_real, ← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) k])
  have hg_neg : ∀ k : ℕ, ‖g (-(k + 1 : ℤ))‖ ≤ Real.exp (-Real.pi / 2) * r ^ k := fun k ↦ by
    let m : ℤ := -(k + 1 : ℤ)
    change ‖g m‖ ≤ Real.exp (-Real.pi / 2) * r ^ k
    rw [hg_val m,
      show 2 * (m : ℂ) ^ 2 + 5 * (m : ℂ) / 2 + 3 / 4 =
        ((2 * (k : ℝ) ^ 2 + 3 * (k : ℝ) / 2 + 1 / 4 : ℝ) : ℂ) by simp only [m]; push_cast; ring,
      hnorm_real, ← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) k])
  have hr_lt : r < 1 := by linarith
  have hgeom : Summable fun k : ℕ ↦ r ^ k := summable_geometric_of_lt_one hr_nonneg hr_lt
  have hsum_nat : Summable fun k : ℕ ↦ ‖g (k : ℤ)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_nat
      (hgeom.mul_left (Real.exp (-3 * Real.pi / 2)))
  have hsum_neg : Summable fun k : ℕ ↦ ‖g (-(k + 1 : ℤ))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_neg
      (hgeom.mul_left (Real.exp (-Real.pi / 2)))
  have hsum_norm : Summable fun m : ℤ ↦ ‖g m‖ :=
    Summable.of_nat_of_neg_add_one hsum_nat hsum_neg
  have htsum_le : ‖∑' m : ℤ, g m‖ ≤
      (Real.exp (-3 * Real.pi / 2) + Real.exp (-Real.pi / 2)) / (1 - r) := by
    calc ‖∑' m : ℤ, g m‖
        ≤ ∑' m : ℤ, ‖g m‖ := norm_tsum_le_tsum_norm hsum_norm
      _ = (∑' k : ℕ, ‖g (k : ℤ)‖) + ∑' k : ℕ, ‖g (-(k + 1 : ℤ))‖ :=
          tsum_of_nat_of_neg_add_one hsum_nat hsum_neg
      _ ≤ (∑' k : ℕ, Real.exp (-3 * Real.pi / 2) * r ^ k) +
            ∑' k : ℕ, Real.exp (-Real.pi / 2) * r ^ k :=
          add_le_add
            (hsum_nat.tsum_le_tsum hg_nat (hgeom.mul_left _))
            (hsum_neg.tsum_le_tsum hg_neg (hgeom.mul_left _))
      _ = (Real.exp (-3 * Real.pi / 2) + Real.exp (-Real.pi / 2)) / (1 - r) := by
          rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt]; ring
  have he_pi2 : Real.exp (-Real.pi / 2) ≤ 1 / 3 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have he34 : (7 / 4 : ℝ) ≤ Real.exp (3 / 4) := by linarith [Real.add_one_le_exp (3 / 4 : ℝ)]
    have he32 : (3 : ℝ) ≤ Real.exp (3 / 2) := by
      have hsq : Real.exp (3 / 2) = Real.exp (3 / 4) * Real.exp (3 / 4) := by
        rw [← Real.exp_add]; norm_num
      rw [hsq]; nlinarith
    have hmono : Real.exp (-Real.pi / 2) ≤ Real.exp (-3 / 2) := Real.exp_le_exp.mpr (by linarith)
    have hinv : Real.exp (-3 / 2) ≤ 1 / 3 := by
      rw [show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) he32
    exact hmono.trans hinv
  have he_3pi2 : Real.exp (-3 * Real.pi / 2) ≤ 1 / 27 := by
    have h3 : Real.exp (-3 * Real.pi / 2) =
        Real.exp (-Real.pi / 2) * Real.exp (-Real.pi / 2) * Real.exp (-Real.pi / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [h3]
    nlinarith [Real.exp_nonneg (-Real.pi / 2)]
  have htsum_frac : ‖∑' m : ℤ, g m‖ ≤ 5 / 13 :=
    htsum_le.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have hrhs_le :
      ‖nomePow Complex.I (-((1 : ℂ) / 2)) *
          TauCeti.qPochhammerInf (nome Complex.I) (nome Complex.I) *
          ∑' s : {s : Fin (2 * 1) → ℤ // ∑ i, s i = (1 : ℤ)},
            nomePow Complex.I
              ((1 : ℂ) * (∑ i, (s.1 i : ℂ) ^ 2) + (oddDiffWeight 1 s.1 : ℂ) / 4)‖ ≤ 6 / 13 := by
    rw [mul_comm (nomePow Complex.I (-((1 : ℂ) / 2))), mul_assoc, ← tsum_mul_left,
      ← twoOneSumEquiv.tsum_eq, norm_mul]
    change ‖TauCeti.qPochhammerInf (nome Complex.I) (nome Complex.I)‖ * ‖∑' m : ℤ, g m‖ ≤ 6 / 13
    nlinarith [norm_nonneg (TauCeti.qPochhammerInf (nome Complex.I) (nome Complex.I)),
      norm_nonneg (∑' m : ℤ, g m)]
  have hnorm_eq := congrArg norm heq
  linarith

end Papers.arxiv_2106_14034
