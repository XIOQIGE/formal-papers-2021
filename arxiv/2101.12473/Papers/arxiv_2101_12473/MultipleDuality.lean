module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janne Heittokangas, Katsuya Ishizaki,
   Kazuya Tohge, Zhi-Tao Wen, "Dual exponential polynomials and a problem of Ozawa",
   arXiv:2101.12473, https://arxiv.org/abs/2101.12473, DOI: https://doi.org/10.1017/prm.2021.29.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_12473.Defs

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Multiple Duality, Exponential Solution Families, and the Airy Obstruction

This module formalizes Section 5 of `arXiv:2101.12473` under standard Lean axioms:
simultaneous duality for `exp(-z)`, the `exp z` ODE characterization and non-dual examples,
Gundersen's `exp(z^q)` family, the `(exp z + exp(-z)) exp(z^q)` and `exp(2 z) + 1` families across
`H(z) = exp(n z)` (`n ∈ ℤ`) and `H(z) = exp(i z)`, logarithmic derivative identities for
`F(z) exp(z^q)`, and the inductive Borel--Nevanlinna Airy obstruction (`exactExpOrder = 0`).

## Source correspondence

Corresponds to `main.tex` (Section 5, `main.tex:918-968`):
* `main.tex:924-929`: `cexp_neg_simultaneous_duality`.
* `main.tex:930-931`: `isSecondOrderLinearODESolution_cexp_iff`, `cexp_ode_nondual_examples`.
* `main.tex:933-937`: `gundersenExpPow_deriv_identities`, `gundersenExpPow_ode`.
* `main.tex:946-960`: `coshMulExpPow_ode`, `coshMulExpPow_one_eq`, `expTwoAddOne_ode`,
  `expTwoAddOne_duality_int`, `expTwoAddOne_duality_cexp_I`.
* `main.tex:961-967`: `mul_cexp_pow_logDeriv_identities`, `airy_mul_cexp_pow_ode_iff_poly`.
-/

public section

namespace Papers.arxiv_2101_12473

open Complex Polynomial Set Filter

/-! ### 1. Internal Frequency and Ray Helpers -/

private lemma hasDerivAt_cexp_const_mul (w z : ℂ) :
    HasDerivAt (fun x : ℂ ↦ Complex.exp (w * x)) (w * Complex.exp (w * z)) z := by
  convert ((hasDerivAt_id' z).const_mul w).cexp using 1; ring

private lemma hasDerivAt_cexp_neg (z : ℂ) :
    HasDerivAt (fun x : ℂ ↦ Complex.exp (-x)) (-Complex.exp (-z)) z := by
  have hd := hasDerivAt_cexp_const_mul (-1) z
  have hfn : (fun x : ℂ ↦ Complex.exp ((-1 : ℂ) * x)) = fun x ↦ Complex.exp (-x) := by
    ext x; simp
  rw [hfn] at hd; simpa using hd

private lemma hasDerivAt_cexp_pow (q : ℕ) (z : ℂ) :
    HasDerivAt (fun x : ℂ ↦ Complex.exp (x ^ q))
      ((q : ℂ) * z ^ (q - 1) * Complex.exp (z ^ q)) z := by
  convert (hasDerivAt_pow q z).cexp using 1; ring

private lemma order_one_single_freq {c a w : ℂ} (ha : a ≠ 0) (hw : w ≠ 0) :
    let g : ℂ → ℂ := fun z ↦ c + a * Complex.exp (w * z)
    IsExpPolyOfOrderLe 1 g ∧ exactExpOrder g = 1 ∧ expFreqSet 1 g = {w} := by
  intro g
  obtain ⟨hg_ep, hfreq, -, -, -⟩ := eq_zero_and_expFreqSet_eq_of_sum_eq (q := 1) le_rfl
    (f := g) (W := {w}) (by simp [hw.symm]) (isExpPolyOfOrderLe_const 0 c)
    (fun _ _ ↦ isExpPolyOfOrderLe_const 0 a) (fun _ _ h0 ↦ ha (congr_fun h0 0))
    (fun z ↦ by dsimp only [g]; simp)
  exact ⟨hg_ep, (exactExpOrder_eq_iff hg_ep).mpr
    (Or.inr ⟨w, hfreq ▸ Finset.mem_singleton_self w⟩), hfreq⟩

private lemma order_one_two_freq {c a₁ a₂ w₁ w₂ : ℂ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hw₁₂ : w₁ ≠ w₂) :
    let g : ℂ → ℂ := fun z ↦ c + a₁ * Complex.exp (w₁ * z) + a₂ * Complex.exp (w₂ * z)
    IsExpPolyOfOrderLe 1 g ∧ exactExpOrder g = 1 ∧ expFreqSet 1 g = {w₁, w₂} := by
  intro g
  let W : Finset ℂ := {w₁, w₂}
  let F : ℂ → ℂ → ℂ := fun u _ ↦ if u = w₁ then a₁ else a₂
  have hsum : ∀ z : ℂ, g z = c + ∑ u ∈ W, F u z * Complex.exp (u * z ^ 1) := fun z ↦ by
    dsimp only [W, F, g]
    rw [Finset.sum_insert (Finset.notMem_singleton.mpr hw₁₂), Finset.sum_singleton]
    simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h hw₁₂.symm, pow_one]; ring
  obtain ⟨hg_ep, hfreq, -, -, -⟩ := eq_zero_and_expFreqSet_eq_of_sum_eq (q := 1) le_rfl (f := g)
    (by simp [W, hw₁.symm, hw₂.symm]) (isExpPolyOfOrderLe_const 0 c)
    (fun u _ ↦ by dsimp only [F]; split_ifs <;> exact isExpPolyOfOrderLe_const 0 _)
    (fun u _ h0 ↦ by
      have hv := congr_fun h0 0; dsimp only [F] at hv
      split_ifs at hv <;> [exact ha₁ hv; exact ha₂ hv])
    hsum
  exact ⟨hg_ep, (exactExpOrder_eq_iff hg_ep).mpr
    (Or.inr ⟨w₁, hfreq ▸ Finset.mem_insert_self w₁ {w₂}⟩), hfreq⟩

private lemma areDualExpPoly_of_pos_neg_real {f g : ℂ → ℂ} (hf : IsExpPoly f) (hg : IsExpPoly g)
    (hfo : exactExpOrder f = 1) (hgo : exactExpOrder g = 1)
    (hff : ∀ w ∈ expFreqSet 1 f, ∃ r : ℝ, 0 < r ∧ w = (r : ℂ))
    (hgf : ∀ lam ∈ expFreqSet 1 g, ∃ r : ℝ, 0 < r ∧ lam = -(r : ℂ)) :
    AreDualExpPoly f g := by
  refine (areDualExpPoly_def f g).mpr ⟨hf, hg, hfo ▸ le_rfl, hfo.trans hgo.symm, 0,
    fun w hw ↦ ?_, fun lam hlam ↦ ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hff w (hfo ▸ hw); exact ⟨r, hr, by simp⟩
  · obtain ⟨r, hr, rfl⟩ := hgf lam (hgo ▸ hlam); exact ⟨r, hr, by simp [Complex.exp_pi_mul_I]⟩

private lemma not_areDualExpPoly_of_mem_freq {f g : ℂ → ℂ} (w lam : ℂ)
    (hfo : exactExpOrder f = 1) (hgo : exactExpOrder g = 1)
    (hw : w ∈ expFreqSet 1 f) (hlam : lam ∈ expFreqSet 1 g)
    (hnoray : ∀ r : ℝ, 0 < r → lam ≠ -(r : ℂ) * w) :
    ¬ AreDualExpPoly f g := by
  intro hdual
  obtain ⟨-, -, -, -, θ, hθf, hθg⟩ := (areDualExpPoly_def f g).mp hdual
  obtain ⟨r₁, hr₁, hw_eq⟩ := hθf w (hfo.symm ▸ hw)
  obtain ⟨r₂, hr₂, hlam_eq⟩ := hθg lam (hgo.symm ▸ hlam)
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one] at hlam_eq
  have hr₁_ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
  exact hnoray (r₂ / r₁) (div_pos hr₂ hr₁) (by rw [hw_eq, hlam_eq, Complex.ofReal_div]; field_simp)

private lemma not_isSimpleExpPoly_of_two_freqs {g : ℂ → ℂ} (w₁ w₂ : ℂ)
    (hgo : exactExpOrder g = 1) (hw₁ : w₁ ∈ expFreqSet 1 g) (hw₂ : w₂ ∈ expFreqSet 1 g)
    (hnoray : ∀ r : ℝ, 0 < r → w₂ ≠ (r : ℂ) * w₁) :
    ¬ IsSimpleExpPoly g := by
  intro hsimp
  obtain ⟨-, -, θ, hθ⟩ := (isSimpleExpPoly_def g).mp hsimp
  obtain ⟨r₁, hr₁, hw₁_eq⟩ := hθ w₁ (hgo.symm ▸ hw₁)
  obtain ⟨r₂, hr₂, hw₂_eq⟩ := hθ w₂ (hgo.symm ▸ hw₂)
  have hr₁_ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
  exact hnoray (r₂ / r₁) (div_pos hr₂ hr₁)
    (by rw [hw₁_eq, hw₂_eq, Complex.ofReal_div]; field_simp)

/-! ### 2. Simultaneous Duality and `exp z` Characterization -/

/-- `f(z) = exp(-z)` solves `f'' + exp z * f' + (exp z - 1) * f = 0`, is dual to both `exp z` and
`exp z - 1`, whereas `exp z` and `exp z - 1` are not dual to each other. -/
theorem cexp_neg_simultaneous_duality :
    let f : ℂ → ℂ := fun z ↦ Complex.exp (-z)
    let A : ℂ → ℂ := Complex.exp
    let B : ℂ → ℂ := fun z ↦ Complex.exp z - 1
    IsSecondOrderLinearODESolution A B f ∧
      AreDualExpPoly f A ∧ AreDualExpPoly f B ∧ ¬ AreDualExpPoly A B := by
  intro f A B
  have hf_eq : (fun z : ℂ ↦ 0 + (1 : ℂ) * Complex.exp ((-1 : ℂ) * z)) = f := by ext z; simp [f]
  have hA_eq : (fun z : ℂ ↦ 0 + (1 : ℂ) * Complex.exp ((1 : ℂ) * z)) = A := by ext z; simp [A]
  have hB_eq : (fun z : ℂ ↦ (-1 : ℂ) + (1 : ℂ) * Complex.exp ((1 : ℂ) * z)) = B := by
    ext z; simp [B]; ring
  obtain ⟨hf_ep, hf_ord, hf_freq⟩ :=
    hf_eq ▸ order_one_single_freq (c := 0) one_ne_zero (neg_ne_zero.mpr one_ne_zero)
  obtain ⟨hA_ep, hA_ord, hA_freq⟩ :=
    hA_eq ▸ order_one_single_freq (c := 0) one_ne_zero one_ne_zero
  obtain ⟨hB_ep, hB_ord, hB_freq⟩ :=
    hB_eq ▸ order_one_single_freq (c := -1) one_ne_zero one_ne_zero
  refine ⟨(isSecondOrderLinearODESolution_iff A B f).mpr fun z ↦ ?_, ?_, ?_, ?_⟩
  · have hd1 : deriv f = fun w ↦ -Complex.exp (-w) :=
      funext fun w ↦ (hasDerivAt_cexp_neg w).deriv
    have hd2 : deriv (deriv f) z = Complex.exp (-z) := by
      rw [hd1]; simpa using ((hasDerivAt_cexp_neg z).neg).deriv
    have hexp : Complex.exp z * Complex.exp (-z) = 1 := by rw [← Complex.exp_add]; simp
    rw [hd2, congr_fun hd1 z]; dsimp only [A, B, f]; linear_combination -hexp + hexp
  · exact (areDualExpPoly_of_pos_neg_real hA_ep.isExpPoly hf_ep.isExpPoly hA_ord hf_ord
      (fun w hw ↦ ⟨1, one_pos, by rw [hA_freq, Finset.mem_singleton] at hw; simp [hw]⟩)
      (fun lam hl ↦ ⟨1, one_pos, by rw [hf_freq, Finset.mem_singleton] at hl; simp [hl]⟩)).symm
  · exact (areDualExpPoly_of_pos_neg_real hB_ep.isExpPoly hf_ep.isExpPoly hB_ord hf_ord
      (fun w hw ↦ ⟨1, one_pos, by rw [hB_freq, Finset.mem_singleton] at hw; simp [hw]⟩)
      (fun lam hl ↦ ⟨1, one_pos, by rw [hf_freq, Finset.mem_singleton] at hl; simp [hl]⟩)).symm
  · refine not_areDualExpPoly_of_mem_freq 1 1 hA_ord hB_ord
      (hA_freq ▸ Finset.mem_singleton_self 1) (hB_freq ▸ Finset.mem_singleton_self 1)
      fun r hr hrel ↦ ?_
    have hre := congrArg Complex.re hrel; simp at hre; linarith

/-- `Complex.exp` solves `f'' + A(z) f' + B(z) f = 0` if and only if `A(z) = -B(z) - 1` for all
`z : ℂ`. -/
theorem isSecondOrderLinearODESolution_cexp_iff (A B : ℂ → ℂ) :
    IsSecondOrderLinearODESolution A B Complex.exp ↔ ∀ z : ℂ, A z = -B z - 1 := by
  rw [isSecondOrderLinearODESolution_iff]
  have hd : deriv Complex.exp = Complex.exp := deriv_exp
  refine ⟨fun h z ↦ ?_, fun h z ↦ by rw [hd, hd, h z]; ring⟩
  have hz := h z; rw [hd, hd] at hz
  have hsum : (1 + A z + B z) * Complex.exp z = 0 := by linear_combination hz
  linear_combination (mul_eq_zero.mp hsum).resolve_right (Complex.exp_ne_zero z)

/-- Explicit instances of `A(z) = -B(z) - 1` (`B = Complex.exp` and `B(z) = exp(i z)`) for which
`Complex.exp` solves `f'' + A f' + B f = 0` yet is dual to neither `A` nor `B`. -/
theorem cexp_ode_nondual_examples :
    (let B : ℂ → ℂ := Complex.exp
     let A : ℂ → ℂ := fun z ↦ -B z - 1
     IsSecondOrderLinearODESolution A B Complex.exp ∧
       ¬ AreDualExpPoly Complex.exp A ∧ ¬ AreDualExpPoly Complex.exp B) ∧
    (let B : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * z)
     let A : ℂ → ℂ := fun z ↦ -B z - 1
     IsSecondOrderLinearODESolution A B Complex.exp ∧
       ¬ AreDualExpPoly Complex.exp A ∧ ¬ AreDualExpPoly Complex.exp B) := by
  have hexp_eq : (fun z : ℂ ↦ 0 + (1 : ℂ) * Complex.exp ((1 : ℂ) * z)) = Complex.exp := by
    ext z; simp
  obtain ⟨_, hexp_ord, hexp_freq⟩ :=
    hexp_eq ▸ order_one_single_freq (c := 0) one_ne_zero one_ne_zero
  have hmem : (1 : ℂ) ∈ expFreqSet 1 Complex.exp := hexp_freq ▸ Finset.mem_singleton_self 1
  constructor
  · dsimp only
    have hA_eq : (fun z : ℂ ↦ (-1 : ℂ) + (-1 : ℂ) * Complex.exp ((1 : ℂ) * z)) =
        fun z ↦ -Complex.exp z - 1 := by ext z; simp; ring
    obtain ⟨_, hA_ord, hA_freq⟩ :=
      hA_eq ▸ order_one_single_freq (c := -1) (neg_ne_zero.mpr one_ne_zero) one_ne_zero
    refine ⟨(isSecondOrderLinearODESolution_cexp_iff _ _).mpr fun _ ↦ rfl,
      not_areDualExpPoly_of_mem_freq 1 1 hexp_ord hA_ord hmem
        (hA_freq ▸ Finset.mem_singleton_self 1)
        (fun r hr hrel ↦ by have hre := congrArg Complex.re hrel; simp at hre; linarith),
      not_areDualExpPoly_of_mem_freq 1 1 hexp_ord hexp_ord hmem hmem
        (fun r hr hrel ↦ by have hre := congrArg Complex.re hrel; simp at hre; linarith)⟩
  · dsimp only
    have hB_eq : (fun z : ℂ ↦ 0 + (1 : ℂ) * Complex.exp (Complex.I * z)) =
        fun z ↦ Complex.exp (Complex.I * z) := by ext z; simp
    have hA_eq : (fun z : ℂ ↦ (-1 : ℂ) + (-1 : ℂ) * Complex.exp (Complex.I * z)) =
        fun z ↦ -Complex.exp (Complex.I * z) - 1 := by ext z; simp; ring
    obtain ⟨_, hB_ord, hB_freq⟩ :=
      hB_eq ▸ order_one_single_freq (c := 0) one_ne_zero Complex.I_ne_zero
    obtain ⟨_, hA_ord, hA_freq⟩ :=
      hA_eq ▸ order_one_single_freq (c := -1) (neg_ne_zero.mpr one_ne_zero) Complex.I_ne_zero
    refine ⟨(isSecondOrderLinearODESolution_cexp_iff _ _).mpr fun _ ↦ rfl,
      not_areDualExpPoly_of_mem_freq 1 Complex.I hexp_ord hA_ord hmem
        (hA_freq ▸ Finset.mem_singleton_self _)
        (fun r _ hrel ↦ by have him := congrArg Complex.im hrel; simp at him),
      not_areDualExpPoly_of_mem_freq 1 Complex.I hexp_ord hB_ord hmem
        (hB_freq ▸ Finset.mem_singleton_self _)
        (fun r _ hrel ↦ by have him := congrArg Complex.im hrel; simp at him)⟩

/-! ### 3. Gundersen's `exp(z^q)` Differential-Equation Family -/

private lemma deriv_cexp_pow_pair (q : ℕ) (z : ℂ) :
    let f : ℂ → ℂ := fun w ↦ Complex.exp (w ^ q)
    deriv f z = (q : ℂ) * z ^ (q - 1) * Complex.exp (z ^ q) ∧
      deriv (deriv f) z =
        ((q : ℂ) * ((q - 1 : ℕ) : ℂ) * z ^ (q - 2) +
          (q : ℂ) ^ 2 * z ^ (2 * (q - 1))) * Complex.exp (z ^ q) := by
  intro f
  have hd1 : deriv f = fun w ↦ (q : ℂ) * w ^ (q - 1) * Complex.exp (w ^ q) :=
    funext fun w ↦ (hasDerivAt_cexp_pow q w).deriv
  refine ⟨congr_fun hd1 z, ?_⟩
  rw [hd1]
  have hd2 : HasDerivAt (fun w : ℂ ↦ (q : ℂ) * w ^ (q - 1) * Complex.exp (w ^ q))
      ((q : ℂ) * (((q - 1 : ℕ) : ℂ) * z ^ (q - 2)) * Complex.exp (z ^ q) +
        (q : ℂ) * z ^ (q - 1) * ((q : ℂ) * z ^ (q - 1) * Complex.exp (z ^ q))) z :=
    ((hasDerivAt_pow (q - 1) z).const_mul (q : ℂ)).mul (hasDerivAt_cexp_pow q z)
  have hpow : z ^ (q - 1) * z ^ (q - 1) = z ^ (2 * (q - 1)) := by
    rw [← pow_add]; congr 1; omega
  rw [hd2.deriv]; linear_combination (q : ℂ) ^ 2 * Complex.exp (z ^ q) * hpow

/-- Auxiliary first- and second-derivative identities satisfied by `f(z) = exp(z^q)`. -/
theorem gundersenExpPow_deriv_identities (q : ℕ) (z : ℂ) :
    let f : ℂ → ℂ := fun w ↦ Complex.exp (w ^ q)
    deriv f z - (q : ℂ) * z ^ (q - 1) * f z = 0 ∧
      deriv (deriv f) z - (q : ℂ) * z ^ (q - 1) * deriv f z -
        (q : ℂ) * ((q - 1 : ℕ) : ℂ) * z ^ (q - 2) * f z = 0 := by
  intro f
  obtain ⟨hd1, hd2⟩ := deriv_cexp_pow_pair q z
  have hpow : z ^ (q - 1) * z ^ (q - 1) = z ^ (2 * (q - 1)) := by
    rw [← pow_add]; congr 1; omega
  dsimp only [f]; rw [hd1, hd2]
  exact ⟨by ring, by linear_combination -(q : ℂ) ^ 2 * Complex.exp (z ^ q) * hpow⟩

/-- Gundersen's second-order equation family: for any `q : ℕ` and arbitrary function `H : ℂ → ℂ`,
`f(z) = exp(z^q)` solves
`f'' + (H(z) - q z^{q - 1}) f' - (q(q - 1) z^{q - 2} + q z^{q - 1} H(z)) f = 0`. -/
theorem gundersenExpPow_ode (q : ℕ) (H : ℂ → ℂ) :
    IsSecondOrderLinearODESolution
      (fun z ↦ H z - (q : ℂ) * z ^ (q - 1))
      (fun z ↦ -((q : ℂ) * ((q - 1 : ℕ) : ℂ) * z ^ (q - 2) + (q : ℂ) * z ^ (q - 1) * H z))
      (fun z ↦ Complex.exp (z ^ q)) := by
  rw [isSecondOrderLinearODESolution_iff]; intro z
  obtain ⟨hd1, hd2⟩ := deriv_cexp_pow_pair q z
  have hpow : z ^ (q - 1) * z ^ (q - 1) = z ^ (2 * (q - 1)) := by
    rw [← pow_add]; congr 1; omega
  rw [hd1, hd2]; linear_combination -(q : ℂ) ^ 2 * Complex.exp (z ^ q) * hpow

/-! ### 4. `(exp z + exp(-z)) * exp(z^q)` Family and `q = 1` Duality Analysis -/

/-- For any `q : ℕ` and arbitrary function `H : ℂ → ℂ`,
`f(z) = (exp z + exp(-z)) * exp(z^q)` solves the two-term-coefficient second-order ODE family. -/
theorem coshMulExpPow_ode (q : ℕ) (H : ℂ → ℂ) :
    IsSecondOrderLinearODESolution
      (fun z ↦ H z * Complex.exp z + H z * Complex.exp (-z) - 2 * (q : ℂ) * z ^ (q - 1))
      (fun z ↦ -(((q : ℂ) * z ^ (q - 1) + 1) * H z * Complex.exp z +
        ((q : ℂ) * z ^ (q - 1) - 1) * H z * Complex.exp (-z) -
        (q : ℂ) ^ 2 * z ^ (2 * (q - 1)) +
        (q : ℂ) * ((q - 1 : ℕ) : ℂ) * z ^ (q - 2) + 1))
      (fun z ↦ (Complex.exp z + Complex.exp (-z)) * Complex.exp (z ^ q)) := by
  rw [isSecondOrderLinearODESolution_iff]; intro z
  let C : ℂ → ℂ := fun w ↦ Complex.exp w + Complex.exp (-w)
  let S : ℂ → ℂ := fun w ↦ Complex.exp w - Complex.exp (-w)
  let E : ℂ → ℂ := fun w ↦ Complex.exp (w ^ q)
  have hdC : ∀ w : ℂ, HasDerivAt C (S w) w := fun w ↦ by
    convert (Complex.hasDerivAt_exp w).add (hasDerivAt_cexp_neg w) using 1
  have hdS : ∀ w : ℂ, HasDerivAt S (C w) w := fun w ↦ by
    convert (Complex.hasDerivAt_exp w).sub (hasDerivAt_cexp_neg w) using 1; dsimp only [C]; ring
  have hdf1 : deriv (fun w ↦ C w * E w) =
      fun w ↦ (S w + (q : ℂ) * w ^ (q - 1) * C w) * E w := funext fun w ↦ by
    have hd : HasDerivAt (fun x ↦ C x * E x)
        (S w * E w + C w * ((q : ℂ) * w ^ (q - 1) * E w)) w :=
      (hdC w).mul (hasDerivAt_cexp_pow q w)
    rw [hd.deriv]; ring
  have hd_in := (hdS z).add (((hasDerivAt_pow (q - 1) z).const_mul (q : ℂ)).mul (hdC z))
  have hdf2 : deriv (deriv (fun w ↦ C w * E w)) z =
      ((C z + ((q : ℂ) * (((q - 1 : ℕ) : ℂ) * z ^ (q - 2)) * C z +
          (q : ℂ) * z ^ (q - 1) * S z)) * E z +
        (S z + (q : ℂ) * z ^ (q - 1) * C z) * ((q : ℂ) * z ^ (q - 1) * E z)) := by
    rw [hdf1]
    have hd : HasDerivAt (fun w ↦ (S w + (q : ℂ) * w ^ (q - 1) * C w) * E w) _ z :=
      hd_in.mul (hasDerivAt_cexp_pow q z)
    exact hd.deriv
  have hpow : z ^ (q - 1) * z ^ (q - 1) = z ^ (2 * (q - 1)) := by
    rw [← pow_add]; congr 1; omega
  change deriv (deriv (fun w ↦ C w * E w)) z + _ * deriv (fun w ↦ C w * E w) z + _ = 0
  rw [hdf2, congr_fun hdf1 z]; dsimp only [C, S, E]
  linear_combination
    -(q : ℂ) ^ 2 * (Complex.exp z + Complex.exp (-z)) * Complex.exp (z ^ q) * hpow

/-- At `q = 1`, `(exp z + exp(-z)) * exp(z ^ 1) = exp(2 * z) + 1`. -/
theorem coshMulExpPow_one_eq (z : ℂ) :
    (Complex.exp z + Complex.exp (-z)) * Complex.exp (z ^ 1) = Complex.exp (2 * z) + 1 := by
  rw [pow_one, add_mul, ← Complex.exp_add, ← Complex.exp_add]
  rw [show z + z = 2 * z by ring, neg_add_cancel, Complex.exp_zero]

/-- At `q = 1`, `f(z) = exp(2 * z) + 1` solves
`f'' + (H(z) exp z + H(z) exp(-z) - 2) f' - 2 H(z) exp z * f = 0` for any `H : ℂ → ℂ`. -/
theorem expTwoAddOne_ode (H : ℂ → ℂ) :
    IsSecondOrderLinearODESolution
      (fun z ↦ H z * Complex.exp z + H z * Complex.exp (-z) - 2)
      (fun z ↦ -2 * H z * Complex.exp z)
      (fun z ↦ Complex.exp (2 * z) + 1) := by
  rw [isSecondOrderLinearODESolution_iff]; intro z
  have h1 := (isSecondOrderLinearODESolution_iff _ _ _).mp (coshMulExpPow_ode 1 H) z
  have hfn : (fun w : ℂ ↦ (Complex.exp w + Complex.exp (-w)) * Complex.exp (w ^ 1)) =
      fun w ↦ Complex.exp (2 * w) + 1 := funext coshMulExpPow_one_eq
  rw [hfn, coshMulExpPow_one_eq z] at h1
  convert h1 using 2 <;> norm_num

private lemma expTwoAddOne_decomp :
    let f : ℂ → ℂ := fun z ↦ Complex.exp (2 * z) + 1
    IsExpPolyOfOrderLe 1 f ∧ exactExpOrder f = 1 ∧ expFreqSet 1 f = {2} := by
  have hf_eq : (fun z : ℂ ↦ (1 : ℂ) + (1 : ℂ) * Complex.exp ((2 : ℂ) * z)) =
      fun z ↦ Complex.exp (2 * z) + 1 := by ext z; ring
  exact hf_eq ▸ order_one_single_freq (c := 1) one_ne_zero two_ne_zero

private lemma expTwoCoeff_cexp_mul (w : ℂ) :
    let H : ℂ → ℂ := fun z ↦ Complex.exp (w * z)
    let A : ℂ → ℂ := fun z ↦ H z * Complex.exp z + H z * Complex.exp (-z) - 2
    let B : ℂ → ℂ := fun z ↦ -2 * H z * Complex.exp z
    (w + 1 ≠ 0 → w - 1 ≠ 0 →
      IsExpPolyOfOrderLe 1 A ∧ exactExpOrder A = 1 ∧ expFreqSet 1 A = {w + 1, w - 1}) ∧
    (w + 1 ≠ 0 →
      IsExpPolyOfOrderLe 1 B ∧ exactExpOrder B = 1 ∧ expFreqSet 1 B = {w + 1}) := by
  intro H A B
  have h12 : w + 1 ≠ w - 1 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  constructor
  · intro h1 h2
    have hA_eq : (fun z : ℂ ↦ (-2 : ℂ) + (1 : ℂ) * Complex.exp ((w + 1) * z) +
        (1 : ℂ) * Complex.exp ((w - 1) * z)) = A := by
      ext z; dsimp only [A, H]; rw [← Complex.exp_add, ← Complex.exp_add,
        show w * z + z = (w + 1) * z by ring, show w * z + -z = (w - 1) * z by ring]; ring
    exact hA_eq ▸ order_one_two_freq (c := -2) one_ne_zero one_ne_zero h1 h2 h12
  · intro h1
    have hB_eq : (fun z : ℂ ↦ 0 + (-2 : ℂ) * Complex.exp ((w + 1) * z)) = B := by
      ext z; dsimp only [B, H]; rw [mul_assoc, ← Complex.exp_add,
        show w * z + z = (w + 1) * z by ring]; ring
    exact hB_eq ▸ order_one_single_freq (c := 0) (neg_ne_zero.mpr two_ne_zero) h1

/-- Complete duality and simplicity classification for `f(z) = exp(2 * z) + 1` in the `q = 1`
equation family when `H(z) = exp(n z)` (`n : ℤ`):
* `n ≤ -2`: `f` is simultaneously dual to both `A` and `B`;
* `n = -1`: `f` is dual to `A` (`exp(-2 z) - 1`), while `B = -2` is not dual to `f`;
* `n = 0`: `A` is not simple (hence not dual to `f`), and `B` is not dual to `f`;
* `1 ≤ n`: `f` is dual to neither `A` nor `B`. -/
theorem expTwoAddOne_duality_int (n : ℤ) :
    let H : ℂ → ℂ := fun z ↦ Complex.exp ((n : ℂ) * z)
    let A : ℂ → ℂ := fun z ↦ H z * Complex.exp z + H z * Complex.exp (-z) - 2
    let B : ℂ → ℂ := fun z ↦ -2 * H z * Complex.exp z
    let f : ℂ → ℂ := fun z ↦ Complex.exp (2 * z) + 1
    IsSecondOrderLinearODESolution A B f ∧
      (n ≤ -2 → AreDualExpPoly f A ∧ AreDualExpPoly f B) ∧
      (n = -1 → AreDualExpPoly f A ∧ ¬ AreDualExpPoly f B) ∧
      (n = 0 → ¬ IsSimpleExpPoly A ∧ ¬ AreDualExpPoly f A ∧ ¬ AreDualExpPoly f B) ∧
      (1 ≤ n → ¬ AreDualExpPoly f A ∧ ¬ AreDualExpPoly f B) := by
  intro H A B f
  obtain ⟨hf_ep, hf_ord, hf_freq⟩ := expTwoAddOne_decomp
  obtain ⟨hA_gen, hB_gen⟩ := expTwoCoeff_cexp_mul (n : ℂ)
  have hf_mem : (2 : ℂ) ∈ expFreqSet 1 f := hf_freq ▸ Finset.mem_singleton_self 2
  have hc_ne : ∀ {k : ℤ}, k ≠ 0 → (k : ℂ) ≠ 0 := fun h ↦ Int.cast_ne_zero.mpr h
  refine ⟨expTwoAddOne_ode H, fun hn ↦ ?_, fun hn ↦ ?_, fun hn ↦ ?_, fun hn ↦ ?_⟩
  · obtain ⟨hA_ep, hA_ord, hA_freq⟩ := hA_gen
      (by simpa [Int.cast_add] using hc_ne (k := n + 1) (by omega))
      (by simpa [Int.cast_sub] using hc_ne (k := n - 1) (by omega))
    obtain ⟨hB_ep, hB_ord, hB_freq⟩ := hB_gen
      (by simpa [Int.cast_add] using hc_ne (k := n + 1) (by omega))
    refine ⟨areDualExpPoly_of_pos_neg_real hf_ep.isExpPoly hA_ep.isExpPoly hf_ord hA_ord
      (fun w hw ↦ ⟨2, two_pos, by rw [hf_freq, Finset.mem_singleton] at hw; simp [hw]⟩)
      (fun lam hlam ↦ ?_),
      areDualExpPoly_of_pos_neg_real hf_ep.isExpPoly hB_ep.isExpPoly hf_ord hB_ord
      (fun w hw ↦ ⟨2, two_pos, by rw [hf_freq, Finset.mem_singleton] at hw; simp [hw]⟩)
      (fun lam hlam ↦ ?_)⟩
    · rw [hA_freq, Finset.mem_insert, Finset.mem_singleton] at hlam
      rcases hlam with rfl | rfl
      · exact ⟨(-(n + 1) : ℤ), Int.cast_pos.mpr (by omega), by push_cast; ring⟩
      · exact ⟨(-(n - 1) : ℤ), Int.cast_pos.mpr (by omega), by push_cast; ring⟩
    · rw [hB_freq, Finset.mem_singleton] at hlam; subst hlam
      exact ⟨(-(n + 1) : ℤ), Int.cast_pos.mpr (by omega), by push_cast; ring⟩
  · have hA_eq : (fun z : ℂ ↦ (-1 : ℂ) + (1 : ℂ) * Complex.exp ((-2 : ℂ) * z)) = A := by
      ext z; dsimp only [A, H]; rw [hn, Int.cast_neg, Int.cast_one, neg_one_mul,
        ← Complex.exp_add, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
        show -z + -z = (-2 : ℂ) * z by ring]; ring
    have hB_eq : B = (Polynomial.C (-2 : ℂ)).eval := by
      ext z; dsimp only [B, H]; rw [hn, Int.cast_neg, Int.cast_one, neg_one_mul, mul_assoc,
        ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, Polynomial.eval_C]
    obtain ⟨hA_ep, hA_ord, hA_freq⟩ :=
      hA_eq ▸ order_one_single_freq (c := -1) one_ne_zero (neg_ne_zero.mpr two_ne_zero)
    refine ⟨areDualExpPoly_of_pos_neg_real hf_ep.isExpPoly hA_ep.isExpPoly hf_ord hA_ord
      (fun w hw ↦ ⟨2, two_pos, by rw [hf_freq, Finset.mem_singleton] at hw; simp [hw]⟩)
      (fun lam hl ↦ ⟨2, two_pos, by rw [hA_freq, Finset.mem_singleton] at hl; simp [hl]⟩),
      fun hdual ↦ ?_⟩
    have hord_eq := (areDualExpPoly_def f B).mp hdual |>.2.2.2.1
    rw [hf_ord, hB_eq, exactExpOrder_polynomial_eval] at hord_eq; omega
  · obtain ⟨_, hA_ord, hA_freq⟩ := hA_gen (by simp [hn]) (by simp [hn])
    obtain ⟨_, hB_ord, hB_freq⟩ := hB_gen (by simp [hn])
    have hns : ¬ IsSimpleExpPoly A := not_isSimpleExpPoly_of_two_freqs ((n : ℂ) + 1) ((n : ℂ) - 1)
      hA_ord (hA_freq ▸ Finset.mem_insert_self _ _) (by rw [hA_freq]; simp)
      fun r hr hrel ↦ by have hre := congrArg Complex.re hrel; simp [hn] at hre; linarith
    refine ⟨hns, fun hd ↦ hns hd.isSimpleExpPoly_right,
      not_areDualExpPoly_of_mem_freq 2 ((n : ℂ) + 1) hf_ord hB_ord hf_mem
        (hB_freq ▸ Finset.mem_singleton_self _) fun r hr hrel ↦ ?_⟩
    have hre := congrArg Complex.re hrel; simp [hn] at hre; linarith
  · obtain ⟨_, hB_ord, hB_freq⟩ := hB_gen
      (by simpa [Int.cast_add] using hc_ne (k := n + 1) (by omega))
    have hA_mem : ((n : ℂ) + 1) ∈ expFreqSet 1 A ∧ exactExpOrder A = 1 := by
      rcases eq_or_lt_of_le hn with rfl | hgt
      · have hA1 : (fun z : ℂ ↦ (-1 : ℂ) + (1 : ℂ) * Complex.exp ((2 : ℂ) * z)) = A := by
          ext z; dsimp only [A, H]; simp only [Int.cast_one, one_mul]
          rw [← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
            show z + z = (2 : ℂ) * z by ring]; ring
        obtain ⟨_, hAo, hAf⟩ := hA1 ▸ order_one_single_freq (c := -1) one_ne_zero two_ne_zero
        exact ⟨by rw [hAf]; norm_num, hAo⟩
      · obtain ⟨_, hAo, hAf⟩ := hA_gen
          (by simpa [Int.cast_add] using hc_ne (k := n + 1) (by omega))
          (by simpa [Int.cast_sub] using hc_ne (k := n - 1) (by omega))
        exact ⟨hAf ▸ Finset.mem_insert_self _ _, hAo⟩
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : (0 : ℤ) < n + 1)
    exact ⟨not_areDualExpPoly_of_mem_freq 2 ((n : ℂ) + 1) hf_ord hA_mem.2 hf_mem hA_mem.1
        (fun r hr hrel ↦ by have hre := congrArg Complex.re hrel; simp at hre; linarith),
      not_areDualExpPoly_of_mem_freq 2 ((n : ℂ) + 1) hf_ord hB_ord hf_mem
        (hB_freq ▸ Finset.mem_singleton_self _)
        (fun r hr hrel ↦ by have hre := congrArg Complex.re hrel; simp at hre; linarith)⟩

/-- For `H(z) = exp(i z)`, `A(z) = exp((i + 1) z) + exp((i - 1) z) - 2` is not simple (hence not
dual to `f`), and `B(z) = -2 exp((i + 1) z)` is not dual to `f(z) = exp(2 z) + 1`. -/
theorem expTwoAddOne_duality_cexp_I :
    let H : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * z)
    let A : ℂ → ℂ := fun z ↦ H z * Complex.exp z + H z * Complex.exp (-z) - 2
    let B : ℂ → ℂ := fun z ↦ -2 * H z * Complex.exp z
    let f : ℂ → ℂ := fun z ↦ Complex.exp (2 * z) + 1
    IsSecondOrderLinearODESolution A B f ∧ ¬ IsSimpleExpPoly A ∧ ¬ AreDualExpPoly f A ∧
      ¬ AreDualExpPoly f B := by
  intro H A B f
  obtain ⟨_, hf_ord, hf_freq⟩ := expTwoAddOne_decomp
  obtain ⟨hA_gen, hB_gen⟩ := expTwoCoeff_cexp_mul Complex.I
  obtain ⟨_, hA_ord, hA_freq⟩ := hA_gen
    (fun h ↦ by have := congrArg Complex.im h; simp at this)
    (fun h ↦ by have := congrArg Complex.im h; simp at this)
  obtain ⟨_, hB_ord, hB_freq⟩ := hB_gen (fun h ↦ by have := congrArg Complex.im h; simp at this)
  have hns : ¬ IsSimpleExpPoly A :=
    not_isSimpleExpPoly_of_two_freqs (Complex.I + 1) (Complex.I - 1) hA_ord
      (hA_freq ▸ Finset.mem_insert_self _ _) (by rw [hA_freq]; simp)
      fun r hr hrel ↦ by have hre := congrArg Complex.re hrel; simp at hre; linarith
  exact ⟨expTwoAddOne_ode H, hns, fun hd ↦ hns hd.isSimpleExpPoly_right,
    not_areDualExpPoly_of_mem_freq 2 (Complex.I + 1) hf_ord hB_ord
      (hf_freq ▸ Finset.mem_singleton_self 2) (hB_freq ▸ Finset.mem_singleton_self _)
      fun r _ hrel ↦ by have him := congrArg Complex.im hrel; simp at him⟩

/-! ### 5. Logarithmic Derivatives of `F(z) exp(z^q)` and Airy Obstruction -/

private lemma deriv_mul_cexp_pow_pair {F : ℂ → ℂ} (hF : Differentiable ℂ F) (q : ℕ) (z : ℂ) :
    let f : ℂ → ℂ := fun w ↦ F w * Complex.exp (w ^ q)
    deriv f z = (deriv F z + (q : ℂ) * z ^ (q - 1) * F z) * Complex.exp (z ^ q) ∧
      deriv (deriv f) z =
        (deriv (deriv F) z + 2 * (q : ℂ) * z ^ (q - 1) * deriv F z +
          ((q : ℂ) * ((q - 1 : ℕ) : ℂ) * z ^ (q - 2) +
            (q : ℂ) ^ 2 * z ^ (2 * (q - 1))) * F z) * Complex.exp (z ^ q) := by
  intro f
  have hd1 : deriv f = fun w ↦ (deriv F w + (q : ℂ) * w ^ (q - 1) * F w) * Complex.exp (w ^ q) :=
    funext fun w ↦ by
      convert (((hF w).hasDerivAt).mul (hasDerivAt_cexp_pow q w)).deriv using 1; ring
  refine ⟨congr_fun hd1 z, ?_⟩
  rw [hd1]
  have hdF_diff : Differentiable ℂ (deriv F) := ContDiff.differentiable_deriv_two hF.contDiff
  have hd_in := (hdF_diff z).hasDerivAt.add
    (((hasDerivAt_pow (q - 1) z).const_mul (q : ℂ)).mul (hF z).hasDerivAt)
  have hd2 : HasDerivAt (fun w ↦ (deriv F w + (q : ℂ) * w ^ (q - 1) * F w) * Complex.exp (w ^ q))
      ((deriv (deriv F) z + ((q : ℂ) * (((q - 1 : ℕ) : ℂ) * z ^ (q - 2)) * F z +
          (q : ℂ) * z ^ (q - 1) * deriv F z)) * Complex.exp (z ^ q) +
        (deriv F z + (q : ℂ) * z ^ (q - 1) * F z) *
          ((q : ℂ) * z ^ (q - 1) * Complex.exp (z ^ q))) z :=
    hd_in.mul (hasDerivAt_cexp_pow q z)
  have hpow : z ^ (q - 1) * z ^ (q - 1) = z ^ (2 * (q - 1)) := by
    rw [← pow_add]; congr 1; omega
  rw [hd2.deriv]; linear_combination (q : ℂ) ^ 2 * F z * Complex.exp (z ^ q) * hpow

/-- First and second logarithmic derivative identities for `f(z) = F(z) exp(z^q)` wherever
`F z ≠ 0`. -/
theorem mul_cexp_pow_logDeriv_identities {F : ℂ → ℂ} (hF : Differentiable ℂ F) (q : ℕ) {z : ℂ}
    (hFz : F z ≠ 0) :
    let f : ℂ → ℂ := fun w ↦ F w * Complex.exp (w ^ q)
    deriv f z / f z = deriv F z / F z + (q : ℂ) * z ^ (q - 1) ∧
      deriv (deriv f) z / f z =
        deriv (deriv F) z / F z + 2 * (q : ℂ) * z ^ (q - 1) * (deriv f z / f z) +
          ((q : ℂ) * ((q - 1 : ℕ) : ℂ) * z ^ (q - 2) -
            (q : ℂ) ^ 2 * z ^ (2 * (q - 1))) := by
  intro f
  obtain ⟨hd1, hd2⟩ := deriv_mul_cexp_pow_pair hF q z
  have hexp_ne : Complex.exp (z ^ q) ≠ 0 := Complex.exp_ne_zero _
  have h1 : deriv f z / f z = deriv F z / F z + (q : ℂ) * z ^ (q - 1) := by
    dsimp only [f] at hd1 ⊢; rw [hd1]; field_simp [hFz, hexp_ne]
  refine ⟨h1, ?_⟩
  rw [h1]; dsimp only [f] at hd2 ⊢; rw [hd2]
  have hpow : z ^ (2 * (q - 1)) = z ^ (q - 1) * z ^ (q - 1) := by
    rw [← pow_add]; congr 1; omega
  field_simp [hFz, hexp_ne]; rw [hpow]; ring

private lemma expMultiplier_deriv_ne_zero_freq {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) {w : ℂ} (hw : w ≠ 0) (z : ℂ) :
    expMultiplier q (deriv f) w z =
      deriv (expMultiplier q f w) z + (q : ℂ) * w * z ^ (q - 1) * expMultiplier q f w z := by
  by_cases hmem : w ∈ expFreqSet q f
  · exact congr_fun (expMultiplier_deriv_of_mem hq hf hmem) z
  · have hM0 : expMultiplier q f w = 0 := by
      by_contra hne; exact hmem ((mem_expFreqSet_iff hq).mpr ⟨hw, hne⟩)
    have hnot_d : w ∉ expFreqSet q (deriv f) := by rwa [expFreqSet_deriv hq hf]
    have hMd0 : expMultiplier q (deriv f) w = 0 := by
      by_contra hne; exact hnot_d ((mem_expFreqSet_iff hq).mpr ⟨hw, hne⟩)
    have hd0 : deriv (0 : ℂ → ℂ) z = 0 := deriv_const z (0 : ℂ)
    rw [hM0, hMd0, hd0]; simp

private lemma eq_max_of_add_eq_two_max {W : Finset ℂ} {w₀ u v : ℂ}
    (hmax : ∀ x ∈ insert (0 : ℂ) W, Complex.normSq x ≤ Complex.normSq w₀)
    (hu : u ∈ insert (0 : ℂ) W) (hv : v ∈ insert (0 : ℂ) W) (hsum : u + v = 2 * w₀) :
    u = w₀ ∧ v = w₀ := by
  have hpar : Complex.normSq (u - v) + Complex.normSq (u + v) =
      2 * Complex.normSq u + 2 * Complex.normSq v := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im]; ring
  have h2sq : Complex.normSq (2 * w₀) = 4 * Complex.normSq w₀ := by
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
      Complex.im_ofNat]; ring
  rw [hsum, h2sq] at hpar
  have hdiff0 : Complex.normSq (u - v) = 0 :=
    le_antisymm (by linarith [hmax u hu, hmax v hv]) (Complex.normSq_nonneg _)
  have heq : u = v := sub_eq_zero.mp (Complex.normSq_eq_zero.mp hdiff0)
  have hu_eq : u = w₀ := mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    (by linear_combination hsum + heq)
  exact ⟨hu_eq, heq.symm.trans hu_eq⟩

private lemma notMem_expFreqSet_prod_sub_max {q : ℕ} (hq : 1 ≤ q) {W : Finset ℂ} {w₀ : ℂ}
    (hw₀ : w₀ ≠ 0) (hw₀W : w₀ ∈ W)
    (hmax : ∀ x ∈ insert (0 : ℂ) W, Complex.normSq x ≤ Complex.normSq w₀)
    {f g : ℂ → ℂ} (hf : IsExpPolyOfOrderLe q f) (hg : IsExpPolyOfOrderLe q g)
    (hfW : expFreqSet q f ⊆ W) (hgW : expFreqSet q g ⊆ W) :
    let R : ℂ → ℂ := fun z ↦ f z * g z -
      (expMultiplier q f w₀ z * expMultiplier q g w₀ z) * Complex.exp (2 * w₀ * z ^ q)
    IsExpPolyOfOrderLe q R ∧ 2 * w₀ ∉ expFreqSet q R := by
  classical
  intro R
  have hsplit : ∀ {h : ℂ → ℂ} (hh : IsExpPolyOfOrderLe q h) (hhW : expFreqSet q h ⊆ W),
      let rh : ℂ → ℂ := fun z ↦ h z - expMultiplier q h w₀ z * Complex.exp (w₀ * z ^ q)
      IsExpPolyOfOrderLe q rh ∧ expFreqSet q rh ⊆ W.erase w₀ := fun {h} hh hhW ↦ by
    intro rh
    let S := (expFreqSet q h).erase w₀
    have hsum : ∀ z : ℂ, rh z = expMultiplier q h 0 z +
        ∑ u ∈ S, expMultiplier q h u z * Complex.exp (u * z ^ q) := fun z ↦ by
      have htot := (sum_expMultiplier_mul_cexp q hh.isExpPoly z).symm
      dsimp only [rh, S]
      by_cases hm : w₀ ∈ expFreqSet q h
      · rw [← Finset.add_sum_erase _ _ hm] at htot; linear_combination htot
      · have h0 : expMultiplier q h w₀ = 0 := by
          by_contra hne; exact hm ((mem_expFreqSet_iff hq).mpr ⟨hw₀, hne⟩)
        rw [Finset.erase_eq_of_notMem hm, h0, Pi.zero_apply, zero_mul, sub_zero, htot]
    obtain ⟨hr_ep, hrf, -, -, -⟩ := eq_zero_and_expFreqSet_eq_of_sum_eq hq (f := rh)
      (fun h0 ↦ zero_notMem_expFreqSet q h (Finset.mem_of_mem_erase h0))
      (isExpPolyOfOrderLe_expMultiplier hq hh 0)
      (fun u _ ↦ isExpPolyOfOrderLe_expMultiplier hq hh u)
      (fun u hu ↦ ((mem_expFreqSet_iff hq).mp (Finset.mem_of_mem_erase hu)).2) hsum
    exact ⟨hr_ep, hrf.symm ▸ Finset.erase_subset_erase w₀ hhW⟩
  obtain ⟨hrf_ep, hrf_W⟩ := hsplit hf hfW
  obtain ⟨hrg_ep, hrg_W⟩ := hsplit hg hgW
  let tf : ℂ → ℂ := fun z ↦ expMultiplier q f w₀ z * Complex.exp (w₀ * z ^ q)
  have htf_ep : IsExpPolyOfOrderLe q tf :=
    ((isExpPolyOfOrderLe_expMultiplier hq hf w₀).mono (Nat.sub_le q 1)).mul
      (isExpPolyOfOrderLe_cexp_mul_pow w₀ le_rfl)
  have htf_W : expFreqSet q tf ⊆ W := by
    by_cases hM : expMultiplier q f w₀ = 0
    · have h0 : tf = 0 := funext fun z ↦ by simp [tf, hM]
      rw [h0, expFreqSet_zero]; exact Finset.empty_subset _
    · obtain ⟨-, hfreq, -, -, -⟩ := eq_zero_and_expFreqSet_eq_of_sum_eq hq (f := tf) (W := {w₀})
        (by simp [hw₀.symm]) (isExpPolyOfOrderLe_zero_fun (q - 1))
        (fun _ _ ↦ isExpPolyOfOrderLe_expMultiplier hq hf w₀) (fun _ _ ↦ hM)
        (fun z ↦ by dsimp only [tf]; simp)
      exact hfreq.symm ▸ Finset.singleton_subset_iff.mpr hw₀W
  have hR_eq : R = fun z ↦ tf z * (g z - expMultiplier q g w₀ z * Complex.exp (w₀ * z ^ q)) +
      (f z - expMultiplier q f w₀ z * Complex.exp (w₀ * z ^ q)) * g z := funext fun z ↦ by
    dsimp only [R, tf]
    have hexp : Complex.exp (w₀ * z ^ q) ^ 2 = Complex.exp (2 * w₀ * z ^ q) := by
      rw [sq, ← Complex.exp_add]; congr 1; ring
    rw [← hexp]; ring
  have hR_ep : IsExpPolyOfOrderLe q R := hR_eq ▸ (htf_ep.mul hrg_ep).add (hrf_ep.mul hg)
  have hno_er : ∀ {a b : ℂ → ℂ}, IsExpPolyOfOrderLe q a → IsExpPolyOfOrderLe q b →
      expFreqSet q a ⊆ W.erase w₀ → expFreqSet q b ⊆ W →
      2 * w₀ ∉ expFreqSet q (fun z ↦ a z * b z) := fun ha hb ha_er hbW hm ↦ by
    obtain ⟨u, hu, v, hv, huv⟩ := expFreqSet_mul_subset hq ha hb _ hm
    have hu_er := Finset.insert_subset_insert 0 ha_er hu
    have huW := Finset.insert_subset_insert 0 (Finset.erase_subset w₀ W) hu_er
    have hu_eq := (eq_max_of_add_eq_two_max hmax huW (Finset.insert_subset_insert 0 hbW hv)
      huv.symm).1
    subst hu_eq
    rcases Finset.mem_insert.mp hu_er with hw0 | hmem_er
    · exact hw₀ hw0
    · exact (Finset.mem_erase.mp hmem_er).1 rfl
  refine ⟨hR_ep, fun hmem ↦ ?_⟩
  rw [hR_eq] at hmem
  rcases Finset.mem_union.mp
      (expFreqSet_add_subset q (htf_ep.mul hrg_ep).isExpPoly (hrf_ep.mul hg).isExpPoly hmem) with
    h1 | h2
  · have hcomm : (fun z ↦ tf z * (g z - expMultiplier q g w₀ z * Complex.exp (w₀ * z ^ q))) =
        fun z ↦ (g z - expMultiplier q g w₀ z * Complex.exp (w₀ * z ^ q)) * tf z :=
      funext fun _ ↦ mul_comm _ _
    exact hno_er hrg_ep htf_ep hrg_W htf_W (hcomm ▸ h1)
  · exact hno_er hrf_ep hg hrf_W hgW h2

private lemma not_airy_riccati_of_isExpPolyOfOrderLe :
    ∀ (d : ℕ) {U V : ℂ → ℂ}, IsExpPolyOfOrderLe d U → IsExpPolyOfOrderLe d V → U ≠ 0 →
      (∀ z : ℂ, z * U z ^ 2 + U z * deriv V z - deriv U z * V z - V z ^ 2 = 0) → False
  | 0, U, V, hU, hV, hU_ne, hric => by
      obtain ⟨P, rfl⟩ := isExpPolyOfOrderLe_zero_iff_exists_polynomial.mp hU
      obtain ⟨Q, rfl⟩ := isExpPolyOfOrderLe_zero_iff_exists_polynomial.mp hV
      have hP : P ≠ 0 := fun h0 ↦ hU_ne (by ext x; simp [h0])
      let R : ℂ[X] := Polynomial.X * P ^ 2 - Q ^ 2 - (P.derivative * Q - P.derivative * 0 -
        P * Q.derivative)
      have hR_eval : (Polynomial.X * P ^ 2 - Q ^ 2 -
          (P.derivative * Q - P * Q.derivative)).eval = 0 := funext fun z ↦ by
        have hz := hric z; rw [(P.hasDerivAt z).deriv, (Q.hasDerivAt z).deriv] at hz
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Pi.zero_apply]; linear_combination hz
      have hR_single : Finsupp.single (0 : ℂ[X])
          (Polynomial.X * P ^ 2 - Q ^ 2 - (P.derivative * Q - P * Q.derivative)) = 0 := by
        rw [← expPolyCanonRepr_polynomial_eval, hR_eval, expPolyCanonRepr_zero]
      have heq_poly : Polynomial.X * P ^ 2 - Q ^ 2 = P.derivative * Q - P * Q.derivative :=
        sub_eq_zero.mp (by simpa using Finsupp.ext_iff.mp hR_single 0)
      have hXP2_ne : Polynomial.X * P ^ 2 ≠ 0 :=
        mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hP)
      rcases eq_or_ne Q 0 with rfl | hQ
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero,
          Polynomial.derivative_zero] at heq_poly
        exact hXP2_ne heq_poly
      · have hdXP2 : (Polynomial.X * P ^ 2).natDegree = 1 + 2 * P.natDegree := by
          rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hP),
            Polynomial.natDegree_X, Polynomial.natDegree_pow]
        have hd_lhs : (Polynomial.X * P ^ 2 - Q ^ 2).natDegree =
            max (1 + 2 * P.natDegree) (2 * Q.natDegree) := by
          rw [sub_eq_add_neg]
          have hneg : (-Q ^ 2).natDegree = 2 * Q.natDegree := by
            rw [Polynomial.natDegree_neg, Polynomial.natDegree_pow]
          rcases lt_or_gt_of_ne (by omega : 1 + 2 * P.natDegree ≠ 2 * Q.natDegree) with hlt | hgt
          · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hneg]; omega
          · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hdXP2]; omega
        have hd_der_le : ∀ S : ℂ[X], S.derivative.natDegree ≤ S.natDegree := fun S ↦ by
          rcases eq_or_ne S.natDegree 0 with h0 | hpos
          · nth_rw 1 [Polynomial.eq_C_of_natDegree_eq_zero h0]; simp
          · exact (Polynomial.natDegree_derivative_lt hpos).le
        have hd_rhs : (P.derivative * Q - P * Q.derivative).natDegree ≤
            P.natDegree + Q.natDegree := by
          rw [sub_eq_add_neg]
          refine (Polynomial.natDegree_add_le _ _).trans ?_
          rw [Polynomial.natDegree_neg, max_le_iff]
          exact ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right (hd_der_le P) _),
            Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left (hd_der_le Q) _)⟩
        have hd_eq := congrArg Polynomial.natDegree heq_poly
        rw [hd_lhs] at hd_eq; omega
  | d + 1, U, V, hU, hV, hU_ne, hric => by
      let q := d + 1
      have hq : 1 ≤ q := by omega
      let W : Finset ℂ := expFreqSet q U ∪ expFreqSet q V
      by_cases hW : W.Nonempty
      · obtain ⟨w₀, hw₀W, hw₀_sup⟩ := Finset.exists_mem_eq_sup' hW Complex.normSq
        have hw₀_ne : w₀ ≠ 0 := by
          rcases Finset.mem_union.mp hw₀W with h1 | h2
          · exact fun h0 ↦ zero_notMem_expFreqSet q U (h0 ▸ h1)
          · exact fun h0 ↦ zero_notMem_expFreqSet q V (h0 ▸ h2)
        have hmax : ∀ x ∈ insert (0 : ℂ) W, Complex.normSq x ≤ Complex.normSq w₀ := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hxW
          · simp [Complex.normSq_nonneg]
          · rw [← hw₀_sup]; exact Finset.le_sup' Complex.normSq hxW
        have h2w₀ : (2 : ℂ) * w₀ ≠ 0 := mul_ne_zero two_ne_zero hw₀_ne
        let u₀ := expMultiplier q U w₀
        let v₀ := expMultiplier q V w₀
        have hu₀_ep : IsExpPolyOfOrderLe d u₀ := isExpPolyOfOrderLe_expMultiplier hq hU w₀
        have hv₀_ep : IsExpPolyOfOrderLe d v₀ := isExpPolyOfOrderLe_expMultiplier hq hV w₀
        have hdU_W : expFreqSet q (deriv U) ⊆ W := by
          rw [expFreqSet_deriv hq hU]; exact Finset.subset_union_left
        have hdV_W : expFreqSet q (deriv V) ⊆ W := by
          rw [expFreqSet_deriv hq hV]; exact Finset.subset_union_right
        obtain ⟨hR₁_ep, hR₁_not⟩ := notMem_expFreqSet_prod_sub_max hq hw₀_ne hw₀W hmax hU hU
          Finset.subset_union_left Finset.subset_union_left
        obtain ⟨hR₂_ep, hR₂_not⟩ := notMem_expFreqSet_prod_sub_max hq hw₀_ne hw₀W hmax hU hV.deriv
          Finset.subset_union_left hdV_W
        obtain ⟨hR₃_ep, hR₃_not⟩ := notMem_expFreqSet_prod_sub_max hq hw₀_ne hw₀W hmax hU.deriv hV
          hdU_W Finset.subset_union_right
        obtain ⟨hR₄_ep, hR₄_not⟩ := notMem_expFreqSet_prod_sub_max hq hw₀_ne hw₀W hmax hV hV
          Finset.subset_union_right Finset.subset_union_right
        have hx_ep : IsExpPolyOfOrderLe q (fun z : ℂ ↦ z) :=
          (isExpPolyOfOrderLe_polynomial_eval q Polynomial.X).congr fun _ ↦ by simp
        have hxR₁_ep := hx_ep.mul hR₁_ep
        have hxR₁_not : 2 * w₀ ∉ expFreqSet q (fun z ↦ z * (U z * U z -
            (u₀ z * u₀ z) * Complex.exp (2 * w₀ * z ^ q))) := fun hm ↦ by
          obtain ⟨u, hu, v, hv, huv⟩ := expFreqSet_mul_subset hq hx_ep hR₁_ep _ hm
          have hxf : expFreqSet q (fun z : ℂ ↦ z) = ∅ :=
            expFreqSet_eq_empty_of_isExpPolyOfOrderLe_pred hq
              ((isExpPolyOfOrderLe_polynomial_eval (q - 1) Polynomial.X).congr fun _ ↦ by simp)
          simp only [hxf, Finset.notMem_empty, Finset.mem_insert, or_false] at hu
          rw [hu, zero_add] at huv
          rcases Finset.mem_insert.mp hv with rfl | hvR
          · exact h2w₀ huv
          · exact hR₁_not (huv ▸ hvR)
        let K : ℂ → ℂ := fun z ↦
          z * u₀ z ^ 2 + u₀ z * deriv v₀ z - deriv u₀ z * v₀ z - v₀ z ^ 2
        have hK_ep : IsExpPolyOfOrderLe d K := by
          have hzd : IsExpPolyOfOrderLe d (fun z : ℂ ↦ z) :=
            (isExpPolyOfOrderLe_polynomial_eval d Polynomial.X).congr fun _ ↦ by simp
          exact (((hzd.mul (hu₀_ep.pow 2)).add (hu₀_ep.mul hv₀_ep.deriv)).sub
            (hu₀_ep.deriv.mul hv₀_ep)).sub (hv₀_ep.pow 2)
        let Rtot : ℂ → ℂ := fun z ↦
          z * (U z * U z - (u₀ z * u₀ z) * Complex.exp (2 * w₀ * z ^ q)) +
            (U z * deriv V z - (u₀ z * expMultiplier q (deriv V) w₀ z) *
              Complex.exp (2 * w₀ * z ^ q)) -
            (deriv U z * V z - (expMultiplier q (deriv U) w₀ z * v₀ z) *
              Complex.exp (2 * w₀ * z ^ q)) -
            (V z * V z - (v₀ z * v₀ z) * Complex.exp (2 * w₀ * z ^ q))
        have hRtot_not : 2 * w₀ ∉ expFreqSet q Rtot := fun hm ↦ by
          have h12 := expFreqSet_add_subset q hxR₁_ep.isExpPoly hR₂_ep.isExpPoly
          have h123 := expFreqSet_sub_subset q (hxR₁_ep.add hR₂_ep).isExpPoly hR₃_ep.isExpPoly
          rcases Finset.mem_union.mp (expFreqSet_sub_subset q
            ((hxR₁_ep.add hR₂_ep).sub hR₃_ep).isExpPoly hR₄_ep.isExpPoly hm) with hm3 | hm4
          · rcases Finset.mem_union.mp (h123 hm3) with hm2 | hm3'
            · rcases Finset.mem_union.mp (h12 hm2) with hm1 | hm2'
              · exact hxR₁_not hm1
              · exact hR₂_not hm2'
            · exact hR₃_not hm3'
          · exact hR₄_not hm4
        have hRtot_eq : ∀ z : ℂ, Rtot z = -K z * Complex.exp (2 * w₀ * z ^ q) := fun z ↦ by
          have hz := hric z; dsimp only [Rtot, K, u₀, v₀]
          rw [expMultiplier_deriv_ne_zero_freq hq hV hw₀_ne z,
            expMultiplier_deriv_ne_zero_freq hq hU hw₀_ne z]
          linear_combination hz
        have hK0 : K = 0 := by
          by_contra hK_ne
          obtain ⟨-, hfreq, -, -, -⟩ := eq_zero_and_expFreqSet_eq_of_sum_eq hq (f := Rtot)
            (W := {2 * w₀}) (by simp [h2w₀.symm]) (isExpPolyOfOrderLe_zero_fun d)
            (fun _ _ ↦ hK_ep.neg) (fun _ _ ↦ neg_ne_zero.mpr hK_ne)
            (fun z ↦ by rw [hRtot_eq z]; simp)
          exact hRtot_not (hfreq ▸ Finset.mem_singleton_self _)
        have hric_u₀ : ∀ z : ℂ,
            z * u₀ z ^ 2 + u₀ z * deriv v₀ z - deriv u₀ z * v₀ z - v₀ z ^ 2 = 0 :=
          fun z ↦ congr_fun hK0 z
        have hu₀_ne : u₀ ≠ 0 := fun hu0 ↦ by
          have hv0 : v₀ = 0 := funext fun z ↦ by
            have hz := hric_u₀ z
            have hdu0 : deriv (0 : ℂ → ℂ) z = 0 := deriv_const z (0 : ℂ)
            rw [hu0, hdu0] at hz; simp only [Pi.zero_apply] at hz
            exact eq_zero_of_pow_eq_zero (n := 2) (by linear_combination -hz)
          rcases Finset.mem_union.mp hw₀W with hU_mem | hV_mem
          · exact ((mem_expFreqSet_iff hq).mp hU_mem).2 hu0
          · exact ((mem_expFreqSet_iff hq).mp hV_mem).2 hv0
        exact not_airy_riccati_of_isExpPolyOfOrderLe d hu₀_ep hv₀_ep hu₀_ne hric_u₀
      · rw [Finset.not_nonempty_iff_eq_empty] at hW
        have hdrop : ∀ {H : ℂ → ℂ}, IsExpPolyOfOrderLe q H → expFreqSet q H = ∅ →
            IsExpPolyOfOrderLe d H := fun {H} hH hHf ↦ by
          have hle := exactExpOrder_le_of_isExpPolyOfOrderLe hH
          have hne : exactExpOrder H ≠ q := fun heq ↦ by
            rcases (exactExpOrder_eq_iff hH).mp heq with h0 | hne_f
            · omega
            · rw [hHf] at hne_f; exact Finset.not_nonempty_empty hne_f
          exact (exactExpOrder_le_iff hH.isExpPoly).mp (by omega)
        exact not_airy_riccati_of_isExpPolyOfOrderLe d
          (hdrop hU (Finset.subset_empty.mp (hW ▸ Finset.subset_union_left)))
          (hdrop hV (Finset.subset_empty.mp (hW ▸ Finset.subset_union_right))) hU_ne hric

/-- Airy obstruction and polynomial rigidity: for any `q : ℕ` with `1 ≤ q`, any nonzero entire
Airy solution `F` (`F''(z) = z F(z)`), and any exponential polynomials `A, B`, the product
`f(z) = F(z) exp(z^q)` solves `f'' + A f' + B f = 0` if and only if `A` and `B` equal the unique
polynomial pair `A(z) = -2 q z^{q - 1}` and
`B(z) = -z - q(q - 1) z^{q - 2} + q^2 z^{2(q - 1)}`; in particular `A ≠ 0`, `exactExpOrder A = 0`,
and `exactExpOrder B = 0` (so neither `A` nor `B` can be simple or dual to `f`). -/
theorem airy_mul_cexp_pow_ode_iff_poly {q : ℕ} (hq : 1 ≤ q) {F : ℂ → ℂ}
    (hF_diff : Differentiable ℂ F) (hF_ne : F ≠ 0)
    (hF_airy : ∀ z : ℂ, deriv (deriv F) z = z * F z)
    {A B : ℂ → ℂ} (hA : IsExpPoly A) (hB : IsExpPoly B) :
    (IsSecondOrderLinearODESolution A B (fun z ↦ F z * Complex.exp (z ^ q)) ↔
      (A = fun z ↦ -2 * (q : ℂ) * z ^ (q - 1)) ∧
        B = fun z ↦ -z - (q : ℂ) * ((q - 1 : ℕ) : ℂ) * z ^ (q - 2) +
          (q : ℂ) ^ 2 * z ^ (2 * (q - 1))) ∧
    (IsSecondOrderLinearODESolution A B (fun z ↦ F z * Complex.exp (z ^ q)) →
      A ≠ 0 ∧ exactExpOrder A = 0 ∧ exactExpOrder B = 0 ∧
        ¬ IsSimpleExpPoly A ∧ ¬ IsSimpleExpPoly B) := by
  let A₀ : ℂ → ℂ := fun z ↦ -2 * (q : ℂ) * z ^ (q - 1)
  let B₀ : ℂ → ℂ := fun z ↦
    -z - (q : ℂ) * ((q - 1 : ℕ) : ℂ) * z ^ (q - 2) + (q : ℂ) ^ 2 * z ^ (2 * (q - 1))
  have hA₀_poly : A₀ = (Polynomial.C (-2 * (q : ℂ)) * Polynomial.X ^ (q - 1)).eval := by
    ext z; simp [A₀, mul_assoc]
  have hB₀_poly : B₀ = (-Polynomial.X -
      Polynomial.C ((q : ℂ) * ((q - 1 : ℕ) : ℂ)) * Polynomial.X ^ (q - 2) +
      Polynomial.C ((q : ℂ) ^ 2) * Polynomial.X ^ (2 * (q - 1))).eval := by
    ext z; simp [B₀, mul_assoc]
  have hiff : IsSecondOrderLinearODESolution A B (fun z ↦ F z * Complex.exp (z ^ q)) ↔
      A = A₀ ∧ B = B₀ := by
    constructor
    · intro hsol
      let U : ℂ → ℂ := fun z ↦ A z - A₀ z
      let V : ℂ → ℂ := fun z ↦ (q : ℂ) * z ^ (q - 1) * A z + B z + z +
        (q : ℂ) * ((q - 1 : ℕ) : ℂ) * z ^ (q - 2) + (q : ℂ) ^ 2 * z ^ (2 * (q - 1))
      have hU_ep : IsExpPoly U := hA.sub
        (hA₀_poly ▸ (isExpPolyOfOrderLe_polynomial_eval 0 _).isExpPoly)
      have hpoly1 : IsExpPoly (fun z : ℂ ↦ (q : ℂ) * z ^ (q - 1)) :=
        ((isExpPolyOfOrderLe_polynomial_eval 0
          (Polynomial.C (q : ℂ) * Polynomial.X ^ (q - 1))).congr fun _ ↦ by simp).isExpPoly
      have hpoly2 : IsExpPoly (fun z : ℂ ↦ z +
          (q : ℂ) * ((q - 1 : ℕ) : ℂ) * z ^ (q - 2) + (q : ℂ) ^ 2 * z ^ (2 * (q - 1))) :=
        ((isExpPolyOfOrderLe_polynomial_eval 0
          (Polynomial.X + Polynomial.C ((q : ℂ) * ((q - 1 : ℕ) : ℂ)) * Polynomial.X ^ (q - 2) +
            Polynomial.C ((q : ℂ) ^ 2) * Polynomial.X ^ (2 * (q - 1)))).congr
          fun _ ↦ by simp [mul_assoc]).isExpPoly
      have hV_ep : IsExpPoly V := (((hpoly1.mul hA).add hB).add hpoly2).congr fun _ ↦ by
        dsimp only [V]; ring
      have hrel1 : ∀ z : ℂ, U z * deriv F z + V z * F z = 0 := fun z ↦ by
        obtain ⟨hd1, hd2⟩ := deriv_mul_cexp_pow_pair hF_diff q z
        have hz := (isSecondOrderLinearODESolution_iff _ _ _).mp hsol z
        rw [hd1, hd2, hF_airy z] at hz
        have hmul : (U z * deriv F z + V z * F z) * Complex.exp (z ^ q) = 0 := by
          dsimp only [U, V, A₀]; linear_combination hz
        exact (mul_eq_zero.mp hmul).resolve_right (Complex.exp_ne_zero _)
      have hdF_diff : Differentiable ℂ (deriv F) :=
        ContDiff.differentiable_deriv_two hF_diff.contDiff
      have hrel2 : ∀ z : ℂ, (deriv U z + V z) * deriv F z + (z * U z + deriv V z) * F z = 0 :=
        fun z ↦ by
          have hd_sum : HasDerivAt (fun w ↦ U w * deriv F w + V w * F w)
              ((deriv U z * deriv F z + U z * deriv (deriv F) z) +
                (deriv V z * F z + V z * deriv F z)) z :=
            ((hU_ep.differentiable z).hasDerivAt.mul (hdF_diff z).hasDerivAt).add
              ((hV_ep.differentiable z).hasDerivAt.mul (hF_diff z).hasDerivAt)
          have hfn0 : (fun w ↦ U w * deriv F w + V w * F w) = 0 := funext hrel1
          rw [hfn0] at hd_sum
          have hd0 := hd_sum.unique (hasDerivAt_const z (0 : ℂ))
          rw [hF_airy z] at hd0; linear_combination hd0
      let G : ℂ → ℂ := fun z ↦ z * U z ^ 2 + U z * deriv V z - deriv U z * V z - V z ^ 2
      have hGF : ∀ z : ℂ, G z * F z = 0 := fun z ↦ by
        dsimp only [G]; linear_combination U z * hrel2 z - (deriv U z + V z) * hrel1 z
      have hG_diff : Differentiable ℂ G :=
        (((differentiable_id.mul (hU_ep.differentiable.pow 2)).add
          (hU_ep.differentiable.mul hV_ep.deriv.differentiable)).sub
          (hU_ep.deriv.differentiable.mul hV_ep.differentiable)).sub (hV_ep.differentiable.pow 2)
      have hG0 : ∀ z : ℂ, G z = 0 := by
        obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hF_ne
        have hev_zero : G =ᶠ[nhds z₀] 0 := by
          filter_upwards [(hF_diff z₀).continuousAt.eventually_ne hz₀] with w hw
          exact (mul_eq_zero.mp (hGF w)).resolve_right hw
        exact fun z ↦ (hG_diff.differentiableOn.analyticOnNhd isOpen_univ
          |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
          (mem_univ z₀) hev_zero (mem_univ z))
      have hU0 : U = 0 := by
        by_contra hU_ne
        exact not_airy_riccati_of_isExpPolyOfOrderLe (max (exactExpOrder U) (exactExpOrder V))
          ((isExpPolyOfOrderLe_exactExpOrder hU_ep).mono (le_max_left _ _))
          ((isExpPolyOfOrderLe_exactExpOrder hV_ep).mono (le_max_right _ _)) hU_ne hG0
      have hV0 : ∀ z : ℂ, V z = 0 := fun z ↦ by
        have hz := hG0 z
        have hdU0 : deriv (0 : ℂ → ℂ) z = 0 := deriv_const z (0 : ℂ)
        dsimp only [G] at hz; rw [hU0, hdU0] at hz; simp only [Pi.zero_apply] at hz
        exact eq_zero_of_pow_eq_zero (n := 2) (by linear_combination -hz)
      have hA_eq : A = A₀ := funext fun z ↦ sub_eq_zero.mp (congr_fun hU0 z)
      refine ⟨hA_eq, funext fun z ↦ ?_⟩
      have hv := hV0 z; dsimp only [V, B₀] at hv ⊢; rw [hA_eq] at hv; dsimp only [A₀] at hv
      have hpow : z ^ (q - 1) * z ^ (q - 1) = z ^ (2 * (q - 1)) := by
        rw [← pow_add]; congr 1; omega
      linear_combination hv + 2 * (q : ℂ) ^ 2 * hpow
    · rintro ⟨rfl, rfl⟩
      rw [isSecondOrderLinearODESolution_iff]; intro z
      obtain ⟨hd1, hd2⟩ := deriv_mul_cexp_pow_pair hF_diff q z
      rw [hd1, hd2, hF_airy z]; dsimp only [A₀, B₀]
      have hpow : z ^ (q - 1) * z ^ (q - 1) = z ^ (2 * (q - 1)) := by
        rw [← pow_add]; congr 1; omega
      linear_combination -2 * (q : ℂ) ^ 2 * F z * Complex.exp (z ^ q) * hpow
  refine ⟨hiff, fun hsol ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := hiff.mp hsol
  have hA₀_ne : A₀ ≠ 0 := fun h0 ↦ by
    have hv := congr_fun h0 1
    simp only [A₀, one_pow, mul_one, Pi.zero_apply, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, false_or, Nat.cast_eq_zero] at hv; omega
  have hordA : exactExpOrder A₀ = 0 := by rw [hA₀_poly, exactExpOrder_polynomial_eval]
  have hordB : exactExpOrder B₀ = 0 := by rw [hB₀_poly, exactExpOrder_polynomial_eval]
  exact ⟨hA₀_ne, hordA, hordB, fun hs ↦ by have := hs.one_le_exactExpOrder; omega,
    fun hs ↦ by have := hs.one_le_exactExpOrder; omega⟩

end Papers.arxiv_2101_12473
