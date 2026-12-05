module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swaine Chen, Nico Temme, "A distribution
   function from population genetics statistics using Stirling numbers of the first kind:
   Asymptotics, inversion and numerical evaluation", arXiv:2111.11221,
   https://arxiv.org/abs/2111.11221, DOI: https://doi.org/10.1090/mcom/3711. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_11221.Monotonicity
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Reduced Incomplete-Beta Inversion and the Newton Iterative Scheme

This module formalizes the reduced regularized incomplete-beta inversion (``)
providing initial approximations `(x, τ₀)`, the Newton iteration scheme (``) for
solving $S'_{n,m}(\theta) = s$, and the exact derivative formula, recurrence relation, digamma
identities, strict derivative positivity, and initial values for $S'_{n,m}(\theta)$ and the
auxiliary derivative sum $\widehat{S}'_{n,m}(\theta)$ (``,
``–``) of Swaine L. Chen and Nico M. Temme (`arXiv:2111.11221v1`).

## Main declarations

* `Papers.arxiv_2111_11221.reducedBetaRootX` / `reducedTau0`: unique solution $x \in (0, 1)$ of
  $I_x(m, n - m + 1) = s$ and associated coordinate $\tau_0 = x / (1 - x)$.
* `Papers.arxiv_2111_11221.regularizedIncompleteBeta_reducedBetaRootX` /
  `reducedBetaRootX_eq_div_reducedTau0`: exact inversion, uniqueness on $(0, 1)$, and rational
  $\tau_0$-parametrization.
* `Papers.arxiv_2111_11221.stirlingSumSHat`: auxiliary derivative sum
  $\widehat{S}'_{n,m}(\theta)$.
* `Papers.arxiv_2111_11221.digamma_add_nat_eq_sum` / `hasDerivAt_inv_ascPochhammer`: digamma
  shift identity and reciprocal rising-Pochhammer derivative formulas.
* `Papers.arxiv_2111_11221.hasDerivAt_stirlingSumS` / `deriv_stirlingSumS` /
  `deriv_stirlingSumS_pos`: exact derivative of $S'_{n,m}(\theta)$ and strict positivity for
  $2 \le m \le n$ and $\theta > 0$.
* `Papers.arxiv_2111_11221.stirlingSumSHat_rec` / `stirlingSumSHat_init_values`: three-term
  inhomogeneous recurrence and initial values for $\widehat{S}'_{n,m}(\theta)$.
* `Papers.arxiv_2111_11221.newtonStep` / `newtonIter` / `newtonStep_fixedPoint_iff`: Newton
  step, iterate sequence, and exact fixed-point characterization on $(0, \infty)$.

## Source correspondence

* `SumAsy02-Rev.tex`, ``, ``,
  ``, ``–`` (`arXiv:2111.11221v1`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_11221

open Filter Polynomial Topology

/-! ### Reduced incomplete-beta inversion -/

/-- Root `x ∈ (0, 1)` solving the reduced regularized incomplete-beta equation
`I_x(m, n - m + 1) = s` (``). -/
def reducedBetaRootX (n m : ℕ) (s : ℝ) : ℝ :=
  TauCeti.inverseRegularizedIncompleteBeta m ((n : ℝ) - m + 1) s

theorem reducedBetaRootX_def (n m : ℕ) (s : ℝ) :
    reducedBetaRootX n m s =
      TauCeti.inverseRegularizedIncompleteBeta m ((n : ℝ) - m + 1) s := by rfl

/-- Reduced saddle-point parameter `τ₀ = x / (1 - x)` associated with the incomplete-beta root
`x = reducedBetaRootX n m s` (``). -/
def reducedTau0 (n m : ℕ) (s : ℝ) : ℝ :=
  reducedBetaRootX n m s / (1 - reducedBetaRootX n m s)

theorem reducedTau0_def (n m : ℕ) (s : ℝ) :
    reducedTau0 n m s = reducedBetaRootX n m s / (1 - reducedBetaRootX n m s) := by rfl

private lemma cast_pos_of_one_le {m : ℕ} (hm : 1 ≤ m) : 0 < (m : ℝ) :=
  Nat.cast_pos.mpr (by omega)

private lemma sub_add_one_pos_of_le {n m : ℕ} (hmn : m ≤ n) : 0 < (n : ℝ) - m + 1 := by
  have hle : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  linarith

/-- Interior membership `reducedBetaRootX n m s ∈ (0, 1)` for `1 ≤ m ≤ n` and `s ∈ (0, 1)`
(``). -/
theorem reducedBetaRootX_mem_Ioo {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    reducedBetaRootX n m s ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [reducedBetaRootX_def]
  exact TauCeti.inverseRegularizedIncompleteBeta_mem_Ioo
    (cast_pos_of_one_le hm) (sub_add_one_pos_of_le hmn) hs.1 hs.2

/-- Exact reduced incomplete-beta inversion identity
`I_{reducedBetaRootX n m s}(m, n - m + 1) = s` for `1 ≤ m ≤ n` and `s ∈ (0, 1)`
(``). -/
@[simp]
theorem regularizedIncompleteBeta_reducedBetaRootX {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    TauCeti.regularizedIncompleteBeta m ((n : ℝ) - m + 1) (reducedBetaRootX n m s) = s := by
  rw [reducedBetaRootX_def]
  exact TauCeti.regularizedIncompleteBeta_inverse
    (cast_pos_of_one_le hm) (sub_add_one_pos_of_le hmn) hs.1 hs.2

/-- Uniqueness characterization of `reducedBetaRootX n m s` as the sole solution of
`I_x(m, n - m + 1) = s` in `(0, 1)` for `1 ≤ m ≤ n` and `s ∈ (0, 1)` (``). -/
theorem regularizedIncompleteBeta_eq_iff_eq_reducedBetaRootX {n m : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    TauCeti.regularizedIncompleteBeta m ((n : ℝ) - m + 1) x = s ↔
      x = reducedBetaRootX n m s := by
  constructor
  · intro h
    rw [reducedBetaRootX_def, ← h,
      TauCeti.inverseRegularizedIncompleteBeta_regularizedIncompleteBeta
        (cast_pos_of_one_le hm) (sub_add_one_pos_of_le hmn) hx.1 hx.2]
  · rintro rfl
    exact regularizedIncompleteBeta_reducedBetaRootX hm hmn hs

/-- Existence and uniqueness of `x ∈ (0, 1)` solving `I_x(m, n - m + 1) = s` for `1 ≤ m ≤ n` and
`s ∈ (0, 1)` (``). -/
theorem existsUnique_reducedBetaRootX {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 ∧
      TauCeti.regularizedIncompleteBeta m ((n : ℝ) - m + 1) x = s :=
  TauCeti.exists_unique_regularizedIncompleteBeta_eq
    (cast_pos_of_one_le hm) (sub_add_one_pos_of_le hmn) hs.1 hs.2

/-- Strict positivity `0 < reducedTau0 n m s` for `1 ≤ m ≤ n` and `s ∈ (0, 1)`
(``). -/
theorem reducedTau0_pos {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < reducedTau0 n m s := by
  have hx := reducedBetaRootX_mem_Ioo hm hmn hs
  rw [reducedTau0_def]
  exact div_pos hx.1 (sub_pos.mpr hx.2)

/-- Rational parametrization `x = τ₀ / (1 + τ₀)` and `1 - x = 1 / (1 + τ₀)` relating
`reducedBetaRootX n m s` and `reducedTau0 n m s` for `1 ≤ m ≤ n` and `s ∈ (0, 1)`
(``). -/
theorem reducedBetaRootX_eq_div_reducedTau0 {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    reducedBetaRootX n m s = reducedTau0 n m s / (1 + reducedTau0 n m s) ∧
      1 - reducedBetaRootX n m s = 1 / (1 + reducedTau0 n m s) := by
  have hx := reducedBetaRootX_mem_Ioo hm hmn hs
  have h1x : 1 - reducedBetaRootX n m s ≠ 0 := (sub_pos.mpr hx.2).ne'
  have h1t : 1 + reducedTau0 n m s ≠ 0 := by
    have hpos := reducedTau0_pos hm hmn hs
    linarith
  rw [reducedTau0_def] at h1t ⊢
  constructor <;> field_simp <;> ring

/-! ### Auxiliary derivative sum `\widehat{S}'_{n,m}(θ)` -/

/-- Auxiliary derivative sum
`\widehat{S}'_{n,m}(θ) = (1 / (θ)_n) * ∑_{k=m}^n (-1)^{n-k} k S_n^{(k)} θ^{k-1}`
(``). -/
def stirlingSumSHat (n m : ℕ) (θ : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc m n,
    (-1 : ℝ) ^ (n - k) * (k : ℝ) * (Nat.signedStirlingFirst n k : ℝ) * θ ^ (k - 1)) /
    (ascPochhammer ℝ n).eval θ

theorem stirlingSumSHat_def (n m : ℕ) (θ : ℝ) :
    stirlingSumSHat n m θ =
      (∑ k ∈ Finset.Icc m n,
        (-1 : ℝ) ^ (n - k) * (k : ℝ) * (Nat.signedStirlingFirst n k : ℝ) * θ ^ (k - 1)) /
        (ascPochhammer ℝ n).eval θ := by rfl

/-- Unsigned-Stirling representation
`\widehat{S}'_{n,m}(θ) = (∑_{k=m}^n k c(n, k) θ^{k-1}) / (θ)_n` (``). -/
theorem stirlingSumSHat_eq_sum_stirlingFirst (n m : ℕ) (θ : ℝ) :
    stirlingSumSHat n m θ =
      (∑ k ∈ Finset.Icc m n, (k : ℝ) * (Nat.stirlingFirst n k : ℝ) * θ ^ (k - 1)) /
        (ascPochhammer ℝ n).eval θ := by
  rw [stirlingSumSHat_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  linear_combination (k : ℝ) * θ ^ (k - 1) * neg_one_pow_mul_signedStirlingFirst (R := ℝ) n k

/-! ### Derivative of `S'_{n,m}(θ)`, recurrence, and initial values -/

private lemma ne_neg_nat_of_pos {z : ℝ} (hz : 0 < z) (m : ℕ) : z ≠ -(m : ℝ) := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

private lemma hasDerivAt_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (f' : ι → ℝ) {x : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun y : ℝ ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Digamma finite-shift identity `ψ(z + n) = ψ(z) + ∑_{k=0}^{n-1} 1 / (k + z)` for `z > 0`
(``). -/
theorem digamma_add_nat_eq_sum {z : ℝ} (hz : 0 < z) (n : ℕ) :
    Real.digamma (z + n) = Real.digamma z + ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + z) := by
  rw [Real.digamma_apply_add_nat (ne_neg_nat_of_pos hz) n]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_div, add_comm]

/-- Gamma-quotient derivative representation of `d/dθ (1 / (θ)_n)` on `θ > 0`
(``). -/
theorem hasDerivAt_inv_ascPochhammer_gamma (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (fun x : ℝ ↦ 1 / (ascPochhammer ℝ n).eval x)
      (deriv Real.Gamma θ / Real.Gamma (θ + n) -
        Real.Gamma θ * deriv Real.Gamma (θ + n) / Real.Gamma (θ + n) ^ 2) θ := by
  have hθn : 0 < θ + (n : ℝ) := by positivity
  have hΓn_ne : Real.Gamma (θ + (n : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hθn).ne'
  have hdΓ : HasDerivAt Real.Gamma (deriv Real.Gamma θ) θ :=
    (Real.differentiableAt_Gamma (ne_neg_nat_of_pos hθ)).hasDerivAt
  have hdΓn : HasDerivAt (fun x : ℝ ↦ Real.Gamma (x + (n : ℝ)))
      (deriv Real.Gamma (θ + (n : ℝ))) θ := by
    have h1 := ((Real.differentiableAt_Gamma (ne_neg_nat_of_pos hθn)).hasDerivAt).comp θ
      ((hasDerivAt_id θ).add_const (n : ℝ))
    rwa [mul_one] at h1
  have hquot := hdΓ.div hdΓn hΓn_ne
  have heq_val :
      (deriv Real.Gamma θ * Real.Gamma (θ + (n : ℝ)) -
          Real.Gamma θ * deriv Real.Gamma (θ + (n : ℝ))) / Real.Gamma (θ + (n : ℝ)) ^ 2 =
        deriv Real.Gamma θ / Real.Gamma (θ + (n : ℝ)) -
          Real.Gamma θ * deriv Real.Gamma (θ + (n : ℝ)) / Real.Gamma (θ + (n : ℝ)) ^ 2 := by
    field_simp
  rw [heq_val] at hquot
  refine hquot.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hθ] with x hx
  rw [(ascPochhammer_eval_eq_prod_and_gamma n hx).2, one_div_div]
  rfl

/-- Digamma and harmonic-sum derivative representations of `x ↦ 1 / (x)_n` for `θ > 0`
(``, ``). -/
theorem hasDerivAt_inv_ascPochhammer (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (fun x : ℝ ↦ 1 / (ascPochhammer ℝ n).eval x)
        ((Real.digamma θ - Real.digamma (θ + n)) / (ascPochhammer ℝ n).eval θ) θ ∧
      HasDerivAt (fun x : ℝ ↦ 1 / (ascPochhammer ℝ n).eval x)
        (-(∑ k ∈ Finset.range n, 1 / ((k : ℝ) + θ)) / (ascPochhammer ℝ n).eval θ) θ := by
  have hθn : 0 < θ + (n : ℝ) := by positivity
  have hΓ_ne : Real.Gamma θ ≠ 0 := (Real.Gamma_pos_of_pos hθ).ne'
  have hΓn_ne : Real.Gamma (θ + (n : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hθn).ne'
  have hψ0 : deriv Real.Gamma θ = Real.digamma θ * Real.Gamma θ := by
    have h := congr_fun Real.digamma_def θ
    rw [logDeriv_apply] at h
    exact (eq_div_iff hΓ_ne).mp h |>.symm
  have hψn : deriv Real.Gamma (θ + (n : ℝ)) =
      Real.digamma (θ + (n : ℝ)) * Real.Gamma (θ + (n : ℝ)) := by
    have h := congr_fun Real.digamma_def (θ + (n : ℝ))
    rw [logDeriv_apply] at h
    exact (eq_div_iff hΓn_ne).mp h |>.symm
  have hfirst : HasDerivAt (fun x : ℝ ↦ 1 / (ascPochhammer ℝ n).eval x)
      ((Real.digamma θ - Real.digamma (θ + n)) / (ascPochhammer ℝ n).eval θ) θ := by
    convert hasDerivAt_inv_ascPochhammer_gamma n hθ using 1
    rw [(ascPochhammer_eval_eq_prod_and_gamma n hθ).2, hψ0, hψn]
    field_simp
  refine ⟨hfirst, ?_⟩
  convert hfirst using 1
  rw [digamma_add_nat_eq_sum hθ n]
  ring

/-- Exact `HasDerivAt` formula for `stirlingSumS n m` at `θ > 0` (``,
``). -/
theorem hasDerivAt_stirlingSumS (n m : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (stirlingSumS n m)
      (-stirlingSumS n m θ * (∑ k ∈ Finset.range n, 1 / ((k : ℝ) + θ)) +
        stirlingSumSHat n m θ) θ := by
  have hfun : stirlingSumS n m =
      ((fun x : ℝ ↦ ∑ k ∈ Finset.Icc m n, (Nat.stirlingFirst n k : ℝ) * x ^ k) *
        fun x : ℝ ↦ 1 / (ascPochhammer ℝ n).eval x) := by
    ext x
    rw [Pi.mul_apply, stirlingSumS_eq_sum_stirlingFirst, div_eq_mul_one_div]
  have hnum : HasDerivAt
      (fun x : ℝ ↦ ∑ k ∈ Finset.Icc m n, (Nat.stirlingFirst n k : ℝ) * x ^ k)
      (∑ k ∈ Finset.Icc m n, (k : ℝ) * (Nat.stirlingFirst n k : ℝ) * θ ^ (k - 1)) θ := by
    refine hasDerivAt_finset_sum_real _ _ _ fun k _ ↦ ?_
    convert (hasDerivAt_pow k θ).const_mul (Nat.stirlingFirst n k : ℝ) using 1
    ring
  have hprod := hnum.mul (hasDerivAt_inv_ascPochhammer n hθ).2
  rw [← hfun] at hprod
  convert hprod using 1
  rw [stirlingSumS_eq_sum_stirlingFirst, stirlingSumSHat_eq_sum_stirlingFirst]
  ring

/-- Derivative identity
`d/dθ S'_{n,m}(θ) = -S'_{n,m}(θ) ∑_{k=0}^{n-1} 1 / (k + θ) + \widehat{S}'_{n,m}(θ)` for `θ > 0`
(``, ``). -/
theorem deriv_stirlingSumS (n m : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    deriv (stirlingSumS n m) θ =
      -stirlingSumS n m θ * (∑ k ∈ Finset.range n, 1 / ((k : ℝ) + θ)) +
        stirlingSumSHat n m θ :=
  (hasDerivAt_stirlingSumS n m hθ).deriv

/-- Strict positivity `0 < deriv (stirlingSumS n m) θ` on `θ > 0` for `2 ≤ m ≤ n`. -/
theorem deriv_stirlingSumS_pos {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) {θ : ℝ} (hθ : 0 < θ) :
    0 < deriv (stirlingSumS n m) θ := by
  set A : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.Icc m n, (Nat.stirlingFirst n k : ℝ) * x ^ (k - m)
  set B : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.Ico 1 m, (Nat.stirlingFirst n k : ℝ) * (x ^ (m - k))⁻¹
  have hA_pos : 0 < A θ := by
    refine Finset.sum_pos' (fun k _ ↦ by positivity) ⟨n, Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩, ?_⟩
    rw [Nat.stirlingFirst_self, Nat.cast_one, one_mul]
    exact pow_pos hθ (n - m)
  have hB_pos : 0 < B θ := by
    refine Finset.sum_pos' (fun k _ ↦ by positivity) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hm⟩, ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    rw [Nat.stirlingFirst_one_right]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos d)) (inv_pos.mpr (pow_pos hθ (m - 1)))
  set A' : ℝ := ∑ k ∈ Finset.Icc m n,
    (Nat.stirlingFirst n k : ℝ) * (((k - m : ℕ) : ℝ) * θ ^ (k - m - 1))
  set B' : ℝ := ∑ k ∈ Finset.Ico 1 m,
    (Nat.stirlingFirst n k : ℝ) *
      (-(((m - k : ℕ) : ℝ) * θ ^ (m - k - 1)) / (θ ^ (m - k)) ^ 2)
  have hdA : HasDerivAt A A' θ :=
    hasDerivAt_finset_sum_real _ _ _ fun k _ ↦
      (hasDerivAt_pow (k - m) θ).const_mul (Nat.stirlingFirst n k : ℝ)
  have hdB : HasDerivAt B B' θ :=
    hasDerivAt_finset_sum_real _ _ _ fun k _ ↦
      ((hasDerivAt_pow (m - k) θ).inv (pow_ne_zero (m - k) hθ.ne')).const_mul
        (Nat.stirlingFirst n k : ℝ)
  have hA'_nn : 0 ≤ A' := Finset.sum_nonneg fun k _ ↦ by positivity
  have hB'_neg : B' < 0 := by
    refine Finset.sum_neg' (fun k _ ↦ ?_) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hm⟩, ?_⟩
    · exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      rw [Nat.stirlingFirst_one_right]
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      refine mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.factorial_pos d)) ?_
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hm1_pos (pow_pos hθ _)))
        (sq_pos_of_pos (pow_pos hθ _))
  have hAB_ne : A θ + B θ ≠ 0 := (add_pos hA_pos hB_pos).ne'
  have hquot : HasDerivAt (stirlingSumS n m)
      ((A' * (A θ + B θ) - A θ * (A' + B')) / (A θ + B θ) ^ 2) θ := by
    refine (hdA.div (hdA.add hdB) hAB_ne).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hθ] with x hx
    rw [Set.mem_Ioi] at hx
    have hxm : x ^ m ≠ 0 := pow_ne_zero m hx.ne'
    have hA_mul : x ^ m * A x = ∑ k ∈ Finset.Icc m n, (Nat.stirlingFirst n k : ℝ) * x ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hk.1]
    have hB_mul : x ^ m * B x = ∑ k ∈ Finset.range m, (Nat.stirlingFirst n k : ℝ) * x ^ k := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp), Nat.stirlingFirst_succ_zero,
        Nat.cast_zero, zero_mul, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hpow : x ^ m * (x ^ (m - k))⁻¹ = x ^ k := by
        rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero (m - k) hx.ne'), ← pow_add,
          Nat.add_sub_of_le hk.2.le]
      rw [mul_left_comm, hpow]
    have hpoch := sum_range_add_sum_Icc_stirlingFirst n m x
    rw [stirlingSumS_eq_sum_stirlingFirst, ← hpoch, ← hA_mul, ← hB_mul, ← mul_add,
      Pi.div_apply, Pi.add_apply, add_comm (B x), mul_div_mul_left _ _ hxm]
  rw [hquot.deriv]
  refine div_pos ?_ (sq_pos_of_pos (add_pos hA_pos hB_pos))
  nlinarith

/-- Inhomogeneous recurrence relation
`(θ + n) \widehat{S}'_{n+1,m}(θ) = n \widehat{S}'_{n,m}(θ) + θ \widehat{S}'_{n,m-1}(θ) +
S'_{n,m-1}(θ)` for `1 ≤ m ≤ n` and `θ > 0` (``, ``). -/
theorem stirlingSumSHat_rec {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {θ : ℝ} (hθ : 0 < θ) :
    (θ + (n : ℝ)) * stirlingSumSHat (n + 1) m θ =
      (n : ℝ) * stirlingSumSHat n m θ + θ * stirlingSumSHat n (m - 1) θ +
        stirlingSumS n (m - 1) θ := by
  have hpoch : (ascPochhammer ℝ n).eval θ ≠ 0 := (ascPochhammer_pos n θ hθ).ne'
  have hθn : θ + (n : ℝ) ≠ 0 := by positivity
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  rw [stirlingSumSHat_eq_sum_stirlingFirst, stirlingSumSHat_eq_sum_stirlingFirst,
    stirlingSumSHat_eq_sum_stirlingFirst, stirlingSumS_eq_sum_stirlingFirst,
    ascPochhammer_succ_eval]
  have hmul : (θ + (n : ℝ)) *
      ((∑ k ∈ Finset.Icc (j + 1) (n + 1),
        (k : ℝ) * (Nat.stirlingFirst (n + 1) k : ℝ) * θ ^ (k - 1)) /
        ((ascPochhammer ℝ n).eval θ * (θ + (n : ℝ)))) =
      (∑ k ∈ Finset.Icc (j + 1) (n + 1),
        (k : ℝ) * (Nat.stirlingFirst (n + 1) k : ℝ) * θ ^ (k - 1)) /
        (ascPochhammer ℝ n).eval θ := by
    field_simp
  rw [hmul]
  have hsplit :
      (∑ k ∈ Finset.Icc (j + 1) (n + 1),
        (k : ℝ) * (Nat.stirlingFirst (n + 1) k : ℝ) * θ ^ (k - 1)) =
        (n : ℝ) * (∑ k ∈ Finset.Icc (j + 1) n,
          (k : ℝ) * (Nat.stirlingFirst n k : ℝ) * θ ^ (k - 1)) +
          θ * (∑ i ∈ Finset.Icc j n,
            (i : ℝ) * (Nat.stirlingFirst n i : ℝ) * θ ^ (i - 1)) +
          ∑ i ∈ Finset.Icc j n, (Nat.stirlingFirst n i : ℝ) * θ ^ i := by
    have hrec :
        (∑ k ∈ Finset.Icc (j + 1) (n + 1),
          (k : ℝ) * (Nat.stirlingFirst (n + 1) k : ℝ) * θ ^ (k - 1)) =
          (∑ k ∈ Finset.Icc (j + 1) (n + 1),
            (n : ℝ) * ((k : ℝ) * (Nat.stirlingFirst n k : ℝ) * θ ^ (k - 1))) +
            ∑ k ∈ Finset.Icc (j + 1) (n + 1),
              (k : ℝ) * (Nat.stirlingFirst n (k - 1) : ℝ) * θ ^ (k - 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
      rw [Nat.stirlingFirst_succ_left n k hk0]
      push_cast
      ring
    rw [hrec, add_assoc]
    congr 1
    · have htop : Finset.Icc (j + 1) (n + 1) = insert (n + 1) (Finset.Icc (j + 1) n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [htop, Finset.sum_insert (by simp),
        Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self n),
        Nat.cast_zero, mul_zero, zero_mul, mul_zero, zero_add, Finset.mul_sum]
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro i hi
        rw [Finset.mem_Icc] at hi
        exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
        simp only [Nat.add_sub_cancel]
        rcases i with _ | i
        · simp
        · simp only [Nat.add_sub_cancel, pow_succ]
          push_cast
          ring
  rw [hsplit]
  field_simp

/-- Initial values of `\widehat{S}'_{n,m}(θ)` for `0 ≤ m ≤ n ≤ 2` and `θ > 0`
(``). -/
theorem stirlingSumSHat_init_values {θ : ℝ} (hθ : 0 < θ) :
    stirlingSumSHat 0 0 θ = 0 ∧
      stirlingSumSHat 1 0 θ = 1 / θ ∧
      stirlingSumSHat 1 1 θ = 1 / θ ∧
      stirlingSumSHat 2 0 θ = (2 * θ + 1) / (θ * (θ + 1)) ∧
      stirlingSumSHat 2 1 θ = (2 * θ + 1) / (θ * (θ + 1)) ∧
      stirlingSumSHat 2 2 θ = 2 / (θ + 1) := by
  have hθ0 : θ ≠ 0 := hθ.ne'
  have hθ1 : θ + 1 ≠ 0 := by positivity
  have h01 : ∀ n : ℕ, stirlingSumSHat n 0 θ = stirlingSumSHat n 1 θ := fun n ↦ by
    rw [stirlingSumSHat_eq_sum_stirlingFirst, stirlingSumSHat_eq_sum_stirlingFirst]
    congr 1
    have hsplit : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp
  have h00 : stirlingSumSHat 0 0 θ = 0 := by
    rw [stirlingSumSHat_eq_sum_stirlingFirst, Finset.Icc_self, Finset.sum_singleton]
    simp
  have h11 : stirlingSumSHat 1 1 θ = 1 / θ := by
    rw [stirlingSumSHat_eq_sum_stirlingFirst, Finset.Icc_self, Finset.sum_singleton,
      ascPochhammer_one, eval_X, Nat.stirlingFirst_self]
    simp
  have h10 : stirlingSumSHat 1 0 θ = 1 / θ := (h01 1).trans h11
  have h21 : stirlingSumSHat 2 1 θ = (2 * θ + 1) / (θ * (θ + 1)) := by
    have hrec := stirlingSumSHat_rec (n := 1) (m := 1) le_rfl le_rfl hθ
    simp only [Nat.cast_one, one_mul, Nat.sub_self] at hrec
    rw [h11, h10, (stirlingSumS_init_values hθ).2.1] at hrec
    rw [eq_div_iff (mul_ne_zero hθ0 hθ1)]
    have hrec' : θ * ((θ + 1) * stirlingSumSHat 2 1 θ) = θ * (1 / θ + θ * (1 / θ) + 1) :=
      congr_arg (θ * ·) hrec
    have hrhs : θ * (1 / θ + θ * (1 / θ) + 1) = 2 * θ + 1 := by
      field_simp
      ring
    linarith
  have h20 : stirlingSumSHat 2 0 θ = (2 * θ + 1) / (θ * (θ + 1)) := (h01 2).trans h21
  have h22 : stirlingSumSHat 2 2 θ = 2 / (θ + 1) := by
    rw [stirlingSumSHat_eq_sum_stirlingFirst, Finset.Icc_self, Finset.sum_singleton,
      Nat.stirlingFirst_self, ascPochhammer_succ_eval, ascPochhammer_one, eval_X,
      show (2 : ℕ) - 1 = 1 by rfl, pow_one]
    push_cast
    field_simp
  exact ⟨h00, h10, h11, h20, h21, h22⟩

/-! ### Newton iteration scheme -/

/-- Single Newton update `θ ↦ θ - (S'_{n,m}(θ) - s) / (d/dθ S'_{n,m}(θ))` for solving
`S'_{n,m}(θ) = s` (``). -/
def newtonStep (n m : ℕ) (s θ : ℝ) : ℝ :=
  θ - (stirlingSumS n m θ - s) / deriv (stirlingSumS n m) θ

theorem newtonStep_def (n m : ℕ) (s θ : ℝ) :
    newtonStep n m s θ = θ - (stirlingSumS n m θ - s) / deriv (stirlingSumS n m) θ := by rfl

/-- Sequence of Newton iterates `θ_j` (`j = 0, 1, ...`) generated from starting value `θ₀`
(``). -/
def newtonIter (n m : ℕ) (s θ₀ : ℝ) : ℕ → ℝ
  | 0 => θ₀
  | j + 1 => newtonStep n m s (newtonIter n m s θ₀ j)

@[simp]
theorem newtonIter_zero (n m : ℕ) (s θ₀ : ℝ) :
    newtonIter n m s θ₀ 0 = θ₀ := by rfl

@[simp]
theorem newtonIter_succ (n m : ℕ) (s θ₀ : ℝ) (j : ℕ) :
    newtonIter n m s θ₀ (j + 1) = newtonStep n m s (newtonIter n m s θ₀ j) := by rfl

/-- Fixed-point characterization of `newtonStep` on `(0, ∞)`: for `2 ≤ m ≤ n`, `s ∈ (0, 1)`, and
`θ > 0`, `newtonStep n m s θ = θ` holds if and only if `θ` equals the unique inverse
`invertStirlingSumS n m s` (``). -/
theorem newtonStep_fixedPoint_iff {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) {θ : ℝ} (hθ : 0 < θ) :
    newtonStep n m s θ = θ ↔ θ = invertStirlingSumS n m s := by
  have hd : deriv (stirlingSumS n m) θ ≠ 0 := (deriv_stirlingSumS_pos hm hmn hθ).ne'
  rw [newtonStep_def, sub_eq_self, div_eq_zero_iff, or_iff_left hd, sub_eq_zero]
  constructor
  · intro h
    rw [← h, invertStirlingSumS_stirlingSumS hm hmn hθ]
  · rintro rfl
    exact stirlingSumS_invertStirlingSumS hm hmn hs

end Papers.arxiv_2111_11221
