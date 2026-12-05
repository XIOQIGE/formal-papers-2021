module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, "Variants of the A-HPE
   and large-step A-HPE algorithms for strongly convex problems with applications to accelerated
   high-order tensor methods", arXiv:2102.02045, https://arxiv.org/abs/2102.02045. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves,
"Variants of the A-HPE and large-step A-HPE algorithms for strongly convex problems with
applications to accelerated high-order tensor methods", arXiv:2102.02045 (v2),
https://arxiv.org/abs/2102.02045. Original paper copyright (c) 2021 M. Marques Alves, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Auxiliary Optimization Lemmas and Proximal-Quadratic Models

This module formalizes the self-contained convex analysis, Hilbert-space quadratic minimization,
and scalar monotonicity lemmas used in the convergence analysis of strongly convex A-HPE,
large-step A-HPE, accelerated high-order tensor, and accelerated inexact proximal-gradient
algorithms in M. Marques Alves (`arXiv:2102.02045v2`), proved under standard Lean axioms.

## Main declarations

- Constrained product minimization under inverse-power sum bounds:
  - `prod_one_add_ge_of_sum_inv_rpow_le`: lower bound
    `(1 + (k / c) ^ (1 / q)) ^ k ≤ ∏ j ∈ Finset.Icc 1 k, (1 + lam j)` whenever `lam j > 0` and
    `∑ j ∈ Finset.Icc 1 k, 1 / (lam j) ^ q ≤ c`.
  - `prod_one_add_Icc_two_ge_of_sum_inv_rpow_le`: shifted index corollary on
    `Finset.Icc 2 (k + 1)`.
  - `isLeast_prod_one_add_of_sum_inv_rpow_le`: exact optimal-value `IsLeast`
    characterization attained at the constant sequence `j ↦ (k / c) ^ (1 / q)`.
- Strongly convex proximal-quadratic model on real inner product spaces:
  - `proxQuadModel`: quadratic model
    `x ↦ ⟪v, x - y⟫_ℝ + (μ / 2) * ‖x - y‖ ^ 2 - ε + (1 / (2 * lam)) * ‖x - z‖ ^ 2`.
  - `proxQuadMinimizer`: unique global minimizer
    `(1 / (1 + lam * μ)) • z + ((lam * μ) / (1 + lam * μ)) • y - (lam / (1 + lam * μ)) • v`.
  - `proxQuadMinVal`: closed-form minimum value
    `(1 / (2 * lam)) * (‖y - z‖ ^ 2 - (‖lam • v + y - z‖ ^ 2 / (1 + lam * μ) + 2 * lam * ε))`.
  - `proxQuadModel_eq_minVal_add_sq`: exact quadratic decomposition around `proxQuadMinimizer`.
  - `proxQuadModel_proxQuadMinimizer`: evaluation of `proxQuadModel` at `proxQuadMinimizer`.
  - `isMinOn_proxQuadModel_iff` and `existsUnique_isMinOn_proxQuadModel`: global minimizer
    characterization and existence-uniqueness on `Set.univ`.
  - `isLeast_range_proxQuadModel`, `bddBelow_range_proxQuadModel`, and `ciInf_proxQuadModel`:
    range `IsLeast`, boundedness below, and `ciInf` optimal value identities.
- Shared scalar inequalities and monotonicity helpers:
  - `sq_add_le_sq_add_sqrt`: inequality
    `(a + b) ^ 2 + c ≤ (b + Real.sqrt (a ^ 2 + c)) ^ 2` for `a, b, c ≥ 0`.
  - `antitoneOn_one_add_mul_sqrt_div`: antitonicity of
    `t ↦ (1 + σ * Real.sqrt (1 + μ * t)) / t` on `(0, ∞)` for `σ, μ ≥ 0`.
  - `antitoneOn_one_add_mul_sqrt_div_rpow`: antitonicity of
    `t ↦ (1 + σ * Real.sqrt (1 + μ * t)) / t ^ (3 / 2)` on `(0, ∞)` for `σ, μ ≥ 0`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2102.02045v2`):

- Appendix A, Lemma A.1 (``, ``) and its shifted application
  in Section 3, Lemma 3.2 (``):
  `prod_one_add_ge_of_sum_inv_rpow_le`, `prod_one_add_Icc_two_ge_of_sum_inv_rpow_le`,
  `isLeast_prod_one_add_of_sum_inv_rpow_le`.
- Appendix A, Lemma A.2 (``, ``):
  `proxQuadModel`, `proxQuadMinimizer`, `proxQuadMinVal`, `proxQuadModel_eq_minVal_add_sq`
  (item (c)), `isMinOn_proxQuadModel_iff` and `existsUnique_isMinOn_proxQuadModel` (item (a)),
  `isLeast_range_proxQuadModel`, `bddBelow_range_proxQuadModel`, and `ciInf_proxQuadModel`
  (item (b)).
- Shared scalar helpers used in Section 2 (Theorem 2.9(b), ``), Section 3
  (Theorem 3.3(b), ``), Section 4 (Proposition 4.2, ``),
  and Section 5 (Proposition 5.2, ``; Theorem 5.4(b), ``):
  `sq_add_le_sq_add_sqrt`, `antitoneOn_one_add_mul_sqrt_div`,
  `antitoneOn_one_add_mul_sqrt_div_rpow`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2102_02045

/-! ### Constrained Product Minimization Under Inverse-Power Sum Bounds -/

private noncomputable def logInvRpow (q u : ℝ) : ℝ :=
  Real.log (1 + u ^ (-1 / q))

private lemma hasDerivAt_logInvRpow {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    HasDerivAt (logInvRpow q) (-(1 / (q * u * (u ^ (1 / q) + 1)))) u := by
  have hu_rpow_pos : 0 < u ^ (-1 / q) := Real.rpow_pos_of_pos hu (-1 / q)
  have h1_pos : 0 < 1 + u ^ (-1 / q) := by linarith
  have h_rpow : HasDerivAt (fun t : ℝ ↦ t ^ (-1 / q)) ((-1 / q) * u ^ (-1 / q - 1)) u := by
    simpa using Real.hasDerivAt_rpow_const (p := -1 / q) (Or.inl hu.ne')
  have h_add : HasDerivAt (fun t : ℝ ↦ 1 + t ^ (-1 / q)) ((-1 / q) * u ^ (-1 / q - 1)) u := by
    simpa using h_rpow.const_add 1
  have h_log :
      HasDerivAt (logInvRpow q) (((-1 / q) * u ^ (-1 / q - 1)) / (1 + u ^ (-1 / q))) u :=
    h_add.log h1_pos.ne'
  convert h_log using 1
  have hu_pos_inv : 0 < u ^ (1 / q) := Real.rpow_pos_of_pos hu (1 / q)
  have h_prod1 : u ^ (-1 / q - 1) * u ^ (1 / q) = u⁻¹ := by
    rw [← Real.rpow_add hu]
    have hexp : -1 / q - 1 + 1 / q = -1 := by ring
    rw [hexp, Real.rpow_neg_one]
  have h_prod2 : u ^ (-1 / q) * u ^ (1 / q) = 1 := by
    rw [← Real.rpow_add hu]
    have hexp : -1 / q + 1 / q = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hden_pos : 0 < u ^ (1 / q) + 1 := by linarith
  have hq_ne : q ≠ 0 := hq.ne'
  have hu_ne : u ≠ 0 := hu.ne'
  have h1_ne : 1 + u ^ (-1 / q) ≠ 0 := h1_pos.ne'
  have hden_ne : u ^ (1 / q) + 1 ≠ 0 := hden_pos.ne'
  rw [eq_div_iff h1_ne]
  calc
    -(1 / (q * u * (u ^ (1 / q) + 1))) * (1 + u ^ (-1 / q))
        = -(1 / (q * u * (u ^ (1 / q) + 1))) *
            ((u ^ (1 / q) + u ^ (-1 / q) * u ^ (1 / q)) / u ^ (1 / q)) := by
          congr 1
          rw [add_div, mul_div_cancel_right₀ _ hu_pos_inv.ne', div_self hu_pos_inv.ne', add_comm]
    _ = -(1 / (q * u * (u ^ (1 / q) + 1))) * ((u ^ (1 / q) + 1) / u ^ (1 / q)) := by
          rw [h_prod2]
    _ = (-1 / q) * (u⁻¹ / u ^ (1 / q)) := by
          field_simp
    _ = (-1 / q) * u ^ (-1 / q - 1) := by
          rw [← h_prod1, mul_div_cancel_right₀ _ hu_pos_inv.ne']

private lemma convexOn_logInvRpow {q : ℝ} (hq : 0 < q) :
    ConvexOn ℝ (Set.Ioi 0) (logInvRpow q) := by
  have hdiff : DifferentiableOn ℝ (logInvRpow q) (Set.Ioi 0) := fun u hu ↦
    (hasDerivAt_logInvRpow hq hu).differentiableAt.differentiableWithinAt
  apply MonotoneOn.convexOn_of_deriv (convex_Ioi (0 : ℝ)) hdiff.continuousOn
  · rw [interior_Ioi]
    exact hdiff
  · rw [interior_Ioi]
    intro u hu v hv huv
    rw [(hasDerivAt_logInvRpow hq hu).deriv, (hasDerivAt_logInvRpow hq hv).deriv]
    apply neg_le_neg
    have hq_inv : 0 ≤ 1 / q := div_nonneg zero_le_one hq.le
    have hrpow_le : u ^ (1 / q) ≤ v ^ (1 / q) := Real.rpow_le_rpow hu.out.le huv hq_inv
    have hu_rpow_pos : 0 < u ^ (1 / q) := Real.rpow_pos_of_pos hu.out (1 / q)
    have hden_u : 0 < q * u * (u ^ (1 / q) + 1) :=
      mul_pos (mul_pos hq hu.out) (by linarith)
    have hprod_le : q * u * (u ^ (1 / q) + 1) ≤ q * v * (v ^ (1 / q) + 1) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left huv hq.le
      · linarith
      · linarith
      · exact mul_nonneg hq.le hv.out.le
    exact one_div_le_one_div_of_le hden_u hprod_le

private lemma antitoneOn_logInvRpow {q : ℝ} (hq : 0 < q) :
    AntitoneOn (logInvRpow q) (Set.Ioi 0) := by
  intro u hu v hv huv
  dsimp [logInvRpow]
  have hq_inv : 0 ≤ 1 / q := div_nonneg zero_le_one hq.le
  have hrpow_le : v ^ (-1 / q) ≤ u ^ (-1 / q) := by
    have hexp : -1 / q = -(1 / q) := by ring
    rw [hexp, Real.rpow_neg hv.out.le, Real.rpow_neg hu.out.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hu.out (1 / q))
      (Real.rpow_le_rpow hu.out.le huv hq_inv)
  have hv_pos : 0 < 1 + v ^ (-1 / q) := by
    linarith [Real.rpow_pos_of_pos hv.out (-1 / q)]
  exact Real.log_le_log hv_pos (by linarith)

/-- Lower bound `(1 + (k / c) ^ (1 / q)) ^ k ≤ ∏ j ∈ Finset.Icc 1 k, (1 + lam j)` for positive
numbers `lam 1, ..., lam k` satisfying `∑ j ∈ Finset.Icc 1 k, 1 / (lam j) ^ q ≤ c`, with
`1 ≤ k`, `0 < c`, and `1 ≤ q`. -/
theorem prod_one_add_ge_of_sum_inv_rpow_le {k : ℕ} (hk : 1 ≤ k) {c q : ℝ} (hc : 0 < c)
    (hq : 1 ≤ q) {lam : ℕ → ℝ} (hlam : ∀ j ∈ Finset.Icc 1 k, 0 < lam j)
    (hsum : ∑ j ∈ Finset.Icc 1 k, 1 / (lam j) ^ q ≤ c) :
    (1 + ((k : ℝ) / c) ^ (1 / q)) ^ k ≤ ∏ j ∈ Finset.Icc 1 k, (1 + lam j) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hk_pos_nat : 0 < k := lt_of_lt_of_le Nat.zero_lt_one hk
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk_pos_nat
  let s := Finset.Icc 1 k
  have hs_card : s.card = k := by
    rw [Nat.card_Icc]
    omega
  have hs_nonempty : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  let u : ℕ → ℝ := fun j ↦ 1 / (lam j) ^ q
  have hu_pos : ∀ j ∈ s, u j ∈ Set.Ioi (0 : ℝ) := by
    intro j hj
    exact Set.mem_Ioi.mpr (one_div_pos.mpr (Real.rpow_pos_of_pos (hlam j hj) q))
  have hw_nonneg : ∀ j ∈ s, 0 ≤ (k : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hk_pos.le
  have hw_sum : ∑ _j ∈ s, (k : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, hs_card, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne']
  have hjensen :=
    (convexOn_logInvRpow hq_pos).map_sum_le hw_nonneg hw_sum hu_pos
  have hubar_eq : ∑ j ∈ s, (k : ℝ)⁻¹ • u j = (k : ℝ)⁻¹ * ∑ j ∈ s, u j := by
    simp only [smul_eq_mul, ← Finset.mul_sum]
  have hsum_pos : 0 < ∑ j ∈ s, u j := Finset.sum_pos (fun j hj ↦ hu_pos j hj) hs_nonempty
  have hubar_pos : (k : ℝ)⁻¹ * ∑ j ∈ s, u j ∈ Set.Ioi (0 : ℝ) :=
    Set.mem_Ioi.mpr (mul_pos (inv_pos.mpr hk_pos) hsum_pos)
  have hck_pos : c / (k : ℝ) ∈ Set.Ioi (0 : ℝ) :=
    Set.mem_Ioi.mpr (div_pos hc hk_pos)
  have hubar_le : (k : ℝ)⁻¹ * ∑ j ∈ s, u j ≤ c / (k : ℝ) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hk_pos.le)
  have hanti := antitoneOn_logInvRpow hq_pos hubar_pos hck_pos hubar_le
  have hval_j : ∀ j ∈ s, logInvRpow q (u j) = Real.log (1 + lam j) := by
    intro j hj
    dsimp [logInvRpow, u]
    congr 2
    have hlj : 0 < lam j := hlam j hj
    rw [one_div, ← Real.rpow_neg hlj.le, ← Real.rpow_mul hlj.le]
    have hexp : -q * (-1 / q) = 1 := by
      have hq_ne : q ≠ 0 := hq_pos.ne'
      field_simp
    rw [hexp, Real.rpow_one]
  have hval_ck : logInvRpow q (c / (k : ℝ)) = Real.log (1 + ((k : ℝ) / c) ^ (1 / q)) := by
    dsimp [logInvRpow]
    congr 2
    have hexp : -1 / q = -(1 / q) := by ring
    rw [hexp, Real.rpow_neg (div_nonneg hc.le hk_pos.le),
      ← Real.inv_rpow (div_nonneg hc.le hk_pos.le), inv_div]
  have hlog_ineq :
      Real.log (1 + ((k : ℝ) / c) ^ (1 / q)) ≤
        (k : ℝ)⁻¹ * ∑ j ∈ s, Real.log (1 + lam j) := by
    calc
      Real.log (1 + ((k : ℝ) / c) ^ (1 / q))
          = logInvRpow q (c / (k : ℝ)) := hval_ck.symm
      _ ≤ logInvRpow q ((k : ℝ)⁻¹ * ∑ j ∈ s, u j) := hanti
      _ = logInvRpow q (∑ j ∈ s, (k : ℝ)⁻¹ • u j) := by rw [hubar_eq]
      _ ≤ ∑ j ∈ s, (k : ℝ)⁻¹ • logInvRpow q (u j) := hjensen
      _ = (k : ℝ)⁻¹ * ∑ j ∈ s, logInvRpow q (u j) := by
            simp only [smul_eq_mul, ← Finset.mul_sum]
      _ = (k : ℝ)⁻¹ * ∑ j ∈ s, Real.log (1 + lam j) := by
            congr 1
            exact Finset.sum_congr rfl hval_j
  have hlog_mul :
      (k : ℝ) * Real.log (1 + ((k : ℝ) / c) ^ (1 / q)) ≤
        ∑ j ∈ s, Real.log (1 + lam j) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_ineq hk_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul] at hmul
  have hlhs_pos : 0 < (1 + ((k : ℝ) / c) ^ (1 / q)) ^ k :=
    pow_pos (by positivity) k
  have hrhs_pos : 0 < ∏ j ∈ s, (1 + lam j) :=
    Finset.prod_pos (fun j hj ↦ by linarith [hlam j hj])
  rw [← Real.log_le_log_iff hlhs_pos hrhs_pos, Real.log_pow,
    Real.log_prod (fun j hj ↦ by linarith [hlam j hj])]
  exact hlog_mul

/-- Shifted-index lower bound
`(1 + (k / c) ^ (1 / q)) ^ k ≤ ∏ j ∈ Finset.Icc 2 (k + 1), (1 + lam j)`
for positive numbers `lam 2, ..., lam (k + 1)` satisfying
`∑ j ∈ Finset.Icc 2 (k + 1), 1 / (lam j) ^ q ≤ c`, with `1 ≤ k`, `0 < c`, and `1 ≤ q`. -/
theorem prod_one_add_Icc_two_ge_of_sum_inv_rpow_le {k : ℕ} (hk : 1 ≤ k) {c q : ℝ} (hc : 0 < c)
    (hq : 1 ≤ q) {lam : ℕ → ℝ} (hlam : ∀ j ∈ Finset.Icc 2 (k + 1), 0 < lam j)
    (hsum : ∑ j ∈ Finset.Icc 2 (k + 1), 1 / (lam j) ^ q ≤ c) :
    (1 + ((k : ℝ) / c) ^ (1 / q)) ^ k ≤ ∏ j ∈ Finset.Icc 2 (k + 1), (1 + lam j) := by
  have hlam' : ∀ j ∈ Finset.Icc 1 k, 0 < lam (j + 1) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact hlam (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hsum_eq :
      ∑ j ∈ Finset.Icc 1 k, 1 / (lam (j + 1)) ^ q =
        ∑ j ∈ Finset.Icc 2 (k + 1), 1 / (lam j) ^ q := by
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    · intro i _ j _ hij
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hprod_eq :
      ∏ j ∈ Finset.Icc 1 k, (1 + lam (j + 1)) =
        ∏ j ∈ Finset.Icc 2 (k + 1), (1 + lam j) := by
    refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    · intro i _ j _ hij
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  rw [← hprod_eq]
  exact prod_one_add_ge_of_sum_inv_rpow_le hk hc hq hlam' (hsum_eq.trans_le hsum)

/-- Exact optimal value of minimizing `∏ j ∈ Finset.Icc 1 k, (1 + lam j)` over positive sequences
satisfying `∑ j ∈ Finset.Icc 1 k, 1 / (lam j) ^ q ≤ c` for `1 ≤ k`, `0 < c`, and `1 ≤ q`. -/
theorem isLeast_prod_one_add_of_sum_inv_rpow_le {k : ℕ} (hk : 1 ≤ k) {c q : ℝ} (hc : 0 < c)
    (hq : 1 ≤ q) :
    IsLeast
      ((fun lam : ℕ → ℝ ↦ ∏ j ∈ Finset.Icc 1 k, (1 + lam j)) ''
        {lam : ℕ → ℝ | (∀ j ∈ Finset.Icc 1 k, 0 < lam j) ∧
          ∑ j ∈ Finset.Icc 1 k, 1 / (lam j) ^ q ≤ c})
      ((1 + ((k : ℝ) / c) ^ (1 / q)) ^ k) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hkc_pos : 0 < (k : ℝ) / c := div_pos hk_pos hc
  have hs_card : (Finset.Icc 1 k).card = k := by
    rw [Nat.card_Icc]
    omega
  refine ⟨?_, ?_⟩
  · refine ⟨fun _ ↦ ((k : ℝ) / c) ^ (1 / q), ⟨?_, ?_⟩, ?_⟩
    · intro _ _
      exact Real.rpow_pos_of_pos hkc_pos (1 / q)
    · have hterm : 1 / (((k : ℝ) / c) ^ (1 / q)) ^ q = c / (k : ℝ) := by
        rw [← Real.rpow_mul hkc_pos.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one, one_div_div]
      rw [Finset.sum_congr rfl (fun _ _ ↦ hterm), Finset.sum_const, hs_card, nsmul_eq_mul,
        mul_div_cancel₀ _ hk_pos.ne']
    · dsimp only
      rw [Finset.prod_const, hs_card]
  · rintro _ ⟨lam, ⟨hlam, hsum⟩, rfl⟩
    exact prod_one_add_ge_of_sum_inv_rpow_le hk hc hq hlam hsum

/-! ### Strongly Convex Proximal-Quadratic Model on Real Inner Product Spaces -/

/-- Proximal-regularized strongly convex quadratic model
`x ↦ ⟪v, x - y⟫_ℝ + (μ / 2) * ‖x - y‖ ^ 2 - ε + (1 / (2 * lam)) * ‖x - z‖ ^ 2`
on a real inner product space `H`. -/
noncomputable def proxQuadModel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v y z : H) (μ ε lam : ℝ) (x : H) : ℝ :=
  ⟪v, x - y⟫_ℝ + (μ / 2) * ‖x - y‖ ^ 2 - ε + (1 / (2 * lam)) * ‖x - z‖ ^ 2

lemma proxQuadModel_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v y z : H) (μ ε lam : ℝ) (x : H) :
    proxQuadModel v y z μ ε lam x =
      ⟪v, x - y⟫_ℝ + (μ / 2) * ‖x - y‖ ^ 2 - ε + (1 / (2 * lam)) * ‖x - z‖ ^ 2 := by
  rw [proxQuadModel]

/-- Closed-form global minimizer
`(1 / (1 + lam * μ)) • z + ((lam * μ) / (1 + lam * μ)) • y - (lam / (1 + lam * μ)) • v`
of the proximal-regularized quadratic model `proxQuadModel`. -/
noncomputable def proxQuadMinimizer {H : Type*} [AddCommGroup H] [Module ℝ H]
    (v y z : H) (μ lam : ℝ) : H :=
  (1 / (1 + lam * μ)) • z + ((lam * μ) / (1 + lam * μ)) • y - (lam / (1 + lam * μ)) • v

lemma proxQuadMinimizer_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (v y z : H) (μ lam : ℝ) :
    proxQuadMinimizer v y z μ lam =
      (1 / (1 + lam * μ)) • z + ((lam * μ) / (1 + lam * μ)) • y - (lam / (1 + lam * μ)) • v := by
  rw [proxQuadMinimizer]

/-- Closed-form optimal value
`(1 / (2 * lam)) * (‖y - z‖ ^ 2 - (‖lam • v + y - z‖ ^ 2 / (1 + lam * μ) + 2 * lam * ε))`
of the proximal-regularized quadratic model `proxQuadModel`. -/
noncomputable def proxQuadMinVal {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (v y z : H) (μ ε lam : ℝ) : ℝ :=
  (1 / (2 * lam)) * (‖y - z‖ ^ 2 - (‖lam • v + y - z‖ ^ 2 / (1 + lam * μ) + 2 * lam * ε))

lemma proxQuadMinVal_def {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (v y z : H) (μ ε lam : ℝ) :
    proxQuadMinVal v y z μ ε lam =
      (1 / (2 * lam)) *
        (‖y - z‖ ^ 2 - (‖lam • v + y - z‖ ^ 2 / (1 + lam * μ) + 2 * lam * ε)) := by
  rw [proxQuadMinVal]

private lemma sub_proxQuadMinimizer_eq {H : Type*} [AddCommGroup H] [Module ℝ H]
    (v y z : H) {μ lam : ℝ} (hden : 1 + lam * μ ≠ 0) (x : H) :
    x - proxQuadMinimizer v y z μ lam =
      (x - y) + (1 / (1 + lam * μ)) • (lam • v + y - z) := by
  rw [proxQuadMinimizer_def]
  have hy : y = (1 / (1 + lam * μ)) • y + ((lam * μ) / (1 + lam * μ)) • y := by
    rw [← add_smul, ← add_div, div_self hden, one_smul]
  have hlam_smul : (lam / (1 + lam * μ)) • v = (1 / (1 + lam * μ)) • (lam • v) := by
    rw [smul_smul, one_div_mul_eq_div]
  rw [hlam_smul]
  calc
    x - ((1 / (1 + lam * μ)) • z + ((lam * μ) / (1 + lam * μ)) • y -
          (1 / (1 + lam * μ)) • (lam • v))
        = (x - y) + (y - ((1 / (1 + lam * μ)) • z + ((lam * μ) / (1 + lam * μ)) • y -
            (1 / (1 + lam * μ)) • (lam • v))) := by
          abel
    _ = (x - y) + (((1 / (1 + lam * μ)) • y + ((lam * μ) / (1 + lam * μ)) • y) -
          ((1 / (1 + lam * μ)) • z + ((lam * μ) / (1 + lam * μ)) • y -
            (1 / (1 + lam * μ)) • (lam • v))) := by
          nth_rw 2 [hy]
    _ = (x - y) + ((1 / (1 + lam * μ)) • (lam • v) +
          (1 / (1 + lam * μ)) • y - (1 / (1 + lam * μ)) • z) := by
          abel
    _ = (x - y) + (1 / (1 + lam * μ)) • (lam • v + y - z) := by
          rw [smul_sub, smul_add]

/-- Exact canonical quadratic decomposition of `proxQuadModel v y z μ ε lam x` around its
global minimizer `proxQuadMinimizer v y z μ lam` for `0 < μ`, `0 < lam`, and arbitrary `ε : ℝ`. -/
theorem proxQuadModel_eq_minVal_add_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v y z : H) {μ ε lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (x : H) :
    proxQuadModel v y z μ ε lam x =
      proxQuadMinVal v y z μ ε lam +
        ((1 + lam * μ) / (2 * lam)) * ‖x - proxQuadMinimizer v y z μ lam‖ ^ 2 := by
  have hden_pos : 0 < 1 + lam * μ := add_pos zero_lt_one (mul_pos hlam hμ)
  have hden_ne : 1 + lam * μ ≠ 0 := hden_pos.ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  rw [sub_proxQuadMinimizer_eq v y z hden_ne x, proxQuadModel_def, proxQuadMinVal_def]
  have hxz : x - z = (x - y) + (y - z) := (sub_add_sub_cancel x y z).symm
  have h_norm_xz : ‖x - z‖ ^ 2 = ‖x - y‖ ^ 2 + 2 * ⟪x - y, y - z⟫_ℝ + ‖y - z‖ ^ 2 := by
    rw [hxz, norm_add_sq_real]
  have h_norm_opt :
      ‖(x - y) + (1 / (1 + lam * μ)) • (lam • v + y - z)‖ ^ 2 =
        ‖x - y‖ ^ 2 +
          2 * (1 / (1 + lam * μ)) * (lam * ⟪v, x - y⟫_ℝ + ⟪x - y, y - z⟫_ℝ) +
          (1 / (1 + lam * μ)) ^ 2 * ‖lam • v + y - z‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
    have h_in : ⟪x - y, lam • v + y - z⟫_ℝ = lam * ⟪v, x - y⟫_ℝ + ⟪x - y, y - z⟫_ℝ := by
      have hw : lam • v + y - z = lam • v + (y - z) := add_sub_assoc (lam • v) y z
      rw [hw, inner_add_right, inner_smul_right, real_inner_comm (x - y) v]
    rw [h_in]
    ring
  rw [h_norm_xz, h_norm_opt]
  field_simp
  ring

/-- Evaluating `proxQuadModel` at `proxQuadMinimizer` yields `proxQuadMinVal` when `0 < μ` and
`0 < lam`. -/
@[simp, grind =]
theorem proxQuadModel_proxQuadMinimizer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v y z : H) {μ ε lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    proxQuadModel v y z μ ε lam (proxQuadMinimizer v y z μ lam) =
      proxQuadMinVal v y z μ ε lam := by
  rw [proxQuadModel_eq_minVal_add_sq v y z hμ hlam, sub_self, norm_zero, sq, mul_zero, mul_zero,
    add_zero]

/-- For `0 < μ`, `0 < lam`, and any `ε : ℝ`, a point `x : H` is a global minimizer of
`proxQuadModel v y z μ ε lam` on `Set.univ` if and only if
`x = proxQuadMinimizer v y z μ lam`. -/
theorem isMinOn_proxQuadModel_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v y z : H) {μ ε lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) {x : H} :
    IsMinOn (proxQuadModel v y z μ ε lam) Set.univ x ↔ x = proxQuadMinimizer v y z μ lam := by
  have hc_pos : 0 < (1 + lam * μ) / (2 * lam) :=
    div_pos (add_pos zero_lt_one (mul_pos hlam hμ)) (mul_pos zero_lt_two hlam)
  constructor
  · intro hx
    have hle :
        proxQuadModel v y z μ ε lam x ≤
          proxQuadModel v y z μ ε lam (proxQuadMinimizer v y z μ lam) :=
      hx (Set.mem_univ _)
    rw [proxQuadModel_proxQuadMinimizer v y z hμ hlam,
      proxQuadModel_eq_minVal_add_sq v y z hμ hlam x] at hle
    have hmul_le : ((1 + lam * μ) / (2 * lam)) * ‖x - proxQuadMinimizer v y z μ lam‖ ^ 2 ≤ 0 := by
      linarith
    have hsq_nonpos : ‖x - proxQuadMinimizer v y z μ lam‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hmul_le hc_pos
    have hsq_zero : ‖x - proxQuadMinimizer v y z μ lam‖ ^ 2 = 0 :=
      le_antisymm hsq_nonpos (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))
  · rintro rfl x' _
    change proxQuadModel v y z μ ε lam (proxQuadMinimizer v y z μ lam) ≤
      proxQuadModel v y z μ ε lam x'
    rw [proxQuadModel_proxQuadMinimizer v y z hμ hlam,
      proxQuadModel_eq_minVal_add_sq v y z hμ hlam x']
    have hnonneg :
        0 ≤ ((1 + lam * μ) / (2 * lam)) * ‖x' - proxQuadMinimizer v y z μ lam‖ ^ 2 :=
      mul_nonneg hc_pos.le (sq_nonneg _)
    linarith

/-- Existence and uniqueness of the global minimizer of `proxQuadModel v y z μ ε lam` on `Set.univ`
when `0 < μ` and `0 < lam`. -/
theorem existsUnique_isMinOn_proxQuadModel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v y z : H) {μ ε lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    ∃! xStar : H, IsMinOn (proxQuadModel v y z μ ε lam) Set.univ xStar :=
  ⟨proxQuadMinimizer v y z μ lam, (isMinOn_proxQuadModel_iff v y z hμ hlam).mpr rfl,
    fun _ hx ↦ (isMinOn_proxQuadModel_iff v y z hμ hlam).mp hx⟩

/-- For `0 < μ` and `0 < lam`, `proxQuadMinVal v y z μ ε lam` is the least element of the range of
`proxQuadModel v y z μ ε lam`. -/
theorem isLeast_range_proxQuadModel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v y z : H) {μ ε lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    IsLeast (Set.range (proxQuadModel v y z μ ε lam)) (proxQuadMinVal v y z μ ε lam) := by
  refine ⟨⟨proxQuadMinimizer v y z μ lam, proxQuadModel_proxQuadMinimizer v y z hμ hlam⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hmin :=
    (isMinOn_proxQuadModel_iff (ε := ε) v y z hμ hlam).mpr rfl (Set.mem_univ x)
  rwa [proxQuadModel_proxQuadMinimizer v y z hμ hlam] at hmin

/-- For `0 < μ` and `0 < lam`, the range of `proxQuadModel v y z μ ε lam` is bounded below. -/
theorem bddBelow_range_proxQuadModel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v y z : H) {μ ε lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    BddBelow (Set.range (proxQuadModel v y z μ ε lam)) :=
  (isLeast_range_proxQuadModel v y z hμ hlam).bddBelow

/-- For `0 < μ` and `0 < lam`, the infimum `⨅ x : H, proxQuadModel v y z μ ε lam x` equals
`proxQuadMinVal v y z μ ε lam`. -/
theorem ciInf_proxQuadModel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v y z : H) {μ ε lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    (⨅ x : H, proxQuadModel v y z μ ε lam x) = proxQuadMinVal v y z μ ε lam := by
  have hleast := isLeast_range_proxQuadModel (ε := ε) v y z hμ hlam
  apply le_antisymm
  · calc
      (⨅ x : H, proxQuadModel v y z μ ε lam x)
          ≤ proxQuadModel v y z μ ε lam (proxQuadMinimizer v y z μ lam) :=
        ciInf_le hleast.bddBelow (proxQuadMinimizer v y z μ lam)
      _ = proxQuadMinVal v y z μ ε lam := proxQuadModel_proxQuadMinimizer v y z hμ hlam
  · exact le_ciInf fun x ↦ hleast.2 ⟨x, rfl⟩

/-! ### Shared Scalar Inequalities and Monotonicity Helpers -/

/-- For nonnegative real numbers `a`, `b`, and `c`,
`(a + b) ^ 2 + c ≤ (b + Real.sqrt (a ^ 2 + c)) ^ 2`. -/
theorem sq_add_le_sq_add_sqrt {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b) ^ 2 + c ≤ (b + Real.sqrt (a ^ 2 + c)) ^ 2 := by
  have hac_nonneg : 0 ≤ a ^ 2 + c := add_nonneg (sq_nonneg a) hc
  have ha_le : a ≤ Real.sqrt (a ^ 2 + c) :=
    calc
      a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha).symm
      _ ≤ Real.sqrt (a ^ 2 + c) := Real.sqrt_le_sqrt (le_add_of_nonneg_right hc)
  have hmul : 2 * b * a ≤ 2 * b * Real.sqrt (a ^ 2 + c) :=
    mul_le_mul_of_nonneg_left ha_le (mul_nonneg zero_le_two hb)
  have hsq : (Real.sqrt (a ^ 2 + c)) ^ 2 = a ^ 2 + c := Real.sq_sqrt hac_nonneg
  nlinarith

/-- For `0 ≤ σ` and `0 ≤ μ`, the scalar function `t ↦ (1 + σ * Real.sqrt (1 + μ * t)) / t` is
antitone on `(0, ∞)`. -/
theorem antitoneOn_one_add_mul_sqrt_div {σ μ : ℝ} (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) :
    AntitoneOn (fun t : ℝ ↦ (1 + σ * Real.sqrt (1 + μ * t)) / t) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ ht
  have ht₁_pos : 0 < t₁ := ht₁
  have ht₂_pos : 0 < t₂ := ht₂
  have h_inv : 1 / t₂ ≤ 1 / t₁ := one_div_le_one_div_of_le ht₁_pos ht
  have h1_nonneg : 0 ≤ 1 + μ * t₁ := add_nonneg zero_le_one (mul_nonneg hμ ht₁_pos.le)
  have h2_nonneg : 0 ≤ 1 + μ * t₂ := add_nonneg zero_le_one (mul_nonneg hμ ht₂_pos.le)
  have h_cross_sq :
      (t₁ * Real.sqrt (1 + μ * t₂)) ^ 2 ≤ (t₂ * Real.sqrt (1 + μ * t₁)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt h2_nonneg, Real.sq_sqrt h1_nonneg]
    have hdiff :
        t₂ ^ 2 * (1 + μ * t₁) - t₁ ^ 2 * (1 + μ * t₂) =
          (t₂ - t₁) * (t₁ + t₂ + μ * (t₁ * t₂)) := by
      ring
    have hprod_nonneg : 0 ≤ (t₂ - t₁) * (t₁ + t₂ + μ * (t₁ * t₂)) :=
      mul_nonneg (sub_nonneg.mpr ht)
        (add_nonneg (add_nonneg ht₁_pos.le ht₂_pos.le)
          (mul_nonneg hμ (mul_nonneg ht₁_pos.le ht₂_pos.le)))
    linarith
  have h_cross : t₁ * Real.sqrt (1 + μ * t₂) ≤ t₂ * Real.sqrt (1 + μ * t₁) := by
    have hrhs_nonneg : 0 ≤ t₂ * Real.sqrt (1 + μ * t₁) :=
      mul_nonneg ht₂_pos.le (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (t₂ * Real.sqrt (1 + μ * t₁) - t₁ * Real.sqrt (1 + μ * t₂))]
  have h_sqrt_div : Real.sqrt (1 + μ * t₂) / t₂ ≤ Real.sqrt (1 + μ * t₁) / t₁ := by
    rw [div_le_div_iff₀ ht₂_pos ht₁_pos]
    linarith
  have h_mul : σ * (Real.sqrt (1 + μ * t₂) / t₂) ≤ σ * (Real.sqrt (1 + μ * t₁) / t₁) :=
    mul_le_mul_of_nonneg_left h_sqrt_div hσ
  calc
    (1 + σ * Real.sqrt (1 + μ * t₂)) / t₂
        = 1 / t₂ + σ * (Real.sqrt (1 + μ * t₂) / t₂) := by rw [add_div, mul_div_assoc]
    _ ≤ 1 / t₁ + σ * (Real.sqrt (1 + μ * t₁) / t₁) := add_le_add h_inv h_mul
    _ = (1 + σ * Real.sqrt (1 + μ * t₁)) / t₁ := by rw [add_div, mul_div_assoc]

/-- For `0 ≤ σ` and `0 ≤ μ`, the scalar function
`t ↦ (1 + σ * Real.sqrt (1 + μ * t)) / t ^ ((3 : ℝ) / 2)` is antitone on `(0, ∞)`. -/
theorem antitoneOn_one_add_mul_sqrt_div_rpow {σ μ : ℝ} (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) :
    AntitoneOn (fun t : ℝ ↦ (1 + σ * Real.sqrt (1 + μ * t)) / t ^ ((3 : ℝ) / 2)) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ ht
  have ht₁_pos : 0 < t₁ := ht₁
  have ht₂_pos : 0 < t₂ := ht₂
  have h_split : ∀ {t : ℝ}, 0 < t →
      (1 + σ * Real.sqrt (1 + μ * t)) / t ^ ((3 : ℝ) / 2) =
        ((1 + σ * Real.sqrt (1 + μ * t)) / t) * (1 / t ^ ((1 : ℝ) / 2)) := by
    intro t ht_pos
    have hexp : ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 := by ring
    rw [hexp, Real.rpow_add ht_pos, Real.rpow_one, div_mul_div_comm, mul_one]
  dsimp only
  rw [h_split ht₂_pos, h_split ht₁_pos]
  have hf_le := antitoneOn_one_add_mul_sqrt_div hσ hμ ht₁ ht₂ ht
  have hg_le : 1 / t₂ ^ ((1 : ℝ) / 2) ≤ 1 / t₁ ^ ((1 : ℝ) / 2) :=
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos ht₁_pos _)
      (Real.rpow_le_rpow ht₁_pos.le ht (by positivity))
  have hf₁_nonneg : 0 ≤ (1 + σ * Real.sqrt (1 + μ * t₁)) / t₁ :=
    div_nonneg (add_nonneg zero_le_one (mul_nonneg hσ (Real.sqrt_nonneg _))) ht₁_pos.le
  have hg₂_nonneg : 0 ≤ 1 / t₂ ^ ((1 : ℝ) / 2) :=
    one_div_nonneg.mpr (Real.rpow_nonneg ht₂_pos.le _)
  exact mul_le_mul hf_le hg_le hg₂_nonneg hf₁_nonneg

end Papers.arxiv_2102_02045
