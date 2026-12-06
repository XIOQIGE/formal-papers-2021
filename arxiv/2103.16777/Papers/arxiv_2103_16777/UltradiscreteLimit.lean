module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shousuke Ohmori, Yoshihiro Yamazaki, "A
   simple model for ultradiscrete Hopf bifurcation", arXiv:2103.16777 (v1),
   https://arxiv.org/abs/2103.16777. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Analysis.ODE.PlanarStability

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Continuous Hopf Models, Tropical Discretization, and Ultradiscrete Limits

This module formalizes under standard Lean axioms the ultradiscrete limit calculus,
continuous Hopf bifurcation analysis, tropical discretizations, and conjugacy reductions for
Section 3 of Shousuke Ohmori and Yoshihiro Yamazaki, *"A simple model for ultradiscrete Hopf
bifurcation"* (`arXiv:2103.16777v1`).

## Main declarations

- `tendsto_mul_log_sum_exp`, `tendsto_mul_log_weighted_sum_exp`,
  `tendsto_mul_log_exp_add_exp`, `tendsto_mul_log_three_exp`, `tendsto_mul_log_prod_exp`,
  `tendsto_mul_log_exp_mul_exp`: general finite, weighted, and product ultradiscrete limits
  as $\varepsilon \to 0^+$ built on `Finset.sup'_le_logSumExp` and
  `Finset.logSumExp_le_sup'_add_log_card`.
- `selkovVecField`, `selkovEquilibrium`, `selkovVecField_equilibrium`,
  `eq_selkovEquilibrium_of_selkovVecField_eq_zero`, `selkovJacobianMatrix`,
  `selkovJacobianMatrix_hasDerivAt`, `selkovJacobianMatrix_det`, `selkovJacobianMatrix_det_pos`,
  `selkovJacobianMatrix_trace`, `selkovJacobianMatrix_trace_eq_zero_iff`,
  `selkov_hopf_purely_imaginary_roots`, `selkov_trace_hasDerivAt`, `selkov_hopf_transversality`:
  steady-state uniqueness, Jacobian trace/determinant formulas, purely imaginary characteristic
  roots via `ODE.IsPlanarCharRoot`, and Hopf transversality for the continuous Sel'kov oscillator.
- `selkovTropicalStep`, `selkovTropicalStep_hasDerivAt_zero`, `selkovUltradiscreteStep`,
  `tendsto_selkovTropicalStep_ultradiscrete`, `selkovUltradiscreteStep_eq_normalForm`: tropical
  discretization of the Sel'kov model, continuous-time `dt → 0` consistency, $\varepsilon \to 0^+$
  ultradiscrete limit, and reduction to the normal form.
- `lengyelVecField`, `lengyelEquilibrium`, `lengyelVecField_equilibrium`,
  `eq_lengyelEquilibrium_of_lengyelVecField_eq_zero`, `lengyelJacobianMatrix`,
  `lengyelJacobianMatrix_hasDerivAt`, `lengyelJacobianMatrix_det`, `lengyelJacobianMatrix_det_pos`,
  `lengyelJacobianMatrix_trace`, `lengyel_hopf_purely_imaginary_roots`,
  `lengyel_trace_hasDerivAt`, `lengyel_hopf_witness`, `lengyelTropicalStep`,
  `lengyelTropicalStep_hasDerivAt_zero`, `lengyelIntermediateUltradiscrete`,
  `lengyelUltradiscreteStep`, `tendsto_lengyelTropicalStep_ultradiscrete`: steady states, Jacobian
  and Hopf bifurcation analysis, tropical discretization, continuous-time `dt → 0` consistency,
  and intermediate ultradiscrete limit for the Lengyel chlorine dioxide–iodine–malonic acid model.
- `lengyel_paper_bound_counterexample`, `lengyel_exp_param_inconsistent_of_nonneg`,
  `lengyel_reduction_forces_nonneg_T`, `lengyelIntermediateUltradiscrete_eq_repaired`:
  counterexamples to the unguarded Lengyel ultradiscrete reduction bound and nonnegativity of `T`
  under exponential time-step parameterization, together with the sharp repaired reduction.
- `yNegEquiv`, `yNegHomeomorph`, `lengyelUltradiscreteStep_conj`,
  `lengyelUltradiscreteStep_iterate_conj`: conjugacy of the reduced ultradiscrete Lengyel map
  at `(R, S) = (0, B)` to the normal-form ultradiscrete Hopf map via $(x, y) \mapsto (x, -y)$.

## Source correspondence

- Section 3, Eq. (0): `tendsto_mul_log_sum_exp`, `tendsto_mul_log_weighted_sum_exp`,
  `tendsto_mul_log_exp_add_exp`, `tendsto_mul_log_three_exp`, `tendsto_mul_log_prod_exp`,
  `tendsto_mul_log_exp_mul_exp`.
- Section 3, Eqs. (3-1a)–(3-1b): `selkovVecField`, `selkovEquilibrium`,
  `selkovVecField_equilibrium`, `eq_selkovEquilibrium_of_selkovVecField_eq_zero`,
  `selkovJacobianMatrix`, `selkovJacobianMatrix_hasDerivAt`, `selkovJacobianMatrix_det`,
  `selkovJacobianMatrix_det_pos`, `selkovJacobianMatrix_trace`,
  `selkovJacobianMatrix_trace_eq_zero_iff`, `selkov_hopf_purely_imaginary_roots`,
  `selkov_trace_hasDerivAt`, `selkov_hopf_transversality`.
- Section 3, Eqs. (3-2a)–(3-4b): `selkovTropicalStep`, `selkovTropicalStep_hasDerivAt_zero`,
  `selkovUltradiscreteStep`, `tendsto_selkovTropicalStep_ultradiscrete`,
  `selkovUltradiscreteStep_eq_normalForm`.
- Section 3, Eqs. (4-1a)–(4-4b): `lengyelVecField`, `lengyelEquilibrium`,
  `lengyelVecField_equilibrium`, `eq_lengyelEquilibrium_of_lengyelVecField_eq_zero`,
  `lengyelJacobianMatrix`, `lengyelJacobianMatrix_hasDerivAt`, `lengyelJacobianMatrix_det`,
  `lengyelJacobianMatrix_det_pos`, `lengyelJacobianMatrix_trace`,
  `lengyel_hopf_purely_imaginary_roots`, `lengyel_trace_hasDerivAt`, `lengyel_hopf_witness`,
  `lengyelTropicalStep`, `lengyelTropicalStep_hasDerivAt_zero`,
  `lengyelIntermediateUltradiscrete`, `lengyelUltradiscreteStep`,
  `tendsto_lengyelTropicalStep_ultradiscrete`, `lengyelIntermediateUltradiscrete_eq_repaired`,
  `yNegEquiv`, `yNegHomeomorph`, `lengyelUltradiscreteStep_conj`,
  `lengyelUltradiscreteStep_iterate_conj`.

## Formalization notes

Two statement discrepancies in Section 3 (Lengyel model reduction, Eqs. (4-3)–(4-4b) in
`arXiv:2103.16777v1`) are documented in `README.md` (`## Formalization Notes`) and formalized here:
1. The stated inequality $T \ge \max\{0, X_n + M - R, Y_n - X_n, |X_n| - S\}$ omits
   $\max(0, 2 X_n) - Y_n \le T$, which is needed to reduce the denominator
   $\max(0, 2 X_n, T + Y_n)$ to $T + Y_n$ (`lengyel_paper_bound_counterexample`,
   `lengyelIntermediateUltradiscrete_eq_repaired`).
2. Requiring $0 \le T$ (which is also forced whenever the denominator and numerator max
   reductions hold simultaneously, `lengyel_reduction_forces_nonneg_T`) is incompatible with
   simultaneously setting $\Delta t = \exp(T/\varepsilon)$ and $1 - \Delta t = \exp(M/\varepsilon)$
   for $\varepsilon > 0$ (`lengyel_exp_param_inconsistent_of_nonneg`).
-/

public section

open Filter Matrix Set
open scoped Topology

namespace Papers.arxiv_2103_16777

/-! ### 1. General Ultradiscrete Log-Sum-Exp Limit Calculus -/

section UltradiscreteLimits

/-- Ultradiscrete zero-temperature limit of the scaled log-sum-exp functional: as
$\varepsilon \to 0^+$, $\varepsilon \log \sum_{i \in s} \exp(a_i / \varepsilon)$ converges to
$\max_{i \in s} a_i$ for any nonempty finite index set `s`. -/
theorem tendsto_mul_log_sum_exp {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (a : ι → ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ ε * Real.log (∑ i ∈ s, Real.exp (a i / ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (s.sup' hs a)) := by
  have hlow : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      s.sup' hs a ≤ ε * Real.log (∑ i ∈ s, Real.exp (a i / ε)) := by
    filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine Finset.sup'_le hs a fun i hi ↦ ?_
    have hle := Finset.le_logSumExp (fun j ↦ a j / ε) hi
    rw [Finset.logSumExp_def] at hle
    calc
      a i = ε * (a i / ε) := (mul_div_cancel₀ _ hε.ne').symm
      _ ≤ ε * Real.log (∑ j ∈ s, Real.exp (a j / ε)) := mul_le_mul_of_nonneg_left hle hε.le
  have hhigh : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ε * Real.log (∑ i ∈ s, Real.exp (a i / ε)) ≤ s.sup' hs a + ε * Real.log s.card := by
    filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hsup : s.sup' hs (fun i ↦ a i / ε) ≤ s.sup' hs a / ε :=
      Finset.sup'_le hs _ fun i hi ↦ div_le_div_of_nonneg_right (s.le_sup' a hi) hε.le
    have hcard := Finset.logSumExp_le_sup'_add_log_card hs (fun i ↦ a i / ε)
    rw [Finset.logSumExp_def] at hcard
    have hadd :
        s.sup' hs (fun i ↦ a i / ε) + Real.log s.card ≤ s.sup' hs a / ε + Real.log s.card := by
      linarith
    calc
      ε * Real.log (∑ i ∈ s, Real.exp (a i / ε))
        ≤ ε * (s.sup' hs a / ε + Real.log s.card) :=
          mul_le_mul_of_nonneg_left (hcard.trans hadd) hε.le
      _ = s.sup' hs a + ε * Real.log s.card := by rw [mul_add, mul_div_cancel₀ _ hε.ne']
  have htend_high :
      Filter.Tendsto (fun ε : ℝ ↦ s.sup' hs a + ε * Real.log s.card)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (s.sup' hs a)) := by
    have hid : Filter.Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      continuousWithinAt_id
    simpa only [zero_mul, add_zero] using
      tendsto_const_nhds.add (hid.mul tendsto_const_nhds)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_high hlow hhigh

/-- Weighted ultradiscrete log-sum-exp limit: positive prefactors $c_i > 0$ do not alter the
tropical limit $\max_{i \in s} a_i$ as $\varepsilon \to 0^+$. -/
theorem tendsto_mul_log_weighted_sum_exp {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (c a : ι → ℝ) (hc : ∀ i ∈ s, 0 < c i) :
    Filter.Tendsto (fun ε : ℝ ↦ ε * Real.log (∑ i ∈ s, c i * Real.exp (a i / ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (s.sup' hs a)) := by
  set m : ℝ := s.inf' hs c
  set M : ℝ := s.sup' hs c
  have hm : 0 < m := (Finset.lt_inf'_iff hs).mpr hc
  have hM : 0 < M := by
    obtain ⟨i₀, hi₀⟩ := hs
    exact hm.trans_le ((s.inf'_le c hi₀).trans (s.le_sup' c hi₀))
  have hlow : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ε * Real.log m + ε * Real.log (∑ i ∈ s, Real.exp (a i / ε)) ≤
        ε * Real.log (∑ i ∈ s, c i * Real.exp (a i / ε)) := by
    filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hS : 0 < ∑ i ∈ s, Real.exp (a i / ε) := Finset.sum_exp_pos hs _
    have hsum : m * ∑ i ∈ s, Real.exp (a i / ε) ≤ ∑ i ∈ s, c i * Real.exp (a i / ε) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_right (s.inf'_le c hi) (Real.exp_nonneg _)
    have hlog := Real.log_le_log (mul_pos hm hS) hsum
    rw [Real.log_mul hm.ne' hS.ne'] at hlog
    calc
      ε * Real.log m + ε * Real.log (∑ i ∈ s, Real.exp (a i / ε))
        = ε * (Real.log m + Real.log (∑ i ∈ s, Real.exp (a i / ε))) := (mul_add _ _ _).symm
      _ ≤ ε * Real.log (∑ i ∈ s, c i * Real.exp (a i / ε)) :=
          mul_le_mul_of_nonneg_left hlog hε.le
  have hhigh : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ε * Real.log (∑ i ∈ s, c i * Real.exp (a i / ε)) ≤
        ε * Real.log M + ε * Real.log (∑ i ∈ s, Real.exp (a i / ε)) := by
    filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hS : 0 < ∑ i ∈ s, Real.exp (a i / ε) := Finset.sum_exp_pos hs _
    have hpos : 0 < ∑ i ∈ s, c i * Real.exp (a i / ε) :=
      Finset.sum_pos (fun i hi ↦ mul_pos (hc i hi) (Real.exp_pos _)) hs
    have hsum : ∑ i ∈ s, c i * Real.exp (a i / ε) ≤ M * ∑ i ∈ s, Real.exp (a i / ε) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_right (s.le_sup' c hi) (Real.exp_nonneg _)
    have hlog := Real.log_le_log hpos hsum
    rw [Real.log_mul hM.ne' hS.ne'] at hlog
    calc
      ε * Real.log (∑ i ∈ s, c i * Real.exp (a i / ε))
        ≤ ε * (Real.log M + Real.log (∑ i ∈ s, Real.exp (a i / ε))) :=
          mul_le_mul_of_nonneg_left hlog hε.le
      _ = ε * Real.log M + ε * Real.log (∑ i ∈ s, Real.exp (a i / ε)) := mul_add _ _ _
  have hid : Filter.Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    continuousWithinAt_id
  have hbase := tendsto_mul_log_sum_exp hs a
  have htend_low :
      Filter.Tendsto (fun ε : ℝ ↦ ε * Real.log m + ε * Real.log (∑ i ∈ s, Real.exp (a i / ε)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (s.sup' hs a)) := by
    simpa only [zero_mul, zero_add] using (hid.mul tendsto_const_nhds).add hbase
  have htend_high :
      Filter.Tendsto (fun ε : ℝ ↦ ε * Real.log M + ε * Real.log (∑ i ∈ s, Real.exp (a i / ε)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (s.sup' hs a)) := by
    simpa only [zero_mul, zero_add] using (hid.mul tendsto_const_nhds).add hbase
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low htend_high hlow hhigh

/-- Binary specialization of the ultradiscrete log-sum-exp limit: as $\varepsilon \to 0^+$,
$\varepsilon \log(\exp(a/\varepsilon) + \exp(b/\varepsilon)) \to \max(a, b)$. -/
theorem tendsto_mul_log_exp_add_exp (a b : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ ε * Real.log (Real.exp (a / ε) + Real.exp (b / ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (max a b)) := by
  let f : Fin 2 → ℝ := ![a, b]
  have hsum : (fun ε : ℝ ↦ ε * Real.log (Real.exp (a / ε) + Real.exp (b / ε))) =
      fun ε : ℝ ↦ ε * Real.log (∑ i : Fin 2, Real.exp (f i / ε)) := by
    ext ε
    simp [Fin.sum_univ_two, f]
  have hsup : (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty f = max a b := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (max_le ?_ ?_)
    · fin_cases i
      · exact le_max_left a b
      · exact le_max_right a b
    · exact Finset.le_sup' f (Finset.mem_univ (0 : Fin 2))
    · exact Finset.le_sup' f (Finset.mem_univ (1 : Fin 2))
  rw [hsum, ← hsup]
  exact tendsto_mul_log_sum_exp Finset.univ_nonempty f

private lemma tendsto_mul_log_weighted_three_exp {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (a b c : ℝ) :
    Filter.Tendsto
      (fun ε : ℝ ↦
        ε * Real.log (c₁ * Real.exp (a / ε) + c₂ * Real.exp (b / ε) + c₃ * Real.exp (c / ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (max a (max b c))) := by
  let w : Fin 3 → ℝ := ![c₁, c₂, c₃]
  let f : Fin 3 → ℝ := ![a, b, c]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 < w i := by
    intro i _
    fin_cases i <;> simp [w, hc₁, hc₂, hc₃]
  have hsum :
      (fun ε : ℝ ↦
        ε * Real.log (c₁ * Real.exp (a / ε) + c₂ * Real.exp (b / ε) + c₃ * Real.exp (c / ε))) =
      fun ε : ℝ ↦ ε * Real.log (∑ i : Fin 3, w i * Real.exp (f i / ε)) := by
    ext ε
    simp [Fin.sum_univ_three, w, f, add_assoc]
  have hsup :
      (Finset.univ : Finset (Fin 3)).sup' Finset.univ_nonempty f = max a (max b c) := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      (max_le ?_ (max_le ?_ ?_))
    · fin_cases i
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    · exact Finset.le_sup' f (Finset.mem_univ (0 : Fin 3))
    · exact Finset.le_sup' f (Finset.mem_univ (1 : Fin 3))
    · exact Finset.le_sup' f (Finset.mem_univ (2 : Fin 3))
  rw [hsum, ← hsup]
  exact tendsto_mul_log_weighted_sum_exp Finset.univ_nonempty w f hw

/-- Ternary specialization of the ultradiscrete log-sum-exp limit: as $\varepsilon \to 0^+$,
$\varepsilon \log(\exp(a/\varepsilon) + \exp(b/\varepsilon) + \exp(c/\varepsilon)) \to
\max(a, \max(b, c))$. -/
theorem tendsto_mul_log_three_exp (a b c : ℝ) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ε * Real.log (Real.exp (a / ε) + Real.exp (b / ε) + Real.exp (c / ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (max a (max b c))) := by
  simpa only [one_mul] using
    tendsto_mul_log_weighted_three_exp zero_lt_one zero_lt_one zero_lt_one a b c

/-- Product ultradiscrete limit (second line of Eq. (0)): as $\varepsilon \to 0^+$,
$\varepsilon \log \prod_{i \in s} \exp(a_i / \varepsilon)$ converges to $\sum_{i \in s} a_i$. -/
theorem tendsto_mul_log_prod_exp {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ ε * Real.log (∏ i ∈ s, Real.exp (a i / ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ i ∈ s, a i)) := by
  have heq :
      (fun ε : ℝ ↦ ε * Real.log (∏ i ∈ s, Real.exp (a i / ε))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun _ ↦ ∑ i ∈ s, a i := by
    filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [← Real.exp_sum, Real.log_exp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_div_cancel₀ (a i) hε.ne'
  exact tendsto_const_nhds.congr' heq.symm

/-- Binary specialization of the product ultradiscrete limit: as $\varepsilon \to 0^+$,
$\varepsilon \log(\exp(a/\varepsilon) \cdot \exp(b/\varepsilon)) \to a + b$. -/
theorem tendsto_mul_log_exp_mul_exp (a b : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ ε * Real.log (Real.exp (a / ε) * Real.exp (b / ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (a + b)) := by
  let f : Fin 2 → ℝ := ![a, b]
  have hprod : (fun ε : ℝ ↦ ε * Real.log (Real.exp (a / ε) * Real.exp (b / ε))) =
      fun ε : ℝ ↦ ε * Real.log (∏ i : Fin 2, Real.exp (f i / ε)) := by
    ext ε
    simp [Fin.prod_univ_two, f]
  have hsum : (∑ i : Fin 2, f i) = a + b := by
    simp [Fin.sum_univ_two, f]
  rw [hprod, ← hsum]
  exact tendsto_mul_log_prod_exp Finset.univ f

end UltradiscreteLimits

/-! ### 2. Continuous Sel'kov Model & Hopf Bifurcation Locus -/

section SelkovContinuous

/-- Planar vector field of the continuous Sel'kov glycolysis oscillator model with parameters
`a` and `b`. -/
@[nolint defsWithUnderscore]
def selkovVecField (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.1 + a * p.2 + p.1 ^ 2 * p.2, b - a * p.2 - p.1 ^ 2 * p.2)

/-- Coordinate evaluation of `selkovVecField`. -/
@[simp, grind =]
lemma selkovVecField_apply (a b x y : ℝ) :
    selkovVecField a b (x, y) = (-x + a * y + x ^ 2 * y, b - a * y - x ^ 2 * y) :=
  by rfl

/-- Steady state $(b, b / (a + b^2))$ of the continuous Sel'kov vector field for `a > 0`. -/
@[nolint defsWithUnderscore]
noncomputable def selkovEquilibrium (a b : ℝ) : ℝ × ℝ :=
  (b, b / (a + b ^ 2))

/-- Coordinate evaluation of `selkovEquilibrium`. -/
@[simp, grind =]
lemma selkovEquilibrium_apply (a b : ℝ) :
    selkovEquilibrium a b = (b, b / (a + b ^ 2)) :=
  by rfl

/-- The point `selkovEquilibrium a b` is an equilibrium of `selkovVecField a b` whenever `a > 0`. -/
theorem selkovVecField_equilibrium {a : ℝ} (ha : 0 < a) (b : ℝ) :
    selkovVecField a b (selkovEquilibrium a b) = (0, 0) := by
  have hab : a + b ^ 2 ≠ 0 := by positivity
  simp only [selkovEquilibrium_apply, selkovVecField_apply]
  ext <;> dsimp
  · field_simp [hab]
    ring
  · field_simp [hab]
    ring

/-- Uniqueness of the steady state of `selkovVecField a b` when `a > 0`. -/
theorem eq_selkovEquilibrium_of_selkovVecField_eq_zero {a b : ℝ} (ha : 0 < a) {p : ℝ × ℝ}
    (hp : selkovVecField a b p = (0, 0)) :
    p = selkovEquilibrium a b := by
  rcases p with ⟨x, y⟩
  simp only [selkovVecField_apply, Prod.mk.injEq] at hp
  have hx : x = b := by linarith [hp.1, hp.2]
  have hab : a + b ^ 2 ≠ 0 := by positivity
  have hy : y = b / (a + b ^ 2) := by
    rw [hx] at hp
    field_simp [hab]
    linarith [hp.2]
  rw [hx, hy, selkovEquilibrium_apply]

/-- Jacobian matrix of `selkovVecField a b` evaluated at `selkovEquilibrium a b`. -/
@[nolint defsWithUnderscore]
noncomputable def selkovJacobianMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -1 + 2 * b ^ 2 / (a + b ^ 2) else a + b ^ 2)
    else (if j = 0 then -2 * b ^ 2 / (a + b ^ 2) else -(a + b ^ 2))

/-- Certification that the entries of `selkovJacobianMatrix a b` equal the partial derivatives of
`selkovVecField a b` at `selkovEquilibrium a b`. -/
theorem selkovJacobianMatrix_hasDerivAt (a b : ℝ) :
    let p := selkovEquilibrium a b
    HasDerivAt (fun x ↦ (selkovVecField a b (x, p.2)).1) (selkovJacobianMatrix a b 0 0) p.1 ∧
    HasDerivAt (fun y ↦ (selkovVecField a b (p.1, y)).1) (selkovJacobianMatrix a b 0 1) p.2 ∧
    HasDerivAt (fun x ↦ (selkovVecField a b (x, p.2)).2) (selkovJacobianMatrix a b 1 0) p.1 ∧
    HasDerivAt (fun y ↦ (selkovVecField a b (p.1, y)).2) (selkovJacobianMatrix a b 1 1) p.2 := by
  dsimp only
  simp only [selkovEquilibrium_apply, selkovVecField_apply, selkovJacobianMatrix,
    Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  set y₀ : ℝ := b / (a + b ^ 2)
  have hx2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * b) b := by
    simpa using hasDerivAt_pow 2 b
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := ((hasDerivAt_id b).neg.add (hasDerivAt_const b (a * y₀))).add (hx2.mul_const y₀)
    refine h1.congr_deriv ?_
    dsimp [y₀]
    ring
  · have h1 := ((hasDerivAt_const y₀ (-b)).add ((hasDerivAt_id y₀).const_mul a)).add
      ((hasDerivAt_id y₀).const_mul (b ^ 2))
    refine h1.congr_deriv ?_
    ring
  · have h1 := ((hasDerivAt_const b b).sub (hasDerivAt_const b (a * y₀))).sub (hx2.mul_const y₀)
    refine h1.congr_deriv ?_
    dsimp [y₀]
    ring
  · have h1 := ((hasDerivAt_const y₀ b).sub ((hasDerivAt_id y₀).const_mul a)).sub
      ((hasDerivAt_id y₀).const_mul (b ^ 2))
    refine h1.congr_deriv ?_
    ring

/-- Determinant of the Sel'kov Jacobian matrix at the equilibrium equals `a + b ^ 2` for `a > 0`. -/
theorem selkovJacobianMatrix_det {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (selkovJacobianMatrix a b).det = a + b ^ 2 := by
  have hab : a + b ^ 2 ≠ 0 := by positivity
  rw [Matrix.det_fin_two]
  simp only [selkovJacobianMatrix, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  field_simp [hab]
  ring

/-- The Sel'kov Jacobian matrix at the equilibrium has strictly positive determinant for `a > 0`. -/
theorem selkovJacobianMatrix_det_pos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    0 < (selkovJacobianMatrix a b).det := by
  rw [selkovJacobianMatrix_det ha]
  positivity

/-- Trace of the Sel'kov Jacobian matrix at the equilibrium for `a > 0`. -/
theorem selkovJacobianMatrix_trace {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (selkovJacobianMatrix a b).trace = -1 + 2 * b ^ 2 / (a + b ^ 2) - (a + b ^ 2) := by
  have hab : a + b ^ 2 ≠ 0 := by positivity
  rw [Matrix.trace_fin_two]
  simp only [selkovJacobianMatrix, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  field_simp [hab]
  ring

/-- Hopf bifurcation curve characterization for the continuous Sel'kov oscillator: for `0 < a`
and `a ≤ 1 / 8`, the equilibrium Jacobian trace vanishes if and only if
$b^2 = (1 - 2a \pm \sqrt{1 - 8a})/2$. -/
theorem selkovJacobianMatrix_trace_eq_zero_iff {a b : ℝ} (ha : 0 < a) (ha8 : a ≤ 1 / 8) :
    (selkovJacobianMatrix a b).trace = 0 ↔
      b ^ 2 = (1 - 2 * a + Real.sqrt (1 - 8 * a)) / 2 ∨
      b ^ 2 = (1 - 2 * a - Real.sqrt (1 - 8 * a)) / 2 := by
  have hab : 0 < a + b ^ 2 := by positivity
  rw [selkovJacobianMatrix_trace ha]
  set s : ℝ := Real.sqrt (1 - 8 * a)
  have hs : s ^ 2 = 1 - 8 * a := Real.sq_sqrt (by linarith)
  have hclear :
      -1 + 2 * b ^ 2 / (a + b ^ 2) - (a + b ^ 2) = 0 ↔
        (b ^ 2 - (1 - 2 * a + s) / 2) * (b ^ 2 - (1 - 2 * a - s) / 2) = 0 := by
    have hident :
        (-1 + 2 * b ^ 2 / (a + b ^ 2) - (a + b ^ 2)) * -(a + b ^ 2) =
          (b ^ 2 - (1 - 2 * a + s) / 2) * (b ^ 2 - (1 - 2 * a - s) / 2) := by
      field_simp [hab.ne']
      ring_nf
      rw [hs]
      ring
    rw [← hident, mul_eq_zero, neg_eq_zero, or_iff_left hab.ne']
  rw [hclear, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Along the Hopf bifurcation locus where the Jacobian trace vanishes and `a > 0`, the Sel'kov
Jacobian matrix admits purely imaginary conjugate characteristic roots $\pm i\sqrt{a + b^2}$ with
strictly positive frequency $\sqrt{a + b^2} > 0$. -/
theorem selkov_hopf_purely_imaginary_roots {a b : ℝ} (ha : 0 < a)
    (htr : (selkovJacobianMatrix a b).trace = 0) :
    0 < Real.sqrt (a + b ^ 2) ∧
      ODE.IsPlanarCharRoot
        (selkovJacobianMatrix a b 0 0) (selkovJacobianMatrix a b 0 1)
        (selkovJacobianMatrix a b 1 0) (selkovJacobianMatrix a b 1 1)
        (Complex.I * Real.sqrt (a + b ^ 2)) ∧
      ODE.IsPlanarCharRoot
        (selkovJacobianMatrix a b 0 0) (selkovJacobianMatrix a b 0 1)
        (selkovJacobianMatrix a b 1 0) (selkovJacobianMatrix a b 1 1)
        (-Complex.I * Real.sqrt (a + b ^ 2)) := by
  have hab : 0 < a + b ^ 2 := by positivity
  have hω : 0 < Real.sqrt (a + b ^ 2) := Real.sqrt_pos.mpr hab
  have htr' : selkovJacobianMatrix a b 0 0 + selkovJacobianMatrix a b 1 1 = 0 := by
    simpa only [Matrix.trace_fin_two] using htr
  have hdet' :
      selkovJacobianMatrix a b 0 0 * selkovJacobianMatrix a b 1 1 -
        selkovJacobianMatrix a b 0 1 * selkovJacobianMatrix a b 1 0 = a + b ^ 2 := by
    simpa only [Matrix.det_fin_two] using selkovJacobianMatrix_det ha b
  have hsq : (Real.sqrt (a + b ^ 2) : ℂ) ^ 2 = ((a + b ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt hab.le
  refine ⟨hω, ?_, ?_⟩
  · rw [ODE.isPlanarCharRoot_iff, htr', hdet', Complex.ofReal_zero, zero_mul, sub_zero]
    calc
      (Complex.I * Real.sqrt (a + b ^ 2)) ^ 2 + ((a + b ^ 2 : ℝ) : ℂ)
        = Complex.I ^ 2 * (Real.sqrt (a + b ^ 2) : ℂ) ^ 2 + ((a + b ^ 2 : ℝ) : ℂ) := by ring
      _ = (-1) * ((a + b ^ 2 : ℝ) : ℂ) + ((a + b ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq, hsq]
      _ = 0 := by ring
  · rw [ODE.isPlanarCharRoot_iff, htr', hdet', Complex.ofReal_zero, zero_mul, sub_zero]
    calc
      (-Complex.I * Real.sqrt (a + b ^ 2)) ^ 2 + ((a + b ^ 2 : ℝ) : ℂ)
        = Complex.I ^ 2 * (Real.sqrt (a + b ^ 2) : ℂ) ^ 2 + ((a + b ^ 2 : ℝ) : ℂ) := by ring
      _ = (-1) * ((a + b ^ 2 : ℝ) : ℂ) + ((a + b ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq, hsq]
      _ = 0 := by ring

/-- Derivative of the Sel'kov equilibrium Jacobian trace with respect to the parameter `b`
for `a > 0`. -/
theorem selkov_trace_hasDerivAt {a : ℝ} (ha : 0 < a) (b : ℝ) :
    HasDerivAt (fun b' ↦ (selkovJacobianMatrix a b').trace)
      (4 * a * b / (a + b ^ 2) ^ 2 - 2 * b) b := by
  have hab : a + b ^ 2 ≠ 0 := by positivity
  have hab2 : (a + b ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hab
  have hb2 : HasDerivAt (fun b' : ℝ ↦ b' ^ 2) (2 * b) b := by
    simpa using hasDerivAt_pow 2 b
  have hnum : HasDerivAt (fun b' : ℝ ↦ 2 * b' ^ 2) (4 * b) b :=
    (hb2.const_mul 2).congr_deriv (by ring)
  have hden : HasDerivAt (fun b' : ℝ ↦ a + b' ^ 2) (2 * b) b :=
    (hb2.const_add a).congr_deriv (by ring)
  have hdiv := hnum.div hden hab
  have hcomb :
      HasDerivAt (fun b' ↦ -1 + 2 * b' ^ 2 / (a + b' ^ 2) - (a + b' ^ 2))
        (4 * a * b / (a + b ^ 2) ^ 2 - 2 * b) b := by
    refine (((hasDerivAt_const b (-1 : ℝ)).add hdiv).sub hden).congr_deriv ?_
    field_simp [hab, hab2]
    ring
  exact hcomb.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun b' ↦ selkovJacobianMatrix_trace ha b')

/-- Hopf transversality condition for the Sel'kov model: along the non-degenerate Hopf locus
(`0 < a < 1 / 8`, `0 < b`, and vanishing Jacobian trace), the derivative of the equilibrium trace
with respect to `b` is nonzero. -/
theorem selkov_hopf_transversality {a b : ℝ} (ha : 0 < a) (ha8 : a < 1 / 8) (hb : 0 < b)
    (htr : (selkovJacobianMatrix a b).trace = 0) :
    deriv (fun b' ↦ (selkovJacobianMatrix a b').trace) b ≠ 0 := by
  rw [(selkov_trace_hasDerivAt ha b).deriv]
  have hab : a + b ^ 2 ≠ 0 := by positivity
  rw [selkovJacobianMatrix_trace ha] at htr
  intro hder
  have htr_poly : (a + b ^ 2) ^ 2 - (a + b ^ 2) + 2 * a = 0 := by
    have h1 : (-1 + 2 * b ^ 2 / (a + b ^ 2) - (a + b ^ 2)) * -(a + b ^ 2) = 0 := by
      rw [htr, zero_mul]
    field_simp [hab] at h1
    linarith
  have hder_poly : (a + b ^ 2) ^ 2 = 2 * a := by
    have h2 : (4 * a * b / (a + b ^ 2) ^ 2 - 2 * b) * (a + b ^ 2) ^ 2 = 0 := by
      rw [hder, zero_mul]
    field_simp [hab] at h2
    have hfac : 2 * b * (2 * a - (a + b ^ 2) ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hb0 | hu
    · linarith
    · linarith
  have hu : a + b ^ 2 = 4 * a := by linarith
  have ha_eq : 2 * a * (1 - 8 * a) = 0 := by
    calc
      2 * a * (1 - 8 * a) = 2 * a - (4 * a) ^ 2 := by ring
      _ = 2 * a - (a + b ^ 2) ^ 2 := by rw [hu]
      _ = 0 := by linarith
  rcases mul_eq_zero.mp ha_eq with ha0 | ha8'
  · linarith
  · linarith

end SelkovContinuous

/-! ### 3. Tropical Discretization & Ultradiscretization of Sel'kov Model -/

section SelkovUltradiscrete

/-- Tropical discretization step map of the continuous Sel'kov model with step size `dt` and
parameters `a` and `b`. -/
@[nolint defsWithUnderscore]
noncomputable def selkovTropicalStep (dt a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 + dt * (a * p.2 + p.1 ^ 2 * p.2)) / (1 + dt),
    (p.2 + dt * b) / (1 + dt * (a + p.1 ^ 2)))

/-- Coordinate evaluation of `selkovTropicalStep`. -/
@[simp, grind =]
lemma selkovTropicalStep_apply (dt a b x y : ℝ) :
    selkovTropicalStep dt a b (x, y) =
      ((x + dt * (a * y + x ^ 2 * y)) / (1 + dt),
        (y + dt * b) / (1 + dt * (a + x ^ 2))) :=
  by rfl

/-- Continuous-time consistency of the tropical Sel'kov discretization as `dt → 0`: the first
derivative with respect to `dt` at `dt = 0` equals `selkovVecField a b p`. -/
theorem selkovTropicalStep_hasDerivAt_zero (a b : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun dt : ℝ ↦ (selkovTropicalStep dt a b p).1) (selkovVecField a b p).1 0 ∧
    HasDerivAt (fun dt : ℝ ↦ (selkovTropicalStep dt a b p).2) (selkovVecField a b p).2 0 := by
  rcases p with ⟨x, y⟩
  simp only [selkovTropicalStep_apply, selkovVecField_apply]
  constructor
  · have hnum :
        HasDerivAt (fun dt : ℝ ↦ x + dt * (a * y + x ^ 2 * y)) (a * y + x ^ 2 * y) 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) x).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (a * y + x ^ 2 * y))
      refine h1.congr_deriv ?_
      ring
    have hden : HasDerivAt (fun dt : ℝ ↦ 1 + dt) 1 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ))
      exact h1.congr_deriv (by ring)
    refine (hnum.div hden (by norm_num)).congr_deriv ?_
    ring
  · have hnum : HasDerivAt (fun dt : ℝ ↦ y + dt * b) b 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) y).add ((hasDerivAt_id (0 : ℝ)).mul_const b)
      refine h1.congr_deriv ?_
      ring
    have hden : HasDerivAt (fun dt : ℝ ↦ 1 + dt * (a + x ^ 2)) (a + x ^ 2) 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (a + x ^ 2))
      refine h1.congr_deriv ?_
      ring
    refine (hnum.div hden (by norm_num)).congr_deriv ?_
    ring

/-- Ultradiscrete evolution step map obtained from the tropical Sel'kov discretization. -/
@[nolint defsWithUnderscore]
def selkovUltradiscreteStep (T A B : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (max p.1 (T + max (A + p.2) (2 * p.1 + p.2)) - max 0 T,
    max p.2 (T + B) - max 0 (T + max A (2 * p.1)))

/-- Coordinate evaluation of `selkovUltradiscreteStep`. -/
@[simp, grind =]
lemma selkovUltradiscreteStep_apply (T A B X Y : ℝ) :
    selkovUltradiscreteStep T A B (X, Y) =
      (max X (T + max (A + Y) (2 * X + Y)) - max 0 T,
        max Y (T + B) - max 0 (T + max A (2 * X))) :=
  by rfl

private lemma exp_sq_div (u ε : ℝ) : Real.exp (u / ε) ^ 2 = Real.exp (2 * u / ε) := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

private lemma exp_mul_exp_div (u v ε : ℝ) :
    Real.exp (u / ε) * Real.exp (v / ε) = Real.exp ((u + v) / ε) := by
  rw [← Real.exp_add, add_div]

/-- Ultradiscrete limit of the tropical Sel'kov step map: under exponential scaling of the time
step, parameters, and state variables, $\varepsilon \log(\dots)$ converges to
`selkovUltradiscreteStep T A B (X, Y)` as $\varepsilon \to 0^+$. -/
theorem tendsto_selkovTropicalStep_ultradiscrete (T A B X Y : ℝ) :
    Filter.Tendsto
      (fun ε : ℝ ↦
        let q := selkovTropicalStep (Real.exp (T / ε)) (Real.exp (A / ε)) (Real.exp (B / ε))
          (Real.exp (X / ε), Real.exp (Y / ε))
        (ε * Real.log q.1, ε * Real.log q.2))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (selkovUltradiscreteStep T A B (X, Y))) := by
  have hrew1 :
      (fun ε : ℝ ↦
        ε * Real.log ((Real.exp (X / ε) + Real.exp (T / ε) *
          (Real.exp (A / ε) * Real.exp (Y / ε) + Real.exp (X / ε) ^ 2 * Real.exp (Y / ε))) /
          (1 + Real.exp (T / ε)))) =
      fun ε : ℝ ↦
        ε * Real.log (Real.exp (X / ε) + Real.exp ((T + A + Y) / ε) +
          Real.exp ((T + 2 * X + Y) / ε)) -
        ε * Real.log (Real.exp (0 / ε) + Real.exp (T / ε)) := by
    ext ε
    have hnum :
        Real.exp (X / ε) + Real.exp (T / ε) *
          (Real.exp (A / ε) * Real.exp (Y / ε) + Real.exp (X / ε) ^ 2 * Real.exp (Y / ε)) =
        Real.exp (X / ε) + Real.exp ((T + A + Y) / ε) + Real.exp ((T + 2 * X + Y) / ε) := by
      rw [exp_sq_div, mul_add, ← mul_assoc, ← mul_assoc, exp_mul_exp_div, exp_mul_exp_div,
        exp_mul_exp_div, exp_mul_exp_div, add_assoc, ← add_assoc]
    have hden : 1 + Real.exp (T / ε) = Real.exp (0 / ε) + Real.exp (T / ε) := by
      rw [zero_div, Real.exp_zero]
    rw [hnum, hden, Real.log_div (by positivity) (by positivity), mul_sub]
  have hrew2 :
      (fun ε : ℝ ↦
        ε * Real.log ((Real.exp (Y / ε) + Real.exp (T / ε) * Real.exp (B / ε)) /
          (1 + Real.exp (T / ε) * (Real.exp (A / ε) + Real.exp (X / ε) ^ 2)))) =
      fun ε : ℝ ↦
        ε * Real.log (Real.exp (Y / ε) + Real.exp ((T + B) / ε)) -
        ε * Real.log (Real.exp (0 / ε) + Real.exp ((T + A) / ε) +
          Real.exp ((T + 2 * X) / ε)) := by
    ext ε
    have hnum :
        Real.exp (Y / ε) + Real.exp (T / ε) * Real.exp (B / ε) =
          Real.exp (Y / ε) + Real.exp ((T + B) / ε) := by
      rw [exp_mul_exp_div]
    have hden :
        1 + Real.exp (T / ε) * (Real.exp (A / ε) + Real.exp (X / ε) ^ 2) =
          Real.exp (0 / ε) + Real.exp ((T + A) / ε) + Real.exp ((T + 2 * X) / ε) := by
      rw [exp_sq_div, mul_add, exp_mul_exp_div, exp_mul_exp_div, zero_div, Real.exp_zero,
        add_assoc]
    rw [hnum, hden, Real.log_div (by positivity) (by positivity), mul_sub]
  have ht1 :
      Filter.Tendsto
        (fun ε : ℝ ↦
          ε * Real.log (Real.exp (X / ε) + Real.exp ((T + A + Y) / ε) +
            Real.exp ((T + 2 * X + Y) / ε)) -
          ε * Real.log (Real.exp (0 / ε) + Real.exp (T / ε)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (max X (T + max (A + Y) (2 * X + Y)) - max 0 T)) := by
    have hlim := (tendsto_mul_log_three_exp X (T + A + Y) (T + 2 * X + Y)).sub
      (tendsto_mul_log_exp_add_exp 0 T)
    have hmax : max (T + A + Y) (T + 2 * X + Y) = T + max (A + Y) (2 * X + Y) := by
      rw [add_assoc T A Y, add_assoc T (2 * X) Y, max_add_add_left]
    simpa only [hmax] using hlim
  have ht2 :
      Filter.Tendsto
        (fun ε : ℝ ↦
          ε * Real.log (Real.exp (Y / ε) + Real.exp ((T + B) / ε)) -
          ε * Real.log (Real.exp (0 / ε) + Real.exp ((T + A) / ε) +
            Real.exp ((T + 2 * X) / ε)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (max Y (T + B) - max 0 (T + max A (2 * X)))) := by
    have hlim := (tendsto_mul_log_exp_add_exp Y (T + B)).sub
      (tendsto_mul_log_three_exp 0 (T + A) (T + 2 * X))
    have hmax : max (T + A) (T + 2 * X) = T + max A (2 * X) := max_add_add_left T A (2 * X)
    simpa only [hmax] using hlim
  rw [← hrew1] at ht1
  rw [← hrew2] at ht2
  simpa only [selkovTropicalStep_apply, selkovUltradiscreteStep_apply, nhds_prod_eq] using
    ht1.prodMk ht2

/-- Reduction of the ultradiscrete Sel'kov system to the normal form when `A = 0` and
`max 0 (max (-A) (max (Y - B) (-(X + Y)))) ≤ T`. -/
theorem selkovUltradiscreteStep_eq_normalForm {T A B X Y : ℝ} (hA : A = 0)
    (hT : max 0 (max (-A) (max (Y - B) (-(X + Y)))) ≤ T) :
    selkovUltradiscreteStep T A B (X, Y) = (Y + max 0 (2 * X), B - max 0 (2 * X)) := by
  have h0T : 0 ≤ T := le_trans (le_max_left _ _) hT
  have hYB : Y ≤ T + B := by
    have h1 : Y - B ≤ T :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT))
    linarith
  have hXY : X ≤ T + max (A + Y) (2 * X + Y) := by
    have h1 : -(X + Y) ≤ T :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT))
    have h2 : 2 * X + Y ≤ max (A + Y) (2 * X + Y) := le_max_right _ _
    linarith
  have h0TX : 0 ≤ T + max A (2 * X) := by
    have h1 : 0 ≤ max A (2 * X) := hA ▸ le_max_left 0 (2 * X)
    linarith
  rw [selkovUltradiscreteStep_apply, max_eq_right hXY, max_eq_right h0T,
    max_eq_right hYB, max_eq_right h0TX, hA, zero_add]
  have hmax : max Y (2 * X + Y) = Y + max 0 (2 * X) := by
    rcases le_total 0 (2 * X) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith), add_comm]
    · rw [max_eq_left h, add_zero, max_eq_left (by linarith)]
  ext <;> dsimp
  · linarith [hmax]
  · ring

end SelkovUltradiscrete

/-! ### 4. Lengyel Model, Ultradiscretization, Reduction Repair, and Conjugacy -/

section LengyelModel

/-- Planar vector field of the continuous Lengyel model for the chlorine dioxide–iodine–malonic
acid reaction with parameters `r` and `s`. -/
@[nolint defsWithUnderscore]
noncomputable def lengyelVecField (r s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (r - p.1 - 4 * p.1 * p.2 / (1 + p.1 ^ 2), p.1 * (1 - s * p.2 / (1 + p.1 ^ 2)))

/-- Coordinate evaluation of `lengyelVecField`. -/
@[simp, grind =]
lemma lengyelVecField_apply (r s x y : ℝ) :
    lengyelVecField r s (x, y) =
      (r - x - 4 * x * y / (1 + x ^ 2), x * (1 - s * y / (1 + x ^ 2))) :=
  by rfl

/-- Positive equilibrium of the continuous Lengyel vector field for `r > 0` and `s > 0`. -/
@[nolint defsWithUnderscore]
noncomputable def lengyelEquilibrium (r s : ℝ) : ℝ × ℝ :=
  (r * s / (s + 4), (1 + (r * s / (s + 4)) ^ 2) / s)

/-- Coordinate evaluation of `lengyelEquilibrium`. -/
@[simp, grind =]
lemma lengyelEquilibrium_apply (r s : ℝ) :
    lengyelEquilibrium r s = (r * s / (s + 4), (1 + (r * s / (s + 4)) ^ 2) / s) :=
  by rfl

/-- The point `lengyelEquilibrium r s` is an equilibrium of `lengyelVecField r s` whenever
`s > 0`. -/
theorem lengyelVecField_equilibrium {r s : ℝ} (hs : 0 < s) :
    lengyelVecField r s (lengyelEquilibrium r s) = (0, 0) := by
  have hs4 : s + 4 ≠ 0 := by linarith
  have hs0 : s ≠ 0 := hs.ne'
  set x : ℝ := r * s / (s + 4)
  have hx0 : 1 + x ^ 2 ≠ 0 := by positivity
  simp only [lengyelEquilibrium_apply, lengyelVecField_apply]
  change (r - x - 4 * x * ((1 + x ^ 2) / s) / (1 + x ^ 2),
    x * (1 - s * ((1 + x ^ 2) / s) / (1 + x ^ 2))) = (0, 0)
  ext <;> dsimp
  · have h1 : 4 * x * ((1 + x ^ 2) / s) / (1 + x ^ 2) = 4 * x / s := by
      field_simp [hx0, hs0]
    rw [h1]
    dsimp [x]
    field_simp [hs4, hs0]
    ring
  · field_simp [hx0, hs0]
    ring

/-- Uniqueness of the equilibrium of `lengyelVecField r s` when `r > 0` and `s > 0`. -/
theorem eq_lengyelEquilibrium_of_lengyelVecField_eq_zero {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {p : ℝ × ℝ} (hp : lengyelVecField r s p = (0, 0)) :
    p = lengyelEquilibrium r s := by
  rcases p with ⟨x, y⟩
  simp only [lengyelVecField_apply, Prod.mk.injEq] at hp
  have hx0 : 1 + x ^ 2 ≠ 0 := by positivity
  have hs0 : s ≠ 0 := hs.ne'
  have hs4 : s + 4 ≠ 0 := by linarith
  have hx_ne : x ≠ 0 := by
    intro hx
    rw [hx] at hp
    norm_num at hp
    linarith
  have hy_eq : y = (1 + x ^ 2) / s := by
    have hfac : 1 - s * y / (1 + x ^ 2) = 0 :=
      (mul_eq_zero.mp hp.2).resolve_left hx_ne
    field_simp [hx0, hs0] at hfac ⊢
    linarith
  have hx_eq : x = r * s / (s + 4) := by
    have h1 := hp.1
    rw [hy_eq] at h1
    have h2 : 4 * x * ((1 + x ^ 2) / s) / (1 + x ^ 2) = 4 * x / s := by
      field_simp [hx0, hs0]
    rw [h2] at h1
    field_simp [hs4, hs0] at h1 ⊢
    linarith
  rw [hy_eq, hx_eq, lengyelEquilibrium_apply]

/-- Jacobian matrix of `lengyelVecField r s` evaluated at `lengyelEquilibrium r s`. -/
@[nolint defsWithUnderscore]
noncomputable def lengyelJacobianMatrix (r s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let x : ℝ := r * s / (s + 4)
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then -1 - 4 * (1 - x ^ 2) / (s * (1 + x ^ 2)) else -4 * x / (1 + x ^ 2))
    else (if j = 0 then 2 * x ^ 2 / (1 + x ^ 2) else -(s * x) / (1 + x ^ 2))

/-- Certification that the entries of `lengyelJacobianMatrix r s` equal the partial derivatives of
`lengyelVecField r s` at `lengyelEquilibrium r s` for `s > 0`. -/
theorem lengyelJacobianMatrix_hasDerivAt {r s : ℝ} (hs : 0 < s) :
    let p := lengyelEquilibrium r s
    HasDerivAt (fun x ↦ (lengyelVecField r s (x, p.2)).1) (lengyelJacobianMatrix r s 0 0) p.1 ∧
    HasDerivAt (fun y ↦ (lengyelVecField r s (p.1, y)).1) (lengyelJacobianMatrix r s 0 1) p.2 ∧
    HasDerivAt (fun x ↦ (lengyelVecField r s (x, p.2)).2) (lengyelJacobianMatrix r s 1 0) p.1 ∧
    HasDerivAt (fun y ↦ (lengyelVecField r s (p.1, y)).2) (lengyelJacobianMatrix r s 1 1) p.2 := by
  dsimp only
  simp only [lengyelEquilibrium_apply, lengyelVecField_apply, lengyelJacobianMatrix,
    Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  set x₀ : ℝ := r * s / (s + 4)
  set y₀ : ℝ := (1 + x₀ ^ 2) / s
  have hs0 : s ≠ 0 := hs.ne'
  have hx0 : 1 + x₀ ^ 2 ≠ 0 := by positivity
  have hx2 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * x₀) x₀ := by
    have h1 := (hasDerivAt_const x₀ (1 : ℝ)).add (by simpa using hasDerivAt_pow 2 x₀)
    refine h1.congr_deriv ?_
    ring
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / (1 + x ^ 2)) ((1 - x₀ ^ 2) / (1 + x₀ ^ 2) ^ 2) x₀ := by
    refine ((hasDerivAt_id x₀).div hx2 hx0).congr_deriv ?_
    dsimp only [id_eq]
    field_simp [hx0]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfn : (fun x : ℝ ↦ r - x - 4 * x * y₀ / (1 + x ^ 2)) =
        fun x : ℝ ↦ r - x - (4 * y₀) * (x / (1 + x ^ 2)) := by
      ext x
      ring
    rw [hfn]
    have h1 := ((hasDerivAt_const x₀ r).sub (hasDerivAt_id x₀)).sub (hdiv.const_mul (4 * y₀))
    refine h1.congr_deriv ?_
    dsimp [y₀]
    field_simp [hs0, hx0]
    ring
  · have hfn : (fun y : ℝ ↦ r - x₀ - 4 * x₀ * y / (1 + x₀ ^ 2)) =
        fun y : ℝ ↦ (r - x₀) - (4 * x₀ / (1 + x₀ ^ 2)) * y := by
      ext y
      ring
    rw [hfn]
    have h1 := (hasDerivAt_const y₀ (r - x₀)).sub
      ((hasDerivAt_id y₀).const_mul (4 * x₀ / (1 + x₀ ^ 2)))
    refine h1.congr_deriv ?_
    ring
  · have hfn : (fun x : ℝ ↦ x * (1 - s * y₀ / (1 + x ^ 2))) =
        fun x : ℝ ↦ x - (s * y₀) * (x / (1 + x ^ 2)) := by
      ext x
      ring
    rw [hfn]
    have h1 := (hasDerivAt_id x₀).sub (hdiv.const_mul (s * y₀))
    refine h1.congr_deriv ?_
    dsimp [y₀]
    field_simp [hs0, hx0]
    ring
  · have hfn : (fun y : ℝ ↦ x₀ * (1 - s * y / (1 + x₀ ^ 2))) =
        fun y : ℝ ↦ x₀ - (s * x₀ / (1 + x₀ ^ 2)) * y := by
      ext y
      ring
    rw [hfn]
    have h1 := (hasDerivAt_const y₀ x₀).sub
      ((hasDerivAt_id y₀).const_mul (s * x₀ / (1 + x₀ ^ 2)))
    refine h1.congr_deriv ?_
    ring

/-- Determinant of the Lengyel Jacobian matrix at the equilibrium for `s > 0`. -/
theorem lengyelJacobianMatrix_det {r s : ℝ} (hs : 0 < s) :
    (lengyelJacobianMatrix r s).det = r * s / (1 + (r * s / (s + 4)) ^ 2) := by
  have hs0 : s ≠ 0 := hs.ne'
  have hs4 : s + 4 ≠ 0 := by linarith
  have hx0 : 1 + (r * s / (s + 4)) ^ 2 ≠ 0 := by positivity
  rw [Matrix.det_fin_two]
  simp only [lengyelJacobianMatrix, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  field_simp [hs0, hs4, hx0]
  ring

/-- The Lengyel Jacobian matrix at the equilibrium has strictly positive determinant for `r > 0`
and `s > 0`. -/
theorem lengyelJacobianMatrix_det_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    0 < (lengyelJacobianMatrix r s).det := by
  rw [lengyelJacobianMatrix_det hs]
  positivity

/-- Trace of the Lengyel Jacobian matrix at the equilibrium for `s > 0`. -/
theorem lengyelJacobianMatrix_trace {r s : ℝ} (hs : 0 < s) :
    (lengyelJacobianMatrix r s).trace =
      -1 - 4 * (1 - (r * s / (s + 4)) ^ 2) / (s * (1 + (r * s / (s + 4)) ^ 2)) -
        s * (r * s / (s + 4)) / (1 + (r * s / (s + 4)) ^ 2) := by
  have hs0 : s ≠ 0 := hs.ne'
  have hx0 : 1 + (r * s / (s + 4)) ^ 2 ≠ 0 := by positivity
  rw [Matrix.trace_fin_two]
  simp only [lengyelJacobianMatrix, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  field_simp [hs0, hx0]
  ring

/-- Along the Lengyel Hopf bifurcation locus where the equilibrium Jacobian trace vanishes and
`r > 0`, `s > 0`, the Lengyel Jacobian matrix admits purely imaginary conjugate characteristic roots
$\pm i\sqrt{\det J}$ with strictly positive frequency $\sqrt{\det J} > 0$. -/
theorem lengyel_hopf_purely_imaginary_roots {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (htr : (lengyelJacobianMatrix r s).trace = 0) :
    0 < Real.sqrt (lengyelJacobianMatrix r s).det ∧
      ODE.IsPlanarCharRoot
        (lengyelJacobianMatrix r s 0 0) (lengyelJacobianMatrix r s 0 1)
        (lengyelJacobianMatrix r s 1 0) (lengyelJacobianMatrix r s 1 1)
        (Complex.I * Real.sqrt (lengyelJacobianMatrix r s).det) ∧
      ODE.IsPlanarCharRoot
        (lengyelJacobianMatrix r s 0 0) (lengyelJacobianMatrix r s 0 1)
        (lengyelJacobianMatrix r s 1 0) (lengyelJacobianMatrix r s 1 1)
        (-Complex.I * Real.sqrt (lengyelJacobianMatrix r s).det) := by
  have hdet : 0 < (lengyelJacobianMatrix r s).det := lengyelJacobianMatrix_det_pos hr hs
  have hω : 0 < Real.sqrt (lengyelJacobianMatrix r s).det := Real.sqrt_pos.mpr hdet
  have htr' : lengyelJacobianMatrix r s 0 0 + lengyelJacobianMatrix r s 1 1 = 0 := by
    simpa only [Matrix.trace_fin_two] using htr
  have hdet' :
      lengyelJacobianMatrix r s 0 0 * lengyelJacobianMatrix r s 1 1 -
        lengyelJacobianMatrix r s 0 1 * lengyelJacobianMatrix r s 1 0 =
          (lengyelJacobianMatrix r s).det :=
    (Matrix.det_fin_two _).symm
  have hsq :
      (Real.sqrt (lengyelJacobianMatrix r s).det : ℂ) ^ 2 =
        ((lengyelJacobianMatrix r s).det : ℂ) := by
    exact_mod_cast Real.sq_sqrt hdet.le
  refine ⟨hω, ?_, ?_⟩
  · rw [ODE.isPlanarCharRoot_iff, htr', hdet', Complex.ofReal_zero, zero_mul, sub_zero]
    calc
      (Complex.I * Real.sqrt (lengyelJacobianMatrix r s).det) ^ 2 +
          ((lengyelJacobianMatrix r s).det : ℂ)
        = Complex.I ^ 2 * (Real.sqrt (lengyelJacobianMatrix r s).det : ℂ) ^ 2 +
            ((lengyelJacobianMatrix r s).det : ℂ) := by ring
      _ = (-1) * ((lengyelJacobianMatrix r s).det : ℂ) +
            ((lengyelJacobianMatrix r s).det : ℂ) := by rw [Complex.I_sq, hsq]
      _ = 0 := by ring
  · rw [ODE.isPlanarCharRoot_iff, htr', hdet', Complex.ofReal_zero, zero_mul, sub_zero]
    calc
      (-Complex.I * Real.sqrt (lengyelJacobianMatrix r s).det) ^ 2 +
          ((lengyelJacobianMatrix r s).det : ℂ)
        = Complex.I ^ 2 * (Real.sqrt (lengyelJacobianMatrix r s).det : ℂ) ^ 2 +
            ((lengyelJacobianMatrix r s).det : ℂ) := by ring
      _ = (-1) * ((lengyelJacobianMatrix r s).det : ℂ) +
            ((lengyelJacobianMatrix r s).det : ℂ) := by rw [Complex.I_sq, hsq]
      _ = 0 := by ring

/-- Derivative of the Lengyel equilibrium Jacobian trace with respect to the parameter `r`
for `s > 0`. -/
theorem lengyel_trace_hasDerivAt (r : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r' ↦ (lengyelJacobianMatrix r' s).trace)
      ((16 * (r * s / (s + 4)) - s ^ 2 * (1 - (r * s / (s + 4)) ^ 2)) /
        ((s + 4) * (1 + (r * s / (s + 4)) ^ 2) ^ 2)) r := by
  have hs0 : s ≠ 0 := hs.ne'
  have hs4 : s + 4 ≠ 0 := by linarith
  set x₀ : ℝ := r * s / (s + 4)
  have hx0 : 1 + x₀ ^ 2 ≠ 0 := by positivity
  have hden1_ne : s * (1 + x₀ ^ 2) ≠ 0 := by positivity
  have hx : HasDerivAt (fun r' : ℝ ↦ r' * s / (s + 4)) (s / (s + 4)) r := by
    have h1 := ((hasDerivAt_id r).mul_const s).div_const (s + 4)
    refine h1.congr_deriv ?_
    ring
  have hx2 :
      HasDerivAt (fun r' : ℝ ↦ (r' * s / (s + 4)) ^ 2) (2 * x₀ * (s / (s + 4))) r := by
    refine (hx.pow 2).congr_deriv ?_
    dsimp [x₀]
    ring
  have hnum1 :
      HasDerivAt (fun r' : ℝ ↦ 4 * (1 + -(r' * s / (s + 4)) ^ 2))
        (4 * -(2 * x₀ * (s / (s + 4)))) r :=
    (hx2.neg.const_add (1 : ℝ)).const_mul 4
  have hden2 :
      HasDerivAt (fun r' : ℝ ↦ 1 + (r' * s / (s + 4)) ^ 2) (2 * x₀ * (s / (s + 4))) r :=
    hx2.const_add (1 : ℝ)
  have hden1 :
      HasDerivAt (fun r' : ℝ ↦ s * (1 + (r' * s / (s + 4)) ^ 2))
        (s * (2 * x₀ * (s / (s + 4)))) r :=
    hden2.const_mul s
  have hnum2 : HasDerivAt (fun r' : ℝ ↦ s * (r' * s / (s + 4))) (s * (s / (s + 4))) r :=
    hx.const_mul s
  have hq1 := (hnum1.div hden1 hden1_ne).neg.const_add (-1 : ℝ)
  have hq2 := (hnum2.div hden2 hx0).neg
  have hcomb :
      HasDerivAt
        (fun r' ↦
          (-1 + -(4 * (1 + -(r' * s / (s + 4)) ^ 2) / (s * (1 + (r' * s / (s + 4)) ^ 2)))) +
            -(s * (r' * s / (s + 4)) / (1 + (r' * s / (s + 4)) ^ 2)))
        ((16 * x₀ - s ^ 2 * (1 - x₀ ^ 2)) / ((s + 4) * (1 + x₀ ^ 2) ^ 2)) r := by
    refine (hq1.add hq2).congr_deriv ?_
    dsimp [x₀] at hx0 hden1_ne ⊢
    field_simp [hs0, hs4, hx0, hden1_ne]
    ring
  refine hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r' ↦ ?_)
  dsimp only
  rw [lengyelJacobianMatrix_trace hs]
  ring

/-- Rational Hopf bifurcation witness for the continuous Lengyel model at
`(r, s) = (22 / 3, 3 / 2)`, with equilibrium `(2, 10 / 3)`, vanishing Jacobian trace, positive
determinant `11 / 5`, and nonzero trace derivative with respect to `r` (Hopf transversality). -/
theorem lengyel_hopf_witness :
    lengyelEquilibrium (22 / 3) (3 / 2) = (2, 10 / 3) ∧
    (lengyelJacobianMatrix (22 / 3) (3 / 2)).trace = 0 ∧
    (lengyelJacobianMatrix (22 / 3) (3 / 2)).det = 11 / 5 ∧
    0 < (lengyelJacobianMatrix (22 / 3) (3 / 2)).det ∧
    deriv (fun r' ↦ (lengyelJacobianMatrix r' (3 / 2)).trace) (22 / 3) ≠ 0 := by
  have heq : lengyelEquilibrium (22 / 3) (3 / 2) = (2, 10 / 3) := by
    rw [lengyelEquilibrium_apply]
    ext <;> dsimp <;> norm_num
  have htr : (lengyelJacobianMatrix (22 / 3) (3 / 2)).trace = 0 := by
    rw [lengyelJacobianMatrix_trace (by norm_num)]
    norm_num
  have hdet : (lengyelJacobianMatrix (22 / 3) (3 / 2)).det = 11 / 5 := by
    rw [lengyelJacobianMatrix_det (by norm_num)]
    norm_num
  have hdet_pos : 0 < (lengyelJacobianMatrix (22 / 3) (3 / 2)).det :=
    lengyelJacobianMatrix_det_pos (by norm_num) (by norm_num)
  have htrans : deriv (fun r' ↦ (lengyelJacobianMatrix r' (3 / 2)).trace) (22 / 3) ≠ 0 := by
    rw [(lengyel_trace_hasDerivAt (22 / 3) (by norm_num)).deriv]
    norm_num
  exact ⟨heq, htr, hdet, hdet_pos, htrans⟩

/-- Tropical discretization step map of the Lengyel model with time-step parameters `dt1`, `dt2`
and reaction parameters `r`, `s`. -/
@[nolint defsWithUnderscore]
noncomputable def lengyelTropicalStep (dt1 dt2 r s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((dt2 * p.1 + dt1 * r) / (1 + dt1 * (4 * p.2 / (1 + p.1 ^ 2))),
    (p.2 + dt1 * p.1) / (1 + dt1 * (s * p.1 / (1 + p.1 ^ 2))))

/-- Coordinate evaluation of `lengyelTropicalStep`. -/
@[simp, grind =]
lemma lengyelTropicalStep_apply (dt1 dt2 r s x y : ℝ) :
    lengyelTropicalStep dt1 dt2 r s (x, y) =
      ((dt2 * x + dt1 * r) / (1 + dt1 * (4 * y / (1 + x ^ 2))),
        (y + dt1 * x) / (1 + dt1 * (s * x / (1 + x ^ 2)))) :=
  by rfl

/-- Continuous-time consistency of the tropical Lengyel discretization with `dt1 = dt` and
`dt2 = 1 - dt` as `dt → 0`: the first derivative with respect to `dt` at `dt = 0` equals
`lengyelVecField r s p`. -/
theorem lengyelTropicalStep_hasDerivAt_zero (r s : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun dt : ℝ ↦ (lengyelTropicalStep dt (1 - dt) r s p).1)
      (lengyelVecField r s p).1 0 ∧
    HasDerivAt (fun dt : ℝ ↦ (lengyelTropicalStep dt (1 - dt) r s p).2)
      (lengyelVecField r s p).2 0 := by
  rcases p with ⟨x, y⟩
  simp only [lengyelTropicalStep_apply, lengyelVecField_apply]
  constructor
  · have hnum : HasDerivAt (fun dt : ℝ ↦ (1 - dt) * x + dt * r) (r - x) 0 := by
      have h1 := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).mul_const
        x).add ((hasDerivAt_id (0 : ℝ)).mul_const r)
      refine h1.congr_deriv ?_
      ring
    have hden :
        HasDerivAt (fun dt : ℝ ↦ 1 + dt * (4 * y / (1 + x ^ 2)))
          (4 * y / (1 + x ^ 2)) 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (4 * y / (1 + x ^ 2)))
      refine h1.congr_deriv ?_
      ring
    refine (hnum.div hden (by norm_num)).congr_deriv ?_
    ring
  · have hnum : HasDerivAt (fun dt : ℝ ↦ y + dt * x) x 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) y).add ((hasDerivAt_id (0 : ℝ)).mul_const x)
      refine h1.congr_deriv ?_
      ring
    have hden :
        HasDerivAt (fun dt : ℝ ↦ 1 + dt * (s * x / (1 + x ^ 2)))
          (s * x / (1 + x ^ 2)) 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (s * x / (1 + x ^ 2)))
      refine h1.congr_deriv ?_
      ring
    refine (hnum.div hden (by norm_num)).congr_deriv ?_
    ring

/-- Intermediate max-plus evolution map obtained directly in the $\varepsilon \to 0^+$ ultradiscrete
limit of `lengyelTropicalStep`. -/
@[nolint defsWithUnderscore]
def lengyelIntermediateUltradiscrete (T M R S : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (max (M + p.1) (T + R) + max 0 (2 * p.1) - max 0 (max (2 * p.1) (T + p.2)),
    max p.2 (T + p.1) + max 0 (2 * p.1) - max 0 (max (2 * p.1) (T + S + p.1)))

/-- Coordinate evaluation of `lengyelIntermediateUltradiscrete`. -/
@[simp, grind =]
lemma lengyelIntermediateUltradiscrete_apply (T M R S X Y : ℝ) :
    lengyelIntermediateUltradiscrete T M R S (X, Y) =
      (max (M + X) (T + R) + max 0 (2 * X) - max 0 (max (2 * X) (T + Y)),
        max Y (T + X) + max 0 (2 * X) - max 0 (max (2 * X) (T + S + X))) :=
  by rfl

/-- Reduced ultradiscrete Lengyel evolution map with parameters `R` and `S`. -/
@[nolint defsWithUnderscore]
def lengyelUltradiscreteStep (R S : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (R - p.2 + max 0 (2 * p.1), -S + max 0 (2 * p.1))

/-- Coordinate evaluation of `lengyelUltradiscreteStep`. -/
@[simp, grind =]
lemma lengyelUltradiscreteStep_apply (R S X Y : ℝ) :
    lengyelUltradiscreteStep R S (X, Y) = (R - Y + max 0 (2 * X), -S + max 0 (2 * X)) :=
  by rfl

/-- Ultradiscrete limit of the tropical Lengyel step map: under exponential scaling of parameters
and state variables, $\varepsilon \log(\dots)$ converges to
`lengyelIntermediateUltradiscrete T M R S (X, Y)` as $\varepsilon \to 0^+$. -/
theorem tendsto_lengyelTropicalStep_ultradiscrete (T M R S X Y : ℝ) :
    Filter.Tendsto
      (fun ε : ℝ ↦
        let q := lengyelTropicalStep (Real.exp (T / ε)) (Real.exp (M / ε))
          (Real.exp (R / ε)) (Real.exp (S / ε)) (Real.exp (X / ε), Real.exp (Y / ε))
        (ε * Real.log q.1, ε * Real.log q.2))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (lengyelIntermediateUltradiscrete T M R S (X, Y))) := by
  have hrew1 :
      (fun ε : ℝ ↦
        ε * Real.log ((Real.exp (M / ε) * Real.exp (X / ε) +
          Real.exp (T / ε) * Real.exp (R / ε)) /
          (1 + Real.exp (T / ε) * (4 * Real.exp (Y / ε) / (1 + Real.exp (X / ε) ^ 2))))) =
      fun ε : ℝ ↦
        ε * Real.log (Real.exp ((M + X) / ε) + Real.exp ((T + R) / ε)) +
        ε * Real.log (Real.exp (0 / ε) + Real.exp (2 * X / ε)) -
        ε * Real.log (1 * Real.exp (0 / ε) + 1 * Real.exp (2 * X / ε) +
          4 * Real.exp ((T + Y) / ε)) := by
    ext ε
    have hx2 : 1 + Real.exp (X / ε) ^ 2 ≠ 0 := by positivity
    have hq :
        (Real.exp (M / ε) * Real.exp (X / ε) + Real.exp (T / ε) * Real.exp (R / ε)) /
            (1 + Real.exp (T / ε) * (4 * Real.exp (Y / ε) / (1 + Real.exp (X / ε) ^ 2))) =
          ((Real.exp ((M + X) / ε) + Real.exp ((T + R) / ε)) *
              (Real.exp (0 / ε) + Real.exp (2 * X / ε))) /
            (1 * Real.exp (0 / ε) + 1 * Real.exp (2 * X / ε) + 4 * Real.exp ((T + Y) / ε)) := by
      rw [← exp_sq_div X ε, ← exp_mul_exp_div M X ε, ← exp_mul_exp_div T R ε,
        ← exp_mul_exp_div T Y ε, zero_div, Real.exp_zero, one_mul, one_mul]
      field_simp [hx2]
    rw [hq, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), mul_sub, mul_add]
  have hrew2 :
      (fun ε : ℝ ↦
        ε * Real.log ((Real.exp (Y / ε) + Real.exp (T / ε) * Real.exp (X / ε)) /
          (1 + Real.exp (T / ε) * (Real.exp (S / ε) * Real.exp (X / ε) /
            (1 + Real.exp (X / ε) ^ 2))))) =
      fun ε : ℝ ↦
        ε * Real.log (Real.exp (Y / ε) + Real.exp ((T + X) / ε)) +
        ε * Real.log (Real.exp (0 / ε) + Real.exp (2 * X / ε)) -
        ε * Real.log (Real.exp (0 / ε) + Real.exp (2 * X / ε) +
          Real.exp ((T + S + X) / ε)) := by
    ext ε
    have hx2 : 1 + Real.exp (X / ε) ^ 2 ≠ 0 := by positivity
    have hq :
        (Real.exp (Y / ε) + Real.exp (T / ε) * Real.exp (X / ε)) /
            (1 + Real.exp (T / ε) * (Real.exp (S / ε) * Real.exp (X / ε) /
              (1 + Real.exp (X / ε) ^ 2))) =
          ((Real.exp (Y / ε) + Real.exp ((T + X) / ε)) *
              (Real.exp (0 / ε) + Real.exp (2 * X / ε))) /
            (Real.exp (0 / ε) + Real.exp (2 * X / ε) + Real.exp ((T + S + X) / ε)) := by
      rw [← exp_sq_div X ε, ← exp_mul_exp_div T X ε, add_assoc T S X,
        ← exp_mul_exp_div T (S + X) ε, ← exp_mul_exp_div S X ε, zero_div, Real.exp_zero]
      field_simp [hx2]
    rw [hq, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), mul_sub, mul_add]
  have ht1 :
      Filter.Tendsto
        (fun ε : ℝ ↦
          ε * Real.log (Real.exp ((M + X) / ε) + Real.exp ((T + R) / ε)) +
          ε * Real.log (Real.exp (0 / ε) + Real.exp (2 * X / ε)) -
          ε * Real.log (1 * Real.exp (0 / ε) + 1 * Real.exp (2 * X / ε) +
            4 * Real.exp ((T + Y) / ε)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (max (M + X) (T + R) + max 0 (2 * X) - max 0 (max (2 * X) (T + Y)))) :=
    ((tendsto_mul_log_exp_add_exp (M + X) (T + R)).add
      (tendsto_mul_log_exp_add_exp 0 (2 * X))).sub
      (tendsto_mul_log_weighted_three_exp zero_lt_one zero_lt_one (by norm_num) 0 (2 * X) (T + Y))
  have ht2 :
      Filter.Tendsto
        (fun ε : ℝ ↦
          ε * Real.log (Real.exp (Y / ε) + Real.exp ((T + X) / ε)) +
          ε * Real.log (Real.exp (0 / ε) + Real.exp (2 * X / ε)) -
          ε * Real.log (Real.exp (0 / ε) + Real.exp (2 * X / ε) +
            Real.exp ((T + S + X) / ε)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (max Y (T + X) + max 0 (2 * X) - max 0 (max (2 * X) (T + S + X)))) :=
    ((tendsto_mul_log_exp_add_exp Y (T + X)).add
      (tendsto_mul_log_exp_add_exp 0 (2 * X))).sub
      (tendsto_mul_log_three_exp 0 (2 * X) (T + S + X))
  rw [← hrew1] at ht1
  rw [← hrew2] at ht2
  simpa only [lengyelTropicalStep_apply, lengyelIntermediateUltradiscrete_apply, nhds_prod_eq] using
    ht1.prodMk ht2

/-- Counterexample to the unguarded Lengyel ultradiscrete reduction bound: at
`(R, S, M, T, X, Y) = (0, 1, -1, 1, 1, -2)`, the bound
`max 0 (max (X + M - R) (max (Y - X) (|X| - S))) ≤ T` holds, yet the first coordinate of
`lengyelIntermediateUltradiscrete T M R S (X, Y)` evaluates to `1` while that of
`lengyelUltradiscreteStep R S (X, Y)` evaluates to `4`. -/
theorem lengyel_paper_bound_counterexample :
    ∃ R S M T X Y : ℝ,
      max 0 (max (X + M - R) (max (Y - X) (|X| - S))) ≤ T ∧
        (lengyelIntermediateUltradiscrete T M R S (X, Y)).1 ≠
          (lengyelUltradiscreteStep R S (X, Y)).1 := by
  refine ⟨0, 1, -1, 1, 1, -2, ?_, ?_⟩
  · norm_num
  · norm_num [lengyelIntermediateUltradiscrete_apply, lengyelUltradiscreteStep_apply]

/-- Incompatibility of `0 ≤ T` with the exponential time-step parameterization
$\Delta t = \exp(T/\varepsilon)$ and $1 - \Delta t = \exp(M/\varepsilon)$ for $\varepsilon > 0$. -/
theorem lengyel_exp_param_inconsistent_of_nonneg {ε T M dt : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) :
    ¬ (dt = Real.exp (T / ε) ∧ 1 - dt = Real.exp (M / ε)) := by
  rintro ⟨rfl, hM⟩
  have h1 : 1 ≤ Real.exp (T / ε) := Real.one_le_exp (div_nonneg hT hε.le)
  have h2 : 0 < Real.exp (M / ε) := Real.exp_pos (M / ε)
  linarith

/-- Any triple `(T, X, Y)` realizing the tropical denominator and numerator reductions
`max 0 (max (2 * X) (T + Y)) = T + Y` and `max Y (T + X) = T + X` necessarily satisfies
`|X| / 2 ≤ T` (and in particular `0 ≤ T`). -/
theorem lengyel_reduction_forces_nonneg_T {T X Y : ℝ}
    (hden : max 0 (max (2 * X) (T + Y)) = T + Y)
    (hnum : max Y (T + X) = T + X) :
    |X| / 2 ≤ T := by
  have h0 : 0 ≤ T + Y := (le_max_left 0 (max (2 * X) (T + Y))).trans_eq hden
  have h2X : 2 * X ≤ T + Y :=
    (le_max_left (2 * X) (T + Y)).trans ((le_max_right 0 (max (2 * X) (T + Y))).trans_eq hden)
  have hY : Y ≤ T + X := (le_max_left Y (T + X)).trans_eq hnum
  have hneg : -X ≤ 2 * T := by linarith
  have hpos : X ≤ 2 * T := by linarith
  rw [div_le_iff₀ (by norm_num), abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Sharp repaired reduction of the intermediate ultradiscrete Lengyel map to
`lengyelUltradiscreteStep` once the missing lower bound `max 0 (2 * X) - Y ≤ T` is included. -/
theorem lengyelIntermediateUltradiscrete_eq_repaired {T M R S X Y : ℝ}
    (hT : max 0 (max (X + M - R) (max (max 0 (2 * X) - Y) (max (Y - X) (|X| - S)))) ≤ T) :
    lengyelIntermediateUltradiscrete T M R S (X, Y) = lengyelUltradiscreteStep R S (X, Y) := by
  have h1 : M + X ≤ T + R := by
    have h := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hT)
    linarith
  have h2 : max 0 (2 * X) ≤ T + Y := by
    have h := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT))
    linarith
  have h0TY : 0 ≤ T + Y := le_trans (le_max_left 0 (2 * X)) h2
  have h2XTY : 2 * X ≤ T + Y := le_trans (le_max_right 0 (2 * X)) h2
  have h3 : Y ≤ T + X := by
    have h := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT)))
    linarith
  have h4 : |X| ≤ T + S := by
    have h := le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT)))
    linarith
  have h0TSX : 0 ≤ T + S + X := by linarith [neg_le_abs X]
  have h2XTSX : 2 * X ≤ T + S + X := by linarith [le_abs_self X]
  simp only [lengyelIntermediateUltradiscrete_apply, lengyelUltradiscreteStep_apply,
    max_eq_right h1, max_eq_right h2XTY, max_eq_right h0TY, max_eq_right h3,
    max_eq_right h2XTSX, max_eq_right h0TSX]
  ext <;> dsimp <;> ring

/-- Plane reflection involution $(x, y) \mapsto (x, -y)$ as an equivalence. -/
@[expose, nolint defsWithUnderscore]
def yNegEquiv : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Pointwise evaluation of `yNegEquiv`. -/
@[simp, grind =]
lemma yNegEquiv_apply (p : ℝ × ℝ) : yNegEquiv p = (p.1, -p.2) :=
  by rfl

/-- Inverse evaluation of `yNegEquiv`. -/
@[simp, grind =]
lemma yNegEquiv_symm_apply (p : ℝ × ℝ) : yNegEquiv.symm p = (p.1, -p.2) :=
  by rfl

/-- Plane reflection involution $(x, y) \mapsto (x, -y)$ as a homeomorphism. -/
@[expose, nolint defsWithUnderscore]
def yNegHomeomorph : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toEquiv := yNegEquiv
  continuous_toFun := continuous_fst.prodMk continuous_snd.neg
  continuous_invFun := continuous_fst.prodMk continuous_snd.neg

/-- Underlying equivalence of `yNegHomeomorph`. -/
@[simp, grind =]
lemma yNegHomeomorph_toEquiv : yNegHomeomorph.toEquiv = yNegEquiv :=
  by rfl

/-- Pointwise evaluation of `yNegHomeomorph`. -/
@[simp, grind =]
lemma yNegHomeomorph_apply (p : ℝ × ℝ) : yNegHomeomorph p = (p.1, -p.2) :=
  by rfl

/-- Inverse evaluation of `yNegHomeomorph`. -/
@[simp, grind =]
lemma yNegHomeomorph_symm_apply (p : ℝ × ℝ) : yNegHomeomorph.symm p = (p.1, -p.2) :=
  by rfl

/-- Conjugacy of the reduced ultradiscrete Lengyel map at `(R, S) = (0, B)` under `yNegEquiv`
to the normal-form ultradiscrete Hopf map. -/
theorem lengyelUltradiscreteStep_conj (B : ℝ) (p : ℝ × ℝ) :
    yNegEquiv (lengyelUltradiscreteStep 0 B (yNegEquiv p)) =
      (p.2 + max 0 (2 * p.1), B - max 0 (2 * p.1)) := by
  rcases p with ⟨x, y⟩
  simp only [yNegEquiv_apply, lengyelUltradiscreteStep_apply]
  ext <;> dsimp <;> ring

/-- Iterated conjugacy of the reduced ultradiscrete Lengyel map at `(R, S) = (0, B)` under
`yNegEquiv` for all discrete time steps `n : ℕ`. -/
theorem lengyelUltradiscreteStep_iterate_conj (B : ℝ) (p : ℝ × ℝ) :
    ∀ n : ℕ,
      yNegEquiv ((lengyelUltradiscreteStep 0 B)^[n] (yNegEquiv p)) =
        (fun q : ℝ × ℝ ↦ (q.2 + max 0 (2 * q.1), B - max 0 (2 * q.1)))^[n] p := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hstep :
        yNegEquiv
            (lengyelUltradiscreteStep 0 B ((lengyelUltradiscreteStep 0 B)^[n] (yNegEquiv p))) =
          (fun q : ℝ × ℝ ↦ (q.2 + max 0 (2 * q.1), B - max 0 (2 * q.1)))
            (yNegEquiv ((lengyelUltradiscreteStep 0 B)^[n] (yNegEquiv p))) := by
      have hid :
          (lengyelUltradiscreteStep 0 B)^[n] (yNegEquiv p) =
            yNegEquiv (yNegEquiv ((lengyelUltradiscreteStep 0 B)^[n] (yNegEquiv p))) := by
        simp
      nth_rw 1 [hid]
      exact lengyelUltradiscreteStep_conj B _
    rw [hstep, ih]

end LengyelModel

end Papers.arxiv_2103_16777

end
