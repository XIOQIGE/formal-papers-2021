module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei D. Polyanin, Alexei I. Zhurov,
   "Exact solutions to homogeneous and quasi-homogeneous systems of nonlinear ODEs",
   arXiv:2107.10759 (v1), https://arxiv.org/abs/2107.10759. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10759.PolynomialHomogeneousSystems

/-!
# Example 2 Constraint Counterexample

Genuine-carrier counterexample to the misprinted algebraic constraint in Example 2 of
`homogeneous-systems-arxiv.tex` (`arXiv:2107.10759v1`, lines 216–217):

```tex
Ca_n = (1-M)\sum_{\mu_1+\cdots+\mu_N=M} c_{n\mu_1\ldots\mu_N} a_1^{m_1}\ldots a_N^{m_N}
```

In Example 2, the exponents on $a_1, \dots, a_N$ are misprinted as $m_1, \dots, m_N$ (the
quasi-homogeneous exponents from System Eq. (1), all equal to $m = M - 1$ in Example 1)
instead of the summation multi-index exponents $\mu_1, \dots, \mu_N$.

## Main declarations

* `Papers.arxiv_2107_10759.example2_printed_constraint_counterexample`: concrete $N = 2$,
  degree $M = 2$ ($m_0 = m_1 = 1$) homogeneous polynomial system
  $x'_0 = x_1^2,\; x'_1 = 2 x_1^2$ with initial values $a = (1, 2)$ and $C = -4$,
  proving simultaneously that:
  1. $x_i(t) = a_i (1 + C t)^{1/(1-M)}$ satisfies the ODE system `IsPolyHomogFirstOrderAt`
     on $\{ t \mid 0 < 1 + C t \}$ (and `IsHomogFirstOrderDivNatAt`, `IsHomogFirstOrderIntAt 1`),
  2. the repaired algebraic constraints with exponents $\mu_l$ hold, and
  3. the literal printed constraint with exponents $m_l = 1$ fails for $i = 0$
     ($-4 \ne -2$, and likewise for $i = 1$ since $-8 \ne -4$).

## Source correspondence

* `homogeneous-systems-arxiv.tex`, Example 2 (L209–L219):
  `example2_printed_constraint_counterexample` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2107_10759

open Real MvPolynomial

/-- Genuine counterexample to the literal algebraic constraint printed in Example 2
(`homogeneous-systems-arxiv.tex`, L216–L217): consider the $N = 2$ degree-$M = 2$ ($m = 1$)
homogeneous polynomial system $x'_0 = x_1^2$, $x'_1 = 2 x_1^2$ with $a = (1, 2)$ and $C = -4$.
The curve $x_i(t) = a_i (1 - 4 t)^{-1}$ solves the system on $\{ t \mid 0 < 1 - 4 t \}$ (in
polynomial, factored `g`, and homogeneous `m = 1` forms) and satisfies the repaired constraint
with exponents $\mu_l$, while violating the literal printed constraint
$C a_0 = (1 - M) \sum_{\mu} c_{0,\mu} a_0^{m_0} a_1^{m_1}$ ($-4 \ne -2$). -/
theorem example2_printed_constraint_counterexample :
    let M : ℕ := 2
    let m : Fin 2 → ℕ := fun _ ↦ 1
    let F : Fin 2 → (Fin 1 → ℝ) → ℝ := ![fun u ↦ u 0 ^ 2, fun _ ↦ 2]
    let g : Fin 2 → MvPolynomial (Fin 1) ℝ := ![X 0 ^ 2, C 2 * X 0 ^ 2]
    let P : Fin 2 → MvPolynomial (Fin 2) ℝ := ![X 1 ^ 2, C 2 * X 1 ^ 2]
    let a : Fin 2 → ℝ := ![1, 2]
    let Cparam : ℝ := -4
    (∀ i : Fin 2, 0 < a i) ∧
    (∀ i : Fin 2, (P i).IsHomogeneous M) ∧
    (∀ i : Fin 2, TauCeti.dehomogenize 0 (P i) = g i) ∧
    (∀ t : ℝ, 0 < 1 + Cparam * t →
      IsPolyHomogFirstOrderAt P
        (fun i s ↦ a i * (1 + Cparam * s) ^ (1 / (1 - (M : ℝ)))) t ∧
      IsHomogFirstOrderDivNatAt M (fun i u ↦ MvPolynomial.eval u (g i))
        (fun i s ↦ a i * (1 + Cparam * s) ^ (1 / (1 - (M : ℝ)))) t ∧
      IsHomogFirstOrderIntAt ((M : ℤ) - 1) F
        (fun i s ↦ a i * (1 + Cparam * s) ^ (1 / (1 - (M : ℝ)))) t) ∧
    (∀ i : Fin 2,
      Cparam * a i = (1 - (M : ℝ)) *
        ∑ μ ∈ (P i).support, (P i).coeff μ * ∏ l : Fin 2, a l ^ μ l) ∧
    ¬ (Cparam * a 0 = (1 - (M : ℝ)) *
        ∑ μ ∈ (P 0).support, (P 0).coeff μ * ∏ l : Fin 2, a l ^ m l) := by
  intro M m F g P a Cparam
  have ha_pos : ∀ i : Fin 2, 0 < a i := by intro i; fin_cases i <;> norm_num [a]
  have hPhom : ∀ i : Fin 2, (P i).IsHomogeneous M := by
    intro i
    fin_cases i
    · simpa [P, M] using (isHomogeneous_X ℝ (1 : Fin 2)).pow 2
    · simpa [P, M] using ((isHomogeneous_X ℝ (1 : Fin 2)).pow 2).C_mul 2
  have hPdehom : ∀ i : Fin 2, TauCeti.dehomogenize 0 (P i) = g i := by
    intro i
    fin_cases i <;> simp [P, g]
  have hrepaired : ∀ i : Fin 2,
      Cparam * a i = (1 - (M : ℝ)) *
        ∑ μ ∈ (P i).support, (P i).coeff μ * ∏ l : Fin 2, a l ^ μ l := by
    intro i
    have hsum_eq : (P i).eval a =
        ∑ μ ∈ (P i).support, (P i).coeff μ * ∏ l : Fin 2, a l ^ μ l := by
      rw [MvPolynomial.eval_eq]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      congr 1
      refine Finset.prod_subset (Finset.subset_univ μ.support) fun l _ hl ↦ ?_
      have h0 : μ l = 0 := Finsupp.notMem_support_iff.mp hl
      simp [h0]
    rw [← hsum_eq]
    fin_cases i <;> simp [P, a, Cparam, M] <;> norm_num
  have hsol : ∀ t : ℝ, 0 < 1 + Cparam * t →
      IsPolyHomogFirstOrderAt P
        (fun i s ↦ a i * (1 + Cparam * s) ^ (1 / (1 - (M : ℝ)))) t ∧
      IsHomogFirstOrderDivNatAt M (fun i u ↦ MvPolynomial.eval u (g i))
        (fun i s ↦ a i * (1 + Cparam * s) ^ (1 / (1 - (M : ℝ)))) t ∧
      IsHomogFirstOrderIntAt ((M : ℤ) - 1) F
        (fun i s ↦ a i * (1 + Cparam * s) ^ (1 / (1 - (M : ℝ)))) t := by
    intro t ht
    have hM : M ≠ 1 := by decide
    have ha0 : a 0 ≠ 0 := (ha_pos 0).ne'
    have hx0 : a 0 * (1 + Cparam * t) ^ (1 / (1 - (M : ℝ))) ≠ 0 :=
      mul_ne_zero ha0 (rpow_pos_of_pos ht _).ne'
    have hFG : ∀ i u, (Fin.insertNth (α := fun _ ↦ ℝ) 0 1 u i) ^ M * F i u =
        MvPolynomial.eval u (g i) := by
      intro i u
      fin_cases i
      · simp [Fin.insertNth_apply_same, F, g, M]
      · change (Fin.insertNth (α := fun _ ↦ ℝ) 0 1 u (Fin.succAbove 0 0)) ^ M * F 1 u =
          MvPolynomial.eval u (g 1)
        rw [Fin.insertNth_apply_succAbove]
        simp [F, g, M]; ring
    have hdiv : IsHomogFirstOrderDivNatAt M (fun i u ↦ MvPolynomial.eval u (g i))
        (fun i s ↦ a i * (1 + Cparam * s) ^ (1 / (1 - (M : ℝ)))) t :=
      (homogFirstOrderDivNat_poly_power_sol_iff hM hPhom hPdehom ha0 Cparam ht).mpr hrepaired
    refine ⟨(polyHomogFirstOrder_power_sol_sum_iff hM hPhom a Cparam ht).mpr hrepaired, hdiv, ?_⟩
    rw [homogFirstOrderInt_iff_divNat M F hx0]
    simpa only [hFG] using hdiv
  have hcounter : ¬ (Cparam * a 0 = (1 - (M : ℝ)) *
      ∑ μ ∈ (P 0).support, (P 0).coeff μ * ∏ l : Fin 2, a l ^ m l) := by
    have hP0 : P 0 = monomial (Finsupp.single (1 : Fin 2) 2) (1 : ℝ) := by
      simp [P, X_pow_eq_monomial]
    have hsup : (P 0).support = {Finsupp.single (1 : Fin 2) 2} := by
      rw [hP0, support_monomial]
      simp
    rw [hsup, Finset.sum_singleton, hP0, coeff_monomial]
    simp [a, m, Cparam, M]
    norm_num
  exact ⟨ha_pos, hPhom, hPdehom, hsol, hrepaired, hcounter⟩

end Papers.arxiv_2107_10759
