module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tania Biswas, Sayantan Maity, Abhijit
   Banerjee, "On transcendental meromorphic solutions of certain types of differential
   equations", arXiv:2103.14893, https://arxiv.org/abs/2103.14893. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14893.Defs
public import Papers.arxiv_2103_14893.Examples

import PaperLib.Analysis.Nevanlinna.BorelTheorem
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Errata Counterexamples for `arXiv:2103.14893`

Compiling counterexamples on canonical carriers witnessing every source discrepancy documented in
`README.md ## Formalization Notes`.

## Main declarations

* `Papers.arxiv_2103_14893.erratum_IB_counterexample`: counterexample to the verbatim
  rearrangement condition `p_i e^{α_i} = p_{τ_{i-1}} e^{α_{τ_{i-1}}}` in Theorem 2.1 `(IB)`.
* `Papers.arxiv_2103_14893.erratum_IIB_counterexample`: counterexample `f(z) = z exp z` to the
  unswapped `(p_1, p_2)` conclusion in Theorem 2.1 `(IIB)(ii)`.
* `Papers.arxiv_2103_14893.erratum_IIC_counterexample`: counterexample to the verbatim
  identity-index rearrangement condition in Theorem 2.1 `(IIC)`.
* `Papers.arxiv_2103_14893.erratum_lemma33_counterexample`: counterexample `1 * exp 0 +
  0 * exp z = 1` at `ρ = 0` to the verbatim statement of Lemma 3.3 omitting the condition on
  individual `g_j`.
* `Papers.arxiv_2103_14893.erratum_theoremD_counterexample`: counterexample at `k = 2, n = 4,
  d = 1` to the strict bound `1 ≤ t < d` in the quoted Theorem D.

## Source correspondence

* `main.tex` (`arXiv:2103.14893`):
  - Theorem `D` (lines 92--95): `erratum_theoremD_counterexample`.
  - Theorem `2.1` `(IB)` (line 138): `erratum_IB_counterexample`.
  - Theorem `2.1` `(IIB)(ii)` (line 150): `erratum_IIB_counterexample`.
  - Theorem `2.1` `(IIC)` (line 156): `erratum_IIC_counterexample`.
  - Lemma `3.3` (lines 194--195): `erratum_lemma33_counterexample`.
-/

public noncomputable section

namespace Papers.arxiv_2103_14893

open Filter MeromorphicOn Polynomial ValueDistribution

private lemma evalRatFunc_pow_eventuallyEq' (r : RatFunc ℂ) (m : ℕ) :
    evalRatFunc (r ^ m) =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc r z ^ m := by
  induction m with
  | zero => filter_upwards with z; simp
  | succ m ih =>
    rw [pow_succ]
    filter_upwards [evalRatFunc_mul_eventuallyEq (r ^ m) r, ih] with z h1 h2
    rw [h1, h2, pow_succ]

/-- Erratum 1 counterexample (`Theorem 2.1 (IB)`, `main.tex` line 138): permuting the two RHS
terms of `example_IB_k2_n4` satisfies all hypotheses of `(IB)`, yet the paper's verbatim
condition `p_i e^{α_i} = p_{τ_{i-1}} e^{α_{τ_{i-1}}}` forces `τ = id` and fails (even after
weakening `∀ A₀` to `∃ A₀`). -/
theorem erratum_IB_counterexample :
    let f : ℂ → ℂ := fun z ↦ (z / (z + 1)) * Complex.exp (z ^ 2 + 2)
    let P : MvPolynomial ℕ (RatFunc ℂ) := MvPolynomial.X 1
    let p : Fin 2 → RatFunc ℂ :=
      ![(2 * RatFunc.X ^ 2 * (RatFunc.X + 1) + 1) / (RatFunc.X + 1) ^ 2,
        RatFunc.C (Complex.exp 3) * (RatFunc.X / (RatFunc.X + 1)) ^ 4]
    let α : Fin 2 → ℂ[X] := ![Polynomial.X ^ 2 + 2, 4 * Polynomial.X ^ 2 + 5]
    P.totalDegree ≤ 4 - 2 - 1 ∧ HasNonConstDistinctExps p α ∧ HasFinitePoles f ∧
      satisfiesEq21 0 P p α 4 f ∧
      ¬ ∃ (q : RatFunc ℂ) (Q : ℂ[X]),
        q ≠ 0 ∧ 1 ≤ Q.natDegree ∧
        (f =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z)) ∧
        ∃ (τ : Equiv.Perm (Fin 2)) (A₀ : ℂ),
          (∀ i : Fin 2,
            (fun z ↦ evalRatFunc (p i) z * Complex.exp ((α i).eval z)) =ᶠ[codiscrete ℂ]
              fun z ↦ evalRatFunc (p (τ i)) z * Complex.exp ((α (τ i)).eval z)) ∧
          q ^ 4 = RatFunc.C (Complex.exp (-A₀)) * p (τ 0) ∧
          (4 : ℂ) • Q.derivative = (α (τ 0)).derivative := by
  intro f P p α
  obtain ⟨hdeg, hRHS₀, hf_poles, hsat₀⟩ := example_IB_k2_n4
  let p₀ : Fin 2 → RatFunc ℂ :=
    ![RatFunc.C (Complex.exp 3) * (RatFunc.X / (RatFunc.X + 1)) ^ 4,
      (2 * RatFunc.X ^ 2 * (RatFunc.X + 1) + 1) / (RatFunc.X + 1) ^ 2]
  let α₀ : Fin 2 → ℂ[X] := ![4 * Polynomial.X ^ 2 + 5, Polynomial.X ^ 2 + 2]
  have hp_swap : ∀ i : Fin 2, p i = p₀ (Equiv.swap 0 1 i) := fun i ↦ by fin_cases i <;> rfl
  have hα_swap : ∀ i : Fin 2, α i = α₀ (Equiv.swap 0 1 i) := fun i ↦ by fin_cases i <;> rfl
  obtain ⟨hp0_ne, hα0_deg, hα0_diff⟩ := (hasNonConstDistinctExps_iff p₀ α₀).mp hRHS₀
  have hRHS : HasNonConstDistinctExps p α := by
    rw [hasNonConstDistinctExps_iff]
    refine ⟨fun i ↦ hp_swap i ▸ hp0_ne _, fun i ↦ hα_swap i ▸ hα0_deg _, fun i j hij ↦ ?_⟩
    rw [hα_swap i, hα_swap j]
    exact hα0_diff _ _ ((Equiv.swap (0 : Fin 2) 1).injective.ne hij)
  have hsat : satisfiesEq21 0 P p α 4 f := by
    rw [satisfiesEq21_iff] at hsat₀ ⊢
    filter_upwards [hsat₀] with z hz
    rw [hz]
    simp only [expRatSum_def, Fin.sum_univ_two, p, α, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨hdeg, hRHS, hf_poles, hsat, ?_⟩
  rintro ⟨q, Q, -, _, hf_eq, τ, A₀, hperm, _, hQ_deriv⟩
  have htau0 : τ 0 = 0 := by
    by_contra hne
    have htau0_1 : τ 0 = 1 := Fin.ext (by
      have hlt := (τ 0).isLt
      have hne0 : (τ 0).val ≠ 0 := fun hv ↦ hne (Fin.ext hv)
      omega)
    have h01 := hperm 0
    rw [htau0_1] at h01
    have heq2 : (fun z : ℂ ↦
        ∑ i : Fin 2, evalRatFunc (![p 0, -p 1] i) z * Complex.exp ((α i).eval z))
        =ᶠ[codiscrete ℂ] evalRatFunc 0 := by
      filter_upwards [h01] with z hz
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, evalRatFunc_neg,
        evalRatFunc_zero]
      linear_combination hz
    obtain ⟨hp_ne, hα_deg, hα_diff⟩ := (hasNonConstDistinctExps_iff p α).mp hRHS
    obtain ⟨-, hc⟩ := ratFunc_exp_poly_eq_zero_of_distinct hα_deg hα_diff heq2
    exact hp_ne 0 (by simpa using hc 0)
  have hmatch_f : (fun z ↦ ∑ _i : Fin 1,
      evalRatFunc (RatFunc.X / (RatFunc.X + 1)) z *
        Complex.exp ((Polynomial.X ^ 2 + 2 : ℂ[X]).eval z)) =ᶠ[codiscrete ℂ]
      fun z ↦ ∑ _j : Fin 1, evalRatFunc q z * Complex.exp (Q.eval z) := by
    filter_upwards [hf_eq, evalRatFunc_div_eventuallyEq RatFunc.X (RatFunc.X + 1),
      evalRatFunc_add_eventuallyEq RatFunc.X 1] with z hz hd ha
    simp only [Fin.sum_univ_one, hd, ha, evalRatFunc_X, evalRatFunc_one, eval_add, eval_pow,
      eval_X, eval_ofNat]
    dsimp only [f] at hz
    exact hz
  have hxp1_ne : (Polynomial.X + 1 : ℂ[X]) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (Polynomial.eval 0) h0; norm_num at h1
  have hrxp1_ne : (RatFunc.X + 1 : RatFunc ℂ) ≠ 0 := by
    simpa [RatFunc.algebraMap_X] using RatFunc.algebraMap_ne_zero hxp1_ne
  obtain ⟨-, hm, -⟩ := ratFunc_exp_poly_matching
    (p := fun _ : Fin 1 ↦ RatFunc.X / (RatFunc.X + 1))
    (α := fun _ : Fin 1 ↦ Polynomial.X ^ 2 + 2)
    (q := fun _ : Fin 1 ↦ q) (β := fun _ : Fin 1 ↦ Q)
    (fun _ ↦ div_ne_zero RatFunc.X_ne_zero hrxp1_ne)
    (fun _ ↦ by
      have h : (Polynomial.X ^ 2 + 2 : ℂ[X]).natDegree = 2 := by compute_degree!
      omega)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) hmatch_f
  obtain ⟨-, c, hc, -⟩ := hm 0
  have hdQ : Q.derivative = 2 * Polynomial.X := by
    have hd := congrArg Polynomial.derivative hc
    simp only [Polynomial.derivative_add, Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.derivative_ofNat, Polynomial.derivative_C,
      Nat.cast_ofNat, map_ofNat, add_zero, mul_one] at hd
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one] at hd
    linear_combination -hd
  rw [htau0, hdQ] at hQ_deriv
  have hcoef := congrArg (fun g : ℂ[X] ↦ g.coeff 1) hQ_deriv
  simp only [α, Matrix.cons_val_zero, Polynomial.derivative_add, Polynomial.derivative_pow,
    Polynomial.derivative_X, Polynomial.derivative_ofNat, add_zero] at hcoef
  norm_num at hcoef

/-- Erratum 2 counterexample (`Theorem 2.1 (IIB)(ii)`, `main.tex` line 150): `f(z) = z exp z`
solves `f^6 + f^4 f' = z^4(z+1) e^(5z) + z^6 e^(6z)` (`k = 2, n = 6, a = 1, P_d = 0`),
satisfying all hypotheses of `(IIB)`, yet falsifying both branch `(i)` and verbatim branch `(ii)`
(where `p₁` and `p₂` were not swapped). -/
theorem erratum_IIB_counterexample :
    let f : ℂ → ℂ := fun z ↦ z * Complex.exp z
    let p : Fin 2 → RatFunc ℂ := ![RatFunc.X ^ 4 * (RatFunc.X + 1), RatFunc.X ^ 6]
    let α : Fin 2 → ℂ[X] := ![5 * Polynomial.X, 6 * Polynomial.X]
    HasNonConstDistinctExps p α ∧ HasFinitePoles f ∧ satisfiesEq21 1 0 p α 6 f ∧
      ¬ ∃ (q : RatFunc ℂ) (Q : ℂ[X]),
        q ≠ 0 ∧ 1 ≤ Q.natDegree ∧
        (f =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z)) ∧
        (((∃ B₁ B₂ : ℂ,
            q ^ 6 = RatFunc.C (Complex.exp (-B₁)) * p 0 ∧
            RatFunc.C (1 : ℂ) * q ^ 4 *
              (ratFuncDeriv q + q * algebraMap ℂ[X] (RatFunc ℂ) Q.derivative) =
              RatFunc.C (Complex.exp (-B₂)) * p 1 ∧
            (5 : ℂ) • (α 0).derivative = (6 : ℂ) • (α 1).derivative)) ∨
         (∃ B₁ B₂ : ℂ,
            q ^ 6 = RatFunc.C (Complex.exp (-B₁)) * p 0 ∧
            RatFunc.C (1 : ℂ) * q ^ 4 *
              (ratFuncDeriv q + q * algebraMap ℂ[X] (RatFunc ℂ) Q.derivative) =
              RatFunc.C (Complex.exp (-B₂)) * p 1 ∧
            (6 : ℂ) • (α 0).derivative = (5 : ℂ) • (α 1).derivative)) := by
  intro f p α
  have hxp1_ne : (Polynomial.X + 1 : ℂ[X]) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (Polynomial.eval 0) h0; norm_num at h1
  have hrxp1_ne : (RatFunc.X + 1 : RatFunc ℂ) ≠ 0 := by
    simpa [RatFunc.algebraMap_X] using RatFunc.algebraMap_ne_zero hxp1_ne
  have hRHS : HasNonConstDistinctExps p α := by
    rw [hasNonConstDistinctExps_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact mul_ne_zero (pow_ne_zero 4 RatFunc.X_ne_zero) hrxp1_ne
      · exact pow_ne_zero 6 RatFunc.X_ne_zero
    · fin_cases i
      · change 1 ≤ (5 * Polynomial.X : ℂ[X]).natDegree
        have h : (5 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
      · change 1 ≤ (6 * Polynomial.X : ℂ[X]).natDegree
        have h : (6 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change 1 ≤ (5 * Polynomial.X - 6 * Polynomial.X : ℂ[X]).natDegree
        rw [show (5 * Polynomial.X - 6 * Polynomial.X : ℂ[X]) = -Polynomial.X by ring]; simp
      · change 1 ≤ (6 * Polynomial.X - 5 * Polynomial.X : ℂ[X]).natDegree
        rw [show (6 * Polynomial.X - 5 * Polynomial.X : ℂ[X]) = Polynomial.X by ring]; simp
      · exact absurd rfl hij
  have hf_diff : Differentiable ℂ f := differentiable_id.mul Complex.differentiable_exp
  have hf_poles : HasFinitePoles f := hasFinitePoles_of_differentiable hf_diff
  have hsat : satisfiesEq21 1 0 p α 6 f := by
    rw [satisfiesEq21_iff]
    filter_upwards [evalRatFunc_mul_eventuallyEq (RatFunc.X ^ 4) (RatFunc.X + 1),
      evalRatFunc_pow_eventuallyEq' RatFunc.X 4, evalRatFunc_add_eventuallyEq RatFunc.X 1,
      evalRatFunc_pow_eventuallyEq' RatFunc.X 6] with z hm hp4 ha hp6
    have hdf : deriv f z = (1 + z) * Complex.exp z := by
      have hd : HasDerivAt (fun w : ℂ ↦ w * Complex.exp w)
          (1 * Complex.exp z + z * Complex.exp z) z :=
        (hasDerivAt_id z).mul (Complex.hasDerivAt_exp z)
      change deriv (fun w : ℂ ↦ w * Complex.exp w) z = _
      rw [hd.deriv]; ring
    simp only [evalRatDiffPoly_zero, add_zero, expRatSum_def, Fin.sum_univ_two, p, α,
      Matrix.cons_val_zero, Matrix.cons_val_one, hm, hp4, ha, hp6, evalRatFunc_X,
      evalRatFunc_one, eval_mul, eval_ofNat, eval_X, hdf]
    have h6e : Complex.exp (6 * z) = Complex.exp z ^ 6 := by rw [← Complex.exp_nat_mul]; simp
    have h5e : Complex.exp (5 * z) = Complex.exp z ^ 5 := by rw [← Complex.exp_nat_mul]; simp
    dsimp only [f]
    norm_num only
    rw [h6e, h5e]
    ring
  refine ⟨hRHS, hf_poles, hsat, ?_⟩
  rintro ⟨q, Q, -, _, hf_eq, hbranch⟩
  have hmatch_f : (fun z ↦ ∑ _i : Fin 1,
      evalRatFunc RatFunc.X z * Complex.exp (Polynomial.X.eval z)) =ᶠ[codiscrete ℂ]
      fun z ↦ ∑ _j : Fin 1, evalRatFunc q z * Complex.exp (Q.eval z) := by
    filter_upwards [hf_eq] with z hz
    simp only [Fin.sum_univ_one, evalRatFunc_X, Polynomial.eval_X]
    exact hz
  obtain ⟨-, hm, -⟩ := ratFunc_exp_poly_matching
    (p := fun _ : Fin 1 ↦ RatFunc.X) (α := fun _ : Fin 1 ↦ Polynomial.X)
    (q := fun _ : Fin 1 ↦ q) (β := fun _ : Fin 1 ↦ Q)
    (fun _ ↦ RatFunc.X_ne_zero) (fun _ ↦ by simp)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) hmatch_f
  obtain ⟨-, c, -, hqc⟩ := hm 0
  have hq_eq : q = RatFunc.C (Complex.exp c) * RatFunc.X := by
    rw [hqc, ← mul_assoc, ← map_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
      map_one, one_mul]
  have hq6_contra : ∀ B₁ : ℂ, q ^ 6 ≠ RatFunc.C (Complex.exp (-B₁)) * p 0 := by
    intro B₁ hq6
    rw [hq_eq, mul_pow, ← map_pow, ← Complex.exp_nat_mul] at hq6
    dsimp only [p] at hq6
    simp only [Matrix.cons_val_zero] at hq6
    have hx4_ne : (RatFunc.X : RatFunc ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 RatFunc.X_ne_zero
    have heq_alg : RatFunc.C (Complex.exp ((6 : ℕ) * c)) * RatFunc.X ^ 2 =
        RatFunc.C (Complex.exp (-B₁)) * (RatFunc.X + 1) := by
      apply mul_right_cancel₀ hx4_ne
      calc RatFunc.C (Complex.exp ((6 : ℕ) * c)) * RatFunc.X ^ 2 * RatFunc.X ^ 4
          = RatFunc.C (Complex.exp ((6 : ℕ) * c)) * RatFunc.X ^ 6 := by ring
        _ = RatFunc.C (Complex.exp (-B₁)) * (RatFunc.X ^ 4 * (RatFunc.X + 1)) := hq6
        _ = RatFunc.C (Complex.exp (-B₁)) * (RatFunc.X + 1) * RatFunc.X ^ 4 := by ring
    have hpoly_eq : Polynomial.C (Complex.exp ((6 : ℕ) * c)) * Polynomial.X ^ 2 =
        Polynomial.C (Complex.exp (-B₁)) * (Polynomial.X + 1) := by
      apply RatFunc.algebraMap_injective ℂ
      simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using heq_alg
    have hdL : (Polynomial.C (Complex.exp ((6 : ℕ) * c)) * Polynomial.X ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul (Complex.exp_ne_zero _), Polynomial.natDegree_X_pow]
    have hdR : (Polynomial.C (Complex.exp (-B₁)) * (Polynomial.X + 1)).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul (Complex.exp_ne_zero _)]
      compute_degree!
    have hdeg_eq := congrArg Polynomial.natDegree hpoly_eq
    omega
  rcases hbranch with ⟨B₁, -, hq6, -⟩ | ⟨B₁, -, hq6, -⟩
  · exact hq6_contra B₁ hq6
  · exact hq6_contra B₁ hq6

/-- Erratum 3 counterexample (`Theorem 2.1 (IIC)`, `main.tex` line 156): permuting the three RHS
terms of `example_IIC_k3_n7` satisfies all hypotheses of `(IIC)`, yet the paper's verbatim
permutation condition `p_1 e^{α_1} = p_μ e^{α_μ}` forces `μ = 0` and yields `2 = 2/7`. -/
theorem erratum_IIC_counterexample :
    let f : ℂ → ℂ := fun z ↦ Complex.exp ((2 / 7 : ℂ) * z)
    let P : MvPolynomial ℕ (RatFunc ℂ) := MvPolynomial.X 2
    let p : Fin 3 → RatFunc ℂ := ![RatFunc.C (4 / 49), 1, RatFunc.C (2 / 7)]
    let α : Fin 3 → ℂ[X] :=
      ![Polynomial.C (2 / 7 : ℂ) * Polynomial.X, 2 * Polynomial.X,
        Polynomial.C (12 / 7 : ℂ) * Polynomial.X]
    P.totalDegree ≤ 7 - 3 - 3 ∧ HasNonConstDistinctExps p α ∧ HasFinitePoles f ∧
      satisfiesEq21 1 P p α 7 f ∧
      ¬ ∃ (q : RatFunc ℂ) (Q : ℂ[X]),
        q ≠ 0 ∧ 1 ≤ Q.natDegree ∧
        (f =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z)) ∧
        ∃ (τ : Equiv.Perm (Fin 3)) (Cμ Cν : ℂ),
          ((fun z ↦ evalRatFunc (p 0) z * Complex.exp ((α 0).eval z)) =ᶠ[codiscrete ℂ]
            fun z ↦ evalRatFunc (p (τ 0)) z * Complex.exp ((α (τ 0)).eval z)) ∧
          q ^ 7 = RatFunc.C (Complex.exp (-Cμ)) * p (τ 0) ∧
          RatFunc.C (1 : ℂ) * q ^ 5 *
            (ratFuncDeriv q + q * algebraMap ℂ[X] (RatFunc ℂ) Q.derivative) =
            RatFunc.C (Complex.exp (-Cν)) * p (τ 1) ∧
          (7 : ℂ) • Q.derivative = (α (τ 0)).derivative := by
  intro f P p α
  obtain ⟨hdeg, hRHS₀, hf_poles, hsat₀⟩ := example_IIC_k3_n7 (1 : ℂ)
  have hRHS₀' := hRHS₀ one_ne_zero
  let p₀ : Fin 3 → RatFunc ℂ := ![1, RatFunc.C (2 * 1 / 7), RatFunc.C (4 / 49)]
  let α₀ : Fin 3 → ℂ[X] :=
    ![2 * Polynomial.X, Polynomial.C (12 / 7 : ℂ) * Polynomial.X,
      Polynomial.C (2 / 7 : ℂ) * Polynomial.X]
  let π : Fin 3 → Fin 3 := ![2, 0, 1]
  have hπ_inj : Function.Injective π := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [π]
  have hp_perm : ∀ i : Fin 3, p i = p₀ (π i) := fun i ↦ by
    fin_cases i <;> simp [p, p₀, π]
  have hα_perm : ∀ i : Fin 3, α i = α₀ (π i) := fun i ↦ by fin_cases i <;> rfl
  obtain ⟨hp0_ne, hα0_deg, hα0_diff⟩ := (hasNonConstDistinctExps_iff p₀ α₀).mp hRHS₀'
  have hRHS : HasNonConstDistinctExps p α := by
    rw [hasNonConstDistinctExps_iff]
    refine ⟨fun i ↦ hp_perm i ▸ hp0_ne _, fun i ↦ hα_perm i ▸ hα0_deg _, fun i j hij ↦ ?_⟩
    rw [hα_perm i, hα_perm j]
    exact hα0_diff _ _ (hπ_inj.ne hij)
  have hsat : satisfiesEq21 1 P p α 7 f := by
    rw [satisfiesEq21_iff] at hsat₀ ⊢
    filter_upwards [hsat₀] with z hz
    rw [hz]
    simp only [expRatSum_def, Fin.sum_univ_three, p, α, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  refine ⟨hdeg, hRHS, hf_poles, hsat, ?_⟩
  rintro ⟨q, Q, -, _, hf_eq, τ, Cμ, Cν, hperm0, _, _, hQ_deriv⟩
  have htau0 : τ 0 = 0 := by
    by_contra hne
    have heq2 : (fun z : ℂ ↦ evalRatFunc (p 0) z * Complex.exp ((α 0).eval z) +
          evalRatFunc (-p (τ 0)) z * Complex.exp ((α (τ 0)).eval z)) =ᶠ[codiscrete ℂ]
        evalRatFunc 0 := by
      filter_upwards [hperm0] with z hz
      simp only [evalRatFunc_neg, evalRatFunc_zero]
      linear_combination hz
    obtain ⟨hp_ne, hα_deg, hα_diff⟩ := (hasNonConstDistinctExps_iff p α).mp hRHS
    have heq_sum : (fun z : ℂ ↦ ∑ i : Fin 2,
          evalRatFunc (![p 0, -p (τ 0)] i) z * Complex.exp ((![α 0, α (τ 0)] i).eval z))
        =ᶠ[codiscrete ℂ] evalRatFunc 0 := by
      filter_upwards [heq2] with z hz
      simpa [Fin.sum_univ_two] using hz
    obtain ⟨-, hc⟩ := ratFunc_exp_poly_eq_zero_of_distinct
      (fun i ↦ by fin_cases i <;> [exact hα_deg 0; exact hα_deg (τ 0)])
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hα_diff 0 (τ 0) (Ne.symm hne)
        · exact hα_diff (τ 0) 0 hne
        · exact absurd rfl hij) heq_sum
    exact hp_ne 0 (by simpa using hc 0)
  have hmatch_f : (fun z ↦ ∑ _i : Fin 1,
      evalRatFunc (1 : RatFunc ℂ) z *
        Complex.exp ((Polynomial.C (2 / 7 : ℂ) * Polynomial.X).eval z)) =ᶠ[codiscrete ℂ]
      fun z ↦ ∑ _j : Fin 1, evalRatFunc q z * Complex.exp (Q.eval z) := by
    filter_upwards [hf_eq] with z hz
    simpa [f] using hz
  obtain ⟨-, hm, -⟩ := ratFunc_exp_poly_matching
    (p := fun _ : Fin 1 ↦ (1 : RatFunc ℂ))
    (α := fun _ : Fin 1 ↦ Polynomial.C (2 / 7 : ℂ) * Polynomial.X)
    (q := fun _ : Fin 1 ↦ q) (β := fun _ : Fin 1 ↦ Q)
    (fun _ ↦ one_ne_zero)
    (fun _ ↦ by rw [Polynomial.natDegree_C_mul_X _ (by norm_num)])
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) hmatch_f
  obtain ⟨-, c, hc, -⟩ := hm 0
  have hdQ : Q.derivative = Polynomial.C (2 / 7 : ℂ) := by
    have hd := congrArg Polynomial.derivative hc
    simp only [Polynomial.derivative_add, Polynomial.derivative_C,
      Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, zero_mul, zero_add,
      add_zero] at hd
    exact hd.symm
  rw [htau0, hdQ] at hQ_deriv
  have hcoef := congrArg (fun g : ℂ[X] ↦ g.coeff 0) hQ_deriv
  simp only [α, Matrix.cons_val_zero, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, Polynomial.derivative_X, mul_one, zero_add, coeff_C] at hcoef
  norm_num at hcoef

/-- Erratum 4 counterexample (`Lemma 3.3`, `main.tex` lines 194--195): literal statement of Borel's
theorem omitting the hypothesis that individual `g_j` are transcendental or of degree `> ρ` is
falsified at `n = 2, ρ = 0` by `1 * exp 0 + 0 * exp z = 1`. -/
theorem erratum_lemma33_counterexample :
    let a₀ : ℂ → ℂ := fun _ ↦ 1
    let a : Fin 2 → ℂ → ℂ := ![fun _ ↦ 1, fun _ ↦ 0]
    let g : Fin 2 → ℂ → ℂ := ![fun _ ↦ 0, id]
    Differentiable ℂ a₀ ∧ TauCeti.OrderLE a₀ 0 ∧
      (∀ j, Differentiable ℂ (a j)) ∧ (∀ j, TauCeti.OrderLE (a j) 0) ∧
      (∀ j, Differentiable ℂ (g j)) ∧
      (∀ j k, j ≠ k → (¬ ∃ P : ℂ[X], g j - g k = P.eval) ∨
        ∃ P : ℂ[X], (0 : ℝ) < (P.natDegree : ℝ) ∧ g j - g k = P.eval) ∧
      (∀ z : ℂ, ∑ j : Fin 2, a j z * Complex.exp (g j z) = a₀ z) ∧
      ¬ (a₀ = 0 ∧ ∀ j, a j = 0) := by
  intro a₀ a g
  obtain ⟨_, ha0_ord, _, ha_ord, hg_diff, hg_diff_deg, _, _⟩ :=
    ValueDistribution.not_borel_of_constant_exponent
  refine ⟨differentiable_const 1, ?_, fun j ↦ ?_, fun j ↦ ?_, hg_diff, hg_diff_deg, ?_, ?_⟩
  · exact (ValueDistribution.hasOrderLE_iff_orderLE (differentiable_const 1) le_rfl).mp ha0_ord
  · fin_cases j <;> [exact differentiable_const 1; exact differentiable_const 0]
  · exact (ValueDistribution.hasOrderLE_iff_orderLE (by
      fin_cases j <;> [exact differentiable_const 1; exact differentiable_const 0]) le_rfl).mp
      (ha_ord j)
  · intro z
    simp only [Fin.sum_univ_two, a, g, a₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.exp_zero, mul_one, zero_mul, add_zero]
  · rintro ⟨ha0_z, -⟩
    exact one_ne_zero (congrFun ha0_z 0)

/-- Erratum 5 counterexample (`Theorem D`, `main.tex` lines 92--95): `example_IB_k2_n4` satisfies
all hypotheses of the quoted Zhang (2018) theorem at `n = 4, d = 1`, yet neither `(α₁'/α₂' = 1)`
nor `(1 ≤ t < d)` (since `1 ≤ t < 1` is empty) can hold. -/
theorem erratum_theoremD_counterexample :
    let f : ℂ → ℂ := fun z ↦ (z / (z + 1)) * Complex.exp (z ^ 2 + 2)
    let P : MvPolynomial ℕ (RatFunc ℂ) := MvPolynomial.X 1
    let p : Fin 2 → RatFunc ℂ :=
      ![RatFunc.C (Complex.exp 3) * (RatFunc.X / (RatFunc.X + 1)) ^ 4,
        (2 * RatFunc.X ^ 2 * (RatFunc.X + 1) + 1) / (RatFunc.X + 1) ^ 2]
    let α : Fin 2 → ℂ[X] := ![4 * Polynomial.X ^ 2 + 5, Polynomial.X ^ 2 + 2]
    let d : ℕ := 1
    P.totalDegree ≤ d ∧ d ≤ 4 - 3 ∧ HasNonConstDistinctExps p α ∧ HasFinitePoles f ∧
      IsTranscendental f ∧ satisfiesEq21 0 P p α 4 f ∧
      ¬ (((α 0).derivative = (α 1).derivative ∧ evalRatDiffPoly P f =ᶠ[codiscrete ℂ] 0) ∨
         (∃ t : ℕ, 1 ≤ t ∧ t < d)) := by
  intro f P p α d
  obtain ⟨hdeg, hRHS, hf_poles, hsat⟩ := example_IB_k2_n4
  refine ⟨hdeg, le_rfl, hRHS, hf_poles,
    isTranscendental_of_satisfiesEq21 (by omega : 1 ≤ 2) hRHS hf_poles hsat, hsat, ?_⟩
  rintro (⟨hd, -⟩ | ⟨t, ht1, htd⟩)
  · have hcoef := congrArg (fun g : ℂ[X] ↦ g.coeff 1) hd
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.derivative_add,
      Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, Polynomial.derivative_pow,
      Polynomial.derivative_X, mul_one, zero_add, add_zero] at hcoef
    norm_num at hcoef
  · omega

end Papers.arxiv_2103_14893
