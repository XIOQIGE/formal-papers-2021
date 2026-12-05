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

public import Papers.arxiv_2103_14893.CaseNonzero
public import Papers.arxiv_2103_14893.CaseZero
public import Papers.arxiv_2103_14893.Defs

import PaperLib.Analysis.Nevanlinna.Clunie
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Paper Examples and Non-Vacuity Witnesses for `arXiv:2103.14893`

Formal verification of all 8 concrete differential-equation examples in `arXiv:2103.14893`
(including the refutation of Theorem E, positive illustrations of Theorem 2.1, and sharpness
examples for `d ≤ n - k - 1`, `n ≥ k + 2`, and `d ≤ n - k - 3`), together with joint
non-vacuity witnesses for every positive main theorem (`theorem21_IA`, `theorem21_IB`,
`corollary_theoremF`, `theorem21_IIB`, and `theorem21_IIC`).

## Main declarations

* `Papers.arxiv_2103_14893.example_theoremE_refutation`: `f(z) = e^z + 1` solving
  `f^3 + 4 f' f + f' - f = e^(3z) + 7 e^(2z) + 7 e^z` (`main.tex` Remark/Example after Theorem E).
* `Papers.arxiv_2103_14893.example_IB_k2_n4`: `f(z) = (z/(z+1)) e^(z^2+2)` for `k=2, n=4`.
* `Papers.arxiv_2103_14893.example_IIB_k2_n6`: `f(z) = e^(2z/3)` for `k=2, n=6`.
* `Papers.arxiv_2103_14893.example_IIC_k3_n7`: `f(z) = e^(2z/7)` for `k=3, n=7`.
* `Papers.arxiv_2103_14893.example_sharp_I_k2_n4`: `f(z) = e^z + z + 1` (`k=2, n=4, d=2`).
* `Papers.arxiv_2103_14893.example_sharp_I_k3_n5`: `f(z) = e^z - 1` (`k=3, n=5, d=2`).
* `Papers.arxiv_2103_14893.example_sharp_I_k4_n5`: `f(z) = e^z + z - 1` (`k=4, n=5, d=1`).
* `Papers.arxiv_2103_14893.example_sharp_II_k3_n7`: `f(z) = e^z + 1` (`k=3, n=7, d=2, a=-7/2`).
* `Papers.arxiv_2103_14893.example_IA_witness`: non-vacuity witness for `theorem21_IA`.
* `Papers.arxiv_2103_14893.example_corollary_theoremF_witness`: non-vacuity witness for
  `corollary_theoremF`.

## Source correspondence

* `main.tex` (`arXiv:2103.14893`):
  - Section 2 Examples (lines 106, 167--185): `example_theoremE_refutation` through
    `example_sharp_II_k3_n7`.
-/

public noncomputable section

namespace Papers.arxiv_2103_14893

open Filter MeromorphicOn Polynomial ValueDistribution

private lemma eventually_codiscrete_ne (w : ℂ) : ∀ᶠ z : ℂ in codiscrete ℂ, z ≠ w :=
  mem_codiscrete_iff_forall_mem_nhdsNE.mpr fun a ↦ by
    by_cases h : a = w
    · subst h; exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)

private lemma poly_eval_ne_zero_codiscrete {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᶠ z : ℂ in codiscrete ℂ, p.eval z ≠ 0 := by
  have hfin : {z : ℂ | p.eval z = 0}.Finite :=
    p.roots.toFinset.finite_toSet.subset fun _ hz ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]; exact hz
  rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE]
  intro z
  have hopen : IsOpen ({w : ℂ | p.eval w = 0} \ {z})ᶜ :=
    (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl
  exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (hopen.mem_nhds fun h ↦ h.2 rfl))
    fun _ ⟨hne, hc⟩ h0 ↦ hc ⟨h0, hne⟩

private lemma ratFunc_C_ne_zero {c : ℂ} (hc : c ≠ 0) : RatFunc.C c ≠ 0 := by
  rw [← RatFunc.C.map_zero]
  exact RatFunc.C_injective.ne hc

private lemma evalRatFunc_C_mul_eventuallyEq (c : ℂ) (r : RatFunc ℂ) :
    evalRatFunc (RatFunc.C c * r) =ᶠ[codiscrete ℂ] fun z ↦ c * evalRatFunc r z := by
  filter_upwards [evalRatFunc_mul_eventuallyEq (RatFunc.C c) r] with z hz
  rw [hz, evalRatFunc_C]

private lemma evalRatFunc_pow_eventuallyEq (r : RatFunc ℂ) (m : ℕ) :
    evalRatFunc (r ^ m) =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc r z ^ m := by
  induction m with
  | zero => filter_upwards with z; simp
  | succ m ih =>
    rw [pow_succ]
    filter_upwards [evalRatFunc_mul_eventuallyEq (r ^ m) r, ih] with z h1 h2
    rw [h1, h2, pow_succ]

private lemma deriv_cexp_add_poly (R : ℂ[X]) :
    deriv (fun z : ℂ ↦ Complex.exp z + R.eval z) =
      fun z ↦ Complex.exp z + R.derivative.eval z := by
  ext z
  exact ((Complex.hasDerivAt_exp z).add (R.hasDerivAt z)).deriv

private lemma iteratedDeriv_two_cexp_add_poly (R : ℂ[X]) :
    iteratedDeriv 2 (fun z : ℂ ↦ Complex.exp z + R.eval z) =
      fun z ↦ Complex.exp z + R.derivative.derivative.eval z := by
  ext z
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_cexp_add_poly]
  exact ((Complex.hasDerivAt_exp z).add (R.derivative.hasDerivAt z)).deriv

private lemma deriv_cexp_const_mul (c z : ℂ) :
    deriv (fun w : ℂ ↦ Complex.exp (c * w)) z = c * Complex.exp (c * z) := by
  have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (c * w)) (Complex.exp (c * z) * (c * 1)) z :=
    ((hasDerivAt_id z).const_mul c).cexp
  rw [hd.deriv, mul_one, mul_comm]

private lemma iteratedDeriv_two_cexp_const_mul (c z : ℂ) :
    iteratedDeriv 2 (fun w : ℂ ↦ Complex.exp (c * w)) z = c ^ 2 * Complex.exp (c * z) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun w : ℂ ↦ Complex.exp (c * w)) = fun w ↦ c * Complex.exp (c * w) from
      funext (deriv_cexp_const_mul c)]
  have hd : HasDerivAt (fun w : ℂ ↦ c * Complex.exp (c * w))
      (c * (Complex.exp (c * z) * (c * 1))) z :=
    (((hasDerivAt_id z).const_mul c).cexp).const_mul c
  rw [hd.deriv]; ring

private lemma not_exists_eq_evalRatFunc_mul_cexp_poly_cexp_add_poly {R : ℂ[X]} (hR : R ≠ 0) :
    ¬ ∃ (q : RatFunc ℂ) (Q : ℂ[X]),
      (fun z : ℂ ↦ Complex.exp z + R.eval z) =ᶠ[codiscrete ℂ]
        fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z) := by
  rintro ⟨q, Q, h⟩
  by_cases hq : q = 0
  · subst hq
    have heq : (fun z : ℂ ↦ ∑ _i : Fin 1, evalRatFunc (1 : RatFunc ℂ) z *
          Complex.exp ((Polynomial.X : ℂ[X]).eval z)) =ᶠ[codiscrete ℂ]
        evalRatFunc (-algebraMap ℂ[X] (RatFunc ℂ) R) := by
      filter_upwards [h] with z hz
      simp only [Fin.sum_univ_one, evalRatFunc_one, one_mul, Polynomial.eval_X, evalRatFunc_zero,
        zero_mul, evalRatFunc_neg, evalRatFunc_algebraMap] at hz ⊢
      linear_combination hz
    have hdeg1 : ∀ i : Fin 1, 1 ≤ ((fun _ : Fin 1 ↦ (Polynomial.X : ℂ[X])) i).natDegree :=
      fun _ ↦ by simp
    have hdiff1 : ∀ i j : Fin 1, i ≠ j → 1 ≤ ((Polynomial.X - Polynomial.X : ℂ[X])).natDegree :=
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij
    obtain ⟨-, hp⟩ := ratFunc_exp_poly_eq_zero_of_distinct hdeg1 hdiff1 heq
    exact one_ne_zero (hp 0)
  · set u : ℂ[X] := q.num
    set v : ℂ[X] := q.denom
    have hv : v ≠ 0 := RatFunc.denom_ne_zero q
    have hmul_cod : (fun z ↦ v.eval z * Complex.exp z + (v * R).eval z) =ᶠ[codiscrete ℂ]
        fun z ↦ u.eval z * Complex.exp (Q.eval z) := by
      have hq_div : q = algebraMap ℂ[X] (RatFunc ℂ) u / algebraMap ℂ[X] (RatFunc ℂ) v :=
        (RatFunc.num_div_denom q).symm
      filter_upwards [h, evalRatFunc_eq_div_eventuallyEq hv hq_div,
        poly_eval_ne_zero_codiscrete hv] with z hz hqz hvz
      have h1 : Complex.exp z + R.eval z = u.eval z / v.eval z * Complex.exp (Q.eval z) := by
        rw [hz, hqz]
      rw [Polynomial.eval_mul]
      calc v.eval z * Complex.exp z + v.eval z * R.eval z
          = v.eval z * (Complex.exp z + R.eval z) := by ring
        _ = v.eval z * (u.eval z / v.eval z * Complex.exp (Q.eval z)) := by rw [h1]
        _ = u.eval z * Complex.exp (Q.eval z) := by field_simp [hvz]
    by_cases hQ0 : Q.natDegree = 0
    · let r₀ : RatFunc ℂ :=
        RatFunc.C (Complex.exp (Q.coeff 0)) * algebraMap ℂ[X] (RatFunc ℂ) u -
          algebraMap ℂ[X] (RatFunc ℂ) (v * R)
      have hQc : ∀ z : ℂ, Q.eval z = Q.coeff 0 := fun z ↦ by
        conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hQ0]; simp
      have heq : (fun z : ℂ ↦ ∑ _i : Fin 1,
            evalRatFunc (algebraMap ℂ[X] (RatFunc ℂ) v) z *
              Complex.exp ((Polynomial.X : ℂ[X]).eval z)) =ᶠ[codiscrete ℂ] evalRatFunc r₀ := by
        filter_upwards [hmul_cod,
          evalRatFunc_sub_eventuallyEq
            (RatFunc.C (Complex.exp (Q.coeff 0)) * algebraMap ℂ[X] (RatFunc ℂ) u)
            (algebraMap ℂ[X] (RatFunc ℂ) (v * R)),
          evalRatFunc_C_mul_eventuallyEq (Complex.exp (Q.coeff 0))
            (algebraMap ℂ[X] (RatFunc ℂ) u)] with z hz hs hm
        simp only [Fin.sum_univ_one, Polynomial.eval_X, evalRatFunc_algebraMap]
        have hs' : evalRatFunc r₀ z =
            Complex.exp (Q.coeff 0) * u.eval z - (v * R).eval z := by
          dsimp only [r₀]; rw [hs, hm, evalRatFunc_algebraMap, evalRatFunc_algebraMap]
        rw [hs', hQc z] at *
        linear_combination hz
      have hdeg1 : ∀ i : Fin 1, 1 ≤ ((fun _ : Fin 1 ↦ (Polynomial.X : ℂ[X])) i).natDegree :=
        fun _ ↦ by simp
      have hdiff1 : ∀ i j : Fin 1, i ≠ j → 1 ≤ ((Polynomial.X - Polynomial.X : ℂ[X])).natDegree :=
        fun i j hij ↦ absurd (Subsingleton.elim i j) hij
      obtain ⟨-, hp⟩ := ratFunc_exp_poly_eq_zero_of_distinct hdeg1 hdiff1 heq
      have hv_alg : algebraMap ℂ[X] (RatFunc ℂ) v = algebraMap ℂ[X] (RatFunc ℂ) 0 := by
        rw [map_zero]; exact hp 0
      exact hv (RatFunc.algebraMap_injective ℂ hv_alg)
    · by_cases hQX0 : (Q - Polynomial.X).natDegree = 0
      · let c : ℂ := (Q - Polynomial.X).coeff 0
        have hQc : Q = Polynomial.X + Polynomial.C c := by
          have hc := Polynomial.eq_C_of_natDegree_eq_zero hQX0
          dsimp only [c]; linear_combination hc
        let r₁ : RatFunc ℂ :=
          algebraMap ℂ[X] (RatFunc ℂ) v -
            RatFunc.C (Complex.exp c) * algebraMap ℂ[X] (RatFunc ℂ) u
        have heq : (fun z : ℂ ↦ ∑ _i : Fin 1,
              evalRatFunc r₁ z * Complex.exp ((Polynomial.X : ℂ[X]).eval z)) =ᶠ[codiscrete ℂ]
            evalRatFunc (-algebraMap ℂ[X] (RatFunc ℂ) (v * R)) := by
          filter_upwards [hmul_cod,
            evalRatFunc_sub_eventuallyEq (algebraMap ℂ[X] (RatFunc ℂ) v)
              (RatFunc.C (Complex.exp c) * algebraMap ℂ[X] (RatFunc ℂ) u),
            evalRatFunc_C_mul_eventuallyEq (Complex.exp c)
              (algebraMap ℂ[X] (RatFunc ℂ) u)] with z hz hs hm
          simp only [Fin.sum_univ_one, Polynomial.eval_X, evalRatFunc_neg,
            evalRatFunc_algebraMap]
          have hs' : evalRatFunc r₁ z = v.eval z - Complex.exp c * u.eval z := by
            dsimp only [r₁]; rw [hs, hm, evalRatFunc_algebraMap, evalRatFunc_algebraMap]
          rw [hs']
          have hQz : Complex.exp (Q.eval z) = Complex.exp z * Complex.exp c := by
            rw [hQc, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Complex.exp_add]
          rw [hQz] at hz
          linear_combination hz
        have hdeg1 : ∀ i : Fin 1, 1 ≤ ((fun _ : Fin 1 ↦ (Polynomial.X : ℂ[X])) i).natDegree :=
          fun _ ↦ by simp
        have hdiff1 : ∀ i j : Fin 1, i ≠ j →
            1 ≤ ((Polynomial.X - Polynomial.X : ℂ[X])).natDegree :=
          fun i j hij ↦ absurd (Subsingleton.elim i j) hij
        obtain ⟨hr0, -⟩ := ratFunc_exp_poly_eq_zero_of_distinct hdeg1 hdiff1 heq
        have hvR_alg : algebraMap ℂ[X] (RatFunc ℂ) (v * R) = algebraMap ℂ[X] (RatFunc ℂ) 0 := by
          rw [map_zero]; exact neg_eq_zero.mp hr0
        exact mul_ne_zero hv hR (RatFunc.algebraMap_injective ℂ hvR_alg)
      · let α₂ : Fin 2 → ℂ[X] := ![Polynomial.X, Q]
        let p₂ : Fin 2 → RatFunc ℂ :=
          ![algebraMap ℂ[X] (RatFunc ℂ) v, -algebraMap ℂ[X] (RatFunc ℂ) u]
        have hdeg2 : ∀ i : Fin 2, 1 ≤ (α₂ i).natDegree := fun i ↦ by
          fin_cases i
          · change 1 ≤ (Polynomial.X : ℂ[X]).natDegree; simp
          · change 1 ≤ Q.natDegree; exact Nat.pos_of_ne_zero hQ0
        have hdiff2 : ∀ i j : Fin 2, i ≠ j → 1 ≤ (α₂ i - α₂ j).natDegree := by
          intro i j hij
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · change 1 ≤ (Polynomial.X - Q).natDegree
            rw [show Polynomial.X - Q = -(Q - Polynomial.X) by ring, Polynomial.natDegree_neg]
            exact Nat.pos_of_ne_zero hQX0
          · change 1 ≤ (Q - Polynomial.X).natDegree; exact Nat.pos_of_ne_zero hQX0
          · exact absurd rfl hij
        have heq : (fun z ↦ ∑ i : Fin 2, evalRatFunc (p₂ i) z * Complex.exp ((α₂ i).eval z))
            =ᶠ[codiscrete ℂ] evalRatFunc (-algebraMap ℂ[X] (RatFunc ℂ) (v * R)) := by
          filter_upwards [hmul_cod] with z hz
          simp only [Fin.sum_univ_two, p₂, α₂, Matrix.cons_val_zero, Matrix.cons_val_one,
            evalRatFunc_neg, evalRatFunc_algebraMap, Polynomial.eval_X]
          linear_combination hz
        obtain ⟨-, hp₂⟩ := ratFunc_exp_poly_eq_zero_of_distinct hdeg2 hdiff2 heq
        have hv_alg : algebraMap ℂ[X] (RatFunc ℂ) v = algebraMap ℂ[X] (RatFunc ℂ) 0 := by
          rw [map_zero]; exact hp₂ 0
        exact hv (RatFunc.algebraMap_injective ℂ hv_alg)

/-! ### Section 1: Concrete Paper Examples -/

/-- Example (`main.tex` line 106): `f(z) = exp z + 1` is a transcendental entire solution of
`f^3 + 4 f' f + f' - f = e^(3z) + 7 e^(2z) + 7 e^z` (refuting Theorem E), and is not of the
rational-exponential form `q(z) exp (Q(z))` (nor `a₁ exp (α₁ z / 3)`). -/
theorem example_theoremE_refutation :
    let f : ℂ → ℂ := fun z ↦ Complex.exp z + 1
    let P : MvPolynomial ℕ (RatFunc ℂ) :=
      4 * MvPolynomial.X 1 * MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 0
    let p : Fin 3 → RatFunc ℂ := ![1, 7, 7]
    let α : Fin 3 → ℂ[X] := ![3 * Polynomial.X, 2 * Polynomial.X, Polynomial.X]
    P.totalDegree ≤ 2 ∧ HasNonConstDistinctExps p α ∧ HasFinitePoles f ∧
      IsTranscendental f ∧ satisfiesEq21 0 P p α 3 f ∧
      (¬ ∃ (q : RatFunc ℂ) (Q : ℂ[X]),
        f =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z)) := by
  intro f P p α
  have hf_diff : Differentiable ℂ f := Complex.differentiable_exp.add (differentiable_const 1)
  have hf_poles : HasFinitePoles f := hasFinitePoles_of_differentiable hf_diff
  have hRHS : HasNonConstDistinctExps p α := by
    rw [hasNonConstDistinctExps_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [p], fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · change 1 ≤ (3 * Polynomial.X : ℂ[X]).natDegree
        rw [show (3 : ℂ[X]) * Polynomial.X = Polynomial.C 3 * Polynomial.X by rw [map_ofNat],
          Polynomial.natDegree_C_mul_X _ (by norm_num)]
      · change 1 ≤ (2 * Polynomial.X : ℂ[X]).natDegree
        rw [show (2 : ℂ[X]) * Polynomial.X = Polynomial.C 2 * Polynomial.X by rw [map_ofNat],
          Polynomial.natDegree_C_mul_X _ (by norm_num)]
      · change 1 ≤ (Polynomial.X : ℂ[X]).natDegree; simp
    · fin_cases i <;> fin_cases j
      all_goals try exact absurd rfl hij
      · change 1 ≤ (3 * Polynomial.X - 2 * Polynomial.X : ℂ[X]).natDegree
        rw [show (3 * Polynomial.X - 2 * Polynomial.X : ℂ[X]) = Polynomial.X by ring]; simp
      · change 1 ≤ (3 * Polynomial.X - Polynomial.X : ℂ[X]).natDegree
        rw [show (3 * Polynomial.X - Polynomial.X : ℂ[X]) = Polynomial.C 2 * Polynomial.X by
            rw [map_ofNat]; ring,
          Polynomial.natDegree_C_mul_X _ (by norm_num)]
      · change 1 ≤ (2 * Polynomial.X - 3 * Polynomial.X : ℂ[X]).natDegree
        rw [show (2 * Polynomial.X - 3 * Polynomial.X : ℂ[X]) = -Polynomial.X by ring]; simp
      · change 1 ≤ (2 * Polynomial.X - Polynomial.X : ℂ[X]).natDegree
        rw [show (2 * Polynomial.X - Polynomial.X : ℂ[X]) = Polynomial.X by ring]; simp
      · change 1 ≤ (Polynomial.X - 3 * Polynomial.X : ℂ[X]).natDegree
        rw [show (Polynomial.X - 3 * Polynomial.X : ℂ[X]) = Polynomial.C (-2) * Polynomial.X by
            rw [map_neg, map_ofNat]; ring,
          Polynomial.natDegree_C_mul_X _ (by norm_num)]
      · change 1 ≤ (Polynomial.X - 2 * Polynomial.X : ℂ[X]).natDegree
        rw [show (Polynomial.X - 2 * Polynomial.X : ℂ[X]) = -Polynomial.X by ring]; simp
  have hP_deg : P.totalDegree ≤ 2 := by
    dsimp only [P]
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h4 : (4 * MvPolynomial.X 1 : MvPolynomial ℕ (RatFunc ℂ)).totalDegree ≤ 1 := by
      rw [show (4 : MvPolynomial ℕ (RatFunc ℂ)) = MvPolynomial.C 4 from rfl]
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X 1).le)
    exact (add_le_add h4 (MvPolynomial.totalDegree_X 0).le).trans (by omega)
  have hP_eval : evalRatDiffPoly P f =ᶠ[codiscrete ℂ]
      fun z ↦ 4 * deriv f z * f z + deriv f z - f z := by
    have h4 : (4 * MvPolynomial.X 1 * MvPolynomial.X 0 : MvPolynomial ℕ (RatFunc ℂ)) =
        MvPolynomial.C (RatFunc.C 4) * (MvPolynomial.X 1 * MvPolynomial.X 0) := by
      simp only [map_ofNat, mul_assoc]
    filter_upwards [evalRatDiffPoly_sub_eventuallyEq
        (4 * MvPolynomial.X 1 * MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.X 0) f,
      evalRatDiffPoly_add_eventuallyEq (4 * MvPolynomial.X 1 * MvPolynomial.X 0)
        (MvPolynomial.X 1) f,
      evalRatDiffPoly_mul_eventuallyEq (MvPolynomial.X 1) (MvPolynomial.X 0) f]
      with z hsub hadd hmul
    rw [hsub, hadd, evalRatDiffPoly_X, evalRatDiffPoly_X, iteratedDeriv_one, iteratedDeriv_zero,
      h4, evalRatDiffPoly_smul, hmul, evalRatDiffPoly_X, evalRatDiffPoly_X, iteratedDeriv_one,
      iteratedDeriv_zero]
    ring
  have hsat : satisfiesEq21 0 P p α 3 f := by
    rw [satisfiesEq21_iff]
    filter_upwards [hP_eval] with z hPz
    have hdf : deriv f z = Complex.exp z := by simp [f]
    rw [zero_mul, zero_mul, add_zero, hPz, hdf]
    simp only [expRatSum_def, Fin.sum_univ_three, p, α, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, evalRatFunc_one, one_mul, eval_mul, eval_ofNat, eval_X]
    have h3 : Complex.exp (3 * z) = Complex.exp z ^ 3 := by
      rw [← Complex.exp_nat_mul]; simp
    have h2 : Complex.exp (2 * z) = Complex.exp z ^ 2 := by
      rw [← Complex.exp_nat_mul]; simp
    have he7 : evalRatFunc (7 : RatFunc ℂ) z = 7 := by
      rw [← map_ofNat RatFunc.C 7, evalRatFunc_C]
    dsimp only [f]
    rw [h3, h2, he7]
    ring
  have hf_not : ¬ ∃ (q : RatFunc ℂ) (Q : ℂ[X]),
      f =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z) := by
    have hf_eq : f = fun z ↦ Complex.exp z + (1 : ℂ[X]).eval z := by ext z; simp [f]
    rw [hf_eq]
    exact not_exists_eq_evalRatFunc_mul_cexp_poly_cexp_add_poly one_ne_zero
  exact ⟨hP_deg, hRHS, hf_poles,
    isTranscendental_of_satisfiesEq21 (by omega : 1 ≤ 3) hRHS hf_poles hsat, hsat, hf_not⟩

/-- Example (`main.tex` lines 167--168): `k = 2, n = 4, a = 0`, `P_d(z, f) = f'`, and
`f(z) = (z / (z + 1)) * exp (z^2 + 2)` satisfies `f^4 + f' = e^3 (z/(z+1))^4 e^(4z^2+5) +
((2z^2(z+1)+1)/(z+1)^2) e^(z^2+2)`, jointly inhabiting all hypotheses of `theorem21_IB`. -/
theorem example_IB_k2_n4 :
    let f : ℂ → ℂ := fun z ↦ (z / (z + 1)) * Complex.exp (z ^ 2 + 2)
    let P : MvPolynomial ℕ (RatFunc ℂ) := MvPolynomial.X 1
    let p : Fin 2 → RatFunc ℂ :=
      ![RatFunc.C (Complex.exp 3) * (RatFunc.X / (RatFunc.X + 1)) ^ 4,
        (2 * RatFunc.X ^ 2 * (RatFunc.X + 1) + 1) / (RatFunc.X + 1) ^ 2]
    let α : Fin 2 → ℂ[X] := ![4 * Polynomial.X ^ 2 + 5, Polynomial.X ^ 2 + 2]
    P.totalDegree ≤ 4 - 2 - 1 ∧ HasNonConstDistinctExps p α ∧ HasFinitePoles f ∧
      satisfiesEq21 0 P p α 4 f := by
  intro f P p α
  have hP_deg : P.totalDegree ≤ 4 - 2 - 1 := by
    have h : P.totalDegree = 1 := MvPolynomial.totalDegree_X 1
    omega
  have hxp1_ne : (Polynomial.X + 1 : ℂ[X]) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (Polynomial.eval 0) h0
    norm_num at h1
  have hrxp1_ne : (RatFunc.X + 1 : RatFunc ℂ) ≠ 0 := by
    simpa [RatFunc.algebraMap_X] using RatFunc.algebraMap_ne_zero hxp1_ne
  have hnum2_ne : (2 * Polynomial.X ^ 2 * (Polynomial.X + 1) + 1 : ℂ[X]) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (Polynomial.eval 0) h0
    norm_num at h1
  have hrnum2_ne : (2 * RatFunc.X ^ 2 * (RatFunc.X + 1) + 1 : RatFunc ℂ) ≠ 0 := by
    have h := RatFunc.algebraMap_ne_zero hnum2_ne
    simpa only [map_add, map_mul, map_pow, map_one, map_ofNat, RatFunc.algebraMap_X] using h
  have hRHS : HasNonConstDistinctExps p α := by
    rw [hasNonConstDistinctExps_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact mul_ne_zero (ratFunc_C_ne_zero (Complex.exp_ne_zero 3))
          (pow_ne_zero 4 (div_ne_zero RatFunc.X_ne_zero hrxp1_ne))
      · exact div_ne_zero hrnum2_ne (pow_ne_zero 2 hrxp1_ne)
    · fin_cases i
      · change 1 ≤ (4 * Polynomial.X ^ 2 + 5 : ℂ[X]).natDegree
        have h : (4 * Polynomial.X ^ 2 + 5 : ℂ[X]).natDegree = 2 := by compute_degree!
        omega
      · change 1 ≤ (Polynomial.X ^ 2 + 2 : ℂ[X]).natDegree
        have h : (Polynomial.X ^ 2 + 2 : ℂ[X]).natDegree = 2 := by compute_degree!
        omega
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change 1 ≤ (4 * Polynomial.X ^ 2 + 5 - (Polynomial.X ^ 2 + 2) : ℂ[X]).natDegree
        rw [show (4 * Polynomial.X ^ 2 + 5 - (Polynomial.X ^ 2 + 2) : ℂ[X]) =
          3 * Polynomial.X ^ 2 + 3 by ring]
        have h : (3 * Polynomial.X ^ 2 + 3 : ℂ[X]).natDegree = 2 := by compute_degree!
        omega
      · change 1 ≤ (Polynomial.X ^ 2 + 2 - (4 * Polynomial.X ^ 2 + 5) : ℂ[X]).natDegree
        rw [show (Polynomial.X ^ 2 + 2 - (4 * Polynomial.X ^ 2 + 5) : ℂ[X]) =
          -(3 * Polynomial.X ^ 2 + 3) by ring, Polynomial.natDegree_neg]
        have h : (3 * Polynomial.X ^ 2 + 3 : ℂ[X]).natDegree = 2 := by compute_degree!
        omega
      · exact absurd rfl hij
  have hf_poles : HasFinitePoles f := by
    have hm : Meromorphic f :=
      (Meromorphic.id.div (Meromorphic.id.add (Meromorphic.const 1))).mul fun z ↦
        ((Complex.differentiable_exp.comp
          ((differentiable_id.pow 2).add (differentiable_const 2))).analyticAt z).meromorphicAt
    refine (hasFinitePoles_iff f).mpr ⟨hm, (Set.finite_singleton (-1 : ℂ)).subset fun z hz ↦ ?_⟩
    by_contra hz1
    have hne : z + 1 ≠ 0 := fun h0 ↦ hz1 (eq_neg_of_add_eq_zero_left h0)
    have han : AnalyticAt ℂ f z :=
      (analyticAt_id.div (analyticAt_id.add analyticAt_const) hne).mul
        ((Complex.differentiable_exp.comp
          ((differentiable_id.pow 2).add (differentiable_const 2))).analyticAt z)
    rw [Set.mem_ofPred_eq, poleMultiplicity_eq_zero_of_analyticAt han] at hz
    exact Nat.lt_irrefl 0 hz
  have hsat : satisfiesEq21 0 P p α 4 f := by
    rw [satisfiesEq21_iff]
    have hp0_ev : evalRatFunc (p 0) =ᶠ[codiscrete ℂ]
        fun z ↦ Complex.exp 3 * (z / (z + 1)) ^ 4 := by
      filter_upwards [evalRatFunc_C_mul_eventuallyEq (Complex.exp 3)
          ((RatFunc.X / (RatFunc.X + 1)) ^ 4),
        evalRatFunc_pow_eventuallyEq (RatFunc.X / (RatFunc.X + 1)) 4,
        evalRatFunc_div_eventuallyEq RatFunc.X (RatFunc.X + 1),
        evalRatFunc_add_eventuallyEq RatFunc.X 1] with z hm hp hd ha
      dsimp only [p, Matrix.cons_val_zero]
      rw [hm, hp, hd, ha, evalRatFunc_X, evalRatFunc_one]
    have hp1_ev : evalRatFunc (p 1) =ᶠ[codiscrete ℂ]
        fun z ↦ (2 * z ^ 2 * (z + 1) + 1) / (z + 1) ^ 2 := by
      have h2x : (2 : RatFunc ℂ) * RatFunc.X ^ 2 = RatFunc.C 2 * RatFunc.X ^ 2 := by
        rw [map_ofNat]
      filter_upwards [evalRatFunc_div_eventuallyEq (2 * RatFunc.X ^ 2 * (RatFunc.X + 1) + 1)
          ((RatFunc.X + 1) ^ 2),
        evalRatFunc_add_eventuallyEq (2 * RatFunc.X ^ 2 * (RatFunc.X + 1)) 1,
        evalRatFunc_mul_eventuallyEq (2 * RatFunc.X ^ 2) (RatFunc.X + 1),
        evalRatFunc_C_mul_eventuallyEq 2 (RatFunc.X ^ 2),
        evalRatFunc_pow_eventuallyEq RatFunc.X 2,
        evalRatFunc_pow_eventuallyEq (RatFunc.X + 1) 2,
        evalRatFunc_add_eventuallyEq RatFunc.X 1] with z hd ha hm hm2 hp2 hpd ha1
      dsimp only [p, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hd, ha, hm, evalRatFunc_one, h2x, hm2, hp2, hpd, ha1, evalRatFunc_X, evalRatFunc_one]
    filter_upwards [eventually_codiscrete_ne (-1 : ℂ), hp0_ev, hp1_ev] with z hz h0z h1z
    have hz1 : z + 1 ≠ 0 := fun h0 ↦ hz (eq_neg_of_add_eq_zero_left h0)
    have hquot : HasDerivAt (fun w : ℂ ↦ w / (w + 1))
        ((1 * (z + 1) - z * 1) / (z + 1) ^ 2) z :=
      (hasDerivAt_id z).div ((hasDerivAt_id z).add_const 1) hz1
    have hexp_d : HasDerivAt (fun w : ℂ ↦ Complex.exp (w ^ 2 + 2))
        (Complex.exp (z ^ 2 + 2) * ((2 : ℂ) * z ^ (2 - 1))) z :=
      ((hasDerivAt_pow 2 z).add_const 2).cexp
    have hderiv_f : deriv f z =
        ((z + 1 - z) / (z + 1) ^ 2) * Complex.exp (z ^ 2 + 2) +
          (z / (z + 1)) * (Complex.exp (z ^ 2 + 2) * (2 * z)) := by
      change deriv (fun w : ℂ ↦ (w / (w + 1)) * Complex.exp (w ^ 2 + 2)) z = _
      rw [deriv_fun_mul hquot.differentiableAt hexp_d.differentiableAt, hquot.deriv, hexp_d.deriv]
      norm_num
    simp only [P, evalRatDiffPoly_X, iteratedDeriv_one, zero_mul, add_zero, hderiv_f]
    simp only [expRatSum_def, Fin.sum_univ_two, h0z, h1z]
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, eval_add, eval_mul, eval_ofNat,
      eval_pow, eval_X]
    have he4 : Complex.exp (z ^ 2 + 2) ^ 4 = Complex.exp 3 * Complex.exp (4 * z ^ 2 + 5) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; ring
    dsimp only [f]
    rw [mul_pow, he4]
    field_simp [hz1]
    ring
  exact ⟨hP_deg, hRHS, hf_poles, hsat⟩

/-- Example (`main.tex` lines 169--170): `k = 2, n = 6, P_d = 0`, `f(z) = exp (2z/3)` satisfies
`f^6 + a f^4 f' = e^(4z) + (2a/3) e^(10z/3)`, jointly inhabiting `theorem21_IIB` when `a ≠ 0`. -/
theorem example_IIB_k2_n6 (a : ℂ) :
    let f : ℂ → ℂ := fun z ↦ Complex.exp ((2 / 3 : ℂ) * z)
    let p : Fin 2 → RatFunc ℂ := ![1, RatFunc.C (2 * a / 3)]
    let α : Fin 2 → ℂ[X] := ![4 * Polynomial.X, Polynomial.C (10 / 3 : ℂ) * Polynomial.X]
    (a ≠ 0 → HasNonConstDistinctExps p α) ∧ HasFinitePoles f ∧ satisfiesEq21 a 0 p α 6 f := by
  intro f p α
  have hf_diff : Differentiable ℂ f :=
    Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)
  have hf_poles : HasFinitePoles f := hasFinitePoles_of_differentiable hf_diff
  have hRHS : a ≠ 0 → HasNonConstDistinctExps p α := fun ha ↦ by
    rw [hasNonConstDistinctExps_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact one_ne_zero
      · exact ratFunc_C_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero ha) (by norm_num))
    · fin_cases i
      · change 1 ≤ (4 * Polynomial.X : ℂ[X]).natDegree
        have h : (4 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
      · change 1 ≤ (Polynomial.C (10 / 3 : ℂ) * Polynomial.X).natDegree
        rw [Polynomial.natDegree_C_mul_X (10 / 3 : ℂ) (by norm_num)]
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change 1 ≤ (4 * Polynomial.X - Polynomial.C (10 / 3 : ℂ) * Polynomial.X).natDegree
        rw [show 4 * Polynomial.X - Polynomial.C (10 / 3 : ℂ) * Polynomial.X =
            Polynomial.C ((4 : ℂ) - 10 / 3) * Polynomial.X by rw [map_sub, map_ofNat]; ring,
          Polynomial.natDegree_C_mul_X _ (by norm_num)]
      · change 1 ≤ (Polynomial.C (10 / 3 : ℂ) * Polynomial.X - 4 * Polynomial.X).natDegree
        rw [show Polynomial.C (10 / 3 : ℂ) * Polynomial.X - 4 * Polynomial.X =
            Polynomial.C ((10 / 3 : ℂ) - 4) * Polynomial.X by rw [map_sub, map_ofNat]; ring,
          Polynomial.natDegree_C_mul_X _ (by norm_num)]
      · exact absurd rfl hij
  have hsat : satisfiesEq21 a 0 p α 6 f := by
    rw [satisfiesEq21_iff]
    filter_upwards with z
    have hd : deriv f z = (2 / 3 : ℂ) * Complex.exp ((2 / 3 : ℂ) * z) :=
      deriv_cexp_const_mul (2 / 3 : ℂ) z
    simp only [evalRatDiffPoly_zero, add_zero, expRatSum_def, Fin.sum_univ_two, p, α,
      Matrix.cons_val_zero, Matrix.cons_val_one, evalRatFunc_one, one_mul, evalRatFunc_C,
      eval_mul, eval_ofNat, eval_C, eval_X, hd]
    have h6 : Complex.exp ((2 / 3 : ℂ) * z) ^ 6 = Complex.exp (4 * z) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have h5 : Complex.exp ((2 / 3 : ℂ) * z) ^ 4 * Complex.exp ((2 / 3 : ℂ) * z) =
        Complex.exp ((10 / 3 : ℂ) * z) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
    dsimp only [f]
    norm_num only
    rw [h6]
    calc Complex.exp (4 * z) + a * Complex.exp ((2 / 3 : ℂ) * z) ^ 4 *
          ((2 / 3 : ℂ) * Complex.exp ((2 / 3 : ℂ) * z))
        = Complex.exp (4 * z) + (2 * a / 3) *
            (Complex.exp ((2 / 3 : ℂ) * z) ^ 4 * Complex.exp ((2 / 3 : ℂ) * z)) := by ring
      _ = Complex.exp (4 * z) + (2 * a / 3) * Complex.exp ((10 / 3 : ℂ) * z) := by rw [h5]
  exact ⟨hRHS, hf_poles, hsat⟩

/-- Example (`main.tex` line 171): `k = 3, n = 7, P_d(z, f) = f''`, `f(z) = exp (2z/7)` satisfies
`f^7 + a f^5 f' + f'' = e^(2z) + (2a/7) e^(12z/7) + (4/49) e^(2z/7)`, jointly inhabiting
`theorem21_IIC` when `a ≠ 0`. -/
theorem example_IIC_k3_n7 (a : ℂ) :
    let f : ℂ → ℂ := fun z ↦ Complex.exp ((2 / 7 : ℂ) * z)
    let P : MvPolynomial ℕ (RatFunc ℂ) := MvPolynomial.X 2
    let p : Fin 3 → RatFunc ℂ := ![1, RatFunc.C (2 * a / 7), RatFunc.C (4 / 49)]
    let α : Fin 3 → ℂ[X] :=
      ![2 * Polynomial.X, Polynomial.C (12 / 7 : ℂ) * Polynomial.X,
        Polynomial.C (2 / 7 : ℂ) * Polynomial.X]
    P.totalDegree ≤ 7 - 3 - 3 ∧ (a ≠ 0 → HasNonConstDistinctExps p α) ∧
      HasFinitePoles f ∧ satisfiesEq21 a P p α 7 f := by
  intro f P p α
  have hP_deg : P.totalDegree ≤ 7 - 3 - 3 := by
    have h : P.totalDegree = 1 := MvPolynomial.totalDegree_X 2
    omega
  have hf_diff : Differentiable ℂ f :=
    Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)
  have hf_poles : HasFinitePoles f := hasFinitePoles_of_differentiable hf_diff
  have hRHS : a ≠ 0 → HasNonConstDistinctExps p α := fun ha ↦ by
    rw [hasNonConstDistinctExps_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact one_ne_zero
      · exact ratFunc_C_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero ha) (by norm_num))
      · exact ratFunc_C_ne_zero (by norm_num)
    · fin_cases i
      · change 1 ≤ (2 * Polynomial.X : ℂ[X]).natDegree
        have h : (2 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
      · change 1 ≤ (Polynomial.C (12 / 7 : ℂ) * Polynomial.X).natDegree
        rw [Polynomial.natDegree_C_mul_X (12 / 7 : ℂ) (by norm_num)]
      · change 1 ≤ (Polynomial.C (2 / 7 : ℂ) * Polynomial.X).natDegree
        rw [Polynomial.natDegree_C_mul_X (2 / 7 : ℂ) (by norm_num)]
    · fin_cases i <;> fin_cases j
      all_goals try exact absurd rfl hij
      · change 1 ≤ (2 * Polynomial.X - Polynomial.C (12 / 7 : ℂ) * Polynomial.X).natDegree
        rw [show 2 * Polynomial.X - Polynomial.C (12 / 7 : ℂ) * Polynomial.X =
            Polynomial.C ((2 : ℂ) - 12 / 7) * Polynomial.X by rw [map_sub, map_ofNat]; ring,
          Polynomial.natDegree_C_mul_X _ (by norm_num)]
      · change 1 ≤ (2 * Polynomial.X - Polynomial.C (2 / 7 : ℂ) * Polynomial.X).natDegree
        rw [show 2 * Polynomial.X - Polynomial.C (2 / 7 : ℂ) * Polynomial.X =
            Polynomial.C ((2 : ℂ) - 2 / 7) * Polynomial.X by rw [map_sub, map_ofNat]; ring,
          Polynomial.natDegree_C_mul_X _ (by norm_num)]
      · change 1 ≤ (Polynomial.C (12 / 7 : ℂ) * Polynomial.X - 2 * Polynomial.X).natDegree
        rw [show Polynomial.C (12 / 7 : ℂ) * Polynomial.X - 2 * Polynomial.X =
            Polynomial.C ((12 / 7 : ℂ) - 2) * Polynomial.X by rw [map_sub, map_ofNat]; ring,
          Polynomial.natDegree_C_mul_X _ (by norm_num)]
      · change 1 ≤ (Polynomial.C (12 / 7 : ℂ) * Polynomial.X -
            Polynomial.C (2 / 7 : ℂ) * Polynomial.X).natDegree
        rw [show Polynomial.C (12 / 7 : ℂ) * Polynomial.X -
            Polynomial.C (2 / 7 : ℂ) * Polynomial.X =
            Polynomial.C ((12 / 7 : ℂ) - 2 / 7) * Polynomial.X by rw [map_sub]; ring,
          Polynomial.natDegree_C_mul_X _ (by norm_num)]
      · change 1 ≤ (Polynomial.C (2 / 7 : ℂ) * Polynomial.X - 2 * Polynomial.X).natDegree
        rw [show Polynomial.C (2 / 7 : ℂ) * Polynomial.X - 2 * Polynomial.X =
            Polynomial.C ((2 / 7 : ℂ) - 2) * Polynomial.X by rw [map_sub, map_ofNat]; ring,
          Polynomial.natDegree_C_mul_X _ (by norm_num)]
      · change 1 ≤ (Polynomial.C (2 / 7 : ℂ) * Polynomial.X -
            Polynomial.C (12 / 7 : ℂ) * Polynomial.X).natDegree
        rw [show Polynomial.C (2 / 7 : ℂ) * Polynomial.X -
            Polynomial.C (12 / 7 : ℂ) * Polynomial.X =
            Polynomial.C ((2 / 7 : ℂ) - 12 / 7) * Polynomial.X by rw [map_sub]; ring,
          Polynomial.natDegree_C_mul_X _ (by norm_num)]
  have hsat : satisfiesEq21 a P p α 7 f := by
    rw [satisfiesEq21_iff]
    filter_upwards with z
    have hd : deriv f z = (2 / 7 : ℂ) * Complex.exp ((2 / 7 : ℂ) * z) :=
      deriv_cexp_const_mul (2 / 7 : ℂ) z
    have hd2 : iteratedDeriv 2 f z = (2 / 7 : ℂ) ^ 2 * Complex.exp ((2 / 7 : ℂ) * z) :=
      iteratedDeriv_two_cexp_const_mul (2 / 7 : ℂ) z
    simp only [P, evalRatDiffPoly_X, expRatSum_def, Fin.sum_univ_three, p, α,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, evalRatFunc_one, one_mul,
      evalRatFunc_C, eval_mul, eval_ofNat, eval_C, eval_X, hd, hd2]
    have h7 : Complex.exp ((2 / 7 : ℂ) * z) ^ 7 = Complex.exp (2 * z) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have h6 : Complex.exp ((2 / 7 : ℂ) * z) ^ 5 * Complex.exp ((2 / 7 : ℂ) * z) =
        Complex.exp ((12 / 7 : ℂ) * z) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
    dsimp only [f]
    norm_num only
    rw [h7]
    calc Complex.exp (2 * z) +
            a * Complex.exp ((2 / 7 : ℂ) * z) ^ 5 *
              ((2 / 7 : ℂ) * Complex.exp ((2 / 7 : ℂ) * z)) +
            (4 / 49 : ℂ) * Complex.exp ((2 / 7 : ℂ) * z)
        = Complex.exp (2 * z) + (2 * a / 7) *
            (Complex.exp ((2 / 7 : ℂ) * z) ^ 5 * Complex.exp ((2 / 7 : ℂ) * z)) +
            (4 / 49 : ℂ) * Complex.exp ((2 / 7 : ℂ) * z) := by ring
      _ = Complex.exp (2 * z) + (2 * a / 7) * Complex.exp ((12 / 7 : ℂ) * z) +
            (4 / 49 : ℂ) * Complex.exp ((2 / 7 : ℂ) * z) := by rw [h6]
  exact ⟨hP_deg, hRHS, hf_poles, hsat⟩

/-- Sharpness Example (`main.tex` lines 174--175): `k = 2, n = 4, d = 2 > n - k - 1`,
`f(z) = e^z + z + 1` solves `f^4 - 6(z+1)^2 (f'')^2 - 3(z+1)^3 f'' - (z+1)^3 f = e^(4z) +
4(z+1) e^(3z)`, yet `f` is not of the form `q(z) exp(Q(z))`. -/
theorem example_sharp_I_k2_n4 :
    let f : ℂ → ℂ := fun z ↦ Complex.exp z + z + 1
    let r1 : RatFunc ℂ := RatFunc.X + 1
    let P : MvPolynomial ℕ (RatFunc ℂ) :=
      -MvPolynomial.C (6 * r1 ^ 2) * MvPolynomial.X 2 ^ 2 -
        MvPolynomial.C (3 * r1 ^ 3) * MvPolynomial.X 2 -
        MvPolynomial.C (r1 ^ 3) * MvPolynomial.X 0
    let p : Fin 2 → RatFunc ℂ := ![1, 4 * r1]
    let α : Fin 2 → ℂ[X] := ![4 * Polynomial.X, 3 * Polynomial.X]
    P.totalDegree ≤ 2 ∧ HasNonConstDistinctExps p α ∧ HasFinitePoles f ∧
      satisfiesEq21 0 P p α 4 f ∧
      (¬ ∃ (q : RatFunc ℂ) (Q : ℂ[X]),
        f =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z)) := by
  intro f r1 P p α
  have hr1_ne : r1 ≠ 0 := by
    have h : (Polynomial.X + 1 : ℂ[X]) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (Polynomial.eval 0) h0; norm_num at h1
    simpa [r1, RatFunc.algebraMap_X] using RatFunc.algebraMap_ne_zero h
  have hRHS : HasNonConstDistinctExps p α := by
    rw [hasNonConstDistinctExps_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact one_ne_zero
      · exact mul_ne_zero (by norm_num) hr1_ne
    · fin_cases i
      · change 1 ≤ (4 * Polynomial.X : ℂ[X]).natDegree
        have h : (4 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
      · change 1 ≤ (3 * Polynomial.X : ℂ[X]).natDegree
        have h : (3 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change 1 ≤ (4 * Polynomial.X - 3 * Polynomial.X : ℂ[X]).natDegree
        rw [show (4 * Polynomial.X - 3 * Polynomial.X : ℂ[X]) = Polynomial.X by ring]; simp
      · change 1 ≤ (3 * Polynomial.X - 4 * Polynomial.X : ℂ[X]).natDegree
        rw [show (3 * Polynomial.X - 4 * Polynomial.X : ℂ[X]) = -Polynomial.X by ring]; simp
      · exact absurd rfl hij
  have hP_deg : P.totalDegree ≤ 2 := by
    dsimp only [P]
    rw [sub_eq_add_neg, sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_pow _ _).trans (by simp)
      · rw [MvPolynomial.totalDegree_neg]
        exact ((MvPolynomial.totalDegree_mul _ _).trans
          (add_le_add (by rw [MvPolynomial.totalDegree_C]) (MvPolynomial.totalDegree_X 2).le)).trans
          (by omega)
    · rw [MvPolynomial.totalDegree_neg]
      exact ((MvPolynomial.totalDegree_mul _ _).trans
        (add_le_add (by rw [MvPolynomial.totalDegree_C]) (MvPolynomial.totalDegree_X 0).le)).trans
        (by omega)
  have hf_diff : Differentiable ℂ f :=
    (Complex.differentiable_exp.add differentiable_id).add (differentiable_const 1)
  have hf_poles : HasFinitePoles f := hasFinitePoles_of_differentiable hf_diff
  have hr1_ev : evalRatFunc r1 =ᶠ[codiscrete ℂ] fun z ↦ z + 1 := by
    filter_upwards [evalRatFunc_add_eventuallyEq RatFunc.X 1] with z hz
    rw [hz, evalRatFunc_X, evalRatFunc_one]
  have h4r_ev : evalRatFunc (4 * r1) =ᶠ[codiscrete ℂ] fun z ↦ 4 * (z + 1) := by
    have h4 : (4 : RatFunc ℂ) * r1 = RatFunc.C 4 * r1 := by rw [map_ofNat]
    filter_upwards [evalRatFunc_C_mul_eventuallyEq 4 r1, hr1_ev] with z hc hr
    rw [h4, hc, hr]
  have hsat : satisfiesEq21 0 P p α 4 f := by
    rw [satisfiesEq21_iff]
    have h6r : (6 : RatFunc ℂ) * r1 ^ 2 = RatFunc.C 6 * r1 ^ 2 := by rw [map_ofNat]
    have h3r : (3 : RatFunc ℂ) * r1 ^ 3 = RatFunc.C 3 * r1 ^ 3 := by rw [map_ofNat]
    have hP_ev : evalRatDiffPoly P f =ᶠ[codiscrete ℂ]
        fun z ↦ -6 * (z + 1) ^ 2 * iteratedDeriv 2 f z ^ 2 -
          3 * (z + 1) ^ 3 * iteratedDeriv 2 f z - (z + 1) ^ 3 * f z := by
      filter_upwards [evalRatDiffPoly_sub_eventuallyEq
          (-MvPolynomial.C (6 * r1 ^ 2) * MvPolynomial.X 2 ^ 2 -
            MvPolynomial.C (3 * r1 ^ 3) * MvPolynomial.X 2)
          (MvPolynomial.C (r1 ^ 3) * MvPolynomial.X 0) f,
        evalRatDiffPoly_sub_eventuallyEq (-MvPolynomial.C (6 * r1 ^ 2) * MvPolynomial.X 2 ^ 2)
          (MvPolynomial.C (3 * r1 ^ 3) * MvPolynomial.X 2) f,
        evalRatDiffPoly_mul_eventuallyEq (-MvPolynomial.C (6 * r1 ^ 2)) (MvPolynomial.X 2 ^ 2) f,
        evalRatDiffPoly_mul_eventuallyEq (MvPolynomial.X 2) (MvPolynomial.X 2) f,
        evalRatDiffPoly_mul_eventuallyEq (MvPolynomial.C (3 * r1 ^ 3)) (MvPolynomial.X 2) f,
        evalRatDiffPoly_mul_eventuallyEq (MvPolynomial.C (r1 ^ 3)) (MvPolynomial.X 0) f,
        evalRatFunc_C_mul_eventuallyEq 6 (r1 ^ 2),
        evalRatFunc_C_mul_eventuallyEq 3 (r1 ^ 3),
        evalRatFunc_pow_eventuallyEq r1 2,
        evalRatFunc_pow_eventuallyEq r1 3,
        hr1_ev] with z hs1 hs2 hm1 hm2 hm3 hm4 hc6 hc3 hp2 hp3 hrz
      dsimp only [P]
      rw [hs1, hs2, hm1, evalRatDiffPoly_neg, evalRatDiffPoly_C,
        show (MvPolynomial.X 2 : MvPolynomial ℕ (RatFunc ℂ)) ^ 2 =
          MvPolynomial.X 2 * MvPolynomial.X 2 from sq _, hm2, hm3, hm4,
        evalRatDiffPoly_C, evalRatDiffPoly_C, evalRatDiffPoly_X, evalRatDiffPoly_X,
        iteratedDeriv_zero, h6r, h3r, hc6, hc3, hp2, hp3, hrz]
      ring
    filter_upwards [hP_ev, h4r_ev] with z hPz h4r
    have hf_eqR : f = fun w : ℂ ↦ Complex.exp w + (Polynomial.X + 1 : ℂ[X]).eval w := by
      ext w; simp [f, add_assoc]
    have hd2 : iteratedDeriv 2 f z = Complex.exp z := by
      rw [hf_eqR, iteratedDeriv_two_cexp_add_poly]; simp
    rw [zero_mul, zero_mul, add_zero, hPz, hd2]
    simp only [expRatSum_def, Fin.sum_univ_two, p, α, Matrix.cons_val_zero, Matrix.cons_val_one,
      evalRatFunc_one, one_mul, eval_mul, eval_ofNat, eval_X]
    rw [h4r]
    have h4e : Complex.exp (4 * z) = Complex.exp z ^ 4 := by
      rw [← Complex.exp_nat_mul]; simp
    have h3e : Complex.exp (3 * z) = Complex.exp z ^ 3 := by
      rw [← Complex.exp_nat_mul]; simp
    dsimp only [f]
    rw [h4e, h3e]
    ring
  have hf_not : ¬ ∃ (q : RatFunc ℂ) (Q : ℂ[X]),
      f =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z) := by
    have hne : (Polynomial.X + 1 : ℂ[X]) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (Polynomial.eval 0) h0; norm_num at h1
    have hf_eq : f = fun z ↦ Complex.exp z + (Polynomial.X + 1 : ℂ[X]).eval z := by
      ext z; simp [f, add_assoc]
    rw [hf_eq]
    exact not_exists_eq_evalRatFunc_mul_cexp_poly_cexp_add_poly hne
  exact ⟨hP_deg, hRHS, hf_poles, hsat, hf_not⟩

/-- Sharpness Example (`main.tex` lines 176--177): `k = 3, n = 5, d = 2 > n - k - 1`,
`f(z) = e^z - 1` solves `f^5 + 10 f f' + 5 f' + 1 = e^(5z) - 5 e^(4z) + 10 e^(3z)`, yet `f` is
not of the form `q(z) exp(Q(z))`. -/
theorem example_sharp_I_k3_n5 :
    let f : ℂ → ℂ := fun z ↦ Complex.exp z - 1
    let P : MvPolynomial ℕ (RatFunc ℂ) :=
      10 * MvPolynomial.X 0 * MvPolynomial.X 1 + 5 * MvPolynomial.X 1 + 1
    let p : Fin 3 → RatFunc ℂ := ![1, -5, 10]
    let α : Fin 3 → ℂ[X] := ![5 * Polynomial.X, 4 * Polynomial.X, 3 * Polynomial.X]
    P.totalDegree ≤ 2 ∧ HasNonConstDistinctExps p α ∧ HasFinitePoles f ∧
      satisfiesEq21 0 P p α 5 f ∧
      (¬ ∃ (q : RatFunc ℂ) (Q : ℂ[X]),
        f =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z)) := by
  intro f P p α
  have hRHS : HasNonConstDistinctExps p α := by
    rw [hasNonConstDistinctExps_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [p], fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · change 1 ≤ (5 * Polynomial.X : ℂ[X]).natDegree
        have h : (5 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
      · change 1 ≤ (4 * Polynomial.X : ℂ[X]).natDegree
        have h : (4 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
      · change 1 ≤ (3 * Polynomial.X : ℂ[X]).natDegree
        have h : (3 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
    · fin_cases i <;> fin_cases j
      all_goals try exact absurd rfl hij
      · change 1 ≤ (5 * Polynomial.X - 4 * Polynomial.X : ℂ[X]).natDegree
        rw [show (5 * Polynomial.X - 4 * Polynomial.X : ℂ[X]) = Polynomial.X by ring]; simp
      · change 1 ≤ (5 * Polynomial.X - 3 * Polynomial.X : ℂ[X]).natDegree
        rw [show (5 * Polynomial.X - 3 * Polynomial.X : ℂ[X]) = 2 * Polynomial.X by ring]
        have h : (2 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
      · change 1 ≤ (4 * Polynomial.X - 5 * Polynomial.X : ℂ[X]).natDegree
        rw [show (4 * Polynomial.X - 5 * Polynomial.X : ℂ[X]) = -Polynomial.X by ring]; simp
      · change 1 ≤ (4 * Polynomial.X - 3 * Polynomial.X : ℂ[X]).natDegree
        rw [show (4 * Polynomial.X - 3 * Polynomial.X : ℂ[X]) = Polynomial.X by ring]; simp
      · change 1 ≤ (3 * Polynomial.X - 5 * Polynomial.X : ℂ[X]).natDegree
        rw [show (3 * Polynomial.X - 5 * Polynomial.X : ℂ[X]) = -2 * Polynomial.X by ring]
        have h : (-2 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
      · change 1 ≤ (3 * Polynomial.X - 4 * Polynomial.X : ℂ[X]).natDegree
        rw [show (3 * Polynomial.X - 4 * Polynomial.X : ℂ[X]) = -Polynomial.X by ring]; simp
  have hP_deg : P.totalDegree ≤ 2 := by
    dsimp only [P]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h10 : (10 * MvPolynomial.X 0 : MvPolynomial ℕ (RatFunc ℂ)).totalDegree ≤ 1 := by
        rw [show (10 : MvPolynomial ℕ (RatFunc ℂ)) = MvPolynomial.C 10 from rfl]
        exact (MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X 0).le)
      exact (add_le_add h10 (MvPolynomial.totalDegree_X 1).le).trans (by omega)
    · rw [show (5 : MvPolynomial ℕ (RatFunc ℂ)) = MvPolynomial.C 5 from rfl]
      exact ((MvPolynomial.totalDegree_mul _ _).trans
        (add_le_add (by rw [MvPolynomial.totalDegree_C]) (MvPolynomial.totalDegree_X 1).le)).trans
        (by omega)
  have hf_diff : Differentiable ℂ f := Complex.differentiable_exp.sub (differentiable_const 1)
  have hf_poles : HasFinitePoles f := hasFinitePoles_of_differentiable hf_diff
  have hsat : satisfiesEq21 0 P p α 5 f := by
    rw [satisfiesEq21_iff]
    have h10 : (10 * MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial ℕ (RatFunc ℂ)) =
        MvPolynomial.C (RatFunc.C 10) * (MvPolynomial.X 0 * MvPolynomial.X 1) := by
      simp only [map_ofNat, mul_assoc]
    have h5 : (5 * MvPolynomial.X 1 : MvPolynomial ℕ (RatFunc ℂ)) =
        MvPolynomial.C (RatFunc.C 5) * MvPolynomial.X 1 := by
      simp only [map_ofNat]
    have hP_ev : evalRatDiffPoly P f =ᶠ[codiscrete ℂ]
        fun z ↦ 10 * f z * deriv f z + 5 * deriv f z + 1 := by
      filter_upwards [evalRatDiffPoly_add_eventuallyEq
          (10 * MvPolynomial.X 0 * MvPolynomial.X 1 + 5 * MvPolynomial.X 1) 1 f,
        evalRatDiffPoly_add_eventuallyEq (10 * MvPolynomial.X 0 * MvPolynomial.X 1)
          (5 * MvPolynomial.X 1) f,
        evalRatDiffPoly_mul_eventuallyEq (MvPolynomial.X 0) (MvPolynomial.X 1) f]
        with z ha1 ha2 hm
      dsimp only [P]
      rw [ha1, ha2, evalRatDiffPoly_one, h10, h5, evalRatDiffPoly_smul, evalRatDiffPoly_smul, hm,
        evalRatDiffPoly_X, evalRatDiffPoly_X, iteratedDeriv_zero, iteratedDeriv_one]
      ring
    filter_upwards [hP_ev] with z hPz
    have hf_eqR : f = fun w : ℂ ↦ Complex.exp w + (-1 : ℂ[X]).eval w := by
      ext w; simp [f, sub_eq_add_neg]
    have hdf : deriv f z = Complex.exp z := by
      rw [hf_eqR, deriv_cexp_add_poly]; simp
    rw [zero_mul, zero_mul, add_zero, hPz, hdf]
    simp only [expRatSum_def, Fin.sum_univ_three, p, α, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, evalRatFunc_one, one_mul, eval_mul, eval_ofNat, eval_X]
    have he_m5 : evalRatFunc (-5 : RatFunc ℂ) z = -5 := by
      rw [evalRatFunc_neg, ← map_ofNat RatFunc.C 5, evalRatFunc_C]
    have he_10 : evalRatFunc (10 : RatFunc ℂ) z = 10 := by
      rw [← map_ofNat RatFunc.C 10, evalRatFunc_C]
    have h5e : Complex.exp (5 * z) = Complex.exp z ^ 5 := by
      rw [← Complex.exp_nat_mul]; simp
    have h4e : Complex.exp (4 * z) = Complex.exp z ^ 4 := by
      rw [← Complex.exp_nat_mul]; simp
    have h3e : Complex.exp (3 * z) = Complex.exp z ^ 3 := by
      rw [← Complex.exp_nat_mul]; simp
    dsimp only [f]
    rw [he_m5, he_10, h5e, h4e, h3e]
    ring
  have hf_not : ¬ ∃ (q : RatFunc ℂ) (Q : ℂ[X]),
      f =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z) := by
    have hf_eq : f = fun z ↦ Complex.exp z + (-1 : ℂ[X]).eval z := by
      ext z; simp [f, sub_eq_add_neg]
    rw [hf_eq]
    exact not_exists_eq_evalRatFunc_mul_cexp_poly_cexp_add_poly (neg_ne_zero.mpr one_ne_zero)
  exact ⟨hP_deg, hRHS, hf_poles, hsat, hf_not⟩

/-- Sharpness Example (`main.tex` lines 179--180): `k = 4, n = 5 = k + 1, d = 1 = n - k`,
`f(z) = e^z + z - 1` solves `f^5 - 4(z-1)^4 f'' - (z-1)^4 f = e^(5z) + 5(z-1) e^(4z) +
10(z-1)^2 e^(3z) + 10(z-1)^3 e^(2z)`, yet `f` is not of the form `q(z) exp(Q(z))`. -/
theorem example_sharp_I_k4_n5 :
    let f : ℂ → ℂ := fun z ↦ Complex.exp z + z - 1
    let r1 : RatFunc ℂ := RatFunc.X - 1
    let P : MvPolynomial ℕ (RatFunc ℂ) :=
      -MvPolynomial.C (4 * r1 ^ 4) * MvPolynomial.X 2 - MvPolynomial.C (r1 ^ 4) * MvPolynomial.X 0
    let p : Fin 4 → RatFunc ℂ := ![1, 5 * r1, 10 * r1 ^ 2, 10 * r1 ^ 3]
    let α : Fin 4 → ℂ[X] :=
      ![5 * Polynomial.X, 4 * Polynomial.X, 3 * Polynomial.X, 2 * Polynomial.X]
    P.totalDegree ≤ 1 ∧ HasNonConstDistinctExps p α ∧ HasFinitePoles f ∧
      satisfiesEq21 0 P p α 5 f ∧
      (¬ ∃ (q : RatFunc ℂ) (Q : ℂ[X]),
        f =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z)) := by
  intro f r1 P p α
  have hr1_ne : r1 ≠ 0 := by
    have h : (Polynomial.X - 1 : ℂ[X]) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (Polynomial.eval 0) h0; norm_num at h1
    simpa [r1, RatFunc.algebraMap_X] using RatFunc.algebraMap_ne_zero h
  have hRHS : HasNonConstDistinctExps p α := by
    rw [hasNonConstDistinctExps_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact one_ne_zero
      · exact mul_ne_zero (by norm_num) hr1_ne
      · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hr1_ne)
      · exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hr1_ne)
    · fin_cases i
      · change 1 ≤ (5 * Polynomial.X : ℂ[X]).natDegree
        have h : (5 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
      · change 1 ≤ (4 * Polynomial.X : ℂ[X]).natDegree
        have h : (4 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
      · change 1 ≤ (3 * Polynomial.X : ℂ[X]).natDegree
        have h : (3 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
      · change 1 ≤ (2 * Polynomial.X : ℂ[X]).natDegree
        have h : (2 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
    · fin_cases i <;> fin_cases j
      all_goals try exact absurd rfl hij
      · change 1 ≤ (5 * Polynomial.X - 4 * Polynomial.X : ℂ[X]).natDegree
        rw [show (5 * Polynomial.X - 4 * Polynomial.X : ℂ[X]) = Polynomial.X by ring]; simp
      · change 1 ≤ (5 * Polynomial.X - 3 * Polynomial.X : ℂ[X]).natDegree
        rw [show (5 * Polynomial.X - 3 * Polynomial.X : ℂ[X]) = 2 * Polynomial.X by ring]
        have h : (2 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
      · change 1 ≤ (5 * Polynomial.X - 2 * Polynomial.X : ℂ[X]).natDegree
        rw [show (5 * Polynomial.X - 2 * Polynomial.X : ℂ[X]) = 3 * Polynomial.X by ring]
        have h : (3 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
      · change 1 ≤ (4 * Polynomial.X - 5 * Polynomial.X : ℂ[X]).natDegree
        rw [show (4 * Polynomial.X - 5 * Polynomial.X : ℂ[X]) = -Polynomial.X by ring]; simp
      · change 1 ≤ (4 * Polynomial.X - 3 * Polynomial.X : ℂ[X]).natDegree
        rw [show (4 * Polynomial.X - 3 * Polynomial.X : ℂ[X]) = Polynomial.X by ring]; simp
      · change 1 ≤ (4 * Polynomial.X - 2 * Polynomial.X : ℂ[X]).natDegree
        rw [show (4 * Polynomial.X - 2 * Polynomial.X : ℂ[X]) = 2 * Polynomial.X by ring]
        have h : (2 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
      · change 1 ≤ (3 * Polynomial.X - 5 * Polynomial.X : ℂ[X]).natDegree
        rw [show (3 * Polynomial.X - 5 * Polynomial.X : ℂ[X]) = -2 * Polynomial.X by ring]
        have h : (-2 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
      · change 1 ≤ (3 * Polynomial.X - 4 * Polynomial.X : ℂ[X]).natDegree
        rw [show (3 * Polynomial.X - 4 * Polynomial.X : ℂ[X]) = -Polynomial.X by ring]; simp
      · change 1 ≤ (3 * Polynomial.X - 2 * Polynomial.X : ℂ[X]).natDegree
        rw [show (3 * Polynomial.X - 2 * Polynomial.X : ℂ[X]) = Polynomial.X by ring]; simp
      · change 1 ≤ (2 * Polynomial.X - 5 * Polynomial.X : ℂ[X]).natDegree
        rw [show (2 * Polynomial.X - 5 * Polynomial.X : ℂ[X]) = -3 * Polynomial.X by ring]
        have h : (-3 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
      · change 1 ≤ (2 * Polynomial.X - 4 * Polynomial.X : ℂ[X]).natDegree
        rw [show (2 * Polynomial.X - 4 * Polynomial.X : ℂ[X]) = -2 * Polynomial.X by ring]
        have h : (-2 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
      · change 1 ≤ (2 * Polynomial.X - 3 * Polynomial.X : ℂ[X]).natDegree
        rw [show (2 * Polynomial.X - 3 * Polynomial.X : ℂ[X]) = -Polynomial.X by ring]; simp
  have hP_deg : P.totalDegree ≤ 1 := by
    dsimp only [P]
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_X 2).le
    · rw [MvPolynomial.totalDegree_neg]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_X 0).le
  have hf_diff : Differentiable ℂ f :=
    (Complex.differentiable_exp.add differentiable_id).sub (differentiable_const 1)
  have hf_poles : HasFinitePoles f := hasFinitePoles_of_differentiable hf_diff
  have hr1_ev : evalRatFunc r1 =ᶠ[codiscrete ℂ] fun z ↦ z - 1 := by
    filter_upwards [evalRatFunc_sub_eventuallyEq RatFunc.X 1] with z hz
    rw [hz, evalRatFunc_X, evalRatFunc_one]
  have h5r_ev : evalRatFunc (5 * r1) =ᶠ[codiscrete ℂ] fun z ↦ 5 * (z - 1) := by
    have h5 : (5 : RatFunc ℂ) * r1 = RatFunc.C 5 * r1 := by rw [map_ofNat]
    filter_upwards [evalRatFunc_C_mul_eventuallyEq 5 r1, hr1_ev] with z hc hr
    rw [h5, hc, hr]
  have h10r2_ev : evalRatFunc (10 * r1 ^ 2) =ᶠ[codiscrete ℂ] fun z ↦ 10 * (z - 1) ^ 2 := by
    have h10 : (10 : RatFunc ℂ) * r1 ^ 2 = RatFunc.C 10 * r1 ^ 2 := by rw [map_ofNat]
    filter_upwards [evalRatFunc_C_mul_eventuallyEq 10 (r1 ^ 2),
      evalRatFunc_pow_eventuallyEq r1 2, hr1_ev] with z hc hp hr
    rw [h10, hc, hp, hr]
  have h10r3_ev : evalRatFunc (10 * r1 ^ 3) =ᶠ[codiscrete ℂ] fun z ↦ 10 * (z - 1) ^ 3 := by
    have h10 : (10 : RatFunc ℂ) * r1 ^ 3 = RatFunc.C 10 * r1 ^ 3 := by rw [map_ofNat]
    filter_upwards [evalRatFunc_C_mul_eventuallyEq 10 (r1 ^ 3),
      evalRatFunc_pow_eventuallyEq r1 3, hr1_ev] with z hc hp hr
    rw [h10, hc, hp, hr]
  have hsat : satisfiesEq21 0 P p α 5 f := by
    rw [satisfiesEq21_iff]
    have h4r : (4 : RatFunc ℂ) * r1 ^ 4 = RatFunc.C 4 * r1 ^ 4 := by rw [map_ofNat]
    have hP_ev : evalRatDiffPoly P f =ᶠ[codiscrete ℂ]
        fun z ↦ -4 * (z - 1) ^ 4 * iteratedDeriv 2 f z - (z - 1) ^ 4 * f z := by
      filter_upwards [evalRatDiffPoly_sub_eventuallyEq
          (-MvPolynomial.C (4 * r1 ^ 4) * MvPolynomial.X 2)
          (MvPolynomial.C (r1 ^ 4) * MvPolynomial.X 0) f,
        evalRatDiffPoly_mul_eventuallyEq (-MvPolynomial.C (4 * r1 ^ 4)) (MvPolynomial.X 2) f,
        evalRatDiffPoly_mul_eventuallyEq (MvPolynomial.C (r1 ^ 4)) (MvPolynomial.X 0) f,
        evalRatFunc_C_mul_eventuallyEq 4 (r1 ^ 4),
        evalRatFunc_pow_eventuallyEq r1 4, hr1_ev] with z hs hm1 hm2 hc4 hp4 hrz
      dsimp only [P]
      rw [hs, hm1, hm2, evalRatDiffPoly_neg, evalRatDiffPoly_C, evalRatDiffPoly_C,
        evalRatDiffPoly_X, evalRatDiffPoly_X, iteratedDeriv_zero, h4r, hc4, hp4, hrz]
      ring
    filter_upwards [hP_ev, h5r_ev, h10r2_ev, h10r3_ev] with z hPz h5r h10r2 h10r3
    have hf_eqR : f = fun w : ℂ ↦ Complex.exp w + (Polynomial.X - 1 : ℂ[X]).eval w := by
      ext w; simp [f, add_sub_assoc]
    have hd2 : iteratedDeriv 2 f z = Complex.exp z := by
      rw [hf_eqR, iteratedDeriv_two_cexp_add_poly]; simp
    rw [zero_mul, zero_mul, add_zero, hPz, hd2]
    simp only [expRatSum_def, Fin.sum_univ_four, p, α, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, evalRatFunc_one, one_mul, eval_mul, eval_ofNat, eval_X]
    rw [h5r, h10r2, h10r3]
    have h5e : Complex.exp (5 * z) = Complex.exp z ^ 5 := by rw [← Complex.exp_nat_mul]; simp
    have h4e : Complex.exp (4 * z) = Complex.exp z ^ 4 := by rw [← Complex.exp_nat_mul]; simp
    have h3e : Complex.exp (3 * z) = Complex.exp z ^ 3 := by rw [← Complex.exp_nat_mul]; simp
    have h2e : Complex.exp (2 * z) = Complex.exp z ^ 2 := by rw [← Complex.exp_nat_mul]; simp
    dsimp only [f]
    rw [h5e, h4e, h3e, h2e]
    ring
  have hf_not : ¬ ∃ (q : RatFunc ℂ) (Q : ℂ[X]),
      f =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z) := by
    have hne : (Polynomial.X - 1 : ℂ[X]) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (Polynomial.eval 0) h0; norm_num at h1
    have hf_eq : f = fun z ↦ Complex.exp z + (Polynomial.X - 1 : ℂ[X]).eval z := by
      ext z; simp [f, add_sub_assoc]
    rw [hf_eq]
    exact not_exists_eq_evalRatFunc_mul_cexp_poly_cexp_add_poly hne
  exact ⟨hP_deg, hRHS, hf_poles, hsat, hf_not⟩

/-- Sharpness Example (`main.tex` lines 184--185): `k = 3, n = 7, d = 2 > n - k - 3, a = -7/2`,
`f(z) = e^z + 1` solves `f^7 - (7/2) f^5 f' - (7/2) f f' - 1 = e^(7z) + (7/2) e^(6z) +
(7/2) e^(5z)`, yet `f` is not of the form `q(z) exp(Q(z))`. -/
theorem example_sharp_II_k3_n7 :
    let f : ℂ → ℂ := fun z ↦ Complex.exp z + 1
    let a : ℂ := -7 / 2
    let P : MvPolynomial ℕ (RatFunc ℂ) :=
      MvPolynomial.C (RatFunc.C (-7 / 2)) * MvPolynomial.X 0 * MvPolynomial.X 1 - 1
    let p : Fin 3 → RatFunc ℂ := ![1, RatFunc.C (7 / 2), RatFunc.C (7 / 2)]
    let α : Fin 3 → ℂ[X] := ![7 * Polynomial.X, 6 * Polynomial.X, 5 * Polynomial.X]
    P.totalDegree ≤ 2 ∧ HasNonConstDistinctExps p α ∧ HasFinitePoles f ∧
      satisfiesEq21 a P p α 7 f ∧
      (¬ ∃ (q : RatFunc ℂ) (Q : ℂ[X]),
        f =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z)) := by
  intro f a P p α
  have hRHS : HasNonConstDistinctExps p α := by
    rw [hasNonConstDistinctExps_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact one_ne_zero
      · exact ratFunc_C_ne_zero (by norm_num)
      · exact ratFunc_C_ne_zero (by norm_num)
    · fin_cases i
      · change 1 ≤ (7 * Polynomial.X : ℂ[X]).natDegree
        have h : (7 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
      · change 1 ≤ (6 * Polynomial.X : ℂ[X]).natDegree
        have h : (6 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
      · change 1 ≤ (5 * Polynomial.X : ℂ[X]).natDegree
        have h : (5 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
    · fin_cases i <;> fin_cases j
      all_goals try exact absurd rfl hij
      · change 1 ≤ (7 * Polynomial.X - 6 * Polynomial.X : ℂ[X]).natDegree
        rw [show (7 * Polynomial.X - 6 * Polynomial.X : ℂ[X]) = Polynomial.X by ring]; simp
      · change 1 ≤ (7 * Polynomial.X - 5 * Polynomial.X : ℂ[X]).natDegree
        rw [show (7 * Polynomial.X - 5 * Polynomial.X : ℂ[X]) = 2 * Polynomial.X by ring]
        have h : (2 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
      · change 1 ≤ (6 * Polynomial.X - 7 * Polynomial.X : ℂ[X]).natDegree
        rw [show (6 * Polynomial.X - 7 * Polynomial.X : ℂ[X]) = -Polynomial.X by ring]; simp
      · change 1 ≤ (6 * Polynomial.X - 5 * Polynomial.X : ℂ[X]).natDegree
        rw [show (6 * Polynomial.X - 5 * Polynomial.X : ℂ[X]) = Polynomial.X by ring]; simp
      · change 1 ≤ (5 * Polynomial.X - 7 * Polynomial.X : ℂ[X]).natDegree
        rw [show (5 * Polynomial.X - 7 * Polynomial.X : ℂ[X]) = -2 * Polynomial.X by ring]
        have h : (-2 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
        omega
      · change 1 ≤ (5 * Polynomial.X - 6 * Polynomial.X : ℂ[X]).natDegree
        rw [show (5 * Polynomial.X - 6 * Polynomial.X : ℂ[X]) = -Polynomial.X by ring]; simp
  have hP_deg : P.totalDegree ≤ 2 := by
    dsimp only [P]
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    rw [mul_assoc]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hf_diff : Differentiable ℂ f := Complex.differentiable_exp.add (differentiable_const 1)
  have hf_poles : HasFinitePoles f := hasFinitePoles_of_differentiable hf_diff
  have hsat : satisfiesEq21 a P p α 7 f := by
    rw [satisfiesEq21_iff]
    have hP_ev : evalRatDiffPoly P f =ᶠ[codiscrete ℂ]
        fun z ↦ (-7 / 2 : ℂ) * (f z * deriv f z) - 1 := by
      filter_upwards [evalRatDiffPoly_sub_eventuallyEq
          (MvPolynomial.C (RatFunc.C (-7 / 2)) * MvPolynomial.X 0 * MvPolynomial.X 1) 1 f,
        evalRatDiffPoly_mul_eventuallyEq (MvPolynomial.X 0) (MvPolynomial.X 1) f] with z hs hm
      dsimp only [P]
      rw [hs, evalRatDiffPoly_one, mul_assoc, evalRatDiffPoly_smul, hm, evalRatDiffPoly_X,
        evalRatDiffPoly_X, iteratedDeriv_zero, iteratedDeriv_one]
    filter_upwards [hP_ev] with z hPz
    have hf_eqR : f = fun w : ℂ ↦ Complex.exp w + (1 : ℂ[X]).eval w := by ext w; simp [f]
    have hdf : deriv f z = Complex.exp z := by
      rw [hf_eqR, deriv_cexp_add_poly]; simp
    rw [hPz, hdf]
    simp only [expRatSum_def, Fin.sum_univ_three, p, α, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, evalRatFunc_one, one_mul, evalRatFunc_C,
      eval_mul, eval_ofNat, eval_X]
    have h7e : Complex.exp (7 * z) = Complex.exp z ^ 7 := by rw [← Complex.exp_nat_mul]; simp
    have h6e : Complex.exp (6 * z) = Complex.exp z ^ 6 := by rw [← Complex.exp_nat_mul]; simp
    have h5e : Complex.exp (5 * z) = Complex.exp z ^ 5 := by rw [← Complex.exp_nat_mul]; simp
    dsimp only [a, f]
    rw [h7e, h6e, h5e]
    norm_num; ring
  have hf_not : ¬ ∃ (q : RatFunc ℂ) (Q : ℂ[X]),
      f =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc q z * Complex.exp (Q.eval z) := by
    have hf_eq : f = fun z ↦ Complex.exp z + (1 : ℂ[X]).eval z := by ext z; simp [f]
    rw [hf_eq]
    exact not_exists_eq_evalRatFunc_mul_cexp_poly_cexp_add_poly one_ne_zero
  exact ⟨hP_deg, hRHS, hf_poles, hsat, hf_not⟩

/-! ### Section 2: Joint Non-Vacuity Witnesses for Theorem 2.1 `(IA)` and `corollary_theoremF` -/

/-- Joint non-vacuity witness for `theorem21_IA` at `k = 1, n = 2, P = 0`, `f(z) = exp z`,
showing all hypotheses and the conclusion of `theorem21_IA` hold simultaneously. -/
theorem example_IA_witness :
    let f : ℂ → ℂ := Complex.exp
    let p : Fin 1 → RatFunc ℂ := ![1]
    let α : Fin 1 → ℂ[X] := ![2 * Polynomial.X]
    HasNonConstDistinctExps p α ∧ HasFinitePoles f ∧ satisfiesEq21 0 0 p α 2 f := by
  intro f p α
  have hRHS : HasNonConstDistinctExps p α := by
    rw [hasNonConstDistinctExps_iff]
    refine ⟨fun i ↦ by fin_cases i; exact one_ne_zero, fun i ↦ ?_, fun i j hij ↦
      absurd (Subsingleton.elim i j) hij⟩
    fin_cases i
    change 1 ≤ (2 * Polynomial.X : ℂ[X]).natDegree
    have h : (2 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
    omega
  have hf_poles : HasFinitePoles f := hasFinitePoles_of_differentiable Complex.differentiable_exp
  have hsat : satisfiesEq21 0 0 p α 2 f := by
    rw [satisfiesEq21_iff]
    filter_upwards with z
    simp only [zero_mul, add_zero, evalRatDiffPoly_zero, expRatSum_def, Fin.sum_univ_one, p, α,
      Matrix.cons_val_zero, evalRatFunc_one, one_mul, eval_mul, eval_ofNat, eval_X, f]
    rw [← Complex.exp_nat_mul]; simp
  exact ⟨hRHS, hf_poles, hsat⟩

/-- Joint non-vacuity witness for `corollary_theoremF` at `k = 3, n = 6, d = 2 ≤ n - 4`,
`P_d(z, f) = f^2 + f'`, `f(z) = exp z` solving `f^6 + f^2 + f' = e^(6z) + e^(2z) + e^z`. -/
theorem example_corollary_theoremF_witness :
    let f : ℂ → ℂ := Complex.exp
    let P : MvPolynomial ℕ (RatFunc ℂ) := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1
    let p : Fin 3 → RatFunc ℂ := ![1, 1, 1]
    let α : Fin 3 → ℂ[X] := ![6 * Polynomial.X, 2 * Polynomial.X, Polynomial.X]
    P.totalDegree ≤ 2 ∧
      (∀ j : Fin 3, p j ≠ 0) ∧
      (∀ j : Fin 3, 1 ≤ (α j).natDegree) ∧
      (∀ i j : Fin 3, i ≠ j → (α i).derivative ≠ (α j).derivative) ∧
      HasFinitePoles f ∧
      satisfiesEq21 0 P p α 6 f := by
  intro f P p α
  have hP_deg : P.totalDegree ≤ 2 := by
    dsimp only [P]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp)
    · exact (MvPolynomial.totalDegree_X 1).le.trans (by omega)
  have hp : ∀ j : Fin 3, p j ≠ 0 := fun j ↦ by fin_cases j <;> exact one_ne_zero
  have hα_deg : ∀ j : Fin 3, 1 ≤ (α j).natDegree := fun j ↦ by
    fin_cases j
    · change 1 ≤ (6 * Polynomial.X : ℂ[X]).natDegree
      have h : (6 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
      omega
    · change 1 ≤ (2 * Polynomial.X : ℂ[X]).natDegree
      have h : (2 * Polynomial.X : ℂ[X]).natDegree = 1 := by compute_degree!
      omega
    · change 1 ≤ (Polynomial.X : ℂ[X]).natDegree; simp
  have hα_deriv_ne : ∀ i j : Fin 3, i ≠ j → (α i).derivative ≠ (α j).derivative := by
    have hd0 : ((α 0).derivative).coeff 0 = 6 := by
      dsimp only [α, Matrix.cons_val_zero]
      rw [show (6 : ℂ[X]) * Polynomial.X = Polynomial.C 6 * Polynomial.X by rw [map_ofNat],
        Polynomial.derivative_C_mul_X, Polynomial.coeff_C_zero]
    have hd1 : ((α 1).derivative).coeff 0 = 2 := by
      dsimp only [α, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show (2 : ℂ[X]) * Polynomial.X = Polynomial.C 2 * Polynomial.X by rw [map_ofNat],
        Polynomial.derivative_C_mul_X, Polynomial.coeff_C_zero]
    have hd2 : ((α 2).derivative).coeff 0 = 1 := by
      dsimp only [α, Matrix.cons_val]
      simp
    intro i j hij hd
    have hc := congrArg (fun g : ℂ[X] ↦ g.coeff 0) hd
    fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hij
    · change ((α 0).derivative).coeff 0 = ((α 1).derivative).coeff 0 at hc
      rw [hd0, hd1] at hc; norm_num at hc
    · change ((α 0).derivative).coeff 0 = ((α 2).derivative).coeff 0 at hc
      rw [hd0, hd2] at hc; norm_num at hc
    · change ((α 1).derivative).coeff 0 = ((α 0).derivative).coeff 0 at hc
      rw [hd1, hd0] at hc; norm_num at hc
    · change ((α 1).derivative).coeff 0 = ((α 2).derivative).coeff 0 at hc
      rw [hd1, hd2] at hc; norm_num at hc
    · change ((α 2).derivative).coeff 0 = ((α 0).derivative).coeff 0 at hc
      rw [hd2, hd0] at hc; norm_num at hc
    · change ((α 2).derivative).coeff 0 = ((α 1).derivative).coeff 0 at hc
      rw [hd2, hd1] at hc; norm_num at hc
  have hf_poles : HasFinitePoles f := hasFinitePoles_of_differentiable Complex.differentiable_exp
  have hsat : satisfiesEq21 0 P p α 6 f := by
    rw [satisfiesEq21_iff]
    have hP_ev : evalRatDiffPoly P f =ᶠ[codiscrete ℂ] fun z ↦ f z ^ 2 + deriv f z := by
      filter_upwards [evalRatDiffPoly_add_eventuallyEq (MvPolynomial.X 0 ^ 2)
          (MvPolynomial.X 1) f,
        evalRatDiffPoly_mul_eventuallyEq (MvPolynomial.X 0) (MvPolynomial.X 0) f]
        with z ha hm
      dsimp only [P]
      rw [ha, show (MvPolynomial.X 0 : MvPolynomial ℕ (RatFunc ℂ)) ^ 2 =
          MvPolynomial.X 0 * MvPolynomial.X 0 from sq _, hm, evalRatDiffPoly_X,
        evalRatDiffPoly_X, iteratedDeriv_zero, iteratedDeriv_one, sq]
    filter_upwards [hP_ev] with z hPz
    rw [zero_mul, zero_mul, add_zero, hPz]
    simp only [expRatSum_def, Fin.sum_univ_three, p, α, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, evalRatFunc_one, one_mul, eval_mul, eval_ofNat,
      eval_X, f, Complex.deriv_exp]
    have h6 : Complex.exp z ^ 6 = Complex.exp (6 * z) := by
      rw [← Complex.exp_nat_mul]; simp
    have h2 : Complex.exp z ^ 2 = Complex.exp (2 * z) := by
      rw [← Complex.exp_nat_mul]; simp
    rw [h6, h2]
    ring
  exact ⟨hP_deg, hp, hα_deg, hα_deriv_ne, hf_poles, hsat⟩

end Papers.arxiv_2103_14893
