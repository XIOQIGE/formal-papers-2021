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

public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import Papers.arxiv_2107_10759.QuasiHomogeneousFirstOrder

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Homogeneous Polynomial First-Order ODE Systems

Formalization of Example 2 of Section 2 of Andrei D. Polyanin and Alexei I. Zhurov,
*Exact solutions to homogeneous and quasi-homogeneous systems of nonlinear ODEs*
(`arXiv:2107.10759v1`), indexing $N = n + 1$ unknowns via `Fin (n + 1)`.

## Main declarations

* `Papers.arxiv_2107_10759.homogFirstOrderDivRHS`,
  `Papers.arxiv_2107_10759.homogFirstOrderDivNatRHS`: right-hand sides for the factored
  homogeneous form $x'_i = x_0^{m+1} G_i(x_1/x_0, \dots, x_n/x_0)$.
* `Papers.arxiv_2107_10759.IsHomogFirstOrderDivAt`,
  `Papers.arxiv_2107_10759.IsHomogFirstOrderDivNatAt`,
  `Papers.arxiv_2107_10759.IsPolyHomogFirstOrderAt`: solution predicates for factored and
  multivariate polynomial homogeneous systems.
* `Papers.arxiv_2107_10759.homogFirstOrder_iff_div`,
  `Papers.arxiv_2107_10759.homogFirstOrderInt_iff_divNat`: equivalence between the
  $x_i^{m+1} F_i$ and $x_0^{m+1} G_i$ representations.
* `Papers.arxiv_2107_10759.exists_polyHomog_lift`,
  `Papers.arxiv_2107_10759.homogFirstOrderDivNatRHS_mvPolynomial_eq`: homogenization via
  `TauCeti.dehomogenize` lifting degree-`≤ M` multivariate polynomials $g_i$ in $n$ ratio
  variables to degree-`M` homogeneous polynomials $P_i$ in $n + 1$ state variables.
* `Papers.arxiv_2107_10759.polyHomogFirstOrder_power_sol_iff`,
  `Papers.arxiv_2107_10759.polyHomogFirstOrder_power_sol_sum_iff`: exact solution
  $x_i(t) = a_i (1 + C t)^{1/(1-M)}$ ($M \ne 1$) iff the repaired algebraic constraints
  $C a_i = (1 - M) \sum_{\mu_0 + \dots + \mu_n = M} c_{i\mu} a_0^{\mu_0} \cdots a_n^{\mu_n}$ hold.

## Source correspondence

* `homogeneous-systems-arxiv.tex`, Example 2, Eq. (5) (L183–L190):
  `homogFirstOrderDivRHS`, `homogFirstOrderDivNatRHS`, `homogFirstOrder_iff_div`,
  `homogFirstOrderInt_iff_divNat`.
* `homogeneous-systems-arxiv.tex`, Example 2, polynomial homogenization (L191–L208):
  `exists_polyHomog_lift`, `homogFirstOrderDivNatRHS_mvPolynomial_eq`,
  `coeff_dehomogenize_homog_eq`, `degree_homog_support_eq`.
* `homogeneous-systems-arxiv.tex`, Example 2, exact solution and algebraic constraints
  (L208–L219): `polyHomogFirstOrder_power_sol_iff`, `polyHomogFirstOrder_power_sol_sum_iff`,
  `homogFirstOrderDivNat_poly_power_sol_iff` (see `README.md#formalization-notes` for the
  exponent typo $a_1^{m_1} \cdots a_N^{m_N}$ vs. $a_1^{\mu_1} \cdots a_N^{\mu_N}$).
-/

public section

namespace Papers.arxiv_2107_10759

open Real MvPolynomial

/-! ### Private Calculus Helper -/

private lemma hasDerivAt_one_add_mul_rpow_poly {C p t : ℝ} (ht : 0 < 1 + C * t) :
    HasDerivAt (fun s : ℝ ↦ (1 + C * s) ^ p) (C * p * (1 + C * t) ^ (p - 1)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + C * s) C t := by
    simpa using (hasDerivAt_id' t).const_mul C |>.const_add 1
  exact hlin.rpow_const (Or.inl ht.ne')

/-! ### System (5): Factored Homogeneous Representation -/

/-- Factored right-hand side `x_0 ^ (m + 1) * G_i(x_1/x_0, ..., x_n/x_0)` with real exponent
`m : ℝ`. -/
@[expose] noncomputable def homogFirstOrderDivRHS {n : ℕ} (m : ℝ)
    (G : Fin (n + 1) → (Fin n → ℝ) → ℝ) (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  v 0 ^ (m + 1) * G i (fun j : Fin n ↦ v j.succ / v 0)

/-- Function-level defining formula for `homogFirstOrderDivRHS`. -/
theorem homogFirstOrderDivRHS_def {n : ℕ} (m : ℝ)
    (G : Fin (n + 1) → (Fin n → ℝ) → ℝ) (v : Fin (n + 1) → ℝ) :
    homogFirstOrderDivRHS m G v =
      fun i ↦ v 0 ^ (m + 1) * G i (fun j : Fin n ↦ v j.succ / v 0) :=
  rfl

/-- Pointwise evaluation formula for `homogFirstOrderDivRHS`. -/
@[simp, grind =]
theorem homogFirstOrderDivRHS_apply {n : ℕ} (m : ℝ)
    (G : Fin (n + 1) → (Fin n → ℝ) → ℝ) (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    homogFirstOrderDivRHS m G v i =
      v 0 ^ (m + 1) * G i (fun j : Fin n ↦ v j.succ / v 0) :=
  rfl

/-- Factored right-hand side `x_0 ^ M * G_i(x_1/x_0, ..., x_n/x_0)` with natural-number degree
`M : ℕ` (corresponding to `M = m + 1`). -/
@[expose] noncomputable def homogFirstOrderDivNatRHS {n : ℕ} (M : ℕ)
    (G : Fin (n + 1) → (Fin n → ℝ) → ℝ) (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  v 0 ^ M * G i (fun j : Fin n ↦ v j.succ / v 0)

/-- Function-level defining formula for `homogFirstOrderDivNatRHS`. -/
theorem homogFirstOrderDivNatRHS_def {n : ℕ} (M : ℕ)
    (G : Fin (n + 1) → (Fin n → ℝ) → ℝ) (v : Fin (n + 1) → ℝ) :
    homogFirstOrderDivNatRHS M G v =
      fun i ↦ v 0 ^ M * G i (fun j : Fin n ↦ v j.succ / v 0) :=
  rfl

/-- Pointwise evaluation formula for `homogFirstOrderDivNatRHS`. -/
@[simp, grind =]
theorem homogFirstOrderDivNatRHS_apply {n : ℕ} (M : ℕ)
    (G : Fin (n + 1) → (Fin n → ℝ) → ℝ) (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    homogFirstOrderDivNatRHS M G v i =
      v 0 ^ M * G i (fun j : Fin n ↦ v j.succ / v 0) :=
  rfl

/-- Pointwise solution predicate at time `t` for the factored homogeneous ODE system with real
exponent `m`. -/
def IsHomogFirstOrderDivAt {n : ℕ} (m : ℝ)
    (G : Fin (n + 1) → (Fin n → ℝ) → ℝ) (x : Fin (n + 1) → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ i : Fin (n + 1), HasDerivAt (x i) (homogFirstOrderDivRHS m G (fun k ↦ x k t) i) t

/-- Unfolding equivalence for `IsHomogFirstOrderDivAt`. -/
@[simp]
theorem isHomogFirstOrderDivAt_iff {n : ℕ} (m : ℝ)
    (G : Fin (n + 1) → (Fin n → ℝ) → ℝ) (x : Fin (n + 1) → ℝ → ℝ) (t : ℝ) :
    IsHomogFirstOrderDivAt m G x t ↔
      ∀ i : Fin (n + 1), HasDerivAt (x i) (homogFirstOrderDivRHS m G (fun k ↦ x k t) i) t :=
  Iff.rfl

/-- Pointwise solution predicate at time `t` for the factored homogeneous ODE system with natural
degree `M`. -/
def IsHomogFirstOrderDivNatAt {n : ℕ} (M : ℕ)
    (G : Fin (n + 1) → (Fin n → ℝ) → ℝ) (x : Fin (n + 1) → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ i : Fin (n + 1), HasDerivAt (x i) (homogFirstOrderDivNatRHS M G (fun k ↦ x k t) i) t

/-- Unfolding equivalence for `IsHomogFirstOrderDivNatAt`. -/
@[simp]
theorem isHomogFirstOrderDivNatAt_iff {n : ℕ} (M : ℕ)
    (G : Fin (n + 1) → (Fin n → ℝ) → ℝ) (x : Fin (n + 1) → ℝ → ℝ) (t : ℝ) :
    IsHomogFirstOrderDivNatAt M G x t ↔
      ∀ i : Fin (n + 1), HasDerivAt (x i) (homogFirstOrderDivNatRHS M G (fun k ↦ x k t) i) t :=
  Iff.rfl

/-- Pointwise solution predicate at time `t` for a multivariate polynomial ODE system
`x'_i = P_i(x_0, ..., x_n)`. -/
def IsPolyHomogFirstOrderAt {n : ℕ}
    (P : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ) (x : Fin (n + 1) → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ i : Fin (n + 1), HasDerivAt (x i) ((P i).eval (fun l ↦ x l t)) t

/-- Unfolding equivalence for `IsPolyHomogFirstOrderAt`. -/
@[simp]
theorem isPolyHomogFirstOrderAt_iff {n : ℕ}
    (P : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ) (x : Fin (n + 1) → ℝ → ℝ) (t : ℝ) :
    IsPolyHomogFirstOrderAt P x t ↔
      ∀ i : Fin (n + 1), HasDerivAt (x i) ((P i).eval (fun l ↦ x l t)) t :=
  Iff.rfl

/-! ### Equivalence of Systems (4) and (5) -/

/-- Pointwise equivalence between `homogFirstOrderRHS m F v` and `homogFirstOrderDivRHS m G v`
where `G i u = (Fin.insertNth (α := fun _ ↦ ℝ) 0 1 u i) ^ (m + 1) * F i u`, assuming
`0 < v i` for all `i`. -/
theorem homogFirstOrderRHS_eq_divRHS {n : ℕ} (m : ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) {v : Fin (n + 1) → ℝ} (hv : ∀ i : Fin (n + 1), 0 < v i) :
    homogFirstOrderRHS m F v =
      homogFirstOrderDivRHS m
        (fun i u ↦ (Fin.insertNth (α := fun _ ↦ ℝ) 0 1 u i) ^ (m + 1) * F i u) v := by
  ext i
  simp only [homogFirstOrderRHS_apply, homogFirstOrderDivRHS_apply]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [Fin.insertNth_apply_same, one_rpow]
  · change v j.succ ^ (m + 1) * F j.succ (fun k ↦ v k.succ / v 0) =
      v 0 ^ (m + 1) * ((Fin.insertNth (α := fun _ ↦ ℝ) 0 1 (fun k ↦ v k.succ / v 0)
        (Fin.succAbove 0 j)) ^ (m + 1) * F j.succ (fun k ↦ v k.succ / v 0))
    rw [Fin.insertNth_apply_succAbove]
    have hv0 : 0 < v 0 := hv 0
    have hvj : 0 < v j.succ := hv j.succ
    have hdiv : 0 < v j.succ / v 0 := div_pos hvj hv0
    rw [← mul_assoc, ← mul_rpow hv0.le hdiv.le, mul_div_cancel₀ _ hv0.ne']

/-- Equivalence of solution predicates for `homogFirstOrderRHS` and `homogFirstOrderDivRHS` on
positive states `0 < x i t`. -/
theorem homogFirstOrder_iff_div {n : ℕ} (m : ℝ)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) {x : Fin (n + 1) → ℝ → ℝ} {t : ℝ}
    (hx : ∀ i : Fin (n + 1), 0 < x i t) :
    IsHomogFirstOrderAt m F x t ↔
      IsHomogFirstOrderDivAt m
        (fun i u ↦ (Fin.insertNth (α := fun _ ↦ ℝ) 0 1 u i) ^ (m + 1) * F i u) x t := by
  simp only [isHomogFirstOrderAt_iff, isHomogFirstOrderDivAt_iff]
  rw [homogFirstOrderRHS_eq_divRHS m F hx]

/-- Natural-degree equivalence between `homogFirstOrderIntRHS ((M : ℤ) - 1) F v` and
`homogFirstOrderDivNatRHS M G v` where
`G i u = (Fin.insertNth (α := fun _ ↦ ℝ) 0 1 u i) ^ M * F i u`, valid when `v 0 ≠ 0`. -/
theorem homogFirstOrderIntRHS_eq_divNatRHS {n : ℕ} (M : ℕ)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) {v : Fin (n + 1) → ℝ} (hv0 : v 0 ≠ 0) :
    homogFirstOrderIntRHS ((M : ℤ) - 1) F v =
      homogFirstOrderDivNatRHS M
        (fun i u ↦ (Fin.insertNth (α := fun _ ↦ ℝ) 0 1 u i) ^ M * F i u) v := by
  ext i
  simp only [homogFirstOrderIntRHS_apply, homogFirstOrderDivNatRHS_apply, sub_add_cancel,
    zpow_natCast]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [Fin.insertNth_apply_same]
  · change v j.succ ^ M * F j.succ (fun k ↦ v k.succ / v 0) =
      v 0 ^ M * ((Fin.insertNth (α := fun _ ↦ ℝ) 0 1 (fun k ↦ v k.succ / v 0)
        (Fin.succAbove 0 j)) ^ M * F j.succ (fun k ↦ v k.succ / v 0))
    rw [Fin.insertNth_apply_succAbove, ← mul_assoc, ← mul_pow, mul_div_cancel₀ _ hv0]

/-- Equivalence of solution predicates for integer-exponent homogeneous systems (exponent `M - 1`)
and factored degree-`M` systems when `x 0 t ≠ 0`. -/
theorem homogFirstOrderInt_iff_divNat {n : ℕ} (M : ℕ)
    (F : Fin (n + 1) → (Fin n → ℝ) → ℝ) {x : Fin (n + 1) → ℝ → ℝ} {t : ℝ} (hx0 : x 0 t ≠ 0) :
    IsHomogFirstOrderIntAt ((M : ℤ) - 1) F x t ↔
      IsHomogFirstOrderDivNatAt M
        (fun i u ↦ (Fin.insertNth (α := fun _ ↦ ℝ) 0 1 u i) ^ M * F i u) x t := by
  simp only [isHomogFirstOrderIntAt_iff, isHomogFirstOrderDivNatAt_iff]
  rw [homogFirstOrderIntRHS_eq_divNatRHS M F hx0]

/-! ### Polynomial Homogenization via `TauCeti.dehomogenize` -/

/-- Every family of multivariate polynomials `g_i` in `n` ratio variables of total degree `≤ M`
lifts to a family of degree-`M` homogeneous polynomials `P_i` in `n + 1` state variables whose
`0`-th dehomogenization recovers `g_i`. -/
theorem exists_polyHomog_lift {n M : ℕ}
    (g : Fin (n + 1) → MvPolynomial (Fin n) ℝ) (hg : ∀ i : Fin (n + 1), (g i).totalDegree ≤ M) :
    ∃ P : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ,
      (∀ i : Fin (n + 1), (P i).IsHomogeneous M) ∧
      (∀ i : Fin (n + 1), TauCeti.dehomogenize 0 (P i) = g i) := by
  choose P hPhom hPdehom using
    fun i : Fin (n + 1) ↦ TauCeti.exists_isHomogeneous_dehomogenize_eq (R := ℝ) 0 (hg i)
  exact ⟨P, hPhom, hPdehom⟩

/-- When `P_i` is homogeneous of degree `M` and `TauCeti.dehomogenize 0 (P_i) = g_i`, the factored
polynomial right-hand side `x_0 ^ M * g_i(x_1/x_0, ..., x_n/x_0)` equals `P_i(x_0, ..., x_n)` at
every point with `v 0 ≠ 0`. -/
theorem homogFirstOrderDivNatRHS_mvPolynomial_eq {n M : ℕ}
    {g : Fin (n + 1) → MvPolynomial (Fin n) ℝ}
    {P : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ}
    (hPhom : ∀ i : Fin (n + 1), (P i).IsHomogeneous M)
    (hPdehom : ∀ i : Fin (n + 1), TauCeti.dehomogenize 0 (P i) = g i)
    {v : Fin (n + 1) → ℝ} (hv0 : v 0 ≠ 0) (i : Fin (n + 1)) :
    homogFirstOrderDivNatRHS M (fun k u ↦ MvPolynomial.eval u (g k)) v i =
      MvPolynomial.eval v (P i) := by
  simp only [homogFirstOrderDivNatRHS_apply, ← hPdehom i]
  have hdehom := TauCeti.eval_dehomogenize_div 0 (hPhom i) v hv0
  have hsucc : (fun j : Fin n ↦ v (Fin.succAbove 0 j) / v 0) = fun j : Fin n ↦ v j.succ / v 0 :=
    rfl
  rw [← hsucc, hdehom, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero M hv0)]

/-- For every monomial `μ` in the support of a degree-`M` homogeneous polynomial `P`, the
exponent sum equals `M` and `μ 0 = M - ∑ j : Fin n, μ j.succ`. -/
theorem degree_homog_support_eq {n M : ℕ} {P : MvPolynomial (Fin (n + 1)) ℝ}
    (hP : P.IsHomogeneous M) {μ : Fin (n + 1) →₀ ℕ} (hμ : μ ∈ P.support) :
    ∑ l : Fin (n + 1), μ l = M ∧ μ 0 = M - ∑ j : Fin n, μ j.succ := by
  have hdeg : μ.degree = M := by
    rw [Finsupp.degree_eq_weight_one]
    exact hP (mem_support_iff.mp hμ)
  have hsum : ∑ l : Fin (n + 1), μ l = M := by
    rwa [← Finsupp.degree_eq_sum]
  have hsplit : μ 0 + ∑ j : Fin n, μ j.succ = M := by
    rwa [← Fin.sum_univ_succ]
  exact ⟨hsum, by omega⟩

/-- Coefficient matching between a degree-`M` homogeneous polynomial `P` and its affine
dehomogenization `TauCeti.dehomogenize 0 P`. -/
theorem coeff_dehomogenize_homog_eq {n M : ℕ} {P : MvPolynomial (Fin (n + 1)) ℝ}
    (hP : P.IsHomogeneous M) {μ : Fin (n + 1) →₀ ℕ} (hμ : μ ∈ P.support) :
    (TauCeti.dehomogenize 0 P).coeff (Finsupp.equivFunOnFinite.symm (μ ∘ Fin.succ)) =
      P.coeff μ := by
  have hdeg : μ.degree = M := by
    rw [Finsupp.degree_eq_weight_one]
    exact hP (mem_support_iff.mp hμ)
  simpa [Fin.succAbove_zero] using TauCeti.coeff_dehomogenize_of_isHomogeneous hP 0 hdeg

/-- Equivalence between `IsHomogFirstOrderDivNatAt` for polynomial `g` and
`IsPolyHomogFirstOrderAt` for its degree-`M` homogeneous lift `P` when `x 0 t ≠ 0`. -/
theorem homogFirstOrderDivNat_iff_polyHomog {n M : ℕ}
    {g : Fin (n + 1) → MvPolynomial (Fin n) ℝ}
    {P : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ}
    (hPhom : ∀ i : Fin (n + 1), (P i).IsHomogeneous M)
    (hPdehom : ∀ i : Fin (n + 1), TauCeti.dehomogenize 0 (P i) = g i)
    {x : Fin (n + 1) → ℝ → ℝ} {t : ℝ} (hx0 : x 0 t ≠ 0) :
    IsHomogFirstOrderDivNatAt M (fun i u ↦ MvPolynomial.eval u (g i)) x t ↔
      IsPolyHomogFirstOrderAt P x t := by
  simp only [isHomogFirstOrderDivNatAt_iff, isPolyHomogFirstOrderAt_iff]
  refine forall_congr' fun i ↦ ?_
  rw [homogFirstOrderDivNatRHS_mvPolynomial_eq hPhom hPdehom hx0 i]

/-! ### Exact Power-Law Solution of Polynomial Homogeneous Systems -/

/-- Exact power-law solution of a degree-`M` homogeneous polynomial first-order ODE system
(`M ≠ 1`): for any `a : Fin (n + 1) → ℝ`, `C : ℝ`, and `t` with `0 < 1 + C * t`, the ansatz
`x_i(t) = a_i * (1 + C * t) ^ (1 / (1 - (M : ℝ)))` satisfies `x'_i = P_i(x)` at `t` if and only
if `C * a_i = (1 - (M : ℝ)) * P_i(a)` for all `i`. -/
theorem polyHomogFirstOrder_power_sol_iff {n M : ℕ} (hM : M ≠ 1)
    {P : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ}
    (hP : ∀ i : Fin (n + 1), (P i).IsHomogeneous M)
    (a : Fin (n + 1) → ℝ) (C : ℝ) {t : ℝ} (ht : 0 < 1 + C * t) :
    IsPolyHomogFirstOrderAt P (fun i s ↦ a i * (1 + C * s) ^ (1 / (1 - (M : ℝ)))) t ↔
      ∀ i : Fin (n + 1), C * a i = (1 - (M : ℝ)) * (P i).eval a := by
  have h1M : (1 : ℝ) - (M : ℝ) ≠ 0 := by
    intro h
    have hM1 : (M : ℝ) = 1 := by linarith
    exact hM (by exact_mod_cast hM1)
  let σ : ℝ := 1 / (1 - (M : ℝ))
  let r : ℝ := (1 + C * t) ^ σ
  have hr_pos : 0 < r := rpow_pos_of_pos ht σ
  have hderiv : ∀ i : Fin (n + 1),
      HasDerivAt (fun s : ℝ ↦ a i * (1 + C * s) ^ σ)
        (a i * (C * σ * (1 + C * t) ^ (σ - 1))) t :=
    fun i ↦ (hasDerivAt_one_add_mul_rpow_poly ht).const_mul (a i)
  have hr_pow : r ^ M = (1 + C * t) ^ (σ - 1) := by
    dsimp only [r, σ]
    rw [← rpow_natCast ((1 + C * t) ^ (1 / (1 - (M : ℝ)))) M, ← rpow_mul ht.le]
    congr 1
    field_simp
    ring
  have heval : ∀ i : Fin (n + 1),
      (P i).eval (fun l ↦ a l * r) = (1 + C * t) ^ (σ - 1) * (P i).eval a := by
    intro i
    have hvec : (fun l : Fin (n + 1) ↦ a l * r) = r • a := by
      ext l; simp [smul_eq_mul, mul_comm]
    rw [hvec, (hP i).eval_smul, hr_pow]
  have hpow_ne : (1 + C * t) ^ (σ - 1) ≠ 0 := (rpow_pos_of_pos ht _).ne'
  constructor
  · intro hsol i
    have h1 := (hsol i).unique (hderiv i)
    rw [heval i] at h1
    have h2 : (1 + C * t) ^ (σ - 1) * (P i).eval a =
        (1 + C * t) ^ (σ - 1) * (C * σ * a i) := by
      linear_combination h1
    have h3 : (P i).eval a = C * σ * a i := mul_left_cancel₀ hpow_ne h2
    calc
      C * a i = (1 - (M : ℝ)) * (C * (1 / (1 - (M : ℝ))) * a i) := by field_simp
      _ = (1 - (M : ℝ)) * (P i).eval a := by rw [← h3]
  · intro halg i
    refine (hderiv i).congr_deriv ?_
    rw [heval i]
    have hPa : (P i).eval a = C * σ * a i := by
      have hi := halg i
      dsimp only [σ]
      calc
        (P i).eval a = ((1 - (M : ℝ)) * (P i).eval a) / (1 - (M : ℝ)) := by field_simp
        _ = (C * a i) / (1 - (M : ℝ)) := by rw [← hi]
        _ = C * (1 / (1 - (M : ℝ))) * a i := by ring
    rw [hPa]
    ring

/-- Explicit monomial-sum formulation of `polyHomogFirstOrder_power_sol_iff`, expressing the
repaired algebraic constraints directly as
`C * a_i = (1 - M) * ∑_{μ ∈ P_i.support} P_i.coeff μ * ∏_l a_l ^ (μ l)`. -/
theorem polyHomogFirstOrder_power_sol_sum_iff {n M : ℕ} (hM : M ≠ 1)
    {P : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ}
    (hP : ∀ i : Fin (n + 1), (P i).IsHomogeneous M)
    (a : Fin (n + 1) → ℝ) (C : ℝ) {t : ℝ} (ht : 0 < 1 + C * t) :
    IsPolyHomogFirstOrderAt P (fun i s ↦ a i * (1 + C * s) ^ (1 / (1 - (M : ℝ)))) t ↔
      ∀ i : Fin (n + 1),
        C * a i = (1 - (M : ℝ)) *
          ∑ μ ∈ (P i).support, (P i).coeff μ * ∏ l : Fin (n + 1), a l ^ μ l := by
  have hsum : ∀ i : Fin (n + 1),
      (P i).eval a = ∑ μ ∈ (P i).support, (P i).coeff μ * ∏ l : Fin (n + 1), a l ^ μ l := by
    intro i
    rw [MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    congr 1
    refine Finset.prod_subset (Finset.subset_univ μ.support) fun l _ hl ↦ ?_
    have h0 : μ l = 0 := Finsupp.notMem_support_iff.mp hl
    simp [h0]
  rw [polyHomogFirstOrder_power_sol_iff hM hP a C ht]
  simp only [hsum]

/-- Combined polynomial exact-solution theorem for the factored homogeneous system
`x'_i = x_0^M g_i(x_1/x_0, ...)` when `a 0 ≠ 0` and `g_i` lift to degree-`M` homogeneous
polynomials `P_i`. -/
theorem homogFirstOrderDivNat_poly_power_sol_iff {n M : ℕ} (hM : M ≠ 1)
    {g : Fin (n + 1) → MvPolynomial (Fin n) ℝ}
    {P : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ}
    (hPhom : ∀ i : Fin (n + 1), (P i).IsHomogeneous M)
    (hPdehom : ∀ i : Fin (n + 1), TauCeti.dehomogenize 0 (P i) = g i)
    {a : Fin (n + 1) → ℝ} (ha0 : a 0 ≠ 0) (C : ℝ) {t : ℝ} (ht : 0 < 1 + C * t) :
    IsHomogFirstOrderDivNatAt M (fun i u ↦ MvPolynomial.eval u (g i))
        (fun i s ↦ a i * (1 + C * s) ^ (1 / (1 - (M : ℝ)))) t ↔
      ∀ i : Fin (n + 1),
        C * a i = (1 - (M : ℝ)) *
          ∑ μ ∈ (P i).support, (P i).coeff μ * ∏ l : Fin (n + 1), a l ^ μ l := by
  have hx0 : a 0 * (1 + C * t) ^ (1 / (1 - (M : ℝ))) ≠ 0 :=
    mul_ne_zero ha0 (rpow_pos_of_pos ht _).ne'
  rw [homogFirstOrderDivNat_iff_polyHomog hPhom hPdehom hx0,
    polyHomogFirstOrder_power_sol_sum_iff hM hPhom a C ht]

end Papers.arxiv_2107_10759
