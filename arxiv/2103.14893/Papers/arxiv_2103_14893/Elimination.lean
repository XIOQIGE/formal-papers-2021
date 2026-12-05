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
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Wronskian--Cramer Elimination for `arXiv:2103.14893`

Rational-coefficient Wronskian matrix `wronskianRatMatrix` and the adjugate/Cramer ODE reduction
for finite exponential-rational sums `∑ i, p_i(z) * exp(α_i(z))`.

## Main declarations

* `Papers.arxiv_2103_14893.wCoeff`: rational-function coefficient of `exp(α)` in
  `(p exp(α))^{(r)}`.
* `Papers.arxiv_2103_14893.wronskianRatMatrix`: `k × k` rational Wronskian coefficient matrix.
* `Papers.arxiv_2103_14893.exists_cramer_ode_of_wronskian_ne_zero`: eliminates all `k`
  exponential terms into a homogeneous linear ODE of order `k` with nonvanishing top coefficient.

## Source correspondence

* `main.tex` (`arXiv:2103.14893`):
  - Eq. `(4.2)`–`(4.21)` (`IB.2`): `wCoeff`, `wronskianRatMatrix`,
    `exists_cramer_ode_of_wronskian_ne_zero`.
-/

public noncomputable section

open Filter Matrix MeromorphicOn Polynomial ValueDistribution

namespace Papers.arxiv_2103_14893

private lemma codiscrete_deriv_eq {f g : ℂ → ℂ} (h : f =ᶠ[codiscrete ℂ] g) :
    deriv f =ᶠ[codiscrete ℂ] deriv g :=
  mem_codiscrete_iff_forall_mem_nhdsNE.mpr fun z ↦
    Filter.EventuallyEq.nhdsNE_deriv (mem_codiscrete_iff_forall_mem_nhdsNE.mp h z)

private lemma codiscrete_iteratedDeriv_eq (m : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[codiscrete ℂ] g) :
    iteratedDeriv m f =ᶠ[codiscrete ℂ] iteratedDeriv m g := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact codiscrete_deriv_eq ih

/-- Rational coefficient `wCoeff r p α` such that `(p(z) * exp(α(z)))^{(r)} = wCoeff r p α(z) *
exp(α(z))` codiscretely on `ℂ`. -/
def wCoeff : ℕ → RatFunc ℂ → ℂ[X] → RatFunc ℂ
  | 0, p, _ => p
  | r + 1, p, α =>
      ratFuncDeriv (wCoeff r p α) + wCoeff r p α * algebraMap ℂ[X] (RatFunc ℂ) α.derivative

/-- Base case `r = 0` for `wCoeff`. -/
@[simp]
theorem wCoeff_zero (p : RatFunc ℂ) (α : ℂ[X]) : wCoeff 0 p α = p := by rfl

/-- Recursive step for `wCoeff`. -/
@[simp]
theorem wCoeff_succ (r : ℕ) (p : RatFunc ℂ) (α : ℂ[X]) :
    wCoeff (r + 1) p α =
      ratFuncDeriv (wCoeff r p α) + wCoeff r p α * algebraMap ℂ[X] (RatFunc ℂ) α.derivative := by
  rfl

/-- Codiscrete derivative identity for `evalRatFunc p * exp ∘ α`. -/
theorem iteratedDeriv_evalRatFunc_mul_cexp_poly_eventuallyEq (r : ℕ) (p : RatFunc ℂ)
    (α : ℂ[X]) :
    iteratedDeriv r (fun z ↦ evalRatFunc p z * Complex.exp (α.eval z)) =ᶠ[codiscrete ℂ]
      fun z ↦ evalRatFunc (wCoeff r p α) z * Complex.exp (α.eval z) := by
  induction r with
  | zero => filter_upwards with z; simp
  | succ r ih =>
    rw [iteratedDeriv_succ, wCoeff_succ]
    set w := wCoeff r p α
    filter_upwards [codiscrete_deriv_eq ih, evalRatFunc_ratFuncDeriv_eventuallyEq w,
      evalRatFunc_add_eventuallyEq (ratFuncDeriv w)
        (w * algebraMap ℂ[X] (RatFunc ℂ) α.derivative),
      evalRatFunc_mul_eventuallyEq w (algebraMap ℂ[X] (RatFunc ℂ) α.derivative),
      (meromorphic_evalRatFunc w).meromorphicOn.analyticAt_mem_codiscreteWithin]
      with z hdz hdr hadd hmul hanw
    have hexp : HasDerivAt (fun x ↦ Complex.exp (α.eval x))
        (Complex.exp (α.eval z) * α.derivative.eval z) z :=
      (Complex.hasDerivAt_exp (α.eval z)).comp z (α.hasDerivAt z)
    have hprod : HasDerivAt (fun x ↦ evalRatFunc w x * Complex.exp (α.eval x))
        (deriv (evalRatFunc w) z * Complex.exp (α.eval z) +
          evalRatFunc w z * (Complex.exp (α.eval z) * α.derivative.eval z)) z :=
      hanw.differentiableAt.hasDerivAt.mul hexp
    rw [hdz, hprod.deriv, hdr, hadd, hmul, evalRatFunc_algebraMap]
    ring

/-- The `k × k` rational Wronskian matrix with `(r, i)` entry `wCoeff r.val (p i) (α i)`. -/
def wronskianRatMatrix {k : ℕ} (p : Fin k → RatFunc ℂ) (α : Fin k → ℂ[X]) :
    Matrix (Fin k) (Fin k) (RatFunc ℂ) :=
  Matrix.of fun r i ↦ wCoeff r.val (p i) (α i)

/-- Entry formula for `wronskianRatMatrix`. -/
@[simp]
theorem wronskianRatMatrix_apply {k : ℕ} (p : Fin k → RatFunc ℂ) (α : Fin k → ℂ[X])
    (r i : Fin k) :
    wronskianRatMatrix p α r i = wCoeff r.val (p i) (α i) := by
  rfl

private lemma evalRatFunc_finset_sum {ι : Type*} (s : Finset ι) (g : ι → RatFunc ℂ) :
    evalRatFunc (∑ i ∈ s, g i) =ᶠ[codiscrete ℂ] fun z ↦ ∑ i ∈ s, evalRatFunc (g i) z := by
  classical
  induction s using Finset.induction with
  | empty => filter_upwards with z; simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [evalRatFunc_add_eventuallyEq (g a) (∑ i ∈ t, g i), ih] with z h1 h2
    rw [h1, h2, Finset.sum_insert ha]

private lemma exists_elim_rat_ode_aux {m : ℕ} (p : Fin (m + 1) → RatFunc ℂ)
    (α : Fin (m + 1) → ℂ[X]) {h : ℂ → ℂ} (hh : Meromorphic h)
    (heq : h =ᶠ[codiscrete ℂ] expRatSum p α)
    (hdet : (wronskianRatMatrix p α).det ≠ 0)
    (hsub : (Matrix.of fun r j : Fin m ↦
      wronskianRatMatrix p α r.castSucc j.succ).det ≠ 0) :
    ∃ B : Fin (m + 2) → RatFunc ℂ,
      B (Fin.last (m + 1)) ≠ 0 ∧
      (fun z ↦ ∑ j : Fin (m + 2), evalRatFunc (B j) z * iteratedDeriv j.val h z)
        =ᶠ[codiscrete ℂ] 0 := by
  set W := wronskianRatMatrix p α
  set M_row : Fin (m + 1) → RatFunc ℂ := fun r ↦ W.adjugate 0 r
  set D₀ : RatFunc ℂ := W.det
  have hM_last : M_row (Fin.last m) ≠ 0 := by
    simp only [M_row, Matrix.adjugate_fin_succ_eq_det_submatrix]
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
    have heq_sub : W.submatrix (Fin.last m).succAbove (0 : Fin (m + 1)).succAbove =
        Matrix.of fun r j : Fin m ↦ W r.castSucc j.succ := by
      ext r j
      simp [Fin.succAbove_last]
    rw [heq_sub]
    exact hsub
  have hD₁_eq : (fun z ↦ ∑ r : Fin (m + 1), evalRatFunc (M_row r) z * iteratedDeriv r.val h z)
      =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc D₀ z * Complex.exp ((α 0).eval z) := by
    have hr_eq : ∀ r : Fin (m + 1), iteratedDeriv r.val h =ᶠ[codiscrete ℂ]
        fun z ↦ ∑ i : Fin (m + 1), evalRatFunc (W r i) z * Complex.exp ((α i).eval z) := by
      intro r
      have hev_term : ∀ i : Fin (m + 1),
          iteratedDeriv r.val (fun w ↦ evalRatFunc (p i) w * Complex.exp ((α i).eval w))
            =ᶠ[codiscrete ℂ]
              fun z ↦ evalRatFunc (W r i) z * Complex.exp ((α i).eval z) := fun i ↦ by
        simpa [W] using iteratedDeriv_evalRatFunc_mul_cexp_poly_eventuallyEq r.val (p i) (α i)
      have hev_sum : iteratedDeriv r.val (expRatSum p α) =ᶠ[codiscrete ℂ]
          fun z ↦ ∑ i : Fin (m + 1),
            iteratedDeriv r.val (fun w ↦ evalRatFunc (p i) w * Complex.exp ((α i).eval w)) z := by
        induction r.val with
        | zero => filter_upwards with z; simp [expRatSum_def]
        | succ t iht =>
          have heq_d := codiscrete_deriv_eq iht
          have hmer_i : ∀ i : Fin (m + 1),
              Meromorphic (iteratedDeriv t
                (fun w ↦ evalRatFunc (p i) w * Complex.exp ((α i).eval w))) := fun i ↦
            meromorphic_iteratedDeriv ((meromorphic_evalRatFunc (p i)).mul
              (fun z ↦ ((Complex.differentiable_exp.comp (α i).differentiable).analyticAt
                z).meromorphicAt)) t
          filter_upwards [heq_d,
            (eventually_all_finset (Finset.univ : Finset (Fin (m + 1)))).mpr fun i _ ↦
              (hmer_i i).meromorphicOn.analyticAt_mem_codiscreteWithin] with z hdz hanz
          rw [iteratedDeriv_succ, hdz, deriv_fun_sum fun i hi ↦ (hanz i hi).differentiableAt]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [iteratedDeriv_succ]
      filter_upwards [codiscrete_iteratedDeriv_eq r.val heq, hev_sum,
        (eventually_all_finset (Finset.univ : Finset (Fin (m + 1)))).mpr fun i _ ↦ hev_term i]
        with z hhz hsz htz
      rw [hhz, hsz]
      exact Finset.sum_congr rfl fun i _ ↦ htz i (Finset.mem_univ i)
    have hadj : ∀ i : Fin (m + 1),
        (∑ r : Fin (m + 1), M_row r * W r i) = if i = 0 then D₀ else 0 := fun i ↦ by
      have h := congrFun (congrFun (Matrix.adjugate_mul W) 0) i
      simpa [M_row, D₀, Matrix.mul_apply, Matrix.one_apply, eq_comm] using h
    have hprod_eval : ∀ᶠ z in codiscrete ℂ, ∀ r i : Fin (m + 1),
        evalRatFunc (M_row r) z * evalRatFunc (W r i) z =
          evalRatFunc (M_row r * W r i) z := by
      refine ((eventually_all_finset (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1)))).mpr
        fun p _ ↦ (evalRatFunc_mul_eventuallyEq (M_row p.1) (W p.1 p.2)).symm).mono ?_
      intro z hz r i
      exact hz (r, i) (Finset.mem_univ _)
    have hcol_sum : ∀ i : Fin (m + 1),
        evalRatFunc (∑ r : Fin (m + 1), M_row r * W r i) =ᶠ[codiscrete ℂ]
          fun z ↦ ∑ r : Fin (m + 1), evalRatFunc (M_row r * W r i) z := fun i ↦
      evalRatFunc_finset_sum Finset.univ (fun r ↦ M_row r * W r i)
    filter_upwards [(eventually_all_finset (Finset.univ : Finset (Fin (m + 1)))).mpr fun r _ ↦
        hr_eq r, hprod_eval,
      (eventually_all_finset (Finset.univ : Finset (Fin (m + 1)))).mpr fun i _ ↦ hcol_sum i]
      with z hrz hmrz hcsz
    calc ∑ r : Fin (m + 1), evalRatFunc (M_row r) z * iteratedDeriv r.val h z
        = ∑ r : Fin (m + 1), ∑ i : Fin (m + 1),
            (evalRatFunc (M_row r) z * evalRatFunc (W r i) z) * Complex.exp ((α i).eval z) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hrz r (Finset.mem_univ r), Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin (m + 1), (∑ r : Fin (m + 1), evalRatFunc (M_row r * W r i) z) *
            Complex.exp ((α i).eval z) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hmrz r i]
      _ = ∑ i : Fin (m + 1), evalRatFunc (∑ r : Fin (m + 1), M_row r * W r i) z *
            Complex.exp ((α i).eval z) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hcsz i (Finset.mem_univ i)]
      _ = evalRatFunc D₀ z * Complex.exp ((α 0).eval z) := by
          rw [Finset.sum_eq_single 0]
          · simp [hadj 0]
          · intro i _ hi
            simp [hadj i, hi]
          · intro h0; exact absurd (Finset.mem_univ 0) h0
  set D₀' : RatFunc ℂ :=
    ratFuncDeriv D₀ + D₀ * algebraMap ℂ[X] (RatFunc ℂ) (α 0).derivative
  have hD₁_deriv_eq :
      deriv (fun z ↦ ∑ r : Fin (m + 1), evalRatFunc (M_row r) z * iteratedDeriv r.val h z)
        =ᶠ[codiscrete ℂ] fun z ↦ evalRatFunc D₀' z * Complex.exp ((α 0).eval z) :=
    (codiscrete_deriv_eq hD₁_eq).trans
      (by simpa [D₀', wCoeff_succ, wCoeff_zero] using
        iteratedDeriv_evalRatFunc_mul_cexp_poly_eventuallyEq 1 D₀ (α 0))
  have hD₁_elim :
      (fun z ↦ evalRatFunc D₀ z * deriv (fun w ↦
          ∑ r : Fin (m + 1), evalRatFunc (M_row r) w * iteratedDeriv r.val h w) z -
        evalRatFunc D₀' z *
          (∑ r : Fin (m + 1), evalRatFunc (M_row r) z * iteratedDeriv r.val h z))
        =ᶠ[codiscrete ℂ] 0 := by
    filter_upwards [hD₁_eq, hD₁_deriv_eq] with z hz1 hz2
    simp only [Pi.zero_apply]
    rw [hz1, hz2]
    ring
  have hD₁_expand :
      deriv (fun w ↦ ∑ r : Fin (m + 1), evalRatFunc (M_row r) w * iteratedDeriv r.val h w)
        =ᶠ[codiscrete ℂ] fun z ↦ ∑ r : Fin (m + 1),
          (evalRatFunc (ratFuncDeriv (M_row r)) z * iteratedDeriv r.val h z +
            evalRatFunc (M_row r) z * iteratedDeriv (r.val + 1) h z) := by
    have hterm_d : ∀ r : Fin (m + 1),
        deriv (fun w ↦ evalRatFunc (M_row r) w * iteratedDeriv r.val h w) =ᶠ[codiscrete ℂ]
          fun z ↦ evalRatFunc (ratFuncDeriv (M_row r)) z * iteratedDeriv r.val h z +
            evalRatFunc (M_row r) z * iteratedDeriv (r.val + 1) h z := fun r ↦ by
      filter_upwards [evalRatFunc_ratFuncDeriv_eventuallyEq (M_row r),
        (meromorphic_evalRatFunc (M_row r)).meromorphicOn.analyticAt_mem_codiscreteWithin,
        (meromorphic_iteratedDeriv hh r.val).meromorphicOn.analyticAt_mem_codiscreteWithin]
        with z hdr hanM hanh
      rw [deriv_fun_mul hanM.differentiableAt hanh.differentiableAt, hdr, iteratedDeriv_succ]
    filter_upwards [(eventually_all_finset (Finset.univ : Finset (Fin (m + 1)))).mpr fun r _ ↦
        (Meromorphic.meromorphicOn fun w ↦ (meromorphic_evalRatFunc (M_row r) w).fun_mul
          (meromorphic_iteratedDeriv hh r.val w)).analyticAt_mem_codiscreteWithin,
      (eventually_all_finset (Finset.univ : Finset (Fin (m + 1)))).mpr fun r _ ↦ hterm_d r]
      with z hanz htdz
    rw [deriv_fun_sum fun r _ ↦ (hanz r (Finset.mem_univ r)).differentiableAt]
    exact Finset.sum_congr rfl fun r _ ↦ htdz r (Finset.mem_univ r)
  let M_pad (t : ℕ) : RatFunc ℂ := if h : t < m + 1 then M_row ⟨t, h⟩ else 0
  let M_prev (t : ℕ) : RatFunc ℂ := match t with
    | 0 => 0
    | t' + 1 => M_pad t'
  let B : Fin (m + 2) → RatFunc ℂ := fun j ↦
    D₀ * (ratFuncDeriv (M_pad j.val) + M_prev j.val) - D₀' * M_pad j.val
  refine ⟨B, ?_, ?_⟩
  · have hpad_last : M_pad (m + 1) = 0 := by simp [M_pad]
    have hprev_last : M_prev (m + 1) = M_row (Fin.last m) := by
      simp [M_prev, M_pad, Fin.last]
    have hB_last : B (Fin.last (m + 1)) = D₀ * M_row (Fin.last m) := by
      simp [B, Fin.last, hpad_last, hprev_last]
    rw [hB_last]
    exact mul_ne_zero hdet hM_last
  · have hB_eval : ∀ j : Fin (m + 2), evalRatFunc (B j) =ᶠ[codiscrete ℂ]
        fun z ↦ evalRatFunc D₀ z *
          (evalRatFunc (ratFuncDeriv (M_pad j.val)) z + evalRatFunc (M_prev j.val) z) -
          evalRatFunc D₀' z * evalRatFunc (M_pad j.val) z := fun j ↦ by
      filter_upwards [evalRatFunc_sub_eventuallyEq
          (D₀ * (ratFuncDeriv (M_pad j.val) + M_prev j.val)) (D₀' * M_pad j.val),
        evalRatFunc_mul_eventuallyEq D₀ (ratFuncDeriv (M_pad j.val) + M_prev j.val),
        evalRatFunc_add_eventuallyEq (ratFuncDeriv (M_pad j.val)) (M_prev j.val),
        evalRatFunc_mul_eventuallyEq D₀' (M_pad j.val)] with z hs hm1 ha hm2
      rw [hs, hm1, ha, hm2]
    filter_upwards [hD₁_elim, hD₁_expand,
      (eventually_all_finset (Finset.univ : Finset (Fin (m + 2)))).mpr fun j _ ↦ hB_eval j]
      with z helim hexp hBz
    simp only [Pi.zero_apply] at helim ⊢
    have hsum_j : ∑ j : Fin (m + 2), evalRatFunc (B j) z * iteratedDeriv j.val h z =
        evalRatFunc D₀ z * (∑ r : Fin (m + 1),
          (evalRatFunc (ratFuncDeriv (M_row r)) z * iteratedDeriv r.val h z +
            evalRatFunc (M_row r) z * iteratedDeriv (r.val + 1) h z)) -
        evalRatFunc D₀' z *
          (∑ r : Fin (m + 1), evalRatFunc (M_row r) z * iteratedDeriv r.val h z) := by
      have h1 : ∀ j : Fin (m + 2), evalRatFunc (B j) z * iteratedDeriv j.val h z =
          evalRatFunc D₀ z * (evalRatFunc (ratFuncDeriv (M_pad j.val)) z * iteratedDeriv j.val h z)
            + evalRatFunc D₀ z * (evalRatFunc (M_prev j.val) z * iteratedDeriv j.val h z) -
            evalRatFunc D₀' z * (evalRatFunc (M_pad j.val) z * iteratedDeriv j.val h z) :=
        fun j ↦ by rw [hBz j (Finset.mem_univ j)]; ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hpad_sum : ∀ (g : RatFunc ℂ → RatFunc ℂ) (_ : g 0 = 0),
          ∑ j : Fin (m + 2), evalRatFunc (g (M_pad j.val)) z * iteratedDeriv j.val h z =
            ∑ r : Fin (m + 1), evalRatFunc (g (M_row r)) z * iteratedDeriv r.val h z := by
        intro g hg0
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, M_pad, Fin.is_lt, dite_true,
          lt_self_iff_false, dite_false, hg0, evalRatFunc_zero, zero_mul, add_zero]
      have hprev_sum :
          ∑ j : Fin (m + 2), evalRatFunc (M_prev j.val) z * iteratedDeriv j.val h z =
            ∑ r : Fin (m + 1), evalRatFunc (M_row r) z * iteratedDeriv (r.val + 1) h z := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, M_prev, evalRatFunc_zero, zero_mul, zero_add, Fin.val_succ,
          M_pad, Fin.is_lt, dite_true]
      have hpad_id : ∑ j : Fin (m + 2), evalRatFunc (M_pad j.val) z * iteratedDeriv j.val h z =
          ∑ r : Fin (m + 1), evalRatFunc (M_row r) z * iteratedDeriv r.val h z :=
        hpad_sum id rfl
      have hpad_deriv :
          ∑ j : Fin (m + 2),
              evalRatFunc (ratFuncDeriv (M_pad j.val)) z * iteratedDeriv j.val h z =
            ∑ r : Fin (m + 1),
              evalRatFunc (ratFuncDeriv (M_row r)) z * iteratedDeriv r.val h z :=
        hpad_sum ratFuncDeriv ratFuncDeriv_zero
      rw [hpad_id, hpad_deriv, hprev_sum]
      ring
    rw [hsum_j, ← hexp]
    exact helim

/-- If the rational Wronskian matrix `wronskianRatMatrix p α` and its `(k - 1) × (k - 1)`
minor `W[0..k-2, 1..k-1]` are nonzero, then any meromorphic solution of `h =ᶠ expRatSum p α`
satisfies a homogeneous order-`k` rational-coefficient linear ODE with nonvanishing leading
coefficient `B (Fin.last k) ≠ 0`. -/
theorem exists_cramer_ode_of_wronskian_ne_zero {k : ℕ} (hk : 1 ≤ k) (p : Fin k → RatFunc ℂ)
    (α : Fin k → ℂ[X]) {h : ℂ → ℂ} (hh : Meromorphic h)
    (heq : h =ᶠ[codiscrete ℂ] expRatSum p α)
    (hdet : (wronskianRatMatrix p α).det ≠ 0)
    (hsub : ∀ (m : ℕ) (hm : k = m + 1),
      (Matrix.of fun r j : Fin m ↦
        wronskianRatMatrix p α ⟨r.val, by omega⟩ ⟨j.val + 1, by omega⟩).det ≠ 0) :
    ∃ B : Fin (k + 1) → RatFunc ℂ,
      B (Fin.last k) ≠ 0 ∧
      (fun z ↦ ∑ m : Fin (k + 1), evalRatFunc (B m) z * iteratedDeriv m.val h z)
        =ᶠ[codiscrete ℂ] 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact exists_elim_rat_ode_aux p α hh heq hdet (hsub m rfl)

end Papers.arxiv_2103_14893
