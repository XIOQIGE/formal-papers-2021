module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erkan Taşdemir, Melih Göcen, and Yüksel Soykan, "Global Dynamical Behaviours and Periodicity of a
Certain Quadratic-Rational Difference Equation with Delay", arXiv:2112.09983,
https://arxiv.org/abs/2112.09983. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Dynamics.DifferenceEquation.PoincarePerron
public import Papers.arxiv_2112_09983.Stability

/-!
# Rate of Convergence (`arXiv:2112.09983`)

Asymptotic rate-of-convergence analysis around the unique positive equilibrium
$\bar{y} = \frac{1 + \sqrt{1 + 4p}}{2}$ of $y_{n+1} = 1 + p \frac{y_{n-m}}{y_n^2}$ ($p > 0$,
$m \ge 1$) and its unscaled form $x_{n+1} = A + B \frac{x_{n-m}}{x_n^2}$ ($A, B > 0$):

1. **Asymptotically autonomous error recurrence**: for $e_n = y_n - \bar{y}$, the exact identity
   $e_{n+1} + \frac{p(y_n + \bar{y})}{\bar{y} y_n^2} e_n - \frac{p}{y_n^2} e_{n-m} = 0$
   (`isLinearLagSolution_reducedRatErrSeq`), coefficient convergence when $y_n \to \bar{y}$
   (`tendsto_reducedRatErrCoeff`), and equality of `limitCharpoly` with Eq. (22)
   $\lambda^{m+1} + \frac{2p}{\bar{y}^2}\lambda^m - \frac{p}{\bar{y}^2}$
   (`limitCharpoly_reducedRatErrLimitCoeff_eq`).
2. **Theorem 13 — Root-test and ratio convergence rates**:
   - Pituk's root-test rate $\limsup_{n \to \infty} |y_n - \bar{y}|^{1/n} = |\lambda|$ for a root
     $\lambda \in \mathbb{C}$ of Eq. (22) whenever $y \not\equiv \bar{y}$ and $y_n \to \bar{y}$
     (`IsReducedRatDelaySol.pituk_limsup_abs_err_rpow_of_tendsto`), unconditionally for
     $0 < p \le 1/2$ (`IsReducedRatDelaySol.pituk_limsup_abs_err_rpow_of_le_half`, and for
     $IsQuadRatDelaySol$ in `IsQuadRatDelaySol.pituk_limsup_abs_err_rpow_of_le_half`), and
     conditionally for $0 < p < 3/4$ under `TasdemirGocenSoykanConjecture`
     (`IsReducedRatDelaySol.pituk_limsup_abs_err_rpow_of_conjecture`).
   - Poincaré's ratio rate $\lim_{n \to \infty} \frac{y_{n+1} - \bar{y}}{y_n - \bar{y}} = \lambda
     \in \mathbb{R}$ and $\lim_{n \to \infty} \left|\frac{y_{n+1} - \bar{y}}{y_n - \bar{y}}\right|
     = |\lambda|$ when the complex roots of Eq. (22) have pairwise distinct moduli
     (`IsReducedRatDelaySol.poincare_abs_err_ratio_of_distinct_moduli`), and unconditionally for
     delay $m = 1$ (`IsReducedRatDelaySol.poincare_abs_err_ratio_of_delay_one`).
3. **Counterexample to unconditional ratio convergence in Theorem 13 (`m = 2, p = 4/9`)**:
   explicit non-equilibrium positive solution of `IsReducedRatDelaySol (4 / 9) 2 y`
   (`exists_isReducedRatDelaySol_not_tendsto_abs_err_ratio`) whose Pituk root-test rate equals
   $1 / \sqrt{2}$ (attained at the complex conjugate roots $\frac{-1 \pm i}{2}$ of
   $\lambda^3 + \frac{1}{2}\lambda^2 - \frac{1}{4} = 0$) and whose consecutive error ratio
   $\left|\frac{y_{n+1} - \bar{y}}{y_n - \bar{y}}\right|$ does not converge.

## Main declarations

- `reducedRatErrSeq`, `reducedRatErrCoeff`, `reducedRatErrLimitCoeff`,
  `isLinearLagSolution_reducedRatErrSeq`, `tendsto_reducedRatErrCoeff`,
  `limitCharpoly_reducedRatErrLimitCoeff_eq`: error recurrence and limiting polynomial.
- `IsReducedRatDelaySol.pituk_limsup_abs_err_rpow_of_tendsto`,
  `IsReducedRatDelaySol.pituk_limsup_abs_err_rpow_of_le_half`,
  `IsReducedRatDelaySol.pituk_limsup_abs_err_rpow_of_conjecture`,
  `IsQuadRatDelaySol.pituk_limsup_abs_err_rpow_of_le_half`: Theorem 13 root-test rate.
- `IsReducedRatDelaySol.poincare_abs_err_ratio_of_distinct_moduli`,
  `IsReducedRatDelaySol.poincare_abs_err_ratio_of_delay_one`: Theorem 13 ratio rate (see
  `RateCounterexample.lean` for the $m = 2, p = 4/9$ counterexample).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.09983v1`), Section 6
(lines 600–650):
- Error equation $e_{n+1} + p_n e_n + q_n e_{n-m} = 0$ and coefficient limits (lines 621–648):
  `reducedRatErrSeq`, `reducedRatErrCoeff`, `reducedRatErrLimitCoeff`,
  `isLinearLagSolution_reducedRatErrSeq`, `tendsto_reducedRatErrCoeff`,
  `limitCharpoly_reducedRatErrLimitCoeff_eq`.
- Theorem 13 (lines 605–618): `IsReducedRatDelaySol.pituk_limsup_abs_err_rpow_of_tendsto`,
  `IsReducedRatDelaySol.pituk_limsup_abs_err_rpow_of_le_half`,
  `IsReducedRatDelaySol.pituk_limsup_abs_err_rpow_of_conjecture`,
  `IsQuadRatDelaySol.pituk_limsup_abs_err_rpow_of_le_half`,
  `IsReducedRatDelaySol.poincare_abs_err_ratio_of_distinct_moduli`,
  `IsReducedRatDelaySol.poincare_abs_err_ratio_of_delay_one`.
-/

@[expose] public section

open Filter Dynamics
open scoped Topology Matrix Polynomial

namespace Papers.arxiv_2112_09983

/-! ### 1. Error sequence and asymptotically autonomous linear recurrence -/

section ErrorRecurrence

/-- Deviation sequence $e_k = y_k - \bar{y}$ of `y : ℤ → ℝ` from `reducedRatEq p`. -/
noncomputable def reducedRatErrSeq (p : ℝ) (y : ℤ → ℝ) (k : ℤ) : ℝ :=
  y k - reducedRatEq p

/-- Definitional unfolding of `reducedRatErrSeq`. -/
theorem reducedRatErrSeq_def (p : ℝ) (y : ℤ → ℝ) (k : ℤ) :
    reducedRatErrSeq p y k = y k - reducedRatEq p := rfl

@[simp, grind =]
theorem reducedRatErrSeq_apply (p : ℝ) (y : ℤ → ℝ) (k : ℤ) :
    reducedRatErrSeq p y k = y k - reducedRatEq p := rfl

/-- Nonautonomous linear lag coefficients for $e_{n+1} + p_0(n) e_n + p_m(n) e_{n-m} = 0$:
$p_0(n) = \frac{p(y_n + \bar{y})}{\bar{y} y_n^2}$, $p_m(n) = -\frac{p}{y_n^2}$ ($m \ge 1$), and
$p_i(n) = 0$ for $0 < i < m$. -/
noncomputable def reducedRatErrCoeff (p : ℝ) (y : ℤ → ℝ) (m : ℕ)
    (i : Fin (m + 1)) (n : ℕ) : ℝ :=
  if i = 0 then p * (y (n : ℤ) + reducedRatEq p) / (reducedRatEq p * (y (n : ℤ)) ^ 2)
  else if i = Fin.last m then -p / (y (n : ℤ)) ^ 2
  else 0

/-- Definitional unfolding of `reducedRatErrCoeff`. -/
theorem reducedRatErrCoeff_def (p : ℝ) (y : ℤ → ℝ) (m : ℕ) (i : Fin (m + 1)) (n : ℕ) :
    reducedRatErrCoeff p y m i n =
      if i = 0 then p * (y (n : ℤ) + reducedRatEq p) / (reducedRatEq p * (y (n : ℤ)) ^ 2)
      else if i = Fin.last m then -p / (y (n : ℤ)) ^ 2
      else 0 := rfl

@[simp, grind =]
theorem reducedRatErrCoeff_zero (p : ℝ) (y : ℤ → ℝ) (m : ℕ) (n : ℕ) :
    reducedRatErrCoeff p y m 0 n =
      p * (y (n : ℤ) + reducedRatEq p) / (reducedRatEq p * (y (n : ℤ)) ^ 2) := rfl

@[simp, grind =]
theorem reducedRatErrCoeff_last {m : ℕ} (hm : 1 ≤ m) (p : ℝ) (y : ℤ → ℝ) (n : ℕ) :
    reducedRatErrCoeff p y m (Fin.last m) n = -p / (y (n : ℤ)) ^ 2 := by
  have hne : (Fin.last m : Fin (m + 1)) ≠ 0 := by
    intro h; have hv := congrArg Fin.val h; simp at hv; omega
  simp [reducedRatErrCoeff_def, hne]

/-- Off-endpoint entries of `reducedRatErrCoeff` vanish. -/
theorem reducedRatErrCoeff_of_ne {p : ℝ} {y : ℤ → ℝ} {m : ℕ} {i : Fin (m + 1)}
    (hi0 : i ≠ 0) (hil : i ≠ Fin.last m) (n : ℕ) :
    reducedRatErrCoeff p y m i n = 0 := by
  simp [reducedRatErrCoeff_def, hi0, hil]

/-- Limiting error-recurrence coefficients `-reducedRatLinCoeff p m`:
$q_0 = \frac{2p}{\bar{y}^2}$, $q_m = -\frac{p}{\bar{y}^2}$ ($m \ge 1$), and $q_i = 0$ otherwise. -/
noncomputable def reducedRatErrLimitCoeff (p : ℝ) (m : ℕ) (i : Fin (m + 1)) : ℝ :=
  -reducedRatLinCoeff p m i

/-- Definitional unfolding of `reducedRatErrLimitCoeff`. -/
theorem reducedRatErrLimitCoeff_def (p : ℝ) (m : ℕ) (i : Fin (m + 1)) :
    reducedRatErrLimitCoeff p m i = -reducedRatLinCoeff p m i := rfl

@[simp, grind =]
theorem reducedRatErrLimitCoeff_zero (p : ℝ) (m : ℕ) :
    reducedRatErrLimitCoeff p m 0 = 2 * p / (reducedRatEq p) ^ 2 := by
  simp [reducedRatErrLimitCoeff_def, reducedRatLinCoeff_zero, neg_div]

@[simp, grind =]
theorem reducedRatErrLimitCoeff_last {m : ℕ} (hm : 1 ≤ m) (p : ℝ) :
    reducedRatErrLimitCoeff p m (Fin.last m) = -p / (reducedRatEq p) ^ 2 := by
  simp [reducedRatErrLimitCoeff_def, reducedRatLinCoeff_last hm, neg_div]

/-- Off-endpoint entries of `reducedRatErrLimitCoeff` vanish. -/
theorem reducedRatErrLimitCoeff_of_ne {p : ℝ} {m : ℕ} {i : Fin (m + 1)}
    (hi0 : i ≠ 0) (hil : i ≠ Fin.last m) :
    reducedRatErrLimitCoeff p m i = 0 := by
  simp [reducedRatErrLimitCoeff_def, reducedRatLinCoeff_of_ne hi0 hil]

private lemma fin_last_mem_erase_zero {m : ℕ} (hm : 1 ≤ m) :
    (Fin.last m : Fin (m + 1)) ∈ Finset.univ.erase (0 : Fin (m + 1)) := by
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
  intro h; have hv := congrArg Fin.val h; simp at hv; omega

/-- Exact error identity for $p > 0$ and $y_n \ne 0$:
$e_{n+1} + \frac{p(y_n + \bar{y})}{\bar{y} y_n^2} e_n - \frac{p}{y_n^2} e_{n-m} = 0$. -/
theorem IsReducedRatDelaySol.err_step_identity {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hy : IsReducedRatDelaySol p m y) (n : ℕ) :
    reducedRatErrSeq p y ((n : ℤ) + 1) +
      (p * (y (n : ℤ) + reducedRatEq p) / (reducedRatEq p * (y (n : ℤ)) ^ 2)) *
        reducedRatErrSeq p y (n : ℤ) +
      (-p / (y (n : ℤ)) ^ 2) * reducedRatErrSeq p y ((n : ℤ) - (m : ℤ)) = 0 := by
  have hybar_ne : reducedRatEq p ≠ 0 := reducedRatEq_ne_zero hp
  have hyn_ne : y (n : ℤ) ≠ 0 := hy.ne_zero_of_ge hp (by omega)
  have heq := one_add_mul_div_sq_reducedRatEq hp
  simp only [reducedRatErrSeq_apply]
  rw [hy.step n]
  set ybar : ℝ := reducedRatEq p
  set yn : ℝ := y (n : ℤ)
  set ylag : ℝ := y ((n : ℤ) - (m : ℤ))
  have hcalc : (1 + p * (ylag / yn ^ 2) - ybar) +
      (p * (yn + ybar) / (ybar * yn ^ 2)) * (yn - ybar) +
      (-p / yn ^ 2) * (ylag - ybar) =
      (1 + p * (ybar / ybar ^ 2)) - ybar := by
    field_simp [hybar_ne, hyn_ne]
    ring
  linarith

/-- For $p > 0$, $m \ge 1$, and any positive solution `y` of `IsReducedRatDelaySol p m`, the
shifted error sequence $r \mapsto y_{r - m} - \bar{y}$ solves
`Dynamics.IsLinearLagSolution (reducedRatErrCoeff p y m)`. -/
theorem isLinearLagSolution_reducedRatErrSeq {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 1 ≤ m)
    {y : ℤ → ℝ} (hy : IsReducedRatDelaySol p m y) :
    IsLinearLagSolution (reducedRatErrCoeff p y m)
      (fun r : ℕ ↦ reducedRatErrSeq p y ((r : ℤ) - (m : ℤ))) := by
  intro n
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1))),
    Finset.sum_eq_single (Fin.last m)]
  · simp only [Fin.val_zero, Fin.val_last, reducedRatErrCoeff_zero,
      reducedRatErrCoeff_last hm]
    have h1 : ((n + (m + 1) : ℕ) : ℤ) - (m : ℤ) = (n : ℤ) + 1 := by omega
    have h2 : ((n + (m + 1) - 1 - 0 : ℕ) : ℤ) - (m : ℤ) = (n : ℤ) := by omega
    have h3 : ((n + (m + 1) - 1 - m : ℕ) : ℤ) - (m : ℤ) = (n : ℤ) - (m : ℤ) := by omega
    rw [h1, h2, h3, ← add_assoc]
    exact hy.err_step_identity hp n
  · intro i hi hne
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    rw [reducedRatErrCoeff_of_ne hi0 hne, zero_mul]
  · intro hnot
    exact absurd (fin_last_mem_erase_zero hm) hnot

/-- Whenever $y_n \to \bar{y}$ as $n \to \infty$ ($p > 0$, $m \ge 1$), the nonautonomous error
coefficients `reducedRatErrCoeff p y m i` converge to `reducedRatErrLimitCoeff p m i`. -/
theorem tendsto_reducedRatErrCoeff {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 1 ≤ m)
    {y : ℤ → ℝ} (htend : Tendsto (fun n : ℕ ↦ y (n : ℤ)) atTop (𝓝 (reducedRatEq p))) :
    ∀ i : Fin (m + 1),
      Tendsto (reducedRatErrCoeff p y m i) atTop (𝓝 (reducedRatErrLimitCoeff p m i)) := by
  have hybar_pos : 0 < reducedRatEq p := reducedRatEq_pos hp
  have hybar_ne : reducedRatEq p ≠ 0 := hybar_pos.ne'
  intro i
  by_cases hi0 : i = 0
  · subst hi0
    have hnum : Tendsto (fun n : ℕ ↦ p * (y (n : ℤ) + reducedRatEq p)) atTop
        (𝓝 (p * (reducedRatEq p + reducedRatEq p))) :=
      (tendsto_const_nhds (x := p)).mul (htend.add (tendsto_const_nhds (x := reducedRatEq p)))
    have hden : Tendsto (fun n : ℕ ↦ reducedRatEq p * (y (n : ℤ)) ^ 2) atTop
        (𝓝 (reducedRatEq p * (reducedRatEq p) ^ 2)) :=
      (tendsto_const_nhds (x := reducedRatEq p)).mul (htend.pow 2)
    have hden_ne : reducedRatEq p * (reducedRatEq p) ^ 2 ≠ 0 := by positivity
    have hlim : (p * (reducedRatEq p + reducedRatEq p)) /
        (reducedRatEq p * (reducedRatEq p) ^ 2) = 2 * p / (reducedRatEq p) ^ 2 := by
      field_simp [hybar_ne]; ring
    have hfun : reducedRatErrCoeff p y m 0 =
        fun n : ℕ ↦ p * (y (n : ℤ) + reducedRatEq p) / (reducedRatEq p * (y (n : ℤ)) ^ 2) := rfl
    rw [hfun, reducedRatErrLimitCoeff_zero, ← hlim]
    exact hnum.div hden hden_ne
  · by_cases hil : i = Fin.last m
    · subst hil
      have hden : Tendsto (fun n : ℕ ↦ (y (n : ℤ)) ^ 2) atTop (𝓝 ((reducedRatEq p) ^ 2)) :=
        htend.pow 2
      have hden_ne : (reducedRatEq p) ^ 2 ≠ 0 := by positivity
      have hfun : reducedRatErrCoeff p y m (Fin.last m) =
          fun n : ℕ ↦ (-p) / (y (n : ℤ)) ^ 2 := funext (reducedRatErrCoeff_last hm p y)
      rw [hfun, reducedRatErrLimitCoeff_last hm]
      exact (tendsto_const_nhds (x := -p)).div hden hden_ne
    · have hfun : reducedRatErrCoeff p y m i = fun _ ↦ 0 :=
        funext (reducedRatErrCoeff_of_ne hi0 hil)
      rw [hfun, reducedRatErrLimitCoeff_of_ne hi0 hil]
      exact tendsto_const_nhds

/-- The limiting characteristic polynomial `Dynamics.limitCharpoly (reducedRatErrLimitCoeff p m)`
equals `(Matrix.clarkCompanion (reducedRatLinCoeff p m)).charpoly` (Eq. (22):
$\lambda^{m+1} + \frac{2p}{\bar{y}^2}\lambda^m - \frac{p}{\bar{y}^2}$). -/
theorem limitCharpoly_reducedRatErrLimitCoeff_eq (p : ℝ) (m : ℕ) :
    limitCharpoly (reducedRatErrLimitCoeff p m) =
      (Matrix.clarkCompanion (reducedRatLinCoeff p m)).charpoly := by
  rw [limitCharpoly_def, Matrix.charpoly_clarkCompanion, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [reducedRatErrLimitCoeff_def, neg_mul]

end ErrorRecurrence

/-! ### 2. Theorem 13 — Root-test and ratio convergence rates -/

section TheoremThirteen

private lemma not_eventually_err_zero {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 1 ≤ m)
    {y : ℤ → ℝ} (hy : IsReducedRatDelaySol p m y)
    (hnot : ∃ k : ℤ, -(m : ℤ) ≤ k ∧ y k ≠ reducedRatEq p) :
    ¬ ∀ᶠ r : ℕ in atTop, reducedRatErrSeq p y ((r : ℤ) - (m : ℤ)) = 0 := by
  intro hev
  rcases eventually_atTop.mp hev with ⟨N, hN⟩
  have hev_y : ∀ᶠ n : ℕ in atTop, y (n : ℤ) = reducedRatEq p := by
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have h0 := hN (n + m) (by omega)
    simp only [reducedRatErrSeq_apply, show ((n + m : ℕ) : ℤ) - (m : ℤ) = (n : ℤ) by omega,
      sub_eq_zero] at h0
    exact h0
  rcases hnot with ⟨k, hk, hky⟩
  exact hky (hy.eq_reducedRatEq_of_eventually_eq hp hm hev_y k hk)

private lemma limsup_abs_shift_rpow_eq {f : ℕ → ℝ} (m : ℕ) :
    Filter.limsup (fun r : ℕ ↦ |f (r + m)| ^ ((1 : ℝ) / ((r + m : ℕ) : ℝ))) atTop =
      Filter.limsup (fun n : ℕ ↦ |f n| ^ ((1 : ℝ) / (n : ℝ))) atTop := by
  let g : ℕ → ℝ := fun n ↦ |f n| ^ ((1 : ℝ) / (n : ℝ))
  have hset : {a : ℝ | ∀ᶠ r : ℕ in atTop, g (r + m) ≤ a} =
      {a : ℝ | ∀ᶠ n : ℕ in atTop, g n ≤ a} := by
    ext a
    simp only [Set.mem_ofPred_eq, eventually_atTop]
    exact ⟨fun ⟨R, hR⟩ ↦ ⟨R + m, fun n hn ↦ by
        have h := hR (n - m) (by omega)
        rwa [Nat.sub_add_cancel (by omega)] at h⟩,
      fun ⟨N, hN⟩ ↦ ⟨N, fun r hr ↦ hN (r + m) (by omega)⟩⟩
  change Filter.limsup (fun r : ℕ ↦ g (r + m)) atTop = Filter.limsup g atTop
  rw [Filter.limsup_eq, Filter.limsup_eq, hset]

private lemma tendsto_nat_div_add_one (m : ℕ) :
    Tendsto (fun r : ℕ ↦ (r : ℝ) / ((r + m : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun r : ℕ ↦ (1 : ℝ) - (m : ℝ) / ((r + m : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat m)))
  rw [sub_zero] at h1
  refine h1.congr' ?_
  refine (eventually_ge_atTop 1).mono fun r hr ↦ ?_
  have hrm : ((r + m : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hrm]
  ring

private lemma tendsto_add_div_nat_one (m : ℕ) :
    Tendsto (fun r : ℕ ↦ ((r + m : ℕ) : ℝ) / (r : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun r : ℕ ↦ (1 : ℝ) + (m : ℝ) / (r : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at h1
  refine h1.congr' ?_
  refine (eventually_ge_atTop 1).mono fun r hr ↦ ?_
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hr0]

private lemma limsup_rpow_shift_exp_eq {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 ≤ a n)
    (ha_bdd : ∀ᶠ n : ℕ in atTop, a n ≤ 1) (m : ℕ) :
    Filter.limsup (fun r : ℕ ↦ a r ^ ((1 : ℝ) / ((r + m : ℕ) : ℝ))) atTop =
      Filter.limsup (fun r : ℕ ↦ a r ^ ((1 : ℝ) / (r : ℝ))) atTop := by
  let u : ℕ → ℝ := fun r ↦ a r ^ ((1 : ℝ) / (r : ℝ))
  let v : ℕ → ℝ := fun r ↦ a r ^ ((1 : ℝ) / ((r + m : ℕ) : ℝ))
  have hu_nn : ∀ r : ℕ, 0 ≤ u r := fun r ↦ Real.rpow_nonneg (ha r) _
  have hv_nn : ∀ r : ℕ, 0 ≤ v r := fun r ↦ Real.rpow_nonneg (ha r) _
  have hu_bdd : IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨1, ha_bdd.mono fun r hr ↦ Real.rpow_le_one (ha r) hr (by positivity)⟩
  have hv_bdd : IsBoundedUnder (· ≤ ·) atTop v :=
    ⟨1, ha_bdd.mono fun r hr ↦ Real.rpow_le_one (ha r) hr (by positivity)⟩
  have hu_cob : IsCoboundedUnder (· ≤ ·) atTop u := isCoboundedUnder_le_of_le atTop hu_nn
  have hv_cob : IsCoboundedUnder (· ≤ ·) atTop v := isCoboundedUnder_le_of_le atTop hv_nn
  have hL1_nn : 0 ≤ Filter.limsup u atTop :=
    Filter.le_limsup_of_frequently_le (Frequently.of_forall hu_nn) hu_bdd
  have hL2_nn : 0 ≤ Filter.limsup v atTop :=
    Filter.le_limsup_of_frequently_le (Frequently.of_forall hv_nn) hv_bdd
  have h12 : Filter.limsup v atTop ≤ Filter.limsup u atTop := by
    refine (Filter.limsup_le_iff' hv_cob).mpr fun c hc ↦ ?_
    have hc_pos : 0 < c := lt_of_le_of_lt hL1_nn hc
    set c' : ℝ := (Filter.limsup u atTop + c) / 2 with hc'
    have hc'_pos : 0 < c' := by linarith
    have hc'_lt : c' < c := by linarith
    have hu_ev : ∀ᶠ r : ℕ in atTop, u r < c' :=
      Filter.eventually_lt_of_limsup_lt (by linarith) hu_bdd
    have hpow_lim : Tendsto (fun r : ℕ ↦ c' ^ ((r : ℝ) / ((r + m : ℕ) : ℝ))) atTop (𝓝 c') := by
      have hc1 :=
        (Real.continuousAt_const_rpow hc'_pos.ne').tendsto.comp (tendsto_nat_div_add_one m)
      rw [Real.rpow_one] at hc1
      exact hc1
    have hpow_ev : ∀ᶠ r : ℕ in atTop, c' ^ ((r : ℝ) / ((r + m : ℕ) : ℝ)) < c :=
      hpow_lim.eventually (Iio_mem_nhds hc'_lt)
    refine (hu_ev.and (hpow_ev.and (eventually_ge_atTop 1))).mono fun r ⟨hur, hpr, hr1⟩ ↦ ?_
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hrm_pos : (0 : ℝ) < ((r + m : ℕ) : ℝ) := by positivity
    have hv_eq : v r = (u r) ^ ((r : ℝ) / ((r + m : ℕ) : ℝ)) := by
      dsimp only [u, v]
      rw [← Real.rpow_mul (ha r),
        show ((1 : ℝ) / (r : ℝ)) * ((r : ℝ) / ((r + m : ℕ) : ℝ)) =
          (1 : ℝ) / ((r + m : ℕ) : ℝ) by field_simp [hr_pos.ne', hrm_pos.ne']]
    rw [hv_eq]
    exact (lt_of_le_of_lt (Real.rpow_le_rpow (hu_nn r) hur.le (by positivity)) hpr).le
  have h21 : Filter.limsup u atTop ≤ Filter.limsup v atTop := by
    refine (Filter.limsup_le_iff' hu_cob).mpr fun c hc ↦ ?_
    have hc_pos : 0 < c := lt_of_le_of_lt hL2_nn hc
    set c' : ℝ := (Filter.limsup v atTop + c) / 2 with hc'
    have hc'_pos : 0 < c' := by linarith
    have hc'_lt : c' < c := by linarith
    have hv_ev : ∀ᶠ r : ℕ in atTop, v r < c' :=
      Filter.eventually_lt_of_limsup_lt (by linarith) hv_bdd
    have hpow_lim : Tendsto (fun r : ℕ ↦ c' ^ (((r + m : ℕ) : ℝ) / (r : ℝ))) atTop (𝓝 c') := by
      have hc1 :=
        (Real.continuousAt_const_rpow hc'_pos.ne').tendsto.comp (tendsto_add_div_nat_one m)
      rw [Real.rpow_one] at hc1
      exact hc1
    have hpow_ev : ∀ᶠ r : ℕ in atTop, c' ^ (((r + m : ℕ) : ℝ) / (r : ℝ)) < c :=
      hpow_lim.eventually (Iio_mem_nhds hc'_lt)
    refine (hv_ev.and (hpow_ev.and (eventually_ge_atTop 1))).mono fun r ⟨hvr, hpr, hr1⟩ ↦ ?_
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hrm_pos : (0 : ℝ) < ((r + m : ℕ) : ℝ) := by positivity
    have hu_eq : u r = (v r) ^ (((r + m : ℕ) : ℝ) / (r : ℝ)) := by
      dsimp only [u, v]
      rw [← Real.rpow_mul (ha r),
        show ((1 : ℝ) / ((r + m : ℕ) : ℝ)) * (((r + m : ℕ) : ℝ) / (r : ℝ)) =
          (1 : ℝ) / (r : ℝ) by field_simp [hr_pos.ne', hrm_pos.ne']]
    rw [hu_eq]
    exact (lt_of_le_of_lt (Real.rpow_le_rpow (hv_nn r) hvr.le (by positivity)) hpr).le
  exact le_antisymm h12 h21

private lemma limsup_mul_eq_of_tendsto_one {a b : ℕ → ℝ}
    (ha_tend : Tendsto a atTop (𝓝 1)) (hb_nn : ∀ n : ℕ, 0 ≤ b n)
    (hb_bdd : IsBoundedUnder (· ≤ ·) atTop b) :
    Filter.limsup (fun n : ℕ ↦ a n * b n) atTop = Filter.limsup b atTop := by
  have ha_pos : ∀ᶠ n : ℕ in atTop, 0 < a n := ha_tend.eventually (Ioi_mem_nhds zero_lt_one)
  have hb_cob : IsCoboundedUnder (· ≤ ·) atTop b := isCoboundedUnder_le_of_le atTop hb_nn
  have hL_nn : 0 ≤ Filter.limsup b atTop :=
    Filter.le_limsup_of_frequently_le (Frequently.of_forall hb_nn) hb_bdd
  have hab_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ a n * b n) := by
    rcases hb_bdd with ⟨M, hM⟩
    have hM' : ∀ᶠ n : ℕ in atTop, b n ≤ M := Filter.eventually_map.mp hM
    refine ⟨max M 1 * 2, ?_⟩
    refine ((ha_tend.eventually (Iio_mem_nhds one_lt_two)).and (ha_pos.and hM')).mono
      fun n ⟨ha2, ha0, hbM⟩ ↦ ?_
    have hM1 : M ≤ max M 1 := le_max_left M 1
    have hM_nn : 0 ≤ max M 1 := le_trans zero_le_one (le_max_right M 1)
    calc a n * b n ≤ 2 * max M 1 := by nlinarith [hb_nn n]
      _ = max M 1 * 2 := by ring
  have hab_cob : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ a n * b n) :=
    isCoboundedUnder_le_of_eventually_le atTop
      (ha_pos.mono fun n ha0 ↦ mul_nonneg ha0.le (hb_nn n))
  have hL'_nn : 0 ≤ Filter.limsup (fun n : ℕ ↦ a n * b n) atTop := by
    refine Filter.le_limsup_of_frequently_le ?_ hab_bdd
    exact (ha_pos.and_frequently (Frequently.of_forall hb_nn)).mono fun n ⟨ha0, hbn⟩ ↦
      mul_nonneg ha0.le hbn
  have hle1 : Filter.limsup (fun n : ℕ ↦ a n * b n) atTop ≤ Filter.limsup b atTop := by
    refine (Filter.limsup_le_iff' hab_cob).mpr fun c hc ↦ ?_
    have hc_pos : 0 < c := lt_of_le_of_lt hL_nn hc
    set c' : ℝ := (Filter.limsup b atTop + c) / 2 with hc'
    have hc'_pos : 0 < c' := by linarith
    have hc'_lt : c' < c := by linarith
    have hδ_gt : 1 < c / c' := (one_lt_div hc'_pos).mpr hc'_lt
    have hb_ev : ∀ᶠ n : ℕ in atTop, b n < c' :=
      Filter.eventually_lt_of_limsup_lt (by linarith) hb_bdd
    have ha_ev : ∀ᶠ n : ℕ in atTop, a n < c / c' := ha_tend.eventually (Iio_mem_nhds hδ_gt)
    refine (ha_pos.and (ha_ev.and hb_ev)).mono fun n ⟨ha0, haδ, hbc⟩ ↦ ?_
    calc a n * b n ≤ (c / c') * c' := by nlinarith [hb_nn n]
      _ = c := div_mul_cancel₀ c hc'_pos.ne'
  have hle2 : Filter.limsup b atTop ≤ Filter.limsup (fun n : ℕ ↦ a n * b n) atTop := by
    refine (Filter.limsup_le_iff' hb_cob).mpr fun c hc ↦ ?_
    have hc_pos : 0 < c := lt_of_le_of_lt hL'_nn hc
    set c' : ℝ := (Filter.limsup (fun n : ℕ ↦ a n * b n) atTop + c) / 2 with hc'
    have hc'_pos : 0 < c' := by linarith
    have hc'_lt : c' < c := by linarith
    have hδ_lt : c' / c < 1 := (div_lt_one hc_pos).mpr hc'_lt
    have hab_ev : ∀ᶠ n : ℕ in atTop, a n * b n < c' :=
      Filter.eventually_lt_of_limsup_lt (by linarith) hab_bdd
    have ha_ev : ∀ᶠ n : ℕ in atTop, c' / c < a n := ha_tend.eventually (Ioi_mem_nhds hδ_lt)
    refine (ha_pos.and (ha_ev.and hab_ev)).mono fun n ⟨ha0, haδ, habc⟩ ↦ ?_
    have hmul : (c' / c) * b n ≤ a n * b n := mul_le_mul_of_nonneg_right haδ.le (hb_nn n)
    have h1 : (c' / c) * b n ≤ c' := hmul.trans habc.le
    rw [div_mul_eq_mul_div, div_le_iff₀ hc_pos] at h1
    nlinarith
  exact le_antisymm hle1 hle2

/-- **Theorem 13 (root-test rate, general convergent solution)**: for $p > 0$, $m \ge 1$, and any
non-equilibrium positive solution `IsReducedRatDelaySol p m y` with $y_n \to \bar{y}$, there is a
complex root $\lambda$ of the characteristic polynomial of Eq. (22) such that
$\limsup_{n \to \infty} |y_n - \bar{y}|^{1/n} = |\lambda|$. -/
theorem IsReducedRatDelaySol.pituk_limsup_abs_err_rpow_of_tendsto
    {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 1 ≤ m) {y : ℤ → ℝ}
    (hy : IsReducedRatDelaySol p m y)
    (htend : Tendsto (fun n : ℕ ↦ y (n : ℤ)) atTop (𝓝 (reducedRatEq p)))
    (hnot : ∃ k : ℤ, -(m : ℤ) ≤ k ∧ y k ≠ reducedRatEq p) :
    ∃ lam : ℂ, Polynomial.aeval lam (Matrix.clarkCompanion (reducedRatLinCoeff p m)).charpoly = 0 ∧
      Filter.limsup (fun n : ℕ ↦ |y (n : ℤ) - reducedRatEq p| ^ ((1 : ℝ) / (n : ℝ))) atTop =
        ‖lam‖ := by
  let x : ℕ → ℝ := fun r ↦ reducedRatErrSeq p y ((r : ℤ) - (m : ℤ))
  obtain ⟨lam, hroot, _, hlimsup⟩ := pituk_limsup_abs_rpow_of_isLinearLagSolution_real
    (isLinearLagSolution_reducedRatErrSeq hp hm hy)
    (tendsto_reducedRatErrCoeff hp hm htend)
    (not_eventually_err_zero hp hm hy hnot)
  rw [limitCharpoly_reducedRatErrLimitCoeff_eq p m] at hroot
  have hx_shift : ∀ r : ℕ, x (r + m) = y (r : ℤ) - reducedRatEq p := fun r ↦ by
    simp only [x, reducedRatErrSeq_apply]
    rw [Nat.cast_add, add_sub_cancel_right]
  have herr_tend : Tendsto (fun n : ℕ ↦ |y (n : ℤ) - reducedRatEq p|) atTop (𝓝 0) := by
    have h0 := (htend.sub (tendsto_const_nhds (x := reducedRatEq p))).abs
    rwa [sub_self, abs_zero] at h0
  have herr_bdd : ∀ᶠ n : ℕ in atTop, |y (n : ℤ) - reducedRatEq p| ≤ 1 :=
    (herr_tend.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  refine ⟨lam, hroot, ?_⟩
  calc Filter.limsup (fun n : ℕ ↦ |y (n : ℤ) - reducedRatEq p| ^ ((1 : ℝ) / (n : ℝ))) atTop
      = Filter.limsup (fun r : ℕ ↦
          |y (r : ℤ) - reducedRatEq p| ^ ((1 : ℝ) / ((r + m : ℕ) : ℝ))) atTop :=
        (limsup_rpow_shift_exp_eq (fun _ ↦ abs_nonneg _) herr_bdd m).symm
    _ = Filter.limsup (fun r : ℕ ↦ |x (r + m)| ^ ((1 : ℝ) / ((r + m : ℕ) : ℝ))) atTop := by
        simp only [hx_shift]
    _ = Filter.limsup (fun n : ℕ ↦ |x n| ^ ((1 : ℝ) / (n : ℝ))) atTop :=
        limsup_abs_shift_rpow_eq m
    _ = ‖lam‖ := hlimsup

/-- **Theorem 13 (root-test rate, $0 < p \le 1/2$)**: unconditionally for $0 < p \le 1/2$ and
$m \ge 1$, every non-equilibrium positive solution of `IsReducedRatDelaySol p m` has root-test
convergence rate $\limsup_{n \to \infty} |y_n - \bar{y}|^{1/n} = |\lambda|$ for a root $\lambda$
of Eq. (22). -/
theorem IsReducedRatDelaySol.pituk_limsup_abs_err_rpow_of_le_half
    {p : ℝ} (hp : 0 < p) (hp12 : p ≤ 1 / 2) {m : ℕ} (hm : 1 ≤ m) {y : ℤ → ℝ}
    (hy : IsReducedRatDelaySol p m y)
    (hnot : ∃ k : ℤ, -(m : ℤ) ≤ k ∧ y k ≠ reducedRatEq p) :
    ∃ lam : ℂ, Polynomial.aeval lam (Matrix.clarkCompanion (reducedRatLinCoeff p m)).charpoly = 0 ∧
      Filter.limsup (fun n : ℕ ↦ |y (n : ℤ) - reducedRatEq p| ^ ((1 : ℝ) / (n : ℝ))) atTop =
        ‖lam‖ :=
  hy.pituk_limsup_abs_err_rpow_of_tendsto hp hm (hy.tendsto_reducedRatEq_of_le_half hp hp12 hm) hnot

/-- **Theorem 13 (root-test rate on $0 < p < 3/4$ under Conjecture 12)**: assuming
`TasdemirGocenSoykanConjecture`, the root-test rate $\limsup_{n \to \infty} |y_n - \bar{y}|^{1/n} =
|\lambda|$ holds for every non-equilibrium positive solution on $0 < p < 3/4$. -/
theorem IsReducedRatDelaySol.pituk_limsup_abs_err_rpow_of_conjecture
    (hconj : TasdemirGocenSoykanConjecture)
    {p : ℝ} (hp : 0 < p) (hp34 : p < 3 / 4) {m : ℕ} (hm : 1 ≤ m) {y : ℤ → ℝ}
    (hy : IsReducedRatDelaySol p m y)
    (hnot : ∃ k : ℤ, -(m : ℤ) ≤ k ∧ y k ≠ reducedRatEq p) :
    ∃ lam : ℂ, Polynomial.aeval lam (Matrix.clarkCompanion (reducedRatLinCoeff p m)).charpoly = 0 ∧
      Filter.limsup (fun n : ℕ ↦ |y (n : ℤ) - reducedRatEq p| ^ ((1 : ℝ) / (n : ℝ))) atTop =
        ‖lam‖ :=
  hy.pituk_limsup_abs_err_rpow_of_tendsto hp hm
    ((isGloballyAsymptoticallyStable_reducedRatEq_of_conjecture hconj hp hp34 hm).2 y hy) hnot

/-- Transfer of Theorem 13 (root-test rate) to the unscaled equation
$x_{n+1} = A + B \frac{x_{n-m}}{x_n^2}$ for $0 < B \le \frac{1}{2} A^2$. -/
theorem IsQuadRatDelaySol.pituk_limsup_abs_err_rpow_of_le_half
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hBA : B ≤ (1 / 2) * A ^ 2) {m : ℕ} (hm : 1 ≤ m)
    {x : ℤ → ℝ} (hx : IsQuadRatDelaySol A B m x)
    (hnot : ∃ k : ℤ, -(m : ℤ) ≤ k ∧ x k ≠ quadRatEq A B) :
    ∃ lam : ℂ,
      Polynomial.aeval lam (Matrix.clarkCompanion (reducedRatLinCoeff (B / A ^ 2) m)).charpoly = 0 ∧
      Filter.limsup (fun n : ℕ ↦ |x (n : ℤ) - quadRatEq A B| ^ ((1 : ℝ) / (n : ℝ))) atTop =
        ‖lam‖ := by
  have hp : 0 < B / A ^ 2 := div_pos hB (pow_pos hA 2)
  have hp12 : B / A ^ 2 ≤ 1 / 2 := (div_le_iff₀ (pow_pos hA 2)).mpr hBA
  let y : ℤ → ℝ := fun j ↦ x j / A
  have hy : IsReducedRatDelaySol (B / A ^ 2) m y := (isReducedRatDelaySol_div_iff hA).mpr hx
  have hxeq : quadRatEq A B = A * reducedRatEq (B / A ^ 2) := quadRatEq_eq_mul_reducedRatEq hA hB
  have hnot_y : ∃ k : ℤ, -(m : ℤ) ≤ k ∧ y k ≠ reducedRatEq (B / A ^ 2) := by
    rcases hnot with ⟨k, hk, hkx⟩
    refine ⟨k, hk, fun hky ↦ hkx ?_⟩
    have hmul := congrArg (A * ·) hky
    dsimp only [y] at hmul
    rwa [mul_div_cancel₀ _ hA.ne', ← hxeq] at hmul
  obtain ⟨lam, hroot, hlimsup⟩ := hy.pituk_limsup_abs_err_rpow_of_le_half hp hp12 hm hnot_y
  have hA_rpow : Tendsto (fun n : ℕ ↦ A ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    have h0 := (Real.continuousAt_const_rpow hA.ne').tendsto.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rwa [Real.rpow_zero] at h0
  have herr_eq : ∀ n : ℕ, |x (n : ℤ) - quadRatEq A B| ^ ((1 : ℝ) / (n : ℝ)) =
      A ^ ((1 : ℝ) / (n : ℝ)) * |y (n : ℤ) - reducedRatEq (B / A ^ 2)| ^ ((1 : ℝ) / (n : ℝ)) := by
    intro n
    have habs : |x (n : ℤ) - quadRatEq A B| = A * |y (n : ℤ) - reducedRatEq (B / A ^ 2)| := by
      have hsub : x (n : ℤ) - quadRatEq A B = A * (y (n : ℤ) - reducedRatEq (B / A ^ 2)) := by
        dsimp only [y]; rw [hxeq, mul_sub, mul_div_cancel₀ _ hA.ne']
      rw [hsub, abs_mul, abs_of_pos hA]
    rw [habs, Real.mul_rpow hA.le (abs_nonneg _)]
  have herr_tend : Tendsto (fun n : ℕ ↦ |y (n : ℤ) - reducedRatEq (B / A ^ 2)|) atTop (𝓝 0) := by
    have h0 := ((hy.tendsto_reducedRatEq_of_le_half hp hp12 hm).sub
      (tendsto_const_nhds (x := reducedRatEq (B / A ^ 2)))).abs
    rwa [sub_self, abs_zero] at h0
  have herr_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ |y (n : ℤ) - reducedRatEq (B / A ^ 2)| ^ ((1 : ℝ) / (n : ℝ))) :=
    ⟨1, (herr_tend.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦
      Real.rpow_le_one (abs_nonneg _) h.le (by positivity)⟩
  refine ⟨lam, hroot, ?_⟩
  simp_rw [herr_eq]
  rw [limsup_mul_eq_of_tendsto_one hA_rpow (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) herr_bdd,
    hlimsup]

/-- **Theorem 13 (Poincaré ratio rate under distinct root moduli)**: when the characteristic
polynomial of Eq. (22) has simple complex roots of pairwise distinct moduli, every non-equilibrium
positive solution with $y_n \to \bar{y}$ satisfies $\lim_{n \to \infty} \frac{y_{n+1} - \bar{y}}
{y_n - \bar{y}} = \lambda \in \mathbb{R}$ and $\lim_{n \to \infty} \left|\frac{y_{n+1} - \bar{y}}
{y_n - \bar{y}}\right| = |\lambda|$ for a real root $\lambda$ of Eq. (22). -/
theorem IsReducedRatDelaySol.poincare_abs_err_ratio_of_distinct_moduli
    {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 1 ≤ m) {y : ℤ → ℝ}
    (hy : IsReducedRatDelaySol p m y)
    (htend : Tendsto (fun n : ℕ ↦ y (n : ℤ)) atTop (𝓝 (reducedRatEq p)))
    (hnot : ∃ k : ℤ, -(m : ℤ) ≤ k ∧ y k ≠ reducedRatEq p)
    (hsep : (Matrix.clarkCompanion (reducedRatLinCoeff p m)).charpoly.Separable)
    (hdist : ∀ z₁ z₂ : ℂ,
      Polynomial.aeval z₁ (Matrix.clarkCompanion (reducedRatLinCoeff p m)).charpoly = 0 →
      Polynomial.aeval z₂ (Matrix.clarkCompanion (reducedRatLinCoeff p m)).charpoly = 0 →
      z₁ ≠ z₂ → ‖z₁‖ ≠ ‖z₂‖) :
    ∃ lam : ℝ, Polynomial.aeval lam (Matrix.clarkCompanion (reducedRatLinCoeff p m)).charpoly = 0 ∧
      (∀ᶠ n : ℕ in atTop, y (n : ℤ) - reducedRatEq p ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ (y ((n : ℤ) + 1) - reducedRatEq p) / (y (n : ℤ) - reducedRatEq p))
        atTop (𝓝 lam) ∧
      Tendsto (fun n : ℕ ↦ |(y ((n : ℤ) + 1) - reducedRatEq p) / (y (n : ℤ) - reducedRatEq p)|)
        atTop (𝓝 |lam|) := by
  have hybar_pos : 0 < reducedRatEq p := reducedRatEq_pos hp
  have hybar_ne : reducedRatEq p ≠ 0 := hybar_pos.ne'
  have hlast_eq : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by
    ext; simp
  have hq_last : reducedRatErrLimitCoeff p m ⟨m + 1 - 1, by omega⟩ ≠ 0 := by
    rw [hlast_eq, reducedRatErrLimitCoeff_last hm]
    exact div_ne_zero (neg_ne_zero.mpr hp.ne') (pow_ne_zero 2 hybar_ne)
  have hchar : limitCharpoly (reducedRatErrLimitCoeff p m) =
      (Matrix.clarkCompanion (reducedRatLinCoeff p m)).charpoly :=
    limitCharpoly_reducedRatErrLimitCoeff_eq p m
  let x : ℕ → ℝ := fun r ↦ reducedRatErrSeq p y ((r : ℤ) - (m : ℤ))
  obtain ⟨lam, hroot, hx_ne, hx_ratio, _⟩ := poincare_ratio_of_isLinearLagSolution_real
    (by omega : 1 ≤ m + 1) hq_last
    (isLinearLagSolution_reducedRatErrSeq hp hm hy)
    (tendsto_reducedRatErrCoeff hp hm htend)
    (not_eventually_err_zero hp hm hy hnot)
    (hchar ▸ hsep)
    (fun z₁ z₂ hz₁ hz₂ hne ↦ hdist z₁ z₂ (hchar ▸ hz₁) (hchar ▸ hz₂) hne)
  rw [hchar] at hroot
  have hx_shift : ∀ n : ℕ, x (n + m) = y (n : ℤ) - reducedRatEq p := fun n ↦ by
    simp only [x, reducedRatErrSeq_apply]
    rw [Nat.cast_add, add_sub_cancel_right]
  have hx_shift1 : ∀ n : ℕ, x (n + m + 1) = y ((n : ℤ) + 1) - reducedRatEq p := fun n ↦ by
    simp only [x, reducedRatErrSeq_apply]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, add_sub_right_comm, add_sub_cancel_right]
  have herr_ne : ∀ᶠ n : ℕ in atTop, y (n : ℤ) - reducedRatEq p ≠ 0 := by
    rcases eventually_atTop.mp hx_ne with ⟨N, hN⟩
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have h0 := hN (n + m) (by omega)
    dsimp only [x] at hx_shift
    rwa [hx_shift] at h0
  have herr_ratio :
      Tendsto (fun n : ℕ ↦ (y ((n : ℤ) + 1) - reducedRatEq p) / (y (n : ℤ) - reducedRatEq p))
        atTop (𝓝 lam) := by
    have hcomp := hx_ratio.comp (tendsto_add_atTop_nat m)
    change Tendsto (fun n : ℕ ↦ x (n + m + 1) / x (n + m)) atTop (𝓝 lam) at hcomp
    simpa only [hx_shift, hx_shift1] using hcomp
  exact ⟨lam, hroot, herr_ne, herr_ratio, herr_ratio.norm⟩

/-- **Theorem 13 (unconditional ratio rate for delay $m = 1$)**: when $m = 1$ and $0 < p \le 1/2$,
the characteristic polynomial $\lambda^2 + \frac{2p}{\bar{y}^2}\lambda - \frac{p}{\bar{y}^2}$ has
two real roots of strictly distinct moduli, so every non-equilibrium positive solution satisfies
$\lim_{n \to \infty} \frac{y_{n+1} - \bar{y}}{y_n - \bar{y}} = \lambda$ and
$\lim_{n \to \infty} \left|\frac{y_{n+1} - \bar{y}}{y_n - \bar{y}}\right| = |\lambda|$. -/
theorem IsReducedRatDelaySol.poincare_abs_err_ratio_of_delay_one
    {p : ℝ} (hp : 0 < p) (hp12 : p ≤ 1 / 2) {y : ℤ → ℝ}
    (hy : IsReducedRatDelaySol p 1 y)
    (hnot : ∃ k : ℤ, -(1 : ℤ) ≤ k ∧ y k ≠ reducedRatEq p) :
    ∃ lam : ℝ, Polynomial.aeval lam (Matrix.clarkCompanion (reducedRatLinCoeff p 1)).charpoly = 0 ∧
      (∀ᶠ n : ℕ in atTop, y (n : ℤ) - reducedRatEq p ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ (y ((n : ℤ) + 1) - reducedRatEq p) / (y (n : ℤ) - reducedRatEq p))
        atTop (𝓝 lam) ∧
      Tendsto (fun n : ℕ ↦ |(y ((n : ℤ) + 1) - reducedRatEq p) / (y (n : ℤ) - reducedRatEq p)|)
        atTop (𝓝 |lam|) := by
  have hybar_pos : 0 < reducedRatEq p := reducedRatEq_pos hp
  let c : ℝ := 2 * p / (reducedRatEq p) ^ 2
  let d : ℝ := p / (reducedRatEq p) ^ 2
  have hc_pos : 0 < c := by positivity
  have hd_pos : 0 < d := by positivity
  have hdisc_pos : 0 < c ^ 2 + 4 * d := by positivity
  let s : ℝ := √(c ^ 2 + 4 * d)
  have hs_sq : s ^ 2 = c ^ 2 + 4 * d := Real.sq_sqrt hdisc_pos.le
  let r₁ : ℝ := (-c + s) / 2
  let r₂ : ℝ := (-c - s) / 2
  have hr_sum : r₁ + r₂ = -c := by dsimp only [r₁, r₂]; ring
  have hr_prod : r₁ * r₂ = -d := by
    dsimp only [r₁, r₂]
    nlinarith [hs_sq]
  have hr_ne : r₁ ≠ r₂ := by
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
    dsimp only [r₁, r₂]; linarith
  have hpoly_eq : (Matrix.clarkCompanion (reducedRatLinCoeff p 1)).charpoly =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
    rw [Matrix.charpoly_clarkCompanion, Fin.sum_univ_two]
    have hlast : (1 : Fin 2) = Fin.last 1 := rfl
    simp only [Fin.val_zero, Fin.val_last, reducedRatLinCoeff_zero, hlast,
      reducedRatLinCoeff_last (le_rfl : 1 ≤ 1)]
    have h1 : (2 : ℕ) - 1 - 0 = 1 := rfl
    have h2 : (2 : ℕ) - 1 - 1 = 0 := rfl
    rw [h1, h2, pow_one, pow_zero, mul_one]
    have hprod : (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) =
        Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X - Polynomial.C d := by
      calc (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)
          = Polynomial.X ^ 2 - Polynomial.C (r₁ + r₂) * Polynomial.X +
              Polynomial.C (r₁ * r₂) := by simp only [map_add, map_mul]; ring
        _ = Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X - Polynomial.C d := by
            rw [hr_sum, hr_prod, map_neg, map_neg, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg]
    rw [hprod]
    dsimp only [c, d]
    rw [show -2 * p / (reducedRatEq p) ^ 2 = -(2 * p / (reducedRatEq p) ^ 2) by ring,
      map_neg, neg_mul]
    ring
  have hsep : (Matrix.clarkCompanion (reducedRatLinCoeff p 1)).charpoly.Separable := by
    rw [hpoly_eq]
    exact (Polynomial.separable_X_sub_C).mul (Polynomial.separable_X_sub_C)
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr hr_ne)))
  have hdist : ∀ z₁ z₂ : ℂ,
      Polynomial.aeval z₁ (Matrix.clarkCompanion (reducedRatLinCoeff p 1)).charpoly = 0 →
      Polynomial.aeval z₂ (Matrix.clarkCompanion (reducedRatLinCoeff p 1)).charpoly = 0 →
      z₁ ≠ z₂ → ‖z₁‖ ≠ ‖z₂‖ := by
    have hrootC : ∀ z : ℂ,
        Polynomial.aeval z (Matrix.clarkCompanion (reducedRatLinCoeff p 1)).charpoly = 0 →
        z = (r₁ : ℂ) ∨ z = (r₂ : ℂ) := by
      intro z hz
      rw [hpoly_eq, map_mul, map_sub, map_sub, Polynomial.aeval_X,
        Polynomial.aeval_C, Polynomial.aeval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
      exact hz
    have hnorm_ne : ‖(r₁ : ℂ)‖ ≠ ‖(r₂ : ℂ)‖ := by
      simp only [Complex.norm_real, Real.norm_eq_abs]
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
      have hr1_abs : |r₁| ≤ (-c + s) / 2 ∨ |r₁| = (c - s) / 2 := by
        rcases le_or_gt 0 r₁ with h1 | h1
        · exact Or.inl (abs_of_nonneg h1).le
        · exact Or.inr (by rw [abs_of_neg h1]; dsimp only [r₁]; ring)
      have hr2_abs : |r₂| = (c + s) / 2 := by
        rw [abs_of_neg (by dsimp only [r₂]; linarith)]
        dsimp only [r₂]; ring
      rw [hr2_abs]
      rcases hr1_abs with h1 | h1 <;> linarith
    intro z₁ z₂ hz₁ hz₂ hne
    rcases hrootC z₁ hz₁ with rfl | rfl <;> rcases hrootC z₂ hz₂ with rfl | rfl
    · exact absurd rfl hne
    · exact hnorm_ne
    · exact hnorm_ne.symm
    · exact absurd rfl hne
  exact hy.poincare_abs_err_ratio_of_distinct_moduli hp le_rfl
    (hy.tendsto_reducedRatEq_of_le_half hp hp12 le_rfl) hnot hsep hdist

end TheoremThirteen

end Papers.arxiv_2112_09983
