module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei D. Polyanin, Vsevolod G. Sorokin,
   "Exact Solutions and Reductions of Nonlinear Diffusion PDEs of Pantograph Type",
   arXiv:2103.01666 (v1), https://arxiv.org/abs/2103.01666. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01666.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Section 3 (Part 1): Solutions of Pantograph PDEs with `w = u(x, qt)` (Equations 12–19)

Formalizes the exact functional separable, additive separable, and multiplicative separable
solutions of nonlinear pantograph-type diffusion PDEs containing `u = u(x, t)` and
`w = u(x, qt)` from Section 3 (`s:3`, Equations 12–19 and their `w = u(x, η(t))` remarks)
of `arXiv:2103.01666v1`.

## Main declarations

- `eq12_general`, `eq12`: quadratic-in-`x` exponential ansatz for logarithmic nonlinearity.
- `eq13_case1_general`, `eq13_case1`, `eq13_case2_general`, `eq13_case2`,
  `eq13_case2_exp_pos_general`, `eq13_case2_exp_pos`, `eq13_case2_exp_neg_general`,
  `eq13_case2_exp_neg`: trigonometric, hyperbolic, and `A = ±B` exponential ansätze.
- `eq14`: quadratic additive separable solution for `u_t = a u_{xx} + f(u - w)`.
- `eq15_case1_general`, `eq15_case1`, `eq15_case2_general`, `eq15_case2`: hyperbolic and
  trigonometric additive separable solutions for linear-plus-arbitrary reaction.
- `eq16_case1`, `eq16_case2`, `eq16_case3`: multiplicative separable solutions for `u f(w/u)`.
- `eq17_general`, `eq17`, `eq17_particular_phi_ode`, `eq17_particular_general`, `eq17_particular`:
  multiplicative separable reduction and explicit Gaussian spatial profile.
- `eq18_general`, `eq18`: power-law diffusion `a (u^k u_x)_x + u f(w/u)` reduction.
- `eq19_case1_general`, `eq19_case1`, `eq19_case2_general`, `eq19_case2`,
  `eq19_case3_general`, `eq19_case3`: power-law diffusion with `b u^{k+1}` source (`1°`–`3°`).
- Non-vacuity witnesses (`eq12_nonvacuity`, `eq15_nonvacuity`, `eq17_particular_nonvacuity`).

## Source correspondence

- `arXiv:2103.01666v1`, Section 3 (`s:3`, lines 553–784): Equations 12–19 and Remarks.

## Formalization notes

None for Equations 12–19 (in Equation 16 `3°`, the source prose mentions `λ` redundantly, and
in Equation 19 `1°`–`2°` positivity `0 < a` is assumed tacitly for the square root).
-/

public section

namespace Papers.arxiv_2103_01666

open Filter Topology

private lemma div_pos_of_mul_pos' {a b : ℝ} (h : 0 < a * b) : 0 < b / a := by
  rcases mul_pos_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact div_pos hb ha
  · exact div_pos_of_neg_of_neg hb ha

/-! ### Equation 12 (`eq:004`) and its `η(t)` generalization -/

/-- Quadratic-in-`x` exponential reduction for the logarithmic pantograph PDE with arbitrary
time map `η`. -/
theorem eq12_general {a b c d : ℝ} {η psi2 psi1 psi0 : ℝ → ℝ} {x t : ℝ}
    (hpsi2 : DifferentiableAt ℝ psi2 t) (hpsi1 : DifferentiableAt ℝ psi1 t)
    (hpsi0 : DifferentiableAt ℝ psi0 t)
    (hode2 : deriv psi2 t = 4 * a * (psi2 t) ^ 2 + b * psi2 t + c * psi2 (η t))
    (hode1 : deriv psi1 t = 4 * a * psi1 t * psi2 t + b * psi1 t + c * psi1 (η t))
    (hode0 : deriv psi0 t =
      a * ((psi1 t) ^ 2 + 2 * psi2 t) + b * psi0 t + c * psi0 (η t) + d) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (psi2 t' * x' ^ 2 + psi1 t' * x' + psi0 t')
    partialT u x t = a * partialXX u x t +
      u x t * (b * Real.log (u x t) + c * Real.log (u x (η t)) + d) := by
  intro u
  let P : ℝ → ℝ → ℝ := fun x' t' ↦ psi2 t' * x' ^ 2 + psi1 t' * x' + psi0 t'
  let Px : ℝ → ℝ → ℝ := fun x' t' ↦ 2 * psi2 t' * x' + psi1 t'
  have hPt : HasDerivAt (fun t' ↦ P x t')
      (deriv psi2 t * x ^ 2 + deriv psi1 t * x + deriv psi0 t) t :=
    ((hpsi2.hasDerivAt.mul_const (x ^ 2)).add (hpsi1.hasDerivAt.mul_const x)).add
      hpsi0.hasDerivAt
  have hPx : ∀ᶠ x' in 𝓝 x, HasDerivAt (fun x'' ↦ P x'' t) (Px x' t) x' := by
    refine Eventually.of_forall fun x' ↦ ?_
    have hx2 := (hasDerivAt_pow 2 x').const_mul (psi2 t)
    have hx1 := (hasDerivAt_id x').const_mul (psi1 t)
    exact ((hx2.add hx1).add_const (psi0 t)).congr_deriv (by dsimp [Px]; ring)
  have hPxx : HasDerivAt (fun x' ↦ Px x' t) (2 * psi2 t) x :=
    (((hasDerivAt_id x).const_mul (2 * psi2 t)).add_const (psi1 t)).congr_deriv (by ring)
  rw [partialT_exp_comp hPt, partialXX_exp_comp hPx hPxx, hode2, hode1, hode0]
  dsimp [u, Px]
  rw [Real.log_exp, Real.log_exp]
  ring

/-- Quadratic-in-`x` exponential solution of the logarithmic pantograph PDE with `w = u(x, qt)`.
-/
theorem eq12 {a b c d q : ℝ} {psi2 psi1 psi0 : ℝ → ℝ} {x t : ℝ}
    (hpsi2 : DifferentiableAt ℝ psi2 t) (hpsi1 : DifferentiableAt ℝ psi1 t)
    (hpsi0 : DifferentiableAt ℝ psi0 t)
    (hode2 : deriv psi2 t = 4 * a * (psi2 t) ^ 2 + b * psi2 t + c * psi2 (q * t))
    (hode1 : deriv psi1 t = 4 * a * psi1 t * psi2 t + b * psi1 t + c * psi1 (q * t))
    (hode0 : deriv psi0 t =
      a * ((psi1 t) ^ 2 + 2 * psi2 t) + b * psi0 t + c * psi0 (q * t) + d) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (psi2 t' * x' ^ 2 + psi1 t' * x' + psi0 t')
    partialT u x t = a * partialXX u x t +
      u x t * (b * Real.log (u x t) + c * Real.log (u x (q * t)) + d) :=
  eq12_general hpsi2 hpsi1 hpsi0 hode2 hode1 hode0

/-! ### Equation 13 (`eq:005`) and its `A = ±B` and `η(t)` generalizations -/

private theorem eq13_exp_aux {a b c d s c1 k2 K : ℝ} {eta phi psi1 psi2 : ℝ → ℝ} {x t : ℝ}
    (hac : a * c1 = -b) (hak : a * k2 = b * K)
    (hphi_diff : ∀ x', HasDerivAt phi (deriv phi x') x')
    (hphi_dd : HasDerivAt (deriv phi) (c1 * phi x) x)
    (hinv : (deriv phi x) ^ 2 = k2 + c1 * (phi x) ^ 2)
    (hpsi1 : DifferentiableAt ℝ psi1 t) (hpsi2 : DifferentiableAt ℝ psi2 t)
    (hode1 : deriv psi1 t = 2 * b * psi1 t * psi2 t + (c - b) * psi1 t + d * psi1 (eta t))
    (hode2 : deriv psi2 t =
      b * K * (psi1 t) ^ 2 + b * (psi2 t) ^ 2 + c * psi2 t + d * psi2 (eta t) + s) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (psi1 t' * phi x' + psi2 t')
    partialT u x t = a * partialXX u x t + u x t *
      (b * (Real.log (u x t)) ^ 2 + c * Real.log (u x t) + d * Real.log (u x (eta t)) + s) := by
  intro u
  let P : ℝ → ℝ → ℝ := fun x' t' ↦ psi1 t' * phi x' + psi2 t'
  let Px : ℝ → ℝ → ℝ := fun x' t' ↦ psi1 t' * deriv phi x'
  have hPt : HasDerivAt (fun t' ↦ P x t') (deriv psi1 t * phi x + deriv psi2 t) t :=
    (hpsi1.hasDerivAt.mul_const (phi x)).add hpsi2.hasDerivAt
  have hPx : ∀ᶠ x' in 𝓝 x, HasDerivAt (fun x'' ↦ P x'' t) (Px x' t) x' :=
    Eventually.of_forall fun x' ↦ ((hphi_diff x').const_mul (psi1 t)).add_const (psi2 t)
  have hPxx : HasDerivAt (fun x' ↦ Px x' t) (psi1 t * (c1 * phi x)) x :=
    hphi_dd.const_mul (psi1 t)
  rw [partialT_exp_comp hPt, partialXX_exp_comp hPx hPxx, hode1, hode2]
  dsimp [u, Px]
  rw [Real.log_exp, Real.log_exp, mul_pow, hinv]
  linear_combination Real.exp (psi1 t * phi x + psi2 t) *
    (-(psi1 t * phi x + psi1 t ^ 2 * phi x ^ 2) * hac - psi1 t ^ 2 * hak)

/-- Trigonometric functional separable reduction (`ab > 0`) for the quadratic-logarithmic
pantograph PDE with arbitrary time map `η`. -/
theorem eq13_case1_general {a b c d s A B : ℝ} {η psi1 psi2 : ℝ → ℝ} {x t : ℝ} (hab : 0 < a * b)
    (hpsi1 : DifferentiableAt ℝ psi1 t) (hpsi2 : DifferentiableAt ℝ psi2 t)
    (hode1 : deriv psi1 t = 2 * b * psi1 t * psi2 t + (c - b) * psi1 t + d * psi1 (η t))
    (hode2 : deriv psi2 t = b * (A ^ 2 + B ^ 2) * (psi1 t) ^ 2 + b * (psi2 t) ^ 2 +
      c * psi2 t + d * psi2 (η t) + s) :
    let lam := Real.sqrt (b / a)
    let phi := trigBasis A B lam
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (psi1 t' * phi x' + psi2 t')
    partialT u x t = a * partialXX u x t + u x t *
      (b * (Real.log (u x t)) ^ 2 + c * Real.log (u x t) + d * Real.log (u x (η t)) + s) := by
  intro lam phi u
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab.ne'
  have hlam : a * lam ^ 2 = b := by
    dsimp [lam]; rw [Real.sq_sqrt (div_pos_of_mul_pos' hab).le, mul_div_cancel₀ _ ha0]
  have hdiff : ∀ x', HasDerivAt phi (deriv phi x') x' := fun x' ↦
    (hasDerivAt_trigBasis A B lam x').differentiableAt.hasDerivAt
  have hinv : (deriv phi x) ^ 2 = lam ^ 2 * (A ^ 2 + B ^ 2) + -(lam ^ 2) * (phi x) ^ 2 := by
    linarith [deriv_trigBasis_sq_add A B lam x]
  exact eq13_exp_aux (by linarith) (by linear_combination (A ^ 2 + B ^ 2) * hlam) hdiff
    (hasDerivAt_deriv_trigBasis A B lam x) hinv hpsi1 hpsi2 hode1 hode2

/-- Trigonometric functional separable solution (`ab > 0`) for `w = u(x, qt)`. -/
theorem eq13_case1 {a b c d s A B q : ℝ} {psi1 psi2 : ℝ → ℝ} {x t : ℝ} (hab : 0 < a * b)
    (hpsi1 : DifferentiableAt ℝ psi1 t) (hpsi2 : DifferentiableAt ℝ psi2 t)
    (hode1 : deriv psi1 t = 2 * b * psi1 t * psi2 t + (c - b) * psi1 t + d * psi1 (q * t))
    (hode2 : deriv psi2 t = b * (A ^ 2 + B ^ 2) * (psi1 t) ^ 2 + b * (psi2 t) ^ 2 +
      c * psi2 t + d * psi2 (q * t) + s) :
    let lam := Real.sqrt (b / a)
    let phi := trigBasis A B lam
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (psi1 t' * phi x' + psi2 t')
    partialT u x t = a * partialXX u x t + u x t *
      (b * (Real.log (u x t)) ^ 2 + c * Real.log (u x t) + d * Real.log (u x (q * t)) + s) :=
  eq13_case1_general hab hpsi1 hpsi2 hode1 hode2

/-- Hyperbolic functional separable reduction (`ab < 0`) for the quadratic-logarithmic
pantograph PDE with arbitrary time map `η`. -/
theorem eq13_case2_general {a b c d s A B : ℝ} {η psi1 psi2 : ℝ → ℝ} {x t : ℝ} (hab : a * b < 0)
    (hpsi1 : DifferentiableAt ℝ psi1 t) (hpsi2 : DifferentiableAt ℝ psi2 t)
    (hode1 : deriv psi1 t = 2 * b * psi1 t * psi2 t + (c - b) * psi1 t + d * psi1 (η t))
    (hode2 : deriv psi2 t = b * (A ^ 2 - B ^ 2) * (psi1 t) ^ 2 + b * (psi2 t) ^ 2 +
      c * psi2 t + d * psi2 (η t) + s) :
    let lam := Real.sqrt (-b / a)
    let phi := hypBasis A B lam
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (psi1 t' * phi x' + psi2 t')
    partialT u x t = a * partialXX u x t + u x t *
      (b * (Real.log (u x t)) ^ 2 + c * Real.log (u x t) + d * Real.log (u x (η t)) + s) := by
  intro lam phi u
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab.ne
  have hlam : a * lam ^ 2 = -b := by
    dsimp [lam]; rw [Real.sq_sqrt (div_pos_of_mul_pos' (by linarith)).le, mul_div_cancel₀ _ ha0]
  have hdiff : ∀ x', HasDerivAt phi (deriv phi x') x' := fun x' ↦
    (hasDerivAt_hypBasis A B lam x').differentiableAt.hasDerivAt
  have hinv : (deriv phi x) ^ 2 = lam ^ 2 * (B ^ 2 - A ^ 2) + lam ^ 2 * (phi x) ^ 2 := by
    linarith [deriv_hypBasis_sq_sub A B lam x]
  exact eq13_exp_aux hlam (by linear_combination (B ^ 2 - A ^ 2) * hlam) hdiff
    (hasDerivAt_deriv_hypBasis A B lam x) hinv hpsi1 hpsi2 hode1 hode2

/-- Hyperbolic functional separable solution (`ab < 0`) for `w = u(x, qt)`. -/
theorem eq13_case2 {a b c d s A B q : ℝ} {psi1 psi2 : ℝ → ℝ} {x t : ℝ} (hab : a * b < 0)
    (hpsi1 : DifferentiableAt ℝ psi1 t) (hpsi2 : DifferentiableAt ℝ psi2 t)
    (hode1 : deriv psi1 t = 2 * b * psi1 t * psi2 t + (c - b) * psi1 t + d * psi1 (q * t))
    (hode2 : deriv psi2 t = b * (A ^ 2 - B ^ 2) * (psi1 t) ^ 2 + b * (psi2 t) ^ 2 +
      c * psi2 t + d * psi2 (q * t) + s) :
    let lam := Real.sqrt (-b / a)
    let phi := hypBasis A B lam
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (psi1 t' * phi x' + psi2 t')
    partialT u x t = a * partialXX u x t + u x t *
      (b * (Real.log (u x t)) ^ 2 + c * Real.log (u x t) + d * Real.log (u x (q * t)) + s) :=
  eq13_case2_general hab hpsi1 hpsi2 hode1 hode2

/-- Specialization `hypBasis A A lam x = A * Real.exp (lam * x)`. -/
theorem hypBasis_same (A lam x : ℝ) : hypBasis A A lam x = A * Real.exp (lam * x) := by
  rw [hypBasis_apply, ← mul_add, Real.cosh_add_sinh]

/-- Specialization `hypBasis A (-A) lam x = A * Real.exp (-lam * x)`. -/
theorem hypBasis_neg (A lam x : ℝ) : hypBasis A (-A) lam x = A * Real.exp (-lam * x) := by
  rw [hypBasis_apply, neg_mul, ← sub_eq_add_neg, ← mul_sub, Real.cosh_sub_sinh, neg_mul]

/-- Decoupled `A = B` exponential specialization (`φ(x) = A exp(λ x)`) of the hyperbolic case
with arbitrary time map `η`, where `ψ₂` is independent of `ψ₁`. -/
theorem eq13_case2_exp_pos_general {a b c d s A : ℝ} {η psi1 psi2 : ℝ → ℝ} {x t : ℝ}
    (hab : a * b < 0) (hpsi1 : DifferentiableAt ℝ psi1 t) (hpsi2 : DifferentiableAt ℝ psi2 t)
    (hode1 : deriv psi1 t = 2 * b * psi1 t * psi2 t + (c - b) * psi1 t + d * psi1 (η t))
    (hode2 : deriv psi2 t = b * (psi2 t) ^ 2 + c * psi2 t + d * psi2 (η t) + s) :
    let lam := Real.sqrt (-b / a)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (psi1 t' * (A * Real.exp (lam * x')) + psi2 t')
    partialT u x t = a * partialXX u x t + u x t *
      (b * (Real.log (u x t)) ^ 2 + c * Real.log (u x t) + d * Real.log (u x (η t)) + s) := by
  intro lam u
  rw [show u = fun x' t' ↦ Real.exp (psi1 t' * hypBasis A A lam x' + psi2 t') from by
    ext x' t'; rw [hypBasis_same]]
  exact eq13_case2_general hab hpsi1 hpsi2 hode1 (by simpa [sub_self] using hode2)

/-- Decoupled `A = B` exponential specialization (`φ(x) = A exp(λ x)`) for `w = u(x, qt)`. -/
theorem eq13_case2_exp_pos {a b c d s A q : ℝ} {psi1 psi2 : ℝ → ℝ} {x t : ℝ}
    (hab : a * b < 0) (hpsi1 : DifferentiableAt ℝ psi1 t) (hpsi2 : DifferentiableAt ℝ psi2 t)
    (hode1 : deriv psi1 t = 2 * b * psi1 t * psi2 t + (c - b) * psi1 t + d * psi1 (q * t))
    (hode2 : deriv psi2 t = b * (psi2 t) ^ 2 + c * psi2 t + d * psi2 (q * t) + s) :
    let lam := Real.sqrt (-b / a)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (psi1 t' * (A * Real.exp (lam * x')) + psi2 t')
    partialT u x t = a * partialXX u x t + u x t *
      (b * (Real.log (u x t)) ^ 2 + c * Real.log (u x t) + d * Real.log (u x (q * t)) + s) :=
  eq13_case2_exp_pos_general hab hpsi1 hpsi2 hode1 hode2

/-- Decoupled `A = -B` exponential specialization (`φ(x) = A exp(-λ x)`) of the hyperbolic case
with arbitrary time map `η`, where `ψ₂` is independent of `ψ₁`. -/
theorem eq13_case2_exp_neg_general {a b c d s A : ℝ} {η psi1 psi2 : ℝ → ℝ} {x t : ℝ}
    (hab : a * b < 0) (hpsi1 : DifferentiableAt ℝ psi1 t) (hpsi2 : DifferentiableAt ℝ psi2 t)
    (hode1 : deriv psi1 t = 2 * b * psi1 t * psi2 t + (c - b) * psi1 t + d * psi1 (η t))
    (hode2 : deriv psi2 t = b * (psi2 t) ^ 2 + c * psi2 t + d * psi2 (η t) + s) :
    let lam := Real.sqrt (-b / a)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (psi1 t' * (A * Real.exp (-lam * x')) + psi2 t')
    partialT u x t = a * partialXX u x t + u x t *
      (b * (Real.log (u x t)) ^ 2 + c * Real.log (u x t) + d * Real.log (u x (η t)) + s) := by
  intro lam u
  rw [show u = fun x' t' ↦ Real.exp (psi1 t' * hypBasis A (-A) lam x' + psi2 t') from by
    ext x' t'; rw [hypBasis_neg]]
  exact eq13_case2_general hab hpsi1 hpsi2 hode1 (by simpa [neg_sq, sub_self] using hode2)

/-- Decoupled `A = -B` exponential specialization (`φ(x) = A exp(-λ x)`) for `w = u(x, qt)`. -/
theorem eq13_case2_exp_neg {a b c d s A q : ℝ} {psi1 psi2 : ℝ → ℝ} {x t : ℝ}
    (hab : a * b < 0) (hpsi1 : DifferentiableAt ℝ psi1 t) (hpsi2 : DifferentiableAt ℝ psi2 t)
    (hode1 : deriv psi1 t = 2 * b * psi1 t * psi2 t + (c - b) * psi1 t + d * psi1 (q * t))
    (hode2 : deriv psi2 t = b * (psi2 t) ^ 2 + c * psi2 t + d * psi2 (q * t) + s) :
    let lam := Real.sqrt (-b / a)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (psi1 t' * (A * Real.exp (-lam * x')) + psi2 t')
    partialT u x t = a * partialXX u x t + u x t *
      (b * (Real.log (u x t)) ^ 2 + c * Real.log (u x t) + d * Real.log (u x (q * t)) + s) :=
  eq13_case2_exp_neg_general hab hpsi1 hpsi2 hode1 hode2

/-! ### Equation 14: quadratic additive separable solution -/

/-- Quadratic additive separable solution for `u_t = a u_{xx} + f(u - w)` with `w = u(x, qt)`.
-/
theorem eq14 {a C1 C2 q : ℝ} {f psi : ℝ → ℝ} {x t : ℝ}
    (hpsi : DifferentiableAt ℝ psi t)
    (hode : deriv psi t = 2 * a * C1 + f (psi t - psi (q * t))) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ C1 * x' ^ 2 + C2 * x' + psi t'
    partialT u x t = a * partialXX u x t + f (u x t - u x (q * t)) := by
  intro u
  have hphi_diff : Differentiable ℝ (fun x' ↦ C1 * x' ^ 2 + C2 * x') := by fun_prop
  have hphi' : HasDerivAt (deriv (fun x' ↦ C1 * x' ^ 2 + C2 * x')) (2 * C1) x := by
    have heq : deriv (fun x' ↦ C1 * x' ^ 2 + C2 * x') = fun x' ↦ 2 * C1 * x' + C2 := by
      ext x'
      have h1 := (hasDerivAt_pow 2 x').const_mul C1
      have h2 := (hasDerivAt_id x').const_mul C2
      exact ((h1.add h2).congr_deriv (by norm_num; ring)).deriv
    rw [heq]
    exact (((hasDerivAt_id x).const_mul (2 * C1)).add_const C2).congr_deriv (by ring)
  have huxx : partialXX u x t = 2 * C1 := by
    rw [partialXX_add_sep hphi_diff hphi'.differentiableAt, hphi'.deriv]
  rw [partialT_add_sep hpsi, huxx, show u x t - u x (q * t) = psi t - psi (q * t) by
    dsimp [u]; ring, hode]
  ring

/-! ### Equation 15 (`eq:006`, `eq:006:1`) and its `η(t)` generalization -/

private theorem eq15_add_aux {a b c1 : ℝ} {f η phi psi : ℝ → ℝ} {x t : ℝ}
    (hac : a * c1 = -b) (hphi_diff : Differentiable ℝ phi)
    (hphi'' : HasDerivAt (deriv phi) (c1 * phi x) x)
    (hpsi : DifferentiableAt ℝ psi t) (hode : deriv psi t = b * psi t + f (psi t - psi (η t))) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ phi x' + psi t'
    partialT u x t = a * partialXX u x t + b * u x t + f (u x t - u x (η t)) := by
  intro u
  have huxx : partialXX u x t = c1 * phi x := by
    rw [partialXX_add_sep hphi_diff hphi''.differentiableAt, hphi''.deriv]
  rw [partialT_add_sep hpsi, huxx, show u x t - u x (η t) = psi t - psi (η t) by dsimp [u]; ring,
    hode]
  dsimp [u]
  linear_combination -(phi x * hac)

/-- Hyperbolic additive separable reduction (`ab < 0`) for `u_t = a u_{xx} + b u + f(u - w)`
with arbitrary time map `η`. -/
theorem eq15_case1_general {a b A B : ℝ} {f η psi : ℝ → ℝ} {x t : ℝ} (hab : a * b < 0)
    (hpsi : DifferentiableAt ℝ psi t) (hode : deriv psi t = b * psi t + f (psi t - psi (η t))) :
    let lam := Real.sqrt (-b / a)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ hypBasis A B lam x' + psi t'
    partialT u x t = a * partialXX u x t + b * u x t + f (u x t - u x (η t)) := by
  intro lam u
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab.ne
  have hac : a * lam ^ 2 = -b := by
    dsimp [lam]; rw [Real.sq_sqrt (div_pos_of_mul_pos' (by linarith)).le, mul_div_cancel₀ _ ha0]
  have hdiff : Differentiable ℝ (hypBasis A B lam) := fun x' ↦
    (hasDerivAt_hypBasis A B lam x').differentiableAt
  exact eq15_add_aux hac hdiff (hasDerivAt_deriv_hypBasis A B lam x) hpsi hode

/-- Hyperbolic additive separable solution (`ab < 0`) for `w = u(x, qt)`. -/
theorem eq15_case1 {a b A B q : ℝ} {f psi : ℝ → ℝ} {x t : ℝ} (hab : a * b < 0)
    (hpsi : DifferentiableAt ℝ psi t) (hode : deriv psi t = b * psi t + f (psi t - psi (q * t))) :
    let lam := Real.sqrt (-b / a)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ hypBasis A B lam x' + psi t'
    partialT u x t = a * partialXX u x t + b * u x t + f (u x t - u x (q * t)) :=
  eq15_case1_general hab hpsi hode

/-- Trigonometric additive separable reduction (`ab > 0`) for `u_t = a u_{xx} + b u + f(u - w)`
with arbitrary time map `η`. -/
theorem eq15_case2_general {a b A B : ℝ} {f η psi : ℝ → ℝ} {x t : ℝ} (hab : 0 < a * b)
    (hpsi : DifferentiableAt ℝ psi t) (hode : deriv psi t = b * psi t + f (psi t - psi (η t))) :
    let lam := Real.sqrt (b / a)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ trigBasis A B lam x' + psi t'
    partialT u x t = a * partialXX u x t + b * u x t + f (u x t - u x (η t)) := by
  intro lam u
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab.ne'
  have hac : a * (-(lam ^ 2)) = -b := by
    dsimp [lam]; rw [Real.sq_sqrt (div_pos_of_mul_pos' hab).le, mul_neg, mul_div_cancel₀ _ ha0]
  have hdiff : Differentiable ℝ (trigBasis A B lam) := fun x' ↦
    (hasDerivAt_trigBasis A B lam x').differentiableAt
  exact eq15_add_aux hac hdiff (hasDerivAt_deriv_trigBasis A B lam x) hpsi hode

/-- Trigonometric additive separable solution (`ab > 0`) for `w = u(x, qt)`. -/
theorem eq15_case2 {a b A B q : ℝ} {f psi : ℝ → ℝ} {x t : ℝ} (hab : 0 < a * b)
    (hpsi : DifferentiableAt ℝ psi t) (hode : deriv psi t = b * psi t + f (psi t - psi (q * t))) :
    let lam := Real.sqrt (b / a)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ trigBasis A B lam x' + psi t'
    partialT u x t = a * partialXX u x t + b * u x t + f (u x t - u x (q * t)) :=
  eq15_case2_general hab hpsi hode

/-! ### Equation 16: multiplicative separable solutions for `u_t = a u_{xx} + u f(w/u)` -/

private theorem eq16_mul_aux {a c q : ℝ} {f phi psi : ℝ → ℝ} {x t : ℝ}
    (hphi0 : phi x ≠ 0) (hpsi0 : psi t ≠ 0) (hphi_diff : Differentiable ℝ phi)
    (hphi'' : HasDerivAt (deriv phi) (c * phi x) x) (hpsi : DifferentiableAt ℝ psi t)
    (hode : deriv psi t = a * c * psi t + psi t * f (psi (q * t) / psi t)) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ phi x' * psi t'
    partialT u x t = a * partialXX u x t + u x t * f (u x (q * t) / u x t) := by
  intro u
  have huxx : partialXX u x t = c * phi x * psi t := by
    rw [partialXX_mul_sep hphi_diff hphi''.differentiableAt, hphi''.deriv]
  have hu_ne : u x t ≠ 0 := mul_ne_zero hphi0 hpsi0
  rw [partialT_mul_sep hpsi, huxx, show u x (q * t) / u x t = psi (q * t) / psi t from
    mul_div_mul_left _ _ hphi0, hode]
  dsimp [u]; ring

/-- Hyperbolic multiplicative separable solution (`1°`) for `u_t = a u_{xx} + u f(w/u)`. -/
theorem eq16_case1 {a A B lam q : ℝ} {f psi : ℝ → ℝ} {x t : ℝ}
    (hphi0 : hypBasis A B lam x ≠ 0) (hpsi0 : psi t ≠ 0) (hpsi : DifferentiableAt ℝ psi t)
    (hode : deriv psi t = a * lam ^ 2 * psi t + psi t * f (psi (q * t) / psi t)) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ hypBasis A B lam x' * psi t'
    partialT u x t = a * partialXX u x t + u x t * f (u x (q * t) / u x t) :=
  eq16_mul_aux hphi0 hpsi0 (fun x' ↦ (hasDerivAt_hypBasis A B lam x').differentiableAt)
    (hasDerivAt_deriv_hypBasis A B lam x) hpsi hode

/-- Trigonometric multiplicative separable solution (`2°`) for `u_t = a u_{xx} + u f(w/u)`. -/
theorem eq16_case2 {a A B lam q : ℝ} {f psi : ℝ → ℝ} {x t : ℝ}
    (hphi0 : trigBasis A B lam x ≠ 0) (hpsi0 : psi t ≠ 0) (hpsi : DifferentiableAt ℝ psi t)
    (hode : deriv psi t = -a * lam ^ 2 * psi t + psi t * f (psi (q * t) / psi t)) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ trigBasis A B lam x' * psi t'
    partialT u x t = a * partialXX u x t + u x t * f (u x (q * t) / u x t) :=
  eq16_mul_aux hphi0 hpsi0 (fun x' ↦ (hasDerivAt_trigBasis A B lam x').differentiableAt)
    (hasDerivAt_deriv_trigBasis A B lam x) hpsi (by simpa [mul_neg] using hode)

/-- Degenerate linear multiplicative separable solution (`3°`) for `u_t = a u_{xx} + u f(w/u)`.
-/
theorem eq16_case3 {a A B q : ℝ} {f psi : ℝ → ℝ} {x t : ℝ}
    (hphi0 : A * x + B ≠ 0) (hpsi0 : psi t ≠ 0) (hpsi : DifferentiableAt ℝ psi t)
    (hode : deriv psi t = psi t * f (psi (q * t) / psi t)) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ (A * x' + B) * psi t'
    partialT u x t = a * partialXX u x t + u x t * f (u x (q * t) / u x t) := by
  have hphi'' : HasDerivAt (deriv (fun x' ↦ A * x' + B)) 0 x := by
    have heq : deriv (fun x' ↦ A * x' + B) = fun _ ↦ A := by
      ext x'; exact (((hasDerivAt_id x').const_mul A).add_const B).congr_deriv (by ring) |>.deriv
    rw [heq]; exact hasDerivAt_const x A
  exact eq16_mul_aux (c := 0) hphi0 hpsi0 (by fun_prop) (by simpa [zero_mul] using hphi'') hpsi
    (by simpa [mul_zero, zero_mul, zero_add] using hode)

/-! ### Equation 17 (`eq:007*`, `eq:008`): general reduction, particular `φ`, and `η(t)` remark -/

/-- Multiplicative separable reduction for `u_t = a u_{xx} + b u ln u + u f(w/u)` with
arbitrary time map `η`. -/
theorem eq17_general {a b C1 : ℝ} {f η phi psi : ℝ → ℝ} {x t : ℝ}
    (hphi_pos : 0 < phi x) (hpsi_pos : 0 < psi t) (hphi : Differentiable ℝ phi)
    (hphi' : DifferentiableAt ℝ (deriv phi) x) (hpsi : DifferentiableAt ℝ psi t)
    (hode1 : a * deriv (deriv phi) x = C1 * phi x - b * phi x * Real.log (phi x))
    (hode2 : deriv psi t =
      C1 * psi t + psi t * f (psi (η t) / psi t) + b * psi t * Real.log (psi t)) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ phi x' * psi t'
    partialT u x t = a * partialXX u x t +
      b * u x t * Real.log (u x t) + u x t * f (u x (η t) / u x t) := by
  intro u
  have hlog : Real.log (u x t) = Real.log (phi x) + Real.log (psi t) :=
    Real.log_mul hphi_pos.ne' hpsi_pos.ne'
  rw [partialT_mul_sep hpsi, partialXX_mul_sep hphi hphi', hlog,
    show u x (η t) / u x t = psi (η t) / psi t from mul_div_mul_left _ _ hphi_pos.ne', hode2]
  have h1 : a * (deriv (deriv phi) x * psi t) =
      (C1 * phi x - b * phi x * Real.log (phi x)) * psi t := by rw [← mul_assoc, hode1]
  rw [h1]; dsimp [u]; ring

/-- Multiplicative separable solution for `u_t = a u_{xx} + b u ln u + u f(w/u)` with
`w = u(x, qt)`. -/
theorem eq17 {a b C1 q : ℝ} {f phi psi : ℝ → ℝ} {x t : ℝ}
    (hphi_pos : 0 < phi x) (hpsi_pos : 0 < psi t) (hphi : Differentiable ℝ phi)
    (hphi' : DifferentiableAt ℝ (deriv phi) x) (hpsi : DifferentiableAt ℝ psi t)
    (hode1 : a * deriv (deriv phi) x = C1 * phi x - b * phi x * Real.log (phi x))
    (hode2 : deriv psi t =
      C1 * psi t + psi t * f (psi (q * t) / psi t) + b * psi t * Real.log (psi t)) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ phi x' * psi t'
    partialT u x t = a * partialXX u x t +
      b * u x t * Real.log (u x t) + u x t * f (u x (q * t) / u x t) :=
  eq17_general hphi_pos hpsi_pos hphi hphi' hpsi hode1 hode2

private lemma eq17_particular_phi_deriv {a b C1 C2 : ℝ} :
    let phi : ℝ → ℝ := fun x' ↦ Real.exp (-(b / (4 * a)) * (x' + C2) ^ 2 + C1 / b + 1 / 2)
    deriv phi = fun x' ↦ phi x' * (-(b / (2 * a)) * (x' + C2)) := by
  intro phi; ext x'
  have hsq : HasDerivAt (fun x'' ↦ (x'' + C2) ^ 2) (2 * (x' + C2) ^ 1 * 1) x' :=
    ((hasDerivAt_id x').add_const C2).pow 2
  have hg : HasDerivAt (fun x'' ↦ -(b / (4 * a)) * (x'' + C2) ^ 2 + C1 / b + 1 / 2)
      (-(b / (2 * a)) * (x' + C2)) x' := by
    simpa [add_assoc] using
      (((hsq.const_mul (-(b / (4 * a)))).add_const (C1 / b)).add_const (1 / 2)).congr_deriv
        (by ring)
  exact hg.exp.deriv

/-- Particular Gaussian-type solution `φ` of the spatial ODE `a φ'' = C₁ φ - b φ ln φ`. -/
theorem eq17_particular_phi_ode {a b C1 C2 : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (x : ℝ) :
    let phi : ℝ → ℝ := fun x' ↦ Real.exp (-(b / (4 * a)) * (x' + C2) ^ 2 + C1 / b + 1 / 2)
    a * deriv (deriv phi) x = C1 * phi x - b * phi x * Real.log (phi x) := by
  intro phi
  have hphi' : deriv phi = fun x' ↦ phi x' * (-(b / (2 * a)) * (x' + C2)) :=
    eq17_particular_phi_deriv
  have hphi_at : HasDerivAt phi (phi x * (-(b / (2 * a)) * (x + C2))) x := by
    have hdiff : DifferentiableAt ℝ phi x :=
      (show DifferentiableAt ℝ (fun x'' ↦ -(b / (4 * a)) * (x'' + C2) ^ 2 + C1 / b + 1 / 2) x by
        fun_prop).exp
    rw [← congrFun hphi' x]; exact hdiff.hasDerivAt
  have hlin : HasDerivAt (fun x' ↦ -(b / (2 * a)) * (x' + C2)) (-(b / (2 * a))) x :=
    (((hasDerivAt_id x).add_const C2).const_mul (-(b / (2 * a)))).congr_deriv (by ring)
  have hphi'' : HasDerivAt (deriv phi) (phi x * (-(b / (2 * a)) * (x + C2)) *
      (-(b / (2 * a)) * (x + C2)) + phi x * (-(b / (2 * a)))) x := by
    rw [hphi']; exact hphi_at.mul hlin
  rw [hphi''.deriv]; dsimp [phi]; rw [Real.log_exp]; field_simp [ha, hb]; ring

/-- Particular explicit PDE solution built from the Gaussian-type `φ` and arbitrary time map
`η`. -/
theorem eq17_particular_general {a b C1 C2 : ℝ} {f η psi : ℝ → ℝ} {x t : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpsi_pos : 0 < psi t) (hpsi : DifferentiableAt ℝ psi t)
    (hode2 : deriv psi t =
      C1 * psi t + psi t * f (psi (η t) / psi t) + b * psi t * Real.log (psi t)) :
    let phi : ℝ → ℝ := fun x' ↦ Real.exp (-(b / (4 * a)) * (x' + C2) ^ 2 + C1 / b + 1 / 2)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ phi x' * psi t'
    partialT u x t = a * partialXX u x t +
      b * u x t * Real.log (u x t) + u x t * f (u x (η t) / u x t) := by
  intro phi u
  have hphi_diff : Differentiable ℝ phi := fun x' ↦
    (show DifferentiableAt ℝ (fun x'' ↦ -(b / (4 * a)) * (x'' + C2) ^ 2 + C1 / b + 1 / 2) x' by
      fun_prop).exp
  have hphi'_diff : DifferentiableAt ℝ (deriv phi) x := by
    rw [eq17_particular_phi_deriv (a := a) (b := b) (C1 := C1) (C2 := C2)]
    exact (hphi_diff x).mul (by fun_prop)
  exact eq17_general (Real.exp_pos _) hpsi_pos hphi_diff hphi'_diff hpsi
    (eq17_particular_phi_ode ha hb x) hode2

/-- Particular explicit PDE solution built from the Gaussian-type `φ` for `w = u(x, qt)`. -/
theorem eq17_particular {a b C1 C2 q : ℝ} {f psi : ℝ → ℝ} {x t : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hpsi_pos : 0 < psi t) (hpsi : DifferentiableAt ℝ psi t)
    (hode2 : deriv psi t =
      C1 * psi t + psi t * f (psi (q * t) / psi t) + b * psi t * Real.log (psi t)) :
    let phi : ℝ → ℝ := fun x' ↦ Real.exp (-(b / (4 * a)) * (x' + C2) ^ 2 + C1 / b + 1 / 2)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ phi x' * psi t'
    partialT u x t = a * partialXX u x t +
      b * u x t * Real.log (u x t) + u x t * f (u x (q * t) / u x t) :=
  eq17_particular_general ha hb hpsi_pos hpsi hode2

/-! ### Equation 18 (`eq:009`) and its `η(t)` generalization -/

/-- Multiplicative separable reduction for `u_t = a (u^k u_x)_x + u f(w/u)` with arbitrary
time map `η`. -/
theorem eq18_general {a b k : ℝ} {f η phi psi : ℝ → ℝ} {x t : ℝ}
    (hphi_pos : 0 < phi x) (hpsi_pos : 0 < psi t) (hphi : Differentiable ℝ phi)
    (hphi_flux : DifferentiableAt ℝ (fun x' ↦ (phi x') ^ k * deriv phi x') x)
    (hpsi : DifferentiableAt ℝ psi t)
    (hode1 : a * deriv (fun x' ↦ (phi x') ^ k * deriv phi x') x = b * phi x)
    (hode2 : deriv psi t = b * (psi t) ^ (k + 1) + psi t * f (psi (η t) / psi t)) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ phi x' * psi t'
    partialT u x t = a * partialX (fun x' t' ↦ (u x' t') ^ k * partialX u x' t') x t +
      u x t * f (u x (η t) / u x t) := by
  intro u
  have hflux_eq : (fun x' ↦ (u x' t) ^ k * partialX u x' t) =
      (fun x' ↦ (psi t) ^ (k + 1) * ((phi x') ^ k * deriv phi x')) := by
    ext x'
    have hpow : (u x' t) ^ k = (psi t) ^ k * (phi x') ^ k := by
      dsimp [u]; rw [mul_comm (phi x') (psi t)]; exact mul_rpow_of_pos_left hpsi_pos (phi x') k
    rw [partialX_mul_sep (hphi x'), hpow]
    calc
      psi t ^ k * phi x' ^ k * (deriv phi x' * psi t)
        = (psi t ^ k * psi t) * (phi x' ^ k * deriv phi x') := by ring
      _ = psi t ^ (k + 1) * (phi x' ^ k * deriv phi x') := by rw [Real.rpow_add_one hpsi_pos.ne']
  have hflux_deriv : partialX (fun x' t' ↦ (u x' t') ^ k * partialX u x' t') x t =
      (psi t) ^ (k + 1) * deriv (fun x' ↦ (phi x') ^ k * deriv phi x') x := by
    change deriv (fun x' ↦ (u x' t) ^ k * partialX u x' t) x = _
    rw [hflux_eq]; exact (hphi_flux.hasDerivAt.const_mul ((psi t) ^ (k + 1))).deriv
  have ha_flux : a * ((psi t) ^ (k + 1) * deriv (fun x' ↦ (phi x') ^ k * deriv phi x') x) =
      (psi t) ^ (k + 1) * (b * phi x) := by rw [mul_left_comm, hode1]
  rw [partialT_mul_sep hpsi, hflux_deriv, ha_flux,
    show u x (η t) / u x t = psi (η t) / psi t from mul_div_mul_left _ _ hphi_pos.ne', hode2]
  dsimp [u]; ring

/-- Multiplicative separable solution for `u_t = a (u^k u_x)_x + u f(w/u)` with `w = u(x, qt)`.
-/
theorem eq18 {a b k q : ℝ} {f phi psi : ℝ → ℝ} {x t : ℝ}
    (hphi_pos : 0 < phi x) (hpsi_pos : 0 < psi t) (hphi : Differentiable ℝ phi)
    (hphi_flux : DifferentiableAt ℝ (fun x' ↦ (phi x') ^ k * deriv phi x') x)
    (hpsi : DifferentiableAt ℝ psi t)
    (hode1 : a * deriv (fun x' ↦ (phi x') ^ k * deriv phi x') x = b * phi x)
    (hode2 : deriv psi t = b * (psi t) ^ (k + 1) + psi t * f (psi (q * t) / psi t)) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ phi x' * psi t'
    partialT u x t = a * partialX (fun x' t' ↦ (u x' t') ^ k * partialX u x' t') x t +
      u x t * f (u x (q * t) / u x t) :=
  eq18_general hphi_pos hpsi_pos hphi hphi_flux hpsi hode1 hode2

/-! ### Equation 19 (`eq:010`, `ode:1001`) and its `η(t)` generalization -/

private theorem eq19_rpow_flux_aux {a b c k : ℝ} {Phi f η psi : ℝ → ℝ} {x t : ℝ}
    (hk : k + 1 ≠ 0) (hac : a * c = -b * (k + 1))
    (hPhi_pos : 0 < Phi x) (hPhi_cont : Continuous Phi)
    (hPhi_diff : ∀ x', HasDerivAt Phi (deriv Phi x') x')
    (hPhi_dd : HasDerivAt (deriv Phi) (c * Phi x) x)
    (hpsi_pos : 0 < psi t) (hpsi : DifferentiableAt ℝ psi t)
    (hode : deriv psi t = psi t * f (psi (η t) / psi t)) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ (Phi x') ^ (1 / (k + 1)) * psi t'
    partialT u x t = a * partialX (fun x' t' ↦ (u x' t') ^ k * partialX u x' t') x t +
      u x t * f (u x (η t) / u x t) + b * (u x t) ^ (k + 1) := by
  intro u
  have hnhds : ∀ᶠ x' in 𝓝 x, 0 < Phi x' := hPhi_cont.continuousAt.eventually (Ioi_mem_nhds hPhi_pos)
  have hflux_ev : (fun x' ↦ (u x' t) ^ k * partialX u x' t) =ᶠ[𝓝 x]
      (fun x' ↦ ((1 / (k + 1)) * (psi t) ^ (k + 1)) * deriv Phi x') := by
    refine hnhds.mono fun x' hx' ↦ ?_
    dsimp only
    have hux : HasDerivAt (fun x'' ↦ u x'' t)
        ((1 / (k + 1)) * (Phi x') ^ (1 / (k + 1) - 1) * deriv Phi x' * psi t) x' :=
      (((hPhi_diff x').rpow_const (Or.inl hx'.ne')).mul_const (psi t)).congr_deriv (by ring)
    have hpow : (u x' t) ^ k = (Phi x') ^ (k / (k + 1)) * (psi t) ^ k := by
      dsimp [u]
      rw [Real.mul_rpow (Real.rpow_nonneg hx'.le _) hpsi_pos.le, ← Real.rpow_mul hx'.le,
        show (1 / (k + 1)) * k = k / (k + 1) by ring]
    have hPhi_exp : (Phi x') ^ (k / (k + 1)) * (Phi x') ^ (1 / (k + 1) - 1) = 1 := by
      rw [← Real.rpow_add hx', show k / (k + 1) + (1 / (k + 1) - 1) = 0 by field_simp [hk]; ring,
        Real.rpow_zero]
    rw [partialX_of_hasDerivAt hux, hpow]
    calc
      (Phi x') ^ (k / (k + 1)) * (psi t) ^ k *
          ((1 / (k + 1)) * (Phi x') ^ (1 / (k + 1) - 1) * deriv Phi x' * psi t)
        = (1 / (k + 1)) * ((psi t) ^ k * psi t) *
            ((Phi x') ^ (k / (k + 1)) * (Phi x') ^ (1 / (k + 1) - 1)) * deriv Phi x' := by ring
      _ = ((1 / (k + 1)) * (psi t) ^ (k + 1)) * deriv Phi x' := by
            rw [hPhi_exp, Real.rpow_add_one hpsi_pos.ne', mul_one]
  have hflux_deriv : partialX (fun x' t' ↦ (u x' t') ^ k * partialX u x' t') x t =
      ((1 / (k + 1)) * (psi t) ^ (k + 1)) * (c * Phi x) := by
    change deriv (fun x' ↦ (u x' t) ^ k * partialX u x' t) x = _
    rw [hflux_ev.deriv_eq]; exact (hPhi_dd.const_mul ((1 / (k + 1)) * (psi t) ^ (k + 1))).deriv
  have huk1 : (u x t) ^ (k + 1) = Phi x * (psi t) ^ (k + 1) := by
    dsimp [u]
    rw [Real.mul_rpow (Real.rpow_nonneg hPhi_pos.le _) hpsi_pos.le, ← Real.rpow_mul hPhi_pos.le,
      one_div_mul_cancel hk, Real.rpow_one]
  have hPhi_pow_pos : 0 < (Phi x) ^ (1 / (k + 1)) := Real.rpow_pos_of_pos hPhi_pos _
  have ha_term : a * (((1 / (k + 1)) * (psi t) ^ (k + 1)) * (c * Phi x)) =
      -b * (Phi x * (psi t) ^ (k + 1)) := by
    calc
      a * (((1 / (k + 1)) * (psi t) ^ (k + 1)) * (c * Phi x))
        = (a * c) / (k + 1) * (Phi x * (psi t) ^ (k + 1)) := by ring
      _ = (-b * (k + 1)) / (k + 1) * (Phi x * (psi t) ^ (k + 1)) := by rw [hac]
      _ = -b * (Phi x * (psi t) ^ (k + 1)) := by rw [mul_div_cancel_right₀ _ hk]
  rw [partialT_mul_sep hpsi, hflux_deriv, ha_term, huk1,
    show u x (η t) / u x t = psi (η t) / psi t from mul_div_mul_left _ _ hPhi_pow_pos.ne', hode]
  dsimp [u]; ring

/-- Trigonometric power-law reduction (`1°`, `b(k+1) > 0`, `a > 0`) for Equation 19 with
arbitrary time map `η`. -/
theorem eq19_case1_general {a b k C1 C2 : ℝ} {f η psi : ℝ → ℝ} {x t : ℝ}
    (ha : 0 < a) (hbk : 0 < b * (k + 1))
    (hPhi : 0 < trigBasis C1 C2 (Real.sqrt (b * (k + 1) / a)) x)
    (hpsi : 0 < psi t) (hpsi_diff : DifferentiableAt ℝ psi t)
    (hode : deriv psi t = psi t * f (psi (η t) / psi t)) :
    let beta := Real.sqrt (b * (k + 1) / a)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ (trigBasis C1 C2 beta x') ^ (1 / (k + 1)) * psi t'
    partialT u x t = a * partialX (fun x' t' ↦ (u x' t') ^ k * partialX u x' t') x t +
      u x t * f (u x (η t) / u x t) + b * (u x t) ^ (k + 1) := by
  intro beta u
  have hk : k + 1 ≠ 0 := right_ne_zero_of_mul hbk.ne'
  have hac : a * (-(beta ^ 2)) = -b * (k + 1) := by
    dsimp [beta]; rw [Real.sq_sqrt (div_nonneg hbk.le ha.le)]; field_simp [ha.ne']
  have hcont : Continuous (trigBasis C1 C2 beta) := continuous_iff_continuousAt.mpr fun x' ↦
    (hasDerivAt_trigBasis C1 C2 beta x').differentiableAt.continuousAt
  have hdiff : ∀ x', HasDerivAt (trigBasis C1 C2 beta) (deriv (trigBasis C1 C2 beta) x') x' :=
    fun x' ↦ (hasDerivAt_trigBasis C1 C2 beta x').differentiableAt.hasDerivAt
  exact eq19_rpow_flux_aux hk hac hPhi hcont hdiff (hasDerivAt_deriv_trigBasis C1 C2 beta x)
    hpsi hpsi_diff hode

/-- Trigonometric power-law solution (`1°`, `b(k+1) > 0`, `a > 0`) for `w = u(x, qt)`. -/
theorem eq19_case1 {a b k C1 C2 q : ℝ} {f psi : ℝ → ℝ} {x t : ℝ}
    (ha : 0 < a) (hbk : 0 < b * (k + 1))
    (hPhi : 0 < trigBasis C1 C2 (Real.sqrt (b * (k + 1) / a)) x)
    (hpsi : 0 < psi t) (hpsi_diff : DifferentiableAt ℝ psi t)
    (hode : deriv psi t = psi t * f (psi (q * t) / psi t)) :
    let beta := Real.sqrt (b * (k + 1) / a)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ (trigBasis C1 C2 beta x') ^ (1 / (k + 1)) * psi t'
    partialT u x t = a * partialX (fun x' t' ↦ (u x' t') ^ k * partialX u x' t') x t +
      u x t * f (u x (q * t) / u x t) + b * (u x t) ^ (k + 1) :=
  eq19_case1_general ha hbk hPhi hpsi hpsi_diff hode

/-- Exponential power-law reduction (`2°`, `b(k+1) < 0`, `a > 0`) for Equation 19 with arbitrary
time map `η`. -/
theorem eq19_case2_general {a b k C1 C2 : ℝ} {f η psi : ℝ → ℝ} {x t : ℝ}
    (ha : 0 < a) (hbk : b * (k + 1) < 0)
    (hPhi : 0 < expBasis C1 C2 (Real.sqrt (-b * (k + 1) / a)) x)
    (hpsi : 0 < psi t) (hpsi_diff : DifferentiableAt ℝ psi t)
    (hode : deriv psi t = psi t * f (psi (η t) / psi t)) :
    let beta := Real.sqrt (-b * (k + 1) / a)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ (expBasis C1 C2 beta x') ^ (1 / (k + 1)) * psi t'
    partialT u x t = a * partialX (fun x' t' ↦ (u x' t') ^ k * partialX u x' t') x t +
      u x t * f (u x (η t) / u x t) + b * (u x t) ^ (k + 1) := by
  intro beta u
  have hk : k + 1 ≠ 0 := right_ne_zero_of_mul hbk.ne
  have hac : a * (beta ^ 2) = -b * (k + 1) := by
    dsimp [beta]; rw [Real.sq_sqrt (div_nonneg (by linarith) ha.le)]; field_simp [ha.ne']
  have hcont : Continuous (expBasis C1 C2 beta) := continuous_iff_continuousAt.mpr fun x' ↦
    (hasDerivAt_expBasis C1 C2 beta x').differentiableAt.continuousAt
  have hdiff : ∀ x', HasDerivAt (expBasis C1 C2 beta) (deriv (expBasis C1 C2 beta) x') x' :=
    fun x' ↦ (hasDerivAt_expBasis C1 C2 beta x').differentiableAt.hasDerivAt
  exact eq19_rpow_flux_aux hk hac hPhi hcont hdiff (hasDerivAt_deriv_expBasis C1 C2 beta x)
    hpsi hpsi_diff hode

/-- Exponential power-law solution (`2°`, `b(k+1) < 0`, `a > 0`) for `w = u(x, qt)`. -/
theorem eq19_case2 {a b k C1 C2 q : ℝ} {f psi : ℝ → ℝ} {x t : ℝ}
    (ha : 0 < a) (hbk : b * (k + 1) < 0)
    (hPhi : 0 < expBasis C1 C2 (Real.sqrt (-b * (k + 1) / a)) x)
    (hpsi : 0 < psi t) (hpsi_diff : DifferentiableAt ℝ psi t)
    (hode : deriv psi t = psi t * f (psi (q * t) / psi t)) :
    let beta := Real.sqrt (-b * (k + 1) / a)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ (expBasis C1 C2 beta x') ^ (1 / (k + 1)) * psi t'
    partialT u x t = a * partialX (fun x' t' ↦ (u x' t') ^ k * partialX u x' t') x t +
      u x t * f (u x (q * t) / u x t) + b * (u x t) ^ (k + 1) :=
  eq19_case2_general ha hbk hPhi hpsi hpsi_diff hode

/-- Exceptional Gaussian-type reduction (`3°`, `k = -1`) for Equation 19 with arbitrary time map
`η`. -/
theorem eq19_case3_general {a b k C1 C2 : ℝ} {f η psi : ℝ → ℝ} {x t : ℝ}
    (ha : a ≠ 0) (hk : k = -1) (hC1 : C1 ≠ 0) (hpsi0 : psi t ≠ 0)
    (hpsi_diff : DifferentiableAt ℝ psi t) (hode : deriv psi t = psi t * f (psi (η t) / psi t)) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦
      C1 * Real.exp (-(b / (2 * a)) * x' ^ 2 + C2 * x') * psi t'
    partialT u x t = a * partialX (fun x' t' ↦ (u x' t') ^ k * partialX u x' t') x t +
      u x t * f (u x (η t) / u x t) + b * (u x t) ^ (k + 1) := by
  subst hk; intro u
  let phi : ℝ → ℝ := fun x' ↦ C1 * Real.exp (-(b / (2 * a)) * x' ^ 2 + C2 * x')
  have hphi_ne : ∀ x', phi x' ≠ 0 := fun x' ↦ mul_ne_zero hC1 (Real.exp_ne_zero _)
  have hflux_eq : (fun x' ↦ (u x' t) ^ (-1 : ℝ) * partialX u x' t) =
      (fun x' ↦ -(b / a) * x' + C2) := by
    ext x'
    have h1 := (hasDerivAt_pow 2 x').const_mul (-(b / (2 * a)))
    have h2 := (hasDerivAt_id x').const_mul C2
    have hsq : HasDerivAt (fun x'' ↦ -(b / (2 * a)) * x'' ^ 2 + C2 * x'')
        (-(b / a) * x' + C2) x' := (h1.add h2).congr_deriv (by norm_num; ring)
    have hux : HasDerivAt (fun x'' ↦ u x'' t) (u x' t * (-(b / a) * x' + C2)) x' :=
      ((hsq.exp.const_mul C1).mul_const (psi t)).congr_deriv (by dsimp [u]; ring)
    rw [partialX_of_hasDerivAt hux, Real.rpow_neg_one]
    exact inv_mul_cancel_left₀ (mul_ne_zero (hphi_ne x') hpsi0) _
  have hflux_deriv : partialX (fun x' t' ↦ (u x' t') ^ (-1 : ℝ) * partialX u x' t') x t =
      -(b / a) := by
    change deriv (fun x' ↦ (u x' t) ^ (-1 : ℝ) * partialX u x' t) x = _
    rw [hflux_eq]
    exact ((((hasDerivAt_id x).const_mul (-(b / a))).add_const C2).congr_deriv (by ring)).deriv
  rw [partialT_mul_sep hpsi_diff, hflux_deriv,
    show (u x t) ^ ((-1 : ℝ) + 1) = 1 by rw [neg_add_cancel, Real.rpow_zero],
    show u x (η t) / u x t = psi (η t) / psi t from mul_div_mul_left _ _ (hphi_ne x),
    hode, show a * -(b / a) = -b by field_simp [ha]]
  dsimp [u, phi]; ring

/-- Exceptional Gaussian-type solution (`3°`, `k = -1`) for `w = u(x, qt)`. -/
theorem eq19_case3 {a b k C1 C2 q : ℝ} {f psi : ℝ → ℝ} {x t : ℝ}
    (ha : a ≠ 0) (hk : k = -1) (hC1 : C1 ≠ 0) (hpsi0 : psi t ≠ 0)
    (hpsi_diff : DifferentiableAt ℝ psi t) (hode : deriv psi t = psi t * f (psi (q * t) / psi t)) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦
      C1 * Real.exp (-(b / (2 * a)) * x' ^ 2 + C2 * x') * psi t'
    partialT u x t = a * partialX (fun x' t' ↦ (u x' t') ^ k * partialX u x' t') x t +
      u x t * f (u x (q * t) / u x t) + b * (u x t) ^ (k + 1) :=
  eq19_case3_general ha hk hC1 hpsi0 hpsi_diff hode

/-! ### Non-vacuity checks on genuine explicit solutions -/

/-- Non-vacuity witness for the quadratic-in-`x` exponential pantograph PDE with `q = 1/2`. -/
theorem eq12_nonvacuity (x t : ℝ) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (t' * 1 + 0 * x' ^ 2 + 0 * x')
    partialT u x t = 1 * partialXX u x t +
      u x t * (1 * Real.log (u x t) + (-2) * Real.log (u x ((1 / 2 : ℝ) * t)) + 1) := by
  have heq : (fun x' t' ↦ Real.exp (t' * 1 + 0 * x' ^ 2 + 0 * x')) =
      (fun x' t' ↦ Real.exp ((fun _ ↦ (0 : ℝ)) t' * x' ^ 2 +
        (fun _ ↦ (0 : ℝ)) t' * x' + (fun t'' ↦ t'') t')) := by ext x' t'; ring_nf
  rw [heq]
  refine eq12 (a := 1) (b := 1) (c := -2) (d := 1) (q := 1 / 2)
    (psi2 := fun _ ↦ 0) (psi1 := fun _ ↦ 0) (psi0 := fun t' ↦ t')
    (differentiableAt_const 0) (differentiableAt_const 0) differentiableAt_id ?_ ?_ ?_
  · simp
  · simp
  · simp only [deriv_id'', mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), one_mul]; ring

/-- Non-vacuity witness for the hyperbolic additive separable PDE with `q = 1/2`, `0 < t`, and
nonlinear `f(z) = 4 √(z / 3) - (4 / 3) z`. -/
theorem eq15_nonvacuity {x t : ℝ} (ht : 0 < t) :
    let f : ℝ → ℝ := fun z ↦ 4 * Real.sqrt (z / 3) - 4 / 3 * z
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ hypBasis 1 0 (Real.sqrt (-(1 : ℝ) / (-1))) x' + t' ^ 2
    partialT u x t = (-1) * partialXX u x t + 1 * u x t + f (u x t - u x ((1 / 2 : ℝ) * t)) := by
  refine eq15_case1 (a := -1) (b := 1) (A := 1) (B := 0) (q := 1 / 2)
    (f := fun z ↦ 4 * Real.sqrt (z / 3) - 4 / 3 * z) (psi := fun t' ↦ t' ^ 2)
    (by norm_num) (differentiableAt_pow 2) ?_
  have hd : deriv (fun t' : ℝ ↦ t' ^ 2) t = 2 * t := by simp
  have hsub : t ^ 2 - ((1 / 2 : ℝ) * t) ^ 2 = 3 * (t / 2) ^ 2 := by ring
  have hsq : Real.sqrt ((3 * (t / 2) ^ 2) / 3) = t / 2 := by
    rw [show 3 * (t / 2) ^ 2 / 3 = (t / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hd, hsub, hsq]; ring

/-- Non-vacuity witness for the particular Gaussian-type solution of the logarithmic PDE with
`q = 1/2` and `f(z) = 2 ln z`. -/
theorem eq17_particular_nonvacuity (x t : ℝ) :
    let phi : ℝ → ℝ := fun x' ↦
      Real.exp (-(1 / (4 * 1)) * (x' + 0) ^ 2 + (1 : ℝ) / 1 + 1 / 2)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ phi x' * Real.exp t'
    partialT u x t = 1 * partialXX u x t +
      1 * u x t * Real.log (u x t) +
        u x t * (fun z ↦ 2 * Real.log z) (u x ((1 / 2 : ℝ) * t) / u x t) := by
  refine eq17_particular (a := 1) (b := 1) (C1 := 1) (C2 := 0) (q := 1 / 2)
    (f := fun z ↦ 2 * Real.log z) (psi := Real.exp) one_ne_zero one_ne_zero (Real.exp_pos t)
    (Real.differentiableAt_exp) ?_
  rw [Real.deriv_exp, Real.log_exp, ← Real.exp_sub, Real.log_exp]; ring

end Papers.arxiv_2103_01666
