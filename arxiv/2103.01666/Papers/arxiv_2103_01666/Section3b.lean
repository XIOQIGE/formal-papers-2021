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
# Section 3 (Part 2): Solutions of Pantograph PDEs with `w = u(x, qt)` (Equations 20–27)

Formalizes the remaining exact solutions and reductions of nonlinear pantograph-type
diffusion PDEs with `u = u(x, t)` and `w = u(x, qt)` from Section 3 (`s:3`, Equations 20–27
and their `w = u(x, η(t))` remarks) of `arXiv:2103.01666v1`.

## Main declarations

- `eq20`: self-similar logarithmic-shift reduction of `u_t = a (u^k u_x)_x + u^{k+1} f(w/u)`
  to a constant-delay ODE.
- `eq21_general`, `eq21`: functional separable solution for
  `u_t = a (u^k u_x)_x + b + u^{-k} f(u^{k+1} - w^{k+1})`.
- `eq22_general`, `eq22`: additive separable logarithmic-quadratic solution for
  `u_t = a (e^{λ u} u_x)_x + f(u - w)`.
- `eq23_case1_general`, `eq23_case1`, `eq23_case2_general`, `eq23_case2`: trigonometric and
  exponential additive separable solutions (`1°`, `2°`) for
  `u_t = a (e^{λ u} u_x)_x + f(u - w) + b e^{λ u}`.
- `eq24_general`, `eq24`: functional separable logarithmic solution for
  `u_t = a (e^{λ u} u_x)_x + b + e^{-λ u} f(e^{λ u} - e^{λ w})`.
- `eq25_pos_general`, `eq25_pos`, `eq25_neg_general`, `eq25_neg`: both `±√(c/a)`
  multiplicative separable solutions for logarithmic diffusivity.
- `eq26_general`, `eq26`: implicit functional separable solution for general diffusivity `g'(u)`
  with quadratic spatial part.
- `eq27_case1_general`, `eq27_case1`, `eq27_case2_general`, `eq27_case2`: implicit functional
  separable solutions (`1°`, `2°`) for general diffusivity `g'(u)` with linear source `b g(u)`.
- Non-vacuity witnesses (`eq20_nonvacuity`, `eq21_nonvacuity`, `eq26_nonvacuity`,
  `eq27_case1_nonvacuity`).

## Source correspondence

- `arXiv:2103.01666v1`, Section 3 (`s:3`, lines 788–938): Equations 20–27 and Remarks.

## Formalization notes

None for Equations 20–27 (in Equation 23 `1°`–`2°` positivity `0 < a` is assumed tacitly for
the square root).
-/

public section

namespace Papers.arxiv_2103_01666

open Filter Topology

private lemma div_pos_of_mul_pos'' {a b : ℝ} (h : 0 < a * b) : 0 < b / a := by
  rcases mul_pos_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact div_pos hb ha
  · exact div_pos_of_neg_of_neg hb ha

private lemma hasDerivAt_quad (c2 c1 c0 x : ℝ) :
    HasDerivAt (fun x' ↦ c2 * x' ^ 2 + c1 * x' + c0) (2 * c2 * x + c1) x := by
  have h1 := (hasDerivAt_pow 2 x).const_mul c2
  have h2 := (hasDerivAt_id x).const_mul c1
  exact ((h1.add h2).add_const c0).congr_deriv (by norm_num; ring)

private lemma hasDerivAt_sub_quad (c t2 c1 c0 x : ℝ) :
    HasDerivAt (fun x' ↦ c - t2 * x' ^ 2 + c1 * x' + c0) (-2 * t2 * x + c1) x := by
  have h1 := (hasDerivAt_pow 2 x).const_mul t2
  have h2 := (hasDerivAt_id x).const_mul c1
  exact (((h1.const_sub c).add h2).add_const c0).congr_deriv (by norm_num; ring)

/-! ### Equation 20: logarithmic-shift reduction to a constant-delay ODE -/

/-- Reduction of `u_t = a (u^k u_x)_x + u^{k+1} f(w/u)` (`w = u(x, qt)`) via
`u(x, t) = t^{-1/k} φ(x + λ ln t)` to a constant-delay ODE. -/
theorem eq20 {a k lam q : ℝ} {f phi : ℝ → ℝ} {x t : ℝ}
    (hk : k ≠ 0) (ht : 0 < t) (hq : 0 < q) (hphi_ne : phi (x + lam * Real.log t) ≠ 0)
    (hphi : Differentiable ℝ phi)
    (hphi_flux : DifferentiableAt ℝ (fun z' ↦ (phi z') ^ k * deriv phi z')
      (x + lam * Real.log t))
    (hode :
      let z := x + lam * Real.log t
      a * deriv (fun z' ↦ (phi z') ^ k * deriv phi z') z - lam * deriv phi z +
        (1 / k) * phi z +
        (phi z) ^ (k + 1) * f (q ^ (-1 / k) * phi (z + lam * Real.log q) / phi z) = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ t' ^ (-1 / k) * phi (x' + lam * Real.log t')
    partialT u x t = a * partialX (fun x' t' ↦ (u x' t') ^ k * partialX u x' t') x t +
      (u x t) ^ (k + 1) * f (u x (q * t) / u x t) := by
  intro u
  let z := x + lam * Real.log t
  have htpow_pos : 0 < t ^ (-1 / k) := Real.rpow_pos_of_pos ht _
  have hflux_eq : (fun x' ↦ (u x' t) ^ k * partialX u x' t) = (fun x' ↦ t ^ (-1 - 1 / k) *
      ((phi (x' + lam * Real.log t)) ^ k * deriv phi (x' + lam * Real.log t))) := by
    ext x'
    have hux := partialX_rpow_logShift (phi := phi) (α := -1 / k) (lam := lam) (x := x') (t := t)
      (hphi _)
    have hpow : (u x' t) ^ k = t ^ (-1 : ℝ) * (phi (x' + lam * Real.log t)) ^ k := by
      dsimp [u]
      rw [mul_rpow_of_pos_left htpow_pos, ← Real.rpow_mul ht.le,
        show (-1 / k) * k = -1 by field_simp [hk]]
    have hcomb : t ^ (-1 : ℝ) * t ^ (-1 / k) = t ^ (-1 - 1 / k) := by
      rw [← Real.rpow_add ht]; ring_nf
    rw [hux, hpow]
    linear_combination
      (phi (x' + lam * Real.log t) ^ k * deriv phi (x' + lam * Real.log t)) * hcomb
  have hflux_deriv : partialX (fun x' t' ↦ (u x' t') ^ k * partialX u x' t') x t =
      t ^ (-1 - 1 / k) * deriv (fun z' ↦ (phi z') ^ k * deriv phi z') z := by
    change deriv (fun x' ↦ (u x' t) ^ k * partialX u x' t) x = _
    rw [hflux_eq]
    have harg : HasDerivAt (fun x' ↦ x' + lam * Real.log t) 1 x :=
      (hasDerivAt_id x).add_const (lam * Real.log t)
    dsimp [z]
    exact ((hphi_flux.hasDerivAt.comp x harg).const_mul (t ^ (-1 - 1 / k))).congr_deriv
      (by ring) |>.deriv
  have hut : partialT u x t = t ^ (-1 - 1 / k) * ((-1 / k) * phi z + lam * deriv phi z) := by
    rw [partialT_rpow_logShift ht (hphi z), show (-1 / k - 1 : ℝ) = -1 - 1 / k by ring]
  have huk1 : (u x t) ^ (k + 1) = t ^ (-1 - 1 / k) * (phi z) ^ (k + 1) := by
    dsimp [u]
    rw [mul_rpow_of_pos_left htpow_pos, ← Real.rpow_mul ht.le,
      show (-1 / k) * (k + 1) = -1 - 1 / k by field_simp [hk]; ring]
  have hratio : u x (q * t) / u x t = q ^ (-1 / k) * phi (z + lam * Real.log q) / phi z := by
    dsimp [u, z]
    rw [Real.mul_rpow hq.le ht.le, Real.log_mul hq.ne' ht.ne',
      show x + lam * (Real.log q + Real.log t) = x + lam * Real.log t + lam * Real.log q by ring]
    field_simp [htpow_pos.ne']
  have hu_ne : u x t ≠ 0 := mul_ne_zero htpow_pos.ne' hphi_ne
  rw [hut, hflux_deriv, huk1, hratio]
  dsimp only [z] at hode ⊢
  linear_combination -(t ^ (-1 - 1 / k)) * hode

/-! ### Equation 21 (`eq:011`) and its `η(t)` generalization -/

/-- Functional separable reduction for `u_t = a (u^k u_x)_x + b + u^{-k} f(u^{k+1} - w^{k+1})`
with arbitrary time map `η`. -/
theorem eq21_general {a b k C1 C2 : ℝ} {f η psi : ℝ → ℝ} {x t : ℝ}
    (ha : a ≠ 0) (hk : k + 1 ≠ 0)
    (hPhi : 0 < psi t - (b * (k + 1) / (2 * a)) * x ^ 2 + C1 * x + C2)
    (hPhi_eta : 0 < psi (η t) - (b * (k + 1) / (2 * a)) * x ^ 2 + C1 * x + C2)
    (hpsi : DifferentiableAt ℝ psi t) (hode : deriv psi t = (k + 1) * f (psi t - psi (η t))) :
    let Phi : ℝ → ℝ → ℝ := fun x' t' ↦ psi t' - (b * (k + 1) / (2 * a)) * x' ^ 2 + C1 * x' + C2
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ (Phi x' t') ^ (1 / (k + 1))
    partialT u x t = a * partialX (fun x' t' ↦ (u x' t') ^ k * partialX u x' t') x t + b +
      (u x t) ^ (-k) * f ((u x t) ^ (k + 1) - (u x (η t)) ^ (k + 1)) := by
  intro Phi u
  have hnhds : ∀ᶠ x' in 𝓝 x, 0 < Phi x' t :=
    (show Continuous (fun x' ↦ Phi x' t) by fun_prop).continuousAt.eventually
      (Ioi_mem_nhds hPhi)
  have hflux_ev : (fun x' ↦ (u x' t) ^ k * partialX u x' t) =ᶠ[𝓝 x]
      (fun x' ↦ -(b / a) * x' + C1 / (k + 1)) := by
    refine hnhds.mono fun x' hx' ↦ ?_
    dsimp only
    have hPhix : HasDerivAt (fun x'' ↦ Phi x'' t) (-(b * (k + 1) / a) * x' + C1) x' :=
      (hasDerivAt_sub_quad (psi t) (b * (k + 1) / (2 * a)) C1 C2 x').congr_deriv (by ring)
    have hux := partialX_rpow_comp (α := 1 / (k + 1)) hx'.ne' hPhix
    have hpow : (u x' t) ^ k = (Phi x' t) ^ (k / (k + 1)) := by
      dsimp [u]; rw [← Real.rpow_mul hx'.le, show (1 / (k + 1)) * k = k / (k + 1) by ring]
    have hPhi_exp : (Phi x' t) ^ (k / (k + 1)) * (Phi x' t) ^ (1 / (k + 1) - 1) = 1 := by
      rw [← Real.rpow_add hx', show k / (k + 1) + (1 / (k + 1) - 1) = 0 by field_simp [hk]; ring,
        Real.rpow_zero]
    have hmul_eq : Phi x' t ^ (k / (k + 1)) * (1 / (k + 1) * Phi x' t ^ (1 / (k + 1) - 1) *
        (-(b * (k + 1) / a) * x' + C1)) =
        (1 / (k + 1)) * (-(b * (k + 1) / a) * x' + C1) := by
      linear_combination (1 / (k + 1) * (-(b * (k + 1) / a) * x' + C1)) * hPhi_exp
    rw [hux, hpow, hmul_eq]
    field_simp [hk, ha]
  have hflux_deriv : partialX (fun x' t' ↦ (u x' t') ^ k * partialX u x' t') x t = -(b / a) := by
    change deriv (fun x' ↦ (u x' t) ^ k * partialX u x' t) x = _
    rw [hflux_ev.deriv_eq]
    exact ((((hasDerivAt_id x).const_mul (-(b / a))).add_const (C1 / (k + 1))).congr_deriv
      (by ring)).deriv
  have hPhit : HasDerivAt (fun t' ↦ Phi x t') (deriv psi t) t :=
    (((hpsi.hasDerivAt.sub_const _).add_const _).add_const _).congr_deriv (by ring)
  have hut : partialT u x t = (1 / (k + 1)) * (Phi x t) ^ (1 / (k + 1) - 1) * deriv psi t :=
    partialT_rpow_comp hPhi.ne' hPhit
  have hunk : (u x t) ^ (-k) = (Phi x t) ^ (1 / (k + 1) - 1) := by
    dsimp [u]; rw [← Real.rpow_mul hPhi.le, show (1 / (k + 1)) * (-k) = 1 / (k + 1) - 1 by
      field_simp [hk]; ring]
  have huk1 : (u x t) ^ (k + 1) = Phi x t := by
    dsimp [u]; rw [← Real.rpow_mul hPhi.le, one_div_mul_cancel hk, Real.rpow_one]
  have hwk1 : (u x (η t)) ^ (k + 1) = Phi x (η t) := by
    dsimp [u]; rw [← Real.rpow_mul hPhi_eta.le, one_div_mul_cancel hk, Real.rpow_one]
  rw [hut, hflux_deriv, hunk, huk1, hwk1, show Phi x t - Phi x (η t) = psi t - psi (η t) by
    dsimp [Phi]; ring, hode, show a * -(b / a) = -b by field_simp [ha]]
  field_simp [hk]; ring

/-- Functional separable solution for `u_t = a (u^k u_x)_x + b + u^{-k} f(u^{k+1} - w^{k+1})`
with `w = u(x, qt)`. -/
theorem eq21 {a b k C1 C2 q : ℝ} {f psi : ℝ → ℝ} {x t : ℝ}
    (ha : a ≠ 0) (hk : k + 1 ≠ 0)
    (hPhi : 0 < psi t - (b * (k + 1) / (2 * a)) * x ^ 2 + C1 * x + C2)
    (hPhi_eta : 0 < psi (q * t) - (b * (k + 1) / (2 * a)) * x ^ 2 + C1 * x + C2)
    (hpsi : DifferentiableAt ℝ psi t) (hode : deriv psi t = (k + 1) * f (psi t - psi (q * t))) :
    let Phi : ℝ → ℝ → ℝ := fun x' t' ↦ psi t' - (b * (k + 1) / (2 * a)) * x' ^ 2 + C1 * x' + C2
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ (Phi x' t') ^ (1 / (k + 1))
    partialT u x t = a * partialX (fun x' t' ↦ (u x' t') ^ k * partialX u x' t') x t + b +
      (u x t) ^ (-k) * f ((u x t) ^ (k + 1) - (u x (q * t)) ^ (k + 1)) :=
  eq21_general ha hk hPhi hPhi_eta hpsi hode

/-! ### Equation 22 (`eq:013a`) and its `η(t)` generalization -/

/-- Additive separable logarithmic-quadratic reduction for `u_t = a (e^{λ u} u_x)_x + f(u - w)`
with arbitrary time map `η`. -/
theorem eq22_general {a A B C lam : ℝ} {f η psi : ℝ → ℝ} {x t : ℝ}
    (hlam : lam ≠ 0) (hQ : 0 < A * x ^ 2 + B * x + C) (hpsi : DifferentiableAt ℝ psi t)
    (hode : deriv psi t =
      2 * a * (A / lam) * Real.exp (lam * psi t) + f (psi t - psi (η t))) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ (1 / lam) * Real.log (A * x' ^ 2 + B * x' + C) + psi t'
    partialT u x t = a * partialX (fun x' t' ↦ Real.exp (lam * u x' t') * partialX u x' t') x t +
      f (u x t - u x (η t)) := by
  intro u
  let Q : ℝ → ℝ := fun x' ↦ A * x' ^ 2 + B * x' + C
  have hnhds : ∀ᶠ x' in 𝓝 x, 0 < Q x' :=
    (show Continuous Q by fun_prop).continuousAt.eventually (Ioi_mem_nhds hQ)
  have hflux_ev : (fun x' ↦ Real.exp (lam * u x' t) * partialX u x' t) =ᶠ[𝓝 x]
      (fun x' ↦ ((2 * A * x' + B) / lam) * Real.exp (lam * psi t)) := by
    refine hnhds.mono fun x' hx' ↦ ?_
    dsimp only
    have hux := partialX_log_comp (Phi := fun x'' _ ↦ Q x'') (psi := psi) (c := 1 / lam)
      (t := t) hx'.ne' (hasDerivAt_quad A B C x')
    have hexp : Real.exp (lam * u x' t) = Q x' * Real.exp (lam * psi t) := by
      dsimp [u]
      rw [mul_add, ← mul_assoc, mul_one_div_cancel hlam, one_mul, Real.exp_add, Real.exp_log hx']
    rw [hux, hexp]
    field_simp [hlam, hx'.ne']
  have hflux_deriv : partialX (fun x' t' ↦ Real.exp (lam * u x' t') * partialX u x' t') x t =
      2 * (A / lam) * Real.exp (lam * psi t) := by
    change deriv (fun x' ↦ Real.exp (lam * u x' t) * partialX u x' t) x = _
    rw [hflux_ev.deriv_eq]
    have h1 := (((hasDerivAt_id x).const_mul (2 * A)).add_const B).div_const lam
    exact ((h1.mul_const (Real.exp (lam * psi t))).congr_deriv (by ring)).deriv
  have hut : partialT u x t = deriv psi t :=
    partialT_add_sep (phi := fun x' ↦ (1 / lam) * Real.log (Q x')) hpsi
  rw [hut, hflux_deriv, show u x t - u x (η t) = psi t - psi (η t) by dsimp [u]; ring, hode]
  ring

/-- Additive separable logarithmic-quadratic solution for `u_t = a (e^{λ u} u_x)_x + f(u - w)`
with `w = u(x, qt)`. -/
theorem eq22 {a A B C lam q : ℝ} {f psi : ℝ → ℝ} {x t : ℝ}
    (hlam : lam ≠ 0) (hQ : 0 < A * x ^ 2 + B * x + C) (hpsi : DifferentiableAt ℝ psi t)
    (hode : deriv psi t =
      2 * a * (A / lam) * Real.exp (lam * psi t) + f (psi t - psi (q * t))) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ (1 / lam) * Real.log (A * x' ^ 2 + B * x' + C) + psi t'
    partialT u x t = a * partialX (fun x' t' ↦ Real.exp (lam * u x' t') * partialX u x' t') x t +
      f (u x t - u x (q * t)) :=
  eq22_general hlam hQ hpsi hode

/-! ### Equation 23 (`eq:013`, `ode:1002`) and its `η(t)` generalization -/

private theorem eq23_log_aux {a b c lam : ℝ} {Phi f η psi : ℝ → ℝ} {x t : ℝ}
    (hlam : lam ≠ 0) (hac : a * c = -b * lam)
    (hPhi : 0 < Phi x) (hPhi_cont : Continuous Phi)
    (hPhi_diff : ∀ x', HasDerivAt Phi (deriv Phi x') x')
    (hPhi_dd : HasDerivAt (deriv Phi) (c * Phi x) x)
    (hpsi : DifferentiableAt ℝ psi t) (hode : deriv psi t = f (psi t - psi (η t))) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ (1 / lam) * Real.log (Phi x') + psi t'
    partialT u x t = a * partialX (fun x' t' ↦ Real.exp (lam * u x' t') * partialX u x' t') x t +
      f (u x t - u x (η t)) + b * Real.exp (lam * u x t) := by
  intro u
  have hnhds : ∀ᶠ x' in 𝓝 x, 0 < Phi x' := hPhi_cont.continuousAt.eventually (Ioi_mem_nhds hPhi)
  have hflux_ev : (fun x' ↦ Real.exp (lam * u x' t) * partialX u x' t) =ᶠ[𝓝 x]
      (fun x' ↦ ((1 / lam) * Real.exp (lam * psi t)) * deriv Phi x') := by
    refine hnhds.mono fun x' hx' ↦ ?_
    dsimp only
    have hux := partialX_log_comp (Phi := fun x'' _ ↦ Phi x'') (psi := psi) (c := 1 / lam)
      (t := t) hx'.ne' (hPhi_diff x')
    have hexp : Real.exp (lam * u x' t) = Phi x' * Real.exp (lam * psi t) := by
      dsimp [u]
      rw [mul_add, ← mul_assoc, mul_one_div_cancel hlam, one_mul, Real.exp_add, Real.exp_log hx']
    rw [hux, hexp]
    field_simp [hx'.ne']
  have hflux_deriv : partialX (fun x' t' ↦ Real.exp (lam * u x' t') * partialX u x' t') x t =
      ((1 / lam) * Real.exp (lam * psi t)) * (c * Phi x) := by
    change deriv (fun x' ↦ Real.exp (lam * u x' t) * partialX u x' t) x = _
    rw [hflux_ev.deriv_eq]
    exact (hPhi_dd.const_mul ((1 / lam) * Real.exp (lam * psi t))).deriv
  have hut : partialT u x t = deriv psi t :=
    partialT_add_sep (phi := fun x' ↦ (1 / lam) * Real.log (Phi x')) hpsi
  have hexp_xt : Real.exp (lam * u x t) = Phi x * Real.exp (lam * psi t) := by
    dsimp [u]
    rw [mul_add, ← mul_assoc, mul_one_div_cancel hlam, one_mul, Real.exp_add, Real.exp_log hPhi]
  have ha_term : a * (((1 / lam) * Real.exp (lam * psi t)) * (c * Phi x)) =
      -b * (Phi x * Real.exp (lam * psi t)) := by
    rw [show a * (((1 / lam) * Real.exp (lam * psi t)) * (c * Phi x)) =
        (a * c) / lam * (Phi x * Real.exp (lam * psi t)) by ring, hac,
      mul_div_cancel_right₀ _ hlam]
  rw [hut, hflux_deriv, ha_term, hexp_xt, show u x t - u x (η t) = psi t - psi (η t) by
    dsimp [u]; ring, hode]
  ring

/-- Trigonometric additive separable reduction (`1°`, `b λ > 0`, `a > 0`) for Equation 23 with
arbitrary time map `η`. -/
theorem eq23_case1_general {a b lam C1 C2 : ℝ} {f η psi : ℝ → ℝ} {x t : ℝ}
    (ha : 0 < a) (hbl : 0 < b * lam)
    (hPhi : 0 < trigBasis C1 C2 (Real.sqrt (b * lam / a)) x)
    (hpsi : DifferentiableAt ℝ psi t) (hode : deriv psi t = f (psi t - psi (η t))) :
    let beta := Real.sqrt (b * lam / a)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ (1 / lam) * Real.log (trigBasis C1 C2 beta x') + psi t'
    partialT u x t = a * partialX (fun x' t' ↦ Real.exp (lam * u x' t') * partialX u x' t') x t +
      f (u x t - u x (η t)) + b * Real.exp (lam * u x t) := by
  intro beta u
  have hac : a * (-(beta ^ 2)) = -b * lam := by
    dsimp [beta]; rw [Real.sq_sqrt (div_nonneg hbl.le ha.le)]; field_simp [ha.ne']
  exact eq23_log_aux (right_ne_zero_of_mul hbl.ne') hac hPhi
    (continuous_iff_continuousAt.mpr fun x' ↦
      (hasDerivAt_trigBasis C1 C2 beta x').differentiableAt.continuousAt)
    (fun x' ↦ (hasDerivAt_trigBasis C1 C2 beta x').differentiableAt.hasDerivAt)
    (hasDerivAt_deriv_trigBasis C1 C2 beta x) hpsi hode

/-- Trigonometric additive separable solution (`1°`, `b λ > 0`, `a > 0`) for `w = u(x, qt)`.
-/
theorem eq23_case1 {a b lam C1 C2 q : ℝ} {f psi : ℝ → ℝ} {x t : ℝ}
    (ha : 0 < a) (hbl : 0 < b * lam)
    (hPhi : 0 < trigBasis C1 C2 (Real.sqrt (b * lam / a)) x)
    (hpsi : DifferentiableAt ℝ psi t) (hode : deriv psi t = f (psi t - psi (q * t))) :
    let beta := Real.sqrt (b * lam / a)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ (1 / lam) * Real.log (trigBasis C1 C2 beta x') + psi t'
    partialT u x t = a * partialX (fun x' t' ↦ Real.exp (lam * u x' t') * partialX u x' t') x t +
      f (u x t - u x (q * t)) + b * Real.exp (lam * u x t) :=
  eq23_case1_general ha hbl hPhi hpsi hode

/-- Exponential additive separable reduction (`2°`, `b λ < 0`, `a > 0`) for Equation 23 with
arbitrary time map `η`. -/
theorem eq23_case2_general {a b lam C1 C2 : ℝ} {f η psi : ℝ → ℝ} {x t : ℝ}
    (ha : 0 < a) (hbl : b * lam < 0)
    (hPhi : 0 < expBasis C1 C2 (Real.sqrt (-b * lam / a)) x)
    (hpsi : DifferentiableAt ℝ psi t) (hode : deriv psi t = f (psi t - psi (η t))) :
    let beta := Real.sqrt (-b * lam / a)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ (1 / lam) * Real.log (expBasis C1 C2 beta x') + psi t'
    partialT u x t = a * partialX (fun x' t' ↦ Real.exp (lam * u x' t') * partialX u x' t') x t +
      f (u x t - u x (η t)) + b * Real.exp (lam * u x t) := by
  intro beta u
  have hac : a * (beta ^ 2) = -b * lam := by
    dsimp [beta]; rw [Real.sq_sqrt (div_nonneg (by linarith) ha.le)]; field_simp [ha.ne']
  exact eq23_log_aux (right_ne_zero_of_mul hbl.ne) hac hPhi
    (continuous_iff_continuousAt.mpr fun x' ↦
      (hasDerivAt_expBasis C1 C2 beta x').differentiableAt.continuousAt)
    (fun x' ↦ (hasDerivAt_expBasis C1 C2 beta x').differentiableAt.hasDerivAt)
    (hasDerivAt_deriv_expBasis C1 C2 beta x) hpsi hode

/-- Exponential additive separable solution (`2°`, `b λ < 0`, `a > 0`) for `w = u(x, qt)`. -/
theorem eq23_case2 {a b lam C1 C2 q : ℝ} {f psi : ℝ → ℝ} {x t : ℝ}
    (ha : 0 < a) (hbl : b * lam < 0)
    (hPhi : 0 < expBasis C1 C2 (Real.sqrt (-b * lam / a)) x)
    (hpsi : DifferentiableAt ℝ psi t) (hode : deriv psi t = f (psi t - psi (q * t))) :
    let beta := Real.sqrt (-b * lam / a)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ (1 / lam) * Real.log (expBasis C1 C2 beta x') + psi t'
    partialT u x t = a * partialX (fun x' t' ↦ Real.exp (lam * u x' t') * partialX u x' t') x t +
      f (u x t - u x (q * t)) + b * Real.exp (lam * u x t) :=
  eq23_case2_general ha hbl hPhi hpsi hode

/-! ### Equation 24 (`eq:014`) and its `η(t)` generalization -/

/-- Functional separable logarithmic reduction for
`u_t = a (e^{λ u} u_x)_x + b + e^{-λ u} f(e^{λ u} - e^{λ w})` with arbitrary time map `η`. -/
theorem eq24_general {a b lam C1 C2 : ℝ} {f η psi : ℝ → ℝ} {x t : ℝ}
    (ha : a ≠ 0) (hlam : lam ≠ 0)
    (hPhi : 0 < psi t - (b * lam / (2 * a)) * x ^ 2 + C1 * x + C2)
    (hPhi_eta : 0 < psi (η t) - (b * lam / (2 * a)) * x ^ 2 + C1 * x + C2)
    (hpsi : DifferentiableAt ℝ psi t) (hode : deriv psi t = lam * f (psi t - psi (η t))) :
    let Phi : ℝ → ℝ → ℝ := fun x' t' ↦ psi t' - (b * lam / (2 * a)) * x' ^ 2 + C1 * x' + C2
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ (1 / lam) * Real.log (Phi x' t')
    partialT u x t = a * partialX (fun x' t' ↦ Real.exp (lam * u x' t') * partialX u x' t') x t +
      b + Real.exp (-lam * u x t) * f (Real.exp (lam * u x t) - Real.exp (lam * u x (η t))) := by
  intro Phi u
  have hnhds : ∀ᶠ x' in 𝓝 x, 0 < Phi x' t :=
    (show Continuous (fun x' ↦ Phi x' t) by fun_prop).continuousAt.eventually
      (Ioi_mem_nhds hPhi)
  have hflux_ev : (fun x' ↦ Real.exp (lam * u x' t) * partialX u x' t) =ᶠ[𝓝 x]
      (fun x' ↦ -(b / a) * x' + C1 / lam) := by
    refine hnhds.mono fun x' hx' ↦ ?_
    dsimp only
    have hPhix : HasDerivAt (fun x'' ↦ Phi x'' t) (-(b * lam / a) * x' + C1) x' :=
      (hasDerivAt_sub_quad (psi t) (b * lam / (2 * a)) C1 C2 x').congr_deriv (by ring)
    have hux : HasDerivAt (fun x'' ↦ u x'' t) ((1 / lam) * ((-(b * lam / a) * x' + C1) / Phi x' t))
        x' :=
      ((hPhix.log hx'.ne').const_mul (1 / lam)).congr_deriv (by rw [div_eq_mul_inv])
    have hexp : Real.exp (lam * u x' t) = Phi x' t := by
      dsimp [u]
      rw [← mul_assoc, mul_one_div_cancel hlam, one_mul, Real.exp_log hx']
    rw [partialX_of_hasDerivAt hux, hexp]
    field_simp [ha, hlam, hx'.ne']
  have hflux_deriv : partialX (fun x' t' ↦ Real.exp (lam * u x' t') * partialX u x' t') x t =
      -(b / a) := by
    change deriv (fun x' ↦ Real.exp (lam * u x' t) * partialX u x' t) x = _
    rw [hflux_ev.deriv_eq]
    exact ((((hasDerivAt_id x).const_mul (-(b / a))).add_const (C1 / lam)).congr_deriv
      (by ring)).deriv
  have hPhit : HasDerivAt (fun t' ↦ Phi x t') (deriv psi t) t :=
    (((hpsi.hasDerivAt.sub_const _).add_const _).add_const _).congr_deriv (by ring)
  have hut : partialT u x t = (1 / lam) * (deriv psi t / Phi x t) :=
    partialT_of_hasDerivAt (((hPhit.log hPhi.ne').const_mul (1 / lam)).congr_deriv
      (by rw [div_eq_mul_inv]))
  have hexp_xt : Real.exp (lam * u x t) = Phi x t := by
    dsimp [u]; rw [← mul_assoc, mul_one_div_cancel hlam, one_mul, Real.exp_log hPhi]
  have hexp_eta : Real.exp (lam * u x (η t)) = Phi x (η t) := by
    dsimp [u]; rw [← mul_assoc, mul_one_div_cancel hlam, one_mul, Real.exp_log hPhi_eta]
  have hexp_neg : Real.exp (-lam * u x t) = (Phi x t)⁻¹ := by
    rw [neg_mul, Real.exp_neg, hexp_xt]
  rw [hut, hflux_deriv, hexp_neg, hexp_xt, hexp_eta,
    show Phi x t - Phi x (η t) = psi t - psi (η t) by dsimp [Phi]; ring, hode,
    show a * -(b / a) = -b by field_simp [ha]]
  field_simp [hlam]; ring

/-- Functional separable logarithmic solution for
`u_t = a (e^{λ u} u_x)_x + b + e^{-λ u} f(e^{λ u} - e^{λ w})` with `w = u(x, qt)`. -/
theorem eq24 {a b lam C1 C2 q : ℝ} {f psi : ℝ → ℝ} {x t : ℝ}
    (ha : a ≠ 0) (hlam : lam ≠ 0)
    (hPhi : 0 < psi t - (b * lam / (2 * a)) * x ^ 2 + C1 * x + C2)
    (hPhi_eta : 0 < psi (q * t) - (b * lam / (2 * a)) * x ^ 2 + C1 * x + C2)
    (hpsi : DifferentiableAt ℝ psi t) (hode : deriv psi t = lam * f (psi t - psi (q * t))) :
    let Phi : ℝ → ℝ → ℝ := fun x' t' ↦ psi t' - (b * lam / (2 * a)) * x' ^ 2 + C1 * x' + C2
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ (1 / lam) * Real.log (Phi x' t')
    partialT u x t = a * partialX (fun x' t' ↦ Real.exp (lam * u x' t') * partialX u x' t') x t +
      b + Real.exp (-lam * u x t) * f (Real.exp (lam * u x t) - Real.exp (lam * u x (q * t))) :=
  eq24_general ha hlam hPhi hPhi_eta hpsi hode

/-! ### Equation 25 (`eq:015`) and its `η(t)` generalization (`±√(c/a)` branches) -/

private theorem eq25_aux {a b c r : ℝ} {f η psi : ℝ → ℝ} {x t : ℝ}
    (ha : a ≠ 0) (hr : r ^ 2 = c / a) (hpsi : 0 < psi t) (hpsi_diff : DifferentiableAt ℝ psi t)
    (hode : deriv psi t = c * (1 + b / a) * psi t + psi t * f (psi (η t) / psi t)) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (r * x') * psi t'
    partialT u x t =
      partialX (fun x' t' ↦ (a * Real.log (u x' t') + b) * partialX u x' t') x t -
        c * u x t * Real.log (u x t) + u x t * f (u x (η t) / u x t) := by
  intro u
  have hflux_eq : (fun x' ↦ (a * Real.log (u x' t) + b) * partialX u x' t) =
      (fun x' ↦ (a * (r * x' + Real.log (psi t)) + b) * (r * Real.exp (r * x') * psi t)) := by
    ext x'
    have hux : HasDerivAt (fun x'' ↦ u x'' t) (r * Real.exp (r * x') * psi t) x' :=
      ((((hasDerivAt_id x').const_mul r).exp).mul_const (psi t)).congr_deriv (by dsimp; ring)
    have hlog : Real.log (u x' t) = r * x' + Real.log (psi t) := by
      dsimp [u]; rw [Real.log_mul (Real.exp_ne_zero _) hpsi.ne', Real.log_exp]
    rw [partialX_of_hasDerivAt hux, hlog]
  have hflux_deriv :
      partialX (fun x' t' ↦ (a * Real.log (u x' t') + b) * partialX u x' t') x t =
        c * (1 + b / a) * u x t + c * u x t * Real.log (u x t) := by
    change deriv (fun x' ↦ (a * Real.log (u x' t) + b) * partialX u x' t) x = _
    rw [hflux_eq]
    have h1 : HasDerivAt (fun x' ↦ a * (r * x' + Real.log (psi t)) + b) (a * r) x :=
      (((((hasDerivAt_id x).const_mul r).add_const _).const_mul a).add_const b).congr_deriv
        (by ring)
    have h2 : HasDerivAt (fun x' ↦ r * Real.exp (r * x') * psi t)
        (r ^ 2 * (Real.exp (r * x) * psi t)) x :=
      ((((((hasDerivAt_id x).const_mul r).exp).const_mul r).mul_const (psi t)).congr_deriv
        (by dsimp; ring))
    have hmul : deriv (fun x' ↦ (a * (r * x' + Real.log (psi t)) + b) *
        (r * Real.exp (r * x') * psi t)) x = a * r * (r * Real.exp (r * x) * psi t) +
        (a * (r * x + Real.log (psi t)) + b) * (r ^ 2 * (Real.exp (r * x) * psi t)) :=
      (h1.mul h2).deriv
    have hac : a * r ^ 2 = c := by rw [hr, mul_div_cancel₀ _ ha]
    have hbc : b * r ^ 2 = c * (b / a) := by rw [hr]; ring
    have hlog_xt : r * x + Real.log (psi t) = Real.log (u x t) := by
      dsimp [u]; rw [Real.log_mul (Real.exp_ne_zero _) hpsi.ne', Real.log_exp]
    rw [hmul, hlog_xt]
    dsimp [u]
    linear_combination (Real.exp (r * x) * psi t * Real.log (Real.exp (r * x) * psi t)) * hac +
      (Real.exp (r * x) * psi t) * (hac + hbc)
  rw [partialT_mul_sep hpsi_diff, hflux_deriv,
    show u x (η t) / u x t = psi (η t) / psi t from mul_div_mul_left _ _ (Real.exp_ne_zero _),
    hode]
  dsimp [u]; ring

/-- Positive-exponent multiplicative separable reduction (`+√(c/a)`) for Equation 25 with
arbitrary time map `η`. -/
theorem eq25_pos_general {a b c : ℝ} {f η psi : ℝ → ℝ} {x t : ℝ}
    (ha : a ≠ 0) (hca : 0 ≤ c / a) (hpsi : 0 < psi t) (hpsi_diff : DifferentiableAt ℝ psi t)
    (hode : deriv psi t = c * (1 + b / a) * psi t + psi t * f (psi (η t) / psi t)) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (Real.sqrt (c / a) * x') * psi t'
    partialT u x t =
      partialX (fun x' t' ↦ (a * Real.log (u x' t') + b) * partialX u x' t') x t -
        c * u x t * Real.log (u x t) + u x t * f (u x (η t) / u x t) :=
  eq25_aux ha (Real.sq_sqrt hca) hpsi hpsi_diff hode

/-- Positive-exponent multiplicative separable solution (`+√(c/a)`) for `w = u(x, qt)`. -/
theorem eq25_pos {a b c q : ℝ} {f psi : ℝ → ℝ} {x t : ℝ}
    (ha : a ≠ 0) (hca : 0 ≤ c / a) (hpsi : 0 < psi t) (hpsi_diff : DifferentiableAt ℝ psi t)
    (hode : deriv psi t = c * (1 + b / a) * psi t + psi t * f (psi (q * t) / psi t)) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (Real.sqrt (c / a) * x') * psi t'
    partialT u x t =
      partialX (fun x' t' ↦ (a * Real.log (u x' t') + b) * partialX u x' t') x t -
        c * u x t * Real.log (u x t) + u x t * f (u x (q * t) / u x t) :=
  eq25_pos_general ha hca hpsi hpsi_diff hode

/-- Negative-exponent multiplicative separable reduction (`-√(c/a)`) for Equation 25 with
arbitrary time map `η`. -/
theorem eq25_neg_general {a b c : ℝ} {f η psi : ℝ → ℝ} {x t : ℝ}
    (ha : a ≠ 0) (hca : 0 ≤ c / a) (hpsi : 0 < psi t) (hpsi_diff : DifferentiableAt ℝ psi t)
    (hode : deriv psi t = c * (1 + b / a) * psi t + psi t * f (psi (η t) / psi t)) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (-Real.sqrt (c / a) * x') * psi t'
    partialT u x t =
      partialX (fun x' t' ↦ (a * Real.log (u x' t') + b) * partialX u x' t') x t -
        c * u x t * Real.log (u x t) + u x t * f (u x (η t) / u x t) :=
  eq25_aux ha (by rw [neg_sq, Real.sq_sqrt hca]) hpsi hpsi_diff hode

/-- Negative-exponent multiplicative separable solution (`-√(c/a)`) for `w = u(x, qt)`. -/
theorem eq25_neg {a b c q : ℝ} {f psi : ℝ → ℝ} {x t : ℝ}
    (ha : a ≠ 0) (hca : 0 ≤ c / a) (hpsi : 0 < psi t) (hpsi_diff : DifferentiableAt ℝ psi t)
    (hode : deriv psi t = c * (1 + b / a) * psi t + psi t * f (psi (q * t) / psi t)) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (-Real.sqrt (c / a) * x') * psi t'
    partialT u x t =
      partialX (fun x' t' ↦ (a * Real.log (u x' t') + b) * partialX u x' t') x t -
        c * u x t * Real.log (u x t) + u x t * f (u x (q * t) / u x t) :=
  eq25_neg_general ha hca hpsi hpsi_diff hode

/-! ### Equation 26 (`eq:017`) and its `η(t)` generalization -/

/-- Implicit functional separable reduction for
`u_t = a (g'(u) u_x)_x + b + (1 / g'(u)) f(g(u) - g(w))` with arbitrary time map `η`. -/
theorem eq26_general {a b C1 C2 : ℝ} {f g η psi : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (ha : a ≠ 0)
    (hg_diff : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ g (u x' t))
    (hu_x : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ (fun x'' ↦ u x'' t) x')
    (hu_t : DifferentiableAt ℝ (fun t' ↦ u x t') t)
    (hg_ne : deriv g (u x t) ≠ 0) (hpsi_diff : DifferentiableAt ℝ psi t)
    (heq_x : ∀ᶠ x' in 𝓝 x, g (u x' t) = psi t - (b / (2 * a)) * x' ^ 2 + C1 * x' + C2)
    (heq_t : ∀ᶠ t' in 𝓝 t, g (u x t') = psi t' - (b / (2 * a)) * x ^ 2 + C1 * x + C2)
    (heq_eta : g (u x (η t)) = psi (η t) - (b / (2 * a)) * x ^ 2 + C1 * x + C2)
    (hode : deriv psi t = f (psi t - psi (η t))) :
    partialT u x t = a * partialX (fun x' t' ↦ deriv g (u x' t') * partialX u x' t') x t + b +
      (1 / deriv g (u x t)) * f (g (u x t) - g (u x (η t))) := by
  let R : ℝ → ℝ → ℝ := fun x' t' ↦ psi t' - (b / (2 * a)) * x' ^ 2 + C1 * x' + C2
  have hflux_ev : (fun x' ↦ deriv g (u x' t) * partialX u x' t) =ᶠ[𝓝 x]
      (fun x' ↦ -(b / a) * x' + C1) := by
    refine (heq_x.eventually_nhds.and (hg_diff.and hu_x)).mono fun x' hx' ↦ ?_
    rcases hx' with ⟨heqx', hgx', hux'⟩
    have hRx : HasDerivAt (fun x'' ↦ R x'' t) (-(b / a) * x' + C1) x' :=
      (hasDerivAt_sub_quad (psi t) (b / (2 * a)) C1 C2 x').congr_deriv (by ring)
    exact implicit_partialX heqx' hux'.hasDerivAt hgx'.hasDerivAt hRx
  have hflux_deriv :
      partialX (fun x' t' ↦ deriv g (u x' t') * partialX u x' t') x t = -(b / a) := by
    change deriv (fun x' ↦ deriv g (u x' t) * partialX u x' t) x = _
    rw [hflux_ev.deriv_eq]
    exact ((((hasDerivAt_id x).const_mul (-(b / a))).add_const C1).congr_deriv (by ring)).deriv
  have hRt : HasDerivAt (fun t' ↦ R x t') (deriv psi t) t :=
    (((hpsi_diff.hasDerivAt.sub_const _).add_const _).add_const _).congr_deriv (by ring)
  have himp_t := implicit_partialT heq_t hu_t.hasDerivAt hg_diff.self_of_nhds.hasDerivAt hRt
  have hut : partialT u x t = (1 / deriv g (u x t)) * deriv psi t := by
    rw [← himp_t]; field_simp [hg_ne]
  have hdiff : g (u x t) - g (u x (η t)) = psi t - psi (η t) := by
    rw [heq_x.self_of_nhds, heq_eta]; ring
  rw [hut, hflux_deriv, hdiff, hode, show a * -(b / a) = -b by field_simp [ha]]
  ring

/-- Implicit functional separable solution for
`u_t = a (g'(u) u_x)_x + b + (1 / g'(u)) f(g(u) - g(w))` with `w = u(x, qt)`. -/
theorem eq26 {a b C1 C2 q : ℝ} {f g psi : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x t : ℝ} (ha : a ≠ 0)
    (hg_diff : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ g (u x' t))
    (hu_x : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ (fun x'' ↦ u x'' t) x')
    (hu_t : DifferentiableAt ℝ (fun t' ↦ u x t') t)
    (hg_ne : deriv g (u x t) ≠ 0) (hpsi_diff : DifferentiableAt ℝ psi t)
    (heq_x : ∀ᶠ x' in 𝓝 x, g (u x' t) = psi t - (b / (2 * a)) * x' ^ 2 + C1 * x' + C2)
    (heq_t : ∀ᶠ t' in 𝓝 t, g (u x t') = psi t' - (b / (2 * a)) * x ^ 2 + C1 * x + C2)
    (heq_eta : g (u x (q * t)) = psi (q * t) - (b / (2 * a)) * x ^ 2 + C1 * x + C2)
    (hode : deriv psi t = f (psi t - psi (q * t))) :
    partialT u x t = a * partialX (fun x' t' ↦ deriv g (u x' t') * partialX u x' t') x t + b +
      (1 / deriv g (u x t)) * f (g (u x t) - g (u x (q * t))) :=
  eq26_general ha hg_diff hu_x hu_t hg_ne hpsi_diff heq_x heq_t heq_eta hode

/-! ### Equation 27 (`eq:018`) and its `η(t)` generalization -/

private theorem eq27_aux {a b c : ℝ} {Phi f g η psi : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hac : a * c = -b) (hPhi_ne : Phi x ≠ 0) (hpsi_ne : psi t ≠ 0)
    (hPhi_diff : ∀ x', HasDerivAt Phi (deriv Phi x') x')
    (hPhi_dd : HasDerivAt (deriv Phi) (c * Phi x) x)
    (hg_diff : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ g (u x' t))
    (hu_x : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ (fun x'' ↦ u x'' t) x')
    (hu_t : DifferentiableAt ℝ (fun t' ↦ u x t') t)
    (hg_ne : deriv g (u x t) ≠ 0) (hpsi_diff : DifferentiableAt ℝ psi t)
    (heq_x : ∀ᶠ x' in 𝓝 x, g (u x' t) = Phi x' * psi t)
    (heq_t : ∀ᶠ t' in 𝓝 t, g (u x t') = Phi x * psi t')
    (heq_eta : g (u x (η t)) = Phi x * psi (η t))
    (hode : deriv psi t = psi t * f (psi (η t) / psi t)) :
    partialT u x t = a * partialX (fun x' t' ↦ deriv g (u x' t') * partialX u x' t') x t +
      b * g (u x t) + (g (u x t) / deriv g (u x t)) * f (g (u x (η t)) / g (u x t)) := by
  have hflux_ev : (fun x' ↦ deriv g (u x' t) * partialX u x' t) =ᶠ[𝓝 x]
      (fun x' ↦ deriv Phi x' * psi t) := by
    refine (heq_x.eventually_nhds.and (hg_diff.and hu_x)).mono fun x' hx' ↦ ?_
    rcases hx' with ⟨heqx', hgx', hux'⟩
    exact implicit_partialX (R := fun x'' _ ↦ Phi x'' * psi t) heqx' hux'.hasDerivAt
      hgx'.hasDerivAt ((hPhi_diff x').mul_const (psi t))
  have hflux_deriv : partialX (fun x' t' ↦ deriv g (u x' t') * partialX u x' t') x t =
      c * Phi x * psi t := by
    change deriv (fun x' ↦ deriv g (u x' t) * partialX u x' t) x = _
    rw [hflux_ev.deriv_eq]; exact (hPhi_dd.mul_const (psi t)).deriv
  have himp_t := implicit_partialT (R := fun _ t' ↦ Phi x * psi t') heq_t hu_t.hasDerivAt
    hg_diff.self_of_nhds.hasDerivAt (hpsi_diff.hasDerivAt.const_mul (Phi x))
  have hut : partialT u x t = (Phi x * deriv psi t) / deriv g (u x t) := by
    rw [← himp_t]; field_simp [hg_ne]
  have hratio : g (u x (η t)) / g (u x t) = psi (η t) / psi t := by
    rw [heq_x.self_of_nhds, heq_eta]; exact mul_div_mul_left _ _ hPhi_ne
  have hgu_ne : g (u x t) ≠ 0 := by rw [heq_x.self_of_nhds]; exact mul_ne_zero hPhi_ne hpsi_ne
  have hzero : a * (c * Phi x * psi t) + b * (Phi x * psi t) = 0 := by
    linear_combination (Phi x * psi t) * hac
  rw [hut, hflux_deriv, hratio, hode, heq_x.self_of_nhds, add_assoc, ← add_assoc (a * _), hzero,
    zero_add]
  ring

/-- Trigonometric implicit functional separable reduction (`1°`, `ab > 0`) for Equation 27 with
arbitrary time map `η`. -/
theorem eq27_case1_general {a b C1 C2 : ℝ} {f g η psi : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hab : 0 < a * b) (hPhi_ne : trigBasis C1 C2 (Real.sqrt (b / a)) x ≠ 0) (hpsi_ne : psi t ≠ 0)
    (hg_diff : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ g (u x' t))
    (hu_x : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ (fun x'' ↦ u x'' t) x')
    (hu_t : DifferentiableAt ℝ (fun t' ↦ u x t') t)
    (hg_ne : deriv g (u x t) ≠ 0) (hpsi_diff : DifferentiableAt ℝ psi t)
    (heq_x : ∀ᶠ x' in 𝓝 x, g (u x' t) = trigBasis C1 C2 (Real.sqrt (b / a)) x' * psi t)
    (heq_t : ∀ᶠ t' in 𝓝 t, g (u x t') = trigBasis C1 C2 (Real.sqrt (b / a)) x * psi t')
    (heq_eta : g (u x (η t)) = trigBasis C1 C2 (Real.sqrt (b / a)) x * psi (η t))
    (hode : deriv psi t = psi t * f (psi (η t) / psi t)) :
    partialT u x t = a * partialX (fun x' t' ↦ deriv g (u x' t') * partialX u x' t') x t +
      b * g (u x t) + (g (u x t) / deriv g (u x t)) * f (g (u x (η t)) / g (u x t)) := by
  let lam := Real.sqrt (b / a)
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab.ne'
  have hac : a * (-(lam ^ 2)) = -b := by
    dsimp [lam]; rw [Real.sq_sqrt (div_pos_of_mul_pos'' hab).le, mul_neg, mul_div_cancel₀ _ ha0]
  exact eq27_aux hac hPhi_ne hpsi_ne
    (fun x' ↦ (hasDerivAt_trigBasis C1 C2 lam x').differentiableAt.hasDerivAt)
    (hasDerivAt_deriv_trigBasis C1 C2 lam x) hg_diff hu_x hu_t hg_ne hpsi_diff heq_x heq_t
    heq_eta hode

/-- Trigonometric implicit functional separable solution (`1°`, `ab > 0`) for `w = u(x, qt)`.
-/
theorem eq27_case1 {a b C1 C2 q : ℝ} {f g psi : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hab : 0 < a * b) (hPhi_ne : trigBasis C1 C2 (Real.sqrt (b / a)) x ≠ 0) (hpsi_ne : psi t ≠ 0)
    (hg_diff : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ g (u x' t))
    (hu_x : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ (fun x'' ↦ u x'' t) x')
    (hu_t : DifferentiableAt ℝ (fun t' ↦ u x t') t)
    (hg_ne : deriv g (u x t) ≠ 0) (hpsi_diff : DifferentiableAt ℝ psi t)
    (heq_x : ∀ᶠ x' in 𝓝 x, g (u x' t) = trigBasis C1 C2 (Real.sqrt (b / a)) x' * psi t)
    (heq_t : ∀ᶠ t' in 𝓝 t, g (u x t') = trigBasis C1 C2 (Real.sqrt (b / a)) x * psi t')
    (heq_eta : g (u x (q * t)) = trigBasis C1 C2 (Real.sqrt (b / a)) x * psi (q * t))
    (hode : deriv psi t = psi t * f (psi (q * t) / psi t)) :
    partialT u x t = a * partialX (fun x' t' ↦ deriv g (u x' t') * partialX u x' t') x t +
      b * g (u x t) + (g (u x t) / deriv g (u x t)) * f (g (u x (q * t)) / g (u x t)) :=
  eq27_case1_general hab hPhi_ne hpsi_ne hg_diff hu_x hu_t hg_ne hpsi_diff heq_x heq_t heq_eta
    hode

/-- Exponential implicit functional separable reduction (`2°`, `ab < 0`) for Equation 27 with
arbitrary time map `η`. -/
theorem eq27_case2_general {a b C1 C2 : ℝ} {f g η psi : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hab : a * b < 0) (hPhi_ne : expBasis C1 C2 (Real.sqrt (-b / a)) x ≠ 0) (hpsi_ne : psi t ≠ 0)
    (hg_diff : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ g (u x' t))
    (hu_x : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ (fun x'' ↦ u x'' t) x')
    (hu_t : DifferentiableAt ℝ (fun t' ↦ u x t') t)
    (hg_ne : deriv g (u x t) ≠ 0) (hpsi_diff : DifferentiableAt ℝ psi t)
    (heq_x : ∀ᶠ x' in 𝓝 x, g (u x' t) = expBasis C1 C2 (Real.sqrt (-b / a)) x' * psi t)
    (heq_t : ∀ᶠ t' in 𝓝 t, g (u x t') = expBasis C1 C2 (Real.sqrt (-b / a)) x * psi t')
    (heq_eta : g (u x (η t)) = expBasis C1 C2 (Real.sqrt (-b / a)) x * psi (η t))
    (hode : deriv psi t = psi t * f (psi (η t) / psi t)) :
    partialT u x t = a * partialX (fun x' t' ↦ deriv g (u x' t') * partialX u x' t') x t +
      b * g (u x t) + (g (u x t) / deriv g (u x t)) * f (g (u x (η t)) / g (u x t)) := by
  let lam := Real.sqrt (-b / a)
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab.ne
  have hac : a * (lam ^ 2) = -b := by
    dsimp [lam]; rw [Real.sq_sqrt (div_pos_of_mul_pos'' (by linarith)).le, mul_div_cancel₀ _ ha0]
  exact eq27_aux hac hPhi_ne hpsi_ne
    (fun x' ↦ (hasDerivAt_expBasis C1 C2 lam x').differentiableAt.hasDerivAt)
    (hasDerivAt_deriv_expBasis C1 C2 lam x) hg_diff hu_x hu_t hg_ne hpsi_diff heq_x heq_t
    heq_eta hode

/-- Exponential implicit functional separable solution (`2°`, `ab < 0`) for `w = u(x, qt)`. -/
theorem eq27_case2 {a b C1 C2 q : ℝ} {f g psi : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hab : a * b < 0) (hPhi_ne : expBasis C1 C2 (Real.sqrt (-b / a)) x ≠ 0) (hpsi_ne : psi t ≠ 0)
    (hg_diff : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ g (u x' t))
    (hu_x : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ (fun x'' ↦ u x'' t) x')
    (hu_t : DifferentiableAt ℝ (fun t' ↦ u x t') t)
    (hg_ne : deriv g (u x t) ≠ 0) (hpsi_diff : DifferentiableAt ℝ psi t)
    (heq_x : ∀ᶠ x' in 𝓝 x, g (u x' t) = expBasis C1 C2 (Real.sqrt (-b / a)) x' * psi t)
    (heq_t : ∀ᶠ t' in 𝓝 t, g (u x t') = expBasis C1 C2 (Real.sqrt (-b / a)) x * psi t')
    (heq_eta : g (u x (q * t)) = expBasis C1 C2 (Real.sqrt (-b / a)) x * psi (q * t))
    (hode : deriv psi t = psi t * f (psi (q * t) / psi t)) :
    partialT u x t = a * partialX (fun x' t' ↦ deriv g (u x' t') * partialX u x' t') x t +
      b * g (u x t) + (g (u x t) / deriv g (u x t)) * f (g (u x (q * t)) / g (u x t)) :=
  eq27_case2_general hab hPhi_ne hpsi_ne hg_diff hu_x hu_t hg_ne hpsi_diff heq_x heq_t heq_eta
    hode

/-! ### Non-vacuity checks on genuine explicit solutions -/

/-- Non-vacuity witness for the logarithmic-shift self-similar reduction with `q = 1/2`. -/
theorem eq20_nonvacuity {x t : ℝ} (ht : 0 < t) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ t' ^ (-1 : ℝ) * Real.exp (x' + 1 * Real.log t')
    partialT u x t = 1 * partialX (fun x' t' ↦ (u x' t') ^ (1 : ℝ) * partialX u x' t') x t +
      (u x t) ^ ((1 : ℝ) + 1) * (fun w ↦ -2 * w) (u x ((1 / 2 : ℝ) * t) / u x t) := by
  have heq : (fun x' t' ↦ t' ^ (-1 : ℝ) * Real.exp (x' + 1 * Real.log t')) =
      fun x' t' ↦ t' ^ (-(1 : ℝ) / 1) * Real.exp (x' + 1 * Real.log t') := by simp
  have heq' : (fun z' ↦ (Real.exp z') ^ (1 : ℝ) * deriv Real.exp z') =
      fun z' ↦ Real.exp (2 * z') := by
    ext z'; rw [Real.rpow_one, Real.deriv_exp, ← Real.exp_add, two_mul]
  rw [heq]
  refine eq20 (a := 1) (k := 1) (lam := 1) (q := 1 / 2) (f := fun w ↦ -2 * w) (phi := Real.exp)
    one_ne_zero ht (by norm_num) (Real.exp_ne_zero _) Real.differentiable_exp ?_ ?_
  · rw [heq']; exact (differentiableAt_id.const_mul 2).exp
  · dsimp only
    rw [heq']
    have hd : deriv (fun z' ↦ Real.exp (2 * z')) (x + 1 * Real.log t) =
        2 * Real.exp (2 * (x + 1 * Real.log t)) :=
      ((((hasDerivAt_id (x + 1 * Real.log t)).const_mul 2).exp).congr_deriv
        (by dsimp; ring)).deriv
    have hq : (1 / 2 : ℝ) ^ (-(1 : ℝ) / 1) *
        Real.exp (x + 1 * Real.log t + 1 * Real.log (1 / 2)) /
        Real.exp (x + 1 * Real.log t) = 1 := by
      rw [div_one, Real.rpow_neg_one, inv_div, Real.exp_add]
      simp only [one_mul]; rw [Real.exp_log (by norm_num)]; field_simp [Real.exp_ne_zero _]
    rw [hd, Real.deriv_exp, hq, div_one, one_mul, show (1 : ℝ) + 1 = 2 by norm_num,
      Real.rpow_two, sq, ← Real.exp_add]
    ring_nf

/-- Non-vacuity witness for the power-law functional separable PDE with `q = 1/2` and `0 < t`. -/
theorem eq21_nonvacuity {t : ℝ} (ht : 0 < t) :
    let f : ℝ → ℝ := fun z ↦ 2 * Real.sqrt (z / 3)
    let Phi : ℝ → ℝ → ℝ := fun x' t' ↦
      (t' ^ 2 + 10) - ((1 : ℝ) * ((1 : ℝ) + 1) / (2 * 1)) * x' ^ 2 + 0 * x' + 0
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ (Phi x' t') ^ ((1 : ℝ) / (1 + 1))
    partialT u 0 t = 1 * partialX (fun x' t' ↦ (u x' t') ^ (1 : ℝ) * partialX u x' t') 0 t + 1 +
      (u 0 t) ^ (-(1 : ℝ)) *
        f ((u 0 t) ^ ((1 : ℝ) + 1) - (u 0 ((1 / 2 : ℝ) * t)) ^ ((1 : ℝ) + 1)) := by
  refine eq21 (a := 1) (b := 1) (k := 1) (C1 := 0) (C2 := 0) (q := 1 / 2)
    (f := fun z ↦ 2 * Real.sqrt (z / 3)) (psi := fun t' ↦ t' ^ 2 + 10)
    one_ne_zero (by norm_num) (by norm_num; positivity) (by norm_num; positivity) (by fun_prop) ?_
  have hd : deriv (fun t' : ℝ ↦ t' ^ 2 + 10) t = 2 * t := by simp
  have hsub : (t ^ 2 + 10) - (((1 / 2 : ℝ) * t) ^ 2 + 10) = 3 * (t / 2) ^ 2 := by ring
  have hsq : Real.sqrt ((3 * (t / 2) ^ 2) / 3) = t / 2 := by
    rw [show 3 * (t / 2) ^ 2 / 3 = (t / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hd, hsub, hsq]; ring

/-- Non-vacuity witness for the implicit functional separable PDE (exponential `g`) with `q = 1/2`
and `0 < t`. -/
theorem eq26_nonvacuity {x t : ℝ} (ht : 0 < t) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦
      Real.log (t' ^ 2 + 10 - (-2 / (2 * 1)) * x' ^ 2 + 0 * x' + 1)
    partialT u x t = 1 * partialX (fun x' t' ↦ deriv Real.exp (u x' t') * partialX u x' t') x t +
      (-2) + (1 / deriv Real.exp (u x t)) *
        (fun z ↦ 4 * Real.sqrt (z / 3)) (Real.exp (u x t) - Real.exp (u x ((1 / 2 : ℝ) * t))) := by
  have hpos : ∀ x' t', 0 < t' ^ 2 + 10 - (-2 / (2 * (1 : ℝ))) * x' ^ 2 + 0 * x' + 1 := by
    intro x' t'; have hsq : 0 ≤ t' ^ 2 + x' ^ 2 := by positivity
    linarith
  refine eq26 (a := 1) (b := -2) (C1 := 0) (C2 := 1) (q := 1 / 2)
    (f := fun z ↦ 4 * Real.sqrt (z / 3)) (g := Real.exp) (psi := fun t' ↦ t' ^ 2 + 10)
    one_ne_zero (Eventually.of_forall fun _ ↦ Real.differentiableAt_exp)
    (Eventually.of_forall fun x' ↦ DifferentiableAt.log (by fun_prop) (hpos x' t).ne')
    (DifferentiableAt.log (by fun_prop) (hpos x t).ne')
    (by rw [Real.deriv_exp]; exact Real.exp_ne_zero _) (by fun_prop)
    (Eventually.of_forall fun x' ↦ Real.exp_log (hpos x' t))
    (Eventually.of_forall fun t' ↦ Real.exp_log (hpos x t'))
    (Real.exp_log (hpos x ((1 / 2 : ℝ) * t))) ?_
  have hd : deriv (fun t' : ℝ ↦ t' ^ 2 + 10) t = 2 * t := by simp
  have hsub : (t ^ 2 + 10) - (((1 / 2 : ℝ) * t) ^ 2 + 10) = 3 * (t / 2) ^ 2 := by ring
  have hsq : Real.sqrt ((3 * (t / 2) ^ 2) / 3) = t / 2 := by
    rw [show 3 * (t / 2) ^ 2 / 3 = (t / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hd, hsub, hsq]; ring

/-- Non-vacuity witness for the trigonometric implicit functional separable PDE (exponential `g`)
at `x = 0` with `q = 1/2`. -/
theorem eq27_case1_nonvacuity (t : ℝ) :
    let Phi : ℝ → ℝ := trigBasis 2 0 (Real.sqrt ((1 : ℝ) / 1))
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.log (Phi x' * Real.exp t')
    partialT u 0 t = 1 * partialX (fun x' t' ↦ deriv Real.exp (u x' t') * partialX u x' t') 0 t +
      1 * Real.exp (u 0 t) +
      (Real.exp (u 0 t) / deriv Real.exp (u 0 t)) *
        (fun _ ↦ (1 : ℝ)) (Real.exp (u 0 ((1 / 2 : ℝ) * t)) / Real.exp (u 0 t)) := by
  let Phi : ℝ → ℝ := trigBasis 2 0 (Real.sqrt ((1 : ℝ) / 1))
  have hPhi0 : 0 < Phi 0 := by dsimp [Phi]; simp
  have hnhds : ∀ᶠ x' in 𝓝 (0 : ℝ), 0 < Phi x' :=
    (continuous_iff_continuousAt.mpr fun x' ↦
      (hasDerivAt_trigBasis 2 0 (Real.sqrt ((1 : ℝ) / 1)) x').differentiableAt.continuousAt)
      |>.continuousAt.eventually (Ioi_mem_nhds hPhi0)
  have hdiff_Phi : Differentiable ℝ Phi := fun x' ↦
    (hasDerivAt_trigBasis 2 0 (Real.sqrt ((1 : ℝ) / 1)) x').differentiableAt
  refine eq27_case1 (a := 1) (b := 1) (C1 := 2) (C2 := 0) (q := 1 / 2)
    (f := fun _ ↦ 1) (g := Real.exp) (psi := Real.exp) (by norm_num) hPhi0.ne'
    (Real.exp_ne_zero t) (Eventually.of_forall fun _ ↦ Real.differentiableAt_exp)
    (hnhds.mono fun x' hx' ↦
      DifferentiableAt.log ((hdiff_Phi x').mul_const _) (mul_pos hx' (Real.exp_pos t)).ne')
    (DifferentiableAt.log (Real.differentiableAt_exp.const_mul _)
      (mul_pos hPhi0 (Real.exp_pos t)).ne')
    (by rw [Real.deriv_exp]; exact Real.exp_ne_zero _) Real.differentiableAt_exp
    (hnhds.mono fun x' hx' ↦ Real.exp_log (mul_pos hx' (Real.exp_pos t)))
    (Eventually.of_forall fun t' ↦ Real.exp_log (mul_pos hPhi0 (Real.exp_pos t')))
    (Real.exp_log (mul_pos hPhi0 (Real.exp_pos ((1 / 2 : ℝ) * t)))) ?_
  rw [Real.deriv_exp, mul_one]

end Papers.arxiv_2103_01666
