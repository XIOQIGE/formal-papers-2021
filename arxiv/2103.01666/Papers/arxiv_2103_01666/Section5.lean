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
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 5: Multi-Pantograph Equations, Derivative Delays, and Principle of Analogy

Formalizes Section 5 (`s:5`) of Polyanin and Sorokin, *Exact Solutions and Reductions of
Nonlinear Diffusion PDEs of Pantograph Type* (`arXiv:2103.01666v1`, lines 1113–1311), covering
Equations 37–41, the Principle of Analogy (`eq:xyzz` vs `eq:xyzzz`), Examples 1–2 (`bbb5`–`bbb8`),
and joint non-vacuity checks under standard Lean axioms.

## Main declarations

- `eq37`, `eq38`: multi-pantograph PDE reductions (`eq-z*` and exponential self-similar ansatz).
- `eq39_selfSimilar`, `eq39_travelingWave`: Equation 39 (`eq:yy`), parts `1°` and `2°`.
- `eq40`, `eq41`: Equations 40 (`eqqq`, `eqqq*`) and 41 with delayed transfer coefficients.
- `evalPantographOp`, `evalLocalOp`, `analogy_diag`, `principleOfAnalogy_powerSelfSimilar`,
  `principleOfAnalogy_powerSelfSimilar_local`, `principleOfAnalogy_logSelfSimilar`,
  `principleOfAnalogy_logSelfSimilar_local`: Principle of Analogy (`ss:5.3`).
- `ex1_local`, `ex1_pantograph`, `ex2_local`, `ex2_pantograph`: Examples 1 and 2 (`bbb5`–`bbb8`).

## Source correspondence

- `arXiv:2103.01666v1`, Section 5 (`s:5`), Subsections 5.1–5.3.

## Formalization notes

- In Equation 39 (`2°`, line 1190), `u(x, y) = U(z)` is a variable typo for `u(x, t) = U(z)`.
-/

public section

namespace Papers.arxiv_2103_01666

open Filter Topology

/-! ### Subsection 5.1: Nonlinear Multi-Pantograph Type PDEs (Equations 37–38) -/

/-- Equation 37 (`eq-z*`): for `n ≠ 1`, `0 < t`, and `∀ j, 0 < q j`, the multi-pantograph PDE
`u_t = a (u^k u_x)_x + u^n f(w_1/u, …, w_m/u)` with `w_j = u(p_j x, q_j t)` admits
`u(x, t) = t^(1/(1-n)) U(z)`, `z = x t^((n-k-1)/(2(1-n)))`, when `U` solves the reduced ODE. -/
theorem eq37 {m : ℕ} {a k n : ℝ} {p q : Fin m → ℝ} {f : (Fin m → ℝ) → ℝ} {U : ℝ → ℝ}
    {x t : ℝ} (hn : n ≠ 1) (ht : 0 < t) (hq : ∀ j, 0 < q j) (hU : Differentiable ℝ U)
    (hUk : DifferentiableAt ℝ (fun z' ↦ U z' ^ k * deriv U z')
      (x * t ^ ((n - k - 1) / (2 * (1 - n)))))
    (hode :
      (1 / (1 - n)) * U (x * t ^ ((n - k - 1) / (2 * (1 - n)))) +
        ((n - k - 1) / (2 * (1 - n))) * (x * t ^ ((n - k - 1) / (2 * (1 - n)))) *
          deriv U (x * t ^ ((n - k - 1) / (2 * (1 - n)))) =
        a * deriv (fun z' ↦ U z' ^ k * deriv U z') (x * t ^ ((n - k - 1) / (2 * (1 - n)))) +
          U (x * t ^ ((n - k - 1) / (2 * (1 - n)))) ^ n *
            f (fun j ↦ q j ^ (1 / (1 - n)) *
              U (p j * q j ^ ((n - k - 1) / (2 * (1 - n))) *
                (x * t ^ ((n - k - 1) / (2 * (1 - n))))) /
              U (x * t ^ ((n - k - 1) / (2 * (1 - n)))))) :
    let alpha : ℝ := 1 / (1 - n)
    let r : ℝ := (n - k - 1) / (2 * (1 - n))
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ t' ^ alpha * U (x' * t' ^ r)
    let w : Fin m → ℝ → ℝ → ℝ := fun j x' t' ↦ u (p j * x') (q j * t')
    partialT u x t =
      a * partialX (fun x' t' ↦ u x' t' ^ k * partialX u x' t') x t +
        u x t ^ n * f (fun j ↦ w j x t / u x t) := by
  intro alpha r u w
  set z : ℝ := x * t ^ r; set T : ℝ := t ^ (alpha - 1); set C : ℝ := t ^ (alpha * k + alpha + r)
  have h1n : 1 - n ≠ 0 := sub_ne_zero.mpr hn.symm
  have hta : 0 < t ^ alpha := Real.rpow_pos_of_pos ht alpha
  have hT := partialT_rpow_selfSimilar (U := U) (α := alpha) (r := r) (x := x) (t := t)
    ht hU.differentiableAt
  have hflux_eq : ∀ x', u x' t ^ k * partialX u x' t =
      C * (U (x' * t ^ r) ^ k * deriv U (x' * t ^ r)) := fun x' ↦ by
    have hx' : partialX u x' t = t ^ (alpha + r) * deriv U (x' * t ^ r) :=
      partialX_rpow_selfSimilar ht hU.differentiableAt
    dsimp only [u]; rw [mul_rpow_of_pos_left hta _ k, ← Real.rpow_mul ht.le, hx']
    rw [show t ^ (alpha * k) * U (x' * t ^ r) ^ k * (t ^ (alpha + r) * deriv U (x' * t ^ r)) =
        (t ^ (alpha * k) * t ^ (alpha + r)) * (U (x' * t ^ r) ^ k * deriv U (x' * t ^ r)) from
        by ring, ← Real.rpow_add ht]
    exact congrArg (· * _) (congrArg (t ^ ·) (by ring))
  have hflux_deriv : HasDerivAt (fun x' ↦ u x' t ^ k * partialX u x' t)
      (T * deriv (fun z' ↦ U z' ^ k * deriv U z') z) x := by
    have hlin := ((hasDerivAt_id' x).mul_const (t ^ r)).congr_deriv (one_mul _)
    rw [funext hflux_eq]; refine ((hUk.hasDerivAt.comp x hlin).const_mul C).congr_deriv ?_
    have htp : C * t ^ r = T := by
      dsimp [C]; rw [← Real.rpow_add ht]
      exact congrArg (t ^ ·) (by dsimp [alpha, r]; field_simp; ring)
    rw [← mul_assoc, mul_right_comm, htp]
  have hXX := partialX_of_hasDerivAt (u := fun x' t' ↦ u x' t' ^ k * partialX u x' t') hflux_deriv
  have hun : u x t ^ n = T * U z ^ n := by
    dsimp only [u]; rw [mul_rpow_of_pos_left hta _ n, ← Real.rpow_mul ht.le]
    exact congrArg (· * U z ^ n) (congrArg (t ^ ·) (by dsimp [alpha]; field_simp; ring))
  have hratio : (fun j ↦ w j x t / u x t) =
      fun j ↦ q j ^ alpha * U (p j * q j ^ r * z) / U z := by
    ext j; dsimp only [u, w]
    rw [Real.mul_rpow (hq j).le ht.le, show (p j * x) * (q j * t) ^ r = p j * q j ^ r * z from by
      rw [Real.mul_rpow (hq j).le ht.le]; dsimp [z]; ring,
      show q j ^ alpha * t ^ alpha * U (p j * q j ^ r * z) =
        t ^ alpha * (q j ^ alpha * U (p j * q j ^ r * z)) from by ring]
    exact mul_div_mul_left _ _ hta.ne'
  rw [hT, hXX, hun, hratio]; have hmul := congrArg (T * ·) hode; linarith

/-- Equation 38: the multi-pantograph PDE `u_t = a (u^k u_x)_x + u f(w_1/u, …, w_m/u)`
with `w_j = u(p_j x, t)` admits `u(x, t) = exp(2 λ t) U(exp(-k λ t) x)`. -/
theorem eq38 {m : ℕ} {a k lam : ℝ} {p : Fin m → ℝ} {f : (Fin m → ℝ) → ℝ} {U : ℝ → ℝ}
    {x t : ℝ} (hU : Differentiable ℝ U)
    (hUk : DifferentiableAt ℝ (fun z' ↦ U z' ^ k * deriv U z') (Real.exp (-k * lam * t) * x))
    (hode :
      2 * lam * U (Real.exp (-k * lam * t) * x) -
        k * lam * (Real.exp (-k * lam * t) * x) * deriv U (Real.exp (-k * lam * t) * x) =
        a * deriv (fun z' ↦ U z' ^ k * deriv U z') (Real.exp (-k * lam * t) * x) +
          U (Real.exp (-k * lam * t) * x) *
            f (fun j ↦ U (p j * (Real.exp (-k * lam * t) * x)) /
              U (Real.exp (-k * lam * t) * x))) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (2 * lam * t') * U (Real.exp (-k * lam * t') * x')
    let w : Fin m → ℝ → ℝ → ℝ := fun j x' t' ↦ u (p j * x') t'
    partialT u x t =
      a * partialX (fun x' t' ↦ u x' t' ^ k * partialX u x' t') x t +
        u x t * f (fun j ↦ w j x t / u x t) := by
  intro u w; set z : ℝ := Real.exp (-k * lam * t) * x
  set E2 : ℝ := Real.exp (2 * lam * t); set Ek : ℝ := Real.exp (-k * lam * t)
  set C : ℝ := Real.exp ((k + 2) * lam * t)
  have hT := partialT_exp_selfSimilar (U := U) (k := k) (lam := lam) (x := x) (t := t)
    hU.differentiableAt
  have hflux_eq : ∀ x', u x' t ^ k * partialX u x' t =
      C * (U (Ek * x') ^ k * deriv U (Ek * x')) := fun x' ↦ by
    have hx' : partialX u x' t = Real.exp ((2 - k) * lam * t) * deriv U (Ek * x') :=
      partialX_exp_selfSimilar hU.differentiableAt
    have hpow : u x' t ^ k = Real.exp (2 * k * lam * t) * U (Ek * x') ^ k := by
      dsimp only [u]; rw [mul_rpow_of_pos_left (Real.exp_pos _) _ k,
        Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      exact congrArg (· * U (Ek * x') ^ k) (congrArg Real.exp (by ring))
    rw [hpow, hx', show Real.exp (2 * k * lam * t) * U (Ek * x') ^ k *
        (Real.exp ((2 - k) * lam * t) * deriv U (Ek * x')) =
        (Real.exp (2 * k * lam * t) * Real.exp ((2 - k) * lam * t)) *
          (U (Ek * x') ^ k * deriv U (Ek * x')) from by ring, ← Real.exp_add]
    exact congrArg (· * _) (congrArg Real.exp (by ring))
  have hflux_deriv : HasDerivAt (fun x' ↦ u x' t ^ k * partialX u x' t)
      (E2 * deriv (fun z' ↦ U z' ^ k * deriv U z') z) x := by
    have hlin := ((hasDerivAt_id' x).const_mul Ek).congr_deriv (mul_one Ek)
    rw [funext hflux_eq]; refine ((hUk.hasDerivAt.comp x hlin).const_mul C).congr_deriv ?_
    have hexp2 : C * Ek = E2 := by
      dsimp [C, Ek, E2]; rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
    rw [← mul_assoc, mul_right_comm, hexp2]
  have hXX := partialX_of_hasDerivAt (u := fun x' t' ↦ u x' t' ^ k * partialX u x' t') hflux_deriv
  have hratio : (fun j ↦ w j x t / u x t) = fun j ↦ U (p j * z) / U z := by
    ext j; dsimp only [u, w, z]; rw [show Ek * (p j * x) = p j * (Ek * x) from by ring]
    exact mul_div_mul_left _ _ (Real.exp_ne_zero _)
  rw [hT, hXX, hratio]; have hmul := congrArg (E2 * ·) hode
  have hu_eq : u x t = E2 * U z := rfl; rw [hu_eq]; linarith

/-! ### Subsection 5.2: Argument Dilation in the Derivative (Equations 39–41) -/

/-- Equation 39 (`eq:yy`, `1°`): for `0 < t` and `0 < q`, `u_t = (G(u, w) u_x)_x` with
`w = u(p x, q t)` admits `u(x, t) = U(x t^(-1/2))` when `(G(U, W) U')' + (1/2) z U' = 0`. -/
theorem eq39_selfSimilar {p q : ℝ} {G : ℝ → ℝ → ℝ} {U : ℝ → ℝ} {x t : ℝ}
    (ht : 0 < t) (hq : 0 < q) (hU : Differentiable ℝ U)
    (hG : DifferentiableAt ℝ
      (fun z' ↦ G (U z') (U (p * q ^ (-(1 / 2 : ℝ)) * z')) * deriv U z')
      (x * t ^ (-(1 / 2 : ℝ))))
    (hode :
      deriv (fun z' ↦ G (U z') (U (p * q ^ (-(1 / 2 : ℝ)) * z')) * deriv U z')
        (x * t ^ (-(1 / 2 : ℝ))) +
        (1 / 2 : ℝ) * (x * t ^ (-(1 / 2 : ℝ))) * deriv U (x * t ^ (-(1 / 2 : ℝ))) = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ U (x' * t' ^ (-(1 / 2 : ℝ)))
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') (q * t')
    partialT u x t = partialX (fun x' t' ↦ G (u x' t') (w x' t') * partialX u x' t') x t := by
  intro u w; set r : ℝ := -(1 / 2 : ℝ); set z : ℝ := x * t ^ r; set s : ℝ := p * q ^ r
  have hT : partialT u x t = t⁻¹ * (r * z * deriv U z) := by
    rw [partialT_of_hasDerivAt (u := u) (hU.differentiableAt.hasDerivAt.comp t
      ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul x))]
    have htr : t⁻¹ * t ^ r = t ^ (r - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; ring_nf
    rw [show deriv U z * (x * (r * t ^ (r - 1))) = r * x * t ^ (r - 1) * deriv U z from by ring,
      ← htr]; dsimp [z]; ring
  have hux : ∀ x', partialX u x' t = t ^ r * deriv U (x' * t ^ r) := fun x' ↦ by
    have hlin := ((hasDerivAt_id' x').mul_const (t ^ r)).congr_deriv (one_mul _)
    rw [partialX_of_hasDerivAt (u := u) (hU.differentiableAt.hasDerivAt.comp x' hlin)]; ring
  have hflux_eq : ∀ x', G (u x' t) (w x' t) * partialX u x' t =
      t ^ r * (G (U (x' * t ^ r)) (U (s * (x' * t ^ r))) * deriv U (x' * t ^ r)) := fun x' ↦ by
    have hw' : w x' t = U (s * (x' * t ^ r)) := by
      dsimp only [u, w, s]; congr 1; rw [Real.mul_rpow hq.le ht.le]; ring
    rw [hw', hux x']; dsimp only [u]; ring
  have hflux_deriv : HasDerivAt (fun x' ↦ G (u x' t) (w x' t) * partialX u x' t)
      (t⁻¹ * deriv (fun z' ↦ G (U z') (U (s * z')) * deriv U z') z) x := by
    have hlin := ((hasDerivAt_id' x).mul_const (t ^ r)).congr_deriv (one_mul _)
    rw [funext hflux_eq]; refine ((hG.hasDerivAt.comp x hlin).const_mul (t ^ r)).congr_deriv ?_
    have h2r : t ^ r * t ^ r = t⁻¹ := by
      rw [← Real.rpow_add ht]; dsimp [r]; norm_num; exact Real.rpow_neg_one t
    rw [← mul_assoc, mul_right_comm, h2r]
  rw [hT, partialX_of_hasDerivAt (u := fun x' t' ↦ G (u x' t') (w x' t') * partialX u x' t')
    hflux_deriv]
  have hmul := congrArg (t⁻¹ * ·) hode; dsimp [r]; linarith

/-- Equation 39 (`eq:yy`, `2°`): for `q = p`, `u_t = (G(u, w) u_x)_x` with `w = u(p x, p t)`
admits `u(x, t) = U(k x - λ t)` when `k^2 G(U(z), U(pz)) U'(z) + λ U(z) = C`. -/
theorem eq39_travelingWave {p k lam C : ℝ} {G : ℝ → ℝ → ℝ} {U : ℝ → ℝ} {x t : ℝ}
    (hU : Differentiable ℝ U)
    (hode : ∀ z', k ^ 2 * G (U z') (U (p * z')) * deriv U z' + lam * U z' = C) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ U (k * x' - lam * t')
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') (p * t')
    partialT u x t = partialX (fun x' t' ↦ G (u x' t') (w x' t') * partialX u x' t') x t := by
  intro u w; set z : ℝ := k * x - lam * t
  have hT := partialT_travelingWave (U := U) (k := k) (lam := lam) (x := x) (t := t)
    hU.differentiableAt
  by_cases hk : k = 0
  · subst hk
    have hflux0 : (fun x' ↦ G (u x' t) (w x' t) * partialX u x' t) = fun _ ↦ 0 := by
      ext x'; rw [partialX_travelingWave hU.differentiableAt]; simp
    have h1 : HasDerivAt (fun z' ↦ lam * U z') (lam * deriv U z) z :=
      hU.differentiableAt.hasDerivAt.const_mul lam
    rw [show (fun z' ↦ lam * U z') = fun _ ↦ C from by ext z'; simpa using hode z'] at h1
    have hd : lam * deriv U z = 0 := h1.unique (hasDerivAt_const z C)
    rw [hT, partialX_apply, hflux0, deriv_const]; linarith
  · have hflux_eq : ∀ x', G (u x' t) (w x' t) * partialX u x' t =
        k⁻¹ * (C - lam * U (k * x' - lam * t)) := fun x' ↦ by
      set z' : ℝ := k * x' - lam * t
      have hw' : w x' t = U (p * z') := by dsimp [u, w, z']; ring_nf
      rw [hw', partialX_travelingWave hU.differentiableAt]
      calc G (u x' t) (U (p * z')) * (k * deriv U z')
          = k⁻¹ * (k ^ 2 * G (U z') (U (p * z')) * deriv U z') := by dsimp [u, z']; field_simp
        _ = k⁻¹ * (C - lam * U z') := by rw [eq_sub_of_add_eq (hode z')]
    have hlin := (((hasDerivAt_id' x).const_mul k).congr_deriv (mul_one k)).sub_const (lam * t)
    have hdiff : HasDerivAt (fun x' ↦ G (u x' t) (w x' t) * partialX u x' t)
        (-lam * deriv U z) x := by
      rw [funext hflux_eq]
      exact ((((hU.differentiableAt.hasDerivAt.comp x hlin).const_mul lam).const_sub
        C).const_mul k⁻¹).congr_deriv (by field_simp; ring)
    rw [hT, partialX_of_hasDerivAt
      (u := fun x' t' ↦ G (u x' t') (w x' t') * partialX u x' t') hdiff]

private theorem logSelfSimilar_flux_partialX {lam mu x t : ℝ} {U G : ℝ → ℝ} {A : ℝ → ℝ → ℝ}
    (hmu : mu ≠ 0) (ht : 0 < t) (hU : Differentiable ℝ U)
    (hG : DifferentiableAt ℝ (fun z' ↦ G z' * deriv U z') (x * t ^ ((lam - mu) / (2 * mu))))
    (hA : ∀ x', A x' t = t ^ (-(lam / mu)) * G (x' * t ^ ((lam - mu) / (2 * mu)))) :
    let r : ℝ := (lam - mu) / (2 * mu)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ U (x' * t' ^ r) - (1 / mu) * Real.log t'
    partialX (fun x' t' ↦ A x' t' * partialX u x' t') x t =
      t⁻¹ * deriv (fun z' ↦ G z' * deriv U z') (x * t ^ r) := by
  intro r u; set E : ℝ := t ^ (-(lam / mu) + r)
  have hu : u = fun x' t' ↦ U (x' * t' ^ r) + -(1 / mu) * Real.log t' := by ext x' t'; ring
  have hflux_eq : ∀ x', A x' t * partialX u x' t = E * (G (x' * t ^ r) * deriv U (x' * t ^ r)) :=
    fun x' ↦ by
      have hx' : partialX u x' t = t ^ r * deriv U (x' * t ^ r) := by
        rw [hu]; exact partialX_log_selfSimilar hU.differentiableAt
      rw [hA x', hx', show t ^ (-(lam / mu)) * G (x' * t ^ r) * (t ^ r * deriv U (x' * t ^ r)) =
        (t ^ (-(lam / mu)) * t ^ r) * (G (x' * t ^ r) * deriv U (x' * t ^ r)) from by ring,
        ← Real.rpow_add ht]
  have hlin := ((hasDerivAt_id' x).mul_const (t ^ r)).congr_deriv (one_mul _)
  refine partialX_of_hasDerivAt (u := fun x' t' ↦ A x' t' * partialX u x' t') ?_
  rw [funext hflux_eq]; refine ((hG.hasDerivAt.comp x hlin).const_mul E).congr_deriv ?_
  have hexp_t : E * t ^ r = t⁻¹ := by
    dsimp [E]; rw [← Real.rpow_add ht,
      show -(lam / mu) + r + r = -1 from by dsimp [r]; field_simp; ring, Real.rpow_neg_one]
  rw [← mul_assoc, mul_right_comm, hexp_t]

/-- Equation 40 (`eqqq`, `eqqq*`): for `μ ≠ 0`, `0 < t`, and `0 < q`,
`u_t = a (exp(λ w) u_x)_x + exp(μ u) f(u - w)` with `w = u(p x, q t)` admits
`u(x, t) = U(z) - (1/μ) ln t`, `z = x t^((λ-μ)/(2μ))`. -/
theorem eq40 {a lam mu p q : ℝ} {f U : ℝ → ℝ} {x t : ℝ}
    (hmu : mu ≠ 0) (ht : 0 < t) (hq : 0 < q) (hU : Differentiable ℝ U)
    (hUe : DifferentiableAt ℝ
      (fun z' ↦ Real.exp (lam * U (p * q ^ ((lam - mu) / (2 * mu)) * z')) * deriv U z')
      (x * t ^ ((lam - mu) / (2 * mu))))
    (hode :
      ((lam - mu) / (2 * mu)) * (x * t ^ ((lam - mu) / (2 * mu))) *
          deriv U (x * t ^ ((lam - mu) / (2 * mu))) - 1 / mu =
        a * q ^ (-(lam / mu)) *
          deriv (fun z' ↦
            Real.exp (lam * U (p * q ^ ((lam - mu) / (2 * mu)) * z')) * deriv U z')
            (x * t ^ ((lam - mu) / (2 * mu))) +
          Real.exp (mu * U (x * t ^ ((lam - mu) / (2 * mu)))) *
            f (U (x * t ^ ((lam - mu) / (2 * mu))) -
              U (p * q ^ ((lam - mu) / (2 * mu)) * (x * t ^ ((lam - mu) / (2 * mu)))) +
              (1 / mu) * Real.log q)) :
    let r : ℝ := (lam - mu) / (2 * mu)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ U (x' * t' ^ r) - (1 / mu) * Real.log t'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') (q * t')
    partialT u x t =
      a * partialX (fun x' t' ↦ Real.exp (lam * w x' t') * partialX u x' t') x t +
        Real.exp (mu * u x t) * f (u x t - w x t) := by
  intro r u w; set z : ℝ := x * t ^ r; set s : ℝ := p * q ^ r
  have hu : u = fun x' t' ↦ U (x' * t' ^ r) + -(1 / mu) * Real.log t' := by ext x' t'; ring
  have hT : partialT u x t = t⁻¹ * (r * z * deriv U z - 1 / mu) := by
    rw [hu, partialT_log_selfSimilar ht hU.differentiableAt]; ring
  have hw_eq : ∀ x', w x' t =
      U (s * (x' * t ^ r)) - (1 / mu) * Real.log q - (1 / mu) * Real.log t := fun x' ↦ by
    dsimp only [u, w, s]; rw [Real.mul_rpow hq.le ht.le, Real.log_mul hq.ne' ht.ne']; ring_nf
  have hA : ∀ x', Real.exp (lam * w x' t) =
      t ^ (-(lam / mu)) * (q ^ (-(lam / mu)) * Real.exp (lam * U (s * (x' * t ^ r)))) :=
    fun x' ↦ by
      rw [hw_eq x']; conv_rhs => rw [Real.rpow_def_of_pos ht, Real.rpow_def_of_pos hq,
        ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
  have hXX := logSelfSimilar_flux_partialX (lam := lam)
    (A := fun x' t' ↦ Real.exp (lam * w x' t'))
    (G := fun z' ↦ q ^ (-(lam / mu)) * Real.exp (lam * U (s * z'))) hmu ht hU
    (by simpa [mul_assoc] using hUe.const_mul (q ^ (-(lam / mu)))) hA
  have hderiv_c :
      deriv (fun z' ↦ q ^ (-(lam / mu)) * Real.exp (lam * U (s * z')) * deriv U z') z =
      q ^ (-(lam / mu)) * deriv (fun z' ↦ Real.exp (lam * U (s * z')) * deriv U z') z := by
    simp [mul_assoc, deriv_const_mul (q ^ (-(lam / mu))) hUe]
  have hexpu : Real.exp (mu * u x t) = t⁻¹ * Real.exp (mu * U z) := by
    dsimp only [u]; rw [show mu * (U z - 1 / mu * Real.log t) = -Real.log t + mu * U z from
      by field_simp; ring, Real.exp_add, Real.exp_neg, Real.exp_log ht]
  have hdiff : u x t - w x t = U z - U (s * z) + (1 / mu) * Real.log q := by
    rw [hw_eq x]; dsimp only [u, z]; ring
  rw [hT]; dsimp only at hXX; rw [hXX, hderiv_c, hexpu, hdiff]
  have hmul := congrArg (t⁻¹ * ·) hode; linarith

/-- Equation 41: for `μ ≠ 0`, `0 < t`, and `0 < q`,
`u_t = (exp(λ u) g(u - w) u_x)_x + exp(μ u) f(u - w)` with `w = u(p x, q t)` admits
`u(x, t) = U(z) - (1/μ) ln t`, `z = x t^((λ-μ)/(2μ))`. -/
theorem eq41 {lam mu p q : ℝ} {f g U : ℝ → ℝ} {x t : ℝ}
    (hmu : mu ≠ 0) (ht : 0 < t) (hq : 0 < q) (hU : Differentiable ℝ U)
    (hUg : DifferentiableAt ℝ
      (fun z' ↦ Real.exp (lam * U z') *
        g (U z' - U (p * q ^ ((lam - mu) / (2 * mu)) * z') + (1 / mu) * Real.log q) *
        deriv U z')
      (x * t ^ ((lam - mu) / (2 * mu))))
    (hode :
      ((lam - mu) / (2 * mu)) * (x * t ^ ((lam - mu) / (2 * mu))) *
          deriv U (x * t ^ ((lam - mu) / (2 * mu))) - 1 / mu =
        deriv (fun z' ↦ Real.exp (lam * U z') *
            g (U z' - U (p * q ^ ((lam - mu) / (2 * mu)) * z') + (1 / mu) * Real.log q) *
            deriv U z')
          (x * t ^ ((lam - mu) / (2 * mu))) +
          Real.exp (mu * U (x * t ^ ((lam - mu) / (2 * mu)))) *
            f (U (x * t ^ ((lam - mu) / (2 * mu))) -
              U (p * q ^ ((lam - mu) / (2 * mu)) * (x * t ^ ((lam - mu) / (2 * mu)))) +
              (1 / mu) * Real.log q)) :
    let r : ℝ := (lam - mu) / (2 * mu)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ U (x' * t' ^ r) - (1 / mu) * Real.log t'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') (q * t')
    partialT u x t =
      partialX (fun x' t' ↦ Real.exp (lam * u x' t') * g (u x' t' - w x' t') *
          partialX u x' t') x t +
        Real.exp (mu * u x t) * f (u x t - w x t) := by
  intro r u w; set z : ℝ := x * t ^ r; set s : ℝ := p * q ^ r
  have hu : u = fun x' t' ↦ U (x' * t' ^ r) + -(1 / mu) * Real.log t' := by ext x' t'; ring
  have hT : partialT u x t = t⁻¹ * (r * z * deriv U z - 1 / mu) := by
    rw [hu, partialT_log_selfSimilar ht hU.differentiableAt]; ring
  have hdiff_eq : ∀ x', u x' t - w x' t =
      U (x' * t ^ r) - U (s * (x' * t ^ r)) + (1 / mu) * Real.log q := fun x' ↦ by
    dsimp only [u, w, s]; rw [Real.mul_rpow hq.le ht.le, Real.log_mul hq.ne' ht.ne']; ring_nf
  have hA : ∀ x', Real.exp (lam * u x' t) * g (u x' t - w x' t) =
      t ^ (-(lam / mu)) * (Real.exp (lam * U (x' * t ^ r)) *
        g (U (x' * t ^ r) - U (s * (x' * t ^ r)) + (1 / mu) * Real.log q)) := fun x' ↦ by
    rw [hdiff_eq x']; have hexpu : Real.exp (lam * u x' t) =
        t ^ (-(lam / mu)) * Real.exp (lam * U (x' * t ^ r)) := by
      dsimp only [u]; conv_rhs => rw [Real.rpow_def_of_pos ht, ← Real.exp_add]
      congr 1; ring
    rw [hexpu]; ring
  have hXX := logSelfSimilar_flux_partialX (lam := lam)
    (A := fun x' t' ↦ Real.exp (lam * u x' t') * g (u x' t' - w x' t'))
    (G := fun z' ↦ Real.exp (lam * U z') * g (U z' - U (s * z') + (1 / mu) * Real.log q))
    hmu ht hU hUg hA
  have hexpu : Real.exp (mu * u x t) = t⁻¹ * Real.exp (mu * U z) := by
    dsimp only [u]; rw [show mu * (U z - 1 / mu * Real.log t) = -Real.log t + mu * U z from
      by field_simp; ring, Real.exp_add, Real.exp_neg, Real.exp_log ht]
  rw [hT]; dsimp only at hXX; rw [hXX, hexpu, hdiff_eq x]
  have hmul := congrArg (t⁻¹ * ·) hode; linarith

/-! ### Subsection 5.3: Principle of Analogy of Solutions and Examples 1–2 -/

/-- Second-order pantograph differential operator evaluation (`eq:xyzz`) at `(x, t)` for
`w(x', t') = u(p * x', q * t')`. -/
@[expose] noncomputable def evalPantographOp
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (p q : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  F x t (u x t) (partialX u x t) (partialT u x t) (partialXX u x t)
    (u (p * x) (q * t)) (partialX (fun x' t' ↦ u (p * x') (q * t')) x t)
    (partialT (fun x' t' ↦ u (p * x') (q * t')) x t)
    (partialXX (fun x' t' ↦ u (p * x') (q * t')) x t)

/-- Second-order local (non-delayed) PDE evaluation (`eq:xyzzz`) obtained by setting `w = u`. -/
@[expose] noncomputable def evalLocalOp
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  F x t (u x t) (partialX u x t) (partialT u x t) (partialXX u x t)
    (u x t) (partialX u x t) (partialT u x t) (partialXX u x t)

/-- Definitional equation for `evalPantographOp`. -/
theorem evalPantographOp_def (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (p q : ℝ) (u : ℝ → ℝ → ℝ) :
    evalPantographOp F p q u = fun x t ↦
      F x t (u x t) (partialX u x t) (partialT u x t) (partialXX u x t)
        (u (p * x) (q * t)) (partialX (fun x' t' ↦ u (p * x') (q * t')) x t)
        (partialT (fun x' t' ↦ u (p * x') (q * t')) x t)
        (partialXX (fun x' t' ↦ u (p * x') (q * t')) x t) := rfl

/-- Evaluates `evalPantographOp` at `(x, t)`. -/
@[simp] theorem evalPantographOp_apply (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (p q : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    evalPantographOp F p q u x t =
      F x t (u x t) (partialX u x t) (partialT u x t) (partialXX u x t)
        (u (p * x) (q * t)) (partialX (fun x' t' ↦ u (p * x') (q * t')) x t)
        (partialT (fun x' t' ↦ u (p * x') (q * t')) x t)
        (partialXX (fun x' t' ↦ u (p * x') (q * t')) x t) := rfl

/-- Definitional equation for `evalLocalOp`. -/
theorem evalLocalOp_def (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    evalLocalOp F u = fun x t ↦
      F x t (u x t) (partialX u x t) (partialT u x t) (partialXX u x t)
        (u x t) (partialX u x t) (partialT u x t) (partialXX u x t) := rfl

/-- Evaluates `evalLocalOp` at `(x, t)`. -/
@[simp] theorem evalLocalOp_apply (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    evalLocalOp F u x t =
      F x t (u x t) (partialX u x t) (partialT u x t) (partialXX u x t)
        (u x t) (partialX u x t) (partialT u x t) (partialXX u x t) := rfl

/-- For `(p, q) = (1, 1)`, the pantograph PDE `eq:xyzz` collapses to `eq:xyzzz`. -/
theorem analogy_diag (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    evalPantographOp F 1 1 u x t = evalLocalOp F u x t := by
  simp [evalPantographOp, evalLocalOp]

private theorem partialX_dilate {u : ℝ → ℝ → ℝ} {p q x t : ℝ}
    (hu : DifferentiableAt ℝ (fun x'' ↦ u x'' (q * t)) (p * x)) :
    partialX (fun x' t' ↦ u (p * x') (q * t')) x t = p * partialX u (p * x) (q * t) := by
  have hlin := ((hasDerivAt_id' x).const_mul p).congr_deriv (mul_one p)
  rw [partialX_of_hasDerivAt (u := fun x' t' ↦ u (p * x') (q * t')) (hu.hasDerivAt.comp x hlin),
    partialX_apply]; ring

private theorem partialT_dilate {u : ℝ → ℝ → ℝ} {p q x t : ℝ}
    (hu : DifferentiableAt ℝ (fun t'' ↦ u (p * x) t'') (q * t)) :
    partialT (fun x' t' ↦ u (p * x') (q * t')) x t = q * partialT u (p * x) (q * t) := by
  have hlin := ((hasDerivAt_id' t).const_mul q).congr_deriv (mul_one q)
  rw [partialT_of_hasDerivAt (u := fun x' t' ↦ u (p * x') (q * t')) (hu.hasDerivAt.comp t hlin),
    partialT_apply]; ring

private theorem partialXX_dilate {u : ℝ → ℝ → ℝ} {p q x t : ℝ}
    (hu : Differentiable ℝ (fun x'' ↦ u x'' (q * t)))
    (hu' : DifferentiableAt ℝ (fun x'' ↦ partialX u x'' (q * t)) (p * x)) :
    partialXX (fun x' t' ↦ u (p * x') (q * t')) x t = p ^ 2 * partialXX u (p * x) (q * t) := by
  have h1 : ∀ᶠ x' in 𝓝 x, HasDerivAt (fun x'' ↦ u (p * x'') (q * t))
      (p * partialX u (p * x') (q * t)) x' := Eventually.of_forall fun x' ↦ by
    have hlin := ((hasDerivAt_id' x').const_mul p).congr_deriv (mul_one p)
    refine ((hu.differentiableAt (x := p * x')).hasDerivAt.comp x' hlin).congr_deriv ?_
    rw [partialX_apply]; ring
  have hlinx := ((hasDerivAt_id' x).const_mul p).congr_deriv (mul_one p)
  have h2 : HasDerivAt (fun x' ↦ p * partialX u (p * x') (q * t))
      (p ^ 2 * partialXX u (p * x) (q * t)) x := by
    refine ((hu'.hasDerivAt.comp x hlinx).const_mul p).congr_deriv ?_
    rw [partialXX_apply]; ring
  exact partialXX_of_eventually_hasDerivAt (u := fun x' t' ↦ u (p * x') (q * t')) h1 h2

/-- Principle of Analogy (`ss:5.3`, `eq:xyzz`, power-law self-similar scaling for second-order
PDEs in `(x, t, u, u_x, u_t, u_{xx}, w, w_x, w_t, w_{xx})`): if `F` is scale-covariant with
weight `t^γ` under `u(x, t) = t^α U(x t^r)`, then `evalPantographOp F p q u x t` equals
`t^γ` times the reduced 1D pantograph ODE expression. -/
theorem principleOfAnalogy_powerSelfSimilar
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    {alpha r gamma p q x t : ℝ} {U : ℝ → ℝ}
    (ht : 0 < t) (hq : 0 < q) (hU : Differentiable ℝ U)
    (hU' : DifferentiableAt ℝ (deriv U) (x * t ^ r))
    (hU'' : DifferentiableAt ℝ (deriv U) (p * q ^ r * (x * t ^ r)))
    (hcov : ∀ (z t' u0 u1 ut0 u2 w0 w1 wt0 w2 : ℝ), 0 < t' →
      F (z * t' ^ (-r)) t' (t' ^ alpha * u0) (t' ^ (alpha + r) * u1)
        (t' ^ (alpha - 1) * ut0) (t' ^ (alpha + 2 * r) * u2)
        (t' ^ alpha * w0) (t' ^ (alpha + r) * w1)
        (t' ^ (alpha - 1) * wt0) (t' ^ (alpha + 2 * r) * w2) =
        t' ^ gamma * F z 1 u0 u1 ut0 u2 w0 w1 wt0 w2) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ t' ^ alpha * U (x' * t' ^ r)
    let z : ℝ := x * t ^ r
    let sz : ℝ := p * q ^ r * z
    evalPantographOp F p q u x t =
      t ^ gamma * F z 1
        (U z) (deriv U z) (alpha * U z + r * z * deriv U z) (deriv (deriv U) z)
        (q ^ alpha * U sz) (p * q ^ (alpha + r) * deriv U sz)
        (q ^ alpha * (alpha * U sz + r * sz * deriv U sz))
        (p ^ 2 * q ^ (alpha + 2 * r) * deriv (deriv U) sz) := by
  intro u z sz; have hqt : 0 < q * t := mul_pos hq ht
  have hsz_eq : (p * x) * (q * t) ^ r = sz := by
    rw [Real.mul_rpow hq.le ht.le]; dsimp [sz, z]; ring
  have hwd_x : DifferentiableAt ℝ (fun x'' ↦ u x'' (q * t)) (p * x) :=
    ((hU.differentiableAt.hasDerivAt.comp (p * x)
      ((hasDerivAt_id' (p * x)).mul_const ((q * t) ^ r))).const_mul _).differentiableAt
  have hwd_t : DifferentiableAt ℝ (fun t'' ↦ u (p * x) t'') (q * t) :=
    (Real.hasDerivAt_rpow_const (Or.inl hqt.ne')).differentiableAt.mul (hU.differentiableAt.comp _
      ((Real.hasDerivAt_rpow_const (Or.inl hqt.ne')).const_mul (p * x)).differentiableAt)
  have hwd_xx : Differentiable ℝ (fun x'' ↦ u x'' (q * t)) := fun x'' ↦
    ((hU.differentiableAt.hasDerivAt.comp x''
      ((hasDerivAt_id' x'').mul_const ((q * t) ^ r))).const_mul _).differentiableAt
  have hwd_x2 : DifferentiableAt ℝ (fun x'' ↦ partialX u x'' (q * t)) (p * x) := by
    rw [show (fun x'' ↦ partialX u x'' (q * t)) =
      fun x'' ↦ (q * t) ^ (alpha + r) * deriv U (x'' * (q * t) ^ r) from
      funext fun x'' ↦ partialX_rpow_selfSimilar hqt hU.differentiableAt]
    exact (((by rw [hsz_eq]; exact hU'' :
      DifferentiableAt ℝ (deriv U) (p * x * (q * t) ^ r)).hasDerivAt.comp (p * x)
      ((hasDerivAt_id' (p * x)).mul_const ((q * t) ^ r))).const_mul _).differentiableAt
  have hw0 : u (p * x) (q * t) = t ^ alpha * (q ^ alpha * U sz) := by
    dsimp [u]; rw [Real.mul_rpow hq.le ht.le, hsz_eq]; ring
  have hw1 : partialX (fun x' t' ↦ u (p * x') (q * t')) x t =
      t ^ (alpha + r) * (p * q ^ (alpha + r) * deriv U sz) := by
    rw [partialX_dilate hwd_x, partialX_rpow_selfSimilar hqt hU.differentiableAt, hsz_eq,
      Real.mul_rpow hq.le ht.le]; ring
  have hwt0 : partialT (fun x' t' ↦ u (p * x') (q * t')) x t =
      t ^ (alpha - 1) * (q ^ alpha * (alpha * U sz + r * sz * deriv U sz)) := by
    rw [partialT_dilate hwd_t, partialT_rpow_selfSimilar hqt hU.differentiableAt, hsz_eq,
      Real.mul_rpow hq.le ht.le]
    have hq1 : q * q ^ (alpha - 1) = q ^ alpha := by
      rw [mul_comm, ← Real.rpow_add_one hq.ne', sub_add_cancel]
    calc q * (q ^ (alpha - 1) * t ^ (alpha - 1) * (alpha * U sz + r * sz * deriv U sz))
        = t ^ (alpha - 1) * ((q * q ^ (alpha - 1)) * (alpha * U sz + r * sz * deriv U sz)) := by
          ring
      _ = t ^ (alpha - 1) * (q ^ alpha * (alpha * U sz + r * sz * deriv U sz)) := by rw [hq1]
  have hw2 : partialXX (fun x' t' ↦ u (p * x') (q * t')) x t =
      t ^ (alpha + 2 * r) * (p ^ 2 * q ^ (alpha + 2 * r) * deriv (deriv U) sz) := by
    rw [partialXX_dilate hwd_xx hwd_x2,
      partialXX_rpow_selfSimilar hqt hU (by rw [hsz_eq]; exact hU''), hsz_eq,
      Real.mul_rpow hq.le ht.le]; ring
  have hx_eq : z * t ^ (-r) = x := by
    dsimp [z]; rw [mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, mul_one]
  rw [evalPantographOp_apply, partialX_rpow_selfSimilar ht hU.differentiableAt,
    partialT_rpow_selfSimilar ht hU.differentiableAt,
    partialXX_rpow_selfSimilar ht hU hU', hw0, hw1, hwt0, hw2]
  have hc := hcov z t (U z) (deriv U z) (alpha * U z + r * z * deriv U z) (deriv (deriv U) z)
    (q ^ alpha * U sz) (p * q ^ (alpha + r) * deriv U sz)
    (q ^ alpha * (alpha * U sz + r * sz * deriv U sz))
    (p ^ 2 * q ^ (alpha + 2 * r) * deriv (deriv U) sz) ht
  rw [hx_eq] at hc; exact hc

/-- Principle of Analogy (`eq:xyzzz`, local `(p, q) = (1, 1)` power-law reduction). -/
theorem principleOfAnalogy_powerSelfSimilar_local
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    {alpha r gamma x t : ℝ} {U : ℝ → ℝ}
    (ht : 0 < t) (hU : Differentiable ℝ U)
    (hU' : DifferentiableAt ℝ (deriv U) (x * t ^ r))
    (hcov : ∀ (z t' u0 u1 ut0 u2 w0 w1 wt0 w2 : ℝ), 0 < t' →
      F (z * t' ^ (-r)) t' (t' ^ alpha * u0) (t' ^ (alpha + r) * u1)
        (t' ^ (alpha - 1) * ut0) (t' ^ (alpha + 2 * r) * u2)
        (t' ^ alpha * w0) (t' ^ (alpha + r) * w1)
        (t' ^ (alpha - 1) * wt0) (t' ^ (alpha + 2 * r) * w2) =
        t' ^ gamma * F z 1 u0 u1 ut0 u2 w0 w1 wt0 w2) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ t' ^ alpha * U (x' * t' ^ r)
    let z : ℝ := x * t ^ r
    evalLocalOp F u x t =
      t ^ gamma * F z 1
        (U z) (deriv U z) (alpha * U z + r * z * deriv U z) (deriv (deriv U) z)
        (U z) (deriv U z) (alpha * U z + r * z * deriv U z) (deriv (deriv U) z) := by
  intro u z; have h1 : (1 : ℝ) * (1 : ℝ) ^ r * z = z := by simp
  rw [← analogy_diag F u x t, principleOfAnalogy_powerSelfSimilar F ht zero_lt_one hU hU'
    (by simpa [h1] using hU') hcov]
  congr 1; dsimp [z]; simp

/-- Principle of Analogy (`ss:5.3`, `eq:xyzz`, log-shift invariant scaling for second-order
PDEs in `(x, t, u, u_x, u_t, u_{xx}, w, w_x, w_t, w_{xx})`): if `F` is scale-covariant with
weight `t^γ` under `u(x, t) = U(x t^r) + c ln t`, then `evalPantographOp F p q u x t` equals
`t^γ` times the reduced 1D pantograph ODE expression. -/
theorem principleOfAnalogy_logSelfSimilar
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    {c r gamma p q x t : ℝ} {U : ℝ → ℝ}
    (ht : 0 < t) (hq : 0 < q) (hU : Differentiable ℝ U)
    (hU' : DifferentiableAt ℝ (deriv U) (x * t ^ r))
    (hU'' : DifferentiableAt ℝ (deriv U) (p * q ^ r * (x * t ^ r)))
    (hcov : ∀ (z t' u0 u1 ut0 u2 w0 w1 wt0 w2 : ℝ), 0 < t' →
      F (z * t' ^ (-r)) t' (u0 + c * Real.log t') (t' ^ r * u1)
        (t'⁻¹ * ut0) (t' ^ (2 * r) * u2)
        (w0 + c * Real.log t') (t' ^ r * w1)
        (t'⁻¹ * wt0) (t' ^ (2 * r) * w2) =
        t' ^ gamma * F z 1 u0 u1 ut0 u2 w0 w1 wt0 w2) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ U (x' * t' ^ r) + c * Real.log t'
    let z : ℝ := x * t ^ r
    let sz : ℝ := p * q ^ r * z
    evalPantographOp F p q u x t =
      t ^ gamma * F z 1
        (U z) (deriv U z) (r * z * deriv U z + c) (deriv (deriv U) z)
        (U sz + c * Real.log q) (p * q ^ r * deriv U sz)
        (r * sz * deriv U sz + c) (p ^ 2 * q ^ (2 * r) * deriv (deriv U) sz) := by
  intro u z sz; have hqt : 0 < q * t := mul_pos hq ht
  have hsz_eq : (p * x) * (q * t) ^ r = sz := by
    rw [Real.mul_rpow hq.le ht.le]; dsimp [sz, z]; ring
  have hwd_x : DifferentiableAt ℝ (fun x'' ↦ u x'' (q * t)) (p * x) :=
    ((hU.differentiableAt.hasDerivAt.comp (p * x)
      ((hasDerivAt_id' (p * x)).mul_const ((q * t) ^ r))).add_const _).differentiableAt
  have hwd_t : DifferentiableAt ℝ (fun t'' ↦ u (p * x) t'') (q * t) :=
    (hU.differentiableAt.comp _ ((Real.hasDerivAt_rpow_const (Or.inl hqt.ne')).const_mul
      (p * x)).differentiableAt).add
      ((Real.hasDerivAt_log hqt.ne').differentiableAt.const_mul c)
  have hwd_xx : Differentiable ℝ (fun x'' ↦ u x'' (q * t)) := fun x'' ↦
    ((hU.differentiableAt.hasDerivAt.comp x''
      ((hasDerivAt_id' x'').mul_const ((q * t) ^ r))).add_const _).differentiableAt
  have hwd_x2 : DifferentiableAt ℝ (fun x'' ↦ partialX u x'' (q * t)) (p * x) := by
    rw [show (fun x'' ↦ partialX u x'' (q * t)) =
      fun x'' ↦ (q * t) ^ r * deriv U (x'' * (q * t) ^ r) from
      funext fun x'' ↦ partialX_log_selfSimilar hU.differentiableAt]
    exact (((by rw [hsz_eq]; exact hU'' :
      DifferentiableAt ℝ (deriv U) (p * x * (q * t) ^ r)).hasDerivAt.comp (p * x)
      ((hasDerivAt_id' (p * x)).mul_const ((q * t) ^ r))).const_mul _).differentiableAt
  have hw0 : u (p * x) (q * t) = (U sz + c * Real.log q) + c * Real.log t := by
    dsimp [u]; rw [hsz_eq, Real.log_mul hq.ne' ht.ne']; ring
  have hw1 : partialX (fun x' t' ↦ u (p * x') (q * t')) x t =
      t ^ r * (p * q ^ r * deriv U sz) := by
    rw [partialX_dilate hwd_x, partialX_log_selfSimilar hU.differentiableAt, hsz_eq,
      Real.mul_rpow hq.le ht.le]; ring
  have hwt0 : partialT (fun x' t' ↦ u (p * x') (q * t')) x t =
      t⁻¹ * (r * sz * deriv U sz + c) := by
    rw [partialT_dilate hwd_t, partialT_log_selfSimilar hqt hU.differentiableAt, hsz_eq]
    have hqtinv : q * (q * t)⁻¹ = t⁻¹ := by field_simp [hq.ne', ht.ne']
    rw [← mul_assoc q, hqtinv]
  have hw2 : partialXX (fun x' t' ↦ u (p * x') (q * t')) x t =
      t ^ (2 * r) * (p ^ 2 * q ^ (2 * r) * deriv (deriv U) sz) := by
    rw [partialXX_dilate hwd_xx hwd_x2,
      partialXX_log_selfSimilar hqt hU (by rw [hsz_eq]; exact hU''), hsz_eq,
      Real.mul_rpow hq.le ht.le]; ring
  have hx_eq : z * t ^ (-r) = x := by
    dsimp [z]; rw [mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, mul_one]
  rw [evalPantographOp_apply, partialX_log_selfSimilar hU.differentiableAt,
    partialT_log_selfSimilar ht hU.differentiableAt,
    partialXX_log_selfSimilar ht hU hU', hw0, hw1, hwt0, hw2]
  have hc := hcov z t (U z) (deriv U z) (r * z * deriv U z + c) (deriv (deriv U) z)
    (U sz + c * Real.log q) (p * q ^ r * deriv U sz)
    (r * sz * deriv U sz + c) (p ^ 2 * q ^ (2 * r) * deriv (deriv U) sz) ht
  rw [hx_eq] at hc; exact hc

/-- Principle of Analogy (`eq:xyzzz`, local `(p, q) = (1, 1)` log-shift reduction). -/
theorem principleOfAnalogy_logSelfSimilar_local
    (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    {c r gamma x t : ℝ} {U : ℝ → ℝ}
    (ht : 0 < t) (hU : Differentiable ℝ U)
    (hU' : DifferentiableAt ℝ (deriv U) (x * t ^ r))
    (hcov : ∀ (z t' u0 u1 ut0 u2 w0 w1 wt0 w2 : ℝ), 0 < t' →
      F (z * t' ^ (-r)) t' (u0 + c * Real.log t') (t' ^ r * u1)
        (t'⁻¹ * ut0) (t' ^ (2 * r) * u2)
        (w0 + c * Real.log t') (t' ^ r * w1)
        (t'⁻¹ * wt0) (t' ^ (2 * r) * w2) =
        t' ^ gamma * F z 1 u0 u1 ut0 u2 w0 w1 wt0 w2) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ U (x' * t' ^ r) + c * Real.log t'
    let z : ℝ := x * t ^ r
    evalLocalOp F u x t =
      t ^ gamma * F z 1
        (U z) (deriv U z) (r * z * deriv U z + c) (deriv (deriv U) z)
        (U z) (deriv U z) (r * z * deriv U z + c) (deriv (deriv U) z) := by
  intro u z; have h1 : (1 : ℝ) * (1 : ℝ) ^ r * z = z := by simp
  rw [← analogy_diag F u x t, principleOfAnalogy_logSelfSimilar F ht zero_lt_one hU hU'
    (by simpa [h1] using hU') hcov]
  congr 1; dsimp [z]; simp

private lemma ex1_cov (a b m k : ℝ) (hmk : k ≠ 1 - m) :
    let alpha : ℝ := 1 / (1 - m - k)
    let r : ℝ := -(1 / 2 : ℝ)
    let gamma : ℝ := (m + k) / (1 - m - k)
    let F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
      fun _ _ u0 _ ut0 u2 w0 _ _ _ ↦ ut0 - a * u2 - b * u0 ^ m * w0 ^ k
    ∀ (z t' u0 u1 ut0 u2 w0 w1 wt0 w2 : ℝ), 0 < t' →
      F (z * t' ^ (-r)) t' (t' ^ alpha * u0) (t' ^ (alpha + r) * u1)
        (t' ^ (alpha - 1) * ut0) (t' ^ (alpha + 2 * r) * u2)
        (t' ^ alpha * w0) (t' ^ (alpha + r) * w1)
        (t' ^ (alpha - 1) * wt0) (t' ^ (alpha + 2 * r) * w2) =
        t' ^ gamma * F z 1 u0 u1 ut0 u2 w0 w1 wt0 w2 := by
  intro alpha r gamma F z t' u0 u1 ut0 u2 w0 w1 wt0 w2 ht'
  have h1mk : 1 - m - k ≠ 0 := fun h ↦ hmk (by linarith)
  have ha1 : alpha - 1 = gamma := by dsimp [alpha, gamma]; field_simp; ring
  have ha2 : alpha + 2 * r = gamma := by dsimp [alpha, r, gamma]; field_simp; ring
  have hamk : alpha * m + alpha * k = gamma := by dsimp [alpha, gamma]; field_simp
  have hta : 0 < t' ^ alpha := Real.rpow_pos_of_pos ht' alpha
  dsimp [F]; rw [ha1, ha2, mul_rpow_of_pos_left hta u0 m, mul_rpow_of_pos_left hta w0 k,
    ← Real.rpow_mul ht'.le, ← Real.rpow_mul ht'.le]
  have hpow : t' ^ (alpha * m) * t' ^ (alpha * k) = t' ^ gamma := by
    rw [← Real.rpow_add ht', hamk]
  calc t' ^ gamma * ut0 - a * (t' ^ gamma * u2) -
        b * (t' ^ (alpha * m) * u0 ^ m) * (t' ^ (alpha * k) * w0 ^ k)
      = t' ^ gamma * ut0 - a * (t' ^ gamma * u2) -
          b * (t' ^ (alpha * m) * t' ^ (alpha * k)) * u0 ^ m * w0 ^ k := by ring
    _ = t' ^ gamma * (ut0 - a * u2 - b * u0 ^ m * w0 ^ k) := by rw [hpow]; ring

/-- Example 1 (`bbb6`, local PDE without delay): for `k ≠ 1 - m`, `0 < t`, and positive
profile `0 < U(x t^(-1/2))`, `u_t = a u_{xx} + b u^(m + k)` admits
`u(x, t) = t^(1/(1-m-k)) U(x t^(-1/2))` via the Principle of Analogy. -/
theorem ex1_local {a b m k : ℝ} {U : ℝ → ℝ} {x t : ℝ}
    (hmk : k ≠ 1 - m) (ht : 0 < t)
    (hU : Differentiable ℝ U) (hU' : DifferentiableAt ℝ (deriv U) (x * t ^ (-(1 / 2 : ℝ))))
    (hU_pos : 0 < U (x * t ^ (-(1 / 2 : ℝ))))
    (hode : a * deriv (deriv U) (x * t ^ (-(1 / 2 : ℝ))) +
      (1 / 2 : ℝ) * (x * t ^ (-(1 / 2 : ℝ))) * deriv U (x * t ^ (-(1 / 2 : ℝ))) -
      (1 / (1 - m - k)) * U (x * t ^ (-(1 / 2 : ℝ))) +
      b * U (x * t ^ (-(1 / 2 : ℝ))) ^ (m + k) = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ t' ^ (1 / (1 - m - k)) * U (x' * t' ^ (-(1 / 2 : ℝ)))
    partialT u x t = a * partialXX u x t + b * u x t ^ (m + k) := by
  intro u
  let F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
    fun _ _ u0 _ ut0 u2 w0 _ _ _ ↦ ut0 - a * u2 - b * u0 ^ m * w0 ^ k
  have hF := principleOfAnalogy_powerSelfSimilar_local F ht hU hU' (ex1_cov a b m k hmk)
  dsimp only at hF; rw [evalLocalOp_apply] at hF; dsimp only [F] at hF
  have hUm : U (x * t ^ (-(1 / 2 : ℝ))) ^ m * U (x * t ^ (-(1 / 2 : ℝ))) ^ k =
      U (x * t ^ (-(1 / 2 : ℝ))) ^ (m + k) := by rw [← Real.rpow_add hU_pos]
  have hum : u x t ^ m * u x t ^ k = u x t ^ (m + k) := by
    rw [← Real.rpow_add (mul_pos (Real.rpow_pos_of_pos ht _) hU_pos)]
  rw [mul_assoc b, hum, mul_assoc b, hUm,
    show 1 / (1 - m - k) * U (x * t ^ (-(1 / 2 : ℝ))) +
      -(1 / 2 : ℝ) * (x * t ^ (-(1 / 2 : ℝ))) * deriv U (x * t ^ (-(1 / 2 : ℝ))) -
      a * deriv (deriv U) (x * t ^ (-(1 / 2 : ℝ))) -
      b * U (x * t ^ (-(1 / 2 : ℝ))) ^ (m + k) = 0 from by linarith [hode],
    mul_zero] at hF
  linarith [hF]

/-- Example 1 (`bbb5`, pantograph PDE): for `k ≠ 1 - m`, `0 < t`, and `0 < q`,
`u_t = a u_{xx} + b u^m w^k` with `w = u(p x, q t)` admits `u(x, t) = t^(1/(1-m-k)) U(x t^(-1/2))`
via the Principle of Analogy. -/
theorem ex1_pantograph {a b m k p q : ℝ} {U : ℝ → ℝ} {x t : ℝ}
    (hmk : k ≠ 1 - m) (ht : 0 < t) (hq : 0 < q) (hU : Differentiable ℝ U)
    (hU' : DifferentiableAt ℝ (deriv U) (x * t ^ (-(1 / 2 : ℝ))))
    (hU'' : DifferentiableAt ℝ (deriv U) (p * q ^ (-(1 / 2 : ℝ)) * (x * t ^ (-(1 / 2 : ℝ)))))
    (hode : a * deriv (deriv U) (x * t ^ (-(1 / 2 : ℝ))) +
      (1 / 2 : ℝ) * (x * t ^ (-(1 / 2 : ℝ))) * deriv U (x * t ^ (-(1 / 2 : ℝ))) -
      (1 / (1 - m - k)) * U (x * t ^ (-(1 / 2 : ℝ))) +
      b * q ^ (k / (1 - m - k)) * U (x * t ^ (-(1 / 2 : ℝ))) ^ m *
        U (p * q ^ (-(1 / 2 : ℝ)) * (x * t ^ (-(1 / 2 : ℝ)))) ^ k = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ t' ^ (1 / (1 - m - k)) * U (x' * t' ^ (-(1 / 2 : ℝ)))
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') (q * t')
    partialT u x t = a * partialXX u x t + b * u x t ^ m * w x t ^ k := by
  intro u w
  let F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
    fun _ _ u0 _ ut0 u2 w0 _ _ _ ↦ ut0 - a * u2 - b * u0 ^ m * w0 ^ k
  have hF := principleOfAnalogy_powerSelfSimilar F ht hq hU hU' hU'' (ex1_cov a b m k hmk)
  dsimp only at hF; rw [evalPantographOp_apply] at hF; dsimp only [F] at hF
  have hqk : (q ^ (1 / (1 - m - k)) *
      U (p * q ^ (-(1 / 2 : ℝ)) * (x * t ^ (-(1 / 2 : ℝ))))) ^ k =
      q ^ (k / (1 - m - k)) *
        U (p * q ^ (-(1 / 2 : ℝ)) * (x * t ^ (-(1 / 2 : ℝ)))) ^ k := by
    rw [mul_rpow_of_pos_left (Real.rpow_pos_of_pos hq _) _ k, ← Real.rpow_mul hq.le]
    congr 2; ring
  rw [hqk, show 1 / (1 - m - k) * U (x * t ^ (-(1 / 2 : ℝ))) +
      -(1 / 2 : ℝ) * (x * t ^ (-(1 / 2 : ℝ))) * deriv U (x * t ^ (-(1 / 2 : ℝ))) -
      a * deriv (deriv U) (x * t ^ (-(1 / 2 : ℝ))) -
      b * U (x * t ^ (-(1 / 2 : ℝ))) ^ m * (q ^ (k / (1 - m - k)) *
        U (p * q ^ (-(1 / 2 : ℝ)) * (x * t ^ (-(1 / 2 : ℝ)))) ^ k) = 0 from by linarith [hode],
    mul_zero] at hF
  change partialT u x t - a * partialXX u x t - b * u x t ^ m * w x t ^ k = 0 at hF
  linarith [hF]

private lemma ex2_cov (a b mu lam : ℝ) (hmul : mu ≠ -lam) :
    let c : ℝ := -(1 / (mu + lam))
    let r : ℝ := -(1 / 2 : ℝ)
    let gamma : ℝ := -1
    let F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
      fun _ _ u0 _ ut0 u2 w0 _ _ _ ↦ ut0 - a * u2 - b * Real.exp (mu * u0 + lam * w0)
    ∀ (z t' u0 u1 ut0 u2 w0 w1 wt0 w2 : ℝ), 0 < t' →
      F (z * t' ^ (-r)) t' (u0 + c * Real.log t') (t' ^ r * u1)
        (t'⁻¹ * ut0) (t' ^ (2 * r) * u2)
        (w0 + c * Real.log t') (t' ^ r * w1)
        (t'⁻¹ * wt0) (t' ^ (2 * r) * w2) =
        t' ^ gamma * F z 1 u0 u1 ut0 u2 w0 w1 wt0 w2 := by
  intro c r gamma F z t' u0 u1 ut0 u2 w0 w1 wt0 w2 ht'
  have hml : mu + lam ≠ 0 := fun h ↦ hmul (by linarith)
  have h2r : t' ^ (2 * r) = t'⁻¹ := by dsimp [r]; norm_num; exact Real.rpow_neg_one t'
  have hexp : Real.exp (mu * (u0 + c * Real.log t') + lam * (w0 + c * Real.log t')) =
      t'⁻¹ * Real.exp (mu * u0 + lam * w0) := by
    rw [show mu * (u0 + c * Real.log t') + lam * (w0 + c * Real.log t') =
        -Real.log t' + (mu * u0 + lam * w0) from by dsimp [c]; field_simp; ring,
      Real.exp_add, Real.exp_neg, Real.exp_log ht']
  dsimp [F, gamma]; rw [Real.rpow_neg_one, h2r, hexp]; ring

/-- Example 2 (`bbb8`, local PDE without delay): for `μ ≠ -λ` and `0 < t`,
`u_t = a u_{xx} + b exp((μ + λ) u)` admits `u(x, t) = U(x t^(-1/2)) - (1/(μ+λ)) ln t`
via the Principle of Analogy. -/
theorem ex2_local {a b mu lam : ℝ} {U : ℝ → ℝ} {x t : ℝ}
    (hmul : mu ≠ -lam) (ht : 0 < t)
    (hU : Differentiable ℝ U) (hU' : DifferentiableAt ℝ (deriv U) (x * t ^ (-(1 / 2 : ℝ))))
    (hode : a * deriv (deriv U) (x * t ^ (-(1 / 2 : ℝ))) +
      (1 / 2 : ℝ) * (x * t ^ (-(1 / 2 : ℝ))) * deriv U (x * t ^ (-(1 / 2 : ℝ))) +
      1 / (mu + lam) + b * Real.exp ((mu + lam) * U (x * t ^ (-(1 / 2 : ℝ)))) = 0) :
    let u : ℝ → ℝ → ℝ :=
      fun x' t' ↦ U (x' * t' ^ (-(1 / 2 : ℝ))) - (1 / (mu + lam)) * Real.log t'
    partialT u x t = a * partialXX u x t + b * Real.exp ((mu + lam) * u x t) := by
  intro u
  let F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
    fun _ _ u0 _ ut0 u2 w0 _ _ _ ↦ ut0 - a * u2 - b * Real.exp (mu * u0 + lam * w0)
  have hF := principleOfAnalogy_logSelfSimilar_local F (gamma := -1) ht hU hU'
    (ex2_cov a b mu lam hmul)
  dsimp only at hF; rw [evalLocalOp_apply] at hF; dsimp only [F] at hF
  have hu_eq : U (x * t ^ (-(1 / 2 : ℝ))) + -(1 / (mu + lam)) * Real.log t = u x t := by
    dsimp [u]; ring
  rw [show (fun x' t' ↦ U (x' * t' ^ (-(1 / 2 : ℝ))) + -(1 / (mu + lam)) * Real.log t') = u
      from by ext x' t'; dsimp [u]; ring, hu_eq,
    show mu * u x t + lam * u x t = (mu + lam) * u x t from by ring,
    show mu * U (x * t ^ (-(1 / 2 : ℝ))) + lam * U (x * t ^ (-(1 / 2 : ℝ))) =
      (mu + lam) * U (x * t ^ (-(1 / 2 : ℝ))) from by ring,
    show -(1 / 2 : ℝ) * (x * t ^ (-(1 / 2 : ℝ))) * deriv U (x * t ^ (-(1 / 2 : ℝ))) +
      -(1 / (mu + lam)) - a * deriv (deriv U) (x * t ^ (-(1 / 2 : ℝ))) -
      b * Real.exp ((mu + lam) * U (x * t ^ (-(1 / 2 : ℝ)))) = 0 from by linarith [hode],
    mul_zero] at hF
  linarith [hF]

/-- Example 2 (`bbb7`, pantograph PDE): for `μ ≠ -λ`, `0 < t`, and `0 < q`,
`u_t = a u_{xx} + b exp(μ u + λ w)` with `w = u(p x, q t)` admits
`u(x, t) = U(x t^(-1/2)) - (1/(μ+λ)) ln t` via the Principle of Analogy. -/
theorem ex2_pantograph {a b mu lam p q : ℝ} {U : ℝ → ℝ} {x t : ℝ}
    (hmul : mu ≠ -lam) (ht : 0 < t) (hq : 0 < q) (hU : Differentiable ℝ U)
    (hU' : DifferentiableAt ℝ (deriv U) (x * t ^ (-(1 / 2 : ℝ))))
    (hU'' : DifferentiableAt ℝ (deriv U) (p * q ^ (-(1 / 2 : ℝ)) * (x * t ^ (-(1 / 2 : ℝ)))))
    (hode : a * deriv (deriv U) (x * t ^ (-(1 / 2 : ℝ))) +
      (1 / 2 : ℝ) * (x * t ^ (-(1 / 2 : ℝ))) * deriv U (x * t ^ (-(1 / 2 : ℝ))) +
      1 / (mu + lam) +
      b * q ^ (-(lam / (mu + lam))) *
        Real.exp (mu * U (x * t ^ (-(1 / 2 : ℝ))) +
          lam * U (p * q ^ (-(1 / 2 : ℝ)) * (x * t ^ (-(1 / 2 : ℝ))))) = 0) :
    let u : ℝ → ℝ → ℝ :=
      fun x' t' ↦ U (x' * t' ^ (-(1 / 2 : ℝ))) - (1 / (mu + lam)) * Real.log t'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') (q * t')
    partialT u x t = a * partialXX u x t + b * Real.exp (mu * u x t + lam * w x t) := by
  intro u w
  let F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
    fun _ _ u0 _ ut0 u2 w0 _ _ _ ↦ ut0 - a * u2 - b * Real.exp (mu * u0 + lam * w0)
  have hexpq : Real.exp (mu * U (x * t ^ (-(1 / 2 : ℝ))) +
      lam * (U (p * q ^ (-(1 / 2 : ℝ)) * (x * t ^ (-(1 / 2 : ℝ)))) +
        -(1 / (mu + lam)) * Real.log q)) =
      q ^ (-(lam / (mu + lam))) *
        Real.exp (mu * U (x * t ^ (-(1 / 2 : ℝ))) +
          lam * U (p * q ^ (-(1 / 2 : ℝ)) * (x * t ^ (-(1 / 2 : ℝ))))) := by
    conv_rhs => rw [Real.rpow_def_of_pos hq]
    rw [← Real.exp_add]; congr 1; ring
  have hF := principleOfAnalogy_logSelfSimilar F (gamma := -1) ht hq hU hU' hU''
    (ex2_cov a b mu lam hmul)
  dsimp only at hF; rw [evalPantographOp_apply] at hF; dsimp only [F] at hF
  have hu_eq : U (x * t ^ (-(1 / 2 : ℝ))) + -(1 / (mu + lam)) * Real.log t = u x t := by
    dsimp [u]; ring
  have hw_eq : U (p * x * (q * t) ^ (-(1 / 2 : ℝ))) + -(1 / (mu + lam)) * Real.log (q * t) =
      w x t := by dsimp [u, w]; ring
  rw [show (fun x' t' ↦ U (x' * t' ^ (-(1 / 2 : ℝ))) + -(1 / (mu + lam)) * Real.log t') = u
      from by ext x' t'; dsimp [u]; ring, hu_eq, hw_eq, hexpq,
    show -(1 / 2 : ℝ) * (x * t ^ (-(1 / 2 : ℝ))) * deriv U (x * t ^ (-(1 / 2 : ℝ))) +
      -(1 / (mu + lam)) - a * deriv (deriv U) (x * t ^ (-(1 / 2 : ℝ))) -
      b * (q ^ (-(lam / (mu + lam))) * Real.exp (mu * U (x * t ^ (-(1 / 2 : ℝ))) +
        lam * U (p * q ^ (-(1 / 2 : ℝ)) * (x * t ^ (-(1 / 2 : ℝ)))))) = 0 from
      by linarith [hode], mul_zero] at hF
  linarith [hF]

/-! ### Joint Non-Vacuity Examples for Section 5 -/

/-- Non-vacuity check for `eq37`: multi-pantograph PDE (`m = 1`, `p = 4`, `q = 4`, `k = 0`,
`n = 2`, `a = 1`) solved by `u(x, t) = t⁻¹ exp(x t^(-1/2))` for `0 < t`. -/
example {x t : ℝ} (ht : 0 < t) :
    let f : (Fin 1 → ℝ) → ℝ := fun y ↦ (-2 - (1 / 2 : ℝ) * Real.log (4 * y 0)) / (4 * y 0)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦
      t' ^ (1 / (1 - (2 : ℝ))) * Real.exp (x' * t' ^ ((2 - 0 - 1) / (2 * (1 - (2 : ℝ)))))
    let w : Fin 1 → ℝ → ℝ → ℝ := fun _ x' t' ↦ u (4 * x') (4 * t')
    partialT u x t =
      1 * partialX (fun x' t' ↦ u x' t' ^ (0 : ℝ) * partialX u x' t') x t +
        u x t ^ (2 : ℝ) * f (fun j ↦ w j x t / u x t) := by
  have hUk : DifferentiableAt ℝ (fun z' ↦ Real.exp z' ^ (0 : ℝ) * deriv Real.exp z')
      (x * t ^ ((2 - 0 - 1) / (2 * (1 - (2 : ℝ))))) := by simp [Real.deriv_exp]
  set z : ℝ := x * t ^ ((2 - 0 - 1) / (2 * (1 - (2 : ℝ))))
  have hode :
      (1 / (1 - (2 : ℝ))) * Real.exp z +
        ((2 - 0 - 1) / (2 * (1 - (2 : ℝ)))) * z * deriv Real.exp z =
        1 * deriv (fun z' ↦ Real.exp z' ^ (0 : ℝ) * deriv Real.exp z') z +
          Real.exp z ^ (2 : ℝ) *
            ((-2 - (1 / 2 : ℝ) * Real.log (4 * ((4 : ℝ) ^ (1 / (1 - (2 : ℝ))) *
              Real.exp ((4 : ℝ) * (4 : ℝ) ^ ((2 - 0 - 1) / (2 * (1 - (2 : ℝ)))) * z) /
              Real.exp z))) /
            (4 * ((4 : ℝ) ^ (1 / (1 - (2 : ℝ))) *
              Real.exp ((4 : ℝ) * (4 : ℝ) ^ ((2 - 0 - 1) / (2 * (1 - (2 : ℝ)))) * z) /
              Real.exp z))) := by
    have h4a : (4 : ℝ) ^ (1 / (1 - (2 : ℝ))) = 4⁻¹ := by norm_num
    have h4s : (4 : ℝ) * (4 : ℝ) ^ ((2 - 0 - 1) / (2 * (1 - (2 : ℝ)))) = 2 := by norm_num
    have hde : (fun z' ↦ Real.exp z' ^ (0 : ℝ) * deriv Real.exp z') = Real.exp := by
      ext z'; simp [Real.deriv_exp]
    rw [hde, Real.deriv_exp, h4a, h4s, show 4 * (4⁻¹ * Real.exp (2 * z) / Real.exp z) =
      Real.exp z from by rw [show (2 : ℝ) * z = z + z from by ring, Real.exp_add]
                         field_simp [Real.exp_ne_zero z],
      Real.log_exp, show Real.exp z ^ (2 : ℝ) = Real.exp z * Real.exp z from by norm_num; ring]
    field_simp [Real.exp_ne_zero z]; ring
  exact eq37 (m := 1) (a := 1) (k := 0) (n := 2) (p := fun _ ↦ 4) (q := fun _ ↦ 4)
    (f := fun y ↦ (-2 - (1 / 2 : ℝ) * Real.log (4 * y 0)) / (4 * y 0))
    (U := Real.exp) (by norm_num) ht (fun _ ↦ by norm_num) Real.differentiable_exp hUk hode

/-- Non-vacuity check for `eq39_selfSimilar` (`1°`) with `G(u, w) = (1 - ln u)/2 + (w - u^2)`
and non-constant `U(z) = exp z`, `p = 4`, `q = 4` (`s = 2 ≠ 1`). -/
example {x t : ℝ} (ht : 0 < t) :
    let G : ℝ → ℝ → ℝ := fun u w ↦ (1 / 2 : ℝ) * (1 - Real.log u) + (w - u ^ 2)
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (x' * t' ^ (-(1 / 2 : ℝ)))
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (4 * x') (4 * t')
    partialT u x t = partialX (fun x' t' ↦ G (u x' t') (w x' t') * partialX u x' t') x t := by
  let G : ℝ → ℝ → ℝ := fun u w ↦ (1 / 2 : ℝ) * (1 - Real.log u) + (w - u ^ 2)
  have hfun : (fun z' ↦ G (Real.exp z') (Real.exp (4 * (4 : ℝ) ^ (-(1 / 2 : ℝ)) * z')) *
      deriv Real.exp z') = fun z' ↦ (1 / 2 : ℝ) * (1 - z') * Real.exp z' := by
    ext z'; dsimp [G]; rw [show (4 : ℝ) * (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 by norm_num, Real.log_exp,
      Real.deriv_exp, show (2 : ℝ) * z' = z' + z' from by ring, Real.exp_add]; ring
  have hG : DifferentiableAt ℝ
      (fun z' ↦ G (Real.exp z') (Real.exp (4 * (4 : ℝ) ^ (-(1 / 2 : ℝ)) * z')) *
        deriv Real.exp z') (x * t ^ (-(1 / 2 : ℝ))) := by
    rw [hfun]; exact (((hasDerivAt_id' _).const_sub 1).const_mul _).differentiableAt.mul
      Real.differentiableAt_exp
  have hode :
      deriv (fun z' ↦ G (Real.exp z') (Real.exp (4 * (4 : ℝ) ^ (-(1 / 2 : ℝ)) * z')) *
          deriv Real.exp z') (x * t ^ (-(1 / 2 : ℝ))) +
        (1 / 2 : ℝ) * (x * t ^ (-(1 / 2 : ℝ))) * deriv Real.exp (x * t ^ (-(1 / 2 : ℝ))) = 0 := by
    rw [hfun, Real.deriv_exp]; set z : ℝ := x * t ^ (-(1 / 2 : ℝ))
    have hd1 : HasDerivAt (fun z' : ℝ ↦ (1 / 2 : ℝ) * (1 - z')) (-(1 / 2 : ℝ)) z :=
      (((hasDerivAt_id' z).const_sub 1).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hprod : HasDerivAt (fun z' ↦ (1 / 2 : ℝ) * (1 - z') * Real.exp z')
        (-(1 / 2 : ℝ) * Real.exp z + (1 / 2 : ℝ) * (1 - z) * Real.exp z) z :=
      hd1.mul (Real.hasDerivAt_exp z)
    rw [hprod.deriv]; ring
  exact eq39_selfSimilar (p := 4) (q := 4) (G := G) ht (by norm_num)
    Real.differentiable_exp hG hode

/-- Non-vacuity check for `eq39_travelingWave` (`2°`) with `G(u, w) = w - u^2 - 1` and
non-constant traveling wave `u(x, t) = exp(x - t)`, `p = 2 ≠ 1`. -/
example (x t : ℝ) :
    let G : ℝ → ℝ → ℝ := fun u w ↦ w - u ^ 2 - 1
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (1 * x' - 1 * t')
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (2 * x') (2 * t')
    partialT u x t = partialX (fun x' t' ↦ G (u x' t') (w x' t') * partialX u x' t') x t := by
  let G : ℝ → ℝ → ℝ := fun u w ↦ w - u ^ 2 - 1
  exact eq39_travelingWave (p := 2) (k := 1) (lam := 1) (C := 0) (G := G)
    Real.differentiable_exp fun z' ↦ by
      dsimp [G]; rw [Real.deriv_exp, show (2 : ℝ) * z' = z' + z' from by ring, Real.exp_add]; ring

end Papers.arxiv_2103_01666
