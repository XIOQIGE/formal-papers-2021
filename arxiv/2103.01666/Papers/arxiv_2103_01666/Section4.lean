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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 4: Pantograph-Type PDEs with Spatial Dilation `w = u(px, t)` and `w = u(ξ(x), t)`

Formalizes Equations 28–36 and the spatial-functional generalization Remarks from Section 4
(`s:4`) of Polyanin and Sorokin, *Exact Solutions and Reductions of Nonlinear Diffusion PDEs of
Pantograph Type* (`arXiv:2103.01666v1`, lines 942–1110), proving each PDE reduction under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `eq28_general`, `eq28`: Equation 28 (`eq:0001`), additive separable solution `u = C t + φ(x)`
  for arbitrary spatial map `ξ(x)` and specialization `ξ(x) = p x`.
- `eq29_general`, `eq29`: Equation 29 (`eq:0002`), additive separable solution
  `u = C exp(b t) + φ(x)` for `ξ(x)` and `p x`.
- `eq30_general`, `eq30`: Equation 30 (`eq:0003`), multiplicative separable solution
  `u = exp(λ t) φ(x)` for `ξ(x)` and `p x`.
- `eq31_general`, `eq31`: Equation 31 (`eq:0004`), multiplicative separable solution
  `u = exp(C exp(b t)) φ(x)` for `ξ(x)` and `p x`.
- `eq32`: Equation 32 (`eq:xz`), exponential self-similar solution `u = exp(2 λ t) U(e^(-kλt) x)`.
- `eq33_general`, `eq33`: Equation 33 (`eq:xz*`), `u = t^(-1/k) φ(x)` for `ξ(x)` and `p x`.
- `eq34_general`, `eq34`: Equation 34 (`eq:xz***`), `u = (b(k+1)t + φ(x))^(1/(k+1))`.
- `eq35_general`, `eq35`: Equation 35 (`eq:xz**`), `u = -(1/λ) ln t + φ(x)`.
- `eq36_general`, `eq36`: Equation 36 (`eq:700`), implicit traveling wave `f(u) = a t + φ(x)`.

## Source correspondence

- `arXiv:2103.01666v1`, Section 4 (`s:4`), Subsections 4.1 (`ss:4.1`, Eqs. 28–31 + Remark) and
  4.2 (`ss:4.2`, Eqs. 32–36 + Remark).

## Formalization notes

None in Section 4.
-/

public section

namespace Papers.arxiv_2103_01666

open Filter Topology

/-! ### Subsection 4.1: Equations Linear in Derivatives (Equations 28–31) -/

/-- Equation 28 (`eq:0001`, Remark `s:4`): `u_t = a u_{xx} + f(u - w)` with `w = u(ξ(x), t)`
admits the additive separable solution `u(x, t) = C t + φ(x)` when
`a φ'' - C + f(φ(x) - φ(ξ(x))) = 0`. -/
theorem eq28_general {a C : ℝ} {f phi xi : ℝ → ℝ} {x t : ℝ}
    (hphi : Differentiable ℝ phi) (hphi' : DifferentiableAt ℝ (deriv phi) x)
    (hode : a * deriv (deriv phi) x - C + f (phi x - phi (xi x)) = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ C * t' + phi x'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (xi x') t'
    partialT u x t = a * partialXX u x t + f (u x t - w x t) := by
  intro u w
  have hu : u = fun x' t' ↦ phi x' + C * t' := by
    ext x' t'
    exact add_comm (C * t') (phi x')
  have hT : partialT u x t = C := by
    have hpsi : HasDerivAt (fun t' : ℝ ↦ C * t') C t :=
      ((hasDerivAt_id' t).const_mul C).congr_deriv (mul_one C)
    rw [hu, partialT_add_sep hpsi.differentiableAt, hpsi.deriv]
  have hXX : partialXX u x t = deriv (deriv phi) x := by
    rw [hu]
    exact partialXX_add_sep hphi hphi'
  have hdiff : u x t - w x t = phi x - phi (xi x) := by
    dsimp [u, w]
    ring
  rw [hT, hXX, hdiff]
  linarith [hode]

/-- Equation 28 (`eq:0001`): specialization of `eq28_general` to `w = u(p x, t)`. -/
theorem eq28 {a p C : ℝ} {f phi : ℝ → ℝ} {x t : ℝ}
    (hphi : Differentiable ℝ phi) (hphi' : DifferentiableAt ℝ (deriv phi) x)
    (hode : a * deriv (deriv phi) x - C + f (phi x - phi (p * x)) = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ C * t' + phi x'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') t'
    partialT u x t = a * partialXX u x t + f (u x t - w x t) :=
  eq28_general hphi hphi' hode

/-- Equation 29 (`eq:0002`, Remark `s:4`): `u_t = a u_{xx} + b u + f(u - w)` with
`w = u(ξ(x), t)` admits `u(x, t) = C exp(b t) + φ(x)` when
`a φ'' + b φ + f(φ(x) - φ(ξ(x))) = 0`. -/
theorem eq29_general {a b C : ℝ} {f phi xi : ℝ → ℝ} {x t : ℝ}
    (hphi : Differentiable ℝ phi) (hphi' : DifferentiableAt ℝ (deriv phi) x)
    (hode : a * deriv (deriv phi) x + b * phi x + f (phi x - phi (xi x)) = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ C * Real.exp (b * t') + phi x'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (xi x') t'
    partialT u x t = a * partialXX u x t + b * u x t + f (u x t - w x t) := by
  intro u w
  have hu : u = fun x' t' ↦ phi x' + C * Real.exp (b * t') := by
    ext x' t'
    exact add_comm _ _
  have hpsi : HasDerivAt (fun t' : ℝ ↦ C * Real.exp (b * t')) (C * (Real.exp (b * t) * b)) t :=
    (((hasDerivAt_id t).const_mul b).congr_deriv (mul_one b)).exp.const_mul C
  have hT : partialT u x t = C * b * Real.exp (b * t) := by
    rw [hu, partialT_add_sep hpsi.differentiableAt, hpsi.deriv]
    ring
  have hXX : partialXX u x t = deriv (deriv phi) x := by
    rw [hu]
    exact partialXX_add_sep hphi hphi'
  have hdiff : u x t - w x t = phi x - phi (xi x) := by
    dsimp [u, w]
    ring
  rw [hT, hXX, hdiff]
  dsimp [u]
  linarith [hode]

/-- Equation 29 (`eq:0002`): specialization of `eq29_general` to `w = u(p x, t)`. -/
theorem eq29 {a b p C : ℝ} {f phi : ℝ → ℝ} {x t : ℝ}
    (hphi : Differentiable ℝ phi) (hphi' : DifferentiableAt ℝ (deriv phi) x)
    (hode : a * deriv (deriv phi) x + b * phi x + f (phi x - phi (p * x)) = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ C * Real.exp (b * t') + phi x'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') t'
    partialT u x t = a * partialXX u x t + b * u x t + f (u x t - w x t) :=
  eq29_general hphi hphi' hode

/-- Equation 30 (`eq:0003`, Remark `s:4`): `u_t = a u_{xx} + u f(w / u)` with `w = u(ξ(x), t)`
admits `u(x, t) = exp(λ t) φ(x)` when `a φ'' + φ(x) (f(φ(ξ(x)) / φ(x)) - λ) = 0`. -/
theorem eq30_general {a lam : ℝ} {f phi xi : ℝ → ℝ} {x t : ℝ}
    (hphi : Differentiable ℝ phi) (hphi' : DifferentiableAt ℝ (deriv phi) x)
    (hode : a * deriv (deriv phi) x + phi x * (f (phi (xi x) / phi x) - lam) = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (lam * t') * phi x'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (xi x') t'
    partialT u x t = a * partialXX u x t + u x t * f (w x t / u x t) := by
  intro u w
  have hu : u = fun x' t' ↦ phi x' * Real.exp (lam * t') := by
    ext x' t'
    exact mul_comm _ _
  have hpsi : HasDerivAt (fun t' : ℝ ↦ Real.exp (lam * t')) (Real.exp (lam * t) * lam) t :=
    (((hasDerivAt_id t).const_mul lam).congr_deriv (mul_one lam)).exp
  have hT : partialT u x t = Real.exp (lam * t) * (lam * phi x) := by
    rw [hu, partialT_mul_sep hpsi.differentiableAt, hpsi.deriv]
    ring
  have hXX : partialXX u x t = Real.exp (lam * t) * deriv (deriv phi) x := by
    rw [hu, partialXX_mul_sep hphi hphi']
    ring
  have hratio : w x t / u x t = phi (xi x) / phi x := by
    dsimp [u, w]
    exact mul_div_mul_left _ _ (Real.exp_ne_zero _)
  rw [hT, hXX, hratio]
  have hmul := congrArg (Real.exp (lam * t) * ·) hode
  dsimp [u]
  linarith

/-- Equation 30 (`eq:0003`): specialization of `eq30_general` to `w = u(p x, t)`. -/
theorem eq30 {a p lam : ℝ} {f phi : ℝ → ℝ} {x t : ℝ}
    (hphi : Differentiable ℝ phi) (hphi' : DifferentiableAt ℝ (deriv phi) x)
    (hode : a * deriv (deriv phi) x + phi x * (f (phi (p * x) / phi x) - lam) = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (lam * t') * phi x'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') t'
    partialT u x t = a * partialXX u x t + u x t * f (w x t / u x t) :=
  eq30_general hphi hphi' hode

/-- Equation 31 (`eq:0004`, Remark `s:4`): `u_t = a u_{xx} + b u ln u + u f(w / u)` with
`w = u(ξ(x), t)` admits `u(x, t) = exp(C exp(b t)) φ(x)` when `0 < φ(x)` and
`a φ'' + b φ(x) ln φ(x) + φ(x) f(φ(ξ(x)) / φ(x)) = 0`. -/
theorem eq31_general {a b C : ℝ} {f phi xi : ℝ → ℝ} {x t : ℝ}
    (hphi : Differentiable ℝ phi) (hphi' : DifferentiableAt ℝ (deriv phi) x)
    (hphi_pos : 0 < phi x)
    (hode : a * deriv (deriv phi) x + b * phi x * Real.log (phi x) +
      phi x * f (phi (xi x) / phi x) = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (C * Real.exp (b * t')) * phi x'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (xi x') t'
    partialT u x t =
      a * partialXX u x t + b * u x t * Real.log (u x t) + u x t * f (w x t / u x t) := by
  intro u w
  set E : ℝ := Real.exp (C * Real.exp (b * t))
  have hu : u = fun x' t' ↦ phi x' * Real.exp (C * Real.exp (b * t')) := by
    ext x' t'
    exact mul_comm _ _
  have hpsi : HasDerivAt (fun t' : ℝ ↦ Real.exp (C * Real.exp (b * t')))
      (E * (C * (Real.exp (b * t) * b))) t :=
    ((((hasDerivAt_id t).const_mul b).congr_deriv (mul_one b)).exp.const_mul C).exp
  have hT : partialT u x t = E * (C * b * Real.exp (b * t) * phi x) := by
    rw [hu, partialT_mul_sep hpsi.differentiableAt, hpsi.deriv]
    ring
  have hXX : partialXX u x t = E * deriv (deriv phi) x := by
    rw [hu, partialXX_mul_sep hphi hphi']
    ring
  have hlog : Real.log (u x t) = C * Real.exp (b * t) + Real.log (phi x) := by
    dsimp [u]
    rw [Real.log_mul (Real.exp_ne_zero _) hphi_pos.ne', Real.log_exp]
  have hratio : w x t / u x t = phi (xi x) / phi x := by
    dsimp [u, w]
    exact mul_div_mul_left _ _ (Real.exp_ne_zero _)
  rw [hT, hXX, hlog, hratio]
  have hmul := congrArg (E * ·) hode
  have hu_eq : u x t = E * phi x := rfl
  rw [hu_eq]
  linarith

/-- Equation 31 (`eq:0004`): specialization of `eq31_general` to `w = u(p x, t)`. -/
theorem eq31 {a b p C : ℝ} {f phi : ℝ → ℝ} {x t : ℝ}
    (hphi : Differentiable ℝ phi) (hphi' : DifferentiableAt ℝ (deriv phi) x)
    (hphi_pos : 0 < phi x)
    (hode : a * deriv (deriv phi) x + b * phi x * Real.log (phi x) +
      phi x * f (phi (p * x) / phi x) = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (C * Real.exp (b * t')) * phi x'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') t'
    partialT u x t =
      a * partialXX u x t + b * u x t * Real.log (u x t) + u x t * f (w x t / u x t) :=
  eq31_general hphi hphi' hphi_pos hode

/-! ### Subsection 4.2: More Complex Nonlinear Equations (Equations 32–36) -/

/-- Equation 32 (`eq:xz`): `u_t = a (u^k u_x)_x + u f(w / u)` with `w = u(p x, t)` admits
`u(x, t) = exp(2 λ t) U(z)`, `z = exp(-k λ t) x`, when
`2 λ U - k λ z U' = a (U^k U')' + U f(U(pz) / U(z))`. -/
theorem eq32 {a k lam p : ℝ} {f U : ℝ → ℝ} {x t : ℝ}
    (hU : Differentiable ℝ U)
    (hUk : DifferentiableAt ℝ (fun z' ↦ U z' ^ k * deriv U z') (Real.exp (-k * lam * t) * x))
    (hode : 2 * lam * U (Real.exp (-k * lam * t) * x) -
      k * lam * (Real.exp (-k * lam * t) * x) * deriv U (Real.exp (-k * lam * t) * x) =
      a * deriv (fun z' ↦ U z' ^ k * deriv U z') (Real.exp (-k * lam * t) * x) +
      U (Real.exp (-k * lam * t) * x) *
        f (U (p * (Real.exp (-k * lam * t) * x)) / U (Real.exp (-k * lam * t) * x))) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.exp (2 * lam * t') * U (Real.exp (-k * lam * t') * x')
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') t'
    partialT u x t =
      a * partialX (fun x' t' ↦ u x' t' ^ k * partialX u x' t') x t +
        u x t * f (w x t / u x t) := by
  intro u w
  set z : ℝ := Real.exp (-k * lam * t) * x
  set E2 : ℝ := Real.exp (2 * lam * t)
  set Ek : ℝ := Real.exp (-k * lam * t)
  have hT : partialT u x t = E2 * (2 * lam * U z - k * lam * z * deriv U z) :=
    partialT_exp_selfSimilar hU.differentiableAt
  have hflux_eq : ∀ x', u x' t ^ k * partialX u x' t =
      Real.exp ((k + 2) * lam * t) * (U (Ek * x') ^ k * deriv U (Ek * x')) := by
    intro x'
    have hpow : u x' t ^ k = Real.exp (2 * k * lam * t) * U (Ek * x') ^ k := by
      dsimp [u]
      rw [mul_rpow_of_pos_left (Real.exp_pos _) (U (Ek * x')) k,
        Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      ring_nf
    rw [hpow, partialX_exp_selfSimilar hU.differentiableAt]
    have hexp : Real.exp (2 * k * lam * t) * Real.exp ((2 - k) * lam * t) =
        Real.exp ((k + 2) * lam * t) := by
      rw [← Real.exp_add]
      ring_nf
    calc
      Real.exp (2 * k * lam * t) * U (Ek * x') ^ k *
          (Real.exp ((2 - k) * lam * t) * deriv U (Ek * x'))
        = (Real.exp (2 * k * lam * t) * Real.exp ((2 - k) * lam * t)) *
            (U (Ek * x') ^ k * deriv U (Ek * x')) := by ring
      _ = Real.exp ((k + 2) * lam * t) * (U (Ek * x') ^ k * deriv U (Ek * x')) := by rw [hexp]
  have hflux_deriv : HasDerivAt (fun x' ↦ u x' t ^ k * partialX u x' t)
      (E2 * deriv (fun z' ↦ U z' ^ k * deriv U z') z) x := by
    have hlin : HasDerivAt (fun x' ↦ Ek * x') Ek x :=
      ((hasDerivAt_id' x).const_mul Ek).congr_deriv (mul_one Ek)
    have hcomp := (hUk.hasDerivAt.comp x hlin).const_mul (Real.exp ((k + 2) * lam * t))
    have hcomp' : HasDerivAt
        (fun x' ↦ Real.exp ((k + 2) * lam * t) * (U (Ek * x') ^ k * deriv U (Ek * x')))
        (Real.exp ((k + 2) * lam * t) *
          (deriv (fun z' ↦ U z' ^ k * deriv U z') z * Ek)) x :=
      hcomp
    have heq : (fun x' ↦ u x' t ^ k * partialX u x' t) =
        fun x' ↦ Real.exp ((k + 2) * lam * t) * (U (Ek * x') ^ k * deriv U (Ek * x')) :=
      funext hflux_eq
    rw [heq]
    refine hcomp'.congr_deriv ?_
    have hexp2 : Real.exp ((k + 2) * lam * t) * Ek = E2 := by
      dsimp [Ek, E2]
      rw [← Real.exp_add]
      ring_nf
    calc
      Real.exp ((k + 2) * lam * t) * (deriv (fun z' ↦ U z' ^ k * deriv U z') z * Ek)
        = (Real.exp ((k + 2) * lam * t) * Ek) * deriv (fun z' ↦ U z' ^ k * deriv U z') z := by
          ring
      _ = E2 * deriv (fun z' ↦ U z' ^ k * deriv U z') z := by rw [hexp2]
  have hXX : partialX (fun x' t' ↦ u x' t' ^ k * partialX u x' t') x t =
      E2 * deriv (fun z' ↦ U z' ^ k * deriv U z') z :=
    partialX_of_hasDerivAt hflux_deriv
  have hratio : w x t / u x t = U (p * z) / U z := by
    dsimp [u, w, z]
    rw [show Ek * (p * x) = p * (Ek * x) from by ring]
    exact mul_div_mul_left _ _ (Real.exp_ne_zero _)
  rw [hT, hXX, hratio]
  have hmul := congrArg (E2 * ·) hode
  have hu_eq : u x t = E2 * U z := rfl
  rw [hu_eq]
  linarith

/-- Equation 33 (`eq:xz*`, Remark `s:4`): for `k ≠ 0` and `0 < t`,
`u_t = a (u^k u_x)_x + u^(k+1) f(w / u)` with `w = u(ξ(x), t)` admits `u(x, t) = t^(-1/k) φ(x)`
when `a (φ^k φ')' + (1/k) φ + φ^(k+1) f(φ(ξ(x)) / φ(x)) = 0`. -/
theorem eq33_general {a k : ℝ} {f phi xi : ℝ → ℝ} {x t : ℝ}
    (hk : k ≠ 0) (ht : 0 < t)
    (hphi : Differentiable ℝ phi)
    (hphik : DifferentiableAt ℝ (fun x' ↦ phi x' ^ k * deriv phi x') x)
    (hode : a * deriv (fun x' ↦ phi x' ^ k * deriv phi x') x +
      (1 / k) * phi x + phi x ^ (k + 1) * f (phi (xi x) / phi x) = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ t' ^ (-(1 / k)) * phi x'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (xi x') t'
    partialT u x t =
      a * partialX (fun x' t' ↦ u x' t' ^ k * partialX u x' t') x t +
        u x t ^ (k + 1) * f (w x t / u x t) := by
  intro u w
  set c : ℝ := -(1 / k)
  set T : ℝ := t ^ (c - 1)
  have hu : u = fun x' t' ↦ phi x' * t' ^ c := by
    ext x' t'
    exact mul_comm _ _
  have htpow : HasDerivAt (fun t' : ℝ ↦ t' ^ c) (c * T) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hT : partialT u x t = T * (-(1 / k) * phi x) := by
    rw [hu, partialT_mul_sep htpow.differentiableAt, htpow.deriv]
    ring
  have htc : 0 < t ^ c := Real.rpow_pos_of_pos ht c
  have htk : (t ^ c) ^ k * t ^ c = T := by
    rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 1
    dsimp [c]
    field_simp
    ring
  have htk1 : (t ^ c) ^ (k + 1) = T := by
    rw [← Real.rpow_mul ht.le]
    congr 1
    dsimp [c]
    field_simp
    ring
  have hflux_eq : ∀ x', u x' t ^ k * partialX u x' t = T * (phi x' ^ k * deriv phi x') := by
    intro x'
    have hpow : u x' t ^ k = (t ^ c) ^ k * phi x' ^ k := by
      dsimp [u]
      exact mul_rpow_of_pos_left htc (phi x') k
    have hx' : partialX u x' t = deriv phi x' * t ^ c := by
      rw [hu, partialX_mul_sep hphi.differentiableAt]
    rw [hpow, hx']
    calc
      (t ^ c) ^ k * phi x' ^ k * (deriv phi x' * t ^ c)
        = ((t ^ c) ^ k * t ^ c) * (phi x' ^ k * deriv phi x') := by ring
      _ = T * (phi x' ^ k * deriv phi x') := by rw [htk]
  have hflux_deriv : HasDerivAt (fun x' ↦ u x' t ^ k * partialX u x' t)
      (T * deriv (fun x' ↦ phi x' ^ k * deriv phi x') x) x := by
    have heq : (fun x' ↦ T * (phi x' ^ k * deriv phi x')) =
        fun x' ↦ u x' t ^ k * partialX u x' t :=
      funext fun x' ↦ (hflux_eq x').symm
    simpa [heq] using hphik.hasDerivAt.const_mul T
  have hXX : partialX (fun x' t' ↦ u x' t' ^ k * partialX u x' t') x t =
      T * deriv (fun x' ↦ phi x' ^ k * deriv phi x') x :=
    partialX_of_hasDerivAt hflux_deriv
  have huk1 : u x t ^ (k + 1) = T * phi x ^ (k + 1) := by
    dsimp [u]
    rw [mul_rpow_of_pos_left htc (phi x) (k + 1), htk1]
  have hratio : w x t / u x t = phi (xi x) / phi x := by
    dsimp [u, w]
    exact mul_div_mul_left _ _ htc.ne'
  rw [hT, hXX, huk1, hratio]
  have hmul := congrArg (T * ·) hode
  linarith

/-- Equation 33 (`eq:xz*`): specialization of `eq33_general` to `w = u(p x, t)`. -/
theorem eq33 {a k p : ℝ} {f phi : ℝ → ℝ} {x t : ℝ}
    (hk : k ≠ 0) (ht : 0 < t)
    (hphi : Differentiable ℝ phi)
    (hphik : DifferentiableAt ℝ (fun x' ↦ phi x' ^ k * deriv phi x') x)
    (hode : a * deriv (fun x' ↦ phi x' ^ k * deriv phi x') x +
      (1 / k) * phi x + phi x ^ (k + 1) * f (phi (p * x) / phi x) = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ t' ^ (-(1 / k)) * phi x'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') t'
    partialT u x t =
      a * partialX (fun x' t' ↦ u x' t' ^ k * partialX u x' t') x t +
        u x t ^ (k + 1) * f (w x t / u x t) :=
  eq33_general hk ht hphi hphik hode

/-- Equation 34 (`eq:xz***`, Remark `s:4`): for `k + 1 ≠ 0`, `u_t = a (u^k u_x)_x + b u^(-k) +
f(u^(k+1) - w^(k+1))` with `w = u(ξ(x), t)` admits `u(x, t) = (b (k + 1) t + φ(x))^(1/(k+1))`
when `0 < b (k + 1) t + φ(x)`, `0 ≤ b (k + 1) t + φ(ξ(x))`, and
`a φ'' + (k + 1) f(φ(x) - φ(ξ(x))) = 0`. -/
theorem eq34_general {a b k : ℝ} {f phi xi : ℝ → ℝ} {x t : ℝ}
    (hk1 : k + 1 ≠ 0)
    (hpos : 0 < b * (k + 1) * t + phi x)
    (hpos_xi : 0 ≤ b * (k + 1) * t + phi (xi x))
    (hphi : Differentiable ℝ phi) (hphi' : DifferentiableAt ℝ (deriv phi) x)
    (hode : a * deriv (deriv phi) x + (k + 1) * f (phi x - phi (xi x)) = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ (b * (k + 1) * t' + phi x') ^ (1 / (k + 1))
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (xi x') t'
    partialT u x t =
      a * partialX (fun x' t' ↦ u x' t' ^ k * partialX u x' t') x t +
        b * u x t ^ (-k) + f (u x t ^ (k + 1) - w x t ^ (k + 1)) := by
  intro u w
  set Phi : ℝ → ℝ → ℝ := fun x' t' ↦ b * (k + 1) * t' + phi x'
  have hPhi_cont : Continuous (fun x' ↦ Phi x' t) :=
    continuous_const.add hphi.continuous
  have hPhi_nhds : ∀ᶠ x' in 𝓝 x, 0 < Phi x' t :=
    (isOpen_lt continuous_const hPhi_cont).mem_nhds hpos
  have hflux_nhds :
      (fun x' ↦ u x' t ^ k * partialX u x' t) =ᶠ[𝓝 x] fun x' ↦ (1 / (k + 1)) * deriv phi x' := by
    refine hPhi_nhds.mono fun x' hx' ↦ ?_
    have hPhi_x' : HasDerivAt (fun x'' ↦ Phi x'' t) (deriv phi x') x' :=
      (hphi.differentiableAt.hasDerivAt).const_add (b * (k + 1) * t)
    have hux' : partialX u x' t =
        (1 / (k + 1)) * Phi x' t ^ (1 / (k + 1) - 1) * deriv phi x' :=
      partialX_rpow_comp (Phi := Phi) hx'.ne' hPhi_x'
    have huk : u x' t ^ k = Phi x' t ^ (k / (k + 1)) := by
      dsimp [u, Phi]
      rw [← Real.rpow_mul hx'.le]
      congr 1
      ring
    dsimp only
    rw [huk, hux']
    have hzero : k / (k + 1) + (1 / (k + 1) - 1) = 0 := by
      field_simp
      ring
    calc
      Phi x' t ^ (k / (k + 1)) *
          ((1 / (k + 1)) * Phi x' t ^ (1 / (k + 1) - 1) * deriv phi x')
        = (1 / (k + 1)) * (Phi x' t ^ (k / (k + 1)) * Phi x' t ^ (1 / (k + 1) - 1)) *
            deriv phi x' := by ring
      _ = (1 / (k + 1)) * Phi x' t ^ (k / (k + 1) + (1 / (k + 1) - 1)) * deriv phi x' := by
          rw [← Real.rpow_add hx']
      _ = (1 / (k + 1)) * deriv phi x' := by rw [hzero, Real.rpow_zero, mul_one]
  have hXX : partialX (fun x' t' ↦ u x' t' ^ k * partialX u x' t') x t =
      (1 / (k + 1)) * deriv (deriv phi) x := by
    rw [partialX_apply, hflux_nhds.deriv_eq]
    exact (hphi'.hasDerivAt.const_mul (1 / (k + 1))).deriv
  have hPhi_t : HasDerivAt (fun t' ↦ Phi x t') (b * (k + 1)) t := by
    have h1 : HasDerivAt (fun t' : ℝ ↦ b * (k + 1) * t') (b * (k + 1)) t :=
      ((hasDerivAt_id' t).const_mul (b * (k + 1))).congr_deriv (mul_one _)
    exact h1.add_const (phi x)
  have hT : partialT u x t = b * Phi x t ^ (1 / (k + 1) - 1) := by
    rw [partialT_rpow_comp (Phi := Phi) hpos.ne' hPhi_t]
    calc
      1 / (k + 1) * Phi x t ^ (1 / (k + 1) - 1) * (b * (k + 1))
        = b * ((k + 1) * (1 / (k + 1))) * Phi x t ^ (1 / (k + 1) - 1) := by ring
      _ = b * Phi x t ^ (1 / (k + 1) - 1) := by rw [mul_one_div_cancel hk1, mul_one]
  have hu_negk : u x t ^ (-k) = Phi x t ^ (1 / (k + 1) - 1) := by
    dsimp [u, Phi]
    rw [← Real.rpow_mul hpos.le]
    congr 1
    field_simp
    ring
  have huk1 : u x t ^ (k + 1) = Phi x t := by
    dsimp [u, Phi]
    rw [← Real.rpow_mul hpos.le, one_div_mul_cancel hk1, Real.rpow_one]
  have hwk1 : w x t ^ (k + 1) = Phi (xi x) t := by
    dsimp [u, w, Phi]
    rw [← Real.rpow_mul hpos_xi, one_div_mul_cancel hk1, Real.rpow_one]
  have hdiff : u x t ^ (k + 1) - w x t ^ (k + 1) = phi x - phi (xi x) := by
    rw [huk1, hwk1]
    dsimp [Phi]
    ring
  rw [hT, hXX, hu_negk, hdiff]
  have hode' : a * ((1 / (k + 1)) * deriv (deriv phi) x) + f (phi x - phi (xi x)) = 0 := by
    calc
      a * ((1 / (k + 1)) * deriv (deriv phi) x) + f (phi x - phi (xi x))
        = 1 / (k + 1) * (a * deriv (deriv phi) x + (k + 1) * f (phi x - phi (xi x))) := by
          field_simp
      _ = 1 / (k + 1) * 0 := by rw [hode]
      _ = 0 := mul_zero _
  linarith

/-- Equation 34 (`eq:xz***`): specialization of `eq34_general` to `w = u(p x, t)`. -/
theorem eq34 {a b k p : ℝ} {f phi : ℝ → ℝ} {x t : ℝ}
    (hk1 : k + 1 ≠ 0)
    (hpos : 0 < b * (k + 1) * t + phi x)
    (hpos_p : 0 ≤ b * (k + 1) * t + phi (p * x))
    (hphi : Differentiable ℝ phi) (hphi' : DifferentiableAt ℝ (deriv phi) x)
    (hode : a * deriv (deriv phi) x + (k + 1) * f (phi x - phi (p * x)) = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ (b * (k + 1) * t' + phi x') ^ (1 / (k + 1))
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') t'
    partialT u x t =
      a * partialX (fun x' t' ↦ u x' t' ^ k * partialX u x' t') x t +
        b * u x t ^ (-k) + f (u x t ^ (k + 1) - w x t ^ (k + 1)) :=
  eq34_general hk1 hpos hpos_p hphi hphi' hode

/-- Equation 35 (`eq:xz**`, Remark `s:4`): for `λ ≠ 0` and `0 < t`,
`u_t = a (exp(λ u) u_x)_x + exp(λ u) f(u - w)` with `w = u(ξ(x), t)` admits
`u(x, t) = -(1/λ) ln t + φ(x)` when
`a (exp(λ φ) φ')' + 1/λ + exp(λ φ(x)) f(φ(x) - φ(ξ(x))) = 0`. -/
theorem eq35_general {a lam : ℝ} {f phi xi : ℝ → ℝ} {x t : ℝ}
    (hlam : lam ≠ 0) (ht : 0 < t)
    (hphi : Differentiable ℝ phi)
    (hphie : DifferentiableAt ℝ (fun x' ↦ Real.exp (lam * phi x') * deriv phi x') x)
    (hode : a * deriv (fun x' ↦ Real.exp (lam * phi x') * deriv phi x') x +
      1 / lam + Real.exp (lam * phi x) * f (phi x - phi (xi x)) = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ -(1 / lam) * Real.log t' + phi x'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (xi x') t'
    partialT u x t =
      a * partialX (fun x' t' ↦ Real.exp (lam * u x' t') * partialX u x' t') x t +
        Real.exp (lam * u x t) * f (u x t - w x t) := by
  intro u w
  have hu : u = fun x' t' ↦ phi x' + -(1 / lam) * Real.log t' := by
    ext x' t'
    exact add_comm _ _
  have hpsi : HasDerivAt (fun t' : ℝ ↦ -(1 / lam) * Real.log t') (-(1 / lam) * t⁻¹) t :=
    (Real.hasDerivAt_log ht.ne').const_mul (-(1 / lam))
  have hT : partialT u x t = t⁻¹ * (-(1 / lam)) := by
    rw [hu, partialT_add_sep hpsi.differentiableAt, hpsi.deriv]
    ring
  have hexp_eq : ∀ x', Real.exp (lam * u x' t) = t⁻¹ * Real.exp (lam * phi x') := by
    intro x'
    dsimp [u]
    have hmul : lam * (-(1 / lam) * Real.log t + phi x') = -Real.log t + lam * phi x' := by
      field_simp
    rw [hmul, Real.exp_add, Real.exp_neg, Real.exp_log ht]
  have hflux_eq : ∀ x', Real.exp (lam * u x' t) * partialX u x' t =
      t⁻¹ * (Real.exp (lam * phi x') * deriv phi x') := by
    intro x'
    have hx' : partialX u x' t = deriv phi x' := by
      rw [hu]
      exact partialX_add_sep hphi.differentiableAt
    rw [hexp_eq x', hx']
    ring
  have hflux_deriv : HasDerivAt (fun x' ↦ Real.exp (lam * u x' t) * partialX u x' t)
      (t⁻¹ * deriv (fun x' ↦ Real.exp (lam * phi x') * deriv phi x') x) x := by
    have heq : (fun x' ↦ t⁻¹ * (Real.exp (lam * phi x') * deriv phi x')) =
        fun x' ↦ Real.exp (lam * u x' t) * partialX u x' t :=
      funext fun x' ↦ (hflux_eq x').symm
    simpa [heq] using hphie.hasDerivAt.const_mul t⁻¹
  have hXX : partialX (fun x' t' ↦ Real.exp (lam * u x' t') * partialX u x' t') x t =
      t⁻¹ * deriv (fun x' ↦ Real.exp (lam * phi x') * deriv phi x') x :=
    partialX_of_hasDerivAt hflux_deriv
  have hdiff : u x t - w x t = phi x - phi (xi x) := by
    dsimp [u, w]
    ring
  rw [hT, hXX, hexp_eq x, hdiff]
  have hmul := congrArg (t⁻¹ * ·) hode
  linarith

/-- Equation 35 (`eq:xz**`): specialization of `eq35_general` to `w = u(p x, t)`. -/
theorem eq35 {a lam p : ℝ} {f phi : ℝ → ℝ} {x t : ℝ}
    (hlam : lam ≠ 0) (ht : 0 < t)
    (hphi : Differentiable ℝ phi)
    (hphie : DifferentiableAt ℝ (fun x' ↦ Real.exp (lam * phi x') * deriv phi x') x)
    (hode : a * deriv (fun x' ↦ Real.exp (lam * phi x') * deriv phi x') x +
      1 / lam + Real.exp (lam * phi x) * f (phi x - phi (p * x)) = 0) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ -(1 / lam) * Real.log t' + phi x'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') t'
    partialT u x t =
      a * partialX (fun x' t' ↦ Real.exp (lam * u x' t') * partialX u x' t') x t +
        Real.exp (lam * u x t) * f (u x t - w x t) :=
  eq35_general hlam ht hphi hphie hode

/-- Equation 36 (`eq:700`, Remark `s:4`): `u_t = (f'(u) u_x)_x + a / f'(u) + g(f(u) - f(w))`
with `w = u(ξ(x), t)` admits the implicit traveling-wave solution `f(u(x, t)) = a t + φ(x)`
when `f'(u(x, t)) ≠ 0` and `φ'' + g(φ(x) - φ(ξ(x))) = 0`. -/
theorem eq36_general {a : ℝ} {f g phi xi : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hfx : ∀ᶠ x' in 𝓝 x, f (u x' t) = a * t + phi x')
    (hft : ∀ᶠ t' in 𝓝 t, f (u x t') = a * t' + phi x)
    (hfw : f (u (xi x) t) = a * t + phi (xi x))
    (hux : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ (fun x'' ↦ u x'' t) x')
    (hut : DifferentiableAt ℝ (fun t' ↦ u x t') t)
    (hf : Differentiable ℝ f)
    (hdf0 : deriv f (u x t) ≠ 0)
    (hphi : Differentiable ℝ phi)
    (hode : deriv (deriv phi) x + g (phi x - phi (xi x)) = 0) :
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (xi x') t'
    partialT u x t =
      partialX (fun x' t' ↦ deriv f (u x' t') * partialX u x' t') x t +
        a / deriv f (u x t) + g (f (u x t) - f (w x t)) := by
  intro w
  have hRt : HasDerivAt (fun t' ↦ a * t' + phi x) a t :=
    (((hasDerivAt_id' t).const_mul a).congr_deriv (mul_one a)).add_const (phi x)
  have himpT : deriv f (u x t) * partialT u x t = a :=
    implicit_partialT (u := u) (R := fun x' t' ↦ a * t' + phi x')
      hft hut.hasDerivAt (hf (u x t)).hasDerivAt hRt
  have hT : partialT u x t = a / deriv f (u x t) :=
    eq_div_of_mul_eq hdf0 (by rw [mul_comm]; exact himpT)
  have hfx_nhds : ∀ᶠ x' in 𝓝 x, ∀ᶠ x'' in 𝓝 x', f (u x'' t) = a * t + phi x'' :=
    hfx.eventually_nhds
  have hflux_nhds :
      (fun x' ↦ deriv f (u x' t) * partialX u x' t) =ᶠ[𝓝 x] deriv phi := by
    refine (hfx_nhds.and hux).mono fun x' ⟨hfx', hux'⟩ ↦ ?_
    have hRx' : HasDerivAt (fun x'' ↦ a * t + phi x'') (deriv phi x') x' :=
      hphi.differentiableAt.hasDerivAt.const_add (a * t)
    exact implicit_partialX (u := u) (R := fun x'' t'' ↦ a * t'' + phi x'')
      hfx' hux'.hasDerivAt (hf (u x' t)).hasDerivAt hRx'
  have hXX : partialX (fun x' t' ↦ deriv f (u x' t') * partialX u x' t') x t =
      deriv (deriv phi) x := by
    rw [partialX_apply, hflux_nhds.deriv_eq]
  have hdiff : f (u x t) - f (w x t) = phi x - phi (xi x) := by
    dsimp [w]
    rw [hfx.self_of_nhds, hfw]
    ring
  rw [hT, hXX, hdiff]
  linarith [hode]

/-- Equation 36 (`eq:700`): specialization of `eq36_general` to `w = u(p x, t)`. -/
theorem eq36 {a p : ℝ} {f g phi : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hfx : ∀ᶠ x' in 𝓝 x, f (u x' t) = a * t + phi x')
    (hft : ∀ᶠ t' in 𝓝 t, f (u x t') = a * t' + phi x)
    (hfw : f (u (p * x) t) = a * t + phi (p * x))
    (hux : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ (fun x'' ↦ u x'' t) x')
    (hut : DifferentiableAt ℝ (fun t' ↦ u x t') t)
    (hf : Differentiable ℝ f)
    (hdf0 : deriv f (u x t) ≠ 0)
    (hphi : Differentiable ℝ phi)
    (hode : deriv (deriv phi) x + g (phi x - phi (p * x)) = 0) :
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (p * x') t'
    partialT u x t =
      partialX (fun x' t' ↦ deriv f (u x' t') * partialX u x' t') x t +
        a / deriv f (u x t) + g (f (u x t) - f (w x t)) :=
  eq36_general hfx hft hfw hux hut hf hdf0 hphi hode

/-! ### Joint Non-Vacuity Examples for Section 4 -/

/-- Non-vacuity check for `eq28_general`: `u(x, t) = t + sin x` with nonlinear shift
`ξ(x) = x + π`, `a = 1`, `C = 1`, `f(y) = y / 2 + 1`. -/
example (x t : ℝ) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦ 1 * t' + Real.sin x'
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (x' + Real.pi) t'
    partialT u x t = 1 * partialXX u x t + ((u x t - w x t) / 2 + 1) := by
  have hphi : Differentiable ℝ Real.sin := Real.differentiable_sin
  have hderiv : deriv Real.sin = Real.cos := by
    ext y
    exact (Real.hasDerivAt_sin y).deriv
  have hphi' : DifferentiableAt ℝ (deriv Real.sin) x := by
    rw [hderiv]
    exact Real.differentiableAt_cos
  have hode : 1 * deriv (deriv Real.sin) x - 1 +
      ((Real.sin x - Real.sin (x + Real.pi)) / 2 + 1) = 0 := by
    rw [hderiv, (Real.hasDerivAt_cos x).deriv, Real.sin_add_pi]
    ring
  exact eq28_general (a := 1) (C := 1) (f := fun y ↦ y / 2 + 1)
    (phi := Real.sin) (xi := fun y ↦ y + Real.pi) (x := x) (t := t) hphi hphi' hode

/-- Non-vacuity check for `eq36_general`: implicit solution `exp(u(x, t)) = t + 2 + cos x`
with `ξ(x) = x + π`, `a = 1`, `g(y) = y / 2`, `0 < t`. -/
example {x t : ℝ} (ht : 0 < t) :
    partialT (fun x' t' ↦ Real.log (t' + 2 + Real.cos x')) x t =
      partialX (fun x' t' ↦
        deriv Real.exp (Real.log (t' + 2 + Real.cos x')) *
          partialX (fun x'' t'' ↦ Real.log (t'' + 2 + Real.cos x'')) x' t') x t +
        1 / deriv Real.exp (Real.log (t + 2 + Real.cos x)) +
        (Real.exp (Real.log (t + 2 + Real.cos x)) -
          Real.exp (Real.log (t + 2 + Real.cos (x + Real.pi)))) / 2 := by
  let phi : ℝ → ℝ := fun y ↦ 2 + Real.cos y
  let xi : ℝ → ℝ := fun y ↦ y + Real.pi
  let u : ℝ → ℝ → ℝ := fun x' t' ↦ Real.log (t' + 2 + Real.cos x')
  have hpos : ∀ x' {t' : ℝ}, 0 < t' → 0 < t' + 2 + Real.cos x' := by
    intro x' t' ht'
    have hcos : -1 ≤ Real.cos x' := Real.neg_one_le_cos x'
    linarith
  have hfx : ∀ᶠ x' in 𝓝 x, Real.exp (u x' t) = 1 * t + phi x' :=
    Eventually.of_forall fun x' ↦ by
      dsimp [u, phi]
      rw [Real.exp_log (hpos x' ht)]
      ring
  have hft : ∀ᶠ t' in 𝓝 t, Real.exp (u x t') = 1 * t' + phi x := by
    refine (eventually_gt_nhds ht).mono fun t' ht' ↦ ?_
    dsimp [u, phi]
    rw [Real.exp_log (hpos x ht')]
    ring
  have hfw : Real.exp (u (xi x) t) = 1 * t + phi (xi x) := by
    dsimp [u, phi, xi]
    rw [Real.exp_log (hpos (x + Real.pi) ht)]
    ring
  have hux : ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ (fun x'' ↦ u x'' t) x' :=
    Eventually.of_forall fun x' ↦
      ((Real.differentiableAt_cos.const_add (t + 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun x'' ↦ by ring)).log (hpos x' ht).ne'
  have hut : DifferentiableAt ℝ (fun t' ↦ u x t') t :=
    (((hasDerivAt_id' t).add_const (2 + Real.cos x)).differentiableAt.congr_of_eventuallyEq
      (Eventually.of_forall fun t' ↦ by ring)).log (hpos x ht).ne'
  have hdf0 : deriv Real.exp (u x t) ≠ 0 := by
    rw [Real.deriv_exp]
    exact Real.exp_ne_zero _
  have hphi : Differentiable ℝ phi := (differentiable_const 2).add Real.differentiable_cos
  have hdphi : deriv phi = fun y ↦ -Real.sin y := by
    ext y
    exact ((Real.hasDerivAt_cos y).const_add 2).deriv
  have hode : deriv (deriv phi) x + (phi x - phi (xi x)) / 2 = 0 := by
    rw [hdphi, show (fun y ↦ -Real.sin y) = -Real.sin from rfl, (Real.hasDerivAt_sin x).neg.deriv]
    dsimp [phi, xi]
    rw [Real.cos_add_pi]
    ring
  exact eq36_general (a := 1) (f := Real.exp) (g := fun y ↦ y / 2) (phi := phi) (xi := xi)
    (u := u) hfx hft hfw hux hut Real.differentiable_exp hdf0 hphi hode

/-- Non-vacuity check for `eq32`: `u(x, t) = exp(2 t + exp(-t) x)` with `k = 1`, `λ = 1`,
`a = 1`, `p = 2`, `f(y) = 2 - ln y - 2 y`. -/
example (x t : ℝ) :
    let u : ℝ → ℝ → ℝ := fun x' t' ↦
      Real.exp (2 * 1 * t') * Real.exp (Real.exp (-1 * 1 * t') * x')
    let w : ℝ → ℝ → ℝ := fun x' t' ↦ u (2 * x') t'
    let f : ℝ → ℝ := fun y ↦ 2 - Real.log y - 2 * y
    partialT u x t =
      1 * partialX (fun x' t' ↦ u x' t' ^ (1 : ℝ) * partialX u x' t') x t +
        u x t * f (w x t / u x t) := by
  set z : ℝ := Real.exp (-1 * 1 * t) * x
  have hflux : (fun z' ↦ Real.exp z' ^ (1 : ℝ) * deriv Real.exp z') =
      fun z' ↦ Real.exp (2 * z') := by
    ext z'
    rw [Real.rpow_one, Real.deriv_exp, ← Real.exp_add, two_mul]
  have hUk : DifferentiableAt ℝ (fun z' ↦ Real.exp z' ^ (1 : ℝ) * deriv Real.exp z') z := by
    rw [hflux]
    exact (Real.differentiable_exp.comp (differentiable_id.const_mul 2)).differentiableAt
  have hode : 2 * 1 * Real.exp z - 1 * 1 * z * deriv Real.exp z =
      1 * deriv (fun z' ↦ Real.exp z' ^ (1 : ℝ) * deriv Real.exp z') z +
        Real.exp z * (2 - Real.log (Real.exp (2 * z) / Real.exp z) -
          2 * (Real.exp (2 * z) / Real.exp z)) := by
    rw [hflux, Real.deriv_exp]
    have hd : deriv (fun z' : ℝ ↦ Real.exp (2 * z')) z = Real.exp (2 * z) * 2 :=
      ((((hasDerivAt_id' z).const_mul 2).congr_deriv (mul_one 2)).exp).deriv
    have hdiv : Real.exp (2 * z) / Real.exp z = Real.exp z := by
      rw [two_mul, Real.exp_add, mul_div_cancel_right₀ _ (Real.exp_ne_zero z)]
    rw [hd, hdiv, Real.log_exp, show (2 : ℝ) * z = z + z from by ring, Real.exp_add]
    ring
  exact eq32 (a := 1) (k := 1) (lam := 1) (p := 2) (f := fun y ↦ 2 - Real.log y - 2 * y)
    Real.differentiable_exp hUk hode

end Papers.arxiv_2103_01666
