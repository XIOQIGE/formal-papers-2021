module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andronikos Paliathanasis, "Periodic solutions from Lie symmetries for the generalized Chen-Lee-Liu
equation", arXiv:2109.02060 (v1), https://arxiv.org/abs/2109.02060. Original paper copyright (c)
2021 Andronikos Paliathanasis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2109_02060.Equations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lie Similarity Reductions: Static (`X_1`), Stationary (`X_2`), and Traveling-Wave (`X_1 + α X_2`)

Formalizes Subsections 2.1.1–2.1.3 of Paliathanasis (`arXiv:2109.02060v1`):
1. Static reduction under `X_1 = ∂_t`: reduced system `(gc.04)`–`(gc.05)`, first integrals
   `(gc.06)`–`(gc.08)`, reduced second-order ODE `(gc.09)`, translation invariance under `X_2`,
   exact quadrature conservation law `(gc.10)`, non-vacuity witness, and discrepancies in
   `(gc.08)`/`C_2` and `(gc.10)`.
2. Spatially homogeneous reduction under `X_2 = ∂_x`: characterization `(ρ₀'(t) = 0, u₀'(t) = 0)`.
3. Traveling-wave reduction under `X_1 + α X_2`: first integrals `(gc.12)`–`(gc.13)`, reduced ODE
   `(gc.14)`, quadrature conservation law, PDE solution theorem, non-vacuity witness, and
   discrepancy in `(gc.13)`/`\bar{C}_2`.

## Main declarations

- `staticReducedODEResidual`, `staticReducedODEResidual_translation_invariant`,
  `staticQuadratureInvariant`, `hasDerivAt_staticQuadratureInvariant`,
  `isMadelungSolution_static_of_ode`, `isMadelungSolution_static_nonempty`,
  `paper_gc08_static_reduction_discrepancy`, `paper_gc10_quadrature_discrepancy`.
- `isMadelungSolution_spatiallyHomogeneous_iff`.
- `travelingWaveReducedODEResidual`, `travelingWaveReducedODEResidual_zero`,
  `travelingWaveQuadratureInvariant`, `hasDerivAt_travelingWaveQuadratureInvariant`,
  `isMadelungSolution_travelingWave_of_ode`, `isMadelungSolution_travelingWave_nonempty`,
  `paper_gc13_travelingWave_discrepancy`.

## Source correspondence

Corresponds to `draftCCL.tex` (`arXiv:2109.02060v1`):
- Subsection 2.1.1 (`\eqref{gc.04}`–`\eqref{gc.10}`, lines 277–334)
- Subsection 2.1.2 (lines 365–371)
- Subsection 2.1.3 (`\eqref{gc.12}`–`\eqref{gc.14}`, lines 372–414)

## Formalization Notes

In `draftCCL.tex` (`arXiv:2109.02060v1`):
- Eq. `(gc.08)` (line 302) prints `-(1/2) δ ρ^2` instead of `-(1/2) δ ρ`, and line 309 prints
  `C_2 = c_2/2 - δ c_1` instead of `2 c_2 - δ c_1` (`paper_gc08_static_reduction_discrepancy`).
- Eq. `(gc.10)` (lines 316–318) prints `-(δ / 8) ϱ^6 - (1 / 4) ϱ^4` instead of
  `+(δ^2 / 8) ϱ^6 - (1 / 2) ϱ^4` (`paper_gc10_quadrature_discrepancy`).
- Eq. `(gc.13)` (lines 382–383) prints `ρ u` and `- ϱ^3 + c_2 ϱ` instead of `ϱ u` and
  `- 2 ϱ^3 + 2 c_2 ϱ`, and line 393 prints `\bar{C}_2 = c_2 - α - δ c_1` instead of
  `2 c_2 + α^2 - δ c_1` (`paper_gc13_travelingWave_discrepancy`).
-/

namespace Papers.arxiv_2109_02060

public section

/-! ### Private derivative helpers -/

private lemma hasDerivAt_sq_real {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ (f y) ^ 2) (2 * f x * f') x :=
  (hf.pow 2).congr_deriv (by norm_num [Nat.cast_ofNat])

private lemma hasDerivAt_pow_real {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (n : ℕ) :
    HasDerivAt (fun y ↦ (f y) ^ n) ((n : ℝ) * (f x) ^ (n - 1) * f') x :=
  (hf.pow n).congr_deriv (by ring)

private lemma hasDerivAt_inv_sq_real {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hfx : f x ≠ 0) :
    HasDerivAt (fun y ↦ 1 / (f y) ^ 2) (-2 * f' / (f x) ^ 3) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_sq_real hf) (pow_ne_zero 2 hfx)
  exact h.congr_deriv (by field_simp [hfx]; ring)

/-! ### Subsection 2.1.1: Static reduction (`X_1 = ∂_t`) -/

/-- Residual of the static (`X_1 = ∂_t`) reduced second-order ODE `(gc.09)`:
`ϱ_{xx} + (3/4) δ^2 ϱ^5 - 2 ϱ^3 + C_2 ϱ - c_1^2 / ϱ^3`. -/
noncomputable def staticReducedODEResidual (δ C₂ c₁ r rxx : ℝ) : ℝ :=
  rxx + (3 / 4 : ℝ) * δ ^ 2 * r ^ 5 - 2 * r ^ 3 + C₂ * r - c₁ ^ 2 / r ^ 3

lemma staticReducedODEResidual_def (δ C₂ c₁ r rxx : ℝ) :
    staticReducedODEResidual δ C₂ c₁ r rxx =
      rxx + (3 / 4 : ℝ) * δ ^ 2 * r ^ 5 - 2 * r ^ 3 + C₂ * r - c₁ ^ 2 / r ^ 3 := by rfl

@[simp] lemma staticReducedODEResidual_apply (δ C₂ c₁ r rxx : ℝ) :
    staticReducedODEResidual δ C₂ c₁ r rxx =
      rxx + (3 / 4 : ℝ) * δ ^ 2 * r ^ 5 - 2 * r ^ 3 + C₂ * r - c₁ ^ 2 / r ^ 3 := by rfl

/-- Reduced translation symmetry (`X_2 = ∂_x`) of Eq. `(gc.09)` (lines 312–313 of
`draftCCL.tex`): if `r(x)` solves `(gc.09)` at `x + ε`, then the shifted profile
`y ↦ r(y + ε)` solves `(gc.09)` at `x`. -/
theorem staticReducedODEResidual_translation_invariant {δ C₂ c₁ ε x : ℝ} {r : ℝ → ℝ}
    (hode : staticReducedODEResidual δ C₂ c₁ (r (x + ε)) (deriv (deriv r) (x + ε)) = 0) :
    staticReducedODEResidual δ C₂ c₁ (r (x + ε))
      (deriv (deriv (fun y ↦ r (y + ε))) x) = 0 := by
  have hd1 : deriv (fun y ↦ r (y + ε)) = fun y ↦ deriv r (y + ε) :=
    funext fun y ↦ deriv_comp_add_const r ε y
  have hd2 : deriv (deriv (fun y ↦ r (y + ε))) x = deriv (deriv r) (x + ε) := by
    rw [hd1]; exact deriv_comp_add_const (deriv r) ε x
  rw [hd2]
  exact hode

/-- Exact quadrature first integral `(gc.10)` of the static reduced ODE `(gc.09)`:
`E_stat = (1/2) ϱ_x^2 + (1/8) δ^2 ϱ^6 - (1/2) ϱ^4 + (1/2) C_2 ϱ^2 + c_1^2 / (2 ϱ^2)`. -/
noncomputable def staticQuadratureInvariant (δ C₂ c₁ r rx : ℝ) : ℝ :=
  (1 / 2 : ℝ) * rx ^ 2 + (1 / 8 : ℝ) * δ ^ 2 * r ^ 6 - (1 / 2 : ℝ) * r ^ 4 +
    (1 / 2 : ℝ) * C₂ * r ^ 2 + c₁ ^ 2 / (2 * r ^ 2)

lemma staticQuadratureInvariant_def (δ C₂ c₁ r rx : ℝ) :
    staticQuadratureInvariant δ C₂ c₁ r rx =
      (1 / 2 : ℝ) * rx ^ 2 + (1 / 8 : ℝ) * δ ^ 2 * r ^ 6 - (1 / 2 : ℝ) * r ^ 4 +
        (1 / 2 : ℝ) * C₂ * r ^ 2 + c₁ ^ 2 / (2 * r ^ 2) := by rfl

@[simp] lemma staticQuadratureInvariant_apply (δ C₂ c₁ r rx : ℝ) :
    staticQuadratureInvariant δ C₂ c₁ r rx =
      (1 / 2 : ℝ) * rx ^ 2 + (1 / 8 : ℝ) * δ ^ 2 * r ^ 6 - (1 / 2 : ℝ) * r ^ 4 +
        (1 / 2 : ℝ) * C₂ * r ^ 2 + c₁ ^ 2 / (2 * r ^ 2) := by rfl

/-- **Exact quadrature derivative law**: along any twice-differentiable curve
`r(x) ≠ 0`, `d/dx staticQuadratureInvariant(r(x), r'(x)) = r'(x) * staticReducedODEResidual`. -/
theorem hasDerivAt_staticQuadratureInvariant {δ C₂ c₁ x r' r'' : ℝ} {r : ℝ → ℝ}
    (hr0 : r x ≠ 0) (hr1 : HasDerivAt r r' x) (hr2 : HasDerivAt (deriv r) r'' x) :
    HasDerivAt (fun y ↦ staticQuadratureInvariant δ C₂ c₁ (r y) (deriv r y))
      (r' * staticReducedODEResidual δ C₂ c₁ (r x) r'') x := by
  have h1 : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * (deriv r y) ^ 2) (r' * r'') x := by
    have h := (hasDerivAt_sq_real hr2).const_mul (1 / 2 : ℝ)
    rw [hr1.deriv] at h; exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun y ↦ (1 / 8 : ℝ) * δ ^ 2 * (r y) ^ 6)
      ((3 / 4 : ℝ) * δ ^ 2 * (r x) ^ 5 * r') x :=
    ((hasDerivAt_pow_real hr1 6).const_mul ((1 / 8 : ℝ) * δ ^ 2)).congr_deriv
      (by norm_num [Nat.cast_ofNat]; ring)
  have h3 : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * (r y) ^ 4) (2 * (r x) ^ 3 * r') x :=
    ((hasDerivAt_pow_real hr1 4).const_mul (1 / 2 : ℝ)).congr_deriv
      (by norm_num [Nat.cast_ofNat]; ring)
  have h4 : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * C₂ * (r y) ^ 2) (C₂ * r x * r') x :=
    ((hasDerivAt_sq_real hr1).const_mul ((1 / 2 : ℝ) * C₂)).congr_deriv (by ring)
  have h5 : HasDerivAt (fun y ↦ c₁ ^ 2 / (2 * (r y) ^ 2)) (-c₁ ^ 2 / (r x) ^ 3 * r') x := by
    have h := (hasDerivAt_inv_sq_real hr1 hr0).const_mul (c₁ ^ 2 / 2)
    have heq : (fun y ↦ c₁ ^ 2 / 2 * (1 / (r y) ^ 2)) = fun y ↦ c₁ ^ 2 / (2 * (r y) ^ 2) :=
      funext fun y ↦ by ring
    rw [heq] at h
    exact h.congr_deriv (by field_simp [hr0])
  have htot := (((h1.add h2).sub h3).add h4).add h5
  refine htot.congr_deriv ?_
  rw [staticReducedODEResidual_def]; field_simp [hr0]; ring

/-- Refutation of printed Eq. `(gc.08)` (`u = -(1/2) δ ρ^2 + c_1/ρ`, line 302) and line 309
(`C_2 = c_2 / 2 - δ c_1` vs true `2 c_2 - δ c_1`) in `draftCCL.tex` (`arXiv:2109.02060v1`). -/
theorem paper_gc08_static_reduction_discrepancy :
    (let δ : ℝ := 2; let ρ : ℝ := 2; let c₁ : ℝ := 0
    let u_paper : ℝ := -(1 / 2 : ℝ) * δ * ρ ^ 2 + c₁ / ρ
    ρ * u_paper + (1 / 2 : ℝ) * δ * ρ ^ 2 ≠ c₁) ∧
    (let δ : ℝ := 2; let c₁ : ℝ := 1; let c₂ : ℝ := 1
    staticReducedODEResidual δ (2 * c₂ - δ * c₁) c₁ 1 0 = 0 ∧
    staticReducedODEResidual δ (c₂ / 2 - δ * c₁) c₁ 1 0 ≠ 0) := by
  simp only [staticReducedODEResidual_apply]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Refutation of the printed signs/powers `-(δ / 8) ϱ^6 - (1 / 4) ϱ^4` in Eq. `(gc.10)`
(lines 316–318 of `draftCCL.tex`): at `δ = 2, C_2 = 0, c_1 = 0` and `(r, r', r'') = (1, 1, -1)`,
`staticReducedODEResidual 2 0 0 1 (-1) = 0`, whereas the derivative of
`(1/2) r'^2 - (δ / 8) r^6 - (1 / 4) r^4` is `-7/2 ≠ 0`. -/
theorem paper_gc10_quadrature_discrepancy :
    staticReducedODEResidual 2 0 0 1 (-1) = 0 ∧
      (1 : ℝ) * ((-1 : ℝ) - (3 / 4 : ℝ) * 2 * 1 ^ 5 - 1 ^ 3) ≠ 0 := by
  rw [staticReducedODEResidual_def]; constructor <;> norm_num

/-- **Exact static PDE-to-ODE reduction (`\label{gc.04}`–`\label{gc.09}`)**: if `r : ℝ → ℝ` is
nowhere vanishing on an open set `I ⊆ ℝ` and solves the reduced static ODE `(gc.09)` with
`C_2 = 2 c_2 - δ c_1`, then `ρ(t, x) = r(x)^2` and `u(t, x) = -(1/2) δ r(x)^2 + c_1 / r(x)^2`
satisfy the algebraic first integrals `(gc.06)`–`(gc.08)` and solve the Madelung system on
`ℝ × I`. -/
theorem isMadelungSolution_static_of_ode {δ c₁ c₂ : ℝ} {I : Set ℝ} {r : ℝ → ℝ}
    (hI : IsOpen I) (hr0 : ∀ x ∈ I, r x ≠ 0)
    (hr1 : ∀ x ∈ I, DifferentiableAt ℝ r x)
    (hr2 : ∀ x ∈ I, DifferentiableAt ℝ (deriv r) x)
    (hr3 : ∀ x ∈ I, DifferentiableAt ℝ (deriv (deriv r)) x)
    (hode : ∀ x ∈ I,
      staticReducedODEResidual δ (2 * c₂ - δ * c₁) c₁ (r x) (deriv (deriv r) x) = 0) :
    let ρ : ℝ → ℝ → ℝ := fun _ x ↦ (r x) ^ 2
    let u : ℝ → ℝ → ℝ := fun _ x ↦ -(1 / 2 : ℝ) * δ * (r x) ^ 2 + c₁ / (r x) ^ 2
    (∀ t x, x ∈ I →
      ρ t x * u t x + (1 / 2 : ℝ) * δ * (ρ t x) ^ 2 = c₁ ∧
      (1 / 2 : ℝ) * (u t x) ^ 2 + ρ t x + δ * (ρ t x * u t x) +
        quantumPotential (ρ t x) (deriv (ρ t) x) (deriv (deriv (ρ t)) x) = c₂) ∧
    IsMadelungSolution δ ρ u (Set.univ ×ˢ I) := by
  intro ρ u
  have hdiff_ev : ∀ x ∈ I, ∀ᶠ y in nhds x, DifferentiableAt ℝ r y := fun x hx ↦ by
    filter_upwards [hI.mem_nhds hx] with y hy; exact hr1 y hy
  have hQ_eq : ∀ x ∈ I,
      quantumPotential (ρ 0 x) (deriv (ρ 0) x) (deriv (deriv (ρ 0)) x) =
        -deriv (deriv r) x / (2 * r x) := fun x hx ↦
    (quantumPotential_sq_deriv (hr0 x hx) (hdiff_ev x hx)
      (hr1 x hx).hasDerivAt (hr2 x hx).hasDerivAt).2.2
  have h_int : ∀ t x, x ∈ I →
      ρ t x * u t x + (1 / 2 : ℝ) * δ * (ρ t x) ^ 2 = c₁ ∧
      (1 / 2 : ℝ) * (u t x) ^ 2 + ρ t x + δ * (ρ t x * u t x) +
        quantumPotential (ρ t x) (deriv (ρ t) x) (deriv (deriv (ρ t)) x) = c₂ := by
    intro t x hx
    have hrx_ne : r x ≠ 0 := hr0 x hx
    have hode_x := hode x hx
    rw [staticReducedODEResidual_def] at hode_x
    have hode_mul :
        4 * (r x) ^ 3 * deriv (deriv r) x + 3 * δ ^ 2 * (r x) ^ 8 - 8 * (r x) ^ 6 +
          4 * (2 * c₂ - δ * c₁) * (r x) ^ 4 - 4 * c₁ ^ 2 = 0 := by
      have h : 4 * (r x) ^ 3 * (deriv (deriv r) x + (3 / 4 : ℝ) * δ ^ 2 * (r x) ^ 5 -
          2 * (r x) ^ 3 + (2 * c₂ - δ * c₁) * r x - c₁ ^ 2 / (r x) ^ 3) = 0 := by
        rw [hode_x, mul_zero]
      field_simp [hrx_ne] at h
      linear_combination h
    refine ⟨?_, ?_⟩
    · dsimp only [ρ, u]; field_simp [hrx_ne]; ring
    · change (1 / 2 : ℝ) * (u 0 x) ^ 2 + ρ 0 x + δ * (ρ 0 x * u 0 x) +
        quantumPotential (ρ 0 x) (deriv (ρ 0) x) (deriv (deriv (ρ 0)) x) = c₂
      rw [hQ_eq x hx]; dsimp only [ρ, u]; field_simp [hrx_ne]
      linear_combination -hode_mul
  refine ⟨h_int, ?_⟩
  intro ⟨t, x⟩ ⟨_, hx⟩
  have hrx_ne : r x ≠ 0 := hr0 x hx
  have hqd := quantumPotential_sq_deriv hrx_ne (hdiff_ev x hx)
    (hr1 x hx).hasDerivAt (hr2 x hx).hasDerivAt
  have hρ_x : HasDerivAt (fun y ↦ ρ t y) (2 * r x * deriv r x) x := hqd.1
  have hρ_xx : HasDerivAt (fun y ↦ deriv (ρ t) y)
      (2 * (deriv r x) ^ 2 + 2 * r x * deriv (deriv r) x) x := hqd.2.1
  have hu_x : HasDerivAt (fun y ↦ u t y)
      ((-δ * r x - 2 * c₁ / (r x) ^ 3) * deriv r x) x := by
    have ha := (hasDerivAt_sq_real (hr1 x hx).hasDerivAt).const_mul (-(1 / 2 : ℝ) * δ)
    have hb := (hasDerivAt_inv_sq_real (hr1 x hx).hasDerivAt hrx_ne).const_mul c₁
    have hsum := ha.add hb
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      simp only [Pi.add_apply]; dsimp only [u]; ring)).congr_deriv
      (by field_simp [hrx_ne]; ring)
  have hQ_ev :
      (fun y ↦ quantumPotential (ρ t y) (deriv (ρ t) y) (deriv (deriv (ρ t)) y)) =ᶠ[nhds x]
      (fun y ↦ -deriv (deriv r) y / (2 * r y)) := by
    filter_upwards [hI.mem_nhds hx] with y hy; exact hQ_eq y hy
  have hQ_x : HasDerivAt
      (fun y ↦ quantumPotential (ρ t y) (deriv (ρ t) y) (deriv (deriv (ρ t)) y))
      ((-deriv (deriv (deriv r)) x * (2 * r x) - (-deriv (deriv r) x) * (2 * deriv r x)) /
        (2 * r x) ^ 2) x := by
    have h := (hr3 x hx).hasDerivAt.neg.div ((hr1 x hx).hasDerivAt.const_mul 2)
      (mul_ne_zero two_ne_zero hrx_ne)
    exact h.congr_of_eventuallyEq hQ_ev
  have hcont_ev :
      (fun y ↦ ρ t y * u t y + (1 / 2 : ℝ) * δ * (ρ t y) ^ 2) =ᶠ[nhds x] fun _ ↦ c₁ := by
    filter_upwards [hI.mem_nhds hx] with y hy; exact (h_int t y hy).1
  have hcont_zero :
      (2 * r x * deriv r x) * u t x + ρ t x * ((-δ * r x - 2 * c₁ / (r x) ^ 3) * deriv r x) +
        δ * ρ t x * (2 * r x * deriv r x) = 0 :=
    (hasDerivAt_flux1 hρ_x hu_x).unique ((hasDerivAt_const x c₁).congr_of_eventuallyEq hcont_ev)
  have hmom_ev :
      (fun y ↦ (1 / 2 : ℝ) * (u t y) ^ 2 + ρ t y + δ * (ρ t y * u t y) +
        quantumPotential (ρ t y) (deriv (ρ t) y) (deriv (deriv (ρ t)) y)) =ᶠ[nhds x]
      fun _ ↦ c₂ := by
    filter_upwards [hI.mem_nhds hx] with y hy; exact (h_int t y hy).2
  have hmom_deriv :=
    ((((hasDerivAt_sq_real hu_x).const_mul (1 / 2 : ℝ)).add hρ_x).add
      ((hρ_x.mul hu_x).const_mul δ)).add hQ_x
  have hmom_zero := hmom_deriv.unique ((hasDerivAt_const x c₂).congr_of_eventuallyEq hmom_ev)
  refine ⟨sq_pos_of_ne_zero hrx_ne, _, _, _, _, _, _,
    hasDerivAt_const t (ρ t x), hρ_x, hρ_xx, hasDerivAt_const t (u t x), hu_x, hQ_x, ?_, ?_⟩
  · simpa only [zero_add] using hcont_zero
  · dsimp only [ρ] at hmom_zero ⊢
    linear_combination hmom_zero

/-- Non-vacuity witness for `isMadelungSolution_static_of_ode`: at `δ = 2, c_1 = 1, c_2 = 1`,
the constant positive profile `r(x) = 1` solves `(gc.09)` on `Set.univ` (`C_2 = 0`), yielding a
globally defined Madelung solution `(ρ, u) = (1, 0)` on `ℝ × ℝ`. -/
theorem isMadelungSolution_static_nonempty :
    let r : ℝ → ℝ := fun _ ↦ 1
    (∀ x : ℝ, staticReducedODEResidual 2 (2 * 1 - 2 * 1) 1 (r x) (deriv (deriv r) x) = 0) ∧
    IsMadelungSolution 2 (fun _ x ↦ (r x) ^ 2)
      (fun _ x ↦ -(1 / 2 : ℝ) * 2 * (r x) ^ 2 + 1 / (r x) ^ 2) (Set.univ ×ˢ Set.univ) := by
  intro r
  have hr1 : ∀ x ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ r x := fun _ _ ↦ differentiableAt_const 1
  have hd1 : deriv r = fun _ ↦ (0 : ℝ) := funext fun y ↦ deriv_const y 1
  have hr2 : ∀ x ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ (deriv r) x := fun _ _ ↦ by
    rw [hd1]; exact differentiableAt_const 0
  have hd2 : deriv (deriv r) = fun _ ↦ (0 : ℝ) := by
    rw [hd1]; exact funext fun y ↦ deriv_const y 0
  have hr3 : ∀ x ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ (deriv (deriv r)) x := fun _ _ ↦ by
    rw [hd2]; exact differentiableAt_const 0
  have hode : ∀ x ∈ (Set.univ : Set ℝ),
      staticReducedODEResidual 2 (2 * 1 - 2 * 1) 1 (r x) (deriv (deriv r) x) = 0 := by
    intro x _; rw [hd2]; simp only [r, staticReducedODEResidual_apply]; norm_num
  refine ⟨fun x ↦ hode x (Set.mem_univ x),
    (isMadelungSolution_static_of_ode isOpen_univ (fun _ _ ↦ one_ne_zero) hr1 hr2 hr3 hode).2⟩

/-! ### Subsection 2.1.2: Spatially homogeneous reduction (`X_2 = ∂_x`) -/

/-- **Spatially homogeneous reduction (`X_2 = ∂_x`)**: a spatially independent profile
`ρ(t, x) = ρ₀(t) > 0`, `u(t, x) = u₀(t)` solves the Madelung gCLL system on `ℝ × ℝ` if and only if
both `ρ₀'(t) = 0` and `u₀'(t) = 0` for all `t : ℝ`. -/
theorem isMadelungSolution_spatiallyHomogeneous_iff (δ : ℝ) {ρ₀ u₀ : ℝ → ℝ}
    (hρpos : ∀ t, 0 < ρ₀ t) (hρdiff : ∀ t, DifferentiableAt ℝ ρ₀ t)
    (hudiff : ∀ t, DifferentiableAt ℝ u₀ t) :
    IsMadelungSolution δ (fun t _ ↦ ρ₀ t) (fun t _ ↦ u₀ t) Set.univ ↔
      ∀ t, deriv ρ₀ t = 0 ∧ deriv u₀ t = 0 := by
  have hQ0 : ∀ t (x : ℝ),
      HasDerivAt (fun y : ℝ ↦ quantumPotential (ρ₀ t) (deriv (fun _ : ℝ ↦ ρ₀ t) y)
        (deriv (deriv (fun _ : ℝ ↦ ρ₀ t)) y)) 0 x := by
    intro t x
    have h1 : deriv (fun _ : ℝ ↦ ρ₀ t) = fun _ : ℝ ↦ (0 : ℝ) := funext fun y ↦ deriv_const y _
    have h2 : deriv (deriv (fun _ : ℝ ↦ ρ₀ t)) = fun _ : ℝ ↦ (0 : ℝ) := by
      rw [h1]; exact funext fun y ↦ deriv_const y _
    rw [show (fun y : ℝ ↦ quantumPotential (ρ₀ t) (deriv (fun _ : ℝ ↦ ρ₀ t) y)
        (deriv (deriv (fun _ : ℝ ↦ ρ₀ t)) y)) = fun _ : ℝ ↦ quantumPotential (ρ₀ t) 0 0 from
      funext fun y ↦ by rw [congrFun h1 y, congrFun h2 y]]
    exact hasDerivAt_const x _
  have hd0 : ∀ (c : ℝ) (x : ℝ), HasDerivAt (fun y : ℝ ↦ deriv (fun _ : ℝ ↦ c) y) 0 x := by
    intro c x
    rw [show (fun y : ℝ ↦ deriv (fun _ : ℝ ↦ c) y) = fun _ : ℝ ↦ (0 : ℝ) from
      funext fun y ↦ deriv_const y c]
    exact hasDerivAt_const x 0
  constructor
  · intro hsol t
    obtain ⟨_, ρt, ρx, _, ut, ux, Qx, hρt, hρx, _, hut, hux, hQx, hcont, hmom⟩ :=
      hsol (t, 0) (Set.mem_univ _)
    have hρt' : ρt = deriv ρ₀ t := hρt.unique (hρdiff t).hasDerivAt
    have hρx' : ρx = 0 := hρx.unique (hasDerivAt_const 0 _)
    have hut' : ut = deriv u₀ t := hut.unique (hudiff t).hasDerivAt
    have hux' : ux = 0 := hux.unique (hasDerivAt_const 0 _)
    have hQx' : Qx = 0 := hQx.unique (hQ0 t 0)
    rw [hρt', hρx', hux'] at hcont
    rw [hρx', hut', hux', hQx'] at hmom
    exact ⟨by linarith, by linarith⟩
  · intro hconst ⟨t, x⟩ _
    obtain ⟨hρ0, hu0⟩ := hconst t
    exact ⟨hρpos t, 0, 0, 0, 0, 0, 0,
      hρ0 ▸ (hρdiff t).hasDerivAt, hasDerivAt_const x _, hd0 (ρ₀ t) x,
      hu0 ▸ (hudiff t).hasDerivAt, hasDerivAt_const x _, hQ0 t x, by ring, by ring⟩

/-! ### Subsection 2.1.3: Traveling-wave reduction (`X_1 + α X_2`) -/

/-- Residual of the traveling-wave (`X_1 + α X_2`) reduced second-order ODE `(gc.14)`:
`ϱ_{zz} + (3/4) δ^2 ϱ^5 - 2 (1 + α δ) ϱ^3 + Cbar_2 ϱ - c_1^2 / ϱ^3`. -/
noncomputable def travelingWaveReducedODEResidual (δ α Cbar₂ c₁ r rzz : ℝ) : ℝ :=
  rzz + (3 / 4 : ℝ) * δ ^ 2 * r ^ 5 - 2 * (1 + α * δ) * r ^ 3 + Cbar₂ * r - c₁ ^ 2 / r ^ 3

lemma travelingWaveReducedODEResidual_def (δ α Cbar₂ c₁ r rzz : ℝ) :
    travelingWaveReducedODEResidual δ α Cbar₂ c₁ r rzz =
      rzz + (3 / 4 : ℝ) * δ ^ 2 * r ^ 5 - 2 * (1 + α * δ) * r ^ 3 + Cbar₂ * r -
        c₁ ^ 2 / r ^ 3 := by rfl

@[simp] lemma travelingWaveReducedODEResidual_apply (δ α Cbar₂ c₁ r rzz : ℝ) :
    travelingWaveReducedODEResidual δ α Cbar₂ c₁ r rzz =
      rzz + (3 / 4 : ℝ) * δ ^ 2 * r ^ 5 - 2 * (1 + α * δ) * r ^ 3 + Cbar₂ * r -
        c₁ ^ 2 / r ^ 3 := by rfl

/-- At `α = 0`, `travelingWaveReducedODEResidual` specializes to `staticReducedODEResidual`. -/
lemma travelingWaveReducedODEResidual_zero (δ C₂ c₁ r rzz : ℝ) :
    travelingWaveReducedODEResidual δ 0 C₂ c₁ r rzz = staticReducedODEResidual δ C₂ c₁ r rzz := by
  rw [travelingWaveReducedODEResidual_def, staticReducedODEResidual_def]; ring

/-- Exact quadrature first integral of the traveling-wave reduced ODE `(gc.14)`. -/
noncomputable def travelingWaveQuadratureInvariant (δ α Cbar₂ c₁ r rz : ℝ) : ℝ :=
  (1 / 2 : ℝ) * rz ^ 2 + (1 / 8 : ℝ) * δ ^ 2 * r ^ 6 - (1 / 2 : ℝ) * (1 + α * δ) * r ^ 4 +
    (1 / 2 : ℝ) * Cbar₂ * r ^ 2 + c₁ ^ 2 / (2 * r ^ 2)

lemma travelingWaveQuadratureInvariant_def (δ α Cbar₂ c₁ r rz : ℝ) :
    travelingWaveQuadratureInvariant δ α Cbar₂ c₁ r rz =
      (1 / 2 : ℝ) * rz ^ 2 + (1 / 8 : ℝ) * δ ^ 2 * r ^ 6 - (1 / 2 : ℝ) * (1 + α * δ) * r ^ 4 +
        (1 / 2 : ℝ) * Cbar₂ * r ^ 2 + c₁ ^ 2 / (2 * r ^ 2) := by rfl

@[simp] lemma travelingWaveQuadratureInvariant_apply (δ α Cbar₂ c₁ r rz : ℝ) :
    travelingWaveQuadratureInvariant δ α Cbar₂ c₁ r rz =
      (1 / 2 : ℝ) * rz ^ 2 + (1 / 8 : ℝ) * δ ^ 2 * r ^ 6 - (1 / 2 : ℝ) * (1 + α * δ) * r ^ 4 +
        (1 / 2 : ℝ) * Cbar₂ * r ^ 2 + c₁ ^ 2 / (2 * r ^ 2) := by rfl

/-- Exact quadrature derivative law for `travelingWaveQuadratureInvariant` along `(gc.14)`. -/
theorem hasDerivAt_travelingWaveQuadratureInvariant {δ α Cbar₂ c₁ z r' r'' : ℝ} {r : ℝ → ℝ}
    (hr0 : r z ≠ 0) (hr1 : HasDerivAt r r' z) (hr2 : HasDerivAt (deriv r) r'' z) :
    HasDerivAt (fun w ↦ travelingWaveQuadratureInvariant δ α Cbar₂ c₁ (r w) (deriv r w))
      (r' * travelingWaveReducedODEResidual δ α Cbar₂ c₁ (r z) r'') z := by
  have h1 : HasDerivAt (fun w ↦ (1 / 2 : ℝ) * (deriv r w) ^ 2) (r' * r'') z := by
    have h := (hasDerivAt_sq_real hr2).const_mul (1 / 2 : ℝ)
    rw [hr1.deriv] at h; exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun w ↦ (1 / 8 : ℝ) * δ ^ 2 * (r w) ^ 6)
      ((3 / 4 : ℝ) * δ ^ 2 * (r z) ^ 5 * r') z :=
    ((hasDerivAt_pow_real hr1 6).const_mul ((1 / 8 : ℝ) * δ ^ 2)).congr_deriv
      (by norm_num [Nat.cast_ofNat]; ring)
  have h3 : HasDerivAt (fun w ↦ (1 / 2 : ℝ) * (1 + α * δ) * (r w) ^ 4)
      (2 * (1 + α * δ) * (r z) ^ 3 * r') z :=
    ((hasDerivAt_pow_real hr1 4).const_mul ((1 / 2 : ℝ) * (1 + α * δ))).congr_deriv
      (by norm_num [Nat.cast_ofNat]; ring)
  have h4 : HasDerivAt (fun w ↦ (1 / 2 : ℝ) * Cbar₂ * (r w) ^ 2) (Cbar₂ * r z * r') z :=
    ((hasDerivAt_sq_real hr1).const_mul ((1 / 2 : ℝ) * Cbar₂)).congr_deriv (by ring)
  have h5 : HasDerivAt (fun w ↦ c₁ ^ 2 / (2 * (r w) ^ 2)) (-c₁ ^ 2 / (r z) ^ 3 * r') z := by
    have h := (hasDerivAt_inv_sq_real hr1 hr0).const_mul (c₁ ^ 2 / 2)
    have heq : (fun w ↦ c₁ ^ 2 / 2 * (1 / (r w) ^ 2)) = fun w ↦ c₁ ^ 2 / (2 * (r w) ^ 2) :=
      funext fun w ↦ by ring
    rw [heq] at h
    exact h.congr_deriv (by field_simp [hr0])
  have htot := (((h1.add h2).sub h3).add h4).add h5
  refine htot.congr_deriv ?_
  rw [travelingWaveReducedODEResidual_def]; field_simp [hr0]; ring

/-- Refutation of printed Eq. `(gc.13)` (lines 382–383: `ϱ_{zz} + 2(α - δ ϱ^2) ρ u - u^2 ϱ -
ϱ^3 + c_2 ϱ = 0`) and `\bar{C}_2 = c_2 - α - δ c_1` (line 393 vs true `2 c_2 + α^2 - δ c_1`)
in `draftCCL.tex` (`arXiv:2109.02060v1`). -/
theorem paper_gc13_travelingWave_discrepancy :
    let δ : ℝ := 2; let α : ℝ := 1; let c₁ : ℝ := 1; let c₂ : ℝ := 5 / 2
    let r : ℝ := 1; let r'' : ℝ := 0; let ρ : ℝ := r ^ 2
    let u : ℝ := α - (1 / 2 : ℝ) * δ * r ^ 2 + c₁ / r ^ 2
    ((u - α) * ρ + (1 / 2 : ℝ) * δ * ρ ^ 2 = c₁ ∧
      -α * u + (1 / 2 : ℝ) * u ^ 2 + ρ + δ * (ρ * u) = c₂ ∧
      travelingWaveReducedODEResidual δ α (2 * c₂ + α ^ 2 - δ * c₁) c₁ r r'' = 0) ∧
    (r'' + 2 * (α - δ * r ^ 2) * ρ * u - u ^ 2 * r - r ^ 3 + c₂ * r ≠ 0 ∧
      travelingWaveReducedODEResidual δ α (c₂ - α - δ * c₁) c₁ r r'' ≠ 0) := by
  simp only [travelingWaveReducedODEResidual_apply]
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- **Exact traveling-wave PDE-to-ODE reduction (`\label{gc.12}`–`\label{gc.14}`)**: if
`r : ℝ → ℝ` is nowhere vanishing on an open set `J ⊆ ℝ` and solves `(gc.14)` with
`Cbar_2 = 2 c_2 + α^2 - δ c_1`, then `ρ(t, x) = r(x - α t)^2` and
`u(t, x) = α - (1/2) δ r(x - α t)^2 + c_1 / r(x - α t)^2` satisfy the first integrals
`(gc.12)`–`(gc.13)` and solve the Madelung system on `{(t, x) | x - α t ∈ J}`. -/
theorem isMadelungSolution_travelingWave_of_ode {δ α c₁ c₂ : ℝ} {J : Set ℝ} {r : ℝ → ℝ}
    (hJ : IsOpen J) (hr0 : ∀ z ∈ J, r z ≠ 0)
    (hr1 : ∀ z ∈ J, DifferentiableAt ℝ r z)
    (hr2 : ∀ z ∈ J, DifferentiableAt ℝ (deriv r) z)
    (hr3 : ∀ z ∈ J, DifferentiableAt ℝ (deriv (deriv r)) z)
    (hode : ∀ z ∈ J,
      travelingWaveReducedODEResidual δ α (2 * c₂ + α ^ 2 - δ * c₁) c₁ (r z)
        (deriv (deriv r) z) = 0) :
    let ρ : ℝ → ℝ → ℝ := fun t x ↦ (r (x - α * t)) ^ 2
    let u : ℝ → ℝ → ℝ := fun t x ↦
      α - (1 / 2 : ℝ) * δ * (r (x - α * t)) ^ 2 + c₁ / (r (x - α * t)) ^ 2
    (∀ t x, x - α * t ∈ J →
      (u t x - α) * ρ t x + (1 / 2 : ℝ) * δ * (ρ t x) ^ 2 = c₁ ∧
      -α * u t x + (1 / 2 : ℝ) * (u t x) ^ 2 + ρ t x + δ * (ρ t x * u t x) +
        quantumPotential (ρ t x) (deriv (ρ t) x) (deriv (deriv (ρ t)) x) = c₂) ∧
    IsMadelungSolution δ ρ u {p | p.2 - α * p.1 ∈ J} := by
  intro ρ u
  have hshift_deriv : ∀ t y, deriv (ρ t) y = deriv (fun z ↦ (r z) ^ 2) (y - α * t) := fun t y ↦ by
    simpa [ρ, sub_eq_add_neg] using deriv_comp_add_const (fun z ↦ (r z) ^ 2) (-α * t) y
  have hshift_deriv2 : ∀ t y,
      deriv (deriv (ρ t)) y = deriv (deriv (fun z ↦ (r z) ^ 2)) (y - α * t) := fun t y ↦ by
    rw [show deriv (ρ t) = fun w ↦ deriv (fun z ↦ (r z) ^ 2) (w - α * t) from
      funext (hshift_deriv t)]
    simpa [sub_eq_add_neg] using deriv_comp_add_const (deriv (fun z ↦ (r z) ^ 2)) (-α * t) y
  have hdiff_ev : ∀ z ∈ J, ∀ᶠ w in nhds z, DifferentiableAt ℝ r w := fun z hz ↦ by
    filter_upwards [hJ.mem_nhds hz] with w hw; exact hr1 w hw
  have hQ_eq : ∀ t y, y - α * t ∈ J →
      quantumPotential (ρ t y) (deriv (ρ t) y) (deriv (deriv (ρ t)) y) =
        -deriv (deriv r) (y - α * t) / (2 * r (y - α * t)) := by
    intro t y hy
    rw [hshift_deriv t y, hshift_deriv2 t y]
    exact (quantumPotential_sq_deriv (hr0 _ hy) (hdiff_ev _ hy)
      (hr1 _ hy).hasDerivAt (hr2 _ hy).hasDerivAt).2.2
  have h_int : ∀ t x, x - α * t ∈ J →
      (u t x - α) * ρ t x + (1 / 2 : ℝ) * δ * (ρ t x) ^ 2 = c₁ ∧
      -α * u t x + (1 / 2 : ℝ) * (u t x) ^ 2 + ρ t x + δ * (ρ t x * u t x) +
        quantumPotential (ρ t x) (deriv (ρ t) x) (deriv (deriv (ρ t)) x) = c₂ := by
    intro t x hx
    have hrz_ne : r (x - α * t) ≠ 0 := hr0 (x - α * t) hx
    have hode_z := hode (x - α * t) hx
    rw [travelingWaveReducedODEResidual_def] at hode_z
    have hode_mul :
        4 * r (x - α * t) ^ 3 * deriv (deriv r) (x - α * t) +
          3 * δ ^ 2 * r (x - α * t) ^ 8 - 8 * (1 + α * δ) * r (x - α * t) ^ 6 +
          4 * (2 * c₂ + α ^ 2 - δ * c₁) * r (x - α * t) ^ 4 - 4 * c₁ ^ 2 = 0 := by
      have h : 4 * r (x - α * t) ^ 3 * (deriv (deriv r) (x - α * t) +
          (3 / 4 : ℝ) * δ ^ 2 * r (x - α * t) ^ 5 - 2 * (1 + α * δ) * r (x - α * t) ^ 3 +
          (2 * c₂ + α ^ 2 - δ * c₁) * r (x - α * t) - c₁ ^ 2 / r (x - α * t) ^ 3) = 0 := by
        rw [hode_z, mul_zero]
      field_simp [hrz_ne] at h
      linear_combination h
    refine ⟨?_, ?_⟩
    · dsimp only [ρ, u]; field_simp [hrz_ne]; ring
    · rw [hQ_eq t x hx]; dsimp only [ρ, u]; field_simp [hrz_ne]; linear_combination -hode_mul
  refine ⟨h_int, ?_⟩
  intro ⟨t, x⟩ hx
  set z := x - α * t
  have hrz_ne : r z ≠ 0 := hr0 z hx
  have hqd := quantumPotential_sq_deriv hrz_ne (hdiff_ev z hx)
    (hr1 z hx).hasDerivAt (hr2 z hx).hasDerivAt
  have hz_t : HasDerivAt (fun s ↦ x - α * s) (-α) t := by
    simpa using ((hasDerivAt_id t).const_mul α).const_sub x
  have hz_x : HasDerivAt (fun y ↦ y - α * t) 1 x := (hasDerivAt_id x).sub_const (α * t)
  have hρ_t : HasDerivAt (fun s ↦ ρ s x) (-α * deriv (ρ t) x) t := by
    have h := hqd.1.comp t hz_t
    change HasDerivAt (fun s ↦ ρ s x) ((2 * r z * deriv r z) * (-α)) t at h
    rw [hshift_deriv t x, hqd.1.deriv]; exact h.congr_deriv (by ring)
  have hρ_x : HasDerivAt (fun y ↦ ρ t y) (deriv (ρ t) x) x := by
    have h := hqd.1.comp x hz_x
    change HasDerivAt (fun y ↦ ρ t y) ((2 * r z * deriv r z) * 1) x at h
    rw [hshift_deriv t x, hqd.1.deriv]; exact h.congr_deriv (by ring)
  have hρ_xx : HasDerivAt (fun y ↦ deriv (ρ t) y) (deriv (deriv (ρ t)) x) x := by
    have h := hqd.2.1.comp x hz_x
    rw [hshift_deriv2 t x, hqd.2.1.deriv]
    have heq : (fun y ↦ deriv (ρ t) y) = (deriv fun y ↦ r y ^ 2) ∘ fun y ↦ y - α * t :=
      funext fun y ↦ hshift_deriv t y
    rw [heq]; exact h.congr_deriv (by ring)
  have hu_z : HasDerivAt (fun w ↦ α - (1 / 2 : ℝ) * δ * (r w) ^ 2 + c₁ / (r w) ^ 2)
      ((-δ * r z - 2 * c₁ / (r z) ^ 3) * deriv r z) z := by
    have ha := (hasDerivAt_sq_real (hr1 z hx).hasDerivAt).const_mul (-(1 / 2 : ℝ) * δ)
    have hb := (hasDerivAt_inv_sq_real (hr1 z hx).hasDerivAt hrz_ne).const_mul c₁
    have hsum := ((hasDerivAt_const z α).add ha).add hb
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
      simp only [Pi.add_apply]; ring)).congr_deriv (by field_simp [hrz_ne]; ring)
  set uz : ℝ := (-δ * r z - 2 * c₁ / (r z) ^ 3) * deriv r z
  have hu_t : HasDerivAt (fun s ↦ u s x) (-α * uz) t := by
    have h := hu_z.comp t hz_t
    change HasDerivAt (fun s ↦ u s x) (uz * (-α)) t at h
    exact h.congr_deriv (by ring)
  have hu_x : HasDerivAt (fun y ↦ u t y) uz x := by
    have h := hu_z.comp x hz_x
    change HasDerivAt (fun y ↦ u t y) (uz * 1) x at h
    exact h.congr_deriv (by ring)
  have hJ_ev : ∀ᶠ y in nhds x, y - α * t ∈ J :=
    (continuous_sub_right (α * t)).continuousAt.preimage_mem_nhds (hJ.mem_nhds hx)
  have hQ_ev :
      (fun y ↦ quantumPotential (ρ t y) (deriv (ρ t) y) (deriv (deriv (ρ t)) y)) =ᶠ[nhds x]
      (fun y ↦ -deriv (deriv r) (y - α * t) / (2 * r (y - α * t))) := by
    filter_upwards [hJ_ev] with y hy; exact hQ_eq t y hy
  have hQ_z : HasDerivAt (fun w ↦ -deriv (deriv r) w / (2 * r w))
      ((-deriv (deriv (deriv r)) z * (2 * r z) - (-deriv (deriv r) z) * (2 * deriv r z)) /
        (2 * r z) ^ 2) z :=
    (hr3 z hx).hasDerivAt.neg.div ((hr1 z hx).hasDerivAt.const_mul 2)
      (mul_ne_zero two_ne_zero hrz_ne)
  have hQ_x : HasDerivAt
      (fun y ↦ quantumPotential (ρ t y) (deriv (ρ t) y) (deriv (deriv (ρ t)) y))
      ((-deriv (deriv (deriv r)) z * (2 * r z) - (-deriv (deriv r) z) * (2 * deriv r z)) /
        (2 * r z) ^ 2) x := by
    have h := (hQ_z.comp x hz_x).congr_deriv (mul_one _)
    change HasDerivAt (fun y ↦ -deriv (deriv r) (y - α * t) / (2 * r (y - α * t))) _ x at h
    exact h.congr_of_eventuallyEq hQ_ev
  have hcont_ev :
      (fun y ↦ (u t y - α) * ρ t y + (1 / 2 : ℝ) * δ * (ρ t y) ^ 2) =ᶠ[nhds x] fun _ ↦ c₁ := by
    filter_upwards [hJ_ev] with y hy; exact (h_int t y hy).1
  have hcont_deriv :=
    ((hu_x.sub_const α).mul hρ_x).add ((hasDerivAt_sq_real hρ_x).const_mul ((1 / 2 : ℝ) * δ))
  have hcont_zero := hcont_deriv.unique ((hasDerivAt_const x c₁).congr_of_eventuallyEq hcont_ev)
  have hmom_ev :
      (fun y ↦ -α * u t y + (1 / 2 : ℝ) * (u t y) ^ 2 + ρ t y + δ * (ρ t y * u t y) +
        quantumPotential (ρ t y) (deriv (ρ t) y) (deriv (deriv (ρ t)) y)) =ᶠ[nhds x]
      fun _ ↦ c₂ := by
    filter_upwards [hJ_ev] with y hy; exact (h_int t y hy).2
  have hmom_deriv :=
    ((((hu_x.const_mul (-α)).add ((hasDerivAt_sq_real hu_x).const_mul (1 / 2 : ℝ))).add
      hρ_x).add ((hρ_x.mul hu_x).const_mul δ)).add hQ_x
  have hmom_zero := hmom_deriv.unique ((hasDerivAt_const x c₂).congr_of_eventuallyEq hmom_ev)
  refine ⟨sq_pos_of_ne_zero hrz_ne, -α * deriv (ρ t) x, deriv (ρ t) x, deriv (deriv (ρ t)) x,
    -α * uz, uz,
    (-deriv (deriv (deriv r)) z * (2 * r z) - (-deriv (deriv r) z) * (2 * deriv r z)) /
      (2 * r z) ^ 2,
    hρ_t, hρ_x, hρ_xx, hu_t, hu_x, hQ_x, ?_, ?_⟩
  · linear_combination hcont_zero
  · linear_combination hmom_zero

/-- Non-vacuity witness for `isMadelungSolution_travelingWave_of_ode`: at `δ = 2, α = 1, c_1 = 1,
c_2 = 5 / 2`, the constant nonzero profile `r(z) = 1` solves `(gc.14)` on `Set.univ`, producing
a genuine traveling-wave Madelung solution on `ℝ × ℝ`. -/
theorem isMadelungSolution_travelingWave_nonempty :
    let r : ℝ → ℝ := fun _ ↦ 1
    (∀ z : ℝ,
      travelingWaveReducedODEResidual 2 1 (2 * (5 / 2 : ℝ) + 1 ^ 2 - 2 * 1) 1 (r z)
        (deriv (deriv r) z) = 0) ∧
    IsMadelungSolution 2 (fun t x ↦ (r (x - 1 * t)) ^ 2)
      (fun t x ↦ 1 - (1 / 2 : ℝ) * 2 * (r (x - 1 * t)) ^ 2 + 1 / (r (x - 1 * t)) ^ 2)
      {p | p.2 - 1 * p.1 ∈ (Set.univ : Set ℝ)} := by
  intro r
  have hr1 : ∀ z ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ r z := fun _ _ ↦ differentiableAt_const 1
  have hd1 : deriv r = fun _ ↦ (0 : ℝ) := funext fun y ↦ deriv_const y 1
  have hr2 : ∀ z ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ (deriv r) z := fun _ _ ↦ by
    rw [hd1]; exact differentiableAt_const 0
  have hd2 : deriv (deriv r) = fun _ ↦ (0 : ℝ) := by
    rw [hd1]; exact funext fun y ↦ deriv_const y 0
  have hr3 : ∀ z ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ (deriv (deriv r)) z := fun _ _ ↦ by
    rw [hd2]; exact differentiableAt_const 0
  have hode : ∀ z ∈ (Set.univ : Set ℝ),
      travelingWaveReducedODEResidual 2 1 (2 * (5 / 2 : ℝ) + 1 ^ 2 - 2 * 1) 1 (r z)
        (deriv (deriv r) z) = 0 := by
    intro z _; rw [hd2]; simp only [r, travelingWaveReducedODEResidual_apply]; norm_num
  refine ⟨fun z ↦ hode z (Set.mem_univ z),
    (isMadelungSolution_travelingWave_of_ode isOpen_univ (fun _ _ ↦ one_ne_zero)
      hr1 hr2 hr3 hode).2⟩

end

end Papers.arxiv_2109_02060
