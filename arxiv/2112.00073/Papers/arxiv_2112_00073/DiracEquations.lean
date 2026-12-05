module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael K.-H. Kiessling, Eric Ling, A.
   Shadi Tahvildar-Zadeh, "On the discrete Dirac spectrum of a point electron in the
   zero-gravity Kerr–Newman spacetime", arXiv:2112.00073, https://arxiv.org/abs/2112.00073, DOI:
   https://doi.org/10.1063/5.0084471. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Zero-Gravity Kerr–Newman Dirac Equations, Separation, and Prüfer Transformation

This module formalizes Section 2.1–2.4 of Kiessling, Ling, and Tahvildar-Zadeh (2022),
`arXiv:2112.00073`:

1. **Physical constants and half-integer azimuthal mode numbers**: `aMax = 1 - 1 / √2`,
   `gammaMin = -1 / 2`, `IsHalfInt`, and the Kerr–Newman oblate radial factor
   `varpi a r = √(r ^ 2 + a ^ 2)`.
2. **zGKN metric, electromagnetic four-potential, and Chandrasekhar separation**: the separated
   bispinor residual `diracSeparatedResidual`, radial and angular differential operators
   `TRadResidual`, `HRadResidual`, `TAngResidual`, and the exact equivalence between the
   4-component Dirac equation and the coupled `(T_rad, T_ang)` system.
3. **Prüfer transformation**: exact equivalence between `(H_rad - E)(u, v) = 0` /
   `(T_ang - λ)(S₁, S₂) = 0` and the first-order Prüfer system `(2.23)–(2.26)` (`pruferOmRHS`,
   `pruferRRHS`, `pruferThetaRHS`, `pruferSRHS`), plus the cylinder vector field formulas
   `thetaFieldRHS` and `omegaFieldRHS`.

## Main declarations

* `aMax`, `gammaMin`, `IsHalfInt`, `varpi`.
* `fourPotentialAKN`, `chandrasekharPsi`, `diracSeparatedResidual`, `TRadResidual`,
  `HRadResidual`, `TAngResidual`, `solves_diracSeparatedEq_of_rad_ang`,
  `TRadResidual_iff_HRadResidual`.
* `pruferOmRHS`, `pruferRRHS`, `pruferThetaRHS`, `pruferSRHS`, `thetaFieldRHS`, `omegaFieldRHS`,
  `rad_ode_iff_prufer`, `ang_ode_iff_prufer`.

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`), Section 2.1–2.4:
  eqs. `(2.1)–(2.26)`, `\label{eq:Om}`–`\label{eq:S}`.
-/

@[expose] public section

open Real

namespace Papers.arxiv_2112_00073

noncomputable section

/-! ### 1. Standing Constants, Half-Integers, and Oblate Spheroidal Radius `ϖ` -/

/-- Upper bound `a_max = 1 - 1 / √2` on the Kerr–Newman ring radius `a`. -/
def aMax : ℝ := 1 - 1 / Real.sqrt 2

/-- Lower bound `γ_min = -1 / 2` on the dimensionless Coulomb coupling `γ = q' q`. -/
def gammaMin : ℝ := -(1 / 2 : ℝ)

lemma aMax_def : aMax = 1 - 1 / Real.sqrt 2 := rfl

lemma gammaMin_def : gammaMin = -(1 / 2 : ℝ) := rfl

lemma aMax_pos : 0 < aMax := by
  rw [aMax_def, sub_pos, div_lt_one (by positivity)]
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma aMax_lt_half : aMax < 1 / 2 := by
  rw [aMax_def]
  have hsq : (1 : ℝ) / 2 < 1 / Real.sqrt 2 := by
    rw [one_div, one_div, inv_lt_inv₀ (by positivity) (by positivity)]
    exact Real.sqrt_lt' (by positivity) |>.mpr (by norm_num)
  linarith

/-- Predicate expressing that `κ` is a half-integer, `κ ∈ ℤ + 1/2`. -/
def IsHalfInt (κ : ℝ) : Prop :=
  ∃ k : ℤ, κ = (k : ℝ) + 1 / 2

lemma isHalfInt_iff {κ : ℝ} : IsHalfInt κ ↔ ∃ k : ℤ, κ = (k : ℝ) + 1 / 2 := Iff.rfl

lemma IsHalfInt.abs_ge_half {κ : ℝ} (hκ : IsHalfInt κ) : 1 / 2 ≤ |κ| := by
  rcases hκ with ⟨k, rfl⟩
  have hk : k ≤ -1 ∨ 0 ≤ k := by omega
  rcases hk with hneg | hnonneg
  · have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast hneg
    rw [abs_of_neg (by linarith)]
    linarith
  · have hkr : (0 : ℝ) ≤ k := by exact_mod_cast hnonneg
    rw [abs_of_nonneg (by linarith)]
    linarith

lemma IsHalfInt.ne_zero {κ : ℝ} (hκ : IsHalfInt κ) : κ ≠ 0 := by
  have h := hκ.abs_ge_half
  intro h0
  rw [h0, abs_zero] at h
  linarith

lemma IsHalfInt.two_mul_abs_ge_one {κ : ℝ} (hκ : IsHalfInt κ) : 1 ≤ 2 * |κ| := by
  linarith [hκ.abs_ge_half]

lemma IsHalfInt.neg {κ : ℝ} (hκ : IsHalfInt κ) : IsHalfInt (-κ) := by
  rcases hκ with ⟨k, rfl⟩
  refine ⟨-k - 1, ?_⟩
  push_cast
  ring

/-- The oblate spheroidal radial factor `ϖ(a, r) = √(r² + a²)`. -/
def varpi (a r : ℝ) : ℝ :=
  Real.sqrt (r ^ 2 + a ^ 2)

@[simp]
lemma varpi_def (a r : ℝ) : varpi a r = Real.sqrt (r ^ 2 + a ^ 2) := rfl

lemma varpi_pos {a : ℝ} (ha : a ≠ 0) (r : ℝ) : 0 < varpi a r := by
  rw [varpi_def]
  exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg r) (sq_pos_iff.mpr ha))

lemma varpi_ne_zero {a : ℝ} (ha : a ≠ 0) (r : ℝ) : varpi a r ≠ 0 :=
  (varpi_pos ha r).ne'

lemma sq_varpi (a r : ℝ) : varpi a r ^ 2 = r ^ 2 + a ^ 2 := by
  rw [varpi_def, Real.sq_sqrt (by positivity)]

lemma abs_r_lt_varpi {a : ℝ} (ha : a ≠ 0) (r : ℝ) : |r| < varpi a r := by
  rw [varpi_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg r) (lt_add_of_pos_right _ (sq_pos_iff.mpr ha))

lemma abs_r_div_varpi_lt_one {a : ℝ} (ha : a ≠ 0) (r : ℝ) : |r / varpi a r| < 1 := by
  rw [abs_div, abs_of_pos (varpi_pos ha r), div_lt_one (varpi_pos ha r)]
  exact abs_r_lt_varpi ha r

lemma hasDerivAt_varpi {a : ℝ} (ha : a ≠ 0) (r : ℝ) :
    HasDerivAt (varpi a) (r / varpi a r) r := by
  have hpos : r ^ 2 + a ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg r) (sq_pos_iff.mpr ha)).ne'
  have h1 : HasDerivAt (fun x ↦ x ^ 2 + a ^ 2) (2 * r) r := by
    simpa using ((hasDerivAt_id r).pow 2).add_const (a ^ 2)
  have h2 := h1.sqrt hpos
  refine h2.congr_deriv ?_
  rw [varpi_def]
  ring

lemma varpi_eq_sqrt_of_mul_cos_inv {a : ℝ} (ha : 0 < a) (τ : ℝ) :
    varpi a (a * τ) = a * Real.sqrt (τ ^ 2 + 1) := by
  rw [varpi_def, show (a * τ) ^ 2 + a ^ 2 = a ^ 2 * (τ ^ 2 + 1) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]

/-! ### 2. Metric, Electromagnetic Potential, and Separated Dirac Systems -/

/-- The zGKN electromagnetic four-potential components `(A_t, A_r, A_θ, A_φ)` in oblate
spheroidal coordinates `(r, θ)` (eq. 2.2), in units `c = 1`. -/
def fourPotentialAKN (q a r θ : ℝ) : Fin 4 → ℝ
  | 0 => -(r * q) / (r ^ 2 + a ^ 2 * Real.cos θ ^ 2)
  | 1 => 0
  | 2 => 0
  | 3 => (r * q * a * Real.sin θ ^ 2) / (r ^ 2 + a ^ 2 * Real.cos θ ^ 2)

/-- The Chandrasekhar separated bispinor ansatz `Ψ̂` from eq. `(2.10)` / `(2.22)`. -/
def chandrasekharPsi (E κ : ℝ) (R₁ R₂ : ℝ → ℂ) (S₁ S₂ : ℝ → ℝ) (t r θ φ : ℝ) : Fin 4 → ℂ :=
  let phase := Complex.exp (-Complex.I * ((E * t - κ * φ : ℝ) : ℂ))
  ![phase * (R₁ r * (S₁ θ : ℂ)),
    phase * (R₂ r * (S₂ θ : ℂ)),
    phase * (R₂ r * (S₁ θ : ℂ)),
    phase * (R₁ r * (S₂ θ : ℂ))]

/-- Left-hand side of the separated Dirac matrix equation `(R̂ + Â) Ψ̂` (eqs. `2.5`–`2.8`),
evaluated on `hatPsi` with radial derivatives `(R₁', R₂')` and angular derivatives `(S₁', S₂')`
after factoring out `exp (-i (E t - κ φ))`. -/
def diracSeparatedResidual (E κ γ a m : ℝ) (R₁ R₂ R₁' R₂' : ℂ) (S₁ S₂ S₁' S₂' : ℝ)
    (r θ : ℝ) : Fin 4 → ℂ :=
  let w : ℂ := (varpi a r : ℂ)
  let drp (R Rp : ℂ) : ℂ :=
    w * Rp + (-Complex.I * (E : ℂ) * w + Complex.I * ((a * κ : ℝ) : ℂ) / w) * R
  let drm (R Rp : ℂ) : ℂ :=
    -w * Rp + (-Complex.I * (E : ℂ) * w + Complex.I * ((a * κ : ℝ) : ℂ) / w) * R
  let potTerm (R : ℂ) : ℂ := Complex.I * ((γ * r : ℝ) : ℂ) / w * R
  let lp (S Sp : ℝ) : ℂ := (Sp : ℂ) + ((a * E * Real.sin θ - κ / Real.sin θ : ℝ) : ℂ) * (S : ℂ)
  let lm (S Sp : ℝ) : ℂ := (Sp : ℂ) - ((a * E * Real.sin θ - κ / Real.sin θ : ℝ) : ℂ) * (S : ℂ)
  ![Complex.I * ((m * r : ℝ) : ℂ) * (R₁ * (S₁ : ℂ)) + (drm R₂ R₂' + potTerm R₂) * (S₁ : ℂ) -
      ((m * a * Real.cos θ : ℝ) : ℂ) * (R₁ * (S₁ : ℂ)) - R₁ * lm S₂ S₂',
    Complex.I * ((m * r : ℝ) : ℂ) * (R₂ * (S₂ : ℂ)) + (drp R₁ R₁' + potTerm R₁) * (S₂ : ℂ) -
      ((m * a * Real.cos θ : ℝ) : ℂ) * (R₂ * (S₂ : ℂ)) - R₂ * lp S₁ S₁',
    (drp R₁ R₁' + potTerm R₁) * (S₁ : ℂ) + Complex.I * ((m * r : ℝ) : ℂ) * (R₂ * (S₁ : ℂ)) +
      ((m * a * Real.cos θ : ℝ) : ℂ) * (R₂ * (S₁ : ℂ)) + R₂ * lm S₂ S₂',
    (drm R₂ R₂' + potTerm R₂) * (S₂ : ℂ) + Complex.I * ((m * r : ℝ) : ℂ) * (R₁ * (S₂ : ℂ)) +
      ((m * a * Real.cos θ : ℝ) : ℂ) * (R₁ * (S₂ : ℂ)) + R₁ * lp S₁ S₁']

/-- Left-hand side of `(T_rad - E) R⃗` (eqs. `2.11`, `2.13`) at a point `r`. -/
def TRadResidual (E κ γ a m : ℝ) (lam : ℂ) (R₁ R₂ R₁' R₂' : ℂ) (r : ℝ) : ℂ × ℂ :=
  let w : ℂ := (varpi a r : ℂ)
  let shift : ℂ := ((-a * κ - γ * r : ℝ) : ℂ) / w ^ 2
  let dmR₁ : ℂ := -Complex.I * R₁' - shift * R₁
  let dpR₂ : ℂ := -Complex.I * R₂' + shift * R₂
  (dmR₁ + (((m * r : ℝ) : ℂ) / w - Complex.I * lam / w) * R₂ - (E : ℂ) * R₁,
   (((m * r : ℝ) : ℂ) / w + Complex.I * lam / w) * R₁ - dpR₂ - (E : ℂ) * R₂)

/-- Left-hand side of `(T_ang - λ) S⃗` (eqs. `2.12`, `2.14`) at a point `θ`. -/
def TAngResidual (E κ a m lam : ℝ) (S₁ S₂ S₁' S₂' : ℝ) (θ : ℝ) : ℝ × ℝ :=
  let angCoeff : ℝ := a * E * Real.sin θ - κ / Real.sin θ
  let lmS₂ : ℝ := S₂' - angCoeff * S₂
  let lpS₁ : ℝ := S₁' + angCoeff * S₁
  (m * a * Real.cos θ * S₁ + lmS₂ - lam * S₁,
   -lpS₁ - m * a * Real.cos θ * S₂ - lam * S₂)

/-- Left-hand side of the real Hamiltonian radial system `(H_rad - E) (u, v)ᵀ` (eqs. `2.15`–`2.16`)
at a point `r`. -/
def HRadResidual (E κ γ a m lam : ℝ) (u v u' v' : ℝ) (r : ℝ) : ℝ × ℝ :=
  let w : ℝ := varpi a r
  let diag : ℝ := m * r / w + (γ * r + a * κ) / w ^ 2 - E
  let diag2 : ℝ := -(m * r / w) + (γ * r + a * κ) / w ^ 2 - E
  (diag * u - v' + lam / w * v,
   u' + lam / w * u + diag2 * v)

lemma TRadResidual_def (E κ γ a m : ℝ) (lam : ℂ) (R₁ R₂ R₁' R₂' : ℂ) (r : ℝ) :
    TRadResidual E κ γ a m lam R₁ R₂ R₁' R₂' r =
      let w : ℂ := (varpi a r : ℂ)
      let shift : ℂ := ((-a * κ - γ * r : ℝ) : ℂ) / w ^ 2
      (-Complex.I * R₁' - shift * R₁ +
          (((m * r : ℝ) : ℂ) / w - Complex.I * lam / w) * R₂ - (E : ℂ) * R₁,
       (((m * r : ℝ) : ℂ) / w + Complex.I * lam / w) * R₁ -
          (-Complex.I * R₂' + shift * R₂) - (E : ℂ) * R₂) := rfl

lemma TAngResidual_def (E κ a m lam : ℝ) (S₁ S₂ S₁' S₂' : ℝ) (θ : ℝ) :
    TAngResidual E κ a m lam S₁ S₂ S₁' S₂' θ =
      let angCoeff : ℝ := a * E * Real.sin θ - κ / Real.sin θ
      (m * a * Real.cos θ * S₁ + (S₂' - angCoeff * S₂) - lam * S₁,
       -(S₁' + angCoeff * S₁) - m * a * Real.cos θ * S₂ - lam * S₂) := rfl

lemma HRadResidual_def (E κ γ a m lam : ℝ) (u v u' v' : ℝ) (r : ℝ) :
    HRadResidual E κ γ a m lam u v u' v' r =
      let w : ℝ := varpi a r
      ((m * r / w + (γ * r + a * κ) / w ^ 2 - E) * u - v' + lam / w * v,
       u' + lam / w * u + (-(m * r / w) + (γ * r + a * κ) / w ^ 2 - E) * v) := rfl

/-- Exact separation identity: solutions of `(T_rad - E) R⃗ = 0` and `(T_ang - λ) S⃗ = 0` solve
the separated 4-component Dirac equation `(R̂ + Â) Ψ̂ = 0` identically. -/
theorem solves_diracSeparatedEq_of_rad_ang
    {E κ γ a m lam : ℝ} (ha : a ≠ 0) {R₁ R₂ R₁' R₂' : ℂ} {S₁ S₂ S₁' S₂' r θ : ℝ}
    (hrad : TRadResidual E κ γ a m (lam : ℂ) R₁ R₂ R₁' R₂' r = 0)
    (hang : TAngResidual E κ a m lam S₁ S₂ S₁' S₂' θ = 0) :
    diracSeparatedResidual E κ γ a m R₁ R₂ R₁' R₂' S₁ S₂ S₁' S₂' r θ = 0 := by
  have hw : (varpi a r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (varpi_ne_zero ha r)
  have hrad1 := congrArg Prod.fst hrad
  have hrad2 := congrArg Prod.snd hrad
  have hang1 := congrArg (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) hang
  have hang2 := congrArg (fun p : ℝ × ℝ ↦ (p.2 : ℂ)) hang
  simp only [TRadResidual, Prod.fst_zero, Prod.snd_zero] at hrad1 hrad2
  simp only [TAngResidual, Prod.fst_zero, Prod.snd_zero, Complex.ofReal_zero] at hang1 hang2
  ext i
  fin_cases i
  · dsimp [diracSeparatedResidual]
    simp only [← varpi_def]
    have hcomp :
        Complex.I * ((m * r : ℝ) : ℂ) * (R₁ * (S₁ : ℂ)) +
            (-(varpi a r : ℂ) * R₂' +
                (-Complex.I * (E : ℂ) * (varpi a r : ℂ) +
                  Complex.I * ((a * κ : ℝ) : ℂ) / (varpi a r : ℂ)) * R₂ +
              Complex.I * ((γ * r : ℝ) : ℂ) / (varpi a r : ℂ) * R₂) * (S₁ : ℂ) -
            ((m * a * Real.cos θ : ℝ) : ℂ) * (R₁ * (S₁ : ℂ)) -
            R₁ * ((S₂' : ℂ) -
              ((a * E * Real.sin θ - κ / Real.sin θ : ℝ) : ℂ) * (S₂ : ℂ)) =
          Complex.I * (varpi a r : ℂ) * (S₁ : ℂ) *
            ((((m * r : ℝ) : ℂ) / (varpi a r : ℂ) + Complex.I * (lam : ℂ) / (varpi a r : ℂ)) * R₁ -
              (-Complex.I * R₂' + ((-a * κ - γ * r : ℝ) : ℂ) / (varpi a r : ℂ) ^ 2 * R₂) -
              (E : ℂ) * R₂) -
            R₁ * ((m * a * Real.cos θ * S₁ +
              (S₂' - (a * E * Real.sin θ - κ / Real.sin θ) * S₂) - lam * S₁ : ℝ) : ℂ) := by
      push_cast; field_simp [hw]; ring_nf; simp only [Complex.I_sq]; ring
    rw [hcomp, hrad2, hang1]
    simp
  · dsimp [diracSeparatedResidual]
    simp only [← varpi_def]
    have hcomp :
        Complex.I * ((m * r : ℝ) : ℂ) * (R₂ * (S₂ : ℂ)) +
            ((varpi a r : ℂ) * R₁' + (-Complex.I * (E : ℂ) * (varpi a r : ℂ) +
                Complex.I * ((a * κ : ℝ) : ℂ) / (varpi a r : ℂ)) * R₁ +
              Complex.I * ((γ * r : ℝ) : ℂ) / (varpi a r : ℂ) * R₁) * (S₂ : ℂ) -
            ((m * a * Real.cos θ : ℝ) : ℂ) * (R₂ * (S₂ : ℂ)) -
            R₂ * ((S₁' : ℂ) +
              ((a * E * Real.sin θ - κ / Real.sin θ : ℝ) : ℂ) * (S₁ : ℂ)) =
          Complex.I * (varpi a r : ℂ) * (S₂ : ℂ) *
            ((-Complex.I * R₁' - ((-a * κ - γ * r : ℝ) : ℂ) / (varpi a r : ℂ) ^ 2 * R₁) +
              (((m * r : ℝ) : ℂ) / (varpi a r : ℂ) - Complex.I * (lam : ℂ) / (varpi a r : ℂ)) * R₂ -
              (E : ℂ) * R₁) +
            R₂ * ((-(S₁' + (a * E * Real.sin θ - κ / Real.sin θ) * S₁) -
              m * a * Real.cos θ * S₂ - lam * S₂ : ℝ) : ℂ) := by
      push_cast; field_simp [hw]; ring_nf; simp only [Complex.I_sq]; ring
    rw [hcomp, hrad1, hang2]
    simp
  · dsimp [diracSeparatedResidual]
    simp only [← varpi_def]
    have hcomp :
        ((varpi a r : ℂ) * R₁' + (-Complex.I * (E : ℂ) * (varpi a r : ℂ) +
              Complex.I * ((a * κ : ℝ) : ℂ) / (varpi a r : ℂ)) * R₁ +
            Complex.I * ((γ * r : ℝ) : ℂ) / (varpi a r : ℂ) * R₁) * (S₁ : ℂ) +
            Complex.I * ((m * r : ℝ) : ℂ) * (R₂ * (S₁ : ℂ)) +
            ((m * a * Real.cos θ : ℝ) : ℂ) * (R₂ * (S₁ : ℂ)) +
            R₂ * ((S₂' : ℂ) -
              ((a * E * Real.sin θ - κ / Real.sin θ : ℝ) : ℂ) * (S₂ : ℂ)) =
          Complex.I * (varpi a r : ℂ) * (S₁ : ℂ) *
            ((-Complex.I * R₁' - ((-a * κ - γ * r : ℝ) : ℂ) / (varpi a r : ℂ) ^ 2 * R₁) +
              (((m * r : ℝ) : ℂ) / (varpi a r : ℂ) - Complex.I * (lam : ℂ) / (varpi a r : ℂ)) * R₂ -
              (E : ℂ) * R₁) +
            R₂ * ((m * a * Real.cos θ * S₁ +
              (S₂' - (a * E * Real.sin θ - κ / Real.sin θ) * S₂) - lam * S₁ : ℝ) : ℂ) := by
      push_cast; field_simp [hw]; ring_nf; simp only [Complex.I_sq]; ring
    rw [hcomp, hrad1, hang1]
    simp
  · dsimp [diracSeparatedResidual]
    simp only [← varpi_def]
    have hcomp :
        (-(varpi a r : ℂ) * R₂' +
              (-Complex.I * (E : ℂ) * (varpi a r : ℂ) +
                Complex.I * ((a * κ : ℝ) : ℂ) / (varpi a r : ℂ)) * R₂ +
            Complex.I * ((γ * r : ℝ) : ℂ) / (varpi a r : ℂ) * R₂) * (S₂ : ℂ) +
            Complex.I * ((m * r : ℝ) : ℂ) * (R₁ * (S₂ : ℂ)) +
            ((m * a * Real.cos θ : ℝ) : ℂ) * (R₁ * (S₂ : ℂ)) +
            R₁ * ((S₁' : ℂ) +
              ((a * E * Real.sin θ - κ / Real.sin θ : ℝ) : ℂ) * (S₁ : ℂ)) =
          Complex.I * (varpi a r : ℂ) * (S₂ : ℂ) *
            ((((m * r : ℝ) : ℂ) / (varpi a r : ℂ) + Complex.I * (lam : ℂ) / (varpi a r : ℂ)) * R₁ -
              (-Complex.I * R₂' + ((-a * κ - γ * r : ℝ) : ℂ) / (varpi a r : ℂ) ^ 2 * R₂) -
              (E : ℂ) * R₂) -
            R₁ * ((-(S₁' + (a * E * Real.sin θ - κ / Real.sin θ) * S₁) -
              m * a * Real.cos θ * S₂ - lam * S₂ : ℝ) : ℂ) := by
      push_cast; field_simp [hw]; ring_nf; simp only [Complex.I_sq]; ring
    rw [hcomp, hrad2, hang2]
    simp

/-- Algebraic equivalence between the complex radial equation `(T_rad - E) R⃗ = 0` (for real
`λ : ℝ` and `R₁ = (u - i v)/√2`, `R₂ = (u + i v)/√2`) and the real Hamiltonian system
`(H_rad - E)(u, v)ᵀ = 0` (eqs. `2.15`–`2.16`). -/
theorem TRadResidual_iff_HRadResidual
    {E κ γ a m lam : ℝ} {u v u' v' r : ℝ} :
    let s2 : ℂ := (Real.sqrt 2 : ℂ)
    let R₁ : ℂ := ((u : ℂ) - Complex.I * (v : ℂ)) / s2
    let R₂ : ℂ := ((u : ℂ) + Complex.I * (v : ℂ)) / s2
    let R₁' : ℂ := ((u' : ℂ) - Complex.I * (v' : ℂ)) / s2
    let R₂' : ℂ := ((u' : ℂ) + Complex.I * (v' : ℂ)) / s2
    TRadResidual E κ γ a m (lam : ℂ) R₁ R₂ R₁' R₂' r = 0 ↔
      HRadResidual E κ γ a m lam u v u' v' r = 0 := by
  intro s2 R₁ R₂ R₁' R₂'
  have hs2 : s2 ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  set w : ℝ := varpi a r
  set mrw : ℝ := m * r / w
  set lw : ℝ := lam / w
  have h1 : (TRadResidual E κ γ a m (lam : ℂ) R₁ R₂ R₁' R₂' r).1 =
      (((u' + lw * u + (-mrw + (γ * r + a * κ) / w ^ 2 - E) * v : ℝ) : ℂ) * (-Complex.I) +
        (((mrw + (γ * r + a * κ) / w ^ 2 - E) * u - v' + lw * v : ℝ) : ℂ)) / s2 := by
    dsimp only [TRadResidual, R₁, R₂, R₁', R₂', w, mrw, lw]
    simp only [div_eq_mul_inv]
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have h2 : (TRadResidual E κ γ a m (lam : ℂ) R₁ R₂ R₁' R₂' r).2 =
      ((((mrw + (γ * r + a * κ) / w ^ 2 - E) * u - v' + lw * v : ℝ) : ℂ) -
        (((u' + lw * u + (-mrw + (γ * r + a * κ) / w ^ 2 - E) * v : ℝ) : ℂ) * (-Complex.I))) /
        s2 := by
    dsimp only [TRadResidual, R₁, R₂, R₁', R₂', w, mrw, lw]
    simp only [div_eq_mul_inv]
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  set A : ℝ := (mrw + (γ * r + a * κ) / w ^ 2 - E) * u - v' + lw * v
  set B : ℝ := u' + lw * u + (-mrw + (γ * r + a * κ) / w ^ 2 - E) * v
  have hAB1 : ((B : ℂ) * (-Complex.I) + (A : ℂ)) / s2 = 0 ↔ A = 0 ∧ B = 0 := by
    rw [div_eq_zero_iff, or_iff_left hs2, show (B : ℂ) * (-Complex.I) + (A : ℂ) = ⟨A, -B⟩ by
      apply Complex.ext <;> simp]
    simp [Complex.ext_iff]
  have hAB2 : ((A : ℂ) - (B : ℂ) * (-Complex.I)) / s2 = 0 ↔ A = 0 ∧ B = 0 := by
    rw [div_eq_zero_iff, or_iff_left hs2, show (A : ℂ) - (B : ℂ) * (-Complex.I) = ⟨A, B⟩ by
      apply Complex.ext <;> simp]
    simp [Complex.ext_iff]
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, h1, h2, hAB1, hAB2,
    HRadResidual, A, B, mrw, lw, w, and_self]

/-! ### 3. Prüfer Transformation and Cylinder Vector Fields -/

/-- Right-hand side of the radial Prüfer angle equation `(2.23)` (`dΩ/dr`, general mass `m`). -/
def pruferOmRHS (E κ γ a m lam r Ω : ℝ) : ℝ :=
  2 * (m * r / varpi a r) * Real.cos Ω + 2 * (lam / varpi a r) * Real.sin Ω +
    2 * (a * κ + γ * r) / varpi a r ^ 2 - 2 * E

/-- Right-hand side of the radial Prüfer amplitude equation `(2.24)` (`d(ln R)/dr`). -/
def pruferRRHS (a m lam r Ω : ℝ) : ℝ :=
  m * r / varpi a r * Real.sin Ω - lam / varpi a r * Real.cos Ω

/-- Right-hand side of the angular Prüfer angle equation `(2.25)` (`dΘ/dθ`). -/
def pruferThetaRHS (E κ a m lam θ Θ : ℝ) : ℝ :=
  -2 * m * a * Real.cos θ * Real.cos Θ +
    2 * (a * E * Real.sin θ - κ / Real.sin θ) * Real.sin Θ + 2 * lam

/-- Right-hand side of the angular Prüfer amplitude equation `(2.26)` (`d(ln S)/dθ`). -/
def pruferSRHS (E κ a m θ Θ : ℝ) : ℝ :=
  -m * a * Real.cos θ * Real.sin Θ - (a * E * Real.sin θ - κ / Real.sin θ) * Real.cos Θ

/-- Right-hand side `g_λ(θ, Θ)` of the dimensionless (`m = 1`) `Θ`-cylinder dynamical system
`(2.27)` (`dynsysTh`). -/
def thetaFieldRHS (a E κ lam θ Θ : ℝ) : ℝ :=
  -2 * a * Real.sin θ * Real.cos θ * Real.cos Θ +
    2 * a * E * Real.sin θ ^ 2 * Real.sin Θ - 2 * κ * Real.sin Θ + 2 * lam * Real.sin θ

/-- Right-hand side `g_E(ξ, Ω)` of the dimensionless (`m = 1`) `Ω`-cylinder dynamical system
`(2.29)` (`dynsysOm`). -/
def omegaFieldRHS (a γ κ lam E ξ Ω : ℝ) : ℝ :=
  2 * a * Real.sin ξ * Real.cos Ω + 2 * lam * Real.cos ξ * Real.sin Ω +
    2 * γ * Real.sin ξ * Real.cos ξ + 2 * κ * Real.cos ξ ^ 2 - 2 * a * E

lemma pruferOmRHS_def (E κ γ a m lam r Ω : ℝ) :
    pruferOmRHS E κ γ a m lam r Ω =
      2 * (m * r / varpi a r) * Real.cos Ω + 2 * (lam / varpi a r) * Real.sin Ω +
        2 * (a * κ + γ * r) / varpi a r ^ 2 - 2 * E := rfl

lemma pruferRRHS_def (a m lam r Ω : ℝ) :
    pruferRRHS a m lam r Ω =
      m * r / varpi a r * Real.sin Ω - lam / varpi a r * Real.cos Ω := rfl

lemma pruferThetaRHS_def (E κ a m lam θ Θ : ℝ) :
    pruferThetaRHS E κ a m lam θ Θ =
      -2 * m * a * Real.cos θ * Real.cos Θ +
        2 * (a * E * Real.sin θ - κ / Real.sin θ) * Real.sin Θ + 2 * lam := rfl

lemma pruferSRHS_def (E κ a m θ Θ : ℝ) :
    pruferSRHS E κ a m θ Θ =
      -m * a * Real.cos θ * Real.sin Θ -
        (a * E * Real.sin θ - κ / Real.sin θ) * Real.cos Θ := rfl

lemma thetaFieldRHS_def (a E κ lam θ Θ : ℝ) :
    thetaFieldRHS a E κ lam θ Θ =
      -2 * a * Real.sin θ * Real.cos θ * Real.cos Θ +
        2 * a * E * Real.sin θ ^ 2 * Real.sin Θ - 2 * κ * Real.sin Θ + 2 * lam * Real.sin θ := rfl

lemma omegaFieldRHS_def (a γ κ lam E ξ Ω : ℝ) :
    omegaFieldRHS a γ κ lam E ξ Ω =
      2 * a * Real.sin ξ * Real.cos Ω + 2 * lam * Real.cos ξ * Real.sin Ω +
        2 * γ * Real.sin ξ * Real.cos ξ + 2 * κ * Real.cos ξ ^ 2 - 2 * a * E := rfl

lemma pruferThetaRHS_eq_thetaFieldRHS_div {E κ a lam θ Θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    pruferThetaRHS E κ a 1 lam θ Θ = thetaFieldRHS a E κ lam θ Θ / Real.sin θ := by
  simp only [pruferThetaRHS, thetaFieldRHS]
  field_simp [hsin]
  ring

lemma pruferOmRHS_eq_omegaFieldRHS_div {a : ℝ} (ha : 0 < a) (E κ γ lam τ Ω : ℝ) :
    let ξ := Real.arctan τ
    a * pruferOmRHS E κ γ a 1 lam (a * τ) Ω =
      omegaFieldRHS a γ κ lam E ξ Ω := by
  intro ξ
  have hw := varpi_eq_sqrt_of_mul_cos_inv ha τ
  have hcos : Real.cos ξ = 1 / Real.sqrt (1 + τ ^ 2) := Real.cos_arctan τ
  have hsin : Real.sin ξ = τ / Real.sqrt (1 + τ ^ 2) := Real.sin_arctan τ
  have hsq : Real.sqrt (τ ^ 2 + 1) ^ 2 = τ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have htau : τ ^ 2 + 1 ≠ 0 := by positivity
  have hsq_pos : 0 < Real.sqrt (τ ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_eq : Real.sqrt (1 + τ ^ 2) = Real.sqrt (τ ^ 2 + 1) := by rw [add_comm]
  simp only [pruferOmRHS, omegaFieldRHS, hw, hcos, hsin, hsqrt_eq, one_mul]
  have hdiv1 : a * (a * τ / (a * Real.sqrt (τ ^ 2 + 1))) = a * (τ / Real.sqrt (τ ^ 2 + 1)) := by
    field_simp [ha.ne', hsq_pos.ne']
  have hdiv2 : a * (lam / (a * Real.sqrt (τ ^ 2 + 1))) = lam * (1 / Real.sqrt (τ ^ 2 + 1)) := by
    field_simp [ha.ne', hsq_pos.ne']
  have hdiv3 : a * (2 * (a * κ + γ * (a * τ)) / (a * Real.sqrt (τ ^ 2 + 1)) ^ 2) =
      2 * γ * (τ / Real.sqrt (τ ^ 2 + 1)) * (1 / Real.sqrt (τ ^ 2 + 1)) +
        2 * κ * (1 / Real.sqrt (τ ^ 2 + 1)) ^ 2 := by
    have hmul : Real.sqrt (τ ^ 2 + 1) * Real.sqrt (τ ^ 2 + 1) = τ ^ 2 + 1 :=
      Real.mul_self_sqrt (by positivity)
    rw [mul_pow, hsq, div_pow, one_pow, hsq, mul_assoc (2 * γ), div_mul_div_comm, mul_one, hmul]
    field_simp [ha.ne', htau]
    ring
  calc
    a * (2 * (a * τ / (a * Real.sqrt (τ ^ 2 + 1))) * Real.cos Ω +
        2 * (lam / (a * Real.sqrt (τ ^ 2 + 1))) * Real.sin Ω +
        2 * (a * κ + γ * (a * τ)) / (a * Real.sqrt (τ ^ 2 + 1)) ^ 2 - 2 * E)
        = 2 * (a * (a * τ / (a * Real.sqrt (τ ^ 2 + 1)))) * Real.cos Ω +
          2 * (a * (lam / (a * Real.sqrt (τ ^ 2 + 1)))) * Real.sin Ω +
          a * (2 * (a * κ + γ * (a * τ)) / (a * Real.sqrt (τ ^ 2 + 1)) ^ 2) - 2 * a * E := by
            ring
    _ = _ := by rw [hdiv1, hdiv2, hdiv3]; ring

/-- Prüfer radial equivalence: for `C¹` functions `(R, Ω)` with `R(r) ≠ 0`, the Hamiltonian
radial Dirac ODE `(H_rad - E)(u, v) = 0` holds iff `(R, Ω)` solves `(2.23)`–`(2.24)`. -/
theorem rad_ode_iff_prufer {E κ γ a m lam r : ℝ}
    {R Ω R' Ω' : ℝ} (hRpos : R ≠ 0) :
    let u := Real.sqrt 2 * R * Real.cos (Ω / 2)
    let v := Real.sqrt 2 * R * Real.sin (Ω / 2)
    let u' := Real.sqrt 2 * (R' * Real.cos (Ω / 2) - R * (Ω' / 2) * Real.sin (Ω / 2))
    let v' := Real.sqrt 2 * (R' * Real.sin (Ω / 2) + R * (Ω' / 2) * Real.cos (Ω / 2))
    HRadResidual E κ γ a m lam u v u' v' r = 0 ↔
      Ω' = pruferOmRHS E κ γ a m lam r Ω ∧ R' / R = pruferRRHS a m lam r Ω := by
  intro u v u' v'
  set c : ℝ := Real.cos (Ω / 2)
  set s : ℝ := Real.sin (Ω / 2)
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (Ω / 2)
  have hcos : Real.cos Ω = c ^ 2 - s ^ 2 := by
    have := Real.cos_two_mul (Ω / 2)
    rw [show 2 * (Ω / 2) = Ω by ring] at this
    rw [this]; dsimp [c, s]; linarith [hcs]
  have hsin : Real.sin Ω = 2 * s * c := by
    have := Real.sin_two_mul (Ω / 2)
    rw [show 2 * (Ω / 2) = Ω by ring] at this
    exact this
  set w : ℝ := varpi a r
  set mrw : ℝ := m * r / w
  set lw : ℝ := lam / w
  set sh : ℝ := (γ * r + a * κ) / w ^ 2 - E
  set E₁ : ℝ := R * (mrw * Real.cos Ω + lw * Real.sin Ω + sh - Ω' / 2)
  set E₂ : ℝ := R' - R * (mrw * Real.sin Ω - lw * Real.cos Ω)
  have hH1 : (HRadResidual E κ γ a m lam u v u' v' r).1 =
      Real.sqrt 2 * (E₁ * c - E₂ * s) := by
    dsimp only [HRadResidual, u, v, u', v', E₁, E₂]
    rw [hcos, hsin]
    dsimp only [w, mrw, lw, sh, c, s]
    linear_combination -(Real.sqrt 2 * R * (m * r / varpi a r * Real.cos (Ω / 2) +
      lam / varpi a r * Real.sin (Ω / 2))) * hcs
  have hH2 : (HRadResidual E κ γ a m lam u v u' v' r).2 =
      Real.sqrt 2 * (E₂ * c + E₁ * s) := by
    dsimp only [HRadResidual, u, v, u', v', E₁, E₂]
    rw [hcos, hsin]
    dsimp only [w, mrw, lw, sh, c, s]
    linear_combination -(Real.sqrt 2 * R * (-(m * r / varpi a r) * Real.sin (Ω / 2) +
      lam / varpi a r * Real.cos (Ω / 2))) * hcs
  have hsqrt2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  constructor
  · intro hH
    have hH1' := congrArg Prod.fst hH
    have hH2' := congrArg Prod.snd hH
    rw [Prod.fst_zero] at hH1'
    rw [Prod.snd_zero] at hH2'
    have h1 := (mul_eq_zero.mp (hH1.symm.trans hH1')).resolve_left hsqrt2
    have h2 := (mul_eq_zero.mp (hH2.symm.trans hH2')).resolve_left hsqrt2
    have hE₁ : E₁ = 0 := by linear_combination c * h1 + s * h2 - E₁ * hcs
    have hE₂ : E₂ = 0 := by linear_combination -s * h1 + c * h2 - E₂ * hcs
    have hE₁' : mrw * Real.cos Ω + lw * Real.sin Ω + sh - Ω' / 2 = 0 :=
      (mul_eq_zero.mp hE₁).resolve_left hRpos
    constructor
    · have hOm' : Ω' = 2 * (mrw * Real.cos Ω + lw * Real.sin Ω + sh) := by linarith
      rw [hOm']
      simp only [pruferOmRHS, w, mrw, lw, sh]
      ring
    · have hR' : R' = R * (mrw * Real.sin Ω - lw * Real.cos Ω) := by
        dsimp only [E₂] at hE₂
        linarith
      rw [hR', mul_div_cancel_left₀ _ hRpos]
      simp only [pruferRRHS, w, mrw, lw]
  · rintro ⟨hOm, hRR⟩
    have hE₁ : E₁ = 0 := by
      dsimp only [E₁]; rw [hOm]
      simp only [pruferOmRHS, mrw, lw, sh, w]; ring
    have hE₂ : E₂ = 0 := by
      dsimp only [E₂]
      have hRR' : R' = pruferRRHS a m lam r Ω * R := (div_eq_iff hRpos).mp hRR
      rw [hRR']; simp only [pruferRRHS, mrw, lw, w]; ring
    refine Prod.ext ?_ ?_
    · change (HRadResidual E κ γ a m lam u v u' v' r).1 = 0
      rw [hH1, hE₁, hE₂]; ring
    · change (HRadResidual E κ γ a m lam u v u' v' r).2 = 0
      rw [hH2, hE₁, hE₂]; ring

/-- Prüfer angular equivalence: for `C¹` functions `(S, Θ)` with `S(θ) ≠ 0`, the angular Dirac ODE
`(T_ang - λ)(S₁, S₂) = 0` holds iff `(S, Θ)` solves `(2.25)`–`(2.26)`. -/
theorem ang_ode_iff_prufer {E κ a m lam θ : ℝ} {S Θ S' Θ' : ℝ} (hSpos : S ≠ 0) :
    let S₁ := S * Real.cos (Θ / 2)
    let S₂ := S * Real.sin (Θ / 2)
    let S₁' := S' * Real.cos (Θ / 2) - S * (Θ' / 2) * Real.sin (Θ / 2)
    let S₂' := S' * Real.sin (Θ / 2) + S * (Θ' / 2) * Real.cos (Θ / 2)
    TAngResidual E κ a m lam S₁ S₂ S₁' S₂' θ = 0 ↔
      Θ' = pruferThetaRHS E κ a m lam θ Θ ∧ S' / S = pruferSRHS E κ a m θ Θ := by
  intro S₁ S₂ S₁' S₂'
  set c : ℝ := Real.cos (Θ / 2)
  set s : ℝ := Real.sin (Θ / 2)
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (Θ / 2)
  have hcos : Real.cos Θ = c ^ 2 - s ^ 2 := by
    have := Real.cos_two_mul (Θ / 2)
    rw [show 2 * (Θ / 2) = Θ by ring] at this
    rw [this]; dsimp [c, s]; linarith [hcs]
  have hsin : Real.sin Θ = 2 * s * c := by
    have := Real.sin_two_mul (Θ / 2)
    rw [show 2 * (Θ / 2) = Θ by ring] at this
    exact this
  set α : ℝ := m * a * Real.cos θ
  set β : ℝ := a * E * Real.sin θ - κ / Real.sin θ
  set E₁ : ℝ := S * (Θ' / 2 + α * Real.cos Θ - β * Real.sin Θ - lam)
  set E₂ : ℝ := S' - S * (-α * Real.sin Θ - β * Real.cos Θ)
  have hT1 : (TAngResidual E κ a m lam S₁ S₂ S₁' S₂' θ).1 = E₁ * c + E₂ * s := by
    dsimp only [TAngResidual, S₁, S₂, S₁', S₂', E₁, E₂]
    rw [hcos, hsin]
    dsimp only [α, β, c, s]
    linear_combination -(S * (m * a * Real.cos θ * Real.cos (Θ / 2) -
      (a * E * Real.sin θ - κ / Real.sin θ) * Real.sin (Θ / 2))) * hcs
  have hT2 : (TAngResidual E κ a m lam S₁ S₂ S₁' S₂' θ).2 = -(E₂ * c) + E₁ * s := by
    dsimp only [TAngResidual, S₁, S₂, S₁', S₂', E₁, E₂]
    rw [hcos, hsin]
    dsimp only [α, β, c, s]
    linear_combination (S * (m * a * Real.cos θ * Real.sin (Θ / 2) +
      (a * E * Real.sin θ - κ / Real.sin θ) * Real.cos (Θ / 2))) * hcs
  constructor
  · intro hT
    have hT1' := congrArg Prod.fst hT
    have hT2' := congrArg Prod.snd hT
    rw [Prod.fst_zero] at hT1'
    rw [Prod.snd_zero] at hT2'
    have h1 := hT1.symm.trans hT1'
    have h2 := hT2.symm.trans hT2'
    have hE₁ : E₁ = 0 := by linear_combination c * h1 + s * h2 - E₁ * hcs
    have hE₂ : E₂ = 0 := by linear_combination s * h1 - c * h2 - E₂ * hcs
    have hE₁' : Θ' / 2 + α * Real.cos Θ - β * Real.sin Θ - lam = 0 :=
      (mul_eq_zero.mp hE₁).resolve_left hSpos
    constructor
    · have hTh' : Θ' = 2 * (-α * Real.cos Θ + β * Real.sin Θ + lam) := by linarith
      rw [hTh']
      simp only [pruferThetaRHS, α, β]
      ring
    · have hS' : S' = S * (-α * Real.sin Θ - β * Real.cos Θ) := by
        dsimp only [E₂] at hE₂
        linarith
      rw [hS', mul_div_cancel_left₀ _ hSpos]
      simp only [pruferSRHS, α, β]
      ring
  · rintro ⟨hTh, hSS⟩
    have hE₁ : E₁ = 0 := by
      dsimp only [E₁]; rw [hTh]; simp only [pruferThetaRHS, α, β]; ring
    have hE₂ : E₂ = 0 := by
      dsimp only [E₂]
      have hSS' : S' = pruferSRHS E κ a m θ Θ * S := (div_eq_iff hSpos).mp hSS
      rw [hSS']; simp only [pruferSRHS, α, β]; ring
    refine Prod.ext ?_ ?_
    · change (TAngResidual E κ a m lam S₁ S₂ S₁' S₂' θ).1 = 0
      rw [hT1, hE₁, hE₂]; ring
    · change (TAngResidual E κ a m lam S₁ S₂ S₁' S₂' θ).2 = 0
      rw [hT2, hE₁, hE₂]; ring

end

end Papers.arxiv_2112_00073
