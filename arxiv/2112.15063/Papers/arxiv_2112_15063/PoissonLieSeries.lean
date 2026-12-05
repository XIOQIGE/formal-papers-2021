module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isochronicity in 1 DOF",
   arXiv:2112.15063, https://arxiv.org/abs/2112.15063, DOI:
   https://doi.org/10.1134/s1560354722020010. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.IntervalCases

/-!
# Complex Coordinates, Poisson Lie Algebra, and Taylor-Monomial Sums

Formalization of the complex coordinate transformation `(z, z̄)`, quadratic Hamiltonian
`H_2 = 2π z z̄`, Poisson bracket `{f, g} = i (∂_{z̄} f ∂_z g - ∂_z f ∂_{z̄} g)`, Hamiltonian
adjoint operators `adHam F`, Taylor-monomial sums `Σ^d_k`, the degree bound `1 ≤ k ≤ 2d`, and
uniqueness of the formal radial series `φ(z z̄)` from §1.2–§1.3 and §2.1 of D. Treschev,
*Isochronicity in 1 DOF* (`arXiv:2112.15063v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_15063.toComplexCoords`, `Papers.arxiv_2112_15063.fromComplexCoords`,
  `Papers.arxiv_2112_15063.H2_real_eq`
- `Papers.arxiv_2112_15063.toFinsupp`, `Papers.arxiv_2112_15063.mu`,
  `Papers.arxiv_2112_15063.H2`, `Papers.arxiv_2112_15063.HStar`
- `Papers.arxiv_2112_15063.poissonBracket`, `Papers.arxiv_2112_15063.poissonBracket_jacobi`,
  `Papers.arxiv_2112_15063.adHam`, `Papers.arxiv_2112_15063.comm_adHam_eq_adHam_poissonBracket`,
  `Papers.arxiv_2112_15063.eigenvalue`, `Papers.arxiv_2112_15063.adHam_H2_apply_mu`,
  `Papers.arxiv_2112_15063.comm_adHam_H2_adHam_mu`
- `Papers.arxiv_2112_15063.sigmaIndexSet`, `Papers.arxiv_2112_15063.sigmaSum`,
  `Papers.arxiv_2112_15063.sigmaIndexSet_eq_empty_of_two_mul_lt`,
  `Papers.arxiv_2112_15063.sigmaSum_eq_zero_of_two_mul_lt`
- `Papers.arxiv_2112_15063.isochronicityCoeff`,
  `Papers.arxiv_2112_15063.IsochronicityConditions`,
  `Papers.arxiv_2112_15063.existsUnique_radialSeries_isIsochronous`

## Source correspondence

From `main.tex` (`arXiv:2112.15063v1`):
- `\label{H2=zz}` (§1.2, lines 181–190): `toComplexCoords`, `fromComplexCoords`, `H2_real_eq`.
- `\label{H=sumH}`, `\label{cond_Sigmadk}` (§1.2, lines 192–212): `mu`, `H2`,
  `HStar`, `sigmaIndexSet`, `sigmaSum`.
- `Remark \ref{rem:1kd}` (§1.2, lines 214–221): `sigmaIndexSet_eq_empty_of_two_mul_lt`,
  `sigmaSum_eq_zero_of_two_mul_lt`.
- `\label{eq_conj}` (§1.2, lines 226–230): `isochronicityCoeff`, `IsochronicityConditions`.
- §1.3 Example 1 (`\label{ph}`, lines 257–266): `existsUnique_radialSeries_isIsochronous`.
- §2.1 (lines 293–312): `poissonBracket`, `poissonBracket_jacobi`, `adHam`,
  `comm_adHam_eq_adHam_poissonBracket`.

## Formalization Notes

See `README.md#formalization-notes`: `IsochronicityConditions` sums over `1 ≤ s ≤ 2 * d` as
established in Remark 1.1 (`1 ≤ k ≤ 2d`) rather than `1 ≤ s ≤ d` as printed in `(1.7)`.
-/

public section

namespace Papers.arxiv_2112_15063

open Finset

/-! ### 1. Complex Coordinates `(z, z̄)` and Quadratic Hamiltonian `H₂` -/

/-- Complex coordinates `z = (x + i y) / √2` and `z̄ = (x - i y) / √2` associated to
`(x, y) ∈ ℝ²`. -/
noncomputable def toComplexCoords (p : ℝ × ℝ) : ℂ × ℂ :=
  (((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) / (Real.sqrt 2 : ℝ),
   ((p.1 : ℂ) - Complex.I * (p.2 : ℂ)) / (Real.sqrt 2 : ℝ))

/-- Definitional equation for `toComplexCoords`. -/
theorem toComplexCoords_def (p : ℝ × ℝ) :
    toComplexCoords p =
      (((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) / (Real.sqrt 2 : ℝ),
       ((p.1 : ℂ) - Complex.I * (p.2 : ℂ)) / (Real.sqrt 2 : ℝ)) := by rfl

/-- Inverse complex coordinate map `(z, w) ↦ ((z + w) / √2, (z - w) / (i √2))`. -/
noncomputable def fromComplexCoords (q : ℂ × ℂ) : ℂ × ℂ :=
  ((q.1 + q.2) / (Real.sqrt 2 : ℝ),
   (q.1 - q.2) / (Complex.I * (Real.sqrt 2 : ℝ)))

/-- Definitional equation for `fromComplexCoords`. -/
theorem fromComplexCoords_def (q : ℂ × ℂ) :
    fromComplexCoords q =
      ((q.1 + q.2) / (Real.sqrt 2 : ℝ),
       (q.1 - q.2) / (Complex.I * (Real.sqrt 2 : ℝ))) := by rfl

/-- Left inverse identity `fromComplexCoords (toComplexCoords (x, y)) = (x, y)`. -/
@[simp]
theorem fromComplexCoords_toComplexCoords (p : ℝ × ℝ) :
    fromComplexCoords (toComplexCoords p) = ((p.1 : ℂ), (p.2 : ℂ)) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt zero_le_two
  simp only [fromComplexCoords, toComplexCoords]
  refine Prod.ext ?_ ?_
  · field_simp [hs]; rw [hsq]; ring
  · field_simp [hs, Complex.I_ne_zero]; rw [hsq]; ring

/-- Right inverse identity for `fromComplexCoords`. -/
theorem toComplexCoords_fromComplexCoords (q : ℂ × ℂ) :
    (((fromComplexCoords q).1 + Complex.I * (fromComplexCoords q).2) / (Real.sqrt 2 : ℝ),
     ((fromComplexCoords q).1 - Complex.I * (fromComplexCoords q).2) / (Real.sqrt 2 : ℝ)) = q := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt zero_le_two
  simp only [fromComplexCoords]
  refine Prod.ext ?_ ?_
  · field_simp [hs, Complex.I_ne_zero]; rw [hsq]; ring
  · field_simp [hs, Complex.I_ne_zero]; rw [hsq]; ring

/-- Under `(z, z̄) = toComplexCoords (x, y)`, `π (x ^ 2 + y ^ 2) = 2π z z̄`. -/
theorem H2_real_eq (p : ℝ × ℝ) :
    ((Real.pi * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) * (toComplexCoords p).1 * (toComplexCoords p).2 := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt zero_le_two
  simp only [toComplexCoords]
  push_cast
  field_simp [hs]
  ring_nf
  rw [hsq, Complex.I_sq]
  ring

/-! ### 2. Formal Power Series `ℂ[[z, z̄]]` and Monomials `μ^β` -/

/-- Convert a pair `(β₁, β₂) : ℕ × ℕ` to a two-variable exponent `Fin 2 →₀ ℕ`. -/
noncomputable def toFinsupp (β : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 β.1 + Finsupp.single 1 β.2

/-- Definitional equation for `toFinsupp`. -/
theorem toFinsupp_def (β : ℕ × ℕ) :
    toFinsupp β = Finsupp.single 0 β.1 + Finsupp.single 1 β.2 := by rfl

/-- Zero-th coordinate of `toFinsupp β`. -/
@[simp]
theorem toFinsupp_apply_zero (β : ℕ × ℕ) : toFinsupp β 0 = β.1 := by simp [toFinsupp]

/-- First coordinate of `toFinsupp β`. -/
@[simp]
theorem toFinsupp_apply_one (β : ℕ × ℕ) : toFinsupp β 1 = β.2 := by simp [toFinsupp]

/-- Reconstruction of a two-variable exponent `d : Fin 2 →₀ ℕ` from its coordinates. -/
@[simp]
theorem toFinsupp_of_apply (d : Fin 2 →₀ ℕ) : toFinsupp (d 0, d 1) = d := by
  ext i; fin_cases i <;> simp [toFinsupp]

/-- `toFinsupp` is injective on `ℕ × ℕ`. -/
theorem toFinsupp_injective : Function.Injective toFinsupp := by
  intro α β h
  exact Prod.ext (by simpa using DFunLike.congr_fun h 0) (by simpa using DFunLike.congr_fun h 1)

/-- Additivity of `toFinsupp` under componentwise addition. -/
@[simp]
theorem toFinsupp_add (α β : ℕ × ℕ) :
    toFinsupp (α.1 + β.1, α.2 + β.2) = toFinsupp α + toFinsupp β := by
  ext i; fin_cases i <;> simp [toFinsupp]

/-- The monomial `μ^β = z ^ β.1 * z̄ ^ β.2` in `MvPowerSeries (Fin 2) ℂ`. -/
noncomputable def mu (β : ℕ × ℕ) : MvPowerSeries (Fin 2) ℂ :=
  MvPowerSeries.monomial (toFinsupp β) (1 : ℂ)

/-- Definitional equation for `mu`. -/
theorem mu_def (β : ℕ × ℕ) :
    mu β = MvPowerSeries.monomial (toFinsupp β) (1 : ℂ) := by rfl

/-- Coefficient of `μ^β` at exponent `toFinsupp γ`. -/
@[simp]
theorem coeff_mu (γ β : ℕ × ℕ) :
    MvPowerSeries.coeff (toFinsupp γ) (mu β) = if γ = β then 1 else 0 := by
  simp [mu, MvPowerSeries.coeff_monomial, toFinsupp_injective.eq_iff]

/-- The zero-degree monomial `μ^{(0, 0)}` equals `1`. -/
@[simp]
theorem mu_zero : mu (0, 0) = 1 := by
  ext d; rw [← toFinsupp_of_apply d, coeff_mu]; simp [MvPowerSeries.coeff_one, toFinsupp]

/-- Product of two monomials `μ^α * μ^β = μ^{α + β}`. -/
theorem mu_mul_mu (α β : ℕ × ℕ) : mu α * mu β = mu (α.1 + β.1, α.2 + β.2) := by
  simp [mu, MvPowerSeries.monomial_mul_monomial]

/-- The quadratic normal-form Hamiltonian `H_2 = 2π z z̄` in `ℂ[[z, z̄]]`. -/
noncomputable def H2 : MvPowerSeries (Fin 2) ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) • mu (1, 1)

/-- Definitional equation for `H2`. -/
theorem H2_def : H2 = ((2 * Real.pi : ℝ) : ℂ) • mu (1, 1) := by rfl

/-- The higher-order Taylor perturbation `H_* = ∑_{|β| ≥ 3} H_β μ^β` in `ℂ[[z, z̄]]`. -/
noncomputable def HStar (H : ℕ × ℕ → ℂ) : MvPowerSeries (Fin 2) ℂ :=
  fun d ↦ if 3 ≤ d 0 + d 1 then H (d 0, d 1) else 0

/-- Definitional equation for `HStar`. -/
theorem HStar_def (H : ℕ × ℕ → ℂ) :
    HStar H = fun d ↦ if 3 ≤ d 0 + d 1 then H (d 0, d 1) else 0 := by rfl

/-- Coefficient of `HStar H` at `toFinsupp β`. -/
@[simp]
theorem coeff_HStar (H : ℕ × ℕ → ℂ) (β : ℕ × ℕ) :
    MvPowerSeries.coeff (toFinsupp β) (HStar H) = if 3 ≤ β.1 + β.2 then H β else 0 := by
  rw [MvPowerSeries.coeff_apply]
  simp [HStar]

/-! ### 3. Poisson Bracket and Hamiltonian Operators `adHam F` -/

/-- Formal Poisson bracket `{f, g} = i (∂_{z̄} f ∂_z g - ∂_z f ∂_{z̄} g)` on `ℂ[[z, z̄]]`. -/
noncomputable def poissonBracket (f g : MvPowerSeries (Fin 2) ℂ) : MvPowerSeries (Fin 2) ℂ :=
  Complex.I • (MvPowerSeries.pderiv (1 : Fin 2) f * MvPowerSeries.pderiv (0 : Fin 2) g -
    MvPowerSeries.pderiv (0 : Fin 2) f * MvPowerSeries.pderiv (1 : Fin 2) g)

/-- Definitional equation for `poissonBracket`. -/
theorem poissonBracket_def (f g : MvPowerSeries (Fin 2) ℂ) :
    poissonBracket f g =
      Complex.I • (MvPowerSeries.pderiv (1 : Fin 2) f * MvPowerSeries.pderiv (0 : Fin 2) g -
        MvPowerSeries.pderiv (0 : Fin 2) f * MvPowerSeries.pderiv (1 : Fin 2) g) := by rfl

/-- Skew-symmetry `{f, g} = -{g, f}` of the formal Poisson bracket. -/
theorem poissonBracket_skew (f g : MvPowerSeries (Fin 2) ℂ) :
    poissonBracket f g = -poissonBracket g f := by
  simp only [poissonBracket, ← smul_neg]
  congr 1; ring

/-- Self-bracket `{f, f} = 0`. -/
@[simp]
theorem poissonBracket_self (f : MvPowerSeries (Fin 2) ℂ) : poissonBracket f f = 0 := by
  simp [poissonBracket, mul_comm]

/-- Left additivity of `poissonBracket`. -/
theorem poissonBracket_add_left (f₁ f₂ g : MvPowerSeries (Fin 2) ℂ) :
    poissonBracket (f₁ + f₂) g = poissonBracket f₁ g + poissonBracket f₂ g := by
  simp only [poissonBracket, map_add, MvPowerSeries.smul_eq_C_mul]
  ring

/-- Right additivity of `poissonBracket`. -/
theorem poissonBracket_add_right (f g₁ g₂ : MvPowerSeries (Fin 2) ℂ) :
    poissonBracket f (g₁ + g₂) = poissonBracket f g₁ + poissonBracket f g₂ := by
  simp only [poissonBracket, map_add, MvPowerSeries.smul_eq_C_mul]
  ring

/-- Left `ℂ`-linearity of `poissonBracket`. -/
theorem poissonBracket_smul_left (c : ℂ) (f g : MvPowerSeries (Fin 2) ℂ) :
    poissonBracket (c • f) g = c • poissonBracket f g := by
  simp only [poissonBracket, Derivation.map_smul]
  simp only [MvPowerSeries.smul_eq_C_mul]
  ring

/-- Right `ℂ`-linearity of `poissonBracket`. -/
theorem poissonBracket_smul_right (c : ℂ) (f g : MvPowerSeries (Fin 2) ℂ) :
    poissonBracket f (c • g) = c • poissonBracket f g := by
  simp only [poissonBracket, Derivation.map_smul]
  simp only [MvPowerSeries.smul_eq_C_mul]
  ring

private lemma pderiv_zero_one_comm (f : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries.pderiv (0 : Fin 2) (MvPowerSeries.pderiv (1 : Fin 2) f) =
      MvPowerSeries.pderiv (1 : Fin 2) (MvPowerSeries.pderiv (0 : Fin 2) f) := by
  ext d
  simp only [MvPowerSeries.coeff_pderiv, Finsupp.add_apply,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
  rw [add_right_comm]
  ring

/-- **Jacobi identity** for the formal Poisson bracket on `ℂ[[z, z̄]]`. -/
theorem poissonBracket_jacobi (f g h : MvPowerSeries (Fin 2) ℂ) :
    poissonBracket f (poissonBracket g h) + poissonBracket g (poissonBracket h f) +
      poissonBracket h (poissonBracket f g) = 0 := by
  simp only [poissonBracket, Derivation.map_smul, map_sub, Derivation.leibniz, smul_eq_mul,
    pderiv_zero_one_comm]
  simp only [MvPowerSeries.smul_eq_C_mul]
  ring

/-- The Hamiltonian derivation `adHam F : φ ↦ {F, φ}` on `ℂ[[z, z̄]]`. -/
noncomputable def adHam (F : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries (Fin 2) ℂ →ₗ[ℂ] MvPowerSeries (Fin 2) ℂ where
  toFun := poissonBracket F
  map_add' := poissonBracket_add_right F
  map_smul' c φ := poissonBracket_smul_right c F φ

/-- Application of `adHam F` to a power series `φ`. -/
@[simp, grind =]
theorem adHam_apply (F φ : MvPowerSeries (Fin 2) ℂ) : adHam F φ = poissonBracket F φ := by rfl

/-- Additivity of `adHam` in the Hamiltonian. -/
theorem adHam_add (F₁ F₂ : MvPowerSeries (Fin 2) ℂ) :
    adHam (F₁ + F₂) = adHam F₁ + adHam F₂ :=
  LinearMap.ext fun φ ↦ poissonBracket_add_left F₁ F₂ φ

/-- Scalar linearity of `adHam` in the Hamiltonian. -/
theorem adHam_smul (c : ℂ) (F : MvPowerSeries (Fin 2) ℂ) :
    adHam (c • F) = c • adHam F :=
  LinearMap.ext fun φ ↦ poissonBracket_smul_left c F φ

/-- Commutator identity `[adHam F', adHam F''] = adHam {F', F''}`. -/
theorem comm_adHam_eq_adHam_poissonBracket (F' F'' : MvPowerSeries (Fin 2) ℂ) :
    adHam F' * adHam F'' - adHam F'' * adHam F' = adHam (poissonBracket F' F'') := by
  refine LinearMap.ext fun φ ↦ ?_
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, adHam_apply]
  have hj := poissonBracket_jacobi F' F'' φ
  have hs1 : poissonBracket F'' (poissonBracket φ F') =
      -poissonBracket F'' (poissonBracket F' φ) := by
    rw [poissonBracket_skew φ F', ← neg_one_smul ℂ (poissonBracket F' φ),
      poissonBracket_smul_right (-1 : ℂ), neg_one_smul]
  have hs2 : poissonBracket φ (poissonBracket F' F'') =
      -poissonBracket (poissonBracket F' F'') φ :=
    poissonBracket_skew φ _
  rw [hs1, hs2] at hj
  linear_combination hj

private lemma pderiv_zero_mu (α : ℕ × ℕ) :
    MvPowerSeries.pderiv (0 : Fin 2) (mu α) = (α.1 : ℂ) • mu (α.1 - 1, α.2) := by
  ext d
  have hsum : d + Finsupp.single (0 : Fin 2) 1 = toFinsupp (d 0 + 1, d 1) := by
    ext i; fin_cases i <;> simp [toFinsupp]
  rcases α with ⟨a1, a2⟩
  cases a1 with
  | zero =>
    simp [MvPowerSeries.coeff_pderiv, hsum, coeff_mu]
  | succ n =>
    simp only [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_smul, hsum, coeff_mu]
    rw [← toFinsupp_of_apply d, coeff_mu]
    by_cases h : (d 0, d 1) = (n, a2)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp
    · have h' : (d 0 + 1, d 1) ≠ (n + 1, a2) := by
        intro hc; exact h (Prod.ext (by lia) (Prod.mk.inj hc).2)
      simp [h, h']

private lemma pderiv_one_mu (α : ℕ × ℕ) :
    MvPowerSeries.pderiv (1 : Fin 2) (mu α) = (α.2 : ℂ) • mu (α.1, α.2 - 1) := by
  ext d
  have hsum : d + Finsupp.single (1 : Fin 2) 1 = toFinsupp (d 0, d 1 + 1) := by
    ext i; fin_cases i <;> simp [toFinsupp]
  rcases α with ⟨a1, a2⟩
  cases a2 with
  | zero =>
    simp [MvPowerSeries.coeff_pderiv, hsum, coeff_mu]
  | succ n =>
    simp only [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_smul, hsum, coeff_mu]
    rw [← toFinsupp_of_apply d, coeff_mu]
    by_cases h : (d 0, d 1) = (a1, n)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp
    · have h' : (d 0, d 1 + 1) ≠ (a1, n + 1) := by
        intro hc; exact h (Prod.ext (Prod.mk.inj hc).1 (by lia))
      simp [h, h']

/-- Poisson bracket of two monomials `μ^α` and `μ^β`. -/
theorem poissonBracket_mu (α β : ℕ × ℕ) :
    poissonBracket (mu α) (mu β) =
      (Complex.I * ((α.2 : ℂ) * (β.1 : ℂ) - (α.1 : ℂ) * (β.2 : ℂ))) •
        mu (α.1 + β.1 - 1, α.2 + β.2 - 1) := by
  simp only [poissonBracket, pderiv_zero_mu, pderiv_one_mu, smul_mul_smul_comm, mu_mul_mu]
  have ht1 : ((α.2 : ℂ) * (β.1 : ℂ)) • mu (α.1 + (β.1 - 1), α.2 - 1 + β.2) =
      ((α.2 : ℂ) * (β.1 : ℂ)) • mu (α.1 + β.1 - 1, α.2 + β.2 - 1) := by
    rcases α with ⟨a1, a2⟩; rcases β with ⟨b1, b2⟩
    cases a2 <;> cases b1 <;> simp [Nat.add_sub_assoc, Nat.sub_add_comm]
  have ht2 : ((α.1 : ℂ) * (β.2 : ℂ)) • mu (α.1 - 1 + β.1, α.2 + (β.2 - 1)) =
      ((α.1 : ℂ) * (β.2 : ℂ)) • mu (α.1 + β.1 - 1, α.2 + β.2 - 1) := by
    rcases α with ⟨a1, a2⟩; rcases β with ⟨b1, b2⟩
    cases a1 <;> cases b2 <;> simp [Nat.add_sub_assoc, Nat.sub_add_comm]
  rw [ht1, ht2, ← sub_smul, smul_smul]

/-- Eigenvalue `λ_β = 2π i (β₁ - β₂)` of `adHam H_2` on `μ^β`. -/
noncomputable def eigenvalue (β : ℕ × ℕ) : ℂ :=
  Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((β.1 : ℂ) - (β.2 : ℂ))

/-- Definitional equation for `eigenvalue`. -/
theorem eigenvalue_def (β : ℕ × ℕ) :
    eigenvalue β = Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((β.1 : ℂ) - (β.2 : ℂ)) := by rfl

/-- Evaluation formula for `eigenvalue`. -/
@[simp, grind =]
theorem eigenvalue_apply (β : ℕ × ℕ) :
    eigenvalue β = Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((β.1 : ℂ) - (β.2 : ℂ)) := by rfl

/-- `adHam H_2 (μ^γ) = λ_γ μ^γ`. -/
theorem adHam_H2_apply_mu (γ : ℕ × ℕ) : adHam H2 (mu γ) = eigenvalue γ • mu γ := by
  simp only [H2, adHam_apply, poissonBracket_smul_left, poissonBracket_mu, smul_smul, eigenvalue]
  have h1 : 1 + γ.1 - 1 = γ.1 := by lia
  have h2 : 1 + γ.2 - 1 = γ.2 := by lia
  rw [h1, h2]
  congr 1; push_cast; ring

/-- Adjoint eigenvalue relation `[adHam H_2, adHam (μ^β)] = λ_β adHam (μ^β)`. -/
theorem comm_adHam_H2_adHam_mu (β : ℕ × ℕ) :
    adHam H2 * adHam (mu β) - adHam (mu β) * adHam H2 = eigenvalue β • adHam (mu β) := by
  rw [comm_adHam_eq_adHam_poissonBracket, ← adHam_apply, adHam_H2_apply_mu, adHam_smul]

/-! ### 4. Taylor-Monomial Sums `Σ^d_k`, Summation Bound `1 ≤ k ≤ 2d`, and Radial Uniqueness -/

/-- Finite index set of `k`-tuples `(β^{(1)}, …, β^{(k)})` with `|β^{(j)}| ≥ 3` and
`∑ j, β^{(j)} = (d + k, d + k)`. -/
def sigmaIndexSet (d k : ℕ) : Finset (Fin k → ℕ × ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic (d + k) ×ˢ Finset.Iic (d + k)).filter
    fun β ↦ (∀ j, 3 ≤ (β j).1 + (β j).2) ∧
      (∑ j, (β j).1) = d + k ∧ (∑ j, (β j).2) = d + k

/-- Membership characterization for `sigmaIndexSet`. -/
@[simp, grind =]
theorem mem_sigmaIndexSet_iff {d k : ℕ} {β : Fin k → ℕ × ℕ} :
    β ∈ sigmaIndexSet d k ↔
      (∀ j, 3 ≤ (β j).1 + (β j).2) ∧
        (∑ j, (β j).1) = d + k ∧ (∑ j, (β j).2) = d + k := by
  simp only [sigmaIndexSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_product,
    Finset.mem_Iic, and_iff_right_iff_imp]
  rintro ⟨_, h1, h2⟩ j
  exact ⟨h1 ▸ Finset.single_le_sum (f := fun i ↦ (β i).1)
      (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ j),
    h2 ▸ Finset.single_le_sum (f := fun i ↦ (β i).2)
      (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ j)⟩

/-- **Degree bound (`1 ≤ k ≤ 2d`).** If `2 * d < k`, then the summation domain of `Σ^d_k` is
empty. -/
theorem sigmaIndexSet_eq_empty_of_two_mul_lt {d k : ℕ} (hk : 2 * d < k) :
    sigmaIndexSet d k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro β hβ
  obtain ⟨h3, h1, h2⟩ := mem_sigmaIndexSet_iff.mp hβ
  have hsum3 : 3 * k ≤ ∑ j : Fin k, ((β j).1 + (β j).2) := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ h3 j
    simpa [mul_comm] using h
  rw [Finset.sum_add_distrib, h1, h2] at hsum3
  lia

/-- For `d ≥ 1` and `k = 0`, the summation domain of `Σ^d_0` is empty. -/
theorem sigmaIndexSet_eq_empty_of_zero {d : ℕ} (hd : 1 ≤ d) : sigmaIndexSet d 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro β hβ
  obtain ⟨_, h1, _⟩ := mem_sigmaIndexSet_iff.mp hβ
  simp at h1; lia

/-- Taylor-monomial sum `Σ^d_k = (2π)^{-k} ∑_{β ∈ sigmaIndexSet d k} ∏ j, H_{β^{(j)}}`. -/
noncomputable def sigmaSum (H : ℕ × ℕ → ℂ) (d k : ℕ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ k * ∑ β ∈ sigmaIndexSet d k, ∏ j, H (β j)

/-- Definitional equation for `sigmaSum`. -/
theorem sigmaSum_def (H : ℕ × ℕ → ℂ) (d k : ℕ) :
    sigmaSum H d k =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ k * ∑ β ∈ sigmaIndexSet d k, ∏ j, H (β j) := by rfl

/-- Evaluation formula for `sigmaSum`. -/
@[simp, grind =]
theorem sigmaSum_apply (H : ℕ × ℕ → ℂ) (d k : ℕ) :
    sigmaSum H d k =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ k * ∑ β ∈ sigmaIndexSet d k, ∏ j, H (β j) := by rfl

/-- **Vanishing of `Σ^d_k` for `k > 2d`.** `sigmaSum H d k = 0` whenever `2 * d < k`. -/
theorem sigmaSum_eq_zero_of_two_mul_lt (H : ℕ × ℕ → ℂ) {d k : ℕ} (hk : 2 * d < k) :
    sigmaSum H d k = 0 := by
  simp [sigmaSum, sigmaIndexSet_eq_empty_of_two_mul_lt hk]

/-- Vanishing `Σ^d_0 = 0` for `d ≥ 1`. -/
theorem sigmaSum_zero_of_one_le (H : ℕ × ℕ → ℂ) {d : ℕ} (hd : 1 ≤ d) : sigmaSum H d 0 = 0 := by
  simp [sigmaSum, sigmaIndexSet_eq_empty_of_zero hd]

/-- Binomial-type rational weight `(-1)^{s-1} (d + s)! / (s! (d + 1)!)` in the algebraic
isochronicity conditions. -/
noncomputable def isochronicityCoeff (d s : ℕ) : ℂ :=
  ((-1 : ℂ) ^ (s - 1)) * ((Nat.factorial (d + s) : ℕ) : ℂ) /
    (((Nat.factorial s * Nat.factorial (d + 1) : ℕ) : ℂ))

/-- Definitional equation for `isochronicityCoeff`. -/
theorem isochronicityCoeff_def (d s : ℕ) :
    isochronicityCoeff d s =
      ((-1 : ℂ) ^ (s - 1)) * ((Nat.factorial (d + s) : ℕ) : ℂ) /
        (((Nat.factorial s * Nat.factorial (d + 1) : ℕ) : ℂ)) := by rfl

/-- Evaluation formula for `isochronicityCoeff`. -/
@[simp, grind =]
theorem isochronicityCoeff_apply (d s : ℕ) :
    isochronicityCoeff d s =
      ((-1 : ℂ) ^ (s - 1)) * ((Nat.factorial (d + s) : ℕ) : ℂ) /
        (((Nat.factorial s * Nat.factorial (d + 1) : ℕ) : ℂ)) := by rfl

/-- Infinite system of algebraic isochronicity equations
`∑_{s=1}^{2d} (-1)^{s-1} (d + s)! / (s! (d + 1)!) Σ^d_s = 0` for all `d ≥ 1`. -/
def IsochronicityConditions (H : ℕ × ℕ → ℂ) : Prop :=
  ∀ d ≥ 1, ∑ s ∈ Finset.Icc 1 (2 * d), isochronicityCoeff d s * sigmaSum H d s = 0

/-- Definitional equation for `IsochronicityConditions`. -/
theorem isochronicityConditions_def (H : ℕ × ℕ → ℂ) :
    IsochronicityConditions H =
      (∀ d ≥ 1, ∑ s ∈ Finset.Icc 1 (2 * d), isochronicityCoeff d s * sigmaSum H d s = 0) := by
  rfl

/-- Characterization of `IsochronicityConditions`. -/
@[simp, grind =]
theorem isochronicityConditions_iff {H : ℕ × ℕ → ℂ} :
    IsochronicityConditions H ↔
      ∀ d ≥ 1, ∑ s ∈ Finset.Icc 1 (2 * d), isochronicityCoeff d s * sigmaSum H d s = 0 := by
  exact Iff.rfl

/-- Taylor coefficient family for a quartic non-radial perturbation plus a radial series:
`H = 2π z z̄ + a z^4 + b z^3 z̄ + b̄ z z̄^3 + ā z̄^4 + ∑_{j ≥ 3} φ_j (z z̄)^j`. -/
def quarticRadialCoeff (a b : ℂ) (φ : ℕ → ℂ) (β : ℕ × ℕ) : ℂ :=
  if β = (4, 0) then a
  else if β = (3, 1) then b
  else if β = (1, 3) then star b
  else if β = (0, 4) then star a
  else if β.1 = β.2 ∧ 3 ≤ β.1 then φ β.1
  else 0

/-- Definitional equation for `quarticRadialCoeff`. -/
theorem quarticRadialCoeff_def (a b : ℂ) (φ : ℕ → ℂ) (β : ℕ × ℕ) :
    quarticRadialCoeff a b φ β =
      if β = (4, 0) then a
      else if β = (3, 1) then b
      else if β = (1, 3) then star b
      else if β = (0, 4) then star a
      else if β.1 = β.2 ∧ 3 ≤ β.1 then φ β.1
      else 0 := by rfl

private lemma quarticRadialCoeff_ne_zero_deg {a b : ℂ} {φ : ℕ → ℂ} {β : ℕ × ℕ}
    (h : quarticRadialCoeff a b φ β ≠ 0) :
    4 ≤ β.1 + β.2 ∧ (β.1 = β.2 → 3 ≤ β.1 ∧ β.1 + β.2 = 2 * β.1) := by
  unfold quarticRadialCoeff at h
  split_ifs at h with h1 h2 h3 h4 h5
  · subst h1; lia
  · subst h2; lia
  · subst h3; lia
  · subst h4; lia
  · obtain ⟨heq, h3⟩ := h5; lia
  · exact absurd rfl h

private lemma sigmaSum_quarticRadial_one_eq_zero (a b : ℂ) (φ : ℕ → ℂ) (s : ℕ) :
    sigmaSum (quarticRadialCoeff a b φ) 1 s = 0 := by
  unfold sigmaSum
  suffices hsum : ∑ β ∈ sigmaIndexSet 1 s, ∏ j, quarticRadialCoeff a b φ (β j) = 0 by simp [hsum]
  apply Finset.sum_eq_zero
  intro β hβ
  obtain ⟨_, h1, h2⟩ := mem_sigmaIndexSet_iff.mp hβ
  by_cases hs : s = 0
  · subst hs; simp at h1
  · by_cases hzero : ∃ j, quarticRadialCoeff a b φ (β j) = 0
    · obtain ⟨j, hj⟩ := hzero; exact Finset.prod_eq_zero (Finset.mem_univ j) hj
    · push Not at hzero
      by_cases hs1 : s = 1
      · subst hs1
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h1 h2
        have hdiag := (quarticRadialCoeff_ne_zero_deg (hzero 0)).2 (by lia)
        lia
      · have hdeg4 : 4 * s ≤ ∑ j : Fin s, ((β j).1 + (β j).2) := by
          have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
            (quarticRadialCoeff_ne_zero_deg (hzero j)).1
          simpa [mul_comm] using h
        rw [Finset.sum_add_distrib, h1, h2] at hdeg4
        lia

private lemma sigmaSum_quarticRadial_one_of_two_le (a b : ℂ) (φ : ℕ → ℂ) {d : ℕ} (hd : 2 ≤ d) :
    sigmaSum (quarticRadialCoeff a b φ) d 1 = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * φ (d + 1) := by
  unfold sigmaSum
  have hset : sigmaIndexSet d 1 = {fun _ : Fin 1 ↦ (d + 1, d + 1)} := by
    ext β
    rw [mem_sigmaIndexSet_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h1, h2⟩
      funext j; fin_cases j
      rw [Fin.sum_univ_one] at h1 h2
      exact Prod.ext h1 h2
    · rintro rfl
      refine ⟨fun j ↦ ?_, by simp, by simp⟩
      fin_cases j; simp; lia
  rw [hset, Finset.sum_singleton, pow_one, Fintype.prod_unique]
  have hc : quarticRadialCoeff a b φ (d + 1, d + 1) = φ (d + 1) := by
    simp [quarticRadialCoeff_def, show d ≠ 0 by lia, show 3 ≤ d + 1 by lia]
  simp [hc]

private lemma sigmaSum_quarticRadial_congr_of_two_le (a b : ℂ) {φ₁ φ₂ : ℕ → ℂ} {d s : ℕ}
    (hs : 2 ≤ s) (hφ : ∀ m ≤ d, φ₁ m = φ₂ m) :
    sigmaSum (quarticRadialCoeff a b φ₁) d s = sigmaSum (quarticRadialCoeff a b φ₂) d s := by
  unfold sigmaSum
  congr 1
  apply Finset.sum_congr rfl
  intro β hβ
  obtain ⟨_, h1, h2⟩ := mem_sigmaIndexSet_iff.mp hβ
  by_cases hzero : ∃ j, quarticRadialCoeff a b φ₁ (β j) = 0 ∧
      ¬ ((β j).1 = (β j).2 ∧ 3 ≤ (β j).1 ∧ d < (β j).1)
  · obtain ⟨j₀, hzj, _⟩ := hzero
    have hzj2 : quarticRadialCoeff a b φ₂ (β j₀) = 0 := by
      unfold quarticRadialCoeff at hzj ⊢
      split_ifs at hzj ⊢ with c1 c2 c3 c4 c5
      · exact hzj
      · exact hzj
      · exact hzj
      · exact hzj
      · obtain ⟨heq, h3⟩ := c5
        have hm : (β j₀).1 ≤ d := by lia
        rw [← hφ (β j₀).1 hm, hzj]
      · rfl
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hzj,
      Finset.prod_eq_zero (Finset.mem_univ j₀) hzj2]
  · push Not at hzero
    apply Finset.prod_congr rfl
    intro j _
    unfold quarticRadialCoeff
    split_ifs with c1 c2 c3 c4 c5
    · rfl
    · rfl
    · rfl
    · rfl
    · apply hφ
      obtain ⟨heq, _⟩ := c5
      by_contra! hd_lt
      have hdeg4 : ∀ i : Fin s, 4 ≤ (β i).1 + (β i).2 := fun i ↦ by
        by_cases hzi : quarticRadialCoeff a b φ₁ (β i) = 0
        · obtain ⟨heqi, h3i, hdi⟩ := hzero i hzi; lia
        · exact (quarticRadialCoeff_ne_zero_deg hzi).1
      have hsum_other : 4 * (s - 1) ≤ ∑ i ∈ Finset.univ.erase j, ((β i).1 + (β i).2) := by
        calc
          4 * (s - 1) = ∑ _ ∈ Finset.univ.erase j, 4 := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ j), mul_comm]
          _ ≤ ∑ i ∈ Finset.univ.erase j, ((β i).1 + (β i).2) :=
            Finset.sum_le_sum fun i _ ↦ hdeg4 i
      have htot : ((β j).1 + (β j).2) + ∑ i ∈ Finset.univ.erase j, ((β i).1 + (β i).2) =
          2 * (d + s) := by
        rw [Finset.add_sum_erase Finset.univ (fun i ↦ (β i).1 + (β i).2) (Finset.mem_univ j),
          Finset.sum_add_distrib, h1, h2]
        lia
      lia
    · rfl

/-- Recursive radial Taylor sequence `φ_j` (`j ≥ 3`) solving the isochronicity conditions for a
quartic perturbation. -/
noncomputable def quarticRadialSeq (a b : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | n + 3 =>
    -((2 * Real.pi : ℝ) : ℂ) *
      ∑ s ∈ Finset.Icc 2 (2 * (n + 2)),
        isochronicityCoeff (n + 2) s *
          sigmaSum (quarticRadialCoeff a b
            (fun m ↦ if _ : m < n + 3 then quarticRadialSeq a b m else 0)) (n + 2) s
termination_by k => k

private lemma quarticRadialSeq_zero (a b : ℂ) : quarticRadialSeq a b 0 = 0 := by
  rw [quarticRadialSeq]

private lemma quarticRadialSeq_one (a b : ℂ) : quarticRadialSeq a b 1 = 0 := by
  rw [quarticRadialSeq]

private lemma quarticRadialSeq_two (a b : ℂ) : quarticRadialSeq a b 2 = 0 := by
  rw [quarticRadialSeq]

private lemma quarticRadialSeq_succ_three (a b : ℂ) (n : ℕ) :
    quarticRadialSeq a b (n + 3) =
      -((2 * Real.pi : ℝ) : ℂ) *
        ∑ s ∈ Finset.Icc 2 (2 * (n + 2)),
          isochronicityCoeff (n + 2) s *
            sigmaSum (quarticRadialCoeff a b (quarticRadialSeq a b)) (n + 2) s := by
  rw [quarticRadialSeq]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  congr 1
  exact sigmaSum_quarticRadial_congr_of_two_le a b (Finset.mem_Icc.mp hs).1
    fun m hm ↦ by split_ifs <;> first | rfl | lia

/-- **Uniqueness of the formal radial compensating series.** For any complex parameters `a, b : ℂ`,
there exists a unique formal radial sequence `φ : ℕ → ℂ` supported on `j ≥ 3` such that the
Hamiltonian `2π z z̄ + a z^4 + b z^3 z̄ + b̄ z z̄^3 + ā z̄^4 + ∑_{j ≥ 3} φ_j (z z̄)^j` satisfies
all algebraic isochronicity conditions. -/
theorem existsUnique_radialSeries_isIsochronous (a b : ℂ) :
    ∃! φ : ℕ → ℂ, (∀ j < 3, φ j = 0) ∧ IsochronicityConditions (quarticRadialCoeff a b φ) := by
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hcoeff1 : ∀ d ≥ 1, isochronicityCoeff d 1 = 1 := fun d _ ↦ by
    unfold isochronicityCoeff
    have hd : ((Nat.factorial (d + 1) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp [hd]
  refine ⟨quarticRadialSeq a b, ⟨fun j hj ↦ ?_, fun d hd ↦ ?_⟩, fun ψ ⟨hψ0, hψeq⟩ ↦ ?_⟩
  · interval_cases j
    · exact quarticRadialSeq_zero a b
    · exact quarticRadialSeq_one a b
    · exact quarticRadialSeq_two a b
  · by_cases hd1 : d = 1
    · subst hd1
      apply Finset.sum_eq_zero; intro s _
      rw [sigmaSum_quarticRadial_one_eq_zero, mul_zero]
    · have hd2 : 2 ≤ d := by lia
      obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by lia⟩
      have hsplit : Finset.Icc 1 (2 * (n + 2)) = insert 1 (Finset.Icc 2 (2 * (n + 2))) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
      rw [hsplit, Finset.sum_insert (by simp), hcoeff1 (n + 2) (by lia), one_mul,
        sigmaSum_quarticRadial_one_of_two_le a b (quarticRadialSeq a b) hd2,
        show n + 2 + 1 = n + 3 by lia, quarticRadialSeq_succ_three]
      field_simp [hpi]
      ring
  · ext j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases hj3 : j < 3
      · rw [hψ0 j hj3]
        interval_cases j
        · exact (quarticRadialSeq_zero a b).symm
        · exact (quarticRadialSeq_one a b).symm
        · exact (quarticRadialSeq_two a b).symm
      · obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by lia⟩
        have hd2 : 2 ≤ n + 2 := by lia
        have heq := hψeq (n + 2) (by lia)
        have hsplit : Finset.Icc 1 (2 * (n + 2)) = insert 1 (Finset.Icc 2 (2 * (n + 2))) := by
          ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
        rw [hsplit, Finset.sum_insert (by simp), hcoeff1 (n + 2) (by lia), one_mul,
          sigmaSum_quarticRadial_one_of_two_le a b ψ hd2, show n + 2 + 1 = n + 3 by lia] at heq
        have hsum_eq : ∑ s ∈ Finset.Icc 2 (2 * (n + 2)),
            isochronicityCoeff (n + 2) s * sigmaSum (quarticRadialCoeff a b ψ) (n + 2) s =
            ∑ s ∈ Finset.Icc 2 (2 * (n + 2)),
              isochronicityCoeff (n + 2) s *
                sigmaSum (quarticRadialCoeff a b (quarticRadialSeq a b)) (n + 2) s := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [sigmaSum_quarticRadial_congr_of_two_le a b (Finset.mem_Icc.mp hs).1
            fun m hm ↦ ih m (by lia)]
        rw [hsum_eq] at heq
        rw [quarticRadialSeq_succ_three]
        have hmul : ψ (n + 3) + ((2 * Real.pi : ℝ) : ℂ) *
            ∑ s ∈ Finset.Icc 2 (2 * (n + 2)),
              isochronicityCoeff (n + 2) s *
                sigmaSum (quarticRadialCoeff a b (quarticRadialSeq a b)) (n + 2) s = 0 := by
          have hmul0 := congrArg (((2 * Real.pi : ℝ) : ℂ) * ·) heq
          rw [mul_zero, mul_add, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul] at hmul0
          exact hmul0
        rw [eq_neg_of_add_eq_zero_left hmul, neg_mul]

end Papers.arxiv_2112_15063
