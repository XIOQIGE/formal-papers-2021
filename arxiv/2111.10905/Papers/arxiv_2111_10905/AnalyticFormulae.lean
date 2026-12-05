module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew N. W. Hone, "Casting light on shadow
   Somos sequences", arXiv:2111.10905, https://arxiv.org/abs/2111.10905, DOI:
   https://doi.org/10.1017/s0017089522000167. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.WeierstrassSigma
public import PaperLib.Analysis.SpecialFunctions.WeierstrassSigmaDependence
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2111_10905.Defs

import PaperLib.Analysis.SpecialFunctions.WeierstrassHalfPeriod
import PaperLib.Analysis.SpecialFunctions.WeierstrassZetaAddition
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

/-!
# Analytic Formulae for Somos-4 and Dual Somos-4 Sequences

Formalizes Section 2 and `eq (abjsys)` of `main.tex`
(`arXiv:2111.10905`): Weierstrass sigma solutions of Somos-4 and dual Somos-4 recurrences,
singular-fiber limits, and the even/odd logarithmic-derivative expansion.

## Main declarations

- `sigmaSeq`, `sigma_formula_isSomos4`, `trig_sigma_formula_isSomos4`,
  `rat_sigma_formula_isSomos4`
- `somos4_ab_eq_weierstrassP`, `weierstrass_g2_g3_eq`, `somos4Invariant_sigmaSeq`,
  `sigma_formula_of_somos4`
- `dualEval₃`, `dualEval₄`, `dualWeierstrassSigma`, `dualSigmaSeq`,
  `dual_sigma_formula_isDualSomos4`, `dual_sigma_formula_even_odd`

## Source correspondence

Theorem `\label{sigma}` (`eq (sig)`), `eq (ab)`, `eq (g23)`, `eq (abjsys)`, singular-fiber limits
(`main.tex:398-399`), and Proposition `\label{anal}` (`eq (Xsig)`, `eq (xyan)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_10905

noncomputable section

open Complex Filter Topology WeierstrassCurve
open scoped PeriodPair

/-! ### General Riemann-Addition Somos-4 Helpers and Uniqueness -/

private lemma natAbs_sq_cast (n : ℤ) : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
  rw [Nat.cast_pow, Int.natAbs_sq]

private lemma isSomos4_of_riemann_addition (f : ℂ → ℂ)
    (hriem : ∀ u v w z : ℂ,
      f (u + v) * f (u - v) * f (w + z) * f (w - z) -
        f (u + w) * f (u - w) * f (v + z) * f (v - z) +
        f (u + z) * f (u - z) * f (v + w) * f (v - w) = 0)
    (A B : ℂ) (hB : B ≠ 0) (z₀ z : ℂ) (hfz : f z ≠ 0) :
    IsSomos4 (f (2 * z) ^ 2 / f z ^ 8) (-(f (3 * z) / f z ^ 9))
      (fun n : ℤ ↦ A * B ^ n * f (z₀ + (n : ℂ) * z) / f z ^ (n.natAbs ^ 2)) := by
  rw [isSomos4_def]; intro n
  have h := hriem (z₀ + ((n + 2 : ℤ) : ℂ) * z) (2 * z) z 0
  rw [show z₀ + ((n + 2 : ℤ) : ℂ) * z + 2 * z = z₀ + ((n + 4 : ℤ) : ℂ) * z by push_cast; ring,
    show z₀ + ((n + 2 : ℤ) : ℂ) * z - 2 * z = z₀ + (n : ℂ) * z by push_cast; ring,
    show z₀ + ((n + 2 : ℤ) : ℂ) * z + z = z₀ + ((n + 3 : ℤ) : ℂ) * z by push_cast; ring,
    show z₀ + ((n + 2 : ℤ) : ℂ) * z - z = z₀ + ((n + 1 : ℤ) : ℂ) * z by push_cast; ring,
    show 2 * z + z = 3 * z by ring, show 2 * z - z = z by ring] at h
  simp only [add_zero, sub_zero] at h
  simp only [show ∀ k : ℤ, f z ^ (k.natAbs ^ 2) = f z ^ (k ^ 2) from
    fun k ↦ by rw [← zpow_natCast, natAbs_sq_cast]]
  let fn (k : ℤ) : ℂ := f (z₀ + (k : ℂ) * z)
  let x (k : ℤ) : ℂ := A * B ^ k * fn k / f z ^ (k ^ 2)
  change x (n + 4) * x n =
    (f (2 * z) ^ 2 / f z ^ 8) * x (n + 3) * x (n + 1) + -(f (3 * z) / f z ^ 9) * x (n + 2) ^ 2
  set N := 2 * n ^ 2 + 8 * n + 18
  have hBe (j k : ℤ) (hjk : j + k = 2 * n + 4) : B ^ j * B ^ k = B ^ (2 * n + 4) := by
    rw [← zpow_add₀ hB, hjk]
  have hf1 : f z ^ ((n + 4) ^ 2) * f z ^ (n ^ 2) * f z ^ 2 = f z ^ N := by
    rw [← zpow_natCast (f z) 2, ← zpow_add₀ hfz, ← zpow_add₀ hfz]; congr 1; ring
  have hf2 : f z ^ 8 * (f z ^ ((n + 3) ^ 2) * f z ^ ((n + 1) ^ 2)) = f z ^ N := by
    rw [← zpow_natCast (f z) 8, ← zpow_add₀ hfz, ← zpow_add₀ hfz]; congr 1; ring
  have hf3 : f z ^ 9 * (f z ^ ((n + 2) ^ 2)) ^ 2 * f z = f z ^ N := by
    rw [show f z ^ 9 * (f z ^ ((n + 2) ^ 2)) ^ 2 * f z =
        f z ^ (10 : ℕ) * f z ^ ((n + 2) ^ 2) * f z ^ ((n + 2) ^ 2) by ring,
      ← zpow_natCast (f z) 10, ← zpow_add₀ hfz, ← zpow_add₀ hfz]; congr 1; ring
  apply mul_right_cancel₀ (zpow_ne_zero N hfz)
  rw [add_mul,
    show x (n + 4) * x n * f z ^ N = A ^ 2 * B ^ (2 * n + 4) * (fn (n + 4) * fn n * f z ^ 2)
      from by dsimp only [x]; rw [← hf1, ← hBe (n + 4) n (by ring)]
              field_simp [hfz, zpow_ne_zero _ hfz],
    show (f (2 * z) ^ 2 / f z ^ 8) * x (n + 3) * x (n + 1) * f z ^ N =
      A ^ 2 * B ^ (2 * n + 4) * (f (2 * z) ^ 2 * fn (n + 3) * fn (n + 1))
      from by dsimp only [x]; rw [← hf2, ← hBe (n + 3) (n + 1) (by ring)]
              field_simp [hfz, zpow_ne_zero _ hfz],
    show -(f (3 * z) / f z ^ 9) * x (n + 2) ^ 2 * f z ^ N =
      -(A ^ 2 * B ^ (2 * n + 4) * (f (3 * z) * f z * fn (n + 2) ^ 2))
      from by dsimp only [x]
              rw [← hf3, div_pow, mul_pow, mul_pow, sq (B ^ (n + 2)),
                hBe (n + 2) (n + 2) (by ring)]
              field_simp [hfz, zpow_ne_zero _ hfz]]
  dsimp only [fn]; linear_combination (A ^ 2 * B ^ (2 * n + 4)) * h

private lemma isSomos4_eq_fwd {α β : ℂ} {x y : ℤ → ℂ} (hx : IsSomos4 α β x)
    (hy : IsSomos4 α β y) (hne : ∀ n : ℤ, x n ≠ 0) (m : ℤ)
    (h0 : x m = y m) (h1 : x (m + 1) = y (m + 1)) (h2 : x (m + 2) = y (m + 2))
    (h3 : x (m + 3) = y (m + 3)) : ∀ k : ℕ, x (m + k) = y (m + k) := by
  rw [isSomos4_def] at hx hy; intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | _ | k
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · have hk0 := ih k (by omega); have hk1 := ih (k + 1) (by omega)
      have hk2 := ih (k + 2) (by omega); have hk3 := ih (k + 3) (by omega)
      have hc (j : ℕ) : m + ((k + j : ℕ) : ℤ) = (m + k) + j := by push_cast; omega
      rw [hc 4, Nat.cast_ofNat]; rw [hc 3, Nat.cast_ofNat] at hk3
      rw [hc 2, Nat.cast_ofNat] at hk2; rw [hc 1, Nat.cast_one] at hk1
      apply mul_right_cancel₀ (hne (m + k))
      calc x (m + k + 4) * x (m + k)
          = α * x (m + k + 3) * x (m + k + 1) + β * x (m + k + 2) ^ 2 := hx (m + k)
        _ = α * y (m + k + 3) * y (m + k + 1) + β * y (m + k + 2) ^ 2 := by rw [hk3, hk1, hk2]
        _ = y (m + k + 4) * x (m + k) := by rw [← hy (m + k), hk0]

private lemma isSomos4_eq_of_four {α β : ℂ} {x y : ℤ → ℂ} (hx : IsSomos4 α β x)
    (hy : IsSomos4 α β y) (hne : ∀ n : ℤ, x n ≠ 0)
    (hm1 : x (-1) = y (-1)) (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    ∀ n : ℤ, x n = y n := by
  have hfwd := isSomos4_eq_fwd hx hy hne (-1) hm1 (by simpa using h0) (by simpa using h1)
    (by simpa using h2)
  have hbwd := isSomos4_eq_fwd (hx.rev 2) (hy.rev 2) (fun n ↦ hne (2 - n)) 0 h2
    (by simpa using h1) (by simpa using h0) (by simpa using hm1)
  intro n
  by_cases hn : -1 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -1 + k := ⟨(n + 1).toNat, by omega⟩; exact hfwd k
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 2 - (0 + (k : ℤ)) := ⟨(2 - n).toNat, by omega⟩; exact hbwd k

/-! ### Sigma-Function Solution and Singular-Fiber Limits -/

/-- Weierstrass sigma-function sequence
`x_n = A B^n σ_L(z₀ + n z) / σ_L(z)^{n^2}` attached to a period pair `L`. -/
def sigmaSeq (L : PeriodPair) (A B z₀ z : ℂ) (n : ℤ) : ℂ :=
  A * B ^ n * L.weierstrassSigma (z₀ + (n : ℂ) * z) / L.weierstrassSigma z ^ (n.natAbs ^ 2)

/-- Function-level unfolding of `sigmaSeq`. -/
theorem sigmaSeq_def (L : PeriodPair) (A B z₀ z : ℂ) :
    sigmaSeq L A B z₀ z = fun n : ℤ ↦
      A * B ^ n * L.weierstrassSigma (z₀ + (n : ℂ) * z) / L.weierstrassSigma z ^ (n.natAbs ^ 2) :=
  (rfl)

/-- Pointwise evaluation of `sigmaSeq`. -/
@[simp, grind =] theorem sigmaSeq_apply (L : PeriodPair) (A B z₀ z : ℂ) (n : ℤ) :
    sigmaSeq L A B z₀ z n =
      A * B ^ n * L.weierstrassSigma (z₀ + (n : ℂ) * z) / L.weierstrassSigma z ^ (n.natAbs ^ 2) :=
  (rfl)

/-- The Weierstrass sigma sequence `sigmaSeq L A B z₀ z` satisfies `IsSomos4` with parameters
`α = σ_L(2 z)^2 / σ_L(z)^8` and `β = -σ_L(3 z) / σ_L(z)^9` whenever `B ≠ 0` and
`z ∉ L.lattice`. -/
theorem sigma_formula_isSomos4 (L : PeriodPair) (A B : ℂ) (hB : B ≠ 0) (z₀ z : ℂ)
    (hz : z ∉ L.lattice) :
    IsSomos4 (L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8)
      (-(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9)) (sigmaSeq L A B z₀ z) := by
  have hσz : L.weierstrassSigma z ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff z).mp hz
  simpa only [sigmaSeq_def] using
    isSomos4_of_riemann_addition L.weierstrassSigma L.weierstrassSigma_riemann_addition
      A B hB z₀ z hσz

/-- Trigonometric singular-fiber limit (`g₂^3 - 27 g₃^2 = 0`, `g₂ ≠ 0`): the normalized
hyperbolic sine sequence `A B^n (sinh(κ (z₀ + n z)) / κ) / (sinh(κ z) / κ)^{n^2}` solves
`IsSomos4`. -/
theorem trig_sigma_formula_isSomos4 (κ A B : ℂ) (hκ : κ ≠ 0) (hB : B ≠ 0) (z₀ z : ℂ)
    (hz : Complex.sinh (κ * z) ≠ 0) :
    let f : ℂ → ℂ := fun w ↦ Complex.sinh (κ * w) / κ
    IsSomos4 (f (2 * z) ^ 2 / f z ^ 8) (-(f (3 * z) / f z ^ 9))
      (fun n : ℤ ↦ A * B ^ n * f (z₀ + (n : ℂ) * z) / f z ^ (n.natAbs ^ 2)) := by
  intro f
  have hmul (a b : ℂ) : f (a + b) * f (a - b) =
      (Complex.sinh (κ * a) ^ 2 - Complex.sinh (κ * b) ^ 2) / κ ^ 2 := by
    dsimp only [f]
    rw [show κ * (a + b) = κ * a + κ * b by ring, show κ * (a - b) = κ * a - κ * b by ring,
      Complex.sinh_add, Complex.sinh_sub]
    field_simp [hκ]
    linear_combination (Complex.sinh (κ * a) ^ 2) * Complex.cosh_sq (κ * b) -
      (Complex.sinh (κ * b) ^ 2) * Complex.cosh_sq (κ * a)
  refine isSomos4_of_riemann_addition f (fun u v w z' ↦ by
    rw [mul_assoc _ (f (w + z')), mul_assoc _ (f (v + z')), mul_assoc _ (f (v + w)),
      hmul u v, hmul w z', hmul u w, hmul v z', hmul u z', hmul v w]; ring)
    A B hB z₀ z (div_ne_zero hz hκ)

/-- Rational singular-fiber limit (`g₂ = g₃ = 0`): the sequence
`A B^n (z₀ + n z) / z^{n^2}` satisfies `IsSomos4 (4 / z^6) (-3 / z^8)` for `z ≠ 0` and
`B ≠ 0`. -/
theorem rat_sigma_formula_isSomos4 (A B : ℂ) (hB : B ≠ 0) (z₀ z : ℂ) (hz : z ≠ 0) :
    IsSomos4 (4 / z ^ 6) (-(3 / z ^ 8))
      (fun n : ℤ ↦ A * B ^ n * (z₀ + (n : ℂ) * z) / z ^ (n.natAbs ^ 2)) := by
  have h := isSomos4_of_riemann_addition (fun w ↦ w) (fun u v w z' ↦ by ring) A B hB z₀ z hz
  rwa [show (2 * z) ^ 2 / z ^ 8 = 4 / z ^ 6 by field_simp [hz]; ring,
    show -(3 * z / z ^ 9) = -(3 / z ^ 8) by field_simp [hz]] at h

/-! ### Elliptic Curve Parameter Equations and Inverse IVP Theorem -/

/-- The Weierstrass elliptic parameter identities linking `α = σ(2z)^2 / σ(z)^8` and
`β = -σ(3z) / σ(z)^9` to `℘'(z)^2`, `℘(2z) - ℘(z)`, and `℘''(z)`. -/
theorem somos4_ab_eq_weierstrassP (L : PeriodPair) (z : ℂ) (h2z : 2 * z ∉ L.lattice) :
    L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8 = ℘'[L] z ^ 2 ∧
      -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9) /
          (L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8) =
        ℘[L] (2 * z) - ℘[L] z ∧
      deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by
  have hz : z ∉ L.lattice := fun h ↦ h2z (by simpa [two_mul] using L.lattice.add_mem h h)
  refine ⟨?_, (L.weierstrassP_two_mul_sub_weierstrassP_eq_div_pow h2z).symm,
    L.deriv_derivWeierstrassP hz⟩
  rw [L.derivWeierstrassP_eq_neg_weierstrassSigma_two_mul hz]; ring

/-- Expressions for `℘(z)` and the elliptic curve invariants `(g₂, g₃)` in terms of
`(α, β, J = ℘''(z))`. -/
theorem weierstrass_g2_g3_eq (L : PeriodPair) (z : ℂ) (h2z : 2 * z ∉ L.lattice) :
    let α := L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8
    let β := -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9)
    let J := deriv ℘'[L] z
    let lam := (J ^ 2 / 4 - β) / (3 * α)
    ℘[L] z = lam ∧ L.g₂ = 12 * lam ^ 2 - 2 * J ∧ L.g₃ = 4 * lam ^ 3 - L.g₂ * lam - α := by
  intro α β J lam
  have hz : z ∉ L.lattice := fun h ↦ h2z (by simpa [two_mul] using L.lattice.add_mem h h)
  obtain ⟨hα, hβ, hJ⟩ := somos4_ab_eq_weierstrassP L z h2z
  have h℘' : ℘'[L] z ≠ 0 := mt (L.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice hz).mp h2z
  have hα_ne : α ≠ 0 := by dsimp only [α]; rw [hα]; exact pow_ne_zero 2 h℘'
  have h3α : 3 * α ≠ 0 := mul_ne_zero (by norm_num) hα_ne
  have hlam : ℘[L] z = lam := by
    have h : β / α = J ^ 2 / (4 * α) - 3 * ℘[L] z := by
      dsimp only [α, β, J]; rw [hβ, L.weierstrassP_two_mul h2z, ← hJ, hα]; field_simp [h℘']; ring
    dsimp only [lam]; rw [eq_div_iff h3α]; field_simp [hα_ne] at h; linear_combination h / 4
  refine ⟨hlam, by dsimp only [J]; rw [← hlam]; linear_combination 2 * hJ, ?_⟩
  dsimp only [α]; rw [← hlam, hα]; linear_combination L.derivWeierstrassP_sq z hz

private lemma ratioSeq_sigmaSeq (L : PeriodPair) (A B : ℂ) (hA : A ≠ 0) (hB : B ≠ 0)
    (z₀ z : ℂ) (hz : z ∉ L.lattice) {n : ℤ} (hzn : z₀ + (n : ℂ) * z ∉ L.lattice) :
    ratioSeq (sigmaSeq L A B z₀ z) n = ℘[L] z - ℘[L] (z₀ + (n : ℂ) * z) := by
  rw [ratioSeq_def, sigmaSeq_apply, sigmaSeq_apply, sigmaSeq_apply,
    show z₀ + ((n + 1 : ℤ) : ℂ) * z = (z₀ + (n : ℂ) * z) + z by push_cast; ring,
    show z₀ + ((n - 1 : ℤ) : ℂ) * z = (z₀ + (n : ℂ) * z) - z by push_cast; ring,
    show ℘[L] z - ℘[L] (z₀ + (n : ℂ) * z) = -(℘[L] (z₀ + (n : ℂ) * z) - ℘[L] z) by ring,
    L.weierstrassP_sub_eq_weierstrassSigma hzn hz]
  set σ := L.weierstrassSigma
  have hσz : σ z ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff z).mp hz
  have hσn : σ (z₀ + (n : ℂ) * z) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hzn
  simp only [show ∀ k : ℤ, σ z ^ (k.natAbs ^ 2) = σ z ^ (k ^ 2)
    from fun k ↦ by rw [← zpow_natCast, natAbs_sq_cast]]
  have hBmul : B ^ (n + 1) * B ^ (n - 1) = (B ^ n) ^ 2 := by
    rw [sq, ← zpow_add₀ hB, ← zpow_add₀ hB]; congr 1; ring
  have hsmul : σ z ^ ((n + 1) ^ 2) * σ z ^ ((n - 1) ^ 2) = (σ z ^ (n ^ 2)) ^ 2 * σ z ^ 2 := by
    rw [sq (σ z ^ (n ^ 2)), ← zpow_natCast (σ z) 2, ← zpow_add₀ hσz, ← zpow_add₀ hσz,
      ← zpow_add₀ hσz]; congr 1; ring
  set sp := σ (z₀ + (n : ℂ) * z + z); set sm := σ (z₀ + (n : ℂ) * z - z)
  set sn := σ (z₀ + (n : ℂ) * z)
  rw [show (A * B ^ (n + 1) * sp / σ z ^ ((n + 1) ^ 2)) *
        (A * B ^ (n - 1) * sm / σ z ^ ((n - 1) ^ 2)) / (A * B ^ n * sn / σ z ^ (n ^ 2)) ^ 2 =
      (A ^ 2 * (B ^ (n + 1) * B ^ (n - 1)) * (sp * sm) * (σ z ^ (n ^ 2)) ^ 2) /
      ((A ^ 2 * (B ^ n) ^ 2 * sn ^ 2) * (σ z ^ ((n + 1) ^ 2) * σ z ^ ((n - 1) ^ 2))) by
      simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_pow, mul_pow]; ring, hBmul, hsmul]
  field_simp [hA, zpow_ne_zero _ hB, hσz, hσn, zpow_ne_zero _ hσz]

private lemma qrt_polynomial_relation {p α β J d₀ d₁ v q : ℂ}
    (hg : v ^ 2 = 4 * (p - d₀) ^ 3 - (12 * p ^ 2 - 2 * J) * (p - d₀) -
      (4 * p ^ 3 - (12 * p ^ 2 - 2 * J) * p - α))
    (hq : q ^ 2 = α) (hlam : 3 * α * p = J ^ 2 / 4 - β) :
    let A := (v ^ 2 + q ^ 2) + 4 * d₀ ^ 2 * (d₀ + d₁ - 3 * p)
    let B := 2 * v * q
    A ^ 2 - B ^ 2 = 16 * d₀ ^ 2 * (d₁ ^ 2 * d₀ ^ 2 + α * (d₀ + d₁) + β - J * d₀ * d₁) := by
  intro A B
  have hA : A = 2 * α - 2 * J * d₀ + 4 * d₀ ^ 2 * d₁ := by
    dsimp only [A]; linear_combination hg + hq
  have hB : B ^ 2 = 4 * α * (-4 * d₀ ^ 3 + 12 * p * d₀ ^ 2 - 2 * J * d₀ + α) := by
    dsimp only [B]; rw [show (2 * v * q) ^ 2 = 4 * q ^ 2 * v ^ 2 by ring, hq, hg]; ring
  rw [hA, hB]; linear_combination -16 * d₀ ^ 2 * hlam

/-- The Somos-4 conserved quantity `J = somos4Invariant α β x n` of `sigmaSeq L A B z₀ z` equals
`℘''_L(z)` whenever `A, B ≠ 0`, `2 z ∉ L.lattice`, and the progression avoids `L.lattice`. -/
theorem somos4Invariant_sigmaSeq (L : PeriodPair) (A B : ℂ) (hA : A ≠ 0) (hB : B ≠ 0)
    (z₀ z : ℂ) (h2z : 2 * z ∉ L.lattice) (hne : ∀ n : ℤ, z₀ + (n : ℂ) * z ∉ L.lattice)
    (n : ℤ) :
    somos4Invariant (L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8)
      (-(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9)) (sigmaSeq L A B z₀ z) n =
      deriv ℘'[L] z := by
  set α := L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8
  set β := -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9)
  set x := sigmaSeq L A B z₀ z
  have hz : z ∉ L.lattice := fun h ↦ h2z (by simpa [two_mul] using L.lattice.add_mem h h)
  have hxne (k : ℤ) : x k ≠ 0 := by
    simp only [x, sigmaSeq_apply]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hA (zpow_ne_zero _ hB))
      (mt (L.weierstrassSigma_eq_zero_iff _).mp (hne k)))
      (pow_ne_zero _ (mt (L.weierstrassSigma_eq_zero_iff z).mp hz))
  rw [somos4Invariant_eq_qrtInvariant α β hxne n]
  have hd1 := ratioSeq_sigmaSeq L A B hA hB z₀ z hz (hne (n + 1))
  have hd2 := ratioSeq_sigmaSeq L A B hA hB z₀ z hz (hne (n + 2))
  set w := z₀ + ((n + 1 : ℤ) : ℂ) * z
  have hd_ne (m : ℤ) : ratioSeq x m ≠ 0 := by
    rw [ratioSeq_def]; exact div_ne_zero (mul_ne_zero (hxne _) (hxne _)) (pow_ne_zero 2 (hxne _))
  set d₀ := ratioSeq x (n + 1); set d₁ := ratioSeq x (n + 2)
  have hd₀ : d₀ ≠ 0 := hd_ne (n + 1); have hd₁ : d₁ ≠ 0 := hd_ne (n + 2)
  set J := deriv ℘'[L] z; set p := ℘[L] z
  have hu : ℘[L] w = p - d₀ := by rw [hd1]; ring
  have hwd : ℘[L] (w + z) = p - d₁ := by
    rw [hd2, show w + z = z₀ + ((n + 2 : ℤ) : ℂ) * z by dsimp only [w]; push_cast; ring]; ring
  have hadd := L.weierstrassP_add (hne (n + 1)) hz (fun heq ↦ hd₀ (by rw [hd1, heq, sub_self]))
  obtain ⟨hα_eq, _, _⟩ := somos4_ab_eq_weierstrassP L z h2z
  obtain ⟨hlam, hg2, hg3⟩ := weierstrass_g2_g3_eq L z h2z
  have hlin : ℘'[L] w ^ 2 + ℘'[L] z ^ 2 + 4 * d₀ ^ 2 * (d₀ + d₁ - 3 * p) =
      2 * ℘'[L] w * ℘'[L] z := by
    change ℘[L] (w + z) = ((℘'[L] w - ℘'[L] z) / (℘[L] w - p)) ^ 2 / 4 - ℘[L] w - p at hadd
    rw [hwd, hu, show p - d₀ - p = -d₀ by ring] at hadd
    field_simp [neg_ne_zero.mpr hd₀] at hadd; linear_combination -hadd
  have hvw : ℘'[L] w ^ 2 = 4 * (p - d₀) ^ 3 - (12 * p ^ 2 - 2 * J) * (p - d₀) -
      (4 * p ^ 3 - (12 * p ^ 2 - 2 * J) * p - α) := by
    have hsq := L.derivWeierstrassP_sq w (hne (n + 1))
    have hg2' : L.g₂ = 12 * p ^ 2 - 2 * J := by rw [← hlam] at hg2; exact hg2
    have hg3' : L.g₃ = 4 * p ^ 3 - L.g₂ * p - α := by rw [← hlam] at hg3; exact hg3
    rw [hsq, hu, hg3', hg2']
  have h3α : 3 * α ≠ 0 := mul_ne_zero (by norm_num) (by
    dsimp only [α]; rw [hα_eq]
    exact pow_ne_zero 2 (mt (L.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice hz).mp h2z))
  have hlam3 : 3 * α * p = J ^ 2 / 4 - β := by
    have hp' : p = (J ^ 2 / 4 - β) / (3 * α) := hlam
    rw [hp']; field_simp [h3α, right_ne_zero_of_mul h3α]
  have hrel := qrt_polynomial_relation (d₁ := d₁) hvw hα_eq.symm hlam3
  dsimp only at hrel
  rw [show (℘'[L] w ^ 2 + ℘'[L] z ^ 2 + 4 * d₀ ^ 2 * (d₀ + d₁ - 3 * p)) ^ 2 -
    (2 * ℘'[L] w * ℘'[L] z) ^ 2 = 0 by rw [hlin]; ring] at hrel
  have hzero : d₁ ^ 2 * d₀ ^ 2 + α * (d₀ + d₁) + β - J * d₀ * d₁ = 0 := mul_left_cancel₀
    (mul_ne_zero (by norm_num : (16 : ℂ) ≠ 0) (pow_ne_zero 2 hd₀)) (by rw [mul_zero, ← hrel])
  rw [qrtInvariant_def]; field_simp [hd₀, hd₁]; linear_combination hzero

/-- **Inverse / IVP solution of Somos-4 in Weierstrass sigma form**: given nonzero `α`, `β`,
and a nonvanishing solution `x` of `IsSomos4 α β x` with elliptic invariants `(g₂, g₃)` having
nonzero discriminant `g₂^3 - 27 g₃^2 ≠ 0`, there exist `L : PeriodPair`, `A B : ℂˣ`, and
`z₀ z : ℂ` matching `α`, `β`, `(g₂, g₃)` and representing `x n = sigmaSeq L A B z₀ z n` for all
`n : ℤ`. -/
theorem sigma_formula_of_somos4 (α β : ℂ) (hα : α ≠ 0) (x : ℤ → ℂ) (hx : IsSomos4 α β x)
    (hne : ∀ n : ℤ, x n ≠ 0)
    (hΔ :
      let J := somos4Invariant α β x 0; let lam := (J ^ 2 / 4 - β) / (3 * α)
      let g₂ := 12 * lam ^ 2 - 2 * J; let g₃ := 4 * lam ^ 3 - g₂ * lam - α
      g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) :
    let J := somos4Invariant α β x 0; let lam := (J ^ 2 / 4 - β) / (3 * α)
    let g₂ := 12 * lam ^ 2 - 2 * J; let g₃ := 4 * lam ^ 3 - g₂ * lam - α
    ∃ (L : PeriodPair) (A B : ℂˣ) (z₀ z : ℂ),
      z ∉ L.lattice ∧ 2 * z ∉ L.lattice ∧ (∀ n : ℤ, z₀ + (n : ℂ) * z ∉ L.lattice) ∧
      L.g₂ = g₂ ∧ L.g₃ = g₃ ∧
      α = L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8 ∧
      β = -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9) ∧
      ∀ n : ℤ, x n = sigmaSeq L (A : ℂ) (B : ℂ) z₀ z n := by
  intro J lam g₂ g₃
  let L := PeriodPair.ofInvariants g₂ g₃ hΔ
  have hLg2 : L.g₂ = g₂ := PeriodPair.ofInvariants_g₂ g₂ g₃ hΔ
  have hLg3 : L.g₃ = g₃ := PeriodPair.ofInvariants_g₃ g₂ g₃ hΔ
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq α (n := 2) (by norm_num)
  have hEq : L.weierstrassCurve.toAffine.Equation lam (r / 2) := by
    rw [Affine.equation_iff]
    simp only [PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
      PeriodPair.weierstrassCurve_a₃, PeriodPair.weierstrassCurve_a₄,
      PeriodPair.weierstrassCurve_a₆, hLg2, hLg3]; linear_combination hr / 4
  obtain ⟨z, hzpt⟩ :=
    L.weierstrassPoint_surjective (.some lam (r / 2) (Affine.equation_iff_nonsingular.mp hEq))
  have hz : z ∉ L.lattice := fun hmem ↦ by
    rw [L.weierstrassPoint_of_mem hmem] at hzpt; exact Affine.Point.some_ne_zero _ hzpt.symm
  rw [L.weierstrassPoint_of_notMem hz, Affine.Point.some.injEq] at hzpt
  have h℘z : ℘[L] z = lam := hzpt.1
  have h℘'z_sq : ℘'[L] z ^ 2 = α := by rw [show ℘'[L] z = r by linear_combination 2 * hzpt.2, hr]
  have h℘'z_ne : ℘'[L] z ≠ 0 := fun h0 ↦ hα (by rw [← h℘'z_sq, h0, zero_pow two_ne_zero])
  have h2z : 2 * z ∉ L.lattice :=
    mt (L.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice hz).mpr h℘'z_ne
  obtain ⟨hα_ab, _, hJ_ab⟩ := somos4_ab_eq_weierstrassP L z h2z
  have hα_sig : α = L.weierstrassSigma (2 * z) ^ 2 / L.weierstrassSigma z ^ 8 := by
    rw [hα_ab, h℘'z_sq]
  have h3α : 3 * α ≠ 0 := mul_ne_zero (by norm_num) hα
  have hβ_sig : β = -(L.weierstrassSigma (3 * z) / L.weierstrassSigma z ^ 9) := by
    obtain ⟨hlam_eq, _, _⟩ := weierstrass_g2_g3_eq L z h2z
    rw [← hα_sig, show deriv ℘'[L] z = J by rw [hJ_ab, h℘z, hLg2]; ring, h℘z] at hlam_eq
    dsimp only [lam] at hlam_eq; rw [div_left_inj₀ h3α, sub_right_inj] at hlam_eq; exact hlam_eq
  set d₀ : ℂ := ratioSeq x 0; set d₁ : ℂ := ratioSeq x 1
  have hr_ne (m : ℤ) : ratioSeq x m ≠ 0 := by
    rw [ratioSeq_def]; exact div_ne_zero (mul_ne_zero (hne _) (hne _)) (pow_ne_zero 2 (hne _))
  have hd₀ : d₀ ≠ 0 := hr_ne 0; have hd₁ : d₁ ≠ 0 := hr_ne 1
  have hJ_qrt : qrtInvariant α β d₀ d₁ = J := by
    have hsucc := somos4Invariant_succ hx hne (-1)
    have hqrt := somos4Invariant_eq_qrtInvariant α β hne (-1)
    simp only [neg_add_cancel, show (-1 : ℤ) + 2 = 1 by omega] at hqrt hsucc
    exact hqrt.symm.trans hsucc.symm
  obtain ⟨z₀', hz₀', h℘z₀'⟩ := L.exists_weierstrassP_eq (lam - d₀)
  have hwp_ne : ℘[L] z₀' ≠ ℘[L] z :=
    fun h0 ↦ hd₀ (by rw [h℘z₀', h℘z] at h0; linear_combination -h0)
  have hwp_neg_ne : ℘[L] (-z₀') ≠ ℘[L] z := by rwa [L.weierstrassP_neg]
  have hnot (u : ℂ) (hu : ℘[L] u ≠ ℘[L] z) : u + z ∉ L.lattice := fun hmem ↦ hu (by
    rw [show u = -z + ((⟨u + z, hmem⟩ : L.lattice) : ℂ) by ring,
      L.weierstrassP_add_coe, L.weierstrassP_neg])
  have hp1 := L.weierstrassP_add hz₀' hz hwp_ne
  have hp2 := L.weierstrassP_add (by simpa using hz₀') hz hwp_neg_ne
  rw [L.weierstrassP_neg, L.derivWeierstrassP_neg] at hp2
  have hprod_zero : (℘[L] (z₀' + z) - (lam - d₁)) * (℘[L] (-z₀' + z) - (lam - d₁)) = 0 := by
    set v := ℘'[L] z₀'; set q := ℘'[L] z
    set S := v ^ 2 + q ^ 2 + 4 * d₀ ^ 2 * (d₀ + d₁ - 3 * lam)
    rw [show ℘[L] z₀' - ℘[L] z = -d₀ by rw [h℘z₀', h℘z]; ring, h℘z₀', h℘z] at hp1 hp2
    have hsq_v : v ^ 2 = 4 * (lam - d₀) ^ 3 - (12 * lam ^ 2 - 2 * J) * (lam - d₀) -
        (4 * lam ^ 3 - (12 * lam ^ 2 - 2 * J) * lam - α) := by
      have h := L.derivWeierstrassP_sq z₀' hz₀'; rwa [h℘z₀', hLg2, hLg3] at h
    have hlam3 : 3 * α * lam = J ^ 2 / 4 - β := by dsimp only [lam]; field_simp [h3α]
    have hrel := qrt_polynomial_relation (d₁ := d₁) hsq_v h℘'z_sq hlam3
    have hJ_clear : d₁ ^ 2 * d₀ ^ 2 + α * (d₀ + d₁) + β - J * d₀ * d₁ = 0 := by
      rw [qrtInvariant_def] at hJ_qrt; field_simp [hd₀, hd₁] at hJ_qrt; linear_combination hJ_qrt
    dsimp only at hrel; rw [hJ_clear, mul_zero] at hrel
    rw [show ℘[L] (z₀' + z) - (lam - d₁) = (S - 2 * v * q) / (4 * d₀ ^ 2) by
        dsimp only [S]; rw [hp1]; field_simp [hd₀, neg_ne_zero.mpr hd₀]; ring,
      show ℘[L] (-z₀' + z) - (lam - d₁) = (S + 2 * v * q) / (4 * d₀ ^ 2) by
        dsimp only [S]; rw [hp2]; field_simp [hd₀, neg_ne_zero.mpr hd₀]; ring, div_mul_div_comm,
      show (S - 2 * v * q) * (S + 2 * v * q) = 0 by dsimp only [S]; linear_combination hrel,
      zero_div]
  obtain ⟨z₀, hz₀, h℘z₀, hz₀1, h℘z₀1⟩ :
      ∃ z₀ : ℂ, z₀ ∉ L.lattice ∧ ℘[L] z₀ = lam - d₀ ∧
        z₀ + z ∉ L.lattice ∧ ℘[L] (z₀ + z) = lam - d₁ := by
    rcases mul_eq_zero.mp hprod_zero with hpos | hneg
    · exact ⟨z₀', hz₀', h℘z₀', hnot z₀' hwp_ne, sub_eq_zero.mp hpos⟩
    · exact ⟨-z₀', by simpa using hz₀', by simpa [L.weierstrassP_neg] using h℘z₀',
        hnot (-z₀') hwp_neg_ne, sub_eq_zero.mp hneg⟩
  have hσ {w : ℂ} (hw : w ∉ L.lattice) : L.weierstrassSigma w ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff w).mp hw
  let A : ℂˣ := Units.mk0 (x 0 / L.weierstrassSigma z₀) (div_ne_zero (hne 0) (hσ hz₀))
  let B : ℂˣ := Units.mk0 (x 1 * L.weierstrassSigma z / ((A : ℂ) * L.weierstrassSigma (z₀ + z)))
    (div_ne_zero (mul_ne_zero (hne 1) (hσ hz)) (mul_ne_zero A.ne_zero (hσ hz₀1)))
  set y : ℤ → ℂ := sigmaSeq L (A : ℂ) (B : ℂ) z₀ z
  have hy0 : y 0 = x 0 := by simp [y, A, div_mul_cancel₀ _ (hσ hz₀)]
  have hy1 : y 1 = x 1 := by
    simp only [y, sigmaSeq_apply, Int.cast_one, one_mul, zpow_one, Int.natAbs_one, one_pow,
      pow_one, B, Units.val_mk0]; field_simp [A.ne_zero, hσ hz₀1, hσ hz]
  have hym1 : y (-1) = x (-1) := by
    have hr0 := ratioSeq_sigmaSeq L (A : ℂ) (B : ℂ) A.ne_zero B.ne_zero z₀ z hz (n := 0)
      (by simpa using hz₀)
    rw [Int.cast_zero, zero_mul, add_zero, h℘z, h℘z₀, show lam - (lam - d₀) = d₀ by ring] at hr0
    change ratioSeq y 0 = ratioSeq x 0 at hr0
    rw [ratioSeq_def, ratioSeq_def, zero_add, zero_sub, hy1, hy0] at hr0
    field_simp [hne 0] at hr0; exact mul_left_cancel₀ (hne 1) hr0
  have hy2 : y 2 = x 2 := by
    have hr1 := ratioSeq_sigmaSeq L (A : ℂ) (B : ℂ) A.ne_zero B.ne_zero z₀ z hz (n := 1)
      (by simpa using hz₀1)
    rw [Int.cast_one, one_mul, h℘z, h℘z₀1, show lam - (lam - d₁) = d₁ by ring] at hr1
    change ratioSeq y 1 = ratioSeq x 1 at hr1
    rw [ratioSeq_def, ratioSeq_def, show (1 : ℤ) + 1 = 2 by omega, sub_self, hy0, hy1] at hr1
    field_simp [hne 1] at hr1; exact mul_right_cancel₀ (hne 0) (hr1.trans (mul_comm _ _))
  have hy_s4 : IsSomos4 α β y := by
    rw [hα_sig, hβ_sig]; exact sigma_formula_isSomos4 L (A : ℂ) (B : ℂ) B.ne_zero z₀ z hz
  have hxy : ∀ n : ℤ, x n = y n :=
    isSomos4_eq_of_four hx hy_s4 hne hym1.symm hy0.symm hy1.symm hy2.symm
  have hzn : ∀ n : ℤ, z₀ + (n : ℂ) * z ∉ L.lattice := fun n hmem ↦ by
    have hxn := hxy n; have hσn := (L.weierstrassSigma_eq_zero_iff _).mpr hmem
    simp only [y, sigmaSeq_apply, hσn, mul_zero, zero_div] at hxn; exact hne n hxn
  exact ⟨L, A, B, z₀, z, hz, h2z, hzn, hLg2, hLg3, hα_sig, hβ_sig, hxy⟩

/-! ### Dual-Number Lifting, Dual Sigma Solution, and Even/Odd Expansion -/

/-- Canonical evaluation of a complex-valued function of three variables on `DualNumber ℂ` via
`Φ(x + y ε) = Φ(x) + DΦ(x)(y) ε`. -/
def dualEval₃ (F : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ : DualNumber ℂ) : DualNumber ℂ :=
  (F (X₁.fst, X₂.fst, X₃.fst),
    fderiv ℂ F (X₁.fst, X₂.fst, X₃.fst) (X₁.snd, X₂.snd, X₃.snd))

/-- Definitional unfolding of `dualEval₃`. -/
theorem dualEval₃_def (F : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ : DualNumber ℂ) :
    dualEval₃ F X₁ X₂ X₃ =
      (F (X₁.fst, X₂.fst, X₃.fst),
        fderiv ℂ F (X₁.fst, X₂.fst, X₃.fst) (X₁.snd, X₂.snd, X₃.snd)) :=
  (rfl)

/-- Even part of `dualEval₃`. -/
@[simp, grind =] theorem dualEval₃_fst (F : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ : DualNumber ℂ) :
    (dualEval₃ F X₁ X₂ X₃).fst = F (X₁.fst, X₂.fst, X₃.fst) := by rfl

/-- Odd part of `dualEval₃`. -/
@[simp, grind =] theorem dualEval₃_snd (F : ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ : DualNumber ℂ) :
    (dualEval₃ F X₁ X₂ X₃).snd =
      fderiv ℂ F (X₁.fst, X₂.fst, X₃.fst) (X₁.snd, X₂.snd, X₃.snd) := by rfl

/-- Canonical evaluation of a complex-valued function of four variables on `DualNumber ℂ` via
`Φ(x + y ε) = Φ(x) + DΦ(x)(y) ε`. -/
def dualEval₄ (F : ℂ × ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ X₄ : DualNumber ℂ) : DualNumber ℂ :=
  (F (X₁.fst, X₂.fst, X₃.fst, X₄.fst),
    fderiv ℂ F (X₁.fst, X₂.fst, X₃.fst, X₄.fst) (X₁.snd, X₂.snd, X₃.snd, X₄.snd))

/-- Definitional unfolding of `dualEval₄`. -/
theorem dualEval₄_def (F : ℂ × ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ X₄ : DualNumber ℂ) :
    dualEval₄ F X₁ X₂ X₃ X₄ =
      (F (X₁.fst, X₂.fst, X₃.fst, X₄.fst),
        fderiv ℂ F (X₁.fst, X₂.fst, X₃.fst, X₄.fst) (X₁.snd, X₂.snd, X₃.snd, X₄.snd)) :=
  (rfl)

/-- Even part of `dualEval₄`. -/
@[simp, grind =] theorem dualEval₄_fst (F : ℂ × ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ X₄ : DualNumber ℂ) :
    (dualEval₄ F X₁ X₂ X₃ X₄).fst = F (X₁.fst, X₂.fst, X₃.fst, X₄.fst) := by rfl

/-- Odd part of `dualEval₄`. -/
@[simp, grind =] theorem dualEval₄_snd (F : ℂ × ℂ × ℂ × ℂ → ℂ) (X₁ X₂ X₃ X₄ : DualNumber ℂ) :
    (dualEval₄ F X₁ X₂ X₃ X₄).snd =
      fderiv ℂ F (X₁.fst, X₂.fst, X₃.fst, X₄.fst) (X₁.snd, X₂.snd, X₃.snd, X₄.snd) := by rfl

private lemma dualEval₄_eq_zero_of_eventuallyEq_zero {F : ℂ × ℂ × ℂ × ℂ → ℂ}
    {X₁ X₂ X₃ X₄ : DualNumber ℂ}
    (hF : F =ᶠ[𝓝 (X₁.fst, X₂.fst, X₃.fst, X₄.fst)] 0) :
    dualEval₄ F X₁ X₂ X₃ X₄ = 0 := by
  ext <;> [exact hF.self_of_nhds; (rw [dualEval₄_snd, hF.fderiv_eq]; simp)]

private lemma dualEval₄_sub {f g : ℂ × ℂ × ℂ × ℂ → ℂ} {X₁ X₂ X₃ X₄ : DualNumber ℂ}
    (hf : DifferentiableAt ℂ f (X₁.fst, X₂.fst, X₃.fst, X₄.fst))
    (hg : DifferentiableAt ℂ g (X₁.fst, X₂.fst, X₃.fst, X₄.fst)) :
    dualEval₄ (fun p ↦ f p - g p) X₁ X₂ X₃ X₄ =
      dualEval₄ f X₁ X₂ X₃ X₄ - dualEval₄ g X₁ X₂ X₃ X₄ := by
  ext <;> simp [fderiv_fun_sub hf hg]

private lemma dualEval₄_mul {f g : ℂ × ℂ × ℂ × ℂ → ℂ} {X₁ X₂ X₃ X₄ : DualNumber ℂ}
    (hf : DifferentiableAt ℂ f (X₁.fst, X₂.fst, X₃.fst, X₄.fst))
    (hg : DifferentiableAt ℂ g (X₁.fst, X₂.fst, X₃.fst, X₄.fst)) :
    dualEval₄ (fun p ↦ f p * g p) X₁ X₂ X₃ X₄ =
      dualEval₄ f X₁ X₂ X₃ X₄ * dualEval₄ g X₁ X₂ X₃ X₄ := by
  ext <;> [rfl; simp [fderiv_fun_mul hf hg, mul_comm]]

private lemma dualEval₄_sq {f : ℂ × ℂ × ℂ × ℂ → ℂ} {X₁ X₂ X₃ X₄ : DualNumber ℂ}
    (hf : DifferentiableAt ℂ f (X₁.fst, X₂.fst, X₃.fst, X₄.fst)) :
    dualEval₄ (fun p ↦ f p ^ 2) X₁ X₂ X₃ X₄ = dualEval₄ f X₁ X₂ X₃ X₄ ^ 2 := by
  simpa only [sq] using dualEval₄_mul hf hf

private lemma dualEval₄_comp_linear {F : ℂ × ℂ × ℂ → ℂ} (a b : ℂ)
    (G₂ G₃ Z₀ Z : DualNumber ℂ)
    (hF : DifferentiableAt ℂ F (G₂.fst, G₃.fst, a * Z₀.fst + b * Z.fst)) :
    dualEval₄ (fun p : ℂ × ℂ × ℂ × ℂ ↦ F (p.1, p.2.1, a * p.2.2.1 + b * p.2.2.2))
        G₂ G₃ Z₀ Z =
      dualEval₃ F G₂ G₃ (TrivSqZeroExt.inl a * Z₀ + TrivSqZeroExt.inl b * Z) := by
  let p₁ := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × ℂ)
  let p₂ := ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × ℂ)
  let p₃ := (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)).comp p₂
  let L : (ℂ × ℂ × ℂ × ℂ) →L[ℂ] (ℂ × ℂ × ℂ) :=
    p₁.prod (((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).comp p₂).prod
      (a • ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp p₃) +
        b • ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp p₃)))
  have hL (p : ℂ × ℂ × ℂ × ℂ) : L p = (p.1, p.2.1, a * p.2.2.1 + b * p.2.2.2) := by
    ext <;> simp [L, p₁, p₂, p₃, smul_eq_mul]
  let x₀ := (G₂.fst, G₃.fst, Z₀.fst, Z.fst)
  have hcomp : HasFDerivAt (fun p ↦ F (L p)) ((fderiv ℂ F (L x₀)).comp L) x₀ :=
    (by rw [hL]; exact hF : DifferentiableAt ℂ F (L x₀)).hasFDerivAt.comp x₀ L.hasFDerivAt
  have hf_eq : (fun p : ℂ × ℂ × ℂ × ℂ ↦ F (p.1, p.2.1, a * p.2.2.1 + b * p.2.2.2)) =
      fun p ↦ F (L p) := funext fun p ↦ by rw [hL]
  ext
  · simp [TrivSqZeroExt.inl_mul_eq_smul]
  · rw [dualEval₄_snd, dualEval₃_snd, hf_eq, hcomp.fderiv, ContinuousLinearMap.comp_apply,
      hL, hL]
    simp [x₀, TrivSqZeroExt.inl_mul_eq_smul, smul_eq_mul]

/-- Invariant-parameterized Weierstrass sigma function lifted to `DualNumber ℂ`. -/
def dualWeierstrassSigma (G₂ G₃ Z : DualNumber ℂ) : DualNumber ℂ :=
  dualEval₃ (fun p : ℂ × ℂ × ℂ ↦ Complex.weierstrassSigmaInv p.1 p.2.1 p.2.2) G₂ G₃ Z

/-- Definitional unfolding of `dualWeierstrassSigma`. -/
theorem dualWeierstrassSigma_def (G₂ G₃ Z : DualNumber ℂ) :
    dualWeierstrassSigma G₂ G₃ Z =
      dualEval₃ (fun p : ℂ × ℂ × ℂ ↦ Complex.weierstrassSigmaInv p.1 p.2.1 p.2.2) G₂ G₃ Z :=
  (rfl)

/-- Even part of `dualWeierstrassSigma`. -/
@[simp, grind =] theorem dualWeierstrassSigma_fst (G₂ G₃ Z : DualNumber ℂ) :
    (dualWeierstrassSigma G₂ G₃ Z).fst = Complex.weierstrassSigmaInv G₂.fst G₃.fst Z.fst :=
  (rfl)

/-- Odd part of `dualWeierstrassSigma` in terms of partial derivatives of
`Complex.weierstrassSigmaInv`. -/
theorem dualWeierstrassSigma_snd (G₂ G₃ Z : DualNumber ℂ)
    (hΔ : G₂.fst ^ 3 - 27 * G₃.fst ^ 2 ≠ 0) :
    (dualWeierstrassSigma G₂ G₃ Z).snd =
      G₂.snd * deriv (fun u ↦ Complex.weierstrassSigmaInv u G₃.fst Z.fst) G₂.fst +
        G₃.snd * deriv (fun v ↦ Complex.weierstrassSigmaInv G₂.fst v Z.fst) G₃.fst +
        Z.snd * deriv (fun w ↦ Complex.weierstrassSigmaInv G₂.fst G₃.fst w) Z.fst := by
  let F : ℂ × ℂ × ℂ → ℂ := fun p ↦ Complex.weierstrassSigmaInv p.1 p.2.1 p.2.2
  let L := fderiv ℂ F (G₂.fst, G₃.fst, Z.fst)
  have hF : HasFDerivAt F L (G₂.fst, G₃.fst, Z.fst) :=
    (Complex.differentiableAt_weierstrassSigmaInv (z := Z.fst) hΔ).hasFDerivAt
  have hd {g : ℂ → ℂ × ℂ × ℂ} {t : ℂ} {v : ℂ × ℂ × ℂ} (hgt : g t = (G₂.fst, G₃.fst, Z.fst))
      (hg : HasDerivAt g v t) : deriv (fun s ↦ F (g s)) t = L v :=
    ((hgt ▸ hF).comp_hasDerivAt t hg).deriv
  have h1 : deriv (fun u ↦ Complex.weierstrassSigmaInv u G₃.fst Z.fst) G₂.fst = L (1, 0, 0) :=
    hd rfl ((hasDerivAt_id G₂.fst).prodMk
      ((hasDerivAt_const G₂.fst G₃.fst).prodMk (hasDerivAt_const G₂.fst Z.fst)))
  have h2 : deriv (fun v ↦ Complex.weierstrassSigmaInv G₂.fst v Z.fst) G₃.fst = L (0, 1, 0) :=
    hd rfl ((hasDerivAt_const G₃.fst G₂.fst).prodMk
      ((hasDerivAt_id G₃.fst).prodMk (hasDerivAt_const G₃.fst Z.fst)))
  have h3 : deriv (fun w ↦ Complex.weierstrassSigmaInv G₂.fst G₃.fst w) Z.fst = L (0, 0, 1) :=
    hd rfl ((hasDerivAt_const Z.fst G₂.fst).prodMk
      ((hasDerivAt_const Z.fst G₃.fst).prodMk (hasDerivAt_id Z.fst)))
  have hvec : (G₂.snd, G₃.snd, Z.snd) =
      G₂.snd • (1, 0, 0) + G₃.snd • (0, 1, 0) + Z.snd • (0, 0, 1) := by ext <;> simp
  rw [dualWeierstrassSigma_def, dualEval₃_snd]
  change L (G₂.snd, G₃.snd, Z.snd) = _
  rw [hvec, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, h1, h2, h3]

private lemma dualWeierstrassSigma_somos4 (G₂ G₃ Z₀ Z : DualNumber ℂ)
    (hΔ : G₂.fst ^ 3 - 27 * G₃.fst ^ 2 ≠ 0) (n : ℤ) :
    dualWeierstrassSigma G₂ G₃ (Z₀ + (n + 4 : ℤ) • Z) *
        dualWeierstrassSigma G₂ G₃ (Z₀ + n • Z) * dualWeierstrassSigma G₂ G₃ Z ^ 2 =
      dualWeierstrassSigma G₂ G₃ (2 * Z) ^ 2 *
          dualWeierstrassSigma G₂ G₃ (Z₀ + (n + 3 : ℤ) • Z) *
          dualWeierstrassSigma G₂ G₃ (Z₀ + (n + 1 : ℤ) • Z) -
        dualWeierstrassSigma G₂ G₃ (3 * Z) * dualWeierstrassSigma G₂ G₃ Z *
          dualWeierstrassSigma G₂ G₃ (Z₀ + (n + 2 : ℤ) • Z) ^ 2 := by
  let lin : ℂ → ℂ → ℂ × ℂ × ℂ × ℂ → ℂ :=
    fun a b p ↦ Complex.weierstrassSigmaInv p.1 p.2.1 (a * p.2.2.1 + b * p.2.2.2)
  have hD (a b : ℂ) : DifferentiableAt ℂ (lin a b) (G₂.fst, G₃.fst, Z₀.fst, Z.fst) :=
    show DifferentiableAt ℂ ((fun p : ℂ × ℂ × ℂ ↦ Complex.weierstrassSigmaInv p.1 p.2.1 p.2.2) ∘
        fun p : ℂ × ℂ × ℂ × ℂ ↦ (p.1, p.2.1, a * p.2.2.1 + b * p.2.2.2))
      (G₂.fst, G₃.fst, Z₀.fst, Z.fst) from
    (Complex.differentiableAt_weierstrassSigmaInv (z := a * Z₀.fst + b * Z.fst) hΔ).comp
      (G₂.fst, G₃.fst, Z₀.fst, Z.fst) (by fun_prop)
  let Φ : ℂ × ℂ × ℂ × ℂ → ℂ := fun p ↦
    lin 1 (n + 4 : ℤ) p * lin 1 n p * lin 0 1 p ^ 2 -
      (lin 1 (n + 3 : ℤ) p * lin 1 (n + 1 : ℤ) p * lin 0 2 p ^ 2 -
        lin 0 3 p * lin 0 1 p * lin 1 (n + 2 : ℤ) p ^ 2)
  have hΦ_nhds : Φ =ᶠ[𝓝 (G₂.fst, G₃.fst, Z₀.fst, Z.fst)] 0 := by
    filter_upwards [(isOpen_compl_singleton.preimage (by fun_prop) :
      IsOpen {p : ℂ × ℂ × ℂ × ℂ | p.1 ^ 3 - 27 * p.2.1 ^ 2 ≠ 0}).mem_nhds hΔ] with p hpΔ
    dsimp only [Φ, lin, Pi.zero_apply]
    set L := PeriodPair.ofInvariants p.1 p.2.1 hpΔ
    have hσ (w : ℂ) : Complex.weierstrassSigmaInv p.1 p.2.1 w = L.weierstrassSigma w := by
      rw [Complex.weierstrassSigmaInv_def, dite_eq_left (by exact hpΔ)]
    have hsom := L.weierstrassSigma_somos4 p.2.2.1 p.2.2.2 n
    simp only [hσ, one_mul, zero_mul, zero_add, Int.cast_add, Int.cast_ofNat, Int.cast_one]
      at hsom ⊢
    linear_combination hsom
  have hD_prod (a b c d e f : ℂ) : DifferentiableAt ℂ
      (fun p ↦ lin a b p * lin c d p * lin e f p ^ 2) (G₂.fst, G₃.fst, Z₀.fst, Z.fst) :=
    ((hD a b).fun_mul (hD c d)).fun_mul ((hD e f).fun_pow 2)
  have hm3 (a b c d e f : ℂ) :
      dualEval₄ (fun p ↦ lin a b p * lin c d p * lin e f p ^ 2) G₂ G₃ Z₀ Z =
        dualEval₄ (lin a b) G₂ G₃ Z₀ Z * dualEval₄ (lin c d) G₂ G₃ Z₀ Z *
          dualEval₄ (lin e f) G₂ G₃ Z₀ Z ^ 2 := by
    rw [dualEval₄_mul ((hD a b).fun_mul (hD c d)) ((hD e f).fun_pow 2),
      dualEval₄_mul (hD a b) (hD c d), dualEval₄_sq (hD e f)]
  have hΦ0 : dualEval₄ Φ G₂ G₃ Z₀ Z = 0 := dualEval₄_eq_zero_of_eventuallyEq_zero hΦ_nhds
  rw [show Φ = fun p ↦ _ from rfl,
    dualEval₄_sub (hD_prod _ _ _ _ _ _) ((hD_prod _ _ _ _ _ _).fun_sub (hD_prod _ _ _ _ _ _)),
    dualEval₄_sub (hD_prod _ _ _ _ _ _) (hD_prod _ _ _ _ _ _), hm3, hm3, hm3] at hΦ0
  have hcomp (a b : ℂ) (Z' : DualNumber ℂ)
      (hZ' : Z' = TrivSqZeroExt.inl a * Z₀ + TrivSqZeroExt.inl b * Z) :
      dualEval₄ (lin a b) G₂ G₃ Z₀ Z = dualWeierstrassSigma G₂ G₃ Z' := by
    rw [hZ', dualEval₄_comp_linear a b G₂ G₃ Z₀ Z
      (Complex.differentiableAt_weierstrassSigmaInv hΔ)]; rfl
  have hca (m : ℤ) := hcomp 1 m (Z₀ + m • Z) (by ext <;> simp [zsmul_eq_mul])
  rw [hca, hca, hca, hca, hca, hcomp 0 1 Z (by simp),
    hcomp 0 2 (2 * Z) (by ext <;> simp [two_mul]),
    hcomp 0 3 (3 * Z) (by
      rw [show (3 : DualNumber ℂ) = 1 + 1 + 1 by norm_num]; ext <;> simp [add_mul] <;> ring)]
    at hΦ0
  linear_combination hΦ0

/-- Dual-number Weierstrass sigma sequence
`X_n = A B^n σ(Z₀ + n Z; G₂, G₃) / σ(Z; G₂, G₃)^{n^2}`. -/
def dualSigmaSeq (A B : (DualNumber ℂ)ˣ) (G₂ G₃ Z₀ Z : DualNumber ℂ) (n : ℤ) :
    DualNumber ℂ :=
  (A : DualNumber ℂ) * ((B ^ n : (DualNumber ℂ)ˣ) : DualNumber ℂ) *
    dualWeierstrassSigma G₂ G₃ (Z₀ + (n : ℤ) • Z) *
    (dualWeierstrassSigma G₂ G₃ Z ^ (n.natAbs ^ 2))⁻¹

/-- Function-level unfolding of `dualSigmaSeq`. -/
theorem dualSigmaSeq_def (A B : (DualNumber ℂ)ˣ) (G₂ G₃ Z₀ Z : DualNumber ℂ) :
    dualSigmaSeq A B G₂ G₃ Z₀ Z = fun n : ℤ ↦
      (A : DualNumber ℂ) * ((B ^ n : (DualNumber ℂ)ˣ) : DualNumber ℂ) *
        dualWeierstrassSigma G₂ G₃ (Z₀ + (n : ℤ) • Z) *
        (dualWeierstrassSigma G₂ G₃ Z ^ (n.natAbs ^ 2))⁻¹ := by rfl

/-- Pointwise evaluation of `dualSigmaSeq`. -/
@[simp, grind =] theorem dualSigmaSeq_apply (A B : (DualNumber ℂ)ˣ)
    (G₂ G₃ Z₀ Z : DualNumber ℂ) (n : ℤ) :
    dualSigmaSeq A B G₂ G₃ Z₀ Z n =
      (A : DualNumber ℂ) * ((B ^ n : (DualNumber ℂ)ˣ) : DualNumber ℂ) *
        dualWeierstrassSigma G₂ G₃ (Z₀ + (n : ℤ) • Z) *
        (dualWeierstrassSigma G₂ G₃ Z ^ (n.natAbs ^ 2))⁻¹ := by rfl

private lemma dualNumber_pow_inv_eq_zpow (u : (DualNumber ℂ)ˣ) (k : ℕ) :
    ((u : DualNumber ℂ) ^ k)⁻¹ = (((u ^ (-(k : ℤ)) : (DualNumber ℂ)ˣ) : DualNumber ℂ)) := by
  have hu : ((u : DualNumber ℂ) ^ k).fst ≠ 0 := by
    rw [TrivSqZeroExt.fst_pow]; exact pow_ne_zero k ((isUnit_dualNumber_iff u.1).mp u.isUnit)
  have h2 : ((u ^ (-(k : ℤ)) : _) : DualNumber ℂ) * ((u : DualNumber ℂ) ^ k) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add, neg_add_cancel,
      zpow_zero, Units.val_one]
  rw [← one_mul ((u : DualNumber ℂ) ^ k)⁻¹, ← h2, mul_assoc, TrivSqZeroExt.mul_inv_cancel hu,
    mul_one]

/-- The dual-number sigma sequence `dualSigmaSeq A B G₂ G₃ Z₀ Z` solves the dual Somos-4
recurrence with coefficients `α = σ(2Z)^2 σ(Z)^{-8}` and `β = -σ(3Z) σ(Z)^{-9}` whenever
`G₂.fst^3 - 27 G₃.fst^2 ≠ 0` and `σ(Z)` is a unit in `DualNumber ℂ`. -/
theorem dual_sigma_formula_isDualSomos4 (A B : (DualNumber ℂ)ˣ)
    (G₂ G₃ Z₀ Z : DualNumber ℂ)
    (hΔ : G₂.fst ^ 3 - 27 * G₃.fst ^ 2 ≠ 0)
    (hσZ : Complex.weierstrassSigmaInv G₂.fst G₃.fst Z.fst ≠ 0) :
    let α : DualNumber ℂ :=
      dualWeierstrassSigma G₂ G₃ (2 * Z) ^ 2 * (dualWeierstrassSigma G₂ G₃ Z ^ 8)⁻¹
    let β : DualNumber ℂ :=
      -(dualWeierstrassSigma G₂ G₃ (3 * Z) * (dualWeierstrassSigma G₂ G₃ Z ^ 9)⁻¹)
    IsSomos4 α β (dualSigmaSeq A B G₂ G₃ Z₀ Z) := by
  intro α β; rw [isSomos4_def]; intro n
  set σD := dualWeierstrassSigma G₂ G₃
  let uZ : (DualNumber ℂ)ˣ := ((isUnit_dualNumber_iff (σD Z)).mpr hσZ).unit
  let b (m : ℤ) : DualNumber ℂ := ((B ^ m : (DualNumber ℂ)ˣ) : DualNumber ℂ)
  let u (m : ℤ) : DualNumber ℂ := ((uZ ^ m : (DualNumber ℂ)ˣ) : DualNumber ℂ)
  have hinv (k : ℕ) : (σD Z ^ k)⁻¹ = u (-k) := dualNumber_pow_inv_eq_zpow uZ k
  have hX (m : ℤ) : dualSigmaSeq A B G₂ G₃ Z₀ Z m =
      (A : DualNumber ℂ) * b m * σD (Z₀ + m • Z) * u (-(m ^ 2)) := by
    rw [dualSigmaSeq_apply, hinv (m.natAbs ^ 2), natAbs_sq_cast]
  have hBmul (a c : ℤ) : b a * b c = b (a + c) := by simp only [b, ← Units.val_mul, ← zpow_add]
  have huZmul (a c : ℤ) : u a * u c = u (a + c) := by simp only [u, ← Units.val_mul, ← zpow_add]
  have hσZ_unit : σD Z = u 1 := by dsimp only [u]; rw [zpow_one]; rfl
  have hσZ_sq : σD Z ^ 2 = u 2 := by rw [sq, hσZ_unit, huZmul]; rfl
  set C : DualNumber ℂ := (A : DualNumber ℂ) ^ 2 * b (2 * n + 4) * u (-(2 * n ^ 2 + 8 * n + 18))
  have hBe (j k : ℤ) (h : j + k = 2 * n + 4) : b j * b k = b (2 * n + 4) := by rw [hBmul, h]
  have hBe3 : b (n + 2) ^ 2 = b (2 * n + 4) := by rw [sq, hBe (n + 2) (n + 2) (by ring)]
  have hue1 : u (-((n + 4) ^ 2)) * u (-(n ^ 2)) = u (-(2 * n ^ 2 + 8 * n + 18)) * σD Z ^ 2 := by
    rw [hσZ_sq, huZmul, huZmul]; congr 1; ring
  have hue2 : u (-8) * u (-((n + 3) ^ 2)) * u (-((n + 1) ^ 2)) =
      u (-(2 * n ^ 2 + 8 * n + 18)) := by rw [huZmul, huZmul]; congr 1; ring
  have hue3 : u (-9) * u (-((n + 2) ^ 2)) ^ 2 = u (-(2 * n ^ 2 + 8 * n + 18)) * σD Z := by
    rw [sq, hσZ_unit, huZmul, huZmul, huZmul]; congr 1; ring
  have hlhs : dualSigmaSeq A B G₂ G₃ Z₀ Z (n + 4) * dualSigmaSeq A B G₂ G₃ Z₀ Z n =
      C * (σD (Z₀ + (n + 4 : ℤ) • Z) * σD (Z₀ + n • Z) * σD Z ^ 2) := by
    rw [hX, hX]; dsimp only [C]
    linear_combination (A : DualNumber ℂ) ^ 2 * σD (Z₀ + (n + 4 : ℤ) • Z) * σD (Z₀ + n • Z) *
      (u (-((n + 4) ^ 2)) * u (-(n ^ 2)) * hBe (n + 4) n (by ring) + b (2 * n + 4) * hue1)
  have hrhs1 : α * dualSigmaSeq A B G₂ G₃ Z₀ Z (n + 3) * dualSigmaSeq A B G₂ G₃ Z₀ Z (n + 1) =
      C * (σD (2 * Z) ^ 2 * σD (Z₀ + (n + 3 : ℤ) • Z) * σD (Z₀ + (n + 1 : ℤ) • Z)) := by
    rw [hX, hX]; dsimp only [α, C]; rw [show (σD Z ^ 8)⁻¹ = u (-8) from hinv 8]
    linear_combination (A : DualNumber ℂ) ^ 2 * σD (2 * Z) ^ 2 *
      σD (Z₀ + (n + 3 : ℤ) • Z) * σD (Z₀ + (n + 1 : ℤ) • Z) *
      (u (-8) * u (-((n + 3) ^ 2)) * u (-((n + 1) ^ 2)) * hBe (n + 3) (n + 1) (by ring) +
        b (2 * n + 4) * hue2)
  have hrhs2 : β * dualSigmaSeq A B G₂ G₃ Z₀ Z (n + 2) ^ 2 =
      -(C * (σD (3 * Z) * σD Z * σD (Z₀ + (n + 2 : ℤ) • Z) ^ 2)) := by
    rw [hX]; dsimp only [β, C]; rw [show (σD Z ^ 9)⁻¹ = u (-9) from hinv 9]
    linear_combination -((A : DualNumber ℂ) ^ 2 * σD (3 * Z) * σD (Z₀ + (n + 2 : ℤ) • Z) ^ 2 *
      (u (-9) * u (-((n + 2) ^ 2)) ^ 2 * hBe3 + b (2 * n + 4) * hue3))
  rw [hlhs, hrhs1, hrhs2, dualWeierstrassSigma_somos4 G₂ G₃ Z₀ Z hΔ n]; ring

private lemma dualNumber_zpow_snd (B : (DualNumber ℂ)ˣ) (n : ℤ) :
    ((B ^ n : (DualNumber ℂ)ˣ) : DualNumber ℂ).fst = B.1.fst ^ n ∧
      ((B ^ n : (DualNumber ℂ)ˣ) : DualNumber ℂ).snd =
        B.1.fst ^ n * ((n : ℂ) * (B.1.snd / B.1.fst)) := by
  have hB0 : B.1.fst ≠ 0 := (isUnit_dualNumber_iff B.1).mp B.isUnit
  have hnat (k : ℕ) : ((B ^ k : (DualNumber ℂ)ˣ) : DualNumber ℂ).fst = B.1.fst ^ k ∧
      ((B ^ k : (DualNumber ℂ)ˣ) : DualNumber ℂ).snd =
        B.1.fst ^ k * ((k : ℂ) * (B.1.snd / B.1.fst)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Units.val_mul]
      exact ⟨by simp [TrivSqZeroExt.fst_mul, pow_succ],
        by simp only [DualNumber.snd_mul, ih.1, ih.2]; push_cast; field_simp [hB0]; ring⟩
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa using hnat k
  · have hk := hnat k; rw [zpow_neg, zpow_natCast]
    exact ⟨by simp [dualNumber_inv_fst],
      by simp only [dualNumber_inv_snd, hk.1, hk.2]; push_cast; rw [zpow_neg, zpow_natCast]
         field_simp [hB0, pow_ne_zero k hB0]⟩

private lemma deriv_mul_div_pow {c : ℂ} {f g : ℂ → ℂ} {t df dg : ℂ} {k : ℕ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t)
    (hc : c ≠ 0) (hft : f t ≠ 0) (hgt : g t ≠ 0) :
    deriv (fun s ↦ c * f s / g s ^ k) t / (c * f t / g t ^ k) =
      df / f t - (k : ℂ) * dg / g t := by
  have hpow : HasDerivAt (fun s ↦ g s ^ k) ((k : ℂ) * g t ^ (k - 1) * dg) t := by
    convert hg.pow k using 1
  rw [((hf.const_mul c).fun_div hpow (pow_ne_zero k hgt)).deriv]
  cases k with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, div_one]; field_simp [hc, hft]; ring
  | succ m =>
    simp only [Nat.add_one_sub_one, pow_succ]; field_simp [hc, hft, hgt, pow_ne_zero m hgt]

/-- Even/odd decomposition of the dual-number sigma sequence `dualSigmaSeq A B G₂ G₃ Z₀ Z n`
expressed via logarithmic partial derivatives of the even part `x_n`. -/
theorem dual_sigma_formula_even_odd (A B : (DualNumber ℂ)ˣ)
    (G₂ G₃ Z₀ Z : DualNumber ℂ) (n : ℤ)
    (hΔ : G₂.fst ^ 3 - 27 * G₃.fst ^ 2 ≠ 0)
    (hz : Z.fst ∉ (PeriodPair.ofInvariants G₂.fst G₃.fst hΔ).lattice)
    (hzn : Z₀.fst + (n : ℂ) * Z.fst ∉ (PeriodPair.ofInvariants G₂.fst G₃.fst hΔ).lattice) :
    let L := PeriodPair.ofInvariants G₂.fst G₃.fst hΔ
    let xFun := fun g₂ g₃ w : ℂ ↦
      A.1.fst * B.1.fst ^ n * Complex.weierstrassSigmaInv g₂ g₃ (Z₀.fst + (n : ℂ) * w) /
        Complex.weierstrassSigmaInv g₂ g₃ w ^ (n.natAbs ^ 2)
    let xn := sigmaSeq L A.1.fst B.1.fst Z₀.fst Z.fst n
    (dualSigmaSeq A B G₂ G₃ Z₀ Z n).fst = xn ∧
      (dualSigmaSeq A B G₂ G₃ Z₀ Z n).snd =
        xn * (A.1.snd / A.1.fst + (B.1.snd / B.1.fst) * (n : ℂ) +
          Z₀.snd * L.weierstrassZeta (Z₀.fst + (n : ℂ) * Z.fst) +
          (Z.snd * (deriv (fun w ↦ xFun G₂.fst G₃.fst w) Z.fst / xn) +
           G₂.snd * (deriv (fun u ↦ xFun u G₃.fst Z.fst) G₂.fst / xn) +
           G₃.snd * (deriv (fun v ↦ xFun G₂.fst v Z.fst) G₃.fst / xn))) := by
  intro L xFun xn
  have hA0 : A.1.fst ≠ 0 := (isUnit_dualNumber_iff A.1).mp A.isUnit
  have hB0 : B.1.fst ≠ 0 := (isUnit_dualNumber_iff B.1).mp B.isUnit
  have hσz_ne : Complex.weierstrassSigmaInv G₂.fst G₃.fst Z.fst ≠ 0 :=
    mt (Complex.weierstrassSigmaInv_eq_zero_iff hΔ Z.fst).mp hz
  have hσzn_ne : Complex.weierstrassSigmaInv G₂.fst G₃.fst (Z₀.fst + (n : ℂ) * Z.fst) ≠ 0 :=
    mt (Complex.weierstrassSigmaInv_eq_zero_iff hΔ (Z₀.fst + (n : ℂ) * Z.fst)).mp hzn
  have hζ_eq (w : ℂ) : Complex.weierstrassZetaInv G₂.fst G₃.fst w = L.weierstrassZeta w := by
    rw [Complex.weierstrassZetaInv_def, dite_eq_left hΔ]
  have hxn_eq : xn = xFun G₂.fst G₃.fst Z.fst := by
    dsimp only [L, xn, xFun]
    simp only [sigmaSeq_apply, Complex.weierstrassSigmaInv_def, dite_eq_left hΔ]
  obtain ⟨hBfst, hBsnd⟩ := dualNumber_zpow_snd B n
  have hz_smul : (Z₀ + (n : ℤ) • Z).fst = Z₀.fst + (n : ℂ) * Z.fst ∧
      (Z₀ + (n : ℤ) • Z).snd = Z₀.snd + (n : ℂ) * Z.snd := by simp [zsmul_eq_mul]
  let uZ : (DualNumber ℂ)ˣ :=
    ((isUnit_dualNumber_iff (dualWeierstrassSigma G₂ G₃ Z)).mpr hσz_ne).unit
  have huZ : (uZ : DualNumber ℂ) = dualWeierstrassSigma G₂ G₃ Z := rfl
  have hσZ_inv : (dualWeierstrassSigma G₂ G₃ Z ^ (n.natAbs ^ 2))⁻¹ =
      ((uZ ^ (-((n.natAbs ^ 2 : ℕ) : ℤ)) : (DualNumber ℂ)ˣ) : DualNumber ℂ) :=
    dualNumber_pow_inv_eq_zpow uZ (n.natAbs ^ 2)
  obtain ⟨hinv_fst, hinv_snd⟩ := dualNumber_zpow_snd uZ (-((n.natAbs ^ 2 : ℕ) : ℤ))
  rw [huZ, dualWeierstrassSigma_fst] at hinv_fst hinv_snd
  have hfst : (dualSigmaSeq A B G₂ G₃ Z₀ Z n).fst = xn := by
    rw [dualSigmaSeq_apply, hσZ_inv]
    simp only [TrivSqZeroExt.fst_mul, hBfst, dualWeierstrassSigma_fst, hz_smul.1, hinv_fst]
    rw [hxn_eq]; dsimp only [xFun]; rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
  refine ⟨hfst, ?_⟩
  have hdz_d := Complex.hasDerivAt_weierstrassSigmaInv_z_of_notMem_lattice hΔ hz
  have hdz_n0 := Complex.hasDerivAt_weierstrassSigmaInv_z_of_notMem_lattice hΔ hzn
  rw [hζ_eq] at hdz_d hdz_n0
  have hdz_n : HasDerivAt
      (fun w ↦ Complex.weierstrassSigmaInv G₂.fst G₃.fst (Z₀.fst + (n : ℂ) * w))
      (L.weierstrassZeta (Z₀.fst + (n : ℂ) * Z.fst) *
        Complex.weierstrassSigmaInv G₂.fst G₃.fst (Z₀.fst + (n : ℂ) * Z.fst) * (n : ℂ))
      Z.fst := by
    simpa only [Function.comp_def] using hdz_n0.comp Z.fst
      (by simpa using ((hasDerivAt_id Z.fst).const_mul (n : ℂ)).const_add Z₀.fst)
  have hdu (w : ℂ) : HasDerivAt (fun u ↦ Complex.weierstrassSigmaInv u G₃.fst w)
      (deriv (fun u ↦ Complex.weierstrassSigmaInv u G₃.fst w) G₂.fst) G₂.fst :=
    ((Complex.differentiableAt_weierstrassSigmaInv (z := w) hΔ).comp G₂.fst (by fun_prop) :
      DifferentiableAt ℂ ((fun p : ℂ × ℂ × ℂ ↦ Complex.weierstrassSigmaInv p.1 p.2.1 p.2.2) ∘
        fun u ↦ (u, G₃.fst, w)) G₂.fst).hasDerivAt
  have hdv (w : ℂ) : HasDerivAt (fun v ↦ Complex.weierstrassSigmaInv G₂.fst v w)
      (deriv (fun v ↦ Complex.weierstrassSigmaInv G₂.fst v w) G₃.fst) G₃.fst :=
    ((Complex.differentiableAt_weierstrassSigmaInv (z := w) hΔ).comp G₃.fst (by fun_prop) :
      DifferentiableAt ℂ ((fun p : ℂ × ℂ × ℂ ↦ Complex.weierstrassSigmaInv p.1 p.2.1 p.2.2) ∘
        fun v ↦ (G₂.fst, v, w)) G₃.fst).hasDerivAt
  have hc0 : A.1.fst * B.1.fst ^ n ≠ 0 := mul_ne_zero hA0 (zpow_ne_zero _ hB0)
  have hsnd_num := dualWeierstrassSigma_snd G₂ G₃ (Z₀ + (n : ℤ) • Z) hΔ
  rw [hz_smul.1, hz_smul.2, hdz_n0.deriv] at hsnd_num
  have hsnd_den := dualWeierstrassSigma_snd G₂ G₃ Z hΔ
  rw [hdz_d.deriv] at hsnd_den
  rw [hxn_eq]; dsimp only [xFun]
  rw [deriv_mul_div_pow hdz_n hdz_d hc0 hσzn_ne hσz_ne,
    deriv_mul_div_pow (hdu _) (hdu Z.fst) hc0 hσzn_ne hσz_ne,
    deriv_mul_div_pow (hdv _) (hdv Z.fst) hc0 hσzn_ne hσz_ne, dualSigmaSeq_apply, hσZ_inv]
  simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_mul, hBfst, hBsnd, dualWeierstrassSigma_fst,
    hz_smul.1, hinv_fst, hinv_snd, hsnd_num, hsnd_den]
  rw [zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast]
  field_simp [hA0, hB0, hσzn_ne, hσz_ne, pow_ne_zero (n.natAbs ^ 2) hσz_ne]; ring

end

end Papers.arxiv_2111_10905
