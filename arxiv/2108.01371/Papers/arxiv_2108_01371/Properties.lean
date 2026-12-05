module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Coordinate-free
   exponentials of general multivector (MV) in Cl(p,q) algebras for p+q=3", arXiv:2108.01371
   (v1), https://arxiv.org/abs/2108.01371. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2108_01371.CoreExp
public import Papers.arxiv_2108_01371.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Topology.Algebra.CliffordAlgebra.Basic

/-!
# General Properties of the Multivector Exponential in 3D Clifford Algebras

Formalization of Section 2.1 (`expLogTan`) of `exp3Brno.tex` (`arXiv:2108.01371v1`):
addition laws and noncommutativity counterexamples for Eq. `expProperties`, commutation with
Clifford involutions (`reverse`, `involute`, `star`) and inner conjugation, power/root scaling and
Horner convergence, and Banach-algebra trigonometric and hyperbolic identities.

## Main declarations

* `exp_add_of_commute`: sharp addition law `exp (A + B) = exp A * exp B` for commuting arguments.
* `exp_mul_ne_of_commute_exists`, `not_exp_mul_eq_iff_commute`: refutation of the literal
  product-argument claim in Eq. `expProperties` across all 3D signatures `p + q = 3`.
* `exp_add_eq_mul_not_commute_exists`, `not_exp_add_eq_iff_commute`: refutation of the converse
  `exp (A + B) = exp A * exp B → Commute A B` across all four 3D signatures `p + q = 3`.
* `reverse_exp`, `involute_exp`, `star_exp`, `conj_exp_of_units`, `conj_exp_of_inv`,
  `conj_exp_of_isUnit`: involution and inner-automorphism equivariance of `NormedSpace.exp`.
* `exp_eq_exp_div_pow`, `tendsto_hornerExp_div_pow`: root scaling `(exp (A / m)) ^ m = exp A`
  for `m ≠ 0` and convergence of scaled Horner approximations.
* `clCos_neg`, `clSin_neg`, `clCosh_neg`, `clSinh_neg`, `exp_eq_clCosh_add_clSinh`,
  `commute_self_clCos`, `commute_self_clSin`, `commute_clSin_clCos`, `commute_clSinh_clCosh`,
  `hasDerivAt_clCos_smul`, `hasDerivAt_clSin_smul`, `clCos_sq_add_clSin_sq`,
  `clCosh_sq_sub_clSinh_sq`, `clSin_two_smul`, `clSin_two_smul'`, `clCos_two_smul`,
  `exp_mul_of_commute_of_sq_eq_neg_one`, `clCos_eq_of_sq_eq_neg_one`, `clSin_eq_of_sq_eq_neg_one`,
  `clCos_eq_psI`, `clSin_eq_psI`: Banach-algebra trigonometric/hyperbolic identities and
  expressions for trigonometric functions via exponentials.

## Source correspondence

* `exp3Brno.tex`, Section 2.1 (`expLogTan`, lines 293–355) and Section 6 (lines 829–831).

## Formalization Notes

* Eq. `expProperties` (line 301) prints `\exp(\m{A}\m{B}) = \exp(\m{A})\exp(\m{B})` instead of
  `\exp(\m{A}+\m{B})`, and claims `"if and only if \m{A}\m{B}=\m{B}\m{A}"`. Both the literal
  product claim and the converse of the addition formula fail in every signature `p + q = 3`.
-/

public section

open CliffordAlgebra TauCeti
open scoped Nat Topology

namespace Papers.arxiv_2108_01371

section AdditionLawAndErrata

private theorem exp_of_sq_eq_neg_const {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {X : 𝔸} {c : ℝ} (hsq : X * X = (-c) • (1 : 𝔸)) :
    NormedSpace.exp X = co c • (1 : 𝔸) + si c • X := by
  have heven : ∀ n : ℕ, X ^ (2 * n) = (-c) ^ n • (1 : 𝔸) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Nat.mul_succ, pow_add, ih, sq, hsq, smul_mul_assoc, one_mul, smul_smul, ← pow_succ]
  have hodd : ∀ n : ℕ, X ^ (2 * n + 1) = (-c) ^ n • X := by
    intro n
    rw [pow_succ, heven n, smul_mul_assoc, one_mul]
  have hs1 : HasSum (fun n : ℕ ↦ (((2 * n).factorial : ℝ)⁻¹) • X ^ (2 * n))
      (co c • (1 : 𝔸)) := by
    refine ((hasSum_co c).smul_const (1 : 𝔸)).congr_fun fun n ↦ ?_
    rw [heven n, smul_smul, div_eq_inv_mul, mul_comm]
  have hs2 : HasSum (fun n : ℕ ↦ (((2 * n + 1).factorial : ℝ)⁻¹) • X ^ (2 * n + 1))
      (si c • X) := by
    refine ((hasSum_si c).smul_const X).congr_fun fun n ↦ ?_
    rw [hodd n, smul_smul, div_eq_inv_mul, mul_comm]
  have hs := HasSum.even_add_odd
    (f := fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • X ^ k) hs1 hs2
  have hexp : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • X ^ k) (NormedSpace.exp X) := by
    let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
  exact hexp.unique hs

private theorem exp_eq_one_of_sq_eq_neg_two_mul_pi_sq {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {X : 𝔸} (k : ℕ) (hk : k ≠ 0)
    (hsq : X * X = (-((2 * (k : ℝ) * Real.pi) ^ 2)) • (1 : 𝔸)) :
    NormedSpace.exp X = 1 := by
  rw [exp_of_sq_eq_neg_const hsq, co_sq, si_sq]
  have hne : 2 * (k : ℝ) * Real.pi ≠ 0 := by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    exact mul_ne_zero (mul_ne_zero two_ne_zero hk0) Real.pi_ne_zero
  have hcos : Real.cos (2 * (k : ℝ) * Real.pi) = 1 := by
    rw [show 2 * (k : ℝ) * Real.pi = (k : ℝ) * (2 * Real.pi) by ring]
    exact Real.cos_nat_mul_two_pi k
  have hsin : Real.sin (2 * (k : ℝ) * Real.pi) = 0 := by
    rw [show 2 * (k : ℝ) * Real.pi = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * k)
  rw [hcos, Real.sinc_of_ne_zero hne, hsin, zero_div, one_smul, zero_smul, add_zero]

private theorem e₁₂_mul_e₁₃ {p q : ℕ} (hpq : p + q = 3) :
    e₁₂ hpq * e₁₃ hpq = -(realCliffordWeight p q (idx3 hpq 0) • e₂₃ hpq) := by
  have h12 := basisVec_mul_comm_neg hpq (by decide : (0 : Fin 3) ≠ 1)
  have he1 := basisVec_mul_self hpq 0
  rw [e₁₂_def, e₁₃_def, e₂₃_def, e₁_def, e₂_def, e₃_def]
  calc basisVec hpq 0 * basisVec hpq 1 * (basisVec hpq 0 * basisVec hpq 2)
      = basisVec hpq 0 * (basisVec hpq 1 * basisVec hpq 0) * basisVec hpq 2 := by noncomm_ring
    _ = -((basisVec hpq 0 * basisVec hpq 0) * (basisVec hpq 1 * basisVec hpq 2)) := by
          rw [← neg_eq_iff_eq_neg.mpr h12]; noncomm_ring
    _ = -(algebraMap ℝ _ (realCliffordWeight p q (idx3 hpq 0)) *
          (basisVec hpq 1 * basisVec hpq 2)) := by rw [he1]
    _ = -(realCliffordWeight p q (idx3 hpq 0) • (basisVec hpq 1 * basisVec hpq 2)) := by
          rw [Algebra.smul_def]

private theorem e₁₃_mul_e₁₂ {p q : ℕ} (hpq : p + q = 3) :
    e₁₃ hpq * e₁₂ hpq = realCliffordWeight p q (idx3 hpq 0) • e₂₃ hpq := by
  have h13 := basisVec_mul_comm_neg hpq (by decide : (0 : Fin 3) ≠ 2)
  have h23 := basisVec_mul_comm_neg hpq (by decide : (1 : Fin 3) ≠ 2)
  have he1 := basisVec_mul_self hpq 0
  rw [e₁₂_def, e₁₃_def, e₂₃_def, e₁_def, e₂_def, e₃_def]
  calc basisVec hpq 0 * basisVec hpq 2 * (basisVec hpq 0 * basisVec hpq 1)
      = basisVec hpq 0 * (basisVec hpq 2 * basisVec hpq 0) * basisVec hpq 1 := by noncomm_ring
    _ = -((basisVec hpq 0 * basisVec hpq 0) * (basisVec hpq 2 * basisVec hpq 1)) := by
          rw [← neg_eq_iff_eq_neg.mpr h13]; noncomm_ring
    _ = (basisVec hpq 0 * basisVec hpq 0) * (basisVec hpq 1 * basisVec hpq 2) := by
          rw [← neg_eq_iff_eq_neg.mpr h23]; noncomm_ring
    _ = algebraMap ℝ _ (realCliffordWeight p q (idx3 hpq 0)) *
          (basisVec hpq 1 * basisVec hpq 2) := by rw [he1]
    _ = realCliffordWeight p q (idx3 hpq 0) • (basisVec hpq 1 * basisVec hpq 2) := by
          rw [Algebra.smul_def]

private theorem e₁₂_mul_e₂₃ {p q : ℕ} (hpq : p + q = 3) :
    e₁₂ hpq * e₂₃ hpq = realCliffordWeight p q (idx3 hpq 1) • e₁₃ hpq := by
  have he2 := basisVec_mul_self hpq 1
  rw [e₁₂_def, e₂₃_def, e₁₃_def, e₁_def, e₂_def, e₃_def]
  calc basisVec hpq 0 * basisVec hpq 1 * (basisVec hpq 1 * basisVec hpq 2)
      = basisVec hpq 0 * (basisVec hpq 1 * basisVec hpq 1) * basisVec hpq 2 := by noncomm_ring
    _ = basisVec hpq 0 * algebraMap ℝ _ (realCliffordWeight p q (idx3 hpq 1)) *
          basisVec hpq 2 := by rw [he2]
    _ = realCliffordWeight p q (idx3 hpq 1) • (basisVec hpq 0 * basisVec hpq 2) := by
          rw [← Algebra.commutes, ← Algebra.smul_def, smul_mul_assoc]

private theorem e₂₃_mul_e₁₂ {p q : ℕ} (hpq : p + q = 3) :
    e₂₃ hpq * e₁₂ hpq = -(realCliffordWeight p q (idx3 hpq 1) • e₁₃ hpq) := by
  have h12 := basisVec_mul_comm_neg hpq (by decide : (0 : Fin 3) ≠ 1)
  have h13 := basisVec_mul_comm_neg hpq (by decide : (0 : Fin 3) ≠ 2)
  have h23 := basisVec_mul_comm_neg hpq (by decide : (1 : Fin 3) ≠ 2)
  have he2 := basisVec_mul_self hpq 1
  rw [e₁₂_def, e₂₃_def, e₁₃_def, e₁_def, e₂_def, e₃_def]
  calc basisVec hpq 1 * basisVec hpq 2 * (basisVec hpq 0 * basisVec hpq 1)
      = basisVec hpq 1 * (basisVec hpq 2 * basisVec hpq 0) * basisVec hpq 1 := by noncomm_ring
    _ = -((basisVec hpq 1 * basisVec hpq 0) * (basisVec hpq 2 * basisVec hpq 1)) := by
          rw [← neg_eq_iff_eq_neg.mpr h13]; noncomm_ring
    _ = -(basisVec hpq 0 * (basisVec hpq 1 * basisVec hpq 1) * basisVec hpq 2) := by
          rw [← neg_eq_iff_eq_neg.mpr h12, ← neg_eq_iff_eq_neg.mpr h23]; noncomm_ring
    _ = -(basisVec hpq 0 * algebraMap ℝ _ (realCliffordWeight p q (idx3 hpq 1)) *
          basisVec hpq 2) := by rw [he2]
    _ = -(realCliffordWeight p q (idx3 hpq 1) • (basisVec hpq 0 * basisVec hpq 2)) := by
          rw [← Algebra.commutes, ← Algebra.smul_def, smul_mul_assoc]

/-- Sharp commuting addition law for the Banach-algebra exponential:
`Commute A B → exp (A + B) = exp A * exp B`. -/
theorem exp_add_of_commute {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {A B : 𝔸} (hAB : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  exact NormedSpace.exp_add_of_commute hAB

/-- Refutation of the literal product-argument statement in Eq. `expProperties` (`exp3Brno.tex`,
line 301): in every 3D Clifford algebra `Cl(p, q)` (`p + q = 3`), `A = 1` and `B = 1` commute
yet `exp (A * B) ≠ exp A * exp B`. -/
theorem exp_mul_ne_of_commute_exists (p q : ℕ) (_hpq : p + q = 3) :
    ∃ A B : CliffordAlgebra (realCliffordForm p q),
      Commute A B ∧ NormedSpace.exp (A * B) ≠ NormedSpace.exp A * NormedSpace.exp B := by
  refine ⟨1, 1, Commute.one_left 1, ?_⟩
  intro h
  have hexp1 : NormedSpace.exp (1 : CliffordAlgebra (realCliffordForm p q)) =
      Real.exp 1 • (1 : CliffordAlgebra (realCliffordForm p q)) := by
    simpa using NormedSpace.exp_real_smul_one
      (A := CliffordAlgebra (realCliffordForm p q)) 1
  have hlhs : NormedSpace.exp ((1 : CliffordAlgebra (realCliffordForm p q)) * 1) =
      Real.exp 1 • (1 : CliffordAlgebra (realCliffordForm p q)) := by
    rw [mul_one, hexp1]
  have hrhs : NormedSpace.exp (1 : CliffordAlgebra (realCliffordForm p q)) *
      NormedSpace.exp (1 : CliffordAlgebra (realCliffordForm p q)) =
      Real.exp 2 • (1 : CliffordAlgebra (realCliffordForm p q)) := by
    rw [hexp1, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, ← Real.exp_add,
      one_add_one_eq_two]
  rw [hlhs, hrhs] at h
  have hs := congrArg (scalarCoeff p q) h
  rw [scalarCoeff_smul_one, scalarCoeff_smul_one] at hs
  exact (Real.exp_strictMono (by norm_num : (1 : ℝ) < 2)).ne hs

/-- Negation of the literal biconditional printed in Eq. `expProperties` (`exp3Brno.tex`,
line 301) for every signature `p + q = 3`. -/
theorem not_exp_mul_eq_iff_commute (p q : ℕ) (hpq : p + q = 3) :
    ¬ (∀ A B : CliffordAlgebra (realCliffordForm p q),
        NormedSpace.exp (A * B) = NormedSpace.exp A * NormedSpace.exp B ↔ Commute A B) := by
  intro h
  obtain ⟨A, B, hc, hne⟩ := exp_mul_ne_of_commute_exists p q hpq
  exact hne ((h A B).mpr hc)

private theorem exp_add_counterexample_quat {p q : ℕ}
    (x y z : CliffordAlgebra (realCliffordForm p q))
    (f : CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] ℝ)
    (hx : x * x = -1) (hy : y * y = -1) (hxy : x * y = z) (hyx : y * x = -z)
    (hf : f z ≠ 0) :
    ∃ A B : CliffordAlgebra (realCliffordForm p q),
      NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B ∧ A * B ≠ B * A := by
  let A := (6 * Real.pi) • x
  let B := (8 * Real.pi) • y
  have hsqA : A * A = (-((2 * (3 : ℕ) * Real.pi) ^ 2)) • (1 : _) := by
    dsimp only [A]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hx, smul_neg, ← neg_smul]
    congr 1; push_cast; ring
  have hsqB : B * B = (-((2 * (4 : ℕ) * Real.pi) ^ 2)) • (1 : _) := by
    dsimp only [B]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hy, smul_neg, ← neg_smul]
    congr 1; push_cast; ring
  have hsqAB : (A + B) * (A + B) = (-((2 * (5 : ℕ) * Real.pi) ^ 2)) • (1 : _) := by
    dsimp only [A, B]
    rw [add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hx, hy, hxy, hyx]
    rw [mul_comm (8 * Real.pi) (6 * Real.pi),
      show (-((2 * (5 : ℕ) * Real.pi) ^ 2)) =
        -((6 * Real.pi) * (6 * Real.pi) + (8 * Real.pi) * (8 * Real.pi)) by push_cast; ring]
    module
  refine ⟨A, B, ?_, ?_⟩
  · rw [exp_eq_one_of_sq_eq_neg_two_mul_pi_sq 5 (by decide) hsqAB,
      exp_eq_one_of_sq_eq_neg_two_mul_pi_sq 3 (by decide) hsqA,
      exp_eq_one_of_sq_eq_neg_two_mul_pi_sq 4 (by decide) hsqB, mul_one]
  · intro hcomm
    have hc := congrArg f hcomm
    dsimp only [A, B] at hc
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hxy, hyx, map_smul, map_neg,
      smul_eq_mul, mul_neg] at hc
    rw [mul_comm (8 * Real.pi) (6 * Real.pi)] at hc
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_ne_zero Real.pi_ne_zero
    have hlin : (6 * Real.pi * (8 * Real.pi)) * f z = 0 := by linarith
    rcases mul_eq_zero.mp hlin with h0 | h0
    · nlinarith
    · exact hf h0

private theorem exp_add_counterexample_split {p q : ℕ}
    (x y z : CliffordAlgebra (realCliffordForm p q))
    (f : CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] ℝ)
    (hx : x * x = 1) (hy : y * y = -1) (hxy : x * y = z) (hyx : y * x = -z)
    (hf1 : f 1 = 0) (hfz : f z ≠ 0) :
    ∃ A B : CliffordAlgebra (realCliffordForm p q),
      NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B ∧ A * B ≠ B * A := by
  let A := (2 * Real.pi) • ((24 : ℝ) • x + (25 : ℝ) • y)
  let B := (2 * Real.pi) • y
  have hlin : ∀ c d : ℝ, (c • x + d • y) * (c • x + d • y) =
      (c ^ 2 - d ^ 2) • (1 : CliffordAlgebra (realCliffordForm p q)) := by
    intro c d
    rw [add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hx, hy, hxy, hyx]
    rw [mul_comm d c, show c ^ 2 - d ^ 2 = c * c - d * d by ring]
    module
  have hsqA : A * A = (-((2 * (7 : ℕ) * Real.pi) ^ 2)) • (1 : _) := by
    dsimp only [A]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hlin 24 25, smul_smul]
    congr 1; push_cast; ring
  have hsqB : B * B = (-((2 * (1 : ℕ) * Real.pi) ^ 2)) • (1 : _) := by
    dsimp only [B]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hy, smul_neg, ← neg_smul]
    congr 1; push_cast; ring
  have hAB_eq : A + B = (2 * Real.pi) • ((24 : ℝ) • x + (26 : ℝ) • y) := by
    dsimp only [A, B]
    rw [← smul_add]
    congr 1
    rw [show (26 : ℝ) = 25 + 1 by norm_num]
    module
  have hsqAB : (A + B) * (A + B) = (-((2 * (10 : ℕ) * Real.pi) ^ 2)) • (1 : _) := by
    rw [hAB_eq, smul_mul_assoc, mul_smul_comm, smul_smul, hlin 24 26, smul_smul]
    congr 1; push_cast; ring
  refine ⟨A, B, ?_, ?_⟩
  · rw [exp_eq_one_of_sq_eq_neg_two_mul_pi_sq 10 (by decide) hsqAB,
      exp_eq_one_of_sq_eq_neg_two_mul_pi_sq 7 (by decide) hsqA,
      exp_eq_one_of_sq_eq_neg_two_mul_pi_sq 1 (by decide) hsqB, mul_one]
  · intro hcomm
    have hc := congrArg f hcomm
    dsimp only [A, B] at hc
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_smul, hy, hxy, hyx,
      map_add, map_smul, map_neg, hf1, smul_eq_mul, mul_zero, mul_neg, neg_zero, add_zero] at hc
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_ne_zero Real.pi_ne_zero
    have hlin2 : (2 * Real.pi * (2 * Real.pi) * 24) * f z = 0 := by linarith
    rcases mul_eq_zero.mp hlin2 with h0 | h0
    · nlinarith
    · exact hfz h0

/-- Refutation of the converse of the exponential addition law across all four 3D signatures
`p + q = 3`: there exist noncommuting multivectors `A, B` with `exp (A + B) = exp A * exp B`. -/
theorem exp_add_eq_mul_not_commute_exists (p q : ℕ) (hpq : p + q = 3) :
    ∃ A B : CliffordAlgebra (realCliffordForm p q),
      NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B ∧ A * B ≠ B * A := by
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
  · obtain rfl : q = 3 := by omega
    exact exp_add_counterexample_quat (e₁₂ hpq) (e₁₃ hpq) (e₂₃ hpq) (bivecCoord₂₃ hpq)
      (by rw [e₁₂_mul_self, realCliffordWeight_03, realCliffordWeight_03]; norm_num)
      (by rw [e₁₃_mul_self, realCliffordWeight_03, realCliffordWeight_03]; norm_num)
      (by rw [e₁₂_mul_e₁₃, realCliffordWeight_03]; simp)
      (by rw [e₁₃_mul_e₁₂, realCliffordWeight_03]; simp)
      (by rw [bivecCoord₂₃_e₂₃]; norm_num)
  · obtain rfl : q = 2 := by omega
    exact exp_add_counterexample_split (e₁₂ hpq) (e₂₃ hpq) (-e₁₃ hpq) (bivecCoord₁₃ hpq)
      (by rw [e₁₂_mul_self, realCliffordWeight_12, realCliffordWeight_12]; norm_num)
      (by rw [e₂₃_mul_self, realCliffordWeight_12, realCliffordWeight_12]; norm_num)
      (by rw [e₁₂_mul_e₂₃, realCliffordWeight_12]; simp)
      (by rw [e₂₃_mul_e₁₂, realCliffordWeight_12]; simp)
      (bivecCoord₁₃_one hpq) (by rw [map_neg, bivecCoord₁₃_e₁₃]; norm_num)
  · obtain rfl : q = 1 := by omega
    exact exp_add_counterexample_split (e₁₃ hpq) (e₁₂ hpq) (e₂₃ hpq) (bivecCoord₂₃ hpq)
      (by rw [e₁₃_mul_self, realCliffordWeight_21, realCliffordWeight_21]; norm_num)
      (by rw [e₁₂_mul_self, realCliffordWeight_21, realCliffordWeight_21]; norm_num)
      (by rw [e₁₃_mul_e₁₂, realCliffordWeight_21]; simp)
      (by rw [e₁₂_mul_e₁₃, realCliffordWeight_21]; simp)
      (bivecCoord₂₃_one hpq) (by rw [bivecCoord₂₃_e₂₃]; norm_num)
  · obtain rfl : q = 0 := by omega
    exact exp_add_counterexample_quat (e₁₂ hpq) (e₁₃ hpq) (-e₂₃ hpq) (bivecCoord₂₃ hpq)
      (by rw [e₁₂_mul_self, realCliffordWeight_30, realCliffordWeight_30]; norm_num)
      (by rw [e₁₃_mul_self, realCliffordWeight_30, realCliffordWeight_30]; norm_num)
      (by rw [e₁₂_mul_e₁₃, realCliffordWeight_30]; simp)
      (by rw [e₁₃_mul_e₁₂, realCliffordWeight_30]; simp)
      (by rw [map_neg, bivecCoord₂₃_e₂₃]; norm_num)

/-- Negation of the biconditional `exp (A + B) = exp A * exp B ↔ Commute A B` in every 3D
Clifford algebra `Cl(p, q)` (`p + q = 3`). -/
theorem not_exp_add_eq_iff_commute (p q : ℕ) (hpq : p + q = 3) :
    ¬ (∀ A B : CliffordAlgebra (realCliffordForm p q),
        NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B ↔ Commute A B) := by
  intro h
  obtain ⟨A, B, hexp, hne⟩ := exp_add_eq_mul_not_commute_exists p q hpq
  exact hne ((h A B).mp hexp)

end AdditionLawAndErrata

section InvolutionsAndConjugation

private theorem reverse_pow {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {Q : QuadraticForm R V} (A : CliffordAlgebra Q) (n : ℕ) :
    reverse (A ^ n) = (reverse A) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, reverse.map_mul, ih, pow_succ']

/-- Clifford reversion commutes with `NormedSpace.exp` (Eq. `expProperties`, line 302). -/
theorem reverse_exp {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    reverse (NormedSpace.exp A) = NormedSpace.exp (reverse A) := by
  let L : CliffordAlgebra (realCliffordForm p q) →L[ℝ]
      CliffordAlgebra (realCliffordForm p q) :=
    { toLinearMap := reverse
      cont := continuous_reverse (realCliffordForm p q) }
  let +nondep : NormedAlgebra ℚ (CliffordAlgebra (realCliffordForm p q)) :=
    .restrictScalars ℚ ℝ _
  have hsA : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • A ^ n) (NormedSpace.exp A) :=
    NormedSpace.exp_series_hasSum_exp' A
  have hsRevA : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (reverse A) ^ n)
      (NormedSpace.exp (reverse A)) :=
    NormedSpace.exp_series_hasSum_exp' (reverse A)
  have hL : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (reverse A) ^ n)
      (reverse (NormedSpace.exp A)) := by
    refine (L.hasSum hsA).congr_fun fun n ↦ ?_
    dsimp only [L]
    simp only [ContinuousLinearMap.coe_mk', map_smul, reverse_pow]
  exact hL.unique hsRevA

/-- Clifford grade involution commutes with `NormedSpace.exp` (Eq. `expProperties`, line 302). -/
theorem involute_exp {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    involute (NormedSpace.exp A) = NormedSpace.exp (involute A) := by
  let +nondep : NormedAlgebra ℚ (CliffordAlgebra (realCliffordForm p q)) :=
    .restrictScalars ℚ ℝ _
  exact NormedSpace.map_exp (involute (Q := realCliffordForm p q)).toRingHom
    (continuous_involute (realCliffordForm p q)) A

/-- Clifford conjugation `star` commutes with `NormedSpace.exp`
(Eq. `expProperties`, line 302). -/
theorem star_exp {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    star (NormedSpace.exp A) = NormedSpace.exp (star A) := by
  rw [star_def, star_def, involute_exp, reverse_exp]

/-- Inner conjugation by a unit commutes with `NormedSpace.exp`
(Eq. `expProperties`, line 304). -/
theorem conj_exp_of_units {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (V : 𝔸ˣ) (A : 𝔸) :
    (V : 𝔸) * NormedSpace.exp A * ↑V⁻¹ = NormedSpace.exp ((V : 𝔸) * A * ↑V⁻¹) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  exact (NormedSpace.exp_units_conj V A).symm

/-- Inner conjugation by an explicitly inverted element commutes with `NormedSpace.exp`. -/
theorem conj_exp_of_inv {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {V W : 𝔸} (hL : V * W = 1) (hR : W * V = 1) (A : 𝔸) :
    V * NormedSpace.exp A * W = NormedSpace.exp (V * A * W) :=
  conj_exp_of_units ⟨V, W, hL, hR⟩ A

/-- Inner conjugation by an element satisfying `IsUnit V` commutes with `NormedSpace.exp`. -/
theorem conj_exp_of_isUnit {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {V : 𝔸} (hV : IsUnit V) (A : 𝔸) :
    V * NormedSpace.exp A * ↑(hV.unit)⁻¹ = NormedSpace.exp (V * A * ↑(hV.unit)⁻¹) :=
  conj_exp_of_units hV.unit A

end InvolutionsAndConjugation

section PowerScalingAndHorner

/-- Power/root scaling identity `exp A = (exp (m⁻¹ • A)) ^ m` for `m ≠ 0`
(`exp3Brno.tex`, line 308 and footnote line 353). -/
theorem exp_eq_exp_div_pow {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) {m : ℕ} (hm : m ≠ 0) :
    NormedSpace.exp A = (NormedSpace.exp (((m : ℝ)⁻¹) • A)) ^ m := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  rw [← NormedSpace.exp_nsmul m (((m : ℝ)⁻¹) • A), ← Nat.cast_smul_eq_nsmul ℝ m, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm), one_smul]

/-- Convergence of the `m`-th power of scaled Horner iterates to `NormedSpace.exp A` when
`m ≠ 0` (`exp3Brno.tex`, footnote line 353). -/
theorem tendsto_hornerExp_div_pow {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A : 𝔸) {m : ℕ} (hm : m ≠ 0) :
    Filter.Tendsto (fun n ↦ (hornerExp (((m : ℝ)⁻¹) • A) n) ^ m)
      Filter.atTop (𝓝 (NormedSpace.exp A)) := by
  rw [exp_eq_exp_div_pow A hm]
  exact (tendsto_hornerExp (((m : ℝ)⁻¹) • A)).pow m

end PowerScalingAndHorner

section TrigAndHyperbolicIdentities

private theorem norm_pow_le_max_one {𝔸 : Type*} [NormedRing 𝔸] (X : 𝔸) (m : ℕ) :
    ‖X ^ m‖ ≤ max ‖(1 : 𝔸)‖ 1 * ‖X‖ ^ m := by
  cases m with
  | zero => simp
  | succ k =>
      calc ‖X ^ (k + 1)‖
          ≤ ‖X‖ ^ (k + 1) := norm_pow_le' X k.succ_pos
        _ = 1 * ‖X‖ ^ (k + 1) := (one_mul _).symm
        _ ≤ max ‖(1 : 𝔸)‖ 1 * ‖X‖ ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private theorem commute_smul_pow {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] (A : 𝔸) (s t : ℝ)
    (j k : ℕ) : Commute ((s • A) ^ j) ((t • A) ^ k) :=
  ((((Commute.refl A).smul_left s).smul_right t).pow_left j).pow_right k

/-- Even parity of `clCos`: `clCos (-A) = clCos A`. -/
@[simp]
theorem clCos_neg {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] (A : 𝔸) :
    clCos (-A) = clCos A := by
  rw [clCos_def, clCos_def]
  refine tsum_congr fun n ↦ ?_
  rw [pow_mul, neg_sq, ← pow_mul]

/-- Odd parity of `clSin`: `clSin (-A) = -clSin A`. -/
@[simp]
theorem clSin_neg {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalAddGroup 𝔸] [T2Space 𝔸] (A : 𝔸) :
    clSin (-A) = -clSin A := by
  rw [clSin_def, clSin_def, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rw [pow_succ, pow_mul, neg_sq, ← pow_mul, mul_neg, ← pow_succ, smul_neg]

/-- Even parity of `clCosh`: `clCosh (-A) = clCosh A`. -/
@[simp]
theorem clCosh_neg {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] (A : 𝔸) :
    clCosh (-A) = clCosh A := by
  rw [clCosh_def, clCosh_def, neg_neg, add_comm]

/-- Odd parity of `clSinh`: `clSinh (-A) = -clSinh A`. -/
@[simp]
theorem clSinh_neg {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] (A : 𝔸) :
    clSinh (-A) = -clSinh A := by
  rw [clSinh_def, clSinh_def, neg_neg, ← neg_sub, smul_neg]

/-- Decomposition `exp A = clCosh A + clSinh A`. -/
theorem exp_eq_clCosh_add_clSinh {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] (A : 𝔸) :
    NormedSpace.exp A = clCosh A + clSinh A := by
  rw [clCosh_def, clSinh_def, ← smul_add, add_add_sub_cancel, ← two_smul ℝ (NormedSpace.exp A),
    smul_smul]
  norm_num

/-- Decomposition `exp (-A) = clCosh A - clSinh A`. -/
theorem exp_neg_eq_clCosh_sub_clSinh {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] (A : 𝔸) :
    NormedSpace.exp (-A) = clCosh A - clSinh A := by
  rw [clCosh_def, clSinh_def, ← smul_sub, add_sub_sub_cancel,
    ← two_smul ℝ (NormedSpace.exp (-A)), smul_smul]
  norm_num

/-- Summability of the `clCos` power series in a real Banach algebra. -/
theorem summable_clCos {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) :
    Summable (fun n : ℕ ↦ ((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) • A ^ (2 * n)) := by
  let C : ℝ := max ‖(1 : 𝔸)‖ 1
  refine Summable.of_norm_bounded
    (g := fun n : ℕ ↦ C * (‖A‖ ^ (2 * n) / ((2 * n).factorial : ℝ)))
    ((Real.hasSum_cosh ‖A‖).summable.mul_left C) fun n ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    Nat.abs_cast, one_div_mul_eq_div, mul_div_assoc']
  refine div_le_div_of_nonneg_right (norm_pow_le_max_one A (2 * n)) (by positivity)

/-- Summability of the `clSin` power series in a real Banach algebra. -/
theorem summable_clSin {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) :
    Summable (fun n : ℕ ↦ ((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) • A ^ (2 * n + 1)) := by
  let C : ℝ := max ‖(1 : 𝔸)‖ 1
  refine Summable.of_norm_bounded
    (g := fun n : ℕ ↦ C * (‖A‖ ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)))
    ((Real.hasSum_sinh ‖A‖).summable.mul_left C) fun n ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    Nat.abs_cast, one_div_mul_eq_div, mul_div_assoc']
  refine div_le_div_of_nonneg_right (norm_pow_le_max_one A (2 * n + 1)) (by positivity)

/-- Any element `A` commutes with `clCos (t • A)`. -/
theorem commute_self_clCos_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A : 𝔸) (t : ℝ) : Commute A (clCos (t • A)) := by
  rw [clCos_def]
  refine Commute.tsum_right A fun n ↦ ?_
  exact (((Commute.refl A).smul_right t).pow_right (2 * n)).smul_right _

/-- Any element `A` commutes with `clSin (t • A)`. -/
theorem commute_self_clSin_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A : 𝔸) (t : ℝ) : Commute A (clSin (t • A)) := by
  rw [clSin_def]
  refine Commute.tsum_right A fun n ↦ ?_
  exact (((Commute.refl A).smul_right t).pow_right (2 * n + 1)).smul_right _

/-- `clCos (s • A)` and `clCos (t • A)` commute. -/
theorem commute_clCos_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A : 𝔸) (s t : ℝ) : Commute (clCos (s • A)) (clCos (t • A)) := by
  rw [clCos_def, clCos_def]
  refine Commute.tsum_right _ fun m ↦ ?_
  refine (Commute.tsum_right _ fun n ↦ ?_).symm
  exact ((commute_smul_pow A t s (2 * m) (2 * n)).smul_left
    ((-1 : ℝ) ^ m / ((2 * m).factorial : ℝ))).smul_right
    ((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ))

/-- `clSin (s • A)` and `clSin (t • A)` commute. -/
theorem commute_clSin_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A : 𝔸) (s t : ℝ) : Commute (clSin (s • A)) (clSin (t • A)) := by
  rw [clSin_def, clSin_def]
  refine Commute.tsum_right _ fun m ↦ ?_
  refine (Commute.tsum_right _ fun n ↦ ?_).symm
  exact ((commute_smul_pow A t s (2 * m + 1) (2 * n + 1)).smul_left
    ((-1 : ℝ) ^ m / ((2 * m + 1).factorial : ℝ))).smul_right
    ((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ))

/-- `clSin (s • A)` and `clCos (t • A)` commute. -/
theorem commute_clSin_smul_clCos_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A : 𝔸) (s t : ℝ) : Commute (clSin (s • A)) (clCos (t • A)) := by
  rw [clSin_def, clCos_def]
  refine Commute.tsum_right _ fun m ↦ ?_
  refine (Commute.tsum_right _ fun n ↦ ?_).symm
  exact ((commute_smul_pow A t s (2 * m) (2 * n + 1)).smul_left
    ((-1 : ℝ) ^ m / ((2 * m).factorial : ℝ))).smul_right
    ((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ))

/-- `A` commutes with `clCos A`. -/
theorem commute_self_clCos {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A : 𝔸) : Commute A (clCos A) := by
  simpa using commute_self_clCos_smul A 1

/-- `A` commutes with `clSin A`. -/
theorem commute_self_clSin {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A : 𝔸) : Commute A (clSin A) := by
  simpa using commute_self_clSin_smul A 1

/-- `A` commutes with `clCosh A`. -/
theorem commute_self_clCosh {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A : 𝔸) : Commute A (clCosh A) := by
  rw [clCosh_def]
  exact ((Commute.refl A).exp_right.add_right (Commute.refl A).neg_right.exp_right).smul_right _

/-- `A` commutes with `clSinh A`. -/
theorem commute_self_clSinh {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A : 𝔸) : Commute A (clSinh A) := by
  rw [clSinh_def]
  exact ((Commute.refl A).exp_right.sub_right (Commute.refl A).neg_right.exp_right).smul_right _

/-- `clSin A` and `clCos A` commute (`exp3Brno.tex`, line 328). -/
theorem commute_clSin_clCos {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A : 𝔸) : Commute (clSin A) (clCos A) := by
  simpa using commute_clSin_smul_clCos_smul A 1 1

/-- `clSinh A` and `clCosh A` commute (`exp3Brno.tex`, line 329). -/
theorem commute_clSinh_clCosh {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A : 𝔸) : Commute (clSinh A) (clCosh A) := by
  rw [clSinh_def, clCosh_def]
  have h1 : Commute (NormedSpace.exp A) (NormedSpace.exp (-A)) :=
    (Commute.refl A).neg_right.exp
  exact (((Commute.refl (NormedSpace.exp A)).sub_left h1.symm).add_right
    (h1.sub_left (Commute.refl _))).smul_left _ |>.smul_right _

/-- Termwise derivative of `s ↦ clCos (s • A)` in a real Banach algebra:
`(d/ds) clCos (s • A) = -(A * clSin (s • A))`. -/
theorem hasDerivAt_clCos_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ clCos (s • A)) (-(A * clSin (t • A))) t := by
  let g : ℕ → ℝ → 𝔸 :=
    fun n s ↦ ((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) • (s • A) ^ (2 * n)
  let g' : ℕ → ℝ → 𝔸
    | 0, _ => 0
    | k + 1, s =>
        -(A * (((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) • (s • A) ^ (2 * k + 1)))
  let R : ℝ := |t| + 1
  have hR : 0 < R := by positivity
  let u : ℕ → ℝ := fun n ↦ match n with
    | 0 => 0
    | k + 1 => ‖A‖ * ((R * ‖A‖) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (Real.hasSum_sinh (R * ‖A‖)).summable.mul_left ‖A‖
  have hg : ∀ n y, y ∈ Metric.ball (0 : ℝ) R → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    cases n with
    | zero =>
        simp only [g, g', mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
        exact hasDerivAt_const y (1 : 𝔸)
    | succ k =>
        have hfun : g (k + 1) = fun s : ℝ ↦
            (((-1 : ℝ) ^ (k + 1) / ((2 * (k + 1)).factorial : ℝ)) * s ^ (2 * k + 2)) •
              A ^ (2 * k + 2) := by
          ext s
          dsimp only [g]
          rw [smul_pow, smul_smul, show 2 * (k + 1) = 2 * k + 2 by omega]
        rw [hfun]
        have hd : HasDerivAt (fun s : ℝ ↦
            ((-1 : ℝ) ^ (k + 1) / ((2 * (k + 1)).factorial : ℝ)) * s ^ (2 * k + 2))
            (-((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) * y ^ (2 * k + 1))) y := by
          have hp := (hasDerivAt_pow (2 * k + 2) y).const_mul
            ((-1 : ℝ) ^ (k + 1) / ((2 * (k + 1)).factorial : ℝ))
          refine hp.congr_deriv ?_
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, pow_succ]
          push_cast
          field_simp
          ring
        refine (hd.smul_const (A ^ (2 * k + 2))).congr_deriv ?_
        dsimp only [g']
        rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ' A (2 * k + 1), smul_pow,
          smul_smul, mul_smul_comm, neg_smul]
  have hg' : ∀ n y, y ∈ Metric.ball (0 : ℝ) R → ‖g' n y‖ ≤ u n := by
    intro n y hy
    cases n with
    | zero => simp [g', u]
    | succ k =>
        dsimp only [g', u]
        rw [norm_neg]
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg A))
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          Nat.abs_cast, one_div_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hyR : ‖y‖ ≤ R := by
          rw [Metric.mem_ball, dist_zero_right] at hy
          exact hy.le
        have hpow : ‖(y • A) ^ (2 * k + 1)‖ ≤ ‖y • A‖ ^ (2 * k + 1) :=
          norm_pow_le' _ (Nat.succ_pos _)
        refine hpow.trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right hyR (norm_nonneg A)
  have hg0 : Summable fun n ↦ g n 0 := by
    refine summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn
    dsimp only [g]
    rw [zero_smul, zero_pow (by omega), smul_zero]
  have ht_mem : t ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    linarith
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hg hg' (Metric.mem_ball_self hR) hg0 ht_mem
  have heq : (fun s : ℝ ↦ clCos (s • A)) = fun s : ℝ ↦ ∑' n : ℕ, g n s := by
    ext s; exact clCos_def (s • A)
  rw [← heq] at hderiv
  refine hderiv.congr_deriv ?_
  have hsum_g' : Summable (fun n : ℕ ↦ g' n t) :=
    .of_norm_bounded hu fun n ↦ hg' n t ht_mem
  rw [hsum_g'.tsum_eq_zero_add]
  dsimp only [g']
  rw [zero_add, tsum_neg, (summable_clSin (t • A)).tsum_mul_left A, ← clSin_def]

/-- Termwise derivative of `s ↦ clSin (s • A)` in a real Banach algebra:
`(d/ds) clSin (s • A) = A * clCos (s • A)`. -/
theorem hasDerivAt_clSin_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ clSin (s • A)) (A * clCos (t • A)) t := by
  let h : ℕ → ℝ → 𝔸 :=
    fun n s ↦ ((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) • (s • A) ^ (2 * n + 1)
  let h' : ℕ → ℝ → 𝔸 :=
    fun n s ↦ A * (((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) • (s • A) ^ (2 * n))
  let R : ℝ := |t| + 1
  have hR : 0 < R := by positivity
  let C : ℝ := max ‖(1 : 𝔸)‖ 1
  let v : ℕ → ℝ :=
    fun n ↦ ‖A‖ * C * ((R * ‖A‖) ^ (2 * n) / ((2 * n).factorial : ℝ))
  have hv : Summable v :=
    (Real.hasSum_cosh (R * ‖A‖)).summable.mul_left (‖A‖ * C)
  have hh : ∀ n y, y ∈ Metric.ball (0 : ℝ) R → HasDerivAt (h n) (h' n y) y := by
    intro n y _
    have hfun : h n = fun s : ℝ ↦
        (((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) * s ^ (2 * n + 1)) •
          A ^ (2 * n + 1) := by
      ext s
      dsimp only [h]
      rw [smul_pow, smul_smul]
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦
        ((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) * s ^ (2 * n + 1))
        ((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ) * y ^ (2 * n)) y := by
      have hp := (hasDerivAt_pow (2 * n + 1) y).const_mul
        ((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ))
      refine hp.congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    refine (hd.smul_const (A ^ (2 * n + 1))).congr_deriv ?_
    dsimp only [h']
    rw [pow_succ' A (2 * n), smul_pow, smul_smul, mul_smul_comm]
  have hh' : ∀ n y, y ∈ Metric.ball (0 : ℝ) R → ‖h' n y‖ ≤ v n := by
    intro n y hy
    dsimp only [h', v]
    rw [mul_assoc]
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg A))
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      Nat.abs_cast, one_div_mul_eq_div, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hyR : ‖y‖ ≤ R := by
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact hy.le
    refine (norm_pow_le_max_one (y • A) (2 * n)).trans ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (by positivity)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hyR (norm_nonneg A)
  have hh0 : Summable fun n ↦ h n 0 := by
    have hz : (fun n : ℕ ↦ h n 0) = 0 := by
      ext n
      dsimp only [h]
      rw [zero_smul, zero_pow (Nat.succ_ne_zero _), smul_zero, Pi.zero_apply]
    rw [hz]
    exact summable_zero
  have ht_mem : t ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    linarith
  have hderiv := hasDerivAt_tsum_of_isPreconnected hv Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hh hh' (Metric.mem_ball_self hR) hh0 ht_mem
  have heq : (fun s : ℝ ↦ clSin (s • A)) = fun s : ℝ ↦ ∑' n : ℕ, h n s := by
    ext s; exact clSin_def (s • A)
  rw [← heq] at hderiv
  refine hderiv.congr_deriv ?_
  dsimp only [h']
  rw [(summable_clCos (t • A)).tsum_mul_left A, ← clCos_def]

/-- Pythagorean identity `clCos A ^ 2 + clSin A ^ 2 = 1` in a real Banach algebra
(`exp3Brno.tex`, line 320). -/
theorem clCos_sq_add_clSin_sq {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) :
    clCos A ^ 2 + clSin A ^ 2 = 1 := by
  let F : ℝ → 𝔸 := fun t ↦ clCos (t • A) ^ 2 + clSin (t • A) ^ 2
  have hF : ∀ t : ℝ, HasDerivAt F 0 t := by
    intro t
    have hc := hasDerivAt_clCos_smul A t
    have hs := hasDerivAt_clSin_smul A t
    have hc2 : HasDerivAt (fun s : ℝ ↦ clCos (s • A) ^ 2)
        (-(A * clSin (t • A)) * clCos (t • A) + clCos (t • A) * (-(A * clSin (t • A)))) t := by
      simpa only [sq] using hc.fun_mul hc
    have hs2 : HasDerivAt (fun s : ℝ ↦ clSin (s • A) ^ 2)
        ((A * clCos (t • A)) * clSin (t • A) + clSin (t • A) * (A * clCos (t • A))) t := by
      simpa only [sq] using hs.fun_mul hs
    refine (hc2.add hs2).congr_deriv ?_
    have hcs : clSin (t • A) * clCos (t • A) = clCos (t • A) * clSin (t • A) :=
      commute_clSin_clCos (t • A)
    have hAc : A * clCos (t • A) = clCos (t • A) * A := commute_self_clCos_smul A t
    have hAs : A * clSin (t • A) = clSin (t • A) * A := commute_self_clSin_smul A t
    rw [mul_neg, neg_mul, ← mul_assoc (clCos _), ← hAc, ← mul_assoc (clSin _), ← hAs,
      mul_assoc A (clCos _), ← hcs, mul_assoc A (clSin _), hcs]
    abel
  have hdiff : Differentiable ℝ F := fun t ↦ (hF t).differentiableAt
  have hconst := is_const_of_deriv_eq_zero hdiff (fun t ↦ (hF t).deriv) 1 0
  simpa [F] using hconst

/-- Hyperbolic identity `clCosh A ^ 2 - clSinh A ^ 2 = 1` in a real Banach algebra
(`exp3Brno.tex`, line 320). -/
theorem clCosh_sq_sub_clSinh_sq {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) :
    clCosh A ^ 2 - clSinh A ^ 2 = 1 := by
  have hcomm : Commute (clCosh A) (clSinh A) := (commute_clSinh_clCosh A).symm
  have hfactor : clCosh A ^ 2 - clSinh A ^ 2 = (clCosh A + clSinh A) * (clCosh A - clSinh A) := by
    rw [sq, sq, add_mul, mul_sub, mul_sub, hcomm.eq]
    abel
  rw [hfactor, ← exp_eq_clCosh_add_clSinh, ← exp_neg_eq_clCosh_sub_clSinh,
    ← exp_add_of_commute (Commute.refl A).neg_right, add_neg_cancel, NormedSpace.exp_zero]

/-- Cosine addition formula `clCos ((s + t) • A) = clCos (s • A) * clCos (t • A) -
clSin (s • A) * clSin (t • A)` for scalar multiples of a fixed element `A`. -/
theorem clCos_add_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) (s t : ℝ) :
    clCos ((s + t) • A) = clCos (s • A) * clCos (t • A) - clSin (s • A) * clSin (t • A) := by
  let u := s + t
  let F : ℝ → 𝔸 := fun r ↦
    clCos ((u - r) • A) * clCos (r • A) - clSin ((u - r) • A) * clSin (r • A)
  have hF : ∀ r : ℝ, HasDerivAt F 0 r := by
    intro r
    have hsub : HasDerivAt (fun x : ℝ ↦ u - x) (-1) r := by
      simpa using (hasDerivAt_const r u).fun_sub (hasDerivAt_id r)
    have hc1 : HasDerivAt (fun x : ℝ ↦ clCos ((u - x) • A)) (A * clSin ((u - r) • A)) r :=
      ((hasDerivAt_clCos_smul A (u - r)).scomp r hsub).congr_deriv (by simp)
    have hs1 : HasDerivAt (fun x : ℝ ↦ clSin ((u - x) • A)) (-(A * clCos ((u - r) • A))) r :=
      ((hasDerivAt_clSin_smul A (u - r)).scomp r hsub).congr_deriv (by simp)
    have hc2 := hasDerivAt_clCos_smul A r
    have hs2 := hasDerivAt_clSin_smul A r
    refine ((hc1.fun_mul hc2).sub (hs1.fun_mul hs2)).congr_deriv ?_
    have hAc1 := commute_self_clCos_smul A (u - r)
    have hAs1 := commute_self_clSin_smul A (u - r)
    rw [mul_neg, neg_mul, ← mul_assoc (clCos _), ← hAc1.eq, ← mul_assoc (clSin _), ← hAs1.eq]
    noncomm_ring
  have hdiff : Differentiable ℝ F := fun r ↦ (hF r).differentiableAt
  have hconst := is_const_of_deriv_eq_zero hdiff (fun r ↦ (hF r).deriv) 0 t
  have hu : u - t = s := by simp [u]
  simpa [F, u, hu] using hconst

/-- Sine addition formula `clSin ((s + t) • A) = clSin (s • A) * clCos (t • A) +
clCos (s • A) * clSin (t • A)` for scalar multiples of a fixed element `A`. -/
theorem clSin_add_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) (s t : ℝ) :
    clSin ((s + t) • A) = clSin (s • A) * clCos (t • A) + clCos (s • A) * clSin (t • A) := by
  let u := s + t
  let F : ℝ → 𝔸 := fun r ↦
    clSin ((u - r) • A) * clCos (r • A) + clCos ((u - r) • A) * clSin (r • A)
  have hF : ∀ r : ℝ, HasDerivAt F 0 r := by
    intro r
    have hsub : HasDerivAt (fun x : ℝ ↦ u - x) (-1) r := by
      simpa using (hasDerivAt_const r u).fun_sub (hasDerivAt_id r)
    have hc1 : HasDerivAt (fun x : ℝ ↦ clCos ((u - x) • A)) (A * clSin ((u - r) • A)) r :=
      ((hasDerivAt_clCos_smul A (u - r)).scomp r hsub).congr_deriv (by simp)
    have hs1 : HasDerivAt (fun x : ℝ ↦ clSin ((u - x) • A)) (-(A * clCos ((u - r) • A))) r :=
      ((hasDerivAt_clSin_smul A (u - r)).scomp r hsub).congr_deriv (by simp)
    have hc2 := hasDerivAt_clCos_smul A r
    have hs2 := hasDerivAt_clSin_smul A r
    refine ((hs1.fun_mul hc2).add (hc1.fun_mul hs2)).congr_deriv ?_
    have hAc1 := commute_self_clCos_smul A (u - r)
    have hAs1 := commute_self_clSin_smul A (u - r)
    rw [mul_neg, neg_mul, ← mul_assoc (clSin _), ← hAs1.eq, ← mul_assoc (clCos _), ← hAc1.eq]
    noncomm_ring
  have hdiff : Differentiable ℝ F := fun r ↦ (hF r).differentiableAt
  have hconst := is_const_of_deriv_eq_zero hdiff (fun r ↦ (hF r).deriv) 0 t
  have hu : u - t = s := by simp [u]
  simpa [F, u, hu] using hconst

/-- Double-angle sine identity `clSin (2 • A) = 2 • (clSin A * clCos A)`
(`exp3Brno.tex`, line 322). -/
theorem clSin_two_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) :
    clSin ((2 : ℝ) • A) = (2 : ℝ) • (clSin A * clCos A) := by
  have h := clSin_add_smul A 1 1
  rw [one_add_one_eq_two, one_smul] at h
  rw [h, (commute_clSin_clCos A).eq, two_smul]

/-- Commuted double-angle sine identity `clSin (2 • A) = 2 • (clCos A * clSin A)`
(`exp3Brno.tex`, line 322). -/
theorem clSin_two_smul' {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) :
    clSin ((2 : ℝ) • A) = (2 : ℝ) • (clCos A * clSin A) := by
  rw [clSin_two_smul, (commute_clSin_clCos A).eq]

/-- Double-angle cosine identity `clCos (2 • A) = clCos A ^ 2 - clSin A ^ 2`
(`exp3Brno.tex`, line 323). -/
theorem clCos_two_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) :
    clCos ((2 : ℝ) • A) = clCos A ^ 2 - clSin A ^ 2 := by
  have h := clCos_add_smul A 1 1
  rw [one_add_one_eq_two, one_smul] at h
  rw [h, sq, sq]

/-- Euler-type decomposition `exp (J * A) = clCos A + J * clSin A` for any commuting `J` with
`J * J = -1` in a real Banach algebra. -/
theorem exp_mul_of_commute_of_sq_eq_neg_one {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {J A : 𝔸} (hJA : Commute J A) (hJ : J * J = -1) :
    NormedSpace.exp (J * A) = clCos A + J * clSin A := by
  have hsq : (J * A) ^ 2 = -(A ^ 2) := by
    calc (J * A) ^ 2 = J * (A * J) * A := by noncomm_ring
      _ = (J * J) * (A * A) := by rw [← hJA.eq]; noncomm_ring
      _ = -(A ^ 2) := by rw [hJ, neg_one_mul, sq]
  have heven : ∀ n : ℕ, (J * A) ^ (2 * n) = (-1 : ℝ) ^ n • A ^ (2 * n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Nat.mul_succ, pow_add, ih, hsq, smul_mul_assoc, mul_neg, smul_neg, ← neg_smul,
          ← pow_add, pow_succ' (-1 : ℝ) n, neg_one_mul]
  have hodd : ∀ n : ℕ, (J * A) ^ (2 * n + 1) = J * ((-1 : ℝ) ^ n • A ^ (2 * n + 1)) := by
    intro n
    have hcomm_even : Commute (A ^ (2 * n)) J := (hJA.symm).pow_left (2 * n)
    calc (J * A) ^ (2 * n + 1) = (J * A) ^ (2 * n) * (J * A) := pow_succ _ _
      _ = ((-1 : ℝ) ^ n • A ^ (2 * n)) * (J * A) := by rw [heven n]
      _ = (-1 : ℝ) ^ n • (A ^ (2 * n) * J * A) := by rw [smul_mul_assoc, mul_assoc]
      _ = (-1 : ℝ) ^ n • (J * (A ^ (2 * n) * A)) := by rw [hcomm_even.eq, mul_assoc]
      _ = J * ((-1 : ℝ) ^ n • A ^ (2 * n + 1)) := by rw [mul_smul_comm, ← pow_succ]
  have hs1 : HasSum (fun n : ℕ ↦ (((2 * n).factorial : ℝ)⁻¹) • (J * A) ^ (2 * n)) (clCos A) := by
    rw [clCos_def]
    refine (summable_clCos A).hasSum.congr_fun fun n ↦ ?_
    rw [heven n, smul_smul, div_eq_inv_mul, mul_comm]
  have hs2 : HasSum (fun n : ℕ ↦ (((2 * n + 1).factorial : ℝ)⁻¹) • (J * A) ^ (2 * n + 1))
      (J * clSin A) := by
    rw [clSin_def]
    refine ((summable_clSin A).hasSum.mul_left J).congr_fun fun n ↦ ?_
    rw [hodd n, mul_smul_comm, mul_smul_comm, smul_smul, div_eq_inv_mul, mul_comm]
  have hs := HasSum.even_add_odd
    (f := fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (J * A) ^ k) hs1 hs2
  have hexp : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (J * A) ^ k)
      (NormedSpace.exp (J * A)) := by
    let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
    exact NormedSpace.exp_series_hasSum_exp' (J * A)
  exact hexp.unique hs

/-- Expressing `clCos A` via exponentials when `J` commutes with `A` and `J * J = -1`
(`exp3Brno.tex`, line 830). -/
theorem clCos_eq_of_sq_eq_neg_one {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {J A : 𝔸} (hJA : Commute J A) (hJ : J * J = -1) :
    clCos A = (1 / 2 : ℝ) • (NormedSpace.exp (J * A) + NormedSpace.exp (-(J * A))) := by
  have h1 := exp_mul_of_commute_of_sq_eq_neg_one hJA hJ
  have h2 := exp_mul_of_commute_of_sq_eq_neg_one hJA.neg_right hJ
  rw [mul_neg, clCos_neg, clSin_neg, mul_neg] at h2
  have hsum : NormedSpace.exp (J * A) + NormedSpace.exp (-(J * A)) = (2 : ℝ) • clCos A := by
    rw [h1, h2, two_smul]; abel
  rw [hsum, smul_smul]
  norm_num

/-- Expressing `clSin A` via exponentials when `J` commutes with `A` and `J * J = -1`
(`exp3Brno.tex`, line 830). -/
theorem clSin_eq_of_sq_eq_neg_one {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {J A : 𝔸} (hJA : Commute J A) (hJ : J * J = -1) :
    clSin A = (-(1 / 2 : ℝ)) • (J * (NormedSpace.exp (J * A) - NormedSpace.exp (-(J * A)))) := by
  have h1 := exp_mul_of_commute_of_sq_eq_neg_one hJA hJ
  have h2 := exp_mul_of_commute_of_sq_eq_neg_one hJA.neg_right hJ
  rw [mul_neg, clCos_neg, clSin_neg, mul_neg] at h2
  have hdiff : NormedSpace.exp (J * A) - NormedSpace.exp (-(J * A)) =
      (2 : ℝ) • (J * clSin A) := by
    rw [h1, h2, two_smul]; abel
  rw [hdiff, mul_smul_comm, ← mul_assoc, hJ, neg_one_mul, smul_neg, smul_neg, neg_smul, neg_neg,
    smul_smul]
  norm_num

/-- Hyperbolic-to-trigonometric conversion `clCos (J * A) = clCosh A` when `Commute J A` and
`J * J = -1`. -/
theorem clCos_mul_of_sq_eq_neg_one {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {J A : 𝔸} (hJA : Commute J A) (hJ : J * J = -1) :
    clCos (J * A) = clCosh A := by
  have hc : Commute J (J * A) := (Commute.refl J).mul_right hJA
  rw [clCos_eq_of_sq_eq_neg_one hc hJ, ← mul_assoc, hJ, neg_one_mul, neg_neg, add_comm, clCosh_def]

/-- Hyperbolic-to-trigonometric conversion `clSin (J * A) = J * clSinh A` when `Commute J A`
and `J * J = -1`. -/
theorem clSin_mul_of_sq_eq_neg_one {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {J A : 𝔸} (hJA : Commute J A) (hJ : J * J = -1) :
    clSin (J * A) = J * clSinh A := by
  have hc : Commute J (J * A) := (Commute.refl J).mul_right hJA
  rw [clSin_eq_of_sq_eq_neg_one hc hJ, ← mul_assoc, hJ, neg_one_mul, neg_neg, clSinh_def,
    ← neg_sub (NormedSpace.exp A) (NormedSpace.exp (-A)), mul_neg, smul_neg, neg_smul, neg_neg,
    mul_smul_comm]

/-- Expressing `clCos A` via exponentials in `Cl(3, 0)` and `Cl(1, 2)` (`I² = -1`,
`exp3Brno.tex:830`). -/
theorem clCos_eq_psI {p q : ℕ} (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    clCos A = (1 / 2 : ℝ) •
      (NormedSpace.exp (psI hpq * A) + NormedSpace.exp (-(psI hpq * A))) :=
  clCos_eq_of_sq_eq_neg_one (commute_psI hpq A) hI

/-- Expressing `clSin A` via exponentials in `Cl(3, 0)` and `Cl(1, 2)` (`I² = -1`,
`exp3Brno.tex:830`). -/
theorem clSin_eq_psI {p q : ℕ} (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    clSin A = (-(1 / 2 : ℝ)) •
      (psI hpq * (NormedSpace.exp (psI hpq * A) - NormedSpace.exp (-(psI hpq * A)))) :=
  clSin_eq_of_sq_eq_neg_one (commute_psI hpq A) hI

/-- Conversion `clCos (I * A) = clCosh A` in `Cl(3, 0)` and `Cl(1, 2)`. -/
theorem clCos_psI_mul {p q : ℕ} (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    clCos (psI hpq * A) = clCosh A :=
  clCos_mul_of_sq_eq_neg_one (commute_psI hpq A) hI

/-- Conversion `clSin (I * A) = I * clSinh A` in `Cl(3, 0)` and `Cl(1, 2)`. -/
theorem clSin_psI_mul {p q : ℕ} (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    clSin (psI hpq * A) = psI hpq * clSinh A :=
  clSin_mul_of_sq_eq_neg_one (commute_psI hpq A) hI

end TrigAndHyperbolicIdentities

section HyperbolicSeriesAndCl03Trig

private theorem summable_even_exp_series {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A : 𝔸) :
    Summable (fun n : ℕ ↦ (((2 * n).factorial : ℝ)⁻¹) • A ^ (2 * n)) := by
  let C : ℝ := max ‖(1 : 𝔸)‖ 1
  refine Summable.of_norm_bounded
    (g := fun n : ℕ ↦ C * (‖A‖ ^ (2 * n) / ((2 * n).factorial : ℝ)))
    ((Real.hasSum_cosh ‖A‖).summable.mul_left C) fun n ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, inv_mul_eq_div, mul_div_assoc']
  refine div_le_div_of_nonneg_right (norm_pow_le_max_one A (2 * n)) (by positivity)

private theorem summable_odd_exp_series {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A : 𝔸) :
    Summable (fun n : ℕ ↦ (((2 * n + 1).factorial : ℝ)⁻¹) • A ^ (2 * n + 1)) := by
  let C : ℝ := max ‖(1 : 𝔸)‖ 1
  refine Summable.of_norm_bounded
    (g := fun n : ℕ ↦ C * (‖A‖ ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)))
    ((Real.hasSum_sinh ‖A‖).summable.mul_left C) fun n ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, inv_mul_eq_div, mul_div_assoc']
  refine div_le_div_of_nonneg_right (norm_pow_le_max_one A (2 * n + 1)) (by positivity)

private theorem exp_and_exp_neg_eq_tsum {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A : 𝔸) :
    let C := ∑' n : ℕ, (((2 * n).factorial : ℝ)⁻¹) • A ^ (2 * n)
    let S := ∑' n : ℕ, (((2 * n + 1).factorial : ℝ)⁻¹) • A ^ (2 * n + 1)
    NormedSpace.exp A = C + S ∧ NormedSpace.exp (-A) = C - S := by
  intro C S
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hsE := summable_even_exp_series A
  have hsO := summable_odd_exp_series A
  have h1 : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • A ^ k) (C + S) :=
    HasSum.even_add_odd hsE.hasSum hsO.hasSum
  have hexpA : NormedSpace.exp A = C + S :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).unique h1
  have hsE' : HasSum (fun n : ℕ ↦ (((2 * n).factorial : ℝ)⁻¹) • (-A) ^ (2 * n)) C := by
    refine hsE.hasSum.congr_fun fun n ↦ ?_
    rw [pow_mul, neg_sq, ← pow_mul]
  have hsO' :
      HasSum (fun n : ℕ ↦ (((2 * n + 1).factorial : ℝ)⁻¹) • (-A) ^ (2 * n + 1)) (-S) := by
    refine hsO.hasSum.neg.congr_fun fun n ↦ ?_
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul, mul_neg, ← pow_succ, smul_neg]
  have h2 : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (-A) ^ k) (C + -S) :=
    HasSum.even_add_odd (f := fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (-A) ^ k) hsE' hsO'
  have hexpNegA : NormedSpace.exp (-A) = C - S := by
    rw [sub_eq_add_neg]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-A)).unique h2
  exact ⟨hexpA, hexpNegA⟩

/-- Power series expansion of `clCosh` in a real Banach algebra. -/
theorem clCosh_eq_tsum {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) :
    clCosh A = ∑' n : ℕ, (((2 * n).factorial : ℝ)⁻¹) • A ^ (2 * n) := by
  obtain ⟨h1, h2⟩ := exp_and_exp_neg_eq_tsum A
  rw [clCosh_def, h1, h2]
  have hsum : ((∑' n : ℕ, (((2 * n).factorial : ℝ)⁻¹) • A ^ (2 * n)) +
      (∑' n : ℕ, (((2 * n + 1).factorial : ℝ)⁻¹) • A ^ (2 * n + 1))) +
      ((∑' n : ℕ, (((2 * n).factorial : ℝ)⁻¹) • A ^ (2 * n)) -
      (∑' n : ℕ, (((2 * n + 1).factorial : ℝ)⁻¹) • A ^ (2 * n + 1))) =
      (2 : ℝ) • (∑' n : ℕ, (((2 * n).factorial : ℝ)⁻¹) • A ^ (2 * n)) := by
    rw [two_smul]
    abel
  rw [hsum, smul_smul]
  norm_num

/-- Power series expansion of `clSinh` in a real Banach algebra. -/
theorem clSinh_eq_tsum {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) :
    clSinh A = ∑' n : ℕ, (((2 * n + 1).factorial : ℝ)⁻¹) • A ^ (2 * n + 1) := by
  obtain ⟨h1, h2⟩ := exp_and_exp_neg_eq_tsum A
  rw [clSinh_def, h1, h2]
  have hdiff : ((∑' n : ℕ, (((2 * n).factorial : ℝ)⁻¹) • A ^ (2 * n)) +
      (∑' n : ℕ, (((2 * n + 1).factorial : ℝ)⁻¹) • A ^ (2 * n + 1))) -
      ((∑' n : ℕ, (((2 * n).factorial : ℝ)⁻¹) • A ^ (2 * n)) -
      (∑' n : ℕ, (((2 * n + 1).factorial : ℝ)⁻¹) • A ^ (2 * n + 1))) =
      (2 : ℝ) • (∑' n : ℕ, (((2 * n + 1).factorial : ℝ)⁻¹) • A ^ (2 * n + 1)) := by
    rw [two_smul]
    abel
  rw [hdiff, smul_smul]
  norm_num

private theorem e₁_mul_self_03 (h03 : (0 + 3 : ℕ) = 3) :
    e₁ h03 * e₁ h03 = (-1 : CliffordAlgebra (realCliffordForm 0 3)) := by
  rw [e₁_def, basisVec_mul_self, realCliffordWeight_03, map_neg, map_one]

private theorem psI_mul_bivec_03 (h03 : (0 + 3 : ℕ) = 3) :
    psI h03 * e₁₂ h03 = -e₃ h03 ∧
    psI h03 * e₁₃ h03 = e₂ h03 ∧
    psI h03 * e₂₃ h03 = -e₁ h03 := by
  have h12 := basisVec_mul_comm_neg h03 (by decide : (0 : Fin 3) ≠ 1)
  have h13 := basisVec_mul_comm_neg h03 (by decide : (0 : Fin 3) ≠ 2)
  have h23 := basisVec_mul_comm_neg h03 (by decide : (1 : Fin 3) ≠ 2)
  have he1 : basisVec h03 0 * basisVec h03 0 = -1 := by
    rw [basisVec_mul_self, realCliffordWeight_03, map_neg, map_one]
  have he2 : basisVec h03 1 * basisVec h03 1 = -1 := by
    rw [basisVec_mul_self, realCliffordWeight_03, map_neg, map_one]
  have he3 : basisVec h03 2 * basisVec h03 2 = -1 := by
    rw [basisVec_mul_self, realCliffordWeight_03, map_neg, map_one]
  rw [psI_def, e₁₂_def, e₁₃_def, e₂₃_def, e₁_def, e₂_def, e₃_def]
  refine ⟨?_, ?_, ?_⟩
  · calc basisVec h03 0 * basisVec h03 1 * basisVec h03 2 * (basisVec h03 0 * basisVec h03 1)
        = basisVec h03 0 * basisVec h03 1 * (basisVec h03 2 * basisVec h03 0) *
            basisVec h03 1 := by noncomm_ring
      _ = -(basisVec h03 0 * (basisVec h03 1 * basisVec h03 0) *
            (basisVec h03 2 * basisVec h03 1)) := by
          rw [← neg_eq_iff_eq_neg.mpr h13]; noncomm_ring
      _ = -((basisVec h03 0 * basisVec h03 0) * (basisVec h03 1 * basisVec h03 1) *
            basisVec h03 2) := by
          rw [← neg_eq_iff_eq_neg.mpr h12, ← neg_eq_iff_eq_neg.mpr h23]; noncomm_ring
      _ = -basisVec h03 2 := by rw [he1, he2]; noncomm_ring
  · calc basisVec h03 0 * basisVec h03 1 * basisVec h03 2 * (basisVec h03 0 * basisVec h03 2)
        = basisVec h03 0 * basisVec h03 1 * (basisVec h03 2 * basisVec h03 0) *
            basisVec h03 2 := by noncomm_ring
      _ = -(basisVec h03 0 * (basisVec h03 1 * basisVec h03 0) *
            (basisVec h03 2 * basisVec h03 2)) := by
          rw [← neg_eq_iff_eq_neg.mpr h13]; noncomm_ring
      _ = (basisVec h03 0 * basisVec h03 0) * basisVec h03 1 *
            (basisVec h03 2 * basisVec h03 2) := by
          rw [← neg_eq_iff_eq_neg.mpr h12]; noncomm_ring
      _ = basisVec h03 1 := by rw [he1, he3]; noncomm_ring
  · calc basisVec h03 0 * basisVec h03 1 * basisVec h03 2 * (basisVec h03 1 * basisVec h03 2)
        = basisVec h03 0 * basisVec h03 1 * (basisVec h03 2 * basisVec h03 1) *
            basisVec h03 2 := by noncomm_ring
      _ = -(basisVec h03 0 * (basisVec h03 1 * basisVec h03 1) *
            (basisVec h03 2 * basisVec h03 2)) := by
          rw [← neg_eq_iff_eq_neg.mpr h23]; noncomm_ring
      _ = -basisVec h03 0 := by rw [he2, he3]; noncomm_ring

private theorem idem03_props (h03 : (0 + 3 : ℕ) = 3) :
    let eP : CliffordAlgebra (realCliffordForm 0 3) := (1 / 2 : ℝ) • (1 + psI h03)
    let eM : CliffordAlgebra (realCliffordForm 0 3) := (1 / 2 : ℝ) • (1 - psI h03)
    eP + eM = 1 ∧ eP * eP = eP ∧ eM * eM = eM ∧ eP * eM = 0 ∧ eM * eP = 0 ∧
      eP * psI h03 = eP ∧ eM * psI h03 = -eM := by
  intro eP eM
  have hI := psI_mul_self_03 h03
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [eP, eM]
    rw [← smul_add, show (1 + psI h03) + (1 - psI h03) = (2 : ℝ) • (1 : _) by
      rw [two_smul]; abel, smul_smul]
    norm_num
  · dsimp only [eP]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul,
      show (1 + psI h03) * (1 + psI h03) = (2 : ℝ) • (1 + psI h03) by
        calc (1 + psI h03) * (1 + psI h03) = 1 + psI h03 + psI h03 + psI h03 * psI h03 := by
              noncomm_ring
          _ = (2 : ℝ) • (1 + psI h03) := by rw [hI, two_smul]; abel,
      smul_smul]
    norm_num
  · dsimp only [eM]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul,
      show (1 - psI h03) * (1 - psI h03) = (2 : ℝ) • (1 - psI h03) by
        calc (1 - psI h03) * (1 - psI h03) = 1 - psI h03 - psI h03 + psI h03 * psI h03 := by
              noncomm_ring
          _ = (2 : ℝ) • (1 - psI h03) := by rw [hI, two_smul]; abel,
      smul_smul]
    norm_num
  · dsimp only [eP, eM]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul,
      show (1 + psI h03) * (1 - psI h03) = 0 by
        calc (1 + psI h03) * (1 - psI h03) = 1 - psI h03 * psI h03 := by noncomm_ring
          _ = 0 := by rw [hI, sub_self],
      smul_zero]
  · dsimp only [eP, eM]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul,
      show (1 - psI h03) * (1 + psI h03) = 0 by
        calc (1 - psI h03) * (1 + psI h03) = 1 - psI h03 * psI h03 := by noncomm_ring
          _ = 0 := by rw [hI, sub_self],
      smul_zero]
  · dsimp only [eP]
    rw [smul_mul_assoc, add_mul, one_mul, hI, add_comm (psI h03) 1]
  · dsimp only [eM]
    rw [smul_mul_assoc, sub_mul, one_mul, hI, ← neg_sub, smul_neg]

private theorem commute_of_idem_commute {R : Type*} [Ring R] {e j A : R}
    (he_comm : ∀ x, Commute e x) (hj_e : e * j = j) (hj_eA : Commute j (e * A)) :
    Commute j A := by
  have hj_e_right : j * e = j := (he_comm j).eq.symm.trans hj_e
  rw [Commute, SemiconjBy]
  calc j * A
      = (j * e) * A := by rw [hj_e_right]
    _ = j * (e * A) := mul_assoc j e A
    _ = (e * A) * j := hj_eA.eq
    _ = (A * e) * j := by rw [(he_comm A).eq]
    _ = A * (e * j) := mul_assoc A e j
    _ = A * j := by rw [hj_e]

private theorem exists_branch_commute_sq_neg (h03 : (0 + 3 : ℕ) = 3)
    {e A : CliffordAlgebra (realCliffordForm 0 3)} {s c : ℝ}
    (he_idem : e * e = e) (he_comm : ∀ x, Commute e x) (hc0 : 0 ≤ c)
    (heA : e * A = s • e + e * vecBivecPart h03 A)
    (heX_sq : (e * vecBivecPart h03 A) * (e * vecBivecPart h03 A) = (-c) • e)
    (heX_zero : c = 0 → e * vecBivecPart h03 A = 0) :
    ∃ j : CliffordAlgebra (realCliffordForm 0 3), e * j = j ∧ Commute j A ∧ j * j = -e := by
  set X := vecBivecPart h03 A
  set a := Real.sqrt c
  have ha_sq : a ^ 2 = c := Real.sq_sqrt hc0
  by_cases ha : a = 0
  · have hj_e : e * (e * e₁ h03) = e * e₁ h03 := by rw [← mul_assoc, he_idem]
    have hc_zero : c = 0 := by rw [← ha_sq, ha, zero_pow two_ne_zero]
    have heA' : e * A = s • e := by rw [heA, heX_zero hc_zero, add_zero]
    have hj_eA : Commute (e * e₁ h03) (e * A) := by
      rw [heA']
      exact (he_comm (e * e₁ h03)).symm.smul_right s
    refine ⟨e * e₁ h03, hj_e, commute_of_idem_commute he_comm hj_e hj_eA, ?_⟩
    calc (e * e₁ h03) * (e * e₁ h03)
        = e * (e₁ h03 * e) * e₁ h03 := by noncomm_ring
      _ = (e * e) * (e₁ h03 * e₁ h03) := by rw [← (he_comm (e₁ h03)).eq]; noncomm_ring
      _ = e * (-1) := by rw [he_idem, e₁_mul_self_03 h03]
      _ = -e := mul_neg_one e
  · have hj_e : e * (a⁻¹ • (e * X)) = a⁻¹ • (e * X) := by
      rw [mul_smul_comm, ← mul_assoc, he_idem]
    have hj_eA : Commute (a⁻¹ • (e * X)) (e * A) := by
      rw [heA]
      exact ((he_comm (e * X)).symm.smul_right s).add_right (Commute.refl _) |>.smul_left a⁻¹
    refine ⟨a⁻¹ • (e * X), hj_e, commute_of_idem_commute he_comm hj_e hj_eA, ?_⟩
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, heX_sq, smul_smul]
    have hsc : a⁻¹ * a⁻¹ * (-c) = -1 := by
      rw [← ha_sq]
      field_simp
    rw [hsc, neg_one_smul]

private theorem sum_three_sq_eq_zero {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have hz : z ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  exact ⟨sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hy, sq_eq_zero_iff.mp hz⟩

private theorem vecBivecPart_sq_03 (h03 : (0 + 3 : ℕ) = 3)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    vecBivecPart h03 A * vecBivecPart h03 A =
      (-(vecCoeff h03 0 A ^ 2 + vecCoeff h03 1 A ^ 2 + vecCoeff h03 2 A ^ 2 +
          bivecCoord₁₂ h03 A ^ 2 + bivecCoord₁₃ h03 A ^ 2 + bivecCoord₂₃ h03 A ^ 2)) •
        (1 : CliffordAlgebra (realCliffordForm 0 3)) +
      (2 * (vecCoeff h03 0 A * bivecCoord₂₃ h03 A - vecCoeff h03 1 A * bivecCoord₁₃ h03 A +
          vecCoeff h03 2 A * bivecCoord₁₂ h03 A)) • psI h03 := by
  rw [vecBivecPart_sq_eq h03 A, dotScalar_vecPart, dotScalar_bivecPart, trivecWedgeCoeff_def,
    Algebra.algebraMap_eq_smul_one]
  simp only [realCliffordWeight_03]
  have h1 : -1 * vecCoeff h03 0 A ^ 2 + -1 * vecCoeff h03 1 A ^ 2 +
      -1 * vecCoeff h03 2 A ^ 2 +
      -(-1 * -1 * bivecCoord₁₂ h03 A ^ 2 + -1 * -1 * bivecCoord₁₃ h03 A ^ 2 +
        -1 * -1 * bivecCoord₂₃ h03 A ^ 2) =
      -(vecCoeff h03 0 A ^ 2 + vecCoeff h03 1 A ^ 2 + vecCoeff h03 2 A ^ 2 +
        bivecCoord₁₂ h03 A ^ 2 + bivecCoord₁₃ h03 A ^ 2 + bivecCoord₂₃ h03 A ^ 2) := by
    ring
  rw [h1]

private theorem eP_mul_vecBivecPart_03 (h03 : (0 + 3 : ℕ) = 3)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    let eP : CliffordAlgebra (realCliffordForm 0 3) := (1 / 2 : ℝ) • (1 + psI h03)
    eP * vecBivecPart h03 A =
      (vecCoeff h03 0 A - bivecCoord₂₃ h03 A) • (eP * e₁ h03) +
      (vecCoeff h03 1 A + bivecCoord₁₃ h03 A) • (eP * e₂ h03) +
      (vecCoeff h03 2 A - bivecCoord₁₂ h03 A) • (eP * e₃ h03) := by
  intro eP
  have hePI : eP * psI h03 = eP := (idem03_props h03).2.2.2.2.2.1
  obtain ⟨hIb12, hIb13, hIb23⟩ := psI_mul_bivec_03 h03
  have heP12 : eP * e₁₂ h03 = -(eP * e₃ h03) := by
    calc eP * e₁₂ h03 = (eP * psI h03) * e₁₂ h03 := by rw [hePI]
      _ = eP * (psI h03 * e₁₂ h03) := mul_assoc eP (psI h03) (e₁₂ h03)
      _ = -(eP * e₃ h03) := by rw [hIb12, mul_neg]
  have heP13 : eP * e₁₃ h03 = eP * e₂ h03 := by
    calc eP * e₁₃ h03 = (eP * psI h03) * e₁₃ h03 := by rw [hePI]
      _ = eP * (psI h03 * e₁₃ h03) := mul_assoc eP (psI h03) (e₁₃ h03)
      _ = eP * e₂ h03 := by rw [hIb13]
  have heP23 : eP * e₂₃ h03 = -(eP * e₁ h03) := by
    calc eP * e₂₃ h03 = (eP * psI h03) * e₂₃ h03 := by rw [hePI]
      _ = eP * (psI h03 * e₂₃ h03) := mul_assoc eP (psI h03) (e₂₃ h03)
      _ = -(eP * e₁ h03) := by rw [hIb23, mul_neg]
  rw [vecBivecPart_def, vecPart_def, bivecPart_def]
  simp only [mul_add, mul_smul_comm, heP12, heP13, heP23, smul_neg]
  module

private theorem eM_mul_vecBivecPart_03 (h03 : (0 + 3 : ℕ) = 3)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    let eM : CliffordAlgebra (realCliffordForm 0 3) := (1 / 2 : ℝ) • (1 - psI h03)
    eM * vecBivecPart h03 A =
      (vecCoeff h03 0 A + bivecCoord₂₃ h03 A) • (eM * e₁ h03) +
      (vecCoeff h03 1 A - bivecCoord₁₃ h03 A) • (eM * e₂ h03) +
      (vecCoeff h03 2 A + bivecCoord₁₂ h03 A) • (eM * e₃ h03) := by
  intro eM
  have heMI : eM * psI h03 = -eM := (idem03_props h03).2.2.2.2.2.2
  obtain ⟨hIb12, hIb13, hIb23⟩ := psI_mul_bivec_03 h03
  have heM12 : eM * e₁₂ h03 = eM * e₃ h03 := by
    calc eM * e₁₂ h03 = (-(eM * psI h03)) * e₁₂ h03 := by rw [heMI, neg_neg]
      _ = -(eM * (psI h03 * e₁₂ h03)) := by rw [neg_mul, mul_assoc]
      _ = eM * e₃ h03 := by rw [hIb12, mul_neg, neg_neg]
  have heM13 : eM * e₁₃ h03 = -(eM * e₂ h03) := by
    calc eM * e₁₃ h03 = (-(eM * psI h03)) * e₁₃ h03 := by rw [heMI, neg_neg]
      _ = -(eM * (psI h03 * e₁₃ h03)) := by rw [neg_mul, mul_assoc]
      _ = -(eM * e₂ h03) := by rw [hIb13]
  have heM23 : eM * e₂₃ h03 = eM * e₁ h03 := by
    calc eM * e₂₃ h03 = (-(eM * psI h03)) * e₂₃ h03 := by rw [heMI, neg_neg]
      _ = -(eM * (psI h03 * e₂₃ h03)) := by rw [neg_mul, mul_assoc]
      _ = eM * e₁ h03 := by rw [hIb23, mul_neg, neg_neg]
  rw [vecBivecPart_def, vecPart_def, bivecPart_def]
  simp only [mul_add, mul_smul_comm, heM12, heM13, heM23, smul_neg]
  module

/-- Existence of a commuting imaginary unit `J` (`J * A = A * J` and `J * J = -1`) for every
multivector `A` in `Cl(0, 3)` (`exp3Brno.tex`, line 831). -/
theorem exists_commute_sq_eq_neg_one_03 (h03 : (0 + 3 : ℕ) = 3 := rfl)
    (A : CliffordAlgebra (realCliffordForm 0 3)) :
    ∃ J : CliffordAlgebra (realCliffordForm 0 3), Commute J A ∧ J * J = -1 := by
  set I := psI h03
  set eP : CliffordAlgebra (realCliffordForm 0 3) := (1 / 2 : ℝ) • (1 + I)
  set eM : CliffordAlgebra (realCliffordForm 0 3) := (1 / 2 : ℝ) • (1 - I)
  obtain ⟨hsum, heP, heM, hePM, heMP, hePI, heMI⟩ := idem03_props h03
  have hePI' : eP * I = eP := hePI
  have heMI' : eM * I = -eM := heMI
  have heP_comm : ∀ x, Commute eP x :=
    fun x ↦ ((Commute.one_left x).add_left (commute_psI h03 x)).smul_left (1 / 2 : ℝ)
  have heM_comm : ∀ x, Commute eM x :=
    fun x ↦ ((Commute.one_left x).sub_left (commute_psI h03 x)).smul_left (1 / 2 : ℝ)
  set a0 := scalarCoeff 0 3 A
  set a1 := vecCoeff h03 0 A
  set a2 := vecCoeff h03 1 A
  set a3 := vecCoeff h03 2 A
  set a12 := bivecCoord₁₂ h03 A
  set a13 := bivecCoord₁₃ h03 A
  set a23 := bivecCoord₂₃ h03 A
  set a123 := trivecCoeff h03 A
  set X := vecBivecPart h03 A
  have hdec : A = a0 • 1 + a123 • I + X := by
    dsimp only [a0, a123, X]
    rw [vecBivecPart_def, ← Algebra.algebraMap_eq_smul_one]
    conv_lhs => rw [decompose_eq h03 A]
    abel
  have hePA : eP * A = (a0 + a123) • eP + eP * X := by
    conv_lhs => rw [hdec]
    rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_one, hePI', ← add_smul]
  have heMA : eM * A = (a0 - a123) • eM + eM * X := by
    conv_lhs => rw [hdec]
    rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_one, heMI', smul_neg,
      ← sub_eq_add_neg, ← sub_smul]
  have hX_sq : X * X =
      (-(a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a12 ^ 2 + a13 ^ 2 + a23 ^ 2)) •
        (1 : CliffordAlgebra (realCliffordForm 0 3)) +
      (2 * (a1 * a23 - a2 * a13 + a3 * a12)) • I :=
    vecBivecPart_sq_03 h03 A
  set cP : ℝ := (a3 - a12) ^ 2 + (a2 + a13) ^ 2 + (a1 - a23) ^ 2
  set cM : ℝ := (a3 + a12) ^ 2 + (a2 - a13) ^ 2 + (a1 + a23) ^ 2
  have hcP0 : 0 ≤ cP := by positivity
  have hcM0 : 0 ≤ cM := by positivity
  have hePX_sq : (eP * X) * (eP * X) = (-cP) • eP := by
    calc (eP * X) * (eP * X)
        = eP * (X * eP) * X := by noncomm_ring
      _ = (eP * eP) * (X * X) := by rw [← (heP_comm X).eq]; noncomm_ring
      _ = eP * (X * X) := by rw [heP]
      _ = (-cP) • eP := by
          rw [hX_sq, mul_add, mul_smul_comm, mul_smul_comm, mul_one, hePI', ← add_smul]
          congr 1
          dsimp only [cP]
          ring
  have heMX_sq : (eM * X) * (eM * X) = (-cM) • eM := by
    calc (eM * X) * (eM * X)
        = eM * (X * eM) * X := by noncomm_ring
      _ = (eM * eM) * (X * X) := by rw [← (heM_comm X).eq]; noncomm_ring
      _ = eM * (X * X) := by rw [heM]
      _ = (-cM) • eM := by
          rw [hX_sq, mul_add, mul_smul_comm, mul_smul_comm, mul_one, heMI', smul_neg,
            ← sub_eq_add_neg, ← sub_smul]
          congr 1
          dsimp only [cM]
          ring
  have hePX_zero : cP = 0 → eP * X = 0 := by
    intro hcP
    obtain ⟨h3, h2, h1⟩ := sum_three_sq_eq_zero hcP
    rw [eP_mul_vecBivecPart_03 h03 A, h1, h2, h3, zero_smul, zero_smul, zero_smul,
      add_zero, add_zero]
  have heMX_zero : cM = 0 → eM * X = 0 := by
    intro hcM
    obtain ⟨h3, h2, h1⟩ := sum_three_sq_eq_zero hcM
    rw [eM_mul_vecBivecPart_03 h03 A, h1, h2, h3, zero_smul, zero_smul, zero_smul,
      add_zero, add_zero]
  obtain ⟨jP, hjP_e, hjP_comm, hjP_sq⟩ :=
    exists_branch_commute_sq_neg h03 heP heP_comm hcP0 hePA hePX_sq hePX_zero
  obtain ⟨jM, hjM_e, hjM_comm, hjM_sq⟩ :=
    exists_branch_commute_sq_neg h03 heM heM_comm hcM0 heMA heMX_sq heMX_zero
  have hjP_e' : eP * jP = jP := hjP_e
  have hjM_e' : eM * jM = jM := hjM_e
  refine ⟨jP + jM, hjP_comm.add_left hjM_comm, ?_⟩
  have hjPM : jP * jM = 0 := by
    calc jP * jM = (jP * eP) * (eM * jM) := by rw [← (heP_comm jP).eq, hjP_e', hjM_e']
      _ = jP * (eP * eM) * jM := by noncomm_ring
      _ = 0 := by rw [hePM, mul_zero, zero_mul]
  have hjMP : jM * jP = 0 := by
    calc jM * jP = (jM * eM) * (eP * jP) := by rw [← (heM_comm jM).eq, hjM_e', hjP_e']
      _ = jM * (eM * eP) * jP := by noncomm_ring
      _ = 0 := by rw [heMP, mul_zero, zero_mul]
  calc (jP + jM) * (jP + jM)
      = jP * jP + jP * jM + jM * jP + jM * jM := by noncomm_ring
    _ = -eP + 0 + 0 + -eM := by rw [hjP_sq, hjPM, hjMP, hjM_sq]
    _ = -(eP + eM) := by abel
    _ = -1 := by rw [hsum]

end HyperbolicSeriesAndCl03Trig

end Papers.arxiv_2108_01371
