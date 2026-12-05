module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Cisneros, Bernard Deconinck, "The
   numerical solution of semidiscrete linear evolution problems on the finite interval using the
   Unified Transform Method", arXiv:2112.01631, https://arxiv.org/abs/2112.01631. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Complex.LaplaceTransform
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Semidiscrete Unified Transform Method: Core Definitions and Toolkit

Core semidiscrete operators, spatial and temporal transforms, exact discrete Fourier orthogonality
and inversion, contour shifting and decay lemmas for `2π / h`-periodic meromorphic functions,
rectangle simple-pole residue evaluation, linear semidiscrete ODE uniqueness, and the
local-to-global relation bridge for Cisneros–Deconinck (`arXiv:2112.01631v1`). Formalized under
standard Lean axioms.

## Main declarations

* `shiftOp`, `sum_Icc_shiftOp`, `meshStep`: forward spatial difference operator, telescoping sum
  over `Finset.Icc`, and uniform mesh spacing `h = L / (N + 1)`.
* `sdFourier`, `sdInvFourier`, `timeTransform`, `leftTimeTransform`, `rightTimeTransform`:
  semidiscrete Fourier transform pair, general time transform, and left/right nodal time
  transforms, together with periodicity, differentiability, and norm estimates.
* `integral_exp_sub_mul_eq`, `sdInvFourier_sdFourier`: exact Fourier orthogonality and inversion
  on arbitrary finite integer windows.
* `intervalIntegral_shift_im_eq`, `tendsto_integral_exp_decay_atTop`,
  `tendsto_integral_exp_decay_atBot`, `rect_simple_pole_residue_eq`,
  `residue_div_exp_two_I_mul_sub_one`: Cauchy horizontal shift invariance, exponential decay
  vanishing, and rectangle simple-pole residue theorem for `2π / h`-periodic quotients.
* `eq_zero_of_hasDerivAt_linear_ode`, `eq_of_hasDerivAt_linear_ode`,
  `hasDerivAt_exp_mul_shift`, `globalRelation_of_localRelation`: finite-interval linear ODE
  uniqueness and the local-to-global relation integration identity.

## Source correspondence

* `main.tex` (§3):
  - Mesh parameter and shift operator `Δ`: `meshStep`, `shiftOp`.
  - `\eqref{fourier_cont_SD}`: `sdFourier`.
  - `\eqref{inv_fourier_cont_SD}`: `sdInvFourier`, `sdInvFourier_sdFourier`.
  - `\eqref{F}`: `leftTimeTransform`.
  - `\eqref{G}`: `rightTimeTransform`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_01631

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval Real

/-! ### 1. Spatial Shift Operator and Mesh Spacing -/

section ShiftAndMesh

/-- Forward spatial difference (shift) operator `(Δ Q)_n = Q_{n+1} - Q_n`. -/
def shiftOp (Q : ℤ → ℂ) (n : ℤ) : ℂ := Q (n + 1) - Q n

/-- Definitional formula for `shiftOp`. -/
theorem shiftOp_def (Q : ℤ → ℂ) : shiftOp Q = fun n ↦ Q (n + 1) - Q n := rfl

/-- Evaluation of `shiftOp` at an index `n`. -/
@[simp, grind =]
theorem shiftOp_apply (Q : ℤ → ℂ) (n : ℤ) : shiftOp Q n = Q (n + 1) - Q n := rfl

/-- `shiftOp` vanishes on the zero sequence. -/
theorem shiftOp_zero (n : ℤ) : shiftOp 0 n = 0 := by simp

/-- `shiftOp` vanishes on constant sequences. -/
theorem shiftOp_const (c : ℂ) (n : ℤ) : shiftOp (fun _ ↦ c) n = 0 := by simp

/-- `shiftOp` distributes over addition. -/
theorem shiftOp_add (P Q : ℤ → ℂ) (n : ℤ) :
    shiftOp (P + Q) n = shiftOp P n + shiftOp Q n := by
  simp only [shiftOp_apply, Pi.add_apply]; ring

/-- `shiftOp` distributes over subtraction. -/
theorem shiftOp_sub (P Q : ℤ → ℂ) (n : ℤ) :
    shiftOp (P - Q) n = shiftOp P n - shiftOp Q n := by
  simp only [shiftOp_apply, Pi.sub_apply]; ring

/-- `shiftOp` commutes with negation. -/
theorem shiftOp_neg (Q : ℤ → ℂ) (n : ℤ) : shiftOp (-Q) n = -shiftOp Q n := by
  simp only [shiftOp_apply, Pi.neg_apply]; ring

/-- `shiftOp` commutes with left multiplication by a constant. -/
theorem shiftOp_const_mul (c : ℂ) (Q : ℤ → ℂ) (n : ℤ) :
    shiftOp (fun m ↦ c * Q m) n = c * shiftOp Q n := by simp only [shiftOp_apply]; ring

/-- `shiftOp` commutes with scalar multiplication. -/
theorem shiftOp_smul (c : ℂ) (Q : ℤ → ℂ) (n : ℤ) : shiftOp (c • Q) n = c • shiftOp Q n := by
  simp only [shiftOp_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Telescoping sum of `shiftOp` over an integer interval `Finset.Icc a b`. -/
theorem sum_Icc_shiftOp (Q : ℤ → ℂ) {a b : ℤ} (hab : a ≤ b + 1) :
    ∑ n ∈ Finset.Icc a b, shiftOp Q n = Q (b + 1) - Q a := by
  let m : ℕ := (b + 1 - a).toNat
  have hbij : ∑ n ∈ Finset.Icc a b, shiftOp Q n =
      ∑ j ∈ Finset.range m, (Q (a + ((j + 1 : ℕ) : ℤ)) - Q (a + (j : ℤ))) := by
    refine Finset.sum_bij (fun n _ ↦ (n - a).toNat) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ heq ↦ ?_)
      (fun j hj ↦ ?_) (fun n hn ↦ ?_)
    · simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega
    · simp only [Finset.mem_Icc] at hn₁ hn₂; omega
    · simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
      exact ⟨a + (j : ℤ), ⟨by omega, by omega⟩, by omega⟩
    · simp only [Finset.mem_Icc] at hn
      have hj : a + ((n - a).toNat : ℤ) = n := by omega
      have hj1 : a + (((n - a).toNat + 1 : ℕ) : ℤ) = n + 1 := by omega
      rw [shiftOp_apply, hj, hj1]
  rw [hbij, Finset.sum_range_sub (fun j : ℕ ↦ Q (a + (j : ℤ))) m]
  have ham : a + (m : ℤ) = b + 1 := by dsimp only [m]; omega
  simp only [Nat.cast_zero, add_zero, ham]

/-- Uniform spatial mesh step `h = L / (N + 1)` for `N` interior grid points on `(0, L)`. -/
def meshStep (L : ℝ) (N : ℕ) : ℝ := L / ((N : ℝ) + 1)

/-- Definitional formula for `meshStep`. -/
theorem meshStep_def (L : ℝ) : meshStep L = fun N : ℕ ↦ L / ((N : ℝ) + 1) := rfl

/-- Evaluation of `meshStep`. -/
@[simp, grind =]
theorem meshStep_apply (L : ℝ) (N : ℕ) : meshStep L N = L / ((N : ℝ) + 1) := rfl

/-- Positivity of `meshStep` when `0 < L`. -/
theorem meshStep_pos {L : ℝ} (hL : 0 < L) (N : ℕ) : 0 < meshStep L N := by
  rw [meshStep_apply]; positivity

/-- Nonnegativity of `meshStep` when `0 ≤ L`. -/
theorem meshStep_nonneg {L : ℝ} (hL : 0 ≤ L) (N : ℕ) : 0 ≤ meshStep L N := by
  rw [meshStep_apply]; positivity

/-- Nonvanishing of `meshStep` when `L ≠ 0`. -/
theorem meshStep_ne_zero {L : ℝ} (hL : L ≠ 0) (N : ℕ) : meshStep L N ≠ 0 := by
  rw [meshStep_apply]; exact div_ne_zero hL (by positivity)

/-- Identity `(N + 1) * meshStep L N = L`. -/
theorem natCast_add_one_mul_meshStep (L : ℝ) (N : ℕ) : ((N : ℝ) + 1) * meshStep L N = L := by
  rw [meshStep_apply, mul_div_cancel₀ _ (by positivity)]

/-- Identity `meshStep L N * (N + 1) = L`. -/
theorem meshStep_mul_natCast_add_one (L : ℝ) (N : ℕ) : meshStep L N * ((N : ℝ) + 1) = L := by
  rw [mul_comm, natCast_add_one_mul_meshStep]

/-- Complex-cast grid length identity `((N : ℤ) + 1 : ℂ) * (meshStep L N : ℂ) = (L : ℂ)`. -/
theorem intCast_add_one_mul_ofReal_meshStep (L : ℝ) (N : ℕ) :
    (((N : ℤ) + 1 : ℤ) : ℂ) * (meshStep L N : ℂ) = (L : ℂ) := by
  have h : (((N : ℤ) + 1 : ℤ) : ℝ) * meshStep L N = L := by
    push_cast; exact natCast_add_one_mul_meshStep L N
  exact_mod_cast h

end ShiftAndMesh

/-! ### 2. Semidiscrete Fourier and Temporal Transforms -/

section Transforms

/-- Semidiscrete Fourier transform on the integer index window `[a, b]` with spacing `h`. -/
def sdFourier (h : ℝ) (a b : ℤ) (q : ℤ → ℂ) (k : ℂ) : ℂ :=
  (h : ℂ) * ∑ n ∈ Finset.Icc a b, Complex.exp (-Complex.I * k * (n : ℂ) * (h : ℂ)) * q n

/-- Definitional formula for `sdFourier`. -/
theorem sdFourier_def (h : ℝ) (a b : ℤ) (q : ℤ → ℂ) :
    sdFourier h a b q = fun k ↦
      (h : ℂ) * ∑ n ∈ Finset.Icc a b, Complex.exp (-Complex.I * k * (n : ℂ) * (h : ℂ)) * q n :=
  rfl

/-- Evaluation of `sdFourier` at spectral parameter `k`. -/
@[simp, grind =]
theorem sdFourier_apply (h : ℝ) (a b : ℤ) (q : ℤ → ℂ) (k : ℂ) :
    sdFourier h a b q k =
      (h : ℂ) * ∑ n ∈ Finset.Icc a b, Complex.exp (-Complex.I * k * (n : ℂ) * (h : ℂ)) * q n :=
  rfl

/-- `sdFourier` on the window `[0, N]` written as a `Finset.range (N + 1)` sum. -/
theorem sdFourier_Icc_zero_natCast (h : ℝ) (N : ℕ) (q : ℤ → ℂ) (k : ℂ) :
    sdFourier h 0 (N : ℤ) q k = (h : ℂ) * ∑ m ∈ Finset.range (N + 1),
      Complex.exp (-Complex.I * k * (m : ℂ) * (h : ℂ)) * q (m : ℤ) := by
  rw [sdFourier_apply]; congr 1
  refine Finset.sum_bij (fun m _ ↦ m.toNat) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_)
    (fun b hb ↦ ?_) (fun m hm ↦ ?_)
  · simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
  · simp only [Finset.mem_Icc] at hm₁ hm₂; omega
  · simp only [Finset.mem_range, Finset.mem_Icc] at hb ⊢
    exact ⟨(b : ℤ), ⟨by omega, by omega⟩, Int.toNat_natCast b⟩
  · simp only [Finset.mem_Icc] at hm
    have hm' : ((m.toNat : ℕ) : ℂ) = (m : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hm.1
    rw [hm', Int.toNat_of_nonneg hm.1]

/-- `sdFourier` on the Dirichlet interior window `[1, N]` written over `Finset.Icc 1 N` in `ℕ`. -/
theorem sdFourier_Icc_one_natCast (h : ℝ) (N : ℕ) (q : ℤ → ℂ) (k : ℂ) :
    sdFourier h 1 (N : ℤ) q k = (h : ℂ) * ∑ m ∈ Finset.Icc 1 N,
      Complex.exp (-Complex.I * k * (m : ℂ) * (h : ℂ)) * q (m : ℤ) := by
  rw [sdFourier_apply]; congr 1
  refine Finset.sum_bij (fun m _ ↦ m.toNat) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_)
    (fun b hb ↦ ?_) (fun m hm ↦ ?_)
  · simp only [Finset.mem_Icc] at hm ⊢; omega
  · simp only [Finset.mem_Icc] at hm₁ hm₂; omega
  · simp only [Finset.mem_Icc] at hb ⊢
    exact ⟨(b : ℤ), ⟨by omega, by omega⟩, Int.toNat_natCast b⟩
  · simp only [Finset.mem_Icc] at hm
    have hm0 : 0 ≤ m := by omega
    have hm' : ((m.toNat : ℕ) : ℂ) = (m : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hm0
    rw [hm', Int.toNat_of_nonneg hm0]

/-- `sdFourier` on `[1, N]` indexed by `Fin N`. -/
theorem sdFourier_Icc_one_fin (h : ℝ) (N : ℕ) (q : ℤ → ℂ) (k : ℂ) :
    sdFourier h 1 (N : ℤ) q k = (h : ℂ) * ∑ m : Fin N,
      Complex.exp (-Complex.I * k * (((m : ℕ) + 1 : ℕ) : ℂ) * (h : ℂ)) *
        q (((m : ℕ) + 1 : ℕ) : ℤ) := by
  rw [sdFourier_Icc_one_natCast]; congr 1
  refine Finset.sum_bij (fun m hm ↦ ⟨m - 1, by simp only [Finset.mem_Icc] at hm; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_) (fun b _ ↦ ?_) (fun m hm ↦ ?_)
  · simp only [Finset.mem_Icc] at hm₁ hm₂
    have := congrArg Fin.val heq; dsimp only at this; omega
  · refine ⟨(b : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, b.isLt⟩, ?_⟩; ext; simp
  · simp only [Finset.mem_Icc] at hm; dsimp only
    have hm' : m - 1 + 1 = m := by omega
    rw [hm']

/-- `sdFourier` is additive in the grid function. -/
theorem sdFourier_add (h : ℝ) (a b : ℤ) (p q : ℤ → ℂ) (k : ℂ) :
    sdFourier h a b (p + q) k = sdFourier h a b p k + sdFourier h a b q k := by
  simp only [sdFourier_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- `sdFourier` preserves subtraction in the grid function. -/
theorem sdFourier_sub (h : ℝ) (a b : ℤ) (p q : ℤ → ℂ) (k : ℂ) :
    sdFourier h a b (p - q) k = sdFourier h a b p k - sdFourier h a b q k := by
  simp only [sdFourier_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- `sdFourier` commutes with left multiplication by a constant. -/
theorem sdFourier_const_mul (h : ℝ) (a b : ℤ) (c : ℂ) (q : ℤ → ℂ) (k : ℂ) :
    sdFourier h a b (fun n ↦ c * q n) k = c * sdFourier h a b q k := by
  simp only [sdFourier_apply]
  have hsum : ∑ n ∈ Finset.Icc a b, Complex.exp (-Complex.I * k * (n : ℂ) * (h : ℂ)) *
      (c * q n) =
      c * ∑ n ∈ Finset.Icc a b, Complex.exp (-Complex.I * k * (n : ℂ) * (h : ℂ)) * q n := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hsum]; ring

/-- `sdFourier` depends only on the values of `q` on `Finset.Icc a b`. -/
theorem sdFourier_congr {h : ℝ} {a b : ℤ} {p q : ℤ → ℂ}
    (hpq : ∀ n ∈ Finset.Icc a b, p n = q n) (k : ℂ) :
    sdFourier h a b p k = sdFourier h a b q k := by
  simp only [sdFourier_apply]; congr 1; exact Finset.sum_congr rfl fun n hn ↦ by rw [hpq n hn]

/-- Evaluation of `sdFourier` at `-k`. -/
theorem sdFourier_neg (h : ℝ) (a b : ℤ) (q : ℤ → ℂ) (k : ℂ) :
    sdFourier h a b q (-k) =
      (h : ℂ) * ∑ n ∈ Finset.Icc a b, Complex.exp (Complex.I * k * (n : ℂ) * (h : ℂ)) * q n := by
  simp only [sdFourier_apply, mul_neg, neg_mul, neg_neg]

/-- Reflection identity `sdFourier h (-b) (-a) (fun n ↦ q (-n)) k = sdFourier h a b q (-k)`. -/
theorem sdFourier_neg_eq_reflect (h : ℝ) (a b : ℤ) (q : ℤ → ℂ) (k : ℂ) :
    sdFourier h (-b) (-a) (fun n ↦ q (-n)) k = sdFourier h a b q (-k) := by
  rw [sdFourier_apply, sdFourier_neg]; congr 1
  refine Finset.sum_bij (fun n _ ↦ -n) (fun n hn ↦ ?_) (fun _ _ _ _ h' ↦ neg_inj.mp h')
    (fun m hm ↦ ⟨-m, ?_, neg_neg m⟩) (fun n _ ↦ ?_)
  · simp only [Finset.mem_Icc] at hn ⊢; omega
  · simp only [Finset.mem_Icc] at hm ⊢; omega
  · simp

/-- Sine combination `sdFourier h a b q k - sdFourier h a b q (-k)`. -/
theorem sdFourier_sub_sdFourier_neg (h : ℝ) (a b : ℤ) (q : ℤ → ℂ) (k : ℂ) :
    sdFourier h a b q k - sdFourier h a b q (-k) =
      -2 * Complex.I * (h : ℂ) *
        ∑ n ∈ Finset.Icc a b, Complex.sin (k * (n : ℂ) * (h : ℂ)) * q n := by
  rw [sdFourier_apply, sdFourier_neg, ← mul_sub, ← Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.Icc a b,
      Complex.exp (-Complex.I * k * (n : ℂ) * (h : ℂ)) * q n -
        Complex.exp (Complex.I * k * (n : ℂ) * (h : ℂ)) * q n =
      (-2 * Complex.I) * (Complex.sin (k * (n : ℂ) * (h : ℂ)) * q n) := by
    intro n _; rw [Complex.sin]
    have he2 : k * (n : ℂ) * (h : ℂ) * Complex.I = Complex.I * k * (n : ℂ) * (h : ℂ) := by ring
    have he1 : -(k * (n : ℂ) * (h : ℂ)) * Complex.I = -Complex.I * k * (n : ℂ) * (h : ℂ) := by
      ring
    rw [he1, he2]
    linear_combination (Complex.exp (-Complex.I * k * (n : ℂ) * (h : ℂ)) -
      Complex.exp (Complex.I * k * (n : ℂ) * (h : ℂ))) * q n * Complex.I_sq
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; ring

/-- Cosine combination `sdFourier h a b q k + sdFourier h a b q (-k)`. -/
theorem sdFourier_add_sdFourier_neg (h : ℝ) (a b : ℤ) (q : ℤ → ℂ) (k : ℂ) :
    sdFourier h a b q k + sdFourier h a b q (-k) =
      2 * (h : ℂ) * ∑ n ∈ Finset.Icc a b, Complex.cos (k * (n : ℂ) * (h : ℂ)) * q n := by
  rw [sdFourier_apply, sdFourier_neg, ← mul_add, ← Finset.sum_add_distrib]
  have hterm : ∀ n ∈ Finset.Icc a b,
      Complex.exp (-Complex.I * k * (n : ℂ) * (h : ℂ)) * q n +
        Complex.exp (Complex.I * k * (n : ℂ) * (h : ℂ)) * q n =
      2 * (Complex.cos (k * (n : ℂ) * (h : ℂ)) * q n) := by
    intro n _; rw [Complex.cos]
    have he1 : -(k * (n : ℂ) * (h : ℂ)) * Complex.I = -Complex.I * k * (n : ℂ) * (h : ℂ) := by
      ring
    have he2 : k * (n : ℂ) * (h : ℂ) * Complex.I = Complex.I * k * (n : ℂ) * (h : ℂ) := by ring
    rw [he1, he2]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; ring

/-- Periodicity of `k ↦ exp (I * k * n * h)` with period `2π / h`. -/
theorem periodic_exp_I_mul_int (h : ℝ) (n : ℤ) :
    Function.Periodic (fun k : ℂ ↦ Complex.exp (Complex.I * k * (n : ℂ) * (h : ℂ)))
      (2 * (Real.pi : ℂ) / (h : ℂ)) := by
  intro k; dsimp only; rcases eq_or_ne h 0 with rfl | hh
  · simp
  · have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    have hexp : Complex.I * (k + 2 * (Real.pi : ℂ) / (h : ℂ)) * (n : ℂ) * (h : ℂ) =
        Complex.I * k * (n : ℂ) * (h : ℂ) + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      field_simp [hh']
    rw [hexp]; exact (Complex.exp_periodic.int_mul n) _

/-- Periodicity of `k ↦ exp (-I * k * n * h)` with period `2π / h`. -/
theorem periodic_exp_neg_I_mul_int (h : ℝ) (n : ℤ) :
    Function.Periodic (fun k : ℂ ↦ Complex.exp (-Complex.I * k * (n : ℂ) * (h : ℂ)))
      (2 * (Real.pi : ℂ) / (h : ℂ)) := by
  intro k; dsimp only; rcases eq_or_ne h 0 with rfl | hh
  · simp
  · have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    have hexp : -Complex.I * (k + 2 * (Real.pi : ℂ) / (h : ℂ)) * (n : ℂ) * (h : ℂ) =
        -Complex.I * k * (n : ℂ) * (h : ℂ) + ((-n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; field_simp [hh']; ring
    rw [hexp]; exact (Complex.exp_periodic.int_mul (-n)) _

/-- Periodicity of `k ↦ exp (2 * I * k * M * h)` with period `2π / h`. -/
theorem periodic_exp_two_I_mul_int (h : ℝ) (M : ℤ) :
    Function.Periodic (fun k : ℂ ↦ Complex.exp (2 * Complex.I * k * (M : ℂ) * (h : ℂ)))
      (2 * (Real.pi : ℂ) / (h : ℂ)) := by
  intro k; dsimp only
  have h1 : 2 * Complex.I * (k + 2 * (Real.pi : ℂ) / (h : ℂ)) * (M : ℂ) * (h : ℂ) =
      Complex.I * (k + 2 * (Real.pi : ℂ) / (h : ℂ)) * (((2 * M : ℤ) : ℂ)) * (h : ℂ) := by
    push_cast; ring
  have h2 : 2 * Complex.I * k * (M : ℂ) * (h : ℂ) =
      Complex.I * k * (((2 * M : ℤ) : ℂ)) * (h : ℂ) := by push_cast; ring
  rw [h1, h2]; exact periodic_exp_I_mul_int h (2 * M) k

/-- `sdFourier` is periodic in `k` with period `2π / h`. -/
theorem sdFourier_add_two_pi_div (h : ℝ) (a b : ℤ) (q : ℤ → ℂ) (k : ℂ) :
    sdFourier h a b q (k + 2 * (Real.pi : ℂ) / (h : ℂ)) = sdFourier h a b q k := by
  simp only [sdFourier_apply]; congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hn := periodic_exp_neg_I_mul_int h n k; dsimp only at hn; rw [hn]

/-- Function-level `2π / h`-periodicity of `sdFourier`. -/
theorem periodic_sdFourier (h : ℝ) (a b : ℤ) (q : ℤ → ℂ) :
    Function.Periodic (sdFourier h a b q) (2 * (Real.pi : ℂ) / (h : ℂ)) :=
  sdFourier_add_two_pi_div h a b q

/-- `sdFourier` is entire in `k`. -/
@[fun_prop]
theorem differentiable_sdFourier (h : ℝ) (a b : ℤ) (q : ℤ → ℂ) :
    Differentiable ℂ (sdFourier h a b q) := by rw [sdFourier_def]; fun_prop

/-- `sdFourier` is continuous in `k`. -/
theorem continuous_sdFourier (h : ℝ) (a b : ℤ) (q : ℤ → ℂ) :
    Continuous (sdFourier h a b q) := (differentiable_sdFourier h a b q).continuous

/-- `sdFourier` is analytic at every `k : ℂ`. -/
theorem analyticAt_sdFourier (h : ℝ) (a b : ℤ) (q : ℤ → ℂ) (k : ℂ) :
    AnalyticAt ℂ (sdFourier h a b q) k := (differentiable_sdFourier h a b q).analyticAt k

/-- Norm of `exp (I * (x + y * I) * n * h)` for real `x, y, h`. -/
theorem norm_exp_I_mul_add_mul_I (x y h : ℝ) (n : ℤ) :
    ‖Complex.exp (Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I) * (n : ℂ) * (h : ℂ))‖ =
      Real.exp (-y * (n : ℝ) * h) := by
  rw [Complex.norm_exp]; congr 1
  have hre : Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I) * (n : ℂ) * (h : ℂ) =
      ((-y * (n : ℝ) * h : ℝ) : ℂ) + ((x * (n : ℝ) * h : ℝ) : ℂ) * Complex.I := by
    push_cast; linear_combination (n : ℂ) * (h : ℂ) * (y : ℂ) * Complex.I_sq
  rw [hre]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero]; ring

/-- Norm of `exp (-I * (x + y * I) * n * h)` for real `x, y, h`. -/
theorem norm_exp_neg_I_mul_add_mul_I (x y h : ℝ) (n : ℤ) :
    ‖Complex.exp (-Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I) * (n : ℂ) * (h : ℂ))‖ =
      Real.exp (y * (n : ℝ) * h) := by
  rw [Complex.norm_exp]; congr 1
  have hre : -Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I) * (n : ℂ) * (h : ℂ) =
      ((y * (n : ℝ) * h : ℝ) : ℂ) + ((-x * (n : ℝ) * h : ℝ) : ℂ) * Complex.I := by
    push_cast; linear_combination -(n : ℂ) * (h : ℂ) * (y : ℂ) * Complex.I_sq
  rw [hre]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero]; ring

/-- Pointwise norm estimate on `sdFourier h a b q (x + y * I)`. -/
theorem norm_sdFourier_add_mul_I_le (h : ℝ) (a b : ℤ) (q : ℤ → ℂ) (x y : ℝ) :
    ‖sdFourier h a b q ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      |h| * ∑ n ∈ Finset.Icc a b, Real.exp (y * (n : ℝ) * h) * ‖q n‖ := by
  rw [sdFourier_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
  rw [norm_mul, norm_exp_neg_I_mul_add_mul_I]

/-- Semidiscrete inverse Fourier transform on `[-π / h, π / h]`. -/
def sdInvFourier (h : ℝ) (n : ℤ) (qhat : ℂ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ *
    ∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h),
      Complex.exp (Complex.I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * qhat k

/-- Definitional formula for `sdInvFourier`. -/
theorem sdInvFourier_def (h : ℝ) (n : ℤ) (qhat : ℂ → ℂ) :
    sdInvFourier h n qhat = (2 * (Real.pi : ℂ))⁻¹ *
      ∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h),
        Complex.exp (Complex.I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * qhat k := rfl

/-- Evaluation of `sdInvFourier`. -/
@[simp, grind =]
theorem sdInvFourier_apply (h : ℝ) (n : ℤ) (qhat : ℂ → ℂ) :
    sdInvFourier h n qhat = (2 * (Real.pi : ℂ))⁻¹ *
      ∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h),
        Complex.exp (Complex.I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * qhat k := rfl

/-- `sdInvFourier` is additive on interval-integrable spectral transforms. -/
theorem sdInvFourier_add {h : ℝ} {n : ℤ} {p q : ℂ → ℂ}
    (hp : IntervalIntegrable (fun k : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * p k)
      volume (-(Real.pi / h)) (Real.pi / h))
    (hq : IntervalIntegrable (fun k : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * q k)
      volume (-(Real.pi / h)) (Real.pi / h)) :
    sdInvFourier h n (p + q) = sdInvFourier h n p + sdInvFourier h n q := by
  simp only [sdInvFourier_apply, Pi.add_apply, mul_add]
  rw [intervalIntegral.integral_add hp hq, mul_add]

/-- `sdInvFourier` preserves subtraction on interval-integrable spectral transforms. -/
theorem sdInvFourier_sub {h : ℝ} {n : ℤ} {p q : ℂ → ℂ}
    (hp : IntervalIntegrable (fun k : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * p k)
      volume (-(Real.pi / h)) (Real.pi / h))
    (hq : IntervalIntegrable (fun k : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * q k)
      volume (-(Real.pi / h)) (Real.pi / h)) :
    sdInvFourier h n (p - q) = sdInvFourier h n p - sdInvFourier h n q := by
  simp only [sdInvFourier_apply, Pi.sub_apply, mul_sub]
  rw [intervalIntegral.integral_sub hp hq, mul_sub]

/-- `sdInvFourier` commutes with left multiplication by a constant. -/
theorem sdInvFourier_const_mul (h : ℝ) (n : ℤ) (c : ℂ) (qhat : ℂ → ℂ) :
    sdInvFourier h n (fun k ↦ c * qhat k) = c * sdInvFourier h n qhat := by
  simp only [sdInvFourier_apply]
  have hmul : (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (n : ℂ) * (h : ℂ)) *
      (c * qhat k)) =
      fun k : ℝ ↦ c * (Complex.exp (Complex.I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * qhat k) :=
    funext fun k ↦ by ring
  rw [hmul, intervalIntegral.integral_const_mul]; ring

/-- General finite-time exponential transform `∫_{t₀}^T e^{W t} v(t) dt`. -/
def timeTransform (v : ℝ → ℂ) (W : ℂ) (t₀ T : ℝ) : ℂ :=
  ∫ t in t₀..T, Complex.exp (W * (t : ℂ)) * v t

/-- Definitional formula for `timeTransform`. -/
theorem timeTransform_def (v : ℝ → ℂ) (W : ℂ) (t₀ T : ℝ) :
    timeTransform v W t₀ T = ∫ t in t₀..T, Complex.exp (W * (t : ℂ)) * v t := rfl

/-- Evaluation of `timeTransform`. -/
@[simp, grind =]
theorem timeTransform_apply (v : ℝ → ℂ) (W : ℂ) (t₀ T : ℝ) :
    timeTransform v W t₀ T = ∫ t in t₀..T, Complex.exp (W * (t : ℂ)) * v t := rfl

/-- Left-boundary nodal time transform `f_j(W, T) = ∫_0^T e^{W t} q_j(t) dt`. -/
def leftTimeTransform (j : ℤ) (q : ℤ → ℝ → ℂ) (W : ℂ) (T : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..T, Complex.exp (W * (t : ℂ)) * q j t

/-- Definitional formula for `leftTimeTransform`. -/
theorem leftTimeTransform_def (j : ℤ) (q : ℤ → ℝ → ℂ) (W : ℂ) (T : ℝ) :
    leftTimeTransform j q W T = ∫ t in (0 : ℝ)..T, Complex.exp (W * (t : ℂ)) * q j t := rfl

/-- Evaluation of `leftTimeTransform`. -/
@[simp, grind =]
theorem leftTimeTransform_apply (j : ℤ) (q : ℤ → ℝ → ℂ) (W : ℂ) (T : ℝ) :
    leftTimeTransform j q W T = ∫ t in (0 : ℝ)..T, Complex.exp (W * (t : ℂ)) * q j t := rfl

/-- `leftTimeTransform` as a `timeTransform` on `(0, T)`. -/
theorem leftTimeTransform_eq_timeTransform (j : ℤ) (q : ℤ → ℝ → ℂ) (W : ℂ) (T : ℝ) :
    leftTimeTransform j q W T = timeTransform (q j) W 0 T := rfl

/-- Right-boundary nodal time transform `g_j(W, T) = ∫_0^T e^{W t} q_{N+1+j}(t) dt`. -/
def rightTimeTransform (N : ℕ) (j : ℤ) (q : ℤ → ℝ → ℂ) (W : ℂ) (T : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..T, Complex.exp (W * (t : ℂ)) * q ((N : ℤ) + 1 + j) t

/-- Definitional formula for `rightTimeTransform`. -/
theorem rightTimeTransform_def (N : ℕ) (j : ℤ) (q : ℤ → ℝ → ℂ) (W : ℂ) (T : ℝ) :
    rightTimeTransform N j q W T =
      ∫ t in (0 : ℝ)..T, Complex.exp (W * (t : ℂ)) * q ((N : ℤ) + 1 + j) t := rfl

/-- Evaluation of `rightTimeTransform`. -/
@[simp, grind =]
theorem rightTimeTransform_apply (N : ℕ) (j : ℤ) (q : ℤ → ℝ → ℂ) (W : ℂ) (T : ℝ) :
    rightTimeTransform N j q W T =
      ∫ t in (0 : ℝ)..T, Complex.exp (W * (t : ℂ)) * q ((N : ℤ) + 1 + j) t := rfl

/-- `rightTimeTransform` as a `timeTransform` on `(0, T)`. -/
theorem rightTimeTransform_eq_timeTransform (N : ℕ) (j : ℤ) (q : ℤ → ℝ → ℂ) (W : ℂ) (T : ℝ) :
    rightTimeTransform N j q W T = timeTransform (q ((N : ℤ) + 1 + j)) W 0 T := rfl

/-- `timeTransform` is additive in the time profile when both profiles are integrable. -/
theorem timeTransform_add {u v : ℝ → ℂ} {W : ℂ} {t₀ T : ℝ}
    (hu : IntervalIntegrable u volume t₀ T) (hv : IntervalIntegrable v volume t₀ T) :
    timeTransform (u + v) W t₀ T = timeTransform u W t₀ T + timeTransform v W t₀ T := by
  have hc : Continuous fun t : ℝ ↦ Complex.exp (W * (t : ℂ)) := by fun_prop
  simp only [timeTransform_apply, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add (hu.continuousOn_mul hc.continuousOn)
    (hv.continuousOn_mul hc.continuousOn)

/-- `timeTransform` commutes with left multiplication by a constant. -/
theorem timeTransform_const_mul (c : ℂ) (v : ℝ → ℂ) (W : ℂ) (t₀ T : ℝ) :
    timeTransform (fun t ↦ c * v t) W t₀ T = c * timeTransform v W t₀ T := by
  simp only [timeTransform_apply]
  have hfun : (fun t : ℝ ↦ Complex.exp (W * (t : ℂ)) * (c * v t)) =
      fun t : ℝ ↦ c * (Complex.exp (W * (t : ℂ)) * v t) := funext fun t ↦ by ring
  rw [hfun, intervalIntegral.integral_const_mul]

/-- The time transform `W ↦ timeTransform v W t₀ T` is entire for every `v : ℝ → ℂ`. -/
@[fun_prop]
theorem differentiable_timeTransform (v : ℝ → ℂ) (t₀ T : ℝ) :
    Differentiable ℂ (fun W ↦ timeTransform v W t₀ T) := by
  have h := TauCeti.differentiable_intervalIntegral_mul_cexp_neg_mul (f := v) (a := t₀) (b := T)
  have hcomp : (fun W : ℂ ↦ timeTransform v W t₀ T) =
      (fun z : ℂ ↦ ∫ t in t₀..T, v t * Complex.exp (-z * (t : ℂ))) ∘ fun W : ℂ ↦ -W := by
    funext W; simp only [Function.comp_apply, timeTransform_apply, neg_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  rw [hcomp]; exact h.comp differentiable_neg

/-- Composition of `timeTransform` with an entire dispersion relation `W` is entire. -/
theorem differentiable_timeTransform_comp {v : ℝ → ℂ} {W : ℂ → ℂ} {t₀ T : ℝ}
    (hW : Differentiable ℂ W) : Differentiable ℂ (fun k ↦ timeTransform v (W k) t₀ T) :=
  (differentiable_timeTransform v t₀ T).comp hW

/-- Composition of `timeTransform` with a function holomorphic on `s` is holomorphic on `s`. -/
theorem differentiableOn_timeTransform_comp {v : ℝ → ℂ} {W : ℂ → ℂ} {s : Set ℂ} {t₀ T : ℝ}
    (hW : DifferentiableOn ℂ W s) :
    DifferentiableOn ℂ (fun k ↦ timeTransform v (W k) t₀ T) s :=
  (differentiable_timeTransform v t₀ T).comp_differentiableOn hW

/-- Composition of `timeTransform` with a function differentiable at `k` is differentiable
at `k`. -/
theorem differentiableAt_timeTransform_comp {v : ℝ → ℂ} {W : ℂ → ℂ} {k : ℂ} {t₀ T : ℝ}
    (hW : DifferentiableAt ℂ W k) :
    DifferentiableAt ℂ (fun ζ ↦ timeTransform v (W ζ) t₀ T) k :=
  (differentiable_timeTransform v t₀ T (W k)).comp k hW

/-- Composition of `leftTimeTransform` with an entire dispersion relation `W` is entire. -/
theorem differentiable_leftTimeTransform_comp (j : ℤ) (q : ℤ → ℝ → ℂ) {W : ℂ → ℂ} (T : ℝ)
    (hW : Differentiable ℂ W) : Differentiable ℂ (fun k ↦ leftTimeTransform j q (W k) T) :=
  differentiable_timeTransform_comp hW

/-- Composition of `rightTimeTransform` with an entire dispersion relation `W` is entire. -/
theorem differentiable_rightTimeTransform_comp (N : ℕ) (j : ℤ) (q : ℤ → ℝ → ℂ) {W : ℂ → ℂ}
    (T : ℝ) (hW : Differentiable ℂ W) :
    Differentiable ℂ (fun k ↦ rightTimeTransform N j q (W k) T) :=
  differentiable_timeTransform_comp hW

private lemma hasDerivAt_ofReal_mul (W : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ W * (τ : ℂ)) W t := by
  simpa only [zero_mul, mul_one, zero_add, Complex.ofRealCLM_apply, Complex.ofReal_one] using
    (hasDerivAt_const t W).fun_mul (Complex.ofRealCLM.hasDerivAt (x := t))

/-- Fundamental theorem of calculus for `timeTransform` in the upper endpoint `T`. -/
theorem hasDerivAt_timeTransform {v : ℝ → ℂ} {W : ℂ} {t₀ T : ℝ} (hv : Continuous v) :
    HasDerivAt (fun τ : ℝ ↦ timeTransform v W t₀ τ) (Complex.exp (W * (T : ℂ)) * v T) T := by
  have hc : Continuous fun t : ℝ ↦ Complex.exp (W * (t : ℂ)) * v t := by fun_prop
  simpa only [timeTransform_apply] using intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable t₀ T) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Derivative of `τ ↦ exp (-W * τ) * timeTransform v W 0 τ`. -/
theorem hasDerivAt_exp_neg_mul_timeTransform {v : ℝ → ℂ} {W : ℂ} {T : ℝ} (hv : Continuous v) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (-W * (τ : ℂ)) * timeTransform v W 0 τ)
      (-W * (Complex.exp (-W * (T : ℂ)) * timeTransform v W 0 T) + v T) T := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-W * (τ : ℂ)))
      (Complex.exp (-W * (T : ℂ)) * (-W)) T :=
    (Complex.hasDerivAt_exp _).comp T (hasDerivAt_ofReal_mul (-W) T)
  have h2 := hasDerivAt_timeTransform (W := W) (t₀ := 0) (T := T) hv
  convert h1.fun_mul h2 using 1
  have hcancel : Complex.exp (-W * (T : ℂ)) * (Complex.exp (W * (T : ℂ)) * v T) = v T := by
    rw [← mul_assoc, ← Complex.exp_add]
    have hsum : -W * (T : ℂ) + W * (T : ℂ) = 0 := by ring
    rw [hsum, Complex.exp_zero, one_mul]
  rw [hcancel]; ring

/-- Uniform bound on `timeTransform v W 0 T` when `W.re ≤ 0`. -/
theorem norm_timeTransform_le_of_re_nonpos {v : ℝ → ℂ} {W : ℂ} {T M : ℝ}
    (hT : 0 ≤ T) (hW : W.re ≤ 0) (hv : ∀ t ∈ Set.Icc 0 T, ‖v t‖ ≤ M) :
    ‖timeTransform v W 0 T‖ ≤ M * T := by
  have hbound : ∀ t ∈ Ι 0 T, ‖Complex.exp (W * (t : ℂ)) * v t‖ ≤ M := fun t ht ↦ by
    rw [uIoc_of_le hT] at ht; rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal]
    have hexp := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hW ht.1.le)
    simpa only [one_mul] using mul_le_mul hexp (hv t ⟨ht.1.le, ht.2⟩) (norm_nonneg _) zero_le_one
  simpa only [timeTransform_apply, sub_zero, abs_of_nonneg hT] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- Uniform bound on `exp (-W * T) * timeTransform v W 0 T` when `0 ≤ W.re`. -/
theorem norm_exp_neg_mul_timeTransform_le_of_re_nonneg {v : ℝ → ℂ} {W : ℂ} {T M : ℝ}
    (hT : 0 ≤ T) (hW : 0 ≤ W.re) (hv : ∀ t ∈ Set.Icc 0 T, ‖v t‖ ≤ M) :
    ‖Complex.exp (-W * (T : ℂ)) * timeTransform v W 0 T‖ ≤ M * T := by
  have hrew : Complex.exp (-W * (T : ℂ)) * timeTransform v W 0 T =
      ∫ t in (0 : ℝ)..T, Complex.exp (-W * ((T - t : ℝ) : ℂ)) * v t := by
    rw [timeTransform_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hrew]
  have hbound : ∀ t ∈ Ι 0 T, ‖Complex.exp (-W * ((T - t : ℝ) : ℂ)) * v t‖ ≤ M := fun t ht ↦ by
    rw [uIoc_of_le hT] at ht
    rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
    have hexp := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hW) (sub_nonneg.mpr ht.2))
    simpa only [one_mul] using mul_le_mul hexp (hv t ⟨ht.1.le, ht.2⟩) (norm_nonneg _) zero_le_one
  simpa only [sub_zero, abs_of_nonneg hT] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound

end Transforms

/-! ### 3. Discrete Fourier Orthogonality and Inversion -/

section Orthogonality

/-- Orthogonality integral of `exp (I * k * m * h)` over `[-π / h, π / h]`. -/
theorem integral_exp_int_mul_eq {h : ℝ} (hh : 0 < h) (m : ℤ) :
    ∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h),
      Complex.exp (Complex.I * (k : ℂ) * (m : ℂ) * (h : ℂ)) =
    if m = 0 then 2 * (Real.pi : ℂ) / (h : ℂ) else 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast; ring
  · rw [ite_eq_right hm]
    let c : ℂ := Complex.I * (m : ℂ) * (h : ℂ)
    have hc : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm))
        (Complex.ofReal_ne_zero.mpr hh.ne')
    have hfun : (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (m : ℂ) * (h : ℂ))) =
        fun k : ℝ ↦ Complex.exp (c * (k : ℂ)) := funext fun k ↦ by dsimp only [c]; ring_nf
    rw [hfun, _root_.integral_exp_mul_complex hc]
    have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    have hdiff : c * ((Real.pi / h : ℝ) : ℂ) =
        c * ((-(Real.pi / h) : ℝ) : ℂ) + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp only [c]; push_cast; field_simp [hh']; ring
    rw [hdiff, (Complex.exp_periodic.int_mul m) _, sub_self, zero_div]

/-- Exact semidiscrete Fourier orthogonality on `[-π / h, π / h]`. -/
theorem integral_exp_sub_mul_eq {h : ℝ} (hh : 0 < h) (m n : ℤ) :
    ∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h),
      Complex.exp (Complex.I * (k : ℂ) * ((n - m : ℤ) : ℂ) * (h : ℂ)) =
    if n = m then 2 * (Real.pi : ℂ) / (h : ℂ) else 0 := by
  simpa only [sub_eq_zero] using integral_exp_int_mul_eq hh (n - m)

/-- Semidiscrete Fourier inversion on any index window `[a, b]`, returning `0` outside `[a, b]`. -/
theorem sdInvFourier_sdFourier_ite {h : ℝ} (hh : 0 < h) (a b n : ℤ) (q : ℤ → ℂ) :
    sdInvFourier h n (sdFourier h a b q) = if n ∈ Finset.Icc a b then q n else 0 := by
  rw [sdInvFourier_apply]
  have hfun : (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (n : ℂ) * (h : ℂ)) *
      sdFourier h a b q (k : ℂ)) =
      fun k : ℝ ↦ (h : ℂ) * ∑ m ∈ Finset.Icc a b,
        Complex.exp (Complex.I * (k : ℂ) * ((n - m : ℤ) : ℂ) * (h : ℂ)) * q m := by
    funext k; simp only [sdFourier_apply]; rw [mul_left_comm, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hint : ∀ m ∈ Finset.Icc a b, IntervalIntegrable
      (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * ((n - m : ℤ) : ℂ) * (h : ℂ)) * q m)
      volume (-(Real.pi / h)) (Real.pi / h) := fun m _ ↦
    (by fun_prop : Continuous fun k : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * ((n - m : ℤ) : ℂ) * (h : ℂ)) * q m).intervalIntegrable _ _
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hint]
  have heval : ∑ m ∈ Finset.Icc a b, ∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h),
      Complex.exp (Complex.I * (k : ℂ) * ((n - m : ℤ) : ℂ) * (h : ℂ)) * q m =
      ∑ m ∈ Finset.Icc a b, (if n = m then 2 * (Real.pi : ℂ) / (h : ℂ) else 0) * q m :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [intervalIntegral.integral_mul_const, integral_exp_sub_mul_eq hh m n]
  rw [heval]
  by_cases hn : n ∈ Finset.Icc a b
  · rw [ite_eq_left hn, Finset.sum_eq_single_of_mem n hn (fun m _ hmn ↦ by
      rw [ite_eq_right hmn.symm, zero_mul]), ite_eq_left rfl]
    have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hh', hpi]
  · rw [ite_eq_right hn, Finset.sum_eq_zero (fun m hm ↦ by
      have hne : n ≠ m := fun heq ↦ hn (heq ▸ hm)
      rw [ite_eq_right hne, zero_mul]), mul_zero, mul_zero]

/-- Exact semidiscrete Fourier inversion theorem for `n ∈ [a, b]`. -/
theorem sdInvFourier_sdFourier {h : ℝ} (hh : 0 < h) {a b n : ℤ} (q : ℤ → ℂ)
    (han : a ≤ n) (hnb : n ≤ b) :
    sdInvFourier h n (sdFourier h a b q) = q n := by
  rw [sdInvFourier_sdFourier_ite hh a b n q, ite_eq_left (Finset.mem_Icc.mpr ⟨han, hnb⟩)]

/-- Semidiscrete inverse Fourier transform applied to `k ↦ sdFourier h a b q (-k)`. -/
theorem sdInvFourier_sdFourier_neg_ite {h : ℝ} (hh : 0 < h) (a b n : ℤ) (q : ℤ → ℂ) :
    sdInvFourier h n (fun k ↦ sdFourier h a b q (-k)) =
      if -n ∈ Finset.Icc a b then q (-n) else 0 := by
  have hfun : (fun k ↦ sdFourier h a b q (-k)) = sdFourier h (-b) (-a) (fun m ↦ q (-m)) :=
    funext fun k ↦ (sdFourier_neg_eq_reflect h a b q k).symm
  rw [hfun, sdInvFourier_sdFourier_ite hh (-b) (-a) n (fun m ↦ q (-m))]
  have hmem : n ∈ Finset.Icc (-b) (-a) ↔ -n ∈ Finset.Icc a b := by
    simp only [Finset.mem_Icc]; omega
  simp only [hmem]

end Orthogonality

/-! ### 4. Contour Shifting, Exponential Decay Vanishing, and Residue Formula -/

section ContourTools

/-- Horizontal shift invariance of period integrals for any real-periodic holomorphic function. -/
theorem intervalIntegral_shift_im_eq_of_periodic {F : ℂ → ℂ} {x₁ p y₁ y₂ : ℝ}
    (hper : Function.Periodic F (p : ℂ))
    (hc : ContinuousOn F ([[x₁, x₁ + p]] ×ℂ [[y₁, y₂]]))
    (hd : DifferentiableOn ℂ F (Ioo (min x₁ (x₁ + p)) (max x₁ (x₁ + p)) ×ℂ
      Ioo (min y₁ y₂) (max y₁ y₂))) :
    ∫ x : ℝ in x₁..(x₁ + p), F ((x : ℂ) + (y₁ : ℂ) * Complex.I) =
      ∫ x : ℝ in x₁..(x₁ + p), F ((x : ℂ) + (y₂ : ℂ) * Complex.I) := by
  let z : ℂ := (x₁ : ℂ) + (y₁ : ℂ) * Complex.I
  let w : ℂ := ((x₁ + p : ℝ) : ℂ) + (y₂ : ℂ) * Complex.I
  have hzre : z.re = x₁ := by simp [z]
  have hwre : w.re = x₁ + p := by simp [w]
  have hzim : z.im = y₁ := by simp [z]
  have hwim : w.im = y₂ := by simp [w]
  have hrect := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    F z w (by simpa only [hzre, hwre, hzim, hwim] using hc)
    (by simpa only [hzre, hwre, hzim, hwim] using hd)
  simp only [hzre, hwre, hzim, hwim, smul_eq_mul] at hrect
  have hvert : ∫ y : ℝ in y₁..y₂, F (((x₁ + p : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
      ∫ y : ℝ in y₁..y₂, F ((x₁ : ℂ) + (y : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hadd : ((x₁ + p : ℝ) : ℂ) + (y : ℂ) * Complex.I =
        ((x₁ : ℂ) + (y : ℂ) * Complex.I) + (p : ℂ) := by push_cast; ring
    rw [hadd, hper]
  rw [hvert] at hrect; linear_combination hrect

/-- Horizontal shift invariance on `[-π / h, π / h]` under `ContinuousOn` and interior
holomorphy. -/
theorem intervalIntegral_shift_im_eq_of_continuousOn {F : ℂ → ℂ} {h y₁ y₂ : ℝ} (hh : 0 < h)
    (hper : Function.Periodic F (2 * (Real.pi : ℂ) / (h : ℂ)))
    (hc : ContinuousOn F ([[-(Real.pi / h), Real.pi / h]] ×ℂ [[y₁, y₂]]))
    (hd : DifferentiableOn ℂ F (Ioo (-(Real.pi / h)) (Real.pi / h) ×ℂ
      Ioo (min y₁ y₂) (max y₁ y₂))) :
    ∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h), F ((x : ℂ) + (y₁ : ℂ) * Complex.I) =
      ∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h), F ((x : ℂ) + (y₂ : ℂ) * Complex.I) := by
  have hp : ((2 * Real.pi / h : ℝ) : ℂ) = 2 * (Real.pi : ℂ) / (h : ℂ) := by push_cast; rfl
  have hpi : 0 < Real.pi / h := div_pos Real.pi_pos hh
  have hx₂ : -(Real.pi / h) + 2 * Real.pi / h = Real.pi / h := by ring
  have hmin : min (-(Real.pi / h)) (-(Real.pi / h) + 2 * Real.pi / h) = -(Real.pi / h) := by
    rw [hx₂]; exact min_eq_left (by linarith)
  have hmax : max (-(Real.pi / h)) (-(Real.pi / h) + 2 * Real.pi / h) = Real.pi / h := by
    rw [hx₂]; exact max_eq_right (by linarith)
  have hres := intervalIntegral_shift_im_eq_of_periodic (hp ▸ hper) (by rwa [hx₂])
    (by rwa [hmin, hmax])
  rwa [hx₂] at hres

/-- Horizontal shift invariance on `[-π / h, π / h]` for `2π / h`-periodic functions holomorphic
on the closed rectangle. -/
theorem intervalIntegral_shift_im_eq {F : ℂ → ℂ} {h y₁ y₂ : ℝ} (hh : 0 < h)
    (hper : Function.Periodic F (2 * (Real.pi : ℂ) / (h : ℂ)))
    (hhol : DifferentiableOn ℂ F ([[-(Real.pi / h), Real.pi / h]] ×ℂ [[y₁, y₂]])) :
    ∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h), F ((x : ℂ) + (y₁ : ℂ) * Complex.I) =
      ∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h), F ((x : ℂ) + (y₂ : ℂ) * Complex.I) := by
  have hpi : -(Real.pi / h) ≤ Real.pi / h := by linarith [div_pos Real.pi_pos hh]
  refine intervalIntegral_shift_im_eq_of_continuousOn hh hper hhol.continuousOn (hhol.mono ?_)
  refine Set.inter_subset_inter (preimage_mono ?_) (preimage_mono Ioo_subset_Icc_self)
  rw [uIcc_of_le hpi]; exact Ioo_subset_Icc_self

/-- Horizontal shift invariance on `[-π / h, π / h]` for entire `2π / h`-periodic functions. -/
theorem intervalIntegral_shift_im_eq_of_differentiable {F : ℂ → ℂ} {h : ℝ} (hh : 0 < h)
    (hper : Function.Periodic F (2 * (Real.pi : ℂ) / (h : ℂ)))
    (hhol : Differentiable ℂ F) (y₁ y₂ : ℝ) :
    ∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h), F ((x : ℂ) + (y₁ : ℂ) * Complex.I) =
      ∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h), F ((x : ℂ) + (y₂ : ℂ) * Complex.I) :=
  intervalIntegral_shift_im_eq hh hper hhol.differentiableOn

private lemma tendsto_integral_exp_decay_filter {F : ℂ → ℂ} {h : ℝ} {C : ℝ → ℝ}
    {l : Filter ℝ} (hh : 0 < h)
    (hbound : ∀ᶠ R : ℝ in l,
      ∀ x ∈ Set.Icc (-(Real.pi / h)) (Real.pi / h),
        ‖F ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤ C R)
    (hC : Filter.Tendsto C l (𝓝 0)) :
    Filter.Tendsto
      (fun R : ℝ ↦ ∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h),
        F ((x : ℂ) + (R : ℂ) * Complex.I))
      l (𝓝 0) := by
  have hpi : -(Real.pi / h) ≤ Real.pi / h := by linarith [div_pos Real.pi_pos hh]
  have hlen : |Real.pi / h - -(Real.pi / h)| = 2 * Real.pi / h := by
    rw [abs_of_nonneg (by linarith)]; ring
  have hlim : Filter.Tendsto (fun R : ℝ ↦ C R * (2 * Real.pi / h)) l (𝓝 0) := by
    simpa only [zero_mul] using hC.mul_const (2 * Real.pi / h)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hbound] with R hR
  have hIoc : ∀ x ∈ Ι (-(Real.pi / h)) (Real.pi / h),
      ‖F ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤ C R := fun x hx ↦
    hR x (Set.Ioc_subset_Icc_self (uIoc_of_le hpi ▸ hx))
  simpa only [hlen] using intervalIntegral.norm_integral_le_of_norm_le_const hIoc

/-- Uniform decay as `Im z → +∞` drives the horizontal period integral to `0`. -/
theorem tendsto_integral_exp_decay_atTop {F : ℂ → ℂ} {h : ℝ} {C : ℝ → ℝ} (hh : 0 < h)
    (hbound : ∀ᶠ R : ℝ in Filter.atTop,
      ∀ x ∈ Set.Icc (-(Real.pi / h)) (Real.pi / h),
        ‖F ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤ C R)
    (hC : Filter.Tendsto C Filter.atTop (𝓝 0)) :
    Filter.Tendsto
      (fun R : ℝ ↦ ∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h),
        F ((x : ℂ) + (R : ℂ) * Complex.I))
      Filter.atTop (𝓝 0) :=
  tendsto_integral_exp_decay_filter hh hbound hC

/-- Uniform decay as `Im z → -∞` drives the horizontal period integral to `0`. -/
theorem tendsto_integral_exp_decay_atBot {F : ℂ → ℂ} {h : ℝ} {C : ℝ → ℝ} (hh : 0 < h)
    (hbound : ∀ᶠ R : ℝ in Filter.atBot,
      ∀ x ∈ Set.Icc (-(Real.pi / h)) (Real.pi / h),
        ‖F ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤ C R)
    (hC : Filter.Tendsto C Filter.atBot (𝓝 0)) :
    Filter.Tendsto
      (fun R : ℝ ↦ ∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h),
        F ((x : ℂ) + (R : ℂ) * Complex.I))
      Filter.atBot (𝓝 0) :=
  tendsto_integral_exp_decay_filter hh hbound hC

/-- Vanishing of a `2π / h`-periodic integral by shifting into `{Im z ≥ y₀}` and decaying as
`Im z → +∞`. -/
theorem intervalIntegral_eq_zero_of_periodic_tendsto_atTop {F : ℂ → ℂ} {h y₀ : ℝ}
    {C : ℝ → ℝ} (hh : 0 < h)
    (hper : Function.Periodic F (2 * (Real.pi : ℂ) / (h : ℂ)))
    (hc : ContinuousOn F ([[-(Real.pi / h), Real.pi / h]] ×ℂ Set.Ici y₀))
    (hd : DifferentiableOn ℂ F (Ioo (-(Real.pi / h)) (Real.pi / h) ×ℂ Set.Ioi y₀))
    (hbound : ∀ᶠ R : ℝ in Filter.atTop,
      ∀ x ∈ Set.Icc (-(Real.pi / h)) (Real.pi / h),
        ‖F ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤ C R)
    (hC : Filter.Tendsto C Filter.atTop (𝓝 0)) :
    ∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h), F ((x : ℂ) + (y₀ : ℂ) * Complex.I) = 0 := by
  have heq : ∀ᶠ R : ℝ in Filter.atTop,
      ∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h), F ((x : ℂ) + (R : ℂ) * Complex.I) =
      ∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h), F ((x : ℂ) + (y₀ : ℂ) * Complex.I) := by
    filter_upwards [Filter.eventually_ge_atTop y₀] with R hR
    refine (intervalIntegral_shift_im_eq_of_continuousOn hh hper (hc.mono ?_) (hd.mono ?_)).symm
    · refine Set.inter_subset_inter Subset.rfl (preimage_mono ?_)
      rw [uIcc_of_le hR]; exact Set.Icc_subset_Ici_self
    · refine Set.inter_subset_inter Subset.rfl (preimage_mono ?_)
      rw [min_eq_left hR, max_eq_right hR]; exact Set.Ioo_subset_Ioi_self
  exact tendsto_nhds_unique tendsto_const_nhds
    ((tendsto_integral_exp_decay_atTop hh hbound hC).congr' heq)

/-- Vanishing of a `2π / h`-periodic integral by shifting into `{Im z ≤ y₀}` and decaying as
`Im z → -∞`. -/
theorem intervalIntegral_eq_zero_of_periodic_tendsto_atBot {F : ℂ → ℂ} {h y₀ : ℝ}
    {C : ℝ → ℝ} (hh : 0 < h)
    (hper : Function.Periodic F (2 * (Real.pi : ℂ) / (h : ℂ)))
    (hc : ContinuousOn F ([[-(Real.pi / h), Real.pi / h]] ×ℂ Set.Iic y₀))
    (hd : DifferentiableOn ℂ F (Ioo (-(Real.pi / h)) (Real.pi / h) ×ℂ Set.Iio y₀))
    (hbound : ∀ᶠ R : ℝ in Filter.atBot,
      ∀ x ∈ Set.Icc (-(Real.pi / h)) (Real.pi / h),
        ‖F ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤ C R)
    (hC : Filter.Tendsto C Filter.atBot (𝓝 0)) :
    ∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h), F ((x : ℂ) + (y₀ : ℂ) * Complex.I) = 0 := by
  have heq : ∀ᶠ R : ℝ in Filter.atBot,
      ∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h), F ((x : ℂ) + (R : ℂ) * Complex.I) =
      ∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h), F ((x : ℂ) + (y₀ : ℂ) * Complex.I) := by
    filter_upwards [Filter.eventually_le_atBot y₀] with R hR
    refine (intervalIntegral_shift_im_eq_of_continuousOn hh hper (hc.mono ?_) (hd.mono ?_)).symm
    · refine Set.inter_subset_inter Subset.rfl (preimage_mono ?_)
      rw [uIcc_of_ge hR]; exact Set.Icc_subset_Iic_self
    · refine Set.inter_subset_inter Subset.rfl (preimage_mono ?_)
      rw [min_eq_right hR, max_eq_left hR]; exact Set.Ioo_subset_Iio_self
  exact tendsto_nhds_unique tendsto_const_nhds
    ((tendsto_integral_exp_decay_atBot hh hbound hC).congr' heq)

/-- Entire specialization of `intervalIntegral_eq_zero_of_periodic_tendsto_atTop`. -/
theorem intervalIntegral_eq_zero_of_periodic_differentiable_tendsto_atTop {F : ℂ → ℂ}
    {h : ℝ} {C : ℝ → ℝ} (hh : 0 < h)
    (hper : Function.Periodic F (2 * (Real.pi : ℂ) / (h : ℂ)))
    (hhol : Differentiable ℂ F)
    (hbound : ∀ᶠ R : ℝ in Filter.atTop,
      ∀ x ∈ Set.Icc (-(Real.pi / h)) (Real.pi / h),
        ‖F ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤ C R)
    (hC : Filter.Tendsto C Filter.atTop (𝓝 0)) (y₀ : ℝ) :
    ∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h), F ((x : ℂ) + (y₀ : ℂ) * Complex.I) = 0 :=
  intervalIntegral_eq_zero_of_periodic_tendsto_atTop hh hper
    hhol.continuous.continuousOn hhol.differentiableOn hbound hC

/-- Entire specialization of `intervalIntegral_eq_zero_of_periodic_tendsto_atBot`. -/
theorem intervalIntegral_eq_zero_of_periodic_differentiable_tendsto_atBot {F : ℂ → ℂ}
    {h : ℝ} {C : ℝ → ℝ} (hh : 0 < h)
    (hper : Function.Periodic F (2 * (Real.pi : ℂ) / (h : ℂ)))
    (hhol : Differentiable ℂ F)
    (hbound : ∀ᶠ R : ℝ in Filter.atBot,
      ∀ x ∈ Set.Icc (-(Real.pi / h)) (Real.pi / h),
        ‖F ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤ C R)
    (hC : Filter.Tendsto C Filter.atBot (𝓝 0)) (y₀ : ℝ) :
    ∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h), F ((x : ℂ) + (y₀ : ℂ) * Complex.I) = 0 :=
  intervalIntegral_eq_zero_of_periodic_tendsto_atBot hh hper
    hhol.continuous.continuousOn hhol.differentiableOn hbound hC

/-- Simple-pole residue of `k ↦ G k / (exp (2 * I * k * L) - 1)` at any root `k₀` of
`exp (2 * I * k₀ * L) = 1`. -/
theorem residue_div_exp_two_I_mul_sub_one {G : ℂ → ℂ} {L : ℝ} (hL : 0 < L)
    {k₀ : ℂ} (hG : AnalyticAt ℂ G k₀) (hk₀ : Complex.exp (2 * Complex.I * k₀ * (L : ℂ)) = 1) :
    TauCeti.Contour.residue
      (fun k ↦ G k / (Complex.exp (2 * Complex.I * k * (L : ℂ)) - 1)) k₀ =
      G k₀ / (2 * Complex.I * (L : ℂ)) := by
  let H : ℂ → ℂ := fun k ↦ Complex.exp (2 * Complex.I * k * (L : ℂ)) - 1
  have hH_an : AnalyticAt ℂ H k₀ :=
    (((differentiable_id.const_mul (2 * Complex.I)).mul_const (L : ℂ)).cexp.sub_const 1).analyticAt
      k₀
  have hH0 : H k₀ = 0 := by simp [H, hk₀]
  have hd : HasDerivAt H (2 * Complex.I * (L : ℂ)) k₀ := by
    have hlin : HasDerivAt (fun k : ℂ ↦ 2 * Complex.I * k * (L : ℂ))
        (2 * Complex.I * (L : ℂ)) k₀ := by
      have h1 := ((hasDerivAt_const k₀ (2 * Complex.I)).fun_mul (hasDerivAt_id' k₀)).fun_mul
        (hasDerivAt_const k₀ (L : ℂ))
      simpa only [zero_mul, mul_zero, mul_one, zero_add, add_zero] using h1
    have hexp := ((Complex.hasDerivAt_exp _).comp k₀ hlin).sub_const 1
    change HasDerivAt H (Complex.exp (2 * Complex.I * k₀ * (L : ℂ)) * (2 * Complex.I * (L : ℂ))) k₀
      at hexp
    rwa [hk₀, one_mul] at hexp
  have hd_ne : deriv H k₀ ≠ 0 := by
    rw [hd.deriv]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hL.ne')
  simpa only [H, hd.deriv] using
    TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hG hH_an hH0 hd_ne

/-- Simple-pole residue of `k ↦ G k / (exp (2 * I * k * L) - 1)` at `k_ℓ = π * ℓ / L`. -/
theorem residue_div_exp_two_I_mul_sub_one_at_mode {G : ℂ → ℂ} {L : ℝ} (hL : 0 < L) (ℓ : ℤ)
    (hG : AnalyticAt ℂ G ((Real.pi : ℂ) * (ℓ : ℂ) / (L : ℂ))) :
    TauCeti.Contour.residue
      (fun k ↦ G k / (Complex.exp (2 * Complex.I * k * (L : ℂ)) - 1))
      ((Real.pi : ℂ) * (ℓ : ℂ) / (L : ℂ)) =
      G ((Real.pi : ℂ) * (ℓ : ℂ) / (L : ℂ)) / (2 * Complex.I * (L : ℂ)) := by
  refine residue_div_exp_two_I_mul_sub_one hL hG ?_
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hexp : 2 * Complex.I * ((Real.pi : ℂ) * (ℓ : ℂ) / (L : ℂ)) * (L : ℂ) =
      (ℓ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by field_simp [hL']
  rw [hexp]; exact Complex.exp_int_mul_two_pi_mul_I ℓ

private noncomputable def modePoint (h : ℝ) (M : ℕ) (ℓ : ℤ) : ℂ :=
  ((Real.pi * (ℓ : ℝ) / ((M : ℝ) * h) : ℝ) : ℂ)

private theorem modePoint_eq_cast (h : ℝ) (M : ℕ) (ℓ : ℤ) :
    modePoint h M ℓ = (Real.pi : ℂ) * (ℓ : ℂ) / ((M : ℂ) * (h : ℂ)) := by
  simp only [modePoint]; push_cast; rfl

private lemma tendsto_add_real_mul_I {F : ℂ → ℂ} {k₀ : ℂ} (hc : ContinuousAt F k₀) :
    Filter.Tendsto (fun t : ℝ ↦ F (k₀ + (t : ℂ) * Complex.I)) (𝓝[≠] (0 : ℝ)) (𝓝 (F k₀)) := by
  have hline : Continuous fun t : ℝ ↦ k₀ + (t : ℂ) * Complex.I := by fun_prop
  exact hc.tendsto.comp (by simpa using (hline.tendsto 0).mono_left nhdsWithin_le_nhds)

private lemma update_two_eq_of_im_ne_zero {F₀ : ℂ → ℂ} {a b : ℂ} {va vb : ℂ}
    (ha : a.im = 0) (hb : b.im = 0) {z : ℂ} (hz : z.im ≠ 0) :
    Function.update (Function.update F₀ a va) b vb z = F₀ z := by
  rw [Function.update_of_ne (fun h ↦ hz (by rw [h, hb])),
    Function.update_of_ne (fun h ↦ hz (by rw [h, ha]))]

private lemma eventuallyEq_update_two {F₀ : ℂ → ℂ} {a b va vb k : ℂ}
    (ha : k ≠ a) (hb : k ≠ b) :
    Function.update (Function.update F₀ a va) b vb =ᶠ[𝓝 k] F₀ := by
  filter_upwards [Filter.inter_mem (IsOpen.mem_nhds isOpen_ne hb)
    (IsOpen.mem_nhds isOpen_ne ha)] with ζ hζ
  rw [Function.update_of_ne hζ.1, Function.update_of_ne hζ.2]

private lemma differentiableAt_removable_quotient {G H F : ℂ → ℂ} {Ω : Set ℂ} {k₀ : ℂ}
    (hΩ : IsOpen Ω) (hk₀ : k₀ ∈ Ω) (hG : DifferentiableOn ℂ G Ω) (hH : Differentiable ℂ H)
    (hG0 : G k₀ = 0) (hH0 : H k₀ = 0) (hdH : deriv H k₀ ≠ 0)
    (hFk₀ : F k₀ = deriv G k₀ / deriv H k₀)
    (hFne : ∀ᶠ ζ in 𝓝 k₀, ζ ≠ k₀ → F ζ = G ζ / H ζ) :
    DifferentiableAt ℂ F k₀ := by
  have hslope_G := ((differentiableOn_dslope (hΩ.mem_nhds hk₀)).mpr hG).differentiableAt
    (hΩ.mem_nhds hk₀)
  have hslope_H : DifferentiableAt ℂ (dslope H k₀) k₀ :=
    ((differentiableOn_dslope (c := k₀) Filter.univ_mem).mpr hH.differentiableOn).differentiableAt
      Filter.univ_mem
  have hdH' : dslope H k₀ k₀ ≠ 0 := by rwa [dslope_same]
  have hev : F =ᶠ[𝓝 k₀] fun ζ ↦ dslope G k₀ ζ / dslope H k₀ ζ := by
    filter_upwards [hFne] with ζ hζ
    rcases eq_or_ne ζ k₀ with rfl | hne
    · rw [hFk₀, dslope_same, dslope_same]
    · have hGζ : (ζ - k₀) * dslope G k₀ ζ = G ζ := by
        simpa only [smul_eq_mul, hG0, sub_zero] using sub_smul_dslope G k₀ ζ
      have hHζ : (ζ - k₀) * dslope H k₀ ζ = H ζ := by
        simpa only [smul_eq_mul, hH0, sub_zero] using sub_smul_dslope H k₀ ζ
      rw [hζ hne, ← hGζ, ← hHζ, mul_div_mul_left _ _ (sub_ne_zero.mpr hne)]
  exact (hslope_G.div hslope_H hdH').congr_of_eventuallyEq hev

private lemma exp_two_I_mul_ne_zero_in_strip {h : ℝ} {M : ℕ} (hh : 0 < h) (hM : 0 < M)
    {k : ℂ} (hk_pos : k ≠ (Real.pi : ℂ) / (h : ℂ)) (hk_neg : k ≠ -(Real.pi : ℂ) / (h : ℂ))
    (hkre_low : -(Real.pi / h) - Real.pi / (2 * (M : ℝ) * h) < k.re)
    (hkre_high : k.re < Real.pi / h + Real.pi / (2 * (M : ℝ) * h))
    (hkS : k ∉ (Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)).image (modePoint h M)) :
    Complex.exp (2 * Complex.I * k * (M : ℂ) * (h : ℂ)) - 1 ≠ 0 := by
  intro hH0
  obtain ⟨ℓ, hℓ⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp hH0)
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hLc : (2 * Complex.I * (M : ℂ) * (h : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hM') hh'
  have hk_eq : k = modePoint h M ℓ := by
    rw [modePoint_eq_cast]
    have hdiv : k = (ℓ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) /
        (2 * Complex.I * (M : ℂ) * (h : ℂ)) := eq_div_of_mul_eq hLc (by linear_combination hℓ)
    rw [hdiv]; field_simp [hLc]
  have hre : (modePoint h M ℓ).re = Real.pi * (ℓ : ℝ) / ((M : ℝ) * h) := by
    simp only [modePoint, Complex.ofReal_re]
  rw [hk_eq, hre] at hkre_low hkre_high
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hscale : 0 < (M : ℝ) * h / Real.pi := by positivity
  have hlow : -((M : ℝ)) - 1 / 2 < (ℓ : ℝ) := by
    have := mul_lt_mul_of_pos_right hkre_low hscale
    have hL : (-(Real.pi / h) - Real.pi / (2 * (M : ℝ) * h)) * ((M : ℝ) * h / Real.pi) =
        -(M : ℝ) - 1 / 2 := by field_simp [hMpos.ne', hh.ne', Real.pi_ne_zero]
    have hR : Real.pi * (ℓ : ℝ) / ((M : ℝ) * h) * ((M : ℝ) * h / Real.pi) = (ℓ : ℝ) := by
      field_simp [hMpos.ne', hh.ne', Real.pi_ne_zero]
    linarith
  have hhigh : (ℓ : ℝ) < (M : ℝ) + 1 / 2 := by
    have := mul_lt_mul_of_pos_right hkre_high hscale
    have hL : Real.pi * (ℓ : ℝ) / ((M : ℝ) * h) * ((M : ℝ) * h / Real.pi) = (ℓ : ℝ) := by
      field_simp [hMpos.ne', hh.ne', Real.pi_ne_zero]
    have hR : (Real.pi / h + Real.pi / (2 * (M : ℝ) * h)) * ((M : ℝ) * h / Real.pi) =
        (M : ℝ) + 1 / 2 := by field_simp [hMpos.ne', hh.ne', Real.pi_ne_zero]
    linarith
  have hℓ_low : ((-(M : ℤ) - 1 : ℤ) : ℝ) < (ℓ : ℝ) := by push_cast; linarith
  have hℓ_high : (ℓ : ℝ) < (((M : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
  have hℓ_bd : -(M : ℤ) ≤ ℓ ∧ ℓ ≤ (M : ℤ) :=
    ⟨by have := Int.cast_lt.mp hℓ_low; omega, by have := Int.cast_lt.mp hℓ_high; omega⟩
  rcases eq_or_ne ℓ (M : ℤ) with rfl | hℓM
  · apply hk_pos; rw [hk_eq, modePoint_eq_cast]; push_cast; field_simp [hM', hh']
  · rcases eq_or_ne ℓ (-(M : ℤ)) with rfl | hℓnM
    · apply hk_neg; rw [hk_eq, modePoint_eq_cast]; push_cast; field_simp [hM', hh']
    · exact hkS (hk_eq ▸ Finset.mem_image.mpr ⟨ℓ, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)

/-- Rectangle simple-pole residue theorem for a `2π / h`-periodic quotient
`G k / (exp (2 * I * k * M * h) - 1)` holomorphic on an open neighborhood of the closed
rectangle `[-π / h, π / h] × [-δ, δ]`, with removable singularities at `±π / h`. -/
theorem rect_simple_pole_residue_eq_of_differentiableOn {G : ℂ → ℂ} {Ω : Set ℂ} {h δ : ℝ}
    {M : ℕ} (hh : 0 < h) (hδ : 0 < δ) (hM : 0 < M) (hΩ : IsOpen Ω)
    (hrect : Complex.Rectangle ((-(Real.pi / h) : ℝ) + (-δ : ℝ) * Complex.I)
      ((Real.pi / h : ℝ) + (δ : ℝ) * Complex.I) ⊆ Ω)
    (hG : DifferentiableOn ℂ G Ω)
    (hG_neg : G (-(Real.pi : ℂ) / (h : ℂ)) = 0)
    (hG_pos : G ((Real.pi : ℂ) / (h : ℂ)) = 0)
    (hper : Function.Periodic
      (fun k ↦ G k / (Complex.exp (2 * Complex.I * k * (M : ℂ) * (h : ℂ)) - 1))
      (2 * (Real.pi : ℂ) / (h : ℂ))) :
    (∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h),
      G ((x : ℂ) - (δ : ℂ) * Complex.I) /
        (Complex.exp (2 * Complex.I * ((x : ℂ) - (δ : ℂ) * Complex.I) *
          (M : ℂ) * (h : ℂ)) - 1)) -
    (∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h),
      G ((x : ℂ) + (δ : ℂ) * Complex.I) /
        (Complex.exp (2 * Complex.I * ((x : ℂ) + (δ : ℂ) * Complex.I) *
          (M : ℂ) * (h : ℂ)) - 1)) =
    2 * (Real.pi : ℂ) * Complex.I *
      ∑ ℓ ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
        TauCeti.Contour.residue
          (fun k ↦ G k / (Complex.exp (2 * Complex.I * k * (M : ℂ) * (h : ℂ)) - 1))
          ((Real.pi : ℂ) * (ℓ : ℂ) / ((M : ℂ) * (h : ℂ))) := by
  classical
  let z : ℂ := (-(Real.pi / h) : ℝ) + (-δ : ℝ) * Complex.I
  let w : ℂ := (Real.pi / h : ℝ) + (δ : ℝ) * Complex.I
  let H : ℂ → ℂ := fun k ↦ Complex.exp (2 * Complex.I * k * (M : ℂ) * (h : ℂ)) - 1
  let F₀ : ℂ → ℂ := fun k ↦ G k / H k
  let k_neg : ℂ := -(Real.pi : ℂ) / (h : ℂ)
  let k_pos : ℂ := (Real.pi : ℂ) / (h : ℂ)
  let Lc : ℂ := 2 * Complex.I * (M : ℂ) * (h : ℂ)
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hLc : Lc ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hM') hh'
  have hH_ent : Differentiable ℂ H :=
    (((differentiable_id.const_mul (2 * Complex.I)).mul_const (M : ℂ)).mul_const
      (h : ℂ)).cexp.sub_const 1
  have hH_deriv : ∀ k : ℂ,
      HasDerivAt H (Complex.exp (2 * Complex.I * k * (M : ℂ) * (h : ℂ)) * Lc) k := fun k ↦ by
    have hlin : HasDerivAt (fun ζ : ℂ ↦ 2 * Complex.I * ζ * (M : ℂ) * (h : ℂ)) Lc k := by
      have h1 := (((hasDerivAt_const k (2 * Complex.I)).fun_mul (hasDerivAt_id' k)).fun_mul
        (hasDerivAt_const k (M : ℂ))).fun_mul (hasDerivAt_const k (h : ℂ))
      simpa only [zero_mul, mul_zero, mul_one, zero_add, add_zero] using h1
    exact ((Complex.hasDerivAt_exp _).comp k hlin).sub_const 1
  have hH_neg : H k_neg = 0 := by
    have hexp : 2 * Complex.I * k_neg * (M : ℂ) * (h : ℂ) =
        ((-M : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp only [k_neg]; push_cast; field_simp [hh']
    simp only [H, hexp, Complex.exp_int_mul_two_pi_mul_I, sub_self]
  have hH_pos : H k_pos = 0 := by
    have hexp : 2 * Complex.I * k_pos * (M : ℂ) * (h : ℂ) =
        ((M : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp only [k_pos]; push_cast; field_simp [hh']
    simp only [H, hexp, Complex.exp_int_mul_two_pi_mul_I, sub_self]
  have hk_neg_im : k_neg.im = 0 := by simp [k_neg, neg_div]
  have hk_pos_im : k_pos.im = 0 := by simp [k_pos]
  have hk_neg_re : k_neg.re = -(Real.pi / h) := by simp [k_neg, neg_div]
  have hk_pos_re : k_pos.re = Real.pi / h := by simp [k_pos]
  have hk_ne : k_neg ≠ k_pos := fun heq ↦ by
    have := congrArg Complex.re heq
    rw [hk_neg_re, hk_pos_re] at this; linarith [div_pos Real.pi_pos hh]
  let F_ext : ℂ → ℂ :=
    Function.update (Function.update F₀ k_neg (deriv G k_neg / Lc)) k_pos (deriv G k_pos / Lc)
  let pad : ℝ := Real.pi / (2 * (M : ℝ) * h)
  let strip : Set ℂ := {k : ℂ | -(Real.pi / h) - pad < k.re ∧ k.re < Real.pi / h + pad}
  let U : Set ℂ := Ω ∩ strip
  have hU_open : IsOpen U := hΩ.inter ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const))
  have hzre : z.re = -(Real.pi / h) := by simp [z]
  have hwre : w.re = Real.pi / h := by simp [w]
  have hzim : z.im = -δ := by simp [z]
  have hwim : w.im = δ := by simp [w]
  have hpi_le : -(Real.pi / h) ≤ Real.pi / h := by linarith [div_pos Real.pi_pos hh]
  have hrect_U : Complex.Rectangle z w ⊆ U := Set.subset_inter hrect fun k hk ↦ by
    have hk' := (Complex.mem_reProdIm.mp hk).1
    rw [hzre, hwre, uIcc_of_le hpi_le] at hk'
    have hpad : 0 < pad := div_pos Real.pi_pos (by positivity)
    exact ⟨by linarith [hk'.1], by linarith [hk'.2]⟩
  let S_idx : Finset ℤ := Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)
  let S : Finset ℂ := S_idx.image (modePoint h M)
  have hS_rect : ∀ s ∈ S, s ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im := by
    intro s hs; rcases Finset.mem_image.mp hs with ⟨ℓ, hℓ, rfl⟩
    simp only [S_idx, Finset.mem_Icc] at hℓ
    have hre : (modePoint h M ℓ).re = Real.pi * (ℓ : ℝ) / ((M : ℝ) * h) := by
      simp only [modePoint, Complex.ofReal_re]
    have him : (modePoint h M ℓ).im = 0 := by simp only [modePoint, Complex.ofReal_im]
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hℓ1 : -((M : ℝ)) < (ℓ : ℝ) := by exact_mod_cast (by omega : -(M : ℤ) < ℓ)
    have hℓ2 : (ℓ : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : ℓ < (M : ℤ))
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [hzre, hre]
      calc -(Real.pi / h) = Real.pi * (-(M : ℝ)) / ((M : ℝ) * h) := by
            field_simp [hMpos.ne', hh.ne']
        _ < Real.pi * (ℓ : ℝ) / ((M : ℝ) * h) := by gcongr
    · rw [hwre, hre]
      calc Real.pi * (ℓ : ℝ) / ((M : ℝ) * h) < Real.pi * (M : ℝ) / ((M : ℝ) * h) := by gcongr
        _ = Real.pi / h := by field_simp [hMpos.ne', hh.ne']
    · rw [hzim, him]; linarith
    · rw [hwim, him]; exact hδ
  have hd_diff_U : ∀ k ∈ U \ (S : Set ℂ), DifferentiableAt ℂ F_ext k := by
    intro k hk; have hkU : k ∈ U := hk.1; have hkS : k ∉ S := hk.2
    rcases eq_or_ne k k_pos with rfl | hk_pos
    · have hdHp : deriv H k_pos = Lc := by
        rw [(hH_deriv k_pos).deriv, sub_eq_zero.mp hH_pos, one_mul]
      refine differentiableAt_removable_quotient hΩ hkU.1 hG hH_ent hG_pos hH_pos
        (hdHp ▸ hLc) (by simp only [F_ext, Function.update_self, hdHp]) ?_
      filter_upwards [IsOpen.mem_nhds isOpen_ne hk_ne.symm] with ζ hζ hζp
      dsimp only [F_ext]; rw [Function.update_of_ne hζp, Function.update_of_ne hζ]
    · rcases eq_or_ne k k_neg with rfl | hk_neg
      · have hdHn : deriv H k_neg = Lc := by
          rw [(hH_deriv k_neg).deriv, sub_eq_zero.mp hH_neg, one_mul]
        refine differentiableAt_removable_quotient hΩ hkU.1 hG hH_ent hG_neg hH_neg
          (hdHn ▸ hLc) (by simp only [F_ext, Function.update_of_ne hk_ne, Function.update_self,
            hdHn]) ?_
        filter_upwards [IsOpen.mem_nhds isOpen_ne hk_ne] with ζ hζ hζn
        dsimp only [F_ext]; rw [Function.update_of_ne hζ, Function.update_of_ne hζn]
      · have hH_ne : H k ≠ 0 := exp_two_I_mul_ne_zero_in_strip hh hM hk_pos hk_neg
          hkU.2.1 hkU.2.2 hkS
        exact ((hG.differentiableAt (hΩ.mem_nhds hkU.1)).div (hH_ent k) hH_ne).congr_of_eventuallyEq
          (eventuallyEq_update_two hk_neg hk_pos)
  have hF_diff : DifferentiableOn ℂ F_ext (U \ (S : Set ℂ)) := fun k hk ↦
    (hd_diff_U k hk).differentiableWithinAt
  have hF_mero : ∀ s ∈ S, s ∈ U → MeromorphicAt F_ext s := by
    intro s hs hsU
    have hs_pos : s ≠ k_pos := fun heq ↦ by
      have him := (hS_rect s hs).1.2; rw [heq, hk_pos_re, hwre] at him; exact lt_irrefl _ him
    have hs_neg : s ≠ k_neg := fun heq ↦ by
      have him := (hS_rect s hs).1.1; rw [heq, hk_neg_re, hzre] at him; exact lt_irrefl _ him
    have hev : F_ext =ᶠ[𝓝[≠] s] F₀ := (eventuallyEq_update_two hs_neg hs_pos).filter_mono
      nhdsWithin_le_nhds
    exact ((hG.analyticAt (hΩ.mem_nhds hsU.1)).meromorphicAt.fun_div
      (hH_ent.analyticAt s).meromorphicAt).congr hev.symm
  have hoff : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary z w t ∉ (S : Set ℂ) := fun t _ htS ↦ by
    have hint : Complex.rectBoundary z w t ∈ interior (Complex.Rectangle z w) := by
      rw [Complex.interior_rectangle (by linarith [hzre, hwre]) (by linarith [hzim, hwim])]
      exact hS_rect _ (Finset.mem_coe.mp htS)
    exact disjoint_left.1 disjoint_interior_frontier hint (Complex.rectBoundary_mem_frontier t)
  have hres_thm := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hF_diff
    hF_mero (Complex.isPiecewiseC1On_rectBoundary z w)
    (fun t _ ↦ hrect_U (Complex.rectBoundary_mem_rectangle t)) (by simp) hoff
    (TauCeti.Contour.isNullHomologous_rectBoundary hrect_U)
  have hF_cont_fr : ContinuousOn F_ext (frontier (Complex.Rectangle z w)) := fun k hk ↦ by
    have hkU : k ∈ U := hrect_U ((Complex.isClosed_rectangle z w).frontier_subset hk)
    have hkS : k ∉ S := fun hkS ↦ by
      have hint : k ∈ interior (Complex.Rectangle z w) := by
        rw [Complex.interior_rectangle (by linarith [hzre, hwre]) (by linarith [hzim, hwim])]
        exact hS_rect k hkS
      exact disjoint_left.1 disjoint_interior_frontier hint hk
    exact (hd_diff_U k ⟨hkU, hkS⟩).continuousAt.continuousWithinAt
  rw [Complex.integral_rectBoundary hF_cont_fr] at hres_thm
  have hper_ext_ne : ∀ {y : ℝ}, y ≠ 0 →
      F_ext (k_pos + (y : ℂ) * Complex.I) = F_ext (k_neg + (y : ℂ) * Complex.I) := by
    intro y hy; dsimp only [F_ext]
    rw [update_two_eq_of_im_ne_zero hk_neg_im hk_pos_im (by simp [hk_pos_im, hy]),
      update_two_eq_of_im_ne_zero hk_neg_im hk_pos_im (by simp [hk_neg_im, hy])]
    have hadd : k_pos + (y : ℂ) * Complex.I =
        (k_neg + (y : ℂ) * Complex.I) + 2 * (Real.pi : ℂ) / (h : ℂ) := by
      dsimp only [k_pos, k_neg]; ring
    rw [hadd]; exact hper _
  have hper_ext : ∀ y : ℝ, F_ext (k_pos + (y : ℂ) * Complex.I) =
      F_ext (k_neg + (y : ℂ) * Complex.I) := by
    intro y; rcases eq_or_ne y 0 with rfl | hy
    · have hk_pos_rect : k_pos ∈ Complex.Rectangle z w := ⟨by
        change k_pos.re ∈ [[z.re, w.re]]; rw [hzre, hwre, uIcc_of_le hpi_le, hk_pos_re]
        exact right_mem_Icc.mpr hpi_le, by
        change k_pos.im ∈ [[z.im, w.im]]; rw [hzim, hwim, uIcc_of_le (by linarith), hk_pos_im]
        exact ⟨by linarith, hδ.le⟩⟩
      have hk_neg_rect : k_neg ∈ Complex.Rectangle z w := ⟨by
        change k_neg.re ∈ [[z.re, w.re]]; rw [hzre, hwre, uIcc_of_le hpi_le, hk_neg_re]
        exact left_mem_Icc.mpr hpi_le, by
        change k_neg.im ∈ [[z.im, w.im]]; rw [hzim, hwim, uIcc_of_le (by linarith), hk_neg_im]
        exact ⟨by linarith, hδ.le⟩⟩
      have hc_pos : ContinuousAt F_ext k_pos := (hd_diff_U k_pos ⟨hrect_U hk_pos_rect, fun hs ↦ by
        have := (hS_rect k_pos hs).1.2; rw [hk_pos_re, hwre] at this; exact lt_irrefl _ this⟩
        ).continuousAt
      have hc_neg : ContinuousAt F_ext k_neg := (hd_diff_U k_neg ⟨hrect_U hk_neg_rect, fun hs ↦ by
        have := (hS_rect k_neg hs).1.1; rw [hk_neg_re, hzre] at this; exact lt_irrefl _ this⟩
        ).continuousAt
      have heq_nhds : (fun t : ℝ ↦ F_ext (k_pos + (t : ℂ) * Complex.I)) =ᶠ[𝓝[≠] (0 : ℝ)]
          fun t : ℝ ↦ F_ext (k_neg + (t : ℂ) * Complex.I) := by
        filter_upwards [self_mem_nhdsWithin] with t ht; exact hper_ext_ne ht
      simpa using tendsto_nhds_unique (tendsto_add_real_mul_I hc_pos)
        ((tendsto_add_real_mul_I hc_neg).congr' heq_nhds.symm)
    · exact hper_ext_ne hy
  simp only [hzre, hwre, hzim, hwim, smul_eq_mul] at hres_thm
  have hvert_eq : (∫ y : ℝ in (-δ)..δ, F_ext ((Real.pi / h : ℝ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ in (-δ)..δ, F_ext ((-(Real.pi / h) : ℝ) + (y : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hp1 : ((Real.pi / h : ℝ) : ℂ) = k_pos := by dsimp only [k_pos]; push_cast; rfl
    have hp2 : ((-(Real.pi / h) : ℝ) : ℂ) = k_neg := by dsimp only [k_neg]; push_cast; ring
    rw [hp1, hp2, hper_ext y]
  rw [hvert_eq] at hres_thm
  have hbot : (∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h), F_ext ((x : ℂ) + (-δ : ℝ) * Complex.I)) =
      ∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h), F₀ ((x : ℂ) - (δ : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      dsimp only [F_ext]; rw [update_two_eq_of_im_ne_zero hk_neg_im hk_pos_im (by simp [hδ.ne'])]
      simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
  have htop : (∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h), F_ext ((x : ℂ) + (δ : ℝ) * Complex.I)) =
      ∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h), F₀ ((x : ℂ) + (δ : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      dsimp only [F_ext]; rw [update_two_eq_of_im_ne_zero hk_neg_im hk_pos_im (by simp [hδ.ne'])]
  have hsum_res : ∑ s ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 s *
      TauCeti.Contour.residue F_ext s =
      ∑ ℓ ∈ S_idx, TauCeti.Contour.residue F₀ (modePoint h M ℓ) := by
    have hinj : Function.Injective (modePoint h M) := fun ℓ₁ ℓ₂ heq ↦ by
      have hre := congrArg Complex.re heq; simp only [modePoint, Complex.ofReal_re] at hre
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hmul := congrArg (fun r ↦ r * ((M : ℝ) * h) / Real.pi) hre
      exact_mod_cast (by simpa [Real.pi_ne_zero, hMpos.ne', hh.ne'] using hmul :
        (ℓ₁ : ℝ) = (ℓ₂ : ℝ))
    rw [Finset.sum_image (fun ℓ₁ _ ℓ₂ _ heq ↦ hinj heq)]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hsS : modePoint h M ℓ ∈ S := Finset.mem_image_of_mem _ hℓ
    rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (hS_rect _ hsS), one_mul]
    refine TauCeti.Contour.residue_congr_nhdsNE ?_
    have hp1 : modePoint h M ℓ ≠ k_pos := fun heq ↦ by
      have := (hS_rect _ hsS).1.2; rw [heq, hk_pos_re, hwre] at this; exact lt_irrefl _ this
    have hp2 : modePoint h M ℓ ≠ k_neg := fun heq ↦ by
      have := (hS_rect _ hsS).1.1; rw [heq, hk_neg_re, hzre] at this; exact lt_irrefl _ this
    exact (eventuallyEq_update_two hp2 hp1).filter_mono nhdsWithin_le_nhds
  have hres_eq : (∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h), F₀ ((x : ℂ) - (δ : ℂ) * Complex.I)) -
      (∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h), F₀ ((x : ℂ) + (δ : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I *
        ∑ ℓ ∈ S_idx, TauCeti.Contour.residue F₀ (modePoint h M ℓ) := by
    rw [← hbot, ← htop]; linear_combination hres_thm + 2 * (Real.pi : ℂ) * Complex.I * hsum_res
  simpa only [F₀, H, S_idx, modePoint_eq_cast] using hres_eq

/-- Entire version of `rect_simple_pole_residue_eq_of_differentiableOn`. -/
theorem rect_simple_pole_residue_eq {G : ℂ → ℂ} {h δ : ℝ} {M : ℕ}
    (hh : 0 < h) (hδ : 0 < δ) (hM : 0 < M)
    (hG : Differentiable ℂ G)
    (hG_neg : G (-(Real.pi : ℂ) / (h : ℂ)) = 0)
    (hG_pos : G ((Real.pi : ℂ) / (h : ℂ)) = 0)
    (hper : Function.Periodic
      (fun k ↦ G k / (Complex.exp (2 * Complex.I * k * (M : ℂ) * (h : ℂ)) - 1))
      (2 * (Real.pi : ℂ) / (h : ℂ))) :
    (∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h),
      G ((x : ℂ) - (δ : ℂ) * Complex.I) /
        (Complex.exp (2 * Complex.I * ((x : ℂ) - (δ : ℂ) * Complex.I) *
          (M : ℂ) * (h : ℂ)) - 1)) -
    (∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h),
      G ((x : ℂ) + (δ : ℂ) * Complex.I) /
        (Complex.exp (2 * Complex.I * ((x : ℂ) + (δ : ℂ) * Complex.I) *
          (M : ℂ) * (h : ℂ)) - 1)) =
    2 * (Real.pi : ℂ) * Complex.I *
      ∑ ℓ ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
        TauCeti.Contour.residue
          (fun k ↦ G k / (Complex.exp (2 * Complex.I * k * (M : ℂ) * (h : ℂ)) - 1))
          ((Real.pi : ℂ) * (ℓ : ℂ) / ((M : ℂ) * (h : ℂ))) :=
  rect_simple_pole_residue_eq_of_differentiableOn hh hδ hM isOpen_univ (subset_univ _)
    hG.differentiableOn hG_neg hG_pos hper

/-- Closed-form series evaluation of the periodic rectangle simple-pole integral. -/
theorem rect_div_exp_two_I_mul_sub_one_eq {G : ℂ → ℂ} {h δ : ℝ} {M : ℕ}
    (hh : 0 < h) (hδ : 0 < δ) (hM : 0 < M)
    (hG : Differentiable ℂ G)
    (hG_neg : G (-(Real.pi : ℂ) / (h : ℂ)) = 0)
    (hG_pos : G ((Real.pi : ℂ) / (h : ℂ)) = 0)
    (hper : Function.Periodic
      (fun k ↦ G k / (Complex.exp (2 * Complex.I * k * (M : ℂ) * (h : ℂ)) - 1))
      (2 * (Real.pi : ℂ) / (h : ℂ))) :
    (∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h),
      G ((x : ℂ) - (δ : ℂ) * Complex.I) /
        (Complex.exp (2 * Complex.I * ((x : ℂ) - (δ : ℂ) * Complex.I) *
          (M : ℂ) * (h : ℂ)) - 1)) -
    (∫ x : ℝ in (-(Real.pi / h))..(Real.pi / h),
      G ((x : ℂ) + (δ : ℂ) * Complex.I) /
        (Complex.exp (2 * Complex.I * ((x : ℂ) + (δ : ℂ) * Complex.I) *
          (M : ℂ) * (h : ℂ)) - 1)) =
    (Real.pi : ℂ) / ((M : ℂ) * (h : ℂ)) *
      ∑ ℓ ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
        G ((Real.pi : ℂ) * (ℓ : ℂ) / ((M : ℂ) * (h : ℂ))) := by
  have hres := rect_simple_pole_residue_eq hh hδ hM hG hG_neg hG_pos hper
  have hL : 0 < (M : ℝ) * h := mul_pos (Nat.cast_pos.mpr hM) hh
  have heval : ∑ ℓ ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
      TauCeti.Contour.residue
        (fun k ↦ G k / (Complex.exp (2 * Complex.I * k * (M : ℂ) * (h : ℂ)) - 1))
        ((Real.pi : ℂ) * (ℓ : ℂ) / ((M : ℂ) * (h : ℂ))) =
      ∑ ℓ ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
        G ((Real.pi : ℂ) * (ℓ : ℂ) / ((M : ℂ) * (h : ℂ))) /
          (2 * Complex.I * ((M : ℂ) * (h : ℂ))) := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hfun : (fun k ↦ G k / (Complex.exp (2 * Complex.I * k * (M : ℂ) * (h : ℂ)) - 1)) =
        fun k ↦ G k / (Complex.exp (2 * Complex.I * k * (((M : ℝ) * h : ℝ) : ℂ)) - 1) :=
      funext fun k ↦ by push_cast; ring_nf
    have hk₀ : ((Real.pi : ℂ) * (ℓ : ℂ) / ((M : ℂ) * (h : ℂ))) =
        (Real.pi : ℂ) * (ℓ : ℂ) / ((((M : ℝ) * h : ℝ) : ℂ)) := by push_cast; rfl
    rw [hfun, hk₀, residue_div_exp_two_I_mul_sub_one_at_mode hL ℓ (hG.analyticAt _)]
    push_cast; rfl
  rw [hres, heval, ← Finset.sum_div, div_eq_mul_inv]
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp [hM', hh', Complex.I_ne_zero]

end ContourTools

/-! ### 5. Finite-Interval ODE Uniqueness and Local-to-Global Relation -/

section ODEAndGlobalRelation

/-- Finite-dimensional linear homogeneous ODE uniqueness over any `[Fintype ι]`. -/
theorem eq_zero_of_hasDerivAt_linear_ode_fintype {ι : Type*} [Fintype ι]
    {e : ι → ℝ → ℂ} {A : ι → ι → ℂ} {T : ℝ} (he0 : ∀ i, e i 0 = 0)
    (hderiv : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt (e i) (∑ j, A i j * e j t) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i, e i t = 0 := by
  let f : ℝ → ι → ℂ := fun t i ↦ e i t
  let f' : ℝ → ι → ℂ := fun t i ↦ ∑ j, A i j * e j t
  let K : ℝ := ∑ i : ι, ∑ j : ι, ‖A i j‖
  have hf_cont : ContinuousOn f (Set.Icc 0 T) := continuousOn_pi.mpr fun i t ht ↦
    (hderiv i t ht).continuousAt.continuousWithinAt
  have hf_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt f (f' t) (Set.Ici t) t := fun t ht ↦
    (hasDerivAt_pi.mpr fun i ↦ hderiv i t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico 0 T, ‖f' t‖ ≤ K * ‖f t‖ := fun t _ ↦ by
    have hK : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg _))).mpr fun i ↦ ?_
    calc ‖f' t i‖ ≤ ∑ j : ι, ‖A i j * e j t‖ := norm_sum_le _ _
      _ ≤ ∑ j : ι, ‖A i j‖ * ‖f t‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (f t) j) (norm_nonneg _)
      _ = (∑ j : ι, ‖A i j‖) * ‖f t‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ K * ‖f t‖ := mul_le_mul_of_nonneg_right (Finset.single_le_sum
          (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _) (Finset.mem_univ i))
          (norm_nonneg _)
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hf_cont hf_deriv (funext he0) hbound
  intro t ht i; exact congrFun (hzero t ht) i

/-- Finite-dimensional linear homogeneous ODE uniqueness on `[0, T]` for `Fin m`. -/
theorem eq_zero_of_hasDerivAt_linear_ode {m : ℕ}
    {e : Fin m → ℝ → ℂ} {A : Fin m → Fin m → ℂ} {T : ℝ} (he0 : ∀ i, e i 0 = 0)
    (hderiv : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt (e i) (∑ j, A i j * e j t) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i, e i t = 0 :=
  eq_zero_of_hasDerivAt_linear_ode_fintype he0 hderiv

/-- Uniqueness of solutions to inhomogeneous linear ODE systems over `[Fintype ι]`. -/
theorem eq_of_hasDerivAt_linear_ode_fintype {ι : Type*} [Fintype ι]
    {u v : ι → ℝ → ℂ} {A : ι → ι → ℂ} {b : ι → ℝ → ℂ} {T : ℝ} (h0 : ∀ i, u i 0 = v i 0)
    (hu : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt (u i) ((∑ j, A i j * u j t) + b i t) t)
    (hv : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt (v i) ((∑ j, A i j * v j t) + b i t) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i, u i t = v i t := by
  have he := eq_zero_of_hasDerivAt_linear_ode_fintype (e := fun i t ↦ u i t - v i t) (A := A)
    (T := T) (fun i ↦ sub_eq_zero.mpr (h0 i)) (fun i t ht ↦ by
      convert (hu i t ht).sub (hv i t ht) using 1
      have hsub : (∑ j, A i j * u j t + b i t) - (∑ j, A i j * v j t + b i t) =
          ∑ j, (A i j * u j t - A i j * v j t) := by rw [Finset.sum_sub_distrib]; ring
      rw [hsub]; exact Finset.sum_congr rfl fun j _ ↦ by ring)
  intro t ht i; exact sub_eq_zero.mp (he t ht i)

/-- Uniqueness of solutions to inhomogeneous linear ODE systems on `[0, T]` for `Fin m`. -/
theorem eq_of_hasDerivAt_linear_ode {m : ℕ}
    {u v : Fin m → ℝ → ℂ} {A : Fin m → Fin m → ℂ} {b : Fin m → ℝ → ℂ} {T : ℝ}
    (h0 : ∀ i, u i 0 = v i 0)
    (hu : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt (u i) ((∑ j, A i j * u j t) + b i t) t)
    (hv : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt (v i) ((∑ j, A i j * v j t) + b i t) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i, u i t = v i t :=
  eq_of_hasDerivAt_linear_ode_fintype h0 hu hv

/-- Integrating-factor derivative rule linking a nodal ODE and dispersion relation `W` to a
spatial shift `shiftOp B n`. -/
theorem hasDerivAt_exp_mul_shift {h : ℝ} {k W : ℂ} {n : ℤ}
    {q : ℤ → ℝ → ℂ} {q' : ℂ} {B : ℤ → ℂ} {τ : ℝ} (hq : HasDerivAt (q n) q' τ)
    (hrel : Complex.exp (-Complex.I * k * (n : ℂ) * (h : ℂ)) * (q' + W * q n τ) =
      shiftOp B n) :
    HasDerivAt
      (fun t : ℝ ↦ Complex.exp (-Complex.I * k * (n : ℂ) * (h : ℂ)) *
        Complex.exp (W * (t : ℂ)) * q n t)
      (Complex.exp (W * (τ : ℂ)) * shiftOp B n) τ := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (W * (t : ℂ)))
      (Complex.exp (W * (τ : ℂ)) * W) τ :=
    (Complex.hasDerivAt_exp _).comp τ (hasDerivAt_ofReal_mul W τ)
  have hprod := (hexp.const_mul (Complex.exp (-Complex.I * k * (n : ℂ) * (h : ℂ)))).fun_mul hq
  convert hprod using 1; rw [← hrel]; ring

/-- Local-to-global relation bridge: summing local divergence identities over `n ∈ Icc a b` and
integrating over `[0, T]` via the fundamental theorem of calculus. -/
theorem globalRelation_of_localRelation {h T : ℝ} {k W : ℂ} {a b : ℤ}
    {q : ℤ → ℝ → ℂ} {B : ℝ → ℤ → ℂ} (hab : a ≤ b + 1)
    (hderiv : ∀ n ∈ Finset.Icc a b, ∀ τ ∈ Set.uIcc 0 T,
      HasDerivAt
        (fun t : ℝ ↦ Complex.exp (-Complex.I * k * (n : ℂ) * (h : ℂ)) *
          Complex.exp (W * (t : ℂ)) * q n t)
        (Complex.exp (W * (τ : ℂ)) * shiftOp (B τ) n) τ)
    (hB : ∀ n ∈ Finset.Icc a (b + 1), IntervalIntegrable (fun τ ↦ B τ n) volume 0 T) :
    Complex.exp (W * (T : ℂ)) * sdFourier h a b (fun n ↦ q n T) k -
        sdFourier h a b (fun n ↦ q n 0) k =
      (h : ℂ) * (timeTransform (fun τ ↦ B τ (b + 1)) W 0 T -
        timeTransform (fun τ ↦ B τ a) W 0 T) := by
  have hcW : Continuous fun τ : ℝ ↦ Complex.exp (W * (τ : ℂ)) := by fun_prop
  have hInt_B : ∀ n ∈ Finset.Icc a (b + 1),
      IntervalIntegrable (fun τ ↦ Complex.exp (W * (τ : ℂ)) * B τ n) volume 0 T := fun n hn ↦
    (hB n hn).continuousOn_mul hcW.continuousOn
  have hInt_shift : ∀ n ∈ Finset.Icc a b,
      IntervalIntegrable (fun τ ↦ Complex.exp (W * (τ : ℂ)) * shiftOp (B τ) n) volume 0 T := by
    intro n hn
    have hn1 : n ∈ Finset.Icc a (b + 1) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, by have := (Finset.mem_Icc.mp hn).2; omega⟩
    have hn2 : n + 1 ∈ Finset.Icc a (b + 1) := Finset.mem_Icc.mpr
      ⟨by have := (Finset.mem_Icc.mp hn).1; omega, by have := (Finset.mem_Icc.mp hn).2; omega⟩
    have hfun : (fun τ : ℝ ↦ Complex.exp (W * (τ : ℂ)) * shiftOp (B τ) n) =
        fun τ : ℝ ↦ Complex.exp (W * (τ : ℂ)) * B τ (n + 1) -
          Complex.exp (W * (τ : ℂ)) * B τ n := funext fun τ ↦ by simp [shiftOp_apply, mul_sub]
    rw [hfun]; exact (hInt_B (n + 1) hn2).sub (hInt_B n hn1)
  have hftc : ∀ n ∈ Finset.Icc a b,
      ∫ τ in (0 : ℝ)..T, Complex.exp (W * (τ : ℂ)) * shiftOp (B τ) n =
      Complex.exp (-Complex.I * k * (n : ℂ) * (h : ℂ)) * Complex.exp (W * (T : ℂ)) * q n T -
        Complex.exp (-Complex.I * k * (n : ℂ) * (h : ℂ)) * q n 0 := fun n hn ↦ by
    simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (hderiv n hn) (hInt_shift n hn)
  have hlhs : Complex.exp (W * (T : ℂ)) * sdFourier h a b (fun n ↦ q n T) k -
      sdFourier h a b (fun n ↦ q n 0) k =
      (h : ℂ) * ∑ n ∈ Finset.Icc a b,
        ∫ τ in (0 : ℝ)..T, Complex.exp (W * (τ : ℂ)) * shiftOp (B τ) n := by
    have hsum : ∑ n ∈ Finset.Icc a b,
        ∫ τ in (0 : ℝ)..T, Complex.exp (W * (τ : ℂ)) * shiftOp (B τ) n =
        ∑ n ∈ Finset.Icc a b,
          (Complex.exp (-Complex.I * k * (n : ℂ) * (h : ℂ)) * Complex.exp (W * (T : ℂ)) * q n T -
            Complex.exp (-Complex.I * k * (n : ℂ) * (h : ℂ)) * q n 0) := Finset.sum_congr rfl hftc
    simp only [sdFourier_apply, hsum, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hrhs : (h : ℂ) * ∑ n ∈ Finset.Icc a b,
      ∫ τ in (0 : ℝ)..T, Complex.exp (W * (τ : ℂ)) * shiftOp (B τ) n =
      (h : ℂ) * (timeTransform (fun τ ↦ B τ (b + 1)) W 0 T -
        timeTransform (fun τ ↦ B τ a) W 0 T) := by
    rw [← intervalIntegral.integral_finsetSum hInt_shift]; congr 1
    have hsum_fn : (fun τ : ℝ ↦ ∑ n ∈ Finset.Icc a b,
        Complex.exp (W * (τ : ℂ)) * shiftOp (B τ) n) =
        fun τ : ℝ ↦ Complex.exp (W * (τ : ℂ)) * B τ (b + 1) -
          Complex.exp (W * (τ : ℂ)) * B τ a := by
      funext τ; rw [← Finset.mul_sum, sum_Icc_shiftOp (B τ) hab, mul_sub]
    rw [hsum_fn, intervalIntegral.integral_sub
      (hInt_B (b + 1) (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))
      (hInt_B a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))]; rfl
  exact hlhs.trans hrhs

end ODEAndGlobalRelation

end

end Papers.arxiv_2112_01631

end
