module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Özlem Yeşiltaş, Aynur Özcan, "Spin and
   Pseudo-Spin Symmetries in Radial Dirac Equation and Exceptional Hermite Polynomials",
   arXiv:2107.13644 (v1), https://arxiv.org/abs/2107.13644. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13644.DiracSymmetry
public import Papers.arxiv_2107_13644.PointTransform
public import Papers.arxiv_2107_13644.SpinSymmetric
public import Papers.arxiv_2107_13644.PseudospinSymmetric
public import PaperLib.Analysis.OrthogonalPolynomials.MultiIndexed.Hermite

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Source Discrepancies and Concrete Counterexamples (`arXiv:2107.13644v1`)

Machine-checked counterexamples on genuine real functions and polynomials for discrepancies in
the compiled source of Yeşiltaş–Özcan (`arXiv:2107.13644v1`, `SpinPseudoSpin-02april.tex`):

1. Spin-symmetry gauge coefficient `(h1)` omits `-(E^2 - M^2)`.
2. Liouville transformation `(5)` inverts the gauge factor, while `(60)` and `(6)` include a
   spurious `+ g(r(z)) * r'(z)^2 / 2` term.
3. Exceptional Hermite domain statement `L179` omits even length (`[1, 1, 1]` vanishes at `0`)
   and holds only on `ℝ` (`[1, 1]` vanishes at `i / √2` in `ℂ`), identity `(194)` omits the
   weight `W_λ(r)` inside the derivative, and `(195)` omits `n ≠ m`.
4. Isotonic normal-form ODE `(16)` omits `+ α^2`, writes `32 α^2 z^2` for `32 α^4 z^2`, and
   writes `\bar{G}''_1(z)` for `\bar{G}_1(z)` in the potential term.
5. Explicit solutions `(170)` and `(F)` use a wrong polynomial factor and omit `sqrt(|E±M-2V|)`.
6. Spin upper potential `(20)` writes `(1 + 2r^2)` for `(1 + 2r^2)^2` in its third term.
7. Pseudospin `(23)` and unnumbered `h(r)` omit `-(E^2 - M^2)` and `-2 μ V' / (E + M - 2V)`,
   and `(V2)` writes `(1 + 2r^2)` instead of `(1 + 2r^2)^2`.
8. Eq. `(17)` (`L227–230`) claims `E_n = ±√(M^2 + 2 α^2 (n - m))` for *"any integer `m`"*,
   whereas `λ = [1, 1]` forces `m = 2` (and `M^2 + 2 α^2 (n - m)` can be negative).

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2107_13644

open MeasureTheory Polynomial Set
open scoped Topology

/-! ## 1. Spin Gauge Coefficient `(h1)` Omitting `-(E^2 - M^2)` -/

/-- Literal form of the spin-symmetry gauge coefficient `(h1)`, omitting `-(E^2 - M^2)`. -/
noncomputable def spinGaugeHLiteral (E M k : ℝ) (V U μ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(k * (k - 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E + M) * V r - deriv U r -
    2 * (-k + r * U r) * deriv V r / (r * (E - M - 2 * V r)) -
    μ r ^ 2 - 2 * μ r * deriv V r / (E - M - 2 * V r) - deriv μ r)
/-- Unapplied definitional equality for `spinGaugeHLiteral`. -/
theorem spinGaugeHLiteral_def (E M k : ℝ) (V U μ : ℝ → ℝ) :
    spinGaugeHLiteral E M k V U μ = fun r ↦
      -(k * (k - 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E + M) * V r - deriv U r -
        2 * (-k + r * U r) * deriv V r / (r * (E - M - 2 * V r)) -
        μ r ^ 2 - 2 * μ r * deriv V r / (E - M - 2 * V r) - deriv μ r) := by rfl
/-- Evaluation lemma for `spinGaugeHLiteral`. -/
@[simp, grind =]
theorem spinGaugeHLiteral_apply (E M k : ℝ) (V U μ : ℝ → ℝ) (r : ℝ) :
    spinGaugeHLiteral E M k V U μ r =
      -(k * (k - 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E + M) * V r - deriv U r -
        2 * (-k + r * U r) * deriv V r / (r * (E - M - 2 * V r)) -
        μ r ^ 2 - 2 * μ r * deriv V r / (E - M - 2 * V r) - deriv μ r) := by rfl

/-- Difference between the literal `(h1)` coefficient and `spinGaugeH`. -/
theorem spinGaugeHLiteral_sub_spinGaugeH (E M k : ℝ) (V U μ : ℝ → ℝ) (r : ℝ) :
    spinGaugeHLiteral E M k V U μ r - spinGaugeH E M k V U μ r = -(E ^ 2 - M ^ 2) := by
  simp only [spinGaugeHLiteral_apply, spinGaugeH_apply]; ring

/-- Whenever `E ^ 2 ≠ M ^ 2`, `spinGaugeHLiteral` differs from `spinGaugeH`. -/
theorem spinGaugeHLiteral_ne_spinGaugeH {E M k : ℝ} (hEM : E ^ 2 ≠ M ^ 2)
    (V U μ : ℝ → ℝ) (r : ℝ) :
    spinGaugeHLiteral E M k V U μ r ≠ spinGaugeH E M k V U μ r := by
  intro h
  have hd := spinGaugeHLiteral_sub_spinGaugeH E M k V U μ r
  rw [h, sub_self] at hd
  exact hEM (sub_eq_zero.mp (neg_eq_zero.mp hd.symm))

/-- Counterexample to `(h1)`: at `E = 2, M = 1, k = 1, V = 0, U = 0, μ = 0, G = 1, G₁ = 1,
M_fn = 0, r = 1`, the spin exponential gauge identity fails (`3 ≠ 0`). -/
theorem expGauge_spin_literal_h1_counterexample :
    ODE.secondOrderLinearOp 1 (spinBarG 2 1 0) (spinBarH 2 1 1 0 0) 1 1 ≠
      Real.exp 0 *
        ODE.secondOrderLinearOp 1 (spinGaugeG 2 1 0 0) (spinGaugeHLiteral 2 1 1 0 0 0) 1 1 := by
  have hd1 : deriv (1 : ℝ → ℝ) = 0 := funext fun x ↦ deriv_const x (1 : ℝ)
  have hd0 : deriv (0 : ℝ → ℝ) 1 = 0 := deriv_const 1 (0 : ℝ)
  simp only [secondOrderLinearOp_one_apply, spinBarG_apply, spinBarH_apply, spinGaugeG_apply,
    spinGaugeHLiteral_apply, Pi.one_apply, Pi.zero_apply, Real.exp_zero, hd1, hd0]
  norm_num

/-! ## 2. Liouville Transformation `(5)`, `(60)`, and `(6)` -/

/-- Literal normal-form potential from `(60)` and `(6)` with spurious `+ g(r(z)) r'(z)^2 / 2`. -/
noncomputable def liouvilleNormalPotLiteral (g h r : ℝ → ℝ) (z : ℝ) : ℝ :=
  liouvilleNormalPot g h r z + g (r z) * deriv r z ^ 2 / 2
/-- Unapplied definitional equality for `liouvilleNormalPotLiteral`. -/
theorem liouvilleNormalPotLiteral_def (g h r : ℝ → ℝ) :
    liouvilleNormalPotLiteral g h r = fun z ↦
      liouvilleNormalPot g h r z + g (r z) * deriv r z ^ 2 / 2 := by rfl
/-- Evaluation lemma for `liouvilleNormalPotLiteral`. -/
theorem liouvilleNormalPotLiteral_apply (g h r : ℝ → ℝ) (z : ℝ) :
    liouvilleNormalPotLiteral g h r z =
      liouvilleNormalPot g h r z + g (r z) * deriv r z ^ 2 / 2 := by rfl

/-- Genuine constant-coefficient ODE solution `G₁(t) = exp(-t)` for `g = 2, h = 1`, with
`r(z) = z` and `B(z) = z` satisfying `B'(z) = g(r(z)) r'(z) / 2`. -/
theorem liouville_sample_ode_and_B (z : ℝ) :
    ODE.secondOrderLinearOp 1 (fun _ ↦ 2) (fun _ ↦ 1) (fun t ↦ Real.exp (-t)) z = 0 ∧
      HasDerivAt (fun t : ℝ ↦ t) ((fun _ : ℝ ↦ (2 : ℝ)) ((fun t : ℝ ↦ t) z) *
        deriv (fun t : ℝ ↦ t) z / 2) z := by
  have hd1 : deriv (fun t : ℝ ↦ Real.exp (-t)) = fun t ↦ -Real.exp (-t) :=
    funext fun t ↦ by simpa using ((hasDerivAt_id' t).neg.exp).deriv
  have hd2 : deriv (deriv (fun t : ℝ ↦ Real.exp (-t))) z = Real.exp (-z) := by
    rw [hd1]; simpa using (((hasDerivAt_id' z).neg.exp).neg).deriv
  refine ⟨by rw [secondOrderLinearOp_one_apply, hd2, hd1]; ring, ?_⟩
  rw [congrFun deriv_id'' z]; simpa using hasDerivAt_id' z

/-- Counterexample to literal `(5)`: `G₁(r(1)) = exp(-1) ≠ exp(1) = exp(B(1))/√r'(1) * Y(1)`. -/
theorem liouville_literal_eq5_counterexample :
    let r : ℝ → ℝ := fun z ↦ z
    let B : ℝ → ℝ := fun z ↦ z
    let G1 : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let Y : ℝ → ℝ := fun _ ↦ 1
    G1 (r 1) ≠ Real.exp (B 1) / Real.sqrt (deriv r 1) * Y 1 := by
  dsimp only; simp only [deriv_id'', Real.sqrt_one, div_one, mul_one]
  exact ne_of_lt (Real.exp_lt_exp.mpr (by norm_num))

/-- Counterexample to literal `(60)` and `(6)`: `Y = 1` solves the corrected normal-form ODE
with `liouvilleNormalPot`, whereas the literal `(60)`/`(6)` ODE yields `1 ≠ 0` at `z = 1`. -/
theorem liouville_literal_eq60_counterexample :
    let g : ℝ → ℝ := fun _ ↦ 2
    let h : ℝ → ℝ := fun _ ↦ 1
    let r : ℝ → ℝ := fun z ↦ z
    let Y : ℝ → ℝ := fun _ ↦ 1
    deriv (deriv Y) 1 + liouvilleNormalPotLiteral g h r 1 * Y 1 ≠ 0 ∧
      deriv (deriv Y) 1 + liouvilleNormalPot g h r 1 * Y 1 = 0 := by
  dsimp only
  have hdY : deriv (fun _ : ℝ ↦ (1 : ℝ)) = 0 := funext fun x ↦ deriv_const x (1 : ℝ)
  have hddY : deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) 1 = 0 := by
    rw [hdY]; exact deriv_const 1 (0 : ℝ)
  have hdr : deriv (fun z : ℝ ↦ z) = fun _ ↦ 1 := deriv_id''
  have hdr1 : deriv (fun z : ℝ ↦ z) 1 = 1 := congrFun deriv_id'' 1
  have hddr : deriv (deriv (fun z : ℝ ↦ z)) = fun _ ↦ 0 := by
    rw [hdr]; exact funext fun x ↦ deriv_const x (1 : ℝ)
  have hddr1 : deriv (deriv (fun z : ℝ ↦ z)) 1 = 0 := congrFun hddr 1
  have hdddr1 : deriv (deriv (deriv (fun z : ℝ ↦ z))) 1 = 0 := by
    rw [hddr]; exact deriv_const 1 (0 : ℝ)
  have hdg : deriv (fun _ : ℝ ↦ (2 : ℝ)) 1 = 0 := deriv_const 1 (2 : ℝ)
  have hnorm : liouvilleNormalPot (fun _ ↦ 2) (fun _ ↦ 1) (fun z ↦ z) 1 = 0 := by
    rw [liouvilleNormalPot_apply, hdr1, hddr1, hdddr1, hdg]; norm_num
  have hlit : liouvilleNormalPotLiteral (fun _ ↦ 2) (fun _ ↦ 1) (fun z ↦ z) 1 = 1 := by
    rw [liouvilleNormalPotLiteral_apply, hnorm, hdr1]; norm_num
  rw [hddY, hlit, hnorm]; norm_num

/-! ## 3. Domain `L179`, Lagrange–Green `(194)`, and Orthogonality `(195)` -/

/-- Counterexample to literal `L179`: `[1, 1, 1]` is a decreasing partition whose adjacent pairs
satisfy `lam[2k] = lam[2k+1]` for `2k + 1 < 3`, yet it has odd length (`¬ IsEvenPartition`) and
`(exceptionalHermiteDenomPolyR [1, 1, 1]).eval 0 = 0`. -/
theorem l179_odd_length_one_one_one_counterexample :
    Polynomial.IsDecreasingPartition [1, 1, 1] ∧
      (∀ k : ℕ, 2 * k + 1 < ([1, 1, 1] : List ℕ).length →
        ([1, 1, 1] : List ℕ)[2 * k]? = ([1, 1, 1] : List ℕ)[2 * k + 1]?) ∧
      ¬ Polynomial.IsEvenPartition [1, 1, 1] ∧
      (Polynomial.exceptionalHermiteDenomPolyR [1, 1, 1]).eval 0 = 0 := by
  refine ⟨by simp [Polynomial.isDecreasingPartition_iff], fun k hk ↦ ?_,
      Polynomial.not_isEvenPartition_one_one_one,
      Polynomial.eval_zero_exceptionalHermiteDenomPolyR_one_one_one⟩
  have hk0 : k = 0 := by simp at hk; omega
  subst hk0; rfl

/-- Counterexample showing `L179` (`H_λ` has no zeros) holds only over `ℝ`, not `ℂ`:
`[1, 1]` is an even partition, yet `H_{[1, 1]}(i / √2) = 0` in `ℂ`. -/
theorem l179_complex_root_one_one_counterexample :
    Polynomial.IsEvenPartition [1, 1] ∧
      ((Polynomial.exceptionalHermiteDenomPoly [1, 1]).map (Int.castRingHom ℂ)).eval
        (Complex.I / (Real.sqrt 2 : ℂ)) = 0 := by
  refine ⟨Polynomial.isEvenPartition_one_one, ?_⟩
  rw [Polynomial.exceptionalHermiteDenomPoly_one_one]
  simp only [Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_pow, Polynomial.map_X, eval_mul, eval_ofNat, eval_add, eval_one,
    eval_pow, eval_X, div_pow, Complex.I_sq]
  have hsqrt : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  rw [hsqrt]; norm_num

/-- Counterexample to literal `(194)`: omitting `W_λ` inside `d/dr(...)` gives `-192 ≠ -3072`
for `λ = [1, 1]`, `n = 0`, `m = 4` at `r = 0`. -/
theorem lagrange_green_literal_194_counterexample :
    (Polynomial.exceptionalHermitePolyR [1, 1] 0).eval 0 *
      (Polynomial.exceptionalHermitePolyR [1, 1] 4).eval 0 *
      Polynomial.exceptionalHermiteWeight [1, 1] 0 ≠
    deriv (fun t ↦
      ((Polynomial.exceptionalHermitePolyR [1, 1] 0).eval t *
        (Polynomial.exceptionalHermitePolyR [1, 1] 4).derivative.eval t -
      (Polynomial.exceptionalHermitePolyR [1, 1] 0).derivative.eval t *
        (Polynomial.exceptionalHermitePolyR [1, 1] 4).eval t) /
      (2 * ((0 : ℝ) - 4))) 0 := by
  have hP0 : Polynomial.exceptionalHermitePolyR [1, 1] 0 = 16 := by
    rw [Polynomial.exceptionalHermitePolyR_def, Polynomial.exceptionalHermitePoly_one_one_zero]
    simp
  have hP4 : Polynomial.exceptionalHermitePolyR [1, 1] 4 =
      768 * X ^ 4 + 768 * X ^ 2 - 192 := by
    rw [Polynomial.exceptionalHermitePolyR_def, Polynomial.exceptionalHermitePoly_one_one_four]
    simp [Polynomial.map_ofNat]
  have hH : Polynomial.exceptionalHermiteDenomPolyR [1, 1] = 4 * (1 + 2 * X ^ 2) := by
    rw [Polynomial.exceptionalHermiteDenomPolyR_def,
      Polynomial.exceptionalHermiteDenomPoly_one_one]
    simp [Polynomial.map_ofNat]
  have hP4' : (Polynomial.exceptionalHermitePolyR [1, 1] 4).derivative =
      3072 * X ^ 3 + 1536 * X := by
    rw [hP4]
    simp only [derivative_sub, derivative_add, derivative_mul, derivative_ofNat, zero_mul,
      derivative_pow, Nat.cast_ofNat, Nat.add_one_sub_one, derivative_X, mul_one, zero_add,
      pow_one, C_ofNat]
    ring
  have hP0' : (Polynomial.exceptionalHermitePolyR [1, 1] 0).derivative = 0 := by
    rw [hP0, derivative_ofNat]
  have hlhs : (Polynomial.exceptionalHermitePolyR [1, 1] 0).eval 0 *
      (Polynomial.exceptionalHermitePolyR [1, 1] 4).eval 0 *
      Polynomial.exceptionalHermiteWeight [1, 1] 0 = -192 := by
    rw [hP0, hP4, Polynomial.exceptionalHermiteWeight_def, hH]; norm_num
  have hfn : (fun t : ℝ ↦
      ((Polynomial.exceptionalHermitePolyR [1, 1] 0).eval t *
        (Polynomial.exceptionalHermitePolyR [1, 1] 4).derivative.eval t -
      (Polynomial.exceptionalHermitePolyR [1, 1] 0).derivative.eval t *
        (Polynomial.exceptionalHermitePolyR [1, 1] 4).eval t) /
      (2 * ((0 : ℝ) - 4))) = fun t : ℝ ↦ -2 * (3072 * t ^ 3 + 1536 * t) := by
    ext t; rw [hP0', hP0, hP4']
    simp only [eval_ofNat, eval_zero, zero_mul, sub_zero, eval_add, eval_mul, eval_pow, eval_X]
    ring
  have hd : HasDerivAt (fun t : ℝ ↦ -2 * (3072 * t ^ 3 + 1536 * t)) (-3072) 0 := by
    have ht3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) 0 0 := by simpa using hasDerivAt_pow 3 (0 : ℝ)
    exact (((ht3.const_mul 3072).fun_add ((hasDerivAt_id' (0 : ℝ)).const_mul 1536)).const_mul
      (-2)).congr_deriv (by norm_num)
  rw [hlhs, hfn, hd.deriv]; norm_num

/-- Counterexample to literal `(195)` without `n ≠ m`: the diagonal integral for `λ = [1, 1]`
and `n = 0` is strictly positive (hence nonzero). -/
theorem orthogonality_literal_195_diag_counterexample :
    0 < ∫ r : ℝ,
      (Polynomial.exceptionalHermitePolyR [1, 1] 0).eval r *
        (Polynomial.exceptionalHermitePolyR [1, 1] 0).eval r *
        Polynomial.exceptionalHermiteWeight [1, 1] r := by
  let f : ℝ → ℝ := fun r ↦
    (Polynomial.exceptionalHermitePolyR [1, 1] 0).eval r *
      (Polynomial.exceptionalHermitePolyR [1, 1] 0).eval r *
      Polynomial.exceptionalHermiteWeight [1, 1] r
  change 0 < ∫ r : ℝ, f r
  have hint : Integrable f volume :=
    Polynomial.integrable_exceptionalHermite_mul_weight
      Polynomial.exceptionalHermiteDenomPolyR_one_one_ne_zero 0 0
  have hP0 : Polynomial.exceptionalHermitePolyR [1, 1] 0 = 16 := by
    rw [Polynomial.exceptionalHermitePolyR_def, Polynomial.exceptionalHermitePoly_one_one_zero]
    simp
  have hH : Polynomial.exceptionalHermiteDenomPolyR [1, 1] = 4 * (1 + 2 * X ^ 2) := by
    rw [Polynomial.exceptionalHermiteDenomPolyR_def,
      Polynomial.exceptionalHermiteDenomPoly_one_one]
    simp [Polynomial.map_ofNat]
  have hf_eq : ∀ r : ℝ, f r = 16 * Real.exp (-r ^ 2) / (1 + 2 * r ^ 2) ^ 2 := fun r ↦ by
    simp only [f, Polynomial.exceptionalHermiteWeight_def, hP0, hH, eval_ofNat, eval_mul,
      eval_add, eval_one, eval_pow, eval_X]
    have hq : 1 + 2 * r ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have hnn : ∀ r : ℝ, 0 ≤ f r := fun r ↦ by rw [hf_eq r]; positivity
  have hlow : ∀ r ∈ Set.Icc (0 : ℝ) 1, 16 * Real.exp (-1) / 9 ≤ f r := fun r hr ↦ by
    rw [hf_eq r]
    have hsq : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
    have hexp : Real.exp (-1) ≤ Real.exp (-r ^ 2) := Real.exp_le_exp.mpr (by linarith)
    have hden1 : 0 < (1 + 2 * r ^ 2) ^ 2 := by positivity
    have hden2 : (1 + 2 * r ^ 2) ^ 2 ≤ 9 := by nlinarith [sq_nonneg r]
    calc
      16 * Real.exp (-1) / 9 ≤ 16 * Real.exp (-r ^ 2) / 9 := by gcongr
      _ ≤ 16 * Real.exp (-r ^ 2) / (1 + 2 * r ^ 2) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) hden1 hden2
  have hset_le : ∫ r in Set.Icc (0 : ℝ) 1, f r ≤ ∫ r : ℝ, f r :=
    MeasureTheory.setIntegral_le_integral hint (Filter.Eventually.of_forall hnn)
  have hconst_le : ∫ _r in Set.Icc (0 : ℝ) 1, (16 * Real.exp (-1) / 9 : ℝ) ≤
      ∫ r in Set.Icc (0 : ℝ) 1, f r :=
    MeasureTheory.setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hint.integrableOn measurableSet_Icc hlow
  have hconst_val : ∫ _r in Set.Icc (0 : ℝ) 1, (16 * Real.exp (-1) / 9 : ℝ) =
      16 * Real.exp (-1) / 9 := by
    rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Icc]; norm_num
  have hpos : (0 : ℝ) < 16 * Real.exp (-1) / 9 := by positivity
  linarith

/-! ## 4. Isotonic Normal Potential `(16)` -/

/-- Literal normal-form potential from `(16)`, omitting `+ α^2` and replacing `32 α^4 z^2`
by `32 α^2 z^2`. -/
noncomputable def isotonicNormalPotLiteral (α : ℝ) (n : ℕ) (m : ℤ) (z : ℝ) : ℝ :=
  2 * α ^ 2 * ((n : ℝ) - (m : ℝ)) - α ^ 4 * z ^ 2 -
    32 * α ^ 2 * z ^ 2 / (1 + 2 * α ^ 2 * z ^ 2) ^ 2 + 8 * α ^ 2 / (1 + 2 * α ^ 2 * z ^ 2)
/-- Unapplied definitional equality for `isotonicNormalPotLiteral`. -/
theorem isotonicNormalPotLiteral_def (α : ℝ) (n : ℕ) (m : ℤ) :
    isotonicNormalPotLiteral α n m = fun z ↦
      2 * α ^ 2 * ((n : ℝ) - (m : ℝ)) - α ^ 4 * z ^ 2 -
        32 * α ^ 2 * z ^ 2 / (1 + 2 * α ^ 2 * z ^ 2) ^ 2 +
        8 * α ^ 2 / (1 + 2 * α ^ 2 * z ^ 2) := by rfl
/-- Evaluation lemma for `isotonicNormalPotLiteral`. -/
@[simp, grind =]
theorem isotonicNormalPotLiteral_apply (α : ℝ) (n : ℕ) (m : ℤ) (z : ℝ) :
    isotonicNormalPotLiteral α n m z =
      2 * α ^ 2 * ((n : ℝ) - (m : ℝ)) - α ^ 4 * z ^ 2 -
        32 * α ^ 2 * z ^ 2 / (1 + 2 * α ^ 2 * z ^ 2) ^ 2 +
        8 * α ^ 2 / (1 + 2 * α ^ 2 * z ^ 2) := by rfl

/-- At `α = 2, n = 3, m = 2, z = 1`, `isotonicNormalPotLiteral` differs from
`isotonicNormalPot`. -/
theorem isotonicNormalPotLiteral_ne_isotonicNormalPot :
    isotonicNormalPotLiteral 2 3 2 1 ≠ isotonicNormalPot 2 3 2 1 := by
  simp only [isotonicNormalPotLiteral_apply, isotonicNormalPot_apply]; norm_num

/-- Counterexample to `(16)` using the genuine cubic isotonic wavefunction `Y` at `α = 2, n = 3,
m = 2, z = 1`: both the corrected-factor and literal-`Y''` forms of `(16)` fail to vanish. -/
theorem isotonic_literal_16_counterexample :
    let Y : ℝ → ℝ := isotonicWave 1 2
      (fun t ↦ (Polynomial.exceptionalHermitePolyR [1, 1] 3).eval t)
    deriv (deriv Y) 1 + isotonicNormalPotLiteral 2 3 2 1 * Y 1 ≠ 0 ∧
      deriv (deriv Y) 1 + isotonicNormalPotLiteral 2 3 2 1 * deriv (deriv Y) 1 ≠ 0 := by
  dsimp only
  have hP3 : Polynomial.exceptionalHermitePolyR [1, 1] 3 = 128 * X ^ 3 + 192 * X := by
    rw [Polynomial.exceptionalHermitePolyR_def, Polynomial.exceptionalHermitePoly_one_one_three]
    simp [Polynomial.map_ofNat]
  have hY_eq : isotonicWave 1 2 (fun t ↦ (Polynomial.exceptionalHermitePolyR [1, 1] 3).eval t) =
      isotonicWave 64 2 (fun t ↦ t * (2 * t ^ 2 + 3)) := by
    ext t; rw [isotonicWave_apply, isotonicWave_apply, hP3]
    simp only [eval_add, eval_mul, eval_ofNat, eval_pow, eval_X]; ring
  have hsol := isotonicWave_cubic_witness (N := 64) (α := 2) (by norm_num) 1
  rw [← hY_eq] at hsol
  have hpot : isotonicNormalPot 2 3 2 1 = -548 / 81 := by rw [isotonicNormalPot_apply]; norm_num
  have hlit : isotonicNormalPotLiteral 2 3 2 1 = -488 / 81 := by
    rw [isotonicNormalPotLiteral_apply]; norm_num
  have hY1_ne : isotonicWave 1 2
      (fun t ↦ (Polynomial.exceptionalHermitePolyR [1, 1] 3).eval t) 1 ≠ 0 := by
    rw [hY_eq, isotonicWave_apply, hermiteWronskianOneOne_apply]; positivity
  have hddY : deriv (deriv (isotonicWave 1 2
      (fun t ↦ (Polynomial.exceptionalHermitePolyR [1, 1] 3).eval t))) 1 =
      (548 / 81) * isotonicWave 1 2
        (fun t ↦ (Polynomial.exceptionalHermitePolyR [1, 1] 3).eval t) 1 := by
    rw [hpot] at hsol; linarith
  rw [hddY, hlit]
  exact ⟨fun h ↦ hY1_ne (by linarith), fun h ↦ hY1_ne (by linarith)⟩

/-! ## 5. Literal Wavefunctions `(170)` and `(F)` -/

/-- Literal polynomial expression inside `(170)` (at `α = 1`) and `(F)`. -/
noncomputable def literalExceptionalHermitePoly (n : ℕ) (r : ℝ) : ℝ :=
  (n : ℝ) * ((n : ℝ) - 1) * (2 * r ^ 2 + (n : ℝ) + 1) *
      (Polynomial.physicistsHermiteR (n - 2)).eval r -
    ((n : ℝ) + 1) *
      (2 * (n : ℝ) * r / Real.sqrt ((n : ℝ) + 1) *
        (Polynomial.physicistsHermiteR (n - 1)).eval r -
        (Polynomial.physicistsHermiteR n).eval r)
/-- Unapplied definitional equality for `literalExceptionalHermitePoly`. -/
theorem literalExceptionalHermitePoly_def (n : ℕ) :
    literalExceptionalHermitePoly n = fun r ↦
      (n : ℝ) * ((n : ℝ) - 1) * (2 * r ^ 2 + (n : ℝ) + 1) *
          (Polynomial.physicistsHermiteR (n - 2)).eval r -
        ((n : ℝ) + 1) *
          (2 * (n : ℝ) * r / Real.sqrt ((n : ℝ) + 1) *
            (Polynomial.physicistsHermiteR (n - 1)).eval r -
            (Polynomial.physicistsHermiteR n).eval r) := by rfl
/-- Evaluation lemma for `literalExceptionalHermitePoly`. -/
theorem literalExceptionalHermitePoly_apply (n : ℕ) (r : ℝ) :
    literalExceptionalHermitePoly n r =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * r ^ 2 + (n : ℝ) + 1) *
          (Polynomial.physicistsHermiteR (n - 2)).eval r -
        ((n : ℝ) + 1) *
          (2 * (n : ℝ) * r / Real.sqrt ((n : ℝ) + 1) *
            (Polynomial.physicistsHermiteR (n - 1)).eval r -
            (Polynomial.physicistsHermiteR n).eval r) := by rfl

/-- While `H_{[1,1];2} = 0` identically, `literalExceptionalHermitePoly 2 1 = 16 - 8 √3 ≠ 0`. -/
theorem literal_170_poly_nonzero_at_two :
    literalExceptionalHermitePoly 2 1 ≠ 0 := by
  have hH2 : (Polynomial.physicistsHermiteR 2).eval 1 = 2 := by
    rw [Polynomial.eval_physicistsHermiteR]
    simp [map_ofNat]; norm_num
  have hval : literalExceptionalHermitePoly 2 1 = 16 - 8 * Real.sqrt 3 := by
    rw [literalExceptionalHermitePoly_apply]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, Nat.reduceSub,
      Polynomial.physicistsHermiteR_zero, Polynomial.physicistsHermiteR_one,
      eval_one, eval_mul, eval_ofNat, eval_X, hH2]
    rw [show (2 : ℝ) + 1 = 3 by norm_num]
    have hsne : Real.sqrt 3 ≠ 0 := by positivity
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp; ring_nf; rw [hsq]; ring
  rw [hval]
  intro h0
  have hsq : (Real.sqrt 3) ^ 2 = 2 ^ 2 := by rw [show Real.sqrt 3 = 2 by linarith]
  rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-- At `n = 2, r = 1`, `literalExceptionalHermitePoly` disagrees with `H_{[1,1];2}`. -/
theorem literal_170_poly_ne_exact_two :
    literalExceptionalHermitePoly 2 1 ≠ (Polynomial.exceptionalHermitePolyR [1, 1] 2).eval 1 := by
  rw [Polynomial.exceptionalHermitePolyR_def, Polynomial.exceptionalHermitePoly_one_one_two]
  simpa using literal_170_poly_nonzero_at_two

/-- Closed-form evaluation of `literalExceptionalHermitePoly 3`: `8 r^3 + 24 r`. -/
theorem literalExceptionalHermitePoly_three :
    literalExceptionalHermitePoly 3 = fun r ↦ 8 * r ^ 3 + 24 * r := by
  ext r
  have hH2 : (Polynomial.physicistsHermiteR 2).eval r = 4 * r ^ 2 - 2 := by
    rw [Polynomial.eval_physicistsHermiteR]
    simp [map_ofNat]; ring
  have hH3 : (Polynomial.physicistsHermiteR 3).eval r = 8 * r ^ 3 - 12 * r := by
    rw [Polynomial.eval_physicistsHermiteR]
    simp [map_ofNat]; ring
  have hs4 : Real.sqrt ((3 : ℝ) + 1) = 2 := by
    rw [show (3 : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [literalExceptionalHermitePoly_apply]
  simp only [Nat.cast_ofNat, Nat.reduceSub, Polynomial.physicistsHermiteR_one,
    eval_mul, eval_ofNat, eval_X, hH2, hH3, hs4]
  ring

/-- At `n = 3, m = 2, r = 1`, `literalExceptionalHermitePoly 3` fails the exceptional Hermite ODE
(giving `16 ≠ 0`). -/
theorem literal_170_poly_fails_ode_at_three :
    ODE.secondOrderLinearOp 1 (exceptionalHermiteG hermiteWronskianOneOne)
      (exceptionalHermiteH hermiteWronskianOneOne 3 2)
      (literalExceptionalHermitePoly 3) 1 ≠ 0 := by
  have hd1 : deriv (literalExceptionalHermitePoly 3) = fun r : ℝ ↦ 24 * r ^ 2 + 24 := by
    rw [literalExceptionalHermitePoly_three]
    ext r
    exact (((hasDerivAt_pow 3 r).const_mul 8).fun_add
      ((hasDerivAt_id' r).const_mul 24)).congr_deriv (by ring) |>.deriv
  have hd2 : deriv (deriv (literalExceptionalHermitePoly 3)) 1 = 48 := by
    rw [hd1]
    exact (((hasDerivAt_pow 2 (1 : ℝ)).const_mul 24).add_const 24).congr_deriv
      (by norm_num) |>.deriv
  have hval : literalExceptionalHermitePoly 3 1 = 32 := by
    rw [literalExceptionalHermitePoly_three]; norm_num
  have hd1_val : deriv (literalExceptionalHermitePoly 3) 1 = 48 := by rw [hd1]; norm_num
  rw [secondOrderLinearOp_one_apply, exceptionalHermiteG_apply, exceptionalHermiteH_apply,
    deriv_deriv_hermiteWronskianOneOne, deriv_hermiteWronskianOneOne,
    hermiteWronskianOneOne_apply, hd2, hd1_val, hval]
  norm_num

private noncomputable def nogaugeRat (r : ℝ) : ℝ := (32 * r ^ 3 + 48 * r) / (1 + 2 * r ^ 2)

private noncomputable def nogaugeRat1 (r : ℝ) : ℝ := (64 * r ^ 4 + 48) / (1 + 2 * r ^ 2) ^ 2

private lemma nogauge_exp_poly_eq :
    (fun r : ℝ ↦ Real.exp (-r ^ 2 / 2) / (4 * (1 + 2 * r ^ 2)) *
      (Polynomial.exceptionalHermitePolyR [1, 1] 3).eval r) =
      fun r ↦ Real.exp (-r ^ 2 / 2) * nogaugeRat r := by
  have hP3 : Polynomial.exceptionalHermitePolyR [1, 1] 3 = 128 * X ^ 3 + 192 * X := by
    rw [Polynomial.exceptionalHermitePolyR_def, Polynomial.exceptionalHermitePoly_one_one_three]
    simp [Polynomial.map_ofNat]
  ext r; simp only [nogaugeRat, hP3, eval_add, eval_mul, eval_ofNat, eval_pow, eval_X]
  have hq : 1 + 2 * r ^ 2 ≠ 0 := by positivity
  field_simp; ring

private lemma hasDerivAt_nogauge_exp_poly_second :
    let d1 := deriv (fun r : ℝ ↦ Real.exp (-r ^ 2 / 2) * nogaugeRat r)
    d1 = (fun r ↦ Real.exp (-r ^ 2 / 2) * (-r * nogaugeRat r + nogaugeRat1 r)) ∧
      HasDerivAt (fun r : ℝ ↦ Real.exp (-r ^ 2 / 2) * (-r * nogaugeRat r + nogaugeRat1 r))
        (Real.exp (-(1 / 2 : ℝ) ^ 2 / 2) *
          (-(1 / 2 : ℝ) * (-(1 / 2) * nogaugeRat (1 / 2) + nogaugeRat1 (1 / 2)) +
            (-nogaugeRat (1 / 2) - (1 / 2) * nogaugeRat1 (1 / 2) + (-1280 / 27)))) (1 / 2) := by
  have hrat_deriv : ∀ r : ℝ, HasDerivAt nogaugeRat (nogaugeRat1 r) r := fun r ↦ by
    have hnum : HasDerivAt (fun x : ℝ ↦ 32 * x ^ 3 + 48 * x) (96 * r ^ 2 + 48) r :=
      (((hasDerivAt_pow 3 r).const_mul 32).fun_add
        ((hasDerivAt_id' r).const_mul 48)).congr_deriv (by ring)
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x ^ 2) (4 * r) r :=
      (((hasDerivAt_pow 2 r).const_mul 2).const_add 1).congr_deriv (by ring)
    refine (hnum.fun_div hden (by positivity)).congr_deriv ?_
    have hq : 1 + 2 * r ^ 2 ≠ 0 := by positivity
    simp only [nogaugeRat1]; field_simp; ring
  have hexp_deriv : ∀ r : ℝ, HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2))
      (-r * Real.exp (-r ^ 2 / 2)) r := fun r ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-r) r :=
      (((hasDerivAt_pow 2 r).fun_neg).div_const 2).congr_deriv (by ring)
    exact h1.exp.congr_deriv (by ring)
  have hdG_eq : deriv (fun r : ℝ ↦ Real.exp (-r ^ 2 / 2) * nogaugeRat r) =
      fun r ↦ Real.exp (-r ^ 2 / 2) * (-r * nogaugeRat r + nogaugeRat1 r) :=
    funext fun r ↦ ((hexp_deriv r).fun_mul (hrat_deriv r)).deriv.trans (by ring)
  have hrat1_deriv : HasDerivAt nogaugeRat1 (-1280 / 27) (1 / 2) := by
    have hnum := ((hasDerivAt_pow 4 (1 / 2 : ℝ)).const_mul 64).add_const 48
    have hq : HasDerivAt (fun r : ℝ ↦ 1 + 2 * r ^ 2) 2 (1 / 2) :=
      (((hasDerivAt_pow 2 (1 / 2 : ℝ)).const_mul 2).const_add 1).congr_deriv (by norm_num)
    have hden : HasDerivAt (fun r : ℝ ↦ (1 + 2 * r ^ 2) ^ 2) 6 (1 / 2) :=
      (hq.fun_pow 2).congr_deriv (by norm_num)
    exact (hnum.fun_div hden (by norm_num)).congr_deriv (by norm_num)
  refine ⟨hdG_eq, ?_⟩
  exact ((hexp_deriv (1 / 2)).fun_mul (((hasDerivAt_id' (1 / 2 : ℝ)).fun_neg.fun_mul
    (hrat_deriv (1 / 2))).fun_add hrat1_deriv)).congr_deriv (by ring)

/-- Counterexample showing that omitting `Real.sqrt |E - M - 2 V|` from `(170)` fails the
spin-symmetric lower ODE `(2)` even with the true `exceptionalHermitePolyR`
(`E = 3/2, M = 1/2, k = 1, r = 1/2`). -/
theorem literal_170_missing_gauge_counterexample :
    let G_nogauge : ℝ → ℝ := fun r ↦
      Real.exp (-r ^ 2 / 2) / (4 * (1 + 2 * r ^ 2)) *
        (Polynomial.exceptionalHermitePolyR [1, 1] 3).eval r
    spinSymmLowerOp 1 (1 / 2) (3 / 2) (spinPotential (3 / 2) (1 / 2))
      (spinTensor 1 (3 / 2) (1 / 2)) G_nogauge (1 / 2) ≠ 0 := by
  dsimp only
  have hDcont : Continuous (spinDenom (3 / 2) (1 / 2)) := by
    rw [spinDenom_def, spinDenomScaled_def]; fun_prop
  have hD_half : spinDenom (3 / 2) (1 / 2) (1 / 2) ≠ 0 := by rw [spinDenom_eq]; norm_num
  let explU : ℝ → ℝ := fun t ↦
    1 / t - t * (49 - 26 * t ^ 2 + 12 * t ^ 4 + 8 * t ^ 6) /
      ((1 + 2 * t ^ 2) * spinDenom (3 / 2) (1 / 2) t)
  have hU_ev : spinTensor 1 (3 / 2) (1 / 2) =ᶠ[𝓝 (1 / 2 : ℝ)] explU :=
    (hDcont.continuousAt.eventually_ne hD_half).mono fun t ht ↦
      spinTensor_eq_explicit (by norm_num) ht
  have hdN : HasDerivAt (fun x : ℝ ↦ x * (49 - 26 * x ^ 2 + 12 * x ^ 4 + 8 * x ^ 6))
      (1 * (49 - 26 * (1 / 2) ^ 2 + 12 * (1 / 2) ^ 4 + 8 * (1 / 2) ^ 6) +
        (1 / 2) * (-52 * (1 / 2) + 48 * (1 / 2) ^ 3 + 48 * (1 / 2) ^ 5)) (1 / 2) := by
    have hpoly : HasDerivAt (fun x : ℝ ↦ 49 - 26 * x ^ 2 + 12 * x ^ 4 + 8 * x ^ 6)
        (-52 * (1 / 2) + 48 * (1 / 2) ^ 3 + 48 * (1 / 2) ^ 5) (1 / 2) :=
      ((((hasDerivAt_const (1 / 2 : ℝ) 49).fun_sub ((hasDerivAt_pow 2 _).const_mul 26)).fun_add
        ((hasDerivAt_pow 4 _).const_mul 12)).fun_add
        ((hasDerivAt_pow 6 _).const_mul 8)).congr_deriv (by ring)
    exact (hasDerivAt_id' (1 / 2 : ℝ)).fun_mul hpoly
  have hdD : HasDerivAt (fun x : ℝ ↦ (1 + 2 * x ^ 2) * spinDenom (3 / 2) (1 / 2) x)
      ((4 * (1 / 2)) * spinDenom (3 / 2) (1 / 2) (1 / 2) +
        (1 + 2 * (1 / 2) ^ 2) * (26 * (1 / 2) + 24 * (1 / 2) ^ 5 -
          ((3 / 2) ^ 2 - (1 / 2) ^ 2) * (8 * (1 / 2) * (1 + 2 * (1 / 2) ^ 2)))) (1 / 2) := by
    have hq : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x ^ 2) (4 * (1 / 2)) (1 / 2) :=
      (((hasDerivAt_pow 2 (1 / 2 : ℝ)).const_mul 2).const_add 1).congr_deriv (by ring)
    have hden : HasDerivAt (spinDenom (3 / 2) (1 / 2))
        (26 * (1 / 2) + 24 * (1 / 2) ^ 5 -
          ((3 / 2) ^ 2 - (1 / 2) ^ 2) * (8 * (1 / 2) * (1 + 2 * (1 / 2) ^ 2))) (1 / 2) := by
      rw [show spinDenom (3 / 2) (1 / 2) = fun x : ℝ ↦ -9 + 13 * x ^ 2 + 4 * x ^ 6 -
          ((3 / 2) ^ 2 - (1 / 2) ^ 2) * (1 + 2 * x ^ 2) ^ 2 from funext (spinDenom_eq _ _)]
      exact ((((hasDerivAt_const (1 / 2 : ℝ) (-9)).fun_add
        ((hasDerivAt_pow 2 _).const_mul 13)).fun_add
        ((hasDerivAt_pow 6 _).const_mul 4)).fun_sub
        ((hq.fun_pow 2).const_mul ((3 / 2) ^ 2 - (1 / 2) ^ 2))).congr_deriv (by ring)
    exact hq.fun_mul hden
  have hexpl_deriv : HasDerivAt explU
      (-1 / (1 / 2 : ℝ) ^ 2 -
        ((1 * (49 - 26 * (1 / 2) ^ 2 + 12 * (1 / 2) ^ 4 + 8 * (1 / 2) ^ 6) +
          (1 / 2) * (-52 * (1 / 2) + 48 * (1 / 2) ^ 3 + 48 * (1 / 2) ^ 5)) *
            ((1 + 2 * (1 / 2) ^ 2) * spinDenom (3 / 2) (1 / 2) (1 / 2)) -
          (1 / 2) * (49 - 26 * (1 / 2) ^ 2 + 12 * (1 / 2) ^ 4 + 8 * (1 / 2) ^ 6) *
            ((4 * (1 / 2)) * spinDenom (3 / 2) (1 / 2) (1 / 2) +
              (1 + 2 * (1 / 2) ^ 2) * (26 * (1 / 2) + 24 * (1 / 2) ^ 5 -
                ((3 / 2) ^ 2 - (1 / 2) ^ 2) * (8 * (1 / 2) * (1 + 2 * (1 / 2) ^ 2))))) /
          ((1 + 2 * (1 / 2) ^ 2) * spinDenom (3 / 2) (1 / 2) (1 / 2)) ^ 2) (1 / 2) := by
    have hinv : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) / x) (-1 / (1 / 2 : ℝ) ^ 2) (1 / 2) := by
      simpa only [one_div, neg_div] using hasDerivAt_inv (by norm_num : (1 / 2 : ℝ) ≠ 0)
    exact hinv.fun_sub (hdN.fun_div hdD (mul_ne_zero (by norm_num) hD_half))
  have hdU : deriv (spinTensor 1 (3 / 2) (1 / 2)) (1 / 2) = _ :=
    hU_ev.deriv_eq.trans hexpl_deriv.deriv
  have hdV := (hasDerivAt_spinPotential (E := (3 / 2 : ℝ)) (M := (1 / 2 : ℝ))
    (by norm_num) (1 / 2)).deriv
  obtain ⟨hdG_eq, hd2_G⟩ := hasDerivAt_nogauge_exp_poly_second
  intro hzero
  have hdiv : spinSymmLowerOp 1 (1 / 2) (3 / 2) (spinPotential (3 / 2) (1 / 2))
        (spinTensor 1 (3 / 2) (1 / 2))
        (fun r ↦ Real.exp (-r ^ 2 / 2) / (4 * (1 + 2 * r ^ 2)) *
          (Polynomial.exceptionalHermitePolyR [1, 1] 3).eval r) (1 / 2) /
      Real.exp (-(1 / 2 : ℝ) ^ 2 / 2) = 0 := by rw [hzero, zero_div]
  have hP3_half : (Polynomial.exceptionalHermitePolyR [1, 1] 3).eval (1 / 2) = 112 := by
    rw [Polynomial.exceptionalHermitePolyR_def, Polynomial.exceptionalHermitePoly_one_one_three]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_pow,
      Polynomial.map_X, eval_add, eval_mul, eval_ofNat, eval_pow, eval_X]
    norm_num
  rw [spinSymmLowerOp_apply, nogauge_exp_poly_eq, hdG_eq, hd2_G.deriv, hdV, hdU,
    hU_ev.eq_of_nhds, hP3_half] at hdiv
  simp only [explU, spinPotential_apply, spinDenom_eq, nogaugeRat, nogaugeRat1] at hdiv
  have hexp_ne : Real.exp (-(1 / 2 : ℝ) ^ 2 / 2) ≠ 0 := Real.exp_ne_zero _
  field_simp [hexp_ne] at hdiv; norm_num at hdiv

/-- Counterexample showing that omitting `Real.sqrt |E + M - 2 V|` from literal Eq. `(F)` fails
the pseudospin-symmetric upper ODE `(2s)` even with the true `exceptionalHermitePolyR`
(`E = 3/2, M = 1/2, k = 1, r = 1/2`). -/
theorem literal_F_missing_gauge_counterexample :
    let F_nogauge : ℝ → ℝ := fun r ↦
      Real.exp (-r ^ 2 / 2) / (4 * (1 + 2 * r ^ 2)) *
        (Polynomial.exceptionalHermitePolyR [1, 1] 3).eval r
    pseudoSymmUpperOp 1 (1 / 2) (3 / 2) (pseudoPotential (3 / 2) (1 / 2))
      (pseudoTensor 1 (3 / 2) (1 / 2)) F_nogauge (1 / 2) ≠ 0 := by
  dsimp only
  have hD_half : pseudoDenom (3 / 2) (1 / 2) (1 / 2) ≠ 0 := by rw [pseudoDenom_eq]; norm_num
  have hdN : HasDerivAt (fun x : ℝ ↦ x * (49 - 26 * x ^ 2 + 12 * x ^ 4 + 8 * x ^ 6))
      (1 * (49 - 26 * (1 / 2) ^ 2 + 12 * (1 / 2) ^ 4 + 8 * (1 / 2) ^ 6) +
        (1 / 2) * (-52 * (1 / 2) + 48 * (1 / 2) ^ 3 + 48 * (1 / 2) ^ 5)) (1 / 2) := by
    have hpoly : HasDerivAt (fun x : ℝ ↦ 49 - 26 * x ^ 2 + 12 * x ^ 4 + 8 * x ^ 6)
        (-52 * (1 / 2) + 48 * (1 / 2) ^ 3 + 48 * (1 / 2) ^ 5) (1 / 2) :=
      ((((hasDerivAt_const (1 / 2 : ℝ) 49).fun_sub ((hasDerivAt_pow 2 _).const_mul 26)).fun_add
        ((hasDerivAt_pow 4 _).const_mul 12)).fun_add
        ((hasDerivAt_pow 6 _).const_mul 8)).congr_deriv (by ring)
    exact (hasDerivAt_id' (1 / 2 : ℝ)).fun_mul hpoly
  have hdD : HasDerivAt (fun x : ℝ ↦ (1 + 2 * x ^ 2) * pseudoDenom (3 / 2) (1 / 2) x)
      ((4 * (1 / 2)) * pseudoDenom (3 / 2) (1 / 2) (1 / 2) +
        (1 + 2 * (1 / 2) ^ 2) * (26 * (1 / 2) + 24 * (1 / 2) ^ 5 -
          ((3 / 2) ^ 2 - (1 / 2) ^ 2) * (8 * (1 / 2) * (1 + 2 * (1 / 2) ^ 2)))) (1 / 2) := by
    have hq : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x ^ 2) (4 * (1 / 2)) (1 / 2) :=
      (((hasDerivAt_pow 2 (1 / 2 : ℝ)).const_mul 2).const_add 1).congr_deriv (by ring)
    have hden : HasDerivAt (pseudoDenom (3 / 2) (1 / 2))
        (26 * (1 / 2) + 24 * (1 / 2) ^ 5 -
          ((3 / 2) ^ 2 - (1 / 2) ^ 2) * (8 * (1 / 2) * (1 + 2 * (1 / 2) ^ 2))) (1 / 2) := by
      rw [show pseudoDenom (3 / 2) (1 / 2) = fun x : ℝ ↦ -9 + 13 * x ^ 2 + 4 * x ^ 6 -
          ((3 / 2) ^ 2 - (1 / 2) ^ 2) * (1 + 2 * x ^ 2) ^ 2 from funext (pseudoDenom_eq _ _)]
      exact ((((hasDerivAt_const (1 / 2 : ℝ) (-9)).fun_add
        ((hasDerivAt_pow 2 _).const_mul 13)).fun_add
        ((hasDerivAt_pow 6 _).const_mul 4)).fun_sub
        ((hq.fun_pow 2).const_mul ((3 / 2) ^ 2 - (1 / 2) ^ 2))).congr_deriv (by ring)
    exact hq.fun_mul hden
  have hU_fn : pseudoTensor 1 (3 / 2) (1 / 2) = fun x : ℝ ↦ (1 : ℝ) / x +
      x * (49 - 26 * x ^ 2 + 12 * x ^ 4 + 8 * x ^ 6) /
        ((1 + 2 * x ^ 2) * pseudoDenom (3 / 2) (1 / 2) x) :=
    funext fun x ↦ pseudoTensor_apply 1 (3 / 2) (1 / 2) x
  have hinv : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) / x) (-1 / (1 / 2 : ℝ) ^ 2) (1 / 2) := by
    simpa only [one_div, neg_div] using hasDerivAt_inv (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hdU := (hinv.fun_add (hdN.fun_div hdD (mul_ne_zero (by norm_num) hD_half))).deriv
  rw [← hU_fn] at hdU
  have hdV := deriv_pseudoPotential (E := (3 / 2 : ℝ)) (M := (1 / 2 : ℝ)) (by norm_num) (1 / 2)
  obtain ⟨hdF_eq, hd2_F⟩ := hasDerivAt_nogauge_exp_poly_second
  have hP3_half : (Polynomial.exceptionalHermitePolyR [1, 1] 3).eval (1 / 2) = 112 := by
    rw [Polynomial.exceptionalHermitePolyR_def, Polynomial.exceptionalHermitePoly_one_one_three]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_pow,
      Polynomial.map_X, eval_add, eval_mul, eval_ofNat, eval_pow, eval_X]
    norm_num
  intro hzero
  have hdiv : pseudoSymmUpperOp 1 (1 / 2) (3 / 2) (pseudoPotential (3 / 2) (1 / 2))
        (pseudoTensor 1 (3 / 2) (1 / 2))
        (fun r ↦ Real.exp (-r ^ 2 / 2) / (4 * (1 + 2 * r ^ 2)) *
          (Polynomial.exceptionalHermitePolyR [1, 1] 3).eval r) (1 / 2) /
      Real.exp (-(1 / 2 : ℝ) ^ 2 / 2) = 0 := by rw [hzero, zero_div]
  rw [pseudoSymmUpperOp_apply, nogauge_exp_poly_eq, hdF_eq, hd2_F.deriv, hdV, hdU,
    hP3_half] at hdiv
  simp only [pseudoPotential_apply, pseudoTensor_apply, pseudoDenom_eq,
    nogaugeRat, nogaugeRat1] at hdiv
  have hexp_ne : Real.exp (-(1 / 2 : ℝ) ^ 2 / 2) ≠ 0 := Real.exp_ne_zero _
  field_simp [hexp_ne] at hdiv; norm_num at hdiv

/-! ## 6. Spin Upper Potential `(20)` Denominator Exponents -/

/-- Literal spin-symmetry upper effective potential from `(20)`, with `1 + 2 r^2` to the first
power in the third term's denominator base. -/
noncomputable def spinUpperPotLiteral (E M r : ℝ) : ℝ :=
  -1 + r ^ 2 + 8 * (-1 + 2 * r ^ 2) / (1 + 2 * r ^ 2) ^ 2 +
    3 * (spinC1 E M + spinC2 E M * r ^ 2 + spinC3 E M * r ^ 4) /
      (-9 + 13 * r ^ 2 + 4 * r ^ 6 - (E ^ 2 - M ^ 2) * (1 + 2 * r ^ 2)) ^ 2 +
    2 * (-83 + 6 * (E ^ 4 + M ^ 4) + 10 * r ^ 2 + 4 * r ^ 4 - 6 * M ^ 2 * (r ^ 2 + 3) +
      6 * E ^ 2 * (3 - 2 * M ^ 2 + r ^ 2)) /
      (-9 + 13 * r ^ 2 + 4 * r ^ 6 - (E ^ 2 - M ^ 2) * (1 + 2 * r ^ 2) ^ 2) ^ 2
/-- Unapplied definitional equality for `spinUpperPotLiteral`. -/
theorem spinUpperPotLiteral_def (E M : ℝ) :
    spinUpperPotLiteral E M = fun r ↦
      -1 + r ^ 2 + 8 * (-1 + 2 * r ^ 2) / (1 + 2 * r ^ 2) ^ 2 +
        3 * (spinC1 E M + spinC2 E M * r ^ 2 + spinC3 E M * r ^ 4) /
          (-9 + 13 * r ^ 2 + 4 * r ^ 6 - (E ^ 2 - M ^ 2) * (1 + 2 * r ^ 2)) ^ 2 +
        2 * (-83 + 6 * (E ^ 4 + M ^ 4) + 10 * r ^ 2 + 4 * r ^ 4 - 6 * M ^ 2 * (r ^ 2 + 3) +
          6 * E ^ 2 * (3 - 2 * M ^ 2 + r ^ 2)) /
          (-9 + 13 * r ^ 2 + 4 * r ^ 6 - (E ^ 2 - M ^ 2) * (1 + 2 * r ^ 2) ^ 2) ^ 2 := by rfl
/-- Evaluation lemma for `spinUpperPotLiteral`. -/
@[simp, grind =]
theorem spinUpperPotLiteral_apply (E M r : ℝ) :
    spinUpperPotLiteral E M r =
      -1 + r ^ 2 + 8 * (-1 + 2 * r ^ 2) / (1 + 2 * r ^ 2) ^ 2 +
        3 * (spinC1 E M + spinC2 E M * r ^ 2 + spinC3 E M * r ^ 4) /
          (-9 + 13 * r ^ 2 + 4 * r ^ 6 - (E ^ 2 - M ^ 2) * (1 + 2 * r ^ 2)) ^ 2 +
        2 * (-83 + 6 * (E ^ 4 + M ^ 4) + 10 * r ^ 2 + 4 * r ^ 4 - 6 * M ^ 2 * (r ^ 2 + 3) +
          6 * E ^ 2 * (3 - 2 * M ^ 2 + r ^ 2)) /
          (-9 + 13 * r ^ 2 + 4 * r ^ 6 - (E ^ 2 - M ^ 2) * (1 + 2 * r ^ 2) ^ 2) ^ 2 := by rfl

/-- Counterexample to `(20)`: at `E = 2, M = 1, k = 1, r = 1`, `spinUpperPotLiteral` differs
from the exact `(0010)` effective potential by `810120 / 361 ≠ 0`, so the literal `(20)` operator
disagrees with `spinSymmUpperOp` on `F = 1`. -/
theorem spinUpper_literal_20_counterexample :
    (-deriv (deriv (fun _ : ℝ ↦ 1)) 1 + spinUpperPotLiteral 2 1 1 * 1 - (2 ^ 2 - 1 ^ 2) * 1) ≠
      spinSymmUpperOp 1 1 2 (spinPotential 2 1) (spinTensor 1 2 1) (fun _ ↦ 1) 1 := by
  have hden : spinDenom 2 1 1 ≠ 0 := by rw [spinDenom_eq]; norm_num
  rw [spinSymmUpperOp_spinPotential_eq _ one_ne_zero (by norm_num) hden]
  have hd1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = 0 := funext fun x ↦ deriv_const x (1 : ℝ)
  have hd2 : deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) 1 = 0 := by rw [hd1]; exact deriv_const 1 0
  rw [hd2, spinUpperPotLiteral_apply, spinUpperPot_apply, spinC1_def, spinC2_def, spinC3_def,
    spinDenom_eq]
  norm_num

/-! ## 7. Pseudospin `(23)`, Gauge `h(r)`, and `(V2)` vs `(U2)` -/

/-- Literal pseudospin coefficient `\bar{h}(r)` from `(23)`, omitting `-(E^2 - M^2)`. -/
noncomputable def pseudospinBarHLiteral (E M k : ℝ) (V U : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(k * (k + 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E - M) * V r + deriv U r +
    2 * (-k + r * U r) * deriv V r / (r * (E + M - 2 * V r)))
/-- Unapplied definitional equality for `pseudospinBarHLiteral`. -/
theorem pseudospinBarHLiteral_def (E M k : ℝ) (V U : ℝ → ℝ) :
    pseudospinBarHLiteral E M k V U = fun r ↦
      -(k * (k + 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E - M) * V r + deriv U r +
        2 * (-k + r * U r) * deriv V r / (r * (E + M - 2 * V r))) := by rfl
/-- Evaluation lemma for `pseudospinBarHLiteral`. -/
@[simp, grind =]
theorem pseudospinBarHLiteral_apply (E M k : ℝ) (V U : ℝ → ℝ) (r : ℝ) :
    pseudospinBarHLiteral E M k V U r =
      -(k * (k + 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E - M) * V r + deriv U r +
        2 * (-k + r * U r) * deriv V r / (r * (E + M - 2 * V r))) := by rfl

/-- Literal pseudospin gauge coefficient `h(r)`, omitting `-(E^2 - M^2)` and
`-2 μ(r) V'(r) / (E + M - 2 V(r))`. -/
noncomputable def pseudospinGaugeHLiteral (E M k : ℝ) (V U μ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(k * (k + 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E - M) * V r + deriv U r +
    2 * (-k + r * U r) * deriv V r / (r * (E + M - 2 * V r)) - μ r ^ 2 - deriv μ r)
/-- Unapplied definitional equality for `pseudospinGaugeHLiteral`. -/
theorem pseudospinGaugeHLiteral_def (E M k : ℝ) (V U μ : ℝ → ℝ) :
    pseudospinGaugeHLiteral E M k V U μ = fun r ↦
      -(k * (k + 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E - M) * V r + deriv U r +
        2 * (-k + r * U r) * deriv V r / (r * (E + M - 2 * V r)) - μ r ^ 2 - deriv μ r) := by rfl
/-- Evaluation lemma for `pseudospinGaugeHLiteral`. -/
@[simp, grind =]
theorem pseudospinGaugeHLiteral_apply (E M k : ℝ) (V U μ : ℝ → ℝ) (r : ℝ) :
    pseudospinGaugeHLiteral E M k V U μ r =
      -(k * (k + 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E - M) * V r + deriv U r +
        2 * (-k + r * U r) * deriv V r / (r * (E + M - 2 * V r)) - μ r ^ 2 - deriv μ r) := by rfl

/-- Difference between `pseudospinBarHLiteral` and the exact `pseudospinBarH`. -/
theorem pseudospinBarHLiteral_sub_pseudospinBarH (E M k : ℝ) (V U : ℝ → ℝ) (r : ℝ) :
    pseudospinBarHLiteral E M k V U r - pseudospinBarH E M k V U r = -(E ^ 2 - M ^ 2) := by
  simp only [pseudospinBarHLiteral_apply, pseudospinBarH_apply]; ring

/-- Difference between `pseudospinGaugeHLiteral` and the exact `pseudospinGaugeH`. -/
theorem pseudospinGaugeHLiteral_sub_pseudospinGaugeH (E M k : ℝ) (V U μ : ℝ → ℝ) (r : ℝ) :
    pseudospinGaugeHLiteral E M k V U μ r - pseudospinGaugeH E M k V U μ r =
      -(E ^ 2 - M ^ 2) - 2 * μ r * deriv V r / (E + M - 2 * V r) := by
  simp only [pseudospinGaugeHLiteral_apply, pseudospinGaugeH_apply]; ring

/-- Counterexample showing that the literal pseudospin gauge formulas `(23)` and unnumbered `h(r)`
fail the exponential gauge transformation at `E = 2, M = 1, k = 0, V = id, U = 0, μ = 1,
M_fn(t) = t - 1, F₁ = 1, F(t) = exp(t - 1)` at `r = 1` (with `F(1) = 1`). -/
theorem expGauge_pseudospin_literal_counterexample :
    let F : ℝ → ℝ := fun t ↦ Real.exp (t - 1)
    let M_fn : ℝ → ℝ := fun t ↦ t - 1
    (∀ t : ℝ, HasDerivAt M_fn (1 : ℝ) t ∧ F t = Real.exp (M_fn t) * (1 : ℝ → ℝ) t) ∧
      F 1 = 1 ∧
      ODE.secondOrderLinearOp 1 (pseudospinBarG 2 1 id) (pseudospinBarH 2 1 0 id 0) F 1 ≠
        Real.exp (M_fn 1) * ODE.secondOrderLinearOp 1 (pseudospinGaugeG 2 1 id 1)
          (pseudospinGaugeHLiteral 2 1 0 id 0 1) 1 1 ∧
      ODE.secondOrderLinearOp 1 (pseudospinBarG 2 1 id) (pseudospinBarHLiteral 2 1 0 id 0) F 1 ≠
        Real.exp (M_fn 1) * ODE.secondOrderLinearOp 1 (pseudospinGaugeG 2 1 id 1)
          (pseudospinGaugeHLiteral 2 1 0 id 0 1) 1 1 := by
  dsimp only
  have hF1 : deriv (fun t : ℝ ↦ Real.exp (t - 1)) = fun t ↦ Real.exp (t - 1) :=
    funext fun t ↦ by rw [((hasDerivAt_id' t).sub_const 1).exp.deriv, mul_one]
  have hd1 : deriv (1 : ℝ → ℝ) = 0 := funext fun x ↦ deriv_const x (1 : ℝ)
  have hdid : deriv (id : ℝ → ℝ) 1 = 1 := congrFun deriv_id'' 1
  have hd0 : deriv (0 : ℝ → ℝ) 1 = 0 := deriv_const 1 (0 : ℝ)
  refine ⟨fun t ↦ ⟨(hasDerivAt_id' t).sub_const 1, by simp⟩, by simp, ?_, ?_⟩
  · simp only [secondOrderLinearOp_one_apply, pseudospinBarG_apply, pseudospinBarH_apply,
      pseudospinGaugeG_apply, pseudospinGaugeHLiteral_apply, hF1, hd1, hdid, hd0, id_eq,
      Pi.zero_apply, Pi.one_apply, sub_self, Real.exp_zero]; norm_num
  · simp only [secondOrderLinearOp_one_apply, pseudospinBarG_apply, pseudospinBarHLiteral_apply,
      pseudospinGaugeG_apply, pseudospinGaugeHLiteral_apply, hF1, hd1, hdid, hd0, id_eq,
      Pi.zero_apply, Pi.one_apply, sub_self, Real.exp_zero]; norm_num

/-- Literal pseudospin potential `(V2)` with `(1 + 2 r^2)` in the denominator instead of
`(1 + 2 r^2)^2`. -/
noncomputable def pseudoPotentialLiteral (E M r : ℝ) : ℝ :=
  (-9 + 13 * r ^ 2 + 4 * r ^ 6) / (2 * (E - M) * (1 + 2 * r ^ 2))
/-- Unapplied definitional equality for `pseudoPotentialLiteral`. -/
theorem pseudoPotentialLiteral_def (E M : ℝ) :
    pseudoPotentialLiteral E M = fun r ↦
      (-9 + 13 * r ^ 2 + 4 * r ^ 6) / (2 * (E - M) * (1 + 2 * r ^ 2)) := by rfl
/-- Evaluation lemma for `pseudoPotentialLiteral`. -/
@[simp, grind =]
theorem pseudoPotentialLiteral_apply (E M r : ℝ) :
    pseudoPotentialLiteral E M r =
      (-9 + 13 * r ^ 2 + 4 * r ^ 6) / (2 * (E - M) * (1 + 2 * r ^ 2)) := by rfl

/-- Counterexample to literal `(V2)`: at `E = 3/2, M = 1/2, k = 1, r = 1`, substituting
`pseudoPotentialLiteral` into `k / r - V'(r) / (E + M - 2 V(r))` differs from `pseudoTensor`
(Eq. `(U2)`) by `169 / 15 ≠ 0`. -/
theorem pseudospin_literal_V2_counterexample :
    let E : ℝ := 3 / 2
    let M : ℝ := 1 / 2
    let k : ℝ := 1
    let r : ℝ := 1
    k / r - deriv (pseudoPotentialLiteral E M) r / (E + M - 2 * pseudoPotentialLiteral E M r) ≠
      pseudoTensor k E M r := by
  dsimp only
  have hfn : pseudoPotentialLiteral (3 / 2) (1 / 2) =
      fun x : ℝ ↦ (-9 + 13 * x ^ 2 + 4 * x ^ 6) / (2 * (1 + 2 * x ^ 2)) := by
    ext x; rw [pseudoPotentialLiteral_apply]; norm_num
  have hnum : HasDerivAt (fun x : ℝ ↦ -9 + 13 * x ^ 2 + 4 * x ^ 6) 50 1 :=
    ((((hasDerivAt_pow 2 (1 : ℝ)).const_mul 13).const_add (-9)).fun_add
      ((hasDerivAt_pow 6 (1 : ℝ)).const_mul 4)).congr_deriv (by norm_num)
  have hden : HasDerivAt (fun x : ℝ ↦ 2 * (1 + 2 * x ^ 2)) 8 1 := by
    have hq : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x ^ 2) 4 1 :=
      (((hasDerivAt_pow 2 (1 : ℝ)).const_mul 2).const_add 1).congr_deriv (by norm_num)
    exact (hq.const_mul 2).congr_deriv (by norm_num)
  have hd : deriv (pseudoPotentialLiteral (3 / 2) (1 / 2)) 1 = 59 / 9 := by
    rw [hfn, (hnum.fun_div hden (by norm_num)).deriv]; norm_num
  rw [hd, pseudoPotentialLiteral_apply, pseudoTensor_apply, pseudoDenom_eq]; norm_num

/-! ## 8. Energy Formula `(17)` (`L227–230`): `m = 2` and Reality Guard -/

private lemma denom_five_half_one_half_neg {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    spinDenom (5 / 2) (1 / 2) t < 0 := by
  rw [spinDenom_eq]
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht.1
  have ht2_lt : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have ht4 : 0 ≤ t ^ 4 := by positivity
  have ht6 : t ^ 6 < 1 := by nlinarith [ht.1, ht.2, ht2_lt, ht4]
  nlinarith

/-- Counterexample refuting Eq. `(17)`'s claim *"where `m` may take any integer value"* in the
spin-symmetric case: taking `E = 5/2, M = 1/2, n = 3, m = 0, α = 1, k = 1` satisfies
`E^2 - M^2 = 2 * α^2 * (n - m)` and `spinDenom (5/2) (1/2) (1/2) ≠ 0`, yet `(170)` fails `(2)` at
`r = 1/2` (nonzero residual proportional to `4 * P₃(1/2) = 448`). -/
theorem eq17_spin_m_ne_two_counterexample :
    ((5 / 2 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2 = 2 * (1 : ℝ) ^ 2 * ((3 : ℝ) - (0 : ℤ))) ∧
      spinDenom (5 / 2) (1 / 2) (1 / 2) ≠ 0 ∧
      spinSymmLowerOp 1 (1 / 2) (5 / 2) (spinPotential (5 / 2) (1 / 2))
        (spinTensor 1 (5 / 2) (1 / 2)) (spinLowerWave 1 (5 / 2) (1 / 2) 3) (1 / 2) ≠ 0 := by
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hden_half : spinDenom (5 / 2) (1 / 2) (1 / 2) ≠ 0 :=
    (denom_five_half_one_half_neg hmem).ne
  refine ⟨by norm_num, hden_half, ?_⟩
  let V := spinPotential (5 / 2) (1 / 2)
  let U := spinTensor 1 (5 / 2) (1 / 2)
  let μ := spinMu (5 / 2) (1 / 2)
  let R : ℝ → ℝ := fun t ↦ -t * (49 - 26 * t ^ 2 + 12 * t ^ 4 + 8 * t ^ 6) /
    ((1 + 2 * t ^ 2) * spinDenom (5 / 2) (1 / 2) t)
  let μ₀ : ℝ → ℝ := fun t ↦ -(t + 4 * t / (1 + 2 * t ^ 2))
  let Mfn : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * Real.log (5 / 2 - 1 / 2 - 2 * V t) - t ^ 2 / 2 - Real.log (1 + 2 * t ^ 2)
  let P3 : ℝ → ℝ := fun t ↦ (Polynomial.exceptionalHermitePolyR [1, 1] 3).eval t
  have hD_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < 5 / 2 - 1 / 2 - 2 * V t := fun t ht ↦ by
    change 0 < (5 / 2 : ℝ) - 1 / 2 - 2 * spinPotential (5 / 2) (1 / 2) t
    rw [sub_two_mul_spinPotential (by norm_num)]
    have hneg := denom_five_half_one_half_neg ht
    exact div_pos (neg_pos.mpr hneg) (by positivity)
  have hM : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Mfn (μ t) t := fun t ht ↦ by
    have hVt := hasDerivAt_spinPotential (E := (5 / 2 : ℝ)) (M := (1 / 2 : ℝ)) (by norm_num) t
    have h1 : 1 + 2 * t ^ 2 ≠ 0 := by positivity
    have hDt : HasDerivAt (fun s ↦ 5 / 2 - 1 / 2 - 2 * V s) (-2 * deriv V t) t :=
      ((hasDerivAt_const t (5 / 2 - 1 / 2 : ℝ)).fun_sub (hVt.const_mul 2)).congr_deriv
        (by rw [hVt.deriv]; ring)
    have hlog1 := ((hDt.log (hD_pos t ht).ne').const_mul (1 / 2 : ℝ))
    have hsq := ((hasDerivAt_id' t).fun_pow 2).div_const 2
    have hlog2 := ((hasDerivAt_const t (1 : ℝ)).fun_add
      (((hasDerivAt_id' t).fun_pow 2).const_mul 2)).log h1
    refine ((hlog1.fun_sub hsq).fun_sub hlog2).congr_deriv ?_
    have hDne : 5 / 2 - 1 / 2 - 2 * V t ≠ 0 := (hD_pos t ht).ne'
    simp only [μ, spinMu_apply]; field_simp [hDne, h1]; ring
  have hG : ∀ t ∈ Set.Ioo (0 : ℝ) 1, spinLowerWave 1 (5 / 2) (1 / 2) 3 t =
      Real.exp (Mfn t) * P3 t := fun t ht ↦ by
    have h1_pos : 0 < 1 + 2 * t ^ 2 := by positivity
    have hDp := hD_pos t ht
    have hexp_sqrt : Real.exp ((1 / 2 : ℝ) * Real.log (5 / 2 - 1 / 2 - 2 * V t)) =
        Real.sqrt |5 / 2 - 1 / 2 - 2 * V t| := by
      rw [abs_of_pos hDp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hDp, mul_comm]
    simp only [Mfn, Real.exp_sub, Real.exp_log h1_pos, hexp_sqrt, spinLowerWave_apply,
      spinLowerWaveScaled_apply, spinPotentialScaled_one, one_mul]
    rw [show (-t ^ 2 / 2 : ℝ) = -(t ^ 2 / 2) by ring, Real.exp_neg]
    simp only [P3, V]; ring
  have hμ_ev : μ =ᶠ[𝓝 (1 / 2 : ℝ)] fun t ↦ μ₀ t - R t := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
    simp only [μ, μ₀, R, spinMu_apply]
    rw [(hasDerivAt_spinPotential (E := (5 / 2 : ℝ)) (M := (1 / 2 : ℝ)) (by norm_num) t).deriv,
      sub_two_mul_spinPotential (E := (5 / 2 : ℝ)) (M := (1 / 2 : ℝ)) (by norm_num)]
    have h1 : 1 + 2 * t ^ 2 ≠ 0 := by positivity
    have hdt : spinDenom (5 / 2) (1 / 2) t ≠ 0 := (denom_five_half_one_half_neg ht).ne
    field_simp [h1, hdt]
  have hμ_cd : ContDiffAt ℝ 1 μ (1 / 2) := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ hμ_ev
    have h1 : 1 + 2 * (1 / 2 : ℝ) ^ 2 ≠ 0 := by positivity
    have hlin : ContDiffAt ℝ 1 (fun t : ℝ ↦ 4 * t) (1 / 2) := by fun_prop
    have hq : ContDiffAt ℝ 1 (fun t : ℝ ↦ 1 + 2 * t ^ 2) (1 / 2) := by fun_prop
    have hμ₀_cd : ContDiffAt ℝ 1 μ₀ (1 / 2) := (contDiffAt_id.add (hlin.div hq h1)).neg
    have hnumR : ContDiffAt ℝ 1 (fun t : ℝ ↦ -t * (49 - 26 * t ^ 2 + 12 * t ^ 4 + 8 * t ^ 6))
        (1 / 2) := by fun_prop
    have hds : ContDiffAt ℝ 1 (spinDenom (5 / 2) (1 / 2)) (1 / 2) := by
      rw [spinDenom_def, spinDenomScaled_def]; fun_prop
    exact hμ₀_cd.sub (hnumR.div (hq.mul hds) (mul_ne_zero h1 hden_half))
  have hP3_cd : ContDiffAt ℝ 2 P3 (1 / 2) := by
    have hp : P3 = fun t ↦ 128 * t ^ 3 + 192 * t := funext fun t ↦ by
      rw [show P3 t = (Polynomial.exceptionalHermitePolyR [1, 1] 3).eval t from rfl,
        Polynomial.exceptionalHermitePolyR_def, Polynomial.exceptionalHermitePoly_one_one_three]
      simp [Polynomial.map_ofNat]
    rw [hp]; fun_prop
  have hgauge := secondOrderLinearOp_spinGauge (E := (5 / 2 : ℝ)) (mass := (1 / 2 : ℝ)) (k := 1)
    (M := Mfn) (μ := μ) (V := V) (U := U) (G := spinLowerWave 1 (5 / 2) (1 / 2) 3) (G1 := P3)
    isOpen_Ioo hmem hM hG hμ_cd hP3_cd
  have hg_eq : spinGaugeG (5 / 2) (1 / 2) V μ (1 / 2) =
      exceptionalHermiteG hermiteWronskianOneOne (1 / 2) :=
    spinGaugeG_eq_exceptionalHermite (5 / 2) (1 / 2) (1 / 2)
  have hh5 := spinGaugeH_eq_exceptionalHermite (k := 1) (E := (5 / 2 : ℝ)) (M := (1 / 2 : ℝ))
    (r := 1 / 2) (n := 5) (by norm_num) (by norm_num) hden_half (by norm_num)
  have hh_eq : spinGaugeH (5 / 2) (1 / 2) 1 V U μ (1 / 2) =
      exceptionalHermiteH hermiteWronskianOneOne 3 2 (1 / 2) + 4 := by
    dsimp only [V, U, μ]
    rw [hh5, exceptionalHermiteH_apply, exceptionalHermiteH_apply]
    push_cast; ring
  have hP3_val : P3 (1 / 2) = 112 := by
    simp only [P3, Polynomial.exceptionalHermitePolyR_def,
      Polynomial.exceptionalHermitePoly_one_one_three, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_ofNat, Polynomial.map_pow, Polynomial.map_X, eval_add, eval_mul, eval_ofNat,
      eval_pow, eval_X]
    norm_num
  have hode := exceptionalHermitePolyR_one_one_solve_ode 3 (1 / 2)
  rw [secondOrderLinearOp_one_apply] at hode
  have hL : ODE.secondOrderLinearOp 1 (spinGaugeG (5 / 2) (1 / 2) V μ)
      (spinGaugeH (5 / 2) (1 / 2) 1 V U μ) P3 (1 / 2) = 448 := by
    rw [secondOrderLinearOp_one_apply, hg_eq, hh_eq]
    linear_combination hode + 4 * hP3_val
  have hneg : spinSymmLowerOp 1 (1 / 2) (5 / 2) V U (spinLowerWave 1 (5 / 2) (1 / 2) 3) (1 / 2) =
      -ODE.secondOrderLinearOp 1 (spinBarG (5 / 2) (1 / 2) V) (spinBarH (5 / 2) (1 / 2) 1 V U)
        (spinLowerWave 1 (5 / 2) (1 / 2) 3) (1 / 2) := by
    simp only [spinSymmLowerOp_apply, secondOrderLinearOp_one_apply, spinBarG_apply,
      spinBarH_apply]; ring
  rw [hneg, hgauge, hL]
  exact neg_ne_zero.mpr (mul_ne_zero (Real.exp_ne_zero _) (by norm_num))

/-- Counterexample refuting Eq. `(17)`'s claim *"where `m` may take any integer value"* in the
pseudospin-symmetric case: taking `E = 5/2, M = 1/2, n = 3, m = 0, α = 1, k = 1` satisfies
`E^2 - M^2 = 2 * α^2 * (n - m)` and `pseudoDenom (5/2) (1/2) (1/2) ≠ 0`, yet `(F)` fails `(2s)`
at `r = 1/2` (nonzero residual proportional to `4 * P₃(1/2) = 448`). -/
theorem eq17_pseudo_m_ne_two_counterexample :
    ((5 / 2 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2 = 2 * (1 : ℝ) ^ 2 * ((3 : ℝ) - (0 : ℤ))) ∧
      pseudoDenom (5 / 2) (1 / 2) (1 / 2) ≠ 0 ∧
      pseudoSymmUpperOp 1 (1 / 2) (5 / 2) (pseudoPotential (5 / 2) (1 / 2))
        (pseudoTensor 1 (5 / 2) (1 / 2)) (pseudoUpperWave 1 (5 / 2) (1 / 2) 3) (1 / 2) ≠ 0 := by
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hden_half : pseudoDenom (5 / 2) (1 / 2) (1 / 2) ≠ 0 := by
    rw [pseudoDenom_eq, ← spinDenom_eq]
    exact (denom_five_half_one_half_neg hmem).ne
  refine ⟨by norm_num, hden_half, ?_⟩
  let V := pseudoPotential (5 / 2) (1 / 2)
  let U := pseudoTensor 1 (5 / 2) (1 / 2)
  let μ := pseudoMu (5 / 2) (1 / 2)
  let W : ℝ → ℝ := fun t ↦ t * (49 - 26 * t ^ 2 + 12 * t ^ 4 + 8 * t ^ 6) /
    ((1 + 2 * t ^ 2) * pseudoDenom (5 / 2) (1 / 2) t)
  let μ₀ : ℝ → ℝ := fun t ↦ -(t + 4 * t / (1 + 2 * t ^ 2))
  let Mfn : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * Real.log (5 / 2 + 1 / 2 - 2 * V t) - t ^ 2 / 2 - Real.log (1 + 2 * t ^ 2)
  let P3 : ℝ → ℝ := fun t ↦ (Polynomial.exceptionalHermitePolyR [1, 1] 3).eval t
  have hden_neg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, pseudoDenom (5 / 2) (1 / 2) t < 0 := fun t ht ↦ by
    rw [pseudoDenom_eq, ← spinDenom_eq]; exact denom_five_half_one_half_neg ht
  have hD_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < 5 / 2 + 1 / 2 - 2 * V t := fun t ht ↦ by
    change 0 < (5 / 2 : ℝ) + 1 / 2 - 2 * pseudoPotential (5 / 2) (1 / 2) t
    rw [add_sub_two_mul_pseudoPotential (by norm_num)]
    exact div_pos (neg_pos.mpr (hden_neg t ht)) (by positivity)
  have hM : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Mfn (μ t) t := fun t ht ↦ by
    have hVt := hasDerivAt_pseudoPotential (E := (5 / 2 : ℝ)) (M := (1 / 2 : ℝ)) (by norm_num) t
    have h1 : 1 + 2 * t ^ 2 ≠ 0 := by positivity
    have hDt : HasDerivAt (fun s ↦ 5 / 2 + 1 / 2 - 2 * V s) (-2 * deriv V t) t :=
      ((hasDerivAt_const t (5 / 2 + 1 / 2 : ℝ)).fun_sub (hVt.const_mul 2)).congr_deriv
        (by rw [hVt.deriv]; ring)
    have hlog1 := ((hDt.log (hD_pos t ht).ne').const_mul (1 / 2 : ℝ))
    have hsq := ((hasDerivAt_id' t).fun_pow 2).div_const 2
    have hlog2 := ((hasDerivAt_const t (1 : ℝ)).fun_add
      (((hasDerivAt_id' t).fun_pow 2).const_mul 2)).log h1
    refine ((hlog1.fun_sub hsq).fun_sub hlog2).congr_deriv ?_
    have hDne : 5 / 2 + 1 / 2 - 2 * V t ≠ 0 := (hD_pos t ht).ne'
    simp only [μ, pseudoMu_apply]; field_simp [hDne, h1]; ring
  have hF : ∀ t ∈ Set.Ioo (0 : ℝ) 1, pseudoUpperWave 1 (5 / 2) (1 / 2) 3 t =
      Real.exp (Mfn t) * P3 t := fun t ht ↦ by
    have h1_pos : 0 < 1 + 2 * t ^ 2 := by positivity
    have hDp := hD_pos t ht
    have hexp_sqrt : Real.exp ((1 / 2 : ℝ) * Real.log (5 / 2 + 1 / 2 - 2 * V t)) =
        Real.sqrt |5 / 2 + 1 / 2 - 2 * V t| := by
      rw [abs_of_pos hDp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hDp, mul_comm]
    simp only [Mfn, Real.exp_sub, Real.exp_log h1_pos, hexp_sqrt, pseudoUpperWave_apply,
      pseudoUpperWaveScaled_apply, pseudoPotentialScaled_one, one_mul]
    rw [show (-t ^ 2 / 2 : ℝ) = -(t ^ 2 / 2) by ring, Real.exp_neg]
    simp only [P3, V]; ring
  have hμ_ev : μ =ᶠ[𝓝 (1 / 2 : ℝ)] fun t ↦ μ₀ t + W t := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
    simp only [μ, μ₀, W, pseudoMu_apply]
    rw [deriv_pseudoPotential (E := (5 / 2 : ℝ)) (M := (1 / 2 : ℝ)) (by norm_num) t,
      add_sub_two_mul_pseudoPotential (E := (5 / 2 : ℝ)) (M := (1 / 2 : ℝ)) (by norm_num)]
    have h1 : 1 + 2 * t ^ 2 ≠ 0 := by positivity
    have hdt : pseudoDenom (5 / 2) (1 / 2) t ≠ 0 := (hden_neg t ht).ne
    field_simp [h1, hdt]; ring
  have hμ_cd : ContDiffAt ℝ 1 μ (1 / 2) := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ hμ_ev
    have h1 : 1 + 2 * (1 / 2 : ℝ) ^ 2 ≠ 0 := by positivity
    have hlin : ContDiffAt ℝ 1 (fun t : ℝ ↦ 4 * t) (1 / 2) := by fun_prop
    have hq : ContDiffAt ℝ 1 (fun t : ℝ ↦ 1 + 2 * t ^ 2) (1 / 2) := by fun_prop
    have hμ₀_cd : ContDiffAt ℝ 1 μ₀ (1 / 2) := (contDiffAt_id.add (hlin.div hq h1)).neg
    have hnumW : ContDiffAt ℝ 1 (fun t : ℝ ↦ t * (49 - 26 * t ^ 2 + 12 * t ^ 4 + 8 * t ^ 6))
        (1 / 2) := by fun_prop
    have hds : ContDiffAt ℝ 1 (pseudoDenom (5 / 2) (1 / 2)) (1 / 2) := by
      rw [pseudoDenom_def, pseudoDenomScaled_def]; fun_prop
    exact hμ₀_cd.add (hnumW.div (hq.mul hds) (mul_ne_zero h1 hden_half))
  have hP3_cd : ContDiffAt ℝ 2 P3 (1 / 2) := by
    have hp : P3 = fun t ↦ 128 * t ^ 3 + 192 * t := funext fun t ↦ by
      rw [show P3 t = (Polynomial.exceptionalHermitePolyR [1, 1] 3).eval t from rfl,
        Polynomial.exceptionalHermitePolyR_def, Polynomial.exceptionalHermitePoly_one_one_three]
      simp [Polynomial.map_ofNat]
    rw [hp]; fun_prop
  have hgauge := secondOrderLinearOp_pseudospinGauge (E := (5 / 2 : ℝ)) (mass := (1 / 2 : ℝ))
    (k := 1) (M := Mfn) (μ := μ) (V := V) (U := U) (F := pseudoUpperWave 1 (5 / 2) (1 / 2) 3)
    (F1 := P3) isOpen_Ioo hmem hM hF hμ_cd hP3_cd
  have hg_eq : pseudospinGaugeG (5 / 2) (1 / 2) V μ (1 / 2) =
      exceptionalHermiteG hermiteWronskianOneOne (1 / 2) :=
    pseudospinGaugeG_eq_exceptionalHermite (by norm_num) hden_half
  have hh5 := pseudospinGaugeH_eq_exceptionalHermite (E := (5 / 2 : ℝ)) (M := (1 / 2 : ℝ))
    (k := 1) (r := 1 / 2) (n := 5) (by norm_num) (by norm_num) hden_half (by norm_num)
  have hh_eq : pseudospinGaugeH (5 / 2) (1 / 2) 1 V U μ (1 / 2) =
      exceptionalHermiteH hermiteWronskianOneOne 3 2 (1 / 2) + 4 := by
    dsimp only [V, U, μ]
    rw [hh5, exceptionalHermiteH_apply, exceptionalHermiteH_apply]
    push_cast; ring
  have hP3_val : P3 (1 / 2) = 112 := by
    simp only [P3, Polynomial.exceptionalHermitePolyR_def,
      Polynomial.exceptionalHermitePoly_one_one_three, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_ofNat, Polynomial.map_pow, Polynomial.map_X, eval_add, eval_mul, eval_ofNat,
      eval_pow, eval_X]
    norm_num
  have hode := exceptionalHermitePolyR_one_one_solve_ode 3 (1 / 2)
  rw [secondOrderLinearOp_one_apply] at hode
  have hL : ODE.secondOrderLinearOp 1 (pseudospinGaugeG (5 / 2) (1 / 2) V μ)
      (pseudospinGaugeH (5 / 2) (1 / 2) 1 V U μ) P3 (1 / 2) = 448 := by
    rw [secondOrderLinearOp_one_apply, hg_eq, hh_eq]
    linear_combination hode + 4 * hP3_val
  have hneg : pseudoSymmUpperOp 1 (1 / 2) (5 / 2) V U
        (pseudoUpperWave 1 (5 / 2) (1 / 2) 3) (1 / 2) =
      -ODE.secondOrderLinearOp 1 (pseudospinBarG (5 / 2) (1 / 2) V)
        (pseudospinBarH (5 / 2) (1 / 2) 1 V U)
        (pseudoUpperWave 1 (5 / 2) (1 / 2) 3) (1 / 2) := by
    simp only [pseudoSymmUpperOp_apply, secondOrderLinearOp_one_apply, pseudospinBarG_apply,
      pseudospinBarH_apply]; ring
  rw [hneg, hgauge, hL]
  exact neg_ne_zero.mpr (mul_ne_zero (Real.exp_ne_zero _) (by norm_num))

/-- Counterexample showing Eq. `(17)`'s formula `E_n = ± √(M^2 + 2 α^2 (n - m))` produces
negative radicands for both `n = 0, m = 2` (ground state when `M^2 < 4 α^2`) and general
integer `m > n` (e.g. `n = 3, m = 5, M = 1, α = 1`). -/
theorem eq17_negative_radicand_counterexample :
    (1 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2 * ((0 : ℝ) - 2) < 0 ∧
      ¬ (∃ E : ℝ, E ^ 2 - (1 : ℝ) ^ 2 = 2 * (1 : ℝ) ^ 2 * ((0 : ℝ) - 2)) ∧
      (1 : ℝ) ^ 2 + 2 * (1 : ℝ) ^ 2 * ((3 : ℝ) - 5) < 0 ∧
      ¬ (∃ E : ℝ, E ^ 2 - (1 : ℝ) ^ 2 = 2 * (1 : ℝ) ^ 2 * ((3 : ℝ) - 5)) := by
  refine ⟨by norm_num, fun ⟨E, hE⟩ ↦ by nlinarith [sq_nonneg E],
    by norm_num, fun ⟨E, hE⟩ ↦ by nlinarith [sq_nonneg E]⟩

end Papers.arxiv_2107_13644

end
