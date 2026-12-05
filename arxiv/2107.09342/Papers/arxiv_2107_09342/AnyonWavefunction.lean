module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Majhi, Subir Ghosh, "Uncertainty
   Relations for the Relativistic Jackiw-Nair Anyon: A First Principles Derivation",
   arXiv:2107.09342 (v2), https://arxiv.org/abs/2107.09342, DOI:
   https://doi.org/10.1209/0295-5075/ad0670. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Relativistic Jackiw-Nair Anyon Wavefunction and `so(2,1)` Algebra

This module formalizes the relativistic `(2+1)`-dimensional spin-1 polarization vector `F^a(p)`,
the Pochhammer / Gamma negative-binomial summation identity and its first and second moment series,
the infinite-component free Jackiw-Nair anyon wavefunction `f_n^{a+}(p)` in
`lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 3)) 2`, and the discrete-series `so(2,1)` ladder operators
satisfying the Jackiw-Nair dynamical equation and subsidiary constraint (`arXiv:2107.09342v2`,
`EPL_clean.tex:99-142, 162-182`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_09342

open Complex Real

/-! ## Relativistic 2D Energy and Spin-1 Polarization Vector -/

/-- Relativistic energy `E = √(m² + px² + py²)` in `(2+1)` dimensions. -/
noncomputable def energy2D (m px py : ℝ) : ℝ := √(m ^ 2 + px ^ 2 + py ^ 2)

/-- Unapplied definitional equality for `energy2D`. -/
theorem energy2D_def :
    energy2D = fun m px py ↦ √(m ^ 2 + px ^ 2 + py ^ 2) := by
  ext m px py
  rw [energy2D]

/-- Evaluation formula for `energy2D`. -/
theorem energy2D_apply (m px py : ℝ) :
    energy2D m px py = √(m ^ 2 + px ^ 2 + py ^ 2) := by
  rw [energy2D]

/-- `energy2D m px py` is nonnegative. -/
theorem energy2D_nonneg (m px py : ℝ) : 0 ≤ energy2D m px py := by
  rw [energy2D_apply]
  exact Real.sqrt_nonneg _

/-- `energy2D m px py` is strictly positive when `0 < m`. -/
theorem energy2D_pos {m : ℝ} (hm : 0 < m) (px py : ℝ) : 0 < energy2D m px py := by
  rw [energy2D_apply]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Square of `energy2D m px py`. -/
theorem energy2D_sq (m px py : ℝ) :
    energy2D m px py ^ 2 = m ^ 2 + px ^ 2 + py ^ 2 := by
  rw [energy2D_apply]
  exact Real.sq_sqrt (by positivity)

/-- On-shell inequality `m ≤ E` for nonnegative mass `m`. -/
theorem le_energy2D {m : ℝ} (hm : 0 ≤ m) (px py : ℝ) : m ≤ energy2D m px py := by
  calc
    m = √(m ^ 2) := (Real.sqrt_sq hm).symm
    _ ≤ √(m ^ 2 + px ^ 2 + py ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg px, sq_nonneg py])
    _ = energy2D m px py := (energy2D_apply m px py).symm

/-- `E + m` is strictly positive when `0 < m`. -/
theorem energy2D_add_pos {m : ℝ} (hm : 0 < m) (px py : ℝ) :
    0 < energy2D m px py + m :=
  add_pos (energy2D_pos hm px py) hm

/-- Factorization `px² + py² = (E - m)(E + m)`. -/
theorem px_sq_add_py_sq_eq_energy2D_sub_mul_add (m px py : ℝ) :
    px ^ 2 + py ^ 2 = (energy2D m px py - m) * (energy2D m px py + m) := by
  have hsq := energy2D_sq m px py
  nlinarith

/-- Contravariant momentum three-vector `P^a = (E, px, py)` in `(2+1)` dimensions. -/
noncomputable def momentum3 (m px py : ℝ) : Fin 3 → ℂ :=
  ![(energy2D m px py : ℂ), (px : ℂ), (py : ℂ)]

/-- Unapplied definitional equality for `momentum3`. -/
theorem momentum3_def :
    momentum3 = fun m px py ↦ ![(energy2D m px py : ℂ), (px : ℂ), (py : ℂ)] := by
  funext m px py
  rw [momentum3]

@[simp] theorem momentum3_zero (m px py : ℝ) :
    momentum3 m px py 0 = (energy2D m px py : ℂ) := by
  rw [momentum3]; rfl

@[simp] theorem momentum3_one (m px py : ℝ) : momentum3 m px py 1 = (px : ℂ) := by
  rw [momentum3]; rfl

@[simp] theorem momentum3_two (m px py : ℝ) : momentum3 m px py 2 = (py : ℂ) := by
  rw [momentum3]; rfl

/-- Covariant momentum three-vector `P_a = η_{ab} P^b = (E, -px, -py)` for
`η = diag(1, -1, -1)`. -/
noncomputable def momentum3Down (m px py : ℝ) : Fin 3 → ℂ :=
  ![(energy2D m px py : ℂ), -(px : ℂ), -(py : ℂ)]

/-- Unapplied definitional equality for `momentum3Down`. -/
theorem momentum3Down_def :
    momentum3Down = fun m px py ↦ ![(energy2D m px py : ℂ), -(px : ℂ), -(py : ℂ)] := by
  funext m px py
  rw [momentum3Down]

@[simp] theorem momentum3Down_zero (m px py : ℝ) :
    momentum3Down m px py 0 = (energy2D m px py : ℂ) := by
  rw [momentum3Down]; rfl

@[simp] theorem momentum3Down_one (m px py : ℝ) :
    momentum3Down m px py 1 = -(px : ℂ) := by
  rw [momentum3Down]; rfl

@[simp] theorem momentum3Down_two (m px py : ℝ) :
    momentum3Down m px py 2 = -(py : ℂ) := by
  rw [momentum3Down]; rfl

/-- Lowering an index via `η = diag(1, -1, -1)`. -/
def lower3 (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![v 0, -v 1, -v 2]

/-- Unapplied definitional equality for `lower3`. -/
theorem lower3_def : lower3 = fun v ↦ ![v 0, -v 1, -v 2] := by
  funext v
  rw [lower3]

@[simp] theorem lower3_zero (v : Fin 3 → ℂ) : lower3 v 0 = v 0 := by
  rw [lower3]; rfl

@[simp] theorem lower3_one (v : Fin 3 → ℂ) : lower3 v 1 = -v 1 := by
  rw [lower3]; rfl

@[simp] theorem lower3_two (v : Fin 3 → ℂ) : lower3 v 2 = -v 2 := by
  rw [lower3]; rfl

/-- Totally antisymmetric Levi-Civita symbol `ε^{abc}` on `Fin 3` with `ε^{012} = 1`. -/
def leviCivita3 (a b c : Fin 3) : ℤ :=
  if (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (1, 2, 0) ∨ (a, b, c) = (2, 0, 1) then 1
  else if (a, b, c) = (0, 2, 1) ∨ (a, b, c) = (1, 0, 2) ∨ (a, b, c) = (2, 1, 0) then -1
  else 0

/-- Unapplied definitional equality for `leviCivita3`. -/
theorem leviCivita3_def :
    leviCivita3 = fun a b c : Fin 3 ↦
      if (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (1, 2, 0) ∨ (a, b, c) = (2, 0, 1) then 1
      else if (a, b, c) = (0, 2, 1) ∨ (a, b, c) = (1, 0, 2) ∨ (a, b, c) = (2, 1, 0) then -1
      else 0 := by
  funext a b c
  rw [leviCivita3]

/-- Evaluation formula for `leviCivita3`. -/
theorem leviCivita3_apply (a b c : Fin 3) :
    leviCivita3 a b c =
      if (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (1, 2, 0) ∨ (a, b, c) = (2, 0, 1) then 1
      else if (a, b, c) = (0, 2, 1) ∨ (a, b, c) = (1, 0, 2) ∨ (a, b, c) = (2, 1, 0) then -1
      else 0 := by
  rw [leviCivita3]

/-- Spin-1 polarization vector `F^a(p)` solving the `(2+1)`-dimensional Jackiw-Nair equation. -/
noncomputable def spinOneVector (m px py : ℝ) : Fin 3 → ℂ :=
  let E : ℂ := (energy2D m px py : ℂ)
  let mC : ℂ := (m : ℂ)
  let c : ℂ := ((px : ℂ) + I * (py : ℂ)) / (mC * (E + mC))
  ((mC / ((√2 : ℂ) * E)) • (![0, 1, I] + c • ![E + mC, (px : ℂ), (py : ℂ)]))

/-- Unapplied definitional equality for `spinOneVector`. -/
theorem spinOneVector_def :
    spinOneVector = fun m px py ↦
      let E : ℂ := (energy2D m px py : ℂ)
      let mC : ℂ := (m : ℂ)
      let c : ℂ := ((px : ℂ) + I * (py : ℂ)) / (mC * (E + mC))
      ((mC / ((√2 : ℂ) * E)) • (![0, 1, I] + c • ![E + mC, (px : ℂ), (py : ℂ)])) := by
  funext m px py
  rw [spinOneVector]

/-- Zeroth component of `spinOneVector` for positive mass `m > 0`. -/
@[simp]
theorem spinOneVector_apply_zero {m : ℝ} (hm : 0 < m) (px py : ℝ) :
    spinOneVector m px py 0 = ((px : ℂ) + I * (py : ℂ)) / ((√2 : ℂ) * energy2D m px py) := by
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hEadd : (energy2D m px py : ℂ) + m ≠ 0 := by
    exact_mod_cast (energy2D_add_pos hm px py).ne'
  rw [spinOneVector]
  simp only [Pi.smul_apply, Pi.add_apply, Matrix.cons_val_zero, smul_eq_mul, zero_add]
  field_simp

/-- First component of `spinOneVector` for positive mass `m > 0`. -/
@[simp]
theorem spinOneVector_apply_one {m : ℝ} (hm : 0 < m) (px py : ℝ) :
    spinOneVector m px py 1 =
      (((m : ℂ) + ((px : ℂ) + I * (py : ℂ)) * px / (energy2D m px py + m)) /
        ((√2 : ℂ) * energy2D m px py)) := by
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hEadd : (energy2D m px py : ℂ) + m ≠ 0 := by
    exact_mod_cast (energy2D_add_pos hm px py).ne'
  rw [spinOneVector]
  simp only [Pi.smul_apply, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
  field_simp

/-- Second component of `spinOneVector` for positive mass `m > 0`. -/
@[simp]
theorem spinOneVector_apply_two {m : ℝ} (hm : 0 < m) (px py : ℝ) :
    spinOneVector m px py 2 =
      ((I * m + ((px : ℂ) + I * (py : ℂ)) * py / (energy2D m px py + m)) /
        ((√2 : ℂ) * energy2D m px py)) := by
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hEadd : (energy2D m px py : ℂ) + m ≠ 0 := by
    exact_mod_cast (energy2D_add_pos hm px py).ne'
  rw [spinOneVector]
  simp only [Pi.smul_apply, Pi.add_apply, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, smul_eq_mul]
  field_simp

/-- Spin-1 Minkowski transversality `p_μ F^μ = 0`. -/
theorem spinOneVector_transverse {m : ℝ} (hm : 0 < m) (px py : ℝ) :
    (energy2D m px py : ℂ) * spinOneVector m px py 0 - (px : ℂ) * spinOneVector m px py 1 -
      (py : ℂ) * spinOneVector m px py 2 = 0 := by
  rw [spinOneVector_apply_zero hm, spinOneVector_apply_one hm, spinOneVector_apply_two hm]
  have hE0 : (energy2D m px py : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (energy2D_pos hm px py).ne'
  have hEadd : (energy2D m px py : ℂ) + m ≠ 0 := by
    exact_mod_cast (energy2D_add_pos hm px py).ne'
  have hsq : (px : ℂ) ^ 2 + (py : ℂ) ^ 2 = (energy2D m px py : ℂ) ^ 2 - (m : ℂ) ^ 2 := by
    exact_mod_cast
      (by linarith [energy2D_sq m px py] : px ^ 2 + py ^ 2 = energy2D m px py ^ 2 - m ^ 2)
  field_simp
  linear_combination -((px : ℂ) + I * (py : ℂ)) * hsq

/-- Spin-1 Jackiw-Nair momentum-space equation `i ε^{abc} p_b F_c + m F^a = 0`. -/
theorem spinOneVector_jackiwNair {m : ℝ} (hm : 0 < m) (px py : ℝ) (a : Fin 3) :
    I * ∑ b : Fin 3, ∑ c : Fin 3,
        (leviCivita3 a b c : ℂ) * momentum3Down m px py b * lower3 (spinOneVector m px py) c +
      (m : ℂ) * spinOneVector m px py a = 0 := by
  have hE0 : (energy2D m px py : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (energy2D_pos hm px py).ne'
  have hEadd : (energy2D m px py : ℂ) + m ≠ 0 := by
    exact_mod_cast (energy2D_add_pos hm px py).ne'
  have hsqR : px ^ 2 + py ^ 2 = energy2D m px py ^ 2 - m ^ 2 := by
    linarith [energy2D_sq m px py]
  fin_cases a
  · simp only [Fin.sum_univ_three, Fin.isValue, leviCivita3, momentum3Down_zero,
      momentum3Down_one, momentum3Down_two, lower3_zero, lower3_one, lower3_two]
    norm_num
    rw [spinOneVector_apply_zero hm, spinOneVector_apply_one hm, spinOneVector_apply_two hm]
    field_simp
    apply Complex.ext <;> simp <;> ring
  · simp only [Fin.sum_univ_three, Fin.isValue, leviCivita3, momentum3Down_zero,
      momentum3Down_one, momentum3Down_two, lower3_zero, lower3_one, lower3_two]
    norm_num
    rw [spinOneVector_apply_zero hm, spinOneVector_apply_one hm, spinOneVector_apply_two hm]
    field_simp
    apply Complex.ext <;> simp <;> nlinarith [hsqR]
  · simp only [Fin.sum_univ_three, Fin.isValue, leviCivita3, momentum3Down_zero,
      momentum3Down_one, momentum3Down_two, lower3_zero, lower3_one, lower3_two]
    norm_num
    rw [spinOneVector_apply_zero hm, spinOneVector_apply_one hm, spinOneVector_apply_two hm]
    field_simp
    apply Complex.ext <;> simp <;> nlinarith [hsqR]

private theorem normSq_sqrt2_mul_energy2D (m px py : ℝ) :
    Complex.normSq ((√2 : ℂ) * energy2D m px py) = 2 * energy2D m px py ^ 2 := by
  have heq : (√2 : ℂ) * energy2D m px py = ((√2 * energy2D m px py : ℝ) : ℂ) := by
    push_cast; rfl
  rw [heq, Complex.normSq_ofReal]
  calc
    √2 * energy2D m px py * (√2 * energy2D m px py)
        = (√2) ^ 2 * energy2D m px py ^ 2 := by ring
    _ = 2 * energy2D m px py ^ 2 := by rw [Real.sq_sqrt (by positivity)]

private theorem spinOneVector_normSq_zero {m : ℝ} (hm : 0 < m) (px py : ℝ) :
    ‖spinOneVector m px py 0‖ ^ 2 = (px ^ 2 + py ^ 2) / (2 * energy2D m px py ^ 2) := by
  rw [spinOneVector_apply_zero hm, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm]
  have hnum : Complex.normSq ((px : ℂ) + I * (py : ℂ)) = px ^ 2 + py ^ 2 := by
    have heq : (px : ℂ) + I * (py : ℂ) = (px : ℂ) + (py : ℂ) * I := by ring
    rw [heq, Complex.normSq_add_mul_I]
  rw [hnum, normSq_sqrt2_mul_energy2D]

private theorem spinOneVector_normSq_one {m : ℝ} (hm : 0 < m) (px py : ℝ) :
    ‖spinOneVector m px py 1‖ ^ 2 = (m ^ 2 + px ^ 2) / (2 * energy2D m px py ^ 2) := by
  have hEadd : energy2D m px py + m ≠ 0 := (energy2D_add_pos hm px py).ne'
  have hEaddC : (energy2D m px py : ℂ) + m ≠ 0 := by exact_mod_cast hEadd
  have hsplit : (m : ℂ) + ((px : ℂ) + I * (py : ℂ)) * px / (energy2D m px py + m) =
      (((m + px ^ 2 / (energy2D m px py + m) : ℝ) : ℂ) +
        ((px * py / (energy2D m px py + m) : ℝ) : ℂ) * I) := by
    push_cast
    field_simp
    ring
  rw [spinOneVector_apply_one hm, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm, hsplit,
    Complex.normSq_add_mul_I, normSq_sqrt2_mul_energy2D]
  congr 1
  have hsq := energy2D_sq m px py
  field_simp
  nlinarith

private theorem spinOneVector_normSq_two {m : ℝ} (hm : 0 < m) (px py : ℝ) :
    ‖spinOneVector m px py 2‖ ^ 2 = (m ^ 2 + py ^ 2) / (2 * energy2D m px py ^ 2) := by
  have hEadd : energy2D m px py + m ≠ 0 := (energy2D_add_pos hm px py).ne'
  have hEaddC : (energy2D m px py : ℂ) + m ≠ 0 := by exact_mod_cast hEadd
  have hsplit : I * (m : ℂ) + ((px : ℂ) + I * (py : ℂ)) * py / (energy2D m px py + m) =
      (((px * py / (energy2D m px py + m) : ℝ) : ℂ) +
        ((m + py ^ 2 / (energy2D m px py + m) : ℝ) : ℂ) * I) := by
    push_cast
    field_simp
    ring
  rw [spinOneVector_apply_two hm, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm, hsplit,
    Complex.normSq_add_mul_I, normSq_sqrt2_mul_energy2D]
  congr 1
  have hsq := energy2D_sq m px py
  field_simp
  nlinarith

/-- Euclidean unit normalization `∑ a : Fin 3, ‖F^a(p)‖² = 1` for `m > 0`. -/
theorem spinOneVector_normSq_sum {m : ℝ} (hm : 0 < m) (px py : ℝ) :
    ∑ a : Fin 3, ‖spinOneVector m px py a‖ ^ 2 = 1 := by
  rw [Fin.sum_univ_three, spinOneVector_normSq_zero hm, spinOneVector_normSq_one hm,
    spinOneVector_normSq_two hm]
  have hE0 : energy2D m px py ≠ 0 := (energy2D_pos hm px py).ne'
  have hsq := energy2D_sq m px py
  field_simp
  linarith

/-- Minkowski normalization `‖F^0‖² - ‖F^1‖² - ‖F^2‖² = -m² / E²` for `m > 0`. -/
theorem spinOneVector_minkowski_normSq {m : ℝ} (hm : 0 < m) (px py : ℝ) :
    ‖spinOneVector m px py 0‖ ^ 2 - ‖spinOneVector m px py 1‖ ^ 2 -
      ‖spinOneVector m px py 2‖ ^ 2 = -(m ^ 2 / energy2D m px py ^ 2) := by
  rw [spinOneVector_normSq_zero hm, spinOneVector_normSq_one hm, spinOneVector_normSq_two hm]
  have hE0 : energy2D m px py ≠ 0 := (energy2D_pos hm px py).ne'
  field_simp
  ring

/-! ## Pochhammer / Gamma Negative-Binomial Identities -/

/-- Gamma ratio equals generalized multichoose coefficient for `0 < a`. -/
theorem gamma_div_factorial_gamma_eq_multichoose {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.Gamma (a + n) / ((n.factorial : ℝ) * Real.Gamma a) = Ring.multichoose a n := by
  have hne : ∀ k : ℕ, a ≠ -(k : ℝ) := fun k h ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 := Real.Gamma_add_nat_div_Gamma_eq a hne (n := n)
  have h2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval, ← h1] at h2
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    Real.Gamma (a + n) / ((n.factorial : ℝ) * Real.Gamma a)
        = (Real.Gamma (a + n) / Real.Gamma a) / (n.factorial : ℝ) := by ring
    _ = ((n.factorial : ℝ) * Ring.multichoose a n) / (n.factorial : ℝ) := by rw [← h2]
    _ = Ring.multichoose a n := mul_div_cancel_left₀ _ hfac

/-- Normalized negative-binomial series for `0 < a` and `|s| < 1`. -/
theorem hasSum_gamma_div_factorial_gamma_mul_pow {a s : ℝ} (ha : 0 < a) (hs : |s| < 1) :
    HasSum (fun n : ℕ ↦ (Real.Gamma (a + n) / ((n.factorial : ℝ) * Real.Gamma a)) * s ^ n)
      ((1 - s) ^ (-a)) := by
  have h1s : 0 < 1 - s := by linarith [abs_lt.mp hs]
  have hsum := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := a) hs
  rw [one_div, ← Real.rpow_neg h1s.le] at hsum
  simpa only [gamma_div_factorial_gamma_eq_multichoose ha] using hsum

/-- Unnormalized Gamma negative-binomial series (normalization for `EPL_clean.tex:138`):
`∑' n, Γ(a + n) / n! * s^n = (1 - s)^(-a) * Γ(a)` for `0 < a` and `|s| < 1`. -/
theorem hasSum_gamma_div_factorial_mul_pow {a s : ℝ} (ha : 0 < a) (hs : |s| < 1) :
    HasSum (fun n : ℕ ↦ (Real.Gamma (a + n) / (n.factorial : ℝ)) * s ^ n)
      ((1 - s) ^ (-a) * Real.Gamma a) := by
  have hΓ : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hsum := (hasSum_gamma_div_factorial_gamma_mul_pow ha hs).mul_right (Real.Gamma a)
  have heq : (fun n : ℕ ↦ (Real.Gamma (a + n) / ((n.factorial : ℝ) * Real.Gamma a)) * s ^ n *
      Real.Gamma a) = (fun n : ℕ ↦ (Real.Gamma (a + n) / (n.factorial : ℝ)) * s ^ n) := by
    funext n
    field_simp
  rwa [← heq]

/-- First moment identity for the negative-binomial Gamma weights. -/
theorem hasSum_nat_mul_gamma_div_factorial_gamma_mul_pow {a s : ℝ} (ha : 0 < a) (hs : |s| < 1) :
    HasSum (fun n : ℕ ↦
        (n : ℝ) * (Real.Gamma (a + n) / ((n.factorial : ℝ) * Real.Gamma a)) * s ^ n)
      (a * s * (1 - s) ^ (-(a + 1))) := by
  have ha1 : 0 < a + 1 := by positivity
  have hΓ : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hsum := (hasSum_gamma_div_factorial_gamma_mul_pow ha1 hs).mul_left (a * s)
  have hshift : ∀ k : ℕ, a * s *
      ((Real.Gamma ((a + 1) + k) / ((k.factorial : ℝ) * Real.Gamma (a + 1))) * s ^ k) =
      ((k + 1 : ℕ) : ℝ) *
        (Real.Gamma (a + ((k + 1 : ℕ) : ℝ)) / (((k + 1).factorial : ℝ) * Real.Gamma a)) *
        s ^ (k + 1) := by
    intro k
    have hadd : a + ((k + 1 : ℕ) : ℝ) = (a + 1) + (k : ℝ) := by push_cast; ring
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hadd, hfac, Real.Gamma_add_one ha.ne', pow_succ]
    field_simp
  have hsum1 : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
      (Real.Gamma (a + ((k + 1 : ℕ) : ℝ)) / (((k + 1).factorial : ℝ) * Real.Gamma a)) *
      s ^ (k + 1)) (a * s * (1 - s) ^ (-(a + 1))) := by
    simpa only [hshift] using hsum
  have hfull := (hasSum_nat_add_iff (f := fun n : ℕ ↦
    (n : ℝ) * (Real.Gamma (a + n) / ((n.factorial : ℝ) * Real.Gamma a)) * s ^ n) 1).mp hsum1
  simpa using hfull

/-- Second moment identity for the negative-binomial Gamma weights. -/
theorem hasSum_nat_sq_mul_gamma_div_factorial_gamma_mul_pow {a s : ℝ} (ha : 0 < a) (hs : |s| < 1) :
    HasSum (fun n : ℕ ↦
        (n : ℝ) ^ 2 * (Real.Gamma (a + n) / ((n.factorial : ℝ) * Real.Gamma a)) * s ^ n)
      (a * s * (1 + a * s) * (1 - s) ^ (-(a + 2))) := by
  have ha1 : 0 < a + 1 := by positivity
  have ha2 : 0 < a + 2 := by positivity
  have hΓ : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have h1s : 0 < 1 - s := by linarith [abs_lt.mp hs]
  have hsum := (hasSum_gamma_div_factorial_gamma_mul_pow ha2 hs).mul_left (a * (a + 1) * s ^ 2)
  have hshift : ∀ k : ℕ, a * (a + 1) * s ^ 2 *
      ((Real.Gamma ((a + 2) + k) / ((k.factorial : ℝ) * Real.Gamma (a + 2))) * s ^ k) =
      ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
        (Real.Gamma (a + ((k + 2 : ℕ) : ℝ)) / (((k + 2).factorial : ℝ) * Real.Gamma a)) *
        s ^ (k + 2) := by
    intro k
    have hadd : a + ((k + 2 : ℕ) : ℝ) = (a + 2) + (k : ℝ) := by push_cast; ring
    have ha2' : a + 2 = (a + 1) + 1 := by ring
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : ((k + 2).factorial : ℝ) =
        ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hksub : ((k + 2 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hadd, hfac, hksub, ha2', Real.Gamma_add_one ha1.ne', Real.Gamma_add_one ha.ne', pow_add]
    field_simp
  have hsum2 : HasSum (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
      (Real.Gamma (a + ((k + 2 : ℕ) : ℝ)) / (((k + 2).factorial : ℝ) * Real.Gamma a)) *
      s ^ (k + 2)) (a * (a + 1) * s ^ 2 * (1 - s) ^ (-(a + 2))) := by
    simpa only [hshift] using hsum
  have hfalling := (hasSum_nat_add_iff (f := fun n : ℕ ↦
    (n : ℝ) * ((n : ℝ) - 1) *
      (Real.Gamma (a + n) / ((n.factorial : ℝ) * Real.Gamma a)) * s ^ n) 2).mp hsum2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, zero_mul,
    Nat.cast_one, sub_self, mul_zero, add_zero] at hfalling
  have hcomb := hfalling.add (hasSum_nat_mul_gamma_div_factorial_gamma_mul_pow ha hs)
  have heq : (fun n : ℕ ↦
      (n : ℝ) * ((n : ℝ) - 1) * (Real.Gamma (a + n) / ((n.factorial : ℝ) * Real.Gamma a)) * s ^ n +
      (n : ℝ) * (Real.Gamma (a + n) / ((n.factorial : ℝ) * Real.Gamma a)) * s ^ n) =
      (fun n : ℕ ↦
        (n : ℝ) ^ 2 * (Real.Gamma (a + n) / ((n.factorial : ℝ) * Real.Gamma a)) * s ^ n) := by
    funext n
    ring
  have hval : a * (a + 1) * s ^ 2 * (1 - s) ^ (-(a + 2)) + a * s * (1 - s) ^ (-(a + 1)) =
      a * s * (1 + a * s) * (1 - s) ^ (-(a + 2)) := by
    have hrpow : (1 - s) ^ (-(a + 1)) = (1 - s) * (1 - s) ^ (-(a + 2)) := by
      have hexp : -(a + 1) = (1 : ℝ) + -(a + 2) := by ring
      rw [hexp, Real.rpow_add h1s, Real.rpow_one]
    rw [hrpow]
    ring
  rwa [heq, hval] at hcomb

/-! ## Infinite-Component Anyon Wavefunction -/

/-- Scalar mode coefficient `c_n(p)` in the infinite-component free Jackiw-Nair anyon
wavefunction `f_n^{a+}(p) = c_n(p) F^a(p)`. For `λ ≤ 0` (including the spin-1 limit `λ = 0`)
it evaluates to `δ_{n, 0}`. -/
noncomputable def anyonScalarCoeff (lam m px py : ℝ) (n : ℕ) : ℂ :=
  if 0 < lam then
    (((2 * m / (energy2D m px py + m)) ^ lam : ℝ) : ℂ) *
      (√(Real.Gamma (2 * lam + n) / ((Nat.factorial n : ℝ) * Real.Gamma (2 * lam))) : ℂ) *
      (((px : ℂ) + I * (py : ℂ)) / (energy2D m px py + m)) ^ n
  else if n = 0 then 1 else 0

/-- Unapplied definitional equality for `anyonScalarCoeff`. -/
theorem anyonScalarCoeff_def :
    anyonScalarCoeff = fun lam m px py (n : ℕ) ↦
      if 0 < lam then
        (((2 * m / (energy2D m px py + m)) ^ lam : ℝ) : ℂ) *
          (√(Real.Gamma (2 * lam + n) / ((Nat.factorial n : ℝ) * Real.Gamma (2 * lam))) : ℂ) *
          (((px : ℂ) + I * (py : ℂ)) / (energy2D m px py + m)) ^ n
      else if n = 0 then 1 else 0 := by
  funext lam m px py n
  rw [anyonScalarCoeff]

/-- Evaluation of `anyonScalarCoeff` for `0 < lam`. -/
theorem anyonScalarCoeff_of_pos {lam : ℝ} (hlam : 0 < lam) (m px py : ℝ) (n : ℕ) :
    anyonScalarCoeff lam m px py n =
      (((2 * m / (energy2D m px py + m)) ^ lam : ℝ) : ℂ) *
        (√(Real.Gamma (2 * lam + n) / ((Nat.factorial n : ℝ) * Real.Gamma (2 * lam))) : ℂ) *
        (((px : ℂ) + I * (py : ℂ)) / (energy2D m px py + m)) ^ n := by
  rw [anyonScalarCoeff]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hlam h

/-- Evaluation of `anyonScalarCoeff` in the spin-1 / non-positive limit `lam ≤ 0`. -/
theorem anyonScalarCoeff_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (m px py : ℝ) (n : ℕ) :
    anyonScalarCoeff lam m px py n = if n = 0 then 1 else 0 := by
  rw [anyonScalarCoeff]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlam)

private theorem sqrt_gamma_ratio_succ {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    √(Real.Gamma (2 * lam + ((n + 1 : ℕ) : ℝ)) /
        ((Nat.factorial (n + 1) : ℝ) * Real.Gamma (2 * lam))) =
      √((2 * lam + n) / (n + 1)) *
        √(Real.Gamma (2 * lam + n) / ((Nat.factorial n : ℝ) * Real.Gamma (2 * lam))) := by
  have h2lam : 0 < 2 * lam + n := by positivity
  have hadd : 2 * lam + ((n + 1 : ℕ) : ℝ) = (2 * lam + (n : ℝ)) + 1 := by push_cast; ring
  have hfac : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hadd, hfac, Real.Gamma_add_one h2lam.ne', ← Real.sqrt_mul (by positivity)]
  congr 1
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

/-- Step recurrence relating `c_{n+1}` and `c_n` without dividing by `px + i py`. -/
theorem sqrt_mul_anyonScalarCoeff_succ {lam : ℝ} (hlam : 0 < lam) {m : ℝ} (hm : 0 < m)
    (px py : ℝ) (n : ℕ) :
    (√((2 * lam + n) * (n + 1)) : ℂ) * ((px : ℂ) + I * (py : ℂ)) *
        anyonScalarCoeff lam m px py n =
      ((n + 1 : ℕ) : ℂ) * (energy2D m px py + m) * anyonScalarCoeff lam m px py (n + 1) := by
  rw [anyonScalarCoeff_of_pos hlam, anyonScalarCoeff_of_pos hlam]
  have hEadd : (energy2D m px py : ℂ) + m ≠ 0 := by
    exact_mod_cast (energy2D_add_pos hm px py).ne'
  have hsqrtR :
      √((2 * lam + n) * (n + 1)) *
          √(Real.Gamma (2 * lam + n) / ((Nat.factorial n : ℝ) * Real.Gamma (2 * lam))) =
        (n + 1 : ℝ) *
          √(Real.Gamma (2 * lam + ((n + 1 : ℕ) : ℝ)) /
            ((Nat.factorial (n + 1) : ℝ) * Real.Gamma (2 * lam))) := by
    have hsplit : √((2 * lam + n) * (n + 1)) = (n + 1 : ℝ) * √((2 * lam + n) / (n + 1)) := by
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      calc
        √((2 * lam + n) * (n + 1))
            = √((n + 1) ^ 2 * ((2 * lam + n) / (n + 1))) := by
              congr 1; field_simp
        _ = (n + 1 : ℝ) * √((2 * lam + n) / (n + 1)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [sqrt_gamma_ratio_succ hlam n, hsplit, mul_assoc]
  have hsqrtC :
      (√((2 * lam + n) * (n + 1)) : ℂ) *
          (√(Real.Gamma (2 * lam + n) / ((Nat.factorial n : ℝ) * Real.Gamma (2 * lam))) : ℂ) =
        ((n + 1 : ℕ) : ℂ) *
          (√(Real.Gamma (2 * lam + ((n + 1 : ℕ) : ℝ)) /
            ((Nat.factorial (n + 1) : ℝ) * Real.Gamma (2 * lam))) : ℂ) := by
    exact_mod_cast hsqrtR
  set R : ℂ := (((2 * m / (energy2D m px py + m)) ^ lam : ℝ) : ℂ)
  set G0 : ℂ := (√(Real.Gamma (2 * lam + n) / ((Nat.factorial n : ℝ) * Real.Gamma (2 * lam))) : ℂ)
  set G1 : ℂ := (√(Real.Gamma (2 * lam + ((n + 1 : ℕ) : ℝ)) /
    ((Nat.factorial (n + 1) : ℝ) * Real.Gamma (2 * lam))) : ℂ)
  rw [pow_succ']
  calc
    (√((2 * lam + n) * (n + 1)) : ℂ) * ((px : ℂ) + I * (py : ℂ)) *
        (R * G0 * (((px : ℂ) + I * (py : ℂ)) / (energy2D m px py + m)) ^ n)
        = R * ((px : ℂ) + I * (py : ℂ)) *
            (((px : ℂ) + I * (py : ℂ)) / (energy2D m px py + m)) ^ n *
            ((√((2 * lam + n) * (n + 1)) : ℂ) * G0) := by ring
    _ = R * ((px : ℂ) + I * (py : ℂ)) *
          (((px : ℂ) + I * (py : ℂ)) / (energy2D m px py + m)) ^ n *
          (((n + 1 : ℕ) : ℂ) * G1) := by rw [hsqrtC]
    _ = ((n + 1 : ℕ) : ℂ) * (energy2D m px py + m) *
          (R * G1 * ((((px : ℂ) + I * (py : ℂ)) / (energy2D m px py + m)) *
            (((px : ℂ) + I * (py : ℂ)) / (energy2D m px py + m)) ^ n)) := by field_simp

/-- Direct recurrence `√((2λ + n)(n + 1)) c_{n+1} = (2λ + n) ((px + i py)/(E + m)) c_n`. -/
theorem sqrt_mul_anyonScalarCoeff_succ_eq {lam : ℝ} (hlam : 0 < lam) (m px py : ℝ) (n : ℕ) :
    (√((2 * lam + n) * (n + 1)) : ℂ) * anyonScalarCoeff lam m px py (n + 1) =
      ((2 * lam + n : ℝ) : ℂ) * (((px : ℂ) + I * (py : ℂ)) / (energy2D m px py + m)) *
        anyonScalarCoeff lam m px py n := by
  rw [anyonScalarCoeff_of_pos hlam, anyonScalarCoeff_of_pos hlam]
  have hsqrtR :
      √((2 * lam + n) * (n + 1)) *
          √(Real.Gamma (2 * lam + ((n + 1 : ℕ) : ℝ)) /
            ((Nat.factorial (n + 1) : ℝ) * Real.Gamma (2 * lam))) =
        (2 * lam + n) *
          √(Real.Gamma (2 * lam + n) / ((Nat.factorial n : ℝ) * Real.Gamma (2 * lam))) := by
    rw [sqrt_gamma_ratio_succ hlam n, ← mul_assoc, ← Real.sqrt_mul (by positivity)]
    have hk : (2 * lam + n) * (n + 1) * ((2 * lam + n) / (n + 1)) = (2 * lam + n) ^ 2 := by
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hk, Real.sqrt_sq (by positivity)]
  have hsqrtC :
      (√((2 * lam + n) * (n + 1)) : ℂ) *
          (√(Real.Gamma (2 * lam + ((n + 1 : ℕ) : ℝ)) /
            (((n + 1).factorial : ℝ) * Real.Gamma (2 * lam))) : ℂ) =
        ((2 * lam + n : ℝ) : ℂ) *
          (√(Real.Gamma (2 * lam + n) / ((n.factorial : ℝ) * Real.Gamma (2 * lam))) : ℂ) := by
    exact_mod_cast hsqrtR
  set R : ℂ := (((2 * m / (energy2D m px py + m)) ^ lam : ℝ) : ℂ)
  set Z : ℂ := ((px : ℂ) + I * (py : ℂ)) / (energy2D m px py + m)
  set G0 : ℂ := (√(Real.Gamma (2 * lam + n) / ((n.factorial : ℝ) * Real.Gamma (2 * lam))) : ℂ)
  set G1 : ℂ := (√(Real.Gamma (2 * lam + ((n + 1 : ℕ) : ℝ)) /
    (((n + 1).factorial : ℝ) * Real.Gamma (2 * lam))) : ℂ)
  rw [pow_succ']
  calc
    (√((2 * lam + n) * (n + 1)) : ℂ) * (R * G1 * (Z * Z ^ n))
        = R * Z * Z ^ n * ((√((2 * lam + n) * (n + 1)) : ℂ) * G1) := by ring
    _ = R * Z * Z ^ n * (((2 * lam + n : ℝ) : ℂ) * G0) := by rw [hsqrtC]
    _ = ((2 * lam + n : ℝ) : ℂ) * Z * (R * G0 * Z ^ n) := by ring

/-- Infinite-component free Jackiw-Nair anyon wavefunction `f_n^{a+}(p) = c_n(p) F^a(p)`. -/
noncomputable def anyonWavefunction (lam m px py : ℝ) (n : ℕ) (a : Fin 3) : ℂ :=
  anyonScalarCoeff lam m px py n * spinOneVector m px py a

/-- Unapplied definitional equality for `anyonWavefunction`. -/
theorem anyonWavefunction_def :
    anyonWavefunction = fun lam m px py n a ↦
      anyonScalarCoeff lam m px py n * spinOneVector m px py a := by
  funext lam m px py n a
  rw [anyonWavefunction]

/-- Evaluation formula for `anyonWavefunction`. -/
@[simp]
theorem anyonWavefunction_apply (lam m px py : ℝ) (n : ℕ) (a : Fin 3) :
    anyonWavefunction lam m px py n a =
      anyonScalarCoeff lam m px py n * spinOneVector m px py a := by
  rw [anyonWavefunction]

private theorem anyonScalarCoeff_normSq_data {lam m : ℝ} (hlam : 0 < lam) (hm : 0 < m)
    (px py : ℝ) :
    let E := energy2D m px py
    let s := (E - m) / (E + m)
    |s| < 1 ∧ 0 < 1 - s ∧ 1 - s = 2 * m / (E + m) ∧
      ∀ n : ℕ, ‖anyonScalarCoeff lam m px py n‖ ^ 2 =
        (1 - s) ^ (2 * lam) *
          (Real.Gamma (2 * lam + n) / ((n.factorial : ℝ) * Real.Gamma (2 * lam))) * s ^ n := by
  set E := energy2D m px py
  set s := (E - m) / (E + m)
  have hEadd : 0 < E + m := energy2D_add_pos hm px py
  have hmle : m ≤ E := le_energy2D hm.le px py
  have hsq : px ^ 2 + py ^ 2 = (E - m) * (E + m) :=
    px_sq_add_py_sq_eq_energy2D_sub_mul_add m px py
  have hs_eq : s = (px ^ 2 + py ^ 2) / (E + m) ^ 2 := by
    dsimp [s]
    rw [hsq]
    field_simp [hEadd.ne']
  have h1s_eq : 1 - s = 2 * m / (E + m) := by
    dsimp [s]
    field_simp [hEadd.ne']
    ring
  have h1s_pos : 0 < 1 - s := by rw [h1s_eq]; positivity
  have hs_nonneg : 0 ≤ s := div_nonneg (sub_nonneg.mpr hmle) hEadd.le
  have hs_lt_one : |s| < 1 := by rw [abs_of_nonneg hs_nonneg]; linarith
  refine ⟨hs_lt_one, h1s_pos, h1s_eq, fun n ↦ ?_⟩
  rw [anyonScalarCoeff_of_pos hlam]
  simp only [norm_mul, norm_pow, Complex.norm_real]
  have h1_nonneg : 0 ≤ (2 * m / (E + m)) ^ lam := Real.rpow_nonneg (by positivity) _
  have hΓ_nonneg :
      0 ≤ Real.Gamma (2 * lam + n) / ((n.factorial : ℝ) * Real.Gamma (2 * lam)) :=
    div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
  have hn1 : ‖((2 * m / (E + m)) ^ lam : ℝ)‖ ^ 2 = (1 - s) ^ (2 * lam) := by
    rw [Real.norm_of_nonneg h1_nonneg, ← h1s_eq, ← Real.rpow_natCast,
      ← Real.rpow_mul h1s_pos.le]
    congr 1; ring
  have hn2 : ‖√(Real.Gamma (2 * lam + n) / ((n.factorial : ℝ) * Real.Gamma (2 * lam)))‖ ^ 2 =
      Real.Gamma (2 * lam + n) / ((n.factorial : ℝ) * Real.Gamma (2 * lam)) := by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hΓ_nonneg]
  have hn3 : (‖((px : ℂ) + I * (py : ℂ)) / (E + m)‖ ^ n) ^ 2 = s ^ n := by
    rw [← pow_mul, mul_comm n 2, pow_mul, norm_div, div_pow, Complex.sq_norm]
    have hnum : Complex.normSq ((px : ℂ) + I * (py : ℂ)) = px ^ 2 + py ^ 2 := by
      have heq : (px : ℂ) + I * (py : ℂ) = (px : ℂ) + (py : ℂ) * I := by ring
      rw [heq, Complex.normSq_add_mul_I]
    have hden : ‖(E + m : ℂ)‖ ^ 2 = (E + m) ^ 2 := by
      have heq : (E + m : ℂ) = ((E + m : ℝ) : ℂ) := by push_cast; rfl
      rw [heq, Complex.norm_real, Real.norm_of_nonneg hEadd.le]
    rw [hnum, hden, hs_eq]
  rw [mul_pow, mul_pow, hn1, hn2, hn3]

/-- Squared-norm summability of the scalar modes `∑_n ‖c_n(p)‖² = 1` for `λ ≥ 0`, `m > 0`. -/
theorem hasSum_anyonScalarCoeff_normSq {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) (px py : ℝ) :
    HasSum (fun n : ℕ ↦ ‖anyonScalarCoeff lam m px py n‖ ^ 2) 1 := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have hfn : (fun n : ℕ ↦ ‖anyonScalarCoeff 0 m px py n‖ ^ 2) =
        fun n ↦ if n = 0 then (1 : ℝ) else 0 := by
      funext n
      rw [anyonScalarCoeff_of_nonpos le_rfl]
      split_ifs <;> simp
    rw [hfn]
    exact hasSum_ite_eq 0 1
  · obtain ⟨hs_lt_one, h1s_pos, _, hterm⟩ := anyonScalarCoeff_normSq_data hlam_pos hm px py
    set s := (energy2D m px py - m) / (energy2D m px py + m)
    have h2lam : 0 < 2 * lam := by positivity
    have hsum := (hasSum_gamma_div_factorial_gamma_mul_pow h2lam hs_lt_one).mul_left
      ((1 - s) ^ (2 * lam))
    have hprod : (1 - s) ^ (2 * lam) * (1 - s) ^ (-(2 * lam)) = 1 := by
      rw [← Real.rpow_add h1s_pos, add_neg_cancel, Real.rpow_zero]
    rw [hprod] at hsum
    have hfun : (fun n : ℕ ↦ ‖anyonScalarCoeff lam m px py n‖ ^ 2) =
        fun n : ℕ ↦ (1 - s) ^ (2 * lam) *
          ((Real.Gamma (2 * lam + n) / ((n.factorial : ℝ) * Real.Gamma (2 * lam))) * s ^ n) := by
      funext n; rw [hterm n]; ring
    rwa [hfun]

/-- First moment of the scalar mode probabilities:
`∑' n, n * ‖c_n(p)‖² = λ (E - m) / m` for `0 ≤ λ`, `0 < m`. -/
theorem hasSum_nat_mul_anyonScalarCoeff_normSq {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * ‖anyonScalarCoeff lam m px py n‖ ^ 2)
      (lam * (energy2D m px py - m) / m) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have hfn : (fun n : ℕ ↦ (n : ℝ) * ‖anyonScalarCoeff 0 m px py n‖ ^ 2) = 0 := by
      funext n
      rw [anyonScalarCoeff_of_nonpos le_rfl]
      cases n <;> simp
    rw [hfn, zero_mul, zero_div]
    exact hasSum_zero
  · obtain ⟨hs_lt_one, h1s_pos, h1s_eq, hterm⟩ := anyonScalarCoeff_normSq_data hlam_pos hm px py
    set E := energy2D m px py
    set s := (E - m) / (E + m)
    have h2lam : 0 < 2 * lam := by positivity
    have hEadd : E + m ≠ 0 := (energy2D_add_pos hm px py).ne'
    have hsum := (hasSum_nat_mul_gamma_div_factorial_gamma_mul_pow h2lam hs_lt_one).mul_left
      ((1 - s) ^ (2 * lam))
    have hpow : (1 - s) ^ (2 * lam) * (1 - s) ^ (-(2 * lam + 1)) = (1 - s)⁻¹ := by
      have hexp : -(2 * lam + 1) = -(2 * lam) + (-1 : ℝ) := by ring
      rw [hexp, Real.rpow_add h1s_pos, ← mul_assoc, ← Real.rpow_add h1s_pos,
        add_neg_cancel, Real.rpow_zero, one_mul, Real.rpow_neg_one]
    have hval : (1 - s) ^ (2 * lam) * (2 * lam * s * (1 - s) ^ (-(2 * lam + 1))) =
        lam * (E - m) / m := by
      calc
        (1 - s) ^ (2 * lam) * (2 * lam * s * (1 - s) ^ (-(2 * lam + 1)))
            = 2 * lam * s * ((1 - s) ^ (2 * lam) * (1 - s) ^ (-(2 * lam + 1))) := by ring
        _ = 2 * lam * s * (1 - s)⁻¹ := by rw [hpow]
        _ = lam * (E - m) / m := by
            rw [h1s_eq]
            dsimp [s]
            field_simp [hEadd, hm.ne']
    rw [hval] at hsum
    have hfun : (fun n : ℕ ↦ (n : ℝ) * ‖anyonScalarCoeff lam m px py n‖ ^ 2) =
        fun n : ℕ ↦ (1 - s) ^ (2 * lam) * ((n : ℝ) *
          (Real.Gamma (2 * lam + n) / ((n.factorial : ℝ) * Real.Gamma (2 * lam))) * s ^ n) := by
      funext n; rw [hterm n]; ring
    rwa [hfun]

/-- Second moment of the scalar mode probabilities:
`∑' n, n² * ‖c_n(p)‖² = λ (E - m) (E + m + 2λ(E - m)) / (2 m²)` for `0 ≤ λ`, `0 < m`. -/
theorem hasSum_nat_sq_mul_anyonScalarCoeff_normSq {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖anyonScalarCoeff lam m px py n‖ ^ 2)
      (lam * (energy2D m px py - m) *
        (energy2D m px py + m + 2 * lam * (energy2D m px py - m)) / (2 * m ^ 2)) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have hfn : (fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖anyonScalarCoeff 0 m px py n‖ ^ 2) = 0 := by
      funext n
      rw [anyonScalarCoeff_of_nonpos le_rfl]
      cases n <;> simp
    rw [hfn, zero_mul, zero_mul, zero_div]
    exact hasSum_zero
  · obtain ⟨hs_lt_one, h1s_pos, h1s_eq, hterm⟩ := anyonScalarCoeff_normSq_data hlam_pos hm px py
    set E := energy2D m px py
    set s := (E - m) / (E + m)
    have h2lam : 0 < 2 * lam := by positivity
    have hEadd : E + m ≠ 0 := (energy2D_add_pos hm px py).ne'
    have hsum := (hasSum_nat_sq_mul_gamma_div_factorial_gamma_mul_pow h2lam hs_lt_one).mul_left
      ((1 - s) ^ (2 * lam))
    have hpow : (1 - s) ^ (2 * lam) * (1 - s) ^ (-(2 * lam + 2)) = ((1 - s) ^ 2)⁻¹ := by
      have hexp : -(2 * lam + 2) = -(2 * lam) + (-2 : ℝ) := by ring
      have hr2 : (1 - s) ^ (-2 : ℝ) = ((1 - s) ^ 2)⁻¹ := by
        rw [Real.rpow_neg h1s_pos.le]; norm_cast
      rw [hexp, Real.rpow_add h1s_pos, ← mul_assoc, ← Real.rpow_add h1s_pos,
        add_neg_cancel, Real.rpow_zero, one_mul, hr2]
    have hval : (1 - s) ^ (2 * lam) *
        (2 * lam * s * (1 + 2 * lam * s) * (1 - s) ^ (-(2 * lam + 2))) =
        lam * (E - m) * (E + m + 2 * lam * (E - m)) / (2 * m ^ 2) := by
      calc
        (1 - s) ^ (2 * lam) * (2 * lam * s * (1 + 2 * lam * s) * (1 - s) ^ (-(2 * lam + 2)))
            = 2 * lam * s * (1 + 2 * lam * s) *
                ((1 - s) ^ (2 * lam) * (1 - s) ^ (-(2 * lam + 2))) := by ring
        _ = 2 * lam * s * (1 + 2 * lam * s) * ((1 - s) ^ 2)⁻¹ := by rw [hpow]
        _ = lam * (E - m) * (E + m + 2 * lam * (E - m)) / (2 * m ^ 2) := by
            rw [h1s_eq]
            dsimp [s]
            field_simp [hEadd, hm.ne']
    rw [hval] at hsum
    have hfun : (fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖anyonScalarCoeff lam m px py n‖ ^ 2) =
        fun n : ℕ ↦ (1 - s) ^ (2 * lam) * ((n : ℝ) ^ 2 *
          (Real.Gamma (2 * lam + n) / ((n.factorial : ℝ) * Real.Gamma (2 * lam))) * s ^ n) := by
      funext n; rw [hterm n]; ring
    rwa [hfun]

/-- Exact `ℓ²` summability and unit normalization of `anyonWavefunction`. -/
theorem hasSum_anyonWavefunction_normSq {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) :
    HasSum (fun n : ℕ ↦ ∑ a : Fin 3, ‖anyonWavefunction lam m px py n a‖ ^ 2) 1 := by
  have hfun : (fun n : ℕ ↦ ∑ a : Fin 3, ‖anyonWavefunction lam m px py n a‖ ^ 2) =
      fun n : ℕ ↦ ‖anyonScalarCoeff lam m px py n‖ ^ 2 := by
    funext n
    simp only [anyonWavefunction_apply, norm_mul, mul_pow, ← Finset.mul_sum]
    rw [spinOneVector_normSq_sum hm, mul_one]
  rw [hfun]
  exact hasSum_anyonScalarCoeff_normSq hlam hm px py

/-- `tsum` unit normalization of `anyonWavefunction`. -/
theorem tsum_anyonWavefunction_normSq {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) :
    ∑' n : ℕ, ∑ a : Fin 3, ‖anyonWavefunction lam m px py n a‖ ^ 2 = 1 :=
  (hasSum_anyonWavefunction_normSq hlam hm px py).tsum_eq

/-- Infinite-component anyon wavefunction packaged as a vector in
`lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 3)) 2`, guarded on `0 ≤ λ` and `0 < m`. -/
noncomputable def anyonSpinor (lam m : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    lp (fun _ : ℕ ↦ EuclideanSpace ℂ (Fin 3)) 2 :=
  if h : 0 ≤ lam ∧ 0 < m then
    ⟨fun n ↦ WithLp.toLp 2 (anyonWavefunction lam m (p 0) (p 1) n), by
      refine memℓp_gen (p := 2) ?_
      have hsumm := (hasSum_anyonWavefunction_normSq h.1 h.2 (p 0) (p 1)).summable
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, EuclideanSpace.norm_sq_eq] using hsumm⟩
  else 0

/-- Unapplied definitional equality for `anyonSpinor`. -/
theorem anyonSpinor_def :
    anyonSpinor = fun lam m p ↦
      if h : 0 ≤ lam ∧ 0 < m then
        ⟨fun n ↦ WithLp.toLp 2 (anyonWavefunction lam m (p 0) (p 1) n), by
          refine memℓp_gen (p := 2) ?_
          have hsumm := (hasSum_anyonWavefunction_normSq h.1 h.2 (p 0) (p 1)).summable
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two, EuclideanSpace.norm_sq_eq] using hsumm⟩
      else 0 := by
  funext lam m p
  rw [anyonSpinor]

/-- Component evaluation of `anyonSpinor` in the physical domain `0 ≤ λ`, `0 < m`. -/
@[simp]
theorem anyonSpinor_apply {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (p : EuclideanSpace ℝ (Fin 2)) (n : ℕ) (a : Fin 3) :
    anyonSpinor lam m p n a = anyonWavefunction lam m (p 0) (p 1) n a := by
  rw [anyonSpinor]
  split_ifs with h
  · rfl
  · exact absurd ⟨hlam, hm⟩ h

/-- Unit `ℓ²`-norm `‖anyonSpinor lam m p‖ = 1` for `0 ≤ λ`, `0 < m`. -/
theorem anyonSpinor_norm {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ‖anyonSpinor lam m p‖ = 1 := by
  have hsq : ‖anyonSpinor lam m p‖ ^ 2 = 1 := by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have hr := lp.norm_rpow_eq_tsum h2 (anyonSpinor lam m p)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hr
    rw [hr]
    have hterm : (fun n : ℕ ↦ ‖anyonSpinor lam m p n‖ ^ 2) =
        fun n : ℕ ↦ ∑ a : Fin 3, ‖anyonWavefunction lam m (p 0) (p 1) n a‖ ^ 2 := by
      funext n
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [anyonSpinor_apply hlam hm]
    rw [hterm, tsum_anyonWavefunction_normSq hlam hm]
  nlinarith [norm_nonneg (anyonSpinor lam m p)]

/-! ## Discrete-Series `so(2,1)` Operators and Jackiw-Nair Equations -/

/-- Spin-1 `so(2,1)` matrix generators `(j^a)` on `Fin 3 → ℂ`. -/
def spinOneJ (a : Fin 3) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  match a with
  | 0 => {
      toFun := fun v ↦ ![0, I * v 2, -I * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  | 1 => {
      toFun := fun v ↦ ![-I * v 2, 0, -I * v 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  | 2 => {
      toFun := fun v ↦ ![I * v 1, I * v 0, 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

@[simp] theorem spinOneJ_zero (v : Fin 3 → ℂ) :
    spinOneJ 0 v = ![0, I * v 2, -I * v 1] := by
  rw [spinOneJ]; rfl

@[simp] theorem spinOneJ_one (v : Fin 3 → ℂ) :
    spinOneJ 1 v = ![-I * v 2, 0, -I * v 0] := by
  rw [spinOneJ]; rfl

@[simp] theorem spinOneJ_two (v : Fin 3 → ℂ) :
    spinOneJ 2 v = ![I * v 1, I * v 0, 0] := by
  rw [spinOneJ]; rfl

/-- Unapplied evaluation equality for `spinOneJ`. -/
theorem spinOneJ_def (a : Fin 3) :
    ⇑(spinOneJ a) = fun v ↦
      match a with
      | 0 => ![0, I * v 2, -I * v 1]
      | 1 => ![-I * v 2, 0, -I * v 0]
      | 2 => ![I * v 1, I * v 0, 0] := by
  funext v
  fin_cases a <;> simp

/-- `so(2,1)` commutation relation `[j^0, j^1] = -i j^2`. -/
theorem spinOneJ_zero_comm_one :
    spinOneJ 0 ∘ₗ spinOneJ 1 - spinOneJ 1 ∘ₗ spinOneJ 0 = (-I) • spinOneJ 2 := by
  ext v i
  fin_cases i <;> simp

/-- `so(2,1)` commutation relation `[j^1, j^2] = i j^0`. -/
theorem spinOneJ_one_comm_two :
    spinOneJ 1 ∘ₗ spinOneJ 2 - spinOneJ 2 ∘ₗ spinOneJ 1 = I • spinOneJ 0 := by
  ext v i
  fin_cases i <;> simp

/-- `so(2,1)` commutation relation `[j^2, j^0] = -i j^1`. -/
theorem spinOneJ_two_comm_zero :
    spinOneJ 2 ∘ₗ spinOneJ 0 - spinOneJ 0 ∘ₗ spinOneJ 2 = (-I) • spinOneJ 1 := by
  ext v i
  fin_cases i <;> simp

/-- Equivalence between `P ⋅ j` and the Levi-Civita Jackiw-Nair operator. -/
theorem pDotJ_eq_leviCivita (m px py : ℝ) (v : Fin 3 → ℂ) (a : Fin 3) :
    ((energy2D m px py : ℂ) • spinOneJ 0 v - (px : ℂ) • spinOneJ 1 v -
        (py : ℂ) • spinOneJ 2 v) a =
      I * ∑ b : Fin 3, ∑ c : Fin 3,
        (leviCivita3 a b c : ℂ) * momentum3Down m px py b * lower3 v c := by
  fin_cases a <;>
    simp [Fin.sum_univ_three, leviCivita3] <;>
    ring

/-- Spin-1 equation `(P ⋅ j) F + m F = 0` in operator form. -/
theorem spinOneJ_jackiwNair {m : ℝ} (hm : 0 < m) (px py : ℝ) :
    (energy2D m px py : ℂ) • spinOneJ 0 (spinOneVector m px py) -
        (px : ℂ) • spinOneJ 1 (spinOneVector m px py) -
        (py : ℂ) • spinOneJ 2 (spinOneVector m px py) +
        (m : ℂ) • spinOneVector m px py = 0 := by
  ext a
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have h := spinOneVector_jackiwNair hm px py a
  rw [← pDotJ_eq_leviCivita m px py (spinOneVector m px py) a] at h
  simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h

/-- Discrete-series Cartan operator `K⁰` on sequence space: `(K⁰ c)_n = (λ + n) c_n`,
matching `K⁰ |λ, n⟩ = (λ + n) |λ, n⟩` (`EPL_clean.tex:131, 164, 176`). -/
noncomputable def kZeroOp (lam : ℝ) : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun c n := ((lam + n : ℝ) : ℂ) * c n
  map_add' c d := by funext n; simp [mul_add]
  map_smul' z c := by funext n; simp [mul_left_comm]

/-- Unapplied definitional equality for `kZeroOp`. -/
theorem kZeroOp_def (lam : ℝ) :
    ⇑(kZeroOp lam) = fun (c : ℕ → ℂ) (n : ℕ) ↦ ((lam + n : ℝ) : ℂ) * c n := by
  funext c n
  rw [kZeroOp]; rfl

@[simp]
theorem kZeroOp_apply (lam : ℝ) (c : ℕ → ℂ) (n : ℕ) :
    kZeroOp lam c n = ((lam + n : ℝ) : ℂ) * c n := by
  rw [kZeroOp]; rfl

/-- Discrete-series raising operator `K⁺`: `(K⁺ c)_0 = 0`,
`(K⁺ c)_{n+1} = √((2λ + n)(n + 1)) c_n`, matching `K⁺ |λ, n⟩ = √((2λ + n)(n + 1)) |λ, n+1⟩`. -/
noncomputable def kPlusOp (lam : ℝ) : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun c n := match n with
    | 0 => 0
    | k + 1 => (√((2 * lam + k) * (k + 1)) : ℂ) * c k
  map_add' c d := by
    funext n
    cases n with
    | zero => simp
    | succ k => simp [mul_add]
  map_smul' z c := by
    funext n
    cases n with
    | zero => simp
    | succ k => simp [mul_left_comm]

/-- Unapplied definitional equality for `kPlusOp`. -/
theorem kPlusOp_def (lam : ℝ) :
    ⇑(kPlusOp lam) = fun (c : ℕ → ℂ) (n : ℕ) ↦
      match n with
      | 0 => 0
      | k + 1 => (√((2 * lam + k) * (k + 1)) : ℂ) * c k := by
  funext c n
  rw [kPlusOp]; rfl

@[simp]
theorem kPlusOp_apply_zero (lam : ℝ) (c : ℕ → ℂ) :
    kPlusOp lam c 0 = 0 := by
  rw [kPlusOp]; rfl

@[simp]
theorem kPlusOp_apply_succ (lam : ℝ) (c : ℕ → ℂ) (n : ℕ) :
    kPlusOp lam c (n + 1) = (√((2 * lam + n) * (n + 1)) : ℂ) * c n := by
  rw [kPlusOp]; rfl

/-- Discrete-series lowering operator `K⁻`: `(K⁻ c)_n = √((2λ + n)(n + 1)) c_{n+1}`,
matching `K⁻ |λ, n⟩ = √((2λ + n - 1) n) |λ, n-1⟩`. -/
noncomputable def kMinusOp (lam : ℝ) : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun c n := (√((2 * lam + n) * (n + 1)) : ℂ) * c (n + 1)
  map_add' c d := by funext n; simp [mul_add]
  map_smul' z c := by funext n; simp [mul_left_comm]

/-- Unapplied definitional equality for `kMinusOp`. -/
theorem kMinusOp_def (lam : ℝ) :
    ⇑(kMinusOp lam) = fun (c : ℕ → ℂ) (n : ℕ) ↦
      (√((2 * lam + n) * (n + 1)) : ℂ) * c (n + 1) := by
  funext c n
  rw [kMinusOp]; rfl

@[simp]
theorem kMinusOp_apply (lam : ℝ) (c : ℕ → ℂ) (n : ℕ) :
    kMinusOp lam c n = (√((2 * lam + n) * (n + 1)) : ℂ) * c (n + 1) := by
  rw [kMinusOp]; rfl

/-- Commutation relation `[K⁰, K⁺] = K⁺`. -/
theorem kZero_comm_kPlus (lam : ℝ) :
    kZeroOp lam ∘ₗ kPlusOp lam - kPlusOp lam ∘ₗ kZeroOp lam = kPlusOp lam := by
  ext c n
  simp only [LinearMap.sub_apply, Pi.sub_apply, LinearMap.comp_apply]
  induction n with
  | zero => simp
  | succ k _ =>
    simp only [kZeroOp_apply, kPlusOp_apply_succ, Nat.cast_succ]
    push_cast
    ring

/-- Commutation relation `[K⁰, K⁻] = -K⁻`. -/
theorem kZero_comm_kMinus (lam : ℝ) :
    kZeroOp lam ∘ₗ kMinusOp lam - kMinusOp lam ∘ₗ kZeroOp lam = -(kMinusOp lam) := by
  ext c n
  simp only [LinearMap.sub_apply, Pi.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
    Pi.neg_apply, kZeroOp_apply, kMinusOp_apply, Nat.cast_succ]
  push_cast
  ring

/-- Commutation relation `[K⁺, K⁻] = -2 K⁰` for `0 ≤ λ`. -/
theorem kPlus_comm_kMinus {lam : ℝ} (hlam : 0 ≤ lam) :
    kPlusOp lam ∘ₗ kMinusOp lam - kMinusOp lam ∘ₗ kPlusOp lam = (-2 : ℂ) • kZeroOp lam := by
  ext c n
  simp only [LinearMap.sub_apply, Pi.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul]
  induction n with
  | zero =>
    simp only [kPlusOp_apply_zero, kMinusOp_apply, kPlusOp_apply_succ, kZeroOp_apply,
      Nat.cast_zero, add_zero, zero_add, mul_one, zero_sub]
    have hsq : (√(2 * lam) : ℂ) * (√(2 * lam) : ℂ) = ((2 * lam : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (by positivity)
    calc
      -((√(2 * lam) : ℂ) * ((√(2 * lam) : ℂ) * c 0))
          = -(((√(2 * lam) : ℂ) * (√(2 * lam) : ℂ)) * c 0) := by ring
      _ = (-2 : ℂ) * ((lam : ℂ) * c 0) := by rw [hsq]; push_cast; ring
  | succ k _ =>
    simp only [kPlusOp_apply_succ, kMinusOp_apply, kZeroOp_apply]
    have h1 : (√((2 * lam + k) * (k + 1)) : ℂ) * (√((2 * lam + k) * (k + 1)) : ℂ) =
        (((2 * lam + k) * (k + 1) : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (by positivity)
    have h2 : (√((2 * lam + (k + 1 : ℕ)) * ((k + 1 : ℕ) + 1)) : ℂ) *
        (√((2 * lam + (k + 1 : ℕ)) * ((k + 1 : ℕ) + 1)) : ℂ) =
        (((2 * lam + (k + 1 : ℕ)) * ((k + 1 : ℕ) + 1) : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (by positivity)
    rw [← mul_assoc, h1, ← mul_assoc, h2]
    push_cast
    ring

/-- Hermitian `so(2,1)` generator `K¹ = (K⁺ + K⁻)/2`. -/
noncomputable def kOneOp (lam : ℝ) : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) :=
  ((1 / 2 : ℂ)) • (kPlusOp lam + kMinusOp lam)

/-- Unapplied definitional equality for `kOneOp`. -/
theorem kOneOp_def (lam : ℝ) :
    kOneOp lam = ((1 / 2 : ℂ)) • (kPlusOp lam + kMinusOp lam) := by
  rw [kOneOp]

@[simp]
theorem kOneOp_apply (lam : ℝ) (c : ℕ → ℂ) (n : ℕ) :
    kOneOp lam c n = (1 / 2 : ℂ) * (kPlusOp lam c n + kMinusOp lam c n) := by
  rw [kOneOp]; rfl

/-- Skew-ladder `so(2,1)` generator `K² = i (K⁺ - K⁻)/2`. -/
noncomputable def kTwoOp (lam : ℝ) : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) :=
  ((I / 2 : ℂ)) • (kPlusOp lam - kMinusOp lam)

/-- Unapplied definitional equality for `kTwoOp`. -/
theorem kTwoOp_def (lam : ℝ) :
    kTwoOp lam = ((I / 2 : ℂ)) • (kPlusOp lam - kMinusOp lam) := by
  rw [kTwoOp]

@[simp]
theorem kTwoOp_apply (lam : ℝ) (c : ℕ → ℂ) (n : ℕ) :
    kTwoOp lam c n = (I / 2 : ℂ) * (kPlusOp lam c n - kMinusOp lam c n) := by
  rw [kTwoOp]; rfl

/-- Three-vector of `so(2,1)` generators `K^a = (K⁰, K¹, K²)`. -/
noncomputable def kVecOp (lam : ℝ) (a : Fin 3) : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) :=
  match a with
  | 0 => kZeroOp lam
  | 1 => kOneOp lam
  | 2 => kTwoOp lam

@[simp] theorem kVecOp_zero (lam : ℝ) : kVecOp lam 0 = kZeroOp lam := by rw [kVecOp]
@[simp] theorem kVecOp_one (lam : ℝ) : kVecOp lam 1 = kOneOp lam := by rw [kVecOp]
@[simp] theorem kVecOp_two (lam : ℝ) : kVecOp lam 2 = kTwoOp lam := by rw [kVecOp]

/-- Unapplied definitional equality for `kVecOp`. -/
theorem kVecOp_def (lam : ℝ) :
    kVecOp lam = fun a ↦
      match a with
      | 0 => kZeroOp lam
      | 1 => kOneOp lam
      | 2 => kTwoOp lam := by
  funext a
  fin_cases a
  · exact kVecOp_zero lam
  · exact kVecOp_one lam
  · exact kVecOp_two lam

/-- `so(2,1)` commutation relation `[K⁰, K¹] = -i K²`. -/
theorem kZero_comm_kOne (lam : ℝ) :
    kZeroOp lam ∘ₗ kOneOp lam - kOneOp lam ∘ₗ kZeroOp lam = (-I) • kTwoOp lam := by
  ext c n
  have h1 := congrFun (LinearMap.congr_fun (kZero_comm_kPlus lam) c) n
  have h2 := congrFun (LinearMap.congr_fun (kZero_comm_kMinus lam) c) n
  simp only [LinearMap.sub_apply, Pi.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
    Pi.neg_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  have hk1 : kOneOp lam c = (1 / 2 : ℂ) • (kPlusOp lam c + kMinusOp lam c) := rfl
  have e1 : kZeroOp lam (kOneOp lam c) n =
      (1 / 2 : ℂ) * (kZeroOp lam (kPlusOp lam c) n + kZeroOp lam (kMinusOp lam c) n) := by
    rw [hk1, map_smul, map_add]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [e1, kOneOp_apply, kTwoOp_apply]
  linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2 +
    ((1 / 2 : ℂ) * (kPlusOp lam c n - kMinusOp lam c n)) * Complex.I_sq

/-- `so(2,1)` commutation relation `[K¹, K²] = i K⁰` for `0 ≤ λ`. -/
theorem kOne_comm_kTwo {lam : ℝ} (hlam : 0 ≤ lam) :
    kOneOp lam ∘ₗ kTwoOp lam - kTwoOp lam ∘ₗ kOneOp lam = I • kZeroOp lam := by
  ext c n
  have h := congrFun (LinearMap.congr_fun (kPlus_comm_kMinus hlam) c) n
  simp only [LinearMap.sub_apply, Pi.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul] at h ⊢
  have e1 : kOneOp lam (kTwoOp lam c) n =
      (I / 4 : ℂ) * (kPlusOp lam (kPlusOp lam c) n - kPlusOp lam (kMinusOp lam c) n +
        kMinusOp lam (kPlusOp lam c) n - kMinusOp lam (kMinusOp lam c) n) := by
    rw [kOneOp_apply]
    have hk : kTwoOp lam c = (I / 2 : ℂ) • (kPlusOp lam c - kMinusOp lam c) := rfl
    rw [hk, map_smul, map_smul, map_sub, map_sub]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have e2 : kTwoOp lam (kOneOp lam c) n =
      (I / 4 : ℂ) * (kPlusOp lam (kPlusOp lam c) n + kPlusOp lam (kMinusOp lam c) n -
        kMinusOp lam (kPlusOp lam c) n - kMinusOp lam (kMinusOp lam c) n) := by
    rw [kTwoOp_apply]
    have hk : kOneOp lam c = (1 / 2 : ℂ) • (kPlusOp lam c + kMinusOp lam c) := rfl
    rw [hk, map_smul, map_smul, map_add, map_add]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [e1, e2]
  linear_combination -(I / 2 : ℂ) * h

/-- `so(2,1)` commutation relation `[K², K⁰] = -i K¹`. -/
theorem kTwo_comm_kZero (lam : ℝ) :
    kTwoOp lam ∘ₗ kZeroOp lam - kZeroOp lam ∘ₗ kTwoOp lam = (-I) • kOneOp lam := by
  ext c n
  have h1 := congrFun (LinearMap.congr_fun (kZero_comm_kPlus lam) c) n
  have h2 := congrFun (LinearMap.congr_fun (kZero_comm_kMinus lam) c) n
  simp only [LinearMap.sub_apply, Pi.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
    Pi.neg_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  have hk2 : kTwoOp lam c = (I / 2 : ℂ) • (kPlusOp lam c - kMinusOp lam c) := rfl
  have e2 : kZeroOp lam (kTwoOp lam c) n =
      (I / 2 : ℂ) * (kZeroOp lam (kPlusOp lam c) n - kZeroOp lam (kMinusOp lam c) n) := by
    rw [hk2, map_smul, map_sub]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [e2, kTwoOp_apply, kOneOp_apply]
  linear_combination -(I / 2 : ℂ) * h1 + (I / 2 : ℂ) * h2

private theorem p_dot_k_terms {lam : ℝ} (hlam : 0 < lam) {m : ℝ} (hm : 0 < m)
    (px py : ℝ) (n : ℕ) :
    ((px : ℂ) + I * (py : ℂ)) * kPlusOp lam (anyonScalarCoeff lam m px py) n =
      (n : ℂ) * (energy2D m px py + m) * anyonScalarCoeff lam m px py n ∧
    ((px : ℂ) - I * (py : ℂ)) * kMinusOp lam (anyonScalarCoeff lam m px py) n =
      ((2 * lam + n : ℝ) : ℂ) * (energy2D m px py - m) * anyonScalarCoeff lam m px py n := by
  have hEadd : (energy2D m px py : ℂ) + m ≠ 0 := by
    exact_mod_cast (energy2D_add_pos hm px py).ne'
  have hdiff : ((px : ℂ) - I * (py : ℂ)) * ((px : ℂ) + I * (py : ℂ)) =
      ((energy2D m px py : ℂ) - m) * ((energy2D m px py : ℂ) + m) := by
    have h1 : ((px : ℂ) - I * (py : ℂ)) * ((px : ℂ) + I * (py : ℂ)) =
        (px : ℂ) ^ 2 + (py : ℂ) ^ 2 := by
      linear_combination -(py : ℂ) ^ 2 * Complex.I_sq
    have h2 : (px : ℂ) ^ 2 + (py : ℂ) ^ 2 =
        ((energy2D m px py : ℂ) - m) * ((energy2D m px py : ℂ) + m) := by
      exact_mod_cast px_sq_add_py_sq_eq_energy2D_sub_mul_add m px py
    exact h1.trans h2
  constructor
  · induction n with
    | zero => simp
    | succ k _ =>
      rw [kPlusOp_apply_succ]
      have hrec := sqrt_mul_anyonScalarCoeff_succ hlam hm px py k
      calc
        ((px : ℂ) + I * (py : ℂ)) *
            ((√((2 * lam + k) * (k + 1)) : ℂ) * anyonScalarCoeff lam m px py k)
            = (√((2 * lam + k) * (k + 1)) : ℂ) * ((px : ℂ) + I * (py : ℂ)) *
                anyonScalarCoeff lam m px py k := by ring
        _ = ((k + 1 : ℕ) : ℂ) * (energy2D m px py + m) * anyonScalarCoeff lam m px py (k + 1) :=
            hrec
  · rw [kMinusOp_apply]
    have hrec := sqrt_mul_anyonScalarCoeff_succ_eq hlam m px py n
    calc
      ((px : ℂ) - I * (py : ℂ)) *
          ((√((2 * lam + n) * (n + 1)) : ℂ) * anyonScalarCoeff lam m px py (n + 1))
          = ((px : ℂ) - I * (py : ℂ)) *
              (((2 * lam + n : ℝ) : ℂ) * (((px : ℂ) + I * (py : ℂ)) / (energy2D m px py + m)) *
                anyonScalarCoeff lam m px py n) := by rw [hrec]
      _ = ((2 * lam + n : ℝ) : ℂ) *
            ((((px : ℂ) - I * (py : ℂ)) * ((px : ℂ) + I * (py : ℂ))) / (energy2D m px py + m)) *
            anyonScalarCoeff lam m px py n := by ring
      _ = ((2 * lam + n : ℝ) : ℂ) * (energy2D m px py - m) * anyonScalarCoeff lam m px py n := by
          rw [hdiff, mul_div_cancel_right₀ _ hEadd]

/-- Orbital eigenvalue identity `(P ⋅ K) c_n = λ m c_n` for `0 ≤ λ`, `0 < m`. -/
theorem pDotK_anyonScalarCoeff {lam : ℝ} (hlam : 0 ≤ lam) {m : ℝ} (hm : 0 < m)
    (px py : ℝ) (n : ℕ) :
    (energy2D m px py : ℂ) * kZeroOp lam (anyonScalarCoeff lam m px py) n -
        (px : ℂ) * kOneOp lam (anyonScalarCoeff lam m px py) n -
        (py : ℂ) * kTwoOp lam (anyonScalarCoeff lam m px py) n =
      ((lam * m : ℝ) : ℂ) * anyonScalarCoeff lam m px py n := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have hk0 : kZeroOp 0 (anyonScalarCoeff 0 m px py) n = 0 := by
      rw [kZeroOp_apply, anyonScalarCoeff_of_nonpos le_rfl]
      cases n <;> simp
    have hkp : kPlusOp 0 (anyonScalarCoeff 0 m px py) n = 0 := by
      induction n with
      | zero => simp
      | succ k _ =>
        rw [kPlusOp_apply_succ, anyonScalarCoeff_of_nonpos le_rfl]
        cases k <;> simp
    have hkm : kMinusOp 0 (anyonScalarCoeff 0 m px py) n = 0 := by
      rw [kMinusOp_apply, anyonScalarCoeff_of_nonpos le_rfl]
      simp
    simp [hk0, hkp, hkm]
  · obtain ⟨hp, hm_eq⟩ := p_dot_k_terms hlam_pos hm px py n
    simp only [kZeroOp_apply, kOneOp_apply, kTwoOp_apply]
    have hlin : (px : ℂ) * ((1 / 2 : ℂ) * (kPlusOp lam (anyonScalarCoeff lam m px py) n +
          kMinusOp lam (anyonScalarCoeff lam m px py) n)) +
        (py : ℂ) * ((I / 2 : ℂ) * (kPlusOp lam (anyonScalarCoeff lam m px py) n -
          kMinusOp lam (anyonScalarCoeff lam m px py) n)) =
        (1 / 2 : ℂ) * (((px : ℂ) + I * (py : ℂ)) * kPlusOp lam (anyonScalarCoeff lam m px py) n +
          ((px : ℂ) - I * (py : ℂ)) * kMinusOp lam (anyonScalarCoeff lam m px py) n) := by
      ring
    have heq : (energy2D m px py : ℂ) * (((lam + n : ℝ) : ℂ) * anyonScalarCoeff lam m px py n) -
        (px : ℂ) * ((1 / 2 : ℂ) * (kPlusOp lam (anyonScalarCoeff lam m px py) n +
          kMinusOp lam (anyonScalarCoeff lam m px py) n)) -
        (py : ℂ) * ((I / 2 : ℂ) * (kPlusOp lam (anyonScalarCoeff lam m px py) n -
          kMinusOp lam (anyonScalarCoeff lam m px py) n)) =
        (energy2D m px py : ℂ) * (((lam + n : ℝ) : ℂ) * anyonScalarCoeff lam m px py n) -
          (1 / 2 : ℂ) * (((px : ℂ) + I * (py : ℂ)) * kPlusOp lam (anyonScalarCoeff lam m px py) n +
            ((px : ℂ) - I * (py : ℂ)) * kMinusOp lam (anyonScalarCoeff lam m px py) n) := by
      linear_combination -hlin
    rw [heq, hp, hm_eq]
    push_cast
    ring

/-- Transversality identity `F_a (K^a c)_n = 0` for `0 ≤ λ`, `0 < m`. -/
theorem spinOneVector_minkowski_kVecOp_anyonScalarCoeff {lam : ℝ} (hlam : 0 ≤ lam)
    {m : ℝ} (hm : 0 < m) (px py : ℝ) (n : ℕ) :
    spinOneVector m px py 0 * kZeroOp lam (anyonScalarCoeff lam m px py) n -
        spinOneVector m px py 1 * kOneOp lam (anyonScalarCoeff lam m px py) n -
        spinOneVector m px py 2 * kTwoOp lam (anyonScalarCoeff lam m px py) n = 0 := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have hk0 : kZeroOp 0 (anyonScalarCoeff 0 m px py) n = 0 := by
      rw [kZeroOp_apply, anyonScalarCoeff_of_nonpos le_rfl]
      cases n <;> simp
    have hkp : kPlusOp 0 (anyonScalarCoeff 0 m px py) n = 0 := by
      induction n with
      | zero => simp
      | succ k _ =>
        rw [kPlusOp_apply_succ, anyonScalarCoeff_of_nonpos le_rfl]
        cases k <;> simp
    have hkm : kMinusOp 0 (anyonScalarCoeff 0 m px py) n = 0 := by
      rw [kMinusOp_apply, anyonScalarCoeff_of_nonpos le_rfl]
      simp
    simp [hk0, hkp, hkm]
  · obtain ⟨hp, _⟩ := p_dot_k_terms hlam_pos hm px py n
    have hE0 : (energy2D m px py : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (energy2D_pos hm px py).ne'
    have hEadd : (energy2D m px py : ℂ) + m ≠ 0 := by
      exact_mod_cast (energy2D_add_pos hm px py).ne'
    have hsqR : px ^ 2 + py ^ 2 = energy2D m px py ^ 2 - m ^ 2 := by
      linarith [energy2D_sq m px py]
    have hFp : spinOneVector m px py 1 + I * spinOneVector m px py 2 =
        ((px : ℂ) + I * (py : ℂ)) ^ 2 /
          ((√2 : ℂ) * energy2D m px py * (energy2D m px py + m)) := by
      rw [spinOneVector_apply_one hm, spinOneVector_apply_two hm]
      field_simp
      apply Complex.ext <;> simp [pow_two]; ring
    have hFm : spinOneVector m px py 1 - I * spinOneVector m px py 2 =
        (energy2D m px py + m) / ((√2 : ℂ) * energy2D m px py) := by
      rw [spinOneVector_apply_one hm, spinOneVector_apply_two hm]
      field_simp
      apply Complex.ext <;> simp [pow_two] <;> nlinarith [hsqR]
    have hlin : spinOneVector m px py 1 * kOneOp lam (anyonScalarCoeff lam m px py) n +
        spinOneVector m px py 2 * kTwoOp lam (anyonScalarCoeff lam m px py) n =
        (1 / 2 : ℂ) * ((spinOneVector m px py 1 + I * spinOneVector m px py 2) *
            kPlusOp lam (anyonScalarCoeff lam m px py) n +
          (spinOneVector m px py 1 - I * spinOneVector m px py 2) *
            kMinusOp lam (anyonScalarCoeff lam m px py) n) := by
      simp only [kOneOp_apply, kTwoOp_apply]
      ring
    have h1 : (spinOneVector m px py 1 + I * spinOneVector m px py 2) *
        kPlusOp lam (anyonScalarCoeff lam m px py) n =
        (n : ℂ) * (((px : ℂ) + I * (py : ℂ)) / ((√2 : ℂ) * energy2D m px py)) *
          anyonScalarCoeff lam m px py n := by
      rw [hFp]
      calc
        ((px : ℂ) + I * (py : ℂ)) ^ 2 / ((√2 : ℂ) * energy2D m px py * (energy2D m px py + m)) *
            kPlusOp lam (anyonScalarCoeff lam m px py) n
            = (((px : ℂ) + I * (py : ℂ)) /
                ((√2 : ℂ) * energy2D m px py * (energy2D m px py + m))) *
                (((px : ℂ) + I * (py : ℂ)) * kPlusOp lam (anyonScalarCoeff lam m px py) n) := by
              ring
        _ = (((px : ℂ) + I * (py : ℂ)) /
                ((√2 : ℂ) * energy2D m px py * (energy2D m px py + m))) *
              ((n : ℂ) * (energy2D m px py + m) * anyonScalarCoeff lam m px py n) := by rw [hp]
        _ = (n : ℂ) * (((px : ℂ) + I * (py : ℂ)) / ((√2 : ℂ) * energy2D m px py)) *
              anyonScalarCoeff lam m px py n := by
            field_simp
    have h2 : (spinOneVector m px py 1 - I * spinOneVector m px py 2) *
        kMinusOp lam (anyonScalarCoeff lam m px py) n =
        ((2 * lam + n : ℝ) : ℂ) * (((px : ℂ) + I * (py : ℂ)) / ((√2 : ℂ) * energy2D m px py)) *
          anyonScalarCoeff lam m px py n := by
      rw [hFm, kMinusOp_apply]
      have hrec := sqrt_mul_anyonScalarCoeff_succ_eq hlam_pos m px py n
      calc
        ((energy2D m px py : ℂ) + m) / ((√2 : ℂ) * energy2D m px py) *
            ((√((2 * lam + n) * (n + 1)) : ℂ) * anyonScalarCoeff lam m px py (n + 1))
            = ((energy2D m px py : ℂ) + m) / ((√2 : ℂ) * energy2D m px py) *
                (((2 * lam + n : ℝ) : ℂ) *
                  (((px : ℂ) + I * (py : ℂ)) / (energy2D m px py + m)) *
                  anyonScalarCoeff lam m px py n) := by rw [hrec]
        _ = ((2 * lam + n : ℝ) : ℂ) *
              (((px : ℂ) + I * (py : ℂ)) / ((√2 : ℂ) * energy2D m px py)) *
              anyonScalarCoeff lam m px py n := by
            field_simp
    have hsub : spinOneVector m px py 0 * kZeroOp lam (anyonScalarCoeff lam m px py) n -
        spinOneVector m px py 1 * kOneOp lam (anyonScalarCoeff lam m px py) n -
        spinOneVector m px py 2 * kTwoOp lam (anyonScalarCoeff lam m px py) n =
        spinOneVector m px py 0 * kZeroOp lam (anyonScalarCoeff lam m px py) n -
          (1 / 2 : ℂ) * ((spinOneVector m px py 1 + I * spinOneVector m px py 2) *
              kPlusOp lam (anyonScalarCoeff lam m px py) n +
            (spinOneVector m px py 1 - I * spinOneVector m px py 2) *
              kMinusOp lam (anyonScalarCoeff lam m px py) n) := by
      linear_combination -hlin
    rw [hsub, h1, h2, kZeroOp_apply, spinOneVector_apply_zero hm]
    push_cast
    ring

/-- Action of `P ⋅ (K + j)` on an infinite-component field `ψ : ℕ → Fin 3 → ℂ`
(`EPL_clean.tex:124`). -/
noncomputable def pDotKPlusJ (lam m px py : ℝ) (ψ : ℕ → Fin 3 → ℂ) (n : ℕ) (a : Fin 3) : ℂ :=
  (energy2D m px py : ℂ) * (kZeroOp lam (fun k ↦ ψ k a) n + spinOneJ 0 (ψ n) a) -
    (px : ℂ) * (kOneOp lam (fun k ↦ ψ k a) n + spinOneJ 1 (ψ n) a) -
    (py : ℂ) * (kTwoOp lam (fun k ↦ ψ k a) n + spinOneJ 2 (ψ n) a)

/-- Unapplied definitional equality for `pDotKPlusJ`. -/
theorem pDotKPlusJ_def :
    pDotKPlusJ = fun lam m px py ψ n a ↦
      (energy2D m px py : ℂ) * (kZeroOp lam (fun k ↦ ψ k a) n + spinOneJ 0 (ψ n) a) -
        (px : ℂ) * (kOneOp lam (fun k ↦ ψ k a) n + spinOneJ 1 (ψ n) a) -
        (py : ℂ) * (kTwoOp lam (fun k ↦ ψ k a) n + spinOneJ 2 (ψ n) a) := by
  funext lam m px py ψ n a
  rw [pDotKPlusJ]

/-- Evaluation formula for `pDotKPlusJ`. -/
@[simp]
theorem pDotKPlusJ_apply (lam m px py : ℝ) (ψ : ℕ → Fin 3 → ℂ) (n : ℕ) (a : Fin 3) :
    pDotKPlusJ lam m px py ψ n a =
      (energy2D m px py : ℂ) * (kZeroOp lam (fun k ↦ ψ k a) n + spinOneJ 0 (ψ n) a) -
        (px : ℂ) * (kOneOp lam (fun k ↦ ψ k a) n + spinOneJ 1 (ψ n) a) -
        (py : ℂ) * (kTwoOp lam (fun k ↦ ψ k a) n + spinOneJ 2 (ψ n) a) := by
  rw [pDotKPlusJ]

/-- Subsidiary constraint operator `(D_a ψ^a)_n = ∑_{a,b,c} ε_{abc} P^b (K^c ψ^a)_n`
(`EPL_clean.tex:124`). -/
noncomputable def subsidiaryConstraint (lam m px py : ℝ) (ψ : ℕ → Fin 3 → ℂ) (n : ℕ) : ℂ :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
    (leviCivita3 a b c : ℂ) * momentum3 m px py b * kVecOp lam c (fun k ↦ ψ k a) n

/-- Unapplied definitional equality for `subsidiaryConstraint`. -/
theorem subsidiaryConstraint_def :
    subsidiaryConstraint = fun lam m px py ψ n ↦
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (leviCivita3 a b c : ℂ) * momentum3 m px py b * kVecOp lam c (fun k ↦ ψ k a) n := by
  funext lam m px py ψ n
  rw [subsidiaryConstraint]

/-- Evaluation formula for `subsidiaryConstraint`. -/
@[simp]
theorem subsidiaryConstraint_apply (lam m px py : ℝ) (ψ : ℕ → Fin 3 → ℂ) (n : ℕ) :
    subsidiaryConstraint lam m px py ψ n =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (leviCivita3 a b c : ℂ) * momentum3 m px py b * kVecOp lam c (fun k ↦ ψ k a) n := by
  rw [subsidiaryConstraint]

/-- Jackiw-Nair dynamical equation (`EPL_clean.tex:124`):
`(P ⋅ (K + j) f)_n^a + m (1 - λ) f_n^a = 0` for all `0 ≤ λ`, `0 < m`, `n : ℕ`, `a : Fin 3`. -/
theorem anyonWavefunction_jackiwNair {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) (n : ℕ) (a : Fin 3) :
    pDotKPlusJ lam m px py (anyonWavefunction lam m px py) n a +
        ((m * (1 - lam) : ℝ) : ℂ) * anyonWavefunction lam m px py n a = 0 := by
  rw [pDotKPlusJ_apply]
  have hcol : (fun k ↦ anyonWavefunction lam m px py k a) =
      spinOneVector m px py a • anyonScalarCoeff lam m px py := by
    funext k
    rw [anyonWavefunction_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hrow : anyonWavefunction lam m px py n =
      anyonScalarCoeff lam m px py n • spinOneVector m px py := by
    funext b
    rw [anyonWavefunction_apply, Pi.smul_apply, smul_eq_mul]
  have hj := congrFun (spinOneJ_jackiwNair hm px py) a
  have hk := pDotK_anyonScalarCoeff hlam hm px py n
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
  rw [hcol, hrow, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hj' : (energy2D m px py : ℂ) * spinOneJ 0 (spinOneVector m px py) a -
      (px : ℂ) * spinOneJ 1 (spinOneVector m px py) a -
      (py : ℂ) * spinOneJ 2 (spinOneVector m px py) a +
      (m : ℂ) * spinOneVector m px py a = 0 := hj
  have hmass : ((m * (1 - lam) : ℝ) : ℂ) = (m : ℂ) - ((lam * m : ℝ) : ℂ) := by
    push_cast; ring
  rw [hmass]
  linear_combination spinOneVector m px py a * hk + anyonScalarCoeff lam m px py n * hj'

/-- Jackiw-Nair subsidiary constraint `(D_a f^a)_n = 0` (`EPL_clean.tex:124`) for
all `0 ≤ λ`, `0 < m`, `n : ℕ`. -/
theorem anyonWavefunction_subsidiary {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m)
    (px py : ℝ) (n : ℕ) :
    subsidiaryConstraint lam m px py (anyonWavefunction lam m px py) n = 0 := by
  rw [subsidiaryConstraint_apply]
  have hcol : ∀ a : Fin 3, (fun k ↦ anyonWavefunction lam m px py k a) =
      spinOneVector m px py a • anyonScalarCoeff lam m px py := fun a ↦ by
    funext k
    rw [anyonWavefunction_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  simp_rw [hcol, map_smul, Pi.smul_apply, smul_eq_mul]
  have hj0 : (py : ℂ) * spinOneVector m px py 1 - (px : ℂ) * spinOneVector m px py 2 =
      -I * (m : ℂ) * spinOneVector m px py 0 := by
    have h := spinOneVector_jackiwNair hm px py 0
    simp only [Fin.sum_univ_three, Fin.isValue, leviCivita3, momentum3Down_zero,
      momentum3Down_one, momentum3Down_two, lower3_zero, lower3_one, lower3_two] at h
    norm_num at h
    linear_combination I * h + ((py : ℂ) * spinOneVector m px py 1 -
      (px : ℂ) * spinOneVector m px py 2) * Complex.I_sq
  have hj1 : (energy2D m px py : ℂ) * spinOneVector m px py 2 -
      (py : ℂ) * spinOneVector m px py 0 = I * (m : ℂ) * spinOneVector m px py 1 := by
    have h := spinOneVector_jackiwNair hm px py 1
    simp only [Fin.sum_univ_three, Fin.isValue, leviCivita3, momentum3Down_zero,
      momentum3Down_one, momentum3Down_two, lower3_zero, lower3_one, lower3_two] at h
    norm_num at h
    linear_combination -I * h + ((energy2D m px py : ℂ) * spinOneVector m px py 2 -
      (py : ℂ) * spinOneVector m px py 0) * Complex.I_sq
  have hj2 : (px : ℂ) * spinOneVector m px py 0 -
      (energy2D m px py : ℂ) * spinOneVector m px py 1 = I * (m : ℂ) * spinOneVector m px py 2 := by
    have h := spinOneVector_jackiwNair hm px py 2
    simp only [Fin.sum_univ_three, Fin.isValue, leviCivita3, momentum3Down_zero,
      momentum3Down_one, momentum3Down_two, lower3_zero, lower3_one, lower3_two] at h
    norm_num at h
    linear_combination -I * h + ((px : ℂ) * spinOneVector m px py 0 -
      (energy2D m px py : ℂ) * spinOneVector m px py 1) * Complex.I_sq
  have hsum :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (leviCivita3 a b c : ℂ) * momentum3 m px py b *
          (spinOneVector m px py a * kVecOp lam c (anyonScalarCoeff lam m px py) n)) =
      ((py : ℂ) * spinOneVector m px py 1 - (px : ℂ) * spinOneVector m px py 2) *
          kZeroOp lam (anyonScalarCoeff lam m px py) n +
        ((energy2D m px py : ℂ) * spinOneVector m px py 2 - (py : ℂ) * spinOneVector m px py 0) *
          kOneOp lam (anyonScalarCoeff lam m px py) n +
        ((px : ℂ) * spinOneVector m px py 0 - (energy2D m px py : ℂ) * spinOneVector m px py 1) *
          kTwoOp lam (anyonScalarCoeff lam m px py) n := by
    simp [Fin.sum_univ_three, leviCivita3]
    ring
  rw [hsum, hj0, hj1, hj2]
  have hk := spinOneVector_minkowski_kVecOp_anyonScalarCoeff hlam hm px py n
  linear_combination -(I * (m : ℂ)) * hk

end Papers.arxiv_2107_09342

end
