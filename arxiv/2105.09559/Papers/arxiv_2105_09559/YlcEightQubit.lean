module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyeokjea Kwon, Joonwoo Bae, "Quantum
   Amplitude Amplification Operators", arXiv:2105.09559, https://arxiv.org/abs/2105.09559, DOI:
   https://doi.org/10.1103/PhysRevA.104.062438. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2105_09559.Defs
public import Papers.arxiv_2105_09559.Proposition1
public import Papers.arxiv_2105_09559.Proposition2
public import Papers.arxiv_2105_09559.FixedPointComparison
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 8-Qubit YLC Fixed-Point Negative Increment Certificate and Joint Non-Vacuity Witnesses

Rigorous rational certification of the 8-qubit (`N = 256`, `ℓ = 21`, `L = 43`, `δ = 0.316`)
Yoder–Low–Chuang fixed-point search trajectory (Comparison section `main.tex:359`, Table 1, Table 2)
and joint non-vacuity / demonstration witnesses (`main.tex:386-409`, Figs. 5–6) of Hyeokjea Kwon
and Joonwoo Bae, *Quantum Amplitude Amplification Operators* (`arXiv:2105.09559`).

## Main results

* `ylc_eight_qubit_step10_neg_increment`: certified proof on `Cslib.Quantum.Qubits 8` that the 10th
  step of `ylcParams 21 (316 / 1000)` decreases target detection probability by more than `0.07`
  (numerically `Δ₁₀ ≈ -0.1007`, matching Table 1 and Table 2).
* `ylc_eight_qubit_not_qaao_sequence`: main negative theorem of the Comparison section — the
  8-qubit YLC fixed-point search algorithm is NOT a sequence of QAAOs (`¬ IsQAAOSequence`).
* `nonvacuity_three_qubit_witness`: joint non-vacuity witness on `Cslib.Quantum.Qubits 3` (`N = 8`,
  target `|110⟩`, Figs. 5–6), inhabiting `IsQAAO`, Proposition 2 exact 2-query search, and
  near-optimal `G(3.00, -2.98)` (Fig. 6(A)).
* `nonvacuity_eight_qubit_witness`: joint 8-qubit contrast between Proposition 2 exact search
  (`measureProb = 1`) and YLC (`¬ IsQAAOSequence`).
-/

public section

namespace Papers.arxiv_2105_09559

open scoped Real InnerProductSpace

/-! ### Private rational-certification helpers for 8-qubit YLC (`N = 256, L = 43, δ = 0.316`) -/

/-- The Cayley/Weierstrass map `x ↦ ((x² - 1)/(x² + 1)) + ((-2 x)/(x² + 1)) i` is 2-Lipschitz. -/
private theorem cayley_lipschitz (x y : ℝ) :
    ‖((((x ^ 2 - 1) / (x ^ 2 + 1) : ℝ) : ℂ) + (((-2 * x) / (x ^ 2 + 1) : ℝ) : ℂ) * Complex.I) -
      ((((y ^ 2 - 1) / (y ^ 2 + 1) : ℝ) : ℂ) +
        (((-2 * y) / (y ^ 2 + 1) : ℝ) : ℂ) * Complex.I)‖ ≤ 2 * |x - y| := by
  have hx : 0 < x ^ 2 + 1 := by positivity
  have hy : 0 < y ^ 2 + 1 := by positivity
  set z : ℂ :=
    ((((x ^ 2 - 1) / (x ^ 2 + 1) - (y ^ 2 - 1) / (y ^ 2 + 1) : ℝ) : ℂ)) +
      ((((-2 * x) / (x ^ 2 + 1) - (-2 * y) / (y ^ 2 + 1) : ℝ) : ℂ)) * Complex.I
  have hz_eq :
      ((((x ^ 2 - 1) / (x ^ 2 + 1) : ℝ) : ℂ) + (((-2 * x) / (x ^ 2 + 1) : ℝ) : ℂ) * Complex.I) -
      ((((y ^ 2 - 1) / (y ^ 2 + 1) : ℝ) : ℂ) +
        (((-2 * y) / (y ^ 2 + 1) : ℝ) : ℂ) * Complex.I) = z := by
    simp only [z]; push_cast; ring
  rw [hz_eq]
  have hnormSq : Complex.normSq z =
      4 * (x - y) ^ 2 / ((x ^ 2 + 1) * (y ^ 2 + 1)) := by
    simp only [z, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, zero_add]
    field_simp [hx.ne', hy.ne']
    ring
  have hsq_le : ‖z‖ ^ 2 ≤ (2 * |x - y|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hnormSq, mul_pow, sq_abs]
    have hprod_ge : 1 ≤ (x ^ 2 + 1) * (y ^ 2 + 1) := by nlinarith [sq_nonneg x, sq_nonneg y]
    rw [div_le_iff₀ (mul_pos hx hy)]
    nlinarith [sq_nonneg (x - y)]
  nlinarith only [hsq_le, norm_nonneg z, abs_nonneg (x - y)]

/-- `L¹` upper bound on the norm of a complex number `a + b i`. -/
private theorem complex_norm_le_abs_re_add_abs_im (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ |a| + |b| := by
  calc ‖(a : ℂ) + (b : ℂ) * Complex.I‖
      ≤ ‖(a : ℂ)‖ + ‖(b : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |a| + |b| := by simp

/-- Degree-9 Taylor polynomial for `sin`. -/
private noncomputable def sinPoly9 (q : ℝ) : ℝ :=
  q - q ^ 3 / 6 + q ^ 5 / 120 - q ^ 7 / 5040 + q ^ 9 / 362880

/-- Degree-8 Taylor polynomial for `cos`. -/
private noncomputable def cosPoly8 (q : ℝ) : ℝ :=
  1 - q ^ 2 / 2 + q ^ 4 / 24 - q ^ 6 / 720 + q ^ 8 / 40320

/-- Uniform `sin` and `cos` bracket on `u = k * π / 86` via `CslibFrontier`'s
`Real.sin_bound_ten` and `Real.cos_bound_ten`. -/
private theorem sin_cos_bracket_k {k : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hlo : (k : ℝ) * (3141592 / 1000000) / 86 ≥ q - (3 / 50000 - q ^ 10 * (11 / 36288000)))
    (hhi : (k : ℝ) * (3141593 / 1000000) / 86 ≤ q + (3 / 50000 - q ^ 10 * (11 / 36288000))) :
    |Real.sin ((k : ℝ) * Real.pi / 86) - sinPoly9 q| ≤ 3 / 50000 ∧
      |Real.cos ((k : ℝ) * Real.pi / 86) - cosPoly8 q| ≤ 3 / 50000 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  have hkn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hu_lo : (k : ℝ) * (3141592 / 1000000) / 86 ≤ (k : ℝ) * Real.pi / 86 := by nlinarith
  have hu_hi : (k : ℝ) * Real.pi / 86 ≤ (k : ℝ) * (3141593 / 1000000) / 86 := by nlinarith
  have hdu : |(k : ℝ) * Real.pi / 86 - q| ≤ 3 / 50000 - q ^ 10 * (11 / 36288000) := by
    rw [abs_le]
    constructor <;> linarith
  have habs_q : |q| ≤ 1 := by rw [abs_of_nonneg hq0]; exact hq1
  have hsin_ten := Real.sin_bound_ten habs_q
  have hcos_ten := Real.cos_bound_ten habs_q
  rw [abs_of_nonneg hq0] at hsin_ten hcos_ten
  constructor
  · calc |Real.sin ((k : ℝ) * Real.pi / 86) - sinPoly9 q|
        = |(Real.sin ((k : ℝ) * Real.pi / 86) - Real.sin q) + (Real.sin q - sinPoly9 q)| := by
          ring_nf
      _ ≤ |Real.sin ((k : ℝ) * Real.pi / 86) - Real.sin q| + |Real.sin q - sinPoly9 q| :=
          abs_add_le _ _
      _ ≤ |(k : ℝ) * Real.pi / 86 - q| + q ^ 10 * (11 / 36288000) :=
          add_le_add (Real.abs_sin_sub_sin_le _ _) hsin_ten
      _ ≤ 3 / 50000 := by linarith
  · calc |Real.cos ((k : ℝ) * Real.pi / 86) - cosPoly8 q|
        = |(Real.cos ((k : ℝ) * Real.pi / 86) - Real.cos q) + (Real.cos q - cosPoly8 q)| := by
          ring_nf
      _ ≤ |Real.cos ((k : ℝ) * Real.pi / 86) - Real.cos q| + |Real.cos q - cosPoly8 q| :=
          abs_add_le _ _
      _ ≤ |(k : ℝ) * Real.pi / 86 - q| + q ^ 10 * (11 / 36288000) :=
          add_le_add (Real.abs_cos_sub_cos_le _ _) hcos_ten
      _ ≤ 3 / 50000 := by linarith

/-- Master helper to bound `‖exp(-i * ylcAlpha 43 (316/1000) j) - (zr + zi * i)‖ ≤ rad` from
rational bounds on `x = tan(2 π j / 43) √(1 - η²)`. -/
private theorem ylc_exp_approx_of_x_bounds {j : ℕ} {xl xu xr zr zi rad : ℝ}
    (hx_ne : Real.tan (2 * Real.pi * (j : ℝ) / (43 : ℝ)) *
        Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2) ≠ 0)
    (hxl : xl ≤ Real.tan (2 * Real.pi * (j : ℝ) / (43 : ℝ)) *
        Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2))
    (hxu : Real.tan (2 * Real.pi * (j : ℝ) / (43 : ℝ)) *
        Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2) ≤ xu)
    (hbd1 : 2 * (xr - xl) + |(xr ^ 2 - 1) / (xr ^ 2 + 1) - zr| +
        |(-2 * xr) / (xr ^ 2 + 1) - zi| ≤ rad)
    (hbd2 : 2 * (xu - xr) + |(xr ^ 2 - 1) / (xr ^ 2 + 1) - zr| +
        |(-2 * xr) / (xr ^ 2 + 1) - zi| ≤ rad) :
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) j : ℝ) : ℂ)) -
        ((zr : ℂ) + (zi : ℂ) * Complex.I)‖ ≤ rad := by
  set x := Real.tan (2 * Real.pi * (j : ℝ) / (43 : ℝ)) *
    Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2)
  rw [ylcAlpha_eq, Nat.cast_ofNat, exp_neg_I_two_arctan_inv hx_ne]
  set zx : ℂ := (((x ^ 2 - 1) / (x ^ 2 + 1) : ℝ) : ℂ) +
    (((-2 * x) / (x ^ 2 + 1) : ℝ) : ℂ) * Complex.I
  set zxr : ℂ := (((xr ^ 2 - 1) / (xr ^ 2 + 1) : ℝ) : ℂ) +
    (((-2 * xr) / (xr ^ 2 + 1) : ℝ) : ℂ) * Complex.I
  set zapp : ℂ := (zr : ℂ) + (zi : ℂ) * Complex.I
  have h1 : ‖zx - zxr‖ ≤ 2 * |x - xr| := cayley_lipschitz x xr
  have h2 : ‖zxr - zapp‖ ≤ |(xr ^ 2 - 1) / (xr ^ 2 + 1) - zr| +
      |(-2 * xr) / (xr ^ 2 + 1) - zi| := by
    have heq : zxr - zapp =
        (((xr ^ 2 - 1) / (xr ^ 2 + 1) - zr : ℝ) : ℂ) +
          (((-2 * xr) / (xr ^ 2 + 1) - zi : ℝ) : ℂ) * Complex.I := by
      simp only [zxr, zapp]; push_cast; ring
    rw [heq]
    exact complex_norm_le_abs_re_add_abs_im _ _
  have habs_x : |x - xr| ≤ max (xr - xl) (xu - xr) := by
    rw [abs_le]
    constructor
    · linarith [le_max_left (xr - xl) (xu - xr)]
    · linarith [le_max_right (xr - xl) (xu - xr)]
  have hmax : 2 * max (xr - xl) (xu - xr) + |(xr ^ 2 - 1) / (xr ^ 2 + 1) - zr| +
      |(-2 * xr) / (xr ^ 2 + 1) - zi| ≤ rad := by
    rcases max_cases (xr - xl) (xu - xr) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
  calc ‖zx - zapp‖ = ‖(zx - zxr) + (zxr - zapp)‖ := by ring_nf
    _ ≤ ‖zx - zxr‖ + ‖zxr - zapp‖ := norm_add_le _ _
    _ ≤ 2 * |x - xr| + (|(xr ^ 2 - 1) / (xr ^ 2 + 1) - zr| +
        |(-2 * xr) / (xr ^ 2 + 1) - zi|) := add_le_add h1 h2
    _ ≤ rad := by linarith

/-- Quadrant-1 (`1 ≤ j ≤ 5`) YLC phase approximation lemma. -/
private theorem ylc_z_approx_q1 {j : ℕ} {q xr zr zi rad : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hlo : ((4 * j : ℕ) : ℝ) * (3141592 / 1000000) / 86 ≥
        q - (3 / 50000 - q ^ 10 * (11 / 36288000)))
    (hhi : ((4 * j : ℕ) : ℝ) * (3141593 / 1000000) / 86 ≤
        q + (3 / 50000 - q ^ 10 * (11 / 36288000)))
    (hsl : 0 < sinPoly9 q - 3 / 50000) (hcl : 0 < cosPoly8 q - 3 / 50000)
    (hbd1 : 2 * (xr - (sinPoly9 q - 3 / 50000) / (cosPoly8 q + 3 / 50000) * (4227 / 100000)) +
        |(xr ^ 2 - 1) / (xr ^ 2 + 1) - zr| + |(-2 * xr) / (xr ^ 2 + 1) - zi| ≤ rad)
    (hbd2 : 2 * ((sinPoly9 q + 3 / 50000) / (cosPoly8 q - 3 / 50000) * (4229 / 100000) - xr) +
        |(xr ^ 2 - 1) / (xr ^ 2 + 1) - zr| + |(-2 * xr) / (xr ^ 2 + 1) - zi| ≤ rad) :
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) j : ℝ) : ℂ)) -
        ((zr : ℂ) + (zi : ℂ) * Complex.I)‖ ≤ rad := by
  have hang : 2 * Real.pi * (j : ℝ) / 43 = ((4 * j : ℕ) : ℝ) * Real.pi / 86 := by
    push_cast; ring
  obtain ⟨hs, hc⟩ := sin_cos_bracket_k hq0 hq1 hlo hhi
  rw [abs_le] at hs hc
  have hs_pos : 0 < Real.sin (((4 * j : ℕ) : ℝ) * Real.pi / 86) := by linarith
  have hc_pos : 0 < Real.cos (((4 * j : ℕ) : ℝ) * Real.pi / 86) := by linarith
  have ht_lo : (sinPoly9 q - 3 / 50000) / (cosPoly8 q + 3 / 50000) ≤
      Real.tan (2 * Real.pi * (j : ℝ) / 43) := by
    rw [hang, Real.tan_eq_sin_div_cos, div_le_div_iff₀ (by linarith) hc_pos]
    nlinarith
  have ht_hi : Real.tan (2 * Real.pi * (j : ℝ) / 43) ≤
      (sinPoly9 q + 3 / 50000) / (cosPoly8 q - 3 / 50000) := by
    rw [hang, Real.tan_eq_sin_div_cos, div_le_div_iff₀ hc_pos hcl]
    nlinarith
  obtain ⟨hs_lo, hs_hi⟩ := ylc_eta_eight_qubit_bounds
  have ht_pos : 0 < Real.tan (2 * Real.pi * (j : ℝ) / 43) := by
    rw [hang, Real.tan_eq_sin_div_cos]; exact div_pos hs_pos hc_pos
  have hx_lo : (sinPoly9 q - 3 / 50000) / (cosPoly8 q + 3 / 50000) * (4227 / 100000) ≤
      Real.tan (2 * Real.pi * (j : ℝ) / 43) * Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2) :=
    mul_le_mul ht_lo hs_lo (by norm_num) (le_of_lt ht_pos)
  have hx_hi : Real.tan (2 * Real.pi * (j : ℝ) / 43) * Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2) ≤
      (sinPoly9 q + 3 / 50000) / (cosPoly8 q - 3 / 50000) * (4229 / 100000) :=
    mul_le_mul ht_hi hs_hi (Real.sqrt_nonneg _) (div_nonneg (by linarith) (le_of_lt hcl))
  exact ylc_exp_approx_of_x_bounds (mul_pos ht_pos (by linarith)).ne' hx_lo hx_hi hbd1 hbd2

/-- Quadrant-2 (`6 ≤ j ≤ 10`) YLC phase approximation lemma. -/
private theorem ylc_z_approx_q2 {j k : ℕ} (hjk : 4 * j + k = 43) {q xr zr zi rad : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hlo : (k : ℝ) * (3141592 / 1000000) / 86 ≥ q - (3 / 50000 - q ^ 10 * (11 / 36288000)))
    (hhi : (k : ℝ) * (3141593 / 1000000) / 86 ≤ q + (3 / 50000 - q ^ 10 * (11 / 36288000)))
    (hsl : 0 < sinPoly9 q - 3 / 50000) (hcl : 0 < cosPoly8 q - 3 / 50000)
    (hbd1 : 2 * (xr - (cosPoly8 q - 3 / 50000) / (sinPoly9 q + 3 / 50000) * (4227 / 100000)) +
        |(xr ^ 2 - 1) / (xr ^ 2 + 1) - zr| + |(-2 * xr) / (xr ^ 2 + 1) - zi| ≤ rad)
    (hbd2 : 2 * ((cosPoly8 q + 3 / 50000) / (sinPoly9 q - 3 / 50000) * (4229 / 100000) - xr) +
        |(xr ^ 2 - 1) / (xr ^ 2 + 1) - zr| + |(-2 * xr) / (xr ^ 2 + 1) - zi| ≤ rad) :
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) j : ℝ) : ℂ)) -
        ((zr : ℂ) + (zi : ℂ) * Complex.I)‖ ≤ rad := by
  have hang : 2 * Real.pi * (j : ℝ) / 43 = Real.pi / 2 - (k : ℝ) * Real.pi / 86 := by
    have hk : (k : ℝ) = 43 - 4 * (j : ℝ) := by
      have : (4 * j + k : ℝ) = 43 := by exact_mod_cast hjk
      linarith
    rw [hk]; ring
  have htan_eq : Real.tan (2 * Real.pi * (j : ℝ) / 43) =
      Real.cos ((k : ℝ) * Real.pi / 86) / Real.sin ((k : ℝ) * Real.pi / 86) := by
    rw [hang, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  obtain ⟨hs, hc⟩ := sin_cos_bracket_k hq0 hq1 hlo hhi
  rw [abs_le] at hs hc
  have hs_pos : 0 < Real.sin ((k : ℝ) * Real.pi / 86) := by linarith
  have hc_pos : 0 < Real.cos ((k : ℝ) * Real.pi / 86) := by linarith
  have ht_lo : (cosPoly8 q - 3 / 50000) / (sinPoly9 q + 3 / 50000) ≤
      Real.tan (2 * Real.pi * (j : ℝ) / 43) := by
    rw [htan_eq, div_le_div_iff₀ (by linarith) hs_pos]; nlinarith
  have ht_hi : Real.tan (2 * Real.pi * (j : ℝ) / 43) ≤
      (cosPoly8 q + 3 / 50000) / (sinPoly9 q - 3 / 50000) := by
    rw [htan_eq, div_le_div_iff₀ hs_pos hsl]; nlinarith
  obtain ⟨hs_lo, hs_hi⟩ := ylc_eta_eight_qubit_bounds
  have ht_pos : 0 < Real.tan (2 * Real.pi * (j : ℝ) / 43) := by
    rw [htan_eq]; exact div_pos hc_pos hs_pos
  have hx_lo : (cosPoly8 q - 3 / 50000) / (sinPoly9 q + 3 / 50000) * (4227 / 100000) ≤
      Real.tan (2 * Real.pi * (j : ℝ) / 43) * Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2) :=
    mul_le_mul ht_lo hs_lo (by norm_num) (le_of_lt ht_pos)
  have hx_hi : Real.tan (2 * Real.pi * (j : ℝ) / 43) * Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2) ≤
      (cosPoly8 q + 3 / 50000) / (sinPoly9 q - 3 / 50000) * (4229 / 100000) :=
    mul_le_mul ht_hi hs_hi (Real.sqrt_nonneg _) (div_nonneg (by linarith) (le_of_lt hsl))
  exact ylc_exp_approx_of_x_bounds (mul_pos ht_pos (by linarith)).ne' hx_lo hx_hi hbd1 hbd2

/-- Quadrant-3 (`12 ≤ j ≤ 16`) YLC phase approximation lemma. -/
private theorem ylc_z_approx_q3 {j k : ℕ} (hjk : 43 + k = 4 * j) {q xr zr zi rad : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hlo : (k : ℝ) * (3141592 / 1000000) / 86 ≥ q - (3 / 50000 - q ^ 10 * (11 / 36288000)))
    (hhi : (k : ℝ) * (3141593 / 1000000) / 86 ≤ q + (3 / 50000 - q ^ 10 * (11 / 36288000)))
    (hsl : 0 < sinPoly9 q - 3 / 50000) (hcl : 0 < cosPoly8 q - 3 / 50000)
    (hbd1 : 2 * (xr - (-((cosPoly8 q + 3 / 50000) / (sinPoly9 q - 3 / 50000) * (4229 / 100000)))) +
        |(xr ^ 2 - 1) / (xr ^ 2 + 1) - zr| + |(-2 * xr) / (xr ^ 2 + 1) - zi| ≤ rad)
    (hbd2 : 2 * (-((cosPoly8 q - 3 / 50000) / (sinPoly9 q + 3 / 50000) * (4227 / 100000)) - xr) +
        |(xr ^ 2 - 1) / (xr ^ 2 + 1) - zr| + |(-2 * xr) / (xr ^ 2 + 1) - zi| ≤ rad) :
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) j : ℝ) : ℂ)) -
        ((zr : ℂ) + (zi : ℂ) * Complex.I)‖ ≤ rad := by
  have hang : 2 * Real.pi * (j : ℝ) / 43 = (k : ℝ) * Real.pi / 86 + Real.pi / 2 := by
    have hk : (k : ℝ) = 4 * (j : ℝ) - 43 := by
      have : (43 + k : ℝ) = 4 * j := by exact_mod_cast hjk
      linarith
    rw [hk]; ring
  have htan_eq : Real.tan (2 * Real.pi * (j : ℝ) / 43) =
      -(Real.cos ((k : ℝ) * Real.pi / 86) / Real.sin ((k : ℝ) * Real.pi / 86)) := by
    rw [hang, Real.tan_eq_sin_div_cos, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, div_neg]
  obtain ⟨hs, hc⟩ := sin_cos_bracket_k hq0 hq1 hlo hhi
  rw [abs_le] at hs hc
  have hs_pos : 0 < Real.sin ((k : ℝ) * Real.pi / 86) := by linarith
  have hc_pos : 0 < Real.cos ((k : ℝ) * Real.pi / 86) := by linarith
  have hpos_lo : (cosPoly8 q - 3 / 50000) / (sinPoly9 q + 3 / 50000) ≤
      Real.cos ((k : ℝ) * Real.pi / 86) / Real.sin ((k : ℝ) * Real.pi / 86) := by
    rw [div_le_div_iff₀ (by linarith) hs_pos]; nlinarith
  have hpos_hi : Real.cos ((k : ℝ) * Real.pi / 86) / Real.sin ((k : ℝ) * Real.pi / 86) ≤
      (cosPoly8 q + 3 / 50000) / (sinPoly9 q - 3 / 50000) := by
    rw [div_le_div_iff₀ hs_pos hsl]; nlinarith
  obtain ⟨hs_lo, hs_hi⟩ := ylc_eta_eight_qubit_bounds
  have hpos_t : 0 < Real.cos ((k : ℝ) * Real.pi / 86) / Real.sin ((k : ℝ) * Real.pi / 86) :=
    div_pos hc_pos hs_pos
  have hp_lo : (cosPoly8 q - 3 / 50000) / (sinPoly9 q + 3 / 50000) * (4227 / 100000) ≤
      (Real.cos ((k : ℝ) * Real.pi / 86) / Real.sin ((k : ℝ) * Real.pi / 86)) *
        Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2) :=
    mul_le_mul hpos_lo hs_lo (by norm_num) (le_of_lt hpos_t)
  have hp_hi : (Real.cos ((k : ℝ) * Real.pi / 86) / Real.sin ((k : ℝ) * Real.pi / 86)) *
        Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2) ≤
      (cosPoly8 q + 3 / 50000) / (sinPoly9 q - 3 / 50000) * (4229 / 100000) :=
    mul_le_mul hpos_hi hs_hi (Real.sqrt_nonneg _) (div_nonneg (by linarith) (le_of_lt hsl))
  have hx_lo : -((cosPoly8 q + 3 / 50000) / (sinPoly9 q - 3 / 50000) * (4229 / 100000)) ≤
      Real.tan (2 * Real.pi * (j : ℝ) / 43) * Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2) := by
    rw [htan_eq, neg_mul]; linarith
  have hx_hi : Real.tan (2 * Real.pi * (j : ℝ) / 43) * Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2) ≤
      -((cosPoly8 q - 3 / 50000) / (sinPoly9 q + 3 / 50000) * (4227 / 100000)) := by
    rw [htan_eq, neg_mul]; linarith
  have hx_ne : Real.tan (2 * Real.pi * (j : ℝ) / 43) *
      Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2) ≠ 0 := by
    rw [htan_eq, neg_mul]
    exact (neg_neg_of_pos (mul_pos hpos_t (by linarith))).ne
  exact ylc_exp_approx_of_x_bounds hx_ne hx_lo hx_hi hbd1 hbd2

/-- Quadrant-4 (`17 ≤ j ≤ 21`) YLC phase approximation lemma. -/
private theorem ylc_z_approx_q4 {j k : ℕ} (hjk : 4 * j + k = 86) {q xr zr zi rad : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hlo : (k : ℝ) * (3141592 / 1000000) / 86 ≥ q - (3 / 50000 - q ^ 10 * (11 / 36288000)))
    (hhi : (k : ℝ) * (3141593 / 1000000) / 86 ≤ q + (3 / 50000 - q ^ 10 * (11 / 36288000)))
    (hsl : 0 < sinPoly9 q - 3 / 50000) (hcl : 0 < cosPoly8 q - 3 / 50000)
    (hbd1 : 2 * (xr - (-((sinPoly9 q + 3 / 50000) / (cosPoly8 q - 3 / 50000) * (4229 / 100000)))) +
        |(xr ^ 2 - 1) / (xr ^ 2 + 1) - zr| + |(-2 * xr) / (xr ^ 2 + 1) - zi| ≤ rad)
    (hbd2 : 2 * (-((sinPoly9 q - 3 / 50000) / (cosPoly8 q + 3 / 50000) * (4227 / 100000)) - xr) +
        |(xr ^ 2 - 1) / (xr ^ 2 + 1) - zr| + |(-2 * xr) / (xr ^ 2 + 1) - zi| ≤ rad) :
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) j : ℝ) : ℂ)) -
        ((zr : ℂ) + (zi : ℂ) * Complex.I)‖ ≤ rad := by
  have hang : 2 * Real.pi * (j : ℝ) / 43 = Real.pi - (k : ℝ) * Real.pi / 86 := by
    have hk : (k : ℝ) = 86 - 4 * (j : ℝ) := by
      have : (4 * j + k : ℝ) = 86 := by exact_mod_cast hjk
      linarith
    rw [hk]; ring
  have htan_eq : Real.tan (2 * Real.pi * (j : ℝ) / 43) =
      -(Real.sin ((k : ℝ) * Real.pi / 86) / Real.cos ((k : ℝ) * Real.pi / 86)) := by
    rw [hang, Real.tan_eq_sin_div_cos, Real.sin_pi_sub, Real.cos_pi_sub, div_neg]
  obtain ⟨hs, hc⟩ := sin_cos_bracket_k hq0 hq1 hlo hhi
  rw [abs_le] at hs hc
  have hs_pos : 0 < Real.sin ((k : ℝ) * Real.pi / 86) := by linarith
  have hc_pos : 0 < Real.cos ((k : ℝ) * Real.pi / 86) := by linarith
  have hpos_lo : (sinPoly9 q - 3 / 50000) / (cosPoly8 q + 3 / 50000) ≤
      Real.sin ((k : ℝ) * Real.pi / 86) / Real.cos ((k : ℝ) * Real.pi / 86) := by
    rw [div_le_div_iff₀ (by linarith) hc_pos]; nlinarith
  have hpos_hi : Real.sin ((k : ℝ) * Real.pi / 86) / Real.cos ((k : ℝ) * Real.pi / 86) ≤
      (sinPoly9 q + 3 / 50000) / (cosPoly8 q - 3 / 50000) := by
    rw [div_le_div_iff₀ hc_pos hcl]; nlinarith
  obtain ⟨hs_lo, hs_hi⟩ := ylc_eta_eight_qubit_bounds
  have hpos_t : 0 < Real.sin ((k : ℝ) * Real.pi / 86) / Real.cos ((k : ℝ) * Real.pi / 86) :=
    div_pos hs_pos hc_pos
  have hp_lo : (sinPoly9 q - 3 / 50000) / (cosPoly8 q + 3 / 50000) * (4227 / 100000) ≤
      (Real.sin ((k : ℝ) * Real.pi / 86) / Real.cos ((k : ℝ) * Real.pi / 86)) *
        Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2) :=
    mul_le_mul hpos_lo hs_lo (by norm_num) (le_of_lt hpos_t)
  have hp_hi : (Real.sin ((k : ℝ) * Real.pi / 86) / Real.cos ((k : ℝ) * Real.pi / 86)) *
        Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2) ≤
      (sinPoly9 q + 3 / 50000) / (cosPoly8 q - 3 / 50000) * (4229 / 100000) :=
    mul_le_mul hpos_hi hs_hi (Real.sqrt_nonneg _) (div_nonneg (by linarith) (le_of_lt hcl))
  have hx_lo : -((sinPoly9 q + 3 / 50000) / (cosPoly8 q - 3 / 50000) * (4229 / 100000)) ≤
      Real.tan (2 * Real.pi * (j : ℝ) / 43) * Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2) := by
    rw [htan_eq, neg_mul]; linarith
  have hx_hi : Real.tan (2 * Real.pi * (j : ℝ) / 43) * Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2) ≤
      -((sinPoly9 q - 3 / 50000) / (cosPoly8 q + 3 / 50000) * (4227 / 100000)) := by
    rw [htan_eq, neg_mul]; linarith
  have hx_ne : Real.tan (2 * Real.pi * (j : ℝ) / 43) *
      Real.sqrt (1 - ylcEta 43 (316 / 1000) ^ 2) ≠ 0 := by
    rw [htan_eq, neg_mul]
    exact (neg_neg_of_pos (mul_pos hpos_t (by linarith))).ne
  exact ylc_exp_approx_of_x_bounds hx_ne hx_lo hx_hi hbd1 hbd2

/-- Exact `N = 256` half-angle trig values `sin(θ₀ / 2) = 1 / 16` and `cos(θ₀ / 2) = √255 / 16`. -/
private theorem sin_cos_half_256 :
    Real.sin (uniformInitAngle 256 / 2) = 1 / 16 ∧
      Real.cos (uniformInitAngle 256 / 2) = Real.sqrt 255 / 16 := by
  constructor
  · rw [sin_half_uniformInitAngle (by norm_num)]
    have hsq : Real.sqrt (256 : ℕ) = 16 := by
      rw [Nat.cast_ofNat, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    rw [hsq, one_div]
  · rw [cos_half_uniformInitAngle 256]
    have hsub : 1 - ((256 : ℕ) : ℝ)⁻¹ = (255 : ℝ) / 256 := by norm_num
    rw [hsub, Real.sqrt_div (by norm_num)]
    have hsq : Real.sqrt 256 = 16 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    rw [hsq]

/-- Certified single-step 2D rational propagation for `N = 256`
(`|s₀⟩ = (1/16)|t⟩ + (√255/16)|t^⊥⟩`). -/
private theorem qaaoOp_rat_step_256
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    {ψ : E} {β γ ar ai br bi zbr zbi zgr zgi ar' ai' br' bi' e eb eg e' : ℝ}
    (hψ : ‖ψ - (((ar : ℂ) + (ai : ℂ) * Complex.I) • t +
        ((br : ℂ) + (bi : ℂ) * Complex.I) • tPerp)‖ ≤ e)
    (hzb : ‖Complex.exp (-Complex.I * (β : ℂ)) - ((zbr : ℂ) + (zbi : ℂ) * Complex.I)‖ ≤ eb)
    (hzg : ‖Complex.exp (-Complex.I * (γ : ℂ)) - ((zgr : ℂ) + (zgi : ℂ) * Complex.I)‖ ≤ eg)
    (hzb_norm : (zbr - 1) ^ 2 + zbi ^ 2 ≤ (21 / 10 : ℝ) ^ 2)
    (hv_norm : ar ^ 2 + ai ^ 2 + br ^ 2 + bi ^ 2 ≤ (11 / 10 : ℝ) ^ 2)
    (hw_norm : (zgr * ar - zgi * ai) ^ 2 + (zgr * ai + zgi * ar) ^ 2 + br ^ 2 + bi ^ 2 ≤
        (11 / 10 : ℝ) ^ 2)
    (herr :
      let w0r := zgr * ar - zgi * ai
      let w0i := zgr * ai + zgi * ar
      let ipr := (1 / 16 : ℝ) * w0r + (159687 / 160000 : ℝ) * br
      let ipi := (1 / 16 : ℝ) * w0i + (159687 / 160000 : ℝ) * bi
      let cr := (zbr - 1) * ipr - zbi * ipi
      let ci := (zbr - 1) * ipi + zbi * ipr
      e + (eg + eb + 7 * (1 / 500000 : ℝ)) * (11 / 10) +
        (|w0r + cr * (1 / 16) - ar'| + |w0i + ci * (1 / 16) - ai'| +
          |br + cr * (159687 / 160000) - br'| + |bi + ci * (159687 / 160000) - bi'|) ≤ e') :
    ‖qaaoOp (twoDimState t tPerp (uniformInitAngle 256) 0) t β γ ψ -
        (((ar' : ℂ) + (ai' : ℂ) * Complex.I) • t +
          ((br' : ℂ) + (bi' : ℂ) * Complex.I) • tPerp)‖ ≤ e' := by
  set s₀ := twoDimState t tPerp (uniformInitAngle 256) 0
  have hs₀_norm : ‖s₀‖ = 1 := norm_twoDimState ht htp hperp (uniformInitAngle 256) 0
  obtain ⟨hsin256, hcos256⟩ := sin_cos_half_256
  have hs₀_eq : s₀ = (1 / 16 : ℂ) • t + ((Real.sqrt 255 / 16 : ℝ) : ℂ) • tPerp := by
    simp only [s₀, twoDimState_eq, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      hsin256, hcos256]
    push_cast; rfl
  set s₀r : E := (1 / 16 : ℂ) • t + ((159687 / 160000 : ℝ) : ℂ) • tPerp
  have hs₀_diff : ‖s₀ - s₀r‖ ≤ 1 / 500000 := by
    have hsub : s₀ - s₀r = (((Real.sqrt 255 / 16 - 159687 / 160000 : ℝ) : ℂ)) • tPerp := by
      rw [hs₀_eq]; push_cast; module
    rw [hsub, norm_smul, htp, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hsq255 : Real.sqrt 255 ^ 2 = 255 := Real.sq_sqrt (by norm_num)
    have hsq_nn : 0 ≤ Real.sqrt 255 := Real.sqrt_nonneg 255
    constructor <;> nlinarith only [hsq255, hsq_nn]
  have hs₀r_le : ‖s₀r‖ ≤ 2 := by
    calc ‖s₀r‖ = ‖s₀ - (s₀ - s₀r)‖ := by abel_nf
      _ ≤ ‖s₀‖ + ‖s₀ - s₀r‖ := norm_sub_le _ _
      _ ≤ 1 + 1 / 500000 := by rw [hs₀_norm]; linarith
      _ ≤ 2 := by norm_num
  have hpyth : ∀ x y : ℂ, ‖x • t + y • tPerp‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    intro x y
    have h1 : ((‖x • t + y • tPerp‖ ^ 2 : ℝ) : ℂ) = ⟪x • t + y • tPerp, x • t + y • tPerp⟫_ℂ := by
      simp
    have hperp' : ⟪tPerp, t⟫_ℂ = 0 := by rw [← inner_conj_symm, hperp, map_zero]
    have htt : ⟪t, t⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, ht]; simp
    have htpp : ⟪tPerp, tPerp⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, htp]; simp
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hperp, hperp', htt, htpp, mul_zero, add_zero, zero_add, mul_one] at h1
    have hx : x * (starRingEnd ℂ) x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hy : y * (starRingEnd ℂ) y = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hx, hy, ← Complex.ofReal_add, Complex.ofReal_inj] at h1
    exact h1
  set a : ℂ := (ar : ℂ) + (ai : ℂ) * Complex.I
  set b : ℂ := (br : ℂ) + (bi : ℂ) * Complex.I
  set zb : ℂ := (zbr : ℂ) + (zbi : ℂ) * Complex.I
  set zg : ℂ := (zgr : ℂ) + (zgi : ℂ) * Complex.I
  set vr : E := a • t + b • tPerp
  set wr : E := (zg * a) • t + b • tPerp
  set ur : E := wr + ((zb - 1) * ⟪s₀r, wr⟫_ℂ) • s₀r
  set ur' : E := (((ar' : ℂ) + (ai' : ℂ) * Complex.I) • t +
    ((br' : ℂ) + (bi' : ℂ) * Complex.I) • tPerp)
  have ha_sq : ‖a‖ ^ 2 = ar ^ 2 + ai ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [a, Complex.normSq_apply, sq]
  have hb_sq : ‖b‖ ^ 2 = br ^ 2 + bi ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [b, Complex.normSq_apply, sq]
  have ha_le : ‖a‖ ≤ 11 / 10 := by
    have hsq : ‖a‖ ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := by
      nlinarith only [ha_sq, hv_norm, sq_nonneg br, sq_nonneg bi]
    nlinarith only [hsq, norm_nonneg a]
  have hwr_le : ‖wr‖ ≤ 11 / 10 := by
    have hzga_sq : ‖zg * a‖ ^ 2 = (zgr * ar - zgi * ai) ^ 2 + (zgr * ai + zgi * ar) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [zg, a, Complex.normSq_apply, sq]
    have hsq : ‖wr‖ ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := by
      rw [hpyth, hzga_sq, hb_sq]; linarith
    nlinarith only [hsq, norm_nonneg wr]
  have hzb1_le : ‖zb - 1‖ ≤ 21 / 10 := by
    have hsq : ‖zb - 1‖ ^ 2 = (zbr - 1) ^ 2 + zbi ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [zb, Complex.normSq_apply, sq]
    nlinarith only [hsq, hzb_norm, norm_nonneg (zb - 1)]
  have hstep1 : ‖qaaoOp s₀ t β γ ψ - qaaoOp s₀ t β γ vr‖ ≤ e := by
    rw [← map_sub, norm_qaaoOp hs₀_norm ht]
    exact hψ
  have hstep2 : ‖qaaoOp s₀ t β γ vr - diffusionOp s₀ β wr‖ ≤ eg * (11 / 10) := by
    rw [qaaoOp_apply, ← map_sub, diffusionOp_eq, norm_phaseShiftOp hs₀_norm]
    have hor : oracleOp t γ vr - wr = ((Complex.exp (-Complex.I * (γ : ℂ)) - zg) * a) • t := by
      simp only [vr, wr, oracleOp_eq, map_add, map_smul, phaseShiftOp_self ht,
        phaseShiftOp_of_inner_zero ht hperp, smul_smul]
      module
    rw [hor, norm_smul, ht, mul_one, norm_mul]
    exact mul_le_mul hzg ha_le (norm_nonneg a) (le_trans (norm_nonneg _) hzg)
  have hstep3 : ‖diffusionOp s₀ β wr - ur‖ ≤ (eb + 7 * (1 / 500000 : ℝ)) * (11 / 10) := by
    rw [diffusionOp_eq, phaseShiftOp_apply hs₀_norm, smul_smul]
    have hsplit : wr + ((Complex.exp (-Complex.I * (β : ℂ)) - 1) * ⟪s₀, wr⟫_ℂ) • s₀ - ur =
        ((Complex.exp (-Complex.I * (β : ℂ)) - zb) * ⟪s₀, wr⟫_ℂ) • s₀ +
        ((zb - 1) * ⟪s₀ - s₀r, wr⟫_ℂ) • s₀ +
        ((zb - 1) * ⟪s₀r, wr⟫_ℂ) • (s₀ - s₀r) := by
      simp only [ur, inner_sub_left]
      module
    rw [hsplit]
    have ht1 : ‖((Complex.exp (-Complex.I * (β : ℂ)) - zb) * ⟪s₀, wr⟫_ℂ) • s₀‖ ≤
        eb * ‖wr‖ := by
      rw [norm_smul, hs₀_norm, mul_one, norm_mul]
      have hip : ‖⟪s₀, wr⟫_ℂ‖ ≤ ‖wr‖ := by
        calc ‖⟪s₀, wr⟫_ℂ‖ ≤ ‖s₀‖ * ‖wr‖ := norm_inner_le_norm s₀ wr
          _ = ‖wr‖ := by rw [hs₀_norm, one_mul]
      exact mul_le_mul hzb hip (norm_nonneg _) (le_trans (norm_nonneg _) hzb)
    have ht2 : ‖((zb - 1) * ⟪s₀ - s₀r, wr⟫_ℂ) • s₀‖ ≤ (21 / 10) * (1 / 500000) * ‖wr‖ := by
      rw [norm_smul, hs₀_norm, mul_one, norm_mul]
      have hip : ‖⟪s₀ - s₀r, wr⟫_ℂ‖ ≤ (1 / 500000) * ‖wr‖ :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hs₀_diff (norm_nonneg _))
      calc ‖zb - 1‖ * ‖⟪s₀ - s₀r, wr⟫_ℂ‖
          ≤ (21 / 10) * ((1 / 500000) * ‖wr‖) :=
            mul_le_mul hzb1_le hip (norm_nonneg _) (by norm_num)
        _ = (21 / 10) * (1 / 500000) * ‖wr‖ := by ring
    have ht3 : ‖((zb - 1) * ⟪s₀r, wr⟫_ℂ) • (s₀ - s₀r)‖ ≤
        (21 / 10) * 2 * (1 / 500000) * ‖wr‖ := by
      rw [norm_smul, norm_mul]
      have hip : ‖⟪s₀r, wr⟫_ℂ‖ ≤ 2 * ‖wr‖ :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hs₀r_le (norm_nonneg _))
      have h1 : ‖zb - 1‖ * ‖⟪s₀r, wr⟫_ℂ‖ ≤ (21 / 10) * (2 * ‖wr‖) :=
        mul_le_mul hzb1_le hip (norm_nonneg _) (by norm_num)
      calc ‖zb - 1‖ * ‖⟪s₀r, wr⟫_ℂ‖ * ‖s₀ - s₀r‖
          ≤ ((21 / 10) * (2 * ‖wr‖)) * (1 / 500000) :=
            mul_le_mul h1 hs₀_diff (norm_nonneg _) (by positivity)
        _ = (21 / 10) * 2 * (1 / 500000) * ‖wr‖ := by ring
    have hsum : ‖((Complex.exp (-Complex.I * (β : ℂ)) - zb) * ⟪s₀, wr⟫_ℂ) • s₀ +
        ((zb - 1) * ⟪s₀ - s₀r, wr⟫_ℂ) • s₀ + ((zb - 1) * ⟪s₀r, wr⟫_ℂ) • (s₀ - s₀r)‖ ≤
        (eb + 7 * (1 / 500000 : ℝ)) * ‖wr‖ := by
      have htri : ‖((Complex.exp (-Complex.I * (β : ℂ)) - zb) * ⟪s₀, wr⟫_ℂ) • s₀ +
          ((zb - 1) * ⟪s₀ - s₀r, wr⟫_ℂ) • s₀ + ((zb - 1) * ⟪s₀r, wr⟫_ℂ) • (s₀ - s₀r)‖ ≤
          ‖((Complex.exp (-Complex.I * (β : ℂ)) - zb) * ⟪s₀, wr⟫_ℂ) • s₀‖ +
          ‖((zb - 1) * ⟪s₀ - s₀r, wr⟫_ℂ) • s₀‖ +
          ‖((zb - 1) * ⟪s₀r, wr⟫_ℂ) • (s₀ - s₀r)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have : eb * ‖wr‖ + (21 / 10) * (1 / 500000) * ‖wr‖ +
          (21 / 10) * 2 * (1 / 500000) * ‖wr‖ ≤
          (eb + 7 * (1 / 500000)) * ‖wr‖ := by
        nlinarith only [norm_nonneg wr]
      linarith
    have heb_nn : 0 ≤ eb + 7 * (1 / 500000 : ℝ) := by
      have : 0 ≤ eb := le_trans (norm_nonneg _) hzb
      linarith
    exact hsum.trans (mul_le_mul_of_nonneg_left hwr_le heb_nn)
  have hstep4 :
      let w0r := zgr * ar - zgi * ai
      let w0i := zgr * ai + zgi * ar
      let ipr := (1 / 16 : ℝ) * w0r + (159687 / 160000 : ℝ) * br
      let ipi := (1 / 16 : ℝ) * w0i + (159687 / 160000 : ℝ) * bi
      let cr := (zbr - 1) * ipr - zbi * ipi
      let ci := (zbr - 1) * ipi + zbi * ipr
      ‖ur - ur'‖ ≤
        |w0r + cr * (1 / 16) - ar'| + |w0i + ci * (1 / 16) - ai'| +
          |br + cr * (159687 / 160000) - br'| + |bi + ci * (159687 / 160000) - bi'| := by
    intro w0r w0i ipr ipi cr ci
    have hperp' : ⟪tPerp, t⟫_ℂ = 0 := by rw [← inner_conj_symm, hperp, map_zero]
    have htt : ⟪t, t⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, ht]; simp
    have htpp : ⟪tPerp, tPerp⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, htp]; simp
    have hip_eq : ⟪s₀r, wr⟫_ℂ = (ipr : ℂ) + (ipi : ℂ) * Complex.I := by
      simp only [s₀r, wr, zg, a, b, ipr, ipi, w0r, w0i,
        inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        hperp, hperp', htt, htpp, mul_zero, add_zero, zero_add, mul_one,
        Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
      push_cast
      ring_nf
      simp [Complex.I_sq]
      ring
    have hc_eq : (zb - 1) * ⟪s₀r, wr⟫_ℂ = (cr : ℂ) + (ci : ℂ) * Complex.I := by
      rw [hip_eq]
      simp only [zb, cr, ci]
      push_cast
      ring_nf
      simp [Complex.I_sq]
      ring
    have hdiff : ur - ur' =
        (((w0r + cr * (1 / 16) - ar' : ℝ) : ℂ) +
          ((w0i + ci * (1 / 16) - ai' : ℝ) : ℂ) * Complex.I) • t +
        (((br + cr * (159687 / 160000) - br' : ℝ) : ℂ) +
          ((bi + ci * (159687 / 160000) - bi' : ℝ) : ℂ) * Complex.I) • tPerp := by
      have hzga_eq : zg * a = (w0r : ℂ) + (w0i : ℂ) * Complex.I := by
        simp only [zg, a, w0r, w0i]
        push_cast; ring_nf; simp [Complex.I_sq]; ring
      dsimp only [ur, ur']
      rw [hc_eq]
      simp only [wr, s₀r, hzga_eq, b]
      push_cast
      module
    rw [hdiff]
    have htri := norm_add_le
      ((((w0r + cr * (1 / 16) - ar' : ℝ) : ℂ) +
          ((w0i + ci * (1 / 16) - ai' : ℝ) : ℂ) * Complex.I) • t)
      ((((br + cr * (159687 / 160000) - br' : ℝ) : ℂ) +
          ((bi + ci * (159687 / 160000) - bi' : ℝ) : ℂ) * Complex.I) • tPerp)
    rw [norm_smul, ht, mul_one, norm_smul, htp, mul_one] at htri
    have hb1 := complex_norm_le_abs_re_add_abs_im (w0r + cr * (1 / 16) - ar')
      (w0i + ci * (1 / 16) - ai')
    have hb2 := complex_norm_le_abs_re_add_abs_im (br + cr * (159687 / 160000) - br')
      (bi + ci * (159687 / 160000) - bi')
    linarith
  have htotal : ‖qaaoOp s₀ t β γ ψ - ur'‖ ≤
      ‖qaaoOp s₀ t β γ ψ - qaaoOp s₀ t β γ vr‖ +
        ‖qaaoOp s₀ t β γ vr - diffusionOp s₀ β wr‖ +
        ‖diffusionOp s₀ β wr - ur‖ + ‖ur - ur'‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (qaaoOp s₀ t β γ ψ) (qaaoOp s₀ t β γ vr) ur'
    have h2 := norm_sub_le_norm_sub_add_norm_sub (qaaoOp s₀ t β γ vr) (diffusionOp s₀ β wr) ur'
    have h3 := norm_sub_le_norm_sub_add_norm_sub (diffusionOp s₀ β wr) ur ur'
    linarith
  dsimp only at herr hstep4
  linarith

/-- Perturbation bound on `targetProb` from a vector approximation `‖ψ - (a • t + b • tPerp)‖ ≤ e`
when `‖ψ‖ = 1` and `‖a‖ ≤ 11 / 10`. -/
private theorem targetProb_approx_of_vec_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {t tPerp ψ : E} (ht : ‖t‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0) (hψ : ‖ψ‖ = 1)
    {ar ai br bi e : ℝ}
    (hdist : ‖ψ - (((ar : ℂ) + (ai : ℂ) * Complex.I) • t +
        ((br : ℂ) + (bi : ℂ) * Complex.I) • tPerp)‖ ≤ e)
    (ha_le : ar ^ 2 + ai ^ 2 ≤ (11 / 10 : ℝ) ^ 2) :
    |targetProb t ψ - (ar ^ 2 + ai ^ 2)| ≤ (21 / 10 : ℝ) * e := by
  set a : ℂ := (ar : ℂ) + (ai : ℂ) * Complex.I
  set b : ℂ := (br : ℂ) + (bi : ℂ) * Complex.I
  have htt : ⟪t, t⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, ht]; simp
  have ha_inner : ⟪t, a • t + b • tPerp⟫_ℂ = a := by
    simp only [inner_add_right, inner_smul_right, htt, hperp, mul_zero, add_zero, mul_one]
  have hip_diff : |‖⟪t, ψ⟫_ℂ‖ - ‖a‖| ≤ e := by
    calc |‖⟪t, ψ⟫_ℂ‖ - ‖a‖|
        ≤ ‖⟪t, ψ⟫_ℂ - a‖ := abs_norm_sub_norm_le _ _
      _ = ‖⟪t, ψ - (a • t + b • tPerp)⟫_ℂ‖ := by rw [inner_sub_right, ha_inner]
      _ ≤ ‖t‖ * ‖ψ - (a • t + b • tPerp)‖ := norm_inner_le_norm _ _
      _ = ‖ψ - (a • t + b • tPerp)‖ := by rw [ht, one_mul]
      _ ≤ e := hdist
  have hψ_ip : ‖⟪t, ψ⟫_ℂ‖ ≤ 1 := by
    calc ‖⟪t, ψ⟫_ℂ‖ ≤ ‖t‖ * ‖ψ‖ := norm_inner_le_norm t ψ
      _ = 1 := by rw [ht, hψ, mul_one]
  have ha_sq : ‖a‖ ^ 2 = ar ^ 2 + ai ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [a, Complex.normSq_apply, sq]
  have ha_norm_le : ‖a‖ ≤ 11 / 10 := by nlinarith only [ha_sq, ha_le, norm_nonneg a]
  rw [targetProb_eq, ← ha_sq,
    show ‖⟪t, ψ⟫_ℂ‖ ^ 2 - ‖a‖ ^ 2 = (‖⟪t, ψ⟫_ℂ‖ - ‖a‖) * (‖⟪t, ψ⟫_ℂ‖ + ‖a‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hsum_le : ‖⟪t, ψ⟫_ℂ‖ + ‖a‖ ≤ 21 / 10 := by linarith
  calc |‖⟪t, ψ⟫_ℂ‖ - ‖a‖| * (‖⟪t, ψ⟫_ℂ‖ + ‖a‖)
      ≤ e * (21 / 10) := mul_le_mul hip_diff hsum_le (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (le_trans (abs_nonneg _) hip_diff)
    _ = (21 / 10) * e := by ring

/-- Certified phase bounds for `j ∈ {1..10}` (`L = 43, δ = 316 / 1000`). -/
private theorem ylc_z_bounds_part1 :
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) 1 : ℝ) : ℂ)) -
        (((-9999 / 10000 : ℝ) : ℂ) + ((-31 / 2500 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 10000 ∧
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) 2 : ℝ) : ℂ)) -
        (((-9997 / 10000 : ℝ) : ℂ) + ((-127 / 5000 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 10000 ∧
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) 3 : ℝ) : ℂ)) -
        (((-1249 / 1250 : ℝ) : ℂ) + ((-99 / 2500 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 10000 ∧
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) 4 : ℝ) : ℂ)) -
        (((-624 / 625 : ℝ) : ℂ) + ((-7 / 125 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 5000 ∧
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) 5 : ℝ) : ℂ)) -
        (((-9971 / 10000 : ℝ) : ℂ) + ((-757 / 10000 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 5000 ∧
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) 6 : ℝ) : ℂ)) -
        (((-9949 / 10000 : ℝ) : ℂ) + ((-1013 / 10000 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 5000 ∧
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) 7 : ℝ) : ℂ)) -
        (((-619 / 625 : ℝ) : ℂ) + ((-1379 / 10000 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 5000 ∧
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) 8 : ℝ) : ℂ)) -
        (((-2451 / 2500 : ℝ) : ℂ) + ((-197 / 1000 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 5000 ∧
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) 9 : ℝ) : ℂ)) -
        (((-949 / 1000 : ℝ) : ℂ) + ((-197 / 625 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 2500 ∧
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) 10 : ℝ) : ℂ)) -
        (((-1857 / 2500 : ℝ) : ℂ) + ((-837 / 1250 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 1250 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ylc_z_approx_q1 (q := 1461 / 10000) (xr := 31 / 5000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sinPoly9]) (by norm_num [cosPoly8])
      (by norm_num [sinPoly9, cosPoly8]) (by norm_num [sinPoly9, cosPoly8])
  · exact ylc_z_approx_q1 (q := 1461 / 5000) (xr := 127 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sinPoly9]) (by norm_num [cosPoly8])
      (by norm_num [sinPoly9, cosPoly8]) (by norm_num [sinPoly9, cosPoly8])
  · exact ylc_z_approx_q1 (q := 274 / 625) (xr := 99 / 5000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sinPoly9]) (by norm_num [cosPoly8])
      (by norm_num [sinPoly9, cosPoly8]) (by norm_num [sinPoly9, cosPoly8])
  · exact ylc_z_approx_q1 (q := 1169 / 2000) (xr := 7 / 250)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sinPoly9]) (by norm_num [cosPoly8])
      (by norm_num [sinPoly9, cosPoly8]) (by norm_num [sinPoly9, cosPoly8])
  · exact ylc_z_approx_q1 (q := 3653 / 5000) (xr := 379 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sinPoly9]) (by norm_num [cosPoly8])
      (by norm_num [sinPoly9, cosPoly8]) (by norm_num [sinPoly9, cosPoly8])
  · exact ylc_z_approx_q2 (k := 19) (by omega) (q := 6941 / 10000) (xr := 127 / 2500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sinPoly9]) (by norm_num [cosPoly8])
      (by norm_num [sinPoly9, cosPoly8]) (by norm_num [sinPoly9, cosPoly8])
  · exact ylc_z_approx_q2 (k := 15) (by omega) (q := 137 / 250) (xr := 693 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sinPoly9]) (by norm_num [cosPoly8])
      (by norm_num [sinPoly9, cosPoly8]) (by norm_num [sinPoly9, cosPoly8])
  · exact ylc_z_approx_q2 (k := 11) (by omega) (q := 2009 / 5000) (xr := 199 / 2000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sinPoly9]) (by norm_num [cosPoly8])
      (by norm_num [sinPoly9, cosPoly8]) (by norm_num [sinPoly9, cosPoly8])
  · exact ylc_z_approx_q2 (k := 7) (by omega) (q := 2557 / 10000) (xr := 1617 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sinPoly9]) (by norm_num [cosPoly8])
      (by norm_num [sinPoly9, cosPoly8]) (by norm_num [sinPoly9, cosPoly8])
  · exact ylc_z_approx_q2 (k := 3) (by omega) (q := 137 / 1250) (xr := 1921 / 5000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sinPoly9]) (by norm_num [cosPoly8])
      (by norm_num [sinPoly9, cosPoly8]) (by norm_num [sinPoly9, cosPoly8])

/-- Certified phase bounds for `j ∈ {12..21}` (`L = 43, δ = 316 / 1000`). -/
private theorem ylc_z_bounds_part2 :
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) 12 : ℝ) : ℂ)) -
        (((-1801 / 2000 : ℝ) : ℂ) + ((1087 / 2500 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 2000 ∧
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) 13 : ℝ) : ℂ)) -
        (((-4849 / 5000 : ℝ) : ℂ) + ((2441 / 10000 : ℝ) : ℂ) * Complex.I)‖ ≤ 3 / 10000 ∧
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) 14 : ℝ) : ℂ)) -
        (((-4933 / 5000 : ℝ) : ℂ) + ((1633 / 10000 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 5000 ∧
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) 15 : ℝ) : ℂ)) -
        (((-993 / 1000 : ℝ) : ℂ) + ((589 / 5000 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 5000 ∧
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) 16 : ℝ) : ℂ)) -
        (((-4981 / 5000 : ℝ) : ℂ) + ((219 / 2500 : ℝ) : ℂ) * Complex.I)‖ ≤ 3 / 10000 ∧
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) 17 : ℝ) : ℂ)) -
        (((-9979 / 10000 : ℝ) : ℂ) + ((651 / 10000 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 5000 ∧
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) 18 : ℝ) : ℂ)) -
        (((-9989 / 10000 : ℝ) : ℂ) + ((237 / 5000 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 5000 ∧
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) 19 : ℝ) : ℂ)) -
        (((-1999 / 2000 : ℝ) : ℂ) + ((81 / 2500 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 5000 ∧
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) 20 : ℝ) : ℂ)) -
        (((-4999 / 5000 : ℝ) : ℂ) + ((47 / 2500 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 10000 ∧
    ‖Complex.exp (-Complex.I * ((ylcAlpha 43 (316 / 1000) 21 : ℝ) : ℂ)) -
        (((-1 : ℝ) : ℂ) + ((31 / 5000 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 10000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ylc_z_approx_q3 (k := 5) (by omega) (q := 1827 / 10000) (xr := -143 / 625)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sinPoly9]) (by norm_num [cosPoly8])
      (by norm_num [sinPoly9, cosPoly8]) (by norm_num [sinPoly9, cosPoly8])
  · exact ylc_z_approx_q3 (k := 9) (by omega) (q := 411 / 1250) (xr := -1239 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sinPoly9]) (by norm_num [cosPoly8])
      (by norm_num [sinPoly9, cosPoly8]) (by norm_num [sinPoly9, cosPoly8])
  · exact ylc_z_approx_q3 (k := 13) (by omega) (q := 4749 / 10000) (xr := -411 / 5000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sinPoly9]) (by norm_num [cosPoly8])
      (by norm_num [sinPoly9, cosPoly8]) (by norm_num [sinPoly9, cosPoly8])
  · exact ylc_z_approx_q3 (k := 17) (by omega) (q := 621 / 1000) (xr := -591 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sinPoly9]) (by norm_num [cosPoly8])
      (by norm_num [sinPoly9, cosPoly8]) (by norm_num [sinPoly9, cosPoly8])
  · exact ylc_z_approx_q3 (k := 21) (by omega) (q := 7671 / 10000) (xr := -439 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sinPoly9]) (by norm_num [cosPoly8])
      (by norm_num [sinPoly9, cosPoly8]) (by norm_num [sinPoly9, cosPoly8])
  · exact ylc_z_approx_q4 (k := 18) (by omega) (q := 263 / 400) (xr := -163 / 5000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sinPoly9]) (by norm_num [cosPoly8])
      (by norm_num [sinPoly9, cosPoly8]) (by norm_num [sinPoly9, cosPoly8])
  · exact ylc_z_approx_q4 (k := 14) (by omega) (q := 2557 / 5000) (xr := -237 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sinPoly9]) (by norm_num [cosPoly8])
      (by norm_num [sinPoly9, cosPoly8]) (by norm_num [sinPoly9, cosPoly8])
  · exact ylc_z_approx_q4 (k := 10) (by omega) (q := 3653 / 10000) (xr := -81 / 5000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sinPoly9]) (by norm_num [cosPoly8])
      (by norm_num [sinPoly9, cosPoly8]) (by norm_num [sinPoly9, cosPoly8])
  · exact ylc_z_approx_q4 (k := 6) (by omega) (q := 137 / 625) (xr := -47 / 5000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sinPoly9]) (by norm_num [cosPoly8])
      (by norm_num [sinPoly9, cosPoly8]) (by norm_num [sinPoly9, cosPoly8])
  · exact ylc_z_approx_q4 (k := 2) (by omega) (q := 731 / 10000) (xr := -31 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sinPoly9]) (by norm_num [cosPoly8])
      (by norm_num [sinPoly9, cosPoly8]) (by norm_num [sinPoly9, cosPoly8])

/-! ### Main 8-Qubit YLC Fixed-Point Theorems (`main.tex:359`, Tables 1–2) -/

/-- **8-qubit YLC fixed-point search has strictly negative increment at step 10**
(Comparison section `main.tex:359`, Table 1, Table 2):
for `n = 8` qubits (`N = 256`), starting from `s₀ = H^{⊗ 8} |0⟩^{⊗ 8}` and ANY target state `|t⟩`,
the 10th step of `ylcParams 21 (316 / 1000)` (`L = 43, δ = 0.316`) strictly decreases target
measurement probability by more than `0.07` (numerically `Δ₁₀ ≈ -0.1007`). -/
theorem ylc_eight_qubit_step10_neg_increment (t : Fin 8 → Bool) :
    let s₀ := (hadamardLayerCircuit 8).run (fun _ ↦ false)
    let params := ylcParams 21 (316 / 1000)
    let ψ₉ := applyQAAOSeq s₀ (Cslib.Quantum.ket t) (params.take 9) s₀
    let ψ₁₀ := applyQAAOSeq s₀ (Cslib.Quantum.ket t) (params.take 10) s₀
    Cslib.Quantum.measureProb ψ₁₀ {t} - Cslib.Quantum.measureProb ψ₉ {t} < -(7 / 100 : ℝ) := by
  intro s₀ params ψ₉ ψ₁₀
  set tk : Cslib.Quantum.Qubits 8 := Cslib.Quantum.ket t
  set tp : Cslib.Quantum.Qubits 8 := targetOrthCompl 8 t
  have ht : ‖tk‖ = 1 := Cslib.Quantum.norm_ket t
  have htp : ‖tp‖ = 1 := norm_targetOrthCompl (by norm_num) t
  have hperp : ⟪tk, tp⟫_ℂ = 0 := inner_ket_targetOrthCompl 8 t
  have hs₀_eq : s₀ = twoDimState tk tp (uniformInitAngle 256) 0 := by
    rw [show s₀ = (hadamardLayerCircuit 8).run (fun _ ↦ false) from rfl,
      hadamardLayerCircuit_run_zero 8, uniformQubitState_eq_twoDimState (by norm_num) t]
    norm_num; rfl
  have hs₀_norm : ‖twoDimState tk tp (uniformInitAngle 256) 0‖ = 1 :=
    norm_twoDimState ht htp hperp _ _
  have h0 : ‖twoDimState tk tp (uniformInitAngle 256) 0 -
      ((((625 / 10000 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) • tk +
        (((9980 / 10000 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) • tp)‖ ≤ 1 / 10000 := by
    obtain ⟨hsin256, hcos256⟩ := sin_cos_half_256
    have hsub : twoDimState tk tp (uniformInitAngle 256) 0 -
        ((((625 / 10000 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) • tk +
          (((9980 / 10000 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) • tp) =
        (((Real.sqrt 255 / 16 - 9980 / 10000 : ℝ) : ℂ)) • tp := by
      rw [twoDimState_eq]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hsin256, hcos256]
      push_cast
      have h16 : (1 / 16 : ℂ) = 625 / 10000 := by norm_num
      rw [h16]
      module
    rw [hsub, norm_smul, htp, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hsq255 : Real.sqrt 255 ^ 2 = 255 := Real.sq_sqrt (by norm_num)
    have hsq_nn : 0 ≤ Real.sqrt 255 := Real.sqrt_nonneg 255
    constructor <;> nlinarith only [hsq255, hsq_nn]
  obtain ⟨hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8, hz9, hz10⟩ := ylc_z_bounds_part1
  obtain ⟨hz12, hz13, hz14, hz15, hz16, hz17, hz18, hz19, hz20, hz21⟩ := ylc_z_bounds_part2
  let stepOp (j : ℕ) :=
    qaaoOp (twoDimState tk tp (uniformInitAngle 256) 0) tk
      (ylcAlpha 43 (316 / 1000) j) (ylcAlpha 43 (316 / 1000) (22 - j))
  set v0 := twoDimState tk tp (uniformInitAngle 256) 0
  set v1 := stepOp 1 v0
  set v2 := stepOp 2 v1
  set v3 := stepOp 3 v2
  set v4 := stepOp 4 v3
  set v5 := stepOp 5 v4
  set v6 := stepOp 6 v5
  set v7 := stepOp 7 v6
  set v8 := stepOp 8 v7
  set v9 := stepOp 9 v8
  set v10 := stepOp 10 v9
  have h1 := qaaoOp_rat_step_256 ht htp hperp h0 hz1 hz21
    (ar' := -373 / 2000) (ai' := -1 / 2500) (br' := -9823 / 10000) (bi' := -123 / 10000)
    (e' := 1 / 2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := qaaoOp_rat_step_256 ht htp hperp h1 hz2 hz20
    (ar' := 123 / 400) (ai' := 0) (br' := 2377 / 2500) (bi' := 371 / 10000)
    (e' := 1 / 1250) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := qaaoOp_rat_step_256 ht htp hperp h2 hz3 hz19
    (ar' := -2117 / 5000) (ai' := 3 / 1000) (br' := -2257 / 2500) (bi' := -187 / 2500)
    (e' := 13 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := qaaoOp_rat_step_256 ht htp hperp h3 hz4 hz18
    (ar' := 2659 / 5000) (ai' := -21 / 2000) (br' := 8373 / 10000) (bi' := 1259 / 10000)
    (e' := 19 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := qaaoOp_rat_step_256 ht htp hperp h4 hz5 hz17
    (ar' := -787 / 1250) (ai' := 253 / 10000) (br' := -3763 / 5000) (bi' := -477 / 2500)
    (e' := 1 / 400) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := qaaoOp_rat_step_256 ht htp hperp h5 hz6 hz16
    (ar' := 57 / 80) (ai' := -103 / 2000) (br' := 3227 / 5000) (bi' := 2703 / 10000)
    (e' := 2 / 625) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := qaaoOp_rat_step_256 ht htp hperp h6 hz7 hz15
    (ar' := -7737 / 10000) (ai' := 953 / 10000) (br' := -318 / 625) (bi' := -73 / 200)
    (e' := 19 / 5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := qaaoOp_rat_step_256 ht htp hperp h7 hz8 hz14
    (ar' := 4001 / 5000) (ai' := -1679 / 10000) (br' := 1641 / 5000) (bi' := 4729 / 10000)
    (e' := 43 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := qaaoOp_rat_step_256 ht htp hperp h8 hz9 hz13
    (ar' := -1899 / 2500) (ai' := 731 / 2500) (br' := -641 / 10000) (bi' := -5773 / 10000)
    (e' := 13 / 2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := qaaoOp_rat_step_256 ht htp hperp h9 hz10 hz12
    (ar' := 334 / 625) (ai' := -657 / 1250) (br' := -529 / 1250) (bi' := 5089 / 10000)
    (e' := 17 / 2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htake9 : params.take 9 =
      [ylcIteration 21 (316 / 1000) 1, ylcIteration 21 (316 / 1000) 2,
       ylcIteration 21 (316 / 1000) 3, ylcIteration 21 (316 / 1000) 4,
       ylcIteration 21 (316 / 1000) 5, ylcIteration 21 (316 / 1000) 6,
       ylcIteration 21 (316 / 1000) 7, ylcIteration 21 (316 / 1000) 8,
       ylcIteration 21 (316 / 1000) 9] := by
    simp only [params, ylcParams_eq]; rfl
  have htake10 : params.take 10 =
      params.take 9 ++ [ylcIteration 21 (316 / 1000) 10] := by
    simp only [params, ylcParams_eq]; rfl
  have hψ9_eq : ψ₉ = v9 := by
    simp only [ψ₉, htake9, applyQAAOSeq_cons, applyQAAOSeq_nil, ylcIteration_eq, hs₀_eq]
    rfl
  have hψ10_eq : ψ₁₀ = v10 := by
    simp only [ψ₁₀, htake10, applyQAAOSeq_append, applyQAAOSeq_cons, applyQAAOSeq_nil,
      ylcIteration_eq]
    have hψ9' : applyQAAOSeq s₀ (Cslib.Quantum.ket t) (params.take 9) s₀ = v9 := hψ9_eq
    rw [hψ9', hs₀_eq]
  have hv9_norm : ‖v9‖ = 1 := by
    have hstep_norm : ∀ j (v : Cslib.Quantum.Qubits 8), ‖stepOp j v‖ = ‖v‖ := fun j v ↦
      norm_qaaoOp hs₀_norm ht _ _ v
    simp only [v9, v8, v7, v6, v5, v4, v3, v2, v1, hstep_norm, v0, hs₀_norm]
  have hv10_norm : ‖v10‖ = 1 := by
    have : ‖v10‖ = ‖v9‖ := norm_qaaoOp hs₀_norm ht _ _ v9
    rw [this, hv9_norm]
  have hp9 := targetProb_approx_of_vec_bound ht hperp hv9_norm h9 (by norm_num)
  have hp10 := targetProb_approx_of_vec_bound ht hperp hv10_norm h10 (by norm_num)
  rw [abs_le] at hp9 hp10
  rw [← targetProb_ket_eq_measureProb, ← targetProb_ket_eq_measureProb, hψ9_eq, hψ10_eq]
  change targetProb tk v10 - targetProb tk v9 < -(7 / 100 : ℝ)
  linarith

/-- **Main negative result of the Comparison section (`main.tex:359`, Table 1, Table 2)**:
the 8-qubit Yoder–Low–Chuang fixed-point quantum search algorithm (`ℓ = 21, L = 43, δ = 0.316`)
is NOT a sequence of QAAOs for ANY target basis state `|t⟩`. -/
theorem ylc_eight_qubit_not_qaao_sequence (t : Fin 8 → Bool) :
    let s₀ := (hadamardLayerCircuit 8).run (fun _ ↦ false)
    ¬ IsQAAOSequence s₀ (Cslib.Quantum.ket t) (ylcParams 21 (316 / 1000)) s₀ := by
  intro s₀ hseq
  have hprefix_step : ∀ (ps : List (ℝ × ℝ)) (p : ℝ × ℝ) (qs : List (ℝ × ℝ))
      (ψ : Cslib.Quantum.Qubits 8),
      IsQAAOSequence s₀ (Cslib.Quantum.ket t) (ps ++ p :: qs) ψ →
      IsAmplitudeAmplifying (Cslib.Quantum.ket t) (qaaoOp s₀ (Cslib.Quantum.ket t) p.1 p.2)
        (applyQAAOSeq s₀ (Cslib.Quantum.ket t) ps ψ) := by
    intro ps
    induction ps with
    | nil =>
      intro p qs ψ h
      rcases p with ⟨β, γ⟩
      simp only [applyQAAOSeq_nil]
      exact (isQAAOSequence_cons s₀ (Cslib.Quantum.ket t) β γ qs ψ |>.mp h).1
    | cons hd tl ih =>
      intro p qs ψ h
      rcases hd with ⟨β, γ⟩
      have hrest := (isQAAOSequence_cons s₀ (Cslib.Quantum.ket t) β γ (tl ++ p :: qs) ψ |>.mp h).2
      simpa [applyQAAOSeq_cons] using ih p qs (qaaoOp s₀ (Cslib.Quantum.ket t) β γ ψ) hrest
  have hdecomp : ylcParams 21 (316 / 1000) =
      (ylcParams 21 (316 / 1000)).take 9 ++
        ylcIteration 21 (316 / 1000) 10 :: (ylcParams 21 (316 / 1000)).drop 10 := by
    simp only [ylcParams_eq]; rfl
  rw [hdecomp] at hseq
  have hamp := hprefix_step _ _ _ s₀ hseq
  rw [isAmplitudeAmplifying_iff] at hamp
  have htake10 : (ylcParams 21 (316 / 1000)).take 10 =
      (ylcParams 21 (316 / 1000)).take 9 ++ [ylcIteration 21 (316 / 1000) 10] := by
    simp only [ylcParams_eq]; rfl
  have hneg := ylc_eight_qubit_step10_neg_increment t
  dsimp only at hneg
  rw [← targetProb_ket_eq_measureProb, ← targetProb_ket_eq_measureProb] at hneg
  simp only [htake10, applyQAAOSeq_append, applyQAAOSeq_cons, applyQAAOSeq_nil] at hneg
  linarith

/-! ### Joint Non-Vacuity & Demonstration Witnesses (`main.tex:386-409`, Figs. 5–6) -/

/-- **Joint non-vacuity witness on 3 qubits (`N = 8`, target `|t⟩ = |110⟩`, Figs. 5–6)**:
jointly inhabits the Hilbert-space hypotheses, quantitative QAAO predicate (`c = 3 / 2 > 1`),
exact 2-query Proposition 2 search (`IsQAAOSequence` reaching `measureProb = 1`), and Fig. 6(A)'s
near-optimal noise-resilient QAAO `G(3.00, -2.98)`. -/
theorem nonvacuity_three_qubit_witness :
    let t : Fin 3 → Bool := fun i ↦ decide (i.val ≠ 2)
    let s₀ := (hadamardLayerCircuit 3).run (fun _ ↦ false)
    let θ₀ := uniformInitAngle 8
    let θ₁ := 3 * θ₀
    let βstar := optimalBeta θ₀ θ₁
    let γstar := optimalGamma θ₀ 0 βstar
    ‖Cslib.Quantum.ket t‖ = 1 ∧
    ‖targetOrthCompl 3 t‖ = 1 ∧
    ⟪Cslib.Quantum.ket t, targetOrthCompl 3 t⟫_ℂ = 0 ∧
    IsQAAO (Cslib.Quantum.ket t) (qaaoOp s₀ (Cslib.Quantum.ket t) Real.pi Real.pi) s₀ 8 (3 / 2) ∧
    IsQAAOSequence s₀ (Cslib.Quantum.ket t) [(Real.pi, Real.pi), (βstar, γstar)] s₀ ∧
    Cslib.Quantum.measureProb
      (applyQAAOSeq s₀ (Cslib.Quantum.ket t) [(Real.pi, Real.pi), (βstar, γstar)] s₀) {t} = 1 ∧
    IsAmplitudeAmplifying (Cslib.Quantum.ket t)
      (qaaoOp s₀ (Cslib.Quantum.ket t) 3 (-(298 / 100))) s₀ := by
  intro t s₀ θ₀ θ₁ βstar γstar
  have ht : ‖Cslib.Quantum.ket t‖ = 1 := Cslib.Quantum.norm_ket t
  have htp : ‖targetOrthCompl 3 t‖ = 1 := norm_targetOrthCompl (by norm_num) t
  have hperp : ⟪Cslib.Quantum.ket t, targetOrthCompl 3 t⟫_ℂ = 0 := inner_ket_targetOrthCompl 3 t
  have hs₀_eq : s₀ = twoDimState (Cslib.Quantum.ket t) (targetOrthCompl 3 t) θ₀ 0 := by
    rw [show s₀ = (hadamardLayerCircuit 3).run (fun _ ↦ false) from rfl,
      hadamardLayerCircuit_run_zero 3, uniformQubitState_eq_twoDimState (by norm_num) t]
    norm_num; rfl
  obtain ⟨hp0, hp1, hK_ex, _⟩ := three_qubit_grover_prob t
  have hqaao_grover :
      IsQAAO (Cslib.Quantum.ket t) (qaaoOp s₀ (Cslib.Quantum.ket t) Real.pi Real.pi) s₀ 8
        (3 / 2) := by
    rw [isQAAO_iff]
    refine ⟨by norm_num, ?_⟩
    rw [targetProb_ket_eq_measureProb, targetProb_ket_eq_measureProb]
    change (3 / 2 : ℝ) / Real.sqrt (8 : ℕ) ≤
      Cslib.Quantum.measureProb (qaaoOp s₀ (Cslib.Quantum.ket t) Real.pi Real.pi s₀) {t} -
        Cslib.Quantum.measureProb s₀ {t}
    rw [hp1, hp0]
    have hsq8_pos : 0 < Real.sqrt (8 : ℕ) := Real.sqrt_pos.mpr (by norm_num)
    have hsq8 : (28 / 10 : ℝ) < Real.sqrt (8 : ℕ) := by
      rw [Nat.cast_ofNat]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), Real.sqrt_nonneg 8]
    rw [div_le_iff₀ hsq8_pos]
    linarith
  have hθ₀_pos : 0 < θ₀ := (uniformInitAngle_mem_Ioc (by norm_num)).1
  have hθ₀_lt : θ₀ < Real.pi / 2 := uniformInitAngle_lt_pi_div_two (by norm_num)
  have hθ₁_lt : θ₁ < Real.pi := by
    have hlt : (Real.sqrt (8 : ℕ))⁻¹ < 1 / 2 := by
      rw [Nat.cast_ofNat, inv_lt_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), Real.sqrt_nonneg 8]
    have h1 : Real.arcsin (Real.sqrt (8 : ℕ))⁻¹ < Real.arcsin (1 / 2) :=
      Real.arcsin_lt_arcsin (by linarith [inv_nonneg.mpr (Real.sqrt_nonneg (8 : ℕ))])
        hlt (by norm_num)
    rw [show (1 / 2 : ℝ) = Real.sin (Real.pi / 6) from Real.sin_pi_div_six.symm,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h1
    simp only [θ₁, θ₀, uniformInitAngle_eq]
    linarith
  have hK : groverExactCount θ₀ = 1 := hK_ex
  have h3θ : (2 * ((groverExactCount θ₀ : ℕ) : ℝ) + 1) * θ₀ = θ₁ := by
    rw [hK]; simp only [Nat.cast_one, θ₁]; ring
  have hex := proposition2_exact_search_exactCount ht htp hperp hθ₀_pos hθ₀_lt
  have hseq : IsQAAOSequence s₀ (Cslib.Quantum.ket t) [(Real.pi, Real.pi), (βstar, γstar)] s₀ := by
    have h := (hex.2.2 (by rw [h3θ]; exact hθ₁_lt)).1
    rw [← hs₀_eq, h3θ, hK] at h
    exact h
  have hprob1 : Cslib.Quantum.measureProb
      (applyQAAOSeq s₀ (Cslib.Quantum.ket t) [(Real.pi, Real.pi), (βstar, γstar)] s₀) {t} = 1 := by
    have h := proposition2_exact_search_qubits (by norm_num : 2 ≤ 3) t
    dsimp only at h
    have h23 : (2 ^ 3 : ℕ) = 8 := by norm_num
    rw [h23] at h
    change Cslib.Quantum.measureProb
      (qaaoOp s₀ (Cslib.Quantum.ket t) (optimalBeta θ₀ ((2 * (groverExactCount θ₀ : ℝ) + 1) * θ₀))
        (optimalGamma θ₀ 0 (optimalBeta θ₀ ((2 * (groverExactCount θ₀ : ℝ) + 1) * θ₀)))
        (((qaaoOp s₀ (Cslib.Quantum.ket t) Real.pi Real.pi) ^ (groverExactCount θ₀)) s₀)) {t} =
      1 at h
    rw [h3θ, hK, pow_one] at h
    simpa only [applyQAAOSeq_cons, applyQAAOSeq_nil] using h
  have hnear_fig6a :
      IsAmplitudeAmplifying (Cslib.Quantum.ket t)
        (qaaoOp s₀ (Cslib.Quantum.ket t) 3 (-(298 / 100))) s₀ := by
    rw [isAmplitudeAmplifying_iff, hs₀_eq, ← increment_eq]
    have hB := coeffB_ge_of_near_grover (φ := 0) (β := 3) (γ := -(298 / 100)) (δ := 1 / 5)
      hθ₀_pos hθ₀_lt (by norm_num) (by linarith [Real.pi_gt_three])
      (by rw [abs_le]; constructor <;> linarith [Real.pi_gt_d2, Real.pi_lt_d2])
      (by rw [abs_le]; constructor <;> linarith [Real.pi_gt_d2, Real.pi_lt_d2])
    have hcos_θ₀ : Real.cos θ₀ = 3 / 4 := by
      rw [show θ₀ = uniformInitAngle 8 from rfl, cos_uniformInitAngle (by norm_num)]
      norm_num
    have hsin_10 : Real.sin (1 / 5 / 2 : ℝ) ≤ 1 / 10 := by
      have h := Real.sin_le (by norm_num : (0 : ℝ) ≤ 1 / 5 / 2)
      linarith
    have hsin_5 : Real.sin (1 / 5 : ℝ) ≤ 1 / 5 := Real.sin_le (by norm_num)
    have hcos_10 : (9 / 10 : ℝ) ≤ Real.cos (1 / 5 / 2 : ℝ) := by
      have h := Real.cos_bound (x := (1 / 5 / 2 : ℝ)) (by norm_num)
      rw [abs_le] at h; norm_num at h; linarith
    have hcos_5 : (9 / 10 : ℝ) ≤ Real.cos (1 / 5 : ℝ) := by
      have h := Real.cos_bound (x := (1 / 5 : ℝ)) (by norm_num)
      rw [abs_le] at h; norm_num at h; linarith
    have hsin_10_nn : 0 ≤ Real.sin (1 / 5 / 2 : ℝ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
    have hsin_5_nn : 0 ≤ Real.sin (1 / 5 : ℝ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
    have hinner_pos : 0 < Real.cos (1 / 5 / 2 : ℝ) * Real.cos (1 / 5 : ℝ) * Real.cos θ₀ -
        Real.sin (1 / 5 / 2 : ℝ) * Real.sin (1 / 5 : ℝ) := by
      rw [hcos_θ₀]
      have h1 : (9 / 10 : ℝ) * (9 / 10) ≤ Real.cos (1 / 5 / 2 : ℝ) * Real.cos (1 / 5 : ℝ) :=
        mul_le_mul hcos_10 hcos_5 (by norm_num) (by linarith)
      have h2 : Real.sin (1 / 5 / 2 : ℝ) * Real.sin (1 / 5 : ℝ) ≤ (1 / 10 : ℝ) * (1 / 5) :=
        mul_le_mul hsin_10 hsin_5 hsin_5_nn (by norm_num)
      linarith
    have hsin_pos : 0 < Real.sin θ₀ :=
      Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (by linarith [Real.pi_pos])
    have hB_pos : 0 < coeffB θ₀ 0 3 (-(298 / 100)) := by
      have hprod : 0 < Real.sin θ₀ * Real.cos (1 / 5 / 2 : ℝ) *
          (Real.cos (1 / 5 / 2 : ℝ) * Real.cos (1 / 5 : ℝ) * Real.cos θ₀ -
            Real.sin (1 / 5 / 2 : ℝ) * Real.sin (1 / 5 : ℝ)) := by positivity
      linarith
    rw [increment_eq_sim ht htp hperp]
    have hA_nn : 0 ≤ coeffA θ₀ 3 := by rw [coeffA_eq]; positivity
    have hcos_pos : 0 < Real.cos θ₀ := by linarith
    have hB_mul : 0 < coeffB θ₀ 0 3 (-(298 / 100)) * Real.sin θ₀ := mul_pos hB_pos hsin_pos
    nlinarith only [hA_nn, hcos_pos, hB_mul]
  exact ⟨ht, htp, hperp, hqaao_grover, hseq, hprob1, hnear_fig6a⟩

/-- **Joint 8-qubit contrast witness (`N = 256`, Fig. 4)**:
on `Cslib.Quantum.Qubits 8` for ANY target `t : Fin 8 → Bool`, Proposition 2's optimal exact search
reaches target probability `1`, whereas the Yoder–Low–Chuang fixed-point algorithm
(`ℓ = 21, L = 43, δ = 0.316`) is NOT a sequence of QAAOs. -/
theorem nonvacuity_eight_qubit_witness (t : Fin 8 → Bool) :
    let s₀ := (hadamardLayerCircuit 8).run (fun _ ↦ false)
    let θ₀ := uniformInitAngle 256
    let K := groverExactCount θ₀
    let θK := (2 * (K : ℝ) + 1) * θ₀
    let βstar := optimalBeta θ₀ θK
    let γstar := optimalGamma θ₀ 0 βstar
    Cslib.Quantum.measureProb
      (qaaoOp s₀ (Cslib.Quantum.ket t) βstar γstar
        (((qaaoOp s₀ (Cslib.Quantum.ket t) Real.pi Real.pi) ^ K) s₀)) {t} = 1 ∧
    ¬ IsQAAOSequence s₀ (Cslib.Quantum.ket t) (ylcParams 21 (316 / 1000)) s₀ := by
  intro s₀ θ₀ K θK βstar γstar
  refine ⟨?_, ylc_eight_qubit_not_qaao_sequence t⟩
  have h := proposition2_exact_search_qubits (by norm_num : 2 ≤ 8) t
  simpa [s₀, θ₀, K, θK, βstar, γstar] using h

end Papers.arxiv_2105_09559

end
