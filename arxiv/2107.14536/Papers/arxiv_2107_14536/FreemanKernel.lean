module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantinos Poulias, "Diophantine
   inequalities of fractional degree", arXiv:2107.14536 (v1), https://arxiv.org/abs/2107.14536,
   DOI: https://doi.org/10.1112/mtk.12112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BlockConvolution
public import Papers.arxiv_2107_14536.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Freeman's Smooth Box-Majorant and Box-Minorant Kernels

Explicit $(h + 1)$-fold box-convolution construction and Fourier plateau properties of Freeman's
smooth kernels for Constantinos Poulias, *Diophantine Inequalities of Fractional Degree*,
*Mathematika* (2021), `arXiv:2107.14536v1`:

- Explicit construction of `freemanKernel` as a product of normalized sinc factors and its Fourier
  partner `freemanFourier`, proving `exists_freemanKernel` with an explicit constant depending only
  on $h$.
- Upper and lower Davenport–Heilbronn–Freeman kernels `freemanLowerKernel` and
  `freemanUpperKernel`, their uniform, reciprocal, and logarithmic decay bounds, and the
  transition-zone indicator comparison `freemanLowerUpperFourier_sandwich`.

## Main declarations

- `Papers.arxiv_2107_14536.integral_stdExp_mul_of_even`: Fourier integral bridge from
  `CircleMethod.stdExp` to `Real.realFourier` for even real functions.
- `Papers.arxiv_2107_14536.freemanKernel`, `Papers.arxiv_2107_14536.freemanFourier`,
  `Papers.arxiv_2107_14536.exists_freemanKernel`: Freeman's smooth even real kernel and its
  compactly supported plateau Fourier transform.
- `Papers.arxiv_2107_14536.freemanLowerKernel`, `Papers.arxiv_2107_14536.freemanUpperKernel`,
  `Papers.arxiv_2107_14536.freemanLowerUpperFourier_sandwich`: upper and lower kernels $K_\pm$
  and indicator comparisons against $\chi_\tau$.

## Source correspondence

- `main.tex` (`\label{lemma2.2.1}`, `\label{eq2.2.1}`–
  `\label{eq2.2.7}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_14536

open MeasureTheory Set
open scoped FourierTransform Topology

/-- For any even real function $f : \mathbb{R} \to \mathbb{R}$, the complex Fourier integral
$\int_{\mathbb{R}} e(\xi \alpha) f(\alpha)\,d\alpha$ equals `Real.realFourier f ξ`. -/
theorem integral_stdExp_mul_of_even {f : ℝ → ℝ} (hf : Function.Even f) (ξ : ℝ) :
    ∫ α : ℝ, CircleMethod.stdExp (ξ * α) * (f α : ℂ) = (Real.realFourier f ξ : ℂ) := by
  have h1 := Real.fourier_ofReal_eq_ofReal_realFourier hf (-ξ)
  rw [Real.fourier_real_eq_integral_exp_smul, Real.even_realFourier hf ξ] at h1
  rw [← h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun α ↦ ?_)
  dsimp only
  rw [CircleMethod.stdExp_def, smul_eq_mul]
  congr 1; congr 1; push_cast; ring

/-! ### Private symmetric-box and iterated-convolution helpers -/

private noncomputable def symBox (r x : ℝ) : ℝ :=
  (Set.Icc (-r) r).indicator (fun _ ↦ (1 : ℝ)) x

private lemma symBox_even (r : ℝ) : Function.Even (symBox r) := fun x ↦ by
  have heq : (-x ∈ Set.Icc (-r) r) ↔ (x ∈ Set.Icc (-r) r) := by
    simp only [mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases hx : x ∈ Set.Icc (-r) r
  · simp [symBox, hx, heq.mpr hx]
  · simp [symBox, hx, mt heq.mp hx]

private lemma symBox_nonneg (r x : ℝ) : 0 ≤ symBox r x :=
  indicator_nonneg (fun _ _ ↦ zero_le_one) x

private lemma symBox_le_one (r x : ℝ) : symBox r x ≤ 1 := by
  by_cases hx : x ∈ Set.Icc (-r) r <;> simp [symBox, hx]

private lemma integrable_symBox (r : ℝ) : Integrable (symBox r) := by
  unfold symBox
  exact (integrable_indicator_iff measurableSet_Icc).mpr continuousOn_const.integrableOn_Icc

private lemma integral_symBox {r : ℝ} (hr : 0 ≤ r) : ∫ x : ℝ, symBox r x = 2 * r := by
  unfold symBox
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Icc_of_le (by linarith)]
  ring

private lemma realFourier_symBox {r : ℝ} (hr : 0 ≤ r) (α : ℝ) :
    Real.realFourier (symBox r) α = 2 * r * Real.sinc (2 * Real.pi * r * α) := by
  rw [Real.realFourier_eq_integral_cos (integrable_symBox r) α]
  have hind : (fun x : ℝ ↦ symBox r x * Real.cos (2 * Real.pi * x * α)) =
      (Set.Icc (-r) r).indicator (fun x : ℝ ↦ Real.cos (2 * Real.pi * α * x)) := by
    ext x; by_cases hx : x ∈ Set.Icc (-r) r <;> simp [symBox, hx, mul_comm, mul_left_comm]
  rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp
  by_cases hα : α = 0
  · subst hα; simp [intervalIntegral.integral_const]; ring
  · set c : ℝ := 2 * Real.pi * α
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hα
    have hderiv : ∀ x ∈ Set.uIcc (-r) r,
        HasDerivAt (fun t : ℝ ↦ Real.sin (c * t) / c) (Real.cos (c * x)) x := fun x _ ↦ by
      convert (((hasDerivAt_id' x).const_mul c).sin).div_const c using 1
      field_simp [hc]
    have hcont : IntervalIntegrable (fun x : ℝ ↦ Real.cos (c * x)) volume (-r) r :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [show (fun x : ℝ ↦ Real.cos (2 * Real.pi * α * x)) = fun x : ℝ ↦ Real.cos (c * x) from rfl,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont,
      Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        hrpos.ne') hα)]
    simp only [c, mul_neg, Real.sin_neg, neg_div, sub_neg_eq_add]
    field_simp [Real.pi_ne_zero, hα, hrpos.ne']; ring

private noncomputable def unitBox (r x : ℝ) : ℝ := (2 * r)⁻¹ * symBox r x

private lemma unitBox_even (r : ℝ) : Function.Even (unitBox r) := fun x ↦ by
  simp [unitBox, symBox_even r x]

private lemma unitBox_nonneg {r : ℝ} (hr : 0 < r) (x : ℝ) : 0 ≤ unitBox r x :=
  mul_nonneg (inv_nonneg.mpr (by positivity)) (symBox_nonneg r x)

private lemma integrable_unitBox (r : ℝ) : Integrable (unitBox r) :=
  (integrable_symBox r).const_mul (2 * r)⁻¹

private lemma integral_unitBox {r : ℝ} (hr : 0 < r) : ∫ x : ℝ, unitBox r x = 1 := by
  unfold unitBox
  rw [integral_const_mul, integral_symBox hr.le, inv_mul_cancel₀ (by positivity)]

private lemma abs_le_of_unitBox_ne_zero {r x : ℝ} (hx : unitBox r x ≠ 0) : |x| ≤ r := by
  have hmem : x ∈ Set.Icc (-r) r := by
    by_contra hnot; exact hx (by simp [unitBox, symBox, indicator_of_notMem hnot])
  exact abs_le.mpr hmem

private lemma realFourier_unitBox {r : ℝ} (hr : 0 < r) (α : ℝ) :
    Real.realFourier (unitBox r) α = Real.sinc (2 * Real.pi * r * α) := by
  have hlin : Real.realFourier (unitBox r) α = (2 * r)⁻¹ * Real.realFourier (symBox r) α := by
    rw [Real.realFourier_eq_integral_cos (integrable_unitBox r) α,
      Real.realFourier_eq_integral_cos (integrable_symBox r) α, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [unitBox, mul_assoc])
  rw [hlin, realFourier_symBox hr.le α, inv_mul_cancel_left₀ (by positivity)]

private noncomputable def iterBoxConv : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, R, _ => symBox R
  | k + 1, R, ε => Real.realConv (unitBox ε) (iterBoxConv k R ε)

private lemma iterBoxConv_even (k : ℕ) (R ε : ℝ) : Function.Even (iterBoxConv k R ε) := by
  induction k with
  | zero => exact symBox_even R
  | succ _ ih => exact Real.even_realConv (unitBox_even ε) ih

private lemma iterBoxConv_integrable (k : ℕ) (R ε : ℝ) : Integrable (iterBoxConv k R ε) := by
  induction k with
  | zero => exact integrable_symBox R
  | succ _ ih => exact Real.integrable_realConv (integrable_unitBox ε) ih

private lemma iterBoxConv_nonneg_and_le_one (k : ℕ) {R ε : ℝ} (hε : 0 < ε) :
    ∀ ξ : ℝ, 0 ≤ iterBoxConv k R ε ξ ∧ iterBoxConv k R ε ξ ≤ 1 := by
  induction k with
  | zero => exact fun ξ ↦ ⟨symBox_nonneg R ξ, symBox_le_one R ξ⟩
  | succ k ih =>
    refine fun ξ ↦ ⟨?_, ?_⟩
    · rw [iterBoxConv, Real.realConv_def]
      exact integral_nonneg fun y ↦ mul_nonneg (unitBox_nonneg hε y) (ih (ξ - y)).1
    · rw [iterBoxConv, Real.realConv_def, ← integral_unitBox hε]
      exact integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun y ↦ mul_nonneg (unitBox_nonneg hε y) (ih (ξ - y)).1)
        (integrable_unitBox ε) (Filter.Eventually.of_forall fun y ↦
          mul_le_of_le_one_right (unitBox_nonneg hε y) (ih (ξ - y)).2)

private lemma abs_le_of_iterBoxConv_ne_zero (k : ℕ) {R ε : ℝ} :
    ∀ {ξ : ℝ}, iterBoxConv k R ε ξ ≠ 0 → |ξ| ≤ R + (k : ℝ) * ε := by
  induction k with
  | zero =>
    intro ξ hξ
    have hmem : ξ ∈ Set.Icc (-R) R := by
      by_contra hnot; exact hξ (by simp [iterBoxConv, symBox, indicator_of_notMem hnot])
    simpa using abs_le.mpr hmem
  | succ k ih =>
    intro ξ hξ
    have hle := Real.abs_le_add_of_realConv_ne_zero
      (fun _ hx ↦ abs_le_of_unitBox_ne_zero hx) (fun _ hy ↦ ih hy) hξ
    push_cast; linarith

private lemma iterBoxConv_eq_one_of_abs_le (k : ℕ) {R ε : ℝ} (hε : 0 < ε) :
    ∀ {ξ : ℝ}, |ξ| ≤ R - (k : ℝ) * ε → iterBoxConv k R ε ξ = 1 := by
  induction k with
  | zero =>
    intro ξ hξ
    have hξ' : |ξ| ≤ R := by simpa using hξ
    change symBox R ξ = 1; unfold symBox
    exact indicator_of_mem (mem_Icc.mpr (abs_le.mp hξ')) _
  | succ k ih =>
    intro ξ hξ
    rw [iterBoxConv, Real.realConv_def, ← integral_unitBox hε]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : unitBox ε y = 0
    · simp [hy]
    · have hy_abs : |y| ≤ ε := abs_le_of_unitBox_ne_zero hy
      have hsub : |ξ - y| ≤ R - (k : ℝ) * ε := by
        calc |ξ - y| ≤ |ξ| + |y| := abs_sub ξ y
          _ ≤ (R - ((k + 1 : ℕ) : ℝ) * ε) + ε := add_le_add hξ hy_abs
          _ = R - (k : ℝ) * ε := by push_cast; ring
      rw [ih hsub, mul_one]

private lemma continuous_iterBoxConv_of_one_le :
    ∀ {k : ℕ}, 1 ≤ k → ∀ {R ε : ℝ}, 0 ≤ R → 0 < ε → Continuous (iterBoxConv k R ε)
  | 0, hk, _, _, _, _ => absurd hk (by decide)
  | 1, _, R, ε, hR, _ => by
    have heq : iterBoxConv 1 R ε = fun ξ : ℝ ↦
        (∫ y in (0 : ℝ)..(ξ + R), unitBox ε y) - ∫ y in (0 : ℝ)..(ξ - R), unitBox ε y := by
      ext ξ; change Real.realConv (unitBox ε) (symBox R) ξ = _
      rw [Real.realConv_def]
      have hind : (fun y : ℝ ↦ unitBox ε y * symBox R (ξ - y)) =
          (Set.Icc (ξ - R) (ξ + R)).indicator (unitBox ε) := by
        ext y; simp only [symBox, indicator_apply, mem_Icc]
        split_ifs with h1 h2 h2
        · ring
        · exfalso; exact h2 ⟨by linarith, by linarith⟩
        · exfalso; exact h1 ⟨by linarith, by linarith⟩
        · ring
      rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : ξ - R ≤ ξ + R),
        ← intervalIntegral.integral_add_adjacent_intervals
          (a := ξ - R) (b := 0) (c := ξ + R)
          (integrable_unitBox ε).intervalIntegrable (integrable_unitBox ε).intervalIntegrable,
        intervalIntegral.integral_symm 0 (ξ - R)]
      ring
    rw [heq]
    have hprim := (integrable_unitBox ε).continuous_primitive 0
    exact (hprim.comp (by fun_prop)).sub (hprim.comp (by fun_prop))
  | k + 2, _, R, ε, hR, hε =>
    Real.continuous_realConv (integrable_unitBox ε)
      (continuous_iterBoxConv_of_one_le (by omega) hR hε)
      ⟨1, fun u ↦ by
        obtain ⟨h0, h1⟩ := iterBoxConv_nonneg_and_le_one (k + 1) hε (R := R) u
        rw [abs_of_nonneg h0]; exact h1⟩

private lemma realFourier_iterBoxConv (k : ℕ) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (α : ℝ) :
    Real.realFourier (iterBoxConv k R ε) α =
      2 * R * Real.sinc (2 * Real.pi * R * α) * (Real.sinc (2 * Real.pi * ε * α)) ^ k := by
  induction k with
  | zero => simp [iterBoxConv, realFourier_symBox hR α]
  | succ k ih =>
    have hconv := congrFun (Real.realFourier_realConv_eq_mul (unitBox_even ε)
      (iterBoxConv_even k R ε) (integrable_unitBox ε) (iterBoxConv_integrable k R ε)) α
    change Real.realFourier (Real.realConv (unitBox ε) (iterBoxConv k R ε)) α = _
    rw [hconv, Pi.mul_apply, realFourier_unitBox hε α, ih]; ring

/-! ### Freeman's smooth kernel and Fourier plateau -/

/-- Freeman's smooth even real kernel
$K(\alpha; h, a, b) = (a + b)\,\mathrm{sinc}(\pi (a + b) \alpha)\,
\mathrm{sinc}\!\left(\pi \frac{b - a}{h} \alpha\right)^h$. -/
noncomputable def freemanKernel (h : ℕ) (a b α : ℝ) : ℝ :=
  (a + b) * Real.sinc (Real.pi * (a + b) * α) *
    (Real.sinc (Real.pi * ((b - a) / (h : ℝ)) * α)) ^ h

/-- Definitional unfolding of `freemanKernel`. -/
theorem freemanKernel_def (h : ℕ) (a b α : ℝ) :
    freemanKernel h a b α =
      (a + b) * Real.sinc (Real.pi * (a + b) * α) *
        (Real.sinc (Real.pi * ((b - a) / (h : ℝ)) * α)) ^ h := by rfl

@[simp, grind =]
theorem freemanKernel_neg (h : ℕ) (a b α : ℝ) :
    freemanKernel h a b (-α) = freemanKernel h a b α := by
  simp [freemanKernel_def, mul_neg]

@[simp, grind =]
theorem freemanKernel_zero (h : ℕ) (a b : ℝ) : freemanKernel h a b 0 = a + b := by
  simp [freemanKernel_def]

/-- Continuity of `freemanKernel h a b`. -/
@[fun_prop]
theorem continuous_freemanKernel (h : ℕ) (a b : ℝ) : Continuous (freemanKernel h a b) := by
  rw [funext (freemanKernel_def h a b)]; fun_prop

private lemma abs_sinc_le_inv_abs {x : ℝ} (hx : x ≠ 0) : |Real.sinc x| ≤ |x|⁻¹ := by
  rw [Real.sinc_of_ne_zero hx, abs_div, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg x)) (Real.abs_sin_le_one x)

private lemma mul_abs_sinc_pi_mul_le {c α : ℝ} (hc : 0 < c) (hα : α ≠ 0) :
    c * |Real.sinc (Real.pi * c * α)| ≤ |α|⁻¹ := by
  have harg : Real.pi * c * α ≠ 0 := mul_ne_zero (mul_ne_zero Real.pi_ne_zero hc.ne') hα
  calc c * |Real.sinc (Real.pi * c * α)|
      ≤ c * |Real.pi * c * α|⁻¹ := mul_le_mul_of_nonneg_left (abs_sinc_le_inv_abs harg) hc.le
    _ = (Real.pi * |α|)⁻¹ := by
        rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hc]
        field_simp [Real.pi_ne_zero, hc.ne', abs_ne_zero.mpr hα]
    _ ≤ |α|⁻¹ := inv_anti₀ (abs_pos.mpr hα)
        (le_mul_of_one_le_left (abs_nonneg α) (by linarith [Real.two_le_pi]))

/-- Uniform upper bound $|K(\alpha; h, a, b)| \le 2 b$ for $0 < a < b$. -/
theorem abs_freemanKernel_le_two_mul {h : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (α : ℝ) :
    |freemanKernel h a b α| ≤ 2 * b := by
  have hab_pos : 0 < a + b := by linarith
  rw [freemanKernel_def, abs_mul, abs_mul, abs_of_pos hab_pos, abs_pow]
  have hs1 : |Real.sinc (Real.pi * (a + b) * α)| ≤ 1 := Real.abs_sinc_le_one _
  have hs2 : |Real.sinc (Real.pi * ((b - a) / (h : ℝ)) * α)| ^ h ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
  calc (a + b) * |Real.sinc (Real.pi * (a + b) * α)| *
        |Real.sinc (Real.pi * ((b - a) / (h : ℝ)) * α)| ^ h
      ≤ (a + b) * 1 * 1 := by gcongr
    _ ≤ 2 * b := by linarith

/-- Reciprocal decay bound $|K(\alpha; h, a, b)| \le |\alpha|^{-1}$ for $0 < a < b$ and
$\alpha \ne 0$. -/
theorem abs_freemanKernel_le_inv_abs {h : ℕ} {a b α : ℝ} (ha : 0 < a) (hab : a < b)
    (hα : α ≠ 0) : |freemanKernel h a b α| ≤ |α|⁻¹ := by
  have hab_pos : 0 < a + b := by linarith
  rw [freemanKernel_def, abs_mul, abs_mul, abs_of_pos hab_pos, abs_pow]
  have hs2 : |Real.sinc (Real.pi * ((b - a) / (h : ℝ)) * α)| ^ h ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
  exact (mul_le_of_le_one_right (by positivity) hs2).trans (mul_abs_sinc_pi_mul_le hab_pos hα)

/-- High-order decay bound $|K(\alpha; h, a, b)| \le h^h |\alpha|^{-(h+1)} (b - a)^{-h}$ for
$1 \le h$, $0 < a < b$, and $\alpha \ne 0$. -/
theorem abs_freemanKernel_le_pow {h : ℕ} (hh : 1 ≤ h) {a b α : ℝ} (ha : 0 < a) (hab : a < b)
    (hα : α ≠ 0) :
    |freemanKernel h a b α| ≤
      (h : ℝ) ^ h * |α| ^ (-(h + 1 : ℤ)) * (b - a) ^ (-(h : ℤ)) := by
  have hab_pos : 0 < a + b := by linarith
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have harg2 : Real.pi * ((b - a) / (h : ℝ)) * α ≠ 0 :=
    mul_ne_zero (mul_ne_zero Real.pi_ne_zero (div_ne_zero hba_pos.ne' hh_pos.ne')) hα
  have hs2 : |Real.sinc (Real.pi * ((b - a) / (h : ℝ)) * α)| ≤
      (h : ℝ) * |α|⁻¹ * (b - a)⁻¹ := by
    calc |Real.sinc (Real.pi * ((b - a) / (h : ℝ)) * α)|
        ≤ |Real.pi * ((b - a) / (h : ℝ)) * α|⁻¹ := abs_sinc_le_inv_abs harg2
      _ = (h : ℝ) / (Real.pi * ((b - a) * |α|)) := by
          rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (div_pos hba_pos hh_pos)]
          field_simp [Real.pi_ne_zero, hba_pos.ne', hh_pos.ne', abs_ne_zero.mpr hα]
      _ ≤ (h : ℝ) / (1 * ((b - a) * |α|)) := by gcongr; linarith [Real.two_le_pi]
      _ = (h : ℝ) * |α|⁻¹ * (b - a)⁻¹ := by field_simp [hba_pos.ne', abs_ne_zero.mpr hα]
  rw [freemanKernel_def, abs_mul, abs_mul, abs_of_pos hab_pos, abs_pow]
  calc (a + b) * |Real.sinc (Real.pi * (a + b) * α)| *
        |Real.sinc (Real.pi * ((b - a) / (h : ℝ)) * α)| ^ h
      ≤ |α|⁻¹ * ((h : ℝ) * |α|⁻¹ * (b - a)⁻¹) ^ h :=
        mul_le_mul (mul_abs_sinc_pi_mul_le hab_pos hα)
          (pow_le_pow_left₀ (abs_nonneg _) hs2 h)
          (pow_nonneg (abs_nonneg _) h) (inv_nonneg.mpr (abs_nonneg α))
    _ = (h : ℝ) ^ h * |α| ^ (-(h + 1 : ℤ)) * (b - a) ^ (-(h : ℤ)) := by
        rw [mul_pow, mul_pow, inv_pow, inv_pow,
          show (-(h + 1 : ℤ)) = -(((h + 1 : ℕ) : ℤ)) by omega,
          zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, pow_succ']
        ring

/-- Integrability of `freemanKernel h a b` on $\mathbb{R}$ for $1 \le h$ and $0 < a < b$. -/
theorem integrable_freemanKernel {h : ℕ} (hh : 1 ≤ h) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Integrable (freemanKernel h a b) := by
  set C : ℝ := max (2 * b) ((h : ℝ) ^ h * (b - a) ^ (-(h : ℤ)))
  have hC : 0 < C := lt_max_of_lt_left (by linarith)
  refine (integrable_inv_one_add_sq.const_mul (2 * C)).mono'
    (continuous_freemanKernel h a b).aestronglyMeasurable
    (Filter.Eventually.of_forall fun α ↦ ?_)
  rw [Real.norm_eq_abs]
  rcases le_or_gt |α| 1 with hα | hα
  · have hsq : α ^ 2 ≤ 1 := by rwa [sq_le_one_iff_abs_le_one]
    calc |freemanKernel h a b α|
        ≤ C := (abs_freemanKernel_le_two_mul ha hab α).trans (le_max_left _ _)
      _ ≤ 2 * C * (1 + α ^ 2)⁻¹ := by rw [le_mul_inv_iff₀ (by positivity)]; nlinarith
  · have hne : α ≠ 0 := fun h0 ↦ by norm_num [h0] at hα
    have hzpow : |α| ^ (-(h + 1 : ℤ)) ≤ (α ^ 2)⁻¹ := by
      rw [show (-(h + 1 : ℤ)) = -(((h + 1 : ℕ) : ℤ)) by omega, zpow_neg, zpow_natCast]
      exact inv_anti₀ (sq_pos_of_ne_zero hne) (sq_abs α ▸ pow_le_pow_right₀ hα.le (by omega))
    have hsq : 1 < α ^ 2 := by rwa [one_lt_sq_iff_one_lt_abs]
    have hinv : (α ^ 2)⁻¹ ≤ 2 * (1 + α ^ 2)⁻¹ := by
      calc (α ^ 2)⁻¹ = 2 * (2 * α ^ 2)⁻¹ := by field_simp [hne]
        _ ≤ 2 * (1 + α ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith)) zero_le_two
    calc |freemanKernel h a b α|
        ≤ ((h : ℝ) ^ h * (b - a) ^ (-(h : ℤ))) * |α| ^ (-(h + 1 : ℤ)) := by
          linarith [abs_freemanKernel_le_pow hh ha hab hne]
      _ ≤ C * (α ^ 2)⁻¹ := mul_le_mul (le_max_right _ _) hzpow (by positivity) hC.le
      _ ≤ 2 * C * (1 + α ^ 2)⁻¹ :=
          (mul_le_mul_of_nonneg_left hinv hC.le).trans_eq (by ring)

/-- Real Fourier partner $\psi(\xi; h, a, b) = \int_{\mathbb{R}} \cos(2\pi \xi \alpha)
K(\alpha; h, a, b)\,d\alpha$ of `freemanKernel`. -/
noncomputable def freemanFourier (h : ℕ) (a b ξ : ℝ) : ℝ :=
  Real.realFourier (freemanKernel h a b) ξ

/-- Definitional unfolding of `freemanFourier`. -/
theorem freemanFourier_def (h : ℕ) (a b ξ : ℝ) :
    freemanFourier h a b ξ = Real.realFourier (freemanKernel h a b) ξ := by rfl

/-- Complex Fourier transform identity
$\int_{\mathbb{R}} e(\xi \alpha) K(\alpha; h, a, b)\,d\alpha = \psi(\xi; h, a, b)$. -/
theorem freemanKernel_fourier (h : ℕ) (a b ξ : ℝ) :
    ∫ α : ℝ, CircleMethod.stdExp (ξ * α) * (freemanKernel h a b α : ℂ) =
      (freemanFourier h a b ξ : ℂ) :=
  integral_stdExp_mul_of_even (freemanKernel_neg h a b) ξ

private lemma freemanFourier_eq_iterBoxConv {h : ℕ} (hh : 1 ≤ h) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    freemanFourier h a b = iterBoxConv h ((a + b) / 2) ((b - a) / (2 * (h : ℝ))) := by
  set R : ℝ := (a + b) / 2
  set ε : ℝ := (b - a) / (2 * (h : ℝ))
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hR : 0 < R := by dsimp [R]; linarith
  have hε : 0 < ε := by dsimp [ε]; exact div_pos (sub_pos.mpr hab) (by positivity)
  have hhat : Real.realFourier (iterBoxConv h R ε) = freemanKernel h a b := by
    ext α
    rw [realFourier_iterBoxConv h hR.le hε α, freemanKernel_def]
    have h1 : 2 * R = a + b := by dsimp [R]; ring
    have h2 : 2 * Real.pi * R * α = Real.pi * (a + b) * α := by dsimp [R]; ring
    have h3 : 2 * Real.pi * ε * α = Real.pi * ((b - a) / (h : ℝ)) * α := by
      dsimp [ε]; field_simp [hh_pos.ne']
    rw [h1, h2, h3]
  rw [funext (freemanFourier_def h a b), ← hhat]
  exact Real.realFourier_realFourier_eq_of_even
    (continuous_iterBoxConv_of_one_le hh hR.le hε) (iterBoxConv_even h R ε)
    (iterBoxConv_integrable h R ε) (hhat ▸ integrable_freemanKernel hh ha hab)

/-- Range bound $\psi(\xi; h, a, b) \in [0, 1]$ for $1 \le h$ and $0 < a < b$. -/
theorem freemanFourier_mem_Icc {h : ℕ} (hh : 1 ≤ h) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (ξ : ℝ) : freemanFourier h a b ξ ∈ Set.Icc 0 1 := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  rw [freemanFourier_eq_iterBoxConv hh ha hab]
  exact iterBoxConv_nonneg_and_le_one h (div_pos (sub_pos.mpr hab) (by positivity)) ξ

/-- Vanishing $\psi(\xi; h, a, b) = 0$ for $|\xi| \ge b$ when $1 \le h$ and $0 < a < b$. -/
theorem freemanFourier_eq_zero_of_le_abs {h : ℕ} (hh : 1 ≤ h) {a b ξ : ℝ} (ha : 0 < a)
    (hab : a < b) (hξ : b ≤ |ξ|) : freemanFourier h a b ξ = 0 := by
  rw [freemanFourier_eq_iterBoxConv hh ha hab]
  set R : ℝ := (a + b) / 2
  set ε : ℝ := (b - a) / (2 * (h : ℝ))
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hb_pos : 0 < b := ha.trans hab
  have hR : 0 ≤ R := by dsimp [R]; linarith
  have hε : 0 < ε := by dsimp [ε]; exact div_pos (sub_pos.mpr hab) (by positivity)
  have hsum : R + (h : ℝ) * ε = b := by dsimp [R, ε]; field_simp [hh_pos.ne']; ring
  have hseq : ∀ n : ℕ, iterBoxConv h R ε ((1 + 1 / ((n : ℝ) + 1)) * ξ) = 0 := fun n ↦ by
    by_contra hne
    have hle := abs_le_of_iterBoxConv_ne_zero h hne
    have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
    rw [abs_mul, abs_of_pos (by linarith)] at hle
    nlinarith
  have htend : Filter.Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) * ξ) Filter.atTop (𝓝 ξ) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      tendsto_one_div_add_atTop_nhds_zero_nat).mul (tendsto_const_nhds (x := ξ))
  have hc := (continuous_iterBoxConv_of_one_le hh hR hε).continuousAt.tendsto.comp htend
  have hzero : Filter.Tendsto (fun n : ℕ ↦ iterBoxConv h R ε ((1 + 1 / ((n : ℝ) + 1)) * ξ))
      Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa only [hseq] using (tendsto_const_nhds (x := (0 : ℝ)) (f := Filter.atTop))
  exact tendsto_nhds_unique hc hzero

/-- Plateau $\psi(\xi; h, a, b) = 1$ for $|\xi| \le a$ when $1 \le h$ and $0 < a < b$. -/
theorem freemanFourier_eq_one_of_abs_le {h : ℕ} (hh : 1 ≤ h) {a b ξ : ℝ} (ha : 0 < a)
    (hab : a < b) (hξ : |ξ| ≤ a) : freemanFourier h a b ξ = 1 := by
  rw [freemanFourier_eq_iterBoxConv hh ha hab]
  set R : ℝ := (a + b) / 2
  set ε : ℝ := (b - a) / (2 * (h : ℝ))
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hε : 0 < ε := by dsimp [ε]; exact div_pos (sub_pos.mpr hab) (by positivity)
  have hdiff : R - (h : ℝ) * ε = a := by dsimp [R, ε]; field_simp [hh_pos.ne']; ring
  exact iterBoxConv_eq_one_of_abs_le h hε (hdiff ▸ hξ)

/-- Pointwise comparison $\chi_a(\xi) \le \psi(\xi; h, a, b) \le \chi_b(\xi)$ for $1 \le h$ and
$0 < a < b$. -/
theorem boxIndicator_le_freemanFourier_and_le_boxIndicator {h : ℕ} (hh : 1 ≤ h) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (ξ : ℝ) :
    boxIndicator a ξ ≤ freemanFourier h a b ξ ∧ freemanFourier h a b ξ ≤ boxIndicator b ξ := by
  obtain ⟨h0, h1⟩ := freemanFourier_mem_Icc hh ha hab ξ
  refine ⟨?_, ?_⟩
  · rw [boxIndicator_def]
    split_ifs with hlt
    · exact (freemanFourier_eq_one_of_abs_le hh ha hab hlt.le).ge
    · exact h0
  · rw [boxIndicator_def]
    split_ifs with hlt
    · exact h1
    · exact (freemanFourier_eq_zero_of_le_abs hh ha hab (not_lt.mp hlt)).le

/-- Freeman's smooth kernel lemma: for every integer $h \ge 1$, there exists a constant $C > 0$
depending only on $h$ such that for all $0 < a < b$, there is an even continuous integrable real
kernel $K$ whose Fourier transform $\psi(\xi) = \int_{\mathbb{R}} e(\xi \alpha) K(\alpha)\,d\alpha$
takes values in $[0, 1]$, vanishes on $|\xi| \ge b$, equals $1$ on $|\xi| \le a$, and satisfies
$|K(\alpha)| \le C \min\{b, |\alpha|^{-1}, |\alpha|^{-h-1} (b - a)^{-h}\}$. -/
theorem exists_freemanKernel {h : ℕ} (hh : 1 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ}, 0 < a → a < b →
      ∃ K : ℝ → ℝ, Function.Even K ∧ Continuous K ∧ Integrable K ∧
        (∃ ψ : ℝ → ℝ,
          (∀ ξ, ∫ α : ℝ, CircleMethod.stdExp (ξ * α) * (K α : ℂ) = (ψ ξ : ℂ)) ∧
          (∀ ξ, ψ ξ ∈ Set.Icc 0 1) ∧
          (∀ ξ, b ≤ |ξ| → ψ ξ = 0) ∧
          (∀ ξ, |ξ| ≤ a → ψ ξ = 1)) ∧
        (∀ α, |K α| ≤ C * b) ∧
        (∀ α, α ≠ 0 → |K α| ≤ C * |α|⁻¹) ∧
        (∀ α, α ≠ 0 → |K α| ≤ C * |α| ^ (-(h + 1 : ℤ)) * (b - a) ^ (-(h : ℤ))) := by
  refine ⟨max 2 ((h : ℝ) ^ h), lt_max_of_lt_left two_pos, fun {a b} ha hab ↦ ?_⟩
  have h1leC : (1 : ℝ) ≤ max 2 ((h : ℝ) ^ h) := by linarith [le_max_left (2 : ℝ) ((h : ℝ) ^ h)]
  refine ⟨freemanKernel h a b, freemanKernel_neg h a b, continuous_freemanKernel h a b,
    integrable_freemanKernel hh ha hab,
    ⟨freemanFourier h a b, freemanKernel_fourier h a b, freemanFourier_mem_Icc hh ha hab,
      fun ξ ↦ freemanFourier_eq_zero_of_le_abs hh ha hab,
      fun ξ ↦ freemanFourier_eq_one_of_abs_le hh ha hab⟩,
    fun α ↦ (abs_freemanKernel_le_two_mul ha hab α).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (ha.trans hab).le),
    fun α hα ↦ (abs_freemanKernel_le_inv_abs ha hab hα).trans
      (le_mul_of_one_le_left (inv_nonneg.mpr (abs_nonneg α)) h1leC),
    fun α hα ↦ (abs_freemanKernel_le_pow hh ha hab hα).trans ?_⟩
  gcongr
  exact le_max_right _ _

/-! ### Upper and lower kernels $K_\pm$ and indicator comparisons -/

/-- Lower Davenport–Heilbronn–Freeman kernel
$K_-(\alpha) = K(\alpha; h, \tau - \tau / \log P, \tau)$. -/
noncomputable def freemanLowerKernel (h : ℕ) (τ P α : ℝ) : ℝ :=
  freemanKernel h (τ - τ / Real.log P) τ α

/-- Definitional unfolding of `freemanLowerKernel`. -/
theorem freemanLowerKernel_def (h : ℕ) (τ P α : ℝ) :
    freemanLowerKernel h τ P α = freemanKernel h (τ - τ / Real.log P) τ α := by rfl

/-- Upper Davenport–Heilbronn–Freeman kernel
$K_+(\alpha) = K(\alpha; h, \tau, \tau + \tau / \log P)$. -/
noncomputable def freemanUpperKernel (h : ℕ) (τ P α : ℝ) : ℝ :=
  freemanKernel h τ (τ + τ / Real.log P) α

/-- Definitional unfolding of `freemanUpperKernel`. -/
theorem freemanUpperKernel_def (h : ℕ) (τ P α : ℝ) :
    freemanUpperKernel h τ P α = freemanKernel h τ (τ + τ / Real.log P) α := by rfl

@[simp, grind =]
theorem freemanLowerKernel_neg (h : ℕ) (τ P α : ℝ) :
    freemanLowerKernel h τ P (-α) = freemanLowerKernel h τ P α :=
  freemanKernel_neg h _ _ α

@[simp, grind =]
theorem freemanUpperKernel_neg (h : ℕ) (τ P α : ℝ) :
    freemanUpperKernel h τ P (-α) = freemanUpperKernel h τ P α :=
  freemanKernel_neg h _ _ α

private lemma tau_sub_div_log_pos_and_lt {τ P : ℝ} (hτ : 0 < τ) (hP : Real.exp 1 < P) :
    0 < τ - τ / Real.log P ∧ τ - τ / Real.log P < τ ∧ τ < τ + τ / Real.log P ∧
      1 < Real.log P := by
  have hlog : 1 < Real.log P := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hP
  have hdiv_pos : 0 < τ / Real.log P := div_pos hτ (zero_lt_one.trans hlog)
  have hdiv_lt : τ / Real.log P < τ := div_lt_self hτ hlog
  exact ⟨sub_pos.mpr hdiv_lt, by linarith, by linarith, hlog⟩

/-- Integrability of `freemanLowerKernel` for $1 \le h$, $\tau > 0$, and $P > e$. -/
theorem integrable_freemanLowerKernel {h : ℕ} (hh : 1 ≤ h) {τ P : ℝ} (hτ : 0 < τ)
    (hP : Real.exp 1 < P) : Integrable (freemanLowerKernel h τ P) := by
  obtain ⟨ha, hab, -, -⟩ := tau_sub_div_log_pos_and_lt hτ hP
  exact integrable_freemanKernel hh ha hab

/-- Integrability of `freemanUpperKernel` for $1 \le h$, $\tau > 0$, and $P > e$. -/
theorem integrable_freemanUpperKernel {h : ℕ} (hh : 1 ≤ h) {τ P : ℝ} (hτ : 0 < τ)
    (hP : Real.exp 1 < P) : Integrable (freemanUpperKernel h τ P) := by
  obtain ⟨-, -, hab, -⟩ := tau_sub_div_log_pos_and_lt hτ hP
  exact integrable_freemanKernel hh hτ hab

/-- Uniform bound $|K_-(\alpha)| \le 2 \tau$ for $\tau > 0$ and $P > e$. -/
theorem abs_freemanLowerKernel_le {h : ℕ} {τ P : ℝ} (hτ : 0 < τ) (hP : Real.exp 1 < P)
    (α : ℝ) : |freemanLowerKernel h τ P α| ≤ 2 * τ := by
  obtain ⟨ha, hab, -, -⟩ := tau_sub_div_log_pos_and_lt hτ hP
  exact abs_freemanKernel_le_two_mul ha hab α

/-- Uniform bound $|K_+(\alpha)| \le 4 \tau$ for $\tau > 0$ and $P > e$. -/
theorem abs_freemanUpperKernel_le {h : ℕ} {τ P : ℝ} (hτ : 0 < τ) (hP : Real.exp 1 < P)
    (α : ℝ) : |freemanUpperKernel h τ P α| ≤ 4 * τ := by
  obtain ⟨hsub, -, hab, -⟩ := tau_sub_div_log_pos_and_lt hτ hP
  exact (abs_freemanKernel_le_two_mul hτ hab α).trans (by linarith)

/-- Reciprocal bound $|K_-(\alpha)| \le |\alpha|^{-1}$ for $\tau > 0$, $P > e$, and
$\alpha \ne 0$. -/
theorem abs_freemanLowerKernel_le_inv_abs {h : ℕ} {τ P α : ℝ} (hτ : 0 < τ) (hP : Real.exp 1 < P)
    (hα : α ≠ 0) : |freemanLowerKernel h τ P α| ≤ |α|⁻¹ := by
  obtain ⟨ha, hab, -, -⟩ := tau_sub_div_log_pos_and_lt hτ hP
  exact abs_freemanKernel_le_inv_abs ha hab hα

/-- Reciprocal bound $|K_+(\alpha)| \le |\alpha|^{-1}$ for $\tau > 0$, $P > e$, and
$\alpha \ne 0$. -/
theorem abs_freemanUpperKernel_le_inv_abs {h : ℕ} {τ P α : ℝ} (hτ : 0 < τ) (hP : Real.exp 1 < P)
    (hα : α ≠ 0) : |freemanUpperKernel h τ P α| ≤ |α|⁻¹ := by
  obtain ⟨-, -, hab, -⟩ := tau_sub_div_log_pos_and_lt hτ hP
  exact abs_freemanKernel_le_inv_abs hτ hab hα

/-- Logarithmic high-order decay $|K_-(\alpha)| \le (h / \tau)^h (\log P)^h |\alpha|^{-(h+1)}$ for
$1 \le h$, $\tau > 0$, $P > e$, and $\alpha \ne 0$. -/
theorem abs_freemanLowerKernel_le_log_pow {h : ℕ} (hh : 1 ≤ h) {τ P α : ℝ} (hτ : 0 < τ)
    (hP : Real.exp 1 < P) (hα : α ≠ 0) :
    |freemanLowerKernel h τ P α| ≤
      ((h : ℝ) / τ) ^ h * (Real.log P) ^ h * |α| ^ (-(h + 1 : ℤ)) := by
  obtain ⟨ha, hab, -, hlog⟩ := tau_sub_div_log_pos_and_lt hτ hP
  have hlog_pos : 0 < Real.log P := zero_lt_one.trans hlog
  refine (abs_freemanKernel_le_pow hh ha hab hα).trans ?_
  rw [show τ - (τ - τ / Real.log P) = τ / Real.log P by ring,
    zpow_neg (τ / Real.log P) (h : ℤ), zpow_natCast, div_pow, div_pow]
  exact le_of_eq (by field_simp [hτ.ne', hlog_pos.ne'])

/-- Logarithmic high-order decay $|K_+(\alpha)| \le (h / \tau)^h (\log P)^h |\alpha|^{-(h+1)}$ for
$1 \le h$, $\tau > 0$, $P > e$, and $\alpha \ne 0$. -/
theorem abs_freemanUpperKernel_le_log_pow {h : ℕ} (hh : 1 ≤ h) {τ P α : ℝ} (hτ : 0 < τ)
    (hP : Real.exp 1 < P) (hα : α ≠ 0) :
    |freemanUpperKernel h τ P α| ≤
      ((h : ℝ) / τ) ^ h * (Real.log P) ^ h * |α| ^ (-(h + 1 : ℤ)) := by
  obtain ⟨-, -, hab, hlog⟩ := tau_sub_div_log_pos_and_lt hτ hP
  have hlog_pos : 0 < Real.log P := zero_lt_one.trans hlog
  refine (abs_freemanKernel_le_pow hh hτ hab hα).trans ?_
  rw [show τ + τ / Real.log P - τ = τ / Real.log P by ring,
    zpow_neg (τ / Real.log P) (h : ℤ), zpow_natCast, div_pow, div_pow]
  exact le_of_eq (by field_simp [hτ.ne', hlog_pos.ne'])

/-- Indicator-comparison and transition-zone approximation properties of the Fourier transforms of
`freemanLowerKernel` and `freemanUpperKernel` against `boxIndicator τ` for $1 \le h$, $\tau > 0$,
and $P > e$. -/
theorem freemanLowerUpperFourier_sandwich {h : ℕ} (hh : 1 ≤ h) {τ P : ℝ} (hτ : 0 < τ)
    (hP : Real.exp 1 < P) (ξ : ℝ) :
    freemanFourier h (τ - τ / Real.log P) τ ξ ≤ boxIndicator τ ξ ∧
      boxIndicator τ ξ ≤ freemanFourier h τ (τ + τ / Real.log P) ξ ∧
      |freemanFourier h (τ - τ / Real.log P) τ ξ - boxIndicator τ ξ| ≤ 1 ∧
      |freemanFourier h τ (τ + τ / Real.log P) ξ - boxIndicator τ ξ| ≤ 1 ∧
      (τ / Real.log P < |(|ξ| - τ)| →
        freemanFourier h (τ - τ / Real.log P) τ ξ = boxIndicator τ ξ ∧
          freemanFourier h τ (τ + τ / Real.log P) ξ = boxIndicator τ ξ) := by
  obtain ⟨ha, hab1, hab2, -⟩ := tau_sub_div_log_pos_and_lt hτ hP
  have hlow := boxIndicator_le_freemanFourier_and_le_boxIndicator hh ha hab1 ξ
  have hupp := boxIndicator_le_freemanFourier_and_le_boxIndicator hh hτ hab2 ξ
  obtain ⟨hl0, hl1⟩ := freemanFourier_mem_Icc hh ha hab1 ξ
  obtain ⟨hu0, hu1⟩ := freemanFourier_mem_Icc hh hτ hab2 ξ
  have hbi : 0 ≤ boxIndicator τ ξ ∧ boxIndicator τ ξ ≤ 1 := by
    rw [boxIndicator_def]; split_ifs <;> constructor <;> norm_num
  refine ⟨hlow.2, hupp.1, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩, fun hfar ↦ ?_⟩
  rcases lt_abs.mp hfar with hgt | hlt
  · have hge1 : τ ≤ |ξ| := by linarith
    have hge2 : τ + τ / Real.log P ≤ |ξ| := by linarith
    have hbi0 : boxIndicator τ ξ = 0 := by simp [boxIndicator_def, not_lt.mpr hge1]
    rw [freemanFourier_eq_zero_of_le_abs hh ha hab1 hge1,
      freemanFourier_eq_zero_of_le_abs hh hτ hab2 hge2, hbi0]
    exact ⟨rfl, rfl⟩
  · have hle1 : |ξ| ≤ τ - τ / Real.log P := by linarith
    have hlt2 : |ξ| < τ := by linarith
    have hbi1 : boxIndicator τ ξ = 1 := by simp [boxIndicator_def, hlt2]
    rw [freemanFourier_eq_one_of_abs_le hh ha hab1 hle1,
      freemanFourier_eq_one_of_abs_le hh hτ hab2 hlt2.le, hbi1]
    exact ⟨rfl, rfl⟩

end Papers.arxiv_2107_14536
