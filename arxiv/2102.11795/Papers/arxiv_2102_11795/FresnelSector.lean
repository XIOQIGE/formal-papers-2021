module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakir Aharonov, Jussi Behrndt, Fabrizio
   Colombo, Peter Schlosser, "A unified approach to Schrödinger evolution of superoscillations
   and supershifts", arXiv:2102.11795v1, https://arxiv.org/abs/2102.11795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Mehler
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Contour.StarConvex

/-!
# Complex Sectors, Error Function Bounds, and Half-Line Fresnel Integrals

This module formalizes the complex sector geometry, the modified complementary error function
$\Lambda(z) = e^{z^2}(1 - \mathrm{erf}(z))$, and the half-line Fresnel contour rotation theorem
for holomorphic weights of exponential or imaginary-exponential growth.

## Main declarations

* `Papers.«arxiv-2102.11795».sectorPlus`: The closed complex sector
  $S_\alpha^+ = \{z \in \mathbb{C} \mid 0 \le \arg(z) \le \alpha\}$.
* `Papers.«arxiv-2102.11795».doubleSector`: The symmetric double sector
  $S_\alpha = S_\alpha^+ \cup (-S_\alpha^+)$.
* `Papers.«arxiv-2102.11795».erfcModified`: The entire function
  $\Lambda(z) = e^{z^2}(1 - \mathrm{erf}(z))$.
* `Papers.«arxiv-2102.11795».fresnelHalfLine_tendsto_of_expNormBound`: Gaussian-regularized
  half-line Fresnel integral convergence under $|f(z)| \le A e^{B|z|}$.
* `Papers.«arxiv-2102.11795».fresnelHalfLine_tendsto_of_expImBound`: Improper half-line Fresnel
  integral convergence under $|f(z)| \le A e^{B \mathrm{Im}(z)}$.

## Source correspondence

* `Eq_Sector` (`main.tex:166`): `sectorPlus`.
* `Eq_Doublesector-` (`main.tex:347`): `doubleSector`.
* `Eq_Lambda_integral` (`main.tex:604`): `erfcModified` and `tendsto_erfcModified_atTop`.
* Proposition 2.1 (`main.tex:163-191`): `fresnelHalfLine_tendsto_of_expNormBound` and
  `fresnelHalfLine_tendsto_of_expImBound`.
-/

public section

namespace Papers.arxiv_2102_11795

open Complex Filter MeasureTheory Set Topology
open scoped Interval

/-- The closed complex sector $S_\alpha^+ = \{z \in \mathbb{C} \mid 0 \le \arg(z) \le \alpha\}$
for $\alpha \in (0, \pi / 2)$, including the origin where `Complex.arg 0 = 0`. -/
def sectorPlus (α : ℝ) : Set ℂ :=
  {z : ℂ | 0 ≤ Complex.arg z ∧ Complex.arg z ≤ α}

/-- Membership characterization for `sectorPlus`. -/
@[simp, grind =]
theorem mem_sectorPlus_iff {α : ℝ} {z : ℂ} :
    z ∈ sectorPlus α ↔ 0 ≤ Complex.arg z ∧ Complex.arg z ≤ α :=
  Iff.rfl

/-- The origin belongs to `sectorPlus α` whenever `0 ≤ α`. -/
theorem zero_mem_sectorPlus {α : ℝ} (hα : 0 ≤ α) : (0 : ℂ) ∈ sectorPlus α := by
  simp [sectorPlus, hα]

/-- Every nonnegative real belongs to `sectorPlus α` whenever `0 ≤ α`. -/
theorem ofReal_nonneg_mem_sectorPlus {α x : ℝ} (hα : 0 ≤ α) (hx : 0 ≤ x) :
    (x : ℂ) ∈ sectorPlus α := by
  simp [sectorPlus, Complex.arg_ofReal_of_nonneg hx, hα]

/-- A ray point `y * exp (I * θ)` with `0 ≤ y` and `0 ≤ θ ≤ α < π` belongs to `sectorPlus α`. -/
theorem mul_cexp_mem_sectorPlus {α y θ : ℝ} (hy : 0 ≤ y) (hθ₀ : 0 ≤ θ) (hθα : θ ≤ α)
    (hθπ : θ ≤ Real.pi) :
    (y : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ sectorPlus α := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simpa using zero_mem_sectorPlus (hθ₀.trans hθα)
  · have harg : Complex.arg ((y : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = θ := by
      rw [Complex.arg_real_mul _ hy_pos, mul_comm, Complex.arg_exp_mul_I]
      exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [Real.pi_pos], by linarith⟩
    rw [mem_sectorPlus_iff, harg]
    exact ⟨hθ₀, hθα⟩

/-- For `0 ≤ α < π / 2`, a point `z : ℂ` lies in `sectorPlus α` iff `0 ≤ z.re`, `0 ≤ z.im`,
and `z.im ≤ Real.tan α * z.re`. -/
theorem mem_sectorPlus_iff_re_im {α : ℝ} (hα₀ : 0 ≤ α) (hαπ : α < Real.pi / 2) {z : ℂ} :
    z ∈ sectorPlus α ↔ 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.im ≤ Real.tan α * z.re := by
  constructor
  · rintro ⟨h0, hα⟩
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · have harg_lt : Complex.arg z < Real.pi / 2 := lt_of_le_of_lt hα hαπ
      have hre_pos : 0 < z.re := by
        rcases Complex.arg_lt_pi_div_two_iff.mp harg_lt with hre | hneg
        · exact hre
        · rcases hneg with him | rfl
          · exfalso; linarith [Complex.arg_neg_iff.mpr him]
          · exact False.elim (hz rfl)
      have him_nonneg : 0 ≤ z.im := Complex.arg_nonneg_iff.mp h0
      have htan_le : z.im / z.re ≤ Real.tan α := by
        rw [← Complex.tan_arg]
        exact Real.strictMonoOn_tan.monotoneOn
          ⟨by linarith [Real.pi_pos], harg_lt⟩ ⟨by linarith [Real.pi_pos], hαπ⟩ hα
      exact ⟨hre_pos.le, him_nonneg, (div_le_iff₀ hre_pos).mp htan_le⟩
  · rintro ⟨hre, him, htan⟩
    rcases eq_or_ne z 0 with rfl | hz
    · exact zero_mem_sectorPlus hα₀
    · have h0 : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr him
      have hre_ne : z.re ≠ 0 := by
        intro hre0
        rw [hre0, mul_zero] at htan
        exact hz (Complex.ext hre0 (le_antisymm htan him))
      have hre_pos : 0 < z.re := lt_of_le_of_ne hre (Ne.symm hre_ne)
      have harg_lt : Complex.arg z < Real.pi / 2 :=
        Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
      refine ⟨h0, ?_⟩
      have htan_arg : Real.tan (Complex.arg z) ≤ Real.tan α := by
        rw [Complex.tan_arg]
        exact (div_le_iff₀ hre_pos).mpr htan
      by_contra hlt
      push Not at hlt
      have hstrict := Real.strictMonoOn_tan
        ⟨by linarith [Real.pi_pos], hαπ⟩ ⟨by linarith [Real.pi_pos], harg_lt⟩ hlt
      linarith

/-- Positive real scaling preserves `sectorPlus α`. -/
theorem smul_pos_mem_sectorPlus {α c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ∈ sectorPlus α) :
    (c : ℂ) * z ∈ sectorPlus α := by
  rw [mem_sectorPlus_iff, Complex.arg_real_mul _ hc]
  exact hz

/-- The symmetric double sector $S_\alpha = S_\alpha^+ \cup (-S_\alpha^+)$. -/
def doubleSector (α : ℝ) : Set ℂ :=
  sectorPlus α ∪ Neg.neg '' sectorPlus α

/-- Membership characterization for `doubleSector`. -/
@[simp, grind =]
theorem mem_doubleSector_iff {α : ℝ} {z : ℂ} :
    z ∈ doubleSector α ↔ z ∈ sectorPlus α ∨ -z ∈ sectorPlus α := by
  simp only [doubleSector, mem_union, mem_image]
  constructor
  · rintro (h | ⟨w, hw, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (by simpa using hw)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨-z, h, neg_neg z⟩

/-- The positive sector is contained in the double sector. -/
theorem sectorPlus_subset_doubleSector (α : ℝ) : sectorPlus α ⊆ doubleSector α :=
  fun _ hz => Or.inl hz

/-- Negation preserves `doubleSector α`. -/
theorem neg_mem_doubleSector {α : ℝ} {z : ℂ} (hz : z ∈ doubleSector α) :
    -z ∈ doubleSector α := by
  rw [mem_doubleSector_iff] at hz ⊢
  simpa [neg_neg] using hz.symm

/-- Every real number belongs to `doubleSector α` whenever `0 ≤ α`. -/
theorem ofReal_mem_doubleSector {α x : ℝ} (hα : 0 ≤ α) : (x : ℂ) ∈ doubleSector α := by
  rw [mem_doubleSector_iff]
  rcases le_total 0 x with hx | hx
  · exact Or.inl (ofReal_nonneg_mem_sectorPlus hα hx)
  · right
    rw [← Complex.ofReal_neg]
    exact ofReal_nonneg_mem_sectorPlus hα (neg_nonneg.mpr hx)

/-- Every point `y * exp (I * α)` with `y : ℝ` belongs to `doubleSector α`
for `0 ≤ α ≤ π`. -/
theorem mul_cexp_mem_doubleSector {α : ℝ} (hα₀ : 0 ≤ α) (hαπ : α ≤ Real.pi) (y : ℝ) :
    (y : ℂ) * Complex.exp (Complex.I * (α : ℂ)) ∈ doubleSector α := by
  rw [mem_doubleSector_iff]
  rcases le_total 0 y with hy | hy
  · exact Or.inl (mul_cexp_mem_sectorPlus hy hα₀ le_rfl hαπ)
  · right
    have hneg : -((y : ℂ) * Complex.exp (Complex.I * (α : ℂ))) =
        ((-y : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ)) := by
      push_cast; ring
    rw [hneg]
    exact mul_cexp_mem_sectorPlus (neg_nonneg.mpr hy) hα₀ le_rfl hαπ

/-- The modified complementary error function $\Lambda(z) = e^{z^2}(1 - \mathrm{erf}(z))$. -/
@[expose] noncomputable def erfcModified (z : ℂ) : ℂ :=
  Complex.exp (z ^ 2) * (1 - Complex.erf z)

/-- Defining equation for `erfcModified`. -/
theorem erfcModified_def (z : ℂ) :
    erfcModified z = Complex.exp (z ^ 2) * (1 - Complex.erf z) :=
  rfl

/-- `erfcModified 0 = 1`. -/
@[simp, grind =]
theorem erfcModified_zero : erfcModified 0 = 1 := by
  simp [erfcModified]

/-- Complex derivative of `erfcModified`:
$\Lambda'(z) = 2 z \Lambda(z) - \frac{2}{\sqrt{\pi}}$. -/
theorem hasDerivAt_erfcModified (z : ℂ) :
    HasDerivAt erfcModified
      (2 * z * erfcModified z - (2 / Real.sqrt Real.pi : ℂ)) z := by
  have h1 : HasDerivAt (fun w : ℂ => Complex.exp (w ^ 2))
      (Complex.exp (z ^ 2) * (2 * z)) z := by
    simpa [pow_one] using ((hasDerivAt_pow 2 z).cexp)
  have h2 : HasDerivAt (fun w : ℂ => (1 : ℂ) - Complex.erf w)
      (-((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-z ^ 2))) z :=
    (Complex.hasDerivAt_erf z).const_sub (1 : ℂ)
  have hprod := h1.mul h2
  refine hprod.congr_deriv ?_
  dsimp only [erfcModified]
  calc
    Complex.exp (z ^ 2) * (2 * z) * (1 - Complex.erf z) +
        Complex.exp (z ^ 2) * -((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-z ^ 2))
      = 2 * z * (Complex.exp (z ^ 2) * (1 - Complex.erf z)) -
          (2 / Real.sqrt Real.pi : ℂ) * (Complex.exp (z ^ 2) * Complex.exp (-z ^ 2)) := by ring
    _ = 2 * z * (Complex.exp (z ^ 2) * (1 - Complex.erf z)) -
          (2 / Real.sqrt Real.pi : ℂ) := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- `erfcModified` is entire on `ℂ`. -/
theorem differentiable_erfcModified : Differentiable ℂ erfcModified :=
  fun z => (hasDerivAt_erfcModified z).differentiableAt

/-- On the real axis, `erfcModified x` equals `Real.exp (x ^ 2) * TauCeti.Real.erfc x`. -/
theorem erfcModified_ofReal (x : ℝ) :
    erfcModified (x : ℂ) = ((Real.exp (x ^ 2) * TauCeti.Real.erfc x : ℝ) : ℂ) := by
  rw [erfcModified_def, Complex.erf_ofReal, TauCeti.Real.erfc_def]
  push_cast
  ring

/-- `erfcModified (x : ℂ)` converges to `0` as `x → +∞` along the real axis. -/
theorem tendsto_erfcModified_atTop :
    Tendsto (fun x : ℝ => erfcModified (x : ℂ)) atTop (𝓝 0) := by
  suffices h : Tendsto (fun x : ℝ => Real.exp (x ^ 2) * TauCeti.Real.erfc x) atTop (𝓝 0) by
    have h' := (Complex.continuous_ofReal.tendsto 0).comp h
    simpa [Function.comp_def, erfcModified_ofReal] using h'
  refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hnonneg : 0 ≤ Real.exp (x ^ 2) * TauCeti.Real.erfc x :=
    mul_nonneg (Real.exp_nonneg _) (TauCeti.Real.erfc_pos x).le
  rw [Real.norm_of_nonneg hnonneg]
  have hsqrt : Real.sqrt (x ^ 2 + 4 / Real.pi) ≥ x := by
    have hpi : 0 ≤ 4 / Real.pi := by positivity
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hden_pos : 0 < x + Real.sqrt (x ^ 2 + 4 / Real.pi) := by linarith
  have hkomatsu := TauCeti.Real.erfc_le_komatsu (by linarith : (0 : ℝ) ≤ x)
  have hbound1 : Real.exp (x ^ 2) * TauCeti.Real.erfc x ≤
      2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 4 / Real.pi))) := by
    calc
      Real.exp (x ^ 2) * TauCeti.Real.erfc x
        ≤ Real.exp (x ^ 2) * (2 / (Real.sqrt Real.pi *
            (x + Real.sqrt (x ^ 2 + 4 / Real.pi))) * Real.exp (-x ^ 2)) := by
          gcongr
      _ = (2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 4 / Real.pi)))) *
            (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) := by ring
      _ = 2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 4 / Real.pi))) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hpi_gt : (1 : ℝ) ≤ Real.sqrt Real.pi := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  have hden_ge : 2 * x ≤ Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 4 / Real.pi)) := by
    nlinarith
  calc
    Real.exp (x ^ 2) * TauCeti.Real.erfc x
      ≤ 2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 4 / Real.pi))) := hbound1
    _ ≤ 2 / (2 * x) := div_le_div₀ (by positivity) le_rfl (by positivity) hden_ge
    _ = x⁻¹ := by field_simp [show x ≠ 0 by linarith]

/-- Half-line Gaussian integral with linear term:
$\int_0^\infty e^{-p y^2 + q y} \, dy =
\frac{\sqrt{\pi}}{2\sqrt{p}} \Lambda\!\left(-\frac{q}{2\sqrt{p}}\right)$ for $p > 0$. -/
theorem integral_exp_neg_quad_add_lin {p : ℝ} (hp : 0 < p) (q : ℝ) :
    ((∫ y in Ioi (0 : ℝ), Real.exp (-p * y ^ 2 + q * y) : ℝ) : ℂ) =
      (Real.sqrt Real.pi / (2 * Real.sqrt p) : ℂ) *
        erfcModified ((-q / (2 * Real.sqrt p) : ℝ) : ℂ) := by
  have hsqrtp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
  let c : ℝ := -q / (2 * Real.sqrt p)
  have hcomplete : ∀ y : ℝ, -p * y ^ 2 + q * y = c ^ 2 - (Real.sqrt p * y + c) ^ 2 := by
    intro y
    have hc_mul : 2 * Real.sqrt p * c = -q := by
      dsimp only [c]
      field_simp [hsqrtp.ne']
    calc
      -p * y ^ 2 + q * y
        = -(p * y ^ 2) - (-q) * y := by ring
      _ = -(Real.sqrt p ^ 2 * y ^ 2) - (2 * Real.sqrt p * c) * y := by rw [hsq, hc_mul]
      _ = c ^ 2 - (Real.sqrt p * y + c) ^ 2 := by ring
  have hint_eq : (∫ y in Ioi (0 : ℝ), Real.exp (-p * y ^ 2 + q * y)) =
      Real.exp (c ^ 2) * ∫ y in Ioi (0 : ℝ), Real.exp (-(Real.sqrt p * y + c) ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    rw [hcomplete y, sub_eq_add_neg, Real.exp_add]
  have hchange : (∫ y in Ioi (0 : ℝ), Real.exp (-(Real.sqrt p * y + c) ^ 2)) =
      (Real.sqrt p)⁻¹ * ∫ u in Ioi c, Real.exp (-u ^ 2) := by
    have hmul := integral_comp_mul_left_Ioi
      (fun u : ℝ => Real.exp (-(u + c) ^ 2)) 0 hsqrtp
    rw [mul_zero, smul_eq_mul] at hmul
    have hadd : (∫ u in Ioi (0 : ℝ), Real.exp (-(u + c) ^ 2)) =
        ∫ u in Ioi c, Real.exp (-u ^ 2) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      have hshift := integral_add_right_eq_self (μ := volume)
        (fun u : ℝ => (Ioi c).indicator (fun x : ℝ => Real.exp (-x ^ 2)) u) c
      refine Eq.trans ?_ hshift
      congr 1; ext u
      simp only [Set.indicator, Set.mem_Ioi, lt_add_iff_pos_left]
    rw [hmul, hadd]
  have htail : (∫ u in Ioi c, Real.exp (-u ^ 2)) =
      Real.sqrt Real.pi / 2 * TauCeti.Real.erfc c := by
    have hint_all : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) := by
      simpa using integrable_exp_neg_mul_sq zero_lt_one
    have hsplit : (∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2)) =
        (∫ u in (0 : ℝ)..c, Real.exp (-u ^ 2)) + ∫ u in Ioi c, Real.exp (-u ^ 2) := by
      rcases le_total 0 c with hc0 | hc0
      · rw [intervalIntegral.integral_of_le hc0, ← setIntegral_union
          Ioc_disjoint_Ioi_same measurableSet_Ioi hint_all.integrableOn hint_all.integrableOn,
          Ioc_union_Ioi_eq_Ioi hc0]
      · rw [intervalIntegral.integral_of_ge hc0, neg_add_eq_sub, eq_sub_iff_add_eq, add_comm,
          ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
            hint_all.integrableOn hint_all.integrableOn, Ioc_union_Ioi_eq_Ioi hc0]
    have hhalf : (∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2)) = Real.sqrt Real.pi / 2 := by
      simpa using integral_gaussian_Ioi 1
    rw [TauCeti.Real.erfc_def, TauCeti.Real.erf_def]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h1 : Real.sqrt Real.pi / 2 *
        (1 - 2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..c, Real.exp (-t ^ 2)) =
        Real.sqrt Real.pi / 2 - ∫ t in (0 : ℝ)..c, Real.exp (-t ^ 2) := by
      field_simp [hpi_ne]
    linarith [hhalf, hsplit, h1]
  rw [hint_eq, hchange, htail, erfcModified_ofReal]
  push_cast
  dsimp only [c]
  push_cast
  field_simp [hsqrtp.ne']

private noncomputable def triSeg1 (R t : ℝ) : ℂ := ((t * R : ℝ) : ℂ)

private noncomputable def triSeg2 (α R t : ℝ) : ℂ :=
  (R : ℂ) + Complex.I * (((t - 1) * Real.tan α * R : ℝ) : ℂ)

private noncomputable def triSeg3 (α R t : ℝ) : ℂ :=
  (((3 - t) * R * Real.sqrt (1 + Real.tan α ^ 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (α : ℂ))

private noncomputable def triContour (α R t : ℝ) : ℂ :=
  if t ≤ 1 then triSeg1 R t else if t ≤ 2 then triSeg2 α R t else triSeg3 α R t

private lemma triSeg2_eq_triSeg3_at_two {α R : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi / 2) :
    triSeg2 α R 2 = triSeg3 α R 2 := by
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hαπ⟩
  have hcos_ne : Real.cos α ≠ 0 := hcos_pos.ne'
  have hsec : Real.sqrt (1 + Real.tan α ^ 2) = (Real.cos α)⁻¹ := by
    have hid : 1 + Real.tan α ^ 2 = ((Real.cos α)⁻¹) ^ 2 := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hcos_ne]
      linarith [Real.sin_sq_add_cos_sq α]
    rw [hid, Real.sqrt_sq (inv_nonneg.mpr hcos_pos.le)]
  have hcos_c : Complex.cos (α : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr hcos_ne
  dsimp only [triSeg2, triSeg3]
  rw [hsec, show (3 - (2 : ℝ)) = 1 by norm_num, show (2 - (1 : ℝ)) = 1 by norm_num, one_mul,
    one_mul, mul_comm Complex.I (α : ℂ), Complex.exp_mul_I, Real.tan_eq_sin_div_cos]
  push_cast
  field_simp [hcos_c]

private lemma triContour_mem_sectorPlus {α R t : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi / 2)
    (hR : 0 < R) (ht₀ : 0 ≤ t) (ht₃ : t ≤ 3) :
    triContour α R t ∈ sectorPlus α := by
  have htan_pos : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα₀ hαπ
  dsimp only [triContour]
  split_ifs with h1 h2
  · dsimp only [triSeg1]
    exact ofReal_nonneg_mem_sectorPlus hα₀.le (mul_nonneg ht₀ hR.le)
  · rw [mem_sectorPlus_iff_re_im hα₀.le hαπ]
    dsimp only [triSeg2]
    have ht1 : 0 ≤ t - 1 := by linarith
    have ht2 : t - 1 ≤ 1 := by linarith
    refine ⟨by simp [hR.le], ?_, ?_⟩
    · simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul, zero_add]
      positivity
    · simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, zero_mul, one_mul, sub_zero,
        add_zero, add_im, mul_im, zero_add]
      nlinarith [mul_pos htan_pos hR]
  · dsimp only [triSeg3]
    exact mul_cexp_mem_sectorPlus (by positivity) hα₀.le le_rfl (by linarith [Real.pi_pos])

private lemma convex_sectorPlus {α : ℝ} (hα₀ : 0 ≤ α) (hαπ : α < Real.pi / 2) :
    Convex ℝ (sectorPlus α) := by
  intro x hx y hy a b ha hb hab
  rw [mem_sectorPlus_iff_re_im hα₀ hαπ] at hx hy ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.ofReal_re, Complex.ofReal_im, mul_re, mul_im, zero_mul, sub_zero, add_zero]
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  nlinarith [Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα₀ hαπ.le]

private lemma isPiecewiseC1On_of_contDiffOn {γ : ℝ → ℂ} {a b : ℝ}
    (h : ContDiffOn ℝ 1 γ (uIcc a b)) : TauCeti.IsPiecewiseC1On γ a b :=
  TauCeti.isPiecewiseC1On_iff.mpr
    ⟨h.continuousOn, ∅, by simp, fun _ _ hsub _ => h.mono hsub⟩

private lemma isPiecewiseC1On_triContour {α : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi / 2) (R : ℝ) :
    TauCeti.IsPiecewiseC1On (triContour α R) 0 3 := by
  have h1 : TauCeti.IsPiecewiseC1On (triSeg1 R) 0 1 := by
    refine isPiecewiseC1On_of_contDiffOn ?_
    have heq : triSeg1 R = fun t : ℝ => Complex.ofRealCLM (t * R) := rfl
    rw [heq]; fun_prop
  have h2 : TauCeti.IsPiecewiseC1On (triSeg2 α R) 1 2 := by
    refine isPiecewiseC1On_of_contDiffOn ?_
    have heq : triSeg2 α R = fun t : ℝ =>
        (R : ℂ) + Complex.I * Complex.ofRealCLM ((t - 1) * Real.tan α * R) := rfl
    rw [heq]; fun_prop
  have h3 : TauCeti.IsPiecewiseC1On (triSeg3 α R) 2 3 := by
    refine isPiecewiseC1On_of_contDiffOn ?_
    have heq : triSeg3 α R = fun t : ℝ =>
        Complex.ofRealCLM ((3 - t) * R * Real.sqrt (1 + Real.tan α ^ 2)) *
          Complex.exp (Complex.I * (α : ℂ)) := rfl
    rw [heq]; fun_prop
  have h23 : TauCeti.IsPiecewiseC1On
      (fun t => if t ≤ 2 then triSeg2 α R t else triSeg3 α R t) 1 3 :=
    h2.if_le h3 (by norm_num) (by norm_num) (triSeg2_eq_triSeg3_at_two hα₀ hαπ)
  have h123 := h1.if_le h23 (by norm_num) (by norm_num) (by
    simp [triSeg1, triSeg2])
  exact h123.congr fun t _ => by
    dsimp only [triContour]

private lemma integral_ray_eq_of_holomorphic_sectorPlus {Ω : Set ℂ} {g : ℂ → ℂ} {α R : ℝ}
    (hΩ : IsOpen Ω) (hα₀ : 0 < α) (hαπ : α < Real.pi / 2) (hS : sectorPlus α ⊆ Ω)
    (hg : DifferentiableOn ℂ g Ω) (hR : 0 < R) :
    ∫ y in (0 : ℝ)..R, g y =
      (-Complex.I * ∫ y in (0 : ℝ)..(Real.tan α * R), g ((R : ℂ) + Complex.I * y)) +
        (Complex.exp (Complex.I * α) *
          ∫ y in (0 : ℝ)..(R * Real.sqrt (1 + Real.tan α ^ 2)),
            g ((y : ℂ) * Complex.exp (Complex.I * α))) := by
  let p₀ : ℂ := 0
  let p₁ : ℂ := (R : ℂ)
  let p₂ : ℂ := (R : ℂ) + Complex.I * ((Real.tan α * R : ℝ) : ℂ)
  let T : Set ℂ := convexHull ℝ ({p₀, p₁, p₂} : Set ℂ)
  have hT_sub : T ⊆ sectorPlus α := by
    refine convexHull_min ?_ (convex_sectorPlus hα₀.le hαπ)
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact zero_mem_sectorPlus hα₀.le
    · exact ofReal_nonneg_mem_sectorPlus hα₀.le hR.le
    · rw [← show triSeg2 α R 2 = p₂ by
        dsimp only [triSeg2, p₂]; norm_num]
      rw [triSeg2_eq_triSeg3_at_two hα₀ hαπ]
      dsimp only [triSeg3]
      exact mul_cexp_mem_sectorPlus (by positivity) hα₀.le le_rfl (by linarith [Real.pi_pos])
  have hT_comp : IsCompact T :=
    (Set.toFinite ({p₀, p₁, p₂} : Set ℂ)).isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hT_comp.exists_thickening_subset_open hΩ (hT_sub.trans hS)
  let U : Set ℂ := Metric.thickening δ T
  have hU_open : IsOpen U := Metric.isOpen_thickening
  have hT_conv : Convex ℝ T := convex_convexHull ℝ ({p₀, p₁, p₂} : Set ℂ)
  have hU_conv : Convex ℝ U := Convex.thickening hT_conv δ
  have hγ_pw : TauCeti.IsPiecewiseC1On (triContour α R) 0 3 :=
    isPiecewiseC1On_triContour hα₀ hαπ R
  have hγ_mem_T : ∀ t ∈ uIcc (0 : ℝ) 3, triContour α R t ∈ T := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    dsimp only [triContour]
    split_ifs with h1 h2
    · have hcomb : triSeg1 R t = (1 - t) • p₀ + t • p₁ := by
        dsimp only [triSeg1, p₀, p₁]; rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
      rw [hcomb]
      exact hT_conv (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (by linarith [ht.1]) ht.1 (by ring)
    · have hcomb : triSeg2 α R t = (2 - t) • p₁ + (t - 1) • p₂ := by
        dsimp only [triSeg2, p₁, p₂]; rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
      rw [hcomb]
      exact hT_conv (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (by linarith) (by linarith) (by ring)
    · have hp₂_eq : triSeg3 α R 2 = p₂ :=
        (triSeg2_eq_triSeg3_at_two hα₀ hαπ).symm.trans (by dsimp only [triSeg2, p₂]; norm_num)
      have hcomb : triSeg3 α R t = (t - 2) • p₀ + (3 - t) • triSeg3 α R 2 := by
        dsimp only [triSeg3, p₀]; rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
      rw [hcomb, hp₂_eq]
      exact hT_conv (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (by linarith) (by linarith [ht.2]) (by ring)
  have hγ_mem_U : ∀ t ∈ uIcc (0 : ℝ) 3, triContour α R t ∈ U :=
    fun t ht => Metric.mem_thickening_iff.mpr ⟨_, hγ_mem_T t ht, by simpa using hδ_pos⟩
  have hclosed : triContour α R 0 = triContour α R 3 := by
    simp [triContour, triSeg1, triSeg3, show ¬((3 : ℝ) ≤ 1) by norm_num,
      show ¬((3 : ℝ) ≤ 2) by norm_num]
  have hcauchy : ∫ t in (0 : ℝ)..3, deriv (triContour α R) t • g (triContour α R t) = 0 :=
    TauCeti.Contour.cauchyTheorem_starConvex
      (hU_conv.starConvex (hγ_mem_U 0 left_mem_uIcc)) hU_open (hg.mono hδ_sub)
      hγ_pw hγ_mem_U hclosed
  have hg_cont_T : ContinuousOn g T :=
    (hg.mono (hT_sub.trans hS)).continuousOn
  have hseg1 : (∫ t in (0 : ℝ)..1, deriv (triContour α R) t • g (triContour α R t)) =
      ∫ y in (0 : ℝ)..R, g y := by
    have hcongr : EqOn (fun t => deriv (triContour α R) t • g (triContour α R t))
        (fun t => (R : ℂ) * g ((t * R : ℝ) : ℂ)) (Ioo (0 : ℝ) 1) := by
      intro t ht
      have hev : triContour α R =ᶠ[𝓝 t] triSeg1 R := by
        filter_upwards [eventually_lt_nhds ht.2] with s hs
        simp [triContour, hs.le]
      have hd : deriv (triContour α R) t = (R : ℂ) := by
        rw [hev.deriv_eq]
        have hhd : HasDerivAt (triSeg1 R) (R : ℂ) t := by
          unfold triSeg1
          simpa using ((hasDerivAt_id t).mul_const R).ofReal_comp
        exact hhd.deriv
      dsimp only
      rw [hd, smul_eq_mul]
      congr 1
      simp [triContour, ht.2.le, triSeg1]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_mul_right
      (fun y : ℝ => g (y : ℂ)) hR.ne' (a := (0 : ℝ)) (b := 1)
    rw [zero_mul, one_mul, Complex.real_smul] at hcomp
    calc
      (R : ℂ) * ∫ x in (0 : ℝ)..1, g ((x * R : ℝ) : ℂ)
        = (R : ℂ) * (((R⁻¹ : ℝ) : ℂ) * ∫ y in (0 : ℝ)..R, g (y : ℂ)) := by rw [hcomp]
      _ = ((R : ℂ) * ((R⁻¹ : ℝ) : ℂ)) * ∫ y in (0 : ℝ)..R, g (y : ℂ) := by ring
      _ = ∫ y in (0 : ℝ)..R, g (y : ℂ) := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ hR.ne', Complex.ofReal_one, one_mul]
  have hseg2 : (∫ t in (1 : ℝ)..2, deriv (triContour α R) t • g (triContour α R t)) =
      Complex.I * ∫ y in (0 : ℝ)..(Real.tan α * R), g ((R : ℂ) + Complex.I * y) := by
    let k : ℝ := Real.tan α
    have hk_pos : 0 < k := Real.tan_pos_of_pos_of_lt_pi_div_two hα₀ hαπ
    have hcongr : EqOn (fun t => deriv (triContour α R) t • g (triContour α R t))
        (fun t => Complex.I * ((k * R : ℝ) : ℂ) *
          g ((R : ℂ) + Complex.I * (((t - 1) * (k * R) : ℝ) : ℂ))) (Ioo (1 : ℝ) 2) := by
      intro t ht
      have hev : triContour α R =ᶠ[𝓝 t] triSeg2 α R := by
        filter_upwards [eventually_gt_nhds ht.1, eventually_lt_nhds ht.2] with s hs1 hs2
        simp [triContour, not_le.mpr hs1, hs2.le]
      have hd : deriv (triContour α R) t = Complex.I * ((k * R : ℝ) : ℂ) := by
        rw [hev.deriv_eq]
        have hhd : HasDerivAt (triSeg2 α R) (Complex.I * ((k * R : ℝ) : ℂ)) t := by
          unfold triSeg2
          have hlin : HasDerivAt (fun s : ℝ => (s - 1) * k * R) (k * R) t := by
            simpa using (((hasDerivAt_id t).sub_const 1).mul_const k).mul_const R
          simpa [k] using (hlin.ofReal_comp.const_mul Complex.I).const_add (R : ℂ)
        exact hhd.deriv
      dsimp only
      rw [hd, smul_eq_mul]
      congr 2
      simp [triContour, not_le.mpr ht.1, ht.2.le, triSeg2, k, mul_assoc]
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_mul_right
      (fun y : ℝ => g ((R : ℂ) + Complex.I * ((y - (k * R) : ℝ) : ℂ)))
      (mul_pos hk_pos hR).ne' (a := (1 : ℝ)) (b := 2)
    have hshift := intervalIntegral.integral_comp_sub_right
      (fun y : ℝ => g ((R : ℂ) + Complex.I * (y : ℂ))) (k * R)
      (a := 1 * (k * R)) (b := 2 * (k * R))
    have h1 : (1 * (k * R) - k * R) = 0 := by ring
    have h2 : (2 * (k * R) - k * R) = k * R := by ring
    rw [h1, h2] at hshift
    have hcomp2 : (∫ x in (1 : ℝ)..2, g ((R : ℂ) + Complex.I * (((x - 1) * (k * R) : ℝ) : ℂ))) =
        (((k * R)⁻¹ : ℝ) : ℂ) * ∫ y in (0 : ℝ)..(k * R), g ((R : ℂ) + Complex.I * (y : ℂ)) := by
      have hcongr2 : ∀ x : ℝ, g ((R : ℂ) + Complex.I * (((x - 1) * (k * R) : ℝ) : ℂ)) =
          g ((R : ℂ) + Complex.I * (((x * (k * R) - k * R : ℝ) : ℂ))) := by
        intro x; congr 3; ring
      simp_rw [hcongr2]
      rw [hcomp, hshift, Complex.real_smul]
    rw [hcomp2]
    calc
      Complex.I * ((k * R : ℝ) : ℂ) *
          ((((k * R)⁻¹ : ℝ) : ℂ) * ∫ y in (0 : ℝ)..(k * R), g ((R : ℂ) + Complex.I * (y : ℂ)))
        = Complex.I * (((k * R : ℝ) : ℂ) * (((k * R)⁻¹ : ℝ) : ℂ)) *
            ∫ y in (0 : ℝ)..(k * R), g ((R : ℂ) + Complex.I * (y : ℂ)) := by
          ring
      _ = Complex.I * ∫ y in (0 : ℝ)..(k * R), g ((R : ℂ) + Complex.I * (y : ℂ)) := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ (mul_pos hk_pos hR).ne',
            Complex.ofReal_one, mul_one]
  have hseg3 : (∫ t in (2 : ℝ)..3, deriv (triContour α R) t • g (triContour α R t)) =
      -Complex.exp (Complex.I * α) *
        ∫ y in (0 : ℝ)..(R * Real.sqrt (1 + Real.tan α ^ 2)),
          g ((y : ℂ) * Complex.exp (Complex.I * α)) := by
    let L : ℝ := R * Real.sqrt (1 + Real.tan α ^ 2)
    have hL_pos : 0 < L := by positivity
    have hcongr : EqOn (fun t => deriv (triContour α R) t • g (triContour α R t))
        (fun t => -((L : ℂ) * Complex.exp (Complex.I * α)) *
          g ((((3 - t) * L : ℝ) : ℂ) * Complex.exp (Complex.I * α))) (Ioo (2 : ℝ) 3) := by
      intro t ht
      have hev : triContour α R =ᶠ[𝓝 t] triSeg3 α R := by
        filter_upwards [eventually_gt_nhds ht.1] with s hs
        simp [triContour, show ¬(s ≤ 1) by linarith, not_le.mpr hs]
      have hd : deriv (triContour α R) t = -((L : ℂ) * Complex.exp (Complex.I * α)) := by
        rw [hev.deriv_eq]
        have hhd : HasDerivAt (triSeg3 α R) (-((L : ℂ) * Complex.exp (Complex.I * α))) t := by
          unfold triSeg3
          have hlin : HasDerivAt (fun s : ℝ => (3 - s) * L) (-L) t := by
            simpa using (((hasDerivAt_id t).const_sub 3).mul_const L)
          simpa [L, mul_assoc] using
            (hlin.ofReal_comp.mul_const (Complex.exp (Complex.I * α)))
        exact hhd.deriv
      dsimp only
      rw [hd, smul_eq_mul]
      congr 2
      have ht1 : ¬(t ≤ 1) := by linarith [ht.1]
      simp [triContour, ht1, not_le.mpr ht.1, triSeg3, L, mul_assoc]
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_mul_right
      (fun y : ℝ => g ((((3 * L - y : ℝ) : ℂ)) * Complex.exp (Complex.I * α)))
      hL_pos.ne' (a := (2 : ℝ)) (b := 3)
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun y : ℝ => g ((y : ℂ) * Complex.exp (Complex.I * α))) (3 * L)
      (a := 2 * L) (b := 3 * L)
    have h1 : 3 * L - 3 * L = 0 := by ring
    have h2 : 3 * L - 2 * L = L := by ring
    rw [h1, h2] at hsub
    have hcomp2 : (∫ x in (2 : ℝ)..3, g ((((3 - x) * L : ℝ) : ℂ) * Complex.exp (Complex.I * α))) =
        ((L⁻¹ : ℝ) : ℂ) * ∫ y in (0 : ℝ)..L, g ((y : ℂ) * Complex.exp (Complex.I * α)) := by
      have hcongr2 : ∀ x : ℝ, g ((((3 - x) * L : ℝ) : ℂ) * Complex.exp (Complex.I * α)) =
          g ((((3 * L - x * L : ℝ) : ℂ)) * Complex.exp (Complex.I * α)) := by
        intro x; congr 3; ring
      simp_rw [hcongr2]
      rw [hcomp, hsub, Complex.real_smul]
    rw [hcomp2]
    calc
      -((L : ℂ) * Complex.exp (Complex.I * α)) *
          (((L⁻¹ : ℝ) : ℂ) * ∫ y in (0 : ℝ)..L, g ((y : ℂ) * Complex.exp (Complex.I * α)))
        = -Complex.exp (Complex.I * α) * (((L : ℂ) * ((L⁻¹ : ℝ) : ℂ)) *
            ∫ y in (0 : ℝ)..L, g ((y : ℂ) * Complex.exp (Complex.I * α))) := by
          ring
      _ = -Complex.exp (Complex.I * α) *
            ∫ y in (0 : ℝ)..L, g ((y : ℂ) * Complex.exp (Complex.I * α)) := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ hL_pos.ne',
            Complex.ofReal_one, one_mul]
  have hint_pw : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 3 →
      IntervalIntegrable (fun t => deriv (triContour α R) t • g (triContour α R t)) volume a b := by
    intro a b ha hab hb
    have hsub : uIcc a b ⊆ uIcc 0 3 := by
      rw [uIcc_of_le hab, uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc ha hb
    have hpw_ab : TauCeti.IsPiecewiseC1On (triContour α R) a b := hγ_pw.mono hsub
    have hcont_g : ContinuousOn (fun t => g (triContour α R t)) (uIcc a b) :=
      hg_cont_T.comp hpw_ab.continuousOn fun t ht => hγ_mem_T t (hsub ht)
    exact (hpw_ab.intervalIntegrable_deriv.smul_continuousOn hcont_g)
  have hsplit : (∫ t in (0 : ℝ)..3, deriv (triContour α R) t • g (triContour α R t)) =
      (∫ t in (0 : ℝ)..1, deriv (triContour α R) t • g (triContour α R t)) +
      (∫ t in (1 : ℝ)..2, deriv (triContour α R) t • g (triContour α R t)) +
      (∫ t in (2 : ℝ)..3, deriv (triContour α R) t • g (triContour α R t)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_pw 0 2 le_rfl (by norm_num) (by norm_num))
        (hint_pw 2 3 (by norm_num) (by norm_num) le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_pw 0 1 le_rfl zero_le_one (by norm_num))
        (hint_pw 1 2 zero_le_one (by norm_num) (by norm_num))]
  rw [hsplit, hseg1, hseg2, hseg3] at hcauchy
  have h12 := eq_neg_of_add_eq_zero_left hcauchy
  have h1 := eq_sub_of_add_eq h12
  rw [h1, neg_mul_eq_neg_mul, neg_neg, sub_eq_add_neg, add_comm, neg_mul]

private lemma integrableOn_exp_neg_quad_add_lin_Ioi {p : ℝ} (hp : 0 < p) (q : ℝ) :
    IntegrableOn (fun y : ℝ => Real.exp (-p * y ^ 2 + q * y)) (Ioi (0 : ℝ)) := by
  have hint := integrable_exp_neg_mul_sq hp
  have hshift := hint.comp_sub_right (q / (2 * p))
  have hconst := hshift.const_mul (Real.exp (q ^ 2 / (4 * p)))
  refine hconst.integrableOn.congr_fun (fun y _ => ?_) measurableSet_Ioi
  dsimp only [Function.comp_def]
  rw [← Real.exp_add]
  congr 1
  field_simp [hp.ne']
  ring

private lemma re_I_mul_ray_sq (α y : ℝ) :
    (Complex.I * ((y : ℂ) * Complex.exp (Complex.I * (α : ℂ))) ^ 2).re =
      -Real.sin (2 * α) * y ^ 2 := by
  rw [mul_pow, ← Complex.exp_nat_mul]
  have hexp : ((2 : ℕ) : ℂ) * (Complex.I * (α : ℂ)) = ((2 * α : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [mul_re, I_re, I_im, ofReal_re, ofReal_im, add_re, add_im, mul_im,
    zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add, sq]
  nlinarith [Real.sin_two_mul α]

private lemma re_neg_eps_mul_ray_sub_sq (ε α y₀ y : ℝ) :
    (-((ε : ℂ)) * (((y : ℂ) * Complex.exp (Complex.I * (α : ℂ))) - (y₀ : ℂ)) ^ 2).re =
      -ε * (Real.cos (2 * α) * y ^ 2 - 2 * y₀ * Real.cos α * y + y₀ ^ 2) := by
  have htrig : Real.cos α * Real.cos α - Real.sin α * Real.sin α = Real.cos (2 * α) := by
    have h1 := Real.cos_two_mul α
    have h2 := Real.sin_sq_add_cos_sq α
    simp only [sq] at h1 h2
    linarith
  rw [mul_comm Complex.I (α : ℂ), Complex.exp_mul_I]
  simp only [neg_mul, neg_re, mul_re, sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im,
    mul_im, I_re, I_im, zero_mul, mul_one, mul_zero, sub_zero, add_zero, zero_add, sq,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [← htrig]
  ring

private lemma re_I_mul_vert_sq (R y : ℝ) :
    (Complex.I * ((R : ℂ) + Complex.I * (y : ℂ)) ^ 2).re = -2 * R * y := by
  simp only [sq, mul_re, add_re, add_im, I_re, I_im, ofReal_re, ofReal_im, mul_im,
    zero_mul, one_mul, sub_zero, add_zero, zero_add]
  ring

private lemma re_neg_eps_mul_vert_sub_sq (ε R y₀ y : ℝ) :
    (-((ε : ℂ)) * (((R : ℂ) + Complex.I * (y : ℂ)) - (y₀ : ℂ)) ^ 2).re =
      -ε * ((R - y₀) ^ 2 - y ^ 2) := by
  simp only [sq, neg_mul, neg_re, mul_re, sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im,
    mul_im, I_re, I_im, zero_mul, one_mul, sub_zero, add_zero, zero_add]

/-- **Proposition 2.1 (i)** (`prop_Fresnel_integral`, `Eq_Fresnel_integral`):
For $f$ holomorphic on an open set $\Omega \supseteq S_\alpha^+$ ($\alpha \in (0, \pi/2)$)
satisfying $|f(z)| \le A e^{B|z|}$ on $S_\alpha^+$, the Gaussian-regularized half-line
Fresnel integral converges as $\varepsilon \to 0^+$ to the rotated contour integral along
$y e^{i\alpha}$, with both integrands absolutely integrable. -/
theorem fresnelHalfLine_tendsto_of_expNormBound {Ω : Set ℂ} {f : ℂ → ℂ} {α A B : ℝ}
    (hΩ : IsOpen Ω) (hα₀ : 0 < α) (hαπ : α < Real.pi / 2) (hS : sectorPlus α ⊆ Ω)
    (hf : DifferentiableOn ℂ f Ω) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z ∈ sectorPlus α, ‖f z‖ ≤ A * Real.exp (B * ‖z‖)) (y₀ : ℝ) :
    (∀ ε : ℝ, 0 < ε → IntegrableOn (fun y : ℝ =>
      Complex.exp (-ε * (y - y₀) ^ 2) * Complex.exp (Complex.I * (y : ℂ) ^ 2) * f y)
      (Ioi 0)) ∧
    IntegrableOn (fun y : ℝ =>
      Complex.exp (Complex.I * ((y : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
        f ((y : ℂ) * Complex.exp (Complex.I * α))) (Ioi 0) ∧
    Tendsto (fun ε : ℝ => ∫ y in Ioi (0 : ℝ),
        Complex.exp (-ε * (y - y₀) ^ 2) * Complex.exp (Complex.I * (y : ℂ) ^ 2) * f y)
      (𝓝[>] 0)
      (𝓝 (Complex.exp (Complex.I * α) * ∫ y in Ioi (0 : ℝ),
        Complex.exp (Complex.I * ((y : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
          f ((y : ℂ) * Complex.exp (Complex.I * α)))) := by
  have hsin2_pos : 0 < Real.sin (2 * α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hαπ⟩
  have htan_pos : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα₀ hαπ
  let k : ℝ := Real.tan α
  have hof : Continuous (Complex.ofReal : ℝ → ℂ) := Complex.continuous_ofReal
  have hray_cont : Continuous (fun y : ℝ => (y : ℂ) * Complex.exp (Complex.I * α)) :=
    hof.mul continuous_const
  have hint_real : ∀ ε : ℝ, 0 < ε → IntegrableOn (fun y : ℝ =>
      Complex.exp (-ε * (y - y₀) ^ 2) * Complex.exp (Complex.I * (y : ℂ) ^ 2) * f y)
      (Ioi 0) := by
    intro ε hε
    have hcont : ContinuousOn (fun y : ℝ =>
        Complex.exp (-ε * (y - y₀) ^ 2) * Complex.exp (Complex.I * (y : ℂ) ^ 2) * f y)
        (Ioi 0) := by
      have hf_real : ContinuousOn (fun y : ℝ => f y) (Ioi 0) :=
        hf.continuousOn.comp hof.continuousOn fun y hy =>
          hS (ofReal_nonneg_mem_sectorPlus hα₀.le hy.le)
      have hc1 : Continuous (fun y : ℝ => Complex.exp (-((ε : ℂ)) * ((y : ℂ) - (y₀ : ℂ)) ^ 2)) :=
        Complex.continuous_exp.comp (continuous_const.mul ((hof.sub continuous_const).pow 2))
      have hc2 : Continuous (fun y : ℝ => Complex.exp (Complex.I * (y : ℂ) ^ 2)) :=
        Complex.continuous_exp.comp (continuous_const.mul (hof.pow 2))
      exact (hc1.continuousOn.mul hc2.continuousOn).mul hf_real
    refine (integrableOn_exp_neg_quad_add_lin_Ioi hε (2 * ε * y₀ + B)).const_mul
      (A * Real.exp (-ε * y₀ ^ 2)) |>.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 ≤ y := hy.le
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (-((ε : ℂ)) * ((y : ℂ) - (y₀ : ℂ)) ^ 2).re = -ε * (y - y₀) ^ 2 := by
      simp only [sq, neg_mul, neg_re, mul_re, sub_re, sub_im, ofReal_re, ofReal_im,
        sub_self, zero_mul, sub_zero]
    have hre2 : (Complex.I * (y : ℂ) ^ 2).re = 0 := by
      simp only [sq, mul_re, I_re, I_im, ofReal_re, ofReal_im, mul_im,
        zero_mul, one_mul, sub_zero, add_zero]
      ring
    rw [hre1, hre2, Real.exp_zero, mul_one]
    have hfb := hbound y (ofReal_nonneg_mem_sectorPlus hα₀.le hy0)
    rw [Complex.norm_real, Real.norm_of_nonneg hy0] at hfb
    calc
      Real.exp (-ε * (y - y₀) ^ 2) * ‖f y‖
        ≤ Real.exp (-ε * (y - y₀) ^ 2) * (A * Real.exp (B * y)) := by gcongr
      _ = A * (Real.exp (-ε * (y - y₀) ^ 2) * Real.exp (B * y)) := by ring
      _ = A * Real.exp (-ε * y₀ ^ 2) * Real.exp (-ε * y ^ 2 + (2 * ε * y₀ + B) * y) := by
          rw [← Real.exp_add, mul_assoc A, ← Real.exp_add]
          congr 2; ring
  have hint_ray0 : IntegrableOn (fun y : ℝ =>
      Complex.exp (Complex.I * ((y : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
        f ((y : ℂ) * Complex.exp (Complex.I * α))) (Ioi 0) := by
    have hcont : ContinuousOn (fun y : ℝ =>
        Complex.exp (Complex.I * ((y : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
          f ((y : ℂ) * Complex.exp (Complex.I * α))) (Ioi 0) := by
      have hf_ray : ContinuousOn (fun y : ℝ => f ((y : ℂ) * Complex.exp (Complex.I * α)))
          (Ioi 0) :=
        hf.continuousOn.comp hray_cont.continuousOn fun y hy =>
          hS (mul_cexp_mem_sectorPlus hy.le hα₀.le le_rfl (by linarith [Real.pi_pos]))
      have hc1 : Continuous (fun y : ℝ =>
          Complex.exp (Complex.I * ((y : ℂ) * Complex.exp (Complex.I * α)) ^ 2)) :=
        Complex.continuous_exp.comp (continuous_const.mul (hray_cont.pow 2))
      exact hc1.continuousOn.mul hf_ray
    refine (integrableOn_exp_neg_quad_add_lin_Ioi hsin2_pos B).const_mul A
      |>.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [norm_mul, Complex.norm_exp, re_I_mul_ray_sq]
    have hmem := mul_cexp_mem_sectorPlus hy.le hα₀.le le_rfl (by linarith [Real.pi_pos])
    have hfb := hbound _ hmem
    have hnormz : ‖(y : ℂ) * Complex.exp (Complex.I * α)‖ = y := by
      rw [norm_mul, mul_comm Complex.I (α : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hy.le]
    rw [hnormz] at hfb
    calc
      Real.exp (-Real.sin (2 * α) * y ^ 2) * ‖f ((y : ℂ) * Complex.exp (Complex.I * α))‖
        ≤ Real.exp (-Real.sin (2 * α) * y ^ 2) * (A * Real.exp (B * y)) := by gcongr
      _ = A * (Real.exp (-Real.sin (2 * α) * y ^ 2) * Real.exp (B * y)) := by ring
      _ = A * Real.exp (-Real.sin (2 * α) * y ^ 2 + B * y) := by rw [← Real.exp_add]
  refine ⟨hint_real, hint_ray0, ?_⟩
  have hcos2_id : Real.cos (2 * α) = 1 - Real.sin (2 * α) * k := by
    dsimp only [k]
    rw [Real.cos_two_mul, Real.sin_two_mul, Real.tan_eq_sin_div_cos]
    field_simp [hcos_pos.ne']
    linarith [Real.sin_sq_add_cos_sq α]
  have heq_ray : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ y in Ioi (0 : ℝ),
        Complex.exp (-ε * (y - y₀) ^ 2) * Complex.exp (Complex.I * (y : ℂ) ^ 2) * f y) =
      Complex.exp (Complex.I * α) * ∫ y in Ioi (0 : ℝ),
        Complex.exp (-ε * ((y : ℂ) * Complex.exp (Complex.I * α) - y₀) ^ 2) *
          Complex.exp (Complex.I * ((y : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
          f ((y : ℂ) * Complex.exp (Complex.I * α)) := by
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr (mul_pos zero_lt_two htan_pos))] with ε hε
    obtain ⟨hε_pos, hε_lt⟩ := hε
    let g : ℂ → ℂ := fun z =>
      Complex.exp (-ε * (z - y₀) ^ 2) * Complex.exp (Complex.I * z ^ 2) * f z
    have hg_holo : DifferentiableOn ℂ g Ω := by
      dsimp only [g]; fun_prop (disch := assumption)
    have hint_ray_ε : IntegrableOn (fun y : ℝ => g ((y : ℂ) * Complex.exp (Complex.I * α)))
        (Ioi 0) := by
      have hcont : ContinuousOn (fun y : ℝ => g ((y : ℂ) * Complex.exp (Complex.I * α)))
          (Ioi 0) :=
        hg_holo.continuousOn.comp hray_cont.continuousOn fun y hy =>
          hS (mul_cexp_mem_sectorPlus hy.le hα₀.le le_rfl (by linarith [Real.pi_pos]))
      refine (integrableOn_exp_neg_quad_add_lin_Ioi (by positivity : 0 < Real.sin (2 * α) / 2)
          (B + 2 * |y₀| / k)).const_mul (A * Real.exp (-ε * y₀ ^ 2))
        |>.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      dsimp only [g]
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
        re_neg_eps_mul_ray_sub_sq, re_I_mul_ray_sq]
      have hmem := mul_cexp_mem_sectorPlus hy.le hα₀.le le_rfl (by linarith [Real.pi_pos])
      have hfb := hbound _ hmem
      have hnormz : ‖(y : ℂ) * Complex.exp (Complex.I * α)‖ = y := by
        rw [norm_mul, mul_comm Complex.I (α : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hy.le]
      rw [hnormz] at hfb
      have hεk : ε * k ≤ 1 / 2 := by
        have h1 : ε * (2 * k) ≤ (2 * k)⁻¹ * (2 * k) :=
          mul_le_mul_of_nonneg_right hε_lt.le (by positivity)
        rw [inv_mul_cancel₀ (by positivity)] at h1
        linarith
      have hquad : Real.sin (2 * α) / 2 ≤ Real.sin (2 * α) + ε * Real.cos (2 * α) := by
        rw [hcos2_id]
        nlinarith [hsin2_pos, hε_pos]
      have hlin_y₀ : 2 * ε * y₀ * Real.cos α ≤ 2 * |y₀| / k := by
        have h1 : y₀ * Real.cos α ≤ |y₀| :=
          (le_abs_self _).trans (by
            rw [abs_mul, abs_of_pos hcos_pos]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.cos_le_one α))
        rw [le_div_iff₀ htan_pos]
        have h2 : 2 * ε * (y₀ * Real.cos α) * k ≤ 2 * ε * |y₀| * k := by
          have : 0 ≤ 2 * ε * k := by positivity
          nlinarith
        have h3 : 2 * ε * |y₀| * k ≤ 2 * |y₀| := by
          have : 2 * ε * |y₀| * k = 2 * (ε * k) * |y₀| := by ring
          nlinarith [abs_nonneg y₀]
        linarith
      calc
        Real.exp (-ε * (Real.cos (2 * α) * y ^ 2 - 2 * y₀ * Real.cos α * y + y₀ ^ 2)) *
            Real.exp (-Real.sin (2 * α) * y ^ 2) * ‖f ((y : ℂ) * Complex.exp (Complex.I * α))‖
          ≤ Real.exp (-ε * (Real.cos (2 * α) * y ^ 2 - 2 * y₀ * Real.cos α * y + y₀ ^ 2)) *
              Real.exp (-Real.sin (2 * α) * y ^ 2) * (A * Real.exp (B * y)) := by gcongr
        _ = A * (Real.exp (-ε * (Real.cos (2 * α) * y ^ 2 - 2 * y₀ * Real.cos α * y + y₀ ^ 2)) *
              Real.exp (-Real.sin (2 * α) * y ^ 2) * Real.exp (B * y)) := by ring
        _ = A * Real.exp (-ε * y₀ ^ 2) *
              Real.exp (-(Real.sin (2 * α) + ε * Real.cos (2 * α)) * y ^ 2 +
                (B + 2 * ε * y₀ * Real.cos α) * y) := by
            rw [← Real.exp_add, ← Real.exp_add, mul_assoc A, ← Real.exp_add]
            congr 2; ring
        _ ≤ A * Real.exp (-ε * y₀ ^ 2) *
              Real.exp (-(Real.sin (2 * α) / 2) * y ^ 2 + (B + 2 * |y₀| / k) * y) := by
            gcongr
            nlinarith [sq_nonneg y, hy.le]
    have hvert_zero : Tendsto (fun R : ℝ =>
        ∫ y in (0 : ℝ)..(k * R), g ((R : ℂ) + Complex.I * y)) atTop (𝓝 0) := by
      refine squeeze_zero_norm'
        (a := fun R : ℝ => A * Real.exp (-ε * (R - y₀) ^ 2 + B * (1 + k) * R) * (k * R)) ?_ ?_
      · filter_upwards [eventually_gt_atTop (max 1 |y₀|)] with R hR
        have hR1 : 1 < R := (le_max_left _ _).trans_lt hR
        have hRy₀ : |y₀| < R := (le_max_right _ _).trans_lt hR
        have hkr_nn : 0 ≤ k * R := by positivity
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := A * Real.exp (-ε * (R - y₀) ^ 2 + B * (1 + k) * R)) fun y hy => ?_).trans ?_
        · rw [uIoc_of_le hkr_nn] at hy
          dsimp only [g]
          rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
            re_neg_eps_mul_vert_sub_sq, re_I_mul_vert_sq]
          have hmem : (R : ℂ) + Complex.I * (y : ℂ) ∈ sectorPlus α := by
            rw [mem_sectorPlus_iff_re_im hα₀.le hαπ]
            simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, zero_mul, one_mul,
              sub_zero, add_zero, add_im, mul_im, zero_add]
            exact ⟨by linarith, hy.1.le, by simpa [k] using hy.2⟩
          have hfb := hbound _ hmem
          have hnormz : ‖(R : ℂ) + Complex.I * (y : ℂ)‖ ≤ (1 + k) * R := by
            calc
              ‖(R : ℂ) + Complex.I * (y : ℂ)‖
                ≤ ‖(R : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ := norm_add_le _ _
              _ = R + y := by
                  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hy.1.le]
              _ ≤ R + k * R := by linarith [hy.2]
              _ = (1 + k) * R := by ring
          have hquad_y : ε * y ^ 2 - 2 * R * y ≤ 0 := by
            have hεk1 : ε * k ≤ 1 := by
              have h1 : ε * (2 * k) ≤ (2 * k)⁻¹ * (2 * k) :=
                mul_le_mul_of_nonneg_right hε_lt.le (by positivity)
              rw [inv_mul_cancel₀ (by positivity)] at h1
              linarith
            have h1 : ε * y ≤ R := by
              calc
                ε * y ≤ ε * (k * R) := mul_le_mul_of_nonneg_left hy.2 hε_pos.le
                _ = (ε * k) * R := by ring
                _ ≤ 1 * R := mul_le_mul_of_nonneg_right hεk1 (by linarith)
                _ = R := one_mul R
            have h2 : (ε * y) * y ≤ R * y :=
              mul_le_mul_of_nonneg_right h1 hy.1.le
            nlinarith [hy.1.le]
          have hfb' : ‖f ((R : ℂ) + Complex.I * (y : ℂ))‖ ≤ A * Real.exp (B * ((1 + k) * R)) :=
            hfb.trans (by gcongr)
          calc
            Real.exp (-ε * ((R - y₀) ^ 2 - y ^ 2)) * Real.exp (-2 * R * y) *
                ‖f ((R : ℂ) + Complex.I * (y : ℂ))‖
              ≤ Real.exp (-ε * ((R - y₀) ^ 2 - y ^ 2)) * Real.exp (-2 * R * y) *
                  (A * Real.exp (B * ((1 + k) * R))) := by gcongr
            _ = A * (Real.exp (-ε * ((R - y₀) ^ 2 - y ^ 2)) * Real.exp (-2 * R * y) *
                  Real.exp (B * ((1 + k) * R))) := by ring
            _ = A * Real.exp (-ε * (R - y₀) ^ 2 + B * (1 + k) * R) *
                  Real.exp (ε * y ^ 2 - 2 * R * y) := by
                rw [← Real.exp_add, ← Real.exp_add, mul_assoc A, ← Real.exp_add]
                congr 2; ring
            _ ≤ A * Real.exp (-ε * (R - y₀) ^ 2 + B * (1 + k) * R) * 1 := by
                gcongr
                exact Real.exp_le_one_iff.mpr hquad_y
            _ = A * Real.exp (-ε * (R - y₀) ^ 2 + B * (1 + k) * R) := mul_one _
        · rw [sub_zero, abs_of_nonneg hkr_nn]
      · have hquad_R : Tendsto (fun R : ℝ =>
            A * Real.exp (-ε * (R - y₀) ^ 2 + B * (1 + k) * R) * (k * R)) atTop (𝓝 0) := by
          have hexp_lim : Tendsto (fun R : ℝ =>
              Real.exp (-ε * (R - y₀) ^ 2 + B * (1 + k) * R) * R) atTop (𝓝 0) := by
            refine squeeze_zero_norm' (a := fun R : ℝ => R⁻¹) ?_ tendsto_inv_atTop_zero
            filter_upwards [eventually_gt_atTop
              (max 1 (2 * |y₀| + 2 * (B * (1 + k) + 2) / ε + 1))] with R hR
            have hR1 : 1 < R := (le_max_left _ _).trans_lt hR
            have hR2 : 2 * |y₀| + 2 * (B * (1 + k) + 2) / ε + 1 < R :=
              (le_max_right _ _).trans_lt hR
            rw [Real.norm_of_nonneg (by positivity)]
            have hRy₀_pos : 0 < R - y₀ := by
              have : 0 ≤ 2 * (B * (1 + k) + 2) / ε := by positivity
              linarith [le_abs_self y₀, abs_nonneg y₀]
            have hbig : B * (1 + k) * R + 2 * Real.log R ≤ ε * (R - y₀) ^ 2 := by
              have hlog : Real.log R ≤ R :=
                (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
              have h2 : R ≤ 2 * (R - y₀) := by
                have : 0 ≤ 2 * (B * (1 + k) + 2) / ε := by positivity
                linarith [le_abs_self y₀]
              have h1 : 2 * (B * (1 + k) + 2) < ε * (R - y₀) := by
                have hdiv : 2 * (B * (1 + k) + 2) / ε < R - y₀ := by
                  linarith [le_abs_self y₀, abs_nonneg y₀]
                have hmul := (div_lt_iff₀ hε_pos).mp hdiv
                linarith [mul_comm (R - y₀) ε]
              calc
                B * (1 + k) * R + 2 * Real.log R
                  ≤ (B * (1 + k) + 2) * R := by nlinarith
                _ ≤ (B * (1 + k) + 2) * (2 * (R - y₀)) :=
                    mul_le_mul_of_nonneg_left h2 (by positivity)
                _ = (2 * (B * (1 + k) + 2)) * (R - y₀) := by ring
                _ ≤ (ε * (R - y₀)) * (R - y₀) :=
                    mul_le_mul_of_nonneg_right h1.le hRy₀_pos.le
                _ = ε * (R - y₀) ^ 2 := by ring
            have hexp_le : Real.exp (-ε * (R - y₀) ^ 2 + B * (1 + k) * R) ≤ R⁻¹ ^ 2 := by
              rw [← Real.exp_log (by positivity : 0 < R⁻¹), ← Real.exp_nat_mul]
              apply Real.exp_le_exp.mpr
              rw [Real.log_inv]
              push_cast
              linarith
            calc
              Real.exp (-ε * (R - y₀) ^ 2 + B * (1 + k) * R) * R
                ≤ R⁻¹ ^ 2 * R := by gcongr
              _ = R⁻¹ := by field_simp [show R ≠ 0 by linarith]
          have hmul := hexp_lim.const_mul (A * k)
          rw [mul_zero] at hmul
          refine hmul.congr fun R => by ring
        exact hquad_R
    have hlim_lhs := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) (hint_real ε hε_pos) tendsto_id
    have hlim_rhs : Tendsto (fun R : ℝ =>
        (-Complex.I * ∫ y in (0 : ℝ)..(k * R), g ((R : ℂ) + Complex.I * y)) +
          (Complex.exp (Complex.I * α) *
            ∫ y in (0 : ℝ)..(R * Real.sqrt (1 + k ^ 2)),
              g ((y : ℂ) * Complex.exp (Complex.I * α))))
        atTop (𝓝 (Complex.exp (Complex.I * α) *
          ∫ y in Ioi (0 : ℝ), g ((y : ℂ) * Complex.exp (Complex.I * α)))) := by
      have h1 := hvert_zero.const_mul (-Complex.I)
      rw [mul_zero] at h1
      have h1' : Tendsto (fun R : ℝ =>
          -Complex.I * ∫ y in (0 : ℝ)..(k * R), g ((R : ℂ) + Complex.I * y)) atTop (𝓝 0) :=
        h1.congr fun R => by ring
      have hL_tendsto : Tendsto (fun R : ℝ => R * Real.sqrt (1 + k ^ 2)) atTop atTop :=
        Tendsto.atTop_mul_const (by positivity) tendsto_id
      have h2 := (intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint_ray_ε hL_tendsto).const_mul
        (Complex.exp (Complex.I * α))
      simpa using h1'.add h2
    have heq_R : (fun R : ℝ => ∫ y in (0 : ℝ)..R, g y) =ᶠ[atTop]
        (fun R : ℝ =>
          (-Complex.I * ∫ y in (0 : ℝ)..(k * R), g ((R : ℂ) + Complex.I * y)) +
            (Complex.exp (Complex.I * α) *
              ∫ y in (0 : ℝ)..(R * Real.sqrt (1 + k ^ 2)),
                g ((y : ℂ) * Complex.exp (Complex.I * α)))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact integral_ray_eq_of_holomorphic_sectorPlus hΩ hα₀ hαπ hS hg_holo hR
    exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' (heq_R.mono fun _ h => h.symm))
  have hdct : Tendsto (fun ε : ℝ => ∫ y in Ioi (0 : ℝ),
      Complex.exp (-ε * ((y : ℂ) * Complex.exp (Complex.I * α) - y₀) ^ 2) *
        Complex.exp (Complex.I * ((y : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
        f ((y : ℂ) * Complex.exp (Complex.I * α)))
      (𝓝[>] 0)
      (𝓝 (∫ y in Ioi (0 : ℝ),
        Complex.exp (Complex.I * ((y : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
          f ((y : ℂ) * Complex.exp (Complex.I * α)))) := by
    let δ₀ : ℝ := min 1 ((2 * k)⁻¹)
    have hδ₀_pos : 0 < δ₀ := by positivity
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y : ℝ => A * Real.exp (y₀ ^ 2) *
        Real.exp (-(Real.sin (2 * α) / 2) * y ^ 2 + (B + 2 * |y₀| / k) * y)) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      have hcont : ContinuousOn (fun y : ℝ =>
          Complex.exp (-ε * ((y : ℂ) * Complex.exp (Complex.I * α) - y₀) ^ 2) *
            Complex.exp (Complex.I * ((y : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
            f ((y : ℂ) * Complex.exp (Complex.I * α))) (Ioi 0) := by
        have hf_ray : ContinuousOn (fun y : ℝ => f ((y : ℂ) * Complex.exp (Complex.I * α)))
            (Ioi 0) :=
          hf.continuousOn.comp hray_cont.continuousOn fun y hy =>
            hS (mul_cexp_mem_sectorPlus hy.le hα₀.le le_rfl (by linarith [Real.pi_pos]))
        have hc1 : Continuous (fun y : ℝ =>
            Complex.exp (-((ε : ℂ)) * ((y : ℂ) * Complex.exp (Complex.I * α) - (y₀ : ℂ)) ^ 2)) :=
          Complex.continuous_exp.comp
            (continuous_const.mul ((hray_cont.sub continuous_const).pow 2))
        have hc2 : Continuous (fun y : ℝ =>
            Complex.exp (Complex.I * ((y : ℂ) * Complex.exp (Complex.I * α)) ^ 2)) :=
          Complex.continuous_exp.comp (continuous_const.mul (hray_cont.pow 2))
        exact (hc1.continuousOn.mul hc2.continuousOn).mul hf_ray
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
        re_neg_eps_mul_ray_sub_sq, re_I_mul_ray_sq]
      have hmem := mul_cexp_mem_sectorPlus hy.le hα₀.le le_rfl (by linarith [Real.pi_pos])
      have hfb := hbound _ hmem
      have hnormz : ‖(y : ℂ) * Complex.exp (Complex.I * α)‖ = y := by
        rw [norm_mul, mul_comm Complex.I (α : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hy.le]
      rw [hnormz] at hfb
      have hε_lek : ε ≤ (2 * k)⁻¹ := hε.2.le.trans (min_le_right _ _)
      have hεk : ε * k ≤ 1 / 2 := by
        have h1 : ε * (2 * k) ≤ (2 * k)⁻¹ * (2 * k) :=
          mul_le_mul_of_nonneg_right hε_lek (by positivity)
        rw [inv_mul_cancel₀ (by positivity)] at h1
        linarith
      have hquad : Real.sin (2 * α) / 2 ≤ Real.sin (2 * α) + ε * Real.cos (2 * α) := by
        rw [hcos2_id]
        nlinarith [hsin2_pos, hε.1]
      have hlin_y₀ : 2 * ε * y₀ * Real.cos α ≤ 2 * |y₀| / k := by
        have h1 : y₀ * Real.cos α ≤ |y₀| :=
          (le_abs_self _).trans (by
            rw [abs_mul, abs_of_pos hcos_pos]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.cos_le_one α))
        rw [le_div_iff₀ htan_pos]
        have h2 : 2 * ε * (y₀ * Real.cos α) * k ≤ 2 * ε * |y₀| * k := by
          have : 0 ≤ 2 * ε * k := mul_nonneg (mul_nonneg zero_le_two hε.1.le) htan_pos.le
          nlinarith
        have h3 : 2 * ε * |y₀| * k ≤ 2 * |y₀| := by
          have : 2 * ε * |y₀| * k = 2 * (ε * k) * |y₀| := by ring
          nlinarith [abs_nonneg y₀]
        linarith
      have hy₀_sq : -ε * y₀ ^ 2 ≤ y₀ ^ 2 := by nlinarith [sq_nonneg y₀, hε.1]
      calc
        Real.exp (-ε * (Real.cos (2 * α) * y ^ 2 - 2 * y₀ * Real.cos α * y + y₀ ^ 2)) *
            Real.exp (-Real.sin (2 * α) * y ^ 2) * ‖f ((y : ℂ) * Complex.exp (Complex.I * α))‖
          ≤ Real.exp (-ε * (Real.cos (2 * α) * y ^ 2 - 2 * y₀ * Real.cos α * y + y₀ ^ 2)) *
              Real.exp (-Real.sin (2 * α) * y ^ 2) * (A * Real.exp (B * y)) := by gcongr
        _ = A * (Real.exp (-ε * (Real.cos (2 * α) * y ^ 2 - 2 * y₀ * Real.cos α * y + y₀ ^ 2)) *
              Real.exp (-Real.sin (2 * α) * y ^ 2) * Real.exp (B * y)) := by ring
        _ = A * Real.exp (-ε * y₀ ^ 2) *
              Real.exp (-(Real.sin (2 * α) + ε * Real.cos (2 * α)) * y ^ 2 +
                (B + 2 * ε * y₀ * Real.cos α) * y) := by
            rw [← Real.exp_add, ← Real.exp_add, mul_assoc A, ← Real.exp_add]
            congr 2; ring
        _ ≤ A * Real.exp (y₀ ^ 2) *
              Real.exp (-(Real.sin (2 * α) / 2) * y ^ 2 + (B + 2 * |y₀| / k) * y) := by
            gcongr
            nlinarith [sq_nonneg y, hy.le]
    · exact (integrableOn_exp_neg_quad_add_lin_Ioi
        (by positivity : 0 < Real.sin (2 * α) / 2) (B + 2 * |y₀| / k)).const_mul
        (A * Real.exp (y₀ ^ 2))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
      have hlim_eps : Tendsto (fun ε : ℝ =>
          Complex.exp (-((ε : ℂ)) * (((y : ℂ) * Complex.exp (Complex.I * α)) - y₀) ^ 2))
          (𝓝[>] 0) (𝓝 1) := by
        have hcont : Continuous (fun ε : ℝ =>
            Complex.exp (-((ε : ℂ)) * (((y : ℂ) * Complex.exp (Complex.I * α)) - y₀) ^ 2)) :=
          Complex.continuous_exp.comp ((hof.neg).mul continuous_const)
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using (hlim_eps.mul_const _).mul_const _
  exact (hdct.const_mul (Complex.exp (Complex.I * α))).congr' (heq_ray.mono fun _ h => h.symm)

/-- **Proposition 2.1 (ii)** (`prop_Fresnel_integral`, `Eq_Fresnel_integral_Im22`):
For $f$ holomorphic on an open set $\Omega \supseteq S_\alpha^+$ ($\alpha \in (0, \pi/2)$)
satisfying $|f(z)| \le A e^{B \mathrm{Im}(z)}$ on $S_\alpha^+$, the improper half-line
Fresnel integral $\int_0^R e^{i y^2} f(y) \, dy$ converges as $R \to \infty$ to the rotated
contour integral along $y e^{i\alpha}$. -/
theorem fresnelHalfLine_tendsto_of_expImBound {Ω : Set ℂ} {f : ℂ → ℂ} {α A B : ℝ}
    (hΩ : IsOpen Ω) (hα₀ : 0 < α) (hαπ : α < Real.pi / 2) (hS : sectorPlus α ⊆ Ω)
    (hf : DifferentiableOn ℂ f Ω) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z ∈ sectorPlus α, ‖f z‖ ≤ A * Real.exp (B * z.im)) :
    (∀ R : ℝ, 0 < R → IntervalIntegrable
      (fun y : ℝ => Complex.exp (Complex.I * (y : ℂ) ^ 2) * f y) volume 0 R) ∧
    IntegrableOn (fun y : ℝ =>
      Complex.exp (Complex.I * ((y : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
        f ((y : ℂ) * Complex.exp (Complex.I * α))) (Ioi 0) ∧
    Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..R,
        Complex.exp (Complex.I * (y : ℂ) ^ 2) * f y)
      atTop
      (𝓝 (Complex.exp (Complex.I * α) * ∫ y in Ioi (0 : ℝ),
        Complex.exp (Complex.I * ((y : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
          f ((y : ℂ) * Complex.exp (Complex.I * α)))) := by
  have hsin2_pos : 0 < Real.sin (2 * α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have htan_pos : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα₀ hαπ
  let k : ℝ := Real.tan α
  have hray_cont : Continuous (fun y : ℝ => (y : ℂ) * Complex.exp (Complex.I * α)) :=
    Complex.continuous_ofReal.mul continuous_const
  let g : ℂ → ℂ := fun z => Complex.exp (Complex.I * z ^ 2) * f z
  have hg_holo : DifferentiableOn ℂ g Ω := by
    dsimp only [g]; fun_prop (disch := assumption)
  have hint_seg : ∀ R : ℝ, 0 < R → IntervalIntegrable
      (fun y : ℝ => Complex.exp (Complex.I * (y : ℂ) ^ 2) * f y) volume 0 R := by
    intro R hR
    refine (hg_holo.continuousOn.comp Complex.continuous_ofReal.continuousOn fun y hy => ?_)
      |>.intervalIntegrable_of_Icc hR.le
    exact hS (ofReal_nonneg_mem_sectorPlus hα₀.le hy.1)
  have hint_ray : IntegrableOn (fun y : ℝ =>
      Complex.exp (Complex.I * ((y : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
        f ((y : ℂ) * Complex.exp (Complex.I * α))) (Ioi 0) := by
    have hcont : ContinuousOn (fun y : ℝ =>
        Complex.exp (Complex.I * ((y : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
          f ((y : ℂ) * Complex.exp (Complex.I * α))) (Ioi 0) := by
      have hf_ray : ContinuousOn (fun y : ℝ => f ((y : ℂ) * Complex.exp (Complex.I * α)))
          (Ioi 0) :=
        hf.continuousOn.comp hray_cont.continuousOn fun y hy =>
          hS (mul_cexp_mem_sectorPlus hy.le hα₀.le le_rfl (by linarith [Real.pi_pos]))
      have hc1 : Continuous (fun y : ℝ =>
          Complex.exp (Complex.I * ((y : ℂ) * Complex.exp (Complex.I * α)) ^ 2)) :=
        Complex.continuous_exp.comp (continuous_const.mul (hray_cont.pow 2))
      exact hc1.continuousOn.mul hf_ray
    refine (integrableOn_exp_neg_quad_add_lin_Ioi hsin2_pos (B * Real.sin α)).const_mul A
      |>.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [norm_mul, Complex.norm_exp, re_I_mul_ray_sq]
    have hmem := mul_cexp_mem_sectorPlus hy.le hα₀.le le_rfl (by linarith [Real.pi_pos])
    have hfb := hbound _ hmem
    have him : ((y : ℂ) * Complex.exp (Complex.I * α)).im = y * Real.sin α := by
      rw [mul_comm Complex.I (α : ℂ), Complex.exp_mul_I]
      simp [← Complex.ofReal_sin]
    rw [him] at hfb
    calc
      Real.exp (-Real.sin (2 * α) * y ^ 2) * ‖f ((y : ℂ) * Complex.exp (Complex.I * α))‖
        ≤ Real.exp (-Real.sin (2 * α) * y ^ 2) * (A * Real.exp (B * (y * Real.sin α))) := by
          gcongr
      _ = A * (Real.exp (-Real.sin (2 * α) * y ^ 2) * Real.exp (B * (y * Real.sin α))) := by ring
      _ = A * Real.exp (-Real.sin (2 * α) * y ^ 2 + B * Real.sin α * y) := by
          rw [← Real.exp_add]; congr 1; ring
  refine ⟨hint_seg, hint_ray, ?_⟩
  have hvert_zero : Tendsto (fun R : ℝ =>
      ∫ y in (0 : ℝ)..(k * R), g ((R : ℂ) + Complex.I * y)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ => A * (2 * R - B)⁻¹) ?_ ?_
    · filter_upwards [eventually_gt_atTop (B / 2 + 1)] with R hR
      have hR_pos : 0 < R := by linarith
      have h2RB : 0 < 2 * R - B := by linarith
      have hkr_nn : 0 ≤ k * R := by positivity
      have hbound_y : ∀ y ∈ uIoc (0 : ℝ) (k * R),
          ‖g ((R : ℂ) + Complex.I * (y : ℂ))‖ ≤ A * Real.exp (-(2 * R - B) * y) := by
        intro y hy
        rw [uIoc_of_le hkr_nn] at hy
        dsimp only [g]
        rw [norm_mul, Complex.norm_exp, re_I_mul_vert_sq]
        have hmem : (R : ℂ) + Complex.I * (y : ℂ) ∈ sectorPlus α := by
          rw [mem_sectorPlus_iff_re_im hα₀.le hαπ]
          simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, zero_mul, one_mul,
            sub_zero, add_zero, add_im, mul_im, zero_add]
          exact ⟨hR_pos.le, hy.1.le, by simpa [k] using hy.2⟩
        have hfb := hbound _ hmem
        have him : ((R : ℂ) + Complex.I * (y : ℂ)).im = y := by
          simp
        rw [him] at hfb
        calc
          Real.exp (-2 * R * y) * ‖f ((R : ℂ) + Complex.I * (y : ℂ))‖
            ≤ Real.exp (-2 * R * y) * (A * Real.exp (B * y)) := by gcongr
          _ = A * (Real.exp (-2 * R * y) * Real.exp (B * y)) := by ring
          _ = A * Real.exp (-(2 * R - B) * y) := by
              rw [← Real.exp_add]; congr 1; ring
      have hint_maj : IntervalIntegrable (fun y : ℝ => A * Real.exp (-(2 * R - B) * y))
          volume 0 (k * R) :=
        (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable
          0 (k * R)
      have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le hkr_nn
        (Filter.Eventually.of_forall fun y hy => hbound_y y (by rwa [uIoc_of_le hkr_nn])) hint_maj
      have hprim : ∀ y ∈ uIcc (0 : ℝ) (k * R),
          HasDerivAt (fun s : ℝ => -(A / (2 * R - B)) * Real.exp (-(2 * R - B) * s))
            (A * Real.exp (-(2 * R - B) * y)) y := by
        intro y _
        have h1 : HasDerivAt (fun s : ℝ => -(2 * R - B) * s) (-(2 * R - B)) y := by
          simpa using (hasDerivAt_id y).const_mul (-(2 * R - B))
        exact (h1.exp.const_mul (-(A / (2 * R - B)))).congr_deriv (by
          field_simp [h2RB.ne'])
      have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint_maj
      rw [mul_zero, Real.exp_zero, mul_one] at heval
      rw [heval] at hnorm_le
      have hexp_nn : 0 ≤ (A / (2 * R - B)) * Real.exp (-(2 * R - B) * (k * R)) := by positivity
      rw [div_eq_mul_inv] at hnorm_le hexp_nn
      linarith
    · have hlim : Tendsto (fun R : ℝ => A * (2 * R - B)⁻¹) atTop (𝓝 0) := by
        have hden : Tendsto (fun R : ℝ => 2 * R - B) atTop atTop :=
          Tendsto.atTop_add (tendsto_id.const_mul_atTop zero_lt_two) tendsto_const_nhds
        simpa using (tendsto_inv_atTop_zero.comp hden).const_mul A
      exact hlim
  have hlim_rhs : Tendsto (fun R : ℝ =>
      (-Complex.I * ∫ y in (0 : ℝ)..(k * R), g ((R : ℂ) + Complex.I * y)) +
        (Complex.exp (Complex.I * α) *
          ∫ y in (0 : ℝ)..(R * Real.sqrt (1 + k ^ 2)),
            g ((y : ℂ) * Complex.exp (Complex.I * α))))
      atTop (𝓝 (Complex.exp (Complex.I * α) *
        ∫ y in Ioi (0 : ℝ), g ((y : ℂ) * Complex.exp (Complex.I * α)))) := by
    have h1 := hvert_zero.const_mul (-Complex.I)
    rw [mul_zero] at h1
    have h1' : Tendsto (fun R : ℝ =>
        -Complex.I * ∫ y in (0 : ℝ)..(k * R), g ((R : ℂ) + Complex.I * y)) atTop (𝓝 0) :=
      h1.congr fun R => by ring
    have hL_tendsto : Tendsto (fun R : ℝ => R * Real.sqrt (1 + k ^ 2)) atTop atTop :=
      Tendsto.atTop_mul_const (by positivity) tendsto_id
    have h2 := (intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint_ray hL_tendsto).const_mul
      (Complex.exp (Complex.I * α))
    simpa using h1'.add h2
  have heq_R : (fun R : ℝ => ∫ y in (0 : ℝ)..R, g y) =ᶠ[atTop]
      (fun R : ℝ =>
        (-Complex.I * ∫ y in (0 : ℝ)..(k * R), g ((R : ℂ) + Complex.I * y)) +
          (Complex.exp (Complex.I * α) *
            ∫ y in (0 : ℝ)..(R * Real.sqrt (1 + k ^ 2)),
              g ((y : ℂ) * Complex.exp (Complex.I * α)))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact integral_ray_eq_of_holomorphic_sectorPlus hΩ hα₀ hαπ hS hg_holo hR
  exact hlim_rhs.congr' (heq_R.mono fun _ h => h.symm)

end Papers.arxiv_2102_11795
