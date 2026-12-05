module

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Fractional Moments: Definitions, Subinterval Series, and Polygamma Values

This module formalizes the foundational definitions and auxiliary identities from Sections 1 and 2
of Óscar Ciaurri, *Fractional moments* (`arXiv:2110.11643`), introducing the $k$-th fractional
moment
$$I_k f = \int_0^1 x^k f(\{1/x\})\,dx,$$
its linearity and harmonic subinterval decomposition, the sequence $\alpha_n$ ($\alpha_0 = \gamma$,
$\alpha_n = \mathrm{Re}\,\zeta(n + 1)$ for $n \ge 1$), and the positive-integer evaluations of the
polygamma functions $\psi^{(m)}$.

## Main declarations

- `Papers.«arxiv-2110.11643».fractionalMoment`, `Papers.«arxiv-2110.11643».fractionalMoment_def`,
  `Papers.«arxiv-2110.11643».intervalIntegrable_fractionalMoment_of_continuousOn`,
  `Papers.«arxiv-2110.11643».fractionalMoment_zero_fun`,
  `Papers.«arxiv-2110.11643».fractionalMoment_const`,
  `Papers.«arxiv-2110.11643».fractionalMoment_add`,
  `Papers.«arxiv-2110.11643».fractionalMoment_smul`,
  `Papers.«arxiv-2110.11643».hasSum_subinterval_fractionalMoment`: definition, integrability,
  linearity, and unit-interval harmonic partition of $I_k f$.
- `Papers.«arxiv-2110.11643».alphaSeq`, `Papers.«arxiv-2110.11643».alphaSeq_def`,
  `Papers.«arxiv-2110.11643».alphaSeq_zero`, `Papers.«arxiv-2110.11643».alphaSeq_succ`,
  `Papers.«arxiv-2110.11643».alphaSeq_eq_of_ne_zero`: the sequence $\alpha_0 = \gamma$ and
  $\alpha_n = \mathrm{Re}\,\zeta(n + 1)$ for $n \ge 1$.
- `Papers.«arxiv-2110.11643».polygamma_eq_iteratedDeriv_log_Gamma`,
  `Papers.«arxiv-2110.11643».hasSum_polygamma_nat`,
  `Papers.«arxiv-2110.11643».polygamma_nat_eq_zeta_sub`,
  `Papers.«arxiv-2110.11643».polygamma_zero_nat_eq`: iterated-derivative characterization of
  $\psi^{(m)}$ and positive-integer evaluations of the polygamma and digamma functions.

## Source correspondence

- `main.tex`, Section 1 (lines 47–84):
  - Display on line 52 (`\label{eq:moments}`, $I_k f$): `fractionalMoment`,
    `fractionalMoment_def`, `intervalIntegrable_fractionalMoment_of_continuousOn`,
    `fractionalMoment_zero_fun`, `fractionalMoment_const`, `fractionalMoment_add`,
    `fractionalMoment_smul`.
- `main.tex`, Section 2 (`\label{sec:main}`, lines 86–134):
  - Line 89 ($\alpha_n$): `alphaSeq`, `alphaSeq_def`, `alphaSeq_zero`, `alphaSeq_succ`,
    `alphaSeq_eq_of_ne_zero`.
  - Line 102 ($\psi^{(m)}(x)$): `polygamma_eq_iteratedDeriv_log_Gamma`.
  - `\eqref{eq:psi-integers-1}` (lines 111–115): `hasSum_polygamma_nat`,
    `polygamma_nat_eq_zeta_sub`.
  - `\eqref{eq:psi-integers-2}` (line 119): `polygamma_zero_nat_eq`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Nat Topology

namespace Papers.arxiv_2110_11643

/-! ### Section 1: Fractional moment operator and subinterval decomposition -/

/-- The $k$-th fractional moment of $f : \mathbb{R} \to \mathbb{R}$, defined as
$\int_0^1 x^k f(\{1/x\})\,dx$. -/
noncomputable def fractionalMoment (k : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ k * f (Int.fract (1 / x))

/-- Definitional unfolding of `fractionalMoment`. -/
theorem fractionalMoment_def (k : ℕ) (f : ℝ → ℝ) :
    fractionalMoment k f = ∫ x in (0 : ℝ)..1, x ^ k * f (Int.fract (1 / x)) := rfl

private lemma fract_mem_Icc (y : ℝ) : Int.fract y ∈ Icc (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩

private lemma measurable_comp_fract_inv {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    Measurable fun x : ℝ ↦ f (Int.fract (1 / x)) := by
  let g : Icc (0 : ℝ) 1 → ℝ := (Icc (0 : ℝ) 1).domRestrict f
  have hg : Measurable g := (continuousOn_iff_continuous_domRestrict.mp hf).measurable
  let p : ℝ → Icc (0 : ℝ) 1 := fun x ↦ ⟨Int.fract (1 / x), fract_mem_Icc (1 / x)⟩
  have hp : Measurable p :=
    (measurable_fract.comp (measurable_const.div measurable_id)).subtype_mk
  exact hg.comp hp

/-- If $f$ is continuous on $[0, 1]$, then $x \mapsto x^k f(\{1/x\})$ is interval-integrable on
$[0, 1]$ for every $k \in \mathbb{N}$. -/
theorem intervalIntegrable_fractionalMoment_of_continuousOn (k : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ k * f (Int.fract (1 / x))) volume 0 1 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hmeas : Measurable fun x : ℝ ↦ x ^ k * f (Int.fract (1 / x)) :=
    (measurable_id.pow_const k).mul (measurable_comp_fract_inv hf)
  refine (intervalIntegrable_const (c := C)).mono_fun' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [uIoc_of_le zero_le_one] at hx
  have hxk : |x ^ k| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hx.1.le k)]
    exact pow_le_one₀ hx.1.le hx.2
  have hfx : ‖f (Int.fract (1 / x))‖ ≤ C := hC _ (fract_mem_Icc (1 / x))
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |x ^ k| * |f (Int.fract (1 / x))| ≤ 1 * C :=
      mul_le_mul hxk (by simpa [Real.norm_eq_abs] using hfx) (abs_nonneg _) zero_le_one
    _ = C := one_mul C

/-- The $k$-th fractional moment of the identically zero function is $0$. -/
@[simp, grind =]
theorem fractionalMoment_zero_fun (k : ℕ) : fractionalMoment k 0 = 0 := by
  simp [fractionalMoment_def]

/-- The $k$-th fractional moment of a constant function $c$ equals $c / (k + 1)$. -/
theorem fractionalMoment_const (k : ℕ) (c : ℝ) :
    fractionalMoment k (fun _ ↦ c) = c / ((k : ℝ) + 1) := by
  rw [fractionalMoment_def]
  simp only [mul_comm _ c, intervalIntegral.integral_const_mul, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero k), sub_zero]
  ring

/-- Linearity of `fractionalMoment` under addition of interval-integrable integrands. -/
theorem fractionalMoment_add {k : ℕ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun x : ℝ ↦ x ^ k * f (Int.fract (1 / x))) volume 0 1)
    (hg : IntervalIntegrable (fun x : ℝ ↦ x ^ k * g (Int.fract (1 / x))) volume 0 1) :
    fractionalMoment k (f + g) = fractionalMoment k f + fractionalMoment k g := by
  simp only [fractionalMoment_def, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add hf hg

/-- Scalar homogeneity of `fractionalMoment`. -/
theorem fractionalMoment_smul (k : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    fractionalMoment k (c • f) = c * fractionalMoment k f := by
  simp only [fractionalMoment_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact intervalIntegral.integral_const_mul c _

private lemma subinterval_integral_eq (k n : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    (∫ x in (1 / ((n : ℝ) + 2))..(1 / ((n : ℝ) + 1)), x ^ k * f (Int.fract (1 / x))) =
      ∫ s in (0 : ℝ)..1, f s / ((n : ℝ) + 1 + s) ^ (k + 2) := by
  let a : ℝ := 1 / ((n : ℝ) + 2)
  let b : ℝ := 1 / ((n : ℝ) + 1)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hab : a ≤ b := one_div_le_one_div_of_le hn1 (by linarith)
  let h : ℝ → ℝ := fun x ↦ x ^ k * f (1 / x - ((n : ℝ) + 1))
  have hcongr : (∫ x in a..b, x ^ k * f (Int.fract (1 / x))) = ∫ x in a..b, h x := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
    rw [uIoc_of_le hab] at hx
    have hx_pos : 0 < x := lt_trans (by positivity : 0 < a) hx.1
    have hinv_lt : 1 / x < (n : ℝ) + 2 := by
      have := one_div_lt_one_div_of_lt (by positivity : 0 < a) hx.1
      simpa [a] using this
    have hinv_ge : (n : ℝ) + 1 ≤ 1 / x := by
      have := one_div_le_one_div_of_le hx_pos hx.2
      simpa [b] using this
    have hfract : Int.fract (1 / x) = 1 / x - ((n : ℝ) + 1) := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ⟨(n : ℤ) + 1, ?_⟩⟩
      push_cast; ring
    dsimp [h]
    rw [hfract]
  rw [hcongr]
  let p : ℝ → ℝ := fun s ↦ 1 / ((n : ℝ) + 1 + s)
  let p' : ℝ → ℝ := fun s ↦ -1 / ((n : ℝ) + 1 + s) ^ 2
  have hp_deriv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt p (p' s) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hpos : (n : ℝ) + 1 + s ≠ 0 := by linarith [hs.1]
    have hd := (((hasDerivAt_id s).const_add ((n : ℝ) + 1)).inv hpos)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · simp [p, one_div]
    · dsimp [p']
  have hp'_cont : ContinuousOn p' (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    refine continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2) fun s hs ↦ ?_
    exact pow_ne_zero 2 (by linarith [hs.1])
  have hh_cont : ContinuousOn h (p '' uIcc (0 : ℝ) 1) := by
    refine (continuousOn_id.pow k).mul (hf.comp ?_ ?_)
    · refine (continuousOn_const.div continuousOn_id ?_).sub continuousOn_const
      rintro _ ⟨s, hs, rfl⟩
      rw [uIcc_of_le zero_le_one] at hs
      exact one_div_ne_zero (by linarith [hs.1])
    · rintro _ ⟨s, hs, rfl⟩
      rw [uIcc_of_le zero_le_one] at hs
      have hpos : (n : ℝ) + 1 + s ≠ 0 := by linarith [hs.1]
      have hval : 1 / p s - ((n : ℝ) + 1) = s := by dsimp [p]; field_simp [hpos]; ring
      dsimp only
      rw [hval]
      exact hs
  have hsub := intervalIntegral.integral_comp_mul_deriv' hp_deriv hp'_cont hh_cont
  have hp0 : p 0 = b := by simp [p, b]
  have hp1 : p 1 = a := by dsimp [p, a]; congr 1; ring
  rw [hp0, hp1, intervalIntegral.integral_symm a b] at hsub
  have hneg : ∫ x in a..b, h x = -(∫ s in (0 : ℝ)..1, (h ∘ p) s * p' s) := by linarith
  rw [hneg, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  have hpos : (n : ℝ) + 1 + s ≠ 0 := by linarith [hs.1]
  dsimp [Function.comp_def, h, p, p']
  have hval : 1 / (1 / ((n : ℝ) + 1 + s)) - ((n : ℝ) + 1) = s := by field_simp [hpos]; ring
  rw [hval, one_div_pow]
  field_simp [hpos, pow_ne_zero k hpos, pow_ne_zero 2 hpos, pow_ne_zero (k + 2) hpos]
  ring

/-- **Subinterval series representation of `fractionalMoment`**: for any $f$ continuous on
$[0, 1]$ and $k \in \mathbb{N}$, splitting $(0, 1] = \bigcup_{n=0}^\infty (1/(n+2), 1/(n+1)]$
and substituting $s = 1/x - (n + 1)$ yields
$I_k f = \sum_{n=0}^\infty \int_0^1 f(s) / (n + 1 + s)^{k + 2}\,ds$. -/
theorem hasSum_subinterval_fractionalMoment (k : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    HasSum (fun n : ℕ ↦ ∫ s in (0 : ℝ)..1, f s / ((n : ℝ) + 1 + s) ^ (k + 2))
      (fractionalMoment k f) := by
  let g : ℝ → ℝ := fun x ↦ x ^ k * f (Int.fract (1 / x))
  have hg_int : IntervalIntegrable g volume 0 1 :=
    intervalIntegrable_fractionalMoment_of_continuousOn k hf
  have hsplit (N : ℕ) : fractionalMoment k f =
      (∫ x in (0 : ℝ)..(1 / ((N : ℝ) + 1)), g x) +
        ∑ n ∈ Finset.range N, ∫ x in (1 / ((n : ℝ) + 2))..(1 / ((n : ℝ) + 1)), g x := by
    rw [fractionalMoment_def]
    induction N with
    | zero => simp [g]
    | succ N ih =>
      have h1 : (0 : ℝ) ≤ 1 / (((N + 1 : ℕ) : ℝ) + 1) := by positivity
      have h2 : 1 / (((N + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
      have h3 : 1 / ((N : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hi1 : IntervalIntegrable g volume 0 (1 / (((N + 1 : ℕ) : ℝ) + 1)) :=
        hg_int.mono_set (by
          rw [uIcc_of_le h1, uIcc_of_le zero_le_one]
          exact Icc_subset_Icc le_rfl (h2.trans h3))
      have hi2 : IntervalIntegrable g volume (1 / (((N + 1 : ℕ) : ℝ) + 1)) (1 / ((N : ℝ) + 1)) :=
        hg_int.mono_set (by
          rw [uIcc_of_le h2, uIcc_of_le zero_le_one]
          exact Icc_subset_Icc h1 h3)
      rw [ih, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, Finset.sum_range_succ,
        show (((N + 1 : ℕ) : ℝ) + 1) = (N : ℝ) + 2 by push_cast; ring]
      ring
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hC_nn : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  have hrem : Tendsto (fun N : ℕ ↦ ∫ x in (0 : ℝ)..(1 / ((N : ℝ) + 1)), g x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ ↦ C * (1 / ((N : ℝ) + 1))) (fun N ↦ ?_) ?_
    · have hN1 : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
      have hN_le : 1 / ((N : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun x hx ↦ ?_).trans ?_
      · rw [uIoc_of_le hN1] at hx
        have hxk : |x ^ k| ≤ 1 := by
          rw [abs_of_nonneg (pow_nonneg hx.1.le k)]
          exact pow_le_one₀ hx.1.le (hx.2.trans hN_le)
        rw [Real.norm_eq_abs, abs_mul]
        calc
          |x ^ k| * |f (Int.fract (1 / x))| ≤ 1 * C :=
            mul_le_mul hxk (by simpa [Real.norm_eq_abs] using hC _ (fract_mem_Icc _))
              (abs_nonneg _) zero_le_one
          _ = C := one_mul C
      · rw [sub_zero, abs_of_nonneg hN1]
    · have hinv : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      simpa using hinv.const_mul C
  have htend : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ∫ s in (0 : ℝ)..1, f s / ((n : ℝ) + 1 + s) ^ (k + 2))
      atTop (𝓝 (fractionalMoment k f)) := by
    have h1 := hrem.neg.const_add (fractionalMoment k f)
    rw [neg_zero, add_zero] at h1
    refine h1.congr fun N ↦ ?_
    have hs := hsplit N
    have hsum_eq : (∑ n ∈ Finset.range N,
        ∫ x in (1 / ((n : ℝ) + 2))..(1 / ((n : ℝ) + 1)), g x) =
        ∑ n ∈ Finset.range N, ∫ s in (0 : ℝ)..1, f s / ((n : ℝ) + 1 + s) ^ (k + 2) :=
      Finset.sum_congr rfl fun n _ ↦ subinterval_integral_eq k n hf
    linarith
  have hsum : Summable fun n : ℕ ↦ ∫ s in (0 : ℝ)..1, f s / ((n : ℝ) + 1 + s) ^ (k + 2) := by
    have hp : Summable fun n : ℕ ↦ C / ((n : ℝ) + 1) ^ (k + 2) := by
      have hs := (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by omega : 1 < k + 2))
      exact (hs.mul_left C).congr fun n ↦ by push_cast; ring
    refine hp.of_norm_bounded fun n ↦ ?_
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C / ((n : ℝ) + 1) ^ (k + 2)) fun s hs ↦ ?_).trans (by norm_num)
    rw [uIoc_of_le zero_le_one] at hs
    rw [norm_div, Real.norm_of_nonneg (pow_nonneg (by linarith [hs.1]) (k + 2))]
    have hden : ((n : ℝ) + 1) ^ (k + 2) ≤ ((n : ℝ) + 1 + s) ^ (k + 2) :=
      pow_le_pow_left₀ (by positivity) (by linarith [hs.1]) (k + 2)
    exact div_le_div₀ hC_nn (hC s ⟨hs.1.le, hs.2⟩) (by positivity) hden
  rw [← tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat htend]
  exact hsum.hasSum

/-! ### Section 2: `alphaSeq` and polygamma positive-integer evaluations -/

/-- The sequence $\alpha_n$ from Section 2: $\alpha_0 = \gamma$ (the Euler–Mascheroni constant)
and $\alpha_n = \mathrm{Re}\,\zeta(n + 1)$ for $n \ge 1$. -/
noncomputable def alphaSeq (n : ℕ) : ℝ :=
  if n = 0 then Real.eulerMascheroniConstant else (riemannZeta ((n : ℂ) + 1)).re

/-- Definitional unfolding of `alphaSeq`. -/
theorem alphaSeq_def (n : ℕ) :
    alphaSeq n = if n = 0 then Real.eulerMascheroniConstant else (riemannZeta ((n : ℂ) + 1)).re :=
  rfl

/-- At $n = 0$, $\alpha_0$ equals the Euler–Mascheroni constant $\gamma$. -/
@[simp, grind =]
theorem alphaSeq_zero : alphaSeq 0 = Real.eulerMascheroniConstant := by
  simp [alphaSeq_def]

/-- For $n \ne 0$, $\alpha_n = \mathrm{Re}\,\zeta(n + 1)$. -/
theorem alphaSeq_eq_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    alphaSeq n = (riemannZeta ((n : ℂ) + 1)).re := by
  simp [alphaSeq_def, hn]

/-- At successor arguments, $\alpha_{n + 1} = \mathrm{Re}\,\zeta(n + 2)$. -/
@[simp, grind =]
theorem alphaSeq_succ (n : ℕ) : alphaSeq (n + 1) = (riemannZeta ((n : ℂ) + 2)).re := by
  rw [alphaSeq_eq_of_ne_zero (Nat.succ_ne_zero n)]
  congr 2
  push_cast
  ring

/-- For $x > 0$ and $m \in \mathbb{N}$, the polygamma function $\psi^{(m)}(x)$ coincides with the
$(m + 1)$-th iterated derivative of $y \mapsto \log \Gamma(y)$ at $x$. -/
theorem polygamma_eq_iteratedDeriv_log_Gamma {x : ℝ} (hx : 0 < x) (m : ℕ) :
    Real.polygamma m x = iteratedDeriv (m + 1) (fun y ↦ Real.log (Real.Gamma y)) x := by
  rw [Real.polygamma_def, iteratedDeriv_succ']
  have hev : Real.digamma =ᶠ[𝓝 x] deriv (fun y ↦ Real.log (Real.Gamma y)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y (hy : 0 < y)
    exact Real.digamma_eq_deriv_log_Gamma fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact hev.iteratedDeriv_eq m

private lemma hasSum_one_div_nat_add_one_pow {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ (m + 1)) (riemannZeta ((m : ℂ) + 1)).re := by
  have hs : (1 : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hm
  have hz := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs
  rw [show (((m : ℝ) + 1 : ℝ) : ℂ) = (m : ℂ) + 1 by push_cast; rfl] at hz
  refine hz.congr_fun fun k ↦ ?_
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.rpow_neg hk.le, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; rfl,
    Real.rpow_natCast, one_div]

private lemma sum_range_add_one_eq_sum_Icc (n : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, g (j + 1) = ∑ k ∈ Finset.Icc 1 n, g k := by
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro _ _ _ _ h; omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

/-- Series representation of $\psi^{(m)}(n)$ at positive integers $m, n \ge 1$:
$\psi^{(m)}(n) = (-1)^{m+1} m! \sum_{k=0}^\infty \frac{1}{(k + n)^{m + 1}}$. -/
theorem hasSum_polygamma_nat {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) / ((k + n : ℕ) : ℝ) ^ (m + 1))
      (Real.polygamma m n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine (Real.hasSum_polygamma_of_pos hm hn_pos).congr_fun fun k ↦ ?_
  congr 2
  push_cast
  ring

/-- Evaluation of $\psi^{(m)}(n)$ at positive integers $m, n \ge 1$ in terms of $\zeta(m + 1)$
and a finite harmonic-power sum:
$\psi^{(m)}(n) = (-1)^{m+1} m! \left(\mathrm{Re}\,\zeta(m + 1) -
\sum_{k=1}^{n-1} k^{-(m+1)}\right)$. -/
theorem polygamma_nat_eq_zeta_sub {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Real.polygamma m n =
      (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) *
        ((riemannZeta ((m : ℂ) + 1)).re - ∑ k ∈ Finset.Icc 1 (n - 1), 1 / (k : ℝ) ^ (m + 1)) := by
  have hshift := (hasSum_nat_add_iff' (n - 1)).mpr (hasSum_one_div_nat_add_one_pow hm)
  have hmul := hshift.mul_left ((-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ))
  have hterm : (fun k : ℕ ↦ (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) *
      (1 / (((k + (n - 1) : ℕ) : ℝ) + 1) ^ (m + 1))) =
      fun k : ℕ ↦ (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) / ((k + n : ℕ) : ℝ) ^ (m + 1) := by
    ext k
    have hk : k + (n - 1) + 1 = k + n := by omega
    rw [mul_one_div, show (((k + (n - 1) : ℕ) : ℝ) + 1) = ((k + n : ℕ) : ℝ) by
      rw [← hk]; push_cast; ring]
  rw [hterm] at hmul
  rw [(hasSum_polygamma_nat hm hn).unique hmul]
  congr 2
  have hsum := sum_range_add_one_eq_sum_Icc (n - 1) (fun k ↦ 1 / (k : ℝ) ^ (m + 1))
  rw [← hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  rfl

/-- Evaluation of $\psi^{(0)}(n)$ at positive integers $n \ge 1$:
$\psi^{(0)}(n) = -\gamma + \sum_{k=1}^{n-1} \frac{1}{k}$. -/
theorem polygamma_zero_nat_eq {n : ℕ} (hn : 1 ≤ n) :
    Real.polygamma 0 n =
      -Real.eulerMascheroniConstant + ∑ k ∈ Finset.Icc 1 (n - 1), 1 / (k : ℝ) := by
  rw [Real.polygamma_zero, show (n : ℝ) = 1 + ((n - 1 : ℕ) : ℝ) by
    have : 1 + (n - 1) = n := by omega
    exact_mod_cast this.symm]
  rw [Real.digamma_apply_add_nat (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) (n - 1),
    Real.digamma_one, ← sum_range_add_one_eq_sum_Icc (n - 1) (fun k ↦ 1 / (k : ℝ))]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

end Papers.arxiv_2110_11643
