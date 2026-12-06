module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, "Existence and congruence of
   global attractors for damped and forced integrable and nonintegrable discrete nonlinear
   Schrödinger equations", arXiv:2103.03533, https://arxiv.org/abs/2103.03533, DOI:
   https://doi.org/10.1007/s10884-021-10104-3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2103.03533/README.md.
-/

public import Papers.arxiv_2103_03533.WellPosedness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Quantitative `ℓ²` and `ℓ∞` Closeness of dfAL and dfDNLS Solutions

Long-time `O(ε³)` closeness in `ℓ²(ℤ; ℂ)` and `ℓ∞(ℤ; ℂ)` between solutions of the damped and
forced Ablowitz–Ladik (dfAL) and discrete nonlinear Schrödinger (dfDNLS) systems initialized at
`O(ε)` amplitude with `O(ε³)` initial separation (`main.tex` Section 3).

## Main declarations

- `Papers.«arxiv-2103.03533».nonlinDiff`, `Papers.«arxiv-2103.03533».alField_sub_dnlsField`,
  `Papers.«arxiv-2103.03533».re_inner_alField_sub_dnlsField_le`: difference vector field and
  `ℓ²` energy differential inequality (`main.tex` equations (22)–(24)).
- `Papers.«arxiv-2103.03533».norm_dfDNLSSemigroup_le_of_cond`: `ℓ²` norm non-increase along
  `dfDNLSSemigroup` when `(2 / δ) * ‖g‖ ≤ ‖φ₀‖` (`main.tex` Lemma 5.1, eq. (45)–(46)).
- `Papers.«arxiv-2103.03533».closeness_l2`: Theorem 3.1 (`\label{Theorem:closeness}`), `O(ε³)`
  closeness in `ℓ²(ℤ; ℂ)` on `[0, t₀]`.
- `Papers.«arxiv-2103.03533».l1Norm`, `Papers.«arxiv-2103.03533».lInfNorm`,
  `Papers.«arxiv-2103.03533».lInfNorm_le_of_linear_evolution`,
  `Papers.«arxiv-2103.03533».closeness_lInf`: Theorem 3.2 (`\label{eq:yl1,eq:boundy3}`),
  `O(ε³)` closeness in `ℓ∞(ℤ; ℂ)` on `[0, t₀]` via spatial Fourier kernel bounds.

## Source correspondence

- `main.tex` (`arXiv:2103.03533`), Section 3
  (`\label{Theorem:closeness}`, `\label{eq:yl1,eq:boundy3}`, equations (22)–(27)).

## Formalization notes

- In `main.tex` Section 3 (line 417), the proof of Theorem 3.1 divides by `M₂ = 2 - δ` when
  integrating `e^{-M₂ s}` (which vanishes at `δ = 2` and is negative for `δ > 2`); replacing
  `2 - δ` by `α = |2 - δ| + 1 > 0` makes the Gronwall estimate valid for all `δ > 0`.
- In `main.tex` Section 3 (line 519), the proof of Theorem 3.2 writes `(L₁ + M₁) t · ε³`,
  multiplying the `t = 0` `ℓ¹` constant `L₁` by `t`; the true bound is `(L₁ + M₁ t) · ε³`.
-/

namespace Papers.arxiv_2103_03533

open scoped ENNReal NNReal

public section

/-! ### Difference Vector Field and `ℓ²` Energy Estimate -/

/-- Nonlinear difference term `N_μ(y + φ) - N_γ(φ)` in the evolution equation for `y = ψ - φ`
(`main.tex` eq. (22)). -/
@[expose] noncomputable def nonlinDiff (μ γ : ℝ) (y φ : LatticeL2) : LatticeL2 :=
  combinedNonlin μ 0 (y + φ) - combinedNonlin 0 γ φ

@[simp]
theorem nonlinDiff_apply (μ γ : ℝ) (y φ : LatticeL2) (n : ℤ) :
    nonlinDiff μ γ y φ n =
      -Complex.I *
        ((μ : ℂ) * ((‖(y + φ) n‖ ^ 2 : ℝ) : ℂ) * ((y + φ) (n + 1) + (y + φ) (n - 1)) -
          (γ : ℂ) * ((‖φ n‖ ^ 2 : ℝ) : ℂ) * φ n) := by
  simp only [nonlinDiff, lp.coeFn_sub, Pi.sub_apply, combinedNonlin_apply,
    Complex.ofReal_zero, zero_mul, add_zero, zero_add]
  ring

/-- Exact decomposition of `alField μ δ g (y + φ) - dnlsField γ δ g φ` (`main.tex` eq. (22));
the external forcing `g` cancels identically. -/
theorem alField_sub_dnlsField (μ γ δ : ℝ) (g y φ : LatticeL2) :
    alField μ δ g (y + φ) - dnlsField γ δ g φ =
      -Complex.I • neighborSum y - (δ : ℂ) • y + nonlinDiff μ γ y φ := by
  ext n
  simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, alField_apply, dnlsField_apply, neighborSum_apply,
    nonlinDiff_apply]
  ring

/-- `ℓ²` norm bound `‖combinedNonlin μ 0 θ‖ ≤ 2 * |μ| * ‖θ‖ ^ 3`. -/
theorem norm_combinedNonlin_al_le (μ : ℝ) (θ : LatticeL2) :
    ‖combinedNonlin μ 0 θ‖ ≤ 2 * |μ| * ‖θ‖ ^ 3 := by
  have hsq : ‖combinedNonlin μ 0 θ‖ ^ 2 ≤ (2 * |μ| * ‖θ‖ ^ 3) ^ 2 := by
    have hterm : ∀ n : ℤ,
        ‖combinedNonlin μ 0 θ n‖ ^ 2 ≤ (2 * |μ| * ‖θ‖ ^ 2) ^ 2 * ‖θ n‖ ^ 2 := by
      intro n
      simp only [combinedNonlin_apply, Complex.ofReal_zero, zero_mul, add_zero]
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (‖θ n‖))]
      have hnb : ‖θ (n + 1) + θ (n - 1)‖ ≤ 2 * ‖θ‖ := by
        calc
          ‖θ (n + 1) + θ (n - 1)‖ ≤ ‖θ (n + 1)‖ + ‖θ (n - 1)‖ := norm_add_le _ _
          _ ≤ ‖θ‖ + ‖θ‖ := add_le_add (norm_apply_le θ _) (norm_apply_le θ _)
          _ = 2 * ‖θ‖ := by ring
      have hθn : ‖θ n‖ ≤ ‖θ‖ := norm_apply_le θ n
      have hprod :
          |μ| * ‖θ n‖ ^ 2 * ‖θ (n + 1) + θ (n - 1)‖ ≤ 2 * |μ| * ‖θ‖ ^ 2 * ‖θ n‖ := by
        calc
          |μ| * ‖θ n‖ ^ 2 * ‖θ (n + 1) + θ (n - 1)‖
            ≤ |μ| * ‖θ n‖ ^ 2 * (2 * ‖θ‖) := by gcongr
          _ = 2 * |μ| * (‖θ n‖ * ‖θ‖) * ‖θ n‖ := by ring
          _ ≤ 2 * |μ| * (‖θ‖ * ‖θ‖) * ‖θ n‖ := by gcongr
          _ = 2 * |μ| * ‖θ‖ ^ 2 * ‖θ n‖ := by ring
      have hnonneg : 0 ≤ |μ| * ‖θ n‖ ^ 2 * ‖θ (n + 1) + θ (n - 1)‖ := by positivity
      calc
        (|μ| * ‖θ n‖ ^ 2 * ‖θ (n + 1) + θ (n - 1)‖) ^ 2
          ≤ (2 * |μ| * ‖θ‖ ^ 2 * ‖θ n‖) ^ 2 := by nlinarith
        _ = (2 * |μ| * ‖θ‖ ^ 2) ^ 2 * ‖θ n‖ ^ 2 := by ring
    have hsum := (summable_norm_sq (combinedNonlin μ 0 θ)).tsum_le_tsum hterm
      ((summable_norm_sq θ).mul_left ((2 * |μ| * ‖θ‖ ^ 2) ^ 2))
    rw [tsum_mul_left] at hsum
    have hlhs : ‖combinedNonlin μ 0 θ‖ ^ 2 = ∑' n : ℤ, ‖combinedNonlin μ 0 θ n‖ ^ 2 :=
      norm_sq_eq_tsum (combinedNonlin μ 0 θ)
    have hrhs : ‖θ‖ ^ 2 = ∑' n : ℤ, ‖θ n‖ ^ 2 := norm_sq_eq_tsum θ
    nlinarith [sq_nonneg (2 * |μ| * ‖θ‖ ^ 2)]
  nlinarith [norm_nonneg (combinedNonlin μ 0 θ), show 0 ≤ 2 * |μ| * ‖θ‖ ^ 3 by positivity]

/-- `ℓ²` norm bound `‖combinedNonlin 0 γ φ‖ ≤ |γ| * ‖φ‖ ^ 3`. -/
theorem norm_combinedNonlin_dnls_le (γ : ℝ) (φ : LatticeL2) :
    ‖combinedNonlin 0 γ φ‖ ≤ |γ| * ‖φ‖ ^ 3 := by
  have hsq : ‖combinedNonlin 0 γ φ‖ ^ 2 ≤ (|γ| * ‖φ‖ ^ 3) ^ 2 := by
    have hterm : ∀ n : ℤ,
        ‖combinedNonlin 0 γ φ n‖ ^ 2 ≤ (|γ| * ‖φ‖ ^ 2) ^ 2 * ‖φ n‖ ^ 2 := by
      intro n
      simp only [combinedNonlin_apply, Complex.ofReal_zero, zero_mul, zero_add]
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (‖φ n‖))]
      have hφn : ‖φ n‖ ≤ ‖φ‖ := norm_apply_le φ n
      have hφn_sq : ‖φ n‖ ^ 2 ≤ ‖φ‖ ^ 2 := by nlinarith [norm_nonneg (φ n)]
      have hprod : |γ| * ‖φ n‖ ^ 2 * ‖φ n‖ ≤ |γ| * ‖φ‖ ^ 2 * ‖φ n‖ := by gcongr
      have hnonneg : 0 ≤ |γ| * ‖φ n‖ ^ 2 * ‖φ n‖ := by positivity
      calc
        (|γ| * ‖φ n‖ ^ 2 * ‖φ n‖) ^ 2
          ≤ (|γ| * ‖φ‖ ^ 2 * ‖φ n‖) ^ 2 := by nlinarith
        _ = (|γ| * ‖φ‖ ^ 2) ^ 2 * ‖φ n‖ ^ 2 := by ring
    have hsum := (summable_norm_sq (combinedNonlin 0 γ φ)).tsum_le_tsum hterm
      ((summable_norm_sq φ).mul_left ((|γ| * ‖φ‖ ^ 2) ^ 2))
    rw [tsum_mul_left] at hsum
    have hlhs : ‖combinedNonlin 0 γ φ‖ ^ 2 = ∑' n : ℤ, ‖combinedNonlin 0 γ φ n‖ ^ 2 :=
      norm_sq_eq_tsum (combinedNonlin 0 γ φ)
    have hrhs : ‖φ‖ ^ 2 = ∑' n : ℤ, ‖φ n‖ ^ 2 := norm_sq_eq_tsum φ
    nlinarith [sq_nonneg (|γ| * ‖φ‖ ^ 2)]
  nlinarith [norm_nonneg (combinedNonlin 0 γ φ), show 0 ≤ |γ| * ‖φ‖ ^ 3 by positivity]

/-- `ℓ²` norm bound on `nonlinDiff μ γ y φ`. -/
theorem norm_nonlinDiff_le (μ γ : ℝ) (y φ : LatticeL2) :
    ‖nonlinDiff μ γ y φ‖ ≤ 2 * |μ| * (‖y‖ + ‖φ‖) ^ 3 + |γ| * ‖φ‖ ^ 3 := by
  have h1 : ‖combinedNonlin μ 0 (y + φ)‖ ≤ 2 * |μ| * (‖y‖ + ‖φ‖) ^ 3 := by
    have hcub : ‖y + φ‖ ^ 3 ≤ (‖y‖ + ‖φ‖) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le y φ) 3
    exact (norm_combinedNonlin_al_le μ (y + φ)).trans
      (mul_le_mul_of_nonneg_left hcub (by positivity))
  calc
    ‖nonlinDiff μ γ y φ‖
      = ‖combinedNonlin μ 0 (y + φ) - combinedNonlin 0 γ φ‖ := rfl
    _ ≤ ‖combinedNonlin μ 0 (y + φ)‖ + ‖combinedNonlin 0 γ φ‖ := norm_sub_le _ _
    _ ≤ 2 * |μ| * (‖y‖ + ‖φ‖) ^ 3 + |γ| * ‖φ‖ ^ 3 :=
        add_le_add h1 (norm_combinedNonlin_dnls_le γ φ)

/-- Inner-product estimate for the difference vector field (`main.tex` eq. (23)). -/
theorem re_inner_alField_sub_dnlsField_le (μ γ δ : ℝ) (g y φ : LatticeL2) :
    RCLike.re (inner ℂ (alField μ δ g (y + φ) - dnlsField γ δ g φ) y) ≤
      (2 - δ) * ‖y‖ ^ 2 + (2 * |μ| * (‖y‖ + ‖φ‖) ^ 3 + |γ| * ‖φ‖ ^ 3) * ‖y‖ := by
  rw [alField_sub_dnlsField, inner_add_left, inner_sub_left, map_add, map_sub,
    re_inner_neg_I_neighborSum_self]
  have hdamp : RCLike.re (inner ℂ ((δ : ℂ) • y) y) = δ * ‖y‖ ^ 2 := by
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      Complex.conj_ofReal]
    norm_cast
  have hnonlin :
      RCLike.re (inner ℂ (nonlinDiff μ γ y φ) y) ≤
        (2 * |μ| * (‖y‖ + ‖φ‖) ^ 3 + |γ| * ‖φ‖ ^ 3) * ‖y‖ := by
    calc
      RCLike.re (inner ℂ (nonlinDiff μ γ y φ) y)
        ≤ |RCLike.re (inner ℂ (nonlinDiff μ γ y φ) y)| := le_abs_self _
      _ ≤ ‖inner ℂ (nonlinDiff μ γ y φ) y‖ := Complex.abs_re_le_norm _
      _ ≤ ‖nonlinDiff μ γ y φ‖ * ‖y‖ := norm_inner_le_norm _ _
      _ ≤ (2 * |μ| * (‖y‖ + ‖φ‖) ^ 3 + |γ| * ‖φ‖ ^ 3) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (norm_nonlinDiff_le μ γ y φ) (norm_nonneg y)
  have hsq_nonneg : 0 ≤ ‖y‖ ^ 2 := sq_nonneg ‖y‖
  rw [hdamp]
  linarith

/-! ### `ℓ²` Norm Decay along `dfDNLSSemigroup` and Theorem 3.1 -/

/-- **Lemma 5.1 (`\label{Lemma:asymboundgamma}`, trajectory bound)**: If `0 < δ` and
`(2 / δ) * ‖g‖ ≤ ‖φ₀‖`, then `‖dfDNLSSemigroup γ δ g t φ₀‖ ≤ ‖φ₀‖` for all `t ≥ 0`
(`main.tex` eq. (45)–(46)). -/
theorem norm_dfDNLSSemigroup_le_of_cond {γ δ : ℝ} (hδ : 0 < δ) {g φ₀ : LatticeL2}
    (hcond : (2 / δ) * ‖g‖ ≤ ‖φ₀‖) {t : ℝ} (ht : 0 ≤ t) :
    ‖dfDNLSSemigroup γ δ g t φ₀‖ ≤ ‖φ₀‖ := by
  obtain ⟨φ, hφ0, hφd, hφu⟩ := existsUnique_global_dnlsSolution γ hδ g φ₀
  have hsem : dfDNLSSemigroup γ δ g t φ₀ = φ t :=
    hφu (fun s ↦ dfDNLSSemigroup γ δ g s φ₀) (dfDNLSSemigroup_zero γ δ g φ₀)
      (fun s hs ↦ hasDerivWithinAt_dfDNLSSemigroup hδ g φ₀ hs) t ht
  rw [hsem]
  have hsq := norm_sq_dnls_solution_le hδ hφd ht
  rw [hφ0] at hsq
  have hg_sq : (4 / δ ^ 2) * ‖g‖ ^ 2 ≤ ‖φ₀‖ ^ 2 := by
    have hnonneg : 0 ≤ (2 / δ) * ‖g‖ := by positivity
    have hsq1 : ((2 / δ) * ‖g‖) ^ 2 ≤ ‖φ₀‖ ^ 2 := by nlinarith
    calc
      (4 / δ ^ 2) * ‖g‖ ^ 2 = ((2 / δ) * ‖g‖) ^ 2 := by ring
      _ ≤ ‖φ₀‖ ^ 2 := hsq1
  have h1m : 0 ≤ 1 - Real.exp (-δ * t) := by
    have : Real.exp (-δ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hsq_final : ‖φ t‖ ^ 2 ≤ ‖φ₀‖ ^ 2 := by
    calc
      ‖φ t‖ ^ 2 ≤ ‖φ₀‖ ^ 2 * Real.exp (-δ * t) +
          (4 / δ ^ 2) * ‖g‖ ^ 2 * (1 - Real.exp (-δ * t)) := hsq
      _ ≤ ‖φ₀‖ ^ 2 * Real.exp (-δ * t) + ‖φ₀‖ ^ 2 * (1 - Real.exp (-δ * t)) := by gcongr
      _ = ‖φ₀‖ ^ 2 := by ring
  nlinarith [norm_nonneg (φ t), norm_nonneg φ₀]

/-- Regularized Gronwall step on `[0, tbar]`: if `d/ds ‖y(s)‖² ≤ 2 α ‖y(s)‖² + 2 B ‖y(s)‖` on
`(0, tbar)` with `α > 0`, `B ≥ 0`, then `‖y(t)‖ ≤ (‖y(0)‖ + B * tbar) * Real.exp (α * tbar)`
for all `t ∈ [0, tbar]`. -/
private lemma norm_le_gronwall_of_sq_deriv {α B tbar : ℝ} (hα : 0 < α) (hB : 0 ≤ B)
    (htbar : 0 ≤ tbar) {y : ℝ → LatticeL2}
    (hy_cont : ContinuousOn y (Set.Icc 0 tbar))
    (hy_sq_deriv : ∀ s ∈ Set.Ioo 0 tbar, ∃ d : ℝ,
      HasDerivAt (fun u ↦ ‖y u‖ ^ 2) d s ∧ d ≤ 2 * α * ‖y s‖ ^ 2 + 2 * B * ‖y s‖)
    {t : ℝ} (ht : t ∈ Set.Icc 0 tbar) :
    ‖y t‖ ≤ (‖y 0‖ + B * tbar) * Real.exp (α * tbar) := by
  have heta : ∀ η : ℝ, 0 < η →
      ‖y t‖ ≤ (Real.sqrt (‖y 0‖ ^ 2 + η ^ 2) + B * tbar) * Real.exp (α * tbar) := by
    intro η hη
    let u : ℝ → ℝ := fun s ↦ Real.sqrt (‖y s‖ ^ 2 + η ^ 2)
    let w : ℝ → ℝ := fun s ↦ Real.exp (-α * s) * u s - B * s
    have hu_pos : ∀ s, 0 < u s := fun s ↦ Real.sqrt_pos.mpr (by positivity)
    have hy_le_u : ∀ s, ‖y s‖ ≤ u s := by
      intro s
      calc
        ‖y s‖ = Real.sqrt (‖y s‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (‖y s‖ ^ 2 + η ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
    have hw_cont : ContinuousOn w (Set.Icc 0 tbar) := by
      refine ContinuousOn.sub ?_ (continuousOn_const.mul continuousOn_id)
      refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
      exact Real.continuous_sqrt.comp_continuousOn ((hy_cont.norm.pow 2).add continuousOn_const)
    have hw_deriv : ∀ s ∈ Set.Ioo 0 tbar, ∃ w' : ℝ, HasDerivAt w w' s ∧ w' ≤ 0 := by
      intro s hs
      obtain ⟨d, hd, hd_le⟩ := hy_sq_deriv s hs
      have harg_ne : ‖y s‖ ^ 2 + η ^ 2 ≠ 0 := by positivity
      have hu_d : HasDerivAt u ((1 / (2 * u s)) * d) s := by
        have hsqrt := (Real.hasDerivAt_sqrt harg_ne).comp s (hd.add_const (η ^ 2))
        refine hsqrt.congr_deriv ?_
        dsimp [u]
      have hexp_d : HasDerivAt (fun r ↦ Real.exp (-α * r)) (Real.exp (-α * s) * (-α)) s := by
        simpa only [Function.comp_def, id_eq, mul_one] using
          ((hasDerivAt_id s).const_mul (-α)).exp
      have hB_d : HasDerivAt (fun r : ℝ ↦ B * r) B s := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul B
      have hprod_d := hexp_d.mul hu_d
      refine ⟨(Real.exp (-α * s) * (-α) * u s + Real.exp (-α * s) * ((1 / (2 * u s)) * d)) - B,
        hprod_d.sub hB_d, ?_⟩
      have hus : 0 < u s := hu_pos s
      have hexp_pos : 0 < Real.exp (-α * s) := Real.exp_pos _
      have hexp_le1 : Real.exp (-α * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      have hd_div : (1 / (2 * u s)) * d ≤ α * u s + B := by
        have h1 : d ≤ 2 * u s * (α * u s + B) := by
          have hyu : ‖y s‖ ≤ u s := hy_le_u s
          have hysq : ‖y s‖ ^ 2 ≤ u s ^ 2 := by nlinarith [norm_nonneg (y s)]
          nlinarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (2 * u s))
        calc
          (1 / (2 * u s)) * d ≤ (1 / (2 * u s)) * (2 * u s * (α * u s + B)) := h2
          _ = α * u s + B := by field_simp [hus.ne']
      have hbracket : -α * u s + (1 / (2 * u s)) * d ≤ B := by linarith
      calc
        (Real.exp (-α * s) * (-α) * u s + Real.exp (-α * s) * ((1 / (2 * u s)) * d)) - B
          = Real.exp (-α * s) * (-α * u s + (1 / (2 * u s)) * d) - B := by ring
        _ ≤ Real.exp (-α * s) * B - B := by gcongr
        _ ≤ 1 * B - B := by gcongr
        _ = 0 := by ring
    have hw_diff : DifferentiableOn ℝ w (interior (Set.Icc 0 tbar)) := by
      rw [interior_Icc]
      exact fun s hs ↦ (hw_deriv s hs).choose_spec.1.differentiableAt.differentiableWithinAt
    have hw_nonpos : ∀ s ∈ interior (Set.Icc 0 tbar), deriv w s ≤ 0 := by
      rw [interior_Icc]
      intro s hs
      obtain ⟨w', hw'1, hw'2⟩ := hw_deriv s hs
      rw [hw'1.deriv]
      exact hw'2
    have hw_anti := antitoneOn_of_deriv_nonpos (convex_Icc 0 tbar) hw_cont hw_diff hw_nonpos
      (Set.left_mem_Icc.mpr htbar) ht ht.1
    dsimp [w] at hw_anti
    simp only [mul_zero, Real.exp_zero, one_mul, sub_zero] at hw_anti
    have hmul := mul_le_mul_of_nonneg_left
      (show Real.exp (-α * t) * u t ≤ u 0 + B * t by linarith)
      (Real.exp_pos (α * t)).le
    have hexp_cancel : Real.exp (α * t) * (Real.exp (-α * t) * u t) = u t := by
      rw [← mul_assoc, ← Real.exp_add]
      have : α * t + -α * t = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [hexp_cancel] at hmul
    have hBt : u 0 + B * t ≤ u 0 + B * tbar := by gcongr; exact ht.2
    have hexp_mono : Real.exp (α * t) ≤ Real.exp (α * tbar) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hα.le)
    have hu0_nonneg : 0 ≤ u 0 + B * t := add_nonneg (hu_pos 0).le (mul_nonneg hB ht.1)
    calc
      ‖y t‖ ≤ u t := hy_le_u t
      _ ≤ Real.exp (α * t) * (u 0 + B * t) := hmul
      _ ≤ Real.exp (α * tbar) * (u 0 + B * tbar) :=
          mul_le_mul hexp_mono hBt hu0_nonneg (Real.exp_pos _).le
      _ = (Real.sqrt (‖y 0‖ ^ 2 + η ^ 2) + B * tbar) * Real.exp (α * tbar) := by dsimp [u]; ring
  have hcont_eta : Continuous
      (fun η : ℝ ↦ (Real.sqrt (‖y 0‖ ^ 2 + η ^ 2) + B * tbar) * Real.exp (α * tbar)) := by
    fun_prop
  have htens := hcont_eta.tendsto 0
  have hev : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ‖y t‖ ≤ (Real.sqrt (‖y 0‖ ^ 2 + η ^ 2) + B * tbar) * Real.exp (α * tbar) :=
    eventually_nhdsWithin_of_forall fun η hη ↦ heta η hη
  have hlim := ge_of_tendsto (htens.mono_left nhdsWithin_le_nhds) hev
  simpa [Real.sqrt_sq (norm_nonneg (y 0))] using hlim

/-- **Theorem 3.1 (`\label{Theorem:closeness}`)**: For every `t₀ > 0`, `μ ≥ 0`, `δ > 0`,
`K_φ > 0`, and `C₀ > 0`, there exist `ε₀ > 0` and `C > 0` such that for all `ε ∈ (0, ε₀)`,
`g, ψ₀, φ₀ ∈ ℓ²` satisfying `‖φ₀ - ψ₀‖ ≤ C₀ ε³` and `(2 / δ) ‖g‖ ≤ ‖φ₀‖ ≤ K_φ ε`, the
corresponding dfDNLS and dfAL solutions satisfy `‖φ(t) - ψ(t)‖ ≤ C ε³` for all `t ∈ [0, t₀]`. -/
theorem closeness_l2 (γ : ℝ) {μ δ K_φ C₀ t₀ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ)
    (hK_φ : 0 < K_φ) (hC₀ : 0 < C₀) (ht₀ : 0 < t₀) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ (g ψ₀ φ₀ : LatticeL2),
      ‖φ₀ - ψ₀‖ ≤ C₀ * ε ^ 3 →
      (2 / δ) * ‖g‖ ≤ ‖φ₀‖ ∧ ‖φ₀‖ ≤ K_φ * ε →
      ∀ t ∈ Set.Icc 0 t₀,
        ‖dfDNLSSemigroup γ δ g t φ₀ - dfALSemigroup μ δ g t ψ₀‖ ≤ C * ε ^ 3 := by
  let α : ℝ := |2 - δ| + 1
  have hα : 0 < α := by positivity
  let M₁ : ℝ := 2 * |μ| * (1 + K_φ) ^ 3 + |γ| * K_φ ^ 3 + 1
  have hM₁ : 0 < M₁ := by positivity
  let K_y : ℝ := (C₀ + M₁ * t₀) * Real.exp (α * t₀) + 1
  have hK_y : 0 < K_y := by positivity
  let ε₀ : ℝ := min 1 (1 / Real.sqrt K_y)
  have hε₀ : 0 < ε₀ := lt_min zero_lt_one (one_div_pos.mpr (Real.sqrt_pos.mpr hK_y))
  refine ⟨ε₀, hε₀, K_y, hK_y, ?_⟩
  intro ε hε g ψ₀ φ₀ hdiff0 ⟨hg_cond, hφ0_bound⟩
  have hε_pos : 0 < ε := hε.1
  have hKy_ε2 : K_y * ε ^ 2 ≤ 1 := by
    have h1 : ε ≤ 1 / Real.sqrt K_y := hε.2.le.trans (min_le_right _ _)
    have hsq_rt : 0 < Real.sqrt K_y := Real.sqrt_pos.mpr hK_y
    have h2 : ε * Real.sqrt K_y ≤ 1 := (le_div_iff₀ hsq_rt).mp h1
    have h3 : (ε * Real.sqrt K_y) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, Real.sq_sqrt hK_y.le] at h3
    linarith
  let y : ℝ → LatticeL2 := fun s ↦ dfALSemigroup μ δ g s ψ₀ - dfDNLSSemigroup γ δ g s φ₀
  have hy_cont : ContinuousOn y (Set.Ici 0) := by
    refine ContinuousOn.sub ?_ ?_
    · intro s hs
      exact (hasDerivWithinAt_dfALSemigroup hμ hδ g ψ₀ hs).continuousWithinAt
    · intro s hs
      exact (hasDerivWithinAt_dfDNLSSemigroup (γ := γ) hδ g φ₀ hs).continuousWithinAt
  have hy0 : ‖y 0‖ ≤ C₀ * ε ^ 3 := by
    dsimp [y]
    rw [dfALSemigroup_zero, dfDNLSSemigroup_zero, ← norm_neg, neg_sub]
    exact hdiff0
  have hC0_le_Ky : C₀ ≤ K_y := by
    have hexp1 : 1 ≤ Real.exp (α * t₀) := Real.one_le_exp (by positivity)
    have hM1t0 : 0 ≤ M₁ * t₀ := by positivity
    dsimp [K_y]
    nlinarith
  let S : Set ℝ := {tbar ∈ Set.Icc 0 t₀ | ∀ s ∈ Set.Icc 0 tbar, ‖y s‖ ≤ K_y * ε ^ 3}
  have hS_ne : S.Nonempty := by
    refine ⟨0, ⟨le_rfl, ht₀.le⟩, fun s hs ↦ ?_⟩
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    subst hs0
    exact hy0.trans (mul_le_mul_of_nonneg_right hC0_le_Ky (by positivity))
  have hS_closed : IsClosed S := by
    refine IsSeqClosed.isClosed fun u tbar hu htend ↦ ?_
    have hu_icc : ∀ n : ℕ, u n ∈ Set.Icc 0 t₀ := fun n ↦ (hu n).1
    have htbar_icc : tbar ∈ Set.Icc 0 t₀ := isClosed_Icc.mem_of_tendsto htend
      (Filter.Eventually.of_forall hu_icc)
    refine ⟨htbar_icc, fun s hs ↦ ?_⟩
    rcases eq_or_lt_of_le hs.2 with hst | hlt
    · rw [hst]
      have hyn_le : ∀ n : ℕ, ‖y (u n)‖ ≤ K_y * ε ^ 3 := fun n ↦
        (hu n).2 (u n) ⟨(hu n).1.1, le_rfl⟩
      have hc : ContinuousWithinAt (fun r ↦ ‖y r‖) (Set.Ici 0) tbar :=
        (hy_cont tbar htbar_icc.1).norm
      have heq : Filter.Tendsto (fun n : ℕ ↦ ‖y (u n)‖) Filter.atTop (nhds ‖y tbar‖) :=
        hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
          (Filter.Eventually.of_forall fun n ↦ (hu n).1.1))
      exact le_of_tendsto heq (Filter.Eventually.of_forall hyn_le)
    · have hev_lt : ∀ᶠ n : ℕ in Filter.atTop, s < u n :=
        (tendsto_order.mp htend).1 s hlt
      obtain ⟨n, hn⟩ := hev_lt.exists
      exact (hu n).2 s ⟨hs.1, hn.le⟩
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ h ↦ h.1)
  obtain ⟨tbar, htbar_mem, htbar_max⟩ := hS_comp.exists_isMaxOn hS_ne continuousOn_id
  have hgronwall_tbar : ∀ t ∈ Set.Icc 0 tbar,
      ‖y t‖ ≤ (C₀ + M₁ * t₀) * Real.exp (α * t₀) * ε ^ 3 := by
    intro t ht
    have hsq_deriv : ∀ s ∈ Set.Ioo 0 tbar, ∃ d : ℝ,
        HasDerivAt (fun u ↦ ‖y u‖ ^ 2) d s ∧
          d ≤ 2 * α * ‖y s‖ ^ 2 + 2 * (M₁ * ε ^ 3) * ‖y s‖ := by
      intro s hs
      have hd_al := hasDerivAt_dfALSemigroup_of_pos hμ hδ g ψ₀ hs.1
      have hd_dnls := hasDerivAt_dfDNLSSemigroup_of_pos (γ := γ) hδ g φ₀ hs.1
      have hd_y : HasDerivAt y
          (alField μ δ g (dfALSemigroup μ δ g s ψ₀) -
            dnlsField γ δ g (dfDNLSSemigroup γ δ g s φ₀)) s :=
        hd_al.sub hd_dnls
      have hdecomp : dfALSemigroup μ δ g s ψ₀ = y s + dfDNLSSemigroup γ δ g s φ₀ := by
        dsimp [y]
        abel
      rw [hdecomp] at hd_y
      refine ⟨2 * RCLike.re (inner ℂ
          (alField μ δ g (y s + dfDNLSSemigroup γ δ g s φ₀) -
            dnlsField γ δ g (dfDNLSSemigroup γ δ g s φ₀)) (y s)),
        hasDerivAt_norm_sq_of_hasDerivAt
          (φ' := fun r ↦ alField μ δ g (y r + dfDNLSSemigroup γ δ g r φ₀) -
            dnlsField γ δ g (dfDNLSSemigroup γ δ g r φ₀)) hd_y, ?_⟩
      have hre := re_inner_alField_sub_dnlsField_le μ γ δ g (y s) (dfDNLSSemigroup γ δ g s φ₀)
      have hys_le : ‖y s‖ ≤ ε := by
        calc
          ‖y s‖ ≤ K_y * ε ^ 3 := htbar_mem.2 s ⟨hs.1.le, hs.2.le⟩
          _ = (K_y * ε ^ 2) * ε := by ring
          _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hKy_ε2 hε_pos.le
          _ = ε := one_mul ε
      have hφs_le : ‖dfDNLSSemigroup γ δ g s φ₀‖ ≤ K_φ * ε :=
        (norm_dfDNLSSemigroup_le_of_cond hδ hg_cond hs.1.le).trans hφ0_bound
      have hsum_le : ‖y s‖ + ‖dfDNLSSemigroup γ δ g s φ₀‖ ≤ (1 + K_φ) * ε := by linarith
      have hnonlin_le :
          2 * |μ| * (‖y s‖ + ‖dfDNLSSemigroup γ δ g s φ₀‖) ^ 3 +
            |γ| * ‖dfDNLSSemigroup γ δ g s φ₀‖ ^ 3 ≤ M₁ * ε ^ 3 := by
        have h1 : (‖y s‖ + ‖dfDNLSSemigroup γ δ g s φ₀‖) ^ 3 ≤ ((1 + K_φ) * ε) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hsum_le 3
        have h2 : ‖dfDNLSSemigroup γ δ g s φ₀‖ ^ 3 ≤ (K_φ * ε) ^ 3 :=
          pow_le_pow_left₀ (norm_nonneg _) hφs_le 3
        calc
          2 * |μ| * (‖y s‖ + ‖dfDNLSSemigroup γ δ g s φ₀‖) ^ 3 +
              |γ| * ‖dfDNLSSemigroup γ δ g s φ₀‖ ^ 3
            ≤ 2 * |μ| * ((1 + K_φ) * ε) ^ 3 + |γ| * (K_φ * ε) ^ 3 := by gcongr
          _ = (2 * |μ| * (1 + K_φ) ^ 3 + |γ| * K_φ ^ 3) * ε ^ 3 := by ring
          _ ≤ M₁ * ε ^ 3 := by
              dsimp [M₁]
              nlinarith [pow_pos hε_pos 3]
      have h2d_le : 2 - δ ≤ α := (le_abs_self (2 - δ)).trans (by dsimp [α]; linarith)
      have hysq : 0 ≤ ‖y s‖ ^ 2 := sq_nonneg _
      have hy_nonneg : 0 ≤ ‖y s‖ := norm_nonneg _
      nlinarith
    have hg := norm_le_gronwall_of_sq_deriv hα (by positivity : 0 ≤ M₁ * ε ^ 3) htbar_mem.1.1
      (hy_cont.mono (Set.Icc_subset_Ici_self)) hsq_deriv ht
    have htbar_le : (‖y 0‖ + M₁ * ε ^ 3 * tbar) * Real.exp (α * tbar) ≤
        (C₀ + M₁ * t₀) * Real.exp (α * t₀) * ε ^ 3 := by
      have h1 : ‖y 0‖ + M₁ * ε ^ 3 * tbar ≤ (C₀ + M₁ * t₀) * ε ^ 3 := by
        have : M₁ * ε ^ 3 * tbar ≤ M₁ * ε ^ 3 * t₀ := by
          gcongr
          exact htbar_mem.1.2
        linarith
      have h2 : Real.exp (α * tbar) ≤ Real.exp (α * t₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htbar_mem.1.2 hα.le)
      calc
        (‖y 0‖ + M₁ * ε ^ 3 * tbar) * Real.exp (α * tbar)
          ≤ ((C₀ + M₁ * t₀) * ε ^ 3) * Real.exp (α * t₀) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ = (C₀ + M₁ * t₀) * Real.exp (α * t₀) * ε ^ 3 := by ring
    exact hg.trans htbar_le
  have htbar_eq : tbar = t₀ := by
    by_contra hne
    have htbar_lt : tbar < t₀ := lt_of_le_of_ne htbar_mem.1.2 hne
    have hstrict : ‖y tbar‖ < K_y * ε ^ 3 := by
      have h1 := hgronwall_tbar tbar ⟨htbar_mem.1.1, le_rfl⟩
      dsimp [K_y]
      have hε3 : 0 < ε ^ 3 := pow_pos hε_pos 3
      nlinarith
    have hcont_norm : ContinuousWithinAt (fun s ↦ ‖y s‖) (Set.Ici 0) tbar :=
      (hy_cont tbar htbar_mem.1.1).norm
    have hball_mem : {s | ‖y s‖ < K_y * ε ^ 3} ∈ nhdsWithin tbar (Set.Ici 0) :=
      hcont_norm.eventually (Iio_mem_nhds hstrict)
    rw [Metric.mem_nhdsWithin_iff] at hball_mem
    obtain ⟨r, hr_pos, hr_sub⟩ := hball_mem
    let t₁ : ℝ := min t₀ (tbar + r / 2)
    have htbar_lt_t₁ : tbar < t₁ := lt_min htbar_lt (by linarith)
    have ht₁_mem : t₁ ∈ S := by
      refine ⟨⟨htbar_mem.1.1.trans htbar_lt_t₁.le, min_le_left _ _⟩, fun s hs ↦ ?_⟩
      rcases le_or_gt s tbar with hle | hgt
      · exact htbar_mem.2 s ⟨hs.1, hle⟩
      · have hs_dist : dist s tbar < r := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
          have : s ≤ tbar + r / 2 := hs.2.trans (min_le_right _ _)
          linarith
        exact (hr_sub ⟨hs_dist, hs.1⟩).le
    exact not_lt_of_ge (htbar_max ht₁_mem) htbar_lt_t₁
  intro t ht
  have ht' : t ∈ Set.Icc 0 tbar := htbar_eq ▸ ht
  have hy_t := htbar_mem.2 t ht'
  calc
    ‖dfDNLSSemigroup γ δ g t φ₀ - dfALSemigroup μ δ g t ψ₀‖
      = ‖-y t‖ := by dsimp [y]; rw [neg_sub]
    _ = ‖y t‖ := norm_neg _
    _ ≤ K_y * ε ^ 3 := hy_t

/-! ### `ℓ¹` and `ℓ∞` Norms and Theorem 3.2 -/

/-- The `ℓ¹(ℤ; ℂ)` norm `‖y‖_{ℓ¹} = ∑' n : ℤ, ‖y n‖` (totalized to `0` if not summable). -/
@[expose] noncomputable def l1Norm (y : LatticeL2) : ℝ :=
  ∑' n : ℤ, ‖y n‖

/-- The `ℓ∞(ℤ; ℂ)` norm `‖y‖_{ℓ∞} = ⨆ n : ℤ, ‖y n‖`. -/
@[expose] noncomputable def lInfNorm (y : LatticeL2) : ℝ :=
  ⨆ n : ℤ, ‖y n‖

theorem l1Norm_nonneg (y : LatticeL2) : 0 ≤ l1Norm y :=
  tsum_nonneg fun _ ↦ norm_nonneg _

theorem lInfNorm_nonneg (y : LatticeL2) : 0 ≤ lInfNorm y :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

theorem bddAbove_norm_apply (y : LatticeL2) : BddAbove (Set.range fun n : ℤ ↦ ‖y n‖) :=
  ⟨‖y‖, by rintro _ ⟨n, rfl⟩; exact norm_apply_le y n⟩

@[simp]
theorem norm_apply_le_lInfNorm (y : LatticeL2) (n : ℤ) : ‖y n‖ ≤ lInfNorm y :=
  le_ciSup (bddAbove_norm_apply y) n

theorem lInfNorm_le_of_forall_le {y : LatticeL2} {B : ℝ} (h : ∀ n : ℤ, ‖y n‖ ≤ B) :
    lInfNorm y ≤ B :=
  ciSup_le h

@[simp]
theorem lInfNorm_le_norm (y : LatticeL2) : lInfNorm y ≤ ‖y‖ :=
  lInfNorm_le_of_forall_le (norm_apply_le y)

@[simp]
theorem l1Norm_neg (y : LatticeL2) : l1Norm (-y) = l1Norm y := by
  simp [l1Norm]

@[simp]
theorem lInfNorm_neg (y : LatticeL2) : lInfNorm (-y) = lInfNorm y := by
  simp [lInfNorm]

/-- Every `x : LatticeL2` with `‖x‖ ≤ l1Norm x` has `ℓ¹`-summable coordinates. -/
theorem summable_norm_of_norm_le_l1Norm {x : LatticeL2} (hx : ‖x‖ ≤ l1Norm x) :
    Summable (fun n : ℤ ↦ ‖x n‖) := by
  by_cases hs : Summable (fun n : ℤ ↦ ‖x n‖)
  · exact hs
  · have hl1 : l1Norm x = 0 := tsum_eq_zero_of_not_summable hs
    have hx0 : x = 0 := norm_le_zero_iff.mp (hx.trans_eq hl1)
    subst hx0
    simp

private lemma norm_nonlinDiff_apply_le (μ γ : ℝ) (y φ : LatticeL2) (n : ℤ) :
    ‖nonlinDiff μ γ y φ n‖ ≤
      2 * |μ| * ‖y + φ‖ * ‖(y + φ) n‖ ^ 2 + |γ| * ‖φ‖ * ‖φ n‖ ^ 2 := by
  let θ := y + φ
  simp only [nonlinDiff_apply]
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  calc
    ‖(μ : ℂ) * ((‖θ n‖ ^ 2 : ℝ) : ℂ) * (θ (n + 1) + θ (n - 1)) -
        (γ : ℂ) * ((‖φ n‖ ^ 2 : ℝ) : ℂ) * φ n‖
      ≤ ‖(μ : ℂ) * ((‖θ n‖ ^ 2 : ℝ) : ℂ) * (θ (n + 1) + θ (n - 1))‖ +
          ‖(γ : ℂ) * ((‖φ n‖ ^ 2 : ℝ) : ℂ) * φ n‖ := norm_sub_le _ _
    _ = |μ| * ‖θ n‖ ^ 2 * ‖θ (n + 1) + θ (n - 1)‖ + |γ| * ‖φ n‖ ^ 2 * ‖φ n‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖θ n‖)),
          abs_of_nonneg (sq_nonneg (‖φ n‖))]
    _ ≤ |μ| * ‖θ n‖ ^ 2 * (2 * ‖θ‖) + |γ| * ‖φ n‖ ^ 2 * ‖φ‖ := by
        have hnb : ‖θ (n + 1) + θ (n - 1)‖ ≤ 2 * ‖θ‖ := by
          calc
            ‖θ (n + 1) + θ (n - 1)‖ ≤ ‖θ (n + 1)‖ + ‖θ (n - 1)‖ := norm_add_le _ _
            _ ≤ ‖θ‖ + ‖θ‖ := add_le_add (norm_apply_le θ _) (norm_apply_le θ _)
            _ = 2 * ‖θ‖ := by ring
        have hφn : ‖φ n‖ ≤ ‖φ‖ := norm_apply_le φ n
        gcongr
    _ = 2 * |μ| * ‖θ‖ * ‖θ n‖ ^ 2 + |γ| * ‖φ‖ * ‖φ n‖ ^ 2 := by ring

/-- Summability of coordinate norms for `nonlinDiff μ γ y φ`. -/
theorem summable_norm_nonlinDiff (μ γ : ℝ) (y φ : LatticeL2) :
    Summable (fun n : ℤ ↦ ‖nonlinDiff μ γ y φ n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_nonlinDiff_apply_le μ γ y φ)
    (((summable_norm_sq (y + φ)).mul_left (2 * |μ| * ‖y + φ‖)).add
      ((summable_norm_sq φ).mul_left (|γ| * ‖φ‖)))

/-- `ℓ¹` norm bound on `nonlinDiff μ γ y φ`. -/
theorem l1Norm_nonlinDiff_le (μ γ : ℝ) (y φ : LatticeL2) :
    l1Norm (nonlinDiff μ γ y φ) ≤ 2 * |μ| * (‖y‖ + ‖φ‖) ^ 3 + |γ| * ‖φ‖ ^ 3 := by
  let θ := y + φ
  have h1 : Summable (fun n : ℤ ↦ 2 * |μ| * ‖θ‖ * ‖θ n‖ ^ 2) :=
    (summable_norm_sq θ).mul_left (2 * |μ| * ‖θ‖)
  have h2 : Summable (fun n : ℤ ↦ |γ| * ‖φ‖ * ‖φ n‖ ^ 2) :=
    (summable_norm_sq φ).mul_left (|γ| * ‖φ‖)
  have hsum := (summable_norm_nonlinDiff μ γ y φ).tsum_le_tsum
    (norm_nonlinDiff_apply_le μ γ y φ) (h1.add h2)
  rw [Summable.tsum_add h1 h2, tsum_mul_left, tsum_mul_left] at hsum
  have hθ_sq : ‖θ‖ ^ 2 = ∑' n : ℤ, ‖θ n‖ ^ 2 := norm_sq_eq_tsum θ
  have hφ_sq : ‖φ‖ ^ 2 = ∑' n : ℤ, ‖φ n‖ ^ 2 := norm_sq_eq_tsum φ
  have hcub : ‖θ‖ ^ 3 ≤ (‖y‖ + ‖φ‖) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le y φ) 3
  have hbase : l1Norm (nonlinDiff μ γ y φ) ≤ 2 * |μ| * ‖θ‖ ^ 3 + |γ| * ‖φ‖ ^ 3 := by
    rw [← hθ_sq, ← hφ_sq] at hsum
    dsimp [l1Norm]
    nlinarith [abs_nonneg μ, abs_nonneg γ, norm_nonneg θ, norm_nonneg φ]
  exact hbase.trans (by gcongr)

private noncomputable def fourierTrunc (M : ℕ) (x : LatticeL2) (q : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), x m * Complex.exp (-Complex.I * (q : ℂ) * (m : ℂ))

private noncomputable def fourierBoundary (M : ℕ) (x : LatticeL2) (q : ℝ) : ℂ :=
  -Complex.I *
    (Complex.exp (Complex.I * (q : ℂ)) *
        (x ((M : ℤ) + 1) * Complex.exp (-Complex.I * (q : ℂ) * (((M : ℤ) + 1 : ℤ) : ℂ)) -
         x (-(M : ℤ)) * Complex.exp (Complex.I * (q : ℂ) * ((M : ℤ) : ℂ))) +
     Complex.exp (-Complex.I * (q : ℂ)) *
        (x (-(M : ℤ) - 1) * Complex.exp (Complex.I * (q : ℂ) * (((M : ℤ) + 1 : ℤ) : ℂ)) -
         x (M : ℤ) * Complex.exp (-Complex.I * (q : ℂ) * ((M : ℤ) : ℂ))))

private lemma continuousOn_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {D : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) D) :
    ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ q in a..b, (∑ i ∈ s, f i q) = ∑ i ∈ s, ∫ q in a..b, f i q := by
  classical
  have hint_sum : ∀ t : Finset ι,
      (∀ i ∈ t, IntervalIntegrable (f i) MeasureTheory.volume a b) →
      IntervalIntegrable (fun q ↦ ∑ i ∈ t, f i q) MeasureTheory.volume a b := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert y t hy iht =>
      intro hft
      simp_rw [Finset.sum_insert hy]
      exact (hft y (Finset.mem_insert_self y t)).add
        (iht fun i hi ↦ hft i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
      (hint_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_exp_I_mul_int (k : ℤ) :
    ∫ q in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (q : ℂ) * (k : ℂ)) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp [intervalIntegral.integral_const, sub_neg_eq_add, two_mul]
  · let c : ℂ := Complex.I * (k : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun q ↦ Complex.exp (c * (q : ℂ)) / c
    have hF : ∀ q : ℝ, HasDerivAt F (Complex.exp (Complex.I * (q : ℂ) * (k : ℂ))) q := by
      intro q
      have h1 : HasDerivAt (fun r : ℝ ↦ c * (r : ℂ)) (c * 1) q :=
        ((hasDerivAt_id q).ofReal_comp).const_mul c
      have h2 := (Complex.hasDerivAt_exp (c * (q : ℂ))).comp q h1
      have h3 := h2.div_const c
      refine h3.congr_deriv ?_
      have harg : c * (q : ℂ) = Complex.I * (q : ℂ) * (k : ℂ) := by dsimp [c]; ring
      rw [harg]
      field_simp [hc]
    have hint : IntervalIntegrable (fun q : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (k : ℂ)))
        MeasureTheory.volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous fun q : ℝ ↦
        Complex.exp (Complex.I * (q : ℂ) * (k : ℂ))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ ↦ hF q) hint]
    have hper : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : c * (Real.pi : ℂ) =
          c * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [c]
        push_cast
        ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    dsimp [F]
    rw [hper, sub_self]

private lemma fourierTrunc_reconstruct {M : ℕ} {n : ℤ}
    (hn : n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)) (x : LatticeL2) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ q in (-Real.pi)..Real.pi,
        fourierTrunc M x q * Complex.exp (Complex.I * (q : ℂ) * (n : ℂ)) = x n := by
  let F := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hrew :
      (fun q : ℝ ↦ fourierTrunc M x q * Complex.exp (Complex.I * (q : ℂ) * (n : ℂ))) =
        fun q : ℝ ↦ ∑ m ∈ F, x m * Complex.exp (Complex.I * (q : ℂ) * ((n - m : ℤ) : ℂ)) := by
    ext q
    dsimp [fourierTrunc, F]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hrew, integral_finset_sum_complex]
  · simp_rw [intervalIntegral.integral_const_mul, integral_exp_I_mul_int]
    have hsum :
        (∑ m ∈ F, x m * if n - m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) =
          x n * ((2 * Real.pi : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hmn
        have : n - m ≠ 0 := sub_ne_zero.mpr hmn.symm
        simp [this]
      · intro hn_not
        exact False.elim (hn_not hn)
    rw [hsum]
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    push_cast
    field_simp [hpi]
  · intro m _
    exact (by fun_prop : Continuous fun q : ℝ ↦
      x m * Complex.exp (Complex.I * (q : ℂ) * ((n - m : ℤ) : ℂ))).intervalIntegrable _ _

private lemma fourierTrunc_neighborSum (M : ℕ) (x : LatticeL2) (q : ℝ) :
    fourierTrunc M (neighborSum x) q =
      2 * (Real.cos q : ℂ) * fourierTrunc M x q +
        (Complex.exp (Complex.I * (q : ℂ)) *
            (x ((M : ℤ) + 1) * Complex.exp (-Complex.I * (q : ℂ) * (((M : ℤ) + 1 : ℤ) : ℂ)) -
             x (-(M : ℤ)) * Complex.exp (Complex.I * (q : ℂ) * ((M : ℤ) : ℂ))) +
         Complex.exp (-Complex.I * (q : ℂ)) *
            (x (-(M : ℤ) - 1) * Complex.exp (Complex.I * (q : ℂ) * (((M : ℤ) + 1 : ℤ) : ℂ)) -
             x (M : ℤ) * Complex.exp (-Complex.I * (q : ℂ) * ((M : ℤ) : ℂ)))) := by
  have hcos : 2 * (Real.cos q : ℂ) =
      Complex.exp (Complex.I * (q : ℂ)) + Complex.exp (-Complex.I * (q : ℂ)) := by
    have h := Complex.two_cos (q : ℂ)
    rw [← Complex.ofReal_cos] at h
    calc
      2 * (Real.cos q : ℂ) =
          Complex.exp ((q : ℂ) * Complex.I) + Complex.exp (-(q : ℂ) * Complex.I) := h
      _ = Complex.exp (Complex.I * (q : ℂ)) + Complex.exp (-Complex.I * (q : ℂ)) := by
          congr 2 <;> ring
  dsimp [fourierTrunc]
  induction M with
  | zero =>
    have hIcc0 : Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) = {0} := by decide
    rw [hIcc0, Finset.sum_singleton, Finset.sum_singleton]
    have h0z : ((0 : ℕ) : ℤ) = 0 := rfl
    rw [h0z]
    simp only [zero_add, neg_zero, zero_sub, Int.cast_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [hcos]
    have h1 : Complex.exp (Complex.I * (q : ℂ)) *
        Complex.exp (-Complex.I * (q : ℂ) * ((1 : ℤ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have : Complex.I * (q : ℂ) + -Complex.I * (q : ℂ) * ((1 : ℤ) : ℂ) = 0 := by
        push_cast; ring
      rw [this, Complex.exp_zero]
    have h2 : Complex.exp (-Complex.I * (q : ℂ)) *
        Complex.exp (Complex.I * (q : ℂ) * ((1 : ℤ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have : -Complex.I * (q : ℂ) + Complex.I * (q : ℂ) * ((1 : ℤ) : ℂ) = 0 := by
        push_cast; ring
      rw [this, Complex.exp_zero]
    calc
      x 1 + x (-1)
        = (Complex.exp (Complex.I * (q : ℂ)) *
              Complex.exp (-Complex.I * (q : ℂ) * ((1 : ℤ) : ℂ))) * x 1 +
            (Complex.exp (-Complex.I * (q : ℂ)) *
              Complex.exp (Complex.I * (q : ℂ) * ((1 : ℤ) : ℂ))) * x (-1) := by
          rw [h1, h2, one_mul, one_mul]
      _ = (Complex.exp (Complex.I * (q : ℂ)) + Complex.exp (-Complex.I * (q : ℂ))) * x 0 +
            (Complex.exp (Complex.I * (q : ℂ)) *
                (x 1 * Complex.exp (-Complex.I * (q : ℂ) * ((1 : ℤ) : ℂ)) - x 0 * 1) +
             Complex.exp (-Complex.I * (q : ℂ)) *
                (x (-1) * Complex.exp (Complex.I * (q : ℂ) * ((1 : ℤ) : ℂ)) - x 0 * 1)) := by
          ring
      _ = (Complex.exp (Complex.I * (q : ℂ)) + Complex.exp (-Complex.I * (q : ℂ))) * x 0 +
            (Complex.exp (Complex.I * (q : ℂ)) *
                (x 1 * Complex.exp (-Complex.I * (q : ℂ) * ((1 : ℤ) : ℂ)) - x 0) +
             Complex.exp (-Complex.I * (q : ℂ)) *
                (x (-1) * Complex.exp (Complex.I * (q : ℂ) * ((1 : ℤ) : ℂ)) - x 0)) := by
          simp only [mul_one]
  | succ M ih =>
    have hIcc : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert (-((M + 1 : ℕ) : ℤ))
          (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem1 : ((M + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    have hmem2 : -((M + 1 : ℕ) : ℤ) ∉
        insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) (M : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hsplit : ∀ f : ℤ → ℂ,
        ∑ m ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ), f m =
          f (-((M + 1 : ℕ) : ℤ)) + f ((M + 1 : ℕ) : ℤ) +
            ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f m := by
      intro f
      rw [hIcc, Finset.sum_insert hmem2, Finset.sum_insert hmem1]
      ring
    rw [hsplit (fun m ↦ (x (m + 1) + x (m - 1)) * Complex.exp (-Complex.I * (q : ℂ) * (m : ℂ))),
      hsplit (fun m ↦ x m * Complex.exp (-Complex.I * (q : ℂ) * (m : ℂ))), ih]
    have hidx1 : -((M + 1 : ℕ) : ℤ) + 1 = -(M : ℤ) := by omega
    have hidx2 : -((M + 1 : ℕ) : ℤ) - 1 = -(M : ℤ) - 2 := by omega
    have hidx4 : -((M + 1 : ℕ) : ℤ) = -(M : ℤ) - 1 := by omega
    have hidx5 : ((M + 1 : ℕ) : ℤ) + 1 = (M : ℤ) + 2 := by omega
    have hidx6 : ((M + 1 : ℕ) : ℤ) - 1 = (M : ℤ) := by omega
    have hidx7 : ((M + 1 : ℕ) : ℤ) = (M : ℤ) + 1 := by omega
    rw [hidx1, hidx2, hidx4, hidx5, hidx6, hidx7, hcos]
    set S : ℂ := ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      x m * Complex.exp (-Complex.I * (q : ℂ) * (m : ℂ))
    set E : ℂ := Complex.exp (Complex.I * (q : ℂ))
    set Z : ℂ := Complex.exp (Complex.I * (q : ℂ) * ((M : ℤ) : ℂ))
    have hE_ne : E ≠ 0 := Complex.exp_ne_zero _
    have hZ_ne : Z ≠ 0 := Complex.exp_ne_zero _
    have he1 : Complex.exp (-Complex.I * (q : ℂ)) = E⁻¹ := by
      rw [show -Complex.I * (q : ℂ) = -(Complex.I * (q : ℂ)) by ring, Complex.exp_neg]
    have he2 : Complex.exp (-Complex.I * (q : ℂ) * ((M : ℤ) : ℂ)) = Z⁻¹ := by
      rw [show -Complex.I * (q : ℂ) * ((M : ℤ) : ℂ) =
        -(Complex.I * (q : ℂ) * ((M : ℤ) : ℂ)) by ring, Complex.exp_neg]
    have he3 : Complex.exp (-Complex.I * (q : ℂ) * ((-(M : ℤ) - 1 : ℤ) : ℂ)) = Z * E := by
      rw [show -Complex.I * (q : ℂ) * ((-(M : ℤ) - 1 : ℤ) : ℂ) =
        Complex.I * (q : ℂ) * ((M : ℤ) : ℂ) + Complex.I * (q : ℂ) by push_cast; ring,
        Complex.exp_add]
    have he4 : Complex.exp (-Complex.I * (q : ℂ) * (((M : ℤ) + 1 : ℤ) : ℂ)) = (Z * E)⁻¹ := by
      rw [show -Complex.I * (q : ℂ) * (((M : ℤ) + 1 : ℤ) : ℂ) =
        -(Complex.I * (q : ℂ) * ((M : ℤ) : ℂ) + Complex.I * (q : ℂ)) by push_cast; ring,
        Complex.exp_neg, Complex.exp_add]
    have he5 : Complex.exp (Complex.I * (q : ℂ) * (((M : ℤ) + 1 : ℤ) : ℂ)) = Z * E := by
      rw [show Complex.I * (q : ℂ) * (((M : ℤ) + 1 : ℤ) : ℂ) =
        Complex.I * (q : ℂ) * ((M : ℤ) : ℂ) + Complex.I * (q : ℂ) by push_cast; ring,
        Complex.exp_add]
    have he6 : Complex.exp (-Complex.I * (q : ℂ) * (((M : ℤ) + 2 : ℤ) : ℂ)) = (Z * E * E)⁻¹ := by
      rw [show -Complex.I * (q : ℂ) * (((M : ℤ) + 2 : ℤ) : ℂ) =
        -(Complex.I * (q : ℂ) * ((M : ℤ) : ℂ) + Complex.I * (q : ℂ) + Complex.I * (q : ℂ))
        by push_cast; ring, Complex.exp_neg, Complex.exp_add, Complex.exp_add]
    have he7 : Complex.exp (Complex.I * (q : ℂ) * (((M : ℤ) + 2 : ℤ) : ℂ)) = Z * E * E := by
      rw [show Complex.I * (q : ℂ) * (((M : ℤ) + 2 : ℤ) : ℂ) =
        Complex.I * (q : ℂ) * ((M : ℤ) : ℂ) + Complex.I * (q : ℂ) + Complex.I * (q : ℂ)
        by push_cast; ring, Complex.exp_add, Complex.exp_add]
    rw [he1, he2, he3, he4, he5, he6, he7]
    field_simp [hE_ne, hZ_ne]
    ring

private lemma norm_fourierTrunc_le_of_summable (M : ℕ) {x : LatticeL2}
    (hx : Summable (fun m : ℤ ↦ ‖x m‖)) (q : ℝ) :
    ‖fourierTrunc M x q‖ ≤ l1Norm x := by
  dsimp [fourierTrunc, l1Norm]
  calc
    ‖∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        x m * Complex.exp (-Complex.I * (q : ℂ) * (m : ℂ))‖
      ≤ ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ‖x m * Complex.exp (-Complex.I * (q : ℂ) * (m : ℂ))‖ := norm_sum_le _ _
    _ = ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖x m‖ := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have harg : -Complex.I * (q : ℂ) * (m : ℂ) = (((-q * (m : ℝ) : ℝ) : ℂ)) * Complex.I := by
          push_cast; ring
        rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    _ ≤ ∑' m : ℤ, ‖x m‖ := hx.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)

private lemma norm_fourierBoundary_le (M : ℕ) (x : LatticeL2) (q : ℝ) :
    ‖fourierBoundary M x q‖ ≤
      ‖x ((M : ℤ) + 1)‖ + ‖x (-(M : ℤ))‖ + ‖x (-(M : ℤ) - 1)‖ + ‖x (M : ℤ)‖ := by
  have hexp1 : ‖Complex.exp (Complex.I * (q : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hexp2 : ‖Complex.exp (-Complex.I * (q : ℂ))‖ = 1 := by
    have : -Complex.I * (q : ℂ) = (((-q : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hexp3 : ‖Complex.exp (-Complex.I * (q : ℂ) * (((M : ℤ) + 1 : ℤ) : ℂ))‖ = 1 := by
    have : -Complex.I * (q : ℂ) * (((M : ℤ) + 1 : ℤ) : ℂ) =
        (((-q * (((M : ℤ) + 1 : ℤ) : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hexp4 : ‖Complex.exp (Complex.I * (q : ℂ) * ((M : ℤ) : ℂ))‖ = 1 := by
    have : Complex.I * (q : ℂ) * ((M : ℤ) : ℂ) =
        (((q * ((M : ℤ) : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hexp5 : ‖Complex.exp (Complex.I * (q : ℂ) * (((M : ℤ) + 1 : ℤ) : ℂ))‖ = 1 := by
    have : Complex.I * (q : ℂ) * (((M : ℤ) + 1 : ℤ) : ℂ) =
        (((q * (((M : ℤ) + 1 : ℤ) : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hexp6 : ‖Complex.exp (-Complex.I * (q : ℂ) * ((M : ℤ) : ℂ))‖ = 1 := by
    have : -Complex.I * (q : ℂ) * ((M : ℤ) : ℂ) =
        (((-q * ((M : ℤ) : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  dsimp [fourierBoundary]
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  calc
    ‖Complex.exp (Complex.I * (q : ℂ)) *
          (x ((M : ℤ) + 1) * Complex.exp (-Complex.I * (q : ℂ) * (((M : ℤ) + 1 : ℤ) : ℂ)) -
           x (-(M : ℤ)) * Complex.exp (Complex.I * (q : ℂ) * ((M : ℤ) : ℂ))) +
       Complex.exp (-Complex.I * (q : ℂ)) *
          (x (-(M : ℤ) - 1) * Complex.exp (Complex.I * (q : ℂ) * (((M : ℤ) + 1 : ℤ) : ℂ)) -
           x (M : ℤ) * Complex.exp (-Complex.I * (q : ℂ) * ((M : ℤ) : ℂ)))‖
      ≤ ‖Complex.exp (Complex.I * (q : ℂ)) *
            (x ((M : ℤ) + 1) * Complex.exp (-Complex.I * (q : ℂ) * (((M : ℤ) + 1 : ℤ) : ℂ)) -
             x (-(M : ℤ)) * Complex.exp (Complex.I * (q : ℂ) * ((M : ℤ) : ℂ)))‖ +
          ‖Complex.exp (-Complex.I * (q : ℂ)) *
            (x (-(M : ℤ) - 1) * Complex.exp (Complex.I * (q : ℂ) * (((M : ℤ) + 1 : ℤ) : ℂ)) -
             x (M : ℤ) * Complex.exp (-Complex.I * (q : ℂ) * ((M : ℤ) : ℂ)))‖ := norm_add_le _ _
    _ ≤ (‖x ((M : ℤ) + 1)‖ + ‖x (-(M : ℤ))‖) + (‖x (-(M : ℤ) - 1)‖ + ‖x (M : ℤ)‖) := by
        rw [norm_mul, norm_mul, hexp1, hexp2, one_mul, one_mul]
        refine add_le_add ?_ ?_
        · calc
            ‖x ((M : ℤ) + 1) * Complex.exp (-Complex.I * (q : ℂ) * (((M : ℤ) + 1 : ℤ) : ℂ)) -
                x (-(M : ℤ)) * Complex.exp (Complex.I * (q : ℂ) * ((M : ℤ) : ℂ))‖
              ≤ ‖x ((M : ℤ) + 1) * Complex.exp (-Complex.I * (q : ℂ) * (((M : ℤ) + 1 : ℤ) : ℂ))‖ +
                  ‖x (-(M : ℤ)) * Complex.exp (Complex.I * (q : ℂ) * ((M : ℤ) : ℂ))‖ :=
                norm_sub_le _ _
            _ = ‖x ((M : ℤ) + 1)‖ + ‖x (-(M : ℤ))‖ := by
                rw [norm_mul, norm_mul, hexp3, hexp4, mul_one, mul_one]
        · calc
            ‖x (-(M : ℤ) - 1) * Complex.exp (Complex.I * (q : ℂ) * (((M : ℤ) + 1 : ℤ) : ℂ)) -
                x (M : ℤ) * Complex.exp (-Complex.I * (q : ℂ) * ((M : ℤ) : ℂ))‖
              ≤ ‖x (-(M : ℤ) - 1) * Complex.exp (Complex.I * (q : ℂ) * (((M : ℤ) + 1 : ℤ) : ℂ))‖ +
                  ‖x (M : ℤ) * Complex.exp (-Complex.I * (q : ℂ) * ((M : ℤ) : ℂ))‖ :=
                norm_sub_le _ _
            _ = ‖x (-(M : ℤ) - 1)‖ + ‖x (M : ℤ)‖ := by
                rw [norm_mul, norm_mul, hexp5, hexp6, mul_one, mul_one]
    _ = ‖x ((M : ℤ) + 1)‖ + ‖x (-(M : ℤ))‖ + ‖x (-(M : ℤ) - 1)‖ + ‖x (M : ℤ)‖ := by ring

/-- Coordinatewise `ℓ∞` variation-of-constants bound (`main.tex` eq. (25)–(27)):
if `y' = -i Δ y - δ y + N` on `[0, t]` (`δ ≥ 0`, `t ≥ 0`) with `y(0) ∈ ℓ¹`,
`N(τ) ∈ ℓ¹`, and `l1Norm (N τ) ≤ B` on `[0, t]`, then `lInfNorm (y t) ≤ l1Norm (y 0) + B * t`. -/
theorem lInfNorm_le_of_linear_evolution {δ B t : ℝ} (hδ : 0 ≤ δ) (_hB : 0 ≤ B) (ht : 0 ≤ t)
    {y N : ℝ → LatticeL2}
    (hy_deriv : ∀ s ≥ 0,
      HasDerivWithinAt y (-Complex.I • neighborSum (y s) - (δ : ℂ) • y s + N s) (Set.Ici 0) s)
    (hN_cont : ContinuousOn N (Set.Icc 0 t))
    (hy0_summable : Summable (fun n : ℤ ↦ ‖y 0 n‖))
    (hN_summable : ∀ τ ∈ Set.Icc 0 t, Summable (fun n : ℤ ↦ ‖N τ n‖))
    (hN_bound : ∀ τ ∈ Set.Icc 0 t, l1Norm (N τ) ≤ B) :
    lInfNorm (y t) ≤ l1Norm (y 0) + B * t := by
  have hy_cont : ContinuousOn y (Set.Ici 0) := fun s hs ↦ (hy_deriv s hs).continuousWithinAt
  obtain ⟨R, hR_ball⟩ :=
    (isCompact_Icc.image_of_continuousOn
      (hy_cont.mono Set.Icc_subset_Ici_self)).isBounded.subset_closedBall (0 : LatticeL2)
  let R₀ : ℝ := max R 0
  have hy_bdd : ∀ s ∈ Set.Icc 0 t, ‖y s‖ ≤ R₀ := by
    intro s hs
    have hmem := hR_ball ⟨s, hs, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 0)
  have hl1_y0 : 0 ≤ l1Norm (y 0) := l1Norm_nonneg (y 0)
  refine lInfNorm_le_of_forall_le fun n ↦ ?_
  let β : ℕ → ℝ → ℝ := fun M s ↦
    ‖y s ((M : ℤ) + 1)‖ + ‖y s (-(M : ℤ))‖ + ‖y s (-(M : ℤ) - 1)‖ + ‖y s (M : ℤ)‖
  have hM_bound : ∀ M : ℕ, n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) →
      ‖y t n‖ ≤ l1Norm (y 0) + B * t + ∫ τ in (0 : ℝ)..t, β M τ := by
    intro M hnM
    let lam : ℝ → ℂ := fun q ↦ 2 * Complex.I * (Real.cos q : ℂ) + (δ : ℂ)
    have hmode_bound : ∀ q : ℝ,
        ‖fourierTrunc M (y t) q‖ ≤ l1Norm (y 0) + B * t + ∫ τ in (0 : ℝ)..t, β M τ := by
      intro q
      let F_q : ℝ → ℂ := fun s ↦ Complex.exp (lam q * (s : ℂ)) * fourierTrunc M (y s) q
      let G_q : ℝ → ℂ := fun s ↦
        Complex.exp (lam q * (s : ℂ)) * (fourierTrunc M (N s) q + fourierBoundary M (y s) q)
      have hexp_cont : Continuous (fun s : ℝ ↦ Complex.exp (lam q * (s : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.ofRealCLM.continuous)
      have hF_cont : ContinuousOn F_q (Set.Icc 0 t) := by
        have hsum_cont : ContinuousOn (fun s ↦ fourierTrunc M (y s) q) (Set.Icc 0 t) := by
          refine continuousOn_finset_sum_complex _ _ fun m _ ↦ ?_
          have hcoord : ContinuousOn (fun s ↦ y s m) (Set.Icc 0 t) :=
            (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 m).continuous.comp_continuousOn
              (hy_cont.mono Set.Icc_subset_Ici_self)
          exact hcoord.mul continuousOn_const
        exact hexp_cont.continuousOn.mul hsum_cont
      have hG_cont : ContinuousOn G_q (Set.Icc 0 t) := by
        have hN_sum : ContinuousOn (fun s ↦ fourierTrunc M (N s) q) (Set.Icc 0 t) := by
          refine continuousOn_finset_sum_complex _ _ fun m _ ↦ ?_
          have hcoord : ContinuousOn (fun s ↦ N s m) (Set.Icc 0 t) :=
            (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 m).continuous.comp_continuousOn hN_cont
          exact hcoord.mul continuousOn_const
        have hB_cont : ContinuousOn (fun s ↦ fourierBoundary M (y s) q) (Set.Icc 0 t) := by
          have hc1 : ContinuousOn (fun s ↦ y s ((M : ℤ) + 1)) (Set.Icc 0 t) :=
            (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 _).continuous.comp_continuousOn
              (hy_cont.mono Set.Icc_subset_Ici_self)
          have hc2 : ContinuousOn (fun s ↦ y s (-(M : ℤ))) (Set.Icc 0 t) :=
            (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 _).continuous.comp_continuousOn
              (hy_cont.mono Set.Icc_subset_Ici_self)
          have hc3 : ContinuousOn (fun s ↦ y s (-(M : ℤ) - 1)) (Set.Icc 0 t) :=
            (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 _).continuous.comp_continuousOn
              (hy_cont.mono Set.Icc_subset_Ici_self)
          have hc4 : ContinuousOn (fun s ↦ y s (M : ℤ)) (Set.Icc 0 t) :=
            (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 _).continuous.comp_continuousOn
              (hy_cont.mono Set.Icc_subset_Ici_self)
          dsimp [fourierBoundary]
          exact continuousOn_const.mul
            ((continuousOn_const.mul
                ((hc1.mul continuousOn_const).sub (hc2.mul continuousOn_const))).add
             (continuousOn_const.mul
                ((hc3.mul continuousOn_const).sub (hc4.mul continuousOn_const))))
        exact hexp_cont.continuousOn.mul (hN_sum.add hB_cont)
      have hF_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt F_q (G_q s) s := by
        intro s hs
        have hy_s : HasDerivAt y (-Complex.I • neighborSum (y s) - (δ : ℂ) • y s + N s) s :=
          (hy_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
        have htrunc_d : HasDerivAt (fun r ↦ fourierTrunc M (y r) q)
            (-lam q * fourierTrunc M (y s) q + fourierTrunc M (N s) q +
              fourierBoundary M (y s) q) s := by
          have hsum_d := HasDerivAt.sum (u := Finset.Icc (-(M : ℤ)) (M : ℤ)) fun m _ ↦ by
            let ev : LatticeL2 →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 m
            have hcoord : HasDerivAt (fun r ↦ y r m)
                ((-Complex.I • neighborSum (y s) - (δ : ℂ) • y s + N s) m) s :=
              ((ev.restrictScalars ℝ).hasFDerivAt (x := y s)).comp_hasDerivAt s hy_s
            exact hcoord.mul_const (Complex.exp (-Complex.I * (q : ℂ) * (m : ℂ)))
          have hfn : (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              fun r ↦ y r m * Complex.exp (-Complex.I * (q : ℂ) * (m : ℂ))) =
              fun r ↦ fourierTrunc M (y r) q := by
            ext r
            simp [fourierTrunc]
          rw [hfn] at hsum_d
          refine hsum_d.congr_deriv ?_
          have hpt : ∀ m : ℤ,
              (-Complex.I • neighborSum (y s) - (δ : ℂ) • y s + N s) m *
                Complex.exp (-Complex.I * (q : ℂ) * (m : ℂ)) =
                -Complex.I *
                    ((y s (m + 1) + y s (m - 1)) * Complex.exp (-Complex.I * (q : ℂ) * (m : ℂ))) -
                  (δ : ℂ) * (y s m * Complex.exp (-Complex.I * (q : ℂ) * (m : ℂ))) +
                  N s m * Complex.exp (-Complex.I * (q : ℂ) * (m : ℂ)) := by
            intro m
            simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
              Pi.smul_apply, smul_eq_mul, neighborSum_apply]
            ring
          have hsum_eq :
              (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                (-Complex.I • neighborSum (y s) - (δ : ℂ) • y s + N s) m *
                  Complex.exp (-Complex.I * (q : ℂ) * (m : ℂ))) =
                -Complex.I * fourierTrunc M (neighborSum (y s)) q -
                  (δ : ℂ) * fourierTrunc M (y s) q + fourierTrunc M (N s) q := by
            simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            rfl
          rw [hsum_eq, fourierTrunc_neighborSum]
          dsimp [lam, fourierBoundary]
          ring
        have hexp_d : HasDerivAt (fun r : ℝ ↦ Complex.exp (lam q * (r : ℂ)))
            (Complex.exp (lam q * (s : ℂ)) * (lam q * 1)) s := by
          have hlin : HasDerivAt (fun r : ℝ ↦ lam q * (r : ℂ)) (lam q * 1) s :=
            ((hasDerivAt_id s).ofReal_comp).const_mul (lam q)
          exact (Complex.hasDerivAt_exp (lam q * (s : ℂ))).comp s hlin
        have hprod := hexp_d.mul htrunc_d
        refine hprod.congr_deriv ?_
        dsimp [G_q]
        ring
      have hint_eq : ∫ τ in (0 : ℝ)..t, G_q τ = F_q t - F_q 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont hF_deriv
          (hG_cont.intervalIntegrable_of_Icc ht)
      have hsol : fourierTrunc M (y t) q =
          Complex.exp (-lam q * (t : ℂ)) * fourierTrunc M (y 0) q +
            ∫ τ in (0 : ℝ)..t,
              Complex.exp (-lam q * ((t - τ : ℝ) : ℂ)) *
                (fourierTrunc M (N τ) q + fourierBoundary M (y τ) q) := by
        have hmul := congr_arg (fun z : ℂ ↦ Complex.exp (-lam q * (t : ℂ)) * z) hint_eq
        rw [← intervalIntegral.integral_const_mul] at hmul
        have hintegrand :
            (fun τ : ℝ ↦ Complex.exp (-lam q * (t : ℂ)) * G_q τ) =
              fun τ : ℝ ↦ Complex.exp (-lam q * ((t - τ : ℝ) : ℂ)) *
                (fourierTrunc M (N τ) q + fourierBoundary M (y τ) q) := by
          ext τ
          dsimp [G_q]
          rw [← mul_assoc, ← Complex.exp_add]
          congr 2
          push_cast
          ring
        rw [hintegrand] at hmul
        have hlhs : Complex.exp (-lam q * (t : ℂ)) * (F_q t - F_q 0) =
            fourierTrunc M (y t) q -
              Complex.exp (-lam q * (t : ℂ)) * fourierTrunc M (y 0) q := by
          dsimp [F_q]
          simp only [mul_zero, Complex.exp_zero, one_mul, mul_sub]
          rw [← mul_assoc, ← Complex.exp_add]
          have : -lam q * (t : ℂ) + lam q * (t : ℂ) = 0 := by ring
          rw [this, Complex.exp_zero, one_mul]
        rw [hlhs] at hmul
        exact (eq_add_of_sub_eq hmul.symm).trans (add_comm _ _)
      have hexp_le1 : ∀ r : ℝ, 0 ≤ r → ‖Complex.exp (-lam q * (r : ℂ))‖ ≤ 1 := by
        intro r hr
        rw [Complex.norm_exp]
        have hre : (-lam q * (r : ℂ)).re = -δ * r := by
          dsimp [lam]
          simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        rw [hre]
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      have hterm0 :
          ‖Complex.exp (-lam q * (t : ℂ)) * fourierTrunc M (y 0) q‖ ≤ l1Norm (y 0) := by
        rw [norm_mul]
        calc
          ‖Complex.exp (-lam q * (t : ℂ))‖ * ‖fourierTrunc M (y 0) q‖
            ≤ 1 * l1Norm (y 0) :=
              mul_le_mul (hexp_le1 t ht) (norm_fourierTrunc_le_of_summable M hy0_summable q)
                (norm_nonneg _) zero_le_one
          _ = l1Norm (y 0) := one_mul _
      have hint_β : IntervalIntegrable (β M) MeasureTheory.volume 0 t := by
        have hc1 : ContinuousOn (fun τ ↦ y τ ((M : ℤ) + 1)) (Set.Icc 0 t) :=
          (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 _).continuous.comp_continuousOn
            (hy_cont.mono Set.Icc_subset_Ici_self)
        have hc2 : ContinuousOn (fun τ ↦ y τ (-(M : ℤ))) (Set.Icc 0 t) :=
          (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 _).continuous.comp_continuousOn
            (hy_cont.mono Set.Icc_subset_Ici_self)
        have hc3 : ContinuousOn (fun τ ↦ y τ (-(M : ℤ) - 1)) (Set.Icc 0 t) :=
          (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 _).continuous.comp_continuousOn
            (hy_cont.mono Set.Icc_subset_Ici_self)
        have hc4 : ContinuousOn (fun τ ↦ y τ (M : ℤ)) (Set.Icc 0 t) :=
          (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 _).continuous.comp_continuousOn
            (hy_cont.mono Set.Icc_subset_Ici_self)
        exact (((hc1.norm.add hc2.norm).add hc3.norm).add hc4.norm).intervalIntegrable_of_Icc ht
      have hint_norm :
          ‖∫ τ in (0 : ℝ)..t,
              Complex.exp (-lam q * ((t - τ : ℝ) : ℂ)) *
                (fourierTrunc M (N τ) q + fourierBoundary M (y τ) q)‖ ≤
            B * t + ∫ τ in (0 : ℝ)..t, β M τ := by
        have hint_le :
            ‖∫ τ in (0 : ℝ)..t,
                Complex.exp (-lam q * ((t - τ : ℝ) : ℂ)) *
                  (fourierTrunc M (N τ) q + fourierBoundary M (y τ) q)‖ ≤
              ∫ τ in (0 : ℝ)..t,
                ‖Complex.exp (-lam q * ((t - τ : ℝ) : ℂ)) *
                  (fourierTrunc M (N τ) q + fourierBoundary M (y τ) q)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
        have hmono_int :
            (∫ τ in (0 : ℝ)..t,
                ‖Complex.exp (-lam q * ((t - τ : ℝ) : ℂ)) *
                  (fourierTrunc M (N τ) q + fourierBoundary M (y τ) q)‖) ≤
              ∫ τ in (0 : ℝ)..t, (B + β M τ) := by
          refine intervalIntegral.integral_mono_on ht ?_ (intervalIntegrable_const.add hint_β)
            fun τ hτ ↦ ?_
          · have heq_norm : ∀ τ ∈ Set.Icc 0 t,
                ‖Complex.exp (-lam q * ((t - τ : ℝ) : ℂ)) *
                  (fourierTrunc M (N τ) q + fourierBoundary M (y τ) q)‖ =
                  ‖Complex.exp (-lam q * (t : ℂ))‖ * ‖G_q τ‖ := by
              intro τ _
              have hid : Complex.exp (-lam q * ((t - τ : ℝ) : ℂ)) *
                  (fourierTrunc M (N τ) q + fourierBoundary M (y τ) q) =
                  Complex.exp (-lam q * (t : ℂ)) * G_q τ := by
                dsimp [G_q]
                rw [← mul_assoc, ← Complex.exp_add]
                congr 2
                push_cast
                ring
              rw [hid, norm_mul]
            exact ((continuousOn_const.mul hG_cont.norm).congr
              heq_norm).intervalIntegrable_of_Icc ht
          · rw [norm_mul]
            have htr : 0 ≤ t - τ := sub_nonneg.mpr hτ.2
            have hN_le : ‖fourierTrunc M (N τ) q‖ ≤ B :=
              (norm_fourierTrunc_le_of_summable M (hN_summable τ hτ) q).trans (hN_bound τ hτ)
            calc
              ‖Complex.exp (-lam q * ((t - τ : ℝ) : ℂ))‖ *
                  ‖fourierTrunc M (N τ) q + fourierBoundary M (y τ) q‖
                ≤ 1 * (‖fourierTrunc M (N τ) q‖ + ‖fourierBoundary M (y τ) q‖) :=
                  mul_le_mul (hexp_le1 (t - τ) htr) (norm_add_le _ _)
                    (norm_nonneg _) zero_le_one
              _ ≤ B + β M τ := by
                  rw [one_mul]
                  exact add_le_add hN_le (norm_fourierBoundary_le M (y τ) q)
        have hadd_int :
            (∫ τ in (0 : ℝ)..t, (B + β M τ)) = B * t + ∫ τ in (0 : ℝ)..t, β M τ := by
          rw [intervalIntegral.integral_add intervalIntegrable_const hint_β,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t]
        exact hint_le.trans (hmono_int.trans_eq hadd_int)
      calc
        ‖fourierTrunc M (y t) q‖
          = ‖Complex.exp (-lam q * (t : ℂ)) * fourierTrunc M (y 0) q +
              ∫ τ in (0 : ℝ)..t,
                Complex.exp (-lam q * ((t - τ : ℝ) : ℂ)) *
                  (fourierTrunc M (N τ) q + fourierBoundary M (y τ) q)‖ := by rw [hsol]
        _ ≤ ‖Complex.exp (-lam q * (t : ℂ)) * fourierTrunc M (y 0) q‖ +
              ‖∫ τ in (0 : ℝ)..t,
                Complex.exp (-lam q * ((t - τ : ℝ) : ℂ)) *
                  (fourierTrunc M (N τ) q + fourierBoundary M (y τ) q)‖ := norm_add_le _ _
        _ ≤ l1Norm (y 0) + (B * t + ∫ τ in (0 : ℝ)..t, β M τ) := add_le_add hterm0 hint_norm
        _ = l1Norm (y 0) + B * t + ∫ τ in (0 : ℝ)..t, β M τ := by ring
    have hrec := fourierTrunc_reconstruct hnM (y t)
    rw [← hrec, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi))]
    let C_M : ℝ := l1Norm (y 0) + B * t + ∫ τ in (0 : ℝ)..t, β M τ
    have hint_le :
        ‖∫ q in (-Real.pi)..Real.pi,
            fourierTrunc M (y t) q * Complex.exp (Complex.I * (q : ℂ) * (n : ℂ))‖ ≤
          C_M * |Real.pi - -Real.pi| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun q _ ↦ ?_
      have harg : Complex.I * (q : ℂ) * (n : ℂ) = (((q * (n : ℝ) : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hmode_bound q
    have habs_pi : |Real.pi - -Real.pi| = Real.pi - -Real.pi :=
      abs_of_nonneg (by linarith [Real.pi_pos])
    rw [habs_pi] at hint_le
    have hpi_ne : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    calc
      1 / (2 * Real.pi) *
          ‖∫ q in (-Real.pi)..Real.pi,
              fourierTrunc M (y t) q * Complex.exp (Complex.I * (q : ℂ) * (n : ℂ))‖
        ≤ 1 / (2 * Real.pi) * (C_M * (Real.pi - -Real.pi)) := by gcongr
      _ = C_M := by field_simp [hpi_ne]; ring
  have hβ_tendsto :
      Filter.Tendsto (fun M : ℕ ↦ ∫ τ in (0 : ℝ)..t, β M τ) Filter.atTop (nhds 0) := by
    have hrew : ∀ M : ℕ, (∫ τ in (0 : ℝ)..t, β M τ) = ∫ τ in Set.Ioc (0 : ℝ) t, β M τ := fun _ ↦
      intervalIntegral.integral_of_le ht
    simp_rw [hrew]
    have hzero_int : (∫ _ in Set.Ioc (0 : ℝ) t, (0 : ℝ)) = 0 := by simp
    conv_rhs => rw [← hzero_int]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ ↦ 4 * R₀) ?_ ?_ ?_ ?_
    · intro M
      have hc1 : ContinuousOn (fun τ ↦ y τ ((M : ℤ) + 1)) (Set.Icc 0 t) :=
        (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 _).continuous.comp_continuousOn
          (hy_cont.mono Set.Icc_subset_Ici_self)
      have hc2 : ContinuousOn (fun τ ↦ y τ (-(M : ℤ))) (Set.Icc 0 t) :=
        (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 _).continuous.comp_continuousOn
          (hy_cont.mono Set.Icc_subset_Ici_self)
      have hc3 : ContinuousOn (fun τ ↦ y τ (-(M : ℤ) - 1)) (Set.Icc 0 t) :=
        (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 _).continuous.comp_continuousOn
          (hy_cont.mono Set.Icc_subset_Ici_self)
      have hc4 : ContinuousOn (fun τ ↦ y τ (M : ℤ)) (Set.Icc 0 t) :=
        (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 _).continuous.comp_continuousOn
          (hy_cont.mono Set.Icc_subset_Ici_self)
      have hcont_β : ContinuousOn (β M) (Set.Ioc 0 t) :=
        (((hc1.norm.add hc2.norm).add hc3.norm).add hc4.norm).mono Set.Ioc_subset_Icc_self
      exact hcont_β.aestronglyMeasurable measurableSet_Ioc
    · exact MeasureTheory.integrableOn_const (by simp)
    · intro M
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτ_Icc : τ ∈ Set.Icc 0 t := Set.Ioc_subset_Icc_self hτ
      have h1 : ‖y τ ((M : ℤ) + 1)‖ ≤ R₀ := (norm_apply_le (y τ) _).trans (hy_bdd τ hτ_Icc)
      have h2 : ‖y τ (-(M : ℤ))‖ ≤ R₀ := (norm_apply_le (y τ) _).trans (hy_bdd τ hτ_Icc)
      have h3 : ‖y τ (-(M : ℤ) - 1)‖ ≤ R₀ := (norm_apply_le (y τ) _).trans (hy_bdd τ hτ_Icc)
      have h4 : ‖y τ (M : ℤ)‖ ≤ R₀ := (norm_apply_le (y τ) _).trans (hy_bdd τ hτ_Icc)
      rw [Real.norm_of_nonneg (by dsimp [β]; positivity)]
      dsimp [β]
      linarith
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with τ _
      have hten_sq := (summable_norm_sq (y τ)).tendsto_cofinite_zero
      have hten : Filter.Tendsto (fun k : ℤ ↦ ‖y τ k‖) Filter.cofinite (nhds 0) := by
        rw [Metric.tendsto_nhds] at hten_sq ⊢
        intro ε hε
        filter_upwards [hten_sq (ε ^ 2) (sq_pos_of_pos hε)] with k hk
        rw [Real.dist_eq, sub_zero] at hk ⊢
        rw [abs_of_nonneg (sq_nonneg _)] at hk
        rw [abs_of_nonneg (norm_nonneg _)]
        nlinarith [norm_nonneg (y τ k)]
      have hcof1 : Filter.Tendsto (fun M : ℕ ↦ (M : ℤ) + 1) Filter.atTop Filter.cofinite := by
        rw [Filter.tendsto_iff_forall_eventually_mem]
        intro U hU
        rw [Filter.mem_cofinite] at hU
        obtain ⟨K, hK⟩ := hU.bddAbove
        filter_upwards [Filter.eventually_gt_atTop K.natAbs] with M hM
        by_contra hnot
        have := hK hnot
        omega
      have hcof2 : Filter.Tendsto (fun M : ℕ ↦ -(M : ℤ)) Filter.atTop Filter.cofinite := by
        rw [Filter.tendsto_iff_forall_eventually_mem]
        intro U hU
        rw [Filter.mem_cofinite] at hU
        obtain ⟨K, hK⟩ := hU.bddBelow
        filter_upwards [Filter.eventually_gt_atTop K.natAbs] with M hM
        by_contra hnot
        have := hK hnot
        omega
      have hcof3 : Filter.Tendsto (fun M : ℕ ↦ -(M : ℤ) - 1) Filter.atTop Filter.cofinite := by
        rw [Filter.tendsto_iff_forall_eventually_mem]
        intro U hU
        rw [Filter.mem_cofinite] at hU
        obtain ⟨K, hK⟩ := hU.bddBelow
        filter_upwards [Filter.eventually_gt_atTop K.natAbs] with M hM
        by_contra hnot
        have := hK hnot
        omega
      have hcof4 : Filter.Tendsto (fun M : ℕ ↦ (M : ℤ)) Filter.atTop Filter.cofinite := by
        rw [Filter.tendsto_iff_forall_eventually_mem]
        intro U hU
        rw [Filter.mem_cofinite] at hU
        obtain ⟨K, hK⟩ := hU.bddAbove
        filter_upwards [Filter.eventually_gt_atTop K.natAbs] with M hM
        by_contra hnot
        have := hK hnot
        omega
      have hlim := (((hten.comp hcof1).add (hten.comp hcof2)).add
        (hten.comp hcof3)).add (hten.comp hcof4)
      simpa [β] using hlim
  have hlim_rhs :
      Filter.Tendsto (fun M : ℕ ↦ l1Norm (y 0) + B * t + ∫ τ in (0 : ℝ)..t, β M τ)
        Filter.atTop (nhds (l1Norm (y 0) + B * t)) := by
    simpa using tendsto_const_nhds.add hβ_tendsto
  have hev_M : ∀ᶠ M : ℕ in Filter.atTop,
      ‖y t n‖ ≤ l1Norm (y 0) + B * t + ∫ τ in (0 : ℝ)..t, β M τ := by
    filter_upwards [Filter.eventually_ge_atTop n.natAbs] with M hM
    exact hM_bound M (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  exact ge_of_tendsto hlim_rhs hev_M

private lemma continuous_combinedNonlin (a b : ℝ) : Continuous (combinedNonlin a b) := by
  have hnb_lip : LipschitzWith 2 neighborSum := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : neighborSum x - neighborSum y = neighborSum (x - y) := by
      ext n; simp [neighborSum_apply]; ring
    rw [hsub, NNReal.coe_ofNat]
    exact norm_neighborSum_le (x - y)
  have heq1 : combinedNonlin a b =
      fun x ↦ combinedField a b 0 0 x + Complex.I • neighborSum x := by
    ext x n
    simp only [combinedNonlin_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, combinedField_apply, neighborSum_apply, Complex.ofReal_zero, zero_mul,
      sub_zero, lp.coeFn_zero, Pi.zero_apply]
    ring
  have hcomb_cont : Continuous (combinedField a b 0 0) := by
    rw [continuous_iff_continuousAt]
    intro x
    let R : ℝ := ‖x‖ + 1
    have hR : 0 ≤ R := by positivity
    obtain ⟨L, hL⟩ := lipschitzOnWith_combinedField_closedBall a b 0 0 hR
    have hsub : Metric.ball x 1 ⊆ Metric.closedBall 0 R := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      rw [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖z‖ ≤ ‖x‖ + ‖z - x‖ := norm_le_insert' z x
        _ ≤ ‖x‖ + 1 := by linarith
    exact (hL.mono hsub).continuousOn.continuousAt (Metric.ball_mem_nhds x zero_lt_one)
  rw [heq1]
  exact hcomb_cont.add (hnb_lip.continuous.const_smul Complex.I)

private lemma continuousOn_nonlinDiff_comp (μ γ : ℝ) {y φ : ℝ → LatticeL2} {s : Set ℝ}
    (hy : ContinuousOn y s) (hφ : ContinuousOn φ s) :
    ContinuousOn (fun t ↦ nonlinDiff μ γ (y t) (φ t)) s := by
  have h1 : ContinuousOn (fun t ↦ combinedNonlin μ 0 (y t + φ t)) s :=
    (continuous_combinedNonlin μ 0).comp_continuousOn (hy.add hφ)
  have h2 : ContinuousOn (fun t ↦ combinedNonlin 0 γ (φ t)) s :=
    (continuous_combinedNonlin 0 γ).comp_continuousOn hφ
  exact (h1.sub h2).congr fun _ _ ↦ rfl

/-- **Theorem 3.2 (`\label{eq:yl1,eq:boundy3}`)**: Under the hypotheses of Theorem 3.1 together
with `‖φ₀ - ψ₀‖ ≤ l1Norm (φ₀ - ψ₀) ≤ L₁ * ε ^ 3`, the `ℓ∞` distance between the dfDNLS and dfAL
solutions satisfies `lInfNorm (φ(t) - ψ(t)) ≤ C_inf * ε ^ 3` uniformly for `t ∈ [0, t₀]`. -/
theorem closeness_lInf (γ : ℝ) {μ δ K_φ C₀ L₁ t₀ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 < δ)
    (hK_φ : 0 < K_φ) (hC₀ : 0 < C₀) (hL₁ : 0 < L₁) (ht₀ : 0 < t₀) :
    ∃ ε₀ > 0, ∃ C_inf > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ (g ψ₀ φ₀ : LatticeL2),
      ‖φ₀ - ψ₀‖ ≤ C₀ * ε ^ 3 →
      ‖φ₀ - ψ₀‖ ≤ l1Norm (φ₀ - ψ₀) ∧ l1Norm (φ₀ - ψ₀) ≤ L₁ * ε ^ 3 →
      (2 / δ) * ‖g‖ ≤ ‖φ₀‖ ∧ ‖φ₀‖ ≤ K_φ * ε →
      ∀ t ∈ Set.Icc 0 t₀,
        lInfNorm (dfDNLSSemigroup γ δ g t φ₀ - dfALSemigroup μ δ g t ψ₀) ≤ C_inf * ε ^ 3 := by
  obtain ⟨ε₀_l2, hε₀_l2, C_l2, hC_l2, hclose_l2⟩ := closeness_l2 γ hμ hδ hK_φ hC₀ ht₀
  let M₁ : ℝ := 2 * |μ| * (1 + K_φ) ^ 3 + |γ| * K_φ ^ 3 + 1
  have hM₁ : 0 < M₁ := by positivity
  let ε₀ : ℝ := min ε₀_l2 (min 1 (1 / Real.sqrt C_l2))
  have hε₀ : 0 < ε₀ :=
    lt_min hε₀_l2 (lt_min zero_lt_one (one_div_pos.mpr (Real.sqrt_pos.mpr hC_l2)))
  let C_inf : ℝ := L₁ + M₁ * t₀
  have hC_inf : 0 < C_inf := by positivity
  refine ⟨ε₀, hε₀, C_inf, hC_inf, ?_⟩
  intro ε hε g ψ₀ φ₀ hdiff0 ⟨hl1_lower, hl1_upper⟩ ⟨hg_cond, hφ0_bound⟩ t ht
  have hε_pos : 0 < ε := hε.1
  have hε_l2 : ε ∈ Set.Ioo 0 ε₀_l2 := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hCl2_ε2 : C_l2 * ε ^ 2 ≤ 1 := by
    have h1 : ε ≤ 1 / Real.sqrt C_l2 :=
      hε.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsq_rt : 0 < Real.sqrt C_l2 := Real.sqrt_pos.mpr hC_l2
    have h2 : ε * Real.sqrt C_l2 ≤ 1 := (le_div_iff₀ hsq_rt).mp h1
    have h3 : (ε * Real.sqrt C_l2) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, Real.sq_sqrt hC_l2.le] at h3
    linarith
  obtain ⟨φ, hφ_eq⟩ : ∃ φ : ℝ → LatticeL2, φ = fun s ↦ dfDNLSSemigroup γ δ g s φ₀ := ⟨_, rfl⟩
  obtain ⟨y, hy_eq⟩ :
      ∃ y : ℝ → LatticeL2, y = fun s ↦ dfALSemigroup μ δ g s ψ₀ - φ s := ⟨_, rfl⟩
  obtain ⟨N, hN_eq⟩ : ∃ N : ℝ → LatticeL2, N = fun s ↦ nonlinDiff μ γ (y s) (φ s) := ⟨_, rfl⟩
  have hy_deriv : ∀ s ≥ 0,
      HasDerivWithinAt y (-Complex.I • neighborSum (y s) - (δ : ℂ) • y s + N s)
        (Set.Ici 0) s := by
    intro s hs
    have hd := (hasDerivWithinAt_dfALSemigroup hμ hδ g ψ₀ hs).sub
      (hasDerivWithinAt_dfDNLSSemigroup (γ := γ) hδ g φ₀ hs)
    have hy_fun :
        y = (fun r ↦ dfALSemigroup μ δ g r ψ₀) - fun r ↦ dfDNLSSemigroup γ δ g r φ₀ := by
      ext r; simp only [Pi.sub_apply, hy_eq, hφ_eq]
    have hfield : alField μ δ g (dfALSemigroup μ δ g s ψ₀) -
        dnlsField γ δ g (dfDNLSSemigroup γ δ g s φ₀) =
        -Complex.I • neighborSum (y s) - (δ : ℂ) • y s + N s := by
      have hdecomp : dfALSemigroup μ δ g s ψ₀ = y s + φ s := by
        rw [hy_eq, hφ_eq]; dsimp only; abel
      have hφs : dfDNLSSemigroup γ δ g s φ₀ = φ s := by rw [hφ_eq]
      calc
        alField μ δ g (dfALSemigroup μ δ g s ψ₀) -
            dnlsField γ δ g (dfDNLSSemigroup γ δ g s φ₀)
          = alField μ δ g (y s + φ s) - dnlsField γ δ g (φ s) := by
              rw [hdecomp, hφs]
        _ = -Complex.I • neighborSum (y s) - (δ : ℂ) • y s + N s := by
            rw [hN_eq]; exact alField_sub_dnlsField μ γ δ g (y s) (φ s)
    rw [← hy_fun] at hd
    exact hd.congr_deriv hfield
  have hy_cont : ContinuousOn y (Set.Icc 0 t) := fun s hs ↦
    (hy_deriv s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
  have hφ_cont : ContinuousOn φ (Set.Icc 0 t) := fun s hs ↦ by
    rw [hφ_eq]
    exact (hasDerivWithinAt_dfDNLSSemigroup (γ := γ) hδ g φ₀ hs.1).continuousWithinAt.mono
      Set.Icc_subset_Ici_self
  have hN_cont : ContinuousOn N (Set.Icc 0 t) := by
    have hN_fn : N = fun s ↦ nonlinDiff μ γ (y s) (φ s) := hN_eq
    rw [hN_fn]
    exact continuousOn_nonlinDiff_comp μ γ hy_cont hφ_cont
  have hy0_eq : y 0 = -(φ₀ - ψ₀) := by
    rw [hy_eq, hφ_eq]
    dsimp only
    rw [dfALSemigroup_zero, dfDNLSSemigroup_zero]
    abel
  have hy0_sum : Summable (fun n : ℤ ↦ ‖y 0 n‖) := by
    refine summable_norm_of_norm_le_l1Norm ?_
    rw [hy0_eq, norm_neg, l1Norm_neg]
    exact hl1_lower
  have hN_sum : ∀ τ ∈ Set.Icc 0 t, Summable (fun n : ℤ ↦ ‖N τ n‖) := fun τ _ ↦ by
    rw [hN_eq]
    exact summable_norm_nonlinDiff μ γ (y τ) (φ τ)
  have hN_bound : ∀ τ ∈ Set.Icc 0 t, l1Norm (N τ) ≤ M₁ * ε ^ 3 := by
    intro τ hτ
    have hτ_t0 : τ ∈ Set.Icc 0 t₀ := ⟨hτ.1, hτ.2.trans ht.2⟩
    have hyτ_le : ‖y τ‖ ≤ ε := by
      have h1 := hclose_l2 ε hε_l2 g ψ₀ φ₀ hdiff0 ⟨hg_cond, hφ0_bound⟩ τ hτ_t0
      have h2 : ‖y τ‖ ≤ C_l2 * ε ^ 3 := by
        rw [hy_eq, hφ_eq]
        dsimp only
        rw [← norm_neg, neg_sub]
        exact h1
      calc
        ‖y τ‖ ≤ C_l2 * ε ^ 3 := h2
        _ = (C_l2 * ε ^ 2) * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hCl2_ε2 hε_pos.le
        _ = ε := one_mul ε
    have hφτ_le : ‖φ τ‖ ≤ K_φ * ε := by
      rw [hφ_eq]
      exact (norm_dfDNLSSemigroup_le_of_cond hδ hg_cond hτ.1).trans hφ0_bound
    have hsum_le : ‖y τ‖ + ‖φ τ‖ ≤ (1 + K_φ) * ε := by linarith
    have h1 : (‖y τ‖ + ‖φ τ‖) ^ 3 ≤ ((1 + K_φ) * ε) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hsum_le 3
    have h2 : ‖φ τ‖ ^ 3 ≤ (K_φ * ε) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) hφτ_le 3
    calc
      l1Norm (N τ)
        ≤ 2 * |μ| * (‖y τ‖ + ‖φ τ‖) ^ 3 + |γ| * ‖φ τ‖ ^ 3 := by
            rw [hN_eq]; exact l1Norm_nonlinDiff_le μ γ (y τ) (φ τ)
      _ ≤ 2 * |μ| * ((1 + K_φ) * ε) ^ 3 + |γ| * (K_φ * ε) ^ 3 := by gcongr
      _ = (2 * |μ| * (1 + K_φ) ^ 3 + |γ| * K_φ ^ 3) * ε ^ 3 := by ring
      _ ≤ M₁ * ε ^ 3 := by
          dsimp [M₁]
          nlinarith [pow_pos hε_pos 3]
  have hlinf := lInfNorm_le_of_linear_evolution hδ.le (by positivity : 0 ≤ M₁ * ε ^ 3) ht.1
    hy_deriv hN_cont hy0_sum hN_sum hN_bound
  have hy0_l1 : l1Norm (y 0) ≤ L₁ * ε ^ 3 := by
    rw [hy0_eq, l1Norm_neg]
    exact hl1_upper
  have hmt : M₁ * ε ^ 3 * t ≤ M₁ * t₀ * ε ^ 3 := by
    have : M₁ * ε ^ 3 * t ≤ M₁ * ε ^ 3 * t₀ := by
      gcongr
      exact ht.2
    linarith
  have hfinal : lInfNorm (y t) ≤ C_inf * ε ^ 3 := by
    calc
      lInfNorm (y t) ≤ l1Norm (y 0) + M₁ * ε ^ 3 * t := hlinf
      _ ≤ L₁ * ε ^ 3 + M₁ * t₀ * ε ^ 3 := add_le_add hy0_l1 hmt
      _ = C_inf * ε ^ 3 := by dsimp [C_inf]; ring
  calc
    lInfNorm (dfDNLSSemigroup γ δ g t φ₀ - dfALSemigroup μ δ g t ψ₀)
      = lInfNorm (-y t) := by rw [hy_eq, hφ_eq]; dsimp only; rw [neg_sub]
    _ = lInfNorm (y t) := lInfNorm_neg _
    _ ≤ C_inf * ε ^ 3 := hfinal

end

end Papers.arxiv_2103_03533
