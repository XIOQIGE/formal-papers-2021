module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Cen, Francisco Correa, Andreas Fring,
   Takanobu Taira, "Stability in integrable nonlocal nonlinear equations", arXiv:2112.12206
   (v1), https://arxiv.org/abs/2112.12206, DOI: https://doi.org/10.1016/j.physleta.2022.128060.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import Papers.arxiv_2112_12206.HirotaOneSolitons
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Nonstandard Rogue Wave Stability, Nonlocal Charges, and Perturbed Energies

Formalization of Section 2.2.1 of Julia Cen, Francisco Correa, Andreas Fring, and Takanobu Taira,
*Stability in integrable nonlocal nonlinear equations* (`arXiv:2112.12206v1`, lines 183–228),
covering:

* Nonstandard odd (`σ_o`) and even (`σ_e`) perturbations solving the linearized nonlocal Hirota
  equation around `hirotaOneSolitonNonstSimp`, asymptotic spatial decay as `x → ±∞`, and
  non-solution proofs showing `q₀ + ε σ` is a genuine perturbation and does not solve the full
  nonlocal Hirota PDE.
* Exact evaluation of the conserved nonlocal charges `I₀, I₁, I₂`, the unperturbed energy `E(q₀)`,
  and the perturbed energies `E(q₀ + σ_o)` and `E(q₀ + σ_e)`.
* Concrete numerical and regularity witnesses for the Figure 1 parameter regime
  (`μ = 0.5, a = 1, α = 0.2, δ = 3`).

## Main declarations

* `nonstPertOdd`, `nonstPertEven`, `hirotaLinResidual_nonstPertOdd`,
  `hirotaLinResidual_nonstPertOdd_of_cos_ne_zero`, `isHirotaLinSol_nonstPertOdd_nls`,
  `hirotaLinResidual_nonstPertEven`, `hirotaLinResidual_nonstPertEven_of_cos_ne_zero`,
  `isHirotaLinSol_nonstPertEven_nls`.
* `tendsto_norm_nonstPertEven_atTop`, `tendsto_norm_nonstPertEven_atBot`,
  `tendsto_norm_nonstPertOdd_atTop`, `tendsto_norm_nonstPertOdd_atBot`,
  `not_isHirotaSol_add_nonstPertOdd`, `not_isHirotaSol_add_nonstPertEven`.
* `nonlocalCharge0_hirotaOneSolitonNonstSimp`, `nonlocalCharge1_hirotaOneSolitonNonstSimp`,
  `nonlocalCharge2_hirotaOneSolitonNonstSimp`, `hirotaEnergy_hirotaOneSolitonNonstSimp`,
  `hirotaEnergy_add_nonstPertOdd`, `hirotaEnergy_add_nonstPertEven`.
* `fig1_blowup_time_witness`, `fig1_regular_time_witnesses`.

## Source correspondence

* `NonlocalStability.tex` (`arXiv:2112.12206v1`, lines 183–228):
  - Section 2.2.1, lines 192 & 205: `nonstPertOdd`,
    `nonstPertEven`, `hirotaLinResidual_nonstPertOdd`, `hirotaLinResidual_nonstPertEven`,
    `tendsto_norm_nonstPertOdd_atTop`, `tendsto_norm_nonstPertEven_atTop`,
    `not_isHirotaSol_add_nonstPertOdd`, `not_isHirotaSol_add_nonstPertEven`.
  - Section 2.2.1, eqs. (212)–(225) & Figure 1:
    `nonlocalCharge0_hirotaOneSolitonNonstSimp`, `nonlocalCharge1_hirotaOneSolitonNonstSimp`,
    `nonlocalCharge2_hirotaOneSolitonNonstSimp`, `hirotaEnergy_hirotaOneSolitonNonstSimp`,
    `hirotaEnergy_add_nonstPertOdd`, `hirotaEnergy_add_nonstPertEven`,
    `fig1_blowup_time_witness`, `fig1_regular_time_witnesses`.

## Formalization Notes

None.
-/

noncomputable section

public section

namespace Papers.arxiv_2112_12206

open scoped ComplexConjugate Topology
open Filter MeasureTheory

/-! ### Nonstandard odd and even perturbations (Section 2.2.1) -/

/-- Odd perturbation `σ_o(x, t) = i a e^{i α μ² t} sech[μ (x - i δ μ² t)] tanh[μ (x - i δ μ² t)]`
around the simplified nonstandard rogue wave (`arXiv:2112.12206v1`, eq. (186)). -/
@[expose] def nonstPertOdd (α δ μ a x t : ℝ) : ℂ :=
  Complex.I * (a : ℂ) * Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
    Complex.sech ((μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) *
    Complex.tanh ((μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)))

/-- Definitional unfolding of `nonstPertOdd`. -/
theorem nonstPertOdd_def (α δ μ a x t : ℝ) :
    nonstPertOdd α δ μ a x t =
      Complex.I * (a : ℂ) * Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
        Complex.sech ((μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) *
        Complex.tanh ((μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) :=
  rfl

/-- Even perturbation `σ_e(x, t) = i a e^{i α μ² t} sech[μ (x - i δ μ² t)]` around the
simplified nonstandard rogue wave (`arXiv:2112.12206v1`, eq. (190)). -/
@[expose] def nonstPertEven (α δ μ a x t : ℝ) : ℂ :=
  Complex.I * (a : ℂ) * Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
    Complex.sech ((μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)))

/-- Definitional unfolding of `nonstPertEven`. -/
theorem nonstPertEven_def (α δ μ a x t : ℝ) :
    nonstPertEven α δ μ a x t =
      Complex.I * (a : ℂ) * Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
        Complex.sech ((μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) :=
  rfl

private lemma complex_tanh_neg (z : ℂ) : Complex.tanh (-z) = -Complex.tanh z := by
  rw [Complex.tanh_eq_sinh_div_cosh, Complex.tanh_eq_sinh_div_cosh, Complex.sinh_neg,
    Complex.cosh_neg, neg_div]

private lemma complex_tanh_conj (z : ℂ) :
    Complex.tanh (starRingEnd ℂ z) = starRingEnd ℂ (Complex.tanh z) := by
  rw [Complex.tanh_eq_sinh_div_cosh, Complex.tanh_eq_sinh_div_cosh, Complex.sinh_conj,
    Complex.cosh_conj, map_div₀]

private lemma contDiffOn_complex_sech :
    ContDiffOn ℂ 3 Complex.sech {w : ℂ | Complex.cosh w ≠ 0} := by
  have heq : Complex.sech = fun w ↦ (Complex.cosh w)⁻¹ := funext Complex.sech_def
  rw [heq]
  exact Complex.contDiff_cosh.contDiffOn.inv fun _ hw ↦ hw

private lemma contDiffOn_complex_tanh :
    ContDiffOn ℂ 3 Complex.tanh {w : ℂ | Complex.cosh w ≠ 0} := by
  have heq : Complex.tanh = fun w ↦ Complex.sinh w / Complex.cosh w :=
    funext Complex.tanh_eq_sinh_div_cosh
  rw [heq]
  exact Complex.contDiff_sinh.contDiffOn.div Complex.contDiff_cosh.contDiffOn fun _ hw ↦ hw

private lemma cosh_coordZ_ne_zero_of_cos_ne_zero {δ μ t : ℝ}
    (hcos : Real.cos (δ * μ ^ 3 * t) ≠ 0) (x : ℝ) :
    Complex.cosh ((μ : ℂ) * coordZ δ μ x t) ≠ 0 := by
  refine Complex.cosh_ne_zero_of_cos_im_ne_zero ?_
  have heq : (μ : ℂ) * coordZ δ μ x t =
      ((μ * x : ℝ) : ℂ) + ((-(δ * μ ^ 3 * t) : ℝ) : ℂ) * Complex.I := by
    rw [coordZ_def]; push_cast; ring
  rw [heq]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im]
  simpa [Real.cos_neg] using hcos

private lemma coordZ_eq_ofReal_add_im (δ μ x t : ℝ) :
    (μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) =
      ((μ * x : ℝ) : ℂ) + (-(δ * μ ^ 3 * t) : ℝ) * Complex.I := by
  push_cast; ring

private lemma isOpen_cosh_ne_zero :
    IsOpen {w : ℂ | Complex.cosh w ≠ 0} ∧
      ∀ ξ ∈ {w : ℂ | Complex.cosh w ≠ 0}, starRingEnd ℂ ξ ∈ {w : ℂ | Complex.cosh w ≠ 0} :=
  ⟨isOpen_ne.preimage Complex.continuous_cosh, fun ξ hξ h0 ↦
    hξ (by simpa [Complex.cosh_conj] using congrArg (starRingEnd ℂ) h0)⟩

/-- The odd perturbation `nonstPertOdd` solves the linearized nonlocal Hirota equation around
`hirotaOneSolitonNonstSimp` (`κ = -1`) wherever `cosh[μ (x - i δ μ² t)] ≠ 0`. -/
theorem hirotaLinResidual_nonstPertOdd (α δ μ a x t : ℝ)
    (hcosh : Complex.cosh ((μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) ≠
      0) :
    hirotaLinResidual α δ (-1) (hirotaOneSolitonNonstSimp α δ μ)
      (nonstPertOdd α δ μ a) x t = 0 := by
  obtain ⟨hU, hU_conj⟩ := isOpen_cosh_ne_zero
  let ψ : ℂ → ℂ := fun w ↦ Complex.sech w * Complex.tanh w
  have hSL : ∀ ξ ∈ {w : ℂ | Complex.cosh w ≠ 0},
      deriv (deriv ψ) ξ - 6 * ((-1 : ℝ) : ℂ) * Complex.sech ξ ^ 2 * ψ ξ = ψ ξ := fun ξ hξ ↦ by
    dsimp only [ψ]; rw [Complex.deriv_deriv_sech_mul_tanh hξ]; push_cast; ring
  have hx : (μ : ℂ) * coordZ δ μ x t ∈ {w : ℂ | Complex.cosh w ≠ 0} := by
    change Complex.cosh _ ≠ 0; rwa [coordZ_def]
  have hpc := parityConj_ansatz_on hU_conj (u := Complex.sech) (ψ := ψ) (-1)
    (fun ξ _ ↦ Complex.sech_conj ξ) (fun ξ _ ↦ Complex.sech_neg ξ)
    (fun ξ _ ↦ by dsimp only [ψ]; rw [Complex.sech_conj, complex_tanh_conj, map_mul])
    (fun ξ _ ↦ by dsimp only [ψ]; rw [Complex.sech_neg, complex_tanh_neg]; push_cast; ring)
    α δ μ a x t hx
  rw [show hirotaOneSolitonNonstSimp α δ μ = fun y s : ℝ ↦
        (μ : ℂ) * Complex.exp (Complex.I * α * μ ^ 2 * s) *
          Complex.sech ((μ : ℂ) * coordZ δ μ y s) from
      funext₂ fun y s ↦ by rw [hirotaOneSolitonNonstSimp_def, coordZ_def],
    show nonstPertOdd α δ μ a = fun y s : ℝ ↦
        Complex.I * a * Complex.exp (Complex.I * α * μ ^ 2 * s) *
          ψ ((μ : ℂ) * coordZ δ μ y s) from
      funext₂ fun y s ↦ by rw [nonstPertOdd_def, coordZ_def]; dsimp only [ψ]; ring]
  exact hirotaLinResidual_eq_zero_of_sturmLiouville_on α δ (-1) μ a hU contDiffOn_complex_sech
    (contDiffOn_complex_sech.mul contDiffOn_complex_tanh) hSL _ _ x t hx
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hpc.1 hpc.2

/-- The odd perturbation `nonstPertOdd` solves the linearized nonlocal Hirota equation globally
in `x` at any time `t` with `Real.cos (δ * μ³ * t) ≠ 0`. -/
theorem hirotaLinResidual_nonstPertOdd_of_cos_ne_zero (α δ μ a x t : ℝ)
    (hcos : Real.cos (δ * μ ^ 3 * t) ≠ 0) :
    hirotaLinResidual α δ (-1) (hirotaOneSolitonNonstSimp α δ μ)
      (nonstPertOdd α δ μ a) x t = 0 :=
  hirotaLinResidual_nonstPertOdd α δ μ a x t
    (by simpa [coordZ_def] using cosh_coordZ_ne_zero_of_cos_ne_zero hcos x)

/-- In the nonlocal NLS reduction (`δ = 0`), `nonstPertOdd` solves the linearized equation
everywhere on `ℝ × ℝ`. -/
theorem isHirotaLinSol_nonstPertOdd_nls (α μ a : ℝ) :
    IsHirotaLinSol α 0 (-1) (hirotaOneSolitonNonstSimp α 0 μ) (nonstPertOdd α 0 μ a) :=
  fun x t ↦ hirotaLinResidual_nonstPertOdd_of_cos_ne_zero α 0 μ a x t (by simp)

/-- The even perturbation `nonstPertEven` solves the linearized nonlocal Hirota equation around
`hirotaOneSolitonNonstSimp` (`κ = -1`) wherever `cosh[μ (x - i δ μ² t)] ≠ 0`. -/
theorem hirotaLinResidual_nonstPertEven (α δ μ a x t : ℝ)
    (hcosh : Complex.cosh ((μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) ≠
      0) :
    hirotaLinResidual α δ (-1) (hirotaOneSolitonNonstSimp α δ μ)
      (nonstPertEven α δ μ a) x t = 0 := by
  obtain ⟨hU, hU_conj⟩ := isOpen_cosh_ne_zero
  have hu_eq : ∀ ξ ∈ {w : ℂ | Complex.cosh w ≠ 0},
      deriv (deriv Complex.sech) ξ - 2 * ((-1 : ℝ) : ℂ) * Complex.sech ξ ^ 3 =
        Complex.sech ξ := fun ξ hξ ↦ by
    rw [Complex.deriv_deriv_sech hξ]; push_cast; ring
  have hx : (μ : ℂ) * coordZ δ μ x t ∈ {w : ℂ | Complex.cosh w ≠ 0} := by
    change Complex.cosh _ ≠ 0; rwa [coordZ_def]
  have hpc := parityConj_ansatz_on hU_conj (u := Complex.sech) (ψ := Complex.sech) 1
    (fun ξ _ ↦ Complex.sech_conj ξ) (fun ξ _ ↦ Complex.sech_neg ξ)
    (fun ξ _ ↦ Complex.sech_conj ξ) (fun ξ _ ↦ by rw [Complex.sech_neg]; simp)
    α δ μ a x t hx
  rw [show hirotaOneSolitonNonstSimp α δ μ = fun y s : ℝ ↦
        (μ : ℂ) * Complex.exp (Complex.I * α * μ ^ 2 * s) *
          Complex.sech ((μ : ℂ) * coordZ δ μ y s) from
      funext₂ fun y s ↦ by rw [hirotaOneSolitonNonstSimp_def, coordZ_def],
    show nonstPertEven α δ μ a = fun y s : ℝ ↦
        Complex.I * a * Complex.exp (Complex.I * α * μ ^ 2 * s) *
          Complex.sech ((μ : ℂ) * coordZ δ μ y s) from
      funext₂ fun y s ↦ by rw [nonstPertEven_def, coordZ_def]]
  exact hirotaLinResidual_eq_zero_of_cubicNLS_on α δ (-1) μ a hU contDiffOn_complex_sech hu_eq
    _ _ x t hx (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hpc.1 hpc.2

/-- The even perturbation `nonstPertEven` solves the linearized nonlocal Hirota equation globally
in `x` at any time `t` with `Real.cos (δ * μ³ * t) ≠ 0`. -/
theorem hirotaLinResidual_nonstPertEven_of_cos_ne_zero (α δ μ a x t : ℝ)
    (hcos : Real.cos (δ * μ ^ 3 * t) ≠ 0) :
    hirotaLinResidual α δ (-1) (hirotaOneSolitonNonstSimp α δ μ)
      (nonstPertEven α δ μ a) x t = 0 :=
  hirotaLinResidual_nonstPertEven α δ μ a x t
    (by simpa [coordZ_def] using cosh_coordZ_ne_zero_of_cos_ne_zero hcos x)

/-- In the nonlocal NLS reduction (`δ = 0`), `nonstPertEven` solves the linearized equation
everywhere on `ℝ × ℝ`. -/
theorem isHirotaLinSol_nonstPertEven_nls (α μ a : ℝ) :
    IsHirotaLinSol α 0 (-1) (hirotaOneSolitonNonstSimp α 0 μ) (nonstPertEven α 0 μ a) :=
  fun x t ↦ hirotaLinResidual_nonstPertEven_of_cos_ne_zero α 0 μ a x t (by simp)

private lemma tendsto_exp_neg_abs_mul {μ : ℝ} (hμ : μ ≠ 0) :
    Tendsto (fun x : ℝ ↦ Real.exp (-|μ * x|)) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ Real.exp (-|μ * x|)) atBot (𝓝 0) := by
  have heq : (fun x : ℝ ↦ Real.exp (-|μ * x|)) = fun x : ℝ ↦ Real.exp (-(|μ| * |x|)) := by
    ext x; rw [abs_mul]
  rw [heq]
  exact ⟨Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_abs_atTop_atTop.const_mul_atTop (abs_pos.mpr hμ))),
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_abs_atBot_atTop.const_mul_atTop (abs_pos.mpr hμ)))⟩

private lemma norm_nonstPertEven_le (α δ μ a x t : ℝ) (hcos : Real.cos (δ * μ ^ 3 * t) ≠ 0) :
    ‖nonstPertEven α δ μ a x t‖ ≤
      (|a| * (4 / |Real.cos (-(δ * μ ^ 3 * t))|)) * Real.exp (-|μ * x|) := by
  have hv : Real.cos (-(δ * μ ^ 3 * t)) ≠ 0 := by simpa [Real.cos_neg] using hcos
  have hpeq : Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) =
      Complex.exp (((α * μ ^ 2 * t : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
  rw [nonstPertEven_def, coordZ_eq_ofReal_add_im, hpeq, norm_mul, norm_mul, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I _, mul_one]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left
    (Complex.norm_sech_add_le (μ * x) (-(δ * μ ^ 3 * t)) hv) (abs_nonneg a)

private lemma norm_nonstPertOdd_le (α δ μ a x t : ℝ) (hcos : Real.cos (δ * μ ^ 3 * t) ≠ 0) :
    ‖nonstPertOdd α δ μ a x t‖ ≤
      (|a| * (4 / |Real.cos (-(δ * μ ^ 3 * t))|) *
        (Real.cosh 1 / |Real.cos (-(δ * μ ^ 3 * t))| + 8)) * Real.exp (-|μ * x|) := by
  have hv : Real.cos (-(δ * μ ^ 3 * t)) ≠ 0 := by simpa [Real.cos_neg] using hcos
  rw [show ‖nonstPertOdd α δ μ a x t‖ = ‖nonstPertEven α δ μ a x t‖ *
      ‖Complex.tanh (((μ * x : ℝ) : ℂ) + (-(δ * μ ^ 3 * t) : ℝ) * Complex.I)‖ by
    rw [nonstPertOdd_def, nonstPertEven_def, coordZ_eq_ofReal_add_im, norm_mul]]
  exact (mul_le_mul (norm_nonstPertEven_le α δ μ a x t hcos)
    (Complex.norm_tanh_add_le (μ * x) (-(δ * μ ^ 3 * t)) hv) (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

private lemma tendsto_norm_bound {f : ℝ → ℂ} {μ C : ℝ} (hμ : μ ≠ 0)
    (hle : ∀ x, ‖f x‖ ≤ C * Real.exp (-|μ * x|)) :
    Tendsto (fun x : ℝ ↦ ‖f x‖) atTop (𝓝 0) ∧ Tendsto (fun x : ℝ ↦ ‖f x‖) atBot (𝓝 0) := by
  have hb := tendsto_exp_neg_abs_mul hμ
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hb.1.const_mul C) (fun _ ↦ norm_nonneg _) hle,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hb.2.const_mul C) (fun _ ↦ norm_nonneg _) hle⟩

/-- Asymptotic decay of `nonstPertEven` as `x → +∞` (`arXiv:2112.12206v1`, line 192). -/
theorem tendsto_norm_nonstPertEven_atTop (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (a t : ℝ)
    (hcos : Real.cos (δ * μ ^ 3 * t) ≠ 0) :
    Tendsto (fun x : ℝ ↦ ‖nonstPertEven α δ μ a x t‖) atTop (𝓝 0) :=
  (tendsto_norm_bound hμ (fun x ↦ norm_nonstPertEven_le α δ μ a x t hcos)).1

/-- Asymptotic decay of `nonstPertEven` as `x → -∞` (`arXiv:2112.12206v1`, line 192). -/
theorem tendsto_norm_nonstPertEven_atBot (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (a t : ℝ)
    (hcos : Real.cos (δ * μ ^ 3 * t) ≠ 0) :
    Tendsto (fun x : ℝ ↦ ‖nonstPertEven α δ μ a x t‖) atBot (𝓝 0) :=
  (tendsto_norm_bound hμ (fun x ↦ norm_nonstPertEven_le α δ μ a x t hcos)).2

/-- Asymptotic decay of `nonstPertOdd` as `x → +∞` (`arXiv:2112.12206v1`, line 192). -/
theorem tendsto_norm_nonstPertOdd_atTop (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (a t : ℝ)
    (hcos : Real.cos (δ * μ ^ 3 * t) ≠ 0) :
    Tendsto (fun x : ℝ ↦ ‖nonstPertOdd α δ μ a x t‖) atTop (𝓝 0) :=
  (tendsto_norm_bound hμ (fun x ↦ norm_nonstPertOdd_le α δ μ a x t hcos)).1

/-- Asymptotic decay of `nonstPertOdd` as `x → -∞` (`arXiv:2112.12206v1`, line 192). -/
theorem tendsto_norm_nonstPertOdd_atBot (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (a t : ℝ)
    (hcos : Real.cos (δ * μ ^ 3 * t) ≠ 0) :
    Tendsto (fun x : ℝ ↦ ‖nonstPertOdd α δ μ a x t‖) atBot (𝓝 0) :=
  (tendsto_norm_bound hμ (fun x ↦ norm_nonstPertOdd_le α δ μ a x t hcos)).2

private lemma eq_zero_of_ofReal_add_ofReal_mul_I {a b : ℝ}
    (h : (a : ℂ) + (b : ℂ) * Complex.I = 0) : a = 0 ∧ b = 0 :=
  ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩

private lemma time_zero_diff_pieces (α δ μ x : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ ↦
        Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (s : ℂ))) 0 ∧
      DifferentiableAt ℝ (fun s : ℝ ↦
        Complex.sech ((μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (s : ℂ)))) 0 ∧
      DifferentiableAt ℝ (fun s : ℝ ↦
        Complex.tanh ((μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (s : ℂ)))) 0 := by
  have hc : Complex.cosh ((μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 *
      ((0 : ℝ) : ℂ))) ≠ 0 := by
    simpa [coordZ_def] using
      cosh_coordZ_ne_zero_of_cos_ne_zero (δ := δ) (μ := μ) (t := 0) (by simp) x
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 0 := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hl : HasDerivAt (fun s : ℝ ↦
      (μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (s : ℂ)))
      (-Complex.I * (δ : ℂ) * (μ : ℂ) ^ 3) 0 := by
    convert ((hasDerivAt_const 0 (x : ℂ)).sub
      (h1.const_mul (Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2))).const_mul (μ : ℂ) using 1
    ring
  refine ⟨(h1.const_mul (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2)).cexp.differentiableAt, ?_, ?_⟩
  · exact ((Complex.hasDerivAt_sech hc).scomp (0 : ℝ) hl).differentiableAt
  · exact ((Complex.hasDerivAt_tanh hc).scomp (0 : ℝ) hl).differentiableAt

private lemma nonstSimp_space_zero (α δ μ : ℝ) :
    (fun y : ℝ ↦ hirotaOneSolitonNonstSimp α δ μ y 0) =
      fun y : ℝ ↦ (μ : ℂ) * (Real.sech (μ * y) : ℂ) := by
  ext y; rw [hirotaOneSolitonNonstSimp_def, Complex.ofReal_sech]
  simp only [Complex.ofReal_zero, mul_zero, sub_zero, Complex.exp_zero, mul_one,
    Complex.ofReal_mul]

private lemma nonstSimp_zero_setup (α δ μ x : ℝ) :
    ContDiff ℝ 3 (fun y ↦ hirotaOneSolitonNonstSimp α δ μ y 0) ∧
      DifferentiableAt ℝ (fun s ↦ hirotaOneSolitonNonstSimp α δ μ x s) 0 ∧
      hirotaOneSolitonNonstSimp α δ μ x 0 = (μ : ℂ) * (Real.sech (μ * x) : ℂ) ∧
      parityConj (hirotaOneSolitonNonstSimp α δ μ) x 0 = (μ : ℂ) * (Real.sech (μ * x) : ℂ) ∧
      dxC (hirotaOneSolitonNonstSimp α δ μ) x 0 =
        -(μ : ℂ) ^ 2 * (Real.sech (μ * x) : ℂ) * (Real.tanh (μ * x) : ℂ) := by
  have hlin : HasDerivAt (fun y : ℝ ↦ μ * y) μ x := by
    simpa using (hasDerivAt_id x).const_mul μ
  obtain ⟨hp, hs, _⟩ := time_zero_diff_pieces α δ μ x
  refine ⟨?_, ?_, congrFun (nonstSimp_space_zero α δ μ) x, ?_, ?_⟩
  · rw [nonstSimp_space_zero α δ μ]
    exact contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sech.comp (contDiff_const.mul contDiff_id)))
  · rw [show (fun s : ℝ ↦ hirotaOneSolitonNonstSimp α δ μ x s) = fun s : ℝ ↦ (μ : ℂ) *
        Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (s : ℂ)) *
        Complex.sech ((μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (s : ℂ))) from
      funext (hirotaOneSolitonNonstSimp_def α δ μ x)]
    exact (hp.const_mul (μ : ℂ)).mul hs
  · rw [parityConj_def, congrFun (nonstSimp_space_zero α δ μ) (-x), mul_neg, Real.sech_neg,
      map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  · have hd : HasDerivAt (fun y : ℝ ↦ (μ : ℂ) * (Real.sech (μ * y) : ℂ))
        ((μ : ℂ) * ((-Real.sech (μ * x) * Real.tanh (μ * x) * μ : ℝ) : ℂ)) x :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        ((Real.hasDerivAt_sech (μ * x)).comp x hlin)).const_mul (μ : ℂ)
    rw [dxC_def, nonstSimp_space_zero α δ μ, hd.deriv]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]; ring

/-- `nonstPertOdd` is a genuine perturbation, not a symmetry (`arXiv:2112.12206v1`, line 205):
for `μ ≠ 0`, `a ≠ 0`, `ε ≠ 0`, and `(α, δ) ≠ (0, 0)`, `q_nonst,s^(1) + ε σ_o` fails to solve
the nonlocal Hirota PDE at `(x, t) = (1 / μ, 0)`. -/
theorem not_isHirotaSol_add_nonstPertOdd (α δ μ a ε : ℝ) (hμ : μ ≠ 0) (ha : a ≠ 0) (hε : ε ≠ 0)
    (hpar : α ≠ 0 ∨ δ ≠ 0) :
    ¬ IsHirotaSol α δ (-1)
      (fun x t ↦ hirotaOneSolitonNonstSimp α δ μ x t + (ε : ℂ) * nonstPertOdd α δ μ a x t) := by
  intro hsol
  set q₀ := hirotaOneSolitonNonstSimp α δ μ
  set σ := nonstPertOdd α δ μ a
  set x : ℝ := 1 / μ
  obtain ⟨hq₀x, hq₀t, hq0v, hq0c, hdx_q₀⟩ := nonstSimp_zero_setup α δ μ x
  obtain ⟨hp, hs, ht⟩ := time_zero_diff_pieces α δ μ x
  have hσ_space : (fun y : ℝ ↦ σ y 0) =
      fun y : ℝ ↦ Complex.I * (a : ℂ) * ((Real.sech (μ * y) * Real.tanh (μ * y) : ℝ) : ℂ) := by
    ext y; dsimp only [σ]; rw [nonstPertOdd_def]
    simp only [Complex.ofReal_zero, mul_zero, sub_zero, Complex.exp_zero, mul_one,
      ← Complex.ofReal_mul, ← Complex.ofReal_sech, ← Complex.ofReal_tanh, mul_assoc]
  have hσx : ContDiff ℝ 3 (fun y ↦ σ y 0) := by
    rw [hσ_space]; exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((Real.contDiff_sech.comp (contDiff_const.mul contDiff_id)).mul
        (Real.contDiff_tanh.comp (contDiff_const.mul contDiff_id))))
  have hσt : DifferentiableAt ℝ (fun s ↦ σ x s) 0 := by
    rw [show (fun s : ℝ ↦ σ x s) = fun s : ℝ ↦ Complex.I * (a : ℂ) *
        Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (s : ℂ)) *
        Complex.sech ((μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (s : ℂ))) *
        Complex.tanh ((μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (s : ℂ))) from
      funext (nonstPertOdd_def α δ μ a x)]
    exact ((hp.const_mul (Complex.I * (a : ℂ))).mul hs).mul ht
  have hexp := hirotaResidual_add_smul α δ (-1) q₀ σ x 0 ε hq₀x hσx hq₀t hσt
  rw [hirotaResidual_hirotaOneSolitonNonstSimp_of_cos_ne_zero α δ μ x 0 (by simp),
    hirotaLinResidual_nonstPertOdd_of_cos_ne_zero α δ μ a x 0 (by simp),
    zero_add, mul_zero, zero_add, hsol x 0] at hexp
  have hμx : μ * x = 1 := mul_one_div_cancel hμ
  have hdx_σ : dxC σ x 0 =
      Complex.I * (a : ℂ) * (μ : ℂ) * ((Real.sech 1 : ℂ) * (2 * (Real.sech 1 : ℂ) ^ 2 - 1)) := by
    have hlin : HasDerivAt (fun y : ℝ ↦ μ * y) μ x := by
      simpa using (hasDerivAt_id x).const_mul μ
    have hd_st : HasDerivAt (fun y : ℝ ↦ Real.sech (μ * y) * Real.tanh (μ * y))
        (μ * (Real.sech (μ * x) * (2 * Real.sech (μ * x) ^ 2 - 1))) x := by
      refine (((Real.hasDerivAt_sech (μ * x)).comp x hlin).mul
        ((Real.hasDerivAt_tanh (μ * x)).comp x hlin)).congr_deriv ?_
      have hsd : 1 / Real.cosh (μ * x) ^ 2 = Real.sech (μ * x) ^ 2 := by
        rw [Real.sech_def, inv_pow, one_div]
      dsimp only [Function.comp_def]; rw [hsd]
      linear_combination (μ * Real.sech (μ * x)) * Real.one_sub_tanh_sq_eq_sech_sq (μ * x)
    have hd : HasDerivAt
        (fun y : ℝ ↦ Complex.I * (a : ℂ) * ((Real.sech (μ * y) * Real.tanh (μ * y) : ℝ) : ℂ))
        (Complex.I * (a : ℂ) * ((μ * (Real.sech (μ * x) *
          (2 * Real.sech (μ * x) ^ 2 - 1)) : ℝ) : ℂ)) x :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd_st).const_mul (Complex.I * (a : ℂ))
    rw [dxC_def, hσ_space, hd.deriv, hμx]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_one]; ring
  rw [hμx] at hq0v hq0c hdx_q₀
  have hσv : σ x 0 = Complex.I * (a : ℂ) * (Real.sech 1 : ℂ) * (Real.tanh 1 : ℂ) := by
    rw [congrFun hσ_space x, hμx, Complex.ofReal_mul]; ring
  have hσc : parityConj σ x 0 = Complex.I * (a : ℂ) * (Real.sech 1 : ℂ) * (Real.tanh 1 : ℂ) := by
    rw [parityConj_def, congrFun hσ_space (-x), mul_neg, hμx, Real.sech_neg, Real.tanh_neg,
      mul_neg, Complex.ofReal_neg, Complex.ofReal_mul]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
  set s : ℝ := Real.sech 1
  set th : ℝ := Real.tanh 1
  have hth2 : th ^ 2 = 1 - s ^ 2 := by linear_combination -Real.one_sub_tanh_sq_eq_sech_sq 1
  have hsplit : ((ε ^ 2 * (-6 * μ * a ^ 2 * s ^ 3 * th *
        (α * th + δ * μ * (3 - 5 * s ^ 2))) : ℝ) : ℂ) +
      ((ε ^ 3 * (2 * a ^ 3 * s ^ 3 * th ^ 2 *
        (-α * th + 3 * δ * μ * (2 * s ^ 2 - 1))) : ℝ) : ℂ) * Complex.I = 0 := by
    dsimp only [q₀, σ] at hexp hdx_σ hσv hσc
    rw [hexp, hq0v, hq0c, hσv, hσc, hdx_q₀, hdx_σ]
    have hIsq : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have hthc : (th : ℂ) ^ 2 = 1 - (s : ℂ) ^ 2 := by exact_mod_cast hth2
    have hthc3 : (th : ℂ) ^ 3 = (th : ℂ) * (1 - (s : ℂ) ^ 2) := by rw [pow_succ, hthc]; ring
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one]
    ring_nf; simp only [hIsq, hI3, hthc, hthc3]; ring
  obtain ⟨hre, him⟩ := eq_zero_of_ofReal_add_ofReal_mul_I hsplit
  have hs_ne : s ≠ 0 := (Real.sech_pos 1).ne'
  have hth_ne : th ≠ 0 := by
    dsimp only [th]; rw [← Real.tanh_zero]; exact (Real.tanh_strictMono one_pos).ne'
  have h1 : α * th + δ * μ * (3 - 5 * s ^ 2) = 0 :=
    (mul_eq_zero.mp (by linear_combination hre :
      (ε ^ 2 * (-6 * μ * a ^ 2 * s ^ 3 * th)) * (α * th + δ * μ * (3 - 5 * s ^ 2)) =
        0)).resolve_left
      (by simp [hε, hμ, ha, hs_ne, hth_ne])
  have h2 : -α * th + 3 * δ * μ * (2 * s ^ 2 - 1) = 0 :=
    (mul_eq_zero.mp (by linear_combination him :
      (ε ^ 3 * (2 * a ^ 3 * s ^ 3 * th ^ 2)) * (-α * th + 3 * δ * μ * (2 * s ^ 2 - 1)) =
        0)).resolve_left
      (by simp [hε, ha, hs_ne, hth_ne])
  have hδ0 : δ = 0 := by simpa [hμ, hs_ne] using (by linear_combination h1 + h2 : δ * μ * s ^ 2 = 0)
  have hα0 : α = 0 := by
    rw [hδ0, zero_mul, zero_mul, add_zero] at h1; simpa [hth_ne] using h1
  rcases hpar with hα | hδ <;> contradiction

/-- `nonstPertEven` is a genuine perturbation, not a symmetry (`arXiv:2112.12206v1`, line 205):
for `μ ≠ 0`, `a ≠ 0`, `ε ≠ 0`, and `(α, δ) ≠ (0, 0)`, `q_nonst,s^(1) + ε σ_e` fails to solve
the nonlocal Hirota PDE. -/
theorem not_isHirotaSol_add_nonstPertEven (α δ μ a ε : ℝ) (hμ : μ ≠ 0) (ha : a ≠ 0) (hε : ε ≠ 0)
    (hpar : α ≠ 0 ∨ δ ≠ 0) :
    ¬ IsHirotaSol α δ (-1)
      (fun x t ↦ hirotaOneSolitonNonstSimp α δ μ x t + (ε : ℂ) * nonstPertEven α δ μ a x t) := by
  intro hsol
  set q₀ := hirotaOneSolitonNonstSimp α δ μ
  set σ := nonstPertEven α δ μ a
  have hσ_space : (fun y : ℝ ↦ σ y 0) =
      fun y : ℝ ↦ Complex.I * (a : ℂ) * (Real.sech (μ * y) : ℂ) := by
    ext y; dsimp only [σ]; rw [nonstPertEven_def, Complex.ofReal_sech]
    simp only [Complex.ofReal_zero, mul_zero, sub_zero, Complex.exp_zero, mul_one,
      Complex.ofReal_mul]
  have hres_at : ∀ x : ℝ, 2 * ε ^ 2 * μ * a ^ 2 * Real.sech (μ * x) ^ 3 *
      (α + 3 * δ * μ * Real.tanh (μ * x)) = 0 := fun x ↦ by
    obtain ⟨hq₀x, hq₀t, hq0v, hq0c, hdx_q₀⟩ := nonstSimp_zero_setup α δ μ x
    obtain ⟨hp, hs, _⟩ := time_zero_diff_pieces α δ μ x
    have hσx : ContDiff ℝ 3 (fun y ↦ σ y 0) := by
      rw [hσ_space]; exact contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sech.comp (contDiff_const.mul contDiff_id)))
    have hσt : DifferentiableAt ℝ (fun s ↦ σ x s) 0 := by
      rw [show (fun s : ℝ ↦ σ x s) = fun s : ℝ ↦ Complex.I * (a : ℂ) *
          Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (s : ℂ)) *
          Complex.sech ((μ : ℂ) * ((x : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (s : ℂ))) from
        funext (nonstPertEven_def α δ μ a x)]
      exact (hp.const_mul (Complex.I * (a : ℂ))).mul hs
    have hexp := hirotaResidual_add_smul α δ (-1) q₀ σ x 0 ε hq₀x hσx hq₀t hσt
    rw [hirotaResidual_hirotaOneSolitonNonstSimp_of_cos_ne_zero α δ μ x 0 (by simp),
      hirotaLinResidual_nonstPertEven_of_cos_ne_zero α δ μ a x 0 (by simp),
      zero_add, mul_zero, zero_add, hsol x 0] at hexp
    have hlin : HasDerivAt (fun y : ℝ ↦ μ * y) μ x := by
      simpa using (hasDerivAt_id x).const_mul μ
    have hd : HasDerivAt (fun y : ℝ ↦ Complex.I * (a : ℂ) * (Real.sech (μ * y) : ℂ))
        (Complex.I * (a : ℂ) * ((-Real.sech (μ * x) * Real.tanh (μ * x) * μ : ℝ) : ℂ)) x :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        ((Real.hasDerivAt_sech (μ * x)).comp x hlin)).const_mul (Complex.I * (a : ℂ))
    have hdx_σ : dxC σ x 0 =
        -Complex.I * (a : ℂ) * (μ : ℂ) * (Real.sech (μ * x) : ℂ) * (Real.tanh (μ * x) : ℂ) := by
      rw [dxC_def, hσ_space, hd.deriv]; simp only [Complex.ofReal_mul, Complex.ofReal_neg]; ring
    have hσv : σ x 0 = Complex.I * (a : ℂ) * (Real.sech (μ * x) : ℂ) := congrFun hσ_space x
    have hσc : parityConj σ x 0 = -Complex.I * (a : ℂ) * (Real.sech (μ * x) : ℂ) := by
      rw [parityConj_def, congrFun hσ_space (-x), mul_neg, Real.sech_neg, map_mul, map_mul,
        Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    set s : ℝ := Real.sech (μ * x)
    set th : ℝ := Real.tanh (μ * x)
    have hsplit : ((2 * ε ^ 2 * μ * a ^ 2 * s ^ 3 * (α + 3 * δ * μ * th) : ℝ) : ℂ) +
        ((2 * ε ^ 3 * a ^ 3 * s ^ 3 * (α + 3 * δ * μ * th) : ℝ) : ℂ) * Complex.I = 0 := by
      dsimp only [q₀, σ] at hexp hdx_σ hσv hσc
      rw [hexp, hq0v, hq0c, hσv, hσc, hdx_q₀, hdx_σ]
      have hIsq : Complex.I ^ 2 = -1 := Complex.I_sq
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_neg,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      ring_nf; simp only [hIsq, hI3]; ring
    exact (eq_zero_of_ofReal_add_ofReal_mul_I hsplit).1
  by_cases hα : α = 0
  · have hδ : δ ≠ 0 := hpar.resolve_left (not_not.mpr hα)
    have h1 := hres_at (1 / μ); rw [mul_one_div_cancel hμ, hα, zero_add] at h1
    have hth_ne : Real.tanh 1 ≠ 0 := by
      rw [← Real.tanh_zero]; exact (Real.tanh_strictMono one_pos).ne'
    simp [hε, hμ, ha, hδ, (Real.sech_pos 1).ne', hth_ne] at h1
  · have h0 := hres_at 0
    rw [mul_zero, Real.sech_zero, Real.tanh_zero, mul_zero, add_zero] at h0
    simp [hε, hμ, ha, hα] at h0

/-! ### Nonlocal charges and energies of unperturbed and perturbed rogue waves -/

private lemma cos_im_of_cos_ne_zero {δ μ t : ℝ} (hcos : Real.cos (δ * μ ^ 3 * t) ≠ 0) :
    Real.cos (-Complex.I * (δ : ℂ) * (μ : ℂ) ^ 3 * (t : ℂ)).im ≠ 0 := by
  have hb : (-Complex.I * (δ : ℂ) * (μ : ℂ) ^ 3 * (t : ℂ)).im = -(δ * μ ^ 3 * t) := by
    rw [show -Complex.I * (δ : ℂ) * (μ : ℂ) ^ 3 * (t : ℂ) =
      ((-(δ * μ ^ 3 * t) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rwa [hb, Real.cos_neg]

private lemma nonst_line_setup (α δ μ t : ℝ) (hcos : Real.cos (δ * μ ^ 3 * t) ≠ 0) :
    let b : ℂ := -Complex.I * (δ : ℂ) * (μ : ℂ) ^ 3 * (t : ℂ)
    let E : ℂ := Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))
    let Em : ℂ := Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))
    let S : ℝ → ℂ := fun y ↦ Complex.sech ((μ : ℂ) * (y : ℂ) + b)
    let T : ℝ → ℂ := fun y ↦ Complex.tanh ((μ : ℂ) * (y : ℂ) + b)
    E * Em = 1 ∧
      (∀ y, hirotaOneSolitonNonstSimp α δ μ y t = (μ : ℂ) * E * S y) ∧
      (∀ y, parityConj (hirotaOneSolitonNonstSimp α δ μ) y t = (μ : ℂ) * Em * S y) ∧
      (∀ (a : ℝ) (y : ℝ), nonstPertEven α δ μ a y t = Complex.I * (a : ℂ) * E * S y) ∧
      (∀ (a : ℝ) (y : ℝ), parityConj (nonstPertEven α δ μ a) y t =
        -Complex.I * (a : ℂ) * Em * S y) ∧
      (∀ (a : ℝ) (y : ℝ), nonstPertOdd α δ μ a y t = Complex.I * (a : ℂ) * E * (S y * T y)) ∧
      (∀ (a : ℝ) (y : ℝ), parityConj (nonstPertOdd α δ μ a) y t =
        Complex.I * (a : ℂ) * Em * (S y * T y)) ∧
      (∀ y, HasDerivAt S (-(μ : ℂ) * S y * T y) y) ∧
      (∀ y, HasDerivAt (fun z ↦ S z * T z) ((μ : ℂ) * (2 * S y ^ 3 - S y)) y) := by
  intro b E Em S T
  have hb : Real.cos b.im ≠ 0 := cos_im_of_cos_ne_zero hcos
  have hc : ∀ y : ℝ, Complex.cosh ((μ : ℂ) * (y : ℂ) + b) ≠ 0 := fun y ↦
    Complex.cosh_ne_zero_of_cos_im_ne_zero (by
      simpa [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using hb)
  have harg : ∀ y : ℝ, (μ : ℂ) * ((y : ℂ) - Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) =
      (μ : ℂ) * (y : ℂ) + b := fun y ↦ by dsimp only [b]; ring
  have hconj_arg : ∀ y : ℝ, starRingEnd ℂ ((μ : ℂ) * ((-y : ℝ) : ℂ) + b) =
      -((μ : ℂ) * (y : ℂ) + b) := fun y ↦ by
    dsimp only [b]; simp only [map_add, map_mul, map_neg, map_pow, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_neg]; ring
  have hs_conj : ∀ y : ℝ, starRingEnd ℂ (S (-y)) = S y := fun y ↦ by
    dsimp only [S]; rw [← Complex.sech_conj, hconj_arg, Complex.sech_neg]
  have ht_conj : ∀ y : ℝ, starRingEnd ℂ (T (-y)) = -T y := fun y ↦ by
    dsimp only [T]; rw [← complex_tanh_conj, hconj_arg, complex_tanh_neg]
  have hE_conj : starRingEnd ℂ E = Em := by
    dsimp only [E, Em]; rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]
  have hl : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ (μ : ℂ) * (z : ℂ) + b) (μ : ℂ) y := fun y ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ (z : ℂ)) 1 y := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    exact ((h1.const_mul (μ : ℂ)).add_const b).congr_deriv (by ring)
  have hS : ∀ y, HasDerivAt S (-(μ : ℂ) * S y * T y) y := fun y ↦ by
    refine ((Complex.hasDerivAt_sech (hc y)).scomp y (hl y)).congr_deriv ?_
    dsimp only [S, T]; simp only [smul_eq_mul]; ring
  have hT : ∀ y, HasDerivAt T ((μ : ℂ) * S y ^ 2) y := fun y ↦ by
    refine ((Complex.hasDerivAt_tanh (hc y)).scomp y (hl y)).congr_deriv ?_
    dsimp only [S, T]; simp only [smul_eq_mul]
  have hST : ∀ y, HasDerivAt (fun z ↦ S z * T z) ((μ : ℂ) * (2 * S y ^ 3 - S y)) y := fun y ↦ by
    refine ((hS y).mul (hT y)).congr_deriv ?_
    have hpy : T y ^ 2 = 1 - S y ^ 2 := by
      linear_combination -Complex.one_sub_tanh_sq_eq_sech_sq (hc y)
    linear_combination ((μ : ℂ) * S y) * (-hpy)
  exact ⟨by dsimp only [E, Em]; rw [← Complex.exp_add]; simp,
    fun y ↦ by rw [hirotaOneSolitonNonstSimp_def, harg],
    fun y ↦ by rw [parityConj_def, hirotaOneSolitonNonstSimp_def, harg, map_mul, map_mul,
      Complex.conj_ofReal, hE_conj, hs_conj],
    fun a y ↦ by rw [nonstPertEven_def, harg],
    fun a y ↦ by rw [parityConj_def, nonstPertEven_def, harg, map_mul, map_mul, map_mul,
      Complex.conj_I, Complex.conj_ofReal, hE_conj, hs_conj],
    fun a y ↦ by rw [nonstPertOdd_def, harg]; dsimp only [E, S, T]; ring,
    fun a y ↦ by rw [parityConj_def, nonstPertOdd_def, harg, map_mul, map_mul, map_mul, map_mul,
      Complex.conj_I, Complex.conj_ofReal, hE_conj, hs_conj, ht_conj]; ring,
    hS, hST⟩

private lemma dxC_const_mul_fun {q : ℝ → ℝ → ℂ} {f : ℝ → ℂ} {c : ℂ} {t : ℝ}
    (hq : ∀ y, q y t = c * f y) :
    (∀ x, dxC q x t = c * deriv f x) ∧ (∀ x, dxC2 q x t = c * deriv (deriv f) x) ∧
      (∀ x, dxC3 q x t = c * deriv (deriv (deriv f)) x) := by
  have h1 : ∀ x, dxC q x t = c * deriv f x := fun x ↦ by
    rw [dxC_def, funext hq, deriv_const_mul_field]
  have h2 : ∀ x, dxC2 q x t = c * deriv (deriv f) x := fun x ↦ by
    rw [dxC2_def, dxC_def, funext h1, deriv_const_mul_field]
  exact ⟨h1, h2, fun x ↦ by rw [dxC3_def, dxC_def, funext h2, deriv_const_mul_field]⟩

private lemma deriv2_sech_of_deriv {S T : ℝ → ℂ} {μ : ℝ}
    (hS : ∀ y, HasDerivAt S (-(μ : ℂ) * S y * T y) y)
    (hST : ∀ y, HasDerivAt (fun z ↦ S z * T z) ((μ : ℂ) * (2 * S y ^ 3 - S y)) y) (y : ℝ) :
    deriv (deriv S) y = (μ : ℂ) ^ 2 * (S y - 2 * S y ^ 3) := by
  rw [show deriv S = fun z ↦ -(μ : ℂ) * (S z * T z) from funext fun z ↦ by
    rw [(hS z).deriv]; ring, deriv_const_mul_field, (hST y).deriv]; ring

private lemma hirotaHamDensity_const_mul_eq (α δ : ℝ) {q : ℝ → ℝ → ℂ} {f : ℝ → ℂ}
    {c₁ c₂ : ℂ} {t : ℝ} (hq : ∀ y, q y t = c₁ * f y)
    (hpc : ∀ y, parityConj q y t = c₂ * f y) (x : ℝ) :
    hirotaHamDensity α δ (-1) q x t =
      -(α : ℂ) * (c₁ * c₂) * ((c₁ * c₂) * f x ^ 4 + f x * deriv (deriv f) x) := by
  obtain ⟨h1, h2, h3⟩ := dxC_const_mul_fun hq
  obtain ⟨hp1, hp2, hp3⟩ := dxC_const_mul_fun hpc
  rw [hirotaHamDensity_def, hq x, hpc x, h1 x, h2 x, h3 x, hp1 x, hp2 x, hp3 x]
  push_cast; ring

/-- Zeroth nonlocal charge `I₀(q_{nonst,s}^{(1)}) = 2 |μ|` (`arXiv:2112.12206v1`, eq. (212)). -/
theorem nonlocalCharge0_hirotaOneSolitonNonstSimp (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (t : ℝ)
    (hcos : Real.cos (δ * μ ^ 3 * t) ≠ 0) :
    nonlocalCharge0 (hirotaOneSolitonNonstSimp α δ μ) t = 2 * ((|μ| : ℝ) : ℂ) := by
  obtain ⟨hEE, hq, hpc, _, _, _, _, _, _⟩ := nonst_line_setup α δ μ t hcos
  set b : ℂ := -Complex.I * (δ : ℂ) * (μ : ℂ) ^ 3 * (t : ℂ)
  have hb : Real.cos b.im ≠ 0 := cos_im_of_cos_ne_zero hcos
  rw [nonlocalCharge0_def, show (fun x : ℝ ↦
      chargeDensity0 (hirotaOneSolitonNonstSimp α δ μ) x t) = fun x : ℝ ↦ (μ : ℂ) ^ 2 *
        Complex.sech ((μ : ℂ) * (x : ℂ) + b) ^ 2 from funext fun x ↦ by
      rw [chargeDensity0_def, hq x, hpc x]
      linear_combination ((μ : ℂ) ^ 2 * Complex.sech ((μ : ℂ) * (x : ℂ) + b) ^ 2) * hEE,
    integral_const_mul, Complex.integral_sech_sq hμ b hb]
  have habs : ((|μ| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hμ)
  have hμ2 : (μ : ℂ) ^ 2 = ((|μ| : ℝ) : ℂ) ^ 2 := by exact_mod_cast (sq_abs μ).symm
  rw [hμ2]; field_simp [habs]

/-- First nonlocal charge `I₁(q_{nonst,s}^{(1)}) = 0` (`arXiv:2112.12206v1`, eq. (213)). -/
theorem nonlocalCharge1_hirotaOneSolitonNonstSimp (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (t : ℝ)
    (hcos : Real.cos (δ * μ ^ 3 * t) ≠ 0) :
    nonlocalCharge1 (hirotaOneSolitonNonstSimp α δ μ) t = 0 := by
  obtain ⟨hEE, hq, hpc, _, _, _, _, hS, _⟩ := nonst_line_setup α δ μ t hcos
  obtain ⟨h1, _, _⟩ := dxC_const_mul_fun hpc
  set b : ℂ := -Complex.I * (δ : ℂ) * (μ : ℂ) ^ 3 * (t : ℂ)
  have hb : Real.cos b.im ≠ 0 := cos_im_of_cos_ne_zero hcos
  rw [nonlocalCharge1_def, show (fun x : ℝ ↦
      chargeDensity1 (hirotaOneSolitonNonstSimp α δ μ) x t) = fun x : ℝ ↦ (μ : ℂ) ^ 3 *
        (Complex.sech ((μ : ℂ) * (x : ℂ) + b) ^ 2 * Complex.tanh ((μ : ℂ) * (x : ℂ) + b)) from
      funext fun x ↦ by
        rw [chargeDensity1_def, hq x, h1 x, (hS x).deriv]
        linear_combination ((μ : ℂ) ^ 3 * Complex.sech ((μ : ℂ) * (x : ℂ) + b) ^ 2 *
          Complex.tanh ((μ : ℂ) * (x : ℂ) + b)) * hEE,
    integral_const_mul, Complex.integral_sech_pow_mul_tanh hμ b hb (k := 2) (by omega), mul_zero]

/-- Second nonlocal charge `I₂(q_{nonst,s}^{(1)}) = -2 |μ|³` (`arXiv:2112.12206v1`, eq. (214)). -/
theorem nonlocalCharge2_hirotaOneSolitonNonstSimp (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (t : ℝ)
    (hcos : Real.cos (δ * μ ^ 3 * t) ≠ 0) :
    nonlocalCharge2 (hirotaOneSolitonNonstSimp α δ μ) t = -2 * ((|μ| : ℝ) : ℂ) ^ 3 := by
  obtain ⟨hEE, hq, hpc, _, _, _, _, hS, hST⟩ := nonst_line_setup α δ μ t hcos
  obtain ⟨_, h2, _⟩ := dxC_const_mul_fun hpc
  set b : ℂ := -Complex.I * (δ : ℂ) * (μ : ℂ) ^ 3 * (t : ℂ)
  set S : ℝ → ℂ := fun y ↦ Complex.sech ((μ : ℂ) * (y : ℂ) + b)
  set E : ℂ := Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))
  set Em : ℂ := Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))
  have hb : Real.cos b.im ≠ 0 := cos_im_of_cos_ne_zero hcos
  have hint2 := (Complex.integrable_sech_pow hμ b hb (k := 2) (by omega)).const_mul ((μ : ℂ) ^ 4)
  have hint4 := (Complex.integrable_sech_pow hμ b hb (k := 4) (by omega)).const_mul
    (3 * (μ : ℂ) ^ 4)
  rw [nonlocalCharge2_def, show (fun x : ℝ ↦
      chargeDensity2 (hirotaOneSolitonNonstSimp α δ μ) x t) = fun x : ℝ ↦
        (μ : ℂ) ^ 4 * S x ^ 2 - 3 * (μ : ℂ) ^ 4 * S x ^ 4 from funext fun x ↦ by
      rw [chargeDensity2_def, hq x, hpc x, h2 x, deriv2_sech_of_deriv hS hST x]
      linear_combination ((μ : ℂ) ^ 4 * (S x ^ 2 - 2 * S x ^ 4) -
        (μ : ℂ) ^ 4 * S x ^ 4 * (E * Em + 1)) * hEE,
    integral_sub hint2 hint4, integral_const_mul, integral_const_mul,
    Complex.integral_sech_sq hμ b hb, Complex.integral_sech_pow_four hμ b hb]
  have habs : ((|μ| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hμ)
  have hμ2 : (μ : ℂ) ^ 2 = ((|μ| : ℝ) : ℂ) ^ 2 := by exact_mod_cast (sq_abs μ).symm
  have hμ4 : (μ : ℂ) ^ 4 = ((|μ| : ℝ) : ℂ) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hμ2, ← pow_mul]
  rw [hμ4]; field_simp [habs]; ring

/-- Energy of the unperturbed nonstandard rogue wave and even perturbation
`E(q_{nonst,s}^{(1)} + σ_e)` (`arXiv:2112.12206v1`, eqs. (218) and (225) with `a = ε`). -/
theorem hirotaEnergy_add_nonstPertEven (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (ε t : ℝ)
    (hcos : Real.cos (δ * μ ^ 3 * t) ≠ 0) :
    hirotaEnergy α δ (-1)
        (fun x s ↦ hirotaOneSolitonNonstSimp α δ μ x s + nonstPertEven α δ μ ε x s) t =
      -(2 / 3 : ℂ) * (α : ℂ) * ((|μ| : ℝ) : ℂ) ^ 3 -
        (α : ℂ) * (2 * ((|μ| : ℝ) : ℂ) * (ε : ℂ) ^ 2 +
          (4 : ℂ) / (3 * ((|μ| : ℝ) : ℂ)) * (ε : ℂ) ^ 4) := by
  obtain ⟨hEE, hq, hpc, hσ, hσpc, _, _, hS, hST⟩ := nonst_line_setup α δ μ t hcos
  set b : ℂ := -Complex.I * (δ : ℂ) * (μ : ℂ) ^ 3 * (t : ℂ)
  set E : ℂ := Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))
  set Em : ℂ := Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))
  set S : ℝ → ℂ := fun y ↦ Complex.sech ((μ : ℂ) * (y : ℂ) + b)
  let c₁ : ℂ := ((μ : ℂ) + Complex.I * (ε : ℂ)) * E
  let c₂ : ℂ := ((μ : ℂ) - Complex.I * (ε : ℂ)) * Em
  have hcc : c₁ * c₂ = (μ : ℂ) ^ 2 + (ε : ℂ) ^ 2 := by
    dsimp only [c₁, c₂]; have hIsq : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (((μ : ℂ) + Complex.I * (ε : ℂ)) * ((μ : ℂ) - Complex.I * (ε : ℂ))) * hEE -
      (ε : ℂ) ^ 2 * hIsq
  have hqf : ∀ y, hirotaOneSolitonNonstSimp α δ μ y t + nonstPertEven α δ μ ε y t = c₁ * S y :=
    fun y ↦ by rw [hq y, hσ ε y]; dsimp only [c₁]; ring
  have hpcf : ∀ y, parityConj (fun x s ↦
      hirotaOneSolitonNonstSimp α δ μ x s + nonstPertEven α δ μ ε x s) y t = c₂ * S y :=
    fun y ↦ by rw [parityConj_add, hpc y, hσpc ε y]; dsimp only [c₂]; ring
  have hb : Real.cos b.im ≠ 0 := cos_im_of_cos_ne_zero hcos
  have hint2 := (Complex.integrable_sech_pow hμ b hb (k := 2) (by omega)).const_mul ((μ : ℂ) ^ 2)
  have hint4 := (Complex.integrable_sech_pow hμ b hb (k := 4) (by omega)).const_mul
    ((ε : ℂ) ^ 2 - (μ : ℂ) ^ 2)
  rw [hirotaEnergy_def, show (fun x : ℝ ↦ hirotaHamDensity α δ (-1)
      (fun y s ↦ hirotaOneSolitonNonstSimp α δ μ y s + nonstPertEven α δ μ ε y s) x t) =
      fun x : ℝ ↦ (-(α : ℂ) * ((μ : ℂ) ^ 2 + (ε : ℂ) ^ 2)) *
        ((μ : ℂ) ^ 2 * S x ^ 2 + ((ε : ℂ) ^ 2 - (μ : ℂ) ^ 2) * S x ^ 4) from funext fun x ↦ by
      rw [hirotaHamDensity_const_mul_eq α δ hqf hpcf x, hcc, deriv2_sech_of_deriv hS hST x]; ring,
    integral_const_mul, integral_add hint2 hint4, integral_const_mul, integral_const_mul,
    Complex.integral_sech_sq hμ b hb, Complex.integral_sech_pow_four hμ b hb]
  have habs : ((|μ| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hμ)
  have hμ2 : (μ : ℂ) ^ 2 = ((|μ| : ℝ) : ℂ) ^ 2 := by exact_mod_cast (sq_abs μ).symm
  rw [hμ2]; field_simp [habs]; ring

/-- Energy of the unperturbed nonstandard rogue wave `E(q_{nonst,s}^{(1)}) = -2/3 α |μ|³`
(`arXiv:2112.12206v1`, eq. (218)). -/
theorem hirotaEnergy_hirotaOneSolitonNonstSimp (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (t : ℝ)
    (hcos : Real.cos (δ * μ ^ 3 * t) ≠ 0) :
    hirotaEnergy α δ (-1) (hirotaOneSolitonNonstSimp α δ μ) t =
      -(2 / 3 : ℂ) * (α : ℂ) * ((|μ| : ℝ) : ℂ) ^ 3 := by
  simpa [nonstPertEven_def] using hirotaEnergy_add_nonstPertEven α δ hμ 0 t hcos

/-- Energy of the odd-perturbed nonstandard rogue wave `E(q_{nonst,s}^{(1)} + σ_o)`
(`arXiv:2112.12206v1`, eq. (224) with `a = ε`). -/
theorem hirotaEnergy_add_nonstPertOdd (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (ε t : ℝ)
    (hcos : Real.cos (δ * μ ^ 3 * t) ≠ 0) :
    hirotaEnergy α δ (-1)
        (fun x s ↦ hirotaOneSolitonNonstSimp α δ μ x s + nonstPertOdd α δ μ ε x s) t =
      -(2 / 3 : ℂ) * (α : ℂ) * ((|μ| : ℝ) : ℂ) ^ 3 +
        (α : ℂ) * ((2 / 3 : ℂ) * ((|μ| : ℝ) : ℂ) * (ε : ℂ) ^ 2 -
          (4 : ℂ) / (35 * ((|μ| : ℝ) : ℂ)) * (ε : ℂ) ^ 4) := by
  obtain ⟨hEE, hq, hpc, _, _, hσ, hσpc, hS, hST⟩ := nonst_line_setup α δ μ t hcos
  set b : ℂ := -Complex.I * (δ : ℂ) * (μ : ℂ) ^ 3 * (t : ℂ)
  set E : ℂ := Complex.exp (Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))
  set Em : ℂ := Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))
  set S : ℝ → ℂ := fun y ↦ Complex.sech ((μ : ℂ) * (y : ℂ) + b)
  set T : ℝ → ℂ := fun y ↦ Complex.tanh ((μ : ℂ) * (y : ℂ) + b)
  let f : ℝ → ℂ := fun y ↦ (μ : ℂ) * S y + Complex.I * (ε : ℂ) * (S y * T y)
  have hqf : ∀ y, hirotaOneSolitonNonstSimp α δ μ y t + nonstPertOdd α δ μ ε y t = E * f y :=
    fun y ↦ by rw [hq y, hσ ε y]; dsimp only [f]; ring
  have hpcf : ∀ y, parityConj (fun x s ↦
      hirotaOneSolitonNonstSimp α δ μ x s + nonstPertOdd α δ μ ε x s) y t = Em * f y :=
    fun y ↦ by rw [parityConj_add, hpc y, hσpc ε y]; dsimp only [f]; ring
  have hd2f : ∀ y, deriv (deriv f) y =
      (μ : ℂ) ^ 3 * (S y - 2 * S y ^ 3) +
        Complex.I * (ε : ℂ) * (μ : ℂ) ^ 2 * (S y * T y - 6 * S y ^ 3 * T y) := fun y ↦ by
    have hdf : deriv f = fun z ↦ -(μ : ℂ) ^ 2 * (S z * T z) +
        Complex.I * (ε : ℂ) * (μ : ℂ) * (2 * S z ^ 3 - S z) := funext fun z ↦ by
      have hd := ((hS z).const_mul (μ : ℂ)).add ((hST z).const_mul (Complex.I * (ε : ℂ)))
      rw [show deriv f z = _ from hd.deriv]; ring
    have hd2S3 : HasDerivAt (fun z ↦ 2 * S z ^ 3 - S z)
        ((μ : ℂ) * (S y * T y - 6 * S y ^ 3 * T y)) y :=
      ((((hS y).pow 3).const_mul 2).sub (hS y)).congr_deriv
        (by simp only [Nat.reduceSub, Nat.cast_ofNat]; ring)
    rw [hdf]
    exact ((((hST y).const_mul (-(μ : ℂ) ^ 2)).add
      (hd2S3.const_mul (Complex.I * (ε : ℂ) * (μ : ℂ)))).deriv).trans (by ring)
  have hb : Real.cos b.im ≠ 0 := cos_im_of_cos_ne_zero hcos
  have h20i : Integrable (fun x ↦ S x ^ 2) := by
    simpa using Complex.integrable_sech_pow hμ b hb (k := 2) (by omega)
  have h40i : Integrable (fun x ↦ S x ^ 4) := by
    simpa using Complex.integrable_sech_pow hμ b hb (k := 4) (by omega)
  have h22i : Integrable (fun x ↦ S x ^ 2 * T x ^ 2) :=
    Complex.integrable_sech_pow_mul_tanh_pow hμ b hb (k := 2) (by omega) 2
  have h44i : Integrable (fun x ↦ S x ^ 4 * T x ^ 4) :=
    Complex.integrable_sech_pow_mul_tanh_pow hμ b hb (k := 4) (by omega) 4
  have h21i : Integrable (fun x ↦ S x ^ 2 * T x) := by
    simpa using Complex.integrable_sech_pow_mul_tanh_pow hμ b hb (k := 2) (by omega) 1
  have h41i : Integrable (fun x ↦ S x ^ 4 * T x) := by
    simpa using Complex.integrable_sech_pow_mul_tanh_pow hμ b hb (k := 4) (by omega) 1
  have h43i : Integrable (fun x ↦ S x ^ 4 * T x ^ 3) :=
    Complex.integrable_sech_pow_mul_tanh_pow hμ b hb (k := 4) (by omega) 3
  have h20 := h20i.const_mul ((μ : ℂ) ^ 4)
  have h40 := h40i.const_mul ((μ : ℂ) ^ 4)
  have h22 := h22i.const_mul ((μ : ℂ) ^ 2 * (ε : ℂ) ^ 2)
  have h44 := h44i.const_mul ((ε : ℂ) ^ 4)
  have h21 := h21i.const_mul (2 * Complex.I * (ε : ℂ) * (μ : ℂ) ^ 3)
  have h41 := h41i.const_mul (-4 * Complex.I * (ε : ℂ) * (μ : ℂ) ^ 3)
  have h43 := h43i.const_mul (-4 * Complex.I * (μ : ℂ) * (ε : ℂ) ^ 3)
  have h12 : Integrable (fun x ↦ (μ : ℂ) ^ 4 * S x ^ 2 - (μ : ℂ) ^ 4 * S x ^ 4) := h20.sub h40
  have h123 : Integrable (fun x ↦ (μ : ℂ) ^ 4 * S x ^ 2 - (μ : ℂ) ^ 4 * S x ^ 4 -
      (μ : ℂ) ^ 2 * (ε : ℂ) ^ 2 * (S x ^ 2 * T x ^ 2)) := h12.sub h22
  have heven : Integrable (fun x ↦ (μ : ℂ) ^ 4 * S x ^ 2 - (μ : ℂ) ^ 4 * S x ^ 4 -
      (μ : ℂ) ^ 2 * (ε : ℂ) ^ 2 * (S x ^ 2 * T x ^ 2) + (ε : ℂ) ^ 4 * (S x ^ 4 * T x ^ 4)) :=
    h123.add h44
  have ho12 : Integrable (fun x ↦ 2 * Complex.I * (ε : ℂ) * (μ : ℂ) ^ 3 * (S x ^ 2 * T x) +
      -4 * Complex.I * (ε : ℂ) * (μ : ℂ) ^ 3 * (S x ^ 4 * T x)) := h21.add h41
  have hodd : Integrable (fun x ↦ 2 * Complex.I * (ε : ℂ) * (μ : ℂ) ^ 3 * (S x ^ 2 * T x) +
      -4 * Complex.I * (ε : ℂ) * (μ : ℂ) ^ 3 * (S x ^ 4 * T x) +
      -4 * Complex.I * (μ : ℂ) * (ε : ℂ) ^ 3 * (S x ^ 4 * T x ^ 3)) := ho12.add h43
  rw [hirotaEnergy_def, show (fun x : ℝ ↦ hirotaHamDensity α δ (-1)
      (fun y s ↦ hirotaOneSolitonNonstSimp α δ μ y s + nonstPertOdd α δ μ ε y s) x t) =
      fun x : ℝ ↦ (-(α : ℂ)) * (((((μ : ℂ) ^ 4 * S x ^ 2 - (μ : ℂ) ^ 4 * S x ^ 4) -
        (μ : ℂ) ^ 2 * (ε : ℂ) ^ 2 * (S x ^ 2 * T x ^ 2)) + (ε : ℂ) ^ 4 * (S x ^ 4 * T x ^ 4)) +
        ((2 * Complex.I * (ε : ℂ) * (μ : ℂ) ^ 3 * (S x ^ 2 * T x) +
          (-4 * Complex.I * (ε : ℂ) * (μ : ℂ) ^ 3 * (S x ^ 4 * T x))) +
          (-4 * Complex.I * (μ : ℂ) * (ε : ℂ) ^ 3 * (S x ^ 4 * T x ^ 3)))) from funext fun x ↦ by
      rw [hirotaHamDensity_const_mul_eq α δ hqf hpcf x, hEE, hd2f x]; dsimp only [f]
      have hIsq : Complex.I ^ 2 = -1 := Complex.I_sq
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      have hI4 : Complex.I ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Complex.I_sq]; norm_num
      ring_nf; simp only [hIsq, hI3, hI4]; ring,
    integral_const_mul, integral_add heven hodd, integral_add h123 h44, integral_sub h12 h22,
    integral_sub h20 h40, integral_add ho12 h43, integral_add h21 h41,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    Complex.integral_sech_sq hμ b hb, Complex.integral_sech_pow_four hμ b hb,
    Complex.integral_sech_sq_mul_tanh_sq hμ b hb,
    Complex.integral_sech_pow_four_mul_tanh_pow_four hμ b hb,
    Complex.integral_sech_pow_mul_tanh hμ b hb (k := 2) (by omega),
    Complex.integral_sech_pow_mul_tanh hμ b hb (k := 4) (by omega),
    Complex.integral_sech_pow_mul_tanh_cube hμ b hb (k := 4) (by omega)]
  have habs : ((|μ| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hμ)
  have hμ2 : (μ : ℂ) ^ 2 = ((|μ| : ℝ) : ℂ) ^ 2 := by exact_mod_cast (sq_abs μ).symm
  have hμ4 : (μ : ℂ) ^ 4 = ((|μ| : ℝ) : ℂ) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hμ2, ← pow_mul]
  rw [hμ2, hμ4]; field_simp [habs]; ring

/-! ### Figure 1 numerical and regularity witnesses -/

/-- Figure 1 blow-up time witness (`μ = 0.5`, `δ = 3`):
`t_s = π / (2 * 3 * 0.5³) = 4π/3` satisfies `4.18 < t_s < 4.20`, vanishes `cosh` at `x = 0`,
and exhibits norm blow-up (`arXiv:2112.12206v1`, Figure 1). -/
theorem fig1_blowup_time_witness :
    let t_s : ℝ := (4 * ((0 : ℤ) : ℝ) + 1) * Real.pi / (2 * 3 * (0.5 : ℝ) ^ 3)
    (4.18 < t_s ∧ t_s < 4.20) ∧
      Complex.cosh ((0.5 : ℂ) * ((0 : ℂ) - Complex.I * 3 * (0.5 : ℂ) ^ 2 * (t_s : ℂ))) = 0 ∧
      Tendsto (fun t : ℝ ↦ ‖hirotaOneSolitonNonstSimp 0.2 3 0.5 0 t‖) (𝓝[≠] t_s) atTop := by
  intro t_s
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [t_s]; norm_num; constructor <;> linarith
  · dsimp only [t_s]
    simpa using cosh_hirotaOneSolitonNonstSimp_blowup_time (δ := 3) (μ := 0.5)
      (by norm_num) (by norm_num) 0
  · dsimp only [t_s]
    simpa using tendsto_norm_hirotaOneSolitonNonstSimp_blowup 0.2 (δ := 3) (μ := 0.5)
      (by norm_num) (by norm_num) 0

/-- Figure 1 non-singular times (`t ∈ {0, 3, 3.5, 5}`): `cos(3 * 0.5³ * t) ≠ 0`, yielding global
PDE solutions, linearized odd/even perturbation solutions, nonlocal charges, and energies
(`μ = 0.5`, `a = 1`, `α = 0.2`, `δ = 3`). -/
theorem fig1_regular_time_witnesses (t : ℝ) (ht : t = 0 ∨ t = 3 ∨ t = 3.5 ∨ t = 5) :
    Real.cos (3 * (0.5 : ℝ) ^ 3 * t) ≠ 0 ∧
      (∀ x, hirotaResidual 0.2 3 (-1) (hirotaOneSolitonNonstSimp 0.2 3 0.5) x t = 0) ∧
      (∀ x, hirotaLinResidual 0.2 3 (-1) (hirotaOneSolitonNonstSimp 0.2 3 0.5)
        (nonstPertOdd 0.2 3 0.5 1) x t = 0) ∧
      (∀ x, hirotaLinResidual 0.2 3 (-1) (hirotaOneSolitonNonstSimp 0.2 3 0.5)
        (nonstPertEven 0.2 3 0.5 1) x t = 0) ∧
      nonlocalCharge0 (hirotaOneSolitonNonstSimp 0.2 3 0.5) t = 1 ∧
      nonlocalCharge1 (hirotaOneSolitonNonstSimp 0.2 3 0.5) t = 0 ∧
      nonlocalCharge2 (hirotaOneSolitonNonstSimp 0.2 3 0.5) t = -(1 / 4 : ℂ) ∧
      hirotaEnergy 0.2 3 (-1) (hirotaOneSolitonNonstSimp 0.2 3 0.5) t = -(1 / 60 : ℂ) := by
  have hcos : Real.cos (3 * (0.5 : ℝ) ^ 3 * t) ≠ 0 := by
    rcases ht with rfl | rfl | rfl | rfl
    · norm_num
    · have hp : 0 < Real.cos (3 * (0.5 : ℝ) ^ 3 * 3) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_gt_d4], by linarith [Real.pi_gt_d4]⟩
      exact hp.ne'
    · have hp : 0 < Real.cos (3 * (0.5 : ℝ) ^ 3 * 3.5) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_gt_d4], by linarith [Real.pi_gt_d4]⟩
      exact hp.ne'
    · have hn : Real.cos (3 * (0.5 : ℝ) ^ 3 * 5) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
        (by linarith [Real.pi_lt_d4]) (by linarith [Real.pi_gt_d4])
      exact hn.ne
  refine ⟨hcos, fun x ↦ hirotaResidual_hirotaOneSolitonNonstSimp_of_cos_ne_zero 0.2 3 0.5 x t hcos,
    fun x ↦ hirotaLinResidual_nonstPertOdd_of_cos_ne_zero 0.2 3 0.5 1 x t hcos,
    fun x ↦ hirotaLinResidual_nonstPertEven_of_cos_ne_zero 0.2 3 0.5 1 x t hcos,
    ?_, ?_, ?_, ?_⟩
  · have h0 := nonlocalCharge0_hirotaOneSolitonNonstSimp 0.2 3 (μ := 0.5) (by norm_num) t hcos
    rw [abs_of_pos (by norm_num)] at h0; convert h0 using 1; norm_num
  · exact nonlocalCharge1_hirotaOneSolitonNonstSimp 0.2 3 (μ := 0.5) (by norm_num) t hcos
  · have h2 := nonlocalCharge2_hirotaOneSolitonNonstSimp 0.2 3 (μ := 0.5) (by norm_num) t hcos
    rw [abs_of_pos (by norm_num)] at h2; convert h2 using 1; norm_num
  · have he := hirotaEnergy_hirotaOneSolitonNonstSimp 0.2 3 (μ := 0.5) (by norm_num) t hcos
    rw [abs_of_pos (by norm_num)] at he; convert he using 1; norm_num

end Papers.arxiv_2112_12206

end

end
