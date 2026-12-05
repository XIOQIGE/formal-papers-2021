module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Chamizo, "A simple evaluation of a
   theta value and the Kronecker limit formula", arXiv:2107.07245,
   https://arxiv.org/abs/2107.07245. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import Papers.arxiv_2107_07245.AuxResults
public import Papers.arxiv_2107_07245.GammaIntegral
public import Papers.arxiv_2107_07245.KroneckerLimit
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Special Value of Jacobi's Theta Function at `i`

Formalization of Section 3 (`\label{main}` proof) and Theorem 1.1 (`\label{main}`) of
Fernando Chamizo, *A simple evaluation of a theta value and the Kronecker limit formula*
(`arXiv:2107.07245`, July 2021), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2107_07245.jacobiTheta_eq_eta_sq_div_eta`: product identity
  `θ(z) = η(z / 2 + 1 / 2) ^ 2 / η(z + 1)` on the upper half-plane.
* `Papers.arxiv_2107_07245.epsteinZeta_square_eq_alt`: lattice equivalence
  `ζ(s, x² + y²) = ζ(s, 2x² - 2xy + y²)`.
* `Papers.arxiv_2107_07245.norm_eta_one_add_eq`: translation invariance `‖η(z + 1)‖ = ‖η(z)‖`.
* `Papers.arxiv_2107_07245.norm_eta_ratio_half_one_add_I` and
  `Papers.arxiv_2107_07245.jacobiTheta_I_eq_sqrt_two_mul_norm_eta_I`: evaluation
  `θ(i) = √2 ‖η(i)‖` from the Kronecker limit formula at `x² + y²` and `2x² - 2xy + y²`.
* `Papers.arxiv_2107_07245.tendsto_riemannZeta_sub_two_mul_Gamma_mul`: Laurent cancellation
  `lim_{s → 1⁺} (ζ(s) - 2 Γ(s) ζ(2s - 1)) = 0`.
* `Papers.arxiv_2107_07245.Gamma_mul_LFunction_chi4_eq_integral`: integral representation
  `Γ(s) L(s, χ) = ∫₀^∞ t^(s - 1) / (2 cosh t) dt` for `1 < s`.
* `Papers.arxiv_2107_07245.hasDerivAt_Gamma_mul_LFunction_chi4_one`: derivative
  `d/ds|_{s = 1} (Γ(s) L(s, χ)) = (π / 2) I`.
* `Papers.arxiv_2107_07245.jacobiTheta_I_eq` and
  `Papers.arxiv_2107_07245.jacobiTheta_I_eq_gamma`: Theorem 1.1 (`\label{main}`),
  `θ(i) = (2π)^(-1/4) √(Γ(1/4) / Γ(3/4)) = Γ(1/4) / (π^(3/4) √2)`.

## Source correspondence

* `main.tex` (`arXiv:2107.07245`):
  * Lines 387–403: `jacobiTheta_eq_eta_sq_div_eta`, `epsteinZeta_square_eq_alt`,
    `norm_eta_one_add_eq`, `norm_eta_ratio_half_one_add_I`,
    `jacobiTheta_I_eq_sqrt_two_mul_norm_eta_I`.
  * Lines 404–452: `tendsto_riemannZeta_sub_two_mul_Gamma_mul`,
    `Gamma_mul_LFunction_chi4_eq_integral`, `hasDerivAt_Gamma_mul_LFunction_chi4_one`.
  * Theorem 1.1 (`\label{main}`, lines 123–134): `jacobiTheta_I_eq`, `jacobiTheta_I_eq_gamma`.
-/

@[expose] public section

namespace Papers.arxiv_2107_07245

open Complex Real MeasureTheory Filter Topology Set
open scoped BigOperators UpperHalfPlane

/-! ### Theta-eta product identity and lattice equivalence -/

private lemma eta_add_one_eq (z : ℂ) :
    ModularForm.eta (z + 1) = cexp (Real.pi * I / 12) * ModularForm.eta z := by
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, TauCeti.ModularForm.eta_eq_exp_mul_tprod]
  have harg : 2 * (Real.pi : ℂ) * I * (z + 1) / 24 =
      Real.pi * I / 12 + 2 * Real.pi * I * z / 24 := by ring
  have hq : cexp (2 * (Real.pi : ℂ) * I * (z + 1)) = cexp (2 * Real.pi * I * z) := by
    have h1 : 2 * (Real.pi : ℂ) * I * (z + 1) = 2 * Real.pi * I * z + 2 * Real.pi * I := by ring
    rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [harg, Complex.exp_add, hq]
  ring

/-- **Theta-eta product identity (`main.tex` line 388)**: for `0 < z.im`,
`θ(z) = η(z / 2 + 1 / 2) ^ 2 / η(z + 1)`. -/
theorem jacobiTheta_eq_eta_sq_div_eta {z : ℂ} (hz : 0 < z.im) :
    jacobiTheta z =
      (ModularForm.eta ((1 / 2 : ℂ) * z + 1 / 2)) ^ 2 / ModularForm.eta (z + 1) := by
  set q : ℂ := cexp (Real.pi * I * z)
  have hq : ‖q‖ < 1 := by
    dsimp [q]
    rw [Complex.norm_exp]
    have hre : ((Real.pi : ℂ) * I * z).re = -Real.pi * z.im := by
      simp [mul_assoc, Complex.mul_re]
    rw [hre, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hz
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have htheta : jacobiTheta z =
      ∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1)) ^ 2 := by
    have hterm : jacobiTheta z = ∑' n : ℤ, q ^ (n ^ 2) := by
      refine tsum_congr fun n ↦ ?_
      dsimp [q]
      rw [← Complex.exp_int_mul]
      congr 1
      push_cast
      ring
    rw [hterm, jacobiTripleProduct_unitDisk hq]
  have hm_even : Multipliable (fun n : ℕ ↦ 1 - q ^ (2 * (n + 1))) := by
    refine (TauCeti.multipliable_one_sub_pow_mul hq2 (1 : ℂ)).congr fun n ↦ ?_
    rw [mul_one, ← pow_mul]
  have hm_odd : Multipliable (fun n : ℕ ↦ 1 + q ^ (2 * n + 1)) := by
    refine multipliable_one_add_of_summable ?_
    refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_norm_bounded fun n ↦ ?_
    rw [norm_norm, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  have hp_sq : HasProd (fun n : ℕ ↦ (1 + q ^ (2 * n + 1)) ^ 2)
      ((∏' n : ℕ, (1 + q ^ (2 * n + 1))) ^ 2) := by
    simpa [sq] using hm_odd.hasProd.mul hm_odd.hasProd
  have hprod_split :
      (∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1)) ^ 2) =
        (∏' n : ℕ, (1 - q ^ (2 * (n + 1)))) * (∏' n : ℕ, (1 + q ^ (2 * n + 1))) ^ 2 :=
    (hm_even.hasProd.mul hp_sq).tprod_eq
  have hq_sq : cexp (2 * (Real.pi : ℂ) * I * z) = q ^ 2 := by
    dsimp [q]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have heta_z : ModularForm.eta z =
      cexp (2 * (Real.pi : ℂ) * I * z / 24) * ∏' n : ℕ, (1 - q ^ (2 * (n + 1))) := by
    rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, hq_sq]
    congr 1
    refine tprod_congr fun n ↦ ?_
    rw [← pow_mul]
  have harg_half : (1 / 2 : ℂ) * z + 1 / 2 = (z + 1) / 2 := by ring
  have heta_half := TauCeti.ModularForm.eta_add_one_div_two hz
  have heta_ne : ModularForm.eta z ≠ 0 := ModularForm.eta_ne_zero hz
  have hexp_ne : cexp (Real.pi * I / 12) ≠ 0 := Complex.exp_ne_zero _
  rw [htheta, hprod_split, harg_half, eta_add_one_eq z, heta_half]
  symm
  change (cexp (Real.pi * I / 24) * cexp (-(Real.pi * I * z / 24)) * ModularForm.eta z *
        ∏' n : ℕ, (1 + q ^ (2 * n + 1))) ^ 2 /
      (cexp (Real.pi * I / 12) * ModularForm.eta z) = _
  rw [heta_z]
  have hprod_ne : (∏' n : ℕ, (1 - q ^ (2 * (n + 1)))) ≠ 0 := by
    intro h0
    apply heta_ne
    rw [heta_z, h0, mul_zero]
  have hexp3_ne : cexp (2 * (Real.pi : ℂ) * I * z / 24) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hexp_ne, hprod_ne, hexp3_ne]
  have hexp_all :
      (cexp ((Real.pi : ℂ) * I / 24)) ^ 2 * (cexp (-(Real.pi * I * z / 24))) ^ 2 *
          cexp ((Real.pi : ℂ) * I * z * 2 / 24) =
        cexp (Real.pi * I / 12) := by
    rw [sq, sq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  calc
    (cexp ((Real.pi : ℂ) * I / 24)) ^ 2 * (cexp (-(Real.pi * I * z / 24))) ^ 2 *
        cexp ((Real.pi : ℂ) * I * z * 2 / 24) * (∏' n : ℕ, (1 + q ^ (2 * n + 1))) ^ 2
      = ((cexp ((Real.pi : ℂ) * I / 24)) ^ 2 * (cexp (-(Real.pi * I * z / 24))) ^ 2 *
          cexp ((Real.pi : ℂ) * I * z * 2 / 24)) * (∏' n : ℕ, (1 + q ^ (2 * n + 1))) ^ 2 := by
        ring
    _ = cexp (Real.pi * I / 12) * (∏' n : ℕ, (1 + q ^ (2 * n + 1))) ^ 2 := by
        rw [hexp_all]
    _ = (∏' n : ℕ, (1 + q ^ (2 * n + 1))) ^ 2 * cexp (Real.pi * I / 12) := by ring

/-- **Lattice equivalence (`main.tex` line 390)**: `ζ(s, x² + y²) = ζ(s, 2x² - 2xy + y²)`
via the unimodular bijection `(m, n) ↦ (m, m - n)` on `ℤ² \ {0}`. -/
theorem epsteinZeta_square_eq_alt (s : ℂ) :
    epsteinZeta ⟨1, 0, 1⟩ s = epsteinZeta ⟨2, -2, 1⟩ s := by
  let e : {p : ℤ × ℤ // p ≠ 0} ≃ {p : ℤ × ℤ // p ≠ 0} :=
    { toFun := fun v ↦ ⟨(v.1.1, v.1.1 - v.1.2), by
        intro h
        apply v.2
        have hm : v.1.1 = 0 := congrArg Prod.fst h
        have hmn : v.1.1 - v.1.2 = 0 := congrArg Prod.snd h
        rw [hm, zero_sub, neg_eq_zero] at hmn
        exact Prod.ext hm hmn⟩
      invFun := fun v ↦ ⟨(v.1.1, v.1.1 - v.1.2), by
        intro h
        apply v.2
        have hm : v.1.1 = 0 := congrArg Prod.fst h
        have hmn : v.1.1 - v.1.2 = 0 := congrArg Prod.snd h
        rw [hm, zero_sub, neg_eq_zero] at hmn
        exact Prod.ext hm hmn⟩
      left_inv := fun v ↦ Subtype.ext (Prod.ext rfl (by simp))
      right_inv := fun v ↦ Subtype.ext (Prod.ext rfl (by simp)) }
  rw [epsteinZeta_def, epsteinZeta_def, ← e.tsum_eq]
  refine tsum_congr fun v ↦ ?_
  dsimp [e]
  congr 2
  rw [TauCeti.BinaryQuadraticForm.eval_def, TauCeti.BinaryQuadraticForm.eval_def]
  push_cast
  ring

/-- Translation invariance `‖η(z + 1)‖ = ‖η(z)‖` (`main.tex` line 393). -/
theorem norm_eta_one_add_eq (z : ℂ) :
    ‖ModularForm.eta (z + 1)‖ = ‖ModularForm.eta z‖ := by
  rw [eta_add_one_eq, norm_mul, Complex.norm_exp]
  have hre : ((Real.pi : ℂ) * I / 12).re = 0 := by simp
  rw [hre, Real.exp_zero, one_mul]

/-- Statement of Kronecker's first limit formula (Proposition 3.1, `\label{kronecker}`) at a
positive definite real binary quadratic form `Q`. -/
def KroneckerLimitFormulaAt (Q : TauCeti.BinaryQuadraticForm ℝ) (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) : Prop :=
  Tendsto
    (fun s : ℝ ↦
      √(-Q.discrim) / (4 * Real.pi) * (epsteinZeta Q s).re - (riemannZeta (2 * s - 1)).re)
    (𝓝[>] (1 : ℝ))
    (𝓝 (Real.log (√(Q.a / (-Q.discrim)) / ‖ModularForm.eta (formRoot Q ha hD : ℂ)‖ ^ 2)))

/-- Positivity of the leading coefficient of `x² + y²`. -/
theorem formSquare_a_pos : (0 : ℝ) < (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).a := by
  norm_num

/-- Positivity of the negative discriminant `4` of `x² + y²`. -/
theorem formSquare_discrim_pos :
    (0 : ℝ) < -(⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).discrim := by
  norm_num [TauCeti.BinaryQuadraticForm.discrim_def, discrim]

/-- Positivity of the leading coefficient of `2x² - 2xy + y²`. -/
theorem formSquareAlt_a_pos : (0 : ℝ) < (⟨2, -2, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).a := by
  norm_num

/-- Positivity of the negative discriminant `4` of `2x² - 2xy + y²`. -/
theorem formSquareAlt_discrim_pos :
    (0 : ℝ) < -(⟨2, -2, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).discrim := by
  norm_num [TauCeti.BinaryQuadraticForm.discrim_def, discrim]

private lemma formRoot_formSquare_eq :
    (formRoot ⟨1, 0, 1⟩ formSquare_a_pos formSquare_discrim_pos : ℂ) = I := by
  have hD : -(⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).discrim = 4 := by
    norm_num [TauCeti.BinaryQuadraticForm.discrim_def, discrim]
  have hsq4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  change ((-((⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).b : ℂ)) +
    (√(-(⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).discrim) : ℂ) * I) /
    (2 * ((⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).a : ℂ)) = I
  rw [hD, hsq4]
  norm_num

private lemma formRoot_formSquareAlt_eq :
    (formRoot ⟨2, -2, 1⟩ formSquareAlt_a_pos formSquareAlt_discrim_pos : ℂ) = (1 + I) / 2 := by
  have hD : -(⟨2, -2, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).discrim = 4 := by
    norm_num [TauCeti.BinaryQuadraticForm.discrim_def, discrim]
  have hsq4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  change ((-((⟨2, -2, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).b : ℂ)) +
    (√(-(⟨2, -2, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).discrim) : ℂ) * I) /
    (2 * ((⟨2, -2, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).a : ℂ)) = (1 + I) / 2
  rw [hD, hsq4]
  norm_num
  ring

/-- **Eta norm ratio at `(1 + i) / 2` and `i` (`main.tex` line 391)**:
`‖η((1 + i) / 2)‖ ^ 2 / ‖η(i)‖ ^ 2 = √2`. -/
theorem norm_eta_ratio_half_one_add_I
    (hKL₀ : KroneckerLimitFormulaAt ⟨1, 0, 1⟩ formSquare_a_pos formSquare_discrim_pos)
    (hKL₁ : KroneckerLimitFormulaAt ⟨2, -2, 1⟩ formSquareAlt_a_pos formSquareAlt_discrim_pos) :
    ‖ModularForm.eta ((1 + I) / 2)‖ ^ 2 / ‖ModularForm.eta I‖ ^ 2 = Real.sqrt 2 := by
  have hD₀ : -(⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).discrim = 4 := by
    norm_num [TauCeti.BinaryQuadraticForm.discrim_def, discrim]
  have hD₁ : -(⟨2, -2, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).discrim = 4 := by
    norm_num [TauCeti.BinaryQuadraticForm.discrim_def, discrim]
  have heq_fn :
      (fun s : ℝ ↦
        √(-(⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).discrim) / (4 * Real.pi) *
          (epsteinZeta ⟨1, 0, 1⟩ s).re - (riemannZeta (2 * s - 1)).re) =
      (fun s : ℝ ↦
        √(-(⟨2, -2, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).discrim) / (4 * Real.pi) *
          (epsteinZeta ⟨2, -2, 1⟩ s).re - (riemannZeta (2 * s - 1)).re) := by
    ext s
    rw [hD₀, hD₁, epsteinZeta_square_eq_alt]
  have hKL₁' :
      Tendsto
        (fun s : ℝ ↦
          √(-(⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).discrim) / (4 * Real.pi) *
            (epsteinZeta ⟨1, 0, 1⟩ s).re - (riemannZeta (2 * s - 1)).re)
        (𝓝[>] (1 : ℝ))
        (𝓝 (Real.log (√((⟨2, -2, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).a /
          (-(⟨2, -2, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).discrim)) /
          ‖ModularForm.eta (formRoot ⟨2, -2, 1⟩
            formSquareAlt_a_pos formSquareAlt_discrim_pos : ℂ)‖ ^ 2))) := by
    dsimp [KroneckerLimitFormulaAt] at hKL₁
    rwa [heq_fn]
  have hlim_eq := tendsto_nhds_unique hKL₀ hKL₁'
  rw [formRoot_formSquare_eq, formRoot_formSquareAlt_eq] at hlim_eq
  have heta₀ : 0 < ‖ModularForm.eta I‖ :=
    norm_pos_iff.mpr (ModularForm.eta_ne_zero (by simp))
  have heta₁ : 0 < ‖ModularForm.eta ((1 + I) / 2)‖ :=
    norm_pos_iff.mpr (ModularForm.eta_ne_zero (by simp))
  have hpos₀ :
      0 < √((⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).a /
        (-(⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).discrim)) / ‖ModularForm.eta I‖ ^ 2 := by
    rw [hD₀]
    norm_num
    positivity
  have hpos₁ :
      0 < √((⟨2, -2, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).a /
        (-(⟨2, -2, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).discrim)) /
        ‖ModularForm.eta ((1 + I) / 2)‖ ^ 2 := by
    rw [hD₁]
    norm_num
    positivity
  have harg_eq := Real.log_injOn_pos hpos₀ hpos₁ hlim_eq
  rw [hD₀, hD₁] at harg_eq
  norm_num at harg_eq
  have hsq4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq4] at harg_eq
  have h1 : ‖ModularForm.eta I‖ ^ 2 ≠ 0 := by positivity
  have h2 : ‖ModularForm.eta ((1 + I) / 2)‖ ^ 2 ≠ 0 := by positivity
  have hmul : Real.sqrt 2 * ‖ModularForm.eta ((1 + I) / 2)‖ ^ 2 =
      2 * ‖ModularForm.eta I‖ ^ 2 := by
    field_simp [h1, h2] at harg_eq ⊢
    linarith
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have heq_mul : ‖ModularForm.eta ((1 + I) / 2)‖ ^ 2 =
      Real.sqrt 2 * ‖ModularForm.eta I‖ ^ 2 := by
    nlinarith
  rw [heq_mul, mul_div_cancel_right₀ _ h1]

/-- **Theta value in terms of `‖η(i)‖` (`main.tex` lines 394–403)**:
`θ(i) = √2 ‖η(i)‖`. -/
theorem jacobiTheta_I_eq_sqrt_two_mul_norm_eta_I
    (hKL₀ : KroneckerLimitFormulaAt ⟨1, 0, 1⟩ formSquare_a_pos formSquare_discrim_pos)
    (hKL₁ : KroneckerLimitFormulaAt ⟨2, -2, 1⟩ formSquareAlt_a_pos formSquareAlt_discrim_pos) :
    jacobiTheta I = ((Real.sqrt 2 * ‖ModularForm.eta I‖ : ℝ) : ℂ) := by
  have hreal : jacobiTheta I = ((∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    rw [jacobiTheta, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [Complex.ofReal_exp]
    congr 1
    calc
      (Real.pi : ℂ) * I * (n : ℂ) ^ 2 * I
        = (Real.pi : ℂ) * (n : ℂ) ^ 2 * I ^ 2 := by ring
      _ = (Real.pi : ℂ) * (n : ℂ) ^ 2 * (-1) := by rw [Complex.I_sq]
      _ = ((-Real.pi * (n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hnorm_eq : jacobiTheta I = ((‖jacobiTheta I‖ : ℝ) : ℂ) := by
    rw [hreal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (tsum_nonneg fun n ↦ (Real.exp_pos _).le)]
  rw [hnorm_eq]
  congr 1
  rw [jacobiTheta_eq_eta_sq_div_eta (by simp : (0 : ℝ) < I.im), norm_div, norm_pow,
    norm_eta_one_add_eq I]
  have hhalf : (1 / 2 : ℂ) * I + 1 / 2 = (1 + I) / 2 := by ring
  rw [hhalf]
  have heta_ne : ‖ModularForm.eta I‖ ≠ 0 :=
    (norm_pos_iff.mpr (ModularForm.eta_ne_zero (by simp))).ne'
  calc
    ‖ModularForm.eta ((1 + I) / 2)‖ ^ 2 / ‖ModularForm.eta I‖
      = (‖ModularForm.eta ((1 + I) / 2)‖ ^ 2 / ‖ModularForm.eta I‖ ^ 2) * ‖ModularForm.eta I‖ := by
        field_simp [heta_ne]
    _ = Real.sqrt 2 * ‖ModularForm.eta I‖ := by
        rw [norm_eta_ratio_half_one_add_I hKL₀ hKL₁]

/-! ### Laurent cancellation and integral representation of `Γ(s) L(s, χ)` -/

/-- **Zeta-Gamma asymptotic (`main.tex` line 422)**:
`lim_{s → 1⁺} (ζ(s) - 2 Γ(s) ζ(2s - 1)) = 0`. -/
theorem tendsto_riemannZeta_sub_two_mul_Gamma_mul :
    Tendsto
      (fun s : ℝ ↦ (riemannZeta s).re - 2 * Real.Gamma s * (riemannZeta (2 * s - 1)).re)
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  let g : ℝ → ℝ := slope Real.Gamma 1
  have hg : Tendsto g (𝓝[>] (1 : ℝ)) (𝓝 (-Real.eulerMascheroniConstant)) :=
    Real.hasDerivAt_Gamma_one.tendsto_slope.mono_left
      (nhdsWithin_mono (1 : ℝ) (s := Set.Ioi 1) (t := {1}ᶜ) fun _ hs ↦ ne_of_gt hs)
  have hz₀_cont : Continuous fun s : ℝ ↦ (riemannZeta₀ s).re :=
    Complex.continuous_re.comp (differentiable_riemannZeta₀.continuous.comp
      Complex.continuous_ofReal)
  have hz₀_1 : Tendsto (fun s : ℝ ↦ (riemannZeta₀ s).re) (𝓝[>] (1 : ℝ))
      (𝓝 Real.eulerMascheroniConstant) := by
    have h := (hz₀_cont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    simpa [riemannZeta₀_one] using h
  have hz₀_2 : Tendsto (fun s : ℝ ↦ (riemannZeta₀ (2 * s - 1)).re) (𝓝[>] (1 : ℝ))
      (𝓝 Real.eulerMascheroniConstant) := by
    have hmap : Tendsto (fun s : ℝ ↦ (2 * s - 1 : ℝ)) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
      have h := (Continuous.tendsto (by fun_prop : Continuous fun s : ℝ ↦ 2 * s - 1) 1).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 1))
      norm_num at h
      exact h
    have h := (hz₀_cont.tendsto 1).comp hmap
    simp_rw [Function.comp_def, ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_one] at h
    simpa [riemannZeta₀_one] using h
  have hGamma : Tendsto Real.Gamma (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have h := ((Real.differentiableAt_Gamma (s := (1 : ℝ)) fun m h ↦ by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith).continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    simpa [Real.Gamma_one] using h
  have hcomb :
      Tendsto
        (fun s : ℝ ↦
          (riemannZeta₀ s).re - g s -
            2 * Real.Gamma s * (riemannZeta₀ (2 * s - 1)).re)
        (𝓝[>] (1 : ℝ))
        (𝓝 (Real.eulerMascheroniConstant - (-Real.eulerMascheroniConstant) -
          2 * 1 * Real.eulerMascheroniConstant)) :=
    (hz₀_1.sub hg).sub ((tendsto_const_nhds.mul hGamma).mul hz₀_2)
  have hlim0 :
      Real.eulerMascheroniConstant - (-Real.eulerMascheroniConstant) -
        2 * 1 * Real.eulerMascheroniConstant = 0 := by ring
  rw [hlim0] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs.ne'
  have hne1 : (s : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp only [ofReal_re, one_re] at this
    linarith
  have hne2 : (2 * (s : ℂ) - 1) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp only [sub_re, mul_re, ofReal_re, one_re] at this
    norm_num at this
    linarith
  have hz1 : (riemannZeta s).re = (s - 1)⁻¹ + (riemannZeta₀ s).re := by
    rw [riemannZeta_eq_inv_sub_add hne1, add_re]
    congr 1
    have hcast : ((s : ℂ) - 1)⁻¹ = (((s - 1 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ofReal_re]
  have hz2 : (riemannZeta (2 * s - 1)).re =
      (2 * s - 2)⁻¹ + (riemannZeta₀ (2 * s - 1)).re := by
    rw [riemannZeta_eq_inv_sub_add hne2, add_re]
    congr 1
    have hcast : (2 * (s : ℂ) - 1 - 1)⁻¹ = (((2 * s - 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast
      congr 1
      ring
    rw [hcast, ofReal_re]
  have hG : Real.Gamma s = 1 + (s - 1) * g s := by
    dsimp [g]
    rw [slope_def_field, Real.Gamma_one]
    field_simp [hs1]
    ring
  have hG' :
      2 * Real.Gamma s * ((2 * s - 2)⁻¹ + (riemannZeta₀ (2 * s - 1)).re) =
        (s - 1)⁻¹ + g s + 2 * Real.Gamma s * (riemannZeta₀ (2 * s - 1)).re := by
    have h2s : 2 * s - 2 ≠ 0 := by linarith
    calc
      2 * Real.Gamma s * ((2 * s - 2)⁻¹ + (riemannZeta₀ (2 * s - 1)).re)
        = 2 * (1 + (s - 1) * g s) * (2 * s - 2)⁻¹ +
            2 * Real.Gamma s * (riemannZeta₀ (2 * s - 1)).re := by
          rw [mul_add]
          congr 1
          rw [hG]
      _ = (s - 1)⁻¹ + g s + 2 * Real.Gamma s * (riemannZeta₀ (2 * s - 1)).re := by
          congr 1
          field_simp [hs1, h2s]
  rw [hz1, hz2, hG']
  ring

private lemma tsum_chi4_mul_exp_neg (t : ℝ) (ht : 0 < t) :
    (∑' n : ℕ+, (ZMod.χ₄ n : ℝ) * Real.exp (-(n : ℝ) * t)) = 1 / (2 * Real.cosh t) := by
  let oddPNat : ℕ → ℕ+ := fun k ↦ ⟨2 * k + 1, Nat.succ_pos _⟩
  have hinj : Function.Injective oddPNat := by
    intro a b h
    have := congrArg PNat.val h
    dsimp [oddPNat] at this
    omega
  have hzero : ∀ n : ℕ+, n ∉ Set.range oddPNat →
      (ZMod.χ₄ n : ℝ) * Real.exp (-(n : ℝ) * t) = 0 := by
    intro n hn
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have heven : (n : ℕ) % 2 = 0 := by omega
      rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left heven, Int.cast_zero, zero_mul]
    · exact absurd ⟨k, Subtype.ext hk.symm⟩ hn
  have hsupp :
      Function.support (fun n : ℕ+ ↦ (ZMod.χ₄ n : ℝ) * Real.exp (-(n : ℝ) * t)) ⊆
        Set.range oddPNat :=
    fun n hn ↦ Classical.byContradiction fun hnot ↦ hn (hzero n hnot)
  have hbij : (∑' k : ℕ, Real.exp (-t) * (-Real.exp (-2 * t)) ^ k) =
      ∑' n : ℕ+, (ZMod.χ₄ n : ℝ) * Real.exp (-(n : ℝ) * t) := by
    rw [← hinj.tsum_eq hsupp]
    refine tsum_congr fun k ↦ ?_
    have hodd : (2 * k + 1) % 2 = 1 := by omega
    dsimp [oddPNat]
    rw [ZMod.χ₄_eq_neg_one_pow hodd, show (2 * k + 1) / 2 = k by omega, Int.cast_pow,
      Int.cast_neg, Int.cast_one]
    push_cast
    rw [neg_eq_neg_one_mul (Real.exp (-2 * t)), mul_pow, ← Real.exp_nat_mul]
    calc
      Real.exp (-t) * ((-1 : ℝ) ^ k * Real.exp ((k : ℝ) * (-2 * t)))
        = (-1 : ℝ) ^ k * (Real.exp (-t) * Real.exp ((k : ℝ) * (-2 * t))) := by ring
      _ = (-1 : ℝ) ^ k * Real.exp (-((2 * (k : ℝ) + 1) * t)) := by
          rw [← Real.exp_add]
          congr 2
          ring
      _ = (-1 : ℝ) ^ k * Real.exp (-(2 * (k : ℝ) + 1) * t) := by
          congr 2
          ring
  rw [← hbij, tsum_mul_left, tsum_geometric_of_abs_lt_one (by
    rw [abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith)]
  rw [sub_neg_eq_add, Real.cosh_eq]
  have he : Real.exp t ≠ 0 := Real.exp_ne_zero t
  have he2 : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he2, Real.exp_neg]
  field_simp [he]

private lemma integral_rpow_mul_exp_neg_mul {s : ℝ} (hs : 0 < s) (n : ℕ+) :
    (∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-(n : ℝ) * t)) =
      Real.Gamma s * (n : ℝ) ^ (-s) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr n.pos
  have hG := Real.Gamma_eq_integral hs
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ Real.exp (-u) * u ^ (s - 1)) 0 hn
  rw [mul_zero, ← hG, smul_eq_mul] at hsub
  have heq : (∫ t in Ioi (0 : ℝ), Real.exp (-((n : ℝ) * t)) * ((n : ℝ) * t) ^ (s - 1)) =
      (n : ℝ) ^ (s - 1) * ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-(n : ℝ) * t) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [Real.mul_rpow hn.le ht.le, neg_mul]
    ring
  rw [heq] at hsub
  have hn_ne : (n : ℝ) ≠ 0 := hn.ne'
  have hns_ne : (n : ℝ) ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
  have hval : (∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-(n : ℝ) * t)) =
      Real.Gamma s / ((n : ℝ) * (n : ℝ) ^ (s - 1)) := by
    field_simp [hn_ne, hns_ne] at hsub ⊢
    linarith
  rw [hval, ← Real.rpow_one_add' hn.le (by linarith : 1 + (s - 1) ≠ 0), add_sub_cancel,
    div_eq_mul_inv, Real.rpow_neg hn.le]

/-- **Gamma-L integral identity (`main.tex` line 449)**: for `1 < s`,
`Γ(s) L(s, χ) = ∫₀^∞ t^(s - 1) / (2 cosh t) dt`. -/
theorem Gamma_mul_LFunction_chi4_eq_integral {s : ℝ} (hs : 1 < s) :
    Real.Gamma s * (DirichletCharacter.LFunction chi4 s).re =
      ∫ t in Set.Ioi (0 : ℝ), t ^ (s - 1) / (2 * Real.cosh t) := by
  have hsC : 1 < (s : ℂ).re := by simpa using hs
  have hL_eq : (DirichletCharacter.LFunction chi4 s).re =
      ∑' n : ℕ+, (ZMod.χ₄ n : ℝ) * (n : ℝ) ^ (-s) := by
    rw [LFunction_chi4_eq_tsum_pnat hsC]
    have hsumC : Summable (fun n : ℕ+ ↦ chi4 n * (n : ℂ) ^ (-(s : ℂ))) := by
      refine Summable.of_norm_bounded
        (g := fun n : ℕ+ ↦ (n : ℝ) ^ (-s)) ?_ fun n ↦ ?_
      · have hs' : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ s) :=
          Real.summable_one_div_nat_rpow.mpr hs
        have hsub : Summable (fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ) ^ s) :=
          hs'.subtype (fun k : ℕ ↦ 0 < k)
        refine hsub.congr fun n ↦ ?_
        rw [one_div, Real.rpow_neg (Nat.cast_nonneg _)]
      · rw [norm_mul, chi4_natCast, Complex.norm_intCast,
          Complex.norm_natCast_cpow_of_pos n.pos]
        simp only [neg_re, ofReal_re]
        have hle : |(ZMod.χ₄ n : ℝ)| ≤ 1 := by
          rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
          · rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left (by omega)]; norm_num
          · rw [ZMod.χ₄_eq_neg_one_pow (by omega)]; simp
        simpa using mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hle
    have hre := Complex.reCLM.map_tsum hsumC
    rw [Complex.reCLM_apply] at hre
    rw [hre]
    refine tsum_congr fun n ↦ ?_
    have hcast : ((n : ℕ) : ℂ) ^ (-(s : ℂ)) = Complex.ofReal (((n : ℕ) : ℝ) ^ (-s)) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
      push_cast
      rfl
    rw [chi4_natCast, hcast, ← Complex.ofReal_intCast]
    exact Complex.re_ofReal_mul (ZMod.χ₄ n : ℝ) (Complex.ofReal (((n : ℕ) : ℝ) ^ (-s)))
  rw [hL_eq, ← tsum_mul_left]
  let f : ℕ+ → ℝ → ℝ := fun n t ↦ (ZMod.χ₄ n : ℝ) * t ^ (s - 1) * Real.exp (-(n : ℝ) * t)
  have hterm_int (n : ℕ+) :
      Real.Gamma s * ((ZMod.χ₄ n : ℝ) * (n : ℝ) ^ (-s)) = ∫ t in Ioi (0 : ℝ), f n t := by
    have h1 := integral_rpow_mul_exp_neg_mul (by linarith : 0 < s) n
    calc
      Real.Gamma s * ((ZMod.χ₄ n : ℝ) * (n : ℝ) ^ (-s))
        = (ZMod.χ₄ n : ℝ) * (Real.Gamma s * (n : ℝ) ^ (-s)) := by ring
      _ = (ZMod.χ₄ n : ℝ) * ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-(n : ℝ) * t) := by rw [h1]
      _ = ∫ t in Ioi (0 : ℝ), f n t := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        dsimp [f]
        ring
  simp_rw [hterm_int]
  have hdom_sum : Summable (fun n : ℕ+ ↦ Real.Gamma s * (n : ℝ) ^ (-s)) := by
    refine Summable.mul_left _ ?_
    have hs' : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ s) :=
      Real.summable_one_div_nat_rpow.mpr hs
    refine (hs'.subtype (fun k : ℕ ↦ 0 < k)).congr fun n ↦ ?_
    dsimp [Function.comp_def]
    rw [one_div, Real.rpow_neg (Nat.cast_nonneg _)]
    rfl
  have hint_tsum :
      (∑' n : ℕ+, ∫ t in Ioi (0 : ℝ), f n t) = ∫ t in Ioi (0 : ℝ), ∑' n : ℕ+, f n t := by
    refine (MeasureTheory.integral_tsum (fun n ↦ by dsimp [f]; fun_prop) ?_).symm
    have hle : ∀ n : ℕ+,
        (∫⁻ t in Ioi (0 : ℝ), ‖f n t‖ₑ) ≤ ENNReal.ofReal (Real.Gamma s * (n : ℝ) ^ (-s)) := by
      intro n
      have hint_nonneg :
          IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-(n : ℝ) * t)) (Ioi 0) := by
        have hn : (0 : ℝ) < n := Nat.cast_pos.mpr n.pos
        have hG : IntegrableOn
            (fun t : ℝ ↦ ((n : ℝ) ^ (s - 1))⁻¹ *
              (Real.exp (-((n : ℝ) * t)) * ((n : ℝ) * t) ^ (s - 1)))
            (Ioi 0) :=
          ((integrableOn_Ioi_comp_mul_left_iff
            (fun u : ℝ ↦ Real.exp (-u) * u ^ (s - 1)) 0 hn).mpr
            (by simpa [mul_zero] using
              Real.GammaIntegral_convergent (by linarith : 0 < s))).const_mul
            ((n : ℝ) ^ (s - 1))⁻¹
        refine hG.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
        dsimp [Function.comp_def]
        have hns : (n : ℝ) ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
        rw [Real.mul_rpow hn.le ht.le, neg_mul]
        field_simp [hns]
      have hofReal :
          ENNReal.ofReal (Real.Gamma s * (n : ℝ) ^ (-s)) =
            ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s - 1) * Real.exp (-(n : ℝ) * t)) := by
        rw [← integral_rpow_mul_exp_neg_mul (by linarith : 0 < s) n,
          MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_nonneg
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
              mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)]
      rw [hofReal]
      refine MeasureTheory.setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [f]
      rw [abs_mul, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos ht _), abs_of_pos (Real.exp_pos _), mul_assoc]
      have hchi : |(ZMod.χ₄ n : ℝ)| ≤ 1 := by
        rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left (by omega)]; norm_num
        · rw [ZMod.χ₄_eq_neg_one_pow (by omega)]; simp
      exact mul_le_of_le_one_left
        (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le) hchi
    have htop : (∑' n : ℕ+, ENNReal.ofReal (Real.Gamma s * (n : ℝ) ^ (-s))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hdom_sum]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top htop (tsum_le_tsum hle)
  rw [hint_tsum]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  dsimp [f]
  have hmul : (fun n : ℕ+ ↦ (ZMod.χ₄ n : ℝ) * t ^ (s - 1) * Real.exp (-(n : ℝ) * t)) =
      fun n : ℕ+ ↦ t ^ (s - 1) * ((ZMod.χ₄ n : ℝ) * Real.exp (-(n : ℝ) * t)) := by
    ext n
    ring
  rw [hmul, tsum_mul_left, tsum_chi4_mul_exp_neg t ht, div_eq_mul_inv]
  ring

/-! ### Differentiation under the integral sign and Theorem 1.1 (`\label{main}`) -/

private lemma hasDerivAt_two_mul_arctan_exp' (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 2 * Real.arctan (Real.exp u)) (1 / Real.cosh t) t := by
  have h := ((Real.hasDerivAt_arctan (Real.exp t)).comp t (Real.hasDerivAt_exp t)).const_mul 2
  refine h.congr_deriv ?_
  rw [Real.cosh_eq, Real.exp_neg]
  have he : Real.exp t ≠ 0 := Real.exp_ne_zero t
  field_simp [he]
  ring

private lemma integral_one_div_cosh_Ioi' :
    ∫ t in Ioi (0 : ℝ), 1 / Real.cosh t = Real.pi / 2 := by
  have hdom : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-t)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul 2
  have hint : IntegrableOn (fun t : ℝ ↦ 1 / Real.cosh t) (Ioi 0) := by
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_of_nonneg (one_div_nonneg.mpr (Real.cosh_pos t).le),
      div_le_iff₀ (Real.cosh_pos t), Real.cosh_eq]
    have h1 : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    ring_nf
    linarith [Real.exp_pos (-t), sq_nonneg (Real.exp (-t))]
  have htend : Tendsto (fun t : ℝ ↦ 2 * Real.arctan (Real.exp t)) atTop (𝓝 Real.pi) := by
    have h := ((Real.tendsto_arctan_atTop.comp Real.tendsto_exp_atTop).mono_right
      nhdsWithin_le_nhds).const_mul 2
    simpa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using h
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ hasDerivAt_two_mul_arctan_exp' t) hint htend]
  simp only [Real.exp_zero, Real.arctan_one]
  ring

private lemma hasDerivAt_integral_cosh_one :
    HasDerivAt (fun s : ℝ ↦ ∫ t in Ioi (0 : ℝ), t ^ (s - 1) / (2 * Real.cosh t))
      ((Real.pi / 2) * gammaCoshLogIntegral) 1 := by
  let F : ℝ → ℝ → ℝ := fun s t ↦ t ^ (s - 1) / (2 * Real.cosh t)
  let F' : ℝ → ℝ → ℝ := fun s t ↦ t ^ (s - 1) * Real.log t / (2 * Real.cosh t)
  let bound : ℝ → ℝ := fun t ↦
    if t ≤ 1 then 4 * t ^ (-(3 / 4 : ℝ)) else 16 * Real.exp (-(1 / 2 : ℝ) * t)
  have hbound_int : IntegrableOn bound (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · have hr : IntegrableOn (fun t : ℝ ↦ 4 * t ^ (-(3 / 4 : ℝ))) (Ioc 0 1) := by
        refine ((intervalIntegral.intervalIntegrable_rpow'
          (by norm_num : (-1 : ℝ) < -(3 / 4 : ℝ))).1).const_mul 4
      exact hr.congr_fun
        (fun t ht ↦ by dsimp [bound]; rw [ite_eq_left ht.2]) measurableSet_Ioc
    · have he : IntegrableOn (fun t : ℝ ↦ 16 * Real.exp (-(1 / 2 : ℝ) * t)) (Ioi 1) :=
        ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).mono_set
          (Ioi_subset_Ioi zero_le_one)).const_mul 16
      exact he.congr_fun
        (fun t (ht : 1 < t) ↦ by dsimp [bound]; rw [ite_eq_right (not_le.mpr ht)])
        measurableSet_Ioi
  have hF_meas : ∀ᶠ s in 𝓝 (1 : ℝ), AEStronglyMeasurable (F s) (volume.restrict (Ioi 0)) := by
    filter_upwards with s
    exact Measurable.aestronglyMeasurable (by dsimp [F]; fun_prop)
  have hF_int : IntegrableOn (F 1) (Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-t)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul 2
    refine hdom.mono' (Measurable.aestronglyMeasurable (by dsimp [F]; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    dsimp [F]
    rw [sub_self, Real.rpow_zero, abs_of_pos (by positivity),
      div_le_iff₀ (by positivity), Real.cosh_eq]
    have h1 : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-t)]
  have hF'_meas : AEStronglyMeasurable (F' 1) (volume.restrict (Ioi 0)) :=
    Measurable.aestronglyMeasurable (by dsimp [F']; fun_prop)
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ s ∈ Metric.ball (1 : ℝ) (1 / 2), ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    dsimp [F', bound]
    rw [abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _),
      abs_of_pos (by positivity : 0 < 2 * Real.cosh t)]
    split_ifs with ht1
    · have hrpow : t ^ (s - 1) ≤ t ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
      have hlog : |Real.log t| ≤ 4 * t ^ (-(1 / 4 : ℝ)) := by
        rw [abs_of_nonpos (Real.log_nonpos ht.le ht1), ← Real.log_inv]
        have hq : 0 < t ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos ht _
        have h4 : t⁻¹ = (t ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
          norm_num
          exact (Real.rpow_neg_one t).symm
        rw [h4, Real.log_pow]
        push_cast
        have hle : Real.log (t ^ (-(1 / 4 : ℝ))) ≤ t ^ (-(1 / 4 : ℝ)) :=
          (Real.log_le_sub_one_of_pos hq).trans (by linarith)
        nlinarith
      calc
        t ^ (s - 1) * |Real.log t| / (2 * Real.cosh t)
          ≤ t ^ (s - 1) * |Real.log t| :=
            div_le_self (by positivity) (by
              rw [Real.cosh_eq]
              have h1 := Real.add_one_le_exp t
              have h2 := Real.add_one_le_exp (-t)
              linarith)
        _ ≤ t ^ (-(1 / 2 : ℝ)) * (4 * t ^ (-(1 / 4 : ℝ))) := by gcongr
        _ = 4 * (t ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 4 : ℝ))) := by ring
        _ = 4 * t ^ (-(3 / 4 : ℝ)) := by
            rw [← Real.rpow_add ht]
            congr 2
            norm_num
    · have ht1' : 1 < t := not_le.mp ht1
      have hrpow : t ^ (s - 1) ≤ t ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht1'.le (by linarith)
      have hlog : |Real.log t| ≤ t := by
        rw [abs_of_nonneg (Real.log_nonneg ht1'.le)]
        exact (Real.log_le_sub_one_of_pos ht).trans (by linarith)
      have hexp4 : t ≤ 4 * Real.exp (t / 4) := by
        have h1 := Real.add_one_le_exp (t / 4)
        linarith
      have hsq : t ^ (3 / 2 : ℝ) ≤ 16 * Real.exp (t / 2) := by
        have hpow : t ^ (3 / 2 : ℝ) ≤ t ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le ht1'.le (by norm_num)
        rw [Real.rpow_two] at hpow
        have hsq' : t ^ 2 ≤ 16 * Real.exp (t / 2) := by
          calc
            t ^ 2 ≤ (4 * Real.exp (t / 4)) ^ 2 := by gcongr
            _ = 16 * (Real.exp (t / 4) * Real.exp (t / 4)) := by ring
            _ = 16 * Real.exp (t / 2) := by
                rw [← Real.exp_add]
                congr 2
                ring
        linarith
      have hcosh : Real.exp t ≤ 2 * Real.cosh t := by
        rw [Real.cosh_eq]
        linarith [Real.exp_pos (-t)]
      calc
        t ^ (s - 1) * |Real.log t| / (2 * Real.cosh t)
          ≤ (t ^ (1 / 2 : ℝ) * t) / Real.exp t := by
            gcongr
        _ = t ^ (3 / 2 : ℝ) / Real.exp t := by
            congr 1
            have h1 : t ^ (1 / 2 : ℝ) * t = t ^ (1 / 2 : ℝ) * t ^ (1 : ℝ) := by simp
            rw [h1, ← Real.rpow_add ht]
            congr 1
            norm_num
        _ ≤ (16 * Real.exp (t / 2)) / Real.exp t := by gcongr
        _ = 16 * Real.exp (-(1 / 2 : ℝ) * t) := by
            rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
            congr 2
            ring
  have hderiv : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ s ∈ Metric.ball (1 : ℝ) (1 / 2), HasDerivAt (fun u ↦ F u t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) s _
    have h1 : HasDerivAt (fun u : ℝ ↦ t ^ (u - 1)) (t ^ (s - 1) * Real.log t) s :=
      (HasDerivAt.const_rpow (f := fun u : ℝ ↦ u - 1) (x := s) ht
        ((hasDerivAt_id s).sub_const 1)).congr_deriv (by ring)
    simpa [F, F'] using h1.div_const (2 * Real.cosh t)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (1 : ℝ) (by norm_num)) hF_meas hF_int hF'_meas hbound hbound_int hderiv).2
  refine hd.congr_deriv ?_
  have heq : (∫ t in Ioi (0 : ℝ), F' 1 t) =
      (1 / 2) * ∫ t in Ioi (0 : ℝ), Real.log t / Real.cosh t := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp [F']
    rw [sub_self, Real.rpow_zero, one_mul]
    ring
  rw [heq, gammaCoshLogIntegral_def]
  field_simp [Real.pi_ne_zero]

/-- **Derivative at `s = 1` (`main.tex` line 451)**:
`d/ds|_{s = 1} (Γ(s) L(s, χ)) = (π / 2) I`. -/
theorem hasDerivAt_Gamma_mul_LFunction_chi4_one :
    HasDerivAt (fun s : ℝ ↦ Real.Gamma s * (DirichletCharacter.LFunction chi4 s).re)
      ((Real.pi / 2) * gammaCoshLogIntegral) 1 := by
  let F : ℝ → ℝ := fun s ↦ Real.Gamma s * (DirichletCharacter.LFunction chi4 s).re
  let G : ℝ → ℝ := fun s ↦ ∫ t in Ioi (0 : ℝ), t ^ (s - 1) / (2 * Real.cosh t)
  have hF_diff : DifferentiableAt ℝ F 1 := by
    have hG1 : DifferentiableAt ℝ Real.Gamma 1 :=
      Real.differentiableAt_Gamma fun m h ↦ by
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
    have hL1 : DifferentiableAt ℝ (fun s : ℝ ↦ (DirichletCharacter.LFunction chi4 s).re) 1 := by
      have hL : Differentiable ℂ (DirichletCharacter.LFunction chi4) :=
        DirichletCharacter.differentiable_LFunction chi4_ne_one
      have hL' : Differentiable ℝ (fun s : ℝ ↦ (DirichletCharacter.LFunction chi4 s).re) :=
        (Complex.reCLM.differentiable.comp (hL.restrictScalars ℝ)).comp
          Complex.ofRealCLM.differentiable
      exact hL'.differentiableAt
    exact hG1.mul hL1
  have hwithin : HasDerivWithinAt F ((Real.pi / 2) * gammaCoshLogIntegral) (Ioi 1) 1 := by
    have hG_within : HasDerivWithinAt G ((Real.pi / 2) * gammaCoshLogIntegral) (Ioi 1) 1 :=
      hasDerivAt_integral_cosh_one.hasDerivWithinAt
    have heq_ev : F =ᶠ[𝓝[Ioi (1 : ℝ)] 1] G := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact Gamma_mul_LFunction_chi4_eq_integral (Set.mem_Ioi.mp hs)
    have hF1_eq_G1 : F 1 = G 1 := by
      have hlimF : Tendsto F (𝓝[Ioi (1 : ℝ)] 1) (𝓝 (F 1)) :=
        hF_diff.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
      have hlimG : Tendsto G (𝓝[Ioi (1 : ℝ)] 1) (𝓝 (G 1)) :=
        hasDerivAt_integral_cosh_one.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 1))
      exact tendsto_nhds_unique hlimF (hlimG.congr' heq_ev.symm)
    exact hG_within.congr_of_eventuallyEq heq_ev hF1_eq_G1
  have hclm := (uniqueDiffWithinAt_Ioi (1 : ℝ)).eq hF_diff.hasDerivAt.hasDerivWithinAt hwithin
  have huniq : deriv F 1 = (Real.pi / 2) * gammaCoshLogIntegral := by
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hclm
  rw [← huniq]
  exact hF_diff.hasDerivAt

private lemma Gamma_one_mul_LFunction_chi4_one_re :
    Real.Gamma 1 * (DirichletCharacter.LFunction chi4 1).re = Real.pi / 4 := by
  have hlim1 :
      Tendsto (fun s : ℝ ↦ Real.Gamma s * (DirichletCharacter.LFunction chi4 s).re)
        (𝓝[>] (1 : ℝ)) (𝓝 (Real.Gamma 1 * (DirichletCharacter.LFunction chi4 1).re)) :=
    hasDerivAt_Gamma_mul_LFunction_chi4_one.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have hlim2 :
      Tendsto (fun s : ℝ ↦ ∫ t in Ioi (0 : ℝ), t ^ (s - 1) / (2 * Real.cosh t))
        (𝓝[>] (1 : ℝ)) (𝓝 (∫ t in Ioi (0 : ℝ), t ^ ((1 : ℝ) - 1) / (2 * Real.cosh t))) :=
    hasDerivAt_integral_cosh_one.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have hlim2' :
      Tendsto (fun s : ℝ ↦ Real.Gamma s * (DirichletCharacter.LFunction chi4 s).re)
        (𝓝[>] (1 : ℝ)) (𝓝 (∫ t in Ioi (0 : ℝ), t ^ ((1 : ℝ) - 1) / (2 * Real.cosh t))) :=
    hlim2.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      exact (Gamma_mul_LFunction_chi4_eq_integral hs).symm)
  rw [tendsto_nhds_unique hlim1 hlim2']
  have heq : (∫ t in Ioi (0 : ℝ), t ^ ((1 : ℝ) - 1) / (2 * Real.cosh t)) =
      (1 / 2) * ∫ t in Ioi (0 : ℝ), 1 / Real.cosh t := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [sub_self, Real.rpow_zero]
    ring
  rw [heq, integral_one_div_cosh_Ioi']
  ring

private def sigmaReprShellEquiv :
    (Σ n : ℕ+, (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprShell n) ≃
      {p : ℤ × ℤ // p ≠ 0} where
  toFun x := ⟨x.2.1, by
    have h := mem_reprShell_twoSquares.mp x.2.2
    intro h0
    have h1 : x.2.1.1 = 0 := congrArg Prod.fst h0
    have h2 : x.2.1.2 = 0 := congrArg Prod.snd h0
    rw [h1, h2] at h
    norm_num at h
    have hpos : (0 : ℤ) < (x.1 : ℕ) := Nat.cast_pos.mpr x.1.pos
    linarith⟩
  invFun v := ⟨⟨(v.1.1 ^ 2 + v.1.2 ^ 2).toNat, by
    have hpos : 0 < v.1.1 ^ 2 + v.1.2 ^ 2 := by
      rcases eq_or_ne v.1.1 0 with h1 | h1
      · have h2 : v.1.2 ≠ 0 := fun h2 ↦ v.2 (Prod.ext h1 h2)
        have hsq : 0 < v.1.2 ^ 2 := sq_pos_of_ne_zero h2
        have h1sq : v.1.1 ^ 2 = 0 := by rw [h1]; norm_num
        linarith
      · have hsq : 0 < v.1.1 ^ 2 := sq_pos_of_ne_zero h1
        have hnn : 0 ≤ v.1.2 ^ 2 := sq_nonneg v.1.2
        linarith
    exact Int.lt_toNat.mpr (by simpa using hpos)⟩, ⟨v.1, by
    rw [mem_reprShell_twoSquares]
    have hnn : 0 ≤ v.1.1 ^ 2 + v.1.2 ^ 2 := by positivity
    simpa using (Int.toNat_of_nonneg hnn).symm⟩⟩
  left_inv x := by
    rcases x with ⟨n, ⟨v, hv⟩⟩
    have hv' := mem_reprShell_twoSquares.mp hv
    have hn : (⟨(v.1 ^ 2 + v.2 ^ 2).toNat, by
        rw [hv']; exact n.pos⟩ : ℕ+) = n := by
      ext
      dsimp
      rw [hv']
      exact Int.toNat_natCast n
    refine Sigma.ext hn ((Subtype.heq_iff_coe_eq ?_).mpr rfl)
    intro w
    rw [congrArg PNat.val hn]
  right_inv v := Subtype.ext rfl

private lemma epsteinZeta_formSquare_eq {s : ℂ} (hs : 1 < s.re) :
    epsteinZeta ⟨1, 0, 1⟩ s = 4 * riemannZeta s * DirichletCharacter.LFunction chi4 s := by
  have hsum := summable_epsteinZeta formSquare_a_pos formSquare_discrim_pos hs
  have htsum := sigmaReprShellEquiv.tsum_eq
    (fun v : {p : ℤ × ℤ // p ≠ 0} ↦
      (((⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).eval (v.1.1 : ℝ) (v.1.2 : ℝ) : ℂ) ^ (-s)))
  rw [epsteinZeta_def, ← htsum]
  have hsigma := (hsum.comp_injective sigmaReprShellEquiv.injective).tsum_sigma'
    fun _ ↦ Summable.of_finite
  simp_rw [Function.comp_def] at hsigma
  rw [hsigma, ← tsum_sumTwoSquares_mul_cpow_neg hs]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype]
  have hconst : ∀ v : (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprShell n,
      (((⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).eval
        ((sigmaReprShellEquiv ⟨n, v⟩).1.1 : ℝ) ((sigmaReprShellEquiv ⟨n, v⟩).1.2 : ℝ) : ℂ) ^ (-s)) =
      (n : ℂ) ^ (-s) := by
    intro v
    have hv := mem_reprShell_twoSquares.mp v.2
    congr 1
    have hfst : ((sigmaReprShellEquiv ⟨n, v⟩).1.1 : ℝ) = (v.1.1 : ℝ) := rfl
    have hsnd : ((sigmaReprShellEquiv ⟨n, v⟩).1.2 : ℝ) = (v.1.2 : ℝ) := rfl
    rw [hfst, hsnd, TauCeti.BinaryQuadraticForm.eval_def]
    dsimp
    have hcast : ((v.1.1 : ℝ) ^ 2 + (v.1.2 : ℝ) ^ 2) = (n : ℝ) := by exact_mod_cast hv
    calc
      (((1 : ℝ) * (v.1.1 : ℝ) ^ 2 + 0 * (v.1.1 : ℝ) * (v.1.2 : ℝ) +
          1 * (v.1.2 : ℝ) ^ 2 : ℝ) : ℂ)
        = (((v.1.1 : ℝ) ^ 2 + (v.1.2 : ℝ) ^ 2 : ℝ) : ℂ) := by congr 1; ring
      _ = (n : ℂ) := by exact_mod_cast hcast
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    sumTwoSquaresCount_def, TauCeti.BinaryQuadraticForm.reprCount_def]

private lemma riemannZeta_ofReal_im {s : ℝ} (hs : 1 < s) : (riemannZeta s).im = 0 := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hs)]
  have hreal : (∑' n : ℕ, 1 / (n : ℂ) ^ (s : ℂ)) =
      ((∑' n : ℕ, 1 / (n : ℝ) ^ s : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  rw [hreal, Complex.ofReal_im]

private lemma gammaCoshLogIntegral_eq_neg_log_two_mul_norm_eta_sq :
    gammaCoshLogIntegral = -Real.log (2 * ‖ModularForm.eta I‖ ^ 2) := by
  have hKL₀ := kroneckerLimitFormula formSquare_a_pos formSquare_discrim_pos
  have hD₀ : -(⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℝ).discrim = 4 := by
    norm_num [TauCeti.BinaryQuadraticForm.discrim_def, discrim]
  have hsq4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlim1 :
      Tendsto
        (fun s : ℝ ↦
          (2 / Real.pi) * (riemannZeta s).re * (DirichletCharacter.LFunction chi4 s).re -
            (riemannZeta (2 * s - 1)).re)
        (𝓝[>] (1 : ℝ)) (𝓝 (-Real.log (2 * ‖ModularForm.eta I‖ ^ 2))) := by
    have hKL₀' := hKL₀
    rw [formRoot_formSquare_eq, hD₀, hsq4] at hKL₀'
    norm_num at hKL₀'
    have hlog_eq : Real.log ((√4)⁻¹ / ‖ModularForm.eta I‖ ^ 2) =
        -Real.log (2 * ‖ModularForm.eta I‖ ^ 2) := by
      rw [hsq4, show (2 : ℝ)⁻¹ / ‖ModularForm.eta I‖ ^ 2 =
        (2 * ‖ModularForm.eta I‖ ^ 2)⁻¹ by ring, Real.log_inv]
    rw [hlog_eq] at hKL₀'
    refine hKL₀'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    rw [epsteinZeta_formSquare_eq (by simpa using hs), mul_assoc,
      show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, mul_re,
      riemannZeta_ofReal_im hs, zero_mul, sub_zero]
    field_simp [Real.pi_ne_zero]
  let F : ℝ → ℝ := fun s ↦ Real.Gamma s * (DirichletCharacter.LFunction chi4 s).re
  have hF1 : F 1 = Real.pi / 4 := Gamma_one_mul_LFunction_chi4_one_re
  have hslope : Tendsto (fun s : ℝ ↦ (F s - F 1) / (s - 1)) (𝓝[>] (1 : ℝ))
      (𝓝 ((Real.pi / 2) * gammaCoshLogIntegral)) := by
    have hs1 := hasDerivAt_Gamma_mul_LFunction_chi4_one.tendsto_slope.mono_left
      (nhdsWithin_mono (1 : ℝ) (s := Set.Ioi 1) (t := {1}ᶜ) fun _ hs ↦ ne_of_gt hs)
    refine hs1.congr fun s ↦ ?_
    rw [slope_def_field]
  have hzeta2 : Tendsto (fun s : ℝ ↦ (2 * s - 2) * (riemannZeta (2 * s - 1)).re)
      (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have hmap : Tendsto (fun s : ℝ ↦ 2 * (s : ℂ) - 1) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h := (Continuous.tendsto
            (by fun_prop : Continuous fun s : ℝ ↦ 2 * (s : ℂ) - 1) 1).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 1))
        norm_num at h
        exact h
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
        intro h
        have := congrArg Complex.re h
        simp only [sub_re, mul_re, ofReal_re, one_re] at this
        norm_num at this
        linarith
    have hres := Complex.continuous_re.continuousAt.tendsto.comp (riemannZeta_residue_one.comp hmap)
    refine hres.congr fun s ↦ ?_
    dsimp [Function.comp_def]
    have hcast : 2 * (s : ℂ) - 1 - 1 = (((2 * s - 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [hcast, Complex.re_ofReal_mul]
  have hL_cont : Tendsto (fun s : ℝ ↦ (DirichletCharacter.LFunction chi4 s).re) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction chi4 1).re) := by
    have hL : Differentiable ℂ (DirichletCharacter.LFunction chi4) :=
      DirichletCharacter.differentiable_LFunction chi4_ne_one
    exact ((Complex.continuous_re.comp (hL.continuous.comp Complex.continuous_ofReal)).tendsto 1
      ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have hterm1 :
      Tendsto
        (fun s : ℝ ↦
          (2 / Real.pi) *
            ((riemannZeta s).re - 2 * Real.Gamma s * (riemannZeta (2 * s - 1)).re) *
            (DirichletCharacter.LFunction chi4 s).re)
        (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := 2 / Real.pi)).mul
      tendsto_riemannZeta_sub_two_mul_Gamma_mul).mul hL_cont
    simpa using h
  have hterm2 :
      Tendsto
        (fun s : ℝ ↦
          (2 / Real.pi) * ((F s - F 1) / (s - 1)) *
            ((2 * s - 2) * (riemannZeta (2 * s - 1)).re))
        (𝓝[>] (1 : ℝ)) (𝓝 gammaCoshLogIntegral) := by
    have h := ((tendsto_const_nhds (x := 2 / Real.pi)).mul hslope).mul hzeta2
    have hlim : (2 / Real.pi) * ((Real.pi / 2) * gammaCoshLogIntegral) * 1 =
        gammaCoshLogIntegral := by
      field_simp [Real.pi_ne_zero]
    rwa [hlim] at h
  have hlim2 :
      Tendsto
        (fun s : ℝ ↦
          (2 / Real.pi) * (riemannZeta s).re * (DirichletCharacter.LFunction chi4 s).re -
            (riemannZeta (2 * s - 1)).re)
        (𝓝[>] (1 : ℝ)) (𝓝 gammaCoshLogIntegral) := by
    have hsum := hterm1.add hterm2
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs.ne'
    have hF_eval : F s - F 1 =
        Real.Gamma s * (DirichletCharacter.LFunction chi4 s).re - Real.pi / 4 := by
      rw [← hF1]
    dsimp [F] at hF_eval ⊢
    rw [hF_eval]
    field_simp [hs1, Real.pi_ne_zero]
    ring
  exact (tendsto_nhds_unique hlim1 hlim2).symm

/-- **Theorem 1.1 (`\label{main}`, first equality)**:
`θ(i) = (2π)^(-1/4) √(Γ(1/4) / Γ(3/4))`. -/
theorem jacobiTheta_I_eq :
    jacobiTheta I =
      (((2 * Real.pi) ^ (-(1 / 4 : ℝ)) *
        Real.sqrt (Real.Gamma (1 / 4 : ℝ) / Real.Gamma (3 / 4 : ℝ)) : ℝ) : ℂ) := by
  rw [jacobiTheta_I_eq_sqrt_two_mul_norm_eta_I
    (kroneckerLimitFormula formSquare_a_pos formSquare_discrim_pos)
    (kroneckerLimitFormula formSquareAlt_a_pos formSquareAlt_discrim_pos)]
  congr 1
  have hI_eq : Real.log ((2 * ‖ModularForm.eta I‖ ^ 2)⁻¹) =
      Real.log ((Real.Gamma (3 / 4 : ℝ) / Real.Gamma (1 / 4 : ℝ)) * Real.sqrt (2 * Real.pi)) := by
    rw [Real.log_inv, ← gammaCoshLogIntegral_eq_neg_log_two_mul_norm_eta_sq,
      gammaCoshLogIntegral_eq]
  have heta_pos : 0 < ‖ModularForm.eta I‖ :=
    norm_pos_iff.mpr (ModularForm.eta_ne_zero (by simp))
  have hG14 : 0 < Real.Gamma (1 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG34 : 0 < Real.Gamma (3 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have harg := Real.log_injOn_pos
    (inv_pos.mpr (mul_pos two_pos (sq_pos_of_pos heta_pos)))
    (mul_pos (div_pos hG34 hG14) (Real.sqrt_pos.mpr h2pi)) hI_eq
  have hlhs_nonneg : 0 ≤ Real.sqrt 2 * ‖ModularForm.eta I‖ := by positivity
  have hrhs_nonneg : 0 ≤ (2 * Real.pi) ^ (-(1 / 4 : ℝ)) *
      Real.sqrt (Real.Gamma (1 / 4 : ℝ) / Real.Gamma (3 / 4 : ℝ)) := by positivity
  have hsq_eq : (Real.sqrt 2 * ‖ModularForm.eta I‖) ^ 2 =
      ((2 * Real.pi) ^ (-(1 / 4 : ℝ)) *
        Real.sqrt (Real.Gamma (1 / 4 : ℝ) / Real.Gamma (3 / 4 : ℝ))) ^ 2 := by
    have hpow2 : ((2 * Real.pi) ^ (-(1 / 4 : ℝ))) ^ 2 = (2 * Real.pi) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h2pi.le]
      congr 1
      norm_num
    rw [mul_pow, Real.sq_sqrt (by norm_num), mul_pow, hpow2,
      Real.sq_sqrt (div_nonneg hG14.le hG34.le)]
    have hinv : 2 * ‖ModularForm.eta I‖ ^ 2 =
        (Real.Gamma (1 / 4 : ℝ) / Real.Gamma (3 / 4 : ℝ)) * (Real.sqrt (2 * Real.pi))⁻¹ := by
      have h1 : 2 * ‖ModularForm.eta I‖ ^ 2 ≠ 0 := by positivity
      have h2 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi).ne'
      field_simp [h1, h2, hG14.ne', hG34.ne'] at harg ⊢
      linarith
    rw [hinv, Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi.le]
    ring
  nlinarith

/-- **Theorem 1.1 (`\label{main}`, second equality)**:
`θ(i) = Γ(1/4) / (π^(3/4) √2)`. -/
theorem jacobiTheta_I_eq_gamma :
    jacobiTheta I =
      ((Real.Gamma (1 / 4 : ℝ) / (Real.pi ^ (3 / 4 : ℝ) * Real.sqrt 2) : ℝ) : ℂ) := by
  rw [jacobiTheta_I_eq]
  congr 1
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
  norm_num at hrefl
  rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four] at hrefl
  have hG14 : 0 < Real.Gamma (1 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG34 : 0 < Real.Gamma (3 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hlhs_nonneg : 0 ≤ (2 * Real.pi) ^ (-(1 / 4 : ℝ)) *
      Real.sqrt (Real.Gamma (1 / 4 : ℝ) / Real.Gamma (3 / 4 : ℝ)) := by positivity
  have hrhs_nonneg : 0 ≤ Real.Gamma (1 / 4 : ℝ) / (Real.pi ^ (3 / 4 : ℝ) * Real.sqrt 2) := by
    positivity
  have hfourth :
      ((2 * Real.pi) ^ (-(1 / 4 : ℝ)) *
        Real.sqrt (Real.Gamma (1 / 4 : ℝ) / Real.Gamma (3 / 4 : ℝ))) ^ 4 =
      (Real.Gamma (1 / 4 : ℝ) / (Real.pi ^ (3 / 4 : ℝ) * Real.sqrt 2)) ^ 4 := by
    have h1 : ((2 * Real.pi) ^ (-(1 / 4 : ℝ))) ^ 4 = (2 * Real.pi)⁻¹ := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul h2pi.le,
        show (-(1 / 4 : ℝ)) * (4 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    have h2 : (Real.sqrt (Real.Gamma (1 / 4 : ℝ) / Real.Gamma (3 / 4 : ℝ))) ^ 4 =
        (Real.Gamma (1 / 4 : ℝ) / Real.Gamma (3 / 4 : ℝ)) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (div_nonneg hG14.le hG34.le)]
    have h3 : (Real.pi ^ (3 / 4 : ℝ)) ^ 4 = Real.pi ^ 3 := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hpi.le,
        show (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have h4 : (Real.sqrt 2) ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [mul_pow, h1, h2]
    conv_rhs => rw [div_pow, mul_pow, h3, h4]
    have hG34_eq : Real.Gamma (3 / 4 : ℝ) = Real.pi * Real.sqrt 2 / Real.Gamma (1 / 4 : ℝ) := by
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      field_simp [hG14.ne'] at hrefl ⊢
      nlinarith
    rw [hG34_eq]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hG14.ne', hpi.ne']
    rw [hsq2]
    norm_num
  have hsq :
      ((2 * Real.pi) ^ (-(1 / 4 : ℝ)) *
        Real.sqrt (Real.Gamma (1 / 4 : ℝ) / Real.Gamma (3 / 4 : ℝ))) ^ 2 =
      (Real.Gamma (1 / 4 : ℝ) / (Real.pi ^ (3 / 4 : ℝ) * Real.sqrt 2)) ^ 2 := by
    have h1 : 0 ≤ ((2 * Real.pi) ^ (-(1 / 4 : ℝ)) *
        Real.sqrt (Real.Gamma (1 / 4 : ℝ) / Real.Gamma (3 / 4 : ℝ))) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (Real.Gamma (1 / 4 : ℝ) / (Real.pi ^ (3 / 4 : ℝ) * Real.sqrt 2)) ^ 2 :=
      sq_nonneg _
    nlinarith [show ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 from fun x ↦ by ring]
  nlinarith

end Papers.arxiv_2107_07245
