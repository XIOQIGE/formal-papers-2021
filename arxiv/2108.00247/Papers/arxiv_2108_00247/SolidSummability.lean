module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Xu, "Fourier orthogonal series on a
   paraboloid", arXiv:2108.00247, https://arxiv.org/abs/2108.00247. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00247.SolidTransBounds
public import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.Summability
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.SchurTest
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Pseudo-Convolution Bounds and Cesàro Summability on the Solid Paraboloid

Formalizes Proposition 4.8 (`\label{prop:f*gV}`, `main.tex:1431--1442`), Theorem 4.9
(`main.tex:1459--1474`), and Theorem 4.10 (`main.tex:1476--1491`) of Yuan Xu,
*Fourier orthogonal series on a paraboloid* (`arXiv:2108.00247v1`), under standard Lean axioms and
the allowlisted `ParabolicBiangle` pillars (`castell_filbir_xu_parabolicCesaroKernel_corner_l1_bdd`
and `koornwinder_schwartz_parabolic_product`):

* Proposition 4.8 (`solidPseudoConv_l1_le`, `solidPseudoConv_eLpNorm_le_of_symm`,
  `solidPseudoConv_uniform_le_of_symm`) and asymmetric counterexample
  (`exists_asymmetric_solidPseudoConv_unbounded`): unconditional $L^1$ boundedness, $L^p$ and
  $C(\mathbb{V}^{d+1})$ bounds under kernel symmetry, and $L^2$/$L^\infty$ failure without
  symmetry.
* Theorem 4.9 (`solidCesaroMean_tendsto_cap_uniform`, `solidCesaroMean_tendsto_cap_sSup`):
  uniform convergence of Cesàro `(C, δ)` means on the cap `t = 1` for
  `β + γ + μ + (d + 2) / 2 < δ`.
* Theorem 4.10 (`solidCesaroKernel_nonneg`, `solidCesaroMean_nonneg`, `solidCesaroKernel_l1_bdd`,
  `solidCesaroMean_tendsto_uniform_forall`, `solidCesaroMean_tendsto_uniform`,
  `solidCesaroMean_tendsto_eLpNorm`, `solidCesaroMean_joint_nonvacuity_witness`):
  positivity for `2 * β + 2 * μ + γ + d + 3 ≤ δ` and convergence in $C(\mathbb{V}^{d+1})$ and
  $L^p(\mathbb{V}^{d+1}; W_{\beta,\gamma,\mu})$ (`1 ≤ p < ∞`) for
  `β + μ + γ + (d + 2) / 2 < δ` when `β + μ + (d - 1) / 2 ≤ γ`.
* `erratum_reprodSV1_unprimed_const_ne`: Section 4 normalization discrepancy witness (`2π ≠ 1`)
  for `main.tex:1227, 1335`.

## Formalization Notes

* `main.tex:1227, 1335` (Theorem 4.3 `(4.6)` and Definition 4.5): the prefactor
  `c = c_{μ + (d - 1)/2, β - 1} * c_β * c_μ` uses unprimed `c_{μ + (d - 1)/2, β - 1}` instead of
  `c'_{μ + (d - 1)/2, β - 1}` and `c_μ` instead of `c_{μ - 1/2}`; witnessed by
  `erratum_reprodSV1_unprimed_const_ne` (`2π ≠ 1`).
* `main.tex:1431--1442` (Proposition 4.8) omits kernel symmetry of `solidTransOp d β γ μ g` in
  its $L^p$ (`1 < p < ∞`) and $C(\mathbb{V}^{d+1})$ statements; see
  `exists_asymmetric_solidPseudoConv_unbounded` for an explicit counterexample on
  `paraboloidSolid 2` at `β = 0`, `γ = 0`, `μ = 1 / 2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_00247

open Finset MeasureTheory Metric Set
open scoped ENNReal Nat Polynomial RealInnerProductSpace Topology

/-! ## 1. Proposition 4.8 (`solidPseudoConv` Bounds and Asymmetric Counterexample) -/

private lemma solidTransOp_slice_enorm_le {d : ℕ} {β γ μ M C : ℝ} (hC_pos : 0 < C)
    {g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ}
    (hg_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Integrable (g (Real.sqrt t, t))
        (ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2)) ∧
      ∫ z, |g (Real.sqrt t, t) z|
        ∂(ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2)) ≤ M)
    (hC : ∀ (q : paraboloidSolid d) (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ),
      Integrable (g (Real.sqrt q.1.2, q.1.2))
        (ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2)) →
      Integrable (fun p ↦ solidTransOp d β γ μ g q p) (paraboloidSolidMeasure d β γ μ) ∧
        ∫ p, |solidTransOp d β γ μ g q p| ∂(paraboloidSolidMeasure d β γ μ) ≤
          C * ∫ z, |g (Real.sqrt q.1.2, q.1.2) z|
            ∂(ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2)))
    (q : paraboloidSolid d) :
    ∫⁻ p, ‖solidTransOp d β γ μ g q p‖ₑ ∂(paraboloidSolidMeasure d β γ μ) ≤
      ENNReal.ofReal (C * M) := by
  obtain ⟨hq_int, hq_le⟩ := hC q g (hg_bdd q.1.2 (paraboloidSolid_snd_mem_Icc d q)).1
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hq_int]
  simp only [Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (hq_le.trans
    (mul_le_mul_of_nonneg_left (hg_bdd q.1.2 (paraboloidSolid_snd_mem_Icc d q)).2 hC_pos.le))

private lemma integrable_solidPseudoConv_of_integrable {d : ℕ} {β γ μ M : ℝ}
    (hγ : -1 < γ) (hbm : -1 / 2 < β + μ + ((d : ℝ) - 1) / 2) (hμ : -1 / 2 < μ)
    {f : paraboloidSolid d → ℝ} {g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ}
    (hg_meas : Measurable (Function.uncurry g))
    (hg_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Integrable (g (Real.sqrt t, t))
        (ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2)) ∧
      ∫ z, |g (Real.sqrt t, t) z|
        ∂(ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2)) ≤ M)
    (hf : Integrable f (paraboloidSolidMeasure d β γ μ))
    {C : ℝ} (hC_pos : 0 < C)
    (hC : ∀ (q : paraboloidSolid d) (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ),
      Integrable (g (Real.sqrt q.1.2, q.1.2))
        (ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2)) →
      Integrable (fun p ↦ solidTransOp d β γ μ g q p) (paraboloidSolidMeasure d β γ μ) ∧
        ∫ p, |solidTransOp d β γ μ g q p| ∂(paraboloidSolidMeasure d β γ μ) ≤
          C * ∫ z, |g (Real.sqrt q.1.2, q.1.2) z|
            ∂(ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2))) :
    Integrable (fun pq : paraboloidSolid d × paraboloidSolid d ↦
        f pq.1 * solidTransOp d β γ μ g pq.1 pq.2)
      ((paraboloidSolidMeasure d β γ μ).prod (paraboloidSolidMeasure d β γ μ)) ∧
      Integrable (solidPseudoConv d β γ μ f g) (paraboloidSolidMeasure d β γ μ) := by
  let ν := paraboloidSolidMeasure d β γ μ
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_paraboloidSolidMeasure (by linarith) hγ hμ
  have hK_sm := stronglyMeasurable_uncurry_solidTransOp d β γ μ hg_meas
  have hF_aesm : AEStronglyMeasurable (fun pq : paraboloidSolid d × paraboloidSolid d ↦
      f pq.1 * solidTransOp d β γ μ g pq.1 pq.2) (ν.prod ν) :=
    hf.aestronglyMeasurable.comp_fst.mul hK_sm.aestronglyMeasurable
  have hfin : ∫⁻ pq : paraboloidSolid d × paraboloidSolid d,
      ‖f pq.1 * solidTransOp d β γ μ g pq.1 pq.2‖ₑ ∂(ν.prod ν) < ⊤ := by
    have hm_row : AEMeasurable (fun pq : paraboloidSolid d × paraboloidSolid d ↦
        ‖f pq.1‖ₑ * ‖solidTransOp d β γ μ g pq.1 pq.2‖ₑ) (ν.prod ν) :=
      hf.aestronglyMeasurable.comp_fst.eNorm.mul hK_sm.measurable.eNorm.aemeasurable
    simp_rw [eNorm_mul]; rw [lintegral_prod _ hm_row]
    have hrow : ∀ q : paraboloidSolid d,
        ∫⁻ p, ‖f q‖ₑ * ‖solidTransOp d β γ μ g q p‖ₑ ∂ν ≤ ‖f q‖ₑ * ENNReal.ofReal (C * M) :=
      fun q ↦ by
        have hm : Measurable fun p ↦ ‖solidTransOp d β γ μ g q p‖ₑ :=
          (hK_sm.measurable.comp measurable_prodMk_left).eNorm
        rw [lintegral_const_mul _ hm]
        exact mul_le_mul_of_nonneg_left (solidTransOp_slice_enorm_le hC_pos hg_bdd hC q) bot_le
    calc ∫⁻ q, ∫⁻ p, ‖f q‖ₑ * ‖solidTransOp d β γ μ g q p‖ₑ ∂ν ∂ν
        ≤ ∫⁻ q, ‖f q‖ₑ * ENNReal.ofReal (C * M) ∂ν := lintegral_mono hrow
      _ = (∫⁻ q, ‖f q‖ₑ ∂ν) * ENNReal.ofReal (C * M) :=
          lintegral_mul_const'' _ hf.aestronglyMeasurable.eNorm
      _ < ⊤ := ENNReal.mul_lt_top hf.2 ENNReal.ofReal_lt_top
  have hF_int : Integrable (fun pq : paraboloidSolid d × paraboloidSolid d ↦
      f pq.1 * solidTransOp d β γ μ g pq.1 pq.2) (ν.prod ν) := ⟨hF_aesm, hfin⟩
  have hS : Integrable (fun q ↦ ∫ p, f p * solidTransOp d β γ μ g p q ∂ν) ν :=
    hF_int.integral_prod_right
  exact ⟨hF_int, hS.congr (Filter.Eventually.of_forall fun q ↦
    (solidPseudoConv_def d β γ μ f g q).symm)⟩

/-- **Proposition 4.8 (`p = 1`)** (`main.tex:1431-1437`): unconditional $L^1$ boundedness of
`solidPseudoConv` for all jointly measurable, slice-integrable kernels `g`. -/
theorem solidPseudoConv_l1_le {d : ℕ} (hd : 2 ≤ d) {β γ μ : ℝ} (hβ : 0 ≤ β) (hγ : -1 < γ)
    (hμ : 0 ≤ μ) :
    ∃ C > (0 : ℝ), ∀ (M : ℝ) (f : paraboloidSolid d → ℝ) (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ),
      Measurable (Function.uncurry g) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Integrable (g (Real.sqrt t, t))
          (ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2)) ∧
        ∫ z, |g (Real.sqrt t, t) z|
          ∂(ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2)) ≤ M) →
      Integrable f (paraboloidSolidMeasure d β γ μ) →
      Integrable (solidPseudoConv d β γ μ f g) (paraboloidSolidMeasure d β γ μ) ∧
        ∫ p, |solidPseudoConv d β γ μ f g p| ∂(paraboloidSolidMeasure d β γ μ) ≤
          C * M * ∫ q, |f q| ∂(paraboloidSolidMeasure d β γ μ) := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have : IsProbabilityMeasure (paraboloidSolidMeasure d β γ μ) :=
    isProbabilityMeasure_paraboloidSolidMeasure (by linarith) hγ (by linarith)
  obtain ⟨C, hC_pos, hC⟩ := solidTransOp_l1_bdd hd hβ hγ hμ
  refine ⟨C, hC_pos, fun M f g hg_meas hg_bdd hf ↦ ?_⟩
  let ν := paraboloidSolidMeasure d β γ μ
  obtain ⟨hF_int, hS_int⟩ := integrable_solidPseudoConv_of_integrable hγ (by linarith)
    (by linarith) hg_meas hg_bdd hf hC_pos hC
  refine ⟨hS_int, ?_⟩
  calc ∫ p, |solidPseudoConv d β γ μ f g p| ∂ν
      ≤ ∫ p, ∫ q, |f q * solidTransOp d β γ μ g q p| ∂ν ∂ν :=
        integral_mono hS_int.abs hF_int.abs.integral_prod_right fun p ↦ by
          rw [solidPseudoConv_def]; exact abs_integral_le_integral_abs
    _ = ∫ q, ∫ p, |f q * solidTransOp d β γ μ g q p| ∂ν ∂ν :=
        (integral_prod_symm _ hF_int.abs).symm.trans (integral_prod _ hF_int.abs)
    _ ≤ ∫ q, |f q| * (C * M) ∂ν := by
        refine integral_mono hF_int.abs.integral_prod_left (hf.abs.mul_const (C * M)) fun q ↦ ?_
        simp_rw [abs_mul, integral_const_mul]
        obtain ⟨_, hq_le⟩ := hC q g (hg_bdd q.1.2 (paraboloidSolid_snd_mem_Icc d q)).1
        exact mul_le_mul_of_nonneg_left (hq_le.trans
          (mul_le_mul_of_nonneg_left (hg_bdd q.1.2 (paraboloidSolid_snd_mem_Icc d q)).2
            hC_pos.le)) (abs_nonneg _)
    _ = C * M * ∫ q, |f q| ∂ν := by rw [integral_mul_const, mul_comm]

/-- **Proposition 4.8 (`1 ≤ p < ∞`, symmetric kernel)** (`main.tex:1431-1437`): $L^p$ boundedness
of `solidPseudoConv` when `solidTransOp d β γ μ g` is symmetric. -/
theorem solidPseudoConv_eLpNorm_le_of_symm {d : ℕ} (hd : 2 ≤ d) {β γ μ : ℝ}
    (hβ : 0 ≤ β) (hγ : -1 < γ) (hμ : 0 ≤ μ) :
    ∃ C > (0 : ℝ), ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ →
      ∀ (M : ℝ) (f : paraboloidSolid d → ℝ) (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ),
        Measurable (Function.uncurry g) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          Integrable (g (Real.sqrt t, t))
            (ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2)) ∧
          ∫ z, |g (Real.sqrt t, t) z|
            ∂(ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2)) ≤ M) →
        (∀ x y, solidTransOp d β γ μ g x y = solidTransOp d β γ μ g y x) →
        MemLp f p (paraboloidSolidMeasure d β γ μ) →
        MemLp (solidPseudoConv d β γ μ f g) p (paraboloidSolidMeasure d β γ μ) ∧
          eLpNorm (solidPseudoConv d β γ μ f g) p (paraboloidSolidMeasure d β γ μ) ≤
            ENNReal.ofReal (C * M) * eLpNorm f p (paraboloidSolidMeasure d β γ μ) := by
  obtain ⟨C, hC_pos, hC⟩ := solidTransOp_l1_bdd hd hβ hγ hμ
  refine ⟨C, hC_pos, fun {p} hp hp_top M f g hg_meas hg_bdd hsymm hf ↦ ?_⟩
  let ν := paraboloidSolidMeasure d β γ μ
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_paraboloidSolidMeasure (by linarith) hγ (by linarith)
  obtain ⟨_, hS_int⟩ := integrable_solidPseudoConv_of_integrable hγ (by linarith) (by linarith)
    hg_meas hg_bdd (hf.integrable hp) hC_pos hC
  have hk_meas : Measurable (Function.uncurry fun x y : paraboloidSolid d ↦
      ‖solidTransOp d β γ μ g y x‖ₑ) :=
    ((stronglyMeasurable_uncurry_solidTransOp d β γ μ hg_meas).measurable.comp
      measurable_swap).eNorm
  have hB : ∀ᵐ y ∂ν, ∫⁻ x, ‖solidTransOp d β γ μ g y x‖ₑ ∂ν ≤ ENNReal.ofReal (C * M) :=
    Filter.Eventually.of_forall (solidTransOp_slice_enorm_le hC_pos hg_bdd hC)
  have hA : ∀ᵐ x ∂ν, ∫⁻ y, ‖solidTransOp d β γ μ g y x‖ₑ ∂ν ≤ ENNReal.ofReal (C * M) := by
    filter_upwards [hB] with x hx; simpa only [hsymm] using hx
  have hschur := TauCeti.eLpNorm_lintegral_mul_le (μ := ν) (ν := ν) hk_meas.aemeasurable
    hf.aestronglyMeasurable.eNorm hp hA hB
  have hpt : ∀ x, ‖solidPseudoConv d β γ μ f g x‖ₑ ≤
      ∫⁻ y, ‖solidTransOp d β γ μ g y x‖ₑ * ‖f y‖ₑ ∂ν := fun x ↦ by
    rw [solidPseudoConv_def]; dsimp only [ν]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_; simp_rw [eNorm_mul, mul_comm]
  have h0 : 0 ≤ 1 - p.toReal⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp_top hp))
  have hnorm : eLpNorm (solidPseudoConv d β γ μ f g) p ν ≤
      ENNReal.ofReal (C * M) * eLpNorm f p ν := by
    refine (eLpNorm_mono_eNorm hS_int.aestronglyMeasurable hpt).trans (hschur.trans_eq ?_)
    rw [← ENNReal.rpow_add_of_nonneg _ _ h0 (by positivity), sub_add_cancel, ENNReal.rpow_one,
      eLpNorm_eNorm f hf.aestronglyMeasurable]
  exact ⟨hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top), hnorm⟩

/-- **Proposition 4.8 (`p = ∞`, symmetric kernel)** (`main.tex:1431-1437`): uniform
$C(\mathbb{V}^{d+1})$ bound for `solidPseudoConv` when `solidTransOp d β γ μ g` is symmetric. -/
theorem solidPseudoConv_uniform_le_of_symm {d : ℕ} (hd : 2 ≤ d) {β γ μ : ℝ}
    (hβ : 0 ≤ β) (hγ : -1 < γ) (hμ : 0 ≤ μ) :
    ∃ C > (0 : ℝ), ∀ (M : ℝ) (f : C(paraboloidSolid d, ℝ)) (g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ),
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Integrable (g (Real.sqrt t, t))
          (ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2)) ∧
        ∫ z, |g (Real.sqrt t, t) z|
          ∂(ParabolicBiangle.parabolicMeasure γ (β + μ + ((d : ℝ) - 1) / 2)) ≤ M) →
      (∀ x y, solidTransOp d β γ μ g x y = solidTransOp d β γ μ g y x) →
      ∀ p : paraboloidSolid d, |solidPseudoConv d β γ μ f g p| ≤ C * M * ‖f‖ := by
  obtain ⟨C, hC_pos, hC⟩ := solidTransOp_l1_bdd hd hβ hγ hμ
  refine ⟨C, hC_pos, fun M f g hg_bdd hsymm p ↦ ?_⟩
  let ν := paraboloidSolidMeasure d β γ μ
  obtain ⟨hp_int, hp_le⟩ := hC p g (hg_bdd p.1.2 (paraboloidSolid_snd_mem_Icc d p)).1
  have hsymm_int : Integrable (fun q ↦ solidTransOp d β γ μ g q p) ν := by
    simpa only [hsymm] using hp_int
  have hf_le : ∀ q : paraboloidSolid d, |f q| ≤ ‖f‖ := fun q ↦ by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f q
  have hprod_int : Integrable (fun q ↦ f q * solidTransOp d β γ μ g q p) ν :=
    hsymm_int.bdd_mul f.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ by
        simpa [Real.norm_eq_abs] using hf_le q)
  rw [solidPseudoConv_def]
  calc |∫ q, f q * solidTransOp d β γ μ g q p ∂ν|
      ≤ ∫ q, |f q * solidTransOp d β γ μ g q p| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ q, ‖f‖ * |solidTransOp d β γ μ g p q| ∂ν :=
        integral_mono hprod_int.abs (hp_int.abs.const_mul ‖f‖) fun q ↦ by
          rw [abs_mul, hsymm q p]; exact mul_le_mul_of_nonneg_right (hf_le q) (abs_nonneg _)
    _ = ‖f‖ * ∫ q, |solidTransOp d β γ μ g p q| ∂ν := integral_const_mul _ _
    _ ≤ ‖f‖ * (C * M) := mul_le_mul_of_nonneg_left (hp_le.trans
        (mul_le_mul_of_nonneg_left (hg_bdd p.1.2 (paraboloidSolid_snd_mem_Icc d p)).2 hC_pos.le))
        (norm_nonneg f)
    _ = C * M * ‖f‖ := by ring

/-- Explicit counterexample to Proposition 4.8 (`main.tex:1431-1442`) when `solidTransOp` lacks
symmetry: at `d = 2`, `β = 0`, `γ = 0`, `μ = 1 / 2`, `f = 1`, and
`g _ z := if z.2 < 1 then (1 - z.2) ^ (-(3 / 4 : ℝ)) else 0`, the slice $L^1$ norms are a finite
constant across `t ∈ [0, 1]`, yet `solidPseudoConv 2 0 0 (1 / 2) f g` is unbounded and fails to
belong to `L²(paraboloidSolidMeasure 2 0 0 (1 / 2))`. -/
theorem exists_asymmetric_solidPseudoConv_unbounded :
    let β : ℝ := 0
    let γ : ℝ := 0
    let μ : ℝ := 1 / 2
    let f : C(paraboloidSolid 2, ℝ) := 1
    let g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun _ z ↦
      if z.2 < 1 then (1 - z.2) ^ (-(3 / 4 : ℝ)) else 0
    Measurable (Function.uncurry g) ∧
      ∃ M > (0 : ℝ),
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          Integrable (g (Real.sqrt t, t))
            (ParabolicBiangle.parabolicMeasure γ (β + μ + ((2 : ℕ) - 1) / 2)) ∧
          ∫ z, |g (Real.sqrt t, t) z|
            ∂(ParabolicBiangle.parabolicMeasure γ (β + μ + ((2 : ℕ) - 1) / 2)) = M) ∧
        (∀ C : ℝ, ∃ p : paraboloidSolid 2, C < |solidPseudoConv 2 β γ μ f g p|) ∧
        ¬ MemLp (solidPseudoConv 2 β γ μ f g) 2 (paraboloidSolidMeasure 2 β γ μ) := by
  intro β γ μ f g
  let G₀ : ℝ × ℝ → ℝ := fun z ↦ if z.2 < 1 then (1 - z.2) ^ (-(3 / 4 : ℝ)) else 0
  let c₁ : ℝ := ParabolicBiangle.parabolicNormConst 0 1
  let c₂ : ℝ := ParabolicBiangle.parabolicNormConst (-(3 / 4)) 1
  let M : ℝ := c₁ / c₂
  have hc₁_pos : 0 < c₁ := ParabolicBiangle.parabolicNormConst_pos (by norm_num) (by norm_num)
  have hc₂_pos : 0 < c₂ := ParabolicBiangle.parabolicNormConst_pos (by norm_num) (by norm_num)
  have hM_pos : 0 < M := div_pos hc₁_pos hc₂_pos
  have hG₀_meas : Measurable G₀ :=
    Measurable.ite (measurable_snd measurableSet_Iio)
      ((measurable_const.sub measurable_snd).pow_const _) measurable_const
  have hG₀_nn : ∀ z, 0 ≤ G₀ z := fun z ↦ by
    dsimp only [G₀]; split_ifs with h
    · exact Real.rpow_nonneg (sub_nonneg.mpr h.le) _
    · exact le_rfl
  have hG₀_wt : ∀ z ∈ ParabolicBiangle.parabolicBiangle,
      G₀ z * ParabolicBiangle.parabolicWeight 0 1 z =
        ParabolicBiangle.parabolicWeight (-(3 / 4)) 1 z := fun z hz ↦ by
    have hz' := ParabolicBiangle.mem_parabolicBiangle_iff.mp hz
    dsimp only [G₀]
    rw [ParabolicBiangle.parabolicWeight_def, ParabolicBiangle.parabolicWeight_def]
    split_ifs with h
    · rw [Real.rpow_zero, one_mul]
    · have hz1 : z.2 = 1 := le_antisymm hz'.2 (not_lt.mp h)
      simp [hz1, Real.zero_rpow (by norm_num : (-(3 / 4 : ℝ)) ≠ 0)]
  have hG₀_int : Integrable G₀ (ParabolicBiangle.parabolicMeasure 0 1) := by
    rw [ParabolicBiangle.parabolicMeasure_def,
      TauCeti.Probability.integrable_withDensity_ofReal_iff
        ((ParabolicBiangle.measurable_parabolicWeight 0 1).const_mul _).aemeasurable
        ((ae_restrict_mem ParabolicBiangle.measurableSet_parabolicBiangle).mono fun z hz ↦
          mul_nonneg hc₁_pos.le (ParabolicBiangle.parabolicWeight_nonneg 0 1 hz))]
    exact IntegrableOn.congr_fun ((ParabolicBiangle.integrableOn_parabolicWeight
      (a := -(3 / 4)) (b := 1) (by norm_num) (by norm_num)).const_mul c₁) (fun z hz ↦ by
      rw [smul_eq_mul, mul_assoc, mul_comm (ParabolicBiangle.parabolicWeight 0 1 z), hG₀_wt z hz])
      ParabolicBiangle.measurableSet_parabolicBiangle
  have hG₀_abs : ∫ z, |G₀ z| ∂(ParabolicBiangle.parabolicMeasure 0 1) = M := by
    rw [ParabolicBiangle.integral_parabolicMeasure_eq (by norm_num) (by norm_num),
      setIntegral_congr_fun ParabolicBiangle.measurableSet_parabolicBiangle fun z hz ↦ by
        rw [abs_of_nonneg (hG₀_nn z), hG₀_wt z hz],
      ParabolicBiangle.integral_parabolicBiangle_parabolicWeight (by norm_num) (by norm_num)]
    dsimp only [M, c₁, c₂]; norm_num [div_eq_mul_inv]
  have : IsProbabilityMeasure (paraboloidSolidMeasure 2 0 0 (1 / 2)) :=
    isProbabilityMeasure_paraboloidSolidMeasure (by norm_num) (by norm_num) (by norm_num)
  have hconv_val : ∀ p : paraboloidSolid 2, p.1.2 < 1 →
      solidPseudoConv 2 β γ μ f g p = (1 - p.1.2) ^ (-(3 / 4 : ℝ)) := fun p hp ↦ by
    have htop (q : paraboloidSolid 2) : solidTransOp 2 β γ μ g q p =
        (1 - p.1.2) ^ (-(3 / 4 : ℝ)) := by
      dsimp only [β, γ, μ, g]
      rw [solidTransOp_zero_pos 2 0 (by norm_num)]
      simp_rw [ite_eq_left_iff.mpr (fun h ↦ (h hp).elim), intervalIntegral.integral_const_mul,
        show (1 / 2 : ℝ) - 1 = 0 - 1 / 2 by norm_num,
        show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num,
        Polynomial.intervalIntegral_one_sub_sq_rpow (lam := 0) (by norm_num)]
      rw [mul_left_comm, mul_inv_cancel₀
        (Polynomial.gegenbauerWeightConst_pos (by norm_num : (-1 / 2 : ℝ) < 0)).ne', mul_one]
    rw [solidPseudoConv_def]
    dsimp only [f]
    simp_rw [htop, ContinuousMap.coe_one, Pi.one_apply, one_mul]
    rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  refine ⟨hG₀_meas.comp measurable_snd, M, hM_pos, fun t _ ↦ ?_, fun C ↦ ?_, fun hmem ↦ ?_⟩
  · have hb2 : β + μ + ((2 : ℕ) - 1 : ℝ) / 2 = 1 := by dsimp only [β, μ]; norm_num
    rw [hb2]; exact ⟨hG₀_int, hG₀_abs⟩
  · let t : ℝ := 1 - (max C 1 + 1) ^ (-(4 / 3 : ℝ))
    have hM1 : 1 < max C 1 + 1 := by linarith [le_max_right C 1]
    have hpow_lt : (max C 1 + 1) ^ (-(4 / 3 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hM1 (by norm_num)
    have hpow_pos : 0 < (max C 1 + 1) ^ (-(4 / 3 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    let p : paraboloidSolid 2 := paraboloidSolidMk 2 0 (by simp) t ht_Icc
    have hp_snd : p.1.2 = t :=
      (congrArg Prod.snd (coe_paraboloidSolidMk 2 0 (by simp) t ht_Icc)).trans (by simp)
    have hp_lt : p.1.2 < 1 := by rw [hp_snd]; dsimp only [t]; linarith
    refine ⟨p, ?_⟩
    rw [hconv_val p hp_lt, hp_snd, show 1 - t = (max C 1 + 1) ^ (-(4 / 3 : ℝ)) by
        dsimp only [t]; ring,
      ← Real.rpow_mul (by linarith), show -(4 / 3 : ℝ) * -(3 / 4 : ℝ) = 1 by norm_num,
      Real.rpow_one, abs_of_pos (by linarith)]
    linarith [le_max_left C 1]
  · let ν := paraboloidSolidMeasure 2 0 0 (1 / 2)
    let Φc : EuclideanSpace ℝ (Fin 2) × ℝ → paraboloidSolid 2 :=
      fun ys ↦ paraboloidSolidClamp 2 ys.1 ys.2
    have hΦc_meas : Measurable Φc := (continuous_paraboloidSolidClamp 2).measurable
    have : IsProbabilityMeasure (solidBetaMeasure 1 0) :=
      isProbabilityMeasure_solidBetaMeasure (by norm_num) (by norm_num)
    have : IsProbabilityMeasure (UnitBallJacobi.ballJacobiMeasure 2 (1 / 2)) :=
      UnitBallJacobi.isProbabilityMeasure_ballJacobiMeasure 2 (by norm_num)
    have hb2 : (0 : ℝ) + 1 / 2 + (((2 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
    have hν_eq : ν = Measure.map Φc ((UnitBallJacobi.ballJacobiMeasure 2 (1 / 2)).prod
        (solidBetaMeasure 1 0)) := by
      dsimp only [ν]
      rw [paraboloidSolidMeasure_def, hb2, solidBetaMeasure_def]
    let S₀ : paraboloidSolid 2 → ℝ := fun p ↦ (1 - p.1.2) ^ (-(3 / 4 : ℝ))
    have hS₀_meas : Measurable S₀ :=
      (measurable_const.sub (measurable_snd.comp measurable_subtype_coe)).pow_const _
    have hA_ae : ∀ᵐ p ∂ν, p.1.2 < 1 := by
      let Slt : Set (paraboloidSolid 2) := (fun p : paraboloidSolid 2 ↦ p.1.2) ⁻¹' Set.Iio 1
      have hSlt_m : MeasurableSet Slt :=
        measurableSet_Iio.preimage (measurable_snd.comp measurable_subtype_coe)
      change ∀ᵐ p ∂ν, p ∈ Slt
      rw [hν_eq]
      refine (ae_map_iff hΦc_meas.aemeasurable hSlt_m).mpr ?_
      filter_upwards [(Measure.quasiMeasurePreserving_fst.ae
        (ae_mem_closedBall_ballJacobiMeasure 2 (1 / 2))).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_mem_Ioo_solidBetaMeasure 1 0))] with ys ⟨hy, hs⟩
      change (paraboloidSolidClamp 2 ys.1 ys.2).1.2 < 1
      have hΦeq := paraboloidSolidClamp_of_mem 2 hy (Set.Ioo_subset_Icc_self hs)
      have hΦsnd : (paraboloidSolidClamp 2 ys.1 ys.2).1.2 = ys.2 := by
        rw [hΦeq, coe_paraboloidSolidMk, paraboloidSolidMap_apply]
      rw [hΦsnd]
      exact hs.2
    have hmem₀ : MemLp S₀ 2 ν := hmem.ae_eq (hA_ae.mono fun p hp ↦ hconv_val p hp)
    have hlt := hmem₀.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hS₀_meas.aestronglyMeasurable, ENNReal.toReal_ofNat] at hlt
    have hlt_pow : ∫⁻ p, ‖S₀ p‖ₑ ^ (2 : ℝ) ∂ν < ⊤ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl ⊤ hlt
    have hl_eq : ∫⁻ p, ‖S₀ p‖ₑ ^ (2 : ℝ) ∂ν =
        ∫⁻ s, ENNReal.ofReal ((1 - s) ^ (-(3 / 2 : ℝ))) ∂(solidBetaMeasure 1 0) := by
      rw [hν_eq, lintegral_map (hS₀_meas.eNorm.pow_const 2) hΦc_meas,
        lintegral_prod_symm (fun x : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖S₀ (Φc x)‖ₑ ^ (2 : ℝ))
          ((hS₀_meas.eNorm.pow_const 2).comp hΦc_meas).aemeasurable]
      refine lintegral_congr_ae ((ae_mem_Ioo_solidBetaMeasure 1 0).mono fun s hs ↦ ?_)
      have h1s : 0 < 1 - s := sub_pos.mpr hs.2
      have hae_y : ∀ᵐ y ∂(UnitBallJacobi.ballJacobiMeasure 2 (1 / 2)),
          ‖S₀ (Φc (y, s))‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((1 - s) ^ (-(3 / 2 : ℝ))) :=
        (ae_mem_closedBall_ballJacobiMeasure 2 (1 / 2)).mono fun y hy ↦ by
          dsimp only [S₀, Φc]
          have hΦeq := paraboloidSolidClamp_of_mem 2 hy (Set.Ioo_subset_Icc_self hs)
          have hΦsnd : (paraboloidSolidClamp 2 y s).1.2 = s := by
            rw [hΦeq, coe_paraboloidSolidMk, paraboloidSolidMap_apply]
          rw [hΦsnd,
            Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.rpow_pos_of_pos h1s _),
            ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos h1s _),
            ← Real.rpow_mul h1s.le, show -(3 / 4 : ℝ) * 2 = -(3 / 2 : ℝ) by norm_num]
      dsimp only
      rw [lintegral_congr_ae hae_y, lintegral_const, measure_univ, mul_one]
    rw [hl_eq, solidBetaMeasure_def, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (by fun_prop : Measurable fun s : ℝ ↦ ENNReal.ofReal ((1 - s) ^ (-(3 / 2 : ℝ))))] at hlt_pow
    simp only [Pi.mul_apply] at hlt_pow
    have hc_pos := Polynomial.jacobiBetaConst_pos (by norm_num : (-1 : ℝ) < 1)
      (by norm_num : (-1 : ℝ) < 0)
    have hsplit : ∫⁻ s in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (Polynomial.jacobiBetaConst 1 0 * (s ^ (1 : ℝ) * (1 - s) ^ (0 : ℝ))) *
            ENNReal.ofReal ((1 - s) ^ (-(3 / 2 : ℝ))) =
        ENNReal.ofReal (Polynomial.jacobiBetaConst 1 0) * ∫⁻ s in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (s ^ ((2 : ℝ) - 1) * (1 - s) ^ ((-1 / 2 : ℝ) - 1)) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2.le
      rw [← ENNReal.ofReal_mul (mul_nonneg hc_pos.le (mul_nonneg (Real.rpow_nonneg hs.1.le _)
          (Real.rpow_nonneg h1s _))), ← ENNReal.ofReal_mul hc_pos.le]
      congr 1; rw [Real.rpow_one, Real.rpow_zero, mul_one, show (2 : ℝ) - 1 = 1 by norm_num,
        Real.rpow_one, show (-1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
    rw [hsplit] at hlt_pow
    have hsub_lt : ∫⁻ s in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (s ^ ((2 : ℝ) - 1) * (1 - s) ^ ((-1 / 2 : ℝ) - 1)) < ⊤ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hlt_pow
      exact lt_irrefl ⊤ hlt_pow
    have hint_div : IntegrableOn (fun s : ℝ ↦ s ^ ((2 : ℝ) - 1) * (1 - s) ^ ((-1 / 2 : ℝ) - 1))
        (Set.Ioo (0 : ℝ) 1) volume := by
      refine ⟨by fun_prop, ?_⟩
      simpa only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs] using
        lt_of_le_of_lt (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.1.le _)
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _))])) hsub_lt
    have hneg := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mp hint_div).2
    norm_num at hneg

/-! ## 2. Theorem 4.9 (Uniform Convergence on the Cap `t = 1`) -/

private lemma solid_slice_mem_parabolicBiangle {d : ℕ} (q : paraboloidSolid d) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (Real.sqrt q.1.2 * x, q.1.2) ∈ ParabolicBiangle.parabolicBiangle := by
  rw [ParabolicBiangle.mem_parabolicBiangle_iff, mul_pow,
    Real.sq_sqrt (paraboloidSolid_snd_nonneg d q)]
  exact ⟨mul_le_of_le_one_right (paraboloidSolid_snd_nonneg d q) (by nlinarith [hx.1, hx.2]),
    paraboloidSolid_snd_le_one d q⟩

private lemma solid_diag_mem_parabolicBiangle {d : ℕ} (p : paraboloidSolid d) :
    (Real.sqrt p.1.2, p.1.2) ∈ ParabolicBiangle.parabolicBiangle := by
  simpa using solid_slice_mem_parabolicBiangle p ⟨by norm_num, le_rfl⟩

private lemma continuous_solidCesaroMean {d : ℕ} {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ)
    (δ : ℝ) (n : ℕ) {h : paraboloidSolid d → ℝ}
    (hh : Integrable h (paraboloidSolidMeasure d β γ μ)) :
    Continuous (solidCesaroMean d β γ μ δ n h) := by
  have : IsProbabilityMeasure (paraboloidSolidMeasure d β γ μ) :=
    isProbabilityMeasure_paraboloidSolidMeasure hβμ hγ hμ
  have hker := continuous_solidCesaroKernel d β γ μ δ n
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hker.continuousOn
  rw [show solidCesaroMean d β γ μ δ n h = fun p ↦
      ∫ q, h q * solidCesaroKernel d β γ μ δ n p q ∂(paraboloidSolidMeasure d β γ μ) from
    funext (solidCesaroMean_def d β γ μ δ n h)]
  refine MeasureTheory.continuous_of_dominated (bound := fun q ↦ max M 0 * |h q|)
    (fun p ↦ hh.aestronglyMeasurable.mul
      (hker.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun p ↦ Filter.Eventually.of_forall fun q ↦ ?_) (hh.abs.const_mul _)
    (Filter.Eventually.of_forall fun q ↦
      continuous_const.mul (hker.comp (continuous_id.prodMk continuous_const)))
  have hbd := hM (p, q) (Set.mem_univ _)
  rw [Real.norm_eq_abs] at hbd ⊢
  rw [abs_mul, mul_comm (max M 0)]
  exact mul_le_mul_of_nonneg_left (hbd.trans (le_max_left M 0)) (abs_nonneg _)

private lemma exists_solidCesaroMean_N_of_l1_bdd {d : ℕ} (hd : 2 ≤ d) {β γ μ δ C : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ)
    (hδ : 0 < δ) (hC_pos : 0 < C) {S : Set (paraboloidSolid d)}
    (hC : ∀ (n : ℕ) {p : paraboloidSolid d}, p ∈ S →
      ∫ q, |solidCesaroKernel d β γ μ δ n p q| ∂(paraboloidSolidMeasure d β γ μ) ≤ C)
    (f : C(paraboloidSolid d, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ S, |solidCesaroMean d β γ μ δ n f p - f p| < ε := by
  have : IsProbabilityMeasure (paraboloidSolidMeasure d β γ μ) :=
    isProbabilityMeasure_paraboloidSolidMeasure hβμ hγ hμ
  let η : ℝ := ε / (3 * (C + 1))
  have hη : 0 < η := by positivity
  have hf_cl : f ∈ closure ((solidPolyEval d).range : Set C(paraboloidSolid d, ℝ)) := by
    rw [← Subalgebra.topologicalClosure_coe, solidPolyEval_range_topologicalClosure]
    exact Algebra.mem_top
  obtain ⟨Q, ⟨P, rfl⟩, hPQ⟩ := Metric.mem_closure_iff.mp hf_cl η hη
  have hQ_mem : solidPolyEval d P ∈ solidPolyLeSubmodule d P.totalDegree :=
    mem_solidPolyLeSubmodule_iff.mpr ⟨P, le_rfl, rfl⟩
  have hQ_diff : ∀ q : paraboloidSolid d, |f q - solidPolyEval d P q| < η := fun q ↦ by
    rw [← Real.dist_eq]; exact (ContinuousMap.dist_apply_le_dist q).trans_lt hPQ
  have hN := (Metric.tendstoUniformly_iff.mp
    (solidCesaroMean_tendstoUniformly_of_mem_solidPolyLeSubmodule (by omega) hβμ hγ hμ hδ
      P.totalDegree hQ_mem)) (ε / 3) (by positivity)
  rw [Filter.eventually_atTop] at hN; obtain ⟨N₀, hN₀⟩ := hN
  refine ⟨N₀, fun n hn p hpS ↦ ?_⟩
  have hk_cont (p : paraboloidSolid d) :
      Continuous (fun q : paraboloidSolid d ↦ solidCesaroKernel d β γ μ δ n p q) :=
    (continuous_solidCesaroKernel d β γ μ δ n).comp (continuous_const.prodMk continuous_id)
  have hfi : Integrable (fun q ↦ f q * solidCesaroKernel d β γ μ δ n p q)
      (paraboloidSolidMeasure d β γ μ) :=
    (f.continuous.mul (hk_cont p)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hQi : Integrable (fun q ↦ solidPolyEval d P q * solidCesaroKernel d β γ μ δ n p q)
      (paraboloidSolidMeasure d β γ μ) :=
    ((solidPolyEval d P).continuous.mul (hk_cont p)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hk_int : Integrable (fun q ↦ solidCesaroKernel d β γ μ δ n p q)
      (paraboloidSolidMeasure d β γ μ) :=
    (hk_cont p).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 : |solidCesaroMean d β γ μ δ n f p -
      solidCesaroMean d β γ μ δ n (solidPolyEval d P) p| ≤ η * C := by
    rw [solidCesaroMean_def, solidCesaroMean_def, ← integral_sub hfi hQi,
      show (fun q ↦ f q * solidCesaroKernel d β γ μ δ n p q -
          solidPolyEval d P q * solidCesaroKernel d β γ μ δ n p q) =
        fun q ↦ (f q - solidPolyEval d P q) * solidCesaroKernel d β γ μ δ n p q from
        funext fun _ ↦ by ring]
    calc |∫ q, (f q - solidPolyEval d P q) * solidCesaroKernel d β γ μ δ n p q
            ∂(paraboloidSolidMeasure d β γ μ)|
        ≤ ∫ q, |(f q - solidPolyEval d P q) * solidCesaroKernel d β γ μ δ n p q|
            ∂(paraboloidSolidMeasure d β γ μ) := abs_integral_le_integral_abs
      _ ≤ ∫ q, η * |solidCesaroKernel d β γ μ δ n p q| ∂(paraboloidSolidMeasure d β γ μ) :=
          integral_mono ((hfi.sub hQi).congr (Filter.Eventually.of_forall fun _ ↦ by
            simp only [Pi.sub_apply]; ring)).abs (hk_int.abs.const_mul η) fun q ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hQ_diff q).le (abs_nonneg _)
      _ = η * ∫ q, |solidCesaroKernel d β γ μ δ n p q| ∂(paraboloidSolidMeasure d β γ μ) :=
          integral_const_mul _ _
      _ ≤ η * C := mul_le_mul_of_nonneg_left (hC n hpS) hη.le
  have h2 : |solidCesaroMean d β γ μ δ n (solidPolyEval d P) p - solidPolyEval d P p| < ε / 3 :=
    by simpa [Real.dist_eq, abs_sub_comm] using hN₀ n hn p
  have h3 : |solidPolyEval d P p - f p| < η := by rw [abs_sub_comm]; exact hQ_diff p
  calc |solidCesaroMean d β γ μ δ n f p - f p|
      ≤ |solidCesaroMean d β γ μ δ n f p - solidCesaroMean d β γ μ δ n (solidPolyEval d P) p| +
        |solidCesaroMean d β γ μ δ n (solidPolyEval d P) p - solidPolyEval d P p| +
        |solidPolyEval d P p - f p| := by
          linarith [abs_sub_le (solidCesaroMean d β γ μ δ n f p)
            (solidCesaroMean d β γ μ δ n (solidPolyEval d P) p) (solidPolyEval d P p),
            abs_sub_le (solidCesaroMean d β γ μ δ n f p) (solidPolyEval d P p) (f p)]
    _ < η * C + ε / 3 + η := by linarith
    _ = 2 * ε / 3 := by dsimp only [η]; field_simp [show C + 1 ≠ 0 by positivity]; ring
    _ < ε := by linarith

private lemma tendsto_sSup_range_abs_of_uniform {ι : Type*} [Nonempty ι] {F : ℕ → ι → ℝ}
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : ι, |F n x| < ε) :
    Filter.Tendsto (fun n ↦ sSup (Set.range fun x : ι ↦ |F n x|)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : sSup (Set.range fun x : ι ↦ |F n x|) ≤ ε / 2 :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact (hN n hn x).le)
  have hnn : 0 ≤ sSup (Set.range fun x : ι ↦ |F n x|) :=
    le_trans (abs_nonneg _) (le_csSup ⟨ε / 2, by rintro _ ⟨x, rfl⟩; exact (hN n hn x).le⟩
      ⟨Classical.arbitrary ι, rfl⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith

/-- **Theorem 4.9** (`main.tex:1459-1474`): uniform convergence of Cesàro `(C, δ)` means
`solidCesaroMean d β γ μ δ n f (x, 1)` on the top cap `x ∈ closedBall 0 1` when
`β + γ + μ + (d + 2) / 2 < δ`. -/
theorem solidCesaroMean_tendsto_cap_uniform {d : ℕ} (hd : 2 ≤ d) {β γ μ δ : ℝ}
    (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hγ : -1 < γ)
    (hδ : β + γ + μ + ((d : ℝ) + 2) / 2 < δ) (f : C(paraboloidSolid d, ℝ)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (x : EuclideanSpace ℝ (Fin d))
      (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1),
      |solidCesaroMean d β γ μ δ n f (paraboloidSolidMk d x hx 1 ⟨zero_le_one, le_rfl⟩) -
        f (paraboloidSolidMk d x hx 1 ⟨zero_le_one, le_rfl⟩)| < ε := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let b : ℝ := β + μ + ((d : ℝ) - 1) / 2
  have hb : -1 / 2 < b := by dsimp only [b]; linarith
  have hδ_cfx : γ + b + 3 / 2 < δ := by dsimp only [b]; linarith
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    ParabolicBiangle.castell_filbir_xu_parabolicCesaroKernel_corner_l1_bdd hγ hb hδ_cfx
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := solidTransOp_l1_bdd hd hβ hγ hμ
  have hC_cap : ∀ (n : ℕ) {p : paraboloidSolid d}, p ∈ {p : paraboloidSolid d | p.1.2 = 1} →
      ∫ q, |solidCesaroKernel d β γ μ δ n p q| ∂(paraboloidSolidMeasure d β γ μ) ≤ C₂ * C₁ := by
    intro n p hp1
    have hp_diag : (Real.sqrt p.1.2, p.1.2) = ParabolicBiangle.parabolicCorner := by
      rw [hp1, Real.sqrt_one, ParabolicBiangle.parabolicCorner_def]
    have hK_int : Integrable (ParabolicBiangle.parabolicCesaroKernel γ b δ n
        (Real.sqrt p.1.2, p.1.2)) (ParabolicBiangle.parabolicMeasure γ b) :=
      ParabolicBiangle.integrable_parabolicMeasure_of_continuousOn hγ hb
        (ParabolicBiangle.continuousOn_parabolicCesaroKernel_right γ b δ n _)
    simp_rw [solidCesaroKernel_eq_solidTransOp hd hβ hγ hμ δ n p]
    have hbd := (hC₂ p (ParabolicBiangle.parabolicCesaroKernel γ b δ n) hK_int).2
    rw [hp_diag] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left (hC₁ n) hC₂_pos.le)
  intro ε hε
  obtain ⟨N, hN⟩ := exists_solidCesaroMean_N_of_l1_bdd hd (by linarith) hγ (by linarith)
    (by linarith) (mul_pos hC₂_pos hC₁_pos) hC_cap f hε
  refine ⟨N, fun n hn x hx ↦ hN n hn _ ?_⟩
  change (paraboloidSolidMk d x hx 1 ⟨zero_le_one, le_rfl⟩).1.2 = 1
  exact (congrArg Prod.snd (coe_paraboloidSolidMk d x hx 1 _)).trans (by simp)

/-- Supremum-norm convergence form of **Theorem 4.9** on the cap `t = 1`. -/
theorem solidCesaroMean_tendsto_cap_sSup {d : ℕ} (hd : 2 ≤ d) {β γ μ δ : ℝ}
    (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hγ : -1 < γ)
    (hδ : β + γ + μ + ((d : ℝ) + 2) / 2 < δ) (f : C(paraboloidSolid d, ℝ)) :
    Filter.Tendsto (fun n ↦ sSup (Set.range fun x : Metric.closedBall
        (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        |solidCesaroMean d β γ μ δ n f (paraboloidSolidMk d x.1 x.2 1 ⟨zero_le_one, le_rfl⟩) -
          f (paraboloidSolidMk d x.1 x.2 1 ⟨zero_le_one, le_rfl⟩)|))
      Filter.atTop (nhds 0) :=
  tendsto_sSup_range_abs_of_uniform (fun ε hε ↦ by
    obtain ⟨N, hN⟩ := solidCesaroMean_tendsto_cap_uniform hd hβ hμ hγ hδ f ε hε
    exact ⟨N, fun n hn x ↦ hN n hn x.1 x.2⟩)

/-! ## 3. Theorem 4.10 (Positivity, Uniform/`Lᵖ` Convergence, and Joint Non-Vacuity Witness) -/

private lemma solidTransOp_nonneg_of_nonneg {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β)
    (γ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) {g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ}
    (hg : ∀ x ∈ ParabolicBiangle.parabolicBiangle, ∀ y ∈ ParabolicBiangle.parabolicBiangle,
      0 ≤ g x y)
    (p q : paraboloidSolid d) : 0 ≤ solidTransOp d β γ μ g p q := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp_mem := solid_diag_mem_parabolicBiangle p
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos <;> rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · rw [solidTransOp_zero_zero]
    exact div_nonneg (add_nonneg
      (hg _ hp_mem _ (solid_slice_mem_parabolicBiangle q
        (solidXi0_mem_Icc d p q ⟨by norm_num, le_rfl⟩)))
      (hg _ hp_mem _ (solid_slice_mem_parabolicBiangle q
        (solidXi0_mem_Icc d p q ⟨le_rfl, by norm_num⟩))))
      (by norm_num)
  · rw [solidTransOp_zero_pos d γ hμ_pos.ne']
    refine mul_nonneg (Polynomial.gegenbauerWeightConst_pos (by linarith)).le
      (intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun u hu ↦
        mul_nonneg (hg _ hp_mem _ (solid_slice_mem_parabolicBiangle q (solidXi0_mem_Icc d p q hu)))
          (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _))
  · rw [solidTransOp_pos_zero d hβ_pos.ne' γ]
    have hCβ := mul_pos (Polynomial.jacobiWeightNormConst_pos (α := ((d : ℝ) - 1) / 2)
      (β := β - 1) (by linarith) (by linarith))
      (Polynomial.gegenbauerWeightConst_pos (lam := β) (by linarith))
    refine div_nonneg (mul_nonneg hCβ.le (add_nonneg ?_ ?_)) (by norm_num) <;>
    exact intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun z₁ hz₁ ↦
      intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun z₂ hz₂ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (hg _ hp_mem _ (solid_slice_mem_parabolicBiangle q
          (solidXi_mem_Icc d p q hz₁ hz₂ (by constructor <;> norm_num))))
          (Real.rpow_nonneg (by linarith [hz₁.2]) _))
          (Real.rpow_nonneg (by linarith [hz₁.1]) _))
          (Real.rpow_nonneg (by nlinarith [hz₂.1, hz₂.2]) _)
  · rw [solidTransOp_pos_pos d hβ_pos.ne' γ hμ_pos.ne']
    have hC3 := mul_pos (mul_pos
      (Polynomial.jacobiWeightNormConst_pos (α := μ + ((d : ℝ) - 1) / 2) (β := β - 1)
        (by linarith) (by linarith))
      (Polynomial.gegenbauerWeightConst_pos (lam := β) (by linarith)))
      (Polynomial.gegenbauerWeightConst_pos (lam := μ - 1 / 2) (by linarith))
    refine mul_nonneg hC3.le
      (intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun u hu ↦
        intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun z₁ hz₁ ↦
          intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun z₂ hz₂ ↦
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
              (hg _ hp_mem _ (solid_slice_mem_parabolicBiangle q
                (solidXi_mem_Icc d p q hz₁ hz₂ hu)))
              (Real.rpow_nonneg (by linarith [hz₁.2]) _))
              (Real.rpow_nonneg (by linarith [hz₁.1]) _))
              (Real.rpow_nonneg (by nlinarith [hz₂.1, hz₂.2]) _))
              (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _))

/-- **Theorem 4.10, Part 1 (Kernel Positivity)** (`main.tex:1481`): for `2 ≤ d`, `0 ≤ β`, `0 ≤ μ`,
`β + μ + (d - 1) / 2 ≤ γ`, and `2 * β + 2 * μ + γ + d + 3 ≤ δ`, the Cesàro kernel
`solidCesaroKernel d β γ μ δ n p q` is nonnegative everywhere. -/
theorem solidCesaroKernel_nonneg {d : ℕ} (hd : 2 ≤ d) {β γ μ δ : ℝ}
    (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hγ : β + μ + ((d : ℝ) - 1) / 2 ≤ γ)
    (hδ : 2 * β + 2 * μ + γ + (d : ℝ) + 3 ≤ δ) (n : ℕ) (p q : paraboloidSolid d) :
    0 ≤ solidCesaroKernel d β γ μ δ n p q := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let b : ℝ := β + μ + ((d : ℝ) - 1) / 2
  have hb : 0 ≤ b := by dsimp only [b]; linarith
  have hγ_pos : -1 < γ := by linarith
  rw [solidCesaroKernel_eq_solidTransOp hd hβ hγ_pos hμ δ n p q]
  exact solidTransOp_nonneg_of_nonneg hd hβ γ hμ (fun _ hx _ hy ↦
    ParabolicBiangle.parabolicCesaroKernel_nonneg hb hγ (by dsimp only [b]; linarith) n hx hy) p q

/-- **Theorem 4.10, Part 1 (Positivity of Cesàro Means)** (`main.tex:1481`): under the positivity
threshold `2 * β + 2 * μ + γ + d + 3 ≤ δ`, `0 ≤ᵐ f` implies `∀ p, 0 ≤ solidCesaroMean ... f p`. -/
theorem solidCesaroMean_nonneg {d : ℕ} (hd : 2 ≤ d) {β γ μ δ : ℝ}
    (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hγ : β + μ + ((d : ℝ) - 1) / 2 ≤ γ)
    (hδ : 2 * β + 2 * μ + γ + (d : ℝ) + 3 ≤ δ) (n : ℕ) {f : paraboloidSolid d → ℝ}
    (hf : 0 ≤ᵐ[paraboloidSolidMeasure d β γ μ] f) (p : paraboloidSolid d) :
    0 ≤ solidCesaroMean d β γ μ δ n f p := by
  rw [solidCesaroMean_def]
  exact integral_nonneg_of_ae (hf.mono fun q hfq ↦
    mul_nonneg hfq (solidCesaroKernel_nonneg hd hβ hμ hγ hδ n p q))

/-- Uniform $L^1$ bound for `solidCesaroKernel d β γ μ δ n` when `β + μ + (d - 1) / 2 ≤ γ` and
`β + μ + γ + (d + 2) / 2 < δ`. -/
theorem solidCesaroKernel_l1_bdd {d : ℕ} (hd : 2 ≤ d) {β γ μ δ : ℝ}
    (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hγ : β + μ + ((d : ℝ) - 1) / 2 ≤ γ)
    (hδ : β + μ + γ + ((d : ℝ) + 2) / 2 < δ) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (p : paraboloidSolid d),
      ∫ q, |solidCesaroKernel d β γ μ δ n p q| ∂(paraboloidSolidMeasure d β γ μ) ≤ C := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let b : ℝ := β + μ + ((d : ℝ) - 1) / 2
  have hb : 0 ≤ b := by dsimp only [b]; linarith
  have hγ_gt : -1 < γ := by linarith
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    ParabolicBiangle.parabolicCesaroKernel_l1_bdd (δ := δ) hb hγ (by dsimp only [b]; linarith)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := solidTransOp_l1_bdd hd hβ hγ_gt hμ
  refine ⟨C₂ * C₁, mul_pos hC₂_pos hC₁_pos, fun n p ↦ ?_⟩
  have hK_int : Integrable
      (ParabolicBiangle.parabolicCesaroKernel γ b δ n (Real.sqrt p.1.2, p.1.2))
      (ParabolicBiangle.parabolicMeasure γ b) :=
    ParabolicBiangle.integrable_parabolicMeasure_of_continuousOn hγ_gt (by linarith)
      (ParabolicBiangle.continuousOn_parabolicCesaroKernel_right γ b δ n _)
  simp_rw [solidCesaroKernel_eq_solidTransOp hd hβ hγ_gt hμ δ n p]
  exact (hC₂ p (ParabolicBiangle.parabolicCesaroKernel γ b δ n) hK_int).2.trans
    (mul_le_mul_of_nonneg_left (hC₁ n (solid_diag_mem_parabolicBiangle p)) hC₂_pos.le)

/-- **Theorem 4.10, Part 2 (`C(𝕍^{d+1})`, `∀ ε > 0` form)** (`main.tex:1482-1483`):
pointwise-uniform convergence of `solidCesaroMean d β γ μ δ n f` to `f` for
`f : C(paraboloidSolid d, ℝ)`. -/
theorem solidCesaroMean_tendsto_uniform_forall {d : ℕ} (hd : 2 ≤ d) {β γ μ δ : ℝ}
    (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hγ : β + μ + ((d : ℝ) - 1) / 2 ≤ γ)
    (hδ : β + μ + γ + ((d : ℝ) + 2) / 2 < δ) (f : C(paraboloidSolid d, ℝ)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ p : paraboloidSolid d,
      |solidCesaroMean d β γ μ δ n f p - f p| < ε := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C, hC_pos, hC⟩ := solidCesaroKernel_l1_bdd hd hβ hμ hγ hδ
  intro ε hε
  simpa using exists_solidCesaroMean_N_of_l1_bdd hd (by linarith) (by linarith) (by linarith)
    (by linarith) hC_pos (S := Set.univ) (fun n p _ ↦ hC n p) f hε

/-- **Theorem 4.10, Part 2 (`C(𝕍^{d+1})`, supremum form)** (`main.tex:1482-1483`): uniform
convergence of `solidCesaroMean d β γ μ δ n f` to `f` for `f : C(paraboloidSolid d, ℝ)`. -/
theorem solidCesaroMean_tendsto_uniform {d : ℕ} (hd : 2 ≤ d) {β γ μ δ : ℝ}
    (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hγ : β + μ + ((d : ℝ) - 1) / 2 ≤ γ)
    (hδ : β + μ + γ + ((d : ℝ) + 2) / 2 < δ) (f : C(paraboloidSolid d, ℝ)) :
    Filter.Tendsto (fun n ↦ sSup (Set.range fun p : paraboloidSolid d ↦
        |solidCesaroMean d β γ μ δ n f p - f p|)) Filter.atTop (nhds 0) :=
  tendsto_sSup_range_abs_of_uniform (solidCesaroMean_tendsto_uniform_forall hd hβ hμ hγ hδ f)

/-- **Theorem 4.10, Part 2 (`Lᵖ`, `1 ≤ p < ∞`)** (`main.tex:1482-1483`): `L^p` convergence of
`solidCesaroMean d β γ μ δ n f` to `f` for `1 ≤ p < ∞` and `MemLp f p`. -/
theorem solidCesaroMean_tendsto_eLpNorm {d : ℕ} (hd : 2 ≤ d) {β γ μ δ : ℝ}
    (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hγ : β + μ + ((d : ℝ) - 1) / 2 ≤ γ)
    (hδ : β + μ + γ + ((d : ℝ) + 2) / 2 < δ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {f : paraboloidSolid d → ℝ} (hf : MemLp f p (paraboloidSolidMeasure d β γ μ)) :
    Filter.Tendsto (fun n ↦ eLpNorm (fun q ↦ solidCesaroMean d β γ μ δ n f q - f q) p
        (paraboloidSolidMeasure d β γ μ)) Filter.atTop (nhds 0) := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hβμ : -(((d : ℝ) + 1) / 2) < β + μ := by linarith
  have hγ' : -1 < γ := by linarith
  have hμ' : -1 / 2 < μ := by linarith
  let ν := paraboloidSolidMeasure d β γ μ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_paraboloidSolidMeasure hβμ hγ' hμ'
  obtain ⟨C, hC_pos, hC⟩ := solidCesaroKernel_l1_bdd hd hβ hμ hγ hδ
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  set ε₁ : ℝ≥0∞ := min ε 1
  have hε₁_top : ε₁ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right ε 1)
  have hε₁_real : 0 < ε₁.toReal := ENNReal.toReal_pos (lt_min hε zero_lt_one).ne' hε₁_top
  set η_real : ℝ := ε₁.toReal / (3 * (C + 1))
  have hη_real : 0 < η_real := by positivity
  set η : ℝ≥0∞ := ENNReal.ofReal η_real
  obtain ⟨g, hg_eLp, hg_mem⟩ := MeasureTheory.MemLp.exists_boundedContinuous_eLpNorm_sub_le
    hp_top hf (ENNReal.ofReal_pos.mpr hη_real).ne'
  obtain ⟨N, hN⟩ := solidCesaroMean_tendsto_uniform_forall hd hβ hμ hγ hδ g.toContinuousMap
    η_real hη_real
  rw [Filter.eventually_atTop]; refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_solidCesaroKernel d β γ μ δ n).continuousOn
  have hK_int (h : paraboloidSolid d → ℝ) (hh : Integrable h ν) (q : paraboloidSolid d) :
      Integrable (fun r ↦ h r * solidCesaroKernel d β γ μ δ n q r) ν :=
    (hh.bdd_mul ((continuous_solidCesaroKernel d β γ μ δ n).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun r ↦ hM (q, r) (Set.mem_univ _))).congr
      (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hsplit : (fun q ↦ solidCesaroMean d β γ μ δ n f q - f q) =
      (fun q ↦ solidCesaroMean d β γ μ δ n (fun r ↦ f r - g r) q) +
        (fun q ↦ (solidCesaroMean d β γ μ δ n g q - g q) + (g q - f q)) := by
    ext q
    have hsub : solidCesaroMean d β γ μ δ n f q - solidCesaroMean d β γ μ δ n g q =
        solidCesaroMean d β γ μ δ n (fun r ↦ f r - g r) q := by
      rw [solidCesaroMean_def, solidCesaroMean_def, solidCesaroMean_def,
        ← integral_sub (hK_int f (hf.integrable hp) q) (hK_int g (hg_mem.integrable hp) q)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    dsimp only [Pi.add_apply]; linarith
  have hS_l1 : ∀ {h : paraboloidSolid d → ℝ}, MemLp h p ν →
      eLpNorm (solidCesaroMean d β γ μ δ n h) p ν ≤ ENNReal.ofReal C * eLpNorm h p ν := by
    intro h hh
    have hS_cont := continuous_solidCesaroMean hβμ hγ' hμ' δ n (hh.integrable hp)
    let k : paraboloidSolid d → paraboloidSolid d → ℝ≥0∞ :=
      fun x y ↦ ‖solidCesaroKernel d β γ μ δ n x y‖ₑ
    have hk_meas : Measurable (Function.uncurry k) :=
      (continuous_solidCesaroKernel d β γ μ δ n).measurable.eNorm
    have hA : ∀ᵐ x ∂ν, ∫⁻ y, k x y ∂ν ≤ ENNReal.ofReal C :=
      Filter.Eventually.of_forall fun x ↦ by
        have hint : Integrable (fun y ↦ solidCesaroKernel d β γ μ δ n x y) ν :=
          ((continuous_solidCesaroKernel d β γ μ δ n).comp
            (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (.of_compactSpace _)
        rw [← ofReal_integral_norm_eq_lintegral_eNorm hint]
        simpa [Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal (hC n x)
    have hB : ∀ᵐ y ∂ν, ∫⁻ x, k x y ∂ν ≤ ENNReal.ofReal C := by
      filter_upwards [hA] with y hy; simpa only [k, solidCesaroKernel_symm] using hy
    have hschur := TauCeti.eLpNorm_lintegral_mul_le (μ := ν) (ν := ν) hk_meas.aemeasurable
      hh.aestronglyMeasurable.eNorm hp hA hB
    have hpt : ∀ x, ‖solidCesaroMean d β γ μ δ n h x‖ₑ ≤ ∫⁻ y, k x y * ‖h y‖ₑ ∂ν := fun x ↦ by
      rw [solidCesaroMean_def]
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
      dsimp only [ν]; simp_rw [k, eNorm_mul, mul_comm]
    refine (eLpNorm_mono_eNorm hS_cont.aestronglyMeasurable hpt).trans (hschur.trans_eq ?_)
    have h0 : 0 ≤ 1 - p.toReal⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp_top hp))
    rw [← ENNReal.rpow_add_of_nonneg _ _ h0 (by positivity), sub_add_cancel, ENNReal.rpow_one,
      eLpNorm_eNorm h hh.aestronglyMeasurable]
  have hterm1 : eLpNorm (solidCesaroMean d β γ μ δ n (fun r ↦ f r - g r)) p ν ≤
      ENNReal.ofReal C * η := (hS_l1 (hf.sub hg_mem)).trans (mul_le_mul_right hg_eLp _)
  have hterm2 : eLpNorm (fun q ↦ solidCesaroMean d β γ μ δ n g q - g q) p ν ≤ η := by
    have hg_cont : Continuous (solidCesaroMean d β γ μ δ n g) :=
      continuous_solidCesaroMean hβμ hγ' hμ' δ n (hg_mem.integrable hp)
    have hsm : AEStronglyMeasurable (solidCesaroMean d β γ μ δ n g) ν :=
      hg_cont.aestronglyMeasurable
    exact (eLpNorm_le_of_ae_bound (hsm.sub hg_mem.aestronglyMeasurable) (C := η_real)
      (Filter.Eventually.of_forall fun q ↦ by
        simpa [Real.norm_eq_abs] using (hN n hn q).le)).trans (by simp [η])
  have hterm3 : eLpNorm (fun q ↦ (g : paraboloidSolid d → ℝ) q - f q) p ν ≤ η := by
    rwa [show (fun q ↦ (g : paraboloidSolid d → ℝ) q - f q) = -(f - (g : paraboloidSolid d → ℝ))
      by ext q; simp, eLpNorm_neg]
  have hstep1 : eLpNorm (fun q ↦ solidCesaroMean d β γ μ δ n f q - f q) p ν ≤
      eLpNorm (solidCesaroMean d β γ μ δ n (fun r ↦ f r - g r)) p ν +
        eLpNorm (fun q ↦ (solidCesaroMean d β γ μ δ n g q - g q) + (g q - f q)) p ν := by
    rw [hsplit]; exact eLpNorm_add_le hp
  calc eLpNorm (fun q ↦ solidCesaroMean d β γ μ δ n f q - f q) p ν
      ≤ eLpNorm (solidCesaroMean d β γ μ δ n (fun r ↦ f r - g r)) p ν +
          (eLpNorm (fun q ↦ solidCesaroMean d β γ μ δ n g q - g q) p ν +
            eLpNorm (fun q ↦ g q - f q) p ν) := hstep1.trans (add_le_add le_rfl (eLpNorm_add_le hp))
    _ ≤ ENNReal.ofReal C * η + (η + η) := add_le_add hterm1 (add_le_add hterm2 hterm3)
    _ = ENNReal.ofReal (η_real * (C + 2)) := by
        dsimp only [η]
        rw [← ENNReal.ofReal_mul hC_pos.le, ← ENNReal.ofReal_add hη_real.le hη_real.le,
          ← ENNReal.ofReal_add (mul_nonneg hC_pos.le hη_real.le) (by linarith)]
        congr 1; ring
    _ ≤ ε₁ := by
        rw [← ENNReal.ofReal_toReal hε₁_top]; refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [η_real]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (C + 1))]
        nlinarith [hε₁_real, hC_pos]
    _ ≤ ε := min_le_left ε 1

/-- Joint intended-domain non-vacuity witness for Theorem 4.10 at `d = 3`, `β = 1`, `μ = 1 / 2`,
`γ = 3`, `δ = 12`, and `f (x, t) = Real.cos (x 0) + t ^ 2` on `paraboloidSolid 3`: both positivity
(`12 ≤ 12`) and uniform/`L²` convergence (`7 < 12`) hold simultaneously on a non-constant
function. -/
theorem solidCesaroMean_joint_nonvacuity_witness :
    let d : ℕ := 3
    let β : ℝ := 1
    let μ : ℝ := 1 / 2
    let γ : ℝ := 3
    let δ : ℝ := 12
    let f : C(paraboloidSolid d, ℝ) :=
      ⟨fun p ↦ Real.cos (p.1.1 0) + p.1.2 ^ 2, by fun_prop⟩
    (∃ p q, f p ≠ f q) ∧
      (∀ n p q, 0 ≤ solidCesaroKernel d β γ μ δ n p q) ∧
      (∀ n p, 0 ≤ solidCesaroMean d β γ μ δ n f p) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ p : paraboloidSolid d,
        |solidCesaroMean d β γ μ δ n f p - f p| < ε) ∧
      Filter.Tendsto (fun n ↦ eLpNorm (fun q ↦ solidCesaroMean d β γ μ δ n f q - f q) 2
          (paraboloidSolidMeasure d β γ μ)) Filter.atTop (nhds 0) := by
  dsimp only
  have hd : (2 : ℕ) ≤ 3 := by norm_num
  have hβ : (0 : ℝ) ≤ 1 := by norm_num
  have hμ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ : (1 : ℝ) + 1 / 2 + (((3 : ℕ) : ℝ) - 1) / 2 ≤ 3 := by norm_num
  have hδ₁ : 2 * (1 : ℝ) + 2 * (1 / 2) + 3 + ((3 : ℕ) : ℝ) + 3 ≤ 12 := by norm_num
  have hδ₂ : (1 : ℝ) + 1 / 2 + 3 + (((3 : ℕ) : ℝ) + 2) / 2 < 12 := by norm_num
  let f : C(paraboloidSolid 3, ℝ) := ⟨fun p ↦ Real.cos (p.1.1 0) + p.1.2 ^ 2, by fun_prop⟩
  have hf_nn : 0 ≤ᵐ[paraboloidSolidMeasure 3 1 3 (1 / 2)] f :=
    Filter.Eventually.of_forall fun p ↦ by
      have hnorm : ‖p.1.1‖ ≤ 1 := by
        have hp2 : ‖p.1.1‖ ^ 2 ≤ 1 :=
          (paraboloidSolid_norm_sq_le 3 p).trans (paraboloidSolid_snd_le_one 3 p)
        nlinarith [norm_nonneg p.1.1]
      have hx0 : |p.1.1 0| ≤ 1 := (PiLp.norm_apply_le p.1.1 0).trans hnorm
      have hpi : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
      have hcos : 0 < Real.cos (p.1.1 0) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [(abs_le.mp hx0).1], by linarith [(abs_le.mp hx0).2]⟩
      dsimp only [f, ContinuousMap.coe_mk]
      exact add_nonneg hcos.le (sq_nonneg _)
  have : IsProbabilityMeasure (paraboloidSolidMeasure 3 1 3 (1 / 2)) :=
    isProbabilityMeasure_paraboloidSolidMeasure (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  have hf_mem : MemLp (f : paraboloidSolid 3 → ℝ) 2 (paraboloidSolidMeasure 3 1 3 (1 / 2)) :=
    MemLp.of_bound f.continuous.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p ↦ hB p (Set.mem_univ _))
  refine ⟨⟨paraboloidSolidMk 3 0 (by simp) 0 ⟨le_rfl, zero_le_one⟩,
      paraboloidSolidMk 3 0 (by simp) 1 ⟨zero_le_one, le_rfl⟩, ?_⟩,
    solidCesaroKernel_nonneg hd hβ hμ hγ hδ₁,
    fun n p ↦ solidCesaroMean_nonneg hd hβ hμ hγ hδ₁ n hf_nn p,
    solidCesaroMean_tendsto_uniform_forall hd hβ hμ hγ hδ₂ f,
    solidCesaroMean_tendsto_eLpNorm hd hβ hμ hγ hδ₂ (by norm_num) (by norm_num) hf_mem⟩
  dsimp only [f, ContinuousMap.coe_mk]
  have h0 : (paraboloidSolidMk 3 0 (by simp) 0 ⟨le_rfl, zero_le_one⟩).1 = (0, 0) := by
    simp
  have h1 : (paraboloidSolidMk 3 0 (by simp) 1 ⟨zero_le_one, le_rfl⟩).1 = (0, 1) := by
    simp
  rw [h0, h1]; simp

/-! ## 4. Section 4 Normalization Discrepancy Witness (`(4.6)`, Definition 4.5) -/

/-- Normalization discrepancy witness for `(4.6)` and Definition 4.5 (`main.tex:1227, 1335`):
at `d = 2, β = 1, γ = 0, μ = 1 / 2, n = 0`, `solidReprodKernel 2 1 0 (1 / 2) 0 p q = 1` and
`solidTransOp 2 1 0 (1 / 2) (fun _ _ ↦ 1) p q = 1`, whereas using unprimed
`c_{μ + (d - 1)/2, β - 1} * c_β * c_μ` gives `2 * Real.pi ≠ 1`. -/
theorem erratum_reprodSV1_unprimed_const_ne (p q : paraboloidSolid 2) :
    Polynomial.jacobiBetaConst ((1 / 2 : ℝ) + ((2 : ℕ) - 1 : ℝ) / 2) (1 - 1) *
        Polynomial.gegenbauerWeightConst 1 * Polynomial.gegenbauerWeightConst (1 / 2 : ℝ) *
        ∫ u in (-1 : ℝ)..1, ∫ z₁ in (-1 : ℝ)..1, ∫ z₂ in (-1 : ℝ)..1,
          ParabolicBiangle.parabolicReprodKernel 0 (1 + (1 / 2 : ℝ) + ((2 : ℕ) - 1 : ℝ) / 2) 0
              (Real.sqrt p.1.2, p.1.2)
              (Real.sqrt q.1.2 * solidXi 2 p q z₁ z₂ u, q.1.2) *
            (1 - z₁) ^ ((1 / 2 : ℝ) + ((2 : ℕ) - 1 : ℝ) / 2) * (1 + z₁) ^ (1 - 1 : ℝ) *
            (1 - z₂ ^ 2) ^ (1 - 1 / 2 : ℝ) * (1 - u ^ 2) ^ ((1 / 2 : ℝ) - 1) = 2 * Real.pi ∧
      solidReprodKernel 2 1 0 (1 / 2) 0 p q = 1 ∧
      solidTransOp 2 1 0 (1 / 2) (fun _ _ ↦ 1) p q = 1 ∧
      2 * Real.pi ≠ 1 := by
  have hker (z₁ z₂ u : ℝ) : ParabolicBiangle.parabolicReprodKernel 0
      (1 + (1 / 2 : ℝ) + ((2 : ℕ) - 1 : ℝ) / 2) 0 (Real.sqrt p.1.2, p.1.2)
      (Real.sqrt q.1.2 * solidXi 2 p q z₁ z₂ u, q.1.2) = 1 :=
    ParabolicBiangle.parabolicReprodKernel_zero (by norm_num) (by norm_num) _ _
  have hint_z₁ : ∫ z₁ in (-1 : ℝ)..1, (1 - z₁) ^ (1 : ℝ) =
      (Polynomial.jacobiWeightNormConst 1 0)⁻¹ := by
    simpa [Polynomial.jacobiWeight_def] using
      Polynomial.intervalIntegral_jacobiWeight (α := 1) (β := 0) (by norm_num) (by norm_num)
  have hint_z₂ : ∫ z₂ in (-1 : ℝ)..1, (1 - z₂ ^ 2) ^ (1 - 1 / 2 : ℝ) =
      (Polynomial.gegenbauerWeightConst 1)⁻¹ :=
    Polynomial.intervalIntegral_one_sub_sq_rpow (lam := 1) (by norm_num)
  have hint_u : ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ ((1 / 2 : ℝ) - 1) = Real.pi := by
    rw [show (1 / 2 : ℝ) - 1 = 0 - 1 / 2 by norm_num,
      Polynomial.intervalIntegral_one_sub_sq_rpow (lam := 0) (by norm_num),
      Polynomial.gegenbauerWeightConst_def]
    norm_num [Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_nonneg]
  have hjw : Polynomial.jacobiWeightNormConst 1 0 =
      (1 / 4 : ℝ) * Polynomial.jacobiBetaConst 1 0 := by
    rw [Polynomial.jacobiWeightNormConst_def]; norm_num
  have hgw_half : Polynomial.gegenbauerWeightConst (1 / 2 : ℝ) = 1 / 2 := by
    rw [Polynomial.gegenbauerWeightConst_def, Real.Gamma_add_one (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one, mul_one]
    field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne']
  have hjb_ne : Polynomial.jacobiBetaConst 1 0 ≠ 0 :=
    (Polynomial.jacobiBetaConst_pos (α := (1 : ℝ)) (β := 0) (by norm_num) (by norm_num)).ne'
  have hgw1_ne : Polynomial.gegenbauerWeightConst 1 ≠ 0 :=
    (Polynomial.gegenbauerWeightConst_pos (lam := 1) (by norm_num)).ne'
  have hgw0 : Polynomial.gegenbauerWeightConst 0 = Real.pi⁻¹ := by
    rw [Polynomial.gegenbauerWeightConst_def]
    norm_num [Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_nonneg]
  have hts : solidTransOp 2 1 0 (1 / 2) (fun _ _ ↦ 1) p q = 1 := by
    rw [solidTransOp_pos_pos 2 (by norm_num) 0 (by norm_num)]
    simp only [show (1 / 2 : ℝ) + ((2 : ℕ) - 1 : ℝ) / 2 = 1 by norm_num, sub_self,
      Real.rpow_zero, one_mul, mul_one]
    simp_rw [intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_const_mul, hint_u]
    simp_rw [intervalIntegral.integral_const_mul, hint_z₂]
    rw [intervalIntegral.integral_mul_const, hint_z₁, hgw0]
    field_simp [(Polynomial.jacobiWeightNormConst_pos (α := 1) (β := 0) (by norm_num)
      (by norm_num)).ne', hgw1_ne, Real.pi_pos.ne']
  refine ⟨?_, solidReprodKernel_zero (by norm_num) (by norm_num) (by norm_num) p q, hts,
    by linarith [Real.pi_gt_three]⟩
  simp_rw [hker, one_mul, show (1 / 2 : ℝ) + ((2 : ℕ) - 1 : ℝ) / 2 = 1 by norm_num, sub_self,
    Real.rpow_zero, mul_one, intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_const_mul, hint_u]
  simp_rw [intervalIntegral.integral_const_mul, hint_z₂]
  rw [intervalIntegral.integral_mul_const, hint_z₁, hjw, hgw_half]
  field_simp [hjb_ne, hgw1_ne]; ring

end Papers.arxiv_2108_00247
