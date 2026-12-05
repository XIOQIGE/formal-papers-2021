module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Anh Nguyen, Soroosh Shafiee, Damir
   Filipović, Daniel Kuhn, "Mean-Covariance Robust Risk Measurement", arXiv:2112.09959 (v3),
   https://arxiv.org/abs/2112.09959. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09959.DistortionRiskMeasures
public import Papers.arxiv_2112_09959.ErrataWitnessesStructural
public import Papers.arxiv_2112_09959.LinearRiskBasic
public import PaperLib.Probability.Decision.RiskMeasure

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile

/-!
# Constructive Counterexample Witnesses for Formalization Notes 5–9 and 12 (`arXiv:2112.09959v3`)

Machine-checked counterexamples on canonical carriers witnessing the boundary hypotheses and
formula refinements documented in Formalization Notes 5–9 and 12 (Sections 3.3, 4.2, 4.3, and 5.1
of `arXiv:2112.09959v3`):

5. **`errata5_gelbrichAmbiguitySet_not_convex_of_nonconvex_S`**: `gelbrichAmbiguitySet S ρ μHat`
   need not be convex when the structural ambiguity set `S` is non-convex (`Corollary 3`,
   `arxiv.tex:548–552`).
6. **`errata6a_cor4_unbounded_omega_unbounded_below` &
   `errata6b_cor4_nonconvex_omega_nonunique`**: on an unbounded closed convex `Ω` without
   `ρ > ‖μHat‖ / √(1 + α²)` the Corollary 4 objective is unbounded below, and on closed nonconvex
   `Ω` the minimizer need not be unique (`arxiv.tex:671–676, 1965–1972`).
7. **`errata7_prop7_iii_symmetricUnimodal_var_gap`**: in Proposition 7 (iii)
   (`arxiv.tex:704–713, 710`), every zero-mean unit-variance symmetric linear unimodal distribution
   on `ℝ¹` has `VaR_{1/4} ≤ √(6/7) < 2 / (3 √(2 · 1/4))`, refuting `α = 2 / (3 √(2 β))` on
   `(1/6, 1/2)`.
8. **`errata8a_poly_var_negative_w_infeasible` & `errata8b_poly_cvar_negative_w_gap`**: without
   `w ≥ 0`, Theorem 7's polyhedral VaR SDP constraint `0 ≤ ζ ≤ w` (`arxiv.tex:903–929, 2184`) is
   infeasible even for constant loss `ℓ ≡ 1`, and Theorem 8 (`arxiv.tex:903–929, 2184`) fails
   because Gelbrich CVaR can strictly exceed Gelbrich VaR.
9. **`errata9_var_distortion_step_threshold`**: in Section 4.3 (`eq:rep`, `arxiv.tex:793–799`),
   the step distortion `h(τ) = 1_{[β, 1]}(τ)` induces `VaR_{1 - β}` rather than `VaR_β` for
   `β ≠ 1 / 2` (the correct distortion for `VaR_β` is `1_{[1 - β, 1]}`, proved in
   `distortionRiskFamily_var`).
12. **`note12_prop5_dirac_empty_chebyshev`**: in Proposition 5 (`prop:alpha:positive`,
   `arxiv.tex:652–655, 1953–1962`), the Dirac structural ambiguity set `S = {δ_c}` contains
   symmetric distributions (`δ_0`) yet has empty Chebyshev slice
   `structuredChebyshevSet S 0 1 = ∅`, showing why `arxiv.tex:1954`'s affine-rescaling step
   requires a symmetric member with non-degenerate covariance (`TauCeti.covMatrix Q₀ ≠ 0` /
   `.PosDef`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ENNReal NNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

private lemma dirac_quantile_eq (c : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (Measure.dirac c).quantile p = c := by
  refine le_antisymm ?_ ?_
  · rw [Measure.quantile_le_iff _ hp0 hp1, cdf_eq_real, Measure.real,
      Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_mem (Set.mem_Iic.mpr le_rfl)]
    simpa using hp1.le
  · by_contra hlt; push Not at hlt
    have hle := (Measure.quantile_le_iff (Measure.dirac c) hp0 hp1).mp
      (by linarith : (Measure.dirac c).quantile p ≤ ((Measure.dirac c).quantile p + c) / 2)
    rw [cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_notMem (Set.notMem_Iic.mpr (by linarith))] at hle
    simp only [ENNReal.toReal_zero] at hle; linarith

private lemma lintegral_Ioo_ofReal {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f)
    (hnn : ∀ s ∈ Set.Ioo a b, 0 ≤ f s) :
    ∫⁻ s in Set.Ioo a b, ENNReal.ofReal (f s) = ENNReal.ofReal (∫ s in a..b, f s) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo hnn), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab]

/-! ### Note 5: Gelbrich ambiguity set need not be convex if `S` is nonconvex (`Corollary 3`) -/

/-- **Note 5 (`Corollary 3`, `arxiv.tex:548–552`)**:
In dimension `n = 1`, for the structural ambiguity set `S = {Q | IsSymmetricDist Q}` (which is
non-convex), `μHat = !₂[1]`, `SHat = 0`, and `ρ = 2`, both `δ_{!₂[0]}` and `δ_{!₂[2]}` belong to
`gelbrichAmbiguitySet S ρ μHat SHat`, whereas `(3/4) δ_{!₂[0]} + (1/4) δ_{!₂[2]}` does not. -/
theorem errata5_gelbrichAmbiguitySet_not_convex_of_nonconvex_S :
    ∃ (S : Set (Measure (EuclideanSpace ℝ (Fin 1)))) (μHat : EuclideanSpace ℝ (Fin 1))
      (SHat : Matrix (Fin 1) (Fin 1) ℝ) (ρ : ℝ),
      IsStructuralAmbiguitySet S ∧ SHat.PosSemidef ∧ 0 ≤ ρ ∧
        ∃ Q₁ ∈ gelbrichAmbiguitySet S ρ μHat SHat,
          ∃ Q₂ ∈ gelbrichAmbiguitySet S ρ μHat SHat,
            ENNReal.ofReal (3 / 4 : ℝ) • Q₁ + ENNReal.ofReal (1 / 4 : ℝ) • Q₂ ∉
              gelbrichAmbiguitySet S ρ μHat SHat := by
  let S : Set (Measure (EuclideanSpace ℝ (Fin 1))) := {Q | IsSymmetricDist Q}
  let μHat : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let x₀ : EuclideanSpace ℝ (Fin 1) := !₂[0]
  let x₂ : EuclideanSpace ℝ (Fin 1) := !₂[2]
  let m : EuclideanSpace ℝ (Fin 1) := !₂[1 / 2]
  let y₀ : EuclideanSpace ℝ (Fin 1) := !₂[-1 / 2]
  have hdirac_gb : ∀ z : EuclideanSpace ℝ (Fin 1), (z = x₀ ∨ z = x₂) →
      Measure.dirac z ∈ gelbrichAmbiguitySet S 2 μHat 0 := fun z hz ↦ by
    rw [mem_gelbrichAmbiguitySet_iff, mem_meanCovBall_iff_sq (by norm_num)]
    refine ⟨⟨⟨inferInstance, memLp_dirac_two z⟩, z, by
      rw [Measure.map_dirac' (by fun_prop), Measure.map_dirac' (by fun_prop), sub_self]⟩,
      by rw [dirac_covMatrix_zero]; exact Matrix.PosSemidef.zero, ?_⟩
    rw [integral_dirac, dirac_covMatrix_zero, gelbrichDistSq_def]
    simp only [Matrix.trace_zero, CFC.sqrt_zero, sub_zero, add_zero, mul_zero,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    rcases hz with rfl | rfl <;> norm_num [x₀, x₂, μHat]
  refine ⟨S, μHat, 0, 2, isStructuralAmbiguitySet_symmetricDist 1, Matrix.PosSemidef.zero,
    by norm_num, Measure.dirac x₀, hdirac_gb x₀ (Or.inl rfl),
    Measure.dirac x₂, hdirac_gb x₂ (Or.inr rfl), fun hmem ↦ ?_⟩
  rcases (mem_gelbrichAmbiguitySet_iff.mp hmem).1 with ⟨hQM2, μ, hsym⟩
  let Q := ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac x₀ +
    ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac x₂
  have hQ_eq : Q = ((3 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac x₀ +
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac x₂ := by
    dsimp only [Q]
    rw [show (3 / 4 : ℝ) = ((3 / 4 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal,
      show (1 / 4 : ℝ) = ((1 / 4 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
  have hQ_mean : ∫ x, x ∂Q = m := by
    change ∫ x, id x ∂Q = m; rw [hQ_eq, integral_two_point]
    ext i; fin_cases i; simp [x₀, x₂, m]; norm_num
  have hμ : μ = m := (symmetricDist_center_eq_mean hQM2 hsym).trans hQ_mean
  have hdirac_pt : ∀ (a : EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      Continuous g → Measure.dirac a (g ⁻¹' {y₀}) = if g a = y₀ then 1 else 0 := fun a g hg ↦ by
    rw [Measure.dirac_apply' _ (isClosed_singleton.preimage hg).measurableSet]
    by_cases h : g a = y₀ <;> simp [h]
  have hev := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 1)) ↦ ν {y₀}) hsym
  rw [hμ, Measure.map_apply (by fun_prop) isClosed_singleton.measurableSet,
    Measure.map_apply (by fun_prop) isClosed_singleton.measurableSet] at hev
  dsimp only [Q] at hQ_eq; rw [hQ_eq] at hev
  have hxm : x₀ - m = y₀ := by ext i; fin_cases i; simp [x₀, m, y₀]; norm_num
  have hne : x₂ - m ≠ y₀ ∧ m - x₀ ≠ y₀ ∧ m - x₂ ≠ y₀ := by
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h <;>
      simp [x₀, x₂, m, y₀] at this <;> norm_num at this
  simp only [add_apply, smul_apply, smul_eq_mul] at hev
  rw [hdirac_pt x₀ _ (by fun_prop), hdirac_pt x₂ _ (by fun_prop), hdirac_pt x₀ _ (by fun_prop),
    hdirac_pt x₂ _ (by fun_prop)] at hev
  simp only [hxm, hne.1, hne.2.1, hne.2.2, ↓reduceIte, mul_one, mul_zero, add_zero] at hev
  have hr := congrArg ENNReal.toReal hev; norm_num at hr

/-! ### Note 6: Boundary hypotheses in Corollary 4 (`arxiv.tex:671–676, 1965–1972`) -/

/-- **Note 6a (`corol:1/N`, `arxiv.tex:671–676, 1965–1972`)**:
When `Ω = {w : EuclideanSpace ℝ (Fin 2) | w 0 + w 1 = 1}` is unbounded and `ρ ≤ ‖μHat‖ / √(1+α²)`,
`portfolioLinearGelbrichObj` is unbounded below on `Ω` even though `Ω` is closed, convex,
and contains `equalWeightPortfolio 2`. -/
theorem errata6a_cor4_unbounded_omega_unbounded_below :
    ∃ (μHat : EuclideanSpace ℝ (Fin 2)) (SHat : Matrix (Fin 2) (Fin 2) ℝ) (α ρ : ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      SHat.PosSemidef ∧ 0 ≤ α ∧ 0 < ρ ∧ ρ ≤ ‖μHat‖ / Real.sqrt (1 + α ^ 2) ∧
      IsClosed Ω ∧ Convex ℝ Ω ∧ equalWeightPortfolio 2 ∈ Ω ∧
      (∀ w ∈ Ω, ∑ i : Fin 2, w i = 1) ∧
      ∀ B : ℝ, ∃ w ∈ Ω, portfolioLinearGelbrichObj μHat SHat α ρ w < B := by
  let μHat : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {w | w 0 + w 1 = 1}
  have hnorm_mu : ‖μHat‖ = 2 := by rw [EuclideanSpace.norm_eq]; simp [μHat, Fin.sum_univ_two]
  have hclosed : IsClosed Ω :=
    isClosed_eq ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)) continuous_const
  have hconv : Convex ℝ Ω := fun x hx y hy a b _ _ hab ↦ by
    simp only [Ω, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    linear_combination a * hx + b * hy + hab
  have hrho : (1 / 2 : ℝ) ≤ ‖μHat‖ / Real.sqrt (1 + (1 : ℝ) ^ 2) := by
    rw [hnorm_mu, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    calc (1 / 2 : ℝ) * Real.sqrt (1 + (1 : ℝ) ^ 2)
        ≤ (1 / 2 : ℝ) * 2 := by gcongr; rw [Real.sqrt_le_iff]; norm_num
      _ ≤ 2 := by norm_num
  refine ⟨μHat, 0, 1, 1 / 2, Ω, Matrix.PosSemidef.zero, zero_le_one, by norm_num, hrho,
    hclosed, hconv, by simp [Ω, equalWeightPortfolio_apply]; norm_num,
    fun w hw ↦ by simpa [Ω, Fin.sum_univ_two] using hw, fun B ↦ ?_⟩
  let k : ℝ := max 1 (1 - B); let w : EuclideanSpace ℝ (Fin 2) := !₂[k, 1 - k]
  refine ⟨w, by simp [Ω, w], ?_⟩
  have hk1 : 1 ≤ k := le_max_left _ _
  have hw_norm : ‖w‖ ≤ Real.sqrt 2 * k := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * k)]
    refine Real.sqrt_le_sqrt ?_; rw [mul_pow, Real.sq_sqrt (by norm_num), Fin.sum_univ_two]
    simp only [w, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; nlinarith
  rw [portfolioLinearGelbrichObj_apply,
    show ⟪μHat, w⟫ = 2 * k by simp [μHat, w, PiLp.inner_apply, Fin.sum_univ_two]; ring,
    show ⟪w, (0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin w⟫ = 0 by simp, Real.sqrt_zero,
    mul_zero, add_zero, show (1 + (1 : ℝ) ^ 2) = 2 by norm_num]
  have hmul : (1 / 2 : ℝ) * Real.sqrt 2 * ‖w‖ ≤ k := by
    calc (1 / 2 : ℝ) * Real.sqrt 2 * ‖w‖
        ≤ (1 / 2 : ℝ) * Real.sqrt 2 * (Real.sqrt 2 * k) := by gcongr
      _ = (1 / 2 : ℝ) * (Real.sqrt 2 * Real.sqrt 2) * k := by ring
      _ = k := by rw [Real.mul_self_sqrt (by norm_num)]; ring
  linarith [le_max_right (1 : ℝ) (1 - B)]

/-- **Note 6b (`corol:1/N`, `arxiv.tex:671–676, 1965–1972`)**:
When `Ω` is closed, nonempty, contains `equalWeightPortfolio 2`, satisfies `∑ w_i = 1`, and
`ρ > ‖μHat‖ / √(1 + α²)` with `SHat ≻ 0` and `α > 0`, dropping convexity of `Ω` allows multiple
distinct global minimizers of `portfolioLinearGelbrichObj` on `Ω`. -/
theorem errata6b_cor4_nonconvex_omega_nonunique :
    ∃ (μHat : EuclideanSpace ℝ (Fin 2)) (SHat : Matrix (Fin 2) (Fin 2) ℝ) (α ρ : ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      SHat.PosDef ∧ 0 < α ∧ ‖μHat‖ / Real.sqrt (1 + α ^ 2) < ρ ∧
      IsClosed Ω ∧ equalWeightPortfolio 2 ∈ Ω ∧ (∀ w ∈ Ω, ∑ i : Fin 2, w i = 1) ∧
      ∃ w₁ ∈ Ω, ∃ w₂ ∈ Ω, w₁ ≠ w₂ ∧
        IsMinOn (portfolioLinearGelbrichObj μHat SHat α ρ) Ω w₁ ∧
        IsMinOn (portfolioLinearGelbrichObj μHat SHat α ρ) Ω w₂ := by
  let μHat : EuclideanSpace ℝ (Fin 2) := !₂[8, 0]; let ρ : ℝ := 9 / Real.sqrt 2
  let w₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
  let w₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let w₂ : EuclideanSpace ℝ (Fin 2) := !₂[12 / 17, 5 / 17]
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {w₀, w₁, w₂}
  have hnorm_mu : ‖μHat‖ = 8 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [μHat]
  have heq_w₀ : equalWeightPortfolio 2 = w₀ := by
    ext i; fin_cases i <;> simp [equalWeightPortfolio_apply, w₀]
  have hobj : ∀ w : EuclideanSpace ℝ (Fin 2),
      portfolioLinearGelbrichObj μHat 1 1 ρ w = -8 * w 0 + 10 * ‖w‖ := fun w ↦ by
    rw [portfolioLinearGelbrichObj_apply]
    have hmu : ⟪μHat, w⟫ = 8 * w 0 := by simp [μHat, PiLp.inner_apply, Fin.sum_univ_two]; ring
    have h1 : ⟪w, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin w⟫ = ‖w‖ ^ 2 := by simp
    have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [hmu, h1, Real.sqrt_sq (norm_nonneg _), one_mul, show (1 + (1 : ℝ) ^ 2) = 2 by norm_num]
    dsimp only [ρ]; field_simp; ring
  have hw₀_val : 2 ≤ portfolioLinearGelbrichObj μHat 1 1 ρ w₀ := by
    rw [hobj]
    have hn : ‖w₀‖ = Real.sqrt (1 / 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [w₀]; norm_num
    have hgt : 6 < 10 * Real.sqrt (1 / 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6),
        show 10 * Real.sqrt (1 / 2) = Real.sqrt (10 ^ 2 * (1 / 2)) by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simp only [w₀, Matrix.cons_val_zero] at hn ⊢; rw [hn]; linarith
  have hw₁_val : portfolioLinearGelbrichObj μHat 1 1 ρ w₁ = 2 := by
    rw [hobj]; have hn : ‖w₁‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [w₁]
    simp [w₁, hn]; norm_num
  have hw₂_val : portfolioLinearGelbrichObj μHat 1 1 ρ w₂ = 2 := by
    rw [hobj]
    have hn : ‖w₂‖ = 13 / 17 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [w₂, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [show ((12 / 17 : ℝ) ^ 2 + (5 / 17 : ℝ) ^ 2) = (13 / 17) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    simp [w₂, hn]; norm_num
  have hmin : ∀ w ∈ Ω, 2 ≤ portfolioLinearGelbrichObj μHat 1 1 ρ w := by
    rintro w (rfl | rfl | rfl); exacts [hw₀_val, hw₁_val.ge, hw₂_val.ge]
  refine ⟨μHat, 1, 1, ρ, Ω, Matrix.PosDef.one, zero_lt_one, ?_,
    (Set.toFinite Ω).isClosed, by simp [Ω, heq_w₀], ?_, w₁, by simp [Ω], w₂, by simp [Ω], ?_,
    fun w hw ↦ by rw [hw₁_val]; exact hmin w hw, fun w hw ↦ by rw [hw₂_val]; exact hmin w hw⟩
  · rw [hnorm_mu, show (1 + (1 : ℝ) ^ 2) = 2 by norm_num]
    exact div_lt_div_of_pos_right (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  · rintro w (rfl | rfl | rfl) <;> simp [Fin.sum_univ_two, w₀, w₁, w₂] <;> norm_num
  · intro h; have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; norm_num [w₁, w₂] at this

/-! ### Note 7: Proposition 7 (iii) symmetric linear unimodal VaR gap (`arxiv.tex:704–713, 710`) -/

/-- **Note 7 (`proposition:VaR`, item (iii), `arxiv.tex:704–713, 710`)**:
For `β = 1 / 4 ∈ (0, 1 / 2)`, every symmetric linear unimodal distribution `Q ∈ M2 1` with mean `0`
and variance `1` satisfies `Q-VaR_{1/4}(-ξ_0) ≤ √(6/7) < 2 / (3 √(2 · 1/4))`, refuting the
paper's claimed standard risk coefficient `α = 2 / (3 √(2 β))` on `β ∈ (1 / 6, 1 / 2)`. -/
theorem errata7_prop7_iii_symmetricUnimodal_var_gap :
    let β : ℝ := 1 / 4
    β ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      (∀ Q : Measure (EuclideanSpace ℝ (Fin 1)),
        IsSymmetricDist Q → IsLinearUnimodal Q →
        ∫ x, x ∂Q = 0 → TauCeti.covMatrix Q = 1 →
        ProbabilityTheory.rvValueAtRisk Q (1 - β) (fun x ↦ -x 0) ≤ Real.sqrt (6 / 7)) ∧
      Real.sqrt (6 / 7) < 2 / (3 * Real.sqrt (2 * β)) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro Q hSym hUni hMean0 hCov1
    have hQM2 : Q ∈ M2 1 := hSym.1; have _ : IsProbabilityMeasure Q := hQM2.1
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -x 0
    have hg_m : Measurable g := by fun_prop
    let ν : Measure ℝ := Q.map g
    have _ : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff hg_m.aemeasurable).mpr ‹_›
    rcases hSym.2 with ⟨μ, hmap_sym⟩
    have hμ0 : μ = 0 := (symmetricDist_center_eq_mean hQM2 hmap_sym).trans hMean0
    have hQ_neg : Q.map Neg.neg = Q := by
      have h0 : Q.map (fun x : EuclideanSpace ℝ (Fin 1) ↦ x - 0) =
          Q.map (fun x : EuclideanSpace ℝ (Fin 1) ↦ 0 - x) := by simpa [hμ0] using hmap_sym
      simpa [Measure.map_id] using h0.symm
    have hν_neg : ν.map Neg.neg = ν := by
      dsimp [ν]; rw [Measure.map_map measurable_neg hg_m]
      have h1 : Q.map (Neg.neg ∘ g) = (Q.map Neg.neg).map (Neg.neg ∘ g) := by rw [hQ_neg]
      rw [h1, Measure.map_map (measurable_neg.comp hg_m) measurable_neg]; congr 1; ext x; simp [g]
    have _ : ν.IsNegInvariant := ⟨by change ν.map Neg.neg = ν; exact hν_neg⟩
    have hcdf0 : 1 / 2 ≤ cdf ν 0 := by
      have hle : ν.real (Set.Iio (-0)) ≤ ν.real (Set.Iic 0) := by
        rw [neg_zero]; exact measureReal_mono Set.Iio_subset_Iic_self
      rw [Measure.measureReal_Iio_neg ν 0, ← cdf_eq_real] at hle; linarith
    have hconc : ConcaveOn ℝ (Set.Ici 0) (cdf ν) := by
      rcases hUni.2 with ⟨m, hm⟩
      let w : EuclideanSpace ℝ (Fin 1) := if 0 ≤ m 0 then !₂[-1] else !₂[1]
      have hwm : ⟪w, m⟫ ≤ 0 := by dsimp [w]; split_ifs <;> simp [PiLp.inner_apply] <;> linarith
      have hmapw : Q.map (fun x ↦ ⟪w, x⟫) = ν := by
        dsimp [w, ν, g]; split_ifs
        · congr 1; ext x; simp [PiLp.inner_apply]
        · rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪(!₂[1] : EuclideanSpace ℝ (Fin 1)), x⟫) =
            fun x ↦ x 0 by ext x; simp [PiLp.inner_apply]]
          conv_lhs => rw [← hQ_neg]
          rw [Measure.map_map (by fun_prop) measurable_neg]; congr 1
      have hcw := (hm w).2; rw [hmapw] at hcw
      exact ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦
        hcw.2 (Set.Ici_subset_Ici.mpr hwm hx) (Set.Ici_subset_Ici.mpr hwm hy) ha hb hab⟩
    have hsq_int_ν : Integrable (fun y : ℝ ↦ y ^ 2) ν := by
      rw [integrable_map_measure (by fun_prop) hg_m.aemeasurable]
      simpa [Function.comp_def, g, sq] using (fin1_coord_memLp hQM2).integrable_sq
    have hmoment2 : ∫ y, y ^ 2 ∂ν = 1 := by
      have h00 := congrFun (congrFun hCov1 0) 0
      rw [TauCeti.covMatrix_apply, covariance, fin1_coord_integral hQM2, hMean0] at h00
      simp only [PiLp.zero_apply, sub_zero, Matrix.one_apply_eq] at h00
      rw [integral_map hg_m.aemeasurable (by fun_prop)]
      simpa [Function.comp_def, g, sq] using h00
    rw [ProbabilityTheory.rvValueAtRisk_apply, ProbabilityTheory.valueAtRisk_apply]
    norm_num only; by_contra hlt; push Not at hlt
    let t : ℝ := Real.sqrt (6 / 7)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by norm_num)
    have ht_sq : t ^ 2 = 6 / 7 := Real.sq_sqrt (by norm_num)
    have hcdf_t : cdf ν t < 3 / 4 := (Measure.lt_quantile_iff ν (by norm_num) (by norm_num)).mp hlt
    set δ : ℝ := 3 / 4 - cdf ν t; have hδ : 0 < δ := sub_pos.mpr hcdf_t
    have hlc := MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul ν
      (ae_of_all ν fun _ ↦ abs_nonneg _) continuous_abs.aemeasurable (by norm_num : (0 : ℝ) < 2)
    have hLHS : ∫⁻ y, ENNReal.ofReal (|y| ^ (2 : ℝ)) ∂ν = 1 := by
      rw [show (fun y : ℝ ↦ ENNReal.ofReal (|y| ^ (2 : ℝ))) = fun y ↦ ENNReal.ofReal (y ^ 2) by
          ext y; rw [Real.rpow_two, sq_abs],
        ← ofReal_integral_eq_lintegral_ofReal hsq_int_ν (ae_of_all ν fun y ↦ sq_nonneg y),
        hmoment2, ENNReal.ofReal_one]
    have htail_id : ∀ s : ℝ, 0 < s →
        ENNReal.ofReal 2 * (ν {y | s < |y|} * ENNReal.ofReal (s ^ ((2 : ℝ) - 1))) =
          ENNReal.ofReal (4 * (1 - cdf ν s) * s) := fun s hs ↦ by
      have hset : {y : ℝ | s < |y|} = Set.Ioi s ∪ Set.Iio (-s) := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs, lt_neg]
      have hdisj : Disjoint (Set.Ioi s) (Set.Iio (-s)) := Set.disjoint_iff_forall_ne.mpr
        fun a ha b hb hab ↦ by linarith [Set.mem_Ioi.mp ha, Set.mem_Iio.mp hb, hab]
      have hm_real : ν.real {y | s < |y|} = 2 * (1 - cdf ν s) := by
        rw [hset, measureReal_union hdisj measurableSet_Iio,
          Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.measureReal_Iio_neg]; ring
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν _), ← Measure.real, hm_real,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
        ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (sub_nonneg.mpr (cdf_le_one ν s))),
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    have hIoo1 : ENNReal.ofReal ((1 + 4 * δ) * (t ^ 2 / 2)) ≤
        ∫⁻ s in Set.Ioo 0 t,
          ENNReal.ofReal 2 * (ν {y | s < |y|} * ENNReal.ofReal (s ^ ((2 : ℝ) - 1))) := by
      rw [show ENNReal.ofReal ((1 + 4 * δ) * (t ^ 2 / 2)) =
          ∫⁻ s in Set.Ioo 0 t, ENNReal.ofReal ((1 + 4 * δ) * s) by
        rw [lintegral_Ioo_ofReal ht_pos.le (by fun_prop)
            (fun s hs ↦ mul_nonneg (by positivity) hs.1.le),
          intervalIntegral.integral_const_mul, integral_id]; congr 1; ring]
      refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
      rw [htail_id s hs.1]
      have hcdf_le : (cdf ν : ℝ → ℝ) s ≤ (cdf ν : ℝ → ℝ) t := (cdf ν).mono hs.2.le
      exact ENNReal.ofReal_le_ofReal (by
        nlinarith [mul_le_mul_of_nonneg_right
          (by dsimp [δ]; linarith : 1 + 4 * δ ≤ 4 * (1 - cdf ν s)) hs.1.le])
    have hIoo2 : ENNReal.ofReal (2 / 3 * t ^ 2) ≤
        ∫⁻ s in Set.Ioo t (2 * t),
          ENNReal.ofReal 2 * (ν {y | s < |y|} * ENNReal.ofReal (s ^ ((2 : ℝ) - 1))) := by
      rw [show ENNReal.ofReal (2 / 3 * t ^ 2) =
          ∫⁻ s in Set.Ioo t (2 * t), ENNReal.ofReal (s * (2 * t - s) / t) by
        rw [lintegral_Ioo_ofReal (by linarith) (by fun_prop)
            (fun s hs ↦ div_nonneg
              (mul_nonneg (ht_pos.le.trans hs.1.le) (by linarith [hs.2])) ht_pos.le),
          show (fun s : ℝ ↦ s * (2 * t - s) / t) = fun s ↦ 2 * s - t⁻¹ * s ^ 2 by
            ext s; field_simp [ht_pos.ne'],
          intervalIntegral.integral_sub
            ((by fun_prop : Continuous fun s : ℝ ↦ 2 * s).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun s ↦ t⁻¹ * s ^ 2).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_id, integral_pow]
        congr 1; field_simp [ht_pos.ne']; ring]
      refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
      have hs_pos : 0 < s := ht_pos.trans hs.1
      rw [htail_id s hs_pos]; apply ENNReal.ofReal_le_ofReal
      have hj := hconc.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs_pos.le)
        (div_nonneg (sub_nonneg.mpr hs.1.le) hs_pos.le) (div_nonneg ht_pos.le hs_pos.le)
        (by field_simp [hs_pos.ne']; ring)
      rw [show ((s - t) / s) • (0 : ℝ) + (t / s) • s = t by
        simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [hs_pos.ne']] at hj
      have hj_mul : (s - t) * cdf ν 0 + t * cdf ν s ≤ s * cdf ν t := by
        have := mul_le_mul_of_nonneg_left hj hs_pos.le; simp only [smul_eq_mul] at this
        calc (s - t) * cdf ν 0 + t * cdf ν s
            = s * ((s - t) / s * cdf ν 0 + t / s * cdf ν s) := by field_simp [hs_pos.ne']
          _ ≤ s * cdf ν t := this
      have h1mc : (2 * t - s) / 4 ≤ t * (1 - cdf ν s) := by nlinarith [hcdf0, hcdf_t, hs.1]
      calc s * (2 * t - s) / t = (4 * s / t) * ((2 * t - s) / 4) := by ring
        _ ≤ (4 * s / t) * (t * (1 - cdf ν s)) :=
          mul_le_mul_of_nonneg_left h1mc (div_nonneg (by positivity) ht_pos.le)
        _ = 4 * (1 - cdf ν s) * s := by field_simp [ht_pos.ne']
    have hdisj : Disjoint (Set.Ioo 0 t) (Set.Ioo t (2 * t)) :=
      Set.disjoint_iff_forall_ne.mpr fun a ha b hb hab ↦ by linarith [ha.2, hb.1, hab]
    have hineq : ENNReal.ofReal ((1 + 4 * δ) * (t ^ 2 / 2) + 2 / 3 * t ^ 2) ≤ 1 := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      refine (add_le_add hIoo1 hIoo2).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_add,
        ← lintegral_union measurableSet_Ioo hdisj]
      refine (mul_le_mul_right (lintegral_mono_set (t := Set.Ioi (0 : ℝ)) (Set.union_subset
        (fun _ (hx : _ ∈ Set.Ioo 0 t) ↦ hx.1)
        (fun _ (hx : _ ∈ Set.Ioo t (2 * t)) ↦ ht_pos.trans hx.1))) _).trans ?_
      rw [← hlc, hLHS]
    have hreal := ENNReal.ofReal_le_one.mp hineq
    rw [show (1 + 4 * δ) * (t ^ 2 / 2) + 2 / 3 * t ^ 2 = (7 / 6 + 2 * δ) * t ^ 2 by ring,
      ht_sq] at hreal; linarith
  · rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
      show (2 : ℝ) / (3 * Real.sqrt (1 / 2)) = Real.sqrt (8 / 9) by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 : ℝ) / (3 * Real.sqrt (1 / 2))),
          div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; congr 1; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-! ### Note 8: Theorems 7–8 polyhedral VaR & CVaR require `w ≥ 0` (`arxiv.tex:903–929, 2184`) -/

/-- **Note 8a (`theorem:poly-var`, `arxiv.tex:903–929, 2184`)**:
Without `w ≥ 0`, Theorem 7's SDP constraint `0 ≤ ζ ≤ w` is infeasible (`∅`) at `n = k = 1`,
`A = B = 0`, `a = b = !₂[1]`, `w = !₂[-1]`, whereas worst-case Gelbrich VaR of `ℓ ≡ 1` is `1`. -/
theorem errata8a_poly_var_negative_w_infeasible :
    ∃ (n k : ℕ) (_ : NeZero n) (_ : NeZero k)
      (A B : Matrix (Fin k) (Fin n) ℝ) (a b w : EuclideanSpace ℝ (Fin k))
      (μHat : EuclideanSpace ℝ (Fin n)) (SHat : Matrix (Fin n) (Fin n) ℝ) (ρ β : ℝ),
      SHat.PosSemidef ∧ 0 < ρ ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
      {ζ : EuclideanSpace ℝ (Fin k) | (∀ j, 0 ≤ ζ j) ∧ (∀ j, ζ j ≤ w j)} = ∅ ∧
      let ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
        -⟪w, WithLp.toLp 2 (fun i ↦ max ((A.toEuclideanLin ξ + a) i) ((B.toEuclideanLin ξ + b) i))⟫
      sSup ((fun Q ↦ ProbabilityTheory.rvValueAtRisk Q (1 - β) ℓ) ''
        gelbrichAmbiguitySet (M2 n) ρ μHat SHat) = 1 := by
  refine ⟨1, 1, ⟨Nat.one_ne_zero⟩, ⟨Nat.one_ne_zero⟩, 0, 0, !₂[1], !₂[1], !₂[-1],
    0, 1, 1, 1 / 2, Matrix.PosSemidef.one, zero_lt_one, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · ext ζ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_forall,
      not_le]; exact fun h0 ↦ ⟨0, by have := h0 0; simp at this ⊢; linarith⟩
  · intro ℓ
    have hℓ : ℓ = fun _ ↦ (1 : ℝ) := by ext ξ; simp [ℓ, PiLp.inner_apply]
    have hval : ∀ Q ∈ gelbrichAmbiguitySet (M2 1) 1 0 1,
        ProbabilityTheory.rvValueAtRisk Q (1 - 1 / 2) ℓ = 1 := fun Q hQ ↦ by
      have _ := hQ.1.1
      rw [ProbabilityTheory.rvValueAtRisk_apply, ProbabilityTheory.valueAtRisk_apply, hℓ,
        Measure.map_const, measure_univ, one_smul]
      exact dirac_quantile_eq 1 (by norm_num) (by norm_num)
    have hdirac_in : Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)) ∈
        gelbrichAmbiguitySet (M2 1) 1 0 1 := by
      rw [mem_gelbrichAmbiguitySet_iff, mem_meanCovBall_iff_sq (by norm_num)]
      refine ⟨⟨inferInstance, memLp_dirac_two 0⟩,
        by rw [dirac_covMatrix_zero]; exact Matrix.PosSemidef.zero, ?_⟩
      rw [integral_dirac, dirac_covMatrix_zero, gelbrichDistSq_def]
      simp [Matrix.trace_zero, CFC.sqrt_zero]
    rw [show (fun Q ↦ ProbabilityTheory.rvValueAtRisk Q (1 - 1 / 2) ℓ) ''
        gelbrichAmbiguitySet (M2 1) 1 0 1 = {(1 : ℝ)} by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨Q, hQ, hy⟩ ↦ hy ▸ hval Q hQ, fun hy ↦ ⟨_, hdirac_in, hy ▸ hval _ hdirac_in⟩⟩,
      csSup_singleton]

/-- **Note 8b (`theorem:poly-cvar`, `arxiv.tex:903–929, 2184`)**:
Without `w ≥ 0`, Theorem 8's claimed equality `sup CVaR = sup VaR` fails for `n = k = 1`,
`ℓ(ξ) = max (ξ 0) 0` (`A = 1, B = 0, a = b = 0, w = !₂[-1]`), `μHat = !₂[-1]`, `SHat = 1`,
`ρ = 1 / 10`, `β = 1 / 2`: every `Q ∈ G` has `VaR_{1/2}(ℓ) ≤ √2 / 10`, whereas
`Q₀ = (1/5) δ_{!₂[1]} + (4/5) δ_{!₂[-3/2]} ∈ G` satisfies `CVaR_{1/2}(ℓ) ≥ 2 / 5 > √2 / 10`. -/
theorem errata8b_poly_cvar_negative_w_gap :
    ∃ (n k : ℕ) (_ : NeZero n) (_ : NeZero k)
      (A B : Matrix (Fin k) (Fin n) ℝ) (a b w : EuclideanSpace ℝ (Fin k))
      (μHat : EuclideanSpace ℝ (Fin n)) (SHat : Matrix (Fin n) (Fin n) ℝ) (ρ β : ℝ),
      SHat.PosSemidef ∧ 0 < ρ ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
      let ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
        -⟪w, WithLp.toLp 2 (fun i ↦ max ((A.toEuclideanLin ξ + a) i) ((B.toEuclideanLin ξ + b) i))⟫
      let G := gelbrichAmbiguitySet (M2 n) ρ μHat SHat
      BddAbove ((fun Q ↦ ProbabilityTheory.rvValueAtRisk Q (1 - β) ℓ) '' G) ∧
      BddAbove ((fun Q ↦ ProbabilityTheory.rvExpectedShortfall Q (1 - β) ℓ) '' G) ∧
      sSup ((fun Q ↦ ProbabilityTheory.rvValueAtRisk Q (1 - β) ℓ) '' G) <
        sSup ((fun Q ↦ ProbabilityTheory.rvExpectedShortfall Q (1 - β) ℓ) '' G) := by
  refine ⟨1, 1, ⟨Nat.one_ne_zero⟩, ⟨Nat.one_ne_zero⟩, 1, 0, 0, 0, !₂[-1],
    !₂[-1], 1, 1 / 10, 1 / 2, Matrix.PosSemidef.one, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro ℓ G
  have hℓ : ∀ ξ : EuclideanSpace ℝ (Fin 1), ℓ ξ = max (ξ 0) 0 := fun ξ ↦ by
    simp [ℓ, PiLp.inner_apply]
  have hℓ_m : Measurable ℓ := by rw [show ℓ = fun ξ ↦ max (ξ 0) 0 from funext hℓ]; fun_prop
  let τ₀ : ℝ := Real.sqrt 2 / 10
  have hgb_mom : ∀ Q ∈ G, (∫ x, x ∂Q) 0 + Real.sqrt ((TauCeti.covMatrix Q) 0 0) ≤ τ₀ ∧
      -(∫ x, x ∂Q) 0 + Real.sqrt ((TauCeti.covMatrix Q) 0 0) ≤ 2 + τ₀ := by
    intro Q hQ; rw [mem_gelbrichAmbiguitySet_iff, mem_meanCovBall_iff] at hQ
    rcases hQ with ⟨_, hS₀, hgb⟩
    have h1 := linear_gelbrich_moment_upper hS₀ Matrix.PosSemidef.one zero_le_one hgb !₂[-1]
    have h2 := linear_gelbrich_moment_upper hS₀ Matrix.PosSemidef.one zero_le_one hgb !₂[1]
    have hn1 : ‖(!₂[-1] : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp
    have hn2 : ‖(!₂[1] : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one,
      Matrix.cons_val_fin_one, Matrix.toLpLin_apply, Matrix.one_mulVec, Matrix.mulVec, dotProduct,
      mul_neg, mul_one, neg_neg, one_mul, neg_one_mul, hn1, hn2, Real.sqrt_one] at h1 h2
    rw [show (1 + (1 : ℝ) ^ 2) = 2 by norm_num,
      show (1 / 10 : ℝ) * Real.sqrt 2 = τ₀ by dsimp [τ₀]; ring] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hvar_bdd : ∀ Q ∈ G, ProbabilityTheory.rvValueAtRisk Q (1 - 1 / 2) ℓ ≤ τ₀ := fun Q hQ ↦ by
    have hQM2 := (mem_gelbrichAmbiguitySet_iff.mp hQ).1; have _ := hQM2.1
    have hm1 := (hgb_mom Q hQ).1; let X : EuclideanSpace ℝ (Fin 1) → ℝ := fun ξ ↦ ξ 0
    have hMem_X := fin1_coord_memLp hQM2; have hX_int := hMem_X.integrable one_le_two
    have hVX := fin1_coord_var hQM2; let σ : ℝ := Real.sqrt ((TauCeti.covMatrix Q) 0 0)
    have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
    have hσ_sq : σ ^ 2 = (TauCeti.covMatrix Q) 0 0 :=
      Real.sq_sqrt (by rw [← hVX]; exact integral_nonneg fun _ ↦ sq_nonneg _)
    have htail : Q.real {ξ | τ₀ < X ξ} ≤ 1 / 2 := by
      by_cases hσ0 : σ = 0
      · have hzero : ∫ ξ, (X ξ - (∫ x, x ∂Q) 0) ^ 2 ∂Q = 0 := by rw [hVX, ← hσ_sq, hσ0]; norm_num
        have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all Q fun _ ↦ sq_nonneg _)
          ((hMem_X.sub (memLp_const _)).integrable_sq)).mp hzero
        have hnull : Q.real {ξ | τ₀ < X ξ} = 0 := measureReal_mono_null
          (s₂ := {ξ | (X ξ - (∫ x, x ∂Q) 0) ^ 2 ≠ 0})
          (fun ξ (hξ : τ₀ < X ξ) (h0 : (X ξ - (∫ x, x ∂Q) 0) ^ 2 = 0) ↦ by
            rw [sq_eq_zero_iff, sub_eq_zero] at h0; rw [h0] at hξ; linarith [show σ = 0 from hσ0])
          (by rw [Measure.real, show Q {ξ | (X ξ - (∫ x, x ∂Q) 0) ^ 2 ≠ 0} = 0 by
            simpa using ae_iff.mp hae, ENNReal.toReal_zero])
        linarith
      · have h1 : Integrable (fun ξ ↦ (X ξ - (∫ x, x ∂Q) 0) ^ 2) Q :=
          (hMem_X.sub (memLp_const _)).integrable_sq
        have h2 : Integrable (fun ξ ↦ 2 * σ * (X ξ - (∫ x, x ∂Q) 0)) Q :=
          (hX_int.sub (integrable_const _)).const_mul _
        have h12 : Integrable (fun ξ ↦ (X ξ - (∫ x, x ∂Q) 0) ^ 2 +
            2 * σ * (X ξ - (∫ x, x ∂Q) 0)) Q := h1.add h2
        have hEZ : ∫ ξ, (X ξ - (∫ x, x ∂Q) 0 + σ) ^ 2 ∂Q = 2 * σ ^ 2 := by
          rw [show (fun ξ ↦ (X ξ - (∫ x, x ∂Q) 0 + σ) ^ 2) = fun ξ ↦
              ((X ξ - (∫ x, x ∂Q) 0) ^ 2 + 2 * σ * (X ξ - (∫ x, x ∂Q) 0)) + σ ^ 2 by ext ξ; ring,
            integral_add h12 (integrable_const _), integral_add h1 h2, hVX, ← hσ_sq,
            integral_const_mul, integral_sub hX_int (integrable_const _),
            fin1_coord_integral hQM2]
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero,
            add_zero]; ring
        have hZ : MemLp (fun ξ ↦ X ξ - (∫ x, x ∂Q) 0 + σ) 2 Q :=
          (hMem_X.sub (memLp_const ((∫ x, x ∂Q) 0))).add (memLp_const σ)
        have hmkv := mul_meas_ge_le_integral_of_nonneg (ae_of_all Q fun _ ↦ sq_nonneg _)
          hZ.integrable_sq (4 * σ ^ 2)
        rw [hEZ] at hmkv
        have hm : Q.real {ξ | τ₀ < X ξ} ≤
            Q.real {ξ | 4 * σ ^ 2 ≤ (X ξ - (∫ x, x ∂Q) 0 + σ) ^ 2} :=
          measureReal_mono fun ξ hξ ↦ by
            dsimp at hξ ⊢; nlinarith [show σ ≤ X ξ - (∫ x, x ∂Q) 0 by linarith]
        have hle := (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4 * σ ^ 2)).trans hmkv
        nlinarith [sq_pos_of_ne_zero hσ0]
    have _ : IsProbabilityMeasure (Q.map ℓ) :=
      (Measure.isProbabilityMeasure_map_iff hℓ_m.aemeasurable).mpr ‹_›
    rw [ProbabilityTheory.rvValueAtRisk_apply, ProbabilityTheory.valueAtRisk_apply,
      Measure.quantile_le_iff _ (by norm_num) (by norm_num), cdf_eq_real,
      MeasureTheory.map_measureReal_apply hℓ_m measurableSet_Iic,
      show ℓ ⁻¹' Set.Iic τ₀ = {ξ | τ₀ < X ξ}ᶜ by
        ext ξ; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_compl_iff, Set.mem_ofPred_eq,
          hℓ, X, max_le_iff, not_lt]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by positivity⟩⟩,
      measureReal_compl (measurableSet_lt measurable_const (by fun_prop : Measurable X)),
      probReal_univ]
    linarith
  have hcvar_bdd :
      ∀ Q ∈ G, ProbabilityTheory.rvExpectedShortfall Q (1 - 1 / 2) ℓ ≤ 28 := fun Q hQ ↦ by
    have hQM2 := (mem_gelbrichAmbiguitySet_iff.mp hQ).1; have _ := hQM2.1; have hm := hgb_mom Q hQ
    have hMem_ℓ : MemLp ℓ 2 Q := MemLp.mono' ((fin1_coord_memLp hQM2).norm.add (memLp_const 1))
      hℓ_m.aestronglyMeasurable (ae_of_all Q fun ξ ↦ by
        change |ℓ ξ| ≤ ‖ξ 0‖ + 1; rw [hℓ, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [le_abs_self (ξ 0), Real.norm_eq_abs (ξ 0)]) (by positivity))
    have _ : IsProbabilityMeasure (Q.map ℓ) :=
      (Measure.isProbabilityMeasure_map_iff hℓ_m.aemeasurable).mpr ‹_›
    have hid_int : Integrable id (Q.map ℓ) :=
      (integrable_map_measure continuous_id.aestronglyMeasurable hℓ_m.aemeasurable).mpr
        (hMem_ℓ.integrable one_le_two)
    rw [ProbabilityTheory.rvExpectedShortfall_apply]
    refine (ProbabilityTheory.expectedShortfall_le_rockafellarUryasevObj hid_int
      ⟨by norm_num, by norm_num⟩ 0).trans ?_
    rw [ProbabilityTheory.rockafellarUryasevObj_apply, zero_add,
      integral_map hℓ_m.aemeasurable (by fun_prop)]
    have hsq_int := (fin1_coord_memLp hQM2).integrable_sq
    have hτ_le : τ₀ ≤ 1 := by
      have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      dsimp [τ₀]; linarith
    have hμ_abs : |(∫ x, x ∂Q) 0| ≤ 3 := by
      have := Real.sqrt_nonneg ((TauCeti.covMatrix Q) 0 0)
      rw [abs_le]; constructor <;> linarith [hm.1, hm.2, hτ_le]
    have hS00_le : (TauCeti.covMatrix Q) 0 0 ≤ 4 := by
      have hnn : 0 ≤ (TauCeti.covMatrix Q) 0 0 := by
        rw [← fin1_coord_var hQM2]; exact integral_nonneg fun _ ↦ sq_nonneg _
      have hσ_le : Real.sqrt ((TauCeti.covMatrix Q) 0 0) ≤ 2 := by linarith [hm.1, hm.2, hτ_le]
      nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg ((TauCeti.covMatrix Q) 0 0)]
    have hpt : ∫ ξ, max (ℓ ξ - 0) 0 ∂Q ≤ ∫ ξ, (1 + (ξ 0) ^ 2) ∂Q :=
      integral_mono (((hMem_ℓ.sub (memLp_const 0)).sup (memLp_const 0)).integrable one_le_two)
        ((integrable_const 1).add hsq_int) fun ξ ↦ by
        rw [sub_zero, hℓ, max_eq_left (le_max_right _ _)]
        exact max_le (by nlinarith [sq_nonneg (ξ 0 - 1)]) (by positivity)
    have hEub : ∫ ξ, (1 + (ξ 0) ^ 2) ∂Q ≤ 14 := by
      rw [integral_add (integrable_const 1) hsq_int, integral_const, probReal_univ, smul_eq_mul,
        one_mul, fin1_coord_secondMoment hQM2]
      nlinarith [abs_le.mp hμ_abs]
    simp only [sub_zero] at hpt; have := hpt.trans hEub; norm_num; linarith
  let Q₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    ((1 / 5 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (!₂[1] : EuclideanSpace ℝ (Fin 1)) +
      ((4 / 5 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (!₂[-3 / 2] : EuclideanSpace ℝ (Fin 1))
  have hQ₀_M2 : Q₀ ∈ M2 1 := mem_M2_two_point (nnreal_sum2_eq_one (by norm_num)) _ _
  have _ := hQ₀_M2.1
  have hQ₀_mean : ∫ x, x ∂Q₀ = !₂[-1] := by
    change ∫ x, id x ∂Q₀ = !₂[-1]; rw [integral_two_point]; ext i; fin_cases i; simp; norm_num
  have hQ₀_cov : TauCeti.covMatrix Q₀ = 1 := by
    rw [fin1_covMatrix_eq hQ₀_M2]; ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rw [Matrix.of_apply, hQ₀_mean, integral_two_point_real]; simp; norm_num
  have hQ₀_in : Q₀ ∈ G := by
    rw [mem_gelbrichAmbiguitySet_iff, mem_meanCovBall_iff_sq (by norm_num)]
    refine ⟨hQ₀_M2, by rw [hQ₀_cov]; exact Matrix.PosSemidef.one, ?_⟩
    rw [hQ₀_mean, hQ₀_cov, gelbrichDistSq_self _ Matrix.PosSemidef.one]; norm_num
  have hQ₀_cvar : 2 / 5 ≤ ProbabilityTheory.rvExpectedShortfall Q₀ (1 - 1 / 2) ℓ := by
    have _ : IsProbabilityMeasure (Q₀.map ℓ) :=
      (Measure.isProbabilityMeasure_map_iff hℓ_m.aemeasurable).mpr ‹_›
    have hid_int : Integrable id (Q₀.map ℓ) :=
      (integrable_map_measure continuous_id.aestronglyMeasurable hℓ_m.aemeasurable).mpr
        (((integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top).add_measure
          ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top))
    set t := ProbabilityTheory.valueAtRisk (Q₀.map ℓ) (1 - 1 / 2)
    have ht_def : ProbabilityTheory.valueAtRisk (Q₀.map ℓ) (1 - 1 / 2) = t := rfl
    rw [ProbabilityTheory.rvExpectedShortfall_apply,
      ← ProbabilityTheory.rockafellarUryasevObj_valueAtRisk hid_int ⟨by norm_num, by norm_num⟩,
      ProbabilityTheory.rockafellarUryasevObj_apply, integral_map hℓ_m.aemeasurable (by fun_prop),
      integral_two_point_real, ht_def]
    simp only [hℓ, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Matrix.cons_val_fin_one]
    norm_num; rcases le_or_gt t 0 with ht | ht
    · linarith [le_max_left (1 - t) 0, le_max_left (-t) 0]
    · linarith [le_max_left (1 - t) 0, le_max_right (1 - t) 0, le_max_right (-t) 0]
  have hBddVar : BddAbove ((fun Q ↦ ProbabilityTheory.rvValueAtRisk Q (1 - 1 / 2) ℓ) '' G) :=
    ⟨τ₀, by rintro _ ⟨Q, hQ, rfl⟩; exact hvar_bdd Q hQ⟩
  have hBddCVar :
      BddAbove ((fun Q ↦ ProbabilityTheory.rvExpectedShortfall Q (1 - 1 / 2) ℓ) '' G) :=
    ⟨28, by rintro _ ⟨Q, hQ, rfl⟩; exact hcvar_bdd Q hQ⟩
  refine ⟨hBddVar, hBddCVar, ?_⟩
  have hs1 : sSup ((fun Q ↦ ProbabilityTheory.rvValueAtRisk Q (1 - 1 / 2) ℓ) '' G) ≤ τ₀ :=
    csSup_le ⟨_, ⟨Q₀, hQ₀_in, rfl⟩⟩ (by rintro _ ⟨Q, hQ, rfl⟩; exact hvar_bdd Q hQ)
  have hs2 : 2 / 5 ≤
      sSup ((fun Q ↦ ProbabilityTheory.rvExpectedShortfall Q (1 - 1 / 2) ℓ) '' G) :=
    hQ₀_cvar.trans (le_csSup hBddCVar ⟨Q₀, hQ₀_in, rfl⟩)
  have hgap : τ₀ < 2 / 5 := by
    dsimp [τ₀]; have : Real.sqrt 2 < 4 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num); linarith
  linarith

/-! ### Note 9: VaR step-distortion threshold (`eq:rep`, `arxiv.tex:793–799`) -/

/-- **Note 9 (`eq:rep`, `arxiv.tex:793–799`)**:
At `β = 1 / 4 ∈ (0, 1)`, for `Q = (1 / 2) δ_0 + (1 / 2) δ_{!₂[1]} ∈ M2 1` and `ℓ(x) = x 0`,
the step distortion `h(τ) = 1_{[β, 1]}(τ)` evaluates to `varRiskFamily (1 - β) Q ℓ ≤ 1 / 2`,
strictly below `varRiskFamily β Q ℓ > 1 / 2` (refuting `h(τ) = 1_{[β, 1]}(τ)` for `VaR_β`). -/
theorem errata9_var_distortion_step_threshold :
    ∃ (β : ℝ) (Q : Measure (EuclideanSpace ℝ (Fin 1))) (ℓ : EuclideanSpace ℝ (Fin 1) → ℝ),
      β ∈ Set.Ioo (0 : ℝ) 1 ∧ Q ∈ M2 1 ∧ Measurable ℓ ∧
      distortionRiskFamily (fun τ ↦ if β ≤ τ then (1 : ℝ) else 0) Q ℓ ≠
        varRiskFamily β Q ℓ := by
  let Q : Measure (EuclideanSpace ℝ (Fin 1)) :=
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (!₂[0] : EuclideanSpace ℝ (Fin 1)) +
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (!₂[1] : EuclideanSpace ℝ (Fin 1))
  have hQM2 : Q ∈ M2 1 := mem_M2_two_point (nnreal_sum2_eq_one (by norm_num)) _ _
  have _ : IsProbabilityMeasure Q := hQM2.1
  let ℓ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  have hℓ_m : Measurable ℓ := by fun_prop
  refine ⟨1 / 4, Q, ℓ, ⟨by norm_num, by norm_num⟩, hQM2, hℓ_m, ?_⟩
  have hd := distortionRiskFamily_var (β := 3 / 4) ⟨by norm_num, by norm_num⟩ Q ℓ
  rw [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] at hd
  rw [hd, varRiskFamily_apply, varRiskFamily_apply]
  have _ : IsProbabilityMeasure (Q.map ℓ) :=
    (Measure.isProbabilityMeasure_map_iff hℓ_m.aemeasurable).mpr ‹_›
  have hcdf_half : cdf (Q.map ℓ) (1 / 2) = 1 / 2 := by
    rw [cdf_eq_real, MeasureTheory.map_measureReal_apply hℓ_m measurableSet_Iic]
    simp [Q, ℓ, Measure.real, add_apply, smul_apply,
      Measure.dirac_apply' _ (hℓ_m measurableSet_Iic)]
    norm_num
  have hle : (Q.map ℓ).quantile (1 - 3 / 4) ≤ 1 / 2 :=
    (Measure.quantile_le_iff (Q.map ℓ) (by norm_num) (by norm_num)).mpr
      (by rw [hcdf_half]; norm_num)
  have hgt : 1 / 2 < (Q.map ℓ).quantile (1 - 1 / 4) :=
    (Measure.lt_quantile_iff (Q.map ℓ) (by norm_num) (by norm_num)).mpr
      (by rw [hcdf_half]; norm_num)
  exact ne_of_lt (hle.trans_lt hgt)

/-! ### Note 12: Proposition 5 non-degeneracy and Dirac proof-step scope (`arxiv.tex:652–655`) -/

/-- **Note 12 (`prop:alpha:positive`, `arxiv.tex:652–655, 1953–1962`)**:
In dimension `n = 1`, the set `S := {Q | ∃ c, Q = Measure.dirac c}` of point masses is a
structural ambiguity set (`IsStructuralAmbiguitySet S`) containing symmetric distributions
(`Measure.dirac 0 ∈ S`), yet every `Q ∈ S` has `TauCeti.covMatrix Q = 0`, so
`structuredChebyshevSet S 0 1 = ∅` (making the supremum empty, i.e. `-∞` mathematically, and
showing why `arxiv.tex:1954`'s affine-rescaling step requires non-degenerate covariance for
`Q₀ ∈ S`). -/
theorem note12_prop5_dirac_empty_chebyshev :
    let S : Set (Measure (EuclideanSpace ℝ (Fin 1))) := {Q | ∃ c, Q = Measure.dirac c}
    IsStructuralAmbiguitySet S ∧ (∃ Q₀ ∈ S, IsSymmetricDist Q₀) ∧
      structuredChebyshevSet S 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) = ∅ := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, ⟨Measure.dirac 0, ⟨0, rfl⟩, ?_⟩, ?_⟩
  · rintro Q ⟨c, rfl⟩
    exact ⟨inferInstance, memLp_dirac_two c⟩
  · rintro Q ⟨c, rfl⟩ A b _
    exact ⟨A.toEuclideanLin c + b, Measure.map_dirac' (by fun_prop) c⟩
  · rw [isSymmetricDist_iff]
    refine ⟨⟨inferInstance, memLp_dirac_two 0⟩, 0, ?_⟩
    rw [Measure.map_dirac' (by fun_prop), Measure.map_dirac' (by fun_prop)]
  · ext Q
    simp only [mem_structuredChebyshevSet_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨c, rfl⟩, _, hcov⟩
    rw [dirac_covMatrix_zero] at hcov
    have h01 := congrFun (congrFun hcov 0) 0
    simp at h01

end Papers.arxiv_2112_09959

end
