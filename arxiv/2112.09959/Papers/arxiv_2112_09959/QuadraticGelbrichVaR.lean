module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Anh Nguyen, Soroosh Shafiee, Damir
   Filipović, Daniel Kuhn, "Mean-Covariance Robust Risk Measurement", arXiv:2112.09959 (v1),
   https://arxiv.org/abs/2112.09959. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09959.WorstCaseProbability

import PaperLib.Optimization.Conic.SymmFrobenius
import PaperLib.Optimization.Conic.YakubovichSLemma

/-!
# Quadratic Gelbrich VaR and CVaR (Theorems 9 and 10)

Formalization of Section 5.2 (`sect:quadVaR`, Theorems 9 and 10, `arxiv.tex:812–845,
1846–1865`) of Nguyen, Shafiee, Filipović, and Kuhn, *"Mean-Covariance Robust Risk Measurement"*
(`arXiv:2112.09959v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `quadLoss`: general (possibly indefinite) quadratic portfolio loss
  `ℓ(ξ) = -θ - ⟪Δ, ξ⟫ - (1 / 2) * ⟪ξ, Γ ξ⟫`.
- `quadGelbrichVaR_eq_sInf_sdp`: **Theorem 9 (`theorem:quad-var`)**.
- `quadGelbrichCVaR_eq_gelbrichVaR`: **Theorem 10 (`theorem:quad-cvar`)**.

## Source correspondence

- `sect:quadVaR` (`arxiv.tex:817`): `quadLoss`.
- `theorem:quad-var` (`arxiv.tex:821–836, 1846–1860`): `quadGelbrichVaR_eq_sInf_sdp`.
- `theorem:quad-cvar` (`arxiv.tex:840–845, 1863–1865`): `quadGelbrichCVaR_eq_gelbrichVaR`.

## Formalization Notes

None. Note that `0 < ρ` is a standing assumption in Section 5 (`arxiv.tex:756`), and Theorem 9
holds for all symmetric `Γ` (even when `¬ ∃ ξ₀, τ < ℓ(ξ₀)`, where `η = 0` is feasible).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

section QuadraticVaRAndCVaR

/-- Quadratic portfolio loss function
`ℓ(ξ) = -θ - ⟪Δ, ξ⟫ - (1 / 2) * ⟪ξ, Γ.toEuclideanLin ξ⟫` (`sect:quadVaR`, `arxiv.tex:817`). -/
@[expose] def quadLoss {n : ℕ} (θ : ℝ) (Δ : EuclideanSpace ℝ (Fin n))
    (Γ : Matrix (Fin n) (Fin n) ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -θ - ⟪Δ, ξ⟫ - (1 / 2 : ℝ) * ⟪ξ, Γ.toEuclideanLin ξ⟫

/-- Definitional expansion of `quadLoss`. -/
lemma quadLoss_def {n : ℕ} (θ : ℝ) (Δ : EuclideanSpace ℝ (Fin n))
    (Γ : Matrix (Fin n) (Fin n) ℝ) :
    quadLoss θ Δ Γ = fun ξ ↦ -θ - ⟪Δ, ξ⟫ - (1 / 2 : ℝ) * ⟪ξ, Γ.toEuclideanLin ξ⟫ :=
  rfl

/-- Pointwise evaluation of `quadLoss`. -/
@[simp, grind =]
lemma quadLoss_apply {n : ℕ} (θ : ℝ) (Δ : EuclideanSpace ℝ (Fin n))
    (Γ : Matrix (Fin n) (Fin n) ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    quadLoss θ Δ Γ ξ = -θ - ⟪Δ, ξ⟫ - (1 / 2 : ℝ) * ⟪ξ, Γ.toEuclideanLin ξ⟫ :=
  rfl

private def quadVaRSDP {n : ℕ} (ρ β : ℝ) (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) (Δ : EuclideanSpace ℝ (Fin n))
    (Γ : Matrix (Fin n) (Fin n) ℝ) : Set ℝ :=
  {τ : ℝ | ∃ (y₀ γ z η : ℝ) (y : EuclideanSpace ℝ (Fin n)) (Y Z : Matrix (Fin n) (Fin n) ℝ),
    0 ≤ γ ∧ 0 ≤ z ∧ 0 ≤ η ∧ Y.PosSemidef ∧ Z.PosSemidef ∧
      y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace ≤ η * β ∧
      (Matrix.fromBlocks (γ • 1 - Y) (γ • CFC.sqrt SHat) (γ • CFC.sqrt SHat) Z).PosSemidef ∧
      (Matrix.homogQuadMatrix (γ • 1 - Y) (fun i ↦ (γ • μHat + y) i) z).PosSemidef ∧
      (Matrix.homogQuadMatrix Y y.ofLp y₀).PosSemidef ∧
      (Matrix.homogQuadMatrix Y y.ofLp y₀ +
        Matrix.homogQuadMatrix Γ Δ.ofLp (-η + 2 * (τ + θ))).PosSemidef}

private lemma continuous_quadLoss {n : ℕ} (θ : ℝ) (Δ : EuclideanSpace ℝ (Fin n))
    (Γ : Matrix (Fin n) (Fin n) ℝ) : Continuous (quadLoss θ Δ Γ) := by
  simp only [quadLoss_def]
  fun_prop

private lemma exists_abs_quadLoss_le {n : ℕ} (θ : ℝ) (Δ : EuclideanSpace ℝ (Fin n))
    (Γ : Matrix (Fin n) (Fin n) ℝ) :
    ∃ C₁ C₂ : ℝ, ∀ ξ, |quadLoss θ Δ Γ ξ| ≤ C₁ + C₂ * ‖ξ‖ ^ 2 := by
  let L := Γ.toEuclideanLin.toContinuousLinearMap
  refine ⟨|θ| + ‖Δ‖ ^ 2, 1 + (1 / 2 : ℝ) * ‖L‖, fun ξ ↦ ?_⟩
  have h1 : |⟪Δ, ξ⟫| ≤ ‖Δ‖ ^ 2 + ‖ξ‖ ^ 2 := by
    nlinarith [abs_real_inner_le_norm Δ ξ, sq_nonneg (‖Δ‖ - ‖ξ‖)]
  have h2 : |(1 / 2 : ℝ) * ⟪ξ, Γ.toEuclideanLin ξ⟫| ≤ (1 / 2 : ℝ) * ‖L‖ * ‖ξ‖ ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hin : |⟪ξ, Γ.toEuclideanLin ξ⟫| ≤ ‖L‖ * ‖ξ‖ ^ 2 :=
      (abs_real_inner_le_norm ξ _).trans
        ((mul_le_mul_of_nonneg_left (L.le_opNorm ξ) (norm_nonneg ξ)).trans_eq (by ring))
    linarith
  rw [quadLoss_apply, sub_eq_add_neg, sub_eq_add_neg]
  have htri1 := abs_add_le (-θ + -⟪Δ, ξ⟫) (-((1 / 2 : ℝ) * ⟪ξ, Γ.toEuclideanLin ξ⟫))
  have htri2 := abs_add_le (-θ) (-⟪Δ, ξ⟫)
  simp only [abs_neg] at htri1 htri2
  linarith

private lemma quad_cvar_uniform_upper {n : ℕ} {ρ β : ℝ} (hρ : 0 < ρ)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (θ : ℝ) (Δ : EuclideanSpace ℝ (Fin n)) (Γ : Matrix (Fin n) (Fin n) ℝ) :
    (∀ Q ∈ M2 n, Integrable (quadLoss θ Δ Γ) Q) ∧
      ∃ M₀ : ℝ, ∀ Q ∈ gelbrichAmbiguitySet (M2 n) ρ μHat SHat,
        rvValueAtRisk Q (1 - β) (quadLoss θ Δ Γ) ≤
          rvExpectedShortfall Q (1 - β) (quadLoss θ Δ Γ) ∧
        rvExpectedShortfall Q (1 - β) (quadLoss θ Δ Γ) ≤ M₀ := by
  let ℓ := quadLoss θ Δ Γ
  have hℓ_meas : Measurable ℓ := (continuous_quadLoss θ Δ Γ).measurable
  obtain ⟨C₁, C₂, hbd⟩ := exists_abs_quadLoss_le θ Δ Γ
  have hInt : ∀ Q ∈ M2 n, Integrable ℓ Q := fun Q hQ ↦ integrable_of_abs_le_quad hQ hℓ_meas hbd
  have hmax_bd : ∀ ξ, |max (ℓ ξ) 0| ≤ C₁ + C₂ * ‖ξ‖ ^ 2 := fun ξ ↦
    (abs_le.mpr ⟨by linarith [abs_nonneg (ℓ ξ), le_max_right (ℓ ξ) 0],
      max_le (le_abs_self (ℓ ξ)) (abs_nonneg (ℓ ξ))⟩).trans (hbd ξ)
  have hy_mem : (C₁, (0 : EuclideanSpace ℝ (Fin n)), C₂ • (1 : Matrix (Fin n) (Fin n) ℝ)) ∈
      ellUpperDualSet (fun ξ ↦ max (ℓ ξ) 0) := by
    refine ⟨Matrix.isSymm_one.smul C₂, fun ξ ↦ ?_⟩
    have hsmul : (C₂ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin ξ = C₂ • ξ := by ext i; simp
    rw [hsmul, inner_zero_left, inner_smul_right, real_inner_self_eq_norm_sq, mul_zero, add_zero]
    exact (le_abs_self _).trans (hmax_bd ξ)
  obtain ⟨val, hval_mem, _⟩ :=
    dual_from_supportFunV hρ μHat hSHat C₁ 0 (C₂ • (1 : Matrix (Fin n) (Fin n) ℝ)) hy_mem
      (C₁ + supportFunV ρ μHat SHat 0 (C₂ • (1 : Matrix (Fin n) (Fin n) ℝ)) + 1)
      (by simp only [smul_zero]; linarith)
  obtain ⟨γ, z, y₀, y, Y, Z, hγ, _, _, hy_m, hblkZ, hblkz, rfl⟩ := mem_expDualSet_iff.mp hval_mem
  refine ⟨hInt, β⁻¹ * (y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace), fun Q hQ ↦ ?_⟩
  have _ := hQ.1.1
  have : IsProbabilityMeasure (Q.map ℓ) :=
    (Measure.isProbabilityMeasure_map_iff hℓ_meas.aemeasurable).mpr inferInstance
  have hint_id : Integrable id (Q.map ℓ) :=
    (integrable_map_measure aestronglyMeasurable_id hℓ_meas.aemeasurable).mpr (hInt Q hQ.1)
  have h1β : (1 - β) ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩
  rw [rvValueAtRisk_apply, rvExpectedShortfall_apply]
  refine ⟨valueAtRisk_le_expectedShortfall hint_id h1β, ?_⟩
  have hru := expectedShortfall_le_rockafellarUryasevObj hint_id h1β 0
  rw [rockafellarUryasevObj_apply, sub_sub_cancel, zero_add,
    integral_map hℓ_meas.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))] at hru
  simp_rw [sub_zero] at hru
  have hint_max : Integrable (fun ξ ↦ max (ℓ ξ) 0) Q :=
    integrable_of_abs_le_quad hQ.1 (hℓ_meas.max measurable_const) hmax_bd
  have hmax_le := weak_duality_expectation hρ.le μHat hSHat hQ hint_max hγ hy_m hblkZ hblkz
  exact hru.trans (mul_le_mul_of_nonneg_left hmax_le (inv_nonneg.mpr hβ.1.le))

private lemma quadSDP_le_cvar {n : ℕ} {ρ β : ℝ} (hρ : 0 ≤ ρ)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (θ : ℝ) (Δ : EuclideanSpace ℝ (Fin n)) (Γ : Matrix (Fin n) (Fin n) ℝ)
    {τ : ℝ} (hτ : τ ∈ quadVaRSDP ρ β μHat SHat θ Δ Γ) :
    ∀ Q ∈ gelbrichAmbiguitySet (M2 n) ρ μHat SHat,
      rvExpectedShortfall Q (1 - β) (quadLoss θ Δ Γ) ≤ τ := by
  obtain ⟨y₀, γ, z, η, y, Y, Z, hγ, hz, _, hY, hZ, hobj, hblkZ, hblkz, hblkY, hblkYΓ⟩ := hτ
  let ℓ := quadLoss θ Δ Γ
  have hℓ_meas : Measurable ℓ := (continuous_quadLoss θ Δ Γ).measurable
  obtain ⟨C₁, C₂, hbd⟩ := exists_abs_quadLoss_le θ Δ Γ
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 := (homogQuadMatrix_posSemidef_iff.mp hblkY).2
  have hblkYΓ_sum : (Matrix.homogQuadMatrix (Y + Γ) (y + Δ).ofLp
      (y₀ + (-η + 2 * (τ + θ)))).PosSemidef := by
    rw [show (y + Δ).ofLp = y.ofLp + Δ.ofLp from rfl, Matrix.homogQuadMatrix_add]
    exact hblkYΓ
  have h2 := (homogQuadMatrix_posSemidef_iff.mp hblkYΓ_sum).2
  have hy_dual : (y₀ / 2, (1 / 2 : ℝ) • y, (1 / 2 : ℝ) • Y) ∈
      ellUpperDualSet (fun ξ ↦ max (ℓ ξ - (τ - η / 2)) 0) := by
    refine ⟨(Matrix.isHermitian_iff_isSymm.mp hY.isHermitian).smul (1 / 2), fun ξ ↦ ?_⟩
    have hYhalf : ((1 / 2 : ℝ) • Y).toEuclideanLin ξ = (1 / 2 : ℝ) • Y.toEuclideanLin ξ := by
      ext i; simp [Matrix.toLpLin_apply]
    have hYΓ : (Y + Γ).toEuclideanLin ξ = Y.toEuclideanLin ξ + Γ.toEuclideanLin ξ := by
      ext i; simp [Matrix.toLpLin_apply]
    have h1ξ := h1 ξ
    have h2ξ := h2 ξ
    rw [hYΓ, inner_add_left, inner_add_right] at h2ξ
    rw [hYhalf, inner_smul_left, inner_smul_right, conj_trivial]
    refine max_le ?_ (by linarith)
    dsimp only [ℓ]; rw [quadLoss_apply]; linarith
  have hblkZ' : (Matrix.fromBlocks ((γ / 2) • 1 - (1 / 2 : ℝ) • Y) ((γ / 2) • CFC.sqrt SHat)
      ((γ / 2) • CFC.sqrt SHat) ((1 / 2 : ℝ) • Z)).PosSemidef := by
    convert hblkZ.smul hhalf using 1
    ext (i | i) (j | j) <;> simp [smul_eq_mul, mul_sub] <;> ring
  have hblkz' : (Matrix.homogQuadMatrix ((γ / 2) • 1 - (1 / 2 : ℝ) • Y)
      (fun i ↦ ((γ / 2) • μHat + (1 / 2 : ℝ) • y) i) (z / 2)).PosSemidef := by
    convert hblkz.smul hhalf using 1
    rw [← Matrix.homogQuadMatrix_smul]; congr 1
    · ext i j; simp; ring
    · ext i; simp [PiLp.add_apply, PiLp.smul_apply]; ring
    · ring
  intro Q hQ
  have _ := hQ.1.1
  have : IsProbabilityMeasure (Q.map ℓ) :=
    (Measure.isProbabilityMeasure_map_iff hℓ_meas.aemeasurable).mpr inferInstance
  have hIntQ : Integrable ℓ Q := integrable_of_abs_le_quad hQ.1 hℓ_meas hbd
  have hint_id : Integrable id (Q.map ℓ) :=
    (integrable_map_measure aestronglyMeasurable_id hℓ_meas.aemeasurable).mpr hIntQ
  have h1β : (1 - β) ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩
  have hru := expectedShortfall_le_rockafellarUryasevObj hint_id h1β (τ - η / 2)
  rw [← rvExpectedShortfall_apply, rockafellarUryasevObj_apply, sub_sub_cancel,
    integral_map hℓ_meas.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))] at hru
  have hint_ex : Integrable (fun ξ ↦ max (ℓ ξ - (τ - η / 2)) 0) Q :=
    integrable_of_abs_le_quad hQ.1 ((hℓ_meas.sub_const _).max measurable_const)
      (A := C₁ + |τ - η / 2|) (B := C₂) fun ξ ↦ by
      have h0 : |max (ℓ ξ - (τ - η / 2)) 0| ≤ |ℓ ξ - (τ - η / 2)| :=
        abs_le.mpr
          ⟨by linarith [abs_nonneg (ℓ ξ - (τ - η / 2)), le_max_right (ℓ ξ - (τ - η / 2)) 0],
           max_le (le_abs_self _) (abs_nonneg _)⟩
      have htri := abs_add_le (ℓ ξ) (-(τ - η / 2))
      rw [← sub_eq_add_neg, abs_neg] at htri
      linarith [hbd ξ]
  have hexp := weak_duality_expectation hρ μHat hSHat hQ hint_ex (div_nonneg hγ two_pos.le)
    hy_dual hblkZ' hblkz'
  have htr : ((1 / 2 : ℝ) • Z).trace = (1 / 2 : ℝ) * Z.trace := by simp [Matrix.trace_smul]
  rw [htr] at hexp
  have hexp_le : ∫ ξ, max (ℓ ξ - (τ - η / 2)) 0 ∂Q ≤ (η / 2) * β := by linarith
  have hmul := mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr hβ.1.le)
  rw [mul_comm (η / 2) β, inv_mul_cancel_left₀ hβ.1.ne'] at hmul
  linarith

private lemma quadTge_subset_quadSDP {n : ℕ} {ρ β : ℝ} (hρ : 0 < ρ)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (θ : ℝ) (Δ : EuclideanSpace ℝ (Fin n)) {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.IsSymm)
    {τ : ℝ} (hτ : ∀ Q ∈ gelbrichAmbiguitySet (M2 n) ρ μHat SHat,
      Q.real {ξ | τ ≤ quadLoss θ Δ Γ ξ} ≤ β) :
    τ ∈ quadVaRSDP ρ β μHat SHat θ Δ Γ := by
  let G := gelbrichAmbiguitySet (M2 n) ρ μHat SHat
  let ℓ := quadLoss θ Δ Γ
  by_cases hSlater : ∃ ξ₀ : EuclideanSpace ℝ (Fin n), τ < ℓ ξ₀
  · let Xi : Set (EuclideanSpace ℝ (Fin n)) := {ξ | τ ≤ ℓ ξ}
    have hG_ne : G.Nonempty :=
      ⟨multivariateGaussian μHat SHat, gelbrich_mem_gaussian hρ.le _ hSHat⟩
    have hXi_meas : MeasurableSet Xi :=
      (isClosed_Ici.preimage (continuous_quadLoss θ Δ Γ)).measurableSet
    have hsup : sSup ((fun Q ↦ Q.real Xi) '' G) ≤ β :=
      csSup_le (hG_ne.image _) (by rintro _ ⟨Q, hQ, rfl⟩; exact hτ Q hQ)
    obtain ⟨val, hval_mem, hobj⟩ :=
      dualProb_attained_le_beta hρ hβ μHat hSHat hXi_meas hsup
    obtain ⟨γ, z, y₀, y, Y, Z, hγ, hz, hZ, hblkZ, hblkz, hblkY, hXi_ineq, rfl⟩ :=
      mem_probDualSet_iff.mp hval_mem
    have hY : Y.PosSemidef := homogQuad_fst_posSemidef hblkY
    have hY_symm : Y.IsSymm := Matrix.isHermitian_iff_isSymm.mp hY.isHermitian
    let A : Matrix (Fin n) (Fin n) ℝ := -Y
    let a : Fin n → ℝ := -y.ofLp
    let α : ℝ := 1 - y₀
    let B : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • Γ
    let b : Fin n → ℝ := (1 / 2 : ℝ) • Δ.ofLp
    let βq : ℝ := τ + θ
    have hquad_B (x : Fin n → ℝ) :
        Matrix.inhomogQuad B b βq x = τ - ℓ (WithLp.toLp 2 x) := by
      rw [Matrix.inhomogQuad_apply]
      dsimp only [ℓ, B, b, βq]
      rw [quadLoss_apply]
      have h1 : Δ.ofLp ⬝ᵥ x = ⟪Δ, WithLp.toLp 2 x⟫ := by
        simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have h2 : x ⬝ᵥ Γ *ᵥ x = ⟪WithLp.toLp 2 x, Γ.toEuclideanLin (WithLp.toLp 2 x)⟫ := by
        simp only [dotProduct, Matrix.mulVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Matrix.toLpLin_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      simp only [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [h1, h2]; ring
    have hquad_A (x : Fin n → ℝ) :
        Matrix.inhomogQuad A a α x = 1 - (y₀ + 2 * ⟪y, WithLp.toLp 2 x⟫ +
          ⟪WithLp.toLp 2 x, Y.toEuclideanLin (WithLp.toLp 2 x)⟫) := by
      rw [Matrix.inhomogQuad_apply]
      dsimp only [A, a, α]
      have h1 : y.ofLp ⬝ᵥ x = ⟪y, WithLp.toLp 2 x⟫ := by
        simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have h2 : x ⬝ᵥ Y *ᵥ x = ⟪WithLp.toLp 2 x, Y.toEuclideanLin (WithLp.toLp 2 x)⟫ := by
        simp only [dotProduct, Matrix.mulVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Matrix.toLpLin_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      simp only [Matrix.neg_mulVec, dotProduct_neg, neg_dotProduct]
      rw [h1, h2]; ring
    have hSlater_B : ∃ x₀ : Fin n → ℝ, Matrix.inhomogQuad B b βq x₀ < 0 := by
      obtain ⟨ξ₀, hξ₀⟩ := hSlater
      refine ⟨ξ₀.ofLp, ?_⟩
      rw [hquad_B]; linarith
    have himp : ∀ x : Fin n → ℝ,
        Matrix.inhomogQuad B b βq x ≤ 0 → Matrix.inhomogQuad A a α x ≤ 0 := fun x hx ↦ by
      rw [hquad_B] at hx
      rw [hquad_A]
      linarith [hXi_ineq (WithLp.toLp 2 x) (by dsimp [Xi]; linarith)]
    obtain ⟨lam, hlam_nn, hlmi⟩ :=
      (Matrix.sLemma_inhomog_lmi_iff hY_symm.neg (hΓ.smul (1 / 2 : ℝ)) hSlater_B).mp himp
    have hneg_psd : (-(Matrix.homogQuadMatrix A a α -
        lam • Matrix.homogQuadMatrix B b βq)).PosSemidef := by
      simpa only [zero_sub] using Matrix.le_iff.mp hlmi
    have hlam_pos : 0 < lam := hlam_nn.lt_of_ne' fun hlam0 ↦ by
      have hblkY0 : (Matrix.homogQuadMatrix Y y.ofLp (y₀ - 1)).PosSemidef := by
        convert hneg_psd using 1
        ext (i | ⟨⟩) (j | ⟨⟩) <;>
          simp [A, a, α, B, b, βq, hlam0, Matrix.homogQuadMatrix_inl_inl,
            Matrix.homogQuadMatrix_inl_inr, Matrix.homogQuadMatrix_inr_inl,
            Matrix.homogQuadMatrix_inr_inr]
      have hyμ := (homogQuadMatrix_posSemidef_iff.mp hblkY0).2 μHat
      have hlmi_gb := gelbrich_dual_lmi_bound ρ μHat μHat hSHat hSHat hblkZ hblkz
      rw [gelbrichDistSq_self_eq_zero μHat hSHat, sub_zero] at hlmi_gb
      have hYS := Matrix.PosSemidef.trace_mul_nonneg hY hSHat
      nlinarith [mul_nonneg hγ (sq_nonneg ρ), hβ.2]
    let η' : ℝ := lam / 2
    have hη'_pos : 0 < η' := div_pos hlam_pos two_pos
    let s : ℝ := η'⁻¹
    have hs_pos : 0 < s := inv_pos.mpr hη'_pos
    have hs_nn : 0 ≤ s := hs_pos.le
    refine ⟨s * y₀, s * γ, s * z, s, s • y, s • Y, s • Z,
      mul_nonneg hs_nn hγ, mul_nonneg hs_nn hz, hs_nn, hY.smul hs_nn, hZ.smul hs_nn,
      ?_, ?_, ?_, ?_, ?_⟩
    · have htr : (s • Z).trace = s * Z.trace := by simp [Matrix.trace_smul]
      rw [htr]; nlinarith [mul_le_mul_of_nonneg_left hobj hs_nn]
    · convert hblkZ.smul hs_nn using 1
      ext (i | i) (j | j) <;> simp [smul_eq_mul, mul_sub] <;> ring
    · convert hblkz.smul hs_nn using 1
      rw [← Matrix.homogQuadMatrix_smul]; congr 1
      · ext i j; simp; ring
      · ext i; simp [PiLp.add_apply, PiLp.smul_apply]; ring
    · convert hblkY.smul hs_nn using 1
      rw [← Matrix.homogQuadMatrix_smul]; rfl
    · convert hneg_psd.smul hs_nn using 1
      have hs_lam2 : s * (lam / 2) = 1 := inv_mul_cancel₀ hη'_pos.ne'
      have hs_lam : s * lam = 2 := by
        calc s * lam = (s * (lam / 2)) * 2 := by ring
          _ = 2 := by rw [hs_lam2, one_mul]
      ext (i | ⟨⟩) (j | ⟨⟩)
      · dsimp only [A, a, α, B, b, βq]
        simp only [WithLp.ofLp_smul, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
          Matrix.sub_apply, Matrix.homogQuadMatrix_inl_inl, smul_eq_mul, neg_sub, sub_neg_eq_add,
          one_div]
        calc s * Y i j + Γ i j = s * Y i j + (s * (lam / 2)) * Γ i j := by rw [hs_lam2, one_mul]
          _ = s * (lam * (2⁻¹ * Γ i j) + Y i j) := by ring
      · dsimp only [A, a, α, B, b, βq]
        simp only [WithLp.ofLp_smul, Matrix.add_apply, Pi.neg_apply, Matrix.smul_apply,
          Pi.smul_apply, Matrix.sub_apply, Matrix.homogQuadMatrix_inl_inr, smul_eq_mul, neg_sub,
          sub_neg_eq_add, one_div]
        calc s * y i + Δ i = s * y i + (s * (lam / 2)) * Δ i := by rw [hs_lam2, one_mul]
          _ = s * (lam * (2⁻¹ * Δ i) + y i) := by ring
      · dsimp only [A, a, α, B, b, βq]
        simp only [WithLp.ofLp_smul, Matrix.add_apply, Pi.neg_apply, Matrix.smul_apply,
          Pi.smul_apply, Matrix.sub_apply, Matrix.homogQuadMatrix_inr_inl, smul_eq_mul, neg_sub,
          sub_neg_eq_add, one_div]
        calc s * y j + Δ j = s * y j + (s * (lam / 2)) * Δ j := by rw [hs_lam2, one_mul]
          _ = s * (lam * (2⁻¹ * Δ j) + y j) := by ring
      · dsimp only [A, a, α, B, b, βq]
        simp only [WithLp.ofLp_smul, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.homogQuadMatrix_inr_inr, smul_eq_mul, neg_sub]
        calc s * y₀ + (-s + 2 * (τ + θ)) = s * y₀ - s + (s * lam) * (τ + θ) := by
              rw [hs_lam]; ring
          _ = s * (lam * (τ + θ) - (1 - y₀)) := by ring
  · have hle : ∀ ξ : EuclideanSpace ℝ (Fin n), ℓ ξ ≤ τ := fun ξ ↦ by
      by_contra! hlt; exact hSlater ⟨ξ, hlt⟩
    refine ⟨0, 0, 0, 0, 0, 0, 0, le_rfl, le_rfl, le_rfl,
      Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, by simp, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      exact ⟨by ext (i | i) (j | j) <;> simp, fun x ↦ by simp [dotProduct, Matrix.mulVec]⟩
    · exact homogQuadMatrix_posSemidef_iff.mpr
        ⟨(Matrix.isSymm_one.smul 0).sub Matrix.isSymm_zero, fun ξ ↦ by simp⟩
    · exact homogQuadMatrix_posSemidef_iff.mpr ⟨Matrix.isSymm_zero, fun ξ ↦ by simp⟩
    · have h0 : Matrix.homogQuadMatrix (0 : Matrix (Fin n) (Fin n) ℝ)
          ((0 : EuclideanSpace ℝ (Fin n)).ofLp) (0 : ℝ) +
          Matrix.homogQuadMatrix Γ Δ.ofLp (-0 + 2 * (τ + θ)) =
          Matrix.homogQuadMatrix Γ Δ.ofLp (2 * (τ + θ)) := by
        ext (i | ⟨⟩) (j | ⟨⟩) <;> simp
      rw [h0, homogQuadMatrix_posSemidef_iff]
      refine ⟨hΓ, fun ξ ↦ ?_⟩
      have hξ := hle ξ
      dsimp only [ℓ] at hξ; rw [quadLoss_apply] at hξ
      linarith

private lemma quadTge_nonempty {n : ℕ} {ρ β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (μHat : EuclideanSpace ℝ (Fin n)) (SHat : Matrix (Fin n) (Fin n) ℝ)
    (θ : ℝ) (Δ : EuclideanSpace ℝ (Fin n)) (Γ : Matrix (Fin n) (Fin n) ℝ) {M₀ : ℝ}
    (hM₀ : ∀ Q ∈ gelbrichAmbiguitySet (M2 n) ρ μHat SHat,
      rvValueAtRisk Q (1 - β) (quadLoss θ Δ Γ) ≤ M₀) :
    (M₀ + 1) ∈ {τ : ℝ | ∀ Q ∈ gelbrichAmbiguitySet (M2 n) ρ μHat SHat,
      Q.real {ξ | τ ≤ quadLoss θ Δ Γ ξ} ≤ β} := fun Q hQ ↦ by
  let ℓ := quadLoss θ Δ Γ
  have hℓ_meas : Measurable ℓ := (continuous_quadLoss θ Δ Γ).measurable
  have _ := hQ.1.1
  exact (measureReal_mono (show {ξ | M₀ + 1 ≤ ℓ ξ} ⊆ {ξ | M₀ < ℓ ξ} from
    fun ξ (h : M₀ + 1 ≤ ℓ ξ) ↦ by dsimp at h ⊢; linarith)).trans
      ((var_le_iff_real_gt hβ hQ.1 hℓ_meas M₀).mp (hM₀ Q hQ))

/-- **Theorem 9 (`theorem:quad-var`) — Quadratic Gelbrich VaR**:
for `ℓ(ξ) = -θ - ⟪Δ, ξ⟫ - (1 / 2) * ⟪ξ, Γ ξ⟫` with `Γ ∈ S^n` (possibly indefinite),
`β ∈ (0, 1)`, `0 < ρ`, and `SHat ∈ S_+^n`, `sup_{Q ∈ G_ρ(μHat, SHat)} Q-VaR_β(ℓ(ξ))` equals
the tractable semidefinite program in `arxiv.tex:824–835`. -/
theorem quadGelbrichVaR_eq_sInf_sdp {n : ℕ} {ρ β : ℝ} (hρ : 0 < ρ)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (θ : ℝ) (Δ : EuclideanSpace ℝ (Fin n)) {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.IsSymm) :
    sSup ((fun Q ↦ rvValueAtRisk Q (1 - β) (quadLoss θ Δ Γ)) ''
        gelbrichAmbiguitySet (M2 n) ρ μHat SHat) =
      sInf {τ : ℝ | ∃ (y₀ γ z η : ℝ) (y : EuclideanSpace ℝ (Fin n))
        (Y Z : Matrix (Fin n) (Fin n) ℝ),
        0 ≤ γ ∧ 0 ≤ z ∧ 0 ≤ η ∧ Y.PosSemidef ∧ Z.PosSemidef ∧
          y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace ≤ η * β ∧
          (Matrix.fromBlocks (γ • 1 - Y) (γ • CFC.sqrt SHat)
            (γ • CFC.sqrt SHat) Z).PosSemidef ∧
          (Matrix.homogQuadMatrix (γ • 1 - Y) (fun i ↦ (γ • μHat + y) i) z).PosSemidef ∧
          (Matrix.homogQuadMatrix Y y.ofLp y₀).PosSemidef ∧
          (Matrix.homogQuadMatrix Y y.ofLp y₀ +
            Matrix.homogQuadMatrix Γ Δ.ofLp (-η + 2 * (τ + θ))).PosSemidef} := by
  change sSup ((fun Q ↦ rvValueAtRisk Q (1 - β) (quadLoss θ Δ Γ)) ''
      gelbrichAmbiguitySet (M2 n) ρ μHat SHat) =
    sInf (quadVaRSDP ρ β μHat SHat θ Δ Γ)
  let G := gelbrichAmbiguitySet (M2 n) ρ μHat SHat
  let ℓ := quadLoss θ Δ Γ
  have hℓ_meas : Measurable ℓ := (continuous_quadLoss θ Δ Γ).measurable
  obtain ⟨_, M₀, hM₀⟩ := quad_cvar_uniform_upper hρ hβ μHat hSHat θ Δ Γ
  have hG_ne : G.Nonempty := ⟨multivariateGaussian μHat SHat, gelbrich_mem_gaussian hρ.le _ hSHat⟩
  have hTge_eq := gelbrichVaR_eq_sInf_Tge hρ hβ μHat hSHat hℓ_meas
    (fun Q hQ ↦ (hM₀ Q hQ).1.trans (hM₀ Q hQ).2)
  let Tge : Set ℝ := {τ | ∀ Q ∈ G, Q.real {ξ | τ ≤ ℓ ξ} ≤ β}
  let SDP := quadVaRSDP ρ β μHat SHat θ Δ Γ
  have hTge_sub : Tge ⊆ SDP := fun τ hτ ↦
    quadTge_subset_quadSDP hρ hβ μHat hSHat θ Δ hΓ hτ
  have hSDP_bdd : BddBelow SDP := ⟨rvValueAtRisk hG_ne.some (1 - β) ℓ, fun _ hτ ↦
    (hM₀ _ hG_ne.some_mem).1.trans
      (quadSDP_le_cvar hρ.le hβ μHat hSHat θ Δ Γ hτ _ hG_ne.some_mem)⟩
  have hTge_ne : Tge.Nonempty := ⟨M₀ + 1, quadTge_nonempty hβ μHat SHat θ Δ Γ
    (fun Q hQ ↦ (hM₀ Q hQ).1.trans (hM₀ Q hQ).2)⟩
  refine le_antisymm (le_csInf (hTge_ne.mono hTge_sub) fun τ hτ ↦ csSup_le (hG_ne.image _) ?_)
    (hTge_eq ▸ csInf_le_csInf hSDP_bdd hTge_ne hTge_sub)
  rintro _ ⟨Q, hQ, rfl⟩
  exact (hM₀ Q hQ).1.trans (quadSDP_le_cvar hρ.le hβ μHat hSHat θ Δ Γ hτ Q hQ)

/-- **Theorem 10 (`theorem:quad-cvar`) — Quadratic Gelbrich CVaR**:
under the assumptions of Theorem 9 (for any symmetric, possibly indefinite matrix `Γ`), the
worst-case CVaR and worst-case VaR of the quadratic loss
`ℓ(ξ) = -θ - ⟪Δ, ξ⟫ - (1 / 2) * ⟪ξ, Γ ξ⟫` over `G_ρ(μHat, SHat)` coincide
(`arxiv.tex:840–845`). -/
theorem quadGelbrichCVaR_eq_gelbrichVaR {n : ℕ} {ρ β : ℝ} (hρ : 0 < ρ)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (θ : ℝ) (Δ : EuclideanSpace ℝ (Fin n)) {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.IsSymm) :
    sSup ((fun Q ↦ rvExpectedShortfall Q (1 - β) (quadLoss θ Δ Γ)) ''
        gelbrichAmbiguitySet (M2 n) ρ μHat SHat) =
      sSup ((fun Q ↦ rvValueAtRisk Q (1 - β) (quadLoss θ Δ Γ)) ''
        gelbrichAmbiguitySet (M2 n) ρ μHat SHat) := by
  let G := gelbrichAmbiguitySet (M2 n) ρ μHat SHat
  let ℓ := quadLoss θ Δ Γ
  obtain ⟨_, M₀, hM₀⟩ := quad_cvar_uniform_upper hρ hβ μHat hSHat θ Δ Γ
  have hG_ne : G.Nonempty := ⟨multivariateGaussian μHat SHat, gelbrich_mem_gaussian hρ.le _ hSHat⟩
  have hvar_le_cvar :
      sSup ((fun Q ↦ rvValueAtRisk Q (1 - β) ℓ) '' G) ≤
        sSup ((fun Q ↦ rvExpectedShortfall Q (1 - β) ℓ) '' G) :=
    csSup_le (hG_ne.image _) (by
      rintro _ ⟨Q, hQ, rfl⟩
      exact (hM₀ Q hQ).1.trans (le_csSup ⟨M₀, by rintro _ ⟨Q', hQ', rfl⟩; exact (hM₀ Q' hQ').2⟩
        ⟨Q, hQ, rfl⟩))
  refine le_antisymm ?_ hvar_le_cvar
  rw [quadGelbrichVaR_eq_sInf_sdp hρ hβ μHat hSHat θ Δ hΓ]
  change sSup ((fun Q ↦ rvExpectedShortfall Q (1 - β) ℓ) '' G) ≤
    sInf (quadVaRSDP ρ β μHat SHat θ Δ Γ)
  refine le_csInf ⟨M₀ + 1, quadTge_subset_quadSDP hρ hβ μHat hSHat θ Δ hΓ
    (quadTge_nonempty hβ μHat SHat θ Δ Γ (fun Q hQ ↦ (hM₀ Q hQ).1.trans (hM₀ Q hQ).2))⟩ ?_
  intro τ hτ
  exact csSup_le (hG_ne.image _) (by
    rintro _ ⟨Q, hQ, rfl⟩
    exact quadSDP_le_cvar hρ.le hβ μHat hSHat θ Δ Γ hτ Q hQ)

end QuadraticVaRAndCVaR

end Papers.arxiv_2112_09959

end
