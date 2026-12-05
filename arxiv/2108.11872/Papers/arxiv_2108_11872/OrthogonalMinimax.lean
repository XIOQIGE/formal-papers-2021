module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Richards, Edgar Dobriban, Patrick
   Rebeschini, "Comparing Classes of Estimators: When does Gradient Descent Beat Ridge
   Regression in Linear Models?", arXiv:2108.11872, https://arxiv.org/abs/2108.11872. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2108_11872.Setup

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Minimax Optimal Estimation under Orthogonal Designs

Formalization of the orthogonal-design random-effects model, exact single-eigenvalue excess risk
formula, minimax-optimal spectral shrinker grids and minimax excess risk (Section 3, Appendix C.1),
and discrete convexity/concavity of filter grids together with decreasing-stepsize gradient descent
matching the minimax-optimal grid (Appendix A.6).

## Main declarations

- Orthogonal setup: `Papers.arxiv_2108_11872.IsOrthogonalDesign`,
  `Papers.arxiv_2108_11872.orthogonalGaussianModel`,
  `Papers.arxiv_2108_11872.orthoFilterExcessRisk`,
  `Papers.arxiv_2108_11872.excessRisk_of_isOrthogonalDesign`.
- Minimax-optimal grid: `Papers.arxiv_2108_11872.minimaxExcessRisk`,
  `Papers.arxiv_2108_11872.minimaxOptimalFilter`,
  `Papers.arxiv_2108_11872.minimaxOptimalShrinker`,
  `Papers.arxiv_2108_11872.minimaxOptimalGrid`,
  `Papers.arxiv_2108_11872.minimaxOptimalGrid_worstCase_excessRisk`,
  `Papers.arxiv_2108_11872.le_worstCase_excessRisk_of_fin`,
  `Papers.arxiv_2108_11872.minmax_optimal_grid_orthogonal_design`.
- Grid shape and decreasing-stepsize GD:
  `Papers.arxiv_2108_11872.IsDiscreteConvex`,
  `Papers.arxiv_2108_11872.IsDiscreteConcave`,
  `Papers.arxiv_2108_11872.ridgeFilter_isDiscreteConcave`,
  `Papers.arxiv_2108_11872.gdFilter_isDiscreteConvex`,
  `Papers.arxiv_2108_11872.minimaxFilter_isDiscreteConvex`,
  `Papers.arxiv_2108_11872.decreasingGDStepSize`,
  `Papers.arxiv_2108_11872.decreasingGD_matches_minimaxFilter`.

## Source correspondence

- Orthogonal design setup and minimax-optimal estimator class: Section 3 and Appendix C.1.
- Discrete convexity/concavity of spectral filter grids and decreasing-stepsize gradient descent
  schedule: Appendix A.6.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2108_11872

/-! ### Orthogonal Design Setup and Exact Excess Risk Formula -/

section OrthogonalSetup

/-- An orthogonal design with common sample covariance eigenvalue $s \in \mathbb{R}$ requires
square design $n = d$ and empirical covariance $n^{-1} X^{\mathsf{T}} X = s I_d$. -/
def IsOrthogonalDesign {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) (s : ℝ) : Prop :=
  n = d ∧ M.sampleCov = s • 1

theorem isOrthogonalDesign_def {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) (s : ℝ) :
    IsOrthogonalDesign M s ↔ n = d ∧ M.sampleCov = s • 1 := Iff.rfl

@[simp, grind =]
theorem isOrthogonalDesign_iff {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) (s : ℝ) :
    IsOrthogonalDesign M s ↔ n = d ∧ M.sampleCov = s • 1 := Iff.rfl

/-- Concrete Gaussian inhabitant of an orthogonal design model with $n = d$,
$X = \sqrt{d s}\, I_d$, noise level $\sigma = 1$, and signal strength $\psi > 0$. -/
noncomputable def orthogonalGaussianModel (d : ℕ) [NeZero d] (s ψ : ℝ)
    (_ : 0 < s) (hψ : 0 < ψ) :
    LinearRegressionModel d d ((Fin d → ℝ) × (Fin d → ℝ)) :=
  gaussianLinearModel d d (Real.sqrt (d * s) • (1 : Matrix (Fin d) (Fin d) ℝ)) 1 ψ one_pos hψ

/-- `orthogonalGaussianModel d s ψ hs hψ` satisfies `IsOrthogonalDesign _ s`. -/
theorem isOrthogonalDesign_orthogonalGaussianModel (d : ℕ) [NeZero d] (s ψ : ℝ)
    (hs : 0 < s) (hψ : 0 < ψ) :
    IsOrthogonalDesign (orthogonalGaussianModel d s ψ hs hψ) s := by
  refine ⟨rfl, ?_⟩
  rw [LinearRegressionModel.sampleCov_def]
  change ((d : ℝ)⁻¹) • ((Real.sqrt (d * s) • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ *
    (Real.sqrt (d * s) • (1 : Matrix (Fin d) (Fin d) ℝ))) = s • 1
  rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul, smul_smul, mul_assoc ((d : ℝ)⁻¹),
    Real.mul_self_sqrt (by positivity), ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_pos.mpr (NeZero.pos d)).ne', one_mul]

/-- The noise standard deviation of `orthogonalGaussianModel d s ψ hs hψ` is `1`. -/
@[simp, grind =]
theorem orthogonalGaussianModel_σ (d : ℕ) [NeZero d] (s ψ : ℝ)
    (hs : 0 < s) (hψ : 0 < ψ) : (orthogonalGaussianModel d s ψ hs hψ).σ = 1 := rfl

/-- The signal strength of `orthogonalGaussianModel d s ψ hs hψ` is `ψ`. -/
@[simp, grind =]
theorem orthogonalGaussianModel_ψ (d : ℕ) [NeZero d] (s ψ : ℝ)
    (hs : 0 < s) (hψ : 0 < ψ) : (orthogonalGaussianModel d s ψ hs hψ).ψ = ψ := rfl

/-- Single-eigenvalue orthogonal-design excess risk as a function of signal strength $\psi > 0$,
common eigenvalue $s > 0$, and filter value $\varphi = 1 - \Phi(s) s$. -/
def orthoFilterExcessRisk (ψ s φ : ℝ) : ℝ :=
  ((1 + ψ * s) / s) * (φ - (1 + ψ * s)⁻¹) ^ 2

theorem orthoFilterExcessRisk_def (ψ s φ : ℝ) :
    orthoFilterExcessRisk ψ s φ = ((1 + ψ * s) / s) * (φ - (1 + ψ * s)⁻¹) ^ 2 := rfl

@[simp, grind =]
theorem orthoFilterExcessRisk_apply (ψ s φ : ℝ) :
    orthoFilterExcessRisk ψ s φ = ((1 + ψ * s) / s) * (φ - (1 + ψ * s)⁻¹) ^ 2 := rfl

/-- Square-root parameterization of `orthoFilterExcessRisk`. -/
theorem orthoFilterExcessRisk_eq_sqrt {ψ s : ℝ} (hψ : 0 ≤ ψ) (hs : 0 < s) (φ : ℝ) :
    orthoFilterExcessRisk ψ s φ =
      s⁻¹ * (Real.sqrt (1 + ψ * s) * φ - (Real.sqrt (1 + ψ * s))⁻¹) ^ 2 := by
  have hpos : 0 < 1 + ψ * s := by positivity
  have hxpos : 0 < Real.sqrt (1 + ψ * s) := Real.sqrt_pos.mpr hpos
  rw [orthoFilterExcessRisk_apply]; field_simp; rw [Real.sq_sqrt hpos.le]; ring

/-- `orthoFilterExcessRisk ψ s φ` is nonnegative whenever `0 ≤ ψ` and `0 < s`. -/
theorem orthoFilterExcessRisk_nonneg {ψ s : ℝ} (hψ : 0 ≤ ψ) (hs : 0 < s) (φ : ℝ) :
    0 ≤ orthoFilterExcessRisk ψ s φ := by rw [orthoFilterExcessRisk_apply]; positivity

private lemma eigenvalues_of_isOrthogonalDesign {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω) {s : ℝ}
    (hM : IsOrthogonalDesign M s) (i : Fin d) : M.eigenvalues i = s := by
  have hS := M.isHermitian_sampleCov
  have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ M.sampleCov) :=
    fun f => M.sampleCov.finite_real_spectrum.continuousOn f
  have hlin : cfc (fun u : ℝ => u - s) M.sampleCov = 0 := by
    rw [cfc_sub (fun u => u) (fun _ => s) M.sampleCov (hcont _) (hcont _),
      cfc_id' ℝ M.sampleCov hS.isSelfAdjoint, cfc_const s M.sampleCov hS.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one, hM.2, sub_self]
  have hsq : cfc (fun u : ℝ => (u - s) ^ 2) M.sampleCov = 0 := by
    rw [show cfc (fun u : ℝ => (u - s) ^ 2) M.sampleCov =
        cfc (fun u : ℝ => u - s) M.sampleCov * cfc (fun u : ℝ => u - s) M.sampleCov from by
      rw [← cfc_mul _ _ M.sampleCov (hcont _) (hcont _)]
      exact cfc_congr fun u _ => by ring, hlin, mul_zero]
  have htr := hS.trace_cfc (fun u : ℝ => (u - s) ^ 2); rw [hsq, Matrix.trace_zero] at htr
  have htr' : ∑ k, (hS.eigenvalues k - s) ^ 2 = 0 := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using htr.symm
  let e₁ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let e₂ := (Fin.castOrderIso (Fintype.card_fin d)).toEquiv
  rw [← Fintype.sum_equiv e₁ (fun j => (hS.eigenvalues₀ j - s) ^ 2)
    (fun k => (hS.eigenvalues k - s) ^ 2) (fun j => by rw [hS.eigenvalues_apply_equivOfCardEq]),
    Fintype.sum_equiv e₂ (fun j => (hS.eigenvalues₀ j - s) ^ 2)
      (fun j => (M.eigenvalues j - s) ^ 2) (fun _ => rfl)] at htr'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp htr' i (Finset.mem_univ i)))

private lemma rank_of_isOrthogonalDesign {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω) {s : ℝ}
    (hM : IsOrthogonalDesign M s) (hs : 0 < s) : M.sampleCov.rank = d := by
  refine le_antisymm M.rank_le_d ?_
  have hinv : M.sampleCov * (s⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
    rw [hM.2, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hs.ne', one_smul]
  have hr := Matrix.rank_mul_le_left M.sampleCov (s⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))
  rwa [hinv, Matrix.rank_one, Fintype.card_fin] at hr

/-- Exact excess risk of any spectral shrinker $\widehat{\beta}_{\Phi}$ under an orthogonal
design $n = d$, $n^{-1} X^{\mathsf{T}} X = s I_d$ ($s > 0$) with unit noise $\sigma = 1$. -/
theorem excessRisk_of_isOrthogonalDesign {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω) {s : ℝ}
    (hM : IsOrthogonalDesign M s) (hs : 0 < s) (hσ : M.σ = 1) (Φ : ℝ → ℝ) :
    M.excessRisk (M.spectralShrinker Φ) =
      ((1 + M.ψ * s) / s) * (1 - Φ s * s - (1 + M.ψ * s)⁻¹) ^ 2 := by
  obtain ⟨rfl, hcov⟩ := hM; have hM' : IsOrthogonalDesign M s := ⟨rfl, hcov⟩
  rw [M.excessRisk_spectralShrinker Φ]
  have hpos_eig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = s := fun i =>
    eigenvalues_of_isOrthogonalDesign M hM' ⟨i.val, Nat.lt_of_lt_of_le i.isLt M.rank_le_d⟩
  simp_rw [hpos_eig, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    rank_of_isOrthogonalDesign M hM' hs, nsmul_eq_mul]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hψ : 0 < M.ψ := M.hψ
  have hlam : M.optLam = M.ψ⁻¹ := by
    change M.σ ^ 2 * n / (M.ψ * n) = M.ψ⁻¹; rw [hσ, one_pow, one_mul]; field_simp
  rw [hlam]; field_simp; ring

/-- Square-root form of the orthogonal-design excess risk formula. -/
theorem excessRisk_of_isOrthogonalDesign_sqrt {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω) {s : ℝ}
    (hM : IsOrthogonalDesign M s) (hs : 0 < s) (hσ : M.σ = 1) (Φ : ℝ → ℝ) :
    M.excessRisk (M.spectralShrinker Φ) =
      s⁻¹ * (Real.sqrt (1 + M.ψ * s) * (1 - Φ s * s) - (Real.sqrt (1 + M.ψ * s))⁻¹) ^ 2 :=
  (excessRisk_of_isOrthogonalDesign M hM hs hσ Φ).trans
    (orthoFilterExcessRisk_eq_sqrt M.hψ.le hs (1 - Φ s * s))

/-- Orthogonal-design excess risk written directly in terms of `orthoFilterExcessRisk`. -/
theorem excessRisk_of_isOrthogonalDesign_eq_orthoFilterExcessRisk {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω) {s : ℝ}
    (hM : IsOrthogonalDesign M s) (hs : 0 < s) (hσ : M.σ = 1) (Φ : ℝ → ℝ) :
    M.excessRisk (M.spectralShrinker Φ) = orthoFilterExcessRisk M.ψ s (1 - Φ s * s) :=
  excessRisk_of_isOrthogonalDesign M hM hs hσ Φ

end OrthogonalSetup

/-! ### Minimax Optimal Class and Risk for Orthogonal Designs -/

section MinimaxGrid

/-- Minimax excess risk $M(\psi_-, \psi_+, s, k)$ for $k$ spectral shrinkers over
$\psi \in [\psi_-, \psi_+]$ under orthogonal design with common eigenvalue $s > 0$. -/
def minimaxExcessRisk (ψMin ψMax s : ℝ) (k : ℕ) : ℝ :=
  (k ^ 2 * s)⁻¹ * ((Real.sqrt (1 + s * ψMin))⁻¹ - (Real.sqrt (1 + s * ψMax))⁻¹) ^ 2

theorem minimaxExcessRisk_def (ψMin ψMax s : ℝ) (k : ℕ) :
    minimaxExcessRisk ψMin ψMax s k =
      (k ^ 2 * s)⁻¹ * ((Real.sqrt (1 + s * ψMin))⁻¹ - (Real.sqrt (1 + s * ψMax))⁻¹) ^ 2 := rfl

@[simp, grind =]
theorem minimaxExcessRisk_apply (ψMin ψMax s : ℝ) (k : ℕ) :
    minimaxExcessRisk ψMin ψMax s k =
      (k ^ 2 * s)⁻¹ * ((Real.sqrt (1 + s * ψMin))⁻¹ - (Real.sqrt (1 + s * ψMax))⁻¹) ^ 2 := rfl

/-- Minimax-optimal spectral filter value $\phi_{j+1}$ ($j \in \{0, \dots, k - 1\}$) over
$\psi \in [\psi_-, \psi_+]$ at common eigenvalue $s > 0$. -/
def minimaxOptimalFilter (ψMin ψMax s : ℝ) (k j : ℕ) : ℝ :=
  let xMin := Real.sqrt (1 + s * ψMin); let xMax := Real.sqrt (1 + s * ψMax)
  let c := (xMin⁻¹ - xMax⁻¹) / k
  (xMax⁻¹ + ((j : ℝ) + 1 / 2) * c) ^ 2 - c ^ 2 / 4

theorem minimaxOptimalFilter_def (ψMin ψMax s : ℝ) (k j : ℕ) :
    minimaxOptimalFilter ψMin ψMax s k j =
      let xMin := Real.sqrt (1 + s * ψMin); let xMax := Real.sqrt (1 + s * ψMax)
      let c := (xMin⁻¹ - xMax⁻¹) / k
      (xMax⁻¹ + ((j : ℝ) + 1 / 2) * c) ^ 2 - c ^ 2 / 4 := rfl

@[simp, grind =]
theorem minimaxOptimalFilter_apply (ψMin ψMax s : ℝ) (k j : ℕ) :
    minimaxOptimalFilter ψMin ψMax s k j =
      let xMin := Real.sqrt (1 + s * ψMin); let xMax := Real.sqrt (1 + s * ψMax)
      let c := (xMin⁻¹ - xMax⁻¹) / k
      (xMax⁻¹ + ((j : ℝ) + 1 / 2) * c) ^ 2 - c ^ 2 / 4 := rfl

/-- Constant spectral shrinker $\Phi_{j+1}(u) = (1 - \phi_{j+1}) / s$ corresponding to
`minimaxOptimalFilter ψMin ψMax s k j`. -/
def minimaxOptimalShrinker (ψMin ψMax s : ℝ) (k j : ℕ) (_ : ℝ) : ℝ :=
  (1 - minimaxOptimalFilter ψMin ψMax s k j) / s

theorem minimaxOptimalShrinker_def (ψMin ψMax s : ℝ) (k j : ℕ) :
    minimaxOptimalShrinker ψMin ψMax s k j =
      fun _ => (1 - minimaxOptimalFilter ψMin ψMax s k j) / s := rfl

@[simp, grind =]
theorem minimaxOptimalShrinker_apply (ψMin ψMax s : ℝ) (k j : ℕ) (u : ℝ) :
    minimaxOptimalShrinker ψMin ψMax s k j u =
      (1 - minimaxOptimalFilter ψMin ψMax s k j) / s := rfl

/-- Finite minimax-optimal class $\widehat{T}_k$ of `k` constant spectral shrinkers over
$\psi \in [\psi_-, \psi_+]$ for orthogonal designs with eigenvalue `s`. -/
def minimaxOptimalGrid (ψMin ψMax s : ℝ) (k : ℕ) : Finset (ℝ → ℝ) :=
  @Finset.image ℕ (ℝ → ℝ) (Classical.decEq _)
    (minimaxOptimalShrinker ψMin ψMax s k) (Finset.range k)

/-- `minimaxOptimalGrid ψMin ψMax s k` is nonempty whenever `1 ≤ k`. -/
theorem minimaxOptimalGrid_nonempty (ψMin ψMax s : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (minimaxOptimalGrid ψMin ψMax s k).Nonempty :=
  @Finset.Nonempty.image ℕ (ℝ → ℝ) (Classical.decEq _) (Finset.range k)
    (Finset.nonempty_range_iff.mpr (by omega)) _

private lemma minimaxOptimalFilter_eq_mul (ψMin ψMax s : ℝ) (k j : ℕ) :
    let xMin := Real.sqrt (1 + s * ψMin); let xMax := Real.sqrt (1 + s * ψMax)
    let c := (xMin⁻¹ - xMax⁻¹) / k
    minimaxOptimalFilter ψMin ψMax s k j =
      (xMax⁻¹ + (j : ℝ) * c) * (xMax⁻¹ + ((j : ℝ) + 1) * c) := by
  dsimp only [minimaxOptimalFilter]; ring

/-- Worst-case upper bound for the minimax-optimal grid: for every $\psi \in [\psi_-, \psi_+]$,
there exists $j < k$ whose filter achieves orthogonal-design excess risk at most
`minimaxExcessRisk ψMin ψMax s k`. -/
theorem minimaxOptimalGrid_worstCase_excessRisk {ψMin ψMax s : ℝ} {k : ℕ}
    (hs : 0 < s) (hψMin : 0 ≤ ψMin) (hψ : ψMin ≤ ψMax) (hk : 1 ≤ k) :
    ∀ ψ ∈ Set.Icc ψMin ψMax,
      ∃ j < k,
        orthoFilterExcessRisk ψ s (minimaxOptimalFilter ψMin ψMax s k j) ≤
          minimaxExcessRisk ψMin ψMax s k := by
  intro ψ ⟨hψ1, hψ2⟩
  set xMin := Real.sqrt (1 + s * ψMin); set xMax := Real.sqrt (1 + s * ψMax)
  set x := Real.sqrt (1 + s * ψ)
  have hxMin_pos : 0 < xMin := Real.sqrt_pos.mpr (by nlinarith)
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (by nlinarith)
  have hxMax_pos : 0 < xMax := Real.sqrt_pos.mpr (by nlinarith)
  have hinv_le1 : xMax⁻¹ ≤ x⁻¹ := inv_anti₀ hx_pos (Real.sqrt_le_sqrt (by nlinarith))
  have hinv_le2 : x⁻¹ ≤ xMin⁻¹ := inv_anti₀ hxMin_pos (Real.sqrt_le_sqrt (by nlinarith))
  set c := (xMin⁻¹ - xMax⁻¹) / k
  have hc_nonneg : 0 ≤ c :=
    div_nonneg (sub_nonneg.mpr (hinv_le1.trans hinv_le2)) (Nat.cast_nonneg k)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hgrid_end : xMax⁻¹ + (k : ℝ) * c = xMin⁻¹ := by dsimp [c]; field_simp; ring
  have hex_j : ∃ j : ℕ, j < k ∧
      xMax⁻¹ + (j : ℝ) * c ≤ x⁻¹ ∧ x⁻¹ ≤ xMax⁻¹ + ((j : ℝ) + 1) * c := by
    by_cases hc0 : c = 0
    · exact ⟨0, hk, by simpa [hc0] using hinv_le1,
        by have heq : xMin⁻¹ = xMax⁻¹ := by simpa [hc0] using hgrid_end.symm
           simpa [hc0, heq] using hinv_le2⟩
    · have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
      set q := (x⁻¹ - xMax⁻¹) / c
      have hq_nonneg : 0 ≤ q := div_nonneg (sub_nonneg.mpr hinv_le1) hc_pos.le
      have hq_le_k : q ≤ k := (div_le_iff₀ hc_pos).mpr (by linarith)
      by_cases hqk : q = k
      · refine ⟨k - 1, Nat.sub_lt hk one_pos, ?_, ?_⟩
        · have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
          have hq' : x⁻¹ - xMax⁻¹ = (k : ℝ) * c := (div_eq_iff hc_pos.ne').mp hqk
          rw [hk1]; nlinarith
        · have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
            rw [Nat.cast_sub hk, Nat.cast_one]; ring
          rw [hk1, hgrid_end]; exact hinv_le2
      · exact ⟨Nat.floor q, (Nat.floor_lt hq_nonneg).mpr (lt_of_le_of_ne hq_le_k hqk),
          by linarith [(le_div_iff₀ hc_pos).mp (Nat.floor_le hq_nonneg)],
          by linarith [(div_le_iff₀ hc_pos).mp (Nat.lt_floor_add_one q).le]⟩
  obtain ⟨j, hj_lt, hj1, hj2⟩ := hex_j; refine ⟨j, hj_lt, ?_⟩
  rw [orthoFilterExcessRisk_eq_sqrt (le_trans hψMin hψ1) hs,
    minimaxOptimalFilter_eq_mul ψMin ψMax s k j]
  set a := xMax⁻¹ + (j : ℝ) * c; set b := xMax⁻¹ + ((j : ℝ) + 1) * c
  have ha_pos : 0 < a :=
    add_pos_of_pos_of_nonneg (inv_pos.mpr hxMax_pos) (mul_nonneg (Nat.cast_nonneg j) hc_nonneg)
  have hb_pos : 0 < b :=
    add_pos_of_pos_of_nonneg (inv_pos.mpr hxMax_pos) (mul_nonneg (by positivity) hc_nonneg)
  have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
  have hupper : x * (a * b) - x⁻¹ ≤ c := by
    have := mul_le_mul_of_nonneg_right ((le_inv_comm₀ ha_pos hx_pos).mp hj1) hab_pos.le
    rw [show a⁻¹ * (a * b) = b from by field_simp] at this; dsimp [a, b] at *; linarith
  have hlower : -c ≤ x * (a * b) - x⁻¹ := by
    have := mul_le_mul_of_nonneg_right ((inv_le_comm₀ hx_pos hb_pos).mp hj2) hab_pos.le
    rw [show b⁻¹ * (a * b) = a from by field_simp] at this; dsimp [a, b] at *; linarith
  rw [show minimaxExcessRisk ψMin ψMax s k = s⁻¹ * c ^ 2 from by
    rw [minimaxExcessRisk_apply]; dsimp [c, xMin, xMax]; ring, mul_comm ψ s]
  exact mul_le_mul_of_nonneg_left (sq_le_sq' hlower hupper) (inv_nonneg.mpr hs.le)

private lemma abs_clamp_sub_le {a b z y : ℝ} (haz : a ≤ z) (hzb : z ≤ b) :
    |max a (min b y) - z| ≤ |y - z| := by
  rcases lt_or_ge y a with hya | hay
  · rw [min_eq_right (hya.le.trans (haz.trans hzb)), max_eq_left hya.le,
      abs_of_nonpos (sub_nonpos.mpr haz), abs_of_neg (sub_neg.mpr (hya.trans_le haz))]; linarith
  · rcases le_total y b with hyb | hby
    · rw [min_eq_right hyb, max_eq_right hay]
    · rw [min_eq_left hby, max_eq_right (haz.trans hzb), abs_of_nonneg (sub_nonneg.mpr hzb),
        abs_of_nonneg (sub_nonneg.mpr (hzb.trans hby))]; linarith

private lemma telescoping_u_bound {k : ℕ} (hk : 1 ≤ k) (u : Fin k → ℝ) (M : ℝ)
    (hstep : ∀ j : ℕ, (hj : j + 1 < k) → u ⟨j + 1, hj⟩ - u ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ 2 * M) :
    u ⟨k - 1, Nat.sub_lt hk one_pos⟩ - u ⟨0, hk⟩ ≤ 2 * ((k : ℝ) - 1) * M := by
  induction k with
  | zero => omega
  | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        have ih' := ih hm1 (fun i => u ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
        have hlast := hstep (m - 1) (by omega)
        have hid1 : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := by
          ext; simp [Nat.sub_add_cancel hm1]
        have hid2 : (⟨m - 1, Nat.lt_of_succ_lt (by omega : m - 1 + 1 < m + 1)⟩ : Fin (m + 1)) =
            ⟨m - 1, Nat.lt_succ_of_lt (Nat.sub_lt hm1 one_pos)⟩ := rfl
        have hid3 : (⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) one_pos⟩ : Fin (m + 1)) =
            ⟨m, Nat.lt_succ_self m⟩ := by ext; rfl
        rw [hid1, hid2] at hlast; rw [hid3]
        rw [show ((m + 1 : ℕ) : ℝ) - 1 = ((m : ℝ) - 1) + 1 from by push_cast; ring]; linarith

private lemma step_u_le_two_mul_M {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b) (hM : 0 ≤ M)
    (hquad : (b - a) ^ 2 ≤ M ^ 2 * (2 * (b + a))) :
    Real.sqrt (4 * b + M ^ 2) - Real.sqrt (4 * a + M ^ 2) ≤ 2 * M := by
  set u0 := Real.sqrt (4 * a + M ^ 2); set u1 := Real.sqrt (4 * b + M ^ 2)
  have hu0_sq : u0 ^ 2 = 4 * a + M ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg M])
  have hu1_sq : u1 ^ 2 = 4 * b + M ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg M])
  have hM_lt_u0 : M < u0 := by
    have hsq : Real.sqrt (M ^ 2) < u0 := Real.sqrt_lt_sqrt (sq_nonneg M) (by linarith)
    rwa [Real.sqrt_sq hM] at hsq
  have hsum_pos : 0 < (u1 + u0) ^ 2 - 4 * M ^ 2 := by
    have : 2 * M < u1 + u0 := by
      linarith [Real.sqrt_le_sqrt (by linarith : 4 * a + M ^ 2 ≤ 4 * b + M ^ 2)]
    nlinarith
  have hprod_nonpos : ((u1 - u0) ^ 2 - 4 * M ^ 2) * ((u1 + u0) ^ 2 - 4 * M ^ 2) ≤ 0 := by
    have hid : ((u1 - u0) ^ 2 - 4 * M ^ 2) * ((u1 + u0) ^ 2 - 4 * M ^ 2) =
        (u1 ^ 2 - u0 ^ 2) ^ 2 - 8 * M ^ 2 * (u1 ^ 2 + u0 ^ 2 - 2 * M ^ 2) := by ring
    rw [hid, hu1_sq, hu0_sq]
    have h16 : (4 * b + M ^ 2 - (4 * a + M ^ 2)) ^ 2 -
        8 * M ^ 2 * (4 * b + M ^ 2 + (4 * a + M ^ 2) - 2 * M ^ 2) =
        16 * ((b - a) ^ 2 - M ^ 2 * (2 * (b + a))) := by ring
    rw [h16]; linarith
  exact (abs_le_of_sq_le_sq' (by linarith [nonpos_of_mul_nonpos_left hprod_nonpos hsum_pos])
    (by positivity)).2

/-- Minimax lower bound over all `k`-tuples of spectral filters: for any `k ≥ 1` and any
`φ : Fin k → ℝ`, there exists `ψ ∈ Set.Icc ψMin ψMax` such that every filter in the `k`-tuple
incurs orthogonal-design excess risk at least `minimaxExcessRisk ψMin ψMax s k`. -/
theorem le_worstCase_excessRisk_of_fin {ψMin ψMax s : ℝ} {k : ℕ}
    (hs : 0 < s) (hψMin : 0 ≤ ψMin) (hψ : ψMin ≤ ψMax) (hk : 1 ≤ k) (φ : Fin k → ℝ) :
    ∃ ψ ∈ Set.Icc ψMin ψMax,
      minimaxExcessRisk ψMin ψMax s k ≤
        Finset.inf' Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
          fun j => orthoFilterExcessRisk ψ s (φ j) := by
  set xMin := Real.sqrt (1 + s * ψMin); set xMax := Real.sqrt (1 + s * ψMax)
  have hxMin_pos : 0 < xMin := Real.sqrt_pos.mpr (by nlinarith)
  have hxMax_pos : 0 < xMax := Real.sqrt_pos.mpr (by nlinarith)
  have hxMin_le_xMax : xMin ≤ xMax := Real.sqrt_le_sqrt (by nlinarith)
  have hxMin_sq : xMin ^ 2 = 1 + s * ψMin := Real.sq_sqrt (by nlinarith)
  have hxMax_sq : xMax ^ 2 = 1 + s * ψMax := Real.sq_sqrt (by nlinarith)
  have hinv_sq_pos : 0 < xMax⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hxMax_pos)
  have hinv_sq_le : xMax⁻¹ ^ 2 ≤ xMin⁻¹ ^ 2 :=
    sq_le_sq' (by linarith [inv_pos.mpr hxMax_pos, inv_pos.mpr hxMin_pos])
      (inv_anti₀ hxMin_pos hxMin_le_xMax)
  let perm := Tuple.sort φ; let φ' : Fin k → ℝ := φ ∘ perm
  let ψSeq : Fin k → ℝ := fun j => max (xMax⁻¹ ^ 2) (min (xMin⁻¹ ^ 2) (φ' j))
  have hψSeq_mono : Monotone ψSeq := fun i j hij =>
    max_le_max le_rfl (min_le_min le_rfl (Tuple.monotone_sort φ hij))
  have hψSeq_lo : ∀ j, xMax⁻¹ ^ 2 ≤ ψSeq j := fun j => le_max_left _ _
  have hψSeq_hi : ∀ j, ψSeq j ≤ xMin⁻¹ ^ 2 := fun j => max_le hinv_sq_le (min_le_left _ _)
  have hψSeq_pos : ∀ j, 0 < ψSeq j := fun j => lt_of_lt_of_le hinv_sq_pos (hψSeq_lo j)
  have hclamp_risk : ∀ {x : ℝ}, xMin ≤ x → x ≤ xMax → ∀ j : Fin k,
      |x * ψSeq j - x⁻¹| ≤ |x * φ' j - x⁻¹| := by
    intro x hx1 hx2 j; have hx_pos : 0 < x := lt_of_lt_of_le hxMin_pos hx1
    have h1 : xMax⁻¹ ^ 2 ≤ x⁻¹ ^ 2 :=
      sq_le_sq' (by linarith [inv_pos.mpr hxMax_pos, inv_pos.mpr hx_pos]) (inv_anti₀ hx_pos hx2)
    have h2 : x⁻¹ ^ 2 ≤ xMin⁻¹ ^ 2 :=
      sq_le_sq' (by linarith [inv_pos.mpr hx_pos, inv_pos.mpr hxMin_pos])
        (inv_anti₀ hxMin_pos hx1)
    rw [show x * ψSeq j - x⁻¹ = x * (ψSeq j - x⁻¹ ^ 2) from by field_simp,
      show x * φ' j - x⁻¹ = x * (φ' j - x⁻¹ ^ 2) from by field_simp,
      abs_mul, abs_mul, abs_of_pos hx_pos]
    exact mul_le_mul_of_nonneg_left (abs_clamp_sub_le h1 h2) hx_pos.le
  let i0 : Fin k := ⟨0, hk⟩; let iLast : Fin k := ⟨k - 1, Nat.sub_lt hk one_pos⟩
  let tL : ℝ := xMax * ψSeq i0 - xMax⁻¹; let tR : ℝ := xMin⁻¹ - xMin * ψSeq iLast
  let tMid : Fin (k - 1) → ℝ := fun j =>
    (ψSeq ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ -
      ψSeq ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩) /
    Real.sqrt (2 * (ψSeq ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ +
      ψSeq ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩))
  have htL_nonneg : 0 ≤ tL := by
    have : xMax⁻¹ = xMax * xMax⁻¹ ^ 2 := by field_simp
    linarith [mul_le_mul_of_nonneg_left (hψSeq_lo i0) hxMax_pos.le]
  have htR_nonneg : 0 ≤ tR := by
    have : xMin⁻¹ = xMin * xMin⁻¹ ^ 2 := by field_simp
    linarith [mul_le_mul_of_nonneg_left (hψSeq_hi iLast) hxMin_pos.le]
  have hne : ∀ h2 : 2 ≤ k, (Finset.univ : Finset (Fin (k - 1))).Nonempty := fun h2 =>
    ⟨⟨0, Nat.sub_pos_of_lt h2⟩, Finset.mem_univ _⟩
  let M : ℝ :=
    max tL (max (if h2 : 2 ≤ k then Finset.sup' Finset.univ (hne h2) tMid else 0) tR)
  have hM_nonneg : 0 ≤ M := htL_nonneg.trans (le_max_left _ _)
  have htL_le_M : tL ≤ M := le_max_left _ _
  have htR_le_M : tR ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hmin_le_M : (xMin⁻¹ - xMax⁻¹) / k ≤ M := by
    let u : Fin k → ℝ := fun j => Real.sqrt (4 * ψSeq j + M ^ 2)
    have hu0 : u i0 ≤ 2 / xMax + M := by
      have hsq : (u i0) ^ 2 ≤ (2 / xMax + M) ^ 2 := by
        rw [Real.sq_sqrt (by linarith [hψSeq_pos i0, sq_nonneg M])]
        have hdiv : ψSeq i0 ≤ (xMax⁻¹ + M) / xMax := (le_div_iff₀ hxMax_pos).mpr (by linarith)
        rw [show (xMax⁻¹ + M) / xMax = xMax⁻¹ ^ 2 + M / xMax from by field_simp] at hdiv
        rw [show (2 / xMax + M) ^ 2 = 4 * (xMax⁻¹ ^ 2 + M / xMax) + M ^ 2 from by
          field_simp; ring]
        linarith
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have huLast : 2 / xMin - M ≤ u iLast := by
      by_cases hneg : 2 / xMin - M ≤ 0
      · exact hneg.trans (Real.sqrt_nonneg _)
      · have hsq : (2 / xMin - M) ^ 2 ≤ (u iLast) ^ 2 := by
          rw [Real.sq_sqrt (by linarith [hψSeq_pos iLast, sq_nonneg M])]
          have hdiv : (xMin⁻¹ - M) / xMin ≤ ψSeq iLast :=
            (div_le_iff₀ hxMin_pos).mpr (by linarith)
          rw [show (xMin⁻¹ - M) / xMin = xMin⁻¹ ^ 2 - M / xMin from by field_simp] at hdiv
          rw [show (2 / xMin - M) ^ 2 = 4 * (xMin⁻¹ ^ 2 - M / xMin) + M ^ 2 from by
            field_simp; ring]
          linarith
        exact (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _)).2
    have hstep : ∀ j : ℕ, (hj : j + 1 < k) →
        u ⟨j + 1, hj⟩ - u ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ 2 * M := by
      intro j hj; have h2 : 2 ≤ k := by omega
      let j0 : Fin k := ⟨j, Nat.lt_of_succ_lt hj⟩; let j1 : Fin k := ⟨j + 1, hj⟩
      let jm : Fin (k - 1) := ⟨j, Nat.lt_sub_of_add_lt hj⟩
      have hab : ψSeq j0 ≤ ψSeq j1 := hψSeq_mono (Fin.mk_le_mk.mpr (Nat.le_succ j))
      have htMid_le : tMid jm ≤ M := by
        have hif : (if h : 2 ≤ k then Finset.sup' Finset.univ (hne h) tMid else 0) ≤ M :=
          (le_max_left _ _).trans (le_max_right _ _)
        simp only [h2, ↓reduceDIte] at hif
        exact (Finset.le_sup' tMid (Finset.mem_univ jm)).trans hif
      have hsum_pos : 0 < 2 * (ψSeq j1 + ψSeq j0) := by linarith [hψSeq_pos j0, hψSeq_pos j1]
      have hmul := (div_le_iff₀ (Real.sqrt_pos.mpr hsum_pos)).mp htMid_le
      have hsq : (ψSeq j1 - ψSeq j0) ^ 2 ≤ M ^ 2 * (2 * (ψSeq j1 + ψSeq j0)) :=
        (pow_le_pow_left₀ (sub_nonneg.mpr hab) hmul 2).trans_eq
          (by rw [mul_pow, Real.sq_sqrt hsum_pos.le])
      exact step_u_le_two_mul_M (hψSeq_pos j0) hab hM_nonneg hsq
    have htel := telescoping_u_bound hk u M hstep
    rw [div_le_iff₀ (Nat.cast_pos.mpr hk)]
    have hcomb : 2 / xMin - M ≤ 2 / xMax + M + 2 * ((k : ℝ) - 1) * M := by linarith
    have hid1 : 2 / xMax + M + 2 * ((k : ℝ) - 1) * M = 2 / xMax + 2 * (M * k) - M := by ring
    have hid2 : 2 / xMin - 2 / xMax = 2 * (xMin⁻¹ - xMax⁻¹) := by ring
    linarith
  have hM_sq_ge : minimaxExcessRisk ψMin ψMax s k ≤ s⁻¹ * M ^ 2 := by
    rw [minimaxExcessRisk_apply, show (k ^ 2 * s)⁻¹ * (xMin⁻¹ - xMax⁻¹) ^ 2 =
      s⁻¹ * ((xMin⁻¹ - xMax⁻¹) / k) ^ 2 from by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr
      (inv_anti₀ hxMin_pos hxMin_le_xMax)) (Nat.cast_nonneg k)) hmin_le_M 2)
      (inv_nonneg.mpr hs.le)
  have hfrom_x : ∀ {x : ℝ}, xMin ≤ x → x ≤ xMax →
      (∀ j : Fin k, M ≤ |x * ψSeq j - x⁻¹|) →
      ∃ ψ ∈ Set.Icc ψMin ψMax,
        minimaxExcessRisk ψMin ψMax s k ≤
          Finset.inf' Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
            fun i => orthoFilterExcessRisk ψ s (φ i) := by
    intro x hx1 hx2 hM_le; have hx_pos : 0 < x := lt_of_lt_of_le hxMin_pos hx1
    set ψ := (x ^ 2 - 1) / s
    have hψ_mem : ψ ∈ Set.Icc ψMin ψMax := by
      have hsq1 : xMin ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith) hx1
      have hsq2 : x ^ 2 ≤ xMax ^ 2 := sq_le_sq' (by linarith) hx2
      rw [hxMin_sq] at hsq1; rw [hxMax_sq] at hsq2
      exact ⟨(le_div_iff₀ hs).mpr (by linarith), (div_le_iff₀ hs).mpr (by linarith)⟩
    refine ⟨ψ, hψ_mem, Finset.le_inf' _ _ fun i _ => ?_⟩
    rw [orthoFilterExcessRisk_eq_sqrt (hψMin.trans hψ_mem.1) hs,
      show Real.sqrt (1 + ψ * s) = x from by
        rw [show 1 + ψ * s = x ^ 2 from by dsimp [ψ]; field_simp; ring, Real.sqrt_sq hx_pos.le]]
    obtain ⟨j, hj⟩ := perm.surjective i; rw [show φ i = φ' j from by dsimp [φ']; rw [hj]]
    have hsq_le : M ^ 2 ≤ (x * φ' j - x⁻¹) ^ 2 := by
      rw [← sq_abs (x * φ' j - x⁻¹)]
      exact pow_le_pow_left₀ hM_nonneg ((hM_le j).trans (hclamp_risk hx1 hx2 j)) 2
    exact hM_sq_ge.trans (mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr hs.le))
  rcases le_total
      (max (if h2 : 2 ≤ k then Finset.sup' Finset.univ (hne h2) tMid else 0) tR) tL with hML | hML
  · have hM_eq : M = tL := max_eq_left hML
    refine hfrom_x hxMin_le_xMax le_rfl fun j => ?_
    have hij : i0 ≤ j := Fin.mk_le_mk.mpr (Nat.zero_le j.1)
    exact (by linarith [mul_le_mul_of_nonneg_left (hψSeq_mono hij) hxMax_pos.le] :
      M ≤ xMax * ψSeq j - xMax⁻¹).trans (le_abs_self _)
  · have hM_max : M = max (if h2 : 2 ≤ k then Finset.sup' Finset.univ (hne h2) tMid else 0) tR :=
      max_eq_right hML
    rcases le_total
        (if h2 : 2 ≤ k then Finset.sup' Finset.univ (hne h2) tMid else 0) tR with hMR | hMR
    · have hM_eq : M = tR := hM_max.trans (max_eq_right hMR)
      refine hfrom_x le_rfl hxMin_le_xMax fun j => ?_
      have hij : j ≤ iLast := Fin.mk_le_mk.mpr (Nat.le_pred_of_lt j.isLt)
      rw [abs_sub_comm]
      exact (by linarith [mul_le_mul_of_nonneg_left (hψSeq_mono hij) hxMin_pos.le] :
        M ≤ xMin⁻¹ - xMin * ψSeq j).trans (le_abs_self _)
    · have hM_mid_if : M = if h2 : 2 ≤ k then Finset.sup' Finset.univ (hne h2) tMid else 0 :=
        hM_max.trans (max_eq_left hMR)
      by_cases h2 : 2 ≤ k
      · obtain ⟨m, _, hm_eq⟩ := Finset.exists_mem_eq_sup' (hne h2) tMid
        have hM_eq_m : M = tMid m := (by simpa [h2] using hM_mid_if : M = _).trans hm_eq
        let m0 : Fin k := ⟨m.1, Nat.lt_of_lt_of_le m.2 (Nat.sub_le k 1)⟩
        let m1 : Fin k := ⟨m.1 + 1, Nat.add_lt_of_lt_sub m.2⟩
        set a := ψSeq m0; set b := ψSeq m1
        have ha_pos : 0 < a := hψSeq_pos m0; have hb_pos : 0 < b := hψSeq_pos m1
        have hab : a ≤ b := hψSeq_mono (Fin.mk_le_mk.mpr (Nat.le_succ m.1))
        set x := Real.sqrt (2 / (a + b))
        have hx_pos : 0 < x := Real.sqrt_pos.mpr (by positivity)
        have hx_sq : x ^ 2 = 2 / (a + b) := Real.sq_sqrt (by positivity)
        have hx_ge : xMin ≤ x := by
          have hle : xMin ^ 2 ≤ 2 / (a + b) := by
            rw [le_div_iff₀ (by positivity)]
            have h3 : xMin ^ 2 * xMin⁻¹ ^ 2 = 1 := by field_simp
            nlinarith [hψSeq_hi m0, hψSeq_hi m1]
          exact (abs_le_of_sq_le_sq' (hx_sq ▸ hle) hx_pos.le).2
        have hx_le : x ≤ xMax := by
          have hle : 2 / (a + b) ≤ xMax ^ 2 := by
            rw [div_le_iff₀ (by positivity)]
            have h3 : xMax ^ 2 * xMax⁻¹ ^ 2 = 1 := by field_simp
            nlinarith [hψSeq_lo m0, hψSeq_lo m1]
          exact (abs_le_of_sq_le_sq' (hx_sq ▸ hle) hxMax_pos.le).2
        have hxa : x⁻¹ - x * a = M := by
          have hprod : (a + b) * x = Real.sqrt (2 * (b + a)) := by
            rw [← Real.sqrt_sq (by linarith : 0 ≤ a + b), ← Real.sqrt_mul (by positivity)]
            congr 1; field_simp; ring
          have hdiv : x⁻¹ - x * a = (b - a) / Real.sqrt (2 * (b + a)) := by
            rw [← hprod, eq_div_iff (mul_ne_zero (by linarith) hx_pos.ne')]
            calc (x⁻¹ - x * a) * ((a + b) * x) = (1 - x ^ 2 * a) * (a + b) := by field_simp
              _ = b - a := by rw [hx_sq]; field_simp; ring
          exact hdiv.trans hM_eq_m.symm
        have hxb : x * b - x⁻¹ = M := by
          have hid : x * (a + b) = 2 * x⁻¹ := by
            have h2' : x ^ 2 * (a + b) = 2 := by rw [hx_sq]; field_simp
            calc x * (a + b) = x⁻¹ * (x ^ 2 * (a + b)) := by field_simp
              _ = 2 * x⁻¹ := by rw [h2']; ring
          linarith
        refine hfrom_x hx_ge hx_le fun j => ?_
        rcases le_or_gt j.1 m.1 with hjm | hmj
        · have hij : j ≤ m0 := Fin.mk_le_mk.mpr hjm; rw [abs_sub_comm]
          exact (by linarith [mul_le_mul_of_nonneg_left (hψSeq_mono hij) hx_pos.le] :
            M ≤ x⁻¹ - x * ψSeq j).trans (le_abs_self _)
        · have hij : m1 ≤ j := Fin.mk_le_mk.mpr hmj
          exact (by linarith [mul_le_mul_of_nonneg_left (hψSeq_mono hij) hx_pos.le] :
            M ≤ x * ψSeq j - x⁻¹).trans (le_abs_self _)
      · have hM0 : M = 0 := by simpa [h2] using hM_mid_if
        exact hfrom_x hxMin_le_xMax le_rfl fun j => by rw [hM0]; exact abs_nonneg _

/-- Full minimax-optimal class theorem under orthogonal design for `orthogonalGaussianModel`:
the worst-case best-in-class excess risk of `minimaxOptimalGrid ψMin ψMax s k` equals
`minimaxExcessRisk ψMin ψMax s k`, and no `k`-element class of spectral shrinkers achieves a
smaller worst-case excess risk over `ψ ∈ Set.Icc ψMin ψMax`. -/
theorem minmax_optimal_grid_orthogonal_design (d : ℕ) [NeZero d] {ψMin ψMax s : ℝ} {k : ℕ}
    (hs : 0 < s) (hψMin : 0 < ψMin) (hψ : ψMin ≤ ψMax) (hk : 1 ≤ k) :
    (∀ ψ, (hψmem : ψ ∈ Set.Icc ψMin ψMax) →
      (orthogonalGaussianModel d s ψ hs (lt_of_lt_of_le hψMin hψmem.1)).classExcessRisk
        (minimaxOptimalGrid ψMin ψMax s k) ≤ minimaxExcessRisk ψMin ψMax s k) ∧
    (∀ C : Finset (ℝ → ℝ), C.Nonempty → C.card ≤ k →
      ∃ ψ, ∃ hψmem : ψ ∈ Set.Icc ψMin ψMax,
        minimaxExcessRisk ψMin ψMax s k ≤
          (orthogonalGaussianModel d s ψ hs
            (lt_of_lt_of_le hψMin hψmem.1)).classExcessRisk C) := by
  classical
  refine ⟨fun ψ hψmem => ?_, fun C hCne hCcard => ?_⟩
  · set M := orthogonalGaussianModel d s ψ hs (lt_of_lt_of_le hψMin hψmem.1)
    have hM := isOrthogonalDesign_orthogonalGaussianModel d s ψ hs (lt_of_lt_of_le hψMin hψmem.1)
    obtain ⟨j, hj, hle⟩ := minimaxOptimalGrid_worstCase_excessRisk hs hψMin.le hψ hk ψ hψmem
    have hmem : minimaxOptimalShrinker ψMin ψMax s k j ∈ minimaxOptimalGrid ψMin ψMax s k :=
      Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    rw [M.classExcessRisk_eq_min' _ (minimaxOptimalGrid_nonempty ψMin ψMax s hk)]
    refine (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)).trans ?_
    rw [excessRisk_of_isOrthogonalDesign_eq_orthoFilterExcessRisk M hM hs rfl]
    have hψM : M.ψ = ψ := rfl
    rw [hψM, minimaxOptimalShrinker_apply, show 1 - (1 - minimaxOptimalFilter ψMin ψMax s k j) /
      s * s = minimaxOptimalFilter ψMin ψMax s k j from by field_simp; ring]
    exact hle
  · have hm_pos : 1 ≤ C.card := Finset.Nonempty.card_pos hCne
    let e := C.equivFin; let φ : Fin C.card → ℝ := fun i => 1 - (e.symm i).1 s * s
    obtain ⟨ψ, hψmem, hle⟩ := le_worstCase_excessRisk_of_fin hs hψMin.le hψ hm_pos φ
    refine ⟨ψ, hψmem, ?_⟩
    set M := orthogonalGaussianModel d s ψ hs (lt_of_lt_of_le hψMin hψmem.1)
    have hM := isOrthogonalDesign_orthogonalGaussianModel d s ψ hs (lt_of_lt_of_le hψMin hψmem.1)
    have hmmx_le : minimaxExcessRisk ψMin ψMax s k ≤ minimaxExcessRisk ψMin ψMax s C.card := by
      rw [minimaxExcessRisk_apply, minimaxExcessRisk_apply]
      have hcard_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hm_pos
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcard_pos.le
          (Nat.cast_le.mpr hCcard) 2) hs.le)) (sq_nonneg _)
    refine hmmx_le.trans (hle.trans ?_); rw [M.le_classExcessRisk_iff C hCne]; intro Φ hΦ
    have hinf_le := Finset.inf'_le (fun j => orthoFilterExcessRisk ψ s (φ j))
      (Finset.mem_univ (e ⟨Φ, hΦ⟩))
    have heq : orthoFilterExcessRisk ψ s (φ (e ⟨Φ, hΦ⟩)) =
        M.excessRisk (M.spectralShrinker Φ) := by
      rw [excessRisk_of_isOrthogonalDesign_eq_orthoFilterExcessRisk M hM hs rfl]
      have hψM : M.ψ = ψ := rfl; rw [hψM]; simp only [φ, Equiv.symm_apply_apply]
    exact hinf_le.trans_eq heq

end MinimaxGrid

/-! ### Discrete Convexity, Concavity, and Decreasing-Stepsize GD Equivalence -/

section GridShapeAndDecreasingGD

/-- Discrete convexity of a sequence `f : ℕ → ℝ` on indices `{0, ..., k - 1}`:
$2 f(j + 1) \le f(j) + f(j + 2)$ for all $j + 2 < k$. -/
def IsDiscreteConvex (f : ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ j, j + 2 < k → 2 * f (j + 1) ≤ f j + f (j + 2)

/-- Discrete concavity of a sequence `f : ℕ → ℝ` on indices `{0, ..., k - 1}`:
$f(j) + f(j + 2) \le 2 f(j + 1)$ for all $j + 2 < k$. -/
def IsDiscreteConcave (f : ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ j, j + 2 < k → f j + f (j + 2) ≤ 2 * f (j + 1)

/-- Uniform-grid ridge filters $\phi_{j+1} = \frac{(j+1)/k}{(j+1)/k + s}$ are discretely
concave in the grid index `j` for any $s > 0$. -/
theorem ridgeFilter_isDiscreteConcave {s : ℝ} (hs : 0 < s) (k : ℕ) :
    IsDiscreteConcave
      (fun j : ℕ => (((j + 1 : ℕ) : ℝ) / k) / (((j + 1 : ℕ) : ℝ) / k + s)) k := by
  intro j _
  have h0 : 0 < (((j + 1 : ℕ) : ℝ) / k) + s := by positivity
  have h1 : 0 < (((j + 1 + 1 : ℕ) : ℝ) / k) + s := by positivity
  have h2 : 0 < (((j + 2 + 1 : ℕ) : ℝ) / k) + s := by positivity
  rw [← sub_nonneg]
  have hid : 2 * ((((j + 1 + 1 : ℕ) : ℝ) / k) / (((j + 1 + 1 : ℕ) : ℝ) / k + s)) -
      ((((j + 1 : ℕ) : ℝ) / k) / (((j + 1 : ℕ) : ℝ) / k + s) +
       (((j + 2 + 1 : ℕ) : ℝ) / k) / (((j + 2 + 1 : ℕ) : ℝ) / k + s)) =
      2 * s * (1 / (k : ℝ)) ^ 2 /
        (((((j + 1 : ℕ) : ℝ) / k) + s) * ((((j + 1 + 1 : ℕ) : ℝ) / k) + s) *
         ((((j + 2 + 1 : ℕ) : ℝ) / k) + s)) := by
    push_cast; rcases eq_or_ne (k : ℝ) 0 with hk0 | hk0 <;> [simp [hk0]; (field_simp; ring)]
  rw [hid]; positivity

/-- Fixed-stepsize gradient descent filters $\phi_{j+1} = 1 - s \Phi_{\eta, j+1}(s) =
(1 - \eta s)^{j+1}$ are discretely convex in the iteration index `j` whenever $\eta s \le 1$. -/
theorem gdFilter_isDiscreteConvex {η s : ℝ} (hηs : η * s ≤ 1) (k : ℕ) :
    IsDiscreteConvex (fun j : ℕ => 1 - gdShrinker η (j + 1) s * s) k := by
  intro j _; simp_rw [mul_comm (gdShrinker η _ s) s, one_sub_mul_gdShrinker]; set r := 1 - η * s
  have hid : r ^ (j + 1) + r ^ (j + 2 + 1) - 2 * r ^ (j + 1 + 1) =
      r ^ (j + 1) * (r - 1) ^ 2 := by ring
  linarith [mul_nonneg (pow_nonneg (sub_nonneg.mpr hηs) (j + 1)) (sq_nonneg (r - 1))]

/-- Sorted gradient descent filters $\phi_{j+1} = b_0 / b^{j+1}$ are discretely convex in `j` for
any $b_0 \ge 0$ and $b > 0$. -/
theorem gdFilter_sorted_isDiscreteConvex {b₀ b : ℝ} (hb₀ : 0 ≤ b₀) (hb : 0 < b) (k : ℕ) :
    IsDiscreteConvex (fun j : ℕ => b₀ / b ^ (j + 1)) k := by
  intro j _
  have hid : b₀ / b ^ (j + 1) + b₀ / b ^ (j + 2 + 1) - 2 * (b₀ / b ^ (j + 1 + 1)) =
      b₀ * (b - 1) ^ 2 / b ^ (j + 3) := by field_simp; ring
  linarith [show 0 ≤ b₀ * (b - 1) ^ 2 / b ^ (j + 3) from by positivity]

/-- Minimax-optimal orthogonal-design filters `minimaxOptimalFilter ψMin ψMax s k` are discretely
convex in the grid index `j` for all parameters. -/
theorem minimaxFilter_isDiscreteConvex (ψMin ψMax s : ℝ) (k : ℕ) :
    IsDiscreteConvex (minimaxOptimalFilter ψMin ψMax s k) k := by
  intro j _; simp only [minimaxOptimalFilter_apply]
  set xMin := Real.sqrt (1 + s * ψMin); set xMax := Real.sqrt (1 + s * ψMax)
  set c := (xMin⁻¹ - xMax⁻¹) / k
  have hid : ((xMax⁻¹ + ((j : ℝ) + 1 / 2) * c) ^ 2 - c ^ 2 / 4) +
      ((xMax⁻¹ + (((j + 2 : ℕ) : ℝ) + 1 / 2) * c) ^ 2 - c ^ 2 / 4) -
      2 * ((xMax⁻¹ + (((j + 1 : ℕ) : ℝ) + 1 / 2) * c) ^ 2 - c ^ 2 / 4) = 2 * c ^ 2 := by
    push_cast; ring
  linarith [sq_nonneg c]

/-- Decreasing learning rate schedule
$$\eta_j = \frac{2 c}{s \left(x_+^{-1} + (j + 1) c\right)}$$
matching the minimax-optimal orthogonal-design filter grid. -/
def decreasingGDStepSize (ψMin ψMax s : ℝ) (k j : ℕ) : ℝ :=
  let xMin := Real.sqrt (1 + s * ψMin); let xMax := Real.sqrt (1 + s * ψMax)
  let c := (xMin⁻¹ - xMax⁻¹) / k
  (2 * c) / (s * (xMax⁻¹ + ((j : ℝ) + 1) * c))

private lemma decreasingGD_step_aux {xMin xMax s : ℝ} {k j : ℕ}
    (hs : 0 < s) (hxMin : 0 < xMin) (hxMax : 0 < xMax) (hle : xMin ≤ xMax) (hj1 : 1 ≤ j) :
    let c := (xMin⁻¹ - xMax⁻¹) / k
    let η := (2 * c) / (s * (xMax⁻¹ + ((j : ℝ) + 1) * c))
    0 ≤ η ∧ η * s < 1 ∧
      (xMax⁻¹ + (j : ℝ) * c) * (xMax⁻¹ + ((j : ℝ) + 1) * c) =
        ((xMax⁻¹ + ((j - 1 : ℕ) : ℝ) * c) * (xMax⁻¹ + (((j - 1 : ℕ) : ℝ) + 1) * c)) /
          (1 - η * s) := by
  intro c η
  have hc_nonneg : 0 ≤ c :=
    div_nonneg (sub_nonneg.mpr (inv_anti₀ hxMin hle)) (Nat.cast_nonneg k)
  have hj_ge : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj1
  have hden_pos : 0 < xMax⁻¹ + ((j : ℝ) + 1) * c :=
    add_pos_of_pos_of_nonneg (inv_pos.mpr hxMax) (mul_nonneg (by linarith) hc_nonneg)
  have hηs_lt : η * s < 1 := by
    have h1 : η * s = (2 * c) / (xMax⁻¹ + ((j : ℝ) + 1) * c) := by dsimp [η]; field_simp
    rw [h1, div_lt_one hden_pos]; nlinarith [inv_pos.mpr hxMax]
  refine ⟨div_nonneg (mul_nonneg zero_le_two hc_nonneg) (mul_pos hs hden_pos).le, hηs_lt, ?_⟩
  have hj_sub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
  have ha0_pos : 0 < xMax⁻¹ + ((j : ℝ) - 1) * c :=
    add_pos_of_pos_of_nonneg (inv_pos.mpr hxMax) (mul_nonneg (sub_nonneg.mpr hj_ge) hc_nonneg)
  have h1m : 1 - η * s = (xMax⁻¹ + ((j : ℝ) - 1) * c) / (xMax⁻¹ + ((j : ℝ) + 1) * c) := by
    dsimp [η]; field_simp; ring
  rw [hj_sub, h1m, show (j : ℝ) - 1 + 1 = (j : ℝ) from by ring]; field_simp

/-- Gradient descent with decreasing stepsize `decreasingGDStepSize ψMin ψMax s k j` satisfies
$0 \le \eta_j < 1 / s$ and reproduces the minimax-optimal filter recursion
$\phi_{j+1} = \phi_j / (1 - \eta_j s)$ for all $j \ge 1$. -/
theorem decreasingGD_matches_minimaxFilter {ψMin ψMax s : ℝ} {k j : ℕ}
    (hs : 0 < s) (hψMin : 0 ≤ ψMin) (hψ : ψMin ≤ ψMax) (hj1 : 1 ≤ j) :
    let η := decreasingGDStepSize ψMin ψMax s k j
    0 ≤ η ∧ η * s < 1 ∧
      minimaxOptimalFilter ψMin ψMax s k j =
        minimaxOptimalFilter ψMin ψMax s k (j - 1) / (1 - η * s) := by
  have hxMin : 0 < Real.sqrt (1 + s * ψMin) := Real.sqrt_pos.mpr (by nlinarith)
  have hxMax : 0 < Real.sqrt (1 + s * ψMax) := Real.sqrt_pos.mpr (by nlinarith)
  simpa only [decreasingGDStepSize, minimaxOptimalFilter_eq_mul] using
    decreasingGD_step_aux hs hxMin hxMax (Real.sqrt_le_sqrt (by nlinarith)) hj1

end GridShapeAndDecreasingGD

end Papers.arxiv_2108_11872
