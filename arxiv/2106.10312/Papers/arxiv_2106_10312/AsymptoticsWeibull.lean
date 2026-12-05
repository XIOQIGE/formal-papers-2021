module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suchandan Kayal, N. Balakrishnan, "Weighted
   fractional generalized cumulative past entropy and its properties", arXiv:2106.10312 (v2),
   https://arxiv.org/abs/2106.10312. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2106_10312.Basic
public import «Papers».arxiv_2106_10312.Empirical
public import PaperLib.InformationTheory.Entropy.CumulativePast.Empirical
public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gamma.Pi
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Weibull/Rayleigh Empirical WFGCPE Asymptotic Normality (Theorem 3.2)

Formalization of Theorem 3.2 and Formalization note 10 of *Weighted Fractional Generalized
Cumulative Past Entropy and Its Properties* (`arXiv:2106.10312v2`, `manuscript.tex:742-748`):
- **Theorem 3.2 (`theorem_3_2_weibull_clt`, `theorem_3_2_weibull_mean_eq`,
  `theorem_3_2_weibull_var_eq`, `theorem_3_2_weibull_clt_empirical`)**: for i.i.d. observations
  from the Weibull/Rayleigh density `k(x) = 2 λ x exp(-λ x²)` (`x > 0`, `λ > 0`), weight
  `ψ(x) = x`, and ALL `1 / 2 ≤ γ` (including the critical boundary `γ = 1 / 2`, where
  `σ_N² ≍ (ln N) / N` makes the Lyapunov ratio `O((ln N)^{-3/2}) → 0`),
  `(CPE_γ^x(K̂_{n+2}) - E_n) / √V_n → 𝒩(0, 1)` in distribution.
- **Formalization note 10 (`theorem_3_2_lyapunov_ratio_fails_lt_half`,
  `theorem_3_2_weibull_clt_false_lt_half`, `theorem_3_2_weibull_clt_counterexample`)**: for
  `0 < γ < 1 / 2`, the top spacing (`l = N - 1`, `N = n + 2`) variance share is bounded below by
  a positive constant independent of `n`, so at `t = 1` the characteristic function modulus
  satisfies `|φ_n(1)|² ≥ exp(c - 1) / (1 + c) > exp(-1) = |φ_{𝒩(0,1)}(1)|²`, directly refuting
  convergence in distribution to `𝒩(0, 1)`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2106.10312v2`),
Example 3.2 (`manuscript.tex:719-728`) and Theorem 3.2 (`manuscript.tex:742-748`).

## Formalization notes

- **Formalization note 10 (`manuscript.tex:743`)**: Theorem 3.2 is stated for all `γ > 0`, whereas
  convergence in distribution to `𝒩(0, 1)` holds for `1 / 2 ≤ γ` (`theorem_3_2_weibull_clt`) and
  fails for `0 < γ < 1 / 2` (`theorem_3_2_weibull_clt_false_lt_half` and
  `theorem_3_2_weibull_clt_counterexample` at `λ = 1, γ = 1 / 4`).
-/

public section

noncomputable section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal Topology

namespace Papers.arxiv_2106_10312

/-! ### 1. Exact Weibull/Rayleigh Empirical Mean and Variance (Example 3.2) -/

/-- Standard-deviation coefficient of the `l`-th normalized exponential spacing in Example 3.2
(`N = n + 2`, `1 ≤ l < N`). -/
def weibullSpacingCoef (lam γ : ℝ) (n l : ℕ) : ℝ :=
  let N : ℕ := n + 2; (Real.Gamma (γ + 1))⁻¹ * (2 * lam * ((N : ℝ) - l))⁻¹ *
    (((l : ℝ) / N) * (-Real.log ((l : ℝ) / N)) ^ γ)

/-- Exact expectation of empirical WFGCPE `CPE_γ^x(K̂_{n+2})` for Weibull/Rayleigh density
`k(x) = 2 λ x exp(-λ x²)` (`x > 0`, `λ > 0`) and `ψ(x) = x` (Example 3.2, `manuscript.tex:722`). -/
def weibullEmpiricalMean (lam γ : ℝ) (n : ℕ) : ℝ :=
  let N : ℕ := n + 2; (Real.Gamma (γ + 1))⁻¹ * ∑ l ∈ Finset.Ico 1 N,
      (2 * lam * ((N : ℝ) - l))⁻¹ * (((l : ℝ) / N) * (-Real.log ((l : ℝ) / N)) ^ γ)

/-- Exact variance of empirical WFGCPE `CPE_γ^x(K̂_{n+2})` for Weibull/Rayleigh density
`k(x) = 2 λ x exp(-λ x²)` (`x > 0`, `λ > 0`) and `ψ(x) = x` (Example 3.2, `manuscript.tex:726`). -/
def weibullEmpiricalVar (lam γ : ℝ) (n : ℕ) : ℝ :=
  let N : ℕ := n + 2; ((Real.Gamma (γ + 1))⁻¹) ^ 2 * ∑ l ∈ Finset.Ico 1 N,
      (4 * lam ^ 2 * ((N : ℝ) - l) ^ 2)⁻¹ * (((l : ℝ) / N) * (-Real.log ((l : ℝ) / N)) ^ γ) ^ 2

/-! ### 2. Index Reindexing, Spacing Linear Equivalence, and `Exp(r)` Moment Helpers -/

/-- Reindexing helper equating `∑ l ∈ Finset.Ico 1 (n + 2), f l` to
`∑ j ∈ Finset.range (n + 1), f (j + 1)`. -/
lemma sum_Ico_one_eq_sum_range (n : ℕ) (f : ℕ → ℝ) :
    ∑ l ∈ Finset.Ico 1 (n + 2), f l = ∑ j ∈ Finset.range (n + 1), f (j + 1) :=
  Finset.sum_bij (fun (l : ℕ) _ ↦ l - 1)
    (fun _ hl ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hl; omega))
    (fun _ hl₁ _ hl₂ h ↦ by
      have := (Finset.mem_Ico.mp hl₁).1; have := (Finset.mem_Ico.mp hl₂).1; omega)
    (fun j hj ↦ ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
      by omega⟩)
    (fun _ hl ↦ by rw [Nat.sub_add_cancel (Finset.mem_Ico.mp hl).1])

private def spacingMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ if i = j then 1 else if (j : ℕ) + 1 = (i : ℕ) then -1 else 0

private lemma det_spacingMatrix (m : ℕ) : (spacingMatrix m).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (spacingMatrix m) fun i j hij ↦ by
    have : (i : ℕ) < (j : ℕ) := hij; simp [spacingMatrix,
      show i ≠ j from fun h ↦ by subst h; omega, show (j : ℕ) + 1 ≠ (i : ℕ) by omega]]
  simp [spacingMatrix]

/-- Lower-triangular linear equivalence `y ↦ (y₀, y₁ - y₀, ..., y_{m-1} - y_{m-2})` mapping
order statistics to consecutive spacings. -/
def spacingLinEquiv (m : ℕ) : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
  (Matrix.toLin' (spacingMatrix m)).equivOfDetNeZero (by
    rw [LinearMap.det_toLin', det_spacingMatrix]; exact one_ne_zero)

/-- Measurability of the finite-dimensional spacing linear equivalence `spacingLinEquiv m`. -/
lemma measurable_spacingLinEquiv (m : ℕ) : Measurable (spacingLinEquiv m) :=
  (spacingLinEquiv m).toContinuousLinearEquiv.continuous.measurable

/-- Coordinate `0` of `spacingLinEquiv m y` equals `y 0`. -/
lemma spacingLinEquiv_apply_zero {m : ℕ} (hm : 0 < m) (y : Fin m → ℝ) :
    spacingLinEquiv m y ⟨0, hm⟩ = y ⟨0, hm⟩ := by
  change (Matrix.toLin' (spacingMatrix m)) y ⟨0, hm⟩ = y ⟨0, hm⟩
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ⟨0, hm⟩ (fun _ _ hj ↦ by simp [spacingMatrix, hj.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [spacingMatrix]

/-- Coordinate `l + 1` of `spacingLinEquiv m y` equals `y (l + 1) - y l`. -/
lemma spacingLinEquiv_apply_succ {m : ℕ} {l : ℕ} (hl : l + 1 < m) (y : Fin m → ℝ) :
    spacingLinEquiv m y ⟨l + 1, hl⟩ = y ⟨l + 1, hl⟩ - y ⟨l, by omega⟩ := by
  change (Matrix.toLin' (spacingMatrix m)) y ⟨l + 1, hl⟩ = y ⟨l + 1, hl⟩ - y ⟨l, by omega⟩
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hne : (⟨l + 1, hl⟩ : Fin m) ≠ ⟨l, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨l + 1, hl⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
    Finset.sum_eq_zero (fun j hj ↦ by
      simp [spacingMatrix, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1.symm,
        show (j : ℕ) ≠ l from fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)]), add_zero]
  simp [spacingMatrix, hne, sub_eq_add_neg]

/-- Inverse of `spacingLinEquiv m` is the cumulative-sum map `w ↦ (∑ j ≤ i, w j)_i`. -/
lemma spacingLinEquiv_symm_apply (m : ℕ) (w : Fin m → ℝ) (i : Fin m) :
    (spacingLinEquiv m).symm w i = ∑ j : Fin m with j ≤ i, w j := by
  refine congrFun ((spacingLinEquiv m).injective (a₁ := (spacingLinEquiv m).symm w)
    (a₂ := fun k ↦ ∑ j : Fin m with j ≤ k, w j) ?_) i
  rw [LinearEquiv.apply_symm_apply]; ext k; rcases eq_or_ne (k : ℕ) 0 with hk0 | hkpos
  · rw [show k = ⟨0, k.pos⟩ from Fin.ext hk0, spacingLinEquiv_apply_zero,
      Finset.sum_eq_single ⟨0, k.pos⟩]
    · intro j hj hne; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact absurd (Fin.ext (Nat.eq_zero_of_le_zero hj)) hne
    · intro h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h; exact absurd le_rfl h
  · obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hkpos
    have hplt : p + 1 < m := by have := k.isLt; omega
    rw [show k = ⟨p + 1, hplt⟩ from Fin.ext hp, spacingLinEquiv_apply_succ]
    have hset : (Finset.univ.filter fun j : Fin m ↦ j ≤ ⟨p + 1, hplt⟩) =
        insert ⟨p + 1, hplt⟩ (Finset.univ.filter fun j : Fin m ↦ j ≤ ⟨p, by omega⟩) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.le_def]; omega
    rw [hset, Finset.sum_insert (by simp), add_sub_cancel_right]

/-- Positivity of all spacings is equivalent to strict monotonicity and positivity of the
cumulative sums `(spacingLinEquiv m).symm w`. -/
lemma strictMono_pos_symm_spacingLinEquiv_iff (m : ℕ) (w : Fin m → ℝ) :
    (StrictMono ((spacingLinEquiv m).symm w) ∧ ∀ i : Fin m, 0 < (spacingLinEquiv m).symm w i) ↔
      (∀ j : Fin m, 0 < w j) := by
  refine ⟨fun ⟨hmono, hpos⟩ j ↦ ?_, fun hw ↦ ⟨fun i₁ i₂ hlt ↦ ?_, fun i ↦ ?_⟩⟩
  · rcases eq_or_ne (j : ℕ) 0 with hj0 | hjpos
    · have h0 := spacingLinEquiv_apply_zero j.pos ((spacingLinEquiv m).symm w)
      rw [LinearEquiv.apply_symm_apply] at h0
      rw [show j = ⟨0, j.pos⟩ from Fin.ext hj0, h0]; exact hpos _
    · obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hjpos
      have hplt : p + 1 < m := by have := j.isLt; omega
      have hs := spacingLinEquiv_apply_succ (l := p) hplt ((spacingLinEquiv m).symm w)
      rw [LinearEquiv.apply_symm_apply] at hs; rw [show j = ⟨p + 1, hplt⟩ from Fin.ext hp, hs]
      exact sub_pos.mpr (hmono (Fin.mk_lt_mk.mpr (by omega)))
  · simp only [spacingLinEquiv_symm_apply]
    set s₁ := Finset.univ.filter fun j : Fin m ↦ j ≤ i₁
    set s₂ := Finset.univ.filter fun j : Fin m ↦ j ≤ i₂
    have hsub : s₁ ⊆ s₂ := fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans hlt.le⟩
    rw [← Finset.sum_sdiff hsub]
    have hpos : 0 < ∑ x ∈ s₂ \ s₁, w x := Finset.sum_pos (fun j _ ↦ hw j) ⟨i₂, Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, fun h ↦ not_le_of_gt hlt
          (Finset.mem_filter.mp (show i₂ ∈ Finset.univ.filter fun j : Fin m ↦ j ≤ i₁ from h)).2⟩⟩
    linarith
  · simp only [spacingLinEquiv_symm_apply]; exact Finset.sum_pos (fun j _ ↦ hw j)
      ⟨⟨0, i.pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_mk.mpr (Nat.zero_le _)⟩⟩

private lemma volume_map_spacingLinEquiv (m : ℕ) :
    (volume : Measure (Fin m → ℝ)).map (spacingLinEquiv m) = volume := by
  rcases eq_or_ne m 0 with rfl | hm0
  · ext s hs; have hm0' : Measurable (spacingLinEquiv 0) := measurable_spacingLinEquiv 0
    rw [Measure.map_apply hm0' hs, show (spacingLinEquiv 0) ⁻¹' s = s from Set.ext fun f ↦ by
      rw [Set.mem_preimage, Subsingleton.elim (spacingLinEquiv 0 f) f]]
  · have _ : NeZero m := ⟨hm0⟩
    let L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := (spacingLinEquiv m : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    have hdet : LinearMap.det L = 1 := by
      change LinearMap.det (Matrix.toLin' (spacingMatrix m)) = 1
      rw [LinearMap.det_toLin', det_spacingMatrix]
    change (volume : Measure (Fin m → ℝ)).map L = volume
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hdet]; exact one_ne_zero),
      hdet]; simp

/-- Jacobian formula pushing a `withDensity` measure forward along `spacingLinEquiv m`. -/
lemma map_withDensity_spacingLinEquiv (m : ℕ) (f : (Fin m → ℝ) → ℝ≥0∞) :
    ((volume : Measure (Fin m → ℝ)).withDensity f).map (spacingLinEquiv m) =
      (volume : Measure (Fin m → ℝ)).withDensity (fun w ↦ f ((spacingLinEquiv m).symm w)) := by
  let e : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
    (spacingLinEquiv m).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  change ((volume : Measure (Fin m → ℝ)).withDensity f).map e = _
  rw [e.map_withDensity volume f, show volume.map e = volume from volume_map_spacingLinEquiv m]; rfl

private lemma abs_sub_inv_cube_le {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    |x - r⁻¹| ^ 3 ≤ 4 * (x ^ 3 + (r⁻¹) ^ 3) := by
  have habs : |x - r⁻¹| ≤ x + r⁻¹ :=
    (abs_sub x r⁻¹).trans (by rw [abs_of_pos hx, abs_of_pos (inv_pos.mpr hr)])
  have hsq : 0 ≤ 3 * (x + r⁻¹) * (x - r⁻¹) ^ 2 := by positivity
  exact (pow_le_pow_left₀ (abs_nonneg _) habs 3).trans (by linarith)

/-- Third absolute moment integrability of `c * (Z - r⁻¹)` when `Z ~ Exp(r)`. -/
lemma integrable_abs_sub_inv_rpow_three_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hZ : HasLaw Z (expMeasure r) P) (c : ℝ) :
    Integrable (fun ω ↦ |c * (Z ω - r⁻¹)| ^ ((2 : ℝ) + 1)) P := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  refine hZ.integrable_comp (f := fun x : ℝ ↦ |c * (x - r⁻¹)| ^ ((2 : ℝ) + 1))
    ((((TauCeti.Probability.integrable_pow_expMeasure hr 3).add
      (integrable_const ((r⁻¹) ^ 3))).const_mul (4 * |c| ^ 3)).mono' (by fun_prop) ?_)
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx
  rw [show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3), abs_mul, mul_pow]; dsimp only [Pi.add_apply]
  exact (mul_le_mul_of_nonneg_left (abs_sub_inv_cube_le hr hx) (by positivity)).trans_eq (by ring)

/-- Mean zero of `c * (Z - r⁻¹)` when `Z ~ Exp(r)`. -/
lemma integral_sub_inv_comp_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hZ : HasLaw Z (expMeasure r) P) (c : ℝ) :
    ∫ ω, c * (Z ω - r⁻¹) ∂P = 0 := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [show (fun ω ↦ c * (Z ω - r⁻¹)) = (fun x : ℝ ↦ c * (x - r⁻¹)) ∘ Z from rfl,
    hZ.integral_comp (by fun_prop), integral_const_mul,
    integral_sub (by simpa using TauCeti.Probability.integrable_pow_expMeasure hr 1)
      (integrable_const _), TauCeti.Probability.integral_id_expMeasure hr,
    integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero]

/-- Second moment `c² r⁻²` of `c * (Z - r⁻¹)` when `Z ~ Exp(r)`. -/
lemma integral_sq_sub_inv_comp_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hZ : HasLaw Z (expMeasure r) P) (c : ℝ) :
    ∫ ω, (c * (Z ω - r⁻¹)) ^ 2 ∂P = c ^ 2 * (r ^ 2)⁻¹ := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [show (fun ω ↦ (c * (Z ω - r⁻¹)) ^ 2) = (fun x : ℝ ↦ (c * (x - r⁻¹)) ^ 2) ∘ Z from rfl,
    hZ.integral_comp (by fun_prop)]; simp_rw [mul_pow, integral_const_mul]
  rw [show (fun x : ℝ ↦ (x - r⁻¹) ^ 2) = fun x ↦ (id x - (expMeasure r)[id]) ^ 2 from by
      ext x; dsimp only [id_eq]; change (x - r⁻¹) ^ 2 = (x - ∫ y, y ∂expMeasure r) ^ 2
      rw [TauCeti.Probability.integral_id_expMeasure hr],
    ← variance_eq_integral measurable_id.aemeasurable,
    TauCeti.Probability.variance_id_expMeasure hr]

/-- Uniform bound `E[|c (Z - r⁻¹)|³] ≤ 28 (|c| r⁻¹)³` when `Z ~ Exp(r)`. -/
lemma integral_abs_sub_inv_rpow_three_comp_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hZ : HasLaw Z (expMeasure r) P) (c : ℝ) :
    ∫ ω, |c * (Z ω - r⁻¹)| ^ ((2 : ℝ) + 1) ∂P ≤ 28 * (|c| * r⁻¹) ^ 3 := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hint3 := TauCeti.Probability.integrable_pow_expMeasure hr 3
  have hint0 : Integrable (fun _ : ℝ ↦ (r⁻¹) ^ 3) (expMeasure r) := integrable_const _
  have hdom : Integrable (fun x : ℝ ↦ 4 * (x ^ 3 + (r⁻¹) ^ 3)) (expMeasure r) :=
    (hint3.add hint0).const_mul 4
  have hae_le : (fun x : ℝ ↦ |x - r⁻¹| ^ (3 : ℝ)) ≤ᵐ[expMeasure r]
      fun x : ℝ ↦ 4 * (x ^ 3 + (r⁻¹) ^ 3) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; exact abs_sub_inv_cube_le hr hx
  have hbase : ∫ x : ℝ, |x - r⁻¹| ^ (3 : ℝ) ∂expMeasure r ≤ 28 * (r⁻¹) ^ 3 :=
    (integral_mono_ae (hdom.mono' (by fun_prop) (hae_le.mono fun x hx ↦ by
      rwa [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)])) hdom hae_le).trans_eq (by
        rw [integral_const_mul, integral_add hint3 hint0,
          TauCeti.Probability.integral_pow_expMeasure hr 3, integral_const, probReal_univ,
          smul_eq_mul, one_mul, div_eq_mul_inv, ← inv_pow]; norm_num; ring)
  rw [show (fun ω ↦ |c * (Z ω - r⁻¹)| ^ ((2 : ℝ) + 1)) =
      (fun x : ℝ ↦ |c| ^ (3 : ℕ) * |x - r⁻¹| ^ (3 : ℝ)) ∘ Z from by
        ext ω; simp only [Function.comp_apply, abs_mul]
        rw [show (2 : ℝ) + 1 = (3 : ℝ) by norm_num, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
          show ((|c| : ℝ) ^ (3 : ℝ)) = |c| ^ (3 : ℕ) from Real.rpow_natCast _ 3],
    hZ.integral_comp (by fun_prop), integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hbase (by positivity)).trans_eq (by ring)

/-! ### 3. Rényi Exponential Spacings and Theorem 3.2 (Weibull CLT + Formalization note 10) -/

/-- For `λ > 0` and `x > 0`, `TauCeti.Probability.weibullPDFReal 2 ((√λ)⁻¹) x` equals the
Rayleigh/Weibull density `2 λ x exp(-λ x²)` of Theorem 3.2 (`manuscript.tex:743`). -/
theorem weibullPDFReal_two_inv_sqrt_eq {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) :
    TauCeti.Probability.weibullPDFReal 2 ((√lam)⁻¹) x = 2 * lam * x * Real.exp (-lam * x ^ 2) := by
  have hsqrt : 0 < √lam := Real.sqrt_pos.mpr hlam
  have hsq : (√lam) ^ 2 = lam := Real.sq_sqrt hlam.le
  rw [TauCeti.Probability.weibullPDFReal_of_pos zero_lt_two (inv_pos.mpr hsqrt) hx]
  simp only [div_inv_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  rw [show (x * √lam) ^ (2 : ℝ) = x ^ 2 * lam by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow, hsq]]
  calc 2 * √lam * (x * √lam) * Real.exp (-(x ^ 2 * lam))
      = 2 * (√lam) ^ 2 * x * Real.exp (-lam * x ^ 2) := by
        have harg : -(x ^ 2 * lam) = -lam * x ^ 2 := by ring
        rw [harg]; ring
    _ = 2 * lam * x * Real.exp (-lam * x ^ 2) := by rw [hsq]

private lemma hasLaw_sq_of_hasLaw_weibullMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hX : HasLaw X (TauCeti.Probability.weibullMeasure 2 ((√lam)⁻¹)) P) :
    HasLaw (fun ω ↦ X ω ^ 2) (expMeasure lam) P := by
  have hsqrt : 0 < √lam := Real.sqrt_pos.mpr hlam
  let μ := TauCeti.Probability.weibullMeasure 2 ((√lam)⁻¹)
  have _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure zero_lt_two (inv_pos.mpr hsqrt)
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hsq_meas : Measurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
  have _ : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ x ^ 2)) :=
    (Measure.isProbabilityMeasure_map_iff hsq_meas.aemeasurable).mpr inferInstance
  have hmap_eq : μ.map (fun x : ℝ ↦ x ^ 2) = expMeasure lam := by
    refine Measure.eq_of_cdf _ _ (by
      ext y; rw [Measure.cdf_map _ _ hsq_meas.aemeasurable, cdf_expMeasure_eq hlam y]
      rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
      · rw [ite_eq_right (not_le.mpr hy_neg), show (fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iic y = ∅ from
            Set.ext fun x ↦ by simp [not_le.mpr (hy_neg.trans_le (sq_nonneg x))], measureReal_empty]
      · rw [ite_eq_left le_rfl, mul_zero, neg_zero, Real.exp_zero, sub_self, measureReal_def,
          measure_mono_null (fun x hx ↦ by simp [sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg x))])
            (TauCeti.Probability.weibullMeasure_Iic_zero 2 ((√lam)⁻¹)), ENNReal.toReal_zero]
      · rw [ite_eq_left hy_pos.le]
        have hae : ((fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iic y) =ᵐ[μ] Set.Iic (√y) := by
          filter_upwards [TauCeti.Probability.ae_pos_weibullMeasure 2 ((√lam)⁻¹)] with x hx
          simp only [Set.mem_preimage, Set.mem_Iic]
          exact ⟨Real.le_sqrt_of_sq_le, fun hxy ↦ (sq_le_sq.mpr (by
            rwa [abs_of_nonneg hx.le, abs_of_nonneg (Real.sqrt_nonneg y)])).trans_eq
              (Real.sq_sqrt hy_pos.le)⟩
        change μ.real ((fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iic y) = _
        rw [measureReal_congr hae, ← cdf_eq_real,
          TauCeti.Probability.cdf_weibullMeasure_eq zero_lt_two (inv_pos.mpr hsqrt) (√y),
          ite_eq_right (not_le.mpr (Real.sqrt_pos.mpr hy_pos)), div_inv_eq_mul,
          show (√y * √lam) ^ (2 : ℝ) = lam * y by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow,
              Real.sq_sqrt hy_pos.le, Real.sq_sqrt hlam.le, mul_comm y lam]])
  have hcomp := (hasLaw_map hsq_meas.aemeasurable).comp hX
  rwa [Function.comp_def, hmap_eq] at hcomp

private lemma factorial_mul_pow_eq_prod_sub (m : ℕ) (lam : ℝ) :
    (m.factorial : ℝ) * lam ^ m = ∏ j : Fin m, lam * ((m : ℝ) - (j : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    simp only [Fin.val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    rw [show (∏ i : Fin m, lam * ((m : ℝ) + 1 - ((i : ℝ) + 1))) =
      ∏ i : Fin m, lam * ((m : ℝ) - (i : ℝ)) from Finset.prod_congr rfl fun i _ ↦ by ring, ← ih]
    ring

private lemma sum_cumSum_eq_sum_sub_mul (m : ℕ) (w : Fin m → ℝ) :
    ∑ i : Fin m, ∑ j : Fin m with j ≤ i, w j = ∑ j : Fin m, ((m : ℝ) - (j : ℝ)) * w j := by
  simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcard : #{i : Fin m | j ≤ i} = m - (j : ℕ) := by
    rw [← Finset.card_range (m - (j : ℕ))]
    refine Finset.card_bij (fun (i : Fin m) _ ↦ (i : ℕ) - (j : ℕ))
      (fun _ hi ↦ Finset.mem_range.mpr (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega))
      (fun _ hi₁ _ hi₂ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        exact Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨(j : ℕ) + k, by have := Finset.mem_range.mp hk; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_mk.mpr (by omega)⟩, by dsimp; omega⟩)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_sub j.isLt.le]

private lemma hasLaw_renyi_exp_spacings {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {Y : Fin m → Ω → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (expMeasure lam) P) :
    HasLaw (fun ω (j : Fin m) ↦
        spacingLinEquiv m (fun i ↦ TauCeti.orderStatistic i (fun k ↦ Y k ω)) j)
      (Measure.pi fun j : Fin m ↦ expMeasure (lam * ((m : ℝ) - (j : ℝ)))) P := by
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have _ (j : Fin m) : IsProbabilityMeasure (expMeasure (lam * ((m : ℝ) - (j : ℝ)))) :=
    isProbabilityMeasure_expMeasure (mul_pos hlam (sub_pos.mpr (Nat.cast_lt.mpr j.isLt)))
  let ρ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ expMeasure lam
  let S_pos : Set (Fin m → ℝ) := {y : Fin m → ℝ | StrictMono y ∧ ∀ i, 0 < y i}
  have hpos_m : MeasurableSet {y : Fin m → ℝ | ∀ i, 0 < y i} := by
    rw [show {y : Fin m → ℝ | ∀ i, 0 < y i} = ⋂ i : Fin m, {y : Fin m → ℝ | 0 < y i} from
      Set.ext fun y ↦ by simp]
    exact MeasurableSet.iInter fun i : Fin m ↦
      measurableSet_lt measurable_const (measurable_pi_apply i)
  have hS_pos : MeasurableSet S_pos :=
    (TauCeti.measurableSet_setOf_strictMono (α := ℝ)).inter hpos_m
  have hae_pos : ∀ᵐ y ∂ρ, ∀ i : Fin m, 0 < y i := by
    simpa [ρ, expMeasure] using
      TauCeti.Probability.ae_pos_pi_gammaMeasure (fun _ : Fin m ↦ (1 : ℝ)) (fun _ ↦ lam)
  have hρ_dens : ρ = (volume : Measure (Fin m → ℝ)).withDensity
      fun y ↦ ∏ i : Fin m, gammaPDF 1 lam (y i) := by
    simpa [ρ, expMeasure] using
      TauCeti.Probability.pi_gammaMeasure_eq_withDensity (fun _ : Fin m ↦ (1 : ℝ)) (fun _ ↦ lam)
  have hord_m : Measurable (fun (x : Fin m → ℝ) (i : Fin m) ↦ TauCeti.orderStatistic i x) := by
    fun_prop
  have hsp_m : Measurable (spacingLinEquiv m) := measurable_spacingLinEquiv m
  have hord_map : ρ.map (fun x i ↦ TauCeti.orderStatistic i x) =
      (volume : Measure (Fin m → ℝ)).withDensity
        (S_pos.indicator fun y ↦ (m.factorial : ℝ≥0∞) * ∏ i : Fin m, gammaPDF 1 lam (y i)) := by
    rw [TauCeti.Probability.map_orderStatistics_pi, Measure.restrict_congr_set (hae_pos.mono
        fun y hy ↦ show (y ∈ {y : Fin m → ℝ | StrictMono y}) ↔ (y ∈ S_pos) from
          ⟨fun h ↦ ⟨h, hy⟩, fun h ↦ h.1⟩), hρ_dens, restrict_withDensity hS_pos,
      withDensity_indicator hS_pos, ← Nat.cast_smul_eq_nsmul ℝ≥0∞]
    ext s hs; simp only [smul_apply, smul_eq_mul, withDensity_apply _ hs]
    rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top m.factorial)]
  have hspac_map : ρ.map (fun x ↦ spacingLinEquiv m (fun i ↦ TauCeti.orderStatistic i x)) =
      Measure.pi fun j : Fin m ↦ expMeasure (lam * ((m : ℝ) - (j : ℝ))) := by
    change ρ.map ((spacingLinEquiv m) ∘ fun x i ↦ TauCeti.orderStatistic i x) = _
    rw [← Measure.map_map hsp_m hord_m, hord_map, map_withDensity_spacingLinEquiv,
      show (Measure.pi fun j : Fin m ↦ expMeasure (lam * ((m : ℝ) - (j : ℝ)))) =
        (volume : Measure (Fin m → ℝ)).withDensity
          fun w ↦ ∏ j : Fin m, gammaPDF 1 (lam * ((m : ℝ) - (j : ℝ))) (w j) by
        simpa [expMeasure] using TauCeti.Probability.pi_gammaMeasure_eq_withDensity
          (fun _ : Fin m ↦ (1 : ℝ)) (fun j : Fin m ↦ lam * ((m : ℝ) - (j : ℝ)))]
    have hae_ne : ∀ᵐ w : Fin m → ℝ ∂volume, ∀ j : Fin m, w j ≠ 0 := by
      refine ae_all_iff.mpr fun j ↦ ?_
      have hqmp : QuasiMeasurePreserving (Function.eval j)
          (volume : Measure (Fin m → ℝ)) (volume : Measure ℝ) := by
        rw [volume_pi]; exact Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin m ↦ volume) j
      exact hqmp.ae (by rw [ae_iff, show {x : ℝ | ¬ x ≠ 0} = {(0 : ℝ)} from
        Set.ext fun x ↦ by simp]; exact Real.volume_singleton)
    refine withDensity_congr_ae ?_; filter_upwards [hae_ne] with w hw_ne
    by_cases hw : ∀ j : Fin m, 0 < w j
    · have hmem : (spacingLinEquiv m).symm w ∈ S_pos :=
        (strictMono_pos_symm_spacingLinEquiv_iff m w).mpr hw
      rw [Set.indicator_of_mem hmem]
      simp_rw [gammaPDF_of_nonneg (hmem.2 _).le, gammaPDF_of_nonneg (hw _).le,
        sub_self, Real.rpow_zero, Real.rpow_one, Real.Gamma_one, div_one, mul_one]
      rw [← ENNReal.ofReal_prod_of_nonneg
          (f := fun i : Fin m ↦ lam * Real.exp (-(lam * (spacingLinEquiv m).symm w i)))
          (fun _ _ ↦ by positivity), ← ENNReal.ofReal_natCast m.factorial,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_prod_of_nonneg (f := fun j : Fin m ↦ lam * ((m : ℝ) - (j : ℝ)) *
            Real.exp (-(lam * ((m : ℝ) - (j : ℝ)) * w j))) (fun j _ ↦ by
              have : 0 < (m : ℝ) - (j : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr j.isLt); positivity)]
      congr 1; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← mul_assoc, factorial_mul_pow_eq_prod_sub m lam, ← Real.exp_sum]
      symm; rw [Finset.prod_mul_distrib, ← Real.exp_sum]; symm
      congr 1; simp_rw [spacingLinEquiv_symm_apply]
      rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
        sum_cumSum_eq_sum_sub_mul m w, Finset.mul_sum]
      congr 2; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [Set.indicator_of_notMem fun h ↦ hw ((strictMono_pos_symm_spacingLinEquiv_iff m w).mp h)]
      push Not at hw; obtain ⟨j₀, hj₀⟩ := hw
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀)
        (gammaPDF_of_neg (lt_of_le_of_ne hj₀ (hw_ne j₀)))).symm
  have hcomp := (hasLaw_map (hsp_m.comp hord_m).aemeasurable).comp (hindep.hasLaw_pi hlaw)
  change HasLaw _ (ρ.map fun x ↦ spacingLinEquiv m (fun i ↦ TauCeti.orderStatistic i x)) P at hcomp
  rwa [hspac_map] at hcomp

private lemma weibullSpacingCoef_pos {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    {n l : ℕ} (hl1 : 1 ≤ l) (hln : l < n + 2) : 0 < weibullSpacingCoef lam γ n l := by
  dsimp only [weibullSpacingCoef]
  have hu1 : (l : ℝ) / ((n + 2 : ℕ) : ℝ) < 1 :=
    (div_lt_one (by positivity)).mpr (Nat.cast_lt.mpr hln)
  have hlog : 0 < -Real.log ((l : ℝ) / ((n + 2 : ℕ) : ℝ)) :=
    neg_pos.mpr (Real.log_neg (by positivity) hu1)
  have hsub : 0 < ((n + 2 : ℕ) : ℝ) - (l : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hln)
  have hgam : 0 < Real.Gamma (γ + 1) := Real.Gamma_pos_of_pos (by linarith); positivity

private lemma weibullEmpiricalVar_eq_sum_sq (lam γ : ℝ) (n : ℕ) :
    weibullEmpiricalVar lam γ n =
      ∑ l ∈ Finset.Ico 1 (n + 2), (weibullSpacingCoef lam γ n l) ^ 2 := by
  dsimp only [weibullEmpiricalVar, weibullSpacingCoef]; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_pow, mul_pow, mul_pow, show ((2 * lam * (((n + 2 : ℕ) : ℝ) - l))⁻¹) ^ 2 =
      (4 * lam ^ 2 * (((n + 2 : ℕ) : ℝ) - l) ^ 2)⁻¹ by rw [inv_pow]; congr 1; ring]; ring

private lemma weibullEmpiricalVar_pos {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) (n : ℕ) :
    0 < weibullEmpiricalVar lam γ n :=
  weibullEmpiricalVar_eq_sum_sq lam γ n ▸ Finset.sum_pos (fun _ hl ↦ sq_pos_of_pos
    (weibullSpacingCoef_pos hlam hγ (Finset.mem_Ico.mp hl).1 (Finset.mem_Ico.mp hl).2))
    ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩

private lemma mul_neg_log_div_one_sub_le_one {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    u * (-Real.log u) / (1 - u) ≤ 1 := by
  have hlog : Real.log u⁻¹ ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu0)
  rw [Real.log_inv] at hlog; have hmul := mul_le_mul_of_nonneg_left hlog hu0.le
  rw [div_le_one (sub_pos.mpr hu1)]; rw [mul_sub, mul_inv_cancel₀ hu0.ne', mul_one] at hmul
  linarith

private lemma spacing_log_rpow_le {γ : ℝ} (hγ : 0 < γ) {N l : ℕ} (hl1 : 1 ≤ l) (hln : l < N) :
    ((N : ℝ) - (l : ℝ))⁻¹ * (((l : ℝ) / (N : ℝ)) * (-Real.log ((l : ℝ) / (N : ℝ))) ^ γ) ≤
      (N : ℝ) ^ (-1 : ℝ) * (l : ℝ) ^ (1 - γ) * ((N : ℝ) - (l : ℝ)) ^ (γ - 1) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlpos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu0 : 0 < (l : ℝ) / (N : ℝ) := div_pos hlpos hN
  have hu1 : (l : ℝ) / (N : ℝ) < 1 := (div_lt_one hN).mpr (Nat.cast_lt.mpr hln)
  have hsub : 0 < (N : ℝ) - (l : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hln)
  have hlog_nn : 0 ≤ -Real.log ((l : ℝ) / (N : ℝ)) := neg_nonneg.mpr (Real.log_neg hu0 hu1).le
  have hlog_le : -Real.log ((l : ℝ) / (N : ℝ)) ≤ ((N : ℝ) - (l : ℝ)) / (l : ℝ) := by
    have h1 := mul_neg_log_div_one_sub_le_one hu0 hu1
    rw [show 1 - (l : ℝ) / (N : ℝ) = ((N : ℝ) - (l : ℝ)) / (N : ℝ) by field_simp [hN.ne'],
      div_div_eq_mul_div, div_le_one hsub,
      show (l : ℝ) / (N : ℝ) * -Real.log ((l : ℝ) / (N : ℝ)) * (N : ℝ) =
        (l : ℝ) * (-Real.log ((l : ℝ) / (N : ℝ))) by field_simp [hN.ne']] at h1
    rwa [le_div_iff₀ hlpos, mul_comm]
  refine ((by have := Real.rpow_le_rpow hlog_nn hlog_le hγ.le; gcongr :
    ((N : ℝ) - (l : ℝ))⁻¹ * (((l : ℝ) / (N : ℝ)) * (-Real.log ((l : ℝ) / (N : ℝ))) ^ γ) ≤
      ((N : ℝ) - (l : ℝ))⁻¹ * (((l : ℝ) / (N : ℝ)) * (((N : ℝ) - (l : ℝ)) / (l : ℝ)) ^ γ))).trans_eq
    ?_
  rw [Real.div_rpow hsub.le hlpos.le, Real.rpow_neg hN.le, Real.rpow_sub hlpos, Real.rpow_sub hsub]
  simp only [Real.rpow_one]; field_simp [hN.ne', hsub.ne', hlpos.ne']

private lemma weibullSpacingCoef_le {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    {n l : ℕ} (hl1 : 1 ≤ l) (hln : l < n + 2) :
    weibullSpacingCoef lam γ n l ≤ (Real.Gamma (γ + 1))⁻¹ * (2 * lam)⁻¹ *
        max 1 (max (2 * (γ / Real.exp 1) ^ γ) ((2 : ℝ) ^ γ)) *
        ((n + 2 : ℕ) : ℝ) ^ (-min γ 1) := by
  let N : ℕ := n + 2; have hN : (0 : ℝ) < (N : ℝ) := by positivity
  have hlpos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu0 : 0 < (l : ℝ) / (N : ℝ) := div_pos hlpos hN
  have hu1 : (l : ℝ) / (N : ℝ) < 1 := (div_lt_one hN).mpr (Nat.cast_lt.mpr hln)
  have hsub : 0 < (N : ℝ) - (l : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hln)
  have hlog_nn : 0 ≤ -Real.log ((l : ℝ) / (N : ℝ)) := neg_nonneg.mpr (Real.log_neg hu0 hu1).le
  have hgam : 0 < Real.Gamma (γ + 1) := Real.Gamma_pos_of_pos (by linarith)
  dsimp only [weibullSpacingCoef]
  rw [show (Real.Gamma (γ + 1))⁻¹ * (2 * lam * ((N : ℝ) - (l : ℝ)))⁻¹ *
      (((l : ℝ) / (N : ℝ)) * (-Real.log ((l : ℝ) / (N : ℝ))) ^ γ) =
    ((Real.Gamma (γ + 1))⁻¹ * (2 * lam)⁻¹) *
      (((N : ℝ) - (l : ℝ))⁻¹ * (((l : ℝ) / (N : ℝ)) * (-Real.log ((l : ℝ) / (N : ℝ))) ^ γ)) by
    rw [mul_inv]; ring, mul_assoc ((Real.Gamma (γ + 1))⁻¹ * (2 * lam)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity); rcases le_or_gt γ 1 with hγ1 | hγ1
  · rw [min_eq_left hγ1]
    have hsub1 : (1 : ℝ) ≤ (N : ℝ) - (l : ℝ) := by
      have h2 : ((1 : ℕ) : ℝ) ≤ ((N - l : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - l)
      rwa [Nat.cast_sub hln.le, Nat.cast_one] at h2
    have _ := Real.rpow_le_one_of_one_le_of_nonpos hsub1 (by linarith : γ - 1 ≤ 0)
    have _ := Real.rpow_le_rpow hlpos.le (Nat.cast_le.mpr hln.le) (by linarith : 0 ≤ 1 - γ)
    exact ((spacing_log_rpow_le hγ hl1 hln).trans ((by gcongr :
      (N : ℝ) ^ (-1 : ℝ) * (l : ℝ) ^ (1 - γ) * ((N : ℝ) - (l : ℝ)) ^ (γ - 1) ≤
        (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (1 - γ) * 1).trans_eq (by
      rw [mul_one, ← Real.rpow_add hN, show (-1 : ℝ) + (1 - γ) = -γ by ring]))).trans
      (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  · rw [min_eq_right hγ1.le, Real.rpow_neg hN.le, Real.rpow_one]
    by_cases hu_half : (l : ℝ) / (N : ℝ) ≤ 1 / 2
    · have hsub_ge : (N : ℝ) / 2 ≤ (N : ℝ) - (l : ℝ) := by
        rw [div_le_div_iff₀ hN (by norm_num)] at hu_half; linarith
      have hinv_le : ((N : ℝ) - (l : ℝ))⁻¹ ≤ 2 * (N : ℝ)⁻¹ := by
        rw [show 2 * (N : ℝ)⁻¹ = ((N : ℝ) / 2)⁻¹ by field_simp [hN.ne']]
        exact (inv_le_inv₀ hsub (by positivity)).mpr hsub_ge
      have h1 := InformationTheory.mul_neg_log_rpow_le_const hu0.le hu1.le hγ
      exact ((mul_le_mul hinv_le h1 (by positivity) (by positivity)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
    · push Not at hu_half
      have hlog_le2 : -Real.log ((l : ℝ) / (N : ℝ)) ≤ 2 * (((N : ℝ) - (l : ℝ)) / (N : ℝ)) := by
        have h1 := mul_neg_log_div_one_sub_le_one hu0 hu1
        rw [div_lt_div_iff₀ (by norm_num) hN] at hu_half
        rw [show 1 - (l : ℝ) / (N : ℝ) = ((N : ℝ) - (l : ℝ)) / (N : ℝ) by field_simp [hN.ne'],
          div_div_eq_mul_div, div_le_one hsub,
          show (l : ℝ) / (N : ℝ) * -Real.log ((l : ℝ) / (N : ℝ)) * (N : ℝ) =
            (l : ℝ) * (-Real.log ((l : ℝ) / (N : ℝ))) by field_simp [hN.ne']] at h1
        rw [mul_div_assoc', le_div_iff₀ hN]; nlinarith [hlog_nn, hu_half, h1]
      have hrpow_le : (-Real.log ((l : ℝ) / (N : ℝ))) ^ γ ≤
          (2 : ℝ) ^ γ * (((N : ℝ) - (l : ℝ)) / (N : ℝ)) :=
        (Real.rpow_le_rpow hlog_nn hlog_le2 hγ.le).trans
          ((Real.mul_rpow (by norm_num) (by positivity)).le.trans (by
            gcongr; exact Real.rpow_le_self_of_le_one (by positivity)
              ((div_le_one hN).mpr (by linarith)) hγ1.le))
      have hstep : ((N : ℝ) - (l : ℝ))⁻¹ * (((l : ℝ) / (N : ℝ)) *
          (-Real.log ((l : ℝ) / (N : ℝ))) ^ γ) ≤ (2 : ℝ) ^ γ * ((l : ℝ) / (N : ℝ)) * (N : ℝ)⁻¹ :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
          (by positivity)).trans_eq (by field_simp [hsub.ne', hN.ne'])
      exact hstep.trans (((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu1.le
        (by positivity)) (by positivity)).trans_eq (by rw [mul_one])).trans
        (mul_le_mul_of_nonneg_right ((le_max_right (2 * (γ / Real.exp 1) ^ γ)
          ((2 : ℝ) ^ γ)).trans (le_max_right (1 : ℝ) _)) (inv_nonneg.mpr hN.le)))

private lemma weibullEmpiricalVar_ge {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    {n : ℕ} (hn : 10 ≤ n) :
    (((Real.Gamma (γ + 1))⁻¹ * (2 * lam)⁻¹ * (1 / 4) * (Real.log 2) ^ γ) ^ 2 / 8) /
        ((n + 2 : ℕ) : ℝ) ≤ weibullEmpiricalVar lam γ n := by
  let N : ℕ := n + 2; have hN12 : 12 ≤ N := by dsimp [N]; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hgam : 0 < Real.Gamma (γ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let I : Finset ℕ := Finset.Icc (N / 4 + 1) (N / 2)
  have hsub : I ⊆ Finset.Ico 1 N := fun l hl ↦ by
    rw [Finset.mem_Icc] at hl; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hcard : (N : ℝ) / 8 ≤ (I.card : ℝ) := by
    rw [Nat.card_Icc]; have h2 : (N : ℝ) ≤ 8 * ((N / 2 + 1 - (N / 4 + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N ≤ 8 * (N / 2 + 1 - (N / 4 + 1)))
    linarith
  have hterm : ∀ l ∈ I,
      (((Real.Gamma (γ + 1))⁻¹ * (2 * lam)⁻¹ * (1 / 4) * (Real.log 2) ^ γ) / (N : ℝ)) ^ 2 ≤
        (weibullSpacingCoef lam γ n l) ^ 2 := fun l hl ↦ by
    have hl_mem := hsub hl; rw [Finset.mem_Icc] at hl
    have hl_le : (l : ℝ) ≤ (N : ℝ) / 2 := by
      have : 2 * (l : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * l ≤ N)
      linarith
    have hu_ge : (1 / 4 : ℝ) ≤ (l : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hNpos]
      have : (N : ℝ) ≤ 4 * (l : ℝ) := by exact_mod_cast (by omega : N ≤ 4 * l)
      linarith
    have hu_le : (l : ℝ) / (N : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hNpos (by norm_num)]; linarith
    have hlog_ge : Real.log 2 ≤ -Real.log ((l : ℝ) / (N : ℝ)) := by
      have h1 := Real.log_le_log (by linarith : 0 < (l : ℝ) / (N : ℝ)) hu_le
      rw [one_div, Real.log_inv] at h1; linarith
    have hsub_pos : 0 < (N : ℝ) - (l : ℝ) :=
      sub_pos.mpr (Nat.cast_lt.mpr (Finset.mem_Ico.mp hl_mem).2)
    have hinv_ge : (N : ℝ)⁻¹ ≤ ((N : ℝ) - (l : ℝ))⁻¹ :=
      (inv_le_inv₀ hNpos hsub_pos).mpr (by have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; linarith)
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (weibullSpacingCoef_pos hlam hγ
      (Finset.mem_Ico.mp hl_mem).1 (Finset.mem_Ico.mp hl_mem).2).le]
    dsimp only [weibullSpacingCoef]
    exact (by ring : ((Real.Gamma (γ + 1))⁻¹ * (2 * lam)⁻¹ * (1 / 4) * (Real.log 2) ^ γ) / (N : ℝ) =
      (Real.Gamma (γ + 1))⁻¹ * ((2 * lam)⁻¹ * (N : ℝ)⁻¹) * ((1 / 4) * (Real.log 2) ^ γ)).trans_le
      ((by gcongr : (Real.Gamma (γ + 1))⁻¹ * ((2 * lam)⁻¹ * (N : ℝ)⁻¹) *
          ((1 / 4) * (Real.log 2) ^ γ) ≤ (Real.Gamma (γ + 1))⁻¹ * ((2 * lam)⁻¹ *
          ((N : ℝ) - (l : ℝ))⁻¹) * (((l : ℝ) / (N : ℝ)) * (-Real.log ((l : ℝ) / (N : ℝ))) ^ γ)
        ).trans_eq (by rw [mul_inv, mul_inv]; ring))
  rw [weibullEmpiricalVar_eq_sum_sq]
  set T₀ := (((Real.Gamma (γ + 1))⁻¹ * (2 * lam)⁻¹ * (1 / 4) * (Real.log 2) ^ γ) / (N : ℝ)) ^ 2
  exact (by dsimp [T₀]; field_simp [hNpos.ne'] :
    (((Real.Gamma (γ + 1))⁻¹ * (2 * lam)⁻¹ * (1 / 4) * (Real.log 2) ^ γ) ^ 2 / 8) /
      (N : ℝ) = ((N : ℝ) / 8) * T₀).trans_le ((by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity) : ((N : ℝ) / 8) * T₀ ≤ ∑ _ ∈ I, T₀
      ).trans ((Finset.sum_le_sum hterm).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _)))

private lemma weibullEmpiricalVar_ge_half {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (((Real.Gamma ((1 / 2 : ℝ) + 1))⁻¹ * (2 * lam)⁻¹ / 2) ^ 2 / ((n + 2 : ℕ) : ℝ)) *
        (∑ i ∈ Finset.range ((n + 2) / 2), (1 / ((i : ℝ) + 1))) ≤
      weibullEmpiricalVar lam (1 / 2) n := by
  let N : ℕ := n + 2
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hγ : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
  have hgam : 0 < Real.Gamma ((1 / 2 : ℝ) + 1) := Real.Gamma_pos_of_pos (by linarith)
  set C : ℝ := (Real.Gamma ((1 / 2 : ℝ) + 1))⁻¹ * (2 * lam)⁻¹
  have hC : 0 < C := by positivity
  let f_idx : ℕ → ℕ := fun k ↦ N - (k + 1)
  have hinj : ∀ k₁ ∈ Finset.range (N / 2), ∀ k₂ ∈ Finset.range (N / 2),
      f_idx k₁ = f_idx k₂ → k₁ = k₂ := fun k₁ hk₁ k₂ hk₂ h ↦ by
    rw [Finset.mem_range] at hk₁ hk₂; dsimp only [f_idx, N] at *; omega
  have hsub : (Finset.range (N / 2)).image f_idx ⊆ Finset.Ico 1 N := fun l hl ↦ by
    rcases Finset.mem_image.mp hl with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk; dsimp only [f_idx, N] at *
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hterm : ∀ k ∈ Finset.range (N / 2),
      ((C / 2) ^ 2 / (N : ℝ)) * (1 / ((k : ℝ) + 1)) ≤
        (weibullSpacingCoef lam (1 / 2) n (f_idx k)) ^ 2 := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    let m : ℕ := k + 1
    let l : ℕ := f_idx k
    have hl1 : 1 ≤ l := by dsimp [l, f_idx, N] at *; omega
    have hln : l < N := by dsimp [l, f_idx, N] at *; omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
    have hlm_eq : (l : ℝ) + (m : ℝ) = (N : ℝ) := by
      exact_mod_cast (by dsimp [l, m, f_idx, N] at *; omega : l + m = N)
    have hsub_eq : (N : ℝ) - (l : ℝ) = (m : ℝ) := by linarith
    have hu0 : 0 < (l : ℝ) / (N : ℝ) := div_pos hl_pos hNpos
    have hu1 : (l : ℝ) / (N : ℝ) < 1 := (div_lt_one hNpos).mpr (Nat.cast_lt.mpr hln)
    have hu_half : (1 / 2 : ℝ) ≤ (l : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hNpos]
      have hle : (N : ℝ) ≤ 2 * (l : ℝ) := by
        exact_mod_cast (by dsimp [l, f_idx, N] at *; omega : N ≤ 2 * l)
      linarith
    have hlog_ge : (m : ℝ) / (N : ℝ) ≤ -Real.log ((l : ℝ) / (N : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos hu0
      have hdiff : 1 - (l : ℝ) / (N : ℝ) = (m : ℝ) / (N : ℝ) := by
        rw [← hsub_eq]; field_simp [hNpos.ne']
      linarith
    have hrpow_ge : ((m : ℝ) / (N : ℝ)) ^ (1 / 2 : ℝ) ≤
        (-Real.log ((l : ℝ) / (N : ℝ))) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hlog_ge hγ.le
    have hcoef_ge : (C / 2) * (m : ℝ)⁻¹ * ((m : ℝ) / (N : ℝ)) ^ (1 / 2 : ℝ) ≤
        weibullSpacingCoef lam (1 / 2) n l := by
      have hrew : (C / 2) * (m : ℝ)⁻¹ * ((m : ℝ) / (N : ℝ)) ^ (1 / 2 : ℝ) =
          C * ((N : ℝ) - (l : ℝ))⁻¹ * ((1 / 2 : ℝ) * ((m : ℝ) / (N : ℝ)) ^ (1 / 2 : ℝ)) := by
        rw [hsub_eq]; ring
      have hrhs : weibullSpacingCoef lam (1 / 2) n l =
          C * ((N : ℝ) - (l : ℝ))⁻¹ * (((l : ℝ) / (N : ℝ)) *
            (-Real.log ((l : ℝ) / (N : ℝ))) ^ (1 / 2 : ℝ)) := by
        dsimp only [weibullSpacingCoef, C]; rw [mul_inv]; ring
      rw [hrew, hrhs]
      refine mul_le_mul_of_nonneg_left (mul_le_mul hu_half hrpow_ge (by positivity) (by positivity))
        (mul_nonneg hC.le (inv_nonneg.mpr (sub_pos.mpr (Nat.cast_lt.mpr hln)).le))
    have hsq : ((C / 2) * (m : ℝ)⁻¹ * ((m : ℝ) / (N : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 ≤
        (weibullSpacingCoef lam (1 / 2) n l) ^ 2 := by
      refine sq_le_sq.mpr ?_
      rw [abs_of_nonneg (by positivity),
        abs_of_nonneg (weibullSpacingCoef_pos hlam hγ hl1 hln).le]
      exact hcoef_ge
    refine le_trans (le_of_eq ?_) hsq
    have hpow_half : (((m : ℝ) / (N : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 = (m : ℝ) / (N : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    rw [mul_pow, mul_pow, hpow_half]
    have hm_cast : (m : ℝ) = (k : ℝ) + 1 := by dsimp [m]; push_cast; ring
    rw [hm_cast]; field_simp [hNpos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
  rw [weibullEmpiricalVar_eq_sum_sq, Finset.mul_sum]
  exact (Finset.sum_le_sum hterm).trans ((Finset.sum_image hinj).symm.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _))

/-- **Formalization note 10 (`manuscript.tex:743`)**: for `0 < γ < 1 / 2` in the Weibull/Rayleigh
setting `k(x) = 2 λ x exp(-λ x²)` with `ψ(x) = x`, the `l = n + 1` (`N - 1`) exponential spacing
contributes at least a fixed positive constant fraction of the total variance for all sample sizes
`N = n + 2`. Hence Feller/Lyapunov variance negligibility fails for `0 < γ < 1 / 2`. -/
theorem theorem_3_2_lyapunov_ratio_fails_lt_half {lam γ : ℝ} (hlam : 0 < lam)
    (hγ0 : 0 < γ) (hγhalf : γ < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      c ≤ (weibullSpacingCoef lam γ n (n + 1)) ^ 2 / weibullEmpiricalVar lam γ n := by
  have hsumm : Summable (fun m : ℕ ↦ ((m : ℝ) ^ (2 - 2 * γ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have htsum_pos : 0 < ∑' m : ℕ, ((m : ℝ) ^ (2 - 2 * γ))⁻¹ :=
    lt_of_lt_of_le zero_lt_one ((by simp : (1 : ℝ) = (((1 : ℕ) : ℝ) ^ (2 - 2 * γ))⁻¹).trans_le
      (hsumm.le_tsum 1 fun m _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg m) _)))
  refine ⟨(4 * ∑' m : ℕ, ((m : ℝ) ^ (2 - 2 * γ))⁻¹)⁻¹, by positivity, fun n ↦ ?_⟩
  let N : ℕ := n + 2; have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hgam : 0 < Real.Gamma (γ + 1) := Real.Gamma_pos_of_pos (by linarith)
  set C : ℝ := (Real.Gamma (γ + 1))⁻¹ * (2 * lam)⁻¹
  have hlast_ge : (C / 2) * (N : ℝ) ^ (-γ) ≤ weibullSpacingCoef lam γ n (n + 1) := by
    have hu_ge : (1 / 2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hNpos]; exact_mod_cast (by dsimp [N]; omega)
    have hlog_ge : (N : ℝ)⁻¹ ≤ -Real.log (((n + 1 : ℕ) : ℝ) / (N : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < ((n + 1 : ℕ) : ℝ) / (N : ℝ))
      have h2 : ((n + 1 : ℕ) : ℝ) / (N : ℝ) - 1 = -(N : ℝ)⁻¹ := by
        dsimp [N]; push_cast; field_simp [hNpos.ne']; ring
      linarith
    dsimp only [weibullSpacingCoef]
    rw [show (N : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 by dsimp [N]; push_cast; ring, mul_one]
    exact (by rw [Real.inv_rpow hNpos.le, Real.rpow_neg hNpos.le]; dsimp [C]; ring :
      (C / 2) * (N : ℝ) ^ (-γ) =
        (Real.Gamma (γ + 1))⁻¹ * (2 * lam)⁻¹ * ((1 / 2) * ((N : ℝ)⁻¹) ^ γ)).trans_le (by gcongr)
  have hterm_le : ∀ l ∈ Finset.Ico 1 N, (weibullSpacingCoef lam γ n l) ^ 2 ≤
        C ^ 2 * (N : ℝ) ^ (-2 * γ) * (((N - l : ℕ) : ℝ) ^ (2 - 2 * γ))⁻¹ := fun l hl ↦ by
    obtain ⟨hl1, hln⟩ := Finset.mem_Ico.mp hl
    have hsub_pos : 0 < (N : ℝ) - (l : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hln)
    have hl_rpow := Real.rpow_le_rpow (Nat.cast_nonneg l) (Nat.cast_le.mpr hln.le)
      (by linarith : 0 ≤ 1 - γ)
    refine (sq_le_sq (a := weibullSpacingCoef lam γ n l)
      (b := C * (N : ℝ) ^ (-γ) * ((N : ℝ) - (l : ℝ)) ^ (γ - 1)).mpr ?_).trans_eq ?_
    · rw [abs_of_nonneg (weibullSpacingCoef_pos hlam hγ0 hl1 hln).le, abs_of_nonneg (by positivity)]
      dsimp only [weibullSpacingCoef]
      have hstep : ((N : ℝ) - (l : ℝ))⁻¹ * (((l : ℝ) / (N : ℝ)) *
          (-Real.log ((l : ℝ) / (N : ℝ))) ^ γ) ≤ (N : ℝ) ^ (-γ) * ((N : ℝ) - (l : ℝ)) ^ (γ - 1) :=
        (spacing_log_rpow_le hγ0 hl1 hln).trans ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hl_rpow (by positivity)) (by positivity)).trans_eq (by
            rw [← Real.rpow_add hNpos, show (-1 : ℝ) + (1 - γ) = -γ by ring]))
      exact (by dsimp [C]; rw [mul_inv]; ring : (Real.Gamma (γ + 1))⁻¹ *
        (2 * lam * ((N : ℝ) - (l : ℝ)))⁻¹ * (((l : ℝ) / (N : ℝ)) *
          (-Real.log ((l : ℝ) / (N : ℝ))) ^ γ) = C * (((N : ℝ) - (l : ℝ))⁻¹ *
          (((l : ℝ) / (N : ℝ)) * (-Real.log ((l : ℝ) / (N : ℝ))) ^ γ))).trans_le
        ((mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq (by ring))
    · rw [mul_pow, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-γ)) 2, ← Real.rpow_mul hNpos.le,
        ← Real.rpow_natCast (((N : ℝ) - (l : ℝ)) ^ (γ - 1)) 2, ← Real.rpow_mul hsub_pos.le,
        ← Nat.cast_sub hln.le, ← Real.rpow_neg (Nat.cast_nonneg _),
        show (-γ) * ((2 : ℕ) : ℝ) = -2 * γ by norm_num; ring,
        show (γ - 1) * ((2 : ℕ) : ℝ) = -(2 - 2 * γ) by norm_num; ring]
  have hvar_le : weibullEmpiricalVar lam γ n ≤
      C ^ 2 * (N : ℝ) ^ (-2 * γ) * ∑' m : ℕ, ((m : ℝ) ^ (2 - 2 * γ))⁻¹ := by
    rw [weibullEmpiricalVar_eq_sum_sq]; refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [(Finset.sum_image (f := fun m : ℕ ↦ ((m : ℝ) ^ (2 - 2 * γ))⁻¹) fun l₁ hl₁ l₂ hl₂ h ↦ by
        simp only [Finset.mem_coe, Finset.mem_Ico] at hl₁ hl₂; omega).symm]
    exact hsumm.sum_le_tsum _ fun m _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg m) _)
  have hnum_ge : (C ^ 2 / 4) * (N : ℝ) ^ (-2 * γ) ≤ (weibullSpacingCoef lam γ n (n + 1)) ^ 2 := by
    refine (sq_le_sq (a := (C / 2) * (N : ℝ) ^ (-γ))
      (b := weibullSpacingCoef lam γ n (n + 1)).mpr ?_).trans_eq' ?_
    · rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (C / 2) * (N : ℝ) ^ (-γ)),
        abs_of_nonneg (weibullSpacingCoef_pos hlam hγ0 (by omega)
          (by show n + 1 < n + 2; omega)).le]; exact hlast_ge
    · rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-γ)) 2, ← Real.rpow_mul hNpos.le,
        show (-γ) * ((2 : ℕ) : ℝ) = -2 * γ by norm_num; ring]; ring
  rw [le_div_iff₀ (weibullEmpiricalVar_pos hlam hγ0 n), inv_mul_le_iff₀ (by positivity)]
  exact hvar_le.trans ((by ring : C ^ 2 * (N : ℝ) ^ (-2 * γ) * ∑' m : ℕ, ((m : ℝ) ^ (2 - 2 * γ))⁻¹ =
    (4 * ∑' m : ℕ, ((m : ℝ) ^ (2 - 2 * γ))⁻¹) * ((C ^ 2 / 4) * (N : ℝ) ^ (-2 * γ))).trans_le
    (mul_le_mul_of_nonneg_left hnum_ge (by positivity)))

private lemma tendsto_weibull_lyapunov_num {lam γ : ℝ} (hlam : 0 < lam) (hγ : 1 / 2 ≤ γ) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
          28 * (weibullSpacingCoef lam γ n (j + 1) / √(weibullEmpiricalVar lam γ n)) ^ 3)
      atTop (𝓝 0) := by
  have hγpos : 0 < γ := by linarith
  have hgam : 0 < Real.Gamma (γ + 1) := Real.Gamma_pos_of_pos (by linarith)
  set C_up : ℝ := (Real.Gamma (γ + 1))⁻¹ * (2 * lam)⁻¹ *
    max 1 (max (2 * (γ / Real.exp 1) ^ γ) ((2 : ℝ) ^ γ))
  have hsum_le : ∀ n : ℕ,
      ∑ j ∈ Finset.range (n + 1),
        28 * (weibullSpacingCoef lam γ n (j + 1) / √(weibullEmpiricalVar lam γ n)) ^ 3 ≤
      28 * (C_up * ((n + 2 : ℕ) : ℝ) ^ (-min γ 1)) / √(weibullEmpiricalVar lam γ n) := by
    intro n; let N : ℕ := n + 2; let V : ℝ := weibullEmpiricalVar lam γ n
    have hvar_pos : 0 < V := weibullEmpiricalVar_pos hlam hγpos n
    have hsqrt_pos : 0 < √V := Real.sqrt_pos.mpr hvar_pos
    have hterm : ∀ j ∈ Finset.range (n + 1), 28 * (weibullSpacingCoef lam γ n (j + 1) / √V) ^ 3 ≤
        28 * (C_up * (N : ℝ) ^ (-min γ 1)) / √V *
          ((weibullSpacingCoef lam γ n (j + 1)) ^ 2 / V) := fun j hj ↦ by
      have hjl : j + 1 < N := by have := Finset.mem_range.mp hj; dsimp [N]; omega
      have hc_nn := (weibullSpacingCoef_pos hlam hγpos (by omega) hjl).le
      have hc_le := weibullSpacingCoef_le hlam hγpos (by omega) hjl
      rw [div_pow, show (√V) ^ 3 = √V * V by rw [pow_succ, Real.sq_sqrt hvar_pos.le, mul_comm]]
      exact (by ring : 28 * (weibullSpacingCoef lam γ n (j + 1) ^ 3 / (√V * V)) =
        (28 * weibullSpacingCoef lam γ n (j + 1) / √V) *
          (weibullSpacingCoef lam γ n (j + 1) ^ 2 / V)).trans_le (by gcongr)
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [← Finset.mul_sum,
      ← sum_Ico_one_eq_sum_range n (fun l ↦ (weibullSpacingCoef lam γ n l) ^ 2 / V),
      ← Finset.sum_div, ← weibullEmpiricalVar_eq_sum_sq, div_self hvar_pos.ne', mul_one]
  rcases eq_or_lt_of_le hγ with rfl | hγ_gt
  · set C : ℝ := (Real.Gamma ((1 / 2 : ℝ) + 1))⁻¹ * (2 * lam)⁻¹
    have hC : 0 < C := by positivity
    let H : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range ((n + 2) / 2), (1 / ((i : ℝ) + 1))
    have hH_pos : ∀ n : ℕ, 0 < H n := fun n ↦
      lt_of_lt_of_le zero_lt_one (by
        have h0 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) ≤ H n :=
          Finset.single_le_sum (f := fun i : ℕ ↦ (1 / ((i : ℝ) + 1)))
            (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega : 0 < (n + 2) / 2))
        simpa using h0)
    have hH_top : Tendsto H atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop.comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩)
    have hsqrt_inv : Tendsto (fun n : ℕ ↦ (√(H n))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_atTop_atTop.mpr fun b ↦
        ⟨max b 0 ^ 2, fun x hx ↦ (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)⟩).comp hH_top)
    have hdom : Tendsto (fun n : ℕ ↦ (56 * C_up / C) * (√(H n))⁻¹) atTop (𝓝 0) := by
      simpa using hsqrt_inv.const_mul (56 * C_up / C)
    refine squeeze_zero (fun n ↦ Finset.sum_nonneg fun j hj ↦ ?_) (fun n ↦ ?_) hdom
    · have hcoef := (weibullSpacingCoef_pos hlam hγpos (by omega)
        (by have := Finset.mem_range.mp hj; omega : j + 1 < n + 2)).le
      have hvar := (weibullEmpiricalVar_pos hlam hγpos n).le; positivity
    · let N : ℕ := n + 2; have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      let V : ℝ := weibullEmpiricalVar lam (1 / 2) n
      have hvar_pos : 0 < V := weibullEmpiricalVar_pos hlam hγpos n
      have hsqrt_ge : (C / 2) * √(H n) / √(N : ℝ) ≤ √V := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ C / 2), ← Real.sqrt_mul (sq_nonneg _),
          ← Real.sqrt_div (by positivity)]
        exact Real.sqrt_le_sqrt ((weibullEmpiricalVar_ge_half hlam n).trans_eq' (by
          dsimp only [H, N, V, C]; ring))
      refine (hsum_le n).trans ((div_le_div_of_nonneg_left (by positivity)
        (by have := hH_pos n; positivity) hsqrt_ge).trans_eq ?_)
      rw [show min (1 / 2 : ℝ) 1 = 1 / 2 by norm_num, Real.rpow_neg hNpos.le,
        ← Real.sqrt_eq_rpow]
      have hNsqrt : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
      have hHsqrt : √(H n) ≠ 0 := (Real.sqrt_pos.mpr (hH_pos n)).ne'
      field_simp [hC.ne', hNsqrt, hHsqrt]; ring
  · set C_lo : ℝ := ((Real.Gamma (γ + 1))⁻¹ * (2 * lam)⁻¹ * (1 / 4) * (Real.log 2) ^ γ) ^ 2 / 8
    have hC_lo : 0 < C_lo := by have : 0 < Real.log 2 := Real.log_pos one_lt_two; positivity
    set α : ℝ := min γ 1 - 1 / 2
    have hα : 0 < α := by dsimp only [α]; rw [sub_pos]; exact lt_min hγ_gt (by norm_num)
    have hdom : Tendsto (fun n : ℕ ↦ (28 * C_up / √C_lo) * ((n + 2 : ℕ) : ℝ) ^ (-α))
        atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hα).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).const_mul (28 * C_up / √C_lo)
    refine squeeze_zero' (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun j hj ↦ ?_) ?_ hdom
    · have hcoef := (weibullSpacingCoef_pos hlam hγpos (by omega)
        (by have := Finset.mem_range.mp hj; omega : j + 1 < n + 2)).le
      have hvar := (weibullEmpiricalVar_pos hlam hγpos n).le; positivity
    · filter_upwards [eventually_ge_atTop 10] with n hn
      let N : ℕ := n + 2; have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hsqrt_ge : √C_lo / √(N : ℝ) ≤ √(weibullEmpiricalVar lam γ n) := by
        rw [← Real.sqrt_div hC_lo.le]
        exact Real.sqrt_le_sqrt (weibullEmpiricalVar_ge hlam hγpos hn)
      refine (hsum_le n).trans ((div_le_div_of_nonneg_left (by positivity)
        (by positivity) hsqrt_ge).trans_eq ?_)
      rw [show √(N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _]
      field_simp [(Real.sqrt_pos.mpr hC_lo).ne']; rw [mul_assoc, ← Real.rpow_add hNpos]
      congr 2; dsimp only [α]; ring

private lemma weibull_emp_rep_eq_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (TauCeti.Probability.weibullMeasure 2 ((√lam)⁻¹)) P) (n : ℕ) :
    let N : ℕ := n + 2
    let V : ℝ := weibullEmpiricalVar lam γ n
    let r_rate : Fin (n + 1) → ℝ := fun j ↦ 2 * lam * ((N : ℝ) - ((j + 1 : ℕ) : ℝ))
    let a_coef : ℕ → ℝ := fun l ↦ (Real.Gamma (γ + 1))⁻¹ *
      (((l : ℝ) / (N : ℝ)) * (-Real.log ((l : ℝ) / (N : ℝ))) ^ γ)
    let P_exp : Measure (Fin (n + 1) → ℝ) := Measure.pi fun j ↦ expMeasure (r_rate j)
    let g_sum : (Fin (n + 1) → ℝ) → ℝ := fun w ↦
      ∑ j : Fin (n + 1), (a_coef (j + 1) / √V) * (w j - (r_rate j)⁻¹)
    let f_emp : Ω → ℝ := fun ω ↦ (wfCumPastEntropy
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin N ↦ T i ω) : Measure ℝ)
      (fun x ↦ x) γ ⊤ - weibullEmpiricalMean lam γ n) / √V
    AEMeasurable f_emp P ∧ P.map f_emp = P_exp.map g_sum := by
  intro N V r_rate a_coef P_exp g_sum f_emp
  have hr_pos : ∀ j : Fin (n + 1), 0 < r_rate j := fun j ↦ by
    have hlt : ((j + 1 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast (by dsimp [N]; omega : j + 1 < N)
    dsimp [r_rate]; have : 0 < (N : ℝ) - ((j + 1 : ℕ) : ℝ) := sub_pos.mpr hlt; positivity
  have _ (j : Fin (n + 1)) : IsProbabilityMeasure (expMeasure (r_rate j)) :=
    isProbabilityMeasure_expMeasure (hr_pos j)
  have _ (j : Fin N) : IsProbabilityMeasure (expMeasure (lam * ((N : ℝ) - (j : ℝ)))) :=
    isProbabilityMeasure_expMeasure (mul_pos hlam (sub_pos.mpr (Nat.cast_lt.mpr j.isLt)))
  let Y_fin : Fin N → Ω → ℝ := fun i ω ↦ T (i : ℕ) ω ^ 2
  have hsp := hasLaw_renyi_exp_spacings hlam
    ((hindep.precomp (Fin.val_injective (n := N))).comp (fun _ x ↦ x ^ 2) (fun _ ↦ by fun_prop))
    (fun i ↦ hasLaw_sq_of_hasLaw_weibullMeasure hlam (hlaw (i : ℕ)))
  let emb : Fin (n + 1) ↪ Fin N := ⟨Fin.succ, Fin.succ_injective _⟩
  have hsp_sub := (TauCeti.measurePreserving_pi_comp_embedding
    (fun j : Fin N ↦ expMeasure (lam * ((N : ℝ) - (j : ℝ)))) emb).hasLaw.comp hsp
  have hscale_mp : MeasurePreserving (fun (z : Fin (n + 1) → ℝ) (j : Fin (n + 1)) ↦
        (1 / 2 : ℝ) * z j)
      (Measure.pi fun j : Fin (n + 1) ↦ expMeasure (lam * ((N : ℝ) - ((emb j : Fin N) : ℝ))))
      P_exp := by
    refine measurePreserving_pi _ (fun j ↦ expMeasure (r_rate j)) fun j ↦ ⟨by fun_prop, ?_⟩
    rw [TauCeti.Probability.expMeasure_map_const_mul (by norm_num : (0 : ℝ) < 1 / 2)]
    congr 1; dsimp only [r_rate, emb, N]
    simp only [Function.Embedding.coeFn_mk, Fin.val_succ, Nat.cast_add, Nat.cast_one]; field_simp
  have hhalf_law : HasLaw (fun ω (j : Fin (n + 1)) ↦
      (spacingLinEquiv N (fun i ↦ TauCeti.orderStatistic i (fun k ↦ Y_fin k ω)) (emb j)) / 2)
      P_exp P := by
    simpa only [Function.comp_def, one_div, inv_mul_eq_div] using hscale_mp.hasLaw.comp hsp_sub
  have hg_meas : Measurable g_sum :=
    Finset.measurable_sum _ fun j _ ↦ (measurable_const.mul ((measurable_pi_apply j).sub
      measurable_const))
  have hae_nonneg : ∀ᵐ ω ∂P, ∀ i : Fin N, 0 ≤ T (i : ℕ) ω :=
    ae_all_iff.mpr fun i ↦ ((hlaw (i : ℕ)).ae_iff measurableSet_Ici.mem).mpr
      ((TauCeti.Probability.ae_pos_weibullMeasure 2 ((√lam)⁻¹)).mono fun _ hx ↦ hx.le)
  let G : Ω → ℝ := g_sum ∘ fun ω (j : Fin (n + 1)) ↦
    (spacingLinEquiv N (fun i ↦ TauCeti.orderStatistic i (fun k ↦ Y_fin k ω)) (emb j)) / 2
  have hG_aem : AEMeasurable G P := hg_meas.aemeasurable.comp_aemeasurable hhalf_law.aemeasurable
  have hG_ae : f_emp =ᵐ[P] G := by
    filter_upwards [hae_nonneg] with ω hω
    simp only [f_emp, G, Function.comp_apply, g_sum]
    have hemp := InformationTheory.weightedFracCumPastEntropy_empiricalCdfOfFintype_eq
      (fun i : Fin N ↦ T i ω) hω (s := ⊤) (fun _ ↦ le_top) hγ
      (fun _ _ ↦ continuous_id.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
    rw [wfCumPastEntropy_def, ← InformationTheory.weightedFracCumPastEntropy_def]
    change (weightedFracCumPastEntropy
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin N ↦ T (i : ℕ) ω) : Measure ℝ)
        id γ ⊤ - weibullEmpiricalMean lam γ n) / √V = _
    rw [hemp]; dsimp only [weibullEmpiricalMean, a_coef, r_rate]
    rw [sum_Ico_one_eq_sum_range, Finset.mul_sum, Finset.mul_sum,
      show (∑ l ∈ (Finset.Ico 1 N).attach, (Real.Gamma (γ + 1))⁻¹ *
          ((l.1 : ℝ) / (N : ℝ) * (-Real.log ((l.1 : ℝ) / (N : ℝ))) ^ γ *
            ∫ t in Set.Ioo (T (Tuple.sort (fun i : Fin N ↦ T i ω) ⟨l.1 - 1, by
                have := (Finset.mem_Ico.mp l.2).2; omega⟩) ω)
              (T (Tuple.sort (fun i : Fin N ↦ T i ω) ⟨l.1, (Finset.mem_Ico.mp l.2).2⟩) ω),
              id t)) =
        ∑ j : Fin (n + 1), (Real.Gamma (γ + 1))⁻¹ *
          ((((j : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) *
            (-Real.log ((((j : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ))) ^ γ *
            ∫ t in Set.Ioo (T (Tuple.sort (fun i : Fin N ↦ T i ω) (Fin.castSucc j)) ω)
              (T (Tuple.sort (fun i : Fin N ↦ T i ω) j.succ) ω), id t) by
          refine Finset.sum_bij (fun (l : {l : ℕ // l ∈ Finset.Ico 1 N}) _ ↦
              (⟨l.1 - 1, by have := (Finset.mem_Ico.mp l.2).2; dsimp [N] at *; omega⟩ :
                Fin (n + 1))) (fun _ _ ↦ Finset.mem_univ _)
            (fun l₁ _ l₂ _ h ↦ by
              have := (Finset.mem_Ico.mp l₁.2).1; have := (Finset.mem_Ico.mp l₂.2).1
              exact Subtype.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun j _ ↦ ⟨⟨(j : ℕ) + 1, Finset.mem_Ico.mpr ⟨by omega, by dsimp [N]; omega⟩⟩,
              Finset.mem_attach _ _, Fin.ext (by dsimp)⟩) fun l _ ↦ ?_
          have hl1 := (Finset.mem_Ico.mp l.2).1; have hln := (Finset.mem_Ico.mp l.2).2
          simp only [Nat.sub_add_cancel hl1]
          rw [show (⟨l.1 - 1, by have := (Finset.mem_Ico.mp l.2).2; dsimp [N] at *; omega⟩ :
                Fin (n + 1)).castSucc = ⟨l.1 - 1, by omega⟩ from Fin.ext rfl,
              show (⟨l.1 - 1, by have := (Finset.mem_Ico.mp l.2).2; dsimp [N] at *; omega⟩ :
                Fin (n + 1)).succ = ⟨l.1, hln⟩ from Fin.ext (by simp; omega)],
      ← Fin.sum_univ_eq_sum_range (fun j ↦ (Real.Gamma (γ + 1))⁻¹ *
        ((2 * lam * ((N : ℝ) - ((j + 1 : ℕ) : ℝ)))⁻¹ *
          (((j + 1 : ℕ) : ℝ) / (N : ℝ) *
            (-Real.log (((j + 1 : ℕ) : ℝ) / (N : ℝ))) ^ γ))) (n + 1),
      sub_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hab : T (Tuple.sort (fun i : Fin N ↦ T i ω) (Fin.castSucc j)) ω ≤
        T (Tuple.sort (fun i : Fin N ↦ T i ω) j.succ) ω :=
      Tuple.monotone_sort (fun i : Fin N ↦ T i ω) (Fin.castSucc_le_succ j)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      show (id : ℝ → ℝ) = fun t ↦ t from rfl, integral_id]
    have hsq_mono : MonotoneOn (fun t : ℝ ↦ t ^ 2) {t : ℝ | 0 ≤ t} := fun u hu v _ huv ↦
      sq_le_sq.mpr (by rwa [abs_of_nonneg hu, abs_of_nonneg (hu.trans huv)])
    have hos : ∀ idx : Fin N, (T (Tuple.sort (fun i : Fin N ↦ T i ω) idx) ω) ^ 2 =
        TauCeti.orderStatistic idx (fun k ↦ Y_fin k ω) := fun idx ↦ by
      rw [← TauCeti.orderStatistic_def idx (fun i : Fin N ↦ T i ω)]; exact
        (TauCeti.orderStatistic_comp_of_monotoneOn (fun t : ℝ ↦ t ^ 2) hsq_mono hω idx).symm
    rw [hos (Fin.castSucc j), hos j.succ]
    have hspj : (spacingLinEquiv N) (fun i ↦ TauCeti.orderStatistic i (fun k ↦ Y_fin k ω))
        (emb j) = TauCeti.orderStatistic j.succ (fun k ↦ Y_fin k ω) -
          TauCeti.orderStatistic (Fin.castSucc j) (fun k ↦ Y_fin k ω) :=
      spacingLinEquiv_apply_succ (by dsimp [N]; omega) _
    rw [hspj]; push_cast; ring
  have hG_map : P.map G = P_exp.map g_sum := by
    rw [← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hhalf_law.aemeasurable,
      hhalf_law.map_eq]
  exact ⟨hG_aem.congr hG_ae.symm, (Measure.map_congr hG_ae).trans hG_map⟩

/-- **Theorem 3.2 (`manuscript.tex:742-748`)**: for an i.i.d. sample `T_0, T_1, ...` from the
Weibull/Rayleigh density `k(x) = 2 λ x exp(-λ x²)` (`x > 0`, `λ > 0`), weight `ψ(x) = x`, and
all `1 / 2 ≤ γ` (including `γ = 1 / 2`),
`(CPE_γ^x(K̂_{n+2}) - weibullEmpiricalMean λ γ n) / √(weibullEmpiricalVar λ γ n)`
converges in distribution as `n → ∞` to `𝒩(0, 1)`. -/
theorem theorem_3_2_weibull_clt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} {lam γ : ℝ} (hlam : 0 < lam) (hγ : 1 / 2 ≤ γ)
    (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (TauCeti.Probability.weibullMeasure 2 ((√lam)⁻¹)) P) :
    TendstoInDistribution (fun n ω ↦ (wfCumPastEntropy
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 2) ↦ T i ω) :
            Measure ℝ) (fun x ↦ x) γ ⊤ - weibullEmpiricalMean lam γ n) /
          √(weibullEmpiricalVar lam γ n))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  have hγpos : 0 < γ := by linarith
  have hgam : 0 < Real.Gamma (γ + 1) := Real.Gamma_pos_of_pos (by linarith)
  let V : ℕ → ℝ := weibullEmpiricalVar lam γ
  let r_rate : (n : ℕ) → Fin (n + 1) → ℝ := fun n j ↦
    2 * lam * (((n + 2 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ))
  have hr_pos : ∀ n (j : Fin (n + 1)), 0 < r_rate n j := fun n j ↦ by
    have hlt : ((j + 1 : ℕ) : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 < n + 2)
    dsimp [r_rate]; have : 0 < ((n + 2 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) := sub_pos.mpr hlt
    positivity
  let P_exp : (n : ℕ) → Measure (Fin (n + 1) → ℝ) :=
    fun n ↦ Measure.pi fun j ↦ expMeasure (r_rate n j)
  have _ (n : ℕ) (j : Fin (n + 1)) : IsProbabilityMeasure (expMeasure (r_rate n j)) :=
    isProbabilityMeasure_expMeasure (hr_pos n j)
  have _ (n : ℕ) : IsProbabilityMeasure (P_exp n) := by dsimp [P_exp]; infer_instance
  have heval_law : ∀ n (j : Fin (n + 1)),
      HasLaw (fun w : Fin (n + 1) → ℝ ↦ w j) (expMeasure (r_rate n j)) (P_exp n) := fun n j ↦
    (measurePreserving_eval (fun j' : Fin (n + 1) ↦ expMeasure (r_rate n j')) j).hasLaw
  let a_coef : (n : ℕ) → ℕ → ℝ := fun n l ↦ (Real.Gamma (γ + 1))⁻¹ *
    (((l : ℝ) / ((n + 2 : ℕ) : ℝ)) * (-Real.log ((l : ℝ) / ((n + 2 : ℕ) : ℝ))) ^ γ)
  let X : (n : ℕ) → ℕ → (Fin (n + 1) → ℝ) → ℝ := fun n j w ↦ if hj : j < n + 1 then
      (a_coef n (j + 1) / √(V n)) * (w ⟨j, hj⟩ - (r_rate n ⟨j, hj⟩)⁻¹) else 0
  have hX_meas : ∀ n, ∀ j < n + 1, AEStronglyMeasurable (X n j) (P_exp n) := fun n j hj ↦ by
    simp only [X, hj, ↓reduceDIte]; exact ((by fun_prop : Measurable fun x : ℝ ↦
      (a_coef n (j + 1) / √(V n)) * (x - (r_rate n ⟨j, hj⟩)⁻¹)).aemeasurable.comp_aemeasurable
      (heval_law n ⟨j, hj⟩).aemeasurable).aestronglyMeasurable
  have hX_int : ∀ n, ∀ j < n + 1, Integrable (fun w ↦ |X n j w| ^ ((2 : ℝ) + 1)) (P_exp n) :=
    fun n j hj ↦ by
      simp only [X, hj]; exact integrable_abs_sub_inv_rpow_three_comp
        (hr_pos n ⟨j, hj⟩) (heval_law n ⟨j, hj⟩) _
  have hX_lyap : Tendsto (fun n ↦ ∑ j ∈ Finset.range (n + 1),
      ∫ w, |X n j w| ^ ((2 : ℝ) + 1) ∂P_exp n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (fun n ↦ Finset.sum_le_sum fun j hj ↦ ?_) (tendsto_weibull_lyapunov_num hlam hγ)
    have hjlt : j < n + 1 := Finset.mem_range.mp hj; simp only [X, hjlt, ↓reduceDIte]
    have ha_nn : 0 ≤ a_coef n (j + 1) / √(V n) := by
      have hc := weibullSpacingCoef_pos hlam hγpos (by omega) (by omega : j + 1 < n + 2)
      have ha_pos : 0 < a_coef n (j + 1) := (mul_pos_iff_of_pos_right
        (inv_pos.mpr (hr_pos n ⟨j, hjlt⟩))).mp ((by
          dsimp [a_coef, r_rate, weibullSpacingCoef]; ring :
          a_coef n (j + 1) * (r_rate n ⟨j, hjlt⟩)⁻¹ = weibullSpacingCoef lam γ n (j + 1)).symm ▸ hc)
      positivity
    refine (integral_abs_sub_inv_rpow_three_comp_le (hr_pos n ⟨j, hjlt⟩)
      (heval_law n ⟨j, hjlt⟩) (a_coef n (j + 1) / √(V n))).trans_eq ?_
    rw [abs_of_nonneg ha_nn]; congr 1; dsimp only [V, weibullSpacingCoef, a_coef, r_rate]; ring
  have hX_indep : ∀ n, iIndepFun ((Finset.range (n + 1)).restrict (X n)) (P_exp n) := fun n ↦
    (((iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id)).precomp
        (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h) : Function.Injective
          fun i : Finset.range (n + 1) ↦ (⟨i.1, Finset.mem_range.mp i.2⟩ : Fin (n + 1)))).comp
      (fun (i : Finset.range (n + 1)) (x : ℝ) ↦
        (a_coef n (i.1 + 1) / √(V n)) * (x - (r_rate n ⟨i.1, Finset.mem_range.mp i.2⟩)⁻¹))
      (fun _ ↦ by fun_prop)).congr fun i ↦ Eventually.of_forall fun w ↦ by
        dsimp only [Finset.restrict, Function.comp_apply, X]; simp [Finset.mem_range.mp i.2]
  have hX_mean : ∀ n, ∀ j < n + 1, ∫ w, X n j w ∂P_exp n = 0 := fun n j hj ↦ by
    simp only [X, hj, ↓reduceDIte]
    exact integral_sub_inv_comp_eq_zero (hr_pos n ⟨j, hj⟩) (heval_law n ⟨j, hj⟩) _
  have hX_var : Tendsto (fun n ↦ ∑ j ∈ Finset.range (n + 1), ∫ w, X n j w ^ 2 ∂P_exp n)
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_; symm
    have hterm : ∀ j ∈ Finset.range (n + 1), ∫ w, X n j w ^ 2 ∂P_exp n =
        (weibullSpacingCoef lam γ n (j + 1)) ^ 2 / V n := fun j hj ↦ by
      have hjlt : j < n + 1 := Finset.mem_range.mp hj; simp only [X, hjlt, ↓reduceDIte]
      rw [integral_sq_sub_inv_comp_eq (hr_pos n ⟨j, hjlt⟩) (heval_law n ⟨j, hjlt⟩) _,
        div_pow, Real.sq_sqrt (weibullEmpiricalVar_pos hlam hγpos n).le]
      dsimp only [V, weibullSpacingCoef, a_coef, r_rate]
      have hsub_ne : ((n + 2 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast (by omega : n + 2 ≠ j + 1))
      field_simp [hlam.ne', hsub_ne]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div,
      ← sum_Ico_one_eq_sum_range n (fun l ↦ (weibullSpacingCoef lam γ n l) ^ 2),
      ← weibullEmpiricalVar_eq_sum_sq, div_self (weibullEmpiricalVar_pos hlam hγpos n).ne',
      NNReal.coe_one]
  have hclt := ProbabilityTheory.tendstoInDistribution_sum_of_lyapunov zero_lt_one
    hX_meas hX_int hX_lyap hX_indep hX_mean hX_var (HasLaw.id (μ := gaussianReal 0 1))
  refine ⟨fun n ↦ (weibull_emp_rep_eq_map hlam hγpos hindep hlaw n).1, aemeasurable_id,
    hclt.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
  dsimp only [ProbabilityMeasure.coe_mk]
  rw [(weibull_emp_rep_eq_map hlam hγpos hindep hlaw n).2]
  congr 1; ext w
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ X n j w) (n + 1)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [X, a_coef, r_rate, V]; simp only [j.isLt, ↓reduceDIte]

/-- **Formalization note 10 CLT disproof (`manuscript.tex:743`)**: for ALL `0 < γ < 1 / 2` and
`λ > 0`, the standardized empirical WFGCPE `(CPE_γ^x(K̂_{n+2}) - E_n) / √V_n` for i.i.d.
Weibull/Rayleigh observations does NOT converge in distribution to `𝒩(0, 1)`, because at `t = 1`
the squared characteristic function modulus is uniformly bounded below by
`exp(c - 1) / (1 + c) > exp(-1)`. -/
theorem theorem_3_2_weibull_clt_false_lt_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} {lam γ : ℝ} (hlam : 0 < lam) (hγ0 : 0 < γ)
    (hγhalf : γ < 1 / 2) (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (TauCeti.Probability.weibullMeasure 2 ((√lam)⁻¹)) P) :
    ¬ TendstoInDistribution (fun n ω ↦ (wfCumPastEntropy
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 2) ↦ T i ω) :
            Measure ℝ) (fun x ↦ x) γ ⊤ - weibullEmpiricalMean lam γ n) /
          √(weibullEmpiricalVar lam γ n))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  obtain ⟨c, hc_pos, hc_bd⟩ := theorem_3_2_lyapunov_ratio_fails_lt_half hlam hγ0 hγhalf
  intro hclt
  have hchar_lim := hclt.tendsto_charFun 1
  rw [Measure.map_id, ProbabilityTheory.charFun_gaussianReal] at hchar_lim
  have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖charFun (P.map fun ω ↦ (wfCumPastEntropy
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 2) ↦ T i ω) :
          Measure ℝ) (fun x ↦ x) γ ⊤ - weibullEmpiricalMean lam γ n) /
        √(weibullEmpiricalVar lam γ n)) 1‖ ^ 2)
      atTop (𝓝 (Real.exp (-1))) := by
    have hnorm_eq : ‖Complex.exp ((1 : ℝ) * (0 : ℝ) * Complex.I -
        ((1 : ℝ≥0) : ℂ) * (1 : ℝ) ^ 2 / 2)‖ ^ 2 = Real.exp (-1) := by
      rw [show (1 : ℝ) * (0 : ℝ) * Complex.I - ((1 : ℝ≥0) : ℂ) * (1 : ℝ) ^ 2 / 2 =
          ((-1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
      norm_num
    rw [← hnorm_eq]
    exact ((continuous_norm.pow 2).tendsto _).comp hchar_lim
  have hnorm_ge : ∀ n : ℕ, Real.exp (c - 1) / (1 + c) ≤ ‖charFun (P.map fun ω ↦ (wfCumPastEntropy
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 2) ↦ T i ω) :
          Measure ℝ) (fun x ↦ x) γ ⊤ - weibullEmpiricalMean lam γ n) /
        √(weibullEmpiricalVar lam γ n)) 1‖ ^ 2 := by
    intro n
    let N : ℕ := n + 2
    let V : ℝ := weibullEmpiricalVar lam γ n
    let r_rate : Fin (n + 1) → ℝ := fun j ↦ 2 * lam * ((N : ℝ) - ((j + 1 : ℕ) : ℝ))
    let a_coef : ℕ → ℝ := fun l ↦ (Real.Gamma (γ + 1))⁻¹ *
      (((l : ℝ) / (N : ℝ)) * (-Real.log ((l : ℝ) / (N : ℝ))) ^ γ)
    let P_exp : Measure (Fin (n + 1) → ℝ) := Measure.pi fun j ↦ expMeasure (r_rate j)
    let g_sum : (Fin (n + 1) → ℝ) → ℝ := fun w ↦
      ∑ j : Fin (n + 1), (a_coef (j + 1) / √V) * (w j - (r_rate j)⁻¹)
    let w_coef : Fin (n + 1) → ℝ := fun j ↦ weibullSpacingCoef lam γ n (j + 1) / √V
    have hV_pos : 0 < V := weibullEmpiricalVar_pos hlam hγ0 n
    have hr_pos : ∀ j : Fin (n + 1), 0 < r_rate j := fun j ↦ by
      have hlt : ((j + 1 : ℕ) : ℝ) < (N : ℝ) := by
        exact_mod_cast (by dsimp [N]; omega : j + 1 < N)
      dsimp [r_rate]; have : 0 < (N : ℝ) - ((j + 1 : ℕ) : ℝ) := sub_pos.mpr hlt; positivity
    have _ (j : Fin (n + 1)) : IsProbabilityMeasure (expMeasure (r_rate j)) :=
      isProbabilityMeasure_expMeasure (hr_pos j)
    have _ : IsProbabilityMeasure P_exp := by dsimp [P_exp]; infer_instance
    have hg_meas : Measurable g_sum :=
      Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ((measurable_pi_apply j).sub
        measurable_const)
    have hmap := (weibull_emp_rep_eq_map hlam hγ0 hindep hlaw n).2
    have hcf_eq : charFun (P.map fun ω ↦ (wfCumPastEntropy
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 2) ↦ T i ω) :
            Measure ℝ) (fun x ↦ x) γ ⊤ - weibullEmpiricalMean lam γ n) / √V) 1 =
        ∏ j : Fin (n + 1), Complex.exp (-((w_coef j : ℝ) : ℂ) * Complex.I) *
          ((1 : ℂ) / (1 - Complex.I * (w_coef j : ℂ))) := by
      rw [hmap, MeasureTheory.charFun_apply_real,
        integral_map hg_meas.aemeasurable (by fun_prop)]
      have hprod_fun : (fun w : Fin (n + 1) → ℝ ↦
          Complex.exp (((1 : ℝ) : ℂ) * (g_sum w : ℂ) * Complex.I)) =
          fun w ↦ ∏ j : Fin (n + 1),
            Complex.exp (((a_coef (j + 1) / √V * (w j - (r_rate j)⁻¹) : ℝ) : ℂ) * Complex.I) := by
        ext w; dsimp only [g_sum]
        rw [Complex.ofReal_one, one_mul, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      rw [hprod_fun]
      have hcoord : iIndepFun (fun (j : Fin (n + 1)) (w : Fin (n + 1) → ℝ) ↦ w j) P_exp :=
        iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id)
      rw [hcoord.integral_fun_prod_comp (fun j ↦ (measurable_pi_apply j).aemeasurable)
        (fun j ↦ (by fun_prop : Measurable fun x : ℝ ↦
          Complex.exp (((a_coef (j + 1) / √V * (x - (r_rate j)⁻¹) : ℝ) : ℂ) *
            Complex.I)).aestronglyMeasurable)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have heval : HasLaw (fun w : Fin (n + 1) → ℝ ↦ w j) (expMeasure (r_rate j)) P_exp :=
        (measurePreserving_eval (fun j' : Fin (n + 1) ↦ expMeasure (r_rate j')) j).hasLaw
      have hw_rel : a_coef (j + 1) / √V * (r_rate j)⁻¹ = w_coef j := by
        dsimp only [w_coef, weibullSpacingCoef, a_coef, r_rate, N]; ring
      have ha_rel : a_coef (j + 1) / √V = w_coef j * r_rate j := by
        rw [← hw_rel, inv_mul_cancel_right₀ (hr_pos j).ne']
      rw [show (fun w : Fin (n + 1) → ℝ ↦
          Complex.exp (((a_coef (j + 1) / √V * (w j - (r_rate j)⁻¹) : ℝ) : ℂ) * Complex.I)) =
          (fun x : ℝ ↦
            Complex.exp (((a_coef (j + 1) / √V * (x - (r_rate j)⁻¹) : ℝ) : ℂ) * Complex.I)) ∘
            (fun w : Fin (n + 1) → ℝ ↦ w j) from rfl,
        heval.integral_comp (by fun_prop)]
      have hsplit : (fun x : ℝ ↦
          Complex.exp (((a_coef (j + 1) / √V * (x - (r_rate j)⁻¹) : ℝ) : ℂ) * Complex.I)) =
          fun (x : ℝ) ↦ Complex.exp (-((w_coef j : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((a_coef (j + 1) / √V : ℝ) : ℂ) * (x : ℂ) * Complex.I) := by
        ext x; rw [← Complex.exp_add]; congr 1
        rw [show a_coef (j + 1) / √V * (x - (r_rate j)⁻¹) =
          a_coef (j + 1) / √V * x + (-w_coef j) by rw [← hw_rel]; ring]
        push_cast; ring
      rw [hsplit, integral_const_mul, ← MeasureTheory.charFun_apply_real,
        TauCeti.Probability.charFun_expMeasure (hr_pos j) (a_coef (j + 1) / √V)]
      congr 1; rw [ha_rel]
      have hr_ne : (r_rate j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_pos j).ne'
      rw [show (r_rate j : ℂ) - Complex.I * ((w_coef j * r_rate j : ℝ) : ℂ) =
          (r_rate j : ℂ) * (1 - Complex.I * (w_coef j : ℂ)) by push_cast; ring,
        div_mul_cancel_left₀ hr_ne, one_div]
    have hnorm_prod : ‖charFun (P.map fun ω ↦ (wfCumPastEntropy
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 2) ↦ T i ω) :
            Measure ℝ) (fun x ↦ x) γ ⊤ - weibullEmpiricalMean lam γ n) / √V) 1‖ ^ 2 =
        ∏ j : Fin (n + 1), (1 + (w_coef j) ^ 2)⁻¹ := by
      rw [hcf_eq, norm_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [norm_mul, show Complex.exp (-((w_coef j : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((-w_coef j : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, norm_div, norm_one, one_div, inv_pow,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      congr 1; simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im, one_mul, mul_zero,
        sub_self, sub_zero, mul_one, Complex.sub_im, Complex.one_im, Complex.mul_im, zero_add,
        zero_sub, neg_mul_neg]; ring
    have hsum_sq : ∑ j : Fin (n + 1), (w_coef j) ^ 2 = 1 := by
      have hterm : ∀ j : Fin (n + 1), (w_coef j) ^ 2 =
          (weibullSpacingCoef lam γ n ((j : ℕ) + 1)) ^ 2 / V := fun j ↦ by
        dsimp only [w_coef]; rw [div_pow, Real.sq_sqrt hV_pos.le]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_div,
        Fin.sum_univ_eq_sum_range (fun j ↦ (weibullSpacingCoef lam γ n (j + 1)) ^ 2) (n + 1),
        ← sum_Ico_one_eq_sum_range n (fun l ↦ (weibullSpacingCoef lam γ n l) ^ 2),
        ← weibullEmpiricalVar_eq_sum_sq, div_self hV_pos.ne']
    let j_top : Fin (n + 1) := Fin.last n
    let u : ℝ := (w_coef j_top) ^ 2
    have hu_ge : c ≤ u := by
      dsimp only [u, w_coef, j_top]
      rw [div_pow, Real.sq_sqrt hV_pos.le, Fin.val_last]
      exact hc_bd n
    have hrest_sum : ∑ j ∈ Finset.univ.erase j_top, (w_coef j) ^ 2 = 1 - u := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin (n + 1) ↦ (w_coef j) ^ 2)
        (Finset.mem_univ j_top)
      linarith [hsum_sq]
    have hprod_ge : (1 + u)⁻¹ * Real.exp (u - 1) ≤ ∏ j : Fin (n + 1), (1 + (w_coef j) ^ 2)⁻¹ := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin (n + 1) ↦ (1 + (w_coef j) ^ 2)⁻¹)
        (Finset.mem_univ j_top)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
      have hfactor : ∀ j ∈ Finset.univ.erase j_top,
          Real.exp (-(w_coef j) ^ 2) ≤ (1 + (w_coef j) ^ 2)⁻¹ := fun j _ ↦ by
        rw [Real.exp_neg]
        exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
          ((by linarith : 1 + (w_coef j) ^ 2 = (w_coef j) ^ 2 + 1).symm ▸
            Real.add_one_le_exp ((w_coef j) ^ 2))
      calc Real.exp (u - 1) = Real.exp (-∑ j ∈ Finset.univ.erase j_top, (w_coef j) ^ 2) := by
            rw [hrest_sum]; ring_nf
        _ = ∏ j ∈ Finset.univ.erase j_top, Real.exp (-(w_coef j) ^ 2) := by
            rw [← Real.exp_sum, Finset.sum_neg_distrib]
        _ ≤ ∏ j ∈ Finset.univ.erase j_top, (1 + (w_coef j) ^ 2)⁻¹ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hfactor
    have hmono_step : Real.exp (c - 1) / (1 + c) ≤ (1 + u)⁻¹ * Real.exp (u - 1) := by
      have hdiff_exp : (1 + (u - c)) * (1 + c) ≤ Real.exp (u - c) * (1 + c) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (u - c)]) (by positivity)
      have hpoly : 1 + u ≤ Real.exp (u - c) * (1 + c) := by
        nlinarith [hc_pos, hu_ge, hdiff_exp]
      rw [mul_comm (1 + u)⁻¹, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      calc Real.exp (c - 1) * (1 + u)
          ≤ Real.exp (c - 1) * (Real.exp (u - c) * (1 + c)) :=
            mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
        _ = Real.exp (u - 1) * (1 + c) := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hnorm_prod]
    exact hmono_step.trans hprod_ge
  have hle_lim : Real.exp (c - 1) / (1 + c) ≤ Real.exp (-1) :=
    ge_of_tendsto hnorm_lim (Eventually.of_forall hnorm_ge)
  have hlt_lim : Real.exp (-1) < Real.exp (c - 1) / (1 + c) := by
    rw [lt_div_iff₀ (by positivity)]
    have hlt_exp : 1 + c < Real.exp c := by linarith [Real.add_one_lt_exp hc_pos.ne']
    calc Real.exp (-1) * (1 + c) < Real.exp (-1) * Real.exp c :=
          mul_lt_mul_of_pos_left hlt_exp (Real.exp_pos _)
      _ = Real.exp (c - 1) := by rw [← Real.exp_add]; ring_nf
  linarith

/-- Explicit unconditioned counterexample witness for Theorem 3.2 at `λ = 1`, `γ = 1 / 4`
on `Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.weibullMeasure 2 1)`
(`manuscript.tex:743`). -/
theorem theorem_3_2_weibull_clt_counterexample :
    let μ := TauCeti.Probability.weibullMeasure 2 ((√(1 : ℝ))⁻¹)
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
    let T : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
    ∃ (_ : IsProbabilityMeasure P), iIndepFun T P ∧ (∀ j, HasLaw (T j) μ P) ∧
      ¬ TendstoInDistribution (fun n ω ↦ (wfCumPastEntropy
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 2) ↦ T i ω) :
              Measure ℝ) (fun x ↦ x) (1 / 4) ⊤ - weibullEmpiricalMean 1 (1 / 4) n) /
            √(weibullEmpiricalVar 1 (1 / 4) n))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  intro μ P T
  have _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure zero_lt_two (by norm_num)
  have hP : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hind : iIndepFun T P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hlaw : ∀ j : ℕ, HasLaw (T j) μ P := fun j ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) j).hasLaw
  exact ⟨hP, hind, hlaw, theorem_3_2_weibull_clt_false_lt_half
    (lam := 1) (γ := 1 / 4) one_pos (by norm_num) (by norm_num) hind hlaw⟩

private lemma weibull2Measure_eq {lam : ℝ} (hlam : 0 < lam) :
    weibull2Measure lam = TauCeti.Probability.weibullMeasure 2 ((√lam)⁻¹) := by
  let _ := isProbabilityMeasure_weibull2Measure hlam
  let _ := TauCeti.Probability.isProbabilityMeasure_weibullMeasure zero_lt_two
    (inv_pos.mpr (Real.sqrt_pos.mpr hlam))
  apply Measure.eq_of_cdf; ext x
  rw [cdf_weibull2Measure hlam x,
    TauCeti.Probability.cdf_weibullMeasure_eq zero_lt_two
      (inv_pos.mpr (Real.sqrt_pos.mpr hlam)) x]
  split_ifs with hx
  · rfl
  · congr 2; rw [div_inv_eq_mul, Real.rpow_two, mul_pow, Real.sq_sqrt hlam.le]; ring

private lemma aemeasurable_empiricalWfCumPastEntropy_id {lam γ : ℝ} (hlam : 0 < lam)
    (hγ : 0 < γ) (n : ℕ) :
    AEMeasurable (fun x : Fin (n + 2) → ℝ ↦ empiricalWfCumPastEntropy x (fun x ↦ x) γ ⊤)
      (Measure.pi fun _ : Fin (n + 2) ↦ weibull2Measure lam) := by
  let _ := isProbabilityMeasure_weibull2Measure hlam
  let P_W : Measure (Fin (n + 2) → ℝ) := Measure.pi fun _ : Fin (n + 2) ↦ weibull2Measure lam
  let g : (Fin (n + 2) → ℝ) → ℝ := fun x ↦ (Real.Gamma (γ + 1))⁻¹ *
    ∑ l ∈ (Finset.Ico 1 (n + 2)).attach,
      ((TauCeti.orderStatistic ⟨l.1, (Finset.mem_Ico.mp l.2).2⟩ x ^ 2 -
        TauCeti.orderStatistic ⟨l.1 - 1, by have := Finset.mem_Ico.mp l.2; omega⟩ x ^ 2) / 2) *
        ((l.1 : ℝ) / ((n + 2 : ℕ) : ℝ)) * (-Real.log ((l.1 : ℝ) / ((n + 2 : ℕ) : ℝ))) ^ γ
  have hg_meas : Measurable g := by dsimp only [g]; fun_prop
  have hae_pos : ∀ᵐ x ∂P_W, ∀ i : Fin (n + 2), 0 ≤ x i := ae_all_iff.mpr fun i ↦ by
    have hc := (measurePreserving_eval (fun _ : Fin (n + 2) ↦ weibull2Measure lam) i).map_eq
    have hae0 : ∀ᵐ x ∂P_W, 0 < x i := by
      rw [ae_iff]; convert TauCeti.Probability.weibullMeasure_Iic_zero 2 ((√lam)⁻¹) using 1
      rw [← weibull2Measure_eq hlam, ← hc,
        Measure.map_apply (measurable_pi_apply i) measurableSet_Iic]
      congr 1; ext x; simp
    exact hae0.mono fun x hx ↦ hx.le
  refine hg_meas.aemeasurable.congr ?_
  filter_upwards [hae_pos] with x hx
  rw [eq3_2_empiricalWfCumPastEntropy_linear x hx (fun _ ↦ le_top) hγ]
  dsimp only [g]; congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]

/-- Exact horizon-`⊤` expectation identity bridging `∫ empiricalWfCumPastEntropy ∂P` for i.i.d.
Weibull/Rayleigh observations with linear weight `ψ(x) = x` to `weibullEmpiricalMean lam γ n`
(`manuscript.tex:722, 743`). -/
theorem theorem_3_2_weibull_mean_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (TauCeti.Probability.weibullMeasure 2 ((√lam)⁻¹)) P) (n : ℕ) :
    ∫ ω, empiricalWfCumPastEntropy (fun i : Fin (n + 2) ↦ T i ω) (fun x ↦ x) γ ⊤ ∂P =
      weibullEmpiricalMean lam γ n := by
  let _ := isProbabilityMeasure_weibull2Measure hlam
  have hlaw' : ∀ j, HasLaw (T j) (weibull2Measure lam) P :=
    fun j ↦ (weibull2Measure_eq hlam).symm ▸ hlaw j
  have hlaw_T : HasLaw (fun ω (i : Fin (n + 2)) ↦ T i ω)
      (Measure.pi fun _ : Fin (n + 2) ↦ weibull2Measure lam) P :=
    (hindep.precomp Fin.val_injective).hasLaw_pi fun i ↦ hlaw' (i : ℕ)
  let f : (Fin (n + 2) → ℝ) → ℝ := fun x ↦ empiricalWfCumPastEntropy x (fun x ↦ x) γ ⊤
  change ∫ ω, (f ∘ fun ω (i : Fin (n + 2)) ↦ T i ω) ω ∂P = _
  rw [hlaw_T.integral_comp
      (aemeasurable_empiricalWfCumPastEntropy_id hlam hγ n).aestronglyMeasurable,
    example3_2_weibull_mean hlam hγ]
  dsimp only [weibullEmpiricalMean]; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; push_cast; ring

/-- Exact horizon-`⊤` variance identity bridging `Var[empiricalWfCumPastEntropy; P]` for i.i.d.
Weibull/Rayleigh observations with linear weight `ψ(x) = x` to `weibullEmpiricalVar lam γ n`
(`manuscript.tex:726, 743`). -/
theorem theorem_3_2_weibull_var_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (TauCeti.Probability.weibullMeasure 2 ((√lam)⁻¹)) P) (n : ℕ) :
    Var[fun ω ↦ empiricalWfCumPastEntropy (fun i : Fin (n + 2) ↦ T i ω) (fun x ↦ x) γ ⊤; P] =
      weibullEmpiricalVar lam γ n := by
  let _ := isProbabilityMeasure_weibull2Measure hlam
  have hlaw' : ∀ j, HasLaw (T j) (weibull2Measure lam) P :=
    fun j ↦ (weibull2Measure_eq hlam).symm ▸ hlaw j
  have hlaw_T : HasLaw (fun ω (i : Fin (n + 2)) ↦ T i ω)
      (Measure.pi fun _ : Fin (n + 2) ↦ weibull2Measure lam) P :=
    (hindep.precomp Fin.val_injective).hasLaw_pi fun i ↦ hlaw' (i : ℕ)
  let f : (Fin (n + 2) → ℝ) → ℝ := fun x ↦ empiricalWfCumPastEntropy x (fun x ↦ x) γ ⊤
  change Var[f ∘ fun ω (i : Fin (n + 2)) ↦ T i ω; P] = _
  rw [← variance_map
      (hlaw_T.map_eq.symm ▸ aemeasurable_empiricalWfCumPastEntropy_id hlam hγ n)
      hlaw_T.aemeasurable,
    hlaw_T.map_eq, example3_2_weibull_variance hlam hγ]
  dsimp only [weibullEmpiricalVar]; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [mul_pow, rpow_two_mul_gamma_eq (Finset.mem_Ico.mp hl).2 γ]; push_cast; ring

/-- Moment-normalized formulation of **Theorem 3.2 (`manuscript.tex:742-748`)**, directly expressing
the centering expectation `∫ empiricalWfCumPastEntropy ∂P` and variance
`Var[empiricalWfCumPastEntropy; P]` on `(0, ∞)` for `1 / 2 ≤ γ`. -/
theorem theorem_3_2_weibull_clt_empirical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} {lam γ : ℝ} (hlam : 0 < lam) (hγ : 1 / 2 ≤ γ)
    (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (TauCeti.Probability.weibullMeasure 2 ((√lam)⁻¹)) P) :
    TendstoInDistribution (fun n ω ↦
          (empiricalWfCumPastEntropy (fun i : Fin (n + 2) ↦ T i ω) (fun x ↦ x) γ ⊤ -
            ∫ ω', empiricalWfCumPastEntropy (fun i : Fin (n + 2) ↦ T i ω') (fun x ↦ x) γ ⊤ ∂P) /
          √(Var[fun ω' ↦ empiricalWfCumPastEntropy (fun i : Fin (n + 2) ↦ T i ω') (fun x ↦ x) γ ⊤;
            P]))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  have hγpos : 0 < γ := by linarith
  have hclt := theorem_3_2_weibull_clt hlam hγ hindep hlaw
  refine hclt.congr (fun n ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
  simp_rw [theorem_3_2_weibull_mean_eq hlam hγpos hindep hlaw n,
    theorem_3_2_weibull_var_eq hlam hγpos hindep hlaw n,
    empiricalWfCumPastEntropy_def]

end Papers.arxiv_2106_10312
