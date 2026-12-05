module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Davies, Tongseok Lim, Robert J.
   McCann, "Classifying Minimum Energy States for Interacting Particles: Spherical Shells",
   arXiv:2107.11718, https://arxiv.org/abs/2107.11718, DOI: https://doi.org/10.1137/21m1455309.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11718.Defs
public import Papers.arxiv_2107_11718.LopesConvexity
public import Papers.arxiv_2107_11718.ShellDisintegration
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.MeasureTheory.Function.Floor
import Papers.arxiv_2107_11718.Existence
import Papers.arxiv_2107_11718.PotentialRegularity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.Probability.Distributions.Uniform.AddCircle
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Planar Discrete Rings, Symmetries, Steady States, and `$d_\infty$` Approximation

Defines uniformly spaced `k`-point discrete rings `discreteRing k r` in `ℝ²`, planar rotation
`planarRotFinTwo` and axis reflection `planarReflectFinTwo`, the steady-state predicate
`IsSteadyState`, and the uniform `$d_\infty$`-Wasserstein approximation of `sphericalShell 2 r`
by `discreteRing k r` (`main.tex`, `arXiv:2107.11718`).

## Main declarations

* Planar isometries and discrete rings:
  `Papers.arxiv_2107_11718.planarRotFinTwo`,
  `Papers.arxiv_2107_11718.planarReflectFinTwo`,
  `Papers.arxiv_2107_11718.discreteRingPoint`, `Papers.arxiv_2107_11718.discreteRing`,
  `Papers.arxiv_2107_11718.discreteRing_map_rot`,
  `Papers.arxiv_2107_11718.discreteRing_map_reflect`,
  `Papers.arxiv_2107_11718.isCentered_discreteRing`.
* Steady states and radial reflection reduction:
  `Papers.arxiv_2107_11718.IsSteadyState`,
  `Papers.arxiv_2107_11718.IsWInftyLocalMinimizer.isSteadyState`,
  `Papers.arxiv_2107_11718.fderiv_potentialConv_eq_zero_of_apply_single_zero`.
* Uniform `$d_\infty$` approximation and continuous quadrature convergence:
  `Papers.arxiv_2107_11718.wassersteinEDist_top_sphericalShell_le`,
  `Papers.arxiv_2107_11718.wassersteinEDist_top_discreteRing_sphericalShell_le`,
  `Papers.arxiv_2107_11718.tendsto_integral_discreteRing_one`.

## Source correspondence

* `main.tex` (lines 963–996):
  Eq. (4.1) and uniform `$d_\infty$` approximation of `\sigma_r` by `\omega_{k, r}`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_11718

/-! ### Section 1: Planar symmetries, discrete ring measures, and steady states -/

section DiscreteRingsDefs

/-- Planar rotation by angle `θ` in `ℝ²` (`planarRot` in the `(e₀, e₁)` coordinate plane). -/
def planarRotFinTwo (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  planarRot (by simp [PiLp.norm_single] :
      ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (by simp [PiLp.norm_single] :
      ‖(EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (by simp [EuclideanSpace.inner_single_right] :
      ⟪(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))⟫ = 0) θ

@[simp, grind =]
theorem planarRotFinTwo_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotFinTwo θ x =
      WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1,
        Real.sin θ * x 0 + Real.cos θ * x 1] := by
  rw [planarRotFinTwo, planarRot_apply]
  have h0 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), x⟫ = x 0 := by
    simp [EuclideanSpace.inner_single_left]
  have h1 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), x⟫ = x 1 := by
    simp [EuclideanSpace.inner_single_left]
  rw [h0, h1]
  ext i; fin_cases i <;> simp <;> ring

@[simp]
theorem planarRotFinTwo_zero :
    planarRotFinTwo 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [planarRotFinTwo, planarRot_zero]

theorem planarRotFinTwo_add (θ₁ θ₂ : ℝ) :
    planarRotFinTwo (θ₁ + θ₂) = (planarRotFinTwo θ₂).trans (planarRotFinTwo θ₁) := by
  rw [planarRotFinTwo, planarRotFinTwo, planarRotFinTwo, planarRot_add]

@[simp]
theorem planarRotFinTwo_symm (θ : ℝ) :
    (planarRotFinTwo θ).symm = planarRotFinTwo (-θ) := by
  rw [planarRotFinTwo, planarRotFinTwo, planarRot_symm]

/-- Reflection across the first coordinate axis `(x₀, x₁) ↦ (x₀, -x₁)` in `ℝ²`. -/
def planarReflectFinTwo :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 0, -x 1]
  invFun x := WithLp.toLp 2 ![x 0, -x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp

@[simp, grind =]
theorem planarReflectFinTwo_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarReflectFinTwo x = WithLp.toLp 2 ![x 0, -x 1] := by
  rfl

theorem planarReflectFinTwo_smul_single_zero (r : ℝ) :
    planarReflectFinTwo (r • EuclideanSpace.single (0 : Fin 2) 1) =
      r • EuclideanSpace.single (0 : Fin 2) 1 := by
  ext i; fin_cases i <;> simp

theorem planarReflectFinTwo_single_one :
    planarReflectFinTwo (EuclideanSpace.single (1 : Fin 2) 1) =
      -EuclideanSpace.single (1 : Fin 2) 1 := by
  ext i; fin_cases i <;> simp

/-- Vertex `m : Fin k` of the regular `k`-gon discrete ring of radius `r` in `ℝ²`. -/
def discreteRingPoint (k : ℕ) (r : ℝ) (m : Fin k) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r * Real.cos (2 * Real.pi * (m : ℝ) / k),
    r * Real.sin (2 * Real.pi * (m : ℝ) / k)]

theorem discreteRingPoint_def (k : ℕ) (r : ℝ) (m : Fin k) :
    discreteRingPoint k r m =
      WithLp.toLp 2 ![r * Real.cos (2 * Real.pi * (m : ℝ) / k),
        r * Real.sin (2 * Real.pi * (m : ℝ) / k)] := by
  rw [discreteRingPoint]

@[simp, grind =]
theorem discreteRingPoint_apply_zero (k : ℕ) (r : ℝ) (m : Fin k) :
    discreteRingPoint k r m 0 = r * Real.cos (2 * Real.pi * (m : ℝ) / k) := by
  rw [discreteRingPoint_def]; rfl

@[simp, grind =]
theorem discreteRingPoint_apply_one (k : ℕ) (r : ℝ) (m : Fin k) :
    discreteRingPoint k r m 1 = r * Real.sin (2 * Real.pi * (m : ℝ) / k) := by
  rw [discreteRingPoint_def]; rfl

/-- The `0`-th discrete ring vertex lies at `(r, 0) = r • e₀`. -/
theorem discreteRingPoint_zero_eq_smul {k : ℕ} (hk : k ≠ 0) (r : ℝ) :
    discreteRingPoint k r ⟨0, Nat.pos_of_ne_zero hk⟩ =
      r • EuclideanSpace.single (0 : Fin 2) 1 := by
  ext i; fin_cases i <;> simp

/-- Every vertex of `discreteRingPoint k r` has Euclidean norm `|r|`. -/
theorem norm_discreteRingPoint (k : ℕ) (r : ℝ) (m : Fin k) :
    ‖discreteRingPoint k r m‖ = |r| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    discreteRingPoint_apply_zero, discreteRingPoint_apply_one]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq (2 * Real.pi * (m : ℝ) / k)

/-- Uniformly spaced `k`-point discrete ring probability measure `ω_{k, r}` on the circle of
radius `r` in `ℝ²` (defaulting to `Measure.dirac 0` when `k = 0`). -/
def discreteRing (k : ℕ) (r : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  if k = 0 then Measure.dirac 0
  else (k : ℝ≥0∞)⁻¹ • ∑ m : Fin k, Measure.dirac (discreteRingPoint k r m)

theorem discreteRing_def (k : ℕ) (r : ℝ) :
    discreteRing k r =
      if k = 0 then Measure.dirac 0
      else (k : ℝ≥0∞)⁻¹ • ∑ m : Fin k, Measure.dirac (discreteRingPoint k r m) := by
  rw [discreteRing]

@[simp, grind =]
theorem discreteRing_zero (r : ℝ) : discreteRing 0 r = Measure.dirac 0 := by
  simp [discreteRing_def]

theorem discreteRing_of_ne_zero {k : ℕ} (hk : k ≠ 0) (r : ℝ) :
    discreteRing k r =
      (k : ℝ≥0∞)⁻¹ • ∑ m : Fin k, Measure.dirac (discreteRingPoint k r m) := by
  simp [discreteRing_def, hk]

theorem discreteRing_zero_radius (k : ℕ) : discreteRing k 0 = Measure.dirac 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [discreteRing_of_ne_zero hk]
    have hpt : ∀ m : Fin k, discreteRingPoint k 0 m = 0 := fun m ↦ by
      ext i; fin_cases i <;> simp
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞ k (Measure.dirac 0), smul_smul,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hk) (ENNReal.natCast_ne_top k), one_smul]

instance isProbabilityMeasure_discreteRing (k : ℕ) (r : ℝ) :
    IsProbabilityMeasure (discreteRing k r) := by
  by_cases hk : k = 0
  · subst hk; rw [discreteRing_zero]; infer_instance
  · rw [discreteRing_of_ne_zero hk]
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ]
    simp only [measure_univ, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hk) (ENNReal.natCast_ne_top k)

theorem hasCompactSupportMeasure_discreteRing (k : ℕ) (r : ℝ) :
    HasCompactSupportMeasure (discreteRing k r) := by
  by_cases hk : k = 0
  · subst hk; rw [discreteRing_zero]; exact hasCompactSupportMeasure_dirac 0
  · rw [hasCompactSupportMeasure_iff_exists_isCompact]
    refine ⟨inferInstance, Set.range (discreteRingPoint k r),
      (Set.finite_range _).isCompact, ?_⟩
    rw [discreteRing_of_ne_zero hk, smul_apply, ← Measure.sum_fintype,
      Measure.sum_apply _ (Set.finite_range _).isClosed.measurableSet.compl]
    simp [Measure.dirac_apply' _ (Set.finite_range _).isClosed.measurableSet.compl]

theorem support_discreteRing {k : ℕ} (hk : k ≠ 0) (r : ℝ) :
    (discreteRing k r).support = Set.range (discreteRingPoint k r) := by
  rw [discreteRing_of_ne_zero hk,
    Measure.support_smul_measure _ _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top k)),
    ← Measure.sum_fintype]
  ext y; rw [Measure.mem_support_iff_forall]
  refine ⟨fun hy ↦ ?_, fun ⟨m, hm⟩ U hU ↦ ?_⟩
  · by_contra hnot
    have hopen : IsOpen (Set.range (discreteRingPoint k r))ᶜ :=
      (Set.finite_range _).isClosed.isOpen_compl
    have h0 : Measure.sum (fun m : Fin k ↦ Measure.dirac (discreteRingPoint k r m))
        (Set.range (discreteRingPoint k r))ᶜ = 0 := by
      rw [Measure.sum_apply _ hopen.measurableSet]
      simp [Measure.dirac_apply' _ hopen.measurableSet]
    exact (hy _ (hopen.mem_nhds hnot)).ne' h0
  · subst hm; obtain ⟨V, hVU, hVopen, hVx⟩ := _root_.mem_nhds_iff.mp hU
    refine lt_of_lt_of_le ?_ (measure_mono hVU)
    rw [Measure.sum_apply _ hVopen.measurableSet, tsum_fintype]
    have hpos : (0 : ℝ≥0∞) < Measure.dirac (discreteRingPoint k r m) V := by
      rw [Measure.dirac_apply' _ hVopen.measurableSet, Set.indicator_of_mem hVx]; exact zero_lt_one
    exact hpos.trans_le
      (Finset.single_le_sum_of_canonicallyOrdered
        (f := fun b ↦ Measure.dirac (discreteRingPoint k r b) V) (Finset.mem_univ m))

theorem integral_discreteRing {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {k : ℕ} (hk : k ≠ 0) (r : ℝ) (f : EuclideanSpace ℝ (Fin 2) → F) :
    ∫ x, f x ∂discreteRing k r =
      (k : ℝ)⁻¹ • ∑ m : Fin k, f (discreteRingPoint k r m) := by
  rw [discreteRing_of_ne_zero hk, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp))]
  simp_rw [integral_dirac]

/-- Planar rotation by `2π / k` shifts `discreteRingPoint k r m` to the next vertex modulo `k`. -/
theorem planarRotFinTwo_discreteRingPoint {k : ℕ} (hk : k ≠ 0) (r : ℝ) (m : Fin k) :
    planarRotFinTwo (2 * Real.pi / k) (discreteRingPoint k r m) =
      discreteRingPoint k r ⟨((m : ℕ) + 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero hk)⟩ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hcos : Real.cos (2 * Real.pi * ((((m : ℕ) + 1) % k : ℕ) : ℝ) / k) =
      Real.cos (2 * Real.pi * (m : ℝ) / k + 2 * Real.pi / k) := by
    by_cases hwrap : (m : ℕ) + 1 < k
    · rw [Nat.mod_eq_of_lt hwrap, Nat.cast_add, Nat.cast_one]; ring_nf
    · have hm : (m : ℕ) + 1 = k := by omega
      rw [hm, Nat.mod_self, Nat.cast_zero, mul_zero, zero_div]
      have hsum : 2 * Real.pi * (m : ℝ) / k + 2 * Real.pi / k = 2 * Real.pi := by
        have hm' : (m : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hm
        calc 2 * Real.pi * (m : ℝ) / k + 2 * Real.pi / k
            = 2 * Real.pi * ((m : ℝ) + 1) / k := by ring
          _ = 2 * Real.pi * (k : ℝ) / k := by rw [hm']
          _ = 2 * Real.pi := by field_simp [hk_pos.ne']
      rw [hsum, Real.cos_zero, Real.cos_two_pi]
  have hsin : Real.sin (2 * Real.pi * ((((m : ℕ) + 1) % k : ℕ) : ℝ) / k) =
      Real.sin (2 * Real.pi * (m : ℝ) / k + 2 * Real.pi / k) := by
    by_cases hwrap : (m : ℕ) + 1 < k
    · rw [Nat.mod_eq_of_lt hwrap, Nat.cast_add, Nat.cast_one]; ring_nf
    · have hm : (m : ℕ) + 1 = k := by omega
      rw [hm, Nat.mod_self, Nat.cast_zero, mul_zero, zero_div]
      have hsum : 2 * Real.pi * (m : ℝ) / k + 2 * Real.pi / k = 2 * Real.pi := by
        have hm' : (m : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hm
        calc 2 * Real.pi * (m : ℝ) / k + 2 * Real.pi / k
            = 2 * Real.pi * ((m : ℝ) + 1) / k := by ring
          _ = 2 * Real.pi * (k : ℝ) / k := by rw [hm']
          _ = 2 * Real.pi := by field_simp [hk_pos.ne']
      rw [hsum, Real.sin_zero, Real.sin_two_pi]
  ext i; fin_cases i
  · simp [planarRotFinTwo_apply, discreteRingPoint_apply_zero, discreteRingPoint_apply_one,
      hcos, Real.cos_add]; ring
  · simp [planarRotFinTwo_apply, discreteRingPoint_apply_zero, discreteRingPoint_apply_one,
      hsin, Real.sin_add]; ring

/-- Rotation by `2π / k` leaves `discreteRing k r` invariant. -/
theorem discreteRing_map_rot (k : ℕ) (r : ℝ) :
    (discreteRing k r).map (planarRotFinTwo (2 * Real.pi / k)) = discreteRing k r := by
  by_cases hk : k = 0
  · subst hk; simp [discreteRing_zero]
  · have : NeZero k := ⟨hk⟩
    rw [discreteRing_of_ne_zero hk,
      Measure.map_smul _ (planarRotFinTwo _).continuous.measurable.aemeasurable,
      Measure.map_finset_sum' (planarRotFinTwo _).continuous.measurable.aemeasurable]
    congr 1
    simp_rw [Measure.map_dirac' (planarRotFinTwo _).continuous.measurable,
      planarRotFinTwo_discreteRingPoint hk]
    have hnext : ∀ m : Fin k,
        (⟨((m : ℕ) + 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero hk)⟩ : Fin k) = m + 1 := by
      intro m; ext
      by_cases hk1 : k = 1
      · subst hk1; simp [Subsingleton.elim m 0]
      · have h1lt : 1 < k := by omega
        simp [Fin.val_add, Nat.mod_eq_of_lt h1lt]
    simp_rw [hnext]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin k))
      (fun m ↦ Measure.dirac (discreteRingPoint k r m))

private lemma planarReflectFinTwo_discreteRingPoint {k : ℕ} (hk : k ≠ 0) (r : ℝ) (m : Fin k) :
    planarReflectFinTwo (discreteRingPoint k r m) = discreteRingPoint k r (-m) := by
  have : NeZero k := ⟨hk⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hcos : Real.cos (2 * Real.pi * ((-m : Fin k) : ℝ) / k) =
      Real.cos (2 * Real.pi * (m : ℝ) / k) := by
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hval : ((-m : Fin k) : ℕ) = k - (m : ℕ) := by
        simp [Fin.val_neg, hm0]
      have hcast : (((k - (m : ℕ) : ℕ) : ℝ)) = (k : ℝ) - (m : ℝ) :=
        Nat.cast_sub m.isLt.le
      rw [hval, hcast, show 2 * Real.pi * ((k : ℝ) - (m : ℝ)) / k =
        2 * Real.pi - 2 * Real.pi * (m : ℝ) / k by field_simp [hk_pos.ne'],
        Real.cos_two_pi_sub]
  have hsin : Real.sin (2 * Real.pi * ((-m : Fin k) : ℝ) / k) =
      -Real.sin (2 * Real.pi * (m : ℝ) / k) := by
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hval : ((-m : Fin k) : ℕ) = k - (m : ℕ) := by
        simp [Fin.val_neg, hm0]
      have hcast : (((k - (m : ℕ) : ℕ) : ℝ)) = (k : ℝ) - (m : ℝ) :=
        Nat.cast_sub m.isLt.le
      rw [hval, hcast, show 2 * Real.pi * ((k : ℝ) - (m : ℝ)) / k =
        2 * Real.pi - 2 * Real.pi * (m : ℝ) / k by field_simp [hk_pos.ne'],
        Real.sin_two_pi_sub]
  ext i; fin_cases i
  · simp [planarReflectFinTwo_apply, discreteRingPoint_apply_zero, hcos]
  · simp [planarReflectFinTwo_apply, discreteRingPoint_apply_one, hsin]

/-- Reflection across the first coordinate axis leaves `discreteRing k r` invariant. -/
theorem discreteRing_map_reflect (k : ℕ) (r : ℝ) :
    (discreteRing k r).map planarReflectFinTwo = discreteRing k r := by
  by_cases hk : k = 0
  · subst hk; rw [discreteRing_zero, Measure.map_dirac' planarReflectFinTwo.continuous.measurable]
    congr 1; ext i; fin_cases i <;> simp
  · rw [discreteRing_of_ne_zero hk,
      Measure.map_smul _ planarReflectFinTwo.continuous.measurable.aemeasurable,
      Measure.map_finset_sum' planarReflectFinTwo.continuous.measurable.aemeasurable]
    congr 1
    simp_rw [Measure.map_dirac' planarReflectFinTwo.continuous.measurable,
      planarReflectFinTwo_discreteRingPoint hk]
    exact Equiv.sum_comp (Equiv.neg (Fin k))
      (fun m ↦ Measure.dirac (discreteRingPoint k r m))

/-- Every discrete ring with `2 ≤ k` has zero center of mass (`IsCentered`), proved via
`2π / k`-rotational invariance. -/
theorem isCentered_discreteRing {k : ℕ} (hk : 2 ≤ k) (r : ℝ) :
    IsCentered (discreteRing k r) := by
  have hsupp := hasCompactSupportMeasure_discreteRing k r
  have hid : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x) (discreteRing k r) :=
    hsupp.integrable_continuous continuous_id
  rw [isCentered_iff]
  refine ⟨inferInstance, hsupp.integrable_norm, ?_⟩
  let θ : ℝ := 2 * Real.pi / k
  let R := planarRotFinTwo θ
  let m : EuclideanSpace ℝ (Fin 2) := ∫ x, x ∂discreteRing k r
  have hRm : R m = m := by
    calc R m = ∫ x, R x ∂discreteRing k r :=
          (R.toContinuousLinearMap.integral_comp_comm hid).symm
      _ = ∫ x, x ∂((discreteRing k r).map R) :=
          (integral_map R.continuous.measurable.aemeasurable aestronglyMeasurable_id).symm
      _ = m := by rw [discreteRing_map_rot k r]
  have h0 : (Real.cos θ - 1) * m 0 - Real.sin θ * m 1 = 0 := by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hRm
    rw [planarRotFinTwo_apply] at hc
    change Real.cos θ * m 0 - Real.sin θ * m 1 = m 0 at hc
    linarith
  have h1 : Real.sin θ * m 0 + (Real.cos θ - 1) * m 1 = 0 := by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hRm
    rw [planarRotFinTwo_apply] at hc
    change Real.sin θ * m 0 + Real.cos θ * m 1 = m 1 at hc
    linarith
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ Real.pi := by
    dsimp only [θ]
    refine (div_le_iff₀ (by positivity)).mpr ?_
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  have hcos_lt : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, hθ_le⟩ hθ_pos
  have hden : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 ≠ 0 := by nlinarith
  have hm0 : ((Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2) * m 0 = 0 := by
    linear_combination (Real.cos θ - 1) * h0 + Real.sin θ * h1
  have hm1 : ((Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2) * m 1 = 0 := by
    linear_combination -Real.sin θ * h0 + (Real.cos θ - 1) * h1
  have hz0 : m 0 = 0 := mul_left_cancel₀ hden (by simpa using hm0)
  have hz1 : m 1 = 0 := mul_left_cancel₀ hden (by simpa using hm1)
  ext i; fin_cases i <;> simp [m, hz0, hz1]

/-- A measure `μ` on `ℝ^n` is a steady state for `interactionKernel α β` when the Fréchet
derivative of `potentialConv (interactionKernel α β) μ` vanishes at every point of `μ.support`. -/
def IsSteadyState (n : ℕ) (α β : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ μ.support, fderiv ℝ (potentialConv (interactionKernel α β) μ) x = 0

theorem isSteadyState_def (n : ℕ) (α β : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsSteadyState n α β μ ↔
      ∀ x ∈ μ.support, fderiv ℝ (potentialConv (interactionKernel α β) μ) x = 0 := by
  rw [IsSteadyState]

@[simp, grind =]
theorem isSteadyState_iff {n : ℕ} {α β : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsSteadyState n α β μ ↔
      ∀ x ∈ μ.support, fderiv ℝ (potentialConv (interactionKernel α β) μ) x = 0 := by
  rw [IsSteadyState]

/-- Any steady state satisfies `fderiv ℝ (potentialConv (interactionKernel α β) μ) x = 0`
`μ`-almost everywhere. -/
theorem IsSteadyState.ae_fderiv_eq_zero {n : ℕ} {α β : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : IsSteadyState n α β μ) :
    ∀ᵐ x ∂μ, fderiv ℝ (potentialConv (interactionKernel α β) μ) x = 0 :=
  (ae_iff.mpr Measure.measure_compl_support).mono (isSteadyState_iff.mp h)

/-- Every compactly supported `$d_\infty$`-local minimizer for `1 < β < α` is a steady state. -/
theorem IsWInftyLocalMinimizer.isSteadyState {n : ℕ} {α β : ℝ} (hβ : 1 < β) (hβα : β < α)
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hmin : IsWInftyLocalMinimizer (interactionKernel α β) {ν | HasCompactSupportMeasure ν} μ) :
    IsSteadyState n α β μ :=
  isSteadyState_iff.mpr (hmin.fderiv_potentialConv_eq_zero hβ hβα)

/-- If `μ` is compactly supported and invariant under reflection across the first coordinate axis,
vanishing of `fderiv ℝ (potentialConv (interactionKernel α β) μ) (r • e₀)` along `e₀` implies full
vanishing of the Fréchet derivative at `r • e₀`. -/
theorem fderiv_potentialConv_eq_zero_of_apply_single_zero {α β r : ℝ}
    (hβ : 1 < β) (hβα : β < α) {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    (hμ_supp : HasCompactSupportMeasure μ) (hμ_ref : μ.map planarReflectFinTwo = μ)
    (h0 : fderiv ℝ (potentialConv (interactionKernel α β) μ)
        (r • EuclideanSpace.single (0 : Fin 2) 1) (EuclideanSpace.single (0 : Fin 2) 1) = 0) :
    fderiv ℝ (potentialConv (interactionKernel α β) μ)
        (r • EuclideanSpace.single (0 : Fin 2) 1) = 0 := by
  have := hμ_supp.isProbabilityMeasure
  let V := potentialConv (interactionKernel α β) μ
  let x₀ : EuclideanSpace ℝ (Fin 2) := r • EuclideanSpace.single (0 : Fin 2) 1
  have hdiff : DifferentiableAt ℝ V x₀ :=
    differentiable_potentialConv_interactionKernel hβ hβα
      (hμ_supp.integrable_norm_rpow (zero_lt_one.trans (hβ.trans hβα)).le) x₀
  have hV_ref : V ∘ planarReflectFinTwo = V := by
    ext z; simp only [Function.comp_apply, V]
    have hinv := potentialConv_map_linearIsometryEquiv (measurable_interactionKernel α β)
      planarReflectFinTwo
      (interactionKernel_apply_linearIsometryEquiv α β planarReflectFinTwo) μ z
    rwa [hμ_ref] at hinv
  have hcomp : HasFDerivAt (V ∘ planarReflectFinTwo)
      ((fderiv ℝ V (planarReflectFinTwo x₀)).comp planarReflectFinTwo.toContinuousLinearMap)
      x₀ := by
    have hdiff_ref : DifferentiableAt ℝ V (planarReflectFinTwo x₀) := by
      rw [planarReflectFinTwo_smul_single_zero]; exact hdiff
    exact hdiff_ref.hasFDerivAt.comp x₀ planarReflectFinTwo.toContinuousLinearMap.hasFDerivAt
  rw [hV_ref, planarReflectFinTwo_smul_single_zero] at hcomp
  have hfd : (fderiv ℝ V x₀).comp planarReflectFinTwo.toContinuousLinearMap = fderiv ℝ V x₀ :=
    hcomp.fderiv.symm
  have h1_raw := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦
    L (EuclideanSpace.single (1 : Fin 2) 1)) hfd
  change fderiv ℝ V x₀ (planarReflectFinTwo (EuclideanSpace.single (1 : Fin 2) 1)) =
      fderiv ℝ V x₀ (EuclideanSpace.single (1 : Fin 2) 1) at h1_raw
  rw [planarReflectFinTwo_single_one, map_neg] at h1_raw
  have h1 : fderiv ℝ (potentialConv (interactionKernel α β) μ)
      (r • EuclideanSpace.single (0 : Fin 2) 1) (EuclideanSpace.single (1 : Fin 2) 1) = 0 := by
    change fderiv ℝ V x₀ (EuclideanSpace.single (1 : Fin 2) 1) = 0
    linarith
  ext v
  have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, h0, h1, smul_zero, add_zero, zero_apply]

end DiscreteRingsDefs

/-! ### Section 2: Uniform `$d_\infty$` approximation and sphere quadrature convergence -/

section WassersteinApproximation

/-- Radius perturbation bound in `$d_\infty$`: `d_\infty(σ_{R_1}, σ_{R_2}) ≤ |R_1 - R_2|`. -/
theorem wassersteinEDist_top_sphericalShell_le (n : ℕ) [NeZero n] (R₁ R₂ : ℝ) :
    TauCeti.wassersteinEDist ⊤ (sphericalShell n R₁) (sphericalShell n R₂) ≤
      ENNReal.ofReal |R₁ - R₂| := by
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let f₁ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ R₁ • (u : EuclideanSpace ℝ (Fin n))
  let f₂ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ R₂ • (u : EuclideanSpace ℝ (Fin n))
  have hf₁ : AEStronglyMeasurable f₁ σ :=
    (continuous_subtype_val.const_smul R₁).aestronglyMeasurable
  have hf₂ : AEStronglyMeasurable f₂ σ :=
    (continuous_subtype_val.const_smul R₂).aestronglyMeasurable
  rw [sphericalShell_eq_map_uniformSphereMeasure n R₁,
    sphericalShell_eq_map_uniformSphereMeasure n R₂]
  refine (TauCeti.wassersteinEDist_map_le_eLpNorm (TauCeti.isCoupling_graphPlan_id σ)
    hf₁ hf₂).trans ?_
  rw [TauCeti.graphPlan_def]
  have hf₁_m : Measurable f₁ := (continuous_subtype_val.const_smul R₁).measurable
  have hf₂_m : Measurable f₂ := (continuous_subtype_val.const_smul R₂).measurable
  have hm_edist : Measurable (fun q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ edist (f₁ q.1) (f₂ q.2)) :=
    (hf₁_m.comp measurable_fst).edist (hf₂_m.comp measurable_snd)
  rw [eLpNorm_exponent_top hm_edist.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  have hae : ∀ᵐ x ∂(σ.map fun u ↦ (u, id u)),
      edist (f₁ x.1) (f₂ x.2) ≤ ENNReal.ofReal |R₁ - R₂| := by
    rw [ae_map_iff ((by fun_prop : Measurable fun u ↦ (u, id u)).aemeasurable)
      (measurableSet_le hm_edist measurable_const)]
    refine .of_forall fun u ↦ ?_
    simp only [id_eq, edist_dist, dist_eq_norm, f₁, f₂]
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere u, mul_one]
  filter_upwards [hae] with x hx
  simpa only [eNorm_eq_self] using hx

private def sectorIndex (k : ℕ) (hk : 0 < k) (t : ℝ) : Fin k :=
  ⟨min (k - 1) ⌊t * (k : ℝ) / (2 * Real.pi)⌋₊, by omega⟩

private lemma measurable_sectorIndex (k : ℕ) (hk : 0 < k) : Measurable (sectorIndex k hk) := by
  have hm : Measurable (fun t : ℝ ↦ min (k - 1) ⌊t * (k : ℝ) / (2 * Real.pi)⌋₊) :=
    measurable_const.min
      (Measurable.nat_floor ((measurable_id.mul_const (k : ℝ)).div_const (2 * Real.pi)))
  intro s _
  have hpre : sectorIndex k hk ⁻¹' s =
      (fun t : ℝ ↦ min (k - 1) ⌊t * (k : ℝ) / (2 * Real.pi)⌋₊) ⁻¹' (Fin.val '' s) := by
    ext t; simp only [sectorIndex, Set.mem_preimage, Set.mem_image]
    refine ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨x, hx, hval⟩ ↦ ?_⟩
    rwa [show (⟨min (k - 1) ⌊t * (k : ℝ) / (2 * Real.pi)⌋₊, by omega⟩ : Fin k) = x from
      Fin.ext hval.symm]
  rw [hpre]
  exact hm (Set.to_countable (Fin.val '' s)).measurableSet

private lemma Ioo_subset_sectorIndex_preimage_inter_Ioc {k : ℕ} (hk : 0 < k) (m : Fin k) :
    Set.Ioo (2 * Real.pi * (m : ℝ) / k) (2 * Real.pi * ((m : ℝ) + 1) / k) ⊆
      sectorIndex k hk ⁻¹' {m} ∩ Set.Ioc 0 (2 * Real.pi) := by
  intro t ⟨ht1, ht2⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have ht_pos : 0 < t := lt_of_le_of_lt (by positivity) ht1
  have ht_le : t ≤ 2 * Real.pi := by
    refine ht2.le.trans ?_
    rw [div_le_iff₀ hk_pos]
    have hm1 : (m : ℝ) + 1 ≤ k := by exact_mod_cast m.isLt
    nlinarith
  have hmul_nonneg : 0 ≤ t * (k : ℝ) / (2 * Real.pi) := by positivity
  have hmul_ge : (m : ℝ) ≤ t * (k : ℝ) / (2 * Real.pi) := by
    rw [le_div_iff₀ h2pi]
    linarith [(div_lt_iff₀ hk_pos).mp ht1]
  have hmul_lt : t * (k : ℝ) / (2 * Real.pi) < (m : ℝ) + 1 := by
    rw [div_lt_iff₀ h2pi]
    linarith [(lt_div_iff₀ hk_pos).mp ht2]
  have hfl : ⌊t * (k : ℝ) / (2 * Real.pi)⌋₊ = (m : ℕ) :=
    (Nat.floor_eq_iff hmul_nonneg).mpr ⟨hmul_ge, hmul_lt⟩
  have hmin : min (k - 1) ⌊t * (k : ℝ) / (2 * Real.pi)⌋₊ = (m : ℕ) := by
    rw [hfl, min_eq_right (by omega)]
  refine ⟨?_, ht_pos, ht_le⟩
  change sectorIndex k hk t = m
  ext; exact hmin

private lemma sectorIndex_preimage_inter_Ioc_subset_Icc {k : ℕ} (hk : 0 < k) (m : Fin k) :
    sectorIndex k hk ⁻¹' {m} ∩ Set.Ioc 0 (2 * Real.pi) ⊆
      Set.Icc (2 * Real.pi * (m : ℝ) / k) (2 * Real.pi * ((m : ℝ) + 1) / k) := by
  intro t ⟨hm_eq, ht_pos, ht_le⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hmin : min (k - 1) ⌊t * (k : ℝ) / (2 * Real.pi)⌋₊ = (m : ℕ) :=
    congrArg Fin.val hm_eq
  rcases ht_le.eq_or_lt with rfl | ht_lt
  · have hfl : ⌊2 * Real.pi * (k : ℝ) / (2 * Real.pi)⌋₊ = k := by
      rw [mul_div_cancel_left₀ _ h2pi.ne', Nat.floor_natCast]
    rw [hfl, min_eq_left (by omega)] at hmin
    have hm' : (m : ℝ) = (k : ℝ) - 1 := by
      have : (m : ℕ) = k - 1 := hmin.symm
      rw [this, Nat.cast_sub hk]
      simp
    rw [hm']
    exact ⟨(div_le_iff₀ hk_pos).mpr (by nlinarith), (le_div_iff₀ hk_pos).mpr (by nlinarith)⟩
  · have hmul_nonneg : 0 ≤ t * (k : ℝ) / (2 * Real.pi) := by positivity
    have hmul_lt_k : t * (k : ℝ) / (2 * Real.pi) < k := by
      rw [div_lt_iff₀ h2pi]; nlinarith
    have hfl_lt : ⌊t * (k : ℝ) / (2 * Real.pi)⌋₊ < k :=
      (Nat.floor_lt hmul_nonneg).mpr hmul_lt_k
    rw [min_eq_right (by omega)] at hmin
    have hbounds := (Nat.floor_eq_iff hmul_nonneg).mp hmin
    exact ⟨(div_le_iff₀ hk_pos).mpr (by linarith [(le_div_iff₀ h2pi).mp hbounds.1]),
      (le_div_iff₀ hk_pos).mpr (by linarith [(div_lt_iff₀ h2pi).mp hbounds.2])⟩

private lemma map_sectorIndex_uniformMeasure {k : ℕ} (hk : 0 < k) :
    (uniformMeasure (0 : ℝ) (2 * Real.pi)).map (sectorIndex k hk) =
      (k : ℝ≥0∞)⁻¹ • ∑ m : Fin k, Measure.dirac m := by
  classical
  let ν := uniformMeasure (0 : ℝ) (2 * Real.pi)
  have hm_meas : Measurable (sectorIndex k hk) := measurable_sectorIndex k hk
  have hsingle : ∀ m : Fin k, (ν.map (sectorIndex k hk)) {m} = (k : ℝ≥0∞)⁻¹ := fun m ↦ by
    rw [Measure.map_apply hm_meas (measurableSet_singleton m)]
    rw [uniformMeasure_apply, sub_zero]
    have hlen : 2 * Real.pi * ((m : ℝ) + 1) / k - 2 * Real.pi * (m : ℝ) / k =
        2 * Real.pi / k := by ring
    have hvol : volume (sectorIndex k hk ⁻¹' {m} ∩ Set.Ioc 0 (2 * Real.pi)) =
        ENNReal.ofReal (2 * Real.pi / k) := by
      refine le_antisymm ?_ ?_
      · exact (measure_mono (sectorIndex_preimage_inter_Ioc_subset_Icc hk m)).trans_eq
          (by rw [Real.volume_Icc, hlen])
      · have hIoo : ENNReal.ofReal (2 * Real.pi / k) =
            volume (Set.Ioo (2 * Real.pi * (m : ℝ) / k)
              (2 * Real.pi * ((m : ℝ) + 1) / k)) := by
          rw [Real.volume_Ioo, hlen]
        exact hIoo.trans_le (measure_mono (Ioo_subset_sectorIndex_preimage_inter_Ioc hk m))
    rw [hvol, div_eq_mul_inv, ENNReal.ofReal_mul Real.two_pi_pos.le,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hk), ENNReal.ofReal_natCast,
      ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
        ENNReal.ofReal_ne_top, one_mul]
  ext s hs
  let S : Finset (Fin k) := Finset.univ.filter (· ∈ s)
  have hsplit : s = ⋃ m ∈ S, ({m} : Set (Fin k)) := by
    ext x; simp [S]
  have hmeas_map : (ν.map (sectorIndex k hk)) s = ∑ m ∈ S, (k : ℝ≥0∞)⁻¹ := by
    conv_lhs => rw [hsplit]
    rw [measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ measurableSet_singleton _)]
    exact Finset.sum_congr rfl fun m _ ↦ hsingle m
  rw [hmeas_map, smul_apply, smul_eq_mul, ← Measure.sum_fintype, Measure.sum_apply _ hs,
    tsum_fintype]
  simp only [Measure.dirac_apply' _ hs, Set.indicator_apply, Pi.one_apply,
    Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, mul_comm, S]

private lemma map_discreteRingPoint_sectorIndex_uniformMeasure {k : ℕ} (hk : 0 < k) (r : ℝ) :
    (uniformMeasure (0 : ℝ) (2 * Real.pi)).map
        (fun t ↦ discreteRingPoint k r (sectorIndex k hk t)) = discreteRing k r := by
  have hcomp : (fun t : ℝ ↦ discreteRingPoint k r (sectorIndex k hk t)) =
      (discreteRingPoint k r) ∘ (sectorIndex k hk) := rfl
  have hm_pt : Measurable (discreteRingPoint k r) := measurable_of_finite _
  rw [hcomp, ← Measure.map_map hm_pt (measurable_sectorIndex k hk),
    map_sectorIndex_uniformMeasure hk,
    Measure.map_smul _ hm_pt.aemeasurable,
    Measure.map_finset_sum' hm_pt.aemeasurable]
  simp_rw [Measure.map_dirac' hm_pt]
  exact (discreteRing_of_ne_zero hk.ne' r).symm

private lemma map_cos_sin_uniformMeasure (r : ℝ) :
    (uniformMeasure (0 : ℝ) (2 * Real.pi)).map
        (fun t : ℝ ↦ WithLp.toLp 2 ![r * Real.cos t, r * Real.sin t]) =
      sphericalShell 2 r := by
  have hfact : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let φ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun t ↦ TauCeti.circleSphereHomeomorph (t : AddCircle (2 * Real.pi))
  have hφ_meas : Measurable φ :=
    TauCeti.circleSphereHomeomorph.continuous.measurable.comp AddCircle.measurable_mk'
  have hmap_sphere : (uniformMeasure (0 : ℝ) (2 * Real.pi)).map φ =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
    have hcomp : φ = (TauCeti.circleSphereHomeomorph : AddCircle (2 * Real.pi) →
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∘ ((↑) : ℝ → AddCircle (2 * Real.pi)) := rfl
    rw [hcomp, ← Measure.map_map TauCeti.circleSphereHomeomorph.continuous.measurable
      AddCircle.measurable_mk']
    have h0 : uniformMeasure (0 : ℝ) (2 * Real.pi) = uniformMeasure 0 (0 + 2 * Real.pi) := by
      congr 1; ring
    rw [h0, TauCeti.Probability.map_coe_uniformMeasure (T := 2 * Real.pi) 0,
      TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle]
  have hsmul_meas : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      r • (u : EuclideanSpace ℝ (Fin 2))) := (continuous_subtype_val.const_smul r).measurable
  rw [sphericalShell_eq_map_uniformSphereMeasure 2 r, ← hmap_sphere,
    Measure.map_map hsmul_meas hφ_meas]
  congr 1; ext t i
  dsimp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul, φ]
  rw [TauCeti.circleSphereHomeomorph_coe]
  fin_cases i <;> simp

private lemma norm_toLp_cos_sin_sub_le (r s t : ℝ) (hr : 0 ≤ r) :
    ‖WithLp.toLp 2 ![r * Real.cos s, r * Real.sin s] -
        WithLp.toLp 2 ![r * Real.cos t, r * Real.sin t]‖ ≤ r * |s - t| := by
  have hsq : ‖WithLp.toLp 2 ![r * Real.cos s, r * Real.sin s] -
        WithLp.toLp 2 ![r * Real.cos t, r * Real.sin t]‖ ^ 2 ≤ (r * |s - t|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have htrig : (Real.cos s - Real.cos t) ^ 2 + (Real.sin s - Real.sin t) ^ 2 =
        4 * Real.sin ((s - t) / 2) ^ 2 := by
      have h1 : Real.cos (s - t) =
          Real.cos ((s - t) / 2) ^ 2 - Real.sin ((s - t) / 2) ^ 2 := by
        simpa [two_mul, add_halves] using Real.cos_two_mul' ((s - t) / 2)
      have h2 := Real.cos_sq_add_sin_sq ((s - t) / 2)
      have hcs : Real.cos s ^ 2 + Real.sin s ^ 2 = 1 := Real.cos_sq_add_sin_sq s
      have hct : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
      have hsub := Real.cos_sub s t
      linarith
    have hsin : Real.sin ((s - t) / 2) ^ 2 ≤ ((s - t) / 2) ^ 2 := by
      rw [← sq_abs (Real.sin ((s - t) / 2)), ← sq_abs ((s - t) / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    have hrew : (r * Real.cos s - r * Real.cos t) ^ 2 + (r * Real.sin s - r * Real.sin t) ^ 2 =
        r ^ 2 * ((Real.cos s - Real.cos t) ^ 2 + (Real.sin s - Real.sin t) ^ 2) := by ring
    rw [hrew, htrig, mul_pow, sq_abs]
    nlinarith [sq_nonneg r]
  exact le_of_sq_le_sq hsq (mul_nonneg hr (abs_nonneg _))

/-- Uniform `$d_\infty$`-Wasserstein approximation of the 2D spherical shell `sphericalShell 2 r`
by the `k`-point discrete ring `discreteRing k r`: `d_\infty(ω_{k, r}, σ_r) ≤ 2π r / k`. -/
theorem wassersteinEDist_top_discreteRing_sphericalShell_le {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hr : 0 ≤ r) :
    TauCeti.wassersteinEDist ⊤ (discreteRing k r) (sphericalShell 2 r) ≤
      ENNReal.ofReal (2 * Real.pi * r / k) := by
  have hk_pos : 0 < k := hk
  let ν := uniformMeasure (0 : ℝ) (2 * Real.pi)
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ discreteRingPoint k r (sectorIndex k hk_pos t)
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![r * Real.cos t, r * Real.sin t]
  have hf_meas : Measurable f :=
    (measurable_of_finite (discreteRingPoint k r)).comp (measurable_sectorIndex k hk_pos)
  have hg_cont : Continuous g :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const.mul Real.continuous_cos
      · exact continuous_const.mul Real.continuous_sin)
  rw [← map_discreteRingPoint_sectorIndex_uniformMeasure hk_pos r, ← map_cos_sin_uniformMeasure r]
  refine (TauCeti.wassersteinEDist_map_le_eLpNorm (TauCeti.isCoupling_graphPlan_id ν)
    hf_meas.aestronglyMeasurable hg_cont.aestronglyMeasurable).trans ?_
  rw [TauCeti.graphPlan_def]
  have hm_edist : Measurable (fun q : ℝ × ℝ ↦ edist (f q.1) (g q.2)) :=
    (hf_meas.comp measurable_fst).edist (hg_cont.measurable.comp measurable_snd)
  rw [eLpNorm_exponent_top hm_edist.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  have hae : ∀ᵐ x ∂(ν.map fun t ↦ (t, id t)),
      edist (f x.1) (g x.2) ≤ ENNReal.ofReal (2 * Real.pi * r / k) := by
    rw [ae_map_iff ((by fun_prop : Measurable fun t : ℝ ↦ (t, id t)).aemeasurable)
      (measurableSet_le hm_edist measurable_const)]
    filter_upwards [ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 2 * Real.pi)] with t ht
    simp only [id_eq, edist_dist, dist_eq_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    let m := sectorIndex k hk_pos t
    have hm_mem :
        t ∈ Set.Icc (2 * Real.pi * (m : ℝ) / k) (2 * Real.pi * ((m : ℝ) + 1) / k) :=
      sectorIndex_preimage_inter_Ioc_subset_Icc hk_pos m ⟨rfl, ht⟩
    have hk_cast : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have habs : |2 * Real.pi * (m : ℝ) / k - t| ≤ 2 * Real.pi / k := by
      rw [abs_le]
      have hsub : 2 * Real.pi * ((m : ℝ) + 1) / k - 2 * Real.pi * (m : ℝ) / k =
          2 * Real.pi / k := by ring
      constructor <;> linarith [hm_mem.1, hm_mem.2, hsub]
    calc ‖f t - g t‖ ≤ r * |2 * Real.pi * (m : ℝ) / k - t| := by
          simpa [f, g, discreteRingPoint] using
            norm_toLp_cos_sin_sub_le r (2 * Real.pi * (m : ℝ) / k) t hr
      _ ≤ r * (2 * Real.pi / k) := mul_le_mul_of_nonneg_left habs hr
      _ = 2 * Real.pi * r / k := by ring
  filter_upwards [hae] with x hx
  simpa only [eNorm_eq_self] using hx

/-- Quadrature convergence: for any continuous function `f : ℝ² → ℝ`, the discrete ring
integrals `∫ x, f x ∂discreteRing k 1` converge to `∫ x, f x ∂sphericalShell 2 1` as
`k → ∞`. -/
theorem tendsto_integral_discreteRing_one {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    Filter.Tendsto (fun k ↦ ∫ x, f x ∂discreteRing k 1) Filter.atTop
      (𝓝 (∫ x, f x ∂sphericalShell 2 1)) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  have hγ_cont : Continuous γ :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact Real.continuous_cos
      · exact Real.continuous_sin)
  let φ : ℝ → ℝ := fun θ ↦ f (γ θ)
  have hφ_cont : Continuous φ := hf.comp hγ_cont
  let ν := uniformMeasure (0 : ℝ) (2 * Real.pi)
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  have hint_φ : Integrable φ ν := integrable_uniformMeasure
    (hφ_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hshell_eq : ∫ x, f x ∂sphericalShell 2 1 = ∫ θ, φ θ ∂ν := by
    have hmap : ν.map γ = sphericalShell 2 1 := by
      simpa only [γ, one_mul] using map_cos_sin_uniformMeasure 1
    rw [← hmap, integral_map hγ_cont.measurable.aemeasurable hf.aestronglyMeasurable]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn φ (Set.Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * Real.pi / δ)
  refine ⟨max 1 K, fun k hk ↦ ?_⟩
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left 1 K) hk)
  have hk_cast : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hK_le : (K : ℝ) ≤ k := by exact_mod_cast (le_trans (le_max_right 1 K) hk)
  have hstep_lt : 2 * Real.pi / k < δ := by
    rw [div_lt_iff₀ hk_cast]
    have hK' := (div_lt_iff₀ hδ_pos).mp hK
    nlinarith
  let g_k : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ discreteRingPoint k 1 (sectorIndex k hk_pos θ)
  have hgk_meas : Measurable g_k :=
    (measurable_of_finite (discreteRingPoint k 1)).comp (measurable_sectorIndex k hk_pos)
  let f_k : ℝ → ℝ := fun θ ↦ f (g_k θ)
  have hfk_eq : ∫ x, f x ∂discreteRing k 1 = ∫ θ, f_k θ ∂ν := by
    rw [← map_discreteRingPoint_sectorIndex_uniformMeasure hk_pos 1,
      integral_map hgk_meas.aemeasurable hf.aestronglyMeasurable]
  have hint_fk : Integrable f_k ν := by
    refine Integrable.of_bound (hf.measurable.comp hgk_meas).aestronglyMeasurable
      (∑ m : Fin k, ‖f (discreteRingPoint k 1 m)‖) (.of_forall fun θ ↦ ?_)
    exact Finset.single_le_sum (f := fun j : Fin k ↦ ‖f (discreteRingPoint k 1 j)‖)
      (fun j _ ↦ norm_nonneg (f (discreteRingPoint k 1 j)))
      (Finset.mem_univ (sectorIndex k hk_pos θ))
  rw [hshell_eq, hfk_eq, Real.dist_eq, ← integral_sub hint_fk hint_φ, ← Real.norm_eq_abs]
  have hbound : ∀ᵐ θ ∂ν, ‖f_k θ - φ θ‖ ≤ ε / 2 := by
    filter_upwards [ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 2 * Real.pi)] with θ hθ
    let m := sectorIndex k hk_pos θ
    have hm_mem :
        θ ∈ Set.Icc (2 * Real.pi * (m : ℝ) / k) (2 * Real.pi * ((m : ℝ) + 1) / k) :=
      sectorIndex_preimage_inter_Ioc_subset_Icc hk_pos m ⟨rfl, hθ⟩
    have hm_in : 2 * Real.pi * (m : ℝ) / k ∈ Set.Icc 0 (2 * Real.pi) := by
      refine ⟨by positivity, (div_le_iff₀ hk_cast).mpr ?_⟩
      have hmle : (m : ℝ) ≤ k := by exact_mod_cast m.isLt.le
      nlinarith [Real.pi_pos]
    have hθ_in : θ ∈ Set.Icc 0 (2 * Real.pi) := Set.Ioc_subset_Icc_self hθ
    have hdist : dist (2 * Real.pi * (m : ℝ) / k) θ < δ := by
      rw [Real.dist_eq, abs_lt]
      have hsub : 2 * Real.pi * ((m : ℝ) + 1) / k - 2 * Real.pi * (m : ℝ) / k =
          2 * Real.pi / k := by ring
      constructor <;> linarith [hm_mem.1, hm_mem.2, hsub, hstep_lt]
    have hfk_val : f_k θ = φ (2 * Real.pi * (m : ℝ) / k) := by
      change f (WithLp.toLp 2 ![1 * Real.cos _, 1 * Real.sin _]) = _
      simp [φ, γ, m]
    rw [hfk_val]
    exact (hδ _ hm_in _ hθ_in hdist).le
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  calc ∫ θ, ‖f_k θ - φ θ‖ ∂ν
      ≤ ∫ _θ, (ε / 2) ∂ν :=
        integral_mono_ae (hint_fk.sub hint_φ).norm (integrable_const _) hbound
    _ = ε / 2 := by simp [probReal_univ]
    _ < ε := half_lt_self hε

end WassersteinApproximation

end Papers.arxiv_2107_11718
