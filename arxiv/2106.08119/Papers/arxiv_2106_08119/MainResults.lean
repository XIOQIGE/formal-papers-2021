module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, Mark Rudelson, "When a
   system of real quadratic equations has a solution", arXiv:2106.08119,
   https://arxiv.org/abs/2106.08119, DOI: https://doi.org/10.1016/j.aim.2022.108391. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08119.EigenvalueBounds
public import Papers.arxiv_2106_08119.PolarIntegral

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Spherical Peeling and Main Solvability Theorems for Quadratic Systems

Spherical decomposition, Markov tail bounds, 4-Schatten peeling, positive polar Fourier
expectation, and main solvability theorems for real quadratic systems under standard Lean axioms
from Alexander Barvinok and Mark Rudelson, *When a system of real quadratic equations has a
solution*, `arXiv:2106.08119v2` (`main.tex`).

## Main declarations and source correspondence
- **Section 6 (``, ``–``)**: Markov tail bounds
  (`measureReal_abs_trace_cube_gt_le`, `measureReal_trace_pow_four_gt_le` and eigenvalue forms),
  partition `sphereOmega0 ∪ sphereOmega1 ∪ sphereOmega2`, initial-interval estimates
  (`re_setIntegral_sphereOmega0_Ioc_ge`, `setIntegral_sphereOmega1_Ioc_norm_lt`,
  `setIntegral_sphereOmega2_Ioc_norm_lt`), and `re_polar_fourier_integral_pos`.
- **Main results (``, ``, ``, ``,
  ``)**: `hasQuadSolution_trace_of_{forall,exists}_orthonormalBasis_le`,
  `exists_eta_hasQuadSolution_trace`, `exists_eta_hasNonzeroQuadSolution`,
  `hasNonzeroQuadSolution_of_{forall,exists}_orthonormalBasis_le`, relaxation corollaries, and
  `exists_main_theorems_witness_fin_three`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2106_08119

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace MatrixOrder Matrix.Norms.L2Operator Topology

/-! ### 1. Spherical Markov bounds, partition `Ω₀ ∪ Ω₁ ∪ Ω₂`, and positive polar expectation -/

section SphericalPeeling

variable {m n : ℕ}

private abbrev Sphere (m : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1
private noncomputable abbrev sphereMeas (m : ℕ) : Measure (Sphere m) :=
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))
private noncomputable abbrev iocCut (m : ℕ) : Set ℝ := Set.Ioc (0 : ℝ) (5 * Real.sqrt (m : ℝ))
private noncomputable abbrev polarKer (m : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) : ℂ :=
  ((τ : ℂ) ^ (m - 1)) * detInvSqrt (τ • M) *
    Complex.exp (-Complex.I * (τ : ℂ) * (M.trace : ℂ) / 2)
private noncomputable abbrev radNormKer (m : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) : ℝ :=
  τ ^ (m - 1) * ‖detInvSqrt (τ • M)‖
private noncomputable abbrev benchIoc (m : ℕ) : ℝ :=
  ∫ τ in iocCut m, τ ^ (m - 1) * Real.exp (-τ ^ 2 / 4)

private lemma norm_sum_sq_pos (hm : 1 ≤ m) {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsFrobeniusOrthonormal A) : 0 < ‖∑ i : Fin m, A i ^ 2‖ := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hle := hA.cast_le_mul_norm_sum_sq
  by_contra! h; rw [le_antisymm h (norm_nonneg _), mul_zero] at hle; linarith
private lemma opNorm_matrixCombo_le_one_div_ten_sqrt (hm : 1 ≤ m)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    (hOpSum : ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ))
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    ‖matrixCombo A w‖ ≤ 1 / (10 * Real.sqrt (m : ℝ)) :=
  (opNorm_matrixCombo_le_rpow_of_mem_sphere hA.isSymm hw).trans
    (rpow_half_le_one_div_ten_sqrt hm (norm_nonneg _) hOpSum)
private lemma continuous_trace_pow_matrixCombo_sphere (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) : Continuous fun w : Sphere m ↦ (matrixCombo A w.1 ^ k).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact continuous_finsetSum _ fun j _ ↦ (continuous_apply j).comp ((continuous_apply j).comp
    ((continuous_pow k).comp ((continuous_matrixCombo A).comp continuous_subtype_val)))
private lemma continuous_schattenNorm_four_sphere {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsFrobeniusOrthonormal A) :
    Continuous fun w : Sphere m ↦ Matrix.schattenNorm 4 (matrixCombo A w.1) := by
  have heq : (fun w : Sphere m ↦ Matrix.schattenNorm 4 (matrixCombo A w.1)) =
      fun w ↦ ((matrixCombo A w.1 ^ 4).trace) ^ (1 / 4 : ℝ) :=
    funext fun w ↦ schattenNorm_four_eq_trace_rpow_of_isSymm (isSymm_matrixCombo hA.isSymm w.1)
  exact heq ▸ (continuous_trace_pow_matrixCombo_sphere A 4).rpow_const
    fun _ ↦ Or.inr (by positivity)
private lemma integrable_sphere_of_continuous {G : Type*} [NormedAddCommGroup G]
    {f : Sphere m → G} (hf : Continuous f) : Integrable f (sphereMeas m) := by
  have : CompactSpace (Sphere m) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
private lemma benchmark_Ioc_pos (hm : 3 ≤ m) : 0 < benchIoc m := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have htail : 0 < (1 / (20 * (m : ℝ))) * (m : ℝ) ^ ((m : ℝ) / 2) *
      Real.exp (-3 * (m : ℝ)) := by positivity
  linarith [benchmark_quarter_sub_tail_pos hm]
private lemma norm_polarKer (M : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖polarKer m M τ‖ = radNormKer m M τ := by
  have hexp : ‖Complex.exp (-Complex.I * (τ : ℂ) * (M.trace : ℂ) / 2)‖ = 1 := by
    rw [show -Complex.I * (τ : ℂ) * (M.trace : ℂ) / 2 =
        ((-(τ * M.trace / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [polarKer, norm_mul, norm_mul, hexp, mul_one, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hτ]
private lemma sphere_markov_sub_le {s : Set (Sphere m)} {f : Sphere m → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ w, 0 ≤ f w) {ε B : ℝ} (hε : 0 < ε)
    (hsub : s ⊆ {w | ε ≤ f w}) (hint : ∫ w, f w ∂sphereMeas m ≤ ε * B) :
    (sphereMeas m).real s ≤ B :=
  (measureReal_mono hsub (measure_ne_top _ _)).trans <| le_of_mul_le_mul_left
    ((MeasureTheory.mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hf_nn)
      (integrable_sphere_of_continuous hf_cont) ε).trans hint) hε

/-- Spherical Markov tail bound for `|(matrixCombo A w.1 ^ 3).trace|`. -/
theorem IsFrobeniusOrthonormal.measureReal_abs_trace_cube_gt_le (hm : 3 ≤ m)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    (hOpSum : ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ)) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 |
          1 / (25 * (m : ℝ) ^ (3 / 2 : ℝ)) < |(matrixCombo A w.1 ^ 3).trace|} ≤ 3 / 40 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set ε : ℝ := 1 / (625 * (m : ℝ) ^ 3)
  have hden : (m : ℝ) ^ 3 ≤ (((m : ℝ) + 2) * ((m : ℝ) + 4)) * (m : ℝ) :=
    (by ring : (m : ℝ) ^ 3 = (m : ℝ) ^ 2 * (m : ℝ)).trans_le
      (mul_le_mul_of_nonneg_right (by nlinarith) hm_pos.le)
  refine sphere_markov_sub_le ((continuous_trace_pow_matrixCombo_sphere A 3).pow 2)
    (fun _ ↦ sq_nonneg _) (ε := ε) (by dsimp only [ε]; positivity) (fun w hw ↦ ?_) ?_
  · have hsq := pow_le_pow_left₀ (by positivity) (Set.mem_ofPred.mp hw).le 2
    rw [sq_abs] at hsq; refine le_trans ?_ hsq; dsimp only [ε]
    rw [div_pow, one_pow, mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (3 / 2 : ℝ)) 2,
      ← Real.rpow_mul hm_pos.le]; norm_num
  · refine hA.integral_sq_trace_cube_matrixCombo_le.trans
      ((mul_le_mul_of_nonneg_left hOpSum (by positivity)).trans ?_)
    rw [barvinokRudelsonEta_def, div_mul_div_comm]
    refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden).trans_eq ?_
    dsimp only [ε]; field_simp [hm_pos.ne']; norm_num

/-- Eigenvalue-sum form of the spherical Markov cubic tail bound. -/
theorem IsFrobeniusOrthonormal.measureReal_abs_sum_eigenvalues_cube_gt_le (hm : 3 ≤ m)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    (hOpSum : ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ)) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 |
          1 / (25 * (m : ℝ) ^ (3 / 2 : ℝ)) <
            |∑ j : Fin n, (isHermitian_iff_isSymm.mpr
              (isSymm_matrixCombo hA.isSymm w.1)).eigenvalues j ^ 3|} ≤ 3 / 40 := by
  convert hA.measureReal_abs_trace_cube_gt_le hm hOpSum using 2
  ext w; simp [trace_pow_eq_sum_eigenvalues_pow_of_isSymm (isSymm_matrixCombo hA.isSymm w.1) 3]

/-- Spherical Markov tail bound for `(matrixCombo A w.1 ^ 4).trace`. -/
theorem IsFrobeniusOrthonormal.measureReal_trace_pow_four_gt_le (hm : 3 ≤ m)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    (hOpSum : ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ)) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 |
          1 / (625 * (m : ℝ) ^ 2) < (matrixCombo A w.1 ^ 4).trace} ≤ 3 / 1600 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set ε : ℝ := 1 / (625 * (m : ℝ) ^ 2)
  refine sphere_markov_sub_le (continuous_trace_pow_matrixCombo_sphere A 4) (fun w ↦ by
      rw [← schattenNorm_four_pow_four_eq_trace_of_isSymm (isSymm_matrixCombo hA.isSymm w.1)]
      positivity)
    (ε := ε) (by dsimp only [ε]; positivity) (fun _ hw ↦ (Set.mem_ofPred.mp hw).le) ?_
  refine hA.integral_trace_pow_four_matrixCombo_le.trans
    ((mul_le_mul_of_nonneg_left hOpSum (by positivity)).trans ?_)
  rw [barvinokRudelsonEta_def, div_mul_div_comm]
  refine (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by nlinarith : (m : ℝ) ^ 2 ≤ ((m : ℝ) + 2) * (m : ℝ))).trans_eq ?_
  dsimp only [ε]; field_simp [hm_pos.ne']; norm_num

/-- Eigenvalue-sum form of the spherical Markov quartic tail bound. -/
theorem IsFrobeniusOrthonormal.measureReal_sum_eigenvalues_pow_four_gt_le (hm : 3 ≤ m)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    (hOpSum : ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ)) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).real
        {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 |
          1 / (625 * (m : ℝ) ^ 2) <
            ∑ j : Fin n, (isHermitian_iff_isSymm.mpr
              (isSymm_matrixCombo hA.isSymm w.1)).eigenvalues j ^ 4} ≤ 3 / 1600 := by
  convert hA.measureReal_trace_pow_four_gt_le hm hOpSum using 2
  ext w; simp [trace_pow_eq_sum_eigenvalues_pow_of_isSymm (isSymm_matrixCombo hA.isSymm w.1) 4]

/-- Good spherical region where both cubic and quartic traces of `matrixCombo A w.1` are small. -/
def sphereOmega0 (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
  {w | |(matrixCombo A w.1 ^ 3).trace| ≤ 1 / (25 * (m : ℝ) ^ (3 / 2 : ℝ)) ∧
    (matrixCombo A w.1 ^ 4).trace ≤ 1 / (625 * (m : ℝ) ^ 2)}
/-- Definitional formula for `sphereOmega0`. -/
theorem sphereOmega0_def (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    sphereOmega0 A = {w | |(matrixCombo A w.1 ^ 3).trace| ≤ 1 / (25 * (m : ℝ) ^ (3 / 2 : ℝ)) ∧
      (matrixCombo A w.1 ^ 4).trace ≤ 1 / (625 * (m : ℝ) ^ 2)} := by rfl
/-- Membership characterization for `sphereOmega0`. -/
@[simp, grind =] theorem mem_sphereOmega0_iff {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1} :
    w ∈ sphereOmega0 A ↔ |(matrixCombo A w.1 ^ 3).trace| ≤ 1 / (25 * (m : ℝ) ^ (3 / 2 : ℝ)) ∧
      (matrixCombo A w.1 ^ 4).trace ≤ 1 / (625 * (m : ℝ) ^ 2) := by rfl

/-- Intermediate spherical region with large cubic trace and bounded quartic trace. -/
def sphereOmega1 (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
  {w | 1 / (25 * (m : ℝ) ^ (3 / 2 : ℝ)) < |(matrixCombo A w.1 ^ 3).trace| ∧
    (matrixCombo A w.1 ^ 4).trace ≤ 1 / (625 * (m : ℝ) ^ 2)}
/-- Definitional formula for `sphereOmega1`. -/
theorem sphereOmega1_def (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    sphereOmega1 A = {w | 1 / (25 * (m : ℝ) ^ (3 / 2 : ℝ)) < |(matrixCombo A w.1 ^ 3).trace| ∧
      (matrixCombo A w.1 ^ 4).trace ≤ 1 / (625 * (m : ℝ) ^ 2)} := by rfl
/-- Membership characterization for `sphereOmega1`. -/
@[simp, grind =] theorem mem_sphereOmega1_iff {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1} :
    w ∈ sphereOmega1 A ↔ 1 / (25 * (m : ℝ) ^ (3 / 2 : ℝ)) < |(matrixCombo A w.1 ^ 3).trace| ∧
      (matrixCombo A w.1 ^ 4).trace ≤ 1 / (625 * (m : ℝ) ^ 2) := by rfl

/-- Large-quartic spherical region where `(matrixCombo A w.1 ^ 4).trace > 1 / (625 * m ^ 2)`. -/
def sphereOmega2 (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
  {w | 1 / (625 * (m : ℝ) ^ 2) < (matrixCombo A w.1 ^ 4).trace}
/-- Definitional formula for `sphereOmega2`. -/
theorem sphereOmega2_def (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    sphereOmega2 A = {w | 1 / (625 * (m : ℝ) ^ 2) < (matrixCombo A w.1 ^ 4).trace} := by rfl
/-- Membership characterization for `sphereOmega2`. -/
@[simp, grind =] theorem mem_sphereOmega2_iff {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1} :
    w ∈ sphereOmega2 A ↔ 1 / (625 * (m : ℝ) ^ 2) < (matrixCombo A w.1 ^ 4).trace := by rfl

private lemma measurableSet_sphereOmega0 (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    MeasurableSet (sphereOmega0 A) :=
  (isClosed_le (continuous_abs.comp (continuous_trace_pow_matrixCombo_sphere A 3))
    continuous_const).measurableSet.inter
    (isClosed_le (continuous_trace_pow_matrixCombo_sphere A 4) continuous_const).measurableSet
private lemma measurableSet_sphereOmega1 (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    MeasurableSet (sphereOmega1 A) :=
  (isOpen_lt continuous_const
    (continuous_abs.comp (continuous_trace_pow_matrixCombo_sphere A 3))).measurableSet.inter
    (isClosed_le (continuous_trace_pow_matrixCombo_sphere A 4) continuous_const).measurableSet
private lemma measurableSet_sphereOmega2 (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    MeasurableSet (sphereOmega2 A) :=
  (isOpen_lt continuous_const (continuous_trace_pow_matrixCombo_sphere A 4)).measurableSet
private lemma disjoint_sphereOmega01 (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Disjoint (sphereOmega0 A) (sphereOmega1 A) :=
  Set.disjoint_left.mpr fun _ h0 h1 ↦ not_lt_of_ge h0.1 h1.1
private lemma disjoint_sphereOmega01_2 (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Disjoint (sphereOmega0 A ∪ sphereOmega1 A) (sphereOmega2 A) :=
  Set.disjoint_left.mpr fun _ h01 h2 ↦
    h01.elim (fun h0 ↦ not_lt_of_ge h0.2 h2) (fun h1 ↦ not_lt_of_ge h1.2 h2)

/-- The regions `sphereOmega0 A`, `sphereOmega1 A`, and `sphereOmega2 A` cover the unit sphere. -/
theorem sphereOmega0_union_sphereOmega1_union_sphereOmega2
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    sphereOmega0 A ∪ sphereOmega1 A ∪ sphereOmega2 A = Set.univ := by
  ext w; simp only [mem_union, mem_sphereOmega0_iff, mem_sphereOmega1_iff, mem_sphereOmega2_iff,
    mem_univ, iff_true]
  rcases le_or_gt ((matrixCombo A w.1 ^ 4).trace) (1 / (625 * (m : ℝ) ^ 2)) with h4 | h4
  · exact (le_or_gt |(matrixCombo A w.1 ^ 3).trace| (1 / (25 * (m : ℝ) ^ (3 / 2 : ℝ)))).imp
      (fun h3 ↦ ⟨h3, h4⟩) (fun h3 ↦ ⟨h3, h4⟩) |> Or.inl
  · exact Or.inr h4

/-- Under `3 ≤ m` and `‖∑ i, A i ^ 2‖ ≤ barvinokRudelsonEta / m`, `sphereOmega0 A` has uniform
spherical probability at least `7 / 8`. -/
theorem IsFrobeniusOrthonormal.seven_eighths_le_measureReal_sphereOmega0 (hm : 3 ≤ m)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    (hOpSum : ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ)) :
    7 / 8 ≤ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).real
      (sphereOmega0 A) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; omega)
  change 7 / 8 ≤ (sphereMeas m).real (sphereOmega0 A)
  have hpart : (sphereMeas m).real (sphereOmega0 A) + (sphereMeas m).real (sphereOmega1 A) +
      (sphereMeas m).real (sphereOmega2 A) = 1 := by
    rw [← measureReal_union (disjoint_sphereOmega01 A) (measurableSet_sphereOmega1 A),
      ← measureReal_union (disjoint_sphereOmega01_2 A) (measurableSet_sphereOmega2 A),
      sphereOmega0_union_sphereOmega1_union_sphereOmega2, probReal_univ]
  have h1 := (measureReal_mono (s₁ := sphereOmega1 A) (fun _ hw ↦ hw.1)
    (measure_ne_top _ _)).trans (hA.measureReal_abs_trace_cube_gt_le hm hOpSum)
  linarith [show (sphereMeas m).real (sphereOmega2 A) ≤ 3 / 1600 from
    hA.measureReal_trace_pow_four_gt_le hm hOpSum]

private lemma continuous_sphere_integral_of_bound {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (hm : 1 ≤ m) {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsFrobeniusOrthonormal A)
    (hOpSum : ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ))
    {s : Set ℝ} (hs_meas : MeasurableSet s) (hs : s ⊆ Set.Ioi (0 : ℝ)) {F : Sphere m → ℝ → G}
    (hF_cont : Continuous (Function.uncurry F))
    (hF_norm : ∀ w, ∀ τ : ℝ, 0 ≤ τ → ‖F w τ‖ ≤ radNormKer m (matrixCombo A w.1) τ) :
    Continuous fun w ↦ ∫ τ in s, F w τ := by
  refine MeasureTheory.continuous_of_dominated
    (bound := fun τ ↦ τ ^ (m - 1) * (1 + τ ^ 2 / (100 * (m : ℝ))) ^ ((1 - 100 * (m : ℝ)) / 4))
    (μ := volume.restrict s)
    (fun w ↦ (hF_cont.comp (Continuous.prodMk_right w)).aestronglyMeasurable) (fun w ↦ ?_)
    ((integrableOn_pow_mul_rpow_Ioi_zero hm).mono_set hs)
    (Filter.Eventually.of_forall fun τ ↦ hF_cont.comp (Continuous.prodMk_left τ))
  filter_upwards [ae_restrict_mem hs_meas] with τ hτ
  have hτ_pos : 0 < τ := mem_Ioi.mp (hs hτ)
  exact (hF_norm w τ hτ_pos.le).trans <| mul_le_mul_of_nonneg_left
    (norm_detInvSqrt_smul_le_rpow hm (isSymm_matrixCombo hA.isSymm w.1)
      (hA.trace_matrixCombo_mul_self_of_mem_sphere w.2)
      (opNorm_matrixCombo_le_one_div_ten_sqrt hm hA hOpSum w.2) τ) (pow_nonneg hτ_pos.le _)
private lemma continuous_detInvSqrt_smul_sphere {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsFrobeniusOrthonormal A) :
    Continuous fun p : Sphere m × ℝ ↦ detInvSqrt (p.2 • matrixCombo A p.1.1) := by
  have heq : (fun p : Sphere m × ℝ ↦ detInvSqrt (p.2 • matrixCombo A p.1.1)) =
      fun p ↦ detInvSqrt (matrixCombo A (p.2 • p.1.1)) := funext fun p ↦ by rw [matrixCombo_smul]
  exact heq ▸ (continuous_detInvSqrt_matrixCombo hA.isSymm).comp
    (continuous_snd.smul (continuous_subtype_val.comp continuous_fst))
private lemma continuous_radial_fourier_integral_on (hm : 1 ≤ m)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    (hOpSum : ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ))
    (s : Set ℝ) (hs_meas : MeasurableSet s) (hs : s ⊆ Set.Ioi (0 : ℝ)) :
    Continuous fun w : Sphere m ↦ ∫ τ in s, polarKer m (matrixCombo A w.1) τ := by
  have htr : Continuous fun w : Sphere m ↦ (matrixCombo A w.1).trace := by
    simpa only [pow_one] using continuous_trace_pow_matrixCombo_sphere A 1
  refine continuous_sphere_integral_of_bound hm hA hOpSum hs_meas hs ?_
    fun w _ hτ ↦ (norm_polarKer _ hτ).le
  exact (((Complex.continuous_ofReal.comp continuous_snd).pow (m - 1)).mul
    (continuous_detInvSqrt_smul_sphere hA)).mul (Complex.continuous_exp.comp
      (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
        (Complex.continuous_ofReal.comp (htr.comp continuous_fst))).div_const 2))
private lemma continuous_radial_norm_Ioc (hm : 1 ≤ m) {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsFrobeniusOrthonormal A)
    (hOpSum : ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ)) :
    Continuous fun w : Sphere m ↦ ∫ τ in iocCut m, radNormKer m (matrixCombo A w.1) τ :=
  continuous_sphere_integral_of_bound hm hA hOpSum measurableSet_Ioc Ioc_subset_Ioi_self
    ((continuous_snd.pow (m - 1)).mul
      (continuous_norm.comp (continuous_detInvSqrt_smul_sphere hA)))
    fun _ _ hτ ↦ (Real.norm_of_nonneg (mul_nonneg (pow_nonneg hτ _) (norm_nonneg _))).le
private lemma setIntegral_radNorm_Ioc_le (hm : 3 ≤ m) {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsFrobeniusOrthonormal A)
    (hOpSum : ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ))
    {Ω : Set (Sphere m)} (hΩ : MeasurableSet Ω) {c : ℝ}
    (hc : ∀ w ∈ Ω, (matrixCombo A w.1 ^ 4).trace ≤ c / (625 * (m : ℝ) ^ 2)) :
    ∫ w in Ω, (∫ τ in iocCut m, radNormKer m (matrixCombo A w.1) τ) ∂sphereMeas m ≤
      (sphereMeas m).real Ω * (Real.exp (c / 8) * benchIoc m) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hInt := integrable_sphere_of_continuous (continuous_radial_norm_Ioc (by omega) hA hOpSum)
  have hmono := setIntegral_mono_on hInt.integrableOn
    ((integrable_sphere_of_continuous (f := fun _ ↦ Real.exp (c / 8) * benchIoc m)
      continuous_const).integrableOn) hΩ fun w hw ↦ by
      refine (integral_Ioc_pow_mul_norm_detInvSqrt_le (isSymm_matrixCombo hA.isSymm w.1)
        (hA.trace_matrixCombo_mul_self_of_mem_sphere w.2)).trans ?_
      rw [← trace_pow_eq_sum_eigenvalues_pow_of_isSymm (isSymm_matrixCombo hA.isSymm w.1) 4]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr <|
        (mul_le_mul_of_nonneg_left (hc w hw) (by positivity : 0 ≤ 625 * (m : ℝ) ^ 2 / 8)).trans_eq
          (by field_simp [hm_pos.ne'])) (benchmark_Ioc_pos hm).le
  rwa [setIntegral_const, smul_eq_mul] at hmono
private lemma setIntegral_biUnion_le_sum {f : Sphere m → ℝ} (hf : Integrable f (sphereMeas m))
    (hf_nn : ∀ w, 0 ≤ f w) (t : Finset ℕ) {s : ℕ → Set (Sphere m)}
    (hs : ∀ k ∈ t, MeasurableSet (s k)) :
    ∫ w in ⋃ k ∈ t, s k, f w ∂sphereMeas m ≤ ∑ k ∈ t, ∫ w in s k, f w ∂sphereMeas m := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hst := Finset.measurableSet_biUnion t fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
    have hsplit : s a ∪ (⋃ k ∈ t, s k) = s a ∪ ((⋃ k ∈ t, s k) \ s a) := by
      ext x; simp [or_iff_not_imp_left]
    rw [Finset.set_biUnion_insert, hsplit, setIntegral_union disjoint_sdiff_self_right
      (hst.diff (hs a (Finset.mem_insert_self a t))) hf.integrableOn hf.integrableOn,
      Finset.sum_insert hat]
    exact add_le_add_right ((setIntegral_mono_set hf.integrableOn
      (Filter.Eventually.of_forall hf_nn) (Filter.Eventually.of_forall
        (@sdiff_subset _ (⋃ k ∈ t, s k) (s a)))).trans
          (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))) _

/-- Lower bound on the real part of the initial-interval radial integral over `sphereOmega0 A`. -/
theorem IsFrobeniusOrthonormal.re_setIntegral_sphereOmega0_Ioc_ge (hm : 3 ≤ m)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    (hOpSum : ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ)) :
    (7 / 16 : ℝ) *
        (∫ τ in Set.Ioc (0 : ℝ) (5 * Real.sqrt (m : ℝ)), τ ^ (m - 1) * Real.exp (-τ ^ 2 / 4)) ≤
      (∫ w in sphereOmega0 A,
        (∫ τ in Set.Ioc (0 : ℝ) (5 * Real.sqrt (m : ℝ)),
          ((τ : ℂ) ^ (m - 1)) * detInvSqrt (τ • matrixCombo A w.1) *
            Complex.exp (-Complex.I * (τ : ℂ) * ((matrixCombo A w.1).trace : ℂ) / 2))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).re := by
  have hm1 : 1 ≤ m := by omega
  let I_Ioc (w : Sphere m) : ℂ := ∫ τ in iocCut m, polarKer m (matrixCombo A w.1) τ
  have hInt := integrable_sphere_of_continuous (continuous_radial_fourier_integral_on
    hm1 hA hOpSum (iocCut m) measurableSet_Ioc Ioc_subset_Ioi_self)
  change (7 / 16 : ℝ) * benchIoc m ≤ RCLike.re (∫ w in sphereOmega0 A, I_Ioc w ∂sphereMeas m)
  rw [← integral_re hInt.integrableOn]
  have hmono := setIntegral_mono_on
    ((integrable_sphere_of_continuous (f := fun _ ↦ (1 / 2 : ℝ) * benchIoc m)
      continuous_const).integrableOn)
    hInt.integrableOn.re (measurableSet_sphereOmega0 A) fun w hw ↦
      half_mul_integral_Ioc_le_re_integral_detInvSqrt hm1 (isSymm_matrixCombo hA.isSymm w.1)
        (hA.trace_matrixCombo_mul_self_of_mem_sphere w.2)
        (opNorm_matrixCombo_le_one_div_ten_sqrt hm1 hA hOpSum w.2)
        ((trace_pow_eq_sum_eigenvalues_pow_of_isSymm (isSymm_matrixCombo hA.isSymm w.1) 3) ▸ hw.1)
        ((trace_pow_eq_sum_eigenvalues_pow_of_isSymm (isSymm_matrixCombo hA.isSymm w.1) 4) ▸ hw.2)
  rw [setIntegral_const, smul_eq_mul] at hmono
  have hJ_pos : 0 < benchIoc m := benchmark_Ioc_pos hm
  have h78 := mul_le_mul_of_nonneg_right
    (hA.seven_eighths_le_measureReal_sphereOmega0 hm hOpSum)
    (by positivity : 0 ≤ 1 / 2 * benchIoc m)
  linarith

/-- Upper bound on the initial-interval radial modulus integral over `sphereOmega1 A`. -/
theorem IsFrobeniusOrthonormal.setIntegral_sphereOmega1_Ioc_norm_lt (hm : 3 ≤ m)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    (hOpSum : ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ)) :
    ∫ w in sphereOmega1 A,
        (∫ τ in Set.Ioc (0 : ℝ) (5 * Real.sqrt (m : ℝ)),
          τ ^ (m - 1) * ‖detInvSqrt (τ • matrixCombo A w.1)‖)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) <
      (1 / 10 : ℝ) *
        ∫ τ in Set.Ioc (0 : ℝ) (5 * Real.sqrt (m : ℝ)), τ ^ (m - 1) * Real.exp (-τ ^ 2 / 4) := by
  have hJ_pos : 0 < benchIoc m := benchmark_Ioc_pos hm
  have hmono := setIntegral_radNorm_Ioc_le hm hA hOpSum (measurableSet_sphereOmega1 A)
    (c := 1) fun _ hw ↦ hw.2
  have hprob := (measureReal_mono (s₁ := sphereOmega1 A) (fun _ hw ↦ hw.1)
    (measure_ne_top _ _)).trans (hA.measureReal_abs_trace_cube_gt_le hm hOpSum)
  exact (hmono.trans (mul_le_mul_of_nonneg_right hprob (by positivity))).trans_lt <|
    (by ring : (3 / 40 : ℝ) * (Real.exp (1 / 8) * benchIoc m) =
      ((3 / 40 : ℝ) * Real.exp (1 / 8)) * benchIoc m).trans_lt
      (mul_lt_mul_of_pos_right three_div_forty_mul_exp_one_eighth_lt hJ_pos)

/-- Peeling upper bound on the initial-interval radial modulus integral over `sphereOmega2 A`. -/
theorem IsFrobeniusOrthonormal.setIntegral_sphereOmega2_Ioc_norm_lt (hm : 3 ≤ m)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    (hOpSum : ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ)) :
    ∫ w in sphereOmega2 A,
        (∫ τ in Set.Ioc (0 : ℝ) (5 * Real.sqrt (m : ℝ)),
          τ ^ (m - 1) * ‖detInvSqrt (τ • matrixCombo A w.1)‖)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) <
      (1 / 100 : ℝ) *
        ∫ τ in Set.Ioc (0 : ℝ) (5 * Real.sqrt (m : ℝ)), τ ^ (m - 1) * Real.exp (-τ ^ 2 / 4) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have heta : 0 < barvinokRudelsonEta := barvinokRudelsonEta_pos
  have hJ_pos : 0 < benchIoc m := benchmark_Ioc_pos hm
  let M_Ioc (w : Sphere m) : ℝ := ∫ τ in iocCut m, radNormKer m (matrixCombo A w.1) τ
  have hInt := integrable_sphere_of_continuous (continuous_radial_norm_Ioc hm1 hA hOpSum)
  let K : ℕ := Nat.floor (5 * (barvinokRudelsonEta * (m : ℝ)) ^ (1 / 4 : ℝ))
  let slice (k : ℕ) : Set (Sphere m) :=
    {w | (k : ℝ) / (5 * Real.sqrt (m : ℝ)) ≤ Matrix.schattenNorm 4 (matrixCombo A w.1) ∧
      Matrix.schattenNorm 4 (matrixCombo A w.1) ≤ ((k : ℝ) + 1) / (5 * Real.sqrt (m : ℝ))}
  have hs_meas : ∀ k ∈ Finset.Icc 1 K, MeasurableSet (slice k) := fun _ _ ↦
    (isClosed_le continuous_const (continuous_schattenNorm_four_sphere hA)).measurableSet.inter
      (isClosed_le (continuous_schattenNorm_four_sphere hA) continuous_const).measurableSet
  have hs_sub : sphereOmega2 A ⊆ ⋃ k ∈ Finset.Icc 1 K, slice k := fun w hw ↦ by
    set s : ℝ := Matrix.schattenNorm 4 (matrixCombo A w.1)
    have hs_nn : 0 ≤ s := Matrix.schattenNorm_nonneg 4 (matrixCombo A w.1)
    set x : ℝ := 5 * Real.sqrt (m : ℝ) * s
    have hx_gt1 : 1 ≤ x := by
      by_contra! hx_lt1
      have hp4 := pow_le_pow_left₀ (by positivity : 0 ≤ x) hx_lt1.le 4
      rw [show x ^ 4 = 625 * (m : ℝ) ^ 2 * (matrixCombo A w.1 ^ 4).trace by
        dsimp only [x]; rw [mul_pow, mul_pow, show (Real.sqrt (m : ℝ)) ^ 4 =
          ((Real.sqrt (m : ℝ)) ^ 2) ^ 2 by ring, Real.sq_sqrt hm_pos.le,
          schattenNorm_four_pow_four_eq_trace_of_isSymm (isSymm_matrixCombo hA.isSymm w.1)]
        ring, one_pow] at hp4
      linarith [(div_lt_iff₀ (by positivity : 0 < 625 * (m : ℝ) ^ 2)).mp hw]
    have hs_ub : s ≤ (barvinokRudelsonEta / (m : ℝ)) ^ (1 / 4 : ℝ) := by
      refine (hA.schattenNorm_four_matrixCombo_le w.1).trans ?_
      rw [mem_sphere_zero_iff_norm.mp w.2, mul_one]
      exact Real.rpow_le_rpow (norm_nonneg _) hOpSum (by positivity)
    have hsqrt_id : Real.sqrt (m : ℝ) * (barvinokRudelsonEta / (m : ℝ)) ^ (1 / 4 : ℝ) =
        (barvinokRudelsonEta * (m : ℝ)) ^ (1 / 4 : ℝ) := by
      refine (pow_left_inj₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp ?_
      rw [mul_pow, show (Real.sqrt (m : ℝ)) ^ 4 = ((Real.sqrt (m : ℝ)) ^ 2) ^ 2 by ring,
        Real.sq_sqrt hm_pos.le, ← Real.rpow_natCast (_ ^ (1 / 4 : ℝ)) 4,
        ← Real.rpow_natCast (_ ^ (1 / 4 : ℝ)) 4,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      norm_num [Real.rpow_one]; field_simp [hm_pos.ne']
    have hx_ub : x ≤ 5 * (barvinokRudelsonEta * (m : ℝ)) ^ (1 / 4 : ℝ) :=
      (mul_le_mul_of_nonneg_left hs_ub (by positivity)).trans_eq (by rw [mul_assoc, hsqrt_id])
    let k : ℕ := Nat.floor x
    have hk_le : (k : ℝ) ≤ x := Nat.floor_le (by positivity)
    have hx_le : x ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one x).le
    exact mem_iUnion₂.mpr ⟨k,
      Finset.mem_Icc.mpr ⟨Nat.le_floor (by exact_mod_cast hx_gt1), Nat.floor_mono hx_ub⟩,
      (div_le_iff₀ (by positivity)).mpr (by dsimp only [x] at hk_le; linarith),
      (le_div_iff₀ (by positivity)).mpr (by dsimp only [x] at hx_le; linarith)⟩
  have hslice_le : ∀ k ∈ Finset.Icc 1 K,
      ∫ w in slice k, M_Ioc w ∂sphereMeas m ≤ Real.exp (-5 * (k : ℝ) ^ 2) * benchIoc m :=
    fun k hk ↦ by
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkK⟩
      have hk_hi := (Nat.cast_le.mpr hkK).trans (Nat.floor_le (by positivity))
      have hmono := setIntegral_radNorm_Ioc_le hm hA hOpSum (hs_meas k hk)
        (c := ((k : ℝ) + 1) ^ 4) fun w hw ↦ by
          rw [← schattenNorm_four_pow_four_eq_trace_of_isSymm (isSymm_matrixCombo hA.isSymm w.1)]
          refine (pow_le_pow_left₀ (Matrix.schattenNorm_nonneg 4 _) hw.2 4).trans_eq ?_
          rw [div_pow, mul_pow, show (Real.sqrt (m : ℝ)) ^ 4 =
            ((Real.sqrt (m : ℝ)) ^ 2) ^ 2 by ring, Real.sq_sqrt hm_pos.le]; ring
      let δ : ℝ := (k : ℝ) / (8 * Real.sqrt (m : ℝ))
      have hsub_conc : slice k ⊆ {w : Sphere m |
          (3 / ((m : ℝ) + 2) * ‖∑ i : Fin m, A i ^ 2‖) ^ (1 / 4 : ℝ) + δ ≤
            Matrix.schattenNorm 4 (matrixCombo A w.1)} := fun w hw ↦ by
        have hrpow_le := Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left hOpSum (by positivity : 0 ≤ 3 / ((m : ℝ) + 2)))
          (by positivity : (0 : ℝ) ≤ 1 / 4)
        exact Set.mem_ofPred.mpr
          (by dsimp only [δ]; linarith [peeling_threshold_shift_le hm1 hk1, hw.1])
      have hprob := (measureReal_mono hsub_conc (measure_ne_top _ _)).trans
        (hA.measureReal_schattenNorm_four_matrixCombo_ge_le
          (δ := δ) (by dsimp only [δ]; positivity))
      refine (hmono.trans (mul_le_mul_of_nonneg_right hprob (by positivity))).trans ?_
      rw [← mul_assoc, ← Real.exp_add, show -δ ^ 2 * ((m : ℝ) - 1) /
          (2 * ‖∑ i : Fin m, A i ^ 2‖ ^ (1 / 2 : ℝ)) + ((k : ℝ) + 1) ^ 4 / 8 =
        ((k : ℝ) + 1) ^ 4 / 8 - δ ^ 2 * ((m : ℝ) - 1) /
          (2 * ‖∑ i : Fin m, A i ^ 2‖ ^ (1 / 2 : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (peeling_exponent_le_neg_five_sq hm hk1 hk_hi (norm_sum_sq_pos hm1 hA) hOpSum)) hJ_pos.le
  have hM_nn : ∀ w, 0 ≤ M_Ioc w := fun _ ↦ setIntegral_nonneg measurableSet_Ioc
    fun _ hτ ↦ mul_nonneg (pow_nonneg hτ.1.le _) (norm_nonneg _)
  exact ((setIntegral_mono_set hInt.integrableOn (Filter.Eventually.of_forall hM_nn)
    (Filter.Eventually.of_forall hs_sub)).trans
      (setIntegral_biUnion_le_sum hInt hM_nn (Finset.Icc 1 K) hs_meas)).trans_lt <|
    (Finset.sum_le_sum hslice_le).trans_lt <| (Finset.sum_mul _ _ _).symm.trans_lt
      (mul_lt_mul_of_pos_right (sum_Icc_exp_neg_five_sq_lt K) hJ_pos)

private lemma neg_setIntegral_norm_le_re_setIntegral (hm : 1 ≤ m)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    (hOpSum : ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ))
    {Ω : Set (Sphere m)} (hΩ : MeasurableSet Ω) :
    -(∫ w in Ω, (∫ τ in iocCut m, radNormKer m (matrixCombo A w.1) τ) ∂sphereMeas m) ≤
      (∫ w in Ω, (∫ τ in iocCut m, polarKer m (matrixCombo A w.1) τ) ∂sphereMeas m).re := by
  let I_Ioc (w : Sphere m) : ℂ := ∫ τ in iocCut m, polarKer m (matrixCombo A w.1) τ
  let M_Ioc (w : Sphere m) : ℝ := ∫ τ in iocCut m, radNormKer m (matrixCombo A w.1) τ
  have hI_int := integrable_sphere_of_continuous (continuous_radial_fourier_integral_on hm hA
    hOpSum (iocCut m) measurableSet_Ioc Ioc_subset_Ioi_self)
  have hM_int := integrable_sphere_of_continuous (continuous_radial_norm_Ioc hm hA hOpSum)
  change -(∫ w in Ω, M_Ioc w ∂sphereMeas m) ≤ RCLike.re (∫ w in Ω, I_Ioc w ∂sphereMeas m)
  rw [← integral_neg, ← integral_re hI_int.integrableOn]
  refine setIntegral_mono_on hM_int.neg.integrableOn hI_int.integrableOn.re hΩ fun w _ ↦ ?_
  have hnorm_le : ‖I_Ioc w‖ ≤ M_Ioc w := norm_integral_le_of_norm_le
    ((integrableOn_pow_mul_norm_detInvSqrt_Ioi_zero hm (isSymm_matrixCombo hA.isSymm w.1)
      (hA.trace_matrixCombo_mul_self_of_mem_sphere w.2)
      (opNorm_matrixCombo_le_one_div_ten_sqrt hm hA hOpSum w.2)).mono_set Ioc_subset_Ioi_self) <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ; rw [norm_polarKer _ hτ.1.le]
  simp only [RCLike.re_eq_complex_re]
  linarith [neg_abs_le (I_Ioc w).re, Complex.abs_re_le_norm (I_Ioc w)]

/-- For `3 ≤ m` and Frobenius-orthonormal `A` with `‖∑ i, A i ^ 2‖ ≤ barvinokRudelsonEta / m`,
the spherical polar Fourier expectation has strictly positive real part. -/
theorem IsFrobeniusOrthonormal.re_polar_fourier_integral_pos (hm : 3 ≤ m)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    (hOpSum : ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ)) :
    0 < (∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      (∫ τ in Set.Ioi (0 : ℝ),
        ((τ : ℂ) ^ (m - 1)) * detInvSqrt (τ • matrixCombo A w.1) *
          Complex.exp (-Complex.I * (τ : ℂ) * ((matrixCombo A w.1).trace : ℂ) / 2))
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).re := by
  have hm1 : 1 ≤ m := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; omega)
  let R : ℝ := 5 * Real.sqrt (m : ℝ)
  set tailB : ℝ := (1 / (20 * (m : ℝ))) * (m : ℝ) ^ ((m : ℝ) / 2) * Real.exp (-3 * (m : ℝ))
  let I_Ioi (w : Sphere m) : ℂ := ∫ τ in Set.Ioi (0 : ℝ), polarKer m (matrixCombo A w.1) τ
  let I_Ioc (w : Sphere m) : ℂ := ∫ τ in iocCut m, polarKer m (matrixCombo A w.1) τ
  let I_tail (w : Sphere m) : ℂ := ∫ τ in Set.Ioi R, polarKer m (matrixCombo A w.1) τ
  have hIoc_int := integrable_sphere_of_continuous (continuous_radial_fourier_integral_on hm1 hA
    hOpSum (iocCut m) measurableSet_Ioc Ioc_subset_Ioi_self)
  have htail_int := integrable_sphere_of_continuous (continuous_radial_fourier_integral_on hm1 hA
    hOpSum (Set.Ioi R) measurableSet_Ioi (Ioi_subset_Ioi (by positivity)))
  have hsplit_ray : I_Ioi = fun w ↦ I_Ioc w + I_tail w := funext fun w ↦ by
    have hF_int := integrableOn_pow_mul_detInvSqrt_mul_cexp_Ioi_zero hm1
      (isSymm_matrixCombo hA.isSymm w.1) (hA.trace_matrixCombo_mul_self_of_mem_sphere w.2)
      (opNorm_matrixCombo_le_one_div_ten_sqrt hm1 hA hOpSum w.2)
    dsimp only [I_Ioi, I_Ioc, I_tail, iocCut]
    rw [← Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ R)]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hF_int.mono_set Ioc_subset_Ioi_self) (hF_int.mono_set (Ioi_subset_Ioi (by positivity)))
  have hpart_Ioc : ∫ w, I_Ioc w ∂sphereMeas m = (∫ w in sphereOmega0 A, I_Ioc w ∂sphereMeas m) +
      (∫ w in sphereOmega1 A, I_Ioc w ∂sphereMeas m) +
      ∫ w in sphereOmega2 A, I_Ioc w ∂sphereMeas m := by
    rw [← setIntegral_univ, ← sphereOmega0_union_sphereOmega1_union_sphereOmega2 A,
      setIntegral_union (disjoint_sphereOmega01_2 A) (measurableSet_sphereOmega2 A)
        hIoc_int.integrableOn hIoc_int.integrableOn,
      setIntegral_union (disjoint_sphereOmega01 A) (measurableSet_sphereOmega1 A)
        hIoc_int.integrableOn hIoc_int.integrableOn]
  have h0_ge := hA.re_setIntegral_sphereOmega0_Ioc_ge hm hOpSum
  have h1_ge := (neg_lt_neg (hA.setIntegral_sphereOmega1_Ioc_norm_lt hm hOpSum)).le.trans
    (neg_setIntegral_norm_le_re_setIntegral hm1 hA hOpSum (measurableSet_sphereOmega1 A))
  have h2_ge := (neg_lt_neg (hA.setIntegral_sphereOmega2_Ioc_norm_lt hm hOpSum)).le.trans
    (neg_setIntegral_norm_le_re_setIntegral hm1 hA hOpSum (measurableSet_sphereOmega2 A))
  have hIoc_re : (1 / 4 : ℝ) * benchIoc m ≤ (∫ w, I_Ioc w ∂sphereMeas m).re := by
    rw [hpart_Ioc, Complex.add_re, Complex.add_re]; linarith [benchmark_Ioc_pos hm]
  have htail_norm : ‖∫ w, I_tail w ∂sphereMeas m‖ ≤ tailB := by
    refine (norm_integral_le_of_norm_le_const (C := tailB)
      (Filter.Eventually.of_forall fun w ↦ ?_)).trans_eq (by rw [probReal_univ, mul_one])
    have hw_sym := isSymm_matrixCombo hA.isSymm w.1
    have hw_tr := hA.trace_matrixCombo_mul_self_of_mem_sphere w.2
    have hw_op := opNorm_matrixCombo_le_one_div_ten_sqrt hm1 hA hOpSum w.2
    refine (norm_integral_le_of_norm_le
      (integrableOn_pow_mul_norm_detInvSqrt_Ioi_tail hm1 hw_sym hw_tr hw_op) ?_).trans
      (integral_Ioi_pow_mul_norm_detInvSqrt_lt (by omega) hw_sym hw_tr hw_op).le
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    exact (norm_polarKer _
      (lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ R) (mem_Ioi.mp hτ)).le).le
  change 0 < (∫ w, I_Ioi w ∂sphereMeas m).re
  rw [hsplit_ray, integral_add hIoc_int htail_int, Complex.add_re]
  linarith [benchmark_quarter_sub_tail_pos hm, neg_abs_le (∫ w, I_tail w ∂sphereMeas m).re,
    (Complex.abs_re_le_norm (∫ w, I_tail w ∂sphereMeas m)).trans htail_norm]
end SphericalPeeling

/-! ### 2. Main solvability theorems, PSD relaxation corollaries, and `m = 3` joint witness -/

section MainSolvability
variable {m n : ℕ}

/-- For `3 ≤ m` and Frobenius-orthonormal `A` with `‖∑ i, A i ^ 2‖ ≤ barvinokRudelsonEta / m`,
the trace-matched quadratic system `∀ i, quadEval (A i) x = (A i).trace` is solvable. -/
theorem IsFrobeniusOrthonormal.hasQuadSolution_trace_of_norm_sum_sq_le (hm : 3 ≤ m)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    (hOpSum : ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ)) :
    HasQuadSolution A (fun i ↦ (A i).trace) :=
  fourier_trace_integral_ne_zero_of_re_polar_pos (by omega) hA.isSymm
    (fun _ hw ↦ hA.trace_matrixCombo_mul_self_of_mem_sphere hw)
    (fun _ hw ↦ opNorm_matrixCombo_le_one_div_ten_sqrt (by omega) hA hOpSum hw)
    (hA.re_polar_fourier_integral_pos hm hOpSum)

/-- For `3 ≤ m` and traceless Frobenius-orthonormal `A` with
`‖∑ i, A i ^ 2‖ ≤ barvinokRudelsonEta / m`, `∀ i, quadEval (A i) x = 0` has a nonzero solution. -/
theorem IsFrobeniusOrthonormal.hasNonzeroQuadSolution_of_norm_sum_sq_le (hm : 3 ≤ m)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : IsFrobeniusOrthonormal A)
    (htr : ∀ i, (A i).trace = 0)
    (hOpSum : ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ)) :
    HasNonzeroQuadSolution A :=
  fourier_homog_integral_ne_zero_of_re_polar_pos (by omega) hA.isSymm htr
    (fun _ hw ↦ hA.trace_matrixCombo_mul_self_of_mem_sphere hw)
    (fun _ hw ↦ opNorm_matrixCombo_le_one_div_ten_sqrt (by omega) hA hOpSum hw)
    (hA.re_polar_fourier_integral_pos hm hOpSum)

/-- Quantitative inhomogeneous solvability criterion ("for any orthonormal basis" form). -/
theorem hasQuadSolution_trace_of_forall_orthonormalBasis_le (hm : 3 ≤ m)
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsSymm) (hli : LinearIndependent ℝ Q)
    (hBasis : ∀ A, IsFrobeniusOrthonormalBasis Q A →
      ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ)) :
    HasQuadSolution Q (fun i ↦ (Q i).trace) := by
  rcases exists_isFrobeniusOrthonormalBasis hQ hli with ⟨A, hA⟩
  exact hA.hasQuadSolution_trace_iff.mpr
    (hA.isFrobeniusOrthonormal.hasQuadSolution_trace_of_norm_sum_sq_le hm (hBasis A hA))
/-- Quantitative inhomogeneous solvability criterion ("for some orthonormal basis" form). -/
theorem hasQuadSolution_trace_of_exists_orthonormalBasis_le (hm : 3 ≤ m)
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsSymm)
    (hBasis : ∃ A, IsFrobeniusOrthonormalBasis Q A ∧
      ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ)) :
    HasQuadSolution Q (fun i ↦ (Q i).trace) := by
  rcases (exists_isFrobeniusOrthonormalBasis_norm_sum_sq_le_iff hQ _).mp hBasis with ⟨hli, hall⟩
  exact hasQuadSolution_trace_of_forall_orthonormalBasis_le hm hQ hli hall
/-- Existential-constant inhomogeneous solvability theorem ("for some orthonormal basis" form). -/
theorem exists_eta_hasQuadSolution_trace :
    ∃ η : ℝ, 0 < η ∧ ∀ {m n : ℕ}, 3 ≤ m → ∀ {Q : Fin m → Matrix (Fin n) (Fin n) ℝ},
      (∀ i, (Q i).IsSymm) →
      (∃ A, IsFrobeniusOrthonormalBasis Q A ∧ ‖∑ i : Fin m, A i ^ 2‖ ≤ η / (m : ℝ)) →
      HasQuadSolution Q (fun i ↦ (Q i).trace) :=
  ⟨barvinokRudelsonEta, barvinokRudelsonEta_pos, fun {_ _} hm {_} hQ hBasis ↦
    hasQuadSolution_trace_of_exists_orthonormalBasis_le hm hQ hBasis⟩
/-- Existential-constant inhomogeneous solvability theorem ("for any orthonormal basis" form). -/
theorem exists_eta_hasQuadSolution_trace_of_forall_orthonormalBasis :
    ∃ η : ℝ, 0 < η ∧ ∀ {m n : ℕ}, 3 ≤ m → ∀ {Q : Fin m → Matrix (Fin n) (Fin n) ℝ},
      (∀ i, (Q i).IsSymm) → LinearIndependent ℝ Q →
      (∀ A, IsFrobeniusOrthonormalBasis Q A → ‖∑ i : Fin m, A i ^ 2‖ ≤ η / (m : ℝ)) →
      HasQuadSolution Q (fun i ↦ (Q i).trace) :=
  ⟨barvinokRudelsonEta, barvinokRudelsonEta_pos, fun {_ _} hm {_} hQ hli hBasis ↦
    hasQuadSolution_trace_of_forall_orthonormalBasis_le hm hQ hli hBasis⟩

private lemma trace_eq_zero_of_mem_span {ι : Type*} {Q : ι → Matrix (Fin n) (Fin n) ℝ}
    (htr : ∀ i, (Q i).trace = 0) {M : Matrix (Fin n) (Fin n) ℝ}
    (hmem : M ∈ Submodule.span ℝ (Set.range Q)) : M.trace = 0 := by
  induction hmem using Submodule.span_induction with
  | mem _ hM => rcases hM with ⟨i, rfl⟩; exact htr i
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [trace_add, h₁, h₂, add_zero]
  | smul _ _ _ h₁ => rw [trace_smul, h₁, smul_zero]

/-- Quantitative homogeneous solvability criterion ("for any orthonormal basis" form). -/
theorem hasNonzeroQuadSolution_of_forall_orthonormalBasis_le (hm : 3 ≤ m)
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsSymm)
    (hli : LinearIndependent ℝ Q) (htr : ∀ i, (Q i).trace = 0)
    (hBasis : ∀ A, IsFrobeniusOrthonormalBasis Q A →
      ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ)) :
    HasNonzeroQuadSolution Q := by
  rcases exists_isFrobeniusOrthonormalBasis hQ hli with ⟨A, hA⟩
  have htrA : ∀ j, (A j).trace = 0 := fun j ↦
    trace_eq_zero_of_mem_span htr (hA.span_eq ▸ Submodule.subset_span (Set.mem_range_self j))
  exact hA.hasNonzeroQuadSolution_iff.mpr
    (hA.isFrobeniusOrthonormal.hasNonzeroQuadSolution_of_norm_sum_sq_le hm htrA (hBasis A hA))
/-- Quantitative homogeneous solvability criterion ("for some orthonormal basis" form). -/
theorem hasNonzeroQuadSolution_of_exists_orthonormalBasis_le (hm : 3 ≤ m)
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsSymm) (htr : ∀ i, (Q i).trace = 0)
    (hBasis : ∃ A, IsFrobeniusOrthonormalBasis Q A ∧
      ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ)) :
    HasNonzeroQuadSolution Q := by
  rcases (exists_isFrobeniusOrthonormalBasis_norm_sum_sq_le_iff hQ _).mp hBasis with ⟨hli, hall⟩
  exact hasNonzeroQuadSolution_of_forall_orthonormalBasis_le hm hQ hli htr hall
/-- Existential-constant homogeneous solvability theorem ("for some orthonormal basis" form). -/
theorem exists_eta_hasNonzeroQuadSolution :
    ∃ η : ℝ, 0 < η ∧ ∀ {m n : ℕ}, 3 ≤ m → ∀ {Q : Fin m → Matrix (Fin n) (Fin n) ℝ},
      (∀ i, (Q i).IsSymm) → (∀ i, (Q i).trace = 0) →
      (∃ A, IsFrobeniusOrthonormalBasis Q A ∧ ‖∑ i : Fin m, A i ^ 2‖ ≤ η / (m : ℝ)) →
      HasNonzeroQuadSolution Q :=
  ⟨barvinokRudelsonEta, barvinokRudelsonEta_pos, fun {_ _} hm {_} hQ htr hBasis ↦
    hasNonzeroQuadSolution_of_exists_orthonormalBasis_le hm hQ htr hBasis⟩
/-- Existential-constant homogeneous solvability theorem ("for any orthonormal basis" form). -/
theorem exists_eta_hasNonzeroQuadSolution_of_forall_orthonormalBasis :
    ∃ η : ℝ, 0 < η ∧ ∀ {m n : ℕ}, 3 ≤ m → ∀ {Q : Fin m → Matrix (Fin n) (Fin n) ℝ},
      (∀ i, (Q i).IsSymm) → LinearIndependent ℝ Q → (∀ i, (Q i).trace = 0) →
      (∀ A, IsFrobeniusOrthonormalBasis Q A → ‖∑ i : Fin m, A i ^ 2‖ ≤ η / (m : ℝ)) →
      HasNonzeroQuadSolution Q :=
  ⟨barvinokRudelsonEta, barvinokRudelsonEta_pos, fun {_ _} hm {_} hQ hli htr hBasis ↦
    hasNonzeroQuadSolution_of_forall_orthonormalBasis_le hm hQ hli htr hBasis⟩

private lemma isSymm_conj_transpose {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (T : Matrix (Fin n) (Fin n) ℝ) : (Tᵀ * Q * T).IsSymm := by
  rw [IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hQ.eq,
    Matrix.mul_assoc]
private lemma isUnit_det_of_posDef_eq_mul_transpose {X T : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hfac : X = T * Tᵀ) : IsUnit T.det :=
  isUnit_iff_ne_zero.mpr fun h0 ↦ lt_irrefl (0 : ℝ) <| by
    have hp := hX.det_pos; rwa [hfac, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero] at hp
private lemma hasQuadSolution_conj_of_psd_basis (hm : 3 ≤ m)
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} {α : Fin m → ℝ} (hQ : ∀ i, (Q i).IsSymm)
    {X T : Matrix (Fin n) (Fin n) ℝ} (hfac : X = T * Tᵀ) (htr : ∀ i, (Q i * X).trace = α i)
    (hBasis : ∃ A, IsFrobeniusOrthonormalBasis (fun i ↦ Tᵀ * Q i * T) A ∧
      ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ)) :
    HasQuadSolution (fun i ↦ Tᵀ * Q i * T) α := by
  have htr_hat : (fun i ↦ (Tᵀ * Q i * T).trace) = α := funext fun i ↦ by
    rw [trace_conj_transpose_eq_trace_mul_mul_transpose, ← hfac, htr i]
  exact htr_hat ▸ hasQuadSolution_trace_of_exists_orthonormalBasis_le hm
    (fun i ↦ isSymm_conj_transpose (hQ i) T) hBasis

/-- Semidefinite-relaxation solvability corollary for `X = T * Tᵀ`. -/
theorem hasQuadSolution_of_psd_relaxation (hm : 3 ≤ m)
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} {α : Fin m → ℝ} (hQ : ∀ i, (Q i).IsSymm)
    {X T : Matrix (Fin n) (Fin n) ℝ} (hfac : X = T * Tᵀ) (htr : ∀ i, (Q i * X).trace = α i)
    (hBasis : ∃ A, IsFrobeniusOrthonormalBasis (fun i ↦ Tᵀ * Q i * T) A ∧
      ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ)) :
    HasQuadSolution Q α :=
  (hasQuadSolution_conj_of_psd_basis hm hQ hfac htr hBasis).of_conj_transpose
/-- Positive-definite relaxation solvability corollary. -/
theorem hasQuadSolution_of_posDef_relaxation (hm : 3 ≤ m)
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} {α : Fin m → ℝ} (hQ : ∀ i, (Q i).IsSymm)
    {X T : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) (hfac : X = T * Tᵀ)
    (htr : ∀ i, (Q i * X).trace = α i)
    (hBasis : ∃ A, IsFrobeniusOrthonormalBasis (fun i ↦ Tᵀ * Q i * T) A ∧
      ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ)) :
    HasQuadSolution Q α :=
  (hasQuadSolution_conj_transpose_iff (isUnit_det_of_posDef_eq_mul_transpose hX hfac)).mp
    (hasQuadSolution_conj_of_psd_basis hm hQ hfac htr hBasis)
/-- Homogeneous positive-definite relaxation solvability corollary. -/
theorem hasNonzeroQuadSolution_of_posDef_relaxation (hm : 3 ≤ m)
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsSymm)
    {X T : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) (hfac : X = T * Tᵀ)
    (htr : ∀ i, (Q i * X).trace = 0)
    (hBasis : ∃ A, IsFrobeniusOrthonormalBasis (fun i ↦ Tᵀ * Q i * T) A ∧
      ‖∑ i : Fin m, A i ^ 2‖ ≤ barvinokRudelsonEta / (m : ℝ)) :
    HasNonzeroQuadSolution Q :=
  (hasNonzeroQuadSolution_conj_transpose_iff (isUnit_det_of_posDef_eq_mul_transpose hX hfac)).mp
    (hasNonzeroQuadSolution_of_exists_orthonormalBasis_le hm
      (fun i ↦ isSymm_conj_transpose (hQ i) T)
      (fun i ↦ by rw [trace_conj_transpose_eq_trace_mul_mul_transpose, ← hfac, htr i]) hBasis)

/-- Joint `m = 3` non-vacuity witness simultaneously inhabiting all hypotheses and conclusions of
the inhomogeneous and homogeneous solvability criteria in both basis forms. -/
theorem exists_main_theorems_witness_fin_three :
    ∃ (N : ℕ) (Q : Fin 3 → Matrix (Fin N) (Fin N) ℝ),
      3 < N ∧ (∀ i : Fin 3, (Q i).IsSymm) ∧ LinearIndependent ℝ Q ∧
      (∀ i : Fin 3, (Q i).trace = 0) ∧
      (∃ A, IsFrobeniusOrthonormalBasis Q A ∧ ‖∑ i : Fin 3, A i ^ 2‖ ≤ barvinokRudelsonEta / 3) ∧
      (∀ A, IsFrobeniusOrthonormalBasis Q A → ‖∑ i : Fin 3, A i ^ 2‖ ≤ barvinokRudelsonEta / 3) ∧
      HasQuadSolution Q (fun i ↦ (Q i).trace) ∧ HasNonzeroQuadSolution Q := by
  rcases exists_traceless_orthonormal_triple_norm_sum_sq_le with ⟨N, Q, hN3, hQ_orth, htr, hOp⟩
  have hex : ∃ A, IsFrobeniusOrthonormalBasis Q A ∧
      ‖∑ i : Fin 3, A i ^ 2‖ ≤ barvinokRudelsonEta / ((3 : ℕ) : ℝ) :=
    ⟨Q, isFrobeniusOrthonormalBasis_iff.mpr ⟨hQ_orth, rfl⟩, by simpa using hOp⟩
  have hall := ((exists_isFrobeniusOrthonormalBasis_norm_sum_sq_le_iff hQ_orth.isSymm _).mp hex).2
  exact ⟨N, Q, hN3, hQ_orth.isSymm, hQ_orth.linearIndependent, htr, by simpa using hex,
    by simpa using hall,
    hasQuadSolution_trace_of_forall_orthonormalBasis_le le_rfl hQ_orth.isSymm
      hQ_orth.linearIndependent hall,
    hasNonzeroQuadSolution_of_forall_orthonormalBasis_le le_rfl hQ_orth.isSymm
      hQ_orth.linearIndependent htr hall⟩

end MainSolvability
end Papers.arxiv_2106_08119
