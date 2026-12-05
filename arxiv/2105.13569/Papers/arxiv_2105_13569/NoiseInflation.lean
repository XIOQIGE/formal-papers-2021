module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nan Chen, Quanling Deng, and Samuel N. Stechmann, "Superfloe Parameterization with Physics
Constraints for Uncertainty Quantification of Sea Ice Floes", arXiv:2105.13569 (2021),
https://arxiv.org/abs/2105.13569. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
algorithms, identities, and errata analyses formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import PaperLib.Statistics.Nonparametric.PairedSeparation
public import Papers.arxiv_2105_13569.CoupledDEM
public import Papers.arxiv_2105_13569.SuperfloeParameterization

/-!
# Superfloe-Based Lag-$M$ Noise Inflation and Partial Observation Operator

Formalizes the superfloe-based lag-$M$ noise inflation algorithm (``), noise-inflated
Euler–Maruyama forecast stepping, augmented floe–ocean state vector flattening, and satellite
trajectory partial observation operator from Section 5.1 and Appendix A Table 2 of Chen, Deng, and
Stechmann, *Superfloe Parameterization with Physics Constraints for Uncertainty Quantification of
Sea Ice Floes* (`arXiv:2105.13569`).

## Main declarations

* `Papers.arxiv_2105_13569.obsStepLag`, `Papers.arxiv_2105_13569.obsStepLag_def`,
  `Papers.arxiv_2105_13569.table2_obsStep_discrepancy`: observational window step count
  $M = \lfloor \Delta t^{\mathrm{obs}} / \Delta t \rfloor$ and Table 2 step-size conversion
  discrepancy ($100 \Delta t = 25 / 36\,\mathrm{h} \ne 1.4\,\mathrm{h}$, where $1.4\,\mathrm{h}$
  corresponds to $M = 201$ steps rather than $100$).
* `Papers.arxiv_2105_13569.laggedDiffSeries`, `Papers.arxiv_2105_13569.laggedNoiseInflation`,
  `Papers.arxiv_2105_13569.laggedNoiseInflation_nonneg`,
  `Papers.arxiv_2105_13569.laggedNoiseInflation_const`,
  `Papers.arxiv_2105_13569.laggedNoiseInflation_add_const`,
  `Papers.arxiv_2105_13569.laggedNoiseInflation_const_mul`,
  `Papers.arxiv_2105_13569.laggedNoiseInflation_le_add_window_stdDev`,
  `Papers.arxiv_2105_13569.exists_pos_laggedNoiseInflation`,
  `Papers.arxiv_2105_13569.laggedNoiseInflationBessel`,
  `Papers.arxiv_2105_13569.laggedNoiseInflationBessel_nonneg`,
  `Papers.arxiv_2105_13569.laggedNoiseInflationBessel_const`,
  `Papers.arxiv_2105_13569.laggedNoiseInflationBessel_add_const`,
  `Papers.arxiv_2105_13569.laggedNoiseInflationBessel_const_mul`,
  `Papers.arxiv_2105_13569.laggedNoiseInflationBessel_eq_mul`,
  `Papers.arxiv_2105_13569.laggedNoiseInflation_le_laggedNoiseInflationBessel`: Algorithm
  `\ref{alg:da}` lag-$M$ difference series $\mathbf{F}_2 - \mathbf{F}_1$, population-normalized
  and Bessel-corrected sample standard deviation inflation operators, invariance/homogeneity APIs,
  Bessel-factor bridge, and paired-separation bounds.
* `Papers.arxiv_2105_13569.computeTorqueInflation`,
  `Papers.arxiv_2105_13569.computeForceInflation`,
  `Papers.arxiv_2105_13569.computeTorqueInflation_empty`,
  `Papers.arxiv_2105_13569.computeForceInflation_empty`,
  `Papers.arxiv_2105_13569.exists_physical_collision_forceInflation_pos`,
  `Papers.arxiv_2105_13569.exists_physical_collision_torqueInflation_pos`:
  superfloe rotational torque and translational contact-force noise inflation
  $(\tilde{\sigma}_\omega^l, \tilde{\boldsymbol{\sigma}}_c^l)$, bare-truncation vanishing, and
  physical two-floe collision positivity witnesses.
* `Papers.arxiv_2105_13569.stepInflatedFloeEuler`,
  `Papers.arxiv_2105_13569.stepInflatedFloeEuler_zero_inflation`,
  `Papers.arxiv_2105_13569.flattenDEMState`, `Papers.arxiv_2105_13569.unflattenDEMState`,
  `Papers.arxiv_2105_13569.unflattenDEMState_flattenDEMState`,
  `Papers.arxiv_2105_13569.flattenDEMState_unflattenDEMState`,
  `Papers.arxiv_2105_13569.flattenDEMState_injective`,
  `Papers.arxiv_2105_13569.flattenDEMState_surjective`,
  `Papers.arxiv_2105_13569.demStateEquiv`, `Papers.arxiv_2105_13569.partialFloeObsOp`,
  `Papers.arxiv_2105_13569.partialFloeObsOp_indep_of_vel_and_ocean`,
  `Papers.arxiv_2105_13569.partialObsPosXVec`, `Papers.arxiv_2105_13569.partialObsPosYVec`,
  `Papers.arxiv_2105_13569.partialObsAngleVec`,
  `Papers.arxiv_2105_13569.dotProduct_partialObsPosXVec_flattenDEMState`,
  `Papers.arxiv_2105_13569.dotProduct_partialObsPosYVec_flattenDEMState`,
  `Papers.arxiv_2105_13569.dotProduct_partialObsAngleVec_flattenDEMState`: noise-inflated
  Euler–Maruyama forecast step (line 644), bijective coordinate flattening equivalence of
  `Papers.arxiv_2105_13569.DEMSystemState` (line 654) to dimension $6 L_t + 2 K_o$, partial
  observation operator into `Papers.arxiv_2105_13569.FloePartialObs` (line 646), and linear
  functional bridges for $x$, $y$, and $\Omega$ observations on flattened state vectors.

## Source correspondence

In `superfloe_arXiv.tex`:
* Section 5.1 (``, Algorithm `\ref{alg:da}`, lines 617–656): `obsStepLag`,
  `laggedDiffSeries`, `laggedNoiseInflation`, `computeTorqueInflation`, `computeForceInflation`,
  `exists_physical_collision_forceInflation_pos`, `exists_physical_collision_torqueInflation_pos`,
  `stepInflatedFloeEuler`, `flattenDEMState`, `unflattenDEMState`, `partialFloeObsOp`,
  `partialObsPosXVec`, `partialObsPosYVec`, `partialObsAngleVec`.
* Appendix A Table 2 (``, lines 836, 840–841): `table2_obsStep_discrepancy`.

## Formalization notes

* Table 2 (lines 836, 841) states $\Delta t = 25$ seconds and $100 \Delta t \approx 1.4$ hours,
  whereas $100 \times 25\,\mathrm{s} = 2500\,\mathrm{s} = \frac{25}{36}\,\mathrm{h} \approx
  0.694\,\mathrm{h} \ne 1.4\,\mathrm{h}$ (`1.4` hours equals $5040\,\mathrm{s} = 201.6 \Delta t$;
  formalized in `Papers.arxiv_2105_13569.table2_obsStep_discrepancy`).
-/

@[expose] public section

namespace Papers.arxiv_2105_13569

open ProbabilityTheory Real
open scoped BigOperators Matrix

/-! ### 1. Superfloe-Based Lag-$M$ Noise Inflation (``, Section 5.1) -/

/-- Number of numerical integration steps per observation window
$M = \lfloor \Delta t^{\mathrm{obs}} / \Delta t \rfloor$. -/
noncomputable def obsStepLag (dtObs dt : ℝ) : ℕ := ⌊dtObs / dt⌋₊

theorem obsStepLag_def (dtObs dt : ℝ) : obsStepLag dtObs dt = ⌊dtObs / dt⌋₊ := rfl

/-- **Observational step-size conversion discrepancy**: at $\Delta t = 25\,\mathrm{s}$,
$100 \Delta t = 2500\,\mathrm{s} = 25 / 36\,\mathrm{h} \ne 1.4\,\mathrm{h} = 5040\,\mathrm{s}$,
and $\lfloor 5040 / 25 \rfloor = 201 \ne 100$. -/
theorem table2_obsStep_discrepancy :
    (100 : ℝ) * 25 / 3600 = 25 / 36 ∧
      (100 : ℝ) * 25 / 3600 ≠ 14 / 10 ∧
      obsStepLag (14 / 10 * 3600) 25 = 201 ∧
      obsStepLag (14 / 10 * 3600) 25 ≠ 100 := by
  rw [obsStepLag_def]
  have hdiv : (14 / 10 * 3600 : ℝ) / 25 = 1008 / 5 := by norm_num
  have hfl : ⌊(1008 / 5 : ℝ)⌋₊ = 201 :=
    (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [hdiv, hfl]
  · rw [hdiv, hfl]; omega

/-- Lag-$M$ difference vector $(\mathbf{F}_2 - \mathbf{F}_1)_k = f(k + M) - f(k)$ on
`Fin (N - M)`, 0-indexed over `N` stored samples. -/
def laggedDiffSeries (N M : ℕ) (f : Fin N → ℝ) (k : Fin (N - M)) : ℝ :=
  f ⟨k.1 + M, by omega⟩ - f ⟨k.1, by omega⟩

theorem laggedDiffSeries_def (N M : ℕ) (f : Fin N → ℝ) (k : Fin (N - M)) :
    laggedDiffSeries N M f k = f ⟨k.1 + M, by omega⟩ - f ⟨k.1, by omega⟩ := rfl

/-- Lag-$M$ noise inflation standard deviation $\mathrm{StdDev}(\mathbf{F}_2 - \mathbf{F}_1)$. -/
noncomputable def laggedNoiseInflation (N M : ℕ) (f : Fin N → ℝ) : ℝ :=
  sampleStdDev (laggedDiffSeries N M f)

theorem laggedNoiseInflation_def (N M : ℕ) (f : Fin N → ℝ) :
    laggedNoiseInflation N M f = sampleStdDev (laggedDiffSeries N M f) := rfl

theorem laggedNoiseInflation_nonneg (N M : ℕ) (f : Fin N → ℝ) :
    0 ≤ laggedNoiseInflation N M f :=
  sampleStdDev_nonneg _

@[simp]
theorem laggedNoiseInflation_const (N M : ℕ) (c : ℝ) :
    laggedNoiseInflation N M (fun _ ↦ c) = 0 := by
  have hz : laggedDiffSeries N M (fun _ ↦ c) = fun _ ↦ 0 := funext fun _ ↦ sub_self c
  rw [laggedNoiseInflation_def, hz, sampleStdDev_const]

/-- Constant-offset invariance of `laggedNoiseInflation`. -/
@[simp]
theorem laggedNoiseInflation_add_const (N M : ℕ) (f : Fin N → ℝ) (c : ℝ) :
    laggedNoiseInflation N M (fun j ↦ f j + c) = laggedNoiseInflation N M f := by
  have heq : laggedDiffSeries N M (fun j ↦ f j + c) = laggedDiffSeries N M f :=
    funext fun k ↦ by simp [laggedDiffSeries_def]
  rw [laggedNoiseInflation_def, heq, laggedNoiseInflation_def]

/-- Positive homogeneity of `laggedNoiseInflation` under scaling by `a : ℝ`. -/
theorem laggedNoiseInflation_const_mul (N M : ℕ) (a : ℝ) (f : Fin N → ℝ) :
    laggedNoiseInflation N M (fun j ↦ a * f j) = |a| * laggedNoiseInflation N M f := by
  have heq : laggedDiffSeries N M (fun j ↦ a * f j) = fun k ↦ a * laggedDiffSeries N M f k :=
    funext fun k ↦ by rw [laggedDiffSeries_def, laggedDiffSeries_def]; ring
  rw [laggedNoiseInflation_def, heq, sampleStdDev_const_mul, laggedNoiseInflation_def]

/-- Triangle-inequality upper bound on `laggedNoiseInflation` via `sampleStdDev_sub_le_add`:
$\tilde{\sigma} \le \sigma(\mathbf{F}_2) + \sigma(\mathbf{F}_1)$. -/
theorem laggedNoiseInflation_le_add_window_stdDev (N M : ℕ) (f : Fin N → ℝ) :
    laggedNoiseInflation N M f ≤
      sampleStdDev (fun k : Fin (N - M) ↦ f ⟨k.1 + M, by omega⟩) +
        sampleStdDev (fun k : Fin (N - M) ↦ f ⟨k.1, by omega⟩) :=
  sampleStdDev_sub_le_add _ _

/-- Bessel-corrected lag-$M$ noise inflation standard deviation
$\mathrm{unbiasedSampleStdDev}(\mathbf{F}_2 - \mathbf{F}_1)$ (matching MATLAB `std(F2 - F1)` with
$1 / (N - M - 1)$ normalization). -/
noncomputable def laggedNoiseInflationBessel (N M : ℕ) (f : Fin N → ℝ) : ℝ :=
  unbiasedSampleStdDev (laggedDiffSeries N M f)

theorem laggedNoiseInflationBessel_def (N M : ℕ) (f : Fin N → ℝ) :
    laggedNoiseInflationBessel N M f = unbiasedSampleStdDev (laggedDiffSeries N M f) := rfl

theorem laggedNoiseInflationBessel_nonneg (N M : ℕ) (f : Fin N → ℝ) :
    0 ≤ laggedNoiseInflationBessel N M f :=
  unbiasedSampleStdDev_nonneg _

@[simp]
theorem laggedNoiseInflationBessel_const (N M : ℕ) (c : ℝ) :
    laggedNoiseInflationBessel N M (fun _ ↦ c) = 0 := by
  have hz : laggedDiffSeries N M (fun _ ↦ c) = fun _ ↦ 0 := funext fun _ ↦ sub_self c
  rw [laggedNoiseInflationBessel_def, hz, unbiasedSampleStdDev_def, unbiasedSampleVariance_const,
    Real.sqrt_zero]

/-- Constant-offset invariance of `laggedNoiseInflationBessel`. -/
@[simp]
theorem laggedNoiseInflationBessel_add_const (N M : ℕ) (f : Fin N → ℝ) (c : ℝ) :
    laggedNoiseInflationBessel N M (fun j ↦ f j + c) = laggedNoiseInflationBessel N M f := by
  have heq : laggedDiffSeries N M (fun j ↦ f j + c) = laggedDiffSeries N M f :=
    funext fun k ↦ by simp [laggedDiffSeries_def]
  rw [laggedNoiseInflationBessel_def, heq, laggedNoiseInflationBessel_def]

/-- Positive homogeneity of `laggedNoiseInflationBessel` under scaling by `a : ℝ`. -/
theorem laggedNoiseInflationBessel_const_mul (N M : ℕ) (a : ℝ) (f : Fin N → ℝ) :
    laggedNoiseInflationBessel N M (fun j ↦ a * f j) =
      |a| * laggedNoiseInflationBessel N M f := by
  have heq : laggedDiffSeries N M (fun j ↦ a * f j) =
      fun k ↦ a * laggedDiffSeries N M f k :=
    funext fun k ↦ by rw [laggedDiffSeries_def, laggedDiffSeries_def]; ring
  rw [laggedNoiseInflationBessel_def, heq, unbiasedSampleStdDev_const_mul,
    laggedNoiseInflationBessel_def]

/-- Exact Bessel-correction factor relating `laggedNoiseInflationBessel` ($1 / (N - M - 1)$
normalization, matching MATLAB `std(F2 - F1)`) to `laggedNoiseInflation` ($1 / (N - M)$
normalization) when `M + 2 ≤ N`. -/
theorem laggedNoiseInflationBessel_eq_mul {N M : ℕ} (hNM : M + 2 ≤ N) (f : Fin N → ℝ) :
    laggedNoiseInflationBessel N M f =
      Real.sqrt (((N - M : ℕ) : ℝ) / (((N - M : ℕ) : ℝ) - 1)) * laggedNoiseInflation N M f := by
  have h2 : (2 : ℝ) ≤ ((N - M : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ N - M)
  have hratio_nn : 0 ≤ ((N - M : ℕ) : ℝ) / (((N - M : ℕ) : ℝ) - 1) :=
    div_nonneg (by linarith) (by linarith)
  rw [laggedNoiseInflationBessel_def, unbiasedSampleStdDev_def,
    unbiasedSampleVariance_eq_div_mul_sampleVariance, Fintype.card_fin,
    Real.sqrt_mul hratio_nn, laggedNoiseInflation_def, sampleStdDev_def]

/-- Bessel-corrected lag-$M$ noise inflation dominates the population-normalized lag-$M$ noise
inflation (`laggedNoiseInflation N M f ≤ laggedNoiseInflationBessel N M f`) for `M + 2 ≤ N`. -/
theorem laggedNoiseInflation_le_laggedNoiseInflationBessel {N M : ℕ} (hNM : M + 2 ≤ N)
    (f : Fin N → ℝ) :
    laggedNoiseInflation N M f ≤ laggedNoiseInflationBessel N M f := by
  have h2 : (2 : ℝ) ≤ ((N - M : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ N - M)
  have hge1 : 1 ≤ Real.sqrt (((N - M : ℕ) : ℝ) / (((N - M : ℕ) : ℝ) - 1)) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (((N - M : ℕ) : ℝ) / (((N - M : ℕ) : ℝ) - 1)) :=
        Real.sqrt_le_sqrt ((one_le_div (by linarith)).mpr (by linarith))
  rw [laggedNoiseInflationBessel_eq_mul hNM f]
  exact le_mul_of_one_le_left (laggedNoiseInflation_nonneg N M f) hge1

/-- Superfloe-based rotational torque noise inflation coefficient $\tilde{\sigma}_\omega^l$ for
large floe `l` computed from a time series `stSeq` of superfloe model states. -/
noncomputable def computeTorqueInflation {ι : Type*} (p : ι → ι → FloeContactParams)
    (superSet : Finset ι) (geom : ι → CylindricalFloe) (N M : ℕ)
    (stSeq : Fin N → ι → FloeState) (l : ι) : ℝ :=
  laggedNoiseInflation N M (fun j ↦ subgridContactTorque p superSet geom (stSeq j) l)

theorem computeTorqueInflation_def {ι : Type*} (p : ι → ι → FloeContactParams)
    (superSet : Finset ι) (geom : ι → CylindricalFloe) (N M : ℕ)
    (stSeq : Fin N → ι → FloeState) (l : ι) :
    computeTorqueInflation p superSet geom N M stSeq l =
      laggedNoiseInflation N M (fun j ↦ subgridContactTorque p superSet geom (stSeq j) l) := rfl

/-- Nonnegativity of the rotational torque noise inflation coefficient. -/
theorem computeTorqueInflation_nonneg {ι : Type*} (p : ι → ι → FloeContactParams)
    (superSet : Finset ι) (geom : ι → CylindricalFloe) (N M : ℕ)
    (stSeq : Fin N → ι → FloeState) (l : ι) :
    0 ≤ computeTorqueInflation p superSet geom N M stSeq l :=
  laggedNoiseInflation_nonneg N M _

/-- Bare truncation (`superSet = ∅`) produces identically zero torque noise inflation. -/
@[simp]
theorem computeTorqueInflation_empty {ι : Type*} (p : ι → ι → FloeContactParams)
    (geom : ι → CylindricalFloe) (N M : ℕ) (stSeq : Fin N → ι → FloeState) (l : ι) :
    computeTorqueInflation p ∅ geom N M stSeq l = 0 := by
  have hz : (fun j : Fin N ↦ subgridContactTorque p ∅ geom (stSeq j) l) = fun _ ↦ 0 :=
    funext fun j ↦ by simp [subgridContactTorque_def, totalContactTorque_def]
  rw [computeTorqueInflation_def, hz, laggedNoiseInflation_const]

/-- Superfloe-based translational contact-force noise inflation vector
$\tilde{\boldsymbol{\sigma}}_c^l \in \mathbb{R}^2$ for large floe `l`. -/
noncomputable def computeForceInflation {ι : Type*} (p : ι → ι → FloeContactParams)
    (superSet : Finset ι) (geom : ι → CylindricalFloe) (N M : ℕ)
    (stSeq : Fin N → ι → FloeState) (l : ι) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun c : Fin 2 ↦
    laggedNoiseInflation N M (fun j ↦ subgridContactForce p superSet geom (stSeq j) l c)

theorem computeForceInflation_def {ι : Type*} (p : ι → ι → FloeContactParams)
    (superSet : Finset ι) (geom : ι → CylindricalFloe) (N M : ℕ)
    (stSeq : Fin N → ι → FloeState) (l : ι) (c : Fin 2) :
    computeForceInflation p superSet geom N M stSeq l c =
      laggedNoiseInflation N M (fun j ↦ subgridContactForce p superSet geom (stSeq j) l c) := rfl

/-- Coordinatewise nonnegativity of the translational contact-force noise inflation vector. -/
theorem computeForceInflation_coord_nonneg {ι : Type*} (p : ι → ι → FloeContactParams)
    (superSet : Finset ι) (geom : ι → CylindricalFloe) (N M : ℕ)
    (stSeq : Fin N → ι → FloeState) (l : ι) (c : Fin 2) :
    0 ≤ computeForceInflation p superSet geom N M stSeq l c :=
  laggedNoiseInflation_nonneg N M _

/-- Bare truncation (`superSet = ∅`) produces identically zero translational force inflation. -/
@[simp]
theorem computeForceInflation_empty {ι : Type*} (p : ι → ι → FloeContactParams)
    (geom : ι → CylindricalFloe) (N M : ℕ) (stSeq : Fin N → ι → FloeState) (l : ι) :
    computeForceInflation p ∅ geom N M stSeq l = 0 := by
  ext c
  have hz : (fun j : Fin N ↦ subgridContactForce p ∅ geom (stSeq j) l c) = fun _ ↦ 0 :=
    funext fun j ↦ by simp [subgridContactForce_def, totalContactForce_def]
  rw [computeForceInflation_def, hz, laggedNoiseInflation_const]
  rfl

/-- Strictly positive `laggedNoiseInflation` witness when collisions occur intermittently across
the lag-$M$ window (`M < N`). -/
theorem exists_pos_laggedNoiseInflation :
    ∃ f : Fin 4 → ℝ, 0 < laggedNoiseInflation 4 1 f := by
  let f : Fin 4 → ℝ := fun k ↦ if k.1 = 1 then 1 else 0
  refine ⟨f, ?_⟩
  rw [laggedNoiseInflation_def, sampleStdDev_pos_iff]
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
  norm_num [laggedDiffSeries_def, f]

/-- **Physical collision-sequence force-inflation witness**: on the two-floe cylindrical geometry
`sampleTwoFloeGeom` (`sampleLargeFloe` and `sampleSmallFloe`) under `table2ContactParams`, an
intermittent collision sequence alternating between `sampleTwoFloeState` (separated) and
`sampleCollidingState` (overlapping) produces strictly positive $x$-component force inflation
`0 < computeForceInflation ... 0 0` on the resolved large floe `0` from subgrid floe `{1}`. -/
theorem exists_physical_collision_forceInflation_pos :
    ∃ stSeq : Fin 4 → Fin 2 → FloeState,
      0 < computeForceInflation (fun _ _ ↦ table2ContactParams) ({1} : Finset (Fin 2))
        sampleTwoFloeGeom 4 1 stSeq 0 0 := by
  let stSeq : Fin 4 → Fin 2 → FloeState :=
    fun k ↦ if k.1 = 1 then sampleCollidingState else sampleTwoFloeState
  refine ⟨stSeq, ?_⟩
  have hrl : sampleLargeFloe.radius = 4220 := by rw [sampleLargeFloe_def]
  have hrs : sampleSmallFloe.radius = 1510 := by rw [sampleSmallFloe_def]
  have hr0 : (sampleTwoFloeGeom 0).radius = 4220 := by rw [sampleTwoFloeGeom_def, hrl]
  have hr1 : (sampleTwoFloeGeom 1).radius = 1510 := by rw [sampleTwoFloeGeom_def, hrs]
  have hsep_dist : dist (sampleTwoFloeState 0).pos (sampleTwoFloeState 1).pos = 10000 := by
    rw [EuclideanSpace.dist_eq, sampleTwoFloeState_def, sampleTwoFloeState_def]
    simp only [Fin.sum_univ_two, Real.dist_eq]
    norm_num
    rw [show (100000000 : ℝ) = 10000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hno_sep : ¬ normalOverlap (sampleTwoFloeGeom 0).radius (sampleTwoFloeGeom 1).radius
      (sampleTwoFloeState 0).pos (sampleTwoFloeState 1).pos < 0 := by
    rw [normalOverlap_def, hsep_dist, hr0, hr1]; norm_num
  have hf_sep : subgridContactForce (fun _ _ ↦ table2ContactParams) ({1} : Finset (Fin 2))
      sampleTwoFloeGeom sampleTwoFloeState 0 0 = 0 := by
    simp [subgridContactForce_def, totalContactForce_def, pairwiseContactForce_def,
      normalContactForce_def, tangentialContactForce_def, normalContactForceScalar_def,
      tangentialContactForceScalar_def, rawTangentialContactForceScalar_def, coulombCap_def,
      hno_sep]
  have hcol_dist : dist (sampleCollidingState 0).pos (sampleCollidingState 1).pos = 5000 := by
    rw [EuclideanSpace.dist_eq, sampleCollidingState_def, sampleCollidingState_def]
    simp only [Fin.sum_univ_two, Real.dist_eq]
    norm_num
    rw [show (25000000 : ℝ) = 5000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcol_ne : (sampleCollidingState 0).pos ≠ (sampleCollidingState 1).pos := by
    intro heq
    rw [heq, dist_self] at hcol_dist
    norm_num at hcol_dist
  have hcol_ov : normalOverlap (sampleTwoFloeGeom 0).radius (sampleTwoFloeGeom 1).radius
      (sampleCollidingState 0).pos (sampleCollidingState 1).pos < 0 := by
    rw [normalOverlap_def, hcol_dist, hr0, hr1]; norm_num
  have hcol_ch : 0 < overlapChordLength (sampleTwoFloeGeom 0).radius (sampleTwoFloeGeom 1).radius
      (dist (sampleCollidingState 0).pos (sampleCollidingState 1).pos) := by
    rw [hcol_dist, hr0, hr1]
    exact overlapChordLength_pos (by norm_num) (by norm_num) (by norm_num)
  have hnorm_vec : contactNormal (sampleCollidingState 0).pos (sampleCollidingState 1).pos =
      !₂[(1 : ℝ), 0] := by
    ext i
    rw [contactNormal_def]
    have hdiff : (sampleCollidingState 1).pos - (sampleCollidingState 0).pos = !₂[5000, 0] := by
      ext j
      rw [PiLp.sub_apply, sampleCollidingState_def, sampleCollidingState_def]
      fin_cases j <;> simp
    rw [hcol_dist, hdiff]
    fin_cases i <;> norm_num
  have htan_vec0 : contactTangent (sampleCollidingState 0).pos (sampleCollidingState 1).pos 0 =
      0 := by
    rw [contactTangent_def, hnorm_vec, EuclideanGeometry.rot90_def]
    simp
  have hf_col_ne : subgridContactForce (fun _ _ ↦ table2ContactParams) ({1} : Finset (Fin 2))
      sampleTwoFloeGeom sampleCollidingState 0 0 ≠ 0 := by
    rw [subgridContactForce_def, totalContactForce_def, Finset.sum_singleton,
      pairwiseContactForce_def, PiLp.add_apply, normalContactForce_def, tangentialContactForce_def,
      PiLp.smul_apply, PiLp.smul_apply, htan_vec0, smul_zero, add_zero, hnorm_vec]
    have hn0 : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 = 1 := rfl
    rw [hn0, smul_eq_mul, mul_one, normalContactForceScalar_def,
      ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hcol_ne, hcol_ov⟩ hnot]
    have hE : table2ContactParams.youngModulus = 125000000 := by rw [table2ContactParams_def]
    rw [hE]
    exact mul_ne_zero (mul_ne_zero hcol_ch.ne' (by norm_num)) hcol_ov.ne
  rw [computeForceInflation_def, laggedNoiseInflation_def, sampleStdDev_pos_iff]
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
  have hd0 : laggedDiffSeries 4 1
      (fun j ↦ subgridContactForce (fun _ _ ↦ table2ContactParams) ({1} : Finset (Fin 2))
        sampleTwoFloeGeom (stSeq j) 0 0) ⟨0, by omega⟩ =
      subgridContactForce (fun _ _ ↦ table2ContactParams) ({1} : Finset (Fin 2))
        sampleTwoFloeGeom sampleCollidingState 0 0 := by
    simp [laggedDiffSeries_def, stSeq, hf_sep]
  have hd1 : laggedDiffSeries 4 1
      (fun j ↦ subgridContactForce (fun _ _ ↦ table2ContactParams) ({1} : Finset (Fin 2))
        sampleTwoFloeGeom (stSeq j) 0 0) ⟨1, by omega⟩ =
      -subgridContactForce (fun _ _ ↦ table2ContactParams) ({1} : Finset (Fin 2))
        sampleTwoFloeGeom sampleCollidingState 0 0 := by
    simp [laggedDiffSeries_def, stSeq, hf_sep]
  rw [hd0, hd1]
  intro heq
  apply hf_col_ne
  linarith

/-- Collision-sequence rotational torque-inflation witness on `sampleTwoFloeGeom`. -/
theorem exists_physical_collision_torqueInflation_pos :
    ∃ stSeq : Fin 4 → Fin 2 → FloeState,
      0 < computeTorqueInflation (fun _ _ ↦ table2ContactParams) ({1} : Finset (Fin 2))
        sampleTwoFloeGeom 4 1 stSeq 0 := by
  let stSeq : Fin 4 → Fin 2 → FloeState :=
    fun k ↦ if k.1 = 1 then sampleCollidingState else sampleTwoFloeState
  refine ⟨stSeq, ?_⟩
  have hno_sep : ¬ normalOverlap (sampleTwoFloeGeom 0).radius (sampleTwoFloeGeom 1).radius
      (sampleTwoFloeState 0).pos (sampleTwoFloeState 1).pos < 0 := by
    rw [normalOverlap_def, EuclideanSpace.dist_eq, sampleTwoFloeGeom_def, sampleTwoFloeGeom_def,
      sampleLargeFloe_def, sampleSmallFloe_def, sampleTwoFloeState_def, sampleTwoFloeState_def]
    simp only [Fin.sum_univ_two, Real.dist_eq]; norm_num
    rw [show (100000000 : ℝ) = 10000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have ht_sep : subgridContactTorque (fun _ _ ↦ table2ContactParams) ({1} : Finset (Fin 2))
      sampleTwoFloeGeom sampleTwoFloeState 0 = 0 := by
    simp [subgridContactTorque_def, totalContactTorque_def, pairwiseContactTorque_def,
      pairwiseContactForce_def, normalContactForce_def, tangentialContactForce_def,
      normalContactForceScalar_def, tangentialContactForceScalar_def,
      rawTangentialContactForceScalar_def, coulombCap_def, hno_sep]
  obtain ⟨⟨hcol_ne, hcol_ov⟩, hcol_ch, _⟩ := by
    simpa [isInContact_def] using sampleColliding_contact_witness
  have hcol_dist : dist (sampleCollidingState 0).pos (sampleCollidingState 1).pos = 5000 := by
    rw [EuclideanSpace.dist_eq, sampleCollidingState_def, sampleCollidingState_def]
    simp only [Fin.sum_univ_two, Real.dist_eq]; norm_num
    rw [show (25000000 : ℝ) = 5000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have htan_vec : contactTangent (sampleCollidingState 0).pos (sampleCollidingState 1).pos =
      !₂[(0 : ℝ), 1] := by
    ext i; rw [contactTangent_def, EuclideanGeometry.rot90_def, contactNormal_def, hcol_dist]
    fin_cases i <;> simp [sampleCollidingState_def]
  have hslip : 0 < tangentialSlipVel sampleLargeFloe.radius sampleSmallFloe.radius
      (sampleCollidingState 0) (sampleCollidingState 1) := by
    rw [tangentialSlipVel_eq hcol_ne, htan_vec, sampleLargeFloe_def, sampleSmallFloe_def,
      sampleCollidingState_def, sampleCollidingState_def]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; norm_num
  have hfT : 0 < tangentialContactForceScalar table2ContactParams sampleLargeFloe.radius
      sampleSmallFloe.radius (sampleCollidingState 0) (sampleCollidingState 1) := by
    have hE : (0 : ℝ) < 125000000 := by norm_num
    have hcond := eq_true (And.intro hcol_ne hcol_ov)
    simp only [tangentialContactForceScalar_def, coulombCap_def, normalContactForceScalar_def,
      rawTangentialContactForceScalar_def, hcond, ↓reduceIte, table2ContactParams_def]
    exact lt_max_of_lt_right (lt_min (mul_pos (by norm_num : (0 : ℝ) < 1 / 5) (abs_pos.mpr
      (mul_ne_zero (mul_ne_zero hcol_ch.ne' hE.ne') hcol_ov.ne)))
      (mul_pos (mul_pos hcol_ch hE) hslip))
  have ht_col : 0 < subgridContactTorque (fun _ _ ↦ table2ContactParams) ({1} : Finset (Fin 2))
      sampleTwoFloeGeom sampleCollidingState 0 := by
    rw [subgridContactTorque_def, totalContactTorque_def, Finset.sum_singleton,
      sampleTwoFloeGeom_def, sampleTwoFloeGeom_def, pairwiseContactTorque_eq _ hcol_ne]
    exact mul_pos (by rw [sampleLargeFloe_def]; norm_num) hfT
  rw [computeTorqueInflation_def, laggedNoiseInflation_def, sampleStdDev_pos_iff]
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
  simp [laggedDiffSeries_def, stSeq, ht_sep]; linarith

/-- Noise-inflated explicit Euler–Maruyama forecast step for large floe `l` incorporating
translational force noise $\tilde{\boldsymbol{\sigma}}_c^l \Delta \mathbf{W}_{\mathbf{v}}^l$ and
rotational torque noise $\tilde{\sigma}_\omega^l \Delta W_\omega^l$. -/
noncomputable def stepInflatedFloeEuler (floe : CylindricalFloe) (st : FloeState)
    (fContact : EuclideanSpace ℝ (Fin 2)) (τContact d₀ ρo : ℝ)
    (uO : EuclideanSpace ℝ (Fin 2)) (vortZ dt : ℝ)
    (σForce : EuclideanSpace ℝ (Fin 2)) (σTorque : ℝ)
    (dWv : EuclideanSpace ℝ (Fin 2)) (dWω : ℝ) : FloeState :=
  stepFloeStateEuler floe st fContact τContact d₀ ρo uO vortZ dt
    (WithLp.toLp 2 fun c : Fin 2 ↦ σForce c * dWv c) (σTorque * dWω)

theorem stepInflatedFloeEuler_def (floe : CylindricalFloe) (st : FloeState)
    (fContact : EuclideanSpace ℝ (Fin 2)) (τContact d₀ ρo : ℝ)
    (uO : EuclideanSpace ℝ (Fin 2)) (vortZ dt : ℝ)
    (σForce : EuclideanSpace ℝ (Fin 2)) (σTorque : ℝ)
    (dWv : EuclideanSpace ℝ (Fin 2)) (dWω : ℝ) :
    stepInflatedFloeEuler floe st fContact τContact d₀ ρo uO vortZ dt σForce σTorque dWv dWω =
      stepFloeStateEuler floe st fContact τContact d₀ ρo uO vortZ dt
        (WithLp.toLp 2 fun c : Fin 2 ↦ σForce c * dWv c) (σTorque * dWω) := rfl

/-- When both force and torque inflation coefficients vanish, `stepInflatedFloeEuler` reduces
identically to the uninflated step `stepFloeStateEuler ... 0 0`. -/
theorem stepInflatedFloeEuler_zero_inflation (floe : CylindricalFloe) (st : FloeState)
    (fContact : EuclideanSpace ℝ (Fin 2)) (τContact d₀ ρo : ℝ)
    (uO : EuclideanSpace ℝ (Fin 2)) (vortZ dt : ℝ)
    (dWv : EuclideanSpace ℝ (Fin 2)) (dWω : ℝ) :
    stepInflatedFloeEuler floe st fContact τContact d₀ ρo uO vortZ dt 0 0 dWv dWω =
      stepFloeStateEuler floe st fContact τContact d₀ ρo uO vortZ dt 0 0 := by
  have hz : (WithLp.toLp 2 fun c : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 2)) c * dWv c) = 0 := by
    ext c; simp
  rw [stepInflatedFloeEuler_def, hz, zero_mul]

/-! ### 2. Augmented State Vector & Partial Observation Operator (Section 5.1, lines 646–656) -/

/-- Exact coordinate flattening map from `DEMSystemState Lt Ko` to
`Fin (demStateDim Lt (2 * Ko)) → ℝ`, matching the $6 L_t + D^o$ state-vector layout. -/
noncomputable def flattenDEMState (Lt Ko : ℕ) (s : DEMSystemState Lt Ko)
    (idx : Fin (demStateDim Lt (2 * Ko))) : ℝ :=
  if h1 : idx.1 < Lt then (s.floes ⟨idx.1, h1⟩).pos 0
  else if h2 : idx.1 < 2 * Lt then (s.floes ⟨idx.1 - Lt, by omega⟩).pos 1
  else if h3 : idx.1 < 3 * Lt then (s.floes ⟨idx.1 - 2 * Lt, by omega⟩).angle
  else if h4 : idx.1 < 4 * Lt then (s.floes ⟨idx.1 - 3 * Lt, by omega⟩).vel 0
  else if h5 : idx.1 < 5 * Lt then (s.floes ⟨idx.1 - 4 * Lt, by omega⟩).vel 1
  else if h6 : idx.1 < 6 * Lt then (s.floes ⟨idx.1 - 5 * Lt, by omega⟩).angVel
  else
    let mIdx := idx.1 - 6 * Lt
    have hm : mIdx < 2 * Ko := by
      have hdim : idx.1 < 6 * Lt + 2 * Ko := by simpa [demStateDim_def] using idx.2
      omega
    if mIdx % 2 = 0 then (s.oceanModes ⟨mIdx / 2, by omega⟩).re
    else (s.oceanModes ⟨mIdx / 2, by omega⟩).im

theorem flattenDEMState_def (Lt Ko : ℕ) (s : DEMSystemState Lt Ko)
    (idx : Fin (demStateDim Lt (2 * Ko))) :
    flattenDEMState Lt Ko s idx =
      if h1 : idx.1 < Lt then (s.floes ⟨idx.1, h1⟩).pos 0
      else if h2 : idx.1 < 2 * Lt then (s.floes ⟨idx.1 - Lt, by omega⟩).pos 1
      else if h3 : idx.1 < 3 * Lt then (s.floes ⟨idx.1 - 2 * Lt, by omega⟩).angle
      else if h4 : idx.1 < 4 * Lt then (s.floes ⟨idx.1 - 3 * Lt, by omega⟩).vel 0
      else if h5 : idx.1 < 5 * Lt then (s.floes ⟨idx.1 - 4 * Lt, by omega⟩).vel 1
      else if h6 : idx.1 < 6 * Lt then (s.floes ⟨idx.1 - 5 * Lt, by omega⟩).angVel
      else
        let mIdx := idx.1 - 6 * Lt
        have hm : mIdx < 2 * Ko := by
          have hdim : idx.1 < 6 * Lt + 2 * Ko := by simpa [demStateDim_def] using idx.2
          omega
        if mIdx % 2 = 0 then (s.oceanModes ⟨mIdx / 2, by omega⟩).re
        else (s.oceanModes ⟨mIdx / 2, by omega⟩).im := rfl

/-- Inverse unflattening map reconstructing `DEMSystemState Lt Ko` from a flattened vector. -/
noncomputable def unflattenDEMState (Lt Ko : ℕ) (v : Fin (demStateDim Lt (2 * Ko)) → ℝ) :
    DEMSystemState Lt Ko where
  floes l := ⟨!₂[v ⟨l.1, by rw [demStateDim_def]; omega⟩,
      v ⟨Lt + l.1, by rw [demStateDim_def]; omega⟩],
    v ⟨2 * Lt + l.1, by rw [demStateDim_def]; omega⟩,
    !₂[v ⟨3 * Lt + l.1, by rw [demStateDim_def]; omega⟩,
      v ⟨4 * Lt + l.1, by rw [demStateDim_def]; omega⟩],
    v ⟨5 * Lt + l.1, by rw [demStateDim_def]; omega⟩⟩
  oceanModes k := ⟨v ⟨6 * Lt + 2 * k.1, by rw [demStateDim_def]; omega⟩,
    v ⟨6 * Lt + 2 * k.1 + 1, by rw [demStateDim_def]; omega⟩⟩

theorem unflattenDEMState_def (Lt Ko : ℕ) (v : Fin (demStateDim Lt (2 * Ko)) → ℝ) :
    unflattenDEMState Lt Ko v =
      ⟨fun l ↦ ⟨!₂[v ⟨l.1, by rw [demStateDim_def]; omega⟩,
          v ⟨Lt + l.1, by rw [demStateDim_def]; omega⟩],
        v ⟨2 * Lt + l.1, by rw [demStateDim_def]; omega⟩,
        !₂[v ⟨3 * Lt + l.1, by rw [demStateDim_def]; omega⟩,
          v ⟨4 * Lt + l.1, by rw [demStateDim_def]; omega⟩],
        v ⟨5 * Lt + l.1, by rw [demStateDim_def]; omega⟩⟩,
       fun k ↦ ⟨v ⟨6 * Lt + 2 * k.1, by rw [demStateDim_def]; omega⟩,
        v ⟨6 * Lt + 2 * k.1 + 1, by rw [demStateDim_def]; omega⟩⟩⟩ := rfl

/-- Left inversion: `unflattenDEMState` recovers every `DEMSystemState` from `flattenDEMState`. -/
theorem unflattenDEMState_flattenDEMState (Lt Ko : ℕ) (s : DEMSystemState Lt Ko) :
    unflattenDEMState Lt Ko (flattenDEMState Lt Ko s) = s := by
  refine DEMSystemState.ext (funext fun l ↦ ?_) (funext fun k ↦ ?_)
  · have hl := l.2
    have h1 : ¬ Lt + l.1 < Lt ∧ Lt + l.1 < 2 * Lt := by omega
    have h2 : ¬ 2 * Lt + l.1 < Lt ∧ ¬ 2 * Lt + l.1 < 2 * Lt ∧ 2 * Lt + l.1 < 3 * Lt := by omega
    have h3 : ¬ 3 * Lt + l.1 < Lt ∧ ¬ 3 * Lt + l.1 < 2 * Lt ∧ ¬ 3 * Lt + l.1 < 3 * Lt ∧
        3 * Lt + l.1 < 4 * Lt := by omega
    have h4 : ¬ 4 * Lt + l.1 < Lt ∧ ¬ 4 * Lt + l.1 < 2 * Lt ∧ ¬ 4 * Lt + l.1 < 3 * Lt ∧
        ¬ 4 * Lt + l.1 < 4 * Lt ∧ 4 * Lt + l.1 < 5 * Lt := by omega
    have h5 : ¬ 5 * Lt + l.1 < Lt ∧ ¬ 5 * Lt + l.1 < 2 * Lt ∧ ¬ 5 * Lt + l.1 < 3 * Lt ∧
        ¬ 5 * Lt + l.1 < 4 * Lt ∧ ¬ 5 * Lt + l.1 < 5 * Lt ∧ 5 * Lt + l.1 < 6 * Lt := by omega
    refine FloeState.ext ?_ ?_ ?_ ?_ <;> (try (ext i; fin_cases i)) <;>
      simp only [unflattenDEMState_def, flattenDEMState_def, hl, h1, h2, h3, h4, h5, ↓reduceDIte,
        Nat.add_sub_cancel_left] <;> rfl
  · have h6 : ∀ n, ¬ 6 * Lt + n < Lt ∧ ¬ 6 * Lt + n < 2 * Lt ∧ ¬ 6 * Lt + n < 3 * Lt ∧
        ¬ 6 * Lt + n < 4 * Lt ∧ ¬ 6 * Lt + n < 5 * Lt ∧ ¬ 6 * Lt + n < 6 * Lt := fun n ↦ by omega
    refine Complex.ext ?_ ?_ <;> simp only [unflattenDEMState_def, flattenDEMState_def,
      Nat.add_assoc, h6 (2 * k.1), h6 (2 * k.1 + 1), ↓reduceDIte, Nat.add_sub_cancel_left,
      show 2 * k.1 % 2 = 0 by omega, show (2 * k.1 + 1) % 2 ≠ 0 by omega, ↓reduceIte,
      show 2 * k.1 / 2 = k.1 by omega, show (2 * k.1 + 1) / 2 = k.1 by omega]

/-- Injectivity of the state-flattening encoding `flattenDEMState Lt Ko`. -/
theorem flattenDEMState_injective (Lt Ko : ℕ) : Function.Injective (flattenDEMState Lt Ko) :=
  fun _ _ h ↦ by
    simpa [unflattenDEMState_flattenDEMState] using congrArg (unflattenDEMState Lt Ko) h

/-- Right inversion: `flattenDEMState` recovers every vector from `unflattenDEMState`. -/
theorem flattenDEMState_unflattenDEMState (Lt Ko : ℕ)
    (v : Fin (demStateDim Lt (2 * Ko)) → ℝ) :
    flattenDEMState Lt Ko (unflattenDEMState Lt Ko v) = v := by
  ext idx
  have hdim : idx.1 < 6 * Lt + 2 * Ko := by simpa [demStateDim_def] using idx.2
  rw [flattenDEMState_def, unflattenDEMState_def]
  split_ifs with h1 h2 h3 h4 h5 h6
  · apply congrArg v; ext; rfl
  · apply congrArg v; ext; dsimp only; omega
  · apply congrArg v; ext; dsimp only; omega
  · apply congrArg v; ext; dsimp only; omega
  · apply congrArg v; ext; dsimp only; omega
  · apply congrArg v; ext; dsimp only; omega
  · dsimp only
    split_ifs with hmod <;> apply congrArg v <;> ext <;> dsimp only <;> omega

/-- Surjectivity of the state-flattening encoding `flattenDEMState Lt Ko`. -/
theorem flattenDEMState_surjective (Lt Ko : ℕ) : Function.Surjective (flattenDEMState Lt Ko) :=
  fun v ↦ ⟨unflattenDEMState Lt Ko v, flattenDEMState_unflattenDEMState Lt Ko v⟩

/-- Coordinate equivalence `DEMSystemState Lt Ko ≃ (Fin (demStateDim Lt (2 * Ko)) → ℝ)`. -/
noncomputable def demStateEquiv (Lt Ko : ℕ) :
    DEMSystemState Lt Ko ≃ (Fin (demStateDim Lt (2 * Ko)) → ℝ) where
  toFun := flattenDEMState Lt Ko
  invFun := unflattenDEMState Lt Ko
  left_inv := unflattenDEMState_flattenDEMState Lt Ko
  right_inv := flattenDEMState_unflattenDEMState Lt Ko

@[simp] theorem demStateEquiv_apply (Lt Ko : ℕ) (s : DEMSystemState Lt Ko) :
    demStateEquiv Lt Ko s = flattenDEMState Lt Ko s := rfl

@[simp] theorem demStateEquiv_symm_apply (Lt Ko : ℕ) (v : Fin (demStateDim Lt (2 * Ko)) → ℝ) :
    (demStateEquiv Lt Ko).symm v = unflattenDEMState Lt Ko v := rfl

/-- Partial observation projection extracting the positions and angles of the first `L₀` large
floes while leaving velocities, angular velocities, small floes, and ocean modes unobserved. -/
def partialFloeObsOp {L₀ Lt Ko : ℕ} (hle : L₀ ≤ Lt) (s : DEMSystemState Lt Ko) :
    FloePartialObs L₀ where
  pos l := (s.floes ⟨l.1, lt_of_lt_of_le l.2 hle⟩).pos
  angle l := (s.floes ⟨l.1, lt_of_lt_of_le l.2 hle⟩).angle

theorem partialFloeObsOp_def {L₀ Lt Ko : ℕ} (hle : L₀ ≤ Lt) (s : DEMSystemState Lt Ko) :
    partialFloeObsOp hle s =
      ⟨fun l ↦ (s.floes ⟨l.1, lt_of_lt_of_le l.2 hle⟩).pos,
       fun l ↦ (s.floes ⟨l.1, lt_of_lt_of_le l.2 hle⟩).angle⟩ := rfl

/-- `partialFloeObsOp` is invariant to all floe velocities, angular velocities, and ocean Fourier
modes (confirming that ocean recovery in EAKF relies entirely on forecast cross-covariances). -/
theorem partialFloeObsOp_indep_of_vel_and_ocean {L₀ Lt Ko : ℕ} (hle : L₀ ≤ Lt)
    (s₁ s₂ : DEMSystemState Lt Ko)
    (hpos : ∀ l : Fin L₀,
      (s₁.floes ⟨l.1, lt_of_lt_of_le l.2 hle⟩).pos =
        (s₂.floes ⟨l.1, lt_of_lt_of_le l.2 hle⟩).pos)
    (hang : ∀ l : Fin L₀,
      (s₁.floes ⟨l.1, lt_of_lt_of_le l.2 hle⟩).angle =
        (s₂.floes ⟨l.1, lt_of_lt_of_le l.2 hle⟩).angle) :
    partialFloeObsOp hle s₁ = partialFloeObsOp hle s₂ := by
  rw [partialFloeObsOp_def, partialFloeObsOp_def]
  congr 1 <;> funext l
  · exact hpos l
  · exact hang l

/-- Linear observation vector $h \in \mathbb{R}^{6 L_t + 2 K_o}$ selecting the $x$-position of
resolved large floe `l` (`l.1 < Lt`) from `flattenDEMState Lt Ko`. -/
def partialObsPosXVec (Lt Ko : ℕ) {L₀ : ℕ} (l : Fin L₀)
    (idx : Fin (demStateDim Lt (2 * Ko))) : ℝ :=
  if idx.1 = l.1 then 1 else 0

theorem partialObsPosXVec_def (Lt Ko : ℕ) {L₀ : ℕ} (l : Fin L₀)
    (idx : Fin (demStateDim Lt (2 * Ko))) :
    partialObsPosXVec Lt Ko l idx = if idx.1 = l.1 then 1 else 0 := rfl

/-- Exact bridge between the linear functional `partialObsPosXVec` on `flattenDEMState` and the
structured trajectory observation operator `partialFloeObsOp` on the $x$-position of floe `l`. -/
theorem dotProduct_partialObsPosXVec_flattenDEMState {L₀ Lt Ko : ℕ} (hle : L₀ ≤ Lt)
    (l : Fin L₀) (s : DEMSystemState Lt Ko) :
    dotProduct (partialObsPosXVec Lt Ko l) (flattenDEMState Lt Ko s) =
      (partialFloeObsOp hle s).pos l 0 := by
  have hl_lt : l.1 < Lt := lt_of_lt_of_le l.2 hle
  have hl_dim : l.1 < demStateDim Lt (2 * Ko) := by
    rw [demStateDim_def]; omega
  let idx₀ : Fin (demStateDim Lt (2 * Ko)) := ⟨l.1, hl_dim⟩
  rw [dotProduct, Finset.sum_eq_single idx₀]
  · simp [partialObsPosXVec_def, flattenDEMState_def, partialFloeObsOp_def, idx₀, hl_lt]
  · intro idx _ hne
    have hval_ne : idx.1 ≠ l.1 := fun heq ↦ hne (Fin.ext heq)
    simp [partialObsPosXVec_def, hval_ne]
  · intro hnot
    exact absurd (Finset.mem_univ idx₀) hnot

/-- Observation vector selecting the $y$-position of floe `l` from `flattenDEMState`. -/
def partialObsPosYVec (Lt Ko : ℕ) {L₀ : ℕ} (l : Fin L₀)
    (idx : Fin (demStateDim Lt (2 * Ko))) : ℝ := if idx.1 = Lt + l.1 then 1 else 0
theorem partialObsPosYVec_def (Lt Ko : ℕ) {L₀ : ℕ} (l : Fin L₀)
    (idx : Fin (demStateDim Lt (2 * Ko))) :
    partialObsPosYVec Lt Ko l idx = if idx.1 = Lt + l.1 then 1 else 0 := rfl

/-- Bridge from `partialObsPosYVec` on `flattenDEMState` to `(partialFloeObsOp hle s).pos l 1`. -/
theorem dotProduct_partialObsPosYVec_flattenDEMState {L₀ Lt Ko : ℕ} (hle : L₀ ≤ Lt)
    (l : Fin L₀) (s : DEMSystemState Lt Ko) :
    dotProduct (partialObsPosYVec Lt Ko l) (flattenDEMState Lt Ko s) =
      (partialFloeObsOp hle s).pos l 1 := by
  have hl := lt_of_lt_of_le l.2 hle
  rw [dotProduct, Finset.sum_eq_single ⟨Lt + l.1, by rw [demStateDim_def]; omega⟩]
  · simp [partialObsPosYVec_def, flattenDEMState_def, partialFloeObsOp_def,
      show ¬ Lt + l.1 < Lt by omega, show Lt + l.1 < 2 * Lt by omega]
  · exact fun idx _ hne ↦ by simp [partialObsPosYVec_def, Fin.ext_iff.not.mp hne]
  · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot

/-- Observation vector selecting the angle $\Omega^l$ of floe `l` from `flattenDEMState`. -/
def partialObsAngleVec (Lt Ko : ℕ) {L₀ : ℕ} (l : Fin L₀)
    (idx : Fin (demStateDim Lt (2 * Ko))) : ℝ := if idx.1 = 2 * Lt + l.1 then 1 else 0
theorem partialObsAngleVec_def (Lt Ko : ℕ) {L₀ : ℕ} (l : Fin L₀)
    (idx : Fin (demStateDim Lt (2 * Ko))) :
    partialObsAngleVec Lt Ko l idx = if idx.1 = 2 * Lt + l.1 then 1 else 0 := rfl

/-- Bridge from `partialObsAngleVec` on `flattenDEMState` to `(partialFloeObsOp hle s).angle l`. -/
theorem dotProduct_partialObsAngleVec_flattenDEMState {L₀ Lt Ko : ℕ} (hle : L₀ ≤ Lt)
    (l : Fin L₀) (s : DEMSystemState Lt Ko) :
    dotProduct (partialObsAngleVec Lt Ko l) (flattenDEMState Lt Ko s) =
      (partialFloeObsOp hle s).angle l := by
  have hl := lt_of_lt_of_le l.2 hle
  rw [dotProduct, Finset.sum_eq_single ⟨2 * Lt + l.1, by rw [demStateDim_def]; omega⟩]
  · simp [partialObsAngleVec_def, flattenDEMState_def, partialFloeObsOp_def,
      show ¬ 2 * Lt + l.1 < Lt by omega, show ¬ 2 * Lt + l.1 < 2 * Lt by omega,
      show 2 * Lt + l.1 < 3 * Lt by omega]
  · exact fun idx _ hne ↦ by simp [partialObsAngleVec_def, Fin.ext_iff.not.mp hne]
  · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot

end Papers.arxiv_2105_13569

end
