module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nan Chen, Quanling Deng, and Samuel N. Stechmann, "Superfloe Parameterization with Physics
Constraints for Uncertainty Quantification of Sea Ice Floes", arXiv:2105.13569 (2021),
https://arxiv.org/abs/2105.13569. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
algorithms, identities, and errata analyses formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Probability.Moments.Kurtosis
public import PaperLib.Statistics.Nonparametric.PairedSeparation
public import Papers.arxiv_2105_13569.CoupledDEM
public import Papers.arxiv_2105_13569.SuperfloeMerging

import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Short- and Long-Range Uncertainty Quantification with Superfloe Parameterization

Formalizes the short-term ensemble uncertainty propagation, long-range fat-tailed (positive excess
kurtosis) momentum statistics, and subgrid contact-force uncertainty decomposition from Section 4
of Chen, Deng, and Stechmann, *Superfloe Parameterization with Physics Constraints for Uncertainty
Quantification of Sea Ice Floes* (`arXiv:2105.13569`).

## Main declarations

* `Papers.arxiv_2105_13569.excessKurtosis_gaussianReal_eq_zero`: every non-degenerate Gaussian
  law has zero `ProbabilityTheory.excessKurtosis`.
* `Papers.arxiv_2105_13569.excessKurtosis_mul_indep_centered`,
  `Papers.arxiv_2105_13569.excessKurtosis_mul_indep_mesokurtic_eq`,
  `Papers.arxiv_2105_13569.excessKurtosis_mul_indep_mesokurtic_pos`,
  `Papers.arxiv_2105_13569.excessKurtosis_momentum_product_gaussian_pos`,
  `Papers.arxiv_2105_13569.exists_product_gaussian_leptokurtic_witness`,
  `Papers.arxiv_2105_13569.exists_angMomentum_product_gaussian_leptokurtic_witness`: analytical
  explanation of Section 4.2(a) (lines 573–574, Figure 5): when a centered Gaussian velocity/spin
  $V \sim \mathcal{N}(0, v)$ ($v > 0$) is multiplied by an independent positive-variance
  mass/inertia $M \in L^4$, the resulting linear/angular momentum $P = M V$ has strictly positive
  excess kurtosis $\gamma_2(M V) = 3\,\frac{\mathrm{Var}(M^2)}{(\mathbb{E}[M^2])^2} > 0$,
  instantiated on symmetric two-point physical floe mass and moment-of-inertia distributions paired
  with $\mathcal{N}(0, 1)$.
* `Papers.arxiv_2105_13569.sampleExcessKurtosis_prod_centered_eq`,
  `Papers.arxiv_2105_13569.sampleExcessKurtosis_prod_mesokurtic_pos`,
  `Papers.arxiv_2105_13569.exists_mesokurtic_vel_leptokurtic_momentum_sample`: finite-sample
  empirical product excess kurtosis theorems on `ProbabilityTheory.sampleExcessKurtosis`, with a
  concrete witness on Table 1/2 floe masses exhibiting zero velocity excess kurtosis and strictly
  positive momentum excess kurtosis.
* `Papers.arxiv_2105_13569.sampleVariance_add_eq`,
  `Papers.arxiv_2105_13569.sampleVariance_lt_add_of_cov_nonneg`,
  `Papers.arxiv_2105_13569.sampleStdDev_lt_add_of_cov_nonneg`,
  `Papers.arxiv_2105_13569.ensembleSpreadBand_lt_add`,
  `Papers.arxiv_2105_13569.bareTruncation_momentum_bias_eq`,
  `Papers.arxiv_2105_13569.bareTruncation_angMomentum_bias_eq`,
  `Papers.arxiv_2105_13569.superfloe_initial_ensemble_momentum_exact`,
  `Papers.arxiv_2105_13569.ensemble_totalLinearMomentum_coord_decomp`,
  `Papers.arxiv_2105_13569.totalLinearMomentum_stepFloeStateEuler_ensemble_coord`,
  `Papers.arxiv_2105_13569.oneStep_bareTruncation_spread_lt_of_subgrid_forcing`,
  `Papers.arxiv_2105_13569.exists_bareTruncation_spread_underestimate_witness`: Section 4.1
  short-term ensemble forecast spread decomposition (lines 531–549, Figure 4), one-step
  Euler–Maruyama momentum spread decomposition under symmetric collisions, and concrete two-floe
  ensemble witness quantifying how bare truncation omits subgrid momentum means and strictly
  underestimates 1σ/2σ ensemble spread when large- and small-floe momenta are uncorrelated or
  positively correlated, whereas physics-constrained superfloes match initial momentum identically.
* `Papers.arxiv_2105_13569.norm_subgridContactForce_le`,
  `Papers.arxiv_2105_13569.abs_subgridContactTorque_le`,
  `Papers.arxiv_2105_13569.bareTruncation_subgridContactForce_zero`,
  `Papers.arxiv_2105_13569.exists_physical_subgridContactForce_nonzero_witness`,
  `Papers.arxiv_2105_13569.section4_experiment_counts`: Section 4.2(b) (Eq. (4.1),
  lines 580–601) subgrid contact force/torque bounds, zero-force degeneracy of bare truncation
  contrasted with nonzero subgrid contact force and torque on `sampleTwoFloeGeom` at
  `sampleCollidingState`, and Section 4 parameter counts (`L = 18, 200`).

## Source correspondence

In `superfloe_arXiv.tex`:
* Section 4 preamble (line 526): experiment setup (`L = 18, 200`, `50 km × 50 km`,
  26 ocean modes).
* Section 4.1 (lines 531–549, Figure 5): short-term ensemble forecast momentum mean
  and 1σ/2σ spread comparison across full, superfloe, and bare-truncation models.
* Section 4.2(a) (lines 556–574, Figure 6): Gaussian velocity/spin statistics vs.
  non-Gaussian fat-tailed linear/angular momentum statistics.
* Section 4.2(b) (Eq. (4.1), lines 580–601, Figure 7): subgrid contact force
  $\mathbf{f}_c^k$ and torque $f_\omega^k$ acting on large-scale floes.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_13569

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### 1. Short-Term Ensemble Spread & Bare-Truncation Bias (Section 4.1) -/

/-- Exact coordinatewise decomposition of total linear momentum across an ensemble `ens` over a
disjoint split `sLarge ⊔ sSub` into resolved large-floe momentum plus subgrid momentum. -/
theorem ensemble_totalLinearMomentum_coord_decomp {κ ι : Type*} {sLarge sSub : Finset ι}
    (hdisj : Disjoint sLarge sSub) (geom : ι → CylindricalFloe) (ens : κ → ι → FloeState)
    (coord : Fin 2) (m : κ) :
    totalLinearMomentum (sLarge.disjUnion sSub hdisj) geom (ens m) coord =
      totalLinearMomentum sLarge geom (ens m) coord +
        totalLinearMomentum sSub geom (ens m) coord := by
  rw [totalLinearMomentum_disjUnion hdisj geom (ens m), PiLp.add_apply]

section ShortTermEnsembleSpread

variable {κ : Type*} [Fintype κ]

/-- Exact finite-sample variance decomposition for a sum of two ensemble observables:
$\mathrm{Var}_n(x + y) = \mathrm{Var}_n(x) + \mathrm{Var}_n(y) + 2\,\mathrm{Cov}_n(x, y)$. -/
theorem sampleVariance_add_eq (x y : κ → ℝ) :
    sampleVariance (fun m ↦ x m + y m) =
      sampleVariance x + sampleVariance y + 2 * sampleCovariance x y := by
  have hadd : (fun m ↦ x m + y m) = fun m ↦ x m - (-y) m := funext fun m ↦ by simp
  rw [hadd, sampleVariance_sub_eq, sampleVariance_neg, sampleCovariance_neg_right]
  ring

/-- When `0 < sampleVariance y` and `0 ≤ sampleCovariance x y`, omitting the subgrid component `y`
strictly underestimates the ensemble variance (`sampleVariance x < sampleVariance (x + y)`). -/
theorem sampleVariance_lt_add_of_cov_nonneg {x y : κ → ℝ} (hy : 0 < sampleVariance y)
    (hcov : 0 ≤ sampleCovariance x y) :
    sampleVariance x < sampleVariance (fun m ↦ x m + y m) := by
  rw [sampleVariance_add_eq]; linarith

/-- Strict standard-deviation underestimation `sampleStdDev x < sampleStdDev (x + y)` when the
omitted subgrid component `y` has positive ensemble variance and nonnegative covariance with `x`. -/
theorem sampleStdDev_lt_add_of_cov_nonneg {x y : κ → ℝ} (hy : 0 < sampleVariance y)
    (hcov : 0 ≤ sampleCovariance x y) :
    sampleStdDev x < sampleStdDev (fun m ↦ x m + y m) := by
  rw [sampleStdDev_def, sampleStdDev_def]
  exact Real.sqrt_lt_sqrt (sampleVariance_nonneg x) (sampleVariance_lt_add_of_cov_nonneg hy hcov)

/-- Ensemble confidence half-widths `k * sampleStdDev x` (`0 < k`) strictly expand when including
a positively varying, nonnegatively correlated subgrid component. -/
theorem ensembleSpreadBand_lt_add {x y : κ → ℝ} {k : ℝ} (hk : 0 < k) (hy : 0 < sampleVariance y)
    (hcov : 0 ≤ sampleCovariance x y) :
    k * sampleStdDev x < k * sampleStdDev (fun m ↦ x m + y m) :=
  mul_lt_mul_of_pos_left (sampleStdDev_lt_add_of_cov_nonneg hy hcov) hk

/-- **Bare-truncation ensemble mean momentum bias**: across any ensemble `ens`, the
difference between the full-system ensemble-mean momentum and the bare-truncation ensemble-mean
momentum (retaining only `sLarge`) equals the ensemble-mean momentum of the omitted small floes
`sSub`. -/
theorem bareTruncation_momentum_bias_eq {ι : Type*} {sLarge sSub : Finset ι}
    (hdisj : Disjoint sLarge sSub) (geom : ι → CylindricalFloe) (ens : κ → ι → FloeState)
    (coord : Fin 2) :
    sampleMean (fun m ↦ totalLinearMomentum (sLarge.disjUnion sSub hdisj) geom (ens m) coord) -
        sampleMean (fun m ↦ totalLinearMomentum sLarge geom (ens m) coord) =
      sampleMean (fun m ↦ totalLinearMomentum sSub geom (ens m) coord) := by
  simp only [ensemble_totalLinearMomentum_coord_decomp hdisj, sampleMean_apply,
    Finset.sum_add_distrib, add_div]; ring

/-- **Bare-truncation ensemble mean spin angular momentum bias**: across any ensemble `ens`, the
difference between the full-system ensemble-mean spin angular momentum and the bare-truncation
ensemble-mean spin angular momentum (retaining only `sLarge`) equals the ensemble-mean spin
angular momentum of the omitted small floes `sSub`. -/
theorem bareTruncation_angMomentum_bias_eq {ι : Type*} {sLarge sSub : Finset ι}
    (hdisj : Disjoint sLarge sSub) (geom : ι → CylindricalFloe) (ens : κ → ι → FloeState) :
    sampleMean (fun m ↦ totalSpinAngularMomentum (sLarge.disjUnion sSub hdisj) geom (ens m)) -
        sampleMean (fun m ↦ totalSpinAngularMomentum sLarge geom (ens m)) =
      sampleMean (fun m ↦ totalSpinAngularMomentum sSub geom (ens m)) := by
  simp only [totalSpinAngularMomentum_disjUnion hdisj, sampleMean_apply, Finset.sum_add_distrib,
    add_div]; ring

/-- **Exact initial ensemble momentum matching under superfloe parameterization**: when every
ensemble member starts at a common full state `st₀` and its superfloe reduction
`(sRed, geomRed, stRed₀)` satisfies `HasSuperfloePhysicsConstraints`, both the ensemble mean and
ensemble variance (zero initial spread) of total linear and spin angular momentum match the full
system identically. -/
theorem superfloe_initial_ensemble_momentum_exact {ι ι' : Type*} {sFull : Finset ι}
    {geomFull : ι → CylindricalFloe} {st₀ : ι → FloeState} {sRed : Finset ι'}
    {geomRed : ι' → CylindricalFloe} {stRed₀ : ι' → FloeState}
    (hcons : HasSuperfloePhysicsConstraints sFull geomFull st₀ sRed geomRed stRed₀)
    (coord : Fin 2) :
    sampleMean (fun _ : κ ↦ totalLinearMomentum sRed geomRed stRed₀ coord) =
      sampleMean (fun _ : κ ↦ totalLinearMomentum sFull geomFull st₀ coord) ∧
    sampleVariance (fun _ : κ ↦ totalLinearMomentum sRed geomRed stRed₀ coord) = 0 ∧
    sampleMean (fun _ : κ ↦ totalSpinAngularMomentum sRed geomRed stRed₀) =
      sampleMean (fun _ : κ ↦ totalSpinAngularMomentum sFull geomFull st₀) ∧
    sampleVariance (fun _ : κ ↦ totalSpinAngularMomentum sRed geomRed stRed₀) = 0 := by
  rw [hasSuperfloePhysicsConstraints_iff] at hcons
  rw [hcons.2.2.1, hcons.2.2.2]; exact ⟨rfl, sampleVariance_const _, rfl, sampleVariance_const _⟩

/-- **One-step Euler–Maruyama ensemble momentum decomposition**: starting from a common physical
state `st₀` over `sLarge ⊔ sSub` with symmetric contact parameters `p l j = p j l`, advancing one
Euler–Maruyama step `dt` under ensemble ocean velocities `uO m` and stochastic velocity increments
`noiseVel m` cancels all pairwise contact forces instantaneously and splits the total linear
momentum coordinate `coord` into the deterministic initial momentum plus the resolved large-floe
forcing increment and the subgrid forcing increment. -/
theorem totalLinearMomentum_stepFloeStateEuler_ensemble_coord {κ ι : Type*}
    {p : ι → ι → FloeContactParams} (hsym : ∀ l j, p l j = p j l)
    {sLarge sSub : Finset ι} (hdisj : Disjoint sLarge sSub)
    (geom : ι → CylindricalFloe)
    (hphys : ∀ l ∈ sLarge.disjUnion sSub hdisj, IsPhysicalFloe (geom l))
    (st₀ : ι → FloeState) (d₀ ρo dt : ℝ)
    (uO : κ → ι → EuclideanSpace ℝ (Fin 2)) (vortZ : κ → ι → ℝ)
    (noiseVel : κ → ι → EuclideanSpace ℝ (Fin 2)) (noiseAngVel : κ → ι → ℝ)
    (coord : Fin 2) (m : κ) :
    totalLinearMomentum (sLarge.disjUnion sSub hdisj) geom
        (fun l ↦ stepFloeStateEuler (geom l) (st₀ l)
          (totalContactForce p (sLarge.disjUnion sSub hdisj) geom st₀ l)
          (totalContactTorque p (sLarge.disjUnion sSub hdisj) geom st₀ l)
          d₀ ρo (uO m l) (vortZ m l) dt (noiseVel m l) (noiseAngVel m l)) coord =
      totalLinearMomentum (sLarge.disjUnion sSub hdisj) geom st₀ coord +
        (dt * ∑ l ∈ sLarge,
            oceanDragForce d₀ ρo (geom l).radius (uO m l) (st₀ l).vel coord +
          ∑ l ∈ sLarge, noiseVel m l coord) +
        (dt * ∑ j ∈ sSub,
            oceanDragForce d₀ ρo (geom j).radius (uO m j) (st₀ j).vel coord +
          ∑ j ∈ sSub, noiseVel m j coord) := by
  let sFull := sLarge.disjUnion sSub hdisj
  have hterm :
      ∀ l ∈ sFull,
        (geom l).mass • (stepFloeStateEuler (geom l) (st₀ l)
          (totalContactForce p sFull geom st₀ l)
          (totalContactTorque p sFull geom st₀ l)
          d₀ ρo (uO m l) (vortZ m l) dt (noiseVel m l) (noiseAngVel m l)).vel =
        (geom l).mass • (st₀ l).vel +
          dt • totalContactForce p sFull geom st₀ l +
          dt • oceanDragForce d₀ ρo (geom l).radius (uO m l) (st₀ l).vel +
          noiseVel m l := fun l hl ↦ by
    have hm : (geom l).mass ≠ 0 := (@CylindricalFloe.mass_pos (geom l) (hphys l hl)).ne'
    rw [stepFloeStateEuler_def]; dsimp only
    rw [smul_add, smul_add, smul_smul, mul_div_cancel₀ dt hm, smul_add,
      smul_smul, mul_inv_cancel₀ hm, one_smul]
    abel
  have hsumVec :
      totalLinearMomentum sFull geom
          (fun l ↦ stepFloeStateEuler (geom l) (st₀ l)
            (totalContactForce p sFull geom st₀ l)
            (totalContactTorque p sFull geom st₀ l)
            d₀ ρo (uO m l) (vortZ m l) dt (noiseVel m l) (noiseAngVel m l)) =
        totalLinearMomentum sFull geom st₀ +
          dt • ∑ l ∈ sFull, oceanDragForce d₀ ρo (geom l).radius (uO m l) (st₀ l).vel +
          ∑ l ∈ sFull, noiseVel m l := by
    rw [totalLinearMomentum_def, totalLinearMomentum_def, Finset.sum_congr rfl hterm,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.smul_sum, sum_totalContactForce_eq_zero hsym sFull geom st₀, smul_zero, add_zero,
      ← Finset.smul_sum]
  have hPiSum : ∀ (f : ι → EuclideanSpace ℝ (Fin 2)),
      (∑ l ∈ sFull, f l) coord = ∑ l ∈ sFull, f l coord := by
    intro f
    classical
    induction sFull using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
  have hcoord :
      totalLinearMomentum sFull geom
          (fun l ↦ stepFloeStateEuler (geom l) (st₀ l)
            (totalContactForce p sFull geom st₀ l)
            (totalContactTorque p sFull geom st₀ l)
            d₀ ρo (uO m l) (vortZ m l) dt (noiseVel m l) (noiseAngVel m l)) coord =
        totalLinearMomentum sFull geom st₀ coord +
          dt * ∑ l ∈ sFull, oceanDragForce d₀ ρo (geom l).radius (uO m l) (st₀ l).vel coord +
          ∑ l ∈ sFull, noiseVel m l coord := by
    rw [hsumVec, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hPiSum, hPiSum]
  have hdragSplit :
      ∑ l ∈ sFull, oceanDragForce d₀ ρo (geom l).radius (uO m l) (st₀ l).vel coord =
        (∑ l ∈ sLarge, oceanDragForce d₀ ρo (geom l).radius (uO m l) (st₀ l).vel coord) +
        (∑ j ∈ sSub, oceanDragForce d₀ ρo (geom j).radius (uO m j) (st₀ j).vel coord) :=
    Finset.sum_disjUnion hdisj
  have hnoiseSplit :
      ∑ l ∈ sFull, noiseVel m l coord =
        (∑ l ∈ sLarge, noiseVel m l coord) + (∑ j ∈ sSub, noiseVel m j coord) :=
    Finset.sum_disjUnion hdisj
  rw [hcoord, hdragSplit, hnoiseSplit]; ring

/-- **One-step Euler–Maruyama bare-truncation spread underestimation**: when the resolved
large-floe forcing increment and the omitted subgrid forcing increment have nonnegative ensemble
covariance and the subgrid forcing increment has strictly positive variance, bare truncation
(dropping `sSub`) strictly underestimates both the $1\sigma$ and $2\sigma$ momentum spread after
one Euler–Maruyama step from a common physical state `st₀`. -/
theorem oneStep_bareTruncation_spread_lt_of_subgrid_forcing {ι : Type*}
    {p : ι → ι → FloeContactParams} (hsym : ∀ l j, p l j = p j l)
    {sLarge sSub : Finset ι} (hdisj : Disjoint sLarge sSub)
    (geom : ι → CylindricalFloe)
    (hphys : ∀ l ∈ sLarge.disjUnion sSub hdisj, IsPhysicalFloe (geom l))
    (st₀ : ι → FloeState) (d₀ ρo dt : ℝ)
    (uO : κ → ι → EuclideanSpace ℝ (Fin 2)) (vortZ : κ → ι → ℝ)
    (noiseVel : κ → ι → EuclideanSpace ℝ (Fin 2)) (noiseAngVel : κ → ι → ℝ)
    (coord : Fin 2)
    (hsubVar : 0 < sampleVariance fun m ↦
      dt * ∑ j ∈ sSub, oceanDragForce d₀ ρo (geom j).radius (uO m j) (st₀ j).vel coord +
        ∑ j ∈ sSub, noiseVel m j coord)
    (hcov : 0 ≤ sampleCovariance
      (fun m ↦ dt * ∑ l ∈ sLarge,
        oceanDragForce d₀ ρo (geom l).radius (uO m l) (st₀ l).vel coord +
        ∑ l ∈ sLarge, noiseVel m l coord)
      (fun m ↦ dt * ∑ j ∈ sSub,
        oceanDragForce d₀ ρo (geom j).radius (uO m j) (st₀ j).vel coord +
        ∑ j ∈ sSub, noiseVel m j coord)) :
    let xLarge : κ → ℝ := fun m ↦
      dt * ∑ l ∈ sLarge, oceanDragForce d₀ ρo (geom l).radius (uO m l) (st₀ l).vel coord +
        ∑ l ∈ sLarge, noiseVel m l coord
    let pFullNext : κ → ℝ := fun m ↦
      totalLinearMomentum (sLarge.disjUnion sSub hdisj) geom
        (fun l ↦ stepFloeStateEuler (geom l) (st₀ l)
          (totalContactForce p (sLarge.disjUnion sSub hdisj) geom st₀ l)
          (totalContactTorque p (sLarge.disjUnion sSub hdisj) geom st₀ l)
          d₀ ρo (uO m l) (vortZ m l) dt (noiseVel m l) (noiseAngVel m l)) coord
    sampleStdDev xLarge < sampleStdDev pFullNext ∧
      2 * sampleStdDev xLarge < 2 * sampleStdDev pFullNext := by
  intro xLarge pFullNext
  have hp : pFullNext = fun m ↦ (xLarge m +
      (dt * ∑ j ∈ sSub, oceanDragForce d₀ ρo (geom j).radius (uO m j) (st₀ j).vel coord +
        ∑ j ∈ sSub, noiseVel m j coord)) +
      totalLinearMomentum (sLarge.disjUnion sSub hdisj) geom st₀ coord := funext fun m ↦ by
    dsimp [pFullNext, xLarge]
    rw [totalLinearMomentum_stepFloeStateEuler_ensemble_coord hsym hdisj geom hphys st₀ d₀ ρo dt
      uO vortZ noiseVel noiseAngVel coord m]
    ring
  have h1 : sampleStdDev xLarge < sampleStdDev pFullNext := by
    rw [hp, sampleStdDev_add_const]
    exact sampleStdDev_lt_add_of_cov_nonneg hsubVar hcov
  exact ⟨h1, mul_lt_mul_of_pos_left h1 (by norm_num)⟩

end ShortTermEnsembleSpread

/-- Concrete physical two-floe ensemble witness on `sampleTwoFloeGeom` (`0` large floe, `1` small
floe) demonstrating strict bare-truncation mean momentum bias, strictly positive subgrid momentum
variance, nonnegative large–subgrid momentum covariance, and strict $1\sigma$ and $2\sigma$ spread
underestimation when omitting the subgrid floe `{1}`. -/
theorem exists_bareTruncation_spread_underestimate_witness :
    ∃ ens : Fin 2 → Fin 2 → FloeState,
      sampleMean (fun m ↦ totalLinearMomentum ({0, 1} : Finset (Fin 2))
          sampleTwoFloeGeom (ens m) 0) -
        sampleMean (fun m ↦ totalLinearMomentum ({0} : Finset (Fin 2))
          sampleTwoFloeGeom (ens m) 0) ≠ 0 ∧
      0 < sampleVariance (fun m ↦ totalLinearMomentum ({1} : Finset (Fin 2))
        sampleTwoFloeGeom (ens m) 0) ∧
      0 ≤ sampleCovariance
        (fun m ↦ totalLinearMomentum ({0} : Finset (Fin 2)) sampleTwoFloeGeom (ens m) 0)
        (fun m ↦ totalLinearMomentum ({1} : Finset (Fin 2)) sampleTwoFloeGeom (ens m) 0) ∧
      sampleStdDev (fun m ↦ totalLinearMomentum ({0} : Finset (Fin 2))
          sampleTwoFloeGeom (ens m) 0) <
        sampleStdDev (fun m ↦ totalLinearMomentum ({0, 1} : Finset (Fin 2))
          sampleTwoFloeGeom (ens m) 0) ∧
      2 * sampleStdDev (fun m ↦ totalLinearMomentum ({0} : Finset (Fin 2))
          sampleTwoFloeGeom (ens m) 0) <
        2 * sampleStdDev (fun m ↦ totalLinearMomentum ({0, 1} : Finset (Fin 2))
          sampleTwoFloeGeom (ens m) 0) := by
  let ens : Fin 2 → Fin 2 → FloeState := fun m j ↦ match m, j with
    | 0, 0 => ⟨!₂[0, 0], 0, !₂[0, 0], 0⟩ | 0, 1 => ⟨!₂[10000, 0], 0, !₂[1 / 10, 0], 0⟩
    | 1, 0 => ⟨!₂[0, 0], 0, !₂[1 / 10, 0], 0⟩ | 1, 1 => ⟨!₂[10000, 0], 0, !₂[3 / 10, 0], 0⟩
  have hdisj : Disjoint ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) := by decide
  have hunion : ({0} : Finset (Fin 2)).disjUnion ({1} : Finset (Fin 2)) hdisj = {0, 1} := by
    ext i; simp
  have hdecomp : (fun m ↦ totalLinearMomentum ({0, 1} : Finset (Fin 2))
      sampleTwoFloeGeom (ens m) 0) =
      fun m ↦ totalLinearMomentum ({0} : Finset (Fin 2)) sampleTwoFloeGeom (ens m) 0 +
        totalLinearMomentum ({1} : Finset (Fin 2)) sampleTwoFloeGeom (ens m) 0 := funext fun m ↦ by
    rw [← hunion]; exact ensemble_totalLinearMomentum_coord_decomp hdisj sampleTwoFloeGeom ens 0 m
  have hm1 : 0 < (sampleTwoFloeGeom 1).mass :=
    @CylindricalFloe.mass_pos _ (isPhysicalFloe_sampleTwoFloeGeom 1)
  have hsub0 : totalLinearMomentum ({1} : Finset (Fin 2)) sampleTwoFloeGeom (ens 0) 0 =
      (sampleTwoFloeGeom 1).mass * (1 / 10) := by
    simp [totalLinearMomentum_singleton, PiLp.smul_apply, smul_eq_mul, ens]
  have hsub1 : totalLinearMomentum ({1} : Finset (Fin 2)) sampleTwoFloeGeom (ens 1) 0 =
      (sampleTwoFloeGeom 1).mass * (3 / 10) := by
    simp [totalLinearMomentum_singleton, PiLp.smul_apply, smul_eq_mul, ens]
  have hlg0 : totalLinearMomentum ({0} : Finset (Fin 2)) sampleTwoFloeGeom (ens 0) 0 = 0 := by
    simp [totalLinearMomentum_singleton, PiLp.smul_apply, smul_eq_mul, ens]
  have hlg1 : totalLinearMomentum ({0} : Finset (Fin 2)) sampleTwoFloeGeom (ens 1) 0 =
      (sampleTwoFloeGeom 0).mass * (1 / 10) := by
    simp [totalLinearMomentum_singleton, PiLp.smul_apply, smul_eq_mul, ens]
  have hbias : sampleMean (fun m ↦ totalLinearMomentum ({0, 1} : Finset (Fin 2))
      sampleTwoFloeGeom (ens m) 0) - sampleMean (fun m ↦ totalLinearMomentum
      ({0} : Finset (Fin 2)) sampleTwoFloeGeom (ens m) 0) ≠ 0 := by
    rw [← hunion, bareTruncation_momentum_bias_eq hdisj, sampleMean_apply, Fin.sum_univ_two,
      Fintype.card_fin, hsub0, hsub1]; positivity
  have hvar : 0 < sampleVariance (fun m ↦ totalLinearMomentum ({1} : Finset (Fin 2))
      sampleTwoFloeGeom (ens m) 0) := by
    rw [sampleVariance_pos_iff]; refine ⟨0, 1, ?_⟩; rw [hsub0, hsub1]
    intro h; have h13 : (1 / 10 : ℝ) = 3 / 10 := mul_left_cancel₀ hm1.ne' h; norm_num at h13
  have hcov : 0 ≤ sampleCovariance
      (fun m ↦ totalLinearMomentum ({0} : Finset (Fin 2)) sampleTwoFloeGeom (ens m) 0)
      (fun m ↦ totalLinearMomentum ({1} : Finset (Fin 2)) sampleTwoFloeGeom (ens m) 0) := by
    have hm0 : 0 < (sampleTwoFloeGeom 0).mass :=
      @CylindricalFloe.mass_pos _ (isPhysicalFloe_sampleTwoFloeGeom 0)
    set m0 := (sampleTwoFloeGeom 0).mass; set m1 := (sampleTwoFloeGeom 1).mass
    have hml : sampleMean (fun m ↦ totalLinearMomentum ({0} : Finset (Fin 2))
        sampleTwoFloeGeom (ens m) 0) = m0 * (1 / 20) := by
      rw [sampleMean_apply, Fin.sum_univ_two, Fintype.card_fin, hlg0, hlg1]; ring
    have hms : sampleMean (fun m ↦ totalLinearMomentum ({1} : Finset (Fin 2))
        sampleTwoFloeGeom (ens m) 0) = m1 * (1 / 5) := by
      rw [sampleMean_apply, Fin.sum_univ_two, Fintype.card_fin, hsub0, hsub1]; ring
    rw [sampleCovariance_def, Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat, hlg0, hlg1,
      hsub0, hsub1, hml, hms]
    have hEq : ((0 - m0 * (1 / 20)) * (m1 * (1 / 10) - m1 * (1 / 5)) +
        (m0 * (1 / 10) - m0 * (1 / 20)) * (m1 * (3 / 10) - m1 * (1 / 5))) / (2 : ℝ) =
        m0 * m1 / 200 := by ring
    rw [hEq]; positivity
  have h1s : sampleStdDev (fun m ↦ totalLinearMomentum ({0} : Finset (Fin 2))
      sampleTwoFloeGeom (ens m) 0) < sampleStdDev (fun m ↦ totalLinearMomentum
      ({0, 1} : Finset (Fin 2)) sampleTwoFloeGeom (ens m) 0) := by
    rw [hdecomp]; exact sampleStdDev_lt_add_of_cov_nonneg hvar hcov
  exact ⟨ens, hbias, hvar, hcov, h1s, mul_lt_mul_of_pos_left h1s (by norm_num)⟩

/-! ### 2. Long-Range Non-Gaussian Momentum Excess Kurtosis (Section 4.2(a)) -/

/-- Every non-degenerate real Gaussian distribution $\mathcal{N}(m, v)$ ($v \ne 0$) is mesokurtic:
`ProbabilityTheory.excessKurtosis id (gaussianReal m v) = 0`. -/
theorem excessKurtosis_gaussianReal_eq_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    excessKurtosis id (gaussianReal m v) = 0 :=
  ProbabilityTheory.excessKurtosis_id_gaussianReal m hv

private lemma memLp_sq_of_memLp_four {Ω : Type*} {_ : MeasurableSpace Ω} {μ : Measure Ω}
    {M : Ω → ℝ} (hM4 : MemLp M 4 μ) : MemLp (fun ω ↦ M ω ^ 2) 2 μ := by
  have hnorm : MemLp (fun ω ↦ ‖M ω‖ ^ (2 : ℝ≥0∞).toReal) (4 / 2) μ := hM4.norm_rpow_div 2
  rw [show (4 : ℝ≥0∞) / 2 = 2 from by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_div_cancel_right two_ne_zero
        ENNReal.ofNat_ne_top],
    show (2 : ℝ≥0∞).toReal = 2 by norm_num] at hnorm
  refine hnorm.congr_norm ((hM4.aestronglyMeasurable.pow 2).congr (Filter.Eventually.of_forall
    fun _ ↦ rfl)) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.rpow_two, norm_pow, norm_norm, ← norm_pow]

/-- **Product excess kurtosis formula for independent random variables**: if $M$ and $V$ are
independent in $L^4(\mu)$ with $\mathbb{E}[M^2] > 0$, $\mathbb{E}[V] = 0$, and
$\mathrm{Var}(V) > 0$, then the product $P = M V$ (linear momentum $m v$ or spin angular momentum
$I \omega$) has mean $0$, positive variance $\mathbb{E}[M^2]\,\mathrm{Var}(V) > 0$, and excess
kurtosis $\gamma_2(M V) + 3 = \frac{\mathbb{E}[M^4]}{(\mathbb{E}[M^2])^2}\,(\gamma_2(V) + 3)$. -/
theorem excessKurtosis_mul_indep_centered {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {M V : Ω → ℝ} (hindep : M ⟂ᵢ[μ] V)
    (hM4 : MemLp M 4 μ) (hV4 : MemLp V 4 μ) (hVmean : μ[V] = 0)
    (hM2_pos : 0 < μ[fun ω ↦ M ω ^ 2]) (hVvar_pos : 0 < variance V μ) :
    μ[fun ω ↦ M ω * V ω] = 0 ∧
      variance (fun ω ↦ M ω * V ω) μ = μ[fun ω ↦ M ω ^ 2] * variance V μ ∧
      0 < variance (fun ω ↦ M ω * V ω) μ ∧
      excessKurtosis (fun ω ↦ M ω * V ω) μ + 3 =
        (μ[fun ω ↦ M ω ^ 4] / (μ[fun ω ↦ M ω ^ 2]) ^ 2) * (excessKurtosis V μ + 3) := by
  have hMm := hM4.aestronglyMeasurable; have hVm := hV4.aestronglyMeasurable
  have hmean : μ[fun ω ↦ M ω * V ω] = 0 := by
    rw [hindep.integral_fun_mul_eq_mul_integral hMm hVm, hVmean, mul_zero]
  have hVvar_eq : variance V μ = μ[fun ω ↦ V ω ^ 2] :=
    variance_of_integral_eq_zero hVm.aemeasurable hVmean
  have hvar : variance (fun ω ↦ M ω * V ω) μ = μ[fun ω ↦ M ω ^ 2] * variance V μ := by
    rw [variance_of_integral_eq_zero (X := fun ω ↦ M ω * V ω)
      (hMm.aemeasurable.mul hVm.aemeasurable) hmean]
    have hsq : (fun ω ↦ (M ω * V ω) ^ 2) = fun ω ↦ M ω ^ 2 * V ω ^ 2 := funext fun _ ↦ mul_pow _ _ 2
    have hind2 : (fun ω ↦ M ω ^ 2) ⟂ᵢ[μ] (fun ω ↦ V ω ^ 2) :=
      hindep.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    rw [hsq, hind2.integral_fun_mul_eq_mul_integral (hMm.pow 2) (hVm.pow 2), hVvar_eq]
  have hvar_pos : 0 < variance (fun ω ↦ M ω * V ω) μ := by
    rw [hvar]; exact mul_pos hM2_pos hVvar_pos
  have hcm4_V : centralMoment V 4 μ = ∫ ω, V ω ^ 4 ∂μ := by
    simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, hVmean, sub_zero]
  have hcm4_MV : centralMoment (fun ω ↦ M ω * V ω) 4 μ =
      (∫ ω, M ω ^ 4 ∂μ) * centralMoment V 4 μ := by
    rw [hcm4_V]; simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, hmean, sub_zero]
    have h4 : (fun ω ↦ (M ω * V ω) ^ 4) = fun ω ↦ M ω ^ 4 * V ω ^ 4 := funext fun _ ↦ mul_pow _ _ 4
    have hind4 : (fun ω ↦ M ω ^ 4) ⟂ᵢ[μ] (fun ω ↦ V ω ^ 4) :=
      hindep.comp (measurable_id.pow_const 4) (measurable_id.pow_const 4)
    exact (congrArg (integral μ) h4).trans
      (hind4.integral_fun_mul_eq_mul_integral (hMm.pow 4) (hVm.pow 4))
  refine ⟨hmean, hvar, hvar_pos, ?_⟩
  rw [ProbabilityTheory.excessKurtosis_def, ProbabilityTheory.excessKurtosis_def,
    ProbabilityTheory.pearsonKurtosis_def, ProbabilityTheory.pearsonKurtosis_def,
    sub_add_cancel, sub_add_cancel, hcm4_MV, hvar, mul_pow, mul_div_mul_comm]

/-- **Gaussian-velocity momentum kurtosis identity**: when $V$ has zero-mean mesokurtic law
(`excessKurtosis V μ = 0`, e.g. a non-degenerate Gaussian) and is independent of $M \in L^4(\mu)$
with $\mathbb{E}[M^2] > 0$, the excess kurtosis of $P = M V$ equals
$3\,\mathrm{Var}(M^2) / (\mathbb{E}[M^2])^2$. -/
theorem excessKurtosis_mul_indep_mesokurtic_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M V : Ω → ℝ} (hindep : M ⟂ᵢ[μ] V)
    (hM4 : MemLp M 4 μ) (hV4 : MemLp V 4 μ) (hVmean : μ[V] = 0)
    (hVkurt : excessKurtosis V μ = 0) (hM2_pos : 0 < μ[fun ω ↦ M ω ^ 2]) :
    excessKurtosis (fun ω ↦ M ω * V ω) μ =
      3 * variance (fun ω ↦ M ω ^ 2) μ / (μ[fun ω ↦ M ω ^ 2]) ^ 2 := by
  have hVvar_pos : 0 < variance V μ := by
    refine lt_of_le_of_ne (variance_nonneg V μ) fun h0 ↦ ?_
    have hk : excessKurtosis V μ = -3 := by
      rw [ProbabilityTheory.excessKurtosis_def, ProbabilityTheory.pearsonKurtosis_def, ← h0]
      norm_num
    linarith [hVkurt, hk]
  have hprod := (excessKurtosis_mul_indep_centered hindep hM4 hV4 hVmean hM2_pos hVvar_pos).2.2.2
  rw [hVkurt, zero_add] at hprod
  have hvarM2 : variance (fun ω ↦ M ω ^ 2) μ =
      μ[fun ω ↦ M ω ^ 4] - (μ[fun ω ↦ M ω ^ 2]) ^ 2 := by
    have hv := variance_eq_sub (memLp_sq_of_memLp_four hM4)
    have h4 : (fun ω ↦ M ω ^ 2) ^ 2 = fun ω ↦ M ω ^ 4 := by ext ω; simp [Pi.pow_apply]; ring
    rwa [h4] at hv
  have hden : (μ[fun ω ↦ M ω ^ 2]) ^ 2 ≠ 0 := pow_ne_zero 2 hM2_pos.ne'
  rw [hvarM2]
  have halg : excessKurtosis (fun ω ↦ M ω * V ω) μ =
      (μ[fun ω ↦ M ω ^ 4] / (μ[fun ω ↦ M ω ^ 2]) ^ 2) * 3 - 3 := by linarith
  rw [halg]; field_simp [hden]

/-- **Strict fat-tailed amplification theorem**: whenever velocity $V$ is centered mesokurtic
(`excessKurtosis V μ = 0`, e.g. Gaussian) and mass/inertia $M \in L^4(\mu)$ is independent of $V$
with strictly positive variance in $M^2$ (non-constant floe sizes/masses), the momentum $P = M V$
is strictly leptokurtic (`0 < excessKurtosis (M * V) μ`). -/
theorem excessKurtosis_mul_indep_mesokurtic_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M V : Ω → ℝ} (hindep : M ⟂ᵢ[μ] V)
    (hM4 : MemLp M 4 μ) (hV4 : MemLp V 4 μ) (hVmean : μ[V] = 0)
    (hVkurt : excessKurtosis V μ = 0) (hM2_var_pos : 0 < variance (fun ω ↦ M ω ^ 2) μ) :
    0 < excessKurtosis (fun ω ↦ M ω * V ω) μ := by
  have hM2_pos : 0 < μ[fun ω ↦ M ω ^ 2] := by
    by_contra hle; push Not at hle
    have hint : Integrable (fun ω ↦ M ω ^ 2) μ := (memLp_sq_of_memLp_four hM4).integrable one_le_two
    have hnn : ∀ ω, 0 ≤ M ω ^ 2 := fun ω ↦ sq_nonneg _
    have hzero_int : μ[fun ω ↦ M ω ^ 2] = 0 := le_antisymm hle (integral_nonneg hnn)
    have hae0 : (fun ω ↦ M ω ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg hnn hint).mp hzero_int
    have hvar0 : variance (fun ω ↦ M ω ^ 2) μ = 0 := by rw [variance_congr hae0, variance_zero]
    linarith
  rw [excessKurtosis_mul_indep_mesokurtic_eq hindep hM4 hV4 hVmean hVkurt hM2_pos]; positivity

/-- Concrete product-measure instantiation on `Ω = ℝ × ℝ` under `μM.prod (gaussianReal 0 v)`:
for any mass distribution `μM` in $L^4$ with non-degenerate $m^2$ variance and any $v > 0$,
the momentum $(m, u) \mapsto m \cdot u$ has strictly positive excess kurtosis while velocity
$(m, u) \mapsto u$ is Gaussian with zero excess kurtosis. -/
theorem excessKurtosis_momentum_product_gaussian_pos {μM : Measure ℝ} [IsProbabilityMeasure μM]
    (hM4 : MemLp id 4 μM) (hM2_var : 0 < variance (fun m : ℝ ↦ m ^ 2) μM)
    {v : ℝ≥0} (hv : v ≠ 0) :
    excessKurtosis Prod.snd (μM.prod (gaussianReal 0 v)) = 0 ∧
      0 < excessKurtosis (fun p : ℝ × ℝ ↦ p.1 * p.2) (μM.prod (gaussianReal 0 v)) := by
  set P := μM.prod (gaussianReal 0 v)
  have hV_gauss : MemLp id 4 (gaussianReal 0 v) := memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top
  have hindep : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[P] Prod.snd :=
    indepFun_prod₀ hM4.aemeasurable hV_gauss.aemeasurable
  have hmap_snd : P.map Prod.snd = gaussianReal 0 v := measurePreserving_snd.map_eq
  have hVmean : P[Prod.snd] = 0 := by
    have hm := integral_map measurable_snd.aemeasurable (f := fun y : ℝ ↦ y)
      measurable_id.aestronglyMeasurable (μ := P)
    rw [hmap_snd, integral_id_gaussianReal] at hm; exact hm.symm
  have hVvar : variance Prod.snd P = (v : ℝ) := by
    rw [← variance_id_map measurable_snd.aemeasurable, hmap_snd, variance_id_gaussianReal]
  have hVcm4 : centralMoment Prod.snd 4 P = centralMoment id 4 (gaussianReal 0 v) := by
    simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, hVmean, sub_zero, id_eq,
      integral_id_gaussianReal]
    have hm := integral_map measurable_snd.aemeasurable (f := fun y : ℝ ↦ y ^ 4)
      (measurable_id.pow_const 4).aestronglyMeasurable (μ := P)
    rw [hmap_snd] at hm; exact hm.symm
  have hVkurt : excessKurtosis Prod.snd P = 0 := by
    rw [ProbabilityTheory.excessKurtosis_def, ProbabilityTheory.pearsonKurtosis_def,
      hVcm4, hVvar, ← variance_id_gaussianReal (μ := 0) (v := v),
      ← ProbabilityTheory.pearsonKurtosis_def, ← ProbabilityTheory.excessKurtosis_def,
      excessKurtosis_gaussianReal_eq_zero 0 hv]
  have hM2_var_P : 0 < variance (fun p : ℝ × ℝ ↦ p.1 ^ 2) P := by
    have heq : variance (fun p : ℝ × ℝ ↦ p.1 ^ 2) P = variance (fun m : ℝ ↦ m ^ 2) μM := by
      rw [show (fun p : ℝ × ℝ ↦ p.1 ^ 2) = (fun m : ℝ ↦ m ^ 2) ∘ Prod.fst from rfl,
        ← measurePreserving_fst (μ := μM) (ν := gaussianReal 0 v) |>.map_eq]
      exact (variance_map (measurable_id.pow_const 2).aemeasurable measurable_fst.aemeasurable).symm
    rwa [heq]
  exact ⟨hVkurt, excessKurtosis_mul_indep_mesokurtic_pos hindep (hM4.comp_fst (gaussianReal 0 v))
    (hV_gauss.comp_snd μM) hVmean hVkurt hM2_var_P⟩

private lemma sampleSmallFloe_mass_lt_sampleLargeFloe :
    sampleSmallFloe.mass < sampleLargeFloe.mass := by
  have hm0 : sampleLargeFloe.mass = (900 * Real.pi) * ((4220 : ℝ) ^ 2 * (254 / 100)) := by
    rw [sampleLargeFloe_def, CylindricalFloe.mass_mk, table2IceDensity_def]; ring
  have hm1 : sampleSmallFloe.mass = (900 * Real.pi) * ((1510 : ℝ) ^ 2 * (19 / 100)) := by
    rw [sampleSmallFloe_def, CylindricalFloe.mass_mk, table2IceDensity_def]; ring
  rw [hm0, hm1]
  have hc : (1510 : ℝ) ^ 2 * (19 / 100) < 4220 ^ 2 * (254 / 100) :=
    mul_lt_mul'' (by norm_num) (by norm_num) (by positivity) (by positivity)
  exact mul_lt_mul_of_pos_left hc (mul_pos (by norm_num) Real.pi_pos)

private lemma twoPoint_dirac_product_gaussian_leptokurtic {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let μM : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac b + (1 / 2 : ℝ≥0∞) • Measure.dirac a
    IsProbabilityMeasure μM ∧ MemLp id 4 μM ∧ 0 < variance (fun m : ℝ ↦ m ^ 2) μM ∧
      excessKurtosis Prod.snd (μM.prod (gaussianReal 0 1)) = 0 ∧
      0 < excessKurtosis (fun p : ℝ × ℝ ↦ p.1 * p.2) (μM.prod (gaussianReal 0 1)) := by
  let μM : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac b + (1 / 2 : ℝ≥0∞) • Measure.dirac a
  have hprob : IsProbabilityMeasure μM := ⟨by simp [μM, ENNReal.inv_two_add_inv_two]⟩
  have hne : (1 / 2 : ℝ≥0∞) ≠ ∞ := by simp
  have hM4 : MemLp id 4 μM := ((memLp_dirac (by simp)).smul_measure hne).add_measure
    ((memLp_dirac (by simp)).smul_measure hne)
  have hint : ∀ (g : ℝ → ℝ) (c : ℝ), Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac c) :=
    fun g c ↦ (integrable_dirac (by simp)).smul_measure hne
  have hinteg : ∀ g : ℝ → ℝ, ∫ x, g x ∂μM = (g b + g a) / 2 := fun g ↦ by
    rw [integral_add_measure (hint g b) (hint g a), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]; norm_num; ring
  have hmean : μM[fun m : ℝ ↦ m ^ 2] = (b ^ 2 + a ^ 2) / 2 := hinteg (fun m ↦ m ^ 2)
  have hvar_int : ∫ m : ℝ, (m ^ 2 - μM[fun x ↦ x ^ 2]) ^ 2 ∂μM =
      ((b ^ 2 - μM[fun x ↦ x ^ 2]) ^ 2 + (a ^ 2 - μM[fun x ↦ x ^ 2]) ^ 2) / 2 :=
    hinteg (fun m ↦ (m ^ 2 - μM[fun x ↦ x ^ 2]) ^ 2)
  have hvar_eq : variance (fun m : ℝ ↦ m ^ 2) μM = (b ^ 2 - a ^ 2) ^ 2 / 4 := by
    rw [variance_eq_integral (by fun_prop : AEMeasurable (fun m : ℝ ↦ m ^ 2) μM),
      hvar_int, hmean]; ring
  have hM2_var : 0 < variance (fun m : ℝ ↦ m ^ 2) μM := by
    have hsq : b ^ 2 - a ^ 2 ≠ 0 :=
      sub_ne_zero.mpr ((sq_lt_sq₀ ha.le (ha.trans hab).le).mpr hab).ne'
    rw [hvar_eq]; positivity
  have hprod := @excessKurtosis_momentum_product_gaussian_pos μM hprob hM4 hM2_var 1 one_ne_zero
  exact ⟨hprob, hM4, hM2_var, hprod.1, hprod.2⟩

/-- Concrete measure-theoretic instantiation of
`Papers.arxiv_2105_13569.excessKurtosis_momentum_product_gaussian_pos` on the symmetric two-point
physical floe mass measure
`μM = (1 / 2 : ℝ≥0∞) • Measure.dirac sampleLargeFloe.mass +
  (1 / 2 : ℝ≥0∞) • Measure.dirac sampleSmallFloe.mass`
paired with standard Gaussian velocity `gaussianReal 0 1`. -/
theorem exists_product_gaussian_leptokurtic_witness :
    ∃ μM : Measure ℝ,
      IsProbabilityMeasure μM ∧ MemLp id 4 μM ∧ 0 < variance (fun m : ℝ ↦ m ^ 2) μM ∧
      excessKurtosis Prod.snd (μM.prod (gaussianReal 0 1)) = 0 ∧
      0 < excessKurtosis (fun p : ℝ × ℝ ↦ p.1 * p.2) (μM.prod (gaussianReal 0 1)) :=
  ⟨_, twoPoint_dirac_product_gaussian_leptokurtic sampleSmallFloe.mass_pos
    sampleSmallFloe_mass_lt_sampleLargeFloe⟩

/-- Concrete measure-theoretic instantiation of
`Papers.arxiv_2105_13569.excessKurtosis_momentum_product_gaussian_pos` for **spin angular
momentum** $I \omega$ on the symmetric two-point physical floe moment-of-inertia distribution
`μI = (1 / 2 : ℝ≥0∞) • Measure.dirac sampleLargeFloe.momentOfInertia +
  (1 / 2 : ℝ≥0∞) • Measure.dirac sampleSmallFloe.momentOfInertia`
paired with centered Gaussian angular velocity `gaussianReal 0 1`. -/
theorem exists_angMomentum_product_gaussian_leptokurtic_witness :
    let μI : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac sampleLargeFloe.momentOfInertia +
        (1 / 2 : ℝ≥0∞) • Measure.dirac sampleSmallFloe.momentOfInertia
    IsProbabilityMeasure μI ∧ MemLp id 4 μI ∧ 0 < variance (fun I : ℝ ↦ I ^ 2) μI ∧
      excessKurtosis Prod.snd (μI.prod (gaussianReal 0 1)) = 0 ∧
      0 < excessKurtosis (fun p : ℝ × ℝ ↦ p.1 * p.2) (μI.prod (gaussianReal 0 1)) := by
  have hI_lt : sampleSmallFloe.momentOfInertia < sampleLargeFloe.momentOfInertia := by
    rw [CylindricalFloe.momentOfInertia_def, CylindricalFloe.momentOfInertia_def]
    exact mul_lt_mul'' sampleSmallFloe_mass_lt_sampleLargeFloe
      ((sq_lt_sq₀ (IsPhysicalFloe.radius_pos (floe := sampleSmallFloe)).le
        (IsPhysicalFloe.radius_pos (floe := sampleLargeFloe)).le).mpr
        sampleSmallFloe_radius_lt_sampleLargeFloe)
      sampleSmallFloe.mass_pos.le (sq_nonneg _)
  exact @twoPoint_dirac_product_gaussian_leptokurtic sampleSmallFloe.momentOfInertia
    sampleLargeFloe.momentOfInertia sampleSmallFloe.momentOfInertia_pos hI_lt

/-! ### 3. Finite-Sample Empirical Momentum Excess Kurtosis Amplification -/

section EmpiricalProductKurtosis

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Finite-sample product excess kurtosis on a product ensemble `ι × κ`: if `m : ι → ℝ` has
`0 < (∑ i, m i ^ 2) / card ι` and `v : κ → ℝ` has `sampleMean v = 0` and `0 < sampleVariance v`,
then `sampleExcessKurtosis (fun p : ι × κ ↦ m p.1 * v p.2) + 3` factors into the normalized
fourth-to-second moment ratio of `m` times `sampleExcessKurtosis v + 3`, with positive product
sample variance. -/
theorem sampleExcessKurtosis_prod_centered_eq {m : ι → ℝ} {v : κ → ℝ}
    (hm_pos : 0 < (∑ i : ι, m i ^ 2) / (Fintype.card ι : ℝ))
    (hv_mean : sampleMean v = 0) (hv_var : 0 < sampleVariance v) :
    sampleMean (fun p : ι × κ ↦ m p.1 * v p.2) = 0 ∧
      sampleVariance (fun p : ι × κ ↦ m p.1 * v p.2) =
        ((∑ i : ι, m i ^ 2) / (Fintype.card ι : ℝ)) * sampleVariance v ∧
      0 < sampleVariance (fun p : ι × κ ↦ m p.1 * v p.2) ∧
      sampleExcessKurtosis (fun p : ι × κ ↦ m p.1 * v p.2) + 3 =
        (((∑ i : ι, m i ^ 4) / (Fintype.card ι : ℝ)) /
          ((∑ i : ι, m i ^ 2) / (Fintype.card ι : ℝ)) ^ 2) *
          (sampleExcessKurtosis v + 3) := by
  have hsum_v : ∑ j : κ, v j = 0 := by
    have : Nonempty κ := nonempty_of_sampleVariance_pos hv_var
    have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [sampleMean_apply, div_eq_zero_iff] at hv_mean; exact hv_mean.resolve_right hcard
  have hp_mean : sampleMean (fun p : ι × κ ↦ m p.1 * v p.2) = 0 := by
    rw [sampleMean_apply, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hsum_v, mul_zero, Finset.sum_const_zero, zero_div]
  have hv_var_sum : sampleVariance v = (∑ j : κ, v j ^ 2) / (Fintype.card κ : ℝ) := by
    rw [sampleVariance_def, sampleCentralMoment_def, hv_mean]; simp only [sub_zero]
  have hp_var : sampleVariance (fun p : ι × κ ↦ m p.1 * v p.2) =
      ((∑ i : ι, m i ^ 2) / (Fintype.card ι : ℝ)) * sampleVariance v := by
    rw [sampleVariance_def, sampleCentralMoment_def, hp_mean, Fintype.card_prod, Nat.cast_mul,
      Fintype.sum_prod_type, hv_var_sum]
    simp only [sub_zero, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, div_mul_div_comm]
  have hp_var_pos : 0 < sampleVariance (fun p : ι × κ ↦ m p.1 * v p.2) := by
    rw [hp_var]; exact mul_pos hm_pos hv_var
  have hp_m4 : sampleCentralMoment 4 (fun p : ι × κ ↦ m p.1 * v p.2) =
      ((∑ i : ι, m i ^ 4) / (Fintype.card ι : ℝ)) * sampleCentralMoment 4 v := by
    rw [sampleCentralMoment_def, sampleCentralMoment_def, hp_mean, hv_mean,
      Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
    simp only [sub_zero, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, div_mul_div_comm]
  refine ⟨hp_mean, hp_var, hp_var_pos, ?_⟩
  rw [sampleExcessKurtosis_def, sampleExcessKurtosis_def, sub_add_cancel, sub_add_cancel,
    hp_m4, hp_var, mul_pow, mul_div_mul_comm]

/-- Finite-sample excess kurtosis amplification: when `v : κ → ℝ` is centered and mesokurtic
(`sampleExcessKurtosis v = 0`, `0 < sampleVariance v`) and `m : ι → ℝ` has non-constant squared
values (`0 < sampleVariance (fun i ↦ m i ^ 2)`), the pooled momentum `m p.1 * v p.2` is strictly
leptokurtic (`0 < sampleExcessKurtosis (fun p ↦ m p.1 * v p.2)`). -/
theorem sampleExcessKurtosis_prod_mesokurtic_pos {m : ι → ℝ} {v : κ → ℝ}
    (hv_mean : sampleMean v = 0) (hv_var : 0 < sampleVariance v)
    (hv_kurt : sampleExcessKurtosis v = 0) (hm_var : 0 < sampleVariance (fun i ↦ m i ^ 2)) :
    0 < sampleExcessKurtosis (fun p : ι × κ ↦ m p.1 * v p.2) := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hm_var
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨i₀, j₀, hne⟩ := (sampleVariance_pos_iff (fun i ↦ m i ^ 2)).mp hm_var
  have hm_sq_pos : 0 < (∑ i : ι, m i ^ 2) / (Fintype.card ι : ℝ) := by
    refine div_pos ?_ hcard
    have hpos_ex : ∃ i : ι, 0 < m i ^ 2 := by
      by_cases hi : m i₀ ^ 2 = 0
      · exact ⟨j₀, lt_of_le_of_ne (sq_nonneg _) fun hj ↦ hne (hi.trans hj)⟩
      · exact ⟨i₀, lt_of_le_of_ne (sq_nonneg _) (Ne.symm hi)⟩
    obtain ⟨i₁, hi₁⟩ := hpos_ex
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (m i)) ⟨i₁, Finset.mem_univ i₁, hi₁⟩
  have hprod := (sampleExcessKurtosis_prod_centered_eq hm_sq_pos hv_mean hv_var).2.2.2
  rw [hv_kurt, zero_add] at hprod
  set μ2 := (∑ i : ι, m i ^ 2) / (Fintype.card ι : ℝ)
  have hvar_m2 : sampleVariance (fun i ↦ m i ^ 2) =
      (∑ i : ι, m i ^ 4) / (Fintype.card ι : ℝ) - μ2 ^ 2 := by
    rw [sampleVariance_def, sampleCentralMoment_def]
    have hmean_m2 : sampleMean (fun i ↦ m i ^ 2) = μ2 := by rfl
    rw [hmean_m2]
    have hexp : ∀ i : ι, (m i ^ 2 - μ2) ^ 2 = m i ^ 4 - 2 * μ2 * m i ^ 2 + μ2 ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div, sub_div, mul_div_assoc]
    have hμ2 : (∑ x : ι, m x ^ 2) / (Fintype.card ι : ℝ) = μ2 := by rfl
    rw [hμ2]; field_simp [hcard.ne']; ring
  have hratio : 1 < ((∑ i : ι, m i ^ 4) / (Fintype.card ι : ℝ)) / μ2 ^ 2 := by
    rw [one_lt_div (sq_pos_of_pos hm_sq_pos)]; linarith
  linarith

end EmpiricalProductKurtosis

private lemma sampleTwoFloeGeom_mass_sq_var_pos :
    0 < sampleVariance (fun i : Fin 2 ↦ (sampleTwoFloeGeom i).mass ^ 2) := by
  rw [sampleVariance_pos_iff]; refine ⟨0, 1, ?_⟩
  have hlt : (sampleTwoFloeGeom 1).mass < (sampleTwoFloeGeom 0).mass := by
    rw [sampleTwoFloeGeom_def, sampleTwoFloeGeom_def]
    exact sampleSmallFloe_mass_lt_sampleLargeFloe
  have hpos1 : 0 < (sampleTwoFloeGeom 1).mass :=
    @CylindricalFloe.mass_pos _ (isPhysicalFloe_sampleTwoFloeGeom 1)
  exact ((sq_lt_sq₀ hpos1.le (hpos1.trans hlt).le).mpr hlt).ne'

private def sampleMesokurticVel6 (q : Fin 6) : ℝ :=
  if q.1 = 0 then 1 else if q.1 = 1 then -1 else 0

private lemma sum_pow_sampleMesokurticVel6 (k : ℕ) :
    (∑ q : Fin 6, sampleMesokurticVel6 q ^ k) = 1 + (-1 : ℝ) ^ k + 4 * (0 : ℝ) ^ k := by
  rw [Fin.sum_univ_six]; dsimp only [sampleMesokurticVel6]; norm_num; ring

/-- Concrete witness using `sampleTwoFloeGeom` (`sampleLargeFloe` and `sampleSmallFloe`) and an
explicit 6-point centered mesokurtic velocity sample on `Fin 6`: velocity has
`sampleExcessKurtosis = 0`, whereas the resulting floe momentum ensemble has strictly positive
`sampleExcessKurtosis > 0`. -/
theorem exists_mesokurtic_vel_leptokurtic_momentum_sample :
    ∃ v : Fin 6 → ℝ,
      sampleMean v = 0 ∧ 0 < sampleVariance v ∧ sampleExcessKurtosis v = 0 ∧
      0 < sampleExcessKurtosis
        (fun p : Fin 2 × Fin 6 ↦ (sampleTwoFloeGeom p.1).mass * v p.2) := by
  have hv_mean : sampleMean sampleMesokurticVel6 = 0 := by
    rw [sampleMean_apply, Fintype.card_fin]
    have h1 := sum_pow_sampleMesokurticVel6 1; simp only [pow_one] at h1; rw [h1]; norm_num
  have hv_m2 : sampleVariance sampleMesokurticVel6 = 1 / 3 := by
    rw [sampleVariance_def, sampleCentralMoment_def, hv_mean, Fintype.card_fin]
    simp only [sub_zero]; rw [sum_pow_sampleMesokurticVel6 2]; norm_num
  have hv_m4 : sampleCentralMoment 4 sampleMesokurticVel6 = 1 / 3 := by
    rw [sampleCentralMoment_def, hv_mean, Fintype.card_fin]
    simp only [sub_zero]; rw [sum_pow_sampleMesokurticVel6 4]; norm_num
  have hv_kurt : sampleExcessKurtosis sampleMesokurticVel6 = 0 := by
    rw [sampleExcessKurtosis_def, hv_m4, hv_m2]; norm_num
  have hv_var : 0 < sampleVariance sampleMesokurticVel6 := by rw [hv_m2]; norm_num
  exact ⟨sampleMesokurticVel6, hv_mean, hv_var, hv_kurt,
    sampleExcessKurtosis_prod_mesokurtic_pos
      (m := fun i : Fin 2 ↦ (sampleTwoFloeGeom i).mass)
      (v := sampleMesokurticVel6) hv_mean hv_var hv_kurt sampleTwoFloeGeom_mass_sq_var_pos⟩

/-! ### 4. Subgrid Contact Force & Torque Statistics (Eq. (4.1), Section 4.2(b)) -/

section SubgridContactForceUQ

variable {ι : Type*}

/-- Triangle and Coulomb bound on the subgrid contact force acting on large floe `k` from `sub`:
$\|\mathbf{f}_c^k\| \le \sum_{j \in \mathrm{sub}} (1 + \mu_{kj})\,\|\mathbf{f}_{\mathbf{n}}^{kj}\|$.
-/
theorem norm_subgridContactForce_le (p : ι → ι → FloeContactParams)
    (hp : ∀ l j, IsPhysicalContactParams (p l j)) (sub : Finset ι)
    (geom : ι → CylindricalFloe) (st : ι → FloeState) (k : ι) :
    ‖subgridContactForce p sub geom st k‖ ≤
      ∑ j ∈ sub, (1 + (p k j).frictionCoeff) *
        ‖normalContactForce (p k j).youngModulus (geom k).radius (geom j).radius
          (st k).pos (st j).pos‖ := by
  rw [subgridContactForce_def, totalContactForce_def]
  refine (norm_sum_le sub _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hp_kj : IsPhysicalContactParams (p k j) := hp k j
  set fn := normalContactForce (p k j).youngModulus (geom k).radius (geom j).radius
    (st k).pos (st j).pos
  rw [pairwiseContactForce_def]
  calc ‖fn + tangentialContactForce (p k j) (geom k).radius (geom j).radius (st k) (st j)‖
      ≤ ‖fn‖ + ‖tangentialContactForce (p k j) (geom k).radius (geom j).radius (st k) (st j)‖ :=
          norm_add_le _ _
    _ ≤ ‖fn‖ + (p k j).frictionCoeff * ‖fn‖ :=
          add_le_add_right (@norm_tangentialContactForce_le (p k j) hp_kj _ _ _ _) _
    _ = (1 + (p k j).frictionCoeff) * ‖fn‖ := by ring

/-- Coulomb torque bound on the subgrid contact torque acting on large floe `k`:
$|f_\omega^k| \le r^k \sum_{j \in \mathrm{sub}} \mu_{kj} \|\mathbf{f}_{\mathbf{n}}^{kj}\|$. -/
theorem abs_subgridContactTorque_le (p : ι → ι → FloeContactParams)
    (hp : ∀ l j, IsPhysicalContactParams (p l j)) (sub : Finset ι)
    (geom : ι → CylindricalFloe) (k : ι) (hr : 0 ≤ (geom k).radius) (st : ι → FloeState) :
    |subgridContactTorque p sub geom st k| ≤
      (geom k).radius * ∑ j ∈ sub, (p k j).frictionCoeff *
        ‖normalContactForce (p k j).youngModulus (geom k).radius (geom j).radius
          (st k).pos (st j).pos‖ := by
  rw [subgridContactTorque_def, totalContactTorque_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hp_kj : IsPhysicalContactParams (p k j) := hp k j
  by_cases hpos : (st k).pos = (st j).pos
  · simp [pairwiseContactTorque_def, pairwiseContactForce_def, normalContactForce_def,
      tangentialContactForce_def, hpos]
  · rw [pairwiseContactTorque_eq (p k j) hpos, abs_mul, abs_of_nonneg hr]
    refine mul_le_mul_of_nonneg_left ?_ hr
    rw [normalContactForce_def, norm_smul, norm_contactNormal hpos, mul_one, Real.norm_eq_abs,
      tangentialContactForceScalar_def]
    exact abs_coulombCap_le hp_kj.frictionCoeff_nonneg _ _

/-- **Bare truncation omits all subgrid contact forces and torques**: when `sub = ∅`,
`subgridContactForce` and `subgridContactTorque` vanish identically (`0`), leaving zero subgrid
spread. -/
theorem bareTruncation_subgridContactForce_zero (p : ι → ι → FloeContactParams)
    (geom : ι → CylindricalFloe) (st : ι → FloeState) (k : ι) :
    subgridContactForce p ∅ geom st k = 0 ∧ subgridContactTorque p ∅ geom st k = 0 := by
  simp [subgridContactForce_def, subgridContactTorque_def, totalContactForce_def,
    totalContactTorque_def]

/-- Exact floe counts and state-space reductions for benchmark UQ configurations (`L = 18` reduced
to `6 + 6` or `6`, and `L = 200` reduced to `30 + 30` or `30`) with `26` complex ocean modes
(`D^o = 52`). -/
theorem section4_experiment_counts :
    demStateDim 18 52 = 160 ∧ demStateDim (6 + 6) 52 = 124 ∧ demStateDim 6 52 = 88 ∧
      demStateDim 200 52 = 1252 ∧ demStateDim (30 + 30) 52 = 412 ∧ demStateDim 30 52 = 232 := by
  simp only [demStateDim_def]; norm_num

end SubgridContactForceUQ

private lemma coulombCap_ne_zero {μ fN fT : ℝ} (hμ : 0 < μ) (hfN : fN ≠ 0) (hfT : fT ≠ 0) :
    coulombCap μ fN fT ≠ 0 := by
  have hb : 0 < μ * |fN| := mul_pos hμ (abs_pos.mpr hfN); rw [coulombCap_def]
  rcases lt_or_gt_of_ne hfT with hneg | hpos
  · exact (max_lt (neg_lt_zero.mpr hb) (min_lt_of_right_lt hneg)).ne
  · exact (lt_max_of_lt_right (lt_min hb hpos)).ne'

/-- **Physical subgrid contact-force and torque non-degeneracy witness**: on `sampleTwoFloeGeom`
at `sampleCollidingState` under `table2ContactParams`, subgrid floe `{1}` exerts both nonzero
contact force and nonzero contact torque on resolved large floe `0`, contrasting directly with
`bareTruncation_subgridContactForce_zero`. -/
theorem exists_physical_subgridContactForce_nonzero_witness :
    subgridContactForce (fun _ _ ↦ table2ContactParams) ({1} : Finset (Fin 2))
        sampleTwoFloeGeom sampleCollidingState 0 ≠ 0 ∧
      subgridContactTorque (fun _ _ ↦ table2ContactParams) ({1} : Finset (Fin 2))
        sampleTwoFloeGeom sampleCollidingState 0 ≠ 0 := by
  have hr0 : (sampleTwoFloeGeom 0).radius = 4220 := by
    rw [sampleTwoFloeGeom_def, sampleLargeFloe_def]
  have hr1 : (sampleTwoFloeGeom 1).radius = 1510 := by
    rw [sampleTwoFloeGeom_def, sampleSmallFloe_def]
  have hdist : dist (sampleCollidingState 0).pos (sampleCollidingState 1).pos = 5000 := by
    rw [EuclideanSpace.dist_eq, sampleCollidingState_def, sampleCollidingState_def]
    simp only [Fin.sum_univ_two, Real.dist_eq]; norm_num
    rw [show (25000000 : ℝ) = 5000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hne : (sampleCollidingState 0).pos ≠ (sampleCollidingState 1).pos := by
    intro heq; rw [heq, dist_self] at hdist; norm_num at hdist
  have hov : normalOverlap (sampleTwoFloeGeom 0).radius (sampleTwoFloeGeom 1).radius
      (sampleCollidingState 0).pos (sampleCollidingState 1).pos < 0 := by
    rw [normalOverlap_def, hdist, hr0, hr1]; norm_num
  have hch : 0 < overlapChordLength (sampleTwoFloeGeom 0).radius (sampleTwoFloeGeom 1).radius
      (dist (sampleCollidingState 0).pos (sampleCollidingState 1).pos) := by
    rw [hdist, hr0, hr1]; exact overlapChordLength_pos (by norm_num) (by norm_num) (by norm_num)
  have hnorm_vec : contactNormal (sampleCollidingState 0).pos (sampleCollidingState 1).pos =
      !₂[(1 : ℝ), 0] := by
    ext i
    have hd : (sampleCollidingState 1).pos - (sampleCollidingState 0).pos = !₂[5000, 0] := by
      ext j; rw [PiLp.sub_apply, sampleCollidingState_def, sampleCollidingState_def]
      fin_cases j <;> simp
    rw [contactNormal_def, hdist, hd]; fin_cases i <;> norm_num
  have htan_vec : contactTangent (sampleCollidingState 0).pos (sampleCollidingState 1).pos =
      !₂[0, (1 : ℝ)] := by
    rw [contactTangent_def, hnorm_vec, EuclideanGeometry.rot90_def]; ext i; fin_cases i <;> simp
  have hfn_ne : normalContactForceScalar table2ContactParams.youngModulus
      (sampleTwoFloeGeom 0).radius (sampleTwoFloeGeom 1).radius
      (sampleCollidingState 0).pos (sampleCollidingState 1).pos ≠ 0 := by
    rw [normalContactForceScalar_def, ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hne, hov⟩ hnot,
      show table2ContactParams.youngModulus = 125000000 by rw [table2ContactParams_def]]
    exact mul_ne_zero (mul_ne_zero hch.ne' (by norm_num)) hov.ne
  have hf_ne : subgridContactForce (fun _ _ ↦ table2ContactParams) ({1} : Finset (Fin 2))
      sampleTwoFloeGeom sampleCollidingState 0 ≠ 0 := by
    intro h0; have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    have ht0 : contactTangent (sampleCollidingState 0).pos (sampleCollidingState 1).pos 0 = 0 := by
      rw [htan_vec]; rfl
    rw [subgridContactForce_def, totalContactForce_def, Finset.sum_singleton,
      pairwiseContactForce_def, PiLp.add_apply, normalContactForce_def, tangentialContactForce_def,
      PiLp.smul_apply, PiLp.smul_apply, ht0, smul_zero, add_zero, hnorm_vec] at hc
    rw [show (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 = 1 from rfl, smul_eq_mul, mul_one] at hc
    exact hfn_ne hc
  have hslip : tangentialSlipVel (sampleTwoFloeGeom 0).radius (sampleTwoFloeGeom 1).radius
      (sampleCollidingState 0) (sampleCollidingState 1) ≠ 0 := by
    rw [tangentialSlipVel_eq hne, htan_vec]
    have hv : inner ℝ ((sampleCollidingState 1).vel - (sampleCollidingState 0).vel)
        !₂[0, (1 : ℝ)] = 1 / 10 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        sampleCollidingState_def, sampleCollidingState_def]; norm_num
    rw [hv, hr0, hr1, sampleCollidingState_def, sampleCollidingState_def]; dsimp only; norm_num
  have hft_ne : tangentialContactForceScalar table2ContactParams (sampleTwoFloeGeom 0).radius
      (sampleTwoFloeGeom 1).radius (sampleCollidingState 0) (sampleCollidingState 1) ≠ 0 := by
    have hraw : rawTangentialContactForceScalar table2ContactParams.shearModulus
        (sampleTwoFloeGeom 0).radius (sampleTwoFloeGeom 1).radius
        (sampleCollidingState 0) (sampleCollidingState 1) ≠ 0 := by
      rw [rawTangentialContactForceScalar_def,
        ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hne, hov⟩ hnot,
        show table2ContactParams.shearModulus = 125000000 by rw [table2ContactParams_def]]
      exact mul_ne_zero (mul_ne_zero hch.ne' (by norm_num)) hslip
    rw [tangentialContactForceScalar_def,
      show table2ContactParams.frictionCoeff = 1 / 5 by rw [table2ContactParams_def]]
    exact coulombCap_ne_zero (by norm_num) hfn_ne hraw
  refine ⟨hf_ne, ?_⟩
  rw [subgridContactTorque_def, totalContactTorque_def, Finset.sum_singleton,
    pairwiseContactTorque_eq table2ContactParams hne, hr0]
  rw [hr0] at hft_ne
  exact mul_ne_zero (by norm_num) hft_ne

end Papers.arxiv_2105_13569
end
