module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "Hausdorff Operators on Some
   Spaces of Holomorphic Functions on the Unit Disc", arXiv:2101.05227,
   https://arxiv.org/abs/2101.05227. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import Papers.arxiv_2101_05227.Defs

import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Counterexample to Disc Hausdorff Operator Boundedness on $H^{1/2}(\mathbb{D})$

Constructs the atomic Borel measure `muCounterexample` supported in
$\overline{B(0, 1/2)} \setminus \{0\} \subset \mathbb{D}$ satisfying $1 / (1 - |w|)^2 \in L^1(\mu)$,
and proves that $\mathcal{H}_{1,\mu}$ is unbounded on `Complex.DiskHardySpace (1 / 2)` (both in the
quasi-norm boundedness sense and in the uniform radial-mean ratio sense).

## Main declarations

* `Papers.«arxiv-2101.05227».IsBoundedHausdorffOnHardy`: boundedness predicate on
  `DiskHardySpace p`.
* `Papers.«arxiv-2101.05227».counterexampleNode`, `counterexampleWeight`, `muCounterexample`:
  atomic measure $\mu = \sum_{j=0}^\infty (j + 1)^{-2} \delta_{i / (2(j + 1))}$ and weighted $L^1$
  integrability.
* `Papers.«arxiv-2101.05227».counterexampleKernelFun`, `counterexampleKernel`: normalized
  $H^{1/2}$ reproducing kernel family $k_r(z) = (1 - r^2)^2 / (1 - r z)^4$ with `‖k_r‖ ≤ 1`.
* `Papers.«arxiv-2101.05227».forall_exists_counterexampleKernel_radialMean_gt`,
  `not_exists_radialMean_bound_muCounterexample`, `not_isBoundedHausdorffOnHardy_muCounterexample`:
  unboundedness of $\mathcal{H}_{1,\mu}$ on $H^{1/2}(\mathbb{D})$.

## Source correspondence

* `main.tex` (`arXiv:2101.05227`):
  - Theorem 3(2) (`main.tex:314-321`, proof `main.tex:390-468`): `IsBoundedHausdorffOnHardy`,
    `muCounterexample`, `not_exists_radialMean_bound_muCounterexample`,
    `not_isBoundedHausdorffOnHardy_muCounterexample`.
-/

public section

namespace Papers.arxiv_2101_05227

open Complex MeasureTheory Metric Set Filter
open scoped ENNReal Topology

/-! ### Boundedness predicate on `Complex.DiskHardySpace p` -/

/-- Boundedness of $\mathcal{H}_{K,\mu}$ on `Complex.DiskHardySpace p`: every $f \in H^p$ maps
to a holomorphic function on $\mathbb{D}$ satisfying `SatisfiesHardyBound p`, and the induced map
is uniformly bounded with respect to the $H^p$ (quasi-)norm. -/
def IsBoundedHausdorffOnHardy (p : ℝ) (K : ℂ → ℂ) (μ : Measure ℂ) : Prop :=
  (∀ f : Complex.DiskHardySpace p,
    DifferentiableOn ℂ (hausdorffOpVal K μ f) (ball (0 : ℂ) 1) ∧
    Complex.DiskHardySpace.SatisfiesHardyBound p (hausdorffOpVal K μ f)) ∧
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : Complex.DiskHardySpace p)
      (hdiff : DifferentiableOn ℂ (hausdorffOpVal K μ f) (ball (0 : ℂ) 1))
      (hbd : Complex.DiskHardySpace.SatisfiesHardyBound p (hausdorffOpVal K μ f)),
      ‖Complex.DiskHardySpace.mkOfDifferentiableOn (hausdorffOpVal K μ f) hdiff hbd‖ ≤ C * ‖f‖

/-- Definitional unfolding of `IsBoundedHausdorffOnHardy`. -/
theorem isBoundedHausdorffOnHardy_def :
    IsBoundedHausdorffOnHardy = fun (p : ℝ) (K : ℂ → ℂ) (μ : Measure ℂ) ↦
      (∀ f : Complex.DiskHardySpace p,
        DifferentiableOn ℂ (hausdorffOpVal K μ f) (ball (0 : ℂ) 1) ∧
        Complex.DiskHardySpace.SatisfiesHardyBound p (hausdorffOpVal K μ f)) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (f : Complex.DiskHardySpace p)
          (hdiff : DifferentiableOn ℂ (hausdorffOpVal K μ f) (ball (0 : ℂ) 1))
          (hbd : Complex.DiskHardySpace.SatisfiesHardyBound p (hausdorffOpVal K μ f)),
          ‖Complex.DiskHardySpace.mkOfDifferentiableOn (hausdorffOpVal K μ f) hdiff hbd‖ ≤
            C * ‖f‖ := by rfl

/-- Definitional characterization of `IsBoundedHausdorffOnHardy`. -/
theorem isBoundedHausdorffOnHardy_iff (p : ℝ) (K : ℂ → ℂ) (μ : Measure ℂ) :
    IsBoundedHausdorffOnHardy p K μ ↔
      (∀ f : Complex.DiskHardySpace p,
        DifferentiableOn ℂ (hausdorffOpVal K μ f) (ball (0 : ℂ) 1) ∧
        Complex.DiskHardySpace.SatisfiesHardyBound p (hausdorffOpVal K μ f)) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (f : Complex.DiskHardySpace p)
          (hdiff : DifferentiableOn ℂ (hausdorffOpVal K μ f) (ball (0 : ℂ) 1))
          (hbd : Complex.DiskHardySpace.SatisfiesHardyBound p (hausdorffOpVal K μ f)),
          ‖Complex.DiskHardySpace.mkOfDifferentiableOn (hausdorffOpVal K μ f) hdiff hbd‖ ≤
            C * ‖f‖ := Iff.rfl

private lemma polydiscRadialMean_one_eq_radialMean (p : ℝ) (f : (Fin 1 → ℂ) → ℂ) (r : ℝ) :
    polydiscRadialMean p f (fun _ ↦ r) =
      Complex.DiskHardySpace.radialMean p (fun z ↦ f (fun _ ↦ z)) r := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (AddCircle (1 : ℝ)))
      (polydiscTorusMeasure 1) PolydiscHardyCore.unitCircleMeasure := by
    rw [polydiscTorusMeasure_def, PolydiscHardyCore.unitCircleMeasure_def]
    exact MeasureTheory.measurePreserving_funUnique (AddCircle.haarAddCircle (T := 1)) (Fin 1)
  rw [polydiscRadialMean_def, Complex.DiskHardySpace.radialMean_def,
    (hmp.symm.integral_comp' _).symm]
  congr 1; funext θ₀
  have hpt : polydiscRadialPoint (fun _ : Fin 1 ↦ r)
      ((MeasurableEquiv.funUnique (Fin 1) (AddCircle (1 : ℝ))).symm θ₀) =
      fun _ : Fin 1 ↦ (r : ℂ) * PolydiscHardyCore.circleChar θ₀ := by
    ext i; fin_cases i; simp [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
  rw [hpt]

private lemma radialMean_le_norm_rpow_of_pos {p : ℝ} (hp : 0 < p) (f : Complex.DiskHardySpace p)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Complex.DiskHardySpace.radialMean p f r ≤ ‖f‖ ^ p := by
  let _ : Fact (0 < p) := ⟨hp⟩
  rw [Complex.DiskHardySpace.norm_eq_toPolydisc]
  have h1 := polydiscRadialMean_one_eq_radialMean p f.toPolydisc r
  rw [show (fun z : ℂ ↦ f.toPolydisc (fun _ ↦ z)) = (f : ℂ → ℂ) from
    funext fun z ↦ (Complex.DiskHardySpace.apply_eq_toPolydisc f z).symm] at h1
  exact h1 ▸ PolydiscHardy.polydiscRadialMean_le_norm_rpow f.toPolydisc (fun _ ↦ hr)

/-! ### Counterexample measure and standing-hypothesis non-vacuity -/

/-- Node $w_j = \frac{i}{2(j + 1)}$ ($j \in \mathbb{N}$) of the atomic counterexample measure. -/
noncomputable def counterexampleNode (j : ℕ) : ℂ :=
  ((1 / (2 * ((j : ℝ) + 1)) : ℝ) : ℂ) * Complex.I

/-- Pointwise formula for `counterexampleNode`. -/
theorem counterexampleNode_apply (j : ℕ) :
    counterexampleNode j = ((1 / (2 * ((j : ℝ) + 1)) : ℝ) : ℂ) * Complex.I := by rfl

/-- Weight $c_j = \frac{1}{(j + 1)^2}$ ($j \in \mathbb{N}$) of the counterexample measure. -/
noncomputable def counterexampleWeight (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1) ^ 2

/-- Pointwise formula for `counterexampleWeight`. -/
theorem counterexampleWeight_apply (j : ℕ) :
    counterexampleWeight j = 1 / ((j : ℝ) + 1) ^ 2 := by rfl

/-- Atomic counterexample measure $\mu = \sum_{j=0}^\infty (j + 1)^{-2} \delta_{i / (2(j + 1))}$. -/
noncomputable def muCounterexample : Measure ℂ :=
  Measure.sum fun j : ℕ ↦
    ENNReal.ofReal (counterexampleWeight j) • Measure.dirac (counterexampleNode j)

/-- Definitional formula for `muCounterexample`. -/
theorem muCounterexample_def :
    muCounterexample = Measure.sum fun j : ℕ ↦
      ENNReal.ofReal (counterexampleWeight j) • Measure.dirac (counterexampleNode j) := by rfl

/-- Exact modulus `‖counterexampleNode j‖ = 1 / (2 * (j + 1))`. -/
theorem norm_counterexampleNode (j : ℕ) :
    ‖counterexampleNode j‖ = 1 / (2 * ((j : ℝ) + 1)) := by
  rw [counterexampleNode_apply, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg (by positivity)]

/-- Every node `counterexampleNode j` lies in $\overline{B(0, 1/2)}$. -/
theorem counterexampleNode_mem_closedBall_half (j : ℕ) :
    counterexampleNode j ∈ closedBall (0 : ℂ) (1 / 2) := by
  rw [mem_closedBall_zero_iff, norm_counterexampleNode]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])

/-- Every node `counterexampleNode j` lies in $\mathbb{D}$. -/
theorem counterexampleNode_mem_ball (j : ℕ) : counterexampleNode j ∈ ball (0 : ℂ) 1 :=
  closedBall_subset_ball (by norm_num) (counterexampleNode_mem_closedBall_half j)

/-- Every node `counterexampleNode j` is nonzero. -/
theorem counterexampleNode_ne_zero (j : ℕ) : counterexampleNode j ≠ 0 := fun h ↦ by
  have hn := congrArg norm h
  rw [norm_counterexampleNode, norm_zero] at hn
  linarith [show (0 : ℝ) < 1 / (2 * ((j : ℝ) + 1)) by positivity]

/-- Nonnegativity of `counterexampleWeight j`. -/
theorem counterexampleWeight_nonneg (j : ℕ) : 0 ≤ counterexampleWeight j := by
  rw [counterexampleWeight_apply]; positivity

/-- Summability of $\sum_{j=0}^\infty (j + 1)^{-2}$. -/
theorem summable_counterexampleWeight : Summable counterexampleWeight := by
  have h2 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by simp [one_div]
  exact ((summable_nat_add_iff 1).mpr h2).congr fun j ↦ by simp [counterexampleWeight_apply]

private lemma sum_range_counterexampleWeight_le (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), counterexampleWeight j ≤ 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [counterexampleWeight_apply]; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hstep : counterexampleWeight (n + 1) ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
      rw [counterexampleWeight_apply, Nat.cast_succ,
        show (1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) =
          1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) by field_simp [hn1.ne', hn2.ne']; ring]
      exact one_div_le_one_div_of_le (mul_pos hn1 hn2) (by nlinarith)
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]; linarith

/-- Total mass bound $\sum_{j=0}^\infty (j + 1)^{-2} \le 2$. -/
theorem tsum_counterexampleWeight_le : ∑' j : ℕ, counterexampleWeight j ≤ 2 := by
  refine Real.tsum_le_of_sum_range_le counterexampleWeight_nonneg fun n ↦ ?_
  cases n with
  | zero => simp
  | succ n =>
    linarith [sum_range_counterexampleWeight_le n, show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]

/-- Total mass of `muCounterexample` is finite. -/
theorem muCounterexample_univ_lt_top : muCounterexample Set.univ < ⊤ := by
  rw [muCounterexample_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one,
    ← ENNReal.ofReal_tsum_of_nonneg counterexampleWeight_nonneg summable_counterexampleWeight]
  exact ENNReal.ofReal_lt_top

/-- `muCounterexample` is a finite Borel measure on `ℂ`. -/
theorem isFiniteMeasure_muCounterexample : IsFiniteMeasure muCounterexample :=
  ⟨muCounterexample_univ_lt_top⟩

/-- `muCounterexample` assigns zero measure to `{0}`. -/
theorem muCounterexample_zero_singleton : muCounterexample ({0} : Set ℂ) = 0 := by
  rw [muCounterexample_def, Measure.sum_apply _ (measurableSet_singleton (0 : ℂ))]
  simp [smul_apply, Measure.dirac_apply', indicator_of_notMem, counterexampleNode_ne_zero]

/-- Standing weighted integrability $1 / (1 - |w|)^2 \in L^1(\mathrm{muCounterexample})$. -/
theorem integrableOn_counterexample_weight :
    IntegrableOn
      (fun w : ℂ ↦ (1 : ℂ) / (((1 - ‖w‖) ^ (1 / (1 / 2 : ℝ)) : ℝ) : ℂ))
      (ball (0 : ℂ) 1) muCounterexample := by
  let g : ℂ → ℂ := fun w ↦ (1 : ℂ) / (((1 - ‖w‖) ^ (1 / (1 / 2 : ℝ)) : ℝ) : ℂ)
  refine Integrable.integrableOn ?_
  rw [muCounterexample_def]
  refine integrable_sum_measure
    (fun j ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((summable_counterexampleWeight.mul_left 4).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun j ↦ ?_)
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (counterexampleWeight_nonneg j),
    smul_eq_mul]
  have hw := mem_closedBall_zero_iff.mp (counterexampleNode_mem_closedBall_half j)
  have hgn : ‖g (counterexampleNode j)‖ ≤ 4 := by
    have hnorm : ‖g (counterexampleNode j)‖ = ((1 - ‖counterexampleNode j‖) ^ 2)⁻¹ := by
      dsimp [g]; rw [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num, Real.rpow_two, norm_div,
        norm_one, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), one_div]
    exact hnorm ▸ (inv_anti₀ (by norm_num) (by nlinarith : (1 / 4 : ℝ) ≤ _)).trans_eq (by norm_num)
  calc
    counterexampleWeight j * ‖g (counterexampleNode j)‖
      ≤ counterexampleWeight j * 4 := mul_le_mul_of_nonneg_left hgn (counterexampleWeight_nonneg j)
    _ = 4 * counterexampleWeight j := by ring

/-! ### Reproducing kernel test family in $H^{1/2}(\mathbb{D})$ -/

/-- Reproducing kernel formula $k_r(z) = (1 - r^2)^2 / (1 - r z)^4$ for $r \in [0, 1)$. -/
noncomputable def counterexampleKernelFun (r : ℝ) (z : ℂ) : ℂ :=
  (((1 - r ^ 2) ^ 2 : ℝ) : ℂ) / (1 - (r : ℂ) * z) ^ 4

/-- Definitional unfolding of `counterexampleKernelFun`. -/
theorem counterexampleKernelFun_def (r : ℝ) :
    counterexampleKernelFun r =
      fun z ↦ (((1 - r ^ 2) ^ 2 : ℝ) : ℂ) / (1 - (r : ℂ) * z) ^ 4 := by rfl

/-- Pointwise evaluation formula for `counterexampleKernelFun`. -/
@[simp]
theorem counterexampleKernelFun_apply (r : ℝ) (z : ℂ) :
    counterexampleKernelFun r z = (((1 - r ^ 2) ^ 2 : ℝ) : ℂ) / (1 - (r : ℂ) * z) ^ 4 := by
  rfl

private lemma one_sub_real_mul_ne_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : 1 - (r : ℂ) * z ≠ 0 := by
  have h1 : 1 - r * ‖z‖ ≤ ‖(1 : ℂ) - (r : ℂ) * z‖ := by
    simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0] using
      norm_sub_norm_le (1 : ℂ) ((r : ℂ) * z)
  have hpos : 0 < 1 - r * ‖z‖ := by nlinarith [norm_nonneg z, mem_closedBall_zero_iff.mp hz]
  exact norm_ne_zero_iff.mp (lt_of_lt_of_le hpos h1).ne'

/-- Holomorphicity of `counterexampleKernelFun r` on $\mathbb{D}$ for $r \in [0, 1)$. -/
theorem differentiableOn_counterexampleKernelFun {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    DifferentiableOn ℂ (counterexampleKernelFun r) (ball (0 : ℂ) 1) := fun z hz ↦ by
  have hne := pow_ne_zero 4 (one_sub_real_mul_ne_zero hr0 hr1 (ball_subset_closedBall hz))
  exact ((differentiableAt_const _).div (((differentiableAt_const (1 : ℂ)).sub
    ((differentiableAt_const (r : ℂ)).mul differentiableAt_id)).pow 4) hne).differentiableWithinAt

private lemma mul_circleChar_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    PolydiscHardyCore.norm_circleChar, mul_one]; exact hr1

/-- Exact Poisson evaluation $\int_{\mathbb{T}} |k_r(\rho e^{2\pi i\theta})|^{1/2}\,d\theta =
\frac{1 - r^2}{1 - r^2 \rho^2}$ for $r, \rho \in [0, 1)$. -/
theorem radialMean_counterexampleKernelFun {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Complex.DiskHardySpace.radialMean (1 / 2) (counterexampleKernelFun r) ρ =
      (1 - r ^ 2) / (1 - r ^ 2 * ρ ^ 2) := by
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  let w : ℂ := ((r * ρ : ℝ) : ℂ)
  have hw : w ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hr0 hρ0)]; nlinarith
  have hw_sq : ‖w‖ ^ 2 = r ^ 2 * ρ ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hr0 hρ0), mul_pow]
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]
  rw [Complex.DiskHardySpace.radialMean_def]
  have hpt : ∀ θ : AddCircle (1 : ℝ),
      ‖counterexampleKernelFun r ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (1 / 2 : ℝ) =
        ((1 - r ^ 2) / (1 - ‖w‖ ^ 2)) * poissonKernel 0 w (PolydiscHardyCore.circleChar θ) :=
    fun θ ↦ by
      set ζ : ℂ := PolydiscHardyCore.circleChar θ
      have hζ : ‖ζ‖ = 1 := PolydiscHardyCore.norm_circleChar θ
      have hne := one_sub_real_mul_ne_zero hr0 hr1
        (ball_subset_closedBall (mul_circleChar_mem_ball hρ0 hρ1 θ))
      have hnorm_eq : ‖1 - (r : ℂ) * ((ρ : ℂ) * ζ)‖ = ‖ζ - w‖ := by
        have hmul_ζ : ζ * star ζ = 1 := by rw [Complex.star_def, Complex.mul_conj', hζ]; simp
        have hstar_w : star w = w := by simp [w]
        rw [show 1 - (r : ℂ) * ((ρ : ℂ) * ζ) = ζ * star (ζ - w) by
          rw [star_sub, hstar_w, mul_sub, hmul_ζ]; simp [w]; ring, norm_mul, norm_star, hζ, one_mul]
      have hrpow_num : ((1 - r ^ 2) ^ 2) ^ (1 / 2 : ℝ) = 1 - r ^ 2 := by
        rw [← Real.rpow_natCast (1 - r ^ 2) 2, ← Real.rpow_mul h1r.le]; norm_num
      have hrpow_den : (‖ζ - w‖ ^ 4) ^ (1 / 2 : ℝ) = ‖ζ - w‖ ^ 2 := by
        rw [← Real.rpow_natCast ‖ζ - w‖ 4, ← Real.rpow_mul (norm_nonneg _),
          show ((4 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [counterexampleKernelFun_apply, norm_div, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg (1 - r ^ 2)), hnorm_eq,
        Real.div_rpow (sq_nonneg _) (pow_nonneg (norm_nonneg _) 4), hrpow_num, hrpow_den,
        poissonKernel_def, sub_zero, sub_zero, hζ, one_pow]
      field_simp [h1w.ne', hnorm_eq ▸ norm_ne_zero_iff.mpr hne]
  simp_rw [hpt, integral_const_mul]
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have h1 : Real.circleAverage (poissonKernel 0 w) 0 1 =
      ∫ θ : AddCircle (1 : ℝ), poissonKernel 0 w (PolydiscHardyCore.circleChar θ)
        ∂PolydiscHardyCore.unitCircleMeasure := by
    rw [PolydiscHardyCore.unitCircleMeasure_def,
      ← AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
      dsimp only; rw [PolydiscHardyCore.circleChar_def, fourier_apply, one_zsmul, add_zero,
        Complex.ofReal_one, one_mul])
  rw [← h1, TauCeti.circleAverage_poissonKernel (c := 0) (R := 1) (by simpa [abs_one] using hw),
    mul_one, hw_sq]

private lemma radialMean_counterexampleKernelFun_le_one {r ρ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Complex.DiskHardySpace.radialMean (1 / 2) (counterexampleKernelFun r) ρ ≤ 1 := by
  rw [radialMean_counterexampleKernelFun hr0 hr1 hρ0 hρ1]
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
  have hmul : r ^ 2 * ρ ^ 2 ≤ r ^ 2 := mul_le_of_le_one_right (sq_nonneg r) hρ2
  rw [div_le_one (sub_pos.mpr (lt_of_le_of_lt hmul hr2))]
  linarith

/-- Reproducing kernel test function $k_r \in H^{1/2}(\mathbb{D})$ ($0 \le r < 1$). -/
noncomputable def counterexampleKernel (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Complex.DiskHardySpace (1 / 2) :=
  Complex.DiskHardySpace.mkOfDifferentiableOn (counterexampleKernelFun r)
    (differentiableOn_counterexampleKernelFun hr0 hr1)
    ((Complex.DiskHardySpace.satisfiesHardyBound_iff (1 / 2) _).mpr ⟨1, fun _ hρ ↦
      radialMean_counterexampleKernelFun_le_one hr0 hr1 hρ.1 hρ.2⟩)

/-- Inside $\mathbb{D}$, `counterexampleKernel` agrees with `counterexampleKernelFun`. -/
@[simp]
theorem counterexampleKernel_apply_of_mem (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    counterexampleKernel r hr0 hr1 z = counterexampleKernelFun r z := by
  dsimp only [counterexampleKernel]
  exact Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz

/-- Outside $\mathbb{D}$, `counterexampleKernel` vanishes. -/
@[simp]
theorem counterexampleKernel_apply_of_notMem (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) :
    counterexampleKernel r hr0 hr1 z = 0 := by
  dsimp only [counterexampleKernel]
  exact Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_notMem _ _ hz

/-- Uniform $H^{1/2}$ quasi-norm bound `‖counterexampleKernel r hr0 hr1‖ ≤ 1`. -/
theorem norm_counterexampleKernel_le_one (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖counterexampleKernel r hr0 hr1‖ ≤ 1 := by
  let _ : Fact (0 < (1 / 2 : ℝ)) := ⟨by norm_num⟩
  have hpow : ‖counterexampleKernel r hr0 hr1‖ ^ (1 / 2 : ℝ) ≤ 1 := by
    rw [Complex.DiskHardySpace.norm_eq_toPolydisc, PolydiscHardy.norm_rpow_eq_iSup]
    have : Nonempty {ρ : Fin 1 → ℝ // ∀ i, ρ i ∈ Set.Ico (0 : ℝ) 1} :=
      ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
    refine ciSup_le fun ρ ↦ ?_
    have heq : polydiscRadialMean (1 / 2) (counterexampleKernel r hr0 hr1).toPolydisc ρ.1 =
        Complex.DiskHardySpace.radialMean (1 / 2) (counterexampleKernelFun r) (ρ.1 0) := by
      rw [show ρ.1 = fun _ : Fin 1 ↦ ρ.1 0 from funext fun i ↦ by fin_cases i; rfl,
        polydiscRadialMean_one_eq_radialMean]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      dsimp only
      rw [← Complex.DiskHardySpace.apply_eq_toPolydisc, counterexampleKernel_apply_of_mem r hr0 hr1
        (mul_circleChar_mem_ball (ρ.2 0).1 (ρ.2 0).2 θ)]
    exact heq ▸ radialMean_counterexampleKernelFun_le_one hr0 hr1 (ρ.2 0).1 (ρ.2 0).2
  have hnn : 0 ≤ ‖counterexampleKernel r hr0 hr1‖ :=
    Complex.DiskHardySpace.norm_eq_toPolydisc _ ▸ PolydiscHardy.norm_nonneg _
  calc
    ‖counterexampleKernel r hr0 hr1‖
      = (‖counterexampleKernel r hr0 hr1‖ ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
          rw [← Real.rpow_mul hnn]; norm_num
    _ ≤ (1 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hpow (by norm_num)
    _ = 1 := by norm_num

/-! ### Boundary peak geometry and divergent radial $L^{1/2}$ lower bound -/

private noncomputable def peakParam (j : ℕ) : ℝ := 1 / (2 * ((j : ℝ) + 1))

private noncomputable def peakPoint (j : ℕ) : ℂ :=
  -((1 - (peakParam j : ℂ) * Complex.I) / (1 + (peakParam j : ℂ) * Complex.I))

private noncomputable def peakAngle (j : ℕ) : ℝ := Complex.arg (peakPoint j)

private lemma peakParam_pos (j : ℕ) : 0 < peakParam j := by dsimp [peakParam]; positivity

private lemma peakParam_le_half (j : ℕ) : peakParam j ≤ 1 / 2 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])

private lemma norm_one_add_mul_I (y : ℝ) :
    ‖(1 : ℂ) + (y : ℂ) * Complex.I‖ = Real.sqrt (1 + y ^ 2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]; simp

private lemma one_add_mul_I_ne_zero (y : ℝ) : (1 : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h; simp at hre

private lemma norm_peakPoint (j : ℕ) : ‖peakPoint j‖ = 1 := by
  have hconj : (1 : ℂ) - (peakParam j : ℂ) * Complex.I =
      starRingEnd ℂ ((1 : ℂ) + (peakParam j : ℂ) * Complex.I) := by
    simp [Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
  rw [peakPoint, norm_neg, norm_div, hconj, Complex.norm_conj]
  exact div_self (norm_ne_zero_iff.mpr (one_add_mul_I_ne_zero _))

private lemma peakAngle_mem_Ioo (j : ℕ) :
    Real.pi / 2 < peakAngle j ∧ peakAngle j < Real.pi := by
  set y : ℝ := peakParam j
  have hy_pos : 0 < y := peakParam_pos j
  have hy_le : y ≤ 1 / 2 := peakParam_le_half j
  have halg : peakPoint j = (((y ^ 2 - 1) / (1 + y ^ 2) : ℝ) : ℂ) +
      (((2 * y) / (1 + y ^ 2) : ℝ) : ℂ) * Complex.I := by
    rw [peakPoint]; change -((1 - (y : ℂ) * Complex.I) / (1 + (y : ℂ) * Complex.I)) = _
    have hc : (1 : ℂ) + (y : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : 1 + y ^ 2 ≠ 0)
    push_cast
    field_simp [one_add_mul_I_ne_zero y, hc]
    ring_nf; simp [Complex.I_sq]; ring
  have hre_neg : (peakPoint j).re < 0 := by
    simp only [halg, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have him_pos : 0 < (peakPoint j).im := by
    simp only [halg, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    exact div_pos (by positivity) (by positivity)
  have hne0 : peakPoint j ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_peakPoint]; norm_num)
  have hsin_pos : 0 < Real.sin (peakAngle j) := by
    rw [peakAngle, Complex.sin_arg, norm_peakPoint, div_one]; exact him_pos
  have hcos_neg : Real.cos (peakAngle j) < 0 := by
    rw [peakAngle, Complex.cos_arg hne0, norm_peakPoint, div_one]; exact hre_neg
  have h0 : 0 ≤ peakAngle j := Complex.arg_nonneg_iff.mpr him_pos.le
  refine ⟨by by_contra hle; push Not at hle; linarith
    [Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩],
    lt_of_le_of_ne (Complex.arg_le_pi _) fun hpi ↦ by rw [hpi, Real.sin_pi] at hsin_pos; linarith⟩

private lemma exp_I_mul_peakAngle (j : ℕ) :
    Complex.exp (Complex.I * (peakAngle j : ℂ)) = peakPoint j := by
  have h := Complex.norm_mul_exp_arg_mul_I (peakPoint j)
  rwa [norm_peakPoint, Complex.ofReal_one, one_mul, mul_comm] at h

private lemma norm_one_sub_diskInvolutiveMobius_bounds (m : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (2 / 3 : ℝ) * ‖ζ - peakPoint m‖ ≤ ‖1 - diskInvolutiveMobius (counterexampleNode m) ζ‖ ∧
      ‖1 - diskInvolutiveMobius (counterexampleNode m) ζ‖ ≤ 3 * ‖ζ - peakPoint m‖ := by
  set y : ℝ := peakParam m
  have hy_pos : 0 < y := peakParam_pos m
  have hy_le : y ≤ 1 / 2 := peakParam_le_half m
  have hnorm_mul : ‖(y : ℂ) * Complex.I * ζ‖ = y := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, hζ, mul_one, mul_one,
      Real.norm_of_nonneg hy_pos.le]
  have hden_lo : (1 / 2 : ℝ) ≤ ‖1 + (y : ℂ) * Complex.I * ζ‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-((y : ℂ) * Complex.I * ζ))
    rw [sub_neg_eq_add, norm_one, norm_neg, hnorm_mul] at h; linarith
  have hden_hi : ‖1 + (y : ℂ) * Complex.I * ζ‖ ≤ 3 / 2 := by
    have h := norm_add_le (1 : ℂ) ((y : ℂ) * Complex.I * ζ)
    rw [norm_one, hnorm_mul] at h; linarith
  have hden_ne : 1 + (y : ℂ) * Complex.I * ζ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hnum_lo : (1 : ℝ) ≤ ‖1 + (y : ℂ) * Complex.I‖ :=
    norm_one_add_mul_I y ▸ Real.one_le_sqrt.mpr (by linarith [sq_nonneg y])
  have hnum_hi : ‖1 + (y : ℂ) * Complex.I‖ ≤ 3 / 2 :=
    norm_one_add_mul_I y ▸ Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have heq : 1 - diskInvolutiveMobius (counterexampleNode m) ζ =
      ((1 + (y : ℂ) * Complex.I) * (ζ - peakPoint m)) / (1 + (y : ℂ) * Complex.I * ζ) := by
    have hnode : counterexampleNode m = (y : ℂ) * Complex.I := rfl
    have hstar : starRingEnd ℂ (counterexampleNode m) = -((y : ℂ) * Complex.I) := by
      rw [hnode, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [diskInvolutiveMobius_apply, hstar, hnode, peakPoint]
    change 1 - ((y : ℂ) * Complex.I - ζ) / (1 - -((y : ℂ) * Complex.I) * ζ) =
      ((1 + (y : ℂ) * Complex.I) * (ζ - -((1 - (y : ℂ) * Complex.I) /
        (1 + (y : ℂ) * Complex.I)))) / (1 + (y : ℂ) * Complex.I * ζ)
    rw [show 1 - -((y : ℂ) * Complex.I) * ζ = 1 + (y : ℂ) * Complex.I * ζ by ring]
    field_simp [hden_ne, one_add_mul_I_ne_zero y]; ring
  rw [heq, norm_div, norm_mul]
  exact ⟨(show (2 / 3 : ℝ) * ‖ζ - peakPoint m‖ = (1 * ‖ζ - peakPoint m‖) / (3 / 2) by ring) ▸
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnum_lo (norm_nonneg _)) (by linarith)
        hden_hi,
    (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnum_hi (norm_nonneg _)) (by norm_num)
      hden_lo).trans_eq (by ring)⟩

private lemma norm_peakPoint_sub_ge {N j m : ℕ} (hj : j < N) (hm : m ≠ j) :
    4 / (9 * (N : ℝ) * ((N : ℝ) + 1)) ≤ ‖peakPoint j - peakPoint m‖ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
  have habs : 1 / (2 * (N : ℝ) * ((N : ℝ) + 1)) ≤ |peakParam j - peakParam m| := by
    have hj1_le : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
    have hj1_ne : (j : ℝ) + 1 ≠ 0 := by positivity
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · have hm1 : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      have hdiff : peakParam m - peakParam j =
          ((j : ℝ) - (m : ℝ)) / (2 * ((m : ℝ) + 1) * ((j : ℝ) + 1)) := by
        dsimp [peakParam]; field_simp [hm1_ne, hj1_ne]; ring
      rw [abs_sub_comm, abs_of_nonneg (hdiff ▸ div_nonneg (by linarith) (by positivity)), hdiff]
      exact (one_div_le_one_div_of_le (by positivity) (by nlinarith)).trans
        (div_le_div_of_nonneg_right (by linarith) (by positivity))
    · have hm1 : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
      have hdiff : peakParam j - peakParam m =
          ((m : ℝ) - (j : ℝ)) / (2 * ((j : ℝ) + 1) * ((m : ℝ) + 1)) := by
        dsimp [peakParam]; field_simp [hj1_ne, hm1_ne]; ring
      rw [abs_of_nonneg (hdiff ▸ div_nonneg (by linarith) (by positivity)), hdiff]
      have hfrac : 1 / ((N : ℝ) + 1) ≤ ((m : ℝ) - (j : ℝ)) / ((m : ℝ) + 1) :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
      calc
        1 / (2 * (N : ℝ) * ((N : ℝ) + 1)) = (1 / (2 * (N : ℝ))) * (1 / ((N : ℝ) + 1)) := by
          field_simp [hN_pos.ne', hN1_ne]
        _ ≤ (1 / (2 * ((j : ℝ) + 1))) * (((m : ℝ) - (j : ℝ)) / ((m : ℝ) + 1)) :=
            mul_le_mul (one_div_le_one_div_of_le (by positivity) (by linarith)) hfrac
              (by positivity) (by positivity)
        _ = ((m : ℝ) - (j : ℝ)) / (2 * ((j : ℝ) + 1) * ((m : ℝ) + 1)) := by
            field_simp [hj1_ne, hm1_ne]
  have hj_ne := one_add_mul_I_ne_zero (peakParam j)
  have hm_ne := one_add_mul_I_ne_zero (peakParam m)
  have hdiff : peakPoint j - peakPoint m =
      (2 * Complex.I * (((peakParam j - peakParam m : ℝ) : ℂ))) /
        ((1 + (peakParam j : ℂ) * Complex.I) * (1 + (peakParam m : ℂ) * Complex.I)) := by
    rw [peakPoint, peakPoint, neg_sub_neg, div_sub_div _ _ hm_ne hj_ne,
      mul_comm (1 + (peakParam m : ℂ) * Complex.I) (1 + (peakParam j : ℂ) * Complex.I)]
    congr 1; push_cast; ring
  have hden_le : ‖(1 + (peakParam j : ℂ) * Complex.I) * (1 + (peakParam m : ℂ) * Complex.I)‖ ≤
      9 / 4 := by
    have h1 : ‖1 + (peakParam j : ℂ) * Complex.I‖ ≤ 3 / 2 := by
      rw [norm_one_add_mul_I]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [peakParam_pos j, peakParam_le_half j]⟩
    have h2 : ‖1 + (peakParam m : ℂ) * Complex.I‖ ≤ 3 / 2 := by
      rw [norm_one_add_mul_I]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [peakParam_pos m, peakParam_le_half m]⟩
    rw [norm_mul]; nlinarith [norm_nonneg (1 + (peakParam j : ℂ) * Complex.I)]
  rw [hdiff, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  calc
    4 / (9 * (N : ℝ) * ((N : ℝ) + 1)) =
        (2 * (1 / (2 * (N : ℝ) * ((N : ℝ) + 1)))) / (9 / 4 : ℝ) := by
      field_simp [hN_pos.ne']
    _ ≤ (2 * |peakParam j - peakParam m|) /
          ‖(1 + (peakParam j : ℂ) * Complex.I) * (1 + (peakParam m : ℂ) * Complex.I)‖ :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left habs (by norm_num))
          (norm_pos_iff.mpr (mul_ne_zero hj_ne hm_ne)) hden_le

private lemma norm_exp_I_sub_exp_I_le (α β : ℝ) :
    ‖Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖ ≤ |α - β| := by
  set t : ℝ := α - β
  have hfac : Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ)) =
      Complex.exp (Complex.I * (β : ℂ)) * (Complex.exp (Complex.I * (t : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, show Complex.I * (β : ℂ) + Complex.I * (t : ℂ) =
      Complex.I * (α : ℂ) by dsimp [t]; push_cast; ring]
  rw [hfac, norm_mul, mul_comm Complex.I (β : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsq : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      sub_zero]
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h := Real.cos_two_mul' (t / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h
      linarith [Real.sin_sq_add_cos_sq (t / 2)]
    have hsin : Real.sin (t / 2) ^ 2 ≤ |t| ^ 2 / 4 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := t / 2)) 2
      rw [sq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), div_pow] at h1; linarith
    calc
      (Real.cos t - 1) * (Real.cos t - 1) + Real.sin t * Real.sin t
        = 2 - 2 * Real.cos t := by nlinarith [Real.sin_sq_add_cos_sq t]
      _ = 4 * Real.sin (t / 2) ^ 2 := by rw [hcos]; ring
      _ ≤ 4 * (|t| ^ 2 / 4) := by linarith
      _ = |t| ^ 2 := by ring
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (t : ℂ)) - 1), abs_nonneg t]

private lemma peakInterval_subset_Icc {N : ℕ} (hN : 1 ≤ N) {δ : ℝ}
    (hδ_le : δ ≤ 1 / (9 * (N : ℝ) * ((N : ℝ) + 1))) (j : ℕ) :
    Set.Icc (peakAngle j - δ) (peakAngle j + δ) ⊆ Set.Icc (0 : ℝ) (2 * Real.pi) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hδ_lt : δ < 1 / 2 := lt_of_le_of_lt hδ_le
    ((one_div_le_one_div_of_le (by norm_num) (by nlinarith : (18 : ℝ) ≤ _)).trans_lt (by norm_num))
  obtain ⟨hgt, hlt⟩ := peakAngle_mem_Ioo j
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  exact fun _ hθ ↦ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

private lemma peakInterval_pairwiseDisjoint {N : ℕ} {δ : ℝ}
    (hδ_le : δ ≤ 1 / (9 * (N : ℝ) * ((N : ℝ) + 1))) :
    (Finset.range N : Set ℕ).Pairwise
      (Function.onFun Disjoint fun j ↦ Set.Icc (peakAngle j - δ) (peakAngle j + δ)) := by
  intro j hj m hm hjm
  rw [Finset.mem_coe, Finset.mem_range] at hj hm
  rw [Function.onFun, Set.disjoint_left]
  intro θ hθj hθm
  let u : ℝ := 1 / (9 * (N : ℝ) * ((N : ℝ) + 1))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  have hu : 0 < u := by dsimp [u]; positivity
  have h4 : 4 * u ≤ 2 * u := calc
    4 * u = 4 / (9 * (N : ℝ) * ((N : ℝ) + 1)) := by dsimp [u]; ring
    _ ≤ ‖peakPoint j - peakPoint m‖ := norm_peakPoint_sub_ge hj (Ne.symm hjm)
    _ = ‖Complex.exp (Complex.I * (peakAngle j : ℂ)) -
          Complex.exp (Complex.I * (peakAngle m : ℂ))‖ := by
        rw [exp_I_mul_peakAngle, exp_I_mul_peakAngle]
    _ ≤ |peakAngle j - peakAngle m| := norm_exp_I_sub_exp_I_le _ _
    _ ≤ 2 * δ := abs_le.mpr ⟨by linarith [hθj.2, hθm.1], by linarith [hθj.1, hθm.2]⟩
    _ ≤ 2 * u := by linarith [hδ_le]
  linarith

private noncomputable def counterexampleImageFun (r : ℝ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, (counterexampleWeight m : ℂ) *
    counterexampleKernelFun r (diskInvolutiveMobius (counterexampleNode m) z)

private lemma norm_diskInvolutiveMobius_le_one (m : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖diskInvolutiveMobius (counterexampleNode m) z‖ ≤ 1 := by
  have hden := one_sub_star_mul_ne_zero (counterexampleNode_mem_ball m) hz
  have hwm := mem_ball_zero_iff.mp (counterexampleNode_mem_ball m)
  have hz_le := mem_closedBall_zero_iff.mp hz
  have hsq : 0 ≤ 1 - ‖diskInvolutiveMobius (counterexampleNode m) z‖ ^ 2 := by
    rw [one_sub_norm_sq_diskInvolutiveMobius hden]
    exact div_nonneg (mul_nonneg (by nlinarith [norm_nonneg (counterexampleNode m)])
      (by nlinarith [norm_nonneg z])) (sq_nonneg _)
  nlinarith [norm_nonneg (diskInvolutiveMobius (counterexampleNode m) z)]

private lemma norm_counterexampleKernelFun_comp_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖counterexampleKernelFun r (diskInvolutiveMobius (counterexampleNode m) z)‖ ≤
      (1 - r ^ 2) ^ 2 / (1 - r) ^ 4 := by
  have hden_ge : 1 - r ≤ ‖1 - (r : ℂ) * diskInvolutiveMobius (counterexampleNode m) z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * diskInvolutiveMobius (counterexampleNode m) z)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0] at htri
    nlinarith [norm_diskInvolutiveMobius_le_one m hz]
  have hden_pos : 0 < 1 - r := sub_pos.mpr hr1
  rw [counterexampleKernelFun_apply, norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg (1 - r ^ 2))]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hden_pos 4)
    (pow_le_pow_left₀ hden_pos.le hden_ge 4)

private lemma continuousOn_counterexampleImageFun {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ContinuousOn (counterexampleImageFun r) (closedBall (0 : ℂ) 1) := by
  refine continuousOn_tsum (fun m ↦ ?_)
    (summable_counterexampleWeight.mul_right ((1 - r ^ 2) ^ 2 / (1 - r) ^ 4)) fun m z hz ↦ ?_
  · have hφ_cont : ContinuousOn (diskInvolutiveMobius (counterexampleNode m))
        (closedBall (0 : ℂ) 1) := by
      rw [diskInvolutiveMobius_def]
      exact ((continuousOn_const (c := counterexampleNode m)).sub continuousOn_id).div
        ((continuousOn_const (c := (1 : ℂ))).sub
          ((continuousOn_const (c := starRingEnd ℂ (counterexampleNode m))).mul continuousOn_id))
        fun z hz ↦ one_sub_star_mul_ne_zero (counterexampleNode_mem_ball m) hz
    refine continuousOn_const.mul ((continuousOn_const (c := (((1 - r ^ 2) ^ 2 : ℝ) : ℂ))).div
      (((continuousOn_const (c := (1 : ℂ))).sub
        ((continuousOn_const (c := (r : ℂ))).mul hφ_cont)).pow 4) fun z hz ↦ ?_)
    have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * diskInvolutiveMobius (counterexampleNode m) z)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0] at htri
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    exact pow_ne_zero 4 (norm_ne_zero_iff.mp (by nlinarith [norm_diskInvolutiveMobius_le_one m hz]))
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (counterexampleWeight_nonneg m)]
    exact mul_le_mul_of_nonneg_left (norm_counterexampleKernelFun_comp_le hr0 hr1 m hz)
      (counterexampleWeight_nonneg m)

private lemma hausdorffOpVal_muCounterexample_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    hausdorffOpVal (fun _ ↦ 1) muCounterexample (counterexampleKernel r hr0 hr1) z =
      counterexampleImageFun r z := by
  have hsum : Summable (fun m ↦
      ‖(1 : ℂ) * counterexampleKernel r hr0 hr1
        (diskInvolutiveMobius (counterexampleNode m) z)‖ * counterexampleWeight m) := by
    refine (summable_counterexampleWeight.mul_right ((1 - r ^ 2) ^ 2 / (1 - r) ^ 4)).of_nonneg_of_le
      (fun m ↦ mul_nonneg (norm_nonneg _) (counterexampleWeight_nonneg m)) fun m ↦ ?_
    have hφ_mem := mapsTo_diskInvolutiveMobius (counterexampleNode_mem_ball m) hz
    rw [one_mul, counterexampleKernel_apply_of_mem r hr0 hr1 hφ_mem, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (norm_counterexampleKernelFun_comp_le hr0 hr1 m (ball_subset_closedBall hz))
      (counterexampleWeight_nonneg m)
  rw [muCounterexample_def,
    @hausdorffOpVal_sum_dirac (fun _ ↦ 1) counterexampleNode counterexampleNode_mem_ball
      counterexampleWeight counterexampleWeight_nonneg (counterexampleKernel r hr0 hr1) z hsum,
    discreteHausdorffOpVal_apply, counterexampleImageFun]
  congr 1; ext m
  rw [one_mul, counterexampleKernel_apply_of_mem r hr0 hr1
    (mapsTo_diskInvolutiveMobius (counterexampleNode_mem_ball m) hz)]

private lemma norm_counterexampleImageFun_on_peakInterval_ge {N : ℕ} (hN : 1 ≤ N)
    {r : ℝ} (h1r_eq : 1 - r = 1 / (54 * (N : ℝ) ^ 2 * ((N : ℝ) + 1)))
    {j : ℕ} (hj : j < N) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (peakAngle j - (1 - r) / 6) (peakAngle j + (1 - r) / 6)) :
    (2 * Real.sqrt 2 / 9) * ((j : ℝ) + 1)⁻¹ * (1 - r)⁻¹ ≤
      ‖counterexampleImageFun r (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ (1 / 2 : ℝ) := by
  set δ : ℝ := (1 - r) / 6
  set ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  let u : ℝ := 1 / (9 * (N : ℝ) * ((N : ℝ) + 1))
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have h1r_pos : 0 < 1 - r := by rw [h1r_eq]; positivity
  have hr_half : (1 / 2 : ℝ) ≤ r := by
    have h1 := one_div_le_one_div_of_le (by norm_num)
      (by nlinarith : (2 : ℝ) ≤ 54 * (N : ℝ) ^ 2 * ((N : ℝ) + 1))
    linarith
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by linarith
  have hδ_le : δ ≤ u := by
    rw [show δ = (1 - r) / 6 by rfl, h1r_eq, div_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp [ζ]; rw [mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]
  have hζ_mem : ζ ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff, hζ_norm]
  have hζ_dist : ‖ζ - peakPoint j‖ ≤ δ := calc
    ‖ζ - peakPoint j‖ = ‖Complex.exp (Complex.I * (θ : ℂ)) -
        Complex.exp (Complex.I * (peakAngle j : ℂ))‖ := by rw [exp_I_mul_peakAngle]
    _ ≤ |θ - peakAngle j| := norm_exp_I_sub_exp_I_le θ (peakAngle j)
    _ ≤ δ := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hdiag : (16 / 81 : ℝ) * (1 - r) ^ (-2 : ℤ) ≤
      ‖counterexampleKernelFun r (diskInvolutiveMobius (counterexampleNode j) ζ)‖ := by
    have hbd := (norm_one_sub_diskInvolutiveMobius_bounds j hζ_norm).2
    have hden_le : ‖1 - (r : ℂ) * diskInvolutiveMobius (counterexampleNode j) ζ‖ ≤
        (3 / 2 : ℝ) * (1 - r) := by
      have hsplit : 1 - (r : ℂ) * diskInvolutiveMobius (counterexampleNode j) ζ =
          ((1 - r : ℝ) : ℂ) + (r : ℂ) * (1 - diskInvolutiveMobius (counterexampleNode j) ζ) := by
        push_cast; ring
      have hr_mul := mul_le_mul hr1.le hbd (norm_nonneg _) zero_le_one
      calc
        ‖1 - (r : ℂ) * diskInvolutiveMobius (counterexampleNode j) ζ‖
          ≤ ‖((1 - r : ℝ) : ℂ)‖ +
              ‖(r : ℂ) * (1 - diskInvolutiveMobius (counterexampleNode j) ζ)‖ :=
            hsplit ▸ norm_add_le _ _
        _ = (1 - r) + r * ‖1 - diskInvolutiveMobius (counterexampleNode j) ζ‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1r_pos.le,
              Complex.norm_real, Real.norm_of_nonneg hr0]
        _ ≤ (1 - r) + 3 * δ := by linarith
        _ = (3 / 2 : ℝ) * (1 - r) := by dsimp [δ]; ring
    have hden_pos : 0 < ‖1 - (r : ℂ) * diskInvolutiveMobius (counterexampleNode j) ζ‖ := by
      have htri :=
        norm_sub_norm_le (1 : ℂ) ((r : ℂ) * diskInvolutiveMobius (counterexampleNode j) ζ)
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0] at htri
      nlinarith [norm_diskInvolutiveMobius_le_one j hζ_mem]
    rw [counterexampleKernelFun_apply, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg (1 - r ^ 2))]
    calc
      (16 / 81 : ℝ) * (1 - r) ^ (-2 : ℤ) = (1 - r) ^ 2 / ((3 / 2 : ℝ) * (1 - r)) ^ 4 := by
        rw [zpow_neg, zpow_two]; field_simp [h1r_pos.ne']; ring
      _ ≤ (1 - r ^ 2) ^ 2 / ‖1 - (r : ℂ) * diskInvolutiveMobius (counterexampleNode j) ζ‖ ^ 4 :=
          div_le_div₀ (sq_nonneg _) (sq_le_sq' (by nlinarith) (by nlinarith))
            (pow_pos hden_pos 4) (pow_le_pow_left₀ hden_pos.le hden_le 4)
  let A : ℝ := 4 * 18 ^ 4 * (N : ℝ) ^ 4 * ((N : ℝ) + 1) ^ 4
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hoff : ∀ m : ℕ, m ≠ j →
      ‖counterexampleKernelFun r (diskInvolutiveMobius (counterexampleNode m) ζ)‖ ≤
        A * (1 - r) ^ 2 := fun m hm ↦ by
    have htri := norm_sub_norm_le (peakPoint j - peakPoint m) (peakPoint j - ζ)
    rw [show (peakPoint j - peakPoint m) - (peakPoint j - ζ) = ζ - peakPoint m by ring,
      norm_sub_rev (peakPoint j) ζ] at htri
    have hsep : 4 * u ≤ ‖peakPoint j - peakPoint m‖ :=
      (show 4 * u = 4 / (9 * (N : ℝ) * ((N : ℝ) + 1)) by dsimp [u]; ring) ▸
        norm_peakPoint_sub_ge hj hm
    have hζm : 3 * u ≤ ‖ζ - peakPoint m‖ := by linarith
    have hφm : 2 * u ≤ ‖1 - diskInvolutiveMobius (counterexampleNode m) ζ‖ := by
      linarith [(norm_one_sub_diskInvolutiveMobius_bounds m hζ_norm).1]
    have h1r_small : 1 - r ≤ u / 2 := by
      rw [h1r_eq, show u / 2 = 1 / (18 * (N : ℝ) * ((N : ℝ) + 1)) by
        dsimp [u]; field_simp [hN_pos.ne', hN1_ne]; ring]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hden_ge : u / 2 ≤ ‖1 - (r : ℂ) * diskInvolutiveMobius (counterexampleNode m) ζ‖ := by
      have hsplit : 1 - (r : ℂ) * diskInvolutiveMobius (counterexampleNode m) ζ =
          (r : ℂ) * (1 - diskInvolutiveMobius (counterexampleNode m) ζ) + ((1 - r : ℝ) : ℂ) := by
        push_cast; ring
      have htri' := norm_sub_norm_le ((r : ℂ) * (1 - diskInvolutiveMobius (counterexampleNode m) ζ))
        (-((1 - r : ℝ) : ℂ))
      rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_of_nonneg h1r_pos.le,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, ← hsplit] at htri'
      have hrφ : u ≤ r * ‖1 - diskInvolutiveMobius (counterexampleNode m) ζ‖ :=
        (show u = (1 / 2) * (2 * u) by ring) ▸ mul_le_mul hr_half hφm (by positivity) hr0
      linarith
    have hnum_le : (1 - r ^ 2) ^ 2 ≤ 4 * (1 - r) ^ 2 := by
      have h1 : 0 ≤ 1 - r ^ 2 := by nlinarith
      have h2 : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith
      calc (1 - r ^ 2) ^ 2 ≤ (2 * (1 - r)) ^ 2 := by gcongr
        _ = 4 * (1 - r) ^ 2 := by ring
    rw [counterexampleKernelFun_apply, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg (1 - r ^ 2))]
    calc
      (1 - r ^ 2) ^ 2 / ‖1 - (r : ℂ) * diskInvolutiveMobius (counterexampleNode m) ζ‖ ^ 4
        ≤ (4 * (1 - r) ^ 2) / (u / 2) ^ 4 :=
          div_le_div₀ (by positivity) hnum_le (pow_pos (by positivity) 4)
            (pow_le_pow_left₀ (by positivity) hden_ge 4)
      _ = A * (1 - r) ^ 2 := by dsimp [A, u]; field_simp [hN_pos.ne', hN1_ne]; ring
  let t : ℕ → ℂ := fun m ↦ (counterexampleWeight m : ℂ) *
    counterexampleKernelFun r (diskInvolutiveMobius (counterexampleNode m) ζ)
  have ht_sum : Summable t :=
    (summable_counterexampleWeight.mul_right ((1 - r ^ 2) ^ 2 / (1 - r) ^ 4)).of_norm_bounded
      fun m ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (counterexampleWeight_nonneg m)]
        exact mul_le_mul_of_nonneg_left (norm_counterexampleKernelFun_comp_le hr0 hr1 m hζ_mem)
          (counterexampleWeight_nonneg m)
  have htail_bound : ∀ m : ℕ, ‖if m = j then (0 : ℂ) else t m‖ ≤
      counterexampleWeight m * (A * (1 - r) ^ 2) := fun m ↦ by
    by_cases hm : m = j
    · simp only [hm, ↓reduceIte, norm_zero]
      exact mul_nonneg (counterexampleWeight_nonneg j) (mul_nonneg hA (sq_nonneg _))
    · simp only [hm, ↓reduceIte, t, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (counterexampleWeight_nonneg m)]
      exact mul_le_mul_of_nonneg_left (hoff m hm) (counterexampleWeight_nonneg m)
  have htail_sum : Summable (fun m ↦ ‖if m = j then (0 : ℂ) else t m‖) :=
    (summable_counterexampleWeight.mul_right (A * (1 - r) ^ 2)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) htail_bound
  have htail_le : ‖∑' m : ℕ, (if m = j then (0 : ℂ) else t m)‖ ≤
      (8 / 81 : ℝ) * counterexampleWeight j * (1 - r) ^ (-2 : ℤ) := by
    have h2 : ∑' m : ℕ, ‖if m = j then (0 : ℂ) else t m‖ ≤
        (∑' m : ℕ, counterexampleWeight m) * (A * (1 - r) ^ 2) := by
      have hts := htail_sum.tsum_le_tsum htail_bound (summable_counterexampleWeight.mul_right _)
      rwa [tsum_mul_right] at hts
    have hcj : 1 / (N : ℝ) ^ 2 ≤ counterexampleWeight j := by
      rw [counterexampleWeight_apply]
      have hj1 : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hnum_calc : 2 * (A * (1 - r) ^ 4) ≤ (8 / 81 : ℝ) / (N : ℝ) ^ 2 := by
      have hcalc : 2 * (A * (1 - r) ^ 4) = 8 / 81 / (N : ℝ) ^ 4 := by
        dsimp [A]; rw [h1r_eq]; field_simp [hN_pos.ne', hN1_ne]; ring
      rw [hcalc]
      have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    calc
      ‖∑' m : ℕ, (if m = j then (0 : ℂ) else t m)‖ ≤
          ∑' m : ℕ, ‖if m = j then (0 : ℂ) else t m‖ := norm_tsum_le_tsum_norm htail_sum
      _ ≤ (∑' m : ℕ, counterexampleWeight m) * (A * (1 - r) ^ 2) := h2
      _ ≤ 2 * (A * (1 - r) ^ 2) := mul_le_mul_of_nonneg_right tsum_counterexampleWeight_le
          (mul_nonneg hA (sq_nonneg _))
      _ ≤ (8 / 81 : ℝ) * counterexampleWeight j * (1 - r) ^ (-2 : ℤ) := by
          rw [show (1 - r) ^ (-2 : ℤ) = ((1 - r) ^ 2)⁻¹ by rw [zpow_neg]; norm_cast,
            le_mul_inv_iff₀ (sq_pos_of_pos h1r_pos)]
          calc
            2 * (A * (1 - r) ^ 2) * (1 - r) ^ 2 = 2 * (A * (1 - r) ^ 4) := by ring
            _ ≤ (8 / 81 : ℝ) * (1 / (N : ℝ) ^ 2) := by rw [← div_eq_mul_one_div]; exact hnum_calc
            _ ≤ (8 / 81 : ℝ) * counterexampleWeight j := by gcongr
  have hmain_ge : (8 / 81 : ℝ) * counterexampleWeight j * (1 - r) ^ (-2 : ℤ) ≤
      ‖counterexampleImageFun r ζ‖ := by
    change _ ≤ ‖∑' m : ℕ, t m‖
    rw [ht_sum.tsum_eq_add_tsum_ite j]
    have htri := norm_sub_norm_le (t j) (-(∑' m : ℕ, if m = j then (0 : ℂ) else t m))
    rw [sub_neg_eq_add, norm_neg] at htri
    have htj : counterexampleWeight j * ((16 / 81 : ℝ) * (1 - r) ^ (-2 : ℤ)) ≤ ‖t j‖ := by
      dsimp [t]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (counterexampleWeight_nonneg j)]
      exact mul_le_mul_of_nonneg_left hdiag (counterexampleWeight_nonneg j)
    linarith
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hrpow_eq : ((8 / 81 : ℝ) * counterexampleWeight j * (1 - r) ^ (-2 : ℤ)) ^ (1 / 2 : ℝ) =
      (2 * Real.sqrt 2 / 9) * ((j : ℝ) + 1)⁻¹ * (1 - r)⁻¹ := by
    rw [← Real.sqrt_eq_rpow, counterexampleWeight_apply,
      show (1 - r) ^ (-2 : ℤ) = ((1 - r) ^ 2)⁻¹ by rw [zpow_neg]; norm_cast,
      show (8 / 81 : ℝ) * (1 / ((j : ℝ) + 1) ^ 2) * ((1 - r) ^ 2)⁻¹ =
        (2 ^ 2 * 2) * (9 * ((j : ℝ) + 1) * (1 - r))⁻¹ ^ 2 by
        field_simp [hj1_pos.ne', h1r_pos.ne']; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
      Real.sqrt_sq (by positivity)]
    field_simp [hj1_pos.ne', h1r_pos.ne']
  exact hrpow_eq ▸ Real.rpow_le_rpow
    (mul_nonneg (mul_nonneg (by norm_num) (counterexampleWeight_nonneg j))
      (zpow_nonneg h1r_pos.le _))
    hmain_ge (by norm_num)

/-- Divergence of the radial $L^{1/2}$ means of $\mathcal{H}_{1,\mu} k_r$ on the unit-norm
reproducing kernel family $k_r \in H^{1/2}(\mathbb{D})$. -/
theorem forall_exists_counterexampleKernel_radialMean_gt :
    ∀ M : ℝ, ∃ (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (ρ : ℝ),
      ρ ∈ Set.Ico (0 : ℝ) 1 ∧
      M < Complex.DiskHardySpace.radialMean (1 / 2)
        (hausdorffOpVal (fun _ ↦ 1) muCounterexample (counterexampleKernel r hr0 hr1)) ρ := by
  intro M
  have hc_pos : 0 < Real.sqrt 2 / (27 * Real.pi) := by positivity
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((Filter.Tendsto.const_mul_atTop hc_pos
      Real.tendsto_sum_range_one_div_nat_succ_atTop).eventually_gt_atTop (max M 0))
  let N : ℕ := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right N₀ 1
  have hN_sum := hN₀ N (le_max_left N₀ 1)
  let r : ℝ := 1 - 1 / (54 * (N : ℝ) ^ 2 * ((N : ℝ) + 1))
  have h1r_eq : 1 - r = 1 / (54 * (N : ℝ) ^ 2 * ((N : ℝ) + 1)) := by dsimp [r]; ring
  have h1r_pos : 0 < 1 - r := by rw [h1r_eq]; positivity
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hr0 : 0 ≤ r := by
    linarith [one_div_le_one_div_of_le (by norm_num)
      (by nlinarith : (2 : ℝ) ≤ 54 * (N : ℝ) ^ 2 * ((N : ℝ) + 1))]
  have hr1 : r < 1 := by linarith
  let δ : ℝ := (1 - r) / 6
  have hδ_le : δ ≤ 1 / (9 * (N : ℝ) * ((N : ℝ) + 1)) := by
    rw [show δ = (1 - r) / 6 by rfl, h1r_eq, div_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  let F : ℂ → ℂ := counterexampleImageFun r
  have hF_cont := continuousOn_counterexampleImageFun hr0 hr1
  let G : ℂ → ℝ := fun z ↦ ‖F z‖ ^ (1 / 2 : ℝ)
  have hG_cont : ContinuousOn G (closedBall (0 : ℂ) 1) :=
    hF_cont.norm.rpow_const fun _ _ ↦ Or.inr (by norm_num)
  let g : ℝ → ℝ := fun θ ↦ G (Complex.exp (Complex.I * (θ : ℂ)))
  have hg_cont : Continuous g := hG_cont.comp_continuous
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)) fun θ ↦ by
      rw [mem_closedBall_zero_iff, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]
  let I : ℕ → Set ℝ := fun j ↦ Set.Icc (peakAngle j - δ) (peakAngle j + δ)
  have hsub_ge : (∑ j ∈ Finset.range N, (2 * Real.sqrt 2 / 27) * (1 / ((j : ℝ) + 1))) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hint_Icc : IntegrableOn g (Set.Icc (0 : ℝ) (2 * Real.pi)) volume :=
      hg_cont.continuousOn.integrableOn_Icc
    have hint_j : ∀ j ∈ Finset.range N, IntegrableOn g (I j) volume :=
      fun _ _ ↦ hg_cont.continuousOn.integrableOn_Icc
    have hunion : (⋃ j ∈ Finset.range N, I j) ⊆ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      Set.iUnion₂_subset fun j _ ↦ peakInterval_subset_Icc hN1 hδ_le j
    have hmono := MeasureTheory.setIntegral_mono_set hint_Icc
      (Eventually.of_forall fun θ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Eventually.of_forall fun θ hθ ↦ hunion hθ)
    rw [MeasureTheory.integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Icc)
      (peakInterval_pairwiseDisjoint hδ_le) hint_j] at hmono
    refine le_trans (Finset.sum_le_sum fun j hj ↦ ?_) hmono
    have hconst_int : ∫ _ in I j, (2 * Real.sqrt 2 / 9) * ((j : ℝ) + 1)⁻¹ * (1 - r)⁻¹ =
        (2 * Real.sqrt 2 / 27) * (1 / ((j : ℝ) + 1)) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by dsimp [δ]; linarith),
        show peakAngle j + δ - (peakAngle j - δ) = (1 - r) / 3 by dsimp [δ]; ring]
      field_simp [h1r_pos.ne']; ring
    rw [← hconst_int]
    exact MeasureTheory.setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hint_j j hj) measurableSet_Icc fun θ hθ ↦
        norm_counterexampleImageFun_on_peakInterval_ge hN1 h1r_eq (Finset.mem_range.mp hj) hθ
  let L : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ
  have hL_gt : M < L := by
    have h1 := mul_le_mul_of_nonneg_left hsub_ge (inv_nonneg.mpr Real.two_pi_pos.le)
    have h2 : (2 * Real.pi)⁻¹ *
        ∑ j ∈ Finset.range N, (2 * Real.sqrt 2 / 27) * (1 / ((j : ℝ) + 1)) =
        (Real.sqrt 2 / (27 * Real.pi)) * ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) := by
      rw [← Finset.mul_sum, ← mul_assoc,
        show (2 * Real.pi)⁻¹ * (2 * Real.sqrt 2 / 27) = Real.sqrt 2 / (27 * Real.pi) by
          field_simp [Real.pi_ne_zero]]
    linarith [le_max_left M 0]
  let ε : ℝ := L - M
  obtain ⟨η, hη, hη_unif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hG_cont)
    (ε / 2) (half_pos (sub_pos.mpr hL_gt))
  let ρ : ℝ := 1 - min (1 / 2) (η / 2)
  have hρ0 : 0 ≤ ρ := by linarith [min_le_left (1 / 2 : ℝ) (η / 2)]
  have hρ1 : ρ < 1 := by linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hη)]
  have h1ρ : 1 - ρ < η := by linarith [min_le_right (1 / 2 : ℝ) (η / 2)]
  refine ⟨r, hr0, hr1, ρ, ⟨hρ0, hρ1⟩, ?_⟩
  rw [Complex.DiskHardySpace.radialMean_eq_intervalIntegral]
  have hρζ_ball : ∀ θ : ℝ, (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ ball (0 : ℂ) 1 :=
    fun θ ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0,
        mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ1
  have hpt_diff : ∀ θ : ℝ, g θ - ε / 2 ≤
      ‖hausdorffOpVal (fun _ ↦ 1) muCounterexample (counterexampleKernel r hr0 hr1)
        ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ (1 / 2 : ℝ) := fun θ ↦ by
    have hζ_mem : Complex.exp (Complex.I * (θ : ℂ)) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]
    have hdist : dist (Complex.exp (Complex.I * (θ : ℂ)))
        ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) < η := by
      rw [dist_eq_norm, show Complex.exp (Complex.I * (θ : ℂ)) -
          (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
          ((1 - ρ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hρ1.le),
        mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact h1ρ
    have hG_dist := hη_unif _ hζ_mem _ (ball_subset_closedBall (hρζ_ball θ)) hdist
    rw [Real.dist_eq, abs_lt] at hG_dist
    rw [hausdorffOpVal_muCounterexample_eq hr0 hr1 (hρζ_ball θ)]
    change g θ - ε / 2 ≤ G ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    linarith [hG_dist.2]
  have hcont_ρ : Continuous (fun θ : ℝ ↦
      ‖hausdorffOpVal (fun _ ↦ 1) muCounterexample (counterexampleKernel r hr0 hr1)
        ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ (1 / 2 : ℝ)) := by
    rw [show (fun θ : ℝ ↦ ‖hausdorffOpVal (fun _ ↦ 1) muCounterexample
          (counterexampleKernel r hr0 hr1) ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^
          (1 / 2 : ℝ)) = fun θ : ℝ ↦ G ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) from
      funext fun θ ↦ by rw [hausdorffOpVal_muCounterexample_eq hr0 hr1 (hρζ_ball θ)]]
    exact hG_cont.comp_continuous (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))) fun θ ↦
      ball_subset_closedBall (hρζ_ball θ)
  have hint_mono :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ - ε / 2)) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖hausdorffOpVal (fun _ ↦ 1) muCounterexample (counterexampleKernel r hr0 hr1)
            ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ (1 / 2 : ℝ) :=
    intervalIntegral.integral_mono_on Real.two_pi_pos.le
      ((hg_cont.sub continuous_const).intervalIntegrable _ _)
      (hcont_ρ.intervalIntegrable _ _) fun θ _ ↦ hpt_diff θ
  rw [intervalIntegral.integral_sub (hg_cont.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_mono
  have hmul := mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr Real.two_pi_pos.le)
  rw [show (2 * Real.pi)⁻¹ * ((∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) - (2 * Real.pi) * (ε / 2)) =
    L - ε / 2 by dsimp [L]; field_simp [Real.two_pi_pos.ne']] at hmul
  dsimp [ε] at hmul; linarith

/-! ### Failure of boundedness on $H^{1/2}(\mathbb{D})$ -/

/-- Failure of the uniform radial $L^{1/2}$-mean ratio bound for $\mathcal{H}_{1,\mu}$ on
`Complex.DiskHardySpace (1 / 2)`. -/
theorem not_exists_radialMean_bound_muCounterexample :
    ¬ ∃ C : ℝ, ∀ f : Complex.DiskHardySpace (1 / 2), ∀ r ∈ Set.Ico (0 : ℝ) 1,
      Complex.DiskHardySpace.radialMean (1 / 2)
        (hausdorffOpVal (fun _ ↦ 1) muCounterexample f) r ≤ C * ‖f‖ ^ (1 / 2 : ℝ) := by
  rintro ⟨C, hC⟩
  obtain ⟨r, hr0, hr1, ρ, hρ, hgt⟩ :=
    forall_exists_counterexampleKernel_radialMean_gt (max C 0)
  have hle := hC (counterexampleKernel r hr0 hr1) ρ hρ
  have hnn : 0 ≤ ‖counterexampleKernel r hr0 hr1‖ :=
    Complex.DiskHardySpace.norm_eq_toPolydisc _ ▸ PolydiscHardy.norm_nonneg _
  have hnorm_le : ‖counterexampleKernel r hr0 hr1‖ ^ (1 / 2 : ℝ) ≤ 1 :=
    (Real.rpow_le_rpow hnn (norm_counterexampleKernel_le_one r hr0 hr1)
      (by norm_num)).trans_eq (Real.one_rpow _)
  have hbound : C * ‖counterexampleKernel r hr0 hr1‖ ^ (1 / 2 : ℝ) ≤ max C 0 := by
    rcases le_or_gt C 0 with hC0 | hC0
    · exact (mul_nonpos_of_nonpos_of_nonneg hC0 (Real.rpow_nonneg hnn _)).trans (le_max_right C 0)
    · exact (mul_le_mul_of_nonneg_left hnorm_le hC0.le).trans
        (by rw [mul_one]; exact le_max_left C 0)
  linarith

/-- Counterexample showing that $\mathcal{H}_{1,\mu}$ is not bounded on
`Complex.DiskHardySpace (1 / 2)` despite satisfying $K(w)/(1 - |w|)^2 \in L^1(\mu)$. -/
theorem not_isBoundedHausdorffOnHardy_muCounterexample :
    ¬ IsBoundedHausdorffOnHardy (1 / 2) (fun _ ↦ 1) muCounterexample := by
  rintro ⟨hmapping, C, hC0, hC⟩
  refine not_exists_radialMean_bound_muCounterexample ⟨C ^ (1 / 2 : ℝ), fun f r hr ↦ ?_⟩
  obtain ⟨hdiff, hbd⟩ := hmapping f
  let Tf : Complex.DiskHardySpace (1 / 2) :=
    Complex.DiskHardySpace.mkOfDifferentiableOn (hausdorffOpVal (fun _ ↦ 1) muCounterexample f)
      hdiff hbd
  have hrad_eq : Complex.DiskHardySpace.radialMean (1 / 2)
      (hausdorffOpVal (fun _ ↦ 1) muCounterexample f) r =
      Complex.DiskHardySpace.radialMean (1 / 2) Tf r := by
    rw [Complex.DiskHardySpace.radialMean_def, Complex.DiskHardySpace.radialMean_def]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
      dsimp only [Tf]; rw [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _
        (mul_circleChar_mem_ball hr.1 hr.2 θ)])
  have hTf_le := radialMean_le_norm_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2) Tf hr
  have hTf_nn : 0 ≤ ‖Tf‖ :=
    Complex.DiskHardySpace.norm_eq_toPolydisc _ ▸ PolydiscHardy.norm_nonneg _
  have hf_nn : 0 ≤ ‖f‖ :=
    Complex.DiskHardySpace.norm_eq_toPolydisc _ ▸ PolydiscHardy.norm_nonneg _
  have hTf_rpow : ‖Tf‖ ^ (1 / 2 : ℝ) ≤ C ^ (1 / 2 : ℝ) * ‖f‖ ^ (1 / 2 : ℝ) :=
    (Real.rpow_le_rpow hTf_nn (hC f hdiff hbd) (by norm_num)).trans_eq (Real.mul_rpow hC0 hf_nn)
  linarith

end Papers.arxiv_2101_05227
