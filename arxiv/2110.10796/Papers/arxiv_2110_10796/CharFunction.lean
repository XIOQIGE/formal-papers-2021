module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yoav A. Gath, "Distribution and Moments of the Error Term in the Lattice Point Counting Problem
for 3-Dimensional Cygan-Korányi Balls", arXiv:2110.10796 (v1), https://arxiv.org/abs/2110.10796.
Original paper copyright (c) 2021 Yoav A. Gath, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2110_10796/README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2110_10796.SawtoothMeanSquare

import PaperLib.NumberTheory.Real.Besicovitch
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Papers.arxiv_2110_10796.ArithmeticBounds
import Papers.arxiv_2110_10796.CircleArithmeticTails
import Papers.arxiv_2110_10796.DiophantineEquidist
import Papers.arxiv_2110_10796.SquarefreeMeanSquare

/-!
# Characteristic Functions and Proposition 3 (I)

Defines $\mathfrak{M}_X(\alpha; M)$, $\Phi_{1,m}(\alpha)$, $\mathfrak{M}(\alpha; M)$, and
$\Phi_1(\alpha)$ from Section 4 of `arXiv:2110.10796v1`, and proves Proposition 3 (I)
(``–``): dyadic equidistribution convergence of
$\mathfrak{M}_X(\alpha; M)$, holomorphy and compact-uniform infinite-product convergence of
$\Phi_1(\alpha)$, and the global upper bound on $|\Phi_1(\alpha)|$ for large $|\alpha|$.

## Main declarations

* `Papers.arxiv_2110_10796.finiteApproxCharFun`,
  `Papers.arxiv_2110_10796.componentCharFun`,
  `Papers.arxiv_2110_10796.partialCharFun`,
  `Papers.arxiv_2110_10796.limitingCharFun`:
  $\mathfrak{M}_X(\alpha; M)$, $\Phi_{1,m}(\alpha)$, $\mathfrak{M}(\alpha; M)$, and
  $\Phi_1(\alpha)$.
* `Papers.arxiv_2110_10796.tendsto_finiteApproxCharFun`:
  $\lim_{X \to \infty} \mathfrak{M}_X(\alpha; M) = \mathfrak{M}(\alpha; M)$ (``).
* `Papers.arxiv_2110_10796.differentiable_componentCharFun`,
  `Papers.arxiv_2110_10796.summable_norm_componentCharFun_sub_one`,
  `Papers.arxiv_2110_10796.hasProd_componentCharFun`,
  `Papers.arxiv_2110_10796.tendstoUniformlyOn_partialCharFun`,
  `Papers.arxiv_2110_10796.differentiable_limitingCharFun`:
  absolute and compact-uniform product convergence and entireness of $\Phi_1$.
* `Papers.arxiv_2110_10796.wigertThetaConst`,
  `Papers.arxiv_2110_10796.wigertExponent`,
  `Papers.arxiv_2110_10796.charFunDecayConst`,
  `Papers.arxiv_2110_10796.exists_norm_limitingCharFun_le`:
  $\theta(x) = 1 - c / \log\log x$, $C_1 > 1$, and the global upper bound (``).

## Source correspondence

Formalizes Section 4 definitions (`main.tex` lines 1029–1046, 1083) and Proposition 3 (I) and its
proof (``–``, ``–``, `main.tex` lines
1071–1095, 1117–1302, 1325) of `main.tex` (`arXiv:2110.10796v1`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2110_10796

/-! ### 1. Characteristic Function Carriers and Basic Properties -/

/-- Finite-cutoff dyadic characteristic function $\mathfrak{M}_X(\alpha; M)$ (`main.tex:1034`). -/
noncomputable def finiteApproxCharFun (α : ℂ) (M : ℕ) (X : ℝ) : ℂ :=
  ((X : ℂ)⁻¹) * ∫ x in X..(2 * X),
    Complex.exp (2 * Real.pi * Complex.I * α *
      ∑ m ∈ Finset.Icc 1 M, (almostPeriodicComponent m (Real.sqrt (m : ℝ) * x) : ℂ))

/-- Definitional unfolding of `finiteApproxCharFun`. -/
theorem finiteApproxCharFun_def (α : ℂ) (M : ℕ) (X : ℝ) :
    finiteApproxCharFun α M X = ((X : ℂ)⁻¹) * ∫ x in X..(2 * X),
      Complex.exp (2 * Real.pi * Complex.I * α *
        ∑ m ∈ Finset.Icc 1 M, (almostPeriodicComponent m (Real.sqrt (m : ℝ) * x) : ℂ)) := by rfl

/-- Component characteristic function $\Phi_{1,m}(\alpha)$ (`main.tex:1042`). -/
noncomputable def componentCharFun (m : ℕ) (α : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * α * (almostPeriodicComponent m t : ℂ))

/-- Definitional unfolding of `componentCharFun`. -/
theorem componentCharFun_def (m : ℕ) (α : ℂ) :
    componentCharFun m α = ∫ t in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * α * (almostPeriodicComponent m t : ℂ)) := by rfl

/-- Partial product characteristic function $\mathfrak{M}(\alpha; M)$ (`main.tex:1042`). -/
noncomputable def partialCharFun (α : ℂ) (M : ℕ) : ℂ :=
  ∏ m ∈ Finset.Icc 1 M, componentCharFun m α

/-- Definitional unfolding of `partialCharFun`. -/
theorem partialCharFun_def (α : ℂ) (M : ℕ) :
    partialCharFun α M = ∏ m ∈ Finset.Icc 1 M, componentCharFun m α := by rfl

/-- Limiting characteristic function $\Phi_1(\alpha) = \prod_{m=1}^\infty \Phi_{1,m}(\alpha)$
(`main.tex:1083`). -/
noncomputable def limitingCharFun (α : ℂ) : ℂ := ∏' m : ℕ, componentCharFun (m + 1) α

/-- Definitional unfolding of `limitingCharFun`. -/
theorem limitingCharFun_def (α : ℂ) :
    limitingCharFun α = ∏' m : ℕ, componentCharFun (m + 1) α := by rfl

/-- Normalization $\Phi_{1,m}(0) = 1$. -/
@[simp]
theorem componentCharFun_zero_right (m : ℕ) : componentCharFun m 0 = 1 := by
  simp [componentCharFun_def]

/-- Whenever $m$ is not square-free, $\upphi_{1,m} \equiv 0$ and $\Phi_{1,m}(\alpha) = 1$. -/
theorem componentCharFun_of_not_squarefree {m : ℕ} (hm : ¬ Squarefree m) (α : ℂ) :
    componentCharFun m α = 1 := by
  simp [componentCharFun_def, almostPeriodicComponent_of_not_squarefree hm]

/-- Normalization $\mathfrak{M}(0; M) = 1$. -/
@[simp]
theorem partialCharFun_zero_left (M : ℕ) : partialCharFun 0 M = 1 := by simp [partialCharFun_def]

/-- Normalization $\Phi_1(0) = 1$. -/
@[simp]
theorem limitingCharFun_zero : limitingCharFun 0 = 1 := by simp [limitingCharFun_def]

/-- Conjugate symmetry $\Phi_{1,m}(-\sigma) = \overline{\Phi_{1,m}(\sigma)}$ on $\mathbb{R}$. -/
theorem componentCharFun_neg_ofReal (m : ℕ) (σ : ℝ) :
    componentCharFun m (-(σ : ℂ)) = starRingEnd ℂ (componentCharFun m (σ : ℂ)) := by
  rw [componentCharFun_def, componentCharFun_def]
  have hcont : Continuous fun t : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (σ : ℂ) * (almostPeriodicComponent m t : ℂ)) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_almostPeriodicComponent m)))
  have hcomm := (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) 0 1)
  change (∫ t in (0 : ℝ)..1, _) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) _
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change _ = starRingEnd ℂ _
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring

private lemma conj_tprod_nat (f : ℕ → ℂ) :
    (∏' m : ℕ, starRingEnd ℂ (f m)) = starRingEnd ℂ (∏' m : ℕ, f m) := by
  by_cases hf : Multipliable f
  · exact (hf.hasProd.map (starRingEnd ℂ) Complex.continuous_conj).tprod_eq
  · have hf' : ¬ Multipliable fun m : ℕ ↦ starRingEnd ℂ (f m) := fun h ↦ hf <| by
      simpa only [Function.comp_def, Complex.conj_conj] using
        (h.hasProd.map (starRingEnd ℂ) Complex.continuous_conj).multipliable
    rw [tprod_eq_one_of_not_multipliable hf, tprod_eq_one_of_not_multipliable hf', map_one]

/-- Conjugate symmetry $\Phi_1(-\sigma) = \overline{\Phi_1(\sigma)}$ on $\mathbb{R}$. -/
theorem limitingCharFun_neg_ofReal (σ : ℝ) :
    limitingCharFun (-(σ : ℂ)) = starRingEnd ℂ (limitingCharFun (σ : ℂ)) := by
  rw [limitingCharFun_def, limitingCharFun_def, ← conj_tprod_nat]
  exact tprod_congr fun m ↦ componentCharFun_neg_ofReal (m + 1) σ

/-- Unit upper bound $|\Phi_{1,m}(\sigma)| \le 1$ on the real axis. -/
theorem norm_componentCharFun_ofReal_le_one (m : ℕ) (σ : ℝ) :
    ‖componentCharFun m (σ : ℂ)‖ ≤ 1 := by
  rw [componentCharFun_def]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t _ ↦ ?_).trans_eq
    (by norm_num)
  rw [show 2 * Real.pi * Complex.I * (σ : ℂ) * (almostPeriodicComponent m t : ℂ) =
    ((2 * Real.pi * σ * almostPeriodicComponent m t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Unit upper bound $|\mathfrak{M}(\sigma; M)| \le 1$ on the real axis. -/
theorem norm_partialCharFun_ofReal_le_one (σ : ℝ) (M : ℕ) :
    ‖partialCharFun (σ : ℂ) M‖ ≤ 1 := by
  rw [partialCharFun_def, norm_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun m _ ↦
    norm_componentCharFun_ofReal_le_one m σ).trans_eq Finset.prod_const_one

/-- Unit upper bound $|\Phi_1(\sigma)| \le 1$ on the real axis. -/
theorem norm_limitingCharFun_ofReal_le_one (σ : ℝ) :
    ‖limitingCharFun (σ : ℂ)‖ ≤ 1 := by
  rw [limitingCharFun_def]
  by_cases hf : Multipliable fun m : ℕ ↦ componentCharFun (m + 1) (σ : ℂ)
  · refine le_of_tendsto' hf.hasProd.tendsto_prod_nat.norm fun M ↦ ?_
    rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun m _ ↦
      norm_componentCharFun_ofReal_le_one (m + 1) σ).trans_eq Finset.prod_const_one
  · rw [tprod_eq_one_of_not_multipliable hf, norm_one]

/-! ### 2. Dyadic Equidistribution Limit (``) -/

/-- Convergence of the finite-cutoff dyadic characteristic function (``,
Proposition 3 (I)): $\lim_{X \to \infty} \mathfrak{M}_X(\alpha; M) = \mathfrak{M}(\alpha; M)$. -/
theorem tendsto_finiteApproxCharFun (α : ℂ) {M : ℕ} (hM : 1 ≤ M) :
    Filter.Tendsto (finiteApproxCharFun α M) Filter.atTop (nhds (partialCharFun α M)) := by
  classical
  obtain ⟨M', rfl⟩ := Nat.exists_eq_add_of_le hM
  let S : Finset ℕ := (Finset.Icc 1 (1 + M')).filter Squarefree
  let e : Fin S.card ≃ S := S.equivFin.symm
  let l : Fin S.card → ℕ := fun i ↦ (e i).1
  let γ : Fin S.card → ℝ := fun i ↦ Real.sqrt (l i : ℝ)
  let b : Fin S.card → ℝ → ℂ := fun i t ↦
    Complex.exp (2 * Real.pi * Complex.I * α * (almostPeriodicComponent (l i) t : ℂ))
  have hb_cont : ∀ i, Continuous (b i) := fun i ↦
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_almostPeriodicComponent (l i))))
  have hb_per : ∀ i, Function.Periodic (b i) 1 := fun i t ↦ by
    dsimp only [b]; rw [periodic_almostPeriodicComponent (l i) t]
  have hγ_ind : LinearIndependent ℚ γ :=
    Real.linearIndependent_sqrt_of_squarefree (Subtype.val_injective.comp e.injective)
      fun i ↦ (Finset.mem_filter.mp (e i).2).2
  have hlim := tendsto_dyadicAvg_prod_periodic hb_cont hb_per hγ_ind
  have hintegrand : ∀ x : ℝ,
      Complex.exp (2 * Real.pi * Complex.I * α *
          ∑ m ∈ Finset.Icc 1 (1 + M'),
            (almostPeriodicComponent m (Real.sqrt (m : ℝ) * x) : ℂ)) =
        ∏ i : Fin S.card, b i (γ i * x) := fun x ↦ by
    have hsum : ∑ m ∈ Finset.Icc 1 (1 + M'),
          (almostPeriodicComponent m (Real.sqrt (m : ℝ) * x) : ℂ) =
        ∑ m ∈ S, (almostPeriodicComponent m (Real.sqrt (m : ℝ) * x) : ℂ) :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun m hm hns ↦ by
        simp [almostPeriodicComponent_of_not_squarefree
          (fun hsf ↦ hns (Finset.mem_filter.mpr ⟨hm, hsf⟩))]).symm
    rw [hsum, Finset.mul_sum, Complex.exp_sum, ← S.prod_attach]
    exact (Equiv.prod_comp e fun m ↦ Complex.exp (2 * Real.pi * Complex.I * α *
      (almostPeriodicComponent m.1 (Real.sqrt (m.1 : ℝ) * x) : ℂ))).symm
  have hrhs : (∏ i : Fin S.card, ∫ t in (0 : ℝ)..1, b i t) = partialCharFun α (1 + M') := by
    have hprod : partialCharFun α (1 + M') = ∏ m ∈ S, componentCharFun m α := by
      rw [partialCharFun_def]
      exact (Finset.prod_subset (Finset.filter_subset _ _) fun m hm hns ↦
        componentCharFun_of_not_squarefree
          (fun hsf ↦ hns (Finset.mem_filter.mpr ⟨hm, hsf⟩)) α).symm
    rw [hprod, ← S.prod_attach]
    exact Equiv.prod_comp e fun m ↦ componentCharFun m.1 α
  rw [hrhs] at hlim
  exact hlim.congr fun X ↦ by simp only [finiteApproxCharFun_def, hintegrand]

/-! ### 3. Holomorphy and Infinite Product Convergence (``–``) -/

/-- Each component characteristic function $\Phi_{1,m}$ is entire on $\mathbb{C}$. -/
theorem differentiable_componentCharFun (m : ℕ) : Differentiable ℂ (componentCharFun m) := by
  intro α₀
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let c : ℝ → ℂ := fun t ↦ 2 * Real.pi * Complex.I * (almostPeriodicComponent m t : ℂ)
  let F : ℂ → ℝ → ℂ := fun α t ↦ Complex.exp (c t * α)
  let F' : ℂ → ℝ → ℂ := fun α t ↦ F α t * c t
  have hF_eq : componentCharFun m = fun α ↦ ∫ t, F α t ∂μ := by
    ext α; rw [componentCharFun_def, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by dsimp [F, c]; congr 1; ring
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_almostPeriodicComponent m).continuousOn
  let K : ℝ := 2 * Real.pi * max Mφ 0
  let B : ℝ := Real.exp (K * (‖α₀‖ + 1)) * K
  have hK_nn : 0 ≤ K := by positivity
  have hc_le : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖c t‖ ≤ K := fun t ht ↦ by
    have hφ := (hMφ t (Set.Ioc_subset_Icc_self ht)).trans (le_max_left _ 0)
    have h2pi : ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one]
    dsimp only [c, K]; rw [norm_mul, h2pi, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left hφ (by positivity)
  have hcont_c : Continuous c :=
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_almostPeriodicComponent m))
  have hcontF : ∀ α : ℂ, Continuous (F α) := fun α ↦
    Complex.continuous_exp.comp (hcont_c.mul continuous_const)
  have hderiv : ∀ t : ℝ, ∀ α ∈ Metric.ball α₀ 1, HasDerivAt (F · t) (F' α t) α := fun t α _ ↦
    (Complex.hasDerivAt_exp (c t * α)).comp α (by simpa using (hasDerivAt_id α).const_mul (c t))
  have hbd : ∀ᵐ t ∂μ, ∀ α ∈ Metric.ball α₀ 1, ‖F' α t‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht α hα
    have hlt : ‖α - α₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hα
    have hα_le : ‖α‖ ≤ ‖α₀‖ + 1 := by linarith [norm_sub_norm_le α α₀]
    have hexp : ‖F α t‖ ≤ Real.exp (K * (‖α₀‖ + 1)) :=
      (Complex.norm_exp_le_exp_norm _).trans <| Real.exp_le_exp.mpr <| by
        rw [norm_mul]; exact mul_le_mul (hc_le t ht) hα_le (norm_nonneg _) hK_nn
    dsimp only [F', B]; rw [norm_mul]
    exact mul_le_mul hexp (hc_le t ht) (norm_nonneg _) (Real.exp_pos _).le
  rw [hF_eq]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds α₀ zero_lt_one)
    (Eventually.of_forall fun α ↦ (hcontF α).aestronglyMeasurable) (hcontF α₀).integrableOn_Ioc
    ((hcontF α₀).mul hcont_c).aestronglyMeasurable hbd (integrableOn_const (hs := by simp))
    (Eventually.of_forall hderiv)).2.differentiableAt

private noncomputable def componentVar (m : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, almostPeriodicComponent m t ^ 2

private lemma componentVar_nonneg (m : ℕ) : 0 ≤ componentVar m :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _

private lemma componentVar_le_of_bound {m : ℕ} {B : ℝ}
    (hφ : ∀ t : ℝ, |almostPeriodicComponent m t| ≤ B) : componentVar m ≤ B ^ 2 := by
  have hcont : Continuous fun t : ℝ ↦ almostPeriodicComponent m t ^ 2 :=
    (continuous_almostPeriodicComponent m).pow 2
  simpa [componentVar] using intervalIntegral.integral_mono_on zero_le_one
    (hcont.intervalIntegrable (μ := volume) 0 1) (intervalIntegrable_const (μ := volume))
    fun t _ ↦ by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hφ t) 2

private lemma norm_componentCharFun_quadratic_approx {m : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hφ : ∀ t : ℝ, |almostPeriodicComponent m t| ≤ B) (α : ℂ) :
    ‖componentCharFun m α - 1 + 2 * (Real.pi : ℂ) ^ 2 * α ^ 2 * (componentVar m : ℂ)‖ ≤
      (4 * Real.pi * (B * ‖α‖) * Real.exp (2 * Real.pi * (B * ‖α‖))) *
        (2 * Real.pi ^ 2 * ‖α‖ ^ 2 * componentVar m) := by
  let z : ℝ → ℂ := fun t ↦ 2 * Real.pi * Complex.I * α * (almostPeriodicComponent m t : ℂ)
  let R3 : ℝ → ℂ := fun t ↦ Complex.exp (z t) - (1 + z t + z t ^ 2 / 2)
  have hcont_φ := continuous_almostPeriodicComponent m
  have hcont_z : Continuous z := continuous_const.mul (Complex.continuous_ofReal.comp hcont_φ)
  have hint_z : ∫ t in (0 : ℝ)..1, z t = 0 := by
    dsimp only [z]; rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_almostPeriodicComponent_unit m, Complex.ofReal_zero, mul_zero]
  have hz_sq : ∀ t : ℝ, z t ^ 2 / 2 =
      (-2 * (Real.pi : ℂ) ^ 2 * α ^ 2) * ((almostPeriodicComponent m t ^ 2 : ℝ) : ℂ) := fun t ↦ by
    dsimp only [z]; push_cast; rw [mul_pow, mul_pow, mul_pow, Complex.I_sq]; ring
  have hint_z2 : ∫ t in (0 : ℝ)..1, z t ^ 2 / 2 =
      -2 * (Real.pi : ℂ) ^ 2 * α ^ 2 * (componentVar m : ℂ) := by
    simp_rw [hz_sq]; rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]; rfl
  have hsplit : componentCharFun m α - 1 +
      2 * (Real.pi : ℂ) ^ 2 * α ^ 2 * (componentVar m : ℂ) = ∫ t in (0 : ℝ)..1, R3 t := by
    have hz2_int : IntervalIntegrable (fun t ↦ z t ^ 2 / 2) volume 0 1 :=
      (Continuous.div_const (by fun_prop) 2).intervalIntegrable 0 1
    have h1z_int : IntervalIntegrable (fun t ↦ (1 : ℂ) + z t) volume 0 1 :=
      (continuous_const.add hcont_z).intervalIntegrable 0 1
    have hexp_int : IntervalIntegrable (fun t ↦ Complex.exp (z t)) volume 0 1 :=
      (Complex.continuous_exp.comp hcont_z).intervalIntegrable 0 1
    have hint_poly : ∫ t in (0 : ℝ)..1, ((1 : ℂ) + z t + z t ^ 2 / 2) =
        1 - 2 * (Real.pi : ℂ) ^ 2 * α ^ 2 * (componentVar m : ℂ) := by
      rw [intervalIntegral.integral_add h1z_int hz2_int,
        intervalIntegral.integral_add intervalIntegrable_const (hcont_z.intervalIntegrable 0 1),
        hint_z, hint_z2]; simp; ring
    dsimp only [R3]
    rw [intervalIntegral.integral_sub hexp_int (h1z_int.add hz2_int), ← componentCharFun_def,
      hint_poly]; ring
  let K : ℝ := (4 * Real.pi * (B * ‖α‖) * Real.exp (2 * Real.pi * (B * ‖α‖))) *
    (2 * Real.pi ^ 2 * ‖α‖ ^ 2)
  have hpt : ∀ t : ℝ, ‖R3 t‖ ≤ K * almostPeriodicComponent m t ^ 2 := fun t ↦ by
    have hexp3 := Complex.norm_exp_sub_sum_le_norm_mul_exp (z t) 3
    rw [show (∑ k ∈ Finset.range 3, z t ^ k / (k.factorial : ℂ)) = 1 + z t + z t ^ 2 / 2 by
      simp [Finset.sum_range_succ, Nat.factorial]] at hexp3
    have hnorm_z : ‖z t‖ = 2 * Real.pi * ‖α‖ * |almostPeriodicComponent m t| := by
      dsimp only [z]; rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
      ring
    have hz_le : ‖z t‖ ≤ 2 * Real.pi * (B * ‖α‖) :=
      hnorm_z.trans_le ((mul_le_mul_of_nonneg_left (hφ t) (by positivity)).trans_eq (by ring))
    have hpow3 : ‖z t‖ ^ 3 * Real.exp ‖z t‖ = ‖z t‖ * Real.exp ‖z t‖ * ‖z t‖ ^ 2 := by ring
    calc ‖R3 t‖ ≤ ‖z t‖ * Real.exp ‖z t‖ * ‖z t‖ ^ 2 := hexp3.trans_eq hpow3
      _ ≤ (2 * Real.pi * (B * ‖α‖)) * Real.exp (2 * Real.pi * (B * ‖α‖)) * ‖z t‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hz_le (Real.exp_le_exp.mpr hz_le) (Real.exp_pos _).le (by positivity))
            (sq_nonneg _)
      _ = K * almostPeriodicComponent m t ^ 2 := by
          dsimp only [K]; rw [hnorm_z, mul_pow, sq_abs]; ring
  rw [hsplit]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun t _ ↦ hpt t)
    ((continuous_const.mul (hcont_φ.pow 2)).intervalIntegrable 0 1)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul]; dsimp only [K, componentVar]; ring

private noncomputable def apSupConst : ℝ := exists_abs_almostPeriodicComponent_le.choose
private lemma apSupConst_pos : 0 < apSupConst := exists_abs_almostPeriodicComponent_le.choose_spec.1

private lemma abs_ap_le_moebius {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    |almostPeriodicComponent m t| ≤
      apSupConst * (ArithmeticFunction.moebiusSq m : ℝ) * (sumTwoSquares m : ℝ) / (m : ℝ) :=
  exists_abs_almostPeriodicComponent_le.choose_spec.2 m t hm

private lemma abs_ap_le_div {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    |almostPeriodicComponent m t| ≤ apSupConst * ((sumTwoSquares m : ℝ) / (m : ℝ)) := by
  have hap := apSupConst_pos
  have hmu : (ArithmeticFunction.moebiusSq m : ℝ) ≤ 1 := by
    rw [ArithmeticFunction.moebiusSq_apply]; split_ifs <;> norm_num
  exact (abs_ap_le_moebius hm t).trans
    ((by gcongr : _ ≤ apSupConst * 1 * (sumTwoSquares m : ℝ) / (m : ℝ)).trans_eq (by ring))

private lemma componentVar_le_moebius {m : ℕ} (hm : 1 ≤ m) :
    componentVar m ≤ apSupConst ^ 2 *
      ((ArithmeticFunction.moebiusSq m : ℝ) * (sumTwoSquares m : ℝ) ^ 2 / (m : ℝ) ^ 2) := by
  have hmoeb_sq : (ArithmeticFunction.moebiusSq m : ℝ) ^ 2 =
      (ArithmeticFunction.moebiusSq m : ℝ) := by
    rw [ArithmeticFunction.moebiusSq_apply]; split_ifs <;> norm_num
  exact (componentVar_le_of_bound (abs_ap_le_moebius hm)).trans_eq
    (by rw [div_pow, mul_pow, mul_pow, hmoeb_sq]; ring)

private lemma sumTwoSquares_div_le_four {m : ℕ} (hm : 1 ≤ m) :
    (sumTwoSquares m : ℝ) / (m : ℝ) ≤ 4 := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]
  have hsub : m.divisors ⊆ Finset.Icc 1 m := fun d hd ↦
    Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm,
      Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1⟩
  exact_mod_cast (sumTwoSquares_le_four_mul_divisors hm).trans
    (Nat.mul_le_mul_left 4 ((Finset.card_le_card hsub).trans (by simp)))

private lemma norm_componentCharFun_sub_one_le_on_ball {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (α : ℂ), ‖α‖ ≤ R →
      ‖componentCharFun (n + 1) α - 1‖ ≤
        C * ((sumTwoSquares (n + 1) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  let M_R : ℝ := 4 * apSupConst * R
  let C₀ : ℝ := (1 + 4 * Real.pi * M_R * Real.exp (2 * Real.pi * M_R)) *
    (2 * Real.pi ^ 2 * R ^ 2 * apSupConst ^ 2)
  have hap := apSupConst_pos
  refine ⟨C₀, by positivity, fun n α hα ↦ ?_⟩
  let m : ℕ := n + 1
  have hm : 1 ≤ m := Nat.succ_pos n
  let B : ℝ := apSupConst * ((sumTwoSquares m : ℝ) / (m : ℝ))
  have hB_nn : 0 ≤ B := by positivity
  have hBα : B * ‖α‖ ≤ M_R :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (sumTwoSquares_div_le_four hm) hap.le) hα
      (norm_nonneg _) (by positivity)).trans_eq (by dsimp [M_R]; ring)
  have hquad := norm_componentCharFun_quadratic_approx hB_nn (abs_ap_le_div hm) α
  have hvar_le : componentVar m ≤ apSupConst ^ 2 * ((sumTwoSquares m : ℝ) ^ 2 / (m : ℝ) ^ 2) :=
    (componentVar_le_of_bound (abs_ap_le_div hm)).trans_eq (by ring)
  let q : ℂ := -2 * (Real.pi : ℂ) ^ 2 * α ^ 2 * (componentVar m : ℂ)
  have hq_norm : ‖q‖ = 2 * Real.pi ^ 2 * ‖α‖ ^ 2 * componentVar m := by
    dsimp only [q]
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, norm_pow,
      Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_of_nonneg (componentVar_nonneg m)]
  have htri : ‖componentCharFun m α - 1‖ ≤
      ‖q‖ + ‖componentCharFun m α - 1 + 2 * (Real.pi : ℂ) ^ 2 * α ^ 2 * (componentVar m : ℂ)‖ := by
    have h1 := norm_add_le (componentCharFun m α - 1 - q) q
    rw [sub_add_cancel, show componentCharFun m α - 1 - q =
      componentCharFun m α - 1 + 2 * (Real.pi : ℂ) ^ 2 * α ^ 2 * (componentVar m : ℂ) by
        dsimp [q]; ring, add_comm] at h1
    exact h1
  have hexp_le : 4 * Real.pi * (B * ‖α‖) * Real.exp (2 * Real.pi * (B * ‖α‖)) ≤
      4 * Real.pi * M_R * Real.exp (2 * Real.pi * M_R) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hBα (by positivity))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hBα (by positivity)))
      (Real.exp_pos _).le (by positivity)
  have hvar_nn := componentVar_nonneg m
  calc ‖componentCharFun m α - 1‖
      ≤ (1 + 4 * Real.pi * (B * ‖α‖) * Real.exp (2 * Real.pi * (B * ‖α‖))) *
          (2 * Real.pi ^ 2 * ‖α‖ ^ 2 * componentVar m) := by
          rw [hq_norm] at htri; linarith [htri, hquad]
    _ ≤ (1 + 4 * Real.pi * M_R * Real.exp (2 * Real.pi * M_R)) *
          (2 * Real.pi ^ 2 * R ^ 2 *
            (apSupConst ^ 2 * ((sumTwoSquares m : ℝ) ^ 2 / (m : ℝ) ^ 2))) :=
          mul_le_mul (by linarith) (mul_le_mul (by gcongr) hvar_le hvar_nn (by positivity))
            (by positivity) (by positivity)
    _ = C₀ * ((sumTwoSquares m : ℝ) ^ 2 / (m : ℝ) ^ 2) := by dsimp [C₀]; ring

/-- Absolute convergence of the infinite product $\prod_{m=1}^\infty \Phi_{1,m}(\alpha)$
(``, Proposition 3 (I)). -/
theorem summable_norm_componentCharFun_sub_one (α : ℂ) :
    Summable fun m : ℕ ↦ ‖componentCharFun (m + 1) α - 1‖ := by
  obtain ⟨_, _, hsum, _⟩ := exists_tsum_tail_sumTwoSquares_sq_div_sq
  obtain ⟨C, _, hbd⟩ := norm_componentCharFun_sub_one_le_on_ball (norm_nonneg α)
  exact (hsum.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ hbd n α le_rfl

/-- Infinite-product convergence $\prod_{m=1}^\infty \Phi_{1,m}(\alpha) = \Phi_1(\alpha)$ for every
$\alpha \in \mathbb{C}$. -/
theorem hasProd_componentCharFun (α : ℂ) :
    HasProd (fun m : ℕ ↦ componentCharFun (m + 1) α) (limitingCharFun α) := by
  have hmult : Multipliable fun m : ℕ ↦ componentCharFun (m + 1) α := by
    simpa only [add_sub_cancel] using
      multipliable_one_add_of_summable (summable_norm_componentCharFun_sub_one α)
  rw [limitingCharFun_def]; exact hmult.hasProd

private lemma partialCharFun_eq_prod_range (α : ℂ) (M : ℕ) :
    partialCharFun α M = ∏ m ∈ Finset.range M, componentCharFun (m + 1) α := by
  rw [partialCharFun_def]
  induction M with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), mul_comm]

/-- Uniform convergence of $\mathfrak{M}(\alpha; M)$ to $\Phi_1(\alpha)$ on every compact subset
$K \subseteq \mathbb{C}$ (Proposition 3 (I)). -/
theorem tendstoUniformlyOn_partialCharFun {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun M α ↦ partialCharFun α M) limitingCharFun Filter.atTop K := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨_, _, hsum, _⟩ := exists_tsum_tail_sumTwoSquares_sq_div_sq
  obtain ⟨C, _, hbd⟩ := norm_componentCharFun_sub_one_le_on_ball hR.1.le
  let f : ℕ → ℂ → ℂ := fun n α ↦ componentCharFun (n + 1) α - 1
  have hcts : ∀ n, ContinuousOn (f n) K := fun n ↦
    ((differentiable_componentCharFun (n + 1)).continuous.sub continuous_const).continuousOn
  have hp := Summable.hasProdUniformlyOn_nat_one_add (f := f) hK (hsum.mul_left C)
    (Eventually.of_forall fun n α hαK ↦ hbd n α (hR.2 α hαK)) hcts
  refine (hp.tendstoUniformlyOn_finsetRange.congr (Eventually.of_forall fun M α _ ↦ ?_)).congr_right
    fun α _ ↦ ?_
  · simp only [f, add_sub_cancel, partialCharFun_eq_prod_range]
  · simp only [f, add_sub_cancel, limitingCharFun_def]

/-- The limiting characteristic function $\Phi_1$ is entire on $\mathbb{C}$ (Proposition 3 (I)). -/
theorem differentiable_limitingCharFun : Differentiable ℂ limitingCharFun := by
  rw [← differentiableOn_univ]
  have hloc : TendstoLocallyUniformlyOn (fun M α ↦ partialCharFun α M) limitingCharFun
      atTop Set.univ :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr
      fun _ _ hK ↦ tendstoUniformlyOn_partialCharFun hK
  refine hloc.differentiableOn (Eventually.of_forall fun M ↦ ?_) isOpen_univ
  rw [differentiableOn_univ]
  induction M with
  | zero =>
    simp only [partialCharFun_eq_prod_range, Finset.range_zero, Finset.prod_empty]
    exact differentiable_const 1
  | succ n ih =>
    rw [show (fun α ↦ partialCharFun α (n + 1)) =
      fun α ↦ partialCharFun α n * componentCharFun (n + 1) α from
        funext fun α ↦ by simp [partialCharFun_eq_prod_range, Finset.prod_range_succ]]
    exact fun α ↦ (ih α).mul (differentiable_componentCharFun (n + 1) α)

/-! ### 4. Global Upper Bound on $\Phi_1(\alpha)$ (``) -/

/-- Absolute Wigert constant $c > 0$ such that $r_2(m) \le m^{c / \log\log m}$ for $m \ge 3$
(``, Proposition 3 (I)). -/
noncomputable def wigertThetaConst : ℝ := exists_sumTwoSquares_le_rpow_div_log_log.choose

/-- Positivity of `wigertThetaConst`. -/
theorem wigertThetaConst_pos : 0 < wigertThetaConst :=
  exists_sumTwoSquares_le_rpow_div_log_log.choose_spec.1

/-- Wigert exponent function $\theta(x) = 1 - c / \log\log x$ (`main.tex:1095`). -/
noncomputable def wigertExponent (x : ℝ) : ℝ := 1 - wigertThetaConst / Real.log (Real.log x)

/-- Definitional unfolding of `wigertExponent`. -/
theorem wigertExponent_def (x : ℝ) :
    wigertExponent x = 1 - wigertThetaConst / Real.log (Real.log x) := by rfl

private lemma sumTwoSquares_div_le_rpow_neg_wigertExponent {m : ℕ} (hm : 3 ≤ m) :
    (sumTwoSquares m : ℝ) / (m : ℝ) ≤ (m : ℝ) ^ (-wigertExponent (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  calc (sumTwoSquares m : ℝ) / (m : ℝ)
      ≤ (m : ℝ) ^ (wigertThetaConst / Real.log (Real.log (m : ℝ))) / (m : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
        exact div_le_div_of_nonneg_right
          (exists_sumTwoSquares_le_rpow_div_log_log.choose_spec.2 m hm) hm_pos.le
    _ = (m : ℝ) ^ (-wigertExponent (m : ℝ)) := by
        rw [← Real.rpow_sub hm_pos]; congr 1; rw [wigertExponent_def]; ring

private lemma wigertExponent_bounds {x : ℝ}
    (hx : Real.exp (Real.exp (2 * wigertThetaConst + 2)) ≤ x) :
    1 / 2 ≤ wigertExponent x ∧ wigertExponent x < 1 := by
  have hc := wigertThetaConst_pos
  have hlog_ge : Real.exp (2 * wigertThetaConst + 2) ≤ Real.log x := by
    rw [← Real.log_exp (Real.exp (2 * wigertThetaConst + 2))]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hll_ge : 2 * wigertThetaConst + 2 ≤ Real.log (Real.log x) := by
    rw [← Real.log_exp (2 * wigertThetaConst + 2)]
    exact Real.log_le_log (Real.exp_pos _) hlog_ge
  have hll_pos : 0 < Real.log (Real.log x) := by linarith
  have hdiv_pos : 0 < wigertThetaConst / Real.log (Real.log x) := div_pos hc hll_pos
  have hdiv_le : wigertThetaConst / Real.log (Real.log x) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hll_pos zero_lt_two]; linarith
  rw [wigertExponent_def]; exact ⟨by linarith, by linarith⟩

private lemma wigertExponent_mono {x y : ℝ} (hx : Real.exp (Real.exp 1) ≤ x) (hxy : x ≤ y) :
    wigertExponent x ≤ wigertExponent y := by
  have hc := wigertThetaConst_pos
  have hlogx_ge : Real.exp 1 ≤ Real.log x := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) hx
  have hlogx_pos : 0 < Real.log x := (Real.exp_pos 1).trans_le hlogx_ge
  have hllx_ge : 1 ≤ Real.log (Real.log x) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hlogx_ge
  have hll_le : Real.log (Real.log x) ≤ Real.log (Real.log y) :=
    Real.log_le_log hlogx_pos (Real.log_le_log ((Real.exp_pos _).trans_le hx) hxy)
  rw [wigertExponent_def, wigertExponent_def]
  linarith [div_le_div_of_nonneg_left hc.le (by linarith) hll_le]

private lemma norm_one_add_le_exp_re_add_sq_div_two (u : ℂ) :
    ‖(1 : ℂ) + u‖ ≤ Real.exp (u.re + ‖u‖ ^ 2 / 2) := by
  have hsq_eq : ‖(1 : ℂ) + u‖ ^ 2 = 2 * u.re + ‖u‖ ^ 2 + 1 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
      Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]; ring
  have hsq_le : ‖(1 : ℂ) + u‖ ^ 2 ≤ (Real.exp (u.re + ‖u‖ ^ 2 / 2)) ^ 2 :=
    (hsq_eq.trans_le (Real.add_one_le_exp _)).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring)
  exact (abs_le_of_sq_le_sq' hsq_le (Real.exp_pos _).le).2

private noncomputable def tailEps : ℝ := min (1 / 128) (1 / (128 * Real.pi * apSupConst))
private lemma tailEps_pos : 0 < tailEps := by
  have := apSupConst_pos; exact lt_min (by positivity) (by positivity)
private lemma tailEps_le_inv_128 : tailEps ≤ 1 / 128 := min_le_left _ _

private lemma two_pi_apSupConst_mul_tailEps_le : 2 * Real.pi * apSupConst * tailEps ≤ 1 / 64 := by
  have hap := apSupConst_pos
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
    (by field_simp [Real.pi_ne_zero, hap.ne']; ring)

private lemma norm_componentCharFun_le_exp_of_small {m : ℕ} (hm : 1 ≤ m) {α : ℂ}
    (hsmall : (sumTwoSquares m : ℝ) / (m : ℝ) * ‖α‖ ≤ tailEps) :
    ‖componentCharFun m α‖ ≤
      Real.exp (-(Real.pi ^ 2 / 2) * (3 * α.re ^ 2 - 5 * α.im ^ 2) * componentVar m) := by
  have hap := apSupConst_pos
  let B : ℝ := apSupConst * ((sumTwoSquares m : ℝ) / (m : ℝ))
  have hB_nn : 0 ≤ B := by positivity
  have hBα : B * ‖α‖ ≤ apSupConst * tailEps := by
    dsimp [B]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsmall hap.le
  have h2piBα : 2 * Real.pi * (B * ‖α‖) ≤ 1 / 64 :=
    (mul_le_mul_of_nonneg_left hBα (by positivity)).trans
      (by simpa [mul_assoc] using two_pi_apSupConst_mul_tailEps_le)
  have hcoeff : 4 * Real.pi * (B * ‖α‖) * Real.exp (2 * Real.pi * (B * ‖α‖)) ≤ 1 / 8 := by
    have hexp_le : Real.exp (2 * Real.pi * (B * ‖α‖)) ≤ 3 :=
      (Real.exp_le_exp.mpr (h2piBα.trans (by norm_num))).trans Real.exp_one_lt_three.le
    have := mul_le_mul (by linarith : 2 * (2 * Real.pi * (B * ‖α‖)) ≤ 2 * (1 / 64)) hexp_le
      (Real.exp_pos _).le (by norm_num)
    linarith
  let I_m : ℝ := componentVar m
  have hI_nn : 0 ≤ I_m := componentVar_nonneg m
  let q : ℂ := -2 * (Real.pi : ℂ) ^ 2 * α ^ 2 * (I_m : ℂ)
  let u : ℂ := componentCharFun m α - 1
  let R_m : ℂ := u - q
  have hR_le : ‖R_m‖ ≤ (1 / 8) * (2 * Real.pi ^ 2 * ‖α‖ ^ 2 * I_m) := by
    rw [show R_m = componentCharFun m α - 1 + 2 * (Real.pi : ℂ) ^ 2 * α ^ 2 * (I_m : ℂ) by
      dsimp [R_m, u, q]; ring]
    exact (norm_componentCharFun_quadratic_approx hB_nn (abs_ap_le_div hm) α).trans
      (mul_le_mul_of_nonneg_right hcoeff (by positivity))
  have hnorm_sq : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hq_re : q.re = -2 * Real.pi ^ 2 * (α.re ^ 2 - α.im ^ 2) * I_m := by
    rw [show q = ((-2 * Real.pi ^ 2 * I_m : ℝ) : ℂ) * (α * α) by dsimp [q]; push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_re]
    ring
  have hq_norm : ‖q‖ = 2 * Real.pi ^ 2 * ‖α‖ ^ 2 * I_m := by
    dsimp only [q]
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, norm_pow,
      Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_of_nonneg hI_nn]
  have hu_eq : u = q + R_m := by dsimp [R_m]; ring
  have hu_re : u.re ≤ -2 * Real.pi ^ 2 * (α.re ^ 2 - α.im ^ 2) * I_m +
      (1 / 4) * Real.pi ^ 2 * (α.re ^ 2 + α.im ^ 2) * I_m := by
    have h1 : u.re ≤ q.re + ‖R_m‖ := by
      rw [hu_eq, Complex.add_re]; exact add_le_add_right (Complex.re_le_norm R_m) _
    rw [hq_re] at h1; rw [hnorm_sq] at hR_le; linarith
  have hu_norm : ‖u‖ ≤ (9 / 4) * Real.pi ^ 2 * ‖α‖ ^ 2 * I_m := by
    have h1 : ‖u‖ ≤ ‖q‖ + ‖R_m‖ := by rw [hu_eq]; exact norm_add_le q R_m
    rw [hq_norm] at h1; linarith
  have hu_le_ninth : ‖u‖ ≤ 1 / 9 := by
    have hαI : ‖α‖ ^ 2 * I_m ≤ (B * ‖α‖) ^ 2 :=
      (mul_le_mul_of_nonneg_left (componentVar_le_of_bound (abs_ap_le_div hm))
        (sq_nonneg _)).trans_eq (by ring)
    have hsq64 := pow_le_pow_left₀ (by positivity) h2piBα 2
    nlinarith
  have hu_sq_half : ‖u‖ ^ 2 / 2 ≤ (1 / 4) * Real.pi ^ 2 * (α.re ^ 2 + α.im ^ 2) * I_m := by
    have hmul := mul_le_mul hu_le_ninth hu_norm (norm_nonneg _) (by norm_num)
    have hpos : 0 ≤ Real.pi ^ 2 * ‖α‖ ^ 2 * I_m := by positivity
    rw [← hnorm_sq]; nlinarith
  rw [show componentCharFun m α = 1 + u by dsimp [u]; ring]
  exact (norm_one_add_le_exp_re_add_sq_div_two u).trans (Real.exp_le_exp.mpr (by linarith))

private lemma norm_componentCharFun_le_exp_im {m : ℕ} (hm : 1 ≤ m) (α : ℂ) :
    ‖componentCharFun m α‖ ≤
      Real.exp (2 * Real.pi * apSupConst * |α.im| * ((sumTwoSquares m : ℝ) / (m : ℝ))) := by
  rw [componentCharFun_def]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.exp (2 * Real.pi * apSupConst * |α.im| * ((sumTwoSquares m : ℝ) / (m : ℝ))))
    fun t _ ↦ ?_).trans_eq (by norm_num)
  rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
  have hre : (2 * Real.pi * Complex.I * α * (almostPeriodicComponent m t : ℂ)).re =
      -(2 * Real.pi * α.im * almostPeriodicComponent m t) := by
    rw [show 2 * Real.pi * Complex.I * α * (almostPeriodicComponent m t : ℂ) =
      ((2 * Real.pi * almostPeriodicComponent m t : ℝ) : ℂ) * (Complex.I * α) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.I_mul_re]
    ring
  calc (2 * Real.pi * Complex.I * α * (almostPeriodicComponent m t : ℂ)).re
      ≤ 2 * Real.pi * |α.im| * |almostPeriodicComponent m t| := by
        refine (le_abs_self _).trans_eq ?_
        rw [hre, abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    _ ≤ 2 * Real.pi * apSupConst * |α.im| * ((sumTwoSquares m : ℝ) / (m : ℝ)) :=
        (mul_le_mul_of_nonneg_left (abs_ap_le_div hm t) (by positivity)).trans_eq (by ring)

private noncomputable def tailLoConst : ℝ :=
  exists_tsum_tail_moebiusSq_sumTwoSquares_sq_div_sq_bounds.choose
private noncomputable def tailHiConst : ℝ :=
  exists_tsum_tail_moebiusSq_sumTwoSquares_sq_div_sq_bounds.choose_spec.choose
private noncomputable def tailThreshold : ℕ :=
  exists_tsum_tail_moebiusSq_sumTwoSquares_sq_div_sq_bounds.choose_spec.choose_spec.2.2.choose

private lemma tailLoHi_spec :
    0 < tailLoConst ∧ 0 < tailHiConst ∧ 2 ≤ tailThreshold ∧
      ∀ ℓ : ℕ, tailThreshold ≤ ℓ →
        tailLoConst * Real.log (ℓ : ℝ) / (ℓ : ℝ) ≤
          (∑' m : ℕ, if ℓ ≤ m + 1 then
            (ArithmeticFunction.moebiusSq (m + 1) : ℝ) * (sumTwoSquares (m + 1) : ℝ) ^ 2 /
              ((m + 1 : ℕ) : ℝ) ^ 2 else 0) ∧
        (∑' m : ℕ, if ℓ ≤ m + 1 then
          (ArithmeticFunction.moebiusSq (m + 1) : ℝ) * (sumTwoSquares (m + 1) : ℝ) ^ 2 /
            ((m + 1 : ℕ) : ℝ) ^ 2 else 0) ≤
          tailHiConst * Real.log (ℓ : ℝ) / (ℓ : ℝ) := by
  have h := exists_tsum_tail_moebiusSq_sumTwoSquares_sq_div_sq_bounds.choose_spec.choose_spec
  exact ⟨h.1, h.2.1, h.2.2.choose_spec.1, h.2.2.choose_spec.2⟩

private noncomputable def harmonicDivConst : ℝ := exists_sum_sumTwoSquares_div_le_log.choose
private lemma harmonicDivConst_pos : 0 < harmonicDivConst :=
  exists_sum_sumTwoSquares_div_le_log.choose_spec.1
private noncomputable def charFunConstA : ℝ :=
  3 * (Real.pi ^ (-2 : ℝ) * tailLoConst) * (tailEps ^ 2 / 2)
private noncomputable def charFunConstB : ℝ :=
  5 * (apSupConst ^ 2 * tailHiConst) * (5 * tailEps)
private noncomputable def charFunSmallSumConst : ℝ :=
  10 * Real.pi * apSupConst * harmonicDivConst

/-- Absolute decay constant $C_1 > 1$ in the global characteristic-function bound
(``, ``, Proposition 3 (I)). -/
noncomputable def charFunDecayConst : ℝ :=
  1 + max (max charFunConstA⁻¹ charFunConstB) charFunSmallSumConst

/-- Strict inequality $1 < C_1$ (`Proposition 3 (I)`). -/
theorem one_lt_charFunDecayConst : 1 < charFunDecayConst := by
  have hlo := tailLoHi_spec.1; have heps := tailEps_pos
  have hA_pos : 0 < charFunConstA := by dsimp [charFunConstA]; positivity
  have hmax : 0 < max (max charFunConstA⁻¹ charFunConstB) charFunSmallSumConst :=
    lt_of_lt_of_le (inv_pos.mpr hA_pos) ((le_max_left _ _).trans (le_max_left _ _))
  dsimp [charFunDecayConst]; linarith

private lemma summable_componentVar_tail (ℓ : ℕ) :
    Summable fun n : ℕ ↦ if ℓ ≤ n + 1 then componentVar (n + 1) else 0 :=
  (summable_moebiusSq_mul_sumTwoSquares_sq_div_sq.mul_left (apSupConst ^ 2)).of_nonneg_of_le
    (fun _ ↦ by split_ifs <;> [exact componentVar_nonneg _; exact le_rfl])
    fun n ↦ by split_ifs <;> [exact componentVar_le_moebius (Nat.succ_pos n); positivity]

private lemma componentVar_tail_bounds {ℓ : ℕ} (hℓ : tailThreshold ≤ ℓ) :
    (Real.pi ^ (-2 : ℝ) * tailLoConst) * (Real.log (ℓ : ℝ) / (ℓ : ℝ)) ≤
        (∑' n : ℕ, if ℓ ≤ n + 1 then componentVar (n + 1) else 0) ∧
      (∑' n : ℕ, if ℓ ≤ n + 1 then componentVar (n + 1) else 0) ≤
        (apSupConst ^ 2 * tailHiConst) * (Real.log (ℓ : ℝ) / (ℓ : ℝ)) := by
  let w : ℕ → ℝ := fun n ↦ if ℓ ≤ n + 1 then
    (ArithmeticFunction.moebiusSq (n + 1) : ℝ) * (sumTwoSquares (n + 1) : ℝ) ^ 2 /
      ((n + 1 : ℕ) : ℝ) ^ 2 else 0
  have hw_sum : Summable w :=
    summable_moebiusSq_mul_sumTwoSquares_sq_div_sq.of_nonneg_of_le
      (fun _ ↦ by dsimp [w]; split_ifs <;> positivity)
      (fun _ ↦ by dsimp [w]; split_ifs <;> [exact le_rfl; positivity])
  have hI_sum := summable_componentVar_tail ℓ
  obtain ⟨hlo_w, hhi_w⟩ := tailLoHi_spec.2.2.2 ℓ hℓ
  refine ⟨?_, ?_⟩
  · have hpt : ∀ n : ℕ, Real.pi ^ (-2 : ℝ) * w n ≤
        (if ℓ ≤ n + 1 then componentVar (n + 1) else 0) := fun n ↦ by
      dsimp only [w]; split_ifs
      · exact (le_of_eq (by ring)).trans
          (integral_sq_almostPeriodicComponent_ge (by omega : 1 ≤ n + 1))
      · simp
    exact ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hlo_w (by positivity))).trans
      (tsum_mul_left.symm.trans_le ((hw_sum.mul_left _).tsum_le_tsum hpt hI_sum))
  · have hpt : ∀ n : ℕ, (if ℓ ≤ n + 1 then componentVar (n + 1) else 0) ≤
        apSupConst ^ 2 * w n := fun n ↦ by
      dsimp only [w]; split_ifs
      · exact componentVar_le_moebius (by omega : 1 ≤ n + 1)
      · simp
    exact ((hI_sum.tsum_le_tsum hpt (hw_sum.mul_left _)).trans_eq tsum_mul_left).trans
      ((mul_le_mul_of_nonneg_left hhi_w (by positivity)).trans_eq (by ring))

/-- Global upper bound on $|\Phi_1(\alpha)|$ for large $|\alpha|$ (``,
``, Proposition 3 (I)). -/
theorem exists_norm_limitingCharFun_le :
    ∃ R₀ : ℝ, Real.exp (Real.exp 1) < R₀ ∧ ∀ α : ℂ, R₀ ≤ ‖α‖ →
      ‖limitingCharFun α‖ ≤
        Real.exp
          (-(Real.pi ^ 2 / 2) *
              (charFunDecayConst⁻¹ * α.re ^ 2 - charFunDecayConst * α.im ^ 2) *
              ‖α‖ ^ (-(1 / wigertExponent ‖α‖)) * Real.log ‖α‖ +
            charFunDecayConst * |α.im| * Real.log ‖α‖) := by
  have hc := wigertThetaConst_pos; have heps := tailEps_pos
  have heps128 := tailEps_le_inv_128; have hap := apSupConst_pos
  let R₁ : ℝ := Real.exp (Real.exp (2 * wigertThetaConst + 2))
  let R₀ : ℝ := max R₁ (max (tailThreshold : ℝ) tailEps⁻¹)
  have hR₁_gt : Real.exp (Real.exp 1) < R₁ :=
    Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (by linarith))
  refine ⟨R₀, hR₁_gt.trans_le (le_max_left _ _), fun α hα ↦ ?_⟩
  have hα_R₁ : R₁ ≤ ‖α‖ := (le_max_left _ _).trans hα
  have hα_L₀ : (tailThreshold : ℝ) ≤ ‖α‖ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hα
  have hα_eps : tailEps⁻¹ ≤ ‖α‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans hα
  have h128_le_eps_inv : (128 : ℝ) ≤ tailEps⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) heps]; linarith
  have hα_ge128 : (128 : ℝ) ≤ ‖α‖ := h128_le_eps_inv.trans hα_eps
  have hα_pos : 0 < ‖α‖ := by linarith
  have hlogα_gt1 : 1 < Real.log ‖α‖ := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans_le (by linarith))
  obtain ⟨hθ_lo, hθ_hi⟩ := wigertExponent_bounds hα_R₁
  have hθ_pos : 0 < wigertExponent ‖α‖ := by linarith
  have hinvθ_gt1 : 1 < 1 / wigertExponent ‖α‖ := (one_lt_div hθ_pos).mpr hθ_hi
  have hinvθ_le2 : 1 / wigertExponent ‖α‖ ≤ 2 := (div_le_iff₀ hθ_pos).mpr (by linarith)
  let Xα : ℝ := (tailEps⁻¹ * ‖α‖) ^ (1 / wigertExponent ‖α‖)
  let ℓ : ℕ := ⌊Xα⌋₊ + 1
  have hXα_ge_prod : tailEps⁻¹ * ‖α‖ ≤ Xα := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by nlinarith) hinvθ_gt1.le
  have hXα_gt_α : ‖α‖ < Xα := by nlinarith
  have hXα_pos : 0 < Xα := hα_pos.trans hXα_gt_α
  have hXα_lt_ℓ : Xα < (ℓ : ℝ) := by dsimp [ℓ]; push_cast; exact Nat.lt_floor_add_one Xα
  have hℓ_gt_α : ‖α‖ < (ℓ : ℝ) := hXα_gt_α.trans hXα_lt_ℓ
  have hℓ_L₀ : tailThreshold ≤ ℓ := by exact_mod_cast (hα_L₀.trans_lt hℓ_gt_α).le
  have hℓ_ge2 : 2 ≤ ℓ := tailLoHi_spec.2.2.1.trans hℓ_L₀
  have hXα_le_pow4 : Xα ≤ ‖α‖ ^ 4 :=
    (Real.rpow_le_rpow (by positivity) (by nlinarith : tailEps⁻¹ * ‖α‖ ≤ ‖α‖ ^ 2)
      (by positivity)).trans ((Real.rpow_le_rpow_of_exponent_le (by nlinarith) hinvθ_le2).trans_eq
        (by rw [Real.rpow_ofNat]; ring))
  have hsmall_prod : ∏ m ∈ Finset.Icc 1 (ℓ - 1), ‖componentCharFun m α‖ ≤
      Real.exp (charFunSmallSumConst * |α.im| * Real.log ‖α‖) := by
    have hℓm1_ge1 : 1 ≤ ℓ - 1 := by omega
    have hlog_m1 : 1 + Real.log ((ℓ - 1 : ℕ) : ℝ) ≤ 5 * Real.log ‖α‖ := by
      have h1 : Real.log ((ℓ - 1 : ℕ) : ℝ) ≤ 4 * Real.log ‖α‖ :=
        (Real.log_le_log (Nat.cast_pos.mpr hℓm1_ge1)
          ((Nat.floor_le hXα_pos.le).trans hXα_le_pow4)).trans_eq (by rw [Real.log_pow]; norm_num)
      linarith
    have hsum_div : ∑ m ∈ Finset.Icc 1 (ℓ - 1), (sumTwoSquares m : ℝ) / (m : ℝ) ≤
        5 * harmonicDivConst * Real.log ‖α‖ := by
      have hc_pos := harmonicDivConst_pos
      have hdiv : ∑ m ∈ Finset.Icc 1 (ℓ - 1), (sumTwoSquares m : ℝ) / (m : ℝ) ≤
          harmonicDivConst * (1 + Real.log ((ℓ - 1 : ℕ) : ℝ)) :=
        exists_sum_sumTwoSquares_div_le_log.choose_spec.2 (ℓ - 1) hℓm1_ge1
      nlinarith
    refine ((Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun m hm ↦
      norm_componentCharFun_le_exp_im (Finset.mem_Icc.mp hm).1 α).trans_eq
      ((Real.exp_sum _ _).symm.trans (congrArg Real.exp (Finset.mul_sum _ _ _).symm))).trans
      (Real.exp_le_exp.mpr ?_)
    have := mul_le_mul_of_nonneg_left hsum_div
      (by positivity : 0 ≤ 2 * Real.pi * apSupConst * |α.im|)
    dsimp [charFunSmallSumConst]; linarith
  have hlarge_factor : ∀ m : ℕ, ℓ ≤ m → ‖componentCharFun m α‖ ≤
      Real.exp (-(Real.pi ^ 2 / 2) * (3 * α.re ^ 2 - 5 * α.im ^ 2) * componentVar m) := by
    intro m hmℓ
    have hm3 : 3 ≤ m := by
      have : (128 : ℝ) < (m : ℝ) := hα_ge128.trans_lt (hℓ_gt_α.trans_le (by exact_mod_cast hmℓ))
      exact_mod_cast (by linarith : (3 : ℝ) ≤ (m : ℝ))
    have hθ_m : wigertExponent ‖α‖ ≤ wigertExponent (m : ℝ) :=
      wigertExponent_mono (hR₁_gt.le.trans hα_R₁) (hℓ_gt_α.le.trans (by exact_mod_cast hmℓ))
    have hrpow_ge : tailEps⁻¹ * ‖α‖ ≤ (m : ℝ) ^ wigertExponent (m : ℝ) := by
      calc tailEps⁻¹ * ‖α‖ = Xα ^ wigertExponent ‖α‖ := by
            dsimp [Xα]
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ_pos.ne', Real.rpow_one]
        _ ≤ (m : ℝ) ^ wigertExponent ‖α‖ :=
            Real.rpow_le_rpow hXα_pos.le (hXα_lt_ℓ.le.trans (by exact_mod_cast hmℓ)) hθ_pos.le
        _ ≤ (m : ℝ) ^ wigertExponent (m : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) hθ_m
    have hinv_le : (m : ℝ) ^ (-wigertExponent (m : ℝ)) ≤ (tailEps⁻¹ * ‖α‖)⁻¹ := by
      rw [Real.rpow_neg (by positivity)]; exact inv_anti₀ (by positivity) hrpow_ge
    exact norm_componentCharFun_le_exp_of_small (by omega)
      ((mul_le_mul_of_nonneg_right ((sumTwoSquares_div_le_rpow_neg_wigertExponent hm3).trans
        hinv_le) hα_pos.le).trans_eq (by field_simp [heps.ne', hα_pos.ne']))
  let S_ℓ : ℝ := ∑' n : ℕ, if ℓ ≤ n + 1 then componentVar (n + 1) else 0
  have hnorm_le_exp_S : ‖limitingCharFun α‖ ≤
      Real.exp (-(Real.pi ^ 2 / 2) * (3 * α.re ^ 2 - 5 * α.im ^ 2) * S_ℓ +
        charFunSmallSumConst * |α.im| * Real.log ‖α‖) := by
    have htend_rhs := Real.continuous_exp.continuousAt.tendsto.comp
      ((((summable_componentVar_tail ℓ).hasSum.tendsto_sum_nat).const_mul
        (-(Real.pi ^ 2 / 2) * (3 * α.re ^ 2 - 5 * α.im ^ 2))).add_const
        (charFunSmallSumConst * |α.im| * Real.log ‖α‖))
    refine le_of_tendsto_of_tendsto (hasProd_componentCharFun α).tendsto_prod_nat.norm htend_rhs ?_
    filter_upwards [eventually_ge_atTop (ℓ - 1)] with M hM
    rw [norm_prod]
    have hsplit_range : Finset.range M = Finset.range (ℓ - 1) ∪ Finset.Ico (ℓ - 1) M := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) hM]
    have hdisj : Disjoint (Finset.range (ℓ - 1)) (Finset.Ico (ℓ - 1) M) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦ by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    have hbij_small : (∏ n ∈ Finset.range (ℓ - 1), ‖componentCharFun (n + 1) α‖) =
        ∏ m ∈ Finset.Icc 1 (ℓ - 1), ‖componentCharFun m α‖ :=
      Finset.prod_nbij' (· + 1) (· - 1)
        (fun n hn ↦ by rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega)
        (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega)
        (fun _ _ ↦ by omega) (fun m hm ↦ by rw [Finset.mem_Icc] at hm; omega) (fun _ _ ↦ rfl)
    have hsum_tail_M : (∑ n ∈ Finset.Ico (ℓ - 1) M, componentVar (n + 1)) =
        ∑ n ∈ Finset.range M, if ℓ ≤ n + 1 then componentVar (n + 1) else 0 := by
      have h0 : (∑ n ∈ Finset.range (ℓ - 1), if ℓ ≤ n + 1 then componentVar (n + 1) else 0) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          rw [Finset.mem_range] at hn; simp [show ¬ ℓ ≤ n + 1 by omega]
      rw [hsplit_range, Finset.sum_union hdisj, h0, zero_add]
      exact Finset.sum_congr rfl fun n hn ↦ by
        rw [Finset.mem_Ico] at hn; simp [show ℓ ≤ n + 1 by omega]
    have hlarge_M : (∏ n ∈ Finset.Ico (ℓ - 1) M, ‖componentCharFun (n + 1) α‖) ≤
        Real.exp (-(Real.pi ^ 2 / 2) * (3 * α.re ^ 2 - 5 * α.im ^ 2) *
          ∑ n ∈ Finset.range M, if ℓ ≤ n + 1 then componentVar (n + 1) else 0) :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun n hn ↦
        hlarge_factor (n + 1) (by have := (Finset.mem_Ico.mp hn).1; omega)).trans_eq
        (by rw [← Real.exp_sum, ← Finset.mul_sum, hsum_tail_M])
    dsimp only [Function.comp_apply]
    have hprod_split : (∏ n ∈ Finset.range M, ‖componentCharFun (n + 1) α‖) =
        (∏ n ∈ Finset.range (ℓ - 1), ‖componentCharFun (n + 1) α‖) *
          (∏ n ∈ Finset.Ico (ℓ - 1) M, ‖componentCharFun (n + 1) α‖) := by
      rw [hsplit_range, Finset.prod_union hdisj]
    rw [hprod_split]
    exact (mul_le_mul (hbij_small.trans_le hsmall_prod) hlarge_M
      (by positivity) (by positivity)).trans_eq (by rw [← Real.exp_add, add_comm])
  have hℓ_le_2X : (ℓ : ℝ) ≤ 2 * Xα := by
    have := Nat.floor_le hXα_pos.le; dsimp [ℓ]; push_cast; linarith
  have hlogℓ_lo : (tailEps ^ 2 / 2) * ‖α‖ ^ (-(1 / wigertExponent ‖α‖)) * Real.log ‖α‖ ≤
      Real.log (ℓ : ℝ) / (ℓ : ℝ) := by
    have heps_rpow : (tailEps⁻¹) ^ (1 / wigertExponent ‖α‖) ≤ (tailEps ^ 2)⁻¹ :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hinvθ_le2).trans_eq
        (by rw [Real.rpow_ofNat, inv_pow])
    have hX_le : Xα ≤ (tailEps ^ 2)⁻¹ * ‖α‖ ^ (1 / wigertExponent ‖α‖) := by
      dsimp [Xα]; rw [Real.mul_rpow (by positivity) hα_pos.le]
      exact mul_le_mul_of_nonneg_right heps_rpow (by positivity)
    have hℓ_pos : (0 : ℝ) < ℓ := by positivity
    have hℓ_le_rhs : (ℓ : ℝ) ≤ (2 / tailEps ^ 2) * ‖α‖ ^ (1 / wigertExponent ‖α‖) := by
      linarith [show 2 * ((tailEps ^ 2)⁻¹ * ‖α‖ ^ (1 / wigertExponent ‖α‖)) =
        (2 / tailEps ^ 2) * ‖α‖ ^ (1 / wigertExponent ‖α‖) by ring]
    have hinv_ℓ : (tailEps ^ 2 / 2) * ‖α‖ ^ (-(1 / wigertExponent ‖α‖)) ≤ (ℓ : ℝ)⁻¹ :=
      (le_of_eq (by rw [mul_inv, inv_div, ← Real.rpow_neg hα_pos.le])).trans
        (inv_anti₀ hℓ_pos hℓ_le_rhs)
    exact (mul_le_mul hinv_ℓ (Real.log_le_log hα_pos hℓ_gt_α.le) (by linarith)
      (inv_nonneg.mpr hℓ_pos.le)).trans_eq (by ring)
  have hlogℓ_hi : Real.log (ℓ : ℝ) / (ℓ : ℝ) ≤
      (5 * tailEps) * ‖α‖ ^ (-(1 / wigertExponent ‖α‖)) * Real.log ‖α‖ := by
    have heps_rpow : tailEps⁻¹ ≤ (tailEps⁻¹) ^ (1 / wigertExponent ‖α‖) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith) hinvθ_gt1.le
    have hℓ_ge : tailEps⁻¹ * ‖α‖ ^ (1 / wigertExponent ‖α‖) ≤ (ℓ : ℝ) := by
      refine le_trans ?_ hXα_lt_ℓ.le
      dsimp [Xα]; rw [Real.mul_rpow (by positivity) hα_pos.le]
      exact mul_le_mul_of_nonneg_right heps_rpow (by positivity)
    have hinv_ℓ : (ℓ : ℝ)⁻¹ ≤ tailEps * ‖α‖ ^ (-(1 / wigertExponent ‖α‖)) :=
      (inv_anti₀ (by positivity) hℓ_ge).trans_eq
        (by rw [mul_inv, inv_inv, ← Real.rpow_neg hα_pos.le])
    have hℓ_le_pow5 : (ℓ : ℝ) ≤ ‖α‖ ^ 5 :=
      (by linarith [hXα_le_pow4] : (ℓ : ℝ) ≤ 2 * ‖α‖ ^ 4).trans
        ((mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ ‖α‖)
          (by positivity : 0 ≤ ‖α‖ ^ 4)).trans_eq (by ring))
    have hlog_le : Real.log (ℓ : ℝ) ≤ 5 * Real.log ‖α‖ :=
      (Real.log_le_log (by positivity) hℓ_le_pow5).trans_eq (by rw [Real.log_pow]; norm_num)
    rw [div_eq_mul_inv]
    exact (mul_le_mul hlog_le hinv_ℓ (by positivity) (by positivity)).trans_eq (by ring)
  obtain ⟨hS_lo, hS_hi⟩ := componentVar_tail_bounds hℓ_L₀
  have hlo_c := tailLoHi_spec.1; have hhi_c := tailLoHi_spec.2.1
  let W : ℝ := ‖α‖ ^ (-(1 / wigertExponent ‖α‖)) * Real.log ‖α‖
  have hW_nn : 0 ≤ W := by dsimp [W]; positivity
  have hS_ge_W : charFunConstA * α.re ^ 2 * W ≤ 3 * α.re ^ 2 * S_ℓ := by
    have h1 : (Real.pi ^ (-2 : ℝ) * tailLoConst) * ((tailEps ^ 2 / 2) * W) ≤ S_ℓ :=
      (mul_le_mul_of_nonneg_left (by simpa [W, mul_assoc] using hlogℓ_lo) (by positivity)).trans
        hS_lo
    exact (show charFunConstA * α.re ^ 2 * W =
      3 * α.re ^ 2 * ((Real.pi ^ (-2 : ℝ) * tailLoConst) * ((tailEps ^ 2 / 2) * W)) by
        dsimp [charFunConstA]; ring).trans_le (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hS_le_W : 5 * α.im ^ 2 * S_ℓ ≤ charFunConstB * α.im ^ 2 * W := by
    have h1 : S_ℓ ≤ (apSupConst ^ 2 * tailHiConst) * ((5 * tailEps) * W) :=
      hS_hi.trans
        (mul_le_mul_of_nonneg_left (by simpa [W, mul_assoc] using hlogℓ_hi) (by positivity))
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by dsimp [charFunConstB]; ring)
  have hA_pos : 0 < charFunConstA := by dsimp [charFunConstA]; positivity
  have hC1_pos : 0 < charFunDecayConst := zero_lt_one.trans one_lt_charFunDecayConst
  have hC1_inv_le_A : charFunDecayConst⁻¹ ≤ charFunConstA :=
    (inv_le_comm₀ hC1_pos hA_pos).mpr <| by
      dsimp [charFunDecayConst]
      linarith [le_max_left charFunConstA⁻¹ charFunConstB,
        le_max_left (max charFunConstA⁻¹ charFunConstB) charFunSmallSumConst]
  have hB_le_C1 : charFunConstB ≤ charFunDecayConst := by
    dsimp [charFunDecayConst]
    linarith [le_max_right charFunConstA⁻¹ charFunConstB,
      le_max_left (max charFunConstA⁻¹ charFunConstB) charFunSmallSumConst]
  have hb_le_C1 : charFunSmallSumConst ≤ charFunDecayConst := by
    dsimp [charFunDecayConst]
    linarith [le_max_right (max charFunConstA⁻¹ charFunConstB) charFunSmallSumConst]
  have hquad_cmp : (charFunDecayConst⁻¹ * α.re ^ 2 - charFunDecayConst * α.im ^ 2) * W ≤
      (3 * α.re ^ 2 - 5 * α.im ^ 2) * S_ℓ := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1_inv_le_A (sq_nonneg α.re))
      hW_nn
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB_le_C1 (sq_nonneg α.im)) hW_nn
    linarith
  have hsmall_cmp : charFunSmallSumConst * |α.im| * Real.log ‖α‖ ≤
      charFunDecayConst * |α.im| * Real.log ‖α‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb_le_C1 (abs_nonneg _)) (by linarith)
  refine hnorm_le_exp_S.trans (Real.exp_le_exp.mpr ?_)
  have hneg_pi := mul_le_mul_of_nonpos_left hquad_cmp
    (by nlinarith [sq_nonneg Real.pi] : -(Real.pi ^ 2 / 2) ≤ 0)
  dsimp only [W] at hneg_pi; linarith

end Papers.arxiv_2110_10796
