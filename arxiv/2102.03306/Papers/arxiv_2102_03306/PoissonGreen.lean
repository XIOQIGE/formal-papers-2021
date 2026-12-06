module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Lau Raket, "Differential equations,
   splines and Gaussian processes", arXiv:2102.03306, https://arxiv.org/abs/2102.03306. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03306.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Green's Functions, the Poisson Equation, and Boundary Conditions

This module formalizes Section 2.1 (Green's functions and the Poisson equation), Section 2.2
(homogeneous Dirichlet, homogeneous Neumann, and mixed boundary conditions), and Exercises 1–4 of
Section 5 from Lars Lau Raket, *Differential equations, splines and Gaussian processes*
(`arXiv:2102.03306`).

## Main results

* `Papers.arxiv_2102_03306.deriv_doubleIntegralSolution`,
  `Papers.arxiv_2102_03306.laplaceOp_doubleIntegralSolution`,
  `Papers.arxiv_2102_03306.laplaceOp_doubleIntegralSolution_of_continuous`: the double integral
  $f(t) = -\int_{a_1}^t \int_{a_2}^{s_1} h(s_2)\,\mathrm{d}s_2\,\mathrm{d}s_1$ solves
  $-\partial_t^2 f(t) = h(t)$ almost everywhere on $[0, 1]$ for $h \in L^2([0, 1])$ (and
  everywhere on $\mathbb{R}$ for continuous $h$).
* `Papers.arxiv_2102_03306.IsGreenFunctionOn.greenIntegralOp_laplaceOp_eq`: if $\mathcal{G}$ is a
  Green's function on $\mathscr{H}$, then $\mathscr{G}(-\partial_t^2 f) = f$ on $[0, 1]$ for all
  $f \in \mathscr{H}$.
* `Papers.arxiv_2102_03306.integral_indicatorKernel_mul_deriv`,
  `Papers.arxiv_2102_03306.integral_indicatorKernel_left_mul_deriv_of_eq_zero`: distributional
  derivative identities for $\mathbf{1}_{[s, 1]}(t)$ from Examples 2.1 and 2.2.
* `Papers.arxiv_2102_03306.linearMap_injective_iff_ker_eq_bot`,
  `Papers.arxiv_2102_03306.linearMap_injective_iff_setOf_eq_zero`,
  `Papers.arxiv_2102_03306.laplaceOp_eq_zero_iff_affine`,
  `Papers.arxiv_2102_03306.laplaceOp_not_injective_on_contDiff_two`: kernel triviality criterion
  and Example 2.3 showing that the kernel of $-\partial_t^2$ on $\mathcal{C}^2$ consists of all
  affine functions $f(t) = a t + b$.
* `Papers.arxiv_2102_03306.integral_affineGreenCandidate_mul_laplaceOp`,
  `Papers.arxiv_2102_03306.affineGreenCandidate_symm_imp_affine`: Example 2.4 integration by
  parts identity and symmetry characterization for
  $\mathcal{G}(s, t) = -(t - s)\mathbf{1}_{[s, 1]}(t) + a_1(s) t + a_0(s)$.
* `Papers.arxiv_2102_03306.affineGreenCandidate_eq_dirichletGreen`,
  `Papers.arxiv_2102_03306.isGreenFunctionOn_dirichletGreen`: Example 2.5 derivation and Green's
  function property of the Brownian bridge kernel $\mathcal{G}(s, t) = \min(s, t) - s t$ under
  homogeneous Dirichlet boundary conditions.
* `Papers.arxiv_2102_03306.laplaceOp_eq_zero_and_neumann_iff_const`,
  `Papers.arxiv_2102_03306.eq_zero_of_laplaceOp_eq_zero_of_neumann_and_zero`,
  `Papers.arxiv_2102_03306.equalEndpointDeriv_counterexample`: Example 2.6 characterization of
  the homogeneous Neumann kernel and counterexample to the literal $f'(0) = f'(1)$ display on
  line 225.
* `Papers.arxiv_2102_03306.affineGreenCandidate_eq_mixedGreen`,
  `Papers.arxiv_2102_03306.isGreenFunctionOn_mixedGreen`: Example 2.7 derivation and Green's
  function property of the Brownian motion kernel $\mathcal{G}(s, t) = \min(s, t)$ under mixed
  boundary conditions $f(0) = f'(1) = 0$.
* `Papers.arxiv_2102_03306.exercise1_dirichlet_has_unit_laplaceOp`,
  `Papers.arxiv_2102_03306.exercise1_mixed_has_unit_laplaceOp`,
  `Papers.arxiv_2102_03306.exercise1_neumann_no_unit_laplaceOp`,
  `Papers.arxiv_2102_03306.zeroIntegralSubspace`,
  `Papers.arxiv_2102_03306.periodicEndpointsSubspace`,
  `Papers.arxiv_2102_03306.symmetricAboutHalfSubspace`,
  `Papers.arxiv_2102_03306.oddAboutHalfSubspace`: solutions to Exercises 1–4 of Section 5.
-/

public section

namespace Papers.arxiv_2102_03306

open MeasureTheory Set Real intervalIntegral
open scoped Topology

/-! ### 1. The Poisson Equation and the Double-Integral Solution (Section 2.1) -/

/-- For a continuous function $h : \mathbb{R} \to \mathbb{R}$, the double-integral solution
$f(t) = -\int_{a_1}^t \int_{a_2}^{s_1} h(s_2)\,\mathrm{d}s_2\,\mathrm{d}s_1$ has derivative
$-\int_{a_2}^t h(s_2)\,\mathrm{d}s_2$ at every $t \in \mathbb{R}$ (`1note.tex:125`). -/
theorem hasDerivAt_doubleIntegralSolution {h : ℝ → ℝ} (hh : Continuous h) (a₁ a₂ t : ℝ) :
    HasDerivAt (doubleIntegralSolution a₁ a₂ h) (-∫ s₂ in a₂..t, h s₂) t := by
  have hprim_cont : Continuous (fun s₁ ↦ ∫ s₂ in a₂..s₁, h s₂) :=
    continuous_iff_continuousAt.mpr fun s₁ ↦
      (hh.integral_hasStrictDerivAt a₂ s₁).hasDerivAt.continuousAt
  rw [doubleIntegralSolution_def]
  exact (hprim_cont.integral_hasStrictDerivAt a₁ t).hasDerivAt.neg

/-- The first derivative of the double-integral solution is
$f'(t) = -\int_{a_2}^t h(s_2)\,\mathrm{d}s_2$ (`1note.tex:125`). -/
theorem deriv_doubleIntegralSolution {h : ℝ → ℝ} (hh : Continuous h) (a₁ a₂ t : ℝ) :
    deriv (doubleIntegralSolution a₁ a₂ h) t = -∫ s₂ in a₂..t, h s₂ :=
  (hasDerivAt_doubleIntegralSolution hh a₁ a₂ t).deriv

/-- The double-integral solution $f(t) = -\int_{a_1}^t \int_{a_2}^{s_1} h(s_2)\,\mathrm{d}s_2\,
\mathrm{d}s_1$ solves the one-dimensional Poisson equation $-\partial_t^2 f(t) = h(t)$ almost
everywhere on $[0, 1]$ (with classical $C^1$ first derivative on $[0, 1]$ and everywhere on
$(0, 1)$) for any $h \in L^2([0, 1])$ (Eq. (3), `1note.tex:121-126`). -/
theorem laplaceOp_doubleIntegralSolution {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Icc (0 : ℝ) 1)))
    {a₁ a₂ : ℝ} (ha₁ : a₁ ∈ Icc (0 : ℝ) 1) (ha₂ : a₂ ∈ Icc (0 : ℝ) 1) :
    (∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (doubleIntegralSolution a₁ a₂ h)
        (-∫ s₂ in a₂..t, h s₂) (Icc (0 : ℝ) 1) t) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (doubleIntegralSolution a₁ a₂ h) (-∫ s₂ in a₂..t, h s₂) t) ∧
    (∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      HasDerivAt (deriv (doubleIntegralSolution a₁ a₂ h)) (-h t) t ∧
        laplaceOp (doubleIntegralSolution a₁ a₂ h) t = h t) := by
  have h_fin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have hIntOn : IntegrableOn h (Icc (0 : ℝ) 1) volume :=
    hh.integrable (by norm_num)
  have hInt : IntervalIntegrable h volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact hIntOn.mono_set Ioc_subset_Icc_self
  let g : ℝ → ℝ := fun s₁ ↦ ∫ s₂ in a₂..s₁, h s₂
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) := by
    have ha₂' : a₂ ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le (by norm_num)]
    have hcont' := intervalIntegral.continuousOn_primitive_interval' hInt ha₂'
    rwa [uIcc_of_le (by norm_num)] at hcont'
  have hg_int : IntervalIntegrable g volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact (hg_cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h_within : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (doubleIntegralSolution a₁ a₂ h) (-g t) (Icc (0 : ℝ) 1) t := by
    intro t ht
    have hfact : Fact (t ∈ Icc (0 : ℝ) 1) := ⟨ht⟩
    have hg_int_sub : IntervalIntegrable g volume a₁ t := by
      refine hg_int.mono_set ?_
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using uIcc_subset_Icc ha₁ ht
    have hg_meas : StronglyMeasurableAtFilter g (𝓝[Icc (0 : ℝ) 1] t) :=
      hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    have h_deriv := intervalIntegral.integral_hasDerivWithinAt_right
      hg_int_sub (s := Icc (0 : ℝ) 1) (t := Icc (0 : ℝ) 1) hg_meas (hg_cont t ht)
    rw [doubleIntegralSolution_def]
    exact h_deriv.neg.congr (fun _ _ ↦ rfl) rfl
  have h_oo : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (doubleIntegralSolution a₁ a₂ h) (-g t) t := fun t ht ↦
    (h_within t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨h_within, h_oo, ?_⟩
  have h_ae_deriv : ∀ᵐ t, t ∈ uIcc (0 : ℝ) 1 →
      ∀ c ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x ↦ ∫ s₂ in c..x, h s₂) (h t) t :=
    hInt.ae_hasDerivAt_integral
  have h_ae_mem : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), t ∈ Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have h_ne0 : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), t ≠ 0 :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  have h_ne1 : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), t ≠ 1 :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  have h_ae_deriv_r : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      t ∈ uIcc (0 : ℝ) 1 →
        ∀ c ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x ↦ ∫ s₂ in c..x, h s₂) (h t) t :=
    ae_restrict_of_ae h_ae_deriv
  filter_upwards [h_ae_mem, h_ne0, h_ne1, h_ae_deriv_r] with t ht ht0 ht1 h_dt
  have ht_oo : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
  have ht' : t ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le (by norm_num)]
  have ha₂' : a₂ ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le (by norm_num)]
  have hg_d : HasDerivAt (fun u ↦ -g u) (-h t) t := (h_dt ht' a₂ ha₂').neg
  have h_eq : deriv (doubleIntegralSolution a₁ a₂ h) =ᶠ[𝓝 t] fun u ↦ -g u := by
    filter_upwards [isOpen_Ioo.mem_nhds ht_oo] with u hu
    exact (h_oo u hu).deriv
  have h2 : HasDerivAt (deriv (doubleIntegralSolution a₁ a₂ h)) (-h t) t :=
    hg_d.congr_of_eventuallyEq h_eq
  exact ⟨h2, by rw [laplaceOp_apply, h2.deriv, neg_neg]⟩

/-- For any continuous function $h : \mathbb{R} \to \mathbb{R}$, the double-integral solution
$f(t) = -\int_{a_1}^t \int_{a_2}^{s_1} h(s_2)\,\mathrm{d}s_2\,\mathrm{d}s_1$ solves the
one-dimensional Poisson equation $-\partial_t^2 f(t) = h(t)$ everywhere on $\mathbb{R}$
(Eq. (3), `1note.tex:121-126`). -/
theorem laplaceOp_doubleIntegralSolution_of_continuous {h : ℝ → ℝ} (hh : Continuous h)
    (a₁ a₂ t : ℝ) :
    laplaceOp (doubleIntegralSolution a₁ a₂ h) t = h t := by
  have hderiv : deriv (doubleIntegralSolution a₁ a₂ h) = fun u ↦ -∫ s₂ in a₂..u, h s₂ :=
    funext (deriv_doubleIntegralSolution hh a₁ a₂)
  have h2 : HasDerivAt (deriv (doubleIntegralSolution a₁ a₂ h)) (-h t) t := by
    rw [hderiv]
    exact (hh.integral_hasStrictDerivAt a₂ t).hasDerivAt.neg
  rw [laplaceOp_apply, h2.deriv, neg_neg]

/-- If $\mathcal{G}$ is a Green's function on a class $\mathscr{H}$, then integrating
$\mathcal{G}(s, t)$ against $-\partial_t^2 f(t)$ over $[0, 1]$ reproduces $f(s)$ for all
$f \in \mathscr{H}$ and $s \in [0, 1]$ (`1note.tex:136-168`). -/
theorem IsGreenFunctionOn.integral_mul_laplaceOp_eq {G : ℝ → ℝ → ℝ} {H : Set (ℝ → ℝ)}
    (hG : IsGreenFunctionOn G H) {f : ℝ → ℝ} (hf : f ∈ H) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, G s t * laplaceOp f t) = f s :=
  ((isGreenFunctionOn_def G H).mp hG).2 f hf s hs

/-- If $\mathcal{G}$ is a Green's function on $\mathscr{H}$, then the integral operator
$\mathscr{G}$ is a left inverse to the Laplace operator $-\partial_t^2$ on $\mathscr{H}$:
$(\mathscr{G}(-\partial_t^2 f))(s) = f(s)$ for all $f \in \mathscr{H}$ and $s \in [0, 1]$
(Eq. (4), `1note.tex:136-138`). -/
theorem IsGreenFunctionOn.greenIntegralOp_laplaceOp_eq {G : ℝ → ℝ → ℝ} {H : Set (ℝ → ℝ)}
    (hG : IsGreenFunctionOn G H) {f : ℝ → ℝ} (hf : f ∈ H) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    greenIntegralOp G (laplaceOp f) s = f s := by
  rcases (isGreenFunctionOn_def G H).mp hG with ⟨hsym, hrep⟩
  rw [greenIntegralOp_apply, ← hrep f hf s hs]
  refine integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [hsym t ht s hs]

/-! ### 2. Examples 2.1 and 2.2: Distributional Derivative of the Indicator Kernel -/

/-- **Example 2.1** (`1note.tex:144-154`): for any continuously
differentiable function $f : \mathbb{R} \to \mathbb{R}$ and $a \in [0, 1]$, integrating the
indicator step kernel $\mathbf{1}_{[a, 1]}(t)$ against $f'(t)$ over $[0, 1]$ yields
$f(1) - f(a)$. -/
theorem integral_indicatorKernel_mul_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, indicatorKernel a t * deriv f t) = f 1 - f a := by
  have hdf : Continuous (deriv f) := hf.continuous_deriv_one
  have hdiff : Differentiable ℝ f := (contDiff_one_iff_deriv.mp hf).1
  have heq1 : EqOn (fun _ : ℝ ↦ (0 : ℝ)) (fun t ↦ indicatorKernel a t * deriv f t) (uIoo 0 a) := by
    intro t ht
    rw [uIoo_of_le ha.1] at ht
    simp [indicatorKernel_of_lt ht.2]
  have heq2 : EqOn (deriv f) (fun t ↦ indicatorKernel a t * deriv f t) (uIcc a 1) := by
    intro t ht
    rw [uIcc_of_le ha.2] at ht
    simp [indicatorKernel_of_mem ht.1 ht.2]
  have hint1 : IntervalIntegrable (fun t ↦ indicatorKernel a t * deriv f t) volume 0 a :=
    IntervalIntegrable.zero.congr_uIoo heq1
  have hint2 : IntervalIntegrable (fun t ↦ indicatorKernel a t * deriv f t) volume a 1 :=
    (hdf.intervalIntegrable a 1).congr (heq2.mono uIoc_subset_uIcc)
  rw [← integral_add_adjacent_intervals hint1 hint2]
  have hval1 : (∫ t in (0 : ℝ)..a, indicatorKernel a t * deriv f t) = 0 := by
    rw [← integral_congr_uIoo heq1, intervalIntegral.integral_zero]
  have hval2 : (∫ t in a..1, indicatorKernel a t * deriv f t) = f 1 - f a := by
    rw [← integral_congr heq2,
      integral_deriv_eq_sub (fun x _ ↦ hdiff x) (hdf.intervalIntegrable a 1)]
  rw [hval1, hval2, zero_add]

/-- Distributional integration-by-parts form of Example 2.1
(`1note.tex:149-153`): if $f \in \mathcal{C}^1$ satisfies $f(1) = 0$, then
$-\int_0^1 \mathbf{1}_{[a, 1]}(t) f'(t)\,\mathrm{d}t = f(a)$ for all $a \in [0, 1]$. -/
theorem neg_integral_indicatorKernel_mul_deriv_of_eq_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hf1 : f 1 = 0) :
    -(∫ t in (0 : ℝ)..1, indicatorKernel a t * deriv f t) = f a := by
  rw [integral_indicatorKernel_mul_deriv hf ha, hf1, zero_sub, neg_neg]

/-- **Example 2.2** (`1note.tex:171-174`): for any continuously differentiable function
$f : \mathbb{R} \to \mathbb{R}$ and $t \in [0, 1]$, integrating $\mathcal{G}(s, t) =
\mathbf{1}_{[s, 1]}(t)$ against $f'(s)$ with respect to $s \in [0, 1]$ yields $f(t) - f(0)$. -/
theorem integral_indicatorKernel_left_mul_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..1, indicatorKernel s t * deriv f s) = f t - f 0 := by
  have hdf : Continuous (deriv f) := hf.continuous_deriv_one
  have hdiff : Differentiable ℝ f := (contDiff_one_iff_deriv.mp hf).1
  have heq1 : EqOn (deriv f) (fun s ↦ indicatorKernel s t * deriv f s) (uIcc 0 t) := by
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    simp [indicatorKernel_of_mem hs.2 ht.2]
  have heq2 : EqOn (fun _ : ℝ ↦ (0 : ℝ)) (fun s ↦ indicatorKernel s t * deriv f s) (uIoo t 1) := by
    intro s hs
    rw [uIoo_of_le ht.2] at hs
    simp [indicatorKernel_of_lt hs.1]
  have hint1 : IntervalIntegrable (fun s ↦ indicatorKernel s t * deriv f s) volume 0 t :=
    (hdf.intervalIntegrable 0 t).congr (heq1.mono uIoc_subset_uIcc)
  have hint2 : IntervalIntegrable (fun s ↦ indicatorKernel s t * deriv f s) volume t 1 :=
    IntervalIntegrable.zero.congr_uIoo heq2
  rw [← integral_add_adjacent_intervals hint1 hint2]
  have hval1 : (∫ s in (0 : ℝ)..t, indicatorKernel s t * deriv f s) = f t - f 0 := by
    rw [← integral_congr heq1,
      integral_deriv_eq_sub (fun x _ ↦ hdiff x) (hdf.intervalIntegrable 0 t)]
  have hval2 : (∫ s in t..1, indicatorKernel s t * deriv f s) = 0 := by
    rw [← integral_congr_uIoo heq2, intervalIntegral.integral_zero]
  rw [hval1, hval2, add_zero]

/-- **Example 2.2** (`1note.tex:171-174`): $\mathcal{G}(s, t) = \mathbf{1}_{[s, 1]}(t)$ is a
Green's function for the first-order derivative operator $\partial_t$ on $\{f \in \mathcal{C}^1 :
f(0) = 0\}$, satisfying $\int_0^1 \mathbf{1}_{[s, 1]}(t) f'(s)\,\mathrm{d}s = f(t)$ for all
$t \in [0, 1]$. -/
theorem integral_indicatorKernel_left_mul_deriv_of_eq_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hf0 : f 0 = 0) :
    (∫ s in (0 : ℝ)..1, indicatorKernel s t * deriv f s) = f t := by
  rw [integral_indicatorKernel_left_mul_deriv hf ht, hf0, sub_zero]

/-! ### 3. Kernel Triviality and Example 2.3 (Affine Kernel of the Laplace Operator) -/

/-- A linear operator $L : H \to V$ is injective if and only if its kernel is trivial:
$\ker(L) = \{f \in H : L f = 0\} = \{0\}$ (`1note.tex:176-180`). -/
theorem linearMap_injective_iff_ker_eq_bot {R H V : Type*} [Ring R] [AddCommGroup H]
    [AddCommGroup V] [Module R H] [Module R V] (L : H →ₗ[R] V) :
    Function.Injective L ↔ LinearMap.ker L = ⊥ :=
  LinearMap.ker_eq_bot.symm

/-- Set-level formulation of kernel triviality for a linear operator $L : H \to V$:
$L$ is injective if and only if $\{f \in H : L f = 0\} = \{0\}$ (`1note.tex:178`). -/
theorem linearMap_injective_iff_setOf_eq_zero {R H V : Type*} [Ring R] [AddCommGroup H]
    [AddCommGroup V] [Module R H] [Module R V] (L : H →ₗ[R] V) :
    Function.Injective L ↔ {f : H | L f = 0} = {0} := by
  rw [linearMap_injective_iff_ker_eq_bot, ← SetLike.coe_set_eq]
  rfl

/-- Every affine function $f(t) = a t + b$ is twice continuously differentiable on $\mathbb{R}$
(`1note.tex:182-191`). -/
theorem contDiff_two_affine (a b : ℝ) : ContDiff ℝ 2 (fun t ↦ a * t + b) :=
  (contDiff_const.mul contDiff_id).add contDiff_const

private theorem hasDerivAt_affine (a b t : ℝ) :
    HasDerivAt (fun u ↦ a * u + b) a t := by
  simpa using ((hasDerivAt_id t).const_mul a).add_const b

private theorem deriv_affine (a b : ℝ) :
    deriv (fun u ↦ a * u + b) = fun _ ↦ a := by
  ext t
  exact (hasDerivAt_affine a b t).deriv

/-- Every affine function $f(t) = a t + b$ lies in the kernel of the Laplace operator
$-\partial_t^2$ (`1note.tex:183-190`). -/
theorem laplaceOp_affine (a b t : ℝ) : laplaceOp (fun u ↦ a * u + b) t = 0 := by
  rw [laplaceOp_apply, deriv_affine, deriv_const, neg_zero]

/-- If $f \in \mathcal{C}^2(\mathbb{R})$ satisfies $-\partial_t^2 f(t) = 0$ for all $t$, then
$f'(t) = f'(0)$ for all $t \in \mathbb{R}$. -/
theorem deriv_eq_const_of_laplaceOp_eq_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hL : ∀ t, laplaceOp f t = 0) (t : ℝ) : deriv f t = deriv f 0 := by
  have hdd : ∀ x, deriv (deriv f) x = 0 := fun x ↦ by
    have hx := hL x
    rw [laplaceOp_apply, neg_eq_zero] at hx
    exact hx
  exact is_const_of_deriv_eq_zero hf.differentiable_deriv_two hdd t 0

/-- **Example 2.3** (`1note.tex:182-193`): if $f \in \mathcal{C}^2(\mathbb{R})$ lies in the kernel
of the Laplace operator ($-\partial_t^2 f(t) = 0$ for all $t$), then $f$ is the affine function
$f(t) = f'(0) t + f(0)$. -/
theorem eq_affine_of_laplaceOp_eq_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hL : ∀ t, laplaceOp f t = 0) (t : ℝ) : f t = deriv f 0 * t + f 0 := by
  have hdiff_f : Differentiable ℝ f := ((contDiff_succ_iff_deriv (n := 1)).mp hf).1
  let g : ℝ → ℝ := fun x ↦ f x - (deriv f 0 * x + f 0)
  have hg_deriv : ∀ x, HasDerivAt g 0 x := fun x ↦ by
    have h1 : HasDerivAt f (deriv f 0) x := by
      rw [← deriv_eq_const_of_laplaceOp_eq_zero hf hL x]
      exact (hdiff_f x).hasDerivAt
    have h2 : HasDerivAt (fun u ↦ deriv f 0 * u + f 0) (deriv f 0) x :=
      hasDerivAt_affine (deriv f 0) (f 0) x
    simpa [g] using h1.fun_sub h2
  have hg_diff : Differentiable ℝ g := fun x ↦ (hg_deriv x).differentiableAt
  have hg_zero : ∀ x, deriv g x = 0 := fun x ↦ (hg_deriv x).deriv
  have hgt : g t = g 0 := is_const_of_deriv_eq_zero hg_diff hg_zero t 0
  dsimp [g] at hgt
  linarith

/-- **Example 2.3** (`1note.tex:187-191`): for $f \in \mathcal{C}^2(\mathbb{R})$, the Laplace
equation $-\partial_t^2 f(t) = 0$ holds for all $t$ if and only if $f$ is an affine function
$f(t) = a t + b$. -/
theorem laplaceOp_eq_zero_iff_affine {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    (∀ t, laplaceOp f t = 0) ↔ ∃ a b : ℝ, ∀ t, f t = a * t + b := by
  constructor
  · intro hL
    exact ⟨deriv f 0, f 0, eq_affine_of_laplaceOp_eq_zero hf hL⟩
  · rintro ⟨a, b, hfab⟩
    have hf_eq : f = fun t ↦ a * t + b := funext hfab
    rw [hf_eq]
    exact laplaceOp_affine a b

/-- **Example 2.3** (`1note.tex:191`): the Laplace operator $-\partial_t^2$ is not injective on
$\mathcal{C}^2$, since distinct affine functions have the same image $0$. -/
theorem laplaceOp_not_injective_on_contDiff_two :
    ∃ f g : ℝ → ℝ, ContDiff ℝ 2 f ∧ ContDiff ℝ 2 g ∧ f ≠ g ∧
      ∀ t, laplaceOp f t = laplaceOp g t := by
  refine ⟨fun t ↦ 1 * t + 0, fun t ↦ 0 * t + 0, contDiff_two_affine 1 0,
    contDiff_two_affine 0 0, ?_, fun t ↦ ?_⟩
  · intro h
    have h1 := congr_fun h 1
    norm_num at h1
  · rw [laplaceOp_affine, laplaceOp_affine]

/-! ### 4. Example 2.4: General Piecewise-Affine Green's Function Candidate -/

private theorem integral_affine_mul_laplaceOp {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (c₁ c₀ u v : ℝ) :
    (∫ t in u..v, (c₁ * t + c₀) * laplaceOp f t) =
      (c₁ * f v - (c₁ * v + c₀) * deriv f v) -
        (c₁ * f u - (c₁ * u + c₀) * deriv f u) := by
  have hdiff_f : Differentiable ℝ f := ((contDiff_succ_iff_deriv (n := 1)).mp hf).1
  have hdiff_df : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hcont_ddf : Continuous (deriv (deriv f)) := hf.deriv'.continuous_deriv_one
  let F : ℝ → ℝ := fun t ↦ c₁ * f t - (c₁ * t + c₀) * deriv f t
  have hF : ∀ t ∈ uIcc u v, HasDerivAt F ((c₁ * t + c₀) * laplaceOp f t) t := by
    intro t _
    have h1 : HasDerivAt (fun x ↦ c₁ * f x) (c₁ * deriv f t) t :=
      (hdiff_f t).hasDerivAt.const_mul c₁
    have h2 : HasDerivAt (fun x ↦ (c₁ * x + c₀) * deriv f x)
        (c₁ * deriv f t + (c₁ * t + c₀) * deriv (deriv f) t) t :=
      (hasDerivAt_affine c₁ c₀ t).mul (hdiff_df t).hasDerivAt
    refine (h1.sub h2).congr_deriv ?_
    rw [laplaceOp_apply]
    ring
  have hint : IntervalIntegrable (fun t ↦ (c₁ * t + c₀) * laplaceOp f t) volume u v := by
    have hcont : Continuous (fun t ↦ (c₁ * t + c₀) * laplaceOp f t) := by
      rw [laplaceOp_def]
      exact ((continuous_const.mul continuous_id).add continuous_const).mul hcont_ddf.neg
    exact hcont.intervalIntegrable u v
  exact integral_eq_sub_of_hasDerivAt hF hint

/-- **Example 2.4, Eq. (7)** (`1note.tex:197-215`):
fundamental integration-by-parts identity for the piecewise-affine Green's function candidate
$\mathcal{G}(s, t) = -(t - s)\mathbf{1}_{[s, 1]}(t) + a_1(s) t + a_0(s)$ against
$-\partial_t^2 f(t)$ for any $f \in \mathcal{C}^2$ and $s \in [0, 1]$. -/
theorem integral_affineGreenCandidate_mul_laplaceOp (a₁ a₀ : ℝ → ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, affineGreenCandidate a₁ a₀ s t * laplaceOp f t) =
      f s + (1 - s - a₁ s - a₀ s) * deriv f 1 + a₀ s * deriv f 0 +
        (a₁ s - 1) * f 1 - a₁ s * f 0 := by
  have hcont_ddf : Continuous (deriv (deriv f)) := hf.deriv'.continuous_deriv_one
  have hcont_L : Continuous (laplaceOp f) := by
    rw [laplaceOp_def]
    exact hcont_ddf.neg
  have heq1 : EqOn (fun t ↦ (a₁ s * t + a₀ s) * laplaceOp f t)
      (fun t ↦ affineGreenCandidate a₁ a₀ s t * laplaceOp f t) (uIcc 0 s) := by
    intro t ht
    rw [uIcc_of_le hs.1] at ht
    rcases eq_or_lt_of_le ht.2 with rfl | hts
    · simp [affineGreenCandidate_apply]
    · simp [affineGreenCandidate_apply, indicatorKernel_of_lt hts]
  have heq2 : EqOn (fun t ↦ ((a₁ s - 1) * t + (s + a₀ s)) * laplaceOp f t)
      (fun t ↦ affineGreenCandidate a₁ a₀ s t * laplaceOp f t) (uIcc s 1) := by
    intro t ht
    rw [uIcc_of_le hs.2] at ht
    simp only [affineGreenCandidate_apply, indicatorKernel_of_mem ht.1 ht.2]
    ring
  have hint1 : IntervalIntegrable
      (fun t ↦ affineGreenCandidate a₁ a₀ s t * laplaceOp f t) volume 0 s := by
    have hc : Continuous (fun t ↦ (a₁ s * t + a₀ s) * laplaceOp f t) :=
      ((continuous_const.mul continuous_id).add continuous_const).mul hcont_L
    exact (hc.intervalIntegrable 0 s).congr (heq1.mono uIoc_subset_uIcc)
  have hint2 : IntervalIntegrable
      (fun t ↦ affineGreenCandidate a₁ a₀ s t * laplaceOp f t) volume s 1 := by
    have hc : Continuous (fun t ↦ ((a₁ s - 1) * t + (s + a₀ s)) * laplaceOp f t) :=
      ((continuous_const.mul continuous_id).add continuous_const).mul hcont_L
    exact (hc.intervalIntegrable s 1).congr (heq2.mono uIoc_subset_uIcc)
  rw [← integral_add_adjacent_intervals hint1 hint2, ← integral_congr heq1, ← integral_congr heq2,
    integral_affine_mul_laplaceOp hf, integral_affine_mul_laplaceOp hf]
  ring

/-- In the piecewise-affine candidate $\mathcal{G}(s, t) = -(t - s)\mathbf{1}_{[s, 1]}(t) +
a_1(s) t + a_0(s)$, evaluation at $t = 0$ gives $\mathcal{G}(s, 0) = a_0(s)$ for all $s \ge 0$
(`1note.tex:238, 260`). -/
theorem affineGreenCandidate_zero_right (a₁ a₀ : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    affineGreenCandidate a₁ a₀ s 0 = a₀ s := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp [affineGreenCandidate_apply]
  · simp [affineGreenCandidate_apply, indicatorKernel_of_lt hpos]

/-- In the piecewise-affine candidate $\mathcal{G}(s, t) = -(t - s)\mathbf{1}_{[s, 1]}(t) +
a_1(s) t + a_0(s)$, evaluation at $t = 1$ gives $\mathcal{G}(s, 1) = -(1 - s) + a_1(s) + a_0(s)$
for all $s \le 1$ (`1note.tex:242`). -/
theorem affineGreenCandidate_one_right (a₁ a₀ : ℝ → ℝ) {s : ℝ} (hs : s ≤ 1) :
    affineGreenCandidate a₁ a₀ s 1 = -(1 - s) + a₁ s + a₀ s := by
  simp only [affineGreenCandidate_apply, indicatorKernel_of_mem hs le_rfl]
  ring

/-- **Example 2.4** (`1note.tex:214`): if the piecewise-affine Green's function candidate
$\mathcal{G}(s, t) = -(t - s)\mathbf{1}_{[s, 1]}(t) + a_1(s) t + a_0(s)$ is symmetric on
$[0, 1]^2$, then both $a_0$ and $a_1$ are first-order affine functions on $[0, 1]$. -/
theorem affineGreenCandidate_symm_imp_affine {a₁ a₀ : ℝ → ℝ}
    (hsym : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      affineGreenCandidate a₁ a₀ s t = affineGreenCandidate a₁ a₀ t s) :
    (∀ s ∈ Icc (0 : ℝ) 1, a₀ s = (a₁ 0 - 1) * s + a₀ 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, a₁ s = (a₁ 1 - a₁ 0) * s + a₁ 0) := by
  have ha₀ : ∀ s ∈ Icc (0 : ℝ) 1, a₀ s = (a₁ 0 - 1) * s + a₀ 0 := by
    intro s hs
    have h0 := hsym s hs 0 ⟨le_rfl, zero_le_one⟩
    rw [affineGreenCandidate_zero_right a₁ a₀ hs.1,
      affineGreenCandidate_apply, indicatorKernel_of_mem hs.1 hs.2] at h0
    linarith
  refine ⟨ha₀, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · ring
  · have h1 := hsym s hs 1 ⟨zero_le_one, le_rfl⟩
    rw [affineGreenCandidate_one_right a₁ a₀ hs.2, affineGreenCandidate_apply,
      indicatorKernel_of_lt hs1, ha₀ s hs, ha₀ 1 ⟨zero_le_one, le_rfl⟩] at h1
    linarith

/-! ### 5. Example 2.5: Homogeneous Dirichlet Boundary Conditions and Brownian Bridge Kernel -/

/-- The subspace of $\mathcal{C}^2$ functions satisfying homogeneous Dirichlet boundary conditions
$f(0) = f(1) = 0$ as an $\mathbb{R}$-submodule of $\mathbb{R} \to \mathbb{R}$
(`1note.tex:220-227`). -/
def homogeneousDirichletSubspace : Submodule ℝ (ℝ → ℝ) where
  carrier := {f : ℝ → ℝ | ContDiff ℝ 2 f ∧ SatisfiesHomogeneousDirichlet f}
  zero_mem' := ⟨contDiff_const, by simp [satisfiesHomogeneousDirichlet_iff]⟩
  add_mem' {f g} hf hg := by
    rcases hf with ⟨hf1, hf2⟩
    rcases hg with ⟨hg1, hg2⟩
    refine ⟨hf1.add hg1, ?_⟩
    rw [satisfiesHomogeneousDirichlet_iff] at hf2 hg2 ⊢
    exact ⟨by simp [hf2.1, hg2.1], by simp [hf2.2, hg2.2]⟩
  smul_mem' c {f} hf := by
    rcases hf with ⟨hf1, hf2⟩
    refine ⟨contDiff_const.smul hf1, ?_⟩
    rw [satisfiesHomogeneousDirichlet_iff] at hf2 ⊢
    exact ⟨by simp [hf2.1], by simp [hf2.2]⟩

/-- Membership characterization for `homogeneousDirichletSubspace`. -/
@[simp]
theorem mem_homogeneousDirichletSubspace_iff (f : ℝ → ℝ) :
    f ∈ homogeneousDirichletSubspace ↔ ContDiff ℝ 2 f ∧ SatisfiesHomogeneousDirichlet f := by
  rfl

/-- **Example 2.5** (`1note.tex:233-236`): on the subspace of
$\mathcal{C}^2$ functions satisfying homogeneous Dirichlet boundary conditions $f(0) = f(1) = 0$,
the kernel of the Laplace operator $-\partial_t^2$ is trivial ($\ker(-\partial_t^2) = \{0\}$). -/
theorem eq_zero_of_laplaceOp_eq_zero_of_dirichlet {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hbc : SatisfiesHomogeneousDirichlet f) (hL : ∀ t, laplaceOp f t = 0) (t : ℝ) :
    f t = 0 := by
  rcases (satisfiesHomogeneousDirichlet_iff f).mp hbc with ⟨hf0, hf1⟩
  have haff := eq_affine_of_laplaceOp_eq_zero hf hL
  have h1 := haff 1
  have hdf0 : deriv f 0 = 0 := by linarith
  rw [haff t, hdf0, hf0]
  ring

/-- **Example 2.5** (`1note.tex:237-244`): imposing homogeneous Dirichlet boundary conditions
$\mathcal{G}(s, 0) = 0$ and $\mathcal{G}(s, 1) = 0$ on the piecewise-affine candidate
$\mathcal{G}(s, t) = -(t - s)\mathbf{1}_{[s, 1]}(t) + a_1(s) t + a_0(s)$ for $s \in [0, 1]$
uniquely determines $a_0(s) = 0$ and $a_1(s) = 1 - s$. -/
theorem affineGreenCandidate_dirichlet_coeffs (a₁ a₀ : ℝ → ℝ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    affineGreenCandidate a₁ a₀ s 0 = 0 ∧ affineGreenCandidate a₁ a₀ s 1 = 0 ↔
      a₀ s = 0 ∧ a₁ s = 1 - s := by
  rw [affineGreenCandidate_zero_right a₁ a₀ hs.1, affineGreenCandidate_one_right a₁ a₀ hs.2]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨h0, by linarith⟩

/-- **Example 2.5, Eq. (8)** (`1note.tex:246`): for all
$s \in \mathbb{R}$ and $t \le 1$, the piecewise-affine candidate with $a_1(s) = 1 - s$ and
$a_0(s) = 0$ equals the homogeneous Dirichlet Green's function
$\mathcal{G}(s, t) = \min(s, t) - s t$. -/
theorem affineGreenCandidate_eq_dirichletGreen (s : ℝ) {t : ℝ} (ht : t ≤ 1) :
    affineGreenCandidate (fun u ↦ 1 - u) (fun _ ↦ 0) s t = dirichletGreen s t := by
  rw [affineGreenCandidate_apply, dirichletGreen_apply]
  by_cases hst : s ≤ t
  · rw [indicatorKernel_of_mem hst ht, min_eq_left hst]
    ring
  · have hts : t < s := lt_of_not_ge hst
    rw [indicatorKernel_of_lt hts, min_eq_right hts.le]
    ring

/-- **Example 2.5** (`1note.tex:233-250`): for any $f \in \mathcal{C}^2$
satisfying homogeneous Dirichlet boundary conditions $f(0) = f(1) = 0$ and any $s \in [0, 1]$,
integrating $\mathcal{G}(s, t) = \min(s, t) - s t$ against $-\partial_t^2 f(t)$ over $[0, 1]$
reproduces $f(s)$. -/
theorem integral_dirichletGreen_mul_laplaceOp {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hbc : SatisfiesHomogeneousDirichlet f) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, dirichletGreen s t * laplaceOp f t) = f s := by
  rcases (satisfiesHomogeneousDirichlet_iff f).mp hbc with ⟨hf0, hf1⟩
  have hcongr : (∫ t in (0 : ℝ)..1, dirichletGreen s t * laplaceOp f t) =
      ∫ t in (0 : ℝ)..1,
        affineGreenCandidate (fun u ↦ 1 - u) (fun _ ↦ 0) s t * laplaceOp f t := by
    refine integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [affineGreenCandidate_eq_dirichletGreen s ht.2]
  rw [hcongr, integral_affineGreenCandidate_mul_laplaceOp (fun u ↦ 1 - u) (fun _ ↦ 0) hf hs,
    hf0, hf1]
  ring

/-- **Example 2.5** (`1note.tex:233-250`): the Brownian bridge covariance
kernel $\mathcal{G}(s, t) = \min(s, t) - s t$ is the Green's function for the Laplace operator
$-\partial_t^2$ on $\{f \in \mathcal{C}^2 : f(0) = f(1) = 0\}$. -/
theorem isGreenFunctionOn_dirichletGreen :
    IsGreenFunctionOn dirichletGreen
      {f : ℝ → ℝ | ContDiff ℝ 2 f ∧ SatisfiesHomogeneousDirichlet f} := by
  rw [isGreenFunctionOn_def]
  refine ⟨fun s _ t _ ↦ dirichletGreen_comm s t, ?_⟩
  rintro f ⟨hf, hbc⟩ s hs
  exact integral_dirichletGreen_mul_laplaceOp hf hbc hs

/-! ### 6. Example 2.6: Homogeneous Neumann Boundary Conditions & Line 225 Discrepancy -/

/-- The subspace of $\mathcal{C}^2$ functions satisfying homogeneous Neumann boundary conditions
$f'(0) = f'(1) = 0$ as an $\mathbb{R}$-submodule of $\mathbb{R} \to \mathbb{R}$
(`1note.tex:223-230, 253`). -/
def homogeneousNeumannSubspace : Submodule ℝ (ℝ → ℝ) where
  carrier := {f : ℝ → ℝ | ContDiff ℝ 2 f ∧ SatisfiesHomogeneousNeumann f}
  zero_mem' := ⟨contDiff_const, by simp [satisfiesHomogeneousNeumann_iff]⟩
  add_mem' {f g} hf hg := by
    rcases hf with ⟨hf1, hf2⟩
    rcases hg with ⟨hg1, hg2⟩
    have hdf : Differentiable ℝ f := ((contDiff_succ_iff_deriv (n := 1)).mp hf1).1
    have hdg : Differentiable ℝ g := ((contDiff_succ_iff_deriv (n := 1)).mp hg1).1
    refine ⟨hf1.add hg1, ?_⟩
    rw [satisfiesHomogeneousNeumann_iff] at hf2 hg2 ⊢
    have hd : deriv (f + g) = deriv f + deriv g := by
      ext x
      exact deriv_add (hdf x) (hdg x)
    simp [hd, hf2.1, hf2.2, hg2.1, hg2.2]
  smul_mem' c {f} hf := by
    rcases hf with ⟨hf1, hf2⟩
    have hdf : Differentiable ℝ f := ((contDiff_succ_iff_deriv (n := 1)).mp hf1).1
    refine ⟨contDiff_const.smul hf1, ?_⟩
    rw [satisfiesHomogeneousNeumann_iff] at hf2 ⊢
    have hd : deriv (c • f) = c • deriv f := by
      ext x
      exact deriv_const_mul c (hdf x)
    simp [hd, hf2.1, hf2.2]

/-- Membership characterization for `homogeneousNeumannSubspace`. -/
@[simp]
theorem mem_homogeneousNeumannSubspace_iff (f : ℝ → ℝ) :
    f ∈ homogeneousNeumannSubspace ↔ ContDiff ℝ 2 f ∧ SatisfiesHomogeneousNeumann f := by
  rfl

/-- **Example 2.6** (`1note.tex:252-255`): on the subspace of
$\mathcal{C}^2$ functions satisfying homogeneous Neumann boundary conditions $f'(0) = f'(1) = 0$,
the kernel of the Laplace operator $-\partial_t^2$ consists precisely of all constant functions. -/
theorem laplaceOp_eq_zero_and_neumann_iff_const {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    (SatisfiesHomogeneousNeumann f ∧ ∀ t, laplaceOp f t = 0) ↔ ∃ c : ℝ, ∀ t, f t = c := by
  constructor
  · rintro ⟨hbc, hL⟩
    rcases (satisfiesHomogeneousNeumann_iff f).mp hbc with ⟨hdf0, _⟩
    refine ⟨f 0, fun t ↦ ?_⟩
    rw [eq_affine_of_laplaceOp_eq_zero hf hL t, hdf0]
    ring
  · rintro ⟨c, hfc⟩
    have hfeq : f = fun _ ↦ c := funext hfc
    subst hfeq
    refine ⟨?_, fun t ↦ by simp [laplaceOp_apply]⟩
    rw [satisfiesHomogeneousNeumann_iff]
    simp

/-- **Example 2.6** (`1note.tex:254-255`): imposing the extra
condition $f(0) = 0$ on top of homogeneous Neumann boundary conditions $f'(0) = f'(1) = 0$ makes
the kernel of $-\partial_t^2$ trivial. -/
theorem eq_zero_of_laplaceOp_eq_zero_of_neumann_and_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hbc : SatisfiesHomogeneousNeumann f) (hf0 : f 0 = 0) (hL : ∀ t, laplaceOp f t = 0) (t : ℝ) :
    f t = 0 := by
  rcases (laplaceOp_eq_zero_and_neumann_iff_const hf).mp ⟨hbc, hL⟩ with ⟨c, hfc⟩
  have hc0 : c = 0 := by
    have h0 := hfc 0
    linarith
  rw [hfc t, hc0]

/-- Counterexample to the literal line-225 display $f'(0) = f'(1)$ (`SatisfiesEqualEndpointDeriv`,
`1note.tex:225`) when $= 0$ is omitted: the non-constant linear function $f(t) = t$ satisfies
$f \in \mathcal{C}^2$, $f'(0) = f'(1)$, $f(0) = 0$, and $-\partial_t^2 f = 0$, yet $f(1) = 1 \neq 0$
(so the kernel of $-\partial_t^2$ under $f'(0) = f'(1)$ is not reduced to constant functions and
adding $f(0) = 0$ does not make the kernel trivial). -/
theorem equalEndpointDeriv_counterexample :
    ContDiff ℝ 2 (fun t : ℝ ↦ t) ∧
      SatisfiesEqualEndpointDeriv (fun t : ℝ ↦ t) ∧
      (fun t : ℝ ↦ t) 0 = 0 ∧
      (∀ t, laplaceOp (fun u : ℝ ↦ u) t = 0) ∧
      (fun t : ℝ ↦ t) 1 ≠ 0 := by
  refine ⟨contDiff_id, ?_, rfl, fun t ↦ ?_, one_ne_zero⟩
  · rw [satisfiesEqualEndpointDeriv_iff, deriv_id'']
  · rw [laplaceOp_apply, deriv_id'', deriv_const, neg_zero]

/-! ### 7. Example 2.7: Mixed Boundary Conditions and Brownian Motion Kernel -/

/-- **Example 2.7** (`1note.tex:257-260`): on the subspace of
$\mathcal{C}^2$ functions satisfying the mixed boundary conditions $f(0) = f'(1) = 0$, the kernel
of the Laplace operator $-\partial_t^2$ is trivial. -/
theorem eq_zero_of_laplaceOp_eq_zero_of_mixedBoundary {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hbc : SatisfiesMixedBoundary f) (hL : ∀ t, laplaceOp f t = 0) (t : ℝ) :
    f t = 0 := by
  rcases (satisfiesMixedBoundary_iff f).mp hbc with ⟨hf0, hdf1⟩
  have hdf0 : deriv f 0 = 0 := by
    rw [← deriv_eq_const_of_laplaceOp_eq_zero hf hL 1, hdf1]
  rw [eq_affine_of_laplaceOp_eq_zero hf hL t, hdf0, hf0]
  ring

/-- **Example 2.7** (`1note.tex:259-265`): imposing the mixed boundary conditions
$\mathcal{G}(s, 0) = 0$ and $\partial_t \mathcal{G}(s, 1) = -1 + a_1(s) = 0$ on the
piecewise-affine candidate $\mathcal{G}(s, t) = -(t - s)\mathbf{1}_{[s, 1]}(t) + a_1(s) t + a_0(s)$
for $s \ge 0$ uniquely determines $a_0(s) = 0$ and $a_1(s) = 1$. -/
theorem affineGreenCandidate_mixedBoundary_coeffs (a₁ a₀ : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    affineGreenCandidate a₁ a₀ s 0 = 0 ∧ -1 + a₁ s = 0 ↔
      a₀ s = 0 ∧ a₁ s = 1 := by
  rw [affineGreenCandidate_zero_right a₁ a₀ hs]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨h0, by linarith⟩

/-- **Example 2.7, Eq. (9)** (`1note.tex:268`): for all $s \in \mathbb{R}$
and $t \le 1$, the piecewise-affine candidate with $a_1(s) = 1$ and $a_0(s) = 0$ equals the
Brownian motion covariance kernel $\mathcal{G}(s, t) = \min(s, t)$. -/
theorem affineGreenCandidate_eq_mixedGreen (s : ℝ) {t : ℝ} (ht : t ≤ 1) :
    affineGreenCandidate (fun _ ↦ 1) (fun _ ↦ 0) s t = mixedGreen s t := by
  rw [affineGreenCandidate_apply, mixedGreen_apply]
  by_cases hst : s ≤ t
  · rw [indicatorKernel_of_mem hst ht, min_eq_left hst]
    ring
  · have hts : t < s := lt_of_not_ge hst
    rw [indicatorKernel_of_lt hts, min_eq_right hts.le]
    ring

/-- **Example 2.7** (`1note.tex:257-272`): for any $f \in \mathcal{C}^2$
satisfying the mixed boundary conditions $f(0) = f'(1) = 0$ and any $s \in [0, 1]$, integrating
$\mathcal{G}(s, t) = \min(s, t)$ against $-\partial_t^2 f(t)$ over $[0, 1]$ reproduces $f(s)$. -/
theorem integral_mixedGreen_mul_laplaceOp {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hbc : SatisfiesMixedBoundary f) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, mixedGreen s t * laplaceOp f t) = f s := by
  rcases (satisfiesMixedBoundary_iff f).mp hbc with ⟨hf0, hdf1⟩
  have hcongr : (∫ t in (0 : ℝ)..1, mixedGreen s t * laplaceOp f t) =
      ∫ t in (0 : ℝ)..1,
        affineGreenCandidate (fun _ ↦ 1) (fun _ ↦ 0) s t * laplaceOp f t := by
    refine integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [affineGreenCandidate_eq_mixedGreen s ht.2]
  rw [hcongr, integral_affineGreenCandidate_mul_laplaceOp (fun _ ↦ 1) (fun _ ↦ 0) hf hs,
    hf0, hdf1]
  ring

/-- **Example 2.7** (`1note.tex:257-272`): the standard Brownian motion
covariance kernel $\mathcal{G}(s, t) = \min(s, t)$ is the Green's function for the Laplace operator
$-\partial_t^2$ on $\{f \in \mathcal{C}^2 : f(0) = f'(1) = 0\}$. -/
theorem isGreenFunctionOn_mixedGreen :
    IsGreenFunctionOn mixedGreen
      {f : ℝ → ℝ | ContDiff ℝ 2 f ∧ SatisfiesMixedBoundary f} := by
  rw [isGreenFunctionOn_def]
  refine ⟨fun s _ t _ ↦ mixedGreen_comm s t, ?_⟩
  rintro f ⟨hf, hbc⟩ s hs
  exact integral_mixedGreen_mul_laplaceOp hf hbc hs

/-! ### 8. Section 5, Exercises 1–4 -/

private theorem hasDerivAt_quadratic (a b c t : ℝ) :
    HasDerivAt (fun u ↦ a * u ^ 2 + b * u + c) (2 * a * t + b) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ a * u ^ 2) (a * (2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul a
  have h2 : HasDerivAt (fun u : ℝ ↦ b * u) b t := by
    simpa using (hasDerivAt_id t).const_mul b
  refine ((h1.add h2).add_const c).congr_deriv ?_
  ring

private theorem deriv_quadratic (a b c : ℝ) :
    deriv (fun u ↦ a * u ^ 2 + b * u + c) = fun t ↦ 2 * a * t + b := by
  ext t
  exact (hasDerivAt_quadratic a b c t).deriv

private theorem laplaceOp_quadratic (a b c t : ℝ) :
    laplaceOp (fun u ↦ a * u ^ 2 + b * u + c) t = -(2 * a) := by
  rw [laplaceOp_apply, deriv_quadratic, deriv_affine]

/-- **Exercise 1 ($\mathscr{H}_1$)** (`1note.tex:881-887`): the function
$f(t) = \frac{1}{2} t(1 - t)$ belongs to
$\mathscr{H}_1 = \{f \in \mathcal{C}^2 : f(0) = f(1) = 0\}$ and solves the constant-source Poisson
equation $-\partial_t^2 f(t) = 1$, validating the assumption used in Examples 2.4 and 2.5. -/
theorem exercise1_dirichlet_unit_laplaceOp_witness :
    ContDiff ℝ 2 (fun t : ℝ ↦ (1 / 2 : ℝ) * t * (1 - t)) ∧
      SatisfiesHomogeneousDirichlet (fun t : ℝ ↦ (1 / 2 : ℝ) * t * (1 - t)) ∧
      ∀ t, laplaceOp (fun u : ℝ ↦ (1 / 2 : ℝ) * u * (1 - u)) t = 1 := by
  have hfeq : (fun t : ℝ ↦ (1 / 2 : ℝ) * t * (1 - t)) =
      fun t : ℝ ↦ (-1 / 2 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * t + 0 := by
    ext t; ring
  refine ⟨((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)), ?_, fun t ↦ ?_⟩
  · rw [satisfiesHomogeneousDirichlet_iff]
    norm_num
  · rw [hfeq, laplaceOp_quadratic]
    norm_num

/-- **Exercise 1 ($\mathscr{H}_1$, existential form)** (`1note.tex:881-887`): there exists
$f \in \mathscr{H}_1 = \{f \in \mathcal{C}^2 : f(0) = f(1) = 0\}$ such that
$-\partial_t^2 f(t) = 1$ for all $t \in \mathbb{R}$. -/
theorem exercise1_dirichlet_has_unit_laplaceOp :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ SatisfiesHomogeneousDirichlet f ∧
      ∀ t, laplaceOp f t = 1 :=
  ⟨fun t ↦ (1 / 2 : ℝ) * t * (1 - t), exercise1_dirichlet_unit_laplaceOp_witness⟩

/-- **Exercise 1 ($\mathscr{H}_2$)** (`1note.tex:881-887`): the function
$f(t) = t - \frac{1}{2} t^2$ belongs to
$\mathscr{H}_2 = \{f \in \mathcal{C}^2 : f(0) = f'(1) = 0\}$ and solves the constant-source Poisson
equation $-\partial_t^2 f(t) = 1$, validating the assumption used in Examples 2.4 and 2.7. -/
theorem exercise1_mixed_unit_laplaceOp_witness :
    ContDiff ℝ 2 (fun t : ℝ ↦ t - (1 / 2 : ℝ) * t ^ 2) ∧
      SatisfiesMixedBoundary (fun t : ℝ ↦ t - (1 / 2 : ℝ) * t ^ 2) ∧
      ∀ t, laplaceOp (fun u : ℝ ↦ u - (1 / 2 : ℝ) * u ^ 2) t = 1 := by
  have hfeq : (fun t : ℝ ↦ t - (1 / 2 : ℝ) * t ^ 2) =
      fun t : ℝ ↦ (-1 / 2 : ℝ) * t ^ 2 + 1 * t + 0 := by
    ext t; ring
  refine ⟨contDiff_id.sub (contDiff_const.mul (contDiff_id.pow 2)), ?_, fun t ↦ ?_⟩
  · rw [satisfiesMixedBoundary_iff, hfeq, deriv_quadratic]
    norm_num
  · rw [hfeq, laplaceOp_quadratic]
    norm_num

/-- **Exercise 1 ($\mathscr{H}_2$, existential form)** (`1note.tex:881-887`): there exists
$f \in \mathscr{H}_2 = \{f \in \mathcal{C}^2 : f(0) = f'(1) = 0\}$ such that
$-\partial_t^2 f(t) = 1$ for all $t \in \mathbb{R}$. -/
theorem exercise1_mixed_has_unit_laplaceOp :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ SatisfiesMixedBoundary f ∧
      ∀ t, laplaceOp f t = 1 :=
  ⟨fun t ↦ t - (1 / 2 : ℝ) * t ^ 2, exercise1_mixed_unit_laplaceOp_witness⟩

/-- **Exercise 1 ($\mathscr{H}_3$)** (`1note.tex:881-887`): for any $f \in \mathcal{C}^2$
satisfying homogeneous Neumann boundary conditions $f'(0) = f'(1) = 0$, the integral of
$-\partial_t^2 f(t)$ over $[0, 1]$ vanishes, so $-\partial_t^2 f(t)$ cannot equal the constant
function $1$ on $[0, 1]$ (in particular, no $f \in \mathscr{H}_3$ satisfies
$-\partial_t^2 f(t) = 1$ on $[0, 1]$). -/
theorem exercise1_neumann_no_unit_laplaceOp {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hbc : SatisfiesHomogeneousNeumann f) :
    ¬∀ t ∈ Icc (0 : ℝ) 1, laplaceOp f t = 1 := by
  intro hunit
  rcases (satisfiesHomogeneousNeumann_iff f).mp hbc with ⟨hdf0, hdf1⟩
  have hdiff_df : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hcont_ddf : Continuous (deriv (deriv f)) := hf.deriv'.continuous_deriv_one
  have hint : (∫ t in (0 : ℝ)..1, deriv (deriv f) t) = deriv f 1 - deriv f 0 :=
    integral_deriv_eq_sub (fun x _ ↦ hdiff_df x) (hcont_ddf.intervalIntegrable 0 1)
  have hL_int : (∫ t in (0 : ℝ)..1, laplaceOp f t) = 0 := by
    simp only [laplaceOp_apply, intervalIntegral.integral_neg, hint, hdf1, hdf0, sub_self, neg_zero]
  have hL_one : (∫ t in (0 : ℝ)..1, laplaceOp f t) = 1 := by
    have hcongr : (∫ t in (0 : ℝ)..1, laplaceOp f t) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      refine integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      exact hunit t ht
    rw [hcongr, intervalIntegral.integral_const]
    norm_num
  linarith

/-- Corollary of `exercise1_neumann_no_unit_laplaceOp` for the space
$\mathscr{H}_3 = \{f \in \mathcal{C}^2 : f'(0) = f'(1) = 0,\; \int_0^1 f(t)\,\mathrm{d}t = 0\}$
(`1note.tex:885-887`). -/
theorem exercise1_H3_no_unit_laplaceOp :
    ¬∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ SatisfiesHomogeneousNeumann f ∧
      HasZeroIntegralOnUnit f ∧ ∀ t ∈ Icc (0 : ℝ) 1, laplaceOp f t = 1 := by
  rintro ⟨f, hf, hbc, _, hunit⟩
  exact exercise1_neumann_no_unit_laplaceOp hf hbc hunit

/-- **Exercise 2** (`1note.tex:889-893`):
$\mathscr{H} = \{f \in \mathcal{C}^2([0, 1]) : \int_0^1 f(t)\,\mathrm{d}t = 0\}$ is a linear
subspace of $\mathcal{C}^2$. -/
noncomputable def zeroIntegralSubspace : Submodule ℝ (ℝ → ℝ) where
  carrier := {f : ℝ → ℝ | ContDiff ℝ 2 f ∧ HasZeroIntegralOnUnit f}
  zero_mem' := ⟨contDiff_const, by simp [hasZeroIntegralOnUnit_iff]⟩
  add_mem' {f g} hf hg := by
    rcases hf with ⟨hf1, hf2⟩
    rcases hg with ⟨hg1, hg2⟩
    refine ⟨hf1.add hg1, ?_⟩
    rw [hasZeroIntegralOnUnit_iff] at hf2 hg2 ⊢
    change (∫ t in (0 : ℝ)..1, f t + g t) = 0
    rw [integral_add (hf1.continuous.intervalIntegrable 0 1)
      (hg1.continuous.intervalIntegrable 0 1), hf2, hg2, add_zero]
  smul_mem' c {f} hf := by
    rcases hf with ⟨hf1, hf2⟩
    refine ⟨contDiff_const.smul hf1, ?_⟩
    rw [hasZeroIntegralOnUnit_iff] at hf2 ⊢
    change (∫ t in (0 : ℝ)..1, c * f t) = 0
    rw [intervalIntegral.integral_const_mul, hf2, mul_zero]

/-- Membership characterization for `zeroIntegralSubspace`. -/
@[simp]
theorem mem_zeroIntegralSubspace_iff (f : ℝ → ℝ) :
    f ∈ zeroIntegralSubspace ↔ ContDiff ℝ 2 f ∧ HasZeroIntegralOnUnit f := by
  rfl

/-- **Exercise 3** (`1note.tex:894-898`):
$\mathscr{H} = \{f \in \mathcal{C}^2([0, 1]) : f(0) = f(1)\}$ is a linear subspace of
$\mathcal{C}^2$. -/
def periodicEndpointsSubspace : Submodule ℝ (ℝ → ℝ) where
  carrier := {f : ℝ → ℝ | ContDiff ℝ 2 f ∧ HasPeriodicEndpoints f}
  zero_mem' := ⟨contDiff_const, by simp [hasPeriodicEndpoints_iff]⟩
  add_mem' {f g} hf hg := by
    rcases hf with ⟨hf1, hf2⟩
    rcases hg with ⟨hg1, hg2⟩
    refine ⟨hf1.add hg1, ?_⟩
    rw [hasPeriodicEndpoints_iff] at hf2 hg2 ⊢
    simp [hf2, hg2]
  smul_mem' c {f} hf := by
    rcases hf with ⟨hf1, hf2⟩
    refine ⟨contDiff_const.smul hf1, ?_⟩
    rw [hasPeriodicEndpoints_iff] at hf2 ⊢
    simp [hf2]

/-- Membership characterization for `periodicEndpointsSubspace`. -/
@[simp]
theorem mem_periodicEndpointsSubspace_iff (f : ℝ → ℝ) :
    f ∈ periodicEndpointsSubspace ↔ ContDiff ℝ 2 f ∧ HasPeriodicEndpoints f := by
  rfl

/-- Reflection symmetry $f(t) = f(1 - t)$ holds for all $t \in [0, 1]$ if and only if it holds
for all $t \in [0, 1/2]$ (`1note.tex:901`). -/
theorem isSymmetricAboutHalf_iff_Icc_half (f : ℝ → ℝ) :
    IsSymmetricAboutHalf f ↔ ∀ t ∈ Icc (0 : ℝ) (1 / 2), f t = f (1 - t) := by
  rw [isSymmetricAboutHalf_iff]
  constructor
  · intro h t ht
    exact h t ⟨ht.1, ht.2.trans (by norm_num)⟩
  · intro h t ht
    by_cases hle : t ≤ 1 / 2
    · exact h t ⟨ht.1, hle⟩
    · have h1t : 1 - t ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith⟩
      have hsym := h (1 - t) h1t
      ring_nf at hsym ⊢
      exact hsym.symm

/-- Reflection antisymmetry $f(t) = -f(1 - t)$ holds for all $t \in [0, 1]$ if and only if it
holds for all $t \in [0, 1/2]$ (`1note.tex:905`). -/
theorem isOddAboutHalf_iff_Icc_half (f : ℝ → ℝ) :
    IsOddAboutHalf f ↔ ∀ t ∈ Icc (0 : ℝ) (1 / 2), f t = -f (1 - t) := by
  rw [isOddAboutHalf_iff]
  constructor
  · intro h t ht
    exact h t ⟨ht.1, ht.2.trans (by norm_num)⟩
  · intro h t ht
    by_cases hle : t ≤ 1 / 2
    · exact h t ⟨ht.1, hle⟩
    · have h1t : 1 - t ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith⟩
      have hodd := h (1 - t) h1t
      have hsub : 1 - (1 - t) = t := by ring
      rw [hsub] at hodd
      linarith

/-- **Exercise 4 ($\mathscr{H}_1$)** (`1note.tex:899-903`):
$\mathscr{H}_1 = \{f \in \mathcal{C}^2([0, 1]) : f(t) = f(1 - t) \text{ for all } t \in [0, 1/2]\}$
is a linear subspace of $\mathcal{C}^2$. -/
def symmetricAboutHalfSubspace : Submodule ℝ (ℝ → ℝ) where
  carrier := {f : ℝ → ℝ | ContDiff ℝ 2 f ∧ IsSymmetricAboutHalf f}
  zero_mem' := ⟨contDiff_const, by simp [isSymmetricAboutHalf_iff]⟩
  add_mem' {f g} hf hg := by
    rcases hf with ⟨hf1, hf2⟩
    rcases hg with ⟨hg1, hg2⟩
    refine ⟨hf1.add hg1, ?_⟩
    rw [isSymmetricAboutHalf_iff] at hf2 hg2 ⊢
    intro t ht
    simp [hf2 t ht, hg2 t ht]
  smul_mem' c {f} hf := by
    rcases hf with ⟨hf1, hf2⟩
    refine ⟨contDiff_const.smul hf1, ?_⟩
    rw [isSymmetricAboutHalf_iff] at hf2 ⊢
    intro t ht
    simp [hf2 t ht]

/-- Membership characterization for `symmetricAboutHalfSubspace`. -/
@[simp]
theorem mem_symmetricAboutHalfSubspace_iff (f : ℝ → ℝ) :
    f ∈ symmetricAboutHalfSubspace ↔ ContDiff ℝ 2 f ∧ IsSymmetricAboutHalf f := by
  rfl

/-- **Exercise 4 ($\mathscr{H}_2$)** (`1note.tex:904-907`):
$\mathscr{H}_2 = \{f \in \mathcal{C}^2([0, 1]) : f(t) = -f(1 - t) \text{ for all } t \in [0, 1/2]\}$
is a linear subspace of $\mathcal{C}^2$. -/
def oddAboutHalfSubspace : Submodule ℝ (ℝ → ℝ) where
  carrier := {f : ℝ → ℝ | ContDiff ℝ 2 f ∧ IsOddAboutHalf f}
  zero_mem' := ⟨contDiff_const, by simp [isOddAboutHalf_iff]⟩
  add_mem' {f g} hf hg := by
    rcases hf with ⟨hf1, hf2⟩
    rcases hg with ⟨hg1, hg2⟩
    refine ⟨hf1.add hg1, ?_⟩
    rw [isOddAboutHalf_iff] at hf2 hg2 ⊢
    intro t ht
    change f t + g t = -(f (1 - t) + g (1 - t))
    rw [hf2 t ht, hg2 t ht]
    ring
  smul_mem' c {f} hf := by
    rcases hf with ⟨hf1, hf2⟩
    refine ⟨contDiff_const.smul hf1, ?_⟩
    rw [isOddAboutHalf_iff] at hf2 ⊢
    intro t ht
    change c * f t = -(c * f (1 - t))
    rw [hf2 t ht]
    ring

/-- Membership characterization for `oddAboutHalfSubspace`. -/
@[simp]
theorem mem_oddAboutHalfSubspace_iff (f : ℝ → ℝ) :
    f ∈ oddAboutHalfSubspace ↔ ContDiff ℝ 2 f ∧ IsOddAboutHalf f := by
  rfl

end Papers.arxiv_2102_03306
