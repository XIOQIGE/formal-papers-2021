module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. R. Yafaev, "Semiclassical analysis in
   the limit circle case", arXiv:2106.04196, https://arxiv.org/abs/2106.04196. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SturmLiouville.HalfLine
public import PaperLib.Analysis.SturmLiouville.TailVolterra
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.PiSystem

/-!
# Semiclassical Analysis in the Limit Circle Case: Core Definitions

Core definitions, function spaces, semiclassical Liouville–Green ansatz coefficients,
limit-circle hypotheses, minimal and maximal half-line Sturm–Liouville operators, and the
quasiresolvent kernel for D. R. Yafaev, *Semiclassical analysis in the limit circle case*
(`arXiv:2106.04196`).

## Main declarations

* `Papers.«arxiv-2106.04196».halfLineMeasure`, `Papers.«arxiv-2106.04196».L2HalfLine`,
  `Papers.«arxiv-2106.04196».memLp2_of_continuousOn_integrableOn_norm_sq`,
  `Papers.«arxiv-2106.04196».toL2HalfLine`:
  the half-line Hilbert space $L^2(\mathbb{R}_+)$ and $L^2$-embedding helpers for continuous
  functions.
* `Papers.«arxiv-2106.04196».scAmp`, `Papers.«arxiv-2106.04196».scFreq`,
  `Papers.«arxiv-2106.04196».scPhase`, `Papers.«arxiv-2106.04196».scAnsatz`,
  `Papers.«arxiv-2106.04196».scPerturb`:
  the semiclassical amplitude $a(x) = (p(x)q(x))^{-1/4}$, frequency $\xi(x) = \sqrt{q(x)/p(x)}$,
  phase $\Xi(x) = \int_{x_0}^x \xi(y)\,dy$, Liouville–Green ansatz $A(x) = a(x)e^{i\Xi(x)}$, and
  perturbation $\rho_z(x) = a(x)(p(x)a'(x))' + z a(x)^2$.
* `Papers.«arxiv-2106.04196».IsSemiclassicalTailCoeff`,
  `Papers.«arxiv-2106.04196».HasVanishingAmpFlux`,
  `Papers.«arxiv-2106.04196».IsLimitCircleAtInf`,
  `Papers.«arxiv-2106.04196».HasL2RegularPair`:
  the semiclassical tail integrability conditions, flux decay condition, Weyl limit-circle
  property at infinity, and $L^2(\mathbb{R}_+)$ membership of $(\varphi_z, \theta_z)$.
* `Papers.«arxiv-2106.04196».minPreOp`, `Papers.«arxiv-2106.04196».minOp`,
  `Papers.«arxiv-2106.04196».maxOp`, `Papers.«arxiv-2106.04196».quasiResolventFn`:
  the minimal pre-operator $H_{00}$, minimal closed operator $H_{\min}$, maximal operator
  $H_{\max}$, and quasiresolvent integral kernel $\mathcal{R}(z)$ on $L^2(\mathbb{R}_+)$.

## Source correspondence

* `main.tex` (`\label{eq:Jy}`, `\label{eq:LG}`, `\label{eq:ZP+}`,
  `\label{eq:BCz}`, `\label{eq:PQz}`, `\label{eq:Jo1}`, `\label{eq:JJ}`, `\label{eq:JJ+}`,
  `\label{eq:Jo3}`, `\label{eq:Jr}`, `\label{eq:RR11}`): core definitions and operator setup.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace LinearPMap Topology

namespace Papers.arxiv_2106_04196

/-! ### 1. Half-Line Hilbert Space $L^2(\mathbb{R}_+)$ -/

/-- The Lebesgue measure restricted to the open half-line $\mathbb{R}_+ = (0, \infty)$. -/
abbrev halfLineMeasure : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))

/-- The complex Hilbert space $L^2(\mathbb{R}_+)$ of square-integrable functions on $(0, \infty)$.
-/
abbrev L2HalfLine : Type := Lp ℂ 2 halfLineMeasure

/-- A continuous function $u : [0, \infty) \to \mathbb{C}$ with $\int_0^\infty \|u(x)\|^2\,dx <
\infty$ defines an element of `MemLp u 2 halfLineMeasure`. -/
theorem memLp2_of_continuousOn_integrableOn_norm_sq {u : ℝ → ℂ}
    (hu_cont : ContinuousOn u (Set.Ici (0 : ℝ)))
    (hu_int : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) (Set.Ioi (0 : ℝ))) :
    MemLp u 2 halfLineMeasure := by
  rw [memLp_two_iff_integrable_sq_norm
    ((hu_cont.aestronglyMeasurable measurableSet_Ici).mono_set Ioi_subset_Ici_self)]
  exact hu_int

/-- Coerce a function in `MemLp u 2 halfLineMeasure` to an element of `L2HalfLine`. -/
def toL2HalfLine {u : ℝ → ℂ} (hu : MemLp u 2 halfLineMeasure) : L2HalfLine :=
  hu.toLp u

theorem toL2HalfLine_def {u : ℝ → ℂ} (hu : MemLp u 2 halfLineMeasure) :
    toL2HalfLine hu = hu.toLp u := rfl

theorem coeFn_toL2HalfLine_ae {u : ℝ → ℂ} (hu : MemLp u 2 halfLineMeasure) :
    (toL2HalfLine hu : ℝ → ℂ) =ᵐ[halfLineMeasure] u :=
  hu.coeFn_toLp

/-- Continuous functions on $[0, \infty)$ that agree a.e. on $(0, \infty)$ agree everywhere on
$[0, \infty)$. -/
theorem eqOn_Ici_zero_of_ae_eq_halfLine {u v : ℝ → ℂ}
    (hu : ContinuousOn u (Set.Ici (0 : ℝ))) (hv : ContinuousOn v (Set.Ici (0 : ℝ)))
    (hae : u =ᵐ[halfLineMeasure] v) :
    Set.EqOn u v (Set.Ici (0 : ℝ)) := by
  have h_Ioi : Set.EqOn u v (Set.Ioi (0 : ℝ)) := by
    intro x hx
    have h_seq : ∀ n : ℕ, ∃ y ∈ Set.Ioo x (x + 1 / ((n + 1 : ℕ) : ℝ)), u y = v y := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      have hsub : Set.Ioo x (x + 1 / ((n + 1 : ℕ) : ℝ)) ⊆ Set.Ioi (0 : ℝ) :=
        fun z hz ↦ hx.out.trans hz.1
      have hmeas_pos : halfLineMeasure (Set.Ioo x (x + 1 / ((n + 1 : ℕ) : ℝ))) ≠ 0 := by
        rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
        exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      have h_ne_empty :
          (Set.Ioo x (x + 1 / ((n + 1 : ℕ) : ℝ)) ∩ {y | u y = v y}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        apply hmeas_pos
        have hnull : halfLineMeasure
            (Set.Ioo x (x + 1 / ((n + 1 : ℕ) : ℝ)) \ {y | u y = v y}) = 0 := by
          rw [Filter.EventuallyEq, ae_iff] at hae
          exact measure_mono_null (s := Set.Ioo x (x + 1 / ((n + 1 : ℕ) : ℝ)) \ {y | u y = v y})
            (t := {y | ¬u y = v y}) (fun _ hy ↦ hy.2) hae
        have h_eq : Set.Ioo x (x + 1 / ((n + 1 : ℕ) : ℝ)) =
            Set.Ioo x (x + 1 / ((n + 1 : ℕ) : ℝ)) \ {y | u y = v y} := by
          ext y
          rw [Set.mem_sdiff]
          refine ⟨fun hy ↦ ⟨hy, fun huv ↦ ?_⟩, fun hy ↦ hy.1⟩
          have hmem : y ∈ Set.Ioo x (x + 1 / ((n + 1 : ℕ) : ℝ)) ∩ {y | u y = v y} := ⟨hy, huv⟩
          rw [hemp] at hmem
          exact Set.notMem_empty y hmem
        rw [h_eq]; exact hnull
      obtain ⟨y, hy1, hy2⟩ := h_ne_empty
      exact ⟨y, hy1, hy2⟩
    choose y hy_mem hy_eq using h_seq
    have hy_tendsto : Tendsto y atTop (𝓝 x) := by
      have hle1 : ∀ n : ℕ, x ≤ y n := fun n ↦ (hy_mem n).1.le
      have hle2 : ∀ n : ℕ, y n ≤ x + 1 / ((n + 1 : ℕ) : ℝ) := fun n ↦ (hy_mem n).2.le
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds ?_ hle1 hle2
      have h0 : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 x) := tendsto_const_nhds
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using h0.add h1
    have hy_nhds : Tendsto y atTop (𝓝[Set.Ici (0 : ℝ)] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hy_tendsto
        (Eventually.of_forall fun n ↦ (hx.out.trans (hy_mem n).1).le)
    exact tendsto_nhds_unique ((hu x (Ioi_subset_Ici_self hx)).tendsto.comp hy_nhds)
      (((hv x (Ioi_subset_Ici_self hx)).tendsto.comp hy_nhds).congr'
        (Eventually.of_forall fun n ↦ (hy_eq n).symm))
  intro x hx
  rcases hx.out.eq_or_lt with rfl | hlt
  · have hlim_u : Tendsto u (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (u 0)) :=
      (hu 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hlim_v : Tendsto v (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (v 0)) :=
      (hv 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    exact tendsto_nhds_unique hlim_u (hlim_v.congr' (eventually_nhdsWithin_of_forall fun y hy ↦
      (h_Ioi hy).symm))
  · exact h_Ioi hlt

/-- Inner product in `L2HalfLine` expressed as a set integral over $(0, \infty)$. -/
theorem inner_L2HalfLine_eq_integral (f g : L2HalfLine) :
    ⟪f, g⟫_ℂ = ∫ x in Set.Ioi (0 : ℝ), starRingEnd ℂ ((f : ℝ → ℂ) x) * (g : ℝ → ℂ) x := by
  rw [L2.inner_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  simp [mul_comm]

/-- Squared norm in `L2HalfLine` expressed as a set integral over $(0, \infty)$. -/
theorem norm_sq_L2HalfLine_eq_integral (f : L2HalfLine) :
    ‖f‖ ^ 2 = ∫ x in Set.Ioi (0 : ℝ), ‖(f : ℝ → ℂ) x‖ ^ 2 := by
  have h := inner_L2HalfLine_eq_integral f f
  have hre := congrArg Complex.re h
  rw [inner_self_eq_norm_sq_to_K] at hre
  have hint_sq : Integrable (fun x ↦ ‖(f : ℝ → ℂ) x‖ ^ 2) halfLineMeasure :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hrhs : (∫ x in Set.Ioi (0 : ℝ), starRingEnd ℂ ((f : ℝ → ℂ) x) * (f : ℝ → ℂ) x).re =
      ∫ x in Set.Ioi (0 : ℝ), ‖(f : ℝ → ℂ) x‖ ^ 2 := by
    have hfun : (fun x ↦ starRingEnd ℂ ((f : ℝ → ℂ) x) * (f : ℝ → ℂ) x) =
        fun x ↦ Complex.ofRealCLM (‖(f : ℝ → ℂ) x‖ ^ 2) := by
      ext x
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofRealCLM_apply,
        Complex.ofReal_pow]
    rw [hfun, Complex.ofRealCLM.integral_comp_comm hint_sq, Complex.ofRealCLM_apply,
      Complex.ofReal_re]
  rw [hrhs] at hre
  exact_mod_cast hre

/-! ### 2. Semiclassical Liouville–Green Ansatz Coefficients -/

/-- The semiclassical amplitude $a(x) = (p(x) q(x))^{-1/4}$. -/
def scAmp (p q : ℝ → ℝ) (x : ℝ) : ℝ :=
  (p x * q x) ^ (-(1 / 4 : ℝ))

theorem scAmp_def (p q : ℝ → ℝ) :
    scAmp p q = fun x ↦ (p x * q x) ^ (-(1 / 4 : ℝ)) := rfl

@[simp, grind =]
theorem scAmp_apply (p q : ℝ → ℝ) (x : ℝ) :
    scAmp p q x = (p x * q x) ^ (-(1 / 4 : ℝ)) := rfl

/-- The semiclassical local frequency $\xi(x) = \sqrt{q(x) / p(x)}$. -/
def scFreq (p q : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (q x / p x)

theorem scFreq_def (p q : ℝ → ℝ) :
    scFreq p q = fun x ↦ Real.sqrt (q x / p x) := rfl

@[simp, grind =]
theorem scFreq_apply (p q : ℝ → ℝ) (x : ℝ) :
    scFreq p q x = Real.sqrt (q x / p x) := rfl

/-- The semiclassical phase $\Xi(x) = \int_{x_0}^x \xi(y)\,dy$. -/
def scPhase (p q : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  ∫ y in x₀..x, scFreq p q y

theorem scPhase_def (p q : ℝ → ℝ) (x₀ : ℝ) :
    scPhase p q x₀ = fun x ↦ ∫ y in x₀..x, scFreq p q y := rfl

@[simp, grind =]
theorem scPhase_apply (p q : ℝ → ℝ) (x₀ x : ℝ) :
    scPhase p q x₀ x = ∫ y in x₀..x, scFreq p q y := rfl

theorem scPhase_self (p q : ℝ → ℝ) (x₀ : ℝ) :
    scPhase p q x₀ x₀ = 0 := by
  simp [scPhase]

/-- The Liouville–Green semiclassical ansatz $A(x) = a(x) e^{i\Xi(x)}$. -/
def scAnsatz (p q : ℝ → ℝ) (x₀ x : ℝ) : ℂ :=
  (scAmp p q x : ℂ) * Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ))

theorem scAnsatz_def (p q : ℝ → ℝ) (x₀ : ℝ) :
    scAnsatz p q x₀ = fun x ↦
      (scAmp p q x : ℂ) * Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ)) := rfl

@[simp, grind =]
theorem scAnsatz_apply (p q : ℝ → ℝ) (x₀ x : ℝ) :
    scAnsatz p q x₀ x =
      (scAmp p q x : ℂ) * Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ)) := rfl

/-- The semiclassical perturbation $\rho_z(x) = a(x)(p(x) a'(x))' + z a(x)^2$ on $[x_0, \infty)$. -/
def scPerturb (p q : ℝ → ℝ) (x₀ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  ((scAmp p q x *
      derivWithin (fun t ↦ p t * derivWithin (scAmp p q) (Set.Ici x₀) t) (Set.Ici x₀) x : ℝ) : ℂ) +
    z * ((scAmp p q x ^ 2 : ℝ) : ℂ)

theorem scPerturb_def (p q : ℝ → ℝ) (x₀ : ℝ) (z : ℂ) :
    scPerturb p q x₀ z = fun x ↦
      ((scAmp p q x *
          derivWithin (fun t ↦ p t * derivWithin (scAmp p q) (Set.Ici x₀) t) (Set.Ici x₀) x :
        ℝ) : ℂ) + z * ((scAmp p q x ^ 2 : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem scPerturb_apply (p q : ℝ → ℝ) (x₀ : ℝ) (z : ℂ) (x : ℝ) :
    scPerturb p q x₀ z x =
      ((scAmp p q x *
          derivWithin (fun t ↦ p t * derivWithin (scAmp p q) (Set.Ici x₀) t) (Set.Ici x₀) x :
        ℝ) : ℂ) + z * ((scAmp p q x ^ 2 : ℝ) : ℂ) := rfl

/-! ### 3. Semiclassical and Weyl Limit-Circle Hypotheses -/

/-- The semiclassical tail hypotheses on $[x_0, \infty)$ ($x_0 > 0$): $q > 0$ on $[x_0, \infty)$,
$p, q \in C^2([x_0, \infty))$, $a \in L^2(x_0, \infty)$, and $a(p a')' \in L^1(x_0, \infty)$. -/
structure IsSemiclassicalTailCoeff (p q : ℝ → ℝ) (x₀ : ℝ) : Prop where
  /-- Positivity of the tail cutoff $x_0 > 0$. -/
  hx₀_pos : 0 < x₀
  /-- Strict positivity $q(x) > 0$ on $[x_0, \infty)$. -/
  hq_pos : ∀ x ∈ Set.Ici x₀, 0 < q x
  /-- Twice continuous differentiability $p \in C^2([x_0, \infty))$. -/
  hp_contDiff : ContDiffOn ℝ 2 p (Set.Ici x₀)
  /-- Twice continuous differentiability $q \in C^2([x_0, \infty))$. -/
  hq_contDiff : ContDiffOn ℝ 2 q (Set.Ici x₀)
  /-- Square integrability $a \in L^2(x_0, \infty)$. -/
  ha_sq_int : IntegrableOn (fun x ↦ scAmp p q x ^ 2) (Set.Ici x₀)
  /-- Integrability $a(p a')' \in L^1(x_0, \infty)$. -/
  hapa_int :
    IntegrableOn
      (fun x ↦ scAmp p q x *
        derivWithin (fun t ↦ p t * derivWithin (scAmp p q) (Set.Ici x₀) t) (Set.Ici x₀) x)
      (Set.Ici x₀)

/-- Derivative-asymptotic condition $\lim_{x \to \infty} p(x) a'(x) a(x) = 0$. -/
def HasVanishingAmpFlux (p q : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  Tendsto (fun x ↦ p x * derivWithin (scAmp p q) (Set.Ici x₀) x * scAmp p q x) atTop (𝓝 0)

theorem hasVanishingAmpFlux_def (p q : ℝ → ℝ) (x₀ : ℝ) :
    HasVanishingAmpFlux p q x₀ =
      Tendsto (fun x ↦ p x * derivWithin (scAmp p q) (Set.Ici x₀) x * scAmp p q x) atTop (𝓝 0) :=
  rfl

/-- Weyl's limit-circle (LC) property at infinity: for every $z \in \mathbb{C}$, every half-line
solution $(u, u')$ of $-(p u')' - q u = z u$ belongs to $L^2(\mathbb{R}_+)$. -/
def IsLimitCircleAtInf (p q : ℝ → ℝ) : Prop :=
  ∀ (z : ℂ) (u u' : ℝ → ℂ),
    SturmLiouville.IsSol p q z u u' → IntegrableOn (fun x ↦ ‖u x‖ ^ 2) (Set.Ioi (0 : ℝ))

theorem isLimitCircleAtInf_def (p q : ℝ → ℝ) :
    IsLimitCircleAtInf p q =
      ∀ (z : ℂ) (u u' : ℝ → ℂ),
        SturmLiouville.IsSol p q z u u' → IntegrableOn (fun x ↦ ‖u x‖ ^ 2) (Set.Ioi (0 : ℝ)) :=
  rfl

/-- Square-integrability of the canonical regular fundamental pair $(\varphi_z, \theta_z)$ on
$(0, \infty)$ for all $z \in \mathbb{C}$. -/
def HasL2RegularPair (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam) : Prop :=
  ∀ z : ℂ,
    IntegrableOn (fun x ↦ ‖SturmLiouville.regPhi p q α z x‖ ^ 2) (Set.Ioi (0 : ℝ)) ∧
      IntegrableOn (fun x ↦ ‖SturmLiouville.regTheta p q α z x‖ ^ 2) (Set.Ioi (0 : ℝ))

theorem hasL2RegularPair_def (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam) :
    HasL2RegularPair p q α =
      ∀ z : ℂ,
        IntegrableOn (fun x ↦ ‖SturmLiouville.regPhi p q α z x‖ ^ 2) (Set.Ioi (0 : ℝ)) ∧
          IntegrableOn (fun x ↦ ‖SturmLiouville.regTheta p q α z x‖ ^ 2) (Set.Ioi (0 : ℝ)) :=
  rfl

/-- Weyl's limit-circle property implies `HasL2RegularPair` for every boundary parameter `α`. -/
theorem IsLimitCircleAtInf.hasL2RegularPair {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (hlc : IsLimitCircleAtInf p q) (α : SturmLiouville.BoundaryParam) :
    HasL2RegularPair p q α := fun z ↦
  ⟨hlc z _ _ (SturmLiouville.isSol_regPhi hcoeff α z),
    hlc z _ _ (SturmLiouville.isSol_regTheta hcoeff α z)⟩

/-! ### 4. Minimal and Maximal Sturm–Liouville Operators on $L^2(\mathbb{R}_+)$ -/

/-- Graph relation for the pre-minimal operator $H_{00}$: $u$ is represented by a $C^2([0, \infty))$
function $\tilde{u}$ vanishing for sufficiently large $x$ and satisfying boundary condition `α` at
$0$, with $w = -(p \tilde{u}')' - q \tilde{u}$. -/
def IsPreMinPair (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam)
    (u w : L2HalfLine) : Prop :=
  ∃ (ũ : ℝ → ℂ) (R : ℝ),
    0 < R ∧
    (u : ℝ → ℂ) =ᵐ[halfLineMeasure] ũ ∧
    ContDiffOn ℝ 2 ũ (Set.Ici (0 : ℝ)) ∧
    SturmLiouville.satisfiesBCZero α (ũ 0) (derivWithin ũ (Set.Ici (0 : ℝ)) 0) ∧
    (∀ x, R ≤ x → ũ x = 0) ∧
    (w : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x ↦
      -derivWithin (fun t ↦ (p t : ℂ) * derivWithin ũ (Set.Ici (0 : ℝ)) t) (Set.Ici (0 : ℝ)) x -
        (q x : ℂ) * ũ x

/-- Graph relation for the maximal operator $H_{\max}$: $u$ has a $C^1([0, \infty))$ representative
$\tilde{u}$ satisfying boundary condition `α` at $0$ such that $p \tilde{u}'$ is locally absolutely
continuous with weak derivative $f \in L^2_{\mathrm{loc}}([0, \infty))$ and
$w = -f - q \tilde{u} \in L^2(\mathbb{R}_+)$. -/
def IsMaxPair (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam)
    (u w : L2HalfLine) : Prop :=
  ∃ (ũ ũ' f : ℝ → ℂ),
    (u : ℝ → ℂ) =ᵐ[halfLineMeasure] ũ ∧
    (∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ũ (ũ' x) (Set.Ici (0 : ℝ)) x) ∧
    ContinuousOn ũ' (Set.Ici (0 : ℝ)) ∧
    SturmLiouville.satisfiesBCZero α (ũ 0) (ũ' 0) ∧
    (∀ b > 0, IntegrableOn f (Set.Icc 0 b) ∧
      ∀ x ∈ Set.Icc 0 b, (p x : ℂ) * ũ' x - (p 0 : ℂ) * ũ' 0 = ∫ y in (0 : ℝ)..x, f y) ∧
    (w : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x ↦ -f x - (q x : ℂ) * ũ x

private lemma ae_eq_zero_of_intervalIntegral_eq_zero {f : ℝ → ℂ} {b : ℝ} (hb : 0 < b)
    (hf_int : IntegrableOn f (Set.Icc (0 : ℝ) b))
    (h_zero : ∀ x ∈ Set.Icc (0 : ℝ) b, ∫ y in (0 : ℝ)..x, f y = 0) :
    f =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) b)] 0 := by
  let g : ℝ → ℂ := Set.indicator (Set.Ioc (0 : ℝ) b) f
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (hf_int.mono_set Ioc_subset_Icc_self)
  have hg_univ : ∫ x, g x = 0 := by
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hb.le]
    exact h_zero b ⟨hb.le, le_rfl⟩
  have hg_all : ∀ s : Set ℝ, MeasurableSet s → ∫ x in s, g x = 0 := by
    refine TauCeti.setIntegral_eq_zero_of_isPiSystem le_rfl (borel_eq_generateFrom_Iic ℝ)
      isPiSystem_Iic hg_int hg_univ ?_
    rintro _ ⟨a, rfl⟩
    have h_inter : Set.Iic a ∩ Set.Ioc (0 : ℝ) b = Set.Ioc (0 : ℝ) (min a b) := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iic, le_min_iff]; grind
    rw [setIntegral_indicator measurableSet_Ioc, h_inter]
    by_cases ha : 0 ≤ a
    · have hab : 0 ≤ min a b := le_min ha hb.le
      rw [← intervalIntegral.integral_of_le hab]
      exact h_zero (min a b) ⟨hab, min_le_right a b⟩
    · have hemp : Set.Ioc (0 : ℝ) (min a b) = ∅ :=
        Set.Ioc_eq_empty_of_le (by linarith [min_le_left a b])
      rw [hemp, setIntegral_empty]
  have hg_ae : g =ᵐ[volume] 0 :=
    hg_int.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ hg_all s hs
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hg_ae] with x hx hxm
  simpa [g, hxm] using hx

/-- Single-valuedness of `IsMaxPair` at $u = 0$. -/
theorem eq_zero_of_isMaxPair_zero {p q : ℝ → ℝ} {α : SturmLiouville.BoundaryParam}
    {w : L2HalfLine} (h : IsMaxPair p q α 0 w) :
    w = 0 := by
  obtain ⟨ũ, ũ', f, hu_ae, hũ_deriv, _, _, hf_int, hw_ae⟩ := h
  have hũ_cont : ContinuousOn ũ (Set.Ici (0 : ℝ)) :=
    fun x hx ↦ (hũ_deriv x hx).continuousWithinAt
  have h0_ae : (0 : ℝ → ℂ) =ᵐ[halfLineMeasure] ũ :=
    (Lp.coeFn_zero ℂ 2 halfLineMeasure).symm.trans hu_ae
  have hũ_zero : Set.EqOn (0 : ℝ → ℂ) ũ (Set.Ici (0 : ℝ)) :=
    eqOn_Ici_zero_of_ae_eq_halfLine continuousOn_const hũ_cont h0_ae
  have hũ'_zero : ∀ x ∈ Set.Ici (0 : ℝ), ũ' x = 0 := fun x hx ↦ by
    have hd1 : derivWithin ũ (Set.Ici (0 : ℝ)) x = ũ' x :=
      (hũ_deriv x hx).derivWithin (uniqueDiffOn_Ici 0 x hx)
    have hd2 : derivWithin ũ (Set.Ici (0 : ℝ)) x = 0 := by
      have hcongr : derivWithin ũ (Set.Ici (0 : ℝ)) x =
          derivWithin (Function.const ℝ (0 : ℂ)) (Set.Ici (0 : ℝ)) x :=
        derivWithin_congr (fun y hy ↦ (hũ_zero hy).symm) (hũ_zero hx).symm
      rw [hcongr, derivWithin_const]
      rfl
    exact hd1.symm.trans hd2
  have hf_ae : f =ᵐ[halfLineMeasure] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    have hunion : {x : ℝ | ¬f x = 0} ∩ Set.Ioi (0 : ℝ) =
        ⋃ n : ℕ, ({x : ℝ | ¬f x = 0} ∩ Set.Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ)) := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_iUnion, mem_Ioc]
      refine ⟨fun ⟨hfx, hx0⟩ ↦ ?_, fun ⟨n, hfx, hx0, _⟩ ↦ ⟨hfx, hx0⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_gt x
      exact ⟨n, hfx, hx0, hn.le.trans (by exact_mod_cast Nat.le_succ n)⟩
    rw [Measure.restrict_apply_eq_zero' (μ := volume) (s := Set.Ioi (0 : ℝ))
        measurableSet_Ioi.nullMeasurableSet]
    simp only [Pi.zero_apply]
    rw [hunion]
    refine measure_iUnion_null fun n ↦ ?_
    let b : ℝ := ((n + 1 : ℕ) : ℝ)
    have hb : 0 < b := by positivity
    obtain ⟨hf_b, hf_ftc⟩ := hf_int b hb
    have h_ae_n := ae_eq_zero_of_intervalIntegral_eq_zero hb hf_b fun x hx ↦ by
      rw [← hf_ftc x hx, hũ'_zero x hx.1, hũ'_zero 0 self_mem_Ici]
      ring
    have h_null : (volume : Measure ℝ) ({x : ℝ | ¬f x = 0} ∩ Set.Ioc (0 : ℝ) b) = 0 := by
      rwa [Filter.EventuallyEq, ae_iff,
        Measure.restrict_apply_eq_zero' measurableSet_Ioc.nullMeasurableSet] at h_ae_n
    exact h_null
  ext1
  filter_upwards [hw_ae, hf_ae, hu_ae, Lp.coeFn_zero ℂ 2 halfLineMeasure] with x hwx hfx hux h0x
  rw [hwx, hfx, ← hux, h0x]
  simp

/-- Every graph pair of $H_{00}$ is a graph pair of $H_{\max}$. -/
theorem isPreMinPair_imp_isMaxPair {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    {α : SturmLiouville.BoundaryParam} {u w : L2HalfLine} (h : IsPreMinPair p q α u w) :
    IsMaxPair p q α u w := by
  obtain ⟨ũ, R, _, hu_ae, hũ_c2, hbc, _, hw_ae⟩ := h
  let ũ' : ℝ → ℂ := derivWithin ũ (Set.Ici (0 : ℝ))
  let f : ℝ → ℂ := derivWithin (fun t ↦ (p t : ℂ) * ũ' t) (Set.Ici (0 : ℝ))
  have hũ_c1 : ContDiffOn ℝ 1 ũ (Set.Ici (0 : ℝ)) := hũ_c2.of_le one_le_two
  have hũ_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ũ (ũ' x) (Set.Ici (0 : ℝ)) x :=
    fun x hx ↦
      (((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hũ_c1).1 x hx).hasDerivWithinAt
  have hũ'_c1 : ContDiffOn ℝ 1 ũ' (Set.Ici (0 : ℝ)) :=
    ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)).mp
      (show ContDiffOn ℝ ((1 : ℕ) + 1) ũ (Set.Ici (0 : ℝ)) from hũ_c2)).2.2
  have hp_c1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ (p t : ℂ)) (Set.Ici (0 : ℝ)) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hcoeff.hp_contDiff
  have hpũ'_c1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ (p t : ℂ) * ũ' t) (Set.Ici (0 : ℝ)) :=
    hp_c1.mul hũ'_c1
  have hf_cont : ContinuousOn f (Set.Ici (0 : ℝ)) :=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hpũ'_c1).2
  have hf_deriv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun t ↦ (p t : ℂ) * ũ' t) (f x) (Set.Ici (0 : ℝ)) x :=
    fun x hx ↦
      (((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hpũ'_c1).1 x hx).hasDerivWithinAt
  refine ⟨ũ, ũ', f, hu_ae, hũ_deriv, hũ'_c1.continuousOn, hbc, fun b _ ↦ ?_, hw_ae⟩
  refine ⟨(hf_cont.mono Icc_subset_Ici_self).integrableOn_Icc, fun x hx ↦ ?_⟩
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1
    (hpũ'_c1.continuousOn.mono fun y hy ↦ hy.1)
    (fun y hy ↦ (hf_deriv y (Ioo_subset_Icc_self hy).1).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Ioi (-1 : ℝ), isOpen_Ioi,
        by change (-1 : ℝ) < y; have hy0 : (0 : ℝ) < y := hy.1; linarith,
        fun z hz ↦ by
          change (0 : ℝ) ≤ z
          have hy0 : (0 : ℝ) < y := hy.1
          have hzy : y < z := hz.2
          linarith⟩))
    ((hf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx.1)
  exact h_ftc.symm

/-- The graph submodule of the minimal pre-operator $H_{00}$. -/
def minPreOpGraph {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) :
    Submodule ℂ (L2HalfLine × L2HalfLine) where
  carrier := {z | IsPreMinPair p q α z.1 z.2}
  zero_mem' := by
    refine ⟨0, 1, zero_lt_one, Lp.coeFn_zero ℂ 2 halfLineMeasure, contDiffOn_const, ?_,
      fun _ _ ↦ rfl, ?_⟩
    · have hd : derivWithin (Function.const ℝ (0 : ℂ)) (Set.Ici (0 : ℝ)) 0 = 0 := by
        rw [derivWithin_const]; rfl
      change SturmLiouville.satisfiesBCZero α ((0 : ℝ → ℂ) 0)
        (derivWithin (Function.const ℝ (0 : ℂ)) (Set.Ici (0 : ℝ)) 0)
      rw [Pi.zero_apply, hd]
      exact SturmLiouville.satisfiesBCZero_zero α
    · filter_upwards [Lp.coeFn_zero ℂ 2 halfLineMeasure] with x hx
      have hd : derivWithin (fun t : ℝ ↦ (p t : ℂ) * derivWithin (0 : ℝ → ℂ) (Set.Ici (0 : ℝ)) t)
          (Set.Ici (0 : ℝ)) x = 0 := by
        have hfun : (fun t : ℝ ↦ (p t : ℂ) * derivWithin (0 : ℝ → ℂ) (Set.Ici (0 : ℝ)) t) =
            Function.const ℝ (0 : ℂ) := by
          ext t; simp [Function.const]
        rw [hfun, derivWithin_const]; rfl
      change ((0 : L2HalfLine) : ℝ → ℂ) x = _
      rw [hx, hd]; simp
  add_mem' := by
    rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ ⟨ũ₁, R₁, hR₁, hu₁, hc₁, hbc₁, hsupp₁, hw₁⟩
      ⟨ũ₂, R₂, hR₂, hu₂, hc₂, hbc₂, hsupp₂, hw₂⟩
    have h1_c1 : ContDiffOn ℝ 1 ũ₁ (Set.Ici (0 : ℝ)) := hc₁.of_le one_le_two
    have h2_c1 : ContDiffOn ℝ 1 ũ₂ (Set.Ici (0 : ℝ)) := hc₂.of_le one_le_two
    have hd1_c1 : ContDiffOn ℝ 1 (derivWithin ũ₁ (Set.Ici (0 : ℝ))) (Set.Ici (0 : ℝ)) :=
      ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)).mp
        (show ContDiffOn ℝ ((1 : ℕ) + 1) ũ₁ (Set.Ici 0) from hc₁)).2.2
    have hd2_c1 : ContDiffOn ℝ 1 (derivWithin ũ₂ (Set.Ici (0 : ℝ))) (Set.Ici (0 : ℝ)) :=
      ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)).mp
        (show ContDiffOn ℝ ((1 : ℕ) + 1) ũ₂ (Set.Ici 0) from hc₂)).2.2
    have hp_c1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ (p t : ℂ)) (Set.Ici (0 : ℝ)) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hcoeff.hp_contDiff
    refine ⟨ũ₁ + ũ₂, max R₁ R₂, lt_max_of_lt_left hR₁, ?_, hc₁.add hc₂, ?_, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add u₁ u₂, hu₁, hu₂] with x hadd h1 h2
      change ((u₁ + u₂ : L2HalfLine) : ℝ → ℂ) x = (ũ₁ + ũ₂) x
      rw [hadd, Pi.add_apply, h1, h2, Pi.add_apply]
    · have hd : derivWithin (ũ₁ + ũ₂) (Set.Ici (0 : ℝ)) 0 =
          derivWithin ũ₁ (Set.Ici (0 : ℝ)) 0 + derivWithin ũ₂ (Set.Ici (0 : ℝ)) 0 :=
        derivWithin_add (h1_c1.differentiableOn one_ne_zero 0 self_mem_Ici)
          (h2_c1.differentiableOn one_ne_zero 0 self_mem_Ici)
      rw [Pi.add_apply, hd]
      exact SturmLiouville.satisfiesBCZero_add hbc₁ hbc₂
    · intro x hx
      rw [Pi.add_apply, hsupp₁ x ((le_max_left R₁ R₂).trans hx),
        hsupp₂ x ((le_max_right R₁ R₂).trans hx), add_zero]
    · filter_upwards [Lp.coeFn_add w₁ w₂, hw₁, hw₂, ae_restrict_mem measurableSet_Ioi]
        with x hadd h1 h2 hxm
      have hx : x ∈ Set.Ici (0 : ℝ) := le_of_lt hxm
      have h_lin :
          (fun t ↦ (p t : ℂ) * derivWithin (ũ₁ + ũ₂) (Set.Ici (0 : ℝ)) t) =ᶠ[𝓝[Set.Ici 0] x]
          (fun t ↦ (p t : ℂ) * derivWithin ũ₁ (Set.Ici (0 : ℝ)) t) +
            (fun t ↦ (p t : ℂ) * derivWithin ũ₂ (Set.Ici (0 : ℝ)) t) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [Pi.add_apply]
        rw [derivWithin_add (h1_c1.differentiableOn one_ne_zero t ht)
          (h2_c1.differentiableOn one_ne_zero t ht), mul_add]
      change ((w₁ + w₂ : L2HalfLine) : ℝ → ℂ) x = _
      rw [hadd, Pi.add_apply, h1, h2, h_lin.derivWithin_eq (h_lin.self_of_nhdsWithin hx),
        derivWithin_add ((hp_c1.mul hd1_c1).differentiableOn one_ne_zero x hx)
          ((hp_c1.mul hd2_c1).differentiableOn one_ne_zero x hx)]
      simp only [Pi.add_apply]
      ring
  smul_mem' := by
    rintro c ⟨u, w⟩ ⟨ũ, R, hR, hu, hc, hbc, hsupp, hw⟩
    have h_c1 : ContDiffOn ℝ 1 ũ (Set.Ici (0 : ℝ)) := hc.of_le one_le_two
    have hd_c1 : ContDiffOn ℝ 1 (derivWithin ũ (Set.Ici (0 : ℝ))) (Set.Ici (0 : ℝ)) :=
      ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)).mp
        (show ContDiffOn ℝ ((1 : ℕ) + 1) ũ (Set.Ici 0) from hc)).2.2
    have hp_c1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ (p t : ℂ)) (Set.Ici (0 : ℝ)) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hcoeff.hp_contDiff
    refine ⟨c • ũ, R, hR, ?_, hc.const_smul c, ?_, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c u, hu] with x hsmul h1
      change ((c • u : L2HalfLine) : ℝ → ℂ) x = (c • ũ) x
      rw [hsmul, Pi.smul_apply, h1, Pi.smul_apply]
    · have hd : derivWithin (c • ũ) (Set.Ici (0 : ℝ)) 0 =
          c • derivWithin ũ (Set.Ici (0 : ℝ)) 0 :=
        derivWithin_const_smul c (h_c1.differentiableOn one_ne_zero 0 self_mem_Ici)
      rw [Pi.smul_apply, hd]
      exact SturmLiouville.satisfiesBCZero_smul c hbc
    · intro x hx
      rw [Pi.smul_apply, hsupp x hx, smul_zero]
    · filter_upwards [Lp.coeFn_smul c w, hw, ae_restrict_mem measurableSet_Ioi]
        with x hsmul h1 hxm
      have hx : x ∈ Set.Ici (0 : ℝ) := le_of_lt hxm
      have h_lin : (fun t ↦ (p t : ℂ) * derivWithin (c • ũ) (Set.Ici (0 : ℝ)) t) =ᶠ[𝓝[Set.Ici 0] x]
          c • (fun t ↦ (p t : ℂ) * derivWithin ũ (Set.Ici (0 : ℝ)) t) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [Pi.smul_apply]
        rw [derivWithin_const_smul c (h_c1.differentiableOn one_ne_zero t ht),
          smul_eq_mul, smul_eq_mul]
        ring
      change ((c • w : L2HalfLine) : ℝ → ℂ) x = _
      rw [hsmul, Pi.smul_apply, h1, h_lin.derivWithin_eq (h_lin.self_of_nhdsWithin hx),
        derivWithin_const_smul c ((hp_c1.mul hd_c1).differentiableOn one_ne_zero x hx)]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring

/-- The graph submodule of the maximal operator $H_{\max}$. -/
def maxOpGraph (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam) :
    Submodule ℂ (L2HalfLine × L2HalfLine) where
  carrier := {z | IsMaxPair p q α z.1 z.2}
  zero_mem' := by
    refine ⟨0, 0, 0, Lp.coeFn_zero ℂ 2 halfLineMeasure,
      fun x _ ↦ hasDerivWithinAt_const x (Set.Ici (0 : ℝ)) 0, continuousOn_const,
      SturmLiouville.satisfiesBCZero_zero α,
      fun b _ ↦ ⟨integrableOn_zero, fun x _ ↦ by simp⟩, ?_⟩
    filter_upwards [Lp.coeFn_zero ℂ 2 halfLineMeasure] with x hx
    change ((0 : L2HalfLine) : ℝ → ℂ) x = _
    rw [hx]; simp
  add_mem' := by
    rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ ⟨ũ₁, ũ₁', f₁, hu₁, hd₁, hc₁, hbc₁, hftc₁, hw₁⟩
      ⟨ũ₂, ũ₂', f₂, hu₂, hd₂, hc₂, hbc₂, hftc₂, hw₂⟩
    refine ⟨ũ₁ + ũ₂, ũ₁' + ũ₂', f₁ + f₂, ?_,
      fun x hx ↦ (hd₁ x hx).add (hd₂ x hx), hc₁.add hc₂,
      SturmLiouville.satisfiesBCZero_add hbc₁ hbc₂, fun b hb ↦ ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add u₁ u₂, hu₁, hu₂] with x hadd h1 h2
      change ((u₁ + u₂ : L2HalfLine) : ℝ → ℂ) x = (ũ₁ + ũ₂) x
      rw [hadd, Pi.add_apply, h1, h2, Pi.add_apply]
    · obtain ⟨hi₁, hf₁⟩ := hftc₁ b hb
      obtain ⟨hi₂, hf₂⟩ := hftc₂ b hb
      refine ⟨hi₁.add hi₂, fun x hx ↦ ?_⟩
      change (p x : ℂ) * (ũ₁' x + ũ₂' x) - (p 0 : ℂ) * (ũ₁' 0 + ũ₂' 0) =
        ∫ y in (0 : ℝ)..x, (f₁ y + f₂ y)
      rw [intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
          (hi₁.mono_set (Icc_subset_Icc_right hx.2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
          (hi₂.mono_set (Icc_subset_Icc_right hx.2))),
        ← hf₁ x hx, ← hf₂ x hx]
      ring
    · filter_upwards [Lp.coeFn_add w₁ w₂, hw₁, hw₂] with x hadd h1 h2
      change ((w₁ + w₂ : L2HalfLine) : ℝ → ℂ) x = -(f₁ + f₂) x - (q x : ℂ) * (ũ₁ + ũ₂) x
      rw [hadd, Pi.add_apply, h1, h2]
      simp only [Pi.add_apply]
      ring
  smul_mem' := by
    rintro c ⟨u, w⟩ ⟨ũ, ũ', f, hu, hd, hc, hbc, hftc, hw⟩
    refine ⟨c • ũ, c • ũ', c • f, ?_,
      fun x hx ↦ (hd x hx).const_smul c, hc.const_smul c,
      SturmLiouville.satisfiesBCZero_smul c hbc, fun b hb ↦ ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c u, hu] with x hsmul h1
      change ((c • u : L2HalfLine) : ℝ → ℂ) x = (c • ũ) x
      rw [hsmul, Pi.smul_apply, h1, Pi.smul_apply]
    · obtain ⟨hi, hf⟩ := hftc b hb
      refine ⟨hi.smul c, fun x hx ↦ ?_⟩
      change (p x : ℂ) * (c * ũ' x) - (p 0 : ℂ) * (c * ũ' 0) =
        ∫ y in (0 : ℝ)..x, c * f y
      rw [intervalIntegral.integral_const_mul, ← hf x hx]
      ring
    · filter_upwards [Lp.coeFn_smul c w, hw] with x hsmul h1
      change ((c • w : L2HalfLine) : ℝ → ℂ) x = -(c • f) x - (q x : ℂ) * (c • ũ) x
      rw [hsmul, Pi.smul_apply, h1]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring

/-- The minimal pre-operator $H_{00}$ on $L^2(\mathbb{R}_+)$. -/
def minPreOp {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) :
    L2HalfLine →ₗ.[ℂ] L2HalfLine :=
  Submodule.toLinearPMap (minPreOpGraph hcoeff α)

/-- The minimal closed operator $H_{\min} = \overline{H_{00}}$ on $L^2(\mathbb{R}_+)$. -/
def minOp {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) :
    L2HalfLine →ₗ.[ℂ] L2HalfLine :=
  (minPreOp hcoeff α).closure

/-- The maximal operator $H_{\max}$ on $L^2(\mathbb{R}_+)$. -/
def maxOp (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam) :
    L2HalfLine →ₗ.[ℂ] L2HalfLine :=
  Submodule.toLinearPMap (maxOpGraph p q α)

theorem mem_minPreOp_graph_iff {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (u w : L2HalfLine) :
    (u, w) ∈ (minPreOp hcoeff α).graph ↔ IsPreMinPair p q α u w := by
  have hg : ∀ z ∈ minPreOpGraph hcoeff α, z.1 = 0 → z.2 = 0 := fun z hz h0 ↦
    eq_zero_of_isMaxPair_zero (isPreMinPair_imp_isMaxPair hcoeff
      (by change IsPreMinPair p q α z.1 z.2 at hz; rwa [h0] at hz))
  have hgraph :
      (Submodule.toLinearPMap (minPreOpGraph hcoeff α)).graph = minPreOpGraph hcoeff α := by
    convert Submodule.toLinearPMap_graph_eq (minPreOpGraph hcoeff α) hg
  rw [minPreOp, hgraph]
  rfl

theorem mem_maxOp_graph_iff (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam)
    (u w : L2HalfLine) :
    (u, w) ∈ (maxOp p q α).graph ↔ IsMaxPair p q α u w := by
  have hg : ∀ z ∈ maxOpGraph p q α, z.1 = 0 → z.2 = 0 := fun z hz h0 ↦
    eq_zero_of_isMaxPair_zero (by change IsMaxPair p q α z.1 z.2 at hz; rwa [h0] at hz)
  have hgraph : (Submodule.toLinearPMap (maxOpGraph p q α)).graph = maxOpGraph p q α := by
    convert Submodule.toLinearPMap_graph_eq (maxOpGraph p q α) hg
  rw [maxOp, hgraph]
  rfl

theorem minPreOp_le_maxOp {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) :
    minPreOp hcoeff α ≤ maxOp p q α := by
  have hgraph : (minPreOp hcoeff α).graph ≤ (maxOp p q α).graph := by
    rintro ⟨u, w⟩ h
    exact (mem_maxOp_graph_iff p q α u w).mpr
      (isPreMinPair_imp_isMaxPair hcoeff ((mem_minPreOp_graph_iff hcoeff α u w).mp h))
  refine ⟨fun u hu ↦ ?_, fun x y hxy ↦ ?_⟩
  · have hmem : (u, minPreOp hcoeff α ⟨u, hu⟩) ∈ (minPreOp hcoeff α).graph :=
      (minPreOp hcoeff α).mem_graph_iff.mpr ⟨⟨u, hu⟩, rfl, rfl⟩
    obtain ⟨z, hz1, _⟩ := (maxOp p q α).mem_graph_iff.mp (hgraph hmem)
    dsimp only at hz1
    rw [← hz1]
    exact z.property
  · have hmem : ((x : L2HalfLine), minPreOp hcoeff α x) ∈ (maxOp p q α).graph :=
      hgraph ((minPreOp hcoeff α).mem_graph_iff.mpr ⟨x, rfl, rfl⟩)
    obtain ⟨z, hz1, hz2⟩ := (maxOp p q α).mem_graph_iff.mp hmem
    have hzy : z = y := Subtype.ext (hz1.trans hxy)
    dsimp only at hz2
    rw [← hz2, hzy]

theorem minPreOp_le_minOp {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) :
    minPreOp hcoeff α ≤ minOp hcoeff α :=
  (minPreOp hcoeff α).le_closure

/-! ### 5. Quasiresolvent Integral Kernel -/

/-- Pointwise integral formula for the quasiresolvent $(\mathcal{R}(z) h)(x)$ of $H_{\max}$:
$$(\mathcal{R}(z) h)(x) = \theta_z(x) \int_0^x \varphi_z(y)\,h(y)\,dy
  + \varphi_z(x) \int_x^\infty \theta_z(y)\,h(y)\,dy.$$ -/
def quasiResolventFn (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam) (z : ℂ)
    (h : L2HalfLine) (x : ℝ) : ℂ :=
  SturmLiouville.regTheta p q α z x *
      (∫ y in Set.Ioo (0 : ℝ) x, SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y) +
    SturmLiouville.regPhi p q α z x *
      (∫ y in Set.Ioi x, SturmLiouville.regTheta p q α z y * (h : ℝ → ℂ) y)

theorem quasiResolventFn_def (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam) (z : ℂ)
    (h : L2HalfLine) :
    quasiResolventFn p q α z h = fun x ↦
      SturmLiouville.regTheta p q α z x *
          (∫ y in Set.Ioo (0 : ℝ) x, SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y) +
        SturmLiouville.regPhi p q α z x *
          (∫ y in Set.Ioi x, SturmLiouville.regTheta p q α z y * (h : ℝ → ℂ) y) :=
  rfl

@[simp, grind =]
theorem quasiResolventFn_apply (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam) (z : ℂ)
    (h : L2HalfLine) (x : ℝ) :
    quasiResolventFn p q α z h x =
      SturmLiouville.regTheta p q α z x *
          (∫ y in Set.Ioo (0 : ℝ) x, SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y) +
        SturmLiouville.regPhi p q α z x *
          (∫ y in Set.Ioi x, SturmLiouville.regTheta p q α z y * (h : ℝ → ℂ) y) :=
  rfl

end Papers.arxiv_2106_04196
