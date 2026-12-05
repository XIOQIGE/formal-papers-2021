module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakir Aharonov, Jussi Behrndt, Fabrizio
   Colombo, Peter Schlosser, "A unified approach to Schrödinger evolution of superoscillations
   and supershifts", arXiv:2102.11795v1, https://arxiv.org/abs/2102.11795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11795.FresnelSector
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Function Spaces, Time-Dependent Schrödinger Equation, and Green's Function Assumptions

This module formalizes the foundational definitions of Section 3 (`GRENFREN`) of Aharonov,
Behrndt, Colombo, and Schlosser (`arXiv:2102.11795`):

* `IsAbsContOn`: The space $\mathrm{AC}(I)$ of functions $f : I \to \mathbb{C}$ admitting a locally
  integrable density $g \in L^1_{\mathrm{loc}}(I)$ with $f(y) - f(x) = \int_x^y g(s)\,ds$.
* `InAC12`: The anisotropic Sobolev-type space $\mathrm{AC}_{1,2}((0, T) \times \mathbb{R})$ for
  $T \in (0, \infty]$.
* `IsSchrodingerPDE` and `IsSchrodingerSolution`: Solutions of the time-dependent Schrödinger
  Cauchy problem $i \partial_t \Psi = (-\partial_x^2 + V(t, x))\Psi$,
  $\lim_{t \to 0^+} \Psi(t, x) = F(x)$.
* `GreensFunctionAssumptions`: Assumption 3.1 (`ass_Greensfunction`) on the holomorphic
  extension, quadratic phase extraction, initial-value asymptotics, and derivative growth bounds
  of $G(t, x, z)$.
* `waveFunction`: The Gaussian-regularized Fresnel wave function
  $\Psi(t, x; F) = \lim_{\varepsilon \to 0^+} \int_{\mathbb{R}} e^{-\varepsilon y^2}
  G(t, x, y) F(y)\,dy$.

## Source correspondence

* `Eq_Absolute_continuous_integral` (`main.tex:400`): `IsAbsContOn`.
* `Eq_AC12` (`main.tex:405`): `InAC12`.
* `Eq_Schroedinger` (`main.tex:409-414`): `IsSchrodingerPDE` and `IsSchrodingerSolution`.
* `ass_Greensfunction` (`main.tex:422-460`): `GreensFunctionAssumptions`.
* `Eq_Psi` (`main.tex:491`): `waveFunction`.

## Formalization notes

* In Assumption 3.1 (iv) (`main.tex:454`), the text states
  $A_1 \in L^1_{\mathrm{loc}}((0,T) \times \mathbb{R})$ while lines 554 and 565 evaluate
  one-dimensional slice integrals $\int_{t_0}^t A_1(\tau, x)\,d\tau$ and
  $\int_{x_0}^x A_1(t, \xi)\,d\xi$ for every fixed $x \in \mathbb{R}$ and $t \in (0, T)$. Because
  a two-variable $L^1_{\mathrm{loc}}$ function can blow up on a measure-zero vertical or horizontal
  line (such as $A_1(t, x) = |x - x_0|^{-1}$), `GreensFunctionAssumptions` explicitly includes the
  1D slice local integrability hypotheses `hA₁_slice_t` and `hA₁_slice_x`. See
  `README.md` (`## Formalization Notes`, §1).
-/

public section

namespace Papers.arxiv_2102_11795

open Complex Filter MeasureTheory Set Topology
open scoped Interval

/-- The open time interval $(0, T) \subseteq \mathbb{R}$ for $T \in (0, \infty]$. -/
@[expose] def timeInterval (T : EReal) : Set ℝ :=
  {t : ℝ | 0 < (t : EReal) ∧ (t : EReal) < T}

/-- The half-open time interval $[0, T) \subseteq \mathbb{R}$ for $T \in (0, \infty]$. -/
@[expose] def timeIntervalZero (T : EReal) : Set ℝ :=
  {t : ℝ | 0 ≤ (t : EReal) ∧ (t : EReal) < T}

@[simp]
lemma mem_timeInterval_iff {T : EReal} {t : ℝ} :
    t ∈ timeInterval T ↔ 0 < (t : EReal) ∧ (t : EReal) < T :=
  Iff.rfl

@[simp]
lemma mem_timeIntervalZero_iff {T : EReal} {t : ℝ} :
    t ∈ timeIntervalZero T ↔ 0 ≤ (t : EReal) ∧ (t : EReal) < T :=
  Iff.rfl

lemma timeInterval_subset_timeIntervalZero (T : EReal) :
    timeInterval T ⊆ timeIntervalZero T :=
  fun _ ht => ⟨ht.1.le, ht.2⟩

lemma timeInterval_eq_Ioi : timeInterval ⊤ = Ioi (0 : ℝ) := by
  ext t
  simp [timeInterval, EReal.coe_pos]

lemma timeInterval_eq_Ioo (T : ℝ) : timeInterval (T : EReal) = Ioo 0 T := by
  ext t
  simp [timeInterval, EReal.coe_pos]

lemma isOpen_timeInterval (T : EReal) : IsOpen (timeInterval T) := by
  cases T using EReal.rec with
  | bot =>
    have : timeInterval ⊥ = ∅ := by ext t; simp [timeInterval]
    rw [this]; exact isOpen_empty
  | coe r =>
    rw [timeInterval_eq_Ioo]; exact isOpen_Ioo
  | top =>
    rw [timeInterval_eq_Ioi]; exact isOpen_Ioi

lemma convex_timeInterval (T : EReal) : Convex ℝ (timeInterval T) := by
  cases T using EReal.rec with
  | bot =>
    have : timeInterval ⊥ = ∅ := by ext t; simp [timeInterval]
    rw [this]; exact convex_empty
  | coe r =>
    rw [timeInterval_eq_Ioo]; exact convex_Ioo 0 r
  | top =>
    rw [timeInterval_eq_Ioi]; exact convex_Ioi 0

private lemma convex_uIcc_subset {I : Set ℝ} (hconv : Convex ℝ I) {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) : uIcc x y ⊆ I := by
  rcases le_total x y with hxy | hyx
  · rw [uIcc_of_le hxy, ← segment_eq_Icc hxy]
    exact hconv.segment_subset hx hy
  · rw [uIcc_of_ge hyx, ← segment_eq_Icc hyx]
    exact hconv.segment_subset hy hx

/-- **Definition (3.1)** (`Eq_Absolute_continuous_integral`, `main.tex:400`):
A function $f : I \to \mathbb{C}$ belongs to $\mathrm{AC}(I)$ if there exists
$g \in L^1_{\mathrm{loc}}(I)$ such that $f(y) - f(x) = \int_x^y g(s)\,ds$ for all $x, y \in I$. -/
@[expose] def IsAbsContOn (f : ℝ → ℂ) (I : Set ℝ) : Prop :=
  ∃ g : ℝ → ℂ, LocallyIntegrableOn g I ∧ ∀ x ∈ I, ∀ y ∈ I, f y - f x = ∫ s in x..y, g s

lemma IsAbsContOn.of_hasDerivAt_continuousOn {f f' : ℝ → ℂ} {I : Set ℝ}
    (hI : MeasurableSet I) (hconv : Convex ℝ I) (hderiv : ∀ x ∈ I, HasDerivAt f (f' x) x)
    (hcont : ContinuousOn f' I) : IsAbsContOn f I := by
  refine ⟨f', hcont.locallyIntegrableOn hI, fun x hx y hy => ?_⟩
  have hsub : uIcc x y ⊆ I := convex_uIcc_subset hconv hx hy
  have hint : IntervalIntegrable f' volume x y := (hcont.mono hsub).intervalIntegrable
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hderiv s (hsub hs)) hint).symm

lemma IsAbsContOn.add {f₁ f₂ : ℝ → ℂ} {I : Set ℝ} (hconv : Convex ℝ I)
    (hf₁ : IsAbsContOn f₁ I) (hf₂ : IsAbsContOn f₂ I) :
    IsAbsContOn (fun x => f₁ x + f₂ x) I := by
  obtain ⟨g₁, hg₁, hftc₁⟩ := hf₁
  obtain ⟨g₂, hg₂, hftc₂⟩ := hf₂
  refine ⟨fun x => g₁ x + g₂ x, hg₁.add hg₂, fun x hx y hy => ?_⟩
  have hsub : uIcc x y ⊆ I := convex_uIcc_subset hconv hx hy
  have hi₁ : IntervalIntegrable g₁ volume x y :=
    ((hg₁.mono_set hsub).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hi₂ : IntervalIntegrable g₂ volume x y :=
    ((hg₂.mono_set hsub).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  rw [intervalIntegral.integral_add hi₁ hi₂, ← hftc₁ x hx y hy, ← hftc₂ x hx y hy]
  ring

lemma IsAbsContOn.const_mul {f : ℝ → ℂ} {I : Set ℝ} (c : ℂ) (hf : IsAbsContOn f I) :
    IsAbsContOn (fun x => c * f x) I := by
  obtain ⟨g, hg, hftc⟩ := hf
  refine ⟨fun x => c * g x, fun x hx => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨s, hs, hgs⟩ := hg x hx
    exact ⟨s, hs, hgs.const_mul c⟩
  · rw [intervalIntegral.integral_const_mul, ← hftc x hx y hy]
    ring

lemma IsAbsContOn.sub {f₁ f₂ : ℝ → ℂ} {I : Set ℝ} (hconv : Convex ℝ I)
    (hf₁ : IsAbsContOn f₁ I) (hf₂ : IsAbsContOn f₂ I) :
    IsAbsContOn (fun x => f₁ x - f₂ x) I := by
  have hneg : IsAbsContOn (fun x => (-1 : ℂ) * f₂ x) I := hf₂.const_mul (-1)
  simpa [sub_eq_add_neg] using hf₁.add hconv hneg

private lemma locallyIntegrableOn_intervalIntegrable {g : ℝ → ℂ} {I : Set ℝ}
    (hg : LocallyIntegrableOn g I) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ I) :
    IntervalIntegrable g volume a b := by
  have hi : IntegrableOn g (Icc a b) volume :=
    (hg.mono_set hsub).integrableOn_isCompact isCompact_Icc
  rw [← uIcc_of_le hab] at hi
  exact hi.intervalIntegrable

lemma IsAbsContOn.continuousOn {f : ℝ → ℂ} {I : Set ℝ} (hconv : Convex ℝ I)
    (hf : IsAbsContOn f I) : ContinuousOn f I := by
  obtain ⟨g, hg, hftc⟩ := hf
  intro x hx
  by_cases hleft : ∃ a ∈ I, a < x
  · obtain ⟨a, ha, hax⟩ := hleft
    by_cases hright : ∃ b ∈ I, x < b
    · obtain ⟨b, hb, hxb⟩ := hright
      have hsub : Icc a b ⊆ I := by
        simpa [uIcc_of_le (hax.trans hxb).le] using convex_uIcc_subset hconv ha hb
      have hint : IntervalIntegrable g volume a b :=
        locallyIntegrableOn_intervalIntegrable hg (hax.trans hxb).le hsub
      have hc : ContinuousOn (fun y => f a + ∫ s in a..y, g s) (Icc a b) := by
        rw [← uIcc_of_le (hax.trans hxb).le]
        exact continuousOn_const.add
          (intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc)
      have heq : EqOn f (fun y => f a + ∫ s in a..y, g s) (Icc a b) := fun y hy => by
        dsimp only
        rw [← hftc a ha y (hsub hy)]
        ring
      exact ((hc.congr heq).continuousAt (Icc_mem_nhds hax hxb)).continuousWithinAt
    · push Not at hright
      have hsub : Icc a x ⊆ I := by
        simpa [uIcc_of_le hax.le] using convex_uIcc_subset hconv ha hx
      have hint : IntervalIntegrable g volume a x :=
        locallyIntegrableOn_intervalIntegrable hg hax.le hsub
      have hc : ContinuousOn (fun y => f a + ∫ s in a..y, g s) (Icc a x) := by
        rw [← uIcc_of_le hax.le]
        exact continuousOn_const.add
          (intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc)
      have heq : EqOn f (fun y => f a + ∫ s in a..y, g s) (Icc a x) := fun y hy => by
        dsimp only
        rw [← hftc a ha y (hsub hy)]
        ring
      have hc' : ContinuousWithinAt f (Icc a x) x :=
        (hc.congr heq) x ⟨hax.le, le_rfl⟩
      have hnhds : Icc a x ∈ 𝓝[I] x := by
        rw [mem_nhdsWithin]
        refine ⟨Ioi a, isOpen_Ioi, hax, fun y hy => ⟨hy.1.le, hright y hy.2⟩⟩
      exact hc'.mono_of_mem_nhdsWithin hnhds
  · push Not at hleft
    by_cases hright : ∃ b ∈ I, x < b
    · obtain ⟨b, hb, hxb⟩ := hright
      have hsub : Icc x b ⊆ I := by
        simpa [uIcc_of_le hxb.le] using convex_uIcc_subset hconv hx hb
      have hint : IntervalIntegrable g volume x b :=
        locallyIntegrableOn_intervalIntegrable hg hxb.le hsub
      have hc : ContinuousOn (fun y => f x + ∫ s in x..y, g s) (Icc x b) := by
        rw [← uIcc_of_le hxb.le]
        exact continuousOn_const.add
          (intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc)
      have heq : EqOn f (fun y => f x + ∫ s in x..y, g s) (Icc x b) := fun y hy => by
        dsimp only
        rw [← hftc x hx y (hsub hy)]
        ring
      have hc' : ContinuousWithinAt f (Icc x b) x :=
        (hc.congr heq) x ⟨le_rfl, hxb.le⟩
      have hnhds : Icc x b ∈ 𝓝[I] x := by
        rw [mem_nhdsWithin]
        refine ⟨Iio b, isOpen_Iio, hxb, fun y hy => ⟨hleft y hy.2, hy.1.le⟩⟩
      exact hc'.mono_of_mem_nhdsWithin hnhds
    · push Not at hright
      have hI_eq : I = {x} := by
        ext y
        simp only [mem_singleton_iff]
        exact ⟨fun hy => le_antisymm (hright y hy) (hleft y hy), fun hy => hy ▸ hx⟩
      rw [hI_eq]
      exact continuousWithinAt_singleton

lemma IsAbsContOn.ae_hasDerivAt {f : ℝ → ℂ} {I : Set ℝ} (hI : IsOpen I)
    (hf : IsAbsContOn f I) :
    ∃ g : ℝ → ℂ, LocallyIntegrableOn g I ∧ ∀ᵐ x ∂(volume.restrict I), HasDerivAt f (g x) x := by
  obtain ⟨g, hg, hftc⟩ := hf
  refine ⟨g, hg, ?_⟩
  let Q : Type := {p : ℚ × ℚ // Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ I}
  have hcov : I = ⋃ p : Q, Ioo (p.1.1 : ℝ) (p.1.2 : ℝ) := by
    ext x
    simp only [mem_iUnion, mem_Ioo]
    constructor
    · intro hx
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hI x hx
      obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show x - r < x by linarith)
      obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show x < x + r by linarith)
      have hsub : Icc (q₁ : ℝ) (q₂ : ℝ) ⊆ I := by
        intro y hy
        apply hr_sub
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact ⟨⟨(q₁, q₂), hsub⟩, hq₁_hi, hq₂_lo⟩
    · rintro ⟨p, hx1, hx2⟩
      exact p.2 ⟨hx1.le, hx2.le⟩
  rw [hcov, ae_restrict_iUnion_iff]
  intro p
  by_cases hp_le : (p.1.1 : ℝ) ≤ (p.1.2 : ℝ)
  · have ha_mem : (p.1.1 : ℝ) ∈ I := p.2 (left_mem_Icc.mpr hp_le)
    have hint : IntervalIntegrable g volume (p.1.1 : ℝ) (p.1.2 : ℝ) :=
      locallyIntegrableOn_intervalIntegrable hg hp_le p.2
    have hae := hint.ae_hasDerivAt_integral
    rw [uIcc_of_le hp_le] at hae
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with y hy hy_mem
    have hd := hy ⟨hy_mem.1.le, hy_mem.2.le⟩ (p.1.1 : ℝ) ⟨le_rfl, hp_le⟩
    have hd' : HasDerivAt (fun t => f (p.1.1 : ℝ) + ∫ s in (p.1.1 : ℝ)..t, g s) (g y) y :=
      hd.const_add (f (p.1.1 : ℝ))
    have hev : (fun t => f (p.1.1 : ℝ) + ∫ s in (p.1.1 : ℝ)..t, g s) =ᶠ[𝓝 y] f := by
      filter_upwards [hI.mem_nhds (p.2 ⟨hy_mem.1.le, hy_mem.2.le⟩)] with t ht
      rw [← hftc (p.1.1 : ℝ) ha_mem t ht]; ring
    exact hd'.congr_of_eventuallyEq hev.symm
  · have hemp : Ioo (p.1.1 : ℝ) (p.1.2 : ℝ) = ∅ := Ioo_eq_empty (by linarith)
    rw [hemp]
    simp

/-- **Definition (3.2)** (`Eq_AC12`, `main.tex:405`):
The function space $\mathrm{AC}_{1,2}((0, T) \times \mathbb{R})$ consisting of functions
$\Psi : (0, T) \times \mathbb{R} \to \mathbb{C}$ such that
$\Psi(\cdot, x) \in \mathrm{AC}((0, T))$ for every $x \in \mathbb{R}$ and
$\Psi(t, \cdot), \partial_x \Psi(t, \cdot) \in \mathrm{AC}(\mathbb{R})$ for every $t \in (0, T)$. -/
@[expose] def InAC12 (T : EReal) (Ψ : ℝ → ℝ → ℂ) : Prop :=
  (∀ x : ℝ, IsAbsContOn (fun t => Ψ t x) (timeInterval T)) ∧
  (∀ t ∈ timeInterval T, IsAbsContOn (fun x => Ψ t x) univ) ∧
  (∀ t ∈ timeInterval T, IsAbsContOn (fun x => deriv (fun y => Ψ t y) x) univ)

theorem inAC12_iff {T : EReal} {Ψ : ℝ → ℝ → ℂ} :
    InAC12 T Ψ ↔
      (∀ x : ℝ, IsAbsContOn (fun t => Ψ t x) (timeInterval T)) ∧
      (∀ t ∈ timeInterval T, IsAbsContOn (fun x => Ψ t x) univ) ∧
      (∀ t ∈ timeInterval T, IsAbsContOn (fun x => deriv (fun y => Ψ t y) x) univ) :=
  Iff.rfl

/-- **Equation (3.3a) / (3.5)** (`Eq_Schroedinger1`, `Eq_Schroedinger_G`, `main.tex:411, 433`):
A function $\Psi \in \mathrm{AC}_{1,2}((0, T) \times \mathbb{R})$ satisfies the time-dependent
Schrödinger differential equation
$$i \frac{\partial}{\partial t}\Psi(t, x) =
  \Big(-\frac{\partial^2}{\partial x^2} + V(t, x)\Big)\Psi(t, x)$$
for almost every $(t, x) \in (0, T) \times \mathbb{R}$ (`main.tex:411, 565-572`). -/
@[expose] def IsSchrodingerPDE (T : EReal) (V Ψ : ℝ → ℝ → ℂ) : Prop :=
  InAC12 T Ψ ∧
  ∀ᵐ p ∂(volume.restrict (timeInterval T ×ˢ univ)),
    Complex.I * deriv (fun s => Ψ s p.2) p.1 =
      -deriv (deriv (fun y => Ψ p.1 y)) p.2 + V p.1 p.2 * Ψ p.1 p.2

theorem isSchrodingerPDE_iff {T : EReal} {V Ψ : ℝ → ℝ → ℂ} :
    IsSchrodingerPDE T V Ψ ↔
      InAC12 T Ψ ∧
      ∀ᵐ p ∂(volume.restrict (timeInterval T ×ˢ univ)),
        Complex.I * deriv (fun s => Ψ s p.2) p.1 =
          -deriv (deriv (fun y => Ψ p.1 y)) p.2 + V p.1 p.2 * Ψ p.1 p.2 :=
  Iff.rfl

/-- **Equation (3.3)** (`Eq_Schroedinger`, `main.tex:409-414`):
A function $\Psi \in \mathrm{AC}_{1,2}((0, T) \times \mathbb{R})$ is a solution of the
time-dependent Schrödinger Cauchy problem with potential $V$ and initial datum $F$ if it satisfies
`IsSchrodingerPDE T V Ψ` together with $\lim_{t \to 0^+} \Psi(t, x) = F(x)$ for all
$x \in \mathbb{R}$. -/
@[expose] def IsSchrodingerSolution (T : EReal) (V : ℝ → ℝ → ℂ) (F : ℝ → ℂ) (Ψ : ℝ → ℝ → ℂ) :
    Prop :=
  IsSchrodingerPDE T V Ψ ∧
  ∀ x : ℝ, Tendsto (fun t => Ψ t x) (𝓝[>] 0) (𝓝 (F x))

theorem isSchrodingerSolution_iff {T : EReal} {V : ℝ → ℝ → ℂ} {F : ℝ → ℂ} {Ψ : ℝ → ℝ → ℂ} :
    IsSchrodingerSolution T V F Ψ ↔
      IsSchrodingerPDE T V Ψ ∧
      ∀ x : ℝ, Tendsto (fun t => Ψ t x) (𝓝[>] 0) (𝓝 (F x)) :=
  Iff.rfl

/-- **Assumption 3.1** (`ass_Greensfunction`, `main.tex:422-460`):
Structural, analyticity, asymptotic, and derivative-bound hypotheses on a Green's function
$G : (0, T) \times \mathbb{R} \times \Omega \to \mathbb{C}$ ($T \in (0, \infty]$) associated to the
potential $V : (0, T) \times \mathbb{R} \to \mathbb{C}$. -/
structure GreensFunctionAssumptions (T : EReal) (V : ℝ → ℝ → ℂ)
    (G : ℝ → ℝ → ℂ → ℂ) where
  /-- Positivity of the time horizon $T \in (0, \infty]$ (`main.tex:423`). -/
  hT : (0 : EReal) < T
  /-- Opening angle $\alpha \in (0, \pi/2)$ of the double sector $S_\alpha$. -/
  α : ℝ
  hα₀ : 0 < α
  hαπ : α < Real.pi / 2
  /-- Open complex domain $\Omega \supseteq S_\alpha$ on which $z \mapsto G(t, x, z)$ is
  holomorphic. -/
  Ω : Set ℂ
  hΩ : IsOpen Ω
  hS : doubleSector α ⊆ Ω
  hholo : ∀ t ∈ timeInterval T, ∀ x : ℝ, DifferentiableOn ℂ (fun z => G t x z) Ω
  hpde : ∀ z ∈ doubleSector α, IsSchrodingerPDE T V (fun t x => G t x z)
  /-- Positive quadratic phase coefficient $a : (0, T) \to (0, \infty)$ with $\lim_{t\to 0^+} a(t) =
  \infty$. -/
  a : ℝ → ℝ
  ha_ac : IsAbsContOn (fun t => (a t : ℂ)) (timeInterval T)
  ha_pos : ∀ t ∈ timeInterval T, 0 < a t
  ha_lim : Tendsto a (𝓝[>] 0) atTop
  /-- Reduced Green's kernel $\widetilde{G}(t, x, z)$ satisfying
  $G(t, x, z) = e^{i a(t)(z-x)^2} \widetilde{G}(t, x, z)$. -/
  Gtilde : ℝ → ℝ → ℂ → ℂ
  hdecomp : ∀ t ∈ timeInterval T, ∀ x : ℝ, ∀ z ∈ Ω,
    G t x z = Complex.exp (Complex.I * (a t : ℂ) * (z - (x : ℂ)) ^ 2) * Gtilde t x z
  /-- Exponential prefactor $A_0(t, x) \ge 0$ in $|\widetilde{G}(t, x, z)| \le A_0(t, x)
  e^{B_0(t, x)|z|}$. -/
  A₀ : ℝ → ℝ → ℝ
  /-- Exponential growth rate $B_0(t, x) \ge 0$ in $|\widetilde{G}(t, x, z)| \le A_0(t, x)
  e^{B_0(t, x)|z|}$. -/
  B₀ : ℝ → ℝ → ℝ
  hA₀_nn : ∀ t ∈ timeInterval T, ∀ x : ℝ, 0 ≤ A₀ t x
  hB₀_nn : ∀ t ∈ timeInterval T, ∀ x : ℝ, 0 ≤ B₀ t x
  hbound₀ : ∀ t ∈ timeInterval T, ∀ x : ℝ, ∀ z ∈ Ω,
    ‖Gtilde t x z‖ ≤ A₀ t x * Real.exp (B₀ t x * ‖z‖)
  /-- Continuous extension of $(t, x) \mapsto A_0(t, x) / \sqrt{a(t)}$ to $[0, T) \times
  \mathbb{R}$. -/
  A₀_ext : ℝ → ℝ → ℝ
  /-- Continuous extension of $B_0$ to $[0, T) \times \mathbb{R}$. -/
  B₀_ext : ℝ → ℝ → ℝ
  hA₀_cont : ContinuousOn (fun p : ℝ × ℝ => A₀_ext p.1 p.2) (timeIntervalZero T ×ˢ univ)
  hB₀_cont : ContinuousOn (fun p : ℝ × ℝ => B₀_ext p.1 p.2) (timeIntervalZero T ×ˢ univ)
  hA₀_eq : ∀ t ∈ timeInterval T, ∀ x : ℝ, A₀ t x / Real.sqrt (a t) = A₀_ext t x
  hB₀_eq : ∀ t ∈ timeInterval T, ∀ x : ℝ, B₀ t x = B₀_ext t x
  hinit : ∀ x : ℝ, ∀ z ∈ Ω,
    Tendsto (fun t => Gtilde t x z / ((Real.sqrt (a t) : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (1 / Complex.sqrt (Complex.I * Real.pi)))
  /-- Locally integrable prefactor $A_1(t, x) \ge 0$ bounding $\partial_x \widetilde{G}$,
  $\partial_x^2 \widetilde{G}$, and $\partial_t \widetilde{G}$ on $S_\alpha$. -/
  A₁ : ℝ → ℝ → ℝ
  /-- Continuous exponential growth rate $B_1(t, x) \ge 0$ bounding $\partial_x \widetilde{G}$,
  $\partial_x^2 \widetilde{G}$, and $\partial_t \widetilde{G}$ on $S_\alpha$. -/
  B₁ : ℝ → ℝ → ℝ
  hA₁_nn : ∀ t ∈ timeInterval T, ∀ x : ℝ, 0 ≤ A₁ t x
  hA₁_loc : LocallyIntegrableOn (fun p : ℝ × ℝ => A₁ p.1 p.2) (timeInterval T ×ˢ univ)
  hA₁_slice_t : ∀ x : ℝ, LocallyIntegrableOn (fun t => A₁ t x) (timeInterval T)
  hA₁_slice_x : ∀ t ∈ timeInterval T, LocallyIntegrableOn (fun x => A₁ t x) univ
  hB₁_nn : ∀ t ∈ timeInterval T, ∀ x : ℝ, 0 ≤ B₁ t x
  hB₁_cont : ContinuousOn (fun p : ℝ × ℝ => B₁ p.1 p.2) (timeInterval T ×ˢ univ)
  hbound_dx : ∀ t ∈ timeInterval T, ∀ x : ℝ, ∀ z ∈ doubleSector α,
    ‖deriv (fun y => Gtilde t y z) x‖ ≤ A₁ t x * Real.exp (B₁ t x * ‖z‖)
  hbound_dxx : ∀ t ∈ timeInterval T, ∀ x : ℝ, ∀ z ∈ doubleSector α,
    ‖deriv (deriv (fun y => Gtilde t y z)) x‖ ≤ A₁ t x * Real.exp (B₁ t x * ‖z‖)
  hbound_dt : ∀ t ∈ timeInterval T, ∀ x : ℝ, ∀ z ∈ doubleSector α,
    ‖deriv (fun s => Gtilde s x z) t‖ ≤ A₁ t x * Real.exp (B₁ t x * ‖z‖)

/-- **Equation (3.11)** (`Eq_Psi`, `main.tex:491`):
The Gaussian-regularized Fresnel wave function associated to a Green's function $G$ and initial
condition $F$:
$$\Psi(t, x; F) \coloneqq
  \lim_{\varepsilon \to 0^+} \int_{\mathbb{R}} e^{-\varepsilon y^2} G(t, x, y) F(y)\,dy.$$ -/
@[expose] noncomputable def waveFunction (G : ℝ → ℝ → ℂ → ℂ) (F : ℝ → ℂ) (t x : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ =>
    ∫ y : ℝ, Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * G t x y * F y

/-- Defining equation for `waveFunction`. -/
theorem waveFunction_def (G : ℝ → ℝ → ℂ → ℂ) (F : ℝ → ℂ) (t x : ℝ) :
    waveFunction G F t x =
      limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ =>
        ∫ y : ℝ, Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * G t x y * F y :=
  rfl

end Papers.arxiv_2102_11795
