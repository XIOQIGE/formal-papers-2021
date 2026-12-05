module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "A Family of Bounded and
   Analytic Hyper-Operators", arXiv:2106.03935, https://arxiv.org/abs/2106.03935. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Connected.Basic

/-!
# Core Definitions for Bounded and Analytic Hyper-Operators (`arXiv:2106.03935v1`)

This module formalizes the geometric domains, differintegral operators, function spaces, dynamical
basins, and hyper-operator predicates from Sections 1–5 of James David Nixon, *A Family of
Bounded and Analytic Hyper-Operators* (`arXiv:2106.03935v1`).

## Main declarations

* `openSector`, `literalSector`, `rightHalfPlane`, `etaThreshold`: complex sectors $S_\theta$,
  the right half-plane $\mathbb{C}_{\Re(z) > 0}$, and the Euler threshold $\eta = e^{1/e}$.
* `existsUnique_tetFixedPt`, `tetFixedPt`, `tetMultiplier`: the unique attracting fixed point
  $\omega_\alpha \in (1, e)$ of $\xi \mapsto \alpha^\xi$ and its multiplier
  $\lambda_\alpha = \ln \omega_\alpha \in (0, 1)$ for $\alpha \in (1, \eta)$.
* `rayPoint`, `rayIntegral`, `rayDifferintegral`, `rayIntegralSplitSum`,
  `rayIntegralLiteralSum`, `rayIntegralTail`, `LiteralInS`, `ReflectedInS`, `LiteralInE`,
  `ParenInE`: ray differintegrals and the Section 2 spaces $\mathbb{S}_\theta$, its reflected
  variant, and $\mathbb{E}_\theta$.
* `IsDomain`, `AttractingHolomorphicMap`, `attractionBasin`, `immediateBasin`,
  `IsGlobalFractionalIteration`, `thetaSeries`: Section 3–4 holomorphic dynamics and fractional
  iteration predicates.
* `IsHyperOpChain`, `IsHyperOpTailChain`: Section 5 hyper-operator chain specifications (`ALGBND`).

## Source correspondence

* `arXiv:2106.03935v1`, Section 1–5 (`main.tex` lines 33, 61–71, 117–139, 145–157, 251–256,
  352–448, 458–486, 647–669).

* The literal definition of $\mathbb{S}_\theta$ (`main.tex:137-139`) requires integrability of
  $|f(y)|$ on rays in $S_\theta$, whereas the differintegral (`main.tex:129, 149`) evaluates
  $f(w - y)$ (so at $w = 0$ one integrates $f(-y)$); both `LiteralInS` and `ReflectedInS` are
  provided.
* The literal definition of $\mathbb{E}_\theta$ (`main.tex:251-256`) requires
  $\limsup_{n\to\infty} |F(z+n)|^{1/n} = 0$ and $|\Gamma(z) F(-z)| \le C_\delta e^{\delta -
  \theta |\Im(z)|}$ on $\pi/2 \le |\arg(z)| < \pi$; both literal and parenthesized bounds are
  captured for rigorous refutation.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2106_03935

/-! ### 1. Complex sectors, right half-plane, and the `e^(1/e)` fixed-point parameters -/

/-- The punctured open sector $\{w \in \mathbb{C} \mid w \ne 0 \land |\arg(w)| < \theta\}$. -/
def openSector (θ : ℝ) : Set ℂ :=
  {w : ℂ | w ≠ 0 ∧ |w.arg| < θ}

/-- Function-level unfolding of `openSector`. -/
theorem openSector_def (θ : ℝ) :
    openSector θ = {w : ℂ | w ≠ 0 ∧ |w.arg| < θ} := by rfl

/-- Membership characterization for `openSector`. -/
@[simp, grind =]
theorem mem_openSector_iff {θ : ℝ} {w : ℂ} :
    w ∈ openSector θ ↔ w ≠ 0 ∧ |w.arg| < θ := by rfl

/-- The literal unpunctured sector $\{w \in \mathbb{C} \mid |\arg(w)| < \theta\}$ of
`main.tex:117`. -/
def literalSector (θ : ℝ) : Set ℂ :=
  {w : ℂ | |w.arg| < θ}

/-- Function-level unfolding of `literalSector`. -/
theorem literalSector_def (θ : ℝ) :
    literalSector θ = {w : ℂ | |w.arg| < θ} := by rfl

/-- Membership characterization for `literalSector`. -/
@[simp, grind =]
theorem mem_literalSector_iff {θ : ℝ} {w : ℂ} :
    w ∈ literalSector θ ↔ |w.arg| < θ := by rfl

/-- Every point of `openSector θ` lies in `literalSector θ`. -/
theorem openSector_subset_literalSector (θ : ℝ) :
    openSector θ ⊆ literalSector θ :=
  fun _ hw ↦ (mem_openSector_iff.mp hw).2

/-- The open right half-plane $\mathbb{C}_{\Re(z) > 0}$. -/
def rightHalfPlane : Set ℂ :=
  {z : ℂ | 0 < z.re}

/-- Function-level unfolding of `rightHalfPlane`. -/
theorem rightHalfPlane_def :
    rightHalfPlane = {z : ℂ | 0 < z.re} := by rfl

/-- Membership characterization for `rightHalfPlane`. -/
@[simp, grind =]
theorem mem_rightHalfPlane_iff {z : ℂ} :
    z ∈ rightHalfPlane ↔ 0 < z.re := by rfl

/-- `rightHalfPlane` is open in `ℂ`. -/
theorem isOpen_rightHalfPlane : IsOpen rightHalfPlane := by
  rw [rightHalfPlane_def]
  exact isOpen_lt continuous_const Complex.continuous_re

/-- `rightHalfPlane` is convex in `ℂ`. -/
theorem convex_rightHalfPlane : Convex ℝ rightHalfPlane := by
  intro x hx y hy a b ha hb hab
  simp only [mem_rightHalfPlane_iff, Complex.add_re, Complex.real_smul,
    Complex.re_ofReal_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    linarith
  · have h1 : 0 < a * x.re := mul_pos ha_pos hx
    have h2 : 0 ≤ b * y.re := mul_nonneg hb hy.le
    linarith

/-- `rightHalfPlane` is preconnected in `ℂ`. -/
theorem isPreconnected_rightHalfPlane : IsPreconnected rightHalfPlane :=
  convex_rightHalfPlane.isPreconnected

/-- The Euler exponential threshold $\eta = e^{1/e}$. -/
noncomputable def etaThreshold : ℝ :=
  Real.exp (Real.exp (-1))

/-- Definitional unfolding of `etaThreshold`. -/
theorem etaThreshold_def :
    etaThreshold = Real.exp (Real.exp (-1)) := by rfl

/-- `1 < etaThreshold`. -/
theorem one_lt_etaThreshold : 1 < etaThreshold := by
  rw [etaThreshold_def, Real.one_lt_exp_iff]
  exact Real.exp_pos (-1)

/-- `etaThreshold < Real.exp 1`. -/
theorem etaThreshold_lt_exp_one : etaThreshold < Real.exp 1 := by
  rw [etaThreshold_def, Real.exp_lt_exp]
  exact Real.exp_neg_one_lt_half.trans (by norm_num)

private lemma strictMonoOn_log_div_self :
    StrictMonoOn (fun ω : ℝ ↦ Real.log ω / ω) (Set.Icc 1 (Real.exp 1)) := by
  have hcont : ContinuousOn (fun ω : ℝ ↦ Real.log ω / ω) (Set.Icc 1 (Real.exp 1)) := by
    intro ω hω
    have hω0 : ω ≠ 0 := by linarith [hω.1]
    exact ((Real.continuousAt_log hω0).div continuousAt_id hω0).continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Icc 1 (Real.exp 1)) hcont fun ω hω ↦ ?_
  rw [interior_Icc] at hω
  have hω_pos : 0 < ω := by linarith [hω.1]
  have hlog_lt : Real.log ω < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log hω_pos hω.2
  have hd' : HasDerivAt (fun x : ℝ ↦ Real.log x / x)
      ((ω⁻¹ * ω - Real.log ω * 1) / ω ^ 2) ω :=
    (Real.hasDerivAt_log hω_pos.ne').div (hasDerivAt_id ω) hω_pos.ne'
  rw [hd'.deriv, inv_mul_cancel₀ hω_pos.ne', mul_one]
  exact div_pos (sub_pos.mpr hlog_lt) (sq_pos_of_pos hω_pos)

/-- Existence and uniqueness of the fixed point $\omega \in (1, e)$ solving
$\omega^{1/\omega} = \alpha$ for every $\alpha \in (1, \eta)$. -/
theorem existsUnique_tetFixedPt {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    ∃! ω : ℝ, 1 < ω ∧ ω < Real.exp 1 ∧ Real.log ω / ω = Real.log α := by
  have hlog_pos : 0 < Real.log α := Real.log_pos hα1
  have hlog_lt : Real.log α < Real.exp (-1) := by
    rw [etaThreshold_def] at hαη
    calc Real.log α < Real.log (Real.exp (Real.exp (-1))) := Real.log_lt_log (by linarith) hαη
      _ = Real.exp (-1) := Real.log_exp _
  have hcont : ContinuousOn (fun ω : ℝ ↦ Real.log ω / ω) (Set.Icc 1 (Real.exp 1)) := by
    intro ω hω
    have hω0 : ω ≠ 0 := by linarith [hω.1]
    exact ((Real.continuousAt_log hω0).div continuousAt_id hω0).continuousWithinAt
  have h1e : (1 : ℝ) ≤ Real.exp 1 := le_of_lt (by linarith [Real.exp_one_gt_two])
  have hivt := intermediate_value_Icc h1e hcont
  have hmem : Real.log α ∈ Set.Icc (Real.log 1 / 1) (Real.log (Real.exp 1) / Real.exp 1) := by
    rw [Real.log_one, zero_div, Real.log_exp, one_div, ← Real.exp_neg]
    exact ⟨hlog_pos.le, hlog_lt.le⟩
  obtain ⟨ω, hω_mem, hω_eq⟩ := hivt hmem
  dsimp only at hω_eq
  have hω_ne_one : ω ≠ 1 := by
    intro h1
    rw [h1, Real.log_one, zero_div] at hω_eq
    linarith
  have hω_ne_exp : ω ≠ Real.exp 1 := by
    intro he
    rw [he, Real.log_exp, one_div, ← Real.exp_neg] at hω_eq
    linarith
  have hω1 : 1 < ω := lt_of_le_of_ne hω_mem.1 hω_ne_one.symm
  have hωe : ω < Real.exp 1 := lt_of_le_of_ne hω_mem.2 hω_ne_exp
  refine ⟨ω, ⟨hω1, hωe, hω_eq⟩, fun ω' ⟨hω'1, hω'e, hω'eq⟩ ↦ ?_⟩
  exact strictMonoOn_log_div_self.injOn ⟨hω'1.le, hω'e.le⟩ ⟨hω1.le, hωe.le⟩
    (hω'eq.trans hω_eq.symm)

/-- The canonical attracting fixed point $\omega_\alpha \in (1, e)$ of $\xi \mapsto \alpha^\xi$
for $\alpha \in (1, \eta)$ (defaulting to `2` outside $(1, \eta)$). -/
noncomputable def tetFixedPt (α : ℝ) : ℝ :=
  if h : 1 < α ∧ α < etaThreshold then
    Classical.choose (existsUnique_tetFixedPt h.1 h.2).exists
  else 2

/-- Definitional unfolding of `tetFixedPt`. -/
theorem tetFixedPt_def (α : ℝ) :
    tetFixedPt α = if h : 1 < α ∧ α < etaThreshold then
      Classical.choose (existsUnique_tetFixedPt h.1 h.2).exists
    else 2 := by rfl

/-- For $\alpha \in (1, \eta)$, `1 < tetFixedPt α`. -/
theorem one_lt_tetFixedPt {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    1 < tetFixedPt α := by
  rw [tetFixedPt_def]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_tetFixedPt h.1 h.2).exists).1
  · exact absurd ⟨hα1, hαη⟩ h

/-- For $\alpha \in (1, \eta)$, `tetFixedPt α < Real.exp 1`. -/
theorem tetFixedPt_lt_exp_one {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    tetFixedPt α < Real.exp 1 := by
  rw [tetFixedPt_def]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_tetFixedPt h.1 h.2).exists).2.1
  · exact absurd ⟨hα1, hαη⟩ h

/-- For $\alpha \in (1, \eta)$, `Real.log (tetFixedPt α) / tetFixedPt α = Real.log α`. -/
theorem log_tetFixedPt_div_eq {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    Real.log (tetFixedPt α) / tetFixedPt α = Real.log α := by
  rw [tetFixedPt_def]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_tetFixedPt h.1 h.2).exists).2.2
  · exact absurd ⟨hα1, hαη⟩ h

/-- Uniqueness characterization of `tetFixedPt α` on $(1, e)$. -/
theorem tetFixedPt_eq_of_mem_Ioo {α ω : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    (hω1 : 1 < ω) (hωe : ω < Real.exp 1) (heq : Real.log ω / ω = Real.log α) :
    tetFixedPt α = ω := by
  have hspec := Classical.choose_spec (existsUnique_tetFixedPt hα1 hαη)
  have hω_uniq := hspec.2 ω ⟨hω1, hωe, heq⟩
  have hfix_uniq := hspec.2 (tetFixedPt α)
    ⟨one_lt_tetFixedPt hα1 hαη, tetFixedPt_lt_exp_one hα1 hαη,
      log_tetFixedPt_div_eq hα1 hαη⟩
  exact hfix_uniq.trans hω_uniq.symm

/-- `tetFixedPt α` is a fixed point of $\xi \mapsto \exp(\xi \ln \alpha)$. -/
theorem exp_tetFixedPt_mul_log {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    Real.exp (tetFixedPt α * Real.log α) = tetFixedPt α := by
  have hω_pos : 0 < tetFixedPt α := by linarith [one_lt_tetFixedPt hα1 hαη]
  rw [← log_tetFixedPt_div_eq hα1 hαη, mul_div_cancel₀ _ hω_pos.ne']
  exact Real.exp_log hω_pos

/-- For $\alpha = \sqrt{2}$, `tetFixedPt (Real.sqrt 2) = 2`. -/
theorem tetFixedPt_sqrt_two : tetFixedPt (Real.sqrt 2) = 2 := by
  have hα1 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hαη : Real.sqrt 2 < etaThreshold := by
    have hsqrt_lt : Real.sqrt 2 < 1.42 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have he1 : (0.367 : ℝ) < Real.exp (-1) := by linarith [Real.exp_neg_one_gt_d9]
    have hexp_ge : 1.42 < Real.exp (Real.exp (-1)) := by
      have hexp_mono := Real.exp_le_exp.mpr he1.le
      have hpoly : 1 + (0.367 : ℝ) + (0.367 : ℝ) ^ 2 / 2 < Real.exp (0.367 : ℝ) := by
        have h := Real.sum_le_exp_of_nonneg (x := (0.367 : ℝ)) (by norm_num) 4
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      linarith
    exact hsqrt_lt.trans (hexp_ge.trans_eq etaThreshold_def.symm)
  refine tetFixedPt_eq_of_mem_Ioo hα1 hαη (by norm_num) Real.exp_one_gt_two ?_
  rw [Real.log_sqrt (by norm_num)]

/-- The multiplier $\lambda_\alpha = \ln \omega_\alpha \in (0, 1)$ of the attracting fixed point
$\omega_\alpha$ for $\alpha \in (1, \eta)$. -/
noncomputable def tetMultiplier (α : ℝ) : ℝ :=
  Real.log (tetFixedPt α)

/-- Definitional unfolding of `tetMultiplier`. -/
theorem tetMultiplier_def (α : ℝ) :
    tetMultiplier α = Real.log (tetFixedPt α) := by rfl

/-- `0 < tetMultiplier α` for $\alpha \in (1, \eta)$. -/
theorem tetMultiplier_pos {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    0 < tetMultiplier α :=
  Real.log_pos (one_lt_tetFixedPt hα1 hαη)

/-- `tetMultiplier α < 1` for $\alpha \in (1, \eta)$. -/
theorem tetMultiplier_lt_one {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    tetMultiplier α < 1 := by
  rw [tetMultiplier_def, ← Real.log_exp 1]
  exact Real.log_lt_log (by linarith [one_lt_tetFixedPt hα1 hαη])
    (tetFixedPt_lt_exp_one hα1 hαη)

/-- `tetFixedPt α * Real.log α = tetMultiplier α` for $\alpha \in (1, \eta)$. -/
theorem tetFixedPt_mul_log_eq_tetMultiplier {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    tetFixedPt α * Real.log α = tetMultiplier α := by
  have hω_pos : 0 < tetFixedPt α := by linarith [one_lt_tetFixedPt hα1 hαη]
  rw [← log_tetFixedPt_div_eq hα1 hαη, mul_div_cancel₀ _ hω_pos.ne', tetMultiplier_def]

/-! ### 2. Ray differintegrals and Section 2 function spaces -/

/-- Ray parametrization $\gamma_\varphi(t) = t e^{i\varphi}$ for $t \in \mathbb{R}$. -/
noncomputable def rayPoint (φ : ℝ) (t : ℝ) : ℂ :=
  (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)

/-- Pointwise evaluation of `rayPoint`. -/
@[simp, grind =]
theorem rayPoint_apply (φ t : ℝ) :
    rayPoint φ t = (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by rfl

/-- The norm of `rayPoint φ t` equals `|t|`. -/
theorem norm_rayPoint (φ t : ℝ) : ‖rayPoint φ t‖ = |t| := by
  rw [rayPoint_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- For `t > 0` and `|φ| < θ`, `rayPoint φ t` lies in `openSector θ`. -/
theorem rayPoint_mem_openSector {θ φ t : ℝ} (ht : 0 < t) (hφ : |φ| < θ) :
    rayPoint φ t ∈ openSector θ := by
  have hunit : Complex.exp ((φ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hne : rayPoint φ t ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hunit
  refine ⟨hne, ?_⟩
  rcases le_or_gt θ Real.pi with hθpi | hpiθ
  · have hφ_mem : φ ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
      have h := abs_lt.mp (hφ.trans_le hθpi)
      exact ⟨h.1, by linarith [h.2]⟩
    rw [rayPoint_apply, Complex.arg_real_mul _ ht, Complex.arg_exp_mul_I,
      toIocMod_eq_self Real.two_pi_pos |>.mpr hφ_mem]
    exact hφ
  · exact (Complex.abs_arg_le_pi _).trans_lt hpiθ

/-- Ray Riemann–Liouville fractional integral
$\frac{d^{-z}}{dw^{-z}} f(w) = \frac{1}{\Gamma(z)} \int_0^\infty f(w - t c) (t c)^{z - 1} c\,dt$
along the ray $t \mapsto t c$ ($c \ne 0$). -/
noncomputable def rayIntegral (c z : ℂ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  (Complex.Gamma z)⁻¹ *
    ∫ t in Set.Ioi (0 : ℝ), f (w - (t : ℂ) * c) * ((t : ℂ) * c) ^ (z - 1) * c

/-- Definitional unfolding of `rayIntegral`. -/
theorem rayIntegral_def (c z : ℂ) (f : ℂ → ℂ) (w : ℂ) :
    rayIntegral c z f w = (Complex.Gamma z)⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), f (w - (t : ℂ) * c) * ((t : ℂ) * c) ^ (z - 1) * c := by rfl

/-- Ray fractional derivative $\frac{d^z}{dw^z} f(w) = \frac{d^{-(-z)}}{dw^{-(-z)}} f(w)$ along
$t \mapsto t c$. -/
noncomputable def rayDifferintegral (c z : ℂ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  rayIntegral c (-z) f w

/-- Definitional unfolding of `rayDifferintegral`. -/
theorem rayDifferintegral_def (c z : ℂ) (f : ℂ → ℂ) (w : ℂ) :
    rayDifferintegral c z f w = rayIntegral c (-z) f w := by rfl

/-- The repaired local series term in Euler's analytic continuation (`main.tex:155`), including
the missing factor `c ^ z` where `c = γ(1)`:
$c^z \sum_{n=0}^\infty \frac{f^{(n)}(w) (-c)^n}{n!(n+z)}$. -/
noncomputable def rayIntegralSplitSum (c z : ℂ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  c ^ z * ∑' n : ℕ, iteratedDeriv n f w * (-c) ^ n / ((n.factorial : ℂ) * ((n : ℂ) + z))

/-- Definitional unfolding of `rayIntegralSplitSum`. -/
theorem rayIntegralSplitSum_def (c z : ℂ) (f : ℂ → ℂ) (w : ℂ) :
    rayIntegralSplitSum c z f w =
      c ^ z *
        ∑' n : ℕ, iteratedDeriv n f w * (-c) ^ n / ((n.factorial : ℂ) * ((n : ℂ) + z)) := by
  rfl

/-- The literal local series term printed in `main.tex:155` omitting the factor `c ^ z`. -/
noncomputable def rayIntegralLiteralSum (c z : ℂ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, iteratedDeriv n f w * (-c) ^ n / ((n.factorial : ℂ) * ((n : ℂ) + z))

/-- Definitional unfolding of `rayIntegralLiteralSum`. -/
theorem rayIntegralLiteralSum_def (c z : ℂ) (f : ℂ → ℂ) (w : ℂ) :
    rayIntegralLiteralSum c z f w =
      ∑' n : ℕ, iteratedDeriv n f w * (-c) ^ n / ((n.factorial : ℂ) * ((n : ℂ) + z)) := by rfl

/-- The tail integral $\int_1^\infty f(w - t c)(t c)^{z - 1} c\,dt$ of `main.tex:155`. -/
noncomputable def rayIntegralTail (c z : ℂ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∫ t in Set.Ioi (1 : ℝ), f (w - (t : ℂ) * c) * ((t : ℂ) * c) ^ (z - 1) * c

/-- Definitional unfolding of `rayIntegralTail`. -/
theorem rayIntegralTail_def (c z : ℂ) (f : ℂ → ℂ) (w : ℂ) :
    rayIntegralTail c z f w =
      ∫ t in Set.Ioi (1 : ℝ), f (w - (t : ℂ) * c) * ((t : ℂ) * c) ^ (z - 1) * c := by rfl

/-- Literal membership in $\mathbb{S}_\theta$ (`main.tex:137-139`) along all rays in $S_\theta$:
$f$ is entire and $t \mapsto f(t e^{i\varphi})$ is integrable on $(0, \infty)$ for every
$|\varphi| < \theta$. -/
def LiteralInS (θ : ℝ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧
    ∀ φ : ℝ, |φ| < θ → MeasureTheory.IntegrableOn (fun t : ℝ ↦ f (rayPoint φ t)) (Set.Ioi 0)

/-- Characterization of `LiteralInS`. -/
@[simp, grind =]
theorem literalInS_iff {θ : ℝ} {f : ℂ → ℂ} :
    LiteralInS θ f ↔ Differentiable ℂ f ∧
      ∀ φ : ℝ, |φ| < θ →
        MeasureTheory.IntegrableOn (fun t : ℝ ↦ f (rayPoint φ t)) (Set.Ioi 0) :=
  by rfl

/-- Reflected ray integrability space $\mathbb{S}_\theta^{\mathrm{refl}}$ needed for
$f(w - y)$ in `main.tex:129, 149`: $f$ is entire and $t \mapsto f(-t e^{i\varphi})$ is
integrable on $(0, \infty)$ for every $|\varphi| < \theta$. -/
def ReflectedInS (θ : ℝ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧
    ∀ φ : ℝ, |φ| < θ → MeasureTheory.IntegrableOn (fun t : ℝ ↦ f (-rayPoint φ t)) (Set.Ioi 0)

/-- Characterization of `ReflectedInS`. -/
@[simp, grind =]
theorem reflectedInS_iff {θ : ℝ} {f : ℂ → ℂ} :
    ReflectedInS θ f ↔ Differentiable ℂ f ∧
      ∀ φ : ℝ, |φ| < θ →
        MeasureTheory.IntegrableOn (fun t : ℝ ↦ f (-rayPoint φ t)) (Set.Ioi 0) := by rfl

/-- Literal membership in $\mathbb{E}_\theta$ (`main.tex:251-256`):
$F$ is holomorphic on $\{\Re(z) > -1\}$, $\lim_{n\to\infty} |F(z+n)|^{1/n} = 0$, and for every
$\delta > 0$ there exists $C_\delta > 0$ with
$\|\Gamma(z) F(-z)\| \le C_\delta e^{\delta - \theta |\Im(z)|}$ on $\pi/2 \le |\arg(z)| < \pi$. -/
def LiteralInE (θ : ℝ) (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F {z : ℂ | -1 < z.re} ∧
    (∀ z : ℂ, -1 < z.re →
      Tendsto (fun n : ℕ ↦ ‖F (z + (n : ℂ))‖ ^ ((n : ℝ)⁻¹)) atTop (𝓝 0)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
      ∀ z : ℂ, Real.pi / 2 ≤ |z.arg| → |z.arg| < Real.pi →
        ‖Complex.Gamma z * F (-z)‖ ≤ C * Real.exp (δ - θ * |z.im|))

/-- Characterization of `LiteralInE`. -/
@[simp, grind =]
theorem literalInE_iff {θ : ℝ} {F : ℂ → ℂ} :
    LiteralInE θ F ↔ DifferentiableOn ℂ F {z : ℂ | -1 < z.re} ∧
      (∀ z : ℂ, -1 < z.re →
        Tendsto (fun n : ℕ ↦ ‖F (z + (n : ℂ))‖ ^ ((n : ℝ)⁻¹)) atTop (𝓝 0)) ∧
      (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
        ∀ z : ℂ, Real.pi / 2 ≤ |z.arg| → |z.arg| < Real.pi →
          ‖Complex.Gamma z * F (-z)‖ ≤ C * Real.exp (δ - θ * |z.im|)) := by rfl

/-- Parenthesized exponential variant of $\mathbb{E}_\theta$ (`e^{(\delta-\theta)|\Im(z)|}`). -/
def ParenInE (θ : ℝ) (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F {z : ℂ | -1 < z.re} ∧
    (∀ z : ℂ, -1 < z.re →
      Tendsto (fun n : ℕ ↦ ‖F (z + (n : ℂ))‖ ^ ((n : ℝ)⁻¹)) atTop (𝓝 0)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
      ∀ z : ℂ, Real.pi / 2 ≤ |z.arg| → |z.arg| < Real.pi →
        ‖Complex.Gamma z * F (-z)‖ ≤ C * Real.exp ((δ - θ) * |z.im|))

/-- Characterization of `ParenInE`. -/
@[simp, grind =]
theorem parenInE_iff {θ : ℝ} {F : ℂ → ℂ} :
    ParenInE θ F ↔ DifferentiableOn ℂ F {z : ℂ | -1 < z.re} ∧
      (∀ z : ℂ, -1 < z.re →
        Tendsto (fun n : ℕ ↦ ‖F (z + (n : ℂ))‖ ^ ((n : ℝ)⁻¹)) atTop (𝓝 0)) ∧
      (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
        ∀ z : ℂ, Real.pi / 2 ≤ |z.arg| → |z.arg| < Real.pi →
          ‖Complex.Gamma z * F (-z)‖ ≤ C * Real.exp ((δ - θ) * |z.im|)) := by rfl

/-! ### 3. Section 3–4 holomorphic dynamics and fractional iteration predicates -/

/-- A domain in $\mathbb{C}$: nonempty, open, and preconnected. -/
def IsDomain (G : Set ℂ) : Prop :=
  IsOpen G ∧ IsPreconnected G ∧ G.Nonempty

/-- Characterization of `IsDomain`. -/
@[simp, grind =]
theorem isDomain_iff {G : Set ℂ} :
    IsDomain G ↔ IsOpen G ∧ IsPreconnected G ∧ G.Nonempty := by rfl

/-- Standing hypotheses of `thmREPFRC` (`main.tex:431-432`): $\mathcal{G} \subseteq \mathbb{C}$ is
a domain, $\varphi : \mathcal{G} \to \mathcal{G}$ is holomorphic, $\xi_0 \in \mathcal{G}$ is a
fixed point with multiplier $0 < \varphi'(\xi_0) < 1$, and $\varphi'(\xi) \ne 0$ everywhere on
$\mathcal{G}$. -/
def AttractingHolomorphicMap (G : Set ℂ) (φ : ℂ → ℂ) (ξ₀ : ℂ) : Prop :=
  IsDomain G ∧ ξ₀ ∈ G ∧ DifferentiableOn ℂ φ G ∧ MapsTo φ G G ∧ φ ξ₀ = ξ₀ ∧
    0 < (deriv φ ξ₀).re ∧ (deriv φ ξ₀).re < 1 ∧ (deriv φ ξ₀).im = 0 ∧
    ∀ ξ ∈ G, deriv φ ξ ≠ 0

/-- Characterization of `AttractingHolomorphicMap`. -/
@[simp, grind =]
theorem attractingHolomorphicMap_iff {G : Set ℂ} {φ : ℂ → ℂ} {ξ₀ : ℂ} :
    AttractingHolomorphicMap G φ ξ₀ ↔
      IsDomain G ∧ ξ₀ ∈ G ∧ DifferentiableOn ℂ φ G ∧ MapsTo φ G G ∧ φ ξ₀ = ξ₀ ∧
        0 < (deriv φ ξ₀).re ∧ (deriv φ ξ₀).re < 1 ∧ (deriv φ ξ₀).im = 0 ∧
        ∀ ξ ∈ G, deriv φ ξ ≠ 0 := by rfl

/-- The basin of attraction $\mathcal{A} = \{\xi \in \mathcal{G} \mid \varphi^{[n]}(\xi) \to
\xi_0\}$ (`main.tex:397`). -/
def attractionBasin (G : Set ℂ) (φ : ℂ → ℂ) (ξ₀ : ℂ) : Set ℂ :=
  {ξ ∈ G | Tendsto (fun n : ℕ ↦ φ^[n] ξ) atTop (𝓝 ξ₀)}

/-- Definitional unfolding of `attractionBasin`. -/
theorem attractionBasin_def (G : Set ℂ) (φ : ℂ → ℂ) (ξ₀ : ℂ) :
    attractionBasin G φ ξ₀ = {ξ ∈ G | Tendsto (fun n : ℕ ↦ φ^[n] ξ) atTop (𝓝 ξ₀)} := by rfl

/-- Membership characterization for `attractionBasin`. -/
@[simp, grind =]
theorem mem_attractionBasin_iff {G : Set ℂ} {φ : ℂ → ℂ} {ξ₀ ξ : ℂ} :
    ξ ∈ attractionBasin G φ ξ₀ ↔ ξ ∈ G ∧ Tendsto (fun n : ℕ ↦ φ^[n] ξ) atTop (𝓝 ξ₀) := by rfl

/-- The immediate basin of attraction $\mathcal{A}_0$: the connected component of $\mathcal{A}$
containing $\xi_0$ (`main.tex:406`). -/
noncomputable def immediateBasin (G : Set ℂ) (φ : ℂ → ℂ) (ξ₀ : ℂ) : Set ℂ :=
  connectedComponentIn (attractionBasin G φ ξ₀) ξ₀

/-- Definitional unfolding of `immediateBasin`. -/
theorem immediateBasin_def (G : Set ℂ) (φ : ℂ → ℂ) (ξ₀ : ℂ) :
    immediateBasin G φ ξ₀ = connectedComponentIn (attractionBasin G φ ξ₀) ξ₀ := by rfl

/-- A global holomorphic fractional iteration $\Phi : \mathbb{C}_{\Re(z) > 0} \times U \to U$
satisfying the semigroup law and $\Phi(1, \xi) = \varphi(\xi)$. -/
def IsGlobalFractionalIteration (U : Set ℂ) (φ : ℂ → ℂ) (Φ : ℂ → ℂ → ℂ) : Prop :=
  (∀ ξ ∈ U, DifferentiableOn ℂ (fun z ↦ Φ z ξ) rightHalfPlane) ∧
    (∀ z ∈ rightHalfPlane, DifferentiableOn ℂ (fun ξ ↦ Φ z ξ) U) ∧
    (∀ z ∈ rightHalfPlane, ∀ ξ ∈ U, Φ z ξ ∈ U) ∧
    (∀ ξ ∈ U, Φ 1 ξ = φ ξ) ∧
    (∀ z₁ ∈ rightHalfPlane, ∀ z₂ ∈ rightHalfPlane, ∀ ξ ∈ U,
      Φ (z₁ + z₂) ξ = Φ z₁ (Φ z₂ ξ))

/-- Characterization of `IsGlobalFractionalIteration`. -/
@[simp, grind =]
theorem isGlobalFractionalIteration_iff {U : Set ℂ} {φ : ℂ → ℂ} {Φ : ℂ → ℂ → ℂ} :
    IsGlobalFractionalIteration U φ Φ ↔
      (∀ ξ ∈ U, DifferentiableOn ℂ (fun z ↦ Φ z ξ) rightHalfPlane) ∧
        (∀ z ∈ rightHalfPlane, DifferentiableOn ℂ (fun ξ ↦ Φ z ξ) U) ∧
        (∀ z ∈ rightHalfPlane, ∀ ξ ∈ U, Φ z ξ ∈ U) ∧
        (∀ ξ ∈ U, Φ 1 ξ = φ ξ) ∧
        (∀ z₁ ∈ rightHalfPlane, ∀ z₂ ∈ rightHalfPlane, ∀ ξ ∈ U,
          Φ (z₁ + z₂) ξ = Φ z₁ (Φ z₂ ξ)) := by rfl

/-- The exponential generating function $\vartheta(w, \xi) = \sum_{n=0}^\infty \varphi^{[n+1]}(\xi)
\frac{w^n}{n!}$ of `main.tex:377, 446`. -/
noncomputable def thetaSeries (φ : ℂ → ℂ) (ξ w : ℂ) : ℂ :=
  ∑' n : ℕ, φ^[n + 1] ξ * w ^ n / (n.factorial : ℂ)

/-- Definitional unfolding of `thetaSeries`. -/
theorem thetaSeries_def (φ : ℂ → ℂ) (ξ w : ℂ) :
    thetaSeries φ ξ w = ∑' n : ℕ, φ^[n + 1] ξ * w ^ n / (n.factorial : ℂ) := by rfl

/-! ### 4. Section 5 hyper-operator chain specifications (`ALGBND`) -/

/-- Literal specification of the Bounded Analytic Hyper-operator Algorithm (`ALGBND`,
`main.tex:647-669`) for all $n \ge 0$ with $F_0(z) = \alpha z$ and $F_1(z) = \alpha^z$. -/
def IsHyperOpChain (α : ℝ) (F : ℕ → ℂ → ℂ) : Prop :=
  F 0 = (fun z ↦ (α : ℂ) * z) ∧
    F 1 = (fun z ↦ Complex.exp (z * (Real.log α : ℂ))) ∧
    (∀ n : ℕ, DifferentiableOn ℂ (F n) rightHalfPlane ∧
      MapsTo (F n) rightHalfPlane rightHalfPlane) ∧
    (∀ n : ℕ, (∀ x : ℝ, 0 < x → (F n x).im = 0 ∧ 1 < (F n x).re ∧
      (F n x).re < Real.exp 1) ∧
      MonotoneOn (fun x : ℝ ↦ (F n x).re) (Set.Ioi 0)) ∧
    (∀ n : ℕ, ∃ P : ℝ, P ≠ 0 ∧
      ∀ z ∈ rightHalfPlane, F n (z + (P : ℂ) * Complex.I) = F n z) ∧
    (∀ n : ℕ, ∀ z ∈ rightHalfPlane, deriv (F n) z ≠ 0) ∧
    (∀ n : ℕ, 1 ≤ n →
      (∀ z ∈ rightHalfPlane, F (n - 1) (F n z) = F n (z + 1)) ∧ F n 1 = (α : ℂ))

/-- Characterization of `IsHyperOpChain`. -/
@[simp, grind =]
theorem isHyperOpChain_iff {α : ℝ} {F : ℕ → ℂ → ℂ} :
    IsHyperOpChain α F ↔
      F 0 = (fun z ↦ (α : ℂ) * z) ∧
        F 1 = (fun z ↦ Complex.exp (z * (Real.log α : ℂ))) ∧
        (∀ n : ℕ, DifferentiableOn ℂ (F n) rightHalfPlane ∧
          MapsTo (F n) rightHalfPlane rightHalfPlane) ∧
        (∀ n : ℕ, (∀ x : ℝ, 0 < x → (F n x).im = 0 ∧ 1 < (F n x).re ∧
          (F n x).re < Real.exp 1) ∧
          MonotoneOn (fun x : ℝ ↦ (F n x).re) (Set.Ioi 0)) ∧
        (∀ n : ℕ, ∃ P : ℝ, P ≠ 0 ∧
          ∀ z ∈ rightHalfPlane, F n (z + (P : ℂ) * Complex.I) = F n z) ∧
        (∀ n : ℕ, ∀ z ∈ rightHalfPlane, deriv (F n) z ≠ 0) ∧
        (∀ n : ℕ, 1 ≤ n →
          (∀ z ∈ rightHalfPlane, F (n - 1) (F n z) = F n (z + 1)) ∧ F n 1 = (α : ℂ)) := by rfl

/-- Weakened tail specification of `ALGBND` (`main.tex:662-668`) requiring items (1), (2),
pure-imaginary periodicity from (3), and (5) solely for $n \ge 2$, starting from
$F_1(z) = \alpha^z$ (and omitting item (4) and strip injectivity). -/
def IsHyperOpTailChain (α : ℝ) (F : ℕ → ℂ → ℂ) : Prop :=
  F 1 = (fun z ↦ Complex.exp (z * (Real.log α : ℂ))) ∧
    (∀ n : ℕ, 2 ≤ n → DifferentiableOn ℂ (F n) rightHalfPlane ∧
      MapsTo (F n) rightHalfPlane rightHalfPlane) ∧
    (∀ n : ℕ, 2 ≤ n → (∀ x : ℝ, 0 < x → (F n x).im = 0 ∧ 1 < (F n x).re ∧
      (F n x).re < Real.exp 1) ∧
      MonotoneOn (fun x : ℝ ↦ (F n x).re) (Set.Ioi 0)) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ P : ℝ, P ≠ 0 ∧
      ∀ z ∈ rightHalfPlane, F n (z + (P : ℂ) * Complex.I) = F n z) ∧
    (∀ n : ℕ, 2 ≤ n →
      (∀ z ∈ rightHalfPlane, F (n - 1) (F n z) = F n (z + 1)) ∧ F n 1 = (α : ℂ))

/-- Characterization of `IsHyperOpTailChain`. -/
@[simp, grind =]
theorem isHyperOpTailChain_iff {α : ℝ} {F : ℕ → ℂ → ℂ} :
    IsHyperOpTailChain α F ↔
      F 1 = (fun z ↦ Complex.exp (z * (Real.log α : ℂ))) ∧
        (∀ n : ℕ, 2 ≤ n → DifferentiableOn ℂ (F n) rightHalfPlane ∧
          MapsTo (F n) rightHalfPlane rightHalfPlane) ∧
        (∀ n : ℕ, 2 ≤ n → (∀ x : ℝ, 0 < x → (F n x).im = 0 ∧ 1 < (F n x).re ∧
          (F n x).re < Real.exp 1) ∧
          MonotoneOn (fun x : ℝ ↦ (F n x).re) (Set.Ioi 0)) ∧
        (∀ n : ℕ, 2 ≤ n → ∃ P : ℝ, P ≠ 0 ∧
          ∀ z ∈ rightHalfPlane, F n (z + (P : ℂ) * Complex.I) = F n z) ∧
        (∀ n : ℕ, 2 ≤ n →
          (∀ z ∈ rightHalfPlane, F (n - 1) (F n z) = F n (z + 1)) ∧ F n 1 = (α : ℂ)) := by rfl

/-- Any literal hyper-operator chain `IsHyperOpChain` satisfies the weakened tail specification
`IsHyperOpTailChain`. -/
theorem IsHyperOpChain.toTailChain {α : ℝ} {F : ℕ → ℂ → ℂ} (h : IsHyperOpChain α F) :
    IsHyperOpTailChain α F := by
  rcases isHyperOpChain_iff.mp h with ⟨_, h1, h12, h2, h3, _, h5⟩
  exact ⟨h1, fun n hn ↦ h12 n, fun n hn ↦ h2 n, fun n hn ↦ h3 n,
    fun n hn ↦ h5 n (by omega)⟩

end Papers.arxiv_2106_03935
