module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakytzhan Kurmanbek, Yogi Erlangga, Yerlan
   Amanbek, "Inverse properties of a class of pentadiagonal matrices related to higher order
   difference operators", arXiv:2104.02280 (v1), https://arxiv.org/abs/2104.02280. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02280.Defs
import PaperLib.Analysis.ODE.ClampedBeamBVP.Operators
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Nonlinear Fourth-Order Beam BVP

Formalizes the continuous fourth-order nonlinear beam boundary value problem
$\phi^{(4)}(x) = K e^{-\phi(x)}$ on $(0, 1)$ under clamped-free and clamped-clamped boundary
conditions, including the non-solution of $\phi \equiv 0$ for $K > 0$, equivalence with the
mixed second-order system, qualitative monotonicity/convexity/positivity deductions, and
unconditional existence witnesses for $K = 1$ using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2104_02280

open Set Filter Topology
open scoped NNReal

/-! ### Trivial zero function and non-solution for $K > 0$ -/

private theorem iteratedDeriv_zero_eq_zero (n : ℕ) (x : ℝ) :
    iteratedDeriv n (0 : ℝ → ℝ) x = 0 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have h0 : iteratedDeriv n (0 : ℝ → ℝ) = fun _ ↦ 0 := funext ih
    rw [h0, deriv_const]

/-- The identically zero function satisfies clamped-free boundary conditions. -/
theorem isClampedFreeBeamBC_zero : IsClampedFreeBeamBC 0 := by
  rw [isClampedFreeBeamBC_iff]
  refine ⟨rfl, ?_, iteratedDeriv_zero_eq_zero 2 1, iteratedDeriv_zero_eq_zero 3 1⟩
  change deriv (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0
  exact deriv_const 0 0

/-- The identically zero function satisfies clamped-clamped boundary conditions. -/
theorem isClampedClampedBeamBC_zero : IsClampedClampedBeamBC 0 := by
  rw [isClampedClampedBeamBC_iff]
  refine ⟨rfl, ?_, rfl, ?_⟩
  · change deriv (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0
    exact deriv_const 0 0
  · change deriv (fun _ : ℝ ↦ (0 : ℝ)) 1 = 0
    exact deriv_const 1 0

/-- The identically zero function solves the beam equation when $K = 0$. -/
theorem isBeamEquationSolution_zero_zero : IsBeamEquationSolution 0 0 := by
  rw [isBeamEquationSolution_iff]
  refine ⟨contDiff_const, fun x _ ↦ ?_⟩
  rw [iteratedDeriv_zero_eq_zero 4 x, zero_mul]

/-- For $K > 0$, the identically zero function is not a solution of the beam equation. -/
theorem not_isBeamEquationSolution_zero {K : ℝ} (hK : 0 < K) :
    ¬ IsBeamEquationSolution K 0 := by
  rw [isBeamEquationSolution_iff]
  intro hsol
  have h := hsol.2 (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [iteratedDeriv_zero_eq_zero 4] at h
  simp only [Pi.zero_apply, neg_zero, Real.exp_zero, mul_one] at h
  linarith

/-! ### Equivalence with the mixed second-order clamped-free system -/

private theorem contDiff_deriv_of_succ {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f) : ContDiff ℝ (n : WithTop ℕ∞) (deriv f) := by
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at hf
  exact hf.2.2

private theorem contDiff_iteratedDeriv_two_of_four {φ : ℝ → ℝ} (hC4 : ContDiff ℝ 4 φ) :
    ContDiff ℝ 2 (iteratedDeriv 2 φ) := by
  have h3 : ContDiff ℝ ((3 : ℕ) : WithTop ℕ∞) (deriv φ) :=
    contDiff_deriv_of_succ (n := 3) hC4
  have h2 : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) (deriv (deriv φ)) :=
    contDiff_deriv_of_succ (n := 2) h3
  have heq : iteratedDeriv 2 φ = deriv (deriv φ) := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  simpa [heq] using h2

private theorem iteratedDeriv_four_eq_two_two (φ : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 4 φ x = iteratedDeriv 2 (iteratedDeriv 2 φ) x := by
  have h2 : ∀ g : ℝ → ℝ, iteratedDeriv 2 g = deriv (deriv g) := fun g ↦ by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [show (4 : ℕ) = 3 + 1 by rfl, iteratedDeriv_succ (n := 3),
    show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ (n := 2), h2, h2]

/-- A $C^4$ clamped-free beam solution yields a solution of the mixed second-order system with
$\omega = \phi''$. -/
theorem IsBeamEquationSolution.isMixedClampedFreeBeamSystem {K : ℝ} {φ : ℝ → ℝ}
    (hsol : IsBeamEquationSolution K φ) (hbc : IsClampedFreeBeamBC φ) :
    IsMixedClampedFreeBeamSystem K φ (iteratedDeriv 2 φ) := by
  rw [isBeamEquationSolution_iff] at hsol
  rw [isClampedFreeBeamBC_iff] at hbc
  rw [isMixedClampedFreeBeamSystem_iff]
  refine ⟨hsol.1.of_le (by norm_num), contDiff_iteratedDeriv_two_of_four hsol.1, ?_,
    hbc.2.2.1, ?_, fun _ _ ↦ rfl, hbc.1, hbc.2.1⟩
  · intro x hx
    rw [← iteratedDeriv_four_eq_two_two]
    exact hsol.2 x hx
  · rw [← iteratedDeriv_succ (n := 2)]
    exact hbc.2.2.2

/-- A $C^4$ function $\phi$ satisfying the mixed clamped-free system with some $\omega$ is a
fourth-order clamped-free beam solution. -/
theorem IsMixedClampedFreeBeamSystem.isBeamEquationSolution_and_bc {K : ℝ} {φ ω : ℝ → ℝ}
    (hC4 : ContDiff ℝ 4 φ) (hmix : IsMixedClampedFreeBeamSystem K φ ω) :
    IsBeamEquationSolution K φ ∧ IsClampedFreeBeamBC φ := by
  rw [isMixedClampedFreeBeamSystem_iff] at hmix
  rcases hmix with ⟨_, hω2, hωode, hω1, hω'1, hφ2eq, hφ0, hφ'0⟩
  have hsol : IsBeamEquationSolution K φ := by
    rw [isBeamEquationSolution_iff]
    refine ⟨hC4, fun x hx ↦ ?_⟩
    have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
    have heq : iteratedDeriv 2 φ =ᶠ[𝓝 x] ω := by
      filter_upwards [hnhds] with y hy
      exact hφ2eq y ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    have h2 : iteratedDeriv 2 (iteratedDeriv 2 φ) x = iteratedDeriv 2 ω x :=
      heq.iteratedDeriv_eq 2
    rw [iteratedDeriv_four_eq_two_two, h2]
    exact hωode x hx
  have hbc : IsClampedFreeBeamBC φ := by
    rw [isClampedFreeBeamBC_iff]
    refine ⟨hφ0, hφ'0, ?_, ?_⟩
    · rw [hφ2eq 1 ⟨by norm_num, le_rfl⟩, hω1]
    · have huniq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 1 :=
        uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 1 ⟨by norm_num, le_rfl⟩
      have hφ2C1 : ContDiff ℝ 1 (iteratedDeriv 2 φ) :=
        (contDiff_iteratedDeriv_two_of_four hC4).of_le (by norm_num)
      have hd1 : HasDerivAt (iteratedDeriv 2 φ) (deriv (iteratedDeriv 2 φ) 1) 1 :=
        (hφ2C1.differentiable (by norm_num) 1).hasDerivAt
      have hd2 : HasDerivAt ω (deriv ω 1) 1 :=
        (hω2.differentiable (by norm_num) 1).hasDerivAt
      have hdw : derivWithin (iteratedDeriv 2 φ) (Icc 0 1) 1 = derivWithin ω (Icc 0 1) 1 :=
        derivWithin_congr hφ2eq (hφ2eq 1 ⟨by norm_num, le_rfl⟩)
      rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ (n := 2),
        ← hd1.hasDerivWithinAt.derivWithin huniq, hdw,
        hd2.hasDerivWithinAt.derivWithin huniq, hω'1]
  exact ⟨hsol, hbc⟩

/-! ### Qualitative properties via the mixed formulation -/

/-- In the mixed clamped-free system with $K > 0$, $\omega'$ is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_deriv_of_mixedClampedFree {K : ℝ} {φ ω : ℝ → ℝ} (hK : 0 < K)
    (hmix : IsMixedClampedFreeBeamSystem K φ ω) :
    StrictMonoOn (deriv ω) (Icc 0 1) := by
  rw [isMixedClampedFreeBeamSystem_iff] at hmix
  rcases hmix with ⟨_, hω2, hωode, _, _, _, _, _⟩
  have hω'C1 : ContDiff ℝ 1 (deriv ω) := contDiff_deriv_of_succ (n := 1) hω2
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hω'C1.continuous.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  have h2 : deriv (deriv ω) x = iteratedDeriv 2 ω x := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2, hωode x hx]
  positivity

/-- In the mixed clamped-free system with $K > 0$, $\omega'(x) < 0$ on $[0, 1)$. -/
theorem deriv_neg_of_mixedClampedFree {K : ℝ} {φ ω : ℝ → ℝ} (hK : 0 < K)
    (hmix : IsMixedClampedFreeBeamSystem K φ ω) {x : ℝ} (hx : x ∈ Ico 0 1) :
    deriv ω x < 0 := by
  have hmono := strictMonoOn_deriv_of_mixedClampedFree hK hmix
  rw [isMixedClampedFreeBeamSystem_iff] at hmix
  have hlt := hmono ⟨hx.1, le_of_lt hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2
  rwa [hmix.2.2.2.2.1] at hlt

/-- In the mixed clamped-free system with $K > 0$, $\omega$ is strictly decreasing on $[0, 1]$. -/
theorem strictAntiOn_of_mixedClampedFree {K : ℝ} {φ ω : ℝ → ℝ} (hK : 0 < K)
    (hmix : IsMixedClampedFreeBeamSystem K φ ω) :
    StrictAntiOn ω (Icc 0 1) := by
  have hωC : Continuous ω := ((isMixedClampedFreeBeamSystem_iff K φ ω).mp hmix).2.1.continuous
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hωC.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  exact deriv_neg_of_mixedClampedFree hK hmix ⟨le_of_lt hx.1, hx.2⟩

/-- In the mixed clamped-free system with $K > 0$, $\omega(x) > 0$ on $[0, 1)$. -/
theorem pos_omega_of_mixedClampedFree {K : ℝ} {φ ω : ℝ → ℝ} (hK : 0 < K)
    (hmix : IsMixedClampedFreeBeamSystem K φ ω) {x : ℝ} (hx : x ∈ Ico 0 1) :
    0 < ω x := by
  have hanti := strictAntiOn_of_mixedClampedFree hK hmix
  rw [isMixedClampedFreeBeamSystem_iff] at hmix
  have hlt := hanti ⟨hx.1, le_of_lt hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2
  rwa [hmix.2.2.2.1] at hlt

/-- In the mixed clamped-free system with $K > 0$, $\phi$ is strictly convex on $[0, 1]$. -/
theorem strictConvexOn_of_mixedClampedFree {K : ℝ} {φ ω : ℝ → ℝ} (hK : 0 < K)
    (hmix : IsMixedClampedFreeBeamSystem K φ ω) :
    StrictConvexOn ℝ (Icc 0 1) φ := by
  have hmix' := (isMixedClampedFreeBeamSystem_iff K φ ω).mp hmix
  refine strictConvexOn_of_deriv2_pos (convex_Icc 0 1) hmix'.1.continuous.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  change 0 < deriv (deriv φ) x
  have h2 : deriv (deriv φ) x = iteratedDeriv 2 φ x := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2, hmix'.2.2.2.2.2.1 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩]
  exact pos_omega_of_mixedClampedFree hK hmix ⟨le_of_lt hx.1, hx.2⟩

/-- In the mixed clamped-free system with $K > 0$, $\phi$ is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_phi_of_mixedClampedFree {K : ℝ} {φ ω : ℝ → ℝ} (hK : 0 < K)
    (hmix : IsMixedClampedFreeBeamSystem K φ ω) :
    StrictMonoOn φ (Icc 0 1) := by
  have hmix' := (isMixedClampedFreeBeamSystem_iff K φ ω).mp hmix
  have hφ'C1 : ContDiff ℝ 1 (deriv φ) := contDiff_deriv_of_succ (n := 1) hmix'.1
  have hmono' : StrictMonoOn (deriv φ) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hφ'C1.continuous.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    have h2 : deriv (deriv φ) x = iteratedDeriv 2 φ x := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2, hmix'.2.2.2.2.2.1 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩]
    exact pos_omega_of_mixedClampedFree hK hmix ⟨le_of_lt hx.1, hx.2⟩
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hmix'.1.continuous.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  have hlt := hmono' ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hx.1, le_of_lt hx.2⟩ hx.1
  rwa [hmix'.2.2.2.2.2.2.2] at hlt

/-- In the mixed clamped-free system with $K > 0$, $\phi(x) > 0$ on $(0, 1]$. -/
theorem pos_phi_of_mixedClampedFree {K : ℝ} {φ ω : ℝ → ℝ} (hK : 0 < K)
    (hmix : IsMixedClampedFreeBeamSystem K φ ω) {x : ℝ} (hx : x ∈ Ioc 0 1) :
    0 < φ x := by
  have hmono := strictMonoOn_phi_of_mixedClampedFree hK hmix
  rw [isMixedClampedFreeBeamSystem_iff] at hmix
  have hlt := hmono ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hx.1, hx.2⟩ hx.1
  rwa [hmix.2.2.2.2.2.2.1] at hlt

/-- In the mixed clamped-free system with $K > 0$, $\phi(x) \ge 0$ on $[0, 1]$. -/
theorem nonneg_phi_of_mixedClampedFree {K : ℝ} {φ ω : ℝ → ℝ} (hK : 0 < K)
    (hmix : IsMixedClampedFreeBeamSystem K φ ω) {x : ℝ} (hx : x ∈ Icc 0 1) :
    0 ≤ φ x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [((isMixedClampedFreeBeamSystem_iff K φ ω).mp hmix).2.2.2.2.2.2.1]
  · exact le_of_lt (pos_phi_of_mixedClampedFree hK hmix ⟨hx0, hx.2⟩)

/-! ### Qualitative properties of fourth-order clamped-free solutions -/

/-- For a clamped-free beam solution with $K > 0$, $\phi'''$ is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_iteratedDeriv_three_of_clampedFree {K : ℝ} {φ : ℝ → ℝ} (hK : 0 < K)
    (hsol : IsBeamEquationSolution K φ) (hbc : IsClampedFreeBeamBC φ) :
    StrictMonoOn (iteratedDeriv 3 φ) (Icc 0 1) := by
  have h := strictMonoOn_deriv_of_mixedClampedFree hK (hsol.isMixedClampedFreeBeamSystem hbc)
  rwa [← iteratedDeriv_succ] at h

/-- For a clamped-free beam solution with $K > 0$, $\phi'''(x) < 0$ on $[0, 1)$. -/
theorem iteratedDeriv_three_neg_of_clampedFree {K : ℝ} {φ : ℝ → ℝ} (hK : 0 < K)
    (hsol : IsBeamEquationSolution K φ) (hbc : IsClampedFreeBeamBC φ)
    {x : ℝ} (hx : x ∈ Ico 0 1) : iteratedDeriv 3 φ x < 0 := by
  have h := deriv_neg_of_mixedClampedFree hK (hsol.isMixedClampedFreeBeamSystem hbc) hx
  rwa [← iteratedDeriv_succ] at h

/-- For a clamped-free beam solution with $K > 0$, $\phi''$ is strictly decreasing on $[0, 1]$. -/
theorem strictAntiOn_iteratedDeriv_two_of_clampedFree {K : ℝ} {φ : ℝ → ℝ} (hK : 0 < K)
    (hsol : IsBeamEquationSolution K φ) (hbc : IsClampedFreeBeamBC φ) :
    StrictAntiOn (iteratedDeriv 2 φ) (Icc 0 1) :=
  strictAntiOn_of_mixedClampedFree hK (hsol.isMixedClampedFreeBeamSystem hbc)

/-- For a clamped-free beam solution with $K > 0$, $\phi''(x) > 0$ on $[0, 1)$. -/
theorem iteratedDeriv_two_pos_of_clampedFree {K : ℝ} {φ : ℝ → ℝ} (hK : 0 < K)
    (hsol : IsBeamEquationSolution K φ) (hbc : IsClampedFreeBeamBC φ)
    {x : ℝ} (hx : x ∈ Ico 0 1) : 0 < iteratedDeriv 2 φ x :=
  pos_omega_of_mixedClampedFree hK (hsol.isMixedClampedFreeBeamSystem hbc) hx

/-- For a clamped-free beam solution with $K > 0$, $\phi$ is strictly convex on $[0, 1]$. -/
theorem strictConvexOn_of_clampedFree {K : ℝ} {φ : ℝ → ℝ} (hK : 0 < K)
    (hsol : IsBeamEquationSolution K φ) (hbc : IsClampedFreeBeamBC φ) :
    StrictConvexOn ℝ (Icc 0 1) φ :=
  strictConvexOn_of_mixedClampedFree hK (hsol.isMixedClampedFreeBeamSystem hbc)

/-- For a clamped-free beam solution with $K > 0$, $\phi'$ is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_deriv_of_clampedFree {K : ℝ} {φ : ℝ → ℝ} (hK : 0 < K)
    (hsol : IsBeamEquationSolution K φ) (hbc : IsClampedFreeBeamBC φ) :
    StrictMonoOn (deriv φ) (Icc 0 1) := by
  have hC2 : ContDiff ℝ 2 φ := ((isBeamEquationSolution_iff K φ).mp hsol).1.of_le (by norm_num)
  have hφ'C1 : ContDiff ℝ 1 (deriv φ) := contDiff_deriv_of_succ (n := 1) hC2
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hφ'C1.continuous.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  have h2 : deriv (deriv φ) x = iteratedDeriv 2 φ x := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2]
  exact iteratedDeriv_two_pos_of_clampedFree hK hsol hbc ⟨le_of_lt hx.1, hx.2⟩

/-- For a clamped-free beam solution with $K > 0$, $\phi'(x) > 0$ on $(0, 1]$. -/
theorem deriv_pos_of_clampedFree {K : ℝ} {φ : ℝ → ℝ} (hK : 0 < K)
    (hsol : IsBeamEquationSolution K φ) (hbc : IsClampedFreeBeamBC φ)
    {x : ℝ} (hx : x ∈ Ioc 0 1) : 0 < deriv φ x := by
  have hmono := strictMonoOn_deriv_of_clampedFree hK hsol hbc
  have hlt := hmono ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hx.1, hx.2⟩ hx.1
  rwa [((isClampedFreeBeamBC_iff φ).mp hbc).2.1] at hlt

/-- For a clamped-free beam solution with $K > 0$, $\phi$ is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_of_clampedFree {K : ℝ} {φ : ℝ → ℝ} (hK : 0 < K)
    (hsol : IsBeamEquationSolution K φ) (hbc : IsClampedFreeBeamBC φ) :
    StrictMonoOn φ (Icc 0 1) :=
  strictMonoOn_phi_of_mixedClampedFree hK (hsol.isMixedClampedFreeBeamSystem hbc)

/-- For a clamped-free beam solution with $K > 0$, $\phi(x) > 0$ on $(0, 1]$. -/
theorem pos_of_clampedFree {K : ℝ} {φ : ℝ → ℝ} (hK : 0 < K)
    (hsol : IsBeamEquationSolution K φ) (hbc : IsClampedFreeBeamBC φ)
    {x : ℝ} (hx : x ∈ Ioc 0 1) : 0 < φ x :=
  pos_phi_of_mixedClampedFree hK (hsol.isMixedClampedFreeBeamSystem hbc) hx

/-- For a clamped-free beam solution with $K > 0$, $\phi(x) \ge 0$ on $[0, 1]$. -/
theorem nonneg_of_clampedFree {K : ℝ} {φ : ℝ → ℝ} (hK : 0 < K)
    (hsol : IsBeamEquationSolution K φ) (hbc : IsClampedFreeBeamBC φ)
    {x : ℝ} (hx : x ∈ Icc 0 1) : 0 ≤ φ x :=
  nonneg_phi_of_mixedClampedFree hK (hsol.isMixedClampedFreeBeamSystem hbc) hx

/-! ### Existence witnesses for $K = 1$ -/

private noncomputable def clamp01 (x : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 x), le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

private theorem continuous_clamp01 : Continuous clamp01 :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private theorem clamp01_eq_self {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    clamp01 x = ⟨x, hx⟩ := by
  ext
  simp [clamp01, min_eq_right hx.2, max_eq_right hx.1]

private noncomputable def rhsOfC (u : C(Icc (0 : ℝ) 1, ℝ)) (x : ℝ) : ℝ :=
  Real.exp (-max 0 (u (clamp01 x)))

private theorem continuous_rhsOfC (u : C(Icc (0 : ℝ) 1, ℝ)) : Continuous (rhsOfC u) :=
  Real.continuous_exp.comp
    (continuous_const.max (u.continuous.comp continuous_clamp01)).neg

private theorem abs_exp_neg_max_sub_le (a b : ℝ) :
    |Real.exp (-max 0 a) - Real.exp (-max 0 b)| ≤ |a - b| := by
  have hstep : ∀ x y : ℝ, 0 ≤ x → x ≤ y → |Real.exp (-x) - Real.exp (-y)| ≤ y - x := by
    intro x y hx hxy
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
    have h1 : 1 - (y - x) ≤ Real.exp (-(y - x)) := by linarith [Real.add_one_le_exp (-(y - x))]
    have h2 : Real.exp (-x) ≤ 1 := by simpa using Real.exp_le_exp.mpr (show -x ≤ 0 by linarith)
    have h3 : Real.exp (-x) - Real.exp (-y) = Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
    have h4 : Real.exp (-(y - x)) ≤ 1 := by
      simpa using Real.exp_le_exp.mpr (show -(y - x) ≤ 0 by linarith)
    rw [h3]; nlinarith [Real.exp_pos (-x)]
  have hmax : |max 0 a - max 0 b| ≤ |a - b| := by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  rcases le_total (max 0 a) (max 0 b) with h | h
  · calc |Real.exp (-max 0 a) - Real.exp (-max 0 b)|
        ≤ max 0 b - max 0 a := hstep _ _ (le_max_left 0 a) h
      _ = |max 0 a - max 0 b| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      _ ≤ |a - b| := hmax
  · rw [abs_sub_comm]
    calc |Real.exp (-max 0 b) - Real.exp (-max 0 a)|
        ≤ max 0 a - max 0 b := hstep _ _ (le_max_left 0 b) h
      _ = |max 0 a - max 0 b| := by rw [abs_of_nonneg (sub_nonneg.mpr h)]
      _ ≤ |a - b| := hmax

private theorem abs_rhsOfC_sub_le (u₁ u₂ : C(Icc (0 : ℝ) 1, ℝ)) (t : ℝ) :
    |rhsOfC u₁ t - rhsOfC u₂ t| ≤ dist u₁ u₂ :=
  (abs_exp_neg_max_sub_le _ _).trans <| by
    rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist (clamp01 t)

private noncomputable def intFrom (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in a..x, f t

private theorem hasDerivAt_intFrom {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (intFrom a f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a x)
    (hf.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 x)) hf.continuousAt

private theorem continuous_intFrom {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) :
    Continuous (intFrom a f) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_intFrom hf a x).continuousAt

private theorem deriv_intFrom {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) :
    deriv (intFrom a f) = f :=
  funext fun x ↦ (hasDerivAt_intFrom hf a x).deriv

private theorem contDiff_intFrom_succ {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f) (a : ℝ) :
    ContDiff ℝ (n + 1 : ℕ) (intFrom a f) := by
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_intFrom hf.continuous a x).differentiableAt, by simp, ?_⟩
  rw [deriv_intFrom hf.continuous a]; exact hf

private theorem contDiff_four_iteratedIntFrom {f : ℝ → ℝ} (hf : Continuous f)
    (a₀ a₁ a₂ a₃ : ℝ) :
    ContDiff ℝ 4 (intFrom a₀ (intFrom a₁ (intFrom a₂ (intFrom a₃ f)))) :=
  contDiff_intFrom_succ (n := 3)
    (contDiff_intFrom_succ (n := 2)
      (contDiff_intFrom_succ (n := 1)
        (contDiff_intFrom_succ (n := 0) (contDiff_zero.mpr hf) a₃) a₂) a₁) a₀

private theorem iteratedDeriv_four_iteratedIntFrom {f : ℝ → ℝ} (hf : Continuous f)
    (a₀ a₁ a₂ a₃ : ℝ) :
    iteratedDeriv 4 (intFrom a₀ (intFrom a₁ (intFrom a₂ (intFrom a₃ f)))) = f := by
  have hc3 := continuous_intFrom hf a₃
  have hc2 := continuous_intFrom hc3 a₂
  have hc1 := continuous_intFrom hc2 a₁
  rw [show (4 : ℕ) = 3 + 1 by rfl, iteratedDeriv_succ, show (3 : ℕ) = 2 + 1 by rfl,
    iteratedDeriv_succ, show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one,
    deriv_intFrom hc1 a₀, deriv_intFrom hc2 a₁, deriv_intFrom hc3 a₂, deriv_intFrom hf a₃]

private theorem abs_intFrom_zero_sub_le {g₁ g₂ : ℝ → ℝ} (hg₁ : Continuous g₁)
    (hg₂ : Continuous g₂) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |g₁ t - g₂ t| ≤ C) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |intFrom 0 g₁ x - intFrom 0 g₂ x| ≤ C := by
  have hsub : intFrom 0 g₁ x - intFrom 0 g₂ x = ∫ t in (0 : ℝ)..x, (g₁ t - g₂ t) :=
    (intervalIntegral.integral_sub (hg₁.intervalIntegrable _ _)
      (hg₂.intervalIntegrable _ _)).symm
  rw [hsub]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
    (f := fun t ↦ g₁ t - g₂ t) (a := 0) (b := x) fun t ht ↦ by
    rw [Set.uIoc_of_le hx.1] at ht
    exact hC t ⟨le_of_lt ht.1, le_trans ht.2 hx.2⟩
  have hbd' : |∫ t in (0 : ℝ)..x, (g₁ t - g₂ t)| ≤ C * x := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hbd
  nlinarith [hx.2]

/-- Unconditional existence of a $C^4$ clamped-clamped solution of $\phi^{(4)} = e^{-\phi}$. -/
theorem exists_clampedClampedBeamSolution :
    ∃ φ : ℝ → ℝ, IsBeamEquationSolution 1 φ ∧ IsClampedClampedBeamBC φ := by
  let Φ : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ) := fun u ↦
    ⟨fun x ↦ ODE.clampedBeamOp0 (rhsOfC u) x.1,
      (ODE.continuousOn_clampedBeamOp0 (continuous_rhsOfC u).continuousOn).comp_continuous
        continuous_subtype_val fun x ↦ x.2⟩
  have hContr : ContractingWith (1 / 384 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
    rw [ContinuousMap.dist_le (by positivity)]
    intro x; rw [Real.dist_eq]
    exact ODE.abs_clampedBeamOp0_sub_le (continuous_rhsOfC u₁).continuousOn
      (continuous_rhsOfC u₂).continuousOn (fun s _ ↦ abs_rhsOfC_sub_le u₁ u₂ s) x.2
  obtain ⟨u, hfix, -, -⟩ := hContr.exists_fixedPoint 0 (edist_ne_top _ _)
  let f : ℝ → ℝ := rhsOfC u
  have hf : Continuous f := continuous_rhsOfC u
  let F₁ := intFrom 0 (intFrom 0 (intFrom 0 f))
  let F₀ := intFrom 0 F₁
  have hF₁C : Continuous F₁ := continuous_intFrom (continuous_intFrom (continuous_intFrom hf 0) 0) 0
  let P := ODE.clampedBeamBoundaryPoly 0 (F₀ 1) 0 (F₁ 1)
  let φ : ℝ → ℝ := fun x ↦ F₀ x - P x
  have hF₀C4 : ContDiff ℝ 4 F₀ := contDiff_four_iteratedIntFrom hf 0 0 0 0
  have hPC4 : ContDiff ℝ 4 P := ODE.contDiff_clampedBeamBoundaryPoly _ _ _ _ 4
  have hφC4 : ContDiff ℝ 4 φ := hF₀C4.sub hPC4
  have hφ0 : φ 0 = 0 := by simp [φ, F₀, intFrom, P, ODE.clampedBeamBoundaryPoly_zero]
  have hφ1 : φ 1 = 0 := by simp [φ, P, ODE.clampedBeamBoundaryPoly_one]
  have hdφ : ∀ x, deriv φ x = F₁ x - deriv P x := fun x ↦
    ((hasDerivAt_intFrom hF₁C 0 x).sub ((hPC4.differentiable (by norm_num) x).hasDerivAt)).deriv
  have hφ'0 : deriv φ 0 = 0 := by
    rw [hdφ 0]; simp [F₁, intFrom, P, ODE.deriv_clampedBeamBoundaryPoly_zero]
  have hφ'1 : deriv φ 1 = 0 := by rw [hdφ 1, ODE.deriv_clampedBeamBoundaryPoly_one, sub_self]
  have h4φ : ∀ x, iteratedDeriv 4 φ x = f x := fun x ↦ by
    have hsub : iteratedDeriv 4 φ x = iteratedDeriv 4 F₀ x - iteratedDeriv 4 P x :=
      iteratedDeriv_sub (n := 4) hF₀C4.contDiffAt hPC4.contDiffAt
    rw [hsub, iteratedDeriv_four_iteratedIntFrom hf 0 0 0 0,
      ODE.iteratedDeriv_four_clampedBeamBoundaryPoly, sub_zero]
  have hbvp : ODE.IsClampedBeamBVPSol 0 0 0 0 f φ := by
    rw [ODE.isClampedBeamBVPSol_iff_iteratedDeriv hf.continuousOn]
    refine ⟨hφC4.contDiffOn, hφ0, hφ1, ?_, ?_, fun t _ ↦ h4φ t⟩
    · rw [(hφC4.differentiable (by norm_num) 0).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 0 ⟨le_rfl, by norm_num⟩)]
      exact hφ'0
    · rw [(hφC4.differentiable (by norm_num) 1).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 1 ⟨by norm_num, le_rfl⟩)]
      exact hφ'1
  have heqOp : EqOn φ (ODE.clampedBeamOp0 f) (Icc 0 1) := by
    intro t ht
    have h1 := (ODE.isClampedBeamBVPSol_iff_eqOn hf.continuousOn).mp hbvp ht
    simp only [ODE.clampedBeamBoundaryPoly_def, sub_self, mul_zero, zero_mul, add_zero,
      zero_add] at h1
    exact h1
  refine ⟨φ, ?_, ?_⟩
  · rw [isBeamEquationSolution_iff]
    refine ⟨hφC4, fun x hx ↦ ?_⟩
    have hmem : x ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hpos : 0 < ODE.clampedBeamOp0 f x :=
      ODE.clampedBeamOp0_pos hf.continuousOn (fun s _ ↦ le_of_lt (Real.exp_pos _))
        ⟨0, ⟨le_rfl, by norm_num⟩, Real.exp_pos _⟩ hx
    have hux : u ⟨x, hmem⟩ = φ x := by
      have hfx : (Φ u) ⟨x, hmem⟩ = u ⟨x, hmem⟩ := congrFun (congrArg DFunLike.coe hfix) ⟨x, hmem⟩
      rw [← hfx]; exact (heqOp hmem).symm
    have hφpos : 0 ≤ φ x := by rw [heqOp hmem]; exact le_of_lt hpos
    rw [h4φ x, one_mul]
    simp only [f, rhsOfC, clamp01_eq_self hmem, hux, max_eq_right hφpos]
  · rw [isClampedClampedBeamBC_iff]; exact ⟨hφ0, hφ'0, hφ1, hφ'1⟩

private noncomputable def cfOp (f : ℝ → ℝ) : ℝ → ℝ :=
  intFrom 0 (intFrom 0 (intFrom 1 (intFrom 1 f)))

private theorem cfOp_nonneg {f : ℝ → ℝ}
    (hfnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ cfOp f x := by
  have hF₃ : ∀ s ∈ Icc (0 : ℝ) 1, intFrom 1 f s ≤ 0 := fun s hs ↦ by
    rw [intFrom, intervalIntegral.integral_symm]
    exact neg_nonpos.mpr (intervalIntegral.integral_nonneg hs.2 fun t ht ↦
      hfnn t ⟨le_trans hs.1 ht.1, ht.2⟩)
  have hF₂ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ intFrom 1 (intFrom 1 f) s := fun s hs ↦ by
    rw [intFrom, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hs.2 fun t ht ↦
      neg_nonneg.mpr (hF₃ t ⟨le_trans hs.1 ht.1, ht.2⟩)
  have hF₁ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ intFrom 0 (intFrom 1 (intFrom 1 f)) s := fun s hs ↦
    intervalIntegral.integral_nonneg hs.1 fun t ht ↦ hF₂ t ⟨ht.1, le_trans ht.2 hs.2⟩
  exact intervalIntegral.integral_nonneg hx.1 fun t ht ↦ hF₁ t ⟨ht.1, le_trans ht.2 hx.2⟩

private theorem abs_cfOp_sub_le {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ t ∈ Icc (0 : ℝ) 1, |f₁ t - f₂ t| ≤ M)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |cfOp f₁ x - cfOp f₂ x| ≤ (1 / 2 : ℝ) * M := by
  have h3 : ∀ s ∈ Icc (0 : ℝ) 1, |intFrom 1 f₁ s - intFrom 1 f₂ s| ≤ M * (1 - s) := by
    intro s hs
    rw [show intFrom 1 f₁ s - intFrom 1 f₂ s = ∫ t in (1 : ℝ)..s, (f₁ t - f₂ t) from
      (intervalIntegral.integral_sub (hf₁.intervalIntegrable _ _)
        (hf₂.intervalIntegrable _ _)).symm]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (f := fun t ↦ f₁ t - f₂ t) (a := 1) (b := s) fun t ht ↦ by
      rw [Set.uIoc_of_ge hs.2] at ht
      exact hM t ⟨le_trans hs.1 (le_of_lt ht.1), ht.2⟩
    simpa [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hs.2)] using hbd
  have h2 : ∀ s ∈ Icc (0 : ℝ) 1,
      |intFrom 1 (intFrom 1 f₁) s - intFrom 1 (intFrom 1 f₂) s| ≤ (1 / 2 : ℝ) * M := by
    intro s hs
    have hc1 := continuous_intFrom hf₁ 1
    have hc2 := continuous_intFrom hf₂ 1
    have hsub : intFrom 1 (intFrom 1 f₁) s - intFrom 1 (intFrom 1 f₂) s =
        -(∫ t in s..1, (intFrom 1 f₁ t - intFrom 1 f₂ t)) := by
      change (∫ t in (1 : ℝ)..s, intFrom 1 f₁ t) - (∫ t in (1 : ℝ)..s, intFrom 1 f₂ t) = _
      rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _), intervalIntegral.integral_symm]
    rw [hsub, abs_neg]
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
      (f := fun t ↦ intFrom 1 f₁ t - intFrom 1 f₂ t) hs.2
    have h2' : ∫ t in s..1, |intFrom 1 f₁ t - intFrom 1 f₂ t| ≤ ∫ t in s..1, M * (1 - t) :=
      intervalIntegral.integral_mono_on hs.2 ((hc1.sub hc2).abs.intervalIntegrable _ _)
        ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)
        fun t ht ↦ h3 t ⟨le_trans hs.1 ht.1, ht.2⟩
    have heval : ∫ t in s..1, M * (1 - t) = M * (1 - s) ^ 2 / 2 := by
      have hderiv : ∀ t ∈ uIcc s 1,
          HasDerivAt (fun r ↦ M * (r - r * r / 2)) (M * (1 - t)) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ r - r * r / 2) (1 - (1 * t + t * 1) / 2) t :=
          (hasDerivAt_id t).sub (((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2)
        convert h1.const_mul M using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)]
      ring
    have hsq : (1 - s) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    nlinarith [h1, h2', heval, hsq]
  have hc1 := continuous_intFrom (continuous_intFrom hf₁ 1) 1
  have hc2 := continuous_intFrom (continuous_intFrom hf₂ 1) 1
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1,
      |intFrom 0 (intFrom 1 (intFrom 1 f₁)) s - intFrom 0 (intFrom 1 (intFrom 1 f₂)) s| ≤
        (1 / 2 : ℝ) * M := fun s hs ↦
    abs_intFrom_zero_sub_le hc1 hc2 (by positivity) h2 hs
  exact abs_intFrom_zero_sub_le (continuous_intFrom hc1 0) (continuous_intFrom hc2 0)
    (by positivity) h1 hx

/-- Unconditional existence of a $C^4$ clamped-free solution of $\phi^{(4)} = e^{-\phi}$. -/
theorem exists_clampedFreeBeamSolution :
    ∃ φ : ℝ → ℝ, IsBeamEquationSolution 1 φ ∧ IsClampedFreeBeamBC φ := by
  let Φ : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ) := fun u ↦
    ⟨fun x ↦ cfOp (rhsOfC u) x.1,
      (contDiff_four_iteratedIntFrom (continuous_rhsOfC u) 0 0 1 1).continuous.comp
        continuous_subtype_val⟩
  have hContr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
    rw [ContinuousMap.dist_le (by positivity)]
    intro x; rw [Real.dist_eq]
    exact abs_cfOp_sub_le (continuous_rhsOfC u₁) (continuous_rhsOfC u₂) dist_nonneg
      (fun t _ ↦ abs_rhsOfC_sub_le u₁ u₂ t) x.2
  obtain ⟨u, hfix, -, -⟩ := hContr.exists_fixedPoint 0 (edist_ne_top _ _)
  let f : ℝ → ℝ := rhsOfC u
  have hf : Continuous f := continuous_rhsOfC u
  let F₃ := intFrom 1 f
  let F₂ := intFrom 1 F₃
  let F₁ := intFrom 0 F₂
  let φ := cfOp f
  have hF₃C := continuous_intFrom hf 1
  have hF₂C := continuous_intFrom hF₃C 1
  have hF₁C := continuous_intFrom hF₂C 0
  have hdφ : deriv φ = F₁ := deriv_intFrom hF₁C 0
  have h2φ : iteratedDeriv 2 φ = F₂ := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hdφ,
      deriv_intFrom hF₂C 0]
  have h3φ : iteratedDeriv 3 φ = F₃ := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ, h2φ, deriv_intFrom hF₃C 1]
  have h4φ : iteratedDeriv 4 φ = f := iteratedDeriv_four_iteratedIntFrom hf 0 0 1 1
  refine ⟨φ, ?_, ?_⟩
  · rw [isBeamEquationSolution_iff]
    refine ⟨contDiff_four_iteratedIntFrom hf 0 0 1 1, fun x hx ↦ ?_⟩
    have hmem : x ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hux : u ⟨x, hmem⟩ = φ x := (congrFun (congrArg DFunLike.coe hfix) ⟨x, hmem⟩).symm
    have hφnn : 0 ≤ φ x := cfOp_nonneg (fun t _ ↦ le_of_lt (Real.exp_pos _)) hmem
    rw [h4φ, one_mul]
    simp only [f, rhsOfC, clamp01_eq_self hmem, hux, max_eq_right hφnn]
  · rw [isClampedFreeBeamBC_iff]
    refine ⟨by simp [φ, cfOp, intFrom], ?_, ?_, ?_⟩
    · rw [hdφ]; simp [F₁, intFrom]
    · rw [h2φ]; simp [F₂, intFrom]
    · rw [h3φ]; simp [F₃, intFrom]

end Papers.arxiv_2104_02280
