module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedi Xia, Vai Suliafu, Hangjie Ji, Tan M.
   Nguyen, Andrea L. Bertozzi, Stanley J. Osher, Bao Wang, "Heavy Ball Neural Ordinary
   Differential Equations", arXiv:2110.04840 (v1), https://arxiv.org/abs/2110.04840. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Optimization.FirstOrder.HeavyBall
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases

/-!
# Heavy Ball and Generalized Heavy Ball Neural ODE Dynamics

Continuous and discrete dynamical systems foundations of Heavy Ball Neural Ordinary Differential
Equations (HBNODEs) and Generalized Heavy Ball Neural Ordinary Differential Equations (GHBNODEs)
from Hedi Xia, Vai Suliafu, Hangjie Ji, Tan M. Nguyen, Andrea L. Bertozzi, Stanley J. Osher, and
Bao Wang, *Heavy Ball Neural Ordinary Differential Equations* (`arXiv:2110.04840v1`).

All definitions and theorems are formulated on canonical Mathlib and PaperLib carriers
(`Real.sigmoid`, `Real.softplus`, `Optimization.heavyBallStep`, `Optimization.heavyBallIter`,
normed vector spaces, and real inner product spaces) under standard Lean axioms.

## Main declarations

* `trainableDamping`, `hasDerivAt_softplus_eq_sigmoid`, `hardTanh`, `abs_tanh_lt_one`:
  trainable damping $\gamma = \epsilon \cdot \mathrm{sigmoid}(\omega)$, derivative bridge from
  `Real.softplus` to `Real.sigmoid`, and bounded gating activations (`hardTanh`, `Real.tanh`).
* `heavyBallMomentumSeq`, `heavyBallStep_iff_rescaled_system`,
  `heavyBallMomentumSeq_diff_quotient`, `heavyBallIter_rescaled_system`,
  `heavyBallIter_diff_quotient`, `heavyBall_rescaled_index_counterexample`: rescaled momentum
  $m^k = (x^{k+1} - x^k)/\sqrt{s}$ for `Optimization.heavyBallStep` / `Optimization.heavyBallIter`,
  equivalence with the coupled first-order recurrence under $\beta = 1 - \gamma\sqrt{s}$,
  finite-difference quotient form ($\Delta t = \sqrt{s}$), and counterexample to the literal
  index alignment of `\eqref{eq:Appendix-HB3}`.
* `IsNODETrajectory`, `IsGradientFlowTrajectory`, `IsHBODEFirstOrder`, `IsHBODESecondOrder`,
  `isHBODEFirstOrder_iff_isHBODESecondOrder_of_isOpen`, `isHBODEFirstOrder_iff_isHBODESecondOrder`,
  `isGradientFlowTrajectory_const_iff`, `isHBODEFirstOrder_const_iff`,
  `isHBODESecondOrder_const_iff`, `hbMechanicalEnergy`, `hbode_energy_deriv`,
  `hbode_energy_deriv_nonpos`, `hbode_energy_antitone`: continuous NODE, gradient flow, and HBODE
  trajectories, open-domain and global equivalence, stationary points, and energy dissipation.
* `IsHBNODESecondOrder`, `IsHBNODEFirstOrder`,
  `isHBNODEFirstOrder_iff_isHBNODESecondOrder_of_isOpen`,
  `isHBNODEFirstOrder_iff_isHBNODESecondOrder`, `IsGHBNODEFirstOrder`,
  `isGHBNODEFirstOrder_zero_id_iff_isHBNODEFirstOrder`,
  `ghbnode_norm_sub_le_of_bounded_activation`, `ghbnode_norm_le_of_bounded_activation`: HBNODE
  and GHBNODE forward systems, equivalence, specialization, and linear growth bounds.
* `rosenbrock`, `rosenbrockGrad`, `rosenbrockMin`, `beale`, `bealeGrad`, `bealeMin`: 2D benchmark
  functions, partial derivatives, unique global minimizers, and stationary HBODE equilibria.

## Source correspondence

* Section 1: `IsNODETrajectory`.
* Section 2.1: `Optimization.heavyBallStep`,
  `Optimization.heavyBallIter`, `heavyBallMomentumSeq`, `heavyBallStep_iff_rescaled_system`,
  `heavyBallIter_rescaled_system`, `heavyBall_rescaled_index_counterexample`, `IsHBODEFirstOrder`,
  `IsHBODESecondOrder`, `IsGradientFlowTrajectory`, `hbMechanicalEnergy`, `hbode_energy_deriv`.
* Section 2.2: `Real.sigmoid`,
  `trainableDamping`, `IsHBNODESecondOrder`, `IsHBNODEFirstOrder`,
  `isHBNODEFirstOrder_iff_isHBNODESecondOrder_of_isOpen`.
* Section 3, Section 4 (Footnote 2), & Appendix E.5: `Real.softplus`,
  `hasDerivAt_softplus_eq_sigmoid`,
  `hardTanh`, `IsGHBNODEFirstOrder`, `ghbnode_norm_sub_le_of_bounded_activation`, `rosenbrock`,
  `beale`, and their gradient and minimizer theorems.

## Formalization Notes

* Section 2.1 (`arXiv:2110.04840v1`, `main.tex` lines 595 vs. 611, `\eqref{eq:Appendix-HB3}`):
  With the forward-difference definition $m^k := (x^{k+1} - x^k)/\sqrt{s}$ and
  $\beta = 1 - \gamma\sqrt{s}$, the heavy ball recurrence
  $x^{k+2} = x^{k+1} - s\nabla F(x^{k+1}) + \beta(x^{k+1} - x^k)$ is algebraically equivalent to
  $m^{k+1} = (1 - \gamma\sqrt{s}) m^k - \sqrt{s}\nabla F(x^{k+1})$ and
  $x^{k+2} = x^{k+1} + \sqrt{s}\,m^{k+1}$, whereas the literal display in
  `\eqref{eq:Appendix-HB3}` writes $\nabla F(x^k)$ and $x^{k+1} = x^k + \sqrt{s}\,m^{k+1}$
  (matching the backward-difference convention $m^k := (x^k - x^{k-1})/\sqrt{s}$). Formalized in
  `heavyBall_rescaled_index_counterexample`, with the index-consistent equivalence proved in
  `heavyBallStep_iff_rescaled_system` and `heavyBallIter_rescaled_system`.
-/

public section

namespace Papers.arxiv_2110_04840

open scoped InnerProductSpace Topology

/-! ### Section 1: Trainable Hyperparameter Parameterizations and Bounded Activations -/

/-- The trainable damping parameter $\gamma = \epsilon \cdot \mathrm{sigmoid}(\omega)$ constraining
$\gamma$ to the interval $(0, \epsilon)$ for $\epsilon > 0$. -/
noncomputable def trainableDamping (ε ω : ℝ) : ℝ := ε * Real.sigmoid ω

theorem trainableDamping_def (ε ω : ℝ) : trainableDamping ε ω = ε * Real.sigmoid ω := by rfl

@[simp, grind =]
theorem trainableDamping_one (ω : ℝ) : trainableDamping 1 ω = Real.sigmoid ω := by
  simp [trainableDamping]

@[simp, grind =]
theorem trainableDamping_zero_left (ω : ℝ) : trainableDamping 0 ω = 0 := by
  simp [trainableDamping]

theorem trainableDamping_pos {ε : ℝ} (hε : 0 < ε) (ω : ℝ) : 0 < trainableDamping ε ω :=
  mul_pos hε (Real.sigmoid_pos ω)

theorem trainableDamping_nonneg {ε : ℝ} (hε : 0 ≤ ε) (ω : ℝ) : 0 ≤ trainableDamping ε ω :=
  mul_nonneg hε (Real.sigmoid_nonneg ω)

theorem trainableDamping_lt {ε : ℝ} (hε : 0 < ε) (ω : ℝ) : trainableDamping ε ω < ε := by
  rw [trainableDamping_def]; exact mul_lt_of_lt_one_right hε (Real.sigmoid_lt_one ω)

theorem trainableDamping_le {ε : ℝ} (hε : 0 ≤ ε) (ω : ℝ) : trainableDamping ε ω ≤ ε := by
  rw [trainableDamping_def]; exact mul_le_of_le_one_right hε (Real.sigmoid_le_one ω)

/-- The derivative of `Real.softplus` at $\chi$ equals `Real.sigmoid χ`. -/
theorem hasDerivAt_softplus_eq_sigmoid (χ : ℝ) :
    HasDerivAt Real.softplus (Real.sigmoid χ) χ := by
  have heq : Real.exp χ / (1 + Real.exp χ) = Real.sigmoid χ := by
    rw [Real.sigmoid_def, inv_eq_one_div]
    have h1 : 0 < 1 + Real.exp χ := by positivity
    have h2 : 0 < 1 + Real.exp (-χ) := by positivity
    have hexp : Real.exp χ * Real.exp (-χ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [div_eq_div_iff (ne_of_gt h1) (ne_of_gt h2)]
    nlinarith
  simpa only [heq] using Real.hasDerivAt_softplus χ

/-- The clamping activation function $\mathrm{HardTanh}(a, b, x) = \max(a, \min(b, x))$ used to
bound the momentum velocity channel in GHBNODE. -/
def hardTanh (low high x : ℝ) : ℝ := max low (min high x)

theorem hardTanh_def (low high x : ℝ) : hardTanh low high x = max low (min high x) := by rfl

theorem low_le_hardTanh (low high x : ℝ) : low ≤ hardTanh low high x :=
  le_max_left low (min high x)

theorem hardTanh_le_high {low high : ℝ} (h : low ≤ high) (x : ℝ) : hardTanh low high x ≤ high :=
  max_le h (min_le_left high x)

@[simp, grind =]
theorem hardTanh_of_mem_Icc {low high x : ℝ} (hlow : low ≤ x) (hhigh : x ≤ high) :
    hardTanh low high x = x := by
  rw [hardTanh_def, min_eq_right hhigh, max_eq_right hlow]

/-- Symmetric `hardTanh (-B) B` is uniformly bounded in absolute value by $B$ for $B \ge 0$. -/
theorem abs_hardTanh_le {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : |hardTanh (-B) B x| ≤ B :=
  abs_le.mpr ⟨low_le_hardTanh (-B) B x, hardTanh_le_high (by linarith) x⟩

/-- The hyperbolic tangent activation $\tanh(x)$ satisfies $|\tanh(x)| < 1$ for all
$x \in \mathbb{R}$. -/
theorem abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : 0 < Real.exp x := Real.exp_pos x
  have h2 : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hcosh : 0 < (Real.exp x + Real.exp (-x)) / 2 := by linarith
  rw [abs_div, abs_of_pos hcosh, div_lt_one hcosh, abs_lt]
  constructor <;> linarith

/-- The hyperbolic tangent activation $\tanh(x)$ is uniformly bounded in absolute value by $1$. -/
theorem abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := le_of_lt (abs_tanh_lt_one x)

/-! ### Section 2: Discrete Heavy Ball Momentum and Continuous-Limit Rescaling -/

section DiscreteHeavyBall

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The rescaled discrete momentum sequence $m^k = (x^{k+1} - x^k) / \sqrt{s}$. -/
noncomputable def heavyBallMomentumSeq (s : ℝ) (x : ℕ → E) (k : ℕ) : E :=
  (1 / Real.sqrt s) • (x (k + 1) - x k)

theorem heavyBallMomentumSeq_def (s : ℝ) (x : ℕ → E) (k : ℕ) :
    heavyBallMomentumSeq s x k = (1 / Real.sqrt s) • (x (k + 1) - x k) := by rfl

/-- Reconstructing the position update $x^{k+1} = x^k + \sqrt{s}\, m^k$ from the rescaled momentum
sequence when $s > 0$. -/
theorem heavyBallStep_position_update {s : ℝ} (hs : 0 < s) (x : ℕ → E) (k : ℕ) :
    x (k + 1) = x k + Real.sqrt s • heavyBallMomentumSeq s x k := by
  have hsqrt : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
  rw [heavyBallMomentumSeq_def, smul_smul, mul_one_div_cancel hsqrt, one_smul, add_sub_cancel]

/-- The finite-difference quotient of $x$ with time step $\Delta t = \sqrt{s}$ equals $m^k$. -/
theorem heavyBallPosition_diff_quotient (s : ℝ) (x : ℕ → E) (k : ℕ) :
    (1 / Real.sqrt s) • (x (k + 1) - x k) = heavyBallMomentumSeq s x k := by rfl

/-- Under the classical heavy ball recurrence via `Optimization.heavyBallStep` with $s > 0$, the
rescaled momentum satisfies $m^{k+1} = \beta m^k - \sqrt{s}\nabla F(x^{k+1})$. -/
theorem heavyBallMomentumSeq_succ_eq {s : ℝ} (hs : 0 < s) (β : ℝ) (gradF : E → E)
    (x : ℕ → E) (k : ℕ) :
    x (k + 2) = (Optimization.heavyBallStep gradF s β (x (k + 1), x k)).1 ↔
      heavyBallMomentumSeq s x (k + 1) =
        β • heavyBallMomentumSeq s x k - Real.sqrt s • gradF (x (k + 1)) := by
  have hsqrt_ne : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
  have hdiv_mul : (1 / Real.sqrt s) * s = Real.sqrt s := by
    rw [one_div, inv_mul_eq_iff_eq_mul₀ hsqrt_ne, Real.mul_self_sqrt (le_of_lt hs)]
  constructor
  · intro hstep
    have hsub : x (k + 2) - x (k + 1) = β • (x (k + 1) - x k) - s • gradF (x (k + 1)) := by
      rw [hstep, Optimization.heavyBallStep_fst]; abel
    rw [heavyBallMomentumSeq_def, hsub, smul_sub, smul_comm (1 / Real.sqrt s) β,
      ← heavyBallMomentumSeq_def, smul_smul, hdiv_mul]
  · intro hm
    have h1 : x (k + 2) - x (k + 1) = β • (x (k + 1) - x k) - s • gradF (x (k + 1)) := by
      calc
        x (k + 2) - x (k + 1) = Real.sqrt s • heavyBallMomentumSeq s x (k + 1) := by
          rw [heavyBallMomentumSeq_def, smul_smul, mul_one_div_cancel hsqrt_ne, one_smul]
        _ = Real.sqrt s • (β • heavyBallMomentumSeq s x k) -
              Real.sqrt s • (Real.sqrt s • gradF (x (k + 1))) := by rw [hm, smul_sub]
        _ = β • (x (k + 1) - x k) - s • gradF (x (k + 1)) := by
          rw [heavyBallMomentumSeq_def, smul_smul, smul_smul, smul_smul,
            Real.mul_self_sqrt (le_of_lt hs)]
          have hβ : Real.sqrt s * β * (1 / Real.sqrt s) = β := by field_simp [hsqrt_ne]
          rw [hβ]
    rw [Optimization.heavyBallStep_fst]
    calc
      x (k + 2) = (x (k + 2) - x (k + 1)) + x (k + 1) := by abel
      _ = (β • (x (k + 1) - x k) - s • gradF (x (k + 1))) + x (k + 1) := by rw [h1]
      _ = x (k + 1) - s • gradF (x (k + 1)) + β • (x (k + 1) - x k) := by abel

/-- Exact equivalence between the second-order discrete heavy ball update with momentum factor
$\beta = 1 - \gamma\sqrt{s}$ and the rescaled first-order position-momentum recurrence. -/
theorem heavyBallStep_iff_rescaled_system {s : ℝ} (hs : 0 < s) (γ : ℝ) (gradF : E → E)
    (x : ℕ → E) (k : ℕ) :
    x (k + 2) = (Optimization.heavyBallStep gradF s (1 - γ * Real.sqrt s) (x (k + 1), x k)).1 ↔
      heavyBallMomentumSeq s x (k + 1) =
        (1 - γ * Real.sqrt s) • heavyBallMomentumSeq s x k - Real.sqrt s • gradF (x (k + 1)) ∧
      x (k + 2) = x (k + 1) + Real.sqrt s • heavyBallMomentumSeq s x (k + 1) := by
  rw [heavyBallMomentumSeq_succ_eq hs (1 - γ * Real.sqrt s) gradF x k]
  exact ⟨fun h ↦ ⟨h, heavyBallStep_position_update hs x (k + 1)⟩, fun h ↦ h.1⟩

/-- In finite-difference quotient form with effective step size $\Delta t = \sqrt{s}$, the discrete
heavy ball recurrence with $\beta = 1 - \gamma\sqrt{s}$ satisfies
$\frac{x^{k+1} - x^k}{\sqrt{s}} = m^k$ and
$\frac{m^{k+1} - m^k}{\sqrt{s}} = -\gamma m^k - \nabla F(x^{k+1})$, whose formal $\Delta t \to 0$
limit is the first-order HBODE system. -/
theorem heavyBallMomentumSeq_diff_quotient {s : ℝ} (hs : 0 < s) (γ : ℝ) (gradF : E → E)
    (x : ℕ → E) (k : ℕ)
    (hstep :
      x (k + 2) =
        (Optimization.heavyBallStep gradF s (1 - γ * Real.sqrt s) (x (k + 1), x k)).1) :
    (1 / Real.sqrt s) • (x (k + 1) - x k) = heavyBallMomentumSeq s x k ∧
      (1 / Real.sqrt s) • (heavyBallMomentumSeq s x (k + 1) - heavyBallMomentumSeq s x k) =
        -γ • heavyBallMomentumSeq s x k - gradF (x (k + 1)) := by
  refine ⟨by rfl, ?_⟩
  have hsqrt_ne : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
  have hm := (heavyBallMomentumSeq_succ_eq hs (1 - γ * Real.sqrt s) gradF x k).mp hstep
  have hdiff : heavyBallMomentumSeq s x (k + 1) - heavyBallMomentumSeq s x k =
      (-(γ * Real.sqrt s)) • heavyBallMomentumSeq s x k - Real.sqrt s • gradF (x (k + 1)) := by
    rw [hm, sub_right_comm]
    nth_rw 2 [← one_smul ℝ (heavyBallMomentumSeq s x k)]
    rw [← sub_smul]; ring_nf
  rw [hdiff, smul_sub, smul_smul, smul_smul, one_div_mul_cancel hsqrt_ne, one_smul]
  have hγ : (1 / Real.sqrt s) * -(γ * Real.sqrt s) = -γ := by field_simp [hsqrt_ne]
  rw [hγ, neg_smul]

/-- Direct corollary for the canonical `Optimization.heavyBallIter` orbit: for any $s > 0$ and
damping $\gamma \in \mathbb{R}$, the iterates generated with $\beta = 1 - \gamma\sqrt{s}$ satisfy
the coupled rescaled first-order position-momentum system at every step $k$. -/
theorem heavyBallIter_rescaled_system {s : ℝ} (hs : 0 < s) (γ : ℝ) (gradF : E → E)
    (x₀ xNeg1 : E) (k : ℕ) :
    let x := Optimization.heavyBallIter gradF s (1 - γ * Real.sqrt s) x₀ xNeg1
    heavyBallMomentumSeq s x (k + 1) =
        (1 - γ * Real.sqrt s) • heavyBallMomentumSeq s x k - Real.sqrt s • gradF (x (k + 1)) ∧
      x (k + 2) = x (k + 1) + Real.sqrt s • heavyBallMomentumSeq s x (k + 1) := by
  intro x
  refine (heavyBallStep_iff_rescaled_system hs γ gradF x k).mp ?_
  rw [Optimization.heavyBallStep_fst]
  exact Optimization.heavyBallIter_succ_succ gradF s (1 - γ * Real.sqrt s) x₀ xNeg1 k

/-- Direct corollary for `Optimization.heavyBallIter`: the rescaled momentum sequence satisfies
the finite-difference quotient form of the first-order HBODE system at every step $k$. -/
theorem heavyBallIter_diff_quotient {s : ℝ} (hs : 0 < s) (γ : ℝ) (gradF : E → E)
    (x₀ xNeg1 : E) (k : ℕ) :
    let x := Optimization.heavyBallIter gradF s (1 - γ * Real.sqrt s) x₀ xNeg1
    (1 / Real.sqrt s) • (x (k + 1) - x k) = heavyBallMomentumSeq s x k ∧
      (1 / Real.sqrt s) • (heavyBallMomentumSeq s x (k + 1) - heavyBallMomentumSeq s x k) =
        -γ • heavyBallMomentumSeq s x k - gradF (x (k + 1)) := by
  intro x
  refine heavyBallMomentumSeq_diff_quotient hs γ gradF x k ?_
  rw [Optimization.heavyBallStep_fst]
  exact Optimization.heavyBallIter_succ_succ gradF s (1 - γ * Real.sqrt s) x₀ xNeg1 k

/-- Counterexample to the literal index alignment of the rescaled heavy ball system under the
forward-difference momentum convention $m^k = (x^{k+1} - x^k)/\sqrt{s}$: on the smooth convex
quadratic $F(x) = \frac{1}{2} x^2$ ($\nabla F(x) = x$) with $s = 1 > 0$, $\gamma = \frac{1}{2}$,
and $\beta = 1 - \gamma\sqrt{s} = \frac{1}{2} \in [0, 1)$, the heavy ball orbit
`x = Optimization.heavyBallIter id 1 (1 / 2) 0 (-2)` satisfies $x^0 = 0$, $x^1 = 1$,
$x^2 = \frac{1}{2}$, yet both literal identities
$m^1 = (1 - \gamma\sqrt{s}) m^0 - \sqrt{s}\nabla F(x^0)$ and $x^1 = x^0 + \sqrt{s}\,m^1$ fail at
$k = 0$, whereas the index-consistent system holds for all $k \in \mathbb{N}$. -/
theorem heavyBall_rescaled_index_counterexample :
    let s : ℝ := 1
    let γ : ℝ := 1 / 2
    let β : ℝ := 1 - γ * Real.sqrt s
    let x : ℕ → ℝ := Optimization.heavyBallIter (id : ℝ → ℝ) s β 0 (-2)
    (0 < s ∧ 0 ≤ γ ∧ 0 ≤ β ∧ β < 1) ∧
      (∀ u : ℝ, HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ 2) (id u) u) ∧
      (x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 1 / 2) ∧
      (heavyBallMomentumSeq s x 1 ≠
          (1 - γ * Real.sqrt s) • heavyBallMomentumSeq s x 0 - Real.sqrt s • id (x 0)) ∧
      (x 1 ≠ x 0 + Real.sqrt s • heavyBallMomentumSeq s x 1) ∧
      (∀ k : ℕ,
        heavyBallMomentumSeq s x (k + 1) =
            (1 - γ * Real.sqrt s) • heavyBallMomentumSeq s x k - Real.sqrt s • id (x (k + 1)) ∧
          x (k + 2) = x (k + 1) + Real.sqrt s • heavyBallMomentumSeq s x (k + 1)) := by
  intro s γ β x
  have hβ : β = 1 / 2 := by dsimp only [β, γ, s]; norm_num
  have hx0 : x 0 = 0 := Optimization.heavyBallIter_zero (id : ℝ → ℝ) s β 0 (-2)
  have hx1 : x 1 = 1 := by
    rw [show x 1 = Optimization.heavyBallIter (id : ℝ → ℝ) s β 0 (-2) 1 from rfl,
      Optimization.heavyBallIter_one, hβ]; norm_num [s]
  have hx2 : x 2 = 1 / 2 := by
    have hstep := Optimization.heavyBallIter_succ_succ (id : ℝ → ℝ) s β 0 (-2) 0
    change x 2 = x 1 - s • id (x 1) + β • (x 1 - x 0) at hstep
    rw [hstep, hx0, hx1, hβ]; norm_num [s]
  have hm0 : heavyBallMomentumSeq s x 0 = 1 := by
    rw [heavyBallMomentumSeq_def, hx0, hx1]; norm_num [s]
  have hm1 : heavyBallMomentumSeq s x 1 = -(1 / 2 : ℝ) := by
    rw [heavyBallMomentumSeq_def, hx1, hx2]; norm_num [s]
  refine ⟨?_, ?_, ⟨hx0, hx1, hx2⟩, ?_, ?_, ?_⟩
  · rw [hβ]; norm_num [s, γ]
  · intro u
    convert (hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ) using 1
    simp only [id_eq, Nat.cast_ofNat]; ring
  · rw [hm0, hm1, hx0]; norm_num [s, γ]
  · rw [hx0, hx1, hm1]; norm_num [s]
  · intro k
    exact heavyBallIter_rescaled_system (by norm_num [s] : 0 < s) γ (id : ℝ → ℝ) 0 (-2) k

end DiscreteHeavyBall

/-! ### Section 3: Continuous Gradient Flow, Heavy Ball ODE, HBNODE, and GHBNODE Systems -/

section ContinuousDynamics

variable {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve $h : \mathbb{R} \to E$ is a trajectory of the first-order Neural ODE
$\frac{dh(t)}{dt} = f(h(t), t, \theta)$ on a time domain $I \subseteq \mathbb{R}$. -/
def IsNODETrajectory (f : E → ℝ → Θ → E) (θ : Θ) (h : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt h (f (h t) t θ) t

theorem isNODETrajectory_def (f : E → ℝ → Θ → E) (θ : Θ) (h : ℝ → E) (I : Set ℝ) :
    IsNODETrajectory f θ h I = ∀ t ∈ I, HasDerivAt h (f (h t) t θ) t := by rfl

@[simp, grind =]
theorem isNODETrajectory_iff (f : E → ℝ → Θ → E) (θ : Θ) (h : ℝ → E) (I : Set ℝ) :
    IsNODETrajectory f θ h I ↔ ∀ t ∈ I, HasDerivAt h (f (h t) t θ) t := Iff.rfl

/-- A curve $x : \mathbb{R} \to E$ is a trajectory of the continuous gradient descent flow
$\frac{dx(t)}{dt} = -\nabla F(x(t))$ on $I \subseteq \mathbb{R}$. -/
def IsGradientFlowTrajectory (gradF : E → E) (x : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt x (-gradF (x t)) t

theorem isGradientFlowTrajectory_def (gradF : E → E) (x : ℝ → E) (I : Set ℝ) :
    IsGradientFlowTrajectory gradF x I = ∀ t ∈ I, HasDerivAt x (-gradF (x t)) t := by rfl

@[simp, grind =]
theorem isGradientFlowTrajectory_iff (gradF : E → E) (x : ℝ → E) (I : Set ℝ) :
    IsGradientFlowTrajectory gradF x I ↔ ∀ t ∈ I, HasDerivAt x (-gradF (x t)) t := Iff.rfl

/-- A pair of curves $(x, m)$ is a trajectory of the first-order Heavy Ball ODE system
$\frac{dx(t)}{dt} = m(t)$, $\frac{dm(t)}{dt} = -\gamma m(t) - \nabla F(x(t))$ on $I$. -/
def IsHBODEFirstOrder (γ : ℝ) (gradF : E → E) (x m : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt x (m t) t ∧ HasDerivAt m (-γ • m t - gradF (x t)) t

theorem isHBODEFirstOrder_def (γ : ℝ) (gradF : E → E) (x m : ℝ → E) (I : Set ℝ) :
    IsHBODEFirstOrder γ gradF x m I =
      ∀ t ∈ I, HasDerivAt x (m t) t ∧ HasDerivAt m (-γ • m t - gradF (x t)) t := by rfl

@[simp, grind =]
theorem isHBODEFirstOrder_iff (γ : ℝ) (gradF : E → E) (x m : ℝ → E) (I : Set ℝ) :
    IsHBODEFirstOrder γ gradF x m I ↔
      ∀ t ∈ I, HasDerivAt x (m t) t ∧ HasDerivAt m (-γ • m t - gradF (x t)) t := Iff.rfl

/-- A curve $x : \mathbb{R} \to E$ is a trajectory of the second-order Heavy Ball ODE
$\frac{d^2 x(t)}{dt^2} + \gamma \frac{dx(t)}{dt} = -\nabla F(x(t))$ on $I$, written as
$\frac{d}{dt}(x'(t)) = -\gamma x'(t) - \nabla F(x(t))$. -/
def IsHBODESecondOrder (γ : ℝ) (gradF : E → E) (x : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, DifferentiableAt ℝ x t ∧ HasDerivAt (deriv x) (-γ • deriv x t - gradF (x t)) t

theorem isHBODESecondOrder_def (γ : ℝ) (gradF : E → E) (x : ℝ → E) (I : Set ℝ) :
    IsHBODESecondOrder γ gradF x I =
      ∀ t ∈ I, DifferentiableAt ℝ x t ∧ HasDerivAt (deriv x) (-γ • deriv x t - gradF (x t)) t := by
  rfl

@[simp, grind =]
theorem isHBODESecondOrder_iff (γ : ℝ) (gradF : E → E) (x : ℝ → E) (I : Set ℝ) :
    IsHBODESecondOrder γ gradF x I ↔
      ∀ t ∈ I, DifferentiableAt ℝ x t ∧ HasDerivAt (deriv x) (-γ • deriv x t - gradF (x t)) t :=
  Iff.rfl

/-- On any time set $I$, $(x, x')$ satisfies the first-order HBODE system if and only if $x$
satisfies the second-order HBODE. -/
theorem isHBODEFirstOrder_deriv_iff_isHBODESecondOrder (γ : ℝ) (gradF : E → E)
    (x : ℝ → E) (I : Set ℝ) :
    IsHBODEFirstOrder γ gradF x (deriv x) I ↔ IsHBODESecondOrder γ gradF x I :=
  ⟨fun h t ht ↦ ⟨(h t ht).1.differentiableAt, (h t ht).2⟩,
    fun h t ht ↦ ⟨(h t ht).1.hasDerivAt, (h t ht).2⟩⟩

/-- On any open time domain $I \subseteq \mathbb{R}$, a pair $(x, m)$ satisfies the first-order
HBODE system on $I$ if and only if $m = x'$ on $I$ and $x$ satisfies the second-order HBODE on
$I$. -/
theorem isHBODEFirstOrder_iff_isHBODESecondOrder_of_isOpen (γ : ℝ) (gradF : E → E)
    (x m : ℝ → E) {I : Set ℝ} (hI : IsOpen I) :
    IsHBODEFirstOrder γ gradF x m I ↔
      Set.EqOn m (deriv x) I ∧ IsHBODESecondOrder γ gradF x I := by
  constructor
  · intro htraj
    have hm : Set.EqOn m (deriv x) I := fun t ht ↦ ((htraj t ht).1.deriv).symm
    refine ⟨hm, fun t ht ↦ ⟨(htraj t ht).1.differentiableAt, ?_⟩⟩
    have heq : deriv x =ᶠ[𝓝 t] m := (hI.eventually_mem ht).mono fun s hs ↦ (hm hs).symm
    simpa only [hm ht] using (htraj t ht).2.congr_of_eventuallyEq heq
  · rintro ⟨hm, htraj⟩ t ht
    refine ⟨by rw [hm ht]; exact (htraj t ht).1.hasDerivAt, ?_⟩
    have heq : m =ᶠ[𝓝 t] deriv x := (hI.eventually_mem ht).mono fun s hs ↦ hm hs
    simpa only [← hm ht] using (htraj t ht).2.congr_of_eventuallyEq heq

/-- Global equivalence between the first-order HBODE system and the second-order HBODE on
$\mathbb{R}$. -/
theorem isHBODEFirstOrder_iff_isHBODESecondOrder (γ : ℝ) (gradF : E → E) (x m : ℝ → E) :
    IsHBODEFirstOrder γ gradF x m Set.univ ↔
      m = deriv x ∧ IsHBODESecondOrder γ gradF x Set.univ := by
  rw [isHBODEFirstOrder_iff_isHBODESecondOrder_of_isOpen γ gradF x m isOpen_univ,
    Set.eqOn_univ]

/-- A constant trajectory $x(t) \equiv x^*$ is a solution of the gradient descent ODE on a nonempty
time domain $I$ if and only if $\nabla F(x^*) = 0$. -/
theorem isGradientFlowTrajectory_const_iff {gradF : E → E} {xStar : E} {I : Set ℝ}
    (hI : I.Nonempty) :
    IsGradientFlowTrajectory gradF (fun _ ↦ xStar) I ↔ gradF xStar = 0 := by
  constructor
  · intro h
    rcases hI with ⟨t₀, ht₀⟩
    exact neg_eq_zero.mp ((h t₀ ht₀).unique (hasDerivAt_const t₀ xStar))
  · intro h t _
    rw [h, neg_zero]
    exact hasDerivAt_const t xStar

/-- A constant state $(x(t), m(t)) \equiv (x^*, 0)$ is an equilibrium trajectory of the first-order
HBODE system on a nonempty time domain $I$ if and only if $\nabla F(x^*) = 0$. -/
theorem isHBODEFirstOrder_const_iff {γ : ℝ} {gradF : E → E} {xStar : E} {I : Set ℝ}
    (hI : I.Nonempty) :
    IsHBODEFirstOrder γ gradF (fun _ ↦ xStar) (fun _ ↦ 0) I ↔ gradF xStar = 0 := by
  constructor
  · intro h
    rcases hI with ⟨t₀, ht₀⟩
    have h1 := (h t₀ ht₀).2.unique (hasDerivAt_const t₀ (0 : E))
    simp only [smul_zero, zero_sub, neg_eq_zero] at h1
    exact h1
  · intro h t _
    refine ⟨hasDerivAt_const t xStar, ?_⟩
    simp only [h, smul_zero, sub_self]
    exact hasDerivAt_const t (0 : E)

/-- A constant curve $x(t) \equiv x^*$ is an equilibrium trajectory of the second-order HBODE on a
nonempty time domain $I$ if and only if $\nabla F(x^*) = 0$. -/
theorem isHBODESecondOrder_const_iff {γ : ℝ} {gradF : E → E} {xStar : E} {I : Set ℝ}
    (hI : I.Nonempty) :
    IsHBODESecondOrder γ gradF (fun _ ↦ xStar) I ↔ gradF xStar = 0 := by
  have hderiv : deriv (fun _ : ℝ ↦ xStar) = fun _ : ℝ ↦ (0 : E) :=
    funext fun t ↦ deriv_const t xStar
  rw [← isHBODEFirstOrder_deriv_iff_isHBODESecondOrder, hderiv, isHBODEFirstOrder_const_iff hI]

/-- Gradient flow and the Heavy Ball ODE have identical stationary points. -/
theorem isGradientFlowTrajectory_const_iff_isHBODEFirstOrder_const {γ : ℝ} {gradF : E → E}
    {xStar : E} {I : Set ℝ} (hI : I.Nonempty) :
    IsGradientFlowTrajectory gradF (fun _ ↦ xStar) I ↔
      IsHBODEFirstOrder γ gradF (fun _ ↦ xStar) (fun _ ↦ 0) I := by
  rw [isGradientFlowTrajectory_const_iff hI, isHBODEFirstOrder_const_iff hI]

/-- A curve $h : \mathbb{R} \to E$ is a trajectory of the second-order Heavy Ball Neural ODE
(HBNODE) $\frac{d^2 h(t)}{dt^2} + \gamma \frac{dh(t)}{dt} = f(h(t), t, \theta)$ on $I$. -/
def IsHBNODESecondOrder (γ : ℝ) (f : E → ℝ → Θ → E) (θ : Θ) (h : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, DifferentiableAt ℝ h t ∧ HasDerivAt (deriv h) (-γ • deriv h t + f (h t) t θ) t

theorem isHBNODESecondOrder_def (γ : ℝ) (f : E → ℝ → Θ → E) (θ : Θ) (h : ℝ → E) (I : Set ℝ) :
    IsHBNODESecondOrder γ f θ h I =
      ∀ t ∈ I, DifferentiableAt ℝ h t ∧ HasDerivAt (deriv h) (-γ • deriv h t + f (h t) t θ) t := by
  rfl

@[simp, grind =]
theorem isHBNODESecondOrder_iff (γ : ℝ) (f : E → ℝ → Θ → E) (θ : Θ) (h : ℝ → E) (I : Set ℝ) :
    IsHBNODESecondOrder γ f θ h I ↔
      ∀ t ∈ I, DifferentiableAt ℝ h t ∧ HasDerivAt (deriv h) (-γ • deriv h t + f (h t) t θ) t :=
  Iff.rfl

/-- A pair of curves $(h, m)$ is a trajectory of the first-order Heavy Ball Neural ODE (HBNODE)
system $\frac{dh(t)}{dt} = m(t)$, $\frac{dm(t)}{dt} = -\gamma m(t) + f(h(t), t, \theta)$ on $I$. -/
def IsHBNODEFirstOrder (γ : ℝ) (f : E → ℝ → Θ → E) (θ : Θ) (h m : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt h (m t) t ∧ HasDerivAt m (-γ • m t + f (h t) t θ) t

theorem isHBNODEFirstOrder_def (γ : ℝ) (f : E → ℝ → Θ → E) (θ : Θ) (h m : ℝ → E) (I : Set ℝ) :
    IsHBNODEFirstOrder γ f θ h m I =
      ∀ t ∈ I, HasDerivAt h (m t) t ∧ HasDerivAt m (-γ • m t + f (h t) t θ) t := by rfl

@[simp, grind =]
theorem isHBNODEFirstOrder_iff (γ : ℝ) (f : E → ℝ → Θ → E) (θ : Θ) (h m : ℝ → E) (I : Set ℝ) :
    IsHBNODEFirstOrder γ f θ h m I ↔
      ∀ t ∈ I, HasDerivAt h (m t) t ∧ HasDerivAt m (-γ • m t + f (h t) t θ) t := Iff.rfl

/-- On any time domain $I$, $(h, h')$ satisfies the first-order HBNODE system if and only if $h$
satisfies the second-order HBNODE. -/
theorem isHBNODEFirstOrder_deriv_iff_isHBNODESecondOrder (γ : ℝ) (f : E → ℝ → Θ → E) (θ : Θ)
    (h : ℝ → E) (I : Set ℝ) :
    IsHBNODEFirstOrder γ f θ h (deriv h) I ↔ IsHBNODESecondOrder γ f θ h I :=
  ⟨fun htraj t ht ↦ ⟨(htraj t ht).1.differentiableAt, (htraj t ht).2⟩,
    fun htraj t ht ↦ ⟨(htraj t ht).1.hasDerivAt, (htraj t ht).2⟩⟩

/-- On any open time domain $I \subseteq \mathbb{R}$, a pair $(h, m)$ satisfies the first-order
HBNODE system on $I$ if and only if $m = h'$ on $I$ and $h$ satisfies the second-order HBNODE on
$I$. -/
theorem isHBNODEFirstOrder_iff_isHBNODESecondOrder_of_isOpen (γ : ℝ) (f : E → ℝ → Θ → E)
    (θ : Θ) (h m : ℝ → E) {I : Set ℝ} (hI : IsOpen I) :
    IsHBNODEFirstOrder γ f θ h m I ↔
      Set.EqOn m (deriv h) I ∧ IsHBNODESecondOrder γ f θ h I := by
  constructor
  · intro htraj
    have hm : Set.EqOn m (deriv h) I := fun t ht ↦ ((htraj t ht).1.deriv).symm
    refine ⟨hm, fun t ht ↦ ⟨(htraj t ht).1.differentiableAt, ?_⟩⟩
    have heq : deriv h =ᶠ[𝓝 t] m := (hI.eventually_mem ht).mono fun s hs ↦ (hm hs).symm
    simpa only [hm ht] using (htraj t ht).2.congr_of_eventuallyEq heq
  · rintro ⟨hm, htraj⟩ t ht
    refine ⟨by rw [hm ht]; exact (htraj t ht).1.hasDerivAt, ?_⟩
    have heq : m =ᶠ[𝓝 t] deriv h := (hI.eventually_mem ht).mono fun s hs ↦ hm hs
    simpa only [← hm ht] using (htraj t ht).2.congr_of_eventuallyEq heq

/-- Global equivalence between the first-order HBNODE system and the second-order HBNODE on
$\mathbb{R}$. -/
theorem isHBNODEFirstOrder_iff_isHBNODESecondOrder (γ : ℝ) (f : E → ℝ → Θ → E) (θ : Θ)
    (h m : ℝ → E) :
    IsHBNODEFirstOrder γ f θ h m Set.univ ↔
      m = deriv h ∧ IsHBNODESecondOrder γ f θ h Set.univ := by
  rw [isHBNODEFirstOrder_iff_isHBNODESecondOrder_of_isOpen γ f θ h m isOpen_univ,
    Set.eqOn_univ]

/-- Parameterizing the vector field as $f(x, t, \theta) = -\nabla F(x)$ recovers the classical
first-order Heavy Ball ODE from the first-order HBNODE system. -/
theorem isHBODE_iff_isHBNODE_neg_grad (γ : ℝ) (gradF : E → E) (x m : ℝ → E) (I : Set ℝ) :
    IsHBODEFirstOrder γ gradF x m I ↔
      IsHBNODEFirstOrder γ (fun v _ (_ : Unit) ↦ -gradF v) () x m I := by
  simp only [IsHBODEFirstOrder, IsHBNODEFirstOrder, sub_eq_add_neg]

/-- A pair of curves $(h, m)$ is a trajectory of the Generalized Heavy Ball Neural ODE (GHBNODE)
system $\frac{dh(t)}{dt} = \sigma(m(t))$,
$\frac{dm(t)}{dt} = -\gamma m(t) + f(h(t), t, \theta) - \xi h(t)$ on $I$. -/
def IsGHBNODEFirstOrder (γ ξ : ℝ) (σ : E → E) (f : E → ℝ → Θ → E) (θ : Θ) (h m : ℝ → E)
    (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt h (σ (m t)) t ∧ HasDerivAt m (-γ • m t + f (h t) t θ - ξ • h t) t

theorem isGHBNODEFirstOrder_def (γ ξ : ℝ) (σ : E → E) (f : E → ℝ → Θ → E) (θ : Θ)
    (h m : ℝ → E) (I : Set ℝ) :
    IsGHBNODEFirstOrder γ ξ σ f θ h m I =
      ∀ t ∈ I, HasDerivAt h (σ (m t)) t ∧ HasDerivAt m (-γ • m t + f (h t) t θ - ξ • h t) t := by
  rfl

@[simp, grind =]
theorem isGHBNODEFirstOrder_iff (γ ξ : ℝ) (σ : E → E) (f : E → ℝ → Θ → E) (θ : Θ)
    (h m : ℝ → E) (I : Set ℝ) :
    IsGHBNODEFirstOrder γ ξ σ f θ h m I ↔
      ∀ t ∈ I, HasDerivAt h (σ (m t)) t ∧ HasDerivAt m (-γ • m t + f (h t) t θ - ξ • h t) t :=
  Iff.rfl

/-- HBNODE is the special case of GHBNODE with skip-connection parameter $\xi = 0$ and identity
activation $\sigma = \mathrm{id}$. -/
@[grind =]
theorem isGHBNODEFirstOrder_zero_id_iff_isHBNODEFirstOrder (γ : ℝ) (f : E → ℝ → Θ → E) (θ : Θ)
    (h m : ℝ → E) (I : Set ℝ) :
    IsGHBNODEFirstOrder γ 0 id f θ h m I ↔ IsHBNODEFirstOrder γ f θ h m I := by
  simp [IsGHBNODEFirstOrder, IsHBNODEFirstOrder]

/-- When the gating activation $\sigma$ in a GHBNODE is uniformly bounded in norm by $M$
(for instance via `hardTanh` or `tanh`), the hidden state displacement $\|h(T) - h(t_0)\|$ is
bounded linearly by $M (T - t_0)$, preventing finite-time blow-up of $h(t)$. -/
theorem ghbnode_norm_sub_le_of_bounded_activation {γ ξ M t₀ T : ℝ} {σ : E → E}
    {f : E → ℝ → Θ → E} {θ : Θ} {h m : ℝ → E}
    (htraj : IsGHBNODEFirstOrder γ ξ σ f θ h m (Set.Icc t₀ T))
    (hσ : ∀ v : E, ‖σ v‖ ≤ M) (ht : t₀ ≤ T) :
    ‖h T - h t₀‖ ≤ M * (T - t₀) := by
  have hmv := (convex_Icc t₀ T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht_mem ↦ (htraj t ht_mem).1.hasDerivWithinAt) (fun t _ ↦ hσ (m t))
    (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  have hnorm_t : ‖T - t₀‖ = T - t₀ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht)]
  rwa [hnorm_t] at hmv

/-- Under a uniformly bounded gating activation $\|\sigma(v)\| \le M$, the hidden state norm of a
GHBNODE trajectory satisfies $\|h(T)\| \le \|h(t_0)\| + M (T - t_0)$ for all $T \ge t_0$. -/
theorem ghbnode_norm_le_of_bounded_activation {γ ξ M t₀ T : ℝ} {σ : E → E}
    {f : E → ℝ → Θ → E} {θ : Θ} {h m : ℝ → E}
    (htraj : IsGHBNODEFirstOrder γ ξ σ f θ h m (Set.Icc t₀ T))
    (hσ : ∀ v : E, ‖σ v‖ ≤ M) (ht : t₀ ≤ T) :
    ‖h T‖ ≤ ‖h t₀‖ + M * (T - t₀) := by
  have hsub := ghbnode_norm_sub_le_of_bounded_activation htraj hσ ht
  have htri : ‖h T‖ ≤ ‖h t₀‖ + ‖h T - h t₀‖ := by
    simpa [add_sub_cancel] using norm_add_le (h t₀) (h T - h t₀)
  linarith

end ContinuousDynamics

/-! ### Section 3.1: Damped Oscillator Mechanical Energy Dissipation along HBODE -/

section MechanicalEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The mechanical (Lyapunov) energy $E(t) = F(x(t)) + \frac{1}{2}\|m(t)\|^2$ of the Heavy Ball
damped oscillator system. -/
noncomputable def hbMechanicalEnergy (F : E → ℝ) (x m : ℝ → E) (t : ℝ) : ℝ :=
  F (x t) + (1 / 2 : ℝ) * ‖m t‖ ^ 2

omit [InnerProductSpace ℝ E] in
theorem hbMechanicalEnergy_def (F : E → ℝ) (x m : ℝ → E) (t : ℝ) :
    hbMechanicalEnergy F x m t = F (x t) + (1 / 2 : ℝ) * ‖m t‖ ^ 2 := by rfl

/-- Along any trajectory $(x, m)$ of the first-order Heavy Ball ODE system with objective $F$
satisfying the chain rule $\frac{d}{dt} F(x(t)) = \langle \nabla F(x(t)), m(t)\rangle$, the
mechanical energy satisfies $\frac{d}{dt} E(t) = -\gamma \|m(t)\|^2$. -/
theorem hbode_energy_deriv {γ : ℝ} {F : E → ℝ} {gradF : E → E} {x m : ℝ → E} {I : Set ℝ}
    (htraj : IsHBODEFirstOrder γ gradF x m I)
    (hF : ∀ t ∈ I, HasDerivAt (fun s ↦ F (x s)) ⟪gradF (x t), m t⟫_ℝ t)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (hbMechanicalEnergy F x m) (-γ * ‖m t‖ ^ 2) t := by
  have hm := (htraj t ht).2
  have hkin : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖m s‖ ^ 2)
      ((1 / 2 : ℝ) * (⟪m t, -γ • m t - gradF (x t)⟫_ℝ + ⟪-γ • m t - gradF (x t), m t⟫_ℝ)) t := by
    have hnorm_eq : (fun s ↦ (1 / 2 : ℝ) * ‖m s‖ ^ 2) = fun s ↦ (1 / 2 : ℝ) * ⟪m s, m s⟫_ℝ :=
      funext fun s ↦ by rw [real_inner_self_eq_norm_sq]
    rw [hnorm_eq]
    exact (hm.inner ℝ hm).const_mul (1 / 2 : ℝ)
  have htotal : HasDerivAt (hbMechanicalEnergy F x m)
      (⟪gradF (x t), m t⟫_ℝ +
        (1 / 2 : ℝ) * (⟪m t, -γ • m t - gradF (x t)⟫_ℝ + ⟪-γ • m t - gradF (x t), m t⟫_ℝ)) t :=
    (hF t ht).add hkin
  convert htotal using 1
  rw [real_inner_comm (m t) (-γ • m t - gradF (x t)), real_inner_comm (m t) (gradF (x t)),
    inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

omit [InnerProductSpace ℝ E] in
/-- For non-negative damping $\gamma \ge 0$, the time derivative of the mechanical energy along an
HBODE trajectory is non-positive. -/
theorem hbode_energy_deriv_nonpos {γ : ℝ} (hγ : 0 ≤ γ) (v : E) :
    -γ * ‖v‖ ^ 2 ≤ 0 := by
  nlinarith [sq_nonneg ‖v‖]

/-- For non-negative damping $\gamma \ge 0$, the mechanical energy
$E(t) = F(x(t)) + \frac{1}{2}\|m(t)\|^2$ is non-increasing (antitone) along any HBODE trajectory
on a convex time domain $I$. -/
theorem hbode_energy_antitone {γ : ℝ} {F : E → ℝ} {gradF : E → E} {x m : ℝ → E} {I : Set ℝ}
    (hI : Convex ℝ I) (hγ : 0 ≤ γ)
    (htraj : IsHBODEFirstOrder γ gradF x m I)
    (hF : ∀ t ∈ I, HasDerivAt (fun s ↦ F (x s)) ⟪gradF (x t), m t⟫_ℝ t) :
    AntitoneOn (hbMechanicalEnergy F x m) I := by
  refine antitoneOn_of_deriv_nonpos hI
    (fun t ht ↦ (hbode_energy_deriv htraj hF ht).continuousAt.continuousWithinAt)
    (fun t ht ↦
      (hbode_energy_deriv htraj hF (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_)
  rw [(hbode_energy_deriv htraj hF (interior_subset ht)).deriv]
  exact hbode_energy_deriv_nonpos hγ (m t)

end MechanicalEnergy

/-! ### Section 4: Benchmark Optimization Functions (Rosenbrock and Beale) -/

/-- The 2D Rosenbrock benchmark objective function
$F(x_0, x_1) = 100 (x_1 - x_0^2)^2 + (1 - x_0)^2$. -/
def rosenbrock (x : Fin 2 → ℝ) : ℝ :=
  100 * (x 1 - (x 0) ^ 2) ^ 2 + (1 - x 0) ^ 2

theorem rosenbrock_def (x : Fin 2 → ℝ) :
    rosenbrock x = 100 * (x 1 - (x 0) ^ 2) ^ 2 + (1 - x 0) ^ 2 := by rfl

/-- The analytic gradient
$\nabla F(x_0, x_1) = (-400 x_0 (x_1 - x_0^2) - 2(1 - x_0), 200(x_1 - x_0^2))$
of the Rosenbrock function. -/
def rosenbrockGrad (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(-400) * x 0 * (x 1 - (x 0) ^ 2) - 2 * (1 - x 0), 200 * (x 1 - (x 0) ^ 2)]

theorem rosenbrockGrad_def (x : Fin 2 → ℝ) :
    rosenbrockGrad x =
      ![(-400) * x 0 * (x 1 - (x 0) ^ 2) - 2 * (1 - x 0), 200 * (x 1 - (x 0) ^ 2)] := by rfl

/-- The unique global minimizer $x^* = (1, 1)$ of the Rosenbrock function. -/
def rosenbrockMin : Fin 2 → ℝ :=
  ![1, 1]

theorem rosenbrockMin_def : rosenbrockMin = ![1, 1] := by rfl

theorem rosenbrock_nonneg (x : Fin 2 → ℝ) : 0 ≤ rosenbrock x := by
  rw [rosenbrock_def]; positivity

@[simp, grind =]
theorem rosenbrock_rosenbrockMin : rosenbrock rosenbrockMin = 0 := by
  simp [rosenbrock, rosenbrockMin]

/-- The Rosenbrock function vanishes at $x$ if and only if $x = (1, 1)$. -/
theorem rosenbrock_eq_zero_iff (x : Fin 2 → ℝ) :
    rosenbrock x = 0 ↔ x = rosenbrockMin := by
  constructor
  · intro h
    rw [rosenbrock_def] at h
    have hsq0 : (1 - x 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 1 - (x 0) ^ 2), sq_nonneg (1 - x 0)]
    have hsq1 : (x 1 - (x 0) ^ 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 1 - (x 0) ^ 2), sq_nonneg (1 - x 0)]
    have hx0 : x 0 = 1 := by linarith [sq_eq_zero_iff.mp hsq0]
    have hx1 : x 1 = 1 := by nlinarith [sq_eq_zero_iff.mp hsq1]
    ext i; fin_cases i
    · simpa [rosenbrockMin] using hx0
    · simpa [rosenbrockMin] using hx1
  · rintro rfl; exact rosenbrock_rosenbrockMin

@[simp, grind =]
theorem rosenbrockGrad_rosenbrockMin : rosenbrockGrad rosenbrockMin = 0 := by
  ext i; fin_cases i <;> simp [rosenbrockGrad, rosenbrockMin]

/-- The Rosenbrock gradient vanishes at $x$ if and only if $x = (1, 1)$. -/
theorem rosenbrockGrad_eq_zero_iff (x : Fin 2 → ℝ) :
    rosenbrockGrad x = 0 ↔ x = rosenbrockMin := by
  constructor
  · intro h
    have h0 : rosenbrockGrad x 0 = 0 := congrFun h 0
    have h1 : rosenbrockGrad x 1 = 0 := congrFun h 1
    simp only [rosenbrockGrad, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0 h1
    have hdiff : x 1 - (x 0) ^ 2 = 0 := by linarith
    have hx0 : x 0 = 1 := by nlinarith
    have hx1 : x 1 = 1 := by nlinarith
    ext i; fin_cases i
    · simpa [rosenbrockMin] using hx0
    · simpa [rosenbrockMin] using hx1
  · rintro rfl; exact rosenbrockGrad_rosenbrockMin

/-- Partial derivative of the Rosenbrock function with respect to the first coordinate $x_0$. -/
theorem hasDerivAt_rosenbrock_coord₀ (x : Fin 2 → ℝ) :
    HasDerivAt (fun u : ℝ ↦ rosenbrock ![u, x 1]) (rosenbrockGrad x 0) (x 0) := by
  have hfun : (fun u : ℝ ↦ rosenbrock ![u, x 1]) =
      fun u : ℝ ↦ 100 * (x 1 - u ^ 2) ^ 2 + (1 - u) ^ 2 :=
    funext fun u ↦ by simp [rosenbrock]
  rw [hfun]
  have hu : HasDerivAt (fun u : ℝ ↦ u) 1 (x 0) := hasDerivAt_id (x 0)
  have h1 := (((hasDerivAt_const (x 0) (x 1)).fun_sub (hu.fun_pow 2)).fun_pow 2).const_mul 100
  have h2 := ((hasDerivAt_const (x 0) (1 : ℝ)).fun_sub hu).fun_pow 2
  convert h1.fun_add h2 using 1
  simp only [rosenbrockGrad, Matrix.cons_val_zero]; ring

/-- Partial derivative of the Rosenbrock function with respect to the second coordinate $x_1$. -/
theorem hasDerivAt_rosenbrock_coord₁ (x : Fin 2 → ℝ) :
    HasDerivAt (fun v : ℝ ↦ rosenbrock ![x 0, v]) (rosenbrockGrad x 1) (x 1) := by
  have hfun : (fun v : ℝ ↦ rosenbrock ![x 0, v]) =
      fun v : ℝ ↦ 100 * (v - (x 0) ^ 2) ^ 2 + (1 - x 0) ^ 2 :=
    funext fun v ↦ by simp [rosenbrock]
  rw [hfun]
  have hv : HasDerivAt (fun v : ℝ ↦ v) 1 (x 1) := hasDerivAt_id (x 1)
  have h1 := ((hv.fun_sub (hasDerivAt_const (x 1) ((x 0) ^ 2))).fun_pow 2).const_mul 100
  convert h1.fun_add (hasDerivAt_const (x 1) ((1 - x 0) ^ 2)) using 1
  simp only [rosenbrockGrad, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

/-- The global minimizer $x^* = (1, 1)$ with zero momentum is an equilibrium trajectory of the
first-order HBODE system for the Rosenbrock function. -/
theorem isHBODEFirstOrder_const_rosenbrockMin (γ : ℝ) :
    IsHBODEFirstOrder γ rosenbrockGrad (fun _ ↦ rosenbrockMin) (fun _ ↦ 0) Set.univ :=
  (isHBODEFirstOrder_const_iff Set.univ_nonempty).mpr rosenbrockGrad_rosenbrockMin

/-- The global minimizer $x^* = (1, 1)$ is an equilibrium trajectory of the gradient flow ODE for
the Rosenbrock function. -/
theorem isGradientFlowTrajectory_const_rosenbrockMin :
    IsGradientFlowTrajectory rosenbrockGrad (fun _ ↦ rosenbrockMin) Set.univ :=
  (isGradientFlowTrajectory_const_iff Set.univ_nonempty).mpr rosenbrockGrad_rosenbrockMin

/-- The 2D Beale benchmark objective function
$F(x_0, x_1) = (1.5 - x_0 + x_0 x_1)^2 + (2.25 - x_0 + x_0 x_1^2)^2 +
(2.625 - x_0 + x_0 x_1^3)^2$. -/
def beale (x : Fin 2 → ℝ) : ℝ :=
  (1.5 - x 0 + x 0 * x 1) ^ 2 +
    (2.25 - x 0 + x 0 * (x 1) ^ 2) ^ 2 +
    (2.625 - x 0 + x 0 * (x 1) ^ 3) ^ 2

theorem beale_def (x : Fin 2 → ℝ) :
    beale x =
      (1.5 - x 0 + x 0 * x 1) ^ 2 +
        (2.25 - x 0 + x 0 * (x 1) ^ 2) ^ 2 +
        (2.625 - x 0 + x 0 * (x 1) ^ 3) ^ 2 := by rfl

/-- The analytic gradient $\nabla F(x_0, x_1)$ of the Beale function. -/
def bealeGrad (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![2 * (1.5 - x 0 + x 0 * x 1) * (-1 + x 1) +
      2 * (2.25 - x 0 + x 0 * (x 1) ^ 2) * (-1 + (x 1) ^ 2) +
      2 * (2.625 - x 0 + x 0 * (x 1) ^ 3) * (-1 + (x 1) ^ 3),
    2 * x 0 * (1.5 - x 0 + x 0 * x 1) +
      4 * x 0 * x 1 * (2.25 - x 0 + x 0 * (x 1) ^ 2) +
      6 * x 0 * (x 1) ^ 2 * (2.625 - x 0 + x 0 * (x 1) ^ 3)]

theorem bealeGrad_def (x : Fin 2 → ℝ) :
    bealeGrad x =
      ![2 * (1.5 - x 0 + x 0 * x 1) * (-1 + x 1) +
          2 * (2.25 - x 0 + x 0 * (x 1) ^ 2) * (-1 + (x 1) ^ 2) +
          2 * (2.625 - x 0 + x 0 * (x 1) ^ 3) * (-1 + (x 1) ^ 3),
        2 * x 0 * (1.5 - x 0 + x 0 * x 1) +
          4 * x 0 * x 1 * (2.25 - x 0 + x 0 * (x 1) ^ 2) +
          6 * x 0 * (x 1) ^ 2 * (2.625 - x 0 + x 0 * (x 1) ^ 3)] := by rfl

/-- The unique global minimizer $x^* = (3, 0.5)$ of the Beale function. -/
def bealeMin : Fin 2 → ℝ := ![3, 0.5]

theorem bealeMin_def : bealeMin = ![3, 0.5] := by rfl

theorem beale_nonneg (x : Fin 2 → ℝ) : 0 ≤ beale x := by rw [beale_def]; positivity

@[simp, grind =]
theorem beale_bealeMin : beale bealeMin = 0 := by simp [beale, bealeMin]; norm_num

/-- The Beale function vanishes at $x$ if and only if $x = (3, 0.5)$. -/
theorem beale_eq_zero_iff (x : Fin 2 → ℝ) :
    beale x = 0 ↔ x = bealeMin := by
  constructor
  · intro h
    rw [beale_def] at h
    have hs1 := sq_nonneg (1.5 - x 0 + x 0 * x 1)
    have hs2 := sq_nonneg (2.25 - x 0 + x 0 * (x 1) ^ 2)
    have hs3 := sq_nonneg (2.625 - x 0 + x 0 * (x 1) ^ 3)
    have hr1 : 1.5 - x 0 + x 0 * x 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hr2 : 2.25 - x 0 + x 0 * (x 1) ^ 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hid : (2.25 - x 0 + x 0 * (x 1) ^ 2) -
        (1 + x 1) * (1.5 - x 0 + x 0 * x 1) = 0.75 - 1.5 * x 1 := by ring
    have hx1 : x 1 = 0.5 := by rw [hr1, hr2] at hid; linarith
    have hx0 : x 0 = 3 := by rw [hx1] at hr1; linarith
    ext i; fin_cases i
    · simpa [bealeMin] using hx0
    · simpa [bealeMin] using hx1
  · rintro rfl; exact beale_bealeMin

@[simp, grind =]
theorem bealeGrad_bealeMin : bealeGrad bealeMin = 0 := by
  ext i; fin_cases i <;> · simp [bealeGrad, bealeMin]; norm_num

/-- Partial derivative of the Beale function with respect to the first coordinate $x_0$. -/
theorem hasDerivAt_beale_coord₀ (x : Fin 2 → ℝ) :
    HasDerivAt (fun u : ℝ ↦ beale ![u, x 1]) (bealeGrad x 0) (x 0) := by
  have hfun : (fun u : ℝ ↦ beale ![u, x 1]) = fun u : ℝ ↦
      (1.5 - u + u * x 1) ^ 2 + (2.25 - u + u * (x 1) ^ 2) ^ 2 +
        (2.625 - u + u * (x 1) ^ 3) ^ 2 :=
    funext fun u ↦ by simp [beale]
  rw [hfun]
  have hu : HasDerivAt (fun u : ℝ ↦ u) 1 (x 0) := hasDerivAt_id (x 0)
  have h1 := ((hasDerivAt_const (x 0) (1.5 : ℝ)).fun_sub hu).fun_add (hu.mul_const (x 1))
  have h2 := ((hasDerivAt_const (x 0) (2.25 : ℝ)).fun_sub hu).fun_add (hu.mul_const ((x 1) ^ 2))
  have h3 := ((hasDerivAt_const (x 0) (2.625 : ℝ)).fun_sub hu).fun_add (hu.mul_const ((x 1) ^ 3))
  convert ((h1.fun_pow 2).fun_add (h2.fun_pow 2)).fun_add (h3.fun_pow 2) using 1
  simp only [bealeGrad, Matrix.cons_val_zero]; ring

/-- Partial derivative of the Beale function with respect to the second coordinate $x_1$. -/
theorem hasDerivAt_beale_coord₁ (x : Fin 2 → ℝ) :
    HasDerivAt (fun v : ℝ ↦ beale ![x 0, v]) (bealeGrad x 1) (x 1) := by
  have hfun : (fun v : ℝ ↦ beale ![x 0, v]) = fun v : ℝ ↦
      (1.5 - x 0 + x 0 * v) ^ 2 + (2.25 - x 0 + x 0 * v ^ 2) ^ 2 +
        (2.625 - x 0 + x 0 * v ^ 3) ^ 2 :=
    funext fun v ↦ by simp [beale]
  rw [hfun]
  have hv : HasDerivAt (fun v : ℝ ↦ v) 1 (x 1) := hasDerivAt_id (x 1)
  have h1 := (hasDerivAt_const (x 1) (1.5 - x 0)).fun_add (hv.const_mul (x 0))
  have h2 := (hasDerivAt_const (x 1) (2.25 - x 0)).fun_add ((hv.fun_pow 2).const_mul (x 0))
  have h3 := (hasDerivAt_const (x 1) (2.625 - x 0)).fun_add ((hv.fun_pow 3).const_mul (x 0))
  convert ((h1.fun_pow 2).fun_add (h2.fun_pow 2)).fun_add (h3.fun_pow 2) using 1
  simp only [bealeGrad, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

/-- The global minimizer $x^* = (3, 0.5)$ with zero momentum is an equilibrium trajectory of the
first-order HBODE system for the Beale function. -/
theorem isHBODEFirstOrder_const_bealeMin (γ : ℝ) :
    IsHBODEFirstOrder γ bealeGrad (fun _ ↦ bealeMin) (fun _ ↦ 0) Set.univ :=
  (isHBODEFirstOrder_const_iff Set.univ_nonempty).mpr bealeGrad_bealeMin

/-- The global minimizer $x^* = (3, 0.5)$ is an equilibrium trajectory of the gradient flow ODE for
the Beale function. -/
theorem isGradientFlowTrajectory_const_bealeMin :
    IsGradientFlowTrajectory bealeGrad (fun _ ↦ bealeMin) Set.univ :=
  (isGradientFlowTrajectory_const_iff Set.univ_nonempty).mpr bealeGrad_bealeMin

end Papers.arxiv_2110_04840
