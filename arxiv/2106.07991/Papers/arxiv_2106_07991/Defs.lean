module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Xuan Liu, Xiaoming Yuan,
   Shangzhi Zeng, Jin Zhang, "A Value-Function-based Interior-point Method for Non-convex
   Bi-level Optimization", arXiv:2106.07991, https://arxiv.org/abs/2106.07991. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Convex.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Core Definitions for the Bi-level Value-Function-based Interior-point Method (BVFIM)

Foundational definitions for the optimistic bi-level optimization problem, value-function
reformulation, quadratic regularization of the lower-level objective, log-barrier smooth
approximation, epiconvergence, locally uniform level-boundedness, standing assumptions, and
first-order iterative schemes from Liu, Liu, Yuan, Zeng, and Zhang (`arXiv:2106.07991`).

## Main declarations

- **Value functions and solution sets**: `llSolSet`, `llValue`, `llValueEReal`, `bilevelValue`,
  `regLLObj`, `regLLValue`, `regLLValueEReal`, `barrierObj`, `barrierValue`,
  `constrainedBarrierValue`, `relaxedValue`.
- **Epiconvergence and regularity predicates**: `indicatorEReal`, `Epiconverges`,
  `IsLevelBoundedLocallyUniformlyAt`, `IsLevelBoundedLocallyUniformlyOn`,
  `IsLocallyUniformlyBoundedBelowOn`, `BVFIMStandingAssumptions`, `BVFIParameterSeq`.
- **Algorithmic updates**: `egbmIterate`, `bvfiZStep`, `bvfiYStep`, `bvfiGradApprox`,
  `bvfiOuterStep`, `bvfiOuterIterate`.

## Source correspondence

Corresponds to `BIM0611.tex`:
- Section 1 & Section 2: `llSolSet`, `bilevelValue`, `egbmIterate`.
- Section 3: `llValue`, `regLLObj`,
  `regLLValue`, `barrierObj`, `barrierValue`, `bvfiZStep`, `bvfiYStep`, `bvfiGradApprox`,
  `bvfiOuterStep`, `bvfiOuterIterate`.
- Section 4:
  `indicatorEReal`, `Epiconverges`, `IsLevelBoundedLocallyUniformlyAt`,
  `IsLevelBoundedLocallyUniformlyOn`, `BVFIMStandingAssumptions`, `relaxedValue`.

## Formalization Notes

Proposition 2 and Theorem 1 in `arXiv:2106.07991` require
control of large positive slacks $f^*_\mu(x) - f(x, y) > 1$ when only the upper-level objective $F$
(and not $f$) is locally uniformly level-bounded; see `README.md#formalization-notes` and
`IsLocallyUniformlyBoundedBelowOn` / `constrainedBarrierValue`.
-/

public section

namespace Papers.arxiv_2106_07991

open Filter Topology

section ValueFunctions

variable {m n : ℕ}

/-- The lower-level optimal solution set $\mathcal{S}(x) = \arg\min_{y \in \mathbb{R}^n} f(x, y)$
for upper-level parameter $x \in \mathbb{R}^m$. -/
@[nolint defsWithUnderscore]
def llSolSet (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | IsMinOn (fun y' ↦ f (x, y')) Set.univ y}

lemma llSolSet_def (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    llSolSet f x = {y | IsMinOn (fun y' ↦ f (x, y')) Set.univ y} := by
  unfold llSolSet; rfl

@[simp, grind =]
lemma mem_llSolSet_iff {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ llSolSet f x ↔ ∀ y' : EuclideanSpace ℝ (Fin n), f (x, y) ≤ f (x, y') := by
  simp [llSolSet, IsMinOn, IsMinFilter]

/-- The real-valued lower-level value function $f^*(x) = \inf_{y \in \mathbb{R}^n} f(x, y)$. -/
@[nolint defsWithUnderscore]
noncomputable def llValue (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⨅ y : EuclideanSpace ℝ (Fin n), f (x, y)

lemma llValue_def (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    llValue f x = ⨅ y : EuclideanSpace ℝ (Fin n), f (x, y) := by
  unfold llValue; rfl

/-- The extended-real-valued lower-level value function $f^*(x)$ in $\overline{\mathbb{R}}$. -/
@[nolint defsWithUnderscore]
noncomputable def llValueEReal (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EReal :=
  ⨅ y : EuclideanSpace ℝ (Fin n), (f (x, y) : EReal)

lemma llValueEReal_def (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    llValueEReal f x = ⨅ y : EuclideanSpace ℝ (Fin n), (f (x, y) : EReal) := by
  unfold llValueEReal; rfl

lemma bddBelow_range_of_llSolSet_nonempty
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hS : (llSolSet f x).Nonempty) :
    BddBelow (Set.range fun y ↦ f (x, y)) := by
  rcases hS with ⟨y₀, hy₀⟩
  refine ⟨f (x, y₀), ?_⟩
  rintro _ ⟨y, rfl⟩
  exact mem_llSolSet_iff.mp hy₀ y

lemma llValue_le {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hb : BddBelow (Set.range fun y ↦ f (x, y)))
    (y : EuclideanSpace ℝ (Fin n)) :
    llValue f x ≤ f (x, y) :=
  ciInf_le hb y

lemma llValue_eq_of_mem_llSolSet
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ llSolSet f x) :
    llValue f x = f (x, y) := by
  have hb : BddBelow (Set.range fun y' ↦ f (x, y')) :=
    bddBelow_range_of_llSolSet_nonempty ⟨y, hy⟩
  exact le_antisymm (ciInf_le hb y) (le_ciInf fun y' ↦ mem_llSolSet_iff.mp hy y')

lemma mem_llSolSet_iff_le_llValue
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hb : BddBelow (Set.range fun y ↦ f (x, y)))
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ llSolSet f x ↔ f (x, y) ≤ llValue f x := by
  rw [mem_llSolSet_iff]
  refine ⟨fun h ↦ le_ciInf h, fun h y' ↦ h.trans (ciInf_le hb y')⟩

lemma llValueEReal_eq_coe
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hb : BddBelow (Set.range fun y ↦ f (x, y))) :
    llValueEReal f x = (llValue f x : EReal) := by
  apply le_antisymm
  · cases h : llValueEReal f x with
    | bot => exact bot_le
    | top =>
      exfalso
      have hle : llValueEReal f x ≤ (f (x, 0) : EReal) := iInf_le _ 0
      rw [h] at hle
      simp at hle
    | coe a =>
      rw [EReal.coe_le_coe_iff]
      refine le_ciInf fun y ↦ ?_
      have hle : llValueEReal f x ≤ (f (x, y) : EReal) := iInf_le _ y
      rw [h, EReal.coe_le_coe_iff] at hle
      exact hle
  · rw [llValueEReal, le_iInf_iff]
    intro y
    exact EReal.coe_le_coe_iff.mpr (ciInf_le hb y)

/-- The optimistic bi-level value function $\varphi(x) = \inf_{y \in \mathcal{S}(x)} F(x, y)$
in $\overline{\mathbb{R}}$. -/
@[nolint defsWithUnderscore]
noncomputable def bilevelValue (F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EReal :=
  ⨅ y ∈ llSolSet f x, (F (x, y) : EReal)

lemma bilevelValue_def (F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    bilevelValue F f x = ⨅ y ∈ llSolSet f x, (F (x, y) : EReal) := by
  unfold bilevelValue; rfl

lemma bilevelValue_le_of_mem_llSolSet
    {F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ llSolSet f x) :
    bilevelValue F f x ≤ (F (x, y) : EReal) :=
  biInf_le (fun y' ↦ (F (x, y') : EReal)) hy

/-- The quadratically regularized lower-level objective
$f(x, y) + \frac{\mu_1}{2} \|y\|^2 + \mu_2$. -/
@[nolint defsWithUnderscore]
noncomputable def regLLObj (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f (x, y) + (μ.1 / 2) * ‖y‖ ^ 2 + μ.2

lemma regLLObj_def (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    regLLObj f μ x y = f (x, y) + (μ.1 / 2) * ‖y‖ ^ 2 + μ.2 := by
  unfold regLLObj; rfl

/-- The regularized lower-level value function
$f^*_\mu(x) = \inf_{y \in \mathbb{R}^n} \left(f(x, y) + \frac{\mu_1}{2} \|y\|^2 + \mu_2\right)$. -/
@[nolint defsWithUnderscore]
noncomputable def regLLValue (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⨅ y : EuclideanSpace ℝ (Fin n), regLLObj f μ x y

lemma regLLValue_def (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    regLLValue f μ x = ⨅ y : EuclideanSpace ℝ (Fin n), regLLObj f μ x y := by
  unfold regLLValue; rfl

/-- The extended-real-valued regularized lower-level value function $f^*_\mu(x)$
in $\overline{\mathbb{R}}$. -/
@[nolint defsWithUnderscore]
noncomputable def regLLValueEReal (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin m)) : EReal :=
  ⨅ y : EuclideanSpace ℝ (Fin n), (regLLObj f μ x y : EReal)

lemma regLLValueEReal_def (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    regLLValueEReal f μ x = ⨅ y : EuclideanSpace ℝ (Fin n), (regLLObj f μ x y : EReal) := by
  unfold regLLValueEReal; rfl

lemma bddBelow_range_regLLObj
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hb : BddBelow (Set.range fun y ↦ f (x, y)))
    {μ : ℝ × ℝ} (hμ₁ : 0 ≤ μ.1) :
    BddBelow (Set.range (regLLObj f μ x)) := by
  rcases hb with ⟨M, hM⟩
  refine ⟨M + μ.2, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hfy : M ≤ f (x, y) := hM ⟨y, rfl⟩
  have hquad : 0 ≤ (μ.1 / 2) * ‖y‖ ^ 2 := by positivity
  simp only [regLLObj]
  linarith

lemma regLLValue_le {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : ℝ × ℝ} {x : EuclideanSpace ℝ (Fin m)} (hb : BddBelow (Set.range (regLLObj f μ x)))
    (y : EuclideanSpace ℝ (Fin n)) :
    regLLValue f μ x ≤ regLLObj f μ x y :=
  ciInf_le hb y

lemma llValue_add_le_regLLValue
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hb : BddBelow (Set.range fun y ↦ f (x, y)))
    {μ : ℝ × ℝ} (hμ₁ : 0 ≤ μ.1) :
    llValue f x + μ.2 ≤ regLLValue f μ x := by
  have hbReg : BddBelow (Set.range (regLLObj f μ x)) := bddBelow_range_regLLObj hb hμ₁
  refine le_ciInf fun y ↦ ?_
  have hfy : llValue f x ≤ f (x, y) := llValue_le hb y
  have hquad : 0 ≤ (μ.1 / 2) * ‖y‖ ^ 2 := by positivity
  simp only [regLLObj]
  linarith

lemma regLLValueEReal_eq_coe
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hb : BddBelow (Set.range fun y ↦ f (x, y)))
    {μ : ℝ × ℝ} (hμ₁ : 0 ≤ μ.1) :
    regLLValueEReal f μ x = (regLLValue f μ x : EReal) := by
  have hbReg : BddBelow (Set.range (regLLObj f μ x)) := bddBelow_range_regLLObj hb hμ₁
  apply le_antisymm
  · cases h : regLLValueEReal f μ x with
    | bot => exact bot_le
    | top =>
      exfalso
      have hle : regLLValueEReal f μ x ≤ (regLLObj f μ x 0 : EReal) := iInf_le _ 0
      rw [h] at hle
      simp at hle
    | coe a =>
      rw [EReal.coe_le_coe_iff]
      refine le_ciInf fun y ↦ ?_
      have hle : regLLValueEReal f μ x ≤ (regLLObj f μ x y : EReal) := iInf_le _ y
      rw [h, EReal.coe_le_coe_iff] at hle
      exact hle
  · rw [regLLValueEReal, le_iInf_iff]
    intro y
    exact EReal.coe_le_coe_iff.mpr (ciInf_le hbReg y)

lemma sub_regLLValue_pos_of_mem_llSolSet
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ llSolSet f x) {μ : ℝ × ℝ} (hμ₁ : 0 ≤ μ.1) (hμ₂ : 0 < μ.2) :
    μ.2 ≤ regLLValue f μ x - f (x, y) ∧ f (x, y) < regLLValue f μ x := by
  have hb : BddBelow (Set.range fun y' ↦ f (x, y')) :=
    bddBelow_range_of_llSolSet_nonempty ⟨y, hy⟩
  have hle : llValue f x + μ.2 ≤ regLLValue f μ x := llValue_add_le_regLLValue hb hμ₁
  rw [llValue_eq_of_mem_llSolSet hy] at hle
  exact ⟨by linarith, by linarith⟩

/-- The log-barrier penalized objective
$F(x, y) + \frac{\theta}{2} \|y\|^2 - \tau \ln(f^*_\mu(x) - f(x, y))$ on the strict interior
domain $f(x, y) < f^*_\mu(x)$. -/
@[nolint defsWithUnderscore]
noncomputable def barrierObj (F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ × ℝ) (θ τ : ℝ) (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  F (x, y) + (θ / 2) * ‖y‖ ^ 2 - τ * Real.log (regLLValue f μ x - f (x, y))

lemma barrierObj_def (F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ × ℝ) (θ τ : ℝ) (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    barrierObj F f μ θ τ x y =
      F (x, y) + (θ / 2) * ‖y‖ ^ 2 - τ * Real.log (regLLValue f μ x - f (x, y)) := by
  unfold barrierObj; rfl

/-- The smoothed log-barrier value function
$\varphi_{\mu,\theta,\tau}(x) = \inf_{y : f(x, y) < f^*_\mu(x)}
\left(F(x, y) + \frac{\theta}{2} \|y\|^2 - \tau \ln(f^*_\mu(x) - f(x, y))\right)$
in $\overline{\mathbb{R}}$. -/
@[nolint defsWithUnderscore]
noncomputable def barrierValue (F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ × ℝ) (θ τ : ℝ) (x : EuclideanSpace ℝ (Fin m)) : EReal :=
  ⨅ (y : EuclideanSpace ℝ (Fin n)) (_ : f (x, y) < regLLValue f μ x),
    (barrierObj F f μ θ τ x y : EReal)

lemma barrierValue_def (F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ × ℝ) (θ τ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    barrierValue F f μ θ τ x =
      ⨅ (y : EuclideanSpace ℝ (Fin n)) (_ : f (x, y) < regLLValue f μ x),
        (barrierObj F f μ θ τ x y : EReal) := by
  unfold barrierValue; rfl

lemma barrierValue_le {F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : ℝ × ℝ} {θ τ : ℝ} {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hy : f (x, y) < regLLValue f μ x) :
    barrierValue F f μ θ τ x ≤ (barrierObj F f μ θ τ x y : EReal) :=
  iInf₂_le y hy

/-- The slack-restricted log-barrier value function enforcing
$-1 \le f(x, y) - f^*_\mu(x) < 0$, used in the sharp repair of Proposition 2 and Theorem 1. -/
@[nolint defsWithUnderscore]
noncomputable def constrainedBarrierValue
    (F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ × ℝ) (θ τ : ℝ) (x : EuclideanSpace ℝ (Fin m)) : EReal :=
  ⨅ (y : EuclideanSpace ℝ (Fin n))
    (_ : -1 ≤ f (x, y) - regLLValue f μ x ∧ f (x, y) < regLLValue f μ x),
    (barrierObj F f μ θ τ x y : EReal)

lemma constrainedBarrierValue_def
    (F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ × ℝ) (θ τ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    constrainedBarrierValue F f μ θ τ x =
      ⨅ (y : EuclideanSpace ℝ (Fin n))
        (_ : -1 ≤ f (x, y) - regLLValue f μ x ∧ f (x, y) < regLLValue f μ x),
        (barrierObj F f μ θ τ x y : EReal) := by
  unfold constrainedBarrierValue; rfl

/-- The relaxed value function
$\psi_\mu(x) = \inf \{ F(x, y) \mid -1 \le f(x, y) - f^*_\mu(x) \le 0 \}$ in
$\overline{\mathbb{R}}$. -/
@[nolint defsWithUnderscore]
noncomputable def relaxedValue (F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin m)) : EReal :=
  ⨅ (y : EuclideanSpace ℝ (Fin n))
    (_ : -1 ≤ f (x, y) - regLLValue f μ x ∧ f (x, y) - regLLValue f μ x ≤ 0),
    (F (x, y) : EReal)

lemma relaxedValue_def (F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    relaxedValue F f μ x =
      ⨅ (y : EuclideanSpace ℝ (Fin n))
        (_ : -1 ≤ f (x, y) - regLLValue f μ x ∧ f (x, y) - regLLValue f μ x ≤ 0),
        (F (x, y) : EReal) := by
  unfold relaxedValue; rfl

end ValueFunctions

section EpiconvergenceAndAssumptions

/-- Extended-real-valued indicator function $\delta_{\mathcal{X}}(x)$ equal to $0$ on $\mathcal{X}$
and $+\infty$ outside $\mathcal{X}$. -/
@[nolint defsWithUnderscore]
noncomputable def indicatorEReal {α : Type*} (X : Set α) (x : α) : EReal := by
  classical exact if x ∈ X then 0 else ⊤

@[simp, grind =]
lemma indicatorEReal_of_mem {α : Type*} {X : Set α} {x : α} (hx : x ∈ X) :
    indicatorEReal X x = 0 := by
  classical simp [indicatorEReal, hx]

@[simp, grind =]
lemma indicatorEReal_of_notMem {α : Type*} {X : Set α} {x : α} (hx : x ∉ X) :
    indicatorEReal X x = ⊤ := by
  classical simp [indicatorEReal, hx]

/-- Convex-analytic sum $\varphi(x) + \delta_{\mathcal{X}}(x)$ equal to $\varphi(x)$ for
$x \in \mathcal{X}$ and $+\infty$ outside $\mathcal{X}$. -/
@[nolint defsWithUnderscore]
noncomputable def addIndicatorEReal {α : Type*} (X : Set α) (φ : α → EReal) (x : α) : EReal := by
  classical exact if x ∈ X then φ x else ⊤

@[simp, grind =]
lemma addIndicatorEReal_of_mem {α : Type*} {X : Set α} {φ : α → EReal} {x : α} (hx : x ∈ X) :
    addIndicatorEReal X φ x = φ x := by
  classical simp [addIndicatorEReal, hx]

@[simp, grind =]
lemma addIndicatorEReal_of_notMem {α : Type*} {X : Set α} {φ : α → EReal} {x : α} (hx : x ∉ X) :
    addIndicatorEReal X φ x = ⊤ := by
  classical simp [addIndicatorEReal, hx]

/-- Sequential epiconvergence $\varphi_k \xrightarrow{e} \varphi$ of extended-real-valued
functions (Definition 1, `BIM0611.tex:358–374`; Bonnans–Shapiro p. 41). -/
@[nolint defsWithUnderscore]
def Epiconverges {α : Type*} [TopologicalSpace α] (φSeq : ℕ → α → EReal) (φ : α → EReal) : Prop :=
  ∀ x : α,
    (∀ xSeq : ℕ → α, Tendsto xSeq atTop (𝓝 x) →
      φ x ≤ liminf (fun k ↦ φSeq k (xSeq k)) atTop) ∧
    (∃ xSeq : ℕ → α, Tendsto xSeq atTop (𝓝 x) ∧
      limsup (fun k ↦ φSeq k (xSeq k)) atTop ≤ φ x)

lemma epiconverges_def {α : Type*} [TopologicalSpace α] (φSeq : ℕ → α → EReal) (φ : α → EReal) :
    Epiconverges φSeq φ ↔
      ∀ x : α,
        (∀ xSeq : ℕ → α, Tendsto xSeq atTop (𝓝 x) →
          φ x ≤ liminf (fun k ↦ φSeq k (xSeq k)) atTop) ∧
        (∃ xSeq : ℕ → α, Tendsto xSeq atTop (𝓝 x) ∧
          limsup (fun k ↦ φSeq k (xSeq k)) atTop ≤ φ x) := Iff.rfl

variable {m n : ℕ}

/-- Local uniform level-boundedness of $g(x, y)$ in $y$ at $\bar{x} \in \mathcal{X}$:
for every $c \in \mathbb{R}$, there exist $\delta > 0$ and a bounded set $B \subseteq \mathbb{R}^n$
such that $\{y \mid g(x, y) \le c\} \subseteq B$ for all $x \in B_\delta(\bar{x}) \cap
\mathcal{X}$. -/
@[nolint defsWithUnderscore]
def IsLevelBoundedLocallyUniformlyAt
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin m))) (xBar : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ c : ℝ, ∃ δ > 0, ∃ B : Set (EuclideanSpace ℝ (Fin n)),
    Bornology.IsBounded B ∧
      ∀ x ∈ Metric.ball xBar δ ∩ X, ∀ y : EuclideanSpace ℝ (Fin n), g (x, y) ≤ c → y ∈ B

lemma isLevelBoundedLocallyUniformlyAt_def
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin m))) (xBar : EuclideanSpace ℝ (Fin m)) :
    IsLevelBoundedLocallyUniformlyAt g X xBar ↔
      ∀ c : ℝ, ∃ δ > 0, ∃ B : Set (EuclideanSpace ℝ (Fin n)),
        Bornology.IsBounded B ∧
          ∀ x ∈ Metric.ball xBar δ ∩ X, ∀ y : EuclideanSpace ℝ (Fin n), g (x, y) ≤ c → y ∈ B :=
  Iff.rfl

/-- Local uniform level-boundedness of $g(x, y)$ in $y$ across all $\bar{x} \in \mathcal{X}$. -/
@[nolint defsWithUnderscore]
def IsLevelBoundedLocallyUniformlyOn
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∀ xBar ∈ X, IsLevelBoundedLocallyUniformlyAt g X xBar

lemma isLevelBoundedLocallyUniformlyOn_def
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin m))) :
    IsLevelBoundedLocallyUniformlyOn g X ↔
      ∀ xBar ∈ X, IsLevelBoundedLocallyUniformlyAt g X xBar :=
  Iff.rfl

/-- Local uniform lower boundedness of $g(x, y)$ in $y$ near every $\bar{x} \in \mathcal{X}$:
for every $\bar{x} \in \mathcal{X}$, there exist $\delta > 0$ and $M \in \mathbb{R}$ such that
$M \le g(x, y)$ for all $x \in B_\delta(\bar{x}) \cap \mathcal{X}$ and $y \in \mathbb{R}^n$. -/
@[nolint defsWithUnderscore]
def IsLocallyUniformlyBoundedBelowOn
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∀ xBar ∈ X, ∃ δ > 0, ∃ M : ℝ,
    ∀ x ∈ Metric.ball xBar δ ∩ X, ∀ y : EuclideanSpace ℝ (Fin n), M ≤ g (x, y)

lemma isLocallyUniformlyBoundedBelowOn_def
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin m))) :
    IsLocallyUniformlyBoundedBelowOn g X ↔
      ∀ xBar ∈ X, ∃ δ > 0, ∃ M : ℝ,
        ∀ x ∈ Metric.ball xBar δ ∩ X, ∀ y : EuclideanSpace ℝ (Fin n), M ≤ g (x, y) :=
  Iff.rfl

lemma isLocallyUniformlyBoundedBelowOn_of_isLevelBoundedLocallyUniformlyOn
    {g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin m))}
    (hgCont : Continuous g) (hg : IsLevelBoundedLocallyUniformlyOn g X) :
    IsLocallyUniformlyBoundedBelowOn g X := by
  intro xBar hxBar
  rcases hg xBar hxBar 0 with ⟨δ, hδ, B, hB, hsub⟩
  rcases hB.subset_closedBall 0 with ⟨R, hBR⟩
  let K : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
    Metric.closedBall xBar (δ / 2) ×ˢ Metric.closedBall 0 (max R 0)
  have hK : IsCompact K :=
    (isCompact_closedBall xBar (δ / 2)).prod (isCompact_closedBall 0 (max R 0))
  have hKne : K.Nonempty :=
    ⟨(xBar, 0), Metric.mem_closedBall_self (by positivity),
      Metric.mem_closedBall_self (le_max_right R 0)⟩
  rcases hK.exists_isMinOn hKne hgCont.continuousOn with ⟨p₀, _, hp₀⟩
  refine ⟨δ / 2, half_pos hδ, min 0 (g p₀), fun x hx y ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall 0 (max R 0)
  · have hp : (x, y) ∈ K := ⟨Metric.ball_subset_closedBall hx.1, hy⟩
    exact (min_le_right 0 (g p₀)).trans (hp₀ hp)
  · have hx' : x ∈ Metric.ball xBar δ ∩ X :=
      ⟨Metric.ball_subset_ball (half_le_self hδ.le) hx.1, hx.2⟩
    have hgt : 0 < g (x, y) := by
      by_contra hle
      push Not at hle
      have hyR : dist y 0 ≤ R := hBR (hsub x hx' y hle)
      exact hy (Metric.mem_closedBall.mpr (hyR.trans (le_max_left R 0)))
    exact (min_le_left 0 (g p₀)).trans hgt.le

/-- Standing assumptions (Assumption 1) for BVFIM convergence:
1. $\mathcal{S}(x)$ is nonempty for every $x \in \mathcal{X}$.
2. Both $F$ and $f$ are continuously differentiable ($C^1$, hence jointly continuous).
3. Either $F$ or $f$ is level-bounded in $y$ locally uniformly in $x \in \mathcal{X}$. -/
structure BVFIMStandingAssumptions
    (X : Set (EuclideanSpace ℝ (Fin m)))
    (F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  llSolSet_nonempty : ∀ x ∈ X, (llSolSet f x).Nonempty
  contDiff_F : ContDiff ℝ 1 F
  contDiff_f : ContDiff ℝ 1 f
  levelBounded : IsLevelBoundedLocallyUniformlyOn F X ∨ IsLevelBoundedLocallyUniformlyOn f X

/-- Positive parameter sequence $\{(\mu_{k,1}, \mu_{k,2}, \theta_k, \tau_k)\}_{k \in \mathbb{N}}$
vanishing as $k \to \infty$ with $\tau_k \ln \mu_{k,2} \to 0$ (Section 3 & Theorem 1). -/
structure BVFIParameterSeq where
  /-- Sequence of lower-level quadratic regularization weights $\mu_{k,1} > 0$. -/
  μ₁ : ℕ → ℝ
  /-- Sequence of lower-level value-function slack offsets $\mu_{k,2} > 0$. -/
  μ₂ : ℕ → ℝ
  /-- Sequence of upper-level quadratic regularization weights $\theta_k > 0$. -/
  θ : ℕ → ℝ
  /-- Sequence of log-barrier penalty parameters $\tau_k > 0$. -/
  τ : ℕ → ℝ
  /-- Positivity of $\mu_{k,1}$ for all $k$. -/
  μ₁_pos : ∀ k, 0 < μ₁ k
  /-- Positivity of $\mu_{k,2}$ for all $k$. -/
  μ₂_pos : ∀ k, 0 < μ₂ k
  /-- Positivity of $\theta_k$ for all $k$. -/
  θ_pos : ∀ k, 0 < θ k
  /-- Positivity of $\tau_k$ for all $k$. -/
  τ_pos : ∀ k, 0 < τ k
  /-- Convergence $\mu_{k,1} \to 0$ as $k \to \infty$. -/
  tendsto_μ₁ : Tendsto μ₁ atTop (𝓝 0)
  /-- Convergence $\mu_{k,2} \to 0$ as $k \to \infty$. -/
  tendsto_μ₂ : Tendsto μ₂ atTop (𝓝 0)
  /-- Convergence $\theta_k \to 0$ as $k \to \infty$. -/
  tendsto_θ : Tendsto θ atTop (𝓝 0)
  /-- Convergence $\tau_k \to 0$ as $k \to \infty$. -/
  tendsto_τ : Tendsto τ atTop (𝓝 0)
  /-- Asymptotic barrier-offset condition $\tau_k \ln \mu_{k,2} \to 0$ as $k \to \infty$. -/
  tendsto_τ_mul_log_μ₂ : Tendsto (fun k ↦ τ k * Real.log (μ₂ k)) atTop (𝓝 0)

attribute [nolint defsWithUnderscore] BVFIParameterSeq.μ₁ BVFIParameterSeq.μ₂
  BVFIParameterSeq.θ BVFIParameterSeq.τ

/-- Pair $\mu_k = (\mu_{k,1}, \mu_{k,2})$ of lower-level regularization parameters at index $k$. -/
@[nolint defsWithUnderscore]
def BVFIParameterSeq.μ (p : BVFIParameterSeq) (k : ℕ) : ℝ × ℝ := (p.μ₁ k, p.μ₂ k)

lemma BVFIParameterSeq.μ_def (p : BVFIParameterSeq) (k : ℕ) :
    p.μ k = (p.μ₁ k, p.μ₂ k) := by
  unfold BVFIParameterSeq.μ; rfl

@[simp]
lemma BVFIParameterSeq.μ_fst (p : BVFIParameterSeq) (k : ℕ) :
    (p.μ k).1 = p.μ₁ k := by
  unfold BVFIParameterSeq.μ; rfl

@[simp]
lemma BVFIParameterSeq.μ_snd (p : BVFIParameterSeq) (k : ℕ) :
    (p.μ k).2 = p.μ₂ k := by
  unfold BVFIParameterSeq.μ; rfl

end EpiconvergenceAndAssumptions

section Algorithms

variable {m n : ℕ}

/-- Explicit gradient-based method (EGBM) lower-level trajectory $y_{t+1}(x) = \Phi_t(x, y_t(x))$
starting from initialization $y_0(x)$. -/
@[nolint defsWithUnderscore]
def egbmIterate
    (Φ : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
  | 0, x => y₀ x
  | t + 1, x => Φ t (x, egbmIterate Φ y₀ t x)

@[simp]
lemma egbmIterate_zero
    (Φ : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) :
    egbmIterate Φ y₀ 0 x = y₀ x := by
  unfold egbmIterate; rfl

@[simp]
lemma egbmIterate_succ
    (Φ : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (t : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    egbmIterate Φ y₀ (t + 1) x = Φ t (x, egbmIterate Φ y₀ t x) := by
  conv_lhs => unfold egbmIterate

/-- One gradient descent step on the regularized lower-level problem:
$z^t = z^{t-1} - s_1 (\nabla_y f(x, z^{t-1}) + \mu_1 z^{t-1})$. -/
@[nolint defsWithUnderscore]
noncomputable def bvfiZStep
    (gradYf : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ₁ s₁ : ℝ) (x : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  z - s₁ • (gradYf x z + μ₁ • z)

lemma bvfiZStep_def
    (gradYf : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ₁ s₁ : ℝ) (x : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    bvfiZStep gradYf μ₁ s₁ x z = z - s₁ • (gradYf x z + μ₁ • z) := by
  unfold bvfiZStep; rfl

/-- One gradient descent step on the log-barrier subproblem:
$y^t = y^{t-1} - s_2 \left(\nabla_y F(x, y^{t-1}) + \theta y^{t-1} +
\frac{\tau \nabla_y f(x, y^{t-1})}{f_{\mathrm{est}} - f(x, y^{t-1})}\right)$. -/
@[nolint defsWithUnderscore]
noncomputable def bvfiYStep
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (gradYF gradYf : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ τ s₂ fEst : ℝ) (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  y - s₂ • (gradYF x y + θ • y + (τ / (fEst - f (x, y))) • gradYf x y)

lemma bvfiYStep_def
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (gradYF gradYf : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ τ s₂ fEst : ℝ) (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    bvfiYStep f gradYF gradYf θ τ s₂ fEst x y =
      y - s₂ • (gradYF x y + θ • y + (τ / (fEst - f (x, y))) • gradYf x y) := by
  unfold bvfiYStep; rfl

/-- Approximate hypergradient direction $g_l$ computed by BVFIM. -/
@[nolint defsWithUnderscore]
noncomputable def bvfiGradApprox
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (gradXF gradXf : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ fEst : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (y z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  gradXF x y + (τ / (fEst - f (x, y))) • (gradXf x y - gradXf x z)

lemma bvfiGradApprox_def
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (gradXF gradXf : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (τ fEst : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (y z : EuclideanSpace ℝ (Fin n)) :
    bvfiGradApprox f gradXF gradXf τ fEst x y z =
      gradXF x y + (τ / (fEst - f (x, y))) • (gradXf x y - gradXf x z) := by
  unfold bvfiGradApprox; rfl

/-- One outer gradient-descent iteration of Algorithm 1:
runs $T_z$ inner steps on $z$, $T_y$ inner steps on $y$, forms $g_l$, and updates
$x_{l+1} = x_l - \alpha g_l$. -/
@[nolint defsWithUnderscore]
noncomputable def bvfiOuterStep
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (gradXF gradXf : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradYF gradYf : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ : ℝ × ℝ) (θ τ α s₁ s₂ : ℝ) (Tz Ty : ℕ)
    (z₀ y₀ : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  let zTz := (bvfiZStep gradYf μ.1 s₁ x)^[Tz] z₀
  let fEst := regLLObj f μ x zTz
  let yTy := (bvfiYStep f gradYF gradYf θ τ s₂ fEst x)^[Ty] y₀
  let g := bvfiGradApprox f gradXF gradXf τ fEst x yTy zTz
  x - α • g

lemma bvfiOuterStep_def
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (gradXF gradXf : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradYF gradYf : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ : ℝ × ℝ) (θ τ α s₁ s₂ : ℝ) (Tz Ty : ℕ)
    (z₀ y₀ : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin m)) :
    bvfiOuterStep f gradXF gradXf gradYF gradYf μ θ τ α s₁ s₂ Tz Ty z₀ y₀ x =
      let zTz := (bvfiZStep gradYf μ.1 s₁ x)^[Tz] z₀
      let fEst := regLLObj f μ x zTz
      let yTy := (bvfiYStep f gradYF gradYf θ τ s₂ fEst x)^[Ty] y₀
      let g := bvfiGradApprox f gradXF gradXf τ fEst x yTy zTz
      x - α • g := by
  unfold bvfiOuterStep; rfl

/-- $L$-step outer trajectory of Algorithm 1. -/
@[nolint defsWithUnderscore]
noncomputable def bvfiOuterIterate
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (gradXF gradXf : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradYF gradYf : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ : ℝ × ℝ) (θ τ α s₁ s₂ : ℝ) (Tz Ty : ℕ)
    (z₀ y₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)
  | 0, x => x
  | l + 1, x =>
      bvfiOuterStep f gradXF gradXf gradYF gradYf μ θ τ α s₁ s₂ Tz Ty z₀ y₀
        (bvfiOuterIterate f gradXF gradXf gradYF gradYf μ θ τ α s₁ s₂ Tz Ty z₀ y₀ l x)

@[simp]
lemma bvfiOuterIterate_zero
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (gradXF gradXf : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradYF gradYf : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ : ℝ × ℝ) (θ τ α s₁ s₂ : ℝ) (Tz Ty : ℕ)
    (z₀ y₀ : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin m)) :
    bvfiOuterIterate f gradXF gradXf gradYF gradYf μ θ τ α s₁ s₂ Tz Ty z₀ y₀ 0 x = x := by
  unfold bvfiOuterIterate; rfl

@[simp]
lemma bvfiOuterIterate_succ
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (gradXF gradXf : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradYF gradYf : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ : ℝ × ℝ) (θ τ α s₁ s₂ : ℝ) (Tz Ty : ℕ)
    (z₀ y₀ : EuclideanSpace ℝ (Fin n)) (l : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    bvfiOuterIterate f gradXF gradXf gradYF gradYf μ θ τ α s₁ s₂ Tz Ty z₀ y₀ (l + 1) x =
      bvfiOuterStep f gradXF gradXf gradYF gradYf μ θ τ α s₁ s₂ Tz Ty z₀ y₀
        (bvfiOuterIterate f gradXF gradXf gradYF gradYf μ θ τ α s₁ s₂ Tz Ty z₀ y₀ l x) := by
  conv_lhs => unfold bvfiOuterIterate

end Algorithms

end Papers.arxiv_2106_07991
