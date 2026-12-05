module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Giesl, Sigurdur Hafstein, Stefan
   Suhr, "Existence of complete Lyapunov functions with prescribed orbital derivative",
   arXiv:2107.00634 (v1), https://arxiv.org/abs/2107.00634. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.CompleteLyapunov.Basic
public import PaperLib.Dynamics.TransientCenter.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2107_00634.RemarksAndCounterexamples

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Topology.Baire.Perfect

/-!
# Section 2 Remarks: Attractor Lyapunov Comparison, General Critical Levels, and Conley Comparison

This module formalizes the analytical remarks and comparisons in Section 2 of `arXiv:2107.00634v1`
(Remarks 2.6, 2.8, 2.9, and 2.11(b)), proved under standard Lean axioms:

1. **Classical strict vs. weak attractor Lyapunov functions (Remark 2.6)**:
   classical strict $C^l$ Lyapunov functions for an attractor $A \subseteq U$ satisfy
   `ODE.IsLyapunovOn l U X τ` (`isLyapunovOn_of_isLocalMin_and_orbitalDeriv_neg`,
   `isLyapunovOn_of_isMinOn_and_orbitalDeriv_neg`), while shifting any `ODE.IsLyapunovOn`
   function attaining its strict minimum $c$ on $A$ yields a classical weak Lyapunov function
   non-increasing along forward trajectories (`weakLyapunov_of_isLyapunovOn_strictMin`).
2. **General planar critical-level strict containment (Remark 2.8)**:
   for any $C^l$ ($1 \le l$) profile $\chi : \mathbb{R}^2 \to [0, \infty)$ with
   $\chi(p) = 0 \iff p = 0$ satisfying the explicit non-blowup completeness hypothesis
   `ODE.IsCompleteOn Set.univ (scaledHorizontalField χ)`, $\mathcal{R}_X = \{0\}$
   (`chainRecurrentSetOn_scaledHorizontalField`), every complete $C^l$-Lyapunov function $\tau$
   satisfies $\tau(0) < \tau(x, 0)$ for $x < 0$ and $\tau(x, 0) < \tau(0)$ for $x > 0$
   (`apply_neg_axis_gt_and_pos_axis_lt_of_scaledHorizontalField`), and the critical level
   $\{p \mid \tau(p) = \tau(0)\}$ strictly contains $\mathcal{R}_X$
   (`chainRecurrentSetOn_ssubset_levelSet_scaledHorizontalField`; cf. the unconditional concrete
   witness `chainRecurrentSetOn_ssubset_levelSet_puncturedHorizontalField` in
   `Papers.arxiv_2107_00634.RemarksAndCounterexamples`).
3. **Conley complete Lyapunov comparison (Remark 2.9)**:
   every `ODE.IsCompleteLyapunovOn` function satisfies Conley's continuous complete Lyapunov
   conditions (`IsConleyCompleteLyapunovOn`, `isConleyCompleteLyapunovOn_of_isCompleteLyapunovOn`)
   with $\nabla \tau = 0$ on $\mathcal{R}_X$ without assuming global completeness of $X$, whereas
   Conley's definition admits smooth functions with $\nabla \tau \neq 0$ on $\mathcal{R}_X$
   (`exists_contDiff_conleyCompleteLyapunov_gradient_ne_zero`).
4. **Concrete $C^1$-not-$C^2$ shear profile witness (Remark 2.11(b))**:
   `shiftedAbsBoundedProfile` is positive and $C^1$ on $\mathbb{R}$ with non-differentiable
   derivative at $1 / 2$, so no function with $\dot{\tau}_K = -1$ along its shear field on
   $[0, 1]^2$ can be $C^2$ on $(0, 1)^2$ (`not_contDiffOn_two_of_shiftedAbsBoundedProfile`).

## Main declarations

* `Papers.arxiv_2107_00634.isLyapunovOn_of_isLocalMin_and_orbitalDeriv_neg`,
  `Papers.arxiv_2107_00634.isLyapunovOn_of_isMinOn_and_orbitalDeriv_neg`,
  `Papers.arxiv_2107_00634.weakLyapunov_of_isLyapunovOn_strictMin`
* `Papers.arxiv_2107_00634.scaledHorizontalField`,
  `Papers.arxiv_2107_00634.chainRecurrentSetOn_scaledHorizontalField`,
  `Papers.arxiv_2107_00634.apply_neg_axis_gt_and_pos_axis_lt_of_scaledHorizontalField`,
  `Papers.arxiv_2107_00634.chainRecurrentSetOn_ssubset_levelSet_scaledHorizontalField`,
  `Papers.arxiv_2107_00634.puncturedHorizontalField_eq_scaledHorizontalField`
* `Papers.arxiv_2107_00634.IsConleyCompleteLyapunovOn`,
  `Papers.arxiv_2107_00634.isConleyCompleteLyapunovOn_of_isCompleteLyapunovOn`,
  `Papers.arxiv_2107_00634.exists_contDiff_conleyCompleteLyapunov_gradient_ne_zero`,
  `Papers.arxiv_2107_00634.exists_isCompleteLyapunovOn_orbitalDeriv_eq_zero`
* `Papers.arxiv_2107_00634.shiftedAbsBoundedProfile`,
  `Papers.arxiv_2107_00634.contDiff_one_shiftedAbsBoundedProfile`,
  `Papers.arxiv_2107_00634.not_differentiableAt_deriv_shiftedAbsBoundedProfile`,
  `Papers.arxiv_2107_00634.not_contDiffAt_two_shiftedAbsBoundedProfile`,
  `Papers.arxiv_2107_00634.not_contDiffOn_two_of_shiftedAbsBoundedProfile`

## Source correspondence

* `arXiv:2107.00634v1`, Section 2 (``): Remark 2.6 (lines 206–210), Remark 2.8
  (lines 225–234), Remark 2.9 (lines 237–241), and Remark 2.11(b) (lines 270–305).

## Formalization Notes

* `arXiv:2107.00634v1`, Remark 2.9 (line 238): Remark 2.9 states that under Definitions 2.5 and 2.7
  (`ODE.IsLyapunovOn` and `ODE.IsCompleteLyapunovOn`), strict decrease along orbits off
  $\mathcal{R}_X$ can be written as $\nabla \tau(p) \cdot X(p) < 0$ for every
  $p \in U \setminus \mathcal{R}_X$. Strict decrease along trajectories allows isolated inflection
  points where $\nabla \tau(p) = 0$ and $\dot{\tau}_X(p) = 0$ at $p \in U \setminus \mathcal{R}_X$,
  as witnessed by `exists_isCompleteLyapunovOn_orbitalDeriv_eq_zero`.
-/

public section

noncomputable section

open Filter Function InnerProductSpace Metric Real Set TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2107_00634

/-! ### 1. Classical strict vs. weak attractor Lyapunov functions (Remark 2.6) -/

section AttractorLyapunovComparison

/-- Any $C^l$ function $\tau$ on $U \subseteq \mathbb{R}^n$ attaining a local minimum on
$U \cap A$ with $\dot{\tau}_X < 0$ on $U \setminus A$ satisfies `ODE.IsLyapunovOn l U X τ`. -/
theorem isLyapunovOn_of_isLocalMin_and_orbitalDeriv_neg {n : ℕ} {l : ℕ∞}
    {U A : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ContDiffOn ℝ l τ U)
    (hmin : ∀ p ∈ U ∩ A, IsLocalMin τ p)
    (hneg : ∀ p ∈ U \ A, Dynamics.orbitalDeriv X τ p < 0) :
    ODE.IsLyapunovOn l U X τ := by
  refine ODE.isLyapunovOn_iff.mpr ⟨hτ, fun p hpU ↦ ?_, fun p hpU hg ↦ ?_⟩
  · by_cases hpA : p ∈ A
    · simp [Dynamics.orbitalDeriv_eq_inner_gradient, gradient,
        (hmin p ⟨hpU, hpA⟩).fderiv_eq_zero]
    · exact (hneg p ⟨hpU, hpA⟩).le
  · by_cases hpA : p ∈ A
    · exact absurd (by simp [gradient, (hmin p ⟨hpU, hpA⟩).fderiv_eq_zero]) hg
    · exact hneg p ⟨hpU, hpA⟩

/-- Classical $C^l$ strict Lyapunov functions on an open set $U$ attaining their minimum over $U$
along $U \cap A$ with $\dot{\tau}_X < 0$ on $U \setminus A$ satisfy `ODE.IsLyapunovOn l U X τ`. -/
theorem isLyapunovOn_of_isMinOn_and_orbitalDeriv_neg {n : ℕ} {l : ℕ∞}
    {U A : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ContDiffOn ℝ l τ U)
    (hmin : ∀ p ∈ U ∩ A, IsMinOn τ U p)
    (hneg : ∀ p ∈ U \ A, Dynamics.orbitalDeriv X τ p < 0) :
    ODE.IsLyapunovOn l U X τ :=
  isLyapunovOn_of_isLocalMin_and_orbitalDeriv_neg hτ
    (fun p hp ↦ (hmin p hp).isLocalMin (hU.mem_nhds hp.1)) hneg

/-- Shifting an `ODE.IsLyapunovOn` function ($1 \le l$) that equals $c$ on $A$ and exceeds $c$ on
$U \setminus A$ produces a classical weak $C^l$-Lyapunov function $V(x) = \tau(x) - c$ that is
non-increasing along forward local-flow trajectories in $U$. -/
theorem weakLyapunov_of_isLyapunovOn_strictMin {n : ℕ} {l : ℕ∞} (hl : 1 ≤ l)
    {U A : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ 1 X U)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ODE.IsLyapunovOn l U X τ)
    {c : ℝ} (hA_eq : ∀ p ∈ A, τ p = c) (hU_gt : ∀ p ∈ U \ A, c < τ p) :
    let V : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ τ x - c
    ContDiffOn ℝ l V U ∧ (∀ p ∈ A, V p = 0) ∧ (∀ p ∈ U \ A, 0 < V p) ∧
      (∀ p ∈ U, Dynamics.orbitalDeriv X V p ≤ 0) ∧
      ∀ p ∈ U, ∀ t ≥ 0, (∀ s ∈ Icc 0 t, (s, p) ∈ ODE.localFlowDomain U X) →
        V (ODE.localFlow U X t p) ≤ V p := by
  intro V
  have hτ_diff : DifferentiableOn ℝ τ U :=
    (hτ.contDiffOn.of_le (by exact_mod_cast hl)).differentiableOn one_ne_zero
  refine ⟨hτ.contDiffOn.sub contDiffOn_const, fun p hpA ↦ sub_eq_zero.mpr (hA_eq p hpA),
    fun p hp ↦ sub_pos.mpr (hU_gt p hp), fun p hpU ↦ ?_, fun p _ t ht hdom ↦ ?_⟩
  · rw [Dynamics.orbitalDeriv_sub X (hτ_diff.differentiableAt (hU.mem_nhds hpU))
        (differentiableAt_const c),
      Dynamics.orbitalDeriv_const, sub_zero]
    exact hτ.orbitalDeriv_nonpos hpU
  · let φ : ℝ → ℝ := fun s ↦ V (ODE.localFlow U X s p)
    have hd : ∀ s ∈ Icc 0 t,
        HasDerivAt φ (Dynamics.orbitalDeriv X τ (ODE.localFlow U X s p)) s :=
      fun s hs ↦ (ODE.hasDerivAt_comp_localFlow hU hX hτ_diff (hdom s hs)).sub_const c
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ (hd s (interior_subset hs)).deriv ▸
        hτ.orbitalDeriv_nonpos (ODE.localFlow_mem (hdom s (interior_subset hs)))
    simpa only [φ, ODE.localFlow_zero] using hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht

end AttractorLyapunovComparison

/-! ### 2. General planar critical-level strict containment (Remark 2.8) -/

section ScaledHorizontalField

private lemma toLp_zero_coord_eq {q : EuclideanSpace ℝ (Fin 2)} (hq1 : q 1 = 0) :
    WithLp.toLp 2 ![q 0, (0 : ℝ)] = q := by ext i; fin_cases i <;> simp [hq1]

private lemma toLp_axis_ne_zero {u : ℝ} (hu : u ≠ 0) :
    (WithLp.toLp 2 ![u, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
  fun h0 ↦ hu (by simpa using congr_arg (fun v ↦ v 0) h0)

/-- Planar horizontal vector field $X(p) = \chi(p)\, e_0$ on $\mathbb{R}^2$ scaled by a scalar
profile $\chi : \mathbb{R}^2 \to \mathbb{R}$. -/
def scaledHorizontalField (χ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  χ p • EuclideanSpace.single 0 1

/-- Unapplied definitional formula for `scaledHorizontalField`. -/
lemma scaledHorizontalField_def (χ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    scaledHorizontalField χ = fun p ↦ χ p • EuclideanSpace.single 0 1 := by rfl

/-- First coordinate of `scaledHorizontalField`. -/
@[simp, grind =]
lemma scaledHorizontalField_apply_zero (χ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : scaledHorizontalField χ p 0 = χ p := by
  simp [scaledHorizontalField]

/-- Second coordinate of `scaledHorizontalField`. -/
@[simp, grind =]
lemma scaledHorizontalField_apply_one (χ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : scaledHorizontalField χ p 1 = 0 := by
  simp [scaledHorizontalField]

/-- $C^l$ regularity of `scaledHorizontalField χ` when $\chi$ is $C^l$. -/
theorem contDiff_scaledHorizontalField {l : ℕ∞} {χ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hχ : ContDiff ℝ l χ) : ContDiff ℝ l (scaledHorizontalField χ) :=
  hχ.smul contDiff_const

private lemma localFlow_scaledHorizontalField_ne_zero {l : ℕ∞} (hl : 1 ≤ l)
    {χ : EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : ContDiff ℝ l χ) (hχ0 : χ 0 = 0)
    (hc : ODE.IsCompleteOn Set.univ (scaledHorizontalField χ))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) (t : ℝ) :
    ODE.localFlow Set.univ (scaledHorizontalField χ) t p ≠ 0 := by
  have hX1 : ContDiffOn ℝ 1 (scaledHorizontalField χ) Set.univ :=
    ((contDiff_scaledHorizontalField hχ).of_le (by exact_mod_cast hl)).contDiffOn
  have h0_eq : scaledHorizontalField χ 0 = 0 := by simp [scaledHorizontalField, hχ0]
  have hfl0 : ODE.localFlow Set.univ (scaledHorizontalField χ) (-t) 0 = 0 :=
    ((ODE.subset_localFlowDomain_and_eqOn_of_solution isOpen_univ hX1 isOpen_univ
      ordConnected_univ (mem_univ 0) rfl
      (fun s _ ↦ ⟨mem_univ _, by rw [h0_eq]; exact hasDerivAt_const s 0⟩)).2 (mem_univ (-t))).symm
  intro h0
  have hback := hc.localFlow_add isOpen_univ hX1 t (-t) (mem_univ p)
  rw [h0, hfl0, add_neg_cancel, ODE.localFlow_zero] at hback
  exact hp hback.symm

private lemma hasDerivAt_localFlow_scaledHorizontalField_coord {l : ℕ∞} (hl : 1 ≤ l)
    {χ : EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : ContDiff ℝ l χ)
    (hc : ODE.IsCompleteOn Set.univ (scaledHorizontalField χ))
    (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun s ↦ ODE.localFlow Set.univ (scaledHorizontalField χ) s p i)
      (scaledHorizontalField χ (ODE.localFlow Set.univ (scaledHorizontalField χ) t p) i) t := by
  have hX1 : ContDiffOn ℝ 1 (scaledHorizontalField χ) Set.univ :=
    ((contDiff_scaledHorizontalField hχ).of_le (by exact_mod_cast hl)).contDiffOn
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t
    (hc.hasDerivAt_localFlow isOpen_univ hX1 t (mem_univ p))

/-- Conservation of the second coordinate along `scaledHorizontalField χ`. -/
theorem localFlow_scaledHorizontalField_apply_one {l : ℕ∞} (hl : 1 ≤ l)
    {χ : EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : ContDiff ℝ l χ)
    (hc : ODE.IsCompleteOn Set.univ (scaledHorizontalField χ))
    (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ODE.localFlow Set.univ (scaledHorizontalField χ) t p 1 = p 1 := by
  have hd : ∀ s : ℝ, HasDerivAt
      (fun s ↦ ODE.localFlow Set.univ (scaledHorizontalField χ) s p 1) 0 s := fun s ↦ by
    simpa using hasDerivAt_localFlow_scaledHorizontalField_coord hl hχ hc p 1 s
  simpa using is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0

/-- Monotonicity of the first coordinate along `scaledHorizontalField χ` when $\chi \ge 0$. -/
theorem monotone_localFlow_scaledHorizontalField_zero {l : ℕ∞} (hl : 1 ≤ l)
    {χ : EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : ContDiff ℝ l χ) (hχ_nonneg : ∀ p, 0 ≤ χ p)
    (hc : ODE.IsCompleteOn Set.univ (scaledHorizontalField χ))
    (p : EuclideanSpace ℝ (Fin 2)) :
    Monotone (fun s : ℝ ↦ ODE.localFlow Set.univ (scaledHorizontalField χ) s p 0) := by
  have hd := hasDerivAt_localFlow_scaledHorizontalField_coord hl hχ hc p 0
  exact monotone_of_deriv_nonneg (fun s ↦ (hd s).differentiableAt) fun s ↦ by
    rw [(hd s).deriv, scaledHorizontalField_apply_zero]; exact hχ_nonneg _

/-- Strict monotonicity of the first coordinate along `scaledHorizontalField χ` from any
$p \neq 0$ when $\chi \ge 0$ and $\chi(q) = 0 \iff q = 0$. -/
theorem strictMono_localFlow_scaledHorizontalField_zero {l : ℕ∞} (hl : 1 ≤ l)
    {χ : EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : ContDiff ℝ l χ) (hχ_nonneg : ∀ p, 0 ≤ χ p)
    (hχ_zero : ∀ p, χ p = 0 ↔ p = 0)
    (hc : ODE.IsCompleteOn Set.univ (scaledHorizontalField χ))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    StrictMono (fun s : ℝ ↦ ODE.localFlow Set.univ (scaledHorizontalField χ) s p 0) := by
  have hd := hasDerivAt_localFlow_scaledHorizontalField_coord hl hχ hc p 0
  refine strictMono_of_deriv_pos fun s ↦ ?_
  rw [(hd s).deriv, scaledHorizontalField_apply_zero]
  have hne := localFlow_scaledHorizontalField_ne_zero hl hχ ((hχ_zero 0).mpr rfl) hc hp s
  exact lt_of_le_of_ne (hχ_nonneg _) (Ne.symm (mt (hχ_zero _).mp hne))

/-- For any complete $C^l$ ($1 \le l$) planar vector field $X = \chi \cdot e_0$ with $\chi \ge 0$
and $\chi(p) = 0 \iff p = 0$, the chain-recurrent set on $\mathbb{R}^2$ is $\{0\}$. -/
theorem chainRecurrentSetOn_scaledHorizontalField {l : ℕ∞} (hl : 1 ≤ l)
    {χ : EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : ContDiff ℝ l χ) (hχ_nonneg : ∀ p, 0 ≤ χ p)
    (hχ_zero : ∀ p, χ p = 0 ↔ p = 0)
    (hc : ODE.IsCompleteOn Set.univ (scaledHorizontalField χ)) :
    ODE.chainRecurrentSetOn Set.univ (scaledHorizontalField χ) = {0} := by
  have hX_cd : ContDiffOn ℝ l (scaledHorizontalField χ) Set.univ :=
    (contDiff_scaledHorizontalField hχ).contDiffOn
  have hX1 : ContDiffOn ℝ 1 (scaledHorizontalField χ) Set.univ :=
    hX_cd.of_le (by exact_mod_cast hl)
  let proj₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hΦ_cont : Continuous
      (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        ODE.localFlow Set.univ (scaledHorizontalField χ) q.1 q.2) := by
    have hcd := hc.contDiffOn_localFlow hl isOpen_univ hX_cd
    rw [univ_prod_univ] at hcd; exact (contDiffOn_univ.mp hcd).continuous
  let d : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun w ↦ w 0 - ODE.localFlow Set.univ (scaledHorizontalField χ) (-1) w 0
  have hd_cont : Continuous d :=
    proj₀.continuous.sub
      (proj₀.continuous.comp (hΦ_cont.comp (continuous_const.prodMk continuous_id)))
  have hd_nonneg : ∀ w, 0 ≤ d w := fun w ↦ sub_nonneg.mpr <| by
    simpa using monotone_localFlow_scaledHorizontalField_zero hl hχ hχ_nonneg hc w
      (by norm_num : (-1 : ℝ) ≤ 0)
  have hd_pos : ∀ {w}, w ≠ 0 → 0 < d w := fun {w} hw ↦ sub_pos.mpr <| by
    simpa using strictMono_localFlow_scaledHorizontalField_zero hl hχ hχ_nonneg hχ_zero hc hw
      (by norm_num : (-1 : ℝ) < 0)
  have hd_step : ∀ (q : EuclideanSpace ℝ (Fin 2)) {t : ℝ}, 1 ≤ t →
      d (ODE.localFlow Set.univ (scaledHorizontalField χ) t q) ≤
        ODE.localFlow Set.univ (scaledHorizontalField χ) t q 0 - q 0 := by
    intro q t ht; dsimp only [d]
    rw [hc.localFlow_add isOpen_univ hX1 t (-1) (mem_univ q)]
    have hle : q 0 ≤ ODE.localFlow Set.univ (scaledHorizontalField χ) (t + -1) q 0 := by
      simpa using monotone_localFlow_scaledHorizontalField_zero hl hχ hχ_nonneg hc q
        (show (0 : ℝ) ≤ t + -1 by linarith)
    linarith
  let bump : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun δ w ↦ max 0 (1 - ‖w‖ / δ)
  have hbump_pos : ∀ {δ}, 0 < δ → ∀ w, 0 < bump δ w + d w / 2 := fun {δ} _ w ↦ by
    by_cases hw : w = 0
    · subst hw; simp [bump]; linarith [hd_nonneg 0]
    · linarith [le_max_left (0 : ℝ) (1 - ‖w‖ / δ), hd_pos hw]
  have hbump_zero : ∀ {δ : ℝ} {w : EuclideanSpace ℝ (Fin 2)}, 0 < δ → δ ≤ |w 0| →
      bump δ w = 0 := fun {δ w} hδ hle ↦ by
    have hn : δ ≤ ‖w‖ := hle.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 0)
    exact max_eq_left (sub_nonpos.mpr ((one_le_div hδ).mpr hn))
  have hjump0 : ∀ {ε : EuclideanSpace ℝ (Fin 2) → ℝ} {m : ℕ}
      {pts : ℕ → EuclideanSpace ℝ (Fin 2)} {times : ℕ → ℝ},
      ODE.IsLocalGaugeChain Set.univ (scaledHorizontalField χ) ε 1 m pts times →
      ∀ i < m, ODE.localFlow Set.univ (scaledHorizontalField χ) (times i) (pts i) 0 -
          ε (ODE.localFlow Set.univ (scaledHorizontalField χ) (times i) (pts i)) ≤
          pts (i + 1) 0 := by
    intro ε m pts times hch i hi
    have hpi : |ODE.localFlow Set.univ (scaledHorizontalField χ) (times i) (pts i) 0 -
        pts (i + 1) 0| ≤ dist (ODE.localFlow Set.univ (scaledHorizontalField χ)
          (times i) (pts i)) (pts (i + 1)) := by
      rw [dist_eq_norm]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
        (ODE.localFlow Set.univ (scaledHorizontalField χ) (times i) (pts i) - pts (i + 1)) 0
    linarith [(abs_le.mp (hpi.trans (hch.dist_le hi))).2]
  ext p; simp only [ODE.mem_chainRecurrentSetOn_iff, mem_singleton_iff]
  constructor
  · intro hp; rw [ODE.isChainRecurrentOn_iff] at hp; by_contra hp0
    have hlt1 : p 0 < ODE.localFlow Set.univ (scaledHorizontalField χ) 1 p 0 := by
      simpa using strictMono_localFlow_scaledHorizontalField_zero hl hχ hχ_nonneg hχ_zero hc hp0
        zero_lt_one
    rcases le_or_gt 0 (p 0) with hp_nonneg | hp_neg
    · let b : ℝ := ODE.localFlow Set.univ (scaledHorizontalField χ) 1 p 0
      let r : ℝ := (p 0 + b) / 2
      have hr : 0 < r := by dsimp only [r, b]; linarith
      let ε : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ min ((b - r) / 2) (bump r w + d w / 2)
      have hε_cont : ContinuousOn ε Set.univ :=
        (continuous_const.min ((continuous_const.max
          (continuous_const.sub (continuous_norm.div_const r))).add
            (hd_cont.div_const 2))).continuousOn
      obtain ⟨m, pts, times, hch, h0, hm⟩ := hp.2 1 one_pos ε hε_cont
        (fun w _ ↦ lt_min (by dsimp only [r, b]; linarith) (hbump_pos hr w))
      have hind : ∀ k, 1 ≤ k → k ≤ m → r ≤ pts k 0 := by
        intro k hk1 hkm; induction k with
        | zero => omega
        | succ k ih =>
          have hti : 1 ≤ times k := hch.le_time hkm
          have hjp := hjump0 hch k hkm
          let wk := ODE.localFlow Set.univ (scaledHorizontalField χ) (times k) (pts k)
          change wk 0 - ε wk ≤ pts (k + 1) 0 at hjp
          by_cases hk0 : k = 0
          · subst hk0
            have hwk_ge : b ≤ wk 0 := by
              simpa [wk, h0, b] using
                monotone_localFlow_scaledHorizontalField_zero hl hχ hχ_nonneg hc p hti
            linarith [min_le_left ((b - r) / 2) (bump r wk + d wk / 2),
              show r < b by dsimp only [r, b]; linarith]
          · have hprev : r ≤ pts k 0 := ih (Nat.pos_of_ne_zero hk0) (Nat.le_of_succ_le hkm)
            have hwk_ge : pts k 0 ≤ wk 0 := by
              simpa [wk] using monotone_localFlow_scaledHorizontalField_zero hl hχ hχ_nonneg hc
                (pts k) (zero_le_one.trans hti)
            have hb0 : bump r wk = 0 :=
              hbump_zero hr ((hprev.trans hwk_ge).trans (le_abs_self _))
            have hm2 : ε wk ≤ bump r wk + d wk / 2 := min_le_right _ _
            rw [hb0, zero_add] at hm2; linarith [hd_step (pts k) hti]
      have hfin := hind m hch.one_le le_rfl
      rw [hm] at hfin; dsimp only [r, b] at hfin; linarith
    · let a : ℝ := p 0 / 2
      have ha : 0 < -a := by dsimp only [a]; linarith
      let b : ℝ := min a (ODE.localFlow Set.univ (scaledHorizontalField χ) 1 p 0)
      have hpb : p 0 < b := lt_min (by dsimp only [a]; linarith) hlt1
      have hba : b ≤ a := min_le_left _ _
      let α : ℝ := (p 0 + b) / 2
      let δ₀ : ℝ := (b - p 0) / 2
      let ε : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ min δ₀ (bump (-a) w + d w / 2)
      have hε_cont : ContinuousOn ε Set.univ :=
        (continuous_const.min ((continuous_const.max
          (continuous_const.sub (continuous_norm.div_const (-a)))).add
            (hd_cont.div_const 2))).continuousOn
      obtain ⟨m, pts, times, hch, h0, hm⟩ := hp.2 1 one_pos ε hε_cont
        (fun w _ ↦ lt_min (by dsimp only [δ₀]; linarith) (hbump_pos ha w))
      have hind : ∀ k, 1 ≤ k → k ≤ m → α ≤ pts k 0 := by
        intro k hk1 hkm; induction k with
        | zero => omega
        | succ k ih =>
          have hti : 1 ≤ times k := hch.le_time hkm
          have hjp := hjump0 hch k hkm
          let wk := ODE.localFlow Set.univ (scaledHorizontalField χ) (times k) (pts k)
          change wk 0 - ε wk ≤ pts (k + 1) 0 at hjp
          by_cases hk0 : k = 0
          · subst hk0
            have hwk_ge : b ≤ wk 0 := (min_le_right _ _).trans <| by
              simpa [wk, h0] using
                monotone_localFlow_scaledHorizontalField_zero hl hχ hχ_nonneg hc p hti
            have hε_le : ε wk ≤ δ₀ := min_le_left _ _
            dsimp only [α, δ₀] at hε_le ⊢; linarith
          · have hprev : α ≤ pts k 0 := ih (Nat.pos_of_ne_zero hk0) (Nat.le_of_succ_le hkm)
            rcases le_or_gt a (wk 0) with hwk_a | hwk_lt_a
            · have hε_le : ε wk ≤ δ₀ := min_le_left _ _
              dsimp only [α, δ₀] at hε_le ⊢; linarith
            · have hb0 : bump (-a) wk = 0 :=
                hbump_zero ha ((by linarith : -a ≤ -wk 0).trans (neg_le_abs _))
              have hm2 : ε wk ≤ bump (-a) wk + d wk / 2 := min_le_right _ _
              rw [hb0, zero_add] at hm2
              have hwk_ge : pts k 0 ≤ wk 0 := by
                simpa [wk] using monotone_localFlow_scaledHorizontalField_zero hl hχ hχ_nonneg hc
                  (pts k) (zero_le_one.trans hti)
              linarith [hd_step (pts k) hti]
      have hfin := hind m hch.one_le le_rfl
      rw [hm] at hfin; dsimp only [α] at hfin; linarith
  · rintro rfl
    have h0_eq : scaledHorizontalField χ 0 = 0 := by
      simp [scaledHorizontalField, (hχ_zero 0).mpr rfl]
    exact ODE.isChainRecurrentOn_of_eq_zero isOpen_univ hX1 (mem_univ 0) h0_eq

private lemma tendsto_localFlow_scaledHorizontalField_neg_axis {l : ℕ∞} (hl : 1 ≤ l)
    {χ : EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : ContDiff ℝ l χ) (hχ_nonneg : ∀ p, 0 ≤ χ p)
    (hχ_zero : ∀ p, χ p = 0 ↔ p = 0)
    (hc : ODE.IsCompleteOn Set.univ (scaledHorizontalField χ)) {x : ℝ} (hx : x < 0) :
    Tendsto
      (fun t : ℝ ↦ ODE.localFlow Set.univ (scaledHorizontalField χ) t (WithLp.toLp 2 ![x, 0]))
      atTop (𝓝 0) := by
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, 0]
  have hq_ne : q ≠ 0 := toLp_axis_ne_zero hx.ne
  let f : ℝ → ℝ := fun t ↦ ODE.localFlow Set.univ (scaledHorizontalField χ) t q 0
  have hf0 : f 0 = x := by simp [f, q]
  have hf1 : ∀ t, ODE.localFlow Set.univ (scaledHorizontalField χ) t q 1 = 0 := fun t ↦ by
    rw [localFlow_scaledHorizontalField_apply_one hl hχ hc]; simp [q]
  have hf_mono : Monotone f := monotone_localFlow_scaledHorizontalField_zero hl hχ hχ_nonneg hc q
  have hf_deriv := hasDerivAt_localFlow_scaledHorizontalField_coord hl hχ hc q 0
  have hf_lt : ∀ t : ℝ, f t < 0 := fun t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · linarith [hf_mono ht]
    · by_contra hge; push Not at hge
      obtain ⟨s₀, -, hfs₀⟩ := intermediate_value_Icc ht.le
        (fun s _ ↦ (hf_deriv s).continuousAt.continuousWithinAt) ⟨by linarith, hge⟩
      have hfs₀' : f s₀ = 0 := hfs₀
      have heq0 : ODE.localFlow Set.univ (scaledHorizontalField χ) s₀ q = 0 := by
        rw [← toLp_zero_coord_eq (hf1 s₀)]; change WithLp.toLp 2 ![f s₀, 0] = 0
        rw [hfs₀']; ext i; fin_cases i <;> rfl
      exact localFlow_scaledHorizontalField_ne_zero hl hχ ((hχ_zero 0).mpr rfl) hc hq_ne s₀ heq0
  have hbdd : BddAbove (range f) := ⟨0, by rintro _ ⟨t, rfl⟩; exact (hf_lt t).le⟩
  let L : ℝ := ⨆ t, f t
  have hL_eq : L = 0 := by
    by_contra hne
    have hL_neg : L < 0 := lt_of_le_of_ne (ciSup_le fun t ↦ (hf_lt t).le) hne
    let emb : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ WithLp.toLp 2 ![u, 0]
    have hemb : Continuous emb :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
        (continuous_pi (Fin.forall_fin_two.mpr ⟨continuous_id, continuous_const⟩))
    obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_Icc (a := x) (b := L)).exists_isMinOn
      (nonempty_Icc.mpr (hf0 ▸ le_ciSup hbdd 0)) (hχ.continuous.comp hemb).continuousOn
    let c : ℝ := χ (emb u₀)
    have hc_pos : 0 < c := lt_of_le_of_ne (hχ_nonneg _)
      (Ne.symm (mt (hχ_zero _).mp (toLp_axis_ne_zero (by linarith [hu₀.2]))))
    let T : ℝ := (1 - x) / c
    have hT_pos : 0 < T := div_pos (by linarith) hc_pos
    let φ : ℝ → ℝ := fun s ↦ f s - c * s
    have hφ_d : ∀ s, HasDerivAt φ
        (χ (ODE.localFlow Set.univ (scaledHorizontalField χ) s q) - c) s := fun s ↦ by
      have hd := hf_deriv s; rw [scaledHorizontalField_apply_zero] at hd
      exact hd.sub (((hasDerivAt_id s).const_mul c).congr_deriv (mul_one c))
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun s _ ↦ (hφ_d s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hφ_d s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [(hφ_d s).deriv, ← toLp_zero_coord_eq (hf1 s)]
        exact sub_nonneg.mpr (hmin ⟨hf0 ▸ hf_mono (interior_subset hs).1, le_ciSup hbdd s⟩)
    have hle := hmono ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
    have hcT : c * T = 1 - x := by dsimp only [T]; field_simp [hc_pos.ne']
    dsimp only [φ] at hle; linarith [hf_lt T]
  have htend : Tendsto f atTop (𝓝 L) := tendsto_atTop_ciSup hf_mono hbdd
  rw [hL_eq] at htend
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  have hlim : Tendsto (fun t ↦ (WithLp.toLp 2 ![f t, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)))
      atTop (𝓝 (WithLp.toLp 2 ![(0 : ℝ), 0])) :=
    (e.continuous.tendsto ![0, 0]).comp
      (tendsto_pi_nhds.mpr (Fin.forall_fin_two.mpr ⟨htend, tendsto_const_nhds⟩))
  have h00 : (WithLp.toLp 2 ![(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i; fin_cases i <;> rfl
  rw [h00] at hlim
  exact hlim.congr fun t ↦ toLp_zero_coord_eq (hf1 t)

private lemma tendsto_localFlow_scaledHorizontalField_pos_axis {l : ℕ∞} (hl : 1 ≤ l)
    {χ : EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : ContDiff ℝ l χ) (hχ_nonneg : ∀ p, 0 ≤ χ p)
    (hχ_zero : ∀ p, χ p = 0 ↔ p = 0)
    (hc : ODE.IsCompleteOn Set.univ (scaledHorizontalField χ)) {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun t : ℝ ↦ ODE.localFlow Set.univ (scaledHorizontalField χ) (-t) (WithLp.toLp 2 ![x, 0]))
      atTop (𝓝 0) := by
  let R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.id ℝ _ -
      (2 : ℝ) • ((EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1))
  have hR_inv : ∀ p, R (R p) = p := fun p ↦ by ext i; fin_cases i <;> simp [R]; ring
  have hR_zero : ∀ p, R p = 0 ↔ p = 0 := fun p ↦ ⟨fun h ↦ by rw [← hR_inv p, h, map_zero],
    fun h ↦ by rw [h, map_zero]⟩
  have hR_field : ∀ p, R (-scaledHorizontalField χ p) = scaledHorizontalField (χ ∘ R) (R p) :=
    fun p ↦ by
      dsimp only [scaledHorizontalField, Function.comp_apply]
      rw [hR_inv p]
      ext i; fin_cases i <;> simp [R]; ring
  have hX1 : ContDiffOn ℝ 1 (scaledHorizontalField χ) Set.univ :=
    ((contDiff_scaledHorizontalField hχ).of_le (by exact_mod_cast hl)).contDiffOn
  have hχ' : ContDiff ℝ l (χ ∘ R) := hχ.comp R.contDiff
  have hX1' : ContDiffOn ℝ 1 (scaledHorizontalField (χ ∘ R)) Set.univ :=
    ((contDiff_scaledHorizontalField hχ').of_le (by exact_mod_cast hl)).contDiffOn
  have hsol : ∀ p, ∀ s : ℝ, HasDerivAt
      (fun s ↦ R (ODE.localFlow Set.univ (scaledHorizontalField χ) (-s) p))
      (scaledHorizontalField (χ ∘ R)
        (R (ODE.localFlow Set.univ (scaledHorizontalField χ) (-s) p))) s := fun p s ↦ by
    have hd := (hc.hasDerivAt_localFlow isOpen_univ hX1 (-s) (mem_univ p)).scomp s
      (hasDerivAt_id' s).neg
    simpa only [Function.comp_def, neg_one_smul, hR_field] using R.hasFDerivAt.comp_hasDerivAt s hd
  have hc' : ODE.IsCompleteOn Set.univ (scaledHorizontalField (χ ∘ R)) :=
    ODE.isCompleteOn_of_forall_exists_solution isOpen_univ hX1' fun p _ ↦
      ⟨fun s ↦ R (ODE.localFlow Set.univ (scaledHorizontalField χ) (-s) (R p)),
        by simp [hR_inv], fun s ↦ ⟨mem_univ _, hsol (R p) s⟩⟩
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, 0]
  have hRq : R q = WithLp.toLp 2 ![-x, 0] := by ext i; fin_cases i <;> simp [R, q]; ring
  have hfl_eq : ∀ t : ℝ, ODE.localFlow Set.univ (scaledHorizontalField (χ ∘ R)) t (R q) =
      R (ODE.localFlow Set.univ (scaledHorizontalField χ) (-t) q) := fun t ↦
    ((ODE.subset_localFlowDomain_and_eqOn_of_solution isOpen_univ hX1' isOpen_univ
      ordConnected_univ (mem_univ 0) (by simp)
      (fun s _ ↦ ⟨mem_univ _, hsol q s⟩)).2 (mem_univ t)).symm
  have htend' := tendsto_localFlow_scaledHorizontalField_neg_axis hl hχ'
    (fun p ↦ hχ_nonneg (R p)) (fun p ↦ (hχ_zero (R p)).trans (hR_zero p)) hc' (neg_lt_zero.mpr hx)
  rw [← hRq] at htend'
  have hR_tend := (R.continuous.tendsto 0).comp (htend'.congr hfl_eq)
  rw [map_zero] at hR_tend
  exact hR_tend.congr fun t ↦ hR_inv _

/-- For every complete $C^l$-Lyapunov function $\tau : \mathbb{R}^2 \to \mathbb{R}$ ($1 \le l$) of
`scaledHorizontalField χ` with $\chi \ge 0$, $\chi(p) = 0 \iff p = 0$, and the explicit non-blowup
completeness assumption `hc : ODE.IsCompleteOn Set.univ (scaledHorizontalField χ)` (cf. the
unconditional concrete witness `chainRecurrentSetOn_ssubset_levelSet_puncturedHorizontalField`),
$\tau(0, 0) < \tau(x, 0)$ for all $x < 0$ and $\tau(x, 0) < \tau(0, 0)$ for all $x > 0$. -/
theorem apply_neg_axis_gt_and_pos_axis_lt_of_scaledHorizontalField {l : ℕ∞} (hl : 1 ≤ l)
    {χ : EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : ContDiff ℝ l χ) (hχ_nonneg : ∀ p, 0 ≤ χ p)
    (hχ_zero : ∀ p, χ p = 0 ↔ p = 0)
    (hc : ODE.IsCompleteOn Set.univ (scaledHorizontalField χ))
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hτ : ODE.IsCompleteLyapunovOn l Set.univ (scaledHorizontalField χ) τ) :
    (∀ x < 0, τ 0 < τ (WithLp.toLp 2 ![x, 0])) ∧
      (∀ x > 0, τ (WithLp.toLp 2 ![x, 0]) < τ 0) := by
  have hτ₁ : ODE.IsCompleteLyapunovOn 1 Set.univ (scaledHorizontalField χ) τ := hτ.of_le hl
  have hcont : Continuous τ := (contDiffOn_univ.mp hτ₁.contDiffOn).continuous
  have hX1 : ContDiffOn ℝ 1 (scaledHorizontalField χ) Set.univ :=
    ((contDiff_scaledHorizontalField hχ).of_le (by exact_mod_cast hl)).contDiffOn
  have hR := chainRecurrentSetOn_scaledHorizontalField hl hχ hχ_nonneg hχ_zero hc
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, 0]
    have hq_notR : q ∈ Set.univ \ ODE.chainRecurrentSetOn Set.univ (scaledHorizontalField χ) := by
      rw [hR]; exact ⟨mem_univ _, toLp_axis_ne_zero hx.ne⟩
    have hstep1 : τ (ODE.localFlow Set.univ (scaledHorizontalField χ) 1 q) < τ q := by
      simpa using hτ₁.apply_localFlow_lt isOpen_univ hX1 hc hq_notR zero_lt_one
    have htend := (hcont.tendsto 0).comp
      (tendsto_localFlow_scaledHorizontalField_neg_axis hl hχ hχ_nonneg hχ_zero hc hx)
    refine (le_of_tendsto htend ?_).trans_lt hstep1
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact ht.eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
      (fun h ↦ (hτ₁.apply_localFlow_lt isOpen_univ hX1 hc hq_notR h).le)
  · let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, 0]
    have hq_notR : q ∈ Set.univ \ ODE.chainRecurrentSetOn Set.univ (scaledHorizontalField χ) := by
      rw [hR]; exact ⟨mem_univ _, toLp_axis_ne_zero hx.ne'⟩
    have hstep1 : τ q < τ (ODE.localFlow Set.univ (scaledHorizontalField χ) (-1) q) := by
      simpa using hτ₁.apply_localFlow_lt isOpen_univ hX1 hc hq_notR (by norm_num : (-1 : ℝ) < 0)
    have htend := (hcont.tendsto 0).comp
      (tendsto_localFlow_scaledHorizontalField_pos_axis hl hχ hχ_nonneg hχ_zero hc hx)
    refine hstep1.trans_le (ge_of_tendsto htend ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact ht.eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
      (fun h ↦ (hτ₁.apply_localFlow_lt isOpen_univ hX1 hc hq_notR (neg_lt_neg h)).le)

/-- For every complete $C^l$-Lyapunov function $\tau$ ($1 \le l$) of `scaledHorizontalField χ`
with $\chi \ge 0$, $\chi(p) = 0 \iff p = 0$, and the explicit non-blowup completeness assumption
`hc : ODE.IsCompleteOn Set.univ (scaledHorizontalField χ)` (cf. the unconditional concrete witness
`chainRecurrentSetOn_ssubset_levelSet_puncturedHorizontalField`), the critical level set
$\{p \in \mathbb{R}^2 \mid \tau(p) = \tau(0)\}$ strictly contains $\mathcal{R}_X = \{0\}$. -/
theorem chainRecurrentSetOn_ssubset_levelSet_scaledHorizontalField {l : ℕ∞} (hl : 1 ≤ l)
    {χ : EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : ContDiff ℝ l χ) (hχ_nonneg : ∀ p, 0 ≤ χ p)
    (hχ_zero : ∀ p, χ p = 0 ↔ p = 0)
    (hc : ODE.IsCompleteOn Set.univ (scaledHorizontalField χ))
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hτ : ODE.IsCompleteLyapunovOn l Set.univ (scaledHorizontalField χ) τ) :
    ODE.chainRecurrentSetOn Set.univ (scaledHorizontalField χ) ⊂ {p | τ p = τ 0} := by
  rw [chainRecurrentSetOn_scaledHorizontalField hl hχ hχ_nonneg hχ_zero hc, ssubset_iff_subset_ne]
  refine ⟨singleton_subset_iff.mpr rfl, ?_⟩
  obtain ⟨hneg, hpos⟩ :=
    apply_neg_axis_gt_and_pos_axis_lt_of_scaledHorizontalField hl hχ hχ_nonneg hχ_zero hc hτ
  have hcont : Continuous τ := (contDiffOn_univ.mp (hτ.of_le hl).contDiffOn).continuous
  let arc : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  have harc_cont : Continuous arc :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
      (continuous_pi (Fin.forall_fin_two.mpr ⟨Real.continuous_cos, Real.continuous_sin⟩))
  have harc0 : arc 0 = WithLp.toLp 2 ![1, 0] := by ext i; fin_cases i <;> simp [arc]
  have harc_pi : arc Real.pi = WithLp.toLp 2 ![-1, 0] := by ext i; fin_cases i <;> simp [arc]
  have hmem_val : τ 0 ∈ Icc ((τ ∘ arc) 0) ((τ ∘ arc) Real.pi) :=
    ⟨by rw [Function.comp_apply, harc0]; exact (hpos 1 one_pos).le,
     by rw [Function.comp_apply, harc_pi]; exact (hneg (-1) (by norm_num)).le⟩
  obtain ⟨θ₀, -, hθ₀⟩ :=
    intermediate_value_Icc Real.pi_pos.le (hcont.comp harc_cont).continuousOn hmem_val
  have hne : arc θ₀ ≠ 0 := fun h0 ↦ by
    have hc0 : Real.cos θ₀ = 0 := by simpa [arc] using congr_arg (fun v ↦ v 0) h0
    have hs0 : Real.sin θ₀ = 0 := by simpa [arc] using congr_arg (fun v ↦ v 1) h0
    have hcs := Real.cos_sq_add_sin_sq θ₀; rw [hc0, hs0] at hcs; norm_num at hcs
  exact fun heq ↦ hne (mem_singleton_iff.mp (heq ▸ hθ₀))

/-- `puncturedHorizontalField` instantiates `scaledHorizontalField` with
$\chi(p) = \|p\|^2 / (1 + \|p\|^2)$. -/
theorem puncturedHorizontalField_eq_scaledHorizontalField :
    puncturedHorizontalField =
      scaledHorizontalField (fun p ↦ ‖p‖ ^ 2 / (1 + ‖p‖ ^ 2)) := by
  ext p i; fin_cases i <;> simp

end ScaledHorizontalField

/-! ### 3. Conley complete Lyapunov comparison (Remark 2.9) -/

section ConleyComparison

/-- Continuous complete Lyapunov function in the sense of Conley on $U \subseteq \mathbb{R}^n$ for
$X$: $\tau$ is continuous on $U$, strictly decreases along positive-time local-flow trajectories
starting in $U \setminus \mathcal{R}_X$, has nowhere-dense image $\tau(\mathcal{R}_X)$, and
separates chain-transitive components of $\mathcal{R}_X$. -/
def IsConleyCompleteLyapunovOn {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContinuousOn τ U ∧
    (∀ p ∈ U \ ODE.chainRecurrentSetOn U X, ∀ t > 0,
      (t, p) ∈ ODE.localFlowDomain U X → τ (ODE.localFlow U X t p) < τ p) ∧
    IsNowhereDense (τ '' ODE.chainRecurrentSetOn U X) ∧
    ∀ r ∈ τ '' ODE.chainRecurrentSetOn U X, ∃ p ∈ ODE.chainRecurrentSetOn U X,
      τ ⁻¹' {r} ∩ ODE.chainRecurrentSetOn U X = ODE.chainTransitiveComponentOn U X p

/-- Unapplied definitional expansion of `IsConleyCompleteLyapunovOn`. -/
lemma isConleyCompleteLyapunovOn_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsConleyCompleteLyapunovOn U X τ ↔
      ContinuousOn τ U ∧
        (∀ p ∈ U \ ODE.chainRecurrentSetOn U X, ∀ t > 0,
          (t, p) ∈ ODE.localFlowDomain U X → τ (ODE.localFlow U X t p) < τ p) ∧
        IsNowhereDense (τ '' ODE.chainRecurrentSetOn U X) ∧
        ∀ r ∈ τ '' ODE.chainRecurrentSetOn U X, ∃ p ∈ ODE.chainRecurrentSetOn U X,
          τ ⁻¹' {r} ∩ ODE.chainRecurrentSetOn U X =
            ODE.chainTransitiveComponentOn U X p := Iff.rfl

/-- Characterization of `IsConleyCompleteLyapunovOn`. -/
@[simp, grind =]
lemma isConleyCompleteLyapunovOn_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsConleyCompleteLyapunovOn U X τ ↔
      ContinuousOn τ U ∧
        (∀ p ∈ U \ ODE.chainRecurrentSetOn U X, ∀ t > 0,
          (t, p) ∈ ODE.localFlowDomain U X → τ (ODE.localFlow U X t p) < τ p) ∧
        IsNowhereDense (τ '' ODE.chainRecurrentSetOn U X) ∧
        ∀ r ∈ τ '' ODE.chainRecurrentSetOn U X, ∃ p ∈ ODE.chainRecurrentSetOn U X,
          τ ⁻¹' {r} ∩ ODE.chainRecurrentSetOn U X =
            ODE.chainTransitiveComponentOn U X p := Iff.rfl

/-- Every complete $C^l$-Lyapunov function (`ODE.IsCompleteLyapunovOn`) is a complete Lyapunov
function in the sense of Conley (`IsConleyCompleteLyapunovOn`), and when $1 \le l$ and $X$ is
$C^1$ on open $U$, its gradient vanishes at every chain-recurrent point. -/
theorem isConleyCompleteLyapunovOn_of_isCompleteLyapunovOn {n : ℕ} {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ 1 X U)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ODE.IsCompleteLyapunovOn l U X τ) :
    IsConleyCompleteLyapunovOn U X τ ∧
      ∀ p ∈ ODE.chainRecurrentSetOn U X, ∇ τ p = 0 := by
  obtain ⟨hτ_lyap, hdec, hnd, hcomp⟩ := ODE.isCompleteLyapunovOn_iff.mp hτ
  exact ⟨⟨hτ_lyap.contDiffOn.continuousOn, hdec, hnd, hcomp⟩,
    fun _ hp ↦ hτ.gradient_eq_zero_of_mem_chainRecurrentSetOn hl hU hX hp⟩

/-- Smooth Conley complete Lyapunov function with nonvanishing gradient on $\mathcal{R}_X$: on
$U = \mathbb{R}^2$ for `puncturedHorizontalField`, the smooth linear function $\tau(p) = -p_0$
satisfies `IsConleyCompleteLyapunovOn` yet has $\nabla \tau(0) \neq 0$ at $0 \in \mathcal{R}_X$. -/
theorem exists_contDiff_conleyCompleteLyapunov_gradient_ne_zero :
    ∃ τ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) τ ∧
        IsConleyCompleteLyapunovOn Set.univ puncturedHorizontalField τ ∧
        0 ∈ ODE.chainRecurrentSetOn Set.univ puncturedHorizontalField ∧
        ∇ τ 0 ≠ 0 := by
  let proj₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let τ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ -proj₀ p
  have hR := chainRecurrentSetOn_puncturedHorizontalField
  have h0R : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      ODE.chainRecurrentSetOn Set.univ puncturedHorizontalField := by
    rw [hR]; exact mem_singleton 0
  have hχ : ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p‖ ^ 2 / (1 + ‖p‖ ^ 2)) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p‖ ^ 2 / (1 + ‖p‖ ^ 2)) =
      proj₀ ∘ puncturedHorizontalField by ext p; simp [proj₀]]
    exact proj₀.contDiff.comp contDiff_puncturedHorizontalField
  have hχ_zero : ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ^ 2 / (1 + ‖p‖ ^ 2) = 0 ↔ p = 0 := fun p ↦ by
    rw [div_eq_zero_iff]
    exact ⟨fun h ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (h.resolve_right (by positivity))),
      fun hp ↦ Or.inl (by simp [hp])⟩
  have hc_sc : ODE.IsCompleteOn Set.univ
      (scaledHorizontalField fun p ↦ ‖p‖ ^ 2 / (1 + ‖p‖ ^ 2)) :=
    puncturedHorizontalField_eq_scaledHorizontalField ▸ isCompleteOn_puncturedHorizontalField
  refine ⟨τ, proj₀.contDiff.neg, ⟨proj₀.continuous.neg.continuousOn, ?_, ?_, ?_⟩, h0R, ?_⟩
  · intro p hp t ht _
    have hp_ne : p ≠ 0 := by rw [hR, Set.mem_sdiff, mem_singleton_iff] at hp; exact hp.2
    rw [puncturedHorizontalField_eq_scaledHorizontalField]
    have hsm : p 0 < ODE.localFlow Set.univ
        (scaledHorizontalField fun p ↦ ‖p‖ ^ 2 / (1 + ‖p‖ ^ 2)) t p 0 := by
      simpa using strictMono_localFlow_scaledHorizontalField_zero (le_top : (1 : ℕ∞) ≤ ⊤) hχ
        (fun _ ↦ by positivity) hχ_zero hc_sc hp_ne ht
    exact neg_lt_neg hsm
  · rw [hR, image_singleton]; exact TauCeti.isNowhereDense_singleton (τ 0)
  · rintro r ⟨p, hp, rfl⟩
    have hp0 : p = 0 := by rwa [hR, mem_singleton_iff] at hp
    subst hp0; refine ⟨0, h0R, Subset.antisymm ?_ ?_⟩
    · intro q hq
      have hq0 : q = 0 := by have := hq.2; rwa [hR, mem_singleton_iff] at this
      subst hq0
      exact ODE.mem_chainTransitiveComponentOn_iff.mpr
        (ODE.mem_chainRecurrentSetOn_iff.mp h0R).chainTransitiveRelOn_self
    · intro q hq
      have hq0 : q = 0 := by
        have := ODE.chainTransitiveComponentOn_subset hq; rwa [hR, mem_singleton_iff] at this
      subst hq0; exact ⟨rfl, h0R⟩
  · intro hg0
    have hdτ : HasFDerivAt τ (-proj₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 :=
      proj₀.hasFDerivAt.neg
    have hval : ⟪∇ τ 0, EuclideanSpace.single 0 1⟫_ℝ = -1 := by
      rw [← Dynamics.orbitalDeriv_eq_inner_gradient (fun _ ↦ EuclideanSpace.single 0 1) τ 0,
        Dynamics.orbitalDeriv_def, hdτ.fderiv]
      simp [proj₀]
    rw [hg0, inner_zero_left] at hval; norm_num at hval

/-- Inflection-point sharpness for complete $C^\infty$-Lyapunov functions: on $U = \mathbb{R}^1$,
there exist a smooth complete vector field $X$, a complete $C^\infty$-Lyapunov function $\tau$ on
$U$, and a point $p \in U \setminus \mathcal{R}_X$ at which $\dot{\tau}_X(p) = 0$ and
$\nabla \tau(p) = 0$. -/
theorem exists_isCompleteLyapunovOn_orbitalDeriv_eq_zero :
    ∃ (X : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (τ : EuclideanSpace ℝ (Fin 1) → ℝ) (p : EuclideanSpace ℝ (Fin 1)),
      ContDiffOn ℝ (⊤ : ℕ∞) X Set.univ ∧ ODE.IsCompleteOn Set.univ X ∧
        ODE.IsCompleteLyapunovOn ⊤ Set.univ X τ ∧
        p ∈ Set.univ \ ODE.chainRecurrentSetOn Set.univ X ∧
        Dynamics.orbitalDeriv X τ p = 0 ∧ ∇ τ p = 0 := by
  obtain ⟨hU, hX, hc, -, -, hτ, -, -, -, -, -, hno⟩ :=
    not_exists_modified_lyapunov_criticalSet_cubicDrift
  by_contra hall
  push Not at hall
  have hneg : ∀ p ∈ Set.univ \ ODE.chainRecurrentSetOn Set.univ _,
      Dynamics.orbitalDeriv _ _ p < 0 := fun p hp ↦ by
    refine lt_of_le_of_ne (hτ.isLyapunovOn.orbitalDeriv_nonpos hp.1) fun horb ↦ ?_
    exact hall _ _ p hX hc hτ hp horb ((hτ.isLyapunovOn.orbitalDeriv_eq_zero_iff hp.1).mp horb)
  refine hno ⟨_, eqOn_refl _ _, ?_⟩
  ext p
  simp only [Set.mem_ofPred_eq, mem_univ, true_and]
  refine ⟨fun hg ↦ by_contra fun hpR ↦ (hneg p ⟨mem_univ p, hpR⟩).ne ?_,
    fun hpR ↦ hτ.gradient_eq_zero_of_mem_chainRecurrentSetOn (le_top : (1 : ℕ∞) ≤ ⊤) hU
      (hX.of_le (by simp)) hpR⟩
  rw [Dynamics.orbitalDeriv_eq_inner_gradient, hg, inner_zero_left]

end ConleyComparison

/-! ### 4. Concrete $C^1$-not-$C^2$ shear profile witness (Remark 2.11(b)) -/

section ConcreteShearWitness

private lemma hasDerivAt_mul_abs (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * |t|) (2 * |u|) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : (fun t : ℝ ↦ t * |t|) =ᶠ[𝓝 u] fun t ↦ -(t ^ 2) := by
      filter_upwards [Iio_mem_nhds hu] with t ht; rw [abs_of_neg ht]; ring
    have hd : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-(2 * u)) u := by
      simpa using (hasDerivAt_pow 2 u).fun_neg
    rw [abs_of_neg hu]; exact (hd.congr_of_eventuallyEq hev).congr_deriv (by ring)
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hev : (fun t : ℝ ↦ t⁻¹ • ((0 + t) * |0 + t| - 0 * |0|)) =ᶠ[𝓝[≠] 0] fun t ↦ |t| := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht; simp [inv_mul_cancel_left₀ ht']
    exact ((continuous_abs.tendsto' 0 0 abs_zero).mono_left nhdsWithin_le_nhds).congr' hev.symm
  · have hev : (fun t : ℝ ↦ t * |t|) =ᶠ[𝓝 u] fun t ↦ t ^ 2 := by
      filter_upwards [Ioi_mem_nhds hu] with t ht; rw [abs_of_pos ht]; ring
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    rw [abs_of_pos hu]; exact hd.congr_of_eventuallyEq hev

/-- Bounded strictly positive $C^1$ profile
$\chi(y) = 2 + (y - 1/2)|y - 1/2| / (1 + (y - 1/2)^2)$ whose derivative is non-differentiable at
$y = 1 / 2$. -/
def shiftedAbsBoundedProfile (y : ℝ) : ℝ :=
  2 + (y - 1 / 2) * |y - 1 / 2| / (1 + (y - 1 / 2) ^ 2)

/-- Unapplied definitional formula for `shiftedAbsBoundedProfile`. -/
lemma shiftedAbsBoundedProfile_def :
    shiftedAbsBoundedProfile =
      fun y ↦ 2 + (y - 1 / 2) * |y - 1 / 2| / (1 + (y - 1 / 2) ^ 2) := by rfl

/-- Pointwise evaluation formula for `shiftedAbsBoundedProfile`. -/
@[simp, grind =]
lemma shiftedAbsBoundedProfile_apply (y : ℝ) :
    shiftedAbsBoundedProfile y =
      2 + (y - 1 / 2) * |y - 1 / 2| / (1 + (y - 1 / 2) ^ 2) := by rfl

private lemma shiftedAbsBoundedProfile_mem_Ioo (y : ℝ) :
    shiftedAbsBoundedProfile y ∈ Ioo (1 : ℝ) 3 := by
  rw [shiftedAbsBoundedProfile_apply]
  let u : ℝ := y - 1 / 2
  have hden : 0 < 1 + u ^ 2 := by positivity
  have habs : |u * |u| / (1 + u ^ 2)| < 1 := by
    rw [abs_div, abs_mul, abs_abs, ← sq, sq_abs, abs_of_pos hden]
    exact (div_lt_one hden).mpr (by linarith)
  obtain ⟨h1, h2⟩ := abs_lt.mp habs
  dsimp only [u] at h1 h2; exact ⟨by linarith, by linarith⟩

/-- Global strict positivity of `shiftedAbsBoundedProfile`. -/
theorem shiftedAbsBoundedProfile_pos (y : ℝ) : 0 < shiftedAbsBoundedProfile y :=
  zero_lt_one.trans (shiftedAbsBoundedProfile_mem_Ioo y).1

/-- `shiftedAbsBoundedProfile` is $C^1$ on $\mathbb{R}$. -/
theorem contDiff_one_shiftedAbsBoundedProfile :
    ContDiff ℝ 1 shiftedAbsBoundedProfile := by
  have hmul_abs : ContDiff ℝ 1 (fun u : ℝ ↦ u * |u|) := by
    refine contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hasDerivAt_mul_abs u).differentiableAt, ?_⟩
    rw [show deriv (fun u : ℝ ↦ u * |u|) = fun u ↦ 2 * |u| from
      funext fun u ↦ (hasDerivAt_mul_abs u).deriv]
    exact continuous_const.mul continuous_abs
  have hshift : ContDiff ℝ 1 (fun y : ℝ ↦ y - 1 / 2) := contDiff_id.sub contDiff_const
  exact contDiff_const.add
    ((hmul_abs.comp hshift).div (contDiff_const.add (hshift.pow 2)) fun _ ↦ by positivity)

/-- The derivative of `shiftedAbsBoundedProfile` is not differentiable at $y = 1 / 2$. -/
theorem not_differentiableAt_deriv_shiftedAbsBoundedProfile :
    ¬ DifferentiableAt ℝ (deriv shiftedAbsBoundedProfile) (1 / 2) := by
  intro hd_χ'
  have hχ_diff : Differentiable ℝ shiftedAbsBoundedProfile :=
    contDiff_one_shiftedAbsBoundedProfile.differentiable one_ne_zero
  have hident : (fun y : ℝ ↦ 2 * |y - 1 / 2|) = fun y ↦
      (1 + (y - 1 / 2) ^ 2) * deriv shiftedAbsBoundedProfile y +
        2 * (y - 1 / 2) * (shiftedAbsBoundedProfile y - 2) := by
    funext y
    have hd_lhs : HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) * |t - 1 / 2|) (2 * |y - 1 / 2|) y := by
      simpa [Function.comp_def] using
        (hasDerivAt_mul_abs (y - 1 / 2)).scomp y ((hasDerivAt_id' y).sub_const (1 / 2))
    have hd_poly : HasDerivAt (fun t : ℝ ↦ 1 + (t - 1 / 2) ^ 2) (2 * (y - 1 / 2)) y :=
      ((((hasDerivAt_id' y).sub_const (1 / 2)).pow 2).const_add 1).congr_deriv (by ring)
    have hfn_eq : (fun t : ℝ ↦ (t - 1 / 2) * |t - 1 / 2|) =
        fun t ↦ (1 + (t - 1 / 2) ^ 2) * (shiftedAbsBoundedProfile t - 2) := by
      funext t; rw [shiftedAbsBoundedProfile_apply]
      have hden : 1 + (t - 1 / 2) ^ 2 ≠ 0 := by positivity
      field_simp [hden]; ring
    rw [hfn_eq] at hd_lhs
    linarith [hd_lhs.unique (hd_poly.mul ((hχ_diff y).hasDerivAt.sub_const 2))]
  have hd_abs : DifferentiableAt ℝ (fun y : ℝ ↦ 2 * |y - 1 / 2|) (1 / 2) := by
    rw [hident]
    exact ((differentiableAt_const _ |>.add ((differentiableAt_id.sub_const _).pow 2)).mul
      hd_χ').add (((differentiableAt_id.sub_const _).const_mul 2).mul
        ((hχ_diff (1 / 2)).sub_const 2))
  have hd := hd_abs.hasDerivAt
  have hd_lin : HasDerivAt (fun y : ℝ ↦ 2 * (y - 1 / 2)) 2 (1 / 2) :=
    (((hasDerivAt_id' (1 / 2 : ℝ)).sub_const (1 / 2)).const_mul 2).congr_deriv (by ring)
  have hd_r : HasDerivWithinAt (fun y : ℝ ↦ 2 * |y - 1 / 2|) 2 (Ici (1 / 2)) (1 / 2) :=
    hd_lin.hasDerivWithinAt.congr (fun _ hy ↦ by rw [abs_of_nonneg (sub_nonneg.mpr hy)]) (by simp)
  have hd_l : HasDerivWithinAt (fun y : ℝ ↦ 2 * |y - 1 / 2|) (-2) (Iic (1 / 2)) (1 / 2) :=
    hd_lin.fun_neg.hasDerivWithinAt.congr
      (fun _ hy ↦ by rw [abs_of_nonpos (sub_nonpos.mpr hy)]; ring) (by simp)
  have hc_pos := (uniqueDiffWithinAt_Ici (1 / 2)).eq_deriv _ hd.hasDerivWithinAt hd_r
  have hc_neg := (uniqueDiffWithinAt_Iic (1 / 2)).eq_deriv _ hd.hasDerivWithinAt hd_l
  linarith

/-- `shiftedAbsBoundedProfile` is not $C^2$ at $y = 1 / 2$. -/
theorem not_contDiffAt_two_shiftedAbsBoundedProfile :
    ¬ ContDiffAt ℝ 2 shiftedAbsBoundedProfile (1 / 2) := by
  intro hcd2
  obtain ⟨u, hu_nhds, hcd_u⟩ := hcd2.contDiffOn le_rfl (by simp)
  obtain ⟨v, hv_u, hv_open, hv_mem⟩ := _root_.mem_nhds_iff.mp hu_nhds
  have hcd_v : ContDiffOn ℝ (1 + 1) shiftedAbsBoundedProfile v := hcd_u.mono hv_u
  have hder_v := ((contDiffOn_succ_iff_deriv_of_isOpen hv_open).mp hcd_v).2.2
  exact not_differentiableAt_deriv_shiftedAbsBoundedProfile
    ((hder_v.differentiableOn one_ne_zero).differentiableAt (hv_open.mem_nhds hv_mem))

/-- Concrete $C^1$-optimality witness on $[0, 1]^2$: no function $\tau_K : \mathbb{R}^2 \to
\mathbb{R}$ satisfying $\dot{\tau}_K = -1$ along `horizontalShearField shiftedAbsBoundedProfile`
on $[0, 1]^2$ can be $C^2$ on the open unit square $(0, 1)^2$. -/
theorem not_contDiffOn_two_of_shiftedAbsBoundedProfile
    {τ_K : EuclideanSpace ℝ (Fin 2) → ℝ}
    (horb : ∀ p ∈ {q : EuclideanSpace ℝ (Fin 2) | q 0 ∈ Icc (0 : ℝ) 1 ∧ q 1 ∈ Icc (0 : ℝ) 1},
      Dynamics.orbitalDeriv (horizontalShearField shiftedAbsBoundedProfile) τ_K p = -1) :
    ¬ ContDiffOn ℝ 2 τ_K
      {q : EuclideanSpace ℝ (Fin 2) | q 0 ∈ Ioo (0 : ℝ) 1 ∧ q 1 ∈ Ioo (0 : ℝ) 1} := by
  let V : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q : EuclideanSpace ℝ (Fin 2) | q 0 ∈ Ioo (0 : ℝ) 1 ∧ q 1 ∈ Ioo (0 : ℝ) 1}
  intro hτ_V
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hV_open : IsOpen V :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)
  have hτ_diff : DifferentiableOn ℝ τ_K V :=
    (hτ_V.of_le (by norm_num)).differentiableOn one_ne_zero
  have horb_V : ∀ p ∈ V,
      Dynamics.orbitalDeriv (horizontalShearField shiftedAbsBoundedProfile) τ_K p = -1 :=
    fun p hp ↦ horb p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hχ_cd := contDiff_one_shiftedAbsBoundedProfile
  have hχ_diff : Differentiable ℝ shiftedAbsBoundedProfile := hχ_cd.differentiable one_ne_zero
  let q : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ (1 / 4 + (1 / 8) * shiftedAbsBoundedProfile y) • e₀ + y • e₁
  let q₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun y ↦ (1 / 4 : ℝ) • e₀ + y • e₁
  have hq_eq : ∀ y, q y = WithLp.toLp 2 ![1 / 4 + (1 / 8) * shiftedAbsBoundedProfile y, y] := by
    intro y; ext i; fin_cases i <;> simp [q, e₀, e₁]
  have hq₀_eq : ∀ y, q₀ y = WithLp.toLp 2 ![1 / 4, y] := by
    intro y; ext i; fin_cases i <;> simp [q₀, e₀, e₁]
  have hq_mem : ∀ y ∈ Ioo (0 : ℝ) 1, q y ∈ V := fun y hy ↦ by
    have hb := shiftedAbsBoundedProfile_mem_Ioo y
    rw [hq_eq]; refine ⟨?_, hy⟩; simp only [Matrix.cons_val_zero]
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hq₀_mem : ∀ y ∈ Ioo (0 : ℝ) 1, q₀ y ∈ V := fun y hy ↦ by
    rw [hq₀_eq]; exact ⟨by simp; norm_num, hy⟩
  have hshift_const : ∀ y ∈ Ioo (0 : ℝ) 1, τ_K (q y) - τ_K (q₀ y) = -1 / 8 := fun y hy ↦ by
    have hb := shiftedAbsBoundedProfile_mem_Ioo y
    have hsh := apply_horizontalShear_shift_sub_eq_neg le_rfl hχ_cd hV_open hτ_diff horb_V
      (x := 1 / 4) (y := y) (t := 1 / 8) (by norm_num) fun s hs ↦ by
        refine ⟨?_, hy⟩; simp only [Matrix.cons_val_zero]
        exact ⟨by nlinarith [hs.1, hb.1], by nlinarith [hs.1, hs.2, hb.1, hb.2]⟩
    rw [hq_eq, hq₀_eq]; linarith
  have hev_der : deriv shiftedAbsBoundedProfile =ᶠ[𝓝 (1 / 2)] fun y ↦
      8 * shiftedAbsBoundedProfile y * (fderiv ℝ τ_K (q y) e₁ - fderiv ℝ τ_K (q₀ y) e₁) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] with y hy
    have hd_q : HasDerivAt q (((1 / 8) * deriv shiftedAbsBoundedProfile y) • e₀ + e₁) y :=
      ((((hχ_diff y).hasDerivAt.const_mul (1 / 8)).const_add (1 / 4)).smul_const e₀).add
        (((hasDerivAt_id' y).smul_const e₁).congr_deriv (one_smul _ _))
    have hd_q₀ : HasDerivAt q₀ e₁ y :=
      ((hasDerivAt_const y ((1 / 4 : ℝ) • e₀)).fun_add
        (((hasDerivAt_id' y).smul_const e₁).congr_deriv (one_smul _ _))).congr_deriv (zero_add e₁)
    have hd1 := ((hτ_diff.differentiableAt (hV_open.mem_nhds (hq_mem y hy))).hasFDerivAt
      |>.comp_hasDerivAt y hd_q).sub
      ((hτ_diff.differentiableAt (hV_open.mem_nhds (hq₀_mem y hy))).hasFDerivAt
        |>.comp_hasDerivAt y hd_q₀)
    have hd0 : HasDerivAt (fun t ↦ τ_K (q t) - τ_K (q₀ t)) 0 y :=
      (hasDerivAt_const y (-1 / 8 : ℝ)).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ hshift_const t ht)
    have hzero := hd1.unique hd0
    rw [map_add, map_smul, smul_eq_mul] at hzero
    have horb_qy := horb_V (q y) (hq_mem y hy)
    rw [Dynamics.orbitalDeriv_def, horizontalShearField_def,
      show q y 1 = y by simp [q, e₀, e₁], map_smul, smul_eq_mul] at horb_qy
    change shiftedAbsBoundedProfile y * (fderiv ℝ τ_K (q y)) e₀ = -1 at horb_qy
    have hlin : 1 / 8 * deriv shiftedAbsBoundedProfile y * (fderiv ℝ τ_K (q y)) e₀ =
        -((fderiv ℝ τ_K (q y)) e₁ - (fderiv ℝ τ_K (q₀ y)) e₁) := by linarith
    calc deriv shiftedAbsBoundedProfile y
        = -(deriv shiftedAbsBoundedProfile y *
            (shiftedAbsBoundedProfile y * (fderiv ℝ τ_K (q y)) e₀)) := by rw [horb_qy]; ring
      _ = -8 * shiftedAbsBoundedProfile y *
            (1 / 8 * deriv shiftedAbsBoundedProfile y * (fderiv ℝ τ_K (q y)) e₀) := by ring
      _ = 8 * shiftedAbsBoundedProfile y *
            ((fderiv ℝ τ_K (q y)) e₁ - (fderiv ℝ τ_K (q₀ y)) e₁) := by rw [hlin]; ring
  have hfder_e1 : DifferentiableOn ℝ (fun p ↦ fderiv ℝ τ_K p e₁) V :=
    ((ContinuousLinearMap.apply ℝ ℝ e₁).contDiff.comp_contDiffOn
      (hτ_V.fderiv_of_isOpen hV_open (by norm_num))).differentiableOn one_ne_zero
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hq_da : DifferentiableAt ℝ q (1 / 2) :=
    ((differentiableAt_const _ |>.add ((hχ_diff (1 / 2)).const_mul _)).smul_const e₀).add
      (differentiableAt_id.smul_const e₁)
  have hq₀_da : DifferentiableAt ℝ q₀ (1 / 2) :=
    (differentiableAt_const _).add (differentiableAt_id.smul_const e₁)
  have hrhs_da : DifferentiableAt ℝ (fun y ↦ 8 * shiftedAbsBoundedProfile y *
      (fderiv ℝ τ_K (q y) e₁ - fderiv ℝ τ_K (q₀ y) e₁)) (1 / 2) :=
    ((hχ_diff (1 / 2)).const_mul 8).mul
      (((hfder_e1.differentiableAt (hV_open.mem_nhds (hq_mem _ h12))).comp (1 / 2) hq_da).sub
        ((hfder_e1.differentiableAt (hV_open.mem_nhds (hq₀_mem _ h12))).comp (1 / 2) hq₀_da))
  exact not_differentiableAt_deriv_shiftedAbsBoundedProfile
    (hrhs_da.congr_of_eventuallyEq hev_der)

end ConcreteShearWitness

end Papers.arxiv_2107_00634
