module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Tadano, Yoshihiko Susuki, Atsushi
   Ishigame, "Asymptotic Assessment of Distribution Voltage Profile Using a Nonlinear ODE
   Model", arXiv:2101.09945 (v1), https://arxiv.org/abs/2101.09945, DOI:
   https://doi.org/10.1587/nolta.13.149. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09945.PerturbationDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Perturbation Existence, Uniqueness, and Truncated Expansions

This module formalizes Theorem 3.2 (``), Theorem 3.3 (``), and
the truncated regular perturbation expansions (`\eqref{eqn:per}`) of Section 3.1–3.2 of Haruki
Tadano, Yoshihiko Susuki, and Atsushi Ishigame, *Asymptotic Assessment of Distribution Voltage
Profile Using a Nonlinear ODE Model* (`arXiv:2101.09945v1`).

## Main declarations

- `Papers.arxiv_2101_09945.hasDerivWithinAt_integral_of_continuousOn_Icc`,
  `Papers.arxiv_2101_09945.derivWithin_integral_of_continuousOn_Icc`,
  `Papers.arxiv_2101_09945.contDiffOn_integral_of_continuousOn_Icc`,
  `Papers.arxiv_2101_09945.eqOn_of_derivWithin_eq_of_eq_at`: shared Fundamental Theorem of
  Calculus and uniqueness engine on $[0, L]$.
- `Papers.arxiv_2101_09945.existsUnique_order1PerturbationSolution`..`order4`,
  `Papers.arxiv_2101_09945.exists_unique_perturbationSolutions_up_to_order4`,
  `Papers.arxiv_2101_09945.exists_unique_perturbationHierarchy4`: **Theorem 3.2**
  (``, `\eqref{eqn:nthode}`), existence, $C^1([0, L])$ regularity, and
  simultaneous 4-level uniqueness for orders $n = 1, \ldots, 4$.
- `Papers.arxiv_2101_09945.isHigherOrderVWSolution_pertVN_pertWN`,
  `Papers.arxiv_2101_09945.exists_unique_higherOrderVWSolution`,
  `Papers.arxiv_2101_09945.eqOn_of_isHigherOrderVWSequence`: **Theorem 3.3**
  (``, `\eqref{eqn:v34}`), existence, $C^1([0, L])$ regularity, single-order and
  inductive all-orders uniqueness of $(v_n, w_n)$ for all $n \ge 3$.
- `Papers.arxiv_2101_09945.asympTheta4`, `Papers.arxiv_2101_09945.asympV`,
  `Papers.arxiv_2101_09945.asympS4`, `Papers.arxiv_2101_09945.asympW`,
  `Papers.arxiv_2101_09945.hasTPBVBoundary_asymp`: truncated asymptotic expansion polynomials
  (`\eqref{eqn:per}`), boundary verification, and $C^1([0, L])$ regularity.

## Source correspondence

- ``, `` (Theorem 3.2, lines 441–461) $\leftrightarrow$
  `existsUnique_order1PerturbationSolution`..`order4`,
  `exists_unique_perturbationSolutions_up_to_order4`,
  `exists_unique_perturbationHierarchy4`
- ``, `` (Theorem 3.3, lines 464–480) $\leftrightarrow$
  `isHigherOrderVWSolution_pertVN_pertWN`, `exists_unique_higherOrderVWSolution`,
  `eqOn_of_isHigherOrderVWSequence`
- `` (lines 297–310) $\leftrightarrow$ `asympTheta4`, `asympV`, `asympS4`,
  `asympW`, `hasTPBVBoundary_asymp`, `contDiffOn_asympTheta4`, `contDiffOn_asympV`,
  `contDiffOn_asympS4`, `contDiffOn_asympW`

## Formalization notes

See `Papers/arxiv_2101_09945/PerturbationErrata.lean` and
`Papers/arxiv_2101_09945/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2101_09945

open MeasureTheory

/-! ### Initial-Value Integration and Uniqueness Engine on $[0, L]$ -/

/-- The definite integral $x \mapsto \int_{x_0}^x f(\xi)\,d\xi$ of a continuous function $f$ on
$[0, L]$ has derivative $f(x)$ within $[0, L]$ at every $x \in [0, L]$. -/
theorem hasDerivWithinAt_integral_of_continuousOn_Icc {L : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 L)) {x0 x : ℝ}
    (hx0 : x0 ∈ Set.Icc 0 L) (hx : x ∈ Set.Icc 0 L) :
    HasDerivWithinAt (fun u ↦ ∫ ξ in x0..u, f ξ) (f x) (Set.Icc 0 L) x := by
  have : Fact (x ∈ Set.Icc 0 L) := ⟨hx⟩
  have hint : IntervalIntegrable f volume x0 x :=
    (hf.mono (Set.uIcc_subset_Icc hx0 hx)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter f (nhdsWithin x (Set.Icc 0 L)) volume :=
    hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
  exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas (hf x hx)

/-- On $[0, L]$ ($L > 0$), the derivative within $[0, L]$ of $x \mapsto \int_{x_0}^x f(\xi)\,d\xi$
for $f \in C^0[0, L]$ and $x_0 \in [0, L]$ equals $f(x)$ at every $x \in [0, L]$. -/
theorem derivWithin_integral_of_continuousOn_Icc {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 L)) {x0 x : ℝ}
    (hx0 : x0 ∈ Set.Icc 0 L) (hx : x ∈ Set.Icc 0 L) :
    derivWithin (fun u ↦ ∫ ξ in x0..u, f ξ) (Set.Icc 0 L) x = f x :=
  (hasDerivWithinAt_integral_of_continuousOn_Icc hf hx0 hx).derivWithin (uniqueDiffOn_Icc hL x hx)

/-- On $[0, L]$ ($L > 0$), the definite integral $x \mapsto \int_{x_0}^x f(\xi)\,d\xi$ of any
continuous function $f \in C^0[0, L]$ from basepoint $x_0 \in [0, L]$ belongs to $C^1([0, L])$. -/
theorem contDiffOn_integral_of_continuousOn_Icc {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 L)) {x0 : ℝ} (hx0 : x0 ∈ Set.Icc 0 L) :
    ContDiffOn ℝ 1 (fun u ↦ ∫ ξ in x0..u, f ξ) (Set.Icc 0 L) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hL)]
  refine ⟨fun x hx ↦
    (hasDerivWithinAt_integral_of_continuousOn_Icc hf hx0 hx).differentiableWithinAt,
    hf.congr (fun x hx ↦ derivWithin_integral_of_continuousOn_Icc hL hf hx0 hx)⟩

/-- On $[0, L]$ ($L > 0$), the definite integral $x \mapsto \int_0^x f(\xi)\,d\xi$ of
$f \in C^0[0, L]$ has derivative $f(x)$ within $[0, L]$ for all $x \in [0, L]$. -/
theorem derivWithin_integral_zero_of_continuousOn_Icc {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 L)) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    derivWithin (fun u ↦ ∫ ξ in (0 : ℝ)..u, f ξ) (Set.Icc 0 L) x = f x :=
  derivWithin_integral_of_continuousOn_Icc hL hf (Set.left_mem_Icc.2 hL.le) hx

/-- On $[0, L]$ ($L > 0$), the definite integral $x \mapsto \int_0^x f(\xi)\,d\xi$ of
$f \in C^0[0, L]$ belongs to $C^1([0, L])$. -/
theorem contDiffOn_integral_zero_of_continuousOn_Icc {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 L)) :
    ContDiffOn ℝ 1 (fun u ↦ ∫ ξ in (0 : ℝ)..u, f ξ) (Set.Icc 0 L) :=
  contDiffOn_integral_of_continuousOn_Icc hL hf (Set.left_mem_Icc.2 hL.le)

/-- On $[0, L]$ ($L > 0$), the definite integral $x \mapsto \int_L^x f(\xi)\,d\xi$ of
$f \in C^0[0, L]$ has derivative $f(x)$ within $[0, L]$ for all $x \in [0, L]$. -/
theorem derivWithin_integral_right_of_continuousOn_Icc {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 L)) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    derivWithin (fun u ↦ ∫ ξ in L..u, f ξ) (Set.Icc 0 L) x = f x :=
  derivWithin_integral_of_continuousOn_Icc hL hf (Set.right_mem_Icc.2 hL.le) hx

/-- On $[0, L]$ ($L > 0$), the definite integral $x \mapsto \int_L^x f(\xi)\,d\xi$ of
$f \in C^0[0, L]$ belongs to $C^1([0, L])$. -/
theorem contDiffOn_integral_right_of_continuousOn_Icc {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 L)) :
    ContDiffOn ℝ 1 (fun u ↦ ∫ ξ in L..u, f ξ) (Set.Icc 0 L) :=
  contDiffOn_integral_of_continuousOn_Icc hL hf (Set.right_mem_Icc.2 hL.le)

/-- Two $C^1([0, L])$ functions with the same derivative within $[0, L]$ on $[0, L]$ ($L > 0$) that
agree at a point $x_0 \in [0, L]$ agree everywhere on $[0, L]$. -/
theorem eqOn_of_derivWithin_eq_of_eq_at {L : ℝ} (hL : 0 < L) {g1 g2 : ℝ → ℝ}
    (hg1 : ContDiffOn ℝ 1 g1 (Set.Icc 0 L)) (hg2 : ContDiffOn ℝ 1 g2 (Set.Icc 0 L))
    (hd : ∀ x ∈ Set.Icc 0 L, derivWithin g1 (Set.Icc 0 L) x = derivWithin g2 (Set.Icc 0 L) x)
    {x0 : ℝ} (hx0 : x0 ∈ Set.Icc 0 L) (h0 : g1 x0 = g2 x0) :
    Set.EqOn g1 g2 (Set.Icc 0 L) := by
  have hU : UniqueDiffOn ℝ (Set.Icc 0 L) := uniqueDiffOn_Icc hL
  have hd1 : DifferentiableOn ℝ g1 (Set.Icc 0 L) := hg1.differentiableOn one_ne_zero
  have hd2 : DifferentiableOn ℝ g2 (Set.Icc 0 L) := hg2.differentiableOn one_ne_zero
  have hderiv_zero : ∀ x ∈ Set.Ico 0 L, derivWithin (g1 - g2) (Set.Icc 0 L) x = 0 := by
    intro x hx
    have hx' : x ∈ Set.Icc 0 L := Set.Ico_subset_Icc_self hx
    rw [((hd1 x hx').hasDerivWithinAt.sub (hd2 x hx').hasDerivWithinAt).derivWithin (hU x hx'),
      hd x hx', sub_self]
  have hconst := constant_of_derivWithin_zero (hd1.sub hd2) hderiv_zero
  have hx0_sub := hconst x0 hx0
  intro x hx
  have hx_sub := hconst x hx
  simp only [Pi.sub_apply] at hx0_sub hx_sub
  linarith

/-- Two $C^1([0, L])$ functions on $[0, L]$ ($L > 0$) whose derivatives within $[0, L]$ agree on
$[0, L]$ and that take the same value at $x = 0$ agree everywhere on $[0, L]$. -/
theorem eqOn_of_derivWithin_eq_of_eq_zero {L : ℝ} (hL : 0 < L) {g1 g2 : ℝ → ℝ}
    (hg1 : ContDiffOn ℝ 1 g1 (Set.Icc 0 L)) (hg2 : ContDiffOn ℝ 1 g2 (Set.Icc 0 L))
    (hd : ∀ x ∈ Set.Icc 0 L, derivWithin g1 (Set.Icc 0 L) x = derivWithin g2 (Set.Icc 0 L) x)
    (h0 : g1 0 = g2 0) : Set.EqOn g1 g2 (Set.Icc 0 L) :=
  eqOn_of_derivWithin_eq_of_eq_at hL hg1 hg2 hd (Set.left_mem_Icc.2 hL.le) h0

/-- Two $C^1([0, L])$ functions on $[0, L]$ ($L > 0$) whose derivatives within $[0, L]$ agree on
$[0, L]$ and that take the same value at $x = L$ agree everywhere on $[0, L]$. -/
theorem eqOn_of_derivWithin_eq_of_eq_right {L : ℝ} (hL : 0 < L) {g1 g2 : ℝ → ℝ}
    (hg1 : ContDiffOn ℝ 1 g1 (Set.Icc 0 L)) (hg2 : ContDiffOn ℝ 1 g2 (Set.Icc 0 L))
    (hd : ∀ x ∈ Set.Icc 0 L, derivWithin g1 (Set.Icc 0 L) x = derivWithin g2 (Set.Icc 0 L) x)
    (hR : g1 L = g2 L) : Set.EqOn g1 g2 (Set.Icc 0 L) :=
  eqOn_of_derivWithin_eq_of_eq_at hL hg1 hg2 hd (Set.right_mem_Icc.2 hL.le) hR

/-- Any $C^1([0, L])$ function $g$ on $[0, L]$ ($L > 0$) with vanishing derivative within $[0, L]$
and terminal value $g(L) = 0$ vanishes identically on $[0, L]$. -/
theorem eqOn_zero_of_derivWithin_eq_zero_of_eq_right {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Set.Icc 0 L))
    (hd : ∀ x ∈ Set.Icc 0 L, derivWithin g (Set.Icc 0 L) x = 0)
    (hR : g L = 0) : Set.EqOn g (fun _ ↦ 0) (Set.Icc 0 L) := by
  refine eqOn_of_derivWithin_eq_of_eq_right hL hg contDiffOn_const (fun x hx ↦ ?_) hR
  rw [hd x hx, (hasDerivWithinAt_const x (Set.Icc 0 L) (0 : ℝ)).derivWithin
    (uniqueDiffOn_Icc hL x hx)]

/-! ### Theorem 3.2 (``): Existence, $C^1$ Regularity, and Uniqueness -/

private theorem continuousOn_order1SIntegrand {L G B : ℝ} {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ContinuousOn (fun x ↦ (B * pTilde x - G * qTilde x) / (G ^ 2 + B ^ 2)) (Set.Icc 0 L) :=
  ((continuousOn_const.mul hp).sub (continuousOn_const.mul hq)).div_const (G ^ 2 + B ^ 2)

private theorem continuousOn_order1WIntegrand {L G B : ℝ} {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ContinuousOn (fun x ↦ - (G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) (Set.Icc 0 L) :=
  ((continuousOn_const.mul hp).add (continuousOn_const.mul hq)).neg.div_const (G ^ 2 + B ^ 2)

theorem contDiffOn_pertS1 {L : ℝ} (hL : 0 < L) (G B : ℝ) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ContDiffOn ℝ 1 (pertS1 L G B pTilde qTilde) (Set.Icc 0 L) := by
  rw [pertS1_def]
  exact contDiffOn_integral_right_of_continuousOn_Icc hL (continuousOn_order1SIntegrand hp hq)

theorem contDiffOn_pertW1 {L : ℝ} (hL : 0 < L) (G B : ℝ) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ContDiffOn ℝ 1 (pertW1 L G B pTilde qTilde) (Set.Icc 0 L) := by
  rw [pertW1_def]
  exact contDiffOn_integral_right_of_continuousOn_Icc hL (continuousOn_order1WIntegrand hp hq)

theorem contDiffOn_pertTheta1 {L : ℝ} (hL : 0 < L) (G B : ℝ) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ContDiffOn ℝ 1 (pertTheta1 L G B pTilde qTilde) (Set.Icc 0 L) := by
  rw [pertTheta1_def]
  exact contDiffOn_integral_zero_of_continuousOn_Icc hL
    (contDiffOn_pertS1 hL G B hp hq).continuousOn.neg

theorem contDiffOn_pertV1 {L : ℝ} (hL : 0 < L) (G B : ℝ) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ContDiffOn ℝ 1 (pertV1 L G B pTilde qTilde) (Set.Icc 0 L) := by
  rw [pertV1_def]
  exact contDiffOn_integral_zero_of_continuousOn_Icc hL
    (contDiffOn_pertW1 hL G B hp hq).continuousOn

/-- The canonical 1st-order integral tuple $(\theta_1, v_1, s_1, w_1)$ is a $C^1([0, L])$ solution
of `\eqref{eqn:per1}` (Theorem 3.2, $n = 1$ existence). -/
theorem isOrder1PerturbationSolution_pert1 {L : ℝ} (hL : 0 < L) {G B : ℝ}
    (hGB : G ^ 2 + B ^ 2 ≠ 0) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    IsOrder1PerturbationSolution L G B pTilde qTilde
      (pertTheta1 L G B pTilde qTilde) (pertV1 L G B pTilde qTilde)
      (pertS1 L G B pTilde qTilde) (pertW1 L G B pTilde qTilde) := by
  have hs1 := contDiffOn_pertS1 hL G B hp hq
  have hw1 := contDiffOn_pertW1 hL G B hp hq
  rw [isOrder1PerturbationSolution_iff, hasPerturbationBoundary_iff]
  refine ⟨hGB, contDiffOn_pertTheta1 hL G B hp hq, contDiffOn_pertV1 hL G B hp hq, hs1, hw1,
    ?_, ?_, ?_, ?_, pertTheta1_zero L G B pTilde qTilde, pertV1_zero L G B pTilde qTilde,
    pertS1_self L G B pTilde qTilde, pertW1_self L G B pTilde qTilde⟩
  · intro _ hx; rw [pertTheta1_def]
    exact derivWithin_integral_zero_of_continuousOn_Icc hL hs1.continuousOn.neg hx
  · intro _ hx; rw [pertV1_def]
    exact derivWithin_integral_zero_of_continuousOn_Icc hL hw1.continuousOn hx
  · intro _ hx; rw [pertS1_def]
    exact derivWithin_integral_right_of_continuousOn_Icc hL
      (continuousOn_order1SIntegrand hp hq) hx
  · intro _ hx; rw [pertW1_def]
    exact derivWithin_integral_right_of_continuousOn_Icc hL
      (continuousOn_order1WIntegrand hp hq) hx

/-- Uniqueness on $[0, L]$ for the 1st-order linear perturbation problem `\eqref{eqn:per1}`
(Theorem 3.2, $n = 1$ uniqueness). -/
theorem eqOn_of_isOrder1PerturbationSolution {L : ℝ} (hL : 0 < L) {G B : ℝ}
    {pTilde qTilde θ1 v1 s1 w1 : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L))
    (h : IsOrder1PerturbationSolution L G B pTilde qTilde θ1 v1 s1 w1) :
    Set.EqOn θ1 (pertTheta1 L G B pTilde qTilde) (Set.Icc 0 L) ∧
    Set.EqOn v1 (pertV1 L G B pTilde qTilde) (Set.Icc 0 L) ∧
    Set.EqOn s1 (pertS1 L G B pTilde qTilde) (Set.Icc 0 L) ∧
    Set.EqOn w1 (pertW1 L G B pTilde qTilde) (Set.Icc 0 L) := by
  rw [isOrder1PerturbationSolution_iff, hasPerturbationBoundary_iff] at h
  have h0 := isOrder1PerturbationSolution_pert1 hL h.1 hp hq
  rw [isOrder1PerturbationSolution_iff, hasPerturbationBoundary_iff] at h0
  rcases h with ⟨_, hθ1, hv1, hs1, hw1, hdθ1, hdv1, hds1, hdw1, hbθ1, hbv1, hbs1, hbw1⟩
  rcases h0 with ⟨_, hθ1_0, hv1_0, hs1_0, hw1_0, hdθ1_0, hdv1_0, hds1_0, hdw1_0,
    hbθ1_0, hbv1_0, hbs1_0, hbw1_0⟩
  have hEq_s1 := eqOn_of_derivWithin_eq_of_eq_right hL hs1 hs1_0
    (fun x hx ↦ by rw [hds1 x hx, hds1_0 x hx]) (hbs1.trans hbs1_0.symm)
  have hEq_w1 := eqOn_of_derivWithin_eq_of_eq_right hL hw1 hw1_0
    (fun x hx ↦ by rw [hdw1 x hx, hdw1_0 x hx]) (hbw1.trans hbw1_0.symm)
  refine ⟨eqOn_of_derivWithin_eq_of_eq_zero hL hθ1 hθ1_0
      (fun x hx ↦ by rw [hdθ1 x hx, hdθ1_0 x hx, hEq_s1 hx]) (hbθ1.trans hbθ1_0.symm),
    eqOn_of_derivWithin_eq_of_eq_zero hL hv1 hv1_0
      (fun x hx ↦ by rw [hdv1 x hx, hdv1_0 x hx, hEq_w1 hx]) (hbv1.trans hbv1_0.symm),
    hEq_s1, hEq_w1⟩

/-- Existence and uniqueness on $[0, L]$ for `\eqref{eqn:per1}` (Theorem 3.2, $n = 1$). -/
theorem existsUnique_order1PerturbationSolution {L : ℝ} (hL : 0 < L) {G B : ℝ}
    (hGB : G ^ 2 + B ^ 2 ≠ 0) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    IsOrder1PerturbationSolution L G B pTilde qTilde
      (pertTheta1 L G B pTilde qTilde) (pertV1 L G B pTilde qTilde)
      (pertS1 L G B pTilde qTilde) (pertW1 L G B pTilde qTilde) ∧
    ∀ θ1 v1 s1 w1 : ℝ → ℝ, IsOrder1PerturbationSolution L G B pTilde qTilde θ1 v1 s1 w1 →
      Set.EqOn θ1 (pertTheta1 L G B pTilde qTilde) (Set.Icc 0 L) ∧
      Set.EqOn v1 (pertV1 L G B pTilde qTilde) (Set.Icc 0 L) ∧
      Set.EqOn s1 (pertS1 L G B pTilde qTilde) (Set.Icc 0 L) ∧
      Set.EqOn w1 (pertW1 L G B pTilde qTilde) (Set.Icc 0 L) :=
  ⟨isOrder1PerturbationSolution_pert1 hL hGB hp hq,
    fun _ _ _ _ h ↦ eqOn_of_isOrder1PerturbationSolution hL hp hq h⟩

theorem contDiffOn_pertW2 {L : ℝ} (hL : 0 < L) (G B : ℝ) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ContDiffOn ℝ 1 (pertW2 L G B pTilde qTilde) (Set.Icc 0 L) := by
  have hs1 := (contDiffOn_pertS1 hL G B hp hq).continuousOn
  have hv1 := (contDiffOn_pertV1 hL G B hp hq).continuousOn
  have hsrc : ContinuousOn
      (fun x ↦ (G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) (Set.Icc 0 L) :=
    ((continuousOn_const.mul hp).add (continuousOn_const.mul hq)).div_const (G ^ 2 + B ^ 2)
  rw [pertW2_def]
  exact contDiffOn_integral_right_of_continuousOn_Icc hL ((hs1.pow 2).add (hsrc.mul hv1))

theorem contDiffOn_pertTheta2 {L : ℝ} (hL : 0 < L) (G B : ℝ) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ContDiffOn ℝ 1 (pertTheta2 L G B pTilde qTilde) (Set.Icc 0 L) := by
  have hs1 := (contDiffOn_pertS1 hL G B hp hq).continuousOn
  have hv1 := (contDiffOn_pertV1 hL G B hp hq).continuousOn
  rw [pertTheta2_def]
  exact contDiffOn_integral_zero_of_continuousOn_Icc hL ((continuousOn_const.mul hv1).mul hs1)

theorem contDiffOn_pertV2 {L : ℝ} (hL : 0 < L) (G B : ℝ) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ContDiffOn ℝ 1 (pertV2 L G B pTilde qTilde) (Set.Icc 0 L) := by
  rw [pertV2_def]
  exact contDiffOn_integral_zero_of_continuousOn_Icc hL
    (contDiffOn_pertW2 hL G B hp hq).continuousOn

/-- The canonical 2nd-order integral tuple $(\theta_2, v_2, s_2, w_2)$ is a $C^1([0, L])$ solution
of `\eqref{eqn:per2}` (Theorem 3.2, $n = 2$ existence). -/
theorem isOrder2PerturbationSolution_pert2 {L : ℝ} (hL : 0 < L) {G B : ℝ}
    (hGB : G ^ 2 + B ^ 2 ≠ 0) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    IsOrder2PerturbationSolution L G B pTilde qTilde
      (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde)
      (pertTheta2 L G B pTilde qTilde) (pertV2 L G B pTilde qTilde)
      pertS2 (pertW2 L G B pTilde qTilde) := by
  have hs1 := (contDiffOn_pertS1 hL G B hp hq).continuousOn
  have hv1 := (contDiffOn_pertV1 hL G B hp hq).continuousOn
  have hw2 := contDiffOn_pertW2 hL G B hp hq
  have hsrc : ContinuousOn
      (fun x ↦ (G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) (Set.Icc 0 L) :=
    ((continuousOn_const.mul hp).add (continuousOn_const.mul hq)).div_const (G ^ 2 + B ^ 2)
  rw [isOrder2PerturbationSolution_iff, hasPerturbationBoundary_iff]
  refine ⟨hGB, contDiffOn_pertTheta2 hL G B hp hq, contDiffOn_pertV2 hL G B hp hq,
    by rw [pertS2_def]; exact contDiffOn_const, hw2, ?_, ?_, ?_, ?_,
    pertTheta2_zero L G B pTilde qTilde, pertV2_zero L G B pTilde qTilde,
    pertS2_apply L, pertW2_self L G B pTilde qTilde⟩
  · intro _ hx; rw [pertTheta2_def]
    exact derivWithin_integral_zero_of_continuousOn_Icc hL
      ((continuousOn_const.mul hv1).mul hs1) hx
  · intro _ hx; rw [pertV2_def]
    exact derivWithin_integral_zero_of_continuousOn_Icc hL hw2.continuousOn hx
  · intro x hx; rw [pertS2_def]
    exact (hasDerivWithinAt_const x (Set.Icc 0 L) (0 : ℝ)).derivWithin (uniqueDiffOn_Icc hL x hx)
  · intro _ hx; rw [pertW2_def]
    exact derivWithin_integral_right_of_continuousOn_Icc hL
      ((hs1.pow 2).add (hsrc.mul hv1)) hx

theorem eqOn_zero_s2_of_isOrder2PerturbationSolution {L : ℝ} (hL : 0 < L) {G B : ℝ}
    {pTilde qTilde v1 s1 θ2 v2 s2 w2 : ℝ → ℝ}
    (h : IsOrder2PerturbationSolution L G B pTilde qTilde v1 s1 θ2 v2 s2 w2) :
    Set.EqOn s2 (fun _ ↦ 0) (Set.Icc 0 L) := by
  rw [isOrder2PerturbationSolution_iff, hasPerturbationBoundary_iff] at h
  exact eqOn_zero_of_derivWithin_eq_zero_of_eq_right hL h.2.2.2.1 h.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.2.1

theorem eqOn_of_isOrder2PerturbationSolution {L : ℝ} (hL : 0 < L) {G B : ℝ}
    {pTilde qTilde θ2 v2 s2 w2 : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L))
    (h : IsOrder2PerturbationSolution L G B pTilde qTilde
      (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde) θ2 v2 s2 w2) :
    Set.EqOn θ2 (pertTheta2 L G B pTilde qTilde) (Set.Icc 0 L) ∧
    Set.EqOn v2 (pertV2 L G B pTilde qTilde) (Set.Icc 0 L) ∧
    Set.EqOn s2 pertS2 (Set.Icc 0 L) ∧
    Set.EqOn w2 (pertW2 L G B pTilde qTilde) (Set.Icc 0 L) := by
  rw [isOrder2PerturbationSolution_iff, hasPerturbationBoundary_iff] at h
  have h0 := isOrder2PerturbationSolution_pert2 hL h.1 hp hq
  rw [isOrder2PerturbationSolution_iff, hasPerturbationBoundary_iff] at h0
  rcases h with ⟨_, hθ2, hv2, hs2, hw2, hdθ2, hdv2, hds2, hdw2, hbθ2, hbv2, hbs2, hbw2⟩
  rcases h0 with ⟨_, hθ2_0, hv2_0, hs2_0, hw2_0, hdθ2_0, hdv2_0, hds2_0, hdw2_0,
    hbθ2_0, hbv2_0, hbs2_0, hbw2_0⟩
  have hEq_s2 := eqOn_of_derivWithin_eq_of_eq_right hL hs2 hs2_0
    (fun x hx ↦ by rw [hds2 x hx, hds2_0 x hx]) (hbs2.trans hbs2_0.symm)
  have hEq_w2 := eqOn_of_derivWithin_eq_of_eq_right hL hw2 hw2_0
    (fun x hx ↦ by rw [hdw2 x hx, hdw2_0 x hx]) (hbw2.trans hbw2_0.symm)
  refine ⟨eqOn_of_derivWithin_eq_of_eq_zero hL hθ2 hθ2_0
      (fun x hx ↦ by rw [hdθ2 x hx, hdθ2_0 x hx]) (hbθ2.trans hbθ2_0.symm),
    eqOn_of_derivWithin_eq_of_eq_zero hL hv2 hv2_0
      (fun x hx ↦ by rw [hdv2 x hx, hdv2_0 x hx, hEq_w2 hx]) (hbv2.trans hbv2_0.symm),
    hEq_s2, hEq_w2⟩

/-- Existence and uniqueness on $[0, L]$ for `\eqref{eqn:per2}` (Theorem 3.2, $n = 2$). -/
theorem existsUnique_order2PerturbationSolution {L : ℝ} (hL : 0 < L) {G B : ℝ}
    (hGB : G ^ 2 + B ^ 2 ≠ 0) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    IsOrder2PerturbationSolution L G B pTilde qTilde
      (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde)
      (pertTheta2 L G B pTilde qTilde) (pertV2 L G B pTilde qTilde)
      pertS2 (pertW2 L G B pTilde qTilde) ∧
    ∀ θ2 v2 s2 w2 : ℝ → ℝ,
      IsOrder2PerturbationSolution L G B pTilde qTilde
        (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde) θ2 v2 s2 w2 →
        Set.EqOn θ2 (pertTheta2 L G B pTilde qTilde) (Set.Icc 0 L) ∧
        Set.EqOn v2 (pertV2 L G B pTilde qTilde) (Set.Icc 0 L) ∧
        Set.EqOn s2 pertS2 (Set.Icc 0 L) ∧ Set.EqOn w2 (pertW2 L G B pTilde qTilde) (Set.Icc 0 L) :=
  ⟨isOrder2PerturbationSolution_pert2 hL hGB hp hq,
    fun _ _ _ _ h ↦ eqOn_of_isOrder2PerturbationSolution hL hp hq h⟩

/-- General step theorem for `\eqref{eqn:v34}`: for any continuous $s_1, v_{n-2}, v_{n-1} \in
C^0[0, L]$ and $\tilde{p}, \tilde{q} \in C^0[0, L]$ with $G^2 + B^2 \neq 0$, the integral pair
$(v_n, w_n)$ belongs to $C^1([0, L])$ and solves `IsHigherOrderVWSolution` on $[0, L]$. -/
theorem isHigherOrderVWSolution_integralStep {L : ℝ} (hL : 0 < L) {G B : ℝ}
    (hGB : G ^ 2 + B ^ 2 ≠ 0) {pTilde qTilde s1 vPrev2 vPrev1 : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L))
    (hs1 : ContinuousOn s1 (Set.Icc 0 L)) (hvPrev2 : ContinuousOn vPrev2 (Set.Icc 0 L))
    (hvPrev1 : ContinuousOn vPrev1 (Set.Icc 0 L)) :
    let wn := fun x ↦ ∫ ξ in L..x,
      - 3 * (s1 ξ) ^ 2 * vPrev2 ξ + ((G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2)) * vPrev1 ξ
    let vn := fun x ↦ ∫ ξ in (0 : ℝ)..x, wn ξ
    IsHigherOrderVWSolution L G B pTilde qTilde s1 vPrev2 vPrev1 vn wn := by
  intro wn vn
  have hsrc : ContinuousOn
      (fun x ↦ (G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) (Set.Icc 0 L) :=
    ((continuousOn_const.mul hp).add (continuousOn_const.mul hq)).div_const (G ^ 2 + B ^ 2)
  have hint_w : ContinuousOn
      (fun ξ ↦ - 3 * (s1 ξ) ^ 2 * vPrev2 ξ +
        ((G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2)) * vPrev1 ξ) (Set.Icc 0 L) :=
    ((continuousOn_const.mul (hs1.pow 2)).mul hvPrev2).add (hsrc.mul hvPrev1)
  have hwn := contDiffOn_integral_right_of_continuousOn_Icc hL hint_w
  have hvn := contDiffOn_integral_zero_of_continuousOn_Icc hL hwn.continuousOn
  rw [isHigherOrderVWSolution_iff, hasVWBoundary_iff]
  refine ⟨hGB, hvn, hwn,
    fun _ hx ↦ derivWithin_integral_zero_of_continuousOn_Icc hL hwn.continuousOn hx,
    fun _ hx ↦ derivWithin_integral_right_of_continuousOn_Icc hL hint_w hx,
    intervalIntegral.integral_same, intervalIntegral.integral_same⟩

theorem eqOn_of_isHigherOrderVWSolution {L : ℝ} (hL : 0 < L) {G B : ℝ}
    {pTilde qTilde s1 vPrev2 vPrev1 vn1 wn1 vn2 wn2 : ℝ → ℝ}
    (h1 : IsHigherOrderVWSolution L G B pTilde qTilde s1 vPrev2 vPrev1 vn1 wn1)
    (h2 : IsHigherOrderVWSolution L G B pTilde qTilde s1 vPrev2 vPrev1 vn2 wn2) :
    Set.EqOn vn1 vn2 (Set.Icc 0 L) ∧ Set.EqOn wn1 wn2 (Set.Icc 0 L) := by
  rw [isHigherOrderVWSolution_iff, hasVWBoundary_iff] at h1 h2
  rcases h1 with ⟨_, hvn1, hwn1, hdvn1, hdwn1, hbvn1, hbwn1⟩
  rcases h2 with ⟨_, hvn2, hwn2, hdvn2, hdwn2, hbvn2, hbwn2⟩
  have hEq_w := eqOn_of_derivWithin_eq_of_eq_right hL hwn1 hwn2
    (fun x hx ↦ by rw [hdwn1 x hx, hdwn2 x hx]) (hbwn1.trans hbwn2.symm)
  exact ⟨eqOn_of_derivWithin_eq_of_eq_zero hL hvn1 hvn2
      (fun x hx ↦ by rw [hdvn1 x hx, hdvn2 x hx, hEq_w hx]) (hbvn1.trans hbvn2.symm), hEq_w⟩

theorem isHigherOrderVWSolution_pert3 {L : ℝ} (hL : 0 < L) {G B : ℝ}
    (hGB : G ^ 2 + B ^ 2 ≠ 0) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    IsHigherOrderVWSolution L G B pTilde qTilde
      (pertS1 L G B pTilde qTilde) (pertV1 L G B pTilde qTilde) (pertV2 L G B pTilde qTilde)
      (pertV3 L G B pTilde qTilde) (pertW3 L G B pTilde qTilde) := by
  rw [pertV3_def, pertW3_def]
  exact isHigherOrderVWSolution_integralStep hL hGB hp hq
    (contDiffOn_pertS1 hL G B hp hq).continuousOn
    (contDiffOn_pertV1 hL G B hp hq).continuousOn (contDiffOn_pertV2 hL G B hp hq).continuousOn

theorem contDiffOn_pertW3 {L : ℝ} (hL : 0 < L) (G B : ℝ) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ContDiffOn ℝ 1 (pertW3 L G B pTilde qTilde) (Set.Icc 0 L) := by
  have hs1 := (contDiffOn_pertS1 hL G B hp hq).continuousOn
  have hv1 := (contDiffOn_pertV1 hL G B hp hq).continuousOn
  have hv2 := (contDiffOn_pertV2 hL G B hp hq).continuousOn
  have hsrc : ContinuousOn
      (fun x ↦ (G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) (Set.Icc 0 L) :=
    ((continuousOn_const.mul hp).add (continuousOn_const.mul hq)).div_const (G ^ 2 + B ^ 2)
  rw [pertW3_def]
  exact contDiffOn_integral_right_of_continuousOn_Icc hL
    (((continuousOn_const.mul (hs1.pow 2)).mul hv1).add (hsrc.mul hv2))

theorem contDiffOn_pertV3 {L : ℝ} (hL : 0 < L) (G B : ℝ) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ContDiffOn ℝ 1 (pertV3 L G B pTilde qTilde) (Set.Icc 0 L) := by
  rw [pertV3_def]
  exact contDiffOn_integral_zero_of_continuousOn_Icc hL
    (contDiffOn_pertW3 hL G B hp hq).continuousOn

theorem contDiffOn_pertTheta3 {L : ℝ} (hL : 0 < L) (G B : ℝ) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ContDiffOn ℝ 1 (pertTheta3 L G B pTilde qTilde) (Set.Icc 0 L) := by
  have hs1 := (contDiffOn_pertS1 hL G B hp hq).continuousOn
  have hv1 := (contDiffOn_pertV1 hL G B hp hq).continuousOn
  have hv2 := (contDiffOn_pertV2 hL G B hp hq).continuousOn
  rw [pertTheta3_def]
  exact contDiffOn_integral_zero_of_continuousOn_Icc hL
    (((continuousOn_const.mul (hv1.pow 2)).mul hs1).add
      (((continuousOn_const.mul hv2).add (hv1.pow 2)).mul hs1))

theorem isOrder3PerturbationSolution_pert3 {L : ℝ} (hL : 0 < L) {G B : ℝ}
    (hGB : G ^ 2 + B ^ 2 ≠ 0) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    IsOrder3PerturbationSolution L G B pTilde qTilde
      (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde) (pertV2 L G B pTilde qTilde)
      (pertTheta3 L G B pTilde qTilde) (pertV3 L G B pTilde qTilde)
      pertS3 (pertW3 L G B pTilde qTilde) := by
  have hs1 := (contDiffOn_pertS1 hL G B hp hq).continuousOn
  have hv1 := (contDiffOn_pertV1 hL G B hp hq).continuousOn
  have hv2 := (contDiffOn_pertV2 hL G B hp hq).continuousOn
  have hvw3 := isHigherOrderVWSolution_pert3 hL hGB hp hq
  rw [isHigherOrderVWSolution_iff, hasVWBoundary_iff] at hvw3
  rw [isOrder3PerturbationSolution_iff, hasPerturbationBoundary_iff]
  refine ⟨hGB, contDiffOn_pertTheta3 hL G B hp hq, hvw3.2.1,
    by rw [pertS3_def]; exact contDiffOn_const, hvw3.2.2.1, ?_, hvw3.2.2.2.1, ?_,
    hvw3.2.2.2.2.1, pertTheta3_zero L G B pTilde qTilde, pertV3_zero L G B pTilde qTilde,
    pertS3_apply L, pertW3_self L G B pTilde qTilde⟩
  · intro _ hx; rw [pertTheta3_def]
    exact derivWithin_integral_zero_of_continuousOn_Icc hL
      (((continuousOn_const.mul (hv1.pow 2)).mul hs1).add
        (((continuousOn_const.mul hv2).add (hv1.pow 2)).mul hs1)) hx
  · intro x hx; rw [pertS3_def]
    exact (hasDerivWithinAt_const x (Set.Icc 0 L) (0 : ℝ)).derivWithin (uniqueDiffOn_Icc hL x hx)

theorem eqOn_zero_s3_of_isOrder3PerturbationSolution {L : ℝ} (hL : 0 < L) {G B : ℝ}
    {pTilde qTilde v1 s1 v2 θ3 v3 s3 w3 : ℝ → ℝ}
    (h : IsOrder3PerturbationSolution L G B pTilde qTilde v1 s1 v2 θ3 v3 s3 w3) :
    Set.EqOn s3 (fun _ ↦ 0) (Set.Icc 0 L) := by
  rw [isOrder3PerturbationSolution_iff, hasPerturbationBoundary_iff] at h
  exact eqOn_zero_of_derivWithin_eq_zero_of_eq_right hL h.2.2.2.1 h.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.2.1

theorem eqOn_of_isOrder3PerturbationSolution {L : ℝ} (hL : 0 < L) {G B : ℝ}
    {pTilde qTilde θ3 v3 s3 w3 : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L))
    (h : IsOrder3PerturbationSolution L G B pTilde qTilde
      (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde) (pertV2 L G B pTilde qTilde)
      θ3 v3 s3 w3) :
    Set.EqOn θ3 (pertTheta3 L G B pTilde qTilde) (Set.Icc 0 L) ∧
    Set.EqOn v3 (pertV3 L G B pTilde qTilde) (Set.Icc 0 L) ∧
    Set.EqOn s3 pertS3 (Set.Icc 0 L) ∧ Set.EqOn w3 (pertW3 L G B pTilde qTilde) (Set.Icc 0 L) := by
  have hGB : G ^ 2 + B ^ 2 ≠ 0 := ((isOrder3PerturbationSolution_iff ..).1 h).1
  have h0 := isOrder3PerturbationSolution_pert3 hL hGB hp hq
  have hvw :=
    eqOn_of_isHigherOrderVWSolution hL h.isHigherOrderVWSolution h0.isHigherOrderVWSolution
  have hs3 : Set.EqOn s3 pertS3 (Set.Icc 0 L) := by
    rw [pertS3_def]; exact eqOn_zero_s3_of_isOrder3PerturbationSolution hL h
  rw [isOrder3PerturbationSolution_iff, hasPerturbationBoundary_iff] at h h0
  refine ⟨eqOn_of_derivWithin_eq_of_eq_zero hL h.2.1 h0.2.1
      (fun x hx ↦ by rw [h.2.2.2.2.2.1 x hx, h0.2.2.2.2.2.1 x hx])
      (h.2.2.2.2.2.2.2.2.2.1.trans h0.2.2.2.2.2.2.2.2.2.1.symm),
    hvw.1, hs3, hvw.2⟩

/-- Existence and uniqueness on $[0, L]$ for `\eqref{eqn:per3}` (Theorem 3.2, $n = 3$). -/
theorem existsUnique_order3PerturbationSolution {L : ℝ} (hL : 0 < L) {G B : ℝ}
    (hGB : G ^ 2 + B ^ 2 ≠ 0) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    IsOrder3PerturbationSolution L G B pTilde qTilde
      (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde) (pertV2 L G B pTilde qTilde)
      (pertTheta3 L G B pTilde qTilde) (pertV3 L G B pTilde qTilde)
      pertS3 (pertW3 L G B pTilde qTilde) ∧
    ∀ θ3 v3 s3 w3 : ℝ → ℝ, IsOrder3PerturbationSolution L G B pTilde qTilde
        (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde)
        (pertV2 L G B pTilde qTilde) θ3 v3 s3 w3 →
      Set.EqOn θ3 (pertTheta3 L G B pTilde qTilde) (Set.Icc 0 L) ∧
      Set.EqOn v3 (pertV3 L G B pTilde qTilde) (Set.Icc 0 L) ∧
      Set.EqOn s3 pertS3 (Set.Icc 0 L) ∧ Set.EqOn w3 (pertW3 L G B pTilde qTilde) (Set.Icc 0 L) :=
  ⟨isOrder3PerturbationSolution_pert3 hL hGB hp hq,
    fun _ _ _ _ h ↦ eqOn_of_isOrder3PerturbationSolution hL hp hq h⟩

theorem isHigherOrderVWSolution_pert4 {L : ℝ} (hL : 0 < L) {G B : ℝ}
    (hGB : G ^ 2 + B ^ 2 ≠ 0) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    IsHigherOrderVWSolution L G B pTilde qTilde
      (pertS1 L G B pTilde qTilde) (pertV2 L G B pTilde qTilde) (pertV3 L G B pTilde qTilde)
      (pertV4 L G B pTilde qTilde) (pertW4 L G B pTilde qTilde) := by
  rw [pertV4_def, pertW4_def]
  exact isHigherOrderVWSolution_integralStep hL hGB hp hq
    (contDiffOn_pertS1 hL G B hp hq).continuousOn
    (contDiffOn_pertV2 hL G B hp hq).continuousOn (contDiffOn_pertV3 hL G B hp hq).continuousOn

theorem contDiffOn_pertW4 {L : ℝ} (hL : 0 < L) (G B : ℝ) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ContDiffOn ℝ 1 (pertW4 L G B pTilde qTilde) (Set.Icc 0 L) := by
  have hs1 := (contDiffOn_pertS1 hL G B hp hq).continuousOn
  have hv2 := (contDiffOn_pertV2 hL G B hp hq).continuousOn
  have hv3 := (contDiffOn_pertV3 hL G B hp hq).continuousOn
  have hsrc : ContinuousOn
      (fun x ↦ (G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) (Set.Icc 0 L) :=
    ((continuousOn_const.mul hp).add (continuousOn_const.mul hq)).div_const (G ^ 2 + B ^ 2)
  rw [pertW4_def]
  exact contDiffOn_integral_right_of_continuousOn_Icc hL
    (((continuousOn_const.mul (hs1.pow 2)).mul hv2).add (hsrc.mul hv3))

theorem contDiffOn_pertV4 {L : ℝ} (hL : 0 < L) (G B : ℝ) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ContDiffOn ℝ 1 (pertV4 L G B pTilde qTilde) (Set.Icc 0 L) := by
  rw [pertV4_def]
  exact contDiffOn_integral_zero_of_continuousOn_Icc hL
    (contDiffOn_pertW4 hL G B hp hq).continuousOn

private theorem continuousOn_order4ThetaIntegrand {L : ℝ} (hL : 0 < L) (G B : ℝ)
    {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ContinuousOn (fun ξ ↦
      - 2 * pertV1 L G B pTilde qTilde ξ *
          (4 * (pertV1 L G B pTilde qTilde ξ) ^ 2 * pertS1 L G B pTilde qTilde ξ +
            (2 * pertV2 L G B pTilde qTilde ξ + (pertV1 L G B pTilde qTilde ξ) ^ 2) *
              pertS1 L G B pTilde qTilde ξ) -
        (2 * pertV2 L G B pTilde qTilde ξ + (pertV1 L G B pTilde qTilde ξ) ^ 2) *
          (2 * pertV1 L G B pTilde qTilde ξ * pertS1 L G B pTilde qTilde ξ) -
        2 * (pertV3 L G B pTilde qTilde ξ +
          pertV1 L G B pTilde qTilde ξ * pertV2 L G B pTilde qTilde ξ) *
          (- pertS1 L G B pTilde qTilde ξ)) (Set.Icc 0 L) := by
  have hs1 := (contDiffOn_pertS1 hL G B hp hq).continuousOn
  have hv1 := (contDiffOn_pertV1 hL G B hp hq).continuousOn
  have hv2 := (contDiffOn_pertV2 hL G B hp hq).continuousOn
  have hv3 := (contDiffOn_pertV3 hL G B hp hq).continuousOn
  have h2v2_v1sq : ContinuousOn
      (fun ξ ↦ 2 * pertV2 L G B pTilde qTilde ξ + (pertV1 L G B pTilde qTilde ξ) ^ 2)
      (Set.Icc 0 L) := (continuousOn_const.mul hv2).add (hv1.pow 2)
  exact (((continuousOn_const.mul hv1).mul
      (((continuousOn_const.mul (hv1.pow 2)).mul hs1).add (h2v2_v1sq.mul hs1))).sub
    (h2v2_v1sq.mul ((continuousOn_const.mul hv1).mul hs1))).sub
    ((continuousOn_const.mul (hv3.add (hv1.mul hv2))).mul hs1.neg)

theorem contDiffOn_pertTheta4 {L : ℝ} (hL : 0 < L) (G B : ℝ) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ContDiffOn ℝ 1 (pertTheta4 L G B pTilde qTilde) (Set.Icc 0 L) := by
  rw [pertTheta4_def]
  exact contDiffOn_integral_zero_of_continuousOn_Icc hL
    (continuousOn_order4ThetaIntegrand hL G B hp hq)

theorem isOrder4PerturbationSolution_pert4 {L : ℝ} (hL : 0 < L) {G B : ℝ}
    (hGB : G ^ 2 + B ^ 2 ≠ 0) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    IsOrder4PerturbationSolution L G B pTilde qTilde
      (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde)
      (pertV2 L G B pTilde qTilde) (pertV3 L G B pTilde qTilde)
      (pertTheta4 L G B pTilde qTilde) (pertV4 L G B pTilde qTilde)
      pertS4 (pertW4 L G B pTilde qTilde) := by
  have hvw4 := isHigherOrderVWSolution_pert4 hL hGB hp hq
  rw [isHigherOrderVWSolution_iff, hasVWBoundary_iff] at hvw4
  rw [isOrder4PerturbationSolution_iff, hasPerturbationBoundary_iff]
  refine ⟨hGB, contDiffOn_pertTheta4 hL G B hp hq, hvw4.2.1,
    by rw [pertS4_def]; exact contDiffOn_const, hvw4.2.2.1, ?_, hvw4.2.2.2.1, ?_,
    hvw4.2.2.2.2.1, pertTheta4_zero L G B pTilde qTilde, pertV4_zero L G B pTilde qTilde,
    pertS4_apply L, pertW4_self L G B pTilde qTilde⟩
  · intro _ hx; rw [pertTheta4_def]
    exact derivWithin_integral_zero_of_continuousOn_Icc hL
      (continuousOn_order4ThetaIntegrand hL G B hp hq) hx
  · intro x hx; rw [pertS4_def]
    exact (hasDerivWithinAt_const x (Set.Icc 0 L) (0 : ℝ)).derivWithin (uniqueDiffOn_Icc hL x hx)

theorem eqOn_zero_s4_of_isOrder4PerturbationSolution {L : ℝ} (hL : 0 < L) {G B : ℝ}
    {pTilde qTilde v1 s1 v2 v3 θ4 v4 s4 w4 : ℝ → ℝ}
    (h : IsOrder4PerturbationSolution L G B pTilde qTilde v1 s1 v2 v3 θ4 v4 s4 w4) :
    Set.EqOn s4 (fun _ ↦ 0) (Set.Icc 0 L) := by
  rw [isOrder4PerturbationSolution_iff, hasPerturbationBoundary_iff] at h
  exact eqOn_zero_of_derivWithin_eq_zero_of_eq_right hL h.2.2.2.1 h.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.2.1

theorem eqOn_of_isOrder4PerturbationSolution {L : ℝ} (hL : 0 < L) {G B : ℝ}
    {pTilde qTilde θ4 v4 s4 w4 : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L))
    (h : IsOrder4PerturbationSolution L G B pTilde qTilde
      (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde)
      (pertV2 L G B pTilde qTilde) (pertV3 L G B pTilde qTilde) θ4 v4 s4 w4) :
    Set.EqOn θ4 (pertTheta4 L G B pTilde qTilde) (Set.Icc 0 L) ∧
    Set.EqOn v4 (pertV4 L G B pTilde qTilde) (Set.Icc 0 L) ∧
    Set.EqOn s4 pertS4 (Set.Icc 0 L) ∧ Set.EqOn w4 (pertW4 L G B pTilde qTilde) (Set.Icc 0 L) := by
  have hGB : G ^ 2 + B ^ 2 ≠ 0 := ((isOrder4PerturbationSolution_iff ..).1 h).1
  have h0 := isOrder4PerturbationSolution_pert4 hL hGB hp hq
  have hvw := eqOn_of_isHigherOrderVWSolution hL
    h.isHigherOrderVWSolution h0.isHigherOrderVWSolution
  have hs4 : Set.EqOn s4 pertS4 (Set.Icc 0 L) := by
    rw [pertS4_def]; exact eqOn_zero_s4_of_isOrder4PerturbationSolution hL h
  rw [isOrder4PerturbationSolution_iff, hasPerturbationBoundary_iff] at h h0
  refine ⟨eqOn_of_derivWithin_eq_of_eq_zero hL h.2.1 h0.2.1
      (fun x hx ↦ by rw [h.2.2.2.2.2.1 x hx, h0.2.2.2.2.2.1 x hx])
      (h.2.2.2.2.2.2.2.2.2.1.trans h0.2.2.2.2.2.2.2.2.2.1.symm),
    hvw.1, hs4, hvw.2⟩

/-- Existence and uniqueness on $[0, L]$ for `\eqref{eqn:per4}` (Theorem 3.2, $n = 4$). -/
theorem existsUnique_order4PerturbationSolution {L : ℝ} (hL : 0 < L) {G B : ℝ}
    (hGB : G ^ 2 + B ^ 2 ≠ 0) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    IsOrder4PerturbationSolution L G B pTilde qTilde
      (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde)
      (pertV2 L G B pTilde qTilde) (pertV3 L G B pTilde qTilde)
      (pertTheta4 L G B pTilde qTilde) (pertV4 L G B pTilde qTilde)
      pertS4 (pertW4 L G B pTilde qTilde) ∧
    ∀ θ4 v4 s4 w4 : ℝ → ℝ,
      IsOrder4PerturbationSolution L G B pTilde qTilde
        (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde)
        (pertV2 L G B pTilde qTilde) (pertV3 L G B pTilde qTilde) θ4 v4 s4 w4 →
        Set.EqOn θ4 (pertTheta4 L G B pTilde qTilde) (Set.Icc 0 L) ∧
        Set.EqOn v4 (pertV4 L G B pTilde qTilde) (Set.Icc 0 L) ∧
        Set.EqOn s4 pertS4 (Set.Icc 0 L) ∧ Set.EqOn w4 (pertW4 L G B pTilde qTilde) (Set.Icc 0 L) :=
  ⟨isOrder4PerturbationSolution_pert4 hL hGB hp hq,
    fun _ _ _ _ h ↦ eqOn_of_isOrder4PerturbationSolution hL hp hq h⟩

/-- **Theorem 3.2 (``)**: For a distribution feeder of length $L > 0$ with
constant conductance $G$ and susceptance $B$ ($G^2 + B^2 \neq 0$) and continuous active/reactive
power density shapes $\tilde{p}, \tilde{q} \in C^0[0, L]$, each of the $n$-th order linear
initial-value ODE problems `\eqref{eqn:per1}` to `\eqref{eqn:per4}` ($n = 1, \ldots, 4$) with
boundary conditions `\eqref{eqn:ode0}` has a unique solution
$\boldsymbol{u}_n = (\theta_n, v_n, s_n, w_n) \in C^1([0, L]^4)$ on $[0, L]$. -/
theorem exists_unique_perturbationSolutions_up_to_order4 {L : ℝ} (hL : 0 < L) {G B : ℝ}
    (hGB : G ^ 2 + B ^ 2 ≠ 0) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    (IsOrder1PerturbationSolution L G B pTilde qTilde
      (pertTheta1 L G B pTilde qTilde) (pertV1 L G B pTilde qTilde)
      (pertS1 L G B pTilde qTilde) (pertW1 L G B pTilde qTilde) ∧
    ∀ θ1 v1 s1 w1 : ℝ → ℝ, IsOrder1PerturbationSolution L G B pTilde qTilde θ1 v1 s1 w1 →
      Set.EqOn θ1 (pertTheta1 L G B pTilde qTilde) (Set.Icc 0 L) ∧
      Set.EqOn v1 (pertV1 L G B pTilde qTilde) (Set.Icc 0 L) ∧
      Set.EqOn s1 (pertS1 L G B pTilde qTilde) (Set.Icc 0 L) ∧
      Set.EqOn w1 (pertW1 L G B pTilde qTilde) (Set.Icc 0 L)) ∧
    (IsOrder2PerturbationSolution L G B pTilde qTilde
      (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde)
      (pertTheta2 L G B pTilde qTilde) (pertV2 L G B pTilde qTilde)
      pertS2 (pertW2 L G B pTilde qTilde) ∧
    ∀ θ2 v2 s2 w2 : ℝ → ℝ, IsOrder2PerturbationSolution L G B pTilde qTilde
        (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde) θ2 v2 s2 w2 →
      Set.EqOn θ2 (pertTheta2 L G B pTilde qTilde) (Set.Icc 0 L) ∧
      Set.EqOn v2 (pertV2 L G B pTilde qTilde) (Set.Icc 0 L) ∧
      Set.EqOn s2 pertS2 (Set.Icc 0 L) ∧ Set.EqOn w2 (pertW2 L G B pTilde qTilde) (Set.Icc 0 L)) ∧
    (IsOrder3PerturbationSolution L G B pTilde qTilde
      (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde) (pertV2 L G B pTilde qTilde)
      (pertTheta3 L G B pTilde qTilde) (pertV3 L G B pTilde qTilde)
      pertS3 (pertW3 L G B pTilde qTilde) ∧
    ∀ θ3 v3 s3 w3 : ℝ → ℝ, IsOrder3PerturbationSolution L G B pTilde qTilde
        (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde)
        (pertV2 L G B pTilde qTilde) θ3 v3 s3 w3 →
      Set.EqOn θ3 (pertTheta3 L G B pTilde qTilde) (Set.Icc 0 L) ∧
      Set.EqOn v3 (pertV3 L G B pTilde qTilde) (Set.Icc 0 L) ∧
      Set.EqOn s3 pertS3 (Set.Icc 0 L) ∧ Set.EqOn w3 (pertW3 L G B pTilde qTilde) (Set.Icc 0 L)) ∧
    (IsOrder4PerturbationSolution L G B pTilde qTilde
      (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde)
      (pertV2 L G B pTilde qTilde) (pertV3 L G B pTilde qTilde)
      (pertTheta4 L G B pTilde qTilde) (pertV4 L G B pTilde qTilde)
      pertS4 (pertW4 L G B pTilde qTilde) ∧
    ∀ θ4 v4 s4 w4 : ℝ → ℝ, IsOrder4PerturbationSolution L G B pTilde qTilde
        (pertV1 L G B pTilde qTilde) (pertS1 L G B pTilde qTilde)
        (pertV2 L G B pTilde qTilde) (pertV3 L G B pTilde qTilde) θ4 v4 s4 w4 →
      Set.EqOn θ4 (pertTheta4 L G B pTilde qTilde) (Set.Icc 0 L) ∧
      Set.EqOn v4 (pertV4 L G B pTilde qTilde) (Set.Icc 0 L) ∧
      Set.EqOn s4 pertS4 (Set.Icc 0 L) ∧ Set.EqOn w4 (pertW4 L G B pTilde qTilde) (Set.Icc 0 L)) :=
  ⟨existsUnique_order1PerturbationSolution hL hGB hp hq,
    existsUnique_order2PerturbationSolution hL hGB hp hq,
    existsUnique_order3PerturbationSolution hL hGB hp hq,
    existsUnique_order4PerturbationSolution hL hGB hp hq⟩

private theorem isOrder2PerturbationSolution_congr {L G B : ℝ}
    {pTilde qTilde v1 v1' s1 s1' θ2 v2 s2 w2 : ℝ → ℝ}
    (hv1 : Set.EqOn v1 v1' (Set.Icc 0 L)) (hs1 : Set.EqOn s1 s1' (Set.Icc 0 L))
    (h : IsOrder2PerturbationSolution L G B pTilde qTilde v1 s1 θ2 v2 s2 w2) :
    IsOrder2PerturbationSolution L G B pTilde qTilde v1' s1' θ2 v2 s2 w2 := by
  rw [isOrder2PerturbationSolution_iff] at h ⊢
  rcases h with ⟨hGB, hθ, hv, hs, hw, hdθ, hdv, hds, hdw, hb⟩
  exact ⟨hGB, hθ, hv, hs, hw, fun x hx ↦ by rw [hdθ x hx, hv1 hx, hs1 hx], hdv, hds,
    fun x hx ↦ by rw [hdw x hx, hv1 hx, hs1 hx], hb⟩

private theorem isOrder3PerturbationSolution_congr {L G B : ℝ}
    {pTilde qTilde v1 v1' s1 s1' v2 v2' θ3 v3 s3 w3 : ℝ → ℝ}
    (hv1 : Set.EqOn v1 v1' (Set.Icc 0 L)) (hs1 : Set.EqOn s1 s1' (Set.Icc 0 L))
    (hv2 : Set.EqOn v2 v2' (Set.Icc 0 L))
    (h : IsOrder3PerturbationSolution L G B pTilde qTilde v1 s1 v2 θ3 v3 s3 w3) :
    IsOrder3PerturbationSolution L G B pTilde qTilde v1' s1' v2' θ3 v3 s3 w3 := by
  rw [isOrder3PerturbationSolution_iff] at h ⊢
  rcases h with ⟨hGB, hθ, hv, hs, hw, hdθ, hdv, hds, hdw, hb⟩
  exact ⟨hGB, hθ, hv, hs, hw, fun x hx ↦ by rw [hdθ x hx, hv1 hx, hs1 hx, hv2 hx], hdv, hds,
    fun x hx ↦ by rw [hdw x hx, hv1 hx, hs1 hx, hv2 hx], hb⟩

private theorem isOrder4PerturbationSolution_congr {L G B : ℝ}
    {pTilde qTilde v1 v1' s1 s1' v2 v2' v3 v3' θ4 v4 s4 w4 : ℝ → ℝ}
    (hv1 : Set.EqOn v1 v1' (Set.Icc 0 L)) (hs1 : Set.EqOn s1 s1' (Set.Icc 0 L))
    (hv2 : Set.EqOn v2 v2' (Set.Icc 0 L)) (hv3 : Set.EqOn v3 v3' (Set.Icc 0 L))
    (h : IsOrder4PerturbationSolution L G B pTilde qTilde v1 s1 v2 v3 θ4 v4 s4 w4) :
    IsOrder4PerturbationSolution L G B pTilde qTilde v1' s1' v2' v3' θ4 v4 s4 w4 := by
  rw [isOrder4PerturbationSolution_iff] at h ⊢
  rcases h with ⟨hGB, hθ, hv, hs, hw, hdθ, hdv, hds, hdw, hb⟩
  exact ⟨hGB, hθ, hv, hs, hw,
    fun x hx ↦ by rw [hdθ x hx, hv1 hx, hs1 hx, hv2 hx, hv3 hx], hdv, hds,
    fun x hx ↦ by rw [hdw x hx, hs1 hx, hv2 hx, hv3 hx], hb⟩

/-- **Theorem 3.2 (``, `\eqref{eqn:nthode}`, simultaneous 4-level
uniqueness)**: any coupled 1st- through 4th-order solution tuple
$(\boldsymbol{u}_1, \boldsymbol{u}_2, \boldsymbol{u}_3, \boldsymbol{u}_4)$ of `\eqref{eqn:per1}`–
`\eqref{eqn:per4}` with homogeneous boundary conditions `\eqref{eqn:ode0}` on $[0, L]$ ($L > 0$)
agrees on $[0, L]$ with the canonical explicit integral hierarchy `(pertTheta1, ..., pertW4)`. -/
theorem exists_unique_perturbationHierarchy4 {L : ℝ} (hL : 0 < L) {G B : ℝ}
    {pTilde qTilde θ1 v1 s1 w1 θ2 v2 s2 w2 θ3 v3 s3 w3 θ4 v4 s4 w4 : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L))
    (h1 : IsOrder1PerturbationSolution L G B pTilde qTilde θ1 v1 s1 w1)
    (h2 : IsOrder2PerturbationSolution L G B pTilde qTilde v1 s1 θ2 v2 s2 w2)
    (h3 : IsOrder3PerturbationSolution L G B pTilde qTilde v1 s1 v2 θ3 v3 s3 w3)
    (h4 : IsOrder4PerturbationSolution L G B pTilde qTilde v1 s1 v2 v3 θ4 v4 s4 w4) :
    Set.EqOn θ1 (pertTheta1 L G B pTilde qTilde) (Set.Icc 0 L) ∧
    Set.EqOn v1 (pertV1 L G B pTilde qTilde) (Set.Icc 0 L) ∧
    Set.EqOn s1 (pertS1 L G B pTilde qTilde) (Set.Icc 0 L) ∧
    Set.EqOn w1 (pertW1 L G B pTilde qTilde) (Set.Icc 0 L) ∧
    Set.EqOn θ2 (pertTheta2 L G B pTilde qTilde) (Set.Icc 0 L) ∧
    Set.EqOn v2 (pertV2 L G B pTilde qTilde) (Set.Icc 0 L) ∧
    Set.EqOn s2 pertS2 (Set.Icc 0 L) ∧
    Set.EqOn w2 (pertW2 L G B pTilde qTilde) (Set.Icc 0 L) ∧
    Set.EqOn θ3 (pertTheta3 L G B pTilde qTilde) (Set.Icc 0 L) ∧
    Set.EqOn v3 (pertV3 L G B pTilde qTilde) (Set.Icc 0 L) ∧
    Set.EqOn s3 pertS3 (Set.Icc 0 L) ∧
    Set.EqOn w3 (pertW3 L G B pTilde qTilde) (Set.Icc 0 L) ∧
    Set.EqOn θ4 (pertTheta4 L G B pTilde qTilde) (Set.Icc 0 L) ∧
    Set.EqOn v4 (pertV4 L G B pTilde qTilde) (Set.Icc 0 L) ∧
    Set.EqOn s4 pertS4 (Set.Icc 0 L) ∧
    Set.EqOn w4 (pertW4 L G B pTilde qTilde) (Set.Icc 0 L) := by
  obtain ⟨hθ1, hv1, hs1, hw1⟩ := eqOn_of_isOrder1PerturbationSolution hL hp hq h1
  obtain ⟨hθ2, hv2, hs2, hw2⟩ := eqOn_of_isOrder2PerturbationSolution hL hp hq
    (isOrder2PerturbationSolution_congr hv1 hs1 h2)
  obtain ⟨hθ3, hv3, hs3, hw3⟩ := eqOn_of_isOrder3PerturbationSolution hL hp hq
    (isOrder3PerturbationSolution_congr hv1 hs1 hv2 h3)
  obtain ⟨hθ4, hv4, hs4, hw4⟩ := eqOn_of_isOrder4PerturbationSolution hL hp hq
    (isOrder4PerturbationSolution_congr hv1 hs1 hv2 hv3 h4)
  exact ⟨hθ1, hv1, hs1, hw1, hθ2, hv2, hs2, hw2, hθ3, hv3, hs3, hw3, hθ4, hv4, hs4, hw4⟩

/-! ### Theorem 3.3 (``): Higher-Order $(v_n, w_n)$ Solutions for All $n \ge 3$ -/

theorem contDiffOn_pertVN {L : ℝ} (hL : 0 < L) (G B : ℝ) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ∀ n : ℕ, ContDiffOn ℝ 1 (pertVN L G B pTilde qTilde n) (Set.Icc 0 L) := by
  intro n; induction n using Nat.strong_induction_on with | ind k ih =>
    rcases k with _ | _ | _ | m
    · rw [pertVN_zero_def]; exact contDiffOn_const
    · rw [pertVN_one]; exact contDiffOn_pertV1 hL G B hp hq
    · rw [pertVN_two]; exact contDiffOn_pertV2 hL G B hp hq
    · have hs1 := (contDiffOn_pertS1 hL G B hp hq).continuousOn
      have hsrc : ContinuousOn
          (fun x ↦ (G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) (Set.Icc 0 L) :=
        ((continuousOn_const.mul hp).add (continuousOn_const.mul hq)).div_const (G ^ 2 + B ^ 2)
      have hint_w : ContinuousOn (fun ξ ↦
          - 3 * (pertS1 L G B pTilde qTilde ξ) ^ 2 * pertVN L G B pTilde qTilde (m + 1) ξ +
            ((G * pTilde ξ + B * qTilde ξ) / (G ^ 2 + B ^ 2)) *
              pertVN L G B pTilde qTilde (m + 2) ξ) (Set.Icc 0 L) :=
        ((continuousOn_const.mul (hs1.pow 2)).mul (ih (m + 1) (by omega)).continuousOn).add
          (hsrc.mul (ih (m + 2) (by omega)).continuousOn)
      rw [pertVN_add_three_def, pertWN_add_three_def]
      exact contDiffOn_integral_zero_of_continuousOn_Icc hL
        (contDiffOn_integral_right_of_continuousOn_Icc hL hint_w).continuousOn

theorem contDiffOn_pertWN {L : ℝ} (hL : 0 < L) (G B : ℝ) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) (n : ℕ) :
    ContDiffOn ℝ 1 (pertWN L G B pTilde qTilde n) (Set.Icc 0 L) := by
  rcases n with _ | _ | _ | m
  · rw [pertWN_zero_def]; exact contDiffOn_const
  · rw [pertWN_one]; exact contDiffOn_pertW1 hL G B hp hq
  · rw [pertWN_two]; exact contDiffOn_pertW2 hL G B hp hq
  · have hs1 := (contDiffOn_pertS1 hL G B hp hq).continuousOn
    have hsrc : ContinuousOn
        (fun x ↦ (G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) (Set.Icc 0 L) :=
      ((continuousOn_const.mul hp).add (continuousOn_const.mul hq)).div_const (G ^ 2 + B ^ 2)
    rw [pertWN_add_three_def]
    exact contDiffOn_integral_right_of_continuousOn_Icc hL
      (((continuousOn_const.mul (hs1.pow 2)).mul
          (contDiffOn_pertVN hL G B hp hq (m + 1)).continuousOn).add
        (hsrc.mul (contDiffOn_pertVN hL G B hp hq (m + 2)).continuousOn))

/-- **Theorem 3.3 (``, existence & regularity)**: For $L > 0$, constant feeder
parameters $G, B$ with $G^2 + B^2 \neq 0$, continuous $\tilde{p}, \tilde{q} \in C^0[0, L]$, and
any order $n \ge 3$, `(pertVN, pertWN)` is a $C^1([0, L])$ solution of `\eqref{eqn:v34}` with
$v_n(0) = 0$ and $w_n(L) = 0$. -/
theorem isHigherOrderVWSolution_pertVN_pertWN {L : ℝ} (hL : 0 < L) {G B : ℝ}
    (hGB : G ^ 2 + B ^ 2 ≠ 0) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L))
    (n : ℕ) (hn : 3 ≤ n) :
    IsHigherOrderVWSolution L G B pTilde qTilde
      (pertS1 L G B pTilde qTilde) (pertVN L G B pTilde qTilde (n - 2))
      (pertVN L G B pTilde qTilde (n - 1)) (pertVN L G B pTilde qTilde n)
      (pertWN L G B pTilde qTilde n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hk2 : k + 3 - 2 = k + 1 := by omega
  have hk1 : k + 3 - 1 = k + 2 := by omega
  rw [hk2, hk1, pertVN_add_three_def, pertWN_add_three_def]
  exact isHigherOrderVWSolution_integralStep hL hGB hp hq
    (contDiffOn_pertS1 hL G B hp hq).continuousOn
    (contDiffOn_pertVN hL G B hp hq (k + 1)).continuousOn
    (contDiffOn_pertVN hL G B hp hq (k + 2)).continuousOn

/-- **Theorem 3.3 (``, existence, regularity & uniqueness)**: For $L > 0$, constant
feeder parameters $G, B$ with $G^2 + B^2 \neq 0$, continuous $\tilde{p}, \tilde{q} \in C^0[0, L]$,
and every $n \ge 3$, `\eqref{eqn:v34}` with $v_n(0) = 0$ and $w_n(L) = 0$ has a unique solution
$(v_n, w_n) \in C^1([0, L]^2)$ on $[0, L]$, given by `(pertVN, pertWN)`. -/
theorem exists_unique_higherOrderVWSolution {L : ℝ} (hL : 0 < L) {G B : ℝ}
    (hGB : G ^ 2 + B ^ 2 ≠ 0) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L))
    (n : ℕ) (hn : 3 ≤ n) :
    IsHigherOrderVWSolution L G B pTilde qTilde
      (pertS1 L G B pTilde qTilde) (pertVN L G B pTilde qTilde (n - 2))
      (pertVN L G B pTilde qTilde (n - 1)) (pertVN L G B pTilde qTilde n)
      (pertWN L G B pTilde qTilde n) ∧
    ∀ vn wn : ℝ → ℝ,
      IsHigherOrderVWSolution L G B pTilde qTilde
        (pertS1 L G B pTilde qTilde) (pertVN L G B pTilde qTilde (n - 2))
        (pertVN L G B pTilde qTilde (n - 1)) vn wn →
        Set.EqOn vn (pertVN L G B pTilde qTilde n) (Set.Icc 0 L) ∧
        Set.EqOn wn (pertWN L G B pTilde qTilde n) (Set.Icc 0 L) :=
  ⟨isHigherOrderVWSolution_pertVN_pertWN hL hGB hp hq n hn, fun _ _ h ↦
    eqOn_of_isHigherOrderVWSolution hL h
      (isHigherOrderVWSolution_pertVN_pertWN hL hGB hp hq n hn)⟩

private theorem isHigherOrderVWSolution_congr {L G B : ℝ}
    {pTilde qTilde s1 s1' vPrev2 vPrev2' vPrev1 vPrev1' vn wn : ℝ → ℝ}
    (hs1 : Set.EqOn s1 s1' (Set.Icc 0 L)) (hv2 : Set.EqOn vPrev2 vPrev2' (Set.Icc 0 L))
    (hv1 : Set.EqOn vPrev1 vPrev1' (Set.Icc 0 L))
    (h : IsHigherOrderVWSolution L G B pTilde qTilde s1 vPrev2 vPrev1 vn wn) :
    IsHigherOrderVWSolution L G B pTilde qTilde s1' vPrev2' vPrev1' vn wn := by
  rw [isHigherOrderVWSolution_iff] at h ⊢
  rcases h with ⟨hGB, hvn, hwn, hdv, hdw, hb⟩
  exact ⟨hGB, hvn, hwn, hdv, fun x hx ↦ by rw [hdw x hx, hs1 hx, hv2 hx, hv1 hx], hb⟩

/-- **Theorem 3.3 (``, `\eqref{eqn:v34}`, inductive all-orders uniqueness)**: any
sequence $(v_n, w_n)_{n \ge 1}$ matching $(v_1, w_1)$, $(v_2, w_2)$, and $s_1$ on $[0, L]$ and
recursively solving `\eqref{eqn:v34}` with $v_n(0) = 0$ and $w_n(L) = 0$ for all $n \ge 3$
agrees with `(pertVN, pertWN)` on $[0, L]$ for every $n \ge 1$. -/
theorem eqOn_of_isHigherOrderVWSequence {L : ℝ} (hL : 0 < L) {G B : ℝ}
    {pTilde qTilde s1 : ℝ → ℝ} {v w : ℕ → ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L))
    (hs1 : Set.EqOn s1 (pertS1 L G B pTilde qTilde) (Set.Icc 0 L))
    (hv1 : Set.EqOn (v 1) (pertV1 L G B pTilde qTilde) (Set.Icc 0 L))
    (hw1 : Set.EqOn (w 1) (pertW1 L G B pTilde qTilde) (Set.Icc 0 L))
    (hv2 : Set.EqOn (v 2) (pertV2 L G B pTilde qTilde) (Set.Icc 0 L))
    (hw2 : Set.EqOn (w 2) (pertW2 L G B pTilde qTilde) (Set.Icc 0 L))
    (hrec : ∀ n : ℕ, 3 ≤ n →
      IsHigherOrderVWSolution L G B pTilde qTilde s1 (v (n - 2)) (v (n - 1)) (v n) (w n)) :
    ∀ n : ℕ, 1 ≤ n →
      Set.EqOn (v n) (pertVN L G B pTilde qTilde n) (Set.Icc 0 L) ∧
      Set.EqOn (w n) (pertWN L G B pTilde qTilde n) (Set.Icc 0 L) := by
  have hGB : G ^ 2 + B ^ 2 ≠ 0 := ((isHigherOrderVWSolution_iff ..).1 (hrec 3 (by omega))).1
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | m
    · omega
    · rw [pertVN_one, pertWN_one]; exact ⟨hv1, hw1⟩
    · rw [pertVN_two, pertWN_two]; exact ⟨hv2, hw2⟩
    · have ih1 := ih (m + 1) (by omega) (by omega)
      have ih2 := ih (m + 2) (by omega) (by omega)
      have hm := hrec (m + 3) (by omega)
      have hm_idx2 : m + 3 - 2 = m + 1 := by omega
      have hm_idx1 : m + 3 - 1 = m + 2 := by omega
      rw [hm_idx2, hm_idx1] at hm
      exact eqOn_of_isHigherOrderVWSolution hL
        (isHigherOrderVWSolution_congr hs1 ih1.1 ih2.1 hm)
        (isHigherOrderVWSolution_pertVN_pertWN hL hGB hp hq (m + 3) (by omega))

/-! ### Truncated Asymptotic Expansion Polynomials (`\eqref{eqn:per}`) -/

/-- Fourth-order truncated regular perturbation expansion for the voltage phase $\theta(x)$
(`\eqref{eqn:per}`): $\theta_{[4]}(x; \varepsilon) := \sum_{i=1}^4 \varepsilon^i \theta_i(x)$. -/
noncomputable def asympTheta4 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  ε * pertTheta1 L G B pTilde qTilde x + ε ^ 2 * pertTheta2 L G B pTilde qTilde x +
    ε ^ 3 * pertTheta3 L G B pTilde qTilde x + ε ^ 4 * pertTheta4 L G B pTilde qTilde x

theorem asympTheta4_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (ε : ℝ) :
    asympTheta4 L G B pTilde qTilde ε = fun x ↦
      ε * pertTheta1 L G B pTilde qTilde x + ε ^ 2 * pertTheta2 L G B pTilde qTilde x +
        ε ^ 3 * pertTheta3 L G B pTilde qTilde x + ε ^ 4 * pertTheta4 L G B pTilde qTilde x := by
  rfl

@[simp, grind =]
theorem asympTheta4_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (ε x : ℝ) :
    asympTheta4 L G B pTilde qTilde ε x =
      ε * pertTheta1 L G B pTilde qTilde x + ε ^ 2 * pertTheta2 L G B pTilde qTilde x +
        ε ^ 3 * pertTheta3 L G B pTilde qTilde x + ε ^ 4 * pertTheta4 L G B pTilde qTilde x := by
  rfl

/-- $K$-th order truncated regular perturbation expansion for the voltage amplitude $v(x)$
(`\eqref{eqn:per}`): $v_{[K]}(x; \varepsilon) := 1 + \sum_{i=1}^K \varepsilon^i v_i(x)$. -/
noncomputable def asympV (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (K : ℕ) (ε x : ℝ) : ℝ :=
  1 + ∑ i ∈ Finset.Icc 1 K, ε ^ i * pertVN L G B pTilde qTilde i x

theorem asympV_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (K : ℕ) (ε : ℝ) :
    asympV L G B pTilde qTilde K ε = fun x ↦
      1 + ∑ i ∈ Finset.Icc 1 K, ε ^ i * pertVN L G B pTilde qTilde i x := by rfl

@[simp, grind =]
theorem asympV_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (K : ℕ) (ε x : ℝ) :
    asympV L G B pTilde qTilde K ε x =
      1 + ∑ i ∈ Finset.Icc 1 K, ε ^ i * pertVN L G B pTilde qTilde i x := by rfl

/-- Fourth-order truncated regular perturbation expansion for the ancillary function $s(x)$
(`\eqref{eqn:per}`): since $s_2 = s_3 = s_4 = 0$, the expansion up to $\varepsilon^4$ is
$\varepsilon s_1(x)$. -/
noncomputable def asympS4 (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  ε * pertS1 L G B pTilde qTilde x

theorem asympS4_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (ε : ℝ) :
    asympS4 L G B pTilde qTilde ε = fun x ↦ ε * pertS1 L G B pTilde qTilde x := by rfl

@[simp, grind =]
theorem asympS4_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (ε x : ℝ) :
    asympS4 L G B pTilde qTilde ε x = ε * pertS1 L G B pTilde qTilde x := by rfl

theorem asympS4_eq_four_term_sum (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (ε x : ℝ) :
    ε * pertS1 L G B pTilde qTilde x + ε ^ 2 * pertS2 x + ε ^ 3 * pertS3 x + ε ^ 4 * pertS4 x =
      asympS4 L G B pTilde qTilde ε x := by simp

/-- $K$-th order truncated regular perturbation expansion for the voltage gradient $w(x)$
(`\eqref{eqn:per}`): $w_{[K]}(x; \varepsilon) := \sum_{i=1}^K \varepsilon^i w_i(x)$. -/
noncomputable def asympW (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (K : ℕ) (ε x : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 K, ε ^ i * pertWN L G B pTilde qTilde i x

theorem asympW_def (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (K : ℕ) (ε : ℝ) :
    asympW L G B pTilde qTilde K ε = fun x ↦
      ∑ i ∈ Finset.Icc 1 K, ε ^ i * pertWN L G B pTilde qTilde i x := by rfl

@[simp, grind =]
theorem asympW_apply (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (K : ℕ) (ε x : ℝ) :
    asympW L G B pTilde qTilde K ε x =
      ∑ i ∈ Finset.Icc 1 K, ε ^ i * pertWN L G B pTilde qTilde i x := by rfl

theorem hasTPBVBoundary_asymp (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (K : ℕ) (ε : ℝ) :
    HasTPBVBoundary L
      (asympTheta4 L G B pTilde qTilde ε) (asympV L G B pTilde qTilde K ε)
      (asympS4 L G B pTilde qTilde ε) (asympW L G B pTilde qTilde K ε) := by
  rw [hasTPBVBoundary_iff]
  refine ⟨by simp, ?_, by simp, ?_⟩
  · rw [asympV_apply]
    have hsum : (∑ i ∈ Finset.Icc 1 K, ε ^ i * pertVN L G B pTilde qTilde i 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [pertVN_eval_zero L G B pTilde qTilde (Finset.mem_Icc.1 hi).1, mul_zero]
    linarith
  · rw [asympW_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [pertWN_eval_self L G B pTilde qTilde i, mul_zero]

theorem contDiffOn_asympTheta4 {L : ℝ} (hL : 0 < L) (G B : ℝ) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) (ε : ℝ) :
    ContDiffOn ℝ 1 (asympTheta4 L G B pTilde qTilde ε) (Set.Icc 0 L) :=
  (((contDiffOn_const.mul (contDiffOn_pertTheta1 hL G B hp hq)).add
    (contDiffOn_const.mul (contDiffOn_pertTheta2 hL G B hp hq))).add
    (contDiffOn_const.mul (contDiffOn_pertTheta3 hL G B hp hq))).add
    (contDiffOn_const.mul (contDiffOn_pertTheta4 hL G B hp hq))

theorem contDiffOn_asympV {L : ℝ} (hL : 0 < L) (G B : ℝ) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L))
    (K : ℕ) (ε : ℝ) : ContDiffOn ℝ 1 (asympV L G B pTilde qTilde K ε) (Set.Icc 0 L) :=
  contDiffOn_const.add
    (ContDiffOn.sum fun i _ ↦ contDiffOn_const.mul (contDiffOn_pertVN hL G B hp hq i))

theorem contDiffOn_asympS4 {L : ℝ} (hL : 0 < L) (G B : ℝ) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) (ε : ℝ) :
    ContDiffOn ℝ 1 (asympS4 L G B pTilde qTilde ε) (Set.Icc 0 L) :=
  contDiffOn_const.mul (contDiffOn_pertS1 hL G B hp hq)

theorem contDiffOn_asympW {L : ℝ} (hL : 0 < L) (G B : ℝ) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L))
    (K : ℕ) (ε : ℝ) : ContDiffOn ℝ 1 (asympW L G B pTilde qTilde K ε) (Set.Icc 0 L) :=
  ContDiffOn.sum fun i _ ↦ contDiffOn_const.mul (contDiffOn_pertWN hL G B hp hq i)

end Papers.arxiv_2101_09945
