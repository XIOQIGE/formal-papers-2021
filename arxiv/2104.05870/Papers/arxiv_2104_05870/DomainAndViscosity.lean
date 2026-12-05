/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Klibanov, Loc H. Nguyen, Hung V.
   Tran, "Numerical viscosity solutions to Hamilton-Jacobi equations via a Carleman estimate and
   the convexification method", arXiv:2104.05870, https://arxiv.org/abs/2104.05870, DOI:
   https://doi.org/10.1016/j.jcp.2021.110828. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
module

public import PaperLib.Analysis.Viscosity.Semijet
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Cube Domain, Boundary Faces, and Viscosity Solutions to Hamilton--Jacobi Equations

This module formalizes the geometric setup and viscosity-solution definitions of Sections 1 and 2
of Klibanov, Nguyen, and Tran (`arXiv:2104.05870`):

1. The open hypercube $\Omega = (-R, R)^d \subset \mathbb{R}^d$ (`cubeOpen`), its closure
   $\overline{\Omega} = [-R, R]^d$ (`cubeClosed`), and the top and bottom faces $\Gamma^+$ and
   $\Gamma^-$ (`gammaPlus`, `gammaMinus`) perpendicular to the $z = x_{d-1}$ coordinate, together
   with within-closure gradients `gradWithin` and `partialZWithin`.
2. The localized eikonal boundary normal derivative identity (`eikonal_normal_deriv_eq_neg_inv`,
   together with its full-boundary corollary `eikonal_normal_deriv_eq_neg_inv_of_frontier` and
   standing-hypothesis non-vacuity witness `eikonal_normal_deriv_nonvacuous`) showing that
   $c(\mathbf{y})^2 \|\nabla u(\mathbf{y})\|^2 = 1$ in $U \cap \Omega$ together with $u = 0$ on
   $U \cap \Gamma^+$ and $u \ge 0$ on $U \cap \overline{\Omega}$ for an open neighborhood
   $U \ni \mathbf{x} \in \Gamma^+$ determines $u_z(\mathbf{x}) = -1 / c(\mathbf{x})$.
3. Viscosity subsolutions, supersolutions, and solutions (`IsViscositySubsolution`,
   `IsViscositySupersolution`, `IsViscositySolution`) on $\overline{\Omega}$ with classical or
   viscosity Dirichlet boundary condition $u = f$ on $\partial\Omega$, together with the
   Barles--Perthame semicontinuous-envelope extension (`IsDiscontinuousViscositySolution`) for
   discontinuous Hamiltonians, its equivalence with `IsViscositySolution` when $F$ is continuous,
   and consistency with classical $C^1(\overline{\Omega})$ solutions.
4. Standing coercivity/monotonicity assumptions (`VanishingViscosityAssumptions`) from
   Assumption 2.1 (`\label{assumption 2}`). For the standing-hypothesis non-vacuity witness and the
   formal refutations of literal Theorem 2.1 and Remark 2.1, see `ViscosityCounterexamples`.

## Main declarations

* `Papers.«arxiv-2104.05870».zIdx`, `Papers.«arxiv-2104.05870».cubeOpen`,
  `Papers.«arxiv-2104.05870».cubeClosed`, `Papers.«arxiv-2104.05870».gammaPlus`,
  `Papers.«arxiv-2104.05870».gammaMinus`.
* `Papers.«arxiv-2104.05870».gradWithin`, `Papers.«arxiv-2104.05870».partialZWithin`,
  `Papers.«arxiv-2104.05870».eikonal_normal_deriv_eq_neg_inv`,
  `Papers.«arxiv-2104.05870».eikonal_normal_deriv_eq_neg_inv_of_frontier`,
  `Papers.«arxiv-2104.05870».eikonal_normal_deriv_nonvacuous`.
* `Papers.«arxiv-2104.05870».IsViscositySubsolution`,
  `Papers.«arxiv-2104.05870».IsViscositySupersolution`,
  `Papers.«arxiv-2104.05870».IsViscositySolution`.
* `Papers.«arxiv-2104.05870».lscEnvelope`, `Papers.«arxiv-2104.05870».uscEnvelope`,
  `Papers.«arxiv-2104.05870».IsDiscontinuousViscositySubsolution`,
  `Papers.«arxiv-2104.05870».IsDiscontinuousViscositySupersolution`,
  `Papers.«arxiv-2104.05870».IsDiscontinuousViscositySolution`,
  `Papers.«arxiv-2104.05870».isDiscontinuousViscositySolution_iff`,
  `Papers.«arxiv-2104.05870».isViscositySolution_of_classical`.
* `Papers.«arxiv-2104.05870».VanishingViscosityAssumptions`.

## Source correspondence

Corresponds to Sections 1 and 2 of `paper-revision-no_color.tex`
(`arXiv:2104.05870`):
* Eq. (1.3) & Assumption 1.1 (`\label{assumption 1}`): `gammaPlus`, `gammaMinus`, `partialZWithin`.
* Eq. (1.4) (`\label{eik}`): `eikonal_normal_deriv_eq_neg_inv`.
* Section 2, Definition 2.1 (`\label{sec:prelim}`): `IsViscositySubsolution`,
  `IsViscositySupersolution`, `IsViscositySolution`.
* Section 2, Assumption 2.1 (`\label{assumption 2}`): `VanishingViscosityAssumptions`.

## Formalization notes

See `ViscosityCounterexamples` and `README.md#formalization-notes` for formal counterexamples to
literal Theorem 2.1 (`\label{Theorem vis}`) and Remark 2.1 (`lines 414--420`) under Assumption 2.1.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti.PDE
  TopologicalSpace Topology
open scoped ENNReal Gradient

namespace Papers.arxiv_2104_05870

/-! ### Section 1: The Hypercube Domain $\Omega = (-R, R)^d$ and Boundary Faces -/

section Domain

variable (d : ℕ) (R : ℝ)

/-- The open hypercube $\Omega = (-R, R)^d \subset \mathbb{R}^d$. -/
@[expose] def cubeOpen : Opens (EuclideanSpace ℝ (Fin d)) where
  carrier := {x | ∀ i : Fin d, x i ∈ Ioo (-R) R}
  is_open' := by
    have hpi : {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Ioo (-R) R} =
        ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Ioo (-R) R := by
      ext x; simp
    rw [hpi]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

/-- The closed hypercube $\overline{\Omega} = [-R, R]^d \subset \mathbb{R}^d$. -/
@[expose] def cubeClosed : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Icc (-R) R}

@[simp]
theorem mem_cubeOpen_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ cubeOpen d R ↔ ∀ i : Fin d, x i ∈ Ioo (-R) R :=
  Iff.rfl

@[simp]
theorem mem_cubeClosed_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ cubeClosed d R ↔ ∀ i : Fin d, x i ∈ Icc (-R) R :=
  Iff.rfl

theorem cubeOpen_subset_cubeClosed :
    (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) ⊆ cubeClosed d R :=
  fun _ hx i ↦ Ioo_subset_Icc_self (hx i)

theorem zero_mem_cubeOpen {R : ℝ} (hR : 0 < R) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) := by
  intro i
  simp [hR]

theorem isClosed_cubeClosed : IsClosed (cubeClosed d R) := by
  have hpi : cubeClosed d R =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Icc (-R) R := by
    ext x; simp
  rw [hpi]
  exact isClosed_iInter fun i ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

theorem convex_cubeOpen : Convex ℝ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx y hy a b ha hb hab
  simp only [SetLike.mem_coe, mem_cubeOpen_iff, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, mem_Ioo] at hx hy ⊢
  intro i
  have hlo : -R = a * (-R) + b * (-R) := by
    calc -R = (a + b) * (-R) := by rw [hab, one_mul]
      _ = a * (-R) + b * (-R) := by ring
  have hhi : R = a * R + b * R := by
    calc R = (a + b) * R := by rw [hab, one_mul]
      _ = a * R + b * R := by ring
  constructor
  · by_cases ha0 : a = 0
    · subst ha0; rw [zero_add] at hab; subst hab; simpa using (hy i).1
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith [(hx i).1, (hy i).1]
  · by_cases ha0 : a = 0
    · subst ha0; rw [zero_add] at hab; subst hab; simpa using (hy i).2
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith [(hx i).2, (hy i).2]

theorem convex_cubeClosed : Convex ℝ (cubeClosed d R) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_cubeClosed_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc] at hx hy ⊢
  intro i
  have hlo : -R = a * (-R) + b * (-R) := by
    calc -R = (a + b) * (-R) := by rw [hab, one_mul]
      _ = a * (-R) + b * (-R) := by ring
  have hhi : R = a * R + b * R := by
    calc R = (a + b) * R := by rw [hab, one_mul]
      _ = a * R + b * R := by ring
  constructor <;> nlinarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]

theorem isBounded_cubeClosed : IsBounded (cubeClosed d R) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨√(d : ℝ) * max |R| 1, fun x hx ↦ ?_⟩
  have hcoord : ∀ i : Fin d, ‖x i‖ ≤ max |R| 1 := fun i ↦ by
    have hxi := hx i
    rw [Real.norm_eq_abs, abs_le]
    have hR : |R| ≤ max |R| 1 := le_max_left _ _
    rw [abs_le] at hR
    exact ⟨by linarith [hxi.1, hR.1], by linarith [hxi.2, hR.2]⟩
  calc ‖x‖ ≤ √(Fintype.card (Fin d) : ℝ) * max |R| 1 := by
        rw [EuclideanSpace.norm_eq]
        have hsum : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ (Fintype.card (Fin d) : ℝ) * (max |R| 1) ^ 2 := by
          calc ∑ i : Fin d, ‖x i‖ ^ 2
              ≤ ∑ _i : Fin d, (max |R| 1) ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
            _ = (Fintype.card (Fin d) : ℝ) * (max |R| 1) ^ 2 := by simp
        calc √(∑ i : Fin d, ‖x i‖ ^ 2)
            ≤ √((Fintype.card (Fin d) : ℝ) * (max |R| 1) ^ 2) := Real.sqrt_le_sqrt hsum
          _ = √(Fintype.card (Fin d) : ℝ) * max |R| 1 := by
              rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
    _ = √(d : ℝ) * max |R| 1 := by simp

theorem isBounded_cubeOpen : IsBounded (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) :=
  (isBounded_cubeClosed d R).subset (cubeOpen_subset_cubeClosed d R)

theorem isCompact_cubeClosed : IsCompact (cubeClosed d R) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_cubeClosed d R) (isBounded_cubeClosed d R)

theorem closure_cubeOpen_eq {R : ℝ} (hR : 0 < R) :
    closure (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) = cubeClosed d R := by
  apply Subset.antisymm
  · exact (isClosed_cubeClosed d R).closure_subset_iff.2 (cubeOpen_subset_cubeClosed d R)
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (1 / 2) (ε / (2 * (‖x‖ + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
    have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨(1 - t) • x, ?_, ?_⟩
    · intro i
      simp only [PiLp.smul_apply, smul_eq_mul, mem_Ioo]
      have h1 : 0 < 1 - t := sub_pos.2 ht_lt_one
      have hxi := hx i
      constructor <;> nlinarith [hR, hxi.1, hxi.2]
    · rw [dist_eq_norm]
      have hdiff : x - (1 - t) • x = t • x := by ext i; simp; ring
      rw [hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have ht_le : t ≤ ε / (2 * (‖x‖ + 1)) := min_le_right _ _
      calc t * ‖x‖ ≤ (ε / (2 * (‖x‖ + 1))) * ‖x‖ :=
            mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
        _ < ε := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith [norm_nonneg x]

theorem uniqueDiffOn_cubeClosed {R : ℝ} (hR : 0 < R) :
    UniqueDiffOn ℝ (cubeClosed d R) := by
  intro x hx
  refine ⟨?_, subset_closure hx⟩
  suffices hspan : Submodule.span ℝ (tangentConeAt ℝ (cubeClosed d R) x) = ⊤ by
    rw [hspan]; exact dense_univ
  rw [eq_top_iff]
  intro v _
  have hv_sum : v = ∑ i : Fin d, v i • EuclideanSpace.single i 1 := by
    ext j
    simp [Pi.single_apply]
  rw [hv_sum]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  by_cases hxi : x i < R
  · refine Submodule.subset_span (mem_tangentConeAt_of_add_smul_mem
      (tendsto_id'.2 (nhdsGT_le_nhdsNE (0 : ℝ))) ?_)
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hxi)] with t ht j
    dsimp only [id_eq]
    by_cases hji : j = i
    · subst hji
      have h1 : (x + t • EuclideanSpace.single j (1 : ℝ)) j = x j + t := by simp
      rw [h1, mem_Icc]
      exact ⟨by linarith [(hx j).1, ht.1], by linarith [ht.2]⟩
    · have h1 : (x + t • EuclideanSpace.single i (1 : ℝ)) j = x j := by simp [Ne.symm hji]
      rw [h1]
      exact hx j
  · have hxi_eq : x i = R := le_antisymm (hx i).2 (not_lt.1 hxi)
    have hneg : -EuclideanSpace.single i (1 : ℝ) ∈ tangentConeAt ℝ (cubeClosed d R) x := by
      refine mem_tangentConeAt_of_add_smul_mem (tendsto_id'.2 (nhdsGT_le_nhdsNE (0 : ℝ))) ?_
      filter_upwards [Ioo_mem_nhdsGT (by linarith : 0 < 2 * R)] with t ht j
      dsimp only [id_eq]
      by_cases hji : j = i
      · subst hji
        have h1 : (x + t • (-EuclideanSpace.single j (1 : ℝ))) j = x j - t := by
          simp; ring
        rw [h1, hxi_eq, mem_Icc]
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · have h1 : (x + t • (-EuclideanSpace.single i (1 : ℝ))) j = x j := by simp [Ne.symm hji]
        rw [h1]
        exact hx j
    simpa using Submodule.neg_mem _ (Submodule.subset_span hneg)

theorem frontier_cubeOpen_eq {R : ℝ} (hR : 0 < R) :
    frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) =
      cubeClosed d R \ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [(cubeOpen d R).isOpen.frontier_eq, closure_cubeOpen_eq d hR]

/-- The gradient of `u` within $\overline{\Omega} = [-R, R]^d$, defined via the Fréchet
derivative within `cubeClosed d R`. On `cubeOpen d R` this agrees with `gradient u`. -/
@[expose] def gradWithin (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    (fderivWithin ℝ u (cubeClosed d R) x)

theorem gradWithin_def (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradWithin d R u x = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (fderivWithin ℝ u (cubeClosed d R) x) :=
  rfl

theorem inner_gradWithin_single (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ⟪gradWithin d R u x, EuclideanSpace.single i 1⟫_ℝ =
      fderivWithin ℝ u (cubeClosed d R) x (EuclideanSpace.single i 1) := by
  simp [gradWithin_def]

theorem gradWithin_eq_gradient_of_mem_cubeOpen {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d)))) :
    gradWithin d R u x = gradient u x := by
  have hnhds : cubeClosed d R ∈ 𝓝 x :=
    Filter.mem_of_superset ((cubeOpen d R).isOpen.mem_nhds hx) (cubeOpen_subset_cubeClosed d R)
  simp [gradWithin_def, gradient, fderivWithin_of_mem_nhds hnhds]

theorem continuousOn_gradWithin {R : ℝ} (hR : 0 < R) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 1 u (cubeClosed d R)) :
    ContinuousOn (gradWithin d R u) (cubeClosed d R) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
    (hu.continuousOn_fderivWithin (uniqueDiffOn_cubeClosed d hR) le_rfl)

end Domain

section VerticalFaces

variable (d : ℕ) [NeZero d] (R : ℝ)

/-- The index `d - 1` corresponding to the distinguished vertical coordinate `z = x_{d-1}`. -/
@[expose] def zIdx : Fin d :=
  ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩

/-- The top boundary face $\Gamma^+ = \{\mathbf{x} \in [-R, R]^d : x_{d-1} = R\}$. -/
@[expose] def gammaPlus : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ cubeClosed d R | x (zIdx d) = R}

/-- The bottom boundary face $\Gamma^- = \{\mathbf{x} \in [-R, R]^d : x_{d-1} = -R\}$. -/
@[expose] def gammaMinus : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ cubeClosed d R | x (zIdx d) = -R}

@[simp]
theorem mem_gammaPlus_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ gammaPlus d R ↔ x ∈ cubeClosed d R ∧ x (zIdx d) = R :=
  Iff.rfl

@[simp]
theorem mem_gammaMinus_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ gammaMinus d R ↔ x ∈ cubeClosed d R ∧ x (zIdx d) = -R :=
  Iff.rfl

theorem gammaPlus_subset_frontier {R : ℝ} (hR : 0 < R) :
    gammaPlus d R ⊆ frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx
  rw [frontier_cubeOpen_eq d hR]
  refine ⟨hx.1, fun hopen ↦ ?_⟩
  linarith [(hopen (zIdx d)).2, hx.2]

theorem gammaMinus_subset_frontier {R : ℝ} (hR : 0 < R) :
    gammaMinus d R ⊆ frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx
  rw [frontier_cubeOpen_eq d hR]
  refine ⟨hx.1, fun hopen ↦ ?_⟩
  linarith [(hopen (zIdx d)).1, hx.2]

theorem disjoint_gammaPlus_gammaMinus {R : ℝ} (hR : 0 < R) :
    Disjoint (gammaPlus d R) (gammaMinus d R) := by
  rw [Set.disjoint_left]
  intro x hplus hminus
  linarith [hplus.2, hminus.2]

/-- The `z`-partial derivative `u_z(x)` within $\overline{\Omega} = [-R, R]^d$. -/
@[expose] def partialZWithin (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderivWithin ℝ u (cubeClosed d R) x (EuclideanSpace.single (zIdx d) 1)

theorem partialZWithin_def (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    partialZWithin d R u x =
      fderivWithin ℝ u (cubeClosed d R) x (EuclideanSpace.single (zIdx d) 1) :=
  rfl

theorem partialZWithin_eq_inner_gradWithin (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialZWithin d R u x = ⟪gradWithin d R u x, EuclideanSpace.single (zIdx d) 1⟫_ℝ :=
  (inner_gradWithin_single d R u x (zIdx d)).symm

theorem continuousOn_partialZWithin {R : ℝ} (hR : 0 < R) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 1 u (cubeClosed d R)) :
    ContinuousOn (partialZWithin d R u) (cubeClosed d R) := by
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
      ⟪v, EuclideanSpace.single (zIdx d) 1⟫_ℝ) :=
    continuous_id.inner continuous_const
  have hcomp : ContinuousOn ((fun v : EuclideanSpace ℝ (Fin d) ↦
      ⟪v, EuclideanSpace.single (zIdx d) 1⟫_ℝ) ∘ gradWithin d R u) (cubeClosed d R) :=
    hcont.comp_continuousOn (continuousOn_gradWithin d hR hu)
  refine hcomp.congr fun x _ ↦ ?_
  exact partialZWithin_eq_inner_gradWithin d R u x

/-- **Eikonal normal derivative determination (Eq. (1.4), `\eqref{eik}`)**:
If $c$ is positive and continuous on $U \cap \overline{\Omega}$ for an open neighborhood
$U \ni \mathbf{x}$ of $\mathbf{x} \in \Gamma^+$, $u \in C^1(U \cap \overline{\Omega})$ satisfies
$c(\mathbf{y})^2 \|\nabla u(\mathbf{y})\|^2 = 1$ in $U \cap \Omega$, $u = 0$ on
$U \cap \Gamma^+$, and $u \ge 0$ on $U \cap \overline{\Omega}$, then
$u_z(\mathbf{x}) = -1 / c(\mathbf{x})$.
Localization to $U \cap \overline{\Omega}$ reflects that the minimal travel-time solution of
`\eqref{eik}` is generally only piecewise $C^1$ globally on $[-R, R]^d$; continuity of $c$ on
$U \cap \overline{\Omega}$ passes $c(\mathbf{y})^2 \|\nabla u(\mathbf{y})\|^2 = 1$ to
$\mathbf{x} \in \Gamma^+$. -/
theorem eikonal_normal_deriv_eq_neg_inv {R : ℝ} (hR : 0 < R)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {c u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc_pos : ∀ y ∈ U ∩ cubeClosed d R, 0 < c y)
    (hc_cont : ContinuousOn c (U ∩ cubeClosed d R))
    (hu_diff : ContDiffOn ℝ 1 u (U ∩ cubeClosed d R))
    (hu_eq : ∀ y ∈ U ∩ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
      c y ^ 2 * ‖gradient u y‖ ^ 2 = 1)
    (hu_bdry : ∀ y ∈ U ∩ gammaPlus d R, u y = 0)
    (hu_nonneg : ∀ y ∈ U ∩ cubeClosed d R, 0 ≤ u y)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gammaPlus d R) (hxU : x ∈ U) :
    partialZWithin d R u x = -(1 / c x) := by
  have hx_cl : x ∈ cubeClosed d R := hx.1
  have hx_Ucl : x ∈ U ∩ cubeClosed d R := ⟨hxU, hx_cl⟩
  have hux : u x = 0 := hu_bdry x ⟨hxU, hx⟩
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.1 hU x hxU
  have hfderiv_eq : fderivWithin ℝ u (U ∩ cubeClosed d R) x =
      fderivWithin ℝ u (cubeClosed d R) x := by
    rw [Set.inter_comm]; exact fderivWithin_inter (hU.mem_nhds hxU)
  have hu_at_x : HasFDerivWithinAt u (fderivWithin ℝ u (cubeClosed d R) x) (cubeClosed d R) x := by
    have h0 := (hu_diff.differentiableOn one_ne_zero x hx_Ucl).hasFDerivWithinAt
    rw [hfderiv_eq, Set.inter_comm] at h0
    exact (hasFDerivWithinAt_inter' (nhdsWithin_le_nhds (hU.mem_nhds hxU))).1 h0
  -- Step 1: tangential derivatives along `e_i` (`i ≠ zIdx d`) vanish at `x ∈ Γ^+`.
  have htang : ∀ i : Fin d, i ≠ zIdx d →
      fderivWithin ℝ u (cubeClosed d R) x (EuclideanSpace.single i 1) = 0 := by
    intro i hi
    by_cases hlt : x i < R
    · let δ : ℝ := min (R - x i) (ε / 2)
      have hδ : 0 < δ := lt_min (sub_pos.2 hlt) (half_pos hε_pos)
      let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • EuclideanSpace.single i 1
      have hγ_mem : ∀ t ∈ Icc (0 : ℝ) δ, γ t ∈ U ∩ gammaPlus d R := by
        intro t ht
        refine ⟨hε_sub ?_, fun j ↦ ?_, ?_⟩
        · rw [mem_ball, dist_eq_norm, show γ t - x = t • EuclideanSpace.single i 1 by simp [γ],
            norm_smul, Real.norm_of_nonneg ht.1,
            PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) i (1 : ℝ), norm_one, mul_one]
          linarith [ht.2, min_le_right (R - x i) (ε / 2)]
        · by_cases hji : j = i
          · subst hji
            have hγj : γ t j = x j + t := by simp [γ]
            rw [hγj, mem_Icc]
            exact ⟨by linarith [(hx_cl j).1, ht.1],
              by linarith [ht.2, min_le_left (R - x j) (ε / 2)]⟩
          · have hγj : γ t j = x j := by simp [γ, Ne.symm hji]
            rw [hγj]; exact hx_cl j
        · have hγz : γ t (zIdx d) = x (zIdx d) := by simp [γ, Ne.symm hi]
          rw [hγz, hx.2]
      have hγ_diff : HasDerivAt γ (EuclideanSpace.single i 1) 0 := by
        simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single i (1 : ℝ))).const_add x
      have hγ0 : γ 0 = x := by simp [γ]
      have hu_at_0 : HasFDerivWithinAt u (fderivWithin ℝ u (cubeClosed d R) x)
          (cubeClosed d R) (γ 0) := by
        rw [hγ0]; exact hu_at_x
      have hcomp1 : HasDerivWithinAt (u ∘ γ)
          (fderivWithin ℝ u (cubeClosed d R) x (EuclideanSpace.single i 1)) (Icc 0 δ) 0 :=
        hu_at_0.comp_hasDerivWithinAt (0 : ℝ) hγ_diff.hasDerivWithinAt
          fun t ht ↦ (hγ_mem t ht).2.1
      have hcomp0 : HasDerivWithinAt (u ∘ γ) 0 (Icc 0 δ) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Icc 0 δ) (0 : ℝ)).congr
          (fun t ht ↦ hu_bdry (γ t) (hγ_mem t ht)) (by simp [γ, hux])
      have hud := uniqueDiffOn_Icc hδ 0 (left_mem_Icc.2 hδ.le)
      exact (hcomp1.derivWithin hud).symm.trans (hcomp0.derivWithin hud)
    · have hxi_eq : x i = R := le_antisymm (hx_cl i).2 (not_lt.1 hlt)
      let δ : ℝ := min (2 * R) (ε / 2)
      have hδ : 0 < δ := lt_min (by positivity) (half_pos hε_pos)
      let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x - t • EuclideanSpace.single i 1
      have hγ_mem : ∀ t ∈ Icc (0 : ℝ) δ, γ t ∈ U ∩ gammaPlus d R := by
        intro t ht
        refine ⟨hε_sub ?_, fun j ↦ ?_, ?_⟩
        · rw [mem_ball, dist_eq_norm, show γ t - x = -(t • EuclideanSpace.single i 1) by
              dsimp [γ]; module,
            norm_neg, norm_smul, Real.norm_of_nonneg ht.1,
            PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) i (1 : ℝ), norm_one, mul_one]
          linarith [ht.2, min_le_right (2 * R) (ε / 2)]
        · by_cases hji : j = i
          · subst hji
            have hγj : γ t j = x j - t := by simp [γ]
            rw [hγj, hxi_eq, mem_Icc]
            exact ⟨by linarith [ht.2, min_le_left (2 * R) (ε / 2)], by linarith [ht.1]⟩
          · have hγj : γ t j = x j := by simp [γ, Ne.symm hji]
            rw [hγj]; exact hx_cl j
        · have hγz : γ t (zIdx d) = x (zIdx d) := by simp [γ, Ne.symm hi]
          rw [hγz, hx.2]
      have hγ_diff : HasDerivAt γ (-EuclideanSpace.single i 1) 0 := by
        simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single i (1 : ℝ))).const_sub x
      have hγ0 : γ 0 = x := by simp [γ]
      have hu_at_0 : HasFDerivWithinAt u (fderivWithin ℝ u (cubeClosed d R) x)
          (cubeClosed d R) (γ 0) := by
        rw [hγ0]; exact hu_at_x
      have hcomp1 : HasDerivWithinAt (u ∘ γ)
          (fderivWithin ℝ u (cubeClosed d R) x (-EuclideanSpace.single i 1)) (Icc 0 δ) 0 :=
        hu_at_0.comp_hasDerivWithinAt (0 : ℝ) hγ_diff.hasDerivWithinAt
          fun t ht ↦ (hγ_mem t ht).2.1
      have hcomp0 : HasDerivWithinAt (u ∘ γ) 0 (Icc 0 δ) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Icc 0 δ) (0 : ℝ)).congr
          (fun t ht ↦ hu_bdry (γ t) (hγ_mem t ht)) (by simp [γ, hux])
      have hud := uniqueDiffOn_Icc hδ 0 (left_mem_Icc.2 hδ.le)
      have hneg := (hcomp1.derivWithin hud).symm.trans (hcomp0.derivWithin hud)
      simpa using hneg
  -- Step 2: along the inward ray `t ↦ (1 - t) • x` near `0`, `u ≥ 0` forces `u_z(x) ≤ 0`.
  let η : ℝ := min 1 (ε / (2 * (‖x‖ + 1)))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη_le : η ≤ 1 := min_le_left _ _
  let γz : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • x
  have hγz_mem : ∀ t ∈ Ioo (0 : ℝ) η, γz t ∈ U ∩ (cubeOpen d R : Set _) := by
    intro t ht
    refine ⟨hε_sub ?_, fun i ↦ ?_⟩
    · rw [mem_ball, dist_eq_norm, show γz t - x = (-t) • x by dsimp [γz]; module,
        norm_smul, Real.norm_of_nonpos (by linarith [ht.1]), neg_neg]
      have ht_le : t < ε / (2 * (‖x‖ + 1)) := ht.2.trans_le (min_le_right _ _)
      have h1 : t * ‖x‖ ≤ (ε / (2 * (‖x‖ + 1))) * (‖x‖ + 1) :=
        mul_le_mul ht_le.le (le_add_of_nonneg_right zero_le_one) (norm_nonneg x) (by positivity)
      have h2 : (ε / (2 * (‖x‖ + 1))) * (‖x‖ + 1) = ε / 2 := by
        have hne : ‖x‖ + 1 ≠ 0 := by positivity
        field_simp [hne]
      linarith [h1, h2, hε_pos]
    · have hxi := hx_cl i; have ht0 := ht.1; have ht1 : t < 1 := ht.2.trans_le hη_le
      simp only [γz, PiLp.smul_apply, smul_eq_mul, mem_Ioo]
      constructor <;> nlinarith [hR, hxi.1, hxi.2]
  have huz_nonpos : partialZWithin d R u x ≤ 0 := by
    have hγz_diff : HasDerivAt γz (-x) 0 := by
      simpa [γz] using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).smul_const x
    have hx_sum : x = ∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    have hderiv_val : fderivWithin ℝ u (cubeClosed d R) x (-x) =
        -(R * partialZWithin d R u x) := by
      rw [map_neg]
      congr 1
      have hterm : ∀ i : Fin d,
          x i * fderivWithin ℝ u (cubeClosed d R) x (EuclideanSpace.single i 1) =
            if i = zIdx d then R * partialZWithin d R u x else 0 := fun i ↦ by
        split_ifs with hiz
        · subst hiz; rw [hx.2, partialZWithin_def]
        · rw [htang i hiz, mul_zero]
      calc fderivWithin ℝ u (cubeClosed d R) x x
          = fderivWithin ℝ u (cubeClosed d R) x
              (∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ)) :=
            congrArg (fderivWithin ℝ u (cubeClosed d R) x) hx_sum
        _ = ∑ i : Fin d, x i *
              fderivWithin ℝ u (cubeClosed d R) x (EuclideanSpace.single i 1) := by
            simp [map_sum, map_smul, smul_eq_mul]
        _ = ∑ i : Fin d, if i = zIdx d then R * partialZWithin d R u x else 0 :=
            Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = R * partialZWithin d R u x := by simp
    have hγz0 : γz 0 = x := by simp [γz]
    have hu_at_0 : HasFDerivWithinAt u (fderivWithin ℝ u (cubeClosed d R) x)
        (cubeClosed d R) (γz 0) := by
      rw [hγz0]; exact hu_at_x
    have hcompz : HasDerivWithinAt (u ∘ γz) (-(R * partialZWithin d R u x))
        (Ioo (0 : ℝ) η) 0 := by
      have h := hu_at_0.comp_hasDerivWithinAt (0 : ℝ) hγz_diff.hasDerivWithinAt
        fun t ht ↦ cubeOpen_subset_cubeClosed d R (hγz_mem t ht).2
      simpa [hderiv_val] using h
    have hne0 : (𝓝[(Ioo (0 : ℝ) η) \ {0}] (0 : ℝ)).NeBot := by
      have hsdiff : (Ioo (0 : ℝ) η) \ {0} = Ioo 0 η := by
        ext t; simp only [Set.mem_sdiff, mem_Ioo, mem_singleton_iff, and_iff_left_iff_imp]
        intro ht; exact ht.1.ne'
      rw [hsdiff, nhdsWithin_Ioo_eq_nhdsGT hη]
      infer_instance
    have hslope : Tendsto (slope (u ∘ γz) 0) (𝓝[(Ioo (0 : ℝ) η) \ {0}] 0)
        (𝓝 (-(R * partialZWithin d R u x))) :=
      hasDerivWithinAt_iff_tendsto_slope.1 hcompz
    have hderiv_nonneg : 0 ≤ -(R * partialZWithin d R u x) := by
      refine ge_of_tendsto hslope ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [slope_def_field, Function.comp_apply, γz, sub_zero, one_smul, hux]
      have hmem := hγz_mem t ht.1
      exact div_nonneg (hu_nonneg _ ⟨hmem.1, cubeOpen_subset_cubeClosed d R hmem.2⟩) ht.1.1.le
    nlinarith [hR]
  -- Step 3: continuity up to `x` along the inward ray gives `c(x)^2 * ‖gradWithin u x‖^2 = 1`.
  have hnorm_sq : c x ^ 2 * ‖gradWithin d R u x‖ ^ 2 = 1 := by
    have hγz_cont : Continuous γz := (continuous_const.sub continuous_id).smul continuous_const
    have hγz0 : γz 0 = x := by simp [γz]
    have huniq_Ucl : UniqueDiffOn ℝ (U ∩ cubeClosed d R) := by
      rw [Set.inter_comm]; exact (uniqueDiffOn_cubeClosed d hR).inter hU
    have hcont_grad : ContinuousOn (gradWithin d R u) (U ∩ cubeClosed d R) := by
      have hcont_fd : ContinuousOn (fderivWithin ℝ u (U ∩ cubeClosed d R)) (U ∩ cubeClosed d R) :=
        hu_diff.continuousOn_fderivWithin huniq_Ucl le_rfl
      have hcont_g :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
          hcont_fd
      refine hcont_g.congr fun y hy ↦ ?_
      simp only [Function.comp_apply, gradWithin_def]
      congr 1; rw [Set.inter_comm]; exact (fderivWithin_inter (hU.mem_nhds hy.1)).symm
    have hlhs_cont : ContinuousWithinAt
        (fun t ↦ c (γz t) ^ 2 * ‖gradWithin d R u (γz t)‖ ^ 2) (Ioo (0 : ℝ) η) 0 := by
      have hmap : MapsTo γz (Ioo (0 : ℝ) η) (U ∩ cubeClosed d R) := fun t ht ↦
        ⟨(hγz_mem t ht).1, cubeOpen_subset_cubeClosed d R (hγz_mem t ht).2⟩
      have hc0 : ContinuousWithinAt (c ∘ γz) (Ioo (0 : ℝ) η) 0 :=
        (hc_cont (γz 0) (by rw [hγz0]; exact hx_Ucl)).comp hγz_cont.continuousWithinAt hmap
      have hg0 : ContinuousWithinAt (gradWithin d R u ∘ γz) (Ioo (0 : ℝ) η) 0 :=
        (hcont_grad (γz 0) (by rw [hγz0]; exact hx_Ucl)).comp hγz_cont.continuousWithinAt hmap
      exact (hc0.pow 2).mul (hg0.norm.pow 2)
    have hev : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) η] (0 : ℝ),
        c (γz t) ^ 2 * ‖gradWithin d R u (γz t)‖ ^ 2 = 1 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [gradWithin_eq_gradient_of_mem_cubeOpen d R (hγz_mem t ht).2]
      exact hu_eq (γz t) (hγz_mem t ht)
    have hlim1 : Tendsto (fun t ↦ c (γz t) ^ 2 * ‖gradWithin d R u (γz t)‖ ^ 2)
        (𝓝[Ioo (0 : ℝ) η] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    have hne : (𝓝[Ioo (0 : ℝ) η] (0 : ℝ)).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT hη]; infer_instance
    simpa [hγz0] using tendsto_nhds_unique hlhs_cont hlim1
  -- Step 4: `‖gradWithin u x‖^2 = (partialZWithin u x)^2` since tangential components vanish.
  have hgrad_sq : ‖gradWithin d R u x‖ ^ 2 = partialZWithin d R u x ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcomp : ∀ i : Fin d, gradWithin d R u x i ^ 2 =
        if i = zIdx d then partialZWithin d R u x ^ 2 else 0 := by
      intro i
      have hi_inner : gradWithin d R u x i =
          ⟪gradWithin d R u x, EuclideanSpace.single i 1⟫_ℝ := by
        simp [EuclideanSpace.inner_single_right]
      rw [hi_inner, inner_gradWithin_single]
      split_ifs with hiz
      · subst hiz; rfl
      · simp [htang i hiz]
    simp [Real.norm_eq_abs, sq_abs, hcomp]
  rw [hgrad_sq] at hnorm_sq
  have hcx : 0 < c x := hc_pos x hx_Ucl
  have hprod : (c x * partialZWithin d R u x + 1) * (c x * partialZWithin d R u x - 1) = 0 := by
    nlinarith
  rcases mul_eq_zero.1 hprod with hplus1 | hminus1
  · have hmul : c x * partialZWithin d R u x = -1 := by linarith
    calc partialZWithin d R u x = (c x * partialZWithin d R u x) / c x := by
          field_simp [hcx.ne']
      _ = -1 / c x := by rw [hmul]
      _ = -(1 / c x) := by ring
  · exfalso
    have hmul : c x * partialZWithin d R u x = 1 := by linarith
    have hpos_prod : c x * partialZWithin d R u x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcx.le huz_nonpos
    linarith

/-- Corollary of `eikonal_normal_deriv_eq_neg_inv` assuming the full Dirichlet condition
$u = 0$ on $U \cap \partial\Omega$ (non-vacuous at relative interior points of $\Gamma^+$ where
$|x_i| < R$ for $i \neq d - 1$, as witnessed by `eikonal_normal_deriv_nonvacuous`). -/
theorem eikonal_normal_deriv_eq_neg_inv_of_frontier {R : ℝ} (hR : 0 < R)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {c u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc_pos : ∀ y ∈ U ∩ cubeClosed d R, 0 < c y)
    (hc_cont : ContinuousOn c (U ∩ cubeClosed d R))
    (hu_diff : ContDiffOn ℝ 1 u (U ∩ cubeClosed d R))
    (hu_eq : ∀ y ∈ U ∩ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
      c y ^ 2 * ‖gradient u y‖ ^ 2 = 1)
    (hu_bdry : ∀ y ∈ U ∩ frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))), u y = 0)
    (hu_nonneg : ∀ y ∈ U ∩ cubeClosed d R, 0 ≤ u y)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gammaPlus d R) (hxU : x ∈ U) :
    partialZWithin d R u x = -(1 / c x) :=
  eikonal_normal_deriv_eq_neg_inv d hR hU hc_pos hc_cont hu_diff hu_eq
    (fun y hy ↦ hu_bdry y ⟨hy.1, gammaPlus_subset_frontier d hR hy.2⟩) hu_nonneg hx hxU

/-- Standing-hypothesis non-vacuity witness for `eikonal_normal_deriv_eq_neg_inv` and
`eikonal_normal_deriv_eq_neg_inv_of_frontier`: for every $d \ge 1$ and $R > 0$, near
$\mathbf{x} = (0, \dots, 0, R) \in \Gamma^+$, $u(\mathbf{y}) = R - y_{d-1}$ and $c \equiv 1$
satisfy all localized eikonal, Dirichlet boundary, regularity, and nonnegativity hypotheses on
$U = \{\mathbf{y} : y_{d-1} > 0 \land \forall i \ne d - 1, |y_i| < R\}$. -/
theorem eikonal_normal_deriv_nonvacuous {R : ℝ} (hR : 0 < R) :
    let U : Set (EuclideanSpace ℝ (Fin d)) :=
      {y | 0 < y (zIdx d) ∧ ∀ i : Fin d, i ≠ zIdx d → |y i| < R}
    let c : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ R - y (zIdx d)
    let x : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (zIdx d) R
    IsOpen U ∧ x ∈ gammaPlus d R ∧ x ∈ U ∧ (∀ i : Fin d, i ≠ zIdx d → |x i| < R) ∧
      (∀ y ∈ U ∩ cubeClosed d R, 0 < c y) ∧ ContinuousOn c (U ∩ cubeClosed d R) ∧
      ContDiffOn ℝ 1 u (U ∩ cubeClosed d R) ∧
      (∀ y ∈ U ∩ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
        c y ^ 2 * ‖gradient u y‖ ^ 2 = 1) ∧
      (∀ y ∈ U ∩ frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))), u y = 0) ∧
      (∀ y ∈ U ∩ gammaPlus d R, u y = 0) ∧
      (∀ y ∈ U ∩ cubeClosed d R, 0 ≤ u y) ∧
      partialZWithin d R u x = -(1 / c x) := by
  dsimp only
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | 0 < y (zIdx d) ∧ ∀ i : Fin d, i ≠ zIdx d → |y i| < R}
  let c : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ R - y (zIdx d)
  let x : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (zIdx d) R
  have hU : IsOpen U := by
    have hU_eq : U = {y | 0 < y (zIdx d)} ∩
        ⋂ i : Fin d, if i = zIdx d then Set.univ else {y | |y i| < R} := by
      ext y; simp only [U, mem_inter_iff, mem_ofPred_eq, mem_iInter]
      refine ⟨fun ⟨hz, hi⟩ ↦ ⟨hz, fun i ↦ ?_⟩, fun ⟨hz, hi⟩ ↦ ⟨hz, fun i hne ↦ ?_⟩⟩
      · split_ifs with h <;> [exact mem_univ _; exact hi i h]
      · have h1 := hi i; split_ifs at h1 <;> [contradiction; exact h1]
    rw [hU_eq]
    refine (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (zIdx d))).inter
      (isOpen_iInter_of_finite fun i ↦ ?_)
    split_ifs
    · exact isOpen_univ
    · exact isOpen_lt (PiLp.continuous_apply 2 _ i).abs continuous_const
  have hx_gp : x ∈ gammaPlus d R := by
    refine ⟨fun i ↦ ?_, by simp [x]⟩
    by_cases hiz : i = zIdx d
    · subst hiz; simp [x, hR.le]
    · simp [x, hiz, hR.le]
  have hxU : x ∈ U := ⟨by simp [x, hR], fun i hi ↦ by simp [x, hi, hR]⟩
  have hx_int : ∀ i : Fin d, i ≠ zIdx d → |x i| < R := hxU.2
  have hc_pos : ∀ y ∈ U ∩ cubeClosed d R, 0 < c y := fun _ _ ↦ zero_lt_one
  have hc_cont : ContinuousOn c (U ∩ cubeClosed d R) := continuousOn_const
  let ez := EuclideanSpace.single (zIdx d) (1 : ℝ)
  have hu_lin : u = fun y ↦ R - (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) ez y := by
    ext y; simp [u, ez, EuclideanSpace.inner_single_left]
  have hu_diff : ContDiffOn ℝ 1 u (U ∩ cubeClosed d R) := by
    rw [hu_lin]
    exact (contDiff_const.sub
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) ez).contDiff).contDiffOn
  have hu_grad : ∀ y, gradient u y = -ez := fun y ↦ by
    have hg : HasGradientAt u (-ez) y := by
      rw [hasGradientAt_iff_hasFDerivAt, hu_lin, map_neg]
      convert (hasFDerivAt_const _ _).sub
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) ez).hasFDerivAt using 1
      ext w; simp
    exact hg.gradient
  have hu_eq : ∀ y ∈ U ∩ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
      c y ^ 2 * ‖gradient u y‖ ^ 2 = 1 := fun y _ ↦ by
    simp [c, hu_grad y, ez, norm_neg, PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) (zIdx d) (1 : ℝ)]
  have hu_bdry : ∀ y ∈ U ∩ frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))), u y = 0 := by
    intro y ⟨hyU, hyfr⟩
    rw [frontier_cubeOpen_eq d hR] at hyfr
    obtain ⟨hy_cl, hy_nopen⟩ := hyfr
    simp only [SetLike.mem_coe, mem_cubeOpen_iff, not_forall] at hy_nopen
    obtain ⟨i, hi_nout⟩ := hy_nopen
    have hiz : i = zIdx d := by
      by_contra hne
      exact hi_nout (abs_lt.1 (hyU.2 i hne))
    subst hiz
    have hle : y (zIdx d) ≤ R := (hy_cl (zIdx d)).2
    have hge : R ≤ y (zIdx d) := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hi_nout
      rcases hi_nout with h1 | h2
      · linarith [hyU.1]
      · exact h2
    simp [u, le_antisymm hle hge]
  have hu_gp : ∀ y ∈ U ∩ gammaPlus d R, u y = 0 := fun y hy ↦ by simp [u, hy.2.2]
  have hu_nonneg : ∀ y ∈ U ∩ cubeClosed d R, 0 ≤ u y := fun y hy ↦ by
    dsimp only [u]; linarith [(hy.2 (zIdx d)).2]
  exact ⟨hU, hx_gp, hxU, hx_int, hc_pos, hc_cont, hu_diff, hu_eq, hu_bdry, hu_gp, hu_nonneg,
    eikonal_normal_deriv_eq_neg_inv d hR hU hc_pos hc_cont hu_diff hu_eq hu_gp hu_nonneg hx_gp hxU⟩

end VerticalFaces

/-! ### Section 2: Viscosity Solutions to First-Order Hamilton--Jacobi Equations -/

section Viscosity

variable (d : ℕ) (R : ℝ)

/-- **Definition 2.1 (a) (Viscosity subsolution of (1.1)--(1.2))**:
`u` is a viscosity subsolution to $F(\mathbf{x}, u, \nabla u) = 0$ in $\Omega = (-R, R)^d$ with
Dirichlet datum $f$ on $\partial\Omega$ if $u \in C(\overline{\Omega})$ and for every test
function $\varphi \in C^1(\overline{\Omega})$ such that $u - \varphi$ has a strict maximum at
$\mathbf{x}_0 \in \overline{\Omega}$ (equivalently `StrictTouchesFromAboveOn` after shifting
$\varphi$ by a constant), $F(\mathbf{x}_0, u(\mathbf{x}_0), \nabla\varphi(\mathbf{x}_0)) \le 0$
when $\mathbf{x}_0 \in \Omega$, and
$\min\{F(\mathbf{x}_0, u(\mathbf{x}_0), \nabla\varphi(\mathbf{x}_0)),
u(\mathbf{x}_0) - f(\mathbf{x}_0)\} \le 0$
when $\mathbf{x}_0 \in \partial\Omega$. -/
@[expose] def IsViscositySubsolution
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn u (cubeClosed d R) ∧
    ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ 1 φ (cubeClosed d R) →
      ∀ x₀ : EuclideanSpace ℝ (Fin d),
        StrictTouchesFromAboveOn (cubeClosed d R) u φ x₀ →
          (x₀ ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) →
            F x₀ (u x₀) (gradWithin d R φ x₀) ≤ 0) ∧
          (x₀ ∈ frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) →
            min (F x₀ (u x₀) (gradWithin d R φ x₀)) (u x₀ - f x₀) ≤ 0)

/-- **Definition 2.1 (b) (Viscosity supersolution of (1.1)--(1.2))**:
`u` is a viscosity supersolution to $F(\mathbf{x}, u, \nabla u) = 0$ in $\Omega = (-R, R)^d$ with
Dirichlet datum $f$ on $\partial\Omega$ if $u \in C(\overline{\Omega})$ and for every test
function $\varphi \in C^1(\overline{\Omega})$ such that $u - \varphi$ has a strict minimum at
$\mathbf{x}_0 \in \overline{\Omega}$,
$F(\mathbf{x}_0, u(\mathbf{x}_0), \nabla\varphi(\mathbf{x}_0)) \ge 0$
when $\mathbf{x}_0 \in \Omega$, and
$\max\{F(\mathbf{x}_0, u(\mathbf{x}_0), \nabla\varphi(\mathbf{x}_0)),
u(\mathbf{x}_0) - f(\mathbf{x}_0)\} \ge 0$
when $\mathbf{x}_0 \in \partial\Omega$. -/
@[expose] def IsViscositySupersolution
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn u (cubeClosed d R) ∧
    ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ 1 φ (cubeClosed d R) →
      ∀ x₀ : EuclideanSpace ℝ (Fin d),
        StrictTouchesFromBelowOn (cubeClosed d R) u φ x₀ →
          (x₀ ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) →
            0 ≤ F x₀ (u x₀) (gradWithin d R φ x₀)) ∧
          (x₀ ∈ frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) →
            0 ≤ max (F x₀ (u x₀) (gradWithin d R φ x₀)) (u x₀ - f x₀))

/-- **Definition 2.1 (c) (Viscosity solution of (1.1)--(1.2))**:
`u` is a viscosity solution if it is both a viscosity subsolution and a viscosity supersolution. -/
@[expose] def IsViscositySolution
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsViscositySubsolution d R F f u ∧ IsViscositySupersolution d R F f u

theorem isViscositySolution_def
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsViscositySolution d R F f u =
      (IsViscositySubsolution d R F f u ∧ IsViscositySupersolution d R F f u) :=
  rfl

/-- Lower semicontinuous envelope
$g_*(\mathbf{q}) = \liminf_{\mathbf{q}' \to \mathbf{q}} g(\mathbf{q}')$ in `EReal`. -/
@[expose] def lscEnvelope {α : Type*} [TopologicalSpace α] (g : α → ℝ) (q : α) : EReal :=
  Filter.liminf (fun q' ↦ (g q' : EReal)) (𝓝 q)

/-- Upper semicontinuous envelope
$g^*(\mathbf{q}) = \limsup_{\mathbf{q}' \to \mathbf{q}} g(\mathbf{q}')$ in `EReal`. -/
@[expose] def uscEnvelope {α : Type*} [TopologicalSpace α] (g : α → ℝ) (q : α) : EReal :=
  Filter.limsup (fun q' ↦ (g q' : EReal)) (𝓝 q)

theorem lscEnvelope_eq_coe_of_continuousAt {α : Type*} [TopologicalSpace α]
    {g : α → ℝ} {q : α} (hg : ContinuousAt g q) :
    lscEnvelope g q = (g q : EReal) :=
  ((EReal.continuous_coe_iff.2 continuous_id).continuousAt.comp hg).liminf_eq

theorem uscEnvelope_eq_coe_of_continuousAt {α : Type*} [TopologicalSpace α]
    {g : α → ℝ} {q : α} (hg : ContinuousAt g q) :
    uscEnvelope g q = (g q : EReal) :=
  ((EReal.continuous_coe_iff.2 continuous_id).continuousAt.comp hg).limsup_eq

/-- Discontinuous-Hamiltonian viscosity subsolution using the lower semicontinuous envelope
$F_*$ (Barles--Perthame sense, used in Section 5 Tests 3 and 5). -/
@[expose] def IsDiscontinuousViscositySubsolution
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn u (cubeClosed d R) ∧
    ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ 1 φ (cubeClosed d R) →
      ∀ x₀ : EuclideanSpace ℝ (Fin d),
        StrictTouchesFromAboveOn (cubeClosed d R) u φ x₀ →
          (x₀ ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) →
            lscEnvelope (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
              F q.1 q.2.1 q.2.2) (x₀, u x₀, gradWithin d R φ x₀) ≤ (0 : EReal)) ∧
          (x₀ ∈ frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) →
            min (lscEnvelope (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
              F q.1 q.2.1 q.2.2) (x₀, u x₀, gradWithin d R φ x₀))
              ((u x₀ - f x₀ : ℝ) : EReal)
              ≤ (0 : EReal))

/-- Discontinuous-Hamiltonian viscosity supersolution using the upper semicontinuous envelope
$F^*$ (Barles--Perthame sense, used in Section 5 Tests 3 and 5). -/
@[expose] def IsDiscontinuousViscositySupersolution
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn u (cubeClosed d R) ∧
    ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ 1 φ (cubeClosed d R) →
      ∀ x₀ : EuclideanSpace ℝ (Fin d),
        StrictTouchesFromBelowOn (cubeClosed d R) u φ x₀ →
          (x₀ ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) →
            (0 : EReal) ≤ uscEnvelope
              (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
                F q.1 q.2.1 q.2.2) (x₀, u x₀, gradWithin d R φ x₀)) ∧
          (x₀ ∈ frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))) →
            (0 : EReal) ≤ max (uscEnvelope
              (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
                F q.1 q.2.1 q.2.2) (x₀, u x₀, gradWithin d R φ x₀))
              ((u x₀ - f x₀ : ℝ) : EReal))

/-- Discontinuous-Hamiltonian viscosity solution (`IsDiscontinuousViscositySubsolution` and
`IsDiscontinuousViscositySupersolution`). -/
@[expose] def IsDiscontinuousViscositySolution
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsDiscontinuousViscositySubsolution d R F f u ∧
    IsDiscontinuousViscositySupersolution d R F f u

/-- When the Hamiltonian $F$ is continuous, `IsDiscontinuousViscositySolution` coincides with
`IsViscositySolution`. -/
theorem isDiscontinuousViscositySolution_iff
    {F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      F q.1 q.2.1 q.2.2))
    (f u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsDiscontinuousViscositySolution d R F f u ↔ IsViscositySolution d R F f u := by
  have hlsc : ∀ q, lscEnvelope (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      F q.1 q.2.1 q.2.2) q = (F q.1 q.2.1 q.2.2 : EReal) :=
    fun q ↦ lscEnvelope_eq_coe_of_continuousAt hF.continuousAt
  have husc : ∀ q, uscEnvelope (fun q : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      F q.1 q.2.1 q.2.2) q = (F q.1 q.2.1 q.2.2 : EReal) :=
    fun q ↦ uscEnvelope_eq_coe_of_continuousAt hF.continuousAt
  have hmin_iff : ∀ a b : ℝ, min (a : EReal) (b : EReal) ≤ (0 : EReal) ↔ min a b ≤ 0 := by
    intro a b
    rw [← EReal.coe_zero, min_le_iff, min_le_iff, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  have hmax_iff : ∀ a b : ℝ, (0 : EReal) ≤ max (a : EReal) (b : EReal) ↔ 0 ≤ max a b := by
    intro a b
    rw [← EReal.coe_zero, le_max_iff, le_max_iff, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  have h0 : ∀ a : ℝ, ((a : EReal) ≤ (0 : EReal)) ↔ a ≤ 0 := fun a ↦ by
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
  have h0' : ∀ a : ℝ, ((0 : EReal) ≤ (a : EReal)) ↔ 0 ≤ a := fun a ↦ by
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
  simp only [IsDiscontinuousViscositySolution, IsViscositySolution,
    IsDiscontinuousViscositySubsolution, IsViscositySubsolution,
    IsDiscontinuousViscositySupersolution, IsViscositySupersolution, hlsc, husc,
    hmin_iff, hmax_iff, h0, h0']

/-- Every classical $C^1(\overline{\Omega})$ solution of $F(\mathbf{x}, u, \nabla u) = 0$ in
$\Omega$ with $u = f$ on $\partial\Omega$ is a viscosity solution. -/
theorem isViscositySolution_of_classical
    {F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_diff : ContDiffOn ℝ 1 u (cubeClosed d R))
    (hu_pde : ∀ x ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))),
      F x (u x) (gradient u x) = 0)
    (hu_bdry : ∀ x ∈ frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))), u x = f x) :
    IsViscositySolution d R F f u := by
  refine ⟨⟨hu_diff.continuousOn, fun φ hφ x₀ htouch ↦ ⟨fun hx₀ ↦ ?_, fun hx₀ ↦ ?_⟩⟩,
    ⟨hu_diff.continuousOn, fun φ hφ x₀ htouch ↦ ⟨fun hx₀ ↦ ?_, fun hx₀ ↦ ?_⟩⟩⟩
  · -- Interior subsolution: `u - φ` has a local max at `x₀ ∈ Ω`, so `∇φ(x₀) = ∇u(x₀)`.
    obtain ⟨_, hux₀, hev⟩ := strictTouchesFromAboveOn_iff.1 htouch
    have hnhds : (cubeOpen d R : Set _) ∈ 𝓝 x₀ := (cubeOpen d R).isOpen.mem_nhds hx₀
    have hnhds_cl : cubeClosed d R ∈ 𝓝 x₀ :=
      Filter.mem_of_superset hnhds (cubeOpen_subset_cubeClosed d R)
    rw [eventually_nhdsWithin_iff] at hev
    have hmax : IsLocalMax (u - φ) x₀ := by
      change ∀ᶠ y in 𝓝 x₀, (u - φ) y ≤ (u - φ) x₀
      filter_upwards [hev, hnhds_cl] with y hy hycl
      simp only [Pi.sub_apply]
      by_cases hyx : y = x₀
      · subst hyx; simp [hux₀]
      · linarith [hy hycl hyx, hux₀]
    have hu_at : DifferentiableAt ℝ u x₀ :=
      (hu_diff.differentiableOn one_ne_zero).differentiableAt hnhds_cl
    have hφ_at : DifferentiableAt ℝ φ x₀ :=
      (hφ.differentiableOn one_ne_zero).differentiableAt hnhds_cl
    have hf0 : fderiv ℝ (u - φ) x₀ = 0 :=
      (hmax.hasFDerivAt_eq_zero (hu_at.sub hφ_at).hasFDerivAt)
    have hgrad_eq : gradWithin d R φ x₀ = gradient u x₀ := by
      rw [gradWithin_eq_gradient_of_mem_cubeOpen d R hx₀]
      have hsub_fderiv : fderiv ℝ u x₀ - fderiv ℝ φ x₀ = 0 := by
        rw [← fderiv_sub hu_at hφ_at, hf0]
      have heq_fderiv : fderiv ℝ φ x₀ = fderiv ℝ u x₀ := (sub_eq_zero.1 hsub_fderiv).symm
      simp [gradient, heq_fderiv]
    rw [hgrad_eq, hu_pde x₀ hx₀]
  · exact le_trans (min_le_right _ _) (by simp [hu_bdry x₀ hx₀])
  · -- Interior supersolution: `u - φ` has a local min at `x₀ ∈ Ω`, so `∇φ(x₀) = ∇u(x₀)`.
    obtain ⟨_, hux₀, hev⟩ := strictTouchesFromBelowOn_iff.1 htouch
    have hnhds : (cubeOpen d R : Set _) ∈ 𝓝 x₀ := (cubeOpen d R).isOpen.mem_nhds hx₀
    have hnhds_cl : cubeClosed d R ∈ 𝓝 x₀ :=
      Filter.mem_of_superset hnhds (cubeOpen_subset_cubeClosed d R)
    rw [eventually_nhdsWithin_iff] at hev
    have hmin : IsLocalMin (u - φ) x₀ := by
      change ∀ᶠ y in 𝓝 x₀, (u - φ) x₀ ≤ (u - φ) y
      filter_upwards [hev, hnhds_cl] with y hy hycl
      simp only [Pi.sub_apply]
      by_cases hyx : y = x₀
      · subst hyx; simp [hux₀]
      · linarith [hy hycl hyx, hux₀]
    have hu_at : DifferentiableAt ℝ u x₀ :=
      (hu_diff.differentiableOn one_ne_zero).differentiableAt hnhds_cl
    have hφ_at : DifferentiableAt ℝ φ x₀ :=
      (hφ.differentiableOn one_ne_zero).differentiableAt hnhds_cl
    have hf0 : fderiv ℝ (u - φ) x₀ = 0 :=
      (hmin.hasFDerivAt_eq_zero (hu_at.sub hφ_at).hasFDerivAt)
    have hgrad_eq : gradWithin d R φ x₀ = gradient u x₀ := by
      rw [gradWithin_eq_gradient_of_mem_cubeOpen d R hx₀]
      have hsub_fderiv : fderiv ℝ u x₀ - fderiv ℝ φ x₀ = 0 := by
        rw [← fderiv_sub hu_at hφ_at, hf0]
      have heq_fderiv : fderiv ℝ φ x₀ = fderiv ℝ u x₀ := (sub_eq_zero.1 hsub_fderiv).symm
      simp [gradient, heq_fderiv]
    rw [hgrad_eq, hu_pde x₀ hx₀]
  · exact le_trans (by simp [hu_bdry x₀ hx₀]) (le_max_right _ _)

/-- **Assumption 2.1 (`\label{assumption 2}`)**:
Prototypical coercivity, strict monotonicity in `s`, and strict $C^2(\overline{\Omega})$
subsolution hypotheses guaranteeing unique solvability and vanishing-viscosity convergence for
(1.1)--(1.2). -/
structure VanishingViscosityAssumptions
    (F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Uniform positive bounds
  $\alpha \le \partial_s F(\mathbf{x}, s, \mathbf{p}) \le 1/\alpha$. -/
  exists_alpha : ∃ α > 0, ∀ x ∈ cubeClosed d R, ∀ (s : ℝ) (p : EuclideanSpace ℝ (Fin d)),
    α ≤ deriv (fun t ↦ F x t p) s ∧ deriv (fun t ↦ F x t p) s ≤ 1 / α
  /-- Coercivity in $\mathbf{p}$ uniformly over
  $(\mathbf{x}, s) \in \overline{\Omega} \times \mathbb{R}$. -/
  coercive : ∀ M : ℝ, ∃ P : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (p : EuclideanSpace ℝ (Fin d)),
      x ∈ cubeClosed d R → P ≤ ‖p‖ →
      M ≤ F x s p ^ 2 + deriv (fun t ↦ F x t p) s * ‖p‖ ^ 2 +
        ⟪gradWithin d R (fun y ↦ F y s p) x, p⟫_ℝ
  /-- Existence of a strict $C^2(\overline{\Omega})$ subsolution matching $f$ on
  $\partial\Omega$. -/
  exists_strict_subsolution : ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiffOn ℝ 2 φ (cubeClosed d R) ∧
    (∀ x ∈ frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))), φ x = f x) ∧
    (∀ x ∈ (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))), F x (φ x) (gradient φ x) < 0)

end Viscosity

end Papers.arxiv_2104_05870
