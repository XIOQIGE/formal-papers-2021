module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Logan S. Fox, "Geodesic bicombings on some
   hyperspaces", arXiv:2106.12681v2, https://arxiv.org/abs/2106.12681. Original paper copyright
   (c) 2021-2022 Logan S. Fox, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Homotopy.Contractible
public import Papers.arxiv_2106_12681.Hyperspace

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.Pointwise
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Hörmander's Embedding and Conical Geodesic Bicombings on $CB(X)$

This module formalizes Section 3 of Logan S. Fox, *Geodesic bicombings on some hyperspaces*
(`arXiv:2106.12681v2`), under standard Lean axioms. Starting from real normed spaces, we prove
Hörmander's algebraic and isometric embedding of $CB(E)$ as a convex cone in the Banach space of
bounded continuous real-valued functions on the closed dual unit ball, deduce the reversible
consistent convex Minkowski bicombing on $CB(E)$, and then generalize the construction via closed
$\sigma$-convex hulls of pairwise geodesic joins to obtain a conical geodesic bicombing and a
strong deformation retraction on $CB(X)$ whenever $X$ admits a consistent convex geodesic
bicombing.

## Main declarations

- `Papers.arxiv_2106_12681.supportFun`, `Papers.arxiv_2106_12681.closedMinkowskiAdd`,
  `Papers.arxiv_2106_12681.nnrealScale`, `Papers.arxiv_2106_12681.hormanderMap`,
  `Papers.arxiv_2106_12681.hormanderConvexCone`, `Papers.arxiv_2106_12681.dist_hormanderMap`,
  `Papers.arxiv_2106_12681.isometry_hormanderMap`: support functionals, closed Minkowski
  operations on $CB(E)$, and Hörmander's algebraic and isometric embedding into bounded continuous
  functions on the closed dual unit ball.
- `Papers.arxiv_2106_12681.normedHyperspaceBicombing`,
  `Papers.arxiv_2106_12681.isConsistent_normedHyperspaceBicombing`,
  `Papers.arxiv_2106_12681.isConvexBicombing_normedHyperspaceBicombing`,
  `Papers.arxiv_2106_12681.isConical_normedHyperspaceBicombing`,
  `Papers.arxiv_2106_12681.isReversible_normedHyperspaceBicombing`: the reversible consistent
  convex bicombing $\Sigma(A, B, t) = \overline{(1 - t)A + tB}$ on $CB(E)$.
- `Papers.arxiv_2106_12681.bicombingJoin`, `Papers.arxiv_2106_12681.hyperspaceBicombing`,
  `Papers.arxiv_2106_12681.isGeodesicSegment_hyperspaceBicombing`,
  `Papers.arxiv_2106_12681.dist_hyperspaceBicombing_eq`,
  `Papers.arxiv_2106_12681.isConical_hyperspaceBicombing`,
  `Papers.arxiv_2106_12681.normedHyperspaceBicombing_eq_hyperspaceBicombing`: pairwise geodesic
  joins, closed-convex-hull geodesic interpolation, conicality of $\Sigma$ on $CB(X)$, and
  agreement with the Minkowski bicombing on normed spaces.
- `Papers.arxiv_2106_12681.hyperspaceDeformationRetraction`,
  `Papers.arxiv_2106_12681.contractibleSpace_convexClosedBoundeds`: explicit continuous
  deformation retraction of $CB(X)$ onto any basepoint $P \in CB(X)$ and contractibility of
  $CB(X)$.

## Source correspondence

- Section 3 (`\label{sec: bicombings cb(x)}`, `BicombingHyperspace.tex`, lines 241–381):
  - Support functional (lines 247–249) and Theorem 3.1 (`\label{thm: hmndr}`, lines 251–253):
    `supportFun`, `closedMinkowskiAdd`, `nnrealScale`, `hormanderMap`,
    `hormanderMap_closedMinkowskiAdd`, `hormanderMap_nnrealScale`, `hormanderConvexCone`,
    `coe_hormanderConvexCone`, `dist_hormanderMap`, `isometry_hormanderMap`,
    `hormanderMap_injective`.
  - Corollary 3.2 (`\label{cor: hrmndr}`, lines 263–267) and line 272 reformulation:
    `normedHyperspaceBicombing`, `isConsistent_normedHyperspaceBicombing`,
    `isConvexBicombing_normedHyperspaceBicombing`, `isConical_normedHyperspaceBicombing`,
    `isReversible_normedHyperspaceBicombing`, `closure_bicombingJoin_normedBicombing_eq`,
    `closedConvexHull_bicombingJoin_normedBicombing_eq`.
  - Lemma 3.3 (`\label{lem: geodesic}`, lines 277–329): `bicombingJoin`, `hyperspaceBicombing`,
    `dist_hyperspaceBicombing_eq`, `isGeodesicSegment_hyperspaceBicombing`.
  - Theorem 3.4 (`\label{thm: conical}`, lines 336–366): `hausdorffDist_bicombingJoin_le`,
    `isConical_hyperspaceBicombing`, `normedHyperspaceBicombing_eq_hyperspaceBicombing`.
  - Corollary 3.5 (lines 372–380): `hyperspaceDeformationRetraction`,
    `contractibleSpace_convexClosedBoundeds`.

## Formalization notes

None.
-/

public section
noncomputable section

open Bornology ContinuousMap Filter Function Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2106_12681

/-! ### Support Functional and Hörmander's Embedding Theorem -/

section SupportFunctional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The support functional $s_A : E^* \to \mathbb{R}$ of a subset $A \subseteq E$, given by
$s_A(f) = \sup_{a \in A} f(a)$. -/
def supportFun (A : Set E) (f : StrongDual ℝ E) : ℝ :=
  sSup (f '' A)

theorem supportFun_def (A : Set E) (f : StrongDual ℝ E) :
    supportFun A f = sSup (f '' A) := by rfl

/-- The image of a bounded subset under a continuous linear functional is bounded above. -/
theorem bddAbove_image_strongDual {A : Set E} (hAbdd : Bornology.IsBounded A)
    (f : StrongDual ℝ E) : BddAbove (f '' A) := by
  obtain ⟨R, hR⟩ := hAbdd.exists_norm_le
  refine ⟨‖f‖ * max 0 R, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  calc
    f a ≤ ‖f a‖ := le_abs_self (f a)
    _ ≤ ‖f‖ * ‖a‖ := f.le_opNorm a
    _ ≤ ‖f‖ * max 0 R := by
      gcongr
      exact (hR a ha).trans (le_max_right 0 R)

/-- The image of a nonempty subset under a continuous linear functional is nonempty. -/
theorem nonempty_image_strongDual {A : Set E} (hAne : A.Nonempty) (f : StrongDual ℝ E) :
    (f '' A).Nonempty :=
  hAne.image f

/-- Pointwise evaluation on a bounded set is bounded above by the support functional. -/
theorem le_supportFun_of_mem {A : Set E} (hAbdd : Bornology.IsBounded A) {a : E} (ha : a ∈ A)
    (f : StrongDual ℝ E) : f a ≤ supportFun A f :=
  le_csSup (bddAbove_image_strongDual hAbdd f) (mem_image_of_mem f ha)

/-- Upper-bound characterization of the support functional of a nonempty bounded set. -/
theorem supportFun_le_iff {A : Set E} (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    {f : StrongDual ℝ E} {c : ℝ} :
    supportFun A f ≤ c ↔ ∀ a ∈ A, f a ≤ c := by
  rw [supportFun_def, csSup_le_iff (bddAbove_image_strongDual hAbdd f)
    (nonempty_image_strongDual hAne f)]
  exact forall_mem_image

@[simp, grind =]
theorem supportFun_zero (A : Set E) : supportFun A 0 = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp [supportFun_def]
  · simp [supportFun_def, hne.image_const]

/-- Taking the topological closure of a subset leaves its support functional unchanged. -/
@[simp, grind =]
theorem supportFun_closure (A : Set E) (f : StrongDual ℝ E) :
    supportFun (closure A) f = supportFun A f := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp [supportFun_def]
  · by_cases hbdd : BddAbove (f '' A)
    · have hsub : closure A ⊆ {x : E | f x ≤ sSup (f '' A)} :=
        closure_minimal (fun a ha ↦ le_csSup hbdd (mem_image_of_mem f ha))
          (isClosed_Iic.preimage f.continuous)
      have hbdd_cl : BddAbove (f '' closure A) := by
        refine ⟨sSup (f '' A), ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        exact hsub hx
      refine le_antisymm ?_ (csSup_le_csSup hbdd_cl (hne.image f) (image_mono subset_closure))
      rw [supportFun_def, csSup_le_iff hbdd_cl (hne.closure.image f)]
      rintro _ ⟨x, hx, rfl⟩
      exact hsub hx
    · have hbdd_cl : ¬ BddAbove (f '' closure A) :=
        fun h ↦ hbdd (h.mono (image_mono subset_closure))
      simp [supportFun_def, Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hbdd_cl]

/-- Lipschitz estimate for the support functional of a nonempty set bounded in norm by $R$. -/
theorem abs_supportFun_sub_le {A : Set E} (hAne : A.Nonempty) {R : ℝ}
    (hR : ∀ a ∈ A, ‖a‖ ≤ R) (f g : StrongDual ℝ E) :
    |supportFun A f - supportFun A g| ≤ R * ‖f - g‖ := by
  have hAbdd : Bornology.IsBounded A := isBounded_iff_forall_norm_le.2 ⟨R, hR⟩
  obtain ⟨a₀, ha₀⟩ := hAne
  have hR_nonneg : 0 ≤ R := (norm_nonneg a₀).trans (hR a₀ ha₀)
  have hhalf : ∀ u v : StrongDual ℝ E, supportFun A u - supportFun A v ≤ R * ‖u - v‖ := by
    intro u v
    rw [sub_le_iff_le_add', supportFun_le_iff ⟨a₀, ha₀⟩ hAbdd]
    intro a ha
    have hdiff : u a - v a ≤ R * ‖u - v‖ := by
      calc
        u a - v a = (u - v) a := (_root_.sub_apply u v a).symm
        _ ≤ ‖(u - v) a‖ := le_abs_self _
        _ ≤ ‖u - v‖ * ‖a‖ := (u - v).le_opNorm a
        _ ≤ ‖u - v‖ * R := by gcongr; exact hR a ha
        _ = R * ‖u - v‖ := mul_comm _ _
    linarith [le_supportFun_of_mem hAbdd ha v]
  rw [abs_sub_le_iff]
  exact ⟨hhalf f g, by simpa [norm_sub_rev] using hhalf g f⟩

theorem abs_supportFun_le {A : Set E} (hAne : A.Nonempty) {R : ℝ}
    (hR : ∀ a ∈ A, ‖a‖ ≤ R) (f : StrongDual ℝ E) :
    |supportFun A f| ≤ R * ‖f‖ := by
  simpa using abs_supportFun_sub_le hAne hR f 0

/-- Continuity of the support functional of any bounded subset on the strong dual. -/
@[continuity, fun_prop]
theorem continuous_supportFun {A : Set E} (hAbdd : Bornology.IsBounded A) :
    Continuous (supportFun A) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · have hemp : supportFun (∅ : Set E) = fun _ ↦ 0 := by
      ext f
      simp [supportFun_def]
    rw [hemp]
    exact continuous_const
  · obtain ⟨R, hR⟩ := hAbdd.exists_norm_le
    have hR0 : 0 ≤ R := (norm_nonneg a₀).trans (hR a₀ ha₀)
    let K : ℝ≥0 := ⟨R, hR0⟩
    refine (LipschitzWith.of_dist_le_mul (K := K) fun f g ↦ ?_).continuous
    rw [Real.dist_eq, dist_eq_norm]
    exact abs_supportFun_sub_le ⟨a₀, ha₀⟩ hR f g

/-- Additivity of the support functional under Minkowski addition of nonempty bounded sets. -/
theorem supportFun_add {A B : Set E} (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    (hBne : B.Nonempty) (hBbdd : Bornology.IsBounded B) (f : StrongDual ℝ E) :
    supportFun (A + B) f = supportFun A f + supportFun B f := by
  have hABne : (A + B).Nonempty := hAne.add hBne
  have hABbdd : Bornology.IsBounded (A + B) := hAbdd.add hBbdd
  refine le_antisymm ?_ ?_
  · rw [supportFun_le_iff hABne hABbdd]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [map_add]
    exact add_le_add (le_supportFun_of_mem hAbdd ha f) (le_supportFun_of_mem hBbdd hb f)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨_, ⟨a, ha, rfl⟩, hfa⟩ := (lt_csSup_iff (bddAbove_image_strongDual hAbdd f)
      (nonempty_image_strongDual hAne f)).1 (sub_lt_self (supportFun A f) hε2)
    obtain ⟨_, ⟨b, hb, rfl⟩, hfb⟩ := (lt_csSup_iff (bddAbove_image_strongDual hBbdd f)
      (nonempty_image_strongDual hBne f)).1 (sub_lt_self (supportFun B f) hε2)
    have hab : f (a + b) ≤ supportFun (A + B) f :=
      le_supportFun_of_mem hABbdd (add_mem_add ha hb) f
    rw [map_add] at hab
    linarith

/-- Nonnegative homogeneity of the support functional on nonempty bounded sets. -/
theorem supportFun_smul_of_nonneg {A : Set E} (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    {r : ℝ} (hr : 0 ≤ r) (f : StrongDual ℝ E) :
    supportFun (r • A) f = r * supportFun A f := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [zero_smul_set hAne, ← Set.singleton_zero, zero_mul, supportFun_def, image_singleton,
      map_zero, csSup_singleton]
  · have hrAne : (r • A).Nonempty := hAne.smul_set
    have hrAbdd : Bornology.IsBounded (r • A) := hAbdd.smul₀ r
    refine le_antisymm ?_ ?_
    · rw [supportFun_le_iff hrAne hrAbdd]
      rintro _ ⟨a, ha, rfl⟩
      rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (le_supportFun_of_mem hAbdd ha f) hr
    · have hle : supportFun A f ≤ r⁻¹ * supportFun (r • A) f := by
        rw [supportFun_le_iff hAne hAbdd]
        intro a ha
        have hra : r * f a ≤ supportFun (r • A) f := by
          simpa [map_smul, smul_eq_mul] using
            le_supportFun_of_mem hrAbdd (smul_mem_smul_set ha) f
        exact (le_inv_mul_iff₀ hr_pos).2 hra
      exact (le_inv_mul_iff₀ hr_pos).1 hle

/-- Closed Minkowski sum $(A, B) \mapsto \overline{A + B}$ on $CB(E)$. -/
def closedMinkowskiAdd (A B : ConvexClosedBoundeds (normedBicombing E)) :
    ConvexClosedBoundeds (normedBicombing E) :=
  ⟨⟨closure ((A : Set E) + (B : Set E)),
      ⟨(A.nonempty.add B.nonempty).closure, isClosed_closure,
        (A.isBounded.add B.isBounded).closure⟩⟩,
    isConvexSet_normedBicombing_iff.2 <|
      ((isConvexSet_normedBicombing_iff.1 A.isConvexSet).add
        (isConvexSet_normedBicombing_iff.1 B.isConvexSet)).closure⟩

theorem closedMinkowskiAdd_def (A B : ConvexClosedBoundeds (normedBicombing E)) :
    closedMinkowskiAdd A B =
      ⟨⟨closure ((A : Set E) + (B : Set E)),
          ⟨(A.nonempty.add B.nonempty).closure, isClosed_closure,
            (A.isBounded.add B.isBounded).closure⟩⟩,
        isConvexSet_normedBicombing_iff.2 <|
          ((isConvexSet_normedBicombing_iff.1 A.isConvexSet).add
            (isConvexSet_normedBicombing_iff.1 B.isConvexSet)).closure⟩ := by rfl

@[simp, grind =]
theorem coe_closedMinkowskiAdd (A B : ConvexClosedBoundeds (normedBicombing E)) :
    ((closedMinkowskiAdd A B : ConvexClosedBoundeds (normedBicombing E)) : Set E) =
      closure ((A : Set E) + (B : Set E)) := by rfl

theorem closedMinkowskiAdd_comm (A B : ConvexClosedBoundeds (normedBicombing E)) :
    closedMinkowskiAdd A B = closedMinkowskiAdd B A := by
  ext
  simp [add_comm]

/-- Nonnegative scalar multiplication $(r, A) \mapsto \overline{r A}$ on $CB(E)$. -/
def nnrealScale (r : ℝ≥0) (A : ConvexClosedBoundeds (normedBicombing E)) :
    ConvexClosedBoundeds (normedBicombing E) :=
  ⟨⟨closure ((r : ℝ) • (A : Set E)),
      ⟨A.nonempty.smul_set.closure, isClosed_closure, (A.isBounded.smul₀ (r : ℝ)).closure⟩⟩,
    isConvexSet_normedBicombing_iff.2 <|
      ((isConvexSet_normedBicombing_iff.1 A.isConvexSet).smul (r : ℝ)).closure⟩

theorem nnrealScale_def (r : ℝ≥0) (A : ConvexClosedBoundeds (normedBicombing E)) :
    nnrealScale r A =
      ⟨⟨closure ((r : ℝ) • (A : Set E)),
          ⟨A.nonempty.smul_set.closure, isClosed_closure, (A.isBounded.smul₀ (r : ℝ)).closure⟩⟩,
        isConvexSet_normedBicombing_iff.2 <|
          ((isConvexSet_normedBicombing_iff.1 A.isConvexSet).smul (r : ℝ)).closure⟩ := by rfl

@[simp, grind =]
theorem coe_nnrealScale (r : ℝ≥0) (A : ConvexClosedBoundeds (normedBicombing E)) :
    ((nnrealScale r A : ConvexClosedBoundeds (normedBicombing E)) : Set E) =
      closure ((r : ℝ) • (A : Set E)) := by rfl

/-- For positive $r > 0$, $(r : \mathbb{R}) \cdot A$ is already closed, so the closure in
`nnrealScale` is redundant. -/
theorem coe_nnrealScale_of_pos {r : ℝ≥0} (hr : 0 < r)
    (A : ConvexClosedBoundeds (normedBicombing E)) :
    ((nnrealScale r A : ConvexClosedBoundeds (normedBicombing E)) : Set E) =
      (r : ℝ) • (A : Set E) := by
  rw [coe_nnrealScale]
  exact (A.isClosed.smul_of_ne_zero (NNReal.coe_ne_zero.2 hr.ne')).closure_eq

/-- At $r = 0$, `nnrealScale 0 A` has underlying set $\{0\}$. -/
theorem coe_nnrealScale_zero (A : ConvexClosedBoundeds (normedBicombing E)) :
    ((nnrealScale 0 A : ConvexClosedBoundeds (normedBicombing E)) : Set E) = {(0 : E)} := by
  rw [coe_nnrealScale, NNReal.coe_zero, zero_smul_set A.nonempty, ← Set.singleton_zero,
    isClosed_singleton.closure_eq]

@[simp]
theorem nnrealScale_zero (A : ConvexClosedBoundeds (normedBicombing E)) :
    nnrealScale 0 A = ConvexClosedBoundeds.singleton 0 := by
  apply ConvexClosedBoundeds.ext
  rw [coe_nnrealScale_zero, ConvexClosedBoundeds.coe_singleton]

/-- Because $A \in CB(E)$ is nonempty and closed, $(r : \mathbb{R}) \cdot A$ is closed for every
$r \ge 0$, including $r = 0$. -/
theorem coe_nnrealScale_eq_smul (r : ℝ≥0) (A : ConvexClosedBoundeds (normedBicombing E)) :
    ((nnrealScale r A : ConvexClosedBoundeds (normedBicombing E)) : Set E) =
      (r : ℝ) • (A : Set E) := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [coe_nnrealScale_zero, NNReal.coe_zero, zero_smul_set A.nonempty, ← Set.singleton_zero]
  · exact coe_nnrealScale_of_pos (pos_iff_ne_zero.2 hr) A

@[simp]
theorem nnrealScale_one (A : ConvexClosedBoundeds (normedBicombing E)) :
    nnrealScale 1 A = A := by
  apply ConvexClosedBoundeds.ext
  rw [coe_nnrealScale_of_pos zero_lt_one, NNReal.coe_one, one_smul]

variable (E) in
/-- Hörmander's embedding map sending $A \in CB(E)$ to the restriction of its support functional
$s_A$ to the closed dual unit ball $\overline{B}_{E^*}(0, 1)$. -/
def hormanderMap (A : ConvexClosedBoundeds (normedBicombing E)) :
    Metric.closedBall (0 : StrongDual ℝ E) 1 →ᵇ ℝ where
  toFun f := supportFun (A : Set E) f.1
  continuous_toFun := (continuous_supportFun A.isBounded).comp continuous_subtype_val
  map_bounded' := by
    obtain ⟨R, hR⟩ := A.isBounded.exists_norm_le
    obtain ⟨a₀, ha₀⟩ := A.nonempty
    have hR0 : 0 ≤ R := (norm_nonneg a₀).trans (hR a₀ ha₀)
    refine ⟨2 * R, fun x y ↦ ?_⟩
    rw [Real.dist_eq]
    calc
      |supportFun (A : Set E) x.1 - supportFun (A : Set E) y.1|
        ≤ R * ‖x.1 - y.1‖ := abs_supportFun_sub_le ⟨a₀, ha₀⟩ hR x.1 y.1
      _ ≤ R * (‖x.1‖ + ‖y.1‖) := by gcongr; exact norm_sub_le x.1 y.1
      _ ≤ R * (1 + 1) := by
        gcongr
        · exact mem_closedBall_zero_iff.1 x.2
        · exact mem_closedBall_zero_iff.1 y.2
      _ = 2 * R := by ring

theorem hormanderMap_def (A : ConvexClosedBoundeds (normedBicombing E)) :
    (hormanderMap E A : Metric.closedBall (0 : StrongDual ℝ E) 1 → ℝ) =
      fun f ↦ supportFun (A : Set E) f.1 := by rfl

@[simp, grind =]
theorem hormanderMap_apply (A : ConvexClosedBoundeds (normedBicombing E))
    (f : Metric.closedBall (0 : StrongDual ℝ E) 1) :
    hormanderMap E A f = supportFun (A : Set E) f.1 := by rfl

/-- Hörmander's map intertwines closed Minkowski addition on $CB(E)$ with pointwise addition. -/
@[simp]
theorem hormanderMap_closedMinkowskiAdd (A B : ConvexClosedBoundeds (normedBicombing E)) :
    hormanderMap E (closedMinkowskiAdd A B) = hormanderMap E A + hormanderMap E B := by
  ext f
  simp [supportFun_add A.nonempty A.isBounded B.nonempty B.isBounded]

/-- Hörmander's map intertwines nonnegative scaling on $CB(E)$ with scalar multiplication. -/
@[simp]
theorem hormanderMap_nnrealScale (r : ℝ≥0) (A : ConvexClosedBoundeds (normedBicombing E)) :
    hormanderMap E (nnrealScale r A) = (r : ℝ) • hormanderMap E A := by
  ext f
  rw [hormanderMap_apply, coe_nnrealScale, supportFun_closure,
    supportFun_smul_of_nonneg A.nonempty A.isBounded (r := (r : ℝ)) r.coe_nonneg f.1]
  rfl

variable (E) in
/-- The image of $CB(E)$ under Hörmander's map as a bundled convex cone in the Banach space of
bounded continuous functions on the closed dual unit ball. -/
def hormanderConvexCone : ConvexCone ℝ (Metric.closedBall (0 : StrongDual ℝ E) 1 →ᵇ ℝ) where
  carrier := Set.range (hormanderMap E)
  smul_mem' := by
    rintro c hc _ ⟨A, rfl⟩
    exact ⟨nnrealScale ⟨c, hc.le⟩ A, hormanderMap_nnrealScale ⟨c, hc.le⟩ A⟩
  add_mem' := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨closedMinkowskiAdd A B, hormanderMap_closedMinkowskiAdd A B⟩

variable (E) in
@[simp, grind =]
theorem coe_hormanderConvexCone :
    (hormanderConvexCone E : Set (Metric.closedBall (0 : StrongDual ℝ E) 1 →ᵇ ℝ)) =
      Set.range (hormanderMap E) := by rfl

@[simp, grind =]
theorem mem_hormanderConvexCone_iff
    {φ : Metric.closedBall (0 : StrongDual ℝ E) 1 →ᵇ ℝ} :
    φ ∈ hormanderConvexCone E ↔ φ ∈ Set.range (hormanderMap E) := by rfl

variable (E) in
theorem convex_range_hormanderMap : Convex ℝ (Set.range (hormanderMap E)) :=
  (hormanderConvexCone E).convex

private lemma supportFun_sub_le_dist_of_norm_le_one
    (A B : ConvexClosedBoundeds (normedBicombing E)) {f : StrongDual ℝ E} (hf : ‖f‖ ≤ 1) :
    supportFun (A : Set E) f - supportFun (B : Set E) f ≤ dist A B := by
  rw [sub_le_iff_le_add', supportFun_le_iff A.nonempty A.isBounded]
  intro a ha
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨b, hb, hab⟩ := A.exists_dist_lt_of_dist_lt ha (lt_add_of_pos_right (dist A B) hε)
  have hfab : f a - f b ≤ dist A B + ε := by
    calc
      f a - f b = f (a - b) := (map_sub f a b).symm
      _ ≤ ‖f (a - b)‖ := le_abs_self _
      _ ≤ ‖f‖ * ‖a - b‖ := f.le_opNorm (a - b)
      _ ≤ 1 * (dist A B + ε) := by
        gcongr
        rw [← dist_eq_norm]
        exact hab.le
      _ = dist A B + ε := one_mul _
  linarith [le_supportFun_of_mem B.isBounded hb f]

private lemma infDist_le_dist_hormanderMap
    (A B : ConvexClosedBoundeds (normedBicombing E)) {a : E} (ha : a ∈ A) :
    Metric.infDist a (B : Set E) ≤ dist (hormanderMap E A) (hormanderMap E B) := by
  set r : ℝ := dist (hormanderMap E A) (hormanderMap E B)
  have hr_nonneg : 0 ≤ r := dist_nonneg
  by_contra! hlt
  set ρ : ℝ := (r + Metric.infDist a (B : Set E)) / 2 with hρ_def
  have hrρ : r < ρ := by linarith
  have hρ_lt : ρ < Metric.infDist a (B : Set E) := by linarith
  have hρ_pos : 0 < ρ := hr_nonneg.trans_lt hrρ
  set K : Set E := (B : Set E) + Metric.ball (0 : E) ρ
  have hK_conv : Convex ℝ K :=
    (isConvexSet_normedBicombing_iff.1 B.isConvexSet).add (convex_ball (0 : E) ρ)
  have hK_open : IsOpen K := isOpen_ball.add_left
  have haK : a ∉ K := by
    rintro ⟨b, hb, u, hu, rfl⟩
    have hbu : dist (b + u) b < ρ := by simpa [dist_eq_norm] using mem_ball_zero_iff.1 hu
    exact hρ_lt.not_ge ((Metric.infDist_le_dist_of_mem hb).trans hbu.le)
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hK_conv hK_open haK
  obtain ⟨b₀, hb₀⟩ := B.nonempty
  have hb₀K : b₀ ∈ K := by
    refine ⟨b₀, hb₀, 0, Metric.mem_ball_self hρ_pos, add_zero b₀⟩
  have hf_ne : f ≠ 0 := by
    rintro rfl
    exact lt_irrefl (0 : ℝ) (hf b₀ hb₀K)
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.2 hf_ne
  set g : StrongDual ℝ E := ‖f‖⁻¹ • f
  have hg_norm : ‖g‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hf_pos.ne']
  have hg_mem : g ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 :=
    mem_closedBall_zero_iff.2 hg_norm.le
  have hg_sep : ∀ y ∈ K, g y < g a := fun y hy ↦ by
    simp only [g, _root_.smul_apply, smul_eq_mul]
    exact mul_lt_mul_of_pos_left (hf y hy) (inv_pos.2 hf_pos)
  have hB_bound : ∀ b ∈ (B : Set E), g b + ρ ≤ g a := by
    intro b hb
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ : ℝ := min (1 / 2) (ε / (2 * ρ))
    have hδ_pos : 0 < δ := by positivity
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_eps : 2 * δ * ρ ≤ ε := by
      have hle : δ ≤ ε / (2 * ρ) := min_le_right _ _
      have h2ρ : (2 * ρ) ≠ 0 := by positivity
      calc
        2 * δ * ρ = δ * (2 * ρ) := by ring
        _ ≤ (ε / (2 * ρ)) * (2 * ρ) := by gcongr
        _ = ε := div_mul_cancel₀ ε h2ρ
    set q : ℝ := 1 - δ with hq_def
    have hq_nonneg : 0 ≤ q := by linarith
    have hq_pos : 0 < q := by linarith
    have hq_lt : q < 1 := by linarith
    have hex_unit : ∃ w : E, ‖w‖ = 1 ∧ q < ‖g w‖ := by
      by_contra! hall
      have hle_q : ‖g‖ ≤ q := ContinuousLinearMap.opNorm_le_of_unit_norm hq_nonneg hall
      linarith
    obtain ⟨w, hw_norm, hw_gt⟩ := hex_unit
    have hex_pos : ∃ w' : E, ‖w'‖ = 1 ∧ q < g w' := by
      rw [Real.norm_eq_abs, lt_abs] at hw_gt
      rcases hw_gt with hpos | hneg
      · exact ⟨w, hw_norm, hpos⟩
      · exact ⟨-w, by rw [norm_neg, hw_norm], by simpa using hneg⟩
    obtain ⟨w', hw'_norm, hw'_gt⟩ := hex_pos
    set u : E := (q * ρ) • w'
    have hu_ball : u ∈ Metric.ball (0 : E) ρ := by
      rw [mem_ball_zero_iff, norm_smul, hw'_norm, mul_one,
        Real.norm_of_nonneg (mul_nonneg hq_nonneg hρ_pos.le)]
      nlinarith
    have hbu_lt : g (b + u) < g a := hg_sep (b + u) (add_mem_add hb hu_ball)
    have hgu : q * q * ρ < g u := by
      simp only [u, map_smul, smul_eq_mul]
      have hqρ_pos : 0 < q * ρ := mul_pos hq_pos hρ_pos
      nlinarith
    have hq_sq : ρ - ε ≤ q * q * ρ := by
      have h1 : (1 - 2 * δ) * ρ ≤ q * q * ρ := by
        have hsq : 1 - 2 * δ ≤ q * q := by
          rw [hq_def]
          nlinarith
        exact mul_le_mul_of_nonneg_right hsq hρ_pos.le
      linarith
    rw [map_add] at hbu_lt
    linarith
  have hsupB : supportFun (B : Set E) g ≤ g a - ρ := by
    rw [supportFun_le_iff B.nonempty B.isBounded]
    intro b hb
    linarith [hB_bound b hb]
  have hga_le : g a ≤ supportFun (A : Set E) g := le_supportFun_of_mem A.isBounded ha g
  have hρ_le_diff : ρ ≤ supportFun (A : Set E) g - supportFun (B : Set E) g := by linarith
  let gf : Metric.closedBall (0 : StrongDual ℝ E) 1 := ⟨g, hg_mem⟩
  have hdiff_le_r : supportFun (A : Set E) g - supportFun (B : Set E) g ≤ r := by
    calc
      supportFun (A : Set E) g - supportFun (B : Set E) g
        ≤ |supportFun (A : Set E) g - supportFun (B : Set E) g| := le_abs_self _
      _ = dist (hormanderMap E A gf) (hormanderMap E B gf) :=
        (Real.dist_eq _ _).symm
      _ ≤ r := BoundedContinuousFunction.dist_coe_le_dist gf
  linarith

/-- Hörmander's distance identity: the uniform distance between support functionals on the closed
dual unit ball equals the Hausdorff distance on $CB(E)$. -/
theorem dist_hormanderMap (A B : ConvexClosedBoundeds (normedBicombing E)) :
    dist (hormanderMap E A) (hormanderMap E B) = dist A B := by
  refine le_antisymm ?_ ?_
  · rw [BoundedContinuousFunction.dist_le dist_nonneg]
    intro f
    have hf1 : ‖f.1‖ ≤ 1 := mem_closedBall_zero_iff.1 f.2
    rw [hormanderMap_apply, hormanderMap_apply, Real.dist_eq, abs_sub_le_iff]
    exact ⟨supportFun_sub_le_dist_of_norm_le_one A B hf1,
      dist_comm B A ▸ supportFun_sub_le_dist_of_norm_le_one B A hf1⟩
  · rw [ConvexClosedBoundeds.dist_eq_max_sSup_infDist]
    refine max_le ?_ ?_
    · rw [csSup_le_iff
        ⟨dist A B, by rintro _ ⟨a, ha, rfl⟩; exact A.infDist_le_dist_of_mem ha⟩
        (A.nonempty.image _)]
      rintro _ ⟨a, ha, rfl⟩
      exact infDist_le_dist_hormanderMap A B ha
    · rw [dist_comm (hormanderMap E A) (hormanderMap E B)]
      rw [csSup_le_iff
        ⟨dist B A, by rintro _ ⟨b, hb, rfl⟩; exact B.infDist_le_dist_of_mem hb⟩
        (B.nonempty.image _)]
      rintro _ ⟨b, hb, rfl⟩
      exact infDist_le_dist_hormanderMap B A hb

variable (E) in
/-- Hörmander's embedding $CB(E) \to C_b(\overline{B}_{E^*}(0, 1), \mathbb{R})$ is an isometry. -/
theorem isometry_hormanderMap : Isometry (hormanderMap E) :=
  Isometry.of_dist_eq dist_hormanderMap

variable (E) in
/-- Hörmander's embedding is injective on $CB(E)$. -/
theorem hormanderMap_injective : Function.Injective (hormanderMap E) :=
  (isometry_hormanderMap E).injective

theorem closedMinkowskiAdd_assoc (A B C : ConvexClosedBoundeds (normedBicombing E)) :
    closedMinkowskiAdd (closedMinkowskiAdd A B) C =
      closedMinkowskiAdd A (closedMinkowskiAdd B C) :=
  hormanderMap_injective E <| by simp [add_assoc]

theorem nnrealScale_mul (r s : ℝ≥0) (A : ConvexClosedBoundeds (normedBicombing E)) :
    nnrealScale (r * s) A = nnrealScale r (nnrealScale s A) :=
  hormanderMap_injective E <| by simp [NNReal.coe_mul, mul_smul]

theorem nnrealScale_add (r s : ℝ≥0) (A : ConvexClosedBoundeds (normedBicombing E)) :
    nnrealScale (r + s) A = closedMinkowskiAdd (nnrealScale r A) (nnrealScale s A) :=
  hormanderMap_injective E <| by simp [NNReal.coe_add, add_smul]

theorem nnrealScale_closedMinkowskiAdd (r : ℝ≥0)
    (A B : ConvexClosedBoundeds (normedBicombing E)) :
    nnrealScale r (closedMinkowskiAdd A B) =
      closedMinkowskiAdd (nnrealScale r A) (nnrealScale r B) :=
  hormanderMap_injective E <| by simp [smul_add]

end SupportFunctional

/-! ### Minkowski Geodesic Bicombing on $CB(E)$ for Normed Spaces -/

section NormedHyperspaceBicombing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def normedHyperspaceInterp (A B : ConvexClosedBoundeds (normedBicombing E))
    (t : unitInterval) : ConvexClosedBoundeds (normedBicombing E) :=
  ⟨⟨closure ((1 - (t : ℝ)) • (A : Set E) + (t : ℝ) • (B : Set E)),
      ⟨(A.nonempty.smul_set.add B.nonempty.smul_set).closure, isClosed_closure,
        ((A.isBounded.smul₀ (1 - (t : ℝ))).add (B.isBounded.smul₀ (t : ℝ))).closure⟩⟩,
    isConvexSet_normedBicombing_iff.2 <|
      (((isConvexSet_normedBicombing_iff.1 A.isConvexSet).smul (1 - (t : ℝ))).add
        ((isConvexSet_normedBicombing_iff.1 B.isConvexSet).smul (t : ℝ))).closure⟩

private lemma normedHyperspaceInterp_eq_closedMinkowskiAdd
    (A B : ConvexClosedBoundeds (normedBicombing E)) (t : unitInterval) :
    normedHyperspaceInterp A B t =
      closedMinkowskiAdd (nnrealScale (NNReal.mk (1 - (t : ℝ)) (unitInterval.one_sub_nonneg t)) A)
        (nnrealScale (NNReal.mk (t : ℝ) t.2.1) B) := by
  apply ConvexClosedBoundeds.ext
  change closure ((1 - (t : ℝ)) • (A : Set E) + (t : ℝ) • (B : Set E)) = _
  rw [coe_closedMinkowskiAdd, coe_nnrealScale_eq_smul, coe_nnrealScale_eq_smul]
  rfl

private lemma hormanderMap_normedHyperspaceInterp
    (A B : ConvexClosedBoundeds (normedBicombing E)) (t : unitInterval) :
    hormanderMap E (normedHyperspaceInterp A B t) =
      (1 - (t : ℝ)) • hormanderMap E A + (t : ℝ) • hormanderMap E B := by
  rw [normedHyperspaceInterp_eq_closedMinkowskiAdd, hormanderMap_closedMinkowskiAdd,
    hormanderMap_nnrealScale, hormanderMap_nnrealScale]
  rfl

variable (E) in
/-- The Minkowski geodesic bicombing $\Sigma(A, B, t) = \overline{(1 - t)A + tB}$ on $CB(E)$ for a
real normed space $E$. -/
def normedHyperspaceBicombing : GeodesicBicombing (ConvexClosedBoundeds (normedBicombing E)) where
  toFun := normedHyperspaceInterp
  apply_zero' A B := (hormanderMap_injective E) <| by
    simp [hormanderMap_normedHyperspaceInterp]
  apply_one' A B := (hormanderMap_injective E) <| by
    simp [hormanderMap_normedHyperspaceInterp]
  dist_apply_eq' A B s t := by
    rw [← dist_hormanderMap, ← dist_hormanderMap A B,
      hormanderMap_normedHyperspaceInterp, hormanderMap_normedHyperspaceInterp,
      ← normedBicombing_apply, ← normedBicombing_apply]
    exact (normedBicombing _).dist_apply_eq (hormanderMap E A) (hormanderMap E B) s t

@[simp, grind =]
theorem coe_normedHyperspaceBicombing (A B : ConvexClosedBoundeds (normedBicombing E))
    (t : unitInterval) :
    ((normedHyperspaceBicombing E A B t : ConvexClosedBoundeds (normedBicombing E)) : Set E) =
      closure ((1 - (t : ℝ)) • (A : Set E) + (t : ℝ) • (B : Set E)) := by rfl

/-- Hörmander's map intertwines `normedHyperspaceBicombing` with linear interpolation. -/
theorem hormanderMap_normedHyperspaceBicombing
    (A B : ConvexClosedBoundeds (normedBicombing E)) (t : unitInterval) :
    hormanderMap E (normedHyperspaceBicombing E A B t) =
      (1 - (t : ℝ)) • hormanderMap E A + (t : ℝ) • hormanderMap E B :=
  hormanderMap_normedHyperspaceInterp A B t

variable (E) in
/-- On a real normed space, $\Sigma(A, B, t) = \overline{(1 - t)A + tB}$ is consistent on
$CB(E)$. -/
theorem isConsistent_normedHyperspaceBicombing :
    (normedHyperspaceBicombing E).IsConsistent := by
  rw [GeodesicBicombing.isConsistent_iff]
  intro A B r s t hrs
  refine (hormanderMap_injective E) ?_
  simp only [hormanderMap_normedHyperspaceBicombing, ← normedBicombing_apply]
  exact GeodesicBicombing.isConsistent_iff.1 (isConsistent_normedBicombing _)
    (hormanderMap E A) (hormanderMap E B) r s t hrs

variable (E) in
/-- On a real normed space, $\Sigma(A, B, t) = \overline{(1 - t)A + tB}$ is conical on $CB(E)$. -/
theorem isConical_normedHyperspaceBicombing :
    (normedHyperspaceBicombing E).IsConical := by
  rw [GeodesicBicombing.isConical_iff]
  intro A B C D t
  rw [← dist_hormanderMap, ← dist_hormanderMap A C, ← dist_hormanderMap B D,
    hormanderMap_normedHyperspaceBicombing, hormanderMap_normedHyperspaceBicombing,
    ← normedBicombing_apply, ← normedBicombing_apply]
  exact GeodesicBicombing.isConical_iff.1 (isConical_normedBicombing _)
    (hormanderMap E A) (hormanderMap E B) (hormanderMap E C) (hormanderMap E D) t

variable (E) in
/-- On a real normed space, $\Sigma(A, B, t) = \overline{(1 - t)A + tB}$ is a convex bicombing on
$CB(E)$. -/
theorem isConvexBicombing_normedHyperspaceBicombing :
    (normedHyperspaceBicombing E).IsConvexBicombing :=
  (isConical_normedHyperspaceBicombing E).isConvexBicombing_of_isConsistent
    (isConsistent_normedHyperspaceBicombing E)

variable (E) in
/-- On a real normed space, $\Sigma(A, B, t) = \overline{(1 - t)A + tB}$ is reversible on
$CB(E)$. -/
theorem isReversible_normedHyperspaceBicombing :
    (normedHyperspaceBicombing E).IsReversible := by
  rw [GeodesicBicombing.isReversible_iff]
  intro A B t
  refine (hormanderMap_injective E) ?_
  simp only [hormanderMap_normedHyperspaceBicombing, ← normedBicombing_apply]
  exact GeodesicBicombing.isReversible_iff.1 (isReversible_normedBicombing _)
    (hormanderMap E A) (hormanderMap E B) t

end NormedHyperspaceBicombing

/-! ### Pairwise Geodesic Join and Conical Bicombing on $CB(X)$ -/

section BicombingJoin

variable {X : Type*} [MetricSpace X]

/-- Pairwise geodesic join $\bigcup_{a \in A} \bigcup_{b \in B} \{\sigma(a, b, t)\}$ of two subsets
$A, B \subseteq X$ at parameter $t \in [0, 1]$. -/
def bicombingJoin (σ : GeodesicBicombing X) (A B : Set X) (t : unitInterval) : Set X :=
  ⋃ a ∈ A, ⋃ b ∈ B, {σ a b t}

theorem bicombingJoin_def (σ : GeodesicBicombing X) (A B : Set X) (t : unitInterval) :
    bicombingJoin σ A B t = ⋃ a ∈ A, ⋃ b ∈ B, {σ a b t} := by rfl

@[simp, grind =]
theorem mem_bicombingJoin_iff {σ : GeodesicBicombing X} {A B : Set X} {t : unitInterval} {z : X} :
    z ∈ bicombingJoin σ A B t ↔ ∃ a ∈ A, ∃ b ∈ B, σ a b t = z := by
  simp [bicombingJoin_def, eq_comm]

theorem apply_mem_bicombingJoin {σ : GeodesicBicombing X} {A B : Set X} {a b : X}
    (ha : a ∈ A) (hb : b ∈ B) (t : unitInterval) :
    σ a b t ∈ bicombingJoin σ A B t :=
  mem_bicombingJoin_iff.2 ⟨a, ha, b, hb, rfl⟩

@[simp]
theorem bicombingJoin_zero {σ : GeodesicBicombing X} {A B : Set X} (hB : B.Nonempty) :
    bicombingJoin σ A B 0 = A := by
  obtain ⟨b₀, hb₀⟩ := hB
  ext x
  simp only [mem_bicombingJoin_iff, GeodesicBicombing.apply_zero]
  exact ⟨fun ⟨a, ha, _, _, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨x, hx, b₀, hb₀, rfl⟩⟩

@[simp]
theorem bicombingJoin_one {σ : GeodesicBicombing X} {A B : Set X} (hA : A.Nonempty) :
    bicombingJoin σ A B 1 = B := by
  obtain ⟨a₀, ha₀⟩ := hA
  ext x
  simp only [mem_bicombingJoin_iff, GeodesicBicombing.apply_one]
  exact ⟨fun ⟨_, _, b, hb, hbx⟩ ↦ hbx ▸ hb, fun hx ↦ ⟨a₀, ha₀, x, hx, rfl⟩⟩

/-- If $A$ and $B$ are nonempty, their pairwise geodesic join is nonempty. -/
theorem Nonempty.bicombingJoin {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (σ : GeodesicBicombing X) (t : unitInterval) :
    (bicombingJoin σ A B t).Nonempty := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  exact ⟨σ a b t, apply_mem_bicombingJoin ha hb t⟩

/-- Under a conical bicombing, the pairwise join of two bounded sets is bounded. -/
theorem GeodesicBicombing.IsConical.isBounded_bicombingJoin {σ : GeodesicBicombing X}
    (hcon : σ.IsConical) {A B : Set X} (hAbdd : Bornology.IsBounded A)
    (hBbdd : Bornology.IsBounded B) (t : unitInterval) :
    Bornology.IsBounded (bicombingJoin σ A B t) := by
  rw [Metric.isBounded_iff]
  refine ⟨(1 - (t : ℝ)) * Metric.diam A + (t : ℝ) * Metric.diam B, ?_⟩
  intro x hx y hy
  obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_bicombingJoin_iff.1 hx
  obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := mem_bicombingJoin_iff.1 hy
  calc
    dist (σ a₁ b₁ t) (σ a₂ b₂ t)
      ≤ (1 - (t : ℝ)) * dist a₁ a₂ + (t : ℝ) * dist b₁ b₂ :=
        GeodesicBicombing.isConical_iff.1 hcon a₁ b₁ a₂ b₂ t
    _ ≤ (1 - (t : ℝ)) * Metric.diam A + (t : ℝ) * Metric.diam B := by
      gcongr
      · exact unitInterval.one_sub_nonneg t
      · exact Metric.dist_le_diam_of_mem hAbdd ha₁ ha₂
      · exact t.2.1
      · exact Metric.dist_le_diam_of_mem hBbdd hb₁ hb₂

/-- Under a conical bicombing, the diameter of `bicombingJoin σ A B t` is bounded by
$(1 - t)\,\mathrm{diam}(A) + t\,\mathrm{diam}(B) \le \mathrm{diam}(A) + \mathrm{diam}(B)$. -/
theorem GeodesicBicombing.IsConical.diam_bicombingJoin_le {σ : GeodesicBicombing X}
    (hcon : σ.IsConical) {A B : Set X} (hAbdd : Bornology.IsBounded A)
    (hBbdd : Bornology.IsBounded B) (t : unitInterval) :
    Metric.diam (bicombingJoin σ A B t) ≤
      (1 - (t : ℝ)) * Metric.diam A + (t : ℝ) * Metric.diam B := by
  have hnonneg : 0 ≤ (1 - (t : ℝ)) * Metric.diam A + (t : ℝ) * Metric.diam B :=
    add_nonneg (mul_nonneg (unitInterval.one_sub_nonneg t) Metric.diam_nonneg)
      (mul_nonneg t.2.1 Metric.diam_nonneg)
  refine Metric.diam_le_of_forall_dist_le hnonneg fun x hx y hy ↦ ?_
  obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_bicombingJoin_iff.1 hx
  obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := mem_bicombingJoin_iff.1 hy
  calc
    dist (σ a₁ b₁ t) (σ a₂ b₂ t)
      ≤ (1 - (t : ℝ)) * dist a₁ a₂ + (t : ℝ) * dist b₁ b₂ :=
        GeodesicBicombing.isConical_iff.1 hcon a₁ b₁ a₂ b₂ t
    _ ≤ (1 - (t : ℝ)) * Metric.diam A + (t : ℝ) * Metric.diam B := by
      gcongr
      · exact unitInterval.one_sub_nonneg t
      · exact Metric.dist_le_diam_of_mem hAbdd ha₁ ha₂
      · exact t.2.1
      · exact Metric.dist_le_diam_of_mem hBbdd hb₁ hb₂

end BicombingJoin

section NormedJoinAlignment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a real normed space, the pairwise join under `normedBicombing E` coincides with the linear
Minkowski combination $(1 - t)A + tB$. -/
theorem bicombingJoin_normedBicombing_eq (A B : Set E) (t : unitInterval) :
    bicombingJoin (normedBicombing E) A B t = (1 - (t : ℝ)) • A + (t : ℝ) • B := by
  ext z
  simp only [mem_bicombingJoin_iff, normedBicombing_apply, Set.mem_add, Set.mem_smul_set]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(1 - (t : ℝ)) • a, ⟨a, ha, rfl⟩, (t : ℝ) • b, ⟨b, hb, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

/-- On a real normed space, the closure of the pairwise geodesic join recovers
`normedHyperspaceBicombing E A B t`. -/
theorem closure_bicombingJoin_normedBicombing_eq
    (A B : ConvexClosedBoundeds (normedBicombing E)) (t : unitInterval) :
    closure (bicombingJoin (normedBicombing E) A B t) =
      (normedHyperspaceBicombing E A B t : Set E) := by
  rw [bicombingJoin_normedBicombing_eq, coe_normedHyperspaceBicombing]

/-- On a real normed space, the pairwise join of two convex sets in $CB(E)$ is already convex, so
its closed convex hull equals its topological closure. -/
theorem closedConvexHull_bicombingJoin_normedBicombing_eq
    (A B : ConvexClosedBoundeds (normedBicombing E)) (t : unitInterval) :
    (normedBicombing E).closedConvexHull (bicombingJoin (normedBicombing E) A B t) =
      closure (bicombingJoin (normedBicombing E) A B t) := by
  refine (isConical_normedBicombing E).closedConvexHull_eq_closure ?_
  rw [bicombingJoin_normedBicombing_eq, isConvexSet_normedBicombing_iff]
  exact ((isConvexSet_normedBicombing_iff.1 A.isConvexSet).smul (1 - (t : ℝ))).add
    ((isConvexSet_normedBicombing_iff.1 B.isConvexSet).smul (t : ℝ))

end NormedJoinAlignment

section HyperspaceBicombing

variable {X : Type*} [MetricSpace X]

/-- Closed-convex-hull curve $\gamma(t) = \overline{\mathrm{co}}(\bigcup_{a \in A, b \in B}
\{\sigma(a, b, t)\})$ in $CB(X)$ under a conical bicombing. -/
def hyperspaceCurve {σ : GeodesicBicombing X} (hcon : σ.IsConical)
    (A B : ConvexClosedBoundeds σ) (t : unitInterval) : ConvexClosedBoundeds σ :=
  ConvexClosedBoundeds.ofClosedConvexHull hcon
    (Nonempty.bicombingJoin A.nonempty B.nonempty σ t)
    (hcon.isBounded_bicombingJoin A.isBounded B.isBounded t)

theorem hyperspaceCurve_def {σ : GeodesicBicombing X} (hcon : σ.IsConical)
    (A B : ConvexClosedBoundeds σ) (t : unitInterval) :
    hyperspaceCurve hcon A B t =
      ConvexClosedBoundeds.ofClosedConvexHull hcon
        (Nonempty.bicombingJoin A.nonempty B.nonempty σ t)
        (hcon.isBounded_bicombingJoin A.isBounded B.isBounded t) := by rfl

@[simp, grind =]
theorem coe_hyperspaceCurve {σ : GeodesicBicombing X} (hcon : σ.IsConical)
    (A B : ConvexClosedBoundeds σ) (t : unitInterval) :
    ((hyperspaceCurve hcon A B t : ConvexClosedBoundeds σ) : Set X) =
      σ.closedConvexHull (bicombingJoin σ A B t) := by
  rw [hyperspaceCurve_def, ConvexClosedBoundeds.coe_ofClosedConvexHull]

@[simp]
theorem hyperspaceCurve_zero {σ : GeodesicBicombing X} (hcon : σ.IsConical)
    (A B : ConvexClosedBoundeds σ) :
    hyperspaceCurve hcon A B 0 = A := by
  apply ConvexClosedBoundeds.ext
  rw [coe_hyperspaceCurve, bicombingJoin_zero B.nonempty,
    A.isConvexSet.closedConvexHull_eq A.isClosed]

@[simp]
theorem hyperspaceCurve_one {σ : GeodesicBicombing X} (hcon : σ.IsConical)
    (A B : ConvexClosedBoundeds σ) :
    hyperspaceCurve hcon A B 1 = B := by
  apply ConvexClosedBoundeds.ext
  rw [coe_hyperspaceCurve, bicombingJoin_one A.nonempty,
    B.isConvexSet.closedConvexHull_eq B.isClosed]

private lemma infDist_closedConvexHull_join_le_of_lt_left {σ : GeodesicBicombing X}
    (hcons : σ.IsConsistent) (hconv : σ.IsConvexBicombing)
    (A B : ConvexClosedBoundeds σ) {s t : unitInterval} (hst : (s : ℝ) < (t : ℝ))
    {z : X} (hz : z ∈ bicombingJoin σ A B s) :
    Metric.infDist z (σ.closedConvexHull (bicombingJoin σ A B t)) ≤
      ((t : ℝ) - (s : ℝ)) * dist A B := by
  have hcon : σ.IsConical := hconv.isConical
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_bicombingJoin_iff.1 hz
  have ht_pos : 0 < (t : ℝ) := s.2.1.trans_lt hst
  have hts_pos : 0 < (t : ℝ) - (s : ℝ) := sub_pos.2 hst
  let lam : unitInterval := ⟨(s : ℝ) / (t : ℝ), div_nonneg s.2.1 ht_pos.le,
    (div_le_one ht_pos).2 hst.le⟩
  have hcomb : unitComb 0 t lam = s := by
    ext
    simp [lam, div_mul_cancel₀ (s : ℝ) ht_pos.ne']
  have hz_eq : σ a b s = σ a (σ a b t) lam := by
    have h := GeodesicBicombing.isConsistent_iff.1 hcons a b 0 t lam ht_pos
    simpa [hcomb] using h.symm
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := ε / ((t : ℝ) - (s : ℝ))
  have hδ_pos : 0 < δ := div_pos hε hts_pos
  obtain ⟨b', hb', hab'⟩ := A.exists_dist_lt_of_dist_lt ha (lt_add_of_pos_right (dist A B) hδ_pos)
  have hzt_mem : σ a b t ∈ σ.closedConvexHull (bicombingJoin σ A B t) :=
    σ.subset_closedConvexHull _ (apply_mem_bicombingJoin ha hb t)
  have hzt'_mem : σ a b' t ∈ σ.closedConvexHull (bicombingJoin σ A B t) :=
    σ.subset_closedConvexHull _ (apply_mem_bicombingJoin ha hb' t)
  have hmid_mem : σ (σ a b' t) (σ a b t) lam ∈ σ.closedConvexHull (bicombingJoin σ A B t) :=
    GeodesicBicombing.isConvexSet_iff.1 (σ.isConvexSet_closedConvexHull _) hzt'_mem hzt_mem lam
  have hcoef : (1 - (lam : ℝ)) * (t : ℝ) = (t : ℝ) - (s : ℝ) := by
    change (1 - (s : ℝ) / (t : ℝ)) * (t : ℝ) = (t : ℝ) - (s : ℝ)
    field_simp [ht_pos.ne']
  calc
    Metric.infDist (σ a b s) (σ.closedConvexHull (bicombingJoin σ A B t))
      ≤ dist (σ a b s) (σ (σ a b' t) (σ a b t) lam) :=
        Metric.infDist_le_dist_of_mem hmid_mem
    _ = dist (σ a (σ a b t) lam) (σ (σ a b' t) (σ a b t) lam) := by rw [hz_eq]
    _ ≤ (1 - (lam : ℝ)) * dist a (σ a b' t) + (lam : ℝ) * dist (σ a b t) (σ a b t) :=
        GeodesicBicombing.isConical_iff.1 hcon a (σ a b t) (σ a b' t) (σ a b t) lam
    _ = (1 - (lam : ℝ)) * ((t : ℝ) * dist a b') := by
        rw [dist_self, mul_zero, add_zero, σ.dist_left_apply]
    _ = ((t : ℝ) - (s : ℝ)) * dist a b' := by rw [← mul_assoc, hcoef]
    _ ≤ ((t : ℝ) - (s : ℝ)) * (dist A B + δ) := by gcongr
    _ = ((t : ℝ) - (s : ℝ)) * dist A B + ε := by
        simp [δ, mul_add, mul_div_cancel₀ ε hts_pos.ne']

private lemma infDist_closedConvexHull_join_le_of_lt_right {σ : GeodesicBicombing X}
    (hcons : σ.IsConsistent) (hconv : σ.IsConvexBicombing)
    (A B : ConvexClosedBoundeds σ) {s t : unitInterval} (hst : (s : ℝ) < (t : ℝ))
    {w : X} (hw : w ∈ bicombingJoin σ A B t) :
    Metric.infDist w (σ.closedConvexHull (bicombingJoin σ A B s)) ≤
      ((t : ℝ) - (s : ℝ)) * dist A B := by
  have hcon : σ.IsConical := hconv.isConical
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_bicombingJoin_iff.1 hw
  have hs_lt_one : (s : ℝ) < 1 := hst.trans_le t.2.2
  have hs1_pos : 0 < 1 - (s : ℝ) := sub_pos.2 hs_lt_one
  have hts_pos : 0 < (t : ℝ) - (s : ℝ) := sub_pos.2 hst
  let mu : unitInterval := ⟨((t : ℝ) - (s : ℝ)) / (1 - (s : ℝ)),
    div_nonneg hts_pos.le hs1_pos.le,
    (div_le_one hs1_pos).2 (sub_le_sub_right t.2.2 (s : ℝ))⟩
  have hcomb : unitComb s 1 mu = t := by
    ext
    rw [coe_unitComb]
    change (1 - ((t : ℝ) - (s : ℝ)) / (1 - (s : ℝ))) * (s : ℝ) +
      (((t : ℝ) - (s : ℝ)) / (1 - (s : ℝ))) * 1 = (t : ℝ)
    field_simp [hs1_pos.ne']
    ring
  have hw_eq : σ a b t = σ (σ a b s) b mu := by
    have h := GeodesicBicombing.isConsistent_iff.1 hcons a b s 1 mu hs_lt_one
    simpa [hcomb] using h.symm
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := ε / ((t : ℝ) - (s : ℝ))
  have hδ_pos : 0 < δ := div_pos hε hts_pos
  have hBA_lt : dist B A < dist A B + δ := by
    rw [dist_comm]
    exact lt_add_of_pos_right (dist A B) hδ_pos
  obtain ⟨a', ha', hba'⟩ := B.exists_dist_lt_of_dist_lt hb hBA_lt
  have hzs_mem : σ a b s ∈ σ.closedConvexHull (bicombingJoin σ A B s) :=
    σ.subset_closedConvexHull _ (apply_mem_bicombingJoin ha hb s)
  have hzs'_mem : σ a' b s ∈ σ.closedConvexHull (bicombingJoin σ A B s) :=
    σ.subset_closedConvexHull _ (apply_mem_bicombingJoin ha' hb s)
  have hmid_mem : σ (σ a b s) (σ a' b s) mu ∈ σ.closedConvexHull (bicombingJoin σ A B s) :=
    GeodesicBicombing.isConvexSet_iff.1 (σ.isConvexSet_closedConvexHull _) hzs_mem hzs'_mem mu
  have hcoef : (mu : ℝ) * (1 - (s : ℝ)) = (t : ℝ) - (s : ℝ) :=
    div_mul_cancel₀ ((t : ℝ) - (s : ℝ)) hs1_pos.ne'
  calc
    Metric.infDist (σ a b t) (σ.closedConvexHull (bicombingJoin σ A B s))
      ≤ dist (σ a b t) (σ (σ a b s) (σ a' b s) mu) :=
        Metric.infDist_le_dist_of_mem hmid_mem
    _ = dist (σ (σ a b s) b mu) (σ (σ a b s) (σ a' b s) mu) := by rw [hw_eq]
    _ ≤ (1 - (mu : ℝ)) * dist (σ a b s) (σ a b s) + (mu : ℝ) * dist b (σ a' b s) :=
        GeodesicBicombing.isConical_iff.1 hcon (σ a b s) b (σ a b s) (σ a' b s) mu
    _ = (mu : ℝ) * ((1 - (s : ℝ)) * dist a' b) := by
        rw [dist_self, mul_zero, zero_add, σ.dist_right_apply]
    _ = ((t : ℝ) - (s : ℝ)) * dist a' b := by rw [← mul_assoc, hcoef]
    _ ≤ ((t : ℝ) - (s : ℝ)) * (dist A B + δ) := by
        rw [dist_comm a' b]
        gcongr
    _ = ((t : ℝ) - (s : ℝ)) * dist A B + ε := by
        simp [δ, mul_add, mul_div_cancel₀ ε hts_pos.ne']

/-- Upper Hausdorff distance estimate along `hyperspaceCurve` for $s < t$. -/
theorem dist_hyperspaceCurve_le_of_lt {σ : GeodesicBicombing X}
    (hcons : σ.IsConsistent) (hconv : σ.IsConvexBicombing)
    (A B : ConvexClosedBoundeds σ) {s t : unitInterval} (hst : (s : ℝ) < (t : ℝ)) :
    dist (hyperspaceCurve hconv.isConical A B s) (hyperspaceCurve hconv.isConical A B t) ≤
      ((t : ℝ) - (s : ℝ)) * dist A B := by
  have hcon : σ.IsConical := hconv.isConical
  set Zs := bicombingJoin σ A B s
  set Zt := bicombingJoin σ A B t
  have hZs_ne : Zs.Nonempty := Nonempty.bicombingJoin A.nonempty B.nonempty σ s
  have hZt_ne : Zt.Nonempty := Nonempty.bicombingJoin A.nonempty B.nonempty σ t
  have hZs_bdd : Bornology.IsBounded Zs := hcon.isBounded_bicombingJoin A.isBounded B.isBounded s
  have hZt_bdd : Bornology.IsBounded Zt := hcon.isBounded_bicombingJoin A.isBounded B.isBounded t
  rw [ConvexClosedBoundeds.dist_eq_max_sSup_infDist, coe_hyperspaceCurve, coe_hyperspaceCurve,
    sSup_infDist_closedConvexHull_eq hcon hZs_ne hZs_bdd
      (hZt_ne.mono (σ.subset_closedConvexHull Zt)) (σ.isConvexSet_closedConvexHull Zt),
    sSup_infDist_closedConvexHull_eq hcon hZt_ne hZt_bdd
      (hZs_ne.mono (σ.subset_closedConvexHull Zs)) (σ.isConvexSet_closedConvexHull Zs)]
  refine max_le ?_ ?_
  · rw [csSup_le_iff
      ⟨((t : ℝ) - (s : ℝ)) * dist A B, by
        rintro _ ⟨z, hz, rfl⟩
        exact infDist_closedConvexHull_join_le_of_lt_left hcons hconv A B hst hz⟩
      (hZs_ne.image _)]
    rintro _ ⟨z, hz, rfl⟩
    exact infDist_closedConvexHull_join_le_of_lt_left hcons hconv A B hst hz
  · rw [csSup_le_iff
      ⟨((t : ℝ) - (s : ℝ)) * dist A B, by
        rintro _ ⟨w, hw, rfl⟩
        exact infDist_closedConvexHull_join_le_of_lt_right hcons hconv A B hst hw⟩
      (hZt_ne.image _)]
    rintro _ ⟨w, hw, rfl⟩
    exact infDist_closedConvexHull_join_le_of_lt_right hcons hconv A B hst hw

/-- The closed-convex-hull geodesic bicombing
$\Sigma(A, B, t) = \overline{\mathrm{co}}(\bigcup_{a \in A} \bigcup_{b \in B} \{\sigma(a, b, t)\})$
on $CB(X)$ induced by a consistent convex geodesic bicombing $\sigma$ on $X$. -/
def hyperspaceBicombing {σ : GeodesicBicombing X} (hcons : σ.IsConsistent)
    (hconv : σ.IsConvexBicombing) : GeodesicBicombing (ConvexClosedBoundeds σ) :=
  GeodesicBicombing.ofDistLeOfLt (hyperspaceCurve hconv.isConical)
    (hyperspaceCurve_zero hconv.isConical)
    (hyperspaceCurve_one hconv.isConical)
    fun A B _ _ hst ↦ dist_hyperspaceCurve_le_of_lt hcons hconv A B hst

theorem hyperspaceBicombing_def {σ : GeodesicBicombing X} (hcons : σ.IsConsistent)
    (hconv : σ.IsConvexBicombing) :
    hyperspaceBicombing hcons hconv =
      GeodesicBicombing.ofDistLeOfLt (hyperspaceCurve hconv.isConical)
        (hyperspaceCurve_zero hconv.isConical)
        (hyperspaceCurve_one hconv.isConical)
        (fun A B _ _ hst ↦ dist_hyperspaceCurve_le_of_lt hcons hconv A B hst) := by rfl

theorem hyperspaceBicombing_apply {σ : GeodesicBicombing X} (hcons : σ.IsConsistent)
    (hconv : σ.IsConvexBicombing) (A B : ConvexClosedBoundeds σ) (t : unitInterval) :
    hyperspaceBicombing hcons hconv A B t = hyperspaceCurve hconv.isConical A B t :=
  GeodesicBicombing.ofDistLeOfLt_apply _ _ _ _ A B t

@[simp, grind =]
theorem coe_hyperspaceBicombing {σ : GeodesicBicombing X} (hcons : σ.IsConsistent)
    (hconv : σ.IsConvexBicombing) (A B : ConvexClosedBoundeds σ) (t : unitInterval) :
    ((hyperspaceBicombing hcons hconv A B t : ConvexClosedBoundeds σ) : Set X) =
      σ.closedConvexHull (bicombingJoin σ A B t) := by
  rw [hyperspaceBicombing_apply, coe_hyperspaceCurve]

/-- The diameter of $\Sigma(A, B, t)$ is bounded by
$(1 - t)\,\mathrm{diam}(A) + t\,\mathrm{diam}(B) \le \mathrm{diam}(A) + \mathrm{diam}(B)$. -/
theorem diam_hyperspaceBicombing_le {σ : GeodesicBicombing X} (hcons : σ.IsConsistent)
    (hconv : σ.IsConvexBicombing) (A B : ConvexClosedBoundeds σ) (t : unitInterval) :
    Metric.diam ((hyperspaceBicombing hcons hconv A B t : ConvexClosedBoundeds σ) : Set X) ≤
      Metric.diam (A : Set X) + Metric.diam (B : Set X) := by
  have hcon : σ.IsConical := hconv.isConical
  rw [coe_hyperspaceBicombing,
    hcon.diam_closedConvexHull_eq (hcon.isBounded_bicombingJoin A.isBounded B.isBounded t)]
  refine (hcon.diam_bicombingJoin_le A.isBounded B.isBounded t).trans ?_
  have hA : (1 - (t : ℝ)) * Metric.diam (A : Set X) ≤ 1 * Metric.diam (A : Set X) :=
    mul_le_mul_of_nonneg_right (unitInterval.one_sub_le_one t) Metric.diam_nonneg
  have hB : (t : ℝ) * Metric.diam (B : Set X) ≤ 1 * Metric.diam (B : Set X) :=
    mul_le_mul_of_nonneg_right t.2.2 Metric.diam_nonneg
  linarith

/-- Constant-speed distance law for `hyperspaceBicombing` on $CB(X)$. -/
theorem dist_hyperspaceBicombing_eq {σ : GeodesicBicombing X} (hcons : σ.IsConsistent)
    (hconv : σ.IsConvexBicombing) (A B : ConvexClosedBoundeds σ) (s t : unitInterval) :
    dist (hyperspaceBicombing hcons hconv A B s) (hyperspaceBicombing hcons hconv A B t) =
      |(t : ℝ) - (s : ℝ)| * dist A B :=
  (hyperspaceBicombing hcons hconv).dist_apply_eq A B s t

/-- For any $A, B \in CB(X)$, the curve $t \mapsto \Sigma(A, B, t)$ is a linearly reparametrized
geodesic segment connecting $A$ and $B$ in $CB(X)$. -/
theorem isGeodesicSegment_hyperspaceBicombing {σ : GeodesicBicombing X} (hcons : σ.IsConsistent)
    (hconv : σ.IsConvexBicombing) (A B : ConvexClosedBoundeds σ) :
    TauCeti.IsGeodesicSegment
      (fun t ↦ hyperspaceBicombing hcons hconv A B (Set.projIcc 0 1 zero_le_one t)) A B :=
  (hyperspaceBicombing hcons hconv).isGeodesicSegment A B

private lemma infDist_bicombingJoin_le {σ : GeodesicBicombing X} (hcon : σ.IsConical)
    (A B C D : ConvexClosedBoundeds σ) (t : unitInterval)
    {u : X} (hu : u ∈ bicombingJoin σ A B t) :
    Metric.infDist u (bicombingJoin σ C D t) ≤
      (1 - (t : ℝ)) * dist A C + (t : ℝ) * dist B D := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_bicombingJoin_iff.1 hu
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨c, hc, hac⟩ := A.exists_dist_lt_of_dist_lt ha (lt_add_of_pos_right (dist A C) hε)
  obtain ⟨d, hd, hbd⟩ := B.exists_dist_lt_of_dist_lt hb (lt_add_of_pos_right (dist B D) hε)
  calc
    Metric.infDist (σ a b t) (bicombingJoin σ C D t)
      ≤ dist (σ a b t) (σ c d t) := Metric.infDist_le_dist_of_mem (apply_mem_bicombingJoin hc hd t)
    _ ≤ (1 - (t : ℝ)) * dist a c + (t : ℝ) * dist b d :=
        GeodesicBicombing.isConical_iff.1 hcon a b c d t
    _ ≤ (1 - (t : ℝ)) * (dist A C + ε) + (t : ℝ) * (dist B D + ε) := by
        gcongr
        · exact unitInterval.one_sub_nonneg t
        · exact t.2.1
    _ = (1 - (t : ℝ)) * dist A C + (t : ℝ) * dist B D + ε := by ring

/-- Hausdorff conicality inequality for pairwise geodesic joins before taking closed convex
hulls. -/
theorem hausdorffDist_bicombingJoin_le {σ : GeodesicBicombing X} (hcon : σ.IsConical)
    (A B C D : ConvexClosedBoundeds σ) (t : unitInterval) :
    Metric.hausdorffDist (bicombingJoin σ A B t) (bicombingJoin σ C D t) ≤
      (1 - (t : ℝ)) * dist A C + (t : ℝ) * dist B D := by
  have hUne : (bicombingJoin σ A B t).Nonempty :=
    Nonempty.bicombingJoin A.nonempty B.nonempty σ t
  have hVne : (bicombingJoin σ C D t).Nonempty :=
    Nonempty.bicombingJoin C.nonempty D.nonempty σ t
  have hUbdd : Bornology.IsBounded (bicombingJoin σ A B t) :=
    hcon.isBounded_bicombingJoin A.isBounded B.isBounded t
  have hVbdd : Bornology.IsBounded (bicombingJoin σ C D t) :=
    hcon.isBounded_bicombingJoin C.isBounded D.isBounded t
  rw [hausdorffDist_eq_max_sSup_infDist hUne hVne hUbdd hVbdd]
  refine max_le ?_ ?_
  · rw [csSup_le_iff
      ⟨(1 - (t : ℝ)) * dist A C + (t : ℝ) * dist B D, by
        rintro _ ⟨u, hu, rfl⟩
        exact infDist_bicombingJoin_le hcon A B C D t hu⟩
      (hUne.image _)]
    rintro _ ⟨u, hu, rfl⟩
    exact infDist_bicombingJoin_le hcon A B C D t hu
  · rw [dist_comm A C, dist_comm B D]
    rw [csSup_le_iff
      ⟨(1 - (t : ℝ)) * dist C A + (t : ℝ) * dist D B, by
        rintro _ ⟨v, hv, rfl⟩
        exact infDist_bicombingJoin_le hcon C D A B t hv⟩
      (hVne.image _)]
    rintro _ ⟨v, hv, rfl⟩
    exact infDist_bicombingJoin_le hcon C D A B t hv

/-- If $X$ admits a consistent convex geodesic bicombing $\sigma$, then `hyperspaceBicombing` is a
conical geodesic bicombing on $CB(X)$. -/
theorem isConical_hyperspaceBicombing {σ : GeodesicBicombing X} (hcons : σ.IsConsistent)
    (hconv : σ.IsConvexBicombing) :
    (hyperspaceBicombing hcons hconv).IsConical := by
  have hcon : σ.IsConical := hconv.isConical
  rw [GeodesicBicombing.isConical_iff]
  intro A B C D t
  rw [ConvexClosedBoundeds.dist_eq, coe_hyperspaceBicombing, coe_hyperspaceBicombing]
  exact (hausdorffDist_closedConvexHull_le hcon
    (Nonempty.bicombingJoin A.nonempty B.nonempty σ t)
    (Nonempty.bicombingJoin C.nonempty D.nonempty σ t)
    (hcon.isBounded_bicombingJoin A.isBounded B.isBounded t)
    (hcon.isBounded_bicombingJoin C.isBounded D.isBounded t)).trans
      (hausdorffDist_bicombingJoin_le hcon A B C D t)

/-- On a real normed space $E$, the Minkowski bicombing `normedHyperspaceBicombing E` coincides
with the general closed-convex-hull bicombing `hyperspaceBicombing`. -/
theorem normedHyperspaceBicombing_eq_hyperspaceBicombing
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    normedHyperspaceBicombing E =
      hyperspaceBicombing (isConsistent_normedBicombing E)
        (isConvexBicombing_normedBicombing E) := by
  refine GeodesicBicombing.ext fun A B t ↦ ConvexClosedBoundeds.ext ?_
  rw [coe_hyperspaceBicombing, closedConvexHull_bicombingJoin_normedBicombing_eq,
    closure_bicombingJoin_normedBicombing_eq]

end HyperspaceBicombing

/-! ### Deformation Retraction and Contractibility of $CB(X)$ -/

section Contractibility

variable {X : Type*} [MetricSpace X]

/-- Explicit continuous homotopy $(t, A) \mapsto \Sigma(A, P, t)$ deforming the identity map on
$CB(X)$ to the constant map at any chosen basepoint $P \in CB(X)$, while keeping $P$ fixed at all
times. -/
def hyperspaceDeformationRetraction {σ : GeodesicBicombing X} (hcons : σ.IsConsistent)
    (hconv : σ.IsConvexBicombing) (P : ConvexClosedBoundeds σ) :
    ContinuousMap.Homotopy (ContinuousMap.id (ConvexClosedBoundeds σ))
      (ContinuousMap.const (ConvexClosedBoundeds σ) P) where
  toFun q := hyperspaceBicombing hcons hconv q.2 P q.1
  continuous_toFun :=
    (isConical_hyperspaceBicombing hcons hconv).continuous_uncurry.comp
      (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))
  map_zero_left A := (hyperspaceBicombing hcons hconv).apply_zero A P
  map_one_left A := (hyperspaceBicombing hcons hconv).apply_one A P

@[simp, grind =]
theorem hyperspaceDeformationRetraction_apply {σ : GeodesicBicombing X} (hcons : σ.IsConsistent)
    (hconv : σ.IsConvexBicombing) (P A : ConvexClosedBoundeds σ) (t : unitInterval) :
    hyperspaceDeformationRetraction hcons hconv P (t, A) =
      hyperspaceBicombing hcons hconv A P t := by rfl

/-- The deformation retraction `hyperspaceDeformationRetraction` fixes the basepoint $P$ at every
time $t \in [0, 1]$. -/
@[grind =]
theorem hyperspaceDeformationRetraction_apply_self {σ : GeodesicBicombing X}
    (hcons : σ.IsConsistent) (hconv : σ.IsConvexBicombing) (P : ConvexClosedBoundeds σ)
    (t : unitInterval) :
    hyperspaceDeformationRetraction hcons hconv P (t, P) = P :=
  (hyperspaceBicombing hcons hconv).apply_self P t

/-- Strong deformation retraction of $CB(X)$ onto $\{P\}$ packaged as a relative homotopy fixing
$\{P\}$ throughout $[0, 1]$. -/
def hyperspaceDeformationRetractionRel {σ : GeodesicBicombing X} (hcons : σ.IsConsistent)
    (hconv : σ.IsConvexBicombing) (P : ConvexClosedBoundeds σ) :
    ContinuousMap.HomotopyRel (ContinuousMap.id (ConvexClosedBoundeds σ))
      (ContinuousMap.const (ConvexClosedBoundeds σ) P) {P} where
  toHomotopy := hyperspaceDeformationRetraction hcons hconv P
  prop' t _ hA := by
    rw [mem_singleton_iff.1 hA]
    exact hyperspaceDeformationRetraction_apply_self hcons hconv P t

/-- If a nonempty metric space $X$ admits a consistent convex geodesic bicombing $\sigma$, then
$CB(X)$ is contractible. -/
theorem contractibleSpace_convexClosedBoundeds [Nonempty X] {σ : GeodesicBicombing X}
    (hcons : σ.IsConsistent) (hconv : σ.IsConvexBicombing) :
    ContractibleSpace (ConvexClosedBoundeds σ) :=
  (contractible_iff_id_nullhomotopic (ConvexClosedBoundeds σ)).2
    ⟨ConvexClosedBoundeds.singleton (Classical.arbitrary X),
      ⟨hyperspaceDeformationRetraction hcons hconv _⟩⟩

end Contractibility

/-! ### Concrete Non-Degenerate Intended-Domain Witness in $\mathbb{R}^2$ -/

section SanityWitness

/-- The closed Euclidean unit disk in $\mathbb{R}^2$ as an element of $CB(\mathbb{R}^2)$. -/
def euclideanUnitDisk2D :
    ConvexClosedBoundeds (normedBicombing (EuclideanSpace ℝ (Fin 2))) :=
  ⟨⟨Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Metric.isClosedBounded_closedBall zero_le_one⟩,
    (isConical_normedBicombing _).isConvexSet_closedBall 0 1⟩

@[simp]
theorem coe_euclideanUnitDisk2D :
    ((euclideanUnitDisk2D :
        ConvexClosedBoundeds (normedBicombing (EuclideanSpace ℝ (Fin 2)))) :
      Set (EuclideanSpace ℝ (Fin 2))) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by rfl

/-- The closed Euclidean disk of radius $3$ centered at the origin in $\mathbb{R}^2$ as an element
of $CB(\mathbb{R}^2)$. -/
def euclideanRadiusThreeDisk2D :
    ConvexClosedBoundeds (normedBicombing (EuclideanSpace ℝ (Fin 2))) :=
  ⟨⟨Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3,
      Metric.isClosedBounded_closedBall (by norm_num)⟩,
    (isConical_normedBicombing _).isConvexSet_closedBall 0 3⟩

@[simp]
theorem coe_euclideanRadiusThreeDisk2D :
    ((euclideanRadiusThreeDisk2D :
        ConvexClosedBoundeds (normedBicombing (EuclideanSpace ℝ (Fin 2)))) :
      Set (EuclideanSpace ℝ (Fin 2))) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by rfl

/-- Joint non-vacuity witness on $\mathbb{R}^2$: `normedBicombing (EuclideanSpace ℝ (Fin 2))`
satisfies all hypotheses of the hyperspace bicombing and contractibility theorems on distinct,
non-singleton two-dimensional disks in $CB(\mathbb{R}^2)$. -/
theorem exists_nontrivial_planar_hyperspaceBicombing :
    ∃ (σ : GeodesicBicombing (EuclideanSpace ℝ (Fin 2)))
      (hcons : σ.IsConsistent) (hconv : σ.IsConvexBicombing)
      (A B : ConvexClosedBoundeds σ),
      A ≠ B ∧ (A : Set (EuclideanSpace ℝ (Fin 2))).Nontrivial ∧
        (B : Set (EuclideanSpace ℝ (Fin 2))).Nontrivial ∧
        (hyperspaceBicombing hcons hconv).IsConical ∧
        ContractibleSpace (ConvexClosedBoundeds σ) ∧
        0 < dist (hyperspaceBicombing hcons hconv A B ⟨1 / 2, by norm_num⟩) A := by
  have he0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have he1 : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
  have hne : euclideanUnitDisk2D ≠ euclideanRadiusThreeDisk2D := by
    intro hEq
    have hmem : (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
        (euclideanRadiusThreeDisk2D : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [coe_euclideanRadiusThreeDisk2D, mem_closedBall_zero_iff, norm_smul, he0]
      norm_num
    rw [← hEq, coe_euclideanUnitDisk2D, mem_closedBall_zero_iff, norm_smul, he0] at hmem
    norm_num at hmem
  refine ⟨normedBicombing (EuclideanSpace ℝ (Fin 2)),
    isConsistent_normedBicombing _, isConvexBicombing_normedBicombing _,
    euclideanUnitDisk2D, euclideanRadiusThreeDisk2D, hne, ?_, ?_,
    isConical_hyperspaceBicombing _ _,
    contractibleSpace_convexClosedBoundeds (isConsistent_normedBicombing _)
      (isConvexBicombing_normedBicombing _), ?_⟩
  · refine ⟨0, ?_, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), ?_, ?_⟩
    · simp
    · rw [coe_euclideanUnitDisk2D, mem_closedBall_zero_iff, he0]
    · intro h0
      have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ =
          ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ := congrArg norm h0
      rw [norm_zero, he0] at hnorm
      norm_num at hnorm
  · refine ⟨0, ?_, (2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ), ?_, ?_⟩
    · rw [coe_euclideanRadiusThreeDisk2D]
      exact Metric.mem_closedBall_self (by norm_num)
    · rw [coe_euclideanRadiusThreeDisk2D, mem_closedBall_zero_iff, norm_smul, he1]
      norm_num
    · intro h0
      have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ =
          ‖(2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ := congrArg norm h0
      rw [norm_zero, norm_smul, he1] at hnorm
      norm_num at hnorm
  · have hpos : 0 < dist euclideanUnitDisk2D euclideanRadiusThreeDisk2D := dist_pos.2 hne
    rw [(hyperspaceBicombing _ _).dist_apply_left]
    change 0 < (1 / 2 : ℝ) * dist euclideanUnitDisk2D euclideanRadiusThreeDisk2D
    positivity

end SanityWitness

end Papers.arxiv_2106_12681
