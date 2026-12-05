module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yibo Ji, Alexey A. Tuzhilin,
   "Gromov-Hausdorff Distance Between Segment and Circle", arXiv:2101.05762 (v1),
   https://arxiv.org/abs/2101.05762. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05762.HyperspaceAndGH

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Nonlinearity Degree of a Metric Space

This module formalizes Section 4, Part 1 (*Nonlinearity degree of a metric space*, excluding the
unit-circle example depending on Section 6) of Yibo Ji and Alexey A. Tuzhilin, *"Gromov–Hausdorff
Distance Between Segment and Circle"* (`arXiv:2101.05762v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`): nonlinearity degree $c(X)$ and basic bounds
(`rk:cX`), zero-infimum normalization (`thm:LipschitzWithZero`), Gromov–Hausdorff approximation by
subsets of $\mathbb{R}$ (`thm:GHidtsToRsubs`, `cor:linearzero`), Arzelà–Ascoli compactness for
$L$-Lipschitz sequences (`lem:ArzelaAscoli`), and attainment of $c(X)$ (`prop:Min for c exists`).

## Source correspondence

In `JiTuzhilin.tex` (`arXiv:2101.05762v1`, inside
`Papers.arxiv_2101_05762`):
- Def. (377–384) & `` (386–388): `nonlinearityEDegree`, `nonlinearityDegree`,
  `nonlinearityEDegree_subtype_real_eq_zero`, `nonlinearityDegree_subtype_real_eq_zero`,
  `nonlinearityEDegree_le_ediam`, `nonlinearityEDegree_ne_top_of_boundedSpace`,
  `nonlinearityDegree_le_diam`.
- `` (390–397): `nonlinearityEDegree_eq_iInf_inf_eq_zero`,
  `nonlinearityDegree_eq_sInf_inf_eq_zero`.
- `` (401–434) & `` (447–449):
  `iInf_correspondenceEGHDist_real_le_nonlinearityEDegree_div_two`,
  `toReal_iInf_correspondenceEGHDist_real_le`, `sInf_toReal_correspondenceEGHDist_real_le`,
  `exists_closedBoundeds_correspondenceEGHDist_le`, `exists_closedBoundeds_ghDist_le`,
  `exists_isometryEquiv_closedBoundeds_real_of_nonlinearityDegree_eq_zero`.
- `` (470–472) & `` (455–483):
  `exists_subseq_tendstoUniformly_of_lipschitzWith`, `exists_lipschitzWith_eq_nonlinearityDegree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05762

open Bornology Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology
open scoped Papers.arxiv_2101_05762

/-! ### Section 4.1: Definition and Basic Bounds on the Nonlinearity Degree -/

section Basic

/-- The extended nonlinearity degree $c(X) \in [0, \infty]$ of a pseudometric space $X$, defined as
$\inf_{f \in \mathrm{Lip}_1(X)} \sup \{d(x, y) - |f(x) - f(y)| : x, y \in X\}$. -/
noncomputable def nonlinearityEDegree (X : Type*) [PseudoMetricSpace X] : ℝ≥0∞ :=
  ⨅ (f : X → ℝ) (_ : LipschitzWith 1 f),
    ⨆ (x : X) (y : X), ENNReal.ofReal (dist x y - |f x - f y|)

/-- Definitional unfolding of `Papers.arxiv_2101_05762.nonlinearityEDegree`. -/
theorem nonlinearityEDegree_def (X : Type*) [PseudoMetricSpace X] :
    nonlinearityEDegree X =
      ⨅ (f : X → ℝ) (_ : LipschitzWith 1 f),
        ⨆ (x : X) (y : X), ENNReal.ofReal (dist x y - |f x - f y|) := by
  rfl

/-- Any $1$-Lipschitz map $f : X \to \mathbb{R}$ gives an upper bound on
`nonlinearityEDegree X`. -/
theorem nonlinearityEDegree_le_of_lipschitzWith {X : Type*} [PseudoMetricSpace X]
    {f : X → ℝ} (hf : LipschitzWith 1 f) :
    nonlinearityEDegree X ≤ ⨆ (x : X) (y : X), ENNReal.ofReal (dist x y - |f x - f y|) := by
  rw [nonlinearityEDegree_def]; exact iInf₂_le f hf

/-- The real-valued nonlinearity degree $c(X)$ of a pseudometric space $X$. -/
noncomputable def nonlinearityDegree (X : Type*) [PseudoMetricSpace X] : ℝ :=
  (nonlinearityEDegree X).toReal

/-- Definitional unfolding of `Papers.arxiv_2101_05762.nonlinearityDegree`. -/
theorem nonlinearityDegree_def (X : Type*) [PseudoMetricSpace X] :
    nonlinearityDegree X = (nonlinearityEDegree X).toReal := by
  rfl

/-- The nonlinearity degree $c(X)$ is always nonnegative. -/
theorem nonlinearityDegree_nonneg (X : Type*) [PseudoMetricSpace X] :
    0 ≤ nonlinearityDegree X :=
  ENNReal.toReal_nonneg

/-- When `nonlinearityEDegree X` is finite, it equals `ENNReal.ofReal (nonlinearityDegree X)`. -/
theorem nonlinearityEDegree_eq_ofReal_nonlinearityDegree {X : Type*} [PseudoMetricSpace X]
    (hfin : nonlinearityEDegree X ≠ ⊤) :
    nonlinearityEDegree X = ENNReal.ofReal (nonlinearityDegree X) :=
  (ENNReal.ofReal_toReal hfin).symm

private lemma sub_abs_sub_nonneg_of_lipschitzWith {X : Type*} [PseudoMetricSpace X]
    {f : X → ℝ} (hf : LipschitzWith 1 f) (x y : X) :
    0 ≤ dist x y - |f x - f y| := by
  have hle : |f x - f y| ≤ dist x y := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul x y
  linarith

/-- Any $1$-Lipschitz map with finite extended supremum yields a real upper bound on
`nonlinearityDegree X`. -/
theorem nonlinearityDegree_le_toReal_of_lipschitzWith {X : Type*} [PseudoMetricSpace X]
    {f : X → ℝ} (hf : LipschitzWith 1 f)
    (hfin : (⨆ (x : X) (y : X), ENNReal.ofReal (dist x y - |f x - f y|)) ≠ ⊤) :
    nonlinearityDegree X ≤
      (⨆ (x : X) (y : X), ENNReal.ofReal (dist x y - |f x - f y|)).toReal :=
  ENNReal.toReal_mono hfin (nonlinearityEDegree_le_of_lipschitzWith hf)

/-- A nonnegative uniform upper bound $M$ on $d(x, y) - |f(x) - f(y)|$ for a $1$-Lipschitz map
$f : X \to \mathbb{R}$ bounds `nonlinearityDegree X` from above. -/
theorem nonlinearityDegree_le_of_lipschitzWith_of_nonneg {X : Type*} [PseudoMetricSpace X]
    {f : X → ℝ} (hf : LipschitzWith 1 f) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x y : X, dist x y - |f x - f y| ≤ M) :
    nonlinearityDegree X ≤ M := by
  have hle : (⨆ (x : X) (y : X), ENNReal.ofReal (dist x y - |f x - f y|)) ≤ ENNReal.ofReal M :=
    iSup_le fun x ↦ iSup_le fun y ↦ ENNReal.ofReal_le_ofReal (hM x y)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((nonlinearityEDegree_le_of_lipschitzWith hf).trans hle)).trans_eq (ENNReal.toReal_ofReal hM0)

/-- On a nonempty pseudometric space, any uniform upper bound $M$ on $d(x, y) - |f(x) - f(y)|$ for
a $1$-Lipschitz map $f : X \to \mathbb{R}$ bounds `nonlinearityDegree X` from above. -/
theorem nonlinearityDegree_le_of_lipschitzWith {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    {f : X → ℝ} (hf : LipschitzWith 1 f) {M : ℝ}
    (hM : ∀ x y : X, dist x y - |f x - f y| ≤ M) :
    nonlinearityDegree X ≤ M := by
  let x₀ := Classical.arbitrary X
  have hM0 : 0 ≤ M := by simpa only [dist_self, sub_self, abs_zero] using hM x₀ x₀
  exact nonlinearityDegree_le_of_lipschitzWith_of_nonneg hf hM0 hM

/-- Remark (`rk:cX`): the extended nonlinearity degree of any subset $A \subseteq \mathbb{R}$ is
zero, witnessed by the inclusion map `Subtype.val`. -/
theorem nonlinearityEDegree_subtype_real_eq_zero (A : Set ℝ) :
    nonlinearityEDegree A = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  refine (nonlinearityEDegree_le_of_lipschitzWith (LipschitzWith.subtype_val A)).trans ?_
  refine iSup_le fun x ↦ iSup_le fun y ↦ ?_
  simp [Subtype.dist_eq, Real.dist_eq]

/-- Remark (`rk:cX`): the real nonlinearity degree of any subset $A \subseteq \mathbb{R}$ is
zero. -/
theorem nonlinearityDegree_subtype_real_eq_zero (A : Set ℝ) :
    nonlinearityDegree A = 0 := by
  rw [nonlinearityDegree_def, nonlinearityEDegree_subtype_real_eq_zero, ENNReal.toReal_zero]

/-- Remark (`rk:cX`): the extended nonlinearity degree of any pseudometric space $X$ is bounded
above by $\mathrm{ediam}(X)$. -/
theorem nonlinearityEDegree_le_ediam (X : Type*) [PseudoMetricSpace X] :
    nonlinearityEDegree X ≤ Metric.ediam (Set.univ : Set X) := by
  have h0 : LipschitzWith 1 (fun _ : X ↦ (0 : ℝ)) :=
    (LipschitzWith.const (0 : ℝ)).weaken zero_le_one
  refine (nonlinearityEDegree_le_of_lipschitzWith h0).trans (iSup_le fun x ↦ iSup_le fun y ↦ ?_)
  simpa only [sub_self, abs_zero, sub_zero, ← edist_dist] using
    Metric.edist_le_ediam_of_mem (Set.mem_univ x) (Set.mem_univ y)

/-- Remark (`rk:cX`): the extended nonlinearity degree of any bounded pseudometric space is
finite. -/
theorem nonlinearityEDegree_ne_top_of_boundedSpace (X : Type*)
    [PseudoMetricSpace X] [BoundedSpace X] :
    nonlinearityEDegree X ≠ ⊤ :=
  ne_top_of_le_ne_top BoundedSpace.bounded_univ.ediam_ne_top (nonlinearityEDegree_le_ediam X)

/-- Remark (`rk:cX`): the real nonlinearity degree of any bounded pseudometric space $X$ is at
most $\mathrm{diam}(X)$. -/
theorem nonlinearityDegree_le_diam (X : Type*) [PseudoMetricSpace X] [BoundedSpace X] :
    nonlinearityDegree X ≤ Metric.diam (Set.univ : Set X) :=
  ENNReal.toReal_mono BoundedSpace.bounded_univ.ediam_ne_top (nonlinearityEDegree_le_ediam X)

end Basic

/-! ### Section 4.2: Normalization $\inf f(X) = 0$ (`thm:LipschitzWithZero`) -/

section ZeroInfimum

/-- Any $L$-Lipschitz real-valued function on a bounded pseudometric space has bounded range. -/
theorem isBounded_range_of_lipschitzWith {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    {L : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith L f) :
    Bornology.IsBounded (Set.range f) := by
  by_cases hne : (Set.univ : Set X).Nonempty
  · obtain ⟨x₀, -⟩ := hne
    refine Metric.isBounded_closedBall.subset (t := Metric.closedBall (f x₀)
      ((L : ℝ) * Metric.diam (Set.univ : Set X))) ?_
    rintro _ ⟨x, rfl⟩
    refine Metric.mem_closedBall.mpr ((hf.dist_le_mul x x₀).trans ?_)
    gcongr; exact Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ trivial trivial
  · have : IsEmpty X := ⟨fun x ↦ hne ⟨x, Set.mem_univ x⟩⟩
    rw [Set.range_eq_empty]; exact Bornology.isBounded_empty

private lemma lipschitzWith_sub_sInf {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    [Nonempty X] {L : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith L f) :
    LipschitzWith L (fun x ↦ f x - sInf (Set.range f)) ∧
      sInf (Set.range (fun x ↦ f x - sInf (Set.range f))) = 0 := by
  have hbb : BddBelow (Set.range f) := (isBounded_range_of_lipschitzWith hf).bddBelow
  let g : X → ℝ := fun x ↦ f x - sInf (Set.range f)
  have hglip : LipschitzWith L g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [g, Real.dist_eq, sub_sub_sub_cancel_right] using hf.dist_le_mul x y
  have hglb : IsGLB (Set.range g) 0 := by
    refine ⟨fun _ ⟨x, hx⟩ ↦ hx ▸ sub_nonneg.mpr (csInf_le hbb ⟨x, rfl⟩), fun b hb ↦ ?_⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt (Set.range_nonempty f)
      (lt_add_of_pos_right _ hε)
    have hbg : b ≤ g x := hb ⟨x, rfl⟩
    linarith
  exact ⟨hglip, hglb.csInf_eq (Set.range_nonempty g)⟩

/-- On a bounded pseudometric space, any $L$-Lipschitz function $f : X \to \mathbb{R}$
satisfying `sInf (Set.range f) = 0` is everywhere nonnegative. -/
theorem nonneg_of_lipschitzWith_of_sInf_eq_zero {X : Type*} [PseudoMetricSpace X]
    [BoundedSpace X] {L : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith L f)
    (hinf : sInf (Set.range f) = 0) (x : X) : 0 ≤ f x := by
  have hbb : BddBelow (Set.range f) := (isBounded_range_of_lipschitzWith hf).bddBelow
  simpa only [hinf] using csInf_le hbb ⟨x, rfl⟩

/-- On a bounded nonempty pseudometric space, any $1$-Lipschitz function $f : X \to \mathbb{R}$
satisfying `sInf (Set.range f) = 0` is bounded above by $\mathrm{diam}(X)$. -/
theorem le_diam_of_lipschitzWith_of_sInf_eq_zero {X : Type*} [PseudoMetricSpace X]
    [BoundedSpace X] [Nonempty X] {f : X → ℝ} (hf : LipschitzWith 1 f)
    (hinf : sInf (Set.range f) = 0) (x : X) : f x ≤ Metric.diam (Set.univ : Set X) := by
  have hle : ∀ y : X, f x - Metric.diam (Set.univ : Set X) ≤ f y := fun y ↦ by
    have h1 : f x - f y ≤ |f x - f y| := le_abs_self _
    have h2 : |f x - f y| ≤ dist x y := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul x y
    have h3 : dist x y ≤ Metric.diam (Set.univ : Set X) :=
      Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ trivial trivial
    linarith
  have hsInf : f x - Metric.diam (Set.univ : Set X) ≤ sInf (Set.range f) :=
    le_csInf (Set.range_nonempty f) (by rintro _ ⟨y, rfl⟩; exact hle y)
  linarith

/-- Theorem (`thm:LipschitzWithZero`), extended version: for any bounded nonempty pseudometric
space $X$, `nonlinearityEDegree X` equals the infimum over $1$-Lipschitz maps with
$\inf f(X) = 0$. -/
theorem nonlinearityEDegree_eq_iInf_inf_eq_zero (X : Type*)
    [PseudoMetricSpace X] [BoundedSpace X] [Nonempty X] :
    nonlinearityEDegree X =
      ⨅ (f : X → ℝ) (_ : LipschitzWith 1 f ∧ sInf (Set.range f) = 0),
        ⨆ (x : X) (y : X), ENNReal.ofReal (dist x y - |f x - f y|) := by
  refine le_antisymm (le_iInf₂ fun f hf ↦ nonlinearityEDegree_le_of_lipschitzWith hf.1) ?_
  rw [nonlinearityEDegree_def]
  refine le_iInf₂ fun f hf ↦ ?_
  obtain ⟨hglip, hginf⟩ := lipschitzWith_sub_sInf hf
  have heq : (⨆ (x : X) (y : X), ENNReal.ofReal (dist x y - |f x - f y|)) =
      ⨆ (x : X) (y : X), ENNReal.ofReal (dist x y - |(f x - sInf (Set.range f)) -
        (f y - sInf (Set.range f))|) := by simp only [sub_sub_sub_cancel_right]
  rw [heq]; exact iInf₂_le _ ⟨hglip, hginf⟩

private lemma iSup_ofReal_sub_abs_eq_ofReal_sSup {X : Type*} [PseudoMetricSpace X]
    [BoundedSpace X] [Nonempty X] (f : X → ℝ) :
    (⨆ (x : X) (y : X), ENNReal.ofReal (dist x y - |f x - f y|)) =
      ENNReal.ofReal (sSup (Set.range fun p : X × X ↦ dist p.1 p.2 - |f p.1 - f p.2|)) := by
  set S : Set ℝ := Set.range fun p : X × X ↦ dist p.1 p.2 - |f p.1 - f p.2|
  let x₀ := Classical.arbitrary X
  have hSbdd : BddAbove S := ⟨Metric.diam (Set.univ : Set X), by
    rintro _ ⟨p, rfl⟩
    exact (sub_le_self _ (abs_nonneg _)).trans
      (Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ trivial trivial)⟩
  set C : ℝ≥0∞ := ⨆ (x : X) (y : X), ENNReal.ofReal (dist x y - |f x - f y|)
  have hCfin : C ≠ ⊤ := ne_top_of_le_ne_top BoundedSpace.bounded_univ.ediam_ne_top
    (iSup_le fun x ↦ iSup_le fun y ↦ by
      refine (ENNReal.ofReal_le_ofReal (sub_le_self _ (abs_nonneg _))).trans ?_
      rw [← edist_dist]; exact Metric.edist_le_ediam_of_mem trivial trivial)
  refine le_antisymm
    (iSup_le fun x ↦ iSup_le fun y ↦ ENNReal.ofReal_le_ofReal (le_csSup hSbdd ⟨(x, y), rfl⟩)) ?_
  rw [← ENNReal.ofReal_toReal hCfin]
  refine ENNReal.ofReal_le_ofReal (csSup_le ⟨_, ⟨(x₀, x₀), rfl⟩⟩ ?_)
  rintro _ ⟨p, rfl⟩
  have hle : ENNReal.ofReal (dist p.1 p.2 - |f p.1 - f p.2|) ≤ ENNReal.ofReal C.toReal := by
    rw [ENNReal.ofReal_toReal hCfin]
    exact le_iSup₂ (f := fun x y ↦ ENNReal.ofReal (dist x y - |f x - f y|)) p.1 p.2
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle

/-- Theorem (`thm:LipschitzWithZero`), real version: for any bounded nonempty pseudometric space
$X$, `nonlinearityDegree X` equals the real infimum over $1$-Lipschitz maps with $\inf f(X) = 0$
of $\sup_{x, y \in X} (d(x, y) - |f(x) - f(y)|)$. -/
theorem nonlinearityDegree_eq_sInf_inf_eq_zero (X : Type*)
    [PseudoMetricSpace X] [BoundedSpace X] [Nonempty X] :
    nonlinearityDegree X =
      sInf ((fun f : {f : X → ℝ // LipschitzWith 1 f ∧ sInf (Set.range f) = 0} ↦
        sSup (Set.range fun p : X × X ↦ dist p.1 p.2 - |f.1 p.1 - f.1 p.2|)) '' Set.univ) := by
  set F := {f : X → ℝ // LipschitzWith 1 f ∧ sInf (Set.range f) = 0}
  set Φ : F → ℝ := fun f ↦ sSup (Set.range fun p : X × X ↦ dist p.1 p.2 - |f.1 p.1 - f.1 p.2|)
  have hFne : (Φ '' Set.univ).Nonempty :=
    ⟨_, ⟨⟨fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one, by simp⟩, trivial, rfl⟩⟩
  have hΦ0 : ∀ f : F, 0 ≤ Φ f := fun f ↦ by
    let x₀ := Classical.arbitrary X
    have hSbb : BddAbove (Set.range fun p : X × X ↦ dist p.1 p.2 - |f.1 p.1 - f.1 p.2|) :=
      ⟨Metric.diam (Set.univ : Set X), by
        rintro _ ⟨p, rfl⟩
        exact (sub_le_self _ (abs_nonneg _)).trans
          (Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ trivial trivial)⟩
    exact le_trans (by simp) (le_csSup hSbb ⟨(x₀, x₀), rfl⟩)
  have hFbb : BddBelow (Φ '' Set.univ) := ⟨0, by rintro _ ⟨f, _, rfl⟩; exact hΦ0 f⟩
  have hEeq : nonlinearityEDegree X = ⨅ f : F, ENNReal.ofReal (Φ f) := by
    rw [nonlinearityEDegree_eq_iInf_inf_eq_zero]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun f ↦ ?_
      rw [← iSup_ofReal_sub_abs_eq_ofReal_sSup f.1]; exact iInf₂_le f.1 f.2
    · refine le_iInf₂ fun f hf ↦ ?_
      rw [iSup_ofReal_sub_abs_eq_ofReal_sSup f]
      exact iInf_le (fun g : F ↦ ENNReal.ofReal (Φ g)) ⟨f, hf⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hFne ?_
    rintro _ ⟨f, _, rfl⟩
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hEeq ▸ iInf_le (fun g : F ↦ ENNReal.ofReal (Φ g)) f)
    rwa [ENNReal.toReal_ofReal (hΦ0 f), ← nonlinearityDegree_def] at hle
  · have hS0 : 0 ≤ sInf (Φ '' Set.univ) :=
      le_csInf hFne (by rintro _ ⟨f, _, rfl⟩; exact hΦ0 f)
    have hleE : ENNReal.ofReal (sInf (Φ '' Set.univ)) ≤ nonlinearityEDegree X :=
      hEeq ▸ le_iInf fun f ↦ ENNReal.ofReal_le_ofReal (csInf_le hFbb ⟨f, trivial, rfl⟩)
    simpa only [nonlinearityDegree_def, ENNReal.toReal_ofReal hS0] using
      ENNReal.toReal_mono (nonlinearityEDegree_ne_top_of_boundedSpace X) hleE

private lemma exists_lipschitzWith_sInf_zero_lt {X : Type*}
    [PseudoMetricSpace X] [BoundedSpace X] [Nonempty X] (n : ℕ) :
    ∃ f : X → ℝ, (LipschitzWith 1 f ∧ sInf (Set.range f) = 0) ∧
      (⨆ (x : X) (y : X), ENNReal.ofReal (dist x y - |f x - f y|)) <
        nonlinearityEDegree X + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  have hn_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hlt : (⨅ (f : X → ℝ) (_ : LipschitzWith 1 f ∧ sInf (Set.range f) = 0),
      ⨆ (x : X) (y : X), ENNReal.ofReal (dist x y - |f x - f y|)) <
      nonlinearityEDegree X + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    rw [← nonlinearityEDegree_eq_iInf_inf_eq_zero]
    exact ENNReal.lt_add_right (nonlinearityEDegree_ne_top_of_boundedSpace X) hn_pos.ne'
  rw [iInf_lt_iff] at hlt; rcases hlt with ⟨f, hf⟩; rw [iInf_lt_iff] at hf; exact ⟨f, hf.1, hf.2⟩

end ZeroInfimum

/-! ### Section 4.3: Distance to Subsets of $\mathbb{R}$ (`thm:GHidtsToRsubs`, `cor:linearzero`) -/

section SubsetsOfReal

/-- The graph correspondence between $X$ and `Set.range f` bounds `correspondenceEGHDist` by
half the supremum of $d(x, y) - |f(x) - f(y)|$ whenever $f : X \to \mathbb{R}$ is
$1$-Lipschitz. -/
theorem correspondenceEGHDist_range_le_of_lipschitzWith {X : Type*} [PseudoMetricSpace X]
    {f : X → ℝ} (hf : LipschitzWith 1 f) :
    Metric.correspondenceEGHDist X (Set.range f) ≤
      (⨆ (x : X) (y : X), ENNReal.ofReal (dist x y - |f x - f y|)) / 2 := by
  let R : Set (X × Set.range f) := {p | (p.2 : ℝ) = f p.1}
  have hR : Metric.IsCorrespondence R :=
    Metric.isCorrespondence_iff.mpr
      ⟨fun x ↦ ⟨⟨f x, x, rfl⟩, rfl⟩, fun y ↦ let ⟨x, hx⟩ := y.2; ⟨x, hx.symm⟩⟩
  have hdis : Metric.edistortion R ≤
      ⨆ (x : X) (y : X), ENNReal.ofReal (dist x y - |f x - f y|) := by
    refine Metric.edistortion_le_iff.mpr fun p hp q hq ↦ ?_
    change (p.2 : ℝ) = f p.1 at hp; change (q.2 : ℝ) = f q.1 at hq
    have hsub := sub_abs_sub_nonneg_of_lipschitzWith hf p.1 q.1
    have hdist2 : dist p.2 q.2 = |f p.1 - f q.1| := by rw [Subtype.dist_eq, Real.dist_eq, hp, hq]
    rw [edist_dist, Real.dist_eq, hdist2, abs_of_nonneg hsub]
    exact le_iSup₂ (f := fun x y ↦ ENNReal.ofReal (dist x y - |f x - f y|)) p.1 q.1
  rw [Metric.correspondenceEGHDist_def]
  exact ENNReal.div_le_div_right ((iInf₂_le R hR).trans hdis) 2

/-- Theorem (`thm:GHidtsToRsubs`), Part 1: for every nonempty pseudometric space $X$, the
infimum of `Metric.correspondenceEGHDist X Z` over nonempty subsets $Z \subseteq \mathbb{R}$ is
at most `nonlinearityEDegree X / 2`. -/
theorem iInf_correspondenceEGHDist_real_le_nonlinearityEDegree_div_two (X : Type*)
    [PseudoMetricSpace X] [Nonempty X] :
    (⨅ (Z : Set ℝ) (_ : Z.Nonempty), Metric.correspondenceEGHDist X Z) ≤
      nonlinearityEDegree X / 2 := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
    nonlinearityEDegree_def]
  refine le_iInf₂ fun f hf ↦ ?_
  rw [← ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
  exact (iInf₂_le (Set.range f) (Set.range_nonempty f)).trans
    (correspondenceEGHDist_range_le_of_lipschitzWith hf)

/-- Real-valued infimum form of `thm:GHidtsToRsubs` when `nonlinearityEDegree X` is finite. -/
theorem toReal_iInf_correspondenceEGHDist_real_le {X : Type*}
    [PseudoMetricSpace X] [Nonempty X] (hfin : nonlinearityEDegree X ≠ ⊤) :
    (⨅ (Z : Set ℝ) (_ : Z.Nonempty), Metric.correspondenceEGHDist X Z).toReal ≤
      nonlinearityDegree X / 2 := by
  have hdiv : nonlinearityEDegree X / 2 ≠ ⊤ := ENNReal.div_ne_top hfin two_ne_zero
  calc
    (⨅ (Z : Set ℝ) (_ : Z.Nonempty), Metric.correspondenceEGHDist X Z).toReal
      ≤ (nonlinearityEDegree X / 2).toReal :=
        ENNReal.toReal_mono hdiv (iInf_correspondenceEGHDist_real_le_nonlinearityEDegree_div_two X)
    _ = nonlinearityDegree X / 2 := by
        rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, nonlinearityDegree_def]

/-- Real-valued infimum over nonempty bounded subsets $Z \subseteq \mathbb{R}$ in
`thm:GHidtsToRsubs` for bounded nonempty pseudometric spaces. -/
theorem sInf_toReal_correspondenceEGHDist_real_le (X : Type*)
    [PseudoMetricSpace X] [BoundedSpace X] [Nonempty X] :
    sInf ((fun Z : {Z : Set ℝ // Z.Nonempty ∧ Bornology.IsBounded Z} ↦
      (Metric.correspondenceEGHDist X Z).toReal) '' Set.univ) ≤
      nonlinearityDegree X / 2 := by
  set S : Set ℝ := (fun Z : {Z : Set ℝ // Z.Nonempty ∧ Bornology.IsBounded Z} ↦
    (Metric.correspondenceEGHDist X Z).toReal) '' Set.univ
  have hSbb : BddBelow S := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by linarith : 0 < ε)
  obtain ⟨f, hf_prop, hf_lt⟩ := exists_lipschitzWith_sInf_zero_lt (X := X) N
  let Z : {Z : Set ℝ // Z.Nonempty ∧ Bornology.IsBounded Z} :=
    ⟨Set.range f, Set.range_nonempty f, isBounded_range_of_lipschitzWith hf_prop.1⟩
  have hle_e : Metric.correspondenceEGHDist X Z ≤
      (nonlinearityEDegree X + ENNReal.ofReal (1 / ((N : ℝ) + 1))) / 2 :=
    (correspondenceEGHDist_range_le_of_lipschitzWith hf_prop.1).trans
      (ENNReal.div_le_div_right hf_lt.le 2)
  have hfin : (nonlinearityEDegree X + ENNReal.ofReal (1 / ((N : ℝ) + 1))) / 2 ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.add_ne_top.mpr
      ⟨nonlinearityEDegree_ne_top_of_boundedSpace X, ENNReal.ofReal_ne_top⟩) two_ne_zero
  have hm := ENNReal.toReal_mono hfin hle_e
  rw [ENNReal.toReal_div, ENNReal.toReal_add (nonlinearityEDegree_ne_top_of_boundedSpace X)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat,
    ← nonlinearityDegree_def] at hm
  have hSZ : sInf S ≤ (Metric.correspondenceEGHDist X Z).toReal := csInf_le hSbb ⟨Z, trivial, rfl⟩
  linarith

/-- Theorem (`thm:GHidtsToRsubs`), Part 2 (extended form): for any bounded nonempty metric space
$X$, there exists $Z \in \mathcal{H}(\mathbb{R})$ such that
`Metric.correspondenceEGHDist X Z ≤ nonlinearityEDegree X / 2`. -/
theorem exists_closedBoundeds_correspondenceEGHDist_le_ediv (X : Type*)
    [MetricSpace X] [BoundedSpace X] [Nonempty X] :
    ∃ Z : Metric.ClosedBoundeds ℝ,
      Metric.correspondenceEGHDist X Z ≤ nonlinearityEDegree X / 2 := by
  let I : Set ℝ := Set.Icc 0 (Metric.diam (Set.univ : Set X))
  have hI_compact : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  choose f hf_prop hf_lt using fun k : ℕ ↦ exists_lipschitzWith_sInf_zero_lt (X := X) k
  let g : ℕ → X → I := fun k x ↦ ⟨f k x,
    nonneg_of_lipschitzWith_of_sInf_eq_zero (hf_prop k).1 (hf_prop k).2 x,
    le_diam_of_lipschitzWith_of_sInf_eq_zero (hf_prop k).1 (hf_prop k).2 x⟩
  let K : ℕ → Metric.ClosedBoundeds I := fun k ↦
    ⟨closure (Set.range (g k)),
      ⟨(Set.range_nonempty (g k)).closure, isClosed_closure,
        Metric.isBounded_of_compactSpace⟩⟩
  obtain ⟨K_lim, -, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.isSeqCompact (fun k ↦ Set.mem_univ (K k))
  let Z₀ : Set ℝ := ((↑) : I → ℝ) '' (K_lim : Set I)
  have hZ₀_compact : IsCompact Z₀ := K_lim.isClosed.isCompact.image continuous_subtype_val
  let Z : Metric.ClosedBoundeds ℝ :=
    ⟨Z₀, ⟨K_lim.nonempty.image _, hZ₀_compact.isClosed, hZ₀_compact.isBounded⟩⟩
  refine ⟨Z, ?_⟩
  let e : (K_lim : Set I) ≃ᵢ Z :=
    { toEquiv := Equiv.Set.image ((↑) : I → ℝ) (K_lim : Set I) Subtype.val_injective
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  have h_KZ : Metric.correspondenceEGHDist (K_lim : Set I) Z = 0 := by
    rw [← correspondenceEGHDist_congr_right_of_isometryEquiv e, Metric.correspondenceEGHDist_self]
  have h_bound : ∀ i : ℕ, Metric.correspondenceEGHDist X Z ≤
      (nonlinearityEDegree X + ENNReal.ofReal (1 / ((φ i : ℝ) + 1))) / 2 +
        edist (K (φ i)) K_lim := fun i ↦ by
    let e_fg : Set.range (g (φ i)) ≃ᵢ Set.range (f (φ i)) :=
      { toFun := fun y ↦ ⟨y.1.1, let ⟨x, hx⟩ := y.2; ⟨x, congrArg Subtype.val hx⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, let ⟨x, hx⟩ := y.2; hx ▸ (g (φ i) x).2⟩,
          let ⟨x, hx⟩ := y.2; ⟨x, Subtype.ext hx⟩⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
    have h_X_rg : Metric.correspondenceEGHDist X (Set.range (g (φ i))) ≤
        (nonlinearityEDegree X + ENNReal.ofReal (1 / ((φ i : ℝ) + 1))) / 2 := by
      rw [correspondenceEGHDist_congr_right_of_isometryEquiv e_fg]
      exact (correspondenceEGHDist_range_le_of_lipschitzWith (hf_prop (φ i)).1).trans
        (ENNReal.div_le_div_right (hf_lt (φ i)).le 2)
    have h_rg_K : Metric.correspondenceEGHDist (Set.range (g (φ i))) (K (φ i) : Set I) = 0 :=
      correspondenceEGHDist_subtype_closure (Set.range_nonempty (g (φ i)))
    have h_K_Klim : Metric.correspondenceEGHDist (K (φ i) : Set I) (K_lim : Set I) ≤
        edist (K (φ i)) K_lim := by
      rw [Metric.ClosedBoundeds.edist_eq]
      exact correspondenceEGHDist_subtype_le_hausdorffEDist (K (φ i)).nonempty K_lim.nonempty
    calc
      Metric.correspondenceEGHDist X Z
        ≤ Metric.correspondenceEGHDist X (Set.range (g (φ i))) +
            Metric.correspondenceEGHDist (Set.range (g (φ i))) Z :=
          Metric.correspondenceEGHDist_triangle _ _ _
      _ ≤ Metric.correspondenceEGHDist X (Set.range (g (φ i))) +
            (Metric.correspondenceEGHDist (Set.range (g (φ i))) (K (φ i) : Set I) +
              (Metric.correspondenceEGHDist (K (φ i) : Set I) (K_lim : Set I) +
                Metric.correspondenceEGHDist (K_lim : Set I) Z)) := by
          gcongr
          exact (Metric.correspondenceEGHDist_triangle _ _ _).trans (by
            gcongr; exact Metric.correspondenceEGHDist_triangle _ _ _)
      _ ≤ (nonlinearityEDegree X + ENNReal.ofReal (1 / ((φ i : ℝ) + 1))) / 2 +
            edist (K (φ i)) K_lim := by
          rw [h_rg_K, h_KZ, zero_add, add_zero]; exact add_le_add h_X_rg h_K_Klim
  have h_inv_tend :
      Tendsto (fun i : ℕ ↦ ENNReal.ofReal (1 / ((φ i : ℝ) + 1))) atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
  have h_edist_tend : Tendsto (fun i : ℕ ↦ edist (K (φ i)) K_lim) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, edist_self] using
      ((continuous_edist.comp (continuous_id.prodMk (continuous_const (y := K_lim)))).tendsto
        K_lim).comp hφ_tend
  have h_div : Tendsto
      (fun i : ℕ ↦ (nonlinearityEDegree X + ENNReal.ofReal (1 / ((φ i : ℝ) + 1))) / 2)
      atTop (𝓝 (nonlinearityEDegree X / 2)) := by
    simpa only [add_zero, ENNReal.div_eq_inv_mul] using
      ENNReal.Tendsto.const_mul (tendsto_const_nhds.add h_inv_tend)
        (Or.inr (ENNReal.inv_ne_top.mpr two_ne_zero))
  exact ge_of_tendsto (by simpa only [add_zero] using h_div.add h_edist_tend)
    (Eventually.of_forall h_bound)

/-- Theorem (`thm:GHidtsToRsubs`), Part 2: for any bounded nonempty metric space $X$, there
exists $Z \in \mathcal{H}(\mathbb{R})$ such that
`(Metric.correspondenceEGHDist X Z).toReal ≤ nonlinearityDegree X / 2`. -/
theorem exists_closedBoundeds_correspondenceEGHDist_le (X : Type*)
    [MetricSpace X] [BoundedSpace X] [Nonempty X] :
    ∃ Z : Metric.ClosedBoundeds ℝ,
      (Metric.correspondenceEGHDist X Z).toReal ≤ nonlinearityDegree X / 2 := by
  obtain ⟨Z, hZ⟩ := exists_closedBoundeds_correspondenceEGHDist_le_ediv X
  have hfin : nonlinearityEDegree X / 2 ≠ ⊤ :=
    ENNReal.div_ne_top (nonlinearityEDegree_ne_top_of_boundedSpace X) two_ne_zero
  refine ⟨Z, (ENNReal.toReal_mono hfin hZ).trans_eq ?_⟩
  rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, nonlinearityDegree_def]

/-- Compact form of Theorem (`thm:GHidtsToRsubs`), Part 2: for any nonempty compact metric space
$X$, there exists $Z \in \mathcal{H}(\mathbb{R})$ with $d_{\mathrm{GH}}(X, Z) \le c(X) / 2$. -/
theorem exists_closedBoundeds_ghDist_le (X : Type*)
    [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ∃ Z : Metric.ClosedBoundeds ℝ, GromovHausdorff.ghDist X Z ≤ nonlinearityDegree X / 2 := by
  let _ : BoundedSpace X := ⟨isCompact_univ.isBounded⟩
  obtain ⟨Z, hZ⟩ := exists_closedBoundeds_correspondenceEGHDist_le X
  exact ⟨Z, by rwa [GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist]⟩

/-- Corollary (`cor:linearzero`): every nonempty compact metric space $X$ with $c(X) = 0$ is
isometric to a nonempty compact subset $Z \in \mathcal{H}(\mathbb{R})$. -/
theorem exists_isometryEquiv_closedBoundeds_real_of_nonlinearityDegree_eq_zero (X : Type*)
    [MetricSpace X] [CompactSpace X] [Nonempty X] (hc : nonlinearityDegree X = 0) :
    ∃ Z : Metric.ClosedBoundeds ℝ, Nonempty (X ≃ᵢ Z) := by
  obtain ⟨Z, hZ⟩ := exists_closedBoundeds_ghDist_le X
  rw [hc, zero_div] at hZ
  have h0 : dist (GromovHausdorff.toGHSpace X) (GromovHausdorff.toGHSpace Z) = 0 :=
    le_antisymm hZ dist_nonneg
  rw [dist_eq_zero, GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv] at h0
  exact ⟨Z, h0⟩

end SubsetsOfReal

/-! ### Section 4.4: Arzelà–Ascoli and Attainment (`lem:ArzelaAscoli`, `prop:Min for c exists`) -/

section Attainment

/-- Lemma (`lem:ArzelaAscoli`): every uniformly bounded sequence of $L$-Lipschitz functions on a
compact metric space has a subsequence converging uniformly to an $L$-Lipschitz function. -/
theorem exists_subseq_tendstoUniformly_of_lipschitzWith {X : Type*}
    [MetricSpace X] [CompactSpace X] {L : ℝ≥0} {f : ℕ → X → ℝ}
    (hlip : ∀ n, LipschitzWith L (f n)) {M : ℝ} (hbdd : ∀ n x, |f n x| ≤ M) :
    ∃ g : X → ℝ, LipschitzWith L g ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun n ↦ f (φ n)) g Filter.atTop := by
  let fn : ℕ → BoundedContinuousFunction X ℝ := fun n ↦
    BoundedContinuousFunction.mkOfCompact ⟨f n, (hlip n).continuous⟩
  let A : Set (BoundedContinuousFunction X ℝ) := Set.range fn
  have h_eq : Equicontinuous ((↑) : A → X → ℝ) := by
    refine UniformEquicontinuous.equicontinuous (Metric.uniformEquicontinuous_iff.mpr fun ε hε ↦ ?_)
    refine ⟨ε / ((L : ℝ) + 1), div_pos hε (by positivity), fun x y hxy ⟨_, n, rfl⟩ ↦ ?_⟩
    change dist (f n x) (f n y) < ε
    have h1 : dist (f n x) (f n y) ≤ (L : ℝ) * dist x y := (hlip n).dist_le_mul x y
    have h2 : (L : ℝ) * dist x y ≤ (L : ℝ) * (ε / ((L : ℝ) + 1)) := by gcongr
    have h3 : (L : ℝ) * (ε / ((L : ℝ) + 1)) < ε := by
      have hpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hpos]; nlinarith [NNReal.coe_nonneg L]
    linarith
  have h_in_s : ∀ (h : BoundedContinuousFunction X ℝ) (x : X),
      h ∈ A → h x ∈ Set.Icc (-M) M := by
    rintro _ x ⟨n, rfl⟩; exact abs_le.mp (hbdd n x)
  have h_comp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc (-M) M) isCompact_Icc A h_in_s h_eq
  obtain ⟨g_bcf, -, φ, hφ_mono, hφ_tend⟩ :=
    h_comp.isSeqCompact (fun n ↦ subset_closure ⟨n, rfl⟩)
  have h_unif : TendstoUniformly (fun n ↦ f (φ n)) g_bcf atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_tend ε hε
    refine eventually_atTop.mpr ⟨N, fun n hn x ↦ ?_⟩
    have hle : dist (g_bcf x) (f (φ n) x) ≤ dist (fn (φ n)) g_bcf := by
      rw [dist_comm]
      simpa only [fn, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] using
        BoundedContinuousFunction.dist_coe_le_dist (f := fn (φ n)) (g := g_bcf) x
    exact hle.trans_lt (hN n hn)
  have h_glip : LipschitzWith L (g_bcf : X → ℝ) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ le_of_tendsto
      ((h_unif.tendsto_at x).dist (h_unif.tendsto_at y))
      (Eventually.of_forall fun n ↦ (hlip (φ n)).dist_le_mul x y)
  exact ⟨g_bcf, h_glip, φ, hφ_mono, h_unif⟩

/-- Proposition (`prop:Min for c exists`): on every nonempty compact metric space $X$, there
exists a $1$-Lipschitz function $f : X \to \mathbb{R}$ attaining `nonlinearityEDegree X` and
`nonlinearityDegree X`. -/
theorem exists_lipschitzWith_eq_nonlinearityDegree (X : Type*)
    [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ∃ f : X → ℝ, LipschitzWith 1 f ∧
      (⨆ (x : X) (y : X), ENNReal.ofReal (dist x y - |f x - f y|)) = nonlinearityEDegree X ∧
      sSup (Set.range fun p : X × X ↦ dist p.1 p.2 - |f p.1 - f p.2|) =
        nonlinearityDegree X := by
  let _ : BoundedSpace X := ⟨isCompact_univ.isBounded⟩
  choose f hf_prop hf_lt using fun n : ℕ ↦ exists_lipschitzWith_sInf_zero_lt (X := X) n
  have hbdd : ∀ n x, |f n x| ≤ Metric.diam (Set.univ : Set X) := fun n x ↦
    abs_le.mpr
      ⟨by linarith [nonneg_of_lipschitzWith_of_sInf_eq_zero (hf_prop n).1 (hf_prop n).2 x,
          Metric.diam_nonneg (s := (Set.univ : Set X))],
        le_diam_of_lipschitzWith_of_sInf_eq_zero (hf_prop n).1 (hf_prop n).2 x⟩
  obtain ⟨g, hg_lip, φ, hφ_mono, h_unif⟩ :=
    exists_subseq_tendstoUniformly_of_lipschitzWith (fun n ↦ (hf_prop n).1) hbdd
  have h_real_bound : ∀ n : ℕ, ∀ x y : X,
      dist x y - |f n x - f n y| ≤ nonlinearityDegree X + 1 / ((n : ℝ) + 1) := fun n x y ↦ by
    have h1 : ENNReal.ofReal (dist x y - |f n x - f n y|) ≤
        nonlinearityEDegree X + ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      (le_iSup₂ (f := fun x y ↦ ENNReal.ofReal (dist x y - |f n x - f n y|)) x y).trans
        (hf_lt n).le
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨nonlinearityEDegree_ne_top_of_boundedSpace X, ENNReal.ofReal_ne_top⟩) h1
    rwa [ENNReal.toReal_ofReal (sub_abs_sub_nonneg_of_lipschitzWith (hf_prop n).1 x y),
      ENNReal.toReal_add (nonlinearityEDegree_ne_top_of_boundedSpace X) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity), ← nonlinearityDegree_def] at h2
  have h_g_bound : ∀ x y : X, dist x y - |g x - g y| ≤ nonlinearityDegree X := fun x y ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp h_unif) (ε / 3)
      (by linarith))
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (by linarith : 0 < ε / 3)
    let N := max N₁ N₂
    have hx : |g x - f (φ N) x| < ε / 3 := by
      simpa only [Real.dist_eq] using hN₁ N (le_max_left _ _) x
    have hy : |g y - f (φ N) y| < ε / 3 := by
      simpa only [Real.dist_eq] using hN₁ N (le_max_left _ _) y
    have hφN : (N₂ : ℝ) ≤ φ N := Nat.cast_le.mpr ((le_max_right N₁ N₂).trans (hφ_mono.id_le N))
    have h_inv : 1 / ((φ N : ℝ) + 1) < ε / 3 := lt_of_le_of_lt (by gcongr) hN₂
    have h12 : |-(g x - f (φ N) x) + (g x - g y)| ≤ |g x - f (φ N) x| + |g x - g y| := by
      simpa only [abs_neg] using abs_add_le (-(g x - f (φ N) x)) (g x - g y)
    have h_tri : |f (φ N) x - f (φ N) y| ≤
        |g x - f (φ N) x| + |g x - g y| + |g y - f (φ N) y| := by
      rw [show f (φ N) x - f (φ N) y =
          -(g x - f (φ N) x) + (g x - g y) + (g y - f (φ N) y) by ring]
      linarith [abs_add_le (-(g x - f (φ N) x) + (g x - g y)) (g y - f (φ N) y)]
    linarith [h_real_bound (φ N) x y]
  refine ⟨g, hg_lip, ?_, ?_⟩
  · refine le_antisymm ?_ (nonlinearityEDegree_le_of_lipschitzWith hg_lip)
    rw [nonlinearityEDegree_eq_ofReal_nonlinearityDegree
      (nonlinearityEDegree_ne_top_of_boundedSpace X)]
    exact iSup_le fun x ↦ iSup_le fun y ↦ ENNReal.ofReal_le_ofReal (h_g_bound x y)
  · set S : Set ℝ := Set.range fun p : X × X ↦ dist p.1 p.2 - |g p.1 - g p.2|
    let x₀ := Classical.arbitrary X
    have hSne : S.Nonempty := ⟨_, ⟨(x₀, x₀), rfl⟩⟩
    have hSbb : BddAbove S := ⟨nonlinearityDegree X, by rintro _ ⟨p, rfl⟩; exact h_g_bound p.1 p.2⟩
    exact le_antisymm (csSup_le hSne (by rintro _ ⟨p, rfl⟩; exact h_g_bound p.1 p.2))
      (nonlinearityDegree_le_of_lipschitzWith hg_lip (fun x y ↦ le_csSup hSbb ⟨(x, y), rfl⟩))

end Attainment

end Papers.arxiv_2101_05762
