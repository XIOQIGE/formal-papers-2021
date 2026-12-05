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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Transverse Level Sections, Flow-Box Coordinates, and Finite Flow-Box Covers

This module formalizes the flow-box geometry and finite cover construction for complete
$C^l$-Lyapunov functions of autonomous vector fields on open subsets
$U \subseteq \mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) under standard Lean axioms:

1. **Transverse level hypersurfaces, level sections, flow boxes, and flow tubes**:
   `levelHyperSurface`, `IsLevelSection`, `flowBox`, `closedFlowBox`, and `flowTube`, together
   with closure invariance on level hypersurfaces, finite unions, and positive constant rescalings.
2. **Global injectivity and $C^l$ flow-box coordinates (`flowBoxTime`, `flowBoxProj`)**:
   strict trajectory decrease off the chain-recurrent set $\mathcal{R}_X$, global injectivity of
   $(t, q) \mapsto \Phi_t(q)$ on $\mathbb{R} \times (\{\tau = s\} \setminus \mathcal{R}_X)$,
   two-sided inverse and orbit-shift identities on `flowTube`, openness of `flowTube` and $C^l$
   regularity of `(flowBoxTime, flowBoxProj)` via the one-dimensional $C^l$ implicit function
   theorem, and evaluation of `Dynamics.orbitalDeriv` in flow-box coordinates.
3. **Topological properties and nestedness of flow boxes**:
   openness of `flowBox`, compactness and gradient-region containment of `closedFlowBox`,
   `closedFlowBox U X V T = closure (flowBox U X V T)` for $T > 0$, strict nestedness
   `closure (flowBox U X V T₁) ⊆ flowBox U X W T₂`, and forward-time slab disjointness across
   strictly decreasing level values.
4. **Finite strictly-decreasing flow-box cover and Lyapunov rescaling (`exists_flowBox_cover`)**:
   covering any compact subset $K \subseteq U \setminus \mathcal{R}_X$ by finitely many unit-time
   flow boxes over strictly decreasing levels $s_0 > \cdots > s_{N-1}$ of a rescaled complete
   $C^l$-Lyapunov function $\tau = C \tau'$ satisfying $\dot{\tau} < -N - 3$ on the enlarged
   flow boxes of time radius $i + 2$.

## Main declarations

* `Papers.arxiv_2107_00634.levelHyperSurface`, `Papers.arxiv_2107_00634.IsLevelSection`,
  `Papers.arxiv_2107_00634.IsLevelSection.closure_subset_levelHyperSurface`
* `Papers.arxiv_2107_00634.flowBox`, `Papers.arxiv_2107_00634.closedFlowBox`,
  `Papers.arxiv_2107_00634.flowTube`
* `Papers.arxiv_2107_00634.strictAnti_comp_localFlow`,
  `Papers.arxiv_2107_00634.injOn_localFlow_levelHyperSurface`,
  `Papers.arxiv_2107_00634.flowBoxTime`, `Papers.arxiv_2107_00634.flowBoxProj`
* `Papers.arxiv_2107_00634.isOpen_flowTube`,
  `Papers.arxiv_2107_00634.contDiffOn_flowBoxTime`,
  `Papers.arxiv_2107_00634.contDiffOn_flowBoxProj`,
  `Papers.arxiv_2107_00634.orbitalDeriv_eq_of_flowBox_eventuallyEq`
* `Papers.arxiv_2107_00634.isOpen_flowBox`,
  `Papers.arxiv_2107_00634.isCompact_closedFlowBox`,
  `Papers.arxiv_2107_00634.closure_flowBox_subset_closedFlowBox`,
  `Papers.arxiv_2107_00634.closedFlowBox_eq_closure_flowBox`,
  `Papers.arxiv_2107_00634.closure_flowBox_subset_flowBox`
* `Papers.arxiv_2107_00634.exists_flowBox_cover`

## Source correspondence

* Source preprint: `arXiv:2107.00634v1`, Section 3 (``):
  * Lines 324–335 (flow-box definition and Figure 1): `levelHyperSurface`, `IsLevelSection`,
    `flowBox`, `closedFlowBox`, `flowTube`, `flowBoxTime`, `flowBoxProj`, `isOpen_flowTube`,
    `contDiffOn_flowBoxTime`, `contDiffOn_flowBoxProj`, `isOpen_flowBox`.
  * Lines 337–352 and equation `\eqref{E2}` (finite flow-box cover, nested enlargements, and
    rescaling $\tau = C\tau'$): `closure_flowBox_subset_flowBox`, `exists_flowBox_cover`,
    `exists_flowBox_cover_open`.
  * Lines 416–427 (forward-slab disjointness in the proof of Proposition 3.1):
    `disjoint_closedSlab_flowBox_of_lt`.
  * Lines 445–465 (prelude of the proof of Lemma 3.2 — diffeomorphic flow-box coordinates and
    orbital derivative straightening $\dot{g} = \partial_{e_1}(g \circ \Phi)$):
    `orbitalDeriv_eq_of_flowBox_eventuallyEq`, `orbitalDeriv_comp_flowBox_of_eqOn`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Metric Real Set TopologicalSpace
open scoped ContDiff Topology

namespace Papers.arxiv_2107_00634

/-! ### 1. Transverse level hypersurfaces, level sections, flow boxes, and flow tubes -/

section Definitions

variable {n : ℕ}

/-- The non-recurrent level hypersurface
$\{p \in U \mid \tau(p) = s\} \setminus \mathcal{R}_X$ of $\tau$ at level $s \in \mathbb{R}$. -/
def levelHyperSurface (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {p ∈ U | τ p = s} \ ODE.chainRecurrentSetOn U X

/-- Definitional expansion of `levelHyperSurface`. -/
lemma levelHyperSurface_def (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ) :
    levelHyperSurface U X τ s = {p ∈ U | τ p = s} \ ODE.chainRecurrentSetOn U X := by rfl

/-- Membership characterization for `levelHyperSurface`. -/
@[simp, grind =]
lemma mem_levelHyperSurface_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ} {p : EuclideanSpace ℝ (Fin n)} :
    p ∈ levelHyperSurface U X τ s ↔
      p ∈ U ∧ τ p = s ∧ p ∉ ODE.chainRecurrentSetOn U X := by
  simp [levelHyperSurface, and_assoc]

/-- Every level hypersurface is contained in $U \setminus \mathcal{R}_X$. -/
theorem levelHyperSurface_subset_diff {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ} :
    levelHyperSurface U X τ s ⊆ U \ ODE.chainRecurrentSetOn U X := by
  intro p hp
  rw [mem_levelHyperSurface_iff] at hp
  exact ⟨hp.1, hp.2.2⟩

/-- Every level hypersurface is contained in $U$. -/
theorem levelHyperSurface_subset {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ} :
    levelHyperSurface U X τ s ⊆ U :=
  fun _ hp ↦ (mem_levelHyperSurface_iff.mp hp).1

/-- Invariance of `levelHyperSurface` under nonzero constant rescaling of $\tau$ and $s$. -/
theorem levelHyperSurface_const_mul {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ} (hC : C ≠ 0) (s : ℝ) :
    levelHyperSurface U X (fun x ↦ C * τ x) (C * s) = levelHyperSurface U X τ s := by
  ext p
  simp [mul_right_inj' hC]

/-- A precompact relatively open transverse level section
$V \subseteq \{p \in U \mid \tau(p) = s\} \setminus \mathcal{R}_X$: $V$ is relatively open in
`levelHyperSurface U X τ s` and its ambient closure $\overline{V}$ is a compact subset of
$U \setminus \mathcal{R}_X$. -/
def IsLevelSection (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ)
    (V : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  V ⊆ levelHyperSurface U X τ s ∧
    (∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ V = O ∩ levelHyperSurface U X τ s) ∧
    IsCompact (closure V) ∧
    closure V ⊆ U \ ODE.chainRecurrentSetOn U X

/-- Definitional expansion of `IsLevelSection`. -/
lemma isLevelSection_def (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ)
    (V : Set (EuclideanSpace ℝ (Fin n))) :
    IsLevelSection U X τ s V ↔
      V ⊆ levelHyperSurface U X τ s ∧
        (∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ V = O ∩ levelHyperSurface U X τ s) ∧
        IsCompact (closure V) ∧
        closure V ⊆ U \ ODE.chainRecurrentSetOn U X := Iff.rfl

/-- Characterization of `IsLevelSection`. -/
@[simp, grind =]
lemma isLevelSection_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))} :
    IsLevelSection U X τ s V ↔
      V ⊆ levelHyperSurface U X τ s ∧
        (∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ V = O ∩ levelHyperSurface U X τ s) ∧
        IsCompact (closure V) ∧
        closure V ⊆ U \ ODE.chainRecurrentSetOn U X := Iff.rfl

/-- Level-hypersurface inclusion for `IsLevelSection`. -/
lemma IsLevelSection.subset_levelHyperSurface {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsLevelSection U X τ s V) :
    V ⊆ levelHyperSurface U X τ s := hV.1

/-- Ambient open-slice witness for `IsLevelSection`. -/
lemma IsLevelSection.exists_isOpen_inter {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsLevelSection U X τ s V) :
    ∃ O : Set (EuclideanSpace ℝ (Fin n)), IsOpen O ∧ V = O ∩ levelHyperSurface U X τ s :=
  hV.2.1

/-- Compactness of $\overline{V}$ for `IsLevelSection`. -/
lemma IsLevelSection.isCompact_closure {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsLevelSection U X τ s V) :
    IsCompact (closure V) := hV.2.2.1

/-- Containment of $\overline{V}$ in $U \setminus \mathcal{R}_X$ for `IsLevelSection`. -/
lemma IsLevelSection.closure_subset_diff {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsLevelSection U X τ s V) :
    closure V ⊆ U \ ODE.chainRecurrentSetOn U X := hV.2.2.2

/-- Domain inclusion $V \subseteq U$ for `IsLevelSection`. -/
lemma IsLevelSection.subset {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsLevelSection U X τ s V) :
    V ⊆ U :=
  hV.subset_levelHyperSurface.trans levelHyperSurface_subset

/-- If $\tau$ is $C^1$ on $U$, the closure $\overline{V}$ of any level section $V$ at level $s$
still lies in `levelHyperSurface U X τ s`. -/
theorem IsLevelSection.closure_subset_levelHyperSurface {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsLevelSection U X τ s V) (hτ : ContDiffOn ℝ 1 τ U) :
    closure V ⊆ levelHyperSurface U X τ s := by
  intro x hx
  obtain ⟨hxU, hxR⟩ := hV.closure_subset_diff hx
  rw [mem_levelHyperSurface_iff]
  refine ⟨hxU, ?_, hxR⟩
  have hne : (𝓝[V] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have htend₁ : Tendsto τ (𝓝[V] x) (𝓝 (τ x)) :=
    (hτ.continuousOn x hxU).mono hV.subset
  have hconst : τ =ᶠ[𝓝[V] x] fun _ ↦ s := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (mem_levelHyperSurface_iff.mp (hV.subset_levelHyperSurface hy)).2.1
  have htend₂ : Tendsto τ (𝓝[V] x) (𝓝 s) := tendsto_const_nhds.congr' hconst.symm
  exact tendsto_nhds_unique htend₁ htend₂

/-- The empty set is a level section at every level $s \in \mathbb{R}$. -/
theorem IsLevelSection.empty (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ) :
    IsLevelSection U X τ s ∅ := by
  refine ⟨empty_subset _, ⟨∅, isOpen_empty, (empty_inter _).symm⟩, ?_, ?_⟩
  · simp
  · simp

/-- Binary union of level sections at the same level $s \in \mathbb{R}$. -/
theorem IsLevelSection.union {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ}
    {V₁ V₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hV₁ : IsLevelSection U X τ s V₁) (hV₂ : IsLevelSection U X τ s V₂) :
    IsLevelSection U X τ s (V₁ ∪ V₂) := by
  obtain ⟨O₁, hO₁, rfl⟩ := hV₁.exists_isOpen_inter
  obtain ⟨O₂, hO₂, rfl⟩ := hV₂.exists_isOpen_inter
  have hinter : O₁ ∩ levelHyperSurface U X τ s ∪ O₂ ∩ levelHyperSurface U X τ s =
      (O₁ ∪ O₂) ∩ levelHyperSurface U X τ s := by
    ext x
    simp [or_and_right]
  refine ⟨union_subset hV₁.subset_levelHyperSurface hV₂.subset_levelHyperSurface,
    ⟨O₁ ∪ O₂, hO₁.union hO₂, hinter⟩, ?_, ?_⟩
  · rw [closure_union]
    exact hV₁.isCompact_closure.union hV₂.isCompact_closure
  · rw [closure_union]
    exact union_subset hV₁.closure_subset_diff hV₂.closure_subset_diff

/-- Invariance of `IsLevelSection` under nonzero constant rescaling of $\tau$ and $s$. -/
theorem isLevelSection_const_mul_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ} (hC : C ≠ 0) {s : ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))} :
    IsLevelSection U X (fun x ↦ C * τ x) (C * s) V ↔ IsLevelSection U X τ s V := by
  simp only [isLevelSection_iff, levelHyperSurface_const_mul hC s]

/-- Open-time flow box $\Phi((-T, T) \times V)$ swept out by `ODE.localFlow U X` over $(-T, T)$
from a transverse set $V$. -/
def flowBox (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ODE.localFlow U X q.1 q.2) '' (Ioo (-T) T ×ˢ V)

/-- Definitional expansion of `flowBox`. -/
lemma flowBox_def (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    flowBox U X V T =
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ODE.localFlow U X q.1 q.2) ''
        (Ioo (-T) T ×ˢ V) := by rfl

/-- Membership characterization for `flowBox`. -/
@[simp, grind =]
lemma mem_flowBox_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ flowBox U X V T ↔
      ∃ t ∈ Ioo (-T) T, ∃ q ∈ V, ODE.localFlow U X t q = x := by
  simp only [flowBox, mem_image, Prod.exists, mem_prod]
  exact ⟨fun ⟨t, q, ⟨ht, hq⟩, heq⟩ ↦ ⟨t, ht, q, hq, heq⟩,
    fun ⟨t, ht, q, hq, heq⟩ ↦ ⟨t, q, ⟨ht, hq⟩, heq⟩⟩

/-- Closed-time flow box $\Phi([-T, T] \times \overline{V})$ swept out by `ODE.localFlow U X` over
$[-T, T]$ from $\overline{V}$. -/
def closedFlowBox (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ODE.localFlow U X q.1 q.2) ''
    (Icc (-T) T ×ˢ closure V)

/-- Definitional expansion of `closedFlowBox`. -/
lemma closedFlowBox_def (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    closedFlowBox U X V T =
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ODE.localFlow U X q.1 q.2) ''
        (Icc (-T) T ×ˢ closure V) := by rfl

/-- Membership characterization for `closedFlowBox`. -/
@[simp, grind =]
lemma mem_closedFlowBox_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ closedFlowBox U X V T ↔
      ∃ t ∈ Icc (-T) T, ∃ q ∈ closure V, ODE.localFlow U X t q = x := by
  simp only [closedFlowBox, mem_image, Prod.exists, mem_prod]
  exact ⟨fun ⟨t, q, ⟨ht, hq⟩, heq⟩ ↦ ⟨t, ht, q, hq, heq⟩,
    fun ⟨t, ht, q, hq, heq⟩ ↦ ⟨t, q, ⟨ht, hq⟩, heq⟩⟩

/-- Monotonicity of `flowBox` in the section $V$ and time radius $T$. -/
theorem flowBox_mono {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V₁ V₂ : Set (EuclideanSpace ℝ (Fin n))} {T₁ T₂ : ℝ}
    (hV : V₁ ⊆ V₂) (hT : T₁ ≤ T₂) :
    flowBox U X V₁ T₁ ⊆ flowBox U X V₂ T₂ :=
  image_mono (Set.prod_mono (Ioo_subset_Ioo (neg_le_neg hT) hT) hV)

/-- Every open flow box `flowBox U X V T` is contained in `closedFlowBox U X V T`. -/
theorem flowBox_subset_closedFlowBox {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} :
    flowBox U X V T ⊆ closedFlowBox U X V T :=
  image_mono (Set.prod_mono Ioo_subset_Icc_self subset_closure)

/-- For $0 < T$, a set $V$ is contained in `flowBox U X V T` via time $0$. -/
theorem self_subset_flowBox {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T) :
    V ⊆ flowBox U X V T := by
  intro q hq
  rw [mem_flowBox_iff]
  exact ⟨0, ⟨neg_lt_zero.mpr hT, hT⟩, q, hq, ODE.localFlow_zero U X q⟩

/-- Global flow tube $\Phi(\mathbb{R} \times (\{\tau = s\} \setminus \mathcal{R}_X))$ swept out by
the non-recurrent level hypersurface at level $s \in \mathbb{R}$. -/
def flowTube (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ODE.localFlow U X q.1 q.2) ''
    (Set.univ ×ˢ levelHyperSurface U X τ s)

/-- Definitional expansion of `flowTube`. -/
lemma flowTube_def (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ) :
    flowTube U X τ s =
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ODE.localFlow U X q.1 q.2) ''
        (Set.univ ×ˢ levelHyperSurface U X τ s) := by rfl

/-- Membership characterization for `flowTube`. -/
@[simp, grind =]
lemma mem_flowTube_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ flowTube U X τ s ↔
      ∃ t : ℝ, ∃ q ∈ levelHyperSurface U X τ s, ODE.localFlow U X t q = x := by
  simp only [flowTube, mem_image, Prod.exists, mem_prod, mem_univ, true_and]

/-- Every point of `levelHyperSurface U X τ s` belongs to `flowTube U X τ s`. -/
theorem levelHyperSurface_subset_flowTube {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ} :
    levelHyperSurface U X τ s ⊆ flowTube U X τ s := by
  intro q hq
  rw [mem_flowTube_iff]
  exact ⟨0, q, hq, ODE.localFlow_zero U X q⟩

/-- Any flow box over a subset $V \subseteq \mathrm{levelHyperSurface}\ U\ X\ \tau\ s$ lies inside
`flowTube U X τ s`. -/
theorem flowBox_subset_flowTube {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : V ⊆ levelHyperSurface U X τ s) (T : ℝ) :
    flowBox U X V T ⊆ flowTube U X τ s :=
  image_mono (Set.prod_mono (subset_univ _) hV)

end Definitions

/-! ### 2. Global injectivity and $C^l$ flow-box coordinates on `flowTube` -/

section FlowBoxCoordinates

variable {n : ℕ}

/-- Time coordinate $t(x) \in \mathbb{R}$ of $x = \Phi_t(q)$ along `flowTube U X τ s`, returning
$0$ outside `flowTube U X τ s`. -/
def flowBoxTime (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if hx : x ∈ flowTube U X τ s then Classical.choose (mem_flowTube_iff.mp hx) else 0

/-- Definitional expansion of `flowBoxTime`. -/
lemma flowBoxTime_def (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    flowBoxTime U X τ s x =
      by
        classical
        exact if hx : x ∈ flowTube U X τ s then
          Classical.choose (mem_flowTube_iff.mp hx)
        else 0 := by rfl

/-- Transverse projection $q(x) \in \mathrm{levelHyperSurface}\ U\ X\ \tau\ s$ of $x = \Phi_t(q)$
along `flowTube U X τ s`, returning $x$ outside `flowTube U X τ s`. -/
def flowBoxProj (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if hx : x ∈ flowTube U X τ s then
    Classical.choose (Classical.choose_spec (mem_flowTube_iff.mp hx))
  else x

/-- Definitional expansion of `flowBoxProj`. -/
lemma flowBoxProj_def (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ : EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    flowBoxProj U X τ s x =
      by
        classical
        exact if hx : x ∈ flowTube U X τ s then
          Classical.choose (Classical.choose_spec (mem_flowTube_iff.mp hx))
        else x := by rfl

/-- Outside `flowTube U X τ s`, `flowBoxTime` evaluates to $0$. -/
theorem flowBoxTime_of_notMem {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ flowTube U X τ s) :
    flowBoxTime U X τ s x = 0 := by
  classical
  change (if h : x ∈ flowTube U X τ s then
    Classical.choose (mem_flowTube_iff.mp h) else 0) = 0
  exact dite_eq_right hx

/-- Outside `flowTube U X τ s`, `flowBoxProj` is the identity. -/
theorem flowBoxProj_of_notMem {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ flowTube U X τ s) :
    flowBoxProj U X τ s x = x := by
  classical
  change (if h : x ∈ flowTube U X τ s then
    Classical.choose (Classical.choose_spec (mem_flowTube_iff.mp h)) else x) = x
  exact dite_eq_right hx

/-- Every orbit point $\Phi_t(q)$ starting on `levelHyperSurface U X τ s` lies in
`flowTube U X τ s`. -/
theorem localFlow_mem_flowTube {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ levelHyperSurface U X τ s) (t : ℝ) :
    ODE.localFlow U X t q ∈ flowTube U X τ s :=
  mem_flowTube_iff.mpr ⟨t, q, hq, rfl⟩

/-- For $x \in \mathrm{flowTube}\ U\ X\ \tau\ s$, `flowBoxProj U X τ s x` belongs to
`levelHyperSurface U X τ s`. -/
theorem flowBoxProj_mem_levelHyperSurface {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ flowTube U X τ s) :
    flowBoxProj U X τ s x ∈ levelHyperSurface U X τ s := by
  classical
  have hspec := Classical.choose_spec (Classical.choose_spec (mem_flowTube_iff.mp hx))
  have heq : flowBoxProj U X τ s x =
      Classical.choose (Classical.choose_spec (mem_flowTube_iff.mp hx)) := by
    change (if h : x ∈ flowTube U X τ s then
      Classical.choose (Classical.choose_spec (mem_flowTube_iff.mp h)) else x) = _
    exact dite_eq_left hx
  rw [heq]
  exact hspec.1

/-- Reconstruction identity: for $x \in \mathrm{flowTube}\ U\ X\ \tau\ s$, flowing
`flowBoxProj U X τ s x` for time `flowBoxTime U X τ s x` recovers $x$. -/
theorem localFlow_flowBoxTime_flowBoxProj {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ flowTube U X τ s) :
    ODE.localFlow U X (flowBoxTime U X τ s x) (flowBoxProj U X τ s x) = x := by
  classical
  have hspec := Classical.choose_spec (Classical.choose_spec (mem_flowTube_iff.mp hx))
  have ht : flowBoxTime U X τ s x = Classical.choose (mem_flowTube_iff.mp hx) := by
    change (if h : x ∈ flowTube U X τ s then
      Classical.choose (mem_flowTube_iff.mp h) else 0) = _
    exact dite_eq_left hx
  have hq : flowBoxProj U X τ s x =
      Classical.choose (Classical.choose_spec (mem_flowTube_iff.mp hx)) := by
    change (if h : x ∈ flowTube U X τ s then
      Classical.choose (Classical.choose_spec (mem_flowTube_iff.mp h)) else x) = _
    exact dite_eq_left hx
  rw [ht, hq]
  exact hspec.2

/-- When $X$ is $C^l$ ($1 \le l$) and complete on open $U$, `flowTube U X τ s` is contained in
$U \setminus \mathcal{R}_X$. -/
theorem flowTube_subset {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X) (τ : EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ) :
    flowTube U X τ s ⊆ U \ ODE.chainRecurrentSetOn U X := by
  have hX1 : ContDiffOn ℝ 1 X U := hX.of_le (by exact_mod_cast hl)
  intro x hx
  obtain ⟨t, q, hq, rfl⟩ := mem_flowTube_iff.mp hx
  obtain ⟨hqU, -, hqR⟩ := mem_levelHyperSurface_iff.mp hq
  refine ⟨hc.localFlow_mem t hqU, fun hxR ↦ hqR ?_⟩
  exact (ODE.localFlow_mem_chainRecurrentSetOn_iff_of_isCompleteOn hU hX1 hc t hqU).mp hxR

private lemma localFlow_shift_eq_of_mem {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ flowTube U X τ s) (r : ℝ) :
    ODE.localFlow U X r x =
      ODE.localFlow U X (flowBoxTime U X τ s x + r) (flowBoxProj U X τ s x) := by
  have hX1 : ContDiffOn ℝ 1 X U := hX.of_le (by exact_mod_cast hl)
  have hqU : flowBoxProj U X τ s x ∈ U :=
    levelHyperSurface_subset (flowBoxProj_mem_levelHyperSurface hx)
  let t := flowBoxTime U X τ s x
  let q := flowBoxProj U X τ s x
  have htx : ODE.localFlow U X t q = x := localFlow_flowBoxTime_flowBoxProj hx
  change ODE.localFlow U X r x = ODE.localFlow U X (t + r) q
  rw [← htx, hc.localFlow_add hU hX1 t r hqU]

/-- Backward-flow formula for `flowBoxProj` on `flowTube U X τ s`. -/
theorem flowBoxProj_eq_localFlow_neg {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ flowTube U X τ s) :
    flowBoxProj U X τ s x = ODE.localFlow U X (-flowBoxTime U X τ s x) x := by
  rw [localFlow_shift_eq_of_mem hl hU hX hc hx (-flowBoxTime U X τ s x),
    add_neg_cancel, ODE.localFlow_zero]

/-- Flow invariance of `flowTube U X τ s` along orbits of a complete vector field $X$. -/
theorem localFlow_mem_flowTube_of_mem {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ flowTube U X τ s) (r : ℝ) :
    ODE.localFlow U X r x ∈ flowTube U X τ s := by
  rw [localFlow_shift_eq_of_mem hl hU hX hc hx r]
  exact localFlow_mem_flowTube (flowBoxProj_mem_levelHyperSurface hx) _

/-- Strict decrease of $t \mapsto \tau(\Phi_t(p))$ on $\mathbb{R}$ for every
$p \in U \setminus \mathcal{R}_X$ when $\dot{\tau}_X < 0$ on $U \setminus \mathcal{R}_X$. -/
theorem strictAnti_comp_localFlow {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ContDiffOn ℝ l τ U)
    (hneg : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ U \ ODE.chainRecurrentSetOn U X) :
    StrictAnti (fun t : ℝ ↦ τ (ODE.localFlow U X t p)) := by
  have hX1 : ContDiffOn ℝ 1 X U := hX.of_le (by exact_mod_cast hl)
  have hτ_diff : DifferentiableOn ℝ τ U :=
    (hτ.of_le (by exact_mod_cast hl)).differentiableOn one_ne_zero
  refine strictAnti_of_deriv_neg fun t ↦ ?_
  have hd := ODE.hasDerivAt_comp_localFlow hU hX1 hτ_diff
    ((ODE.isCompleteOn_iff.mp hc) p hp.1 t)
  rw [hd.deriv]
  have htU : ODE.localFlow U X t p ∈ U := hc.localFlow_mem t hp.1
  have htR : ODE.localFlow U X t p ∉ ODE.chainRecurrentSetOn U X := fun hR ↦
    hp.2 ((ODE.localFlow_mem_chainRecurrentSetOn_iff_of_isCompleteOn hU hX1 hc t hp.1).mp hR)
  exact hneg _ ⟨htU, htR⟩

/-- Global injectivity of $(t, q) \mapsto \Phi_t(q)$ on
$\mathbb{R} \times \mathrm{levelHyperSurface}\ U\ X\ \tau\ s$. -/
theorem injOn_localFlow_levelHyperSurface {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ContDiffOn ℝ l τ U)
    (hneg : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0)
    (s : ℝ) :
    InjOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ODE.localFlow U X p.1 p.2)
      (Set.univ ×ˢ levelHyperSurface U X τ s) := by
  have hX1 : ContDiffOn ℝ 1 X U := hX.of_le (by exact_mod_cast hl)
  rintro ⟨t₁, q₁⟩ ⟨-, hq₁⟩ ⟨t₂, q₂⟩ ⟨-, hq₂⟩ heq
  dsimp only at heq
  obtain ⟨hq₁U, hτq₁, -⟩ := mem_levelHyperSurface_iff.mp hq₁
  obtain ⟨hq₂U, hτq₂, hq₂R⟩ := mem_levelHyperSurface_iff.mp hq₂
  have hshift : q₁ = ODE.localFlow U X (t₂ - t₁) q₂ := by
    have happ := congrArg (ODE.localFlow U X (-t₁)) heq
    rw [hc.localFlow_add hU hX1 t₁ (-t₁) hq₁U, add_neg_cancel, ODE.localFlow_zero,
      hc.localFlow_add hU hX1 t₂ (-t₁) hq₂U, ← sub_eq_add_neg] at happ
    exact happ
  have hanti := strictAnti_comp_localFlow hl hU hX hc hτ hneg ⟨hq₂U, hq₂R⟩
  have hval : τ (ODE.localFlow U X (t₂ - t₁) q₂) = τ (ODE.localFlow U X 0 q₂) := by
    rw [← hshift, ODE.localFlow_zero, hτq₁, hτq₂]
  have hsub : t₂ - t₁ = 0 := hanti.injective hval
  have ht : t₁ = t₂ := (sub_eq_zero.mp hsub).symm
  subst ht
  rw [sub_self, ODE.localFlow_zero] at hshift
  exact Prod.ext rfl hshift

/-- Pointwise uniqueness of flow-box parameters $(t, q)$ on `levelHyperSurface U X τ s`. -/
theorem localFlow_eq_iff_of_mem_levelHyperSurface {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ContDiffOn ℝ l τ U)
    (hneg : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0)
    {s : ℝ} {t₁ t₂ : ℝ} {q₁ q₂ : EuclideanSpace ℝ (Fin n)}
    (hq₁ : q₁ ∈ levelHyperSurface U X τ s) (hq₂ : q₂ ∈ levelHyperSurface U X τ s) :
    ODE.localFlow U X t₁ q₁ = ODE.localFlow U X t₂ q₂ ↔ t₁ = t₂ ∧ q₁ = q₂ := by
  constructor
  · intro heq
    have hinj := @injOn_localFlow_levelHyperSurface n l hl U hU X hX hc τ hτ hneg s
      (t₁, q₁) ⟨trivial, hq₁⟩ (t₂, q₂) ⟨trivial, hq₂⟩ heq
    exact Prod.mk.inj hinj
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Left-inverse law for `flowBoxTime` on $\mathbb{R} \times \mathrm{levelHyperSurface}$. -/
theorem flowBoxTime_localFlow {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ContDiffOn ℝ l τ U)
    (hneg : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0)
    {s : ℝ} {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ levelHyperSurface U X τ s) (t : ℝ) :
    flowBoxTime U X τ s (ODE.localFlow U X t q) = t := by
  have hmem : ODE.localFlow U X t q ∈ flowTube U X τ s := localFlow_mem_flowTube hq t
  exact ((localFlow_eq_iff_of_mem_levelHyperSurface hl hU hX hc hτ hneg
    (flowBoxProj_mem_levelHyperSurface hmem) hq).mp
      (localFlow_flowBoxTime_flowBoxProj hmem)).1

/-- Left-inverse law for `flowBoxProj` on $\mathbb{R} \times \mathrm{levelHyperSurface}$. -/
theorem flowBoxProj_localFlow {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ContDiffOn ℝ l τ U)
    (hneg : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0)
    {s : ℝ} {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ levelHyperSurface U X τ s) (t : ℝ) :
    flowBoxProj U X τ s (ODE.localFlow U X t q) = q := by
  have hmem : ODE.localFlow U X t q ∈ flowTube U X τ s := localFlow_mem_flowTube hq t
  exact ((localFlow_eq_iff_of_mem_levelHyperSurface hl hU hX hc hτ hneg
    (flowBoxProj_mem_levelHyperSurface hmem) hq).mp
      (localFlow_flowBoxTime_flowBoxProj hmem)).2

/-- Orbit-shift law for `flowBoxTime`: flowing $x \in \mathrm{flowTube}\ U\ X\ \tau\ s$ by $r$
adds $r$ to `flowBoxTime`. -/
theorem flowBoxTime_localFlow_of_mem {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ContDiffOn ℝ l τ U)
    (hneg : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0)
    {s : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ flowTube U X τ s) (r : ℝ) :
    flowBoxTime U X τ s (ODE.localFlow U X r x) = flowBoxTime U X τ s x + r := by
  rw [localFlow_shift_eq_of_mem hl hU hX hc hx r]
  exact flowBoxTime_localFlow hl hU hX hc hτ hneg
    (flowBoxProj_mem_levelHyperSurface hx) (flowBoxTime U X τ s x + r)

/-- Orbit-invariance law for `flowBoxProj`: flowing $x \in \mathrm{flowTube}\ U\ X\ \tau\ s$ by $r$
preserves `flowBoxProj`. -/
theorem flowBoxProj_localFlow_of_mem {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ContDiffOn ℝ l τ U)
    (hneg : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0)
    {s : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ flowTube U X τ s) (r : ℝ) :
    flowBoxProj U X τ s (ODE.localFlow U X r x) = flowBoxProj U X τ s x := by
  rw [localFlow_shift_eq_of_mem hl hU hX hc hx r]
  exact flowBoxProj_localFlow hl hU hX hc hτ hneg
    (flowBoxProj_mem_levelHyperSurface hx) (flowBoxTime U X τ s x + r)

private lemma isInvertible_of_apply_one_ne_zero {L : ℝ →L[ℝ] ℝ} (hL : L 1 ≠ 0) :
    L.IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    ?_ ?_
  · ext
    simp [inv_mul_cancel₀ hL]
  · ext
    simp [inv_mul_cancel₀ hL]

/-- Local one-dimensional $C^l$ implicit-function witness for `flowBoxTime` around any point
$x_0 \in \mathrm{flowTube}\ U\ X\ \tau\ s$. -/
private theorem exists_local_contDiffAt_flowBoxTime {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ContDiffOn ℝ l τ U)
    (hneg : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0)
    {s : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ flowTube U X τ s) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffAt ℝ l ψ x₀ ∧
      ∀ᶠ x in 𝓝 x₀, x ∈ flowTube U X τ s ∧ flowBoxTime U X τ s x = ψ x := by
  have hX1 : ContDiffOn ℝ 1 X U := hX.of_le (by exact_mod_cast hl)
  have hτ_diff : DifferentiableOn ℝ τ U :=
    (hτ.of_le (by exact_mod_cast hl)).differentiableOn one_ne_zero
  have hl_ne : (l : ℕ∞ω) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hl).ne'
  have hx₀_diff : x₀ ∈ U \ ODE.chainRecurrentSetOn U X :=
    flowTube_subset hl hU hX hc τ s hx₀
  let t₀ : ℝ := flowBoxTime U X τ s x₀
  let q₀ : EuclideanSpace ℝ (Fin n) := flowBoxProj U X τ s x₀
  have hq₀ : q₀ ∈ levelHyperSurface U X τ s := flowBoxProj_mem_levelHyperSurface hx₀
  have hq₀_eq : ODE.localFlow U X (-t₀) x₀ = q₀ :=
    (flowBoxProj_eq_localFlow_neg hl hU hX hc hx₀).symm
  let swp : EuclideanSpace ℝ (Fin n) × ℝ → ℝ × EuclideanSpace ℝ (Fin n) :=
    fun p ↦ (-p.2, p.1)
  have hswp : ContDiff ℝ l swp := (contDiff_snd.neg).prodMk contDiff_fst
  let Φ : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun q ↦ ODE.localFlow U X q.1 q.2
  have hΦ_swp : ContDiffOn ℝ l (Φ ∘ swp) (U ×ˢ Set.univ) :=
    (hc.contDiffOn_localFlow hl hU hX).comp hswp.contDiffOn (fun _ hp ↦ ⟨trivial, hp.1⟩)
  let F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ τ (ODE.localFlow U X (-p.2) p.1)
  have hF_cd : ContDiffOn ℝ l F (U ×ˢ Set.univ) :=
    hτ.comp hΦ_swp (fun p hp ↦ hc.localFlow_mem (-p.2) hp.1)
  have hcdf : ContDiffAt ℝ l F (x₀, t₀) :=
    hF_cd.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hx₀_diff.1, trivial⟩)
  let L : ℝ →L[ℝ] ℝ :=
    fderiv ℝ F (x₀, t₀) ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  have hinr : HasFDerivAt (fun t : ℝ ↦ (x₀, t))
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ) t₀ := by
    have hadd := (hasFDerivAt_const (x₀, (0 : ℝ)) t₀).add
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ).hasFDerivAt
    have hzero : (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ) +
        ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ =
        ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ := zero_add _
    rw [hzero] at hadd
    exact hadd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)
  have hd₁ : HasDerivAt (fun t : ℝ ↦ F (x₀, t)) (L 1) t₀ :=
    ((hcdf.differentiableAt hl_ne).hasFDerivAt.comp t₀ hinr).hasDerivAt
  have hd₂ : HasDerivAt (fun t : ℝ ↦ F (x₀, t)) (-Dynamics.orbitalDeriv X τ q₀) t₀ := by
    have hcomp := (ODE.hasDerivAt_comp_localFlow hU hX1 hτ_diff
      ((ODE.isCompleteOn_iff.mp hc) x₀ hx₀_diff.1 (-t₀))).comp t₀ (hasDerivAt_id t₀).neg
    rw [hq₀_eq, mul_neg_one] at hcomp
    exact hcomp
  have hL1_ne : L 1 ≠ 0 := by
    rw [hd₁.unique hd₂]
    exact neg_ne_zero.mpr (hneg q₀ (levelHyperSurface_subset_diff hq₀)).ne
  have hinv : L.IsInvertible := by
    exact isInvertible_of_apply_one_ne_zero hL1_ne
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := hcdf.implicitFunction hl_ne hinv
  have hψ_cd : ContDiffAt ℝ l ψ x₀ := hcdf.contDiffAt_implicitFunction hl_ne hinv
  have hFu : F (x₀, t₀) = s := by
    dsimp only [F]
    rw [hq₀_eq]
    exact (mem_levelHyperSurface_iff.mp hq₀).2.1
  have hopen_diff : IsOpen (U \ ODE.chainRecurrentSetOn U X) :=
    ODE.isOpen_diff_chainRecurrentSetOn_of_isCompleteOn hU hX1 hc
  refine ⟨ψ, hψ_cd, ?_⟩
  filter_upwards [hcdf.eventually_apply_implicitFunction hl_ne hinv,
    hopen_diff.mem_nhds hx₀_diff] with x hFx hx_diff
  rw [hFu] at hFx
  let q : EuclideanSpace ℝ (Fin n) := ODE.localFlow U X (-ψ x) x
  have hqU : q ∈ U := hc.localFlow_mem (-ψ x) hx_diff.1
  have hqR : q ∉ ODE.chainRecurrentSetOn U X := fun hR ↦
    hx_diff.2 ((ODE.localFlow_mem_chainRecurrentSetOn_iff_of_isCompleteOn
      hU hX1 hc (-ψ x) hx_diff.1).mp hR)
  have hq_mem : q ∈ levelHyperSurface U X τ s :=
    mem_levelHyperSurface_iff.mpr ⟨hqU, hFx, hqR⟩
  have hflow_q : ODE.localFlow U X (ψ x) q = x := by
    dsimp only [q]
    rw [hc.localFlow_add hU hX1 (-ψ x) (ψ x) hx_diff.1, neg_add_cancel, ODE.localFlow_zero]
  have hx_tube : x ∈ flowTube U X τ s := by
    rw [← hflow_q]
    exact localFlow_mem_flowTube hq_mem (ψ x)
  refine ⟨hx_tube, ?_⟩
  conv_lhs => rw [← hflow_q]
  exact flowBoxTime_localFlow hl hU hX hc hτ hneg hq_mem (ψ x)

/-- Openness of `flowTube U X τ s` in `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_flowTube {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ContDiffOn ℝ l τ U)
    (hneg : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0)
    (s : ℝ) :
    IsOpen (flowTube U X τ s) := by
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  obtain ⟨_, -, hev⟩ := exists_local_contDiffAt_flowBoxTime hl hU hX hc hτ hneg hx₀
  exact hev.mono fun _ h ↦ h.1

/-- $C^l$ regularity of `flowBoxTime U X τ s` on `flowTube U X τ s`. -/
theorem contDiffOn_flowBoxTime {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ContDiffOn ℝ l τ U)
    (hneg : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0)
    (s : ℝ) :
    ContDiffOn ℝ l (flowBoxTime U X τ s) (flowTube U X τ s) := by
  intro x₀ hx₀
  obtain ⟨ψ, hψ_cd, hev⟩ := exists_local_contDiffAt_flowBoxTime hl hU hX hc hτ hneg hx₀
  exact (hψ_cd.congr_of_eventuallyEq (hev.mono fun _ h ↦ h.2)).contDiffWithinAt

/-- $C^l$ regularity of `flowBoxProj U X τ s` on `flowTube U X τ s`. -/
theorem contDiffOn_flowBoxProj {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ContDiffOn ℝ l τ U)
    (hneg : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0)
    (s : ℝ) :
    ContDiffOn ℝ l (flowBoxProj U X τ s) (flowTube U X τ s) := by
  have htime := contDiffOn_flowBoxTime hl hU hX hc hτ hneg s
  have hpair : ContDiffOn ℝ l
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (-flowBoxTime U X τ s x, x)) (flowTube U X τ s) :=
    htime.neg.prodMk contDiffOn_id
  have hcomp : ContDiffOn ℝ l
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ODE.localFlow U X (-flowBoxTime U X τ s x) x)
      (flowTube U X τ s) :=
    (hc.contDiffOn_localFlow hl hU hX).comp hpair fun x hx ↦
      ⟨trivial, (flowTube_subset hl hU hX hc τ s hx).1⟩
  exact hcomp.congr fun x hx ↦ flowBoxProj_eq_localFlow_neg hl hU hX hc hx

/-- Evaluation of `Dynamics.orbitalDeriv X g x` in flow-box coordinates: if $g$ agrees near
$x \in \mathrm{flowTube}\ U\ X\ \tau\ s$ with $y \mapsto G(t(y), q(y))$, is differentiable at $x$,
and $u \mapsto G(u, q(x))$ has derivative $d$ at $t(x)$, then $\dot{g}_X(x) = d$. -/
theorem orbitalDeriv_eq_of_flowBox_eventuallyEq {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ContDiffOn ℝ l τ U)
    (hneg : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0)
    {s : ℝ} {G : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {d : ℝ}
    (hx : x ∈ flowTube U X τ s)
    (hg_eq : g =ᶠ[𝓝 x] fun y ↦ G (flowBoxTime U X τ s y, flowBoxProj U X τ s y))
    (hg_diff : DifferentiableAt ℝ g x)
    (hG : HasDerivAt (fun u ↦ G (u, flowBoxProj U X τ s x)) d (flowBoxTime U X τ s x)) :
    Dynamics.orbitalDeriv X g x = d := by
  have hX1 : ContDiffOn ℝ 1 X U := hX.of_le (by exact_mod_cast hl)
  have hxU : x ∈ U := (flowTube_subset hl hU hX hc τ s hx).1
  have hflow0 : HasDerivAt (fun r ↦ ODE.localFlow U X r x) (X x) 0 := by
    simpa [ODE.localFlow_zero] using
      ODE.hasDerivAt_localFlow hU hX1 ((ODE.isCompleteOn_iff.mp hc) x hxU 0)
  have hd₁ := by
    have hg_fd : HasFDerivAt g (fderiv ℝ g x) (ODE.localFlow U X 0 x) := by
      rw [ODE.localFlow_zero]
      exact hg_diff.hasFDerivAt
    exact hg_fd.comp_hasDerivAt 0 hflow0
  have hev : (fun r : ℝ ↦ g (ODE.localFlow U X r x)) =ᶠ[𝓝 0]
      (fun u ↦ G (u, flowBoxProj U X τ s x)) ∘ fun r : ℝ ↦ flowBoxTime U X τ s x + r := by
    have hcont : ContinuousAt (fun r : ℝ ↦ ODE.localFlow U X r x) 0 := hflow0.continuousAt
    have hnhds : ∀ᶠ r : ℝ in 𝓝 0,
        g (ODE.localFlow U X r x) =
          G (flowBoxTime U X τ s (ODE.localFlow U X r x),
            flowBoxProj U X τ s (ODE.localFlow U X r x)) :=
      hcont.eventually (ODE.localFlow_zero U X x ▸ hg_eq)
    filter_upwards [hnhds] with r hr
    dsimp only [Function.comp_apply]
    rw [hr, flowBoxTime_localFlow_of_mem hl hU hX hc hτ hneg hx r,
      flowBoxProj_localFlow_of_mem hl hU hX hc hτ hneg hx r]
  have hadd : HasDerivAt (fun r : ℝ ↦ flowBoxTime U X τ s x + r) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add (flowBoxTime U X τ s x)
  have hG' : HasDerivAt (fun u ↦ G (u, flowBoxProj U X τ s x)) d
      (flowBoxTime U X τ s x + 0) := by
    rwa [add_zero]
  have hd₂ := (hG'.comp (0 : ℝ) hadd).congr_of_eventuallyEq hev
  rw [Dynamics.orbitalDeriv_def, hd₁.unique hd₂, mul_one]

/-- Open-set convenience form of `orbitalDeriv_eq_of_flowBox_eventuallyEq` when $g$ agrees on an
open neighborhood $S \ni x$ with $y \mapsto G(t(y), q(y))$. -/
theorem orbitalDeriv_comp_flowBox_of_eqOn {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ContDiffOn ℝ l τ U)
    (hneg : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0)
    {s : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S)
    {G : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {d : ℝ}
    (hxS : x ∈ S) (hx : x ∈ flowTube U X τ s)
    (hg_eq : EqOn g (fun y ↦ G (flowBoxTime U X τ s y, flowBoxProj U X τ s y)) S)
    (hg_diff : DifferentiableAt ℝ g x)
    (hG : HasDerivAt (fun u ↦ G (u, flowBoxProj U X τ s x)) d (flowBoxTime U X τ s x)) :
    Dynamics.orbitalDeriv X g x = d :=
  orbitalDeriv_eq_of_flowBox_eventuallyEq hl hU hX hc hτ hneg hx
    (hg_eq.eventuallyEq_of_mem (hS.mem_nhds hxS)) hg_diff hG

end FlowBoxCoordinates

/-! ### 3. Openness, compactness, closure, nestedness, and slab disjointness of `flowBox` -/

section FlowBoxTopology

variable {n : ℕ}

/-- Coordinate description of `flowBox U X V T` inside `flowTube U X τ s` when
$V = O \cap \mathrm{levelHyperSurface}\ U\ X\ \tau\ s$. -/
theorem flowBox_eq_sep_flowTube {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ContDiffOn ℝ l τ U)
    (hneg : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0)
    {s : ℝ} {V O : Set (EuclideanSpace ℝ (Fin n))}
    (hVO : V = O ∩ levelHyperSurface U X τ s) (T : ℝ) :
    flowBox U X V T =
      {x ∈ flowTube U X τ s | flowBoxTime U X τ s x ∈ Ioo (-T) T ∧ flowBoxProj U X τ s x ∈ O} := by
  ext x
  simp only [mem_flowBox_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, q, hqV, rfl⟩
    rw [hVO] at hqV
    exact ⟨localFlow_mem_flowTube hqV.2 t,
      (flowBoxTime_localFlow hl hU hX hc hτ hneg hqV.2 t).symm ▸ ht,
      (flowBoxProj_localFlow hl hU hX hc hτ hneg hqV.2 t).symm ▸ hqV.1⟩
  · rintro ⟨hx, ht, hqO⟩
    refine ⟨flowBoxTime U X τ s x, ht, flowBoxProj U X τ s x, ?_,
      localFlow_flowBoxTime_flowBoxProj hx⟩
    rw [hVO]
    exact ⟨hqO, flowBoxProj_mem_levelHyperSurface hx⟩

/-- Openness of `flowBox U X V T` in `EuclideanSpace ℝ (Fin n)` for any level section $V$. -/
theorem isOpen_flowBox {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ContDiffOn ℝ l τ U)
    (hneg : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0)
    {s : ℝ} {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsLevelSection U X τ s V) (T : ℝ) :
    IsOpen (flowBox U X V T) := by
  obtain ⟨O, hO, hVO⟩ := hV.exists_isOpen_inter
  rw [flowBox_eq_sep_flowTube hl hU hX hc hτ hneg hVO T]
  have hopen_tube := isOpen_flowTube hl hU hX hc hτ hneg s
  have hopen₁ : IsOpen (flowTube U X τ s ∩ flowBoxTime U X τ s ⁻¹' Ioo (-T) T) :=
    (contDiffOn_flowBoxTime hl hU hX hc hτ hneg s).continuousOn.isOpen_inter_preimage
      hopen_tube isOpen_Ioo
  have hopen₂ : IsOpen (flowTube U X τ s ∩ flowBoxProj U X τ s ⁻¹' O) :=
    (contDiffOn_flowBoxProj hl hU hX hc hτ hneg s).continuousOn.isOpen_inter_preimage
      hopen_tube hO
  have heq : {x ∈ flowTube U X τ s |
        flowBoxTime U X τ s x ∈ Ioo (-T) T ∧ flowBoxProj U X τ s x ∈ O} =
      (flowTube U X τ s ∩ flowBoxTime U X τ s ⁻¹' Ioo (-T) T) ∩
        (flowTube U X τ s ∩ flowBoxProj U X τ s ⁻¹' O) := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_preimage]
    tauto
  rw [heq]
  exact hopen₁.inter hopen₂

/-- Compactness of `closedFlowBox U X V T` for any level section $V$. -/
theorem isCompact_closedFlowBox {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsLevelSection U X τ s V) (T : ℝ) :
    IsCompact (closedFlowBox U X V T) := by
  have hK : IsCompact (Icc (-T) T ×ˢ closure V) := isCompact_Icc.prod hV.isCompact_closure
  have hsub : Icc (-T) T ×ˢ closure V ⊆ Set.univ ×ˢ U :=
    Set.prod_mono (subset_univ _) (hV.closure_subset_diff.trans sdiff_subset)
  exact hK.image_of_continuousOn ((hc.contDiffOn_localFlow hl hU hX).continuousOn.mono hsub)

/-- Every `closedFlowBox U X V T` over a level section $V$ is contained in
$U \setminus \mathcal{R}_X$. -/
theorem closedFlowBox_subset {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsLevelSection U X τ s V) (T : ℝ) :
    closedFlowBox U X V T ⊆ U \ ODE.chainRecurrentSetOn U X := by
  have hX1 : ContDiffOn ℝ 1 X U := hX.of_le (by exact_mod_cast hl)
  intro x hx
  obtain ⟨t, -, q, hq_cl, rfl⟩ := mem_closedFlowBox_iff.mp hx
  obtain ⟨hqU, hqR⟩ := hV.closure_subset_diff hq_cl
  refine ⟨hc.localFlow_mem t hqU, fun hxR ↦ hqR ?_⟩
  exact (ODE.localFlow_mem_chainRecurrentSetOn_iff_of_isCompleteOn hU hX1 hc t hqU).mp hxR

/-- Every open `flowBox U X V T` over a level section $V$ is contained in
$U \setminus \mathcal{R}_X$. -/
theorem flowBox_subset {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsLevelSection U X τ s V) (T : ℝ) :
    flowBox U X V T ⊆ U \ ODE.chainRecurrentSetOn U X :=
  flowBox_subset_closedFlowBox.trans (closedFlowBox_subset hl hU hX hc hV T)

/-- The ambient closure of `flowBox U X V T` is contained in `closedFlowBox U X V T`. -/
theorem closure_flowBox_subset_closedFlowBox {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsLevelSection U X τ s V) (T : ℝ) :
    closure (flowBox U X V T) ⊆ closedFlowBox U X V T :=
  (isCompact_closedFlowBox hl hU hX hc hV T).isClosed.closure_subset_iff.mpr
    flowBox_subset_closedFlowBox

/-- For $T > 0$, `closedFlowBox U X V T` coincides with `closure (flowBox U X V T)`. -/
theorem closedFlowBox_eq_closure_flowBox {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsLevelSection U X τ s V)
    {T : ℝ} (hT : 0 < T) :
    closedFlowBox U X V T = closure (flowBox U X V T) := by
  refine Subset.antisymm ?_ (closure_flowBox_subset_closedFlowBox hl hU hX hc hV T)
  have hcl_Ioo : closure (Ioo (-T) T) = Icc (-T) T := closure_Ioo (by linarith)
  have hcl_prod : closure (Ioo (-T) T ×ˢ V) = Icc (-T) T ×ˢ closure V := by
    rw [closure_prod_eq, hcl_Ioo]
  have hsub : closure (Ioo (-T) T ×ˢ V) ⊆ Set.univ ×ˢ U := by
    rw [hcl_prod]
    exact Set.prod_mono (subset_univ _) (hV.closure_subset_diff.trans sdiff_subset)
  have hcont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ODE.localFlow U X q.1 q.2)
      (closure (Ioo (-T) T ×ˢ V)) :=
    (hc.contDiffOn_localFlow hl hU hX).continuousOn.mono hsub
  rw [closedFlowBox_def, flowBox_def, ← hcl_prod]
  exact hcont.image_closure

/-- Strict nestedness of `closedFlowBox` inside `flowBox`: if $\overline{V} \subseteq W$ and
$T_1 < T_2$, then `closedFlowBox U X V T₁ ⊆ flowBox U X W T₂`. -/
theorem closedFlowBox_subset_flowBox {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V W : Set (EuclideanSpace ℝ (Fin n))} {T₁ T₂ : ℝ}
    (hVW : closure V ⊆ W) (hT : T₁ < T₂) :
    closedFlowBox U X V T₁ ⊆ flowBox U X W T₂ := by
  have hI : Icc (-T₁) T₁ ⊆ Ioo (-T₂) T₂ := fun t ht ↦
    ⟨lt_of_lt_of_le (neg_lt_neg hT) ht.1, lt_of_le_of_lt ht.2 hT⟩
  exact image_mono (Set.prod_mono hI hVW)

/-- Strict nestedness of flow-box closures: if $V$ is a level section, $\overline{V} \subseteq W$,
and $T_1 < T_2$, then `closure (flowBox U X V T₁) ⊆ flowBox U X W T₂`. -/
theorem closure_flowBox_subset_flowBox {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ}
    {V W : Set (EuclideanSpace ℝ (Fin n))} (hV : IsLevelSection U X τ s V)
    (hVW : closure V ⊆ W) {T₁ T₂ : ℝ} (hT : T₁ < T₂) :
    closure (flowBox U X V T₁) ⊆ flowBox U X W T₂ :=
  (closure_flowBox_subset_closedFlowBox hl hU hX hc hV T₁).trans
    (closedFlowBox_subset_flowBox hVW hT)

/-- Forward-slab disjointness across strictly ordered levels: if $s_2 < s_1$, $W_1$ lies in
`levelHyperSurface U X τ s₁`, $W_2$ is a level section at $s_2$, and $T_1 \le a$, then the forward
slab $\Phi([a, b] \times \overline{W_2})$ is disjoint from `flowBox U X W₁ T₁`. -/
theorem disjoint_closedSlab_flowBox_of_lt {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ContDiffOn ℝ l τ U)
    (hneg : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0)
    {s₁ s₂ : ℝ} (hs : s₂ < s₁)
    {W₁ W₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hW₁ : W₁ ⊆ levelHyperSurface U X τ s₁) (hW₂ : IsLevelSection U X τ s₂ W₂)
    {T₁ a b : ℝ} (hTa : T₁ ≤ a) :
    Disjoint
      ((fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ODE.localFlow U X q.1 q.2) ''
        (Icc a b ×ˢ closure W₂))
      (flowBox U X W₁ T₁) := by
  have hX1 : ContDiffOn ℝ 1 X U := hX.of_le (by exact_mod_cast hl)
  have hτ1 : ContDiffOn ℝ 1 τ U := hτ.of_le (by exact_mod_cast hl)
  rw [Set.disjoint_left]
  rintro x ⟨⟨tp, p⟩, ⟨htp, hp_cl⟩, rfl⟩ hx_box
  dsimp only at hx_box
  obtain ⟨tq, htq, q, hqW₁, heq⟩ := mem_flowBox_iff.mp hx_box
  have hp_lvl : p ∈ levelHyperSurface U X τ s₂ :=
    hW₂.closure_subset_levelHyperSurface hτ1 hp_cl
  have hq_lvl : q ∈ levelHyperSurface U X τ s₁ := hW₁ hqW₁
  obtain ⟨hpU, hτp, hpR⟩ := mem_levelHyperSurface_iff.mp hp_lvl
  obtain ⟨hqU, hτq, -⟩ := mem_levelHyperSurface_iff.mp hq_lvl
  have hq_eq : q = ODE.localFlow U X (tp - tq) p := by
    have happ := congrArg (ODE.localFlow U X (-tq)) heq
    rw [hc.localFlow_add hU hX1 tq (-tq) hqU, add_neg_cancel, ODE.localFlow_zero,
      hc.localFlow_add hU hX1 tp (-tq) hpU, ← sub_eq_add_neg] at happ
    exact happ
  have hpos : 0 < tp - tq := by linarith [htp.1, htq.2]
  have hlt := strictAnti_comp_localFlow hl hU hX hc hτ hneg ⟨hpU, hpR⟩ hpos
  dsimp only at hlt
  rw [ODE.localFlow_zero, ← hq_eq, hτq, hτp] at hlt
  exact lt_asymm hs hlt

end FlowBoxTopology

/-! ### 4. Finite strictly-decreasing flow-box cover and Lyapunov rescaling -/

section FiniteCover

variable {n : ℕ}

/-- Local nested level-section pair around any point $x \in U \setminus \mathcal{R}_X$. -/
private theorem exists_nested_levelSections_at {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} (hτ : ContDiffOn ℝ l τ U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U \ ODE.chainRecurrentSetOn U X) :
    ∃ V W : Set (EuclideanSpace ℝ (Fin n)),
      x ∈ V ∧
      IsLevelSection U X τ (τ x) V ∧
      IsLevelSection U X τ (τ x) W ∧
      closure V ⊆ W := by
  have hX1 : ContDiffOn ℝ 1 X U := hX.of_le (by exact_mod_cast hl)
  have hτ1 : ContDiffOn ℝ 1 τ U := hτ.of_le (by exact_mod_cast hl)
  have hopen : IsOpen (U \ ODE.chainRecurrentSetOn U X) :=
    ODE.isOpen_diff_chainRecurrentSetOn_of_isCompleteOn hU hX1 hc
  obtain ⟨δ, hδ, hball_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hopen.mem_nhds hx)
  let L : Set (EuclideanSpace ℝ (Fin n)) := levelHyperSurface U X τ (τ x)
  let V : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball x (δ / 2) ∩ L
  let W : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball x δ ∩ L
  have hxL : x ∈ L := mem_levelHyperSurface_iff.mpr ⟨hx.1, rfl, hx.2⟩
  have hclV_cb : closure V ⊆ Metric.closedBall x (δ / 2) :=
    Metric.isClosed_closedBall.closure_subset_iff.mpr
      (inter_subset_left.trans Metric.ball_subset_closedBall)
  have hclW_cb : closure W ⊆ Metric.closedBall x δ :=
    Metric.isClosed_closedBall.closure_subset_iff.mpr
      (inter_subset_left.trans Metric.ball_subset_closedBall)
  have hhalf_le : Metric.closedBall x (δ / 2) ⊆ Metric.closedBall x δ :=
    Metric.closedBall_subset_closedBall (half_le_self hδ.le)
  have hV_sec : IsLevelSection U X τ (τ x) V :=
    ⟨inter_subset_right, ⟨Metric.ball x (δ / 2), Metric.isOpen_ball, rfl⟩,
      (isCompact_closedBall x (δ / 2)).of_isClosed_subset isClosed_closure hclV_cb,
      hclV_cb.trans (hhalf_le.trans hball_sub)⟩
  have hW_sec : IsLevelSection U X τ (τ x) W :=
    ⟨inter_subset_right, ⟨Metric.ball x δ, Metric.isOpen_ball, rfl⟩,
      (isCompact_closedBall x δ).of_isClosed_subset isClosed_closure hclW_cb,
      hclW_cb.trans hball_sub⟩
  have hVW : closure V ⊆ W := by
    refine subset_inter ?_ (hV_sec.closure_subset_levelHyperSurface hτ1)
    exact hclV_cb.trans (Metric.closedBall_subset_ball (half_lt_self hδ))
  exact ⟨V, W, ⟨Metric.mem_ball_self (half_pos hδ), hxL⟩, hV_sec, hW_sec, hVW⟩

/-- Finite union of level sections at the same level $s \in \mathbb{R}$. -/
private theorem isLevelSection_biUnion_finset {ι : Type*} (S : Finset ι)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ}
    {A : ι → Set (EuclideanSpace ℝ (Fin n))}
    (hA : ∀ a ∈ S, IsLevelSection U X τ s (A a)) :
    IsLevelSection U X τ s (⋃ a ∈ S, A a) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simpa using IsLevelSection.empty U X τ s
  | insert a S ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hA a (Finset.mem_insert_self a S)).union
      (ih fun b hb ↦ hA b (Finset.mem_insert_of_mem hb))

/-- Finite strictly-decreasing flow-box cover and Lyapunov rescaling: for any compact
$K \subseteq U \setminus \mathcal{R}_X$ and complete $C^l$-Lyapunov function $\tau'$ with
$\dot{\tau}' < 0$ on $U \setminus \mathcal{R}_X$, there exist $N \in \mathbb{N}$, $C > 0$, strictly
decreasing levels $s : \mathrm{Fin}\ N \to \mathbb{R}$, and nested level sections
$V_i, W_i$ for $\tau = C\tau'$ at level $s_i$ such that $\bigcup_i \Phi((-1, 1) \times V_i)$ covers
$K$ and $\dot{\tau} < -N - 3$ on $\Phi([-(i + 2), i + 2] \times \overline{W_i})$ for all
$i : \mathrm{Fin}\ N$. -/
theorem exists_flowBox_cover {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiffOn ℝ l X U)
    (hc : ODE.IsCompleteOn U X)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hKU : K ⊆ U \ ODE.chainRecurrentSetOn U X)
    {τ' : EuclideanSpace ℝ (Fin n) → ℝ} (hτ' : ODE.IsCompleteLyapunovOn l U X τ')
    (hneg' : ∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ' p < 0) :
    ∃ (N : ℕ) (C : ℝ) (s : Fin N → ℝ)
      (V W : Fin N → Set (EuclideanSpace ℝ (Fin n))),
      let τ := fun x ↦ C * τ' x
      0 < C ∧
      ODE.IsCompleteLyapunovOn l U X τ ∧
      (∀ p ∈ U \ ODE.chainRecurrentSetOn U X, Dynamics.orbitalDeriv X τ p < 0) ∧
      StrictAnti s ∧
      (∀ i : Fin N,
        IsLevelSection U X τ (s i) (V i) ∧
        IsLevelSection U X τ (s i) (W i) ∧
        closure (V i) ⊆ W i) ∧
      K ⊆ ⋃ i : Fin N, flowBox U X (V i) 1 ∧
      ∀ i : Fin N, ∀ p ∈ closedFlowBox U X (W i) ((i.val + 2 : ℕ) : ℝ),
        Dynamics.orbitalDeriv X τ p < -(N : ℝ) - 3 := by
  classical
  have hX1 : ContDiffOn ℝ 1 X U := hX.of_le (by exact_mod_cast hl)
  have hτ'1 : ContDiffOn ℝ 1 τ' U := hτ'.contDiffOn.of_le (by exact_mod_cast hl)
  have hex : ∀ x : K, ∃ V W : Set (EuclideanSpace ℝ (Fin n)),
      x.1 ∈ V ∧
      IsLevelSection U X τ' (τ' x.1) V ∧
      IsLevelSection U X τ' (τ' x.1) W ∧
      closure V ⊆ W :=
    fun x ↦ exists_nested_levelSections_at hl hU hX hc hτ'.contDiffOn (hKU x.2)
  choose Vx Wx hx_mem hVx_sec hWx_sec hVxWx using hex
  have hopen_cover : ∀ x : K, IsOpen (flowBox U X (Vx x) 1) :=
    fun x ↦ isOpen_flowBox hl hU hX hc hτ'.contDiffOn hneg' (hVx_sec x) 1
  have hsub_cover : K ⊆ ⋃ x : K, flowBox U X (Vx x) 1 := by
    intro y hy
    refine mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
    exact self_subset_flowBox one_pos (hx_mem ⟨y, hy⟩)
  obtain ⟨F, hF_cover⟩ := hK.elim_finite_subcover (fun x : K ↦ flowBox U X (Vx x) 1)
    hopen_cover hsub_cover
  let Rset : Finset ℝ := F.image (fun x : K ↦ τ' x.1)
  let N : ℕ := Rset.card
  let r : Fin N → ℝ := fun i ↦ Rset.orderEmbOfFin rfl i.rev
  have hr_anti : StrictAnti r := fun i j hij ↦
    (Rset.orderEmbOfFin rfl).strictMono (Fin.rev_lt_rev.mpr hij)
  let F_lvl : Fin N → Finset K := fun i ↦ F.filter (fun x : K ↦ τ' x.1 = r i)
  let V : Fin N → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ ⋃ x ∈ F_lvl i, Vx x
  let W : Fin N → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ ⋃ x ∈ F_lvl i, Wx x
  have hV_sec' : ∀ i : Fin N, IsLevelSection U X τ' (r i) (V i) := fun i ↦
    isLevelSection_biUnion_finset (F_lvl i) fun x hx ↦ by
      rw [← (Finset.mem_filter.mp hx).2]
      exact hVx_sec x
  have hW_sec' : ∀ i : Fin N, IsLevelSection U X τ' (r i) (W i) := fun i ↦
    isLevelSection_biUnion_finset (F_lvl i) fun x hx ↦ by
      rw [← (Finset.mem_filter.mp hx).2]
      exact hWx_sec x
  have hVW_sub : ∀ i : Fin N, closure (V i) ⊆ W i := by
    intro i
    dsimp only [V, W]
    rw [Finset.closure_biUnion]
    exact iUnion₂_mono fun x _ ↦ hVxWx x
  have hKV : K ⊆ ⋃ i : Fin N, flowBox U X (V i) 1 := by
    refine hF_cover.trans ?_
    intro y hy
    obtain ⟨x, hxF, hy_box⟩ := mem_iUnion₂.mp hy
    have hmem_range : τ' x.1 ∈ Set.range (Rset.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem (fun z : K ↦ τ' z.1) hxF
    obtain ⟨j, hj⟩ := hmem_range
    let i : Fin N := j.rev
    have hri : r i = τ' x.1 := by
      dsimp only [r, i]
      rw [Fin.rev_rev, hj]
    have hx_fi : x ∈ F_lvl i := Finset.mem_filter.mpr ⟨hxF, hri.symm⟩
    exact mem_iUnion.mpr ⟨i, flowBox_mono (subset_biUnion_of_mem hx_fi) le_rfl hy_box⟩
  let M_box : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ i : Fin N, closedFlowBox U X (W i) ((i.val + 2 : ℕ) : ℝ)
  have hM_compact : IsCompact M_box :=
    isCompact_iUnion fun i ↦ isCompact_closedFlowBox hl hU hX hc (hW_sec' i) _
  have hM_sub : M_box ⊆ U \ ODE.chainRecurrentSetOn U X :=
    iUnion_subset fun i ↦ closedFlowBox_subset hl hU hX hc (hW_sec' i) _
  have hC_exists : ∃ C : ℝ, 0 < C ∧
      ∀ p ∈ M_box, C * Dynamics.orbitalDeriv X τ' p < -(N : ℝ) - 3 := by
    rcases M_box.eq_empty_or_nonempty with hM_empty | hM_ne
    · refine ⟨1, one_pos, fun p hp ↦ ?_⟩
      rw [hM_empty] at hp
      exact False.elim hp
    · have hcont_M : ContinuousOn (Dynamics.orbitalDeriv X τ') M_box :=
        (Dynamics.continuousOn_orbitalDeriv hU hX1.continuousOn hτ'1).mono
          (hM_sub.trans sdiff_subset)
      obtain ⟨p₀, hp₀M, hp₀_max⟩ := hM_compact.exists_isMaxOn hM_ne hcont_M
      let m : ℝ := Dynamics.orbitalDeriv X τ' p₀
      have hm_neg : m < 0 := hneg' p₀ (hM_sub hp₀M)
      have hneg_m_pos : 0 < -m := neg_pos.mpr hm_neg
      have hnum_pos : 0 < (N : ℝ) + 4 := by positivity
      let C : ℝ := ((N : ℝ) + 4) / (-m)
      have hC_pos : 0 < C := div_pos hnum_pos hneg_m_pos
      refine ⟨C, hC_pos, fun p hpM ↦ ?_⟩
      have hle : Dynamics.orbitalDeriv X τ' p ≤ m := isMaxOn_iff.mp hp₀_max p hpM
      have hmul : C * Dynamics.orbitalDeriv X τ' p ≤ C * m :=
        mul_le_mul_of_nonneg_left hle hC_pos.le
      have hCm : C * m = -((N : ℝ) + 4) := by
        dsimp only [C]
        rw [div_neg, neg_mul, div_mul_cancel₀ _ hm_neg.ne]
      linarith
  obtain ⟨C, hC_pos, hC_bound⟩ := hC_exists
  let s : Fin N → ℝ := fun i ↦ C * r i
  refine ⟨N, C, s, V, W, hC_pos, hτ'.const_mul hC_pos, ?_, ?_, ?_, hKV, ?_⟩
  · intro p hp
    rw [Dynamics.orbitalDeriv_const_mul]
    exact mul_neg_of_pos_of_neg hC_pos (hneg' p hp)
  · intro i j hij
    exact mul_lt_mul_of_pos_left (hr_anti hij) hC_pos
  · intro i
    refine ⟨(isLevelSection_const_mul_iff hC_pos.ne').mpr (hV_sec' i),
      (isLevelSection_const_mul_iff hC_pos.ne').mpr (hW_sec' i), hVW_sub i⟩
  · intro i p hp
    rw [Dynamics.orbitalDeriv_const_mul]
    exact hC_bound p (mem_iUnion.mpr ⟨i, hp⟩)

/-- Open-box orbital-derivative corollary of `exists_flowBox_cover`: on every enlarged open flow
box `flowBox U X (W i) ((i.val + 2 : ℕ) : ℝ)`, the rescaled function $\tau = C\tau'$ satisfies
$\dot{\tau}_X(p) < -N - 3$. -/
theorem orbitalDeriv_lt_on_flowBox_of_closedFlowBox
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ : EuclideanSpace ℝ (Fin n) → ℝ} {N : ℕ}
    {W : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hbound : ∀ i : Fin N, ∀ p ∈ closedFlowBox U X (W i) ((i.val + 2 : ℕ) : ℝ),
      Dynamics.orbitalDeriv X τ p < -(N : ℝ) - 3) :
    ∀ i : Fin N, ∀ p ∈ flowBox U X (W i) ((i.val + 2 : ℕ) : ℝ),
      Dynamics.orbitalDeriv X τ p < -(N : ℝ) - 3 :=
  fun i p hp ↦ hbound i p (flowBox_subset_closedFlowBox hp)

/-- Benchmark non-vacuity witness on `EuclideanSpace ℝ (Fin 1)`: for the unit constant drift
$X \equiv e_0$ and smooth complete Lyapunov function $\tau'(x) = -x_0$ on $U = \mathbb{R}^1$
($\mathcal{R}_X = \emptyset$), `exists_flowBox_cover` on $K = \{0\}$ produces a positive count
$N \ge 1$ of nonempty level sections covering $\{0\}$. -/
theorem constantDrift_flowBox_cover_nonvacuous :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let X : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
    let τ' : EuclideanSpace ℝ (Fin 1) → ℝ := -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
    ODE.IsCompleteOn Set.univ X ∧
      ODE.chainRecurrentSetOn Set.univ X = ∅ ∧
      ODE.IsCompleteLyapunovOn ⊤ Set.univ X τ' ∧
      ∃ (N : ℕ) (C : ℝ) (s : Fin N → ℝ)
        (V W : Fin N → Set (EuclideanSpace ℝ (Fin 1))),
        1 ≤ N ∧ 0 < C ∧ StrictAnti s ∧
        (∀ i : Fin N, IsLevelSection Set.univ X (fun x ↦ C * τ' x) (s i) (V i) ∧
          IsLevelSection Set.univ X (fun x ↦ C * τ' x) (s i) (W i) ∧
          closure (V i) ⊆ W i) ∧
        (0 : EuclideanSpace ℝ (Fin 1)) ∈ ⋃ i : Fin N, flowBox Set.univ X (V i) 1 := by
  intro e₀ X τ'
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
  have hsol : ∀ p : EuclideanSpace ℝ (Fin 1), ∀ t : ℝ,
      p + t • e₀ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ∧
        HasDerivAt (fun r : ℝ ↦ p + r • e₀) (X (p + t • e₀)) t := by
    intro p t
    refine ⟨mem_univ _, ?_⟩
    have hd := ((hasDerivAt_id t).smul_const e₀).const_add p
    simpa [X] using hd
  have hc : ODE.IsCompleteOn Set.univ X :=
    ODE.isCompleteOn_of_forall_exists_solution isOpen_univ contDiffOn_const
      fun p _ ↦ ⟨fun r ↦ p + r • e₀, by simp, hsol p⟩
  have hflow_eq : ∀ (p : EuclideanSpace ℝ (Fin 1)) (t : ℝ),
      ODE.localFlow Set.univ X t p = p + t • e₀ := fun p t ↦
    ((ODE.subset_localFlowDomain_and_eqOn_of_solution isOpen_univ contDiffOn_const
      isOpen_univ ordConnected_univ (mem_univ 0) (by simp) (fun r _ ↦ hsol p r)).2
        (mem_univ t)).symm
  have hR : ODE.chainRecurrentSetOn Set.univ X = ∅ := by
    ext p
    rw [ODE.mem_chainRecurrentSetOn_iff, ODE.isChainRecurrentOn_iff]
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨-, hp⟩
    obtain ⟨m, pts, times, hch, h0, hm⟩ :=
      hp 1 one_pos (fun _ ↦ 1 / 2) continuousOn_const (fun _ _ ↦ by norm_num)
    have hstep_coord : ∀ i < m, pts i 0 + 1 / 2 ≤ pts (i + 1) 0 := by
      intro i hi
      have hti : 1 ≤ times i := hch.le_time hi
      have hdist : dist (ODE.localFlow Set.univ X (times i) (pts i)) (pts (i + 1)) ≤ 1 / 2 :=
        hch.dist_le hi
      rw [hflow_eq] at hdist
      have hcoord : |(pts i + times i • e₀) 0 - pts (i + 1) 0| ≤
          ‖(pts i + times i • e₀) - pts (i + 1)‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le ((pts i + times i • e₀) - pts (i + 1)) 0
      rw [← dist_eq_norm] at hcoord
      have he0 : e₀ 0 = 1 := by simp [e₀]
      have happ : (pts i + times i • e₀) 0 = pts i 0 + times i := by
        simp [he0]
      rw [happ] at hcoord
      linarith [(abs_le.mp (hcoord.trans hdist)).2]
    have hind : ∀ k ≤ m, pts 0 0 + (k : ℝ) / 2 ≤ pts k 0 := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := ih (Nat.le_of_succ_le hk)
        have h2 := hstep_coord k (Nat.lt_of_succ_le hk)
        push_cast
        linarith
    have hfin := hind m le_rfl
    rw [h0, hm] at hfin
    have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hch.one_le
    linarith
  have horb : ∀ p : EuclideanSpace ℝ (Fin 1), Dynamics.orbitalDeriv X τ' p = -1 := by
    intro p
    change Dynamics.orbitalDeriv X (⇑L) p = -1
    rw [Dynamics.orbitalDeriv_def, L.fderiv]
    simp [L, X, e₀]
  have hneg' : ∀ p ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) \
      ODE.chainRecurrentSetOn Set.univ X, Dynamics.orbitalDeriv X τ' p < 0 := by
    intro p _
    rw [horb p]
    norm_num
  have hτ'_comp : ODE.IsCompleteLyapunovOn ⊤ Set.univ X τ' := by
    refine (ODE.isCompleteLyapunovOn_of_orbitalDeriv_neg (le_top : (1 : ℕ∞) ≤ ⊤)
      isOpen_univ contDiffOn_const hc L.contDiff.contDiffOn ?_ hneg' ?_ ?_).1
    · intro p hp
      rw [hR] at hp
      exact False.elim hp
    · rw [hR, image_empty]
      exact isNowhereDense_empty
    · intro p hp
      rw [hR] at hp
      exact False.elim hp
  have hK_sub : ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1))) ⊆
      Set.univ \ ODE.chainRecurrentSetOn Set.univ X := by
    rw [hR]
    simp
  obtain ⟨N, C, s, V, W, hC, -, -, hs, hsec, hcov, -⟩ :=
    exists_flowBox_cover (le_top : (1 : ℕ∞) ≤ ⊤) isOpen_univ contDiffOn_const hc
      isCompact_singleton hK_sub hτ'_comp hneg'
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ ⋃ i : Fin N, flowBox Set.univ X (V i) 1 :=
    hcov (mem_singleton _)
  obtain ⟨i₀, -⟩ := mem_iUnion.mp h0_mem
  exact ⟨hc, hR, hτ'_comp, N, C, s, V, W, Nat.succ_le_of_lt i₀.pos, hC, hs, hsec, h0_mem⟩

end FiniteCover

end Papers.arxiv_2107_00634
