module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Yang, Prasanna Balaprakash, Sven
   Leyffer, "Modeling Design and Control Problems Involving Neural Network Surrogates",
   arXiv:2111.10489, https://arxiv.org/abs/2111.10489. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10489.ClarkeJacobian

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Hull

/-!
# Admissible Scalings and Polyhedral Bouligand Jacobians

This module develops the admissible scaling masks, vertex Jacobians, and exact polyhedral
tangent-cone characterization of the Bouligand limiting Jacobian for ReLU feedforward networks
from Section 3.2 of Dominic Yang, Prasanna Balaprakash, and Sven Leyffer, *Modeling Design and
Control Problems Involving Neural Network Surrogates* (`arXiv:2111.10489v1`).

## Main declarations

* `Papers.arxiv_2111_10489.adjoint_scaledJacobianCLM_eq`.
* `Papers.arxiv_2111_10489.IsAdmissibleScaling`,
  `Papers.arxiv_2111_10489.isAdmissibleScaling_patternMask_of_subset`,
  `Papers.arxiv_2111_10489.admissibleJacobianMatrices`,
  `Papers.arxiv_2111_10489.admissibleJacobianCLMs`,
  `Papers.arxiv_2111_10489.vertexJacobianCLMs`,
  `Papers.arxiv_2111_10489.vertexJacobianCLMs_subset_admissibleJacobianCLMs`,
  `Papers.arxiv_2111_10489.finite_vertexJacobianCLMs`.
* `Papers.arxiv_2111_10489.bouligandJacobian_evalEuclidean_subset_vertexJacobianCLMs`,
  `Papers.arxiv_2111_10489.clarkeJacobian_evalEuclidean_subset_convexHull_vertexJacobianCLMs`,
  `Papers.arxiv_2111_10489.nonempty_ball_inter_activationRegion_of_nonempty`,
  `Papers.arxiv_2111_10489.bouligandJacobian_evalEuclidean_eq_vertexJacobianCLMs`.

## Source correspondence

* Section 3.2 (`embedded.tex`, lines 125–156), admissible scalings and limiting Jacobians:
  `IsAdmissibleScaling`, `admissibleJacobianMatrices`, `admissibleJacobianCLMs`,
  `vertexJacobianCLMs`, `bouligandJacobian_evalEuclidean_subset_vertexJacobianCLMs`,
  `nonempty_ball_inter_activationRegion_of_nonempty`,
  `bouligandJacobian_evalEuclidean_eq_vertexJacobianCLMs`.

## Formalization notes

None (see `Papers/arxiv_2111_10489/README.md#formalization-notes` for downstream
`` and stationarity results).
-/

public section

namespace Papers.arxiv_2111_10489

open Matrix Filter Set VariationalAnalysis
open scoped Topology NNReal InnerProductSpace RealInnerProductSpace Matrix

/-! ### 1. Admissible Scalings and Vertex Jacobians -/

section AdmissibleScalings

variable {L : ℕ} {width : Fin (L + 1) → ℕ}

/-- Adjoint of `scaledJacobianCLM net κ` acts by multiplication with `scaledJacobian net κ`. -/
theorem adjoint_scaledJacobianCLM_eq
    (net : FeedforwardNet L width) (κ : (l : Fin L) → Fin (width l.succ) → ℝ)
    (v : EuclideanSpace ℝ (Fin (width (Fin.last L)))) :
    (scaledJacobianCLM net κ).adjoint v = WithLp.toLp 2 (scaledJacobian net κ *ᵥ v.ofLp) := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_adjoint_eq_transpose_mulVec, euclideanCLMToMatrix_scaledJacobianCLM,
    Matrix.transpose_transpose, WithLp.ofLp_toLp]

/-- Admissible layer-neuron scaling factors $\kappa^\ell_i$: equal to `1` on $I^+(x)$, in `[0, 1]`
on $I^0(x)$, and equal to `0` on $I^-(x)$. -/
@[expose] def IsAdmissibleScaling (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) : Prop :=
  (∀ l i, ⟨l, i⟩ ∈ activeNeurons net x → κ l i = 1) ∧
    (∀ l i, ⟨l, i⟩ ∈ zeroNeurons net x → κ l i ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ l i, ⟨l, i⟩ ∈ inactiveNeurons net x → κ l i = 0)

/-- Definitional unfolding of `IsAdmissibleScaling`. -/
lemma isAdmissibleScaling_def (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) :
    IsAdmissibleScaling net x κ =
      ((∀ l i, ⟨l, i⟩ ∈ activeNeurons net x → κ l i = 1) ∧
        (∀ l i, ⟨l, i⟩ ∈ zeroNeurons net x → κ l i ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ l i, ⟨l, i⟩ ∈ inactiveNeurons net x → κ l i = 0)) := by rfl

@[grind =]
lemma isAdmissibleScaling_iff (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ)
    (κ : (l : Fin L) → Fin (width l.succ) → ℝ) :
    IsAdmissibleScaling net x κ ↔
      (∀ l i, ⟨l, i⟩ ∈ activeNeurons net x → κ l i = 1) ∧
        (∀ l i, ⟨l, i⟩ ∈ zeroNeurons net x → κ l i ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ l i, ⟨l, i⟩ ∈ inactiveNeurons net x → κ l i = 0) := by exact Iff.rfl

/-- Every binary pattern mask `patternMask N` with `I^+(x) ⊆ N ⊆ I^+(x) ∪ I^0(x)` is an
admissible scaling. -/
theorem isAdmissibleScaling_patternMask_of_subset (net : FeedforwardNet L width)
    {x : Fin (width 0) → ℝ} {N : Set ((l : Fin L) × Fin (width l.succ))}
    (hsub : activeNeurons net x ⊆ N)
    (hsup : N ⊆ activeNeurons net x ∪ zeroNeurons net x) :
    IsAdmissibleScaling net x (patternMask N) := by
  classical
  refine ⟨fun l i h ↦ patternMask_apply_of_mem (hsub h), fun l i _ ↦ ?_, fun l i h ↦ ?_⟩
  · by_cases hm : ⟨l, i⟩ ∈ N
    · rw [patternMask_apply_of_mem hm]; exact ⟨zero_le_one, le_rfl⟩
    · rw [patternMask_apply_of_notMem hm]; exact ⟨le_rfl, zero_le_one⟩
  · have hnm : ⟨l, i⟩ ∉ N := fun hm ↦ by
      rcases hsup hm with ha | hz
      · exact Set.disjoint_left.mp (disjoint_activeNeurons_inactiveNeurons net x) ha h
      · exact Set.disjoint_left.mp (disjoint_zeroNeurons_inactiveNeurons net x) hz h
    exact patternMask_apply_of_notMem hnm

/-- Set $S$ of factored Jacobian matrices $W^1 \mathrm{diag}(\kappa^1) \cdots
W^L \mathrm{diag}(\kappa^L)$ over admissible scalings. -/
def admissibleJacobianMatrices (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    Set (Matrix (Fin (width 0)) (Fin (width (Fin.last L))) ℝ) :=
  {M | ∃ κ, IsAdmissibleScaling net x κ ∧ M = scaledJacobian net κ}

/-- Definitional unfolding of `admissibleJacobianMatrices`. -/
lemma admissibleJacobianMatrices_def (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    admissibleJacobianMatrices net x =
      {M | ∃ κ, IsAdmissibleScaling net x κ ∧ M = scaledJacobian net κ} := by rfl

@[grind =]
lemma mem_admissibleJacobianMatrices_iff {net : FeedforwardNet L width}
    {x : Fin (width 0) → ℝ} {M : Matrix (Fin (width 0)) (Fin (width (Fin.last L))) ℝ} :
    M ∈ admissibleJacobianMatrices net x ↔
      ∃ κ, IsAdmissibleScaling net x κ ∧ M = scaledJacobian net κ := by exact Iff.rfl

/-- Operator-valued set $S_{\mathrm{CLM}}$ of factored continuous linear maps
`scaledJacobianCLM net κ` over admissible scalings. -/
@[expose] def admissibleJacobianCLMs (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (width 0)) →L[ℝ] EuclideanSpace ℝ (Fin (width (Fin.last L)))) :=
  {J | ∃ κ, IsAdmissibleScaling net x κ ∧ J = scaledJacobianCLM net κ}

/-- Definitional unfolding of `admissibleJacobianCLMs`. -/
lemma admissibleJacobianCLMs_def (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    admissibleJacobianCLMs net x =
      {J | ∃ κ, IsAdmissibleScaling net x κ ∧ J = scaledJacobianCLM net κ} := by rfl

@[grind =]
lemma mem_admissibleJacobianCLMs_iff {net : FeedforwardNet L width}
    {x : Fin (width 0) → ℝ}
    {J : EuclideanSpace ℝ (Fin (width 0)) →L[ℝ] EuclideanSpace ℝ (Fin (width (Fin.last L)))} :
    J ∈ admissibleJacobianCLMs net x ↔
      ∃ κ, IsAdmissibleScaling net x κ ∧ J = scaledJacobianCLM net κ := by exact Iff.rfl

/-- Vertex Jacobian operators `scaledJacobianCLM net (patternMask N)` over all patterns
$I^+(x) \subseteq N \subseteq I^+(x) \cup I^0(x)$. -/
@[expose] def vertexJacobianCLMs (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (width 0)) →L[ℝ] EuclideanSpace ℝ (Fin (width (Fin.last L)))) :=
  {J | ∃ N : Set ((l : Fin L) × Fin (width l.succ)),
    activeNeurons net x ⊆ N ∧ N ⊆ activeNeurons net x ∪ zeroNeurons net x ∧
      J = scaledJacobianCLM net (patternMask N)}

/-- Definitional unfolding of `vertexJacobianCLMs`. -/
lemma vertexJacobianCLMs_def (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    vertexJacobianCLMs net x =
      {J | ∃ N : Set ((l : Fin L) × Fin (width l.succ)),
        activeNeurons net x ⊆ N ∧ N ⊆ activeNeurons net x ∪ zeroNeurons net x ∧
          J = scaledJacobianCLM net (patternMask N)} := by rfl

@[grind =]
lemma mem_vertexJacobianCLMs_iff {net : FeedforwardNet L width} {x : Fin (width 0) → ℝ}
    {J : EuclideanSpace ℝ (Fin (width 0)) →L[ℝ] EuclideanSpace ℝ (Fin (width (Fin.last L)))} :
    J ∈ vertexJacobianCLMs net x ↔
      ∃ N : Set ((l : Fin L) × Fin (width l.succ)),
        activeNeurons net x ⊆ N ∧ N ⊆ activeNeurons net x ∪ zeroNeurons net x ∧
          J = scaledJacobianCLM net (patternMask N) := by exact Iff.rfl

/-- Every vertex Jacobian belongs to `admissibleJacobianCLMs net x`. -/
theorem vertexJacobianCLMs_subset_admissibleJacobianCLMs (net : FeedforwardNet L width)
    (x : Fin (width 0) → ℝ) :
    vertexJacobianCLMs net x ⊆ admissibleJacobianCLMs net x := by
  rintro _ ⟨N, hsub, hsup, rfl⟩
  exact ⟨patternMask N, isAdmissibleScaling_patternMask_of_subset net hsub hsup, rfl⟩

/-- `vertexJacobianCLMs net x` is finite. -/
theorem finite_vertexJacobianCLMs (net : FeedforwardNet L width) (x : Fin (width 0) → ℝ) :
    (vertexJacobianCLMs net x).Finite := by
  classical
  have hsub : vertexJacobianCLMs net x ⊆
      Set.range (fun N : Finset ((l : Fin L) × Fin (width l.succ)) ↦
        scaledJacobianCLM net (patternMask (N : Set _))) := by
    rintro _ ⟨N, _, _, rfl⟩
    refine ⟨Finset.univ.filter (fun p ↦ p ∈ N), ?_⟩
    refine congrArg (fun S ↦ scaledJacobianCLM net (patternMask S)) ?_
    ext p
    simp
  exact (Set.finite_range _).subset hsub

end AdmissibleScalings

/-! ### 2. Exact Bouligand and Clarke Jacobians via Polyhedral Tangent Cones -/

section PolyhedralClarke

variable {L : ℕ} {width : Fin (L + 1) → ℕ}

private lemma exists_nonempty_interior_of_finset_biUnion_eq_univ {E : Type*} [TopologicalSpace E]
    [Nonempty E] {ι : Type*} (F : Finset ι) (C : ι → Set E)
    (hclosed : ∀ i ∈ F, IsClosed (C i)) (hcov : (⋃ i ∈ F, C i) = Set.univ) :
    ∃ i ∈ F, (interior (C i)).Nonempty := by
  classical
  by_contra hnone
  push Not at hnone
  suffices h : ∀ G ⊆ F, IsOpen (⋂ i ∈ G, (C i)ᶜ) ∧ (⋂ i ∈ G, (C i)ᶜ).Nonempty by
    obtain ⟨v, hv⟩ := (h F Subset.rfl).2
    have hmem : v ∈ ⋃ i ∈ F, C i := hcov ▸ Set.mem_univ v
    rcases Set.mem_iUnion₂.1 hmem with ⟨i, hi, hvi⟩
    exact (Set.mem_iInter₂.1 hv i hi) hvi
  intro G hGF
  induction G using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
    exact ⟨isOpen_univ, ⟨Classical.arbitrary E, Set.mem_univ _⟩⟩
  | @insert a G ha ih =>
    have hGa : G ⊆ F := fun x hx ↦ hGF (Finset.mem_insert_of_mem hx)
    obtain ⟨hopen, v, hv⟩ := ih hGa
    have hca : IsClosed (C a) := hclosed a (hGF (Finset.mem_insert_self a G))
    have hne : ((⋂ i ∈ G, (C i)ᶜ) ∩ (C a)ᶜ).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : (⋂ i ∈ G, (C i)ᶜ) ⊆ C a := fun w hw ↦ by
        by_contra hnw
        exact Set.notMem_empty w (hempty ▸ (⟨hw, hnw⟩ : w ∈ (⋂ i ∈ G, (C i)ᶜ) ∩ (C a)ᶜ))
      have hint : (⋂ i ∈ G, (C i)ᶜ) ⊆ interior (C a) := interior_maximal hsub hopen
      rw [hnone a (hGF (Finset.mem_insert_self a G))] at hint
      exact hint hv
    refine ⟨?_, ?_⟩
    · simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left]
      exact hca.isOpen_compl.inter hopen
    · obtain ⟨w, hw1, hw2⟩ := hne
      refine ⟨w, ?_⟩
      simp only [Finset.mem_insert, Set.mem_iInter]
      rintro i (rfl | hi)
      · exact hw2
      · exact Set.mem_iInter₂.1 hw1 i hi

private lemma exists_radius_preAct_sign_preserved (net : FeedforwardNet L width)
    (x : EuclideanSpace ℝ (Fin (width 0))) :
    ∃ r > 0, ∀ z ∈ Metric.ball x r,
      activeNeurons net x.ofLp ⊆ activeNeurons net z.ofLp ∧
        activeNeurons net z.ofLp ⊆ activeNeurons net x.ofLp ∪ zeroNeurons net x.ofLp := by
  classical
  let U : (l : Fin L) × Fin (width l.succ) → Set (EuclideanSpace ℝ (Fin (width 0))) := fun p ↦
    if p ∈ activeNeurons net x.ofLp then {z | 0 < net.preAct z.ofLp p.1 p.2}
    else if p ∈ inactiveNeurons net x.ofLp then {z | net.preAct z.ofLp p.1 p.2 < 0}
    else Set.univ
  have hcont_pre : ∀ l i,
      Continuous (fun z : EuclideanSpace ℝ (Fin (width 0)) ↦ net.preAct z.ofLp l i) :=
    fun l i ↦ (continuous_apply i).comp ((net.continuous_preAct l).comp (PiLp.continuous_ofLp 2 _))
  have hU_open : IsOpen (⋂ p : (l : Fin L) × Fin (width l.succ), U p) := by
    refine isOpen_iInter_of_finite fun p ↦ ?_
    by_cases hp : p ∈ activeNeurons net x.ofLp
    · simp only [U, hp, ↓reduceIte]
      exact isOpen_lt continuous_const (hcont_pre p.1 p.2)
    · by_cases hpi : p ∈ inactiveNeurons net x.ofLp
      · simp only [U, hp, hpi, ↓reduceIte]
        exact isOpen_lt (hcont_pre p.1 p.2) continuous_const
      · simp only [U, hp, hpi, ↓reduceIte]
        exact isOpen_univ
  have hxU : x ∈ ⋂ p : (l : Fin L) × Fin (width l.succ), U p := by
    rw [Set.mem_iInter]
    intro p
    by_cases hp : p ∈ activeNeurons net x.ofLp
    · simp only [U, hp, ↓reduceIte, Set.mem_ofPred_eq]
      exact mem_activeNeurons_iff.mp hp
    · by_cases hpi : p ∈ inactiveNeurons net x.ofLp
      · simp only [U, hp, hpi, ↓reduceIte, Set.mem_ofPred_eq]
        exact mem_inactiveNeurons_iff.mp hpi
      · simp only [U, hp, hpi, ↓reduceIte, Set.mem_univ]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
  refine ⟨r, hr, fun z hz ↦ ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩⟩
  · have hzp := Set.mem_iInter.mp (hball hz) p
    simp only [U, hp, ↓reduceIte, Set.mem_ofPred_eq] at hzp
    exact hzp
  · by_contra hnot
    have hpi : p ∈ inactiveNeurons net x.ofLp := by
      rcases lt_trichotomy (net.preAct x.ofLp p.1 p.2) 0 with hlt | heq | hgt
      · exact hlt
      · exact False.elim (hnot (Or.inr heq))
      · exact False.elim (hnot (Or.inl hgt))
    have hna : p ∉ activeNeurons net x.ofLp := fun ha ↦
      Set.disjoint_left.mp (disjoint_activeNeurons_inactiveNeurons net x.ofLp) ha hpi
    have hzp := Set.mem_iInter.mp (hball hz) p
    simp only [U, hna, hpi, ↓reduceIte, Set.mem_ofPred_eq] at hzp
    exact (mem_activeNeurons_iff.mp hp).not_gt hzp

private def tangentConePoly (net : FeedforwardNet L width)
    (u : EuclideanSpace ℝ (Fin (width 0))) (B : Set ((l : Fin L) × Fin (width l.succ))) :
    Set (EuclideanSpace ℝ (Fin (width 0))) :=
  {v | (∀ l i, ⟨l, i⟩ ∈ B → patternPreAct net B u.ofLp l i = 0 →
      0 ≤ inner ℝ (patternPreActAffine net B l i).1 v) ∧
    (∀ l i, ⟨l, i⟩ ∉ B → patternPreAct net B u.ofLp l i = 0 →
      inner ℝ (patternPreActAffine net B l i).1 v ≤ 0)}

private lemma isClosed_tangentConePoly (net : FeedforwardNet L width)
    (u : EuclideanSpace ℝ (Fin (width 0))) (B : Set ((l : Fin L) × Fin (width l.succ))) :
    IsClosed (tangentConePoly net u B) := by
  have heq : tangentConePoly net u B =
      (⋂ l : Fin L, ⋂ i : Fin (width l.succ),
        ⋂ (_ : ⟨l, i⟩ ∈ B ∧ patternPreAct net B u.ofLp l i = 0),
          {v | 0 ≤ inner ℝ (patternPreActAffine net B l i).1 v}) ∩
      (⋂ l : Fin L, ⋂ i : Fin (width l.succ),
        ⋂ (_ : ⟨l, i⟩ ∉ B ∧ patternPreAct net B u.ofLp l i = 0),
          {v | inner ℝ (patternPreActAffine net B l i).1 v ≤ 0}) := by
    ext v
    simp only [tangentConePoly, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_imp]
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun l ↦ isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_le continuous_const (continuous_const.inner continuous_id)
  · refine isClosed_iInter fun l ↦ isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_le (continuous_const.inner continuous_id) continuous_const

private lemma iUnion_tangentConePoly_eq_univ (net : FeedforwardNet L width)
    (x u : EuclideanSpace ℝ (Fin (width 0))) {r : ℝ}
    (hpres : ∀ z ∈ Metric.ball x r,
      activeNeurons net x.ofLp ⊆ activeNeurons net z.ofLp ∧
        activeNeurons net z.ofLp ⊆ activeNeurons net x.ofLp ∪ zeroNeurons net x.ofLp)
    (hu : u ∈ Metric.ball x r)
    (F : Finset (Finset ((l : Fin L) × Fin (width l.succ))))
    (hF : ∀ B : Finset ((l : Fin L) × Fin (width l.succ)), B ∈ F ↔
      activeNeurons net x.ofLp ⊆ (B : Set _) ∧
        (B : Set _) ⊆ activeNeurons net x.ofLp ∪ zeroNeurons net x.ofLp)
    (Fu : Finset (Finset ((l : Fin L) × Fin (width l.succ))))
    (hFu : ∀ B, B ∈ Fu ↔ B ∈ F ∧ u ∈ closedPolyRegion net (B : Set _)) :
    (⋃ B ∈ Fu, tangentConePoly net u (B : Set _)) = Set.univ := by
  classical
  let U := Metric.ball x r ∩ ⋂ B ∈ F \ Fu, (closedPolyRegion net (B : Set _))ᶜ
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.inter (isOpen_biInter_finset fun B _ ↦
      (isClosed_closedPolyRegion net (B : Set _)).isOpen_compl)
  have huU : u ∈ U := by
    refine ⟨hu, Set.mem_iInter₂.mpr fun B hB ↦ ?_⟩
    simp only [Finset.mem_sdiff, hFu, not_and] at hB
    exact hB.2 hB.1
  obtain ⟨δ₀, hδ₀, hball_δ₀⟩ := Metric.isOpen_iff.mp hU_open u huU
  refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
  have hN : ∃ N : ℕ, ∀ n ≥ N, ((n : ℝ) + 1)⁻¹ * ‖v‖ < δ₀ := by
    obtain ⟨N, hN⟩ := exists_nat_gt (‖v‖ / δ₀)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn' : ‖v‖ / δ₀ < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n))
    rw [inv_mul_eq_div, div_lt_iff₀ hpos]
    exact (div_lt_iff₀' hδ₀).mp hn'
  obtain ⟨N, hN⟩ := hN
  let seq : ℕ → Finset ((l : Fin L) × Fin (width l.succ)) := fun k ↦
    (activeNeurons net (u + ((k + N : ℝ) + 1)⁻¹ • v).ofLp).toFinset
  have hseq_mem : ∀ k : ℕ, seq k ∈ Fu := by
    intro k
    let y := u + ((k + N : ℝ) + 1)⁻¹ • v
    have hlt : ((k + N : ℝ) + 1)⁻¹ * ‖v‖ < δ₀ := by
      simpa [Nat.cast_add] using hN (k + N) (Nat.le_add_left N k)
    have hy_δ₀ : y ∈ Metric.ball u δ₀ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg]
      · exact hlt
      · positivity
    have hyU := hball_δ₀ hy_δ₀
    have hy_set : (seq k : Set _) = activeNeurons net y.ofLp := Set.coe_toFinset _
    have hyF : seq k ∈ F := (hF _).mpr (hy_set ▸ hpres y hyU.1)
    have hyC : y ∈ closedPolyRegion net (seq k : Set _) :=
      hy_set ▸ mem_closedPolyRegion_activeNeurons net y
    by_contra hnot
    exact (Set.mem_iInter₂.mp hyU.2 (seq k) (Finset.mem_sdiff.mpr ⟨hyF, hnot⟩)) hyC
  let f : ℕ → {B : Finset ((l : Fin L) × Fin (width l.succ)) // B ∈ Fu} :=
    fun k ↦ ⟨seq k, hseq_mem k⟩
  obtain ⟨B₀, hBinf⟩ := Finite.exists_infinite_fiber f
  have hBinf' : (f ⁻¹' {B₀}).Infinite := Set.infinite_coe_iff.mp hBinf
  obtain ⟨k, hk_eq⟩ := hBinf'.nonempty
  have hseqk : seq k = B₀.1 := congrArg Subtype.val hk_eq
  have hyC := mem_closedPolyRegion_activeNeurons net (u + ((k + N : ℝ) + 1)⁻¹ • v)
  have hset : (seq k : Set _) = activeNeurons net (u + ((k + N : ℝ) + 1)⁻¹ • v).ofLp :=
    Set.coe_toFinset _
  rw [← hset, hseqk] at hyC
  refine Set.mem_iUnion₂.mpr ⟨B₀.1, B₀.2, ?_⟩
  let t : ℝ := ((k + N : ℝ) + 1)⁻¹
  have ht : 0 < t := by positivity
  refine ⟨fun l i hi h0 ↦ ?_, fun l i hi h0 ↦ ?_⟩
  · have hineq := (mem_closedPolyRegion_iff.mp hyC).1 l i hi
    rw [patternPreAct_eq_inner_sub, inner_add_right, inner_smul_right] at hineq
    rw [patternPreAct_eq_inner_sub] at h0
    have hsmul : 0 ≤ t * inner ℝ (patternPreActAffine net (B₀.1 : Set _) l i).1 v := by
      dsimp only [t]; linarith
    exact nonneg_of_mul_nonneg_right hsmul ht
  · have hineq := (mem_closedPolyRegion_iff.mp hyC).2 l i hi
    rw [patternPreAct_eq_inner_sub, inner_add_right, inner_smul_right] at hineq
    rw [patternPreAct_eq_inner_sub] at h0
    have hsmul : t * inner ℝ (patternPreActAffine net (B₀.1 : Set _) l i).1 v ≤ 0 := by
      dsimp only [t]; linarith
    by_contra hgt
    push Not at hgt
    linarith [mul_pos ht hgt]

private lemma eventuallyEq_patternEval_of_tangentConePoly (net : FeedforwardNet L width)
    (u : EuclideanSpace ℝ (Fin (width 0))) (B : Set ((l : Fin L) × Fin (width l.succ)))
    (huC : u ∈ closedPolyRegion net B) (v : EuclideanSpace ℝ (Fin (width 0)))
    (hv_cone : v ∈ tangentConePoly net u B) :
    (fun t : ℝ ↦ net.evalEuclidean (u + t • v)) =ᶠ[𝓝[≥] (0 : ℝ)]
      fun t : ℝ ↦ patternEvalEuclidean net B (u + t • v) := by
  have hall : ∀ p : (l : Fin L) × Fin (width l.succ), ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ),
      (p ∈ B → 0 ≤ patternPreAct net B (u + t • v).ofLp p.1 p.2) ∧
      (p ∉ B → patternPreAct net B (u + t • v).ofLp p.1 p.2 ≤ 0) := by
    intro ⟨l, i⟩
    have hcont : Continuous fun t : ℝ ↦ patternPreAct net B (u + t • v).ofLp l i :=
      (continuous_patternPreAct_euclidean net B l i).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    by_cases hp : ⟨l, i⟩ ∈ B
    · refine (?_ : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ),
          0 ≤ patternPreAct net B (u + t • v).ofLp l i).mono fun t ht ↦
        ⟨fun _ ↦ ht, fun hnot ↦ False.elim (hnot hp)⟩
      by_cases h0 : patternPreAct net B u.ofLp l i = 0
      · refine Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_
        rw [patternPreAct_eq_inner_sub, inner_add_right, inner_smul_right]
        have hu0 : inner ℝ (patternPreActAffine net B l i).1 u -
            (patternPreActAffine net B l i).2 = 0 := by
          rw [← patternPreAct_eq_inner_sub]; exact h0
        have hv0 := hv_cone.1 l i hp h0
        nlinarith [show (0 : ℝ) ≤ t from ht]
      · have hpos : 0 < patternPreAct net B u.ofLp l i :=
          lt_of_le_of_ne (huC.1 l i hp) (Ne.symm h0)
        have hopen : IsOpen {t : ℝ | 0 < patternPreAct net B (u + t • v).ofLp l i} :=
          isOpen_lt continuous_const hcont
        have hev : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ),
            0 < patternPreAct net B (u + t • v).ofLp l i :=
          nhdsWithin_le_nhds (hopen.mem_nhds (by simpa using hpos : (0 : ℝ) ∈ _))
        exact hev.mono fun _ ht ↦ ht.le
    · refine (?_ : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ),
          patternPreAct net B (u + t • v).ofLp l i ≤ 0).mono fun t ht ↦
        ⟨fun hmem ↦ False.elim (hp hmem), fun _ ↦ ht⟩
      by_cases h0 : patternPreAct net B u.ofLp l i = 0
      · refine Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_
        rw [patternPreAct_eq_inner_sub, inner_add_right, inner_smul_right]
        have hu0 : inner ℝ (patternPreActAffine net B l i).1 u -
            (patternPreActAffine net B l i).2 = 0 := by
          rw [← patternPreAct_eq_inner_sub]; exact h0
        have hv0 := hv_cone.2 l i hp h0
        nlinarith [show (0 : ℝ) ≤ t from ht]
      · have hneg : patternPreAct net B u.ofLp l i < 0 :=
          lt_of_le_of_ne (huC.2 l i hp) h0
        have hopen : IsOpen {t : ℝ | patternPreAct net B (u + t • v).ofLp l i < 0} :=
          isOpen_lt hcont continuous_const
        have hev : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ),
            patternPreAct net B (u + t • v).ofLp l i < 0 :=
          nhdsWithin_le_nhds (hopen.mem_nhds (by simpa using hneg : (0 : ℝ) ∈ _))
        exact hev.mono fun _ ht ↦ ht.le
  refine (Filter.eventually_all.mpr hall).mono fun t ht ↦ ?_
  exact evalEuclidean_eq_patternEval_of_mem_closedPolyRegion net
    (mem_closedPolyRegion_iff.mpr ⟨fun l i hi ↦ (ht ⟨l, i⟩).1 hi, fun l i hi ↦ (ht ⟨l, i⟩).2 hi⟩)

private lemma fderiv_mem_vertexJacobianCLMs_of_ball (net : FeedforwardNet L width)
    (x : EuclideanSpace ℝ (Fin (width 0))) {r : ℝ}
    (hpres : ∀ z ∈ Metric.ball x r,
      activeNeurons net x.ofLp ⊆ activeNeurons net z.ofLp ∧
        activeNeurons net z.ofLp ⊆ activeNeurons net x.ofLp ∪ zeroNeurons net x.ofLp)
    {u : EuclideanSpace ℝ (Fin (width 0))} (hu : u ∈ Metric.ball x r)
    (hdiff : DifferentiableAt ℝ net.evalEuclidean u) :
    fderiv ℝ net.evalEuclidean u ∈ vertexJacobianCLMs net x.ofLp := by
  classical
  let F : Finset (Finset ((l : Fin L) × Fin (width l.succ))) :=
    Finset.univ.filter fun B ↦
      activeNeurons net x.ofLp ⊆ (B : Set _) ∧
        (B : Set _) ⊆ activeNeurons net x.ofLp ∪ zeroNeurons net x.ofLp
  let Fu : Finset (Finset ((l : Fin L) × Fin (width l.succ))) :=
    F.filter fun B ↦ u ∈ closedPolyRegion net (B : Set _)
  have hcov : (⋃ B ∈ Fu, tangentConePoly net u (B : Set _)) = Set.univ :=
    iUnion_tangentConePoly_eq_univ net x u hpres hu F (by simp [F]) Fu (by simp [Fu])
  obtain ⟨B, hBFu, v₀, hv₀⟩ := exists_nonempty_interior_of_finset_biUnion_eq_univ
    Fu (fun B ↦ tangentConePoly net u (B : Set _))
    (fun B _ ↦ isClosed_tangentConePoly net u (B : Set _)) hcov
  obtain ⟨ρ, hρ, hball_ρ⟩ := Metric.isOpen_iff.mp isOpen_interior v₀ hv₀
  have huC : u ∈ closedPolyRegion net (B : Set _) := (Finset.mem_filter.mp hBFu).2
  have hBF : B ∈ F := (Finset.mem_filter.mp hBFu).1
  have hBsub : activeNeurons net x.ofLp ⊆ (B : Set _) := (Finset.mem_filter.mp hBF).2.1
  have hBsup : (B : Set _) ⊆ activeNeurons net x.ofLp ∪ zeroNeurons net x.ofLp :=
    (Finset.mem_filter.mp hBF).2.2
  have hderiv_ball : ∀ v ∈ Metric.ball v₀ ρ,
      fderiv ℝ net.evalEuclidean u v = scaledJacobianCLM net (patternMask (B : Set _)) v := by
    intro v hv
    have hagree := eventuallyEq_patternEval_of_tangentConePoly net u (B : Set _) huC v
      (interior_subset (hball_ρ hv))
    have hline : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
    have hd1 : HasDerivWithinAt (fun t : ℝ ↦ net.evalEuclidean (u + t • v))
        (fderiv ℝ net.evalEuclidean u v) (Set.Ici 0) 0 := by
      have hfu :
          HasFDerivAt net.evalEuclidean (fderiv ℝ net.evalEuclidean u) (u + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
      exact (hfu.comp_hasDerivAt 0 hline).hasDerivWithinAt
    have hlin : (fun t : ℝ ↦ patternEvalEuclidean net (B : Set _) (u + t • v)) =
        fun t : ℝ ↦ patternEvalEuclidean net (B : Set _) u +
          t • scaledJacobianCLM net (patternMask (B : Set _)) v := by
      ext t j
      simp only [patternEvalEuclidean_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change patternEval net (B : Set _) (u + t • v).ofLp j =
        patternEval net (B : Set _) u.ofLp j +
          t * (scaledJacobianCLM net (patternMask (B : Set _)) v).ofLp j
      simp only [patternEval_def]
      rw [scaledEval_eq_transpose_mulVec_add net (patternMask (B : Set _)) (u + t • v).ofLp,
        scaledEval_eq_transpose_mulVec_add net (patternMask (B : Set _)) u.ofLp]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofLp_scaledJacobianCLM_apply]
      ring
    have hd2 : HasDerivWithinAt (fun t : ℝ ↦ patternEvalEuclidean net (B : Set _) (u + t • v))
        (scaledJacobianCLM net (patternMask (B : Set _)) v) (Set.Ici 0) 0 := by
      rw [hlin]
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const
        (scaledJacobianCLM net (patternMask (B : Set _)) v)).const_add
        (patternEvalEuclidean net (B : Set _) u)).hasDerivWithinAt
    have hd1' : HasDerivWithinAt (fun t : ℝ ↦ patternEvalEuclidean net (B : Set _) (u + t • v))
        (fderiv ℝ net.evalEuclidean u v) (Set.Ici 0) 0 :=
      hd1.congr_of_eventuallyEq hagree.symm (hagree.eq_of_nhdsWithin le_rfl).symm
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd1' hd2
  refine ⟨(B : Set _), hBsub, hBsup, ?_⟩
  ext w j
  let s : ℝ := if w = 0 then 1 else ρ / (2 * (‖w‖ + 1))
  have hs : 0 < s := by
    by_cases hw : w = 0
    · simp [s, hw]
    · simp only [s, hw, ↓reduceIte]; positivity
  have hv₀_mem : v₀ ∈ Metric.ball v₀ ρ := Metric.mem_ball_self hρ
  have hvs_mem : v₀ + s • w ∈ Metric.ball v₀ ρ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    by_cases hw : w = 0
    · simp [hw, hρ]
    · simp only [s, hw, ↓reduceIte]
      have hlt : ‖w‖ < 2 * (‖w‖ + 1) := by linarith [norm_nonneg w]
      calc (ρ / (2 * (‖w‖ + 1))) * ‖w‖ = ρ * (‖w‖ / (2 * (‖w‖ + 1))) := by ring
        _ < ρ * 1 := by gcongr; exact (div_lt_one (by positivity)).mpr hlt
        _ = ρ := mul_one ρ
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin (width (Fin.last L))) ↦ z j)
    (hderiv_ball v₀ hv₀_mem)
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin (width (Fin.last L))) ↦ z j)
    (hderiv_ball (v₀ + s • w) hvs_mem)
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
  rw [h0] at h1
  have hsmul : s * ((fderiv ℝ net.evalEuclidean u w) j) =
      s * ((scaledJacobianCLM net (patternMask (B : Set _)) w) j) := by linarith
  exact mul_left_cancel₀ hs.ne' hsmul

/-- Unconditionally, every Bouligand limiting Jacobian of `net.evalEuclidean` at `x` is a vertex
Jacobian `scaledJacobianCLM net (patternMask N)` with `I^+(x) ⊆ N ⊆ I^+(x) ∪ I^0(x)`. -/
theorem bouligandJacobian_evalEuclidean_subset_vertexJacobianCLMs (net : FeedforwardNet L width)
    (x : EuclideanSpace ℝ (Fin (width 0))) :
    bouligandJacobian net.evalEuclidean x ⊆ vertexJacobianCLMs net x.ofLp := by
  rintro M ⟨u, hux, hud, huf⟩
  obtain ⟨r, hr, hpres⟩ := exists_radius_preAct_sign_preserved net x
  have hev : ∀ᶠ k in atTop, fderiv ℝ net.evalEuclidean (u k) ∈ vertexJacobianCLMs net x.ofLp :=
    (hux.eventually (Metric.ball_mem_nhds x hr)).mono fun k hk ↦
      fderiv_mem_vertexJacobianCLMs_of_ball net x hpres hk (hud k)
  exact (finite_vertexJacobianCLMs net x.ofLp).isClosed.mem_of_tendsto huf hev

/-- Unconditionally,
`clarkeJacobian net.evalEuclidean x ⊆ convexHull ℝ (vertexJacobianCLMs net x)`. -/
theorem clarkeJacobian_evalEuclidean_subset_convexHull_vertexJacobianCLMs
    (net : FeedforwardNet L width) (x : EuclideanSpace ℝ (Fin (width 0))) :
    clarkeJacobian net.evalEuclidean x ⊆ convexHull ℝ (vertexJacobianCLMs net x.ofLp) :=
  convexHull_mono (bouligandJacobian_evalEuclidean_subset_vertexJacobianCLMs net x)

/-- Star-shapedness from `x`: if the activation region $R(I^+(x) \cup N)$ is nonempty (for
`N ⊆ I^0(x)`), then it intersects every open ball `Metric.ball x δ` (`δ > 0`). -/
theorem nonempty_ball_inter_activationRegion_of_nonempty (net : FeedforwardNet L width)
    (x : EuclideanSpace ℝ (Fin (width 0))) {N : Set ((l : Fin L) × Fin (width l.succ))}
    (hN : N ⊆ zeroNeurons net x.ofLp)
    (hne : (activationRegion net (activeNeurons net x.ofLp ∪ N)).Nonempty)
    {δ : ℝ} (hδ : 0 < δ) :
    (Metric.ball x δ ∩ activationRegion net (activeNeurons net x.ofLp ∪ N)).Nonempty := by
  obtain ⟨z, hz⟩ := hne
  let M := activeNeurons net x.ofLp ∪ N
  have hsub : activeNeurons net x.ofLp ⊆ M := Set.subset_union_left
  have hsup : M ⊆ activeNeurons net x.ofLp ∪ zeroNeurons net x.ofLp :=
    Set.union_subset_union_right _ hN
  let t : ℝ := min 1 (δ / (2 * (‖z - x‖ + 1)))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ (by positivity))
  have ht_le : t ≤ 1 := min_le_left _ _
  let w : EuclideanSpace ℝ (Fin (width 0)) := (1 - t) • x + t • z
  refine ⟨w, ?_, mem_activationRegion_iff.mpr ⟨fun l i hli ↦ ?_, fun l i hli ↦ ?_⟩⟩
  · rw [Metric.mem_ball, dist_eq_norm, show w - x = t • (z - x) by
        dsimp only [w]; rw [sub_smul, one_smul, smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht_bound : t ≤ δ / (2 * (‖z - x‖ + 1)) := min_le_right _ _
    have hlt : ‖z - x‖ < 2 * (‖z - x‖ + 1) := by linarith [norm_nonneg (z - x)]
    calc t * ‖z - x‖ ≤ (δ / (2 * (‖z - x‖ + 1))) * ‖z - x‖ :=
          mul_le_mul_of_nonneg_right ht_bound (norm_nonneg _)
      _ = δ * (‖z - x‖ / (2 * (‖z - x‖ + 1))) := by ring
      _ < δ * 1 := by gcongr; exact (div_lt_one (by positivity)).mpr hlt
      _ = δ := mul_one δ
  · have haff : patternPreAct net M w.ofLp l i =
        (1 - t) * patternPreAct net M x.ofLp l i + t * patternPreAct net M z.ofLp l i := by
      simp only [patternPreAct_eq_inner_sub, w, inner_add_right, inner_smul_right]
      ring
    have hx_eq : patternPreAct net M x.ofLp l i = net.preAct x.ofLp l i := by
      rw [patternPreAct_eq_preAct_of_subset net hsub hsup l]
    have hx_nonneg : 0 ≤ patternPreAct net M x.ofLp l i := by
      rw [hx_eq]
      rcases hli with ha | hn
      · exact (mem_activeNeurons_iff.mp ha).le
      · exact (mem_zeroNeurons_iff.mp (hN hn)).symm.le
    have hz_pos : 0 < patternPreAct net M z.ofLp l i := hz.1 l i hli
    rw [haff]
    nlinarith
  · have haff : patternPreAct net M w.ofLp l i =
        (1 - t) * patternPreAct net M x.ofLp l i + t * patternPreAct net M z.ofLp l i := by
      simp only [patternPreAct_eq_inner_sub, w, inner_add_right, inner_smul_right]
      ring
    have hx_eq : patternPreAct net M x.ofLp l i = net.preAct x.ofLp l i := by
      rw [patternPreAct_eq_preAct_of_subset net hsub hsup l]
    have hx_nonpos : patternPreAct net M x.ofLp l i ≤ 0 := by
      rw [hx_eq]
      by_contra hlt
      exact hli (Or.inl (mem_activeNeurons_iff.mpr (lt_of_not_ge hlt)))
    have hz_neg : patternPreAct net M z.ofLp l i < 0 := hz.2 l i hli
    rw [haff]
    nlinarith

/-- Whenever `R(I^+(x) ∪ M)` is nonempty for every `M ⊆ I^0(x)`, the Bouligand limiting Jacobian
`bouligandJacobian net.evalEuclidean x` equals `vertexJacobianCLMs net x.ofLp`. -/
theorem bouligandJacobian_evalEuclidean_eq_vertexJacobianCLMs (net : FeedforwardNet L width)
    (x : EuclideanSpace ℝ (Fin (width 0)))
    (hreg : ∀ M ⊆ zeroNeurons net x.ofLp,
      (activationRegion net (activeNeurons net x.ofLp ∪ M)).Nonempty) :
    bouligandJacobian net.evalEuclidean x = vertexJacobianCLMs net x.ofLp := by
  refine subset_antisymm (bouligandJacobian_evalEuclidean_subset_vertexJacobianCLMs net x) ?_
  rintro _ ⟨N, hsub, hsup, rfl⟩
  let M := N ∩ zeroNeurons net x.ofLp
  have hMsub : M ⊆ zeroNeurons net x.ofLp := Set.inter_subset_right
  have hNeq : activeNeurons net x.ofLp ∪ M = N := by
    ext p
    simp only [Set.mem_union, Set.mem_inter_iff, M]
    constructor
    · rintro (ha | ⟨hn, _⟩)
      · exact hsub ha
      · exact hn
    · intro hn
      rcases hsup hn with ha | hz
      · exact Or.inl ha
      · exact Or.inr ⟨hn, hz⟩
  choose u hu_ball hu_reg using fun k : ℕ ↦
    nonempty_ball_inter_activationRegion_of_nonempty net x hMsub (hreg M hMsub)
      (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)
  have hu_lim : Tendsto u atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk_lt : ((k : ℝ) + 1)⁻¹ < ε := by
      rw [inv_eq_one_div, div_lt_iff₀ hk_pos, mul_comm]
      calc (1 : ℝ) < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
        _ ≤ ((k : ℝ) + 1) * ε := by
          gcongr
          linarith [show (K : ℝ) ≤ k by exact_mod_cast hk]
    exact (Metric.mem_ball.mp (hu_ball k)).trans hk_lt
  have hud : ∀ k : ℕ, DifferentiableAt ℝ net.evalEuclidean (u k) := fun k ↦
    (hasFDerivAt_evalEuclidean_of_mem_activationRegion net (hNeq ▸ hu_reg k)).differentiableAt
  have huf : Tendsto (fun k ↦ fderiv ℝ net.evalEuclidean (u k)) atTop
      (𝓝 (scaledJacobianCLM net (patternMask N))) := by
    refine tendsto_const_nhds.congr fun k ↦ ?_
    exact (fderiv_evalEuclidean_of_mem_activationRegion net (hNeq ▸ hu_reg k)).symm
  exact ⟨u, hu_lim, hud, huf⟩

end PolyhedralClarke

end Papers.arxiv_2111_10489
