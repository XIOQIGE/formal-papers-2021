module

/- Source paper attribution (adapted work):
   Authors: Mohamed Amouch, Otmane Benchiheb.
   Title: "Codiskcyclic sets of operators on complex topological vector spaces",
   arXiv:2102.12174 (v1), https://arxiv.org/abs/2102.12174.
   Copyright © 2021 Mohamed Amouch, Otmane Benchiheb, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (see Section 5 disclaimer of warranties).
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2102_12174.Basic

import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.CountableInter
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Bases

/-!
# Codisk Transitivity, Density of Codiskcyclic Vectors, and the Codiskcyclicity Criterion

This module formalizes codisk transitivity of sets of continuous linear operators, preservation
under quasi-similarity and similarity, sequential and zero-neighborhood characterizations on
complex seminormed spaces, the Birkhoff-type equivalence with dense codiskcyclic vectors on
second-countable Baire complex topological vector spaces, the factorization equivalence between
codiskcyclicity and codisk transitivity, and the Criterion of Codiskcyclicity from Section 3
(lines 336–473 and 648–685) of Mohamed Amouch and Otmane Benchiheb, *Codiskcyclic sets of operators
on complex topological vector spaces* (`arXiv:2102.12174v1`).

## Main declarations

- `Papers.«arxiv-2102.12174».IsCodiskTransitiveSet`,
  `Papers.«arxiv-2102.12174».IsCodiskTransitiveCLM`: codisk transitivity for operator sets and
  single operators, bridged to `powersSet` and `IsTopologicallyTransitive`.
- `Papers.«arxiv-2102.12174».allRankOneSet`, `Papers.«arxiv-2102.12174».indexedRankOneSet`:
  codisk transitive rank-one families on nontrivial Hausdorff locally convex spaces.
- `Papers.«arxiv-2102.12174».AreQuasiSimilar.isCodiskTransitiveSet`,
  `Papers.«arxiv-2102.12174».AreSimilar.isCodiskTransitiveSet_iff`,
  `Papers.«arxiv-2102.12174».isCodiskTransitiveSet_tfae`: quasi-similarity invariance and
  seminormed equivalences.
- `Papers.«arxiv-2102.12174».dense_codiskcyclicVectors_iff_isCodiskTransitiveSet`,
  `Papers.«arxiv-2102.12174».IsCodiskTransitiveSet.isCodiskcyclicSet`: Birkhoff-type equivalence
  on Baire spaces.
- `Papers.«arxiv-2102.12174».IsCodiskcyclicSet.isCodiskTransitiveSet_of_forall_ne_exists_comp`,
  `Papers.«arxiv-2102.12174».isCodiskcyclicSet_iff_isCodiskTransitiveSet_of_forall_ne_exists_comp`,
  `Papers.«arxiv-2102.12174».finitelySupportedComplexSeq`,
  `Papers.«arxiv-2102.12174».bilateralShiftSet`: factorization equivalence and non-Baire sharpness
  counterexample.
- `Papers.«arxiv-2102.12174».SatisfiesCodiskcyclicityCriterion`,
  `Papers.«arxiv-2102.12174».SatisfiesCodiskcyclicityCriterionCLM`: the Criterion of
  Codiskcyclicity and its transitivity and codiskcyclicity consequences.

## Source correspondence

Corresponds to Section 3 (`main.tex`, lines 336–473 and 648–685, `arXiv:2102.12174v1`):

- Definition 3.1 (`main.tex`, lines 341–344):
  `Papers.«arxiv-2102.12174».IsCodiskTransitiveSet`,
  `Papers.«arxiv-2102.12174».clm_image_smul_eq_smul_image`,
  `Papers.«arxiv-2102.12174».isCodiskTransitiveSet_iff_smul_image`,
  `Papers.«arxiv-2102.12174».IsCodiskTransitiveSet.mono`,
  `Papers.«arxiv-2102.12174».IsCodiskTransitiveSet.nonempty`.
- Remark 3.2 (`main.tex`, lines 346–350):
  `Papers.«arxiv-2102.12174».IsCodiskTransitiveCLM`,
  `Papers.«arxiv-2102.12174».isCodiskTransitiveCLM_iff_isCodiskTransitiveSet_powersSet`,
  `Papers.«arxiv-2102.12174».IsTopologicallyTransitive.isCodiskTransitiveCLM`.
- Example 3.3 (`main.tex`, lines 352–363):
  `Papers.«arxiv-2102.12174».allRankOneSet`,
  `Papers.«arxiv-2102.12174».indexedRankOneSet`,
  `Papers.«arxiv-2102.12174».indexedRankOneSet_subset_allRankOneSet`,
  `Papers.«arxiv-2102.12174».isCodiskTransitiveSet_indexedRankOneSet_of_norm_le_one`,
  `Papers.«arxiv-2102.12174».exists_indexedRankOneSet_apply_eq_inv_two`,
  `Papers.«arxiv-2102.12174».isCodiskTransitiveSet_allRankOneSet`.
- Proposition 3.4 (`main.tex`, lines 368–376):
  `Papers.«arxiv-2102.12174».AreQuasiSimilar.isCodiskTransitiveSet`,
  `Papers.«arxiv-2102.12174».AreSimilar.isCodiskTransitiveSet_iff`.
- Theorem 3.5 (`main.tex`, lines 389–416):
  `Papers.«arxiv-2102.12174».isCodiskTransitiveSet_iff_forall_nhds_zero`,
  `Papers.«arxiv-2102.12174».isCodiskTransitiveSet_iff_forall_exists_seq_tendsto`,
  `Papers.«arxiv-2102.12174».isCodiskTransitiveSet_tfae`.
- Theorem 3.6 (`main.tex`, lines 425–447):
  `Papers.«arxiv-2102.12174».IsCodiskTransitiveSet.of_dense_codiskcyclicVectors`,
  `Papers.«arxiv-2102.12174».IsCodiskTransitiveSet.residual_codiskcyclicVectors`,
  `Papers.«arxiv-2102.12174».IsCodiskTransitiveSet.dense_codiskcyclicVectors`,
  `Papers.«arxiv-2102.12174».dense_codiskcyclicVectors_iff_isCodiskTransitiveSet`,
  `Papers.«arxiv-2102.12174».IsCodiskTransitiveSet.isCodiskcyclicSet`.
- Theorem 3.7 (`main.tex`, lines 452–471):
  `Papers.«arxiv-2102.12174».IsCodiskcyclicSet.isCodiskTransitiveSet_of_forall_ne_exists_comp`,
  `Papers.«arxiv-2102.12174».isCodiskcyclicSet_iff_isCodiskTransitiveSet_of_forall_ne_exists_comp`,
  `Papers.«arxiv-2102.12174».finitelySupportedComplexSeq`,
  `Papers.«arxiv-2102.12174».bilateralShiftCLM`,
  `Papers.«arxiv-2102.12174».bilateralShiftSet`,
  `Papers.«arxiv-2102.12174».forall_ne_exists_comp_bilateralShiftSet`,
  `Papers.«arxiv-2102.12174».isCodiskTransitiveSet_bilateralShiftSet`,
  `Papers.«arxiv-2102.12174».not_isCodiskcyclicSet_bilateralShiftSet`,
  `Papers.«arxiv-2102.12174».not_baireSpace_finitelySupportedComplexSeq`.
- Definition 3.20 (`main.tex`, lines 651–660):
  `Papers.«arxiv-2102.12174».SatisfiesCodiskcyclicityCriterion`,
  `Papers.«arxiv-2102.12174».satisfiesCodiskcyclicityCriterion_iff_total`.
- Remark 3.21 (`main.tex`, lines 662–666):
  `Papers.«arxiv-2102.12174».SatisfiesCodiskcyclicityCriterionCLM`,
  `Papers.«arxiv-2102.12174».satisfiesCodiskcyclicityCriterionCLM_iff_powersSet`.
- Theorem 3.22 (`main.tex`, lines 668–684):
  `Papers.«arxiv-2102.12174».SatisfiesCodiskcyclicityCriterion.isCodiskTransitiveSet`,
  `Papers.«arxiv-2102.12174».SatisfiesCodiskcyclicityCriterion.dense_codiskcyclicVectors`,
  `Papers.«arxiv-2102.12174».SatisfiesCodiskcyclicityCriterion.isCodiskcyclicSet`,
  `Papers.«arxiv-2102.12174».SatisfiesCodiskcyclicityCriterionCLM.isCodiskTransitiveCLM`,
  `Papers.«arxiv-2102.12174».SatisfiesCodiskcyclicityCriterionCLM.isCodiskcyclicCLM`.

## Formalization notes

- **Theorem 3.7 (`arXiv:2102.12174v1`, lines 452–471) — statement discrepancy in
  omitted Baire and second-countability hypotheses**: Under pairwise factorization
  ($\forall T, S \in \Gamma,\, T \ne S \implies \exists A \in \Gamma,\, T = A S$), the forward
  implication $(i) \Rightarrow (ii)$ (codiskcyclic $\implies$ codisk transitive) holds on every
  Hausdorff complex topological vector space without Baire or countability hypotheses
  (`Papers.«arxiv-2102.12174».IsCodiskcyclicSet.isCodiskTransitiveSet_of_forall_ne_exists_comp`;
  note that lines 462–470 swap the labels $(i) \Rightarrow (ii)$ and $(ii) \Rightarrow (i)$ and
  apply factorization without checking $T \ne S$ concurrently with $|\alpha| \ge |\beta|$).
  Conversely, $(ii) \Rightarrow (i)$ (for which line 462 cites Theorem 3.6) requires a
  second-countable Baire space: on $c_{00}(\mathbb{Z}) \subseteq \mathbb{C}^{\mathbb{Z}}$
  (`Papers.«arxiv-2102.12174».finitelySupportedComplexSeq`),
  `Papers.«arxiv-2102.12174».bilateralShiftSet` satisfies pairwise factorization and codisk
  transitivity yet admits no codiskcyclic vector
  (`Papers.«arxiv-2102.12174».not_isCodiskcyclicSet_bilateralShiftSet`). Including
  second-countability and Baire regularity restores the equivalence (see
  `Papers.«arxiv-2102.12174».isCodiskcyclicSet_iff_isCodiskTransitiveSet_of_forall_ne_exists_comp`).
- **Example 3.3 (`arXiv:2102.12174v1`, lines 352–363) — formalization note**: On a
  nontrivial Hausdorff locally convex complex topological vector space $X$, Hahn-Banach separation
  yields functionals $f_y$ with $f_y(y) = 2^{-1} \in (0, 1)$ for all $y \ne 0$, making both
  `Papers.«arxiv-2102.12174».indexedRankOneSet` and `Papers.«arxiv-2102.12174».allRankOneSet`
  codisk transitive via $y \in U \setminus \{0\}$ and $x \in V$
  (`Papers.«arxiv-2102.12174».exists_indexedRankOneSet_apply_eq_inv_two`,
  `Papers.«arxiv-2102.12174».isCodiskTransitiveSet_allRankOneSet`).
-/

@[expose] public section

namespace Papers.arxiv_2102_12174

open Dynamics
open scoped Pointwise

noncomputable section

section Defs

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]

/-- A set of continuous linear operators $\Gamma \subseteq X \to_L[\mathbb{C}] X$ is codisk
transitive if for all nonempty open $U, V \subseteq X$, there exist $\alpha \in \mathbb{U}$ and
$T \in \Gamma$ with $T(\alpha \cdot U) \cap V$ nonempty. -/
def IsCodiskTransitiveSet (Γ : Set (X →L[ℂ] X)) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ α ∈ codisk, ∃ T ∈ Γ, (T '' (α • U) ∩ V).Nonempty

lemma isCodiskTransitiveSet_def (Γ : Set (X →L[ℂ] X)) :
    IsCodiskTransitiveSet Γ = (∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ α ∈ codisk, ∃ T ∈ Γ, (T '' (α • U) ∩ V).Nonempty) := rfl

@[simp, grind =]
lemma isCodiskTransitiveSet_iff {Γ : Set (X →L[ℂ] X)} :
    IsCodiskTransitiveSet Γ ↔ ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ α ∈ codisk, ∃ T ∈ Γ, (T '' (α • U) ∩ V).Nonempty := Iff.rfl

/-- By $\mathbb{C}$-linearity of $T$, $T(\alpha \cdot U) = \alpha \cdot T(U)$. -/
lemma clm_image_smul_eq_smul_image (T : X →L[ℂ] X) (α : ℂ) (U : Set X) :
    T '' (α • U) = α • (T '' U) := by
  ext y; simp only [Set.mem_image, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨x, hxU, rfl⟩, rfl⟩; exact ⟨T x, ⟨x, hxU, rfl⟩, (map_smul T α x).symm⟩
  · rintro ⟨_, ⟨x, hxU, rfl⟩, rfl⟩; exact ⟨α • x, ⟨x, hxU, rfl⟩, map_smul T α x⟩

/-- Characterization of `Papers.«arxiv-2102.12174».IsCodiskTransitiveSet` via
$\alpha \cdot T(U) \cap V$. -/
theorem isCodiskTransitiveSet_iff_smul_image {Γ : Set (X →L[ℂ] X)} :
    IsCodiskTransitiveSet Γ ↔ ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ α ∈ codisk, ∃ T ∈ Γ, ((α • (T '' U)) ∩ V).Nonempty := by
  simp only [isCodiskTransitiveSet_iff, clm_image_smul_eq_smul_image]

/-- Monotonicity of `Papers.«arxiv-2102.12174».IsCodiskTransitiveSet` with respect to operator-set
inclusion. -/
theorem IsCodiskTransitiveSet.mono {Γ₁ Γ₂ : Set (X →L[ℂ] X)} (h : Γ₁ ⊆ Γ₂)
    (hΓ₁ : IsCodiskTransitiveSet Γ₁) : IsCodiskTransitiveSet Γ₂ := fun U V hU hUne hV hVne ↦ by
  obtain ⟨α, hα, T, hT, hne⟩ := isCodiskTransitiveSet_iff.mp hΓ₁ U V hU hUne hV hVne
  exact ⟨α, hα, T, h hT, hne⟩

/-- Every codisk transitive set of operators on a complex topological module is nonempty. -/
lemma IsCodiskTransitiveSet.nonempty {Γ : Set (X →L[ℂ] X)} (hΓ : IsCodiskTransitiveSet Γ) :
    Γ.Nonempty := by
  have hne : (Set.univ : Set X).Nonempty := ⟨0, Set.mem_univ 0⟩
  obtain ⟨_, _, T, hT, _⟩ :=
    isCodiskTransitiveSet_iff.mp hΓ Set.univ Set.univ isOpen_univ hne isOpen_univ hne
  exact ⟨T, hT⟩

/-- A single continuous linear operator $T : X \to_L[\mathbb{C}] X$ is codisk transitive if for all
nonempty open $U, V \subseteq X$, there exist $\alpha \in \mathbb{U}$ and $n \in \mathbb{N}$ with
$(T^n)(\alpha \cdot U) \cap V$ nonempty. -/
def IsCodiskTransitiveCLM (T : X →L[ℂ] X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ α ∈ codisk, ∃ n : ℕ, ((T ^ n) '' (α • U) ∩ V).Nonempty

lemma isCodiskTransitiveCLM_def (T : X →L[ℂ] X) :
    IsCodiskTransitiveCLM T = (∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ α ∈ codisk, ∃ n : ℕ, ((T ^ n) '' (α • U) ∩ V).Nonempty) := rfl

@[simp, grind =]
lemma isCodiskTransitiveCLM_iff {T : X →L[ℂ] X} :
    IsCodiskTransitiveCLM T ↔ ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ α ∈ codisk, ∃ n : ℕ, ((T ^ n) '' (α • U) ∩ V).Nonempty := Iff.rfl

/-- A continuous linear operator $T : X \to_L[\mathbb{C}] X$ is codisk transitive if and only if
`powersSet T` is a codisk transitive set of operators. -/
theorem isCodiskTransitiveCLM_iff_isCodiskTransitiveSet_powersSet (T : X →L[ℂ] X) :
    IsCodiskTransitiveCLM T ↔ IsCodiskTransitiveSet (powersSet T) := by
  rw [isCodiskTransitiveCLM_iff, isCodiskTransitiveSet_iff]
  refine forall₄_congr fun U V _ _ ↦ forall₂_congr fun _ _ ↦ exists_congr fun α ↦
    and_congr_right fun _ ↦ ⟨fun ⟨n, hne⟩ ↦ ⟨T ^ n, mem_powersSet_iff.mpr ⟨n, rfl⟩, hne⟩, ?_⟩
  rintro ⟨S, hS, hne⟩; obtain ⟨n, rfl⟩ := mem_powersSet_iff.mp hS; exact ⟨n, hne⟩

/-- Every topologically transitive continuous linear operator $T : X \to_L[\mathbb{C}] X$ is codisk
transitive. -/
theorem IsTopologicallyTransitive.isCodiskTransitiveCLM {T : X →L[ℂ] X}
    (hT : IsTopologicallyTransitive (⇑T)) : IsCodiskTransitiveCLM T := by
  rw [isTopologicallyTransitive_clm_iff] at hT; rw [isCodiskTransitiveCLM_iff]
  intro U V hU hUne hV hVne
  obtain ⟨n, hne⟩ := hT U V hU hUne hV hVne
  exact ⟨1, one_mem_codisk, n, by rwa [one_smul]⟩

end Defs

section RankOneTransitivity

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [ContinuousSMul ℂ X]

private lemma exists_ne_zero_mem_of_isOpen [Nontrivial X] {U : Set X}
    (hU : IsOpen U) (hUne : U.Nonempty) : ∃ y ∈ U, y ≠ 0 := by
  obtain ⟨u, hu⟩ := hUne
  rcases ne_or_eq u 0 with hne | rfl
  · exact ⟨u, hu, hne⟩
  · obtain ⟨z, hz⟩ := exists_ne (0 : X)
    have hnhds : (fun c : ℂ ↦ c • z) ⁻¹' U ∈ nhds (0 : ℂ) :=
      (hU.preimage (continuous_id.smul continuous_const)).mem_nhds (by simpa using hu)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let c : ℂ := ((ε / 2 : ℝ) : ℂ)
    have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hc_ball : c ∈ Metric.ball (0 : ℂ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    exact ⟨c • z, hball hc_ball, fun h0 ↦ hz (by rw [← inv_smul_smul₀ hc_ne z, h0, smul_zero])⟩

variable (X) in
/-- The set $\{T_{f, x} \mid f \in X \to_L[\mathbb{C}] \mathbb{C},\, x \in X,\, f \ne 0\}$ of all
rank-one operators $z \mapsto f(z) \cdot x$ associated with nonzero continuous functionals. -/
def allRankOneSet : Set (X →L[ℂ] X) :=
  {T : X →L[ℂ] X | ∃ (f : X →L[ℂ] ℂ) (x : X), f ≠ 0 ∧ T = rankOneCLM f x}

variable (X) in
lemma allRankOneSet_def : allRankOneSet X =
    {T : X →L[ℂ] X | ∃ (f : X →L[ℂ] ℂ) (x : X), f ≠ 0 ∧ T = rankOneCLM f x} := rfl

@[simp, grind =]
lemma mem_allRankOneSet_iff {T : X →L[ℂ] X} :
    T ∈ allRankOneSet X ↔ ∃ (f : X →L[ℂ] ℂ) (x : X), f ≠ 0 ∧ T = rankOneCLM f x := Iff.rfl

/-- Given $f : X \to (X \to_L[\mathbb{C}] \mathbb{C})$, the indexed rank-one operator set
$\{T_{f_y, x} \mid x, y \in X,\, f_y(y) \ne 0\}$. -/
def indexedRankOneSet (f : X → X →L[ℂ] ℂ) : Set (X →L[ℂ] X) :=
  {T : X →L[ℂ] X | ∃ x y : X, f y y ≠ 0 ∧ T = rankOneCLM (f y) x}

lemma indexedRankOneSet_def (f : X → X →L[ℂ] ℂ) :
    indexedRankOneSet f = {T : X →L[ℂ] X | ∃ x y : X, f y y ≠ 0 ∧ T = rankOneCLM (f y) x} := rfl

@[simp, grind =]
lemma mem_indexedRankOneSet_iff {f : X → X →L[ℂ] ℂ} {T : X →L[ℂ] X} :
    T ∈ indexedRankOneSet f ↔ ∃ x y : X, f y y ≠ 0 ∧ T = rankOneCLM (f y) x := Iff.rfl

/-- Every indexed rank-one operator set `indexedRankOneSet f` is contained in `allRankOneSet X`. -/
lemma indexedRankOneSet_subset_allRankOneSet (f : X → X →L[ℂ] ℂ) :
    indexedRankOneSet f ⊆ allRankOneSet X := fun _ hT ↦ by
  obtain ⟨x, y, hfy, rfl⟩ := mem_indexedRankOneSet_iff.mp hT
  exact mem_allRankOneSet_iff.mpr ⟨f y, x, fun hf0 ↦ hfy (by simp [hf0]), rfl⟩

/-- On a nontrivial complex topological module $X$ with continuous scalar multiplication, if
$0 < \|f_y(y)\| \le 1$ for every nonzero $y \in X$, then `indexedRankOneSet f` is codisk
transitive. -/
theorem isCodiskTransitiveSet_indexedRankOneSet_of_norm_le_one [Nontrivial X]
    {f : X → X →L[ℂ] ℂ} (hf : ∀ y : X, y ≠ 0 → 0 < ‖f y y‖ ∧ ‖f y y‖ ≤ 1) :
    IsCodiskTransitiveSet (indexedRankOneSet f) := by
  rw [isCodiskTransitiveSet_iff]
  intro U V hU hUne _ hVne
  obtain ⟨y, hyU, hy0⟩ := exists_ne_zero_mem_of_isOpen hU hUne
  obtain ⟨x, hxV⟩ := hVne
  have hfy : f y y ∈ puncturedClosedUnitDisk :=
    mem_puncturedClosedUnitDisk_iff.mpr (hf y hy0)
  have hfy_ne : f y y ≠ 0 := ne_zero_of_mem_puncturedClosedUnitDisk hfy
  refine ⟨(f y y)⁻¹, inv_mem_codisk_of_mem_puncturedClosedUnitDisk hfy,
    rankOneCLM (f y) x, mem_indexedRankOneSet_iff.mpr ⟨x, y, hfy_ne, rfl⟩,
    x, ⟨(f y y)⁻¹ • y, Set.smul_mem_smul_set hyU, ?_⟩, hxV⟩
  rw [rankOneCLM_apply, map_smul, smul_eq_mul, inv_mul_cancel₀ hfy_ne, one_smul]

variable (X) in
private lemma separatingDual_complex_of_locallyConvexSpace [Module ℝ X] [IsScalarTower ℝ ℂ X]
    [IsTopologicalAddGroup X] [LocallyConvexSpace ℝ X] [T2Space X] : SeparatingDual ℂ X :=
  ⟨fun _ hx ↦ by
    obtain ⟨g, hg⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := ℂ) hx.symm
    exact ⟨g, fun hgx ↦ by simp [hgx] at hg⟩⟩

variable (X) in
/-- On a nontrivial Hausdorff locally convex complex topological vector space $X$, there exists
$f : X \to (X \to_L[\mathbb{C}] \mathbb{C})$ with $f_y(y) = 2^{-1}$ for all $y \ne 0$ such that
`indexedRankOneSet f` is codisk transitive. -/
theorem exists_indexedRankOneSet_apply_eq_inv_two [Module ℝ X] [IsScalarTower ℝ ℂ X]
    [IsTopologicalAddGroup X] [LocallyConvexSpace ℝ X] [T2Space X] [Nontrivial X] :
    ∃ f : X → X →L[ℂ] ℂ,
      (∀ y : X, y ≠ 0 → f y y = (2⁻¹ : ℂ)) ∧ IsCodiskTransitiveSet (indexedRankOneSet f) := by
  classical
  have : SeparatingDual ℂ X := separatingDual_complex_of_locallyConvexSpace X
  let f : X → X →L[ℂ] ℂ := fun y ↦
    if hy : y ≠ 0 then (2⁻¹ : ℂ) • (SeparatingDual.exists_eq_one (R := ℂ) hy).choose else 0
  have hf_val : ∀ y : X, y ≠ 0 → f y y = (2⁻¹ : ℂ) := fun y hy ↦ by
    simp [f, hy, (SeparatingDual.exists_eq_one (R := ℂ) hy).choose_spec]
  refine ⟨f, hf_val, isCodiskTransitiveSet_indexedRankOneSet_of_norm_le_one fun y hy ↦ ?_⟩
  rw [hf_val y hy]; norm_num

variable (X) in
/-- On a nontrivial Hausdorff locally convex complex topological vector space $X$, `allRankOneSet X`
is codisk transitive. -/
theorem isCodiskTransitiveSet_allRankOneSet [Module ℝ X] [IsScalarTower ℝ ℂ X]
    [IsTopologicalAddGroup X] [LocallyConvexSpace ℝ X] [T2Space X] [Nontrivial X] :
    IsCodiskTransitiveSet (allRankOneSet X) := by
  obtain ⟨f, _, hf⟩ := exists_indexedRankOneSet_apply_eq_inv_two X
  exact hf.mono (indexedRankOneSet_subset_allRankOneSet f)

end RankOneTransitivity

section QuasiSimilarity

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]

/-- Codisk transitivity of operator sets is preserved forward under quasi-similarity. -/
theorem AreQuasiSimilar.isCodiskTransitiveSet {Γ : Set (X →L[ℂ] X)} {Γ₁ : Set (Y →L[ℂ] Y)}
    (h : AreQuasiSimilar Γ Γ₁) (hΓ : IsCodiskTransitiveSet Γ) : IsCodiskTransitiveSet Γ₁ := by
  obtain ⟨φ, hd, hφ⟩ := areQuasiSimilar_iff.mp h
  rw [isCodiskTransitiveSet_iff] at hΓ ⊢
  intro U V hU hUne hV hVne
  obtain ⟨_, hφxU, x, rfl⟩ := hd.inter_open_nonempty U hU hUne
  obtain ⟨_, hφyV, y, rfl⟩ := hd.inter_open_nonempty V hV hVne
  obtain ⟨α, hα, T, hT, _, ⟨_, ⟨u, huU, rfl⟩, rfl⟩, hTuV⟩ :=
    hΓ (φ ⁻¹' U) (φ ⁻¹' V) (hU.preimage φ.continuous) ⟨x, hφxU⟩
      (hV.preimage φ.continuous) ⟨y, hφyV⟩
  obtain ⟨S, hS, hcomp⟩ := intertwinesSet_iff.mp hφ T hT
  have heval : S (α • φ u) = φ (T (α • u)) := by
    rw [← map_smul φ α u]; exact DFunLike.congr_fun hcomp (α • u)
  exact ⟨α, hα, S, hS, S (α • φ u), ⟨α • φ u, Set.smul_mem_smul_set huU, rfl⟩, heval ▸ hTuV⟩

/-- Similar operator sets are simultaneously codisk transitive or non-codisk-transitive. -/
theorem AreSimilar.isCodiskTransitiveSet_iff {Γ : Set (X →L[ℂ] X)} {Γ₁ : Set (Y →L[ℂ] Y)}
    (h : AreSimilar Γ Γ₁) : IsCodiskTransitiveSet Γ ↔ IsCodiskTransitiveSet Γ₁ :=
  ⟨h.areQuasiSimilar.isCodiskTransitiveSet, h.symm.areQuasiSimilar.isCodiskTransitiveSet⟩

end QuasiSimilarity

section Characterizations

/-- On any complex topological module $X$ whose addition forms a topological group, an operator set
$\Gamma$ is codisk transitive if and only if for every $x, y \in X$ and every neighborhood $W$ of
$0$, there exist $z \in X$, $\alpha \in \mathbb{U}$, and $T \in \Gamma$ such that $x - z \in W$
and $\alpha \cdot T(z) - y \in W$. -/
theorem isCodiskTransitiveSet_iff_forall_nhds_zero {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] {Γ : Set (X →L[ℂ] X)} :
    IsCodiskTransitiveSet Γ ↔ ∀ x y : X, ∀ W ∈ nhds (0 : X),
      ∃ z : X, ∃ α ∈ codisk, ∃ T ∈ Γ, x - z ∈ W ∧ α • T z - y ∈ W := by
  rw [isCodiskTransitiveSet_iff_smul_image]
  refine ⟨fun hΓ x y W hW ↦ ?_, fun h U V hU hUne hV hVne ↦ ?_⟩
  · obtain ⟨O, hOW, hO_open, h0O⟩ := mem_nhds_iff.mp hW
    let U : Set X := (fun z : X ↦ x - z) ⁻¹' O
    let V : Set X := (fun w : X ↦ w - y) ⁻¹' O
    obtain ⟨α, hα, T, hT, _, ⟨_, ⟨z, hzU, rfl⟩, rfl⟩, hwV⟩ :=
      hΓ U V (hO_open.preimage (continuous_const.sub continuous_id)) ⟨x, by simpa [U] using h0O⟩
        (hO_open.preimage (continuous_id.sub continuous_const)) ⟨y, by simpa [V] using h0O⟩
    exact ⟨z, α, hα, T, hT, hOW hzU, hOW hwV⟩
  · obtain ⟨x, hxU⟩ := hUne
    obtain ⟨y, hyV⟩ := hVne
    have hW₁ : (fun w : X ↦ x - w) ⁻¹' U ∈ nhds (0 : X) :=
      (hU.preimage (continuous_const.sub continuous_id)).mem_nhds (by simpa using hxU)
    have hW₂ : (fun w : X ↦ w + y) ⁻¹' V ∈ nhds (0 : X) :=
      (hV.preimage (continuous_id.add continuous_const)).mem_nhds (by simpa using hyV)
    obtain ⟨z, α, hα, T, hT, hxz, hTzy⟩ := h x y _ (Filter.inter_mem hW₁ hW₂)
    exact ⟨α, hα, T, hT, α • T z, ⟨T z, ⟨z, by simpa [sub_sub_cancel] using hxz.1, rfl⟩, rfl⟩,
      by simpa [sub_add_cancel] using hTzy.2⟩

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]

/-- On a complex seminormed space $X$, an operator set $\Gamma$ is codisk transitive if and only if
for every $x, y \in X$ there exist sequences $(u_k)_{k \in \mathbb{N}}$ in $X$,
$(\alpha_k)_{k \in \mathbb{N}}$ in $\mathbb{U}$, and $(T_k)_{k \in \mathbb{N}}$ in $\Gamma$ such
that $u_k \to x$ and $\alpha_k \cdot T_k(u_k) \to y$ as $k \to \infty$. -/
theorem isCodiskTransitiveSet_iff_forall_exists_seq_tendsto {Γ : Set (X →L[ℂ] X)} :
    IsCodiskTransitiveSet Γ ↔ ∀ x y : X, ∃ (u : ℕ → X) (α : ℕ → ℂ) (T : ℕ → X →L[ℂ] X),
      (∀ k, α k ∈ codisk) ∧ (∀ k, T k ∈ Γ) ∧
        Filter.Tendsto u Filter.atTop (nhds x) ∧
        Filter.Tendsto (fun k ↦ α k • T k (u k)) Filter.atTop (nhds y) := by
  refine ⟨fun hΓ x y ↦ ?_, fun h ↦ ?_⟩
  · have hstep : ∀ k : ℕ, ∃ (u : X) (α : ℂ) (T : X →L[ℂ] X), α ∈ codisk ∧ T ∈ Γ ∧
        dist u x < 1 / ((k : ℝ) + 1) ∧ dist (α • T u) y < 1 / ((k : ℝ) + 1) := fun k ↦ by
      have hr : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
      obtain ⟨α, hα, T, hT, _, ⟨_, ⟨u, huU, rfl⟩, rfl⟩, hvV⟩ :=
        isCodiskTransitiveSet_iff_smul_image.mp hΓ
          (Metric.ball x (1 / ((k : ℝ) + 1))) (Metric.ball y (1 / ((k : ℝ) + 1)))
          Metric.isOpen_ball ⟨x, Metric.mem_ball_self hr⟩
          Metric.isOpen_ball ⟨y, Metric.mem_ball_self hr⟩
      exact ⟨u, α, T, hα, hT, Metric.mem_ball.mp huU, Metric.mem_ball.mp hvV⟩
    choose u α T hα hT hu hTu using hstep
    refine ⟨u, α, T, hα, hT, ?_, ?_⟩
    · rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hu k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    · rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hTu k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [isCodiskTransitiveSet_iff_forall_nhds_zero]
    intro x y W hW
    obtain ⟨u, α, T, hα, hT, hu, hTu⟩ := h x y
    have hxu : Filter.Tendsto (fun k ↦ x - u k) Filter.atTop (nhds 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := x)).sub hu
    have hTuy : Filter.Tendsto (fun k ↦ α k • T k (u k) - y) Filter.atTop (nhds 0) := by
      simpa [sub_self] using hTu.sub (tendsto_const_nhds (x := y))
    obtain ⟨k, hk₁, hk₂⟩ := ((hxu.eventually hW).and (hTuy.eventually hW)).exists
    exact ⟨u k, α k, hα k, T k, hT k, hk₁, hk₂⟩

/-- Equivalence of three characterizations of codisk transitivity on a complex seminormed space
$X$: topological codisk transitivity, sequential approximation of pairs $(x, y)$, and simultaneous
zero-neighborhood approximation. -/
theorem isCodiskTransitiveSet_tfae (Γ : Set (X →L[ℂ] X)) :
    List.TFAE
      [IsCodiskTransitiveSet Γ,
       ∀ x y : X, ∃ (u : ℕ → X) (α : ℕ → ℂ) (T : ℕ → X →L[ℂ] X),
         (∀ k, α k ∈ codisk) ∧ (∀ k, T k ∈ Γ) ∧
           Filter.Tendsto u Filter.atTop (nhds x) ∧
           Filter.Tendsto (fun k ↦ α k • T k (u k)) Filter.atTop (nhds y),
       ∀ x y : X, ∀ W ∈ nhds (0 : X),
         ∃ z : X, ∃ α ∈ codisk, ∃ T ∈ Γ, x - z ∈ W ∧ α • T z - y ∈ W] := by
  tfae_have 1 ↔ 2 := isCodiskTransitiveSet_iff_forall_exists_seq_tendsto
  tfae_have 1 ↔ 3 := isCodiskTransitiveSet_iff_forall_nhds_zero
  tfae_finish

end Characterizations

section DenseCodiskcyclicVectors

/-- On any complex topological module $X$, if the set $\mathbb{U}C(\Gamma)$ of codiskcyclic vectors
is dense in $X$, then $\Gamma$ is codisk transitive. -/
theorem IsCodiskTransitiveSet.of_dense_codiskcyclicVectors {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] {Γ : Set (X →L[ℂ] X)}
    (hd : Dense (codiskcyclicVectors Γ)) : IsCodiskTransitiveSet Γ := by
  rw [isCodiskTransitiveSet_iff]
  intro U V hU hUne hV hVne
  obtain ⟨x, hxU, hxC⟩ := hd.inter_open_nonempty U hU hUne
  obtain ⟨y, hyV, hyO⟩ :=
    (isCodiskcyclicVector_iff.mp (mem_codiskcyclicVectors_iff.mp hxC)).inter_open_nonempty
      V hV hVne
  obtain ⟨α, hα, T, hT, rfl⟩ := mem_codiskOrbit_iff.mp hyO
  exact ⟨α, hα, T, hT, α • T x, ⟨α • x, Set.smul_mem_smul_set hxU, map_smul T α x⟩, hyV⟩

/-- On any second-countable complex topological module $X$ with continuous scalar multiplication,
if $\Gamma$ is codisk transitive, then $\mathbb{U}C(\Gamma)$ is residual in $X$. -/
theorem IsCodiskTransitiveSet.residual_codiskcyclicVectors {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] [ContinuousSMul ℂ X] [SecondCountableTopology X]
    {Γ : Set (X →L[ℂ] X)} (hΓ : IsCodiskTransitiveSet Γ) : codiskcyclicVectors Γ ∈ residual X := by
  let B : Set (Set X) := TopologicalSpace.countableBasis X \ {∅}
  have hB_cnt : B.Countable := (TopologicalSpace.countable_countableBasis X).mono Set.sdiff_subset
  obtain ⟨V₀, hV₀B, h0V₀, _⟩ :=
    (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open
      (Set.mem_univ (0 : X)) isOpen_univ
  obtain ⟨U, hU⟩ := hB_cnt.exists_eq_range ⟨V₀, hV₀B, Set.nonempty_iff_ne_empty.mp ⟨0, h0V₀⟩⟩
  have hne : ∀ n : ℕ, (U n).Nonempty := fun n ↦
    Set.nonempty_iff_ne_empty.mpr (hU ▸ Set.mem_range_self n).2
  have hb : TopologicalSpace.IsTopologicalBasis (Set.range U) :=
    hU ▸ (TopologicalSpace.isBasis_countableBasis X).sdiff_empty
  rw [codiskcyclicVectors_eq_iInter_puncturedClosedUnitDisk Γ hb hne]
  refine countable_iInter_mem.mpr fun n ↦ residual_of_dense_open ?_ ?_
  · exact isOpen_biUnion fun β hβ ↦ isOpen_biUnion fun T _ ↦
      ((hb.isOpen ⟨n, rfl⟩).smul₀
        (ne_zero_of_mem_puncturedClosedUnitDisk hβ)).preimage T.continuous
  · rw [dense_iff_inter_open]
    intro O hO hOne
    obtain ⟨α, hα, T, hT, _, ⟨_, ⟨u, huO, rfl⟩, rfl⟩, hyU⟩ :=
      isCodiskTransitiveSet_iff.mp hΓ O (U n) hO hOne (hb.isOpen ⟨n, rfl⟩) (hne n)
    refine ⟨u, huO, Set.mem_biUnion (inv_mem_puncturedClosedUnitDisk_iff.mpr hα)
      (Set.mem_biUnion hT ⟨T (α • u), hyU, ?_⟩)⟩
    change α⁻¹ • T (α • u) = T u
    rw [map_smul, inv_smul_smul₀ (ne_zero_of_mem_codisk hα)]

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [ContinuousSMul ℂ X] [SecondCountableTopology X] [BaireSpace X]

/-- On a second-countable Baire complex topological module $X$ with continuous scalar
multiplication, every codisk transitive operator set $\Gamma$ has dense $\mathbb{U}C(\Gamma)$. -/
theorem IsCodiskTransitiveSet.dense_codiskcyclicVectors {Γ : Set (X →L[ℂ] X)}
    (hΓ : IsCodiskTransitiveSet Γ) : Dense (codiskcyclicVectors Γ) :=
  dense_of_mem_residual hΓ.residual_codiskcyclicVectors

/-- On a second-countable Baire complex topological module $X$ with continuous scalar
multiplication, $\mathbb{U}C(\Gamma)$ is dense if and only if $\Gamma$ is codisk transitive. -/
theorem dense_codiskcyclicVectors_iff_isCodiskTransitiveSet {Γ : Set (X →L[ℂ] X)} :
    Dense (codiskcyclicVectors Γ) ↔ IsCodiskTransitiveSet Γ :=
  ⟨IsCodiskTransitiveSet.of_dense_codiskcyclicVectors,
    IsCodiskTransitiveSet.dense_codiskcyclicVectors⟩

/-- On a second-countable Baire complex topological module $X$ with continuous scalar
multiplication, every codisk transitive operator set $\Gamma$ is codiskcyclic. -/
theorem IsCodiskTransitiveSet.isCodiskcyclicSet {Γ : Set (X →L[ℂ] X)}
    (hΓ : IsCodiskTransitiveSet Γ) : IsCodiskcyclicSet Γ := by
  obtain ⟨x, _, hx⟩ :=
    hΓ.dense_codiskcyclicVectors.inter_open_nonempty Set.univ isOpen_univ ⟨0, Set.mem_univ 0⟩
  exact isCodiskcyclicSet_iff.mpr ⟨x, mem_codiskcyclicVectors_iff.mp hx⟩

end DenseCodiskcyclicVectors

section FactorizationEquivalence

private lemma sdiff_submodule_nonempty_of_isOpen {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X]
    {O : Set X} (hO : IsOpen O) (hOne : O.Nonempty) {L : Submodule ℂ X} {w : X} (hw : w ∉ L) :
    (O \ (L : Set X)).Nonempty := by
  obtain ⟨y, hyO⟩ := hOne
  by_cases hyL : y ∈ L
  · have hnhds : (fun c : ℂ ↦ y + c • w) ⁻¹' O ∈ nhds (0 : ℂ) :=
      (hO.preimage (continuous_const.add (continuous_id.smul continuous_const))).mem_nhds
        (by simpa using hyO)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let c : ℂ := ((ε / 2 : ℝ) : ℂ)
    have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hc_ball : c ∈ Metric.ball (0 : ℂ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    refine ⟨y + c • w, hball hc_ball, fun hmem ↦ hw ?_⟩
    have hcw : c • w ∈ L := by simpa [add_sub_cancel_left] using L.sub_mem hmem hyL
    simpa [inv_smul_smul₀ hc_ne] using L.smul_mem c⁻¹ hcw
  · exact ⟨y, hyO, hyL⟩

private lemma exists_notMem_span_singleton_of_linearIndependent {X : Type*} [AddCommGroup X]
    [Module ℂ X] {u v : X} (hli : LinearIndependent ℂ ![u, v]) (z : X) :
    ∃ w : X, w ∉ Submodule.span ℂ {z} := by
  by_contra! hall
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hall u)
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hall v)
  have ha_ne : a ≠ 0 := fun h0 ↦ hli.ne_zero 0 (by simpa [h0] using ha.symm)
  have hrel : ∑ i : Fin 2, ![b, -a] i • ![u, v] i = 0 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← ha, ← hb, ← mul_smul]
    rw [← add_smul, show b * a + -a * b = 0 by ring, zero_smul]
  exact ha_ne (neg_eq_zero.mp (Fintype.linearIndependent_iff.mp hli ![b, -a] hrel 1))

private lemma isCodiskTransitiveSet_complex_of_forall_ne_exists_comp {Γ : Set (ℂ →L[ℂ] ℂ)}
    (hfac : ∀ T ∈ Γ, ∀ S ∈ Γ, T ≠ S → ∃ A ∈ Γ, T = A.comp S) (hΓ : IsCodiskcyclicSet Γ) :
    IsCodiskTransitiveSet Γ := by
  obtain ⟨x, hx⟩ := isCodiskcyclicSet_iff.mp hΓ
  have hd : Dense (codiskOrbit Γ x) := isCodiskcyclicVector_iff.mp hx
  rw [isCodiskTransitiveSet_iff]
  intro U V hU hUne hV hVne
  obtain ⟨u₀, hu₀U, hu₀0⟩ := exists_ne_zero_mem_of_isOpen hU hUne
  obtain ⟨v, hvV, hv0⟩ := exists_ne_zero_mem_of_isOpen hV hVne
  obtain ⟨u, ⟨huU, hu_ne⟩, huO⟩ :=
    hd.inter_open_nonempty (U \ {0}) (hU.sdiff isClosed_singleton) ⟨u₀, hu₀U, hu₀0⟩
  obtain ⟨β, hβ, S, hS, hSu⟩ := mem_codiskOrbit_iff.mp huO
  have hβ_ne : β ≠ 0 := ne_zero_of_mem_codisk hβ
  have hSx_ne : S x ≠ 0 := fun h0 ↦ hu_ne (Set.mem_singleton_iff.mpr (by rw [← hSu, h0, smul_zero]))
  have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ_ne
  let ε : ℝ := min ‖S x‖ (‖v‖ / ‖β‖)
  have hε_pos : 0 < ε := lt_min (norm_pos_iff.mpr hSx_ne) (div_pos (norm_pos_iff.mpr hv0) hβ_pos)
  have hB_ne : (Metric.ball (0 : ℂ) ε \ {0}).Nonempty := by
    refine ⟨((ε / 2 : ℝ) : ℂ), ?_, Complex.ofReal_ne_zero.mpr (by linarith)⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  obtain ⟨w, ⟨hw_ball, hw_ne⟩, hwO⟩ :=
    hd.inter_open_nonempty _ (Metric.isOpen_ball.sdiff isClosed_singleton) hB_ne
  obtain ⟨δ, hδ, T, hT, hTw⟩ := mem_codiskOrbit_iff.mp hwO
  have hTx_ne : T x ≠ 0 := fun h0 ↦ hw_ne (Set.mem_singleton_iff.mpr (by rw [← hTw, h0, smul_zero]))
  have hTx_lt_ε : ‖T x‖ < ε := by
    have hle : ‖T x‖ ≤ ‖δ • T x‖ := by
      rw [norm_smul]; exact le_mul_of_one_le_left (norm_nonneg _) hδ
    exact hle.trans_lt (hTw.symm ▸ by simpa [Metric.mem_ball, dist_zero_right] using hw_ball)
  have hTS : T ≠ S := by
    rintro rfl; exact (lt_self_iff_false ‖T x‖).mp (hTx_lt_ε.trans_le (min_le_left _ _))
  obtain ⟨A, hA, hTAS⟩ := hfac T hT S hS hTS
  have hβTx_pos : 0 < ‖β * T x‖ := by
    rw [norm_mul]; exact mul_pos hβ_pos (norm_pos_iff.mpr hTx_ne)
  have hβTx_lt : ‖β * T x‖ < ‖v‖ := by
    rw [norm_mul, mul_comm]
    exact (lt_div_iff₀ hβ_pos).mp (hTx_lt_ε.trans_le (min_le_right _ _))
  let γ : ℂ := v * (β * T x)⁻¹
  have hγ : γ ∈ codisk := by
    rw [mem_codisk_iff, show γ = v / (β * T x) from (div_eq_mul_inv v (β * T x)).symm,
      norm_div]
    exact (one_le_div hβTx_pos).mpr hβTx_lt.le
  refine ⟨γ, hγ, A, hA, v, ⟨γ • u, Set.smul_mem_smul_set huU, ?_⟩, hvV⟩
  have hASx : A (S x) = T x := (DFunLike.congr_fun hTAS x).symm
  calc
    A (γ • u) = γ • (β • A (S x)) := by rw [← hSu, map_smul, map_smul]
    _ = γ * (β * T x) := by rw [hASx, smul_eq_mul, smul_eq_mul]
    _ = v := inv_mul_cancel_right₀ (mul_ne_zero hβ_ne hTx_ne) v

private lemma nonempty_continuousLinearEquiv_complex_of_not_linearIndependent_two {X : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℂ X] [T2Space X] [Nontrivial X]
    (hnot2 : ¬ ∃ u v : X, LinearIndependent ℂ ![u, v]) : Nonempty (X ≃L[ℂ] ℂ) := by
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : X)
  have hspan : ∀ z : X, ∃ c : ℂ, c • e₀ = z := fun z ↦ by
    by_contra! hnot
    refine hnot2 ⟨e₀, z, Fintype.linearIndependent_iff.mpr fun f hf i ↦ ?_⟩
    rw [Fin.sum_univ_two] at hf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hf
    have hf1 : f 1 = 0 := by
      by_contra h1
      have h1z : f 1 • z = -(f 0 • e₀) := eq_neg_of_add_eq_zero_right hf
      refine hnot (-((f 1)⁻¹ * f 0)) ?_
      calc
        (-((f 1)⁻¹ * f 0)) • e₀ = -((f 1)⁻¹ • f 0 • e₀) := by rw [neg_smul, mul_smul]
        _ = (f 1)⁻¹ • (f 1 • z) := by rw [← smul_neg, h1z]
        _ = z := inv_smul_smul₀ h1 z
    have hf0 : f 0 = 0 := (smul_eq_zero.mp (by simpa [hf1] using hf)).resolve_right he₀
    fin_cases i <;> assumption
  let L : ℂ ≃ₗ[ℂ] X := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ X e₀)
    ⟨smul_left_injective ℂ he₀, fun z ↦ hspan z⟩
  exact ⟨L.toContinuousLinearEquiv.symm⟩

/-- On any Hausdorff complex topological vector space $X$, if an operator set $\Gamma$ is
codiskcyclic and satisfies the pairwise factorization property that for all distinct
$T, S \in \Gamma$ there exists $A \in \Gamma$ with $T = A \circ S$, then $\Gamma$ is codisk
transitive. -/
theorem IsCodiskcyclicSet.isCodiskTransitiveSet_of_forall_ne_exists_comp {X : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℂ X] [T2Space X] {Γ : Set (X →L[ℂ] X)}
    (hfac : ∀ T ∈ Γ, ∀ S ∈ Γ, T ≠ S → ∃ A ∈ Γ, T = A.comp S)
    (hΓ : IsCodiskcyclicSet Γ) : IsCodiskTransitiveSet Γ := by
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · rw [isCodiskTransitiveSet_iff]
    intro U V _ ⟨u, huU⟩ _ ⟨v, hvV⟩
    obtain ⟨A, hA⟩ := hΓ.nonempty
    exact ⟨1, one_mem_codisk, A, hA, v,
      ⟨(1 : ℂ) • u, Set.smul_mem_smul_set huU, Subsingleton.elim _ _⟩, hvV⟩
  · by_cases hdim2 : ∃ u v : X, LinearIndependent ℂ ![u, v]
    · obtain ⟨u₀, v₀, hli⟩ := hdim2
      obtain ⟨x, hx⟩ := isCodiskcyclicSet_iff.mp hΓ
      have hd : Dense (codiskOrbit Γ x) := isCodiskcyclicVector_iff.mp hx
      rw [isCodiskTransitiveSet_iff]
      intro U V hU hUne hV hVne
      obtain ⟨_, huU, huO⟩ := hd.inter_open_nonempty U hU hUne
      obtain ⟨β, hβ, S, hS, rfl⟩ := mem_codiskOrbit_iff.mp huO
      have hβ_ne : β ≠ 0 := ne_zero_of_mem_codisk hβ
      let L : Submodule ℂ X := Submodule.span ℂ {S x}
      have : FiniteDimensional ℂ L :=
        FiniteDimensional.span_of_finite ℂ (Set.finite_singleton (S x))
      obtain ⟨w₀, hw₀⟩ := exists_notMem_span_singleton_of_linearIndependent hli (S x)
      have hβV_open : IsOpen (β⁻¹ • V) := hV.smul₀ (inv_ne_zero hβ_ne)
      obtain ⟨_, ⟨hz_βV, hz_notL⟩, hzO⟩ :=
        hd.inter_open_nonempty ((β⁻¹ • V) \ (L : Set X))
          (hβV_open.sdiff L.isClosed_of_finiteDimensional)
          (sdiff_submodule_nonempty_of_isOpen hβV_open hVne.smul_set hw₀)
      obtain ⟨γ, hγ, T, hT, rfl⟩ := mem_codiskOrbit_iff.mp hzO
      have hTS : T ≠ S := fun hEq ↦ hz_notL (hEq ▸ Submodule.mem_span_singleton.mpr ⟨γ, rfl⟩)
      obtain ⟨A, hA, hTAS⟩ := hfac T hT S hS hTS
      obtain ⟨v, hvV, hv_eq⟩ := Set.mem_smul_set.mp hz_βV
      refine ⟨γ, hγ, A, hA, v, ⟨γ • (β • S x), Set.smul_mem_smul_set huU, ?_⟩, hvV⟩
      have hASx : A (S x) = T x := (DFunLike.congr_fun hTAS x).symm
      calc
        A (γ • (β • S x)) = β • (γ • T x) := by rw [← mul_smul, map_smul, hASx, mul_comm, mul_smul]
        _ = v := by rw [← hv_eq, smul_inv_smul₀ hβ_ne]
    · obtain ⟨e⟩ := nonempty_continuousLinearEquiv_complex_of_not_linearIndependent_two hdim2
      let conj : (X →L[ℂ] X) → (ℂ →L[ℂ] ℂ) :=
        fun T ↦ (e : X →L[ℂ] ℂ).comp (T.comp (e.symm : ℂ →L[ℂ] X))
      let Γ' : Set (ℂ →L[ℂ] ℂ) := conj '' Γ
      have hsim : AreSimilar Γ Γ' := areSimilar_iff.mpr
        ⟨e, intertwinesSet_iff.mpr fun T hT ↦
            ⟨conj T, ⟨T, hT, rfl⟩, ContinuousLinearMap.ext fun z ↦ by simp [conj]⟩,
          intertwinesSet_iff.mpr (by
            rintro _ ⟨T, hT, rfl⟩
            exact ⟨T, hT, ContinuousLinearMap.ext fun w ↦ by simp [conj]⟩)⟩
      have hfac' : ∀ T' ∈ Γ', ∀ S' ∈ Γ', T' ≠ S' → ∃ A' ∈ Γ', T' = A'.comp S' := by
        rintro _ ⟨T, hT, rfl⟩ _ ⟨S, hS, rfl⟩ hne
        obtain ⟨A, hA, rfl⟩ := hfac T hT S hS (fun hEq ↦ hne (congrArg conj hEq))
        exact ⟨conj A, ⟨A, hA, rfl⟩, ContinuousLinearMap.ext fun w ↦ by simp [conj]⟩
      exact hsim.isCodiskTransitiveSet_iff.mpr
        (isCodiskTransitiveSet_complex_of_forall_ne_exists_comp hfac'
          (hsim.isCodiskcyclicSet_iff.mp hΓ))

/-- On a second-countable Baire Hausdorff complex topological vector space $X$, if $\Gamma$
satisfies the pairwise factorization property ($\forall T, S \in \Gamma,\, T \ne S \implies
\exists A \in \Gamma,\, T = A \circ S$), then $\Gamma$ is codiskcyclic if and only if $\Gamma$ is
codisk transitive. -/
theorem isCodiskcyclicSet_iff_isCodiskTransitiveSet_of_forall_ne_exists_comp {X : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℂ X] [T2Space X] [SecondCountableTopology X] [BaireSpace X]
    {Γ : Set (X →L[ℂ] X)} (hfac : ∀ T ∈ Γ, ∀ S ∈ Γ, T ≠ S → ∃ A ∈ Γ, T = A.comp S) :
    IsCodiskcyclicSet Γ ↔ IsCodiskTransitiveSet Γ :=
  ⟨IsCodiskcyclicSet.isCodiskTransitiveSet_of_forall_ne_exists_comp hfac,
    IsCodiskTransitiveSet.isCodiskcyclicSet⟩

end FactorizationEquivalence

section NonBaireCounterexample

/-- The $\mathbb{C}$-submodule $c_{00}(\mathbb{Z}) \subseteq \mathbb{C}^{\mathbb{Z}}$ of finitely
supported bi-infinite complex sequences with the product-subspace topology. -/
def finitelySupportedComplexSeq : Submodule ℂ (ℤ → ℂ) where
  carrier := {x : ℤ → ℂ | (Function.support x).Finite}
  zero_mem' := by simp
  add_mem' {x y} hx hy := (hx.union hy).subset (Function.support_add x y)
  smul_mem' c {x} hx := hx.subset fun k hk hk0 ↦ hk (by simp [Pi.smul_apply, hk0])

@[simp, grind =]
lemma mem_finitelySupportedComplexSeq_iff {x : ℤ → ℂ} :
    x ∈ finitelySupportedComplexSeq ↔ (Function.support x).Finite := Iff.rfl

/-- `Papers.«arxiv-2102.12174».finitelySupportedComplexSeq` contains a nonzero sequence. -/
instance instNontrivialFinitelySupportedComplexSeq : Nontrivial finitelySupportedComplexSeq := by
  let e₀ : finitelySupportedComplexSeq := ⟨fun k : ℤ ↦ if k = 0 then 1 else 0,
    mem_finitelySupportedComplexSeq_iff.mpr <| (Set.finite_singleton (0 : ℤ)).subset fun k hk ↦ by
      by_contra h0; rw [Set.mem_singleton_iff] at h0; exact hk (by simp [h0])⟩
  refine ⟨⟨e₀, 0, fun h ↦ ?_⟩⟩
  have hval : (e₀ : ℤ → ℂ) 0 = 0 := congrFun (congrArg Subtype.val h) 0
  simp [e₀] at hval

/-- `Papers.«arxiv-2102.12174».finitelySupportedComplexSeq` inherits a second-countable topology
from $\mathbb{Z} \to \mathbb{C}$. -/
instance instSecondCountableFinitelySupportedComplexSeq :
    SecondCountableTopology finitelySupportedComplexSeq :=
  have : Countable ℤ := Function.Injective.countable
    (f := fun z : ℤ ↦ (z.natAbs, decide (0 ≤ z))) fun a b hab ↦ by
      have h1 : a.natAbs = b.natAbs := congrArg Prod.fst hab
      have h2 : decide (0 ≤ a) = decide (0 ≤ b) := congrArg Prod.snd hab
      simp only [decide_eq_decide] at h2; omega
  TopologicalSpace.secondCountableTopology_induced finitelySupportedComplexSeq (ℤ → ℂ) Subtype.val

/-- The bilateral shift operator $S_m : c_{00}(\mathbb{Z}) \to_L[\mathbb{C}] c_{00}(\mathbb{Z})$
sending $(x_k)_{k \in \mathbb{Z}}$ to $(x_{k + m})_{k \in \mathbb{Z}}$. -/
def bilateralShiftCLM (m : ℤ) : finitelySupportedComplexSeq →L[ℂ] finitelySupportedComplexSeq where
  toFun x := ⟨fun k ↦ x.1 (k + m), mem_finitelySupportedComplexSeq_iff.mpr <|
    ((mem_finitelySupportedComplexSeq_iff.mp x.2).image fun j ↦ j - m).subset
      fun k hk ↦ ⟨k + m, hk, add_sub_cancel_right k m⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    have hval : Continuous (fun x : finitelySupportedComplexSeq ↦ (x : ℤ → ℂ)) :=
      continuous_subtype_val
    exact Continuous.subtype_mk (continuous_pi fun k ↦ (continuous_apply (k + m)).comp hval) _

@[simp, grind =]
lemma bilateralShiftCLM_apply_coe (m : ℤ) (x : finitelySupportedComplexSeq) (k : ℤ) :
    (bilateralShiftCLM m x : ℤ → ℂ) k = x.1 (k + m) := rfl

@[simp]
lemma bilateralShiftCLM_comp (a b : ℤ) :
    (bilateralShiftCLM a).comp (bilateralShiftCLM b) = bilateralShiftCLM (a + b) := by
  refine ContinuousLinearMap.ext fun x ↦ Subtype.ext (funext fun k ↦ ?_)
  change (bilateralShiftCLM a (bilateralShiftCLM b x) : ℤ → ℂ) k =
    (bilateralShiftCLM (a + b) x : ℤ → ℂ) k
  simp [add_assoc, add_comm a b]

/-- The countable bilateral shift group $\{S_m \mid m \in \mathbb{Z}\}$ acting on
`Papers.«arxiv-2102.12174».finitelySupportedComplexSeq`. -/
def bilateralShiftSet : Set (finitelySupportedComplexSeq →L[ℂ] finitelySupportedComplexSeq) :=
  Set.range bilateralShiftCLM

lemma bilateralShiftSet_def : bilateralShiftSet = Set.range bilateralShiftCLM := rfl

@[simp, grind =]
lemma mem_bilateralShiftSet_iff
    {T : finitelySupportedComplexSeq →L[ℂ] finitelySupportedComplexSeq} :
    T ∈ bilateralShiftSet ↔ ∃ m : ℤ, bilateralShiftCLM m = T := Iff.rfl

/-- `Papers.«arxiv-2102.12174».bilateralShiftSet` satisfies the pairwise factorization condition:
for any $T, S \in \mathrm{bilateralShiftSet}$, there exists
$A \in \mathrm{bilateralShiftSet}$ such that $T = A \circ S$. -/
theorem forall_ne_exists_comp_bilateralShiftSet :
    ∀ T ∈ bilateralShiftSet, ∀ S ∈ bilateralShiftSet, T ≠ S →
      ∃ A ∈ bilateralShiftSet, T = A.comp S := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
  exact ⟨bilateralShiftCLM (a - b), ⟨a - b, rfl⟩, by rw [bilateralShiftCLM_comp, sub_add_cancel]⟩

/-- `Papers.«arxiv-2102.12174».bilateralShiftSet` is codisk transitive on
`Papers.«arxiv-2102.12174».finitelySupportedComplexSeq`. -/
theorem isCodiskTransitiveSet_bilateralShiftSet : IsCodiskTransitiveSet bilateralShiftSet := by
  classical
  rw [isCodiskTransitiveSet_iff]
  intro U V hU ⟨u, huU⟩ hV ⟨v, hvV⟩
  obtain ⟨U', hU'_open, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨V', hV'_open, rfl⟩ := isOpen_induced_iff.mp hV
  obtain ⟨IU, tU, htU, hsubU⟩ := isOpen_pi_iff.mp hU'_open u.1 huU
  obtain ⟨IV, tV, htV, hsubV⟩ := isOpen_pi_iff.mp hV'_open v.1 hvV
  let I : Finset ℤ := IU ∪ IV
  let M : ℕ := I.sup Int.natAbs + 1
  let m : ℤ := 2 * (M : ℤ) + 1
  let zFun : ℤ → ℂ := fun j ↦ if j ∈ I then u.1 j else if j - m ∈ I then v.1 (j - m) else 0
  have hz_fin : (Function.support zFun).Finite := by
    refine ((I ∪ I.image (· + m)).finite_toSet).subset fun j hj ↦ ?_
    rw [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
    by_cases hjI : j ∈ I
    · exact Or.inl hjI
    · by_cases hjm : j - m ∈ I
      · exact Or.inr ⟨j - m, hjm, sub_add_cancel j m⟩
      · exact False.elim (hj (by simp [zFun, hjI, hjm]))
  let z : finitelySupportedComplexSeq := ⟨zFun, mem_finitelySupportedComplexSeq_iff.mpr hz_fin⟩
  have hzU : z ∈ Subtype.val ⁻¹' U' := hsubU fun k hk ↦ by
    have hkI : k ∈ I := Finset.mem_union_left IV hk
    simpa [z, zFun, hkI] using (htU k hk).2
  have hzV : bilateralShiftCLM m z ∈ Subtype.val ⁻¹' V' := hsubV fun k hk ↦ by
    have hkI : k ∈ I := Finset.mem_union_right IU hk
    have hk_abs : k.natAbs < M := Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) hkI)
    have hkm_notI : k + m ∉ I := fun hmem ↦ by
      have hkm_abs : (k + m).natAbs < M :=
        Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) hmem)
      omega
    have hval : (bilateralShiftCLM m z : ℤ → ℂ) k = v.1 k := by
      simp [bilateralShiftCLM_apply_coe, z, zFun, hkm_notI, hkI]
    exact hval ▸ (htV k hk).2
  exact ⟨1, one_mem_codisk, bilateralShiftCLM m, ⟨m, rfl⟩,
    bilateralShiftCLM m z, ⟨(1 : ℂ) • z, Set.smul_mem_smul_set hzU, by simp⟩, hzV⟩

/-- `Papers.«arxiv-2102.12174».bilateralShiftSet` admits no codiskcyclic vector on
`Papers.«arxiv-2102.12174».finitelySupportedComplexSeq`. -/
theorem not_isCodiskcyclicSet_bilateralShiftSet : ¬ IsCodiskcyclicSet bilateralShiftSet := by
  classical
  rw [isCodiskcyclicSet_iff]
  rintro ⟨x, hx⟩
  have hx_fin : (Function.support x.1).Finite := mem_finitelySupportedComplexSeq_iff.mp x.2
  let F : Finset ℤ := hx_fin.toFinset
  let N : ℕ := F.card
  let J : Finset ℤ := Finset.Icc (0 : ℤ) (N : ℤ)
  let O : Set finitelySupportedComplexSeq :=
    ⋂ k ∈ J, (fun y : finitelySupportedComplexSeq ↦ y.1 k) ⁻¹' ({0}ᶜ : Set ℂ)
  have hO_open : IsOpen O := isOpen_biInter_finset fun k _ ↦
    isOpen_compl_singleton.preimage ((continuous_apply k).comp continuous_subtype_val)
  let y₀ : finitelySupportedComplexSeq := ⟨fun k ↦ if k ∈ J then 1 else 0,
    mem_finitelySupportedComplexSeq_iff.mpr <| J.finite_toSet.subset fun k hk ↦ by
      by_contra hkJ; rw [Finset.mem_coe] at hkJ; exact hk (by simp [hkJ])⟩
  obtain ⟨w, hwO, hwOrb⟩ := (isCodiskcyclicVector_iff.mp hx).inter_open_nonempty O hO_open
    ⟨y₀, Set.mem_iInter₂.mpr fun k hkJ ↦ by simp [y₀, hkJ]⟩
  obtain ⟨α, _, _, ⟨m, rfl⟩, rfl⟩ := mem_codiskOrbit_iff.mp hwOrb
  have hsub : J.image (fun k : ℤ ↦ k + m) ⊆ F := fun j hj ↦ by
    obtain ⟨k, hkJ, rfl⟩ := Finset.mem_image.mp hj
    have hwk : ((α • bilateralShiftCLM m x : finitelySupportedComplexSeq) : ℤ → ℂ) k ≠ 0 := by
      simpa using Set.mem_iInter₂.mp hwO k hkJ
    refine hx_fin.mem_toFinset.mpr fun h0 ↦ hwk ?_
    change α * (bilateralShiftCLM m x : ℤ → ℂ) k = 0
    rw [bilateralShiftCLM_apply_coe, h0, mul_zero]
  have hcard_le : (J.image (fun k : ℤ ↦ k + m)).card ≤ F.card := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective J (add_left_injective m)] at hcard_le
  have hJ_card : J.card = N + 1 := by simp [J]
  omega

/-- `Papers.«arxiv-2102.12174».finitelySupportedComplexSeq` is not a Baire space. -/
theorem not_baireSpace_finitelySupportedComplexSeq :
    ¬ BaireSpace finitelySupportedComplexSeq := fun _ ↦
  not_isCodiskcyclicSet_bilateralShiftSet isCodiskTransitiveSet_bilateralShiftSet.isCodiskcyclicSet

end NonBaireCounterexample

section CodiskcyclicityCriterion

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]

/-- A set of continuous linear operators $\Gamma \subseteq X \to_L[\mathbb{C}] X$ satisfies the
Criterion of Codiskcyclicity if there exist dense subsets $X_0, Y_0 \subseteq X$, sequences
$(\alpha_k)$ in $\mathbb{U}$ and $(T_k)$ in $\Gamma$, and maps $S_k : Y_0 \to X$ with
$\alpha_k \cdot T_k x \to 0$ on $X_0$, $\alpha_k^{-1} \cdot S_k y \to 0$, and $T_k(S_k y) \to y$. -/
def SatisfiesCodiskcyclicityCriterion (Γ : Set (X →L[ℂ] X)) : Prop :=
  ∃ (X₀ Y₀ : Set X) (α : ℕ → ℂ) (T : ℕ → X →L[ℂ] X) (S : ℕ → Y₀ → X),
    Dense X₀ ∧ Dense Y₀ ∧ (∀ k, α k ∈ codisk) ∧ (∀ k, T k ∈ Γ) ∧
      (∀ x ∈ X₀, Filter.Tendsto (fun k ↦ α k • T k x) Filter.atTop (nhds 0)) ∧
      (∀ y : Y₀, Filter.Tendsto (fun k ↦ (α k)⁻¹ • S k y) Filter.atTop (nhds 0)) ∧
      (∀ y : Y₀, Filter.Tendsto (fun k ↦ T k (S k y)) Filter.atTop (nhds (y : X)))

lemma satisfiesCodiskcyclicityCriterion_def (Γ : Set (X →L[ℂ] X)) :
    SatisfiesCodiskcyclicityCriterion Γ = (∃ (X₀ Y₀ : Set X) (α : ℕ → ℂ) (T : ℕ → X →L[ℂ] X)
      (S : ℕ → Y₀ → X), Dense X₀ ∧ Dense Y₀ ∧ (∀ k, α k ∈ codisk) ∧ (∀ k, T k ∈ Γ) ∧
        (∀ x ∈ X₀, Filter.Tendsto (fun k ↦ α k • T k x) Filter.atTop (nhds 0)) ∧
        (∀ y : Y₀, Filter.Tendsto (fun k ↦ (α k)⁻¹ • S k y) Filter.atTop (nhds 0)) ∧
        (∀ y : Y₀, Filter.Tendsto (fun k ↦ T k (S k y)) Filter.atTop (nhds (y : X)))) := rfl

@[simp, grind =]
lemma satisfiesCodiskcyclicityCriterion_iff {Γ : Set (X →L[ℂ] X)} :
    SatisfiesCodiskcyclicityCriterion Γ ↔ ∃ (X₀ Y₀ : Set X) (α : ℕ → ℂ) (T : ℕ → X →L[ℂ] X)
      (S : ℕ → Y₀ → X), Dense X₀ ∧ Dense Y₀ ∧ (∀ k, α k ∈ codisk) ∧ (∀ k, T k ∈ Γ) ∧
        (∀ x ∈ X₀, Filter.Tendsto (fun k ↦ α k • T k x) Filter.atTop (nhds 0)) ∧
        (∀ y : Y₀, Filter.Tendsto (fun k ↦ (α k)⁻¹ • S k y) Filter.atTop (nhds 0)) ∧
        (∀ y : Y₀, Filter.Tendsto (fun k ↦ T k (S k y)) Filter.atTop (nhds (y : X))) := Iff.rfl

/-- Total-map formulation of `Papers.«arxiv-2102.12174».SatisfiesCodiskcyclicityCriterion` with
$S : \mathbb{N} \to X \to X$. -/
theorem satisfiesCodiskcyclicityCriterion_iff_total {Γ : Set (X →L[ℂ] X)} :
    SatisfiesCodiskcyclicityCriterion Γ ↔ ∃ (X₀ Y₀ : Set X) (α : ℕ → ℂ) (T : ℕ → X →L[ℂ] X)
      (S : ℕ → X → X), Dense X₀ ∧ Dense Y₀ ∧ (∀ k, α k ∈ codisk) ∧ (∀ k, T k ∈ Γ) ∧
        (∀ x ∈ X₀, Filter.Tendsto (fun k ↦ α k • T k x) Filter.atTop (nhds 0)) ∧
        (∀ y ∈ Y₀, Filter.Tendsto (fun k ↦ (α k)⁻¹ • S k y) Filter.atTop (nhds 0)) ∧
        (∀ y ∈ Y₀, Filter.Tendsto (fun k ↦ T k (S k y)) Filter.atTop (nhds y)) := by
  classical
  rw [satisfiesCodiskcyclicityCriterion_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨X₀, Y₀, α, T, S, hX₀, hY₀, hα, hT, hTx, hSy, hTSy⟩
    let S' : ℕ → X → X := fun k y ↦ if hy : y ∈ Y₀ then S k ⟨y, hy⟩ else 0
    exact ⟨X₀, Y₀, α, T, S', hX₀, hY₀, hα, hT, hTx,
      fun y hy ↦ by simpa [S', hy] using hSy ⟨y, hy⟩,
      fun y hy ↦ by simpa [S', hy] using hTSy ⟨y, hy⟩⟩
  · rintro ⟨X₀, Y₀, α, T, S', hX₀, hY₀, hα, hT, hTx, hSy, hTSy⟩
    exact ⟨X₀, Y₀, α, T, fun k y ↦ S' k y.1, hX₀, hY₀, hα, hT, hTx,
      fun y ↦ hSy y.1 y.2, fun y ↦ hTSy y.1 y.2⟩

/-- A single continuous linear operator $T : X \to_L[\mathbb{C}] X$ satisfies the Criterion of
Codiskcyclicity if there exist dense subsets $X_0, Y_0 \subseteq X$, sequences $(\alpha_k)$ in
$\mathbb{U}$ and $(n_k)$ in $\mathbb{N}$, and maps $S_k : Y_0 \to X$ with
$\alpha_k \cdot (T^{n_k}) x \to 0$ on $X_0$, $\alpha_k^{-1} \cdot S_k y \to 0$, and
$(T^{n_k})(S_k y) \to y$. -/
def SatisfiesCodiskcyclicityCriterionCLM (T : X →L[ℂ] X) : Prop :=
  ∃ (X₀ Y₀ : Set X) (α : ℕ → ℂ) (n : ℕ → ℕ) (S : ℕ → Y₀ → X),
    Dense X₀ ∧ Dense Y₀ ∧ (∀ k, α k ∈ codisk) ∧
      (∀ x ∈ X₀, Filter.Tendsto (fun k ↦ α k • (T ^ n k) x) Filter.atTop (nhds 0)) ∧
      (∀ y : Y₀, Filter.Tendsto (fun k ↦ (α k)⁻¹ • S k y) Filter.atTop (nhds 0)) ∧
      (∀ y : Y₀, Filter.Tendsto (fun k ↦ (T ^ n k) (S k y)) Filter.atTop (nhds (y : X)))

lemma satisfiesCodiskcyclicityCriterionCLM_def (T : X →L[ℂ] X) :
    SatisfiesCodiskcyclicityCriterionCLM T = (∃ (X₀ Y₀ : Set X) (α : ℕ → ℂ) (n : ℕ → ℕ)
      (S : ℕ → Y₀ → X), Dense X₀ ∧ Dense Y₀ ∧ (∀ k, α k ∈ codisk) ∧
        (∀ x ∈ X₀, Filter.Tendsto (fun k ↦ α k • (T ^ n k) x) Filter.atTop (nhds 0)) ∧
        (∀ y : Y₀, Filter.Tendsto (fun k ↦ (α k)⁻¹ • S k y) Filter.atTop (nhds 0)) ∧
        (∀ y : Y₀, Filter.Tendsto (fun k ↦ (T ^ n k) (S k y)) Filter.atTop (nhds (y : X)))) := rfl

@[simp, grind =]
lemma satisfiesCodiskcyclicityCriterionCLM_iff {T : X →L[ℂ] X} :
    SatisfiesCodiskcyclicityCriterionCLM T ↔ ∃ (X₀ Y₀ : Set X) (α : ℕ → ℂ) (n : ℕ → ℕ)
      (S : ℕ → Y₀ → X), Dense X₀ ∧ Dense Y₀ ∧ (∀ k, α k ∈ codisk) ∧
        (∀ x ∈ X₀, Filter.Tendsto (fun k ↦ α k • (T ^ n k) x) Filter.atTop (nhds 0)) ∧
        (∀ y : Y₀, Filter.Tendsto (fun k ↦ (α k)⁻¹ • S k y) Filter.atTop (nhds 0)) ∧
        (∀ y : Y₀, Filter.Tendsto (fun k ↦ (T ^ n k) (S k y)) Filter.atTop (nhds (y : X))) :=
  Iff.rfl

/-- A single continuous linear operator $T : X \to_L[\mathbb{C}] X$ satisfies the Criterion of
Codiskcyclicity if and only if `powersSet T` satisfies the Criterion of Codiskcyclicity. -/
theorem satisfiesCodiskcyclicityCriterionCLM_iff_powersSet (T : X →L[ℂ] X) :
    SatisfiesCodiskcyclicityCriterionCLM T ↔ SatisfiesCodiskcyclicityCriterion (powersSet T) := by
  rw [satisfiesCodiskcyclicityCriterionCLM_iff, satisfiesCodiskcyclicityCriterion_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨X₀, Y₀, α, n, S, hX₀, hY₀, hα, hTx, hSy, hTSy⟩
    exact ⟨X₀, Y₀, α, fun k ↦ T ^ n k, S, hX₀, hY₀, hα,
      fun k ↦ mem_powersSet_iff.mpr ⟨n k, rfl⟩, hTx, hSy, hTSy⟩
  · rintro ⟨X₀, Y₀, α, TSeq, S, hX₀, hY₀, hα, hTSeq, hTx, hSy, hTSy⟩
    choose n hn using fun k ↦ mem_powersSet_iff.mp (hTSeq k)
    exact ⟨X₀, Y₀, α, n, S, hX₀, hY₀, hα, fun x hx ↦ by simpa only [hn] using hTx x hx,
      hSy, fun y ↦ by simpa only [hn] using hTSy y⟩

end CodiskcyclicityCriterion

section CriterionConsequences

/-- On any complex topological module $X$ whose addition forms a topological group, every operator
set $\Gamma$ satisfying the Criterion of Codiskcyclicity is codisk transitive. -/
theorem SatisfiesCodiskcyclicityCriterion.isCodiskTransitiveSet {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] {Γ : Set (X →L[ℂ] X)}
    (h : SatisfiesCodiskcyclicityCriterion Γ) : IsCodiskTransitiveSet Γ := by
  obtain ⟨X₀, Y₀, α, T, S, hX₀, hY₀, hα, hT, hTx, hSy, hTSy⟩ :=
    satisfiesCodiskcyclicityCriterion_iff.mp h
  rw [isCodiskTransitiveSet_iff]
  intro U V hU hUne hV hVne
  obtain ⟨x₀, hx₀U, hx₀X⟩ := hX₀.inter_open_nonempty U hU hUne
  obtain ⟨y₀, hy₀V, hy₀Y⟩ := hY₀.inter_open_nonempty V hV hVne
  let y : Y₀ := ⟨y₀, hy₀Y⟩
  let z : ℕ → X := fun k ↦ x₀ + (α k)⁻¹ • S k y
  have hz_lim : Filter.Tendsto z Filter.atTop (nhds x₀) := by
    simpa [z] using (tendsto_const_nhds (x := x₀)).add (hSy y)
  have hTz_eq : ∀ k : ℕ, α k • T k (z k) = α k • T k x₀ + T k (S k y) := fun k ↦ by
    rw [map_add, map_smul, smul_add, smul_inv_smul₀ (ne_zero_of_mem_codisk (hα k))]
  have hTz_lim : Filter.Tendsto (fun k ↦ α k • T k (z k)) Filter.atTop (nhds y₀) := by
    simp_rw [hTz_eq]; simpa [y] using (hTx x₀ hx₀X).add (hTSy y)
  obtain ⟨k, hkU, hkV⟩ :=
    ((hz_lim.eventually (hU.mem_nhds hx₀U)).and (hTz_lim.eventually (hV.mem_nhds hy₀V))).exists
  exact ⟨α k, hα k, T k, hT k, α k • T k (z k),
    ⟨α k • z k, Set.smul_mem_smul_set hkU, map_smul (T k) (α k) (z k)⟩, hkV⟩

/-- Every single operator $T : X \to_L[\mathbb{C}] X$ satisfying the Criterion of Codiskcyclicity on
a complex topological additive group is codisk transitive. -/
theorem SatisfiesCodiskcyclicityCriterionCLM.isCodiskTransitiveCLM {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] {T : X →L[ℂ] X}
    (h : SatisfiesCodiskcyclicityCriterionCLM T) : IsCodiskTransitiveCLM T :=
  (isCodiskTransitiveCLM_iff_isCodiskTransitiveSet_powersSet T).mpr
    ((satisfiesCodiskcyclicityCriterionCLM_iff_powersSet T).mp h).isCodiskTransitiveSet

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [ContinuousSMul ℂ X] [SecondCountableTopology X] [BaireSpace X]

/-- On a second-countable Baire complex topological vector space $X$, every operator set $\Gamma$
satisfying the Criterion of Codiskcyclicity has dense $\mathbb{U}C(\Gamma)$. -/
theorem SatisfiesCodiskcyclicityCriterion.dense_codiskcyclicVectors {Γ : Set (X →L[ℂ] X)}
    (h : SatisfiesCodiskcyclicityCriterion Γ) : Dense (codiskcyclicVectors Γ) :=
  h.isCodiskTransitiveSet.dense_codiskcyclicVectors

/-- On a second-countable Baire complex topological vector space $X$, every operator set $\Gamma$
satisfying the Criterion of Codiskcyclicity is codiskcyclic. -/
theorem SatisfiesCodiskcyclicityCriterion.isCodiskcyclicSet {Γ : Set (X →L[ℂ] X)}
    (h : SatisfiesCodiskcyclicityCriterion Γ) : IsCodiskcyclicSet Γ :=
  h.isCodiskTransitiveSet.isCodiskcyclicSet

/-- On a second-countable Baire complex topological vector space $X$, every single operator $T$
satisfying the Criterion of Codiskcyclicity is codiskcyclic. -/
theorem SatisfiesCodiskcyclicityCriterionCLM.isCodiskcyclicCLM {T : X →L[ℂ] X}
    (h : SatisfiesCodiskcyclicityCriterionCLM T) : IsCodiskcyclicCLM T :=
  (isCodiskcyclicCLM_iff_isCodiskcyclicSet_powersSet T).mpr
    ((satisfiesCodiskcyclicityCriterionCLM_iff_powersSet T).mp h).isCodiskcyclicSet

end CriterionConsequences

end

end Papers.arxiv_2102_12174
