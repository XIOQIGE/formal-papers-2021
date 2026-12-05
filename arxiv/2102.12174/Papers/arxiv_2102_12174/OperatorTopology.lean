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

public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
public import Papers.arxiv_2102_12174.Transitivity

import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Strict Codisk Transitivity, Strong Operator Topology, and Codiskcyclic Transitivity

This module formalizes strict codisk transitivity, strong operator topology (SOT) density and
closure properties via `PointwiseConvergenceCLM` (`X →Lₚₜ[ℂ] X`), codisk-ray avoidance sets,
codiskcyclic transitivity, and SOT-closure invariance of codiskcyclic vectors from Section 3
(lines 474–647) of Mohamed Amouch and Otmane Benchiheb, *Codiskcyclic sets of operators on complex
topological vector spaces* (`arXiv:2102.12174v1`).

## Main declarations

- `Papers.«arxiv-2102.12174».IsStrictlyCodiskTransitiveSet`,
  `Papers.«arxiv-2102.12174».IsStrictlyCodiskTransitiveCLM`: strict codisk transitivity for
  operator sets and single operators, bridged to `powersSet`, codisk transitivity,
  codiskcyclicity, and similarity
  (`Papers.«arxiv-2102.12174».AreSimilar.isStrictlyCodiskTransitiveSet_iff`).
- `Papers.«arxiv-2102.12174».toSOT`, `Papers.«arxiv-2102.12174».IsSOTDense`,
  `Papers.«arxiv-2102.12174».sotClosure`, `Papers.«arxiv-2102.12174».IsSOTDenseSubtype`,
  `Papers.«arxiv-2102.12174».IsDenseSubtype`: strong operator topology equivalence with
  `X →Lₚₜ[ℂ] X`, SOT density, SOT closure, and subspace density characterizations.
- `Papers.«arxiv-2102.12174».codiskRay`, `Papers.«arxiv-2102.12174».avoidCodiskRaySet`: the codisk
  ray $\mathbb{U}_x$ and the avoidance operator set
  $\Gamma_{xy} = \{T \mid y \notin \mathbb{U}_{T x}\}$, together with dimension-$1$
  counterexamples on $\mathbb{C}$
  (`Papers.«arxiv-2102.12174».not_isSOTDense_avoidCodiskRaySet_complex_one_inv_two`,
  `Papers.«arxiv-2102.12174».isStrictlyCodiskTransitiveSet_of_isSOTDense_complex`) and the repaired
  characterizations in complex dimension at least $2$
  (`Papers.«arxiv-2102.12174».isSOTDense_avoidCodiskRaySet`,
  `Papers.«arxiv-2102.12174».dense_avoidCodiskRaySet`,
  `Papers.«arxiv-2102.12174».isSOTDense_and_not_isStrictlyCodiskTransitiveSet_iff`,
  `Papers.«arxiv-2102.12174».dense_and_not_isStrictlyCodiskTransitiveSet_iff`,
  `Papers.«arxiv-2102.12174».exists_subset_sotClosure_eq_univ_not_isStrictlyCodiskTransitiveSet`).
- `Papers.«arxiv-2102.12174».IsCodiskcyclicTransitiveSet`,
  `Papers.«arxiv-2102.12174».IsCodiskcyclicTransitiveCLM`,
  `Papers.«arxiv-2102.12174».codiskcyclicVectors_sotClosure`,
  `Papers.«arxiv-2102.12174».isCodiskcyclicTransitiveSet_sotClosure_iff`: codiskcyclic transitivity
  $\mathbb{U}C(\Gamma) = X \setminus \{0\}$, similarity invariance, and invariance of
  $\mathbb{U}C(\Gamma)$ under SOT closure.

## Source correspondence

Corresponds to Section 3 (`main.tex`, lines 474–647, `arXiv:2102.12174v1`):

- Definition 3.8 (`main.tex`, lines 477–481):
  `Papers.«arxiv-2102.12174».IsStrictlyCodiskTransitiveSet`,
  `Papers.«arxiv-2102.12174».isStrictlyCodiskTransitiveSet_iff_subset_codiskOrbit`,
  `Papers.«arxiv-2102.12174».IsStrictlyCodiskTransitiveSet.mono`,
  `Papers.«arxiv-2102.12174».IsStrictlyCodiskTransitiveSet.nonempty`,
  `Papers.«arxiv-2102.12174».isStrictlyCodiskTransitiveSet_allRankOneSet`.
- Remark 3.9 (`main.tex`, lines 483–488):
  `Papers.«arxiv-2102.12174».IsStrictlyCodiskTransitiveCLM`,
  `isStrictlyCodiskTransitiveCLM_iff_isStrictlyCodiskTransitiveSet_powersSet`.
- Proposition 3.10 (`main.tex`, lines 501–511):
  `Papers.«arxiv-2102.12174».IsStrictlyCodiskTransitiveSet.isCodiskTransitiveSet`,
  `Papers.«arxiv-2102.12174».IsStrictlyCodiskTransitiveSet.isCodiskcyclicVector`,
  `Papers.«arxiv-2102.12174».IsStrictlyCodiskTransitiveSet.isCodiskcyclicSet`.
- Proposition 3.11 (`main.tex`, lines 517–525):
  `Papers.«arxiv-2102.12174».AreSimilar.isStrictlyCodiskTransitiveSet`,
  `Papers.«arxiv-2102.12174».AreSimilar.isStrictlyCodiskTransitiveSet_iff`.
- Strong operator topology preliminaries (`main.tex`, lines 528–535):
  `Papers.«arxiv-2102.12174».toSOT`, `Papers.«arxiv-2102.12174».continuous_toSOT`,
  `Papers.«arxiv-2102.12174».IsSOTDense`, `Papers.«arxiv-2102.12174».Dense.isSOTDense`,
  `Papers.«arxiv-2102.12174».sotClosure`, `Papers.«arxiv-2102.12174».subset_sotClosure`,
  `Papers.«arxiv-2102.12174».sotClosure_eq_univ_iff_isSOTDense`,
  `Papers.«arxiv-2102.12174».IsSOTDenseSubtype`,
  `Papers.«arxiv-2102.12174».isSOTDenseSubtype_iff_subset_closure`,
  `Papers.«arxiv-2102.12174».IsDenseSubtype`,
  `Papers.«arxiv-2102.12174».isDenseSubtype_iff_subset_closure`,
  `Papers.«arxiv-2102.12174».codiskRay`,
  `Papers.«arxiv-2102.12174».codiskRay_eq_codiskSMulSet_singleton`,
  `Papers.«arxiv-2102.12174».avoidCodiskRaySet`,
  `Papers.«arxiv-2102.12174».not_isStrictlyCodiskTransitiveSet_avoidCodiskRaySet`.
- Theorem 3.12 (`main.tex`, lines 537–564):
  `Papers.«arxiv-2102.12174».inv_two_notMem_codiskRay_one`,
  `Papers.«arxiv-2102.12174».not_isSOTDense_avoidCodiskRaySet_complex_one_inv_two`,
  `Papers.«arxiv-2102.12174».not_dense_avoidCodiskRaySet_complex_one_inv_two`,
  `Papers.«arxiv-2102.12174».isStrictlyCodiskTransitiveSet_of_isSOTDense_complex`,
  `Papers.«arxiv-2102.12174».isStrictlyCodiskTransitiveSet_of_dense_complex`,
  `Papers.«arxiv-2102.12174».isSOTDense_avoidCodiskRaySet`,
  `Papers.«arxiv-2102.12174».dense_avoidCodiskRaySet`,
  `Papers.«arxiv-2102.12174».isSOTDense_and_not_isStrictlyCodiskTransitiveSet_iff`,
  `Papers.«arxiv-2102.12174».dense_and_not_isStrictlyCodiskTransitiveSet_iff`.
- Corollary 3.13 (`main.tex`, lines 566–573) in `Papers.«arxiv-2102.12174»`:
  `not_exists_subset_sotClosure_eq_univ_not_isStrictlyCodiskTransitiveSet_complex`,
  `exists_subset_sotClosure_eq_univ_not_isStrictlyCodiskTransitiveSet`,
  `exists_subset_sotClosure_eq_univ_not_isStrictlyCodiskTransitiveSet_pi_nat`,
  `exists_subset_closure_eq_univ_not_isStrictlyCodiskTransitiveSet`.
- Definition 3.14 (`main.tex`, lines 579–582):
  `Papers.«arxiv-2102.12174».IsCodiskcyclicTransitiveSet`,
  `Papers.«arxiv-2102.12174».isCodiskcyclicTransitiveSet_iff_forall_ne_zero`,
  `Papers.«arxiv-2102.12174».IsStrictlyCodiskTransitiveSet.isCodiskcyclicTransitiveSet`,
  `Papers.«arxiv-2102.12174».isCodiskcyclicTransitiveSet_dyadicScaleIdSet`.
- Remark 3.15 (`main.tex`, lines 584–588):
  `Papers.«arxiv-2102.12174».IsCodiskcyclicTransitiveCLM`,
  `isCodiskcyclicTransitiveCLM_iff_isCodiskcyclicTransitiveSet_powersSet`.
- Proposition 3.16 (`main.tex`, lines 591–599):
  `Papers.«arxiv-2102.12174».IsCodiskcyclicTransitiveSet.isCodiskcyclicSet`,
  `Papers.«arxiv-2102.12174».IsCodiskcyclicTransitiveSet.isCodiskTransitiveSet`.
- Proposition 3.17 (`main.tex`, lines 610–617):
  `Papers.«arxiv-2102.12174».AreSimilar.image_codiskcyclicVectors_eq`,
  `Papers.«arxiv-2102.12174».AreSimilar.isCodiskcyclicTransitiveSet`,
  `Papers.«arxiv-2102.12174».AreSimilar.isCodiskcyclicTransitiveSet_iff`.
- Proposition 3.18 (`main.tex`, lines 624–633):
  `Papers.«arxiv-2102.12174».closure_codiskOrbit_sotClosure`,
  `Papers.«arxiv-2102.12174».isCodiskcyclicVector_sotClosure_iff`,
  `Papers.«arxiv-2102.12174».codiskcyclicVectors_sotClosure`,
  `Papers.«arxiv-2102.12174».isCodiskcyclicSet_sotClosure_iff`.
- Corollary 3.19 (`main.tex`, lines 635–645):
  `Papers.«arxiv-2102.12174».isCodiskcyclicTransitiveSet_sotClosure_iff`.

## Formalization notes

- **Theorem 3.12 and Corollary 3.13 (`arXiv:2102.12174v1`, lines 537–573) — statement discrepancy in
  omitted dimension hypothesis $2 \le \dim_{\mathbb{C}} X$**: On the one-dimensional complex
  topological vector space $X = \mathbb{C}$, the nonzero vectors $x = 1$ and $y = 2^{-1}$ satisfy
  $y \notin \mathbb{U}_x$ (`Papers.«arxiv-2102.12174».inv_two_notMem_codiskRay_one`), yet every
  operator $T \in \mathbb{C} \to_L[\mathbb{C}] \mathbb{C}$ with $0 < \|T(1)\| < 2^{-1}$ satisfies
  $(2^{-1} \cdot T(1)^{-1}) \cdot T(1) = 2^{-1}$ with $2^{-1} \cdot T(1)^{-1} \in \mathbb{U}$, so
  the nonempty SOT-open neighborhood around $(4^{-1}) \cdot \mathrm{id}_{\mathbb{C}}$ is disjoint
  from $\Gamma_{1, 2^{-1}}$
  (`Papers.«arxiv-2102.12174».not_isSOTDense_avoidCodiskRaySet_complex_one_inv_two`,
  `Papers.«arxiv-2102.12174».not_dense_avoidCodiskRaySet_complex_one_inv_two`). More generally,
  every SOT-dense (hence every operator-norm dense) subset
  $\Gamma \subseteq \mathbb{C} \to_L[\mathbb{C}] \mathbb{C}$ is strictly codisk transitive
  (`Papers.«arxiv-2102.12174».isStrictlyCodiskTransitiveSet_of_isSOTDense_complex`), so $\mathbb{C}$
  admits no SOT-dense non-strictly-codisk-transitive subset
  (`not_exists_subset_sotClosure_eq_univ_not_isStrictlyCodiskTransitiveSet_complex`);
  in line 550 of the proof, the identity perturbation $S_n = S + n^{-1} I$ stays inside the interior
  of $\mathbb{D} \cdot y$ when $S x = (4^{-1}) \cdot 1$ and $y = 2^{-1}$. Under two-dimensional
  linear independence ($\exists u, v \in X$, linearly independent over $\mathbb{C}$) on a Hausdorff
  locally convex complex topological vector space (or any complex normed space), perturbing by a
  rank-one operator into a direction outside $\mathbb{C} \cdot y$ makes the open subset
  $\{T \mid T x \notin \mathbb{D} \cdot \{y\}\} \subseteq \Gamma_{xy}$ dense in both the bounded
  convergence (operator-norm) topology and the strong operator topology, restoring all assertions of
  Theorem 3.12 and Corollary 3.13 (`Papers.«arxiv-2102.12174».isSOTDense_avoidCodiskRaySet`,
  `Papers.«arxiv-2102.12174».dense_avoidCodiskRaySet`,
  `Papers.«arxiv-2102.12174».isSOTDense_and_not_isStrictlyCodiskTransitiveSet_iff`,
  `Papers.«arxiv-2102.12174».dense_and_not_isStrictlyCodiskTransitiveSet_iff`,
  `Papers.«arxiv-2102.12174».exists_subset_sotClosure_eq_univ_not_isStrictlyCodiskTransitiveSet`,
  `Papers.«arxiv-2102.12174».exists_subset_closure_eq_univ_not_isStrictlyCodiskTransitiveSet`). Note
  also that in line 560, $\Gamma_{xy}$ itself contains $\ker(\mathrm{eval}_x)$ and is not open at
  $0$, whereas its open dense subset $\{T \mid T x \notin \mathbb{D} \cdot \{y\}\}$ suffices for
  the intersection argument in Corollary 3.13 while subspace density transitivity suffices in
  Theorem 3.12.
-/

@[expose] public section

namespace Papers.arxiv_2102_12174

open scoped Pointwise Topology

noncomputable section

/-! ### Strict Codisk Transitivity -/

section StrictCodiskTransitivity

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]

/-- A set of continuous linear operators $\Gamma \subseteq X \to_L[\mathbb{C}] X$ is strictly codisk
transitive if for every pair of nonzero vectors $x, y \in X$, there exist $\alpha \in \mathbb{U}$
and $T \in \Gamma$ such that $\alpha \cdot T x = y$. -/
def IsStrictlyCodiskTransitiveSet (Γ : Set (X →L[ℂ] X)) : Prop :=
  ∀ x y : X, x ≠ 0 → y ≠ 0 → ∃ α ∈ codisk, ∃ T ∈ Γ, α • T x = y

lemma isStrictlyCodiskTransitiveSet_def (Γ : Set (X →L[ℂ] X)) :
    IsStrictlyCodiskTransitiveSet Γ =
      (∀ x y : X, x ≠ 0 → y ≠ 0 → ∃ α ∈ codisk, ∃ T ∈ Γ, α • T x = y) := rfl

@[simp, grind =]
lemma isStrictlyCodiskTransitiveSet_iff {Γ : Set (X →L[ℂ] X)} :
    IsStrictlyCodiskTransitiveSet Γ ↔
      ∀ x y : X, x ≠ 0 → y ≠ 0 → ∃ α ∈ codisk, ∃ T ∈ Γ, α • T x = y := Iff.rfl

/-- Characterization of `Papers.«arxiv-2102.12174».IsStrictlyCodiskTransitiveSet` via containment
of all nonzero vectors in `codiskOrbit Γ x` for every nonzero $x \in X$. -/
theorem isStrictlyCodiskTransitiveSet_iff_subset_codiskOrbit {Γ : Set (X →L[ℂ] X)} :
    IsStrictlyCodiskTransitiveSet Γ ↔ ∀ x : X, x ≠ 0 → {y : X | y ≠ 0} ⊆ codiskOrbit Γ x := by
  simp only [isStrictlyCodiskTransitiveSet_iff, Set.subset_def, Set.mem_ofPred_eq,
    mem_codiskOrbit_iff]
  exact ⟨fun h x hx y hy ↦ h x y hx hy, fun h x y hx hy ↦ h x hx y hy⟩

/-- Monotonicity of `Papers.«arxiv-2102.12174».IsStrictlyCodiskTransitiveSet` under operator-set
inclusion. -/
theorem IsStrictlyCodiskTransitiveSet.mono {Γ₁ Γ₂ : Set (X →L[ℂ] X)} (h : Γ₁ ⊆ Γ₂)
    (hΓ₁ : IsStrictlyCodiskTransitiveSet Γ₁) : IsStrictlyCodiskTransitiveSet Γ₂ :=
  fun x y hx hy ↦ by
    obtain ⟨α, hα, T, hT, hTx⟩ := isStrictlyCodiskTransitiveSet_iff.mp hΓ₁ x y hx hy
    exact ⟨α, hα, T, h hT, hTx⟩

/-- On a nontrivial complex topological module $X$, every strictly codisk transitive operator set
$\Gamma$ is nonempty. -/
lemma IsStrictlyCodiskTransitiveSet.nonempty [Nontrivial X] {Γ : Set (X →L[ℂ] X)}
    (hΓ : IsStrictlyCodiskTransitiveSet Γ) : Γ.Nonempty := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  obtain ⟨_, _, T, hT, _⟩ := isStrictlyCodiskTransitiveSet_iff.mp hΓ x x hx hx
  exact ⟨T, hT⟩

/-- A single continuous linear operator $T : X \to_L[\mathbb{C}] X$ is strictly codisk transitive if
for every pair of nonzero vectors $x, y \in X$, there exist $\alpha \in \mathbb{U}$ and
$n \in \mathbb{N}$ such that $\alpha \cdot (T^n) x = y$. -/
def IsStrictlyCodiskTransitiveCLM (T : X →L[ℂ] X) : Prop :=
  ∀ x y : X, x ≠ 0 → y ≠ 0 → ∃ α ∈ codisk, ∃ n : ℕ, α • (T ^ n) x = y

lemma isStrictlyCodiskTransitiveCLM_def (T : X →L[ℂ] X) :
    IsStrictlyCodiskTransitiveCLM T =
      (∀ x y : X, x ≠ 0 → y ≠ 0 → ∃ α ∈ codisk, ∃ n : ℕ, α • (T ^ n) x = y) := rfl

@[simp, grind =]
lemma isStrictlyCodiskTransitiveCLM_iff {T : X →L[ℂ] X} :
    IsStrictlyCodiskTransitiveCLM T ↔
      ∀ x y : X, x ≠ 0 → y ≠ 0 → ∃ α ∈ codisk, ∃ n : ℕ, α • (T ^ n) x = y := Iff.rfl

/-- A single continuous linear operator $T : X \to_L[\mathbb{C}] X$ is strictly codisk transitive if
and only if its power set `powersSet T` is strictly codisk transitive. -/
theorem isStrictlyCodiskTransitiveCLM_iff_isStrictlyCodiskTransitiveSet_powersSet
    (T : X →L[ℂ] X) :
    IsStrictlyCodiskTransitiveCLM T ↔ IsStrictlyCodiskTransitiveSet (powersSet T) := by
  rw [isStrictlyCodiskTransitiveCLM_iff, isStrictlyCodiskTransitiveSet_iff]
  refine forall₄_congr fun _ _ _ _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun ⟨n, hEq⟩ ↦ ⟨T ^ n, mem_powersSet_iff.mpr ⟨n, rfl⟩, hEq⟩, ?_⟩
  rintro ⟨S, hS, hEq⟩
  obtain ⟨n, rfl⟩ := mem_powersSet_iff.mp hS
  exact ⟨n, hEq⟩

end StrictCodiskTransitivity

section StrictCodiskImplications

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [ContinuousSMul ℂ X]

private lemma exists_ne_zero_mem_of_isOpen [Nontrivial X] {U : Set X}
    (hU : IsOpen U) (hUne : U.Nonempty) : ∃ y ∈ U, y ≠ 0 := by
  obtain ⟨u, hu⟩ := hUne
  rcases ne_or_eq u 0 with hne | rfl
  · exact ⟨u, hu, hne⟩
  · obtain ⟨z, hz⟩ := exists_ne (0 : X)
    have hnhds : (fun c : ℂ ↦ c • z) ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
      (hU.preimage (continuous_id.smul continuous_const)).mem_nhds (by simpa using hu)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let c : ℂ := ((ε / 2 : ℝ) : ℂ)
    have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hc_ball : c ∈ Metric.ball (0 : ℂ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    exact ⟨c • z, hball hc_ball, fun h0 ↦ hz (by rw [← inv_smul_smul₀ hc_ne z, h0, smul_zero])⟩

private lemma dense_setOf_ne_zero [Nontrivial X] : Dense {y : X | y ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨y, hyU, hy0⟩ := exists_ne_zero_mem_of_isOpen hU hUne
  exact ⟨y, hyU, hy0⟩

/-- On a nontrivial complex topological module $X$ with continuous scalar multiplication, every
strictly codisk transitive operator set $\Gamma$ is codisk transitive. -/
theorem IsStrictlyCodiskTransitiveSet.isCodiskTransitiveSet [Nontrivial X]
    {Γ : Set (X →L[ℂ] X)} (hΓ : IsStrictlyCodiskTransitiveSet Γ) :
    IsCodiskTransitiveSet Γ := by
  rw [isCodiskTransitiveSet_iff]
  intro U V hU hUne hV hVne
  obtain ⟨x, hxU, hx0⟩ := exists_ne_zero_mem_of_isOpen hU hUne
  obtain ⟨y, hyV, hy0⟩ := exists_ne_zero_mem_of_isOpen hV hVne
  obtain ⟨α, hα, T, hT, hTx⟩ := isStrictlyCodiskTransitiveSet_iff.mp hΓ x y hx0 hy0
  exact ⟨α, hα, T, hT, y, ⟨α • x, Set.smul_mem_smul_set hxU, by rw [map_smul, hTx]⟩, hyV⟩

/-- On a nontrivial complex topological module $X$ with continuous scalar multiplication, if
$\Gamma$ is strictly codisk transitive, then every nonzero vector $x \in X$ is a codiskcyclic vector
for $\Gamma$. -/
theorem IsStrictlyCodiskTransitiveSet.isCodiskcyclicVector [Nontrivial X]
    {Γ : Set (X →L[ℂ] X)} {x : X} (hΓ : IsStrictlyCodiskTransitiveSet Γ) (hx : x ≠ 0) :
    IsCodiskcyclicVector Γ x := by
  rw [isCodiskcyclicVector_iff]
  exact dense_setOf_ne_zero.mono (isStrictlyCodiskTransitiveSet_iff_subset_codiskOrbit.mp hΓ x hx)

/-- On a nontrivial complex topological module $X$ with continuous scalar multiplication, every
strictly codisk transitive operator set $\Gamma$ is codiskcyclic (without Baire or
second-countability assumptions). -/
theorem IsStrictlyCodiskTransitiveSet.isCodiskcyclicSet [Nontrivial X]
    {Γ : Set (X →L[ℂ] X)} (hΓ : IsStrictlyCodiskTransitiveSet Γ) :
    IsCodiskcyclicSet Γ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact isCodiskcyclicSet_iff.mpr ⟨x, hΓ.isCodiskcyclicVector hx⟩

end StrictCodiskImplications

section StrictCodiskSimilarity

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]

/-- Strict codisk transitivity of operator sets transfers forward under similarity. -/
theorem AreSimilar.isStrictlyCodiskTransitiveSet {Γ : Set (X →L[ℂ] X)} {Γ₁ : Set (Y →L[ℂ] Y)}
    (h : AreSimilar Γ Γ₁) (hΓ : IsStrictlyCodiskTransitiveSet Γ) :
    IsStrictlyCodiskTransitiveSet Γ₁ := by
  obtain ⟨φ, h₁, _⟩ := areSimilar_iff.mp h
  rw [isStrictlyCodiskTransitiveSet_iff] at hΓ ⊢
  intro x y hx hy
  have ha : φ.symm x ≠ 0 := φ.symm.map_ne_zero_iff.mpr hx
  have hb : φ.symm y ≠ 0 := φ.symm.map_ne_zero_iff.mpr hy
  obtain ⟨α, hα, T, hT, hTab⟩ := hΓ (φ.symm x) (φ.symm y) ha hb
  obtain ⟨S, hS, hcomp⟩ := intertwinesSet_iff.mp h₁ T hT
  have heval : S x = φ (T (φ.symm x)) := by
    simpa using DFunLike.congr_fun hcomp (φ.symm x)
  refine ⟨α, hα, S, hS, ?_⟩
  rw [heval, ← map_smul, hTab, φ.apply_symm_apply]

/-- Similar operator sets are simultaneously strictly codisk transitive or non-strictly-codisk
transitive. -/
theorem AreSimilar.isStrictlyCodiskTransitiveSet_iff {Γ : Set (X →L[ℂ] X)} {Γ₁ : Set (Y →L[ℂ] Y)}
    (h : AreSimilar Γ Γ₁) :
    IsStrictlyCodiskTransitiveSet Γ ↔ IsStrictlyCodiskTransitiveSet Γ₁ :=
  ⟨h.isStrictlyCodiskTransitiveSet, h.symm.isStrictlyCodiskTransitiveSet⟩

end StrictCodiskSimilarity

/-! ### Strong Operator Topology via `PointwiseConvergenceCLM` -/

section StrongOperatorTopology

/-- The canonical bijection between `X →L[ℂ] X` and the pointwise-convergence (strong operator
topology) space `X →Lₚₜ[ℂ] X`. -/
def toSOT (X : Type*) [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] :
    (X →L[ℂ] X) ≃ (X →Lₚₜ[ℂ] X) :=
  UniformConvergenceCLM.ofFun (RingHom.id ℂ) X {s : Set X | Set.Finite s}

lemma toSOT_def (X : Type*) [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] :
    toSOT X = UniformConvergenceCLM.ofFun (RingHom.id ℂ) X {s : Set X | Set.Finite s} := rfl

@[simp, grind =]
lemma toSOT_apply {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (T : X →L[ℂ] X) (x : X) : toSOT X T x = T x := rfl

@[simp, grind =]
lemma toSOT_symm_apply {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (S : X →Lₚₜ[ℂ] X) (x : X) : (toSOT X).symm S x = S x := rfl

/-- The canonical map `toSOT X : (X →L[ℂ] X) → (X →Lₚₜ[ℂ] X)` from the bounded-convergence topology
(operator-norm topology on normed spaces) to the strong operator topology is continuous. -/
theorem continuous_toSOT (X : Type*) [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] : Continuous (toSOT X) :=
  (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) X X).continuous

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]

/-- A set of continuous linear operators $\Gamma \subseteq X \to_L[\mathbb{C}] X$ is dense in the
strong operator topology (SOT-dense) if its image `toSOT X '' Γ` is dense in `X →Lₚₜ[ℂ] X`. -/
def IsSOTDense (Γ : Set (X →L[ℂ] X)) : Prop := Dense (toSOT X '' Γ)

lemma isSOTDense_def (Γ : Set (X →L[ℂ] X)) : IsSOTDense Γ = Dense (toSOT X '' Γ) := rfl

@[simp, grind =]
lemma isSOTDense_iff {Γ : Set (X →L[ℂ] X)} : IsSOTDense Γ ↔ Dense (toSOT X '' Γ) := Iff.rfl

/-- Every subset $\Gamma \subseteq X \to_L[\mathbb{C}] X$ that is dense in `X →L[ℂ] X` (in
particular, operator-norm dense when $X$ is a normed space) is SOT-dense. -/
theorem Dense.isSOTDense [ContinuousSMul ℂ X] {Γ : Set (X →L[ℂ] X)} (hΓ : Dense Γ) :
    IsSOTDense Γ := by
  rw [isSOTDense_iff]
  exact (toSOT X).surjective.denseRange.dense_image (continuous_toSOT X) hΓ

/-- The strong operator topology closure $\overline{\Gamma}^{\mathrm{SOT}}$ of a set of operators
$\Gamma \subseteq X \to_L[\mathbb{C}] X$, pulled back from `closure (toSOT X '' Γ)`. -/
def sotClosure (Γ : Set (X →L[ℂ] X)) : Set (X →L[ℂ] X) :=
  (toSOT X).symm '' closure (toSOT X '' Γ)

lemma sotClosure_def (Γ : Set (X →L[ℂ] X)) :
    sotClosure Γ = (toSOT X).symm '' closure (toSOT X '' Γ) := rfl

@[simp, grind =]
lemma mem_sotClosure_iff {Γ : Set (X →L[ℂ] X)} {T : X →L[ℂ] X} :
    T ∈ sotClosure Γ ↔ toSOT X T ∈ closure (toSOT X '' Γ) := by
  simp only [sotClosure, Set.mem_image, Equiv.symm_apply_eq, exists_eq_right]

@[simp]
lemma image_toSOT_sotClosure (Γ : Set (X →L[ℂ] X)) :
    toSOT X '' sotClosure Γ = closure (toSOT X '' Γ) := by
  ext S; simp

/-- Every operator set $\Gamma$ is contained in its SOT-closure `sotClosure Γ`. -/
lemma subset_sotClosure (Γ : Set (X →L[ℂ] X)) : Γ ⊆ sotClosure Γ :=
  fun T hT ↦ mem_sotClosure_iff.mpr (subset_closure ⟨T, hT, rfl⟩)

/-- Monotonicity of `Papers.«arxiv-2102.12174».sotClosure` under operator-set inclusion. -/
lemma sotClosure_mono {Γ₁ Γ₂ : Set (X →L[ℂ] X)} (h : Γ₁ ⊆ Γ₂) :
    sotClosure Γ₁ ⊆ sotClosure Γ₂ :=
  fun _ hT ↦ mem_sotClosure_iff.mpr (closure_mono (Set.image_mono h) (mem_sotClosure_iff.mp hT))

/-- The SOT-closure of $\Gamma$ equals `Set.univ` if and only if $\Gamma$ is SOT-dense. -/
theorem sotClosure_eq_univ_iff_isSOTDense {Γ : Set (X →L[ℂ] X)} :
    sotClosure Γ = Set.univ ↔ IsSOTDense Γ := by
  rw [Set.eq_univ_iff_forall, isSOTDense_iff, dense_iff_closure_eq, Set.eq_univ_iff_forall]
  simp only [mem_sotClosure_iff]
  exact (toSOT X).forall_congr_left

private lemma subtype_dense_iff_subset_closure {Y : Type*} [TopologicalSpace Y] {A B : Set Y}
    (hAB : A ⊆ B) :
    Dense ((Subtype.val : B → Y) ⁻¹' A) ↔ B ⊆ closure A := by
  rw [dense_iff_inter_open]
  refine ⟨fun hd y hyB ↦ mem_closure_iff.mpr fun O hO hyO ↦ ?_, fun hsub U hU ⟨⟨y, hyB⟩, hyU⟩ ↦ ?_⟩
  · obtain ⟨⟨z, _⟩, hzO, hzA⟩ :=
      hd (Subtype.val ⁻¹' O) (hO.preimage continuous_subtype_val) ⟨⟨y, hyB⟩, hyO⟩
    exact ⟨z, hzO, hzA⟩
  · obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨z, hzO, hzA⟩ := mem_closure_iff.mp (hsub hyB) O hO hyU
    exact ⟨⟨z, hAB hzA⟩, hzO, hzA⟩

/-- An operator set $\Gamma$ is an SOT-dense subset of $\Delta$ if $\Gamma \subseteq \Delta$ and
`toSOT X '' Γ` is dense in the subspace `toSOT X '' Δ` of `X →Lₚₜ[ℂ] X`. -/
def IsSOTDenseSubtype (Γ Δ : Set (X →L[ℂ] X)) : Prop :=
  Γ ⊆ Δ ∧ Dense ((Subtype.val : toSOT X '' Δ → (X →Lₚₜ[ℂ] X)) ⁻¹' (toSOT X '' Γ))

lemma isSOTDenseSubtype_def (Γ Δ : Set (X →L[ℂ] X)) :
    IsSOTDenseSubtype Γ Δ =
      (Γ ⊆ Δ ∧ Dense ((Subtype.val : toSOT X '' Δ → (X →Lₚₜ[ℂ] X)) ⁻¹' (toSOT X '' Γ))) := rfl

@[grind =]
lemma isSOTDenseSubtype_iff {Γ Δ : Set (X →L[ℂ] X)} :
    IsSOTDenseSubtype Γ Δ ↔
      Γ ⊆ Δ ∧ Dense ((Subtype.val : toSOT X '' Δ → (X →Lₚₜ[ℂ] X)) ⁻¹' (toSOT X '' Γ)) := Iff.rfl

/-- Characterization of `Papers.«arxiv-2102.12174».IsSOTDenseSubtype`: $\Gamma$ is an SOT-dense
subset of $\Delta$ if and only if $\Gamma \subseteq \Delta$ and
`toSOT X '' Δ ⊆ closure (toSOT X '' Γ)`. -/
@[simp]
theorem isSOTDenseSubtype_iff_subset_closure {Γ Δ : Set (X →L[ℂ] X)} :
    IsSOTDenseSubtype Γ Δ ↔ Γ ⊆ Δ ∧ toSOT X '' Δ ⊆ closure (toSOT X '' Γ) :=
  and_congr_right fun hsub ↦ subtype_dense_iff_subset_closure (Set.image_mono hsub)

/-- An operator set $\Gamma$ is a dense subset of $\Delta$ in `X →L[ℂ] X` (the bounded-convergence
or operator-norm topology) if $\Gamma \subseteq \Delta$ and $\Gamma$ is dense in the subspace
$\Delta$. -/
def IsDenseSubtype (Γ Δ : Set (X →L[ℂ] X)) : Prop :=
  Γ ⊆ Δ ∧ Dense ((Subtype.val : Δ → (X →L[ℂ] X)) ⁻¹' Γ)

lemma isDenseSubtype_def (Γ Δ : Set (X →L[ℂ] X)) :
    IsDenseSubtype Γ Δ = (Γ ⊆ Δ ∧ Dense ((Subtype.val : Δ → (X →L[ℂ] X)) ⁻¹' Γ)) := rfl

@[grind =]
lemma isDenseSubtype_iff {Γ Δ : Set (X →L[ℂ] X)} :
    IsDenseSubtype Γ Δ ↔ Γ ⊆ Δ ∧ Dense ((Subtype.val : Δ → (X →L[ℂ] X)) ⁻¹' Γ) := Iff.rfl

/-- Characterization of `Papers.«arxiv-2102.12174».IsDenseSubtype`: $\Gamma$ is a dense subset of
$\Delta$ in `X →L[ℂ] X` if and only if $\Gamma \subseteq \Delta$ and
$\Delta \subseteq \overline{\Gamma}$. -/
@[simp]
theorem isDenseSubtype_iff_subset_closure {Γ Δ : Set (X →L[ℂ] X)} :
    IsDenseSubtype Γ Δ ↔ Γ ⊆ Δ ∧ Δ ⊆ closure Γ :=
  and_congr_right fun hsub ↦ subtype_dense_iff_subset_closure hsub

end StrongOperatorTopology

/-! ### Codisk Rays, Dimension-1 Counterexamples, and Higher-Dimensional Density -/

section CodiskRay

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- The codisk ray $\mathbb{U}_x = \{\alpha \cdot x \mid \alpha \in \mathbb{U}\}$ generated by a
vector $x \in X$. -/
def codiskRay (x : X) : Set X := {y : X | ∃ α ∈ codisk, α • x = y}

lemma codiskRay_def (x : X) : codiskRay x = {y : X | ∃ α ∈ codisk, α • x = y} := rfl

@[simp, grind =]
lemma mem_codiskRay_iff {x y : X} : y ∈ codiskRay x ↔ ∃ α ∈ codisk, α • x = y := Iff.rfl

/-- `codiskRay x` agrees with `codiskSMulSet {x}`. -/
lemma codiskRay_eq_codiskSMulSet_singleton (x : X) : codiskRay x = codiskSMulSet {x} := by
  ext y; simp

variable [TopologicalSpace X]

/-- The operator set $\Gamma_{xy} = \{T \in X \to_L[\mathbb{C}] X \mid y \notin \mathbb{U}_{T x}\}$
whose operators avoid sending $x$ into a vector whose codisk ray hits $y$. -/
def avoidCodiskRaySet (x y : X) : Set (X →L[ℂ] X) := {T : X →L[ℂ] X | y ∉ codiskRay (T x)}

lemma avoidCodiskRaySet_def (x y : X) :
    avoidCodiskRaySet x y = {T : X →L[ℂ] X | y ∉ codiskRay (T x)} := rfl

@[simp, grind =]
lemma mem_avoidCodiskRaySet_iff {x y : X} {T : X →L[ℂ] X} :
    T ∈ avoidCodiskRaySet x y ↔ y ∉ codiskRay (T x) := Iff.rfl

/-- For any pair of nonzero vectors $x, y \in X$, `avoidCodiskRaySet x y` is not strictly codisk
transitive. -/
theorem not_isStrictlyCodiskTransitiveSet_avoidCodiskRaySet {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    ¬ IsStrictlyCodiskTransitiveSet (avoidCodiskRaySet x y) := by
  intro h
  obtain ⟨α, hα, T, hT, hTx⟩ := isStrictlyCodiskTransitiveSet_iff.mp h x y hx hy
  exact mem_avoidCodiskRaySet_iff.mp hT ⟨α, hα, hTx⟩

/-- An operator set $\Gamma$ fails to be strictly codisk transitive if and only if it is contained
in `avoidCodiskRaySet x y` for some nonzero vectors $x, y \in X$. -/
theorem not_isStrictlyCodiskTransitiveSet_iff_exists_subset_avoidCodiskRaySet
    {Γ : Set (X →L[ℂ] X)} :
    ¬ IsStrictlyCodiskTransitiveSet Γ ↔
      ∃ x y : X, x ≠ 0 ∧ y ≠ 0 ∧ Γ ⊆ avoidCodiskRaySet x y := by
  rw [isStrictlyCodiskTransitiveSet_iff]
  push Not
  refine exists_congr fun x ↦ exists_congr fun y ↦ ?_
  refine ⟨fun ⟨hx, hy, hall⟩ ↦ ⟨hx, hy, fun T hT ⟨α, hα, hEq⟩ ↦ hall α hα T hT hEq⟩, ?_⟩
  rintro ⟨hx, hy, hsub⟩
  exact ⟨hx, hy, fun α hα T hT hEq ↦ mem_avoidCodiskRaySet_iff.mp (hsub hT) ⟨α, hα, hEq⟩⟩

end CodiskRay

section DimensionOneCounterexamples

/-- On $X = \mathbb{C}$, the nonzero scalars $x = 1$ and $y = 2^{-1}$ satisfy
$2^{-1} \notin \mathrm{codiskRay}\ 1$. -/
theorem inv_two_notMem_codiskRay_one : (2⁻¹ : ℂ) ∉ codiskRay (1 : ℂ) := by
  rintro ⟨α, hα, hEq⟩
  have hα_eq : α = (2⁻¹ : ℂ) := by simpa using hEq
  have h1 : (1 : ℝ) ≤ ‖(2⁻¹ : ℂ)‖ := hα_eq ▸ mem_codisk_iff.mp hα
  norm_num at h1

/-- Every SOT-dense subset $\Gamma \subseteq \mathbb{C} \to_L[\mathbb{C}] \mathbb{C}$ is strictly
codisk transitive. -/
theorem isStrictlyCodiskTransitiveSet_of_isSOTDense_complex {Γ : Set (ℂ →L[ℂ] ℂ)}
    (hΓ : IsSOTDense Γ) :
    IsStrictlyCodiskTransitiveSet Γ := by
  rw [isSOTDense_iff] at hΓ
  rw [isStrictlyCodiskTransitiveSet_iff]
  intro x y hx hy
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let W : Set (ℂ →Lₚₜ[ℂ] ℂ) := (fun F : ℂ →Lₚₜ[ℂ] ℂ ↦ ‖F x‖) ⁻¹' Set.Ioo 0 ‖y‖
  have hW_open : IsOpen W := isOpen_Ioo.preimage (continuous_norm.comp (continuous_eval_const x))
  let c : ℂ := ((‖y‖ / (2 * ‖x‖) : ℝ) : ℂ)
  let S₀ : ℂ →L[ℂ] ℂ := c • ContinuousLinearMap.id ℂ ℂ
  have hS₀_norm : ‖S₀ x‖ = ‖y‖ / 2 := by
    rw [show S₀ x = c * x from rfl, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    field_simp [hx_pos.ne']
  have hW_ne : W.Nonempty := ⟨toSOT ℂ S₀, by
    simp only [W, Set.mem_preimage, Set.mem_Ioo, toSOT_apply, hS₀_norm]
    exact ⟨by linarith, by linarith⟩⟩
  obtain ⟨_, ⟨hTW₁, hTW₂⟩, T, hT, rfl⟩ := hΓ.inter_open_nonempty W hW_open hW_ne
  simp only [toSOT_apply] at hTW₁ hTW₂
  have hTx_ne : T x ≠ 0 := norm_pos_iff.mp hTW₁
  refine ⟨y * (T x)⁻¹, ?_, T, hT, ?_⟩
  · rw [mem_codisk_iff, norm_mul, norm_inv, ← div_eq_mul_inv]
    exact (one_le_div hTW₁).mpr hTW₂.le
  · rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hTx_ne, mul_one]

/-- Every operator-norm dense subset $\Gamma \subseteq \mathbb{C} \to_L[\mathbb{C}] \mathbb{C}$ is
strictly codisk transitive. -/
theorem isStrictlyCodiskTransitiveSet_of_dense_complex {Γ : Set (ℂ →L[ℂ] ℂ)} (hΓ : Dense Γ) :
    IsStrictlyCodiskTransitiveSet Γ :=
  isStrictlyCodiskTransitiveSet_of_isSOTDense_complex (Dense.isSOTDense hΓ)

/-- On $X = \mathbb{C}$, for $x = 1 \ne 0$ and $y = 2^{-1} \ne 0$ (with $y \notin \mathbb{U}_x$),
`avoidCodiskRaySet 1 2⁻¹` is not SOT-dense. -/
theorem not_isSOTDense_avoidCodiskRaySet_complex_one_inv_two :
    ¬ IsSOTDense (avoidCodiskRaySet (1 : ℂ) (2⁻¹ : ℂ)) :=
  fun hd ↦ not_isStrictlyCodiskTransitiveSet_avoidCodiskRaySet one_ne_zero
    (inv_ne_zero two_ne_zero) (isStrictlyCodiskTransitiveSet_of_isSOTDense_complex hd)

/-- On $X = \mathbb{C}$, for $x = 1 \ne 0$ and $y = 2^{-1} \ne 0$ (with $y \notin \mathbb{U}_x$),
`avoidCodiskRaySet 1 2⁻¹` is not operator-norm dense. -/
theorem not_dense_avoidCodiskRaySet_complex_one_inv_two :
    ¬ Dense (avoidCodiskRaySet (1 : ℂ) (2⁻¹ : ℂ)) :=
  fun hd ↦ not_isSOTDense_avoidCodiskRaySet_complex_one_inv_two (Dense.isSOTDense hd)

/-- On $X = \mathbb{C}$, although `Set.univ` is SOT-dense, no subset
$\Gamma_1 \subseteq \mathrm{Set.univ}$ has SOT-closure equal to `Set.univ` while failing to be
strictly codisk transitive. -/
theorem not_exists_subset_sotClosure_eq_univ_not_isStrictlyCodiskTransitiveSet_complex :
    ¬ ∃ Γ₁ ⊆ (Set.univ : Set (ℂ →L[ℂ] ℂ)),
      sotClosure Γ₁ = Set.univ ∧ ¬ IsStrictlyCodiskTransitiveSet Γ₁ := by
  rintro ⟨Γ₁, _, hcl, hnot⟩
  exact hnot (isStrictlyCodiskTransitiveSet_of_isSOTDense_complex
    (sotClosure_eq_univ_iff_isSOTDense.mp hcl))

end DimensionOneCounterexamples

section HigherDimensionalAvoidCodiskRay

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

private lemma separatingDual_complex_of_locallyConvexSpace (X : Type*) [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [LocallyConvexSpace ℝ X] [T2Space X] :
    SeparatingDual ℂ X :=
  ⟨fun _ hx ↦ by
    obtain ⟨g, hg⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := ℂ) hx.symm
    exact ⟨g, fun hgx ↦ by simp [hgx] at hg⟩⟩

private def avoidClosedUnitDiskSet {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (x y : X) : Set (X →L[ℂ] X) :=
  {T : X →L[ℂ] X | T x ∉ closedUnitDisk • ({y} : Set X)}

private lemma avoidClosedUnitDiskSet_subset_avoidCodiskRaySet {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] (x y : X) :
    avoidClosedUnitDiskSet x y ⊆ avoidCodiskRaySet x y := fun T hT ⟨α, hα, hEq⟩ ↦
  hT ⟨α⁻¹, (inv_mem_puncturedClosedUnitDisk_iff.mpr hα).2, y, Set.mem_singleton y, by
    change α⁻¹ • y = T x; rw [← hEq, inv_smul_smul₀ (ne_zero_of_mem_codisk hα)]⟩

private lemma isOpen_image_toSOT_avoidClosedUnitDiskSet {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [T2Space X] (x y : X) :
    IsOpen (toSOT X '' avoidClosedUnitDiskSet x y) := by
  have hcompact : IsCompact (closedUnitDisk • ({y} : Set X)) := by
    have himg : closedUnitDisk • ({y} : Set X) =
        (fun α : ℂ ↦ α • y) '' closedUnitDisk := by ext z; simp
    exact himg ▸ isCompact_closedUnitDisk.image (continuous_id.smul continuous_const)
  have hpre : toSOT X '' avoidClosedUnitDiskSet x y =
      (fun S : X →Lₚₜ[ℂ] X ↦ S x) ⁻¹' (closedUnitDisk • ({y} : Set X))ᶜ := by
    ext S
    exact ⟨by rintro ⟨T, hT, rfl⟩; exact hT,
      fun hS ↦ ⟨(toSOT X).symm S, hS, (toSOT X).apply_symm_apply S⟩⟩
  exact hpre ▸ hcompact.isClosed.isOpen_compl.preimage (continuous_eval_const x)

private lemma isOpen_avoidClosedUnitDiskSet {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [T2Space X] (x y : X) :
    IsOpen (avoidClosedUnitDiskSet x y) := by
  rw [← Set.preimage_image_eq (avoidClosedUnitDiskSet x y) (toSOT X).injective]
  exact (isOpen_image_toSOT_avoidClosedUnitDiskSet x y).preimage (continuous_toSOT X)

private lemma dense_avoidClosedUnitDiskSet_of_separatingDual {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X]
    [SeparatingDual ℂ X] (hdim : ∃ u v : X, LinearIndependent ℂ ![u, v])
    {x y : X} (hx : x ≠ 0) :
    Dense (avoidClosedUnitDiskSet x y) := by
  intro S
  by_cases hS : S ∈ avoidClosedUnitDiskSet x y
  · exact subset_closure hS
  · rw [avoidClosedUnitDiskSet, Set.mem_ofPred_eq, not_not] at hS
    obtain ⟨β₀, _, y₀, hy₀, hSx⟩ := Set.mem_smul.mp hS
    rw [Set.mem_singleton_iff.mp hy₀] at hSx
    obtain ⟨u, v, hli⟩ := hdim
    obtain ⟨w, hw⟩ := exists_notMem_span_singleton_of_linearIndependent hli y
    obtain ⟨f, hfx⟩ := SeparatingDual.exists_eq_one (R := ℂ) hx
    let R : X →L[ℂ] X := rankOneCLM f w
    let SSeq : ℕ → X →L[ℂ] X := fun n ↦ S + ((n : ℂ) + 1)⁻¹ • R
    have hinv_tendsto : Filter.Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) Filter.atTop (𝓝 (0 : ℂ)) := by
      have hreal := Complex.continuous_ofReal.continuousAt.tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def, one_div] using hreal
    have hSSeq_tendsto : Filter.Tendsto SSeq Filter.atTop (𝓝 S) := by
      simpa [SSeq] using (tendsto_const_nhds (x := S)).add (hinv_tendsto.smul_const R)
    refine mem_closure_of_tendsto hSSeq_tendsto (Filter.Eventually.of_forall fun n hn ↦ hw ?_)
    obtain ⟨β, _, y₁, hy₁, hβy⟩ := Set.mem_smul.mp hn
    rw [Set.mem_singleton_iff.mp hy₁] at hβy
    have hval : SSeq n x = β₀ • y + ((n : ℂ) + 1)⁻¹ • w := by
      simp [SSeq, R, hfx, ← hSx]
    have hsub : ((n : ℂ) + 1)⁻¹ • w = (β - β₀) • y := by
      rw [sub_smul, hβy, hval, add_sub_cancel_left]
    have hn_ne : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hw_eq : w = (((n : ℂ) + 1) * (β - β₀)) • y := by
      calc
        w = ((n : ℂ) + 1) • (((n : ℂ) + 1)⁻¹ • w) := (smul_inv_smul₀ hn_ne w).symm
        _ = (((n : ℂ) + 1) * (β - β₀)) • y := by rw [hsub, mul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨((n : ℂ) + 1) * (β - β₀), hw_eq.symm⟩

section LocallyConvexSOT

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [ContinuousSMul ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X] [LocallyConvexSpace ℝ X] [T2Space X]

/-- On a Hausdorff locally convex complex topological vector space $X$ of complex dimension at least
$2$, `avoidCodiskRaySet x y` is SOT-dense for every nonzero $x \in X$ and every $y \in X$ (in
particular whenever $y \ne 0$ and $y \notin \mathrm{codiskRay}\ x$). -/
theorem isSOTDense_avoidCodiskRaySet (hdim : ∃ u v : X, LinearIndependent ℂ ![u, v])
    {x : X} (hx : x ≠ 0) (y : X) :
    IsSOTDense (avoidCodiskRaySet x y) := by
  have : SeparatingDual ℂ X := separatingDual_complex_of_locallyConvexSpace X
  have hd : Dense (avoidCodiskRaySet x y) :=
    (dense_avoidClosedUnitDiskSet_of_separatingDual hdim hx).mono
      (avoidClosedUnitDiskSet_subset_avoidCodiskRaySet x y)
  exact Dense.isSOTDense hd

/-- On a Hausdorff locally convex complex topological vector space $X$ of complex dimension at least
$2$, an operator set $\Gamma$ is SOT-dense and not strictly codisk transitive if and only if
$\Gamma$ is an SOT-dense subset of `avoidCodiskRaySet x y` for some nonzero vectors $x, y \in X$. -/
theorem isSOTDense_and_not_isStrictlyCodiskTransitiveSet_iff
    (hdim : ∃ u v : X, LinearIndependent ℂ ![u, v]) {Γ : Set (X →L[ℂ] X)} :
    IsSOTDense Γ ∧ ¬ IsStrictlyCodiskTransitiveSet Γ ↔
      ∃ x y : X, x ≠ 0 ∧ y ≠ 0 ∧ IsSOTDenseSubtype Γ (avoidCodiskRaySet x y) := by
  refine ⟨fun ⟨hd, hnot⟩ ↦ ?_, ?_⟩
  · obtain ⟨x, y, hx, hy, hsub⟩ :=
      not_isStrictlyCodiskTransitiveSet_iff_exists_subset_avoidCodiskRaySet.mp hnot
    refine ⟨x, y, hx, hy, isSOTDenseSubtype_iff_subset_closure.mpr ⟨hsub, ?_⟩⟩
    rw [(isSOTDense_iff.mp hd).closure_eq]
    exact Set.subset_univ _
  · rintro ⟨x, y, hx, hy, hsub_dense⟩
    obtain ⟨hsub, hcl⟩ := isSOTDenseSubtype_iff_subset_closure.mp hsub_dense
    have hd_avoid : Dense (toSOT X '' avoidCodiskRaySet x y) :=
      isSOTDense_iff.mp (isSOTDense_avoidCodiskRaySet hdim hx y)
    refine ⟨isSOTDense_iff.mpr (dense_iff_closure_eq.mpr ?_),
      fun hstr ↦ not_isStrictlyCodiskTransitiveSet_avoidCodiskRaySet hx hy (hstr.mono hsub)⟩
    exact Set.eq_univ_of_univ_subset
      (hd_avoid.closure_eq ▸ closure_minimal hcl isClosed_closure)

/-- On a Hausdorff locally convex complex topological vector space $X$ of complex dimension at least
$2$, every SOT-dense operator set $\Gamma$ contains a subset $\Gamma_1 \subseteq \Gamma$ whose
SOT-closure is `Set.univ` (`IsSOTDense Γ₁`) and which is not strictly codisk transitive. -/
theorem exists_subset_sotClosure_eq_univ_not_isStrictlyCodiskTransitiveSet
    (hdim : ∃ u v : X, LinearIndependent ℂ ![u, v]) {Γ : Set (X →L[ℂ] X)} (hΓ : IsSOTDense Γ) :
    ∃ Γ₁ ⊆ Γ, sotClosure Γ₁ = Set.univ ∧ IsSOTDense Γ₁ ∧ ¬ IsStrictlyCodiskTransitiveSet Γ₁ := by
  have : SeparatingDual ℂ X := separatingDual_complex_of_locallyConvexSpace X
  obtain ⟨u, v, hli⟩ := hdim
  have hu : u ≠ 0 := hli.ne_zero 0
  have hv : v ≠ 0 := hli.ne_zero 1
  let Γ₁ : Set (X →L[ℂ] X) := Γ ∩ avoidCodiskRaySet u v
  have hU_open : IsOpen (toSOT X '' avoidClosedUnitDiskSet u v) :=
    isOpen_image_toSOT_avoidClosedUnitDiskSet u v
  have hU_dense : Dense (toSOT X '' avoidClosedUnitDiskSet u v) :=
    isSOTDense_iff.mp
      (Dense.isSOTDense (dense_avoidClosedUnitDiskSet_of_separatingDual ⟨u, v, hli⟩ hu))
  have hΓ₁_dense : IsSOTDense Γ₁ := by
    rw [isSOTDense_iff, dense_iff_inter_open]
    intro Ω hΩ hΩne
    obtain ⟨S₁, hS₁Ω, hS₁U⟩ := hU_dense.inter_open_nonempty Ω hΩ hΩne
    obtain ⟨S, ⟨hSΩ, hSU⟩, T, hTΓ, rfl⟩ :=
      (isSOTDense_iff.mp hΓ).inter_open_nonempty (Ω ∩ toSOT X '' avoidClosedUnitDiskSet u v)
        (hΩ.inter hU_open) ⟨S₁, hS₁Ω, hS₁U⟩
    obtain ⟨T', hT'U, hEq⟩ := hSU
    have hTU : T ∈ avoidClosedUnitDiskSet u v := (toSOT X).injective hEq ▸ hT'U
    exact ⟨toSOT X T, hSΩ, T,
      ⟨hTΓ, avoidClosedUnitDiskSet_subset_avoidCodiskRaySet u v hTU⟩, rfl⟩
  exact ⟨Γ₁, Set.inter_subset_left, sotClosure_eq_univ_iff_isSOTDense.mpr hΓ₁_dense, hΓ₁_dense,
    fun hstr ↦ not_isStrictlyCodiskTransitiveSet_avoidCodiskRaySet hu hv
      (hstr.mono Set.inter_subset_right)⟩

variable (X) in
/-- On any Hausdorff locally convex complex topological vector space $X$, the family
`allRankOneSet X` of rank-one operators is strictly codisk transitive. -/
theorem isStrictlyCodiskTransitiveSet_allRankOneSet :
    IsStrictlyCodiskTransitiveSet (allRankOneSet X) := by
  have : SeparatingDual ℂ X := separatingDual_complex_of_locallyConvexSpace X
  rw [isStrictlyCodiskTransitiveSet_iff]
  intro x y hx _
  obtain ⟨f, hfx⟩ := SeparatingDual.exists_eq_one (R := ℂ) hx
  have hf_ne : f ≠ 0 := fun h0 ↦ (one_ne_zero (α := ℂ)) (by simpa [h0] using hfx.symm)
  exact ⟨1, one_mem_codisk, rankOneCLM f y, mem_allRankOneSet_iff.mpr ⟨f, y, hf_ne, rfl⟩,
    by simp [hfx]⟩

end LocallyConvexSOT

/-- Concrete infinite-dimensional Fréchet witness on $\mathbb{N} \to \mathbb{C}$: there exists an
SOT-dense operator subset $\Gamma_1 \subseteq (\mathbb{N} \to \mathbb{C}) \to_L[\mathbb{C}]
(\mathbb{N} \to \mathbb{C})$ with `sotClosure Γ₁ = Set.univ` that is not strictly codisk
transitive. -/
theorem exists_subset_sotClosure_eq_univ_not_isStrictlyCodiskTransitiveSet_pi_nat :
    ∃ Γ₁ ⊆ (Set.univ : Set ((ℕ → ℂ) →L[ℂ] (ℕ → ℂ))),
      sotClosure Γ₁ = Set.univ ∧ IsSOTDense Γ₁ ∧ ¬ IsStrictlyCodiskTransitiveSet Γ₁ := by
  have hdim : ∃ u v : ℕ → ℂ, LinearIndependent ℂ ![u, v] := by
    refine ⟨fun k ↦ if k = 0 then 1 else 0, fun k ↦ if k = 1 then 1 else 0,
      Fintype.linearIndependent_iff.mpr fun f hf i ↦ ?_⟩
    rw [Fin.sum_univ_two] at hf
    fin_cases i
    · simpa using congrFun hf 0
    · simpa using congrFun hf 1
  have hd : IsSOTDense (Set.univ : Set ((ℕ → ℂ) →L[ℂ] (ℕ → ℂ))) := by
    rw [isSOTDense_iff, Set.image_univ, Equiv.range_eq_univ]; exact dense_univ
  exact exists_subset_sotClosure_eq_univ_not_isStrictlyCodiskTransitiveSet hdim hd

section NormedOperatorTopology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- On a complex normed space $X$ of complex dimension at least $2$, `avoidCodiskRaySet x y` is
dense in the operator-norm topology on `X →L[ℂ] X` for every nonzero $x \in X$ and every
$y \in X$. -/
theorem dense_avoidCodiskRaySet (hdim : ∃ u v : X, LinearIndependent ℂ ![u, v])
    {x : X} (hx : x ≠ 0) (y : X) :
    Dense (avoidCodiskRaySet x y) :=
  (dense_avoidClosedUnitDiskSet_of_separatingDual hdim hx).mono
    (avoidClosedUnitDiskSet_subset_avoidCodiskRaySet x y)

/-- On a complex normed space $X$ of complex dimension at least $2$, an operator set $\Gamma$ is
operator-norm dense and not strictly codisk transitive if and only if $\Gamma$ is an operator-norm
dense subset of `avoidCodiskRaySet x y` for some nonzero vectors $x, y \in X$. -/
theorem dense_and_not_isStrictlyCodiskTransitiveSet_iff
    (hdim : ∃ u v : X, LinearIndependent ℂ ![u, v]) {Γ : Set (X →L[ℂ] X)} :
    Dense Γ ∧ ¬ IsStrictlyCodiskTransitiveSet Γ ↔
      ∃ x y : X, x ≠ 0 ∧ y ≠ 0 ∧ IsDenseSubtype Γ (avoidCodiskRaySet x y) := by
  refine ⟨fun ⟨hd, hnot⟩ ↦ ?_, ?_⟩
  · obtain ⟨x, y, hx, hy, hsub⟩ :=
      not_isStrictlyCodiskTransitiveSet_iff_exists_subset_avoidCodiskRaySet.mp hnot
    refine ⟨x, y, hx, hy, isDenseSubtype_iff_subset_closure.mpr ⟨hsub, ?_⟩⟩
    rw [hd.closure_eq]
    exact Set.subset_univ _
  · rintro ⟨x, y, hx, hy, hsub_dense⟩
    obtain ⟨hsub, hcl⟩ := isDenseSubtype_iff_subset_closure.mp hsub_dense
    have hd_avoid : Dense (avoidCodiskRaySet x y) := dense_avoidCodiskRaySet hdim hx y
    refine ⟨dense_iff_closure_eq.mpr ?_,
      fun hstr ↦ not_isStrictlyCodiskTransitiveSet_avoidCodiskRaySet hx hy (hstr.mono hsub)⟩
    exact Set.eq_univ_of_univ_subset
      (hd_avoid.closure_eq ▸ closure_minimal hcl isClosed_closure)

/-- On a complex normed space $X$ of complex dimension at least $2$, every operator-norm dense
subset $\Gamma \subseteq X \to_L[\mathbb{C}] X$ contains a subset $\Gamma_1 \subseteq \Gamma$ whose
operator-norm closure is `Set.univ` (`Dense Γ₁`) and which is not strictly codisk transitive. -/
theorem exists_subset_closure_eq_univ_not_isStrictlyCodiskTransitiveSet
    (hdim : ∃ u v : X, LinearIndependent ℂ ![u, v]) {Γ : Set (X →L[ℂ] X)} (hΓ : Dense Γ) :
    ∃ Γ₁ ⊆ Γ, closure Γ₁ = Set.univ ∧ Dense Γ₁ ∧ ¬ IsStrictlyCodiskTransitiveSet Γ₁ := by
  obtain ⟨u, v, hli⟩ := hdim
  have hu : u ≠ 0 := hli.ne_zero 0
  have hv : v ≠ 0 := hli.ne_zero 1
  let Γ₁ : Set (X →L[ℂ] X) := Γ ∩ avoidCodiskRaySet u v
  have hU_open : IsOpen (avoidClosedUnitDiskSet u v) := isOpen_avoidClosedUnitDiskSet u v
  have hU_dense : Dense (avoidClosedUnitDiskSet u v) :=
    dense_avoidClosedUnitDiskSet_of_separatingDual ⟨u, v, hli⟩ hu
  have hΓ₁_dense : Dense Γ₁ := by
    rw [dense_iff_inter_open]
    intro Ω hΩ hΩne
    obtain ⟨T₁, hT₁Ω, hT₁U⟩ := hU_dense.inter_open_nonempty Ω hΩ hΩne
    obtain ⟨T, ⟨hTΩ, hTU⟩, hTΓ⟩ :=
      hΓ.inter_open_nonempty (Ω ∩ avoidClosedUnitDiskSet u v) (hΩ.inter hU_open) ⟨T₁, hT₁Ω, hT₁U⟩
    exact ⟨T, hTΩ, hTΓ, avoidClosedUnitDiskSet_subset_avoidCodiskRaySet u v hTU⟩
  exact ⟨Γ₁, Set.inter_subset_left, hΓ₁_dense.closure_eq, hΓ₁_dense,
    fun hstr ↦ not_isStrictlyCodiskTransitiveSet_avoidCodiskRaySet hu hv
      (hstr.mono Set.inter_subset_right)⟩

end NormedOperatorTopology

end HigherDimensionalAvoidCodiskRay

/-! ### Codiskcyclic Transitivity and SOT-Closure Invariance -/

section CodiskcyclicTransitivity

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]

/-- A set of continuous linear operators $\Gamma \subseteq X \to_L[\mathbb{C}] X$ is codiskcyclic
transitive if its set of codiskcyclic vectors `codiskcyclicVectors Γ` equals $X \setminus \{0\}$. -/
def IsCodiskcyclicTransitiveSet (Γ : Set (X →L[ℂ] X)) : Prop :=
  codiskcyclicVectors Γ = {x : X | x ≠ 0}

lemma isCodiskcyclicTransitiveSet_def (Γ : Set (X →L[ℂ] X)) :
    IsCodiskcyclicTransitiveSet Γ = (codiskcyclicVectors Γ = {x : X | x ≠ 0}) := rfl

@[simp, grind =]
lemma isCodiskcyclicTransitiveSet_iff {Γ : Set (X →L[ℂ] X)} :
    IsCodiskcyclicTransitiveSet Γ ↔ codiskcyclicVectors Γ = {x : X | x ≠ 0} := Iff.rfl

/-- On a nontrivial $T_1$ complex topological module $X$, an operator set $\Gamma$ is codiskcyclic
transitive if and only if every nonzero vector $x \in X$ is codiskcyclic for $\Gamma$. -/
theorem isCodiskcyclicTransitiveSet_iff_forall_ne_zero [Nontrivial X] [T1Space X]
    {Γ : Set (X →L[ℂ] X)} :
    IsCodiskcyclicTransitiveSet Γ ↔ ∀ x : X, x ≠ 0 → IsCodiskcyclicVector Γ x := by
  rw [isCodiskcyclicTransitiveSet_iff, Set.ext_iff]
  simp only [mem_codiskcyclicVectors_iff, Set.mem_ofPred_eq]
  refine ⟨fun h x hx ↦ (h x).mpr hx, fun h x ↦ ⟨fun hx ↦ ?_, h x⟩⟩
  rintro rfl
  exact zero_notMem_codiskcyclicVectors Γ (mem_codiskcyclicVectors_iff.mpr hx)

/-- On a nontrivial $T_1$ complex topological module $X$ with continuous scalar multiplication,
every strictly codisk transitive operator set $\Gamma$ is codiskcyclic transitive. -/
theorem IsStrictlyCodiskTransitiveSet.isCodiskcyclicTransitiveSet [ContinuousSMul ℂ X]
    [Nontrivial X] [T1Space X] {Γ : Set (X →L[ℂ] X)} (hΓ : IsStrictlyCodiskTransitiveSet Γ) :
    IsCodiskcyclicTransitiveSet Γ :=
  isCodiskcyclicTransitiveSet_iff_forall_ne_zero.mpr fun _ hx ↦ hΓ.isCodiskcyclicVector hx

/-- A single continuous linear operator $T : X \to_L[\mathbb{C}] X$ is codiskcyclic transitive if
its set of codiskcyclic vectors equals $X \setminus \{0\}$. -/
def IsCodiskcyclicTransitiveCLM (T : X →L[ℂ] X) : Prop :=
  {x : X | IsCodiskcyclicVectorCLM T x} = {x : X | x ≠ 0}

lemma isCodiskcyclicTransitiveCLM_def (T : X →L[ℂ] X) :
    IsCodiskcyclicTransitiveCLM T = ({x : X | IsCodiskcyclicVectorCLM T x} = {x : X | x ≠ 0}) :=
  rfl

@[simp, grind =]
lemma isCodiskcyclicTransitiveCLM_iff {T : X →L[ℂ] X} :
    IsCodiskcyclicTransitiveCLM T ↔ {x : X | IsCodiskcyclicVectorCLM T x} = {x : X | x ≠ 0} :=
  Iff.rfl

/-- A single continuous linear operator $T : X \to_L[\mathbb{C}] X$ is codiskcyclic transitive if
and only if `powersSet T` is a codiskcyclic transitive set of operators. -/
theorem isCodiskcyclicTransitiveCLM_iff_isCodiskcyclicTransitiveSet_powersSet (T : X →L[ℂ] X) :
    IsCodiskcyclicTransitiveCLM T ↔ IsCodiskcyclicTransitiveSet (powersSet T) := by
  rw [isCodiskcyclicTransitiveCLM_iff, isCodiskcyclicTransitiveSet_iff]
  suffices h : {x : X | IsCodiskcyclicVectorCLM T x} = codiskcyclicVectors (powersSet T) by rw [h]
  ext x
  simp only [Set.mem_ofPred_eq, mem_codiskcyclicVectors_iff, isCodiskcyclicVectorCLM_iff_powersSet]

/-- On a nontrivial complex topological module $X$, every codiskcyclic transitive operator set
$\Gamma$ is codiskcyclic. -/
theorem IsCodiskcyclicTransitiveSet.isCodiskcyclicSet [Nontrivial X] {Γ : Set (X →L[ℂ] X)}
    (hΓ : IsCodiskcyclicTransitiveSet Γ) : IsCodiskcyclicSet Γ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hmem : x ∈ codiskcyclicVectors Γ := by rw [isCodiskcyclicTransitiveSet_iff.mp hΓ]; exact hx
  exact isCodiskcyclicSet_iff.mpr ⟨x, mem_codiskcyclicVectors_iff.mp hmem⟩

/-- On a nontrivial complex topological module $X$ with continuous scalar multiplication, every
codiskcyclic transitive operator set $\Gamma$ is codisk transitive. -/
theorem IsCodiskcyclicTransitiveSet.isCodiskTransitiveSet [ContinuousSMul ℂ X] [Nontrivial X]
    {Γ : Set (X →L[ℂ] X)} (hΓ : IsCodiskcyclicTransitiveSet Γ) : IsCodiskTransitiveSet Γ := by
  refine IsCodiskTransitiveSet.of_dense_codiskcyclicVectors ?_
  rw [isCodiskcyclicTransitiveSet_iff.mp hΓ]
  exact dense_setOf_ne_zero

end CodiskcyclicTransitivity

section ConcreteCodiskcyclicTransitive

/-- `Papers.«arxiv-2102.12174».dyadicScaleIdSet` is codiskcyclic transitive on $\mathbb{C}$
(providing a countable, non-SOT-dense witness of codiskcyclic transitivity). -/
theorem isCodiskcyclicTransitiveSet_dyadicScaleIdSet :
    IsCodiskcyclicTransitiveSet dyadicScaleIdSet :=
  isCodiskcyclicTransitiveSet_iff_forall_ne_zero.mpr
    fun _ hw ↦ isCodiskcyclicVector_dyadicScaleIdSet_of_ne_zero hw

end ConcreteCodiskcyclicTransitive

section CodiskcyclicTransitiveSimilarity

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]

/-- If $\varphi : X \simeq_L[\mathbb{C}] Y$ witnesses similarity between $\Gamma$ and $\Gamma_1$
via bidirectional intertwining, then $\varphi(\mathbb{U}C(\Gamma)) = \mathbb{U}C(\Gamma_1)$. -/
theorem AreSimilar.image_codiskcyclicVectors_eq {φ : X ≃L[ℂ] Y} {Γ : Set (X →L[ℂ] X)}
    {Γ₁ : Set (Y →L[ℂ] Y)} (h₁ : IntertwinesSet (φ : X →L[ℂ] Y) Γ Γ₁)
    (h₂ : IntertwinesSet (φ.symm : Y →L[ℂ] X) Γ₁ Γ) :
    φ '' codiskcyclicVectors Γ = codiskcyclicVectors Γ₁ := by
  have hd₁ : Dense (Set.range (φ : X →L[ℂ] Y)) := φ.surjective.denseRange
  have hd₂ : Dense (Set.range (φ.symm : Y →L[ℂ] X)) := φ.symm.surjective.denseRange
  refine Set.Subset.antisymm (image_codiskcyclicVectors_subset_of_intertwinesSet hd₁ h₁) ?_
  intro y hy
  refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
  exact image_codiskcyclicVectors_subset_of_intertwinesSet hd₂ h₂ ⟨y, hy, rfl⟩

/-- Codiskcyclic transitivity of operator sets transfers forward under similarity (without
nontriviality or separation assumptions). -/
theorem AreSimilar.isCodiskcyclicTransitiveSet {Γ : Set (X →L[ℂ] X)} {Γ₁ : Set (Y →L[ℂ] Y)}
    (h : AreSimilar Γ Γ₁) (hΓ : IsCodiskcyclicTransitiveSet Γ) :
    IsCodiskcyclicTransitiveSet Γ₁ := by
  obtain ⟨φ, h₁, h₂⟩ := areSimilar_iff.mp h
  rw [isCodiskcyclicTransitiveSet_iff] at hΓ ⊢
  rw [← AreSimilar.image_codiskcyclicVectors_eq h₁ h₂, hΓ]
  ext y
  refine ⟨?_, fun hy ↦ ⟨φ.symm y, φ.symm.map_ne_zero_iff.mpr hy, φ.apply_symm_apply y⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact φ.map_ne_zero_iff.mpr hx

/-- Similar operator sets are simultaneously codiskcyclic transitive or
non-codiskcyclic-transitive. -/
theorem AreSimilar.isCodiskcyclicTransitiveSet_iff {Γ : Set (X →L[ℂ] X)} {Γ₁ : Set (Y →L[ℂ] Y)}
    (h : AreSimilar Γ Γ₁) :
    IsCodiskcyclicTransitiveSet Γ ↔ IsCodiskcyclicTransitiveSet Γ₁ :=
  ⟨h.isCodiskcyclicTransitiveSet, h.symm.isCodiskcyclicTransitiveSet⟩

end CodiskcyclicTransitiveSimilarity

section SOTClosureInvariance

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousConstSMul ℂ X]

/-- For every vector $x \in X$, taking the SOT-closure of an operator set $\Gamma$ does not enlarge
the closure of its codisk orbit:
`closure (codiskOrbit (sotClosure Γ) x) = closure (codiskOrbit Γ x)`. -/
theorem closure_codiskOrbit_sotClosure (Γ : Set (X →L[ℂ] X)) (x : X) :
    closure (codiskOrbit (sotClosure Γ) x) = closure (codiskOrbit Γ x) := by
  refine Set.Subset.antisymm (closure_minimal ?_ isClosed_closure)
    (closure_mono (codiskOrbit_mono (subset_sotClosure Γ) x))
  rintro _ ⟨α, hα, T, hT, rfl⟩
  rw [mem_closure_iff]
  intro U hU hTxU
  let Ω : Set (X →Lₚₜ[ℂ] X) := (fun S : X →Lₚₜ[ℂ] X ↦ α • S x) ⁻¹' U
  have hΩ_open : IsOpen Ω := hU.preimage ((continuous_const_smul α).comp (continuous_eval_const x))
  obtain ⟨_, hSΩ, S, hSΓ, rfl⟩ :=
    mem_closure_iff.mp (mem_sotClosure_iff.mp hT) Ω hΩ_open (by simpa [Ω] using hTxU)
  exact ⟨α • S x, hSΩ, smul_apply_mem_codiskOrbit hα hSΓ⟩

/-- A vector $x \in X$ is codiskcyclic for `sotClosure Γ` if and only if $x$ is codiskcyclic for
$\Gamma$. -/
theorem isCodiskcyclicVector_sotClosure_iff {Γ : Set (X →L[ℂ] X)} {x : X} :
    IsCodiskcyclicVector (sotClosure Γ) x ↔ IsCodiskcyclicVector Γ x := by
  simp only [isCodiskcyclicVector_iff, dense_iff_closure_eq, closure_codiskOrbit_sotClosure]

/-- The SOT-closure `sotClosure Γ` has the exact same set of codiskcyclic vectors as $\Gamma$:
$\mathbb{U}C(\overline{\Gamma}^{\mathrm{SOT}}) = \mathbb{U}C(\Gamma)$. -/
@[simp]
theorem codiskcyclicVectors_sotClosure (Γ : Set (X →L[ℂ] X)) :
    codiskcyclicVectors (sotClosure Γ) = codiskcyclicVectors Γ := by
  ext x; simp only [mem_codiskcyclicVectors_iff, isCodiskcyclicVector_sotClosure_iff]

/-- The SOT-closure `sotClosure Γ` is a codiskcyclic set if and only if $\Gamma$ is codiskcyclic. -/
theorem isCodiskcyclicSet_sotClosure_iff {Γ : Set (X →L[ℂ] X)} :
    IsCodiskcyclicSet (sotClosure Γ) ↔ IsCodiskcyclicSet Γ := by
  simp only [isCodiskcyclicSet_iff, isCodiskcyclicVector_sotClosure_iff]

/-- An operator set $\Gamma$ has codiskcyclic transitive SOT-closure `sotClosure Γ` if and only if
$\Gamma$ itself is codiskcyclic transitive. -/
theorem isCodiskcyclicTransitiveSet_sotClosure_iff {Γ : Set (X →L[ℂ] X)} :
    IsCodiskcyclicTransitiveSet (sotClosure Γ) ↔ IsCodiskcyclicTransitiveSet Γ := by
  rw [isCodiskcyclicTransitiveSet_iff, isCodiskcyclicTransitiveSet_iff,
    codiskcyclicVectors_sotClosure]

end SOTClosureInvariance

end

end Papers.arxiv_2102_12174
