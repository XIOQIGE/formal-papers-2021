/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Armstrong-Goodall, R. S. MacKay,
   "Dobrushin and Steif metrics are equal", arXiv:2104.08365, https://arxiv.org/abs/2104.08365.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2104_08365.SteifMetric
import Papers.arxiv_2104_08365.Equality

/-!
# Metric Axioms, Completeness, and Isometric Equivalence for the Dobrushin Space

This module completes the metric-space and Cauchy-completeness theory of the Dobrushin distance $D$
on Borel probability measures over countable products $\prod_{s \in S} X_s$ of Polish Borel metric
spaces of uniformly bounded diameter, packages the bundled complete metric space
`Papers.«arxiv-2104.08365».DobrushinSpace`, and constructs the canonical isometric equivalence
`Papers.«arxiv-2104.08365».dobrushinSpaceIsometryEquivSteifSpace` between `DobrushinSpace S X` and
`SteifSpace S X`.

## Main declarations

* `Papers.«arxiv-2104.08365».dobrushinDist_eq_zero_iff`: separation of laws
  $D(\mu, \nu) = 0 \leftrightarrow \mu = \nu$ on countable products of Polish Borel metric spaces
  of uniformly bounded diameter.
* `Papers.«arxiv-2104.08365».exists_isProbabilityMeasure_dobrushinDist_le_tsum` and
  `Papers.«arxiv-2104.08365».exists_tendsto_dobrushinDist_of_cauchy`: quantitative chain convergence
  under summable consecutive Dobrushin jumps and Cauchy completeness of `dobrushinDist`.
* `Papers.«arxiv-2104.08365».DobrushinSpace`: bundled type synonym for Borel probability measures on
  $\prod_{s \in S} X_s$ carrying `MetricSpace` and `CompleteSpace` instances with respect to the
  Dobrushin distance $D$, together with `DobrushinSpace.equivProbabilityMeasure`.
* `Papers.«arxiv-2104.08365».dobrushinSpaceIsometryEquivSteifSpace`: canonical isometric equivalence
  `DobrushinSpace S X ≃ᵢ SteifSpace S X` acting as the identity on underlying Borel probability
  measures.

## Source correspondence

* `main.tex`:
  - Section 2, line 73 (metric axioms and Cauchy completeness of $\mathcal{P}$ with respect to
    $D$): `dobrushinDist_eq_zero_iff`, `exists_isProbabilityMeasure_dobrushinDist_le_tsum`,
    `exists_tendsto_dobrushinDist_of_cauchy`, `DobrushinSpace`, `DobrushinSpace.instMetricSpace`,
    `DobrushinSpace.instCompleteSpace`.
  - Section 2, lines 73–76 (isometric identification of $(\mathcal{P}, D)$ and
    $(\mathcal{P}, \bar{d})$): `dobrushinSpaceIsometryEquivSteifSpace`,
    `toProbabilityMeasure_dobrushinSpaceIsometryEquivSteifSpace`,
    `toProbabilityMeasure_dobrushinSpaceIsometryEquivSteifSpace_symm`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2104_08365

/-! ### Unbundled definiteness and Cauchy completeness for the Dobrushin distance -/

section DobrushinMetricAndComplete

variable {S : Type*} [Countable S] {X : S → Type*} [∀ s, MetricSpace (X s)]
  [∀ s, CompleteSpace (X s)] [∀ s, SecondCountableTopology (X s)]
  [∀ s, MeasurableSpace (X s)] [∀ s, BorelSpace (X s)]

/-- Identity of indiscernibles for the Dobrushin distance: on a countable product of Polish Borel
metric spaces of uniformly bounded diameter, $D(\mu, \nu) = 0$ if and only if $\mu = \nu$. -/
theorem dobrushinDist_eq_zero_iff
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (μ ν : ProbabilityMeasure (∀ s, X s)) :
    dobrushinDist μ ν = 0 ↔ μ = ν := by
  rw [dobrushinDist_eq_steifDist hdiam μ ν, steifDist_eq_zero_iff hdiam μ ν]

/-- Chain convergence for the Dobrushin distance: if a sequence $u$ of Borel probability measures
on a countable product of Polish Borel metric spaces of uniformly bounded diameter satisfies
$D(u_n, u_{n + 1}) \le b_n$ for a nonnegative summable real sequence $b$, then there exists a Borel
probability measure $\nu$ such that $D(u_n, \nu) \le \sum_{k = 0}^\infty b_{n + k}$ for all
$n \in \mathbb{N}$. -/
theorem exists_isProbabilityMeasure_dobrushinDist_le_tsum
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    {u : ℕ → ProbabilityMeasure (∀ s, X s)} {b : ℕ → ℝ}
    (hb_nonneg : ∀ n, 0 ≤ b n) (hb_sum : Summable b)
    (hu : ∀ n, dobrushinDist (u n) (u (n + 1)) ≤ b n) :
    ∃ ν : ProbabilityMeasure (∀ s, X s), ∀ n, dobrushinDist (u n) ν ≤ ∑' k, b (n + k) := by
  have hu_steif : ∀ n, steifDist (u n) (u (n + 1)) ≤ b n := fun n ↦ by
    rw [← dobrushinDist_eq_steifDist hdiam]
    exact hu n
  obtain ⟨ν, hν⟩ := exists_isProbabilityMeasure_steifDist_le_tsum hdiam hb_nonneg hb_sum hu_steif
  refine ⟨ν, fun n ↦ ?_⟩
  rw [dobrushinDist_eq_steifDist hdiam]
  exact hν n

/-- Cauchy completeness of the Dobrushin distance: on a countable product of Polish Borel metric
spaces of uniformly bounded diameter, every sequence $u$ of Borel probability measures that is
Cauchy with respect to $D$ converges in $D$ to a Borel probability measure $\nu$. -/
theorem exists_tendsto_dobrushinDist_of_cauchy
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    {u : ℕ → ProbabilityMeasure (∀ s, X s)}
    (hu : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, dobrushinDist (u m) (u n) < ε) :
    ∃ ν : ProbabilityMeasure (∀ s, X s), Tendsto (fun n ↦ dobrushinDist (u n) ν) atTop (𝓝 0) := by
  have hu_steif : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, steifDist (u m) (u n) < ε := by
    simpa only [dobrushinDist_eq_steifDist hdiam] using hu
  obtain ⟨ν, hν⟩ := exists_tendsto_steifDist_of_cauchy hdiam hu_steif
  exact ⟨ν, by simpa only [dobrushinDist_eq_steifDist hdiam] using hν⟩

end DobrushinMetricAndComplete

/-! ### Bundled Dobrushin metric space -/

/-- Type synonym for Borel probability measures on $\prod_{s \in S} X_s$ equipped with the
Dobrushin Kantorovich--Rubinstein metric $D$, kept distinct from
`MeasureTheory.ProbabilityMeasure` so that its metric topology does not conflict with the topology
of weak convergence. -/
@[ext]
structure DobrushinSpace (S : Type*) (X : S → Type*) [∀ s, MeasurableSpace (X s)] where
  /-- The underlying Borel probability measure on $\prod_{s \in S} X_s$. -/
  toProbabilityMeasure : ProbabilityMeasure (∀ s, X s)

namespace DobrushinSpace

section Basic

variable {S : Type*} {X : S → Type*} [∀ s, MeasurableSpace (X s)]

/-- The projection `DobrushinSpace.toProbabilityMeasure` is injective. -/
theorem toProbabilityMeasure_injective :
    Function.Injective (toProbabilityMeasure (S := S) (X := X)) :=
  fun _ _ ↦ DobrushinSpace.ext

@[simp, grind =]
theorem mk_toProbabilityMeasure (μ : DobrushinSpace S X) : ⟨μ.toProbabilityMeasure⟩ = μ := by rfl

/-- Canonical equivalence between `DobrushinSpace S X` and `ProbabilityMeasure (∀ s, X s)`. -/
def equivProbabilityMeasure : DobrushinSpace S X ≃ ProbabilityMeasure (∀ s, X s) where
  toFun := toProbabilityMeasure
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `DobrushinSpace.equivProbabilityMeasure`. -/
theorem equivProbabilityMeasure_def :
    equivProbabilityMeasure (S := S) (X := X) = ⟨toProbabilityMeasure, mk, fun _ ↦ rfl,
      fun _ ↦ rfl⟩ := by rfl

@[simp, grind =]
theorem equivProbabilityMeasure_apply (μ : DobrushinSpace S X) :
    equivProbabilityMeasure μ = μ.toProbabilityMeasure := by rfl

@[simp, grind =]
theorem equivProbabilityMeasure_symm_apply (μ : ProbabilityMeasure (∀ s, X s)) :
    equivProbabilityMeasure.symm μ = ⟨μ⟩ := by rfl

/-- Whenever the product space $\prod_{s \in S} X_s$ is nonempty, `DobrushinSpace S X` is nonempty
(witnessed by a Dirac probability measure). -/
instance instNonempty [h : Nonempty (∀ s, X s)] : Nonempty (DobrushinSpace S X) :=
  let ⟨x₀⟩ := h
  ⟨⟨⟨Measure.dirac x₀, Measure.dirac.isProbabilityMeasure⟩⟩⟩

end Basic

section Dist

variable {S : Type*} {X : S → Type*} [∀ s, PseudoMetricSpace (X s)] [∀ s, MeasurableSpace (X s)]

/-- Distance on `DobrushinSpace S X` given by `dobrushinDist` on the underlying probability
measures. -/
noncomputable instance instDist : Dist (DobrushinSpace S X) where
  dist μ ν := dobrushinDist μ.toProbabilityMeasure ν.toProbabilityMeasure

@[simp, grind =]
theorem dist_eq (μ ν : DobrushinSpace S X) :
    dist μ ν = dobrushinDist μ.toProbabilityMeasure ν.toProbabilityMeasure := by rfl

end Dist

section MetricAndComplete

variable {S : Type*} [Countable S] {X : S → Type*} [∀ s, MetricSpace (X s)]
  [∀ s, CompleteSpace (X s)] [∀ s, SecondCountableTopology (X s)]
  [∀ s, MeasurableSpace (X s)] [∀ s, BorelSpace (X s)]
  [Fact ((⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)]

/-- Metric space structure on `DobrushinSpace S X` induced by the Dobrushin distance $D$ on
countable products of Polish Borel metric spaces of uniformly bounded diameter. -/
noncomputable instance instMetricSpace : MetricSpace (DobrushinSpace S X) where
  dist := dist
  dist_self μ := dobrushinDist_self μ.toProbabilityMeasure
  dist_comm μ ν := dobrushinDist_comm μ.toProbabilityMeasure ν.toProbabilityMeasure
  dist_triangle μ ν ρ :=
    dobrushinDist_triangle Fact.out μ.toProbabilityMeasure ν.toProbabilityMeasure
      ρ.toProbabilityMeasure
  eq_of_dist_eq_zero h := DobrushinSpace.ext ((dobrushinDist_eq_zero_iff Fact.out _ _).mp h)

/-- Cauchy completeness of `DobrushinSpace S X` with respect to the Dobrushin metric $D$ on
countable products of Polish Borel metric spaces of uniformly bounded diameter. -/
noncomputable instance instCompleteSpace : CompleteSpace (DobrushinSpace S X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff] at hu
  simp only [dist_eq] at hu
  obtain ⟨ν, hν⟩ := exists_tendsto_dobrushinDist_of_cauchy Fact.out hu
  exact ⟨⟨ν⟩, tendsto_iff_dist_tendsto_zero.mpr hν⟩

end MetricAndComplete

end DobrushinSpace

/-! ### Canonical isometric equivalence between `DobrushinSpace` and `SteifSpace` -/

section IsometryEquiv

variable {S : Type*} [Countable S] {X : S → Type*} [∀ s, MetricSpace (X s)]
  [∀ s, CompleteSpace (X s)] [∀ s, SecondCountableTopology (X s)]
  [∀ s, MeasurableSpace (X s)] [∀ s, BorelSpace (X s)]
  [Fact ((⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)]

/-- Canonical isometric equivalence between `DobrushinSpace S X` and `SteifSpace S X` on a
countable product of Polish Borel metric spaces of uniformly bounded diameter, acting as the
identity on underlying Borel probability measures. -/
noncomputable def dobrushinSpaceIsometryEquivSteifSpace :
    DobrushinSpace S X ≃ᵢ SteifSpace S X where
  toFun μ := ⟨μ.toProbabilityMeasure⟩
  invFun ν := ⟨ν.toProbabilityMeasure⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun μ₁ μ₂ ↦ by
    simp only [SteifSpace.dist_eq, DobrushinSpace.dist_eq,
      dobrushinDist_eq_steifDist Fact.out]

/-- Definitional description of the underlying equivalence of
`dobrushinSpaceIsometryEquivSteifSpace`. -/
theorem dobrushinSpaceIsometryEquivSteifSpace_def :
    (dobrushinSpaceIsometryEquivSteifSpace (S := S) (X := X)).toEquiv =
      ⟨fun μ ↦ ⟨μ.toProbabilityMeasure⟩, fun ν ↦ ⟨ν.toProbabilityMeasure⟩, fun _ ↦ rfl,
        fun _ ↦ rfl⟩ := by rfl

/-- Evaluation of `dobrushinSpaceIsometryEquivSteifSpace` as a `SteifSpace` constructor. -/
theorem dobrushinSpaceIsometryEquivSteifSpace_apply (μ : DobrushinSpace S X) :
    dobrushinSpaceIsometryEquivSteifSpace μ = ⟨μ.toProbabilityMeasure⟩ := by rfl

/-- Evaluation of `dobrushinSpaceIsometryEquivSteifSpace.symm` as a `DobrushinSpace`
constructor. -/
theorem dobrushinSpaceIsometryEquivSteifSpace_symm_apply (ν : SteifSpace S X) :
    dobrushinSpaceIsometryEquivSteifSpace.symm ν = ⟨ν.toProbabilityMeasure⟩ := by rfl

@[simp, grind =]
theorem toProbabilityMeasure_dobrushinSpaceIsometryEquivSteifSpace
    (μ : DobrushinSpace S X) :
    (dobrushinSpaceIsometryEquivSteifSpace μ).toProbabilityMeasure =
      μ.toProbabilityMeasure := by rfl

@[simp, grind =]
theorem toProbabilityMeasure_dobrushinSpaceIsometryEquivSteifSpace_symm
    (ν : SteifSpace S X) :
    (dobrushinSpaceIsometryEquivSteifSpace.symm ν).toProbabilityMeasure =
      ν.toProbabilityMeasure := by rfl

end IsometryEquiv

end Papers.arxiv_2104_08365
