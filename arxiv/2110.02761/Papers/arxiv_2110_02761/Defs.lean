module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Tail estimations for functions belonging to Grand Lebesgue Spaces builded on the set with
   infinite measure", arXiv:2110.02761, https://arxiv.org/abs/2110.02761. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.MeasureTheory.Function.GrandLebesgueSpace
public import PaperLib.MeasureTheory.Function.StieltjesTailComparison
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Problem Setup and Infinite-Measure Grand Lebesgue Spaces

This module formalizes the standing infinite-measure space setup, the spaces
$G\psi_0 = G\psi[1,\infty)$ and $G\Psi = \bigcup_{1 \le a < b < \infty} G\psi(a,b)$, and the
preliminary infinite-measure observations (Remarks 1.1 and 1.3) of M. R. Formica, E. Ostrovsky,
and L. Sirota, *Tail estimations for functions belonging to Grand Lebesgue Spaces builded on the
set with infinite measure*, `arXiv:2110.02761` (2021).

## Main declarations

* `Papers.arxiv_2110_02761.InfiniteMeasureSpace`: standing hypothesis that $\mu$ is
  $\sigma$-finite with $\mu(X) = \infty$.
* `Papers.arxiv_2110_02761.glsSpaceZero`: the Grand Lebesgue Space $G\psi_0 = G\psi[1, \infty)$.
* `Papers.arxiv_2110_02761.glsUnion`: the union
  $G\Psi = \bigcup_{1 \le a < b < \infty} G\psi(a,b)$.
* `Papers.arxiv_2110_02761.remark_1_1_tail_tendsto_top`: when $\mu(X) = \infty$ and
  $f(x) \ne 0$ everywhere, $\lim_{t \to 0^+} T[f](t) = \infty$.
* `Papers.arxiv_2110_02761.remark_1_3_mgf_at_zero_eq_top`: when $\mu(X) = \infty$, the
  moment generating function $\int_X \exp(\lambda f(x))\,\mu(dx)$ diverges to $\infty$ at
  $\lambda = 0$.

## Source correspondence

* `main.tex`, Section 1 (`Statement of problem.`, lines 95–295):
  `InfiniteMeasureSpace` (lines 99–103), `glsSpaceZero` (`G\psi_0`, line 134), `glsUnion`
  (`G\Psi`, line 138), `remark_1_1_tail_tendsto_top` (Remark 1.1, lines 169–175), and
  `remark_1_3_mgf_at_zero_eq_top` (Remark 1.3, lines 280–293).

## Formalization notes

None in this module (see `README.md#formalization-notes` for Example 1.0, Example 3.1, and
Section 4 display equation `G upp estim`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2110_02761

section Setup

variable {α : Type*} [MeasurableSpace α]

/-- Standing infinite-measure hypothesis of `arXiv:2110.02761` Section 1: $(X, \mathcal{M}, \mu)$
is a $\sigma$-finite measure space with total measure $\mu(X) = \infty$. -/
def InfiniteMeasureSpace (μ : Measure α) : Prop :=
  SigmaFinite μ ∧ μ univ = ⊤

@[simp]
lemma infiniteMeasureSpace_iff {μ : Measure α} :
    InfiniteMeasureSpace μ ↔ SigmaFinite μ ∧ μ univ = ⊤ := Iff.rfl

/-- The Grand Lebesgue Space $G\psi_0 = G\psi[1, \infty)$ on $(X, \mathcal{M}, \mu)$. -/
def glsSpaceZero (μ : Measure α) (ψ : ℝ → ℝ) : Set (α → ℝ) :=
  {f | MemGLS μ 1 ⊤ ψ f}

@[simp]
lemma mem_glsSpaceZero_iff {μ : Measure α} {ψ : ℝ → ℝ} {f : α → ℝ} :
    f ∈ glsSpaceZero μ ψ ↔ MemGLS μ 1 ⊤ ψ f := Iff.rfl

/-- The union $G\Psi = \bigcup_{1 \le a < b < \infty} G\psi(a, b)$ of Grand Lebesgue Spaces over
all bounded open exponent intervals $(a, b)$ with $1 \le a < b < \infty$. -/
def glsUnion (μ : Measure α) : Set (α → ℝ) :=
  {f | ∃ a b : ℝ, 1 ≤ a ∧ a < b ∧
    ∃ ψ : ℝ → ℝ, IsGLSGenerating a (ENNReal.ofReal b) ψ ∧ MemGLS μ a (ENNReal.ofReal b) ψ f}

@[simp]
lemma mem_glsUnion_iff {μ : Measure α} {f : α → ℝ} :
    f ∈ glsUnion μ ↔ ∃ a b : ℝ, 1 ≤ a ∧ a < b ∧
      ∃ ψ : ℝ → ℝ, IsGLSGenerating a (ENNReal.ofReal b) ψ ∧ MemGLS μ a (ENNReal.ofReal b) ψ f :=
  Iff.rfl

/-- Remark 1.1: When $\mu(X) = \infty$ and $f(x) \ne 0$ for all $x \in X$, the tail function
satisfies $\lim_{t \to 0^+} T[f](t) = \mu\{x : |f(x)| > 0\} = \infty$. -/
theorem remark_1_1_tail_tendsto_top {μ : Measure α} (hμ : μ univ = ⊤)
    {f : α → ℝ} (hf : ∀ x : α, f x ≠ 0) :
    Tendsto (tailMeasure μ f) (𝓝[>] 0) (𝓝 ⊤) := by
  have hpos_set : {x : α | 0 < |f x|} = univ := by
    ext x
    simp [hf x]
  have hlim := tendsto_tailMeasure_zero_nhdsGT μ f
  rwa [hpos_set, hμ] at hlim

/-- Remark 1.3: On a space with $\mu(X) = \infty$, the moment generating function
$\int_X \exp(\lambda f(x))\,\mu(dx)$ equals $\infty$ at $\lambda = 0$. -/
theorem remark_1_3_mgf_at_zero_eq_top {μ : Measure α} (hμ : μ univ = ⊤) (f : α → ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ((0 : ℝ) * f x)) ∂μ = ⊤ := by
  simp [hμ]

end Setup

end Papers.arxiv_2110_02761
