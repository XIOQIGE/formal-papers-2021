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

public import Papers.arxiv_2101_05762.CircleNonlinearityLowerBound
public import Papers.arxiv_2101_05762.FiveSegmentAndGluing

import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2101_05762.HyperspaceAndGH
import Papers.arxiv_2101_05762.NonlinearityDegree

/-!
# Exact Gromov–Hausdorff Distance Between Segment and Circle

This module completes the formalization of Yibo Ji and Alexey A. Tuzhilin, *Gromov–Hausdorff
Distance Between Segment and Circle* (`arXiv:2101.05762v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
1. **Nonlinearity lower bound for segments and the circle (``,
   ``, and middle-plateau Proposition, lines 696–727, 780–803)**:
   applying `sub_nonlinearityDegree_div_three_le_ghDist` to $S^1$ and $[0, \lambda]$ (which has
   $c([0, \lambda]) = 0$) yields $\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1) \ge \frac{\pi}{3}$
   for all $\lambda \ge 0$, establishing $\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1) =
   \frac{\pi}{3}$ on $[\frac{2\pi}{3}, \frac{7\pi}{6}]$, $[\pi, \frac{5\pi}{3}]$, and the full
   plateau $[\frac{2\pi}{3}, \frac{5\pi}{3}]$.
2. **Main Theorem (lines 830–841)**: complete piecewise evaluation of
   $\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1)$ for every $\lambda \ge 0$:
   $$\mathrm{d}_{\mathrm{GH}}(I_\lambda, S^1) = \begin{cases}
     \frac{\pi}{2} - \frac{\lambda}{4} & \text{for } 0 \le \lambda \le \frac{2\pi}{3}, \\
     \frac{\pi}{3} & \text{for } \frac{2\pi}{3} \le \lambda \le \frac{5\pi}{3}, \\
     \frac{\lambda - \pi}{2} & \text{for } \lambda \ge \frac{5\pi}{3}.
   \end{cases}$$
3. **Strict inequality example for $\mathcal{H}(\mathbb{R})$ approximation (Section 4,
   lines 436–443)**: $c(S^1) = \pi$ by the intermediate value theorem applied to
   $x \mapsto f(x) - f(-x)$ on the connected unit circle, whereas
   $\mathrm{d}_{\mathrm{GH}}(S^1, [0, \frac{2\pi}{3}]) = \frac{\pi}{3} < \frac{\pi}{2} =
   \frac{c(S^1)}{2}$, showing that $\inf_{Z \in \mathcal{P}_0(\mathbb{R})}
   \mathrm{d}_{\mathrm{GH}}(X, Z) \le \frac{c(X)}{2}$ can be strict even for compact $X$.

## Main declarations

- `Papers.arxiv_2101_05762.pi_div_three_le_ghDist_Icc_sphere1_of_nonneg`,
  `Papers.arxiv_2101_05762.pi_div_three_le_ghDist_Icc_sphere1`,
  `Papers.arxiv_2101_05762.ghDist_Icc_sphere1_eq_pi_div_three_of_le_seven_pi_div_six`,
  `Papers.arxiv_2101_05762.ghDist_Icc_sphere1_eq_pi_div_three_of_pi_le`,
  `Papers.arxiv_2101_05762.ghDist_Icc_sphere1_eq_pi_div_three`: middle-plateau lower bound and
  exact evaluations (``, ``, and
  middle-regime Proposition).
- `Papers.arxiv_2101_05762.ghDist_Icc_sphere1_eq`,
  `Papers.arxiv_2101_05762.ghDist_Icc_addCircle_eq`,
  `Papers.arxiv_2101_05762.toReal_correspondenceEGHDist_Icc_sphere1_eq`,
  `Papers.arxiv_2101_05762.ghDist_Icc_sphere1_cases`: Main Theorem across all $\lambda \ge 0$.
- `Papers.arxiv_2101_05762.pi_le_nonlinearityDegree_withInducedLength_sphere1`,
  `Papers.arxiv_2101_05762.nonlinearityDegree_withInducedLength_sphere1_eq_pi`,
  `Papers.arxiv_2101_05762.exists_closedBoundeds_real_ghDist_lt_half_nonlinearityDegree_sphere1`:
  Section 4 unit-circle strict inequality example.

## Source correspondence

In `JiTuzhilin.tex` (`arXiv:2101.05762v1`, inside
`Papers.arxiv_2101_05762`):
- `` (lines 780–791):
  `pi_div_three_le_ghDist_Icc_sphere1_of_nonneg`, `pi_div_three_le_ghDist_Icc_sphere1`,
  `pi_div_three_le_ghDist_Icc_addCircle`,
  `pi_div_three_le_toReal_correspondenceEGHDist_Icc_sphere1`.
- Middle-regime Proposition (lines 793–803): `ghDist_Icc_sphere1_eq_pi_div_three_of_pi_le`,
  `ghDist_Icc_addCircle_eq_pi_div_three_of_pi_le`.
- `` (lines 696–727) & combined plateau:
  `ghDist_Icc_sphere1_eq_pi_div_three_of_le_seven_pi_div_six`,
  `ghDist_Icc_addCircle_eq_pi_div_three_of_le_seven_pi_div_six`,
  `ghDist_Icc_sphere1_eq_pi_div_three`, `ghDist_Icc_addCircle_eq_pi_div_three`.
- Main Theorem (lines 830–841): `ghDist_Icc_sphere1_eq`, `ghDist_Icc_addCircle_eq`,
  `toReal_correspondenceEGHDist_Icc_sphere1_eq`, `ghDist_Icc_sphere1_cases`.
- Section 4 Example (lines 436–443): `pi_le_nonlinearityDegree_withInducedLength_sphere1`,
  `nonlinearityDegree_withInducedLength_sphere1_eq_pi`,
  `exists_closedBoundeds_real_ghDist_lt_half_nonlinearityDegree_sphere1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05762

open GromovHausdorff Metric Set
open scoped ENNReal NNReal Topology Papers.arxiv_2101_05762

/-! ### Middle-Plateau Lower Bound and Evaluations (``) -/

section MiddlePlateau

/-- For every $\lambda \ge 0$, the Gromov–Hausdorff distance between $[0, \lambda]$ and the
intrinsic Euclidean unit circle $S^1$ is at least $\frac{\pi}{3}$, since $c([0, \lambda]) = 0$ and
$S^1$ admits the diameter-realizing antipodal involution. -/
theorem pi_div_three_le_ghDist_Icc_sphere1_of_nonneg {l : ℝ} [Fact (0 ≤ l)] :
    Real.pi / 3 ≤
      ghDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  have hc : nonlinearityDegree (Set.Icc (0 : ℝ) l) <
      Metric.diam
        (Set.univ : Set (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) := by
    rw [nonlinearityDegree_subtype_real_eq_zero, diam_withInducedLength_sphere1]
    exact Real.pi_pos
  have h := sub_nonlinearityDegree_div_three_le_ghDist
    sphere1AntipodeHomeomorph involutive_sphere1AntipodeHomeomorph
    (fun x ↦ (dist_sphere1AntipodeHomeomorph_self x).trans diam_withInducedLength_sphere1.symm) hc
  rw [nonlinearityDegree_subtype_real_eq_zero, diam_withInducedLength_sphere1, sub_zero,
    ghDist_eq_toReal_correspondenceEGHDist, Metric.correspondenceEGHDist_comm,
    ← ghDist_eq_toReal_correspondenceEGHDist] at h
  exact h

/-- Lemma (``): for each $\pi \le \lambda \le \frac{5\pi}{3}$,
$\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1) \ge \frac{\pi}{3}$. -/
theorem pi_div_three_le_ghDist_Icc_sphere1 {l : ℝ} [Fact (0 ≤ l)]
    (_hl₁ : Real.pi ≤ l) (_hl₂ : l ≤ 5 * Real.pi / 3) :
    Real.pi / 3 ≤
      ghDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  pi_div_three_le_ghDist_Icc_sphere1_of_nonneg

/-- Quotient-circle counterpart of ``: for
$\pi \le \lambda \le \frac{5\pi}{3}$,
$\mathrm{d}_{\mathrm{GH}}([0, \lambda], \mathrm{AddCircle}(2\pi)) \ge \frac{\pi}{3}$. -/
theorem pi_div_three_le_ghDist_Icc_addCircle {l : ℝ} [Fact (0 ≤ l)]
    (hl₁ : Real.pi ≤ l) (hl₂ : l ≤ 5 * Real.pi / 3) :
    Real.pi / 3 ≤ ghDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi)) := by
  rw [← ghDist_withInducedLength_sphere1_right]
  exact pi_div_three_le_ghDist_Icc_sphere1 hl₁ hl₂

/-- Real `Metric.correspondenceEGHDist` version of ``: for
$\pi \le \lambda \le \frac{5\pi}{3}$,
$\frac{\pi}{3} \le (\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}([0, \lambda], S^1)).\mathrm{toReal}$.
-/
theorem pi_div_three_le_toReal_correspondenceEGHDist_Icc_sphere1
    {l : ℝ} (hl₁ : Real.pi ≤ l) (hl₂ : l ≤ 5 * Real.pi / 3) :
    Real.pi / 3 ≤
      (Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))).toReal := by
  have : Fact (0 ≤ l) := ⟨by linarith [Real.pi_pos]⟩
  rw [← ghDist_eq_toReal_correspondenceEGHDist]
  exact pi_div_three_le_ghDist_Icc_sphere1 hl₁ hl₂

/-- Proposition (Section 6, lines 793–803): if $\pi \le \lambda \le \frac{5\pi}{3}$, then
$\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1) = \frac{\pi}{3}$. -/
theorem ghDist_Icc_sphere1_eq_pi_div_three_of_pi_le {l : ℝ} [Fact (0 ≤ l)]
    (hl₁ : Real.pi ≤ l) (hl₂ : l ≤ 5 * Real.pi / 3) :
    ghDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      Real.pi / 3 :=
  le_antisymm (ghDist_Icc_sphere1_le_pi_div_three_of_pi_le hl₁ hl₂)
    (pi_div_three_le_ghDist_Icc_sphere1 hl₁ hl₂)

/-- Quotient-circle counterpart of the middle-regime Proposition: if
$\pi \le \lambda \le \frac{5\pi}{3}$, then
$\mathrm{d}_{\mathrm{GH}}([0, \lambda], \mathrm{AddCircle}(2\pi)) = \frac{\pi}{3}$. -/
theorem ghDist_Icc_addCircle_eq_pi_div_three_of_pi_le {l : ℝ} [Fact (0 ≤ l)]
    (hl₁ : Real.pi ≤ l) (hl₂ : l ≤ 5 * Real.pi / 3) :
    ghDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi)) = Real.pi / 3 := by
  rw [← ghDist_withInducedLength_sphere1_right]
  exact ghDist_Icc_sphere1_eq_pi_div_three_of_pi_le hl₁ hl₂

/-- Proposition (``): if $\frac{2\pi}{3} \le \lambda \le \frac{7\pi}{6}$,
then $\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1) = \frac{\pi}{3}$. -/
theorem ghDist_Icc_sphere1_eq_pi_div_three_of_le_seven_pi_div_six {l : ℝ} [Fact (0 ≤ l)]
    (hl₁ : 2 * Real.pi / 3 ≤ l) (hl₂ : l ≤ 7 * Real.pi / 6) :
    ghDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      Real.pi / 3 :=
  le_antisymm (ghDist_Icc_sphere1_le_pi_div_three_of_le_seven_pi_div_six hl₁ hl₂)
    pi_div_three_le_ghDist_Icc_sphere1_of_nonneg

/-- Quotient-circle counterpart of ``: if
$\frac{2\pi}{3} \le \lambda \le \frac{7\pi}{6}$, then
$\mathrm{d}_{\mathrm{GH}}([0, \lambda], \mathrm{AddCircle}(2\pi)) = \frac{\pi}{3}$. -/
theorem ghDist_Icc_addCircle_eq_pi_div_three_of_le_seven_pi_div_six {l : ℝ} [Fact (0 ≤ l)]
    (hl₁ : 2 * Real.pi / 3 ≤ l) (hl₂ : l ≤ 7 * Real.pi / 6) :
    ghDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi)) = Real.pi / 3 := by
  rw [← ghDist_withInducedLength_sphere1_right]
  exact ghDist_Icc_sphere1_eq_pi_div_three_of_le_seven_pi_div_six hl₁ hl₂

/-- Complete middle-plateau evaluation: if $\frac{2\pi}{3} \le \lambda \le \frac{5\pi}{3}$, then
$\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1) = \frac{\pi}{3}$. -/
theorem ghDist_Icc_sphere1_eq_pi_div_three {l : ℝ} [Fact (0 ≤ l)]
    (hl₁ : 2 * Real.pi / 3 ≤ l) (hl₂ : l ≤ 5 * Real.pi / 3) :
    ghDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      Real.pi / 3 :=
  le_antisymm (ghDist_Icc_sphere1_le_pi_div_three hl₁ hl₂)
    pi_div_three_le_ghDist_Icc_sphere1_of_nonneg

/-- Complete middle-plateau evaluation for `AddCircle (2 * Real.pi)`: if
$\frac{2\pi}{3} \le \lambda \le \frac{5\pi}{3}$, then
$\mathrm{d}_{\mathrm{GH}}([0, \lambda], \mathrm{AddCircle}(2\pi)) = \frac{\pi}{3}$. -/
theorem ghDist_Icc_addCircle_eq_pi_div_three {l : ℝ} [Fact (0 ≤ l)]
    (hl₁ : 2 * Real.pi / 3 ≤ l) (hl₂ : l ≤ 5 * Real.pi / 3) :
    ghDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi)) = Real.pi / 3 := by
  rw [← ghDist_withInducedLength_sphere1_right]
  exact ghDist_Icc_sphere1_eq_pi_div_three hl₁ hl₂

end MiddlePlateau

/-! ### Main Theorem (Section 6, lines 830–841) -/

section MainTheorem

/-- Main Theorem of Ji and Tuzhilin (`arXiv:2101.05762v1`, Section 6, lines 830–841): for every
$\lambda \ge 0$, the Gromov–Hausdorff distance between the segment $I_\lambda = [0, \lambda]$ and
the standard Euclidean unit circle $S^1 = \{(x, y) \in \mathbb{R}^2 : x^2 + y^2 = 1\}$ equipped
with its intrinsic length metric equals
$\frac{\pi}{2} - \frac{\lambda}{4}$ for $0 \le \lambda \le \frac{2\pi}{3}$,
$\frac{\pi}{3}$ for $\frac{2\pi}{3} \le \lambda \le \frac{5\pi}{3}$, and
$\frac{\lambda - \pi}{2}$ for $\lambda \ge \frac{5\pi}{3}$. -/
theorem ghDist_Icc_sphere1_eq (l : ℝ) [Fact (0 ≤ l)] :
    ghDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      if l ≤ 2 * Real.pi / 3 then Real.pi / 2 - l / 4
      else if l ≤ 5 * Real.pi / 3 then Real.pi / 3
      else (l - Real.pi) / 2 := by
  split_ifs with h1 h2
  · exact ghDist_Icc_sphere1_eq_of_le_two_pi_div_three h1
  · exact ghDist_Icc_sphere1_eq_pi_div_three (le_of_not_ge h1) h2
  · exact ghDist_Icc_sphere1_eq_of_five_pi_div_three_le (le_of_not_ge h2)

/-- Quotient-circle form of the Main Theorem: for every $\lambda \ge 0$, the Gromov–Hausdorff
distance between $[0, \lambda]$ and `AddCircle (2 * Real.pi)` follows the same three-regime
piecewise formula. -/
theorem ghDist_Icc_addCircle_eq (l : ℝ) [Fact (0 ≤ l)] :
    ghDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi)) =
      if l ≤ 2 * Real.pi / 3 then Real.pi / 2 - l / 4
      else if l ≤ 5 * Real.pi / 3 then Real.pi / 3
      else (l - Real.pi) / 2 := by
  rw [← ghDist_withInducedLength_sphere1_right]
  exact ghDist_Icc_sphere1_eq l

/-- Unbundled real `Metric.correspondenceEGHDist` form of the Main Theorem for any $\lambda \ge 0$.
-/
theorem toReal_correspondenceEGHDist_Icc_sphere1_eq {l : ℝ} (hl : 0 ≤ l) :
    (Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))).toReal =
      if l ≤ 2 * Real.pi / 3 then Real.pi / 2 - l / 4
      else if l ≤ 5 * Real.pi / 3 then Real.pi / 3
      else (l - Real.pi) / 2 := by
  have : Fact (0 ≤ l) := ⟨hl⟩
  rw [← ghDist_eq_toReal_correspondenceEGHDist]
  exact ghDist_Icc_sphere1_eq l

/-- Three-regime conjunction form of the Main Theorem: for any $\lambda \ge 0$,
$\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1)$ equals $\frac{\pi}{2} - \frac{\lambda}{4}$ on
$[0, \frac{2\pi}{3}]$, $\frac{\pi}{3}$ on $[\frac{2\pi}{3}, \frac{5\pi}{3}]$, and
$\frac{\lambda - \pi}{2}$ on $[\frac{5\pi}{3}, \infty)$. -/
theorem ghDist_Icc_sphere1_cases (l : ℝ) [Fact (0 ≤ l)] :
    (l ≤ 2 * Real.pi / 3 →
      ghDist (Set.Icc (0 : ℝ) l)
          (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
        Real.pi / 2 - l / 4) ∧
    (2 * Real.pi / 3 ≤ l → l ≤ 5 * Real.pi / 3 →
      ghDist (Set.Icc (0 : ℝ) l)
          (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
        Real.pi / 3) ∧
    (5 * Real.pi / 3 ≤ l →
      ghDist (Set.Icc (0 : ℝ) l)
          (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
        (l - Real.pi) / 2) :=
  ⟨fun h ↦ ghDist_Icc_sphere1_eq_of_le_two_pi_div_three h,
   fun h₁ h₂ ↦ ghDist_Icc_sphere1_eq_pi_div_three h₁ h₂,
   fun h ↦ ghDist_Icc_sphere1_eq_of_five_pi_div_three_le h⟩

end MainTheorem

/-! ### Section 4 Example: Strict Inequality for Compact Subsets of $\mathbb{R}$ -/

section CircleNonlinearityExample

/-- Example (Section 4, lines 436–443): the nonlinearity degree of the intrinsic Euclidean unit
circle $S^1$ satisfies $c(S^1) \ge \pi$, because for any $1$-Lipschitz function $f : S^1 \to
\mathbb{R}$, the continuous odd function $g(x) = f(x) - f(-x)$ vanishes at some $x_0 \in S^1$ by
the intermediate value theorem, giving $\mathrm{dist}(x_0, -x_0) - |f(x_0) - f(-x_0)| = \pi$. -/
theorem pi_le_nonlinearityDegree_withInducedLength_sphere1 :
    Real.pi ≤
      nonlinearityDegree
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  set S := WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hfin : nonlinearityEDegree S ≠ ⊤ := nonlinearityEDegree_ne_top_of_boundedSpace S
  rw [nonlinearityDegree_def, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hfin, nonlinearityEDegree_def]
  refine le_iInf₂ fun f hf ↦ ?_
  let g : S → ℝ := fun x ↦ f x - f (sphere1AntipodeHomeomorph x)
  have hg_cont : Continuous g :=
    hf.continuous.sub (hf.continuous.comp sphere1AntipodeHomeomorph.continuous)
  let x₁ : S := Classical.arbitrary S
  have hmem0 : (0 : ℝ) ∈ Set.Icc (g x₁) (g (sphere1AntipodeHomeomorph x₁)) ∪
      Set.Icc (g (sphere1AntipodeHomeomorph x₁)) (g x₁) := by
    have hanti : g (sphere1AntipodeHomeomorph x₁) = -g x₁ := by
      dsimp only [g]
      rw [involutive_sphere1AntipodeHomeomorph x₁]
      ring
    rw [hanti]
    rcases le_total (g x₁) 0 with hle | hge
    · exact Or.inl ⟨hle, by linarith⟩
    · exact Or.inr ⟨by linarith, hge⟩
  have hzero : ∃ x₀ : S, g x₀ = 0 := by
    rcases hmem0 with hleft | hright
    · obtain ⟨x₀, -, hx₀⟩ := isPreconnected_univ.intermediate_value
        (Set.mem_univ x₁) (Set.mem_univ (sphere1AntipodeHomeomorph x₁)) hg_cont.continuousOn hleft
      exact ⟨x₀, hx₀⟩
    · obtain ⟨x₀, -, hx₀⟩ := isPreconnected_univ.intermediate_value
        (Set.mem_univ (sphere1AntipodeHomeomorph x₁)) (Set.mem_univ x₁) hg_cont.continuousOn hright
      exact ⟨x₀, hx₀⟩
  obtain ⟨x₀, hx₀⟩ := hzero
  have hf_eq : f x₀ = f (sphere1AntipodeHomeomorph x₀) := sub_eq_zero.mp hx₀
  calc ENNReal.ofReal Real.pi
    _ = ENNReal.ofReal (dist x₀ (sphere1AntipodeHomeomorph x₀) -
          |f x₀ - f (sphere1AntipodeHomeomorph x₀)|) := by
        rw [dist_comm, dist_sphere1AntipodeHomeomorph_self, hf_eq, sub_self, abs_zero, sub_zero]
    _ ≤ ⨆ (x : S) (y : S), ENNReal.ofReal (dist x y - |f x - f y|) :=
        le_iSup₂_of_le x₀ (sphere1AntipodeHomeomorph x₀) le_rfl

/-- The nonlinearity degree of the intrinsic Euclidean unit circle equals $\pi$. -/
theorem nonlinearityDegree_withInducedLength_sphere1_eq_pi :
    nonlinearityDegree
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      Real.pi := by
  refine le_antisymm ?_ pi_le_nonlinearityDegree_withInducedLength_sphere1
  exact (nonlinearityDegree_le_diam _).trans_eq diam_withInducedLength_sphere1

/-- Example (Section 4, lines 436–443): for the compact intrinsic unit circle $S^1$, the closed
bounded subset $Z = [0, \frac{2\pi}{3}] \in \mathcal{H}(\mathbb{R})$ satisfies
$\mathrm{d}_{\mathrm{GH}}(S^1, Z) = \frac{\pi}{3} < \frac{\pi}{2} = \frac{c(S^1)}{2}$, showing
that the bound $\inf_{Z \in \mathcal{P}_0(\mathbb{R})} \mathrm{d}_{\mathrm{GH}}(X, Z) \le
\frac{c(X)}{2}$ can be strict even for compact metric spaces. -/
theorem exists_closedBoundeds_real_ghDist_lt_half_nonlinearityDegree_sphere1 :
    ∃ Z : Metric.ClosedBoundeds ℝ,
      ghDist (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) Z <
        nonlinearityDegree
          (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) / 2 := by
  have hl₀ : 0 ≤ 2 * Real.pi / 3 := by positivity
  have : Fact (0 ≤ 2 * Real.pi / 3) := ⟨hl₀⟩
  let Z : Metric.ClosedBoundeds ℝ :=
    ⟨Set.Icc (0 : ℝ) (2 * Real.pi / 3),
      ⟨⟨0, le_rfl, hl₀⟩, isClosed_Icc, Metric.isBounded_Icc 0 (2 * Real.pi / 3)⟩⟩
  refine ⟨Z, ?_⟩
  have hgh : ghDist (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) Z =
      Real.pi / 3 := by
    rw [ghDist_eq_toReal_correspondenceEGHDist, Metric.correspondenceEGHDist_comm,
      ← ghDist_eq_toReal_correspondenceEGHDist]
    exact (ghDist_Icc_sphere1_eq_of_le_two_pi_div_three le_rfl).trans (by ring)
  rw [hgh, nonlinearityDegree_withInducedLength_sphere1_eq_pi]
  linarith [Real.pi_pos]

end CircleNonlinearityExample

end Papers.arxiv_2101_05762

end
