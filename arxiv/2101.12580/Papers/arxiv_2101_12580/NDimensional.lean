module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Connor Paul Wilson,
"On the Baire class of n-Dimensional Boundary Functions", arXiv:2101.12580 (v1),
https://arxiv.org/abs/2101.12580. Original paper copyright (c) 2021 Connor Paul Wilson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.SetTheory.Descriptive.TransfiniteBaire
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2101_12580.Defs

import Papers.arxiv_2101_12580.DiscontinuousBoundary
import Papers.arxiv_2101_12580.Witnesses

/-!
# $n$-Dimensional Boundary Functions of Transfinite Baire Class

This module formalizes Section 3 of Connor Paul Wilson, *On the Baire class of
$n$-Dimensional Boundary Functions* (`arXiv:2101.12580v1`, `wilson.tex` lines 177–188), proving
that every boundary function of a map $f : H \to Y$ of Baire class $\xi + (n - 1)$ ($\xi \ge 1$,
$n \in \mathbb{N}$) into a path-connected subset $Y \subseteq \mathbb{R}^n$ belongs to Baire class
$\xi + n$, together with concrete intended-domain non-vacuity and sharpness instantiations on the
curved unit sphere $S^2 \subseteq \mathbb{R}^3$ and on $\mathbb{R}^n$ ($n \ge 1$).

## Main declarations

- `Papers.arxiv_2101_12580.isBaireClass_add_of_isBoundaryFunction_euclidean`: for any `n : ℕ`, any
  path-connected subset `Y : Set (EuclideanSpace ℝ (Fin n))`, any ordinal `ξ ≥ 1`, any map
  `f : ↥UpperHalfPlane.upperHalfPlaneSet → ↥Y` of Baire class `ξ + ((n - 1 : ℕ) : Ordinal)`, and
  any boundary function `φ : ↥E → ↥Y` for `f` on `E ⊆ frontier UpperHalfPlane.upperHalfPlaneSet`,
  `φ` belongs to `Descriptive.IsBaireClass (ξ + (n : Ordinal))`.
- `Papers.arxiv_2101_12580.exists_boundary_witness_unitSphere_fin_three`: joint satisfiability
  and sharpness witness into `↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)` at `n = 3, ξ = 1`.
- `Papers.arxiv_2101_12580.exists_boundary_witness_euclidean`: joint satisfiability and sharpness
  witness into `↥(Set.univ : Set (EuclideanSpace ℝ (Fin n)))` for every `n ≥ 1` and `ξ ≥ 1`.

## Source correspondence

- `arXiv:2101.12580v1`, Section 3 (`wilson.tex` lines 184–186, Theorem 3.1):
  `Papers.arxiv_2101_12580.isBaireClass_add_of_isBoundaryFunction_euclidean`.
- `arXiv:2101.12580v1`, Section 3 (`wilson.tex` lines 184–186) joint non-vacuity & sharpness:
  `Papers.arxiv_2101_12580.exists_boundary_witness_unitSphere_fin_three`,
  `Papers.arxiv_2101_12580.exists_boundary_witness_euclidean`.
-/

public section

namespace Papers.arxiv_2101_12580

open Set

universe w

/-- **Baire Class of Boundary Functions into Euclidean Subsets**: if `n : ℕ`,
`Y ⊆ EuclideanSpace ℝ (Fin n)` is path-connected (`IsPathConnected Y`), `ξ ≥ 1` is an ordinal,
`f : ↥UpperHalfPlane.upperHalfPlaneSet → ↥Y` belongs to
`Descriptive.IsBaireClass (ξ + ((n - 1 : ℕ) : Ordinal))`,
`E ⊆ frontier UpperHalfPlane.upperHalfPlaneSet`, and `φ : ↥E → ↥Y` is a boundary function for `f`
(`Papers.arxiv_2101_12580.IsBoundaryFunction f E φ`), then `φ` belongs to
`Descriptive.IsBaireClass (ξ + (n : Ordinal))`.

Both `MetricSpace ↥Y` and `SeparableSpace ↥Y` are inferred automatically from
`EuclideanSpace ℝ (Fin n)`. -/
theorem isBaireClass_add_of_isBoundaryFunction_euclidean
    {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))} (hY : IsPathConnected Y)
    {ξ : Ordinal.{w}} (hξ : 1 ≤ ξ)
    {f : ↥UpperHalfPlane.upperHalfPlaneSet → ↥Y}
    (hf : Descriptive.IsBaireClass (ξ + ((n - 1 : ℕ) : Ordinal.{w})) f)
    {E : Set ℂ} (hE : E ⊆ frontier UpperHalfPlane.upperHalfPlaneSet)
    {φ : ↥E → ↥Y} (hφ : IsBoundaryFunction f E φ) :
    Descriptive.IsBaireClass (ξ + (n : Ordinal.{w})) φ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcont : Continuous φ := continuous_iff_continuousAt.mpr fun x ↦
      (continuous_const (y := φ x)).continuousAt.congr
        (Filter.Eventually.of_forall fun y ↦ Subsingleton.elim (φ x) (φ y))
    exact hcont.isBaireClass (ξ + ((0 : ℕ) : Ordinal.{w}))
  · have : PathConnectedSpace ↥Y := isPathConnected_iff_pathConnectedSpace.mp hY
    have hξn : (1 : Ordinal.{w}) ≤ ξ + ((n - 1 : ℕ) : Ordinal.{w}) := hξ.trans le_self_add
    have hφ_succ := isBaireClass_succ_of_isBoundaryFunction hξn hf hE hφ
    rwa [add_assoc, ← Nat.cast_add_one, Nat.sub_add_cancel hn] at hφ_succ

/-- **Joint Non-Vacuity & Sharpness Witness on $S^2 \subseteq \mathbb{R}^3$**:
the curved unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` is path-connected and
admits a concrete non-continuous Baire-class-`1` map `f` on `↥UpperHalfPlane.upperHalfPlaneSet`
(hence of Baire class `1 + ((3 - 1 : ℕ) : Ordinal)`), together with a boundary function `φ` on
`frontier UpperHalfPlane.upperHalfPlaneSet` satisfying all hypotheses of
`Papers.arxiv_2101_12580.isBaireClass_add_of_isBoundaryFunction_euclidean` at `n = 3, ξ = 1`,
yielding both `Descriptive.IsBaireClass ((1 : Ordinal) + 3) φ` and exact Baire class `2`
(`Descriptive.IsBaireClass 2 φ` and `¬ Descriptive.IsBaireClass 1 φ`). -/
theorem exists_boundary_witness_unitSphere_fin_three :
    IsPathConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    ∃ (f : ↥UpperHalfPlane.upperHalfPlaneSet →
        ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (φ : ↥(frontier UpperHalfPlane.upperHalfPlaneSet) →
        ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      Descriptive.IsBaireClass (1 : Ordinal.{w}) f ∧
      Descriptive.IsBaireClass ((1 : Ordinal.{w}) + ((3 - 1 : ℕ) : Ordinal.{w})) f ∧
      ¬ Continuous f ∧
      IsBoundaryFunction f (frontier UpperHalfPlane.upperHalfPlaneSet) φ ∧
      Descriptive.IsBaireClass ((1 : Ordinal.{w}) + (3 : Ordinal.{w})) φ ∧
      Descriptive.IsBaireClass (2 : Ordinal.{w}) φ ∧
      ¬ Descriptive.IsBaireClass (1 : Ordinal.{w}) φ := by
  have hY : IsPathConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPathConnected_unitSphere_fin_three
  have : PathConnectedSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp hY
  obtain ⟨f, φ, hf_b1, hf_nc, hbd, hφ_nb1⟩ :=
    exists_sharp_boundary_witness_unitSphere_fin_three.{w}
  have hf_b3 : Descriptive.IsBaireClass ((1 : Ordinal.{w}) + ((3 - 1 : ℕ) : Ordinal.{w})) f :=
    hf_b1.mono le_self_add
  have hφ_b4 : Descriptive.IsBaireClass ((1 : Ordinal.{w}) + ((3 : ℕ) : Ordinal.{w})) φ :=
    isBaireClass_add_of_isBoundaryFunction_euclidean hY
      (le_rfl : (1 : Ordinal.{w}) ≤ 1) hf_b3 Subset.rfl hbd
  have hφ_b2 : Descriptive.IsBaireClass (2 : Ordinal.{w}) φ := by
    have hsucc := isBaireClass_succ_of_isBoundaryFunction
      (le_rfl : (1 : Ordinal.{w}) ≤ 1) hf_b1 Subset.rfl hbd
    simpa [one_add_one_eq_two] using hsucc
  refine ⟨hY, f, φ, hf_b1, hf_b3, hf_nc, hbd, ?_, hφ_b2, hφ_nb1⟩
  simpa using hφ_b4

/-- **Joint Non-Vacuity & Sharpness Witness in $\mathbb{R}^n$ (`1 ≤ n`, `1 ≤ ξ`)**:
for every dimension `n ≥ 1` and every ordinal `ξ ≥ 1`, `Set.univ : Set (EuclideanSpace ℝ (Fin n))`
is path-connected and admits a concrete non-continuous map `f` of Baire class
`ξ + ((n - 1 : ℕ) : Ordinal)` (in fact of Baire class `1`) together with a boundary function `φ` on
`frontier UpperHalfPlane.upperHalfPlaneSet` satisfying all hypotheses of
`Papers.arxiv_2101_12580.isBaireClass_add_of_isBoundaryFunction_euclidean`, yielding
`Descriptive.IsBaireClass (ξ + (n : Ordinal)) φ` and `¬ Descriptive.IsBaireClass 1 φ`. -/
theorem exists_boundary_witness_euclidean {n : ℕ} (hn : 1 ≤ n)
    {ξ : Ordinal.{w}} (hξ : 1 ≤ ξ) :
    IsPathConnected (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ∧
    ∃ (f : ↥UpperHalfPlane.upperHalfPlaneSet →
        ↥(Set.univ : Set (EuclideanSpace ℝ (Fin n))))
      (φ : ↥(frontier UpperHalfPlane.upperHalfPlaneSet) →
        ↥(Set.univ : Set (EuclideanSpace ℝ (Fin n)))),
      Descriptive.IsBaireClass (ξ + ((n - 1 : ℕ) : Ordinal.{w})) f ∧
      ¬ Continuous f ∧
      IsBoundaryFunction f (frontier UpperHalfPlane.upperHalfPlaneSet) φ ∧
      Descriptive.IsBaireClass (ξ + (n : Ordinal.{w})) φ ∧
      ¬ Descriptive.IsBaireClass (1 : Ordinal.{w}) φ := by
  let Y : Set (EuclideanSpace ℝ (Fin n)) := Set.univ
  have hY : IsPathConnected Y := convex_univ.isPathConnected Set.univ_nonempty
  let i₀ : Fin n := ⟨0, hn⟩
  have hpair : ∃ y₀ ∈ Y, ∃ y₁ ∈ Y, y₀ ≠ y₁ := by
    refine ⟨0, mem_univ _, EuclideanSpace.single i₀ (1 : ℝ), mem_univ _, ?_⟩
    intro heq
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₀) heq
    simp at hcoord
  obtain ⟨f, φ, hf_b1, hf_nc, hbd, hφ_nb1⟩ :=
    exists_sharp_boundary_witness_of_isPathConnected.{w} hY hpair
  have hf_bξn : Descriptive.IsBaireClass (ξ + ((n - 1 : ℕ) : Ordinal.{w})) f :=
    hf_b1.mono (hξ.trans le_self_add)
  have hφ_bξn : Descriptive.IsBaireClass (ξ + (n : Ordinal.{w})) φ :=
    isBaireClass_add_of_isBoundaryFunction_euclidean hY hξ hf_bξn Subset.rfl hbd
  exact ⟨hY, f, φ, hf_bξn, hf_nc, hbd, hφ_bξn, hφ_nb1⟩

end Papers.arxiv_2101_12580

end
