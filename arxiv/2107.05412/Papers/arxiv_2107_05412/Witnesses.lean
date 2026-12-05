module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián Burella Pérez, Sydney Hauke, Umberto
   Lupo, Matteo Caorsi, Alberto Dassatti, "giotto-ph: A Python Library for High-Performance
   Computation of Persistent Homology of Vietoris-Rips Filtrations", arXiv:2107.05412,
   https://arxiv.org/abs/2107.05412. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2107_05412.EdgeCollapser
public import Papers.arxiv_2107_05412.MatrixReduction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Witnesses (`arXiv:2107.05412`)

This module provides concrete, unconditional, non-degenerate witnesses inhabiting all main
structures and theorem hypotheses of the formalization:

1. **Four-point metric line `FourPointLine` (`{0, 1, 2, 3} ⊂ ℝ`):**
   - `enclosingRadius FourPointLine = 2 < 3 = Metric.diam Set.univ`, so enclosing-radius
     thresholding strictly deletes edge `{0, 3}`.
   - In the resulting thresholded graph, edges `{0, 2}` and `{1, 3}` are strictly
     filtered-dominated by vertices `1` and `2`, yielding a two-step `EdgeCollapserSeq` that
     sparsifies the `6`-edge distance graph down to the `3`-edge path `0 - 1 - 2 - 3` while
     preserving all singular homology groups at every filtration scale `t : ℝ`.
2. **Concrete `4 × 3` boundary matrix over `ZMod 2` (`𝔽_2`, `main.tex:134, 242`):**
   - Exhibits a genuine apparent pair `(2, 1)`.
   - Exhibits two distinct invertible upper-triangular matrices `V₁ ≠ V₂` producing distinct
     reduced matrices `D * V₁ ≠ D * V₂` with identical persistence pairing `colLow`.

## Main definitions

* `Papers.arxiv_2107_05412.FourPointLine`: four-point metric space `{0, 1, 2, 3} ⊂ ℝ`.
* `Papers.arxiv_2107_05412.witnessBoundaryMatrix`: `4 × 3` boundary matrix over `ZMod 2`.
* `Papers.arxiv_2107_05412.witnessUpperTriV₁` and
  `Papers.arxiv_2107_05412.witnessUpperTriV₂`: distinct invertible upper-triangular reduction
  matrices over `ZMod 2`.

## Main results

* `Papers.arxiv_2107_05412.enclosingRadius_fourPointLine`: `enclosingRadius FourPointLine = 2`.
* `Papers.arxiv_2107_05412.enclosingThreshold_fourPointLine_drops_long_edge`: thresholding at
  `enclosingRadius` strictly removes `{0, 3}` (`3 ↦ ⊤`).
* `Papers.arxiv_2107_05412.fourPointLine_edgeCollapserSeq`: two-step `EdgeCollapserSeq`
  collapsing both `{0, 2}` and `{1, 3}` on `enclosingThresholdedGraph FourPointLine`.
* `Papers.arxiv_2107_05412.witnessBoundaryMatrix_joint_nonvacuity`: simultaneous witness for
  `IsApparentPair`, `IsInvertibleUpperTriangular`, `IsReduced`, `D * V₁ ≠ D * V₂`, and
  `colLow (D * V₁) = colLow (D * V₂)`.
-/

public section

namespace Papers.arxiv_2107_05412

/-- Four distinct points `{0, 1, 2, 3}` on the real line with their induced Euclidean metric. -/
@[ext]
structure FourPointLine where
  /-- Index in `Fin 4` identifying the point `0, 1, 2, 3 ∈ ℝ`. -/
  val : Fin 4
  deriving DecidableEq

/-- Canonical equivalence `FourPointLine ≃ Fin 4`. -/
def fourPointLineEquiv : FourPointLine ≃ Fin 4 where
  toFun := FourPointLine.val
  invFun := FourPointLine.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeFourPointLine : Fintype FourPointLine :=
  Fintype.ofEquiv (Fin 4) fourPointLineEquiv.symm

instance instNonemptyFourPointLine : Nonempty FourPointLine :=
  ⟨⟨0⟩⟩

/-- Canonical embedding of `FourPointLine` into `ℝ` as `{0, 1, 2, 3}`. -/
def fourPointEmbed (i : FourPointLine) : ℝ := (i.val.val : ℝ)

theorem fourPointEmbed_injective : Function.Injective fourPointEmbed := by
  intro a b h
  have hnat : a.val.val = b.val.val := Nat.cast_injective h
  exact FourPointLine.ext (Fin.ext hnat)

instance instMetricSpaceFourPointLine : MetricSpace FourPointLine :=
  MetricSpace.induced fourPointEmbed fourPointEmbed_injective inferInstance

theorem dist_fourPointLine (a b : FourPointLine) :
    dist a b = |(a.val.val : ℝ) - (b.val.val : ℝ)| := by
  rfl

/-- On `FourPointLine = {0, 1, 2, 3} ⊂ ℝ`, the minimum enclosing radius is `2` (attained at
centers `1` and `2`), strictly smaller than the diameter `3`. -/
theorem enclosingRadius_fourPointLine :
    enclosingRadius FourPointLine = 2 := by
  refine le_antisymm ?_ ?_
  · refine enclosingRadius_le_iff.mpr ⟨⟨1⟩, fun y => ?_⟩
    rcases y with ⟨y⟩
    rw [dist_fourPointLine]
    fin_cases y <;> norm_num
  · by_contra hlt
    push Not at hlt
    obtain ⟨⟨x₀⟩, hx₀⟩ := exists_enclosingCenter (X := FourPointLine)
    fin_cases x₀
    · have h := (hx₀ ⟨3⟩).trans_lt hlt
      rw [dist_fourPointLine] at h
      norm_num at h
    · have h := (hx₀ ⟨3⟩).trans_lt hlt
      rw [dist_fourPointLine] at h
      norm_num at h
    · have h := (hx₀ ⟨0⟩).trans_lt hlt
      rw [dist_fourPointLine] at h
      norm_num at h
    · have h := (hx₀ ⟨0⟩).trans_lt hlt
      rw [dist_fourPointLine] at h
      norm_num at h

/-- On `FourPointLine`, the diameter is `3`, strictly exceeding `enclosingRadius = 2`. -/
theorem enclosingRadius_lt_diam_fourPointLine :
    enclosingRadius FourPointLine < Metric.diam (Set.univ : Set FourPointLine) := by
  rw [enclosingRadius_fourPointLine]
  have h3 : (3 : ℝ) ≤ Metric.diam (Set.univ : Set FourPointLine) := by
    have hd := Metric.dist_le_diam_of_mem (s := (Set.univ : Set FourPointLine))
      Set.finite_univ.isBounded (Set.mem_univ (⟨0⟩ : FourPointLine))
      (Set.mem_univ (⟨3⟩ : FourPointLine))
    rw [dist_fourPointLine] at hd
    norm_num at hd
    exact hd
  linarith

/-- Enclosing-radius thresholding strictly removes edge `{0, 3}` on `FourPointLine` (raising its
weight from `3` to `⊤`). -/
theorem enclosingThreshold_fourPointLine_drops_long_edge :
    (enclosingThresholdedGraph FourPointLine).edgeWeight ⟨0⟩ ⟨3⟩ = ⊤ := by
  refine enclosingThresholdedGraph_edgeWeight_of_gt ?_
  rw [enclosingRadius_fourPointLine, dist_fourPointLine]
  norm_num

/-- Two-step `EdgeCollapserSeq` on `enclosingThresholdedGraph FourPointLine`: removes both
filtered-dominated edges `{0, 2}` (dominated by `1`) and `{1, 3}` (dominated by `2`), leaving
only the `3`-edge path `0 - 1 - 2 - 3`. -/
theorem fourPointLine_edgeCollapserSeq :
    let G₀ := enclosingThresholdedGraph FourPointLine
    let G₁ := G₀.removeEdge ⟨0⟩ ⟨2⟩
    let G₂ := G₁.removeEdge ⟨1⟩ ⟨3⟩
    EdgeCollapserSeq G₀ G₂ ∧
      G₂.edgeWeight ⟨0⟩ ⟨2⟩ = ⊤ ∧
      G₂.edgeWeight ⟨1⟩ ⟨3⟩ = ⊤ ∧
      G₂.edgeWeight ⟨0⟩ ⟨3⟩ = ⊤ ∧
      G₂.edgeWeight ⟨0⟩ ⟨1⟩ = ((1 : ℝ) : WithTop ℝ) := by
  dsimp only
  let G₀ := enclosingThresholdedGraph FourPointLine
  let G₁ := G₀.removeEdge ⟨0⟩ ⟨2⟩
  let G₂ := G₁.removeEdge ⟨1⟩ ⟨3⟩
  let p0 : FourPointLine := ⟨0⟩
  let p1 : FourPointLine := ⟨1⟩
  let p2 : FourPointLine := ⟨2⟩
  let p3 : FourPointLine := ⟨3⟩
  have hG₀_le : ∀ a b : FourPointLine, |(a.val.val : ℝ) - (b.val.val : ℝ)| ≤ 2 →
      G₀.edgeWeight a b = ((|(a.val.val : ℝ) - (b.val.val : ℝ)| : ℝ) : WithTop ℝ) := by
    intro a b hab
    have hle : dist a b ≤ enclosingRadius FourPointLine := by
      rw [enclosingRadius_fourPointLine, dist_fourPointLine]
      exact hab
    simpa [dist_fourPointLine] using enclosingThresholdedGraph_edgeWeight_of_le hle
  have hG₀_gt : ∀ a b : FourPointLine, 2 < |(a.val.val : ℝ) - (b.val.val : ℝ)| →
      G₀.edgeWeight a b = ⊤ := by
    intro a b hab
    have hgt : enclosingRadius FourPointLine < dist a b := by
      rw [enclosingRadius_fourPointLine, dist_fourPointLine]
      exact hab
    exact enclosingThresholdedGraph_edgeWeight_of_gt hgt
  have hdom1 : G₀.IsFilteredDominatedEdge p0 p2 ⊤ := by
    refine G₀.isFilteredDominatedEdge_top_of_uniform_witness (w := p1)
      (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_
    · rw [enclosingThresholdedGraph_vertexWeight, hG₀_le p0 p2 (by norm_num [p0, p2])]
      norm_num [p0, p2]
    · rw [hG₀_le p1 p0 (by norm_num [p1, p0]), hG₀_le p0 p2 (by norm_num [p0, p2])]
      norm_num [p0, p1, p2]
    · rw [hG₀_le p1 p2 (by norm_num [p1, p2]), hG₀_le p0 p2 (by norm_num [p0, p2])]
      norm_num [p0, p1, p2]
    · intro z hz
      rcases z with ⟨z⟩
      fin_cases z
      · change G₀.edgeWeight p0 p1 ≤ G₀.edgeWeight p0 p0 ⊔ G₀.edgeWeight p0 p2
        rw [hG₀_le p0 p1 (by norm_num [p0, p1]), hG₀_le p0 p0 (by norm_num [p0]),
          hG₀_le p0 p2 (by norm_num [p0, p2])]
        norm_num [p0, p1, p2]
      · exact absurd rfl hz
      · change G₀.edgeWeight p2 p1 ≤ G₀.edgeWeight p2 p0 ⊔ G₀.edgeWeight p2 p2
        rw [hG₀_le p2 p1 (by norm_num [p2, p1]), hG₀_le p2 p0 (by norm_num [p2, p0]),
          hG₀_le p2 p2 (by norm_num [p2])]
        norm_num [p0, p1, p2]
      · change G₀.edgeWeight p3 p1 ≤ G₀.edgeWeight p3 p0 ⊔ G₀.edgeWeight p3 p2
        rw [hG₀_gt p3 p0 (by norm_num [p3, p0]), top_sup_eq]
        exact le_top
  have hstep1 : EdgeCollapserStep G₀ G₁ := EdgeCollapserStep.of_removeEdge hdom1
  have hdom2 : G₁.IsFilteredDominatedEdge p1 p3 ⊤ := by
    refine G₁.isFilteredDominatedEdge_top_of_uniform_witness (w := p2)
      (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_
    · rw [G₀.removeEdge_vertexWeight p0 p2 p2, enclosingThresholdedGraph_vertexWeight,
        G₀.removeEdge_edgeWeight_of_ne (u := p0) (v := p2) (a := p1) (b := p3) (by decide),
        hG₀_le p1 p3 (by norm_num [p1, p3])]
      norm_num [p1, p3]
    · rw [G₀.removeEdge_edgeWeight_of_ne (u := p0) (v := p2) (a := p2) (b := p1) (by decide),
        G₀.removeEdge_edgeWeight_of_ne (u := p0) (v := p2) (a := p1) (b := p3) (by decide),
        hG₀_le p2 p1 (by norm_num [p2, p1]), hG₀_le p1 p3 (by norm_num [p1, p3])]
      norm_num [p1, p2, p3]
    · rw [G₀.removeEdge_edgeWeight_of_ne (u := p0) (v := p2) (a := p2) (b := p3) (by decide),
        G₀.removeEdge_edgeWeight_of_ne (u := p0) (v := p2) (a := p1) (b := p3) (by decide),
        hG₀_le p2 p3 (by norm_num [p2, p3]), hG₀_le p1 p3 (by norm_num [p1, p3])]
      norm_num [p1, p2, p3]
    · intro z hz
      rcases z with ⟨z⟩
      fin_cases z
      · change G₁.edgeWeight p0 p2 ≤ G₁.edgeWeight p0 p1 ⊔ G₁.edgeWeight p0 p3
        rw [G₀.removeEdge_edgeWeight_of_ne (u := p0) (v := p2) (a := p0) (b := p3) (by decide),
          hG₀_gt p0 p3 (by norm_num [p0, p3]), sup_top_eq]
        exact le_top
      · change G₁.edgeWeight p1 p2 ≤ G₁.edgeWeight p1 p1 ⊔ G₁.edgeWeight p1 p3
        rw [G₀.removeEdge_edgeWeight_of_ne (u := p0) (v := p2) (a := p1) (b := p2) (by decide),
          G₀.removeEdge_edgeWeight_of_ne (u := p0) (v := p2) (a := p1) (b := p1) (by decide),
          G₀.removeEdge_edgeWeight_of_ne (u := p0) (v := p2) (a := p1) (b := p3) (by decide),
          hG₀_le p1 p2 (by norm_num [p1, p2]), hG₀_le p1 p1 (by norm_num [p1]),
          hG₀_le p1 p3 (by norm_num [p1, p3])]
        norm_num [p1, p2, p3]
      · exact absurd rfl hz
      · change G₁.edgeWeight p3 p2 ≤ G₁.edgeWeight p3 p1 ⊔ G₁.edgeWeight p3 p3
        rw [G₀.removeEdge_edgeWeight_of_ne (u := p0) (v := p2) (a := p3) (b := p2) (by decide),
          G₀.removeEdge_edgeWeight_of_ne (u := p0) (v := p2) (a := p3) (b := p1) (by decide),
          G₀.removeEdge_edgeWeight_of_ne (u := p0) (v := p2) (a := p3) (b := p3) (by decide),
          hG₀_le p3 p2 (by norm_num [p3, p2]), hG₀_le p3 p1 (by norm_num [p3, p1]),
          hG₀_le p3 p3 (by norm_num [p3])]
        norm_num [p1, p2, p3]
  have hstep2 : EdgeCollapserStep G₁ G₂ := EdgeCollapserStep.of_removeEdge hdom2
  refine ⟨EdgeCollapserSeq.step hstep1 (EdgeCollapserSeq.single hstep2), ?_, ?_, ?_, ?_⟩
  · rw [G₁.removeEdge_edgeWeight_of_ne (u := p1) (v := p3) (a := p0) (b := p2) (by decide),
      G₀.removeEdge_edgeWeight_self p0 p2]
  · exact G₁.removeEdge_edgeWeight_self p1 p3
  · rw [G₁.removeEdge_edgeWeight_of_ne (u := p1) (v := p3) (a := p0) (b := p3) (by decide),
      G₀.removeEdge_edgeWeight_of_ne (u := p0) (v := p2) (a := p0) (b := p3) (by decide)]
    exact enclosingThreshold_fourPointLine_drops_long_edge
  · rw [G₁.removeEdge_edgeWeight_of_ne (u := p1) (v := p3) (a := p0) (b := p1) (by decide),
      G₀.removeEdge_edgeWeight_of_ne (u := p0) (v := p2) (a := p0) (b := p1) (by decide),
      hG₀_le p0 p1 (by norm_num [p0, p1])]
    norm_num [p0, p1]

/-- Concrete `4 × 3` boundary-style matrix over `ZMod 2` (`𝔽_2`) with columns `[1, 1, 0, 0]`,
`[0, 1, 1, 0]`, and `[1, 0, 1, 0]`, where `(2, 1)` is an apparent pair and column `2` reduces
to `0`. -/
def witnessBoundaryMatrix : Matrix (Fin 4) (Fin 3) (ZMod 2) :=
  !![1, 0, 1;
     1, 1, 0;
     0, 1, 1;
     0, 0, 0]

/-- First invertible upper-triangular reduction matrix `V₁` over `ZMod 2`. -/
def witnessUpperTriV₁ : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 0, 1;
     0, 1, 1;
     0, 0, 1]

/-- Second invertible upper-triangular reduction matrix `V₂ ≠ V₁` over `ZMod 2`. -/
def witnessUpperTriV₂ : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 1, 1;
     0, 1, 1;
     0, 0, 1]

/-- **Joint Non-Vacuity Witness for Matrix Reduction, Pairing Uniqueness, and Apparent Pairs:**
On `witnessBoundaryMatrix` over `ZMod 2` (`𝔽_2`):
1. `(2, 1)` is an apparent pair (`IsApparentPair`),
2. `V₁` and `V₂` are distinct invertible upper-triangular matrices yielding distinct reduced
   matrices `D * V₁ ≠ D * V₂`,
3. Both reduced matrices share the same persistence pairing `colLow (D * V₁) = colLow (D * V₂)`
   with `colLow (D * V₂) 1 = some 2`. -/
theorem witnessBoundaryMatrix_joint_nonvacuity :
    let _ : Field (ZMod 2) := @ZMod.instField 2 ⟨Nat.prime_two⟩
    IsApparentPair witnessBoundaryMatrix (2 : Fin 4) (1 : Fin 3) ∧
      IsInvertibleUpperTriangular witnessUpperTriV₁ ∧
      IsInvertibleUpperTriangular witnessUpperTriV₂ ∧
      IsReduced (witnessBoundaryMatrix * witnessUpperTriV₁) ∧
      IsReduced (witnessBoundaryMatrix * witnessUpperTriV₂) ∧
      witnessBoundaryMatrix * witnessUpperTriV₁ ≠
        witnessBoundaryMatrix * witnessUpperTriV₂ ∧
      colLow (witnessBoundaryMatrix * witnessUpperTriV₁) =
        colLow (witnessBoundaryMatrix * witnessUpperTriV₂) ∧
      colLow (witnessBoundaryMatrix * witnessUpperTriV₂) (1 : Fin 3) = some (2 : Fin 4) := by
  let _ : Field (ZMod 2) := @ZMod.instField 2 ⟨Nat.prime_two⟩
  have happ : IsApparentPair witnessBoundaryMatrix (2 : Fin 4) (1 : Fin 3) := by
    rw [isApparentPair_iff]
    refine ⟨by decide, fun i' hi' => ?_, fun k hk => ?_⟩
    · fin_cases i'
      · exact absurd hi' (by decide)
      · exact absurd hi' (by decide)
      · exact absurd hi' (by decide)
      · decide
    · fin_cases k
      · decide
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
  have hV₁ : IsInvertibleUpperTriangular witnessUpperTriV₁ := by
    rw [isInvertibleUpperTriangular_iff]
    have hut : witnessUpperTriV₁.IsUpperTriangular := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [witnessUpperTriV₁]
    refine ⟨hut, ?_⟩
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hut]
    decide
  have hV₂ : IsInvertibleUpperTriangular witnessUpperTriV₂ := by
    rw [isInvertibleUpperTriangular_iff]
    have hut : witnessUpperTriV₂.IsUpperTriangular := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [witnessUpperTriV₂]
    refine ⟨hut, ?_⟩
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hut]
    decide
  have hR₁_eq : witnessBoundaryMatrix * witnessUpperTriV₁ =
      !![(1 : ZMod 2), 0, 0;
         1, 1, 0;
         0, 1, 0;
         0, 0, 0] := by
    decide
  have hR₂_eq : witnessBoundaryMatrix * witnessUpperTriV₂ =
      !![(1 : ZMod 2), 1, 0;
         1, 0, 0;
         0, 1, 0;
         0, 0, 0] := by
    decide
  have hlow₁_0 :
      colLow (witnessBoundaryMatrix * witnessUpperTriV₁) (0 : Fin 3) = some (1 : Fin 4) := by
    rw [hR₁_eq, colLow_eq_some_iff]
    refine ⟨by decide, fun i' hi' => ?_⟩
    fin_cases i' <;> simp_all
  have hlow₁_1 :
      colLow (witnessBoundaryMatrix * witnessUpperTriV₁) (1 : Fin 3) = some (2 : Fin 4) := by
    rw [hR₁_eq, colLow_eq_some_iff]
    refine ⟨by decide, fun i' hi' => ?_⟩
    fin_cases i' <;> simp_all
  have hlow₁_2 :
      colLow (witnessBoundaryMatrix * witnessUpperTriV₁) (2 : Fin 3) = none := by
    rw [hR₁_eq, colLow_eq_none_iff]
    intro i; fin_cases i <;> decide
  have hR₁ : IsReduced (witnessBoundaryMatrix * witnessUpperTriV₁) := by
    rw [isReduced_iff]
    intro j₁ j₂ i h1 h2
    fin_cases j₁ <;> fin_cases j₂ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hlow₁_0, hlow₁_1, hlow₁_2,
        Option.some.injEq, reduceCtorEq] at h1 h2
    all_goals
      first
      | rfl
      | exact absurd (h1.trans h2.symm) (by decide)
  have hlow₂_0 :
      colLow (witnessBoundaryMatrix * witnessUpperTriV₂) (0 : Fin 3) = some (1 : Fin 4) := by
    rw [hR₂_eq, colLow_eq_some_iff]
    refine ⟨by decide, fun i' hi' => ?_⟩
    fin_cases i' <;> simp_all
  have hlow₂_1 :
      colLow (witnessBoundaryMatrix * witnessUpperTriV₂) (1 : Fin 3) = some (2 : Fin 4) := by
    rw [hR₂_eq, colLow_eq_some_iff]
    refine ⟨by decide, fun i' hi' => ?_⟩
    fin_cases i' <;> simp_all
  have hlow₂_2 :
      colLow (witnessBoundaryMatrix * witnessUpperTriV₂) (2 : Fin 3) = none := by
    rw [hR₂_eq, colLow_eq_none_iff]
    intro i; fin_cases i <;> decide
  have hR₂ : IsReduced (witnessBoundaryMatrix * witnessUpperTriV₂) := by
    rw [isReduced_iff]
    intro j₁ j₂ i h1 h2
    fin_cases j₁ <;> fin_cases j₂ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hlow₂_0, hlow₂_1, hlow₂_2,
        Option.some.injEq, reduceCtorEq] at h1 h2
    all_goals
      first
      | rfl
      | exact absurd (h1.trans h2.symm) (by decide)
  have hne :
      witnessBoundaryMatrix * witnessUpperTriV₁ ≠
        witnessBoundaryMatrix * witnessUpperTriV₂ := by
    rw [hR₁_eq, hR₂_eq]
    decide
  exact ⟨happ, hV₁, hV₂, hR₁, hR₂, hne,
    pairing_uniqueness witnessBoundaryMatrix hV₁ hV₂ hR₁ hR₂,
    isApparentPair_colLow_eq witnessBoundaryMatrix happ hV₂ hR₂⟩

end Papers.arxiv_2107_05412
