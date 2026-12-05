module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kupper, José Miguel Zapata, "Weakly
   maxitive set functions and their possibility distributions", arXiv:2103.15102,
   https://arxiv.org/abs/2103.15102. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Order.Nachbin
public import Papers.arxiv_2103_15102.Defs

import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Order.Basic

/-!
# Preordered Topological Abelian Groups: Separation and Compact Upset Closure

This module formalizes Remarks 3.2, 5.2, and 5.8 and Appendix A of Michael Kupper and José Miguel
Zapata, *Weakly maxitive set functions and their possibility distributions* (`arXiv:2103.15102v3`),
under standard Lean axioms:

- `conePreorder`: the translation-invariant preorder $x \le y \iff y - x \in G_+$ induced on an
  additive abelian group $G$ by a submonoid $G_+ \subseteq G$
  ($0 \in G_+$, $G_+ + G_+ \subseteq G_+$), without registering a global `Preorder` instance.
- `upperClosure_eq_add_cone`, `lowerClosure_eq_sub_cone`, `orderClosedTopology_of_isClosed_cone`:
  Minkowski sum/difference representations of upper and lower closures and order-closedness when
  $G_+$ is closed.
- `hasBasisUpperLower_of_topologicalAddGroup`, `hasBasisUpperLower_opens_of_topologicalAddGroup`:
  Remark 3.2, verifying Assumption 3.1 (`HasBasisUpperLower`) for
  any preordered topological abelian group.
- `exists_monotone_continuous_sep_closedUpper`, `exists_monotone_continuous_sep_closedLower`,
  `hasMonotoneSeparation_of_topologicalAddGroup`: Remark 5.2 and
  Theorem A.1, proving Assumption 5.1 (`HasMonotoneSeparation`) for
  every preordered topological abelian group via a constructive dyadic neighborhood family
  adapting Husain's theorem.
- `isNormallyOrderedSpace_trivialCone_iff_normalSpace`,
  `isNormallyOrderedSpace_of_firstCountableTopology`,
  `isNormallyOrderedSpace_of_metrizableSpace`, `isNormallyOrderedSpace_of_lindelofSpace`:
  Remark 5.8, establishing the $G_+ = \{0\}$ equivalence with normality and ordered normality
  (`Order.IsNormallyOrderedSpace`) for every first-countable (in particular metrizable, via
  Birkhoff–Kakutani) or Lindelöf topological abelian group and arbitrary submonoid $G_+$.
- `isClosed_upperClosure_of_isCompact`, `isClosed_lowerClosure_of_isCompact`: Lemma A.2, proving
  that ${\uparrow}K$ (and ${\downarrow}K$) is closed whenever
  $G_+$ is closed and $K \subseteq G$ is compact.

## Main declarations

- `conePreorder`, `conePreorder_le_iff`, `conePreorder_add_le_add_right`,
  `conePreorder_add_le_add_left`, `conePreorder_neg_le_neg_iff`, `conePreorder_sub_le_sub_iff`,
  `upperClosure_eq_add_cone`, `lowerClosure_eq_sub_cone`, `orderClosedTopology_of_isClosed_cone`.
- `hasBasisUpperLower_of_topologicalAddGroup`, `hasBasisUpperLower_opens_of_topologicalAddGroup`,
  `isNormallyOrderedSpace_trivialCone_iff_normalSpace`,
  `isNormallyOrderedSpace_of_firstCountableTopology`,
  `isNormallyOrderedSpace_of_metrizableSpace`, `isNormallyOrderedSpace_of_lindelofSpace`.
- `exists_monotone_continuous_sep_closedUpper`, `exists_monotone_continuous_sep_closedLower`,
  `hasMonotoneSeparation_of_topologicalAddGroup`.
- `isClosed_upperClosure_of_isCompact`, `isClosed_lowerClosure_of_isCompact`.

## Source correspondence

- Paper: `arXiv:2103.15102v3`, Remarks 3.2, 5.2, 5.8 and Appendix A
  (`main.tex`).
- Remark 3.2 (`\label{rem:preorderedGroup}`, lines 240–246): `conePreorder`,
  `hasBasisUpperLower_of_topologicalAddGroup`, `hasBasisUpperLower_opens_of_topologicalAddGroup`.
- Remark 5.2 (`\label{rem:ass:top}`, lines 681–685):
  `hasBasisUpperLower_of_topologicalAddGroup`, `hasMonotoneSeparation_of_topologicalAddGroup`.
- Remark 5.8 (lines 846–854): `isNormallyOrderedSpace_trivialCone_iff_normalSpace`,
  `isNormallyOrderedSpace_of_firstCountableTopology`,
  `isNormallyOrderedSpace_of_metrizableSpace`, `isNormallyOrderedSpace_of_lindelofSpace`.
- Theorem A.1 (`\label{thm:separation}`, lines 1371–1459):
  `exists_monotone_continuous_sep_closedUpper`, `exists_monotone_continuous_sep_closedLower`,
  `hasMonotoneSeparation_of_topologicalAddGroup`.
- Lemma A.2 (`\label{lem:compactUp}`, lines 1462–1473): `isClosed_upperClosure_of_isCompact`,
  `isClosed_lowerClosure_of_isCompact`.

## Formalization Notes

None in this module (`v3` removed the earlier general normal-group monotone normality claim;
Remark 5.8's real-line sublevel claim is addressed in `Papers/arxiv_2103_15102/Errata.lean` and
`Papers/arxiv_2103_15102/CapacityLaplace.lean`).
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2103_15102

section ConePreorder

variable {G : Type*} [AddCommGroup G]

/-- The translation-invariant preorder $x \le y \iff y - x \in G_+$ induced on an additive
abelian group $G$ by a subset $G_+ \subseteq G$ containing $0$ and closed under addition. -/
@[instance_reducible]
def conePreorder (G_plus : Set G) (h0 : (0 : G) ∈ G_plus)
    (hadd : ∀ ⦃a b : G⦄, a ∈ G_plus → b ∈ G_plus → a + b ∈ G_plus) : Preorder G where
  le x y := y - x ∈ G_plus
  le_refl x := by simpa [sub_self] using h0
  le_trans _ _ _ hxy hyz := by simpa [sub_add_sub_cancel] using hadd hyz hxy

@[simp]
theorem conePreorder_le_iff {G_plus : Set G} {h0 : (0 : G) ∈ G_plus}
    {hadd : ∀ ⦃a b : G⦄, a ∈ G_plus → b ∈ G_plus → a + b ∈ G_plus} {x y : G} :
    (conePreorder G_plus h0 hadd).le x y ↔ y - x ∈ G_plus :=
  Iff.rfl

theorem conePreorder_add_le_add_right {G_plus : Set G} {h0 : (0 : G) ∈ G_plus}
    {hadd : ∀ ⦃a b : G⦄, a ∈ G_plus → b ∈ G_plus → a + b ∈ G_plus} {x y : G} (z : G)
    (hxy : (conePreorder G_plus h0 hadd).le x y) :
    (conePreorder G_plus h0 hadd).le (x + z) (y + z) := by
  simpa [conePreorder_le_iff, add_sub_add_right_eq_sub] using hxy

theorem conePreorder_add_le_add_left {G_plus : Set G} {h0 : (0 : G) ∈ G_plus}
    {hadd : ∀ ⦃a b : G⦄, a ∈ G_plus → b ∈ G_plus → a + b ∈ G_plus} {x y : G} (z : G)
    (hxy : (conePreorder G_plus h0 hadd).le x y) :
    (conePreorder G_plus h0 hadd).le (z + x) (z + y) := by
  simpa [conePreorder_le_iff, add_sub_add_left_eq_sub] using hxy

theorem conePreorder_neg_le_neg_iff {G_plus : Set G} {h0 : (0 : G) ∈ G_plus}
    {hadd : ∀ ⦃a b : G⦄, a ∈ G_plus → b ∈ G_plus → a + b ∈ G_plus} {x y : G} :
    (conePreorder G_plus h0 hadd).le (-y) (-x) ↔ (conePreorder G_plus h0 hadd).le x y := by
  rw [conePreorder_le_iff, conePreorder_le_iff, neg_sub_neg]

theorem conePreorder_sub_le_sub_iff {G_plus : Set G} {h0 : (0 : G) ∈ G_plus}
    {hadd : ∀ ⦃a b : G⦄, a ∈ G_plus → b ∈ G_plus → a + b ∈ G_plus} {x y z : G} :
    (conePreorder G_plus h0 hadd).le (x - z) (y - z) ↔ (conePreorder G_plus h0 hadd).le x y := by
  simp [conePreorder_le_iff, sub_sub_sub_cancel_right]

/-- Under `conePreorder G_plus`, the upper closure ${\uparrow}A$ equals the Minkowski sum
$A + G_+$. -/
theorem upperClosure_eq_add_cone {G_plus : Set G} {h0 : (0 : G) ∈ G_plus}
    {hadd : ∀ ⦃a b : G⦄, a ∈ G_plus → b ∈ G_plus → a + b ∈ G_plus} (A : Set G) :
    (@upperClosure G (conePreorder G_plus h0 hadd) A : Set G) = A + G_plus := by
  let _ : Preorder G := conePreorder G_plus h0 hadd
  ext y
  simp only [SetLike.mem_coe, mem_upperClosure, conePreorder_le_iff, Set.mem_add]
  refine ⟨fun ⟨a, ha, hya⟩ ↦ ⟨a, ha, y - a, hya, add_sub_cancel a y⟩, ?_⟩
  rintro ⟨a, ha, p, hp, rfl⟩
  exact ⟨a, ha, by simpa [add_sub_cancel_left] using hp⟩

/-- Under `conePreorder G_plus`, the lower closure ${\downarrow}A$ equals
$\{y \in G \mid \exists x \in A,\, x - y \in G_+\}$. -/
theorem lowerClosure_eq_sub_cone {G_plus : Set G} {h0 : (0 : G) ∈ G_plus}
    {hadd : ∀ ⦃a b : G⦄, a ∈ G_plus → b ∈ G_plus → a + b ∈ G_plus} (A : Set G) :
    (@lowerClosure G (conePreorder G_plus h0 hadd) A : Set G) =
      {y : G | ∃ x ∈ A, x - y ∈ G_plus} := by
  let _ : Preorder G := conePreorder G_plus h0 hadd
  ext y
  simp [mem_lowerClosure, conePreorder_le_iff]

/-- Under `conePreorder G_plus`, the lower closure of a set $A$ equals the Minkowski sum
$A + (-G_+)$. -/
theorem lowerClosure_eq_add_neg_cone {G_plus : Set G} {h0 : (0 : G) ∈ G_plus}
    {hadd : ∀ ⦃a b : G⦄, a ∈ G_plus → b ∈ G_plus → a + b ∈ G_plus} (A : Set G) :
    (@lowerClosure G (conePreorder G_plus h0 hadd) A : Set G) = A + (-G_plus) := by
  rw [lowerClosure_eq_sub_cone]
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_add, Set.mem_neg]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, y - x, by simpa [neg_sub] using hxy, add_sub_cancel x y⟩, ?_⟩
  rintro ⟨x, hx, q, hq, rfl⟩
  exact ⟨x, hx, by simpa [sub_add_cancel_left] using hq⟩

private lemma lowerClosure_add_subset {G_plus : Set G} {h0 : (0 : G) ∈ G_plus}
    {hadd : ∀ ⦃a b : G⦄, a ∈ G_plus → b ∈ G_plus → a + b ∈ G_plus} (U V : Set G) :
    (@lowerClosure G (conePreorder G_plus h0 hadd) U : Set G) +
        (@lowerClosure G (conePreorder G_plus h0 hadd) V : Set G) ⊆
      (@lowerClosure G (conePreorder G_plus h0 hadd) (U + V) : Set G) := by
  let _ : Preorder G := conePreorder G_plus h0 hadd
  rintro _ ⟨z₁, hz₁, z₂, hz₂, rfl⟩
  obtain ⟨u, hu, huz₁⟩ := mem_lowerClosure.mp hz₁
  obtain ⟨v, hv, hvz₂⟩ := mem_lowerClosure.mp hz₂
  refine mem_lowerClosure.mpr ⟨u + v, Set.add_mem_add hu hv, ?_⟩
  rw [conePreorder_le_iff, add_sub_add_comm]
  exact hadd huz₁ hvz₂

/-- When $G_+$ is closed in a topological abelian group $G$, the preorder induced by $G_+$ has
closed graph (`OrderClosedTopology`). -/
theorem orderClosedTopology_of_isClosed_cone [TopologicalSpace G] [IsTopologicalAddGroup G]
    {G_plus : Set G} (h0 : (0 : G) ∈ G_plus)
    (hadd : ∀ ⦃a b : G⦄, a ∈ G_plus → b ∈ G_plus → a + b ∈ G_plus) (hG_plus : IsClosed G_plus) :
    @OrderClosedTopology G _ (conePreorder G_plus h0 hadd) := by
  let _ : Preorder G := conePreorder G_plus h0 hadd
  refine ⟨?_⟩
  have heq : {p : G × G | p.1 ≤ p.2} = (fun p : G × G ↦ p.2 - p.1) ⁻¹' G_plus := rfl
  rw [heq]
  exact hG_plus.preimage (continuous_snd.sub continuous_fst)

end ConePreorder

section PreorderedGroupRemarks

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- **Remark 3.2** and **Remark 5.2**:
in a topological abelian group $G$ equipped with the preorder induced by a submonoid $G_+$, every
topological basis $\mathcal{U}$ of $G$ satisfies Assumption 3.1 (`HasBasisUpperLower`). -/
theorem hasBasisUpperLower_of_topologicalAddGroup [IsTopologicalAddGroup G]
    {G_plus : Set G} (h0 : (0 : G) ∈ G_plus)
    (hadd : ∀ ⦃a b : G⦄, a ∈ G_plus → b ∈ G_plus → a + b ∈ G_plus)
    {U : Set (Set G)} (hU : TopologicalSpace.IsTopologicalBasis U) :
    @HasBasisUpperLower G _ (conePreorder G_plus h0 hadd) U := by
  let _ : Preorder G := conePreorder G_plus h0 hadd
  refine ⟨hU, ?_, ?_⟩
  · intro x y hxy Ux hUx hx
    set d : G := y - x
    have hd : d ∈ G_plus := hxy
    have hV_open : IsOpen ((fun z : G ↦ z - d) ⁻¹' Ux) :=
      (hU.isOpen hUx).preimage (continuous_id.sub continuous_const)
    have hyV : y ∈ (fun z : G ↦ z - d) ⁻¹' Ux := by
      simpa [d, sub_sub_cancel] using hx
    obtain ⟨Uy, hUy, hyUy, hsub⟩ := hU.isOpen_iff.mp hV_open y hyV
    refine ⟨Uy, hUy, hyUy, fun z hz ↦ ?_⟩
    exact mem_upperClosure.mpr
      ⟨z - d, hsub hz, by simpa [conePreorder_le_iff, sub_sub_self] using hd⟩
  · intro x y hxy Uy hUy hy
    set d : G := y - x
    have hd : d ∈ G_plus := hxy
    have hW_open : IsOpen ((fun z : G ↦ z + d) ⁻¹' Uy) :=
      (hU.isOpen hUy).preimage (continuous_id.add continuous_const)
    have hxW : x ∈ (fun z : G ↦ z + d) ⁻¹' Uy := by
      simpa [d, add_sub_cancel] using hy
    obtain ⟨Ux, hUx, hxUx, hsub⟩ := hU.isOpen_iff.mp hW_open x hxW
    refine ⟨Ux, hUx, hxUx, fun z hz ↦ ?_⟩
    exact mem_lowerClosure.mpr
      ⟨z + d, hsub hz, by simpa [conePreorder_le_iff, add_sub_cancel_left] using hd⟩

/-- **Remark 3.2**: the basis of all open subsets of a
topological abelian group satisfies `HasBasisUpperLower` under `conePreorder`. -/
theorem hasBasisUpperLower_opens_of_topologicalAddGroup [IsTopologicalAddGroup G]
    {G_plus : Set G} (h0 : (0 : G) ∈ G_plus)
    (hadd : ∀ ⦃a b : G⦄, a ∈ G_plus → b ∈ G_plus → a + b ∈ G_plus) :
    @HasBasisUpperLower G _ (conePreorder G_plus h0 hadd) {W : Set G | IsOpen W} :=
  hasBasisUpperLower_of_topologicalAddGroup h0 hadd TopologicalSpace.isTopologicalBasis_opens

/-- **Remark 5.8 (`main.tex:847`)**: when $G_+ = \{0\}$, ordered normality
(`Order.IsNormallyOrderedSpace`) of $(G, \le)$ is equivalent to topological normality
(`NormalSpace G`). -/
theorem isNormallyOrderedSpace_trivialCone_iff_normalSpace
    {G_plus : Set G} (h0 : (0 : G) ∈ G_plus)
    (hadd : ∀ ⦃a b : G⦄, a ∈ G_plus → b ∈ G_plus → a + b ∈ G_plus)
    (htriv : G_plus = ({0} : Set G)) :
    @Order.IsNormallyOrderedSpace G (conePreorder G_plus h0 hadd) _ ↔ NormalSpace G := by
  let _ : Preorder G := conePreorder G_plus h0 hadd
  refine Order.isNormallyOrderedSpace_iff_normalSpace_of_le_iff_eq fun x y ↦ ?_
  simp [conePreorder_le_iff, htriv, sub_eq_zero, eq_comm]

/-- **Remark 5.8 (`main.tex:848`)**: every first-countable topological abelian group $G$ (equipped
with the preorder induced by an arbitrary submonoid $G_+$) is normally ordered
(`Order.IsNormallyOrderedSpace`), proved via the Birkhoff–Kakutani right-invariant pseudometric
without assuming $T_2$ separation or closedness of $G_+$. -/
theorem isNormallyOrderedSpace_of_firstCountableTopology
    [IsTopologicalAddGroup G] [FirstCountableTopology G]
    {G_plus : Set G} (h0 : (0 : G) ∈ G_plus)
    (hadd : ∀ ⦃a b : G⦄, a ∈ G_plus → b ∈ G_plus → a + b ∈ G_plus) :
    @Order.IsNormallyOrderedSpace G (conePreorder G_plus h0 hadd) _ := by
  classical
  let _ : Preorder G := conePreorder G_plus h0 hadd
  let m : PseudoMetricSpace G := TopologicalAddGroup.rightInvariantPseudoMetricSpace G
  have hm_top : m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace G› :=
    TopologicalAddGroup.rightInvariantPseudoMetricSpace_toTopologicalSpace G
  have hd_inv : ∀ x y g : G, @dist G m.toDist (x + g) (y + g) = @dist G m.toDist x y :=
    TopologicalAddGroup.isRightInvariantDist_rightInvariantPseudoMetricSpace G
  refine Order.isNormallyOrderedSpace_iff.mpr fun F₀ F₁ hF₀ hL₀ hF₁ hU₁ hd ↦ ?_
  have hex₀ : ∀ x ∈ F₀, ∃ rx : ℝ, 0 < rx ∧
      @Metric.ball G m x (2 * rx) ⊆ F₁ᶜ := by
    intro x hx
    have hx_compl : x ∈ F₁ᶜ := hd.notMem_of_mem_left hx
    have hF₁c_open : @IsOpen G m.toUniformSpace.toTopologicalSpace F₁ᶜ := by
      rw [hm_top]; exact hF₁.isOpen_compl
    rcases (@Metric.isOpen_iff G m F₁ᶜ).mp hF₁c_open x hx_compl with ⟨δ, hδ, hsub⟩
    refine ⟨δ / 2, half_pos hδ, ?_⟩
    simpa [two_mul, add_halves] using hsub
  have hex₁ : ∀ y ∈ F₁, ∃ sy : ℝ, 0 < sy ∧
      @Metric.ball G m y (2 * sy) ⊆ F₀ᶜ := by
    intro y hy
    have hy_compl : y ∈ F₀ᶜ := hd.notMem_of_mem_right hy
    have hF₀c_open : @IsOpen G m.toUniformSpace.toTopologicalSpace F₀ᶜ := by
      rw [hm_top]; exact hF₀.isOpen_compl
    rcases (@Metric.isOpen_iff G m F₀ᶜ).mp hF₀c_open y hy_compl with ⟨δ, hδ, hsub⟩
    refine ⟨δ / 2, half_pos hδ, ?_⟩
    simpa [two_mul, add_halves] using hsub
  choose rx hrx_pos hrx_sub using hex₀
  choose sy hsy_pos hsy_sub using hex₁
  let r : G → ℝ := fun x ↦ if hx : x ∈ F₀ then rx x hx else 1
  let s : G → ℝ := fun y ↦ if hy : y ∈ F₁ then sy y hy else 1
  let A : Set G := ⋃ x ∈ F₀, (lowerClosure (@Metric.ball G m x (r x)) : Set G)
  let B : Set G := ⋃ y ∈ F₁, (upperClosure (@Metric.ball G m y (s y)) : Set G)
  have hball_open : ∀ z δ, IsOpen (@Metric.ball G m z δ) := fun z δ ↦ by
    rw [← hm_top]; exact @Metric.isOpen_ball G m z δ
  have hA_open : IsOpen A := isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦ by
    rw [lowerClosure_eq_add_neg_cone]
    exact (hball_open x (r x)).add_right
  have hB_open : IsOpen B := isOpen_iUnion fun y ↦ isOpen_iUnion fun _ ↦ by
    rw [upperClosure_eq_add_cone]
    exact (hball_open y (s y)).add_right
  have hA_lo : IsLowerSet A :=
    isLowerSet_iUnion₂ fun x _ ↦ (lowerClosure (@Metric.ball G m x (r x))).lower
  have hB_up : IsUpperSet B :=
    isUpperSet_iUnion₂ fun y _ ↦ (upperClosure (@Metric.ball G m y (s y))).upper
  have hF₀A : F₀ ⊆ A := fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, subset_lowerClosure (by
    rw [@Metric.mem_ball G m, @dist_self G m]
    simpa [r, hx] using hrx_pos x hx)⟩
  have hF₁B : F₁ ⊆ B := fun y hy ↦ mem_iUnion₂.mpr ⟨y, hy, subset_upperClosure (by
    rw [@Metric.mem_ball G m, @dist_self G m]
    simpa [s, hy] using hsy_pos y hy)⟩
  refine ⟨A, B, hA_open, hA_lo, hB_open, hB_up, hF₀A, hF₁B, Set.disjoint_left.mpr ?_⟩
  intro z hzA hzB
  rcases mem_iUnion₂.mp hzA with ⟨x, hx, hzx⟩
  rcases mem_iUnion₂.mp hzB with ⟨y, hy, hzy⟩
  rcases mem_lowerClosure.mp hzx with ⟨u, hu, hzu⟩
  rcases mem_upperClosure.mp hzy with ⟨v, hv, hvz⟩
  set g : G := u - v
  have hg_mem : g ∈ G_plus := by
    have h1 : u - z ∈ G_plus := hzu
    have h2 : z - v ∈ G_plus := hvz
    simpa [g, sub_add_sub_cancel] using hadd h1 h2
  have hxg_F₀ : x - g ∈ F₀ := hL₀ (show x - g ≤ x by simpa [conePreorder_le_iff] using hg_mem) hx
  have hyg_F₁ : y + g ∈ F₁ := hU₁ (show y ≤ y + g by simpa [conePreorder_le_iff] using hg_mem) hy
  have hdist_xy : @dist G m.toDist (x - g) y < r x + s y := by
    have hdxv : @dist G m.toDist (x - g) v = @dist G m.toDist u x := by
      calc @dist G m.toDist (x - g) v
          = @dist G m.toDist ((x - g) + g) (v + g) := (hd_inv (x - g) v g).symm
        _ = @dist G m.toDist x u := by simp [g, add_comm]
        _ = @dist G m.toDist u x := @dist_comm G m x u
    have h1 : @dist G m.toDist (x - g) y ≤
        @dist G m.toDist (x - g) v + @dist G m.toDist v y :=
      @dist_triangle G m (x - g) v y
    have hu' : @dist G m.toDist u x < r x := (@Metric.mem_ball G m).mp hu
    have hv' : @dist G m.toDist v y < s y := (@Metric.mem_ball G m).mp hv
    linarith
  have hdist_yx : @dist G m.toDist (y + g) x < r x + s y := by
    have hdyx : @dist G m.toDist (y + g) x = @dist G m.toDist (x - g) y := by
      calc @dist G m.toDist (y + g) x
          = @dist G m.toDist x (y + g) := @dist_comm G m _ _
        _ = @dist G m.toDist ((x - g) + g) (y + g) := by simp
        _ = @dist G m.toDist (x - g) y := hd_inv (x - g) y g
    linarith
  rcases le_total (r x) (s y) with hrs | hsr
  · have hmem : x - g ∈ @Metric.ball G m y (2 * sy y hy) := by
      rw [@Metric.mem_ball G m]
      have hsy_eq : s y = sy y hy := by simp [s, hy]
      linarith
    exact hsy_sub y hy hmem hxg_F₀
  · have hmem : y + g ∈ @Metric.ball G m x (2 * rx x hx) := by
      rw [@Metric.mem_ball G m]
      have hrx_eq : r x = rx x hx := by simp [r, hx]
      linarith
    exact hrx_sub x hx hmem hyg_F₁

/-- **Remark 5.8 (`main.tex:848`)**: every metrizable topological abelian group $G$ is normally
ordered (`Order.IsNormallyOrderedSpace`) for any submonoid $G_+$. -/
theorem isNormallyOrderedSpace_of_metrizableSpace
    [IsTopologicalAddGroup G] [TopologicalSpace.MetrizableSpace G]
    {G_plus : Set G} (h0 : (0 : G) ∈ G_plus)
    (hadd : ∀ ⦃a b : G⦄, a ∈ G_plus → b ∈ G_plus → a + b ∈ G_plus) :
    @Order.IsNormallyOrderedSpace G (conePreorder G_plus h0 hadd) _ :=
  isNormallyOrderedSpace_of_firstCountableTopology h0 hadd

end PreorderedGroupRemarks

section TheoremA1

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

private lemma exists_open_symm_nhds_zero_add_subset {O : Set G} (hO : IsOpen O)
    (h0O : (0 : G) ∈ O) :
    ∃ U : Set G, IsOpen U ∧ (0 : G) ∈ U ∧ -U = U ∧ U + U ⊆ O := by
  have hprod : IsOpen ((fun p : G × G ↦ p.1 + p.2) ⁻¹' O) := hO.preimage continuous_add
  have h00 : ((0 : G), (0 : G)) ∈ (fun p : G × G ↦ p.1 + p.2) ⁻¹' O := by
    simpa using h0O
  obtain ⟨U₁, U₂, hU₁, hU₂, h0₁, h0₂, hsub⟩ := isOpen_prod_iff.mp hprod 0 0 h00
  let U : Set G := (U₁ ∩ -U₁) ∩ (U₂ ∩ -U₂)
  refine ⟨U, (hU₁.inter hU₁.neg).inter (hU₂.inter hU₂.neg),
    ⟨⟨h0₁, by simpa using h0₁⟩, ⟨h0₂, by simpa using h0₂⟩⟩, ?_, ?_⟩
  · ext z
    simp only [U, Set.mem_neg, Set.mem_inter_iff, neg_neg]
    tauto
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact hsub (Set.mk_mem_prod ha.1.1 hb.2.1)

private noncomputable def shrinkSymmNhds (O : Set G) : Set G :=
  @dite (Set G) (IsOpen O ∧ (0 : G) ∈ O) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_open_symm_nhds_zero_add_subset h.1 h.2))
    (fun _ ↦ ∅)

private lemma shrinkSymmNhds_spec {O : Set G} (hO : IsOpen O) (h0O : (0 : G) ∈ O) :
    IsOpen (shrinkSymmNhds O) ∧ (0 : G) ∈ shrinkSymmNhds O ∧
      -(shrinkSymmNhds O) = shrinkSymmNhds O ∧ shrinkSymmNhds O + shrinkSymmNhds O ⊆ O := by
  classical
  have h : IsOpen O ∧ (0 : G) ∈ O := ⟨hO, h0O⟩
  have hdef : shrinkSymmNhds O =
      Classical.choose (exists_open_symm_nhds_zero_add_subset h.1 h.2) := by
    simp only [shrinkSymmNhds]
    split_ifs
    rfl
  rw [hdef]
  exact Classical.choose_spec (exists_open_symm_nhds_zero_add_subset h.1 h.2)

private noncomputable def dyadicStepNhds (W : Set G) : ℕ → Set G
  | 0 => shrinkSymmNhds W
  | n + 1 => shrinkSymmNhds (dyadicStepNhds W n)

private lemma dyadicStepNhds_spec {W : Set G} (hW : IsOpen W) (h0W : (0 : G) ∈ W) :
    ∀ n : ℕ, IsOpen (dyadicStepNhds W n) ∧ (0 : G) ∈ dyadicStepNhds W n ∧
      -(dyadicStepNhds W n) = dyadicStepNhds W n := by
  intro n
  induction n with
  | zero =>
    obtain ⟨ho, h0, hsymm, _⟩ := shrinkSymmNhds_spec hW h0W
    exact ⟨ho, h0, hsymm⟩
  | succ n ih =>
    obtain ⟨ho, h0, hsymm, _⟩ := shrinkSymmNhds_spec ih.1 ih.2.1
    exact ⟨ho, h0, hsymm⟩

private lemma dyadicStepNhds_zero_add_subset {W : Set G} (hW : IsOpen W) (h0W : (0 : G) ∈ W) :
    dyadicStepNhds W 0 + dyadicStepNhds W 0 ⊆ W :=
  (shrinkSymmNhds_spec hW h0W).2.2.2

private lemma dyadicStepNhds_succ_add_subset {W : Set G} (hW : IsOpen W) (h0W : (0 : G) ∈ W)
    (n : ℕ) :
    dyadicStepNhds W (n + 1) + dyadicStepNhds W (n + 1) ⊆ dyadicStepNhds W n := by
  have ih := dyadicStepNhds_spec hW h0W n
  exact (shrinkSymmNhds_spec ih.1 ih.2.1).2.2.2

/-- Binary-subdivision open neighborhood family $V_{n, k}$ for $0 \le k \le 2^n$, with
$V_{n, 0} = \emptyset$, $V_{n, 2^n} = W$, $V_{n+1, 2k} = V_{n, k}$, and
$V_{n+1, 2m+1} = V_{n, m} + U_{n+1}$. -/
private noncomputable def dyadicBinNhds (W : Set G) : ℕ → ℕ → Set G
  | 0, k => if k = 0 then ∅ else W
  | n + 1, k =>
    if k = 0 then ∅
    else if 2 ^ (n + 1) ≤ k then W
    else if Even k then dyadicBinNhds W n (k / 2)
    else if k = 1 then dyadicStepNhds W (n + 1)
    else dyadicBinNhds W n (k / 2) + dyadicStepNhds W (n + 1)

private lemma dyadicBinNhds_zero (W : Set G) (n : ℕ) : dyadicBinNhds W n 0 = ∅ := by
  cases n <;> simp [dyadicBinNhds]

private lemma dyadicBinNhds_two_pow (W : Set G) (n : ℕ) : dyadicBinNhds W n (2 ^ n) = W := by
  cases n with
  | zero => simp [dyadicBinNhds]
  | succ n => simp [dyadicBinNhds]

private lemma dyadicBinNhds_one (W : Set G) (n : ℕ) :
    dyadicBinNhds W (n + 1) 1 = dyadicStepNhds W (n + 1) := by
  have hgt : ¬ 2 ^ (n + 1) ≤ 1 := by
    have : 2 ≤ 2 ^ (n + 1) := Nat.le_self_pow (Nat.succ_ne_zero n) 2
    omega
  have hodd : ¬ Even (1 : ℕ) := by decide
  simp [dyadicBinNhds, hgt, hodd]

private lemma dyadicBinNhds_succ_two_mul (W : Set G) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    dyadicBinNhds W (n + 1) (2 * k) = dyadicBinNhds W n k := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [dyadicBinNhds_zero]
  · by_cases htop : k = 2 ^ n
    · subst htop
      rw [← pow_succ', dyadicBinNhds_two_pow, dyadicBinNhds_two_pow]
    · have hklt : k < 2 ^ n := lt_of_le_of_ne hk htop
      have hne : 2 * k ≠ 0 := by omega
      have hnotle : ¬ 2 ^ (n + 1) ≤ 2 * k := by rw [pow_succ']; omega
      have hev : Even (2 * k) := even_two_mul k
      simp [dyadicBinNhds, hne, hnotle, hev, Nat.mul_div_cancel_left k (by decide : 0 < 2)]

private lemma dyadicBinNhds_shift_pow (W : Set G) (d : ℕ) :
    ∀ n k : ℕ, k ≤ 2 ^ n → dyadicBinNhds W (n + d) (2 ^ d * k) = dyadicBinNhds W n k := by
  induction d with
  | zero => intro n k _; simp
  | succ d ih =>
    intro n k hk
    have hmul : 2 ^ (d + 1) * k = 2 * (2 ^ d * k) := by rw [pow_succ']; ring
    have hle : 2 ^ d * k ≤ 2 ^ (n + d) := by
      rw [pow_add, mul_comm (2 ^ n)]
      exact Nat.mul_le_mul_left (2 ^ d) hk
    rw [← add_assoc, hmul, dyadicBinNhds_succ_two_mul W (n + d) (2 ^ d * k) hle, ih n k hk]

private lemma dyadicBinNhds_open_and_zero {W : Set G} (hW : IsOpen W) (h0W : (0 : G) ∈ W) :
    ∀ n k : ℕ, 1 ≤ k → k ≤ 2 ^ n →
      IsOpen (dyadicBinNhds W n k) ∧ (0 : G) ∈ dyadicBinNhds W n k := by
  intro n
  induction n with
  | zero =>
    intro k hk1 hk2
    have hk : k = 1 := by omega
    subst hk
    simpa [dyadicBinNhds] using ⟨hW, h0W⟩
  | succ n ih =>
    intro k hk1 hk2
    have hne : k ≠ 0 := by omega
    by_cases htop : k = 2 ^ (n + 1)
    · subst htop
      rw [dyadicBinNhds_two_pow]
      exact ⟨hW, h0W⟩
    · have hnotle : ¬ 2 ^ (n + 1) ≤ k := by omega
      by_cases hev : Even k
      · obtain ⟨m, rfl⟩ := hev
        have hm1 : 1 ≤ m := by omega
        have hm2 : m ≤ 2 ^ n := by rw [pow_succ'] at hk2; omega
        rw [← two_mul, dyadicBinNhds_succ_two_mul W n m hm2]
        exact ih m hm1 hm2
      · by_cases hk_one : k = 1
        · subst hk_one
          rw [dyadicBinNhds_one]
          obtain ⟨ho, h0, _⟩ := dyadicStepNhds_spec hW h0W (n + 1)
          exact ⟨ho, h0⟩
        · have hm1 : 1 ≤ k / 2 := by omega
          have hm2 : k / 2 ≤ 2 ^ n := by rw [pow_succ'] at hk2; omega
          simp only [dyadicBinNhds, hne, hnotle, hev, hk_one, ↓reduceIte]
          obtain ⟨ho1, h01⟩ := ih (k / 2) hm1 hm2
          obtain ⟨ho2, h02, _⟩ := dyadicStepNhds_spec hW h0W (n + 1)
          exact ⟨ho2.add_left, ⟨0, h01, 0, h02, add_zero 0⟩⟩

private lemma dyadicBinNhds_neg {W : Set G} (hW : IsOpen W) (h0W : (0 : G) ∈ W) :
    ∀ n k : ℕ, k < 2 ^ n → -(dyadicBinNhds W n k) = dyadicBinNhds W n k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [dyadicBinNhds_zero]
  | succ n ih =>
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [dyadicBinNhds_zero]
    · have hne : k ≠ 0 := by omega
      have hnotle : ¬ 2 ^ (n + 1) ≤ k := by omega
      by_cases hev : Even k
      · obtain ⟨m, rfl⟩ := hev
        have hmlt : m < 2 ^ n := by rw [pow_succ'] at hk; omega
        rw [← two_mul, dyadicBinNhds_succ_two_mul W n m hmlt.le]
        exact ih m hmlt
      · by_cases hk_one : k = 1
        · subst hk_one
          rw [dyadicBinNhds_one]
          exact (dyadicStepNhds_spec hW h0W (n + 1)).2.2
        · have hmlt : k / 2 < 2 ^ n := by rw [pow_succ'] at hk; omega
          simp only [dyadicBinNhds, hne, hnotle, hev, hk_one, ↓reduceIte]
          rw [neg_add, ih (k / 2) hmlt, (dyadicStepNhds_spec hW h0W (n + 1)).2.2]

private lemma dyadicBinNhds_step {W : Set G} (hW : IsOpen W) (h0W : (0 : G) ∈ W) :
    ∀ n k : ℕ, k < 2 ^ n →
      dyadicBinNhds W n k ⊆ dyadicBinNhds W n (k + 1) ∧
        (1 ≤ k → dyadicBinNhds W n k + dyadicStepNhds W n ⊆ dyadicBinNhds W n (k + 1)) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [dyadicBinNhds_zero]
  | succ n ih =>
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [dyadicBinNhds_zero]
    · have h0U : (0 : G) ∈ dyadicStepNhds W (n + 1) :=
        (dyadicStepNhds_spec hW h0W (n + 1)).2.1
      by_cases hev : Even k
      · obtain ⟨m, rfl⟩ := hev
        have hm1 : 1 ≤ m := by omega
        have hmne : m ≠ 0 := by omega
        have hmlt : m < 2 ^ n := by rw [pow_succ'] at hk; omega
        have h2m : dyadicBinNhds W (n + 1) (m + m) = dyadicBinNhds W n m := by
          rw [← two_mul, dyadicBinNhds_succ_two_mul W n m hmlt.le]
        have hnotle1 : ¬ 2 ^ (n + 1) ≤ m + m + 1 := by rw [pow_succ'] at hk; omega
        have hodd1 : ¬ Even (m + m + 1) := by
          rw [← two_mul]; exact Nat.not_even_two_mul_add_one m
        have hdiv : (m + m + 1) / 2 = m := by omega
        have h2m1 : dyadicBinNhds W (n + 1) (m + m + 1) =
            dyadicBinNhds W n m + dyadicStepNhds W (n + 1) := by
          simp [dyadicBinNhds, hnotle1, hodd1, hmne, hdiv]
        rw [h2m, h2m1]
        refine ⟨fun z hz ↦ ⟨z, hz, 0, h0U, add_zero z⟩, fun _ ↦ Subset.rfl⟩
      · have hodd : Odd k := Nat.not_even_iff_odd.mp hev
        obtain ⟨m, rfl⟩ := hodd
        have hmlt : m < 2 ^ n := by rw [pow_succ'] at hk; omega
        have hnext : dyadicBinNhds W (n + 1) (2 * m + 1 + 1) = dyadicBinNhds W n (m + 1) := by
          have heq : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
          rw [heq, dyadicBinNhds_succ_two_mul W n (m + 1) (Nat.succ_le_of_lt hmlt)]
        rw [hnext]
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simp only [mul_zero, zero_add, dyadicBinNhds_one]
          have hsub : dyadicStepNhds W (n + 1) + dyadicStepNhds W (n + 1) ⊆
              dyadicBinNhds W n 1 := by
            cases n with
            | zero =>
              have h0U0 : (0 : G) ∈ dyadicStepNhds W 0 :=
                (dyadicStepNhds_spec hW h0W 0).2.1
              have h10 : dyadicStepNhds W 1 + dyadicStepNhds W 1 ⊆ dyadicStepNhds W 0 :=
                dyadicStepNhds_succ_add_subset hW h0W 0
              have h0W' : dyadicStepNhds W 0 ⊆ W := fun z hz ↦
                dyadicStepNhds_zero_add_subset hW h0W ⟨z, hz, 0, h0U0, add_zero z⟩
              simpa [dyadicBinNhds] using h10.trans h0W'
            | succ n =>
              rw [dyadicBinNhds_one]
              exact dyadicStepNhds_succ_add_subset hW h0W (n + 1)
          refine ⟨fun z hz ↦ hsub ⟨z, hz, 0, h0U, add_zero z⟩, fun _ ↦ hsub⟩
        · have hmne : m ≠ 0 := by omega
          have hnotle : ¬ 2 ^ (n + 1) ≤ 2 * m + 1 := by omega
          have hodd' : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
          have hdiv : (2 * m + 1) / 2 = m := by omega
          have hcur : dyadicBinNhds W (n + 1) (2 * m + 1) =
              dyadicBinNhds W n m + dyadicStepNhds W (n + 1) := by
            simp [dyadicBinNhds, hnotle, hodd', hmne, hdiv]
          rw [hcur]
          have hstep_add : dyadicBinNhds W n m + dyadicStepNhds W (n + 1) +
              dyadicStepNhds W (n + 1) ⊆ dyadicBinNhds W n (m + 1) := by
            calc
              dyadicBinNhds W n m + dyadicStepNhds W (n + 1) + dyadicStepNhds W (n + 1)
                  = dyadicBinNhds W n m +
                      (dyadicStepNhds W (n + 1) + dyadicStepNhds W (n + 1)) := by
                    rw [add_assoc]
              _ ⊆ dyadicBinNhds W n m + dyadicStepNhds W n :=
                    Set.add_subset_add_left (dyadicStepNhds_succ_add_subset hW h0W n)
              _ ⊆ dyadicBinNhds W n (m + 1) := (ih m hmlt).2 hmpos
          refine ⟨fun z hz ↦ hstep_add ⟨z, hz, 0, h0U, add_zero z⟩, fun _ ↦ hstep_add⟩

private lemma dyadicBinNhds_mono_nat {W : Set G} (hW : IsOpen W) (h0W : (0 : G) ∈ W)
    (n : ℕ) {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ 2 ^ n) :
    dyadicBinNhds W n k₁ ⊆ dyadicBinNhds W n k₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk₁₂
  induction d with
  | zero => simp
  | succ d ih =>
    have hlt : k₁ + d < 2 ^ n := by omega
    exact Set.Subset.trans (ih (by omega) (by omega))
      (dyadicBinNhds_step hW h0W n (k₁ + d) hlt).1

private def isDyadicUnit (r : ℝ) : Prop :=
  ∃ n k : ℕ, k ≤ 2 ^ n ∧ r = (k : ℝ) / (2 : ℝ) ^ n

private noncomputable def dyadicVal (W : Set G) (r : ℝ) : Set G :=
  @dite (Set G) (isDyadicUnit r) (Classical.propDecidable _)
    (fun h ↦ dyadicBinNhds W (Classical.choose h) (Classical.choose (Classical.choose_spec h)))
    (fun _ ↦ ∅)

private lemma dyadicVal_eq_binNhds {W : Set G} {r : ℝ} {n k : ℕ} (hk : k ≤ 2 ^ n)
    (hr : r = (k : ℝ) / (2 : ℝ) ^ n) :
    dyadicVal W r = dyadicBinNhds W n k := by
  classical
  have h : isDyadicUnit r := ⟨n, k, hk, hr⟩
  have hdef : dyadicVal W r =
      dyadicBinNhds W (Classical.choose h) (Classical.choose (Classical.choose_spec h)) := by
    simp only [dyadicVal]
    split_ifs
    rfl
  rw [hdef]
  set n₀ := Classical.choose h
  set k₀ := Classical.choose (Classical.choose_spec h)
  obtain ⟨hk₀, hr₀⟩ := Classical.choose_spec (Classical.choose_spec h)
  have hpow0 : (0 : ℝ) < (2 : ℝ) ^ n₀ := by positivity
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hreal : (k₀ : ℝ) * (2 : ℝ) ^ n = (k : ℝ) * (2 : ℝ) ^ n₀ := by
    have hdiv : (k₀ : ℝ) / (2 : ℝ) ^ n₀ = (k : ℝ) / (2 : ℝ) ^ n := hr₀.symm.trans hr
    exact (div_eq_div_iff hpow0.ne' hpow.ne').mp hdiv
  have hnat : 2 ^ n * k₀ = 2 ^ n₀ * k := by
    have hnat' : k₀ * 2 ^ n = k * 2 ^ n₀ := by exact_mod_cast hreal
    linarith
  calc
    dyadicBinNhds W n₀ k₀ = dyadicBinNhds W (n₀ + n) (2 ^ n * k₀) :=
      (dyadicBinNhds_shift_pow W n n₀ k₀ hk₀).symm
    _ = dyadicBinNhds W (n + n₀) (2 ^ n₀ * k) := by rw [Nat.add_comm n₀ n, hnat]
    _ = dyadicBinNhds W n k := dyadicBinNhds_shift_pow W n₀ n k hk

private lemma dyadicVal_one (W : Set G) : dyadicVal W 1 = W := by
  rw [dyadicVal_eq_binNhds (n := 0) (k := 1) le_rfl (by norm_num)]
  simp [dyadicBinNhds]

private lemma dyadicVal_neg {W : Set G} (hW : IsOpen W) (h0W : (0 : G) ∈ W)
    {r : ℝ} (hr : isDyadicUnit r) (hr1 : r < 1) :
    -(dyadicVal W r) = dyadicVal W r := by
  obtain ⟨n, k, hk, rfl⟩ := hr
  have hklt : k < 2 ^ n := by
    by_contra hge
    have hkeq : k = 2 ^ n := by omega
    subst hkeq
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [Nat.cast_pow, Nat.cast_ofNat, div_self hpow.ne'] at hr1
    exact lt_irrefl 1 hr1
  rw [dyadicVal_eq_binNhds hk rfl]
  exact dyadicBinNhds_neg hW h0W n k hklt

private lemma dyadicVal_mono {W : Set G} (hW : IsOpen W) (h0W : (0 : G) ∈ W)
    {r s : ℝ} (hr : isDyadicUnit r) (hs : isDyadicUnit s) (hrs : r ≤ s) :
    dyadicVal W r ⊆ dyadicVal W s := by
  obtain ⟨n₁, k₁, hk₁, rfl⟩ := hr
  obtain ⟨n₂, k₂, hk₂, rfl⟩ := hs
  have hp1 : (0 : ℝ) < (2 : ℝ) ^ n₁ := by positivity
  have hp2 : (0 : ℝ) < (2 : ℝ) ^ n₂ := by positivity
  have hreal : (k₁ : ℝ) * (2 : ℝ) ^ n₂ ≤ (k₂ : ℝ) * (2 : ℝ) ^ n₁ :=
    (div_le_div_iff₀ hp1 hp2).mp hrs
  have hnat : 2 ^ n₂ * k₁ ≤ 2 ^ n₁ * k₂ := by
    have hnat' : k₁ * 2 ^ n₂ ≤ k₂ * 2 ^ n₁ := by exact_mod_cast hreal
    linarith
  have hk₂' : 2 ^ n₁ * k₂ ≤ 2 ^ (n₁ + n₂) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left (2 ^ n₁) hk₂
  rw [dyadicVal_eq_binNhds hk₁ rfl, dyadicVal_eq_binNhds hk₂ rfl,
    ← dyadicBinNhds_shift_pow W n₂ n₁ k₁ hk₁, ← dyadicBinNhds_shift_pow W n₁ n₂ k₂ hk₂,
    Nat.add_comm n₁ n₂]
  exact dyadicBinNhds_mono_nat hW h0W (n₂ + n₁) hnat (by rwa [Nat.add_comm])

private lemma dyadicVal_add_step {W : Set G} (hW : IsOpen W) (h0W : (0 : G) ∈ W)
    {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 2 ^ n) :
    dyadicVal W ((k : ℝ) / (2 : ℝ) ^ n) + dyadicVal W ((1 : ℝ) / (2 : ℝ) ^ n) ⊆
      dyadicVal W (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
  have h1le : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [dyadicVal_eq_binNhds hk2.le rfl,
    dyadicVal_eq_binNhds (n := n) (k := 1) h1le (by norm_num),
    dyadicVal_eq_binNhds (Nat.succ_le_of_lt hk2) rfl]
  rcases n with _ | n
  · omega
  · rw [dyadicBinNhds_one]
    exact (dyadicBinNhds_step hW h0W (n + 1) k hk2).2 hk1

private lemma exists_nat_two_div_two_pow_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 2 ≤ n ∧ (2 : ℝ) / (2 : ℝ) ^ n < δ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  refine ⟨m + 2, by omega, ?_⟩
  have hm_pos : (0 : ℝ) < (m + 2 : ℕ) := by positivity
  have hpow_ge : ((m + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := m + 2)).le
  have hlt1 : 2 / ((m + 2 : ℕ) : ℝ) < δ := by
    rw [div_lt_iff₀ hm_pos]
    have h1 : 2 < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
    have h2 : (m : ℝ) * δ ≤ ((m + 2 : ℕ) : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right m 2) hδ.le
    linarith
  exact (div_le_div_of_nonneg_left (by norm_num) hm_pos hpow_ge).trans_lt hlt1

private lemma exists_monotone_continuous_sep_closedUpper_zero
    {G_plus : Set G} (h0 : (0 : G) ∈ G_plus)
    (hadd : ∀ ⦃a b : G⦄, a ∈ G_plus → b ∈ G_plus → a + b ∈ G_plus)
    {A : Set G} (hA : @IsClosedUpper G _ (conePreorder G_plus h0 hadd) A) (h0A : (0 : G) ∉ A) :
    ∃ f : G → ℝ, Continuous f ∧ @Monotone G ℝ (conePreorder G_plus h0 hadd) _ f ∧
      (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) ∧ f 0 = 0 ∧ ∀ z ∈ A, f z = 1 := by
  let _ : Preorder G := conePreorder G_plus h0 hadd
  set W : Set G := Aᶜ
  have hW : IsOpen W := (isClosedUpper_iff.mp hA).1.isOpen_compl
  have h0W : (0 : G) ∈ W := h0A
  have hW_lower : IsLowerSet W := (isClosedUpper_iff.mp hA).2.compl
  let dyadicSet : Set ℝ := {r : ℝ | isDyadicUnit r}
  let dyadicBelow : G → Set ℝ := fun z ↦
    {r : ℝ | r ∈ dyadicSet ∧ z ∈ (lowerClosure (dyadicVal W r) : Set G)}
  let f : G → ℝ := fun z ↦ sInf (insert (1 : ℝ) (dyadicBelow z))
  have hS_bdd : ∀ z : G, BddBelow (insert (1 : ℝ) (dyadicBelow z)) := by
    intro z
    refine ⟨0, ?_⟩
    rintro r (rfl | ⟨⟨n, k, _, rfl⟩, _⟩)
    · exact zero_le_one
    · positivity
  have hf_mem_Icc : ∀ z : G, f z ∈ Set.Icc (0 : ℝ) 1 := by
    intro z
    refine ⟨le_csInf (Set.insert_nonempty 1 _) ?_, csInf_le (hS_bdd z) (Set.mem_insert 1 _)⟩
    rintro r (rfl | ⟨⟨n, k, _, rfl⟩, _⟩)
    · exact zero_le_one
    · positivity
  have hf_le_of_mem : ∀ {z : G} {r : ℝ}, isDyadicUnit r →
      z ∈ (lowerClosure (dyadicVal W r) : Set G) → f z ≤ r := fun hr hz ↦
    csInf_le (hS_bdd _) (Set.mem_insert_of_mem 1 ⟨hr, hz⟩)
  have hf_lt_iff : ∀ {z : G} {t : ℝ}, t ≤ 1 →
      (f z < t ↔ ∃ r : ℝ, isDyadicUnit r ∧ z ∈ (lowerClosure (dyadicVal W r) : Set G) ∧ r < t) := by
    intro z t ht1
    refine ⟨fun hlt ↦ ?_, fun ⟨r, hr, hz, hrt⟩ ↦ (hf_le_of_mem hr hz).trans_lt hrt⟩
    obtain ⟨r, hrS, hrt⟩ := (csInf_lt_iff (hS_bdd z) (Set.insert_nonempty 1 _)).mp hlt
    rcases Set.mem_insert_iff.mp hrS with rfl | ⟨hr, hz⟩
    · linarith
    · exact ⟨r, hr, hz, hrt⟩
  have hf0 : f 0 = 0 := by
    refine le_antisymm ?_ (hf_mem_Icc 0).1
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, _, hn⟩ := exists_nat_two_div_two_pow_lt hε
    have hr : isDyadicUnit ((1 : ℝ) / (2 : ℝ) ^ n) :=
      ⟨n, 1, Nat.one_le_two_pow, by norm_num⟩
    have h0V : (0 : G) ∈ dyadicVal W ((1 : ℝ) / (2 : ℝ) ^ n) := by
      rw [dyadicVal_eq_binNhds (n := n) (k := 1) Nat.one_le_two_pow (by norm_num)]
      exact (dyadicBinNhds_open_and_zero hW h0W n 1 le_rfl Nat.one_le_two_pow).2
    have hle : f 0 ≤ (1 : ℝ) / (2 : ℝ) ^ n := hf_le_of_mem hr (subset_lowerClosure h0V)
    have h12 : (1 : ℝ) / (2 : ℝ) ^ n ≤ (2 : ℝ) / (2 : ℝ) ^ n := by gcongr; norm_num
    linarith
  have hfA : ∀ z ∈ A, f z = 1 := by
    intro z hzA
    refine le_antisymm (hf_mem_Icc z).2 ?_
    refine le_csInf (Set.insert_nonempty 1 _) ?_
    rintro r (rfl | ⟨hr, hz_low⟩)
    · exact le_rfl
    · exfalso
      have hVW : dyadicVal W r ⊆ W := by
        have hsub1 : dyadicVal W r ⊆ dyadicVal W 1 := by
          obtain ⟨n, k, hk, rfl⟩ := hr
          have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have hr1 : (k : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
            rw [div_le_one hpow]
            exact_mod_cast hk
          exact dyadicVal_mono hW h0W ⟨n, k, hk, rfl⟩ ⟨0, 1, le_rfl, by norm_num⟩ hr1
        rwa [dyadicVal_one W] at hsub1
      have hzW : z ∈ W := lowerClosure_min hVW hW_lower hz_low
      exact hzW hzA
  have hf_mono : Monotone f := by
    intro z₁ z₂ hz₁₂
    refine le_csInf (Set.insert_nonempty 1 _) ?_
    rintro r (rfl | ⟨hr, hz₂⟩)
    · exact (hf_mem_Icc z₁).2
    · exact hf_le_of_mem hr ((LowerSet.lower (lowerClosure (dyadicVal W r))) hz₁₂ hz₂)
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro y
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hnbhd_open : ∀ n : ℕ, IsOpen ((fun z : G ↦ z - y) ⁻¹'
        dyadicVal W ((1 : ℝ) / (2 : ℝ) ^ n)) := by
      intro n
      rw [dyadicVal_eq_binNhds (n := n) (k := 1) Nat.one_le_two_pow (by norm_num)]
      exact (dyadicBinNhds_open_and_zero hW h0W n 1 le_rfl Nat.one_le_two_pow).1.preimage
        (continuous_id.sub continuous_const)
    have hnbhd_mem : ∀ n : ℕ, y ∈ (fun z : G ↦ z - y) ⁻¹'
        dyadicVal W ((1 : ℝ) / (2 : ℝ) ^ n) := by
      intro n
      simp only [Set.mem_preimage, sub_self]
      rw [dyadicVal_eq_binNhds (n := n) (k := 1) Nat.one_le_two_pow (by norm_num)]
      exact (dyadicBinNhds_open_and_zero hW h0W n 1 le_rfl Nat.one_le_two_pow).2
    have hshift_fwd : ∀ (n : ℕ) {z : G},
        z ∈ (fun w : G ↦ w - y) ⁻¹' dyadicVal W ((1 : ℝ) / (2 : ℝ) ^ n) →
        z - y ∈ dyadicVal W ((1 : ℝ) / (2 : ℝ) ^ n) := fun _ _ hz ↦ hz
    have hshift_bwd : ∀ {n : ℕ}, 1 ≤ n → ∀ {z : G},
        z ∈ (fun w : G ↦ w - y) ⁻¹' dyadicVal W ((1 : ℝ) / (2 : ℝ) ^ n) →
        y - z ∈ dyadicVal W ((1 : ℝ) / (2 : ℝ) ^ n) := by
      intro n hn z hz
      have h1lt : (1 : ℝ) / (2 : ℝ) ^ n < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast Nat.one_lt_two_pow (by omega)
      have hneg := dyadicVal_neg hW h0W ⟨n, 1, Nat.one_le_two_pow, by norm_num⟩ h1lt
      have hmem : -(z - y) ∈ -(dyadicVal W ((1 : ℝ) / (2 : ℝ) ^ n)) :=
        Set.neg_mem_neg.mpr hz
      rwa [neg_sub, hneg] at hmem
    have hstep_low : ∀ {n k : ℕ} {a b : G}, 1 ≤ k → k < 2 ^ n →
        a ∈ (lowerClosure (dyadicVal W ((k : ℝ) / (2 : ℝ) ^ n)) : Set G) →
        b - a ∈ dyadicVal W ((1 : ℝ) / (2 : ℝ) ^ n) →
        b ∈ (lowerClosure (dyadicVal W (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) : Set G) := by
      intro n k a b hk1 hk2 ha hba
      have hsum_mem : a + (b - a) ∈
          (lowerClosure (dyadicVal W ((k : ℝ) / (2 : ℝ) ^ n)) : Set G) +
            (lowerClosure (dyadicVal W ((1 : ℝ) / (2 : ℝ) ^ n)) : Set G) :=
        Set.add_mem_add ha (subset_lowerClosure hba)
      rw [add_sub_cancel] at hsum_mem
      exact lowerClosure_mono (dyadicVal_add_step hW h0W hk1 hk2)
        (lowerClosure_add_subset _ _ hsum_mem)
    rcases lt_or_eq_of_le (hf_mem_Icc y).2 with hy_lt1 | hy_eq1
    · rcases lt_or_eq_of_le (hf_mem_Icc y).1 with hy_gt0 | hy_eq0
      · -- Case 0 < f y < 1
        have hmin_pos : 0 < min ε (min (1 - f y) (f y)) :=
          lt_min hε (lt_min (sub_pos.mpr hy_lt1) hy_gt0)
        obtain ⟨n, hn2, hn_lt⟩ := exists_nat_two_div_two_pow_lt hmin_pos
        have hN_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have h2pow_ge : 4 ≤ 2 ^ n := calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn2
        refine Filter.eventually_of_mem
          (IsOpen.mem_nhds (hnbhd_open n) (hnbhd_mem n)) fun z hz ↦ ?_
        have hex_i : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ^ n ∧
            y ∈ (lowerClosure (dyadicVal W ((i : ℝ) / (2 : ℝ) ^ n)) : Set G) := by
          obtain ⟨r, hr, hyr, hr1⟩ := (hf_lt_iff le_rfl).mp hy_lt1
          refine ⟨2 ^ n, by omega, le_rfl, ?_⟩
          have h1 : ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n = 1 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, div_self hN_pos.ne']
          rw [h1]
          exact lowerClosure_mono (dyadicVal_mono hW h0W hr ⟨0, 1, le_rfl, by norm_num⟩ hr1.le) hyr
        classical
        let k : ℕ := Nat.find hex_i
        obtain ⟨hk1, hk2, hyk⟩ := Nat.find_spec hex_i
        have hfy_le : f y ≤ (k : ℝ) / (2 : ℝ) ^ n :=
          hf_le_of_mem ⟨n, k, hk2, rfl⟩ hyk
        have hfy_ge : ((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ f y := by
          refine le_csInf (Set.insert_nonempty 1 _) ?_
          rintro r (rfl | ⟨hr, hyr⟩)
          · exact div_le_one_of_le₀ (by exact_mod_cast (show k - 1 ≤ 2 ^ n by omega)) hN_pos.le
          · by_contra hlt
            push Not at hlt
            have hkm1_pos : 1 ≤ k - 1 := by
              by_contra h0k
              have hk1' : k = 1 := by omega
              rw [hk1'] at hlt
              simp at hlt
              obtain ⟨m, j, _, rfl⟩ := hr
              linarith [show (0 : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ m by positivity]
            have hykm1 : y ∈ (lowerClosure (dyadicVal W (((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) :
                Set G) :=
              lowerClosure_mono
                (dyadicVal_mono hW h0W hr ⟨n, k - 1, by omega, rfl⟩ hlt.le) hyr
            exact Nat.find_min hex_i (by omega) ⟨hkm1_pos, by omega, hykm1⟩
        have hlt_1fy : (2 : ℝ) / (2 : ℝ) ^ n < 1 - f y :=
          hn_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have hlt_fy : (2 : ℝ) / (2 : ℝ) ^ n < f y :=
          hn_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hlt_eps : (2 : ℝ) / (2 : ℝ) ^ n < ε := hn_lt.trans_le (min_le_left _ _)
        have hk_lt_top : k < 2 ^ n := by
          have h1 : (2 : ℝ) / (2 : ℝ) ^ n < 1 - ((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by linarith
          rw [div_lt_iff₀ hN_pos, sub_mul, one_mul,
            div_mul_cancel₀ _ hN_pos.ne'] at h1
          have hnat1 : 2 + (k - 1) < 2 ^ n := by
            exact_mod_cast (by linarith : (2 : ℝ) + ((k - 1 : ℕ) : ℝ) < (2 : ℝ) ^ n)
          omega
        have hk_gt2 : 2 < k := by
          have h1 : (2 : ℝ) / (2 : ℝ) ^ n < (k : ℝ) / (2 : ℝ) ^ n := by linarith
          have hnat1 : 2 < k := by exact_mod_cast (div_lt_div_iff_of_pos_right hN_pos).mp h1
          exact hnat1
        have hfz_le : f z ≤ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n :=
          hf_le_of_mem ⟨n, k + 1, Nat.succ_le_of_lt hk_lt_top, rfl⟩
            (hstep_low hk1 hk_lt_top hyk (hshift_fwd n hz))
        have hfz_ge : ((k - 2 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ f z := by
          by_contra hlt_z
          push Not at hlt_z
          have hle1 : ((k - 2 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 :=
            div_le_one_of_le₀ (by exact_mod_cast (show k - 2 ≤ 2 ^ n by omega)) hN_pos.le
          obtain ⟨r, hr, hzr, hr_lt⟩ := (hf_lt_iff hle1).mp hlt_z
          have hz_km2 : z ∈ (lowerClosure (dyadicVal W (((k - 2 : ℕ) : ℝ) / (2 : ℝ) ^ n)) :
              Set G) :=
            lowerClosure_mono
              (dyadicVal_mono hW h0W hr ⟨n, k - 2, by omega, rfl⟩ hr_lt.le) hzr
          have hy_km1 : y ∈ (lowerClosure (dyadicVal W (((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) :
              Set G) := by
            have heq : k - 2 + 1 = k - 1 := by omega
            simpa [heq] using hstep_low (by omega) (by omega) hz_km2 (hshift_bwd (by omega) hz)
          exact Nat.find_min hex_i (by omega) ⟨by omega, by omega, hy_km1⟩
        have hdiff_le : |f y - f z| ≤ (2 : ℝ) / (2 : ℝ) ^ n := by
          have hk_sub1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            simpa using Nat.cast_sub (by omega : 1 ≤ k)
          have hk_sub2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
            simpa using Nat.cast_sub (by omega : 2 ≤ k)
          have hk_add1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_add_one k
          rw [hk_sub1] at hfy_ge
          rw [hk_sub2] at hfz_ge
          rw [hk_add1] at hfz_le
          rw [abs_le]
          constructor
          · have h1 : f y - f z ≥ ((k : ℝ) - 1 - ((k : ℝ) + 1)) / (2 : ℝ) ^ n := by
              rw [sub_div]
              linarith
            linarith [show ((k : ℝ) - 1 - ((k : ℝ) + 1)) / (2 : ℝ) ^ n =
              -((2 : ℝ) / (2 : ℝ) ^ n) by ring]
          · have h1 : f y - f z ≤ ((k : ℝ) - ((k : ℝ) - 2)) / (2 : ℝ) ^ n := by
              rw [sub_div]
              linarith
            linarith [show ((k : ℝ) - ((k : ℝ) - 2)) / (2 : ℝ) ^ n =
              (2 : ℝ) / (2 : ℝ) ^ n by ring]
        rw [Real.dist_eq, abs_sub_comm]
        exact hdiff_le.trans_lt hlt_eps
      · -- Case f y = 0
        obtain ⟨n, hn2, hn_lt⟩ := exists_nat_two_div_two_pow_lt hε
        have hN_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have h2pow_ge : 4 ≤ 2 ^ n := calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn2
        refine Filter.eventually_of_mem
          (IsOpen.mem_nhds (hnbhd_open n) (hnbhd_mem n)) fun z hz ↦ ?_
        have h1_lt_1 : (1 : ℝ) / (2 : ℝ) ^ n ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ 2 ^ n by omega)) hN_pos.le
        have h0_lt_1n : f y < (1 : ℝ) / (2 : ℝ) ^ n := by
          rw [← hy_eq0]
          positivity
        obtain ⟨r, hr, hyr, hr_lt⟩ := (hf_lt_iff h1_lt_1).mp h0_lt_1n
        have hy_1n : y ∈ (lowerClosure (dyadicVal W ((1 : ℝ) / (2 : ℝ) ^ n)) : Set G) :=
          lowerClosure_mono
            (dyadicVal_mono hW h0W hr ⟨n, 1, by omega, by norm_num⟩ hr_lt.le) hyr
        have hz_2n : z ∈ (lowerClosure (dyadicVal W ((2 : ℝ) / (2 : ℝ) ^ n)) : Set G) := by
          have h := hstep_low le_rfl (by omega) (by simpa using hy_1n) (hshift_fwd n hz)
          simpa using h
        have hfz_le : f z ≤ (2 : ℝ) / (2 : ℝ) ^ n :=
          hf_le_of_mem ⟨n, 2, by omega, by norm_num⟩ hz_2n
        rw [Real.dist_eq, ← hy_eq0, sub_zero, abs_of_nonneg (hf_mem_Icc z).1]
        exact hfz_le.trans_lt hn_lt
    · -- Case f y = 1
      obtain ⟨n, hn2, hn_lt⟩ := exists_nat_two_div_two_pow_lt hε
      have hN_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h2pow_ge : 4 ≤ 2 ^ n := calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn2
      refine Filter.eventually_of_mem
        (IsOpen.mem_nhds (hnbhd_open n) (hnbhd_mem n)) fun z hz ↦ ?_
      have hfz_ge : ((2 ^ n - 2 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ f z := by
        by_contra hlt_z
        push Not at hlt_z
        have hle1 : ((2 ^ n - 2 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast (show 2 ^ n - 2 ≤ 2 ^ n by omega)) hN_pos.le
        obtain ⟨r, hr, hzr, hr_lt⟩ := (hf_lt_iff hle1).mp hlt_z
        have hz_m2 : z ∈ (lowerClosure (dyadicVal W (((2 ^ n - 2 : ℕ) : ℝ) / (2 : ℝ) ^ n)) :
            Set G) :=
          lowerClosure_mono
            (dyadicVal_mono hW h0W hr ⟨n, 2 ^ n - 2, by omega, rfl⟩ hr_lt.le) hzr
        have hy_m1 : y ∈ (lowerClosure (dyadicVal W (((2 ^ n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) :
            Set G) := by
          have heq : 2 ^ n - 2 + 1 = 2 ^ n - 1 := by omega
          simpa [heq] using hstep_low (by omega) (by omega) hz_m2 (hshift_bwd (by omega) hz)
        have hfy_le : f y ≤ ((2 ^ n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n :=
          hf_le_of_mem ⟨n, 2 ^ n - 1, by omega, rfl⟩ hy_m1
        have hlt1 : ((2 ^ n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n < 1 := by
          rw [div_lt_one hN_pos]
          exact_mod_cast (show 2 ^ n - 1 < 2 ^ n by omega)
        linarith
      have hsub : ((2 ^ n - 2 : ℕ) : ℝ) = (2 : ℝ) ^ n - 2 := by
        have hcast : ((2 ^ n - 2 : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) - (2 : ℕ) :=
          Nat.cast_sub (by omega)
        simpa using hcast
      rw [hsub] at hfz_ge
      rw [Real.dist_eq, abs_sub_comm, hy_eq1, abs_of_nonneg (sub_nonneg.mpr (hf_mem_Icc z).2)]
      have h1 : 1 - f z ≤ (2 : ℝ) / (2 : ℝ) ^ n := by
        have h2 : (((2 : ℝ) ^ n - 2) / (2 : ℝ) ^ n) = 1 - (2 : ℝ) / (2 : ℝ) ^ n := by
          rw [sub_div, div_self hN_pos.ne']
        linarith
      exact h1.trans_lt hn_lt
  exact ⟨f, hf_cont, hf_mono, hf_mem_Icc, hf0, hfA⟩

/-- **Theorem A.1 (`\label{thm:separation}`, first part)**: in a topological abelian group $G$
equipped with the preorder induced by a submonoid $G_+$, every closed upper set $A$ and point
$x \notin A$ are separated by a continuous monotone function $f : G \to [0, 1]$ with $f(x) = 0$
and $f = 1$ on $A$. -/
theorem exists_monotone_continuous_sep_closedUpper
    {G_plus : Set G} (h0 : (0 : G) ∈ G_plus)
    (hadd : ∀ ⦃a b : G⦄, a ∈ G_plus → b ∈ G_plus → a + b ∈ G_plus)
    {A : Set G} (hA : @IsClosedUpper G _ (conePreorder G_plus h0 hadd) A) {x : G} (hx : x ∉ A) :
    ∃ f : G → ℝ, Continuous f ∧ @Monotone G ℝ (conePreorder G_plus h0 hadd) _ f ∧
      (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) ∧ f x = 0 ∧ ∀ z ∈ A, f z = 1 := by
  let _ : Preorder G := conePreorder G_plus h0 hadd
  let A₀ : Set G := (fun w : G ↦ x + w) ⁻¹' A
  have hA₀ : IsClosedUpper A₀ := by
    rw [isClosedUpper_iff]
    refine ⟨(isClosedUpper_iff.mp hA).1.preimage (continuous_const.add continuous_id),
      fun w₁ w₂ hw h₁ ↦ ?_⟩
    exact (isClosedUpper_iff.mp hA).2 (conePreorder_add_le_add_left x hw) h₁
  have h0A₀ : (0 : G) ∉ A₀ := by simpa [A₀] using hx
  obtain ⟨f₀, hf₀_cont, hf₀_mono, hf₀_Icc, hf₀_0, hf₀_A⟩ :=
    exists_monotone_continuous_sep_closedUpper_zero h0 hadd hA₀ h0A₀
  refine ⟨fun z ↦ f₀ (z - x), hf₀_cont.comp (continuous_id.sub continuous_const),
    fun z₁ z₂ hz ↦ hf₀_mono ((conePreorder_sub_le_sub_iff).mpr hz),
    fun z ↦ hf₀_Icc (z - x), by simpa using hf₀_0, fun z hz ↦ ?_⟩
  exact hf₀_A (z - x) (by simpa [A₀, add_sub_cancel] using hz)

/-- **Theorem A.1 (`\label{thm:separation}`, second part)**: in a topological abelian group $G$
equipped with the preorder induced by a submonoid $G_+$, every closed lower set $A$ and point
$x \notin A$ are separated by a continuous monotone function $f : G \to [0, 1]$ with $f = 0$ on
$A$ and $f(x) = 1$. -/
theorem exists_monotone_continuous_sep_closedLower
    {G_plus : Set G} (h0 : (0 : G) ∈ G_plus)
    (hadd : ∀ ⦃a b : G⦄, a ∈ G_plus → b ∈ G_plus → a + b ∈ G_plus)
    {A : Set G} (hA : @IsClosedLower G _ (conePreorder G_plus h0 hadd) A) {x : G} (hx : x ∉ A) :
    ∃ f : G → ℝ, Continuous f ∧ @Monotone G ℝ (conePreorder G_plus h0 hadd) _ f ∧
      (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ z ∈ A, f z = 0) ∧ f x = 1 := by
  let _ : Preorder G := conePreorder G_plus h0 hadd
  let A_neg : Set G := (fun z : G ↦ -z) ⁻¹' A
  have hA_neg : IsClosedUpper A_neg := by
    rw [isClosedUpper_iff]
    refine ⟨(isClosedLower_iff.mp hA).1.preimage continuous_neg, fun w₁ w₂ hw h₁ ↦ ?_⟩
    exact (isClosedLower_iff.mp hA).2 ((conePreorder_neg_le_neg_iff).mpr hw) h₁
  have hx_neg : -x ∉ A_neg := by simpa [A_neg] using hx
  obtain ⟨g, hg_cont, hg_mono, hg_Icc, hg_x, hg_A⟩ :=
    exists_monotone_continuous_sep_closedUpper h0 hadd hA_neg hx_neg
  refine ⟨fun z ↦ 1 - g (-z), continuous_const.sub (hg_cont.comp continuous_neg),
    fun z₁ z₂ hz ↦ sub_le_sub_left (hg_mono ((conePreorder_neg_le_neg_iff).mpr hz)) 1,
    fun z ↦ ⟨sub_nonneg.mpr (hg_Icc (-z)).2, sub_le_self 1 (hg_Icc (-z)).1⟩,
    fun z hz ↦ ?_, ?_⟩
  · have hgz : g (-z) = 1 := hg_A (-z) (by simpa [A_neg] using hz)
    linarith
  · linarith [hg_x]

/-- **Theorem A.1**: every topological abelian group $G$ equipped with
the preorder induced by a submonoid $G_+$ satisfies Assumption 5.1 (`HasMonotoneSeparation`). -/
theorem hasMonotoneSeparation_of_topologicalAddGroup
    {G_plus : Set G} (h0 : (0 : G) ∈ G_plus)
    (hadd : ∀ ⦃a b : G⦄, a ∈ G_plus → b ∈ G_plus → a + b ∈ G_plus) :
    @HasMonotoneSeparation G _ (conePreorder G_plus h0 hadd) := by
  let _ : Preorder G := conePreorder G_plus h0 hadd
  exact {
    sep_closedUpper := fun _ hA _ hx ↦ exists_monotone_continuous_sep_closedUpper h0 hadd hA hx
    sep_closedLower := fun _ hA _ hx ↦ exists_monotone_continuous_sep_closedLower h0 hadd hA hx
  }

/-- **Remark 5.8 (`main.tex:848`)**: every Lindelöf
topological abelian group $G$ is normally ordered (`Order.IsNormallyOrderedSpace`) for any
submonoid $G_+$, proved via Theorem A.1 separation and countable intertwining without assuming
$T_2$ separation or closedness of $G_+$. -/
theorem isNormallyOrderedSpace_of_lindelofSpace
    [LindelofSpace G] {G_plus : Set G} (h0 : (0 : G) ∈ G_plus)
    (hadd : ∀ ⦃a b : G⦄, a ∈ G_plus → b ∈ G_plus → a + b ∈ G_plus) :
    @Order.IsNormallyOrderedSpace G (conePreorder G_plus h0 hadd) _ := by
  classical
  let _ : Preorder G := conePreorder G_plus h0 hadd
  refine Order.isNormallyOrderedSpace_iff.mpr fun F₀ F₁ hF₀ hL₀ hF₁ hU₁ hd ↦ ?_
  by_cases hF₀e : F₀ = ∅
  · subst hF₀e
    exact ⟨∅, Set.univ, isOpen_empty, isLowerSet_empty, isOpen_univ, isUpperSet_univ,
      Subset.rfl, subset_univ _, Set.disjoint_left.mpr fun _ h ↦ False.elim h⟩
  by_cases hF₁e : F₁ = ∅
  · subst hF₁e
    exact ⟨Set.univ, ∅, isOpen_univ, isLowerSet_univ, isOpen_empty, isUpperSet_empty,
      subset_univ _, Subset.rfl, Set.disjoint_right.mpr fun _ h ↦ False.elim h⟩
  have hF₀ne : F₀.Nonempty := Set.nonempty_iff_ne_empty.mpr hF₀e
  have hF₁ne : F₁.Nonempty := Set.nonempty_iff_ne_empty.mpr hF₁e
  have hex₀ : ∀ x ∈ F₀, ∃ f : G → ℝ, Continuous f ∧ Monotone f ∧
      f x = 0 ∧ ∀ z ∈ F₁, f z = 1 := fun x hx ↦ by
    obtain ⟨f, hc, hm, _, hx0, hF₁1⟩ := exists_monotone_continuous_sep_closedUpper h0 hadd
      (isClosedUpper_iff.mpr ⟨hF₁, hU₁⟩) (hd.notMem_of_mem_left hx)
    exact ⟨f, hc, hm, hx0, hF₁1⟩
  have hex₁ : ∀ y ∈ F₁, ∃ g : G → ℝ, Continuous g ∧ Monotone g ∧
      (∀ z ∈ F₀, g z = 0) ∧ g y = 1 := fun y hy ↦ by
    obtain ⟨g, hc, hm, _, hF₀0, hy1⟩ := exists_monotone_continuous_sep_closedLower h0 hadd
      (isClosedLower_iff.mpr ⟨hF₀, hL₀⟩) (hd.notMem_of_mem_right hy)
    exact ⟨g, hc, hm, hF₀0, hy1⟩
  choose f₀ hf₀c hf₀m hf₀x hf₀1 using hex₀
  choose g₁ hg₁c hg₁m hg₁0 hg₁y using hex₁
  let U_pt : G → Set G := fun x ↦
    if hx : x ∈ F₀ then {z : G | f₀ x hx z < (1 / 2 : ℝ)} else ∅
  let C_pt : G → Set G := fun x ↦
    if hx : x ∈ F₀ then {z : G | f₀ x hx z ≤ (1 / 2 : ℝ)} else ∅
  let V_pt : G → Set G := fun y ↦
    if hy : y ∈ F₁ then {z : G | (1 / 2 : ℝ) < g₁ y hy z} else ∅
  let D_pt : G → Set G := fun y ↦
    if hy : y ∈ F₁ then {z : G | (1 / 2 : ℝ) ≤ g₁ y hy z} else ∅
  have hU_open : ∀ x : G, IsOpen (U_pt x) := fun x ↦ by
    by_cases hx : x ∈ F₀
    · simpa only [U_pt, hx, ↓reduceDIte] using isOpen_lt (hf₀c x hx) continuous_const
    · simp only [U_pt, hx, ↓reduceDIte, isOpen_empty]
  have hV_open : ∀ y : G, IsOpen (V_pt y) := fun y ↦ by
    by_cases hy : y ∈ F₁
    · simpa only [V_pt, hy, ↓reduceDIte] using isOpen_lt continuous_const (hg₁c y hy)
    · simp only [V_pt, hy, ↓reduceDIte, isOpen_empty]
  have hF₀_cov : F₀ ⊆ ⋃ x : G, U_pt x := fun x hx ↦ mem_iUnion.mpr ⟨x, by
    simp only [U_pt, hx, ↓reduceDIte, mem_ofPred_eq, hf₀x x hx]; norm_num⟩
  have hF₁_cov : F₁ ⊆ ⋃ y : G, V_pt y := fun y hy ↦ mem_iUnion.mpr ⟨y, by
    simp only [V_pt, hy, ↓reduceDIte, mem_ofPred_eq, hg₁y y hy]; norm_num⟩
  obtain ⟨r₀, hr₀_cnt, hr₀_cov⟩ := hF₀.isLindelof.elim_countable_subcover U_pt hU_open hF₀_cov
  obtain ⟨r₁, hr₁_cnt, hr₁_cov⟩ := hF₁.isLindelof.elim_countable_subcover V_pt hV_open hF₁_cov
  have hr₀_ne : r₀.Nonempty := by
    obtain ⟨x, hx⟩ := hF₀ne
    rcases mem_iUnion₂.mp (hr₀_cov hx) with ⟨z, hzr, _⟩
    exact ⟨z, hzr⟩
  have hr₁_ne : r₁.Nonempty := by
    obtain ⟨y, hy⟩ := hF₁ne
    rcases mem_iUnion₂.mp (hr₁_cov hy) with ⟨z, hzr, _⟩
    exact ⟨z, hzr⟩
  obtain ⟨e₀, he₀_surj⟩ := hr₀_cnt.exists_surjective hr₀_ne
  obtain ⟨e₁, he₁_surj⟩ := hr₁_cnt.exists_surjective hr₁_ne
  let u : ℕ → Set G := fun n ↦ U_pt (e₀ n).1
  let c : ℕ → Set G := fun n ↦ C_pt (e₀ n).1
  let v : ℕ → Set G := fun n ↦ V_pt (e₁ n).1
  let d : ℕ → Set G := fun n ↦ D_pt (e₁ n).1
  have hu_open : ∀ n, IsOpen (u n) := fun n ↦ hU_open (e₀ n).1
  have hv_open : ∀ n, IsOpen (v n) := fun n ↦ hV_open (e₁ n).1
  have hu_lo : ∀ n, IsLowerSet (u n) := fun n ↦ by
    dsimp only [u, U_pt]
    split_ifs with hx
    · exact fun a b hab ha ↦ lt_of_le_of_lt (hf₀m _ hx hab) ha
    · exact isLowerSet_empty
  have hv_up : ∀ n, IsUpperSet (v n) := fun n ↦ by
    dsimp only [v, V_pt]
    split_ifs with hy
    · exact fun a b hab ha ↦ lt_of_lt_of_le ha (hg₁m _ hy hab)
    · exact isUpperSet_empty
  have hc_closed : ∀ n, IsClosed (c n) := fun n ↦ by
    dsimp only [c, C_pt]
    split_ifs with hx
    · exact isClosed_le (hf₀c _ hx) continuous_const
    · exact isClosed_empty
  have hd_closed : ∀ n, IsClosed (d n) := fun n ↦ by
    dsimp only [d, D_pt]
    split_ifs with hy
    · exact isClosed_le continuous_const (hg₁c _ hy)
    · exact isClosed_empty
  have hc_lo : ∀ n, IsLowerSet (c n) := fun n ↦ by
    dsimp only [c, C_pt]
    split_ifs with hx
    · exact fun a b hab ha ↦ (hf₀m _ hx hab).trans ha
    · exact isLowerSet_empty
  have hd_up : ∀ n, IsUpperSet (d n) := fun n ↦ by
    dsimp only [d, D_pt]
    split_ifs with hy
    · exact fun a b hab ha ↦ ha.trans (hg₁m _ hy hab)
    · exact isUpperSet_empty
  have huc : ∀ n, u n ⊆ c n := fun n z hz ↦ by
    dsimp only [u, c, U_pt, C_pt] at hz ⊢
    split_ifs at hz ⊢
    · exact le_of_lt (show f₀ _ _ z < 1 / 2 from hz)
    · exact hz
  have hvd : ∀ n, v n ⊆ d n := fun n z hz ↦ by
    dsimp only [v, d, V_pt, D_pt] at hz ⊢
    split_ifs at hz ⊢
    · exact le_of_lt (show 1 / 2 < g₁ _ _ z from hz)
    · exact hz
  have hc_disj : ∀ n, Disjoint (c n) F₁ := fun n ↦ Set.disjoint_left.mpr fun z hzc hzF ↦ by
    dsimp only [c, C_pt] at hzc
    split_ifs at hzc with hx
    · have hz1 := hf₀1 _ hx z hzF
      have hzc' : f₀ (e₀ n).1 hx z ≤ 1 / 2 := hzc
      linarith
    · exact hzc
  have hd_disj : ∀ n, Disjoint (d n) F₀ := fun n ↦ Set.disjoint_left.mpr fun z hzd hzF ↦ by
    dsimp only [d, D_pt] at hzd
    split_ifs at hzd with hy
    · have hz0 := hg₁0 _ hy z hzF
      have hzd' : 1 / 2 ≤ g₁ (e₁ n).1 hy z := hzd
      linarith
    · exact hzd
  let A : Set G := ⋃ n : ℕ, u n \ ⋃ k ∈ Finset.range (n + 1), d k
  let B : Set G := ⋃ n : ℕ, v n \ ⋃ k ∈ Finset.range (n + 1), c k
  have hA_open : IsOpen A := isOpen_iUnion fun n ↦
    (hu_open n).sdiff (isClosed_biUnion_finset fun k _ ↦ hd_closed k)
  have hB_open : IsOpen B := isOpen_iUnion fun n ↦
    (hv_open n).sdiff (isClosed_biUnion_finset fun k _ ↦ hc_closed k)
  have hA_lo : IsLowerSet A := isLowerSet_iUnion fun n ↦
    (hu_lo n).inter (isUpperSet_iUnion₂ fun k _ ↦ hd_up k).compl
  have hB_up : IsUpperSet B := isUpperSet_iUnion fun n ↦
    (hv_up n).inter (isLowerSet_iUnion₂ fun k _ ↦ hc_lo k).compl
  have hF₀A : F₀ ⊆ A := fun x hx ↦ by
    rcases mem_iUnion₂.mp (hr₀_cov hx) with ⟨w, hwr, hxw⟩
    rcases he₀_surj ⟨w, hwr⟩ with ⟨n, hn⟩
    refine mem_iUnion.mpr ⟨n, ?_, ?_⟩
    · simpa [u, hn] using hxw
    · intro hxd
      rcases mem_iUnion₂.mp hxd with ⟨k, _, hxk⟩
      exact (hd_disj k).notMem_of_mem_left hxk hx
  have hF₁B : F₁ ⊆ B := fun y hy ↦ by
    rcases mem_iUnion₂.mp (hr₁_cov hy) with ⟨w, hwr, hyw⟩
    rcases he₁_surj ⟨w, hwr⟩ with ⟨n, hn⟩
    refine mem_iUnion.mpr ⟨n, ?_, ?_⟩
    · simpa [v, hn] using hyw
    · intro hyd
      rcases mem_iUnion₂.mp hyd with ⟨k, _, hyk⟩
      exact (hc_disj k).notMem_of_mem_left hyk hy
  refine ⟨A, B, hA_open, hA_lo, hB_open, hB_up, hF₀A, hF₁B, Set.disjoint_left.mpr ?_⟩
  intro z hzA hzB
  rcases mem_iUnion.mp hzA with ⟨n, hzn, hznd⟩
  rcases mem_iUnion.mp hzB with ⟨m, hzm, hzmc⟩
  rcases le_total n m with hnm | hmn
  · exact hzmc (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hnm), huc n hzn⟩)
  · exact hznd (mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hmn), hvd m hzm⟩)

end TheoremA1

section LemmaA2

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

/-- **Lemma A.2**: if $G_+$ is closed in a topological abelian group $G$
and $K \subseteq G$ is compact, then the upper closure ${\uparrow}K = K + G_+$ is closed. -/
theorem isClosed_upperClosure_of_isCompact
    {G_plus : Set G} (h0 : (0 : G) ∈ G_plus)
    (hadd : ∀ ⦃a b : G⦄, a ∈ G_plus → b ∈ G_plus → a + b ∈ G_plus)
    (hG_plus : IsClosed G_plus) {K : Set G} (hK : IsCompact K) :
    IsClosed (@upperClosure G (conePreorder G_plus h0 hadd) K : Set G) := by
  rw [upperClosure_eq_add_cone]
  exact hG_plus.add_left_of_isCompact hK

/-- **Lemma A.2 (dual form)**: if $G_+$ is closed in a topological abelian group $G$ and
$K \subseteq G$ is compact, then the lower closure ${\downarrow}K = K + (-G_+)$ is closed. -/
theorem isClosed_lowerClosure_of_isCompact
    {G_plus : Set G} (h0 : (0 : G) ∈ G_plus)
    (hadd : ∀ ⦃a b : G⦄, a ∈ G_plus → b ∈ G_plus → a + b ∈ G_plus)
    (hG_plus : IsClosed G_plus) {K : Set G} (hK : IsCompact K) :
    IsClosed (@lowerClosure G (conePreorder G_plus h0 hadd) K : Set G) := by
  rw [lowerClosure_eq_add_neg_cone]
  exact hG_plus.neg.add_left_of_isCompact hK

end LemmaA2

end Papers.arxiv_2103_15102
