module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryan Chen, Robert Connelly, Anthony Nixon,
   Louis Theran, "Universal rigidity on the line, point order", arXiv:2104.01892,
   https://arxiv.org/abs/2104.01892. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2104_01892.Basic
public import Papers.arxiv_2104_01892.Projections
public import Papers.arxiv_2104_01892.NonRigidity
public import Papers.arxiv_2104_01892.Rigid

/-!
# Universal Rigidity on the Line, Point Order

`sorry`-free Lean 4 formalization of Bryan Chen, Robert Connelly, Anthony Nixon, and Louis Theran,
*Universal rigidity on the line, point order* (`arXiv:2104.01892v1`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

This paper proves that universal rigidity and super-stability of generic $1$-dimensional
bar-joint frameworks are **not** determined solely by the vertex ordering along the line (answering
Question 2.5 of Jordán and Nguyen in the negative):

1. **Main negative answer for the triangular prism (`jordan_nguyen_negative_prism`)**:
   There exist two $\mathbb{Q}$-generic real-line configurations `p₁, p₂ : Fin 6 → ℝ¹` of the
   triangular prism `triangularPrism` ($T = K_3 \square K_2$) with the exact same line ordering
   (`SameLineOrder p₁ p₂` and `HasAlternatingPrismOrder`), such that `(triangularPrism, p₁)` is
   super-stable and universally rigid, whereas `(triangularPrism, p₂)` fails global rigidity in
   $\mathbb{R}^2$ and universal rigidity.
2. **Main negative answer for the infinite chain family (`jordan_nguyen_negative_chain`)**:
   For every $k \in \mathbb{N}$, there exist two $\mathbb{Q}$-generic real-line configurations
   `p₁, p₂ : Fin (6 + k) → ℝ¹` of the $(6 + k)$-vertex chain graph `prismChainGraph k` ($G_k$)
   with the exact same line ordering (`SameLineOrder p₁ p₂` and `HasChainOrder`), such that
   `(prismChainGraph k, p₁)` is super-stable and universally rigid, whereas `(prismChainGraph k,
   p₂)` fails global rigidity in $\mathbb{R}^2$ and universal rigidity.
3. **Projections, super-stability, and affine invariance (`Projections.lean`)**:
   - Super-stability implies universal rigidity (`thm_super_stable`), maximal-rank stress affine
     rigidity (`lemma_affine_stress`), and Connelly's convex-polygon theorem
     (`thm_connelly_convex_polygon`).
   - Orthogonal projections preserve global rigidity (`thm_global_projection`), universal rigidity
     (`cor_universal_projection`), local rigidity, and (for affinely spanning configurations)
     infinitesimal rigidity (`remark3_local_infinitesimal_projections`), plus singular/non-singular
     affine invariance of universal rigidity (`remark4_affine_invariance`) and the
     projection-stress test (`remark6_projection_stress_test`).
   - Explicit separating examples for Remarks 1–3: the $4$-cycle trapezoid
     (`remark1_proj_universallyRigid_lift_not_globallyRigid`), the 8-vertex Y-Snelson framework in
     $\mathbb{R}^3$ projecting to a universally rigid but non-super-stable framework in
     $\mathbb{R}^2$ (`remark2_ySnelson_universallyRigid_not_superStable`), and the vertical $K_2$
     sharpness witness (`remark3_sharpness_verticalK2`).
4. **Line configurations and cycles (`Basic.lean`)**:
   Stretched $n$-cycles ($n \ge 3$) are super-stable and universally rigid
   (`isUniversallyRigid_stretchedCycle`), whereas alternating $4$-cycles are continuously flexible
   in $\mathbb{R}^2$ (`not_isLocallyRigid_cycleGraph_four_planar_of_altOrder`).

## Source correspondence

* Section 1 (``): `Papers/arxiv_2104_01892/Basic.lean`, plus
  `jordan_nguyen_negative_prism` and `jordan_nguyen_negative_chain`.
* Sections 2–3 (`` and orthogonal projections / Remarks 1–6):
  `Papers/arxiv_2104_01892/Projections.lean`.
* Section 4 (``): `Papers/arxiv_2104_01892/NonRigidity.lean` (flexible example and
  chain extension) and `Papers/arxiv_2104_01892/Rigid.lean` (universally rigid / super-stable
  example via Desargues lift and chain extension).

## Formalization Notes

None.
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace

namespace Papers.arxiv_2104_01892

open EuclideanGeometry

/-- **Negative answer to Jordán--Nguyen Question 2.5 for the triangular prism**: there exist two
$\mathbb{Q}$-generic real-line configurations `p₁, p₂ : Fin 6 → ℝ¹` of `triangularPrism` with the
exact same vertex ordering on the line (`SameLineOrder p₁ p₂` and `HasAlternatingPrismOrder`), such
that `(triangularPrism, p₁)` is super-stable and universally rigid, whereas `(triangularPrism, p₂)`
is not globally rigid in $\mathbb{R}^2$ and not universally rigid. -/
theorem jordan_nguyen_negative_prism :
    ∃ p₁ p₂ : Fin 6 → EuclideanSpace ℝ (Fin 1),
      IsGenericConfig p₁ ∧
      IsGenericConfig p₂ ∧
      HasAlternatingPrismOrder p₁ ∧
      HasAlternatingPrismOrder p₂ ∧
      SameLineOrder p₁ p₂ ∧
      IsSuperStable triangularPrism p₁ ∧
      IsUniversallyRigid triangularPrism p₁ ∧
      ¬ IsGloballyRigidIn (EuclideanSpace ℝ (Fin 2)) triangularPrism p₂ ∧
      ¬ IsUniversallyRigid triangularPrism p₂ := by
  obtain ⟨p₁, hp₁_gen, hp₁_ord, _, hp₁_ss, hp₁_ur⟩ := exists_isGenericConfig_isSuperStable_prism
  obtain ⟨p₂, hp₂_gen, hp₂_ord, _, hp₂_nglob, hp₂_nur⟩ :=
    exists_isGenericConfig_not_isUniversallyRigid_prism
  exact ⟨p₁, p₂, hp₁_gen, hp₂_gen, hp₁_ord, hp₂_ord, hp₁_ord.sameLineOrder hp₂_ord, hp₁_ss,
    hp₁_ur, hp₂_nglob, hp₂_nur⟩

/-- **Negative answer to Jordán--Nguyen Question 2.5 for an infinite family of graphs**: for every
$k \in \mathbb{N}$, there exist two $\mathbb{Q}$-generic real-line configurations
`p₁, p₂ : Fin (6 + k) → ℝ¹` of the $(6 + k)$-vertex chain graph `prismChainGraph k` with the exact
same vertex ordering on the line (`SameLineOrder p₁ p₂` and `HasChainOrder`), such that
`(prismChainGraph k, p₁)` is super-stable and universally rigid, whereas `(prismChainGraph k, p₂)`
is not globally rigid in $\mathbb{R}^2$ and not universally rigid. -/
theorem jordan_nguyen_negative_chain (k : ℕ) :
    ∃ p₁ p₂ : Fin (6 + k) → EuclideanSpace ℝ (Fin 1),
      IsGenericConfig p₁ ∧
      IsGenericConfig p₂ ∧
      HasChainOrder p₁ ∧
      HasChainOrder p₂ ∧
      SameLineOrder p₁ p₂ ∧
      IsSuperStable (prismChainGraph k) p₁ ∧
      IsUniversallyRigid (prismChainGraph k) p₁ ∧
      ¬ IsGloballyRigidIn (EuclideanSpace ℝ (Fin 2)) (prismChainGraph k) p₂ ∧
      ¬ IsUniversallyRigid (prismChainGraph k) p₂ := by
  obtain ⟨p₁, hp₁_gen, hp₁_ord, hp₁_ss, hp₁_ur⟩ :=
    exists_isGenericConfig_isSuperStable_prismChainGraph k
  obtain ⟨p₂, hp₂_gen, hp₂_ord, hp₂_nglob, hp₂_nur⟩ :=
    exists_isGenericConfig_not_isUniversallyRigid_prismChainGraph k
  exact ⟨p₁, p₂, hp₁_gen, hp₂_gen, hp₁_ord, hp₂_ord, hp₁_ord.sameLineOrder hp₂_ord, hp₁_ss,
    hp₁_ur, hp₂_nglob, hp₂_nur⟩

end Papers.arxiv_2104_01892
