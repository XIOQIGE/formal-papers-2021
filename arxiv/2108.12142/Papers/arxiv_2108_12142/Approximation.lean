module

public import Papers.arxiv_2108_12142.Model

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gehui Xu, Guanpu Chen, Hongsheng Qi,
   Yiguang Hong, "Efficient algorithm for approximating Nash equilibrium of distributed
   aggregative games", arXiv:2108.12142, https://arxiv.org/abs/2108.12142. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Inscribed-Polyhedron Approximation and $\varepsilon$-Nash Equilibria

Formalizes Section 3 and Appendix A of `arXiv:2108.12142` in
`namespace Papers.arxiv_2108_12142` under standard Lean axioms:

1. **Polyhedral strategy sets and inscribed polytopes**:
   `polyhedronStrategySet`, convexity/closedness on player and product spaces, and
   nonemptiness/compactness/convexity/inclusion bridges for `Convex.IsInscribedPolytope`.
2. **Approximate aggregative game**:
   existence and uniqueness of Nash equilibria `existsUnique_approxGame_ne` on nonempty compact
   convex strategy subsets (with specializations to inscribed polytopes and polyhedral sets).
3. **Normal-vector stability (`\label{l1}`, Appendix A `\label{a11}`)**:
   degenerate vertex-insertion counterexample `counterexample_lemma_l1_degenerate` on the planar
   unit disk, plus repaired non-degenerate normal discrepancy bound
   `norm_unitNormal_sub_le_of_hausdorffDist_le` and convergence
   `tendsto_unitNormal_of_hausdorffDist_tendsto` under positive facet inradius `0 < c`.
4. **Inscribed polytope Hausdorff approximation**:
   quantitative Bronshtein–Ivanov / Dudley rate `exists_inscribedPolytope_hausdorffDist_rate` for
   `2 ≤ n`, exact two-point endpoint segment `exists_inscribedPolytope_finOne_hausdorffDist_zero`
   for `n = 1`, and sequential Hausdorff convergence
   `exists_inscribedPolytope_tendsto_hausdorffDist` for all `1 ≤ n`.
5. **Product Hausdorff stability and $\varepsilon$-Nash approximation**:
   product Hausdorff bound `hausdorffDist_piLpStrategySet_le`, unconditional quantitative
   equilibrium deviation `norm_aggUniqueNE_sub_le_of_hausdorffDist` and $\varepsilon$-Nash bound
   `approxGameNE_isAggEpsNashEquilibrium_of_hausdorffDist`, asymptotic convergence
   `tendsto_approxGameNE_of_inscribedPolytopes`, and inscribed-polytope $\varepsilon$-Nash
   existence `exists_inscribedPolytope_isAggEpsNashEquilibrium`.

## Main declarations

- `polyhedronStrategySet`, `polyhedronStrategySet_def`, `polyhedronStrategySet_apply`,
  `mem_polyhedronStrategySet_iff`, `polyhedronStrategySet_eq_tauCeti_polyhedron`,
  `isConvexPolyhedron_polyhedronStrategySet`, `convex_polyhedronStrategySet`,
  `isClosed_polyhedronStrategySet`, `convex_piLp_polyhedronStrategySet`,
  `isClosed_piLp_polyhedronStrategySet`, `isInscribedPolytope_nonempty`,
  `isInscribedPolytope_isCompact`, `isInscribedPolytope_convex`, `isInscribedPolytope_subset`.
- `isAggNashEquilibrium_approxGame_iff_eq_aggUniqueNE`, `existsUnique_approxGame_ne`,
  `existsUnique_approxGame_ne_of_isInscribedPolytope`,
  `existsUnique_approxGame_ne_of_polyhedronStrategySet`.
- `degenerateNormalB1`, `degenerateOffsetb1`, `degenerateTriangle`, `degenerateNormalB2`,
  `degenerateOffsetb2`, `degenerateQuad`, `counterexample_lemma_l1_degenerate`,
  `norm_unitNormal_sub_le_of_hausdorffDist_le`, `tendsto_unitNormal_of_hausdorffDist_tendsto`.
- `exists_inscribedPolytope_hausdorffDist_rate`,
  `exists_inscribedPolytope_finOne_hausdorffDist_zero`,
  `exists_inscribedPolytope_tendsto_hausdorffDist`.
- `hausdorffDist_piLpStrategySet_le`, `norm_aggUniqueNE_sub_le_of_hausdorffDist`,
  `aggPayoff_regret_le_of_isAggGameAssumption`,
  `approxGameNE_isAggEpsNashEquilibrium_of_hausdorffDist`,
  `approxGameNE_isAggEpsNashEquilibrium_of_hausdorffDist_le`,
  `tendsto_approxGameNE_of_inscribedPolytopes`,
  `exists_inscribedPolytope_isAggEpsNashEquilibrium`.

## Source correspondence

Anchored to `eps_NE.tex` (`arXiv:2108.12142`):
- `\label{bbb}`: `polyhedronStrategySet` and its convexity/closedness API.
- `\label{e9}`: `existsUnique_approxGame_ne`, `existsUnique_approxGame_ne_of_isInscribedPolytope`,
  `existsUnique_approxGame_ne_of_polyhedronStrategySet`.
- `\label{l1}`, `\label{a11}`: `counterexample_lemma_l1_degenerate`,
  `norm_unitNormal_sub_le_of_hausdorffDist_le`, `tendsto_unitNormal_of_hausdorffDist_tendsto`.
- `\label{l2}`: `exists_inscribedPolytope_hausdorffDist_rate`,
  `exists_inscribedPolytope_finOne_hausdorffDist_zero`,
  `exists_inscribedPolytope_tendsto_hausdorffDist`.
- `\label{t1}`: `hausdorffDist_piLpStrategySet_le`, `norm_aggUniqueNE_sub_le_of_hausdorffDist`,
  `aggPayoff_regret_le_of_isAggGameAssumption`,
  `approxGameNE_isAggEpsNashEquilibrium_of_hausdorffDist`,
  `approxGameNE_isAggEpsNashEquilibrium_of_hausdorffDist_le`,
  `tendsto_approxGameNE_of_inscribedPolytopes`,
  `exists_inscribedPolytope_isAggEpsNashEquilibrium`.

## Formalization Notes

- Statement discrepancy in `\label{l1}` / Appendix `\label{a11}` (`arXiv:2108.12142`, Section 3
  and Appendix A): inserting a boundary vertex `w₀` whose Hausdorff distance `η` to `D₁` vanishes
  simultaneously with `‖w₀ - k₀‖` (distance to the relative boundary of the supporting facet `M₀`)
  does not force the new outward unit normals of `D₂` to converge to rows of `B¹`, as witnessed on
  the planar unit disk by `counterexample_lemma_l1_degenerate`. Under a uniform positive facet
  inradius `0 < c` around the orthogonal projection `v₀` of `w₀` onto `M₀` together with inward
  extension `v₀ - δ • n₁ ∈ D₂`, the normal discrepancy bound and limit hold cleanly
  (`norm_unitNormal_sub_le_of_hausdorffDist_le`, `tendsto_unitNormal_of_hausdorffDist_tendsto`).
- Proof discrepancy in `\label{t1}` (`arXiv:2108.12142`, Section 3): the paper's proof relies on
  `\label{l1}` via one-by-one vertex insertion. Here Theorem `\label{t1}` is proved
  unconditionally without `\label{l1}`, via quantitative Hausdorff stability of strongly monotone
  variational inequalities.
-/

public section

namespace Papers.arxiv_2108_12142

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

/-! ### 1. Polyhedral Strategy Sets and Inscribed Polytopes -/

section PolyhedraAndInscribed

variable {N n : ℕ}

/-- Family of player polyhedral strategy sets $\mathcal{D}_i = \{x_i : B^i x_i \le b^i\}$. -/
def polyhedronStrategySet {p : Fin N → ℕ}
    (B : ∀ i : Fin N, Fin (p i) → EuclideanSpace ℝ (Fin n))
    (b : ∀ i : Fin N, Fin (p i) → ℝ) : Fin N → Set (EuclideanSpace ℝ (Fin n)) :=
  fun i ↦ {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin (p i), inner ℝ (B i j) x ≤ b i j}

/-- Definitional unfolding of `polyhedronStrategySet`. -/
theorem polyhedronStrategySet_def {p : Fin N → ℕ}
    (B : ∀ i : Fin N, Fin (p i) → EuclideanSpace ℝ (Fin n))
    (b : ∀ i : Fin N, Fin (p i) → ℝ) :
    polyhedronStrategySet B b =
      fun i ↦ {x : EuclideanSpace ℝ (Fin n) |
        ∀ j : Fin (p i), inner ℝ (B i j) x ≤ b i j} := by rfl

/-- Coordinate evaluation of `polyhedronStrategySet`. -/
@[simp, grind =] theorem polyhedronStrategySet_apply {p : Fin N → ℕ}
    (B : ∀ i : Fin N, Fin (p i) → EuclideanSpace ℝ (Fin n))
    (b : ∀ i : Fin N, Fin (p i) → ℝ) (i : Fin N) :
    polyhedronStrategySet B b i =
      {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin (p i), inner ℝ (B i j) x ≤ b i j} := by rfl

/-- Membership characterization for `polyhedronStrategySet`. -/
@[grind =] theorem mem_polyhedronStrategySet_iff {p : Fin N → ℕ}
    {B : ∀ i : Fin N, Fin (p i) → EuclideanSpace ℝ (Fin n)}
    {b : ∀ i : Fin N, Fin (p i) → ℝ} {i : Fin N} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polyhedronStrategySet B b i ↔ ∀ j : Fin (p i), inner ℝ (B i j) x ≤ b i j := by
  exact Iff.rfl

/-- Each player's polyhedral strategy set coincides with `TauCeti.polyhedron`. -/
theorem polyhedronStrategySet_eq_tauCeti_polyhedron {p : Fin N → ℕ}
    (B : ∀ i : Fin N, Fin (p i) → EuclideanSpace ℝ (Fin n))
    (b : ∀ i : Fin N, Fin (p i) → ℝ) (i : Fin N) :
    polyhedronStrategySet B b i =
      TauCeti.polyhedron
        (fun j ↦ -(innerSL ℝ (B i j) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)) (-b i) := by
  exact GameTheory.innerPolyhedron_eq_tauCeti_polyhedron (B i) (b i)

/-- Each player's polyhedral strategy set is a canonical `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_polyhedronStrategySet {p : Fin N → ℕ}
    (B : ∀ i : Fin N, Fin (p i) → EuclideanSpace ℝ (Fin n))
    (b : ∀ i : Fin N, Fin (p i) → ℝ) (i : Fin N) :
    TauCeti.IsConvexPolyhedron (polyhedronStrategySet B b i) := by
  exact GameTheory.isConvexPolyhedron_innerPolyhedron (B i) (b i)

/-- Each player's polyhedral strategy set is convex over `ℝ`. -/
theorem convex_polyhedronStrategySet {p : Fin N → ℕ}
    (B : ∀ i : Fin N, Fin (p i) → EuclideanSpace ℝ (Fin n))
    (b : ∀ i : Fin N, Fin (p i) → ℝ) (i : Fin N) :
    Convex ℝ (polyhedronStrategySet B b i) := by exact GameTheory.convex_polyhedron (B i) (b i)

/-- Each player's polyhedral strategy set is closed. -/
theorem isClosed_polyhedronStrategySet {p : Fin N → ℕ}
    (B : ∀ i : Fin N, Fin (p i) → EuclideanSpace ℝ (Fin n))
    (b : ∀ i : Fin N, Fin (p i) → ℝ) (i : Fin N) :
    IsClosed (polyhedronStrategySet B b i) := by exact GameTheory.isClosed_polyhedron (B i) (b i)

/-- The joint product `GameTheory.piLpStrategySet (polyhedronStrategySet B b)` is convex. -/
theorem convex_piLp_polyhedronStrategySet {p : Fin N → ℕ}
    (B : ∀ i : Fin N, Fin (p i) → EuclideanSpace ℝ (Fin n))
    (b : ∀ i : Fin N, Fin (p i) → ℝ) :
    Convex ℝ (GameTheory.piLpStrategySet (polyhedronStrategySet B b)) :=
  GameTheory.convex_piLpStrategySet (convex_polyhedronStrategySet B b)

/-- The joint product `GameTheory.piLpStrategySet (polyhedronStrategySet B b)` is closed. -/
theorem isClosed_piLp_polyhedronStrategySet {p : Fin N → ℕ}
    (B : ∀ i : Fin N, Fin (p i) → EuclideanSpace ℝ (Fin n))
    (b : ∀ i : Fin N, Fin (p i) → ℝ) :
    IsClosed (GameTheory.piLpStrategySet (polyhedronStrategySet B b)) :=
  GameTheory.isClosed_piLpStrategySet (isClosed_polyhedronStrategySet B b)

/-- Inscribed polytopes for all players are nonempty. -/
theorem isInscribedPolytope_nonempty {Ω D : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hD : ∀ i, Convex.IsInscribedPolytope (Ω i) (D i)) (i : Fin N) : (D i).Nonempty :=
  (hD i).nonempty

/-- Inscribed polytopes for all players are compact. -/
theorem isInscribedPolytope_isCompact {Ω D : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hD : ∀ i, Convex.IsInscribedPolytope (Ω i) (D i)) (i : Fin N) : IsCompact (D i) :=
  (hD i).isCompact

/-- Inscribed polytopes for all players are convex over `ℝ`. -/
theorem isInscribedPolytope_convex {Ω D : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hD : ∀ i, Convex.IsInscribedPolytope (Ω i) (D i)) (i : Fin N) : Convex ℝ (D i) :=
  (hD i).convex

/-- Inscribed polytopes of closed convex sets `Ω i` are contained in `Ω i`. -/
theorem isInscribedPolytope_subset {Ω D : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    (hD : ∀ i, Convex.IsInscribedPolytope (Ω i) (D i))
    (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i)) (i : Fin N) :
    D i ⊆ Ω i := (hD i).subset (hclosed i) (hconv i)

end PolyhedraAndInscribed

/-! ### 2. Approximate Game Equilibrium Existence and Uniqueness -/

section ApproximateGame

variable {N n M : ℕ} {Ω D : Fin N → Set (EuclideanSpace ℝ (Fin n))}
  {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ}
  {q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M)}
  {A : Matrix (Fin N) (Fin N) ℝ} {ς : Fin N → ℝ} {κ c₁ c₂ c₃ : ℝ}

/-- Equivalence between being a Nash equilibrium of the approximate game on `D` and equaling
`aggUniqueNE D`. -/
theorem isAggNashEquilibrium_approxGame_iff_eq_aggUniqueNE
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    (hD_sub : ∀ i, D i ⊆ Ω i) (hD_ne : ∀ i, (D i).Nonempty)
    (hD_comp : ∀ i, IsCompact (D i)) (hD_conv : ∀ i, Convex ℝ (D i))
    {x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))} :
    IsAggNashEquilibrium D f q x ↔ x = aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv :=
  ⟨fun hx ↦ aggUniqueNE_eq h hD_sub hD_ne hD_comp hD_conv hx,
    fun hx ↦ hx ▸ aggUniqueNE_isAggNashEquilibrium h hD_sub hD_ne hD_comp hD_conv⟩

/-- Existence and uniqueness of the Nash equilibrium of the approximate game on any nonempty
compact convex subsets `D i ⊆ Ω i`, characterized as `aggUniqueNE`. -/
theorem existsUnique_approxGame_ne
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    (hD_sub : ∀ i, D i ⊆ Ω i) (hD_ne : ∀ i, (D i).Nonempty)
    (hD_comp : ∀ i, IsCompact (D i)) (hD_conv : ∀ i, Convex ℝ (D i)) :
    (∃! x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)), IsAggNashEquilibrium D f q x) ∧
      (∀ x, IsAggNashEquilibrium D f q x ↔ x = aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv) :=
  ⟨existsUnique_isAggNashEquilibrium h hD_sub hD_ne hD_comp hD_conv,
    fun _ ↦ isAggNashEquilibrium_approxGame_iff_eq_aggUniqueNE h hD_sub hD_ne hD_comp hD_conv⟩

/-- Corollary of `existsUnique_approxGame_ne` for inscribed polytope approximations `D i` of
`Ω i`. -/
theorem existsUnique_approxGame_ne_of_isInscribedPolytope
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    (hD : ∀ i, Convex.IsInscribedPolytope (Ω i) (D i)) :
    (∃! x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)), IsAggNashEquilibrium D f q x) ∧
      (∀ x, IsAggNashEquilibrium D f q x ↔
        x = aggUniqueNE D h
          (isInscribedPolytope_subset hD (fun i ↦ (h.hΩ_comp i).isClosed) h.hΩ_conv)
          (isInscribedPolytope_nonempty hD) (isInscribedPolytope_isCompact hD)
          (isInscribedPolytope_convex hD)) :=
  existsUnique_approxGame_ne h
    (isInscribedPolytope_subset hD (fun i ↦ (h.hΩ_comp i).isClosed) h.hΩ_conv)
    (isInscribedPolytope_nonempty hD) (isInscribedPolytope_isCompact hD)
    (isInscribedPolytope_convex hD)

/-- Corollary of `existsUnique_approxGame_ne` for nonempty polyhedral subsets
`polyhedronStrategySet B b i ⊆ Ω i`. -/
theorem existsUnique_approxGame_ne_of_polyhedronStrategySet
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃) {p : Fin N → ℕ}
    (B : ∀ i : Fin N, Fin (p i) → EuclideanSpace ℝ (Fin n))
    (b : ∀ i : Fin N, Fin (p i) → ℝ)
    (hsub : ∀ i, polyhedronStrategySet B b i ⊆ Ω i)
    (hne : ∀ i, (polyhedronStrategySet B b i).Nonempty) :
    ∃! x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)),
      IsAggNashEquilibrium (polyhedronStrategySet B b) f q x :=
  existsUnique_isAggNashEquilibrium h hsub hne
    (fun i ↦ (h.hΩ_comp i).of_isClosed_subset (isClosed_polyhedronStrategySet B b i) (hsub i))
    (convex_polyhedronStrategySet B b)

end ApproximateGame

/-! ### 3. Counterexample and Repaired Normal-Vector Stability -/

section NormalStability

/-- Three unit outward normal vectors for `degenerateTriangle` in the planar unit disk. -/
noncomputable def degenerateNormalB1 : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![-(1 / Real.sqrt 2), -(1 / Real.sqrt 2)],
    WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)],
    WithLp.toLp 2 ![0, 1]]

/-- Definitional unfolding of `degenerateNormalB1`. -/
theorem degenerateNormalB1_def :
    degenerateNormalB1 =
      ![WithLp.toLp 2 ![-(1 / Real.sqrt 2), -(1 / Real.sqrt 2)],
        WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)],
        WithLp.toLp 2 ![0, 1]] := by rfl

@[simp, grind =] theorem degenerateNormalB1_zero :
    degenerateNormalB1 0 = WithLp.toLp 2 ![-(1 / Real.sqrt 2), -(1 / Real.sqrt 2)] := by rfl

@[simp, grind =] theorem degenerateNormalB1_one :
    degenerateNormalB1 1 = WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)] := by rfl

@[simp, grind =] theorem degenerateNormalB1_two :
    degenerateNormalB1 2 = WithLp.toLp 2 ![0, 1] := by rfl

/-- Right-hand side offsets for `degenerateTriangle`. -/
noncomputable def degenerateOffsetb1 : Fin 3 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0]

/-- Definitional unfolding of `degenerateOffsetb1`. -/
theorem degenerateOffsetb1_def :
    degenerateOffsetb1 = ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0] := by rfl

@[simp, grind =] theorem degenerateOffsetb1_zero :
    degenerateOffsetb1 0 = 1 / Real.sqrt 2 := by rfl
@[simp, grind =] theorem degenerateOffsetb1_one :
    degenerateOffsetb1 1 = 1 / Real.sqrt 2 := by rfl
@[simp, grind =] theorem degenerateOffsetb1_two : degenerateOffsetb1 2 = 0 := by rfl

/-- Inscribed triangle `conv {(-1, 0), (1, 0), (0, -1)}` in the planar unit disk. -/
noncomputable def degenerateTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ j : Fin 3, inner ℝ (degenerateNormalB1 j) x ≤ degenerateOffsetb1 j}

/-- Definitional unfolding of `degenerateTriangle`. -/
theorem degenerateTriangle_def :
    degenerateTriangle =
      {x : EuclideanSpace ℝ (Fin 2) |
        ∀ j : Fin 3, inner ℝ (degenerateNormalB1 j) x ≤ degenerateOffsetb1 j} := by rfl

/-- Membership characterization for `degenerateTriangle`. -/
@[simp, grind =] theorem mem_degenerateTriangle_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ degenerateTriangle ↔
      ∀ j : Fin 3, inner ℝ (degenerateNormalB1 j) x ≤ degenerateOffsetb1 j := by exact Iff.rfl

/-- Four unit outward normal vectors for `degenerateQuad α`, sharing the first two rows with
`degenerateNormalB1`. -/
noncomputable def degenerateNormalB2 (α : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![degenerateNormalB1 0, degenerateNormalB1 1,
    WithLp.toLp 2 ![Real.cos (α / 2), Real.sin (α / 2)],
    WithLp.toLp 2 ![-Real.sin (α / 2), Real.cos (α / 2)]]

/-- Definitional unfolding of `degenerateNormalB2`. -/
theorem degenerateNormalB2_def (α : ℝ) :
    degenerateNormalB2 α =
      ![degenerateNormalB1 0, degenerateNormalB1 1,
        WithLp.toLp 2 ![Real.cos (α / 2), Real.sin (α / 2)],
        WithLp.toLp 2 ![-Real.sin (α / 2), Real.cos (α / 2)]] := by rfl

@[simp, grind =] theorem degenerateNormalB2_zero (α : ℝ) :
    degenerateNormalB2 α 0 = degenerateNormalB1 0 := by rfl
@[simp, grind =] theorem degenerateNormalB2_one (α : ℝ) :
    degenerateNormalB2 α 1 = degenerateNormalB1 1 := by rfl
@[simp, grind =] theorem degenerateNormalB2_two (α : ℝ) :
    degenerateNormalB2 α 2 = WithLp.toLp 2 ![Real.cos (α / 2), Real.sin (α / 2)] := by rfl
@[simp, grind =] theorem degenerateNormalB2_three (α : ℝ) :
    degenerateNormalB2 α 3 = WithLp.toLp 2 ![-Real.sin (α / 2), Real.cos (α / 2)] := by rfl

/-- Right-hand side offsets for `degenerateQuad α`. -/
noncomputable def degenerateOffsetb2 (α : ℝ) : Fin 4 → ℝ :=
  ![1 / Real.sqrt 2, 1 / Real.sqrt 2, Real.cos (α / 2), Real.sin (α / 2)]

/-- Definitional unfolding of `degenerateOffsetb2`. -/
theorem degenerateOffsetb2_def (α : ℝ) :
    degenerateOffsetb2 α =
      ![1 / Real.sqrt 2, 1 / Real.sqrt 2, Real.cos (α / 2), Real.sin (α / 2)] := by rfl

@[simp, grind =] theorem degenerateOffsetb2_zero (α : ℝ) :
    degenerateOffsetb2 α 0 = 1 / Real.sqrt 2 := by rfl
@[simp, grind =] theorem degenerateOffsetb2_one (α : ℝ) :
    degenerateOffsetb2 α 1 = 1 / Real.sqrt 2 := by rfl
@[simp, grind =] theorem degenerateOffsetb2_two (α : ℝ) :
    degenerateOffsetb2 α 2 = Real.cos (α / 2) := by rfl
@[simp, grind =] theorem degenerateOffsetb2_three (α : ℝ) :
    degenerateOffsetb2 α 3 = Real.sin (α / 2) := by rfl

/-- Inscribed quadrilateral `conv {(-1, 0), (1, 0), (0, -1), (cos α, sin α)}` in the planar unit
disk. -/
noncomputable def degenerateQuad (α : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ j : Fin 4, inner ℝ (degenerateNormalB2 α j) x ≤ degenerateOffsetb2 α j}

/-- Definitional unfolding of `degenerateQuad`. -/
theorem degenerateQuad_def (α : ℝ) :
    degenerateQuad α =
      {x : EuclideanSpace ℝ (Fin 2) |
        ∀ j : Fin 4, inner ℝ (degenerateNormalB2 α j) x ≤ degenerateOffsetb2 α j} := by rfl

/-- Membership characterization for `degenerateQuad`. -/
@[simp, grind =] theorem mem_degenerateQuad_iff {α : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ degenerateQuad α ↔
      ∀ j : Fin 4, inner ℝ (degenerateNormalB2 α j) x ≤ degenerateOffsetb2 α j := by exact Iff.rfl

private lemma mem_convexHull_three_of_combo {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b c : E} {t₀ t₁ t₂ : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hsum : t₀ + t₁ + t₂ = 1) :
    t₀ • a + t₁ • b + t₂ • c ∈ convexHull ℝ ({a, b, c} : Set E) := by
  let w : Fin 3 → ℝ := ![t₀, t₁, t₂]; let z : Fin 3 → E := ![a, b, c]
  have hw₀ : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := fun i _ ↦ by
    fin_cases i <;> assumption
  have hw₁ : ∑ i : Fin 3, w i = 1 := by rw [Fin.sum_univ_three]; simpa [w] using hsum
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin 3)), z i ∈ ({a, b, c} : Set E) := fun i _ ↦ by
    fin_cases i <;> simp [z]
  simpa [Fin.sum_univ_three, w, z] using (convex_convexHull ℝ ({a, b, c} : Set E)).sum_mem hw₀ hw₁
    (fun i hi ↦ subset_convexHull ℝ _ (hz i hi))

private lemma inner_finTwo (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma degenerateTriangle_mem_iff_coords {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ degenerateTriangle ↔ -1 ≤ x 0 + x 1 ∧ x 0 - x 1 ≤ 1 ∧ x 1 ≤ 0 := by
  have hs2 : 0 < Real.sqrt 2 := by positivity
  rw [mem_degenerateTriangle_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp only [IsEmpty.forall_iff, and_true, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, degenerateNormalB1_zero, degenerateNormalB1_one, degenerateNormalB1_two,
    degenerateOffsetb1_zero, degenerateOffsetb1_one, degenerateOffsetb1_two, inner_finTwo,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add]
  have e0 : -(1 / Real.sqrt 2) * x 0 + -(1 / Real.sqrt 2) * x 1 =
      -(x 0 + x 1) / Real.sqrt 2 := by ring
  have e1 : 1 / Real.sqrt 2 * x 0 + -(1 / Real.sqrt 2) * x 1 =
      (x 0 - x 1) / Real.sqrt 2 := by ring
  rw [e0, e1, div_le_div_iff_of_pos_right hs2, div_le_div_iff_of_pos_right hs2]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨by linarith, b, c⟩, fun ⟨a, b, c⟩ ↦ ⟨by linarith, b, c⟩⟩

private lemma degenerateTriangle_eq_convexHull :
    degenerateTriangle =
      convexHull ℝ ({WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0],
        WithLp.toLp 2 ![(0 : ℝ), -1]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 0]
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), -1]
  refine Subset.antisymm (fun x hx ↦ ?_) (convexHull_min ?_ (by
    rw [degenerateTriangle_def]; exact GameTheory.convex_polyhedron _ _))
  · rcases degenerateTriangle_mem_iff_coords.mp hx with ⟨h0, h1, h2⟩
    have ht₀ : 0 ≤ (1 - x 0 + x 1) / 2 := div_nonneg (by linarith) zero_le_two
    have ht₁ : 0 ≤ (1 + x 0 + x 1) / 2 := div_nonneg (by linarith) zero_le_two
    have ht₂ : 0 ≤ -x 1 := by linarith
    have hsum : (1 - x 0 + x 1) / 2 + (1 + x 0 + x 1) / 2 + -x 1 = 1 := by ring
    have hcomb := mem_convexHull_three_of_combo (a := v₀) (b := v₁) (c := v₂) ht₀ ht₁ ht₂ hsum
    have heq : ((1 - x 0 + x 1) / 2) • v₀ + ((1 + x 0 + x 1) / 2) • v₁ + (-x 1) • v₂ = x := by
      ext i; fin_cases i
      · simp [v₀, v₁, v₂]; ring
      · simp [v₀, v₁, v₂]
    rwa [heq] at hcomb
  · intro x hx; rw [degenerateTriangle_mem_iff_coords]
    rcases hx with rfl | rfl | rfl <;> norm_num

private lemma degenerateQuad_eq_convexHull {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi / 2) :
    degenerateQuad α =
      convexHull ℝ ({WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0],
        WithLp.toLp 2 ![(0 : ℝ), -1], WithLp.toLp 2 ![Real.cos α, Real.sin α]} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 0]
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), -1]
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos α, Real.sin α]
  have hcos_half_pos : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_half_pos : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hαpi⟩
  have hsin_double : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    simpa [two_mul] using Real.sin_two_mul (α / 2)
  have hcos_double : Real.cos α = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := by
    simpa [two_mul] using Real.cos_two_mul' (α / 2)
  have hsc : Real.sin (α / 2) ^ 2 + Real.cos (α / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (α / 2)
  refine Subset.antisymm (fun x hx ↦ ?_) (convexHull_min ?_ (by
    rw [degenerateQuad_def]; exact GameTheory.convex_polyhedron _ _))
  · rw [mem_degenerateQuad_iff] at hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    simp only [degenerateNormalB2_zero, degenerateNormalB2_one, degenerateNormalB2_two,
      degenerateNormalB2_three, degenerateOffsetb2_zero, degenerateOffsetb2_one,
      degenerateOffsetb2_two, degenerateOffsetb2_three] at h0 h1 h2 h3
    by_cases hx1 : x 1 ≤ 0
    · have hx_tri : x ∈ degenerateTriangle := by
        rw [mem_degenerateTriangle_iff]; intro j; fin_cases j
        · simpa using h0
        · simpa using h1
        · simp [inner_finTwo, hx1]
      rw [degenerateTriangle_eq_convexHull] at hx_tri
      exact convexHull_mono (fun z hz ↦ by rcases hz with rfl | rfl | rfl <;> simp) hx_tri
    · push Not at hx1
      rw [inner_finTwo] at h2 h3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2 h3
      let tw : ℝ := x 1 / Real.sin α
      let t₀ : ℝ := (Real.cos (α / 2) - (Real.cos (α / 2) * x 0 + Real.sin (α / 2) * x 1)) /
        (2 * Real.cos (α / 2))
      let t₁ : ℝ := (Real.sin (α / 2) - (-Real.sin (α / 2) * x 0 + Real.cos (α / 2) * x 1)) /
        (2 * Real.sin (α / 2))
      have hsum : t₀ + t₁ + tw = 1 := by
        dsimp [t₀, t₁, tw]; rw [hsin_double]
        field_simp [hcos_half_pos.ne', hsin_half_pos.ne']; nlinarith [hsc]
      have hcomb := mem_convexHull_three_of_combo (a := v₀) (b := v₁) (c := w)
        (div_nonneg (sub_nonneg.mpr h2) (by positivity))
        (div_nonneg (sub_nonneg.mpr h3) (by positivity)) (div_nonneg hx1.le hsin_pos.le) hsum
      have heq : t₀ • v₀ + t₁ • v₁ + tw • w = x := by
        ext i; fin_cases i
        · suffices -t₀ + t₁ + tw * Real.cos α = x 0 by simpa [v₀, v₁, w] using this
          dsimp [t₀, t₁, tw]; rw [hsin_double, hcos_double]
          field_simp [hcos_half_pos.ne', hsin_half_pos.ne']; nlinarith [hsc]
        · suffices tw * Real.sin α = x 1 by simpa [v₀, v₁, w] using this
          exact div_mul_cancel₀ (x 1) hsin_pos.ne'
      have hsub_tri : ({v₀, v₁, w} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {v₀, v₁, v₂, w} := by
        intro z hz; rcases hz with rfl | rfl | rfl <;> simp
      exact convexHull_mono hsub_tri (heq ▸ hcomb)
  · intro x hx; rw [mem_degenerateQuad_iff]; intro j
    have hs2 : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (by positivity)
    rcases hx with rfl | rfl | rfl | rfl
    · fin_cases j <;> simp [inner_finTwo]; nlinarith
    · fin_cases j <;> simp [inner_finTwo]; nlinarith
    · fin_cases j <;> simp [inner_finTwo] <;> nlinarith
    · fin_cases j
      · simp [inner_finTwo]; nlinarith
      · simp [inner_finTwo]; nlinarith [Real.cos_le_one α]
      · suffices Real.cos (α / 2) * Real.cos α + Real.sin (α / 2) * Real.sin α ≤
            Real.cos (α / 2) by simpa [inner_finTwo] using this
        rw [← Real.cos_sub, show α / 2 - α = -(α / 2) by ring, Real.cos_neg]
      · suffices -Real.sin (α / 2) * Real.cos α + Real.cos (α / 2) * Real.sin α ≤
            Real.sin (α / 2) by simpa [inner_finTwo] using this
        have hss : Real.sin α * Real.cos (α / 2) - Real.cos α * Real.sin (α / 2) =
            Real.sin (α / 2) := by rw [← Real.sin_sub, show α - α / 2 = α / 2 by ring]
        linarith

/-- Degenerate counterexample to Lemma `\label{l1}` on the planar unit disk: `degenerateTriangle`
and `degenerateQuad α` are genuine inscribed polytopes with unit outward normals sharing the first
two rows, `degenerateQuad α` converges to `degenerateTriangle` in Hausdorff distance as `α → 0⁺`,
yet row `2` of `degenerateNormalB2 α` stays at Euclidean distance at least `1 / 2` from every row
of `degenerateNormalB1`. -/
theorem counterexample_lemma_l1_degenerate :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    (∀ j : Fin 3, ‖degenerateNormalB1 j‖ = 1) ∧
    (∀ α (j : Fin 4), ‖degenerateNormalB2 α j‖ = 1) ∧
    (∀ α, degenerateNormalB2 α 0 = degenerateNormalB1 0 ∧
      degenerateNormalB2 α 1 = degenerateNormalB1 1) ∧
    degenerateTriangle ⊆ Ω ∧
    Convex.IsInscribedPolytope Ω degenerateTriangle ∧
    (∀ α ∈ Ioo (0 : ℝ) (Real.pi / 2),
      degenerateQuad α ⊆ Ω ∧ Convex.IsInscribedPolytope Ω (degenerateQuad α) ∧
        Metric.hausdorffDist degenerateTriangle (degenerateQuad α) ≤ Real.sin α) ∧
    Tendsto (fun m : ℕ ↦ Metric.hausdorffDist degenerateTriangle
      (degenerateQuad (1 / ((m : ℝ) + 2)))) atTop (𝓝 0) ∧
    (∀ α ∈ Ioo (0 : ℝ) (Real.pi / 4), ∀ j : Fin 3,
      (1 / 2 : ℝ) ≤ ‖degenerateNormalB2 α 2 - degenerateNormalB1 j‖) := by
  intro Ω
  have hnorm_pt : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = 1 := fun a b hab ↦ by
    have hsq : ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, hab]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))]
  have hfront : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) ∈ frontier Ω := fun a b hab ↦ by
    rw [frontier_closedBall 0 one_ne_zero, Metric.mem_sphere, dist_zero_right]
    exact hnorm_pt a b hab
  have htri_inscr : Convex.IsInscribedPolytope Ω degenerateTriangle := by
    let S : Finset (EuclideanSpace ℝ (Fin 2)) :=
      {WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(0 : ℝ), -1]}
    refine Convex.isInscribedPolytope_iff.mpr ⟨S, by simp [S], fun z hz ↦ ?_,
      by simpa [S] using degenerateTriangle_eq_convexHull⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, S] at hz
    rcases hz with rfl | rfl | rfl <;> exact hfront _ _ (by norm_num)
  have htri_sub : degenerateTriangle ⊆ Ω :=
    htri_inscr.subset Metric.isClosed_closedBall (convex_closedBall 0 1)
  have hB1 : ∀ j : Fin 3, ‖degenerateNormalB1 j‖ = 1 := fun j ↦ by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    fin_cases j <;> refine hnorm_pt _ _ ?_
    · field_simp; linarith
    · field_simp; linarith
    · norm_num
  have hB2 : ∀ α (j : Fin 4), ‖degenerateNormalB2 α j‖ = 1 := fun α j ↦ by
    fin_cases j
    · exact hB1 0
    · exact hB1 1
    · exact hnorm_pt _ _ (Real.cos_sq_add_sin_sq (α / 2))
    · exact hnorm_pt _ _ (by rw [neg_sq, add_comm]; exact Real.cos_sq_add_sin_sq (α / 2))
  have hquad_props : ∀ α ∈ Ioo (0 : ℝ) (Real.pi / 2),
      degenerateQuad α ⊆ Ω ∧ Convex.IsInscribedPolytope Ω (degenerateQuad α) ∧
        Metric.hausdorffDist degenerateTriangle (degenerateQuad α) ≤ Real.sin α := by
    rintro α ⟨hα0, hαpi⟩
    have hquad_inscr : Convex.IsInscribedPolytope Ω (degenerateQuad α) := by
      let S : Finset (EuclideanSpace ℝ (Fin 2)) :=
        {WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0],
          WithLp.toLp 2 ![(0 : ℝ), -1], WithLp.toLp 2 ![Real.cos α, Real.sin α]}
      refine Convex.isInscribedPolytope_iff.mpr ⟨S, by simp [S], fun z hz ↦ ?_,
        by simpa [S] using degenerateQuad_eq_convexHull hα0 hαpi⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, S] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hfront (-1) 0 (by norm_num)
      · exact hfront 1 0 (by norm_num)
      · exact hfront 0 (-1) (by norm_num)
      · exact hfront (Real.cos α) (Real.sin α) (Real.cos_sq_add_sin_sq α)
    have hquad_sub : degenerateQuad α ⊆ Ω :=
      hquad_inscr.subset Metric.isClosed_closedBall (convex_closedBall 0 1)
    have hcos_pos : 0 < Real.cos (α / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    have hsin_pos : 0 < Real.sin (α / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
    have hsin_nn : 0 ≤ Real.sin α :=
      (Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])).le
    refine ⟨hquad_sub, hquad_inscr, Metric.hausdorffDist_le_of_mem_dist hsin_nn ?_ ?_⟩
    · intro x hx
      refine ⟨x, (mem_degenerateQuad_iff).mpr fun j ↦ ?_, by simp [hsin_nn]⟩
      have hxc := degenerateTriangle_mem_iff_coords.mp hx
      rw [mem_degenerateTriangle_iff] at hx
      fin_cases j
      · exact hx 0
      · exact hx 1
      · simp [inner_finTwo]; nlinarith [hxc.2.1, hxc.2.2]
      · simp [inner_finTwo]; nlinarith [hxc.1, hxc.2.2]
    · intro x hx
      rw [mem_degenerateQuad_iff] at hx
      by_cases hx1 : x 1 ≤ 0
      · refine ⟨x, (mem_degenerateTriangle_iff).mpr fun j ↦ ?_, by simp [hsin_nn]⟩
        fin_cases j
        · simpa using hx 0
        · simpa using hx 1
        · simp [inner_finTwo, hx1]
      · push Not at hx1
        have hx_ball : ‖x‖ ≤ 1 := by
          simpa [Ω, Metric.mem_closedBall, dist_zero_right] using
            hquad_sub (mem_degenerateQuad_iff.mpr hx)
        have hx0_le_norm : |x 0| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) x 0
        have hx0_bounds := abs_le.mp (hx0_le_norm.trans hx_ball)
        let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, 0]
        have hy_tri : y ∈ degenerateTriangle := degenerateTriangle_mem_iff_coords.mpr
          ⟨by simp [y]; linarith [hx0_bounds.1],
            by simp [y]; linarith [hx0_bounds.2], by simp [y]⟩
        have h2 : Real.cos (α / 2) * x 0 + Real.sin (α / 2) * x 1 ≤ Real.cos (α / 2) := by
          simpa [inner_finTwo] using hx 2
        have h3 : -Real.sin (α / 2) * x 0 + Real.cos (α / 2) * x 1 ≤ Real.sin (α / 2) := by
          simpa [inner_finTwo] using hx 3
        have hrhs : Real.sin (α / 2) * Real.cos (α / 2) +
            Real.cos (α / 2) * Real.sin (α / 2) = Real.sin α := by
          have hs2 : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
            simpa [show 2 * (α / 2) = α by ring] using Real.sin_two_mul (α / 2)
          linarith
        have hx1_le : x 1 ≤ Real.sin α := by
          have hadd := add_le_add (mul_le_mul_of_nonneg_left h2 hsin_pos.le)
            (mul_le_mul_of_nonneg_left h3 hcos_pos.le)
          nlinarith [Real.sin_sq_add_cos_sq (α / 2)]
        have hdist : dist x y ≤ Real.sin α := by
          rw [dist_eq_norm]
          have hsq : ‖x - y‖ ^ 2 = x 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [y, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg (x - y)]
        exact ⟨y, hy_tri, hdist⟩
  refine ⟨hB1, hB2, fun _ ↦ ⟨by simp, by simp⟩, htri_sub, htri_inscr, hquad_props, ?_, ?_⟩
  · have htend_seq : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun m ↦ by simp [Function.comp_apply, Nat.cast_add]; ring
    have htend_sin : Tendsto (fun m : ℕ ↦ Real.sin (1 / ((m : ℝ) + 2))) atTop (𝓝 0) := by
      have hc := (Real.continuous_sin.tendsto 0).comp htend_seq; rwa [Real.sin_zero] at hc
    refine squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg) (fun m ↦ ?_) htend_sin
    have hm_le : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / 2 :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    exact (hquad_props _ ⟨by positivity, by linarith [Real.two_le_pi]⟩).2.2
  · rintro α ⟨hα0, hα4⟩ j
    have hcos_gt : Real.sqrt 2 / 2 < Real.cos (α / 2) := by
      rw [← Real.cos_pi_div_four]
      exact Real.strictAntiOn_cos ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith)
    have hsin_pos : 0 < Real.sin (α / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hs2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hhalf_lt_s2 : (1 / 2 : ℝ) < Real.sqrt 2 / 2 := by nlinarith [Real.one_lt_sqrt_two]
    have hhalf_lt_inv : (1 / 2 : ℝ) < (Real.sqrt 2)⁻¹ := by
      rw [← one_div]; exact (div_lt_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith)
    have hcoord_le : ∀ (v : EuclideanSpace ℝ (Fin 2)) (k : Fin 2), v k ≤ ‖v‖ := fun v k ↦ by
      have h0 : |v k| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) v k
      exact (le_abs_self _).trans h0
    fin_cases j
    · exact le_trans (by simp; linarith)
        (hcoord_le (degenerateNormalB2 α 2 - degenerateNormalB1 0) 0)
    · exact le_trans (by simp; linarith)
        (hcoord_le (degenerateNormalB2 α 2 - degenerateNormalB1 1) 1)
    · exact le_trans (by simp; linarith)
        (hcoord_le (degenerateNormalB2 α 2 - degenerateNormalB1 2) 0)

/-- Repaired Lemma `\label{l1}` (Appendix `\label{a11}`): when a supporting hyperplane of `D₁`
with unit outward normal `n₁` contains the orthogonal projection `v₀ ∈ D₁` of `w₀ ∈ D₂` surrounded
by a facet disk of radius `c > 0` in `D₂` together with an inward point `v₀ - δ • n₁ ∈ D₂`, any
unit outward normal `n₂` supporting `D₂` at `w₀` satisfies explicit normal-discrepancy bounds in
terms of `Metric.hausdorffDist D₁ D₂ ≤ η`. -/
theorem norm_unitNormal_sub_le_of_hausdorffDist_le {n : ℕ}
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin n))} {n₁ n₂ v₀ w₀ : EuclideanSpace ℝ (Fin n)}
    {b₁ b₂ c η : ℝ} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (hD₁ : ∀ y ∈ D₁, inner ℝ n₁ y ≤ b₁) (hv₀ : v₀ ∈ D₁)
    (hD₂ : ∀ x ∈ D₂, inner ℝ n₂ x ≤ b₂) (hw₀ : w₀ ∈ D₂) (hw₀_hyp : inner ℝ n₂ w₀ = b₂)
    (hw₀_out : b₁ ≤ inner ℝ n₁ w₀) (hproj : v₀ = w₀ - (inner ℝ n₁ w₀ - b₁) • n₁) (hc : 0 < c)
    (hdisk : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → inner ℝ n₁ u = 0 → v₀ + c • u ∈ D₂)
    (hint : ∃ δ : ℝ, 0 < δ ∧ v₀ - δ • n₁ ∈ D₂) (hfin : Metric.hausdorffEDist D₁ D₂ ≠ ⊤)
    (hH : Metric.hausdorffDist D₁ D₂ ≤ η) :
    ‖n₂ - n₁‖ ≤ Real.sqrt 2 * Real.sqrt (1 - Real.sqrt (1 - (η / c) ^ 2)) ∧
      ‖n₂ - n₁‖ ≤ 2 * (η / c) := by
  have hη : 0 ≤ η := Metric.hausdorffDist_nonneg.trans hH
  have hv₀_hyp : inner ℝ n₁ v₀ = b₁ := by
    rw [hproj, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn₁, one_pow,
      mul_one]; ring
  have hw₀v₀_le : ‖w₀ - v₀‖ ≤ η := by
    have hle_y : ∀ y ∈ D₁, ‖w₀ - v₀‖ ≤ dist w₀ y := fun y hy ↦ by
      rw [dist_eq_norm]
      have hdiff : w₀ - v₀ = (inner ℝ n₁ w₀ - b₁) • n₁ := by rw [hproj]; abel
      have hinn : 0 ≤ inner ℝ (w₀ - v₀) (v₀ - y) := by
        rw [hdiff, real_inner_smul_left, inner_sub_right, hv₀_hyp]
        exact mul_nonneg (sub_nonneg.mpr hw₀_out) (sub_nonneg.mpr (hD₁ y hy))
      have hsq : ‖w₀ - v₀‖ ^ 2 ≤ ‖w₀ - y‖ ^ 2 := by
        rw [show w₀ - y = (w₀ - v₀) + (v₀ - y) by abel, norm_add_sq_real]
        nlinarith [sq_nonneg ‖v₀ - y‖]
      nlinarith [norm_nonneg (w₀ - v₀), norm_nonneg (w₀ - y)]
    have hdist : Metric.infDist w₀ D₁ ≤ Metric.hausdorffDist D₁ D₂ := by
      rw [Metric.hausdorffDist_comm]
      exact Metric.infDist_le_hausdorffDist_of_mem hw₀ (by rwa [Metric.hausdorffEDist_comm])
    exact ((Metric.le_infDist ⟨v₀, hv₀⟩).mpr hle_y).trans (hdist.trans hH)
  set α : ℝ := inner ℝ n₁ n₂
  set r : EuclideanSpace ℝ (Fin n) := n₂ - α • n₁
  have hr_orth : inner ℝ n₁ r = 0 := by
    simp only [r, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn₁, one_pow,
      mul_one, α, sub_self]
  have hpyth : α ^ 2 + ‖r‖ ^ 2 = 1 := by
    have horth : inner ℝ r (α • n₁) = 0 := by
      rw [real_inner_smul_right, real_inner_comm, hr_orth, mul_zero]
    have hsq : ‖r + α • n₁‖ ^ 2 = ‖r‖ ^ 2 + ‖α • n₁‖ ^ 2 := by
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
    rw [show r + α • n₁ = n₂ by simp [r], hn₂, norm_smul, Real.norm_eq_abs, hn₁, mul_one,
      sq_abs] at hsq; linarith
  have hα_nn : 0 ≤ α := by
    rcases hint with ⟨δ, hδ_pos, hmem⟩
    have hle : inner ℝ n₂ (v₀ - δ • n₁) ≤ inner ℝ n₂ w₀ := (hD₂ _ hmem).trans_eq hw₀_hyp.symm
    have h0 : 0 ≤ inner ℝ n₂ (w₀ - (v₀ - δ • n₁)) := by rw [inner_sub_right]; linarith
    rw [show w₀ - (v₀ - δ • n₁) = (inner ℝ n₁ w₀ - b₁ + δ) • n₁ by rw [hproj]; module,
      real_inner_smul_right, real_inner_comm n₁ n₂] at h0
    exact nonneg_of_mul_nonneg_right h0 (by linarith [sub_nonneg.mpr hw₀_out])
  have hr_le : ‖r‖ ≤ η / c := by
    by_cases hr0 : r = 0
    · rw [hr0, norm_zero]; positivity
    · have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
      let u : EuclideanSpace ℝ (Fin n) := ‖r‖⁻¹ • r
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
      have hu_orth : inner ℝ n₁ u = 0 := by
        simp only [u, real_inner_smul_right, hr_orth, mul_zero]
      have hdisk_le : inner ℝ n₂ (v₀ + c • u) ≤ inner ℝ n₂ w₀ :=
        (hD₂ _ (hdisk u hu_norm hu_orth)).trans_eq hw₀_hyp.symm
      have hin_u : inner ℝ n₂ u = ‖r‖ := by
        rw [show n₂ = α • n₁ + r by simp [r], inner_add_left, real_inner_smul_left, hu_orth,
          mul_zero, zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hr_pos.ne', one_mul]
      have hcw : c * ‖r‖ ≤ inner ℝ n₂ (w₀ - v₀) := by
        rw [inner_add_right, real_inner_smul_right, hin_u] at hdisk_le
        rw [inner_sub_right]; linarith
      have hcs : inner ℝ n₂ (w₀ - v₀) ≤ η :=
        (real_inner_le_norm n₂ (w₀ - v₀)).trans (by rw [hn₂, one_mul]; exact hw₀v₀_le)
      exact (le_div_iff₀ hc).mpr (by nlinarith)
  have hdiff_sq : ‖n₂ - n₁‖ ^ 2 = 2 * (1 - α) := by
    rw [norm_sub_sq_real, hn₂, hn₁, real_inner_comm n₁ n₂]; ring
  constructor
  · by_cases hηc : η ≤ c
    · have hr_sq : ‖r‖ ^ 2 ≤ (η / c) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr_le 2
      have hrad : Real.sqrt (1 - (η / c) ^ 2) ≤ α :=
        (Real.sqrt_le_sqrt (by linarith [hpyth, hr_sq])).trans_eq (Real.sqrt_sq hα_nn)
      have h1 : 0 ≤ 1 - Real.sqrt (1 - (η / c) ^ 2) := by
        have hle1 : Real.sqrt (1 - (η / c) ^ 2) ≤ 1 :=
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg (η / c)])).trans_eq Real.sqrt_one
        linarith
      set R := Real.sqrt 2 * Real.sqrt (1 - Real.sqrt (1 - (η / c) ^ 2))
      have hsq : ‖n₂ - n₁‖ ^ 2 ≤ R ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt h1]; linarith [hdiff_sq, hrad]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    · push Not at hηc
      have hneg : 1 - (η / c) ^ 2 ≤ 0 := by nlinarith [(one_lt_div hc).mpr hηc]
      rw [Real.sqrt_eq_zero_of_nonpos hneg, sub_zero, Real.sqrt_one, mul_one]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
        (by rw [Real.sq_sqrt zero_le_two]; linarith [hdiff_sq, hα_nn])
  · by_cases hηc : η ≤ c
    · have hr_sq : ‖r‖ ^ 2 ≤ (η / c) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr_le 2
      have hsq : ‖n₂ - n₁‖ ^ 2 ≤ (Real.sqrt 2 * (η / c)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]
        nlinarith [hdiff_sq, show 1 - α ^ 2 = ‖r‖ ^ 2 by linarith [hpyth],
          show 1 - α ≤ (1 + α) * (1 - α) by nlinarith [hα_nn], hr_sq]
      have hnorm_le : ‖n₂ - n₁‖ ≤ Real.sqrt 2 * (η / c) :=
        le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
      have hs2_le : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
      exact hnorm_le.trans (mul_le_mul_of_nonneg_right hs2_le (div_nonneg hη hc.le))
    · push Not at hηc
      have htri : ‖n₂ - n₁‖ ≤ 2 := (norm_sub_le n₂ n₁).trans (by rw [hn₂, hn₁]; norm_num)
      linarith [(one_lt_div hc).mpr hηc]

/-- Sequential / filter normal-vector convergence under uniform facet non-degeneracy `0 < c` as
`Metric.hausdorffDist D₁ (D₂ m) → 0`. -/
theorem tendsto_unitNormal_of_hausdorffDist_tendsto {ι : Type*} {l : Filter ι} {n : ℕ}
    {D₁ : Set (EuclideanSpace ℝ (Fin n))} {D₂ : ι → Set (EuclideanSpace ℝ (Fin n))}
    {n₁ : EuclideanSpace ℝ (Fin n)} {n₂ v₀ w₀ : ι → EuclideanSpace ℝ (Fin n)}
    {b₁ c : ℝ} {b₂ : ι → ℝ} (hn₁ : ‖n₁‖ = 1) (hn₂ : ∀ m, ‖n₂ m‖ = 1)
    (hD₁ : ∀ y ∈ D₁, inner ℝ n₁ y ≤ b₁) (hv₀ : ∀ m, v₀ m ∈ D₁)
    (hD₂ : ∀ m, ∀ x ∈ D₂ m, inner ℝ (n₂ m) x ≤ b₂ m)
    (hw₀ : ∀ m, w₀ m ∈ D₂ m) (hw₀_hyp : ∀ m, inner ℝ (n₂ m) (w₀ m) = b₂ m)
    (hw₀_out : ∀ m, b₁ ≤ inner ℝ n₁ (w₀ m))
    (hproj : ∀ m, v₀ m = w₀ m - (inner ℝ n₁ (w₀ m) - b₁) • n₁) (hc : 0 < c)
    (hdisk : ∀ m, ∀ u : EuclideanSpace ℝ (Fin n),
      ‖u‖ = 1 → inner ℝ n₁ u = 0 → v₀ m + c • u ∈ D₂ m)
    (hint : ∀ m, ∃ δ : ℝ, 0 < δ ∧ v₀ m - δ • n₁ ∈ D₂ m)
    (hfin : ∀ m, Metric.hausdorffEDist D₁ (D₂ m) ≠ ⊤)
    (htend : Tendsto (fun m ↦ Metric.hausdorffDist D₁ (D₂ m)) l (𝓝 0)) :
    Tendsto n₂ l (𝓝 n₁) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun m ↦ 2 * (Metric.hausdorffDist D₁ (D₂ m) / c))
    (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (by simpa using (htend.div_const c).const_mul 2)
  exact (norm_unitNormal_sub_le_of_hausdorffDist_le hn₁ (hn₂ m) hD₁ (hv₀ m) (hD₂ m) (hw₀ m)
    (hw₀_hyp m) (hw₀_out m) (hproj m) hc (hdisk m) (hint m) (hfin m) le_rfl).2

end NormalStability

/-! ### 4. Inscribed Polytope Hausdorff Approximation Rates -/

section InscribedRates

/-- Quantitative Bronshtein–Ivanov / Dudley inscribed polytope approximation bound
for dimension `2 ≤ n`. -/
theorem exists_inscribedPolytope_hausdorffDist_rate {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hne : Ω.Nonempty) (hcomp : IsCompact Ω)
    (hconv : Convex ℝ Ω) :
    ∃ C > 0, ∀ s : ℕ, 1 ≤ s →
      ∃ S : Finset (EuclideanSpace ℝ (Fin n)),
        S.Nonempty ∧ S.card ≤ s ∧ (↑S : Set (EuclideanSpace ℝ (Fin n))) ⊆ frontier Ω ∧
          Metric.hausdorffDist (convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin n)))) Ω ≤
            C / (s : ℝ) ^ (2 / ((n : ℝ) - 1)) :=
  Convex.exists_inscribedPolytope_hausdorffDist_le hn hne hcomp hconv

/-- One-dimensional segment case (`n = 1`) of inscribed polytope approximation: every nonempty
compact convex subset of `EuclideanSpace ℝ (Fin 1)` equals the convex hull of its two endpoint
boundary vertices, attaining Hausdorff distance `0`. -/
theorem exists_inscribedPolytope_finOne_hausdorffDist_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hne : Ω.Nonempty) (hcomp : IsCompact Ω)
    (hconv : Convex ℝ Ω) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 1)),
      S.Nonempty ∧ S.card ≤ 2 ∧ (↑S : Set (EuclideanSpace ℝ (Fin 1))) ⊆ frontier Ω ∧
        convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin 1))) = Ω ∧
        Metric.hausdorffDist (convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin 1)))) Ω = 0 := by
  classical
  let toR : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  let ofR : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
  have hofR_toR : ∀ x : EuclideanSpace ℝ (Fin 1), ofR (toR x) = x := fun x ↦ by
    ext i; fin_cases i; rfl
  let I : Set ℝ := toR '' Ω
  have hI_comp : IsCompact I := hcomp.image (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hI_conv : Convex ℝ I := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ u v hu hv huv
    exact ⟨u • x + v • y, hconv hx hy hu hv huv, by simp [toR]⟩
  let a : ℝ := sInf I; let b : ℝ := sSup I
  have ha_mem : a ∈ I := hI_comp.sInf_mem (hne.image toR)
  have hb_mem : b ∈ I := hI_comp.sSup_mem (hne.image toR)
  have hI_sub : I ⊆ Icc a b := fun t ht ↦
    ⟨csInf_le hI_comp.bddBelow ht, le_csSup hI_comp.bddAbove ht⟩
  have hI_eq : I = Icc a b := Subset.antisymm hI_sub (hI_conv.ordConnected.out ha_mem hb_mem)
  let pa : EuclideanSpace ℝ (Fin 1) := ofR a; let pb : EuclideanSpace ℝ (Fin 1) := ofR b
  have hpa_mem : pa ∈ Ω := by rcases ha_mem with ⟨x, hx, hxa⟩; rwa [← hofR_toR x, hxa] at hx
  have hpb_mem : pb ∈ Ω := by rcases hb_mem with ⟨x, hx, hxb⟩; rwa [← hofR_toR x, hxb] at hx
  have hfront_of : ∀ p ∈ Ω, (∀ r > 0, ∃ z ∈ Metric.ball p r, z ∉ Ω) → p ∈ frontier Ω :=
    fun p hp hout ↦ ⟨subset_closure hp, fun hint ↦ by
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
      obtain ⟨z, hzb, hz_not⟩ := hout r hr; exact hz_not (hball hzb)⟩
  have hpa_front : pa ∈ frontier Ω := hfront_of pa hpa_mem fun r hr ↦ by
    refine ⟨ofR (a - r / 2), ?_, fun hz ↦ by
      have := (hI_sub ⟨ofR (a - r / 2), hz, rfl⟩).1; change a ≤ a - r / 2 at this; linarith⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖ofR (a - r / 2) - pa‖ ^ 2 = (r / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [pa, ofR, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith [norm_nonneg (ofR (a - r / 2) - pa)]
  have hpb_front : pb ∈ frontier Ω := hfront_of pb hpb_mem fun r hr ↦ by
    refine ⟨ofR (b + r / 2), ?_, fun hz ↦ by
      have := (hI_sub ⟨ofR (b + r / 2), hz, rfl⟩).2; change b + r / 2 ≤ b at this; linarith⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖ofR (b + r / 2) - pb‖ ^ 2 = (r / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [pb, ofR, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith [norm_nonneg (ofR (b + r / 2) - pb)]
  let S : Finset (EuclideanSpace ℝ (Fin 1)) := {pa, pb}
  have hpa_S : pa ∈ (↑S : Set (EuclideanSpace ℝ (Fin 1))) := by simp [S]
  have hpb_S : pb ∈ (↑S : Set (EuclideanSpace ℝ (Fin 1))) := by simp [S]
  have hS_hull : convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin 1))) = Ω := by
    refine Subset.antisymm (convexHull_min (fun z hz ↦ ?_) hconv) fun x hx ↦ ?_
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, S] at hz
      rcases hz with rfl | rfl <;> assumption
    · have hxI : toR x ∈ Icc a b := hI_eq ▸ ⟨x, hx, rfl⟩
      by_cases hab : a = b
      · have hxa : x = pa := by rw [← hofR_toR x]; congr 1; linarith [hxI.1, hxI.2]
        exact hxa ▸ subset_convexHull ℝ _ hpa_S
      · have hab_lt : a < b := lt_of_le_of_ne (hxI.1.trans hxI.2) hab
        let t : ℝ := (toR x - a) / (b - a)
        have hcombo := (convex_convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin 1))))
          (subset_convexHull ℝ _ hpa_S) (subset_convexHull ℝ _ hpb_S)
          (sub_nonneg.mpr ((div_le_one (sub_pos.mpr hab_lt)).mpr (by linarith [hxI.2])))
          (div_nonneg (sub_nonneg.mpr hxI.1) (sub_pos.mpr hab_lt).le) (sub_add_cancel 1 t)
        have heq : (1 - t) • pa + t • pb = x := by
          ext i; fin_cases i; change (1 - t) * a + t * b = toR x
          dsimp [t]; field_simp [(sub_pos.mpr hab_lt).ne']; ring
        rwa [heq] at hcombo
  refine ⟨S, by simp [S], Finset.card_le_two, fun z hz ↦ ?_, hS_hull,
    by rw [hS_hull, Metric.hausdorffDist_self_zero]⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, S] at hz
  rcases hz with rfl | rfl <;> assumption

/-- Sequential Hausdorff convergence of inscribed polytopes for all positive dimensions
`1 ≤ n`. -/
theorem exists_inscribedPolytope_tendsto_hausdorffDist {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hne : Ω.Nonempty) (hcomp : IsCompact Ω)
    (hconv : Convex ℝ Ω) :
    ∃ D : ℕ → Set (EuclideanSpace ℝ (Fin n)),
      (∀ k, Convex.IsInscribedPolytope Ω (D k)) ∧
        Tendsto (fun k ↦ Metric.hausdorffDist (D k) Ω) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · obtain ⟨S, hSne, _, hSfront, _, hdist⟩ :=
      exists_inscribedPolytope_finOne_hausdorffDist_zero hne hcomp hconv
    exact ⟨fun _ ↦ convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin 1))),
      fun _ ↦ Convex.isInscribedPolytope_iff.mpr ⟨S, hSne, hSfront, rfl⟩, by simp [hdist]⟩
  · exact Convex.exists_inscribedPolytope_tendsto_hausdorffDist hn2 hne hcomp hconv

end InscribedRates

/-! ### 5. Product Hausdorff Stability and $\varepsilon$-Nash Approximation -/

section TheoremOne

/-- Product Hausdorff distance bound on `GameTheory.piLpStrategySet` under coordinatewise
Hausdorff bounds `Metric.hausdorffDist (K₁ i) (K₂ i) ≤ h i`. -/
theorem hausdorffDist_piLpStrategySet_le {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] {K₁ K₂ : ∀ i, Set (E i)}
    (hne₁ : ∀ i, (K₁ i).Nonempty) (hne₂ : ∀ i, (K₂ i).Nonempty)
    (hbdd₁ : ∀ i, Bornology.IsBounded (K₁ i)) (hbdd₂ : ∀ i, Bornology.IsBounded (K₂ i))
    {h : ι → ℝ} (hdist : ∀ i, Metric.hausdorffDist (K₁ i) (K₂ i) ≤ h i) :
    Metric.hausdorffDist (GameTheory.piLpStrategySet K₁) (GameTheory.piLpStrategySet K₂) ≤
      Real.sqrt (∑ i : ι, h i ^ 2) := by
  have hhalf : ∀ {A B : ∀ i, Set (E i)}, (∀ i, (A i).Nonempty) → (∀ i, (B i).Nonempty) →
      (∀ i, Bornology.IsBounded (A i)) → (∀ i, Bornology.IsBounded (B i)) →
      (∀ i, Metric.hausdorffDist (A i) (B i) ≤ h i) → ∀ {δ : ℝ}, 0 < δ →
      ∀ x ∈ GameTheory.piLpStrategySet A, ∃ y ∈ GameTheory.piLpStrategySet B,
        dist x y ≤ Real.sqrt (∑ i : ι, (h i + δ) ^ 2) :=
    fun {A B} hA_ne hB_ne hA_bdd hB_bdd hAB {δ} hδ x hx ↦ by
      have hpick : ∀ i, ∃ y ∈ B i, dist (x i) y < h i + δ := fun i ↦ by
        have hfin : Metric.hausdorffEDist (A i) (B i) ≠ ⊤ :=
          Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
            (hA_ne i) (hB_ne i) (hA_bdd i) (hB_bdd i)
        exact (Metric.infDist_lt_iff (hB_ne i)).mp
          (((Metric.infDist_le_hausdorffDist_of_mem (hx i) hfin).trans (hAB i)).trans_lt
            (by linarith))
      choose y hy_mem hy_dist using hpick
      refine ⟨WithLp.toLp 2 y, hy_mem, ?_⟩
      rw [dist_eq_norm]; refine Real.le_sqrt_of_sq_le ?_; rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        (by simpa [dist_eq_norm] using (hy_dist i).le) 2
  have hle_delta : ∀ δ : ℝ, 0 < δ →
      Metric.hausdorffDist (GameTheory.piLpStrategySet K₁) (GameTheory.piLpStrategySet K₂) ≤
        Real.sqrt (∑ i : ι, (h i + δ) ^ 2) := fun δ hδ ↦
    Metric.hausdorffDist_le_of_mem_dist (Real.sqrt_nonneg _)
      (hhalf hne₁ hne₂ hbdd₁ hbdd₂ hdist hδ)
      (hhalf hne₂ hne₁ hbdd₂ hbdd₁ (fun i ↦ by rw [Metric.hausdorffDist_comm]; exact hdist i) hδ)
  have hcont : Continuous (fun δ : ℝ ↦ Real.sqrt (∑ i : ι, (h i + δ) ^ 2)) := by fun_prop
  have htend : Tendsto (fun δ : ℝ ↦ Real.sqrt (∑ i : ι, (h i + δ) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (∑ i : ι, h i ^ 2))) := by
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall hle_delta)

section AggGameTheoremOne

variable {N n M : ℕ} {Ω D : Fin N → Set (EuclideanSpace ℝ (Fin n))}
  {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M) → ℝ}
  {q : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin M)}
  {A : Matrix (Fin N) (Fin N) ℝ} {ς : Fin N → ℝ} {κ c₁ c₂ c₃ : ℝ}

/-- Unconditional quantitative equilibrium error bound for Theorem `\label{t1}` (proved without
Lemma `\label{l1}`): if `D i ⊆ Ω i` are nonempty compact convex approximations with
`Metric.hausdorffDist (D i) (Ω i) ≤ h_dist i`, then
`‖x*(D) - x*(Ω)‖ ≤ Real.sqrt (2 * M₀ * Real.sqrt (∑ i, h_dist i ^ 2) / κ)`, where
`M₀ = ‖F(x*(Ω))‖ + (c₁ + c₂ * c₃) * diam(piLpStrategySet Ω)`. -/
theorem norm_aggUniqueNE_sub_le_of_hausdorffDist
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    (hD_sub : ∀ i, D i ⊆ Ω i) (hD_ne : ∀ i, (D i).Nonempty)
    (hD_comp : ∀ i, IsCompact (D i)) (hD_conv : ∀ i, Convex ℝ (D i))
    {h_dist : Fin N → ℝ} (hH : ∀ i, Metric.hausdorffDist (D i) (Ω i) ≤ h_dist i) :
    let xΩ := aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv
    let xD := aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv
    let M₀ := ‖aggPseudoGrad f q xΩ‖ +
      (c₁ + c₂ * c₃) * Metric.diam (GameTheory.piLpStrategySet Ω)
    ‖xD - xΩ‖ ≤ Real.sqrt (2 * M₀ * Real.sqrt (∑ i : Fin N, h_dist i ^ 2) / κ) := by
  intro xΩ xD M₀
  have hΩ_comp_pi := GameTheory.isCompact_piLpStrategySet h.hΩ_comp
  have hD_comp_pi := GameTheory.isCompact_piLpStrategySet hD_comp
  have hxΩ_vi := aggUniqueNE_isVI h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv
  have hxD_vi := aggUniqueNE_isVI h hD_sub hD_ne hD_comp hD_conv
  have hM₀ : ∀ x ∈ GameTheory.piLpStrategySet Ω, ‖aggPseudoGrad f q x‖ ≤ M₀ := fun x hx ↦ by
    have htri : ‖aggPseudoGrad f q x‖ ≤
        ‖aggPseudoGrad f q x - aggPseudoGrad f q xΩ‖ + ‖aggPseudoGrad f q xΩ‖ := by
      simpa [sub_add_cancel] using norm_add_le (aggPseudoGrad f q x - aggPseudoGrad f q xΩ)
        (aggPseudoGrad f q xΩ)
    have hlip := norm_aggPseudoGrad_sub_le h hx hxΩ_vi.mem
    have hdiam : ‖x - xΩ‖ ≤ Metric.diam (GameTheory.piLpStrategySet Ω) := by
      rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hΩ_comp_pi.isBounded hx hxΩ_vi.mem
    have hprod := mul_le_mul_of_nonneg_left hdiam
      (add_nonneg h.hc₁_pos.le (mul_nonneg h.hc₂_pos.le h.hc₃_pos.le))
    linarith
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (GameTheory.nonempty_piLpStrategySet hD_ne) (GameTheory.nonempty_piLpStrategySet h.hΩ_ne)
    hD_comp_pi.isBounded hΩ_comp_pi.isBounded
  have hpi_sub : GameTheory.piLpStrategySet D ⊆ GameTheory.piLpStrategySet Ω :=
    fun x hx i ↦ hD_sub i (hx i)
  have hvi_bound := GameTheory.norm_sub_le_sqrt_hausdorffDist_of_isVariationalInequalitySol
    hpi_sub subset_rfl h.hκ_pos h.hF_strong hM₀ hfin hxD_vi hxΩ_vi
  have hprod_hd := hausdorffDist_piLpStrategySet_le hD_ne h.hΩ_ne
    (fun i ↦ (hD_comp i).isBounded) (fun i ↦ (h.hΩ_comp i).isBounded) hH
  have hM₀_nn : 0 ≤ M₀ := le_trans (norm_nonneg _) (hM₀ xΩ hxΩ_vi.mem)
  exact hvi_bound.trans (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_hd (by positivity)) h.hκ_pos.le))

/-- Per-player regret bound in terms of distance to the exact Nash equilibrium `x*(Ω)`: any
feasible profile `x ∈ GameTheory.piLpStrategySet Ω` satisfies
`J_i(x) ≤ J_i(y, x_{-i}) + 2 * ς_i * ‖x - x*(Ω)‖` for all `i` and `y ∈ Ω_i`. -/
theorem aggPayoff_regret_le_of_isAggGameAssumption
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    {x : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))}
    (hx : x ∈ GameTheory.piLpStrategySet Ω) (i : Fin N)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω i) :
    let xΩ := aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv
    aggPayoff f q i x ≤ aggPayoff f q i (piLpUpdate x i y) + 2 * ς i * ‖x - xΩ‖ := by
  intro xΩ
  have hxΩ_ne := isAggNashEquilibrium_iff.mp
    (aggUniqueNE_isAggNashEquilibrium h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv)
  have h1 : |aggPayoff f q i x - aggPayoff f q i xΩ| ≤ ς i * ‖x - xΩ‖ :=
    (h.hJ_lip i).2 x hx xΩ hxΩ_ne.1
  have hnorm_up : ‖piLpUpdate xΩ i y - piLpUpdate x i y‖ ≤ ‖x - xΩ‖ := by
    have hsq : ‖piLpUpdate xΩ i y - piLpUpdate x i y‖ ^ 2 ≤ ‖x - xΩ‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simp [PiLp.sub_apply]
      · simp only [PiLp.sub_apply, piLpUpdate_ne _ _ hji]; rw [norm_sub_rev (xΩ j) (x j)]
    nlinarith [norm_nonneg (piLpUpdate xΩ i y - piLpUpdate x i y), norm_nonneg (x - xΩ)]
  have h2 : |aggPayoff f q i (piLpUpdate xΩ i y) - aggPayoff f q i (piLpUpdate x i y)| ≤
      ς i * ‖x - xΩ‖ :=
    ((h.hJ_lip i).2 _ ((mem_piLpStrategySet_piLpUpdate_iff hxΩ_ne.1 i).mpr hy)
      _ ((mem_piLpStrategySet_piLpUpdate_iff hx i).mpr hy)).trans
      (mul_le_mul_of_nonneg_left hnorm_up (h.hJ_lip i).1)
  linarith [hxΩ_ne.2 i y hy, le_abs_self (aggPayoff f q i x - aggPayoff f q i xΩ),
    le_abs_self (aggPayoff f q i (piLpUpdate xΩ i y) - aggPayoff f q i (piLpUpdate x i y))]

/-- Monotone-tolerance form of Theorem `\label{t1}` for any specified `ε` bounding every
player's `2 * ς_i * √(...)` error envelope. -/
theorem approxGameNE_isAggEpsNashEquilibrium_of_hausdorffDist_le
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    (hD_sub : ∀ i, D i ⊆ Ω i) (hD_ne : ∀ i, (D i).Nonempty)
    (hD_comp : ∀ i, IsCompact (D i)) (hD_conv : ∀ i, Convex ℝ (D i))
    {h_dist : Fin N → ℝ} (hH : ∀ i, Metric.hausdorffDist (D i) (Ω i) ≤ h_dist i) {ε : ℝ}
    (hε : ∀ i, 2 * ς i * Real.sqrt (2 *
        (‖aggPseudoGrad f q (aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv)‖ +
          (c₁ + c₂ * c₃) * Metric.diam (GameTheory.piLpStrategySet Ω)) *
        Real.sqrt (∑ j : Fin N, h_dist j ^ 2) / κ) ≤ ε) :
    IsAggEpsNashEquilibrium Ω f q ε (aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv) := by
  have hxD_ne := isAggNashEquilibrium_iff.mp
    (aggUniqueNE_isAggNashEquilibrium h hD_sub hD_ne hD_comp hD_conv)
  have hxD_mem : aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv ∈ GameTheory.piLpStrategySet Ω :=
    fun i ↦ hD_sub i (hxD_ne.1 i)
  have hnorm_le := norm_aggUniqueNE_sub_le_of_hausdorffDist h hD_sub hD_ne hD_comp hD_conv hH
  refine isAggEpsNashEquilibrium_iff.mpr ⟨hxD_mem, fun i y hy ↦ ?_⟩
  have hreg := aggPayoff_regret_le_of_isAggGameAssumption h hxD_mem i hy
  have h1 : 2 * ς i * ‖aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv -
      aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv‖ ≤ ε :=
    (mul_le_mul_of_nonneg_left hnorm_le (by linarith [(h.hJ_lip i).1])).trans (hε i)
  linarith

/-- Quantitative Theorem `\label{t1}`: the unique Nash equilibrium `x*(D)` of the approximate
game on `D i ⊆ Ω i` is an explicit `ε`-Nash equilibrium of the original game on `Ω`, with
`ε = 2 * (max_i ς_i) * Real.sqrt (2 * M₀ * Real.sqrt (∑ i, h_dist i ^ 2) / κ)`. -/
theorem approxGameNE_isAggEpsNashEquilibrium_of_hausdorffDist
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    (hD_sub : ∀ i, D i ⊆ Ω i) (hD_ne : ∀ i, (D i).Nonempty)
    (hD_comp : ∀ i, IsCompact (D i)) (hD_conv : ∀ i, Convex ℝ (D i))
    {h_dist : Fin N → ℝ} (hH : ∀ i, Metric.hausdorffDist (D i) (Ω i) ≤ h_dist i) :
    let xΩ := aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv
    let M₀ := ‖aggPseudoGrad f q xΩ‖ +
      (c₁ + c₂ * c₃) * Metric.diam (GameTheory.piLpStrategySet Ω)
    let Lmax : ℝ := (Finset.univ.sup (fun i : Fin N ↦ Real.toNNReal (ς i)) : ℝ≥0)
    let ε := 2 * Lmax * Real.sqrt (2 * M₀ * Real.sqrt (∑ i : Fin N, h_dist i ^ 2) / κ)
    IsAggEpsNashEquilibrium Ω f q ε (aggUniqueNE D h hD_sub hD_ne hD_comp hD_conv) := by
  intro xΩ M₀ Lmax ε
  refine approxGameNE_isAggEpsNashEquilibrium_of_hausdorffDist_le h hD_sub hD_ne hD_comp hD_conv
    hH fun i ↦ ?_
  have hnn : Real.toNNReal (ς i) ≤ Finset.univ.sup (fun j : Fin N ↦ Real.toNNReal (ς j)) :=
    Finset.le_sup (f := fun j : Fin N ↦ Real.toNNReal (ς j)) (Finset.mem_univ i)
  have hcoe : ς i ≤ Lmax := by
    have hc : (Real.toNNReal (ς i) : ℝ) ≤ Lmax := NNReal.coe_le_coe.mpr hnn
    rwa [Real.coe_toNNReal (ς i) (h.hJ_lip i).1] at hc
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- Asymptotic Theorem `\label{t1}`: along any sequence of inscribed polytopes `D k` with
`Metric.hausdorffDist (D k i) (Ω i) → 0` for each player `i`, the approximate Nash equilibria
`x*(D k)` converge to `x*(Ω)` and eventually satisfy `IsAggEpsNashEquilibrium Ω f q ε (x*(D k))`
for every `ε > 0`. -/
theorem tendsto_approxGameNE_of_inscribedPolytopes
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃)
    (D : ℕ → Fin N → Set (EuclideanSpace ℝ (Fin n)))
    (hD : ∀ k i, Convex.IsInscribedPolytope (Ω i) (D k i))
    (hH : ∀ i, Tendsto (fun k ↦ Metric.hausdorffDist (D k i) (Ω i)) atTop (𝓝 0)) :
    let xΩ := aggUniqueNE Ω h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv
    let xD : ℕ → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n)) := fun k ↦
      aggUniqueNE (D k) h
        (isInscribedPolytope_subset (hD k) (fun i ↦ (h.hΩ_comp i).isClosed) h.hΩ_conv)
        (isInscribedPolytope_nonempty (hD k)) (isInscribedPolytope_isCompact (hD k))
        (isInscribedPolytope_convex (hD k))
    Tendsto xD atTop (𝓝 xΩ) ∧
      ∀ {ε : ℝ}, 0 < ε → ∀ᶠ k in atTop, IsAggEpsNashEquilibrium Ω f q ε (xD k) := by
  intro xΩ xD
  let M₀ := ‖aggPseudoGrad f q xΩ‖ +
    (c₁ + c₂ * c₃) * Metric.diam (GameTheory.piLpStrategySet Ω)
  have htend_sum : Tendsto (fun k ↦ ∑ i : Fin N, Metric.hausdorffDist (D k i) (Ω i) ^ 2)
      atTop (𝓝 0) := by
    suffices ∀ s : Finset (Fin N),
        Tendsto (fun k ↦ ∑ i ∈ s, Metric.hausdorffDist (D k i) (Ω i) ^ 2) atTop (𝓝 0) from
      this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simpa [Finset.sum_insert ha] using ((hH a).pow 2).add ih
  have htend_rad : Tendsto (fun k ↦
      Real.sqrt (2 * M₀ * Real.sqrt (∑ i : Fin N, Metric.hausdorffDist (D k i) (Ω i) ^ 2) / κ))
      atTop (𝓝 0) := by
    simpa using (((htend_sum.sqrt.const_mul (2 * M₀)).div_const κ).sqrt)
  have htend_x : Tendsto xD atTop (𝓝 xΩ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦
      norm_aggUniqueNE_sub_le_of_hausdorffDist h
        (isInscribedPolytope_subset (hD k) (fun i ↦ (h.hΩ_comp i).isClosed) h.hΩ_conv)
        (isInscribedPolytope_nonempty (hD k)) (isInscribedPolytope_isCompact (hD k))
        (isInscribedPolytope_convex (hD k)) (fun _ ↦ le_rfl)) htend_rad
  refine ⟨htend_x, fun {ε} hε ↦ ?_⟩
  have hreg_ev : ∀ i : Fin N, ∀ᶠ k in atTop, 2 * ς i * ‖xD k - xΩ‖ ≤ ε := fun i ↦ by
    have ht : Tendsto (fun k ↦ 2 * ς i * ‖xD k - xΩ‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp htend_x).const_mul (2 * ς i)
    exact ht.eventually (Iic_mem_nhds hε)
  rw [← Filter.eventually_all] at hreg_ev
  filter_upwards [hreg_ev] with k hk
  have hxD_mem : xD k ∈ GameTheory.piLpStrategySet Ω := fun i ↦
    isInscribedPolytope_subset (hD k) (fun j ↦ (h.hΩ_comp j).isClosed) h.hΩ_conv i
      ((isAggNashEquilibrium_iff.mp (aggUniqueNE_isAggNashEquilibrium h _ _ _ _)).1 i)
  refine isAggEpsNashEquilibrium_iff.mpr ⟨hxD_mem, fun i y hy ↦ ?_⟩
  have hreg := aggPayoff_regret_le_of_isAggGameAssumption h hxD_mem i hy
  linarith [hk i]

/-- Inscribed-polytope $\varepsilon$-Nash existence (Theorem `\label{t1}` combined with Lemma
`\label{l2}`): for any positive dimension `1 ≤ n` and any `ε > 0`, there exist inscribed polytopes
`D i` of `Ω i` whose unique approximate Nash equilibrium is an `ε`-Nash equilibrium of the
original game. -/
theorem exists_inscribedPolytope_isAggEpsNashEquilibrium (hn : 1 ≤ n)
    (h : IsAggGameAssumption Ω f q A ς κ c₁ c₂ c₃) {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : Fin N → Set (EuclideanSpace ℝ (Fin n)))
      (hD : ∀ i, Convex.IsInscribedPolytope (Ω i) (D i)),
      IsAggEpsNashEquilibrium Ω f q ε
        (aggUniqueNE D h
          (isInscribedPolytope_subset hD (fun i ↦ (h.hΩ_comp i).isClosed) h.hΩ_conv)
          (isInscribedPolytope_nonempty hD) (isInscribedPolytope_isCompact hD)
          (isInscribedPolytope_convex hD)) := by
  have hseq : ∀ i : Fin N, ∃ Dseq : ℕ → Set (EuclideanSpace ℝ (Fin n)),
      (∀ k, Convex.IsInscribedPolytope (Ω i) (Dseq k)) ∧
        Tendsto (fun k ↦ Metric.hausdorffDist (Dseq k) (Ω i)) atTop (𝓝 0) := fun i ↦
    exists_inscribedPolytope_tendsto_hausdorffDist hn (h.hΩ_ne i) (h.hΩ_comp i) (h.hΩ_conv i)
  choose Dseq hDseq hHseq using hseq
  obtain ⟨k, hk⟩ := (tendsto_approxGameNE_of_inscribedPolytopes h (fun k i ↦ Dseq i k)
    (fun k i ↦ hDseq i k) hHseq).2 hε |>.exists
  exact ⟨fun i ↦ Dseq i k, fun i ↦ hDseq i k, hk⟩

end AggGameTheoremOne

end TheoremOne

end Papers.arxiv_2108_12142
