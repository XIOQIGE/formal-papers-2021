module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koshiro Yamaguchi, Hiromi Yasuda, Kosei
   Tsujikawa, Takahiro Kunimine, and Jinkyu Yang, "Graph-theoretic estimation of reconfigurability
   in origami-based metamaterials", arXiv:2107.05139 (v1), https://arxiv.org/abs/2107.05139.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Data.Finset.Sum
public import Papers.arxiv_2107_05139.UnitCellGeometry

/-!
# Graph Representation, Euclidean Distance Matrices, and Phase Consistency of TMP Tessellations

This module formalizes the graph-theoretic framework and Euclidean validity criteria for
rectangular $X \times Y$ tessellations of Tachi–Miura Polyhedron (TMP) origami unit cells.

Each $X \times Y$ tessellation has $6 X Y$ face-midpoint nodes (`TessVertex X Y`), carrying an
undirected tessellation graph `tessGraph X Y` ($G = (V, E)$) and an interconnection subgraph
`interconnectGraph X Y` ($G' = (V', E')$) recording physical contacts between adjacent unit cells
along vertical, upper-right/lower-left, and lower-right/upper-left interfaces. Its adjacency matrix
`interconnectAdjMatrix X Y` ($\bm{A}$) is uniquely determined by $(X, Y)$ independently of cell
phases; for $2 \times 2$ tessellations we recover the exact 10-element vertex set $V'$ and
5-element edge set $E'$ under 1-based node numbering (`twoByTwoNodeIndex`).

Coupling $\bm{A}$ with the pairwise squared Euclidean midpoint distance matrix
`euclidDistSqMatrix` ($\bm{D}$) yields the brute-force midpoint contact criterion
`IsDistMatrixValid` ($\bm{A}_{ij} = 1 \implies \bm{D}_{ij} = 0$), alongside full segment-endpoint
boundary matching `IsFaceBoundaryValid`. Using holonomy linear independence on Type-B and Type-A
three-cell sub-triangles, we establish the 32-element three-cell library (`leftTwoLibrary`,
`rightTwoLibrary`, `threeCellLibrary`), formalize the two-cell and three-cell compatibility
examples, construct an explicit Euclidean `canonicalPlacement`, and prove the equivalence between
distance-matrix validity, three-cell library validity, full face-boundary validity, and
row-green / anti-diagonal-blue crease consistency (`IsCreaseConsistent`), culminating in the
independent crease-bit parametrization `creaseConsistentEquivBits` and `validConfigsEquivBits`.

## Main declarations

* `Papers.arxiv_2107_05139.TessConfig`, `Papers.arxiv_2107_05139.TessPlacement`,
  `Papers.arxiv_2107_05139.TessVertex`,
  `Papers.arxiv_2107_05139.card_tessVertex`: Configuration, Euclidean placement, and
  $6 X Y$-node vertex types of an $X \times Y$ TMP tessellation.
* `Papers.arxiv_2107_05139.IntraCellAdj`, `Papers.arxiv_2107_05139.InterCellContact`,
  `Papers.arxiv_2107_05139.InterCellAdj`, `Papers.arxiv_2107_05139.interconnectGraph`,
  `Papers.arxiv_2107_05139.tessGraph`, `Papers.arxiv_2107_05139.interconnectVerts`,
  `Papers.arxiv_2107_05139.interconnectAdjMatrix`: Graph $G = (V, E)$, interconnection subgraph
  $G' = (V', E')$, and adjacency matrix $\bm{A}$, with exact $2 \times 2$ verification
  `image_twoByTwoNodeIndex_interconnectVerts` and `twoByTwoInterconnectEdges_eq`.
* `Papers.arxiv_2107_05139.euclidDistSqMatrix`,
  `Papers.arxiv_2107_05139.euclidDistSqMatrix3D`, `Papers.arxiv_2107_05139.IsDistMatrixValid`,
  `Papers.arxiv_2107_05139.IsFaceBoundaryValid`: Pairwise squared Euclidean distance matrices and
  physical contact validity criteria.
* `Papers.arxiv_2107_05139.IsLeftTwoValid`, `Papers.arxiv_2107_05139.IsRightTwoValid`,
  `Papers.arxiv_2107_05139.leftTwoLibrary`, `Papers.arxiv_2107_05139.rightTwoLibrary`,
  `Papers.arxiv_2107_05139.threeCellLibrary`: Three-cell holonomy characterizations and the
  32-element three-cell library (`card_threeCellLibrary`), plus concrete two-cell and three-cell
  compatibility and incompatibility theorems.
* `Papers.arxiv_2107_05139.IsThreeCellLibraryValid`,
  `Papers.arxiv_2107_05139.IsCreaseConsistent`, `Papers.arxiv_2107_05139.canonicalPlacement`,
  `Papers.arxiv_2107_05139.isFaceBoundaryValid_iff_isCreaseConsistent`,
  `Papers.arxiv_2107_05139.isDistMatrixValid_iff_isThreeCellLibraryValid`,
  `Papers.arxiv_2107_05139.isThreeCellLibraryValid_iff_isCreaseConsistent`,
  `Papers.arxiv_2107_05139.isDistMatrixValid_iff_isFaceBoundaryValid`,
  `Papers.arxiv_2107_05139.isDistMatrixValid_iff_isCreaseConsistent`: Main geometric-combinatorial
  equivalence theorems.
* `Papers.arxiv_2107_05139.consistentConfigs`, `Papers.arxiv_2107_05139.validConfigs`,
  `Papers.arxiv_2107_05139.creaseConsistentEquivBits`,
  `Papers.arxiv_2107_05139.validConfigsEquivBits`, `Papers.arxiv_2107_05139.flipTessConfig`:
  Finite sets of valid configurations, bijection with `Y + (X + Y - 1)` independent Boolean crease
  bits, and Klein four-group symmetry lifting.

## Source correspondence

* `main.tex`, Sections 2.2 ("Graph representation of TMP
  tessellation") and 2.3 ("Combinatorial search for valid configurations"), and Figures 3
  (``), 4 (``), and 5
  (``) in `arXiv:2107.05139v1`.
* Companion Supplementary Materials `si.tex` (cited in `main.tex`
  Section 2.3 and Section 3.1), Section 1.1 ("TMP configurations search via brute-force method",
  Supplementary Note A) and Figures S1 (``) and S2
  (``) in `arXiv:2107.05139v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_05139

/-! ### 1. Tessellation vertex, configuration, and placement types -/

/-- Assignment of one of the four rigid-foldable TMP phases to each cell `(x, y)` of an
`X × Y` rectangular tessellation. -/
abbrev TessConfig (X Y : ℕ) := Fin X → Fin Y → CellPhase

/-- Assignment of a 2D cross-sectional anchor point in `EuclideanSpace ℝ (Fin 2)` to each cell
`(x, y)` of an `X × Y` rectangular tessellation. -/
abbrev TessPlacement (X Y : ℕ) := Fin X → Fin Y → EuclideanSpace ℝ (Fin 2)

/-- Graph vertex `(x, y, f)` of an `X × Y` TMP tessellation, indexing major face `f : FaceIdx` of
unit cell `(x, y)`. -/
abbrev TessVertex (X Y : ℕ) := Fin X × Fin Y × FaceIdx

/-- An `X × Y` tessellation has `|V| = 6 (X Y)` face-midpoint vertices. -/
theorem card_tessVertex (X Y : ℕ) : Fintype.card (TessVertex X Y) = 6 * (X * Y) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-! ### 2. Tessellation graph `G = (V, E)`, interconnection subgraph `G' = (V', E')`, and `2 × 2` -/

/-- Intra-cell adjacency between two faces of the same unit cell that are consecutive around the
6-face perimeter cycle `0 - 1 - 2 - 3 - 4 - 5 - 0`. -/
def IntraCellAdj {X Y : ℕ} (u v : TessVertex X Y) : Prop :=
  u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ (u.2.2 + 1 = v.2.2 ∨ v.2.2 + 1 = u.2.2)

/-- Unfolding iff for `IntraCellAdj`. -/
theorem intraCellAdj_iff {X Y : ℕ} (u v : TessVertex X Y) :
    IntraCellAdj u v ↔ u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ (u.2.2 + 1 = v.2.2 ∨ v.2.2 + 1 = u.2.2) :=
  Iff.rfl

/-- Decidability of `IntraCellAdj`. -/
instance instDecidableRelIntraCellAdj {X Y : ℕ} : DecidableRel (@IntraCellAdj X Y) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- `IntraCellAdj` is irreflexive since `f + 1 ≠ f` in `Fin 6`. -/
theorem IntraCellAdj.irrefl {X Y : ℕ} (u : TessVertex X Y) : ¬ IntraCellAdj u u := by
  have hne : ∀ f : FaceIdx, f + 1 ≠ f := by decide
  rintro ⟨_, _, h | h⟩ <;> exact hne u.2.2 h

/-- `IntraCellAdj` is symmetric. -/
theorem IntraCellAdj.symm {X Y : ℕ} {u v : TessVertex X Y} (h : IntraCellAdj u v) :
    IntraCellAdj v u :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- Oriented inter-cell face contact in an `X × Y` rectangular TMP tessellation:
1. Vertical stacking: `faceTop` (`0`) of `(x, y)` meets `faceBottom` (`3`) of `(x, y + 1)`;
2. Horizontal-right upper/lower contact: `faceUpperRight` (`1`) of `(x, y)` meets `faceLowerLeft`
   (`4`) of `(x + 1, y)`;
3. Diagonal interface contact: `faceLowerRight` (`2`) of `(x, y + 1)` meets `faceUpperLeft` (`5`)
   of `(x + 1, y)`. -/
def InterCellContact {X Y : ℕ} (u v : TessVertex X Y) : Prop :=
  (u.1 = v.1 ∧ (u.2.1 : ℕ) + 1 = (v.2.1 : ℕ) ∧ u.2.2 = faceTop ∧ v.2.2 = faceBottom) ∨
  ((u.1 : ℕ) + 1 = (v.1 : ℕ) ∧ u.2.1 = v.2.1 ∧
    u.2.2 = faceUpperRight ∧ v.2.2 = faceLowerLeft) ∨
  ((u.1 : ℕ) + 1 = (v.1 : ℕ) ∧ (v.2.1 : ℕ) + 1 = (u.2.1 : ℕ) ∧
    u.2.2 = faceLowerRight ∧ v.2.2 = faceUpperLeft)

/-- Unfolding iff for `InterCellContact`. -/
theorem interCellContact_iff {X Y : ℕ} (u v : TessVertex X Y) :
    InterCellContact u v ↔
      (u.1 = v.1 ∧ (u.2.1 : ℕ) + 1 = (v.2.1 : ℕ) ∧ u.2.2 = faceTop ∧ v.2.2 = faceBottom) ∨
      ((u.1 : ℕ) + 1 = (v.1 : ℕ) ∧ u.2.1 = v.2.1 ∧
        u.2.2 = faceUpperRight ∧ v.2.2 = faceLowerLeft) ∨
      ((u.1 : ℕ) + 1 = (v.1 : ℕ) ∧ (v.2.1 : ℕ) + 1 = (u.2.1 : ℕ) ∧
        u.2.2 = faceLowerRight ∧ v.2.2 = faceUpperLeft) :=
  Iff.rfl

/-- Decidability of `InterCellContact`. -/
instance instDecidableRelInterCellContact {X Y : ℕ} : DecidableRel (@InterCellContact X Y) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- `InterCellContact` is irreflexive because adjacent cells always differ in column or row. -/
theorem InterCellContact.irrefl {X Y : ℕ} (u : TessVertex X Y) : ¬ InterCellContact u u := by
  rintro (⟨_, h, _, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩) <;> omega

/-- Undirected inter-cell face adjacency (symmetric closure of `InterCellContact`). -/
def InterCellAdj {X Y : ℕ} (u v : TessVertex X Y) : Prop :=
  InterCellContact u v ∨ InterCellContact v u

/-- Unfolding iff for `InterCellAdj`. -/
theorem interCellAdj_iff {X Y : ℕ} (u v : TessVertex X Y) :
    InterCellAdj u v ↔ InterCellContact u v ∨ InterCellContact v u :=
  Iff.rfl

/-- Decidability of `InterCellAdj`. -/
instance instDecidableRelInterCellAdj {X Y : ℕ} : DecidableRel (@InterCellAdj X Y) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- `InterCellAdj` is irreflexive. -/
theorem InterCellAdj.irrefl {X Y : ℕ} (u : TessVertex X Y) : ¬ InterCellAdj u u := by
  rintro (h | h) <;> exact InterCellContact.irrefl u h

/-- `InterCellAdj` is symmetric. -/
theorem InterCellAdj.symm {X Y : ℕ} {u v : TessVertex X Y} (h : InterCellAdj u v) :
    InterCellAdj v u :=
  Or.symm h

/-- Interconnection simple graph $G' = (V, E')$ on `TessVertex X Y` whose edges record physical
adjoining of faces between neighboring TMP unit cells. -/
def interconnectGraph (X Y : ℕ) : SimpleGraph (TessVertex X Y) where
  Adj := InterCellAdj
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨InterCellAdj.irrefl⟩

@[simp]
theorem interconnectGraph_adj {X Y : ℕ} (u v : TessVertex X Y) :
    (interconnectGraph X Y).Adj u v ↔ InterCellAdj u v :=
  Iff.rfl

/-- Decidable adjacency instance on `interconnectGraph X Y`. -/
instance instDecidableRelInterconnectGraphAdj (X Y : ℕ) :
    DecidableRel (interconnectGraph X Y).Adj :=
  instDecidableRelInterCellAdj

/-- Full tessellation simple graph $G = (V, E)$ combining intra-cell perimeter connections and
inter-cell face contacts. -/
def tessGraph (X Y : ℕ) : SimpleGraph (TessVertex X Y) where
  Adj u v := IntraCellAdj u v ∨ InterCellAdj u v
  symm := ⟨fun _ _ h ↦ Or.elim h (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr h2.symm)⟩
  loopless := ⟨fun u h ↦ Or.elim h (IntraCellAdj.irrefl u) (InterCellAdj.irrefl u)⟩

@[simp]
theorem tessGraph_adj {X Y : ℕ} (u v : TessVertex X Y) :
    (tessGraph X Y).Adj u v ↔ IntraCellAdj u v ∨ InterCellAdj u v :=
  Iff.rfl

/-- Decidable adjacency instance on `tessGraph X Y`. -/
instance instDecidableRelTessGraphAdj (X Y : ℕ) :
    DecidableRel (tessGraph X Y).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- The interconnection graph $G'$ is a spanning subgraph of the full tessellation graph $G$. -/
theorem interconnectGraph_le_tessGraph (X Y : ℕ) : interconnectGraph X Y ≤ tessGraph X Y :=
  fun _ _ h ↦ Or.inr h

/-- Active interconnection vertex subset $V' \subseteq V$ consisting of all face nodes incident to
at least one inter-cell contact edge in $G'$. -/
def interconnectVerts (X Y : ℕ) : Finset (TessVertex X Y) :=
  Finset.univ.filter fun u ↦ ∃ v, (interconnectGraph X Y).Adj u v

@[simp]
theorem mem_interconnectVerts_iff {X Y : ℕ} (u : TessVertex X Y) :
    u ∈ interconnectVerts X Y ↔ ∃ v, (interconnectGraph X Y).Adj u v := by
  simp [interconnectVerts]

/-- Real $|V| \times |V|$ adjacency matrix $\bm{A}$ of the interconnection graph $G'$, uniquely
determined by the tessellation dimensions $(X, Y)$ independently of unit-cell phases. -/
noncomputable def interconnectAdjMatrix (X Y : ℕ) :
    Matrix (TessVertex X Y) (TessVertex X Y) ℝ :=
  (interconnectGraph X Y).adjMatrix ℝ

/-- Unfolding formula for `interconnectAdjMatrix`. -/
theorem interconnectAdjMatrix_def (X Y : ℕ) :
    interconnectAdjMatrix X Y = (interconnectGraph X Y).adjMatrix ℝ :=
  rfl

/-- Entrywise `0`/`1` formula for `interconnectAdjMatrix`. -/
theorem interconnectAdjMatrix_apply {X Y : ℕ} (u v : TessVertex X Y) :
    interconnectAdjMatrix X Y u v = if (interconnectGraph X Y).Adj u v then 1 else 0 :=
  rfl

/-- An entry of $\bm{A}$ equals $1$ if and only if the two face nodes are adjacent in $G'$. -/
@[simp]
theorem interconnectAdjMatrix_eq_one_iff {X Y : ℕ} (u v : TessVertex X Y) :
    interconnectAdjMatrix X Y u v = 1 ↔ (interconnectGraph X Y).Adj u v := by
  simp [interconnectAdjMatrix_apply]

/-- An entry of $\bm{A}$ equals $0$ if and only if the two face nodes are not adjacent in $G'$. -/
@[simp]
theorem interconnectAdjMatrix_eq_zero_iff {X Y : ℕ} (u v : TessVertex X Y) :
    interconnectAdjMatrix X Y u v = 0 ↔ ¬ (interconnectGraph X Y).Adj u v := by
  simp [interconnectAdjMatrix_apply]

/-- Symmetry of the interconnection adjacency matrix $\bm{A}$. -/
theorem isSymm_interconnectAdjMatrix (X Y : ℕ) : (interconnectAdjMatrix X Y).IsSymm :=
  (interconnectGraph X Y).isSymm_adjMatrix

/-- Every diagonal entry of the interconnection adjacency matrix $\bm{A}$ vanishes. -/
@[simp]
theorem interconnectAdjMatrix_diag {X Y : ℕ} (u : TessVertex X Y) :
    interconnectAdjMatrix X Y u u = 0 := by
  simp

/-- 1-based global node numbering `{1, ..., 24}` of the `2 × 2` TMP tessellation, ordering unit
cells bottom-left `(0, 0)`, bottom-right `(1, 0)`, top-left `(0, 1)`, top-right `(1, 1)` and local
faces `1..6` (`0..5`). -/
def twoByTwoNodeIndex (u : TessVertex 2 2) : ℕ :=
  (u.2.1 : ℕ) * 12 + (u.1 : ℕ) * 6 + (u.2.2 : ℕ) + 1

/-- Unfolding formula for `twoByTwoNodeIndex`. -/
theorem twoByTwoNodeIndex_def (u : TessVertex 2 2) :
    twoByTwoNodeIndex u = (u.2.1 : ℕ) * 12 + (u.1 : ℕ) * 6 + (u.2.2 : ℕ) + 1 :=
  rfl

/-- Every `2 × 2` node index lies in `Finset.Icc 1 24`. -/
theorem twoByTwoNodeIndex_mem_Icc (u : TessVertex 2 2) :
    twoByTwoNodeIndex u ∈ Finset.Icc 1 24 := by
  rw [Finset.mem_Icc, twoByTwoNodeIndex_def]
  have hx := u.1.isLt
  have hy := u.2.1.isLt
  have hf := u.2.2.isLt
  omega

/-- `twoByTwoNodeIndex` is injective on `TessVertex 2 2`. -/
theorem twoByTwoNodeIndex_injective : Function.Injective twoByTwoNodeIndex := by
  rintro ⟨x₁, y₁, f₁⟩ ⟨x₂, y₂, f₂⟩ h
  simp only [twoByTwoNodeIndex_def] at h
  have hx₁ := x₁.isLt; have hy₁ := y₁.isLt; have hf₁ := f₁.isLt
  have hx₂ := x₂.isLt; have hy₂ := y₂.isLt; have hf₂ := f₂.isLt
  ext <;> dsimp only <;> omega

/-- Exact classification of the five oriented inter-cell contacts in a `2 × 2` TMP tessellation. -/
theorem interCellContact_twoByTwo_iff (u v : TessVertex 2 2) :
    InterCellContact u v ↔
      (u = (0, 0, faceTop) ∧ v = (0, 1, faceBottom)) ∨
      (u = (1, 0, faceTop) ∧ v = (1, 1, faceBottom)) ∨
      (u = (0, 0, faceUpperRight) ∧ v = (1, 0, faceLowerLeft)) ∨
      (u = (0, 1, faceUpperRight) ∧ v = (1, 1, faceLowerLeft)) ∨
      (u = (0, 1, faceLowerRight) ∧ v = (1, 0, faceUpperLeft)) := by
  constructor
  · rcases u with ⟨x₁, y₁, f₁⟩
    rcases v with ⟨x₂, y₂, f₂⟩
    rintro (⟨hx, hy, rfl, rfl⟩ | ⟨hx, hy, rfl, rfl⟩ | ⟨hx, hy, rfl, rfl⟩)
    · dsimp only at hx hy
      subst hx
      have hy0 : y₁ = 0 := Fin.ext (by have := y₂.isLt; omega)
      have hy1 : y₂ = 1 := Fin.ext (by have := y₂.isLt; omega)
      subst hy0 hy1
      fin_cases x₁ <;> simp
    · dsimp only at hx hy
      subst hy
      have hx0 : x₁ = 0 := Fin.ext (by have := x₂.isLt; omega)
      have hx1 : x₂ = 1 := Fin.ext (by have := x₂.isLt; omega)
      subst hx0 hx1
      fin_cases y₁ <;> simp
    · dsimp only at hx hy
      have hx0 : x₁ = 0 := Fin.ext (by have := x₂.isLt; omega)
      have hx1 : x₂ = 1 := Fin.ext (by have := x₂.isLt; omega)
      have hy1 : y₁ = 1 := Fin.ext (by have := y₁.isLt; omega)
      have hy0 : y₂ = 0 := Fin.ext (by have := y₁.isLt; omega)
      subst hx0 hx1 hy1 hy0
      simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- Verbatim `2 × 2` interconnection vertex set $V' = \{1, 2, 7, 11, 12, 14, 15, 16, 22, 23\}$. -/
theorem image_twoByTwoNodeIndex_interconnectVerts :
    (interconnectVerts 2 2).image twoByTwoNodeIndex =
      ({1, 2, 7, 11, 12, 14, 15, 16, 22, 23} : Finset ℕ) := by
  have hverts : interconnectVerts 2 2 =
      {(0, 0, faceTop), (0, 0, faceUpperRight), (1, 0, faceTop), (1, 0, faceLowerLeft),
       (1, 0, faceUpperLeft), (0, 1, faceUpperRight), (0, 1, faceLowerRight), (0, 1, faceBottom),
       (1, 1, faceBottom), (1, 1, faceLowerLeft)} := by
    ext u
    rw [mem_interconnectVerts_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨v, hadj⟩
      rw [interconnectGraph_adj, InterCellAdj, interCellContact_twoByTwo_iff,
        interCellContact_twoByTwo_iff] at hadj
      rcases hadj with (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) |
          (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩) <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨(0, 1, faceBottom), by decide⟩
      · exact ⟨(1, 0, faceLowerLeft), by decide⟩
      · exact ⟨(1, 1, faceBottom), by decide⟩
      · exact ⟨(0, 0, faceUpperRight), by decide⟩
      · exact ⟨(0, 1, faceLowerRight), by decide⟩
      · exact ⟨(1, 1, faceLowerLeft), by decide⟩
      · exact ⟨(1, 0, faceUpperLeft), by decide⟩
      · exact ⟨(0, 0, faceTop), by decide⟩
      · exact ⟨(1, 0, faceTop), by decide⟩
      · exact ⟨(0, 1, faceUpperRight), by decide⟩
  rw [hverts]
  decide

/-- Ordered node-index pairs `(i, j)` (`i < j`) connected by an edge in `interconnectGraph 2 2`. -/
def twoByTwoInterconnectEdges : Finset (ℕ × ℕ) :=
  ((interconnectVerts 2 2 ×ˢ interconnectVerts 2 2).filter fun p ↦
    twoByTwoNodeIndex p.1 < twoByTwoNodeIndex p.2 ∧
      (interconnectGraph 2 2).Adj p.1 p.2).image
    fun p ↦ (twoByTwoNodeIndex p.1, twoByTwoNodeIndex p.2)

/-- Verbatim `2 × 2` interconnection edge set
$E' = \{(1, 16), (2, 11), (7, 22), (12, 15), (14, 23)\}$. -/
theorem twoByTwoInterconnectEdges_eq :
    twoByTwoInterconnectEdges =
      ({(1, 16), (2, 11), (7, 22), (12, 15), (14, 23)} : Finset (ℕ × ℕ)) := by
  ext ⟨i, j⟩
  simp only [twoByTwoInterconnectEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨_, hlt, hadj⟩, rfl, rfl⟩
    rw [interconnectGraph_adj, InterCellAdj, interCellContact_twoByTwo_iff,
      interCellContact_twoByTwo_iff] at hadj
    rcases hadj with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp [twoByTwoNodeIndex] at hlt ⊢
  · have hpair : ∀ u v : TessVertex 2 2,
        (interconnectGraph 2 2).Adj u v → twoByTwoNodeIndex u < twoByTwoNodeIndex v →
        ∃ p : TessVertex 2 2 × TessVertex 2 2,
          ((p.1 ∈ interconnectVerts 2 2 ∧ p.2 ∈ interconnectVerts 2 2) ∧
            twoByTwoNodeIndex p.1 < twoByTwoNodeIndex p.2 ∧
            (interconnectGraph 2 2).Adj p.1 p.2) ∧
          twoByTwoNodeIndex p.1 = twoByTwoNodeIndex u ∧
          twoByTwoNodeIndex p.2 = twoByTwoNodeIndex v :=
      fun u v h hlt ↦ ⟨(u, v), ⟨⟨(mem_interconnectVerts_iff u).mpr ⟨v, h⟩,
        (mem_interconnectVerts_iff v).mpr ⟨u, h.symm⟩⟩, hlt, h⟩, rfl, rfl⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hpair (0, 0, faceTop) (0, 1, faceBottom) (by decide) (by decide)
    · exact hpair (0, 0, faceUpperRight) (1, 0, faceLowerLeft) (by decide) (by decide)
    · exact hpair (1, 0, faceTop) (1, 1, faceBottom) (by decide) (by decide)
    · exact hpair (1, 0, faceUpperLeft) (0, 1, faceLowerRight) (by decide) (by decide)
    · exact hpair (0, 1, faceUpperRight) (1, 1, faceLowerLeft) (by decide) (by decide)

/-! ### 3. Euclidean squared-distance matrix and physical validity -/

/-- Pairwise squared Euclidean distance matrix $\bm{D}_{uv} = \|\bm{x}_u - \bm{x}_v\|^2$ between 2D
cross-section face midpoints under placement `pos` and phase configuration `cfg`. -/
noncomputable def euclidDistSqMatrix (P : TMPParams) {X Y : ℕ}
    (pos : TessPlacement X Y) (cfg : TessConfig X Y) :
    Matrix (TessVertex X Y) (TessVertex X Y) ℝ :=
  Matrix.of fun u v ↦
    ‖faceMidpoint P (pos u.1 u.2.1) (cfg u.1 u.2.1) u.2.2 -
      faceMidpoint P (pos v.1 v.2.1) (cfg v.1 v.2.1) v.2.2‖ ^ 2

/-- Pairwise squared Euclidean distance matrix between extruded 3D mid-depth face midpoints in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def euclidDistSqMatrix3D (P : TMPParams) {X Y : ℕ}
    (pos : TessPlacement X Y) (cfg : TessConfig X Y) :
    Matrix (TessVertex X Y) (TessVertex X Y) ℝ :=
  Matrix.of fun u v ↦
    ‖faceMidpoint3D P (pos u.1 u.2.1) (cfg u.1 u.2.1) u.2.2 -
      faceMidpoint3D P (pos v.1 v.2.1) (cfg v.1 v.2.1) v.2.2‖ ^ 2

@[simp]
theorem euclidDistSqMatrix_apply (P : TMPParams) {X Y : ℕ}
    (pos : TessPlacement X Y) (cfg : TessConfig X Y) (u v : TessVertex X Y) :
    euclidDistSqMatrix P pos cfg u v =
      ‖faceMidpoint P (pos u.1 u.2.1) (cfg u.1 u.2.1) u.2.2 -
        faceMidpoint P (pos v.1 v.2.1) (cfg v.1 v.2.1) v.2.2‖ ^ 2 :=
  rfl

@[simp]
theorem euclidDistSqMatrix3D_apply (P : TMPParams) {X Y : ℕ}
    (pos : TessPlacement X Y) (cfg : TessConfig X Y) (u v : TessVertex X Y) :
    euclidDistSqMatrix3D P pos cfg u v =
      ‖faceMidpoint3D P (pos u.1 u.2.1) (cfg u.1 u.2.1) u.2.2 -
        faceMidpoint3D P (pos v.1 v.2.1) (cfg v.1 v.2.1) v.2.2‖ ^ 2 :=
  rfl

/-- Isometric equality between the 3D mid-depth squared-distance matrix and the 2D cross-section
squared-distance matrix. -/
@[simp]
theorem euclidDistSqMatrix3D_eq (P : TMPParams) {X Y : ℕ}
    (pos : TessPlacement X Y) (cfg : TessConfig X Y) :
    euclidDistSqMatrix3D P pos cfg = euclidDistSqMatrix P pos cfg := by
  ext u v
  exact dist_sq_faceMidpoint3D_eq P _ _ _ _ _ _

/-- Symmetry of `euclidDistSqMatrix`. -/
theorem isSymm_euclidDistSqMatrix (P : TMPParams) {X Y : ℕ}
    (pos : TessPlacement X Y) (cfg : TessConfig X Y) :
    (euclidDistSqMatrix P pos cfg).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, euclidDistSqMatrix_apply]
  rw [norm_sub_rev]

/-- Nonnegativity of all entries of `euclidDistSqMatrix`. -/
theorem euclidDistSqMatrix_nonneg (P : TMPParams) {X Y : ℕ}
    (pos : TessPlacement X Y) (cfg : TessConfig X Y) (u v : TessVertex X Y) :
    0 ≤ euclidDistSqMatrix P pos cfg u v :=
  sq_nonneg _

/-- Zero diagonal of `euclidDistSqMatrix`. -/
theorem euclidDistSqMatrix_diag (P : TMPParams) {X Y : ℕ}
    (pos : TessPlacement X Y) (cfg : TessConfig X Y) (u : TessVertex X Y) :
    euclidDistSqMatrix P pos cfg u u = 0 := by
  simp

/-- Brute-force distance-matrix validity criterion ($\bm{A}_{uv} = 1 \implies \bm{D}_{uv} = 0$):
there exists a planar cell placement `pos` under which every logically connected face pair in $G'$
has coinciding face midpoints. -/
def IsDistMatrixValid (P : TMPParams) {X Y : ℕ} (cfg : TessConfig X Y) : Prop :=
  ∃ pos : TessPlacement X Y, ∀ u v : TessVertex X Y,
    interconnectAdjMatrix X Y u v = 1 → euclidDistSqMatrix P pos cfg u v = 0

/-- Unfolding iff for `IsDistMatrixValid`. -/
theorem isDistMatrixValid_iff_exists (P : TMPParams) {X Y : ℕ} (cfg : TessConfig X Y) :
    IsDistMatrixValid P cfg ↔
      ∃ pos : TessPlacement X Y, ∀ u v : TessVertex X Y,
        interconnectAdjMatrix X Y u v = 1 → euclidDistSqMatrix P pos cfg u v = 0 :=
  Iff.rfl

/-- Full Euclidean face-boundary compatibility: there exists a planar cell placement `pos` under
which every adjoined face pair in $G'$ shares both starting and ending face vertices. -/
def IsFaceBoundaryValid (P : TMPParams) {X Y : ℕ} (cfg : TessConfig X Y) : Prop :=
  ∃ pos : TessPlacement X Y, ∀ u v : TessVertex X Y,
    (interconnectGraph X Y).Adj u v →
      faceStart P (pos u.1 u.2.1) (cfg u.1 u.2.1) u.2.2 =
        faceStart P (pos v.1 v.2.1) (cfg v.1 v.2.1) v.2.2 ∧
      faceEnd P (pos u.1 u.2.1) (cfg u.1 u.2.1) u.2.2 =
        faceEnd P (pos v.1 v.2.1) (cfg v.1 v.2.1) v.2.2

/-- Unfolding iff for `IsFaceBoundaryValid`. -/
theorem isFaceBoundaryValid_iff_exists (P : TMPParams) {X Y : ℕ} (cfg : TessConfig X Y) :
    IsFaceBoundaryValid P cfg ↔
      ∃ pos : TessPlacement X Y, ∀ u v : TessVertex X Y,
        (interconnectGraph X Y).Adj u v →
          faceStart P (pos u.1 u.2.1) (cfg u.1 u.2.1) u.2.2 =
            faceStart P (pos v.1 v.2.1) (cfg v.1 v.2.1) v.2.2 ∧
          faceEnd P (pos u.1 u.2.1) (cfg u.1 u.2.1) u.2.2 =
            faceEnd P (pos v.1 v.2.1) (cfg v.1 v.2.1) v.2.2 :=
  Iff.rfl

/-- Full face-boundary matching implies midpoint distance-matrix validity. -/
theorem IsFaceBoundaryValid.isDistMatrixValid {P : TMPParams} {X Y : ℕ} {cfg : TessConfig X Y}
    (h : IsFaceBoundaryValid P cfg) : IsDistMatrixValid P cfg := by
  rcases h with ⟨pos, hpos⟩
  refine ⟨pos, fun u v hadj ↦ ?_⟩
  rw [interconnectAdjMatrix_eq_one_iff] at hadj
  rcases hpos u v hadj with ⟨hs, he⟩
  simp only [euclidDistSqMatrix_apply, faceMidpoint_eq_half_smul_faceStart_add_faceEnd, hs, he,
    sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

/-! ### 4. 32-element three-cell library and concrete attachment validity -/

/-- Euclidean midpoint-contact validity for a Type-B three-cell sub-triangle `(c_bl, c_tl, c_r)`
having two stacked cells `(c_bl, c_tl)` on the left and one cell `c_r` on the lower right. -/
def IsLeftTwoValid (P : TMPParams) (t : CellPhase × CellPhase × CellPhase) : Prop :=
  ∃ p_bl p_tl p_r : EuclideanSpace ℝ (Fin 2),
    faceMidpoint P p_bl t.1 faceTop = faceMidpoint P p_tl t.2.1 faceBottom ∧
    faceMidpoint P p_bl t.1 faceUpperRight = faceMidpoint P p_r t.2.2 faceLowerLeft ∧
    faceMidpoint P p_tl t.2.1 faceLowerRight = faceMidpoint P p_r t.2.2 faceUpperLeft

/-- Euclidean midpoint-contact validity for a Type-A three-cell sub-triangle `(c_l, c_br, c_tr)`
having one cell `c_l` on the upper left and two stacked cells `(c_br, c_tr)` on the right. -/
def IsRightTwoValid (P : TMPParams) (t : CellPhase × CellPhase × CellPhase) : Prop :=
  ∃ p_l p_br p_tr : EuclideanSpace ℝ (Fin 2),
    faceMidpoint P p_br t.2.1 faceTop = faceMidpoint P p_tr t.2.2 faceBottom ∧
    faceMidpoint P p_l t.1 faceLowerRight = faceMidpoint P p_br t.2.1 faceUpperLeft ∧
    faceMidpoint P p_l t.1 faceUpperRight = faceMidpoint P p_tr t.2.2 faceLowerLeft

/-- Holonomy characterization of Type-B three-cell midpoint validity: `(c_bl, c_tl, c_r)` admits
matching midpoints if and only if `c_bl` and `c_r` share the same green openness and `c_tl` and
`c_r` share the same blue openness. -/
theorem isLeftTwoValid_iff (P : TMPParams) (c_bl c_tl c_r : CellPhase) :
    IsLeftTwoValid P (c_bl, c_tl, c_r) ↔
      c_bl.greenOpen = c_r.greenOpen ∧ c_tl.blueOpen = c_r.blueOpen := by
  constructor
  · rintro ⟨p_bl, p_tl, p_r, h1, h2, h3⟩
    simp only [faceMidpoint_zero, faceMidpoint_three, faceMidpoint_one, faceMidpoint_four,
      faceMidpoint_two, faceMidpoint_five] at h1 h2 h3
    have hloop :
        (1 / 2 : ℝ) • (greenVec P c_bl.greenOpen - greenVec P c_r.greenOpen) +
          (1 / 2 : ℝ) • (blueVec P c_tl.blueOpen - blueVec P c_r.blueOpen) = 0 := by
      ext i
      have h1i := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) h1
      have h2i := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) h2
      have h3i := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) h3
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul] at h1i h2i h3i ⊢
      linarith
    exact (half_smul_greenVec_sub_add_blueVec_sub_eq_zero_iff P _ _ _ _).mp hloop
  · rintro ⟨hg, hb⟩
    refine ⟨0, greenVec P c_bl.greenOpen + blueVec P c_bl.blueOpen,
      horizVec P + blueVec P c_bl.blueOpen, ?_, ?_, ?_⟩
    · simp
    · simp [hg]
    · simp only [faceMidpoint_two, faceMidpoint_five, hb, ← hg]
      abel

/-- Holonomy characterization of Type-A three-cell midpoint validity: `(c_l, c_br, c_tr)` admits
matching midpoints if and only if `c_l` and `c_br` share the same blue openness and `c_l` and
`c_tr` share the same green openness. -/
theorem isRightTwoValid_iff (P : TMPParams) (c_l c_br c_tr : CellPhase) :
    IsRightTwoValid P (c_l, c_br, c_tr) ↔
      c_l.blueOpen = c_br.blueOpen ∧ c_l.greenOpen = c_tr.greenOpen := by
  constructor
  · rintro ⟨p_l, p_br, p_tr, h1, h2, h3⟩
    simp only [faceMidpoint_zero, faceMidpoint_three, faceMidpoint_two, faceMidpoint_five,
      faceMidpoint_one, faceMidpoint_four] at h1 h2 h3
    have hloop :
        (1 / 2 : ℝ) • (greenVec P c_l.greenOpen - greenVec P c_tr.greenOpen) +
          (1 / 2 : ℝ) • (blueVec P c_l.blueOpen - blueVec P c_br.blueOpen) = 0 := by
      ext i
      have h1i := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) h1
      have h2i := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) h2
      have h3i := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) h3
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul] at h1i h2i h3i ⊢
      linarith
    have hflags := (half_smul_greenVec_sub_add_blueVec_sub_eq_zero_iff P _ _ _ _).mp hloop
    exact ⟨hflags.2, hflags.1⟩
  · rintro ⟨hb, hg⟩
    refine ⟨0, horizVec P - greenVec P c_br.greenOpen,
      horizVec P + blueVec P c_br.blueOpen, ?_, ?_, ?_⟩
    · simp only [faceMidpoint_zero, faceMidpoint_three]
      abel
    · simp [hb]
    · simp [hb, hg]

/-- The 16 valid Type-B three-cell configurations `(c_bl, c_tl, c_r)` having two cells on the
left. -/
def leftTwoLibrary : Finset (CellPhase × CellPhase × CellPhase) :=
  Finset.univ.filter fun t ↦ t.1.greenOpen = t.2.2.greenOpen ∧ t.2.1.blueOpen = t.2.2.blueOpen

/-- The 16 valid Type-A three-cell configurations `(c_l, c_br, c_tr)` having two cells on the
right. -/
def rightTwoLibrary : Finset (CellPhase × CellPhase × CellPhase) :=
  Finset.univ.filter fun t ↦ t.1.blueOpen = t.2.1.blueOpen ∧ t.1.greenOpen = t.2.2.greenOpen

/-- Combined 32-element library of valid three-cell TMP sub-configurations (disjoint union of the
16 Type-B and 16 Type-A configurations). -/
def threeCellLibrary :
    Finset ((CellPhase × CellPhase × CellPhase) ⊕ (CellPhase × CellPhase × CellPhase)) :=
  leftTwoLibrary.disjSum rightTwoLibrary

@[simp]
theorem mem_leftTwoLibrary_iff (t : CellPhase × CellPhase × CellPhase) :
    t ∈ leftTwoLibrary ↔ t.1.greenOpen = t.2.2.greenOpen ∧ t.2.1.blueOpen = t.2.2.blueOpen := by
  simp [leftTwoLibrary]

@[simp]
theorem mem_rightTwoLibrary_iff (t : CellPhase × CellPhase × CellPhase) :
    t ∈ rightTwoLibrary ↔ t.1.blueOpen = t.2.1.blueOpen ∧ t.1.greenOpen = t.2.2.greenOpen := by
  simp [rightTwoLibrary]

/-- Parameter-free membership equivalence for `leftTwoLibrary`. -/
theorem isLeftTwoValid_iff_mem_leftTwoLibrary (P : TMPParams)
    (t : CellPhase × CellPhase × CellPhase) :
    IsLeftTwoValid P t ↔ t ∈ leftTwoLibrary := by
  rcases t with ⟨c_bl, c_tl, c_r⟩
  rw [isLeftTwoValid_iff, mem_leftTwoLibrary_iff]

/-- Parameter-free membership equivalence for `rightTwoLibrary`. -/
theorem isRightTwoValid_iff_mem_rightTwoLibrary (P : TMPParams)
    (t : CellPhase × CellPhase × CellPhase) :
    IsRightTwoValid P t ↔ t ∈ rightTwoLibrary := by
  rcases t with ⟨c_l, c_br, c_tr⟩
  rw [isRightTwoValid_iff, mem_rightTwoLibrary_iff]

/-- There are exactly 16 valid Type-B three-cell configurations. -/
@[simp]
theorem card_leftTwoLibrary : leftTwoLibrary.card = 16 := by
  decide

/-- There are exactly 16 valid Type-A three-cell configurations. -/
@[simp]
theorem card_rightTwoLibrary : rightTwoLibrary.card = 16 := by
  decide

/-- The complete three-cell TMP library contains exactly 32 valid configurations. -/
@[simp]
theorem card_threeCellLibrary : threeCellLibrary.card = 32 := by
  rw [threeCellLibrary, Finset.card_disjSum, card_leftTwoLibrary, card_rightTwoLibrary]

/-- Horizontal `2 × 1` two-cell configuration assigning `c₀` to `(0, 0)` and `c₁` to `(1, 0)`. -/
def twoCellConfig (c₀ c₁ : CellPhase) : TessConfig 2 1 :=
  fun x _ ↦ if x = 0 then c₀ else c₁

@[simp] theorem twoCellConfig_zero (c₀ c₁ : CellPhase) (y : Fin 1) :
    twoCellConfig c₀ c₁ 0 y = c₀ := rfl
@[simp] theorem twoCellConfig_one (c₀ c₁ : CellPhase) (y : Fin 1) :
    twoCellConfig c₀ c₁ 1 y = c₁ := rfl

private lemma interconnectGraph_two_one_adj (u v : TessVertex 2 1)
    (hadj : (interconnectGraph 2 1).Adj u v) :
    (u = (0, 0, faceUpperRight) ∧ v = (1, 0, faceLowerLeft)) ∨
      (u = (1, 0, faceLowerLeft) ∧ v = (0, 0, faceUpperRight)) := by
  rcases u with ⟨x₁, y₁, f₁⟩
  rcases v with ⟨x₂, y₂, f₂⟩
  have hy0 : y₁ = 0 := Subsingleton.elim y₁ 0
  have hy0' : y₂ = 0 := Subsingleton.elim y₂ 0
  subst hy0 hy0'
  rcases hadj with (⟨_, hy, _, _⟩ | ⟨hx, _, rfl, rfl⟩ | ⟨_, hy, _, _⟩) |
      (⟨_, hy, _, _⟩ | ⟨hx, _, rfl, rfl⟩ | ⟨_, hy, _, _⟩)
  · dsimp only at hy; omega
  · dsimp only at hx
    have hx0 : x₁ = 0 := Fin.ext (by have := x₂.isLt; omega)
    have hx1 : x₂ = 1 := Fin.ext (by have := x₂.isLt; omega)
    subst hx0 hx1
    exact Or.inl ⟨rfl, rfl⟩
  · dsimp only at hy; omega
  · dsimp only at hy; omega
  · dsimp only at hx
    have hx0 : x₂ = 0 := Fin.ext (by have := x₁.isLt; omega)
    have hx1 : x₁ = 1 := Fin.ext (by have := x₁.isLt; omega)
    subst hx0 hx1
    exact Or.inr ⟨rfl, rfl⟩
  · dsimp only at hy; omega

/-- Full face-boundary validity of a `2 × 1` two-cell configuration holds if and only if both cells
have the same green crease openness. -/
theorem isFaceBoundaryValid_twoCellConfig_iff (P : TMPParams) (c₀ c₁ : CellPhase) :
    IsFaceBoundaryValid P (twoCellConfig c₀ c₁) ↔ c₀.greenOpen = c₁.greenOpen := by
  constructor
  · rintro ⟨pos, hpos⟩
    have hadj : (interconnectGraph 2 1).Adj (0, 0, faceUpperRight) (1, 0, faceLowerLeft) :=
      by decide
    rcases hpos _ _ hadj with ⟨hs, he⟩
    rw [faceEnd_def, faceEnd_def, hs, add_right_inj] at he
    simpa only [faceDirVec_one, faceDirVec_four, twoCellConfig_zero, twoCellConfig_one,
      greenVec_eq_iff] using he
  · intro hg
    refine ⟨fun x _ ↦ if x = 0 then 0 else horizVec P + blueVec P c₀.blueOpen, fun u v hadj ↦ ?_⟩
    rcases interconnectGraph_two_one_adj u v hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [faceEnd_def, hg]

/-- Attaching `.tmp` to `.tmp` in a `2 × 1` tessellation produces a geometrically valid boundary
attachment. -/
theorem isFaceBoundaryValid_twoCellConfig_tmp_tmp (P : TMPParams) :
    IsFaceBoundaryValid P (twoCellConfig .tmp .tmp) :=
  (isFaceBoundaryValid_twoCellConfig_iff P .tmp .tmp).mpr rfl

/-- Attaching `.otPlus` to `.tmp` in a `2 × 1` tessellation produces a geometrically valid boundary
attachment. -/
theorem isFaceBoundaryValid_twoCellConfig_tmp_otPlus (P : TMPParams) :
    IsFaceBoundaryValid P (twoCellConfig .tmp .otPlus) :=
  (isFaceBoundaryValid_twoCellConfig_iff P .tmp .otPlus).mpr rfl

/-- Attaching `.otMinus` to the upper-right side of `.tmp` in a `2 × 1` tessellation violates full
face-boundary matching because the green crease is open on `.tmp` and folded flat on `.otMinus`. -/
theorem not_isFaceBoundaryValid_twoCellConfig_tmp_otMinus (P : TMPParams) :
    ¬ IsFaceBoundaryValid P (twoCellConfig .tmp .otMinus) := by
  rw [isFaceBoundaryValid_twoCellConfig_iff]
  decide

/-- Sharpness of `2 ≤ Y` for midpoint-only distance matrices: on a single-row `2 × 1` tessellation
with no vertical neighbor to close a three-cell holonomy loop, `(0, 0) = .tmp, (1, 0) = .otMinus`
still admits a placement matching the single pair of interface midpoints (`IsDistMatrixValid P`). -/
theorem isDistMatrixValid_twoCellConfig_tmp_otMinus (P : TMPParams) :
    IsDistMatrixValid P (twoCellConfig .tmp .otMinus) := by
  refine ⟨fun x _ ↦ if x = 0 then 0 else
      horizVec P + blueVec P true + (1 / 2 : ℝ) • (greenVec P true - greenVec P false),
    fun u v hadj ↦ ?_⟩
  rw [interconnectAdjMatrix_eq_one_iff] at hadj
  rcases interconnectGraph_two_one_adj u v hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [euclidDistSqMatrix_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero,
      twoCellConfig_zero, twoCellConfig_one, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, faceMidpoint_one, faceMidpoint_four, CellPhase.blueOpen_tmp,
      CellPhase.greenOpen_tmp, CellPhase.greenOpen_otMinus]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    ring

/-- Three-cell attachment to a diagonal pair of `.tmp` cells (`c_bl = .tmp`, `c_r = .tmp`) is valid
if and only if the upper-left cell `c_tl` is `.tmp` or `.otMinus`. -/
theorem isLeftTwoValid_tmp_iff (P : TMPParams) (c_tl : CellPhase) :
    IsLeftTwoValid P (.tmp, c_tl, .tmp) ↔ c_tl = .tmp ∨ c_tl = .otMinus := by
  rw [isLeftTwoValid_iff]
  cases c_tl <;> decide

/-- Attaching `.tmp` at `(0, 1)` to two `.tmp` cells at `(0, 0)` and `(1, 0)` is valid. -/
theorem isLeftTwoValid_tmp_tmp_tmp (P : TMPParams) :
    IsLeftTwoValid P (.tmp, .tmp, .tmp) :=
  (isLeftTwoValid_tmp_iff P .tmp).mpr (Or.inl rfl)

/-- Attaching `.otMinus` at `(0, 1)` to two `.tmp` cells at `(0, 0)` and `(1, 0)` is valid. -/
theorem isLeftTwoValid_tmp_otMinus_tmp (P : TMPParams) :
    IsLeftTwoValid P (.tmp, .otMinus, .tmp) :=
  (isLeftTwoValid_tmp_iff P .otMinus).mpr (Or.inr rfl)

/-- Attaching `.otPlus` at `(0, 1)` to two `.tmp` cells at `(0, 0)` and `(1, 0)` is geometrically
invalid. -/
theorem not_isLeftTwoValid_tmp_otPlus_tmp (P : TMPParams) :
    ¬ IsLeftTwoValid P (.tmp, .otPlus, .tmp) := by
  rw [isLeftTwoValid_tmp_iff]
  decide

/-! ### 5. Main equivalence theorems and crease-bit parametrization -/

/-- Three-cell library validity on an `X × Y` tessellation: every `2 × 2` local cell block has its
Type-B sub-triple `((x, y), (x, y + 1), (x + 1, y))` in `leftTwoLibrary` and its Type-A sub-triple
`((x, y + 1), (x + 1, y), (x + 1, y + 1))` in `rightTwoLibrary`. -/
def IsThreeCellLibraryValid {X Y : ℕ} (cfg : TessConfig X Y) : Prop :=
  ∀ (x : Fin X) (y : Fin Y) (hx : (x : ℕ) + 1 < X) (hy : (y : ℕ) + 1 < Y),
    (cfg x y, cfg x ⟨(y : ℕ) + 1, hy⟩, cfg ⟨(x : ℕ) + 1, hx⟩ y) ∈ leftTwoLibrary ∧
    (cfg x ⟨(y : ℕ) + 1, hy⟩, cfg ⟨(x : ℕ) + 1, hx⟩ y,
      cfg ⟨(x : ℕ) + 1, hx⟩ ⟨(y : ℕ) + 1, hy⟩) ∈ rightTwoLibrary

/-- Global crease-consistency condition: green crease openness is constant along each horizontal
row `y`, and blue crease openness is constant along each anti-diagonal `x + y = const`. -/
def IsCreaseConsistent {X Y : ℕ} (cfg : TessConfig X Y) : Prop :=
  (∀ (x₁ x₂ : Fin X) (y : Fin Y), (cfg x₁ y).greenOpen = (cfg x₂ y).greenOpen) ∧
  (∀ (x₁ x₂ : Fin X) (y₁ y₂ : Fin Y),
    (x₁ : ℕ) + (y₁ : ℕ) = (x₂ : ℕ) + (y₂ : ℕ) → (cfg x₁ y₁).blueOpen = (cfg x₂ y₂).blueOpen)

/-- Unfolding iff for `IsCreaseConsistent`. -/
theorem isCreaseConsistent_iff {X Y : ℕ} (cfg : TessConfig X Y) :
    IsCreaseConsistent cfg ↔
      (∀ (x₁ x₂ : Fin X) (y : Fin Y), (cfg x₁ y).greenOpen = (cfg x₂ y).greenOpen) ∧
      (∀ (x₁ x₂ : Fin X) (y₁ y₂ : Fin Y),
        (x₁ : ℕ) + (y₁ : ℕ) = (x₂ : ℕ) + (y₂ : ℕ) →
          (cfg x₁ y₁).blueOpen = (cfg x₂ y₂).blueOpen) :=
  Iff.rfl

/-- Computable `DecidablePred` instance for `IsCreaseConsistent`. -/
instance instDecidablePredIsCreaseConsistent {X Y : ℕ} :
    DecidablePred (@IsCreaseConsistent X Y) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Explicit canonical 2D Euclidean cell placement integrating bottom-row horizontal steps from
`(0, 0)` to `(x, 0)` followed by vertical column steps from `(x, 0)` to `(x, y)`. -/
noncomputable def canonicalPlacement (P : TMPParams) {X Y : ℕ} (cfg : TessConfig X Y) :
    TessPlacement X Y :=
  fun x y ↦
    (∑ i : Fin (x : ℕ),
      (horizVec P +
        blueVec P (cfg ⟨i.1, Nat.lt_trans i.isLt x.isLt⟩ ⟨0, Nat.zero_lt_of_lt y.isLt⟩).blueOpen)) +
    (∑ j : Fin (y : ℕ),
      (greenVec P (cfg x ⟨j.1, Nat.lt_trans j.isLt y.isLt⟩).greenOpen +
        blueVec P (cfg x ⟨j.1, Nat.lt_trans j.isLt y.isLt⟩).blueOpen))

private lemma canonicalPlacement_vert_step (P : TMPParams) {X Y : ℕ} (cfg : TessConfig X Y)
    (x : Fin X) (y y' : Fin Y) (hy : (y : ℕ) + 1 = (y' : ℕ)) :
    canonicalPlacement P cfg x y' =
      canonicalPlacement P cfg x y +
        greenVec P (cfg x y).greenOpen + blueVec P (cfg x y).blueOpen := by
  rcases y with ⟨yv, hyv⟩
  rcases y' with ⟨yv', hyv'⟩
  dsimp only at hy
  subst hy
  simp only [canonicalPlacement, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
  abel

private lemma canonicalPlacement_horiz_step (P : TMPParams) {X Y : ℕ} {cfg : TessConfig X Y}
    (hcfg : IsCreaseConsistent cfg) (x x' : Fin X) (y : Fin Y) (hx : (x : ℕ) + 1 = (x' : ℕ)) :
    canonicalPlacement P cfg x' y =
      canonicalPlacement P cfg x y + horizVec P + blueVec P (cfg x y).blueOpen := by
  rcases x with ⟨xv, hxv⟩
  rcases x' with ⟨xv', hxv'⟩
  dsimp only at hx
  subst hx
  rcases y with ⟨yv, hyv⟩
  induction yv with
  | zero =>
    simp only [canonicalPlacement, Fin.sum_univ_zero, add_zero, Fin.sum_univ_castSucc,
      Fin.val_castSucc, Fin.val_last]
    abel
  | succ k ih =>
    have hk : k < Y := by omega
    have hstep_l := canonicalPlacement_vert_step P cfg ⟨xv, hxv⟩ ⟨k, hk⟩ ⟨k + 1, hyv⟩ rfl
    have hstep_r := canonicalPlacement_vert_step P cfg ⟨xv + 1, hxv'⟩ ⟨k, hk⟩ ⟨k + 1, hyv⟩ rfl
    have hih := ih hk
    have hg : (cfg ⟨xv + 1, hxv'⟩ ⟨k, hk⟩).greenOpen = (cfg ⟨xv, hxv⟩ ⟨k, hk⟩).greenOpen :=
      hcfg.1 _ _ _
    have hb : (cfg ⟨xv + 1, hxv'⟩ ⟨k, hk⟩).blueOpen = (cfg ⟨xv, hxv⟩ ⟨k + 1, hyv⟩).blueOpen :=
      hcfg.2 _ _ _ _ (by dsimp only; omega)
    rw [hstep_r, hih, hstep_l, hg, hb]
    abel

private lemma creaseConsistent_of_step {X Y : ℕ} {cfg : TessConfig X Y}
    (hg_step : ∀ (x x' : Fin X) (y : Fin Y), (x : ℕ) + 1 = (x' : ℕ) →
      (cfg x y).greenOpen = (cfg x' y).greenOpen)
    (hb_step : ∀ (x x' : Fin X) (y y' : Fin Y), (x : ℕ) + 1 = (x' : ℕ) →
      (y : ℕ) + 1 = (y' : ℕ) → (cfg x y').blueOpen = (cfg x' y).blueOpen) :
    IsCreaseConsistent cfg := by
  refine ⟨?_, ?_⟩
  · have h0 : ∀ (n : ℕ) (hn : n < X) (y : Fin Y),
        (cfg ⟨n, hn⟩ y).greenOpen = (cfg ⟨0, by omega⟩ y).greenOpen := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro hk y
        rw [← hg_step ⟨k, by omega⟩ ⟨k + 1, hk⟩ y rfl]
        exact ih (by omega) y
    intro x₁ x₂ y
    have h1 := h0 x₁.1 x₁.isLt y
    have h2 := h0 x₂.1 x₂.isLt y
    exact h1.trans h2.symm
  · have haux : ∀ (d : ℕ) (x₁ x₂ : Fin X) (y₁ y₂ : Fin Y),
        (x₁ : ℕ) ≤ (x₂ : ℕ) → (x₂ : ℕ) - (x₁ : ℕ) = d →
        (x₁ : ℕ) + (y₁ : ℕ) = (x₂ : ℕ) + (y₂ : ℕ) →
        (cfg x₁ y₁).blueOpen = (cfg x₂ y₂).blueOpen := by
      intro d
      induction d with
      | zero =>
        intro x₁ x₂ y₁ y₂ hle hdiff hsum
        have hx : x₁ = x₂ := Fin.ext (by omega)
        have hy : y₁ = y₂ := Fin.ext (by omega)
        rw [hx, hy]
      | succ k ih =>
        intro x₁ x₂ y₁ y₂ hle hdiff hsum
        have hx' : (x₁ : ℕ) + 1 < X := by have := x₂.isLt; omega
        have hy' : 1 ≤ (y₁ : ℕ) := by omega
        let x₁' : Fin X := ⟨(x₁ : ℕ) + 1, hx'⟩
        let y₁' : Fin Y := ⟨(y₁ : ℕ) - 1, by have := y₁.isLt; omega⟩
        have hstep := hb_step x₁ x₁' y₁' y₁ rfl (by dsimp only [y₁']; omega)
        exact hstep.trans (ih x₁' x₂ y₁' y₂ (by dsimp only [x₁']; omega)
          (by dsimp only [x₁']; omega) (by dsimp only [x₁', y₁']; omega))
    intro x₁ x₂ y₁ y₂ hsum
    rcases le_total (x₁ : ℕ) (x₂ : ℕ) with hle | hle
    · exact haux ((x₂ : ℕ) - (x₁ : ℕ)) x₁ x₂ y₁ y₂ hle rfl hsum
    · exact (haux ((x₁ : ℕ) - (x₂ : ℕ)) x₂ x₁ y₂ y₁ hle rfl hsum.symm).symm

/-- Full Euclidean face-boundary compatibility holds on an `X × Y` tessellation (for all `X, Y : ℕ`)
if and only if `cfg` satisfies row-green and anti-diagonal-blue crease consistency. -/
theorem isFaceBoundaryValid_iff_isCreaseConsistent (P : TMPParams) {X Y : ℕ}
    (cfg : TessConfig X Y) :
    IsFaceBoundaryValid P cfg ↔ IsCreaseConsistent cfg := by
  constructor
  · rintro ⟨pos, hpos⟩
    refine creaseConsistent_of_step (fun x x' y hx ↦ ?_) (fun x x' y y' hx hy ↦ ?_)
    · have hadj : (interconnectGraph X Y).Adj (x, y, faceUpperRight) (x', y, faceLowerLeft) :=
        Or.inl (Or.inr (Or.inl ⟨hx, rfl, rfl, rfl⟩))
      rcases hpos _ _ hadj with ⟨hs, he⟩
      simp only [faceEnd_def, hs, add_right_inj, faceDirVec_one, faceDirVec_four,
        greenVec_eq_iff] at he
      exact he
    · have hadj : (interconnectGraph X Y).Adj (x, y', faceLowerRight) (x', y, faceUpperLeft) :=
        Or.inl (Or.inr (Or.inr ⟨hx, hy, rfl, rfl⟩))
      rcases hpos _ _ hadj with ⟨hs, he⟩
      simp only [faceEnd_def, hs, add_right_inj, faceDirVec_two, faceDirVec_five,
        blueVec_eq_iff] at he
      exact he
  · intro hcfg
    refine ⟨canonicalPlacement P cfg, ?_⟩
    suffices hcontact : ∀ u v : TessVertex X Y, InterCellContact u v →
        faceStart P (canonicalPlacement P cfg u.1 u.2.1) (cfg u.1 u.2.1) u.2.2 =
          faceStart P (canonicalPlacement P cfg v.1 v.2.1) (cfg v.1 v.2.1) v.2.2 ∧
        faceEnd P (canonicalPlacement P cfg u.1 u.2.1) (cfg u.1 u.2.1) u.2.2 =
          faceEnd P (canonicalPlacement P cfg v.1 v.2.1) (cfg v.1 v.2.1) v.2.2 by
      intro u v hadj
      rcases hadj with hc | hc
      · exact hcontact u v hc
      · rcases hcontact v u hc with ⟨hs, he⟩
        exact ⟨hs.symm, he.symm⟩
    rintro ⟨x₁, y₁, f₁⟩ ⟨x₂, y₂, f₂⟩
      (⟨rfl, hy, rfl, rfl⟩ | ⟨hx, rfl, rfl, rfl⟩ | ⟨hx, hy, rfl, rfl⟩)
    · have hv := canonicalPlacement_vert_step P cfg x₁ y₁ y₂ hy
      simp [faceEnd_def, hv]
    · have hh := canonicalPlacement_horiz_step P hcfg x₁ x₂ y₁ hx
      have hg : (cfg x₁ y₁).greenOpen = (cfg x₂ y₁).greenOpen := hcfg.1 x₁ x₂ y₁
      simp [faceEnd_def, hh, hg]
    · dsimp only at hx hy
      have hv := canonicalPlacement_vert_step P cfg x₁ y₂ y₁ hy
      have hh := canonicalPlacement_horiz_step P hcfg x₁ x₂ y₂ hx
      have hg : (cfg x₁ y₂).greenOpen = (cfg x₂ y₂).greenOpen := hcfg.1 x₁ x₂ y₂
      have hb : (cfg x₁ y₁).blueOpen = (cfg x₂ y₂).blueOpen :=
        hcfg.2 x₁ x₂ y₁ y₂ (by omega)
      simp only [faceStart_two, faceStart_five, faceEnd_def, faceDirVec_two, faceDirVec_five,
        hv, hh, hg, hb]
      constructor <;> abel

/-- For every `X` and `2 ≤ Y`, three-cell library validity is equivalent to global crease
consistency. -/
theorem isThreeCellLibraryValid_iff_isCreaseConsistent {X Y : ℕ} (hY : 2 ≤ Y)
    (cfg : TessConfig X Y) :
    IsThreeCellLibraryValid cfg ↔ IsCreaseConsistent cfg := by
  constructor
  · intro hlib
    refine creaseConsistent_of_step (fun x x' y hx ↦ ?_) (fun x x' y y' hx hy ↦ ?_)
    · have hxlt : (x : ℕ) + 1 < X := by rw [hx]; exact x'.isLt
      have hx_eq : (⟨(x : ℕ) + 1, hxlt⟩ : Fin X) = x' := Fin.ext hx
      by_cases hylt : (y : ℕ) + 1 < Y
      · have hB := (mem_leftTwoLibrary_iff _).mp (hlib x y hxlt hylt).1
        simpa [hx_eq] using hB.1
      · have hypos : 1 ≤ (y : ℕ) := by have := y.isLt; omega
        let y₀ : Fin Y := ⟨(y : ℕ) - 1, by have := y.isLt; omega⟩
        have hy₀lt : (y₀ : ℕ) + 1 < Y := by dsimp only [y₀]; have := y.isLt; omega
        have hy_eq : (⟨(y₀ : ℕ) + 1, hy₀lt⟩ : Fin Y) = y := Fin.ext (by dsimp only [y₀]; omega)
        have hA := (mem_rightTwoLibrary_iff _).mp (hlib x y₀ hxlt hy₀lt).2
        simpa [hx_eq, hy_eq] using hA.2
    · have hxlt : (x : ℕ) + 1 < X := by rw [hx]; exact x'.isLt
      have hylt : (y : ℕ) + 1 < Y := by rw [hy]; exact y'.isLt
      have hx_eq : (⟨(x : ℕ) + 1, hxlt⟩ : Fin X) = x' := Fin.ext hx
      have hy_eq : (⟨(y : ℕ) + 1, hylt⟩ : Fin Y) = y' := Fin.ext hy
      have hB := (mem_leftTwoLibrary_iff _).mp (hlib x y hxlt hylt).1
      simpa [hx_eq, hy_eq] using hB.2
  · intro hcfg x y hx hy
    rw [mem_leftTwoLibrary_iff, mem_rightTwoLibrary_iff]
    exact ⟨⟨hcfg.1 _ _ _, hcfg.2 _ _ _ _ (by dsimp only; omega)⟩,
      ⟨hcfg.2 _ _ _ _ (by dsimp only; omega), hcfg.1 _ _ _⟩⟩

/-- Midpoint distance-matrix validity is equivalent to three-cell library validity across all
tessellation dimensions `(X, Y)`. -/
theorem isDistMatrixValid_iff_isThreeCellLibraryValid (P : TMPParams) {X Y : ℕ}
    (cfg : TessConfig X Y) :
    IsDistMatrixValid P cfg ↔ IsThreeCellLibraryValid cfg := by
  constructor
  · rintro ⟨pos, hpos⟩ x y hx hy
    let x' : Fin X := ⟨(x : ℕ) + 1, hx⟩
    let y' : Fin Y := ⟨(y : ℕ) + 1, hy⟩
    have hmid : ∀ u v : TessVertex X Y, InterCellContact u v →
        faceMidpoint P (pos u.1 u.2.1) (cfg u.1 u.2.1) u.2.2 =
          faceMidpoint P (pos v.1 v.2.1) (cfg v.1 v.2.1) v.2.2 := by
      intro u v hc
      have h0 := hpos u v ((interconnectAdjMatrix_eq_one_iff u v).mpr (Or.inl hc))
      simpa [euclidDistSqMatrix_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] using h0
    rw [← isLeftTwoValid_iff_mem_leftTwoLibrary P, ← isRightTwoValid_iff_mem_rightTwoLibrary P]
    refine ⟨⟨pos x y, pos x y', pos x' y, ?_, ?_, ?_⟩,
      ⟨pos x y', pos x' y, pos x' y', ?_, ?_, ?_⟩⟩
    · exact hmid (x, y, faceTop) (x, y', faceBottom) (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    · exact hmid (x, y, faceUpperRight) (x', y, faceLowerLeft)
        (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
    · exact hmid (x, y', faceLowerRight) (x', y, faceUpperLeft)
        (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
    · exact hmid (x', y, faceTop) (x', y', faceBottom) (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    · exact hmid (x, y', faceLowerRight) (x', y, faceUpperLeft)
        (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
    · exact hmid (x, y', faceUpperRight) (x', y', faceLowerLeft)
        (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
  · intro hlib
    by_cases hY : 2 ≤ Y
    · have hcfg := (isThreeCellLibraryValid_iff_isCreaseConsistent hY cfg).mp hlib
      exact ((isFaceBoundaryValid_iff_isCreaseConsistent P cfg).mpr hcfg).isDistMatrixValid
    · have hYle : Y = 0 ∨ Y = 1 := by omega
      rcases hYle with rfl | rfl
      · exact ⟨fun _ y ↦ y.elim0, fun u _ _ ↦ u.2.1.elim0⟩
      · let rowPos : TessPlacement X 1 := fun x y ↦
          ∑ i : Fin (x : ℕ),
            (horizVec P + blueVec P (cfg ⟨i.1, Nat.lt_trans i.isLt x.isLt⟩ y).blueOpen +
              (1 / 2 : ℝ) •
                (greenVec P (cfg ⟨i.1, Nat.lt_trans i.isLt x.isLt⟩ y).greenOpen -
                  greenVec P
                    (cfg ⟨i.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt i.isLt) x.isLt⟩
                      y).greenOpen))
        have hstep : ∀ (x x' : Fin X) (y : Fin 1), (x : ℕ) + 1 = (x' : ℕ) →
            faceMidpoint P (rowPos x y) (cfg x y) faceUpperRight =
              faceMidpoint P (rowPos x' y) (cfg x' y) faceLowerLeft := by
          rintro ⟨xv, hxv⟩ ⟨xv', hxv'⟩ y hx
          dsimp only at hx
          subst hx
          simp only [rowPos, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last,
            faceMidpoint_one, faceMidpoint_four]
          ext k
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        refine ⟨rowPos, fun u v hadj ↦ ?_⟩
        rw [interconnectAdjMatrix_eq_one_iff, interconnectGraph_adj] at hadj
        rcases u with ⟨x₁, y₁, f₁⟩
        rcases v with ⟨x₂, y₂, f₂⟩
        have hy_eq : y₁ = y₂ := Subsingleton.elim y₁ y₂
        subst hy_eq
        rcases hadj with (⟨_, hy, _, _⟩ | ⟨hx, _, rfl, rfl⟩ | ⟨_, hy, _, _⟩) |
            (⟨_, hy, _, _⟩ | ⟨hx, _, rfl, rfl⟩ | ⟨_, hy, _, _⟩)
        · dsimp only at hy; omega
        · simp [euclidDistSqMatrix_apply, hstep x₁ x₂ y₁ hx]
        · dsimp only at hy; omega
        · dsimp only at hy; omega
        · simp [euclidDistSqMatrix_apply, (hstep x₂ x₁ y₁ hx).symm]
        · dsimp only at hy; omega

/-- For `2 ≤ Y`, midpoint distance-matrix validity is equivalent to full Euclidean face-boundary
compatibility. -/
theorem isDistMatrixValid_iff_isFaceBoundaryValid (P : TMPParams) {X Y : ℕ} (hY : 2 ≤ Y)
    (cfg : TessConfig X Y) :
    IsDistMatrixValid P cfg ↔ IsFaceBoundaryValid P cfg := by
  rw [isDistMatrixValid_iff_isThreeCellLibraryValid,
    isThreeCellLibraryValid_iff_isCreaseConsistent hY,
    isFaceBoundaryValid_iff_isCreaseConsistent]

/-- For `2 ≤ Y`, midpoint distance-matrix validity is equivalent to global crease consistency. -/
theorem isDistMatrixValid_iff_isCreaseConsistent (P : TMPParams) {X Y : ℕ} (hY : 2 ≤ Y)
    (cfg : TessConfig X Y) :
    IsDistMatrixValid P cfg ↔ IsCreaseConsistent cfg := by
  rw [isDistMatrixValid_iff_isThreeCellLibraryValid,
    isThreeCellLibraryValid_iff_isCreaseConsistent hY]

end Papers.arxiv_2107_05139
end

public section
namespace Papers.arxiv_2107_05139

/-- Computable finite set of crease-consistent `X × Y` configurations. -/
@[irreducible] def consistentConfigs (X Y : ℕ) : Finset (TessConfig X Y) :=
  Finset.univ.filter IsCreaseConsistent

@[simp]
theorem mem_consistentConfigs_iff {X Y : ℕ} (cfg : TessConfig X Y) :
    cfg ∈ consistentConfigs X Y ↔ IsCreaseConsistent cfg := by
  unfold consistentConfigs
  simp

/-- Finite set of geometrically face-boundary-valid `X × Y` TMP configurations for parameters
`P`. -/
@[irreducible] noncomputable def validConfigs (P : TMPParams) (X Y : ℕ) :
    Finset (TessConfig X Y) := by
  classical
  exact Finset.univ.filter (IsFaceBoundaryValid P)

@[simp]
theorem mem_validConfigs_iff (P : TMPParams) {X Y : ℕ} (cfg : TessConfig X Y) :
    cfg ∈ validConfigs P X Y ↔ IsFaceBoundaryValid P cfg := by
  classical
  unfold validConfigs
  simp

/-- Geometric parameter-independence: `validConfigs P X Y` coincides with `consistentConfigs X Y`
for every `P : TMPParams`. -/
theorem validConfigs_eq_consistentConfigs (P : TMPParams) (X Y : ℕ) :
    validConfigs P X Y = consistentConfigs X Y := by
  ext cfg
  rw [mem_validConfigs_iff, mem_consistentConfigs_iff,
    isFaceBoundaryValid_iff_isCreaseConsistent]

/-- For `2 ≤ Y`, membership in `validConfigs P X Y` is also equivalent to `IsDistMatrixValid P`. -/
theorem mem_validConfigs_iff_isDistMatrixValid (P : TMPParams) {X Y : ℕ} (hY : 2 ≤ Y)
    (cfg : TessConfig X Y) :
    cfg ∈ validConfigs P X Y ↔ IsDistMatrixValid P cfg := by
  rw [mem_validConfigs_iff, isDistMatrixValid_iff_isFaceBoundaryValid P hY]

end Papers.arxiv_2107_05139
end

@[expose] public section
namespace Papers.arxiv_2107_05139

/-- Anti-diagonal index `(x : ℕ) + (y : ℕ)` of cell `(x, y)` in `Fin (X + Y - 1)`. -/
abbrev antiDiagIdx {X Y : ℕ} (x : Fin X) (y : Fin Y) : Fin (X + Y - 1) :=
  ⟨(x : ℕ) + (y : ℕ), by have := x.isLt; have := y.isLt; omega⟩

theorem val_antiDiagIdx {X Y : ℕ} (x : Fin X) (y : Fin Y) :
    (antiDiagIdx x y : ℕ) = (x : ℕ) + (y : ℕ) :=
  rfl

/-- Canonical representative cell `(x, y)` on anti-diagonal `k : Fin (X + Y - 1)` when `0 < X` and
`0 < Y`. -/
def antiDiagCell {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (k : Fin (X + Y - 1)) : Fin X × Fin Y :=
  if hk : (k : ℕ) < X then
    (⟨(k : ℕ), hk⟩, ⟨0, hY⟩)
  else
    (⟨X - 1, Nat.sub_lt hX Nat.one_pos⟩,
     ⟨(k : ℕ) - (X - 1), by have := k.isLt; omega⟩)

/-- The index sum of `antiDiagCell hX hY k` equals `k`. -/
theorem antiDiagCell_sum {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) (k : Fin (X + Y - 1)) :
    ((antiDiagCell hX hY k).1 : ℕ) + ((antiDiagCell hX hY k).2 : ℕ) = (k : ℕ) := by
  unfold antiDiagCell
  split_ifs with hk <;> dsimp only <;> omega

/-- Bijection between crease-consistent `X × Y` configurations (for `0 < X`, `0 < Y`) and pairs of
independent Boolean bit vectors `(gBits : Fin Y → Bool, bBits : Fin (X + Y - 1) → Bool)` encoding
the `Y` row green flags and `X + Y - 1` anti-diagonal blue flags. -/
def creaseConsistentEquivBits {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) :
    {cfg : TessConfig X Y // IsCreaseConsistent cfg} ≃
      (Fin Y → Bool) × (Fin (X + Y - 1) → Bool) where
  toFun cfg :=
    (fun y ↦ (cfg.1 ⟨0, hX⟩ y).greenOpen,
     fun k ↦ (cfg.1 (antiDiagCell hX hY k).1 (antiDiagCell hX hY k).2).blueOpen)
  invFun bits :=
    ⟨fun x y ↦ CellPhase.ofCreases (bits.2 (antiDiagIdx x y)) (bits.1 y),
     ⟨fun _ _ _ ↦ by simp,
      fun x₁ x₂ y₁ y₂ hsum ↦ by
        simp only [CellPhase.blueOpen_ofCreases]
        exact congr_arg bits.2 (Fin.ext hsum)⟩⟩
  left_inv := fun ⟨cfg, hcfg⟩ ↦ by
    ext x y
    dsimp only
    have hb : (cfg (antiDiagCell hX hY (antiDiagIdx x y)).1
        (antiDiagCell hX hY (antiDiagIdx x y)).2).blueOpen = (cfg x y).blueOpen :=
      hcfg.2 _ _ _ _ (antiDiagCell_sum hX hY (antiDiagIdx x y))
    have hg : (cfg ⟨0, hX⟩ y).greenOpen = (cfg x y).greenOpen :=
      hcfg.1 ⟨0, hX⟩ x y
    rw [hb, hg, CellPhase.ofCreases_blueOpen_greenOpen]
  right_inv := fun ⟨gBits, bBits⟩ ↦
    Prod.ext (funext fun y ↦ by simp) (funext fun k ↦ by
      dsimp only
      rw [CellPhase.blueOpen_ofCreases]
      exact congr_arg bBits (Fin.ext (antiDiagCell_sum hX hY k)))

@[simp]
theorem creaseConsistentEquivBits_apply_fst {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (cfg : {c : TessConfig X Y // IsCreaseConsistent c}) (y : Fin Y) :
    (creaseConsistentEquivBits hX hY cfg).1 y = (cfg.1 ⟨0, hX⟩ y).greenOpen :=
  rfl

@[simp]
theorem creaseConsistentEquivBits_apply_snd_antiDiagIdx {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (cfg : {c : TessConfig X Y // IsCreaseConsistent c}) (x : Fin X) (y : Fin Y) :
    (creaseConsistentEquivBits hX hY cfg).2 (antiDiagIdx x y) =
      (cfg.1 x y).blueOpen :=
  cfg.2.2 _ _ _ _ (antiDiagCell_sum hX hY (antiDiagIdx x y))

@[simp]
theorem creaseConsistentEquivBits_symm_apply_coe {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (bits : (Fin Y → Bool) × (Fin (X + Y - 1) → Bool)) (x : Fin X) (y : Fin Y) :
    ((creaseConsistentEquivBits hX hY).symm bits : TessConfig X Y) x y =
      CellPhase.ofCreases (bits.2 (antiDiagIdx x y)) (bits.1 y) :=
  rfl

/-- Bijection between face-boundary-valid `X × Y` configurations (for `0 < X`, `0 < Y`) and pairs
of independent Boolean crease-bit vectors `(Fin Y → Bool) × (Fin (X + Y - 1) → Bool)`. -/
def validConfigsEquivBits (P : TMPParams) {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) :
    {cfg : TessConfig X Y // IsFaceBoundaryValid P cfg} ≃
      (Fin Y → Bool) × (Fin (X + Y - 1) → Bool) :=
  (Equiv.subtypeEquivRight fun cfg ↦ isFaceBoundaryValid_iff_isCreaseConsistent P cfg).trans
    (creaseConsistentEquivBits hX hY)

@[simp]
theorem validConfigsEquivBits_apply_fst (P : TMPParams) {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (cfg : {c : TessConfig X Y // IsFaceBoundaryValid P c}) (y : Fin Y) :
    (validConfigsEquivBits P hX hY cfg).1 y = (cfg.1 ⟨0, hX⟩ y).greenOpen :=
  rfl

@[simp]
theorem validConfigsEquivBits_apply_snd_antiDiagIdx (P : TMPParams) {X Y : ℕ} (hX : 0 < X)
    (hY : 0 < Y) (cfg : {c : TessConfig X Y // IsFaceBoundaryValid P c}) (x : Fin X) (y : Fin Y) :
    (validConfigsEquivBits P hX hY cfg).2 (antiDiagIdx x y) =
      (cfg.1 x y).blueOpen := by
  simp [validConfigsEquivBits]

@[simp]
theorem validConfigsEquivBits_symm_apply_coe (P : TMPParams) {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (bits : (Fin Y → Bool) × (Fin (X + Y - 1) → Bool)) (x : Fin X) (y : Fin Y) :
    ((validConfigsEquivBits P hX hY).symm bits : TessConfig X Y) x y =
      CellPhase.ofCreases (bits.2 (antiDiagIdx x y)) (bits.1 y) :=
  rfl

/-- Global Klein four-group symmetry action toggling `(fb, fg)` simultaneously across every cell of
an `X × Y` tessellation configuration. -/
def flipTessConfig (fb fg : Bool) {X Y : ℕ} (cfg : TessConfig X Y) : TessConfig X Y :=
  fun x y ↦ CellPhase.flipCreases fb fg (cfg x y)

@[simp]
theorem flipTessConfig_apply (fb fg : Bool) {X Y : ℕ} (cfg : TessConfig X Y)
    (x : Fin X) (y : Fin Y) :
    flipTessConfig fb fg cfg x y = CellPhase.flipCreases fb fg (cfg x y) :=
  rfl

@[simp]
theorem flipTessConfig_involutive (fb fg : Bool) {X Y : ℕ} (cfg : TessConfig X Y) :
    flipTessConfig fb fg (flipTessConfig fb fg cfg) = cfg := by
  ext x y
  simp

/-- Crease consistency is invariant under the global Klein four-group crease-flipping action. -/
@[simp]
theorem isCreaseConsistent_flipTessConfig_iff (fb fg : Bool) {X Y : ℕ} (cfg : TessConfig X Y) :
    IsCreaseConsistent (flipTessConfig fb fg cfg) ↔ IsCreaseConsistent cfg := by
  have hrec : ∀ fb' fg' : Bool, ∀ c : TessConfig X Y,
      IsCreaseConsistent c → IsCreaseConsistent (flipTessConfig fb' fg' c) := by
    rintro fb' fg' c ⟨hg, hb⟩
    refine ⟨fun x₁ x₂ y ↦ ?_, fun x₁ x₂ y₁ y₂ hsum ↦ ?_⟩
    · simp [hg x₁ x₂ y]
    · simp [hb x₁ x₂ y₁ y₂ hsum]
  exact ⟨fun h ↦ flipTessConfig_involutive fb fg cfg ▸ hrec fb fg _ h, hrec fb fg cfg⟩

/-- Full Euclidean face-boundary validity is invariant under the global Klein four-group
crease-flipping action. -/
@[simp]
theorem isFaceBoundaryValid_flipTessConfig_iff (P : TMPParams) (fb fg : Bool) {X Y : ℕ}
    (cfg : TessConfig X Y) :
    IsFaceBoundaryValid P (flipTessConfig fb fg cfg) ↔ IsFaceBoundaryValid P cfg := by
  rw [isFaceBoundaryValid_iff_isCreaseConsistent, isFaceBoundaryValid_iff_isCreaseConsistent,
    isCreaseConsistent_flipTessConfig_iff]

end Papers.arxiv_2107_05139
