module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Krupski, "On the descriptive
   complexity of homogeneous continua", arXiv:2103.01202, https://arxiv.org/abs/2103.01202, DOI:
   https://doi.org/10.1016/j.topol.2021.107794. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Homeomorph.Homogeneous
public import PaperLib.Topology.Hyperspace.ConnectedLimits
public import PaperLib.Topology.Hyperspace.Polish
public import Mathlib.Analysis.Complex.Circle

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Ambient Cubes, Hyperspaces of Subcontinua, and Homogeneous Continua

This module formalizes the ambient Euclidean and Hilbert cubes $I^n$ ($2 \le n \le \omega$), their
Vietoris compact hyperspaces $2^{I^n}$, their closed hyperspaces of subcontinua $C(I^n)$, the
subspace $\mathcal{H}(I^n)$ of homogeneous continua defined by `\eqref{h}`, the canonical
coordinate embeddings $I^2 \hookrightarrow I^n$ and $C(I^2) \hookrightarrow C(I^n)$, and
domain-authentic homogeneous and non-homogeneous continuum witnesses for every $2 \le n \le \omega$
from Paweł Krupski, *On the descriptive complexity of homogeneous continua* (`arXiv:2103.01202`).

## Main declarations

- `Papers.arxiv_2103_01202.CubeIndex`,
  `Papers.arxiv_2103_01202.Cube`: index subtype $\{k \in \mathbb{N} \mid k < n\}$
  and $n$-cube $I^n$ for $n \in \mathbb{N}\cup\{\infty\}$.
- `Papers.arxiv_2103_01202.compactSpace_cube`,
  `Papers.arxiv_2103_01202.t2Space_cube`,
  `Papers.arxiv_2103_01202.secondCountableTopology_cube`,
  `Papers.arxiv_2103_01202.instPolishSpaceCube`,
  `Papers.arxiv_2103_01202.connectedSpace_cube`,
  `Papers.arxiv_2103_01202.instPathConnectedSpaceCube`,
  `Papers.arxiv_2103_01202.nonempty_cube`,
  `Papers.arxiv_2103_01202.cubeZero`,
  `Papers.arxiv_2103_01202.cubeOne`,
  `Papers.arxiv_2103_01202.nontrivial_cube_of_one_le`: topological, Polish,
  connectedness, and nontriviality structure on `Cube n`.
- `Papers.arxiv_2103_01202.cubeFinHomeomorph`,
  `Papers.arxiv_2103_01202.cubeTopHomeomorph`,
  `Papers.arxiv_2103_01202.cubeTwoHomeomorphProd`: canonical homeomorphisms
  `Cube m ≃ₜ (Fin m → unitInterval)`, `Cube ⊤ ≃ₜ HilbertCube`, and
  `Cube 2 ≃ₜ (unitInterval × unitInterval)`.
- `Papers.arxiv_2103_01202.cubeTwoEmbed`,
  `Papers.arxiv_2103_01202.isClosedEmbedding_cubeTwoEmbed`: coordinate padding
  embedding $I^2 \hookrightarrow I^n$ for $2 \le n$.
- `Papers.arxiv_2103_01202.CompactSubsets`,
  `Papers.arxiv_2103_01202.ContinuumSpace`,
  `Papers.arxiv_2103_01202.isClosed_setOf_isConnected_cube`,
  `Papers.arxiv_2103_01202.instCompactSpaceContinuumSpace`,
  `Papers.arxiv_2103_01202.t2Space_continuumSpace`,
  `Papers.arxiv_2103_01202.secondCountableTopology_continuumSpace`,
  `Papers.arxiv_2103_01202.instPolishSpaceContinuumSpace`: Vietoris hyperspace
  $2^{I^n}$ and compact Polish hyperspace $C(I^n)$ of subcontinua.
- `Papers.arxiv_2103_01202.homogeneousContinua`,
  `Papers.arxiv_2103_01202.mem_homogeneousContinua_iff`,
  `Papers.arxiv_2103_01202.continuumTwoEmbed`,
  `Papers.arxiv_2103_01202.isClosedEmbedding_continuumTwoEmbed`,
  `Papers.arxiv_2103_01202.continuumTwoEmbed_mem_homogeneousContinua_iff`:
  subspace $\mathcal{H}(I^n)$ of homogeneous continua and closed embedding
  $C(I^2) \hookrightarrow C(I^n)$ preserving and reflecting homogeneity.
- `Papers.arxiv_2103_01202.circleContinuum`,
  `Papers.arxiv_2103_01202.circleContinuum_mem_homogeneousContinua`,
  `Papers.arxiv_2103_01202.segmentContinuum`,
  `Papers.arxiv_2103_01202.segmentContinuum_notMem_homogeneousContinua`:
  domain-authentic embedded circle and unit-segment witnesses for every $2 \le n \le \omega$.

## Source correspondence

- `main.tex` (`arXiv:2103.01202`):
  - Definition `\eqref{h}` (lines 64–68):
    `Papers.arxiv_2103_01202.homogeneousContinua`,
    `Papers.arxiv_2103_01202.homogeneousContinua_def`,
    `Papers.arxiv_2103_01202.mem_homogeneousContinua_iff`.
  - Cubes $I^n$ ($2 \le n \le \omega$), Vietoris hyperspace $2^{I^n}$, continuum hyperspace
    $C(I^n)$, and homogeneous continuum subspace $\mathcal{H}(I^n)$ (line 70):
    `Papers.arxiv_2103_01202.CubeIndex`,
    `Papers.arxiv_2103_01202.Cube`,
    `Papers.arxiv_2103_01202.CompactSubsets`,
    `Papers.arxiv_2103_01202.ContinuumSpace`,
    `Papers.arxiv_2103_01202.isClosed_setOf_isConnected_cube`,
    `Papers.arxiv_2103_01202.cubeFinHomeomorph`,
    `Papers.arxiv_2103_01202.cubeTopHomeomorph`,
    `Papers.arxiv_2103_01202.cubeTwoHomeomorphProd`.
  - Embedding $C(I^2) \hookrightarrow C(I^n)$ preserving homogeneity (line 149):
    `Papers.arxiv_2103_01202.cubeTwoEmbed`,
    `Papers.arxiv_2103_01202.isClosedEmbedding_cubeTwoEmbed`,
    `Papers.arxiv_2103_01202.continuumTwoEmbed`,
    `Papers.arxiv_2103_01202.isClosedEmbedding_continuumTwoEmbed`,
    `Papers.arxiv_2103_01202.continuumTwoEmbed_mem_homogeneousContinua_iff`.
  - Non-vacuity witnesses for $2 \le n$:
    `Papers.arxiv_2103_01202.circleContinuum`,
    `Papers.arxiv_2103_01202.circleContinuum_mem_homogeneousContinua`,
    `Papers.arxiv_2103_01202.segmentContinuum`,
    `Papers.arxiv_2103_01202.segmentContinuum_notMem_homogeneousContinua`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_01202

open Function Set Topology TopologicalSpace

/-! ### Part 1: Ambient Cubes $I^n$ ($n \le \omega$) -/

/-- Index type $\{k \in \mathbb{N} \mid k < n\}$ for coordinates of the $n$-cube $I^n$, where
`n = ⊤` corresponds to $n = \omega$. -/
abbrev CubeIndex (n : ℕ∞) : Type := {k : ℕ // (k : ℕ∞) < n}

/-- The $n$-dimensional unit cube $I^n = [0, 1]^{\{k < n\}}$ for $n \in \mathbb{N} \cup \{\infty\}$,
equipped with the product topology. -/
abbrev Cube (n : ℕ∞) : Type := CubeIndex n → unitInterval

/-- Every cube `Cube n` is compact. -/
theorem compactSpace_cube (n : ℕ∞) : CompactSpace (Cube n) :=
  inferInstance

/-- Every cube `Cube n` is Hausdorff (`T2Space`). -/
theorem t2Space_cube (n : ℕ∞) : T2Space (Cube n) :=
  inferInstance

/-- Every cube `Cube n` has a second-countable topology. -/
theorem secondCountableTopology_cube (n : ℕ∞) : SecondCountableTopology (Cube n) :=
  inferInstance

/-- Every cube `Cube n` is a Polish space. -/
scoped instance instPolishSpaceCube (n : ℕ∞) : PolishSpace (Cube n) :=
  polishSpace_of_compact_t2_secondCountable (Cube n)

/-- Every cube `Cube n` is path-connected via coordinatewise convex combinations. -/
scoped instance instPathConnectedSpaceCube (n : ℕ∞) : PathConnectedSpace (Cube n) :=
  ⟨⟨fun _ ↦ 0⟩, fun x y ↦
    ⟨⟨⟨fun t k ↦ Set.Icc.convexComb (x k) (y k) t,
        continuous_pi fun k ↦ Set.Icc.continuous_convexComb (x k) (y k)⟩,
      by ext k; simp, by ext k; simp⟩⟩⟩

/-- Every cube `Cube n` is connected. -/
theorem connectedSpace_cube (n : ℕ∞) : ConnectedSpace (Cube n) :=
  inferInstance

/-- Every cube `Cube n` is nonempty. -/
theorem nonempty_cube (n : ℕ∞) : Nonempty (Cube n) :=
  inferInstance

/-- The all-zeros point in `Cube n`. -/
def cubeZero (n : ℕ∞) : Cube n :=
  fun _ ↦ 0

/-- Definitional unfolding of `cubeZero`. -/
lemma cubeZero_def (n : ℕ∞) : cubeZero n = fun _ ↦ 0 :=
  rfl

/-- Coordinate evaluation of `cubeZero`. -/
@[simp, grind =]
lemma cubeZero_apply (n : ℕ∞) (k : CubeIndex n) : cubeZero n k = 0 :=
  rfl

/-- The all-ones point in `Cube n`. -/
def cubeOne (n : ℕ∞) : Cube n :=
  fun _ ↦ 1

/-- Definitional unfolding of `cubeOne`. -/
lemma cubeOne_def (n : ℕ∞) : cubeOne n = fun _ ↦ 1 :=
  rfl

/-- Coordinate evaluation of `cubeOne`. -/
@[simp, grind =]
lemma cubeOne_apply (n : ℕ∞) (k : CubeIndex n) : cubeOne n k = 1 :=
  rfl

/-- For `1 ≤ n`, `cubeZero n` and `cubeOne n` are distinct points of `Cube n`. -/
theorem cubeZero_ne_cubeOne {n : ℕ∞} (hn : 1 ≤ n) : cubeZero n ≠ cubeOne n := by
  intro h
  have h0 : (0 : ℕ∞) < n := lt_of_lt_of_le (by norm_num) hn
  have hval := congrArg (fun x : Cube n ↦ x ⟨0, h0⟩) h
  exact zero_ne_one hval

/-- For `1 ≤ n`, the cube `Cube n` is nontrivial, witnessed by `cubeZero n` and `cubeOne n`. -/
theorem nontrivial_cube_of_one_le {n : ℕ∞} (hn : 1 ≤ n) : Nontrivial (Cube n) :=
  ⟨⟨cubeZero n, cubeOne n, cubeZero_ne_cubeOne hn⟩⟩

/-- Canonical homeomorphism `Cube m ≃ₜ (Fin m → unitInterval)` for finite `m : ℕ`. -/
def cubeFinHomeomorph (m : ℕ) : Cube m ≃ₜ (Fin m → unitInterval) where
  toFun x i := x ⟨i.1, Nat.cast_lt.mpr i.2⟩
  invFun y k := y ⟨k.1, Nat.cast_lt.mp k.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun _ ↦ continuous_apply _
  continuous_invFun := continuous_pi fun _ ↦ continuous_apply _

/-- Definitional unfolding of `cubeFinHomeomorph`. -/
lemma cubeFinHomeomorph_def (m : ℕ) (x : Cube m) :
    cubeFinHomeomorph m x = fun i ↦ x ⟨i.1, Nat.cast_lt.mpr i.2⟩ :=
  rfl

/-- Coordinate evaluation of `cubeFinHomeomorph`. -/
@[simp, grind =]
lemma cubeFinHomeomorph_apply (m : ℕ) (x : Cube m) (i : Fin m) :
    cubeFinHomeomorph m x i = x ⟨i.1, Nat.cast_lt.mpr i.2⟩ :=
  rfl

/-- Coordinate evaluation of `(cubeFinHomeomorph m).symm`. -/
@[simp, grind =]
lemma cubeFinHomeomorph_symm_apply (m : ℕ) (y : Fin m → unitInterval) (k : CubeIndex m) :
    (cubeFinHomeomorph m).symm y k = y ⟨k.1, Nat.cast_lt.mp k.2⟩ :=
  rfl

/-- Canonical homeomorphism `Cube ⊤ ≃ₜ HilbertCube` identifying $I^\omega$ with the Hilbert cube.
-/
def cubeTopHomeomorph : Cube ⊤ ≃ₜ HilbertCube where
  toFun x k := x ⟨k, ENat.natCast_lt_top k⟩
  invFun y k := y k.1
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun _ ↦ continuous_apply _
  continuous_invFun := continuous_pi fun _ ↦ continuous_apply _

/-- Definitional unfolding of `cubeTopHomeomorph`. -/
lemma cubeTopHomeomorph_def (x : Cube ⊤) :
    cubeTopHomeomorph x = fun k ↦ x ⟨k, ENat.natCast_lt_top k⟩ :=
  rfl

/-- Coordinate evaluation of `cubeTopHomeomorph`. -/
@[simp, grind =]
lemma cubeTopHomeomorph_apply (x : Cube ⊤) (k : ℕ) :
    cubeTopHomeomorph x k = x ⟨k, ENat.natCast_lt_top k⟩ :=
  rfl

/-- Coordinate evaluation of `cubeTopHomeomorph.symm`. -/
@[simp, grind =]
lemma cubeTopHomeomorph_symm_apply (y : HilbertCube) (k : CubeIndex ⊤) :
    cubeTopHomeomorph.symm y k = y k.1 :=
  rfl

/-- Canonical homeomorphism `Cube 2 ≃ₜ (unitInterval × unitInterval)` identifying $I^2$ with
$[0, 1] \times [0, 1]$. -/
def cubeTwoHomeomorphProd : Cube 2 ≃ₜ (unitInterval × unitInterval) where
  toFun x := (x ⟨0, by norm_num⟩, x ⟨1, by norm_num⟩)
  invFun p k := if k.1 = 0 then p.1 else p.2
  left_inv x := by
    ext ⟨k, hk⟩
    have hlt : k < 2 := Nat.cast_lt.mp hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_apply _).prodMk (continuous_apply _)
  continuous_invFun := continuous_pi fun ⟨k, _⟩ ↦ by
    split_ifs <;> [exact continuous_fst; exact continuous_snd]

/-- Definitional unfolding of `cubeTwoHomeomorphProd`. -/
lemma cubeTwoHomeomorphProd_def (x : Cube 2) :
    cubeTwoHomeomorphProd x = (x ⟨0, by norm_num⟩, x ⟨1, by norm_num⟩) :=
  rfl

/-- Evaluation of `cubeTwoHomeomorphProd` as the ordered pair of coordinates `0` and `1`. -/
@[simp, grind =]
lemma cubeTwoHomeomorphProd_apply (x : Cube 2) :
    cubeTwoHomeomorphProd x = (x ⟨0, by norm_num⟩, x ⟨1, by norm_num⟩) :=
  rfl

/-- Coordinate evaluation of `cubeTwoHomeomorphProd.symm`. -/
@[simp, grind =]
lemma cubeTwoHomeomorphProd_symm_apply (p : unitInterval × unitInterval) (k : CubeIndex 2) :
    cubeTwoHomeomorphProd.symm p k = if k.1 = 0 then p.1 else p.2 :=
  rfl

/-! ### Part 2: Coordinate Embedding $I^2 \hookrightarrow I^n$ ($2 \le n$) -/

/-- Canonical embedding `Cube 2 → Cube n` for `2 ≤ n` that preserves coordinates `< 2` and pads
coordinates `≥ 2` with `0`. -/
def cubeTwoEmbed (n : ℕ∞) (_hn : 2 ≤ n) : Cube 2 → Cube n :=
  fun x k ↦ if hk : k.1 < 2 then x ⟨k.1, Nat.cast_lt.mpr hk⟩ else 0

/-- Definitional unfolding of `cubeTwoEmbed`. -/
lemma cubeTwoEmbed_def (n : ℕ∞) (hn : 2 ≤ n) (x : Cube 2) :
    cubeTwoEmbed n hn x = fun k ↦ if hk : k.1 < 2 then x ⟨k.1, Nat.cast_lt.mpr hk⟩ else 0 :=
  rfl

/-- Coordinate evaluation of `cubeTwoEmbed`. -/
@[simp, grind =]
lemma cubeTwoEmbed_apply (n : ℕ∞) (hn : 2 ≤ n) (x : Cube 2) (k : CubeIndex n) :
    cubeTwoEmbed n hn x k = if hk : k.1 < 2 then x ⟨k.1, Nat.cast_lt.mpr hk⟩ else 0 :=
  rfl

/-- Evaluation of `cubeTwoEmbed` at a coordinate `k.1 < 2`. -/
lemma cubeTwoEmbed_apply_lt {n : ℕ∞} (hn : 2 ≤ n) (x : Cube 2) {k : CubeIndex n}
    (hk : k.1 < 2) : cubeTwoEmbed n hn x k = x ⟨k.1, Nat.cast_lt.mpr hk⟩ := by
  simp [hk]

/-- Evaluation of `cubeTwoEmbed` at a coordinate `2 ≤ k.1`. -/
lemma cubeTwoEmbed_apply_ge {n : ℕ∞} (hn : 2 ≤ n) (x : Cube 2) {k : CubeIndex n}
    (hk : 2 ≤ k.1) : cubeTwoEmbed n hn x k = 0 := by
  simp [not_lt_of_ge hk]

/-- `cubeTwoEmbed n hn : Cube 2 → Cube n` is continuous. -/
theorem continuous_cubeTwoEmbed (n : ℕ∞) (hn : 2 ≤ n) : Continuous (cubeTwoEmbed n hn) :=
  continuous_pi fun k ↦ by
    by_cases hk : k.1 < 2
    · simpa [hk] using continuous_apply (⟨k.1, Nat.cast_lt.mpr hk⟩ : CubeIndex 2)
    · simpa [hk] using continuous_const

/-- `cubeTwoEmbed n hn : Cube 2 → Cube n` is injective whenever `2 ≤ n`. -/
theorem injective_cubeTwoEmbed (n : ℕ∞) (hn : 2 ≤ n) : Injective (cubeTwoEmbed n hn) := by
  intro x y hxy
  funext ⟨k, hk⟩
  have hkn : (k : ℕ∞) < n := lt_of_lt_of_le hk hn
  have hlt : k < 2 := Nat.cast_lt.mp hk
  have hk_eq := congrArg (fun z : Cube n ↦ z ⟨k, hkn⟩) hxy
  simpa [hlt] using hk_eq

/-- For `2 ≤ n`, `cubeTwoEmbed n hn : Cube 2 → Cube n` is a closed topological embedding. -/
theorem isClosedEmbedding_cubeTwoEmbed (n : ℕ∞) (hn : 2 ≤ n) :
    Topology.IsClosedEmbedding (cubeTwoEmbed n hn) :=
  (continuous_cubeTwoEmbed n hn).isClosedEmbedding (injective_cubeTwoEmbed n hn)

/-- Exact range characterization of `cubeTwoEmbed n hn`: points of `Cube n` vanishing at all
coordinates `k.1 ≥ 2`. -/
theorem range_cubeTwoEmbed (n : ℕ∞) (hn : 2 ≤ n) :
    Set.range (cubeTwoEmbed n hn) = {y : Cube n | ∀ k : CubeIndex n, 2 ≤ k.1 → y k = 0} := by
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, rfl⟩ k hk
    exact cubeTwoEmbed_apply_ge hn x hk
  · refine ⟨fun k ↦ y ⟨k.1, lt_of_lt_of_le k.2 hn⟩, ?_⟩
    ext k
    by_cases hk : k.1 < 2
    · rw [cubeTwoEmbed_apply_lt hn _ hk]
    · rw [cubeTwoEmbed_apply_ge hn _ (not_lt.mp hk), hy k (not_lt.mp hk)]

/-- At `n = 2`, `cubeTwoEmbed 2 le_rfl` is the identity on `Cube 2`. -/
theorem cubeTwoEmbed_two (x : Cube 2) : cubeTwoEmbed 2 le_rfl x = x := by
  funext ⟨k, hk⟩
  exact cubeTwoEmbed_apply_lt le_rfl x (Nat.cast_lt.mp hk)

/-! ### Part 3: Hyperspaces $2^{I^n}$, $C(I^n)$, and $\mathcal{H}(I^n)$ -/

/-- The Vietoris hyperspace $2^{I^n}$ of nonempty compact subsets of `Cube n`, which is compact
Hausdorff, second-countable, and Polish. -/
abbrev CompactSubsets (n : ℕ∞) : Type := NonemptyCompacts (Cube n)

/-- Verification that `CompactSubsets n` is a compact space. -/
theorem compactSpace_compactSubsets (n : ℕ∞) : CompactSpace (CompactSubsets n) :=
  inferInstance

/-- Verification that `CompactSubsets n` is a Polish space. -/
theorem polishSpace_compactSubsets (n : ℕ∞) : PolishSpace (CompactSubsets n) :=
  inferInstance

/-- The continuum hyperspace $C(I^n)$ of all connected nonempty compact subsets (subcontinua) of
`Cube n`, carrying the subspace Vietoris topology from `CompactSubsets n`. -/
abbrev ContinuumSpace (n : ℕ∞) : Type :=
  {K : NonemptyCompacts (Cube n) | IsConnected (K : Set (Cube n))}

/-- In `NonemptyCompacts (Cube n)`, the subcontinua form a closed subset. -/
theorem isClosed_setOf_isConnected_cube (n : ℕ∞) :
    IsClosed {K : NonemptyCompacts (Cube n) | IsConnected (K : Set (Cube n))} :=
  NonemptyCompacts.isClosed_setOf_isConnected

/-- `ContinuumSpace n` is compact as a closed subspace of `NonemptyCompacts (Cube n)`. -/
scoped instance instCompactSpaceContinuumSpace (n : ℕ∞) : CompactSpace (ContinuumSpace n) :=
  isCompact_iff_compactSpace.mp (isClosed_setOf_isConnected_cube n).isCompact

/-- `ContinuumSpace n` is Hausdorff (`T2Space`). -/
theorem t2Space_continuumSpace (n : ℕ∞) : T2Space (ContinuumSpace n) :=
  inferInstance

/-- `ContinuumSpace n` is second-countable. -/
theorem secondCountableTopology_continuumSpace (n : ℕ∞) :
    SecondCountableTopology (ContinuumSpace n) :=
  inferInstance

/-- `ContinuumSpace n` is a Polish space as a closed subspace of the Polish hyperspace
`NonemptyCompacts (Cube n)`. -/
scoped instance instPolishSpaceContinuumSpace (n : ℕ∞) : PolishSpace (ContinuumSpace n) :=
  (isClosed_setOf_isConnected_cube n).polishSpace

/-- `ContinuumSpace n` is nonempty for every `n : ℕ∞`, containing the singleton `{cubeZero n}`. -/
scoped instance instNonemptyContinuumSpace (n : ℕ∞) : Nonempty (ContinuumSpace n) :=
  ⟨⟨({cubeZero n} : NonemptyCompacts (Cube n)),
    show IsConnected (({cubeZero n} : NonemptyCompacts (Cube n)) : Set (Cube n)) from
      isConnected_singleton⟩⟩

/-- The subspace $\mathcal{H}(I^n) \subseteq C(I^n)$ of all topologically homogeneous
subcontinua of `Cube n`. -/
def homogeneousContinua (n : ℕ∞) : Set (ContinuumSpace n) :=
  {K : ContinuumSpace n | TopologicalSpace.IsTopologicallyHomogeneous K.1}

/-- Definitional unfolding of `homogeneousContinua`. -/
lemma homogeneousContinua_def (n : ℕ∞) :
    homogeneousContinua n =
      {K : ContinuumSpace n | TopologicalSpace.IsTopologicallyHomogeneous K.1} :=
  rfl

/-- Characterization of `homogeneousContinua`: `K ∈ homogeneousContinua n` holds if and only if
for every `x, y : K.1`, there exists a self-homeomorphism `h : K.1 ≃ₜ K.1` sending `x` to `y`. -/
@[simp, grind =]
theorem mem_homogeneousContinua_iff {n : ℕ∞} {K : ContinuumSpace n} :
    K ∈ homogeneousContinua n ↔ ∀ x y : K.1, ∃ h : K.1 ≃ₜ K.1, h x = y :=
  TopologicalSpace.isTopologicallyHomogeneous_iff

/-- Typeclass form of membership in `homogeneousContinua n`. -/
lemma mem_homogeneousContinua_iff_isTopologicallyHomogeneous {n : ℕ∞} {K : ContinuumSpace n} :
    K ∈ homogeneousContinua n ↔ TopologicalSpace.IsTopologicallyHomogeneous K.1 :=
  Iff.rfl

/-- Induced pushforward embedding `ContinuumSpace 2 → ContinuumSpace n` for `2 ≤ n` via
`NonemptyCompacts.map (cubeTwoEmbed n hn)`. -/
def continuumTwoEmbed (n : ℕ∞) (hn : 2 ≤ n) : ContinuumSpace 2 → ContinuumSpace n :=
  fun K ↦
    ⟨NonemptyCompacts.map (cubeTwoEmbed n hn) (continuous_cubeTwoEmbed n hn) K.1,
      show IsConnected
        ((NonemptyCompacts.map (cubeTwoEmbed n hn) (continuous_cubeTwoEmbed n hn) K.1 :
          Set (Cube n)))
      from by
        rw [NonemptyCompacts.coe_map]
        exact K.2.image (cubeTwoEmbed n hn) (continuous_cubeTwoEmbed n hn).continuousOn⟩

/-- Definitional unfolding of the underlying `NonemptyCompacts` value of `continuumTwoEmbed`. -/
@[simp, grind =]
lemma val_continuumTwoEmbed (n : ℕ∞) (hn : 2 ≤ n) (K : ContinuumSpace 2) :
    (continuumTwoEmbed n hn K).1 =
      NonemptyCompacts.map (cubeTwoEmbed n hn) (continuous_cubeTwoEmbed n hn) K.1 :=
  rfl

/-- Set-level image formula for `continuumTwoEmbed`. -/
@[grind =]
lemma coe_continuumTwoEmbed (n : ℕ∞) (hn : 2 ≤ n) (K : ContinuumSpace 2) :
    ((continuumTwoEmbed n hn K).1 : Set (Cube n)) = cubeTwoEmbed n hn '' (K.1 : Set (Cube 2)) :=
  rfl

/-- For `2 ≤ n`, `continuumTwoEmbed n hn : ContinuumSpace 2 → ContinuumSpace n` is a closed
topological embedding. -/
theorem isClosedEmbedding_continuumTwoEmbed (n : ℕ∞) (hn : 2 ≤ n) :
    Topology.IsClosedEmbedding (continuumTwoEmbed n hn) := by
  have hmap : Topology.IsClosedEmbedding
      (NonemptyCompacts.map (cubeTwoEmbed n hn) (continuous_cubeTwoEmbed n hn)) :=
    (isClosedEmbedding_cubeTwoEmbed n hn).nonemptyCompacts_map
  have hcomp : Topology.IsClosedEmbedding (Subtype.val ∘ continuumTwoEmbed n hn) :=
    hmap.comp (isClosed_setOf_isConnected_cube 2).isClosedEmbedding_subtypeVal
  exact (isClosed_setOf_isConnected_cube n).isClosedEmbedding_subtypeVal.of_comp_iff.mp hcomp

/-- Canonical homeomorphism `K.1 ≃ₜ (continuumTwoEmbed n hn K).1` between a 2D continuum and its
embedded copy in `Cube n`. -/
noncomputable def continuumTwoEmbedSubspaceHomeomorph (n : ℕ∞) (hn : 2 ≤ n)
    (K : ContinuumSpace 2) : K.1 ≃ₜ (continuumTwoEmbed n hn K).1 :=
  let f : K.1 → Cube n := fun x ↦ cubeTwoEmbed n hn x.1
  have hf : Topology.IsEmbedding f :=
    (isClosedEmbedding_cubeTwoEmbed n hn).isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have hrng : Set.range f = ((continuumTwoEmbed n hn K).1 : Set (Cube n)) := by
    ext y
    simp [f]
  hf.toHomeomorph.trans (Homeomorph.setCongr hrng)

/-- For `2 ≤ n`, `continuumTwoEmbed n hn` preserves and reflects membership in
`homogeneousContinua`. -/
theorem continuumTwoEmbed_mem_homogeneousContinua_iff {n : ℕ∞} (hn : 2 ≤ n)
    (K : ContinuumSpace 2) :
    continuumTwoEmbed n hn K ∈ homogeneousContinua n ↔ K ∈ homogeneousContinua 2 := by
  rw [mem_homogeneousContinua_iff_isTopologicallyHomogeneous,
    mem_homogeneousContinua_iff_isTopologicallyHomogeneous]
  exact (continuumTwoEmbedSubspaceHomeomorph n hn K).isTopologicallyHomogeneous_iff.symm

/-- At `n = 2`, `continuumTwoEmbed 2 le_rfl` is the identity on `ContinuumSpace 2`. -/
theorem continuumTwoEmbed_two (K : ContinuumSpace 2) :
    continuumTwoEmbed 2 le_rfl K = K := by
  ext x
  simp [cubeTwoEmbed_two]

/-! ### Part 4: Domain-Authentic Non-Vacuity Witnesses ($2 \le n$) -/

/-- The circle of radius `1 / 4` centered at `(1 / 2, 1 / 2)` as a subset of `Cube 2`. -/
noncomputable def circleTwoSet : Set (Cube 2) :=
  {x : Cube 2 |
    ((x ⟨0, by norm_num⟩ : ℝ) - 1 / 2) ^ 2 + ((x ⟨1, by norm_num⟩ : ℝ) - 1 / 2) ^ 2 =
      (1 / 4) ^ 2}

/-- Explicit parameterization of `circleTwoSet` by `Circle`. -/
noncomputable def circleTwoMap (z : Circle) : Cube 2 :=
  cubeTwoHomeomorphProd.symm
    (⟨1 / 2 + 1 / 4 * (z : ℂ).re, by
        have hre : |(z : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm (z : ℂ)).trans_eq z.norm_coe
        obtain ⟨h1, h2⟩ := abs_le.mp hre
        constructor <;> linarith⟩,
      ⟨1 / 2 + 1 / 4 * (z : ℂ).im, by
        have him : |(z : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm (z : ℂ)).trans_eq z.norm_coe
        obtain ⟨h1, h2⟩ := abs_le.mp him
        constructor <;> linarith⟩)

/-- `circleTwoMap : Circle → Cube 2` is continuous. -/
theorem continuous_circleTwoMap : Continuous circleTwoMap := by
  refine cubeTwoHomeomorphProd.symm.continuous.comp ?_
  refine Continuous.prodMk ?_ ?_
  · refine Continuous.subtype_mk ?_ _
    exact continuous_const.add (continuous_const.mul
      (Complex.continuous_re.comp continuous_subtype_val))
  · refine Continuous.subtype_mk ?_ _
    exact continuous_const.add (continuous_const.mul
      (Complex.continuous_im.comp continuous_subtype_val))

/-- `circleTwoMap : Circle → Cube 2` is injective. -/
theorem injective_circleTwoMap : Injective circleTwoMap := by
  intro z w hzw
  have hprod := congrArg cubeTwoHomeomorphProd hzw
  simp only [circleTwoMap, Homeomorph.apply_symm_apply, Prod.mk.injEq, Subtype.ext_iff] at hprod
  have hre : (z : ℂ).re = (w : ℂ).re := by linarith [hprod.1]
  have him : (z : ℂ).im = (w : ℂ).im := by linarith [hprod.2]
  exact Circle.ext (Complex.ext hre him)

/-- `circleTwoMap : Circle → Cube 2` is a closed topological embedding. -/
theorem isClosedEmbedding_circleTwoMap : Topology.IsClosedEmbedding circleTwoMap :=
  continuous_circleTwoMap.isClosedEmbedding injective_circleTwoMap

/-- The range of `circleTwoMap` is `circleTwoSet`. -/
theorem range_circleTwoMap : Set.range circleTwoMap = circleTwoSet := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨z, rfl⟩
    simp only [circleTwoSet, mem_ofPred_eq, circleTwoMap, cubeTwoHomeomorphProd_symm_apply,
      ↓reduceIte, Nat.one_ne_zero]
    have hns : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
      simpa [Complex.normSq_apply] using Circle.normSq_coe z
    linear_combination (1 / 16 : ℝ) * hns
  · simp only [circleTwoSet, mem_ofPred_eq] at hx
    let w : ℂ := ⟨4 * ((x ⟨0, by norm_num⟩ : ℝ) - 1 / 2),
      4 * ((x ⟨1, by norm_num⟩ : ℝ) - 1 / 2)⟩
    have hns : Complex.normSq w = 1 := by
      rw [Complex.normSq_apply]
      dsimp [w]
      linear_combination 16 * hx
    have hnorm : ‖w‖ = 1 := by
      have hsq : ‖w‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, hns]
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg w])
    refine ⟨⟨w, mem_sphere_zero_iff_norm.mpr hnorm⟩, ?_⟩
    funext ⟨k, hk⟩
    have hlt : k < 2 := Nat.cast_lt.mp hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · apply Subtype.ext
      simp only [circleTwoMap, cubeTwoHomeomorphProd_symm_apply, ↓reduceIte, w]
      ring
    · apply Subtype.ext
      simp only [circleTwoMap, cubeTwoHomeomorphProd_symm_apply, Nat.one_ne_zero, ↓reduceIte, w]
      ring

/-- `circleTwoSet` is closed in `Cube 2`. -/
theorem isClosed_circleTwoSet : IsClosed circleTwoSet :=
  range_circleTwoMap ▸ isClosedEmbedding_circleTwoMap.isClosed_range

/-- `circleTwoSet` is connected in `Cube 2`. -/
theorem isConnected_circleTwoSet : IsConnected circleTwoSet :=
  range_circleTwoMap ▸ isConnected_range continuous_circleTwoMap

/-- The circle of radius `1 / 4` centered at `(1 / 2, 1 / 2)` in `Cube 2`, as an element of
`ContinuumSpace 2`. -/
noncomputable def circleContinuumTwo : ContinuumSpace 2 :=
  ⟨⟨⟨circleTwoSet, isClosed_circleTwoSet.isCompact⟩, isConnected_circleTwoSet.nonempty⟩,
    isConnected_circleTwoSet⟩

/-- Set-level characterization of `circleContinuumTwo` in `Cube 2`. -/
@[simp, grind =]
lemma coe_circleContinuumTwo :
    (circleContinuumTwo.1 : Set (Cube 2)) = circleTwoSet :=
  rfl

/-- For `2 ≤ n`, `circleContinuum n hn` is the circle of radius `1 / 4` centered at `(1 / 2, 1 / 2)`
in `Cube 2` pushed forward to `Cube n` via `continuumTwoEmbed n hn`. -/
noncomputable def circleContinuum (n : ℕ∞) (hn : 2 ≤ n) : ContinuumSpace n :=
  continuumTwoEmbed n hn circleContinuumTwo

/-- Definitional unfolding of `circleContinuum`. -/
lemma circleContinuum_def (n : ℕ∞) (hn : 2 ≤ n) :
    circleContinuum n hn = continuumTwoEmbed n hn circleContinuumTwo :=
  rfl

/-- Canonical homeomorphism `Circle ≃ₜ (circleContinuum n hn).1` for `2 ≤ n`. -/
noncomputable def circleHomeomorphCircleContinuum (n : ℕ∞) (hn : 2 ≤ n) :
    Circle ≃ₜ (circleContinuum n hn).1 :=
  let g : Circle → Cube n := cubeTwoEmbed n hn ∘ circleTwoMap
  have hg : Topology.IsEmbedding g :=
    (isClosedEmbedding_cubeTwoEmbed n hn).isEmbedding.comp
      isClosedEmbedding_circleTwoMap.isEmbedding
  have hrng : Set.range g = ((circleContinuum n hn).1 : Set (Cube n)) := by
    rw [range_comp, range_circleTwoMap]
    rfl
  hg.toHomeomorph.trans (Homeomorph.setCongr hrng)

/-- Non-vacuity positive witness: for every `n : ℕ∞` with `2 ≤ n`, `circleContinuum n hn` is a
homogeneous continuum in `homogeneousContinua n`. -/
theorem circleContinuum_mem_homogeneousContinua {n : ℕ∞} (hn : 2 ≤ n) :
    circleContinuum n hn ∈ homogeneousContinua n := by
  rw [mem_homogeneousContinua_iff_isTopologicallyHomogeneous]
  exact (circleHomeomorphCircleContinuum n hn).isTopologicallyHomogeneous

/-- Explicit parameterization of `[0, 1] × {0}` inside `Cube 2` by `unitInterval`. -/
def segmentTwoMap (t : unitInterval) : Cube 2 :=
  cubeTwoHomeomorphProd.symm (t, 0)

/-- `segmentTwoMap : unitInterval → Cube 2` is continuous. -/
theorem continuous_segmentTwoMap : Continuous segmentTwoMap :=
  cubeTwoHomeomorphProd.symm.continuous.comp (continuous_id.prodMk continuous_const)

/-- `segmentTwoMap : unitInterval → Cube 2` is injective. -/
theorem injective_segmentTwoMap : Injective segmentTwoMap := by
  intro t₁ t₂ ht
  have hprod := congrArg cubeTwoHomeomorphProd ht
  simpa [segmentTwoMap] using hprod

/-- The range of `segmentTwoMap` is `{x : Cube 2 | x ⟨1, _⟩ = 0}`. -/
theorem range_segmentTwoMap :
    Set.range segmentTwoMap = {x : Cube 2 | x ⟨1, by norm_num⟩ = 0} := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨t, rfl⟩
    simp [segmentTwoMap]
  · refine ⟨x ⟨0, by norm_num⟩, ?_⟩
    funext ⟨k, hk⟩
    have hlt : k < 2 := Nat.cast_lt.mp hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp [segmentTwoMap]
    · simp only [segmentTwoMap, cubeTwoHomeomorphProd_symm_apply, Nat.one_ne_zero, ↓reduceIte]
      exact hx.symm

/-- `{x : Cube 2 | x ⟨1, _⟩ = 0}` is closed in `Cube 2`. -/
theorem isClosed_segmentTwoSet : IsClosed {x : Cube 2 | x ⟨1, by norm_num⟩ = 0} :=
  isClosed_eq (continuous_apply (⟨1, by norm_num⟩ : CubeIndex 2)) continuous_const

/-- `{x : Cube 2 | x ⟨1, _⟩ = 0}` is connected in `Cube 2`. -/
theorem isConnected_segmentTwoSet :
    IsConnected {x : Cube 2 | x ⟨1, by norm_num⟩ = 0} :=
  range_segmentTwoMap ▸ isConnected_range continuous_segmentTwoMap

/-- The unit segment `[0, 1] × {0}` inside `Cube 2`, as an element of `ContinuumSpace 2`. -/
def segmentContinuumTwo : ContinuumSpace 2 :=
  ⟨⟨⟨{x : Cube 2 | x ⟨1, by norm_num⟩ = 0}, isClosed_segmentTwoSet.isCompact⟩,
      isConnected_segmentTwoSet.nonempty⟩,
    isConnected_segmentTwoSet⟩

/-- Set-level characterization of `segmentContinuumTwo` in `Cube 2`. -/
@[simp, grind =]
lemma coe_segmentContinuumTwo :
    (segmentContinuumTwo.1 : Set (Cube 2)) = {x : Cube 2 | x ⟨1, by norm_num⟩ = 0} :=
  rfl

/-- For `2 ≤ n`, `segmentContinuum n hn` is the unit segment `[0, 1] × {0}` in `Cube 2` pushed
forward to `Cube n` via `continuumTwoEmbed n hn`. -/
def segmentContinuum (n : ℕ∞) (hn : 2 ≤ n) : ContinuumSpace n :=
  continuumTwoEmbed n hn segmentContinuumTwo

/-- Definitional unfolding of `segmentContinuum`. -/
lemma segmentContinuum_def (n : ℕ∞) (hn : 2 ≤ n) :
    segmentContinuum n hn = continuumTwoEmbed n hn segmentContinuumTwo :=
  rfl

/-- Canonical homeomorphism `Icc (0 : ℝ) 1 ≃ₜ (segmentContinuum n hn).1` for `2 ≤ n`. -/
noncomputable def unitIntervalHomeomorphSegmentContinuum (n : ℕ∞) (hn : 2 ≤ n) :
    Icc (0 : ℝ) 1 ≃ₜ (segmentContinuum n hn).1 :=
  let g : unitInterval → Cube n := cubeTwoEmbed n hn ∘ segmentTwoMap
  have hg : Topology.IsEmbedding g :=
    (isClosedEmbedding_cubeTwoEmbed n hn).isEmbedding.comp
      (continuous_segmentTwoMap.isClosedEmbedding injective_segmentTwoMap).isEmbedding
  have hrng : Set.range g = ((segmentContinuum n hn).1 : Set (Cube n)) := by
    rw [range_comp, range_segmentTwoMap]
    rfl
  hg.toHomeomorph.trans (Homeomorph.setCongr hrng)

/-- Non-vacuity negative witness: for every `n : ℕ∞` with `2 ≤ n`, `segmentContinuum n hn` is a
continuum in `Cube n` that does not belong to `homogeneousContinua n`. -/
theorem segmentContinuum_notMem_homogeneousContinua {n : ℕ∞} (hn : 2 ≤ n) :
    segmentContinuum n hn ∉ homogeneousContinua n := by
  rw [mem_homogeneousContinua_iff_isTopologicallyHomogeneous,
    ← (unitIntervalHomeomorphSegmentContinuum n hn).isTopologicallyHomogeneous_iff]
  exact TopologicalSpace.not_isTopologicallyHomogeneous_Icc_zero_one

/-- For every `n : ℕ∞` with `2 ≤ n`, `homogeneousContinua n` is a proper nonempty subset of
`ContinuumSpace n`. -/
theorem exists_mem_and_notMem_homogeneousContinua {n : ℕ∞} (hn : 2 ≤ n) :
    (homogeneousContinua n).Nonempty ∧ (homogeneousContinua n)ᶜ.Nonempty :=
  ⟨⟨circleContinuum n hn, circleContinuum_mem_homogeneousContinua hn⟩,
    ⟨segmentContinuum n hn, segmentContinuum_notMem_homogeneousContinua hn⟩⟩

end Papers.arxiv_2103_01202
