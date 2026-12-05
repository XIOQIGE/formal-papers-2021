module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Babenko, Vira Babenko, Oleg
   Kovalenko, "Fixed Point Theorems in M-distance Spaces", arXiv:2103.13914,
   https://arxiv.org/abs/2103.13914. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_13914.Examples
public import Papers.arxiv_2103_13914.MDistanceSpaces

/-!
# Contraction Mapping and Multiple Fixed Point Theorems in FM-Distance Spaces

This module formalizes Section 3 of Vladyslav Babenko, Vira Babenko, and Oleg Kovalenko,
*Fixed Point Theorems in M-distance Spaces*, `arXiv:2103.13914v1`:

1. **Contraction operators and general fixed point theorems**: `IsContractionOp` (`L(N(M))`) on
   `M → M`, the subtype bridge `IsConeContractionOp` on `posCone M → posCone M`, the general
   contraction mapping theorem (`general_contraction`), orbital continuity
   (`IsOrbitallyFixedContinuous`, `IsOrbitallyContinuous`), and the orbital-continuity
   contraction theorem (`exists_fixedPt_of_orbitalContraction` and
   `existsUnique_fixedPt_of_strongContraction_of_orbital`).
2. **Partially ordered `FM`-distance spaces**: regularity (`MDistance.IsUpperRegular`,
   `MDistance.IsLowerRegular`, `MDistance.IsRegular`), the monotone contraction theorem
   (`monotone_contraction_exists_fixedPt`, `monotone_contraction_unique_comparable`,
   `monotone_contraction_existsUnique_of_upperRiesz`), and the monotone orbital-continuity
   theorem (`monotone_orbital_contraction_exists_fixedPt`).
3. **Multiple fixed point theorems**: `mixedLe`, `MixedTuple`, `sigmaLift`,
   `IsSigmaMultipleFixedPoint`, `IsPMonotone`, regularity and Riesz transport onto product
   `FM`-spaces, and the multiple fixed point theorems for `prodCoordMDistance`,
   `prodSumMDistance`, and `prodSupMDistance`.
4. **Benchmark instantiations**: real scalar operators `c * ·` (`0 ≤ c < 1`), regularity on `ℝ`,
   and the classical Banach contraction principle via `metricMMetric`.

## Main declarations

- `Papers.arxiv_2103_13914.IsContractionOp`, `Papers.arxiv_2103_13914.IsConeContractionOp`,
  `Papers.arxiv_2103_13914.toPosConeMap`, `Papers.arxiv_2103_13914.extendPosConeMap`.
- `Papers.arxiv_2103_13914.general_contraction`,
  `Papers.arxiv_2103_13914.general_contraction_of_point`,
  `Papers.arxiv_2103_13914.IsOrbitallyFixedContinuous`,
  `Papers.arxiv_2103_13914.IsOrbitallyContinuous`,
  `Papers.arxiv_2103_13914.exists_fixedPt_of_orbitalContraction`,
  `Papers.arxiv_2103_13914.existsUnique_fixedPt_of_strongContraction_of_orbital`.
- `Papers.arxiv_2103_13914.MDistance.IsRegular`,
  `Papers.arxiv_2103_13914.monotone_contraction_exists_fixedPt`,
  `Papers.arxiv_2103_13914.monotone_contraction_unique_comparable`,
  `Papers.arxiv_2103_13914.monotone_contraction_existsUnique_of_upperRiesz`,
  `Papers.arxiv_2103_13914.monotone_orbital_contraction_exists_fixedPt`.
- `Papers.arxiv_2103_13914.mixedLe`, `Papers.arxiv_2103_13914.MixedTuple`,
  `Papers.arxiv_2103_13914.sigmaLift`,
  `Papers.arxiv_2103_13914.IsSigmaMultipleFixedPoint`,
  `Papers.arxiv_2103_13914.IsPMonotone`,
  `Papers.arxiv_2103_13914.multipleFixedPoint_exists_fixedPt`,
  `Papers.arxiv_2103_13914.multipleFixedPoint_unique_comparable`,
  `Papers.arxiv_2103_13914.multipleFixedPoint_existsUnique_of_upperRiesz`,
  `Papers.arxiv_2103_13914.multipleFixedPoint_sum_exists_fixedPt`,
  `Papers.arxiv_2103_13914.multipleFixedPoint_sup_exists_fixedPt`.

## Source correspondence

- Section 3.1, Definition 14 & Theorem 1 (`th::generalContraction`): `IsContractionOp`,
  `IsConeContractionOp`, `toPosConeMap`, `extendPosConeMap`, `general_contraction_*`.
- Section 3.1, (`orbitalContinuity`) & Theorem 2 (`th::continuousF`):
  `IsOrbitallyFixedContinuous`, `IsOrbitallyContinuous`, `exists_fixedPt_of_orbitalContraction`,
  `existsUnique_fixedPt_of_strongContraction_of_orbital*`.
- Section 3.2, Definitions 15–16 & Theorems 3–4 (`th::monotoneMappingContraction`):
  `MDistance.IsUpperRegular`, `MDistance.IsLowerRegular`, `MDistance.IsRegular`,
  `monotone_contraction_*`, `monotone_orbital_contraction_exists_fixedPt`.
- Section 3.3, Theorem 5 (`th::multipleFixedPoint`) & Remark 4: `mixedLe`, `MixedTuple`,
  `sigmaLift`, `IsSigmaMultipleFixedPoint`, `IsPMonotone`, `prod*_mixed_isRegular`,
  `multipleFixedPoint_*`, `multipleFixedPoint_sum_*`, `multipleFixedPoint_sup_*`.
-/

public section

open Filter Set
open scoped Topology Papers.arxiv_2103_13914

namespace Papers.arxiv_2103_13914

/-! ### Section 3.1: Contraction operators and subtype bridge on `posCone M` -/

section ContractionOperators

/-- An operator `lam : M → M` belongs to the contraction operator class `L(N(M))` if it preserves
`posCone M`, is monotone on `posCone M`, preserves membership in `N`, and generates a Cauchy
series `∑ lam^[n + 1] a` for every `a ∈ posCone M`. -/
structure IsContractionOp {M : Type*} [AddMonoid M] [PartialOrder M]
    (N : NullSeqFamily M) (lam : M → M) : Prop where
  /-- `lam` maps `posCone M` into itself. -/
  mapsTo_posCone : ∀ ⦃x : M⦄, 0 ≤ x → 0 ≤ lam x
  /-- `lam` is non-decreasing on `posCone M`. -/
  monoOn_posCone : ∀ ⦃x y : M⦄, 0 ≤ x → x ≤ y → lam x ≤ lam y
  /-- `lam` preserves membership in the null-sequence family `N`. -/
  mem_of_mem : ∀ ⦃u : ℕ → M⦄, u ∈ N → (fun n ↦ lam (u n)) ∈ N
  /-- For every `a ∈ posCone M`, `∑ lam^[n + 1] a` is a Cauchy series with respect to `N`. -/
  isCauchySeries_iterate : ∀ ⦃a : M⦄, 0 ≤ a → IsCauchySeries N (fun n ↦ lam^[n + 1] a)

theorem isContractionOp_def {M : Type*} [AddMonoid M] [PartialOrder M]
    (N : NullSeqFamily M) (lam : M → M) :
    IsContractionOp N lam ↔
      (∀ ⦃x : M⦄, 0 ≤ x → 0 ≤ lam x) ∧
        (∀ ⦃x y : M⦄, 0 ≤ x → x ≤ y → lam x ≤ lam y) ∧
        (∀ ⦃u : ℕ → M⦄, u ∈ N → (fun n ↦ lam (u n)) ∈ N) ∧
        (∀ ⦃a : M⦄, 0 ≤ a → IsCauchySeries N (fun n ↦ lam^[n + 1] a)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

private theorem iterate_nonneg_of_mapsTo {M : Type*} [Zero M] [LE M] {lam : M → M}
    (hpos : ∀ ⦃x : M⦄, 0 ≤ x → 0 ≤ lam x) {a : M} (ha : 0 ≤ a) :
    ∀ n : ℕ, 0 ≤ lam^[n] a
  | 0 => ha
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact hpos (iterate_nonneg_of_mapsTo hpos ha n)

namespace IsContractionOp

variable {M : Type*} [AddMonoid M] [PartialOrder M] {N : NullSeqFamily M} {lam : M → M}

/-- Iterates of `lam ∈ L(N(M))` stay in `posCone M`. -/
theorem iterate_nonneg (hlam : IsContractionOp N lam) {a : M} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ lam^[n] a :=
  iterate_nonneg_of_mapsTo hlam.mapsTo_posCone ha n

/-- For `a ∈ posCone M`, `(fun n ↦ lam^[n + 1] a)` belongs to `N`. -/
theorem iterate_mem (hlam : IsContractionOp N lam) {a : M} (ha : 0 ≤ a) :
    (fun n ↦ lam^[n + 1] a) ∈ N :=
  (hlam.isCauchySeries_iterate ha).term_mem

/-- For `a ∈ posCone M`, the zero-indexed series `∑ lam^[n] a` is also a Cauchy series. -/
theorem isCauchySeries_iterate_zero [AddLeftMono M] (hlam : IsContractionOp N lam)
    {a : M} (ha : 0 ≤ a) : IsCauchySeries N (fun n ↦ lam^[n] a) :=
  (isCauchySeries_succ_iff N ha).mp (hlam.isCauchySeries_iterate ha)

end IsContractionOp

/-- Subtype formulation of `L(N(M))` for maps `φ : posCone M → posCone M`. -/
structure IsConeContractionOp {M : Type*} [AddMonoid M] [PartialOrder M]
    (N : NullSeqFamily M) (φ : posCone M → posCone M) : Prop where
  /-- `φ` is monotone on `posCone M`. -/
  mono : Monotone φ
  /-- `φ` preserves null sequences viewed inside `posCone M`. -/
  mem_of_mem : ∀ ⦃u : ℕ → M⦄ (hu : u ∈ N),
    (fun n ↦ (φ ⟨u n, mem_posCone_iff.mpr (N.nonneg hu n)⟩ : M)) ∈ N
  /-- For every `a ∈ posCone M`, `∑ φ^[n + 1] a` is a Cauchy series with respect to `N`. -/
  isCauchySeries_iterate : ∀ a : posCone M, IsCauchySeries N (fun n ↦ (φ^[n + 1] a : M))

/-- Restrict an operator `lam : M → M` preserving `posCone M` to `posCone M → posCone M`. -/
def toPosConeMap {M : Type*} [Zero M] [LE M] (lam : M → M)
    (hpos : ∀ ⦃x : M⦄, 0 ≤ x → 0 ≤ lam x) : posCone M → posCone M :=
  fun x ↦ ⟨lam x.1, mem_posCone_iff.mpr (hpos (mem_posCone_iff.mp x.2))⟩

@[simp]
theorem toPosConeMap_apply {M : Type*} [Zero M] [LE M] (lam : M → M)
    (hpos : ∀ ⦃x : M⦄, 0 ≤ x → 0 ≤ lam x) (x : posCone M) :
    ((toPosConeMap lam hpos x : posCone M) : M) = lam x.1 := by rfl

/-- Iterating `toPosConeMap lam hpos` agrees with iterating `lam`. -/
theorem toPosConeMap_iterate {M : Type*} [Zero M] [LE M] (lam : M → M)
    (hpos : ∀ ⦃x : M⦄, 0 ≤ x → 0 ≤ lam x) (x : posCone M) :
    ∀ n : ℕ, (((toPosConeMap lam hpos)^[n] x : posCone M) : M) = lam^[n] x.1
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', toPosConeMap_apply,
      toPosConeMap_iterate lam hpos x n]

/-- `toPosConeMap lam hpos` satisfies `IsConeContractionOp N` iff `lam` satisfies
`IsContractionOp N`. -/
theorem isConeContractionOp_toPosConeMap_iff {M : Type*} [AddMonoid M] [PartialOrder M]
    (N : NullSeqFamily M) (lam : M → M) (hpos : ∀ ⦃x : M⦄, 0 ≤ x → 0 ≤ lam x) :
    IsConeContractionOp N (toPosConeMap lam hpos) ↔ IsContractionOp N lam := by
  refine ⟨fun h ↦ ⟨hpos, fun x y hx hxy ↦ ?_, fun u hu ↦ ?_, fun a ha ↦ ?_⟩,
      fun h ↦ ⟨fun a b hab ↦ h.monoOn_posCone (mem_posCone_iff.mp a.2) hab,
        fun u hu ↦ ?_, fun a ↦ ?_⟩⟩
  · exact h.mono (show (⟨x, mem_posCone_iff.mpr hx⟩ : posCone M) ≤
      ⟨y, mem_posCone_iff.mpr (hx.trans hxy)⟩ from hxy)
  · simpa only [toPosConeMap_apply] using h.mem_of_mem hu
  · simpa only [toPosConeMap_iterate] using h.isCauchySeries_iterate ⟨a, mem_posCone_iff.mpr ha⟩
  · simpa only [toPosConeMap_apply] using h.mem_of_mem hu
  · simpa only [toPosConeMap_iterate] using h.isCauchySeries_iterate (mem_posCone_iff.mp a.2)

/-- Extend a cone map `φ : posCone M → posCone M` to a total map `M → M` by zero outside `M_+`. -/
noncomputable def extendPosConeMap {M : Type*} [Zero M] [LE M]
    (φ : posCone M → posCone M) (x : M) : M := by
  classical
  exact if hx : 0 ≤ x then (φ ⟨x, mem_posCone_iff.mpr hx⟩ : M) else 0

/-- On elements of `posCone M`, `extendPosConeMap φ` agrees with `φ`. -/
theorem extendPosConeMap_of_nonneg {M : Type*} [Zero M] [LE M] (φ : posCone M → posCone M)
    {x : M} (hx : 0 ≤ x) :
    extendPosConeMap φ x = (φ ⟨x, mem_posCone_iff.mpr hx⟩ : M) := by
  classical
  dsimp [extendPosConeMap]; split_ifs; rfl

/-- `extendPosConeMap φ` maps `posCone M` into itself. -/
theorem extendPosConeMap_nonneg {M : Type*} [Zero M] [LE M] (φ : posCone M → posCone M)
    ⦃x : M⦄ (hx : 0 ≤ x) : 0 ≤ extendPosConeMap φ x := by
  rw [extendPosConeMap_of_nonneg φ hx]
  exact mem_posCone_iff.mp (φ ⟨x, mem_posCone_iff.mpr hx⟩).2

/-- Iterating `extendPosConeMap φ` on `x ∈ posCone M` agrees with iterating `φ`. -/
theorem extendPosConeMap_iterate_of_nonneg {M : Type*} [Zero M] [LE M]
    (φ : posCone M → posCone M) {x : M} (hx : 0 ≤ x) :
    ∀ n : ℕ, (extendPosConeMap φ)^[n] x = (φ^[n] ⟨x, mem_posCone_iff.mpr hx⟩ : M)
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      extendPosConeMap_iterate_of_nonneg φ hx n,
      extendPosConeMap_of_nonneg φ (mem_posCone_iff.mp (φ^[n] ⟨x, mem_posCone_iff.mpr hx⟩).2)]

/-- `extendPosConeMap φ` satisfies `IsContractionOp N` iff `φ` satisfies
`IsConeContractionOp N`. -/
theorem isContractionOp_extendPosConeMap_iff {M : Type*} [AddMonoid M] [PartialOrder M]
    (N : NullSeqFamily M) (φ : posCone M → posCone M) :
    IsContractionOp N (extendPosConeMap φ) ↔ IsConeContractionOp N φ := by
  refine ⟨fun h ↦ ⟨fun a b hab ↦ ?_, fun u hu ↦ ?_, fun a ↦ ?_⟩,
      fun h ↦ ⟨extendPosConeMap_nonneg φ, fun x y hx hxy ↦ ?_, fun u hu ↦ ?_, fun a ha ↦ ?_⟩⟩
  · have hle := h.monoOn_posCone (mem_posCone_iff.mp a.2) hab
    rwa [extendPosConeMap_of_nonneg φ (mem_posCone_iff.mp a.2),
      extendPosConeMap_of_nonneg φ (mem_posCone_iff.mp b.2)] at hle
  · have heq : (fun n ↦ extendPosConeMap φ (u n)) =
        fun n ↦ (φ ⟨u n, mem_posCone_iff.mpr (N.nonneg hu n)⟩ : M) :=
      funext fun n ↦ extendPosConeMap_of_nonneg φ (N.nonneg hu n)
    simpa only [heq] using h.mem_of_mem hu
  · have heq : (fun n ↦ (extendPosConeMap φ)^[n + 1] a.1) = fun n ↦ (φ^[n + 1] a : M) :=
      funext fun n ↦ extendPosConeMap_iterate_of_nonneg φ (mem_posCone_iff.mp a.2) (n + 1)
    simpa only [heq] using h.isCauchySeries_iterate (mem_posCone_iff.mp a.2)
  · rw [extendPosConeMap_of_nonneg φ hx, extendPosConeMap_of_nonneg φ (hx.trans hxy)]
    exact h.mono (show (⟨x, mem_posCone_iff.mpr hx⟩ : posCone M) ≤
      ⟨y, mem_posCone_iff.mpr (hx.trans hxy)⟩ from hxy)
  · have heq : (fun n ↦ extendPosConeMap φ (u n)) =
        fun n ↦ (φ ⟨u n, mem_posCone_iff.mpr (N.nonneg hu n)⟩ : M) :=
      funext fun n ↦ extendPosConeMap_of_nonneg φ (N.nonneg hu n)
    rw [heq]; exact h.mem_of_mem hu
  · have heq : (fun n ↦ (extendPosConeMap φ)^[n + 1] a) =
        fun n ↦ (φ^[n + 1] ⟨a, mem_posCone_iff.mpr ha⟩ : M) :=
      funext fun n ↦ extendPosConeMap_iterate_of_nonneg φ ha (n + 1)
    rw [heq]; exact h.isCauchySeries_iterate ⟨a, mem_posCone_iff.mpr ha⟩

/-- Restricting `extendPosConeMap φ` back to `posCone M` recovers `φ`. -/
theorem toPosConeMap_extendPosConeMap {M : Type*} [Zero M] [LE M] (φ : posCone M → posCone M) :
    toPosConeMap (extendPosConeMap φ) (extendPosConeMap_nonneg φ) = φ := by
  ext x; exact extendPosConeMap_of_nonneg φ (mem_posCone_iff.mp x.2)

/-- Extending `toPosConeMap lam hpos` agrees with `lam` on `posCone M`. -/
theorem extendPosConeMap_toPosConeMap_eqOn {M : Type*} [Zero M] [LE M] (lam : M → M)
    (hpos : ∀ ⦃x : M⦄, 0 ≤ x → 0 ≤ lam x) {x : M} (hx : 0 ≤ x) :
    extendPosConeMap (toPosConeMap lam hpos) x = lam x := by
  rw [extendPosConeMap_of_nonneg _ hx, toPosConeMap_apply]

end ContractionOperators

/-! ### Section 3.1: Picard iteration bounds and general contraction mapping theorems -/

section GeneralContraction

private theorem dist_iterate_succ_le_of_step {X M : Type*} [AddMonoid M] [PartialOrder M]
    {d : MDistance X M} {f : X → X} {lam : M → M}
    (hpos : ∀ ⦃a : M⦄, 0 ≤ a → 0 ≤ lam a) (hmono : ∀ ⦃a b : M⦄, 0 ≤ a → a ≤ b → lam a ≤ lam b)
    {x₀ : X} (hstep : ∀ n : ℕ,
      d.dist (f^[n + 1] x₀) (f^[n + 2] x₀) ≤ lam (d.dist (f^[n] x₀) (f^[n + 1] x₀))) :
    ∀ n : ℕ, d.dist (f^[n + 1] x₀) (f^[n + 2] x₀) ≤ lam^[n + 1] (d.dist x₀ (f x₀))
  | 0 => by simpa using hstep 0
  | n + 1 => by
    have hle := hmono (d.dist_nonneg (f^[n + 1] x₀) (f^[n + 2] x₀))
      (dist_iterate_succ_le_of_step hpos hmono hstep n)
    rw [← Function.iterate_succ_apply' lam (n + 1) (d.dist x₀ (f x₀))] at hle
    exact (hstep (n + 1)).trans hle

private theorem dist_iterate_le_of_contraction {X M : Type*} [AddMonoid M] [PartialOrder M]
    {d : MDistance X M} {f : X → X} {lam : M → M}
    (hpos : ∀ ⦃a : M⦄, 0 ≤ a → 0 ≤ lam a) (hmono : ∀ ⦃a b : M⦄, 0 ≤ a → a ≤ b → lam a ≤ lam b)
    (hcontr : ∀ x y : X, d.dist (f x) (f y) ≤ lam (d.dist x y)) (x y : X) :
    ∀ n : ℕ, d.dist (f^[n] x) (f^[n] y) ≤ lam^[n] (d.dist x y)
  | 0 => le_rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply' f n x, Function.iterate_succ_apply' f n y,
      Function.iterate_succ_apply' lam n (d.dist x y)]
    exact (hcontr (f^[n] x) (f^[n] y)).trans (hmono (d.dist_nonneg (f^[n] x) (f^[n] y))
      (dist_iterate_le_of_contraction hpos hmono hcontr x y n))

private theorem isCauchySeq_iterate_of_step_cauchy {X M : Type*} [AddMonoid M] [PartialOrder M]
    [AddLeftMono M] [AddRightMono M] {d : MDistance X M} {N : NullSeqFamily M}
    (hd : d.IsFMSpace N) {f : X → X} {lam : M → M}
    (hpos : ∀ ⦃a : M⦄, 0 ≤ a → 0 ≤ lam a) (hmono : ∀ ⦃a b : M⦄, 0 ≤ a → a ≤ b → lam a ≤ lam b)
    {x₀ : X} (hstep : ∀ n : ℕ,
      d.dist (f^[n + 1] x₀) (f^[n + 2] x₀) ≤ lam (d.dist (f^[n] x₀) (f^[n + 1] x₀)))
    (hcauchy : IsCauchySeries N (fun n ↦ lam^[n + 1] (d.dist x₀ (f x₀)))) :
    d.IsCauchySeq N (fun n ↦ f^[n] x₀) :=
  hd.isCauchySeq_of_isCauchySeries_step <|
    (isCauchySeries_succ_iff N (d.dist_nonneg (f^[0] x₀) (f^[1] x₀))).mp <|
      hcauchy.of_le (fun n ↦ d.dist_nonneg (f^[n + 1] x₀) (f^[n + 2] x₀))
        (dist_iterate_succ_le_of_step hpos hmono hstep)

private theorem fixedPt_unique_of_strongContraction {X M : Type*} [AddMonoid M] [PartialOrder M]
    {d : MDistance X M} {N : NullSeqFamily M} {f : X → X} {lam : M → M}
    (hpos : ∀ ⦃a : M⦄, 0 ≤ a → 0 ≤ lam a) (hmono : ∀ ⦃a b : M⦄, 0 ≤ a → a ≤ b → lam a ≤ lam b)
    (hcontr : ∀ x y : X, d.dist (f x) (f y) ≤ lam (d.dist x y))
    (hcauchy : ∀ ⦃a : M⦄, 0 ≤ a → IsCauchySeries N (fun n ↦ lam^[n + 1] a))
    {y₁ y₂ : X} (hy₁ : Function.IsFixedPt f y₁) (hy₂ : Function.IsFixedPt f y₂) : y₁ = y₂ := by
  have hle : ∀ n : ℕ, d.dist y₁ y₂ ≤ lam^[n + 1] (d.dist y₁ y₂) := fun n ↦ by
    calc d.dist y₁ y₂ = d.dist (f^[n + 1] y₁) (f^[n + 1] y₂) := by
          rw [hy₁.iterate (n + 1), hy₂.iterate (n + 1)]
      _ ≤ lam^[n + 1] (d.dist y₁ y₂) :=
        dist_iterate_le_of_contraction hpos hmono hcontr y₁ y₂ (n + 1)
  exact d.dist_eq_zero.mp (N.eq_zero_of_const_mem
    (N.mem_of_le (hcauchy (d.dist_nonneg y₁ y₂)).term_mem (fun _ ↦ d.dist_nonneg y₁ y₂) hle))

/-- Any `lam`-contraction for `lam ∈ L(N(M))` has at most one fixed point. -/
theorem general_contraction_unique {X M : Type*} [AddMonoid M] [PartialOrder M]
    {d : MDistance X M} {N : NullSeqFamily M} {f : X → X} {lam : M → M}
    (hlam : IsContractionOp N lam) (hf : ∀ x y : X, d.dist (f x) (f y) ≤ lam (d.dist x y))
    {y₁ y₂ : X} (hy₁ : Function.IsFixedPt f y₁) (hy₂ : Function.IsFixedPt f y₂) : y₁ = y₂ :=
  fixedPt_unique_of_strongContraction hlam.mapsTo_posCone hlam.monoOn_posCone hf
    hlam.isCauchySeries_iterate hy₁ hy₂

section WithPartiallyOrderedMonoid

variable {X M : Type*} [AddMonoid M] [PartialOrder M] [IsPartiallyOrderedMonoid M]

/-- In a complete `FM`-distance space, if `f` is a `lam`-contraction for `lam ∈ L(N(M))`, then
for every initial point `x₀ : X` the Picard sequence `f^[n] x₀` converges to a fixed point of `f`.
-/
theorem general_contraction_picard_converges {d : MDistance X M} {N : NullSeqFamily M}
    (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) {f : X → X} {lam : M → M}
    (hlam : IsContractionOp N lam)
    (hf : ∀ x y : X, d.dist (f x) (f y) ≤ lam (d.dist x y)) (x₀ : X) :
    ∃ xbar : X, Function.IsFixedPt f xbar ∧ d.ConvergesTo N (fun n ↦ f^[n] x₀) xbar := by
  have hstep : ∀ n : ℕ, d.dist (f^[n + 1] x₀) (f^[n + 2] x₀) ≤
      lam (d.dist (f^[n] x₀) (f^[n + 1] x₀)) := fun n ↦ by
    simpa only [Function.iterate_succ_apply'] using hf (f^[n] x₀) (f^[n + 1] x₀)
  rw [MDistance.isComplete_def] at hcomp
  obtain ⟨xbar, hconv⟩ := hcomp <| isCauchySeq_iterate_of_step_cauchy hd hlam.mapsTo_posCone
    hlam.monoOn_posCone hstep (hlam.isCauchySeries_iterate (d.dist_nonneg x₀ (f x₀)))
  have hconv_shift := (d.convergesTo_shift_iff N (fun n ↦ f^[n] x₀) xbar 1).mpr hconv
  rw [MDistance.convergesTo_def] at hconv
  have hconv_f : d.ConvergesTo N (fun n ↦ f^[n + 1] x₀) (f xbar) := by
    rw [MDistance.convergesTo_def]
    refine N.mem_of_le (hlam.mem_of_mem hconv) (fun n ↦ d.dist_nonneg (f^[n + 1] x₀) (f xbar))
      fun n ↦ ?_
    rw [Function.iterate_succ_apply' f n x₀]; exact hf (f^[n] x₀) xbar
  exact ⟨xbar, d.convergesTo_unique hd.hasFrechetWilson hconv_f hconv_shift,
    by rwa [MDistance.convergesTo_def]⟩

/-- Point-based general contraction theorem without requiring `[Nonempty X]`: given `x₀ : X`, `f`
has a unique fixed point and every Picard sequence `f^[n] x` converges to it. -/
theorem general_contraction_of_point {d : MDistance X M} {N : NullSeqFamily M}
    (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) {f : X → X} {lam : M → M}
    (hlam : IsContractionOp N lam)
    (hf : ∀ x y : X, d.dist (f x) (f y) ≤ lam (d.dist x y)) (x₀ : X) :
    (∃! xbar : X, Function.IsFixedPt f xbar) ∧
      ∀ xbar : X, Function.IsFixedPt f xbar → ∀ x : X, d.ConvergesTo N (fun n ↦ f^[n] x) xbar := by
  obtain ⟨xbar, hfix, _⟩ := general_contraction_picard_converges hd hcomp hlam hf x₀
  refine ⟨⟨xbar, hfix, fun y hy ↦ general_contraction_unique hlam hf hy hfix⟩, fun y hy x ↦ ?_⟩
  obtain ⟨z, hzfix, hzconv⟩ := general_contraction_picard_converges hd hcomp hlam hf x
  rwa [general_contraction_unique hlam hf hzfix hy] at hzconv

/-- General contraction mapping theorem in complete `FM`-distance spaces: a `lam`-contraction
for `lam ∈ L(N(M))` on a nonempty complete `FM`-distance space has a unique fixed point, and every
Picard sequence `f^[n] x₀` converges to it. -/
theorem general_contraction [Nonempty X] {d : MDistance X M} {N : NullSeqFamily M}
    (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) {f : X → X} {lam : M → M}
    (hlam : IsContractionOp N lam)
    (hf : ∀ x y : X, d.dist (f x) (f y) ≤ lam (d.dist x y)) :
    ∃! xbar : X, Function.IsFixedPt f xbar ∧
      ∀ x₀ : X, d.ConvergesTo N (fun n ↦ f^[n] x₀) xbar := by
  obtain ⟨⟨xbar, hfix, huniq⟩, hconv_all⟩ :=
    general_contraction_of_point hd hcomp hlam hf (Classical.arbitrary X)
  exact ⟨xbar, ⟨hfix, hconv_all xbar hfix⟩, fun y ⟨hyfix, _⟩ ↦ huniq y hyfix⟩

/-- Unique-fixed-point formulation of the general contraction mapping theorem. -/
theorem general_contraction_existsUnique_fixedPt [Nonempty X] {d : MDistance X M}
    {N : NullSeqFamily M} (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) {f : X → X} {lam : M → M}
    (hlam : IsContractionOp N lam)
    (hf : ∀ x y : X, d.dist (f x) (f y) ≤ lam (d.dist x y)) :
    ∃! xbar : X, Function.IsFixedPt f xbar :=
  (general_contraction_of_point hd hcomp hlam hf (Classical.arbitrary X)).1

/-- Cone-operator formulation of the general contraction mapping theorem for a map
`φ : posCone M → posCone M` in `IsConeContractionOp N`. -/
theorem general_contraction_cone [Nonempty X] {d : MDistance X M} {N : NullSeqFamily M}
    (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) {f : X → X} {φ : posCone M → posCone M}
    (hφ : IsConeContractionOp N φ)
    (hf : ∀ x y : X,
      d.dist (f x) (f y) ≤ (φ ⟨d.dist x y, mem_posCone_iff.mpr (d.dist_nonneg x y)⟩ : M)) :
    ∃! xbar : X, Function.IsFixedPt f xbar ∧
      ∀ x₀ : X, d.ConvergesTo N (fun n ↦ f^[n] x₀) xbar := by
  refine general_contraction hd hcomp ((isContractionOp_extendPosConeMap_iff N φ).mpr hφ)
    fun x y ↦ ?_
  rw [extendPosConeMap_of_nonneg φ (d.dist_nonneg x y)]; exact hf x y

end WithPartiallyOrderedMonoid

end GeneralContraction

/-! ### Section 3.1: Orbital continuity and relaxed contraction theorems -/

section OrbitalContinuity

/-- Orbital fixed-point continuity of `f : X → X`: whenever an orbit `f^[n] x` converges to `a`
with respect to `N`, `a` is a fixed point of `f`. -/
def IsOrbitallyFixedContinuous {X M : Type*} [AddMonoid M] [PartialOrder M]
    (d : MDistance X M) (N : NullSeqFamily M) (f : X → X) : Prop :=
  ∀ ⦃x a : X⦄, d.ConvergesTo N (fun n ↦ f^[n] x) a → f a = a

theorem isOrbitallyFixedContinuous_def {X M : Type*} [AddMonoid M] [PartialOrder M]
    (d : MDistance X M) (N : NullSeqFamily M) (f : X → X) :
    IsOrbitallyFixedContinuous d N f ↔
      ∀ ⦃x a : X⦄, d.ConvergesTo N (fun n ↦ f^[n] x) a → f a = a := by rfl

/-- Standard orbital continuity of `f : X → X`: if `f^[n] x` converges to `a` with respect to
`N`, then `f (f^[n] x)` converges to `f a`. -/
def IsOrbitallyContinuous {X M : Type*} [AddMonoid M] [PartialOrder M]
    (d : MDistance X M) (N : NullSeqFamily M) (f : X → X) : Prop :=
  ∀ ⦃x a : X⦄, d.ConvergesTo N (fun n ↦ f^[n] x) a →
    d.ConvergesTo N (fun n ↦ f (f^[n] x)) (f a)

theorem isOrbitallyContinuous_def {X M : Type*} [AddMonoid M] [PartialOrder M]
    (d : MDistance X M) (N : NullSeqFamily M) (f : X → X) :
    IsOrbitallyContinuous d N f ↔
      ∀ ⦃x a : X⦄, d.ConvergesTo N (fun n ↦ f^[n] x) a →
        d.ConvergesTo N (fun n ↦ f (f^[n] x)) (f a) := by rfl

/-- Under `HasFrechetWilson`, standard orbital continuity implies orbital fixed-point continuity.
-/
theorem IsOrbitallyContinuous.isOrbitallyFixedContinuous {X M : Type*} [AddMonoid M]
    [PartialOrder M] {d : MDistance X M} {N : NullSeqFamily M}
    (hd : d.HasFrechetWilson N) {f : X → X} (hf : IsOrbitallyContinuous d N f) :
    IsOrbitallyFixedContinuous d N f := by
  intro x a hconv
  have hconv_f : d.ConvergesTo N (fun n ↦ f^[n + 1] x) (f a) := by
    simpa only [Function.iterate_succ_apply'] using hf hconv
  exact d.convergesTo_unique hd hconv_f ((d.convergesTo_shift_iff N _ a 1).mpr hconv)

variable {X M : Type*} [AddMonoid M] [PartialOrder M] [IsPartiallyOrderedMonoid M]

/-- Orbitwise contraction mapping theorem under orbital fixed-point continuity (without requiring
`lam` to preserve `N` or a global contraction inequality): `f` has a fixed point obtained as the
limit of `f^[n] x₀`. -/
theorem exists_fixedPt_of_orbitalContraction {d : MDistance X M} {N : NullSeqFamily M}
    (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) {f : X → X}
    (hcont : IsOrbitallyFixedContinuous d N f) {lam : M → M}
    (hlam_nonneg : ∀ ⦃a : M⦄, 0 ≤ a → 0 ≤ lam a)
    (hlam_mono : ∀ ⦃a b : M⦄, 0 ≤ a → a ≤ b → lam a ≤ lam b) (x₀ : X)
    (hstep : ∀ n : ℕ, d.dist (f^[n + 1] x₀) (f^[n + 2] x₀) ≤ lam (d.dist (f^[n] x₀) (f^[n + 1] x₀)))
    (hcauchy : IsCauchySeries N (fun n ↦ lam^[n + 1] (d.dist x₀ (f x₀)))) :
    ∃ xbar : X, Function.IsFixedPt f xbar ∧ d.ConvergesTo N (fun n ↦ f^[n] x₀) xbar := by
  rw [MDistance.isComplete_def] at hcomp
  obtain ⟨xbar, hconv⟩ := hcomp <|
    isCauchySeq_iterate_of_step_cauchy hd hlam_nonneg hlam_mono hstep hcauchy
  exact ⟨xbar, hcont hconv, hconv⟩

/-- Point-based uniqueness and Picard convergence under orbital fixed-point continuity and global
contraction assumptions (without requiring `lam` to preserve `N` or `[Nonempty X]`). -/
theorem existsUnique_fixedPt_of_strongContraction_of_orbital_of_point {d : MDistance X M}
    {N : NullSeqFamily M} (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) {f : X → X}
    (hcont : IsOrbitallyFixedContinuous d N f) {lam : M → M}
    (hlam_nonneg : ∀ ⦃a : M⦄, 0 ≤ a → 0 ≤ lam a)
    (hlam_mono : ∀ ⦃a b : M⦄, 0 ≤ a → a ≤ b → lam a ≤ lam b)
    (hcontr : ∀ x y : X, d.dist (f x) (f y) ≤ lam (d.dist x y))
    (hcauchy : ∀ ⦃a : M⦄, 0 ≤ a → IsCauchySeries N (fun n ↦ lam^[n + 1] a))
    (x₀ : X) :
    (∃! xbar : X, Function.IsFixedPt f xbar) ∧
      ∀ xbar : X, Function.IsFixedPt f xbar → ∀ x : X, d.ConvergesTo N (fun n ↦ f^[n] x) xbar := by
  have hstep_from : ∀ z n,
      d.dist (f^[n + 1] z) (f^[n + 2] z) ≤ lam (d.dist (f^[n] z) (f^[n + 1] z)) := fun z n ↦ by
    simpa only [Function.iterate_succ_apply'] using hcontr (f^[n] z) (f^[n + 1] z)
  obtain ⟨xbar, hfix, _⟩ := exists_fixedPt_of_orbitalContraction hd hcomp hcont hlam_nonneg
    hlam_mono x₀ (hstep_from x₀) (hcauchy (d.dist_nonneg x₀ (f x₀)))
  refine ⟨⟨xbar, hfix, fun y hy ↦
    fixedPt_unique_of_strongContraction hlam_nonneg hlam_mono hcontr hcauchy hy hfix⟩, ?_⟩
  intro y hy x
  obtain ⟨z, hzfix, hzconv⟩ := exists_fixedPt_of_orbitalContraction hd hcomp hcont hlam_nonneg
    hlam_mono x (hstep_from x) (hcauchy (d.dist_nonneg x (f x)))
  rwa [fixedPt_unique_of_strongContraction hlam_nonneg hlam_mono hcontr hcauchy hzfix hy] at hzconv

/-- Global contraction theorem under orbital fixed-point continuity (without requiring `lam` to
preserve `N`): `f` has a unique fixed point to which every Picard sequence converges. -/
theorem existsUnique_fixedPt_of_strongContraction_of_orbital [Nonempty X] {d : MDistance X M}
    {N : NullSeqFamily M} (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) {f : X → X}
    (hcont : IsOrbitallyFixedContinuous d N f) {lam : M → M}
    (hlam_nonneg : ∀ ⦃a : M⦄, 0 ≤ a → 0 ≤ lam a)
    (hlam_mono : ∀ ⦃a b : M⦄, 0 ≤ a → a ≤ b → lam a ≤ lam b)
    (hcontr : ∀ x y : X, d.dist (f x) (f y) ≤ lam (d.dist x y))
    (hcauchy : ∀ ⦃a : M⦄, 0 ≤ a → IsCauchySeries N (fun n ↦ lam^[n + 1] a)) :
    ∃! xbar : X, Function.IsFixedPt f xbar ∧
      ∀ x₀ : X, d.ConvergesTo N (fun n ↦ f^[n] x₀) xbar := by
  obtain ⟨⟨xbar, hfix, huniq⟩, hconv_all⟩ :=
    existsUnique_fixedPt_of_strongContraction_of_orbital_of_point hd hcomp hcont hlam_nonneg
      hlam_mono hcontr hcauchy (Classical.arbitrary X)
  exact ⟨xbar, ⟨hfix, hconv_all xbar hfix⟩, fun y ⟨hyfix, _⟩ ↦ huniq y hyfix⟩

/-- Unique-fixed-point formulation under orbital fixed-point continuity and global contraction
assumptions. -/
theorem existsUnique_fixedPt_of_strongContraction_of_orbital_fixedPt [Nonempty X]
    {d : MDistance X M} {N : NullSeqFamily M} (hd : d.IsFMSpace N) (hcomp : d.IsComplete N)
    {f : X → X} (hcont : IsOrbitallyFixedContinuous d N f) {lam : M → M}
    (hlam_nonneg : ∀ ⦃a : M⦄, 0 ≤ a → 0 ≤ lam a)
    (hlam_mono : ∀ ⦃a b : M⦄, 0 ≤ a → a ≤ b → lam a ≤ lam b)
    (hcontr : ∀ x y : X, d.dist (f x) (f y) ≤ lam (d.dist x y))
    (hcauchy : ∀ ⦃a : M⦄, 0 ≤ a → IsCauchySeries N (fun n ↦ lam^[n + 1] a)) :
    ∃! xbar : X, Function.IsFixedPt f xbar :=
  (existsUnique_fixedPt_of_strongContraction_of_orbital_of_point hd hcomp hcont hlam_nonneg
    hlam_mono hcontr hcauchy (Classical.arbitrary X)).1

end OrbitalContinuity

/-! ### Section 3.2: Contraction theorems in partially ordered FM-distance spaces -/

section OrderedFMSpaces

namespace MDistance

/-- `N`-convergence in `(X, d)` is upper regular if every monotone convergent sequence stays
bounded above by its limit. -/
def IsUpperRegular {X M : Type*} [AddMonoid M] [PartialOrder M] (d : MDistance X M)
    [PartialOrder X] (N : NullSeqFamily M) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, Monotone u → d.ConvergesTo N u x → ∀ n, u n ≤ x

theorem isUpperRegular_def {X M : Type*} [AddMonoid M] [PartialOrder M] (d : MDistance X M)
    [PartialOrder X] (N : NullSeqFamily M) :
    d.IsUpperRegular N ↔
      ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, Monotone u → d.ConvergesTo N u x → ∀ n, u n ≤ x := by rfl

/-- `N`-convergence in `(X, d)` is lower regular if every antitone convergent sequence stays
bounded below by its limit. -/
def IsLowerRegular {X M : Type*} [AddMonoid M] [PartialOrder M] (d : MDistance X M)
    [PartialOrder X] (N : NullSeqFamily M) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, Antitone u → d.ConvergesTo N u x → ∀ n, x ≤ u n

theorem isLowerRegular_def {X M : Type*} [AddMonoid M] [PartialOrder M] (d : MDistance X M)
    [PartialOrder X] (N : NullSeqFamily M) :
    d.IsLowerRegular N ↔
      ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, Antitone u → d.ConvergesTo N u x → ∀ n, x ≤ u n := by rfl

/-- `N`-convergence in `(X, d)` is regular if it is both upper regular and lower regular. -/
def IsRegular {X M : Type*} [AddMonoid M] [PartialOrder M] (d : MDistance X M)
    [PartialOrder X] (N : NullSeqFamily M) : Prop :=
  d.IsUpperRegular N ∧ d.IsLowerRegular N

theorem isRegular_def {X M : Type*} [AddMonoid M] [PartialOrder M] (d : MDistance X M)
    [PartialOrder X] (N : NullSeqFamily M) :
    d.IsRegular N ↔ d.IsUpperRegular N ∧ d.IsLowerRegular N := by rfl

/-- Regular `N`-convergence is upper regular. -/
theorem IsRegular.isUpperRegular {X M : Type*} [AddMonoid M] [PartialOrder M] {d : MDistance X M}
    [PartialOrder X] {N : NullSeqFamily M} (h : d.IsRegular N) : d.IsUpperRegular N :=
  h.1

/-- Regular `N`-convergence is lower regular. -/
theorem IsRegular.isLowerRegular {X M : Type*} [AddMonoid M] [PartialOrder M] {d : MDistance X M}
    [PartialOrder X] {N : NullSeqFamily M} (h : d.IsRegular N) : d.IsLowerRegular N :=
  h.2

end MDistance

private theorem iterate_mono_of_le_apply {X : Type*} [PartialOrder X] {f : X → X}
    (hf : Monotone f) {x₀ : X} (hx₀ : x₀ ≤ f x₀) : Monotone (fun n ↦ f^[n] x₀) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero => exact hx₀
  | succ n ih =>
    rw [Function.iterate_succ_apply' f n x₀, Function.iterate_succ_apply' f (n + 1) x₀]
    exact hf ih

private theorem dist_iterate_le_of_mono_contraction {X M : Type*} [AddMonoid M] [PartialOrder M]
    [PartialOrder X] {d : MDistance X M} {f : X → X} {lam : M → M}
    (hpos : ∀ ⦃a : M⦄, 0 ≤ a → 0 ≤ lam a) (hmono : ∀ ⦃a b : M⦄, 0 ≤ a → a ≤ b → lam a ≤ lam b)
    (hf_mono : Monotone f)
    (hf_contr : ∀ ⦃x y : X⦄, x ≤ y → d.dist (f x) (f y) ≤ lam (d.dist x y))
    {x y : X} (hxy : x ≤ y) :
    ∀ n : ℕ, d.dist (f^[n] x) (f^[n] y) ≤ lam^[n] (d.dist x y)
  | 0 => le_rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply' f n x, Function.iterate_succ_apply' f n y,
      Function.iterate_succ_apply' lam n (d.dist x y)]
    exact (hf_contr (hf_mono.iterate n hxy)).trans (hmono (d.dist_nonneg (f^[n] x) (f^[n] y))
      (dist_iterate_le_of_mono_contraction hpos hmono hf_mono hf_contr hxy n))

variable {X M : Type*} [AddMonoid M] [PartialOrder M] [IsPartiallyOrderedMonoid M]
variable [PartialOrder X]

/-- Monotone contraction existence theorem in a partially ordered complete upper-regular
`FM`-distance space: from `x₀ ≤ f x₀`, `f^[n] x₀` converges to a fixed point `xbar` with
`x₀ ≤ xbar`. -/
theorem monotone_contraction_exists_fixedPt {d : MDistance X M} {N : NullSeqFamily M}
    (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) (hreg : d.IsUpperRegular N)
    {f : X → X} {lam : M → M} (hlam : IsContractionOp N lam) (hf_mono : Monotone f)
    (hf_contr : ∀ ⦃x y : X⦄, x ≤ y → d.dist (f x) (f y) ≤ lam (d.dist x y))
    {x₀ : X} (hx₀ : x₀ ≤ f x₀) :
    ∃ xbar : X, Function.IsFixedPt f xbar ∧ d.ConvergesTo N (fun n ↦ f^[n] x₀) xbar ∧
      x₀ ≤ xbar := by
  have hmono_seq := iterate_mono_of_le_apply hf_mono hx₀
  have hstep : ∀ n : ℕ, d.dist (f^[n + 1] x₀) (f^[n + 2] x₀) ≤
      lam (d.dist (f^[n] x₀) (f^[n + 1] x₀)) := fun n ↦ by
    simpa only [Function.iterate_succ_apply'] using hf_contr (hmono_seq (Nat.le_succ n))
  rw [MDistance.isComplete_def] at hcomp
  obtain ⟨xbar, hconv⟩ := hcomp <| isCauchySeq_iterate_of_step_cauchy hd hlam.mapsTo_posCone
    hlam.monoOn_posCone hstep (hlam.isCauchySeries_iterate (d.dist_nonneg x₀ (f x₀)))
  have hle_all : ∀ n : ℕ, f^[n] x₀ ≤ xbar := hreg hmono_seq hconv
  have hconv_shift := (d.convergesTo_shift_iff N (fun n ↦ f^[n] x₀) xbar 1).mpr hconv
  rw [MDistance.convergesTo_def] at hconv
  have hconv_f : d.ConvergesTo N (fun n ↦ f^[n + 1] x₀) (f xbar) := by
    rw [MDistance.convergesTo_def]
    refine N.mem_of_le (hlam.mem_of_mem hconv) (fun n ↦ d.dist_nonneg (f^[n + 1] x₀) (f xbar))
      fun n ↦ ?_
    rw [Function.iterate_succ_apply' f n x₀]; exact hf_contr (hle_all n)
  exact ⟨xbar, d.convergesTo_unique hd.hasFrechetWilson hconv_f hconv_shift,
    by rwa [MDistance.convergesTo_def], hle_all 0⟩

omit [IsPartiallyOrderedMonoid M] in
private theorem monotone_contraction_convergesTo_of_comparable {d : MDistance X M}
    {N : NullSeqFamily M} {f : X → X} {lam : M → M} (hlam : IsContractionOp N lam)
    (hf_mono : Monotone f)
    (hf_contr : ∀ ⦃x y : X⦄, x ≤ y → d.dist (f x) (f y) ≤ lam (d.dist x y))
    {x₀ y : X} (hy : Function.IsFixedPt f y) (hcomp_xy : x₀ ≤ y ∨ y ≤ x₀) :
    d.ConvergesTo N (fun n ↦ f^[n] x₀) y := by
  have hle : ∀ n : ℕ, d.dist (f^[n] x₀) y ≤ lam^[n] (d.dist x₀ y) := fun n ↦ by
    have hy_fix : f^[n] y = y := hy.iterate n
    rcases hcomp_xy with hxy | hyx
    · simpa only [hy_fix] using dist_iterate_le_of_mono_contraction hlam.mapsTo_posCone
        hlam.monoOn_posCone hf_mono hf_contr hxy n
    · rw [d.dist_comm (f^[n] x₀) y, d.dist_comm x₀ y]
      simpa only [hy_fix] using dist_iterate_le_of_mono_contraction hlam.mapsTo_posCone
        hlam.monoOn_posCone hf_mono hf_contr hyx n
  have hshift : d.ConvergesTo N (fun n ↦ f^[n + 1] x₀) y := by
    rw [MDistance.convergesTo_def]
    exact N.mem_of_le (hlam.iterate_mem (d.dist_nonneg x₀ y))
      (fun n ↦ d.dist_nonneg (f^[n + 1] x₀) y) (fun n ↦ hle (n + 1))
  exact (d.convergesTo_shift_iff N (fun n ↦ f^[n] x₀) y 1).mp hshift

omit [IsPartiallyOrderedMonoid M] in
/-- Any two fixed points of a monotone `lam`-contraction comparable with `x₀` coincide. -/
theorem monotone_contraction_unique_comparable {d : MDistance X M} {N : NullSeqFamily M}
    (hd : d.IsFMSpace N) {f : X → X} {lam : M → M} (hlam : IsContractionOp N lam)
    (hf_mono : Monotone f)
    (hf_contr : ∀ ⦃x y : X⦄, x ≤ y → d.dist (f x) (f y) ≤ lam (d.dist x y))
    {x₀ y₁ y₂ : X} (hy₁ : Function.IsFixedPt f y₁) (hy₂ : Function.IsFixedPt f y₂)
    (hcomp₁ : x₀ ≤ y₁ ∨ y₁ ≤ x₀) (hcomp₂ : x₀ ≤ y₂ ∨ y₂ ≤ x₀) : y₁ = y₂ :=
  d.convergesTo_unique hd.hasFrechetWilson
    (monotone_contraction_convergesTo_of_comparable hlam hf_mono hf_contr hy₁ hcomp₁)
    (monotone_contraction_convergesTo_of_comparable hlam hf_mono hf_contr hy₂ hcomp₂)

/-- Existence and uniqueness of a fixed point comparable with `x₀` for a monotone contraction in a
complete upper-regular `FM`-distance space, with Picard convergence and `x₀ ≤ xbar`. -/
theorem monotone_contraction_existsUnique_comparable {d : MDistance X M} {N : NullSeqFamily M}
    (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) (hreg : d.IsUpperRegular N)
    {f : X → X} {lam : M → M} (hlam : IsContractionOp N lam) (hf_mono : Monotone f)
    (hf_contr : ∀ ⦃x y : X⦄, x ≤ y → d.dist (f x) (f y) ≤ lam (d.dist x y))
    {x₀ : X} (hx₀ : x₀ ≤ f x₀) :
    (∃! xbar : X, Function.IsFixedPt f xbar ∧ (x₀ ≤ xbar ∨ xbar ≤ x₀)) ∧
      ∀ xbar : X, Function.IsFixedPt f xbar → (x₀ ≤ xbar ∨ xbar ≤ x₀) →
        d.ConvergesTo N (fun n ↦ f^[n] x₀) xbar ∧ x₀ ≤ xbar := by
  obtain ⟨y, hyfix, hyconv, hyle⟩ :=
    monotone_contraction_exists_fixedPt hd hcomp hreg hlam hf_mono hf_contr hx₀
  have huniq : ∀ z : X, Function.IsFixedPt f z → (x₀ ≤ z ∨ z ≤ x₀) → z = y := fun z hz hzc ↦
    monotone_contraction_unique_comparable hd hlam hf_mono hf_contr hz hyfix hzc (Or.inl hyle)
  exact ⟨⟨y, ⟨hyfix, Or.inl hyle⟩, fun z ⟨hz, hzc⟩ ↦ huniq z hz hzc⟩,
    fun z hz hzc ↦ by rw [huniq z hz hzc]; exact ⟨hyconv, hyle⟩⟩

private theorem exists_sup_of_hasUpperRiesz {X' : Type*} [PartialOrder X']
    (hU : HasUpperRiesz X') (x y : X') :
    ∃ z : X', x ≤ z ∧ y ≤ z ∧ ∀ w : X', x ≤ w → y ≤ w → z ≤ w := by
  obtain ⟨s, rfl⟩ := hasUpperRiesz_iff_semilatticeSup.mp hU
  exact ⟨@Max.max X' s.toMax x y, @le_sup_left X' s x y, @le_sup_right X' s x y,
    fun w hw1 hw2 ↦ @sup_le X' s x y w hw1 hw2⟩

omit [IsPartiallyOrderedMonoid M] in
private theorem monotone_contraction_convergesTo_of_upperRiesz {d : MDistance X M}
    {N : NullSeqFamily M} (hd : d.IsFMSpace N) {f : X → X} {lam : M → M}
    (hlam : IsContractionOp N lam) (hf_mono : Monotone f)
    (hf_contr : ∀ ⦃x y : X⦄, x ≤ y → d.dist (f x) (f y) ≤ lam (d.dist x y))
    (hRiesz : HasUpperRiesz X) (x₀ : X) {y : X} (hy : Function.IsFixedPt f y) :
    d.ConvergesTo N (fun n ↦ f^[n] x₀) y := by
  obtain ⟨z, hx₀z, hyz, _⟩ := exists_sup_of_hasUpperRiesz hRiesz x₀ y
  have hleft : (fun n ↦ d.dist (f^[n + 1] x₀) (f^[n + 1] z)) ∈ N :=
    N.mem_of_le (hlam.iterate_mem (d.dist_nonneg x₀ z)) (fun _ ↦ d.dist_nonneg _ _)
      (fun n ↦ dist_iterate_le_of_mono_contraction hlam.mapsTo_posCone hlam.monoOn_posCone
        hf_mono hf_contr hx₀z (n + 1))
  have hright : (fun n ↦ d.dist (f^[n + 1] z) y) ∈ N :=
    N.mem_of_le (hlam.iterate_mem (d.dist_nonneg y z)) (fun _ ↦ d.dist_nonneg _ _) fun n ↦ by
      have hle := dist_iterate_le_of_mono_contraction hlam.mapsTo_posCone hlam.monoOn_posCone
        hf_mono hf_contr hyz (n + 1)
      rwa [hy.iterate (n + 1), d.dist_comm] at hle
  have hshift : d.ConvergesTo N (fun n ↦ f^[n + 1] x₀) y := by
    rw [MDistance.convergesTo_def]; exact hd.hasFrechetWilson.dist_mem_of_mem hleft hright
  exact (d.convergesTo_shift_iff N (fun n ↦ f^[n] x₀) y 1).mp hshift

/-- Global uniqueness of the fixed point and Picard convergence with `x₀ ≤ xbar` under
`HasUpperRiesz X` for a monotone contraction in a complete upper-regular `FM`-distance space. -/
theorem monotone_contraction_existsUnique_of_upperRiesz {d : MDistance X M} {N : NullSeqFamily M}
    (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) (hreg : d.IsUpperRegular N)
    {f : X → X} {lam : M → M} (hlam : IsContractionOp N lam) (hf_mono : Monotone f)
    (hf_contr : ∀ ⦃x y : X⦄, x ≤ y → d.dist (f x) (f y) ≤ lam (d.dist x y))
    (hRiesz : HasUpperRiesz X) {x₀ : X} (hx₀ : x₀ ≤ f x₀) :
    (∃! xbar : X, Function.IsFixedPt f xbar) ∧
      ∀ xbar : X, Function.IsFixedPt f xbar →
        d.ConvergesTo N (fun n ↦ f^[n] x₀) xbar ∧ x₀ ≤ xbar := by
  obtain ⟨y, hyfix, hyconv, hyle⟩ :=
    monotone_contraction_exists_fixedPt hd hcomp hreg hlam hf_mono hf_contr hx₀
  have huniq : ∀ z : X, Function.IsFixedPt f z → z = y := fun z hz ↦
    d.convergesTo_unique hd.hasFrechetWilson
      (monotone_contraction_convergesTo_of_upperRiesz hd hlam hf_mono hf_contr hRiesz x₀ hz) hyconv
  exact ⟨⟨y, hyfix, huniq⟩, fun z hz ↦ by rw [huniq z hz]; exact ⟨hyconv, hyle⟩⟩

/-- Unique-fixed-point formulation under `HasUpperRiesz X` for a monotone contraction. -/
theorem monotone_contraction_existsUnique_fixedPt_of_upperRiesz {d : MDistance X M}
    {N : NullSeqFamily M} (hd : d.IsFMSpace N) (hcomp : d.IsComplete N)
    (hreg : d.IsUpperRegular N) {f : X → X} {lam : M → M} (hlam : IsContractionOp N lam)
    (hf_mono : Monotone f)
    (hf_contr : ∀ ⦃x y : X⦄, x ≤ y → d.dist (f x) (f y) ≤ lam (d.dist x y))
    (hRiesz : HasUpperRiesz X) {x₀ : X} (hx₀ : x₀ ≤ f x₀) :
    ∃! xbar : X, Function.IsFixedPt f xbar :=
  (monotone_contraction_existsUnique_of_upperRiesz hd hcomp hreg hlam hf_mono hf_contr hRiesz
    hx₀).1

/-- Specialization of global fixed-point uniqueness and Picard convergence for monotone
contractions to `[SemilatticeSup X']`. -/
theorem monotone_contraction_existsUnique_of_semilatticeSup {X' : Type*} [SemilatticeSup X']
    {d : MDistance X' M} {N : NullSeqFamily M} (hd : d.IsFMSpace N) (hcomp : d.IsComplete N)
    (hreg : d.IsUpperRegular N) {f : X' → X'} {lam : M → M} (hlam : IsContractionOp N lam)
    (hf_mono : Monotone f)
    (hf_contr : ∀ ⦃x y : X'⦄, x ≤ y → d.dist (f x) (f y) ≤ lam (d.dist x y))
    {x₀ : X'} (hx₀ : x₀ ≤ f x₀) :
    (∃! xbar : X', Function.IsFixedPt f xbar) ∧
      ∀ xbar : X', Function.IsFixedPt f xbar →
        d.ConvergesTo N (fun n ↦ f^[n] x₀) xbar ∧ x₀ ≤ xbar :=
  monotone_contraction_existsUnique_of_upperRiesz hd hcomp hreg hlam hf_mono hf_contr
    (SemilatticeSup.hasUpperRiesz X') hx₀

/-- Monotone orbitwise contraction theorem under orbital fixed-point continuity: a non-decreasing
mapping `f` satisfying `IsOrbitallyFixedContinuous` with `x₀ ≤ f x₀`, orbitwise contraction
bounds, and a Cauchy series `∑ lam^[n + 1] (d.dist x₀ (f x₀))` generates a monotone Picard orbit
converging to a fixed point of `f`. -/
theorem monotone_orbital_contraction_exists_fixedPt {d : MDistance X M} {N : NullSeqFamily M}
    (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) {f : X → X}
    (hf_mono : Monotone f) (hcont : IsOrbitallyFixedContinuous d N f) {lam : M → M}
    (hlam_nonneg : ∀ ⦃a : M⦄, 0 ≤ a → 0 ≤ lam a)
    (hlam_mono : ∀ ⦃a b : M⦄, 0 ≤ a → a ≤ b → lam a ≤ lam b) {x₀ : X} (hx₀ : x₀ ≤ f x₀)
    (hstep : ∀ n : ℕ, d.dist (f^[n + 1] x₀) (f^[n + 2] x₀) ≤ lam (d.dist (f^[n] x₀) (f^[n + 1] x₀)))
    (hcauchy : IsCauchySeries N (fun n ↦ lam^[n + 1] (d.dist x₀ (f x₀)))) :
    ∃ xbar : X, Function.IsFixedPt f xbar ∧ d.ConvergesTo N (fun n ↦ f^[n] x₀) xbar ∧
      Monotone (fun n ↦ f^[n] x₀) := by
  obtain ⟨xbar, hfix, hconv⟩ :=
    exists_fixedPt_of_orbitalContraction hd hcomp hcont hlam_nonneg hlam_mono x₀ hstep hcauchy
  exact ⟨xbar, hfix, hconv, iterate_mono_of_le_apply hf_mono hx₀⟩

end OrderedFMSpaces

/-! ### Section 3.3: Mixed product partial order, multiple fixed points, and product spaces -/

section MultipleFixedPoints

/-- The `P`-mixed partial order relation `x ≼_{X,P} y` on `Fin m → X`: non-decreasing on `i ∈ P`
and non-increasing on `i ∉ P`. -/
def mixedLe {m : ℕ} {X : Type*} [LE X] (P : Set (Fin m)) (x y : Fin m → X) : Prop :=
  (∀ i ∈ P, x i ≤ y i) ∧ (∀ i ∉ P, y i ≤ x i)

theorem mixedLe_def {m : ℕ} {X : Type*} [LE X] (P : Set (Fin m)) (x y : Fin m → X) :
    mixedLe P x y ↔ (∀ i ∈ P, x i ≤ y i) ∧ (∀ i ∉ P, y i ≤ x i) := by rfl

/-- Reflexivity of `mixedLe P`. -/
theorem mixedLe_refl {m : ℕ} {X : Type*} [Preorder X] (P : Set (Fin m)) (x : Fin m → X) :
    mixedLe P x x :=
  ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩

/-- Transitivity of `mixedLe P`. -/
theorem mixedLe.trans {m : ℕ} {X : Type*} [Preorder X] {P : Set (Fin m)} {x y z : Fin m → X}
    (hxy : mixedLe P x y) (hyz : mixedLe P y z) : mixedLe P x z :=
  ⟨fun i hi ↦ (hxy.1 i hi).trans (hyz.1 i hi), fun i hi ↦ (hyz.2 i hi).trans (hxy.2 i hi)⟩

/-- Antisymmetry of `mixedLe P`. -/
theorem mixedLe.antisymm {m : ℕ} {X : Type*} [PartialOrder X] {P : Set (Fin m)} {x y : Fin m → X}
    (hxy : mixedLe P x y) (hyx : mixedLe P y x) : x = y := by
  ext i
  by_cases hi : i ∈ P
  · exact le_antisymm (hxy.1 i hi) (hyx.1 i hi)
  · exact le_antisymm (hyx.2 i hi) (hxy.2 i hi)

/-- Wrapper type equipping `Fin m → X` with `mixedLe P` without conflicting with `Pi.partialOrder`.
-/
@[ext]
structure MixedTuple (m : ℕ) (P : Set (Fin m)) (X : Type*) where
  /-- Underlying `m`-tuple in `Fin m → X`. -/
  ofTuple : Fin m → X

namespace MixedTuple

/-- Wrap `Fin m → X` as `MixedTuple m P X`. -/
def toTuple {m : ℕ} {P : Set (Fin m)} {X : Type*} (x : Fin m → X) : MixedTuple m P X := ⟨x⟩

@[simp]
theorem ofTuple_toTuple {m : ℕ} {P : Set (Fin m)} {X : Type*} (x : Fin m → X) :
    (toTuple x : MixedTuple m P X).ofTuple = x := by rfl

@[simp]
theorem toTuple_ofTuple {m : ℕ} {P : Set (Fin m)} {X : Type*} (x : MixedTuple m P X) :
    toTuple x.ofTuple = x := by rfl

/-- Explicit equivalence between `Fin m → X` and `MixedTuple m P X`. -/
def tupleEquiv (m : ℕ) (P : Set (Fin m)) (X : Type*) : (Fin m → X) ≃ MixedTuple m P X where
  toFun := toTuple; invFun := ofTuple; left_inv _ := rfl; right_inv _ := rfl

/-- Unwrapping `MixedTuple.ofTuple` is injective. -/
theorem ofTuple_injective {m : ℕ} {P : Set (Fin m)} {X : Type*} :
    Function.Injective (@ofTuple m P X) :=
  fun a b h ↦ by cases a; cases b; cases h; rfl

/-- Unwrapping `MixedTuple.ofTuple` is surjective. -/
theorem ofTuple_surjective {m : ℕ} {P : Set (Fin m)} {X : Type*} :
    Function.Surjective (@ofTuple m P X) :=
  fun x ↦ ⟨⟨x⟩, rfl⟩

instance instPartialOrder {m : ℕ} {P : Set (Fin m)} {X : Type*} [PartialOrder X] :
    PartialOrder (MixedTuple m P X) where
  le x y := mixedLe P x.ofTuple y.ofTuple
  le_refl x := mixedLe_refl P x.ofTuple
  le_trans _ _ _ hxy hyz := hxy.trans hyz
  le_antisymm _ _ hxy hyx := MixedTuple.ext (hxy.antisymm hyx)

theorem le_iff {m : ℕ} {P : Set (Fin m)} {X : Type*} [PartialOrder X]
    (x y : MixedTuple m P X) :
    x ≤ y ↔ mixedLe P x.ofTuple y.ofTuple := by rfl

@[simp]
theorem toTuple_le_toTuple {m : ℕ} {P : Set (Fin m)} {X : Type*} [PartialOrder X]
    (x y : Fin m → X) :
    (toTuple x : MixedTuple m P X) ≤ toTuple y ↔ mixedLe P x y := by rfl

end MixedTuple

private theorem exists_inf_of_hasLowerRiesz {X : Type*} [PartialOrder X]
    (hL : HasLowerRiesz X) (x y : X) :
    ∃ z : X, z ≤ x ∧ z ≤ y ∧ ∀ w : X, w ≤ x → w ≤ y → w ≤ z := by
  obtain ⟨s, rfl⟩ := hasLowerRiesz_iff_semilatticeInf.mp hL
  exact ⟨@Min.min X s.toMin x y, @inf_le_left X s x y, @inf_le_right X s x y,
    fun w hw1 hw2 ↦ @le_inf X s w x y hw1 hw2⟩

private noncomputable def rieszSup {X : Type*} [PartialOrder X]
    (hU : HasUpperRiesz X) (x y : X) : X :=
  Classical.choose (exists_sup_of_hasUpperRiesz hU x y)

private noncomputable def rieszInf {X : Type*} [PartialOrder X]
    (hL : HasLowerRiesz X) (x y : X) : X :=
  Classical.choose (exists_inf_of_hasLowerRiesz hL x y)

/-- If `X` satisfies both `HasUpperRiesz X` and `HasLowerRiesz X`, then `MixedTuple m P X`
satisfies `HasUpperRiesz`. -/
theorem hasUpperRiesz_mixedTuple_of_riesz {m : ℕ} {P : Set (Fin m)} {X : Type*} [PartialOrder X]
    (hU : HasUpperRiesz X) (hL : HasLowerRiesz X) :
    HasUpperRiesz (MixedTuple m P X) := by
  classical
  let s : SemilatticeSup (MixedTuple m P X) :=
    { MixedTuple.instPartialOrder with
      sup x y := ⟨fun i ↦
        if i ∈ P then rieszSup hU (x.ofTuple i) (y.ofTuple i)
        else rieszInf hL (x.ofTuple i) (y.ofTuple i)⟩
      le_sup_left x y := ⟨fun i hi ↦ by
        dsimp; simp only [hi, ↓reduceIte]
        exact (Classical.choose_spec (exists_sup_of_hasUpperRiesz hU _ _)).1,
        fun i hi ↦ by
        dsimp; simp only [hi, ↓reduceIte]
        exact (Classical.choose_spec (exists_inf_of_hasLowerRiesz hL _ _)).1⟩
      le_sup_right x y := ⟨fun i hi ↦ by
        dsimp; simp only [hi, ↓reduceIte]
        exact (Classical.choose_spec (exists_sup_of_hasUpperRiesz hU _ _)).2.1,
        fun i hi ↦ by
        dsimp; simp only [hi, ↓reduceIte]
        exact (Classical.choose_spec (exists_inf_of_hasLowerRiesz hL _ _)).2.1⟩
      sup_le x y w hxw hyw := ⟨fun i hi ↦ by
        dsimp; simp only [hi, ↓reduceIte]
        exact (Classical.choose_spec (exists_sup_of_hasUpperRiesz hU _ _)).2.2 _
          (hxw.1 i hi) (hyw.1 i hi),
        fun i hi ↦ by
        dsimp; simp only [hi, ↓reduceIte]
        exact (Classical.choose_spec (exists_inf_of_hasLowerRiesz hL _ _)).2.2 _
          (hxw.2 i hi) (hyw.2 i hi)⟩ }
  exact @SemilatticeSup.hasUpperRiesz (MixedTuple m P X) s

/-- If `X` is a `Lattice`, then `MixedTuple m P X` satisfies `HasUpperRiesz`. -/
theorem hasUpperRiesz_mixedTuple_of_lattice {m : ℕ} (P : Set (Fin m)) (X : Type*) [Lattice X] :
    HasUpperRiesz (MixedTuple m P X) :=
  hasUpperRiesz_mixedTuple_of_riesz (SemilatticeSup.hasUpperRiesz X)
    (SemilatticeInf.hasLowerRiesz X)

/-- The vector-valued operator `σ̄ f : (Fin m → X) → (Fin m → X)` generated by `σ` and
`f : (Fin m → X) → X`: `(sigmaLift σ f x) i = f (fun j ↦ x (σ i j))`. -/
def sigmaLift {m : ℕ} {X : Type*} (σ : Fin m → Fin m → Fin m)
    (f : (Fin m → X) → X) : (Fin m → X) → (Fin m → X) :=
  fun x i ↦ f (fun j ↦ x (σ i j))

theorem sigmaLift_def {m : ℕ} {X : Type*} (σ : Fin m → Fin m → Fin m) (f : (Fin m → X) → X) :
    sigmaLift σ f = fun x i ↦ f (fun j ↦ x (σ i j)) := by rfl

@[simp]
theorem sigmaLift_apply {m : ℕ} {X : Type*} (σ : Fin m → Fin m → Fin m)
    (f : (Fin m → X) → X) (x : Fin m → X) (i : Fin m) :
    sigmaLift σ f x i = f (fun j ↦ x (σ i j)) := by rfl

/-- An element `x : Fin m → X` is a `σ̄`-multiple fixed point of `f` if `x = sigmaLift σ f x`. -/
def IsSigmaMultipleFixedPoint {m : ℕ} {X : Type*} (σ : Fin m → Fin m → Fin m)
    (f : (Fin m → X) → X) (x : Fin m → X) : Prop :=
  x = sigmaLift σ f x

theorem isSigmaMultipleFixedPoint_def {m : ℕ} {X : Type*} (σ : Fin m → Fin m → Fin m)
    (f : (Fin m → X) → X) (x : Fin m → X) :
    IsSigmaMultipleFixedPoint σ f x ↔ x = sigmaLift σ f x := by rfl

/-- A `σ̄`-multiple fixed point of `f` is equivalent to a fixed point of `sigmaLift σ f`. -/
theorem isSigmaMultipleFixedPoint_iff_isFixedPt {m : ℕ} {X : Type*}
    (σ : Fin m → Fin m → Fin m) (f : (Fin m → X) → X) (x : Fin m → X) :
    IsSigmaMultipleFixedPoint σ f x ↔ Function.IsFixedPt (sigmaLift σ f) x :=
  eq_comm

/-- A mapping `F : (Fin m → X) → (Fin m → X)` is `P`-monotone if it preserves `mixedLe P`. -/
def IsPMonotone {m : ℕ} {X : Type*} [LE X] (P : Set (Fin m))
    (F : (Fin m → X) → (Fin m → X)) : Prop :=
  ∀ ⦃x y : Fin m → X⦄, mixedLe P x y → mixedLe P (F x) (F y)

theorem isPMonotone_def {m : ℕ} {X : Type*} [LE X] (P : Set (Fin m))
    (F : (Fin m → X) → (Fin m → X)) :
    IsPMonotone P F ↔ ∀ ⦃x y : Fin m → X⦄, mixedLe P x y → mixedLe P (F x) (F y) := by rfl

section ComapAndRegularity

/-- Pull back an `M`-distance along an injective map `ι : Y → X`. -/
def MDistance.comap {Y X M' : Type*} [AddMonoid M'] [PartialOrder M']
    (d : MDistance X M') (ι : Y → X) (hι : Function.Injective ι) : MDistance Y M' where
  dist a b := d.dist (ι a) (ι b)
  dist_nonneg a b := d.dist_nonneg (ι a) (ι b)
  dist_comm a b := d.dist_comm (ι a) (ι b)
  dist_eq_zero_iff := d.dist_eq_zero_iff.trans hι.eq_iff

@[simp]
theorem MDistance.comap_dist {Y X M' : Type*} [AddMonoid M'] [PartialOrder M']
    (d : MDistance X M') (ι : Y → X) (hι : Function.Injective ι) (a b : Y) :
    (d.comap ι hι).dist a b = d.dist (ι a) (ι b) := by rfl

@[simp]
theorem MDistance.comap_convergesTo_iff {Y X M' : Type*} [AddMonoid M'] [PartialOrder M']
    (d : MDistance X M') (ι : Y → X) (hι : Function.Injective ι)
    (N' : NullSeqFamily M') (u : ℕ → Y) (y : Y) :
    (d.comap ι hι).ConvergesTo N' u y ↔ d.ConvergesTo N' (ι ∘ u) (ι y) := by
  rw [MDistance.convergesTo_def, MDistance.convergesTo_def]; rfl

@[simp]
theorem MDistance.comap_isCauchySeq_iff {Y X M' : Type*} [AddMonoid M'] [PartialOrder M']
    (d : MDistance X M') (ι : Y → X) (hι : Function.Injective ι)
    (N' : NullSeqFamily M') (u : ℕ → Y) :
    (d.comap ι hι).IsCauchySeq N' u ↔ d.IsCauchySeq N' (ι ∘ u) := by
  rw [MDistance.isCauchySeq_def, MDistance.isCauchySeq_def]; rfl

/-- Pulling back an `FM`-distance space along an injective map preserves `IsFMSpace`. -/
theorem MDistance.IsFMSpace.comap {Y X M' : Type*} [AddMonoid M'] [PartialOrder M']
    {d : MDistance X M'} {N' : NullSeqFamily M'} (hd : d.IsFMSpace N')
    (ι : Y → X) (hι : Function.Injective ι) :
    (d.comap ι hι).IsFMSpace N' := by
  rw [MDistance.isFMSpace_def] at hd ⊢
  exact fun u _ _ ha hb hab hstep ↦ hd (ι ∘ u) ha hb hab hstep

/-- Pulling back a complete `M`-distance space along a bijection preserves completeness. -/
theorem MDistance.IsComplete.comap_surj {Y X M' : Type*} [AddMonoid M'] [PartialOrder M']
    {d : MDistance X M'} {N' : NullSeqFamily M'} (hd : d.IsComplete N')
    (ι : Y → X) (hι : Function.Injective ι) (hsurj : Function.Surjective ι) :
    (d.comap ι hι).IsComplete N' := by
  rw [MDistance.isComplete_def] at hd ⊢
  intro u hu
  obtain ⟨x, hx⟩ := hd ((d.comap_isCauchySeq_iff ι hι N' u).mp hu)
  obtain ⟨y, rfl⟩ := hsurj x
  exact ⟨y, (d.comap_convergesTo_iff ι hι N' u y).mpr hx⟩

/-- Transport an `M'`-distance on `Fin m → X` to `MixedTuple m P X`. -/
def mixedMDistance {m : ℕ} (P : Set (Fin m)) {X M' : Type*} [AddMonoid M'] [PartialOrder M']
    (D : MDistance (Fin m → X) M') : MDistance (MixedTuple m P X) M' :=
  D.comap MixedTuple.ofTuple MixedTuple.ofTuple_injective

@[simp]
theorem mixedMDistance_dist {m : ℕ} (P : Set (Fin m)) {X M' : Type*} [AddMonoid M']
    [PartialOrder M'] (D : MDistance (Fin m → X) M') (x y : MixedTuple m P X) :
    (mixedMDistance P D).dist x y = D.dist x.ofTuple y.ofTuple := by rfl

private theorem mixedMDistance_isRegular_of_proj {m : ℕ} {P : Set (Fin m)} {X M M' : Type*}
    [AddMonoid M] [PartialOrder M] [AddMonoid M'] [PartialOrder M'] [PartialOrder X]
    {d : MDistance X M} {N : NullSeqFamily M} (hreg : d.IsRegular N)
    {D : MDistance (Fin m → X) M'} {N' : NullSeqFamily M'}
    (hproj : ∀ ⦃u : ℕ → Fin m → X⦄ ⦃x : Fin m → X⦄,
      D.ConvergesTo N' u x → ∀ i : Fin m, d.ConvergesTo N (fun n ↦ u n i) (x i)) :
    (mixedMDistance P D).IsRegular N' := by
  refine ⟨fun u x hu hconv n ↦ ?_, fun u x hu hconv n ↦ ?_⟩
  · have hcoord := hproj ((D.comap_convergesTo_iff MixedTuple.ofTuple
      MixedTuple.ofTuple_injective N' u x).mp hconv)
    exact ⟨fun i hi ↦ hreg.isUpperRegular (fun _ _ hab ↦ (hu hab).1 i hi) (hcoord i) n,
      fun i hi ↦ hreg.isLowerRegular (fun _ _ hab ↦ (hu hab).2 i hi) (hcoord i) n⟩
  · have hcoord := hproj ((D.comap_convergesTo_iff MixedTuple.ofTuple
      MixedTuple.ofTuple_injective N' u x).mp hconv)
    exact ⟨fun i hi ↦ hreg.isLowerRegular (fun _ _ hab ↦ (hu hab).1 i hi) (hcoord i) n,
      fun i hi ↦ hreg.isUpperRegular (fun _ _ hab ↦ (hu hab).2 i hi) (hcoord i) n⟩

/-- Regularity of `(X, d)` with respect to `N` implies regularity of
`(MixedTuple m P X, prodCoordMDistance m d)` with respect to `prodCoordNullSeqFamily m N`. -/
theorem prodCoordMDistance_mixed_isRegular {m : ℕ} {P : Set (Fin m)} {X M : Type*}
    [AddMonoid M] [PartialOrder M] [PartialOrder X]
    {d : MDistance X M} {N : NullSeqFamily M} (hreg : d.IsRegular N) :
    (mixedMDistance P (prodCoordMDistance m d)).IsRegular (prodCoordNullSeqFamily m N) :=
  mixedMDistance_isRegular_of_proj hreg fun _ _ hconv ↦
    prodCoordMDistance_convergesTo_iff.mp hconv

/-- Regularity of `(X, d)` with respect to `N` implies regularity of
`(MixedTuple m P X, prodSumMDistance m d)` with respect to `N`. -/
theorem prodSumMDistance_mixed_isRegular {m : ℕ} [NeZero m] {P : Set (Fin m)} {X M : Type*}
    [AddMonoid M] [PartialOrder M] [IsPartiallyOrderedMonoid M] [PartialOrder X]
    {d : MDistance X M} {N : NullSeqFamily M} (hreg : d.IsRegular N) :
    (mixedMDistance P (prodSumMDistance m d)).IsRegular N :=
  mixedMDistance_isRegular_of_proj hreg fun _ _ hconv ↦
    prodSumMDistance_convergesTo_iff.mp hconv

/-- Regularity of `(X, d)` with respect to `N` implies regularity of
`(MixedTuple m P X, prodSupMDistance m d)` with respect to `N`. -/
theorem prodSupMDistance_mixed_isRegular {m : ℕ} [NeZero m] {P : Set (Fin m)} {X M : Type*}
    [AddMonoid M] [SemilatticeSup M] [PartialOrder X]
    {d : MDistance X M} {N : NullSeqFamily M} (hreg : d.IsRegular N) :
    (mixedMDistance P (prodSupMDistance m d)).IsRegular N :=
  mixedMDistance_isRegular_of_proj hreg fun u x hconv i ↦ by
    rw [MDistance.convergesTo_def] at hconv ⊢
    exact N.mem_of_le hconv (fun n ↦ d.dist_nonneg (u n i) (x i))
      (fun n ↦ le_prodSupMDistance_dist d (u n) x i)

end ComapAndRegularity

section UnifiedProductTransport

private def liftMixedOp {m : ℕ} {P : Set (Fin m)} {X : Type*}
    (F : (Fin m → X) → (Fin m → X)) : MixedTuple m P X → MixedTuple m P X :=
  fun x ↦ ⟨F x.ofTuple⟩

private theorem liftMixedOp_iterate {m : ℕ} {P : Set (Fin m)} {X : Type*}
    (F : (Fin m → X) → (Fin m → X)) (x : Fin m → X) :
    ∀ n : ℕ, (liftMixedOp (P := P) F)^[n] (MixedTuple.toTuple x) = MixedTuple.toTuple (F^[n] x)
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', liftMixedOp_iterate F x n]; rfl

private theorem product_exists_fixedPt_core {m : ℕ} {P : Set (Fin m)} {X M M' : Type*}
    [AddMonoid M] [PartialOrder M] [AddMonoid M'] [PartialOrder M'] [IsPartiallyOrderedMonoid M']
    [PartialOrder X] {d : MDistance X M} {N : NullSeqFamily M} (hreg : d.IsRegular N)
    {D : MDistance (Fin m → X) M'} {N' : NullSeqFamily M'}
    (hFM : D.IsFMSpace N') (hcomp : D.IsComplete N')
    (hproj : ∀ ⦃u : ℕ → Fin m → X⦄ ⦃x : Fin m → X⦄,
      D.ConvergesTo N' u x → ∀ i : Fin m, d.ConvergesTo N (fun n ↦ u n i) (x i))
    {σ : Fin m → Fin m → Fin m} {f : (Fin m → X) → X}
    (hmono : IsPMonotone P (sigmaLift σ f)) {lam : M' → M'} (hlam : IsContractionOp N' lam)
    (hcontr : ∀ ⦃x y : Fin m → X⦄, mixedLe P x y →
      D.dist (sigmaLift σ f x) (sigmaLift σ f y) ≤ lam (D.dist x y))
    {x₀ : Fin m → X} (hx₀ : mixedLe P x₀ (sigmaLift σ f x₀)) :
    ∃ xbar : Fin m → X, IsSigmaMultipleFixedPoint σ f xbar ∧
      D.ConvergesTo N' (fun n ↦ (sigmaLift σ f)^[n] x₀) xbar ∧ mixedLe P x₀ xbar := by
  obtain ⟨ybar, hyfix, hyconv, hyle⟩ := monotone_contraction_exists_fixedPt
    (d := mixedMDistance P D) (f := liftMixedOp (P := P) (sigmaLift σ f)) (hFM.comap _ _)
    (hcomp.comap_surj MixedTuple.ofTuple MixedTuple.ofTuple_injective
      MixedTuple.ofTuple_surjective)
    (mixedMDistance_isRegular_of_proj hreg hproj).isUpperRegular hlam
    (fun _ _ hxy ↦ hmono hxy) (fun _ _ hxy ↦ hcontr hxy)
    (show (MixedTuple.toTuple x₀ : MixedTuple m P X) ≤
      liftMixedOp (sigmaLift σ f) (MixedTuple.toTuple x₀) from hx₀)
  refine ⟨ybar.ofTuple, (congrArg MixedTuple.ofTuple hyfix).symm, ?_, hyle⟩
  have hconv' := (D.comap_convergesTo_iff MixedTuple.ofTuple
    MixedTuple.ofTuple_injective N' _ ybar).mp hyconv
  simpa only [Function.comp_def, liftMixedOp_iterate, MixedTuple.ofTuple_toTuple] using hconv'

private theorem product_unique_comparable_core {m : ℕ} {P : Set (Fin m)} {X M' : Type*}
    [AddMonoid M'] [PartialOrder M'] [PartialOrder X]
    {D : MDistance (Fin m → X) M'} {N' : NullSeqFamily M'} (hFM : D.IsFMSpace N')
    {σ : Fin m → Fin m → Fin m} {f : (Fin m → X) → X}
    (hmono : IsPMonotone P (sigmaLift σ f)) {lam : M' → M'} (hlam : IsContractionOp N' lam)
    (hcontr : ∀ ⦃x y : Fin m → X⦄, mixedLe P x y →
      D.dist (sigmaLift σ f x) (sigmaLift σ f y) ≤ lam (D.dist x y))
    {x₀ y₁ y₂ : Fin m → X}
    (hy₁ : IsSigmaMultipleFixedPoint σ f y₁) (hy₂ : IsSigmaMultipleFixedPoint σ f y₂)
    (hcomp₁ : mixedLe P x₀ y₁ ∨ mixedLe P y₁ x₀) (hcomp₂ : mixedLe P x₀ y₂ ∨ mixedLe P y₂ x₀) :
    y₁ = y₂ :=
  congrArg MixedTuple.ofTuple <| monotone_contraction_unique_comparable
    (d := mixedMDistance P D) (f := liftMixedOp (P := P) (sigmaLift σ f))
    (hFM.comap _ _) hlam (fun _ _ hxy ↦ hmono hxy) (fun _ _ hxy ↦ hcontr hxy)
    (MixedTuple.ext hy₁.symm) (MixedTuple.ext hy₂.symm) hcomp₁ hcomp₂

private theorem product_existsUnique_upperRiesz_core {m : ℕ} {P : Set (Fin m)} {X M M' : Type*}
    [AddMonoid M] [PartialOrder M] [AddMonoid M'] [PartialOrder M'] [IsPartiallyOrderedMonoid M']
    [PartialOrder X] {d : MDistance X M} {N : NullSeqFamily M} (hreg : d.IsRegular N)
    {D : MDistance (Fin m → X) M'} {N' : NullSeqFamily M'}
    (hFM : D.IsFMSpace N') (hcomp : D.IsComplete N')
    (hproj : ∀ ⦃u : ℕ → Fin m → X⦄ ⦃x : Fin m → X⦄,
      D.ConvergesTo N' u x → ∀ i : Fin m, d.ConvergesTo N (fun n ↦ u n i) (x i))
    {σ : Fin m → Fin m → Fin m} {f : (Fin m → X) → X}
    (hmono : IsPMonotone P (sigmaLift σ f)) {lam : M' → M'} (hlam : IsContractionOp N' lam)
    (hcontr : ∀ ⦃x y : Fin m → X⦄, mixedLe P x y →
      D.dist (sigmaLift σ f x) (sigmaLift σ f y) ≤ lam (D.dist x y))
    (hRiesz : HasUpperRiesz (MixedTuple m P X))
    {x₀ : Fin m → X} (hx₀ : mixedLe P x₀ (sigmaLift σ f x₀)) :
    (∃! xbar : Fin m → X, IsSigmaMultipleFixedPoint σ f xbar) ∧
      ∀ xbar : Fin m → X, IsSigmaMultipleFixedPoint σ f xbar →
        D.ConvergesTo N' (fun n ↦ (sigmaLift σ f)^[n] x₀) xbar ∧ mixedLe P x₀ xbar := by
  obtain ⟨⟨ybar, hyfix, huniq⟩, hprop⟩ := monotone_contraction_existsUnique_of_upperRiesz
    (d := mixedMDistance P D) (f := liftMixedOp (P := P) (sigmaLift σ f)) (hFM.comap _ _)
    (hcomp.comap_surj MixedTuple.ofTuple MixedTuple.ofTuple_injective
      MixedTuple.ofTuple_surjective)
    (mixedMDistance_isRegular_of_proj hreg hproj).isUpperRegular hlam
    (fun _ _ hxy ↦ hmono hxy) (fun _ _ hxy ↦ hcontr hxy) hRiesz
    (show (MixedTuple.toTuple x₀ : MixedTuple m P X) ≤
      liftMixedOp (sigmaLift σ f) (MixedTuple.toTuple x₀) from hx₀)
  refine ⟨⟨ybar.ofTuple, (congrArg MixedTuple.ofTuple hyfix).symm, fun z hz ↦
    congrArg MixedTuple.ofTuple (huniq (MixedTuple.toTuple z) (MixedTuple.ext hz.symm))⟩,
    fun z hz ↦ ?_⟩
  obtain ⟨hzconv, hzle⟩ := hprop (MixedTuple.toTuple z) (MixedTuple.ext hz.symm)
  have hconv' := (D.comap_convergesTo_iff MixedTuple.ofTuple MixedTuple.ofTuple_injective N' _
    (MixedTuple.toTuple z)).mp hzconv
  exact ⟨by simpa only [Function.comp_def, liftMixedOp_iterate, MixedTuple.ofTuple_toTuple]
    using hconv', hzle⟩

end UnifiedProductTransport

section Theorem5Coord

variable {m : ℕ} {X M : Type*} [AddMonoid M] [PartialOrder M] [PartialOrder X]

/-- Uniqueness of `σ̄`-multiple fixed points among tuples `P`-comparable with `x₀` in
`(Fin m → X, prodCoordMDistance m d)`. -/
theorem multipleFixedPoint_unique_comparable {d : MDistance X M} {N : NullSeqFamily M}
    (hd : d.IsFMSpace N) (P : Set (Fin m)) (σ : Fin m → Fin m → Fin m) (f : (Fin m → X) → X)
    (hmono : IsPMonotone P (sigmaLift σ f)) {lam : (Fin m → M) → (Fin m → M)}
    (hlam : IsContractionOp (prodCoordNullSeqFamily m N) lam)
    (hcontr : ∀ ⦃x y : Fin m → X⦄, mixedLe P x y →
      (prodCoordMDistance m d).dist (sigmaLift σ f x) (sigmaLift σ f y) ≤
        lam ((prodCoordMDistance m d).dist x y))
    {x₀ y₁ y₂ : Fin m → X}
    (hy₁ : IsSigmaMultipleFixedPoint σ f y₁) (hy₂ : IsSigmaMultipleFixedPoint σ f y₂)
    (hcomp₁ : mixedLe P x₀ y₁ ∨ mixedLe P y₁ x₀)
    (hcomp₂ : mixedLe P x₀ y₂ ∨ mixedLe P y₂ x₀) : y₁ = y₂ :=
  product_unique_comparable_core (prodCoordMDistance_isFMSpace hd) hmono hlam hcontr hy₁ hy₂
    hcomp₁ hcomp₂

variable [NeZero m] [IsPartiallyOrderedMonoid M]

/-- Multiple fixed point existence and Picard convergence theorem with respect to
`prodCoordMDistance m d` and `prodCoordNullSeqFamily m N`. -/
theorem multipleFixedPoint_exists_fixedPt {d : MDistance X M} {N : NullSeqFamily M}
    (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) (hreg : d.IsRegular N)
    (P : Set (Fin m)) (σ : Fin m → Fin m → Fin m) (f : (Fin m → X) → X)
    (hmono : IsPMonotone P (sigmaLift σ f)) {lam : (Fin m → M) → (Fin m → M)}
    (hlam : IsContractionOp (prodCoordNullSeqFamily m N) lam)
    (hcontr : ∀ ⦃x y : Fin m → X⦄, mixedLe P x y →
      (prodCoordMDistance m d).dist (sigmaLift σ f x) (sigmaLift σ f y) ≤
        lam ((prodCoordMDistance m d).dist x y))
    {x₀ : Fin m → X} (hx₀ : mixedLe P x₀ (sigmaLift σ f x₀)) :
    ∃ xbar : Fin m → X, IsSigmaMultipleFixedPoint σ f xbar ∧
      (prodCoordMDistance m d).ConvergesTo (prodCoordNullSeqFamily m N)
        (fun n ↦ (sigmaLift σ f)^[n] x₀) xbar ∧ mixedLe P x₀ xbar :=
  product_exists_fixedPt_core hreg (prodCoordMDistance_isFMSpace hd)
    (prodCoordMDistance_isComplete hcomp)
    (fun _ _ hconv ↦ prodCoordMDistance_convergesTo_iff.mp hconv)
    hmono hlam hcontr hx₀

/-- Global existence, uniqueness, and Picard convergence of a `σ̄`-multiple fixed point in
`(Fin m → X, prodCoordMDistance m d)` when `MixedTuple m P X` satisfies `HasUpperRiesz`. -/
theorem multipleFixedPoint_existsUnique_of_upperRiesz {d : MDistance X M} {N : NullSeqFamily M}
    (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) (hreg : d.IsRegular N)
    (P : Set (Fin m)) (σ : Fin m → Fin m → Fin m) (f : (Fin m → X) → X)
    (hmono : IsPMonotone P (sigmaLift σ f)) {lam : (Fin m → M) → (Fin m → M)}
    (hlam : IsContractionOp (prodCoordNullSeqFamily m N) lam)
    (hcontr : ∀ ⦃x y : Fin m → X⦄, mixedLe P x y →
      (prodCoordMDistance m d).dist (sigmaLift σ f x) (sigmaLift σ f y) ≤
        lam ((prodCoordMDistance m d).dist x y))
    (hRiesz : HasUpperRiesz (MixedTuple m P X))
    {x₀ : Fin m → X} (hx₀ : mixedLe P x₀ (sigmaLift σ f x₀)) :
    (∃! xbar : Fin m → X, IsSigmaMultipleFixedPoint σ f xbar) ∧
      ∀ xbar : Fin m → X, IsSigmaMultipleFixedPoint σ f xbar →
        (prodCoordMDistance m d).ConvergesTo (prodCoordNullSeqFamily m N)
          (fun n ↦ (sigmaLift σ f)^[n] x₀) xbar ∧ mixedLe P x₀ xbar :=
  product_existsUnique_upperRiesz_core hreg (prodCoordMDistance_isFMSpace hd)
    (prodCoordMDistance_isComplete hcomp)
    (fun _ _ hconv ↦ prodCoordMDistance_convergesTo_iff.mp hconv) hmono hlam hcontr hRiesz hx₀

/-- Global existence, uniqueness, and Picard convergence of a `σ̄`-multiple fixed point in
`(Fin m → X', prodCoordMDistance m d)` when `X'` is a lattice. -/
theorem multipleFixedPoint_existsUnique_of_lattice {X' : Type*} [Lattice X']
    {d : MDistance X' M} {N : NullSeqFamily M}
    (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) (hreg : d.IsRegular N)
    (P : Set (Fin m)) (σ : Fin m → Fin m → Fin m) (f : (Fin m → X') → X')
    (hmono : IsPMonotone P (sigmaLift σ f)) {lam : (Fin m → M) → (Fin m → M)}
    (hlam : IsContractionOp (prodCoordNullSeqFamily m N) lam)
    (hcontr : ∀ ⦃x y : Fin m → X'⦄, mixedLe P x y →
      (prodCoordMDistance m d).dist (sigmaLift σ f x) (sigmaLift σ f y) ≤
        lam ((prodCoordMDistance m d).dist x y))
    {x₀ : Fin m → X'} (hx₀ : mixedLe P x₀ (sigmaLift σ f x₀)) :
    (∃! xbar : Fin m → X', IsSigmaMultipleFixedPoint σ f xbar) ∧
      ∀ xbar : Fin m → X', IsSigmaMultipleFixedPoint σ f xbar →
        (prodCoordMDistance m d).ConvergesTo (prodCoordNullSeqFamily m N)
          (fun n ↦ (sigmaLift σ f)^[n] x₀) xbar ∧ mixedLe P x₀ xbar :=
  multipleFixedPoint_existsUnique_of_upperRiesz hd hcomp hreg P σ f hmono hlam hcontr
    (hasUpperRiesz_mixedTuple_of_lattice P X') hx₀

end Theorem5Coord

section Remark4Sum

variable {m : ℕ} [NeZero m] {X M : Type*}
variable [AddMonoid M] [PartialOrder M] [IsPartiallyOrderedMonoid M] [PartialOrder X]

/-- Multiple fixed point existence and Picard convergence theorem with respect to
`prodSumMDistance m d`. -/
theorem multipleFixedPoint_sum_exists_fixedPt {d : MDistance X M} {N : NullSeqFamily M}
    (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) (hreg : d.IsRegular N)
    (P : Set (Fin m)) (σ : Fin m → Fin m → Fin m) (f : (Fin m → X) → X)
    (hmono : IsPMonotone P (sigmaLift σ f)) {lam : M → M}
    (hlam : IsContractionOp N lam)
    (hcontr : ∀ ⦃x y : Fin m → X⦄, mixedLe P x y →
      (prodSumMDistance m d).dist (sigmaLift σ f x) (sigmaLift σ f y) ≤
        lam ((prodSumMDistance m d).dist x y))
    {x₀ : Fin m → X} (hx₀ : mixedLe P x₀ (sigmaLift σ f x₀)) :
    ∃ xbar : Fin m → X, IsSigmaMultipleFixedPoint σ f xbar ∧
      (prodSumMDistance m d).ConvergesTo N (fun n ↦ (sigmaLift σ f)^[n] x₀) xbar ∧
        mixedLe P x₀ xbar :=
  product_exists_fixedPt_core hreg (prodSumMDistance_isFMSpace hd)
    (prodSumMDistance_isComplete hcomp)
    (fun _ _ hconv ↦ prodSumMDistance_convergesTo_iff.mp hconv)
    hmono hlam hcontr hx₀

/-- Uniqueness of `σ̄`-multiple fixed points among tuples `P`-comparable with `x₀` for
`prodSumMDistance m d`. -/
theorem multipleFixedPoint_sum_unique_comparable {d : MDistance X M} {N : NullSeqFamily M}
    (hd : d.IsFMSpace N) (P : Set (Fin m)) (σ : Fin m → Fin m → Fin m) (f : (Fin m → X) → X)
    (hmono : IsPMonotone P (sigmaLift σ f)) {lam : M → M} (hlam : IsContractionOp N lam)
    (hcontr : ∀ ⦃x y : Fin m → X⦄, mixedLe P x y →
      (prodSumMDistance m d).dist (sigmaLift σ f x) (sigmaLift σ f y) ≤
        lam ((prodSumMDistance m d).dist x y))
    {x₀ y₁ y₂ : Fin m → X}
    (hy₁ : IsSigmaMultipleFixedPoint σ f y₁) (hy₂ : IsSigmaMultipleFixedPoint σ f y₂)
    (hcomp₁ : mixedLe P x₀ y₁ ∨ mixedLe P y₁ x₀)
    (hcomp₂ : mixedLe P x₀ y₂ ∨ mixedLe P y₂ x₀) : y₁ = y₂ :=
  product_unique_comparable_core (prodSumMDistance_isFMSpace hd) hmono hlam hcontr hy₁ hy₂
    hcomp₁ hcomp₂

/-- Global existence, uniqueness, and Picard convergence of a `σ̄`-multiple fixed point for
`prodSumMDistance m d` when `MixedTuple m P X` satisfies `HasUpperRiesz`. -/
theorem multipleFixedPoint_sum_existsUnique_of_upperRiesz {d : MDistance X M} {N : NullSeqFamily M}
    (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) (hreg : d.IsRegular N)
    (P : Set (Fin m)) (σ : Fin m → Fin m → Fin m) (f : (Fin m → X) → X)
    (hmono : IsPMonotone P (sigmaLift σ f)) {lam : M → M} (hlam : IsContractionOp N lam)
    (hcontr : ∀ ⦃x y : Fin m → X⦄, mixedLe P x y →
      (prodSumMDistance m d).dist (sigmaLift σ f x) (sigmaLift σ f y) ≤
        lam ((prodSumMDistance m d).dist x y))
    (hRiesz : HasUpperRiesz (MixedTuple m P X))
    {x₀ : Fin m → X} (hx₀ : mixedLe P x₀ (sigmaLift σ f x₀)) :
    (∃! xbar : Fin m → X, IsSigmaMultipleFixedPoint σ f xbar) ∧
      ∀ xbar : Fin m → X, IsSigmaMultipleFixedPoint σ f xbar →
        (prodSumMDistance m d).ConvergesTo N (fun n ↦ (sigmaLift σ f)^[n] x₀) xbar ∧
          mixedLe P x₀ xbar :=
  product_existsUnique_upperRiesz_core hreg (prodSumMDistance_isFMSpace hd)
    (prodSumMDistance_isComplete hcomp)
    (fun _ _ hconv ↦ prodSumMDistance_convergesTo_iff.mp hconv) hmono hlam hcontr hRiesz hx₀

/-- Global existence, uniqueness, and Picard convergence of a `σ̄`-multiple fixed point for
`prodSumMDistance m d` when `X'` is a lattice. -/
theorem multipleFixedPoint_sum_existsUnique_of_lattice {X' : Type*} [Lattice X']
    {d : MDistance X' M} {N : NullSeqFamily M}
    (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) (hreg : d.IsRegular N)
    (P : Set (Fin m)) (σ : Fin m → Fin m → Fin m) (f : (Fin m → X') → X')
    (hmono : IsPMonotone P (sigmaLift σ f)) {lam : M → M} (hlam : IsContractionOp N lam)
    (hcontr : ∀ ⦃x y : Fin m → X'⦄, mixedLe P x y →
      (prodSumMDistance m d).dist (sigmaLift σ f x) (sigmaLift σ f y) ≤
        lam ((prodSumMDistance m d).dist x y))
    {x₀ : Fin m → X'} (hx₀ : mixedLe P x₀ (sigmaLift σ f x₀)) :
    (∃! xbar : Fin m → X', IsSigmaMultipleFixedPoint σ f xbar) ∧
      ∀ xbar : Fin m → X', IsSigmaMultipleFixedPoint σ f xbar →
        (prodSumMDistance m d).ConvergesTo N (fun n ↦ (sigmaLift σ f)^[n] x₀) xbar ∧
          mixedLe P x₀ xbar :=
  multipleFixedPoint_sum_existsUnique_of_upperRiesz hd hcomp hreg P σ f hmono hlam hcontr
    (hasUpperRiesz_mixedTuple_of_lattice P X') hx₀

end Remark4Sum

section Remark4Sup

variable {m : ℕ} [NeZero m] {X M : Type*}
variable [AddMonoid M] [SemilatticeSup M] [IsPartiallyOrderedMonoid M] [PartialOrder X]

/-- Multiple fixed point existence and Picard convergence theorem with respect to
`prodSupMDistance m d` when `N` is closed under pointwise binary suprema. -/
theorem multipleFixedPoint_sup_exists_fixedPt {d : MDistance X M} {N : NullSeqFamily M}
    (hsup : ∀ ⦃u v : ℕ → M⦄, u ∈ N → v ∈ N → (fun n ↦ u n ⊔ v n) ∈ N)
    (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) (hreg : d.IsRegular N)
    (P : Set (Fin m)) (σ : Fin m → Fin m → Fin m) (f : (Fin m → X) → X)
    (hmono : IsPMonotone P (sigmaLift σ f)) {lam : M → M}
    (hlam : IsContractionOp N lam)
    (hcontr : ∀ ⦃x y : Fin m → X⦄, mixedLe P x y →
      (prodSupMDistance m d).dist (sigmaLift σ f x) (sigmaLift σ f y) ≤
        lam ((prodSupMDistance m d).dist x y))
    {x₀ : Fin m → X} (hx₀ : mixedLe P x₀ (sigmaLift σ f x₀)) :
    ∃ xbar : Fin m → X, IsSigmaMultipleFixedPoint σ f xbar ∧
      (prodSupMDistance m d).ConvergesTo N (fun n ↦ (sigmaLift σ f)^[n] x₀) xbar ∧
        mixedLe P x₀ xbar :=
  product_exists_fixedPt_core hreg (prodSupMDistance_isFMSpace hsup hd)
    (prodSupMDistance_isComplete hsup hcomp)
    (fun _ _ hconv ↦ (prodSupMDistance_convergesTo_iff hsup).mp hconv)
    hmono hlam hcontr hx₀

/-- Uniqueness of `σ̄`-multiple fixed points among tuples `P`-comparable with `x₀` for
`prodSupMDistance m d`. -/
theorem multipleFixedPoint_sup_unique_comparable {d : MDistance X M} {N : NullSeqFamily M}
    (hsup : ∀ ⦃u v : ℕ → M⦄, u ∈ N → v ∈ N → (fun n ↦ u n ⊔ v n) ∈ N)
    (hd : d.IsFMSpace N) (P : Set (Fin m)) (σ : Fin m → Fin m → Fin m) (f : (Fin m → X) → X)
    (hmono : IsPMonotone P (sigmaLift σ f)) {lam : M → M} (hlam : IsContractionOp N lam)
    (hcontr : ∀ ⦃x y : Fin m → X⦄, mixedLe P x y →
      (prodSupMDistance m d).dist (sigmaLift σ f x) (sigmaLift σ f y) ≤
        lam ((prodSupMDistance m d).dist x y))
    {x₀ y₁ y₂ : Fin m → X}
    (hy₁ : IsSigmaMultipleFixedPoint σ f y₁) (hy₂ : IsSigmaMultipleFixedPoint σ f y₂)
    (hcomp₁ : mixedLe P x₀ y₁ ∨ mixedLe P y₁ x₀)
    (hcomp₂ : mixedLe P x₀ y₂ ∨ mixedLe P y₂ x₀) : y₁ = y₂ :=
  product_unique_comparable_core (prodSupMDistance_isFMSpace hsup hd) hmono hlam hcontr hy₁ hy₂
    hcomp₁ hcomp₂

/-- Global existence, uniqueness, and Picard convergence of a `σ̄`-multiple fixed point for
`prodSupMDistance m d` when `MixedTuple m P X` satisfies `HasUpperRiesz`. -/
theorem multipleFixedPoint_sup_existsUnique_of_upperRiesz {d : MDistance X M} {N : NullSeqFamily M}
    (hsup : ∀ ⦃u v : ℕ → M⦄, u ∈ N → v ∈ N → (fun n ↦ u n ⊔ v n) ∈ N)
    (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) (hreg : d.IsRegular N)
    (P : Set (Fin m)) (σ : Fin m → Fin m → Fin m) (f : (Fin m → X) → X)
    (hmono : IsPMonotone P (sigmaLift σ f)) {lam : M → M} (hlam : IsContractionOp N lam)
    (hcontr : ∀ ⦃x y : Fin m → X⦄, mixedLe P x y →
      (prodSupMDistance m d).dist (sigmaLift σ f x) (sigmaLift σ f y) ≤
        lam ((prodSupMDistance m d).dist x y))
    (hRiesz : HasUpperRiesz (MixedTuple m P X))
    {x₀ : Fin m → X} (hx₀ : mixedLe P x₀ (sigmaLift σ f x₀)) :
    (∃! xbar : Fin m → X, IsSigmaMultipleFixedPoint σ f xbar) ∧
      ∀ xbar : Fin m → X, IsSigmaMultipleFixedPoint σ f xbar →
        (prodSupMDistance m d).ConvergesTo N (fun n ↦ (sigmaLift σ f)^[n] x₀) xbar ∧
          mixedLe P x₀ xbar :=
  product_existsUnique_upperRiesz_core hreg (prodSupMDistance_isFMSpace hsup hd)
    (prodSupMDistance_isComplete hsup hcomp)
    (fun _ _ hconv ↦ (prodSupMDistance_convergesTo_iff hsup).mp hconv)
    hmono hlam hcontr hRiesz hx₀

/-- Global existence, uniqueness, and Picard convergence of a `σ̄`-multiple fixed point for
`prodSupMDistance m d` when `X'` is a lattice. -/
theorem multipleFixedPoint_sup_existsUnique_of_lattice {X' : Type*} [Lattice X']
    {d : MDistance X' M} {N : NullSeqFamily M}
    (hsup : ∀ ⦃u v : ℕ → M⦄, u ∈ N → v ∈ N → (fun n ↦ u n ⊔ v n) ∈ N)
    (hd : d.IsFMSpace N) (hcomp : d.IsComplete N) (hreg : d.IsRegular N)
    (P : Set (Fin m)) (σ : Fin m → Fin m → Fin m) (f : (Fin m → X') → X')
    (hmono : IsPMonotone P (sigmaLift σ f)) {lam : M → M} (hlam : IsContractionOp N lam)
    (hcontr : ∀ ⦃x y : Fin m → X'⦄, mixedLe P x y →
      (prodSupMDistance m d).dist (sigmaLift σ f x) (sigmaLift σ f y) ≤
        lam ((prodSupMDistance m d).dist x y))
    {x₀ : Fin m → X'} (hx₀ : mixedLe P x₀ (sigmaLift σ f x₀)) :
    (∃! xbar : Fin m → X', IsSigmaMultipleFixedPoint σ f xbar) ∧
      ∀ xbar : Fin m → X', IsSigmaMultipleFixedPoint σ f xbar →
        (prodSupMDistance m d).ConvergesTo N (fun n ↦ (sigmaLift σ f)^[n] x₀) xbar ∧
          mixedLe P x₀ xbar :=
  multipleFixedPoint_sup_existsUnique_of_upperRiesz hsup hd hcomp hreg P σ f hmono hlam hcontr
    (hasUpperRiesz_mixedTuple_of_lattice P X') hx₀

end Remark4Sup

end MultipleFixedPoints

/-! ### Benchmark instantiations and sanity checks -/

section BenchmarkInstantiations

private lemma realNullSeqFamily_eq_epsilon :
    realNullSeqFamily = epsilonNullSeqFamily realPosEpsilonSet := by
  refine SetLike.ext fun u ↦ ?_
  rw [mem_realNullSeqFamily_iff, mem_epsilonNullSeqFamily_iff]
  refine and_congr_right fun hu ↦ ?_
  rw [Metric.tendsto_atTop]
  refine forall₂_congr fun ε _ ↦ exists_congr fun K ↦ forall₂_congr fun n _ ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu n)]

private lemma mul_real_iterate (c a : ℝ) : ∀ n : ℕ, (fun x : ℝ ↦ c * x)^[n] a = c ^ n * a
  | 0 => by simp
  | n + 1 => by rw [Function.iterate_succ_apply', mul_real_iterate c a n, pow_succ', mul_assoc]

private lemma sum_Icc_pow_succ_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (n m : ℕ) :
    ∑ k ∈ Finset.Icc n m, c ^ (k + 1) ≤ c ^ (n + 1) / (1 - c) := by
  by_cases hnm : n ≤ m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    clear hnm
    have h1c : 0 < 1 - c := sub_pos.mpr hc1
    have hc1_ne : c - 1 ≠ 0 := sub_ne_zero.mpr hc1.ne
    have hsum : ∑ k ∈ Finset.Icc n (n + d), c ^ (k + 1) =
        c ^ (n + 1) * ∑ j ∈ Finset.range (d + 1), c ^ j := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega), ih,
          Finset.sum_range_succ (n := d + 1), mul_add, ← pow_add,
          show n + 1 + (d + 1) = n + d + 1 + 1 by omega]
    rw [hsum, geom_sum_eq hc1.ne,
      show (c ^ (d + 1) - 1) / (c - 1) = (1 - c ^ (d + 1)) / (1 - c) by field_simp; ring]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sub_le_self 1 (pow_nonneg hc0 _)) h1c.le) (pow_nonneg hc0 _)).trans_eq (mul_one_div _ _)
  · rw [Finset.Icc_eq_empty hnm, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hc0 _) (sub_nonneg.mpr hc1.le)

/-- Real scalar multiplication `x ↦ c * x` with `0 ≤ c < 1` belongs to `IsContractionOp
realNullSeqFamily`. -/
theorem isContractionOp_mul_real {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsContractionOp realNullSeqFamily (fun x : ℝ ↦ c * x) where
  mapsTo_posCone _ hx := mul_nonneg hc0 hx
  monoOn_posCone _ _ _ hxy := mul_le_mul_of_nonneg_left hxy hc0
  mem_of_mem u hu := by
    rw [mem_realNullSeqFamily_iff] at hu ⊢
    exact ⟨fun n ↦ mul_nonneg hc0 (hu.1 n), by simpa only [mul_zero] using hu.2.const_mul c⟩
  isCauchySeries_iterate a ha := by
    rw [realNullSeqFamily_eq_epsilon, isCauchySeries_epsilonNullSeqFamily_iff realPosEpsilonSet
      (fun n ↦ by rw [mul_real_iterate]; exact mul_nonneg (pow_nonneg hc0 (n + 1)) ha)]
    intro e he
    have h1c : 0 < 1 - c := sub_pos.mpr hc1
    have htend : Tendsto (fun n : ℕ ↦ c ^ (n + 1) * a / (1 - c)) atTop (𝓝 0) := by
      have hpow1 :=
        (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1)
      simpa only [zero_mul, zero_div] using (hpow1.mul_const a).div_const (1 - c)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) e he
    refine ⟨K, fun n m hn _ ↦ ?_⟩
    rw [orderedSum_eq_sum_Icc]
    have hsum_eq : ∑ k ∈ Finset.Icc n m, (fun x : ℝ ↦ c * x)^[k + 1] a =
        (∑ k ∈ Finset.Icc n m, c ^ (k + 1)) * a := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ mul_real_iterate c a (k + 1)
    have hle1 : ∑ k ∈ Finset.Icc n m, (fun x : ℝ ↦ c * x)^[k + 1] a ≤
        c ^ (n + 1) * a / (1 - c) := by
      rw [hsum_eq, show c ^ (n + 1) * a / (1 - c) = (c ^ (n + 1) / (1 - c)) * a by ring]
      exact mul_le_mul_of_nonneg_right (sum_Icc_pow_succ_le hc0 hc1 n m) ha
    have hle2 : c ^ (n + 1) * a / (1 - c) ≤ c ^ (K + 1) * a / (1 - c) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hc0 hc1.le (Nat.add_le_add_right hn 1)) ha) h1c.le
    have hlt : c ^ (K + 1) * a / (1 - c) < e := by
      have hnn : 0 ≤ c ^ (K + 1) * a / (1 - c) :=
        div_nonneg (mul_nonneg (pow_nonneg hc0 _) ha) h1c.le
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hK K le_rfl
    exact lt_of_le_of_lt (hle1.trans hle2) hlt

/-- The classical metric distance on `ℝ` has regular `realNullSeqFamily`-convergence. -/
theorem metricMMetric_real_isRegular :
    (metricMMetric ℝ).toMDistance.IsRegular realNullSeqFamily :=
  ⟨fun _ _ hu hconv n ↦ ge_of_tendsto (metricMMetric_convergesTo_iff.mp hconv)
    (eventually_atTop.mpr ⟨n, fun _ hm ↦ hu hm⟩),
   fun _ _ hu hconv n ↦ le_of_tendsto (metricMMetric_convergesTo_iff.mp hconv)
    (eventually_atTop.mpr ⟨n, fun _ hm ↦ hu hm⟩)⟩

/-- The non-metric `FM`-distance space `(ℝ, piecewiseQuadDist)` has regular
`realNullSeqFamily`-convergence. -/
theorem piecewiseQuadDist_isRegular : piecewiseQuadDist.IsRegular realNullSeqFamily :=
  ⟨fun _ _ hu hconv n ↦ ge_of_tendsto (piecewiseQuadDist_convergesTo_iff.mp hconv)
    (eventually_atTop.mpr ⟨n, fun _ hm ↦ hu hm⟩),
   fun _ _ hu hconv n ↦ le_of_tendsto (piecewiseQuadDist_convergesTo_iff.mp hconv)
    (eventually_atTop.mpr ⟨n, fun _ hm ↦ hu hm⟩)⟩

/-- Classical Banach contraction principle deduced from `general_contraction` via
`metricMMetric` and `isContractionOp_mul_real`. -/
theorem banach_contraction_metricSpace {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {f : X → X} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hf : ∀ x y : X, dist (f x) (f y) ≤ c * dist x y) :
    ∃! xbar : X, Function.IsFixedPt f xbar ∧
      ∀ x₀ : X, Tendsto (fun n ↦ f^[n] x₀) atTop (𝓝 xbar) := by
  have hf' : ∀ x y : X, (metricMMetric X).toMDistance.dist (f x) (f y) ≤
      c * (metricMMetric X).toMDistance.dist x y := by
    simpa only [metricMMetric_dist] using hf
  obtain ⟨xbar, ⟨hfix, hconv⟩, huniq⟩ := general_contraction
    (metricMMetric_isFMSpace X realNullSeqFamily) (metricMMetric_isComplete X)
    (isContractionOp_mul_real hc0 hc1) hf'
  refine ⟨xbar, ⟨hfix, fun x₀ ↦ metricMMetric_convergesTo_iff.mp (hconv x₀)⟩,
    fun y ⟨hyfix, hyconv⟩ ↦ huniq y ⟨hyfix, fun x₀ ↦ metricMMetric_convergesTo_iff.mpr (hyconv x₀)⟩⟩

end BenchmarkInstantiations

end Papers.arxiv_2103_13914
