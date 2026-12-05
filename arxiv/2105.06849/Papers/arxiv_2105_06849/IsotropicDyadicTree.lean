module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ido Ben-Shaul, Shai Dekel, "Sparsity-Probe:
   Analysis tool for Deep Learning Models", arXiv:2105.06849 (v1),
   https://arxiv.org/abs/2105.06849. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06849.Defs

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Two-Dimensional Isotropic Dyadic Partition Tree and Cell Geometry

This module constructs the canonical two-dimensional non-adaptive isotropic dyadic partition tree
$\mathcal{T}_I$ on $[0, 1]^2 \subset \mathbb{R}^2$ used in Lemma 3.1 (``) of
Ben-Shaul and Dekel (`arXiv:2105.06849v1`), proves its coordinate-rectangle enclosures, exact
Lebesgue cell areas ($2^{-k}$ at depth $k$ and $2^{-2m}$ at even depth $2m$), axis-alignment, and
mesh refinement, and indexes its even-depth dyadic squares.

## Main declarations

* `Papers.arxiv_2105_06849.dyadicLower`, `Papers.arxiv_2105_06849.dyadicUpper`,
  `Papers.arxiv_2105_06849.isotropicDyadicTree`: canonical 2D isotropic dyadic partition tree
  $\mathcal{T}_I$ rooted at `unitCube 2`.
* `Papers.arxiv_2105_06849.isotropicDyadicTree_cellRegion_subset_Icc`,
  `Papers.arxiv_2105_06849.Ioo_subset_isotropicDyadicTree_cellRegion`: closed/open dyadic
  rectangle sandwiching of every tree cell.
* `Papers.arxiv_2105_06849.volume_isotropicDyadicTree_cellRegion`,
  `Papers.arxiv_2105_06849.volume_real_isotropicDyadicTree_cellRegion`,
  `Papers.arxiv_2105_06849.volume_real_isotropicDyadicTree_cellRegion_even`: exact cell area
  formulas.
* `Papers.arxiv_2105_06849.isotropicDyadicTree_isAxisAligned`,
  `Papers.arxiv_2105_06849.isotropicDyadicTree_isRefining`: axis-alignment and mesh refinement.
* `Papers.arxiv_2105_06849.evenGridNode`: explicit node address of the `(i₀, i₁)` dyadic square
  at even depth `2 * m`.

## Source correspondence

* `SIMODS_main.tex`, Section 3.2.1, lines 315–318 (``) and Appendix A,
  lines 611–614: definition and cell areas of the isotropic dyadic tree $\mathcal{T}_I$ on
  $[0, 1]^2$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_06849

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-- Active split coordinate `⟨u.length % 2, _⟩ : Fin 2` at node `u` of `isotropicDyadicTree`. -/
def dyadicSplitCoord (u : List Bool) : Fin 2 := ⟨u.length % 2, Nat.mod_lt _ (by decide)⟩

/-- Number of splits along coordinate `i : Fin 2` performed along node address `u`. -/
def dyadicCoordSplits (u : List Bool) (i : Fin 2) : ℕ :=
  if i.1 = 0 then (u.length + 1) / 2 else u.length / 2

theorem dyadicCoordSplits_cons (b : Bool) (u : List Bool) (i : Fin 2) :
    dyadicCoordSplits (b :: u) i =
      dyadicCoordSplits u i + if i = dyadicSplitCoord u then 1 else 0 := by
  fin_cases i <;> dsimp only [dyadicCoordSplits, dyadicSplitCoord, List.length_cons] <;>
    simp only [Fin.mk.injEq, ↓reduceIte, one_ne_zero] <;> split_ifs <;> omega

/-- Integer grid index along coordinate `i : Fin 2` of the dyadic rectangle at node `u`. -/
def dyadicGridCoord : List Bool → Fin 2 → ℕ
  | [], _ => 0
  | b :: u, i =>
      if i = dyadicSplitCoord u then 2 * dyadicGridCoord u i + if b then 1 else 0
      else dyadicGridCoord u i

theorem dyadicGridCoord_lt_pow (u : List Bool) (i : Fin 2) :
    dyadicGridCoord u i < 2 ^ dyadicCoordSplits u i := by
  induction u with
  | nil => simp [dyadicGridCoord, dyadicCoordSplits]
  | cons b u ih =>
    by_cases hi : i = dyadicSplitCoord u
    · subst hi; simp only [dyadicCoordSplits_cons, dyadicGridCoord, ↓reduceIte]
      rw [pow_add, pow_one]; cases b <;> simp <;> omega
    · simp only [dyadicCoordSplits_cons, dyadicGridCoord, hi, ↓reduceIte, add_zero]; exact ih

/-- Coordinate-wise lower endpoint of the dyadic rectangle at node `u` of `isotropicDyadicTree`. -/
noncomputable def dyadicLower (u : List Bool) (i : Fin 2) : ℝ :=
  (dyadicGridCoord u i : ℝ) / (2 : ℝ) ^ dyadicCoordSplits u i

/-- Coordinate-wise upper endpoint of the dyadic rectangle at node `u` of `isotropicDyadicTree`. -/
noncomputable def dyadicUpper (u : List Bool) (i : Fin 2) : ℝ :=
  ((dyadicGridCoord u i : ℝ) + 1) / (2 : ℝ) ^ dyadicCoordSplits u i

@[simp] theorem dyadicLower_nil (i : Fin 2) : dyadicLower [] i = 0 := by
  simp [dyadicLower, dyadicGridCoord, dyadicCoordSplits]

@[simp] theorem dyadicUpper_nil (i : Fin 2) : dyadicUpper [] i = 1 := by
  simp [dyadicUpper, dyadicGridCoord, dyadicCoordSplits]

@[simp] theorem dyadicLower_false_cons (u : List Bool) (i : Fin 2) :
    dyadicLower (false :: u) i = dyadicLower u i := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ dyadicCoordSplits u i := by positivity
  by_cases hi : i = dyadicSplitCoord u <;>
    simp only [dyadicLower, dyadicCoordSplits_cons, dyadicGridCoord, hi, Bool.false_eq_true,
      ↓reduceIte, add_zero]
  rw [pow_add, pow_one]; push_cast; field_simp [hpos.ne']

theorem dyadicUpper_false_cons (u : List Bool) (i : Fin 2) :
    dyadicUpper (false :: u) i =
      if i = dyadicSplitCoord u then (dyadicLower u i + dyadicUpper u i) / 2
      else dyadicUpper u i := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ dyadicCoordSplits u i := by positivity
  by_cases hi : i = dyadicSplitCoord u <;>
    simp only [dyadicLower, dyadicUpper, dyadicCoordSplits_cons, dyadicGridCoord, hi,
      Bool.false_eq_true, ↓reduceIte, add_zero]
  rw [pow_add, pow_one]; push_cast; field_simp [hpos.ne']; ring

theorem dyadicLower_true_cons (u : List Bool) (i : Fin 2) :
    dyadicLower (true :: u) i =
      if i = dyadicSplitCoord u then (dyadicLower u i + dyadicUpper u i) / 2
      else dyadicLower u i := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ dyadicCoordSplits u i := by positivity
  by_cases hi : i = dyadicSplitCoord u <;>
    simp only [dyadicLower, dyadicUpper, dyadicCoordSplits_cons, dyadicGridCoord, hi, ↓reduceIte,
      add_zero]
  rw [pow_add, pow_one]; push_cast; field_simp [hpos.ne']; ring

@[simp] theorem dyadicUpper_true_cons (u : List Bool) (i : Fin 2) :
    dyadicUpper (true :: u) i = dyadicUpper u i := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ dyadicCoordSplits u i := by positivity
  by_cases hi : i = dyadicSplitCoord u <;>
    simp only [dyadicUpper, dyadicCoordSplits_cons, dyadicGridCoord, hi, ↓reduceIte, add_zero]
  rw [pow_add, pow_one]; push_cast; field_simp [hpos.ne']; ring

private lemma dyadicUpper_sub_dyadicLower_eq (u : List Bool) (i : Fin 2) :
    dyadicUpper u i - dyadicLower u i = (1 / 2 : ℝ) ^ dyadicCoordSplits u i := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ dyadicCoordSplits u i := by positivity
  simp only [dyadicLower, dyadicUpper, one_div, inv_pow]; field_simp [hpos.ne']; ring

/-- Width of the horizontal interval at node `u` of `isotropicDyadicTree`. -/
theorem dyadicUpper_sub_dyadicLower_zero (u : List Bool) :
    dyadicUpper u 0 - dyadicLower u 0 = (1 / 2 : ℝ) ^ ((u.length + 1) / 2) := by
  simpa [dyadicCoordSplits] using dyadicUpper_sub_dyadicLower_eq u 0

/-- Width of the vertical interval at node `u` of `isotropicDyadicTree`. -/
theorem dyadicUpper_sub_dyadicLower_one (u : List Bool) :
    dyadicUpper u 1 - dyadicLower u 1 = (1 / 2 : ℝ) ^ (u.length / 2) := by
  simpa [dyadicCoordSplits] using dyadicUpper_sub_dyadicLower_eq u 1

/-- At even depth `2 * k`, every node rectangle is a square of side length `(1 / 2) ^ k`. -/
theorem dyadicUpper_sub_dyadicLower_even {k : ℕ} {u : List Bool}
    (hu : u ∈ levelNodes (2 * k)) (i : Fin 2) :
    dyadicUpper u i - dyadicLower u i = (1 / 2 : ℝ) ^ k := by
  have hlen : u.length = 2 * k := mem_levelNodes.mp hu
  fin_cases i <;> dsimp
  · rw [dyadicUpper_sub_dyadicLower_zero, hlen]; congr 1; omega
  · rw [dyadicUpper_sub_dyadicLower_one, hlen]; congr 1; omega

/-- Every coordinate interval `[dyadicLower u i, dyadicUpper u i]` has strictly positive length. -/
theorem dyadicLower_lt_dyadicUpper (u : List Bool) (i : Fin 2) :
    dyadicLower u i < dyadicUpper u i := by
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ dyadicCoordSplits u i := by positivity
  linarith [dyadicUpper_sub_dyadicLower_eq u i]

theorem dyadicLower_le_dyadicUpper (u : List Bool) (i : Fin 2) :
    dyadicLower u i ≤ dyadicUpper u i := (dyadicLower_lt_dyadicUpper u i).le

/-- Nonnegativity of `dyadicLower u i`. -/
theorem dyadicLower_nonneg (u : List Bool) (i : Fin 2) : 0 ≤ dyadicLower u i := by
  simp only [dyadicLower]; positivity

/-- Upper bound `dyadicUpper u i ≤ 1`. -/
theorem dyadicUpper_le_one (u : List Bool) (i : Fin 2) : dyadicUpper u i ≤ 1 := by
  simp only [dyadicUpper]
  have hle : dyadicGridCoord u i + 1 ≤ 2 ^ dyadicCoordSplits u i := dyadicGridCoord_lt_pow u i
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast hle)

/-- Canonical two-dimensional non-adaptive isotropic dyadic partition tree rooted at `unitCube 2`,
splitting alternately along coordinate `0` (even depths) and coordinate `1` (odd depths). -/
noncomputable def isotropicDyadicTree : BinaryPartitionTree 2 where
  root := unitCube 2
  split u :=
    { normal := EuclideanSpace.single (dyadicSplitCoord u) 1
      threshold :=
        (dyadicLower u (dyadicSplitCoord u) + dyadicUpper u (dyadicSplitCoord u)) / 2 }

@[simp] theorem isotropicDyadicTree_root : isotropicDyadicTree.root = unitCube 2 := by rfl

private lemma inner_dyadicSplit_normal (u : List Bool) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪(isotropicDyadicTree.split u).normal, x⟫ = x (dyadicSplitCoord u) := by
  change ⟪EuclideanSpace.single (dyadicSplitCoord u) (1 : ℝ), x⟫ = x (dyadicSplitCoord u)
  simp [EuclideanSpace.inner_single_left]

/-- Every cell of `isotropicDyadicTree` is contained in its closed dyadic coordinate rectangle. -/
theorem isotropicDyadicTree_cellRegion_subset_Icc (u : List Bool) :
    isotropicDyadicTree.cellRegion u ⊆
      {x | ∀ i : Fin 2, x i ∈ Icc (dyadicLower u i) (dyadicUpper u i)} := by
  induction u with
  | nil =>
    intro x hx i
    rw [BinaryPartitionTree.cellRegion_nil, isotropicDyadicTree_root, mem_unitCube] at hx
    simpa using hx i
  | cons b u ih =>
    cases b <;> intro x hx i
    · rw [BinaryPartitionTree.cellRegion_false_cons, mem_inter_iff,
        HyperplaneSplit.mem_leftHalfSpace, inner_dyadicSplit_normal] at hx
      rw [dyadicLower_false_cons, dyadicUpper_false_cons]
      split_ifs with hi <;> [exact hi ▸ ⟨(ih hx.1 _).1, hx.2⟩; exact ih hx.1 i]
    · rw [BinaryPartitionTree.cellRegion_true_cons, mem_inter_iff,
        HyperplaneSplit.mem_rightHalfSpace, inner_dyadicSplit_normal] at hx
      rw [dyadicLower_true_cons, dyadicUpper_true_cons]
      split_ifs with hi <;> [exact hi ▸ ⟨hx.2.le, (ih hx.1 _).2⟩; exact ih hx.1 i]

/-- Every cell of `isotropicDyadicTree` contains its open dyadic coordinate rectangle. -/
theorem Ioo_subset_isotropicDyadicTree_cellRegion (u : List Bool) :
    {x | ∀ i : Fin 2, x i ∈ Ioo (dyadicLower u i) (dyadicUpper u i)} ⊆
      isotropicDyadicTree.cellRegion u := by
  induction u with
  | nil =>
    intro x hx; rw [BinaryPartitionTree.cellRegion_nil, isotropicDyadicTree_root, mem_unitCube]
    exact fun i ↦ Ioo_subset_Icc_self (by simpa using hx i)
  | cons b u ih =>
    cases b <;> intro x hx
    · rw [BinaryPartitionTree.cellRegion_false_cons, mem_inter_iff,
        HyperplaneSplit.mem_leftHalfSpace, inner_dyadicSplit_normal]
      refine ⟨ih fun i ↦ ?_, ?_⟩
      · have hxi := hx i; rw [dyadicLower_false_cons, dyadicUpper_false_cons] at hxi
        split_ifs at hxi <;>
          [exact ⟨hxi.1, by linarith [hxi.2, dyadicLower_lt_dyadicUpper u i]⟩; exact hxi]
      · have hxc := hx (dyadicSplitCoord u)
        rw [dyadicUpper_false_cons] at hxc; simp only [↓reduceIte] at hxc; exact hxc.2.le
    · rw [BinaryPartitionTree.cellRegion_true_cons, mem_inter_iff,
        HyperplaneSplit.mem_rightHalfSpace, inner_dyadicSplit_normal]
      refine ⟨ih fun i ↦ ?_, ?_⟩
      · have hxi := hx i; rw [dyadicLower_true_cons, dyadicUpper_true_cons] at hxi
        split_ifs at hxi <;>
          [exact ⟨by linarith [hxi.1, dyadicLower_lt_dyadicUpper u i], hxi.2⟩; exact hxi]
      · have hxc := hx (dyadicSplitCoord u)
        rw [dyadicLower_true_cons] at hxc; simp only [↓reduceIte] at hxc; exact hxc.1

/-- Closedness of the two-dimensional unit square `unitCube 2`. -/
theorem isClosed_unitCube_two : IsClosed (unitCube 2) := by
  have heq : unitCube 2 = (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹' Icc 0 1 := by
    ext x; rw [mem_unitCube]; exact forall_and
  rw [heq]; exact isClosed_Icc.preimage (EuclideanSpace.equiv (Fin 2) ℝ).continuous

/-- Compactness of the two-dimensional unit square `unitCube 2`. -/
theorem isCompact_unitCube_two : IsCompact (unitCube 2) := by
  have heq : unitCube 2 = (EuclideanSpace.equiv (Fin 2) ℝ).symm '' Icc 0 1 := by
    ext x; rw [mem_unitCube]
    refine ⟨fun hx ↦ ⟨EuclideanSpace.equiv (Fin 2) ℝ x, forall_and.mp hx,
      (EuclideanSpace.equiv (Fin 2) ℝ).symm_apply_apply x⟩, fun ⟨_, hy, h⟩ ↦ h ▸ forall_and.mpr hy⟩
  rw [heq]; exact isCompact_Icc.image (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous

/-- Every cell of `isotropicDyadicTree` is Lebesgue measurable. -/
theorem measurableSet_isotropicDyadicTree_cellRegion (u : List Bool) :
    MeasurableSet (isotropicDyadicTree.cellRegion u) := by
  induction u with
  | nil =>
    rw [BinaryPartitionTree.cellRegion_nil, isotropicDyadicTree_root]
    exact isClosed_unitCube_two.measurableSet
  | cons b u ih =>
    cases b
    · rw [BinaryPartitionTree.cellRegion_false_cons, HyperplaneSplit.leftHalfSpace_def]
      exact ih.inter
        (isClosed_le (continuous_const.inner continuous_id) continuous_const).measurableSet
    · rw [BinaryPartitionTree.cellRegion_true_cons, HyperplaneSplit.rightHalfSpace_def]
      exact ih.inter
        (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet

/-- Every cell of `isotropicDyadicTree` is convex in `ℝ^2`. -/
theorem convex_isotropicDyadicTree_cellRegion (u : List Bool) :
    Convex ℝ (isotropicDyadicTree.cellRegion u) := by
  induction u with
  | nil =>
    rw [BinaryPartitionTree.cellRegion_nil, isotropicDyadicTree_root, unitCube_def]
    exact fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab
  | cons b u ih =>
    cases b
    · rw [BinaryPartitionTree.cellRegion_false_cons, HyperplaneSplit.leftHalfSpace_def]
      exact ih.inter ((convex_Iic _).linear_preimage (innerSL ℝ _).toLinearMap)
    · rw [BinaryPartitionTree.cellRegion_true_cons, HyperplaneSplit.rightHalfSpace_def]
      exact ih.inter ((convex_Ioi _).linear_preimage (innerSL ℝ _).toLinearMap)

/-- Every cell of `isotropicDyadicTree` is nonempty. -/
theorem isotropicDyadicTree_cellRegion_nonempty (u : List Bool) :
    (isotropicDyadicTree.cellRegion u).Nonempty := by
  refine ⟨WithLp.toLp 2 fun i : Fin 2 ↦ (dyadicLower u i + dyadicUpper u i) / 2,
    Ioo_subset_isotropicDyadicTree_cellRegion u fun i ↦ ?_⟩
  have hlt := dyadicLower_lt_dyadicUpper u i; exact ⟨by linarith, by linarith⟩

/-- Every cell of `isotropicDyadicTree` is connected. -/
theorem isConnected_isotropicDyadicTree_cellRegion (u : List Bool) :
    IsConnected (isotropicDyadicTree.cellRegion u) :=
  (convex_isotropicDyadicTree_cellRegion u).isConnected
    (isotropicDyadicTree_cellRegion_nonempty u)

/-- Exact Lebesgue area `(1 / 2) ^ u.length` (in `ℝ≥0∞`) of `isotropicDyadicTree.cellRegion u`. -/
theorem volume_isotropicDyadicTree_cellRegion (u : List Bool) :
    volume (isotropicDyadicTree.cellRegion u) = ENNReal.ofReal ((1 / 2 : ℝ) ^ u.length) := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (ι := Fin 2)
  have hcl : volume {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Icc (dyadicLower u i)
      (dyadicUpper u i)} = ∏ i : Fin 2, ENNReal.ofReal (dyadicUpper u i - dyadicLower u i) := by
    have heq : {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Icc (dyadicLower u i)
        (dyadicUpper u i)} = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' Icc (dyadicLower u) (dyadicUpper u) :=
      by ext x; exact forall_and
    rw [heq, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  have hop : volume {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Ioo (dyadicLower u i)
      (dyadicUpper u i)} = ∏ i : Fin 2, ENNReal.ofReal (dyadicUpper u i - dyadicLower u i) := by
    have heq : {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Ioo (dyadicLower u i)
        (dyadicUpper u i)} = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹'
          (univ.pi fun i ↦ Ioo (dyadicLower u i) (dyadicUpper u i)) := by ext x; simp
    rw [heq, hmp.measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]
  have hsand := le_antisymm (hcl ▸ measure_mono (isotropicDyadicTree_cellRegion_subset_Icc u))
    (hop ▸ measure_mono (Ioo_subset_isotropicDyadicTree_cellRegion u))
  rw [hsand, Fin.prod_univ_two,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr (dyadicLower_le_dyadicUpper u 0)),
    dyadicUpper_sub_dyadicLower_zero, dyadicUpper_sub_dyadicLower_one, ← pow_add]
  congr 2; omega

/-- Real-valued Lebesgue area `(1 / 2) ^ u.length` of `isotropicDyadicTree.cellRegion u`. -/
theorem volume_real_isotropicDyadicTree_cellRegion (u : List Bool) :
    volume.real (isotropicDyadicTree.cellRegion u) = (1 / 2 : ℝ) ^ u.length := by
  rw [Measure.real, volume_isotropicDyadicTree_cellRegion, ENNReal.toReal_ofReal (by positivity)]

/-- At even level `2 * k`, every cell of `isotropicDyadicTree` has area `2 ^ (-(2 * k : ℤ))`. -/
theorem volume_real_isotropicDyadicTree_cellRegion_even (k : ℕ) {u : List Bool}
    (hu : u ∈ levelNodes (2 * k)) :
    volume.real (isotropicDyadicTree.cellRegion u) = (2 : ℝ) ^ (-(2 * k : ℤ)) := by
  rw [volume_real_isotropicDyadicTree_cellRegion, mem_levelNodes.mp hu, one_div, inv_pow, zpow_neg]
  norm_cast

/-- The 2D isotropic dyadic partition tree is axis-aligned. -/
theorem isotropicDyadicTree_isAxisAligned : isotropicDyadicTree.IsAxisAligned := by
  rw [BinaryPartitionTree.isAxisAligned_iff]; exact fun u ↦ ⟨dyadicSplitCoord u, Or.inl rfl⟩

/-- The 2D isotropic dyadic partition tree is refining (`IsBounded root` and `meshSize k → 0`). -/
theorem isotropicDyadicTree_isRefining : isotropicDyadicTree.IsRefining := by
  rw [BinaryPartitionTree.isRefining_iff]
  refine ⟨isCompact_unitCube_two.isBounded, ?_⟩
  have hd_le : ∀ k : ℕ, isotropicDyadicTree.meshSize k ≤ 2 * (1 / 2 : ℝ) ^ (k / 2) := fun k ↦ by
    rw [BinaryPartitionTree.meshSize_def]
    refine Finset.sup'_le _ _ fun u hu ↦
      Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    have hlen : u.length = k := mem_levelNodes.mp hu
    have hbx := isotropicDyadicTree_cellRegion_subset_Icc u hx
    have hby := isotropicDyadicTree_cellRegion_subset_Icc u hy
    have hcoord : ∀ i : Fin 2, |x i - y i| ≤ (1 / 2 : ℝ) ^ (k / 2) := fun i ↦ by
      have habs : |x i - y i| ≤ dyadicUpper u i - dyadicLower u i := abs_sub_le_iff.mpr
        ⟨by linarith [(hbx i).2, (hby i).1], by linarith [(hby i).2, (hbx i).1]⟩
      rw [dyadicUpper_sub_dyadicLower_eq] at habs
      refine habs.trans (pow_le_pow_of_le_one (by positivity) (by norm_num) ?_)
      fin_cases i <;> dsimp [dyadicCoordSplits] <;> omega
    have hdecomp : x - y =
        (x 0 - y 0) • EuclideanSpace.single 0 1 + (x 1 - y 1) • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp
    rw [dist_eq_norm, hdecomp]; refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    linarith [hcoord 0, hcoord 1]
  have hd_nn : ∀ k : ℕ, 0 ≤ isotropicDyadicTree.meshSize k := fun k ↦ by
    rw [BinaryPartitionTree.meshSize_def]; obtain ⟨u, hu⟩ := levelNodes_nonempty k
    exact Metric.diam_nonneg.trans
      (Finset.le_sup' (fun v ↦ Metric.diam (isotropicDyadicTree.cellRegion v)) hu)
  have hdiv : Tendsto (fun k : ℕ ↦ k / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨2 * N, fun k hk ↦ by omega⟩
  have hpow0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  exact squeeze_zero hd_nn hd_le (by simpa using (hpow0.comp hdiv).const_mul 2)

private lemma cellRegion_cons_subset (T : BinaryPartitionTree 2) (b : Bool) (u : List Bool) :
    T.cellRegion (b :: u) ⊆ T.cellRegion u := by
  cases b <;> simp only [BinaryPartitionTree.cellRegion_false_cons,
    BinaryPartitionTree.cellRegion_true_cons] <;> exact inter_subset_left

private lemma disjoint_cellRegion_of_ne {T : BinaryPartitionTree 2} {u v : List Bool}
    (hlen : u.length = v.length) (hne : u ≠ v) : Disjoint (T.cellRegion u) (T.cellRegion v) := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons b₁ u' ih =>
    cases v with
    | nil => simp at hlen
    | cons b₂ v' =>
      by_cases huv : u' = v'
      · subst huv
        have hb : b₁ ≠ b₂ := fun h ↦ hne (congrArg (· :: u') h)
        have hlr : Disjoint (T.split u').leftHalfSpace (T.split u').rightHalfSpace :=
          disjoint_left.mpr fun _ h1 h2 ↦
            not_lt_of_ge ((T.split u').mem_leftHalfSpace.mp h1)
              ((T.split u').mem_rightHalfSpace.mp h2)
        rcases b₁ with _ | _ <;> rcases b₂ with _ | _
        · exact (hb rfl).elim
        · rw [T.cellRegion_false_cons, T.cellRegion_true_cons]
          exact hlr.mono inter_subset_right inter_subset_right
        · rw [T.cellRegion_true_cons, T.cellRegion_false_cons]
          exact hlr.symm.mono inter_subset_right inter_subset_right
        · exact (hb rfl).elim
      · exact (ih (Nat.succ.inj hlen) huv).mono (cellRegion_cons_subset T b₁ u')
          (cellRegion_cons_subset T b₂ v')

/-- Distinct nodes at the same depth of `isotropicDyadicTree` have distinct integer grid
coordinates. -/
theorem dyadicGridCoord_inj_of_length_eq {u v : List Bool}
    (hlen : u.length = v.length) (hcoord : dyadicGridCoord u = dyadicGridCoord v) : u = v := by
  by_contra hne
  have hcs : dyadicCoordSplits u = dyadicCoordSplits v := by
    ext i; simp [dyadicCoordSplits, hlen]
  have hlo : dyadicLower u = dyadicLower v := by ext i; simp [dyadicLower, hcoord, hcs]
  have hhi : dyadicUpper u = dyadicUpper v := by ext i; simp [dyadicUpper, hcoord, hcs]
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ (dyadicLower u i + dyadicUpper u i) / 2
  have hm_u : m ∈ isotropicDyadicTree.cellRegion u := Ioo_subset_isotropicDyadicTree_cellRegion u
    fun i ↦ by dsimp [m]; have := dyadicLower_lt_dyadicUpper u i; exact ⟨by linarith, by linarith⟩
  have hm_v : m ∈ isotropicDyadicTree.cellRegion v := Ioo_subset_isotropicDyadicTree_cellRegion v
    fun i ↦ by
      dsimp [m]; rw [← hlo, ← hhi]
      have := dyadicLower_lt_dyadicUpper u i; exact ⟨by linarith, by linarith⟩
  exact disjoint_left.mp (disjoint_cellRegion_of_ne hlen hne) hm_u hm_v

/-- At even depth `2 * m`, `dyadicLower u i` and `dyadicUpper u i` have denominator `2 ^ m`. -/
theorem dyadicGridCoord_even {m : ℕ} {u : List Bool} (hu : u ∈ levelNodes (2 * m))
    (i : Fin 2) :
    dyadicLower u i = (dyadicGridCoord u i : ℝ) / (2 : ℝ) ^ m ∧
      dyadicUpper u i = ((dyadicGridCoord u i : ℝ) + 1) / (2 : ℝ) ^ m := by
  have hlen : u.length = 2 * m := mem_levelNodes.mp hu
  have hcs : dyadicCoordSplits u i = m := by
    fin_cases i <;> [simp [dyadicCoordSplits, hlen]; simp [dyadicCoordSplits, hlen]]; omega
  simp [dyadicLower, dyadicUpper, hcs]

/-- Node address at even depth `2 * m` indexing the dyadic square `[i₀ / 2^m, (i₀ + 1) / 2^m] ×
[i₁ / 2^m, (i₁ + 1) / 2^m]`. -/
def evenGridNode : ℕ → ℕ → ℕ → List Bool
  | 0, _, _ => []
  | m + 1, i₀, i₁ =>
      decide (i₁ % 2 = 1) :: decide (i₀ % 2 = 1) :: evenGridNode m (i₀ / 2) (i₁ / 2)

@[simp] theorem length_evenGridNode (m i₀ i₁ : ℕ) :
    (evenGridNode m i₀ i₁).length = 2 * m := by
  induction m generalizing i₀ i₁ with
  | zero => rfl
  | succ m ih => simp [evenGridNode, ih]; omega

theorem evenGridNode_mem_levelNodes (m i₀ i₁ : ℕ) :
    evenGridNode m i₀ i₁ ∈ levelNodes (2 * m) :=
  mem_levelNodes.mpr (length_evenGridNode m i₀ i₁)

@[simp] theorem dyadicGridCoord_evenGridNode_zero (m : ℕ) {i₀ : ℕ} (hi₀ : i₀ < 2 ^ m) (i₁ : ℕ) :
    dyadicGridCoord (evenGridNode m i₀ i₁) 0 = i₀ := by
  induction m generalizing i₀ i₁ with
  | zero => have h0 : i₀ = 0 := by omega
            subst h0; rfl
  | succ m ih =>
    have hdiv : i₀ / 2 < 2 ^ m := by rw [pow_succ] at hi₀; omega
    have hsc0 : dyadicSplitCoord (evenGridNode m (i₀ / 2) (i₁ / 2)) = 0 := by
      ext; simp [dyadicSplitCoord]
    have hsc1 : dyadicSplitCoord
        (decide (i₀ % 2 = 1) :: evenGridNode m (i₀ / 2) (i₁ / 2)) = 1 := by
      ext; simp [dyadicSplitCoord]
    simp only [evenGridNode, dyadicGridCoord, hsc1, zero_ne_one, ↓reduceIte,
      hsc0, decide_eq_true_eq, ih hdiv (i₁ / 2)]
    split_ifs <;> omega

@[simp] theorem dyadicGridCoord_evenGridNode_one (m i₀ : ℕ) {i₁ : ℕ} (hi₁ : i₁ < 2 ^ m) :
    dyadicGridCoord (evenGridNode m i₀ i₁) 1 = i₁ := by
  induction m generalizing i₀ i₁ with
  | zero => have h0 : i₁ = 0 := by omega
            subst h0; rfl
  | succ m ih =>
    have hdiv : i₁ / 2 < 2 ^ m := by rw [pow_succ] at hi₁; omega
    have hsc0 : dyadicSplitCoord (evenGridNode m (i₀ / 2) (i₁ / 2)) = 0 := by
      ext; simp [dyadicSplitCoord]
    have hsc1 : dyadicSplitCoord
        (decide (i₀ % 2 = 1) :: evenGridNode m (i₀ / 2) (i₁ / 2)) = 1 := by
      ext; simp [dyadicSplitCoord]
    simp only [evenGridNode, dyadicGridCoord, hsc1, ↓reduceIte, hsc0,
      one_ne_zero, decide_eq_true_eq, ih (i₀ / 2) hdiv]
    split_ifs <;> omega

end Papers.arxiv_2105_06849
