module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ji Li, Chung-Wei Liang, Chun-Yen Shen, "A
   weak type estimate for regular fractional sparse operators", arXiv:2109.01977,
   https://arxiv.org/abs/2109.01977. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.FractionalMaximal.Basic
public import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Euclidean

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Bases

/-!
# Dyadic Grids, Regular Sparse Collections, and Fractional Sparse Operators

This module formalizes Euclidean dyadic grids, immediate dyadic children, sparse and `N`-regular
sparse cube families, fractional sparse operators, and their scale-truncation and antichain Hölder
estimates under standard Lean axioms on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `Papers.arxiv_2109_01977.IsEuclideanCube`, `Papers.arxiv_2109_01977.dyadicLevelSet`,
  `Papers.arxiv_2109_01977.IsDyadicGrid`, `Papers.arxiv_2109_01977.dyadicScale`:
  measurable axis-aligned cubes in `EuclideanSpace ℝ (Fin d)`, dyadic level slices, abstract dyadic
  grids, countability, nestedness trichotomy, and integer dyadic scale monotonicity.
* `Papers.arxiv_2109_01977.standardDyadicCube`, `Papers.arxiv_2109_01977.standardDyadicGrid`,
  `Papers.arxiv_2109_01977.isDyadicGrid_standardDyadicGrid`,
  `Papers.arxiv_2109_01977.isRegularSparse_standardDyadicGrid`:
  the canonical half-open dyadic grid on `EuclideanSpace ℝ (Fin d)`, instantiating `IsDyadicGrid d`
  and `IsRegularSparse (2 ^ d)`.
* `Papers.arxiv_2109_01977.dyadicChildren`, `Papers.arxiv_2109_01977.dyadicSubcubes`,
  `Papers.arxiv_2109_01977.properDyadicSubcubes`,
  `Papers.arxiv_2109_01977.IsSparseCollectionWith`,
  `Papers.arxiv_2109_01977.IsSparseCollection`, `Papers.arxiv_2109_01977.IsLiteralEq21Sparse`,
  `Papers.arxiv_2109_01977.IsRegularSparse`:
  maximal proper subcubes, localized dyadic subcube collections, `Λ₀`-sparse families, and
  `N`-regular sparse families, instantiated by the infinite `1`-regular `2 ^ (-d)`-sparse dyadic
  tower `Papers.arxiv_2109_01977.standardDyadicTower`.
* `Papers.arxiv_2109_01977.fractionalCubeAvg`, `Papers.arxiv_2109_01977.fractionalSparseOp`,
  `Papers.arxiv_2109_01977.cubeBallDomConst`,
  `Papers.arxiv_2109_01977.fractionalCubeAvg_le_fractionalMaximalFunction`:
  fractional cube averages `⟨f⟩_{α, Q}`, fractional sparse operators `𝒜^𝒮_{α, ν} f`, Borel
  measurability, 1-homogeneity, monotone convergence, `ℓ^1 ↪ ℓ^ν` subadditivity for `1 ≤ ν`, and
  pointwise cube-to-ball domination by `MeasureTheory.fractionalMaximalFunction`.
* `Papers.arxiv_2109_01977.scaleTruncatedSparse`,
  `Papers.arxiv_2109_01977.tsum_rpow_volume_div_le_of_isRegularSparse`:
  order-convex scale truncations preserving both sparsity and `N`-regularity, and the inductive
  antichain Hölder inequality bounding `∑' P : 𝒜, (|P| / |Q|) ^ (1 - α / d)` by
  `N ^ (α / d) * Λ₀ ^ (1 - α / d)` whenever the latter is at most `1`.

## Source correspondence

* Section 2, Definition 2.1 (Dyadic Grid, `main.tex` lines 168–176): `IsEuclideanCube`,
  `dyadicLevelSet`, `IsDyadicGrid`, `standardDyadicGrid`.
* Section 2, Notation 2.2 (`main.tex` lines 179–187): `dyadicChildren`, `dyadicSubcubes`,
  `properDyadicSubcubes`.
* Section 2, Definition 2.3 and Eq. (2.1) (`main.tex` lines 190–202): `fractionalCubeAvg`,
  `fractionalSparseOp`, `IsSparseCollectionWith`, `IsSparseCollection`, `IsLiteralEq21Sparse`.
* Section 2, Definition 2.4 (`main.tex` lines 206–211): `IsRegularSparse`.
* Section 3 (`main.tex` lines 231, 271–273, 288–293): `fractionalSparseOp_biUnion_le_tsum`,
  `fractionalCubeAvg_le_fractionalMaximalFunction`, `rpow_volume_div_mul_fractionalCubeAvg`,
  `tsum_rpow_volume_div_le_of_isRegularSparse`.

## Formalization notes

* In `arXiv:2109.01977v1`, Section 2, Definition 2.3, Eq. (2.1) (`main.tex` line 200), the sparsity
  condition is written with `1 / Λ₀` (`Λ₀ ∈ (0, 1)`) and over all `P ∈ ℙ(Q) ∩ 𝒮` (including `Q`
  itself when `Q ∈ 𝒮`). Under that literal inequality (`IsLiteralEq21Sparse`), every collection
  `𝒮 = 𝒟` is vacuously admissible (`isLiteralEq21Sparse_self`), whereas `standardDyadicGrid d` is
  not sparse for `1 ≤ d` (`not_isSparseCollection_standardDyadicGrid`). The standard Carleson-type
  proper-subcube formulation with factor `Λ₀ ∈ (0, 1)` is formalized as `IsSparseCollectionWith` /
  `IsSparseCollection`; see `README.md#formalization-notes` for details.
-/

public section

open Filter MeasureTheory Metric Module Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2109_01977

/-! ### 1. Euclidean Axis-Aligned Cubes and Dyadic Grids -/

/-- A measurable subset `Q ⊆ EuclideanSpace ℝ (Fin d)` is an axis-aligned *Euclidean cube* if there
exist a corner `c : Fin d → ℝ` and a positive side length `ℓ > 0` such that `Q` contains the open
box `∏ᵢ (cᵢ, cᵢ + ℓ)` and is contained in the closed box `∏ᵢ [cᵢ, cᵢ + ℓ]`. -/
def IsEuclideanCube (d : ℕ) (Q : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  MeasurableSet Q ∧ ∃ (c : Fin d → ℝ) (ℓ : ℝ), 0 < ℓ ∧
    (WithLp.ofLp ⁻¹' (Set.univ.pi fun i ↦ Set.Ioo (c i) (c i + ℓ))) ⊆ Q ∧
    Q ⊆ (WithLp.ofLp ⁻¹' (Set.univ.pi fun i ↦ Set.Icc (c i) (c i + ℓ)))

@[grind =]
theorem isEuclideanCube_iff {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))} :
    IsEuclideanCube d Q ↔ MeasurableSet Q ∧ ∃ (c : Fin d → ℝ) (ℓ : ℝ), 0 < ℓ ∧
      (WithLp.ofLp ⁻¹' (Set.univ.pi fun i ↦ Set.Ioo (c i) (c i + ℓ))) ⊆ Q ∧
      Q ⊆ (WithLp.ofLp ⁻¹' (Set.univ.pi fun i ↦ Set.Icc (c i) (c i + ℓ))) := Iff.rfl

/-- Every axis-aligned Euclidean cube is Borel measurable. -/
theorem IsEuclideanCube.measurableSet {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsEuclideanCube d Q) : MeasurableSet Q := hQ.1

/-- Every axis-aligned Euclidean cube has nonempty topological interior. -/
theorem IsEuclideanCube.nonempty_interior {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsEuclideanCube d Q) : (interior Q).Nonempty := by
  obtain ⟨_, c, ℓ, hℓ, h_open, _⟩ := hQ
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    WithLp.ofLp ⁻¹' (Set.univ.pi fun i ↦ Set.Ioo (c i) (c i + ℓ))
  have hU_open : IsOpen U :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage (PiLp.continuous_ofLp 2 _)
  have hxU : (WithLp.toLp 2 fun i ↦ c i + ℓ / 2) ∈ U := fun i _ ↦ by
    simp only [Set.mem_Ioo]
    constructor <;> linarith
  exact ⟨WithLp.toLp 2 fun i ↦ c i + ℓ / 2, interior_maximal h_open hU_open hxU⟩

/-- Every axis-aligned Euclidean cube is nonempty. -/
theorem IsEuclideanCube.nonempty {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsEuclideanCube d Q) : Q.Nonempty :=
  hQ.nonempty_interior.mono interior_subset

private lemma volume_preimage_ofLp_eq {d : ℕ} (S : Set (Fin d → ℝ)) :
    volume (WithLp.ofLp ⁻¹' S : Set (EuclideanSpace ℝ (Fin d))) = volume S := by
  have he : (volume : Measure (EuclideanSpace ℝ (Fin d))).map
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm = (1 : ℝ≥0∞) • volume := by
    rw [one_smul]
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).map_eq
  simpa using EuclideanSpace.measure_preimage_ofLp he S

/-- A set sandwiched between the open and closed axis-aligned boxes of corner `c` and positive side
length `ℓ` has Lebesgue measure `ℓ ^ d`. -/
theorem IsEuclideanCube.volume_eq {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    {c : Fin d → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h_open : (WithLp.ofLp ⁻¹' (Set.univ.pi fun i ↦ Set.Ioo (c i) (c i + ℓ))) ⊆ Q)
    (h_closed : Q ⊆ (WithLp.ofLp ⁻¹' (Set.univ.pi fun i ↦ Set.Icc (c i) (c i + ℓ)))) :
    volume Q = ENNReal.ofReal (ℓ ^ d) := by
  have hlo : ENNReal.ofReal (ℓ ^ d) ≤ volume Q := by
    refine le_trans ?_ (measure_mono h_open)
    rw [volume_preimage_ofLp_eq, Real.volume_pi_Ioo]
    simp [ENNReal.ofReal_pow hℓ.le]
  have hhi : volume Q ≤ ENNReal.ofReal (ℓ ^ d) := by
    refine (measure_mono h_closed).trans ?_
    rw [volume_preimage_ofLp_eq, Set.pi_univ_Icc, Real.volume_Icc_pi]
    simp [ENNReal.ofReal_pow hℓ.le]
  exact le_antisymm hhi hlo

/-- Every axis-aligned Euclidean cube has strictly positive Lebesgue volume. -/
theorem IsEuclideanCube.volume_pos {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsEuclideanCube d Q) : 0 < volume Q := by
  obtain ⟨_, c, ℓ, hℓ, h_open, h_closed⟩ := hQ
  rw [IsEuclideanCube.volume_eq hℓ h_open h_closed]
  exact ENNReal.ofReal_pos.mpr (pow_pos hℓ d)

/-- Every axis-aligned Euclidean cube has finite Lebesgue volume. -/
theorem IsEuclideanCube.volume_ne_top {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsEuclideanCube d Q) : volume Q ≠ ∞ := by
  obtain ⟨_, c, ℓ, hℓ, h_open, h_closed⟩ := hQ
  rw [IsEuclideanCube.volume_eq hℓ h_open h_closed]
  exact ENNReal.ofReal_ne_top

/-- An axis-aligned Euclidean cube `Q` of volume `(2 ^ k) ^ d` containing `x` lies inside the open
Euclidean ball `Metric.ball x ((Real.sqrt d + 1) * 2 ^ k)`. -/
theorem IsEuclideanCube.subset_ball_of_mem {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    {k : ℤ} {x : EuclideanSpace ℝ (Fin d)} (hQ : IsEuclideanCube d Q)
    (hvol : volume Q = ENNReal.ofReal (((2 : ℝ) ^ k) ^ d)) (hx : x ∈ Q) :
    Q ⊆ Metric.ball x ((Real.sqrt d + 1) * (2 : ℝ) ^ k) := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · intro z _
    rw [Subsingleton.elim z x, Metric.mem_ball, dist_self]
    positivity
  · obtain ⟨_, c, ℓ, hℓ, h_open, h_closed⟩ := hQ
    have hvol' := IsEuclideanCube.volume_eq hℓ h_open h_closed
    rw [hvol] at hvol'
    have hpow_eq : ℓ ^ d = ((2 : ℝ) ^ k) ^ d :=
      (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp hvol'.symm
    have hℓ_eq : ℓ = (2 : ℝ) ^ k := (pow_left_inj₀ hℓ.le h2k.le hd.ne').mp hpow_eq
    intro z hz
    rw [Metric.mem_ball]
    have hdist_pi : dist (WithLp.ofLp z) (WithLp.ofLp x) ≤ ℓ := by
      rw [dist_pi_le_iff hℓ.le]
      intro i
      have hzi := h_closed hz i (Set.mem_univ i)
      have hxi := h_closed hx i (Set.mem_univ i)
      rw [Set.mem_Icc] at hzi hxi
      rw [Real.dist_eq, abs_sub_le_iff]
      constructor <;> linarith
    calc dist z x
      _ ≤ Real.sqrt (Fintype.card (Fin d)) * dist (WithLp.ofLp z) (WithLp.ofLp x) :=
          PiLp.dist_le_sqrt_card_mul_dist_ofLp z x
      _ ≤ Real.sqrt d * ℓ := by
          rw [Fintype.card_fin]
          exact mul_le_mul_of_nonneg_left hdist_pi (Real.sqrt_nonneg _)
      _ = Real.sqrt d * (2 : ℝ) ^ k := by rw [hℓ_eq]
      _ < (Real.sqrt d + 1) * (2 : ℝ) ^ k := mul_lt_mul_of_pos_right (lt_add_one _) h2k

/-- The level-`k` slice `𝒟_k = {Q ∈ 𝒟 | volume Q = (2 ^ k) ^ d}` of a cube family `𝒟`. -/
noncomputable def dyadicLevelSet (d : ℕ) (𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))) (k : ℤ) :
    Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {Q ∈ 𝒟 | volume Q = ENNReal.ofReal (((2 : ℝ) ^ k) ^ d)}

@[simp, grind =]
theorem mem_dyadicLevelSet {d : ℕ} {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))} {k : ℤ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} :
    Q ∈ dyadicLevelSet d 𝒟 k ↔ Q ∈ 𝒟 ∧ volume Q = ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) := Iff.rfl

/-- A collection `𝒟` of subsets of `EuclideanSpace ℝ (Fin d)` is a *dyadic grid* if every `Q ∈ 𝒟`
is an axis-aligned Euclidean cube whose Lebesgue volume has the form `(2 ^ k) ^ d` (`k : ℤ`), any
two cubes in `𝒟` are either nested or disjoint (`Q ∩ P ∈ {Q, P, ∅}`), and each level slice `𝒟_k`
partitions `EuclideanSpace ℝ (Fin d)`. -/
def IsDyadicGrid (d : ℕ) (𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))) : Prop :=
  (∀ Q ∈ 𝒟, IsEuclideanCube d Q) ∧
    (∀ Q ∈ 𝒟, ∃ k : ℤ, volume Q = ENNReal.ofReal (((2 : ℝ) ^ k) ^ d)) ∧
    (∀ Q ∈ 𝒟, ∀ P ∈ 𝒟, Q ∩ P = Q ∨ Q ∩ P = P ∨ Q ∩ P = ∅) ∧
    (∀ k : ℤ, (dyadicLevelSet d 𝒟 k).PairwiseDisjoint id ∧
      (⋃ Q ∈ dyadicLevelSet d 𝒟 k, Q) = Set.univ)

@[grind =]
theorem isDyadicGrid_iff {d : ℕ} {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))} :
    IsDyadicGrid d 𝒟 ↔
      (∀ Q ∈ 𝒟, IsEuclideanCube d Q) ∧
      (∀ Q ∈ 𝒟, ∃ k : ℤ, volume Q = ENNReal.ofReal (((2 : ℝ) ^ k) ^ d)) ∧
      (∀ Q ∈ 𝒟, ∀ P ∈ 𝒟, Q ∩ P = Q ∨ Q ∩ P = P ∨ Q ∩ P = ∅) ∧
      (∀ k : ℤ, (dyadicLevelSet d 𝒟 k).PairwiseDisjoint id ∧
        (⋃ Q ∈ dyadicLevelSet d 𝒟 k, Q) = Set.univ) := Iff.rfl

theorem IsDyadicGrid.isEuclideanCube {d : ℕ} {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (h𝒟 : IsDyadicGrid d 𝒟) {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ 𝒟) :
    IsEuclideanCube d Q := h𝒟.1 Q hQ

theorem IsDyadicGrid.measurableSet {d : ℕ} {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (h𝒟 : IsDyadicGrid d 𝒟) {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ 𝒟) :
    MeasurableSet Q := (h𝒟.isEuclideanCube hQ).measurableSet

theorem IsDyadicGrid.nonempty {d : ℕ} {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (h𝒟 : IsDyadicGrid d 𝒟) {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ 𝒟) :
    Q.Nonempty := (h𝒟.isEuclideanCube hQ).nonempty

theorem IsDyadicGrid.volume_pos {d : ℕ} {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (h𝒟 : IsDyadicGrid d 𝒟) {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ 𝒟) :
    0 < volume Q := (h𝒟.isEuclideanCube hQ).volume_pos

theorem IsDyadicGrid.volume_ne_top {d : ℕ} {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (h𝒟 : IsDyadicGrid d 𝒟) {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ 𝒟) :
    volume Q ≠ ∞ := (h𝒟.isEuclideanCube hQ).volume_ne_top

theorem IsDyadicGrid.pairwiseDisjoint_dyadicLevelSet {d : ℕ}
    {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟) (k : ℤ) :
    (dyadicLevelSet d 𝒟 k).PairwiseDisjoint id := (h𝒟.2.2.2 k).1

theorem IsDyadicGrid.biUnion_dyadicLevelSet {d : ℕ}
    {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟) (k : ℤ) :
    (⋃ Q ∈ dyadicLevelSet d 𝒟 k, Q) = Set.univ := (h𝒟.2.2.2 k).2

/-- Every dyadic grid in `EuclideanSpace ℝ (Fin d)` is countable: each level slice `𝒟_k` consists
of pairwise disjoint sets with nonempty interiors in a separable space, and `𝒟 = ⋃ k : ℤ, 𝒟_k`. -/
theorem IsDyadicGrid.countable {d : ℕ} {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (h𝒟 : IsDyadicGrid d 𝒟) : 𝒟.Countable := by
  have hcov : 𝒟 ⊆ ⋃ k : ℤ, dyadicLevelSet d 𝒟 k := fun Q hQ ↦ by
    obtain ⟨k, hk⟩ := h𝒟.2.1 Q hQ
    exact Set.mem_iUnion.mpr ⟨k, hQ, hk⟩
  refine (Set.countable_iUnion fun k ↦ ?_).mono hcov
  exact (h𝒟.pairwiseDisjoint_dyadicLevelSet k).countable_of_nonempty_interior
    fun Q hQ ↦ (h𝒟.isEuclideanCube hQ.1).nonempty_interior

/-- Two cubes in a dyadic grid are either nested (`Q ⊆ P` or `P ⊆ Q`) or disjoint. -/
theorem IsDyadicGrid.subset_or_subset_or_disjoint {d : ℕ}
    {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟)
    {Q P : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ 𝒟) (hP : P ∈ 𝒟) :
    Q ⊆ P ∨ P ⊆ Q ∨ Disjoint Q P := by
  rcases h𝒟.2.2.1 Q hQ P hP with hQP | hPQ | hemp
  · exact .inl (Set.inter_eq_left.mp hQP)
  · exact .inr (.inl (Set.inter_eq_right.mp hPQ))
  · exact .inr (.inr (Set.disjoint_iff_inter_eq_empty.mpr hemp))

/-- The integer *dyadic scale* of a cube `Q ⊆ EuclideanSpace ℝ (Fin d)`: an integer `k` satisfying
`volume Q = ENNReal.ofReal (((2 : ℝ) ^ k) ^ d)` when one exists, and `0` otherwise. -/
noncomputable def dyadicScale (d : ℕ) (Q : Set (EuclideanSpace ℝ (Fin d))) : ℤ :=
  @dite ℤ (∃ k : ℤ, volume Q = ENNReal.ofReal (((2 : ℝ) ^ k) ^ d))
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Every cube `Q` in a dyadic grid `𝒟` has volume `(2 ^ dyadicScale d Q) ^ d`. -/
theorem IsDyadicGrid.volume_eq_dyadicScale {d : ℕ} {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (h𝒟 : IsDyadicGrid d 𝒟) {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ 𝒟) :
    volume Q = ENNReal.ofReal (((2 : ℝ) ^ dyadicScale d Q) ^ d) := by
  have hex : ∃ k : ℤ, volume Q = ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) := h𝒟.2.1 Q hQ
  have hscale : dyadicScale d Q = Classical.choose hex := by
    simp only [dyadicScale, hex, ↓reduceDIte]
  rw [hscale]
  exact Classical.choose_spec hex

/-- In positive dimension `1 ≤ d`, the dyadic scale of `Q ∈ 𝒟` is uniquely characterized by
`volume Q = ENNReal.ofReal (((2 : ℝ) ^ k) ^ d)`. -/
theorem IsDyadicGrid.dyadicScale_eq_iff {d : ℕ} {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hd : 1 ≤ d) (h𝒟 : IsDyadicGrid d 𝒟) {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ 𝒟)
    {k : ℤ} :
    dyadicScale d Q = k ↔ volume Q = ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) := by
  refine ⟨fun hk ↦ hk ▸ h𝒟.volume_eq_dyadicScale hQ, fun hvol ↦ ?_⟩
  have h1 := h𝒟.volume_eq_dyadicScale hQ
  rw [hvol] at h1
  have hpow : (((2 : ℝ) ^ k) ^ d) = (((2 : ℝ) ^ dyadicScale d Q) ^ d) :=
    (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp h1
  have hzpow : (2 : ℝ) ^ k = (2 : ℝ) ^ dyadicScale d Q :=
    (pow_left_inj₀ (by positivity) (by positivity) (Nat.one_le_iff_ne_zero.mp hd)).mp hpow
  exact ((zpow_right_inj₀ zero_lt_two one_lt_two.ne').mp hzpow).symm

/-- Proper inclusion in a dyadic grid strictly increases `dyadicScale`: if `P, Q ∈ 𝒟` and `P ⊂ Q`,
then `dyadicScale d P < dyadicScale d Q`. -/
theorem IsDyadicGrid.dyadicScale_strictMono {d : ℕ} {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (h𝒟 : IsDyadicGrid d 𝒟) {P Q : Set (EuclideanSpace ℝ (Fin d))} (hP : P ∈ 𝒟) (hQ : Q ∈ 𝒟)
    (hPQ : P ⊂ Q) : dyadicScale d P < dyadicScale d Q := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨x, hxP⟩ := h𝒟.nonempty hP
    obtain ⟨y, _, hyP⟩ := Set.exists_of_ssubset hPQ
    exact False.elim (hyP (Subsingleton.elim y x ▸ hxP))
  · have hle_vol : volume P ≤ volume Q := measure_mono hPQ.subset
    rw [h𝒟.volume_eq_dyadicScale hP, h𝒟.volume_eq_dyadicScale hQ] at hle_vol
    have hle_pow : (((2 : ℝ) ^ dyadicScale d P) ^ d) ≤ (((2 : ℝ) ^ dyadicScale d Q) ^ d) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_vol
    have hle_zpow : (2 : ℝ) ^ dyadicScale d P ≤ (2 : ℝ) ^ dyadicScale d Q :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) hd.ne').mp hle_pow
    have hle : dyadicScale d P ≤ dyadicScale d Q :=
      (zpow_le_zpow_iff_right₀ one_lt_two).mp hle_zpow
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    let k := dyadicScale d P
    have hPk : P ∈ dyadicLevelSet d 𝒟 k := ⟨hP, h𝒟.volume_eq_dyadicScale hP⟩
    have hQk : Q ∈ dyadicLevelSet d 𝒟 k := ⟨hQ, by rw [h𝒟.volume_eq_dyadicScale hQ, ← heq]⟩
    have hdisj : Disjoint P Q := h𝒟.pairwiseDisjoint_dyadicLevelSet k hPk hQk hPQ.ne
    exact (h𝒟.nonempty hP).ne_empty (hdisj.eq_bot_of_le hPQ.subset)

/-! ### 2. Canonical Euclidean Dyadic Grid -/

/-- The standard half-open dyadic cube `∏ᵢ [mᵢ 2 ^ k, (mᵢ + 1) 2 ^ k)` pulled back to
`EuclideanSpace ℝ (Fin d)`. -/
def standardDyadicCube (d : ℕ) (k : ℤ) (m : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' (TauCeti.dyadicCube k m)

@[simp, grind =]
theorem mem_standardDyadicCube {d : ℕ} {k : ℤ} {m : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ standardDyadicCube d k m ↔ WithLp.ofLp x ∈ TauCeti.dyadicCube k m := Iff.rfl

theorem disjoint_standardDyadicCube {d : ℕ} {k : ℤ} {m₁ m₂ : Fin d → ℤ} (hne : m₁ ≠ m₂) :
    Disjoint (standardDyadicCube d k m₁) (standardDyadicCube d k m₂) :=
  (TauCeti.disjoint_dyadicCube.mpr hne).preimage WithLp.ofLp

/-- Every `standardDyadicCube d k m` is an axis-aligned Euclidean cube of side length `2 ^ k`. -/
theorem isEuclideanCube_standardDyadicCube (d : ℕ) (k : ℤ) (m : Fin d → ℤ) :
    IsEuclideanCube d (standardDyadicCube d k m) := by
  refine ⟨(TauCeti.measurableSet_dyadicCube k m).preimage (PiLp.continuous_ofLp 2 _).measurable,
    fun i ↦ (m i : ℝ) * (2 : ℝ) ^ k, (2 : ℝ) ^ k, zpow_pos two_pos k, ?_, ?_⟩
  · refine Set.preimage_mono ?_
    rw [TauCeti.dyadicCube_eq_pi]
    refine Set.pi_mono fun i _ ↦ ?_
    rw [add_one_mul]
    exact Set.Ioo_subset_Ico_self
  · refine Set.preimage_mono ?_
    rw [TauCeti.dyadicCube_eq_pi]
    refine Set.pi_mono fun i _ ↦ ?_
    rw [add_one_mul]
    exact Set.Ico_subset_Icc_self

/-- The Lebesgue volume of `standardDyadicCube d k m` is `(2 ^ k) ^ d`. -/
@[simp, grind =]
theorem volume_standardDyadicCube (d : ℕ) (k : ℤ) (m : Fin d → ℤ) :
    volume (standardDyadicCube d k m) = ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) := by
  rw [standardDyadicCube, volume_preimage_ofLp_eq, TauCeti.volume_dyadicCube, Fintype.card_fin]

/-- The standard dyadic grid `{standardDyadicCube d k m | k : ℤ, m : Fin d → ℤ}` on
`EuclideanSpace ℝ (Fin d)`. -/
def standardDyadicGrid (d : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {Q | ∃ (k : ℤ) (m : Fin d → ℤ), Q = standardDyadicCube d k m}

@[simp, grind =]
theorem mem_standardDyadicGrid {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))} :
    Q ∈ standardDyadicGrid d ↔ ∃ (k : ℤ) (m : Fin d → ℤ), Q = standardDyadicCube d k m := Iff.rfl

theorem standardDyadicCube_mem_standardDyadicGrid (d : ℕ) (k : ℤ) (m : Fin d → ℤ) :
    standardDyadicCube d k m ∈ standardDyadicGrid d := ⟨k, m, rfl⟩

/-- The canonical grid `standardDyadicGrid d` satisfies `IsDyadicGrid d`. -/
theorem isDyadicGrid_standardDyadicGrid (d : ℕ) : IsDyadicGrid d (standardDyadicGrid d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro Q ⟨k, m, rfl⟩
    exact isEuclideanCube_standardDyadicCube d k m
  · rintro Q ⟨k, m, rfl⟩
    exact ⟨k, volume_standardDyadicCube d k m⟩
  · rintro Q ⟨k₁, m₁, rfl⟩ P ⟨k₂, m₂, rfl⟩
    rcases le_total k₁ k₂ with hle | hle
    · rcases TauCeti.dyadicCube_subset_or_disjoint hle m₁ m₂ with hsub | hdisj
      · exact .inl (Set.inter_eq_self_of_subset_left (Set.preimage_mono hsub))
      · exact .inr (.inr (Set.disjoint_iff_inter_eq_empty.mp (hdisj.preimage WithLp.ofLp)))
    · rcases TauCeti.dyadicCube_subset_or_disjoint hle m₂ m₁ with hsub | hdisj
      · exact .inr (.inl (Set.inter_eq_self_of_subset_right (Set.preimage_mono hsub)))
      · exact .inr (.inr (Set.disjoint_iff_inter_eq_empty.mp (hdisj.symm.preimage WithLp.ofLp)))
  · intro k
    refine ⟨?_, ?_⟩
    · rintro Q₁ ⟨⟨j₁, m₁, rfl⟩, hvol₁⟩ Q₂ ⟨⟨j₂, m₂, rfl⟩, hvol₂⟩ hne
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exfalso
        apply hne
        ext x
        simp only [mem_standardDyadicCube, TauCeti.mem_dyadicCube,
          Subsingleton.elim (TauCeti.dyadicIndex j₁ (WithLp.ofLp x)) m₁,
          Subsingleton.elim (TauCeti.dyadicIndex j₂ (WithLp.ofLp x)) m₂]
      · rw [volume_standardDyadicCube] at hvol₁ hvol₂
        have hj₁ : j₁ = k := by
          have hp := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp hvol₁
          have hz := (pow_left_inj₀ (by positivity) (by positivity) hd.ne').mp hp
          exact (zpow_right_inj₀ zero_lt_two one_lt_two.ne').mp hz
        have hj₂ : j₂ = k := by
          have hp := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp hvol₂
          have hz := (pow_left_inj₀ (by positivity) (by positivity) hd.ne').mp hp
          exact (zpow_right_inj₀ zero_lt_two one_lt_two.ne').mp hz
        subst hj₁ hj₂
        have hm : m₁ ≠ m₂ := fun hm_eq ↦ hne (hm_eq ▸ rfl)
        exact (TauCeti.disjoint_dyadicCube.mpr hm).preimage WithLp.ofLp
    · refine Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion₂.mpr ?_
      refine ⟨standardDyadicCube d k (TauCeti.dyadicIndex k (WithLp.ofLp x)), ?_, ?_⟩
      · exact ⟨standardDyadicCube_mem_standardDyadicGrid d k _, volume_standardDyadicCube d k _⟩
      · exact TauCeti.mem_dyadicCube_dyadicIndex k (WithLp.ofLp x)

@[simp, grind =]
theorem dyadicScale_standardDyadicCube {d : ℕ} (hd : 1 ≤ d) (k : ℤ) (m : Fin d → ℤ) :
    dyadicScale d (standardDyadicCube d k m) = k :=
  ((isDyadicGrid_standardDyadicGrid d).dyadicScale_eq_iff hd
    (standardDyadicCube_mem_standardDyadicGrid d k m)).mpr (volume_standardDyadicCube d k m)

/-! ### 3. Dyadic Children, Subcubes, and Sparse / `N`-Regular Sparse Collections -/

/-- The *immediate dyadic children* `\mathrm{Ch}_{\mathcal{S}}(Q)` of a cube `Q` inside a family
`𝒮`: the inclusion-maximal proper subcubes of `Q` belonging to `𝒮`. -/
def dyadicChildren {α : Type*} (𝒮 : Set (Set α)) (Q : Set α) : Set (Set α) :=
  {P ∈ 𝒮 | P ⊂ Q ∧ ∀ R ∈ 𝒮, P ⊆ R → R ⊂ Q → P = R}

@[simp, grind =]
theorem mem_dyadicChildren {α : Type*} {𝒮 : Set (Set α)} {Q P : Set α} :
    P ∈ dyadicChildren 𝒮 Q ↔ P ∈ 𝒮 ∧ P ⊂ Q ∧ ∀ R ∈ 𝒮, P ⊆ R → R ⊂ Q → P = R := Iff.rfl

theorem dyadicChildren_subset {α : Type*} {𝒮 : Set (Set α)} {Q : Set α} :
    dyadicChildren 𝒮 Q ⊆ 𝒮 := fun _ h ↦ h.1

/-- The localized subcube collection `\mathbb{P}(Q) = {P ∈ ℬ | P ⊆ Q}`. -/
def dyadicSubcubes {α : Type*} (ℬ : Set (Set α)) (Q : Set α) : Set (Set α) :=
  {P ∈ ℬ | P ⊆ Q}

@[simp, grind =]
theorem mem_dyadicSubcubes {α : Type*} {ℬ : Set (Set α)} {Q P : Set α} :
    P ∈ dyadicSubcubes ℬ Q ↔ P ∈ ℬ ∧ P ⊆ Q := Iff.rfl

/-- The localized proper subcube collection `{P ∈ ℬ | P ⊂ Q}`. -/
def properDyadicSubcubes {α : Type*} (ℬ : Set (Set α)) (Q : Set α) : Set (Set α) :=
  {P ∈ ℬ | P ⊂ Q}

@[simp, grind =]
theorem mem_properDyadicSubcubes {α : Type*} {ℬ : Set (Set α)} {Q P : Set α} :
    P ∈ properDyadicSubcubes ℬ Q ↔ P ∈ ℬ ∧ P ⊂ Q := Iff.rfl

theorem dyadicChildren_subset_properDyadicSubcubes {α : Type*} (𝒮 : Set (Set α)) (Q : Set α) :
    dyadicChildren 𝒮 Q ⊆ properDyadicSubcubes 𝒮 Q := fun _ h ↦ ⟨h.1, h.2.1⟩

@[simp]
theorem properDyadicSubcubes_inter_eq {α : Type*} {𝒟 𝒮 : Set (Set α)} (h𝒮 : 𝒮 ⊆ 𝒟)
    (Q : Set α) : properDyadicSubcubes 𝒟 Q ∩ 𝒮 = properDyadicSubcubes 𝒮 Q := by
  ext P
  simp only [Set.mem_inter_iff, mem_properDyadicSubcubes]
  exact ⟨fun ⟨⟨_, hPQ⟩, hP𝒮⟩ ↦ ⟨hP𝒮, hPQ⟩, fun ⟨hP𝒮, hPQ⟩ ↦ ⟨⟨h𝒮 hP𝒮, hPQ⟩, hP𝒮⟩⟩

/-- For any subfamily `𝒮 ⊆ 𝒟` of a dyadic grid, the immediate children `dyadicChildren 𝒮 Q` of any
set `Q` are pairwise disjoint. -/
theorem pairwiseDisjoint_dyadicChildren {d : ℕ} {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (h𝒟 : IsDyadicGrid d 𝒟) (h𝒮 : 𝒮 ⊆ 𝒟) (Q : Set (EuclideanSpace ℝ (Fin d))) :
    (dyadicChildren 𝒮 Q).PairwiseDisjoint id := by
  rintro P₁ ⟨hP₁𝒮, hP₁Q, hmax₁⟩ P₂ ⟨hP₂𝒮, hP₂Q, hmax₂⟩ hne
  rcases h𝒟.subset_or_subset_or_disjoint (h𝒮 hP₁𝒮) (h𝒮 hP₂𝒮) with hsub | hsub | hdisj
  · exact absurd (hmax₁ P₂ hP₂𝒮 hsub hP₂Q) hne
  · exact absurd (hmax₂ P₁ hP₁𝒮 hsub hP₁Q).symm hne
  · exact hdisj

/-- Every proper subcube `P ∈ 𝒮` of `Q ∈ 𝒟` is contained in an immediate child
`P' ∈ dyadicChildren 𝒮 Q`. -/
theorem exists_mem_dyadicChildren_of_ssubset {d : ℕ}
    {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟) (h𝒮 : 𝒮 ⊆ 𝒟)
    {Q P : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ 𝒟) (hP : P ∈ 𝒮) (hPQ : P ⊂ Q) :
    ∃ P' ∈ dyadicChildren 𝒮 Q, P ⊆ P' := by
  have hbdd : ∃ B : ℤ, ∀ j : ℤ, (∃ R ∈ 𝒮, dyadicScale d R = j ∧ P ⊆ R ∧ R ⊂ Q) → j ≤ B := by
    refine ⟨dyadicScale d Q - 1, ?_⟩
    rintro _ ⟨R, hR𝒮, rfl, -, hRQ⟩
    have hlt := h𝒟.dyadicScale_strictMono (h𝒮 hR𝒮) hQ hRQ
    omega
  obtain ⟨j₀, ⟨P', hP'𝒮, rfl, hPP', hP'Q⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun j : ℤ ↦ ∃ R ∈ 𝒮, dyadicScale d R = j ∧ P ⊆ R ∧ R ⊂ Q)
    hbdd ⟨dyadicScale d P, P, hP, rfl, Subset.rfl, hPQ⟩
  refine ⟨P', ⟨hP'𝒮, hP'Q, fun R hR𝒮 hP'R hRQ ↦ ?_⟩, hPP'⟩
  by_contra hne
  have hlt := h𝒟.dyadicScale_strictMono (h𝒮 hP'𝒮) (h𝒮 hR𝒮) (ssubset_of_subset_of_ne hP'R hne)
  have hle := hmax (dyadicScale d R) ⟨R, hR𝒮, rfl, hPP'.trans hP'R, hRQ⟩
  omega

/-- For `Q ∈ 𝒟` and `𝒮 ⊆ 𝒟`, the union of immediate children `dyadicChildren 𝒮 Q` equals the union
of all proper subcubes `properDyadicSubcubes 𝒮 Q`. -/
theorem biUnion_dyadicChildren_eq {d : ℕ} {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (h𝒟 : IsDyadicGrid d 𝒟) (h𝒮 : 𝒮 ⊆ 𝒟) {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ 𝒟) :
    (⋃ P ∈ dyadicChildren 𝒮 Q, P) = ⋃ P ∈ properDyadicSubcubes 𝒮 Q, P := by
  refine le_antisymm (Set.iUnion₂_mono' fun P hP ↦
    ⟨P, dyadicChildren_subset_properDyadicSubcubes 𝒮 Q hP, Subset.rfl⟩) ?_
  refine Set.iUnion₂_subset fun P ⟨hP𝒮, hPQ⟩ ↦ ?_
  obtain ⟨P', hP'Ch, hPP'⟩ := exists_mem_dyadicChildren_of_ssubset h𝒟 h𝒮 hQ hP𝒮 hPQ
  exact hPP'.trans (Set.subset_biUnion_of_mem (u := id) hP'Ch)

/-- The Lebesgue volume of the union of immediate children equals the sum of their volumes. -/
theorem volume_biUnion_dyadicChildren {d : ℕ} {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (h𝒟 : IsDyadicGrid d 𝒟) (h𝒮 : 𝒮 ⊆ 𝒟) (Q : Set (EuclideanSpace ℝ (Fin d))) :
    volume (⋃ P ∈ dyadicChildren 𝒮 Q, P) =
      ∑' P : dyadicChildren 𝒮 Q, volume (P : Set (EuclideanSpace ℝ (Fin d))) := by
  have hcnt : (dyadicChildren 𝒮 Q).Countable :=
    h𝒟.countable.mono (dyadicChildren_subset.trans h𝒮)
  exact measure_biUnion hcnt (pairwiseDisjoint_dyadicChildren h𝒟 h𝒮 Q)
    fun P hP ↦ h𝒟.measurableSet (h𝒮 hP.1)

/-- A collection `𝒮 ⊆ 𝒟` is `Λ₀`-*sparse* (`0 < Λ₀ < 1`) if for every `Q ∈ 𝒮`, the union of proper
dyadic subcubes of `Q` belonging to `𝒮` has Lebesgue volume at most `Λ₀ * volume Q`. -/
def IsSparseCollectionWith (d : ℕ) (𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))) (Λ₀ : ℝ) :
    Prop :=
  𝒮 ⊆ 𝒟 ∧ Λ₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ Q ∈ 𝒮, volume (⋃ P ∈ properDyadicSubcubes 𝒟 Q ∩ 𝒮, P) ≤ ENNReal.ofReal Λ₀ * volume Q

@[grind =]
theorem isSparseCollectionWith_iff {d : ℕ} {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {Λ₀ : ℝ} :
    IsSparseCollectionWith d 𝒟 𝒮 Λ₀ ↔ 𝒮 ⊆ 𝒟 ∧ Λ₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ Q ∈ 𝒮, volume (⋃ P ∈ properDyadicSubcubes 𝒟 Q ∩ 𝒮, P) ≤
        ENNReal.ofReal Λ₀ * volume Q := Iff.rfl

theorem IsSparseCollectionWith.subset {d : ℕ} {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {Λ₀ : ℝ} (h : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) : 𝒮 ⊆ 𝒟 := h.1

theorem IsSparseCollectionWith.mem_Ioo {d : ℕ} {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {Λ₀ : ℝ} (h : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) : Λ₀ ∈ Set.Ioo (0 : ℝ) 1 := h.2.1

theorem IsSparseCollectionWith.pos {d : ℕ} {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {Λ₀ : ℝ} (h : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) : 0 < Λ₀ := h.2.1.1

theorem IsSparseCollectionWith.lt_one {d : ℕ} {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {Λ₀ : ℝ} (h : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) : Λ₀ < 1 := h.2.1.2

theorem IsSparseCollectionWith.volume_biUnion_properDyadicSubcubes_le {d : ℕ}
    {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))} {Λ₀ : ℝ}
    (h : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ 𝒮) :
    volume (⋃ P ∈ properDyadicSubcubes 𝒮 Q, P) ≤ ENNReal.ofReal Λ₀ * volume Q := by
  rw [← properDyadicSubcubes_inter_eq h.subset]
  exact h.2.2 Q hQ

theorem IsSparseCollectionWith.volume_biUnion_dyadicChildren_le {d : ℕ}
    {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))} {Λ₀ : ℝ} (h𝒟 : IsDyadicGrid d 𝒟)
    (h : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ 𝒮) :
    volume (⋃ P ∈ dyadicChildren 𝒮 Q, P) ≤ ENNReal.ofReal Λ₀ * volume Q := by
  rw [biUnion_dyadicChildren_eq h𝒟 h.subset (h.subset hQ)]
  exact h.volume_biUnion_properDyadicSubcubes_le hQ

theorem IsSparseCollectionWith.tsum_volume_dyadicChildren_le {d : ℕ}
    {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))} {Λ₀ : ℝ} (h𝒟 : IsDyadicGrid d 𝒟)
    (h : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ 𝒮) :
    (∑' P : dyadicChildren 𝒮 Q, volume (P : Set (EuclideanSpace ℝ (Fin d)))) ≤
      ENNReal.ofReal Λ₀ * volume Q := by
  rw [← volume_biUnion_dyadicChildren h𝒟 h.subset]
  exact h.volume_biUnion_dyadicChildren_le h𝒟 hQ

/-- Any subfamily `𝒯 ⊆ 𝒮` of a `Λ₀`-sparse collection is again `Λ₀`-sparse. -/
theorem IsSparseCollectionWith.mono {d : ℕ} {𝒟 𝒮 𝒯 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {Λ₀ : ℝ} (h : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) (h𝒯 : 𝒯 ⊆ 𝒮) :
    IsSparseCollectionWith d 𝒟 𝒯 Λ₀ := by
  refine ⟨h𝒯.trans h.subset, h.mem_Ioo, fun Q hQ ↦ ?_⟩
  refine (measure_mono ?_).trans (h.2.2 Q (h𝒯 hQ))
  exact Set.iUnion₂_mono' fun P ⟨hP₁, hP₂⟩ ↦ ⟨P, ⟨hP₁, h𝒯 hP₂⟩, Subset.rfl⟩

/-- Enlarging the sparsity parameter within `(0, 1)` preserves `IsSparseCollectionWith`. -/
theorem IsSparseCollectionWith.mono_const {d : ℕ}
    {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))} {Λ₀ Λ₁ : ℝ}
    (h : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) (hle : Λ₀ ≤ Λ₁) (hlt : Λ₁ < 1) :
    IsSparseCollectionWith d 𝒟 𝒮 Λ₁ :=
  ⟨h.subset, ⟨h.pos.trans_le hle, hlt⟩, fun Q hQ ↦
    (h.2.2 Q hQ).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) (volume Q))⟩

/-- A collection `𝒮 ⊆ 𝒟` is *sparse* if it is `Λ₀`-sparse for some `Λ₀ ∈ (0, 1)`. -/
def IsSparseCollection (d : ℕ) (𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∃ Λ₀ : ℝ, IsSparseCollectionWith d 𝒟 𝒮 Λ₀

@[simp, grind =]
theorem isSparseCollection_iff {d : ℕ} {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))} :
    IsSparseCollection d 𝒟 𝒮 ↔ ∃ Λ₀ : ℝ, IsSparseCollectionWith d 𝒟 𝒮 Λ₀ := Iff.rfl

/-- The literal proper-or-improper subcube inequality with reciprocal factor `1 / Λ₀`
(`0 < Λ₀ < 1`), `volume (⋃ P ∈ dyadicSubcubes 𝒟 Q ∩ 𝒮, P) ≤ ENNReal.ofReal (1 / Λ₀) * volume Q`. -/
def IsLiteralEq21Sparse (d : ℕ) (𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))) : Prop :=
  𝒮 ⊆ 𝒟 ∧ ∃ Λ₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ Q ∈ 𝒮, volume (⋃ P ∈ dyadicSubcubes 𝒟 Q ∩ 𝒮, P) ≤ ENNReal.ofReal (1 / Λ₀) * volume Q

/-- Every cube collection `𝒟` trivially satisfies `IsLiteralEq21Sparse d 𝒟 𝒟` (e.g. with
`Λ₀ = 1 / 2`), since `⋃ P ∈ dyadicSubcubes 𝒟 Q ∩ 𝒟, P ⊆ Q` and `1 ≤ 2 = 1 / (1 / 2)`. -/
theorem isLiteralEq21Sparse_self (d : ℕ) (𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    IsLiteralEq21Sparse d 𝒟 𝒟 := by
  refine ⟨Subset.rfl, 1 / 2, by norm_num, fun Q _ ↦ ?_⟩
  have hsub : (⋃ P ∈ dyadicSubcubes 𝒟 Q ∩ 𝒟, P) ⊆ Q := Set.iUnion₂_subset fun P hP ↦ hP.1.2
  calc volume (⋃ P ∈ dyadicSubcubes 𝒟 Q ∩ 𝒟, P)
    _ ≤ volume Q := measure_mono hsub
    _ = 1 * volume Q := (one_mul _).symm
    _ ≤ ENNReal.ofReal (1 / (1 / 2 : ℝ)) * volume Q :=
        mul_le_mul_left (ENNReal.one_le_ofReal.mpr (by norm_num)) (volume Q)

/-- In positive dimension `1 ≤ d`, the full standard dyadic grid `standardDyadicGrid d` is *not*
sparse (`¬ IsSparseCollection d (standardDyadicGrid d) (standardDyadicGrid d)`), because the proper
dyadic subcubes of any cube `Q` already cover `Q`. -/
theorem not_isSparseCollection_standardDyadicGrid {d : ℕ} (hd : 1 ≤ d) :
    ¬ IsSparseCollection d (standardDyadicGrid d) (standardDyadicGrid d) := by
  rintro ⟨Λ₀, hsp⟩
  let Q := standardDyadicCube d 1 0
  have hQ : Q ∈ standardDyadicGrid d := standardDyadicCube_mem_standardDyadicGrid d 1 0
  have hcov : Q ⊆ ⋃ P ∈ properDyadicSubcubes (standardDyadicGrid d) Q, P := fun x hx ↦ by
    let P := standardDyadicCube d 0 (TauCeti.dyadicIndex 0 (WithLp.ofLp x))
    have hP_grid : P ∈ standardDyadicGrid d := standardDyadicCube_mem_standardDyadicGrid d 0 _
    have hxP : x ∈ P := TauCeti.mem_dyadicCube_dyadicIndex 0 (WithLp.ofLp x)
    have hPQ_sub : P ⊆ Q := by
      intro y hy
      rw [mem_standardDyadicCube, TauCeti.mem_dyadicCube]
      have hxQ : TauCeti.dyadicIndex 1 (WithLp.ofLp x) = 0 :=
        TauCeti.mem_dyadicCube.mp (mem_standardDyadicCube.mp hx)
      rw [← hxQ, ← TauCeti.mem_dyadicCube]
      exact TauCeti.dyadicCube_subset_dyadicCube (by omega : (0 : ℤ) ≤ 1)
        (mem_standardDyadicCube.mp hxP) (mem_standardDyadicCube.mp hy)
    have hPQ_ne : P ≠ Q := by
      intro heq
      have hscale := congrArg (dyadicScale d) heq
      simp only [P, Q, dyadicScale_standardDyadicCube hd] at hscale
      omega
    exact Set.mem_iUnion₂.mpr ⟨P, ⟨hP_grid, ssubset_of_subset_of_ne hPQ_sub hPQ_ne⟩, hxP⟩
  have hvol_le : volume Q ≤ ENNReal.ofReal Λ₀ * volume Q :=
    (measure_mono hcov).trans (hsp.volume_biUnion_properDyadicSubcubes_le hQ)
  have hQ0 : volume Q ≠ 0 := ((isDyadicGrid_standardDyadicGrid d).volume_pos hQ).ne'
  have hQt : volume Q ≠ ∞ := (isDyadicGrid_standardDyadicGrid d).volume_ne_top hQ
  have hone_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Λ₀ := by
    have hmul := mul_le_mul_left hvol_le (volume Q)⁻¹
    rwa [ENNReal.mul_inv_cancel hQ0 hQt, mul_assoc, ENNReal.mul_inv_cancel hQ0 hQt, mul_one]
      at hmul
  exact (ENNReal.ofReal_lt_one.mpr hsp.lt_one).not_ge hone_le

/-- A cube collection `𝒮` is `N`-*regular* if every `Q ∈ 𝒮` has at most `N` immediate children in
`𝒮`. -/
def IsRegularSparse {α : Type*} (N : ℕ) (𝒮 : Set (Set α)) : Prop :=
  ∀ Q ∈ 𝒮, (dyadicChildren 𝒮 Q).encard ≤ (N : ℕ∞)

theorem isRegularSparse_iff {α : Type*} {N : ℕ} {𝒮 : Set (Set α)} :
    IsRegularSparse N 𝒮 ↔ ∀ Q ∈ 𝒮, (dyadicChildren 𝒮 Q).encard ≤ (N : ℕ∞) := Iff.rfl

theorem IsRegularSparse.encard_dyadicChildren_le {α : Type*} {N : ℕ} {𝒮 : Set (Set α)}
    (h : IsRegularSparse N 𝒮) {Q : Set α} (hQ : Q ∈ 𝒮) :
    (dyadicChildren 𝒮 Q).encard ≤ (N : ℕ∞) := h Q hQ

theorem isRegularSparse_iff_finite_ncard {α : Type*} {N : ℕ} {𝒮 : Set (Set α)} :
    IsRegularSparse N 𝒮 ↔
      ∀ Q ∈ 𝒮, (dyadicChildren 𝒮 Q).Finite ∧ (dyadicChildren 𝒮 Q).ncard ≤ N := by
  simp_rw [IsRegularSparse, Set.encard_le_coe_iff_finite_ncard_le]

theorem IsRegularSparse.mono_nat {α : Type*} {N M : ℕ} {𝒮 : Set (Set α)}
    (h : IsRegularSparse N 𝒮) (hNM : N ≤ M) : IsRegularSparse M 𝒮 := fun Q hQ ↦
  (h Q hQ).trans (Nat.cast_le.mpr hNM)

/-- The canonical grid `standardDyadicGrid d` is `(2 ^ d)`-regular: every standard dyadic cube of
scale `k` has at most `2 ^ d` immediate dyadic children (indexed by `Fin d → Fin 2` at scale
`k - 1`). -/
theorem isRegularSparse_standardDyadicGrid (d : ℕ) :
    IsRegularSparse (2 ^ d) (standardDyadicGrid d) := by
  rintro Q ⟨k, m, rfl⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hemp : dyadicChildren (standardDyadicGrid 0) (standardDyadicCube 0 k m) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun P hP ↦ ?_
      have hGrid := isDyadicGrid_standardDyadicGrid 0
      obtain ⟨x, hx⟩ := hGrid.nonempty hP.1
      obtain ⟨y, _, hy⟩ := Set.exists_of_ssubset hP.2.1
      exact hy (Subsingleton.elim y x ▸ hx)
    simp [hemp]
  · let Φ : (Fin d → Fin 2) → Set (EuclideanSpace ℝ (Fin d)) :=
      fun ε ↦ standardDyadicCube d (k - 1) (fun i ↦ 2 * m i + (ε i : ℤ))
    have hsub : dyadicChildren (standardDyadicGrid d) (standardDyadicCube d k m) ⊆
        (↑(Finset.univ.image Φ) : Set (Set (EuclideanSpace ℝ (Fin d)))) := by
      rintro P ⟨⟨j, m', rfl⟩, hPQ, hmax⟩
      have hGrid := isDyadicGrid_standardDyadicGrid d
      have hj_lt : j < k := by
        simpa [dyadicScale_standardDyadicCube hd] using hGrid.dyadicScale_strictMono
          (standardDyadicCube_mem_standardDyadicGrid d j m')
          (standardDyadicCube_mem_standardDyadicGrid d k m) hPQ
      obtain ⟨x, hxP⟩ := hGrid.nonempty (standardDyadicCube_mem_standardDyadicGrid d j m')
      have hxQ : x ∈ standardDyadicCube d k m := hPQ.subset hxP
      let m₁ := TauCeti.dyadicIndex (k - 1) (WithLp.ofLp x)
      let R := standardDyadicCube d (k - 1) m₁
      have hPR : standardDyadicCube d j m' ⊆ R :=
        Set.preimage_mono (TauCeti.dyadicCube_subset_dyadicCube (by omega : j ≤ k - 1)
          (mem_standardDyadicCube.mp hxP))
      have hRQ_sub : R ⊆ standardDyadicCube d k m := by
        intro y hy
        rw [mem_standardDyadicCube, TauCeti.mem_dyadicCube]
        have hxQ' : TauCeti.dyadicIndex k (WithLp.ofLp x) = m :=
          TauCeti.mem_dyadicCube.mp (mem_standardDyadicCube.mp hxQ)
        rw [← hxQ', ← TauCeti.mem_dyadicCube]
        exact TauCeti.dyadicCube_subset_dyadicCube (by omega : k - 1 ≤ k)
          (TauCeti.mem_dyadicCube_dyadicIndex (k - 1) (WithLp.ofLp x))
          (mem_standardDyadicCube.mp hy)
      have hRQ_ne : R ≠ standardDyadicCube d k m := by
        intro heq
        have hsc := congrArg (dyadicScale d) heq
        simp only [R, dyadicScale_standardDyadicCube hd] at hsc
        omega
      have hPR_eq : standardDyadicCube d j m' = R :=
        hmax R (standardDyadicCube_mem_standardDyadicGrid d (k - 1) m₁) hPR
          (ssubset_of_subset_of_ne hRQ_sub hRQ_ne)
      let ε : Fin d → Fin 2 := fun i ↦
        ⟨(m₁ i % 2).toNat, by
          have h0 := Int.emod_nonneg (m₁ i) (by norm_num : (2 : ℤ) ≠ 0)
          have h2 := Int.emod_lt_of_pos (m₁ i) (by norm_num : (0 : ℤ) < 2)
          omega⟩
      have hm_eq : (fun i : Fin d ↦ 2 * m i + (ε i : ℤ)) = m₁ := by
        ext i
        have hdiv : m₁ i / 2 = m i := by
          have hadd := congrFun (TauCeti.dyadicIndex_add_one (k - 1) (WithLp.ofLp x)) i
          have hk1 : k - 1 + 1 = k := by omega
          rw [hk1] at hadd
          have hxQ' : TauCeti.dyadicIndex k (WithLp.ofLp x) = m :=
            TauCeti.mem_dyadicCube.mp (mem_standardDyadicCube.mp hxQ)
          rw [hxQ'] at hadd
          exact hadd.symm
        have h0 := Int.emod_nonneg (m₁ i) (by norm_num : (2 : ℤ) ≠ 0)
        have hmod : ((ε i : ℕ) : ℤ) = m₁ i % 2 := Int.toNat_of_nonneg h0
        omega
      have hΦε : Φ ε = R := congrArg (standardDyadicCube d (k - 1)) hm_eq
      rw [hPR_eq, ← hΦε]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Φ (Finset.mem_univ ε))
    calc (dyadicChildren (standardDyadicGrid d) (standardDyadicCube d k m)).encard
      _ ≤ (↑(Finset.univ.image Φ) : Set (Set (EuclideanSpace ℝ (Fin d)))).encard :=
          Set.encard_le_encard hsub
      _ = ((Finset.univ.image Φ).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ ((Finset.univ : Finset (Fin d → Fin 2)).card : ℕ∞) :=
          Nat.cast_le.mpr Finset.card_image_le
      _ = (2 ^ d : ℕ∞) := by simp

private lemma standardDyadicCube_zero_subset {d : ℕ} {j k : ℤ} (hjk : j ≤ k) :
    standardDyadicCube d j 0 ⊆ standardDyadicCube d k 0 := by
  intro x hx
  rw [mem_standardDyadicCube, TauCeti.mem_dyadicCube]
  have h0_mem : (0 : Fin d → ℝ) ∈ TauCeti.dyadicCube j 0 := by
    rw [TauCeti.mem_dyadicCube]; ext i; simp
  have h0_idx : TauCeti.dyadicIndex k (0 : Fin d → ℝ) = 0 := by ext i; simp
  rw [← h0_idx, ← TauCeti.mem_dyadicCube]
  exact TauCeti.dyadicCube_subset_dyadicCube hjk h0_mem (mem_standardDyadicCube.mp hx)

/-- The nested origin dyadic tower `{standardDyadicCube d k 0 | k : ℤ}` in
`EuclideanSpace ℝ (Fin d)`. -/
def standardDyadicTower (d : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {Q | ∃ k : ℤ, Q = standardDyadicCube d k 0}

@[simp, grind =]
theorem mem_standardDyadicTower {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))} :
    Q ∈ standardDyadicTower d ↔ ∃ k : ℤ, Q = standardDyadicCube d k 0 := Iff.rfl

/-- In positive dimension `1 ≤ d`, `standardDyadicTower d` is countably infinite. -/
theorem infinite_standardDyadicTower {d : ℕ} (hd : 1 ≤ d) :
    (standardDyadicTower d).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℤ ↦ standardDyadicCube d k 0)
    (fun k₁ k₂ h ↦ by
      have hs := congrArg (dyadicScale d) h
      simpa [dyadicScale_standardDyadicCube hd] using hs)
    fun k ↦ ⟨k, rfl⟩

/-- In positive dimension `1 ≤ d`, `standardDyadicTower d` is `2 ^ (-d)`-sparse in
`standardDyadicGrid d`. -/
theorem isSparseCollectionWith_standardDyadicTower {d : ℕ} (hd : 1 ≤ d) :
    IsSparseCollectionWith d (standardDyadicGrid d) (standardDyadicTower d)
      ((2 : ℝ) ^ (-(d : ℤ))) := by
  refine ⟨fun _ ⟨k, h⟩ ↦ h ▸ standardDyadicCube_mem_standardDyadicGrid d k 0,
    ⟨zpow_pos two_pos _, zpow_lt_one_of_neg₀ one_lt_two (by omega)⟩, ?_⟩
  rintro Q ⟨k, rfl⟩
  have hsub : (⋃ P ∈ properDyadicSubcubes (standardDyadicGrid d) (standardDyadicCube d k 0) ∩
      standardDyadicTower d, P) ⊆ standardDyadicCube d (k - 1) 0 := by
    refine Set.iUnion₂_subset ?_
    rintro P ⟨⟨_, hPQ⟩, ⟨j, rfl⟩⟩
    have hj_lt : j < k := by
      simpa [dyadicScale_standardDyadicCube hd] using
        (isDyadicGrid_standardDyadicGrid d).dyadicScale_strictMono
          (standardDyadicCube_mem_standardDyadicGrid d j 0)
          (standardDyadicCube_mem_standardDyadicGrid d k 0) hPQ
    exact standardDyadicCube_zero_subset (by omega : j ≤ k - 1)
  refine (measure_mono hsub).trans_eq ?_
  rw [volume_standardDyadicCube, volume_standardDyadicCube,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hk_eq : k = k - 1 + 1 := by omega
  have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [hk_eq]
    rw [zpow_add_one₀ two_ne_zero, mul_comm]
  rw [h2k, mul_pow, ← mul_assoc, zpow_neg, zpow_natCast,
    inv_mul_cancel₀ (by positivity), one_mul]

/-- In positive dimension `1 ≤ d`, `standardDyadicTower d` is `1`-regular sparse. -/
theorem isRegularSparse_standardDyadicTower {d : ℕ} (hd : 1 ≤ d) :
    IsRegularSparse 1 (standardDyadicTower d) := by
  rintro Q ⟨k, rfl⟩
  have hsub : dyadicChildren (standardDyadicTower d) (standardDyadicCube d k 0) ⊆
      {standardDyadicCube d (k - 1) 0} := by
    rintro P ⟨⟨j, rfl⟩, hPQ, hmax⟩
    have hj_lt : j < k := by
      simpa [dyadicScale_standardDyadicCube hd] using
        (isDyadicGrid_standardDyadicGrid d).dyadicScale_strictMono
          (standardDyadicCube_mem_standardDyadicGrid d j 0)
          (standardDyadicCube_mem_standardDyadicGrid d k 0) hPQ
    let R := standardDyadicCube d (k - 1) 0
    have hRQ_ne : R ≠ standardDyadicCube d k 0 := fun heq ↦ by
      have hsc := congrArg (dyadicScale d) heq
      simp only [R, dyadicScale_standardDyadicCube hd] at hsc; omega
    exact Set.mem_singleton_iff.mpr (hmax R ⟨k - 1, rfl⟩
      (standardDyadicCube_zero_subset (by omega : j ≤ k - 1))
      (ssubset_of_subset_of_ne (standardDyadicCube_zero_subset (by omega : k - 1 ≤ k)) hRQ_ne))
  exact (Set.encard_le_encard hsub).trans (by simp)

/-! ### 4. Fractional Cube Averages and Fractional Sparse Operators -/

/-- The *fractional cube average* `\langle f \rangle_{\alpha, Q} = |Q| ^ (\alpha / d - 1) ∫_Q ‖f‖ₑ`
of order `α : ℝ` over `Q ⊆ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def fractionalCubeAvg (d : ℕ) (α : ℝ) {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) (Q : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  (volume Q) ^ (α / (d : ℝ) - 1) * ∫⁻ x in Q, ‖f x‖ₑ ∂volume

theorem fractionalCubeAvg_def (d : ℕ) (α : ℝ) {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) (Q : Set (EuclideanSpace ℝ (Fin d))) :
    fractionalCubeAvg d α f Q =
      (volume Q) ^ (α / (d : ℝ) - 1) * ∫⁻ x in Q, ‖f x‖ₑ ∂volume := by
  unfold fractionalCubeAvg; rfl

@[simp]
theorem fractionalCubeAvg_enorm (d : ℕ) (α : ℝ) {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) (Q : Set (EuclideanSpace ℝ (Fin d))) :
    fractionalCubeAvg d α (fun x ↦ ‖f x‖ₑ) Q = fractionalCubeAvg d α f Q := by
  simp [fractionalCubeAvg_def]

@[simp, grind =]
theorem fractionalCubeAvg_zero (d : ℕ) (α : ℝ) {G : Type*} [TopologicalSpace G]
    [ESeminormedAddMonoid G] (Q : Set (EuclideanSpace ℝ (Fin d))) :
    fractionalCubeAvg d α (0 : EuclideanSpace ℝ (Fin d) → G) Q = 0 := by
  simp [fractionalCubeAvg_def]

@[simp, grind =]
theorem fractionalCubeAvg_const_smul {d : ℕ} (α : ℝ) {𝕜 F : Type*} [NNNorm 𝕜] [ENorm F]
    [SMul 𝕜 F] [ENormSMulClass 𝕜 F] (c : 𝕜) (f : EuclideanSpace ℝ (Fin d) → F)
    (Q : Set (EuclideanSpace ℝ (Fin d))) :
    fractionalCubeAvg d α (c • f) Q = ‖c‖ₑ * fractionalCubeAvg d α f Q := by
  rw [fractionalCubeAvg_def, fractionalCubeAvg_def]
  simp only [Pi.smul_apply, eNorm_smul]
  rw [lintegral_const_mul' _ _ eNorm_ne_top, mul_left_comm]

theorem fractionalCubeAvg_mono_ae {d : ℕ} {α : ℝ} {F F' : Type*} [ENorm F] [ENorm F']
    {f : EuclideanSpace ℝ (Fin d) → F} {g : EuclideanSpace ℝ (Fin d) → F'}
    (h : ∀ᵐ x ∂volume, ‖f x‖ₑ ≤ ‖g x‖ₑ) (Q : Set (EuclideanSpace ℝ (Fin d))) :
    fractionalCubeAvg d α f Q ≤ fractionalCubeAvg d α g Q :=
  mul_le_mul_right (lintegral_mono_ae (ae_restrict_of_ae h)) _

theorem fractionalCubeAvg_congr_ae {d : ℕ} {α : ℝ} {F F' : Type*} [ENorm F] [ENorm F']
    {f : EuclideanSpace ℝ (Fin d) → F} {g : EuclideanSpace ℝ (Fin d) → F'}
    (h : ∀ᵐ x ∂volume, ‖f x‖ₑ = ‖g x‖ₑ) (Q : Set (EuclideanSpace ℝ (Fin d))) :
    fractionalCubeAvg d α f Q = fractionalCubeAvg d α g Q :=
  le_antisymm (fractionalCubeAvg_mono_ae (h.mono fun _ hx ↦ hx.le) Q)
    (fractionalCubeAvg_mono_ae (h.mono fun _ hx ↦ hx.ge) Q)

/-- Rescaling identity relating `fractionalCubeAvg` on a cube `P ∈ 𝒟` to `Q ∈ 𝒟`:
`(|P| / |Q|) ^ (1 - α / d) * ⟨f⟩_{α, P} = |Q| ^ (α / d - 1) * ∫_P ‖f‖ₑ`. -/
theorem rpow_volume_div_mul_fractionalCubeAvg {d : ℕ} {α : ℝ} {F : Type*} [ENorm F]
    {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟)
    {P Q : Set (EuclideanSpace ℝ (Fin d))} (hP : P ∈ 𝒟) (hQ : Q ∈ 𝒟)
    (f : EuclideanSpace ℝ (Fin d) → F) :
    (volume P / volume Q) ^ (1 - α / (d : ℝ)) * fractionalCubeAvg d α f P =
      (volume Q) ^ (α / (d : ℝ) - 1) * ∫⁻ x in P, ‖f x‖ₑ ∂volume := by
  have hP0 : volume P ≠ 0 := (h𝒟.volume_pos hP).ne'
  have hPt : volume P ≠ ∞ := h𝒟.volume_ne_top hP
  have hQ0 : volume Q ≠ 0 := (h𝒟.volume_pos hQ).ne'
  rw [fractionalCubeAvg_def, ← mul_assoc]
  congr 1
  rw [div_eq_mul_inv, ENNReal.mul_rpow_of_ne_top hPt (ENNReal.inv_ne_top.mpr hQ0),
    ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_sub, mul_comm (volume P ^ _), mul_assoc,
    ← ENNReal.rpow_add _ _ hP0 hPt]
  have hadd : (1 - α / (d : ℝ)) + (α / (d : ℝ) - 1) = 0 := by ring
  rw [hadd, ENNReal.rpow_zero, mul_one]

/-- Decomposition of `fractionalCubeAvg d α f Q` along a finite pairwise-disjoint family `I` of
subcubes in `𝒟` (`∀ P ∈ I, P ⊆ Q`) and its complement `Q \ ⋃ P ∈ I, P`. -/
theorem fractionalCubeAvg_eq_add_sum_disjoint {d : ℕ} {α : ℝ} {F : Type*} [ENorm F]
    {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ 𝒟)
    {I : Finset (Set (EuclideanSpace ℝ (Fin d)))}
    (hI_𝒟 : (I : Set (Set (EuclideanSpace ℝ (Fin d)))) ⊆ 𝒟)
    (hI_sub : ∀ P ∈ I, P ⊆ Q)
    (hI_disj : (I : Set (Set (EuclideanSpace ℝ (Fin d)))).PairwiseDisjoint id)
    (f : EuclideanSpace ℝ (Fin d) → F) :
    (volume Q) ^ (α / (d : ℝ) - 1) * ∫⁻ x in Q \ (⋃ P ∈ I, P), ‖f x‖ₑ ∂volume +
        ∑ P ∈ I, (volume P / volume Q) ^ (1 - α / (d : ℝ)) * fractionalCubeAvg d α f P =
      fractionalCubeAvg d α f Q := by
  let U := ⋃ P ∈ I, P
  have hU_sub : U ⊆ Q := Set.iUnion₂_subset hI_sub
  have hU_meas : MeasurableSet U :=
    I.finite_toSet.measurableSet_biUnion fun P hP ↦ h𝒟.measurableSet (hI_𝒟 hP)
  have hsum_eq : ∑ P ∈ I, (volume P / volume Q) ^ (1 - α / (d : ℝ)) * fractionalCubeAvg d α f P =
      (volume Q) ^ (α / (d : ℝ) - 1) * ∫⁻ x in U, ‖f x‖ₑ ∂volume := by
    calc ∑ P ∈ I, (volume P / volume Q) ^ (1 - α / (d : ℝ)) * fractionalCubeAvg d α f P
      _ = ∑ P ∈ I, (volume Q) ^ (α / (d : ℝ) - 1) * ∫⁻ x in P, ‖f x‖ₑ ∂volume :=
          Finset.sum_congr rfl fun P hP ↦
            rpow_volume_div_mul_fractionalCubeAvg h𝒟 (hI_𝒟 hP) hQ f
      _ = (volume Q) ^ (α / (d : ℝ) - 1) * ∑ P ∈ I, ∫⁻ x in P, ‖f x‖ₑ ∂volume := by
          rw [← Finset.mul_sum]
      _ = (volume Q) ^ (α / (d : ℝ) - 1) * ∫⁻ x in U, ‖f x‖ₑ ∂volume := by
          congr 1
          simpa only [id_eq, U] using
            (lintegral_biUnion_finset hI_disj (fun P hP ↦ h𝒟.measurableSet (hI_𝒟 hP))
              (fun x ↦ ‖f x‖ₑ)).symm
  rw [hsum_eq, ← mul_add, fractionalCubeAvg_def]
  congr 1
  rw [← lintegral_union hU_meas disjoint_sdiff_self_left, sdiff_union_of_subset hU_sub]

/-- The *fractional sparse operator*
`\mathcal{A}^{\mathcal{S}}_{\alpha, \nu} f(x) =
  (∑'_{Q ∈ 𝒮} \langle f \rangle_{\alpha, Q} ^ \nu · \mathbf{1}_Q(x)) ^ (1 / \nu)`. -/
noncomputable def fractionalSparseOp (d : ℕ) (𝒮 : Set (Set (EuclideanSpace ℝ (Fin d))))
    (α ν : ℝ) {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  (∑' Q : 𝒮, fractionalCubeAvg d α f (Q : Set (EuclideanSpace ℝ (Fin d))) ^ ν *
    (Q : Set (EuclideanSpace ℝ (Fin d))).indicator 1 x) ^ (1 / ν)

theorem fractionalSparseOp_def (d : ℕ) (𝒮 : Set (Set (EuclideanSpace ℝ (Fin d))))
    (α ν : ℝ) {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    fractionalSparseOp d 𝒮 α ν f x =
      (∑' Q : 𝒮, fractionalCubeAvg d α f (Q : Set (EuclideanSpace ℝ (Fin d))) ^ ν *
        (Q : Set (EuclideanSpace ℝ (Fin d))).indicator 1 x) ^ (1 / ν) := by
  unfold fractionalSparseOp; rfl

@[simp]
theorem fractionalSparseOp_enorm (d : ℕ) (𝒮 : Set (Set (EuclideanSpace ℝ (Fin d))))
    (α ν : ℝ) {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    fractionalSparseOp d 𝒮 α ν (fun y ↦ ‖f y‖ₑ) x = fractionalSparseOp d 𝒮 α ν f x := by
  simp [fractionalSparseOp_def]

@[simp, grind =]
theorem fractionalSparseOp_empty {d : ℕ} {α ν : ℝ} (hν : 0 < ν) {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    fractionalSparseOp d ∅ α ν f x = 0 := by
  simp [fractionalSparseOp_def, hν]

theorem fractionalSparseOp_mono_ae {d : ℕ} {𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {α ν : ℝ} (hν : 0 ≤ ν) {F F' : Type*} [ENorm F] [ENorm F']
    {f : EuclideanSpace ℝ (Fin d) → F} {g : EuclideanSpace ℝ (Fin d) → F'}
    (h : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : EuclideanSpace ℝ (Fin d)) :
    fractionalSparseOp d 𝒮 α ν f x ≤ fractionalSparseOp d 𝒮 α ν g x := by
  rw [fractionalSparseOp_def, fractionalSparseOp_def]
  refine ENNReal.rpow_le_rpow (tsum_le_tsum fun Q ↦ mul_le_mul_left ?_ _)
    (one_div_nonneg.mpr hν)
  exact ENNReal.rpow_le_rpow (fractionalCubeAvg_mono_ae h Q.1) hν

/-- Borel measurability of `fractionalSparseOp d 𝒮 α ν f` for any subfamily `𝒮 ⊆ 𝒟` of a dyadic
grid `𝒟`. -/
@[fun_prop]
theorem measurable_fractionalSparseOp {d : ℕ} {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (h𝒟 : IsDyadicGrid d 𝒟) (h𝒮 : 𝒮 ⊆ 𝒟) (α ν : ℝ) {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) :
    Measurable (fractionalSparseOp d 𝒮 α ν f) := by
  have : Countable 𝒮 := (h𝒟.countable.mono h𝒮).to_subtype
  refine ENNReal.continuous_rpow_const.measurable.comp (Measurable.tsum fun Q ↦ ?_)
  exact measurable_const.mul (measurable_const.indicator (h𝒟.measurableSet (h𝒮 Q.2)))

/-- Positive `1`-homogeneity of `fractionalSparseOp` for `0 < ν`. -/
@[simp, grind =]
theorem fractionalSparseOp_const_smul {d : ℕ} (𝒮 : Set (Set (EuclideanSpace ℝ (Fin d))))
    (α : ℝ) {ν : ℝ} (hν : 0 < ν) {𝕜 F : Type*} [NNNorm 𝕜] [ENorm F] [SMul 𝕜 F]
    [ENormSMulClass 𝕜 F] (c : 𝕜) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    fractionalSparseOp d 𝒮 α ν (c • f) x = ‖c‖ₑ * fractionalSparseOp d 𝒮 α ν f x := by
  rw [fractionalSparseOp_def, fractionalSparseOp_def]
  have hsum : (∑' Q : 𝒮, fractionalCubeAvg d α (c • f) (Q : Set _) ^ ν *
      (Q : Set _).indicator 1 x) =
      ‖c‖ₑ ^ ν * ∑' Q : 𝒮, fractionalCubeAvg d α f (Q : Set _) ^ ν *
        (Q : Set _).indicator 1 x := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun Q ↦ ?_
    rw [fractionalCubeAvg_const_smul, ENNReal.mul_rpow_of_nonneg _ _ hν.le, mul_assoc]
  rw [hsum, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hν.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hν.ne', ENNReal.rpow_one]

/-- Monotonicity of `fractionalSparseOp` in the cube collection `𝒮₁ ⊆ 𝒮₂` for `0 ≤ ν`. -/
theorem fractionalSparseOp_mono_set {d : ℕ} {𝒮₁ 𝒮₂ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hsub : 𝒮₁ ⊆ 𝒮₂) {α ν : ℝ} (hν : 0 ≤ ν) {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    fractionalSparseOp d 𝒮₁ α ν f x ≤ fractionalSparseOp d 𝒮₂ α ν f x := by
  rw [fractionalSparseOp_def, fractionalSparseOp_def]
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hν)
  exact tsum_mono_subtype (fun Q ↦ fractionalCubeAvg d α f Q ^ ν * Q.indicator 1 x) hsub

/-- Monotone convergence of `fractionalSparseOp` along an increasing sequence `𝒮seq : ℕ → Set _`
for `0 < ν`. -/
theorem fractionalSparseOp_iUnion_nat {d : ℕ}
    {𝒮seq : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))} (hmono : Monotone 𝒮seq)
    {α ν : ℝ} (hν : 0 < ν) {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    fractionalSparseOp d (⋃ n : ℕ, 𝒮seq n) α ν f x =
      ⨆ n : ℕ, fractionalSparseOp d (𝒮seq n) α ν f x := by
  refine le_antisymm ?_ (iSup_le fun n ↦
    fractionalSparseOp_mono_set (Set.subset_iUnion 𝒮seq n) hν.le f x)
  let g : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun Q ↦ fractionalCubeAvg d α f Q ^ ν * Q.indicator 1 x
  simp only [fractionalSparseOp_def]
  rw [← ENNReal.iSup_rpow_of_pos (one_div_pos.mpr hν)]
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hν.le)
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun I ↦ ?_
  classical
  have hex : ∀ q : ⋃ n : ℕ, 𝒮seq n, ∃ n : ℕ, q.1 ∈ 𝒮seq n := fun q ↦ Set.mem_iUnion.mp q.2
  choose idx hidx using hex
  let N : ℕ := I.sup idx
  have hmemN : ∀ q ∈ I, q.1 ∈ 𝒮seq N := fun q hq ↦ hmono (Finset.le_sup hq) (hidx q)
  let emb : {q // q ∈ I} → 𝒮seq N := fun q ↦ ⟨q.1.1, hmemN q.1 q.2⟩
  have hemb_inj : Function.Injective emb := by
    intro q₁ q₂ h
    have hval : (emb q₁).1 = (emb q₂).1 := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext hval)
  have hsum_le : ∑ q ∈ I, g q.1 ≤ ∑' r : 𝒮seq N, g r.1 := by
    rw [← Finset.sum_attach I]
    calc ∑ q ∈ I.attach, g q.1.1
      _ = ∑ r ∈ I.attach.map ⟨emb, hemb_inj⟩, g r.1 := by simp [emb]
      _ ≤ ∑' r : 𝒮seq N, g r.1 := sum_le_tsum _
  exact hsum_le.trans (le_iSup (fun n : ℕ ↦ ∑' r : 𝒮seq n, g r.1) N)

private lemma ennreal_rpow_finset_sum_le_sum_rpow {ι : Type*} {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (I : Finset ι) (a : ι → ℝ≥0∞) :
    (∑ i ∈ I, a i) ^ p ≤ ∑ i ∈ I, a i ^ p := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [hp0]
  | insert j I hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1).trans (add_le_add_right ih _)

private lemma ennreal_rpow_tsum_le_tsum_rpow {ι : Type*} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (a : ι → ℝ≥0∞) :
    (∑' i : ι, a i) ^ p ≤ ∑' i : ι, a i ^ p := by
  rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos hp0]
  exact iSup_le fun I ↦ (ennreal_rpow_finset_sum_le_sum_rpow hp0 hp1 I a).trans (sum_le_tsum I)

/-- For `1 ≤ ν`, the `ℓ^1 ↪ ℓ^ν` embedding bounds `fractionalSparseOp d 𝒮 α ν f x` pointwise by
the linear (`ν = 1`) sparse sum `∑' Q : 𝒮, fractionalCubeAvg d α f Q * Q.indicator 1 x`. -/
theorem fractionalSparseOp_le_tsum {d : ℕ} (𝒮 : Set (Set (EuclideanSpace ℝ (Fin d))))
    (α : ℝ) {ν : ℝ} (hν : 1 ≤ ν) {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    fractionalSparseOp d 𝒮 α ν f x ≤
      ∑' Q : 𝒮, fractionalCubeAvg d α f (Q : Set (EuclideanSpace ℝ (Fin d))) *
        (Q : Set (EuclideanSpace ℝ (Fin d))).indicator 1 x := by
  have hν_pos : 0 < ν := zero_lt_one.trans_le hν
  have hp0 : 0 < 1 / ν := one_div_pos.mpr hν_pos
  have hp1 : 1 / ν ≤ 1 := div_le_one_of_le₀ hν hν_pos.le
  rw [fractionalSparseOp_def]
  refine (ennreal_rpow_tsum_le_tsum_rpow hp0 hp1 _).trans_eq (tsum_congr fun Q ↦ ?_)
  by_cases hx : x ∈ (Q : Set (EuclideanSpace ℝ (Fin d)))
  · simp only [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hν_pos.ne', ENNReal.rpow_one]
  · simp [hx, hν_pos]

/-- Countable subadditivity of `fractionalSparseOp` in the cube collection for `1 ≤ ν`: if
`𝒮 = ⋃ k : ℕ, 𝒯 k`, then
`fractionalSparseOp d 𝒮 α ν f x ≤ ∑' k, fractionalSparseOp d (𝒯 k) α ν f x`. -/
theorem fractionalSparseOp_biUnion_le_tsum {d : ℕ}
    {𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {𝒯 : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))}
    {α ν : ℝ} (hν : 1 ≤ ν) (h𝒮 : 𝒮 = ⋃ k : ℕ, 𝒯 k) {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    fractionalSparseOp d 𝒮 α ν f x ≤
      ∑' k : ℕ, fractionalSparseOp d (𝒯 k) α ν f x := by
  subst h𝒮
  have hp0 : 0 < 1 / ν := one_div_pos.mpr (zero_lt_one.trans_le hν)
  have hp1 : 1 / ν ≤ 1 := div_le_one_of_le₀ hν (zero_le_one.trans hν)
  simp only [fractionalSparseOp_def]
  refine (ENNReal.rpow_le_rpow
    (tsum_iUnion_le_tsum
      (fun Q ↦ fractionalCubeAvg d α f Q ^ ν * Q.indicator 1 x) 𝒯) hp0.le).trans ?_
  exact ennreal_rpow_tsum_le_tsum_rpow hp0 hp1 _

/-- Finite subadditivity of `fractionalSparseOp` in the cube collection for `1 ≤ ν`: if
`𝒮 = ⋃ i ∈ I, 𝒯 i`, then
`fractionalSparseOp d 𝒮 α ν f x ≤ ∑ i ∈ I, fractionalSparseOp d (𝒯 i) α ν f x`. -/
theorem fractionalSparseOp_biUnion_finset_le_sum {d : ℕ} {ι : Type*} {I : Finset ι}
    {𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {𝒯 : ι → Set (Set (EuclideanSpace ℝ (Fin d)))}
    {α ν : ℝ} (hν : 1 ≤ ν) (h𝒮 : 𝒮 = ⋃ i ∈ I, 𝒯 i) {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    fractionalSparseOp d 𝒮 α ν f x ≤
      ∑ i ∈ I, fractionalSparseOp d (𝒯 i) α ν f x := by
  subst h𝒮
  have hp0 : 0 < 1 / ν := one_div_pos.mpr (zero_lt_one.trans_le hν)
  have hp1 : 1 / ν ≤ 1 := div_le_one_of_le₀ hν (zero_le_one.trans hν)
  simp only [fractionalSparseOp_def]
  refine (ENNReal.rpow_le_rpow
    (tsum_biUnion_le
      (fun Q ↦ fractionalCubeAvg d α f Q ^ ν * Q.indicator 1 x) I 𝒯) hp0.le).trans ?_
  exact ennreal_rpow_finset_sum_le_sum_rpow hp0 hp1 I _

/-- Dimensional constant comparing fractional dyadic cube averages of order `α` on
`EuclideanSpace ℝ (Fin d)` to the centered fractional maximal function
`MeasureTheory.fractionalMaximalFunction volume α`. -/
noncomputable def cubeBallDomConst (d : ℕ) (α : ℝ) : ℝ :=
  volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
    (Real.sqrt d + 1) ^ ((d : ℝ) - α)

theorem cubeBallDomConst_def (d : ℕ) (α : ℝ) :
    cubeBallDomConst d α =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (Real.sqrt d + 1) ^ ((d : ℝ) - α) := by
  unfold cubeBallDomConst; rfl

theorem cubeBallDomConst_pos (d : ℕ) (α : ℝ) : 0 < cubeBallDomConst d α := by
  rw [cubeBallDomConst_def]
  have hω : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  exact mul_pos hω (Real.rpow_pos_of_pos (by positivity) _)

/-- Pointwise domination of fractional dyadic cube averages by the centered fractional maximal
operator: for `0 ≤ α < d`, `Q ∈ 𝒟`, and `x ∈ Q`,
`fractionalCubeAvg d α f Q ≤ ENNReal.ofReal (cubeBallDomConst d α) * M_{volume, α} f(x)`. -/
theorem fractionalCubeAvg_le_fractionalMaximalFunction {d : ℕ} {α : ℝ}
    (hα0 : 0 ≤ α) (hαd : α < (d : ℝ)) {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (h𝒟 : IsDyadicGrid d 𝒟) {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ 𝒟)
    {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin d) → F)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Q) :
    fractionalCubeAvg d α f Q ≤
      ENNReal.ofReal (cubeBallDomConst d α) *
        MeasureTheory.fractionalMaximalFunction volume α f x := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := hα0.trans_lt hαd
  let k : ℤ := dyadicScale d Q
  let s : ℝ := (2 : ℝ) ^ k
  have hs_pos : 0 < s := zpow_pos two_pos k
  let c_d : ℝ := Real.sqrt d + 1
  have hcd_pos : 0 < c_d := by positivity
  let R : ℝ := c_d * s
  have hR_pos : 0 < R := mul_pos hcd_pos hs_pos
  have hvolQ : volume Q = ENNReal.ofReal (s ^ d) := h𝒟.volume_eq_dyadicScale hQ
  have hQ_ball : Q ⊆ Metric.ball x R :=
    (h𝒟.isEuclideanCube hQ).subset_ball_of_mem hvolQ hx
  let ω_d : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hvolB : volume (Metric.ball x R) = ENNReal.ofReal (R ^ d * ω_d) := by
    rw [Measure.addHaar_ball_of_pos volume x hR_pos, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (pow_nonneg hR_pos.le d), ofReal_measureReal measure_ball_lt_top.ne]
  have hB0 : volume (Metric.ball x R) ≠ 0 := (Metric.measure_ball_pos volume x hR_pos).ne'
  have hBt : volume (Metric.ball x R) ≠ ∞ := measure_ball_lt_top.ne
  have hQ_rpow : (volume Q) ^ (α / (d : ℝ) - 1) = ENNReal.ofReal (s ^ (α - (d : ℝ))) := by
    rw [hvolQ, ENNReal.ofReal_rpow_of_pos (pow_pos hs_pos d), ← Real.rpow_natCast s d,
      ← Real.rpow_mul hs_pos.le]
    congr 1
    field_simp [hd_pos.ne']
  have hpref : s ^ (α - (d : ℝ)) * (R ^ d * ω_d) = cubeBallDomConst d α * R ^ α := by
    rw [cubeBallDomConst_def, ← Real.rpow_natCast R d]
    change s ^ (α - (d : ℝ)) * ((c_d * s) ^ (d : ℝ) * ω_d) =
      (ω_d * c_d ^ ((d : ℝ) - α)) * (c_d * s) ^ α
    rw [Real.mul_rpow hcd_pos.le hs_pos.le, Real.mul_rpow hcd_pos.le hs_pos.le]
    have hs_combine : s ^ (α - (d : ℝ)) * s ^ (d : ℝ) = s ^ α := by
      rw [← Real.rpow_add hs_pos, sub_add_cancel]
    have hc_combine : c_d ^ ((d : ℝ) - α) * c_d ^ α = c_d ^ (d : ℝ) := by
      rw [← Real.rpow_add hcd_pos, sub_add_cancel]
    calc s ^ (α - (d : ℝ)) * (c_d ^ (d : ℝ) * s ^ (d : ℝ) * ω_d)
      _ = ω_d * c_d ^ (d : ℝ) * (s ^ (α - (d : ℝ)) * s ^ (d : ℝ)) := by ring
      _ = ω_d * (c_d ^ ((d : ℝ) - α) * c_d ^ α) * s ^ α := by rw [hs_combine, hc_combine]
      _ = ω_d * c_d ^ ((d : ℝ) - α) * (c_d ^ α * s ^ α) := by ring
  have hpref_enn : ENNReal.ofReal (s ^ (α - (d : ℝ))) * volume (Metric.ball x R) =
      ENNReal.ofReal (cubeBallDomConst d α) * ENNReal.ofReal (R ^ α) := by
    rw [hvolB, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs_pos.le _), hpref,
      ENNReal.ofReal_mul (cubeBallDomConst_pos d α).le]
  calc fractionalCubeAvg d α f Q
    _ = ENNReal.ofReal (s ^ (α - (d : ℝ))) * ∫⁻ y in Q, ‖f y‖ₑ ∂volume := by
        rw [fractionalCubeAvg_def, hQ_rpow]
    _ ≤ ENNReal.ofReal (s ^ (α - (d : ℝ))) * ∫⁻ y in Metric.ball x R, ‖f y‖ₑ ∂volume :=
        mul_le_mul_right (lintegral_mono_set hQ_ball) _
    _ = (ENNReal.ofReal (s ^ (α - (d : ℝ))) * volume (Metric.ball x R)) *
          ⨍⁻ y in Metric.ball x R, ‖f y‖ₑ ∂volume := by
        rw [setLAverage_eq, div_eq_mul_inv, mul_assoc,
          mul_left_comm (volume (Metric.ball x R)), ENNReal.mul_inv_cancel hB0 hBt, mul_one]
    _ = ENNReal.ofReal (cubeBallDomConst d α) *
          (ENNReal.ofReal (R ^ α) * ⨍⁻ y in Metric.ball x R, ‖f y‖ₑ ∂volume) := by
        rw [hpref_enn, mul_assoc]
    _ ≤ ENNReal.ofReal (cubeBallDomConst d α) *
          MeasureTheory.fractionalMaximalFunction volume α f x :=
        mul_le_mul_right
          (MeasureTheory.mul_setLAverage_le_fractionalMaximalFunction volume α f x hR_pos) _

/-! ### 5. Order-Convex Scale Truncations and Antichain Hölder Bound -/

/-- Order-convex truncation of a cube family `𝒮` to scales `k ∈ [-K, K]`. -/
def scaleTruncatedSparse (d : ℕ) (𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))) (K : ℕ) :
    Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {Q ∈ 𝒮 | -(K : ℤ) ≤ dyadicScale d Q ∧ dyadicScale d Q ≤ (K : ℤ)}

@[simp, grind =]
theorem mem_scaleTruncatedSparse {d : ℕ} {𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))} {K : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} :
    Q ∈ scaleTruncatedSparse d 𝒮 K ↔
      Q ∈ 𝒮 ∧ -(K : ℤ) ≤ dyadicScale d Q ∧ dyadicScale d Q ≤ (K : ℤ) := Iff.rfl

theorem scaleTruncatedSparse_subset (d : ℕ) (𝒮 : Set (Set (EuclideanSpace ℝ (Fin d))))
    (K : ℕ) : scaleTruncatedSparse d 𝒮 K ⊆ 𝒮 := fun _ h ↦ h.1

theorem monotone_scaleTruncatedSparse (d : ℕ) (𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    Monotone (scaleTruncatedSparse d 𝒮) := by
  intro K₁ K₂ hle Q ⟨hQ, hlo, hhi⟩
  exact ⟨hQ, by omega, by omega⟩

@[simp]
theorem iUnion_scaleTruncatedSparse_eq (d : ℕ) (𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    (⋃ K : ℕ, scaleTruncatedSparse d 𝒮 K) = 𝒮 := by
  refine le_antisymm (Set.iUnion_subset (scaleTruncatedSparse_subset d 𝒮)) fun Q hQ ↦ ?_
  exact Set.mem_iUnion.mpr ⟨(dyadicScale d Q).natAbs, hQ, by omega, by omega⟩

/-- Monotone exhaustion of `fractionalSparseOp d 𝒮 α ν f x` by `scaleTruncatedSparse d 𝒮 K`. -/
theorem fractionalSparseOp_eq_iSup_scaleTruncatedSparse {d : ℕ}
    (𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))) (α : ℝ) {ν : ℝ} (hν : 0 < ν)
    {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    fractionalSparseOp d 𝒮 α ν f x =
      ⨆ K : ℕ, fractionalSparseOp d (scaleTruncatedSparse d 𝒮 K) α ν f x := by
  conv_lhs => rw [← iUnion_scaleTruncatedSparse_eq d 𝒮]
  exact fractionalSparseOp_iUnion_nat (monotone_scaleTruncatedSparse d 𝒮) hν f x

/-- Order-convexity of `[-K, K]` ensures that for every `Q ∈ scaleTruncatedSparse d 𝒮 K`, any
immediate child of `Q` inside `scaleTruncatedSparse d 𝒮 K` is already an immediate child of `Q`
inside `𝒮`. -/
theorem dyadicChildren_scaleTruncatedSparse_subset {d : ℕ}
    {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟) (h𝒮 : 𝒮 ⊆ 𝒟)
    {K : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ scaleTruncatedSparse d 𝒮 K) :
    dyadicChildren (scaleTruncatedSparse d 𝒮 K) Q ⊆ dyadicChildren 𝒮 Q := by
  rintro P ⟨⟨hP𝒮, hPlo, _⟩, hPQ, hmax⟩
  refine ⟨hP𝒮, hPQ, fun R hR𝒮 hPR hRQ ↦ ?_⟩
  rcases eq_or_ssubset_of_subset hPR with rfl | hPR_ssub
  · rfl
  · have hPR_sc := h𝒟.dyadicScale_strictMono (h𝒮 hP𝒮) (h𝒮 hR𝒮) hPR_ssub
    have hRQ_sc := h𝒟.dyadicScale_strictMono (h𝒮 hR𝒮) (h𝒮 hQ.1) hRQ
    have hQhi := hQ.2.2
    exact hmax R ⟨hR𝒮, by omega, by omega⟩ hPR hRQ

/-- Scale truncation preserves `IsSparseCollectionWith`. -/
theorem IsSparseCollectionWith.scaleTruncatedSparse {d : ℕ}
    {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))} {Λ₀ : ℝ}
    (hsp : IsSparseCollectionWith d 𝒟 𝒮 Λ₀) (K : ℕ) :
    IsSparseCollectionWith d 𝒟 (scaleTruncatedSparse d 𝒮 K) Λ₀ :=
  hsp.mono (scaleTruncatedSparse_subset d 𝒮 K)

/-- Scale truncation preserves `IsRegularSparse N`. -/
theorem IsRegularSparse.scaleTruncatedSparse {d N : ℕ}
    {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))} (h𝒟 : IsDyadicGrid d 𝒟) (h𝒮 : 𝒮 ⊆ 𝒟)
    (hreg : IsRegularSparse N 𝒮) (K : ℕ) :
    IsRegularSparse N (scaleTruncatedSparse d 𝒮 K) := fun Q hQ ↦
  (Set.encard_le_encard (dyadicChildren_scaleTruncatedSparse_subset h𝒟 h𝒮 hQ)).trans
    (hreg Q hQ.1)

private lemma ennreal_div_mul_div_cancel {a b c : ℝ≥0∞} (hb0 : b ≠ 0) (hbt : b ≠ ∞) :
    (a / b) * (b / c) = a / c := by
  simp only [div_eq_mul_inv]
  rw [mul_assoc a, ← mul_assoc b⁻¹, ENNReal.inv_mul_cancel hb0 hbt, one_mul]

private lemma finset_sum_rpow_le_card_rpow_mul {ι : Type*} (I : Finset ι) {N : ℕ}
    (hcard : I.card ≤ N) {α_div_d : ℝ} (hα0 : 0 ≤ α_div_d) (hα1 : α_div_d < 1)
    {Λ₀ : ℝ} (hΛ₀ : 0 ≤ Λ₀) (a : ι → ℝ≥0∞) (hsum : ∑ i ∈ I, a i ≤ ENNReal.ofReal Λ₀) :
    ∑ i ∈ I, a i ^ (1 - α_div_d) ≤
      ENNReal.ofReal ((N : ℝ) ^ α_div_d * Λ₀ ^ (1 - α_div_d)) := by
  let θ : ℝ := 1 - α_div_d
  have hθ_pos : 0 < θ := sub_pos.mpr hα1
  have hθ_le : θ ≤ 1 := sub_le_self 1 hα0
  have hp : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ_pos).mpr hθ_le
  have holder := ENNReal.rpow_sum_le_const_mul_sum_rpow (s := I) (f := fun i ↦ a i ^ θ) hp
  have hsimp_rhs : (∑ i ∈ I, (a i ^ θ) ^ θ⁻¹) = ∑ i ∈ I, a i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hθ_pos.ne', ENNReal.rpow_one]
  rw [hsimp_rhs] at holder
  have raised := ENNReal.rpow_le_rpow holder hθ_pos.le
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hθ_pos.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le, ← ENNReal.rpow_mul] at raised
  have hexp : (θ⁻¹ - 1) * θ = α_div_d := by
    rw [sub_mul, inv_mul_cancel₀ hθ_pos.ne', one_mul]
    simp [θ]
  rw [hexp] at raised
  have hN_bound : (I.card : ℝ≥0∞) ^ α_div_d ≤ ENNReal.ofReal ((N : ℝ) ^ α_div_d) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg N) hα0, ENNReal.ofReal_natCast]
    exact ENNReal.rpow_le_rpow (Nat.cast_le.mpr hcard) hα0
  have hΛ_bound : (∑ i ∈ I, a i) ^ θ ≤ ENNReal.ofReal (Λ₀ ^ θ) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hΛ₀ hθ_pos.le]
    exact ENNReal.rpow_le_rpow hsum hθ_pos.le
  calc ∑ i ∈ I, a i ^ θ
    _ ≤ (I.card : ℝ≥0∞) ^ α_div_d * (∑ i ∈ I, a i) ^ θ := raised
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ α_div_d) * ENNReal.ofReal (Λ₀ ^ θ) :=
        mul_le_mul hN_bound hΛ_bound zero_le zero_le
    _ = ENNReal.ofReal ((N : ℝ) ^ α_div_d * Λ₀ ^ θ) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg N) _)]

/-- Inductive antichain Hölder inequality for `N`-regular `Λ₀`-sparse collections: if `0 ≤ α < d`
and `(N : ℝ) ^ (α / d) * Λ₀ ^ (1 - α / d) ≤ 1`, then for every `Q ∈ 𝒮` and every pairwise-disjoint
subfamily `𝒜 ⊆ properDyadicSubcubes 𝒮 Q` whose dyadic scales are bounded below,
`∑' P : 𝒜, (volume P / volume Q) ^ (1 - α / d) ≤ ENNReal.ofReal (N ^ (α / d) * Λ₀ ^ (1 - α / d))`.
-/
theorem tsum_rpow_volume_div_le_of_isRegularSparse {d N : ℕ} {α Λ₀ : ℝ}
    {𝒟 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d)))} (hα0 : 0 ≤ α) (hαd : α < (d : ℝ))
    (h𝒟 : IsDyadicGrid d 𝒟) (hsp : IsSparseCollectionWith d 𝒟 𝒮 Λ₀)
    (hreg : IsRegularSparse N 𝒮)
    (hγ : (N : ℝ) ^ (α / (d : ℝ)) * Λ₀ ^ (1 - α / (d : ℝ)) ≤ 1)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ 𝒮)
    {𝒜 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (h𝒜_sub : 𝒜 ⊆ properDyadicSubcubes 𝒮 Q) (h𝒜_disj : 𝒜.PairwiseDisjoint id)
    (h𝒜_bdd : ∃ k_min : ℤ, ∀ P ∈ 𝒜, k_min ≤ dyadicScale d P) :
    ∑' P : 𝒜, (volume (P : Set (EuclideanSpace ℝ (Fin d))) / volume Q) ^ (1 - α / (d : ℝ)) ≤
      ENNReal.ofReal ((N : ℝ) ^ (α / (d : ℝ)) * Λ₀ ^ (1 - α / (d : ℝ))) := by
  obtain ⟨k_min, hk_min⟩ := h𝒜_bdd
  have hd_pos : (0 : ℝ) < (d : ℝ) := hα0.trans_lt hαd
  have hα_div_nonneg : 0 ≤ α / (d : ℝ) := div_nonneg hα0 hd_pos.le
  have hα_div_lt_one : α / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr hαd
  let θ : ℝ := 1 - α / (d : ℝ)
  have hθ_pos : 0 < θ := sub_pos.mpr hα_div_lt_one
  let γ : ℝ := (N : ℝ) ^ (α / (d : ℝ)) * Λ₀ ^ θ
  suffices hmain : ∀ m : ℕ, ∀ Q' ∈ 𝒮, ∀ 𝒜' : Set (Set (EuclideanSpace ℝ (Fin d))),
      𝒜' ⊆ properDyadicSubcubes 𝒮 Q' → 𝒜'.PairwiseDisjoint id →
      (∀ P ∈ 𝒜', k_min ≤ dyadicScale d P) → (dyadicScale d Q' - k_min).toNat ≤ m →
      ∑' P : 𝒜', (volume (P : Set (EuclideanSpace ℝ (Fin d))) / volume Q') ^ θ ≤
        ENNReal.ofReal γ from
    hmain (dyadicScale d Q - k_min).toNat Q hQ 𝒜 h𝒜_sub h𝒜_disj hk_min le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro Q' hQ' 𝒜' h𝒜'_sub h𝒜'_disj hk_min' hm
    by_cases h𝒜'_ne : 𝒜'.Nonempty
    · obtain ⟨P₀, hP₀⟩ := h𝒜'_ne
      have hP₀_prop := h𝒜'_sub hP₀
      have hk_lt_Q' : k_min < dyadicScale d Q' :=
        (hk_min' P₀ hP₀).trans_lt
          (h𝒟.dyadicScale_strictMono (hsp.subset hP₀_prop.1) (hsp.subset hQ') hP₀_prop.2)
      have ⟨hCh_fin, hCh_card⟩ := (isRegularSparse_iff_finite_ncard.mp hreg) Q' hQ'
      let I : Finset (Set (EuclideanSpace ℝ (Fin d))) := hCh_fin.toFinset
      have hI_card : I.card ≤ N := by rwa [← Set.ncard_eq_toFinset_card _ hCh_fin]
      let slice : Set (EuclideanSpace ℝ (Fin d)) → Set (Set (EuclideanSpace ℝ (Fin d))) :=
        fun R ↦ {P ∈ 𝒜' | P ⊆ R}
      have h𝒜'_union : 𝒜' = ⋃ R ∈ I, slice R := by
        refine le_antisymm (fun P hP ↦ ?_) (Set.iUnion₂_subset fun _ _ _ h ↦ h.1)
        obtain ⟨R, hRCh, hPR⟩ := exists_mem_dyadicChildren_of_ssubset h𝒟 hsp.subset
          (hsp.subset hQ') (h𝒜'_sub hP).1 (h𝒜'_sub hP).2
        exact Set.mem_biUnion (hCh_fin.mem_toFinset.mpr hRCh) ⟨hP, hPR⟩
      have hslice_bound : ∀ R ∈ I,
          (∑' P : slice R,
            (volume (P : Set (EuclideanSpace ℝ (Fin d))) / volume Q') ^ θ) ≤
            (volume R / volume Q') ^ θ := by
        intro R hRI
        have hRCh : R ∈ dyadicChildren 𝒮 Q' := hCh_fin.mem_toFinset.mp hRI
        have hR0 : volume R ≠ 0 := (h𝒟.volume_pos (hsp.subset hRCh.1)).ne'
        have hRt : volume R ≠ ∞ := h𝒟.volume_ne_top (hsp.subset hRCh.1)
        have hfactor : (∑' P : slice R,
            (volume (P : Set (EuclideanSpace ℝ (Fin d))) / volume Q') ^ θ) =
            (∑' P : slice R,
              (volume (P : Set (EuclideanSpace ℝ (Fin d))) / volume R) ^ θ) *
              (volume R / volume Q') ^ θ := by
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun P ↦ ?_
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le, ennreal_div_mul_div_cancel hR0 hRt]
        rw [hfactor]
        suffices hle_one : (∑' P : slice R,
            (volume (P : Set (EuclideanSpace ℝ (Fin d))) / volume R) ^ θ) ≤ 1 from
          (mul_le_mul_left hle_one _).trans_eq (one_mul _)
        by_cases hR𝒜 : R ∈ 𝒜'
        · have hslice_eq : slice R = {R} := by
            ext P
            simp only [slice, Set.mem_ofPred_eq, Set.mem_singleton_iff]
            refine ⟨fun ⟨hP𝒜, hPR⟩ ↦ ?_, ?_⟩
            · by_contra hne
              have hdisj := h𝒜'_disj hP𝒜 hR𝒜 hne
              exact (h𝒟.nonempty (hsp.subset (h𝒜'_sub hP𝒜).1)).ne_empty
                (hdisj.eq_bot_of_le hPR)
            · rintro rfl
              exact ⟨hR𝒜, Subset.rfl⟩
          rw [hslice_eq, tsum_singleton _
            (fun S : Set (EuclideanSpace ℝ (Fin d)) ↦ (volume S / volume R) ^ θ),
            ENNReal.div_self hR0 hRt, ENNReal.one_rpow]
        · have hsub_R : slice R ⊆ properDyadicSubcubes 𝒮 R := fun P ⟨hP𝒜, hPR⟩ ↦
            ⟨(h𝒜'_sub hP𝒜).1, ssubset_of_subset_of_ne hPR fun h ↦ hR𝒜 (h ▸ hP𝒜)⟩
          have hRQ'_sc := h𝒟.dyadicScale_strictMono (hsp.subset hRCh.1)
            (hsp.subset hQ') hRCh.2.1
          have hm_lt : (dyadicScale d R - k_min).toNat < m := by omega
          exact (ih (dyadicScale d R - k_min).toNat hm_lt R hRCh.1 (slice R) hsub_R
            (h𝒜'_disj.subset fun _ h ↦ h.1) (fun P h ↦ hk_min' P h.1) le_rfl).trans
            (ENNReal.ofReal_le_one.mpr hγ)
      have hsum_div : ∑ R ∈ I, volume R / volume Q' ≤ ENNReal.ofReal Λ₀ := by
        have hQ'0 : volume Q' ≠ 0 := (h𝒟.volume_pos (hsp.subset hQ')).ne'
        have hQ't : volume Q' ≠ ∞ := h𝒟.volume_ne_top (hsp.subset hQ')
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
        have hsum_vol : ∑ R ∈ I, volume R ≤ ENNReal.ofReal Λ₀ * volume Q' := by
          have hI_sub_ch : (I : Set (Set (EuclideanSpace ℝ (Fin d)))) ⊆ dyadicChildren 𝒮 Q' :=
            fun _ hR ↦ hCh_fin.mem_toFinset.mp hR
          have hdisj_I : (I : Set (Set (EuclideanSpace ℝ (Fin d)))).PairwiseDisjoint id :=
            (pairwiseDisjoint_dyadicChildren h𝒟 hsp.subset Q').subset hI_sub_ch
          have hmeas_sum : ∑ R ∈ I, volume R = volume (⋃ R ∈ I, R) := by
            simpa only [id_eq] using (measure_biUnion_finset hdisj_I fun R hR ↦
              h𝒟.measurableSet (hsp.subset (hCh_fin.mem_toFinset.mp hR).1)).symm
          rw [hmeas_sum]
          have hbiU : (⋃ R ∈ I, R) = ⋃ R ∈ dyadicChildren 𝒮 Q', R := by
            ext x; simp [I]
          rw [hbiU]
          exact hsp.volume_biUnion_dyadicChildren_le h𝒟 hQ'
        calc (∑ R ∈ I, volume R) * (volume Q')⁻¹
          _ ≤ (ENNReal.ofReal Λ₀ * volume Q') * (volume Q')⁻¹ :=
              mul_le_mul_left hsum_vol _
          _ = ENNReal.ofReal Λ₀ := by
              rw [mul_assoc, ENNReal.mul_inv_cancel hQ'0 hQ't, mul_one]
      calc ∑' P : 𝒜', (volume (P : Set (EuclideanSpace ℝ (Fin d))) / volume Q') ^ θ
        _ = ∑' P : ⋃ R ∈ I, slice R,
              (volume (P : Set (EuclideanSpace ℝ (Fin d))) / volume Q') ^ θ := by
            rw [← h𝒜'_union]
        _ ≤ ∑ R ∈ I, ∑' P : slice R,
              (volume (P : Set (EuclideanSpace ℝ (Fin d))) / volume Q') ^ θ :=
            tsum_biUnion_le (fun P ↦ (volume P / volume Q') ^ θ) I slice
        _ ≤ ∑ R ∈ I, (volume R / volume Q') ^ θ := Finset.sum_le_sum hslice_bound
        _ ≤ ENNReal.ofReal γ :=
            finset_sum_rpow_le_card_rpow_mul I hI_card hα_div_nonneg hα_div_lt_one
              hsp.pos.le (fun R ↦ volume R / volume Q') hsum_div
    · rw [Set.not_nonempty_iff_eq_empty.mp h𝒜'_ne]
      simp

end Papers.arxiv_2109_01977
