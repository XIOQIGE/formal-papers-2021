module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Rafail Ostrovsky, Yuval
   Rabani, Leonard J. Schulman, Rakesh Venkat, "A Refined Approximation for Euclidean k-Means",
   arXiv:2107.07358, https://arxiv.org/abs/2107.07358. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for "A Refined Approximation for Euclidean k-Means"

Formalizes Section 1 and Section 1.1 (Preliminaries) of Grandoni, Ostrovsky, Rabani, Schulman,
and Venkat, *A Refined Approximation for Euclidean k-Means* (`arXiv:2107.07358`, `main.tex`).

## Main definitions

* `Papers.arxiv_2107_07358.sqDist`: squared Euclidean distance `c(j, i) = d²(j, i) = ‖j - i‖²`.
* `Papers.arxiv_2107_07358.sqDistToSet`, `kMeansCost`, `optKMeansCost`, `optKMeansCostOn`:
  squared distance to a finite center set, total Euclidean `k`-Means cost, and optimal costs.
* `Papers.arxiv_2107_07358.centroid`, `clusterCost`: center of mass and cluster cost `w_C`.
* `Papers.arxiv_2107_07358.KMeansLPSol`, `LagrangianLPSol`, `FacilityLocationDual`,
  `ClusterKMeansLPSol`: LP relaxations `LP_{k-Means}`, `LP(λ)`, `LP_{FL}(λ)`, `DP_{FL}(λ)`,
  and `LP'_{k-Means}`.
* `Papers.arxiv_2107_07358.IsLMPApprox`: Lagrangian Multiplier Preserving `ρ`-approximation.
* `Papers.arxiv_2107_07358.deltaStar`, `rhoStar`: the optimal refined parameter
  `δ* = (1/2) (2 + ∛(3 - 2√2) + ∛(3 + 2√2))` and approximation factor `ρ* = (1 + √δ*)² < 6.12903`.

## Main results

* `Papers.arxiv_2107_07358.sum_sqDist_eq_clusterCost_add`: parallel-axis / centroid optimality
  identity `∑ j ∈ C, d²(j, x) = w_C + |C| d²(μ_C, x)`.
* `Papers.arxiv_2107_07358.clusterCost_eq_pairwise`:
  `w_C = (1 / (2 |C|)) ∑_{j ∈ C} ∑_{j' ∈ C} d²(j, j')`.
* `Papers.arxiv_2107_07358.weak_duality_fl`, `weak_duality_kmeans`: LP weak duality.
* `Papers.arxiv_2107_07358.refined_balance_eq`, `rhoStar_lt`: exact algebraic identity
  `(δ* / 4) / (δ* / 2 - 1) = ρ*` and strict numerical bound `ρ* < 6.12903`.
-/

public section

namespace Papers.arxiv_2107_07358

open scoped RealInnerProductSpace

/-! ### Squared Euclidean Distance, Centroids, and Cluster Cost -/

section NormedGeometry

variable {E : Type*} [NormedAddCommGroup E]

/-- Squared Euclidean distance `c(x, y) = d²(x, y) = ‖x - y‖²`. -/
@[expose] noncomputable def sqDist (x y : E) : ℝ :=
  ‖x - y‖ ^ 2

/-- Norm-squared formula for `sqDist`. -/
public theorem sqDist_eq_norm_sq (x y : E) : sqDist x y = ‖x - y‖ ^ 2 := rfl

/-- Squared distance from a point to itself is `0`. -/
@[simp]
public theorem sqDist_self (x : E) : sqDist x x = 0 := by
  simp [sqDist]

/-- Symmetry of squared Euclidean distance. -/
public theorem sqDist_comm (x y : E) : sqDist x y = sqDist y x := by
  simp [sqDist, norm_sub_rev]

/-- Nonnegativity of squared Euclidean distance. -/
public theorem sqDist_nonneg (x y : E) : 0 ≤ sqDist x y := by
  exact sq_nonneg _

/-- Squared distance vanishes iff the two points are equal. -/
public theorem sqDist_eq_zero_iff (x y : E) : sqDist x y = 0 ↔ x = y := by
  simp [sqDist, sub_eq_zero]

/-- Squared distance is strictly positive iff the two points are distinct. -/
public theorem sqDist_pos_iff (x y : E) : 0 < sqDist x y ↔ x ≠ y := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨_, hne⟩ hxy
    exact hne (by simp [hxy])
  · intro hne
    exact ⟨sqDist_nonneg x y, fun h => hne ((sqDist_eq_zero_iff x y).mp h.symm)⟩

/-- Square root of squared Euclidean distance equals the norm of the difference. -/
public theorem sqrt_sqDist (x y : E) : Real.sqrt (sqDist x y) = ‖x - y‖ := by
  exact Real.sqrt_sq (norm_nonneg _)

/-- Triangle inequality in squared-distance form: `√c(x, z) ≤ √c(x, y) + √c(y, z)`. -/
public theorem sqrt_sqDist_triangle (x y z : E) :
    Real.sqrt (sqDist x z) ≤ Real.sqrt (sqDist x y) + Real.sqrt (sqDist y z) := by
  rw [sqrt_sqDist, sqrt_sqDist, sqrt_sqDist]
  exact norm_sub_le_norm_sub_add_norm_sub x y z

/-- Relaxed squared triangle inequality: `c(x, z) ≤ 2 c(x, y) + 2 c(y, z)`. -/
public theorem sqDist_triangle_two (x y z : E) :
    sqDist x z ≤ 2 * sqDist x y + 2 * sqDist y z := by
  have htri : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := norm_sub_le_norm_sub_add_norm_sub x y z
  have h1 : ‖x - z‖ ^ 2 ≤ (‖x - y‖ + ‖y - z‖) ^ 2 := by
    nlinarith [norm_nonneg (x - z), norm_nonneg (x - y), norm_nonneg (y - z)]
  have h2 : (‖x - y‖ + ‖y - z‖) ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y - z‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x - y‖ - ‖y - z‖)]
  exact h1.trans h2

/-- Minimum squared distance `c(j, S) = min_{i ∈ S} d²(j, i)` from a point `j` to a nonempty
finite set of centers `S`. Returns `0` on the empty set by totalization convention; all theorems
require `S.Nonempty`. -/
@[expose] noncomputable def sqDistToSet (j : E) (S : Finset E) : ℝ :=
  if hS : S.Nonempty then S.inf' hS (fun i => sqDist j i) else 0

/-- Characterization of `sqDistToSet` on a nonempty finite center set. -/
public theorem sqDistToSet_eq_inf' (j : E) {S : Finset E} (hS : S.Nonempty) :
    sqDistToSet j S = S.inf' hS (fun i => sqDist j i) := by
  simp [sqDistToSet, hS]

/-- On a singleton `{s}`, `sqDistToSet j {s}` equals `sqDist j s`. -/
public theorem sqDistToSet_singleton (j s : E) : sqDistToSet j {s} = sqDist j s := by
  simp [sqDistToSet]

/-- `sqDistToSet j S` is bounded above by `sqDist j i` for any `i ∈ S`. -/
public theorem sqDistToSet_le (j : E) {S : Finset E} {i : E} (hi : i ∈ S) :
    sqDistToSet j S ≤ sqDist j i := by
  have hS : S.Nonempty := ⟨i, hi⟩
  rw [sqDistToSet_eq_inf' j hS]
  exact Finset.inf'_le (fun x => sqDist j x) hi

/-- On a nonempty finite set `S`, `sqDistToSet j S` is attained at some `i ∈ S`. -/
public theorem exists_mem_sqDistToSet_eq (j : E) {S : Finset E} (hS : S.Nonempty) :
    ∃ i ∈ S, sqDistToSet j S = sqDist j i := by
  rw [sqDistToSet_eq_inf' j hS]
  obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' hS (fun x => sqDist j x)
  exact ⟨i, hi, hmin⟩

/-- Nonnegativity of `sqDistToSet`. -/
public theorem sqDistToSet_nonneg (j : E) (S : Finset E) : 0 ≤ sqDistToSet j S := by
  by_cases hS : S.Nonempty
  · rw [sqDistToSet_eq_inf' j hS]
    exact Finset.le_inf' hS _ (fun i _ => sqDist_nonneg j i)
  · simp [sqDistToSet, hS]

/-- Monotonicity (antitonicity) of `sqDistToSet` in the center set. -/
public theorem sqDistToSet_anti (j : E) {S T : Finset E} (hS : S.Nonempty) (hST : S ⊆ T) :
    sqDistToSet j T ≤ sqDistToSet j S := by
  obtain ⟨i, hi, heq⟩ := exists_mem_sqDistToSet_eq j hS
  rw [heq]
  exact sqDistToSet_le j (hST hi)

/-- Lower-bound characterization of `sqDistToSet` on a nonempty finite center set. -/
public theorem le_sqDistToSet_iff (j : E) {S : Finset E} (hS : S.Nonempty) (r : ℝ) :
    r ≤ sqDistToSet j S ↔ ∀ i ∈ S, r ≤ sqDist j i := by
  rw [sqDistToSet_eq_inf' j hS, Finset.le_inf'_iff]

/-- Total Euclidean `k`-Means cost of center set `S` on an indexed demand multiset `(D, p)`. -/
@[expose] noncomputable def indexedKMeansCost {ι : Type*} (D : Finset ι) (p : ι → E)
    (S : Finset E) : ℝ :=
  ∑ j ∈ D, sqDistToSet (p j) S

/-- Sum formula for `indexedKMeansCost`. -/
public theorem indexedKMeansCost_eq_sum {ι : Type*} (D : Finset ι) (p : ι → E) (S : Finset E) :
    indexedKMeansCost D p S = ∑ j ∈ D, sqDistToSet (p j) S := rfl

/-- Total Euclidean `k`-Means cost `∑_{j ∈ D} c(j, S)` of center set `S` on demand set `D`. -/
@[expose] noncomputable def kMeansCost (D S : Finset E) : ℝ :=
  ∑ j ∈ D, sqDistToSet j S

/-- Nonnegativity of `kMeansCost`. -/
public theorem kMeansCost_nonneg (D S : Finset E) : 0 ≤ kMeansCost D S :=
  Finset.sum_nonneg fun j _ => sqDistToSet_nonneg j S

/-- Nonnegativity of `indexedKMeansCost`. -/
public theorem indexedKMeansCost_nonneg {ι : Type*} (D : Finset ι) (p : ι → E) (S : Finset E) :
    0 ≤ indexedKMeansCost D p S :=
  Finset.sum_nonneg fun j _ => sqDistToSet_nonneg (p j) S

/-- Antitonicity of `kMeansCost` in the center set. -/
public theorem kMeansCost_anti (D : Finset E) {S T : Finset E} (hS : S.Nonempty) (hST : S ⊆ T) :
    kMeansCost D T ≤ kMeansCost D S :=
  Finset.sum_le_sum fun j _ => sqDistToSet_anti j hS hST

/-- Optimal Euclidean `k`-Means cost over all nonempty finite center sets `S ⊆ E` with
`|S| ≤ k`. -/
noncomputable def optKMeansCost {ι : Type*} (D : Finset ι) (p : ι → E) (k : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ S : Finset E, S.Nonempty ∧ S.card ≤ k ∧ v = indexedKMeansCost D p S}

/-- Optimal Euclidean `k`-Means cost when centers must be chosen from candidate set `F`. -/
noncomputable def optKMeansCostOn {ι : Type*} (D : Finset ι) (p : ι → E) (F : Finset E)
    (k : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ S : Finset E, S ⊆ F ∧ S.Nonempty ∧ S.card ≤ k ∧ v = indexedKMeansCost D p S}

/-- Any feasible center set upper-bounds `optKMeansCost`. -/
public theorem optKMeansCost_le {ι : Type*} (D : Finset ι) (p : ι → E) {k : ℕ}
    {S : Finset E} (hS : S.Nonempty) (hcard : S.card ≤ k) :
    optKMeansCost D p k ≤ indexedKMeansCost D p S := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro v ⟨T, _, _, rfl⟩
    exact indexedKMeansCost_nonneg D p T
  · exact ⟨S, hS, hcard, rfl⟩

/-- Any uniform lower bound over all feasible center sets lower-bounds `optKMeansCost`. -/
public theorem le_optKMeansCost {ι : Type*} (D : Finset ι) (p : ι → E) {k : ℕ} (hk : 1 ≤ k)
    {M : ℝ} (hM : ∀ S : Finset E, S.Nonempty → S.card ≤ k → M ≤ indexedKMeansCost D p S) :
    M ≤ optKMeansCost D p k := by
  apply le_csInf
  · refine ⟨indexedKMeansCost D p {0}, {0}, Finset.singleton_nonempty 0, ?_, rfl⟩
    simpa using hk
  · rintro v ⟨S, hS, hcard, rfl⟩
    exact hM S hS hcard

/-- Nonnegativity of `optKMeansCost` for `1 ≤ k`. -/
public theorem optKMeansCost_nonneg {ι : Type*} (D : Finset ι) (p : ι → E) {k : ℕ}
    (hk : 1 ≤ k) : 0 ≤ optKMeansCost D p k :=
  le_optKMeansCost D p hk fun S _ _ => indexedKMeansCost_nonneg D p S

/-- Any feasible candidate subset upper-bounds `optKMeansCostOn`. -/
public theorem optKMeansCostOn_le {ι : Type*} (D : Finset ι) (p : ι → E) {F : Finset E} {k : ℕ}
    {S : Finset E} (hSF : S ⊆ F) (hS : S.Nonempty) (hcard : S.card ≤ k) :
    optKMeansCostOn D p F k ≤ indexedKMeansCost D p S := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro v ⟨T, _, _, _, rfl⟩
    exact indexedKMeansCost_nonneg D p T
  · exact ⟨S, hSF, hS, hcard, rfl⟩

/-- Any uniform lower bound over candidate subsets lower-bounds `optKMeansCostOn`. -/
public theorem le_optKMeansCostOn {ι : Type*} (D : Finset ι) (p : ι → E) {F : Finset E}
    (hF : F.Nonempty) {k : ℕ} (hk : 1 ≤ k) {M : ℝ}
    (hM : ∀ S : Finset E, S ⊆ F → S.Nonempty → S.card ≤ k → M ≤ indexedKMeansCost D p S) :
    M ≤ optKMeansCostOn D p F k := by
  obtain ⟨f₀, hf₀⟩ := hF
  apply le_csInf
  · refine ⟨indexedKMeansCost D p {f₀}, {f₀}, Finset.singleton_subset_iff.mpr hf₀,
      Finset.singleton_nonempty f₀, ?_, rfl⟩
    simpa using hk
  · rintro v ⟨S, hSF, hS, hcard, rfl⟩
    exact hM S hSF hS hcard

/-- Restricting candidate centers to `F` cannot decrease optimal `k`-Means cost. -/
public theorem optKMeansCost_le_optKMeansCostOn {ι : Type*} (D : Finset ι) (p : ι → E)
    {F : Finset E} (hF : F.Nonempty) {k : ℕ} (hk : 1 ≤ k) :
    optKMeansCost D p k ≤ optKMeansCostOn D p F k :=
  le_optKMeansCostOn D p hF hk fun _ _ hS hcard => optKMeansCost_le D p hS hcard

/-- Since `F` is finite, `optKMeansCostOn` is attained by some optimal `S ⊆ F`. -/
public theorem exists_opt_kMeansCostOn {ι : Type*} (D : Finset ι) (p : ι → E) {F : Finset E}
    (hF : F.Nonempty) {k : ℕ} (hk : 1 ≤ k) :
    ∃ S : Finset E, S ⊆ F ∧ S.Nonempty ∧ S.card ≤ k ∧
      indexedKMeansCost D p S = optKMeansCostOn D p F k := by
  let cands : Finset (Finset E) := F.powerset.filter (fun S => S.Nonempty ∧ S.card ≤ k)
  rcases hF with ⟨f₀, hf₀⟩
  have hFne : F.Nonempty := ⟨f₀, hf₀⟩
  have hcands : cands.Nonempty := by
    refine ⟨{f₀}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.singleton_subset_iff.mpr hf₀), Finset.singleton_nonempty f₀, ?_⟩⟩
    simpa using hk
  obtain ⟨S, hSmem, hSmin⟩ :=
    Finset.exists_min_image cands (fun S => indexedKMeansCost D p S) hcands
  obtain ⟨hSpow, hSne, hScard⟩ := Finset.mem_filter.mp hSmem
  have hSF : S ⊆ F := Finset.mem_powerset.mp hSpow
  refine ⟨S, hSF, hSne, hScard, le_antisymm ?_ (optKMeansCostOn_le D p hSF hSne hScard)⟩
  exact le_optKMeansCostOn D p hFne hk fun T hTF hTne hTcard =>
    hSmin T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTF, hTne, hTcard⟩)

end NormedGeometry

section InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Center of mass (centroid) `μ_C = (1 / |C|) ∑_{j ∈ C} p j` of an indexed finite cluster. -/
@[expose] noncomputable def indexedCentroid {ι : Type*} (C : Finset ι) (p : ι → E) : E :=
  ((C.card : ℝ)⁻¹) • ∑ j ∈ C, p j

/-- Formula for `indexedCentroid` as scaled sum. -/
public theorem indexedCentroid_eq_inv_smul {ι : Type*} (C : Finset ι) (p : ι → E) :
    indexedCentroid C p = ((C.card : ℝ)⁻¹) • ∑ j ∈ C, p j := rfl

/-- Center of mass of a finite set of points `C ⊆ E`. -/
@[expose] noncomputable def centroid (C : Finset E) : E :=
  indexedCentroid C id

/-- `centroid C` equals `indexedCentroid C id`. -/
public theorem centroid_eq_indexedCentroid (C : Finset E) : centroid C = indexedCentroid C id := rfl

/-- Cost of an indexed cluster `C`: `∑_{j ∈ C} d²(p j, μ_C)`. -/
@[expose] noncomputable def indexedClusterCost {ι : Type*} (C : Finset ι) (p : ι → E) : ℝ :=
  ∑ j ∈ C, sqDist (p j) (indexedCentroid C p)

/-- Sum formula for `indexedClusterCost`. -/
public theorem indexedClusterCost_eq_sum {ι : Type*} (C : Finset ι) (p : ι → E) :
    indexedClusterCost C p = ∑ j ∈ C, sqDist (p j) (indexedCentroid C p) := rfl

/-- Cost `w_C` of a finite cluster `C ⊆ E`: `∑_{j ∈ C} d²(j, μ_C)`. -/
@[expose] noncomputable def clusterCost (C : Finset E) : ℝ :=
  indexedClusterCost C id

/-- `clusterCost C` equals `indexedClusterCost C id`. -/
public theorem clusterCost_eq_indexedClusterCost (C : Finset E) :
    clusterCost C = indexedClusterCost C id := rfl

/-- Parallel-axis (bias-variance) identity for indexed finite clusters in any real inner product
space: `∑_{j ∈ C} d²(p j, x) = ∑_{j ∈ C} d²(p j, μ_C) + |C| d²(μ_C, x)`. -/
public theorem sum_sqDist_eq_indexedClusterCost_add {ι : Type*} (C : Finset ι) (hC : C.Nonempty)
    (p : ι → E) (x : E) :
    ∑ j ∈ C, sqDist (p j) x =
      indexedClusterCost C p + (C.card : ℝ) * sqDist (indexedCentroid C p) x := by
  set μ := indexedCentroid C p
  have hcard : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hC)
  have hsum_zero : ∑ j ∈ C, (p j - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    simp only [μ, indexedCentroid, smul_smul, mul_inv_cancel₀ hcard, one_smul, sub_self]
  have hinner : ∑ j ∈ C, ⟪p j - μ, μ - x⟫ = 0 := by
    rw [← sum_inner, hsum_zero, inner_zero_left]
  have hexpand : ∀ j ∈ C,
      sqDist (p j) x = sqDist (p j) μ + 2 * ⟪p j - μ, μ - x⟫ + sqDist μ x := by
    intro j _
    unfold sqDist
    have heq : p j - x = (p j - μ) + (μ - x) := by abel
    rw [heq, norm_add_sq_real]
  calc ∑ j ∈ C, sqDist (p j) x
      = ∑ j ∈ C, (sqDist (p j) μ + 2 * ⟪p j - μ, μ - x⟫ + sqDist μ x) :=
          Finset.sum_congr rfl hexpand
    _ = (∑ j ∈ C, sqDist (p j) μ) + 2 * (∑ j ∈ C, ⟪p j - μ, μ - x⟫) +
          ∑ _j ∈ C, sqDist μ x := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = indexedClusterCost C p + (C.card : ℝ) * sqDist μ x := by
          rw [hinner, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          rfl

/-- Parallel-axis identity for a finite point set `C ⊆ E`. -/
public theorem sum_sqDist_eq_clusterCost_add (C : Finset E) (hC : C.Nonempty) (x : E) :
    ∑ j ∈ C, sqDist j x = clusterCost C + (C.card : ℝ) * sqDist (centroid C) x :=
  sum_sqDist_eq_indexedClusterCost_add C hC id x

/-- Centroid optimality: the center of mass minimizes the sum of squared distances. -/
public theorem indexedClusterCost_le_sum_sqDist {ι : Type*} (C : Finset ι) (hC : C.Nonempty)
    (p : ι → E) (x : E) :
    indexedClusterCost C p ≤ ∑ j ∈ C, sqDist (p j) x := by
  rw [sum_sqDist_eq_indexedClusterCost_add C hC p x]
  have hnn : 0 ≤ (C.card : ℝ) * sqDist (indexedCentroid C p) x :=
    mul_nonneg (Nat.cast_nonneg _) (sqDist_nonneg _ _)
  linarith

/-- Centroid optimality for a finite point set `C ⊆ E`. -/
public theorem clusterCost_le_sum_sqDist (C : Finset E) (hC : C.Nonempty) (x : E) :
    clusterCost C ≤ ∑ j ∈ C, sqDist j x :=
  indexedClusterCost_le_sum_sqDist C hC id x

/-- Pairwise squared-distance identity (`main.tex:120`, `main.tex:231`):
`w_C = (1 / (2 |C|)) ∑_{j ∈ C} ∑_{j' ∈ C} d²(p j, p j')`. -/
public theorem indexedClusterCost_eq_pairwise {ι : Type*} (C : Finset ι) (hC : C.Nonempty)
    (p : ι → E) :
    indexedClusterCost C p =
      (1 / (2 * (C.card : ℝ))) * ∑ j ∈ C, ∑ j' ∈ C, sqDist (p j) (p j') := by
  have hcard : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hC)
  have hdouble :
      ∑ j ∈ C, ∑ j' ∈ C, sqDist (p j) (p j') =
        2 * (C.card : ℝ) * indexedClusterCost C p := by
    have h1 : ∀ j' ∈ C,
        ∑ j ∈ C, sqDist (p j) (p j') =
          indexedClusterCost C p + (C.card : ℝ) * sqDist (indexedCentroid C p) (p j') := by
      intro j' _
      exact sum_sqDist_eq_indexedClusterCost_add C hC p (p j')
    calc ∑ j ∈ C, ∑ j' ∈ C, sqDist (p j) (p j')
        = ∑ j' ∈ C, ∑ j ∈ C, sqDist (p j) (p j') := Finset.sum_comm
      _ = ∑ j' ∈ C,
            (indexedClusterCost C p + (C.card : ℝ) * sqDist (indexedCentroid C p) (p j')) :=
            Finset.sum_congr rfl h1
      _ = (∑ _j' ∈ C, indexedClusterCost C p) +
            (C.card : ℝ) * ∑ j' ∈ C, sqDist (p j') (indexedCentroid C p) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 2
            exact Finset.sum_congr rfl fun j' _ => sqDist_comm _ _
      _ = (C.card : ℝ) * indexedClusterCost C p + (C.card : ℝ) * indexedClusterCost C p := by
            rw [Finset.sum_const, nsmul_eq_mul]
            rfl
      _ = 2 * (C.card : ℝ) * indexedClusterCost C p := by ring
  rw [hdouble]
  field_simp [hcard]

/-- Pairwise squared-distance identity for a finite point set `C ⊆ E`. -/
public theorem clusterCost_eq_pairwise (C : Finset E) (hC : C.Nonempty) :
    clusterCost C = (1 / (2 * (C.card : ℝ))) * ∑ j ∈ C, ∑ j' ∈ C, sqDist j j' :=
  indexedClusterCost_eq_pairwise C hC id

/-- Nonnegativity of `indexedClusterCost`. -/
public theorem indexedClusterCost_nonneg {ι : Type*} (C : Finset ι) (p : ι → E) :
    0 ≤ indexedClusterCost C p :=
  Finset.sum_nonneg fun _ _ => sqDist_nonneg _ _

/-- Nonnegativity of `clusterCost`. -/
public theorem clusterCost_nonneg (C : Finset E) : 0 ≤ clusterCost C :=
  indexedClusterCost_nonneg C id

/-- A singleton cluster has cost `0`. -/
public theorem clusterCost_singleton (x : E) : clusterCost {x} = 0 := by
  simp [clusterCost, indexedClusterCost, indexedCentroid, sqDist]

/-- Pair cluster cost: `w_{x, y} = d²(x, y) / 2` for `x ≠ y`. -/
public theorem clusterCost_pair [DecidableEq E] {x y : E} (hxy : x ≠ y) :
    clusterCost {x, y} = sqDist x y / 2 := by
  rw [clusterCost_eq_pairwise {x, y} (Finset.insert_nonempty x {y})]
  simp [Finset.card_pair hxy, Finset.sum_pair hxy, sqDist_self, sqDist_comm y x]
  ring

end InnerProductGeometry

/-! ### Linear Programming Relaxations (`LP_{k-Means}`, `LP(λ)`, `LP_{FL}(λ)`, `DP_{FL}(λ)`,
`LP'_{k-Means}`) -/

section LinearPrograms

variable {ιF ιD : Type*}

/-- Feasible fractional solution to the standard `k`-Means LP relaxation `LP_{k-Means}`
(`main.tex:146-152`) on facility index set `F`, demand index set `D`, cost matrix `c`, and
budget `k`. -/
@[ext]
public structure KMeansLPSol (F : Finset ιF) (D : Finset ιD) (k : ℕ) where
  /-- Assignment variables `x_{ij} ≥ 0`. -/
  x : ιF → ιD → ℝ
  /-- Facility-opening variables `y_i ≥ 0`. -/
  y : ιF → ℝ
  /-- Nonnegativity of `x_{ij}`. -/
  x_nonneg : ∀ i ∈ F, ∀ j ∈ D, 0 ≤ x i j
  /-- Nonnegativity of `y_i`. -/
  y_nonneg : ∀ i ∈ F, 0 ≤ y i
  /-- Every demand is fractionally assigned: `∑_{i ∈ F} x_{ij} ≥ 1`. -/
  assign_ge_one : ∀ j ∈ D, 1 ≤ ∑ i ∈ F, x i j
  /-- Demand can only be assigned to open facilities: `x_{ij} ≤ y_i`. -/
  x_le_y : ∀ i ∈ F, ∀ j ∈ D, x i j ≤ y i
  /-- Budget constraint: `∑_{i ∈ F} y_i ≤ k`. -/
  sum_y_le : ∑ i ∈ F, y i ≤ (k : ℝ)

/-- Objective value `∑_{i ∈ F, j ∈ D} x_{ij} c(j, i)` of a solution to `LP_{k-Means}`. -/
@[expose] public def KMeansLPSol.obj {F : Finset ιF} {D : Finset ιD} {k : ℕ}
    (c : ιD → ιF → ℝ) (sol : KMeansLPSol F D k) : ℝ :=
  ∑ i ∈ F, ∑ j ∈ D, sol.x i j * c j i

/-- Sum formula for `KMeansLPSol.obj`. -/
public theorem KMeansLPSol.obj_eq_sum {F : Finset ιF} {D : Finset ιD} {k : ℕ}
    (c : ιD → ιF → ℝ) (sol : KMeansLPSol F D k) :
    sol.obj c = ∑ i ∈ F, ∑ j ∈ D, sol.x i j * c j i := rfl

/-- Optimal fractional value of `LP_{k-Means}`. -/
noncomputable def optKMeansLP (F : Finset ιF) (D : Finset ιD) (c : ιD → ιF → ℝ) (k : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ sol : KMeansLPSol F D k, v = sol.obj c}

/-- Any feasible solution to `LP_{k-Means}` upper-bounds `optKMeansLP` when costs are
nonnegative. -/
public theorem optKMeansLP_le {F : Finset ιF} {D : Finset ιD} {c : ιD → ιF → ℝ} {k : ℕ}
    (hc : ∀ j ∈ D, ∀ i ∈ F, 0 ≤ c j i) (sol : KMeansLPSol F D k) :
    optKMeansLP F D c k ≤ sol.obj c := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro v ⟨s, rfl⟩
    unfold KMeansLPSol.obj
    exact Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (s.x_nonneg i hi j hj) (hc j hj i hi)
  · exact ⟨sol, rfl⟩

/-- Any uniform lower bound over all feasible `LP_{k-Means}` solutions lower-bounds `optKMeansLP`
(assuming `F.Nonempty` and `1 ≤ k` so the LP is feasible). -/
public theorem le_optKMeansLP {F : Finset ιF} (hF : F.Nonempty) {D : Finset ιD} {c : ιD → ιF → ℝ}
    {k : ℕ} (hk : 1 ≤ k) {M : ℝ} (hM : ∀ sol : KMeansLPSol F D k, M ≤ sol.obj c) :
    M ≤ optKMeansLP F D c k := by
  obtain ⟨i₀, hi₀⟩ := hF
  classical
  let sol₀ : KMeansLPSol F D k :=
    { x := fun i _ => if i = i₀ then 1 else 0
      y := fun i => if i = i₀ then 1 else 0
      x_nonneg := fun _ _ _ _ => by split_ifs <;> norm_num
      y_nonneg := fun _ _ => by split_ifs <;> norm_num
      assign_ge_one := fun _ _ => by simp [hi₀]
      x_le_y := fun _ _ _ _ => le_rfl
      sum_y_le := by
        simp only [Finset.sum_ite_eq', hi₀, ↓reduceIte]
        exact_mod_cast hk }
  apply le_csInf
  · exact ⟨sol₀.obj c, sol₀, rfl⟩
  · rintro v ⟨sol, rfl⟩
    exact hM sol

/-- Feasible fractional solution to the Facility Location LP relaxation `LP_{FL}(λ)`
(`main.tex:157-167`, dropping the budget constraint `∑ y_i ≤ k`). -/
@[ext]
public structure FacilityLocationLPSol (F : Finset ιF) (D : Finset ιD) where
  /-- Assignment variables `x_{ij} ≥ 0`. -/
  x : ιF → ιD → ℝ
  /-- Facility-opening variables `y_i ≥ 0`. -/
  y : ιF → ℝ
  /-- Nonnegativity of `x_{ij}`. -/
  x_nonneg : ∀ i ∈ F, ∀ j ∈ D, 0 ≤ x i j
  /-- Nonnegativity of `y_i`. -/
  y_nonneg : ∀ i ∈ F, 0 ≤ y i
  /-- Every demand is fractionally assigned: `∑_{i ∈ F} x_{ij} ≥ 1`. -/
  assign_ge_one : ∀ j ∈ D, 1 ≤ ∑ i ∈ F, x i j
  /-- Demand can only be assigned to open facilities: `x_{ij} ≤ y_i`. -/
  x_le_y : ∀ i ∈ F, ∀ j ∈ D, x i j ≤ y i

/-- Objective value `∑_{i ∈ F, j ∈ D} x_{ij} c(j, i) + λ ∑_{i ∈ F} y_i` of `LP_{FL}(λ)`. -/
@[expose] public def FacilityLocationLPSol.obj {F : Finset ιF} {D : Finset ιD}
    (c : ιD → ιF → ℝ) (lam : ℝ) (sol : FacilityLocationLPSol F D) : ℝ :=
  (∑ i ∈ F, ∑ j ∈ D, sol.x i j * c j i) + lam * ∑ i ∈ F, sol.y i

/-- Sum formula for `FacilityLocationLPSol.obj`. -/
public theorem FacilityLocationLPSol.obj_eq_sum {F : Finset ιF} {D : Finset ιD}
    (c : ιD → ιF → ℝ) (lam : ℝ) (sol : FacilityLocationLPSol F D) :
    sol.obj c lam = (∑ i ∈ F, ∑ j ∈ D, sol.x i j * c j i) + lam * ∑ i ∈ F, sol.y i := rfl

/-- Optimal value `OPT(λ)` of `LP_{FL}(λ)`. -/
noncomputable def optFacilityLocationLP (F : Finset ιF) (D : Finset ιD) (c : ιD → ιF → ℝ)
    (lam : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ sol : FacilityLocationLPSol F D, v = sol.obj c lam}

/-- Any feasible solution to `LP_{FL}(λ)` upper-bounds `optFacilityLocationLP` when `c ≥ 0` and
`λ ≥ 0`. -/
public theorem optFacilityLocationLP_le {F : Finset ιF} {D : Finset ιD} {c : ιD → ιF → ℝ}
    {lam : ℝ} (hc : ∀ j ∈ D, ∀ i ∈ F, 0 ≤ c j i) (hlam : 0 ≤ lam)
    (sol : FacilityLocationLPSol F D) :
    optFacilityLocationLP F D c lam ≤ sol.obj c lam := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro v ⟨s, rfl⟩
    unfold FacilityLocationLPSol.obj
    exact add_nonneg
      (Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
        mul_nonneg (s.x_nonneg i hi j hj) (hc j hj i hi))
      (mul_nonneg hlam (Finset.sum_nonneg fun i hi => s.y_nonneg i hi))
  · exact ⟨sol, rfl⟩

/-- Every feasible `LP_{k-Means}` solution is also feasible for `LP_{FL}(λ)`. -/
public def KMeansLPSol.toFacilityLocation {F : Finset ιF} {D : Finset ιD} {k : ℕ}
    (sol : KMeansLPSol F D k) : FacilityLocationLPSol F D where
  x := sol.x
  y := sol.y
  x_nonneg := sol.x_nonneg
  y_nonneg := sol.y_nonneg
  assign_ge_one := sol.assign_ge_one
  x_le_y := sol.x_le_y

/-- Feasible solution to the dual Facility Location LP `DP_{FL}(λ)` (`main.tex:162-167`). -/
@[ext]
public structure FacilityLocationDual (F : Finset ιF) (D : Finset ιD) (c : ιD → ιF → ℝ)
    (lam : ℝ) where
  /-- Dual variables `α_j ≥ 0`. -/
  alpha : ιD → ℝ
  /-- Nonnegativity of `α_j`. -/
  alpha_nonneg : ∀ j ∈ D, 0 ≤ alpha j
  /-- Dual facility constraint `∑_{j ∈ D} max(0, α_j - c(j, i)) ≤ λ` (`main.tex:164`). -/
  dual_le : ∀ i ∈ F, ∑ j ∈ D, max 0 (alpha j - c j i) ≤ lam

/-- Objective value `∑_{j ∈ D} α_j` of `DP_{FL}(λ)`. -/
@[expose] public def FacilityLocationDual.obj {F : Finset ιF} {D : Finset ιD}
    {c : ιD → ιF → ℝ} {lam : ℝ} (dual : FacilityLocationDual F D c lam) : ℝ :=
  ∑ j ∈ D, dual.alpha j

/-- Sum formula for `FacilityLocationDual.obj`. -/
public theorem FacilityLocationDual.obj_eq_sum {F : Finset ιF} {D : Finset ιD}
    {c : ιD → ιF → ℝ} {lam : ℝ} (dual : FacilityLocationDual F D c lam) :
    dual.obj = ∑ j ∈ D, dual.alpha j := rfl

/-- Weak duality between `DP_{FL}(λ)` and `LP_{FL}(λ)`: for any dual feasible `α` and primal
feasible `(x, y)` (with `c ≥ 0`), `∑_j α_j ≤ ∑_{i, j} x_{ij} c(j, i) + λ ∑_i y_i`. -/
public theorem weak_duality_fl {F : Finset ιF} {D : Finset ιD} {c : ιD → ιF → ℝ} {lam : ℝ}
    (sol : FacilityLocationLPSol F D) (dual : FacilityLocationDual F D c lam) :
    dual.obj ≤ sol.obj c lam := by
  unfold FacilityLocationDual.obj FacilityLocationLPSol.obj
  have h1 : ∑ j ∈ D, dual.alpha j ≤ ∑ j ∈ D, (∑ i ∈ F, sol.x i j) * dual.alpha j := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hα := dual.alpha_nonneg j hj
    have hsum := sol.assign_ge_one j hj
    nlinarith
  have h2 : ∑ j ∈ D, (∑ i ∈ F, sol.x i j) * dual.alpha j =
      (∑ i ∈ F, ∑ j ∈ D, sol.x i j * c j i) +
        ∑ i ∈ F, ∑ j ∈ D, sol.x i j * (dual.alpha j - c j i) := by
    calc ∑ j ∈ D, (∑ i ∈ F, sol.x i j) * dual.alpha j
        = ∑ j ∈ D, ∑ i ∈ F, sol.x i j * dual.alpha j := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_mul F _ _
      _ = ∑ i ∈ F, ∑ j ∈ D, sol.x i j * dual.alpha j := Finset.sum_comm
      _ = ∑ i ∈ F, ∑ j ∈ D, (sol.x i j * c j i + sol.x i j * (dual.alpha j - c j i)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ i ∈ F, ∑ j ∈ D, sol.x i j * c j i) +
            ∑ i ∈ F, ∑ j ∈ D, sol.x i j * (dual.alpha j - c j i) := by
            simp only [Finset.sum_add_distrib]
  have h3 : ∑ i ∈ F, ∑ j ∈ D, sol.x i j * (dual.alpha j - c j i) ≤
      lam * ∑ i ∈ F, sol.y i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hstep1 : ∑ j ∈ D, sol.x i j * (dual.alpha j - c j i) ≤
        ∑ j ∈ D, sol.y i * max 0 (dual.alpha j - c j i) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hx0 := sol.x_nonneg i hi j hj
      have hxy := sol.x_le_y i hi j hj
      have hm0 : 0 ≤ max 0 (dual.alpha j - c j i) := le_max_left _ _
      have hm1 : dual.alpha j - c j i ≤ max 0 (dual.alpha j - c j i) := le_max_right _ _
      calc sol.x i j * (dual.alpha j - c j i)
          ≤ sol.x i j * max 0 (dual.alpha j - c j i) := mul_le_mul_of_nonneg_left hm1 hx0
        _ ≤ sol.y i * max 0 (dual.alpha j - c j i) := mul_le_mul_of_nonneg_right hxy hm0
    have hstep2 : ∑ j ∈ D, sol.y i * max 0 (dual.alpha j - c j i) ≤ lam * sol.y i := by
      rw [← Finset.mul_sum, mul_comm lam]
      exact mul_le_mul_of_nonneg_left (dual.dual_le i hi) (sol.y_nonneg i hi)
    exact hstep1.trans hstep2
  linarith

/-- Weak duality for `LP_{k-Means}` via the Lagrangian dual `DP(λ)`:
`∑_{j ∈ D} α_j - λ k ≤ sol.obj c` for `λ ≥ 0`. -/
public theorem weak_duality_kmeans {F : Finset ιF} {D : Finset ιD} {c : ιD → ιF → ℝ} {k : ℕ}
    {lam : ℝ} (hlam : 0 ≤ lam) (sol : KMeansLPSol F D k)
    (dual : FacilityLocationDual F D c lam) :
    dual.obj - lam * (k : ℝ) ≤ sol.obj c := by
  have hfl := weak_duality_fl sol.toFacilityLocation dual
  unfold FacilityLocationLPSol.obj KMeansLPSol.toFacilityLocation at hfl
  have hbound : lam * ∑ i ∈ F, sol.y i ≤ lam * (k : ℝ) :=
    mul_le_mul_of_nonneg_left sol.sum_y_le hlam
  unfold KMeansLPSol.obj
  linarith

/-- Dual lower bound on `optFacilityLocationLP` (assuming `F.Nonempty` so primal is feasible). -/
public theorem dual_le_optFacilityLocationLP {F : Finset ιF} (hF : F.Nonempty) {D : Finset ιD}
    {c : ιD → ιF → ℝ} {lam : ℝ} (dual : FacilityLocationDual F D c lam) :
    dual.obj ≤ optFacilityLocationLP F D c lam := by
  obtain ⟨i₀, hi₀⟩ := hF
  classical
  let sol₀ : FacilityLocationLPSol F D :=
    { x := fun i _ => if i = i₀ then 1 else 0
      y := fun i => if i = i₀ then 1 else 0
      x_nonneg := fun i _ _ _ => by split_ifs <;> norm_num
      y_nonneg := fun i _ => by split_ifs <;> norm_num
      assign_ge_one := fun _ _ => by simp [hi₀]
      x_le_y := fun i _ _ _ => le_rfl }
  apply le_csInf
  · exact ⟨sol₀.obj c lam, sol₀, rfl⟩
  · rintro v ⟨sol, rfl⟩
    exact weak_duality_fl sol dual

/-- Dual lower bound on `optKMeansLP` (assuming `F.Nonempty` and `1 ≤ k`). -/
public theorem dual_sub_le_optKMeansLP {F : Finset ιF} (hF : F.Nonempty) {D : Finset ιD}
    {c : ιD → ιF → ℝ} {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    (dual : FacilityLocationDual F D c lam) :
    dual.obj - lam * (k : ℝ) ≤ optKMeansLP F D c k := by
  obtain ⟨i₀, hi₀⟩ := hF
  classical
  let sol₀ : KMeansLPSol F D k :=
    { x := fun i _ => if i = i₀ then 1 else 0
      y := fun i => if i = i₀ then 1 else 0
      x_nonneg := fun i _ _ _ => by split_ifs <;> norm_num
      y_nonneg := fun i _ => by split_ifs <;> norm_num
      assign_ge_one := fun _ _ => by simp [hi₀]
      x_le_y := fun i _ _ _ => le_rfl
      sum_y_le := by
        simp only [Finset.sum_ite_eq', hi₀, ↓reduceIte]
        exact_mod_cast hk }
  apply le_csInf
  · exact ⟨sol₀.obj c, sol₀, rfl⟩
  · rintro v ⟨sol, rfl⟩
    exact weak_duality_kmeans hlam sol dual

/-- Every integral center subset `S ⊆ F` with `S.Nonempty` and `|S| ≤ k` yields a feasible
solution to `LP_{k-Means}` of the same objective value. -/
public theorem optKMeansLP_le_indexedKMeansCost {E : Type*} [NormedAddCommGroup E]
    [DecidableEq E] {ιF ιD : Type*}
    (F : Finset ιF) (D : Finset ιD) (f : ιF → E) (p : ιD → E) {k : ℕ}
    {S : Finset ιF} (hSF : S ⊆ F) (hSne : S.Nonempty) (hScard : S.card ≤ k) :
    optKMeansLP F D (fun j i => sqDist (p j) (f i)) k ≤
      indexedKMeansCost D p (S.image f) := by
  classical
  have hchoice : ∀ j ∈ D, ∃ i ∈ S, sqDistToSet (p j) (S.image f) = sqDist (p j) (f i) := by
    intro j _
    obtain ⟨y, hy, heq⟩ := exists_mem_sqDistToSet_eq (p j) (hSne.image f)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨i, hi, heq⟩
  let assign : ιD → ιF := fun j =>
    if hj : j ∈ D then (hchoice j hj).choose else hSne.choose
  have hassign_mem : ∀ j ∈ D, assign j ∈ S := by
    intro j hj
    simp only [assign, hj, ↓reduceDIte]
    exact (hchoice j hj).choose_spec.1
  have hassign_eq : ∀ j ∈ D, sqDist (p j) (f (assign j)) = sqDistToSet (p j) (S.image f) := by
    intro j hj
    simp only [assign, hj, ↓reduceDIte]
    exact (hchoice j hj).choose_spec.2.symm
  let sol : KMeansLPSol F D k :=
    { x := fun i j => if i = assign j then 1 else 0
      y := fun i => if i ∈ S then 1 else 0
      x_nonneg := fun _ _ _ _ => by split_ifs <;> norm_num
      y_nonneg := fun _ _ => by split_ifs <;> norm_num
      assign_ge_one := fun j hj => by
        have hmem : assign j ∈ F := hSF (hassign_mem j hj)
        simp [hmem]
      x_le_y := fun i _ j hj => by
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (h1 ▸ hassign_mem j hj) h2
        · norm_num
        · exact le_rfl
      sum_y_le := by
        have : ∑ i ∈ F, (if i ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSF, Finset.sum_const, nsmul_eq_mul,
            mul_one]
        rw [this]
        exact_mod_cast hScard }
  have hobj : sol.obj (fun j i => sqDist (p j) (f i)) = indexedKMeansCost D p (S.image f) := by
    unfold KMeansLPSol.obj indexedKMeansCost
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hmem : assign j ∈ F := hSF (hassign_mem j hj)
    have hsum : ∑ i ∈ F, (if i = assign j then (1 : ℝ) else 0) * sqDist (p j) (f i) =
        sqDist (p j) (f (assign j)) := by
      simp [hmem]
    rw [hsum, hassign_eq j hj]
  rw [← hobj]
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro v ⟨s, rfl⟩
    unfold KMeansLPSol.obj
    exact Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (s.x_nonneg i hi j hj) (sqDist_nonneg _ _)
  · exact ⟨sol, rfl⟩

/-- Lagrangian Multiplier Preserving (LMP) `ρ`-approximation condition (`main.tex:169-173`):
`∑_{j ∈ D} c(j, S) ≤ ρ * (OPT(λ) - λ |S|)`. -/
@[expose] public def IsLMPApprox {E : Type*} [NormedAddCommGroup E] [DecidableEq E]
    {ιF ιD : Type*} (F : Finset ιF) (D : Finset ιD) (f : ιF → E) (p : ιD → E)
    (lam ρ : ℝ) (S : Finset ιF) : Prop :=
  indexedKMeansCost D p (S.image f) ≤
    ρ * (optFacilityLocationLP F D (fun j i => sqDist (p j) (f i)) lam - lam * (S.card : ℝ))

/-- Characterization of `IsLMPApprox`. -/
public theorem isLMPApprox_iff {E : Type*} [NormedAddCommGroup E] [DecidableEq E]
    {ιF ιD : Type*} (F : Finset ιF) (D : Finset ιD) (f : ιF → E) (p : ιD → E)
    (lam ρ : ℝ) (S : Finset ιF) :
    IsLMPApprox F D f p lam ρ S ↔
      indexedKMeansCost D p (S.image f) ≤
        ρ * (optFacilityLocationLP F D (fun j i => sqDist (p j) (f i)) lam - lam * (S.card : ℝ)) :=
  Iff.rfl

/-- Feasible solution to the cluster-based LP relaxation `LP'_{k-Means}` (`main.tex:384-390`). -/
@[ext]
public structure ClusterKMeansLPSol {E : Type*} [DecidableEq E] (D : Finset E) (k : ℕ) where
  /-- Cluster weight variables `x_C ≥ 0` over nonempty subsets `C ⊆ D`. -/
  x : Finset E → ℝ
  /-- Nonnegativity: `x_C ≥ 0`. -/
  x_nonneg : ∀ C ∈ D.powerset, 0 ≤ x C
  /-- Covering constraint: `∑_{C ⊆ D, j ∈ C} x_C ≥ 1` for every `j ∈ D`. -/
  cover_ge_one : ∀ j ∈ D, 1 ≤ ∑ C ∈ D.powerset.filter (fun C => j ∈ C), x C
  /-- Budget constraint: `∑_{C ⊆ D} x_C ≤ k`. -/
  sum_x_le : ∑ C ∈ D.powerset, x C ≤ (k : ℝ)

/-- Objective value `∑_{C ⊆ D} w_C x_C` of a solution to `LP'_{k-Means}`. -/
@[expose] noncomputable def ClusterKMeansLPSol.obj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq E] {D : Finset E} {k : ℕ}
    (sol : ClusterKMeansLPSol D k) : ℝ :=
  ∑ C ∈ D.powerset, clusterCost C * sol.x C

/-- Sum formula for `ClusterKMeansLPSol.obj`. -/
public theorem ClusterKMeansLPSol.obj_eq_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq E] {D : Finset E} {k : ℕ}
    (sol : ClusterKMeansLPSol D k) :
    sol.obj = ∑ C ∈ D.powerset, clusterCost C * sol.x C := rfl

/-- Optimal fractional value of `LP'_{k-Means}`. -/
noncomputable def optClusterKMeansLP {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] (D : Finset E) (k : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ sol : ClusterKMeansLPSol D k, v = sol.obj}

/-- Any feasible solution to `LP'_{k-Means}` upper-bounds `optClusterKMeansLP`. -/
public theorem optClusterKMeansLP_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq E] {D : Finset E} {k : ℕ} (sol : ClusterKMeansLPSol D k) :
    optClusterKMeansLP D k ≤ sol.obj := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro v ⟨s, rfl⟩
    exact Finset.sum_nonneg fun C hC => mul_nonneg (clusterCost_nonneg C) (s.x_nonneg C hC)
  · exact ⟨sol, rfl⟩

end LinearPrograms

/-! ### Exact Refined Approximation Constants `δ*` and `ρ*` -/

section Constants

/-- Optimal parameter `δ* = (1/2) (2 + ∛(3 - 2√2) + ∛(3 + 2√2)) ≈ 2.17765`
(`main.tex:126`, `main.tex:293`). -/
@[expose] noncomputable def deltaStar : ℝ :=
  (1 / 2 : ℝ) * (2 + (3 - 2 * Real.sqrt 2) ^ ((1 : ℝ) / 3) +
    (3 + 2 * Real.sqrt 2) ^ ((1 : ℝ) / 3))

/-- Optimal refined approximation ratio `ρ* = (1 + √δ*)² < 6.12903`
(`main.tex:126`, `main.tex:293`). -/
@[expose] noncomputable def rhoStar : ℝ :=
  (1 + Real.sqrt deltaStar) ^ 2

/-- Closed-form formula for `rhoStar`. -/
public theorem rhoStar_eq_sq : rhoStar = (1 + Real.sqrt deltaStar) ^ 2 := rfl

private theorem three_sub_two_sqrt_two_pos : 0 < 3 - 2 * Real.sqrt 2 := by
  have hsq : (2 * Real.sqrt 2) ^ 2 = 8 := by
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hlt : 2 * Real.sqrt 2 < 3 := by nlinarith [Real.sqrt_nonneg 2]
  linarith

private theorem three_add_two_sqrt_two_pos : 0 < 3 + 2 * Real.sqrt 2 := by
  positivity

/-- The auxiliary cubic root sum `x* = ∛(3 - 2√2) + ∛(3 + 2√2)` satisfies `x*³ - 3 x* - 6 = 0`. -/
public theorem cbrt_sum_cubic :
    let u := (3 + 2 * Real.sqrt 2) ^ ((1 : ℝ) / 3)
    let v := (3 - 2 * Real.sqrt 2) ^ ((1 : ℝ) / 3)
    (u + v) ^ 3 - 3 * (u + v) - 6 = 0 := by
  dsimp only
  set u := (3 + 2 * Real.sqrt 2) ^ ((1 : ℝ) / 3)
  set v := (3 - 2 * Real.sqrt 2) ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < 3 + 2 * Real.sqrt 2 := three_add_two_sqrt_two_pos
  have hv_pos : 0 < 3 - 2 * Real.sqrt 2 := three_sub_two_sqrt_two_pos
  have hu3 : u ^ 3 = 3 + 2 * Real.sqrt 2 := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hu_pos.le]
    norm_num
  have hv3 : v ^ 3 = 3 - 2 * Real.sqrt 2 := by
    rw [← Real.rpow_natCast v 3, ← Real.rpow_mul hv_pos.le]
    norm_num
  have hprod : (3 + 2 * Real.sqrt 2) * (3 - 2 * Real.sqrt 2) = 1 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have huv : u * v = 1 := by
    rw [← Real.mul_rpow hu_pos.le hv_pos.le, hprod, Real.one_rpow]
  linear_combination hu3 + hv3 + 3 * (u + v) * huv

/-- `2 < δ*`. -/
public theorem two_lt_deltaStar : 2 < deltaStar := by
  set u := (3 + 2 * Real.sqrt 2) ^ ((1 : ℝ) / 3)
  set v := (3 - 2 * Real.sqrt 2) ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos three_add_two_sqrt_two_pos _
  have hv_pos : 0 < v := Real.rpow_pos_of_pos three_sub_two_sqrt_two_pos _
  have hcub : (u + v) ^ 3 - 3 * (u + v) - 6 = 0 := cbrt_sum_cubic
  have hx_gt_two : 2 < u + v := by
    by_contra hle
    push Not at hle
    have hpos : 0 < u + v := add_pos hu_pos hv_pos
    have hpoly : (u + v) ^ 3 - 3 * (u + v) - 6 < 0 := by
      have : (u + v) ^ 2 ≤ 4 := by nlinarith
      nlinarith
    linarith
  have hdef : deltaStar = 1 + (u + v) / 2 := by
    unfold deltaStar
    ring
  linarith

/-- Strict positivity `0 < δ*`. -/
public theorem deltaStar_pos : 0 < deltaStar := by
  linarith [two_lt_deltaStar]

/-- `t* = √δ*` satisfies the exact depressed cubic `2 t*³ - 3 t* - 2 = 0`. -/
public theorem sqrt_deltaStar_cubic :
    2 * Real.sqrt deltaStar ^ 3 - 3 * Real.sqrt deltaStar - 2 = 0 := by
  set t := Real.sqrt deltaStar
  set u := (3 + 2 * Real.sqrt 2) ^ ((1 : ℝ) / 3)
  set v := (3 - 2 * Real.sqrt 2) ^ ((1 : ℝ) / 3)
  have ht2 : t ^ 2 = deltaStar := Real.sq_sqrt deltaStar_pos.le
  have ht_pos : 0 < t := Real.sqrt_pos.mpr deltaStar_pos
  have hdelta_gt_two : 2 < deltaStar := two_lt_deltaStar
  have hcub : (u + v) ^ 3 - 3 * (u + v) - 6 = 0 := cbrt_sum_cubic
  have hx : u + v = 2 * deltaStar - 2 := by
    unfold deltaStar
    ring
  have hdelta_poly : 4 * deltaStar ^ 3 - 12 * deltaStar ^ 2 + 9 * deltaStar - 4 = 0 := by
    rw [hx] at hcub
    linarith
  have hsq : (t * (2 * t ^ 2 - 3)) ^ 2 = 4 := by
    have : (t * (2 * t ^ 2 - 3)) ^ 2 = t ^ 2 * (2 * t ^ 2 - 3) ^ 2 := by ring
    rw [this, ht2]
    linarith
  have hpos_factor : 0 < t * (2 * t ^ 2 - 3) := by
    have : 0 < 2 * t ^ 2 - 3 := by linarith
    exact mul_pos ht_pos this
  have hval : t * (2 * t ^ 2 - 3) = 2 := by nlinarith
  linarith

/-- Exact balancing equation (`main.tex:293`):
`(δ* / 4) / (δ* / 2 - 1) = (1 + √δ*)² = ρ*`. -/
public theorem refined_balance_eq :
    (deltaStar / 4) / (deltaStar / 2 - 1) = rhoStar := by
  set t := Real.sqrt deltaStar
  have ht2 : t ^ 2 = deltaStar := Real.sq_sqrt deltaStar_pos.le
  have hcub : 2 * t ^ 3 - 3 * t - 2 = 0 := sqrt_deltaStar_cubic
  have hden : deltaStar / 2 - 1 ≠ 0 := by linarith [two_lt_deltaStar]
  unfold rhoStar
  rw [div_eq_iff hden]
  change deltaStar / 4 = (1 + t) ^ 2 * (deltaStar / 2 - 1)
  rw [← ht2]
  linear_combination -((t + 2) / 4) * hcub

/-- Strict upper bound `ρ* < 6.12903` (`main.tex:126`, `main.tex:293`). -/
public theorem rhoStar_lt : rhoStar < 6.12903 := by
  set t := Real.sqrt deltaStar
  have hcub : 2 * t ^ 3 - 3 * t - 2 = 0 := sqrt_deltaStar_cubic
  have ht_gt_one : 1 < t := by
    have h2 : 1 < deltaStar := by linarith [two_lt_deltaStar]
    have hsq : 1 ^ 2 < t ^ 2 := by rw [Real.sq_sqrt deltaStar_pos.le]; linarith
    nlinarith [Real.sqrt_nonneg deltaStar]
  have ht_lt : t < (1475687 : ℝ) / 1000000 := by
    by_contra hge
    push Not at hge
    set t0 : ℝ := (1475687 : ℝ) / 1000000
    have hpoly0 : 0 < 2 * t0 ^ 3 - 3 * t0 - 2 := by norm_num [t0]
    have hmono : 2 * t0 ^ 3 - 3 * t0 - 2 ≤ 2 * t ^ 3 - 3 * t - 2 := by
      have hfactor :
          (2 * t ^ 3 - 3 * t - 2) - (2 * t0 ^ 3 - 3 * t0 - 2) =
            (t - t0) * (2 * (t ^ 2 + t * t0 + t0 ^ 2) - 3) := by ring
      have hpos : 0 ≤ 2 * (t ^ 2 + t * t0 + t0 ^ 2) - 3 := by
        have ht0 : (1 : ℝ) < t0 := by norm_num [t0]
        nlinarith
      have hdiff : 0 ≤ (t - t0) * (2 * (t ^ 2 + t * t0 + t0 ^ 2) - 3) :=
        mul_nonneg (sub_nonneg.mpr hge) hpos
      linarith
    linarith
  unfold rhoStar
  change (1 + t) ^ 2 < 6.12903
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg deltaStar
  have hbound : (1 + (1475687 : ℝ) / 1000000) ^ 2 < 6.12903 := by norm_num
  nlinarith

/-- Lower bound `1 < ρ*` (in fact `5 < ρ*`). -/
public theorem one_lt_rhoStar : 1 < rhoStar := by
  unfold rhoStar
  have ht : 0 < Real.sqrt deltaStar := Real.sqrt_pos.mpr deltaStar_pos
  nlinarith

/-- For any `δ ≥ δ*`, the refined Case B factor `(δ / 4) / (δ / 2 - 1)` is at most `ρ*`. -/
public theorem refined_caseB_factor_le_rhoStar {δ : ℝ} (hδ : deltaStar ≤ δ) :
    (δ / 4) / (δ / 2 - 1) ≤ rhoStar := by
  rw [← refined_balance_eq]
  have h1 : 0 < deltaStar / 2 - 1 := by linarith [two_lt_deltaStar]
  have h2 : 0 < δ / 2 - 1 := by linarith
  rw [div_le_div_iff₀ h2 h1]
  nlinarith

/-- Existence of a rational parameter `δ₀ > δ*` with `(1 + √δ₀)² < ρ* + ε`, used by the
deterministic rational algorithm so conflict-graph tests require only exact rational arithmetic. -/
public theorem exists_rat_delta_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℚ, deltaStar < (δ₀ : ℝ) ∧ (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 < rhoStar + ε := by
  set η : ℝ := min 1 (ε / 10)
  have hη_pos : 0 < η := lt_min one_pos (by positivity)
  have hη_le_one : η ≤ 1 := min_le_left _ _
  have hη_le_eps : η ≤ ε / 10 := min_le_right _ _
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right deltaStar hη_pos)
  refine ⟨q, hq_gt, ?_⟩
  have hq_pos : 0 < (q : ℝ) := lt_trans deltaStar_pos hq_gt
  have hsqrt_le : Real.sqrt (q : ℝ) ≤ Real.sqrt deltaStar + η / 2 := by
    have h1 : 0 ≤ Real.sqrt deltaStar + η / 2 := by positivity
    rw [Real.sqrt_le_iff]
    refine ⟨h1, ?_⟩
    have hds : 1 ≤ Real.sqrt deltaStar := by
      have : (1 : ℝ) ≤ deltaStar := by linarith [two_lt_deltaStar]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt deltaStar := Real.sqrt_le_sqrt this
    have hsq : Real.sqrt deltaStar ^ 2 = deltaStar := Real.sq_sqrt deltaStar_pos.le
    nlinarith
  have hsq_le : (1 + Real.sqrt (q : ℝ)) ^ 2 ≤
      (1 + Real.sqrt deltaStar + η / 2) ^ 2 := by
    have hnn : 0 ≤ 1 + Real.sqrt (q : ℝ) := by positivity
    nlinarith
  have hsqrt_lt_two : Real.sqrt deltaStar < 2 := by
    have : rhoStar < 9 := lt_trans rhoStar_lt (by norm_num)
    unfold rhoStar at this
    nlinarith [Real.sqrt_nonneg deltaStar]
  unfold rhoStar
  nlinarith

end Constants

end Papers.arxiv_2107_07358
