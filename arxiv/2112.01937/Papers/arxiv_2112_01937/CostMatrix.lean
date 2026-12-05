module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayukh Ghosh, Alex Kuiper, Roshan Mahes,
   Donato Maragno, "Learn Global and Optimize Local: A Data-Driven Methodology for Last-Mile
   Routing", arXiv:2112.01937, https://arxiv.org/abs/2112.01937. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Transition, Distance, Travel-Time, and Cost Matrices for Last-Mile Zone Routing

This module formalizes the global zone-level transition probabilities, normalized distance and
travel-time matrices, closest-stop selection, and linear / station-adjusted cost matrices for
last-mile route prediction, proved under standard Lean axioms.

## Main declarations

- `transitionMatrix`: row-normalized Markov transition matrix `P` from a zone transition count
  matrix `N`, together with `transitionMatrix_mem_rowStochastic`.
- `zoneCenter`, `rawDistMatrix`, `maxMatrixEntry`, `normalizedDistMatrix`: centroid of a finite
  set of planar stops, pairwise Euclidean distances, exact finite maximum entry, and the
  normalized distance matrix `D` with metric properties and unit-maximum attainment.
- `exists_closestStopToCenter`, `closestStopToCenter`, `normalizedTimeMatrix`: closest stop to a
  given center and normalized travel-time matrix `T`.
- `stationWeightMatrix`, `generalCostMatrix`, `linearCostMatrix`: the weight matrix `Ω`
  distinguishing station-to-zone (`ω_F`), zone-to-zone (`ω_Z`), and zone-to-station (`ω_L`)
  transitions, the generalized cost matrix `C^{(Ω)}`, the uniform-weight cost matrix `C`,
  boundary specializations, monotonicity, Lipschitz sensitivity in `ω`, and a 4-vertex witness.

## Source correspondence

- Section 3.2 ("Predicting the Zone Sequence") and Eq. (2) of Ghosh, Kuiper, Mahes, and Maragno,
  *Learn Global and Optimize Local: A Data-Driven Methodology for Last-Mile Routing*,
  `arXiv:2112.01937`.
- Section 4.3 ("Adjusting the Station's Weights") and Eq. (3) of `arXiv:2112.01937`.

## Formalization Notes

None observed for Sections 3.2 and 4.3.
-/

@[expose] public section

namespace Papers.arxiv_2112_01937

section TransitionMatrix

variable {V : Type*} [Fintype V]

/-- Row-normalized Markov transition matrix obtained by dividing each transition count `N i j`
by the row sum `∑ k, N i k`. Rows with zero total count evaluate to `0` by real division. -/
noncomputable def transitionMatrix (N : Matrix V V ℕ) : Matrix V V ℝ :=
  Matrix.of fun i j => (N i j : ℝ) / ∑ k : V, (N i k : ℝ)

lemma transitionMatrix_def (N : Matrix V V ℕ) :
    transitionMatrix N = Matrix.of fun i j => (N i j : ℝ) / ∑ k : V, (N i k : ℝ) :=
  rfl

@[simp, grind =]
lemma transitionMatrix_apply (N : Matrix V V ℕ) (i j : V) :
    transitionMatrix N i j = (N i j : ℝ) / ∑ k : V, (N i k : ℝ) :=
  rfl

lemma transitionMatrix_nonneg (N : Matrix V V ℕ) (i j : V) :
    0 ≤ transitionMatrix N i j := by
  rw [transitionMatrix_apply]
  exact div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ => Nat.cast_nonneg _)

lemma transitionMatrix_le_one (N : Matrix V V ℕ) (i j : V) :
    transitionMatrix N i j ≤ 1 := by
  rw [transitionMatrix_apply]
  refine div_le_one_of_le₀ ?_ (Finset.sum_nonneg fun k _ => Nat.cast_nonneg _)
  exact Finset.single_le_sum (f := fun k => (N i k : ℝ))
    (fun k _ => Nat.cast_nonneg _) (Finset.mem_univ j)

lemma sum_transitionMatrix_row_of_pos {N : Matrix V V ℕ} {i : V}
    (hi : 0 < ∑ k : V, N i k) :
    ∑ j : V, transitionMatrix N i j = 1 := by
  simp only [transitionMatrix_apply, ← Finset.sum_div]
  have hpos : (0 : ℝ) < ∑ k : V, (N i k : ℝ) := by
    exact_mod_cast hi
  exact div_self hpos.ne'

lemma sum_transitionMatrix_row_eq_zero {N : Matrix V V ℕ} {i : V}
    (hi : ∑ k : V, N i k = 0) :
    ∑ j : V, transitionMatrix N i j = 0 := by
  simp only [transitionMatrix_apply, ← Finset.sum_div]
  have hzero : (∑ k : V, (N i k : ℝ)) = 0 := by
    exact_mod_cast hi
  simp [hzero]

theorem transitionMatrix_mem_rowStochastic [DecidableEq V] {N : Matrix V V ℕ}
    (hpos : ∀ i : V, 0 < ∑ k : V, N i k) :
    transitionMatrix N ∈ Matrix.rowStochastic ℝ V :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨transitionMatrix_nonneg N, fun i => sum_transitionMatrix_row_of_pos (hpos i)⟩

end TransitionMatrix

section ZoneCentersAndDistance

/-- Arithmetic mean (centroid) of a finite set `s` of planar stop locations. -/
noncomputable def zoneCenter {ι : Type*} (pts : ι → EuclideanSpace ℝ (Fin 2))
    (s : Finset ι) : EuclideanSpace ℝ (Fin 2) :=
  ((s.card : ℝ)⁻¹) • ∑ i ∈ s, pts i

lemma zoneCenter_def {ι : Type*} (pts : ι → EuclideanSpace ℝ (Fin 2)) (s : Finset ι) :
    zoneCenter pts s = ((s.card : ℝ)⁻¹) • ∑ i ∈ s, pts i :=
  rfl

@[simp]
lemma zoneCenter_singleton {ι : Type*} (pts : ι → EuclideanSpace ℝ (Fin 2)) (i : ι) :
    zoneCenter pts {i} = pts i := by
  simp [zoneCenter]

lemma zoneCenter_const {ι : Type*} (p : EuclideanSpace ℝ (Fin 2)) {s : Finset ι}
    (hs : s.Nonempty) :
    zoneCenter (fun _ => p) s = p := by
  rw [zoneCenter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  simp [hcard]

theorem dist_zoneCenter_le {ι : Type*} (pts : ι → EuclideanSpace ℝ (Fin 2))
    {s : Finset ι} (hs : s.Nonempty) (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : ∀ i ∈ s, dist (pts i) c ≤ r) :
    dist (zoneCenter pts s) c ≤ r := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hsub : zoneCenter pts s - c = ((s.card : ℝ)⁻¹) • ∑ i ∈ s, (pts i - c) := by
    rw [zoneCenter, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub, smul_smul, inv_mul_cancel₀ hcard_pos.ne', one_smul]
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
  calc
    (s.card : ℝ)⁻¹ * ‖∑ i ∈ s, (pts i - c)‖
        ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖pts i - c‖ := by
          gcongr
          exact norm_sum_le s fun i => pts i - c
    _ ≤ (s.card : ℝ)⁻¹ * ∑ _i ∈ s, r := by
          gcongr with i hi
          simpa [dist_eq_norm] using hr i hi
    _ = r := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hcard_pos.ne', one_mul]

/-- Pairwise Euclidean distance matrix between zone or station centers. -/
noncomputable def rawDistMatrix {V : Type*} (centers : V → EuclideanSpace ℝ (Fin 2)) :
    Matrix V V ℝ :=
  Matrix.of fun i j => dist (centers i) (centers j)

lemma rawDistMatrix_def {V : Type*} (centers : V → EuclideanSpace ℝ (Fin 2)) :
    rawDistMatrix centers = Matrix.of fun i j => dist (centers i) (centers j) :=
  rfl

@[simp, grind =]
lemma rawDistMatrix_apply {V : Type*} (centers : V → EuclideanSpace ℝ (Fin 2)) (i j : V) :
    rawDistMatrix centers i j = dist (centers i) (centers j) :=
  rfl

lemma rawDistMatrix_diag {V : Type*} (centers : V → EuclideanSpace ℝ (Fin 2)) (i : V) :
    rawDistMatrix centers i i = 0 := by
  rw [rawDistMatrix_apply, dist_self]

lemma rawDistMatrix_symm {V : Type*} (centers : V → EuclideanSpace ℝ (Fin 2)) (i j : V) :
    rawDistMatrix centers i j = rawDistMatrix centers j i := by
  rw [rawDistMatrix_apply, rawDistMatrix_apply, dist_comm]

lemma rawDistMatrix_nonneg {V : Type*} (centers : V → EuclideanSpace ℝ (Fin 2)) (i j : V) :
    0 ≤ rawDistMatrix centers i j := by
  rw [rawDistMatrix_apply]
  exact dist_nonneg

/-- Exact maximum entry of a finite nonempty real matrix via `Finset.sup'` over `V × V`. -/
noncomputable def maxMatrixEntry {V : Type*} [Fintype V] [Nonempty V]
    (M : Matrix V V ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : V × V => M p.1 p.2

lemma maxMatrixEntry_def {V : Type*} [Fintype V] [Nonempty V] (M : Matrix V V ℝ) :
    maxMatrixEntry M = Finset.univ.sup' Finset.univ_nonempty fun p : V × V => M p.1 p.2 :=
  rfl

lemma le_maxMatrixEntry {V : Type*} [Fintype V] [Nonempty V]
    (M : Matrix V V ℝ) (i j : V) :
    M i j ≤ maxMatrixEntry M :=
  Finset.le_sup' (fun p : V × V => M p.1 p.2) (Finset.mem_univ (i, j))

lemma maxMatrixEntry_le {V : Type*} [Fintype V] [Nonempty V]
    {M : Matrix V V ℝ} {B : ℝ} (hB : ∀ i j : V, M i j ≤ B) :
    maxMatrixEntry M ≤ B :=
  Finset.sup'_le _ _ fun p _ => hB p.1 p.2

lemma exists_eq_maxMatrixEntry {V : Type*} [Fintype V] [Nonempty V]
    (M : Matrix V V ℝ) :
    ∃ i j : V, M i j = maxMatrixEntry M := by
  obtain ⟨p, -, hp⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun p : V × V => M p.1 p.2)
  exact ⟨p.1, p.2, hp.symm⟩

lemma maxMatrixEntry_nonneg {V : Type*} [Fintype V] [Nonempty V]
    {M : Matrix V V ℝ} (hM : ∀ i j : V, 0 ≤ M i j) :
    0 ≤ maxMatrixEntry M := by
  obtain ⟨i⟩ := ‹Nonempty V›
  exact (hM i i).trans (le_maxMatrixEntry M i i)

/-- Euclidean distance matrix normalized by its maximum pairwise distance. -/
noncomputable def normalizedDistMatrix {V : Type*} [Fintype V] [Nonempty V]
    (centers : V → EuclideanSpace ℝ (Fin 2)) : Matrix V V ℝ :=
  Matrix.of fun i j => rawDistMatrix centers i j / maxMatrixEntry (rawDistMatrix centers)

lemma normalizedDistMatrix_def {V : Type*} [Fintype V] [Nonempty V]
    (centers : V → EuclideanSpace ℝ (Fin 2)) :
    normalizedDistMatrix centers =
      Matrix.of fun i j => rawDistMatrix centers i j / maxMatrixEntry (rawDistMatrix centers) :=
  rfl

@[simp, grind =]
lemma normalizedDistMatrix_apply {V : Type*} [Fintype V] [Nonempty V]
    (centers : V → EuclideanSpace ℝ (Fin 2)) (i j : V) :
    normalizedDistMatrix centers i j =
      rawDistMatrix centers i j / maxMatrixEntry (rawDistMatrix centers) :=
  rfl

lemma normalizedDistMatrix_diag {V : Type*} [Fintype V] [Nonempty V]
    (centers : V → EuclideanSpace ℝ (Fin 2)) (i : V) :
    normalizedDistMatrix centers i i = 0 := by
  simp

lemma normalizedDistMatrix_symm {V : Type*} [Fintype V] [Nonempty V]
    (centers : V → EuclideanSpace ℝ (Fin 2)) (i j : V) :
    normalizedDistMatrix centers i j = normalizedDistMatrix centers j i := by
  simp only [normalizedDistMatrix_apply, rawDistMatrix_symm]

lemma normalizedDistMatrix_nonneg {V : Type*} [Fintype V] [Nonempty V]
    (centers : V → EuclideanSpace ℝ (Fin 2)) (i j : V) :
    0 ≤ normalizedDistMatrix centers i j :=
  div_nonneg (rawDistMatrix_nonneg centers i j)
    (maxMatrixEntry_nonneg (rawDistMatrix_nonneg centers))

lemma normalizedDistMatrix_le_one {V : Type*} [Fintype V] [Nonempty V]
    (centers : V → EuclideanSpace ℝ (Fin 2)) (i j : V) :
    normalizedDistMatrix centers i j ≤ 1 :=
  div_le_one_of_le₀ (le_maxMatrixEntry (rawDistMatrix centers) i j)
    (maxMatrixEntry_nonneg (rawDistMatrix_nonneg centers))

theorem normalizedDistMatrix_triangle {V : Type*} [Fintype V] [Nonempty V]
    (centers : V → EuclideanSpace ℝ (Fin 2)) (i j k : V) :
    normalizedDistMatrix centers i k ≤
      normalizedDistMatrix centers i j + normalizedDistMatrix centers j k := by
  simp only [normalizedDistMatrix_apply, rawDistMatrix_apply, ← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle _ _ _)
    (maxMatrixEntry_nonneg (rawDistMatrix_nonneg centers))

theorem exists_normalizedDistMatrix_eq_one {V : Type*} [Fintype V] [Nonempty V]
    {centers : V → EuclideanSpace ℝ (Fin 2)} (hne : ∃ a b : V, centers a ≠ centers b) :
    ∃ a b : V, normalizedDistMatrix centers a b = 1 := by
  obtain ⟨a, b, hab⟩ := hne
  have hpos_ab : 0 < rawDistMatrix centers a b := dist_pos.mpr hab
  have hpos_max : 0 < maxMatrixEntry (rawDistMatrix centers) :=
    lt_of_lt_of_le hpos_ab (le_maxMatrixEntry (rawDistMatrix centers) a b)
  obtain ⟨i, j, hij⟩ := exists_eq_maxMatrixEntry (rawDistMatrix centers)
  exact ⟨i, j, by rw [normalizedDistMatrix_apply, hij, div_self hpos_max.ne']⟩

end ZoneCentersAndDistance

section ClosestStopAndTime

/-- Every nonempty finite set of stops has a stop minimizing Euclidean distance to `center`. -/
theorem exists_closestStopToCenter {σ : Type*} (loc : σ → EuclideanSpace ℝ (Fin 2))
    (stops : Finset σ) (hstops : stops.Nonempty) (center : EuclideanSpace ℝ (Fin 2)) :
    ∃ s ∈ stops, ∀ s' ∈ stops, dist (loc s) center ≤ dist (loc s') center :=
  Finset.exists_min_image stops (fun s => dist (loc s) center) hstops

/-- Chosen stop in a nonempty finite set `stops` minimizing Euclidean distance to `center`. -/
noncomputable def closestStopToCenter {σ : Type*} (loc : σ → EuclideanSpace ℝ (Fin 2))
    (stops : Finset σ) (hstops : stops.Nonempty) (center : EuclideanSpace ℝ (Fin 2)) : σ :=
  (exists_closestStopToCenter loc stops hstops center).choose

lemma closestStopToCenter_mem {σ : Type*} (loc : σ → EuclideanSpace ℝ (Fin 2))
    (stops : Finset σ) (hstops : stops.Nonempty) (center : EuclideanSpace ℝ (Fin 2)) :
    closestStopToCenter loc stops hstops center ∈ stops :=
  (exists_closestStopToCenter loc stops hstops center).choose_spec.1

lemma closestStopToCenter_dist_le {σ : Type*} (loc : σ → EuclideanSpace ℝ (Fin 2))
    (stops : Finset σ) (hstops : stops.Nonempty) (center : EuclideanSpace ℝ (Fin 2))
    {s' : σ} (hs' : s' ∈ stops) :
    dist (loc (closestStopToCenter loc stops hstops center)) center ≤ dist (loc s') center :=
  (exists_closestStopToCenter loc stops hstops center).choose_spec.2 s' hs'

/-- Travel-time matrix normalized by its maximum entry. -/
noncomputable def normalizedTimeMatrix {V : Type*} [Fintype V] [Nonempty V]
    (t : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => t i j / maxMatrixEntry t

lemma normalizedTimeMatrix_def {V : Type*} [Fintype V] [Nonempty V] (t : Matrix V V ℝ) :
    normalizedTimeMatrix t = Matrix.of fun i j => t i j / maxMatrixEntry t :=
  rfl

@[simp, grind =]
lemma normalizedTimeMatrix_apply {V : Type*} [Fintype V] [Nonempty V]
    (t : Matrix V V ℝ) (i j : V) :
    normalizedTimeMatrix t i j = t i j / maxMatrixEntry t :=
  rfl

lemma normalizedTimeMatrix_nonneg {V : Type*} [Fintype V] [Nonempty V]
    {t : Matrix V V ℝ} (ht : ∀ i j : V, 0 ≤ t i j) (i j : V) :
    0 ≤ normalizedTimeMatrix t i j :=
  div_nonneg (ht i j) (maxMatrixEntry_nonneg ht)

lemma normalizedTimeMatrix_le_one {V : Type*} [Fintype V] [Nonempty V]
    {t : Matrix V V ℝ} (ht : ∀ i j : V, 0 ≤ t i j) (i j : V) :
    normalizedTimeMatrix t i j ≤ 1 :=
  div_le_one_of_le₀ (le_maxMatrixEntry t i j) (maxMatrixEntry_nonneg ht)

theorem exists_normalizedTimeMatrix_eq_one {V : Type*} [Fintype V] [Nonempty V]
    {t : Matrix V V ℝ} (hpos : ∃ a b : V, 0 < t a b) :
    ∃ a b : V, normalizedTimeMatrix t a b = 1 := by
  obtain ⟨a, b, hab⟩ := hpos
  have hpos_max : 0 < maxMatrixEntry t := lt_of_lt_of_le hab (le_maxMatrixEntry t a b)
  obtain ⟨i, j, hij⟩ := exists_eq_maxMatrixEntry t
  exact ⟨i, j, by simp [normalizedTimeMatrix_apply, hij, hpos_max.ne']⟩

end ClosestStopAndTime

section CostMatrices

variable {V : Type*} [DecidableEq V]

/-- Station-adjusted weight matrix assigning `0` on the diagonal, `ω_F` to station-to-zone
transitions, `ω_L` to zone-to-station transitions, and `ω_Z` to distinct zone-to-zone pairs. -/
def stationWeightMatrix (station : V) (ω_F ω_Z ω_L : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j =>
    if i = j then 0
    else if i = station then ω_F
    else if j = station then ω_L
    else ω_Z

lemma stationWeightMatrix_def (station : V) (ω_F ω_Z ω_L : ℝ) :
    stationWeightMatrix station ω_F ω_Z ω_L =
      Matrix.of fun i j =>
        if i = j then 0
        else if i = station then ω_F
        else if j = station then ω_L
        else ω_Z :=
  rfl

@[simp, grind =]
lemma stationWeightMatrix_apply (station : V) (ω_F ω_Z ω_L : ℝ) (i j : V) :
    stationWeightMatrix station ω_F ω_Z ω_L i j =
      if i = j then 0
      else if i = station then ω_F
      else if j = station then ω_L
      else ω_Z :=
  rfl

lemma stationWeightMatrix_diag (station : V) (ω_F ω_Z ω_L : ℝ) (i : V) :
    stationWeightMatrix station ω_F ω_Z ω_L i i = 0 := by
  simp

lemma stationWeightMatrix_from_station (station : V) (ω_F ω_Z ω_L : ℝ) {j : V}
    (hj : j ≠ station) :
    stationWeightMatrix station ω_F ω_Z ω_L station j = ω_F := by
  simp [hj.symm]

lemma stationWeightMatrix_to_station (station : V) (ω_F ω_Z ω_L : ℝ) {i : V}
    (hi : i ≠ station) :
    stationWeightMatrix station ω_F ω_Z ω_L i station = ω_L := by
  simp [hi]

lemma stationWeightMatrix_zone_to_zone (station : V) (ω_F ω_Z ω_L : ℝ) {i j : V}
    (hi : i ≠ station) (hj : j ≠ station) (hij : i ≠ j) :
    stationWeightMatrix station ω_F ω_Z ω_L i j = ω_Z := by
  simp [hi, hj, hij]

lemma stationWeightMatrix_mem_Icc (station : V) {ω_F ω_Z ω_L : ℝ}
    (hF : ω_F ∈ Set.Icc (0 : ℝ) 1) (hZ : ω_Z ∈ Set.Icc (0 : ℝ) 1)
    (hL : ω_L ∈ Set.Icc (0 : ℝ) 1) (i j : V) :
    stationWeightMatrix station ω_F ω_Z ω_L i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [stationWeightMatrix_apply]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact hF
  · exact hL
  · exact hZ

/-- Generalized cost matrix combining a normalized distance/time matrix `D` and Markov transition
matrix `P` via an entrywise weight matrix `Ω`, with diagonal entries zeroed. -/
def generalCostMatrix (Ω D P : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => if i = j then 0 else Ω i j * D i j + (1 - Ω i j) * (1 - P i j)

lemma generalCostMatrix_def (Ω D P : Matrix V V ℝ) :
    generalCostMatrix Ω D P =
      Matrix.of fun i j => if i = j then 0 else Ω i j * D i j + (1 - Ω i j) * (1 - P i j) :=
  rfl

@[simp, grind =]
lemma generalCostMatrix_apply (Ω D P : Matrix V V ℝ) (i j : V) :
    generalCostMatrix Ω D P i j =
      if i = j then 0 else Ω i j * D i j + (1 - Ω i j) * (1 - P i j) :=
  rfl

lemma generalCostMatrix_diag (Ω D P : Matrix V V ℝ) (i : V) :
    generalCostMatrix Ω D P i i = 0 := by
  simp

/-- Uniform-weight linear cost matrix combining `D` and `1 - P` with scalar parameter `ω`, with
diagonal entries zeroed. -/
def linearCostMatrix (ω : ℝ) (D P : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => if i = j then 0 else ω * D i j + (1 - ω) * (1 - P i j)

lemma linearCostMatrix_def (ω : ℝ) (D P : Matrix V V ℝ) :
    linearCostMatrix ω D P =
      Matrix.of fun i j => if i = j then 0 else ω * D i j + (1 - ω) * (1 - P i j) :=
  rfl

@[simp, grind =]
lemma linearCostMatrix_apply (ω : ℝ) (D P : Matrix V V ℝ) (i j : V) :
    linearCostMatrix ω D P i j =
      if i = j then 0 else ω * D i j + (1 - ω) * (1 - P i j) :=
  rfl

lemma linearCostMatrix_diag (ω : ℝ) (D P : Matrix V V ℝ) (i : V) :
    linearCostMatrix ω D P i i = 0 := by
  simp

theorem linearCostMatrix_eq_generalCostMatrix (station : V) (ω : ℝ)
    (D P : Matrix V V ℝ) :
    linearCostMatrix ω D P = generalCostMatrix (stationWeightMatrix station ω ω ω) D P := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

lemma generalCostMatrix_nonneg {Ω D P : Matrix V V ℝ} {i j : V}
    (hΩ : Ω i j ∈ Set.Icc (0 : ℝ) 1) (hD : 0 ≤ D i j) (hP : P i j ≤ 1) :
    0 ≤ generalCostMatrix Ω D P i j := by
  rw [generalCostMatrix_apply]
  split_ifs
  · exact le_rfl
  · exact add_nonneg (mul_nonneg hΩ.1 hD) (mul_nonneg (sub_nonneg.mpr hΩ.2) (sub_nonneg.mpr hP))

lemma generalCostMatrix_le_one {Ω D P : Matrix V V ℝ} {i j : V}
    (hΩ : Ω i j ∈ Set.Icc (0 : ℝ) 1) (hD : D i j ≤ 1) (hP : 0 ≤ P i j) :
    generalCostMatrix Ω D P i j ≤ 1 := by
  rw [generalCostMatrix_apply]
  split_ifs
  · exact zero_le_one
  · have h1 : Ω i j * D i j ≤ Ω i j * 1 := mul_le_mul_of_nonneg_left hD hΩ.1
    have h2 : (1 - Ω i j) * (1 - P i j) ≤ (1 - Ω i j) * 1 :=
      mul_le_mul_of_nonneg_left (sub_le_self 1 hP) (sub_nonneg.mpr hΩ.2)
    linarith

lemma generalCostMatrix_mem_Icc {Ω D P : Matrix V V ℝ} {i j : V}
    (hΩ : Ω i j ∈ Set.Icc (0 : ℝ) 1) (hD : D i j ∈ Set.Icc (0 : ℝ) 1)
    (hP : P i j ∈ Set.Icc (0 : ℝ) 1) :
    generalCostMatrix Ω D P i j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨generalCostMatrix_nonneg hΩ hD.1 hP.2, generalCostMatrix_le_one hΩ hD.2 hP.1⟩

lemma linearCostMatrix_zero (D P : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    linearCostMatrix 0 D P i j = 1 - P i j := by
  simp [hij]

lemma linearCostMatrix_one (D P : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    linearCostMatrix 1 D P i j = D i j := by
  simp [hij]

lemma generalCostMatrix_stationWeight_omegaL_one (station : V) (ω_F ω_Z : ℝ)
    (D P : Matrix V V ℝ) {i : V} (hi : i ≠ station) :
    generalCostMatrix (stationWeightMatrix station ω_F ω_Z 1) D P i station = D i station := by
  simp [hi]

lemma generalCostMatrix_antitone_P {Ω D P₁ P₂ : Matrix V V ℝ} {i j : V}
    (hij : i ≠ j) (hΩ : Ω i j ≤ 1) (hP : P₁ i j ≤ P₂ i j) :
    generalCostMatrix Ω D P₂ i j ≤ generalCostMatrix Ω D P₁ i j := by
  simp only [generalCostMatrix_apply, ite_eq_right_iff.mpr fun h => absurd h hij]
  have h1 : 0 ≤ 1 - Ω i j := sub_nonneg.mpr hΩ
  have h2 : 1 - P₂ i j ≤ 1 - P₁ i j := sub_le_sub_left hP 1
  linarith [mul_le_mul_of_nonneg_left h2 h1]

lemma generalCostMatrix_strictAnti_P {Ω D P₁ P₂ : Matrix V V ℝ} {i j : V}
    (hij : i ≠ j) (hΩ : Ω i j < 1) (hP : P₁ i j < P₂ i j) :
    generalCostMatrix Ω D P₂ i j < generalCostMatrix Ω D P₁ i j := by
  simp only [generalCostMatrix_apply, ite_eq_right_iff.mpr fun h => absurd h hij]
  have h1 : 0 < 1 - Ω i j := sub_pos.mpr hΩ
  have h2 : 1 - P₂ i j < 1 - P₁ i j := sub_lt_sub_left hP 1
  linarith [mul_lt_mul_of_pos_left h2 h1]

lemma generalCostMatrix_mono_D {Ω D₁ D₂ P : Matrix V V ℝ} {i j : V}
    (hij : i ≠ j) (hΩ : 0 ≤ Ω i j) (hD : D₁ i j ≤ D₂ i j) :
    generalCostMatrix Ω D₁ P i j ≤ generalCostMatrix Ω D₂ P i j := by
  simp only [generalCostMatrix_apply, ite_eq_right_iff.mpr fun h => absurd h hij]
  linarith [mul_le_mul_of_nonneg_left hD hΩ]

lemma generalCostMatrix_strictMono_D {Ω D₁ D₂ P : Matrix V V ℝ} {i j : V}
    (hij : i ≠ j) (hΩ : 0 < Ω i j) (hD : D₁ i j < D₂ i j) :
    generalCostMatrix Ω D₁ P i j < generalCostMatrix Ω D₂ P i j := by
  simp only [generalCostMatrix_apply, ite_eq_right_iff.mpr fun h => absurd h hij]
  linarith [mul_lt_mul_of_pos_left hD hΩ]

theorem linearCostMatrix_mono_omega_iff {ω₁ ω₂ : ℝ} (D P : Matrix V V ℝ)
    {i j : V} (hij : i ≠ j) (hω : ω₁ < ω₂) :
    linearCostMatrix ω₁ D P i j ≤ linearCostMatrix ω₂ D P i j ↔ 1 - P i j ≤ D i j := by
  simp only [linearCostMatrix_apply, ite_eq_right_iff.mpr fun h => absurd h hij]
  have hdiff :
      ω₂ * D i j + (1 - ω₂) * (1 - P i j) - (ω₁ * D i j + (1 - ω₁) * (1 - P i j)) =
        (ω₂ - ω₁) * (D i j - (1 - P i j)) := by ring
  constructor
  · intro hle
    have hmul : 0 ≤ (ω₂ - ω₁) * (D i j - (1 - P i j)) := by linarith
    have hnonneg : 0 ≤ D i j - (1 - P i j) :=
      nonneg_of_mul_nonneg_right hmul (sub_pos.mpr hω)
    linarith
  · intro hle
    have hmul : 0 ≤ (ω₂ - ω₁) * (D i j - (1 - P i j)) :=
      mul_nonneg (sub_pos.mpr hω).le (sub_nonneg.mpr hle)
    linarith

theorem abs_linearCostMatrix_sub_le (ω₁ ω₂ : ℝ) {D P : Matrix V V ℝ} {i j : V}
    (hD : D i j ∈ Set.Icc (0 : ℝ) 1) (hP : P i j ∈ Set.Icc (0 : ℝ) 1) :
    |linearCostMatrix ω₁ D P i j - linearCostMatrix ω₂ D P i j| ≤ |ω₁ - ω₂| := by
  by_cases hij : i = j
  · simp [hij]
  · simp only [linearCostMatrix_apply, ite_eq_right_iff.mpr fun h => absurd h hij]
    have hfac :
        ω₁ * D i j + (1 - ω₁) * (1 - P i j) - (ω₂ * D i j + (1 - ω₂) * (1 - P i j)) =
          (ω₁ - ω₂) * (D i j - (1 - P i j)) := by ring
    have hbound : |D i j - (1 - P i j)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hD.1, hD.2, hP.1, hP.2]
    rw [hfac, abs_mul]
    exact (mul_le_mul_of_nonneg_left hbound (abs_nonneg _)).trans_eq (mul_one _)

end CostMatrices

section Witness

/-- Four-vertex planar configuration with station `0` at `(0, 0)` and three zone centers at
`(3, 0)`, `(0, 4)`, and `(3, 4)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessCenters : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 0]
  | 1 => !₂[3, 0]
  | 2 => !₂[0, 4]
  | 3 => !₂[3, 4]

/-- Asymmetric zone transition count matrix on `Fin 4` with positive row sums. -/
def witnessCounts : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of ![
    ![0, 3, 1, 0],
    ![0, 0, 2, 2],
    ![1, 0, 0, 1],
    ![2, 0, 0, 0]
  ]

/-- Station-adjusted weight matrix with `(ω_F, ω_Z, ω_L) = (0.2, 0.8, 1)` at station `0`. -/
noncomputable def witnessWeights : Matrix (Fin 4) (Fin 4) ℝ :=
  stationWeightMatrix (0 : Fin 4) (1 / 5) (4 / 5) 1

lemma witnessCounts_row_pos (i : Fin 4) : 0 < ∑ k : Fin 4, witnessCounts i k := by
  fin_cases i <;> decide

theorem witness_transitionMatrix_mem_rowStochastic :
    transitionMatrix witnessCounts ∈ Matrix.rowStochastic ℝ (Fin 4) :=
  transitionMatrix_mem_rowStochastic witnessCounts_row_pos

private lemma dist_witnessCenters_0_1 :
    dist (witnessCenters 0) (witnessCenters 1) = 3 := by
  rw [EuclideanSpace.dist_eq]
  simp [witnessCenters, Fin.sum_univ_two]

private lemma dist_witnessCenters_0_2 :
    dist (witnessCenters 0) (witnessCenters 2) = 4 := by
  rw [EuclideanSpace.dist_eq]
  simp [witnessCenters, Fin.sum_univ_two]

private lemma dist_witnessCenters_0_3 :
    dist (witnessCenters 0) (witnessCenters 3) = 5 := by
  have hsum :
      ∑ i : Fin 2, dist (witnessCenters 0 i) (witnessCenters 3 i) ^ 2 = 25 := by
    simp [witnessCenters, Fin.sum_univ_two]
    norm_num
  rw [EuclideanSpace.dist_eq, hsum, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma dist_witnessCenters_1_2 :
    dist (witnessCenters 1) (witnessCenters 2) = 5 := by
  have hsum :
      ∑ i : Fin 2, dist (witnessCenters 1 i) (witnessCenters 2 i) ^ 2 = 25 := by
    simp [witnessCenters, Fin.sum_univ_two]
    norm_num
  rw [EuclideanSpace.dist_eq, hsum, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma dist_witnessCenters_1_3 :
    dist (witnessCenters 1) (witnessCenters 3) = 4 := by
  rw [EuclideanSpace.dist_eq]
  simp [witnessCenters, Fin.sum_univ_two]

private lemma dist_witnessCenters_2_3 :
    dist (witnessCenters 2) (witnessCenters 3) = 3 := by
  rw [EuclideanSpace.dist_eq]
  simp [witnessCenters, Fin.sum_univ_two]

lemma witness_maxDist : maxMatrixEntry (rawDistMatrix witnessCenters) = 5 := by
  apply le_antisymm
  · refine maxMatrixEntry_le fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp only [rawDistMatrix_apply]
    · simp
    · exact dist_witnessCenters_0_1.le.trans (by norm_num)
    · exact dist_witnessCenters_0_2.le.trans (by norm_num)
    · exact dist_witnessCenters_0_3.le
    · rw [dist_comm]; exact dist_witnessCenters_0_1.le.trans (by norm_num)
    · simp
    · exact dist_witnessCenters_1_2.le
    · exact dist_witnessCenters_1_3.le.trans (by norm_num)
    · rw [dist_comm]; exact dist_witnessCenters_0_2.le.trans (by norm_num)
    · rw [dist_comm]; exact dist_witnessCenters_1_2.le
    · simp
    · exact dist_witnessCenters_2_3.le.trans (by norm_num)
    · rw [dist_comm]; exact dist_witnessCenters_0_3.le
    · rw [dist_comm]; exact dist_witnessCenters_1_3.le.trans (by norm_num)
    · rw [dist_comm]; exact dist_witnessCenters_2_3.le.trans (by norm_num)
    · simp
  · rw [← dist_witnessCenters_0_3]
    exact le_maxMatrixEntry (rawDistMatrix witnessCenters) 0 3

theorem witness_normalizedDist_0_1 :
    normalizedDistMatrix witnessCenters 0 1 = 3 / 5 := by
  rw [normalizedDistMatrix_apply, rawDistMatrix_apply, dist_witnessCenters_0_1, witness_maxDist]

theorem witness_normalizedDist_0_3 :
    normalizedDistMatrix witnessCenters 0 3 = 1 := by
  rw [normalizedDistMatrix_apply, rawDistMatrix_apply, dist_witnessCenters_0_3, witness_maxDist]
  norm_num

theorem witness_cost_0_1 :
    generalCostMatrix witnessWeights (normalizedDistMatrix witnessCenters)
      (transitionMatrix witnessCounts) 0 1 = 8 / 25 := by
  have hP : transitionMatrix witnessCounts 0 1 = 3 / 4 := by
    simp [transitionMatrix_apply, witnessCounts, Fin.sum_univ_four]
    norm_num
  have hΩ : witnessWeights 0 1 = 1 / 5 :=
    stationWeightMatrix_from_station 0 (1 / 5) (4 / 5) 1 (by decide)
  rw [generalCostMatrix_apply, ite_eq_right_iff.mpr (fun h => absurd h (by decide)),
    hΩ, witness_normalizedDist_0_1, hP]
  norm_num

theorem witness_cost_1_2 :
    generalCostMatrix witnessWeights (normalizedDistMatrix witnessCenters)
      (transitionMatrix witnessCounts) 1 2 = 9 / 10 := by
  have hD : normalizedDistMatrix witnessCenters 1 2 = 1 := by
    rw [normalizedDistMatrix_apply, rawDistMatrix_apply, dist_witnessCenters_1_2, witness_maxDist]
    norm_num
  have hP : transitionMatrix witnessCounts 1 2 = 1 / 2 := by
    simp [transitionMatrix_apply, witnessCounts, Fin.sum_univ_four]
    norm_num
  have hΩ : witnessWeights 1 2 = 4 / 5 :=
    stationWeightMatrix_zone_to_zone 0 (1 / 5) (4 / 5) 1 (by decide) (by decide) (by decide)
  rw [generalCostMatrix_apply, ite_eq_right_iff.mpr (fun h => absurd h (by decide)), hΩ, hD, hP]
  norm_num

theorem witness_cost_3_0 :
    generalCostMatrix witnessWeights (normalizedDistMatrix witnessCenters)
      (transitionMatrix witnessCounts) 3 0 = 1 := by
  have hD : normalizedDistMatrix witnessCenters 3 0 = 1 := by
    rw [normalizedDistMatrix_symm, witness_normalizedDist_0_3]
  have hω : witnessWeights 3 0 = 1 :=
    stationWeightMatrix_to_station 0 (1 / 5) (4 / 5) 1 (by decide)
  rw [generalCostMatrix_apply, ite_eq_right_iff.mpr (fun h => absurd h (by decide)), hω, hD]
  norm_num

theorem witness_cost_mem_Icc (i j : Fin 4) :
    generalCostMatrix witnessWeights (normalizedDistMatrix witnessCenters)
      (transitionMatrix witnessCounts) i j ∈ Set.Icc (0 : ℝ) 1 :=
  generalCostMatrix_mem_Icc
    (stationWeightMatrix_mem_Icc 0 (by norm_num) (by norm_num) (by norm_num) i j)
    ⟨normalizedDistMatrix_nonneg witnessCenters i j,
      normalizedDistMatrix_le_one witnessCenters i j⟩
    ⟨transitionMatrix_nonneg witnessCounts i j,
      transitionMatrix_le_one witnessCounts i j⟩

end Witness

end Papers.arxiv_2112_01937
