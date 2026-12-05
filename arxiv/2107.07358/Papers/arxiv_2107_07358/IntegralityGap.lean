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

public import Papers.arxiv_2107_07358.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound on the Integrality Gap of `LP_{k-Means}` (Theorem 2)

Formalizes Section 3 and Theorem 2 (``, `main.tex:132-134`, `main.tex:379-408`) of
Grandoni, Ostrovsky, Rabani, Schulman, and Venkat, *A Refined Approximation for Euclidean
k-Means* (`arXiv:2107.07358`).

## Main definitions

* `Papers.arxiv_2107_07358.pentagonRadius`, `pentagonDiag`: circumradius
  `r = √(2 / (5 - √5))` and diagonal length `d = (1 + √5) / 2` of a regular pentagon of side
  length `1`.
* `Papers.arxiv_2107_07358.pentagonVertex`: the 5 vertices of a regular pentagon of side
  length `1` centered at `c ∈ EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2107_07358.twoPentagonPoint`, `twoPentagonDemands`,
  `twoPentagonMidpoints`: the 10-point two-pentagon instance (`k = 5`) and the 10 consecutive-pair
  midpoints in `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2107_07358.multiPentagonPoint`, `multiPentagonDemands`: the generalized
  `2h`-pentagon instance (`10h` points, `k = 5h`, `main.tex:394`).

## Main results

* `Papers.arxiv_2107_07358.pentagon_opt_k_cost_ge`: optimal `x`-cluster cost lower bounds
  `w(1) = 10 / (5 - √5)`, `w(2) = (10 + √5) / 6`, `w(3) = 1`, `w(4) = 1/2`.
* `Papers.arxiv_2107_07358.theorem_cluster_lp_integrality_gap_lb`: the integrality gap of
  `LP'_{k-Means}` in `ℝ²` is at least `(16 + √5) / 15 > 1.2157`.
* `Papers.arxiv_2107_07358.theorem_integrality_gap_lb`: Theorem 2 (``): the
  integrality gap of `LP_{k-Means}` in `ℝ²` is at least `(16 + √5) / 15 > 1.2157`.
* `Papers.arxiv_2107_07358.theorem_integrality_gap_2h_pentagons`: extension to `2h` pentagons
  (`10h` points, `k = 5h`) for every `h ≥ 1`.
-/

public section

namespace Papers.arxiv_2107_07358

/-- Shorthand for the Euclidean plane `ℝ²` as `EuclideanSpace ℝ (Fin 2)`. -/
public abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Circumradius `r = √(2 / (5 - √5))` of a regular pentagon of side length `1`
(`main.tex:398`). -/
@[expose] noncomputable def pentagonRadius : ℝ :=
  Real.sqrt (2 / (5 - Real.sqrt 5))

/-- Diagonal length `d = (1 + √5) / 2` of a regular pentagon of side length `1`
(`main.tex:398`). -/
@[expose] noncomputable def pentagonDiag : ℝ :=
  (1 + Real.sqrt 5) / 2

private theorem five_sub_sqrt_five_pos : 0 < 5 - Real.sqrt 5 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 5]

/-- Exact squared circumradius `r² = 2 / (5 - √5) = (5 + √5) / 10`. -/
public theorem pentagonRadius_sq : pentagonRadius ^ 2 = 2 / (5 - Real.sqrt 5) := by
  unfold pentagonRadius
  exact Real.sq_sqrt (div_nonneg (by norm_num) five_sub_sqrt_five_pos.le)

/-- Rationalized form `r² = (5 + √5) / 10`. -/
public theorem pentagonRadius_sq_eq : pentagonRadius ^ 2 = (5 + Real.sqrt 5) / 10 := by
  rw [pentagonRadius_sq]
  have hpos := five_sub_sqrt_five_pos
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  field_simp [hpos.ne']
  nlinarith

/-- Exact squared diagonal `d² = (3 + √5) / 2`. -/
public theorem pentagonDiag_sq : pentagonDiag ^ 2 = (3 + Real.sqrt 5) / 2 := by
  unfold pentagonDiag
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Constructor for points in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def mkPlane (x y : ℝ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

/-- Squared Euclidean distance formula in `Plane`. -/
public theorem sqDist_mkPlane (x₁ y₁ x₂ y₂ : ℝ) :
    sqDist (mkPlane x₁ y₁) (mkPlane x₂ y₂) = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  unfold mkPlane
  rw [sqDist_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Vertices of a regular pentagon of side length `1` centered at `(cx, cy)` in `ℝ²`. -/
@[expose] noncomputable def pentagonVertex (cx cy : ℝ) (i : Fin 5) : Plane :=
  mkPlane (cx + pentagonRadius * Real.cos (2 * Real.pi * (i : ℝ) / 5))
          (cy + pentagonRadius * Real.sin (2 * Real.pi * (i : ℝ) / 5))

private theorem cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private theorem cos_four_pi_div_five : Real.cos (4 * Real.pi / 5) = -(1 + Real.sqrt 5) / 4 := by
  have h : 4 * Real.pi / 5 = Real.pi - Real.pi / 5 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_five]
  ring

private theorem cos_six_pi_div_five : Real.cos (6 * Real.pi / 5) = -(1 + Real.sqrt 5) / 4 := by
  have h : 6 * Real.pi / 5 = Real.pi / 5 + Real.pi := by ring
  rw [h, Real.cos_add_pi, Real.cos_pi_div_five]
  ring

private theorem cos_eight_pi_div_five : Real.cos (8 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h : 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by ring
  rw [h, Real.cos_two_pi_sub, cos_two_pi_div_five]

/-- Adjacency relation on `Fin 5` for consecutive vertices of the regular pentagon. -/
@[expose] public def isPentagonAdj (i j : Fin 5) : Bool :=
  (i.val + 1) % 5 == j.val || (j.val + 1) % 5 == i.val

private theorem fin5_ne_add_one (i : Fin 5) : i ≠ i + 1 := by
  fin_cases i <;> decide

private theorem fin5_adj_add_one (i : Fin 5) : isPentagonAdj i (i + 1) = true := by
  fin_cases i <;> decide

private theorem cos_int_two_pi_div_five (k : ℤ) (hlo : -4 ≤ k) (hhi : k ≤ 4) :
    Real.cos ((k : ℝ) * (2 * Real.pi / 5)) =
      if k = 0 then 1
      else if k = 1 ∨ k = -1 ∨ k = 4 ∨ k = -4 then (Real.sqrt 5 - 1) / 4
      else -(1 + Real.sqrt 5) / 4 := by
  have hcase : k = -4 ∨ k = -3 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨
      k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
    rw [show 4 * (2 * Real.pi / 5) = 8 * Real.pi / 5 by ring, cos_eight_pi_div_five]
  · norm_num
    rw [show 3 * (2 * Real.pi / 5) = 6 * Real.pi / 5 by ring, cos_six_pi_div_five]
    ring
  · norm_num
    rw [show 2 * (2 * Real.pi / 5) = 4 * Real.pi / 5 by ring, cos_four_pi_div_five]
    ring
  · norm_num
    exact cos_two_pi_div_five
  · norm_num
  · norm_num
    exact cos_two_pi_div_five
  · norm_num
    rw [show 2 * (2 * Real.pi / 5) = 4 * Real.pi / 5 by ring, cos_four_pi_div_five]
    ring
  · norm_num
    rw [show 3 * (2 * Real.pi / 5) = 6 * Real.pi / 5 by ring, cos_six_pi_div_five]
    ring
  · norm_num
    rw [show 4 * (2 * Real.pi / 5) = 8 * Real.pi / 5 by ring, cos_eight_pi_div_five]

private theorem pentagon_diff_eq_zero (i j : Fin 5) :
    ((i.val : ℤ) - (j.val : ℤ) = 0) ↔ i = j := by
  constructor
  · intro h; exact Fin.ext (by omega)
  · rintro rfl; ring

private theorem pentagon_diff_adj (i j : Fin 5) :
    ((i.val : ℤ) - (j.val : ℤ) = 1 ∨ (i.val : ℤ) - (j.val : ℤ) = -1 ∨
      (i.val : ℤ) - (j.val : ℤ) = 4 ∨ (i.val : ℤ) - (j.val : ℤ) = -4) ↔
      isPentagonAdj i j = true := by
  fin_cases i <;> fin_cases j <;> decide

/-- Exact squared distance between vertices `i` and `j` of a unit-side regular pentagon:
`0` if `i = j`, `1` if consecutive, and `d² = (3 + √5) / 2` if non-consecutive (`main.tex:398`). -/
public theorem sqDist_pentagonVertex (cx cy : ℝ) (i j : Fin 5) :
    sqDist (pentagonVertex cx cy i) (pentagonVertex cx cy j) =
      if i = j then 0 else if isPentagonAdj i j then 1 else pentagonDiag ^ 2 := by
  unfold pentagonVertex
  rw [sqDist_mkPlane]
  have htrig : ∀ a b : ℝ,
      (cx + pentagonRadius * Real.cos a - (cx + pentagonRadius * Real.cos b)) ^ 2 +
        (cy + pentagonRadius * Real.sin a - (cy + pentagonRadius * Real.sin b)) ^ 2 =
        2 * pentagonRadius ^ 2 * (1 - Real.cos (a - b)) := by
    intro a b
    have h1 : (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
        2 * (1 - (Real.cos a * Real.cos b + Real.sin a * Real.sin b)) := by
      have ha := Real.sin_sq_add_cos_sq a
      have hb := Real.sin_sq_add_cos_sq b
      linarith [sq (Real.cos a - Real.cos b), sq (Real.sin a - Real.sin b)]
    rw [← Real.cos_sub] at h1
    calc (cx + pentagonRadius * Real.cos a - (cx + pentagonRadius * Real.cos b)) ^ 2 +
            (cy + pentagonRadius * Real.sin a - (cy + pentagonRadius * Real.sin b)) ^ 2
        = pentagonRadius ^ 2 *
            ((Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2) := by ring
      _ = 2 * pentagonRadius ^ 2 * (1 - Real.cos (a - b)) := by rw [h1]; ring
  rw [htrig, pentagonRadius_sq_eq, pentagonDiag_sq]
  set k : ℤ := (i.val : ℤ) - (j.val : ℤ)
  have hang : 2 * Real.pi * (i : ℝ) / 5 - 2 * Real.pi * (j : ℝ) / 5 =
      (k : ℝ) * (2 * Real.pi / 5) := by
    simp only [k, Int.cast_sub, Int.cast_natCast]
    ring
  rw [hang, cos_int_two_pi_div_five k (by omega) (by omega)]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  by_cases hij : i = j
  · have hk0 : k = 0 := (pentagon_diff_eq_zero i j).mpr hij
    simp only [hij, hk0, ↓reduceIte]
    ring
  · have hk0 : k ≠ 0 := fun h => hij ((pentagon_diff_eq_zero i j).mp h)
    by_cases hadj : isPentagonAdj i j = true
    · have hkadj : k = 1 ∨ k = -1 ∨ k = 4 ∨ k = -4 := (pentagon_diff_adj i j).mpr hadj
      simp only [hij, hk0, hadj, hkadj, ↓reduceIte]
      nlinarith
    · have hkadj : ¬(k = 1 ∨ k = -1 ∨ k = 4 ∨ k = -4) := fun h =>
        hadj ((pentagon_diff_adj i j).mp h)
      simp only [hij, hk0, hadj, hkadj, Bool.false_eq_true, ↓reduceIte]
      nlinarith

/-- Distinct indices in `Fin 5` map to distinct points of the regular pentagon. -/
public theorem pentagonVertex_injective (cx cy : ℝ) :
    Function.Injective (pentagonVertex cx cy) := by
  intro i j hij
  by_contra hne
  have h0 : sqDist (pentagonVertex cx cy i) (pentagonVertex cx cy j) = 0 := by
    rw [hij, sqDist_self]
  rw [sqDist_pentagonVertex] at h0
  simp only [hne, ↓reduceIte] at h0
  split_ifs at h0
  · norm_num at h0
  · rw [pentagonDiag_sq] at h0
    nlinarith [Real.sqrt_nonneg 5]

/-! ### Exact Cluster Costs on a Regular Pentagon -/

private def pentagonAdjPairs (S : Finset (Fin 5)) : ℕ :=
  ∑ i ∈ S, ∑ j ∈ S, if isPentagonAdj i j then 1 else 0

private def pentagonDiagPairs (S : Finset (Fin 5)) : ℕ :=
  ∑ i ∈ S, ∑ j ∈ S, if i ≠ j ∧ !isPentagonAdj i j then 1 else 0

private theorem pentagon_clusterCost_formula (cx cy : ℝ) (S : Finset (Fin 5)) (hS : S.Nonempty) :
    indexedClusterCost S (pentagonVertex cx cy) =
      ((pentagonAdjPairs S : ℝ) + (pentagonDiagPairs S : ℝ) * pentagonDiag ^ 2) /
        (2 * (S.card : ℝ)) := by
  rw [indexedClusterCost_eq_pairwise S hS (pentagonVertex cx cy)]
  have hsum :
      ∑ i ∈ S, ∑ j ∈ S, sqDist (pentagonVertex cx cy i) (pentagonVertex cx cy j) =
        (pentagonAdjPairs S : ℝ) + (pentagonDiagPairs S : ℝ) * pentagonDiag ^ 2 := by
    unfold pentagonAdjPairs pentagonDiagPairs
    push_cast
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [sqDist_pentagonVertex]
    by_cases hij : i = j
    · subst hij
      have hadj : isPentagonAdj i i = false := by fin_cases i <;> decide
      simp [hadj]
    · by_cases hadj : isPentagonAdj i j = true
      · simp [hij, hadj]
      · simp [hij, hadj]
  rw [hsum]
  ring

private theorem pentagon_pairs_card2 :
    ∀ S : Finset (Fin 5), S.card = 2 →
      pentagonAdjPairs S + pentagonDiagPairs S = 2 := by
  decide

private theorem pentagon_pairs_card3 :
    ∀ S : Finset (Fin 5), S.card = 3 →
      pentagonAdjPairs S + pentagonDiagPairs S = 6 ∧ pentagonAdjPairs S ≤ 4 := by
  decide

private theorem pentagon_pairs_card4 :
    ∀ S : Finset (Fin 5), S.card = 4 →
      pentagonAdjPairs S = 6 ∧ pentagonDiagPairs S = 6 := by
  decide

private theorem pentagon_pairs_card5 :
    ∀ S : Finset (Fin 5), S.card = 5 →
      pentagonAdjPairs S = 10 ∧ pentagonDiagPairs S = 10 := by
  decide

/-- Lower bound on the cluster cost of any subset `S` of a unit-side regular pentagon as a
function of `|S|` (`main.tex:398-405`). -/
public theorem pentagon_subset_cost_ge (cx cy : ℝ) (S : Finset (Fin 5)) :
    (S.card = 2 → (1 : ℝ) / 2 ≤ indexedClusterCost S (pentagonVertex cx cy)) ∧
    (S.card = 3 → (7 + Real.sqrt 5) / 6 ≤ indexedClusterCost S (pentagonVertex cx cy)) ∧
    (S.card = 4 → (15 + 3 * Real.sqrt 5) / 8 = indexedClusterCost S (pentagonVertex cx cy)) ∧
    (S.card = 5 → (5 + Real.sqrt 5) / 2 = indexedClusterCost S (pentagonVertex cx cy)) := by
  have hd2 : pentagonDiag ^ 2 = (3 + Real.sqrt 5) / 2 := pentagonDiag_sq
  have h1_le_d2 : (1 : ℝ) ≤ pentagonDiag ^ 2 := by
    rw [hd2]
    have h5 : (2 : ℝ) ≤ Real.sqrt 5 := by
      have : (2 : ℝ) ^ 2 ≤ Real.sqrt 5 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 5]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hc
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rw [pentagon_clusterCost_formula cx cy S hne, hc]
    have htot := pentagon_pairs_card2 S hc
    have htotR : (pentagonAdjPairs S : ℝ) + (pentagonDiagPairs S : ℝ) = 2 := by
      exact_mod_cast htot
    have hnn : (0 : ℝ) ≤ pentagonDiagPairs S := Nat.cast_nonneg _
    have hnum : (2 : ℝ) ≤ (pentagonAdjPairs S : ℝ) + (pentagonDiagPairs S : ℝ) * pentagonDiag ^ 2 :=
      by nlinarith
    norm_num at *
    linarith
  · intro hc
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rw [pentagon_clusterCost_formula cx cy S hne, hc]
    obtain ⟨htot, hadj⟩ := pentagon_pairs_card3 S hc
    have htotR : (pentagonAdjPairs S : ℝ) + (pentagonDiagPairs S : ℝ) = 6 := by
      exact_mod_cast htot
    have hadjR : (pentagonAdjPairs S : ℝ) ≤ 4 := by exact_mod_cast hadj
    have hnum : 4 + 2 * pentagonDiag ^ 2 ≤
        (pentagonAdjPairs S : ℝ) + (pentagonDiagPairs S : ℝ) * pentagonDiag ^ 2 := by
      nlinarith
    rw [hd2] at hnum ⊢
    norm_num at *
    linarith
  · intro hc
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rw [pentagon_clusterCost_formula cx cy S hne, hc]
    obtain ⟨ha, hd⟩ := pentagon_pairs_card4 S hc
    rw [ha, hd, hd2]
    norm_num
    ring
  · intro hc
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rw [pentagon_clusterCost_formula cx cy S hne, hc]
    obtain ⟨ha, hd⟩ := pentagon_pairs_card5 S hc
    rw [ha, hd, hd2]
    norm_num
    ring

/-- The linear supporting function `L(x) = 1 + ((4 + √5) / 6) * (3 - x)` that lower-bounds the
optimal `x`-cluster cost `w(x)` of a single unit-side regular pentagon for every `x ≥ 1` and is
tight at `x = 2` (`w(2) = (10 + √5) / 6`) and `x = 3` (`w(3) = 1`). -/
@[expose] noncomputable def pentagonSupportLine (x : ℕ) : ℝ :=
  1 + ((4 + Real.sqrt 5) / 6) * (3 - (x : ℝ))

private theorem sqrt_five_bounds : (2.23 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.24 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

/-- Lower bound on the cost of any center set `S` on a single regular pentagon of side length `1`:
* for `|S| = 1`: cost `≥ (5 + √5) / 2 = 10 / (5 - √5) = w(1)`;
* for `|S| = 2`: cost `≥ (10 + √5) / 6 = w(2)`;
* for `|S| = 3`: cost `≥ 1 = w(3)`;
* for `|S| = 4`: cost `≥ 1/2 = w(4)`;
* for every `|S| ≥ 1`: cost `≥ pentagonSupportLine |S|`. -/
public theorem pentagon_opt_k_cost_ge (cx cy : ℝ) {S : Finset Plane} (hS : S.Nonempty) :
    (S.card = 1 → (5 + Real.sqrt 5) / 2 ≤ indexedKMeansCost Finset.univ (pentagonVertex cx cy) S) ∧
    (S.card = 2 → (10 + Real.sqrt 5) / 6 ≤ indexedKMeansCost Finset.univ (pentagonVertex cx cy) S) ∧
    (S.card = 3 → (1 : ℝ) ≤ indexedKMeansCost Finset.univ (pentagonVertex cx cy) S) ∧
    (S.card = 4 → (1 : ℝ) / 2 ≤ indexedKMeansCost Finset.univ (pentagonVertex cx cy) S) ∧
    pentagonSupportLine S.card ≤ indexedKMeansCost Finset.univ (pentagonVertex cx cy) S := by
  classical
  -- Partition `Fin 5` by nearest center in `S`.
  have hnear : ∀ i : Fin 5, ∃ s ∈ S, sqDistToSet (pentagonVertex cx cy i) S =
      sqDist (pentagonVertex cx cy i) s :=
    fun i => exists_mem_sqDistToSet_eq (pentagonVertex cx cy i) hS
  let assign : Fin 5 → Plane := fun i => (hnear i).choose
  have hassign_mem : ∀ i : Fin 5, assign i ∈ S := fun i => (hnear i).choose_spec.1
  have hassign_eq : ∀ i : Fin 5, sqDistToSet (pentagonVertex cx cy i) S =
      sqDist (pentagonVertex cx cy i) (assign i) := fun i => (hnear i).choose_spec.2
  let cell (s : Plane) : Finset (Fin 5) := Finset.univ.filter (fun i => assign i = s)
  have hcost_decomp :
      indexedKMeansCost Finset.univ (pentagonVertex cx cy) S =
        ∑ s ∈ S, ∑ i ∈ cell s, sqDist (pentagonVertex cx cy i) s := by
    rw [indexedKMeansCost_eq_sum]
    calc ∑ i : Fin 5, sqDistToSet (pentagonVertex cx cy i) S
        = ∑ i : Fin 5, sqDist (pentagonVertex cx cy i) (assign i) :=
            Finset.sum_congr rfl fun i _ => hassign_eq i
      _ = ∑ s ∈ S, ∑ i ∈ Finset.univ.filter (fun i => assign i = s),
            sqDist (pentagonVertex cx cy i) (assign i) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := assign) (fun i _ => hassign_mem i)]
      _ = ∑ s ∈ S, ∑ i ∈ cell s, sqDist (pentagonVertex cx cy i) s := by
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i hi => ?_
            rw [(Finset.mem_filter.mp hi).2]
  have hcell_ge : ∀ s ∈ S,
      indexedClusterCost (cell s) (pentagonVertex cx cy) ≤
        ∑ i ∈ cell s, sqDist (pentagonVertex cx cy i) s := by
    intro s _
    by_cases hne : (cell s).Nonempty
    · exact indexedClusterCost_le_sum_sqDist (cell s) hne (pentagonVertex cx cy) s
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, indexedClusterCost_eq_sum]
      simp
  have hcost_ge_sum :
      ∑ s ∈ S, indexedClusterCost (cell s) (pentagonVertex cx cy) ≤
        indexedKMeansCost Finset.univ (pentagonVertex cx cy) S := by
    rw [hcost_decomp]
    exact Finset.sum_le_sum hcell_ge
  have hcard_sum : ∑ s ∈ S, (cell s).card = 5 := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin 5)))
      (t := S) (f := assign) (fun i _ => hassign_mem i)
    simpa [cell] using this.symm
  -- Lower bound each cell's cluster cost by a clean function `f(c)` of its size `c`:
  -- `f(0) = 0, f(1) = 0, f(2) = 1/2, f(3) = (7 + √5)/6, f(4) = (15 + 3√5)/8, f(5) = (5 + √5)/2`.
  let f : ℕ → ℝ := fun c =>
    if c = 2 then 1 / 2
    else if c = 3 then (7 + Real.sqrt 5) / 6
    else if c = 4 then (15 + 3 * Real.sqrt 5) / 8
    else if c = 5 then (5 + Real.sqrt 5) / 2
    else 0
  have hf_nonneg : ∀ c : ℕ, 0 ≤ f c := by
    intro c
    dsimp only [f]
    have hnn := Real.sqrt_nonneg 5
    split_ifs <;> linarith
  have hf_ge_half : ∀ c : ℕ, 2 ≤ c → c ≤ 5 → (1 : ℝ) / 2 ≤ f c := by
    intro c h1 h2
    have ⟨hs5_lo, _⟩ := sqrt_five_bounds
    interval_cases c
    · dsimp only [f]; norm_num
    · dsimp only [f]; norm_num; linarith
    · dsimp only [f]; norm_num; linarith
    · dsimp only [f]; norm_num; linarith
  have hcell_f : ∀ s ∈ S, f (cell s).card ≤ indexedClusterCost (cell s) (pentagonVertex cx cy) := by
    intro s _
    have hle5 : (cell s).card ≤ 5 := by
      have : (cell s).card ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_univ _
      simpa using this
    have hsub := pentagon_subset_cost_ge cx cy (cell s)
    rcases Nat.le_succ_iff.mp hle5 with h4 | h5
    · rcases Nat.le_succ_iff.mp h4 with h3 | h4'
      · rcases Nat.le_succ_iff.mp h3 with h2 | h3'
        · rcases Nat.le_succ_iff.mp h2 with h1 | h2'
          · rcases Nat.le_succ_iff.mp h1 with h0 | h1'
            · rw [Nat.le_zero.mp h0]; dsimp only [f]; norm_num
              exact indexedClusterCost_nonneg _ _
            · rw [h1']; dsimp only [f]; norm_num
              exact indexedClusterCost_nonneg _ _
          · rw [h2']; dsimp only [f]; norm_num
            exact hsub.1 h2'
        · rw [h3']; dsimp only [f]; norm_num
          exact hsub.2.1 h3'
      · rw [h4']; dsimp only [f]; norm_num
        exact (hsub.2.2.1 h4').le
    · rw [h5]; dsimp only [f]; norm_num
      exact (hsub.2.2.2 h5).le
  have hcost_ge_f : ∑ s ∈ S, f (cell s).card ≤
      indexedKMeansCost Finset.univ (pentagonVertex cx cy) S :=
    (Finset.sum_le_sum hcell_f).trans hcost_ge_sum
  have ⟨hs5_lo, hs5_hi⟩ := sqrt_five_bounds
  -- For `c = 1`: `w(1)`
  have hw1 : S.card = 1 →
      (5 + Real.sqrt 5) / 2 ≤ indexedKMeansCost Finset.univ (pentagonVertex cx cy) S := by
    intro h1
    obtain ⟨s₀, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.sum_singleton] at hcard_sum hcost_ge_f
    rw [hcard_sum] at hcost_ge_f
    simpa [f] using hcost_ge_f
  -- For `c = 2`: check all `(a, b)` with `a + b = 5`
  have hw2 : S.card = 2 →
      (10 + Real.sqrt 5) / 6 ≤ indexedKMeansCost Finset.univ (pentagonVertex cx cy) S := by
    intro h2
    obtain ⟨s₁, s₂, hne, rfl⟩ := Finset.card_eq_two.mp h2
    rw [Finset.sum_pair hne] at hcard_sum hcost_ge_f
    set a := (cell s₁).card
    set b := (cell s₂).card
    have hfb : (10 + Real.sqrt 5) / 6 ≤ f a + f b := by
      have ha : a ≤ 5 := by omega
      have hb : b ≤ 5 := by omega
      interval_cases a <;> interval_cases b <;> (try omega) <;>
        (dsimp only [f]; norm_num; linarith)
    exact hfb.trans hcost_ge_f
  -- For `c = 3`: check all `(a, b, c)` with `a + b + c = 5`
  have hw3 : S.card = 3 →
      (1 : ℝ) ≤ indexedKMeansCost Finset.univ (pentagonVertex cx cy) S := by
    intro h3
    obtain ⟨s₁, s₂, s₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp h3
    have hsum_eq : ∀ g : Plane → ℝ, ∑ s ∈ ({s₁, s₂, s₃} : Finset Plane), g s =
        g s₁ + g s₂ + g s₃ := by
      intro g
      rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, add_assoc]
    have hc3 : (cell s₁).card + (cell s₂).card + (cell s₃).card = 5 := by
      rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hcard_sum
      omega
    have hf3 : f (cell s₁).card + f (cell s₂).card + f (cell s₃).card ≤
        indexedKMeansCost Finset.univ (pentagonVertex cx cy) {s₁, s₂, s₃} := by
      simpa only [hsum_eq] using hcost_ge_f
    set a := (cell s₁).card
    set b := (cell s₂).card
    set c := (cell s₃).card
    have hf_ge_one : ∀ x : ℕ, 3 ≤ x → x ≤ 5 → (1 : ℝ) ≤ f x := by
      intro x hx1 hx2
      interval_cases x
      · dsimp only [f]; norm_num; linarith
      · dsimp only [f]; norm_num; linarith
      · dsimp only [f]; norm_num; linarith
    have hf2 : f 2 = 1 / 2 := by dsimp only [f]; norm_num
    have hfb : (1 : ℝ) ≤ f a + f b + f c := by
      have ha_nn := hf_nonneg a
      have hb_nn := hf_nonneg b
      have hc_nn := hf_nonneg c
      by_cases ha3 : 3 ≤ a
      · linarith [hf_ge_one a ha3 (by omega)]
      · by_cases hb3 : 3 ≤ b
        · linarith [hf_ge_one b hb3 (by omega)]
        · by_cases hc3' : 3 ≤ c
          · linarith [hf_ge_one c hc3' (by omega)]
          · have h2 : (a = 2 ∧ b = 2) ∨ (a = 2 ∧ c = 2) ∨ (b = 2 ∧ c = 2) := by omega
            rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hc2⟩ | ⟨hb2, hc2⟩
            · rw [ha2, hb2]; linarith [hf2]
            · rw [ha2, hc2]; linarith [hf2]
            · rw [hb2, hc2]; linarith [hf2]
    exact hfb.trans hf3
  -- For `c = 4`: pigeonhole gives some cell of size `≥ 2`
  have hw4 : S.card = 4 →
      (1 : ℝ) / 2 ≤ indexedKMeansCost Finset.univ (pentagonVertex cx cy) S := by
    intro h4
    have hex : ∃ s ∈ S, 2 ≤ (cell s).card := by
      by_contra hall
      push Not at hall
      have hle : ∑ s ∈ S, (cell s).card ≤ ∑ _s ∈ S, 1 :=
        Finset.sum_le_sum fun s hs => Nat.lt_succ_iff.mp (hall s hs)
      simp only [Finset.sum_const, smul_eq_mul, mul_one, h4] at hle
      omega
    obtain ⟨s₀, hs₀, hge2⟩ := hex
    have hle5 : (cell s₀).card ≤ 5 := by
      have : (cell s₀).card ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_univ _
      simpa using this
    have hsingle : (1 : ℝ) / 2 ≤ f (cell s₀).card := hf_ge_half _ hge2 hle5
    have hle_sum : f (cell s₀).card ≤ ∑ s ∈ S, f (cell s).card :=
      Finset.single_le_sum (fun s _ => hf_nonneg (cell s).card) hs₀
    exact hsingle.trans (hle_sum.trans hcost_ge_f)
  -- Supporting line bound for ALL `S.card ≥ 1`:
  have hsupp : pentagonSupportLine S.card ≤
      indexedKMeansCost Finset.univ (pentagonVertex cx cy) S := by
    unfold pentagonSupportLine
    by_cases h5 : 4 ≤ S.card
    · have h4R : (4 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h5
      have hneg : 1 + (4 + Real.sqrt 5) / 6 * (3 - (S.card : ℝ)) ≤ 0 := by nlinarith
      exact hneg.trans (indexedKMeansCost_nonneg _ _ _)
    · have hpos : 1 ≤ S.card := Finset.card_pos.mpr hS
      have hle3 : S.card ≤ 3 := by omega
      interval_cases hc : S.card
      · have h1 := hw1 rfl; norm_num; linarith
      · have h2 := hw2 rfl; norm_num; linarith
      · have h3 := hw3 rfl; norm_num; linarith
  exact ⟨hw1, hw2, hw3, hw4, hsupp⟩

/-! ### Generalized `2h`-Pentagon Instance (`h ≥ 1`) and Two-Pentagon Instance (`h = 1`) -/

/-- The `10 h` points of `2 h` unit-side regular pentagons placed along the `x`-axis at centers
`(20 * r, 0)` for `r ∈ Fin (2 * h)` (`main.tex:394`). -/
@[expose] noncomputable def multiPentagonPoint (h : ℕ) (p : Fin (2 * h) × Fin 5) : Plane :=
  pentagonVertex (20 * (p.1 : ℝ)) 0 p.2

/-- Midpoint of consecutive vertices `j` and `j + 1` in pentagon `r`. -/
@[expose] noncomputable def multiPentagonMidpoint (h : ℕ) (p : Fin (2 * h) × Fin 5) : Plane :=
  ((1 / 2 : ℝ) • (multiPentagonPoint h p + multiPentagonPoint h (p.1, p.2 + 1)))

private theorem pentagonRadius_lt_one : pentagonRadius < 1 := by
  have hsq : pentagonRadius ^ 2 < 1 := by
    rw [pentagonRadius_sq_eq]
    have ⟨_, hhi⟩ := sqrt_five_bounds
    linarith
  have hnn : 0 ≤ pentagonRadius := Real.sqrt_nonneg _
  nlinarith

/-- Any two vertices in distinct pentagons have squared distance at least `324`. -/
public theorem sqDist_multiPentagon_distinct (h : ℕ) {p q : Fin (2 * h) × Fin 5}
    (hne : p.1 ≠ q.1) :
    324 ≤ sqDist (multiPentagonPoint h p) (multiPentagonPoint h q) := by
  unfold multiPentagonPoint pentagonVertex
  rw [sqDist_mkPlane]
  have hr : pentagonRadius < 1 := pentagonRadius_lt_one
  have hr_nn : 0 ≤ pentagonRadius := Real.sqrt_nonneg _
  have hcos1 : |Real.cos (2 * Real.pi * (p.2 : ℝ) / 5)| ≤ 1 := Real.abs_cos_le_one _
  have hcos2 : |Real.cos (2 * Real.pi * (q.2 : ℝ) / 5)| ≤ 1 := Real.abs_cos_le_one _
  have hdiff_nat : 1 ≤ |(p.1 : ℝ) - (q.1 : ℝ)| := by
    have hne' : p.1.val ≠ q.1.val := fun heq => hne (Fin.ext heq)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · have : (p.1.val : ℝ) + 1 ≤ (q.1.val : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]
      linarith
    · have : (q.1.val : ℝ) + 1 ≤ (p.1.val : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]
      linarith
  set dx : ℝ :=
    (20 * (p.1 : ℝ) + pentagonRadius * Real.cos (2 * Real.pi * (p.2 : ℝ) / 5)) -
    (20 * (q.1 : ℝ) + pentagonRadius * Real.cos (2 * Real.pi * (q.2 : ℝ) / 5))
  have hx : 18 ≤ |dx| := by
    have hc1 : |pentagonRadius * Real.cos (2 * Real.pi * (p.2 : ℝ) / 5)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hr_nn]
      nlinarith
    have hc2 : |pentagonRadius * Real.cos (2 * Real.pi * (q.2 : ℝ) / 5)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hr_nn]
      nlinarith
    rcases le_total (p.1 : ℝ) (q.1 : ℝ) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdiff_nat
      rw [abs_le] at hc1 hc2
      have hneg : dx ≤ -18 := by dsimp only [dx]; linarith
      rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdiff_nat
      rw [abs_le] at hc1 hc2
      have hpos : 18 ≤ dx := by dsimp only [dx]; linarith
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hxsq : 324 ≤ dx ^ 2 := by
    have hsq : (18 : ℝ) ^ 2 ≤ dx ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (by norm_num)]; exact hx)
    linarith
  nlinarith [sq_nonneg (0 + pentagonRadius * Real.sin (2 * Real.pi * (p.2 : ℝ) / 5) -
    (0 + pentagonRadius * Real.sin (2 * Real.pi * (q.2 : ℝ) / 5)))]

/-- Distinct `(r, j)` indices map to distinct points in `multiPentagonPoint h`. -/
public theorem multiPentagonPoint_injective (h : ℕ) :
    Function.Injective (multiPentagonPoint h) := by
  intro p q hpq
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 = q.2 := by
      apply pentagonVertex_injective (20 * (p.1 : ℝ)) 0
      simpa only [multiPentagonPoint, h1] using hpq
    exact Prod.ext h1 h2
  · have hge := sqDist_multiPentagon_distinct h h1
    rw [hpq, sqDist_self] at hge
    linarith

/-- Squared distance from each endpoint of a consecutive pentagon edge to its midpoint is `1/4`. -/
public theorem sqDist_multiPentagon_midpoint (h : ℕ) (r : Fin (2 * h)) (j : Fin 5) :
    sqDist (multiPentagonPoint h (r, j)) (multiPentagonMidpoint h (r, j)) = 1 / 4 ∧
    sqDist (multiPentagonPoint h (r, j + 1)) (multiPentagonMidpoint h (r, j)) = 1 / 4 := by
  have hadj : isPentagonAdj j (j + 1) = true := fin5_adj_add_one j
  have hne : j ≠ j + 1 := fin5_ne_add_one j
  have hedge : sqDist (multiPentagonPoint h (r, j)) (multiPentagonPoint h (r, j + 1)) = 1 := by
    unfold multiPentagonPoint
    rw [sqDist_pentagonVertex]
    simp only [hne, hadj, ↓reduceIte]
  have hdiff1 : multiPentagonPoint h (r, j) - multiPentagonMidpoint h (r, j) =
      (1 / 2 : ℝ) • (multiPentagonPoint h (r, j) - multiPentagonPoint h (r, j + 1)) := by
    unfold multiPentagonMidpoint
    rw [smul_add, smul_sub]
    module
  have hdiff2 : multiPentagonPoint h (r, j + 1) - multiPentagonMidpoint h (r, j) =
      (1 / 2 : ℝ) • (multiPentagonPoint h (r, j + 1) - multiPentagonPoint h (r, j)) := by
    unfold multiPentagonMidpoint
    rw [smul_add, smul_sub]
    module
  constructor
  · rw [sqDist_eq_norm_sq] at hedge ⊢
    rw [hdiff1, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, hedge]
    norm_num
  · rw [sqDist_eq_norm_sq] at hedge ⊢
    rw [hdiff2, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow,
      norm_sub_rev, hedge]
    norm_num

/-- Optimal `5h`-Means cost on `2h` separated unit-side regular pentagons is at least
`h * (16 + √5) / 6` (`main.tex:394-405`). -/
public theorem optKMeansCost_multiPentagon_ge (h : ℕ) (hh : 1 ≤ h) :
    (h : ℝ) * ((16 + Real.sqrt 5) / 6) ≤
      optKMeansCost Finset.univ (multiPentagonPoint h) (5 * h) := by
  classical
  have hk : 1 ≤ 5 * h := by omega
  apply le_optKMeansCost Finset.univ (multiPentagonPoint h) hk
  intro S hSne hScard
  -- Partition each demand `(r, j)` to its nearest center `assign (r, j) ∈ S`.
  have hnear : ∀ p : Fin (2 * h) × Fin 5,
      ∃ s ∈ S, sqDistToSet (multiPentagonPoint h p) S = sqDist (multiPentagonPoint h p) s :=
    fun p => exists_mem_sqDistToSet_eq (multiPentagonPoint h p) hSne
  let assign : Fin (2 * h) × Fin 5 → Plane := fun p => (hnear p).choose
  have hassign_mem : ∀ p, assign p ∈ S := fun p => (hnear p).choose_spec.1
  have hassign_eq : ∀ p, sqDistToSet (multiPentagonPoint h p) S =
      sqDist (multiPentagonPoint h p) (assign p) := fun p => (hnear p).choose_spec.2
  -- For each pentagon `r`, let `Sr r ⊆ S` be the centers assigned to at least one vertex of `r`.
  let Sr (r : Fin (2 * h)) : Finset Plane := Finset.univ.image (fun j : Fin 5 => assign (r, j))
  have hSr_ne : ∀ r, (Sr r).Nonempty := fun r =>
    ⟨assign (r, 0), Finset.mem_image_of_mem _ (by simp)⟩
  have hSr_sub : ∀ r, Sr r ⊆ S := by
    intro r s hs
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
    exact hassign_mem (r, j)
  -- For each pentagon `r`, cost on pentagon `r` is at least `indexedKMeansCost` on `Sr r`.
  have hpent_cost : ∀ r : Fin (2 * h),
      indexedKMeansCost Finset.univ (pentagonVertex (20 * (r : ℝ)) 0) (Sr r) ≤
        ∑ j : Fin 5, sqDistToSet (multiPentagonPoint h (r, j)) S := by
    intro r
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hassign_eq (r, j)]
    exact sqDistToSet_le (multiPentagonPoint h (r, j)) (Finset.mem_image_of_mem _ (by simp))
  -- Total cost equals sum over pentagons `r`.
  have htot_eq :
      indexedKMeansCost Finset.univ (multiPentagonPoint h) S =
        ∑ r : Fin (2 * h), ∑ j : Fin 5, sqDistToSet (multiPentagonPoint h (r, j)) S := by
    rw [indexedKMeansCost_eq_sum]
    exact Fintype.sum_prod_type _
  -- Assign each center `s ∈ S` to its unique close pentagon (if any has a vertex within `< 81`).
  -- Any two vertices from distinct pentagons have squared distance `≥ 324`, so at most one
  -- pentagon can have a vertex within `< 81` of `s`. Let `Sr' r` be the centers owned by `r`.
  have howner : ∀ s ∈ S,
      ∀ (r₁ r₂ : Fin (2 * h)) (j₁ j₂ : Fin 5),
        r₁ ≠ r₂ →
        81 ≤ sqDist (multiPentagonPoint h (r₁, j₁)) s ∨
        81 ≤ sqDist (multiPentagonPoint h (r₂, j₂)) s := by
    intro s _ r₁ r₂ j₁ j₂ hne
    have hdist : 324 ≤ sqDist (multiPentagonPoint h (r₁, j₁)) (multiPentagonPoint h (r₂, j₂)) :=
      sqDist_multiPentagon_distinct h hne
    have htri := sqDist_triangle_two (multiPentagonPoint h (r₁, j₁)) s
      (multiPentagonPoint h (r₂, j₂))
    rw [sqDist_comm s] at htri
    by_contra hboth
    push Not at hboth
    linarith
  -- For each `s ∈ S`, pick a pentagon `owner s` having a vertex within `< 81` squared distance.
  have hfin_ne : Nonempty (Fin (2 * h)) := ⟨⟨0, by omega⟩⟩
  let hasClose (s : Plane) : Prop :=
    ∃ r : Fin (2 * h), ∃ j : Fin 5, sqDist (multiPentagonPoint h (r, j)) s < 81
  let owner (s : Plane) : Fin (2 * h) :=
    if hc : hasClose s then hc.choose else ⟨0, by omega⟩
  have hclose_eq_owner : ∀ s ∈ S, ∀ r j,
      sqDist (multiPentagonPoint h (r, j)) s < 81 → r = owner s := by
    intro s hs r j hlt
    have hc : hasClose s := ⟨r, j, hlt⟩
    have hown : ∃ j₀ : Fin 5, sqDist (multiPentagonPoint h (owner s, j₀)) s < 81 := by
      simpa only [owner, hc, ↓reduceDIte] using hc.choose_spec
    obtain ⟨j₀, hj₀⟩ := hown
    by_contra hne
    rcases howner s hs r (owner s) j j₀ hne with h1 | h2 <;> linarith
  let Sr' (r : Fin (2 * h)) : Finset Plane := (Sr r).filter (fun s => owner s = r)
  -- `Sr'` are pairwise disjoint subsets of `S`, so `∑ r, (Sr' r).card ≤ S.card ≤ 5 * h`.
  have hdisj_sum : ∑ r : Fin (2 * h), (Sr' r).card ≤ S.card := by
    calc ∑ r : Fin (2 * h), (Sr' r).card
        ≤ ∑ r : Fin (2 * h), (S.filter (fun s => owner s = r)).card := by
            refine Finset.sum_le_sum fun r _ => Finset.card_le_card ?_
            intro s hs
            obtain ⟨hsSr, hown⟩ := Finset.mem_filter.mp hs
            exact Finset.mem_filter.mpr ⟨hSr_sub r hsSr, hown⟩
      _ = S.card := by
            symm
            exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hsum'_le : ∑ r : Fin (2 * h), (Sr' r).card ≤ 5 * h := hdisj_sum.trans hScard
  -- For every pentagon `r`, cost on `r` is at least `pentagonSupportLine (Sr' r).card`.
  have hpent_supp : ∀ r : Fin (2 * h),
      pentagonSupportLine (Sr' r).card ≤
        ∑ j : Fin 5, sqDistToSet (multiPentagonPoint h (r, j)) S := by
    intro r
    by_cases hall : ∀ j : Fin 5, owner (assign (r, j)) = r
    · have hEq : Sr' r = Sr r := by
        ext s
        simp only [Sr', Finset.mem_filter, and_iff_left_iff_imp]
        intro hs
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
        exact hall j
      rw [hEq]
      exact (pentagon_opt_k_cost_ge (20 * (r : ℝ)) 0 (hSr_ne r)).2.2.2.2.trans (hpent_cost r)
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have hge81 : 81 ≤ sqDist (multiPentagonPoint h (r, j₀)) (assign (r, j₀)) := by
        by_contra hlt
        push Not at hlt
        exact hj₀ (hclose_eq_owner (assign (r, j₀)) (hassign_mem (r, j₀)) r j₀ hlt).symm
      have hge81' : 81 ≤ ∑ j : Fin 5, sqDistToSet (multiPentagonPoint h (r, j)) S := by
        calc (81 : ℝ) ≤ sqDist (multiPentagonPoint h (r, j₀)) (assign (r, j₀)) := hge81
          _ = sqDistToSet (multiPentagonPoint h (r, j₀)) S := (hassign_eq (r, j₀)).symm
          _ ≤ ∑ j : Fin 5, sqDistToSet (multiPentagonPoint h (r, j)) S :=
              Finset.single_le_sum (fun j _ => sqDistToSet_nonneg _ _) (Finset.mem_univ j₀)
      have hline_lt : pentagonSupportLine (Sr' r).card ≤ 81 := by
        unfold pentagonSupportLine
        have ⟨_, hhi⟩ := sqrt_five_bounds
        have hnn : (0 : ℝ) ≤ (Sr' r).card := Nat.cast_nonneg _
        nlinarith
      exact hline_lt.trans hge81'
  calc (h : ℝ) * ((16 + Real.sqrt 5) / 6)
      = (2 * (h : ℝ)) + ((4 + Real.sqrt 5) / 6) * (6 * (h : ℝ) - 5 * (h : ℝ)) := by ring
    _ ≤ (2 * (h : ℝ)) + ((4 + Real.sqrt 5) / 6) *
          (6 * (h : ℝ) - (∑ r : Fin (2 * h), ((Sr' r).card : ℝ))) := by
          have hleR : (∑ r : Fin (2 * h), ((Sr' r).card : ℝ)) ≤ 5 * (h : ℝ) := by
            exact_mod_cast hsum'_le
          have hpos : 0 ≤ (4 + Real.sqrt 5) / 6 := by positivity
          nlinarith
    _ = ∑ r : Fin (2 * h), pentagonSupportLine (Sr' r).card := by
          unfold pentagonSupportLine
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
    _ ≤ ∑ r : Fin (2 * h), ∑ j : Fin 5, sqDistToSet (multiPentagonPoint h (r, j)) S :=
          Finset.sum_le_sum fun r _ => hpent_supp r
    _ = indexedKMeansCost Finset.univ (multiPentagonPoint h) S := htot_eq.symm

/-- Feasible fractional solution to `LP_{k-Means}` on the `2h`-pentagon instance (`k = 5h`)
using the `10h` midpoints of consecutive vertices, with exact cost `(5 / 2) * h`
(`main.tex:396`, `main.tex:407`). -/
public theorem optKMeansLP_multiPentagon_le (h : ℕ) {F : Finset Plane}
    (hmid : ∀ p : Fin (2 * h) × Fin 5, multiPentagonMidpoint h p ∈ F) :
    optKMeansLP F Finset.univ (fun p f => sqDist (multiPentagonPoint h p) f) (5 * h) ≤
      (5 / 2 : ℝ) * (h : ℝ) := by
  classical
  -- Map each consecutive pair `(r, j)` to its midpoint `m (r, j) ∈ F`.
  -- Verify `multiPentagonMidpoint h` is injective so the `10h` midpoints are distinct!
  have hmid_inj : Function.Injective (multiPentagonMidpoint h) := by
    intro p q hpq
    -- First show `p.1 = q.1`: midpoint is within distance `1` of its pentagon's vertices.
    have hp1 : sqDist (multiPentagonPoint h p) (multiPentagonMidpoint h p) = 1 / 4 :=
      (sqDist_multiPentagon_midpoint h p.1 p.2).1
    have hq1 : sqDist (multiPentagonPoint h q) (multiPentagonMidpoint h q) = 1 / 4 :=
      (sqDist_multiPentagon_midpoint h q.1 q.2).1
    have h1 : p.1 = q.1 := by
      by_contra hne
      have hge := sqDist_multiPentagon_distinct h hne
      have htri := sqDist_triangle_two (multiPentagonPoint h p) (multiPentagonMidpoint h p)
        (multiPentagonPoint h q)
      rw [hpq, sqDist_comm (multiPentagonMidpoint h q)] at htri
      rw [hpq] at hp1
      linarith
    have h2 : p.2 = q.2 := by
      rcases p with ⟨r, i⟩
      rcases q with ⟨r', j⟩
      dsimp only at h1 hpq
      subst h1
      have hpar : ∀ a b c : Plane,
          sqDist a ((1 / 2 : ℝ) • (b + c)) =
            (sqDist a b + sqDist a c) / 2 - sqDist b c / 4 := by
        intro a b c
        have h1' : a - (1 / 2 : ℝ) • (b + c) = (1 / 2 : ℝ) • ((a - b) + (a - c)) := by
          rw [smul_add, smul_add]; module
        have hpl := parallelogram_law_with_norm ℝ (a - b) (a - c)
        have hsub : (a - b) - (a - c) = c - b := by abel
        rw [sqDist_eq_norm_sq, sqDist_eq_norm_sq, sqDist_eq_norm_sq, sqDist_eq_norm_sq,
          h1', norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
        rw [hsub, norm_sub_rev c b] at hpl
        nlinarith
      have hval := hpar (multiPentagonPoint h (r, i)) (multiPentagonPoint h (r, j))
        (multiPentagonPoint h (r, j + 1))
      have hval2 := hpar (multiPentagonPoint h (r, i + 1)) (multiPentagonPoint h (r, j))
        (multiPentagonPoint h (r, j + 1))
      change sqDist (multiPentagonPoint h (r, i)) (multiPentagonMidpoint h (r, j)) = _ at hval
      change sqDist (multiPentagonPoint h (r, i + 1)) (multiPentagonMidpoint h (r, j)) = _ at hval2
      rw [← hpq, (sqDist_multiPentagon_midpoint h r i).1] at hval
      rw [← hpq, (sqDist_multiPentagon_midpoint h r i).2] at hval2
      have hmid_edge : sqDist (multiPentagonPoint h (r, j))
          (multiPentagonPoint h (r, j + 1)) = 1 := by
        unfold multiPentagonPoint
        rw [sqDist_pentagonVertex]
        simp only [fin5_ne_add_one j, fin5_adj_add_one j, ↓reduceIte]
      rw [hmid_edge] at hval hval2
      have hs1 : sqDist (multiPentagonPoint h (r, i)) (multiPentagonPoint h (r, j)) +
          sqDist (multiPentagonPoint h (r, i)) (multiPentagonPoint h (r, j + 1)) = 1 := by
        linarith
      have hs2 : sqDist (multiPentagonPoint h (r, i + 1)) (multiPentagonPoint h (r, j)) +
          sqDist (multiPentagonPoint h (r, i + 1)) (multiPentagonPoint h (r, j + 1)) = 1 := by
        linarith
      have hdist_ge_one : ∀ a b : Fin 5, a ≠ b →
          1 ≤ sqDist (multiPentagonPoint h (r, a)) (multiPentagonPoint h (r, b)) := by
        intro a b hab
        unfold multiPentagonPoint
        rw [sqDist_pentagonVertex]
        simp only [hab, ↓reduceIte]
        split_ifs
        · exact le_rfl
        · rw [pentagonDiag_sq]
          linarith [Real.sqrt_nonneg 5]
      have hi_mem : i = j ∨ i = j + 1 := by
        by_contra hnot
        push Not at hnot
        have d1 := hdist_ge_one i j hnot.1
        have d2 := hdist_ge_one i (j + 1) hnot.2
        linarith
      have hi1_mem : i + 1 = j ∨ i + 1 = j + 1 := by
        by_contra hnot
        push Not at hnot
        have d1 := hdist_ge_one (i + 1) j hnot.1
        have d2 := hdist_ge_one (i + 1) (j + 1) hnot.2
        linarith
      rcases hi_mem with rfl | rfl
      · rfl
      · exfalso
        have hbad : ∀ x : Fin 5, (x + 1) + 1 ≠ x ∧ (x + 1) + 1 ≠ x + 1 := by
          intro x; fin_cases x <;> decide
        rcases hi1_mem with hEq | hEq
        · exact (hbad j).1 hEq
        · exact (hbad j).2 hEq
    exact Prod.ext h1 h2
  -- Define the fractional solution `y_f = 1/2` on `midpoints`, `x_{f, (r, j)} = 1/2` for the
  -- two incident midpoints `(r, j)` and `(r, j - 1)`.
  let mids : Finset Plane := Finset.univ.image (multiPentagonMidpoint h)
  have hmids_sub : mids ⊆ F := by
    intro f hf
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hf
    exact hmid p
  have hmids_card : mids.card = 10 * h := by
    rw [Finset.card_image_of_injective _ hmid_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    omega
  let sol : KMeansLPSol F (Finset.univ : Finset (Fin (2 * h) × Fin 5)) (5 * h) :=
    { x := fun f p =>
        if f = multiPentagonMidpoint h p ∨ f = multiPentagonMidpoint h (p.1, p.2 - 1)
        then 1 / 2 else 0
      y := fun f => if f ∈ mids then 1 / 2 else 0
      x_nonneg := fun _ _ _ _ => by split_ifs <;> norm_num
      y_nonneg := fun _ _ => by split_ifs <;> norm_num
      assign_ge_one := fun p _ => by
        have hne_m : multiPentagonMidpoint h p ≠ multiPentagonMidpoint h (p.1, p.2 - 1) := by
          intro heq
          have hp := hmid_inj heq
          have h2 : p.2 = p.2 - 1 := congrArg Prod.snd hp
          rcases p with ⟨_, j⟩
          fin_cases j <;> simp at h2
        have hm1 : multiPentagonMidpoint h p ∈ F := hmid p
        have hm2 : multiPentagonMidpoint h (p.1, p.2 - 1) ∈ F := hmid (p.1, p.2 - 1)
        have hsub : ({multiPentagonMidpoint h p, multiPentagonMidpoint h (p.1, p.2 - 1)} :
            Finset Plane) ⊆ F := by
          intro f hf
          simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl <;> assumption
        calc (1 : ℝ)
            = (1 / 2 : ℝ) + 1 / 2 := by norm_num
          _ = ∑ f ∈ ({multiPentagonMidpoint h p, multiPentagonMidpoint h (p.1, p.2 - 1)} :
                Finset Plane),
                if f = multiPentagonMidpoint h p ∨ f = multiPentagonMidpoint h (p.1, p.2 - 1)
                then (1 / 2 : ℝ) else 0 := by
                rw [Finset.sum_pair hne_m]
                simp
          _ ≤ ∑ f ∈ F,
                if f = multiPentagonMidpoint h p ∨ f = multiPentagonMidpoint h (p.1, p.2 - 1)
                then (1 / 2 : ℝ) else 0 := by
                refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ?_
                split_ifs <;> norm_num
      x_le_y := fun f _ p _ => by
        split_ifs with h1 h2
        · exact le_rfl
        · rcases h1 with rfl | rfl
          · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ p)) h2
          · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ (p.1, p.2 - 1))) h2
        · norm_num
        · exact le_rfl
      sum_y_le := by
        have hsum : ∑ f ∈ F, (if f ∈ mids then (1 / 2 : ℝ) else 0) =
            (mids.card : ℝ) * (1 / 2) := by
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hmids_sub, Finset.sum_const,
            nsmul_eq_mul]
        rw [hsum, hmids_card]
        push_cast
        linarith }
  have hobj : sol.obj (fun p f => sqDist (multiPentagonPoint h p) f) = (5 / 2 : ℝ) * (h : ℝ) := by
    rw [KMeansLPSol.obj_eq_sum, Finset.sum_comm]
    have hper : ∀ p : Fin (2 * h) × Fin 5,
        ∑ f ∈ F, sol.x f p * sqDist (multiPentagonPoint h p) f = 1 / 4 := by
      intro p
      have hne_m : multiPentagonMidpoint h p ≠ multiPentagonMidpoint h (p.1, p.2 - 1) := by
        intro heq
        have h2 : p.2 = p.2 - 1 := congrArg Prod.snd (hmid_inj heq)
        rcases p with ⟨_, j⟩
        fin_cases j <;> simp at h2
      have hm1 : multiPentagonMidpoint h p ∈ F := hmid p
      have hm2 : multiPentagonMidpoint h (p.1, p.2 - 1) ∈ F := hmid (p.1, p.2 - 1)
      have hpair : ({multiPentagonMidpoint h p, multiPentagonMidpoint h (p.1, p.2 - 1)} :
          Finset Plane) ⊆ F := by
        intro f hf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hpair]
      · rw [Finset.sum_pair hne_m]
        have hd1 : sqDist (multiPentagonPoint h p) (multiPentagonMidpoint h p) = 1 / 4 :=
          (sqDist_multiPentagon_midpoint h p.1 p.2).1
        have hd2 : sqDist (multiPentagonPoint h p) (multiPentagonMidpoint h (p.1, p.2 - 1)) =
            1 / 4 := by
          have := (sqDist_multiPentagon_midpoint h p.1 (p.2 - 1)).2
          simpa only [sub_add_cancel] using this
        simp only [sol, true_or, or_true, ↓reduceIte, hd1, hd2]
        norm_num
      · intro f _ hfnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hfnot
        simp [sol, hfnot.1, hfnot.2]
    calc ∑ p : Fin (2 * h) × Fin 5, ∑ f ∈ F, sol.x f p * sqDist (multiPentagonPoint h p) f
        = ∑ _p : Fin (2 * h) × Fin 5, (1 / 4 : ℝ) := Finset.sum_congr rfl fun p _ => hper p
      _ = ((Fintype.card (Fin (2 * h) × Fin 5) : ℕ) : ℝ) * (1 / 4) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (5 / 2 : ℝ) * (h : ℝ) := by
            rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
            push_cast
            ring
  rw [← hobj]
  exact optKMeansLP_le (fun _ _ _ _ => sqDist_nonneg _ _) sol

/-- Numerical lower bound `(16 + √5) / 15 > 1.2157` (`main.tex:133`). -/
public theorem integrality_gap_constant_gt : (1.2157 : ℝ) < (16 + Real.sqrt 5) / 15 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgt : (2.2355 : ℝ) < Real.sqrt 5 := by
    have : (2.2355 : ℝ) ^ 2 < 5 := by norm_num
    nlinarith [Real.sqrt_nonneg 5]
  linarith

/-- Generalized Theorem 2 (`main.tex:394`, `main.tex:407`): for every `h ≥ 1`, on the `2h`-pentagon
instance in `ℝ²` (`10h` demands, `k = 5h`) with any candidate center set `F` containing the `10h`
consecutive-edge midpoints, `OPT_{k-Means} ≥ ((16 + √5) / 15) * OPT(LP_{k-Means})`. -/
public theorem theorem_integrality_gap_2h_pentagons (h : ℕ) (hh : 1 ≤ h) {F : Finset Plane}
    (hmid : ∀ p : Fin (2 * h) × Fin 5, multiPentagonMidpoint h p ∈ F) :
    ((16 + Real.sqrt 5) / 15) *
        optKMeansLP F Finset.univ (fun p f => sqDist (multiPentagonPoint h p) f) (5 * h) ≤
      optKMeansCost Finset.univ (multiPentagonPoint h) (5 * h) ∧
      (1.2157 : ℝ) < (16 + Real.sqrt 5) / 15 := by
  have hlp := optKMeansLP_multiPentagon_le h hmid
  have hint := optKMeansCost_multiPentagon_ge h hh
  have hpos : (0 : ℝ) ≤ (16 + Real.sqrt 5) / 15 := by positivity
  refine ⟨?_, integrality_gap_constant_gt⟩
  calc ((16 + Real.sqrt 5) / 15) *
          optKMeansLP F Finset.univ (fun p f => sqDist (multiPentagonPoint h p) f) (5 * h)
      ≤ ((16 + Real.sqrt 5) / 15) * ((5 / 2 : ℝ) * (h : ℝ)) :=
          mul_le_mul_of_nonneg_left hlp hpos
    _ = (h : ℝ) * ((16 + Real.sqrt 5) / 6) := by ring
    _ ≤ optKMeansCost Finset.univ (multiPentagonPoint h) (5 * h) := hint

/-- The two-pentagon demand set `D ⊆ ℝ²` (`|D| = 10`, `k = 5`, `main.tex:394`). -/
@[expose] noncomputable def twoPentagonDemands : Finset Plane :=
  Finset.univ.image (multiPentagonPoint 1)

/-- The 10 consecutive-pair midpoints of the two-pentagon instance (`main.tex:407`). -/
@[expose] noncomputable def twoPentagonMidpoints : Finset Plane :=
  Finset.univ.image (multiPentagonMidpoint 1)

/-- Theorem 2 for the cluster LP `LP'_{k-Means}` (`main.tex:384-405`): on the two-pentagon
instance `D ⊆ ℝ²` (`|D| = 10`, `k = 5`), `optClusterKMeansLP D 5 ≤ 5 / 2` and
`optKMeansCost D id 5 ≥ (16 + √5) / 6`, yielding integrality gap at least
`(16 + √5) / 15 > 1.2157`. -/
public theorem theorem_cluster_lp_integrality_gap_lb :
    optClusterKMeansLP twoPentagonDemands 5 ≤ 5 / 2 ∧
    (16 + Real.sqrt 5) / 6 ≤ optKMeansCost twoPentagonDemands id 5 ∧
    ((16 + Real.sqrt 5) / 15) * optClusterKMeansLP twoPentagonDemands 5 ≤
      optKMeansCost twoPentagonDemands id 5 ∧
    (1.2157 : ℝ) < (16 + Real.sqrt 5) / 15 := by
  classical
  -- Construct the 10 consecutive pairs in `twoPentagonDemands.powerset`.
  let pairOf (p : Fin (2 * 1) × Fin 5) : Finset Plane :=
    {multiPentagonPoint 1 p, multiPentagonPoint 1 (p.1, p.2 + 1)}
  have hpair_sub : ∀ p, pairOf p ∈ twoPentagonDemands.powerset := by
    intro p
    rw [Finset.mem_powerset]
    intro x hx
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ (p.1, p.2 + 1))
  have hpair_inj : Function.Injective pairOf := by
    intro p q hpq
    have hmem : multiPentagonPoint 1 p ∈ pairOf q := hpq ▸ Finset.mem_insert_self _ _
    have hmem2 : multiPentagonPoint 1 (p.1, p.2 + 1) ∈ pairOf q :=
      hpq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hmem hmem2
    rcases hmem with h1 | h1 <;> rcases hmem2 with h2 | h2
    · exact multiPentagonPoint_injective 1 h1
    · exact multiPentagonPoint_injective 1 h1
    · have hp1 := multiPentagonPoint_injective 1 h1
      have hp2 := multiPentagonPoint_injective 1 h2
      rcases p with ⟨r, i⟩
      rcases q with ⟨r', j⟩
      have hi1 : i = j + 1 := congrArg Prod.snd hp1
      have hi2 : i + 1 = j := congrArg Prod.snd hp2
      fin_cases i <;> fin_cases j <;> simp at hi1 hi2
    · have hp1 := multiPentagonPoint_injective 1 h1
      have hp2 := multiPentagonPoint_injective 1 h2
      have hne : (p.1, p.2) ≠ (p.1, p.2 + 1) := fun h =>
        fin5_ne_add_one p.2 (congrArg Prod.snd h)
      exact absurd (hp1.trans hp2.symm) hne
  let pairs : Finset (Finset Plane) := Finset.univ.image pairOf
  have hpairs_sub : pairs ⊆ twoPentagonDemands.powerset := by
    intro C hC
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hC
    exact hpair_sub p
  have hpairs_card : pairs.card = 10 := by
    rw [Finset.card_image_of_injective _ hpair_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hpair_cost : ∀ p, clusterCost (pairOf p) = 1 / 2 := by
    intro p
    have hne : multiPentagonPoint 1 p ≠ multiPentagonPoint 1 (p.1, p.2 + 1) := by
      intro heq
      exact fin5_ne_add_one p.2 (congrArg Prod.snd (multiPentagonPoint_injective 1 heq))
    rw [clusterCost_pair hne]
    unfold multiPentagonPoint
    rw [sqDist_pentagonVertex]
    simp only [fin5_ne_add_one p.2, fin5_adj_add_one p.2, ↓reduceIte]
  let sol : ClusterKMeansLPSol twoPentagonDemands 5 :=
    { x := fun C => if C ∈ pairs then 1 / 2 else 0
      x_nonneg := fun _ _ => by split_ifs <;> norm_num
      cover_ge_one := fun y hy => by
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hy
        have hne_c : pairOf p ≠ pairOf (p.1, p.2 - 1) := by
          intro heq
          have h2 := congrArg Prod.snd (hpair_inj heq)
          rcases p with ⟨_, i⟩; fin_cases i <;> simp at h2
        have hm1 : pairOf p ∈
            twoPentagonDemands.powerset.filter (fun C => multiPentagonPoint 1 p ∈ C) :=
          Finset.mem_filter.mpr ⟨hpair_sub p, Finset.mem_insert_self _ _⟩
        have hm2 : pairOf (p.1, p.2 - 1) ∈
            twoPentagonDemands.powerset.filter (fun C => multiPentagonPoint 1 p ∈ C) := by
          refine Finset.mem_filter.mpr ⟨hpair_sub (p.1, p.2 - 1), ?_⟩
          simp only [pairOf, sub_add_cancel, Finset.mem_insert, Finset.mem_singleton, or_true]
        have hsub : ({pairOf p, pairOf (p.1, p.2 - 1)} : Finset (Finset Plane)) ⊆
            twoPentagonDemands.powerset.filter (fun C => multiPentagonPoint 1 p ∈ C) := by
          intro C hC
          simp only [Finset.mem_insert, Finset.mem_singleton] at hC
          rcases hC with rfl | rfl <;> assumption
        calc (1 : ℝ) = 1 / 2 + 1 / 2 := by norm_num
          _ = ∑ C ∈ ({pairOf p, pairOf (p.1, p.2 - 1)} : Finset (Finset Plane)),
                if C ∈ pairs then (1 / 2 : ℝ) else 0 := by
                rw [Finset.sum_pair hne_c]
                simp [pairs]
          _ ≤ ∑ C ∈ twoPentagonDemands.powerset.filter (fun C => multiPentagonPoint 1 p ∈ C),
                if C ∈ pairs then (1 / 2 : ℝ) else 0 := by
                refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ?_
                split_ifs <;> norm_num
      sum_x_le := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hpairs_sub, Finset.sum_const,
          nsmul_eq_mul, hpairs_card]
        norm_num }
  have hsol_obj : sol.obj = 5 / 2 := by
    rw [ClusterKMeansLPSol.obj_eq_sum]
    calc ∑ C ∈ twoPentagonDemands.powerset, clusterCost C * sol.x C
        = ∑ C ∈ pairs, clusterCost C * (1 / 2) := by
            rw [← Finset.sum_subset hpairs_sub]
            · refine Finset.sum_congr rfl fun C hC => by simp [sol, hC]
            · intro C _ hC; simp [sol, hC]
      _ = ∑ p : Fin (2 * 1) × Fin 5, clusterCost (pairOf p) * (1 / 2) :=
            Finset.sum_image fun _ _ _ _ heq => hpair_inj heq
      _ = ∑ _p : Fin (2 * 1) × Fin 5, (1 / 4 : ℝ) := by
            refine Finset.sum_congr rfl fun p _ => by rw [hpair_cost p]; norm_num
      _ = 5 / 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul]
            norm_num
  have hlp_le : optClusterKMeansLP twoPentagonDemands 5 ≤ 5 / 2 :=
    hsol_obj ▸ optClusterKMeansLP_le sol
  have hint_eq : optKMeansCost twoPentagonDemands id 5 =
      optKMeansCost Finset.univ (multiPentagonPoint 1) (5 * 1) := by
    have hcost_eq : ∀ S : Finset Plane,
        indexedKMeansCost twoPentagonDemands id S =
          indexedKMeansCost Finset.univ (multiPentagonPoint 1) S := by
      intro S
      unfold twoPentagonDemands
      rw [indexedKMeansCost_eq_sum, indexedKMeansCost_eq_sum]
      exact Finset.sum_image fun _ _ _ _ heq => multiPentagonPoint_injective 1 heq
    apply le_antisymm
    · refine le_optKMeansCost Finset.univ (multiPentagonPoint 1) (by omega) fun S hS hcard => ?_
      rw [← hcost_eq S]
      exact optKMeansCost_le twoPentagonDemands id hS (by simpa using hcard)
    · refine le_optKMeansCost twoPentagonDemands id (by omega) fun S hS hcard => ?_
      rw [hcost_eq S]
      exact optKMeansCost_le Finset.univ (multiPentagonPoint 1) hS (by simpa using hcard)
  have hint_ge : (16 + Real.sqrt 5) / 6 ≤ optKMeansCost twoPentagonDemands id 5 := by
    rw [hint_eq]
    simpa using optKMeansCost_multiPentagon_ge 1 le_rfl
  refine ⟨hlp_le, hint_ge, ?_, integrality_gap_constant_gt⟩
  have hpos : (0 : ℝ) ≤ (16 + Real.sqrt 5) / 15 := by positivity
  calc ((16 + Real.sqrt 5) / 15) * optClusterKMeansLP twoPentagonDemands 5
      ≤ ((16 + Real.sqrt 5) / 15) * (5 / 2) := mul_le_mul_of_nonneg_left hlp_le hpos
    _ = (16 + Real.sqrt 5) / 6 := by ring
    _ ≤ optKMeansCost twoPentagonDemands id 5 := hint_ge

/-- **Theorem 2 (``, `main.tex:132-134`, `main.tex:407`)**:
The integrality gap of `LP_{k-Means}` in the Euclidean plane (`ℓ = 2`) is at least
`(16 + √5) / 15 > 1.2157`. Specifically, on the 10-point two-pentagon instance
`D = twoPentagonDemands` with `k = 5` and any finite candidate center set `F ⊆ ℝ²` containing
the 10 consecutive-pair midpoints `twoPentagonMidpoints`,
`optKMeansLP F D sqDist 5 ≤ 5 / 2`, `optKMeansCost D id 5 ≥ (16 + √5) / 6`, and
`optKMeansCostOn D id F 5 ≥ optKMeansCost D id 5 ≥ ((16 + √5) / 15) * optKMeansLP F D sqDist 5`.
Moreover, if `F` also contains the centroids of all 1-, 2-, and 3-element subsets of `D` (as in
`[DKKR03]` for `16 / ε² ≥ 3`), the optimal integral cost on `F` equals `(16 + √5) / 6`. -/
public theorem theorem_integrality_gap_lb {F : Finset Plane}
    (hmid : twoPentagonMidpoints ⊆ F) :
    optKMeansLP F twoPentagonDemands (fun j i => sqDist j i) 5 ≤ 5 / 2 ∧
    (16 + Real.sqrt 5) / 6 ≤ optKMeansCostOn twoPentagonDemands id F 5 ∧
    ((16 + Real.sqrt 5) / 15) * optKMeansLP F twoPentagonDemands (fun j i => sqDist j i) 5 ≤
      optKMeansCostOn twoPentagonDemands id F 5 ∧
    (1.2157 : ℝ) < (16 + Real.sqrt 5) / 15 := by
  classical
  have hmid' : ∀ p : Fin (2 * 1) × Fin 5, multiPentagonMidpoint 1 p ∈ F :=
    fun p => hmid (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  have hFne : F.Nonempty := ⟨multiPentagonMidpoint 1 (⟨0, by omega⟩, 0), hmid' _⟩
  -- Transfer LP upper bound from indexed `Fin 2 × Fin 5` to `twoPentagonDemands`.
  have hlp_le : optKMeansLP F twoPentagonDemands (fun j i => sqDist j i) 5 ≤ 5 / 2 := by
    have hidx := optKMeansLP_multiPentagon_le 1 hmid'
    have heq : optKMeansLP F twoPentagonDemands (fun j i => sqDist j i) 5 ≤
        optKMeansLP F Finset.univ (fun p f => sqDist (multiPentagonPoint 1 p) f) (5 * 1) := by
      refine le_optKMeansLP hFne (by omega) fun sol => ?_
      let inv (y : Plane) : Fin (2 * 1) × Fin 5 :=
        if hy : y ∈ twoPentagonDemands then (Finset.mem_image.mp hy).choose
        else (⟨0, by omega⟩, 0)
      have hinv_eq : ∀ p : Fin (2 * 1) × Fin 5, inv (multiPentagonPoint 1 p) = p := by
        intro p
        have hy : multiPentagonPoint 1 p ∈ twoPentagonDemands :=
          Finset.mem_image_of_mem _ (Finset.mem_univ p)
        have hspec := (Finset.mem_image.mp hy).choose_spec.2
        have hinv_val : inv (multiPentagonPoint 1 p) = (Finset.mem_image.mp hy).choose := by
          simp only [inv, hy, ↓reduceDIte]
        rw [hinv_val]
        exact multiPentagonPoint_injective 1 hspec
      let sol' : KMeansLPSol F twoPentagonDemands 5 :=
        { x := fun f y => sol.x f (inv y)
          y := sol.y
          x_nonneg := fun f hf y _ => sol.x_nonneg f hf (inv y) (Finset.mem_univ _)
          y_nonneg := sol.y_nonneg
          assign_ge_one := fun y _ => sol.assign_ge_one (inv y) (Finset.mem_univ _)
          x_le_y := fun f hf y _ => sol.x_le_y f hf (inv y) (Finset.mem_univ _)
          sum_y_le := by simpa using sol.sum_y_le }
      have hobj_eq : sol'.obj (fun j i => sqDist j i) =
          sol.obj (fun p f => sqDist (multiPentagonPoint 1 p) f) := by
        rw [KMeansLPSol.obj_eq_sum, KMeansLPSol.obj_eq_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        calc ∑ y ∈ twoPentagonDemands, sol.x f (inv y) * sqDist y f
            = ∑ p : Fin (2 * 1) × Fin 5,
                sol.x f (inv (multiPentagonPoint 1 p)) * sqDist (multiPentagonPoint 1 p) f :=
                Finset.sum_image fun _ _ _ _ heq => multiPentagonPoint_injective 1 heq
          _ = ∑ p : Fin (2 * 1) × Fin 5, sol.x f p * sqDist (multiPentagonPoint 1 p) f :=
                Finset.sum_congr rfl fun p _ => by rw [hinv_eq p]
      rw [← hobj_eq]
      exact optKMeansLP_le (fun _ _ _ _ => sqDist_nonneg _ _) sol'
    exact heq.trans (by simpa using hidx)
  have hint_ge : (16 + Real.sqrt 5) / 6 ≤ optKMeansCostOn twoPentagonDemands id F 5 :=
    (theorem_cluster_lp_integrality_gap_lb.2.1).trans
      (optKMeansCost_le_optKMeansCostOn twoPentagonDemands id hFne (by omega))
  refine ⟨hlp_le, hint_ge, ?_, integrality_gap_constant_gt⟩
  have hpos : (0 : ℝ) ≤ (16 + Real.sqrt 5) / 15 := by positivity
  calc ((16 + Real.sqrt 5) / 15) * optKMeansLP F twoPentagonDemands (fun j i => sqDist j i) 5
      ≤ ((16 + Real.sqrt 5) / 15) * (5 / 2) := mul_le_mul_of_nonneg_left hlp_le hpos
    _ = (16 + Real.sqrt 5) / 6 := by ring
    _ ≤ optKMeansCostOn twoPentagonDemands id F 5 := hint_ge

/-- Exact attainment of the integral optimum `(16 + √5) / 6` on the two-pentagon instance when `F`
contains the 5 centroids of the optimal partition (one consecutive 3-cluster, three consecutive
2-clusters, and one singleton; `main.tex:405-407`). -/
public theorem twoPentagon_opt_attained {F : Finset Plane}
    (h1 : centroid {multiPentagonPoint 1 (⟨0, by omega⟩, 0),
                    multiPentagonPoint 1 (⟨0, by omega⟩, 1),
                    multiPentagonPoint 1 (⟨0, by omega⟩, 2)} ∈ F)
    (h2 : centroid {multiPentagonPoint 1 (⟨0, by omega⟩, 3),
                    multiPentagonPoint 1 (⟨0, by omega⟩, 4)} ∈ F)
    (h3 : centroid {multiPentagonPoint 1 (⟨1, by omega⟩, 0),
                    multiPentagonPoint 1 (⟨1, by omega⟩, 1)} ∈ F)
    (h4 : centroid {multiPentagonPoint 1 (⟨1, by omega⟩, 2),
                    multiPentagonPoint 1 (⟨1, by omega⟩, 3)} ∈ F)
    (h5 : multiPentagonPoint 1 (⟨1, by omega⟩, 4) ∈ F) :
    optKMeansCostOn twoPentagonDemands id F 5 = (16 + Real.sqrt 5) / 6 := by
  classical
  let p0 (i : Fin 5) := multiPentagonPoint 1 (⟨0, by omega⟩, i)
  let p1 (i : Fin 5) := multiPentagonPoint 1 (⟨1, by omega⟩, i)
  let c1 := centroid ({p0 0, p0 1, p0 2} : Finset Plane)
  let c2 := centroid ({p0 3, p0 4} : Finset Plane)
  let c3 := centroid ({p1 0, p1 1} : Finset Plane)
  let c4 := centroid ({p1 2, p1 3} : Finset Plane)
  let c5 := p1 4
  let S : Finset Plane := {c1, c2, c3, c4, c5}
  have hSF : S ⊆ F := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  have hScard : S.card ≤ 5 := by
    calc S.card ≤ ({c2, c3, c4, c5} : Finset Plane).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({c3, c4, c5} : Finset Plane).card + 1 + 1 := by
            have := Finset.card_insert_le c2 {c3, c4, c5}; omega
      _ ≤ ({c4, c5} : Finset Plane).card + 1 + 1 + 1 := by
            have := Finset.card_insert_le c3 {c4, c5}; omega
      _ ≤ ({c5} : Finset Plane).card + 1 + 1 + 1 + 1 := by
            have := Finset.card_insert_le c4 {c5}; omega
      _ = 5 := by simp
  have hFne : F.Nonempty := ⟨c5, h5⟩
  have hle : optKMeansCostOn twoPentagonDemands id F 5 ≤ (16 + Real.sqrt 5) / 6 := by
    refine (optKMeansCostOn_le twoPentagonDemands id hSF hSne hScard).trans ?_
    -- Compute cost of `S` on each of the 5 clusters!
    have hcost_eq : indexedKMeansCost twoPentagonDemands id S =
        (sqDistToSet (p0 0) S + sqDistToSet (p0 1) S + sqDistToSet (p0 2) S) +
        (sqDistToSet (p0 3) S + sqDistToSet (p0 4) S) +
        (sqDistToSet (p1 0) S + sqDistToSet (p1 1) S) +
        (sqDistToSet (p1 2) S + sqDistToSet (p1 3) S) +
        sqDistToSet (p1 4) S := by
      unfold twoPentagonDemands
      rw [indexedKMeansCost_eq_sum,
        Finset.sum_image fun _ _ _ _ heq => multiPentagonPoint_injective 1 heq,
        Fintype.sum_prod_type]
      simp only [Fin.sum_univ_five, id_eq]
      change ∑ x : Fin 2, _ = _
      rw [Fin.sum_univ_two]
      dsimp only [p0, p1]
      have hz : (0 : Fin (2 * 1)) = ⟨0, by omega⟩ := rfl
      have ho : (1 : Fin (2 * 1)) = ⟨1, by omega⟩ := rfl
      rw [hz, ho]
      ring
    -- Helper: cluster cost of consecutive triple `{p0 0, p0 1, p0 2}` is `(7 + √5) / 6`.
    have hc1_cost : sqDist (p0 0) c1 + sqDist (p0 1) c1 + sqDist (p0 2) c1 =
        (7 + Real.sqrt 5) / 6 := by
      have hinj := multiPentagonPoint_injective 1
      have h01 : p0 0 ≠ p0 1 := fun h => by have := congrArg Prod.snd (hinj h); simp at this
      have h02 : p0 0 ≠ p0 2 := fun h => by have := congrArg Prod.snd (hinj h); simp at this
      have h12 : p0 1 ≠ p0 2 := fun h => by have := congrArg Prod.snd (hinj h); simp at this
      have hsum : sqDist (p0 0) c1 + sqDist (p0 1) c1 + sqDist (p0 2) c1 =
          clusterCost ({p0 0, p0 1, p0 2} : Finset Plane) := by
        rw [clusterCost_eq_indexedClusterCost, indexedClusterCost_eq_sum,
          Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
        dsimp only [c1]
        rw [centroid_eq_indexedCentroid]
        simp only [id_eq]
        ring
      rw [hsum, clusterCost_eq_pairwise _ (Finset.insert_nonempty _ _)]
      have hcard3 : ({p0 0, p0 1, p0 2} : Finset Plane).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
      rw [hcard3]
      have hnot0 : p0 0 ∉ ({p0 1, p0 2} : Finset Plane) := by simp [h01, h02]
      rw [Finset.sum_insert hnot0, Finset.sum_pair h12]
      simp only [Finset.sum_insert hnot0, Finset.sum_pair h12, sqDist_self]
      have hd01 : sqDist (p0 0) (p0 1) = 1 := by
        dsimp [p0, multiPentagonPoint]
        rw [sqDist_pentagonVertex]
        simp only [show (0 : Fin 5) ≠ 1 by decide, show isPentagonAdj 0 1 = true by decide,
          ↓reduceIte]
      have hd10 : sqDist (p0 1) (p0 0) = 1 := by rw [sqDist_comm, hd01]
      have hd12 : sqDist (p0 1) (p0 2) = 1 := by
        dsimp [p0, multiPentagonPoint]
        rw [sqDist_pentagonVertex]
        simp only [show (1 : Fin 5) ≠ 2 by decide, show isPentagonAdj 1 2 = true by decide,
          ↓reduceIte]
      have hd21 : sqDist (p0 2) (p0 1) = 1 := by rw [sqDist_comm, hd12]
      have hd02 : sqDist (p0 0) (p0 2) = pentagonDiag ^ 2 := by
        dsimp [p0, multiPentagonPoint]
        rw [sqDist_pentagonVertex]
        simp only [show (0 : Fin 5) ≠ 2 by decide, show isPentagonAdj 0 2 = false by decide,
          Bool.false_eq_true, ↓reduceIte]
      have hd20 : sqDist (p0 2) (p0 0) = pentagonDiag ^ 2 := by rw [sqDist_comm, hd02]
      rw [hd01, hd10, hd12, hd21, hd02, hd20, pentagonDiag_sq]
      norm_num
      ring
    have hpair_eq : ∀ (r : Fin (2 * 1)) (a b : Fin 5), isPentagonAdj a b = true → a ≠ b →
        sqDist (multiPentagonPoint 1 (r, a))
            (centroid {multiPentagonPoint 1 (r, a), multiPentagonPoint 1 (r, b)}) +
          sqDist (multiPentagonPoint 1 (r, b))
            (centroid {multiPentagonPoint 1 (r, a), multiPentagonPoint 1 (r, b)}) = 1 / 2 := by
      intro r a b hadj hne
      have hne' : multiPentagonPoint 1 (r, a) ≠ multiPentagonPoint 1 (r, b) :=
        fun h => hne (congrArg Prod.snd (multiPentagonPoint_injective 1 h))
      have hsum : sqDist (multiPentagonPoint 1 (r, a))
            (centroid {multiPentagonPoint 1 (r, a), multiPentagonPoint 1 (r, b)}) +
          sqDist (multiPentagonPoint 1 (r, b))
            (centroid {multiPentagonPoint 1 (r, a), multiPentagonPoint 1 (r, b)}) =
          clusterCost {multiPentagonPoint 1 (r, a), multiPentagonPoint 1 (r, b)} := by
        rw [clusterCost_eq_indexedClusterCost, indexedClusterCost_eq_sum,
          centroid_eq_indexedCentroid, Finset.sum_pair hne']
        rfl
      rw [hsum, clusterCost_pair hne']
      unfold multiPentagonPoint
      rw [sqDist_pentagonVertex]
      simp only [hne, hadj, ↓reduceIte]
    have hc2_cost : sqDist (p0 3) c2 + sqDist (p0 4) c2 = 1 / 2 :=
      hpair_eq ⟨0, by omega⟩ 3 4 (by decide) (by decide)
    have hc3_cost : sqDist (p1 0) c3 + sqDist (p1 1) c3 = 1 / 2 :=
      hpair_eq ⟨1, by omega⟩ 0 1 (by decide) (by decide)
    have hc4_cost : sqDist (p1 2) c4 + sqDist (p1 3) c4 = 1 / 2 :=
      hpair_eq ⟨1, by omega⟩ 2 3 (by decide) (by decide)
    have hc5_cost : sqDist (p1 4) c5 = 0 := sqDist_self _
    have hs1 : c1 ∈ S := by simp [S]
    have hs2 : c2 ∈ S := by simp [S]
    have hs3 : c3 ∈ S := by simp [S]
    have hs4 : c4 ∈ S := by simp [S]
    have hs5 : c5 ∈ S := by simp [S]
    rw [hcost_eq]
    have b1 : sqDistToSet (p0 0) S + sqDistToSet (p0 1) S + sqDistToSet (p0 2) S ≤
        (7 + Real.sqrt 5) / 6 := by
      rw [← hc1_cost]
      linarith [sqDistToSet_le (p0 0) hs1, sqDistToSet_le (p0 1) hs1, sqDistToSet_le (p0 2) hs1]
    have b2 : sqDistToSet (p0 3) S + sqDistToSet (p0 4) S ≤ 1 / 2 := by
      rw [← hc2_cost]
      linarith [sqDistToSet_le (p0 3) hs2, sqDistToSet_le (p0 4) hs2]
    have b3 : sqDistToSet (p1 0) S + sqDistToSet (p1 1) S ≤ 1 / 2 := by
      rw [← hc3_cost]
      linarith [sqDistToSet_le (p1 0) hs3, sqDistToSet_le (p1 1) hs3]
    have b4 : sqDistToSet (p1 2) S + sqDistToSet (p1 3) S ≤ 1 / 2 := by
      rw [← hc4_cost]
      linarith [sqDistToSet_le (p1 2) hs4, sqDistToSet_le (p1 3) hs4]
    have b5 : sqDistToSet (p1 4) S ≤ 0 := by
      rw [← hc5_cost]
      exact sqDistToSet_le (p1 4) hs5
    linarith
  have hge : (16 + Real.sqrt 5) / 6 ≤ optKMeansCostOn twoPentagonDemands id F 5 :=
    (theorem_cluster_lp_integrality_gap_lb.2.1).trans
      (optKMeansCost_le_optKMeansCostOn twoPentagonDemands id hFne (by omega))
  exact le_antisymm hle hge

end Papers.arxiv_2107_07358
